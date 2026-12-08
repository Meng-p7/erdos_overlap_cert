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

public import Erdos36LowerBound.RandomOffset
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Random-Offset Bridge: Tent-Overlap Identity, Bernoulli Subadditivity & Rational Variance Bound

Completes the analytical bridge for all 16 Pure-$h$ leaves with zero Fubini, zero Fourier series,
and zero $\pi$:

1. **Exact Tent-Overlap Identity** (`sum_integral_binF_mul_binG_eq`):
   $\sum_{k - i = d} \int_0^1 4\,\mathrm{binF}_i(u)\,\mathrm{binG}_k(u)\,du = 2 n\,\mathrm{overlapLag}(d)$,
   together with `overlapLag_le_maxOverlap` ($S_d \le I_d \cdot \mathrm{MaxOverlap}(A, B) / N$).
2. **Exact Bernoulli Subadditivity** (`overlapLag_subadd_six`):
   $S_j + S_{-j} \le 6 j S_0$ for all $1 \le j < n$.
3. **Pure-Rational $2/3$ Periodic Variance Bound** (`binH_variance_le_two_thirds`):
   $\int_0^1 (\hat{h}(u) - (-2\mu_f))^2\,du \le \frac{2}{3 n^2}\left(1 - \frac{1}{n}\int_0^1 \big((z_0 + z_n)^2 + \sum_{i=1}^{n-1} z_i^2\big)\,du\right)$.
-/

@[expose] public section

open MeasureTheory Set Filter

namespace Erdos36

private lemma intervalIntegrable_finsetSum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  have h : (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, f i := by ext x; simp
  rw [h]; exact IntervalIntegrable.sum s hf

private lemma continuous_finsetSum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. Grid Tent Kernel, `overlapLag`, and Cubic Antiderivatives -/

/-- Grid tent kernel $\max(0, 2/n - |t - 2d/n|)$ of width $4/n$ and height $2/n$. -/
noncomputable def tentGrid (n : ℕ) (d : ℤ) (t : ℝ) : ℝ :=
  max (0 : ℝ) (2 / (n : ℝ) - |t - (d : ℝ) * (2 / (n : ℝ))|)

/-- Normalized lag-$d$ tent-overlap $S_d = (n/2)^2 \int_{-2}^2 \mathrm{tentGrid}(n, d, t)\,\Lambda(t)\,dt$. -/
noncomputable def overlapLag (N n : ℕ) (A B : Finset ℤ) (d : ℤ) : ℝ :=
  ((n : ℝ) / 2) ^ 2 * ∫ t in (-2 : ℝ)..2, tentGrid n d t * Lambda N A B t

lemma continuous_tentGrid (n : ℕ) (d : ℤ) : Continuous (tentGrid n d) := by
  unfold tentGrid
  fun_prop

lemma tentGrid_nonneg (n : ℕ) (d : ℤ) (t : ℝ) : 0 ≤ tentGrid n d t :=
  le_max_left _ _

lemma overlapLag_nonneg (N n : ℕ) (A B : Finset ℤ) (d : ℤ) :
    0 ≤ overlapLag N n A B d := by
  unfold overlapLag
  refine mul_nonneg (by positivity) ?_
  refine intervalIntegral.integral_nonneg (by norm_num) fun t _ => ?_
  exact mul_nonneg (tentGrid_nonneg n d t) (Lambda_nonneg N A B t)

/-- $C^1$ antiderivative $\phi_2(t) = t |t|$ with $\phi_2'(t) = 2 |t|$. -/
def phi2 (t : ℝ) : ℝ := t * |t|

/-- $C^2$ antiderivative $\phi_3(t) = \frac{1}{6} t^2 |t|$ with $\phi_3'(t) = \frac{1}{2} \phi_2(t)$. -/
noncomputable def phi3 (t : ℝ) : ℝ := (1 / 6 : ℝ) * t ^ 2 * |t|

lemma hasDerivAt_phi2 (t : ℝ) : HasDerivAt phi2 (2 * |t|) t := by
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · have heq : phi2 =ᶠ[nhds t] fun x => -(x ^ 2) := by
      filter_upwards [Iio_mem_nhds hlt] with x hx
      unfold phi2; rw [abs_of_neg hx]; ring
    have hd : HasDerivAt (fun x : ℝ => -(x ^ 2)) (-(2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).fun_neg
    have hval : -(2 * t) = 2 * |t| := by rw [abs_of_neg hlt]; ring
    exact (hd.congr_of_eventuallyEq heq).congr_deriv hval
  · rw [hasDerivAt_iff_tendsto]
    refine squeeze_zero (g := fun x => |x|) (fun x => by positivity) (fun x => ?_) ?_
    · simp only [phi2, sub_zero, abs_zero, mul_zero, smul_zero, Real.norm_eq_abs, abs_mul, abs_abs]
      by_cases hx : x = 0
      · simp [hx]
      · rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hx), one_mul]
    · have h := (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto
      rwa [abs_zero] at h
  · have heq : phi2 =ᶠ[nhds t] fun x => x ^ 2 := by
      filter_upwards [Ioi_mem_nhds hgt] with x hx
      unfold phi2; rw [abs_of_pos hx]; ring
    have hd : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have hval : 2 * t = 2 * |t| := by rw [abs_of_pos hgt]
    exact (hd.congr_of_eventuallyEq heq).congr_deriv hval

lemma continuous_phi2 : Continuous phi2 :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_phi2 t).continuousAt

lemma hasDerivAt_phi3 (t : ℝ) : HasDerivAt phi3 ((1 / 2 : ℝ) * phi2 t) t := by
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · have heq : phi3 =ᶠ[nhds t] fun x => -(1 / 6 : ℝ) * x ^ 3 := by
      filter_upwards [Iio_mem_nhds hlt] with x hx
      unfold phi3; rw [abs_of_neg hx]; ring
    have hd : HasDerivAt (fun x : ℝ => -(1 / 6 : ℝ) * x ^ 3) (-(1 / 6 : ℝ) * (3 * t ^ 2)) t := by
      simpa using (hasDerivAt_pow 3 t).const_mul (-(1 / 6 : ℝ))
    have hval : -(1 / 6 : ℝ) * (3 * t ^ 2) = (1 / 2 : ℝ) * phi2 t := by
      unfold phi2; rw [abs_of_neg hlt]; ring
    exact (hd.congr_of_eventuallyEq heq).congr_deriv hval
  · rw [hasDerivAt_iff_tendsto]
    refine squeeze_zero (g := fun x => |x| ^ 2) (fun x => by positivity) (fun x => ?_) ?_
    · simp only [phi3, phi2, sub_zero, abs_zero, mul_zero, smul_zero, Real.norm_eq_abs]
      by_cases hx : x = 0
      · simp [hx]
      · have hpos : 0 < |x| := abs_pos.mpr hx
        have habs : abs ((1 / 6 : ℝ) * x ^ 2 * |x|) = (1 / 6 : ℝ) * |x| ^ 3 := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6), abs_pow, abs_abs]
          ring
        rw [habs, inv_mul_le_iff₀ hpos]
        nlinarith [pow_nonneg (abs_nonneg x) 3]
    · have h := ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto
      simpa [sq_abs] using h
  · have heq : phi3 =ᶠ[nhds t] fun x => (1 / 6 : ℝ) * x ^ 3 := by
      filter_upwards [Ioi_mem_nhds hgt] with x hx
      unfold phi3; rw [abs_of_pos hx]; ring
    have hd : HasDerivAt (fun x : ℝ => (1 / 6 : ℝ) * x ^ 3) ((1 / 6 : ℝ) * (3 * t ^ 2)) t := by
      simpa using (hasDerivAt_pow 3 t).const_mul ((1 / 6 : ℝ))
    have hval : (1 / 6 : ℝ) * (3 * t ^ 2) = (1 / 2 : ℝ) * phi2 t := by
      unfold phi2; rw [abs_of_pos hgt]; ring
    exact (hd.congr_of_eventuallyEq heq).congr_deriv hval

/-- Antiderivatives of `ramp Δ 0 t = max 0 t - max 0 (t - Δ)`. -/
noncomputable def psi1 (Δ t : ℝ) : ℝ :=
  (1 / 4 : ℝ) * (phi2 t - phi2 (t - Δ)) + (Δ / 2) * t

noncomputable def psi2 (Δ t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (phi3 t - phi3 (t - Δ)) + (Δ / 4) * t ^ 2

/-- Antiderivatives of `max 0 (Δ - |w|)`. -/
noncomputable def tentAntideriv1 (Δ w : ℝ) : ℝ :=
  (1 / 4 : ℝ) * (phi2 (w + Δ) + phi2 (w - Δ) - 2 * phi2 w)

noncomputable def tentAntideriv2 (Δ w : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (phi3 (w + Δ) + phi3 (w - Δ) - 2 * phi3 w)

lemma max_zero_eq_half_add_abs (u : ℝ) : max (0 : ℝ) u = (u + |u|) / 2 := by
  rcases le_total 0 u with hu | hu
  · rw [max_eq_right hu, abs_of_nonneg hu]; ring
  · rw [max_eq_left hu, abs_of_nonpos hu]; ring

lemma tent_eq_abs_combo {Δ : ℝ} (hΔ : 0 ≤ Δ) (w : ℝ) :
    max (0 : ℝ) (Δ - |w|) = (|w + Δ| + |w - Δ| - 2 * |w|) / 2 := by
  rcases le_total w (-Δ) with hw1 | hw1
  · rw [abs_of_nonpos (show w + Δ ≤ 0 by linarith), abs_of_nonpos (show w - Δ ≤ 0 by linarith),
      abs_of_nonpos (show w ≤ 0 by linarith), max_eq_left (by linarith)]
    ring
  · rcases le_total w 0 with hw2 | hw2
    · rw [abs_of_nonneg (show 0 ≤ w + Δ by linarith), abs_of_nonpos (show w - Δ ≤ 0 by linarith),
        abs_of_nonpos hw2, max_eq_right (by linarith)]
      ring
    · rcases le_total w Δ with hw3 | hw3
      · rw [abs_of_nonneg (show 0 ≤ w + Δ by linarith), abs_of_nonpos (show w - Δ ≤ 0 by linarith),
          abs_of_nonneg hw2, max_eq_right (by linarith)]
        ring
      · rw [abs_of_nonneg (show 0 ≤ w + Δ by linarith), abs_of_nonneg (show 0 ≤ w - Δ by linarith),
          abs_of_nonneg hw2, max_eq_left (by linarith)]
        ring

lemma hasDerivAt_psi1 (Δ t : ℝ) : HasDerivAt (psi1 Δ) (ramp Δ 0 t) t := by
  unfold psi1
  have h1 := hasDerivAt_phi2 t
  have h2 : HasDerivAt (fun x => phi2 (x - Δ)) (2 * |t - Δ|) t := by
    simpa [Function.comp_def] using (hasDerivAt_phi2 (t - Δ)).comp t ((hasDerivAt_id' t).sub_const Δ)
  have h3 := ((h1.fun_sub h2).const_mul (1 / 4 : ℝ)).fun_add ((hasDerivAt_id' t).const_mul (Δ / 2))
  have hval : (1 / 4 : ℝ) * (2 * |t| - 2 * |t - Δ|) + Δ / 2 * 1 = ramp Δ 0 t := by
    unfold ramp
    rw [sub_zero, max_zero_eq_half_add_abs t, max_zero_eq_half_add_abs (t - Δ)]
    ring
  exact h3.congr_deriv hval

lemma continuous_psi1 (Δ : ℝ) : Continuous (psi1 Δ) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_psi1 Δ t).continuousAt

lemma hasDerivAt_psi2 (Δ t : ℝ) : HasDerivAt (psi2 Δ) (psi1 Δ t) t := by
  unfold psi2
  have h1 := hasDerivAt_phi3 t
  have h2 : HasDerivAt (fun x => phi3 (x - Δ)) ((1 / 2 : ℝ) * phi2 (t - Δ)) t := by
    simpa [Function.comp_def] using (hasDerivAt_phi3 (t - Δ)).comp t ((hasDerivAt_id' t).sub_const Δ)
  have h3 := ((h1.fun_sub h2).const_mul (1 / 2 : ℝ)).fun_add ((hasDerivAt_pow 2 t).const_mul (Δ / 4))
  have hval : (1 / 2 : ℝ) * ((1 / 2 : ℝ) * phi2 t - (1 / 2 : ℝ) * phi2 (t - Δ)) +
      Δ / 4 * ((2 : ℕ) * t ^ (2 - 1)) = psi1 Δ t := by
    unfold psi1; push_cast; ring
  exact h3.congr_deriv hval

lemma hasDerivAt_tentAntideriv1 {Δ : ℝ} (hΔ : 0 ≤ Δ) (w : ℝ) :
    HasDerivAt (tentAntideriv1 Δ) (max (0 : ℝ) (Δ - |w|)) w := by
  unfold tentAntideriv1
  have h1 : HasDerivAt (fun x => phi2 (x + Δ)) (2 * |w + Δ|) w := by
    simpa [Function.comp_def] using (hasDerivAt_phi2 (w + Δ)).comp w ((hasDerivAt_id' w).add_const Δ)
  have h2 : HasDerivAt (fun x => phi2 (x - Δ)) (2 * |w - Δ|) w := by
    simpa [Function.comp_def] using (hasDerivAt_phi2 (w - Δ)).comp w ((hasDerivAt_id' w).sub_const Δ)
  have h3 := (hasDerivAt_phi2 w).const_mul 2
  have h4 := ((h1.fun_add h2).fun_sub h3).const_mul (1 / 4 : ℝ)
  have hval : (1 / 4 : ℝ) * (2 * |w + Δ| + 2 * |w - Δ| - 2 * (2 * |w|)) = max (0 : ℝ) (Δ - |w|) := by
    rw [tent_eq_abs_combo hΔ w]; ring
  exact h4.congr_deriv hval

lemma continuous_tentAntideriv1 (Δ : ℝ) : Continuous (tentAntideriv1 Δ) := by
  unfold tentAntideriv1
  have hc := continuous_phi2
  fun_prop

lemma hasDerivAt_tentAntideriv2 (Δ w : ℝ) :
    HasDerivAt (tentAntideriv2 Δ) (tentAntideriv1 Δ w) w := by
  unfold tentAntideriv2
  have h1 : HasDerivAt (fun x => phi3 (x + Δ)) ((1 / 2 : ℝ) * phi2 (w + Δ)) w := by
    simpa [Function.comp_def] using (hasDerivAt_phi3 (w + Δ)).comp w ((hasDerivAt_id' w).add_const Δ)
  have h2 : HasDerivAt (fun x => phi3 (x - Δ)) ((1 / 2 : ℝ) * phi2 (w - Δ)) w := by
    simpa [Function.comp_def] using (hasDerivAt_phi3 (w - Δ)).comp w ((hasDerivAt_id' w).sub_const Δ)
  have h3 := (hasDerivAt_phi3 w).const_mul 2
  have h4 := ((h1.fun_add h2).fun_sub h3).const_mul (1 / 2 : ℝ)
  have hval : (1 / 2 : ℝ) * ((1 / 2 : ℝ) * phi2 (w + Δ) + (1 / 2 : ℝ) * phi2 (w - Δ) -
      2 * ((1 / 2 : ℝ) * phi2 w)) = tentAntideriv1 Δ w := by
    unfold tentAntideriv1; ring
  exact h4.congr_deriv hval

/-- Integral of `tentGrid n d` over `[-2, 2]` equals `(2/n)^2` for `|d| < n` and `(2/n)^2 / 2` for `|d| = n`. -/
lemma integral_tentGrid_interior {n : ℕ} (hn : 2 ≤ n) {d : ℤ}
    (hd_lo : -(n : ℤ) < d) (hd_hi : d < (n : ℤ)) :
    ∫ t in (-2 : ℝ)..2, tentGrid n d t = (2 / (n : ℝ)) ^ 2 := by
  set Δ : ℝ := 2 / (n : ℝ)
  have hΔ_pos : 0 < Δ := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  have hd_le1 : -((n : ℝ) - 1) ≤ (d : ℝ) := by
    have h1 : (-(n : ℤ) + 1 : ℤ) ≤ d := by omega
    have h2 : ((-(n : ℤ) + 1 : ℤ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast h1
    push_cast at h2; linarith
  have hd_le2 : (d : ℝ) ≤ (n : ℝ) - 1 := by
    have h1 : d ≤ ((n : ℤ) - 1 : ℤ) := by omega
    have h2 : (d : ℝ) ≤ (((n : ℤ) - 1 : ℤ) : ℝ) := by exact_mod_cast h1
    push_cast at h2; linarith
  have hlo : -2 + Δ ≤ (d : ℝ) * Δ := by
    have : (-((n : ℝ) - 1)) * Δ = -2 + Δ := by dsimp [Δ]; field_simp; ring
    nlinarith
  have hhi : (d : ℝ) * Δ ≤ 2 - Δ := by
    have : ((n : ℝ) - 1) * Δ = 2 - Δ := by dsimp [Δ]; field_simp
    nlinarith
  have hd : ∀ t ∈ Set.uIcc (-2 : ℝ) 2,
      HasDerivAt (fun t => tentAntideriv1 Δ (t - (d : ℝ) * Δ)) (tentGrid n d t) t := by
    intro t _
    simpa [Function.comp_def, tentGrid, Δ] using (hasDerivAt_tentAntideriv1 hΔ_pos.le (t - (d : ℝ) * Δ)).comp t
      ((hasDerivAt_id' t).sub_const ((d : ℝ) * Δ))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((continuous_tentGrid n d).intervalIntegrable _ _)]
  unfold tentAntideriv1 phi2
  rw [abs_of_nonneg (by linarith : 0 ≤ 2 - (d : ℝ) * Δ + Δ),
    abs_of_nonneg (by linarith : 0 ≤ 2 - (d : ℝ) * Δ - Δ),
    abs_of_nonneg (by linarith : 0 ≤ 2 - (d : ℝ) * Δ),
    abs_of_nonpos (by linarith : -2 - (d : ℝ) * Δ + Δ ≤ 0),
    abs_of_nonpos (by linarith : -2 - (d : ℝ) * Δ - Δ ≤ 0),
    abs_of_nonpos (by linarith : -2 - (d : ℝ) * Δ ≤ 0)]
  ring

lemma integral_tentGrid_pos_n {n : ℕ} (hn : 2 ≤ n) :
    ∫ t in (-2 : ℝ)..2, tentGrid n (n : ℤ) t = (1 / 2 : ℝ) * (2 / (n : ℝ)) ^ 2 := by
  set Δ : ℝ := 2 / (n : ℝ)
  have hΔ_pos : 0 < Δ := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  have hnΔ : ((n : ℤ) : ℝ) * Δ = 2 := by dsimp [Δ]; push_cast; field_simp
  have hΔ_le1 : Δ ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hn)
  have hd : ∀ t ∈ Set.uIcc (-2 : ℝ) 2,
      HasDerivAt (fun t => tentAntideriv1 Δ (t - ((n : ℤ) : ℝ) * Δ)) (tentGrid n (n : ℤ) t) t := by
    intro t _
    simpa [Function.comp_def, tentGrid, Δ] using (hasDerivAt_tentAntideriv1 hΔ_pos.le (t - ((n : ℤ) : ℝ) * Δ)).comp t
      ((hasDerivAt_id' t).sub_const (((n : ℤ) : ℝ) * Δ))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((continuous_tentGrid n (n : ℤ)).intervalIntegrable _ _)]
  unfold tentAntideriv1 phi2
  rw [hnΔ,
    abs_of_nonneg (by linarith : 0 ≤ (2 : ℝ) - 2 + Δ),
    abs_of_nonpos (by linarith : (2 : ℝ) - 2 - Δ ≤ 0),
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 - 2),
    abs_of_nonpos (by linarith : (-2 : ℝ) - 2 + Δ ≤ 0),
    abs_of_nonpos (by linarith : (-2 : ℝ) - 2 - Δ ≤ 0),
    abs_of_nonpos (by norm_num : (-2 : ℝ) - 2 ≤ 0)]
  ring

lemma integral_tentGrid_neg_n {n : ℕ} (hn : 2 ≤ n) :
    ∫ t in (-2 : ℝ)..2, tentGrid n (-(n : ℤ)) t = (1 / 2 : ℝ) * (2 / (n : ℝ)) ^ 2 := by
  set Δ : ℝ := 2 / (n : ℝ)
  have hΔ_pos : 0 < Δ := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  have hnΔ : ((-(n : ℤ)) : ℝ) * Δ = -2 := by dsimp [Δ]; push_cast; field_simp
  have hΔ_le1 : Δ ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hn)
  have hd : ∀ t ∈ Set.uIcc (-2 : ℝ) 2,
      HasDerivAt (fun t => tentAntideriv1 Δ (t - (-(n : ℤ) : ℝ) * Δ)) (tentGrid n (-(n : ℤ)) t) t := by
    intro t _
    simpa [Function.comp_def, tentGrid, Δ] using (hasDerivAt_tentAntideriv1 hΔ_pos.le (t - (-(n : ℤ) : ℝ) * Δ)).comp t
      ((hasDerivAt_id' t).sub_const ((-(n : ℤ) : ℝ) * Δ))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((continuous_tentGrid n (-(n : ℤ))).intervalIntegrable _ _)]
  unfold tentAntideriv1 phi2
  rw [hnΔ,
    abs_of_nonneg (by linarith : 0 ≤ (2 : ℝ) - (-2) + Δ),
    abs_of_nonneg (by linarith : 0 ≤ (2 : ℝ) - (-2) - Δ),
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 - (-2)),
    abs_of_nonneg (by linarith : 0 ≤ (-2 : ℝ) - (-2) + Δ),
    abs_of_nonpos (by linarith : (-2 : ℝ) - (-2) - Δ ≤ 0),
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ -2 - (-2))]
  ring

lemma overlapLag_le_maxOverlap_interior {N n : ℕ} (hN : 1 ≤ N) (hn : 2 ≤ n)
    (A B : Finset ℤ) {d : ℤ} (hd_lo : -(n : ℤ) < d) (hd_hi : d < (n : ℤ)) :
    overlapLag N n A B d ≤ (MaxOverlap A B : ℝ) / (N : ℝ) := by
  unfold overlapLag
  have hle : ∫ t in (-2 : ℝ)..2, tentGrid n d t * Lambda N A B t ≤
      ∫ t in (-2 : ℝ)..2, tentGrid n d t * ((MaxOverlap A B : ℝ) / (N : ℝ)) := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      (((continuous_tentGrid n d).mul (continuous_Lambda N A B)).intervalIntegrable _ _)
      (((continuous_tentGrid n d).mul continuous_const).intervalIntegrable _ _) fun t _ => ?_
    exact mul_le_mul_of_nonneg_left (Lambda_le_maxOverlap_div hN A B t) (tentGrid_nonneg n d t)
  rw [intervalIntegral.integral_mul_const, integral_tentGrid_interior hn hd_lo hd_hi] at hle
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have h1 : ((n : ℝ) / 2) ^ 2 * ((2 / (n : ℝ)) ^ 2 * ((MaxOverlap A B : ℝ) / (N : ℝ))) =
      (MaxOverlap A B : ℝ) / (N : ℝ) := by field_simp
  nlinarith

lemma overlapLag_le_maxOverlap_boundary {N n : ℕ} (hN : 1 ≤ N) (hn : 2 ≤ n)
    (A B : Finset ℤ) {d : ℤ} (hd : d = (n : ℤ) ∨ d = -(n : ℤ)) :
    overlapLag N n A B d ≤ (1 / 2 : ℝ) * ((MaxOverlap A B : ℝ) / (N : ℝ)) := by
  unfold overlapLag
  have hle : ∫ t in (-2 : ℝ)..2, tentGrid n d t * Lambda N A B t ≤
      ∫ t in (-2 : ℝ)..2, tentGrid n d t * ((MaxOverlap A B : ℝ) / (N : ℝ)) := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      (((continuous_tentGrid n d).mul (continuous_Lambda N A B)).intervalIntegrable _ _)
      (((continuous_tentGrid n d).mul continuous_const).intervalIntegrable _ _) fun t _ => ?_
    exact mul_le_mul_of_nonneg_left (Lambda_le_maxOverlap_div hN A B t) (tentGrid_nonneg n d t)
  rw [intervalIntegral.integral_mul_const] at hle
  have hint : ∫ t in (-2 : ℝ)..2, tentGrid n d t = (1 / 2 : ℝ) * (2 / (n : ℝ)) ^ 2 := by
    rcases hd with rfl | rfl
    · exact integral_tentGrid_pos_n hn
    · exact integral_tentGrid_neg_n hn
  rw [hint] at hle
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have h1 : ((n : ℝ) / 2) ^ 2 * (((1 / 2 : ℝ) * (2 / (n : ℝ)) ^ 2) * ((MaxOverlap A B : ℝ) / (N : ℝ))) =
      (1 / 2 : ℝ) * ((MaxOverlap A B : ℝ) / (N : ℝ)) := by field_simp
  nlinarith

/-! ### 2. Exact Cell-Average Tent Identity (`sum_integral_binF_mul_binG_eq`) -/

lemma ramp_sub_shift_eq (h α Δ z : ℝ) :
    ramp h α z - ramp h α (z - Δ) = ramp Δ 0 (z - α) - ramp Δ 0 (z - (α + h)) := by
  unfold ramp
  simp only [sub_zero]
  have e1 : z - Δ - α = z - α - Δ := by ring
  have e2 : z - α - Δ - h = z - (α + h) - Δ := by ring
  have e3 : z - α - h = z - (α + h) := by ring
  rw [e1, e2, e3]
  ring

lemma integral_ramp_mul_ramp {Δ p q : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1)
    (hp : -3 ≤ p ∧ p ≤ 3) (_hq : -3 ≤ q ∧ q ≤ 3) :
    ∫ z in (-4 : ℝ)..4, ramp Δ 0 (z - p) * ramp Δ 0 (z - q) =
      Δ * psi1 Δ (4 - q) + psi2 Δ (p - q) - psi2 Δ (p - q + Δ) := by
  let f : ℝ → ℝ := fun z => ramp Δ 0 (z - p) * ramp Δ 0 (z - q)
  have hf_cont : Continuous f := by
    dsimp [f]; exact ((continuous_ramp Δ 0).comp (continuous_id.sub continuous_const)).mul
      ((continuous_ramp Δ 0).comp (continuous_id.sub continuous_const))
  have hs1 : ∫ z in (-4 : ℝ)..4, f z = (∫ z in (-4 : ℝ)..p, f z) + ∫ z in p..4, f z :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)).symm
  have hs2 : ∫ z in p..4, f z = (∫ z in p..(p + Δ), f z) + ∫ z in (p + Δ)..4, f z :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)).symm
  have hz1 : ∫ z in (-4 : ℝ)..p, f z = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro z hz
      rw [Set.uIcc_of_le (by linarith [hp.1])] at hz
      dsimp [f]
      rw [ramp_eq_zero_of_le hΔ0 (by linarith [hz.2]), zero_mul]
  have hm : ∫ z in p..(p + Δ), f z =
      Δ * psi1 Δ (p + Δ - q) - psi2 Δ (p + Δ - q) + psi2 Δ (p - q) := by
    have hcongr : ∫ z in p..(p + Δ), f z = ∫ z in p..(p + Δ), (z - p) * ramp Δ 0 (z - q) := by
      refine intervalIntegral.integral_congr fun z hz => ?_
      rw [Set.uIcc_of_le (by linarith)] at hz
      dsimp [f]; unfold ramp
      rw [max_eq_right (by linarith [hz.1]), max_eq_left (by linarith [hz.2]), sub_zero, sub_zero]
    rw [hcongr]
    have hd : ∀ z ∈ Set.uIcc p (p + Δ),
        HasDerivAt (fun z => (z - p) * psi1 Δ (z - q) - psi2 Δ (z - q))
          ((z - p) * ramp Δ 0 (z - q)) z := by
      intro z _
      have hd1 : HasDerivAt (fun z => psi1 Δ (z - q)) (ramp Δ 0 (z - q)) z := by
        simpa [Function.comp_def] using (hasDerivAt_psi1 Δ (z - q)).comp z ((hasDerivAt_id' z).sub_const q)
      have hd2 : HasDerivAt (fun z => psi2 Δ (z - q)) (psi1 Δ (z - q)) z := by
        simpa [Function.comp_def] using (hasDerivAt_psi2 Δ (z - q)).comp z ((hasDerivAt_id' z).sub_const q)
      have hd3 := (((hasDerivAt_id' z).sub_const p).fun_mul hd1).fun_sub hd2
      have hval : 1 * psi1 Δ (z - q) + (z - p) * ramp Δ 0 (z - q) - psi1 Δ (z - q) =
          (z - p) * ramp Δ 0 (z - q) := by ring
      exact hd3.congr_deriv hval
    have hc : Continuous (fun z => (z - p) * ramp Δ 0 (z - q)) := by
      exact (continuous_id.sub continuous_const).mul
        ((continuous_ramp Δ 0).comp (continuous_id.sub continuous_const))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
    ring
  have hr : ∫ z in (p + Δ)..4, f z = Δ * psi1 Δ (4 - q) - Δ * psi1 Δ (p + Δ - q) := by
    have hcongr : ∫ z in (p + Δ)..4, f z = ∫ z in (p + Δ)..4, Δ * ramp Δ 0 (z - q) := by
      refine intervalIntegral.integral_congr fun z hz => ?_
      rw [Set.uIcc_of_le (by linarith [hp.2])] at hz
      dsimp [f]
      rw [ramp_eq_h_of_ge hΔ0 (by linarith [hz.1])]
    rw [hcongr]
    have hd : ∀ z ∈ Set.uIcc (p + Δ) 4,
        HasDerivAt (fun z => Δ * psi1 Δ (z - q)) (Δ * ramp Δ 0 (z - q)) z := by
      intro z _
      have hd1 : HasDerivAt (fun z => psi1 Δ (z - q)) (ramp Δ 0 (z - q)) z := by
        simpa [Function.comp_def] using (hasDerivAt_psi1 Δ (z - q)).comp z ((hasDerivAt_id' z).sub_const q)
      exact hd1.const_mul Δ
    have hc : Continuous (fun z => Δ * ramp Δ 0 (z - q)) :=
      continuous_const.mul ((continuous_ramp Δ 0).comp (continuous_id.sub continuous_const))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  rw [hs1, hs2, hz1, hm, hr]
  have heq : p + Δ - q = p - q + Δ := by ring
  rw [heq]
  ring

lemma integral_double_tent {Δ α1 β1 α2 β2 : ℝ} (hΔ : 0 ≤ Δ) :
    ∫ x in α1..β1, (∫ y in α2..β2, max (0 : ℝ) (Δ - |x - y|)) =
      tentAntideriv2 Δ (β1 - α2) - tentAntideriv2 Δ (β1 - β2) -
      tentAntideriv2 Δ (α1 - α2) + tentAntideriv2 Δ (α1 - β2) := by
  have hinner : ∀ x, ∫ y in α2..β2, max (0 : ℝ) (Δ - |x - y|) =
      tentAntideriv1 Δ (x - α2) - tentAntideriv1 Δ (x - β2) := by
    intro x
    have hd : ∀ y ∈ Set.uIcc α2 β2,
        HasDerivAt (fun y => -tentAntideriv1 Δ (x - y)) (max (0 : ℝ) (Δ - |x - y|)) y := by
      intro y _
      have h1 : HasDerivAt (fun y => x - y) (-1) y := by
        simpa using (hasDerivAt_const y x).fun_sub (hasDerivAt_id' y)
      have h2 := ((hasDerivAt_tentAntideriv1 hΔ (x - y)).comp y h1).fun_neg
      simpa [Function.comp_def] using h2
    have hc : Continuous (fun y => max (0 : ℝ) (Δ - |x - y|)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
    ring
  simp_rw [hinner]
  have hd : ∀ x ∈ Set.uIcc α1 β1,
      HasDerivAt (fun x => tentAntideriv2 Δ (x - α2) - tentAntideriv2 Δ (x - β2))
        (tentAntideriv1 Δ (x - α2) - tentAntideriv1 Δ (x - β2)) x := by
    intro x _
    have h1 : HasDerivAt (fun x => tentAntideriv2 Δ (x - α2)) (tentAntideriv1 Δ (x - α2)) x := by
      simpa [Function.comp_def] using (hasDerivAt_tentAntideriv2 Δ (x - α2)).comp x ((hasDerivAt_id' x).sub_const α2)
    have h2 : HasDerivAt (fun x => tentAntideriv2 Δ (x - β2)) (tentAntideriv1 Δ (x - β2)) x := by
      simpa [Function.comp_def] using (hasDerivAt_tentAntideriv2 Δ (x - β2)).comp x ((hasDerivAt_id' x).sub_const β2)
    exact h1.fun_sub h2
  have hc : Continuous (fun x => tentAntideriv1 Δ (x - α2) - tentAntideriv1 Δ (x - β2)) := by
    have hc1 := continuous_tentAntideriv1 Δ
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  ring

lemma psi2_sub_eq_neg_tentAntideriv2 (Δ w : ℝ) :
    psi2 Δ w - psi2 Δ (w + Δ) = -tentAntideriv2 Δ w - (Δ ^ 2 / 2) * w - Δ ^ 3 / 4 := by
  unfold psi2 tentAntideriv2
  have e : w + Δ - Δ = w := by ring
  rw [e]
  ring

lemma integral_ramp_diff_prod_eq_double_tent {Δ α1 β1 α2 β2 : ℝ}
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1)
    (hα1 : -3 ≤ α1 ∧ α1 ≤ 3) (hβ1 : -3 ≤ β1 ∧ β1 ≤ 3)
    (hα2 : -3 ≤ α2 ∧ α2 ≤ 3) (hβ2 : -3 ≤ β2 ∧ β2 ≤ 3) :
    ∫ z in (-4 : ℝ)..4,
        (ramp Δ 0 (z - α1) - ramp Δ 0 (z - β1)) * (ramp Δ 0 (z - α2) - ramp Δ 0 (z - β2)) =
      ∫ x in α1..β1, (∫ y in α2..β2, max (0 : ℝ) (Δ - |x - y|)) := by
  have hexp : (fun z => (ramp Δ 0 (z - α1) - ramp Δ 0 (z - β1)) *
      (ramp Δ 0 (z - α2) - ramp Δ 0 (z - β2))) =
      fun z => (ramp Δ 0 (z - α1) * ramp Δ 0 (z - α2) - ramp Δ 0 (z - α1) * ramp Δ 0 (z - β2)) -
               (ramp Δ 0 (z - β1) * ramp Δ 0 (z - α2) - ramp Δ 0 (z - β1) * ramp Δ 0 (z - β2)) := by
    ext z; ring
  have hc : ∀ p q : ℝ, IntervalIntegrable
      (fun z => ramp Δ 0 (z - p) * ramp Δ 0 (z - q)) volume (-4) 4 := fun p q => by
    have hcont : Continuous (fun z => ramp Δ 0 (z - p) * ramp Δ 0 (z - q)) :=
      ((continuous_ramp Δ 0).comp (continuous_id.sub continuous_const)).mul
        ((continuous_ramp Δ 0).comp (continuous_id.sub continuous_const))
    exact hcont.intervalIntegrable _ _
  rw [hexp,
    intervalIntegral.integral_sub ((hc α1 α2).sub (hc α1 β2)) ((hc β1 α2).sub (hc β1 β2)),
    intervalIntegral.integral_sub (hc α1 α2) (hc α1 β2),
    intervalIntegral.integral_sub (hc β1 α2) (hc β1 β2),
    integral_ramp_mul_ramp hΔ0 hΔ1 hα1 hα2,
    integral_ramp_mul_ramp hΔ0 hΔ1 hα1 hβ2,
    integral_ramp_mul_ramp hΔ0 hΔ1 hβ1 hα2,
    integral_ramp_mul_ramp hΔ0 hΔ1 hβ1 hβ2,
    integral_double_tent hΔ0]
  have h1 := psi2_sub_eq_neg_tentAntideriv2 Δ (α1 - α2)
  have h2 := psi2_sub_eq_neg_tentAntideriv2 Δ (α1 - β2)
  have h3 := psi2_sub_eq_neg_tentAntideriv2 Δ (β1 - α2)
  have h4 := psi2_sub_eq_neg_tentAntideriv2 Δ (β1 - β2)
  linarith

/-- Sum of adjacent unit-interval integrals over `Finset.Icc a b` (`a ≤ b + 1`). -/
lemma sum_Icc_integral_unit {g : ℝ → ℝ} (hg : Continuous g) :
    ∀ (a b : ℕ), a ≤ b + 1 →
      ∑ i ∈ Finset.Icc a b, (∫ u in (0 : ℝ)..1, g ((i : ℝ) + u)) =
        ∫ s in (a : ℝ)..((b : ℝ) + 1), g s
  | a, 0, hab => by
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have ha0 : a = 0 := by omega
      subst ha0
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_zero, zero_add]
  | a, b + 1, hab => by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hle : a ≤ b + 1 := by omega
      have hsplit : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), sum_Icc_integral_unit hg a b hle]
      have hsh : ∫ u in (0 : ℝ)..1, g (((b + 1 : ℕ) : ℝ) + u) =
          ∫ s in ((b : ℝ) + 1)..((b + 1 : ℕ) : ℝ) + 1, g s := by
        rw [intervalIntegral.integral_comp_add_left g (((b + 1 : ℕ) : ℝ))]
        push_cast; simp
      rw [hsh, add_comm]
      push_cast
      exact intervalIntegral.integral_add_adjacent_intervals
        (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

/-- **Exact Cell-Average Tent Identity**: for every lag $d \in \mathbb{Z}$ with $|d| \le n$,
$\sum_{k - i = d} \int_0^1 4\,\mathrm{binF}_i(u)\,\mathrm{binG}_k(u)\,du = 2 n\,\mathrm{overlapLag}(d)$. -/
theorem sum_integral_binF_mul_binG_eq {N n : ℕ} (hN : 1 ≤ N) (hn : 2 ≤ n)
    {A B : Finset ℤ} (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * N))
    {d : ℤ} (hd_lo : -(n : ℤ) ≤ d) (hd_hi : d ≤ (n : ℤ)) :
    ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
      (if (k : ℤ) - (i : ℤ) = d then ∫ u in (0 : ℝ)..1, 4 * binF N n A i u * binG N n B k u else 0) =
      2 * (n : ℝ) * overlapLag N n A B (-d) := by
  set Δ : ℝ := 2 / (n : ℝ)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hΔ_pos : 0 < Δ := by positivity
  have hΔ_le1 : Δ ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hn)
  have hA : A ⊆ Finset.Icc (1 : ℤ) (2 * N) := hunion ▸ Finset.subset_union_left
  have hB : B ⊆ Finset.Icc (1 : ℤ) (2 * N) := hunion ▸ Finset.subset_union_right
  -- Collapse inner sum over k to i0..i1 where i0 = (-d).toNat, i1 = (n - d).toNat
  let i0 : ℕ := (-d).toNat
  let i1 : ℕ := min n ((n : ℤ) - d).toNat
  have hi0_le_i1 : i0 ≤ i1 := by omega
  have hi1_le_n : i1 ≤ n := by omega
  have hcollapse : ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
      (if (k : ℤ) - (i : ℤ) = d then ∫ u in (0 : ℝ)..1, 4 * binF N n A i u * binG N n B k u else 0) =
      ∑ i ∈ Finset.Icc i0 i1,
        ∫ u in (0 : ℝ)..1, 4 * binF N n A i u * binG N n B ((i : ℤ) + d).toNat u := by
    rw [← Finset.sum_subset (show Finset.Icc i0 i1 ⊆ Finset.range (n + 1) by
      intro i hi; simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢; omega)]
    · refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.mem_Icc] at hi
      let k0 : ℕ := ((i : ℤ) + d).toNat
      have hk0_mem : k0 ∈ Finset.range (n + 1) := by
        simp only [Finset.mem_range]; omega
      rw [Finset.sum_eq_single k0]
      · have hk0_eq : (k0 : ℤ) - (i : ℤ) = d := by
          dsimp [k0]
          have hnn : 0 ≤ (i : ℤ) + d := by dsimp [i0] at hi; omega
          have hk0 : (((i : ℤ) + d).toNat : ℤ) = (i : ℤ) + d := Int.toNat_of_nonneg hnn
          omega
        simp [hk0_eq]; rfl
      · intro k _ hkne
        have hne : (k : ℤ) - (i : ℤ) ≠ d := by omega
        simp [hne]
      · intro hnot; exact absurd hk0_mem hnot
    · intro i hi hnot
      simp only [Finset.mem_range, Finset.mem_Icc, not_and_or] at hi hnot
      refine Finset.sum_eq_zero fun k hk => ?_
      simp only [Finset.mem_range] at hk
      have hne : (k : ℤ) - (i : ℤ) ≠ d := by omega
      simp [hne]
  rw [hcollapse]
  -- Expand binF and binG via stepFAntideriv = ∑ ramp
  let cellDiff (j : ℤ) (z : ℝ) : ℝ :=
    ramp (1 / (N : ℝ)) (cellLeft N j) z - ramp (1 / (N : ℝ)) (cellLeft N j) (z - Δ)
  have hbinF_eq : ∀ (S : Finset ℤ) (m : ℕ) (u : ℝ),
      binF N n S m u = ((n : ℝ) / 2) * ∑ j ∈ S, cellDiff j (-1 + ((m : ℝ) + u) * Δ) := by
    intro S m u
    unfold binF
    rw [integral_stepF_eq_antideriv_sub hN S (binLeft_le_binRight (by omega) m u)]
    unfold stepFAntideriv binLeft binRight
    rw [← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [cellDiff, Δ]
    have e : -1 + ((m : ℝ) - 1 + u) * (2 / (n : ℝ)) = -1 + ((m : ℝ) + u) * (2 / (n : ℝ)) - 2 / (n : ℝ) := by ring
    rw [e]
  have hprod_sum : ∀ (i : ℕ), i ∈ Finset.Icc i0 i1 →
      (∫ u in (0 : ℝ)..1, 4 * binF N n A i u * binG N n B ((i : ℤ) + d).toNat u) =
      (n : ℝ) ^ 2 * ∑ a ∈ A, ∑ b ∈ B,
        ∫ u in (0 : ℝ)..1, cellDiff a (-1 + ((i : ℝ) + u) * Δ) *
          cellDiff b (-1 + ((i : ℝ) + u + (d : ℝ)) * Δ) := by
    intro i hi
    simp only [Finset.mem_Icc] at hi
    have hk_cast : ((((i : ℤ) + d).toNat : ℕ) : ℝ) = (i : ℝ) + (d : ℝ) := by
      have hnn : 0 ≤ (i : ℤ) + d := by omega
      have h1 : (((i : ℤ) + d).toNat : ℤ) = (i : ℤ) + d := Int.toNat_of_nonneg hnn
      exact_mod_cast h1
    have hcongr : (fun u => 4 * binF N n A i u * binG N n B ((i : ℤ) + d).toNat u) =
        fun u => ∑ a ∈ A, ∑ b ∈ B, (n : ℝ) ^ 2 *
          (cellDiff a (-1 + ((i : ℝ) + u) * Δ) *
           cellDiff b (-1 + ((i : ℝ) + u + (d : ℝ)) * Δ)) := by
      ext u
      unfold binG
      change 4 * binF N n A i u * binF N n B ((i : ℤ) + d).toNat u = _
      rw [hbinF_eq A i u, hbinF_eq B _ u, hk_cast]
      have h1 : 4 * (((n : ℝ) / 2) * ∑ a ∈ A, cellDiff a (-1 + ((i : ℝ) + u) * Δ)) *
          (((n : ℝ) / 2) * ∑ b ∈ B, cellDiff b (-1 + (((i : ℝ) + (d : ℝ)) + u) * Δ)) =
          (n : ℝ) ^ 2 * ((∑ a ∈ A, cellDiff a (-1 + ((i : ℝ) + u) * Δ)) *
            (∑ b ∈ B, cellDiff b (-1 + ((i : ℝ) + u + (d : ℝ)) * Δ))) := by
        have e : (i : ℝ) + (d : ℝ) + u = (i : ℝ) + u + (d : ℝ) := by ring
        rw [e]; ring
      rw [h1, Finset.sum_mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
    rw [hcongr, intervalIntegral.integral_finsetSum]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [intervalIntegral.integral_finsetSum, Finset.mul_sum]
      · refine Finset.sum_congr rfl fun b _ => ?_
        rw [intervalIntegral.integral_const_mul]
      · intro b _
        have hc : Continuous (fun u => (n : ℝ) ^ 2 *
            (cellDiff a (-1 + ((i : ℝ) + u) * Δ) *
             cellDiff b (-1 + ((i : ℝ) + u + (d : ℝ)) * Δ))) := by
          dsimp [cellDiff]; have hr1 := continuous_ramp (1 / (N : ℝ)) (cellLeft N a)
          have hr2 := continuous_ramp (1 / (N : ℝ)) (cellLeft N b); fun_prop
        exact hc.intervalIntegrable _ _
    · intro a _
      have hc : Continuous (fun u => ∑ b ∈ B, (n : ℝ) ^ 2 *
          (cellDiff a (-1 + ((i : ℝ) + u) * Δ) *
           cellDiff b (-1 + ((i : ℝ) + u + (d : ℝ)) * Δ))) := by
        dsimp [cellDiff]; have hr1 := continuous_ramp (1 / (N : ℝ)) (cellLeft N a)
        have hr2 := fun b => continuous_ramp (1 / (N : ℝ)) (cellLeft N b); fun_prop
      exact hc.intervalIntegrable _ _
  rw [Finset.sum_congr rfl hprod_sum, ← Finset.mul_sum, Finset.sum_comm]
  have hcomm_inner : ∑ a ∈ A, ∑ i ∈ Finset.Icc i0 i1, ∑ b ∈ B,
        (∫ u in (0 : ℝ)..1, cellDiff a (-1 + ((i : ℝ) + u) * Δ) *
          cellDiff b (-1 + ((i : ℝ) + u + (d : ℝ)) * Δ)) =
      ∑ a ∈ A, ∑ b ∈ B, ∑ i ∈ Finset.Icc i0 i1,
        (∫ u in (0 : ℝ)..1, cellDiff a (-1 + ((i : ℝ) + u) * Δ) *
          cellDiff b (-1 + ((i : ℝ) + u + (d : ℝ)) * Δ)) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hcomm_inner]
  -- Evaluate RHS via integral_mul_Lambda_eq_sum
  unfold overlapLag
  rw [integral_mul_Lambda_eq_sum hN hunion (tentGrid n (-d)) (continuous_tentGrid n (-d))]
  have hrhs_scale : 2 * (n : ℝ) * (((n : ℝ) / 2) ^ 2 *
      ∑ a ∈ A, ∑ b ∈ B, ∫ x in (cellLeft N a)..(cellRight N a),
        (∫ y in (cellLeft N b)..(cellRight N b), tentGrid n (-d) (x - y))) =
      (n : ℝ) ^ 2 * ∑ a ∈ A, ∑ b ∈ B, ((n : ℝ) / 2) *
        ∫ x in (cellLeft N a)..(cellRight N a),
          (∫ y in (cellLeft N b)..(cellRight N b), tentGrid n (-d) (x - y)) := by
    rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [hrhs_scale]
  congr 1
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  obtain ⟨ha1, _, ha3⟩ := cell_subset_Icc hN (hA ha)
  obtain ⟨hb1, _, hb3⟩ := cell_subset_Icc hN (hB hb)
  let g_ab : ℝ → ℝ := fun s =>
    cellDiff a (-1 + s * Δ) * cellDiff b (-1 + (s + (d : ℝ)) * Δ)
  have hg_cont : Continuous g_ab := by
    dsimp [g_ab, cellDiff]
    have hr1 := continuous_ramp (1 / (N : ℝ)) (cellLeft N a)
    have hr2 := continuous_ramp (1 / (N : ℝ)) (cellLeft N b)
    fun_prop
  have hsum_eq : ∑ x ∈ Finset.Icc i0 i1,
      (∫ u in (0 : ℝ)..1, cellDiff a (-1 + ((x : ℝ) + u) * Δ) *
        cellDiff b (-1 + ((x : ℝ) + u + (d : ℝ)) * Δ)) =
      ∫ s in (i0 : ℝ)..((i1 : ℝ) + 1), g_ab s :=
    sum_Icc_integral_unit hg_cont i0 i1 (by omega)
  rw [hsum_eq]
  -- Extend s-integral to [-3/(2/n), 5/(2/n)] i.e. z = -1 + s*Δ on [-4, 4]
  let sLo : ℝ := -3 / Δ
  let sHi : ℝ := 5 / Δ
  have hsLo_le : sLo ≤ (i0 : ℝ) := by
    have : sLo < 0 := div_neg_of_neg_of_pos (by norm_num) hΔ_pos
    have : (0 : ℝ) ≤ i0 := by positivity
    linarith
  have hsHi_ge : (i1 : ℝ) + 1 ≤ sHi := by
    have hi1_r : (i1 : ℝ) ≤ n := by exact_mod_cast hi1_le_n
    have : sHi = (5 / 2 : ℝ) * n := by dsimp [sHi, Δ]; field_simp
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hcell_zero_lo : ∀ {j : ℤ}, j ∈ Finset.Icc (1 : ℤ) (2 * N) → ∀ z ≤ -1, cellDiff j z = 0 := by
    intro j hj z hz
    obtain ⟨hj1, _, _⟩ := cell_subset_Icc hN hj
    dsimp [cellDiff]
    rw [ramp_eq_zero_of_le (by positivity) (hz.trans hj1),
      ramp_eq_zero_of_le (by positivity) (by linarith), sub_self]
  have hcell_zero_hi : ∀ {j : ℤ}, j ∈ Finset.Icc (1 : ℤ) (2 * N) → ∀ z, 1 + Δ ≤ z → cellDiff j z = 0 := by
    intro j hj z hz
    obtain ⟨_, _, hj3⟩ := cell_subset_Icc hN hj
    rw [cellRight_eq_cellLeft_add] at hj3
    dsimp [cellDiff]
    rw [ramp_eq_h_of_ge (by positivity) (by linarith),
      ramp_eq_h_of_ge (by positivity) (by linarith), sub_self]
  have hext_s : ∫ s in (i0 : ℝ)..((i1 : ℝ) + 1), g_ab s = ∫ s in sLo..sHi, g_ab s := by
    have h1 := (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) sLo (i0 : ℝ)) (hg_cont.intervalIntegrable (μ := volume) (i0 : ℝ) sHi)).symm
    have h2 := (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) (i0 : ℝ) ((i1 : ℝ) + 1))
      (hg_cont.intervalIntegrable (μ := volume) ((i1 : ℝ) + 1) sHi)).symm
    have hzL : ∫ s in sLo..(i0 : ℝ), g_ab s = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
      · simp
      · intro s hs
        rw [Set.uIcc_of_le hsLo_le] at hs
        dsimp [g_ab]
        by_cases hd0 : 0 ≤ d
        · have hi0_eq : (i0 : ℝ) = 0 := by dsimp [i0]; rw [Int.toNat_of_nonpos (by omega)]; simp
          have : -1 + s * Δ ≤ -1 := by
            have : s * Δ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith [hs.2, hi0_eq]) hΔ_pos.le
            linarith
          rw [hcell_zero_lo (hA ha) _ this, zero_mul]
        · have hi0_eq : (i0 : ℝ) = -(d : ℝ) := by
            have h1' : (i0 : ℤ) = -d := Int.toNat_of_nonneg (by omega)
            exact_mod_cast h1'
          have : -1 + (s + (d : ℝ)) * Δ ≤ -1 := by
            have : (s + (d : ℝ)) * Δ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith [hs.2, hi0_eq]) hΔ_pos.le
            linarith
          rw [hcell_zero_lo (hB hb) _ this, mul_zero]
    have hzR : ∫ s in ((i1 : ℝ) + 1)..sHi, g_ab s = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
      · simp
      · intro s hs
        rw [Set.uIcc_of_le hsHi_ge] at hs
        dsimp [g_ab]
        by_cases hd0 : d ≤ 0
        · have hi1_eq : (i1 : ℝ) = n := by
            have h1' : (i1 : ℤ) = n := by dsimp [i1]; omega
            exact_mod_cast h1'
          have : 1 + Δ ≤ -1 + s * Δ := by
            have hnΔ : (n : ℝ) * Δ = 2 := by dsimp [Δ]; field_simp
            have : ((n : ℝ) + 1) * Δ ≤ s * Δ := mul_le_mul_of_nonneg_right (by linarith [hs.1, hi1_eq]) hΔ_pos.le
            linarith
          rw [hcell_zero_hi (hA ha) _ this, zero_mul]
        · have hi1_eq : (i1 : ℝ) = (n : ℝ) - (d : ℝ) := by
            have h1' : (i1 : ℤ) = (n : ℤ) - d := by dsimp [i1]; omega
            exact_mod_cast h1'
          have : 1 + Δ ≤ -1 + (s + (d : ℝ)) * Δ := by
            have hnΔ : (n : ℝ) * Δ = 2 := by dsimp [Δ]; field_simp
            have : ((n : ℝ) + 1) * Δ ≤ (s + (d : ℝ)) * Δ :=
              mul_le_mul_of_nonneg_right (by linarith [hs.1, hi1_eq]) hΔ_pos.le
            linarith
          rw [hcell_zero_hi (hB hb) _ this, mul_zero]
    linarith
  rw [hext_s]
  -- Change of variables z = -1 + s * Δ (sLo -> -4, sHi -> 4)
  let h_z : ℝ → ℝ := fun z => cellDiff a z * cellDiff b (z + (d : ℝ) * Δ)
  have hhz_cont : Continuous h_z := by
    dsimp [h_z, cellDiff]
    have hr1 := continuous_ramp (1 / (N : ℝ)) (cellLeft N a)
    have hr2 := continuous_ramp (1 / (N : ℝ)) (cellLeft N b)
    fun_prop
  have hchg : ∫ s in sLo..sHi, g_ab s = ((n : ℝ) / 2) * ∫ z in (-4 : ℝ)..4, h_z z := by
    let Hz : ℝ → ℝ := fun z => ∫ w in (0 : ℝ)..z, h_z w
    have hHz_deriv : ∀ z, HasDerivAt Hz (h_z z) z := fun z =>
      intervalIntegral.integral_hasDerivAt_right (hhz_cont.intervalIntegrable 0 z)
        (hhz_cont.stronglyMeasurableAtFilter volume (nhds z)) hhz_cont.continuousAt
    have hd : ∀ s ∈ Set.uIcc sLo sHi,
        HasDerivAt (fun s => (1 / Δ) * Hz (-1 + s * Δ)) (g_ab s) s := by
      intro s _
      have h1 : HasDerivAt (fun s => -1 + s * Δ) Δ s := by
        simpa using ((hasDerivAt_id' s).mul_const Δ).const_add (-1)
      have h2 := ((hHz_deriv (-1 + s * Δ)).comp s h1).const_mul (1 / Δ)
      have hval : (1 / Δ) * (h_z (-1 + s * Δ) * Δ) = g_ab s := by
        dsimp [h_z, g_ab]
        have e : -1 + s * Δ + (d : ℝ) * Δ = -1 + (s + (d : ℝ)) * Δ := by ring
        rw [e]; field_simp
      exact h2.congr_deriv hval
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hg_cont.intervalIntegrable _ _)]
    have eL : -1 + sLo * Δ = -4 := by dsimp [sLo]; field_simp; ring
    have eR : -1 + sHi * Δ = 4 := by dsimp [sHi]; field_simp; ring
    have eInv : 1 / Δ = (n : ℝ) / 2 := by dsimp [Δ]; field_simp
    rw [eL, eR, eInv]
    have hsub : Hz 4 - Hz (-4) = ∫ z in (-4 : ℝ)..4, h_z z := by
      dsimp [Hz]
      have h := intervalIntegral.integral_add_adjacent_intervals
        (hhz_cont.intervalIntegrable (μ := volume) (-4) 0) (hhz_cont.intervalIntegrable (μ := volume) 0 4)
      have hsymm : ∫ w in (-4 : ℝ)..0, h_z w = -∫ w in (0 : ℝ)..(-4), h_z w :=
        intervalIntegral.integral_symm 0 (-4)
      linarith
    rw [← mul_sub, hsub]
  rw [hchg]
  congr 1
  -- Rewrite h_z via ramp_sub_shift_eq and apply integral_ramp_diff_prod_eq_double_tent
  have hhz_eq : (fun z => h_z z) = fun z =>
      (ramp Δ 0 (z - cellLeft N a) - ramp Δ 0 (z - cellRight N a)) *
      (ramp Δ 0 (z - (cellLeft N b - (d : ℝ) * Δ)) - ramp Δ 0 (z - (cellRight N b - (d : ℝ) * Δ))) := by
    ext z
    dsimp [h_z, cellDiff]
    rw [ramp_sub_shift_eq, ramp_sub_shift_eq, ← cellRight_eq_cellLeft_add, ← cellRight_eq_cellLeft_add]
    have e1 : z + (d : ℝ) * Δ - cellLeft N b = z - (cellLeft N b - (d : ℝ) * Δ) := by ring
    have e2 : z + (d : ℝ) * Δ - cellRight N b = z - (cellRight N b - (d : ℝ) * Δ) := by ring
    rw [e1, e2]
  have hd_abs : |(d : ℝ) * Δ| ≤ 2 := by
    have hd1 : -(n : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_lo
    have hd2 : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hd_hi
    have hnΔ : (n : ℝ) * Δ = 2 := by dsimp [Δ]; field_simp
    rw [abs_le]
    exact ⟨by nlinarith, by nlinarith⟩
  have hbd := abs_le.mp hd_abs
  rw [hhz_eq, integral_ramp_diff_prod_eq_double_tent hΔ_pos.le hΔ_le1
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩]
  -- Shift inner y-integral from [cellLeft b - d*Δ, cellRight b - d*Δ] to [cellLeft b, cellRight b]
  refine intervalIntegral.integral_congr fun x _ => ?_
  have hsh := intervalIntegral.integral_comp_sub_right
    (fun w => max (0 : ℝ) (Δ - |x - w|)) ((d : ℝ) * Δ) (a := cellLeft N b) (b := cellRight N b)
  rw [← hsh]
  refine intervalIntegral.integral_congr fun y _ => ?_
  dsimp [tentGrid, Δ]
  push_cast
  have e : x - (y - (d : ℝ) * (2 / (n : ℝ))) = x - y - -(d : ℝ) * (2 / (n : ℝ)) := by ring
  rw [e]

/-! ### 3. Symmetrized Cross-Correlation Subadditivity (`overlapLag_subadd_six`) -/

noncomputable def symLambda (N : ℕ) (A B : Finset ℤ) (t : ℝ) : ℝ :=
  Lambda N A B t + Lambda N A B (-t)

lemma continuous_symLambda (N : ℕ) (A B : Finset ℤ) : Continuous (symLambda N A B) :=
  (continuous_Lambda N A B).add ((continuous_Lambda N A B).comp continuous_neg)

lemma symLambda_nonneg (N : ℕ) (A B : Finset ℤ) (t : ℝ) : 0 ≤ symLambda N A B t :=
  add_nonneg (Lambda_nonneg N A B t) (Lambda_nonneg N A B (-t))

lemma symLambda_even (N : ℕ) (A B : Finset ℤ) (t : ℝ) :
    symLambda N A B (-t) = symLambda N A B t := by
  unfold symLambda; rw [neg_neg, add_comm]

/-- Integral representation $\Lambda(t) = \int_{-3}^3 f(x) g(x - t)\,dx$ for $|t| \le 2$. -/
lemma Lambda_eq_integral_shift {N : ℕ} (hN : 1 ≤ N) {A B : Finset ℤ}
    (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * N)) {t : ℝ} (ht : |t| ≤ 2) :
    Lambda N A B t = ∫ x in (-3 : ℝ)..3, stepF N A x * stepF N B (x - t) := by
  have hA : A ⊆ Finset.Icc (1 : ℤ) (2 * N) := hunion ▸ Finset.subset_union_left
  have hB : B ⊆ Finset.Icc (1 : ℤ) (2 * N) := hunion ▸ Finset.subset_union_right
  have ht_bd := abs_le.mp ht
  have hint_pair : ∀ (a b : ℤ), a ∈ A → b ∈ B →
      IntervalIntegrable (fun x =>
        (cellInterval N a).indicator (fun _ => (1 : ℝ)) x *
        (cellInterval N b).indicator (fun _ => (1 : ℝ)) (x - t)) volume (-3) 3 := by
    intro a b _ _
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    have heq : (fun x => (cellInterval N a).indicator (fun _ => (1 : ℝ)) x *
        (cellInterval N b).indicator (fun _ => (1 : ℝ)) (x - t)) =
        (Set.Ioc (max (cellLeft N a) (cellLeft N b + t))
                 (min (cellRight N a) (cellRight N b + t))).indicator (fun _ => (1 : ℝ)) := by
      ext x; unfold cellInterval
      by_cases h1 : x ∈ Set.Ioc (cellLeft N a) (cellRight N a) <;>
      by_cases h2 : x - t ∈ Set.Ioc (cellLeft N b) (cellRight N b)
      · have hm : x ∈ Set.Ioc (max (cellLeft N a) (cellLeft N b + t))
            (min (cellRight N a) (cellRight N b + t)) :=
          ⟨max_lt h1.1 (by linarith [h2.1]), le_min h1.2 (by linarith [h2.2])⟩
        simp [h1, h2, hm]
      · have hm : x ∉ Set.Ioc (max (cellLeft N a) (cellLeft N b + t))
            (min (cellRight N a) (cellRight N b + t)) := fun hm =>
          h2 ⟨by linarith [(max_lt_iff.mp hm.1).2], by linarith [(le_min_iff.mp hm.2).2]⟩
        simp [h1, h2, hm]
      · have hm : x ∉ Set.Ioc (max (cellLeft N a) (cellLeft N b + t))
            (min (cellRight N a) (cellRight N b + t)) := fun hm =>
          h1 ⟨(max_lt_iff.mp hm.1).1, (le_min_iff.mp hm.2).1⟩
        simp [h1, h2, hm]
      · have hm : x ∉ Set.Ioc (max (cellLeft N a) (cellLeft N b + t))
            (min (cellRight N a) (cellRight N b + t)) := fun hm =>
          h1 ⟨(max_lt_iff.mp hm.1).1, (le_min_iff.mp hm.2).1⟩
        simp [h1, h2, hm]
    rw [heq]
    exact (integrableOn_const (by simp)).indicator measurableSet_Ioc
  have hexp : (fun x => stepF N A x * stepF N B (x - t)) =
      fun x => ∑ a ∈ A, ∑ b ∈ B,
        (cellInterval N a).indicator (fun _ => (1 : ℝ)) x *
        (cellInterval N b).indicator (fun _ => (1 : ℝ)) (x - t) := by
    ext x; unfold stepF; rw [Finset.sum_mul_sum]
  rw [hexp, intervalIntegral.integral_finsetSum (fun a ha =>
    intervalIntegrable_finsetSum B (fun b hb => hint_pair a b ha hb))]
  unfold Lambda
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [intervalIntegral.integral_finsetSum (fun b hb => hint_pair a b ha hb)]
  refine Finset.sum_congr rfl fun b hb => ?_
  obtain ⟨ha1, _, ha3⟩ := cell_subset_Icc hN (hA ha)
  let L := max (cellLeft N a) (cellLeft N b + t)
  let R := min (cellRight N a) (cellRight N b + t)
  have heq : (fun x => (cellInterval N a).indicator (fun _ => (1 : ℝ)) x *
      (cellInterval N b).indicator (fun _ => (1 : ℝ)) (x - t)) =
      (Set.Ioc L R).indicator (fun _ => (1 : ℝ)) := by
    ext x; unfold cellInterval
    by_cases h1 : x ∈ Set.Ioc (cellLeft N a) (cellRight N a) <;>
    by_cases h2 : x - t ∈ Set.Ioc (cellLeft N b) (cellRight N b)
    · have hm : x ∈ Set.Ioc L R := ⟨max_lt h1.1 (by linarith [h2.1]), le_min h1.2 (by linarith [h2.2])⟩
      simp [h1, h2, hm]
    · have hm : x ∉ Set.Ioc L R := fun hm =>
        h2 ⟨by linarith [(max_lt_iff.mp hm.1).2], by linarith [(le_min_iff.mp hm.2).2]⟩
      simp [h1, h2, hm]
    · have hm : x ∉ Set.Ioc L R := fun hm => h1 ⟨(max_lt_iff.mp hm.1).1, (le_min_iff.mp hm.2).1⟩
      simp [h1, h2, hm]
    · have hm : x ∉ Set.Ioc L R := fun hm => h1 ⟨(max_lt_iff.mp hm.1).1, (le_min_iff.mp hm.2).1⟩
      simp [h1, h2, hm]
  have hsub : Set.Ioc L R ⊆ Set.Ioc (-3 : ℝ) 3 := fun x hx =>
    ⟨lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans hx.1.le),
     (hx.2.trans (min_le_left _ _)).trans (by linarith)⟩
  rw [heq, intervalIntegral.integral_of_le (by norm_num), setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_right.mpr hsub, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc]
  unfold tent
  dsimp [L, R]
  rw [cellRight_eq_cellLeft_add, cellRight_eq_cellLeft_add]
  have hdiff := cellLeft_sub_cellLeft N a b
  rcases le_total (cellLeft N a) (cellLeft N b + t) with hle | hge
  · rw [max_eq_right hle, min_eq_left (by linarith), abs_of_nonneg (by linarith [hdiff]), ← hdiff]
    have e : cellLeft N a + 1 / (N : ℝ) - (cellLeft N b + t) =
        1 / (N : ℝ) - (t - (cellLeft N a - cellLeft N b)) := by ring
    rw [e, max_comm]
  · rw [max_eq_left hge, min_eq_right (by linarith), abs_of_nonpos (by linarith [hdiff]), ← hdiff]
    have e : cellLeft N b + 1 / (N : ℝ) + t - cellLeft N a =
        1 / (N : ℝ) - -(t - (cellLeft N a - cellLeft N b)) := by ring
    rw [e, max_comm]

/-- Subadditivity $D(u + v) \le D(u) + D(v)$ for $u, v \ge 0$. -/
lemma symLambda_subadd {N : ℕ} (hN : 1 ≤ N) {A B : Finset ℤ}
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * N)) :
    ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      symLambda N A B (u + v) ≤ symLambda N A B u + symLambda N A B v := by
  intro u v hu hv
  by_cases huv : 2 ≤ u + v
  · unfold symLambda
    have h1 := Lambda_eq_zero_of_abs_ge_two hN hunion (t := u + v) (by rw [abs_of_nonneg (by linarith)]; exact huv)
    have h2 := Lambda_eq_zero_of_abs_ge_two hN hunion (t := -(u + v)) (by rw [abs_neg, abs_of_nonneg (by linarith)]; exact huv)
    rw [h1, h2, add_zero]
    exact add_nonneg (symLambda_nonneg N A B u) (symLambda_nonneg N A B v)
  · push Not at huv
    have hu2 : |u| ≤ 2 := by rw [abs_of_nonneg hu]; linarith
    have hv2 : |v| ≤ 2 := by rw [abs_of_nonneg hv]; linarith
    have huv2 : |u + v| ≤ 2 := by rw [abs_of_nonneg (by linarith)]; linarith
    have hint : ∀ (S1 S2 : Finset ℤ) (s1 s2 : ℝ),
        IntervalIntegrable (fun x => stepF N S1 (x + s1) * stepF N S2 (x + s2)) volume (-5) 5 := by
      intro S1 S2 s1 s2
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
      have hm1 : Measurable (fun x => stepF N S1 (x + s1)) :=
        (measurable_stepF N S1).comp (measurable_id.add_const s1)
      have hm2 : Measurable (fun x => stepF N S2 (x + s2)) :=
        (measurable_stepF N S2).comp (measurable_id.add_const s2)
      refine MeasureTheory.IntegrableOn.of_bound (by simp) (hm1.mul hm2).aestronglyMeasurable 1 ?_
      filter_upwards with x
      rcases stepF_mem_zero_one hN (S := S1) (x + s1) with h0 | h1 <;>
      rcases stepF_mem_zero_one hN (S := S2) (x + s2) with g0 | g1 <;>
      simp [*]
    have hshift_eq : ∀ (S1 S2 : Finset ℤ) (s1 s2 : ℝ), |s1| ≤ 2 → |s2| ≤ 2 →
        S1 ⊆ Finset.Icc (1 : ℤ) (2 * N) →
        ∫ x in (-5 : ℝ)..5, stepF N S1 (x + s1) * stepF N S2 (x + s2) =
          ∫ z in (-3 : ℝ)..3, stepF N S1 z * stepF N S2 (z - (s1 - s2)) := by
      intro S1 S2 s1 s2 hs1 _ hS1
      have hcomp := intervalIntegral.integral_comp_add_right
        (fun z => stepF N S1 z * stepF N S2 (z - (s1 - s2))) s1 (a := (-5 : ℝ)) (b := 5)
      have hcongr : (fun x => stepF N S1 (x + s1) * stepF N S2 (x + s1 - (s1 - s2))) =
          fun x => stepF N S1 (x + s1) * stepF N S2 (x + s2) := by
        ext x; have e : x + s1 - (s1 - s2) = x + s2 := by ring
        rw [e]
      rw [← hcongr, hcomp]
      have hs1_bd := abs_le.mp hs1
      let gz : ℝ → ℝ := fun z => stepF N S1 z * stepF N S2 (z - (s1 - s2))
      have hgz_int : ∀ a b : ℝ, a ≤ b → IntervalIntegrable gz volume a b := by
        intro a b hab
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
        have hm : Measurable gz :=
          (measurable_stepF N S1).mul ((measurable_stepF N S2).comp (measurable_id.sub_const _))
        refine MeasureTheory.IntegrableOn.of_bound (by simp) hm.aestronglyMeasurable 1 ?_
        filter_upwards with z
        dsimp [gz]
        rcases stepF_mem_zero_one hN (S := S1) z with h0 | h1 <;>
        rcases stepF_mem_zero_one hN (S := S2) (z - (s1 - s2)) with g0 | g1 <;>
        simp [*]
      have h1 := (intervalIntegral.integral_add_adjacent_intervals
        (hgz_int (-5 + s1) (-3) (by linarith)) (hgz_int (-3) (5 + s1) (by linarith))).symm
      have h2 := (intervalIntegral.integral_add_adjacent_intervals
        (hgz_int (-3) 3 (by norm_num)) (hgz_int 3 (5 + s1) (by linarith))).symm
      have hz0 : ∀ z, z ∉ Set.Ioc (-1 : ℝ) 1 → gz z = 0 := by
        intro z hz; dsimp [gz]
        have : stepF N S1 z = 0 := by
          unfold stepF; exact Finset.sum_eq_zero fun j hj =>
            Set.indicator_of_notMem (fun hzj => hz (cellInterval_subset_Ioc hN (hS1 hj) hzj)) _
        rw [this, zero_mul]
      have hzL : ∫ z in (-5 + s1)..(-3), gz z = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]; · simp
        intro z hz; rw [Set.uIcc_of_le (by linarith)] at hz
        exact hz0 z (fun h => by linarith [h.1, hz.2])
      have hzR : ∫ z in (3 : ℝ)..(5 + s1), gz z = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]; · simp
        intro z hz; rw [Set.uIcc_of_le (by linarith)] at hz
        exact hz0 z (fun h => by linarith [h.2, hz.1])
      linarith
    have hA : A ⊆ Finset.Icc (1 : ℤ) (2 * N) := hunion ▸ Finset.subset_union_left
    have hB : B ⊆ Finset.Icc (1 : ℤ) (2 * N) := hunion ▸ Finset.subset_union_right
    -- Express symLambda(u+v), symLambda(u), symLambda(v) on (-5)..5
    have hLHS : symLambda N A B (u + v) =
        ∫ x in (-5 : ℝ)..5,
          (stepF N A (x + u) * stepF N B (x - v) + stepF N B (x + u) * stepF N A (x - v)) := by
      have ex : (fun x => stepF N A (x + u) * stepF N B (x - v) + stepF N B (x + u) * stepF N A (x - v)) =
          fun x => stepF N A (x + u) * stepF N B (x + -v) + stepF N B (x + u) * stepF N A (x + -v) := by
        ext x; ring_nf
      rw [ex, intervalIntegral.integral_add (hint A B u (-v)) (hint B A u (-v))]
      have e1 := hshift_eq A B u (-v) hu2 (by rwa [abs_neg]) hA
      have e2 := hshift_eq A B (-v) u (by rwa [abs_neg]) hu2 hA
      have hcomm : ∫ x in (-5 : ℝ)..5, stepF N B (x + u) * stepF N A (x + -v) =
          ∫ x in (-5 : ℝ)..5, stepF N A (x + -v) * stepF N B (x + u) :=
        intervalIntegral.integral_congr fun x _ => mul_comm _ _
      simp only [sub_neg_eq_add] at e1
      have esub : -v - u = -(u + v) := by ring
      rw [esub] at e2
      unfold symLambda
      rw [Lambda_eq_integral_shift hN hunion huv2,
        Lambda_eq_integral_shift hN hunion (by rwa [abs_neg]), hcomm, e1, e2]
    have hRHS_u : symLambda N A B u =
        ∫ x in (-5 : ℝ)..5,
          (stepF N A (x + u) * stepF N B x + stepF N B (x + u) * stepF N A x) := by
      have hi1 := hint A B u 0
      have hi2 := hint B A u 0
      simp only [add_zero] at hi1 hi2
      rw [intervalIntegral.integral_add hi1 hi2]
      have e1 := hshift_eq A B u 0 hu2 (by norm_num) hA
      have e2 := hshift_eq A B 0 u (by norm_num) hu2 hA
      simp only [add_zero, sub_zero, zero_sub] at e1 e2
      have hcomm : ∫ x in (-5 : ℝ)..5, stepF N B (x + u) * stepF N A x =
          ∫ x in (-5 : ℝ)..5, stepF N A x * stepF N B (x + u) :=
        intervalIntegral.integral_congr fun x _ => mul_comm _ _
      unfold symLambda
      rw [Lambda_eq_integral_shift hN hunion hu2,
        Lambda_eq_integral_shift hN hunion (by rwa [abs_neg]), hcomm, e1, e2]
    have hRHS_v : symLambda N A B v =
        ∫ x in (-5 : ℝ)..5,
          (stepF N A x * stepF N B (x - v) + stepF N B x * stepF N A (x - v)) := by
      have hi1 := hint A B 0 (-v)
      have hi2 := hint B A 0 (-v)
      simp only [add_zero] at hi1 hi2
      have ex : (fun x => stepF N A x * stepF N B (x - v) + stepF N B x * stepF N A (x - v)) =
          fun x => stepF N A x * stepF N B (x + -v) + stepF N B x * stepF N A (x + -v) := by
        ext x; ring_nf
      rw [ex, intervalIntegral.integral_add hi1 hi2]
      have e1 := hshift_eq A B 0 (-v) (by norm_num) (by rwa [abs_neg]) hA
      have e2 := hshift_eq A B (-v) 0 (by rwa [abs_neg]) (by norm_num) hA
      simp only [add_zero, zero_sub, neg_neg, sub_zero] at e1 e2
      have hcomm : ∫ x in (-5 : ℝ)..5, stepF N B x * stepF N A (x + -v) =
          ∫ x in (-5 : ℝ)..5, stepF N A (x + -v) * stepF N B x :=
        intervalIntegral.integral_congr fun x _ => mul_comm _ _
      unfold symLambda
      rw [Lambda_eq_integral_shift hN hunion hv2,
        Lambda_eq_integral_shift hN hunion (by rwa [abs_neg]), hcomm, e1, e2]
    rw [hLHS, hRHS_u, hRHS_v]
    have hIL := (hint A B u (-v)).add (hint B A u (-v))
    have hIR1 := (hint A B u 0).add (hint B A u 0)
    have hIR2 := (hint A B 0 (-v)).add (hint B A 0 (-v))
    simp only [add_zero] at hIR1 hIR2
    have exL : (fun x => stepF N A (x + u) * stepF N B (x - v) + stepF N B (x + u) * stepF N A (x - v)) =
        fun x => stepF N A (x + u) * stepF N B (x + -v) + stepF N B (x + u) * stepF N A (x + -v) := by
      ext x; ring_nf
    have exR2 : (fun x => stepF N A x * stepF N B (x - v) + stepF N B x * stepF N A (x - v)) =
        fun x => stepF N A x * stepF N B (x + -v) + stepF N B x * stepF N A (x + -v) := by
      ext x; ring_nf
    rw [exL, exR2, ← intervalIntegral.integral_add hIR1 hIR2]
    refine intervalIntegral.integral_mono_on (by norm_num) hIL (hIR1.add hIR2) fun x _ => ?_
    have hs_le1 : ∀ y, stepF N A y + stepF N B y ≤ 1 := fun y => by
      rw [stepF_add_stepF_eq_indicator hN hdisj hunion y]
      by_cases hy : y ∈ Set.Ioc (-1 : ℝ) 1 <;> simp [hy]
    have h0 : ∀ S ⊆ Finset.Icc (1 : ℤ) (2 * N), ∀ y, y ∉ Set.Ioc (-1 : ℝ) 1 → stepF N S y = 0 := by
      intro S hS y hy; unfold stepF
      exact Finset.sum_eq_zero fun j hj =>
        Set.indicator_of_notMem (fun hyj => hy (cellInterval_subset_Ioc hN (hS hj) hyj)) _
    have hnn : ∀ S y, 0 ≤ stepF N S y := fun S y => by
      rcases stepF_mem_zero_one hN (S := S) y with h0' | h1' <;> linarith
    by_cases hx : x ∈ Set.Ioc (-1 : ℝ) 1
    · exact pointwise_binary_subadd
        (hnn A (x + u)) (hnn B (x + u)) (hs_le1 (x + u))
        (hnn A x) (hnn B x) (stepF_add_stepF_eq_one hN hdisj hunion hx)
        (hnn A (x + -v)) (hnn B (x + -v)) (hs_le1 (x + -v))
    · simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
      rcases hx with hle | hgt
      · have hyv : x + -v ∉ Set.Ioc (-1 : ℝ) 1 := fun h => by linarith [h.1]
        rw [h0 A hA (x + -v) hyv, h0 B hB (x + -v) hyv]
        have hrnn : 0 ≤ stepF N A (x + u) * stepF N B x + stepF N B (x + u) * stepF N A x :=
          add_nonneg (mul_nonneg (hnn _ _) (hnn _ _)) (mul_nonneg (hnn _ _) (hnn _ _))
        linarith
      · have hyu : x + u ∉ Set.Ioc (-1 : ℝ) 1 := fun h => by linarith [h.2]
        rw [h0 A hA (x + u) hyu, h0 B hB (x + u) hyu]
        have hrnn : 0 ≤ stepF N A x * stepF N B (x + -v) + stepF N B x * stepF N A (x + -v) :=
          add_nonneg (mul_nonneg (hnn _ _) (hnn _ _)) (mul_nonneg (hnn _ _) (hnn _ _))
        linarith

/-- Tent-averaged subadditivity recursion: for any continuous subadditive $D$ on $[0, \infty)$,
$\int_0^1 \int_0^1 D(k + u + v)\,dv\,du \le (k + 1) \int_0^1 \int_0^1 D(u + v)\,dv\,du$. -/
lemma double_unit_subadd_mul (D : ℝ → ℝ) (hD_cont : Continuous D)
    (hD_sub : ∀ u v, 0 ≤ u → 0 ≤ v → D (u + v) ≤ D u + D v) :
    ∀ k : ℕ, ∫ u in (0 : ℝ)..1, (∫ v in (0 : ℝ)..1, D ((k : ℝ) + u + v)) ≤
      ((k : ℝ) + 1) * ∫ u in (0 : ℝ)..1, (∫ v in (0 : ℝ)..1, D (u + v))
  | 0 => by simp
  | k + 1 => by
    have ih := double_unit_subadd_mul D hD_cont hD_sub k
    let J (m : ℕ) : ℝ := ∫ u in (0 : ℝ)..1, (∫ v in (0 : ℝ)..1, D ((m : ℝ) + u + v))
    have hstep : J (k + 1) ≤ J k + J 0 := by
      dsimp [J]
      have hinner_pt : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
          D (((k + 1 : ℕ) : ℝ) + u + v) ≤
            (∫ s in (0 : ℝ)..1, D ((k : ℝ) + u + s)) + (∫ w in (0 : ℝ)..1, D (v + w)) := by
        intro u hu v hv
        have hconst : ∫ _s in (0 : ℝ)..1, D (((k + 1 : ℕ) : ℝ) + u + v) =
            D (((k + 1 : ℕ) : ℝ) + u + v) := by simp [intervalIntegral.integral_const]
        rw [← hconst]
        have hc1' : Continuous (fun s => D ((k : ℝ) + u + s)) := by fun_prop
        have hc2' : Continuous (fun s => D (1 + v - s)) := by fun_prop
        have hle : ∫ s in (0 : ℝ)..1, D (((k + 1 : ℕ) : ℝ) + u + v) ≤
            ∫ s in (0 : ℝ)..1, (D ((k : ℝ) + u + s) + D (1 + v - s)) := by
          refine intervalIntegral.integral_mono_on (by norm_num)
            (continuous_const.intervalIntegrable _ _)
            ((hc1'.add hc2').intervalIntegrable _ _) fun s hs => ?_
          have h1 : 0 ≤ (k : ℝ) + u + s := by linarith [hu.1, hs.1, Nat.cast_nonneg (α := ℝ) k]
          have h2 : 0 ≤ 1 + v - s := by linarith [hv.1, hs.2]
          have hsum : ((k : ℝ) + u + s) + (1 + v - s) = ((k + 1 : ℕ) : ℝ) + u + v := by
            push_cast; ring
          simpa [hsum] using hD_sub _ _ h1 h2
        rw [intervalIntegral.integral_add
          (hc1'.intervalIntegrable _ _)
          (hc2'.intervalIntegrable _ _)] at hle
        have hflip : ∫ s in (0 : ℝ)..1, D (1 + v - s) = ∫ w in (0 : ℝ)..1, D (v + w) := by
          have h := intervalIntegral.integral_comp_sub_left (fun w => D (v + w)) 1 (a := (0 : ℝ)) (b := 1)
          norm_num at h
          have hc : ∫ s in (0 : ℝ)..1, D (1 + v - s) = ∫ s in (0 : ℝ)..1, D (v + (1 - s)) :=
            intervalIntegral.integral_congr fun s _ => by congr 1; ring
          have hsh := intervalIntegral.integral_comp_add_left D v (a := (0 : ℝ)) (b := 1)
          rw [add_zero] at hsh
          rw [hc, h, hsh]
        linarith
      have hcont_inner : ∀ m : ℕ, Continuous (fun u => ∫ v in (0 : ℝ)..1, D ((m : ℝ) + u + v)) := by
        intro m
        let D1 : ℝ → ℝ := fun t => ∫ x in (0 : ℝ)..t, D x
        have hD1_deriv : ∀ t, HasDerivAt D1 (D t) t := fun t =>
          intervalIntegral.integral_hasDerivAt_right (hD_cont.intervalIntegrable 0 t)
            (hD_cont.stronglyMeasurableAtFilter volume (nhds t)) hD_cont.continuousAt
        have hD1_cont : Continuous D1 := continuous_iff_continuousAt.mpr fun t => (hD1_deriv t).continuousAt
        have heq : (fun u => ∫ v in (0 : ℝ)..1, D ((m : ℝ) + u + v)) =
            fun u => D1 ((m : ℝ) + u + 1) - D1 ((m : ℝ) + u) := by
          ext u
          have hd : ∀ v ∈ Set.uIcc (0 : ℝ) 1,
              HasDerivAt (fun v => D1 ((m : ℝ) + u + v)) (D ((m : ℝ) + u + v)) v := by
            intro v _
            simpa [Function.comp_def] using (hD1_deriv ((m : ℝ) + u + v)).comp v ((hasDerivAt_id' v).const_add ((m : ℝ) + u))
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            ((hD_cont.comp (continuous_const.add continuous_id)).intervalIntegrable _ _)]
          simp
        rw [heq]; fun_prop
      have hv_step : ∀ u ∈ Set.Icc (0 : ℝ) 1,
          (∫ v in (0 : ℝ)..1, D (((k + 1 : ℕ) : ℝ) + u + v)) ≤
            (∫ s in (0 : ℝ)..1, D ((k : ℝ) + u + s)) +
            ∫ v in (0 : ℝ)..1, (∫ w in (0 : ℝ)..1, D (v + w)) := by
        intro u hu
        have hcu : Continuous (fun v => D (((k + 1 : ℕ) : ℝ) + u + v)) := by fun_prop
        have hc0 : Continuous (fun v => ∫ w in (0 : ℝ)..1, D (v + w)) := by simpa using hcont_inner 0
        have hc_rhs : Continuous (fun v => (∫ s in (0 : ℝ)..1, D ((k : ℝ) + u + s)) +
            ∫ w in (0 : ℝ)..1, D (v + w)) := continuous_const.add hc0
        have hle := intervalIntegral.integral_mono_on (by norm_num)
          (hcu.intervalIntegrable (μ := volume) 0 1)
          (hc_rhs.intervalIntegrable (μ := volume) 0 1)
          (fun v hv => hinner_pt u hu v hv)
        rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable 0 1)
          (hc0.intervalIntegrable 0 1),
          intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at hle
        exact hle
      have hc_hu_rhs : Continuous (fun u => (∫ s in (0 : ℝ)..1, D ((k : ℝ) + u + s)) +
          ∫ v in (0 : ℝ)..1, (∫ w in (0 : ℝ)..1, D (v + w))) :=
        (hcont_inner k).add continuous_const
      have hu_step := intervalIntegral.integral_mono_on (by norm_num)
        ((hcont_inner (k + 1)).intervalIntegrable (μ := volume) 0 1)
        (hc_hu_rhs.intervalIntegrable (μ := volume) 0 1) hv_step
      rw [intervalIntegral.integral_add ((hcont_inner k).intervalIntegrable 0 1)
        (continuous_const.intervalIntegrable 0 1),
        intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at hu_step
      simpa using hu_step
    have hgoal : J (k + 1) ≤ J k + J 0 := hstep
    dsimp [J] at hgoal ⊢
    simp only [Nat.cast_zero, zero_add] at hgoal
    push_cast at hgoal ⊢
    linarith

/-- **Exact Bernoulli Subadditivity on `overlapLag`**:
for every $1 \le j < n$, $S_j + S_{-j} \le 6 j S_0$. -/
theorem overlapLag_subadd_six {N n : ℕ} (hN : 1 ≤ N) (hn : 2 ≤ n)
    {A B : Finset ℤ} (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * N))
    {j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n) :
    overlapLag N n A B (j : ℤ) + overlapLag N n A B (-(j : ℤ)) ≤
      6 * (j : ℝ) * overlapLag N n A B 0 := by
  set Δ : ℝ := 2 / (n : ℝ)
  have hΔ_pos : 0 < Δ := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  let D : ℝ → ℝ := fun s => symLambda N A B (s * Δ)
  have hD_cont : Continuous D :=
    (continuous_symLambda N A B).comp (continuous_id.mul continuous_const)
  have hD_sub : ∀ u v, 0 ≤ u → 0 ≤ v → D (u + v) ≤ D u + D v := by
    intro u v hu hv
    dsimp [D]
    rw [add_mul]
    exact symLambda_subadd hN hdisj hunion (u * Δ) (v * Δ) (by positivity) (by positivity)
  -- Express overlapLag(j) + overlapLag(-j) in terms of double unit integral of D
  have hsym_j : overlapLag N n A B (j : ℤ) + overlapLag N n A B (-(j : ℤ)) =
      ((n : ℝ) / 2) ^ 2 * ∫ t in (-2 : ℝ)..2, tentGrid n (j : ℤ) t * symLambda N A B t := by
    unfold overlapLag symLambda
    rw [← mul_add]
    congr 1
    have hflip : ∫ t in (-2 : ℝ)..2, tentGrid n (-(j : ℤ)) t * Lambda N A B t =
        ∫ t in (-2 : ℝ)..2, tentGrid n (j : ℤ) t * Lambda N A B (-t) := by
      have h := intervalIntegral.integral_comp_neg
        (fun t => tentGrid n (-(j : ℤ)) t * Lambda N A B t) (a := (-2 : ℝ)) (b := 2)
      norm_num at h
      rw [← h]
      refine intervalIntegral.integral_congr fun t _ => ?_
      dsimp [tentGrid]
      push_cast
      have e : |-t - -(j : ℝ) * (2 / (n : ℝ))| = |t - (j : ℝ) * (2 / (n : ℝ))| := by
        rw [← abs_neg]; ring_nf
      rw [e]
    have hc_posL : Continuous (fun t => tentGrid n (j : ℤ) t * Lambda N A B t) :=
      (continuous_tentGrid n (j : ℤ)).mul (continuous_Lambda N A B)
    have hc_negL : Continuous (fun t => tentGrid n (j : ℤ) t * Lambda N A B (-t)) :=
      (continuous_tentGrid n (j : ℤ)).mul ((continuous_Lambda N A B).comp continuous_neg)
    rw [hflip]
    rw [← intervalIntegral.integral_add (hc_posL.intervalIntegrable _ _) (hc_negL.intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun t _ => by ring
  -- Express tent integral at m >= 1 via integral_square_sub_eq_tent on D
  have htent_m : ∀ (m : ℕ), 1 ≤ m → m < n →
      ∫ t in (-2 : ℝ)..2, tentGrid n (m : ℤ) t * symLambda N A B t =
        Δ ^ 2 * ∫ u in (0 : ℝ)..1, (∫ v in (0 : ℝ)..1, D (((m - 1 : ℕ) : ℝ) + u + v)) := by
    intro m hm1 hmn
    have hm_lo : -2 ≤ (m : ℝ) * Δ - 0 - Δ := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      nlinarith
    have hm_hi : (m : ℝ) * Δ - 0 + Δ ≤ 2 := by
      have hmr : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
      have hnΔ : (n : ℝ) * Δ = 2 := by dsimp [Δ]; field_simp
      nlinarith
    have hsq := integral_square_sub_eq_tent (symLambda N A B) (continuous_symLambda N A B)
      (a := (m : ℝ) * Δ) (b := 0) hΔ_pos hm_lo hm_hi
    have hrhs : ∫ t in (-2 : ℝ)..2, symLambda N A B t * max (0 : ℝ) (Δ - |t - ((m : ℝ) * Δ - 0)|) =
        ∫ t in (-2 : ℝ)..2, tentGrid n (m : ℤ) t * symLambda N A B t := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      dsimp [tentGrid, Δ]; push_cast; rw [sub_zero, mul_comm]
    rw [← hrhs, ← hsq]
    -- Change variables x = (m + u) * Δ, y = (1 - v) * Δ
    let F1 : ℝ → ℝ := fun w => ∫ z in (0 : ℝ)..w, symLambda N A B z
    have hF1 : ∀ w, HasDerivAt F1 (symLambda N A B w) w := fun w =>
      intervalIntegral.integral_hasDerivAt_right
        ((continuous_symLambda N A B).intervalIntegrable 0 w)
        ((continuous_symLambda N A B).stronglyMeasurableAtFilter volume (nhds w))
        (continuous_symLambda N A B).continuousAt
    have h_inner_y : ∀ x, ∫ y in (0 : ℝ)..(0 + Δ), symLambda N A B (x - y) =
        Δ * ∫ v in (0 : ℝ)..1, symLambda N A B (x - (1 - v) * Δ) := by
      intro x
      have hd1 : ∀ y ∈ Set.uIcc (0 : ℝ) (0 + Δ),
          HasDerivAt (fun y => -F1 (x - y)) (symLambda N A B (x - y)) y := by
        intro y _
        have h1 : HasDerivAt (fun y => x - y) (-1) y := by
          simpa using (hasDerivAt_const y x).fun_sub (hasDerivAt_id' y)
        simpa [Function.comp_def] using ((hF1 (x - y)).comp y h1).fun_neg
      have hd2 : ∀ v ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun v => (1 / Δ) * F1 (x - (1 - v) * Δ))
            (symLambda N A B (x - (1 - v) * Δ)) v := by
        intro v _
        have h1 : HasDerivAt (fun v => x - (1 - v) * Δ) Δ v := by
          have hv1 : HasDerivAt (fun v => 1 - v) (-1) v := by
            simpa using (hasDerivAt_const v 1).fun_sub (hasDerivAt_id' v)
          have hv2 := (hasDerivAt_const v x).fun_sub (hv1.mul_const Δ)
          have e : 0 - -1 * Δ = Δ := by ring
          exact hv2.congr_deriv e
        have h2 := ((hF1 (x - (1 - v) * Δ)).comp v h1).const_mul (1 / Δ)
        have e : (1 / Δ) * (symLambda N A B (x - (1 - v) * Δ) * Δ) =
            symLambda N A B (x - (1 - v) * Δ) := by field_simp
        exact h2.congr_deriv e
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd1
        (((continuous_symLambda N A B).comp (continuous_const.sub continuous_id)).intervalIntegrable _ _),
        intervalIntegral.integral_eq_sub_of_hasDerivAt hd2
        (((continuous_symLambda N A B).comp
          (continuous_const.sub ((continuous_const.sub continuous_id).mul continuous_const))).intervalIntegrable _ _)]
      have e0 : x - (1 - 0) * Δ = x - (0 + Δ) := by ring
      have e1 : x - (1 - 1) * Δ = x - 0 := by ring
      rw [e0, e1]; field_simp; ring
    simp_rw [h_inner_y, intervalIntegral.integral_const_mul]
    let g_x : ℝ → ℝ := fun x => ∫ v in (0 : ℝ)..1, symLambda N A B (x - (1 - v) * Δ)
    have hgx_cont : Continuous g_x := by
      have heq : g_x = fun x => (1 / Δ) * (F1 x - F1 (x - Δ)) := by
        ext x; dsimp [g_x]
        have hd2 : ∀ v ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun v => (1 / Δ) * F1 (x - (1 - v) * Δ))
              (symLambda N A B (x - (1 - v) * Δ)) v := by
          intro v _
          have h1 : HasDerivAt (fun v => x - (1 - v) * Δ) Δ v := by
            have hv1 : HasDerivAt (fun v => 1 - v) (-1) v := by
              simpa using (hasDerivAt_const v 1).fun_sub (hasDerivAt_id' v)
            have hv2 := (hasDerivAt_const v x).fun_sub (hv1.mul_const Δ)
            have e : 0 - -1 * Δ = Δ := by ring
            exact hv2.congr_deriv e
          have h2 := ((hF1 (x - (1 - v) * Δ)).comp v h1).const_mul (1 / Δ)
          have e : (1 / Δ) * (symLambda N A B (x - (1 - v) * Δ) * Δ) =
              symLambda N A B (x - (1 - v) * Δ) := by field_simp
          exact h2.congr_deriv e
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd2
          (((continuous_symLambda N A B).comp
            (continuous_const.sub ((continuous_const.sub continuous_id).mul continuous_const))).intervalIntegrable _ _)]
        have e0 : x - (1 - 0) * Δ = x - Δ := by ring
        have e1 : x - (1 - 1) * Δ = x := by ring
        rw [e0, e1]; ring
      rw [heq]
      have hF1_cont : Continuous F1 := continuous_iff_continuousAt.mpr fun w => (hF1 w).continuousAt
      fun_prop
    let Gx : ℝ → ℝ := fun w => ∫ x in (0 : ℝ)..w, g_x x
    have hGx : ∀ w, HasDerivAt Gx (g_x w) w := fun w =>
      intervalIntegral.integral_hasDerivAt_right (hgx_cont.intervalIntegrable 0 w)
        (hgx_cont.stronglyMeasurableAtFilter volume (nhds w)) hgx_cont.continuousAt
    have h_outer_x : ∫ x in ((m : ℝ) * Δ)..((m : ℝ) * Δ + Δ), g_x x =
        Δ * ∫ u in (0 : ℝ)..1, g_x (((m : ℝ) + u) * Δ) := by
      have hd1 : ∀ x ∈ Set.uIcc ((m : ℝ) * Δ) ((m : ℝ) * Δ + Δ), HasDerivAt Gx (g_x x) x :=
        fun x _ => hGx x
      have hd2 : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun u => (1 / Δ) * Gx (((m : ℝ) + u) * Δ)) (g_x (((m : ℝ) + u) * Δ)) u := by
        intro u _
        have h1 : HasDerivAt (fun u => ((m : ℝ) + u) * Δ) Δ u := by
          simpa using ((hasDerivAt_id' u).const_add (m : ℝ)).mul_const Δ
        have h2 := ((hGx (((m : ℝ) + u) * Δ)).comp u h1).const_mul (1 / Δ)
        have e : (1 / Δ) * (g_x (((m : ℝ) + u) * Δ) * Δ) = g_x (((m : ℝ) + u) * Δ) := by field_simp
        exact h2.congr_deriv e
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd1 (hgx_cont.intervalIntegrable _ _),
        intervalIntegral.integral_eq_sub_of_hasDerivAt hd2
          ((hgx_cont.comp ((continuous_const.add continuous_id).mul continuous_const)).intervalIntegrable (μ := volume) _ _)]
      have e0 : ((m : ℝ) + 0) * Δ = (m : ℝ) * Δ := by ring
      have e1 : ((m : ℝ) + 1) * Δ = (m : ℝ) * Δ + Δ := by ring
      rw [e0, e1]; field_simp
    rw [h_outer_x]
    have hm_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      exact_mod_cast Nat.sub_eq_of_eq_add (by omega : m = m - 1 + 1)
    have hcongr_uv : ∫ u in (0 : ℝ)..1, g_x (((m : ℝ) + u) * Δ) =
        ∫ u in (0 : ℝ)..1, (∫ v in (0 : ℝ)..1, D (((m - 1 : ℕ) : ℝ) + u + v)) := by
      refine intervalIntegral.integral_congr fun u _ => intervalIntegral.integral_congr fun v _ => ?_
      dsimp [g_x, D]
      rw [hm_sub]
      congr 1; ring
    rw [hcongr_uv]; ring
  -- Evaluate m = 1 double unit integral as ∫_0^1 t D t + ∫_1^2 (2 - t) D t, bounded by 6 * ∫_0^1 (1-s) D s
  have h1_tent := htent_m 1 (le_refl 1) (by omega)
  simp only [Nat.sub_self, Nat.cast_zero, zero_add, Nat.cast_one] at h1_tent
  have h1_split : ∫ t in (-2 : ℝ)..2, tentGrid n 1 t * symLambda N A B t =
      Δ ^ 2 * ((∫ u in (0 : ℝ)..1, u * D u) + (∫ u in (1 : ℝ)..2, (2 - u) * D u)) := by
    let g1 : ℝ → ℝ := fun t => tentGrid n 1 t * symLambda N A B t
    have hg1 : Continuous g1 := (continuous_tentGrid n 1).mul (continuous_symLambda N A B)
    have hΔ2_le : 2 * Δ ≤ 2 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hnΔ : (n : ℝ) * Δ = 2 := by dsimp [Δ]; field_simp
      nlinarith
    have hs1 := (intervalIntegral.integral_add_adjacent_intervals
      (hg1.intervalIntegrable (μ := volume) (-2) 0) (hg1.intervalIntegrable (μ := volume) 0 2)).symm
    have hs2 := (intervalIntegral.integral_add_adjacent_intervals
      (hg1.intervalIntegrable (μ := volume) 0 Δ) (hg1.intervalIntegrable (μ := volume) Δ 2)).symm
    have hs3 := (intervalIntegral.integral_add_adjacent_intervals
      (hg1.intervalIntegrable (μ := volume) Δ (2 * Δ)) (hg1.intervalIntegrable (μ := volume) (2 * Δ) 2)).symm
    have hzL : ∫ t in (-2 : ℝ)..0, g1 t = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]; · simp
      intro t ht; rw [Set.uIcc_of_le (by norm_num)] at ht
      dsimp [g1, tentGrid]; push_cast; rw [one_mul]
      have : |t - Δ| = Δ - t := by rw [abs_of_nonpos (by linarith [ht.2])]; ring
      change max 0 (Δ - |t - Δ|) * _ = 0
      rw [this, max_eq_left (by linarith [ht.2]), zero_mul]
    have hzR : ∫ t in (2 * Δ)..2, g1 t = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]; · simp
      intro t ht; rw [Set.uIcc_of_le hΔ2_le] at ht
      dsimp [g1, tentGrid]; push_cast; rw [one_mul]
      have : |t - Δ| = t - Δ := abs_of_nonneg (by linarith [ht.1])
      change max 0 (Δ - |t - Δ|) * _ = 0
      rw [this, max_eq_left (by linarith [ht.1]), zero_mul]
    have hp1 : ∫ t in (0 : ℝ)..Δ, g1 t = Δ ^ 2 * ∫ u in (0 : ℝ)..1, u * D u := by
      have h := intervalIntegral.integral_comp_mul_right (fun t => g1 t) hΔ_pos.ne' (a := (0 : ℝ)) (b := 1)
      simp only [zero_mul, one_mul, smul_eq_mul] at h
      have hmul : ∫ t in (0 : ℝ)..Δ, g1 t = Δ * ∫ u in (0 : ℝ)..1, g1 (u * Δ) := by
        rw [h]; have hΔ_ne : Δ ≠ 0 := hΔ_pos.ne'; field_simp
      rw [hmul]
      have hc : ∫ u in (0 : ℝ)..1, g1 (u * Δ) = Δ * ∫ u in (0 : ℝ)..1, u * D u := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [Set.uIcc_of_le (by norm_num)] at hu
        dsimp [g1, tentGrid, D]; push_cast; rw [one_mul]
        change max 0 (Δ - |u * Δ - Δ|) * _ = _
        have : |u * Δ - Δ| = (1 - u) * Δ := by
          rw [abs_of_nonpos (by nlinarith [hu.2])]; ring
        rw [this, max_eq_right (by nlinarith [hu.1])]; ring
      rw [hc]; ring
    have hp2 : ∫ t in Δ..(2 * Δ), g1 t = Δ ^ 2 * ∫ u in (1 : ℝ)..2, (2 - u) * D u := by
      have h := intervalIntegral.integral_comp_mul_right (fun t => g1 t) hΔ_pos.ne' (a := (1 : ℝ)) (b := 2)
      simp only [one_mul, smul_eq_mul] at h
      have hmul : ∫ t in Δ..(2 * Δ), g1 t = Δ * ∫ u in (1 : ℝ)..2, g1 (u * Δ) := by
        rw [h]; have hΔ_ne : Δ ≠ 0 := hΔ_pos.ne'; field_simp
      rw [hmul]
      have hc : ∫ u in (1 : ℝ)..2, g1 (u * Δ) = Δ * ∫ u in (1 : ℝ)..2, (2 - u) * D u := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [Set.uIcc_of_le (by norm_num)] at hu
        dsimp [g1, tentGrid, D]; push_cast; rw [one_mul]
        change max 0 (Δ - |u * Δ - Δ|) * _ = _
        have : |u * Δ - Δ| = (u - 1) * Δ := by
          rw [abs_of_nonneg (by nlinarith [hu.1])]; ring
        rw [this, max_eq_right (by nlinarith [hu.2])]; ring
      rw [hc]; ring
    linarith
  -- Express overlapLag(0) = (n/2)^2 * Δ^2 * ∫_0^1 (1 - s) * D s = ∫_0^1 (1 - s) * D s
  have h0_eq : overlapLag N n A B 0 = ∫ s in (0 : ℝ)..1, (1 - s) * D s := by
    unfold overlapLag
    have hsym0 : ∫ t in (-2 : ℝ)..2, tentGrid n 0 t * Lambda N A B t =
        (1 / 2 : ℝ) * ∫ t in (-2 : ℝ)..2, tentGrid n 0 t * symLambda N A B t := by
      unfold symLambda
      have hflip : ∫ t in (-2 : ℝ)..2, tentGrid n 0 t * Lambda N A B (-t) =
          ∫ t in (-2 : ℝ)..2, tentGrid n 0 t * Lambda N A B t := by
        have h := intervalIntegral.integral_comp_neg
          (fun t => tentGrid n 0 t * Lambda N A B t) (a := (-2 : ℝ)) (b := 2)
        norm_num at h
        rw [← h]
        refine intervalIntegral.integral_congr fun t _ => ?_
        dsimp [tentGrid]; simp [abs_neg]
      have hc_pos0 : Continuous (fun t => tentGrid n 0 t * Lambda N A B t) :=
        (continuous_tentGrid n 0).mul (continuous_Lambda N A B)
      have hc_neg0 : Continuous (fun t => tentGrid n 0 t * Lambda N A B (-t)) :=
        (continuous_tentGrid n 0).mul ((continuous_Lambda N A B).comp continuous_neg)
      have hadd := intervalIntegral.integral_add
        (hc_pos0.intervalIntegrable (μ := volume) (-2) 2)
        (hc_neg0.intervalIntegrable (μ := volume) (-2) 2)
      have hmul : (fun t => tentGrid n 0 t * (Lambda N A B t + Lambda N A B (-t))) =
          fun t => tentGrid n 0 t * Lambda N A B t + tentGrid n 0 t * Lambda N A B (-t) := by
        ext t; ring
      rw [hmul, hadd, hflip]; ring
    rw [hsym0]
    let g0 : ℝ → ℝ := fun t => tentGrid n 0 t * symLambda N A B t
    have hg0 : Continuous g0 := (continuous_tentGrid n 0).mul (continuous_symLambda N A B)
    have hΔ_le2 : Δ ≤ 2 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hnΔ : (n : ℝ) * Δ = 2 := by dsimp [Δ]; field_simp
      nlinarith
    have hs1 := (intervalIntegral.integral_add_adjacent_intervals
      (hg0.intervalIntegrable (μ := volume) (-2) (-Δ)) (hg0.intervalIntegrable (μ := volume) (-Δ) 2)).symm
    have hs2 := (intervalIntegral.integral_add_adjacent_intervals
      (hg0.intervalIntegrable (μ := volume) (-Δ) 0) (hg0.intervalIntegrable (μ := volume) 0 2)).symm
    have hs3 := (intervalIntegral.integral_add_adjacent_intervals
      (hg0.intervalIntegrable (μ := volume) 0 Δ) (hg0.intervalIntegrable (μ := volume) Δ 2)).symm
    have hzL : ∫ t in (-2 : ℝ)..(-Δ), g0 t = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]; · simp
      intro t ht; rw [Set.uIcc_of_le (by linarith)] at ht
      dsimp [g0, tentGrid]; simp only [Int.cast_zero, zero_mul, sub_zero]
      change max 0 (Δ - |t|) * _ = 0
      rw [abs_of_nonpos (by linarith [ht.2]), max_eq_left (by linarith [ht.2]), zero_mul]
    have hzR : ∫ t in Δ..2, g0 t = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]; · simp
      intro t ht; rw [Set.uIcc_of_le hΔ_le2] at ht
      dsimp [g0, tentGrid]; simp only [Int.cast_zero, zero_mul, sub_zero]
      change max 0 (Δ - |t|) * _ = 0
      rw [abs_of_nonneg (by linarith [ht.1]), max_eq_left (by linarith [ht.1]), zero_mul]
    have heven : ∫ t in (-Δ)..0, g0 t = ∫ t in (0 : ℝ)..Δ, g0 t := by
      have h := intervalIntegral.integral_comp_neg g0 (a := -Δ) (b := 0)
      simp only [neg_neg, neg_zero] at h
      rw [← h]
      refine intervalIntegral.integral_congr fun t _ => ?_
      dsimp [g0, tentGrid]; simp [abs_neg, symLambda_even]
    have hp0 : ∫ t in (0 : ℝ)..Δ, g0 t = Δ ^ 2 * ∫ s in (0 : ℝ)..1, (1 - s) * D s := by
      have h := intervalIntegral.integral_comp_mul_right g0 hΔ_pos.ne' (a := (0 : ℝ)) (b := 1)
      simp only [zero_mul, one_mul, smul_eq_mul] at h
      have hmul : ∫ t in (0 : ℝ)..Δ, g0 t = Δ * ∫ s in (0 : ℝ)..1, g0 (s * Δ) := by
        have h' : Δ * (Δ⁻¹ * ∫ t in (0 : ℝ)..Δ, g0 t) = Δ * ∫ s in (0 : ℝ)..1, g0 (s * Δ) := by
          rw [h]
        rwa [← mul_assoc, mul_inv_cancel₀ hΔ_pos.ne', one_mul] at h'
      rw [hmul]
      have hc : ∫ s in (0 : ℝ)..1, g0 (s * Δ) = Δ * ∫ s in (0 : ℝ)..1, (1 - s) * D s := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le (by norm_num)] at hs
        dsimp [g0, tentGrid, D]; simp only [Int.cast_zero, zero_mul, sub_zero]
        change max 0 (Δ - |s * Δ|) * _ = _
        rw [abs_of_nonneg (mul_nonneg hs.1 hΔ_pos.le), max_eq_right (by nlinarith [hs.2])]; ring
      rw [hc]; ring
    have htot : ∫ t in (-2 : ℝ)..2, g0 t = 2 * Δ ^ 2 * ∫ s in (0 : ℝ)..1, (1 - s) * D s := by
      linarith
    rw [htot]
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    dsimp [Δ]; field_simp
  -- Chain double_unit_subadd_mul + subadd_unit_tent_le_six!
  rw [hsym_j, htent_m j hj1 hjn, h0_eq]
  have hrec := double_unit_subadd_mul D hD_cont hD_sub (j - 1)
  have hj_cast : (((j - 1 : ℕ) : ℝ) + 1) = (j : ℝ) := by
    exact_mod_cast (show j - 1 + 1 = j by omega)
  rw [hj_cast] at hrec
  have h6 := subadd_unit_tent_le_six D hD_cont hD_sub
  have h1_eq : Δ ^ 2 * ∫ u in (0 : ℝ)..1, (∫ v in (0 : ℝ)..1, D (u + v)) =
      Δ ^ 2 * ((∫ u in (0 : ℝ)..1, u * D u) + (∫ u in (1 : ℝ)..2, (2 - u) * D u)) := by
    rw [← h1_tent, h1_split]
  have hΔ2_pos : 0 < Δ ^ 2 := by positivity
  have h1_val : ∫ u in (0 : ℝ)..1, (∫ v in (0 : ℝ)..1, D (u + v)) =
      (∫ u in (0 : ℝ)..1, u * D u) + (∫ u in (1 : ℝ)..2, (2 - u) * D u) :=
    mul_left_cancel₀ hΔ2_pos.ne' h1_eq
  have hcancel : ((n : ℝ) / 2) ^ 2 * Δ ^ 2 = 1 := by
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    dsimp [Δ]; field_simp
  have hj_nn : (0 : ℝ) ≤ j := by positivity
  calc ((n : ℝ) / 2) ^ 2 * (Δ ^ 2 * ∫ u in (0 : ℝ)..1, (∫ v in (0 : ℝ)..1, D (((j - 1 : ℕ) : ℝ) + u + v)))
      = (((n : ℝ) / 2) ^ 2 * Δ ^ 2) * ∫ u in (0 : ℝ)..1, (∫ v in (0 : ℝ)..1, D (((j - 1 : ℕ) : ℝ) + u + v)) := by ring
    _ = ∫ u in (0 : ℝ)..1, (∫ v in (0 : ℝ)..1, D (((j - 1 : ℕ) : ℝ) + u + v)) := by rw [hcancel, one_mul]
    _ ≤ (j : ℝ) * ∫ u in (0 : ℝ)..1, (∫ v in (0 : ℝ)..1, D (u + v)) := hrec
    _ = (j : ℝ) * ((∫ u in (0 : ℝ)..1, u * D u) + (∫ u in (1 : ℝ)..2, (2 - u) * D u)) := by rw [h1_val]
    _ ≤ (j : ℝ) * (6 * ∫ s in (0 : ℝ)..1, (1 - s) * D s) := mul_le_mul_of_nonneg_left h6 hj_nn
    _ = 6 * (j : ℝ) * ∫ s in (0 : ℝ)..1, (1 - s) * D s := by ring

/-! ### 4. Pure-Rational $2/3$ Periodic Variance Bound (`binH_variance_le_two_thirds`) -/

/-- Node linear weights $w_i = -2(2i - n) / n^2$ ($0 \le i \le n$). -/
noncomputable def wNode (n i : ℕ) : ℝ :=
  -2 * (2 * (i : ℝ) - (n : ℝ)) / (n : ℝ) ^ 2

/-- Shifted linear moment estimator $\hat{h}(u) = \sum_{i=0}^n w_i\,z_i(u)$. -/
noncomputable def binH (N n : ℕ) (A B : Finset ℤ) (u : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), wNode n i * binZ N n A B i u

noncomputable def stepHAntideriv (N : ℕ) (A B : Finset ℤ) (x : ℝ) : ℝ :=
  stepFAntideriv N A x - stepFAntideriv N B x

lemma continuous_stepHAntideriv (N : ℕ) (A B : Finset ℤ) : Continuous (stepHAntideriv N A B) :=
  (continuous_stepFAntideriv N A).sub (continuous_stepFAntideriv N B)

lemma continuous_binH {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) (A B : Finset ℤ) :
    Continuous (binH N n A B) := by
  unfold binH
  have hc := fun i => continuous_binZ hN hn A B i
  fun_prop

/-- Summation-by-parts identity $\hat{h}(u) = \frac{2}{n}\sum_{k=0}^{n-1} H(-1 + (k + u)\frac{2}{n})$ on $[0, 1]$. -/
lemma binH_eq_sum_antideriv {N n : ℕ} (hN : 1 ≤ N) (hn : 2 ≤ n) {A B : Finset ℤ}
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * N))
    (hcard : A.card = B.card) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    binH N n A B u = (2 / (n : ℝ)) *
      ∑ k ∈ Finset.range n, stepHAntideriv N A B (-1 + ((k : ℝ) + u) * (2 / (n : ℝ))) := by
  obtain ⟨hA, hB⟩ := card_eq_of_partition hdisj hunion hcard
  have hn_pos : (0 : ℝ) < n := by positivity
  have hz_eq : ∀ i, binZ N n A B i u =
      ((n : ℝ) / 2) * (stepHAntideriv N A B (binLeft n (i + 1) u) -
        stepHAntideriv N A B (binLeft n i u)) := by
    intro i
    unfold binZ binF binG stepHAntideriv
    rw [binLeft_succ,
      integral_stepF_eq_antideriv_sub hN A (binLeft_le_binRight (by omega) i u),
      integral_stepF_eq_antideriv_sub hN B (binLeft_le_binRight (by omega) i u)]
    ring
  unfold binH
  simp_rw [hz_eq]
  -- Abelian summation: ∑_{i=0}^n w_i (H_{i+1} - H_i) = w_n H_{n+1} - w_0 H_0 + (4/n^2) ∑_{k=0}^{n-1} H_{k+1}
  have htel : ∀ m : ℕ, ∑ i ∈ Finset.range (m + 1),
      wNode n i * (((n : ℝ) / 2) * (stepHAntideriv N A B (binLeft n (i + 1) u) -
        stepHAntideriv N A B (binLeft n i u))) =
      ((n : ℝ) / 2) * (wNode n m * stepHAntideriv N A B (binLeft n (m + 1) u) -
        wNode n 0 * stepHAntideriv N A B (binLeft n 0 u)) +
      (2 / (n : ℝ)) * ∑ k ∈ Finset.range m, stepHAntideriv N A B (binLeft n (k + 1) u) := by
    intro m
    induction m with
    | zero => simp; ring
    | succ m ih =>
      rw [Finset.sum_range_succ _ (m + 1), ih, Finset.sum_range_succ _ m]
      unfold wNode
      push_cast
      field_simp
      ring
  rw [htel n]
  have hL : binLeft n 0 u ≤ -1 := by
    unfold binLeft
    have : ((-1 : ℝ) + u) * (2 / (n : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    linarith
  have hR : 1 ≤ binLeft n (n + 1) u := by
    rw [binLeft_succ]
    unfold binRight
    have : ((n : ℝ) + u) * (2 / (n : ℝ)) = 2 + u * (2 / (n : ℝ)) := by field_simp
    have hnn : 0 ≤ u * (2 / (n : ℝ)) := by positivity
    linarith
  have hH0 : stepHAntideriv N A B (binLeft n 0 u) = 0 := by
    unfold stepHAntideriv
    rw [stepFAntideriv_eq_zero_of_le_neg_one hN (hunion ▸ Finset.subset_union_left) hL,
      stepFAntideriv_eq_zero_of_le_neg_one hN (hunion ▸ Finset.subset_union_right) hL, sub_self]
  have hHn : stepHAntideriv N A B (binLeft n (n + 1) u) = 0 := by
    unfold stepHAntideriv
    rw [stepFAntideriv_eq_one_of_ge_one hN (hunion ▸ Finset.subset_union_left) hA hR,
      stepFAntideriv_eq_one_of_ge_one hN (hunion ▸ Finset.subset_union_right) hB hR, sub_self]
  rw [hH0, hHn]
  simp only [mul_zero, sub_self, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold binLeft; push_cast
  have e : (k : ℝ) + 1 - 1 + u = (k : ℝ) + u := by ring
  rw [e]

/-- Exact unbiased mean: $\int_0^1 \hat{h}(u)\,du = -2\,\mu_f(N, A)$. -/
theorem integral_binH_eq {N n : ℕ} (hN : 1 ≤ N) (hn : 2 ≤ n) {A B : Finset ℤ}
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * N))
    (hcard : A.card = B.card) :
    ∫ u in (0 : ℝ)..1, binH N n A B u = -2 * muF N A := by
  obtain ⟨hA, hB⟩ := card_eq_of_partition hdisj hunion hcard
  have hn_pos : (0 : ℝ) < n := by positivity
  set Δ : ℝ := 2 / (n : ℝ)
  have hΔ_pos : 0 < Δ := by positivity
  have hcongr : ∫ u in (0 : ℝ)..1, binH N n A B u =
      ∫ u in (0 : ℝ)..1, Δ * ∑ k ∈ Finset.range n, stepHAntideriv N A B (-1 + ((k : ℝ) + u) * Δ) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hu
    exact binH_eq_sum_antideriv hN hn hdisj hunion hcard hu.1 hu.2
  rw [hcongr, intervalIntegral.integral_const_mul]
  let g_s : ℝ → ℝ := fun s => stepHAntideriv N A B (-1 + s * Δ)
  have hgs_cont : Continuous g_s := (continuous_stepHAntideriv N A B).comp
    (continuous_const.add (continuous_id.mul continuous_const))
  have hrange_eq : Finset.range n = Finset.Icc 0 (n - 1) := by
    ext k; simp only [Finset.mem_range, Finset.mem_Icc]; omega
  rw [intervalIntegral.integral_finsetSum, hrange_eq]
  swap
  · intro k _
    exact (show Continuous (fun u => stepHAntideriv N A B (-1 + ((k : ℝ) + u) * Δ)) by
      have hc := continuous_stepHAntideriv N A B; fun_prop).intervalIntegrable _ _
  have hsum := sum_Icc_integral_unit hgs_cont 0 (n - 1) (by omega)
  have hn1 : (((n - 1 : ℕ) : ℝ) + 1) = (n : ℝ) := by exact_mod_cast (show n - 1 + 1 = n by omega)
  rw [Nat.cast_zero, hn1] at hsum
  rw [hsum]
  have hmul := intervalIntegral.integral_comp_mul_right
    (fun w => stepHAntideriv N A B (-1 + w)) hΔ_pos.ne' (a := (0 : ℝ)) (b := (n : ℝ))
  simp only [zero_mul, smul_eq_mul] at hmul
  have hnΔ : (n : ℝ) * Δ = 2 := by dsimp [Δ]; field_simp
  rw [hnΔ] at hmul
  have hint1 : Δ * ∫ s in (0 : ℝ)..(n : ℝ), g_s s =
      ∫ w in (0 : ℝ)..2, stepHAntideriv N A B (-1 + w) := by
    dsimp [g_s]; rw [hmul]; field_simp
  have hadd : ∫ w in (0 : ℝ)..2, stepHAntideriv N A B (-1 + w) =
      ∫ x in (-1 : ℝ)..1, stepHAntideriv N A B x := by
    have h := intervalIntegral.integral_comp_add_left (stepHAntideriv N A B) (-1 : ℝ) (a := (0 : ℝ)) (b := 2)
    rwa [show (-1 : ℝ) + 0 = -1 by norm_num, show (-1 : ℝ) + 2 = 1 by norm_num] at h
  rw [hint1, hadd]
  -- Evaluate ∫_{-1}^1 ramp(1/N, cellLeft N j, x) dx = (1/N)*(1 - cellLeft N j - 1/(2N))
  have hramp_int : ∀ (j : ℤ), j ∈ Finset.Icc (1 : ℤ) (2 * N) →
      ∫ x in (-1 : ℝ)..1, ramp (1 / (N : ℝ)) (cellLeft N j) x =
        (1 / (N : ℝ)) * (1 - cellLeft N j - 1 / (2 * (N : ℝ))) := by
    intro j hj
    obtain ⟨hj1, _, hj3⟩ := cell_subset_Icc hN hj
    rw [cellRight_eq_cellLeft_add] at hj3
    have h1N : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    have hd : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (psi1 (1 / (N : ℝ)) ∘ fun x => x - cellLeft N j)
          (ramp (1 / (N : ℝ)) (cellLeft N j) x) x := by
      intro x _
      have hd1 := (hasDerivAt_psi1 (1 / (N : ℝ)) (x - cellLeft N j)).comp x
        ((hasDerivAt_id' x).sub_const (cellLeft N j))
      have he : ramp (1 / (N : ℝ)) 0 (x - cellLeft N j) * 1 = ramp (1 / (N : ℝ)) (cellLeft N j) x := by
        unfold ramp; ring_nf
      exact hd1.congr_deriv he
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_ramp _ _).intervalIntegrable _ _)]
    simp only [Function.comp_apply]
    unfold psi1 phi2
    rw [abs_of_nonneg (by linarith : 0 ≤ 1 - cellLeft N j),
      abs_of_nonneg (by linarith : 0 ≤ 1 - cellLeft N j - 1 / (N : ℝ)),
      abs_of_nonpos (by linarith : -1 - cellLeft N j ≤ 0),
      abs_of_nonpos (by linarith : -1 - cellLeft N j - 1 / (N : ℝ) ≤ 0)]
    ring
  unfold stepHAntideriv stepFAntideriv
  rw [intervalIntegral.integral_sub
    ((show Continuous (fun x => ∑ j ∈ A, ramp (1 / (N : ℝ)) (cellLeft N j) x) by
      have hc := fun j => continuous_ramp (1 / (N : ℝ)) (cellLeft N j); fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun x => ∑ j ∈ B, ramp (1 / (N : ℝ)) (cellLeft N j) x) by
      have hc := fun j => continuous_ramp (1 / (N : ℝ)) (cellLeft N j); fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_finsetSum (fun j _ => (continuous_ramp _ _).intervalIntegrable _ _),
    intervalIntegral.integral_finsetSum (fun j _ => (continuous_ramp _ _).intervalIntegrable _ _),
    Finset.sum_congr rfl (fun j hj => hramp_int j (hunion ▸ Finset.subset_union_left <| hj)),
    Finset.sum_congr rfl (fun j hj => hramp_int j (hunion ▸ Finset.subset_union_right <| hj))]
  -- Compare with muF_eq_sum
  have hsum_eq : ∀ (S : Finset ℤ), S ⊆ Finset.Icc (1 : ℤ) (2 * N) → S.card = N →
      ∑ j ∈ S, (1 / (N : ℝ)) * (1 - cellLeft N j - 1 / (2 * (N : ℝ))) = 1 - muF N S := by
    intro S hS hScard
    rw [muF_eq_sum hN hS]
    have h1 : (1 : ℝ) = ∑ _j ∈ S, (1 / (N : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul, hScard]
      have : (N : ℝ) ≠ 0 := by positivity
      field_simp
    conv_rhs => arg 1; rw [h1]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold cellLeft; push_cast
    have : (N : ℝ) ≠ 0 := by positivity
    field_simp; ring
  rw [hsum_eq A (hunion ▸ Finset.subset_union_left) hA,
    hsum_eq B (hunion ▸ Finset.subset_union_right) hB]
  -- Also muF N A + muF N B = 0
  have hAB_mu : muF N A + muF N B = 0 := by
    unfold muF
    rw [← intervalIntegral.integral_add
      (intervalIntegrable_mul_stepF N A (fun x => x) continuous_id)
      (intervalIntegrable_mul_stepF N B (fun x => x) continuous_id),
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hcongr2 : Set.EqOn (fun x => x * stepF N A x + x * stepF N B x) (fun x => x) (Set.Ioc (-1) 1) := by
      intro x hx; dsimp only; rw [← mul_add, stepF_add_stepF_eq_one hN hdisj hunion hx, mul_one]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr2,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_id]
    norm_num
  linarith

/-- Elementary interval Cauchy–Schwarz: $(\int_a^b \psi)^2 \le (b - a) \int_a^b \psi^2$ for $a \le b$. -/
lemma sq_integral_le_sub_mul_integral_sq {ψ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h1 : IntervalIntegrable ψ volume a b)
    (h2 : IntervalIntegrable (fun s => (ψ s) ^ 2) volume a b) :
    (∫ s in a..b, ψ s) ^ 2 ≤ (b - a) * ∫ s in a..b, (ψ s) ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · set I := ∫ s in a..b, ψ s
    set L := b - a
    have hL_pos : 0 < L := sub_pos.mpr hlt
    have hnn : 0 ≤ ∫ s in a..b, (L * ψ s - I) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun s _ => sq_nonneg _
    have hexp : (fun s => (L * ψ s - I) ^ 2) =
        fun s => (L ^ 2 * (ψ s) ^ 2 - (2 * L * I) * ψ s) + I ^ 2 := by ext s; ring
    have hi1 : IntervalIntegrable (fun s => L ^ 2 * (ψ s) ^ 2) volume a b := h2.const_mul _
    have hi2 : IntervalIntegrable (fun s => (2 * L * I) * ψ s) volume a b := h1.const_mul _
    rw [hexp, intervalIntegral.integral_add (hi1.sub hi2) (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul] at hnn
    have h3 : 0 ≤ L * (L * (∫ s in a..b, (ψ s) ^ 2) - I ^ 2) := by
      dsimp [I, L] at hnn ⊢; linarith
    have h4 := nonneg_of_mul_nonneg_right h3 hL_pos
    linarith

/-- **Mean-Zero Interval Variance Lemma**:
if `f` is continuous on `[a, b]` (`a < b`), `∫_a^b f = 0`, and
`(f v - f u)^2 ≤ |v - u| * E` for all `u, v ∈ [a, b]`, then
`∫_a^b f(u)^2 du ≤ ((b - a)^2 / 6) * E`. -/
private lemma mean_zero_interval_variance {f : ℝ → ℝ} {a b E : ℝ} (hab : a < b)
    (hf_cont : Continuous f) (hmean : ∫ u in a..b, f u = 0)
    (hpair : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b, (f v - f u) ^ 2 ≤ |v - u| * E) :
    ∫ u in a..b, (f u) ^ 2 ≤ ((b - a) ^ 2 / 6) * E := by
  set L := b - a
  have hL_pos : 0 < L := sub_pos.mpr hab
  have hv_int : ∀ u ∈ Set.Icc a b,
      (∫ v in a..b, (f v) ^ 2) + L * (f u) ^ 2 ≤ (((u - a) ^ 2 + (b - u) ^ 2) / 2) * E := by
    intro u hu
    have hlhs : ∫ v in a..b, (f v - f u) ^ 2 = (∫ v in a..b, (f v) ^ 2) + L * (f u) ^ 2 := by
      have hexp : (fun v => (f v - f u) ^ 2) =
          fun v => ((f v) ^ 2 - (2 * f u) * f v) + (f u) ^ 2 := by ext v; ring
      have hi1 : IntervalIntegrable (fun v => (f v) ^ 2) volume a b := (hf_cont.pow 2).intervalIntegrable a b
      have hi2 : IntervalIntegrable (fun v => (2 * f u) * f v) volume a b :=
        (continuous_const.mul hf_cont).intervalIntegrable a b
      rw [hexp, intervalIntegral.integral_add (hi1.sub hi2) (continuous_const.intervalIntegrable a b),
        intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, hmean]
      simp [L]
    have hrhs : ∫ v in a..b, |v - u| * E = (((u - a) ^ 2 + (b - u) ^ 2) / 2) * E := by
      rw [intervalIntegral.integral_mul_const]
      congr 1
      have hc : Continuous (fun v : ℝ => |v - u|) := by fun_prop
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable (μ := volume) a u) (hc.intervalIntegrable (μ := volume) u b)]
      have hpL : ∫ v in a..u, |v - u| = (u - a) ^ 2 / 2 := by
        have h1 : ∫ v in a..u, |v - u| = ∫ v in a..u, (u - v) := by
          refine intervalIntegral.integral_congr fun v hv => ?_
          rw [Set.uIcc_of_le hu.1] at hv
          rw [abs_of_nonpos (by linarith [hv.2])]; ring
        rw [h1]
        have hd : ∀ v ∈ Set.uIcc a u, HasDerivAt (fun v => -((u - v) ^ 2 / 2)) (u - v) v := by
          intro v _
          have hsub : HasDerivAt (fun v => u - v) (-1) v := by
            simpa using (hasDerivAt_const v u).fun_sub (hasDerivAt_id' v)
          have h2 := ((hsub.pow 2).div_const 2).fun_neg
          exact h2.congr_deriv (by push_cast; ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((continuous_const.sub continuous_id).intervalIntegrable _ _)]
        ring
      have hpR : ∫ v in u..b, |v - u| = (b - u) ^ 2 / 2 := by
        have h1 : ∫ v in u..b, |v - u| = ∫ v in u..b, (v - u) := by
          refine intervalIntegral.integral_congr fun v hv => ?_
          rw [Set.uIcc_of_le hu.2] at hv
          exact abs_of_nonneg (by linarith [hv.1])
        rw [h1]
        have hd : ∀ v ∈ Set.uIcc u b, HasDerivAt (fun v => (v - u) ^ 2 / 2) (v - u) v := by
          intro v _
          have hsub : HasDerivAt (fun v => v - u) 1 v := by
            simpa using (hasDerivAt_id' v).sub_const u
          have h2 := (hsub.pow 2).div_const 2
          exact h2.congr_deriv (by push_cast; ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((continuous_id.sub continuous_const).intervalIntegrable _ _)]
        ring
      rw [hpL, hpR]; ring
    rw [← hlhs, ← hrhs]
    have hcL : Continuous (fun v => (f v - f u) ^ 2) := (hf_cont.sub continuous_const).pow 2
    have hcR : Continuous (fun v => |v - u| * E) := by fun_prop
    exact intervalIntegral.integral_mono_on hab.le
      (hcL.intervalIntegrable (μ := volume) a b) (hcR.intervalIntegrable (μ := volume) a b) (hpair u hu)
  have hcL : Continuous (fun u => (∫ v in a..b, (f v) ^ 2) + L * (f u) ^ 2) :=
    continuous_const.add (continuous_const.mul (hf_cont.pow 2))
  have hcR : Continuous (fun u : ℝ => (((u - a) ^ 2 + (b - u) ^ 2) / 2) * E) := by fun_prop
  have hu_int := intervalIntegral.integral_mono_on hab.le
    (hcL.intervalIntegrable (μ := volume) a b) (hcR.intervalIntegrable (μ := volume) a b) hv_int
  have hf2_int : IntervalIntegrable (fun u => (f u) ^ 2) volume a b :=
    (hf_cont.pow 2).intervalIntegrable a b
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable a b) (hf2_int.const_mul L),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul,
    intervalIntegral.integral_mul_const] at hu_int
  have hpoly : ∫ u in a..b, ((u - a) ^ 2 + (b - u) ^ 2) / 2 = L ^ 3 / 3 := by
    have hd : ∀ u ∈ Set.uIcc a b,
        HasDerivAt (fun u => ((u - a) ^ 3 - (b - u) ^ 3) / 6) (((u - a) ^ 2 + (b - u) ^ 2) / 2) u := by
      intro u _
      have h1 : HasDerivAt (fun u => u - a) 1 u := by simpa using (hasDerivAt_id' u).sub_const a
      have h2 : HasDerivAt (fun u => b - u) (-1) u := by
        simpa using (hasDerivAt_const u b).fun_sub (hasDerivAt_id' u)
      have h3 := ((h1.pow 3).fun_sub (h2.pow 3)).div_const 6
      exact h3.congr_deriv (by push_cast; ring)
    have hcp : Continuous (fun u : ℝ => ((u - a) ^ 2 + (b - u) ^ 2) / 2) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcp.intervalIntegrable _ _)]
    dsimp [L]; ring
  rw [hpoly] at hu_int
  have hmul : (2 * L) * (∫ u in a..b, (f u) ^ 2) ≤ (2 * L) * ((L ^ 2 / 6) * E) := by
    dsimp [L] at hu_int ⊢; linarith
  exact le_of_mul_le_mul_left hmul (by linarith)

/-- **Circle Half-Interval IVT /24$ Variance Lemma** (100% $\pi$-free, zero Fourier!):
if  : [0, 1] \to \mathbb{R}$ is continuous with (1) = G(0)$, $\int_0^1 G(u)\,du = 0$,
and (b) - G(a) = \int_a^b \psi(s)\,ds$ for all  \le a \le b \le 1$, then
$\int_0^1 G(u)^2\,du \le \frac{1}{24} \int_0^1 \psi(s)^2\,ds$. -/
lemma periodic_variance_le_one_twentyfourth {G ψ : ℝ → ℝ} (hG_cont : Continuous G)
    (hper : G 1 = G 0) (hmean : ∫ u in (0 : ℝ)..1, G u = 0)
    (hψ1 : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 → IntervalIntegrable ψ volume a b)
    (hψ2 : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 → IntervalIntegrable (fun s => (ψ s) ^ 2) volume a b)
    (hftc : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 → ∫ s in a..b, ψ s = G b - G a) :
    ∫ u in (0 : ℝ)..1, (G u) ^ 2 ≤ (1 / 24 : ℝ) * ∫ s in (0 : ℝ)..1, (ψ s) ^ 2 := by
  let Ge : ℝ → ℝ := fun x => if x ≤ 1 then G x else G (x - 1)
  have hGe_cont : Continuous Ge := by
    refine Continuous.if_le hG_cont (hG_cont.comp (continuous_id.sub continuous_const)) continuous_id continuous_const ?_
    intro x hx; rw [hx, sub_self, hper]
  have hGe_le1 : ∀ x ≤ 1, Ge x = G x := fun x hx => by simp [Ge, hx]
  have hGe_ge1 : ∀ x, 1 ≤ x → Ge x = G (x - 1) := by
    intro x hx; rcases eq_or_lt_of_le hx with rfl | hlt
    · simp [Ge, hper]
    · simp [Ge, not_le.mpr hlt]
  have hGe2_int : ∀ a b, IntervalIntegrable (fun u => (Ge u) ^ 2) volume a b :=
    fun a b => (hGe_cont.pow 2).intervalIntegrable (μ := volume) a b
  have hG2_int : ∀ a b, IntervalIntegrable (fun u => (G u) ^ 2) volume a b :=
    fun a b => (hG_cont.pow 2).intervalIntegrable (μ := volume) a b
  have hGe_int_period : ∀ (t : ℝ), 0 ≤ t → t ≤ 1 →
      ∫ u in t..(t + 1), Ge u = ∫ u in (0 : ℝ)..1, G u := by
    intro t ht0 ht1
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hGe_cont.intervalIntegrable (μ := volume) t 1)
      (hGe_cont.intervalIntegrable (μ := volume) 1 (t + 1))]
    have h1 : ∫ u in t..1, Ge u = ∫ u in t..1, G u :=
      intervalIntegral.integral_congr fun u hu => hGe_le1 u (by rw [Set.uIcc_of_le ht1] at hu; exact hu.2)
    have h2 : ∫ u in (1 : ℝ)..(t + 1), Ge u = ∫ u in (0 : ℝ)..t, G u := by
      have hc : ∫ u in (1 : ℝ)..(t + 1), Ge u = ∫ u in (1 : ℝ)..(t + 1), G (u - 1) :=
        intervalIntegral.integral_congr fun u hu => hGe_ge1 u (by rw [Set.uIcc_of_le (by linarith)] at hu; exact hu.1)
      rw [hc]
      have hsh := intervalIntegral.integral_comp_sub_right G (1 : ℝ) (a := (1 : ℝ)) (b := t + 1)
      simp only [sub_self, add_sub_cancel_right] at hsh
      exact hsh
    rw [h1, h2, add_comm, intervalIntegral.integral_add_adjacent_intervals
      (hG_cont.intervalIntegrable (μ := volume) 0 t) (hG_cont.intervalIntegrable (μ := volume) t 1)]
  have hGe2_int_period : ∀ (t : ℝ), 0 ≤ t → t ≤ 1 →
      ∫ u in t..(t + 1), (Ge u) ^ 2 = ∫ u in (0 : ℝ)..1, (G u) ^ 2 := by
    intro t ht0 ht1
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hGe2_int t 1) (hGe2_int 1 (t + 1))]
    have h1 : ∫ u in t..1, (Ge u) ^ 2 = ∫ u in t..1, (G u) ^ 2 :=
      intervalIntegral.integral_congr fun u hu => by rw [hGe_le1 u (by rw [Set.uIcc_of_le ht1] at hu; exact hu.2)]
    have h2 : ∫ u in (1 : ℝ)..(t + 1), (Ge u) ^ 2 = ∫ u in (0 : ℝ)..t, (G u) ^ 2 := by
      have hc : ∫ u in (1 : ℝ)..(t + 1), (Ge u) ^ 2 = ∫ u in (1 : ℝ)..(t + 1), (G (u - 1)) ^ 2 :=
        intervalIntegral.integral_congr fun u hu => by rw [hGe_ge1 u (by rw [Set.uIcc_of_le (by linarith)] at hu; exact hu.1)]
      rw [hc]
      have hsh := intervalIntegral.integral_comp_sub_right (fun x => (G x) ^ 2) (1 : ℝ) (a := (1 : ℝ)) (b := t + 1)
      simp only [sub_self, add_sub_cancel_right] at hsh
      exact hsh
    rw [h1, h2, add_comm, intervalIntegral.integral_add_adjacent_intervals
      (hG2_int 0 t) (hG2_int t 1)]
  let I : ℝ → ℝ := fun t => ∫ u in t..(t + 1 / 2), Ge u
  have hI_cont : Continuous I := by
    let F : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, Ge u
    have hF : ∀ t, HasDerivAt F (Ge t) t := fun t =>
      intervalIntegral.integral_hasDerivAt_right (hGe_cont.intervalIntegrable 0 t)
        (hGe_cont.stronglyMeasurableAtFilter volume (nhds t)) hGe_cont.continuousAt
    have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun t => (hF t).continuousAt
    have heq : I = fun t => F (t + 1 / 2) - F t := by
      ext t; dsimp [I, F]
      have h := intervalIntegral.integral_add_adjacent_intervals
        (hGe_cont.intervalIntegrable (μ := volume) 0 t)
        (hGe_cont.intervalIntegrable (μ := volume) t (t + 1 / 2))
      linarith
    rw [heq]; fun_prop
  have hI_sum : I 0 + I (1 / 2) = 0 := by
    dsimp [I]
    have h := intervalIntegral.integral_add_adjacent_intervals
      (hGe_cont.intervalIntegrable (μ := volume) 0 (1 / 2))
      (hGe_cont.intervalIntegrable (μ := volume) (1 / 2) (1 / 2 + 1 / 2))
    rw [show (0 : ℝ) + 1 / 2 = 1 / 2 by norm_num]
    rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at h ⊢
    rw [h, show ∫ u in (0 : ℝ)..1, Ge u = ∫ u in (0 : ℝ)..1, G u from
      intervalIntegral.integral_congr fun u hu => hGe_le1 u (by rw [Set.uIcc_of_le (by norm_num)] at hu; exact hu.2),
      hmean]
  have ht0_ex : ∃ t0 ∈ Set.Icc (0 : ℝ) (1 / 2), I t0 = 0 := by
    rcases le_total (I 0) 0 with hle | hge
    · exact intermediate_value_Icc (by norm_num) hI_cont.continuousOn ⟨hle, by linarith⟩
    · exact intermediate_value_Icc' (by norm_num) hI_cont.continuousOn ⟨by linarith, hge⟩
  obtain ⟨t0, ht0, hI0⟩ := ht0_ex
  have hmean1 : ∫ u in t0..(t0 + 1 / 2), Ge u = 0 := hI0
  have hmean2 : ∫ u in (t0 + 1 / 2)..(t0 + 1), Ge u = 0 := by
    have h := intervalIntegral.integral_add_adjacent_intervals
      (hGe_cont.intervalIntegrable (μ := volume) t0 (t0 + 1 / 2))
      (hGe_cont.intervalIntegrable (μ := volume) (t0 + 1 / 2) (t0 + 1))
    rw [hGe_int_period t0 ht0.1 (by linarith [ht0.2]), hmean] at h
    linarith
  set E1 := ∫ s in t0..(t0 + 1 / 2), (ψ s) ^ 2
  set E2 := (∫ s in (t0 + 1 / 2)..1, (ψ s) ^ 2) + ∫ s in (0 : ℝ)..t0, (ψ s) ^ 2
  have hE1_add_E2 : E1 + E2 = ∫ s in (0 : ℝ)..1, (ψ s) ^ 2 := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hψ2 0 t0 le_rfl ht0.1 (by linarith [ht0.2]))
      (hψ2 t0 (t0 + 1 / 2) ht0.1 (by linarith) (by linarith [ht0.2]))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hψ2 0 (t0 + 1 / 2) le_rfl (by linarith [ht0.1]) (by linarith [ht0.2]))
      (hψ2 (t0 + 1 / 2) 1 (by linarith [ht0.1]) (by linarith [ht0.2]) le_rfl)
    dsimp [E1, E2]; linarith
  have hpair1 : ∀ u ∈ Set.Icc t0 (t0 + 1 / 2), ∀ v ∈ Set.Icc t0 (t0 + 1 / 2),
      (Ge v - Ge u) ^ 2 ≤ |v - u| * E1 := by
    have hord : ∀ {a b : ℝ}, t0 ≤ a → a ≤ b → b ≤ t0 + 1 / 2 → (Ge b - Ge a) ^ 2 ≤ (b - a) * E1 := by
      intro a b ha hab hb
      rw [hGe_le1 b (by linarith [ht0.2]), hGe_le1 a (by linarith [ht0.2]),
        ← hftc a b (by linarith [ht0.1]) hab (by linarith [ht0.2])]
      have hcs := sq_integral_le_sub_mul_integral_sq hab
        (hψ1 a b (by linarith [ht0.1]) hab (by linarith [ht0.2]))
        (hψ2 a b (by linarith [ht0.1]) hab (by linarith [ht0.2]))
      have hmono : ∫ s in a..b, (ψ s) ^ 2 ≤ E1 := by
        have h1 := intervalIntegral.integral_add_adjacent_intervals
          (hψ2 t0 a ht0.1 ha (by linarith [ht0.2])) (hψ2 a b (by linarith [ht0.1]) hab (by linarith [ht0.2]))
        have h2 := intervalIntegral.integral_add_adjacent_intervals
          (hψ2 t0 b ht0.1 (ha.trans hab) (by linarith [ht0.2]))
          (hψ2 b (t0 + 1 / 2) (by linarith [ht0.1]) hb (by linarith [ht0.2]))
        have hnn1 : 0 ≤ ∫ s in t0..a, (ψ s) ^ 2 := intervalIntegral.integral_nonneg ha fun _ _ => sq_nonneg _
        have hnn2 : 0 ≤ ∫ s in b..(t0 + 1 / 2), (ψ s) ^ 2 := intervalIntegral.integral_nonneg hb fun _ _ => sq_nonneg _
        dsimp [E1]; linarith
      exact hcs.trans (mul_le_mul_of_nonneg_left hmono (by linarith))
    intro u hu v hv
    rcases le_total u v with huv | hvu
    · rw [abs_of_nonneg (by linarith)]; exact hord hu.1 huv hv.2
    · rw [abs_of_nonpos (by linarith), show -(v - u) = u - v by ring,
        show (Ge v - Ge u) ^ 2 = (Ge u - Ge v) ^ 2 by ring]
      exact hord hv.1 hvu hu.2
  have hpair2 : ∀ u ∈ Set.Icc (t0 + 1 / 2) (t0 + 1), ∀ v ∈ Set.Icc (t0 + 1 / 2) (t0 + 1),
      (Ge v - Ge u) ^ 2 ≤ |v - u| * E2 := by
    have hord : ∀ {a b : ℝ}, t0 + 1 / 2 ≤ a → a ≤ b → b ≤ t0 + 1 → (Ge b - Ge a) ^ 2 ≤ (b - a) * E2 := by
      intro a b ha hab hb
      have hnnE0 : 0 ≤ ∫ s in (0 : ℝ)..t0, (ψ s) ^ 2 := intervalIntegral.integral_nonneg ht0.1 fun _ _ => sq_nonneg _
      have hnnE1 : 0 ≤ ∫ s in (t0 + 1 / 2)..1, (ψ s) ^ 2 :=
        intervalIntegral.integral_nonneg (by linarith [ht0.2]) fun _ _ => sq_nonneg _
      by_cases hb1 : b ≤ 1
      · rw [hGe_le1 b hb1, hGe_le1 a (hab.trans hb1),
          ← hftc a b (by linarith [ht0.1]) hab hb1]
        have hcs := sq_integral_le_sub_mul_integral_sq hab
          (hψ1 a b (by linarith [ht0.1]) hab hb1) (hψ2 a b (by linarith [ht0.1]) hab hb1)
        have hmono : ∫ s in a..b, (ψ s) ^ 2 ≤ E2 := by
          have h1 := intervalIntegral.integral_add_adjacent_intervals
            (hψ2 (t0 + 1 / 2) a (by linarith [ht0.1]) ha (hab.trans hb1))
            (hψ2 a b (by linarith [ht0.1]) hab hb1)
          have h2 := intervalIntegral.integral_add_adjacent_intervals
            (hψ2 (t0 + 1 / 2) b (by linarith [ht0.1]) (ha.trans hab) hb1)
            (hψ2 b 1 (by linarith [ht0.1]) hb1 le_rfl)
          have hn1 : 0 ≤ ∫ s in (t0 + 1 / 2)..a, (ψ s) ^ 2 := intervalIntegral.integral_nonneg ha fun _ _ => sq_nonneg _
          have hn2 : 0 ≤ ∫ s in b..1, (ψ s) ^ 2 := intervalIntegral.integral_nonneg hb1 fun _ _ => sq_nonneg _
          dsimp [E2]; linarith
        exact hcs.trans (mul_le_mul_of_nonneg_left hmono (by linarith))
      · push Not at hb1
        by_cases ha1 : 1 ≤ a
        · rw [hGe_ge1 b hb1.le, hGe_ge1 a ha1,
            ← hftc (a - 1) (b - 1) (by linarith) (by linarith) (by linarith [ht0.2])]
          have hcs := sq_integral_le_sub_mul_integral_sq (by linarith : a - 1 ≤ b - 1)
            (hψ1 (a - 1) (b - 1) (by linarith) (by linarith) (by linarith [ht0.2]))
            (hψ2 (a - 1) (b - 1) (by linarith) (by linarith) (by linarith [ht0.2]))
          have hmono : ∫ s in (a - 1)..(b - 1), (ψ s) ^ 2 ≤ E2 := by
            have h1 := intervalIntegral.integral_add_adjacent_intervals
              (hψ2 0 (a - 1) le_rfl (by linarith) (by linarith [ht0.2]))
              (hψ2 (a - 1) (b - 1) (by linarith) (by linarith) (by linarith [ht0.2]))
            have h2 := intervalIntegral.integral_add_adjacent_intervals
              (hψ2 0 (b - 1) le_rfl (by linarith) (by linarith [ht0.2]))
              (hψ2 (b - 1) t0 (by linarith) (by linarith) (by linarith [ht0.2]))
            have hn1 : 0 ≤ ∫ s in (0 : ℝ)..(a - 1), (ψ s) ^ 2 :=
              intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
            have hn2 : 0 ≤ ∫ s in (b - 1)..t0, (ψ s) ^ 2 :=
              intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
            dsimp [E2]; linarith
          have hsub : (b - 1) - (a - 1) = b - a := by ring
          rw [hsub] at hcs
          exact hcs.trans (mul_le_mul_of_nonneg_left hmono (by linarith))
        · push Not at ha1
          have hdiff : Ge b - Ge a = (∫ s in a..1, ψ s) + ∫ s in (0 : ℝ)..(b - 1), ψ s := by
            rw [hGe_ge1 b hb1.le, hGe_le1 a ha1.le,
              hftc a 1 (by linarith [ht0.1]) ha1.le le_rfl,
              hftc 0 (b - 1) le_rfl (by linarith) (by linarith [ht0.2]), hper]
            ring
          rw [hdiff]
          have cs1 := sq_integral_le_sub_mul_integral_sq ha1.le
            (hψ1 a 1 (by linarith [ht0.1]) ha1.le le_rfl) (hψ2 a 1 (by linarith [ht0.1]) ha1.le le_rfl)
          have cs2 := sq_integral_le_sub_mul_integral_sq (by linarith : (0 : ℝ) ≤ b - 1)
            (hψ1 0 (b - 1) le_rfl (by linarith) (by linarith [ht0.2]))
            (hψ2 0 (b - 1) le_rfl (by linarith) (by linarith [ht0.2]))
          simp only [sub_zero] at cs2
          set A1 := ∫ s in a..1, ψ s
          set B1 := ∫ s in (0 : ℝ)..(b - 1), ψ s
          set J1 := ∫ s in a..1, (ψ s) ^ 2
          set J2 := ∫ s in (0 : ℝ)..(b - 1), (ψ s) ^ 2
          have hJ_le : J1 + J2 ≤ E2 := by
            have h1 := intervalIntegral.integral_add_adjacent_intervals
              (hψ2 (t0 + 1 / 2) a (by linarith [ht0.1]) ha ha1.le)
              (hψ2 a 1 (by linarith [ht0.1]) ha1.le le_rfl)
            have h2 := intervalIntegral.integral_add_adjacent_intervals
              (hψ2 0 (b - 1) le_rfl (by linarith) (by linarith [ht0.2]))
              (hψ2 (b - 1) t0 (by linarith) (by linarith) (by linarith [ht0.2]))
            have hn1 : 0 ≤ ∫ s in (t0 + 1 / 2)..a, (ψ s) ^ 2 := intervalIntegral.integral_nonneg ha fun _ _ => sq_nonneg _
            have hn2 : 0 ≤ ∫ s in (b - 1)..t0, (ψ s) ^ 2 := intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
            dsimp [J1, J2, E2]; linarith
          have hL1 : 0 < 1 - a := by linarith
          have hL2 : 0 < b - 1 := by linarith
          have hkey : (1 - a) * (b - 1) * (A1 + B1) ^ 2 ≤ (1 - a) * (b - 1) * ((b - a) * (J1 + J2)) := by
            have hid : (1 - a) * (b - 1) * ((b - a) * (J1 + J2)) - (1 - a) * (b - 1) * (A1 + B1) ^ 2 =
                (b - a) * (b - 1) * ((1 - a) * J1 - A1 ^ 2) +
                (b - a) * (1 - a) * ((b - 1) * J2 - B1 ^ 2) +
                ((b - 1) * A1 - (1 - a) * B1) ^ 2 := by ring
            nlinarith [mul_nonneg (mul_nonneg (show 0 ≤ b - a by linarith) hL2.le) (sub_nonneg.mpr cs1),
                       mul_nonneg (mul_nonneg (show 0 ≤ b - a by linarith) hL1.le) (sub_nonneg.mpr cs2),
                       sq_nonneg ((b - 1) * A1 - (1 - a) * B1)]
          have hcomb := le_of_mul_le_mul_left hkey (mul_pos hL1 hL2)
          exact hcomb.trans (mul_le_mul_of_nonneg_left hJ_le (by linarith))
    intro u hu v hv
    rcases le_total u v with huv | hvu
    · rw [abs_of_nonneg (by linarith)]; exact hord hu.1 huv hv.2
    · rw [abs_of_nonpos (by linarith), show -(v - u) = u - v by ring,
        show (Ge v - Ge u) ^ 2 = (Ge u - Ge v) ^ 2 by ring]
      exact hord hv.1 hvu hu.2
  have hv1 := mean_zero_interval_variance (by linarith : t0 < t0 + 1 / 2) hGe_cont hmean1 hpair1
  have hv2 := mean_zero_interval_variance (by linarith : t0 + 1 / 2 < t0 + 1) hGe_cont hmean2 hpair2
  have hsum_G2 : (∫ u in t0..(t0 + 1 / 2), (Ge u) ^ 2) + ∫ u in (t0 + 1 / 2)..(t0 + 1), (Ge u) ^ 2 =
      ∫ u in (0 : ℝ)..1, (G u) ^ 2 := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hGe2_int t0 (t0 + 1 / 2))
      (hGe2_int (t0 + 1 / 2) (t0 + 1)),
      hGe2_int_period t0 ht0.1 (by linarith [ht0.2])]
  have hlen1 : ((t0 + 1 / 2) - t0) ^ 2 / 6 = (1 / 24 : ℝ) := by ring
  have hlen2 : ((t0 + 1) - (t0 + 1 / 2)) ^ 2 / 6 = (1 / 24 : ℝ) := by ring
  rw [hlen1] at hv1
  rw [hlen2] at hv2
  linarith

/-- Split-cell unit-length Cauchy–Schwarz (zero division by $u$ or $1 - u$!):
for $0 \le u \le 1$, $(\int_u^1 f + \int_0^u g)^2 \le \int_u^1 f^2 + \int_0^u g^2$. -/
lemma split_unit_cauchy_schwarz {f g : ℝ → ℝ} {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hf1 : IntervalIntegrable f volume u 1) (hf2 : IntervalIntegrable (fun s => (f s) ^ 2) volume u 1)
    (hg1 : IntervalIntegrable g volume 0 u) (hg2 : IntervalIntegrable (fun s => (g s) ^ 2) volume 0 u) :
    ((∫ s in u..1, f s) + ∫ s in (0 : ℝ)..u, g s) ^ 2 ≤
      (∫ s in u..1, (f s) ^ 2) + ∫ s in (0 : ℝ)..u, (g s) ^ 2 := by
  set S := (∫ s in u..1, f s) + ∫ s in (0 : ℝ)..u, g s
  have h1 : 0 ≤ ∫ s in u..1, (f s - S) ^ 2 :=
    intervalIntegral.integral_nonneg hu1 fun _ _ => sq_nonneg _
  have h2 : 0 ≤ ∫ s in (0 : ℝ)..u, (g s - S) ^ 2 :=
    intervalIntegral.integral_nonneg hu0 fun _ _ => sq_nonneg _
  have ef : (fun s => (f s - S) ^ 2) = fun s => ((f s) ^ 2 - (2 * S) * f s) + S ^ 2 := by ext s; ring
  have eg : (fun s => (g s - S) ^ 2) = fun s => ((g s) ^ 2 - (2 * S) * g s) + S ^ 2 := by ext s; ring
  rw [ef, intervalIntegral.integral_add (hf2.sub (hf1.const_mul _)) (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_sub hf2 (hf1.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at h1
  rw [eg, intervalIntegral.integral_add (hg2.sub (hg1.const_mul _)) (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_sub hg2 (hg1.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at h2
  dsimp [S] at h1 h2 ⊢
  nlinarith

/-- **Pure-Rational $2/3$ Periodic Variance Bound** (zero $\pi$, zero Fourier!): -/
theorem binH_variance_le_two_thirds {N n : ℕ} (hN : 1 ≤ N) (hn : 2 ≤ n)
    {A B : Finset ℤ} (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * N))
    (hcard : A.card = B.card) :
    ∫ u in (0 : ℝ)..1, (binH N n A B u - (-2 * muF N A)) ^ 2 ≤
      (2 / (3 * (n : ℝ) ^ 2)) * (1 - (1 / (n : ℝ)) *
        ∫ u in (0 : ℝ)..1, ((binZ N n A B 0 u + binZ N n A B n u) ^ 2 +
          ∑ i ∈ Finset.Ico 1 n, (binZ N n A B i u) ^ 2)) := by
  obtain ⟨hA, hB⟩ := card_eq_of_partition hdisj hunion hcard
  have hn_pos : (0 : ℝ) < n := by positivity
  set Δ : ℝ := 2 / (n : ℝ)
  have hΔ_pos : 0 < Δ := by positivity
  -- Define G(u) = (2/n) * ∑_{k<n} H(-1 + (k + u)*Δ) - (-2*muF)
  let G : ℝ → ℝ := fun u =>
    Δ * (∑ k ∈ Finset.range n, stepHAntideriv N A B (-1 + ((k : ℝ) + u) * Δ)) - (-2 * muF N A)
  have hG_cont : Continuous G := by
    dsimp [G]
    have hc := continuous_stepHAntideriv N A B
    fun_prop
  have hG_eq_binH : ∀ u ∈ Set.Icc (0 : ℝ) 1, G u = binH N n A B u - (-2 * muF N A) := by
    intro u hu
    dsimp [G, Δ]
    rw [binH_eq_sum_antideriv hN hn hdisj hunion hcard hu.1 hu.2]
  have hper : G 1 = G 0 := by
    dsimp [G]
    congr 2
    have hs1 := Finset.sum_range_succ' (fun k => stepHAntideriv N A B (-1 + (k : ℝ) * Δ)) n
    have hs0 := Finset.sum_range_succ (fun k => stepHAntideriv N A B (-1 + (k : ℝ) * Δ)) n
    have hH0 : stepHAntideriv N A B (-1 + (0 : ℝ) * Δ) = 0 := by
      unfold stepHAntideriv
      rw [stepFAntideriv_eq_zero_of_le_neg_one hN (hunion ▸ Finset.subset_union_left) (by norm_num),
        stepFAntideriv_eq_zero_of_le_neg_one hN (hunion ▸ Finset.subset_union_right) (by norm_num), sub_self]
    have hHn : stepHAntideriv N A B (-1 + (n : ℝ) * Δ) = 0 := by
      have hnΔ : -1 + (n : ℝ) * Δ = 1 := by dsimp [Δ]; field_simp; ring
      rw [hnΔ]; unfold stepHAntideriv
      rw [stepFAntideriv_eq_one_of_ge_one hN (hunion ▸ Finset.subset_union_left) hA le_rfl,
        stepFAntideriv_eq_one_of_ge_one hN (hunion ▸ Finset.subset_union_right) hB le_rfl, sub_self]
    have hc1 : ∑ k ∈ Finset.range n, stepHAntideriv N A B (-1 + ((k : ℝ) + 1) * Δ) =
        ∑ k ∈ Finset.range n, stepHAntideriv N A B (-1 + ((k + 1 : ℕ) : ℝ) * Δ) :=
      Finset.sum_congr rfl fun k _ => by push_cast; rfl
    have hc0 : ∑ k ∈ Finset.range n, stepHAntideriv N A B (-1 + ((k : ℝ) + 0) * Δ) =
        ∑ k ∈ Finset.range n, stepHAntideriv N A B (-1 + (k : ℝ) * Δ) :=
      Finset.sum_congr rfl fun k _ => by rw [add_zero]
    simp only [Nat.cast_zero] at hs1
    rw [hc1, hc0]; linarith
  have hmean : ∫ u in (0 : ℝ)..1, G u = 0 := by
    have hc : ∫ u in (0 : ℝ)..1, G u = ∫ u in (0 : ℝ)..1, (binH N n A B u - (-2 * muF N A)) :=
      intervalIntegral.integral_congr fun u hu => hG_eq_binH u (by rwa [Set.uIcc_of_le (by norm_num)] at hu)
    rw [hc, intervalIntegral.integral_sub
      ((continuous_binH hN (by omega) A B).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),
      integral_binH_eq hN hn hdisj hunion hcard, intervalIntegral.integral_const, smul_eq_mul]
    ring
  -- Define hk(s) = stepH N A B (-1 + (k + s)*Δ), Phi(s) = ∑_{k<n} hk(s), psi(s) = (4/n^2) * Phi(s)
  let hk (k : ℕ) (s : ℝ) : ℝ := stepH N A B (-1 + ((k : ℝ) + s) * Δ)
  let Phi (s : ℝ) : ℝ := ∑ k ∈ Finset.range n, hk k s
  let ψ (s : ℝ) : ℝ := (4 / (n : ℝ) ^ 2) * Phi s
  have hsq1 : ∀ x : ℝ, x ^ 2 ≤ 1 → |x| ≤ 1 := fun x hx => abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hhk_int : ∀ (k : ℕ) (a b : ℝ), a ≤ b → IntervalIntegrable (hk k) volume a b := by
    intro k a b hab
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have hm : Measurable (hk k) := (measurable_stepH N A B).comp
      (measurable_const.add ((measurable_const.add measurable_id).mul_const Δ))
    refine MeasureTheory.IntegrableOn.of_bound (by simp) hm.aestronglyMeasurable 1 ?_
    filter_upwards with s
    rw [Real.norm_eq_abs]
    exact hsq1 _ (stepH_sq_le_one hN hdisj hunion _)
  have hhk_prod_int : ∀ (k m : ℕ) (a b : ℝ), a ≤ b →
      IntervalIntegrable (fun s => hk k s * hk m s) volume a b := by
    intro k m a b hab
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have hm1 : Measurable (hk k) := (measurable_stepH N A B).comp
      (measurable_const.add ((measurable_const.add measurable_id).mul_const Δ))
    have hm2 : Measurable (hk m) := (measurable_stepH N A B).comp
      (measurable_const.add ((measurable_const.add measurable_id).mul_const Δ))
    refine MeasureTheory.IntegrableOn.of_bound (by simp) (hm1.mul hm2).aestronglyMeasurable 1 ?_
    filter_upwards with s
    rw [Real.norm_eq_abs, abs_mul]
    have b1 : |hk k s| ≤ 1 := hsq1 _ (stepH_sq_le_one hN hdisj hunion _)
    have b2 : |hk m s| ≤ 1 := hsq1 _ (stepH_sq_le_one hN hdisj hunion _)
    nlinarith [abs_nonneg (hk k s), abs_nonneg (hk m s)]
  have hPhi_int : ∀ a b : ℝ, a ≤ b → IntervalIntegrable Phi volume a b := fun a b hab =>
    intervalIntegrable_finsetSum (Finset.range n) fun k _ => hhk_int k a b hab
  have hPhi_sq_int : ∀ a b : ℝ, a ≤ b → IntervalIntegrable (fun s => (Phi s) ^ 2) volume a b := by
    intro a b hab
    have hexp : (fun s => (Phi s) ^ 2) =
        fun s => ∑ k ∈ Finset.range n, ∑ m ∈ Finset.range n, hk k s * hk m s := by
      ext s; dsimp [Phi]; rw [sq, Finset.sum_mul_sum]
    rw [hexp]
    exact intervalIntegrable_finsetSum _ fun k _ =>
      intervalIntegrable_finsetSum _ fun m _ => hhk_prod_int k m a b hab
  have hhk_ftc : ∀ (k : ℕ) (a b : ℝ), a ≤ b →
      ∫ s in a..b, hk k s = ((n : ℝ) / 2) *
        (stepHAntideriv N A B (-1 + ((k : ℝ) + b) * Δ) -
         stepHAntideriv N A B (-1 + ((k : ℝ) + a) * Δ)) := by
    intro k a b hab
    have hmul := intervalIntegral.integral_comp_mul_right
      (fun w => stepH N A B (-1 + (k : ℝ) * Δ + w)) hΔ_pos.ne' (a := a) (b := b)
    simp only [smul_eq_mul] at hmul
    have hc : (fun s => stepH N A B (-1 + (k : ℝ) * Δ + s * Δ)) = hk k := by
      ext s; dsimp [hk]; congr 1; ring
    rw [hc] at hmul
    have hadd := intervalIntegral.integral_comp_add_left
      (stepH N A B) (-1 + (k : ℝ) * Δ) (a := a * Δ) (b := b * Δ)
    have h1 : Δ * ∫ s in a..b, hk k s =
        ∫ x in (-1 + ((k : ℝ) + a) * Δ)..(-1 + ((k : ℝ) + b) * Δ), stepH N A B x := by
      have eL : -1 + (k : ℝ) * Δ + a * Δ = -1 + ((k : ℝ) + a) * Δ := by ring
      have eR : -1 + (k : ℝ) * Δ + b * Δ = -1 + ((k : ℝ) + b) * Δ := by ring
      rw [eL, eR] at hadd
      rw [← hadd, hmul]
      have hΔ_ne : Δ ≠ 0 := hΔ_pos.ne'
      field_simp
    have habΔ : -1 + ((k : ℝ) + a) * Δ ≤ -1 + ((k : ℝ) + b) * Δ := by nlinarith
    have hintS : ∀ S : Finset ℤ, IntervalIntegrable (stepF N S) volume
        (-1 + ((k : ℝ) + a) * Δ) (-1 + ((k : ℝ) + b) * Δ) := by
      intro S; unfold stepF
      exact intervalIntegrable_finsetSum S fun j _ => by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le habΔ]
        exact (continuous_const.integrableOn_Ioc).indicator measurableSet_Ioc
    unfold stepH at h1
    rw [intervalIntegral.integral_sub (hintS A) (hintS B),
      integral_stepF_eq_antideriv_sub hN A habΔ,
      integral_stepF_eq_antideriv_sub hN B habΔ] at h1
    unfold stepHAntideriv
    have eInv : (n : ℝ) / 2 = 1 / Δ := by dsimp [Δ]; field_simp
    have hΔ_ne : Δ ≠ 0 := hΔ_pos.ne'
    have h1' : Δ * ∫ s in a..b, hk k s =
        (stepFAntideriv N A (-1 + ((k : ℝ) + b) * Δ) - stepFAntideriv N B (-1 + ((k : ℝ) + b) * Δ)) -
        (stepFAntideriv N A (-1 + ((k : ℝ) + a) * Δ) - stepFAntideriv N B (-1 + ((k : ℝ) + a) * Δ)) := by
      linarith
    rw [eInv, ← h1']
    field_simp
  have hψ_ftc : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 → ∫ s in a..b, ψ s = G b - G a := by
    intro a b _ hab _
    dsimp [ψ, Phi, G]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum (fun k _ => hhk_int k a b hab)]
    simp_rw [hhk_ftc _ a b hab]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    have e : (4 / (n : ℝ) ^ 2) * (((n : ℝ) / 2) *
        (∑ x ∈ Finset.range n, stepHAntideriv N A B (-1 + ((x : ℝ) + b) * Δ) -
         ∑ x ∈ Finset.range n, stepHAntideriv N A B (-1 + ((x : ℝ) + a) * Δ))) =
        Δ * ∑ x ∈ Finset.range n, stepHAntideriv N A B (-1 + ((x : ℝ) + b) * Δ) -
        Δ * ∑ x ∈ Finset.range n, stepHAntideriv N A B (-1 + ((x : ℝ) + a) * Δ) := by
      dsimp [Δ]; field_simp; ring
    linarith
  have h1_24 := periodic_variance_le_one_twentyfourth hG_cont hper hmean
    (fun a b _ hab _ => (hPhi_int a b hab).const_mul _)
    (fun a b _ hab _ => by
      have he : (fun s => (ψ s) ^ 2) = fun s => (4 / (n : ℝ) ^ 2) ^ 2 * (Phi s) ^ 2 := by
        ext s; dsimp [ψ]; ring
      rw [he]; exact (hPhi_sq_int a b hab).const_mul _)
    hψ_ftc
  -- Now prove ∫_0^1 Phi(s)^2 ds + n * ∫_0^1 ((z_0 + z_n)^2 + ∑_{1..n-1} z_i^2) du ≤ n^2!
  have hPhi_mean_zero : ∫ s in (0 : ℝ)..1, Phi s = 0 := by
    have h := hψ_ftc 0 1 le_rfl (by norm_num) le_rfl
    rw [hper, sub_self] at h
    dsimp [ψ] at h
    rw [intervalIntegral.integral_const_mul] at h
    have hne : (4 : ℝ) / (n : ℝ) ^ 2 ≠ 0 := by positivity
    exact (mul_eq_zero.mp h).resolve_left hne
  let rk (k : ℕ) (s : ℝ) : ℝ := hk k s - (1 / (n : ℝ)) * Phi s
  have hrk_int : ∀ (k : ℕ) (a b : ℝ), a ≤ b → IntervalIntegrable (rk k) volume a b :=
    fun k a b hab => (hhk_int k a b hab).sub ((hPhi_int a b hab).const_mul _)
  have hrk_sq_int : ∀ (k : ℕ) (a b : ℝ), a ≤ b →
      IntervalIntegrable (fun s => (rk k s) ^ 2) volume a b := by
    intro k a b hab
    have he : (fun s => (rk k s) ^ 2) = fun s =>
        ((hk k s * hk k s) - (2 / (n : ℝ)) * (∑ m ∈ Finset.range n, hk k s * hk m s)) +
        (1 / (n : ℝ)) ^ 2 * (Phi s) ^ 2 := by
      ext s; dsimp [rk, Phi]; rw [← Finset.mul_sum]; ring
    rw [he]
    exact (((hhk_prod_int k k a b hab).sub
      ((intervalIntegrable_finsetSum _ fun m _ => hhk_prod_int k m a b hab).const_mul _)).add
      ((hPhi_sq_int a b hab).const_mul _))
  -- Pointwise for u ∈ [0, 1], express z_0+z_n and z_i (1 ≤ i < n) via rk and apply split_unit_cauchy_schwarz
  have hcell_pt : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      (binZ N n A B 0 u + binZ N n A B n u) ^ 2 + ∑ i ∈ Finset.Ico 1 n, (binZ N n A B i u) ^ 2 ≤
        ∑ k ∈ Finset.range n, ∫ s in (0 : ℝ)..1, (rk k s) ^ 2 := by
    intro u hu
    have hz_split : ∀ i : ℕ, 1 ≤ i → i < n →
        binZ N n A B i u = (∫ s in u..1, rk (i - 1) s) + ∫ s in (0 : ℝ)..u, rk i s := by
      intro i hi1 _
      have h1 := hhk_ftc (i - 1) u 1 hu.2
      have h2 := hhk_ftc i 0 u hu.1
      have hi_sub : (((i - 1 : ℕ) : ℝ) + 1) = (i : ℝ) := by exact_mod_cast (show i - 1 + 1 = i by omega)
      have hphi_01 : (∫ s in u..1, (1 / (n : ℝ)) * Phi s) + (∫ s in (0 : ℝ)..u, (1 / (n : ℝ)) * Phi s) = 0 := by
        rw [add_comm, intervalIntegral.integral_add_adjacent_intervals
          ((hPhi_int 0 u hu.1).const_mul _) ((hPhi_int u 1 hu.2).const_mul _),
          intervalIntegral.integral_const_mul, hPhi_mean_zero, mul_zero]
      dsimp [rk]
      rw [intervalIntegral.integral_sub (hhk_int (i - 1) u 1 hu.2) ((hPhi_int u 1 hu.2).const_mul _),
        intervalIntegral.integral_sub (hhk_int i 0 u hu.1) ((hPhi_int 0 u hu.1).const_mul _)]
      have hsum_hk : (∫ s in u..1, hk (i - 1) s) + (∫ s in (0 : ℝ)..u, hk i s) = binZ N n A B i u := by
        rw [h1, h2, hi_sub]
        unfold binZ binF binG
        rw [integral_stepF_eq_antideriv_sub hN A (binLeft_le_binRight (by omega) i u),
          integral_stepF_eq_antideriv_sub hN B (binLeft_le_binRight (by omega) i u)]
        unfold stepHAntideriv binLeft binRight
        have e1 : ((i - 1 : ℕ) : ℝ) + u = (i : ℝ) - 1 + u := by rw [← hi_sub]; ring
        have e2 : (i : ℝ) + 0 = (i : ℝ) := add_zero _
        rw [e1, e2]; dsimp [Δ]; ring
      linarith
    have hz_wrap : binZ N n A B 0 u + binZ N n A B n u =
        (∫ s in u..1, rk (n - 1) s) + ∫ s in (0 : ℝ)..u, rk 0 s := by
      have h1 := hhk_ftc (n - 1) u 1 hu.2
      have h2 := hhk_ftc 0 0 u hu.1
      have hn_sub : (((n - 1 : ℕ) : ℝ) + 1) = (n : ℝ) := by exact_mod_cast (show n - 1 + 1 = n by omega)
      have hphi_01 : (∫ s in u..1, (1 / (n : ℝ)) * Phi s) + (∫ s in (0 : ℝ)..u, (1 / (n : ℝ)) * Phi s) = 0 := by
        rw [add_comm, intervalIntegral.integral_add_adjacent_intervals
          ((hPhi_int 0 u hu.1).const_mul _) ((hPhi_int u 1 hu.2).const_mul _),
          intervalIntegral.integral_const_mul, hPhi_mean_zero, mul_zero]
      dsimp [rk]
      rw [intervalIntegral.integral_sub (hhk_int (n - 1) u 1 hu.2) ((hPhi_int u 1 hu.2).const_mul _),
        intervalIntegral.integral_sub (hhk_int 0 0 u hu.1) ((hPhi_int 0 u hu.1).const_mul _)]
      have hL0 : binLeft n 0 u ≤ -1 := by
        unfold binLeft
        have : ((-1 : ℝ) + u) * (2 / (n : ℝ)) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith [hu.2]) (by positivity)
        linarith
      have hRn : 1 ≤ binRight n n u := by
        unfold binRight
        have : ((n : ℝ) + u) * (2 / (n : ℝ)) = 2 + u * (2 / (n : ℝ)) := by field_simp
        have hnn : 0 ≤ u * (2 / (n : ℝ)) := mul_nonneg hu.1 (by positivity)
        linarith
      have hH_neg1 : stepHAntideriv N A B (-1) = 0 := by
        unfold stepHAntideriv
        rw [stepFAntideriv_eq_zero_of_le_neg_one hN (hunion ▸ Finset.subset_union_left) le_rfl,
          stepFAntideriv_eq_zero_of_le_neg_one hN (hunion ▸ Finset.subset_union_right) le_rfl, sub_self]
      have hH_L0 : stepHAntideriv N A B (binLeft n 0 u) = 0 := by
        unfold stepHAntideriv
        rw [stepFAntideriv_eq_zero_of_le_neg_one hN (hunion ▸ Finset.subset_union_left) hL0,
          stepFAntideriv_eq_zero_of_le_neg_one hN (hunion ▸ Finset.subset_union_right) hL0, sub_self]
      have hH_1 : stepHAntideriv N A B (-1 + (n : ℝ) * Δ) = 0 := by
        have e : -1 + (n : ℝ) * Δ = 1 := by dsimp [Δ]; field_simp; ring
        rw [e]; unfold stepHAntideriv
        rw [stepFAntideriv_eq_one_of_ge_one hN (hunion ▸ Finset.subset_union_left) hA le_rfl,
          stepFAntideriv_eq_one_of_ge_one hN (hunion ▸ Finset.subset_union_right) hB le_rfl, sub_self]
      have hH_Rn : stepHAntideriv N A B (binRight n n u) = 0 := by
        unfold stepHAntideriv
        rw [stepFAntideriv_eq_one_of_ge_one hN (hunion ▸ Finset.subset_union_left) hA hRn,
          stepFAntideriv_eq_one_of_ge_one hN (hunion ▸ Finset.subset_union_right) hB hRn, sub_self]
      have hsum_hk : (∫ s in u..1, hk (n - 1) s) + (∫ s in (0 : ℝ)..u, hk 0 s) =
          binZ N n A B 0 u + binZ N n A B n u := by
        rw [h1, h2, hn_sub]
        unfold binZ binF binG
        rw [integral_stepF_eq_antideriv_sub hN A (binLeft_le_binRight (by omega) 0 u),
          integral_stepF_eq_antideriv_sub hN B (binLeft_le_binRight (by omega) 0 u),
          integral_stepF_eq_antideriv_sub hN A (binLeft_le_binRight (by omega) n u),
          integral_stepF_eq_antideriv_sub hN B (binLeft_le_binRight (by omega) n u)]
        have eqF : ∀ x, stepFAntideriv N A x - stepFAntideriv N B x = stepHAntideriv N A B x :=
          fun _ => rfl
        have e_n1 : -1 + (((n - 1 : ℕ) : ℝ) + u) * Δ = binLeft n n u := by
          unfold binLeft; dsimp [Δ]
          have h1' : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by linarith
          rw [h1']
        have e_0u : -1 + (((0 : ℕ) : ℝ) + u) * Δ = binRight n 0 u := by
          unfold binRight; simp [Δ]
        have e_00 : -1 + (((0 : ℕ) : ℝ) + 0) * Δ = -1 := by simp
        rw [e_n1, e_0u, e_00, hH_1, hH_neg1]
        have lhs_z : ((n : ℝ) / 2) * (stepFAntideriv N A (binRight n 0 u) - stepFAntideriv N A (binLeft n 0 u)) -
            ((n : ℝ) / 2) * (stepFAntideriv N B (binRight n 0 u) - stepFAntideriv N B (binLeft n 0 u)) +
            (((n : ℝ) / 2) * (stepFAntideriv N A (binRight n n u) - stepFAntideriv N A (binLeft n n u)) -
             ((n : ℝ) / 2) * (stepFAntideriv N B (binRight n n u) - stepFAntideriv N B (binLeft n n u))) =
            ((n : ℝ) / 2) * (stepHAntideriv N A B (binRight n 0 u) - stepHAntideriv N A B (binLeft n 0 u) +
              stepHAntideriv N A B (binRight n n u) - stepHAntideriv N A B (binLeft n n u)) := by
          unfold stepHAntideriv; ring
        rw [lhs_z, hH_L0, hH_Rn]; ring
      linarith
    -- Apply split_unit_cauchy_schwarz to wrap term and each i ∈ Ico 1 n!
    have hcs_w : (binZ N n A B 0 u + binZ N n A B n u) ^ 2 ≤
        (∫ s in u..1, (rk (n - 1) s) ^ 2) + ∫ s in (0 : ℝ)..u, (rk 0 s) ^ 2 := by
      rw [hz_wrap]
      exact split_unit_cauchy_schwarz hu.1 hu.2 (hrk_int _ u 1 hu.2) (hrk_sq_int _ u 1 hu.2)
        (hrk_int _ 0 u hu.1) (hrk_sq_int _ 0 u hu.1)
    have hcs_i : ∑ i ∈ Finset.Ico 1 n, (binZ N n A B i u) ^ 2 ≤
        ∑ i ∈ Finset.Ico 1 n, ((∫ s in u..1, (rk (i - 1) s) ^ 2) + ∫ s in (0 : ℝ)..u, (rk i s) ^ 2) := by
      refine Finset.sum_le_sum fun i hi => ?_
      simp only [Finset.mem_Ico] at hi
      rw [hz_split i hi.1 hi.2]
      exact split_unit_cauchy_schwarz hu.1 hu.2 (hrk_int _ u 1 hu.2) (hrk_sq_int _ u 1 hu.2)
        (hrk_int _ 0 u hu.1) (hrk_sq_int _ 0 u hu.1)
    -- Re-index sums to ∑_{k < n} (∫_0^u rk^2 + ∫_u^1 rk^2) = ∑_{k < n} ∫_0^1 rk^2
    have hreidx1 : (∫ s in u..1, (rk (n - 1) s) ^ 2) +
        ∑ i ∈ Finset.Ico 1 n, (∫ s in u..1, (rk (i - 1) s) ^ 2) =
        ∑ k ∈ Finset.range n, ∫ s in u..1, (rk k s) ^ 2 := by
      have hbij : ∑ i ∈ Finset.Ico 1 n, (∫ s in u..1, (rk (i - 1) s) ^ 2) =
          ∑ k ∈ Finset.range (n - 1), ∫ s in u..1, (rk k s) ^ 2 := by
        refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢; omega
        · intro i1 hi1 i2 hi2 h; simp only [Finset.mem_Ico] at hi1 hi2; omega
        · intro k hk; simp only [Finset.mem_range] at hk
          exact ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intros; rfl
      have hn_eq : n - 1 + 1 = n := by omega
      have hsucc := Finset.sum_range_succ (fun k => ∫ s in u..1, (rk k s) ^ 2) (n - 1)
      rw [hn_eq] at hsucc
      linarith
    have hreidx2 : (∫ s in (0 : ℝ)..u, (rk 0 s) ^ 2) +
        ∑ i ∈ Finset.Ico 1 n, (∫ s in (0 : ℝ)..u, (rk i s) ^ 2) =
        ∑ k ∈ Finset.range n, ∫ s in (0 : ℝ)..u, (rk k s) ^ 2 := by
      have hr : Finset.range n = insert 0 (Finset.Ico 1 n) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hr, Finset.sum_insert (by simp)]
    have htot_k : (∑ k ∈ Finset.range n, ∫ s in (0 : ℝ)..u, (rk k s) ^ 2) +
        (∑ k ∈ Finset.range n, ∫ s in u..1, (rk k s) ^ 2) =
        ∑ k ∈ Finset.range n, ∫ s in (0 : ℝ)..1, (rk k s) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => intervalIntegral.integral_add_adjacent_intervals
        (hrk_sq_int k 0 u hu.1) (hrk_sq_int k u 1 hu.2)
    rw [Finset.sum_add_distrib] at hcs_i
    linarith
  -- Bound ∑_{k < n} ∫_0^1 rk(s)^2 ds ≤ n - (1/n) * ∫_0^1 Phi(s)^2 ds!
  have hrk_pyth : ∑ k ∈ Finset.range n, (∫ s in (0 : ℝ)..1, (rk k s) ^ 2) ≤
      (n : ℝ) - (1 / (n : ℝ)) * ∫ s in (0 : ℝ)..1, (Phi s) ^ 2 := by
    rw [← intervalIntegral.integral_finsetSum (fun k _ => hrk_sq_int k 0 1 (by norm_num))]
    have hpt_s : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ∑ k ∈ Finset.range n, (rk k s) ^ 2 ≤ (n : ℝ) - (1 / (n : ℝ)) * (Phi s) ^ 2 := by
      intro s _
      have hexp : ∑ k ∈ Finset.range n, (rk k s) ^ 2 =
          (∑ k ∈ Finset.range n, (hk k s) ^ 2) - (1 / (n : ℝ)) * (Phi s) ^ 2 := by
        have h1 : ∀ k, (rk k s) ^ 2 =
            (hk k s) ^ 2 - (2 / (n : ℝ)) * Phi s * hk k s + (1 / (n : ℝ)) ^ 2 * (Phi s) ^ 2 := by
          intro k; dsimp [rk]; ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        dsimp [Phi]
        have hn_ne : (n : ℝ) ≠ 0 := by positivity
        field_simp; ring
      have hle_n : ∑ k ∈ Finset.range n, (hk k s) ^ 2 ≤ (n : ℝ) := by
        have h1 : ∑ k ∈ Finset.range n, (hk k s) ^ 2 ≤ ∑ _k ∈ Finset.range n, (1 : ℝ) :=
          Finset.sum_le_sum fun k _ => stepH_sq_le_one hN hdisj hunion _
        simpa using h1
      linarith
    have hint_le := intervalIntegral.integral_mono_on (by norm_num)
      (intervalIntegrable_finsetSum (Finset.range n) fun k _ => hrk_sq_int k 0 1 (by norm_num))
      ((continuous_const.intervalIntegrable _ _).sub ((hPhi_sq_int 0 1 (by norm_num)).const_mul _))
      hpt_s
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      ((hPhi_sq_int 0 1 (by norm_num)).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hint_le
    linarith
  -- Integrate hcell_pt over u ∈ [0, 1] and combine with h1_24!
  have hc_zsum : Continuous (fun u => (binZ N n A B 0 u + binZ N n A B n u) ^ 2 +
      ∑ i ∈ Finset.Ico 1 n, (binZ N n A B i u) ^ 2) :=
    (((continuous_binZ hN (by omega) A B 0).add (continuous_binZ hN (by omega) A B n)).pow 2).add
      (continuous_finsetSum _ fun i _ => (continuous_binZ hN (by omega) A B i).pow 2)
  have hz_int_le : ∫ u in (0 : ℝ)..1, ((binZ N n A B 0 u + binZ N n A B n u) ^ 2 +
      ∑ i ∈ Finset.Ico 1 n, (binZ N n A B i u) ^ 2) ≤
      (n : ℝ) - (1 / (n : ℝ)) * ∫ s in (0 : ℝ)..1, (Phi s) ^ 2 := by
    have h1 := intervalIntegral.integral_mono_on (by norm_num)
      (hc_zsum.intervalIntegrable _ _) (continuous_const.intervalIntegrable (μ := volume) _ _) hcell_pt
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at h1
    exact h1.trans hrk_pyth
  have hG_sq_eq : ∫ u in (0 : ℝ)..1, (binH N n A B u - (-2 * muF N A)) ^ 2 =
      ∫ u in (0 : ℝ)..1, (G u) ^ 2 :=
    intervalIntegral.integral_congr fun u hu => by
      rw [hG_eq_binH u (by rwa [Set.uIcc_of_le (by norm_num)] at hu)]
  have hψ_sq_eq : ∫ s in (0 : ℝ)..1, (ψ s) ^ 2 =
      (16 / (n : ℝ) ^ 4) * ∫ s in (0 : ℝ)..1, (Phi s) ^ 2 := by
    have he : (fun s => (ψ s) ^ 2) = fun s => (16 / (n : ℝ) ^ 4) * (Phi s) ^ 2 := by
      ext s; dsimp [ψ]; ring
    rw [he, intervalIntegral.integral_const_mul]
  rw [hG_sq_eq]
  rw [hψ_sq_eq] at h1_24
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  -- Multiply hz_int_le by (2 / (3 * n^3)) > 0:
  have hscale_pos : 0 ≤ 2 / (3 * (n : ℝ) ^ 3) := by positivity
  have hm := mul_le_mul_of_nonneg_left hz_int_le hscale_pos
  have e1 : (2 / (3 * (n : ℝ) ^ 3)) * ((n : ℝ) - (1 / (n : ℝ)) * ∫ s in (0 : ℝ)..1, (Phi s) ^ 2) =
      (2 / (3 * (n : ℝ) ^ 2)) - (1 / 24 : ℝ) * ((16 / (n : ℝ) ^ 4) * ∫ s in (0 : ℝ)..1, (Phi s) ^ 2) := by
    field_simp; ring
  have e2 : (2 / (3 * (n : ℝ) ^ 2)) * (1 - (1 / (n : ℝ)) *
      ∫ u in (0 : ℝ)..1, ((binZ N n A B 0 u + binZ N n A B n u) ^ 2 +
        ∑ i ∈ Finset.Ico 1 n, (binZ N n A B i u) ^ 2)) =
      (2 / (3 * (n : ℝ) ^ 2)) - (2 / (3 * (n : ℝ) ^ 3)) *
        ∫ u in (0 : ℝ)..1, ((binZ N n A B 0 u + binZ N n A B n u) ^ 2 +
          ∑ i ∈ Finset.Ico 1 n, (binZ N n A B i u) ^ 2) := by
    field_simp
  rw [e2]
  linarith

end Erdos36
