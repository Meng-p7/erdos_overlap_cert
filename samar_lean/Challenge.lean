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

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.LiminfLimsup

/-!
# Palomar Challenge: Lower Bound of 0.38063623241689865 for Erdős's Minimum Overlap Problem (Erdős Problem #36)

Reproduces verbatim the upstream definitions `Overlap`, `MaxOverlap`, `M`, and
`MinOverlapQuotient` from `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/36.lean`), together with the explicit constant
`erdos_36.variants.lower.answer := 12555418894499731 / 32985348806070000` and the four target theorem statements:

- `minOverlap_lower_bound`
- `Erdos36.erdos_36_lower_liminf`
- `Erdos36.erdos_36.variants.lower`
- `Erdos36.erdos_36_lower_exists`
-/

@[expose] public section

namespace Erdos36

/--
The number of solutions to the equation $a - b = k$, for $a \in A$ and $b \in B$.
This represents the "overlap" between sets $A$ and $B$ for a given difference $k$.
-/
def Overlap (A B : Finset ℤ) (k : ℤ) : ℕ := ((A.product B).filter <| fun (a, b) => a - b = k).card

/--
The maximum overlap for a given pair of sets $A$ and $B$,
taken over all possible integer differences $k$.
-/
noncomputable def MaxOverlap (A B : Finset ℤ) : ℕ := iSup <| Overlap A B

/--
Let $A$ and $B$ be two complementary subsets, a splitting of the numbers $\{1, 2, \dots, 2n\}$,
such that both have the same cardinality $n$.
Define $M(n)$ to be the minimum `MaxOverlap` that can be achieved,
ranging over all such partitions $(A, B)$.
-/
noncomputable def M (n : ℕ) : ℕ :=
  sInf {MaxOverlap A B | (A : Finset ℤ) (B : Finset ℤ)
    (_disjoint : Disjoint A B)
    (_union : A ∪ B = Finset.Icc (1 : ℤ) (2 * n))
    (_same_card : A.card = B.card)}

/--
The quotient of the minimum maximum overlap $M(N)$ by $N$. The central question of the
minimum overlap problem is to determine the asymptotic behavior of this quotient as $N \to \infty$.
-/
noncomputable def MinOverlapQuotient (N : ℕ) := (M N : ℝ) / N

/-- The certified lower bound constant $12555418894499731 / 32985348806070000 = 0.38063623241689865$. -/
noncomputable def erdos_36.variants.lower.answer : ℝ := 12555418894499731 / 32985348806070000

end Erdos36

/-- **Finite-$N$ Minimum Overlap Lower Bound**: for every $N \ge 1$,
$M(N) / N \ge 12555418894499731 / 32985348806070000 = 0.38063623241689865$. -/
theorem minOverlap_lower_bound (N : ℕ) (hN : 1 ≤ N) :
    (12555418894499731 : ℝ) / 32985348806070000 ≤ Erdos36.MinOverlapQuotient N := by
  sorry

namespace Erdos36

/-- **Asymptotic Minimum Overlap Lower Bound**:
$\liminf_{N \to \infty} M(N) / N \ge 12555418894499731 / 32985348806070000 = 0.38063623241689865$. -/
theorem erdos_36_lower_liminf :
    (12555418894499731 : ℝ) / 32985348806070000 ≤ Filter.atTop.liminf Erdos36.MinOverlapQuotient := by
  sorry

/-- Upstream `FormalConjectures/ErdosProblems/36.lean` lower-bound variant theorem:
witnesses $c = 12555418894499731 / 32985348806070000 > 0.379005$ with
$c \le \liminf_{N \to \infty} M(N) / N$. -/
theorem erdos_36.variants.lower :
    ∃ (c : ℝ), 0.379005 < c ∧ c ≤ Filter.atTop.liminf Erdos36.MinOverlapQuotient ∧
      c = Erdos36.erdos_36.variants.lower.answer := by
  sorry

/-- Explicit witness of strict improvement over both `0.380580` (`[Uma2026]`) and
`0.3806359418554163` (`[Sam2026g]`). -/
theorem erdos_36_lower_exists :
    ∃ (c : ℝ), 0.3806359418554163 < c ∧ c ≤ Filter.atTop.liminf Erdos36.MinOverlapQuotient := by
  sorry

end Erdos36
