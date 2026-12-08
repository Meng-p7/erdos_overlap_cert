# Erdős Problem #36 — Formally Verified Lower Bound $C_{1b} \ge 0.38063623241689865$ (Lean 4)

A self-contained, sorry-free, kernel-verified **Lean 4.36.0 / Mathlib** proof of the uniform finite-$N$ and asymptotic lower bound

$$\forall N \ge 1, \quad \frac{M(N)}{N} \;\ge\; \frac{12555418894499731}{32985348806070000} = 0.38063623241689865, \qquad C_{1b} = \liminf_{N \to \infty} \frac{M(N)}{N} \;\ge\; 0.38063623241689865$$

for **Erdős Problem #36 (Minimum Overlap Problem)**, using only the three standard Lean/Mathlib axioms (`propext`, `Classical.choice`, `Quot.sound`) with **zero `sorry`** and **zero `native_decide`**.

## Target Theorems (`Challenge.lean` / `Solution.lean`)

All four theorems declared in `Challenge.lean` (and listed in `comparator.json`) are proved in `Erdos36LowerBound.lean` and re-exported by `Solution.lean`:

1. `minOverlap_lower_bound`:
   $$\forall N \ge 1,\quad \frac{12555418894499731}{32985348806070000} \le \operatorname{MinOverlapQuotient}(N)$$
2. `Erdos36.erdos_36_lower_liminf`:
   $$\frac{12555418894499731}{32985348806070000} \le \liminf_{N \to \infty} \operatorname{MinOverlapQuotient}(N)$$
3. `Erdos36.erdos_36.variants.lower` (matching upstream `FormalConjectures/ErdosProblems/36.lean`):
   $$\exists c \in \mathbb{R},\quad 0.379005 < c \;\land\; c \le \liminf_{N \to \infty} \operatorname{MinOverlapQuotient}(N) \;\land\; c = \frac{12555418894499731}{32985348806070000}$$
4. `Erdos36.erdos_36_lower_exists`:
   $$\exists c \in \mathbb{R},\quad 0.3806359418554163 < c \;\land\; c \le \liminf_{N \to \infty} \operatorname{MinOverlapQuotient}(N)$$

## Proof Overview

- **Discrete-to-Continuum Embedding & Reflection (`Defs.lean`, `Embedding.lean`, `RandomOffset.lean`):** Embeds any balanced partition $A \sqcup B = \{1, \dots, 2N\}$ ($|A| = |B| = N$) into $[-1, 1]$ with zero-discretization-error random-offset binning and reduces to $H = -2\mu(f) \ge 0$ by reflection symmetry.
- **Regime 3 Analytic Tail (`Regime3.lean`):** Closes $| \mu(f) | \ge 1/4$ ($H \ge 1/2$) analytically.
- **16-Leaf Pure-$h$ Dual SDP Certificates (`PureHSoundness.lean`, `CutsAndSubadd.lean`, `KroneckerPSD.lean`, `EOProjection.lean`, `CertKernel.lean`, `Row1Helper.lean`, `LeafBridge.lean`, `Certs/Leaf0..Leaf15*`):** Covers $H \in [0, 1/2]$ across 16 leaves (up to $n = 500$ on the critical small-$H$ leaves `Leaf0`–`Leaf3`), certifying PSD of every even/odd dual block via exact integer Kronecker/Gershgorin word-tree reduction directly in the Lean 4 kernel.

## Reproducing & Auditing

Requires `elan` / Lean `v4.36.0` (automatically selected via `lean-toolchain`). Note that compiling the largest `n = 500` certificate modules (`Certs/Leaf0..Leaf3*`) in parallel benefits from ~32–48 GB RAM per worker (or lower parallelism via `lake build -j 2`).

```bash
# 1. Fetch prebuilt Mathlib oleans and build the entire proof
lake exe cache get
lake build Erdos36LowerBound Solution

# 2. Verify zero sorry, zero native_decide, and standard axioms only
lake env lean --stdin <<'EOF'
import Solution
#print axioms minOverlap_lower_bound
#print axioms Erdos36.erdos_36_lower_liminf
#print axioms Erdos36.erdos_36.variants.lower
#print axioms Erdos36.erdos_36_lower_exists
EOF
```

Expected axiom output:
```text
'minOverlap_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos36.erdos_36_lower_liminf' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos36.erdos_36.variants.lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos36.erdos_36_lower_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Palomar / Comparator Compatibility

`comparator.json` is included at the repository root with `"enable_nanoda": true` and `permitted_axioms: ["propext", "Quot.sound", "Classical.choice"]`.

## Attribution

Author: J. P. Samar (2026). Prepared with AI assistance; all mathematical certificates, Lean 4 formalization, and kernel axiom audits were independently verified on Lean `v4.36.0` / Mathlib.
