# Leaf0 improvement attempt: no certified gain above 1e-7

The certified baseline remains

\[
C=\frac{12555418894499731}{32985348806070000}
 =0.38063623241689865\ldots .
\]

No candidate from this attempt is reported as a certified lower bound.

## What was tried

1. Reoptimized `thetaNat` and `xLags` with the PSD data fixed. The exact gain was only about \(4.1\times10^{-10}\).
2. Searched convex combinations of Leaf0 and Leaf2. The optimum remained Leaf0 itself.
3. Built an independent affine model of all 7,959 Leaf0 cut weights and both 251/252-dimensional Gershgorin blocks.
4. Optimized global parameters, all `mu/lam/nu/t` chunks, and orbit-group scales under scalar endpoint and PSD constraints.
5. Tried to resynthesize the compressed `pF/pR/uS` Gershgorin metadata with LP, MILP, sign-fixed, and eigenvalue-cutting-plane methods.

## Negative results

- Scalar-only parameter candidates reached approximately `0.3806715`, but failed exact PSD checks.
- The candidate matrices had negative eigenvalues (roughly `-3.36e17` odd and `-4.77e18` even before repair), so they were not valid PSD certificates.
- Fixed-sign and absolute-value metadata repairs did not produce a deterministic all-row positive Gershgorin certificate.
- Eigenvalue-cutting-plane LPs became infeasible at the next global scalar bottleneck, Leaf1's exact ceiling `6508745688474703242451/17099604697630464000000 ≈ 0.3806372020621411`.
- The formal Lean candidate was rejected at `Leaf0Odd_0_a` by `decide`; the original data and target were restored.

## Conclusion

The existing Pure-H leaf/cut library is saturated for the requested `1e-7` improvement. A certified advance requires new valid cut orbits, a larger-`n` leaf, or a stronger relaxation. The original certificate was restored and rechecked.
