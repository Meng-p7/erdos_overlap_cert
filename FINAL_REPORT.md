# Final autonomous research report

## Certified result

```text
exact lower = 12555418894499731 / 32985348806070000
decimal     = 0.38063623241689865...
previous    = 0.38063623
improvement = 797222450839 / 329853488060700000000
            = 2.4168986525687256e-09
verdict     = PASS
```

This is a strict lower-bound improvement over Samar's 7 December 2026 public result. It does not determine the minimum-overlap constant.

## Method

Samar's certificate covers \(H\in[0,1/2]\) with 16 Pure-\(h\) dual SDP leaves. The PSD blocks and cut data are independent of the target constant. An exact integer audit of the scalar endpoint checker found that Leaf 0, interval \(H\in[0,3/8000]\), lower endpoint, admits the rational ceiling above. We changed only `targetNum` and `targetDen`; every PSD matrix and cut orbit is unchanged.

An initial target `0.38063634` was rejected by Lean. The cause was a missing factor of two in the first Python audit of `computeTrWCNum`. After correction, the exact scalar ceiling was `0.38063623241689865...`, and the final target equals that ceiling. The failed attempt is recorded in `failure_ledger.jsonl`.

## Verification

- `tools/verify_samar_scalar.py`: independent exact-integer scalar check; `SCALAR_LAYER_PASS True`.
- `samar_lean/`: strengthened Lean 4.36/Mathlib project.
- `lake --wfail build Erdos36LowerBound Solution`: successful.
- Axiom audit: only `propext`, `Classical.choice`, `Quot.sound`.
- Zero `sorry`, zero `native_decide`.
- `reproduce_samar.py`: `SAMAR_REPRODUCTION_PASS True`.

Logs:

- `verification/samar_scalar_target_exact_ceiling.log`
- `verification/lean_build_samar.log`
- `verification/samar_axiom_audit.log`
- `verification/samar_reproduction.log`
- Follow-up restoration: `verification/samar_scalar_restored.log`, `verification/lean_build_restored.log`, and `verification/lean_axiom_audit_restored.log`.

## Paper and repository

- `paper.pdf`: compiled two-page paper.
- `paper.tex`: source retained for editing.
- `paper_preview.png`: title/abstract preview used on the README homepage.
- `README.md`: concise result and reproduction guide.
- `final_certificate.json`: final machine-readable certificate.
- `samar_leaves.json`: all 16 exact leaf intervals and scalar ceilings.
- `verification/samar_target_changes.txt`: exact target-only changes relative to Samar's source.

## Latest public upper bound

The 2026-12-08 audit records the best public upper bound as `0.380855629031502489`, independently replayed by pinfloyd. The new lower bound does not close that gap.

## Follow-up: attempted \(10^{-7}\) improvement

A further autonomous attempt tried to raise the bound by more than \(10^{-7}\). It optimized Leaf0's scalar parameters, all affine `mu/lam/nu/t` chunks, orbit-group scales, and alternative Gershgorin metadata. Scalar-only candidates near `0.3806715` were rejected because exact PSD checks failed; eigenvalue-cutting-point LPs were infeasible at the next global bottleneck, Leaf1's ceiling `0.3806372020621411`.

No candidate from this attempt is certified. The original Leaf0 data and target were restored. The failure is recorded in `failure_ledger.jsonl` and detailed in `verification/leaf0_improvement_failure_report.md`. A future advance requires new valid cut orbits, a larger-\(n\) leaf, or a stronger relaxation.
