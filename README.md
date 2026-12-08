# Erdős minimum-overlap certificate

Certified lower bound:

```text
C >= 12555418894499731 / 32985348806070000
   = 0.38063623241689865...
```

Previous public bound: `0.38063623`. Strict improvement: `2.41689865257e-9`.

Latest public upper bound located in the 2026-12-08 audit:

```text
C <= 0.380855629031502489
```

## Paper

<p align="center">
  <img src="paper_preview.png" alt="Paper title and abstract" width="900">
</p>

**[Read the paper (PDF)](paper.pdf)**

## Verify

```bash
python tools/verify_samar_scalar.py
cd samar_lean && lake build Erdos36LowerBound Solution
```

The Python checker reproduces the exact scalar ceiling. The Lean project rechecks all 16 Pure-\(h\) SDP leaves and the strengthened theorem with zero `sorry` and zero `native_decide`.

## Files

- `samar_certificate.json` — exact target, binding leaf, and verification commands.
- `samar_lean/` — strengthened Lean 4 proof.
- `tools/verify_samar_scalar.py` — independent exact-integer scalar checker.
- `verification/samar_scalar_target_exact_ceiling.log` — scalar PASS log.
- `failure_ledger.jsonl` — rejected targets and negative results.

The exact constant remains open.
