# Erdős minimum-overlap certificate

<p align="center">
  <img src="paper_preview.png" alt="Paper title and abstract" width="900">
</p>

<p align="center">
  <a href="paper.pdf"><strong>📄 Read the paper (PDF)</strong></a>
</p>

Certified lower bound:

```text
C >= 0.38058714047725833...
```

Strict improvement over `0.38058706508965855`: `7.53875998114e-8`.

Latest public upper bound located in the 2026-12-08 audit:

```text
C <= 0.380855629031502489
```

Source: [Optimization Constants table](https://teorth.github.io/optimizationproblems/constants/1b.html), independently replayed by [pinfloyd](https://github.com/pinfloyd/erdos-1b-replay).

## Files

- `paper.pdf` — compiled paper.
- `final_certificate.json` — exact rational certificate and cover data.
- `certificates/best_l60.dat` — coefficient data.
- `tools/verify_l60_candidate.py` — independent exact interval replay.
- `lean_proof/` — Lean 4 rational certificate layer; `lake build` passes with zero warnings and zero `sorry`.
- `verification/final_pass.log` — final replay transcript.
- `failure_ledger.jsonl` — negative and saturated directions.

## Reproduce

```bash
python reproduce.py
cd lean_proof && lake build
```

Expected: `REPRODUCTION_PASS True`.

The Lean development checks the rational certificate layer and finite dual/cover algebra; the Python checker regenerates the analytic interval enclosures. The exact constant remains open.
