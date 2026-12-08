# Final autonomous research report

## Certified result

```text
exact lower = 761181181237621125484519130009907756442641 /
              2000018130626000000000000000000000000000000
decimal     = 0.38058714047725833...
target      = 0.38058706508965855
margin      = 7.538759981142583e-08
verdict     = PASS
```

The result is a strict lower-bound improvement relative to the specified frontier snapshot. It does not determine the minimum-overlap constant.

## Main artifacts

- `final_certificate.json`: exact bound, 80 vertex ratios, 20 rectangles, 56 elementary boxes, analytic enclosures, hashes, and scope note.
- `certificates/best_l60.dat`: authoritative rational coefficient data.
- `tools/verify_l60_candidate.py`: independent exact rational/fixed-point interval replay checker.
- `verification/final_pass.log`: final analytic replay transcript.
- `verification/final_validation.json`: machine-readable verdict and error budget.
- `verification/reproduction.log`: one-command reproduction transcript.
- `lean_proof/`: Lean 4 project; `lake build` passes with zero `sorry` and zero warnings.
- `paper.pdf`: compiled four-page English manuscript (`paper.tex` retained as source).
- `failure_ledger.jsonl`: 21 refuted, saturated, blocked, or at-risk records.
- `overnight_runner.py`, `state/bnb_state.pkl`, `run_log.jsonl`: persistent search infrastructure and 12-round history.

## Error account

- Fixed-point interval scale: `10^60`.
- Trigonometric enclosure: Taylor through degree 33 with degree-34/35 remainder after dyadic range reduction.
- Positive-part integrals: separate lower and upper enclosures.
- Remainder integral `Q`: explicit second-derivative majorant and chord bounds.
- Outward rounding: 9 or 12 decimal places before vertex ratios.
- Solver tolerance: excluded from the trusted path; the exact checker recomputes every premise.
- Discretization of `f`: none; all inequalities are valid for every measurable admissible `f`.
- High-frequency tail: none; the certificate uses a finite list of valid inequalities, not a truncated expansion.

## Lean scope

Lean formalizes the continuous overlap definition and nonnegativity, the finite positive-part dual principle, all 80 exact rational vertex inequalities, and the 20-rectangle/56-box cover. The transcendental interval enclosures are generated and replayed by Python; they are not re-proved inside Lean. This scope is stated in `paper.tex` and `README.md`.

## Documented deviations

1. The final analytic replay checker is 551 source lines including data, not the 107-line G0 kernel. The G0 kernel still independently qualifies the framework and reproduces the public baseline, but it does not alone check the final capacity/correction layers.
2. `paper.pdf` was not compiled because no TeX engine is installed. `paper.tex` is complete and structurally checked.
3. The 12-round overnight search did not improve beyond the first constrained row-9 optimization. The best exact result is retained; no numerical exaggeration is made.
4. The 2026-12-08 frontier audit records the latest public upper bound as `0.380855629031502489` (Feng2026b, independently replayed by pinfloyd). The certified lower bound does not close that gap.

## Reproduction

```bash
python reproduce.py
cd lean_proof && lake build
```

Expected final line: `REPRODUCTION_PASS True`.
