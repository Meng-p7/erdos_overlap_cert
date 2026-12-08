# References and provenance

## User-locked problem

- Continuous zero-extension formulation supplied in the task instruction.
- Frozen comparison target: `0.38056070` (2026-09-14 snapshot supplied by user).

## Public exact baseline used for G0

- Cristian Budala, *Explicit bounds for Erdős's minimum-overlap problem*.
- Repository: https://github.com/CristianBudala/erdos-36-bounds
- Adapted data are included in `certificates/l60_baseline.dat`; temporary upstream clones are not vendored.
- The trusted kernel independently recomputes the exact rational baseline `389715084421/1024033344512`.
- Original verification code is MIT licensed; paper/data are CC BY 4.0. See `LICENSES/`.

## Upper-bound fixture

- Jan Kristian Haugland (2016), 51-step construction, as distributed in:
  https://github.com/togethercomputer/erdos-minimum-overlap
- Fixture preserves the published finite decimal literals exactly; exact mass is `51/2`.

## Mathematical framework

- Ethan P. White, *A new bound for Erdős' minimum overlap problem*, Acta Arithmetica 208 (2023), 235–255.
- arXiv: https://arxiv.org/abs/2201.05704

## Later public lower-bound artifact located during G0

- https://github.com/emerardd/erdos-36-lower-bound states `c_E > 0.38056070`.
- https://github.com/ruturajr-raval/erdos-minimum-overlap-lower-bound states `c_E > 0.38055925`.
- https://github.com/CristianBudala/erdos-36-bounds states a stronger later bound `0.38058706508965855`.
- These are provenance/novelty audits, not inputs trusted by the G0 kernel.

## Samar Pure-h SDP certificate

- J. P. Samar, *Erdős Problem #36 — Formally Verified Lower Bound 0.38063623*, Lean 4 repository, commit `6cd32947f50778308988f564845b4fe4eabb715a`.
- https://github.com/jsamar/erdos36-lower-bound-lean4
- The strengthened `samar_lean/` tree changes only the global target numerator/denominator and theorem statements; all PSD and cut data are unchanged.
