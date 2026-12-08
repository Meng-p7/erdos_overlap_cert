# Exploratory directions and failures

## Interval-box linear relaxation of White constraints

An exploratory LP replaced exact quadratic Fourier couplings by interval bounds over coefficient boxes. It was never promoted to a certificate.

Representative measured results:

```text
K=20, R=4, N=100, partition q=4,  mean bins=4: 0.32132633924164866
K=20, R=4, N=100, partition q=8,  mean bins=8: 0.34200852808747145
K=20, R=4, N=100, partition q=16, mean bins=16: 0.34784108928206026
```

The relaxation saturated far below 0.375. Cause: interval bounds destroy the exact square completion and allow mutually inconsistent coefficient choices. Decision: abandon this direction for certification; retain exact positive-part dual certificates.

## Definition-check false alarm

The controller initially claimed a universal lower bound of 1/2 from an integral over [-1,1]. This was refuted by f=1/2, for which that integral is 3/4. Only the full [-2,2] mass identity is valid. No certificate used the false claim.

## Self-test fixture error

The first negative mass fixture `[1/2,1/2]` on two unit cells was legal and correctly accepted. It was replaced by `[1/4,1/4]`, which has mass 1/2 and is rejected.
