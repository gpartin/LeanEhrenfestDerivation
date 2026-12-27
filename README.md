# Lean Ehrenfest derivation

A Lean 4 derivation of free-packet center motion from the transverse tangent of the exact C19Core V3.7 action. The target is the free Ehrenfest law in native long-wavelength units.

\[
\frac{d\langle X_a\rangle}{dt}=\frac{12}{19}\langle P_a\rangle,
\qquad
\frac{d\langle P_a\rangle}{dt}=0.
\]

The lattice statements use the literal intensity center on the infinite three-dimensional lattice and the phase correlations across C19 bonds. The initial spectrum is differentiable along the measured direction, with continuous directional derivative. The positive-frequency centered recurrence is selected under a strict stability margin. The continuum comparison controls the drift of this same packet on a bounded low-wave-number band.

The imported action has two native fields, Ψ and χ. A free perturbation can carry quadratic onsite energy even on the mathematical vacuum. A separate branch uses a homogeneous rotating χ reference with positive well energy. The reference is an exact prepared solution of the centered update. Its radius changes the matter timescale by a proved factor. Neither scope addresses a spatially varying or matter-occupied background, finite-amplitude particle transport, force response, or an independently calibrated physical ruler and clock.

## Verify

The package uses Lean 4.36.0 and the full C19Core pin in `lakefile.toml` and `lake-manifest.json`. With a registered checkout, use C19Workspace from its own directory.

```sh
python -X utf8 c19.py verify LeanEhrenfestDerivation
```

`Audit.lean` lists the main kernel checks. [Derivation stages and prior work](DERIVATION.md).

## Research preprint

[Free-Packet Ehrenfest Dynamics from a Two-Field C19 Lattice Action: Exact Centroid Motion and Quantitative Long-Wave Bounds](https://doi.org/10.5281/zenodo.25671202) (version 1.0, December 26, 2026). [Archived manuscript and source](paper/README.md) · [Concept DOI](https://doi.org/10.5281/zenodo.25671201) · [Accepted LeanPool proof #1583](https://github.com/LeanPool/lean-pool/pull/1583).

[Support independent mathematical research](https://emergentphysicslab.com/sponsor)
