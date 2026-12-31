# Rousset's (2014) Maxwell Landau Modified Log-Sobolev Problem Is Solved

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-31)  
**Permanent record:** https://mathpreprints.org/RBCCS.RQBSD  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25839863  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25839862

## Abstract

We settle in full the open large-N modified logarithmic Sobolev inequality (MLSI) problem noted by Rousset (2014) for the three-dimensional N-particle Maxwell Landau system on the Boltzmann sphere, prove optimal L^(|γ|/2)-scaling static entropy-production inequalities for soft-potential and Coulomb Landau particle systems (−3 ≤ γ ≤ 0) and the nonlinear Landau equation without chaos, Fisher information, or entropy-cap dependence, and establish uniform-in-N polynomial entropic relaxation—reaching (1+t)^(−2/3) for physical 3D N-particle Coulomb Landau (γ = −3)—without chaos or Fisher information. All constants are constructive and free of compactness arguments. For Maxwell molecules (γ = 0), a Stiefel Hardy tower combining an exact quadratic identity, horizontal-lift coercivity, an ε-regularized spherical-divergence collinear Hardy inequality, and a three-sphere Stiefel Sobolev–Jensen bound yields h(F) ≤ C_abs D_(L,0)(F) for all N ≥ 6 and every probability density F on S_N (without symmetry, L^∞, moment, or chaos assumptions), giving unconditional exponential decay h(F(t)) ≤ exp(−c_abs t) h(F₀) and directly implying the optimal unconditional bound D_(L,γ)(F) ≥ c_γ N^(−|γ|/2)h(F) for all −3 ≤ γ ≤ 0 and N ≥ 6. For symmetric densities F on S_N with H(F) < ∞ (N ≥ 6, −3 ≤ γ ≤ 0), a randomized coin-flip split and a direct seven-particle logarithmic entropy bound yield L^(|γ|/2)-scaling static bounds, giving uniform-in-N stretched-exponential decay exp(−c_γ t^(2/(2+|γ|))) for −2 ≤ γ ≤ 0 (both for F₀ ≤ e^(KN) with E_(2,a_*)(F₀) < ∞ and for unbounded data with u_(2,a_*)(F₀)+E_(2,a_*)(F₀) < ∞, a_* = 1/2000) as well as a nonlinear Villani–Cercignani inequality improving prior Coulomb decay rates of Carrapatoso–Desvillettes–He (2017) under all-interval entropy dissipation and moment bounds. For very soft and Coulomb potentials (−3 ≤ γ < −2), a collision-invariant cutoff and one-step integration by parts propagate M₂ₖ(F(t)) linearly in time to M₇ at γ = −3 and globally to the sharp single-time barrier M₁₀ (matched by instantaneous right-derivative blowup of M₂ₖ for 2k > 10 under bounded M₂ₖ and D_(L,γ)), giving h(F(t)) ≤ Cₖ(1+K)(M₂ₖ(F₀)+h(F₀)+1)(1+t)^(−(2k−5)/3) for physical 3D Coulomb Landau (γ = −3) with symmetric F₀ ≤ e^(KN) (K ≥ 0), 2k ∈ (5,7], N ≥ 6, and t ≥ 0.

## Contents

- `paper/coulomb_maxwell_landau_relaxation_v1.pdf`: the paper (v1, 44 pages).
- `paper/coulomb_maxwell_landau_relaxation_v1.tex`: its LaTeX source.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-31 16:35:07 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982486** (`2026-12-31 16:41:42 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
