<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved, given cited theorems from the literature. The nine background hypotheses are listed below. The library declares no custom Lean axioms.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The proof terms have the stated types. | Passed |
| nanoda | An independent checker accepted the exported proofs. | Passed |
| Comparator | The solution proves all 16 Lean statements in the comparison file. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_coulomb_maxwell_landau_relaxation/
<!-- LIVE-LINKS-END -->

# Rousset’s (2014) Maxwell Landau Modified Log-Sobolev Problem Is Solved

Dave Goel

## Lean 4 Verification

Theorem numbers as in version 1 of the paper.

Lean 4 source: https://github.com/david44hello/paper_coulomb_maxwell_landau_relaxation/tree/main/lean

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_coulomb_maxwell_landau_relaxation).

Velocities are three-dimensional. The standard shell has zero total momentum and sum of squared speeds 3N. Entropy on this shell is divided by N. Time in the decay bounds is nonnegative.

* **Maxwell bounds.** Theorem 2.1 holds for every probability density on an energy and momentum sphere with N ≥ 6 and positive temperature. Neither this estimate nor Corollary 3.1 on the standard shell requires symmetry or finite entropy. The exponential decay in Theorem 5.3 assumes finite initial entropy and allows nonsymmetric data.
* **Soft potentials.** Proposition 3.2 and Theorems 3.3 and 5.4 use symmetric densities of finite entropy with N ≥ 6. For −2 ≤ γ ≤ 0, the stretched exponential estimates in Theorem 5.4 use the Gaussian weight with β = 2 and a = 1/2000. The moment propagation estimates of Propositions 4.2–4.4 use symmetric initial densities of finite entropy with N ≥ 4. Theorem 5.5 assumes N ≥ 6 and symmetric initial probability densities bounded almost everywhere by exp(KN) for K ≥ 0. At the seventh moment, the Coulomb entropy bound decays as (1+t) raised to −2/3.
* **Nonlinear equation.** Theorem 3.4 concerns probability densities with zero momentum, second moment three and finite entropy relative to the standard Gaussian. Corollary 5.7 assumes the same normalization, finite initial relative entropy, entropy dissipation on **every** interval and the indicated moment bounds. The proof gives decay estimates for such solutions without establishing their existence.

## Statements and assumptions

Of the 16 compared statements, 1 is proved without external mathematical hypotheses. The other 15 statements follow from the named inputs. The table groups declarations in the namespace `Landau` by the inputs they use. Parameter ranges and conditions on the data are part of each statement. The [claim map](CLAIM_MAP.tsv) also lists supporting lemmas, including the estimates in Section 2 and the interval comparisons in Section 5.

| Paper | Lean declarations | Background |
| --- | --- | --- |
| 2.1, 3.1 | `maxwell_shells` | Maxwell |
| 2.7 | `seven_particle` | Seven |
| 3.2, 3.3 | `master_static`, `uniform_static` | Static |
| 3.4, 5.7 | `continuum_results` | Static |
| 3.5, finite systems | `Sharp.finite_optimal` | Peel.ProjectionLaw |
| 3.5, nonlinear equation | `Bath.nonlinear_optimal` | None |
| 4.1, 4.2, 4.3, 4.4 | `landau_flow`, `moderate_propagation`, `soft_moment_bounds`, `coulomb_endpoints` | Evolution |
| 4.5 | `pancake_uniform` | Evolution and Peel.ProjectionLaw |
| 5.3 | `maxwell_relaxation` | Maxwell and Evolution |
| 5.4, 5.5 | `moderate_landau_rates`, `very_soft_relaxation`, `coulomb_relaxation` | Static and Evolution |

* **Maxwell** uses RoundBakryEmery, RowBakryEmery, RowPoincare and RowSobolev.
* **Seven** uses UnitSphere.Sobolev and RowPowerSobolev.
* **Static** uses Maxwell, Seven and Peel.ProjectionLaw.
* **Evolution** uses ClosureForm.FormRepresentation and MarkovTheory.

These nine external results are explicit theorem inputs. They are not proved here. They concern inequalities on round spheres, the marginal law on the Boltzmann sphere, and the theory of closed forms and semigroups. The library proves the eigenvalue variation formula, integration by parts and the Poincaré inequality with coefficient 3N/(3N−4) on the full shell for N ≥ 4, local Sobolev approximation and convergence of the semigroups from their resolvents. The [proof guide](WHAT_TO_READ.md) gives the sources and the exact uses. Lean proves the deductions from these inputs. Printing the axioms of a deduction does not verify its hypotheses.

The formal statements specify the parameter dependence of the bounds. Some give explicit constants and others assert the existence of positive constants. There is no formal claim about extracting executable constants or about which proof methods may be used. Lemma 4.1 includes the extension of C² profiles from the nonnegative half-line and both generator formulas. The elliptic approximations are defined by their forms. The comparison concerns their convergence. Along the canonical flow for N ≥ 3 and −3 ≤ γ ≤ 0, entropy production is measurable for initial probability densities of finite entropy. Proposition 4.5 concerns the initial derivative along a family of data. It leaves the behavior at positive time open for moments above the threshold.

## How to verify

Install [Elan](https://github.com/leanprover/elan), Git, Python 3, Bash and the GNU core utilities. Use Linux with user namespaces enabled and Bubblewrap installed for Comparator. The toolchain and dependency revisions are pinned here. From this directory run

```sh
bash scripts/check.sh && lake --no-cache comparator
```

The script checks the file hashes, builds the solution and checks the axiom lists. Its last line is `PASS Lean library and axiom audit.` Comparator reports `Your solution is okay!` on success. The only open proof bodies are the 16 placeholders in the separate [statement file](RegistryChallenge.lean). They let Comparator load the target propositions independently. [RegistrySolution.lean](RegistrySolution.lean) imports the proved library.

The [verification guide](WHAT_TO_READ.md#verification) describes the additional checks and how to limit the number of workers.

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](../LICENSE). Dependencies retain their own licenses.
