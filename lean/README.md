# Lean proofs for the Hubbard chain

**Spin and charge superdiffusion in the Hubbard chain at every positive temperature**  
Paper and formalization: Xulei Sun (Yale University) and Ruiyang Hu (Shanghai Jiao Tong University).

The main result is `Hubbard.Paper.theorem11`. For real parameters with $\beta>0$ and $U\ne0$, it applies to spin at $h=0$ and arbitrary $\mu$, and to charge at $\mu=0$ and arbitrary $h$. Both conclusions hold when $\mu=h=0$.

In particular, at every sufficiently large real time $T$,

$$cT\log\log\log T\le E(T)\le K T^{2-\gamma},\qquad c,K,\gamma>0.$$

The theorem includes the average, maximum, sequence and exceptional-set bounds, zero Drude weight, the regular conductivity lower bound, and divergence of both the Einstein coefficient and $D(t)/(2\chi)$. `Hubbard.Paper.triangular_limit` gives the corresponding time-window limit.

## Read the statements

- [Statement.lean](Hubbard/Statement.lean) defines the observables and the propositions. `Line.Model` has coordinates `β`, `U`, `μ`, `h` in that order. Each correlation uses the Gibbs limit at fixed displacement and time, followed by the spatial sum. `σreg` removes the zero-frequency atom before Lorentz broadening.
- [Paper.lean](Hubbard/Paper.lean) proves the statements. The channel-specific entry points are `Hubbard.Paper.spin`, `Hubbard.Paper.charge` and `Hubbard.Paper.both`. The theorem takes the physical parameters and their stated restrictions. All estimates on the equilibrium state, currents and test observables are derived in the project.
- [COVERAGE.md](COVERAGE.md) maps the paper to declarations, explains changes of proof and notes the sign corrected in version 2 of the paper.

For example, in a Lean file with this project on the search path:

```lean
import Hubbard.Paper

#print Hubbard.Paper.Theorem11
#check Hubbard.Paper.theorem11
#check Hubbard.Paper.mom
#check Hubbard.Paper.classical_tests
#check Hubbard.Paper.polybound
#print axioms Hubbard.Paper.theorem11
```

## Compile and audit

The project pins Lean 4.36.0 in `lean-toolchain` and Mathlib v4.36.0 in `lake-manifest.json` (revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`). Run the commands below in this `lean/` directory with the pinned Lean executable on `PATH` and Python 3.9 or later.

On a fresh checkout with elan installed, `lake build mathlib` prepares the pinned dependencies. A prebuilt copy of the same dependencies in `.lake/packages` also works. The reference builds used prebuilt dependencies.

```sh
python3 check.py -j 4
```

This command checks the import graph, builds every project module from source and runs [Audit.lean](Audit.lean). It uses four concurrent Lean processes, each with one worker. Choose a smaller `-j` to reduce memory use. The checker uses only Python's standard library and Lean. The numerical programs in the paper repository run separately.

The audit imports all project modules with `import all`, includes private declarations, and calls Lean's `collectAxioms` on every declaration attributed to a project module. It fails on a missing module, an empty scan, a project axiom or a dependency outside `propext`, `Classical.choice` and `Quot.sound`. The full output is in [audit-output.txt](audit-output.txt). After a successful build, `python3 check.py --audit-only` repeats the audit on the existing compiled files.

## Reference run

The repository was checked on x86-64 Linux with Lean 4.36.0, Python 3.9.21 and four workers. The project output directory started empty. Preparing Mathlib is excluded from these wall times.

| Step | Result | Seconds |
| --- | --- | ---: |
| Compile | 770 source modules plus the root module; 59 warnings, 0 errors | 1,075.1 |
| Audit | 16,483 declarations; 0 project axioms | 20.9 |
| Total | `python3 check.py -j 4` | 1,096.0 |

The dependency set was `Quot.sound`, `Classical.choice` and `propext`. The audit output begins with the statement and types of the main theorem and the two channel specializations.
