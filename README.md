# Spin and charge superdiffusion in the Hubbard chain at every positive temperature

Xulei Sun (Yale University) and Ruiyang Hu (Shanghai Jiao Tong University)

[Paper (PDF)](main.pdf) · [LaTeX source](main.tex) · [Figure source](loops.tex) · [Numerical checks](verification/)

## Result

Theorem 1.1 concerns the one-dimensional Hubbard model with hopping amplitude one, nonzero interaction of either sign and fixed inverse temperature $0<\beta<\infty$. The spin result holds at zero magnetic field for any chemical potential. The charge result holds at half filling for any magnetic field. Both apply at the intersection.

Let $E(t)$ be the change in the second spatial moment of the symmetrised equilibrium density correlation, as in Eq. (1.2), and $D(t)=E(t)/t$. The thermodynamic limit is taken first.

- At every sufficiently large time, $c t\log\log\log t\le E(t)\le C t^{2-\gamma}$ for some $\gamma>0$.
- The average and maximum of $E$ up to $T$ are at least $cT^{6/5}$. The maximum of $D$ is at least $cT^{1/4}$ and its upper logarithmic growth exponent is at least $2-\sqrt{3}$.
- For $0<\varepsilon<1/5$, the times in $(0,T]$ with $D(t)<t^\varepsilon$ have total length at most $C_\varepsilon T^{3/4+5\varepsilon/4}$. Proposition 4.3 gives further bounds on gaps.
- The Drude weight vanishes. The regular Kubo conductivity at zero frequency grows at least as $c\epsilon^{-1/5}$ under Abel broadening. The Einstein diffusion coefficient diverges.

Lemma 1.2 gives the current overlap using loops of singly occupied sites. Section 6 explains the ensemble and conductivity conventions. Sections 7–9 prove the individual-time lower bound.

## Build the paper

Run these commands in the repository root with TeX Live 2024. Keep `loops.tex` next to `main.tex`. The comparison table is in `main.tex`.

```sh
pdflatex -halt-on-error main.tex &&
pdflatex -halt-on-error main.tex &&
pdflatex -halt-on-error main.tex
```

## Run the numerical checks

The six scripts test finite identities, signs and auxiliary calculations. They are independent of the proofs. They do not estimate asymptotic exponents. Section 10 explains the finite-system conventions.

The reference run used Linux, Python 3.11.11, NumPy 2.3.5 and SciPy 1.17.1 on one Intel Xeon Platinum 8562Y+ core. Each script starts a new interpreter. The six checks took about 8.2 seconds in sequence, including imports. No external input files are required. Keep the scripts together because three of them load the Fock-space definitions from `hubbard.py`.

| Script | Calculation | Seconds |
| --- | --- | ---: |
| [brownian_tests.py](verification/brownian_tests.py) | Drift identity, sphere generator and comparison integral in Section 9 | 0.68 |
| [cubic_primitive.py](verification/cubic_primitive.py) | Thermal pair cancellation and open boundary terms in Section 5 | 1.03 |
| [edge_bounds.py](verification/edge_bounds.py) | Number-sector diagonalisation and 24 endpoint and variance bounds in Section 3 | 0.78 |
| [hubbard.py](verification/hubbard.py) | Fermion algebra, open and periodic currents, particle-hole map and thermal weights in Sections 2–3 | 2.92 |
| [interval_matrices.py](verification/interval_matrices.py) | Interval factorisation, endpoint derivatives, cyclic traces and the fourth-order residual in Sections 7–8 | 1.21 |
| [time_windows.py](verification/time_windows.py) | Continuity at finite momentum, integration by parts and spectral identities in Sections 2 and 4 | 1.54 |

The following commands preserve the supplied text outputs and compare them with fresh runs.

```sh
cd verification
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
out=$(mktemp -d) || exit 1
for script in *.py
do
    name=${script%.py}
    python -IB "$script" > "$out/$name.txt" || exit 1
    diff -u "$name.txt" "$out/$name.txt"
done
```

All six outputs matched the reference files byte for byte on the reference run. Different eigensolvers or floating-point libraries can change the last digits. The largest reported absolute residual was about $1.05\times10^{-13}$ in the thermal multiplier check. The drift test in `brownian_tests.py` reports a relative error.

## License

Copyright 2026 Xulei Sun and Ruiyang Hu.

- The paper, including the figure source, is licensed under [CC BY 4.0](LICENSE-paper.md).
- All other materials, including the programs and reference outputs, are licensed under the [Apache License 2.0](LICENSE).
