# Correspondence with the paper

**Spin and charge superdiffusion in the Hubbard chain at every positive temperature**  
Paper and formalization: Xulei Sun (Yale University) and Ruiyang Hu (Shanghai Jiao Tong University).

All names below are relative to `Hubbard`. [Statement.lean](Hubbard/Statement.lean) gives the definitions and statements. [Paper.lean](Hubbard/Paper.lean) proves them. The table names the declarations to inspect and links to the proofs used there.

## Numbered results

| Paper | Lean statement and proof | Scope and conventions |
| --- | --- | --- |
| Theorem 1.1, `main` | `Paper.Theorem11`, `Paper.theorem11`; `Paper.spin`, `Paper.charge`, `Paper.both` in [Paper](Hubbard/Paper.lean) | Real parameters, positive inverse temperature, nonzero interaction. Spin requires only zero magnetic field; charge requires only zero chemical potential. |
| Lemma 1.2, `overlap` | `Paper.ThermalOverlap`, `Paper.overlap`; [OverlapLimit](Hubbard/OverlapLimit.lean), [OverlapCharge](Hubbard/OverlapCharge.lean) | A single signed limit and explicit lower bound for all continuous cutoffs with the stated plateau and support. The first coordinate is the ordinary complex product, its real part gives the symmetrized product, and the second coordinate gives the normalized Duhamel product. Charge uses the transformed spin model. |
| Lemma 4.1, `momentum` | `Paper.Momentum`, `Paper.momentum`; `Line.axis_momentum_bound` in [LineAxisMomentum](Hubbard/LineAxisMomentum.lean) | All three axes, all real momenta and every integration endpoint in $[0,T]$. |
| Lemma 4.2, `four` | `Paper.FourPoint`, `Paper.four_point`; `Paper.four` in [PaperFour](Hubbard/PaperFour.lean) | The minimum separation is the integer scale. For the enlarged band use its reduced minimum separation and a smaller fixed time fraction. The bound is uniform over complex coefficients of fixed sup norm, with one sign of displacement and at most $4R$ sites. The ends can independently be a spin, current or current primitive at the common time. |
| Proposition 4.3, `gaps` | `Paper.Gaps`, `Paper.gaps`; [Gaps](Hubbard/Gaps.lean), [Sequence](Hubbard/Sequence.lean) | The first two clauses give (a); the next three give (b)–(d), including the dyadic integral with factor $1/64$. The interval in (a) contains a good point in its interior. |
| Lemma 5.1, `many` | `Paper.OrdinaryWords`, `Paper.MixedWords`, `Paper.many`; `Line.Many.ordinary_real`, `Line.Many.mixed_real` in [LineManyReal](Hubbard/LineManyReal.lean) | Squared norm bounds at any momentum. An anchored tuple represents a translation class. A single upper constant can dominate the two geometric constants. The group has one to three factors, retains all its internal coordinates and can have coinciding centers. |
| Lemma 7.1, `split` | `Paper.Split`, `Paper.split`; `AuxPhysical.T_split` in [AuxPhysical](Hubbard/AuxPhysical.lean) | Coefficient identity in degrees zero through three for ordered finite sets with only the specified internal bonds. The current on the cut is absent. |
| Proposition 8.1, `mom` | `Paper.Moments`, `Paper.moments`; `Paper.mom` in [RingMom](Hubbard/RingMom.lean) | All three estimates with the same cost, arbitrary word order, real coefficients and the Hermitian projection. The first two errors bound the complex modulus. Length is written $2n$; the budget is a separate natural number. `Paper.mom` also states commutation and integrability. |
| Lemma 9.1, `class` | `Paper.ClassicalTests`, `Paper.classical_bound`; `Paper.classical_tests` in [TraceClass](Hubbard/TraceClass.lean) | The marked derivative tends to $2/3$. The fourth-norm constant is independent of the first index and number of consecutive dyadic scales. All radii use the same three Brownian coordinates. |
| Lemma 9.2, `polybound` | `Paper.PolynomialApproximation`, `Paper.polynomial_approximation`; `Paper.polybound` in [TracePolyBound](Hubbard/TracePolyBound.lean) | The proof gives a polynomial for every real $r\ge2$. It controls the sum of the fourth-norm value error and second-norm derivative error by $1/r^2$, with budget at most $\exp(Cr^2)$. |

## Theorem 1.1 and the order of limits

`Paper.finiteDensity` and `Paper.finiteCurrent` use open Fock chains of length $2n+1$. The thermodynamic limit is taken separately for each displacement and time. `Paper.limits` proves convergence and summability, including the density sum at any time. `Paper.E_eq`, `Paper.D_eq` and `Paper.χ_eq` identify the quantities with the infinite-chain construction. At zero time `D` is zero. On the symmetry line the measured density has zero mean. Taking the real part of the ordinary Gibbs product of self-adjoint observables implements symmetrization.

| Formula | Proof and details |
| --- | --- |
| `point` | `Paper.point` combines the power saving from [PhysicalTransport](Hubbard/PhysicalTransport.lean) with `Line.RingTest.physical_point` in [RingTests](Hubbard/RingTests.lean). The lower bound holds eventually in `atTop` on the reals. |
| `avg`, `seq` | `Paper.averages` gives the exponents $6/5,1/4,1/5$ and the extended-real limsup $2-\sqrt3$. `Paper.joint_bounds` supplies one lower constant and one threshold for all the time bounds. |
| `sparse` | `Paper.sparse` uses Lebesgue measure on $(0,T]$ and fixes the exponent before choosing the constant and threshold. |
| Conductivity and diffusion | `Paper.response`, `Paper.diffusion_tendsto`, `Paper.ratio_tendsto` and `Paper.triangular_limit`. The nonzero unit factor is arbitrary. The positive broadening tends to zero after the infinite-volume limit. |

`Line.RingTest.MomentTests` in [RingTestAllTime](Hubbard/RingTestAllTime.lean) specifies the static estimates used by the time argument. `Line.RingTest.moment_tests` constructs them for spin from the model. In particular, [TraceScaleBudget](Hubbard/TraceScaleBudget.lean) combines the actual term lists, and [TraceScaleMoment](Hubbard/TraceScaleMoment.lean) bounds the error accumulated over scales. The proof chooses the first scale and constants before the number of scales and the even length. [RingTestScales](Hubbard/RingTestScales.lean) chooses a conservative integer scale count proportional to $\log\log\log T$. `Line.lineDiffusion_shiba` transfers the resulting estimate to charge.

## Section 2: equilibrium, locality and boundary conditions

- `Paper.equilibrium` proves `Line.InfiniteVolumeFacts` in [InfiniteVolume](Hubbard/InfiniteVolume.lean). This includes the state, uniqueness, spatial mixing, dynamics, correlation and moment limits, and the spectral representation. See also [LineFaithful](Hubbard/LineFaithful.lean), [LineErgodicity](Hubbard/LineErgodicity.lean) and [LineUniqueness](Hubbard/LineUniqueness.lean).
- [LineExhaustion](Hubbard/LineExhaustion.lean) and [LineExhaustionKMS](Hubbard/LineExhaustionKMS.lean) treat exhaustions of the interaction anchors. `Line.Represents.evolve_uniform` in [LineLengthDynamics](Hubbard/LineLengthDynamics.lean) gives operator-norm convergence on compact real-time windows for either boundary condition and both parities of the length. [LinePhysicalKMS](Hubbard/LinePhysicalKMS.lean) treats the closed KMS strip and imaginary-time averages. [RingOpen](Hubbard/RingOpen.lean) gives the finite-length comparison; [RingCorrelation](Hubbard/RingCorrelation.lean) and [RingDuhamel](Hubbard/RingDuhamel.lean) compare physical rings and intervals with the line.
- `Line.momentumPair_limit` and `Line.momentumPair_nonneg` in [LineModes](Hubbard/LineModes.lean) treat the momentum product before completion. [LineModeContinuity](Hubbard/LineModeContinuity.lean) gives the continuity equation and conservation at zero momentum.
- `Line.finiteMoment_uniform`, `Line.densityCov_sum`, `Line.oddMoment_eq_zero` and `Line.green_kubo_full` are in [LineMomentLimit](Hubbard/LineMomentLimit.lean), [LineTotalCorrelation](Hubbard/LineTotalCorrelation.lean) and [LineCurrentOrbit](Hubbard/LineCurrentOrbit.lean). `Paper.spectrum_unique` identifies the unique finite even current measure. `Line.totalDuhamel_eq` and `Line.line_compareE` in [LineDuhamel](Hubbard/LineDuhamel.lean) give the multiplier and the bounded second-moment error. [LineShibaCurrent](Hubbard/LineShibaCurrent.lean) gives the spin–charge correspondence.

## Section 6: normalization, conditioning and consequences

- **6.1.** `Paper.normalization`, `Paper.ballistic_zero`, `Paper.cesaro_current`, `Paper.abel_error`, `Paper.time_limits` and `Paper.low_frequency` give the zero-frequency limits, the static derivative and variance, the contact term, the Abel error, the triangular comparison and the exclusion of a finite limiting regular density. `Line.fieldDensity_interchange` in [LineFieldDerivative](Hubbard/LineFieldDerivative.lean) gives both orders of the field derivative and volume limit. See [LineContact](Hubbard/LineContact.lean), [LineContactBulk](Hubbard/LineContactBulk.lean), [KuboTransform](Hubbard/KuboTransform.lean) and [LineTriangular](Hubbard/LineTriangular.lean).
- **6.2.** `Paper.zero_projection` and `Paper.positive_projection` prove `Paper.Ensemble` using [SectorEnsembles](Hubbard/SectorEnsembles.lean). Conditioning on the selected even-ring projections preserves the limiting local state and correlations. Their probabilities have a uniform lower bound of order $(L+1)^{-2}$. `Sector.fixed_total_variance` in [SectorJensenZero](Hubbard/SectorJensenZero.lean) distinguishes the zero finite-volume variance of a fixed total from susceptibility computed using limiting local correlations.
- **6.3.** `Paper.density_units` implements factors $2$ and $-2$. `Paper.no_finite_product` rules out a finite product as the limit of the Einstein ratio, and `Paper.ratio_tendsto` gives the time-domain divergence. The comparison concerns the transport interpretation of the proposed coefficient. It does not evaluate Bethe-state carrier sums or take a zero-temperature limit.

## Proof choices in Sections 7–9

The auxiliary products use half-open intervals. [AuxTile](Hubbard/AuxTile.lean) bounds the length of a tile at each low degree; [AuxEndpoint](Hubbard/AuxEndpoint.lean) proves the endpoint formula. [RingTraceDerivative](Hubbard/RingTraceDerivative.lean) closes the product on a ring. [RingFixedCut](Hubbard/RingFixedCut.lean) and [RingStatic](Hubbard/RingStatic.lean) control the cut and the limiting tensor moments.

The linear Stratonovich equation is represented by the dyadic Itô Euler limit with the quadratic drift correction. [TraceContinuous](Hubbard/TraceContinuous.lean) constructs continuous independent Brownian coordinates. [TraceLimit](Hubbard/TraceLimit.lean) proves almost sure and mean-square convergence. `TraceSystem.series_hasSum` in [TraceSeries](Hubbard/TraceSeries.lean) identifies the counter expansion with the spectral trace for each complex parameter and real drift. [TraceRealFlow](Hubbard/TraceRealFlow.lean) proves special unitarity and reality on the real axis. The differentiable version used for the response is defined by the series.

For the marked derivative, [TraceDriftIdentity](Hubbard/TraceDriftIdentity.lean) uses Gaussian translations and deterministic rotations on the grids. The angular estimates follow from moment recursions for projected rows, avoiding a group heat-kernel regularity theorem. Right multiplication of a row reverses the sign of the cross-product term relative to the column convention. [SphereProcess](Hubbard/SphereProcess.lean), [SphereAngles](Hubbard/SphereAngles.lean) and [TraceRankDecay](Hubbard/TraceRankDecay.lean) give the dynamics, angular bounds and decay after averaging the last interval. [SphereDyadic](Hubbard/SphereDyadic.lean) uses corrected second and fourth moments to control the simultaneous scales.

The polynomial approximation uses real-node interpolation, high-moment Taylor tails and a one-variable geometric expansion of the logarithm in $1+|Z|^2$. [TraceContract](Hubbard/TraceContract.lean) controls the remainder even when the truncated input leaves the interpolation range. This replaces the tensor Bernstein approximation in the paper.

## Version 2 of the paper

Version 1 had a plus sign before the second cross product in the display after “The spin pairs give” in Section 7.3. Version 2 has the correct expression

$$
\frac{\mathbf S_l\times(M-\mathbf S_l)-(M-\mathbf S_r)\times\mathbf S_r}{2U}.
$$

See `AuxEnds.DZ` in [AuxEndsBoundary](Hubbard/AuxEndsBoundary.lean). The endpoint identity `ends` and the numbered statements are the same in both versions.
