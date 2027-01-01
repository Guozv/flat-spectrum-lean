# Proof guide

The public library entry point is [FlatSpectrum.lean](FlatSpectrum.lean). All paths below refer to this repository. The labels refer to results in [the paper](paper/spectral.pdf).

## The external input

Read the definition of [RojasLeon](FlatSpectrum/Equidistribution.lean#L184) alongside [Theorem 4 on page 14 of Rojas-León, arXiv:2207.12439v3](https://arxiv.org/pdf/2207.12439v3#page=14), [published in 2024](https://doi.org/10.1016/j.aim.2024.109762). This comparison is a mathematical justification of the interface. The library assumes the specialized statement as a proposition supplied to the general theorems.

| Part of the paper | Specialization used here |
|---|---|
| Field sizes and parameters | Restrict to prime fields, one character variable, dimension $d>0$, all twists trivial, and all evaluation points equal to 1. Fix positive exponents $e_i$ before taking the limit. Their maximum gives a uniform bound. |
| Sequence of fields | Failure of the eventual bound for any fixed test and tolerance would yield a divergent sequence of counterexample primes, contradicting Theorem 4. Each fixed exponent is coprime to all sufficiently large primes. |
| [Independence on page 2](https://arxiv.org/pdf/2207.12439v3#page=2) | All primitive directions are 1. [IndependentAt](FlatSpectrum/Equidistribution.lean#L36) compares coefficients of the formal sums of characters killed by each exponent. Every character in the direct limit is represented over a finite extension. Norm pullback preserves order because finite-field norm maps are surjective. Rational relations can be cleared of denominators. |
| Sample and sign | [admissible](FlatSpectrum/Equidistribution.lean#L131) requires every indicated power to be nontrivial. The [negative sign on page 1](https://arxiv.org/pdf/2207.12439v3#page=1) is included in [point](FlatSpectrum/Equidistribution.lean#L127). At zero the character contributes zero. The prime-field trace is the identity. |
| [Equidistribution on page 7](https://arxiv.org/pdf/2207.12439v3#page=7) | Average over characters with multiplicity against continuous real functions on the ambient complex space, restricted to the torus. These are valid tests for weak convergence to Haar probability. |

For the exponents $2,4,\ldots,2d$, the extra condition on character order, $\operatorname{ord}(\chi)>4d$, is **derived** in [HighOrder.lean](FlatSpectrum/HighOrder.lean#L73). The number of discarded characters is at most $(4d)!$ for fixed $d$. The proof controls the change in the average and uses translation invariance of Haar measure to change the sign. The main construction directly uses the [simultaneous phase approximation](FlatSpectrum/Equidistribution.lean#L282) obtained from the same literature input.

## A guide to the twelve results

All declaration names below are relative to `FlatSpectrum` except for the client in `checks/`. Read the [printed types](evidence/TopCheck.log) alongside the [expanded statement tests](contracts.lean.in).

| Paper | Lean source | What to check |
|---|---|---|
| Theorem 1 | [prime_cyclic_sets](FlatSpectrum/CyclicMinimum.lean#L132), [prime_theorem](FlatSpectrum/Theorem.lean#L69) | Eventual attainment and the sharp ratio, then circulant graphs of exactly the prescribed degree. Orders may repeat and must tend to infinity. |
| Theorem 2 | [matching_exact](FlatSpectrum/Exact.lean#L21) | Both arrays have distinct nonzero frequencies in common, conjugate symmetry, identical magnitudes and the stated real ranges. The second energy follows term by term. |
| Lemma 3 | [Gauss.high_order_equidistribution](FlatSpectrum/HighOrder.lean#L73) | Exponents are fixed before taking the prime limit. The order cutoff and change of sign are proved in the library. |
| Proposition 4 | [fractional_kernel](FlatSpectrum/Theorem.lean#L52), [Transfer.FractionalKernel](FlatSpectrum/Transfer.lean#L334) | Range, evenness, total mass, variance and nonconstant Fourier bounds use one vanishing tolerance. |
| Lemma 5 | [signingInput](FlatSpectrum/Signing.lean#L139) | Partial colorings and the summable cost of successive stages yield a signing. |
| Lemma 6 | [Discrepancy.discrepancy_real](FlatSpectrum/RealRounding.lean#L57) | The cost depends on the sum of distances to the nearer endpoint. Dyadic approximation covers real inputs. |
| Corollary 7 | [harmonic_frames](FlatSpectrum/Welch.lean#L180), [welch_bound](FlatSpectrum/Gram.lean#L62) | The frame has unit vectors, a tight frame operator and real Gram entries. The ratio of the actual coherence to the Welch bound tends to one. |
| Corollary 8 | [turan_linear_asymptotic](FlatSpectrum/Turan.lean#L211), [turan_linear_witnesses](FlatSpectrum/Turan.lean#L187) | The minimum allows repetitions. The upper bound uses distinct roots of unity closed under conjugation, for both parities. |
| Corollary 9 | [flat_spectra](FlatSpectrum/Theorem.lean#L87) | One sequence gives both limits at all admissible orders. Translation invariance need not survive restriction and repair. |
| Lemma 10 | [preliminary_theorem](FlatSpectrum/Theorem.lean#L80), [PrimeRestrict.induced](FlatSpectrum/PrimeRestrict.lean#L78) | A principal submatrix controls the operator error and the squared degree error. |
| Lemma 11 | [pathInput](FlatSpectrum/PathsLoop.lean#L306), [Repair.repair_littleO](FlatSpectrum/Repair.lean#L338) | Alternating switches handle two requests at the same vertex. Weighted internal loads control the perturbation. |
| Corollary 12 | [graph_energy_sequence](FlatSpectrum/Theorem.lean#L105), [Audit.nikiforov_five](checks/TopCheck.lean#L87) | The largest even degree at most the target gives the edge budget and implies the epsilon version of [Nikiforov's Conjecture 5](https://arxiv.org/pdf/1604.04275v3#page=2). |

## From coefficients to sets

The [bounded recurrence](FlatSpectrum/Primitive.lean), [quadratic phase estimate](FlatSpectrum/Chirp.lean), [frequency error](FlatSpectrum/ChirpCoefficients.lean) and [truncation](FlatSpectrum/Truncate.lean) give approximate matching. For Theorem 2 apply it at half the tolerance and rotate coefficients in conjugate pairs. The phase selection is defined even when a coefficient vanishes. The sum of the errors in magnitude bounds the uniform error of the second polynomial. No equidistribution input enters this argument.

The paper uses exact matching for the transfer. Lean carries the approximate estimate directly into the transfer, giving a numerator of $1+3\varepsilon$ in place of $1+2\varepsilon$ at fixed tolerance. This difference disappears in the limit. [Opposite pairs](FlatSpectrum/CirculantPairs.lean) keep symmetry during rounding. A cardinality row controls the cost of the final correction.

[FourierSet](FlatSpectrum/FourierSets.lean) uses unnormalized additive sums on residues modulo the prime. [primeFourier](FlatSpectrum/PrimeFourier.lean#L96) supplies these sets. Its type abbreviates a proposition that takes the external input. The finite lower bound and [attainment](FlatSpectrum/CyclicMinimum.lean#L62) identify the extremal value. For $k/p\to\rho$ in the open unit interval, the trace scale $\sqrt{k(p-k)/(p-1)}$ divided by $\sqrt p$ tends to $\sqrt{\rho(1-\rho)}$. This explains the normalization in the graph statement.

## Two applications of the same sums

The frame coherence is the largest nonconstant modulus divided by $k$. The paper gives the sine and cosine coordinates of a real realization. The formal construction uses complex vectors and proves reality of the Gram matrix. The introductory parity obstruction is also a prose argument.

For $m>0$, [turan_attained](FlatSpectrum/Turan.lean#L27) uses compactness to attain the infimum. [power_lower](FlatSpectrum/Gram.lean#L96) applies the Gram bound to the powers from zero through $m$. For the upper bound choose a prime $q>m$ with $q/m\to1$. No positive exponent under consideration vanishes modulo $q$. For odd $k$, append the point 1 to the tuple from $k-1$ nonzero residues. It increases the bound by at most one.

## Reading the evidence

The [verification record](evidence/verification.json) identifies 71 inputs by SHA-256. The project build directory was empty at the start, with dependencies cached at their pinned revisions. The source scan enumerated 428 public theorems and lemmas. The script checked 23 statement examples and compiled one additional client theorem. [Kernel replay](evidence/replay.log) covered all 65 project modules. The pinned dependencies were imported.

The [axiom output](evidence/declarations.log) lists only `propext`, `Classical.choice` and `Quot.sound` across the library. A parameter can be absent from that list and present in the statement. In particular, the equidistribution theorem is still external. The [README](README.md) gives the reproduction commands.
