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

## Proof dependencies

1. [Matching](FlatSpectrum/Theorem.lean#L29) uses a [bounded recurrence](FlatSpectrum/Primitive.lean), [uniform quadratic-phase estimates](FlatSpectrum/Chirp.lean), [summable frequency error](FlatSpectrum/ChirpCoefficients.lean) and [finite truncation](FlatSpectrum/Truncate.lean). The statement uses finite Laurent coefficients and a strict error bound.
2. [The fractional circulant](FlatSpectrum/Theorem.lean#L52) combines matching and phases. Check the evenness, exact mass, variance and Fourier bounds in [FractionalKernel](FlatSpectrum/Transfer.lean#L334).
3. The [signing bound](FlatSpectrum/Signing.lean#L139) feeds into [rounding opposite pairs](FlatSpectrum/CirculantPairs.lean). The [prime-order result](FlatSpectrum/Theorem.lean#L69) requires no regular graph construction at arbitrary orders.
4. Restrict a regular graph on a nearby prime number of vertices to an induced subgraph. [The finite estimates](FlatSpectrum/PrimeRestrict.lean#L78) control the degree errors and spectral cost. This deterministic route avoids a random matrix estimate.
5. [Alternating paths](FlatSpectrum/Paths.lean), [switches](FlatSpectrum/Switch.lean) and [termination](FlatSpectrum/PathsLoop.lean) give the [repair theorem](FlatSpectrum/Finish.lean). The proof accounts for two requests at the same vertex.
6. [The finite spectral bounds](FlatSpectrum/Graph.lean#L120) and [the final theorem](FlatSpectrum/Theorem.lean#L87) give both normalized limits for a single graph sequence. The statement allows a repeated degree eigenvalue. [Boundary tests](FlatSpectrum/Examples.lean) include a disconnected graph.
7. [The energy consequence](FlatSpectrum/Theorem.lean#L105) uses the largest even degree at most the prescribed density times the order. [The standalone client](checks/TopCheck.lean#L51) checks the epsilon form in [Nikiforov (2016), Conjecture 5](https://arxiv.org/pdf/1604.04275v3#page=2).

## Correspondence with the paper

The proofs share the same statements. The paper constructs primitive frequencies using smooth cutoffs and gives a random rounding argument for Lemma 5. The Lean implementation uses a bounded recurrence for the primitive frequencies. It proves the signing estimate directly, constructs prime-order circulants first and restricts them to the desired order. The final paragraph of Section 6 describes this alternative proof of Lemma 5. The formal proof does not assume the general theorems of Latała or Lovett and Meka.

## Interpreting the evidence

The [recorded run](evidence/verification.json) starts from an empty build directory for the project with cached dependencies at the pinned revisions. It covers 58 modules and 395 explicitly named public theorems and lemmas in the library, plus a separate client theorem. The script also checks 12 interface examples. It uses a source scan to enumerate declarations in the project's syntax. Kernel replay covers all project modules. The imported dependencies and the correspondence to the literature are separate review boundaries.

To reproduce the core checks without the Python wrapper, fetch the Mathlib cache as described in the README and run

```bash
export LEAN_NUM_THREADS=2
lake build FlatSpectrum
lake env lean checks/TopCheck.lean
lake env lean --stdin < contracts.lean.in
lake env leanchecker --verbose FlatSpectrum
```
