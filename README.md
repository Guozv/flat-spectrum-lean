# Asymptotically optimal circulant graphs of prime order at prescribed density

**Ziyang Guo · Version 2.0.0 · Lean 4.37.1 · Mathlib v4.37.1**

[Read the paper](paper/spectral.pdf) · [LaTeX source](paper/spectral.tex) · [Proof map](PROOF.md) · [Printed signatures](evidence/TopCheck.log)

Choose a symmetric set of exactly $k$ nonzero residues modulo an odd prime $p$. Its largest nonconstant exponential sum has modulus at least $\sqrt{k(p-k)/(p-1)}$ by Parseval. Theorem 1 proves that the optimal ratio to this bound tends to one whenever $k$ is even and $k/p$ tends to a fixed density in $(0,1)$. The sets give undirected circulants, tight harmonic frames and unit-circle power sums in the linear range.

The general constructions take [a prime-field case of Rojas-León (2024), Theorem 4](https://arxiv.org/pdf/2207.12439v3#page=14) as an **explicit hypothesis**. Its [Lean type](FlatSpectrum/Equidistribution.lean#L184) states equidistribution for positive exponents under an independence condition. The exact matching theorem needs no such hypothesis.

[![Verify Lean](https://github.com/Guozv/flat-spectrum-lean/actions/workflows/verify.yml/badge.svg)](https://github.com/Guozv/flat-spectrum-lean/actions/workflows/verify.yml) · [Release v2.0.0](https://github.com/Guozv/flat-spectrum-lean/releases/tag/v2.0.0) · [Zenodo archive, all versions](https://doi.org/10.5281/zenodo.25873132)

## Start with the statements

| Paper | Lean declaration | External input |
|---|---|---|
| Theorem 1, minimum and witnesses | [prime_cyclic_sets](FlatSpectrum/CyclicMinimum.lean#L132) | Rojas-León |
| Theorem 1, regular circulants | [prime_theorem](FlatSpectrum/Theorem.lean#L69) | Rojas-León |
| Theorem 2, equal coefficient magnitudes | [matching_exact](FlatSpectrum/Exact.lean#L21) | None |
| Corollary 7, coherence | [harmonic_frames](FlatSpectrum/Welch.lean#L180) | Rojas-León |
| Corollary 8, power sums | [turan_linear_asymptotic](FlatSpectrum/Turan.lean#L211) and [witnesses](FlatSpectrum/Turan.lean#L187) | Rojas-León |
| Corollaries 9 and 12, general graphs and energy | [flat_spectra, graph_energy_sequence](FlatSpectrum/Theorem.lean#L87) | Rojas-León |

The paper cites [Xu, Theorem 1(i)](https://hexagonmath.org/pdf/2612.11394v1#page=3) for the stronger unrestricted graph estimate. The main question here requires the whole prime-order graph to be invariant under translations. The article also identifies the auxiliary recursion, quadratic estimate and rounding arguments shared with earlier Littlewood polynomial work.

## Run the checks

Use Bash, Git, Python 3.9 or later, and [elan](https://github.com/leanprover/elan). The first run needs network access to the pinned dependencies. From the root of this directory run

```bash
ulimit -n 32768
export LEAN_NUM_THREADS=2
mapfile -t modules < <(awk '/^public import Mathlib\./{print $3}' FlatSpectrum/*.lean | sort -u)
lake exe cache get "${modules[@]}"
python3 -B verify.py
```

The script builds the library, checks the [public interface examples](contracts.lean.in), prints types and axioms, compiles [a standalone client](checks/TopCheck.lean) and runs `leanchecker` on the project modules. The imported dependencies use the pinned build. Fresh logs go to `audit/`. The supplied [verification record](evidence/verification.json) and [replay log](evidence/replay.log) are separate. For direct inspection after building, run

```bash
lake env lean checks/TopCheck.lean
lake env lean --stdin < contracts.lean.in
lake env leanchecker --verbose FlatSpectrum
```

The axiom list and the theorem type answer different questions. Check both. The displayed hypothesis `external : RojasLeon` is part of the general result even though it is absent from the axiom list. The standalone client also derives the epsilon formulation of [Nikiforov's Conjecture 5](https://arxiv.org/pdf/1604.04275v3#page=2).

The optional standard-library check `python3 -B checks/finite_checks.py` enumerates the nonempty symmetric generating sets at the eight odd primes up to 23. Its [floating-point output](evidence/enumeration.csv) checks normalizations on small examples.

## Build the paper

The PDF was compiled using Tectonic 0.17.0. From this directory use

```bash
cd paper
tectonic spectral.tex
```

The [earlier public archive](https://doi.org/10.5281/zenodo.25873133) contains version 1.0.0 under the title *Flat nontrivial spectra at a prescribed graph density*. Proposition 7 of that paper gave the prime-order circulant construction. Version 2.0.0 centers on the cyclic extremal problem and adds proofs of exact Fourier magnitude matching, harmonic frame coherence and the power-sum asymptotic with distinct roots of unity closed under conjugation. [Citation metadata](CITATION.cff) and the [license](LICENSE) accompany the source. OpenAI Codex assisted with the mathematics, formalization, verification, literature search and preparation of the manuscript.
