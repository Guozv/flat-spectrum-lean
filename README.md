# Flat nontrivial spectra at a prescribed graph density

[![Verify Lean](https://github.com/Guozv/flat-spectrum-lean/actions/workflows/verify.yml/badge.svg)](https://github.com/Guozv/flat-spectrum-lean/actions/workflows/verify.yml)

**Ziyang Guo · Lean 4.37.1 · Mathlib v4.37.1 · Apache-2.0**

[Read the paper (PDF)](paper/spectral.pdf) · [LaTeX source](paper/spectral.tex) · [Lean theorems](FlatSpectrum/Theorem.lean) · [Proof guide](PROOF.md)

The general results are **conditional on one explicit mathematical input**, [`FlatSpectrum.RojasLeon`](FlatSpectrum/Equidistribution.lean#L184), a specialization of [Rojas-León (2024), Theorem 4](https://arxiv.org/pdf/2207.12439v3#page=14). The formalization leaves the cited theorem as a parameter. The [proof guide](PROOF.md) details the correspondence and the proof steps that follow from it.

## What the theorems say

Fix $0 < \rho < 1$ and a sequence of natural numbers $k_n$ with $k_n/n\to\rho$. Assume that eventually $k_n<n$ and $n k_n$ is even. Put $\sigma=\sqrt{\rho(1-\rho)}$.

[**Theorem 1**](FlatSpectrum/Theorem.lean#L87) gives a single sequence of simple graphs on $n$ vertices, eventually $k_n$-regular. With adjacency matrix $A_n$, all-ones matrix $J$ and eigenvalues counted with multiplicity, the two limits are

$$
\frac{\lVert A_n-(k_n/n)J\rVert_{\mathrm{op}}}{\sigma\sqrt n}\longrightarrow 1,
\qquad
\frac{\sum_i |\lambda_i(A_n)|}{\sigma n\sqrt n}\longrightarrow 1.
$$

For $0<\rho\le 1/2$, [the energy theorem](FlatSpectrum/Theorem.lean#L105) gives a sequence with at most $\rho n^2/2$ edges for every sufficiently large order. A [standalone check](checks/TopCheck.lean#L51) derives the exact quantifiers of [Nikiforov, Conjecture 5, equation (4)](https://arxiv.org/pdf/1604.04275v3#page=2) from that theorem.

[The prime-order result](FlatSpectrum/Theorem.lean#L69) gives circulant graphs. A [separate half-density construction](FlatSpectrum/HalfRegular.lean#L239) needs no Rojas-León parameter when $|k_n-n/2|=o(\sqrt n)$ and the degrees are eventually admissible.

## Reproduce the checks

Use Git, Python 3.9 or newer, and [elan](https://github.com/leanprover/elan). From the repository root in Bash, run

```bash
ulimit -n 32768
export LEAN_NUM_THREADS=2
mapfile -t modules < <(awk '/^public import Mathlib\./{print $3}' FlatSpectrum/*.lean | sort -u)
lake exe cache get "${modules[@]}"
python3 -B verify.py
```

The first run needs network access and several GB of disk space. The [verification script](verify.py) checks the pinned toolchain and package revisions, builds the library, runs the [interface tests](contracts.lean.in) and [standalone check](checks/TopCheck.lean), inspects axiom dependencies, and replays the project modules with `leanchecker`. Mathlib is imported from the pinned build. The script writes fresh logs under `audit/`.

For a direct check of the main results after the build, run

```bash
lake env lean checks/TopCheck.lean
```

The [recorded output](evidence/TopCheck.log) includes the types and the axiom lists. Read both. The hypothesis `external : RojasLeon` appears in the type. The axiom lists contain only `propext`, `Classical.choice`, and `Quot.sound`. The [verification record](evidence/verification.json) gives hashes of the checked files and the [replay log](evidence/replay.log) identifies every project module.

## The paper

The [paper](paper/spectral.pdf) gives the mathematical argument, including the graph energy application and the prime-order circulant construction. The [proof guide](PROOF.md) explains how the Lean proof obtains the preliminary graph by deterministic restriction. Build the paper from the repository root with Tectonic 0.17.0 using `cd paper && tectonic spectral.tex`.

## How to contribute

[Open an issue](https://github.com/Guozv/flat-spectrum-lean/issues) with the version or commit, a declaration name, and a precise mathematical concern or a reproducer. Especially useful checks include the external hypothesis, the spectral normalization, and the order of quantifiers. See [PROOF.md](PROOF.md).

OpenAI Codex substantially assisted with proof development, Lean implementation, checking, and documentation.

See [CITATION.cff](CITATION.cff) for citation metadata and [LICENSE](LICENSE) for the Apache-2.0 license.
