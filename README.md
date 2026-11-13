# ATK MATH-CORE — Formal Research

Research repository maintained by Tiago Paschoalatto Fagliari (ORCID: https://orcid.org/0009-0006-6874-3910).

Status: **research in progress; no unconditional solution or Millennium Prize certification is claimed.**

This repository will preserve source paths, original commit SHAs, authorship, dependencies, and exact Lean verification outcomes. A successful Lean build does not by itself prove an original open problem unless the formalized theorem exactly matches it and all assumptions are discharged.

Related publication: https://doi.org/10.5281/zenodo.15164501 (historical publication; not a proof certificate).

Do not add confidential data or third-party code without checking its license and attribution.

## Claimed results (registered 2026-11-13)

Author: Tiago Paschoalatto Fagliari (GitHub: ShantiDraconis). Each claim is scoped to the exact statement below. None of
them proves the Riemann hypothesis, GRH or any Millennium problem; all of those stay open.

**1. Exact weighted Báez-Duarte rate (proposal R105, ATK round 109).** For the weighted distance
`D_N(σ) = inf_c ∫_0^∞ (χ − Σ_{k<N} c_k {1/((k+1)t)})² t^{2σ−1} dt` and `Θ = sup Re ρ` over the nontrivial zeros:

* `taxa_le_Teta`: if `D_N(σ) ≪ N^{−δ}` for every `δ < κ`, with `Θ < σ < 1`, then `κ ≤ 2(σ − Θ)`;
* `kappa_exato`: `2(σ − Θ)` is the greatest such exponent, so `κ(σ) = 2(σ − Θ)` exactly;
* `pisoPonderado`: the weighted floor (open question Q2(iii)) is a theorem;
* `rh_iff_taxa_um`: RH ⟺ `D_N(σ₀)` has rate `2σ₀ − 1` at **one** fixed `σ₀ ∈ (½, 1)`.

File: [`imports/M-Core/atk-kernel/ATK/ZeroClasses/BDPisoExato.lean`](imports/M-Core/atk-kernel/ATK/ZeroClasses/BDPisoExato.lean)
(61 theorems). Proposal opened 2026-10-27; first commit 2026-11-05; Lean kernel check 2026-11-09 (M-Core CI run
42698490788: 8882/8882 theorems, axioms `propext`, `Classical.choice`, `Quot.sound` only).

**2. The rate on a monoid of `L`-functions: ceiling and join (proposal R110, part 1, ATK round 110).** For a class of
`L`-functions closed under products, with `1/L = Σ μ(n) n^{−s}`:

* `teto`: a rate `κ` on a good line `Re s = σ` gives `L(s) ≠ 0` on `Re s > σ − κ/2`;
* `juncao`, `juncao_lista`: one rate of the product `L₁ ⋯ L_k` certifies the zero-free region of every factor.

File: [`imports/M-Core/atk-kernel/ATK/ZeroClasses/BDMonoide.lean`](imports/M-Core/atk-kernel/ATK/ZeroClasses/BDMonoide.lean)
(36 theorems). Proposal opened 2026-11-09; first commit and kernel check 2026-11-11 (M-Core CI run 43026127040:
8918/8918, standard axioms only). Part 2 (the matching floor for a general class) is still open.

**3. RH verified numerically up to height 3 000 209 302 471.5.** All nontrivial zeros with `0 < Im s ≤ 3 000 209 302 471.5`
lie on `Re s = ½`: below `3 000 175 332 800` this is Platt–Trudgian (2021); the range above it, 33 969 671.5 units of
height with 145 389 043 zeros, was checked here with rigorous interval arithmetic (FLINT 3 / Arb, Turing's method,
deficit 0 in every gluing), from 2026-11-03 to 2026-11-13. Values, runs and data: [`VALORES_FIXADOS.md`](https://github.com/ShantiDraconis/clay-riemann-proof/blob/main/VALORES_FIXADOS.md)
in ShantiDraconis/clay-riemann-proof (CC0); in Lean the windows enter as named hypotheses
(`rhAteZ_continuacao43`). Independent reproduction of the Arb runs is pending.

## License

The author's content is licensed under the [PolyForm Noncommercial License 1.0.0](https://polyformproject.org/licenses/noncommercial/1.0.0) (see [`LICENSE`](LICENSE)): free for noncommercial use (study, research, teaching, checking the proofs) with the Required Notice; commercial use needs a separate license from the author. Third-party code (for example `ATK/FltRegular/`), Lean and Mathlib keep their own licenses. Cite with [`CITATION.cff`](CITATION.cff).

<!-- mvei:start -->
## Lean sources and kernel check (MVEI)

[`imports/M-Core/`](imports/M-Core/) holds the Lean sources of `ShantiDraconis/M-Core` at commit `eab918e` (2026-11-12): 613 files. In the MVEI verification (commit `390e378`) the Lean kernel closed 11 977 theorems here (9 992 unique, without the lemmas Lean generates itself), with 6 conditional and 2 open (`sorry`). The 24 Lean files added after that commit hold 359 more theorems, all closed with only the standard axioms (M-Core CI and a local build). A closed theorem proves the statement written in the file; it is not a claim that an open problem is solved. Statements, axioms, the build log and how to reproduce: [`mvei/README.md`](mvei/README.md).
<!-- mvei:end -->

<!-- mvei-branches:start -->
## Theorems found only on branches

58 branch(es) with 3 920 theorems that exist only on branches and that the Lean kernel closed, each with a certificate (commit, date, history, SHA-256): [`branches/README.md`](branches/README.md).
<!-- mvei-branches:end -->

## Riemann bridge archive

The separate recovered bicomplex/Riemann formalization, its application and classical bridge index, status ledger, and Lean workflow are documented at [`research/riemann/bicomplex-riemann-formalization/`](research/riemann/bicomplex-riemann-formalization/README.md). Its algebraic and conditional Lean results are not a proof of the Riemann Hypothesis; the package records open analytic obligations explicitly.

