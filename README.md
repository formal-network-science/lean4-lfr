# Lancichinetti, Fortunato, Radicchi 2008 (the LFR benchmark), in Lean

[![Lean Action CI](https://github.com/formal-network-science/lean4-lfr/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/formal-network-science/lean4-lfr/actions/workflows/lean_action_ci.yml)

A Lean 4 formalization of Andrea Lancichinetti, Santo Fortunato and Filippo Radicchi (2008), "Benchmark
graphs for testing community detection algorithms", Physical Review E 78, 046110,
<https://doi.org/10.1103/PhysRevE.78.046110> (arXiv:0805.4770). It belongs to the hub
[lean4-netsci-network-generation](https://github.com/formal-network-science/lean4-netsci-network-generation)
(Network generation), in the collection rooted at
[lean4-netsci](https://github.com/formal-network-science/lean4-netsci).

The paper describes the LFR benchmark: random graphs with planted communities, whose degrees and community
sizes follow power laws, for testing algorithms that detect communities. Each node shares a fraction `μ`,
the mixing parameter, of its links with nodes of other communities. The construction draws the degrees and
the sizes, assigns the nodes to the communities by a random procedure, and rewires links until the shares
are near `μ`.

The paper has no theorem and no proof: it makes its mathematical claims in running text. They are stated
precisely and proved here, without assumptions. Apart from two slips (E1 and E4 below), one is false as worded, and two need a condition
that the paper does not state: they are proved in a corrected form, next to an instance that shows what
fails. The
experiments are not formalized
([`REPORT.md`](docs/Lfr/REPORT.md), Section 9).

## Status

| Part of the paper | Formalization |
| --- | --- |
| Section I: the benchmark of Girvan and Newman | proved; `kout < 8` compares expected degrees (E1) |
| Section II, step 1: the degrees and the configuration model | proved, for an even sum of degrees |
| Section II, step 3: the sizes of the communities | proved, if `smax` is the size of the largest community (E2) |
| Section II, step 4: the assignment of the nodes | proved: when it stops, how fast, and with what result |
| Section II, step 5: the rewiring | proved, with conditions on the volumes and the internal degrees (E5) |
| Section II: the distribution of the `μ`-values | proved in corrected form (E6); its bell shape is not formalized (empirical) |
| Section III: the strong sense, the resolution limit | proved; the resolution limit on special instances |
| Section III: the exponent of the sizes | proved for one measure of similarity (the paper names none) |
| Section III: the tests of the algorithms, the computing times | not formalized (empirical) |

## Main results

The theorems are in the Challenge, [`palomar/Lfr/Challenge.lean`](palomar/Lfr/Challenge.lean), with the definitions.

| Paper | Lean | Statement |
| --- | --- | --- |
| Section I | [`gn_expected_degrees`](palomar/Lfr/Challenge.lean#L254), [`gn_fluctuation`](palomar/Lfr/Challenge.lean#L263) | a node has on average `16 - kout` links inside its group and `kout` outside; for `0 < kout < 8` it still has more links outside with positive probability |
| Step 1 | [`step1_extremes`](palomar/Lfr/Challenge.lean#L272) | for an exponent `γ ≥ 1` and a largest degree, exactly one smallest degree gives the power law a prescribed mean |
| Step 1 | [`step1_configuration`](palomar/Lfr/Challenge.lean#L278) | the stubs can be joined if and only if the sum of the degrees is even, and every way of joining them keeps the degrees |
| Step 3 | [`step3_included`](palomar/Lfr/Challenge.lean#L288), [`step3_not_ensured`](palomar/Lfr/Challenge.lean#L297) | a community of size `smax > kmax` can include any node; if none has this size, some node may fit in no community, for every `μ < 1` |
| Step 4 | [`step4_stops_iff`](palomar/Lfr/Challenge.lean#L325), [`step4_stops`](palomar/Lfr/Challenge.lean#L311) | the procedure stops with probability 1 if and only if some assignment satisfies its constraints, and the probability that it is still running then decays geometrically |
| Step 4 | [`step4_admissible_iff`](palomar/Lfr/Challenge.lean#L334) | such an assignment exists if and only if, for each `t`, the communities of size above `t` have room for the nodes of internal degree at least `t` |
| Step 4 | [`step4_result`](palomar/Lfr/Challenge.lean#L318), [`step4_may_fail`](palomar/Lfr/Challenge.lean#L344) | what the procedure ends with satisfies the constraints; an instance that meets every condition of the paper and never stops |
| Step 5 | [`step5_degrees`](palomar/Lfr/Challenge.lean#L353), [`step5_reaches`](palomar/Lfr/Challenge.lean#L359), [`step5_reaches_simple`](palomar/Lfr/Challenge.lean#L364) | rewiring steps keep the degrees, and lead to every network with the same degrees |
| Step 5 | [`step5_approximation`](palomar/Lfr/Challenge.lean#L375), [`step5_not_ensured`](palomar/Lfr/Challenge.lean#L386) | they can bring the `μ`-value of every node of degree `k` within `1/k` of `μ` if no community has about half of the external link ends; without this condition the error can be `μ/2` for some node, for arbitrarily large degrees |
| Section II | [`mixing_values`](palomar/Lfr/Challenge.lean#L398), [`mixing_delta`](palomar/Lfr/Challenge.lean#L407), [`mixing_delta_occurs`](palomar/Lfr/Challenge.lean#L415) | the possible `μ`-values of a node are at least `1/k` apart; all nodes can have the same one only if it is a fraction `j/g`, for the greatest common divisor `g` of the degrees, and this happens |
| Section III | [`strong_iff`](palomar/Lfr/Challenge.lean#L423), [`strong_approx`](palomar/Lfr/Challenge.lean#L431) | when all `μ`-values are `μ`, each node has more links inside its community than outside if and only if `μ < 1/2`; when they are within `1/k` of `μ`, this holds if `(1 - 2μ) k > 2` for all nodes, and fails if `(2μ - 1) k > 2` for some node |
| Section III | [`resolution_limit`](palomar/Lfr/Challenge.lean#L444) | for arbitrarily small `μ` there are benchmark graphs whose natural partition has a smaller modularity than one that merges communities |
| Section III | [`sizes_similar`](palomar/Lfr/Challenge.lean#L458) | two community sizes, drawn independently, are equal with a probability that grows with the exponent `β` |

## What the audit found

| | Finding |
| --- | --- |
| E6 | The distribution of the `μ`-values can be a `δ`-function, for instance when the degrees have a common divisor greater than 1 |
| E5 | The rewiring cannot always bring the `μ`-values near `μ`, even for large degrees: a community has at most half of the external link ends |
| E2 | The conditions `smin > kmin` and `smax > kmax` ensure that every node fits in some community if `smax` is the largest size present, but not if it is the cutoff of the distribution |
| E4 | The ratio of the external to the internal degree, which step 5 sets to `μ`, is `μ / (1 - μ)` for the `μ` of step 2 |
| E3 | The description of the assignment leaves cases open, such as a complete community in the first iteration |
| E1 | "Each node shares more links with the other nodes of its group" for `kout < 8` holds on average only |

Details are in [`REPORT.md`](docs/Lfr/REPORT.md), Section 3. The paper gives a reason for one claim, and
the proof follows it (Section 7 there).

## Trust

- `lake build` succeeds; the only `sorry`s are the Challenge's, by design. There is no `axiom`.
- [`scripts/Audit.lean`](scripts/Audit.lean) checks that every declaration of the library depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext),
  [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- [`scripts/route_check.py`](scripts/route_check.py) checks that the proof of the one claim for which the paper gives a reason uses
  the claim that this reason uses.
- Comparator accepts the Solution against the Challenge, with Lean's kernel and NanoDa.
- The statements and the report were checked against the paper by AI agents independent of their
  writer. No person has reviewed the proofs.

## Dependencies

- [Mathlib](https://github.com/leanprover-community/mathlib4).
- [lean4-fosdick2018](https://github.com/formal-network-science/lean4-fosdick2018): double edge swaps
  connect the networks with given degrees. It is used in proofs only. Its theorem on simple graphs comes from
  [lean4-netsci](https://github.com/formal-network-science/lean4-netsci), the root library of the collection.

## Palomar

The submission is in [`palomar/Lfr/`](palomar/Lfr): [`Challenge.lean`](palomar/Lfr/Challenge.lean), [`Solution.lean`](palomar/Lfr/Solution.lean), [`comparator.json`](palomar/Lfr/comparator.json) and
[`formalization.yaml`](palomar/Lfr/formalization.yaml). To run Comparator:

```sh
lake env lake comparator --config=palomar/Lfr/comparator.json
```

## Building

```sh
lake exe cache get
lake build
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain),
[`lake-manifest.json`](lake-manifest.json)).

## Layout

| Path | Contents |
| --- | --- |
| [`Lfr/`](Lfr) | the paper's library: [`Lfr.Defs`](Lfr/Defs.lean) (the definitions of the Challenge), [`Lfr.Network`](Lfr/Network.lean), [`Lfr.Introduction`](Lfr/Introduction.lean) (Section I), [`Lfr/Benchmark/`](Lfr/Benchmark) (Section II) and [`Lfr.Tests`](Lfr/Tests.lean) (Section III) |
| [`Lfr/Basic/`](Lfr/Basic), [`Lfr/External/`](Lfr/External) | general mathematics; the results of Fosdick et al. |
| [`palomar/Lfr/`](palomar/Lfr) | the Palomar submission |
| [`docs/Lfr/`](docs/Lfr) | the report, the credits, the routes |
| [`scripts/`](scripts) | the audit of the axioms, the route check, the checks of the documents |

## Related work and credits

- The paper in the literature, and the benchmarks that followed it: [`REPORT.md`](docs/Lfr/REPORT.md),
  Section 10.
- Written by Claude Code (Claude Opus 5.6) with the
  [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill, at the request of
  The-Anh Vu-Le, who maintains it. Details in [`CREDITS.md`](docs/Lfr/CREDITS.md).
- License: Apache-2.0 ([`LICENSE`](LICENSE)).
