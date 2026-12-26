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
precisely and proved here, without assumptions. Three of them are false as worded, and are proved in a
corrected form, next to an instance that shows what fails. The experiments are not formalized
([`REPORT.md`](docs/Lfr/REPORT.md), Section 9).

## Status

| Part of the paper | Formalization |
| --- | --- |
| Section I: the benchmark of Girvan and Newman | proved; `kout < 8` compares expected degrees (E1) |
| Section II, step 1: the degrees and the configuration model | proved, for an even sum of degrees |
| Section II, step 3: the sizes of the communities | proved in corrected form (E2) |
| Section II, step 4: the assignment of the nodes | proved: when it stops, how fast, and with what result |
| Section II, step 5: the rewiring | proved in corrected form (E5) |
| Section II: the distribution of the `μ`-values | proved in corrected form (E6); its bell shape is not formalized (empirical) |
| Section III: the strong sense, the resolution limit, the exponent of the sizes | proved |
| Section III: the tests of the algorithms, the computing times | not formalized (empirical) |

## Main results

The theorems are in the Challenge, `palomar/Lfr/Challenge.lean`, with the definitions.

| Paper | Lean | Statement |
| --- | --- | --- |
| Section I | `gn_expected_degrees`, `gn_fluctuation` | a node has on average `16 - kout` links inside its group and `kout` outside; for `0 < kout < 8` it still has more links outside with positive probability |
| Step 1 | `step1_extremes` | for an exponent `γ ≥ 1` and a largest degree, exactly one smallest degree gives the power law a prescribed mean |
| Step 1 | `step1_configuration` | the stubs can be joined if and only if the sum of the degrees is even, and every way of joining them keeps the degrees |
| Step 3 | `step3_included`, `step3_not_ensured` | a community of size `smax > kmax` can include any node; if none has this size, some node may fit in no community, for every `μ < 1` |
| Step 4 | `step4_stops_iff`, `step4_stops` | the procedure stops with probability 1 if and only if some assignment satisfies its constraints, and the probability that it is still running then decays geometrically |
| Step 4 | `step4_admissible_iff` | such an assignment exists if and only if, for each `t`, the communities of size above `t` have room for the nodes of internal degree at least `t` |
| Step 4 | `step4_result`, `step4_may_fail` | what the procedure ends with satisfies the constraints; an instance that meets every condition of the paper and never stops |
| Step 5 | `step5_degrees`, `step5_reaches`, `step5_reaches_simple` | rewiring steps keep the degrees, and lead to every network with the same degrees |
| Step 5 | `step5_approximation`, `step5_not_ensured` | they can bring the `μ`-value of every node of degree `k` within `1/k` of `μ` if no community has about half of the external link ends; without this condition the error can be `μ/2` for some node, for arbitrarily large degrees |
| Section II | `mixing_values`, `mixing_delta`, `mixing_delta_occurs` | the possible `μ`-values of a node are at least `1/k` apart; all nodes can have the same one only if it is a fraction `j/g`, for the greatest common divisor `g` of the degrees, and this happens |
| Section III | `strong_iff` | when all `μ`-values are `μ`, each node has more links inside its community than outside if and only if `μ < 1/2` |
| Section III | `resolution_limit` | for arbitrarily small `μ` there are benchmark graphs whose natural partition has a smaller modularity than one that merges communities |
| Section III | `sizes_similar` | two community sizes, drawn independently, are equal with a probability that grows with the exponent `β` |

## What the audit found

| | Finding |
| --- | --- |
| E2 | The conditions `smin > kmin` and `smax > kmax` do not ensure that every node fits in some community, since the largest size drawn can be much smaller than `smax` |
| E5 | The rewiring cannot always bring the `μ`-values near `μ`: a community has at most half of the external link ends |
| E6 | The distribution of the `μ`-values can be a `δ`-function, when the degrees have a common divisor |
| E4 | The ratio of the external to the internal degree, which step 5 sets to `μ`, is `μ / (1 - μ)` for the `μ` of step 2 |
| E3 | The description of the assignment leaves cases open, such as a complete community in the first iteration |
| E1 | "Each node shares more links with the other nodes of its group" for `kout < 8` holds on average only |

Details are in [`REPORT.md`](docs/Lfr/REPORT.md), Section 3. The paper gives a reason for one claim, and
the proof follows it (Section 7 there).

## Trust

- `lake build` succeeds; the only `sorry`s are the Challenge's, by design. There is no `axiom`.
- `scripts/Audit.lean` checks that every declaration of the library depends only on `propext`,
  `Classical.choice` and `Quot.sound`.
- `scripts/route_check.py` checks that each proof uses the claims that the paper's argument uses.
- Comparator accepts the Solution against the Challenge, with Lean's kernel and NanoDa.
- The statements and the report were checked against the paper by AI agents independent of their
  writer. No person has reviewed the proofs.

## Dependencies

- [Mathlib](https://github.com/leanprover-community/mathlib4).
- [lean4-fosdick2018](https://github.com/formal-network-science/lean4-fosdick2018): double edge swaps
  connect the networks with given degrees. It is used in proofs only.

## Palomar

The submission is in `palomar/Lfr/`: `Challenge.lean`, `Solution.lean`, `comparator.json` and
`formalization.yaml`. To run Comparator:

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
| `Lfr/` | the paper's library: `Lfr.Defs` (the definitions of the Challenge), `Lfr.Network`, `Lfr.Introduction` (Section I), `Lfr/Benchmark/` (Section II) and `Lfr.Tests` (Section III) |
| `Lfr/Basic/`, `Lfr/External/` | general mathematics; the results of Fosdick et al. |
| `palomar/Lfr/` | the Palomar submission |
| `docs/Lfr/` | the report, the credits, the routes |
| `scripts/` | the audit of the axioms, the route check, the checks of the documents |

## Related work and credits

- The paper in the literature, and the benchmarks that followed it: [`REPORT.md`](docs/Lfr/REPORT.md),
  Section 10.
- Written by Claude Code (Claude Opus 5.6) with the
  [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill, at the request of
  The-Anh Vu-Le, who maintains it. Details in [`CREDITS.md`](docs/Lfr/CREDITS.md).
- License: Apache-2.0 ([`LICENSE`](LICENSE)).
