# Audit of the paper and the formalization

Paper: A. Lancichinetti, S. Fortunato, F. Radicchi, *Benchmark graphs for testing community detection
algorithms*, Phys. Rev. E 78, 046110 (2008), <https://doi.org/10.1103/PhysRevE.78.046110>,
arXiv:0805.4770. The audit was made against the LaTeX source on arXiv, whose text is that of the
published version up to copy-editing and the numbers of the figures. The paper has no theorem
environment, no numbered equation and no proof. Its claims, all in running text, are named by the
labels of [`paper_routes.tsv`](paper_routes.tsv), and the steps are those of the construction in its
Section II.

Status of the formalization:

- Every mathematical claim that the paper makes about its benchmark is stated and proved. A claim that is
  false as worded, or that needs a condition the paper does not state, is proved in its closest correct
  form, next to an instance that shows what fails.
- The paper cites no theorem in an argument. The formalization uses one: double edge swaps connect the
  networks with given degrees (Section 2).
- Nothing is assumed: there is no `axiom`, and no `sorry` outside the Challenge.
  [`scripts/Audit.lean`](../../scripts/Audit.lean) checks that every declaration of the library depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext),
  [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- Comparator accepts the Solution against the Challenge, with Lean's kernel and NanoDa.
- The paper gives a reason for one claim only, and the formal proof follows it (Section 7).

## 1. Summary

| Kind | Findings |
| --- | --- |
| Error | E6: the `μ`-values can all be equal |
| Slips | E1: `kout < 8` compares expected degrees only. E4: the ratio of the external to the internal degree is `μ / (1 - μ)`, not `μ` |
| Ambiguity | E2: the constraints on the sizes ensure that every node fits in some community if `smax` is the size of the largest community, not if it is the cutoff of the distribution |
| Gaps | E3: the assignment procedure leaves cases open. E5: the volumes of the communities can prevent the approximation of `μ`, also for large degrees |
| Missing hypotheses | an even sum of degrees; conditions on the volumes, on the sizes and on the degrees (Section 4) |
| Redundant hypotheses | `smin > kmin`, for the claim of step 3 (Section 5) |
| Use of cited results | the citations used in claims give definitions, which are used correctly |

The findings concern the description of the construction. They do not concern what the paper measures in
its Section III.

## 2. Results from prior work and how the paper uses them

### Proved in `External/`

| Result | Where it is used | Source | Theorem in `External/` | Argument |
| --- | --- | --- | --- | --- |
| Double edge swaps lead from a loopy multigraph to every other with the same degrees | step 5, what the rewiring reaches | Fosdick, Larremore, Nishimura, Ugander 2018, Lemma 2.4 | [`External.Fosdick2018.swaps_connect`](../../Lfr/External/Fosdick2018/Basic.lean#L27) | the source's, from lean4-fosdick2018 |
| The same through simple graphs | step 5 | the same, Lemma 2.11, which refers to Taylor 1981 and other works for the proof | [`External.Fosdick2018.swaps_connect_simple`](../../Lfr/External/Fosdick2018/Basic.lean#L37) | an exchange argument, from lean4-fosdick2018, which takes it from the formalization of Taylor's theorem in lean4-peixoto2012 |

The paper uses neither: it says that rewiring steps change the split between internal and external
degree, without an argument that they can reach the desired one. The survey of Fosdick et al. is later
than the paper; the result on simple graphs is older.

### Standard facts used without citation

| Fact | Where | In the formalization |
| --- | --- | --- |
| The sum of the degrees is twice the number of links | the size of the graphs | [`sum_degree`](../../Lfr/Network.lean#L44) |
| A set of stubs can be joined in pairs if and only if their number is even | step 1 | [`exists_isMatching_iff`](../../Lfr/Benchmark/Degrees.lean#L163) |
| Hall's theorem | step 4, when the constraints can be satisfied | `Finset.all_card_le_biUnion_card_iff_exists_injective` |

### Does the paper use each cited result correctly?

| Cited work | Where | Verdict |
| --- | --- | --- |
| Girvan and Newman 2002: the benchmark with four groups | Section I | correct |
| Molloy and Reed 1995: the configuration model | step 1 | correct; the article is in Random Structures & Algorithms 6, 161, not in the journal that the paper names |
| Radicchi et al. 2004: communities in the strong sense | Section III, the threshold `μ = 0.5` | correct |
| Newman 2004: modularity | Section III | correct |
| Fortunato and Barthélemy 2007: the resolution limit | Section III | correct, as the explanation of an observation |

The other citations give context, and no claim uses them.

## 3. Errors and gaps in the paper

### E1. Section I: more links inside than outside when `kout < 8`

"When k_out<8 each node shares more links with the other nodes of its group than with the rest of the
network." The parameter `kout` is an expected external degree, so the comparison holds for the
expected degrees: they are `16 - kout` and `kout` ([`gn_expected`](../../Lfr/Introduction.lean#L111)), and the first is larger exactly when
`kout < 8` ([`gn_expected_lt_iff`](../../Lfr/Introduction.lean#L123)). For a given graph it can fail at each node, with positive probability
([`gn_fluctuation_pos`](../../Lfr/Introduction.lean#L133)). The paper says so itself at the beginning of Section II, and its own benchmark
answers this problem.

### E2. Section II, step 3: "a node of any degree can be included"

The paper chooses "the minimal and maximal community sizes" such that `smin > kmin` and `smax > kmax`,
and says: "This ensures that a node of any degree can be included in at least a community."

- If `smax` is the size of the largest community, the claim holds, for every internal degree
  ([`IsDraw.lt_size`](../../Lfr/Benchmark/Sizes.lean#L50)). In their later benchmark with overlapping communities, two of the authors use
  `smax` in this sense.
- If `smax` is the upper cutoff of the distribution from which the sizes are drawn, as `kmax` is for the
  degrees in step 1, the largest size drawn can be much smaller. Then the claim can fail, for every
  `μ < 1`: in a star whose sizes are all 2, the center has an internal degree `(1 - μ) k` of at least 2
  ([`not_ensured`](../../Lfr/Benchmark/Sizes.lean#L61)).
- In both readings, the nodes may not all fit together: eight nodes of internal degree 3 and a single
  community of more than 3 nodes, with 7 places ([`exists_stopProb_eq_zero`](../../Lfr/Benchmark/Assignment.lean#L538)). The paper announces such
  cases: "in some instances convergence may not be reached".

The condition for the whole assignment is that, for each `t`, the communities of size greater than `t`
have room for the nodes of internal degree at least `t` ([`exists_isAdmissible_iff`](../../Lfr/Benchmark/Assignment.lean#L488)). The construction
itself is not affected: when the condition holds, its step 4 stops with probability 1.

### E3. Section II, step 4: what the description leaves open

- "In the first iteration, a node is assigned to a randomly chosen community; if the community size
  exceeds the internal degree of the node […], the node enters the community." It does not say what
  happens when that community is complete.
- For the later iterations it says that a node of a complete community is kicked out, and does not
  repeat the comparison of the size with the internal degree. Without it, the final communities could
  violate the constraint.
- It does not say which homeless node is placed next.

The formalization compares the size with the internal degree at every step, kicks a node out of a
complete community at every step, and allows every rule for the choice of the homeless node that depends
on the number of steps made and on the current state.

### E4. Section II, step 5: the ratio that is set to `μ`

"In this way the ratio between external and internal degree of each node in its community can be set to
the desired share μ with good approximation." By step 2, `μ` is the share of the external links among
all links of the node. The ratio of the external to the internal degree is then `μ / (1 - μ)`
([`externalDegree_div_internalDegree`](../../Lfr/Network.lean#L82)): 1, not 1/2, for `μ = 1/2`. The intended quantity is the ratio of
the external degree to the degree, which is the `μ`-value of the rest of the paper.

### E5. Section II, step 5: "with good approximation"

Read for the `μ`-values (E4), this does not hold for every draw. The paper says later that setting them
"does not work in general, especially for nodes of small degree, where the possible values of μ are
just a few and clearly separated". There is another obstruction, which the paper does not mention and
which remains for large degrees: each external link has its ends in two communities, so a community
has at most half of the external link ends ([`sum_externalDegree_le`](../../Lfr/Network.lean#L109)).

- With two communities, both have the same number of external link ends. If their volumes are in the
  ratio 1 to 3 and all degrees are equal, some node has a `μ`-value that is off by at least `μ/2`,
  however large the degrees are and however the network is rewired ([`approximation_not_ensured`](../../Lfr/Benchmark/Rewiring.lean#L428)).
- If no community has about half of the external link ends, and the internal degrees `(1 - μ) k` are at
  least 2 and at least 2 less than the sizes of the communities, then rewiring steps lead to a network
  without self-loops in which the `μ`-value of every node of degree `k` is within `1/k` of `μ`
  ([`exists_mixing_sub_le`](../../Lfr/Benchmark/Rewiring.lean#L312)). This is the best that the possible values allow, up to a constant.

The network of the second statement may have multiple links, and "without self-loops" cannot be
replaced by "simple". The following instance, computed outside Lean, satisfies the hypotheses, for
`μ = 1/2` and `m = 10`. There are `m` communities, each with `m` nodes of degree `4m - 4` and `m` nodes
of degree 4, and one community of `4m` nodes of degree 4. In a simple graph, the `m` nodes of large
degree of a community have at most `m (m - 1) + 4m` internal link ends in all, so one of them has a
`μ`-value of at least `(3m - 7) / (4m - 4) = 23/36`: it is off by at least `5/36`, where `1/k` is `1/36`.
A simple graph with these degrees exists.

For benchmarks like those of the paper, with many communities of comparable sizes, the condition on the
volumes holds easily. For example, for `N = 1000`, degrees between 10 and 50, sizes between 30 and 100,
`γ = 2`, `β = 1` and `μ = 0.3`, a sampled instance has a sum of degrees of 19592, and even the assignment
that puts the nodes of largest degree in the largest communities gives a largest volume of 3899.

### E6. Section II: "cannot be a δ-function"

The paper concludes, from the few possible `μ`-values of a node, that "the distribution of μ-values for
a given benchmark graph cannot be a δ-function". A common `μ`-value of all nodes must be a possible value
of every node, so it is a fraction `j / g`, where `g` is the greatest common divisor of the degrees
([`exists_eq_div_gcd`](../../Lfr/Benchmark/Mixing.lean#L42)).

- If `g = 1`, for instance if two nodes have consecutive degrees, the only possible common values are 0 and
  1. This is the typical case for degrees drawn from a power law, and the claim then holds for every graph
  in which some link is internal and some link is external.
- For other degrees the claim can fail. In a cycle on eight nodes with two communities of four nodes,
  which satisfies the constraints on degrees and sizes, every `μ`-value is `1/2`
  ([`exists_forall_mixing_eq`](../../Lfr/Benchmark/Mixing.lean#L93)). The instances of the resolution limit ([`exists_modularity_lt`](../../Lfr/Tests.lean#L188)) are other
  examples, with arbitrarily small `μ`.

## 4. Missing hypotheses

| Where | Missing hypothesis | Counterexample without it | In the formalization |
| --- | --- | --- | --- |
| Step 1, the configuration model | the sum of the degrees is even | one node of degree 1 | [`exists_isMatching_iff`](../../Lfr/Benchmark/Degrees.lean#L163); the field `even_sum` of [`IsDraw`](../../palomar/Lfr/Challenge.lean#L164) |
| Step 1, the average degree | an average below `kmax`; degrees that are real numbers | for integer degrees only countably many averages are possible ([`countable_discretePowerLawMean`](../../Lfr/Benchmark/Degrees.lean#L141)) | [`existsUnique_powerLawMean_eq`](../../Lfr/Benchmark/Degrees.lean#L92) |
| Step 3, if `smax` is a cutoff | a community of size `smax` is drawn | [`not_ensured`](../../Lfr/Benchmark/Sizes.lean#L61) | [`IsDraw.lt_size`](../../Lfr/Benchmark/Sizes.lean#L50) |
| Step 5 | no community has about half of the external link ends; lower and upper bounds on the internal degrees | [`approximation_not_ensured`](../../Lfr/Benchmark/Rewiring.lean#L428) for the first | [`exists_mixing_sub_le`](../../Lfr/Benchmark/Rewiring.lean#L312) |
| The `μ`-values | the degrees have no common divisor greater than 1, and there are internal and external links | [`exists_forall_mixing_eq`](../../Lfr/Benchmark/Mixing.lean#L93) | [`exists_eq_div_gcd`](../../Lfr/Benchmark/Mixing.lean#L42) |

The bounds on the internal degrees in step 5 are sufficient. The formalization does not show that they
are needed.

## 5. Redundant hypotheses

The paper derives from `smin > kmin` and `smax > kmax` that a node of any degree can be included in some
community. The proof of [`IsDraw.lt_size`](../../Lfr/Benchmark/Sizes.lean#L50) uses `smax > kmax` only. The other condition says that each
community has room for a node of the smallest degree.

## 6. How the formalization reads the paper

- **Networks.** The configuration model produces self-loops and multiple links, and the paper does not
  say whether they are removed. A network is a finite multiset of links, [`Network`](../../palomar/Lfr/Challenge.lean#L78), and a self-loop
  counts twice in the degree. Simple graphs are the special case [`IsSimple`](../../palomar/Lfr/Challenge.lean#L83). The statements that give
  instances give simple graphs ([`not_ensured`](../../Lfr/Benchmark/Sizes.lean#L61), [`exists_forall_mixing_eq`](../../Lfr/Benchmark/Mixing.lean#L93), [`exists_modularity_lt`](../../Lfr/Tests.lean#L188)), and
  the statements on all networks include them. This is the representation of lean4-fosdick2018, so that
  its theorems apply.
- **Internal and external links.** A link is internal if both ends are in the same community. A
  self-loop is therefore an internal link, whereas the paper speaks of "the other nodes" of the
  community. This is why the approximation of step 5 is stated for networks without self-loops.
- **The `μ`-value** of a node ([`mixing`](../../palomar/Lfr/Challenge.lean#L102)) is its external degree divided by its degree, as in step 2.
- **The benchmark of Girvan and Newman.** Each pair of nodes is linked independently, with probability
  `(16 - kout) / 31` in a group and `kout / 96` between groups. These are the values that give the average
  degree 16 and the expected external degree `kout`.
- **The extremes of the degrees.** The paper chooses `kmin` and `kmax` such that the average degree is
  `⟨k⟩`. The statement is about the continuous power law on `[kmin, kmax]`, with real extremes: for
  `kmax` above the average, there is exactly one `kmin`. For a large `kmax` this `kmin` can be less than
  1, where the degrees of [`IsDraw`](../../palomar/Lfr/Challenge.lean#L164) are at least 1.
- **The draws.** [`IsDraw`](../../palomar/Lfr/Challenge.lean#L164) collects the conditions of steps 1 and 3 on the degrees and the sizes. The
  statements hold for every draw, or give one that fails, so the power laws do not appear in them.
- **The assignment** (step 4) is a finite chain with explicit probabilities. A state places each node
  in a community or leaves it homeless ([`Placement`](../../palomar/Lfr/Challenge.lean#L176)), and a step places a homeless node, chosen by a
  [`Rule`](../../palomar/Lfr/Challenge.lean#L202), in a community chosen uniformly at random. A step at which the community is too small changes
  nothing. "Fast convergence" is read as a geometric bound on the probability that the procedure has not
  stopped. The paper supports it by measured times, and the constants of the bound depend on the
  degrees and the sizes.
- **The rewiring** (step 5) replaces two links `(u,v)`, `(x,y)` by `(u,x)`, `(v,y)`. The paper does not say
  which rewiring it performs, only that all degrees stay the same. This is the usual one.
- **The strong sense** (Section III). "The threshold `μ_c = 0.5` […] marks the border beyond which
  communities are no longer defined in the strong sense." For equal `μ`-values this is an equivalence
  ([`isStrong_iff`](../../Lfr/Tests.lean#L18)). By E6 the values are rarely all equal, so there is a second statement, for values
  within `1/k` of `μ`, as [`exists_mixing_sub_le`](../../Lfr/Benchmark/Rewiring.lean#L312) provides them: the communities are defined in the strong
  sense if `(1 - 2μ) k > 2` for every node, and are not if `(2μ - 1) k > 2` for some node
  ([`isStrong_of_abs_mixing_sub_le`](../../Lfr/Tests.lean#L32)). The remaining values of `μ`,
  around `1/2`, are not covered.
- **Similar sizes** (Section III). "The communities are more similar to each other in size (larger β)"
  has no measure of similarity. The statement proved is that two sizes drawn independently are equal
  with a larger probability ([`sum_rpow_div_sq_lt`](../../Lfr/Benchmark/Sizes.lean#L110)), for the power law on the integers between the
  extremes. The answer depends on the measure: on the integers from 20 to 100, from `β = 1` to `β = 2`
  the standard deviation decreases from 22.88 to 19.64, but its ratio to the mean increases from 0.463
  to 0.495.
- **The resolution limit** (Section III). The paper observes that the natural partition can have a
  smaller modularity than one that merges communities, at small `μ`. The statement gives, for every
  `ε > 0`, a benchmark graph with all `μ`-values equal to some `μ < ε` in which this happens. The graph is
  special: all nodes have the same degree, all communities have the same size, and the merged communities
  are its connected components. The statement does not determine the partitions of maximal modularity.
- **Instances.** The instances of [`not_ensured`](../../Lfr/Benchmark/Sizes.lean#L61) and [`exists_stopProb_eq_zero`](../../Lfr/Benchmark/Assignment.lean#L538) have several degrees, those of
  [`approximation_not_ensured`](../../Lfr/Benchmark/Rewiring.lean#L428), [`exists_forall_mixing_eq`](../../Lfr/Benchmark/Mixing.lean#L93) and [`exists_modularity_lt`](../../Lfr/Tests.lean#L188) a single one. They satisfy
  the constraints of the paper ([`IsDraw`](../../palomar/Lfr/Challenge.lean#L164)), which allow this, but they are not typical draws from a power
  law.

The statements that differ from the paper's words are those of E2, E5 and E6, and, for the slips, of E1 and
E4.

## 7. Departures from the paper's proofs

None. The paper gives a reason for one claim: the distribution of the `μ`-values is not a `δ`-function,
because the possible values of a node are few and separated. The proof of [`exists_eq_div_gcd`](../../Lfr/Benchmark/Mixing.lean#L42) starts from
the possible values ([`exists_mixing_eq`](../../Lfr/Benchmark/Mixing.lean#L17)) as the paper does. The other proofs are the formalization's own,
since the paper has none.

## 8. What each result depends on

| Claim | Lean | Results from prior work used |
| --- | --- | --- |
| `gn:expected`, `gn:share`, `gn:fluctuation` | [`gn_expected`](../../Lfr/Introduction.lean#L111), [`gn_expected_lt_iff`](../../Lfr/Introduction.lean#L123), [`gn_fluctuation_pos`](../../Lfr/Introduction.lean#L133) | none |
| `step1:extremes`, `step1:integers` | [`existsUnique_powerLawMean_eq`](../../Lfr/Benchmark/Degrees.lean#L92), [`countable_discretePowerLawMean`](../../Lfr/Benchmark/Degrees.lean#L141) | none |
| `step1:parity`, `step1:configuration` | [`exists_isMatching_iff`](../../Lfr/Benchmark/Degrees.lean#L163), [`degree_joinStubs`](../../Lfr/Benchmark/Degrees.lean#L157) | none |
| `step2:mixing` | [`internalDegree_eq_one_sub_mixing_mul`](../../Lfr/Network.lean#L72) | none |
| `step3:sum`, `step3:included`, `step3:not-ensured` | [`exists_sizes_iff`](../../Lfr/Benchmark/Sizes.lean#L16), [`IsDraw.lt_size`](../../Lfr/Benchmark/Sizes.lean#L50), [`not_ensured`](../../Lfr/Benchmark/Sizes.lean#L61) | none |
| `step4:stops`, `step4:result`, `step4:converges-iff` | [`exists_one_sub_le_stopProb`](../../Lfr/Benchmark/Assignment.lean#L240), [`exists_isAdmissible`](../../Lfr/Benchmark/Assignment.lean#L428), [`tendsto_stopProb_iff`](../../Lfr/Benchmark/Assignment.lean#L456) | none |
| `step4:admissible`, `step4:may-fail` | [`exists_isAdmissible_iff`](../../Lfr/Benchmark/Assignment.lean#L488), [`exists_stopProb_eq_zero`](../../Lfr/Benchmark/Assignment.lean#L538) | none |
| `step5:degrees`, `step5:ratio` | [`IsRewiring.degree_eq`](../../Lfr/Benchmark/Rewiring.lean#L19), [`externalDegree_div_internalDegree`](../../Lfr/Network.lean#L82) | none |
| `step5:reaches` | [`reflTransGen_isRewiring`](../../Lfr/Benchmark/Rewiring.lean#L31) | Fosdick et al. 2018, Lemma 2.4 |
| `step5:reaches-simple` | [`reflTransGen_isRewiring_simple`](../../Lfr/Benchmark/Rewiring.lean#L37) | Fosdick et al. 2018, Lemma 2.11 |
| `step5:splits`, `step5:approximation` | [`exists_reflTransGen_externalDegree`](../../Lfr/Benchmark/Rewiring.lean#L157), [`exists_mixing_sub_le`](../../Lfr/Benchmark/Rewiring.lean#L312) | Fosdick et al. 2018, Lemma 2.4 |
| `step5:two-communities`, `step5:not-ensured` | [`mul_volume_sub_le`](../../Lfr/Benchmark/Rewiring.lean#L397), [`approximation_not_ensured`](../../Lfr/Benchmark/Rewiring.lean#L428) | none |
| `links` | [`sum_degree`](../../Lfr/Network.lean#L44) | none |
| `mu:values`, `mu:separated` | [`exists_mixing_eq`](../../Lfr/Benchmark/Mixing.lean#L17), [`one_div_le_abs_mixing_sub`](../../Lfr/Benchmark/Mixing.lean#L23) | none |
| `mu:delta`, `mu:delta-occurs` | [`exists_eq_div_gcd`](../../Lfr/Benchmark/Mixing.lean#L42), [`exists_forall_mixing_eq`](../../Lfr/Benchmark/Mixing.lean#L93) | none |
| `mu:strong`, `mu:strong-approx` | [`isStrong_iff`](../../Lfr/Tests.lean#L18), [`isStrong_of_abs_mixing_sub_le`](../../Lfr/Tests.lean#L32) | none |
| `resolution`, `beta:similar` | [`exists_modularity_lt`](../../Lfr/Tests.lean#L188), [`sum_rpow_div_sq_lt`](../../Lfr/Benchmark/Sizes.lean#L110) | none |

The route check confirms that the proof of `mu:delta`, the one claim for which the paper gives a reason,
uses the claim that this reason uses.

## 9. Not formalized

- The computing times, linear in the number of links, and that instances without convergence are "very
  unlikely" for the parameters of the paper.
- The bell shape of the distribution of the `μ`-values.
- The tests of modularity optimization and of the Potts model, measured by the normalized mutual
  information, and their dependence on the average degree, the exponents and the number of nodes.
- That real networks have broad distributions of degrees and community sizes.
- That the nodes of the benchmark of Girvan and Newman "have approximately the same degree, as in a random
  graph", which has no precise content. The expected degrees are equal ([`gn_expected`](../../Lfr/Introduction.lean#L111)).
- That networks with power-law degrees are resilient to random failures and have no threshold for
  percolation and epidemic spreading. The paper cites these results as motivation, and uses them in no
  claim about its benchmark.

Except for the last, these are observations, measurements or imprecise descriptions.

## 10. The paper in the literature

Searched on 2026-12-26, on the web (among the queries: analyses and corrections of the benchmark, the
assignment of the nodes, later benchmarks, formalizations in Lean), on Crossref for corrections of the
paper, and in the texts of the works below. The benchmark has a very large literature of
applications; the works kept here are those that say something about its construction or its claims.

### Before the paper

- Girvan and Newman, [*Community structure in social and biological
  networks*](https://doi.org/10.1073/pnas.122653799) (PNAS 2002), introduced the benchmark with four
  groups of 32 nodes, which the paper generalizes.
- Radicchi, Castellano, Cecconi, Loreto and Parisi, [*Defining and identifying communities in
  networks*](https://doi.org/10.1073/pnas.0400054101) (PNAS 2004), defined communities in the strong
  sense.
- Brandes, Gaertler and Wagner, [*Experiments on graph clustering
  algorithms*](https://doi.org/10.1007/978-3-540-39658-1_52) (ESA 2003), generated graphs with planted
  communities whose sizes have a Gaussian distribution. The paper does not cite it.
- Danon, Díaz-Guilera and Arenas, [*The effect of size heterogeneity on community identification in
  complex networks*](https://doi.org/10.1088/1742-5468/2006/11/P11010) (J. Stat. Mech. 2006), varied the
  sizes of the communities in the benchmark of Girvan and Newman. The paper cites it for this.
- Fortunato and Barthélemy, [*Resolution limit in community
  detection*](https://doi.org/10.1073/pnas.0605965104) (PNAS 2007), found the resolution limit of
  modularity, which the paper observes on its benchmark.
- Bagrow, [*Evaluating local community methods in
  networks*](https://doi.org/10.1088/1742-5468/2008/05/P05001) (J. Stat. Mech., May 2008,
  arXiv:0706.3880, June 2007), generated graphs with planted communities and a power-law degree
  distribution: it starts from a graph with such degrees, assigns the nodes at random to communities of
  equal sizes, and rewires pairs of links. The paper, submitted to arXiv at the end of May 2008, does not
  cite it. What the paper adds is the power-law sizes, and a prescribed share of external links for each
  node.

### Since the paper

- Lancichinetti and Fortunato, [*Benchmarks for testing community detection algorithms on directed and
  weighted graphs with overlapping communities*](https://doi.org/10.1103/PhysRevE.80.016118) (Phys.
  Rev. E 2009, arXiv:0904.3940), extended the benchmark. The nodes are assigned to the communities by
  rewiring a bipartite network, under the constraint that the sizes of the communities of a node add up
  to at least its internal degree. They say that the constraint may stay unsatisfied, as in the last case
  of E2, and advise to start with `smin` and `smax` at least the extremes of the internal degrees. The
  internal links of each community and the external links are built separately, by configuration models,
  with the condition that the internal degrees of a community have an even sum. They add that rounding is
  then "the only reason" for `μ`-values that differ from `μ`, if the external network ends up with no link
  inside a community. By E5, it cannot when a community has more than half of the external link ends.
- Lancichinetti and Fortunato, [*Community detection algorithms: a comparative
  analysis*](https://doi.org/10.1103/PhysRevE.80.056117) (Phys. Rev. E 2009, arXiv:0908.1062), replaced
  the threshold `μ = 1/2` for well-defined communities by the condition that a node is more likely linked
  to a node of its community than to another: `μ < (N - n) / N` for a community of `n` nodes. The strong
  sense, for which [`isStrong_iff`](../../Lfr/Tests.lean#L18) gives the threshold `1/2`, asks for more.
- Fortunato, [*Community detection in graphs*](https://doi.org/10.1016/j.physrep.2009.11.002) (Physics
  Reports 2010, arXiv:0906.0612), describes the construction of the LFR benchmark with internal and
  external stubs, joined separately, instead of the rewiring of step 5. It says that Bagrow had introduced
  benchmark graphs with power-law degrees before.
- Orman, Labatut and Cherifi, [*Towards realistic artificial benchmark for community detection
  algorithms evaluation*](https://arxiv.org/abs/1308.0577) (International Journal of Web Based
  Communities 2013), replaced the configuration model of step 1 by models of preferential attachment, to
  bring other properties of the graphs closer to those of real networks.
- Fortunato and Hric, [*Community detection in networks: a user
  guide*](https://doi.org/10.1016/j.physrep.2016.09.002) (Physics Reports 2016, arXiv:1608.00163), note
  that `μ` is only the average of the mixing parameters of the nodes, and that it is "impossible" to give
  all of them the same value because the degrees are integers, which is the claim of E6. For the detection of the communities, they call `1/2` a
  value "mistakenly considered as the threshold by some scholars", and compute the `μ` at which a
  community of volume `K_C` is that of a random graph, `1 - K_C / (2m)` for `m` links.
- Fagnan, Abnar, Rabbany and Zaïane, [*Modular networks for validating community detection
  algorithms*](https://arxiv.org/abs/1801.01229) (arXiv 2018), criticize the rewiring of step 5, which
  "changes the network structure chaotically". They propose assignments for step 4 that need less of it,
  such as one that places the neighbors of a node in its community, and another model, FARZ.
- Hamann, Meyer, Penschuck, Tran and Wagner, [*I/O-efficient generation of massive graphs following the
  LFR benchmark*](https://doi.org/10.1145/3230743) (ACM J. Exp. Algorithmics 2018, arXiv:1604.08738),
  state the assignment of step 4 as a random assignment under the constraint that the size of the
  community exceeds the internal degree, and replace the procedure by one pass over the nodes in the
  order of decreasing degree.
- Kamiński, Prałat and Théberge, [*Artificial Benchmark for Community Detection (ABCD): fast random graph
  model with community structure*](https://doi.org/10.1017/nws.2020.45) (Network Science 2021,
  arXiv:2002.00843), proposed another model with power-law degrees and sizes. They point out that the
  description of the LFR benchmark leaves some ingredients not rigorously defined, so that its
  implementations differ, that communities are not natural for large `μ`, and that there are very few
  theoretical results on it. They sample an assignment uniformly at random among the admissible ones,
  with a proof.
- Kamiński, Pankratz, Prałat and Théberge, [*Modularity of the ABCD random graph model with community
  structure*](https://doi.org/10.1093/comnet/cnac050) (Journal of Complex Networks 2022,
  arXiv:2203.01480), study ABCD for many nodes. For exponents `γ` between 2 and 3 and `β` between 1 and 2,
  a smallest size above the smallest degree, and a cutoff of the sizes that grows faster than that of the
  degrees, an admissible assignment exists with probability tending to 1. The degrees and the sizes are drawn
  as in the LFR benchmark, they say. For degrees of at least 100 and a small share of external
  links (at most about 0.02 for degree 100), the modularity of the planted partition is asymptotically the
  maximum. This does not exclude a partition with a slightly larger modularity, as in the instances of
  the resolution limit.

The search found no erratum, no published correction, and no work that points out E4, the obstruction of E5
or the exceptions of E6.

### Formalizations

The search found no formalization of the LFR benchmark or of this paper, in Lean or in another system.
Double edge swaps are formalized in
[lean4-fosdick2018](https://github.com/formal-network-science/lean4-fosdick2018), which this
formalization uses.

## 11. What's next

### Open directions

- **The number of steps of the assignment.** [`exists_one_sub_le_stopProb`](../../Lfr/Benchmark/Assignment.lean#L240) gives a geometric bound whose
  rate comes from a sequence of `N` steps, each with probability at least `1 / (N |C|)`, so it is
  exponentially close to 1 in `N`. The aim is a bound on the expected number of steps that is
  polynomial in `N`, under conditions on the degrees and sizes that a power law meets with high
  probability, or instances that have none. The difficulty is that a node placed in a community larger
  than it needs takes a place from a node that needs it.
- **The law of the final assignment.** The assignment of ABCD is uniform among the admissible ones. The
  search found nothing on the law of the procedure of the paper: how far it is from uniform, and how it
  depends on the rule that chooses the homeless node.
- **Simple graphs in step 5.** The aim is a condition on the degrees and the sizes under which a simple
  graph has all `μ`-values within a constant multiple of `1/k` of `μ`. Each community must be able to hold its
  internal degrees, and the external degrees must be those of a simple graph without links inside a
  community. The second is a problem of factors in a complete multipartite graph, which Tutte's theorem
  decides; Erdős, Hartke, van Iersel and Miklós ([arXiv:1508.00542](https://arxiv.org/abs/1508.00542))
  study such constrained realizations. What is missing is a simple sufficient condition. The
  instance of E5 shows that the first part already fails when a community has many nodes of large degree
  next to nodes of small degree.
- **The probability that the constraints can be satisfied**, for degrees and sizes drawn from power
  laws and a given number of nodes. It tends to 1 in the regime of Kamiński et al. (Section 10);
  [`exists_isAdmissible_iff`](../../Lfr/Benchmark/Assignment.lean#L488) turns it into a comparison of two empirical distribution functions, and could give
  explicit bounds, also at fixed cutoffs.

### Simpler proofs

None. The paper has no proof to simplify.

### The formalization

- The lemmas on independent choices in [`Lfr/Introduction.lean`](../../Lfr/Introduction.lean) (the marginals of a product law on the
  subsets of a finite set) are general, and could go to Mathlib or to
  [lean4-netsci](https://github.com/formal-network-science/lean4-netsci).
- [`exists_loopless`](../../Lfr/Benchmark/Rewiring.lean#L48) realizes a sequence of degrees by a network without self-loops, and
  [`exists_reflTransGen_externalDegree`](../../Lfr/Benchmark/Rewiring.lean#L157) realizes internal and external degrees. Formalizations of other
  benchmarks with planted communities could use them.
- The chain of step 4 could be stated as a random process on the space of trajectories, with the time at
  which it stops as a random variable. The bound of [`exists_one_sub_le_stopProb`](../../Lfr/Benchmark/Assignment.lean#L240) then gives that all its
  moments are finite.
