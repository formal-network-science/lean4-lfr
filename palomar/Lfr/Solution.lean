module

public import Lfr.Benchmark.Assignment
public import Lfr.Benchmark.Degrees
public import Lfr.Benchmark.Mixing
public import Lfr.Benchmark.Rewiring
public import Lfr.Benchmark.Sizes
public import Lfr.Introduction
public import Lfr.Tests

/-! # LFR (Lancichinetti, Fortunato, Radicchi 2008): the proofs of the statements of record

Restates each theorem of `Lfr.Challenge` word for word, in the namespace `LfrChallenge`, and proves
it from the library. It is the entry point of the library. -/

@[expose] public section

namespace LfrChallenge

open Filter Finset Lfr Relation Topology

variable {V C : Type*} [DecidableEq V] [DecidableEq C]

/-! ### Section I: the benchmark of Girvan and Newman -/

/-- In the benchmark of Girvan and Newman, the expected internal degree of a node is `16 - kout`, and
its expected external degree is `kout`. Hence `kout < 8` means more links inside than outside, on
average. -/
theorem gn_expected_degrees (kout : ℝ) (i : GNNode) :
    ∑ E ∈ (nodePairs GNNode).powerset, gnProb kout E * internalDegree E.val Prod.fst i
      = 16 - kout ∧
    ∑ E ∈ (nodePairs GNNode).powerset, gnProb kout E * externalDegree E.val Prod.fst i
      = kout :=
  gn_expected kout i

/-- In the benchmark of Girvan and Newman, each node has with positive probability more links outside
its community than inside, even when `kout < 8`. -/
theorem gn_fluctuation {kout : ℝ} (h0 : 0 < kout) (h8 : kout < 8) (i : GNNode) :
    0 < ∑ E ∈ (nodePairs GNNode).powerset with
      internalDegree E.val Prod.fst i < externalDegree E.val Prod.fst i, gnProb kout E :=
  gn_fluctuation_pos h0 h8 i

/-! ### Section II, step 1: the degrees -/

/-- The lower extreme of the degree distribution can be chosen, in exactly one way, such that the
average degree is `m`. -/
theorem step1_extremes {γ kmax m : ℝ} (hγ : 1 ≤ γ) (hm : 0 < m) (hmax : m < kmax) :
    ∃! kmin, (0 < kmin ∧ kmin < kmax) ∧ powerLawMean γ kmin kmax = m :=
  existsUnique_powerLawMean_eq hγ hm hmax

/-- The configuration model connects the nodes, if the sum of the degrees is even, and keeps their
degrees. -/
theorem step1_configuration [Fintype V] (k : V → ℕ) :
    ((∃ E : Network (Stub k), IsMatching E) ↔ Even (∑ i, k i)) ∧
      ∀ E : Network (Stub k), IsMatching E → ∀ i, degree (joinStubs E) i = k i :=
  ⟨exists_isMatching_iff, fun _ hE => degree_joinStubs hE⟩

/-! ### Section II, step 3: the sizes of the communities -/

omit [DecidableEq V] [DecidableEq C] in
/-- A community of the maximal size `smax > kmax` can include every node, whatever its internal
degree `d`. -/
theorem step3_included [Fintype V] [Fintype C] {kmin kmax smin smax : ℕ} {k : V → ℕ} {s : C → ℕ}
    (h : IsDraw kmin kmax smin smax k s) {r : C} (hr : s r = smax) (i : V) {d : ℕ}
    (hd : d ≤ k i) : d < s r :=
  h.lt_size hr i hd

/-- The conditions `smin > kmin` and `smax > kmax` on the extremes of the distributions do not ensure
that a node can be included in a community: for every `μ < 1` there are a simple graph and sizes that
satisfy them for which some node fits in no community, its internal degree `(1 - μ) k` being at least
the size of each. -/
theorem step3_not_ensured {μ : ℝ} (hμ : μ < 1) :
    ∃ (N m kmin kmax smin smax : ℕ) (G : Network (Fin N)) (s : Fin m → ℕ), IsSimple G ∧
      IsDraw kmin kmax smin smax (degree G) s ∧ ∃ i, ∀ r, (s r : ℝ) ≤ (1 - μ) * degree G i :=
  not_ensured hμ

/-! ### Section II, step 4: the assignment of the nodes to the communities -/

section Assignment

variable [Fintype V] [Fintype C]

/-- If some assignment satisfies the constraints, the probability that the procedure has not stopped
after `n` steps decays geometrically, uniformly in the state it starts from and in the rule that
chooses the homeless node to place. -/
theorem step4_stops {s : C → ℕ} {d : V → ℕ} (h : ∃ c, IsAdmissible s d c) :
    ∃ A ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ (R : Rule V C) (x₀ : Placement V C) (n : ℕ), 1 - A * ρ ^ n ≤ stopProb s d R x₀ n :=
  exists_one_sub_le_stopProb h

/-- When the procedure, started with all nodes homeless, stops, every node is in a community, each
community has its size, and the size exceeds the internal degree of each of its nodes. -/
theorem step4_result {s : C → ℕ} {d : V → ℕ} (hs : ∑ r, s r = Fintype.card V) (R : Rule V C)
    {n : ℕ} {x : Placement V C} (hx : runProb s d R (fun _ => none) n x ≠ 0)
    (hstop : homeless x = ∅) : ∃ c, IsAdmissible s d c ∧ ∀ i, x i = some (c i) :=
  exists_isAdmissible hs hx hstop

/-- The procedure stops with probability 1 if and only if some assignment satisfies its
constraints. -/
theorem step4_stops_iff {s : C → ℕ} {d : V → ℕ} (hs : ∑ r, s r = Fintype.card V)
    (R : Rule V C) :
    Tendsto (stopProb s d R fun _ => none) atTop (𝓝 1) ↔ ∃ c, IsAdmissible s d c :=
  tendsto_stopProb_iff hs R

omit [DecidableEq V] in
/-- An assignment that satisfies the constraints exists if and only if, for each `t`, the nodes of
internal degree at least `t` are at most as many as the places in the communities of size greater
than `t`. -/
theorem step4_admissible_iff {s : C → ℕ} {d : V → ℕ} (hs : ∑ r, s r = Fintype.card V) :
    (∃ c, IsAdmissible s d c) ↔ ∀ t, #{i | t ≤ d i} ≤ ∑ r with t < s r, s r :=
  exists_isAdmissible_iff hs

end Assignment

/-- In some instances convergence is not reached: for ten nodes with even degrees between 2 and 6 and
mixing parameter `μ = 1/2`, and two communities, of sizes 3 and 7. All the constraints on degrees
and sizes hold, and the larger community has room for a node of any degree, but the procedure never
stops. -/
theorem step4_may_fail :
    ∃ (k : Fin 10 → ℕ) (s : Fin 2 → ℕ), IsDraw 2 6 3 7 k s ∧ (∃ r, s r = 7) ∧ (∀ i, Even (k i)) ∧
      ∀ (R : Rule (Fin 10) (Fin 2)) (n : ℕ),
        stopProb s (fun i => k i / 2) R (fun _ => none) n = 0 :=
  exists_stopProb_eq_zero

/-! ### Section II, step 5: the rewiring -/

/-- A rewiring step keeps the degrees of all nodes. -/
theorem step5_degrees {G H : Network V} (h : IsRewiring G H) (i : V) :
    degree H i = degree G i :=
  h.degree_eq i

/-- Rewiring steps lead from a network to every network with the same degrees, whatever the split
between internal and external degrees in it. -/
theorem step5_reaches [Fintype V] {G H : Network V} (h : ∀ i, degree H i = degree G i) :
    ReflTransGen IsRewiring G H :=
  reflTransGen_isRewiring h

/-- The same through simple graphs. -/
theorem step5_reaches_simple [Fintype V] {G H : Network V} (hG : IsSimple G) (hH : IsSimple H)
    (h : ∀ i, degree H i = degree G i) :
    ReflTransGen (fun G' H' => IsRewiring G' H' ∧ IsSimple H') G H :=
  reflTransGen_isRewiring_simple hG hH h

/-- Rewiring steps can bring all `μ`-values close to the desired `μ`, within `1/k` for a node of
degree `k`, in a network without self-loops, under two conditions. Each internal degree `(1 - μ) k`
is at least 2, and at least 2 less than the size of the community. No community has about half of
the external link ends: `μ` times its volume is at most half of `μ` times the sum of the degrees,
less half the number of communities; this can hold only for at least three communities. The network
reached may have multiple links. -/
theorem step5_approximation [Fintype V] [Fintype C] (G : Network V) (c : V → C) {μ : ℝ}
    (h0 : 0 < μ) (h1 : μ < 1) (hd : ∀ i, 2 ≤ (1 - μ) * degree G i)
    (hs : ∀ i, (1 - μ) * degree G i + 2 ≤ size c (c i))
    (hc : ∀ r, 2 * (μ * volume G c r) + Fintype.card C ≤ μ * ∑ i, (degree G i : ℝ)) :
    ∃ H, ReflTransGen IsRewiring G H ∧ (∀ e ∈ H, ¬ e.IsDiag) ∧
      ∀ i, |mixing H c i - μ| ≤ 1 / degree G i :=
  exists_mixing_sub_le G c h0 h1 hd hs hc

/-- The rewiring cannot always set the `μ`-values with good approximation. For degrees `2n` and two
communities of sizes `2n + 1` and `3 (2n + 1)`, which satisfy the constraints, every network with
these degrees and communities has a node whose `μ`-value is off by at least `μ/2`. -/
theorem step5_not_ensured {n : ℕ} (hn : 0 < n) :
    ∃ (k : Fin (4 * (2 * n + 1)) → ℕ) (s : Fin 2 → ℕ),
      IsDraw (2 * n) (2 * n) (2 * n + 1) (3 * (2 * n + 1)) k s ∧
      ∀ (G : Network (Fin (4 * (2 * n + 1)))) (c : Fin (4 * (2 * n + 1)) → Fin 2),
        (∀ i, degree G i = k i) → (∀ r, size c r = s r) →
        ∀ μ : ℝ, ∃ i, μ / 2 ≤ |mixing G c i - μ| :=
  approximation_not_ensured hn

/-! ### Section II: the distribution of the `μ`-values -/

/-- The possible `μ`-values of a node of degree `k` are among the fractions `j/k`, and two different ones,
in two networks or for two partitions, are at least `1/k` apart. -/
theorem mixing_values (G : Network V) (c : V → C) (i : V) :
    (∃ j ≤ degree G i, mixing G c i = j / degree G i) ∧
      ∀ (H : Network V) (c' : V → C), degree H i = degree G i → mixing G c i ≠ mixing H c' i →
        1 / (degree G i : ℝ) ≤ |mixing G c i - mixing H c' i| :=
  ⟨exists_mixing_eq G c i, fun _ _ h hne => one_div_le_abs_mixing_sub h hne⟩

/-- The `μ`-values of all nodes can be equal only to a fraction `j/g`, with the greatest common divisor
`g` of the degrees. When `g = 1`, for instance when two nodes have consecutive degrees, this leaves
0 and 1. -/
theorem mixing_delta [Fintype V] [Nonempty V] {G : Network V} {c : V → C} {μ : ℝ}
    (hG : ∀ i, 0 < degree G i) (h : ∀ i, mixing G c i = μ) :
    ∃ j ≤ univ.gcd (degree G), μ = j / univ.gcd (degree G) :=
  exists_eq_div_gcd hG h

/-- The `μ`-values of all nodes can be equal, to a number other than 0 and 1: there is a simple graph
with two communities, satisfying the constraints on degrees and sizes, in which they are all
`1/2`. -/
theorem mixing_delta_occurs : ∃ (G : Network (Fin 8)) (c : Fin 8 → Fin 2), IsSimple G ∧
    IsDraw 2 2 4 4 (degree G) (size c) ∧ ∀ i, mixing G c i = 1 / 2 :=
  exists_forall_mixing_eq

/-! ### Section III: the tests -/

/-- When the `μ`-values of all nodes are `μ`, the communities are defined in the strong sense if and
only if `μ < 1/2`. -/
theorem strong_iff [Nonempty V] {G : Network V} {c : V → C} {μ : ℝ} (hG : ∀ i, 0 < degree G i)
    (h : ∀ i, mixing G c i = μ) : IsStrong G c ↔ μ < 1 / 2 :=
  isStrong_iff hG h

/-- When the `μ`-values of all nodes are within `1/k` of `μ`, `k` being the degree of the node, the
communities are defined in the strong sense if `(1 - 2 μ) k > 2` for every node, and are not if
`(2 μ - 1) k > 2` for some node. The remaining values of `μ`, around `1/2`, are not
covered. -/
theorem strong_approx {G : Network V} {c : V → C} {μ : ℝ}
    (h : ∀ i, |mixing G c i - μ| ≤ 1 / degree G i) :
    ((∀ i, 2 < (1 - 2 * μ) * degree G i) → IsStrong G c) ∧
      ((∃ i, 2 < (2 * μ - 1) * degree G i) → ¬ IsStrong G c) :=
  isStrong_of_abs_mixing_sub_le h

/-- The resolution limit of modularity shows on the benchmark at arbitrarily small `μ`: there are
simple graphs that satisfy the constraints on degrees and sizes, in which every node has the
`μ`-value `μ < ε`, and whose natural partition `c` has a smaller modularity than a partition `f ∘ c`
with fewer communities, which merges communities of `c`. (In the instances that prove it, all degrees
are equal, all communities have the same size, and the merged communities are the connected
components. The statement does not say how many communities a partition of maximal modularity
has.) -/
theorem resolution_limit {ε : ℝ} (hε : 0 < ε) :
    ∃ (V C C' : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Fintype C) (_ : DecidableEq C)
      (_ : Fintype C') (_ : DecidableEq C') (G : Network V) (c : V → C) (f : C → C') (μ : ℝ)
      (kmin kmax smin smax : ℕ),
      IsSimple G ∧ IsDraw kmin kmax smin smax (degree G) (size c) ∧
      0 < μ ∧ μ < ε ∧ (∀ i, mixing G c i = μ) ∧
      Function.Surjective f ∧ Fintype.card C' < Fintype.card C ∧
      modularity G c < modularity G (f ∘ c) :=
  exists_modularity_lt hε

/-- The communities are more similar to each other in size for a larger exponent `β`: the probability
that two sizes, drawn independently from the power law on the integers between `smin` and `smax`, are
equal is larger. (The size `s` has probability `s ^ (-β) / ∑ t, t ^ (-β)`, and the probability of
equal sizes is the sum of the squares.) The paper does not say how it measures similarity. -/
theorem sizes_similar {smin smax : ℕ} (h0 : 0 < smin) (hlt : smin < smax) {β β' : ℝ}
    (hβ : 0 ≤ β) (hββ' : β < β') :
    (∑ s ∈ Icc smin smax, ((s : ℝ) ^ (-β)) ^ 2) / (∑ s ∈ Icc smin smax, (s : ℝ) ^ (-β)) ^ 2 <
      (∑ s ∈ Icc smin smax, ((s : ℝ) ^ (-β')) ^ 2) /
        (∑ s ∈ Icc smin smax, (s : ℝ) ^ (-β')) ^ 2 :=
  sum_rpow_div_sq_lt h0 hlt hβ hββ'

end LfrChallenge
