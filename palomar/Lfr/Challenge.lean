module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Sym
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # LFR (Lancichinetti, Fortunato, Radicchi 2008): the statements of record

Andrea Lancichinetti, Santo Fortunato, Filippo Radicchi, *Benchmark graphs for testing community
detection algorithms*, Physical Review E 78, 046110 (2008),
<https://doi.org/10.1103/PhysRevE.78.046110>.

The paper describes random graphs with planted communities, for testing algorithms that detect
communities, and makes its mathematical claims in running text, without proofs. This file states
them precisely, with `sorry` proofs, in Mathlib's vocabulary. A claim that is false as the text
words it, or that needs a condition the text does not state, is stated in its closest correct form,
next to an instance that shows what fails.

A network is a finite multiset of links, so that self-loops and multiple links, which the
configuration model produces, are allowed; simple graphs are a special case. `c i` is the community
of the node `i`, and the `μ`-value of `i` (`mixing G c i`) is the fraction of its links that go to
other communities.

* **The benchmark of Girvan and Newman** (Section I). `gn_expected_degrees`: with four groups of 32
  nodes, average degree 16 and parameter `kout`, a node has on average `16 - kout` links inside its
  group and `kout` outside. `gn_fluctuation`: for `kout < 8` a node can still have more links
  outside than inside.
* **Step 1, the degrees.** `step1_extremes`: for an exponent `γ ≥ 1` and a cutoff `kmax`, exactly
  one lower cutoff `kmin` gives the power law a prescribed mean below `kmax`.
  `step1_configuration`: the configuration model can join the stubs when the sum of the degrees is
  even, and it keeps the degrees.
* **Step 3, the sizes.** The paper says that `smin > kmin` and `smax > kmax` ensure that a node of
  any degree can be included in some community. `step3_included`: this holds when `smax` is the size
  of a community. `step3_not_ensured`: it can fail when `smax` is only the cutoff of the
  distribution, for every mixing parameter `μ < 1`.
* **Step 4, the assignment of the nodes to the communities.** `step4_stops_iff`: the procedure stops
  with probability 1 if and only if there is an assignment that satisfies its constraints;
  `step4_stops`: the probability that it has not stopped then decays geometrically, for every rule
  that chooses the homeless node to place from the number of steps made and the current state;
  `step4_result`: what it ends with is such an assignment.
  `step4_admissible_iff`: one exists if and only if, for each `t`, the communities of size above `t`
  have room for the nodes of internal degree at least `t`. `step4_may_fail`: convergence can be
  impossible although every constraint of the paper holds.
* **Step 5, the rewiring.** `step5_degrees`: a rewiring step keeps all degrees. `step5_reaches`,
  `step5_reaches_simple`: rewiring steps lead to every network, and through simple graphs to every
  simple graph, with the same degrees. The paper says that the share `μ` of the external links can be
  set with good approximation (it writes the ratio between external and internal degree, which is
  `μ / (1 - μ)` for the `μ` of its step 2). `step5_approximation`: the `μ`-value of every node of
  degree `k` can be brought within `1/k` of `μ`, in a network without self-loops but perhaps with
  multiple links, if the internal degrees are at least 2 and somewhat smaller than the communities,
  and no community has about half of the external link ends.
  `step5_not_ensured`: without the last condition the error can be at least `μ/2` for some node,
  however the network is rewired.
* **The `μ`-values.** `mixing_values`: those of a node of degree `k` are among `0, 1/k, …, 1`, so that
  different ones are at least `1/k` apart. The paper says that their distribution cannot be a
  `δ`-function. `mixing_delta`: it can be one only at a fraction `j/g`, with the greatest common
  divisor `g` of the degrees. `mixing_delta_occurs`: this happens.
* **Tests** (Section III). `strong_iff`: when all `μ`-values are `μ`, the communities are defined in
  the strong sense if and only if `μ < 1/2`. `strong_approx`: the same for `μ`-values close to `μ`,
  away from `1/2`. `resolution_limit`: there are benchmark graphs with
  arbitrarily small `μ` whose natural partition has a smaller modularity than a partition in which
  communities are merged. `sizes_similar`: the paper says that the communities are more similar to
  each other in size for larger `β`; the probability that two sizes, drawn independently, are equal
  grows with `β`. -/

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace Lfr

open Finset

/-! ### Networks and communities -/

/-- A network on the nodes `V`, given by the multiset of its links. The configuration model can
produce self-loops and multiple links; `IsSimple` excludes them. -/
abbrev Network (V : Type*) := Multiset (Sym2 V)

variable {V C : Type*} [DecidableEq V] [DecidableEq C]

/-- A network without self-loops and without multiple links. -/
def IsSimple (G : Network V) : Prop := (∀ e ∈ G, ¬ e.IsDiag) ∧ G.Nodup

/-- The degree of a node: the number of link ends at it, two for a self-loop. -/
def degree (G : Network V) (i : V) : ℕ := (G.map fun e => e.toMultiset.count i).sum

/-- The links that join two nodes of the same community, when `c` gives the community of each
node. -/
def internalLinks (G : Network V) (c : V → C) : Network V := G.filter fun e => (e.map c).IsDiag

/-- The links that join two nodes of different communities. -/
def externalLinks (G : Network V) (c : V → C) : Network V := G.filter fun e => ¬ (e.map c).IsDiag

/-- The internal degree of a node: its link ends on links inside its community. -/
def internalDegree (G : Network V) (c : V → C) (i : V) : ℕ := degree (internalLinks G c) i

/-- The external degree of a node: its link ends on links to other communities. -/
def externalDegree (G : Network V) (c : V → C) (i : V) : ℕ := degree (externalLinks G c) i

/-- The `μ`-value of a node: the fraction of its links that go to other communities. -/
noncomputable def mixing (G : Network V) (c : V → C) (i : V) : ℝ :=
  externalDegree G c i / degree G i

/-- The communities are defined in the strong sense (Radicchi et al. 2004): each node has more
links inside its community than to the rest of the network. -/
def IsStrong (G : Network V) (c : V → C) : Prop :=
  ∀ i, externalDegree G c i < internalDegree G c i

variable [Fintype V]

/-- The number of nodes of the community `r`. -/
def size (c : V → C) (r : C) : ℕ := #{i | c i = r}

/-- The sum of the degrees of the nodes of the community `r`. -/
def volume (G : Network V) (c : V → C) (r : C) : ℕ := ∑ i with c i = r, degree G i

/-- The modularity of a partition into communities (Newman and Girvan): the sum over the
communities of the fraction of the links inside the community, minus its expected value. -/
noncomputable def modularity [Fintype C] (G : Network V) (c : V → C) : ℝ :=
  ∑ r, (((G.filter fun e => e.map c = s(r, r)).card / G.card : ℝ) -
    (volume G c r / (2 * G.card)) ^ 2)

/-! ### The benchmark of Girvan and Newman (Section I) -/

/-- The pairs of distinct nodes. -/
def nodePairs (V : Type*) [Fintype V] [DecidableEq V] : Finset (Sym2 V) := {e | ¬ e.IsDiag}

/-- The probability of the simple graph with the set of links `E`, when each pair of nodes is
linked independently, with probability `pin` inside a community and `pout` across two. -/
noncomputable def plantedProb (c : V → C) (pin pout : ℝ) (E : Finset (Sym2 V)) : ℝ :=
  ∏ e ∈ nodePairs V, if e ∈ E then (if (e.map c).IsDiag then pin else pout)
    else 1 - if (e.map c).IsDiag then pin else pout

/-- The nodes of the benchmark of Girvan and Newman: four groups of 32 nodes. -/
abbrev GNNode := Fin 4 × Fin 32

/-- The probability of a graph in the benchmark of Girvan and Newman with parameter `kout`: a node
is linked to each of the 31 other nodes of its group with probability `(16 - kout) / 31`, and to
each of the 96 nodes of the other groups with probability `kout / 96`. -/
noncomputable def gnProb (kout : ℝ) (E : Finset (Sym2 GNNode)) : ℝ :=
  plantedProb Prod.fst ((16 - kout) / 31) (kout / 96) E

/-! ### Degrees and sizes (Section II, steps 1 and 3) -/

/-- The mean of the power law with exponent `γ`, of density proportional to `x ^ (-γ)`, between the
extremes `a` and `b`. -/
noncomputable def powerLawMean (γ a b : ℝ) : ℝ :=
  (∫ x in a..b, x * x ^ (-γ)) / ∫ x in a..b, x ^ (-γ)

/-- The stubs of the degree sequence `k`: the node `i` has `k i` of them. -/
abbrev Stub (k : V → ℕ) := Σ i, Fin (k i)

/-- A result of the configuration model: a set of links between stubs in which each stub has
exactly one link. -/
def IsMatching {k : V → ℕ} (E : Network (Stub k)) : Prop := ∀ a, degree E a = 1

/-- The network on the nodes that a set of links between their stubs makes. -/
def joinStubs {k : V → ℕ} (E : Network (Stub k)) : Network V := E.map (Sym2.map Sigma.fst)

/-- Degrees `k` and community sizes `s` that the steps 1 and 3 can draw: degrees between `kmin` and
`kmax`, with an even sum so that the stubs can be joined in pairs, and sizes between `smin` and
`smax` with sum `N`, where `smin > kmin` and `smax > kmax`. -/
structure IsDraw [Fintype C] (kmin kmax smin smax : ℕ) (k : V → ℕ) (s : C → ℕ) : Prop where
  kmin_pos : 0 < kmin
  degree_mem : ∀ i, kmin ≤ k i ∧ k i ≤ kmax
  even_sum : Even (∑ i, k i)
  size_mem : ∀ r, smin ≤ s r ∧ s r ≤ smax
  sum_size : ∑ r, s r = Fintype.card V
  kmin_lt_smin : kmin < smin
  kmax_lt_smax : kmax < smax

/-! ### The assignment of the nodes to the communities (Section II, step 4) -/

/-- A state of the assignment: each node is in a community, or homeless (`none`). -/
abbrev Placement (V C : Type*) := V → Option C

/-- The nodes in the community `r`. -/
def members (x : Placement V C) (r : C) : Finset V := {i | x i = some r}

/-- The homeless nodes. -/
def homeless (x : Placement V C) : Finset V := {i | x i = none}

/-- The probability of the state `y` after the homeless node `i` is placed in the community `r`, from
the state `x`, for community sizes `s` and internal degrees `d`. If the size of `r` does not exceed
the internal degree of `i`, nothing changes. Otherwise `i` enters, and if `r` is complete, one of
its nodes, chosen uniformly at random, becomes homeless. The paper states the comparison of the size
with the internal degree for the first iteration; it is made at every step here, since the final
communities must satisfy it. -/
noncomputable def placeProb (s : C → ℕ) (d : V → ℕ) (x : Placement V C) (i : V) (r : C)
    (y : Placement V C) : ℝ :=
  if d i < s r then
    if #(members x r) < s r then (if y = Function.update x i (some r) then 1 else 0)
    else (∑ j ∈ members x r,
      if y = Function.update (Function.update x j none) i (some r) then 1 else 0) / #(members x r)
  else if y = x then 1 else 0

/-- A rule that chooses, perhaps at random, the homeless node to place at each step: `pick n x i` is
the probability of the node `i` after `n` steps, in the state `x`. The paper leaves the rule open.
It may depend on the number of steps made, since in the first iteration the nodes are tried one after
the other, and on the current state, but not on the earlier ones. -/
structure Rule (V C : Type*) [DecidableEq C] [Fintype V] where
  pick : ℕ → Placement V C → V → ℝ
  nonneg : ∀ n x i, 0 ≤ pick n x i
  sum_eq_one : ∀ n x, homeless x ≠ ∅ → ∑ i, pick n x i = 1
  eq_zero : ∀ n x i, x i ≠ none → pick n x i = 0

variable [Fintype C]

/-- The probability that a step leads from the state `x` to the state `y`: a homeless node is placed
in a community chosen uniformly at random. When no node is homeless, the procedure has stopped. -/
noncomputable def stepProb (s : C → ℕ) (d : V → ℕ) (R : Rule V C) (n : ℕ) (x y : Placement V C) :
    ℝ :=
  if homeless x = ∅ then (if y = x then 1 else 0)
  else ∑ i, R.pick n x i * ((∑ r, placeProb s d x i r y) / Fintype.card C)

/-- The probability of the state `y` after `n` steps from the state `x₀`. -/
noncomputable def runProb (s : C → ℕ) (d : V → ℕ) (R : Rule V C) (x₀ : Placement V C) :
    ℕ → Placement V C → ℝ
  | 0, y => if y = x₀ then 1 else 0
  | n + 1, y => ∑ x, runProb s d R x₀ n x * stepProb s d R n x y

/-- The probability that the assignment has stopped after `n` steps from the state `x₀`. -/
noncomputable def stopProb (s : C → ℕ) (d : V → ℕ) (R : Rule V C) (x₀ : Placement V C) (n : ℕ) :
    ℝ := ∑ x with homeless x = ∅, runProb s d R x₀ n x

omit [Fintype C] in
/-- An assignment of all nodes that the procedure could end with: the community `r` has `s r` nodes,
and its size exceeds the internal degree of each. -/
def IsAdmissible (s : C → ℕ) (d : V → ℕ) (c : V → C) : Prop :=
  (∀ r, size c r = s r) ∧ ∀ i, d i < s (c i)

/-! ### The rewiring (Section II, step 5) -/

omit [Fintype V] in
/-- A rewiring step: two links `(u,v)` and `(x,y)` are replaced by `(u,x)` and `(v,y)`. -/
def IsRewiring (G H : Network V) : Prop :=
  ∃ u v x y, {s(u, v), s(x, y)} ≤ G ∧ H = G - {s(u, v), s(x, y)} + {s(u, x), s(v, y)}

end Lfr
-- END SHARED DEFINITIONS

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
      = kout := by
  sorry

/-- In the benchmark of Girvan and Newman, each node has with positive probability more links outside
its community than inside, even when `kout < 8`. -/
theorem gn_fluctuation {kout : ℝ} (h0 : 0 < kout) (h8 : kout < 8) (i : GNNode) :
    0 < ∑ E ∈ (nodePairs GNNode).powerset with
      internalDegree E.val Prod.fst i < externalDegree E.val Prod.fst i, gnProb kout E := by
  sorry

/-! ### Section II, step 1: the degrees -/

/-- The lower extreme of the degree distribution can be chosen, in exactly one way, such that the
average degree is `m`. -/
theorem step1_extremes {γ kmax m : ℝ} (hγ : 1 ≤ γ) (hm : 0 < m) (hmax : m < kmax) :
    ∃! kmin, (0 < kmin ∧ kmin < kmax) ∧ powerLawMean γ kmin kmax = m := by
  sorry

/-- The configuration model connects the nodes, if the sum of the degrees is even, and keeps their
degrees. -/
theorem step1_configuration [Fintype V] (k : V → ℕ) :
    ((∃ E : Network (Stub k), IsMatching E) ↔ Even (∑ i, k i)) ∧
      ∀ E : Network (Stub k), IsMatching E → ∀ i, degree (joinStubs E) i = k i := by
  sorry

/-! ### Section II, step 3: the sizes of the communities -/

omit [DecidableEq V] [DecidableEq C] in
/-- A community of the maximal size `smax > kmax` can include every node, whatever its internal
degree `d`. -/
theorem step3_included [Fintype V] [Fintype C] {kmin kmax smin smax : ℕ} {k : V → ℕ} {s : C → ℕ}
    (h : IsDraw kmin kmax smin smax k s) {r : C} (hr : s r = smax) (i : V) {d : ℕ}
    (hd : d ≤ k i) : d < s r := by
  sorry

/-- The conditions `smin > kmin` and `smax > kmax` on the extremes of the distributions do not ensure
that a node can be included in a community: for every `μ < 1` there are a simple graph and sizes that
satisfy them for which some node fits in no community, its internal degree `(1 - μ) k` being at least
the size of each. -/
theorem step3_not_ensured {μ : ℝ} (hμ : μ < 1) :
    ∃ (N m kmin kmax smin smax : ℕ) (G : Network (Fin N)) (s : Fin m → ℕ), IsSimple G ∧
      IsDraw kmin kmax smin smax (degree G) s ∧ ∃ i, ∀ r, (s r : ℝ) ≤ (1 - μ) * degree G i := by
  sorry

/-! ### Section II, step 4: the assignment of the nodes to the communities -/

section Assignment

variable [Fintype V] [Fintype C]

/-- If some assignment satisfies the constraints, the probability that the procedure has not stopped
after `n` steps decays geometrically, uniformly in the state it starts from and in the rule that
chooses the homeless node to place. -/
theorem step4_stops {s : C → ℕ} {d : V → ℕ} (h : ∃ c, IsAdmissible s d c) :
    ∃ A ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ (R : Rule V C) (x₀ : Placement V C) (n : ℕ), 1 - A * ρ ^ n ≤ stopProb s d R x₀ n := by
  sorry

/-- When the procedure, started with all nodes homeless, stops, every node is in a community, each
community has its size, and the size exceeds the internal degree of each of its nodes. -/
theorem step4_result {s : C → ℕ} {d : V → ℕ} (hs : ∑ r, s r = Fintype.card V) (R : Rule V C)
    {n : ℕ} {x : Placement V C} (hx : runProb s d R (fun _ => none) n x ≠ 0)
    (hstop : homeless x = ∅) : ∃ c, IsAdmissible s d c ∧ ∀ i, x i = some (c i) := by
  sorry

/-- The procedure stops with probability 1 if and only if some assignment satisfies its
constraints. -/
theorem step4_stops_iff {s : C → ℕ} {d : V → ℕ} (hs : ∑ r, s r = Fintype.card V)
    (R : Rule V C) :
    Tendsto (stopProb s d R fun _ => none) atTop (𝓝 1) ↔ ∃ c, IsAdmissible s d c := by
  sorry

omit [DecidableEq V] in
/-- An assignment that satisfies the constraints exists if and only if, for each `t`, the nodes of
internal degree at least `t` are at most as many as the places in the communities of size greater
than `t`. -/
theorem step4_admissible_iff {s : C → ℕ} {d : V → ℕ} (hs : ∑ r, s r = Fintype.card V) :
    (∃ c, IsAdmissible s d c) ↔ ∀ t, #{i | t ≤ d i} ≤ ∑ r with t < s r, s r := by
  sorry

end Assignment

/-- In some instances convergence is not reached: for ten nodes with even degrees between 2 and 6 and
mixing parameter `μ = 1/2`, and two communities, of sizes 3 and 7. All the constraints on degrees
and sizes hold, and the larger community has room for a node of any degree, but the procedure never
stops. -/
theorem step4_may_fail :
    ∃ (k : Fin 10 → ℕ) (s : Fin 2 → ℕ), IsDraw 2 6 3 7 k s ∧ (∃ r, s r = 7) ∧ (∀ i, Even (k i)) ∧
      ∀ (R : Rule (Fin 10) (Fin 2)) (n : ℕ),
        stopProb s (fun i => k i / 2) R (fun _ => none) n = 0 := by
  sorry

/-! ### Section II, step 5: the rewiring -/

/-- A rewiring step keeps the degrees of all nodes. -/
theorem step5_degrees {G H : Network V} (h : IsRewiring G H) (i : V) :
    degree H i = degree G i := by
  sorry

/-- Rewiring steps lead from a network to every network with the same degrees, whatever the split
between internal and external degrees in it. -/
theorem step5_reaches [Fintype V] {G H : Network V} (h : ∀ i, degree H i = degree G i) :
    ReflTransGen IsRewiring G H := by
  sorry

/-- The same through simple graphs. -/
theorem step5_reaches_simple [Fintype V] {G H : Network V} (hG : IsSimple G) (hH : IsSimple H)
    (h : ∀ i, degree H i = degree G i) :
    ReflTransGen (fun G' H' => IsRewiring G' H' ∧ IsSimple H') G H := by
  sorry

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
      ∀ i, |mixing H c i - μ| ≤ 1 / degree G i := by
  sorry

/-- The rewiring cannot always set the `μ`-values with good approximation. For degrees `2n` and two
communities of sizes `2n + 1` and `3 (2n + 1)`, which satisfy the constraints, every network with
these degrees and communities has a node whose `μ`-value is off by at least `μ/2`. -/
theorem step5_not_ensured {n : ℕ} (hn : 0 < n) :
    ∃ (k : Fin (4 * (2 * n + 1)) → ℕ) (s : Fin 2 → ℕ),
      IsDraw (2 * n) (2 * n) (2 * n + 1) (3 * (2 * n + 1)) k s ∧
      ∀ (G : Network (Fin (4 * (2 * n + 1)))) (c : Fin (4 * (2 * n + 1)) → Fin 2),
        (∀ i, degree G i = k i) → (∀ r, size c r = s r) →
        ∀ μ : ℝ, ∃ i, μ / 2 ≤ |mixing G c i - μ| := by
  sorry

/-! ### Section II: the distribution of the `μ`-values -/

/-- The possible `μ`-values of a node of degree `k` are among the fractions `j/k`, and two different ones,
in two networks or for two partitions, are at least `1/k` apart. -/
theorem mixing_values (G : Network V) (c : V → C) (i : V) :
    (∃ j ≤ degree G i, mixing G c i = j / degree G i) ∧
      ∀ (H : Network V) (c' : V → C), degree H i = degree G i → mixing G c i ≠ mixing H c' i →
        1 / (degree G i : ℝ) ≤ |mixing G c i - mixing H c' i| := by
  sorry

/-- The `μ`-values of all nodes can be equal only to a fraction `j/g`, with the greatest common divisor
`g` of the degrees. When `g = 1`, for instance when two nodes have consecutive degrees, this leaves
0 and 1. -/
theorem mixing_delta [Fintype V] [Nonempty V] {G : Network V} {c : V → C} {μ : ℝ}
    (hG : ∀ i, 0 < degree G i) (h : ∀ i, mixing G c i = μ) :
    ∃ j ≤ univ.gcd (degree G), μ = j / univ.gcd (degree G) := by
  sorry

/-- The `μ`-values of all nodes can be equal, to a number other than 0 and 1: there is a simple graph
with two communities, satisfying the constraints on degrees and sizes, in which they are all
`1/2`. -/
theorem mixing_delta_occurs : ∃ (G : Network (Fin 8)) (c : Fin 8 → Fin 2), IsSimple G ∧
    IsDraw 2 2 4 4 (degree G) (size c) ∧ ∀ i, mixing G c i = 1 / 2 := by
  sorry

/-! ### Section III: the tests -/

/-- When the `μ`-values of all nodes are `μ`, the communities are defined in the strong sense if and
only if `μ < 1/2`. -/
theorem strong_iff [Nonempty V] {G : Network V} {c : V → C} {μ : ℝ} (hG : ∀ i, 0 < degree G i)
    (h : ∀ i, mixing G c i = μ) : IsStrong G c ↔ μ < 1 / 2 := by
  sorry

/-- When the `μ`-values of all nodes are within `1/k` of `μ`, `k` being the degree of the node, the
communities are defined in the strong sense if `(1 - 2 μ) k > 2` for every node, and are not if
`(2 μ - 1) k > 2` for some node. The remaining values of `μ`, around `1/2`, are not
covered. -/
theorem strong_approx {G : Network V} {c : V → C} {μ : ℝ}
    (h : ∀ i, |mixing G c i - μ| ≤ 1 / degree G i) :
    ((∀ i, 2 < (1 - 2 * μ) * degree G i) → IsStrong G c) ∧
      ((∃ i, 2 < (2 * μ - 1) * degree G i) → ¬ IsStrong G c) := by
  sorry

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
      modularity G c < modularity G (f ∘ c) := by
  sorry

/-- The communities are more similar to each other in size for a larger exponent `β`: the probability
that two sizes, drawn independently from the power law on the integers between `smin` and `smax`, are
equal is larger. (The size `s` has probability `s ^ (-β) / ∑ t, t ^ (-β)`, and the probability of
equal sizes is the sum of the squares.) The paper does not say how it measures similarity. -/
theorem sizes_similar {smin smax : ℕ} (h0 : 0 < smin) (hlt : smin < smax) {β β' : ℝ}
    (hβ : 0 ≤ β) (hββ' : β < β') :
    (∑ s ∈ Icc smin smax, ((s : ℝ) ^ (-β)) ^ 2) / (∑ s ∈ Icc smin smax, (s : ℝ) ^ (-β)) ^ 2 <
      (∑ s ∈ Icc smin smax, ((s : ℝ) ^ (-β')) ^ 2) /
        (∑ s ∈ Icc smin smax, (s : ℝ) ^ (-β')) ^ 2 := by
  sorry

end LfrChallenge
