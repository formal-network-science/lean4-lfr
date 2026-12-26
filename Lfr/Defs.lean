module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Sym
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # The definitions of the Challenge

The definitions that the Challenge states its theorems with, between the markers of
`scripts/sync_challenge_defs.py`, which copies them word for word into the Challenge,
`palomar/Lfr/Challenge.lean`.

This module imports exactly what the Challenge imports: Lean and Mathlib, and nothing from this
project or from any other repository of the collection. `Lfr.Network` proves that the definitions
on networks agree with those of `Fosdick2018`. -/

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
