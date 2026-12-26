module

public import Lfr.Network

/-! # Section III: the tests -/

@[expose] public section

namespace Lfr

open Finset

variable {V C : Type*} [DecidableEq V] [DecidableEq C]

/-- **The border of the strong sense** (`mu:strong`): when the `μ`-values of all nodes are `μ`, the
communities are defined in the strong sense, each node having more links inside its community than
outside, if and only if `μ < 1/2`. -/
theorem isStrong_iff [Nonempty V] {G : Network V} {c : V → C} {μ : ℝ} (hG : ∀ i, 0 < degree G i)
    (h : ∀ i, mixing G c i = μ) : IsStrong G c ↔ μ < 1 / 2 := by
  have key : ∀ i, externalDegree G c i < internalDegree G c i ↔ μ < 1 / 2 := fun i => by
    have h1 := externalDegree_eq_mixing_mul G c i
    have h2 := internalDegree_eq_one_sub_mixing_mul G c i
    have h3 : (0 : ℝ) < degree G i := by exact_mod_cast hG i
    rw [h i] at h1 h2
    rw [← Nat.cast_lt (α := ℝ), h1, h2, mul_lt_mul_iff_left₀ h3]
    constructor <;> intro h <;> linarith
  exact ⟨fun hs => (key (Classical.arbitrary V)).1 (hs _), fun hμ i => (key i).2 hμ⟩

/-- **The border of the strong sense, with approximate values** (`mu:strong-approx`): when the
`μ`-value of every node of degree `k` is within `1/k` of `μ`, the communities are defined in the strong
sense if `(1 - 2 μ) k > 2` for every node, and are not if `(2 μ - 1) k > 2` for some node. -/
theorem isStrong_of_abs_mixing_sub_le {G : Network V} {c : V → C} {μ : ℝ}
    (h : ∀ i, |mixing G c i - μ| ≤ 1 / degree G i) :
    ((∀ i, 2 < (1 - 2 * μ) * degree G i) → IsStrong G c) ∧
      ((∃ i, 2 < (2 * μ - 1) * degree G i) → ¬ IsStrong G c) := by
  have key : ∀ i, 0 < (degree G i : ℝ) →
      |(externalDegree G c i : ℝ) - μ * degree G i| ≤ 1 := fun i hi => by
    rw [externalDegree_eq_mixing_mul G c i, ← sub_mul, abs_mul, abs_of_pos hi]
    exact (le_div_iff₀ hi).1 (h i)
  have pos : ∀ {x : ℝ} {i}, 2 < x * degree G i → 0 < (degree G i : ℝ) := fun {x i} hx =>
    (Nat.cast_nonneg _).lt_of_ne fun h0 => by rw [← h0, mul_zero] at hx; linarith
  have hin : ∀ i, (internalDegree G c i : ℝ) = degree G i - externalDegree G c i := fun i => by
    rw [internalDegree_eq_one_sub_mixing_mul G c i, externalDegree_eq_mixing_mul G c i]; ring
  refine ⟨fun hs i => ?_, fun ⟨i, hi⟩ hs => ?_⟩
  · have h1 := (abs_le.1 (key i (pos (hs i)))).2
    have h2 := hs i
    rw [← Nat.cast_lt (α := ℝ), hin]
    linarith
  · have h1 := (abs_le.1 (key i (pos hi))).1
    have h2 : (externalDegree G c i : ℝ) < internalDegree G c i := by exact_mod_cast hs i
    rw [hin] at h2
    linarith

/-! ### The resolution limit -/

/-- The nodes of the instance: `t` pairs of communities, each of `r` pairs of nodes. -/
abbrev PairNode (t r : ℕ) := Fin t × Bool × Fin r × Bool

/-- The links of the instance: in each community, all pairs of nodes except the `r` given ones, and a
perfect matching between the two communities of each pair. -/
def pairGraph (t r : ℕ) : SimpleGraph (PairNode t r) where
  Adj x y := x.1 = y.1 ∧ (x.2.1 = y.2.1 ∧ x.2.2.1 ≠ y.2.2.1 ∨ x.2.1 ≠ y.2.1 ∧ x.2.2 = y.2.2)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp (fun h => ⟨h.1.symm, h.2.symm⟩) fun h =>
    ⟨h.1.symm, h.2.symm⟩⟩⟩
  loopless := ⟨fun _ h => h.2.elim (fun h => h.2 rfl) fun h => h.1 rfl⟩

instance (t r : ℕ) : DecidableRel (pairGraph t r).Adj := fun x y =>
  inferInstanceAs (Decidable (x.1 = y.1 ∧
    (x.2.1 = y.2.1 ∧ x.2.2.1 ≠ y.2.2.1 ∨ x.2.1 ≠ y.2.1 ∧ x.2.2 = y.2.2)))

/-- The network of the instance. -/
def pairNetwork (t r : ℕ) : Network (PairNode t r) := (pairGraph t r).edgeFinset.val

/-- The community of a node of the instance. -/
def pairCommunity {t r : ℕ} (x : PairNode t r) : Fin t × Bool := (x.1, x.2.1)

variable {t r : ℕ}

theorem pairNetwork_isSimple : IsSimple (pairNetwork t r) :=
  ⟨fun _ he => (pairGraph t r).not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.1 he),
    Finset.nodup _⟩

theorem degree_filter_pairNetwork (P : Sym2 (PairNode t r) → Prop) [DecidablePred P]
    (x : PairNode t r) : degree ((pairNetwork t r).filter P) x =
      #{y | (pairGraph t r).Adj x y ∧ P s(x, y)} := by
  rw [pairNetwork, ← filter_val, degree_val fun e he => (pairGraph t r).not_isDiag_of_mem_edgeSet
    (SimpleGraph.mem_edgeFinset.1 (mem_filter.1 he).1)]
  simp only [mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]

theorem internalDegree_pairNetwork (x : PairNode t r) :
    internalDegree (pairNetwork t r) pairCommunity x = 2 * (r - 1) := by
  rw [internalDegree, internalLinks, degree_filter_pairNetwork]
  have h : univ.filter (fun y : PairNode t r => (pairGraph t r).Adj x y ∧
      (s(x, y).map pairCommunity).IsDiag) =
      {x.1} ×ˢ {x.2.1} ×ˢ (univ.erase x.2.2.1) ×ˢ (univ : Finset Bool) := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton, mem_erase, and_true,
      Sym2.map_mk, Sym2.mk_isDiag_iff, pairCommunity, Prod.mk.injEq, pairGraph]
    constructor
    · rintro ⟨⟨h1, h2 | h2⟩, h3⟩
      · exact ⟨h1.symm, h2.1.symm, h2.2.symm⟩
      · exact absurd h3.2 h2.1
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1.symm, Or.inl ⟨h2.symm, Ne.symm h3⟩⟩, h1.symm, h2.symm⟩
  rw [h]
  simp [mul_comm]

theorem externalDegree_pairNetwork (x : PairNode t r) :
    externalDegree (pairNetwork t r) pairCommunity x = 1 := by
  rw [externalDegree, externalLinks, degree_filter_pairNetwork, card_eq_one]
  refine ⟨(x.1, !x.2.1, x.2.2), ?_⟩
  ext y
  simp only [mem_filter, mem_univ, true_and, mem_singleton, Sym2.map_mk, Sym2.mk_isDiag_iff,
    pairCommunity, Prod.mk.injEq, pairGraph]
  constructor
  · rintro ⟨⟨h1, h2 | h2⟩, h3⟩
    · exact absurd ⟨h1, h2.1⟩ h3
    · refine Prod.ext h1.symm (Prod.ext ?_ h2.2.symm)
      exact (Bool.not_eq.2 h2.1).symm ▸ by simp
  · rintro rfl
    simp

theorem degree_pairNetwork (hr : 0 < r) (x : PairNode t r) :
    degree (pairNetwork t r) x = 2 * r - 1 := by
  rw [← internalDegree_add_externalDegree _ pairCommunity, internalDegree_pairNetwork,
    externalDegree_pairNetwork]
  omega

theorem mixing_pairNetwork (hr : 0 < r) (x : PairNode t r) :
    mixing (pairNetwork t r) pairCommunity x = 1 / (2 * r - 1 : ℕ) := by
  rw [mixing, externalDegree_pairNetwork, degree_pairNetwork hr, Nat.cast_one]

theorem size_pairCommunity (a : Fin t × Bool) :
    size (pairCommunity (t := t) (r := r)) a = 2 * r := by
  have h : univ.filter (fun y : PairNode t r => pairCommunity y = a) =
      {a.1} ×ˢ {a.2} ×ˢ (univ : Finset (Fin r)) ×ˢ (univ : Finset Bool) := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton, and_true, pairCommunity,
      Prod.ext_iff]
  rw [size, h]
  simp [mul_comm]

theorem size_fst_comp (j : Fin t) :
    size (Prod.fst ∘ pairCommunity (t := t) (r := r)) j = 4 * r := by
  have h : univ.filter (fun y : PairNode t r => (Prod.fst ∘ pairCommunity) y = j) =
      {j} ×ˢ (univ : Finset Bool) ×ˢ (univ : Finset (Fin r)) ×ˢ (univ : Finset Bool) := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton, and_true]
    exact Iff.rfl
  rw [size, h]
  simp
  ring

/-- All links are inside the merged communities. -/
theorem internalDegree_fst_comp (x : PairNode t r) :
    internalDegree (pairNetwork t r) (Prod.fst ∘ pairCommunity) x =
      degree (pairNetwork t r) x := by
  rw [internalDegree, internalLinks, Multiset.filter_eq_self.2]
  intro e he
  induction e with
  | h y z => exact (SimpleGraph.mem_edgeFinset.1 he : (pairGraph t r).Adj y z).1

/-- The modularity of the natural partition of the instance. -/
theorem modularity_natural [NeZero t] (hr : 0 < r) :
    modularity (pairNetwork t r) pairCommunity =
      (2 * (r - 1) : ℕ) / (2 * r - 1 : ℕ) - 1 / (2 * t : ℕ) := by
  have : NeZero r := ⟨hr.ne'⟩
  rw [modularity_of_regular (degree_pairNetwork hr) internalDegree_pairNetwork size_pairCommunity
    (by omega), Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm t]

/-- The modularity of the merged partition of the instance. -/
theorem modularity_merged [NeZero t] (hr : 0 < r) :
    modularity (pairNetwork t r) (Prod.fst ∘ pairCommunity) = 1 - 1 / t := by
  have : NeZero r := ⟨hr.ne'⟩
  have hk : ((2 * r - 1 : ℕ) : ℝ) ≠ 0 := by
    rw [Nat.cast_ne_zero]; omega
  rw [modularity_of_regular (degree_pairNetwork hr) (fun x => by
    rw [internalDegree_fst_comp, degree_pairNetwork hr]) size_fst_comp (by omega),
    Fintype.card_fin, div_self hk]

/-- **The resolution limit** (`resolution`): there are simple graphs that satisfy the constraints on
degrees and sizes, in which every node has the same `μ`-value `μ`, as small as desired, and whose
natural partition has a smaller modularity than a partition that merges communities. The paper
observes this in its computations; the instance has `r` pairs of communities of `2r` nodes, each
missing a perfect matching to be complete, with one link from each node to the other community of the
pair, so that `μ = 1 / (2r - 1)`. All degrees are equal, all communities have the same size, and the
merged communities are, for `r ≥ 2`, the connected components. -/
theorem exists_modularity_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ (V C C' : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Fintype C) (_ : DecidableEq C)
      (_ : Fintype C') (_ : DecidableEq C') (G : Network V) (c : V → C) (f : C → C') (μ : ℝ)
      (kmin kmax smin smax : ℕ),
      IsSimple G ∧ IsDraw kmin kmax smin smax (degree G) (size c) ∧
      0 < μ ∧ μ < ε ∧ (∀ i, mixing G c i = μ) ∧
      Function.Surjective f ∧ Fintype.card C' < Fintype.card C ∧
      modularity G c < modularity G (f ∘ c) := by
  obtain ⟨r, hr⟩ := exists_nat_gt (1 / ε)
  have hr0 : 0 < r := by
    have : (0 : ℝ) < r := lt_trans (by positivity) hr
    exact_mod_cast this
  have : NeZero r := ⟨hr0.ne'⟩
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr0
  have hk : ((2 * r - 1 : ℕ) : ℝ) = 2 * r - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  refine ⟨PairNode r r, Fin r × Bool, Fin r, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, pairNetwork r r, pairCommunity, Prod.fst,
    1 / (2 * r - 1 : ℕ), 2 * r - 1, 2 * r - 1, 2 * r, 2 * r, pairNetwork_isSimple,
    ⟨by omega, fun i => ?_, ?_, fun a => ?_, ?_, by omega, by omega⟩, ?_, ?_,
    mixing_pairNetwork hr0, Prod.fst_surjective, ?_, ?_⟩
  · rw [degree_pairNetwork hr0]; exact ⟨le_rfl, le_rfl⟩
  · rw [sum_degree]; exact even_two_mul _
  · rw [size_pairCommunity]; exact ⟨le_rfl, le_rfl⟩
  · rw [sum_congr rfl fun a _ => size_pairCommunity a]
    simp
    ring
  · rw [hk]; exact one_div_pos.2 (by linarith)
  · rw [hk, div_lt_comm₀ (by linarith) hε]; linarith
  · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega
  · rw [modularity_natural hr0, modularity_merged hr0, hk, Nat.cast_mul, Nat.cast_sub hr0]
    push_cast
    have h1 : (0 : ℝ) < 2 * r - 1 := by linarith
    have h2 : (0 : ℝ) < r := by linarith
    have h3 : (2 * ((r : ℝ) - 1)) / (2 * r - 1) = 1 - 1 / (2 * r - 1) := by
      field_simp; ring
    have h4 : 1 / (2 * (r : ℝ)) < 1 / (2 * r - 1) := one_div_lt_one_div_of_lt h1 (by linarith)
    have h5 : 1 / (r : ℝ) = 1 / (2 * r) + 1 / (2 * r) := by field_simp; norm_num
    rw [h3, h5]
    linarith

end Lfr
