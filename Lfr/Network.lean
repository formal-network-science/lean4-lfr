module

public import Fosdick2018.Graph.SimpleGraph
public import Fosdick2018.Graph.Stubs
public import Lfr.Defs

/-! # Networks, degrees and their split between internal and external links

The definitions of `Lfr.Defs` on networks agree with those of `Fosdick2018`, whose lemmas apply. -/

@[expose] public section

namespace Lfr

open Finset

variable {V C : Type*} [DecidableEq V] [DecidableEq C]

/-! ### The definitions of `Fosdick2018` -/

theorem degree_eq (G : Network V) (i : V) : degree G i = Fosdick2018.degree G i := rfl

omit [DecidableEq V] in
theorem isSimple_iff {G : Network V} : IsSimple G ↔ Fosdick2018.Kind.simple.Allows G :=
  Fosdick2018.allows_simple.symm

theorem isRewiring_iff {G H : Network V} : IsRewiring G H ↔ Fosdick2018.IsSwap G H := Iff.rfl

/-! ### Degrees -/

theorem count_mk (u v i : V) : (s(u, v) : Sym2 V).toMultiset.count i =
    (if i = u then 1 else 0) + if i = v then 1 else 0 := Fosdick2018.count_toMultiset_mk u v i

@[simp] theorem degree_zero (i : V) : degree (0 : Network V) i = 0 := rfl

@[simp] theorem degree_cons (e : Sym2 V) (G : Network V) (i : V) :
    degree (e ::ₘ G) i = e.toMultiset.count i + degree G i := Fosdick2018.degree_cons e G i

@[simp] theorem degree_add (G H : Network V) (i : V) :
    degree (G + H) i = degree G i + degree H i := Fosdick2018.degree_add G H i

/-- The number of links is `N ⟨k⟩ / 2` for the average degree `⟨k⟩` (`links`): the sum of the
degrees is twice the number of links. -/
theorem sum_degree [Fintype V] (G : Network V) : ∑ i, degree G i = 2 * G.card :=
  Fosdick2018.sum_degree G

omit [DecidableEq V] in
theorem filter_isDiag_add (G : Network V) (c : V → C) :
    internalLinks G c + externalLinks G c = G := Multiset.filter_add_not _ G

/-- The degree of a node is the sum of its internal and its external degree. -/
theorem internalDegree_add_externalDegree (G : Network V) (c : V → C) (i : V) :
    internalDegree G c i + externalDegree G c i = degree G i := by
  rw [internalDegree, externalDegree, ← degree_add, filter_isDiag_add]

theorem externalDegree_le (G : Network V) (c : V → C) (i : V) :
    externalDegree G c i ≤ degree G i := by
  have := internalDegree_add_externalDegree G c i
  omega

theorem externalDegree_eq_mixing_mul (G : Network V) (c : V → C) (i : V) :
    (externalDegree G c i : ℝ) = mixing G c i * degree G i := by
  rcases Nat.eq_zero_or_pos (degree G i) with h | h
  · have := externalDegree_le G c i
    rw [h, Nat.cast_zero, mul_zero, Nat.cast_eq_zero]
    omega
  · rw [mixing, div_mul_cancel₀]
    exact_mod_cast h.ne'

/-- **The shares of step 2** (`step2:mixing`): a node with `μ`-value `μ` shares the fraction `1 - μ`
of its links with the nodes of its community. -/
theorem internalDegree_eq_one_sub_mixing_mul (G : Network V) (c : V → C) (i : V) :
    (internalDegree G c i : ℝ) = (1 - mixing G c i) * degree G i := by
  have h := internalDegree_add_externalDegree G c i
  have h' := externalDegree_eq_mixing_mul G c i
  rw [sub_mul, one_mul, ← h', ← h]
  push_cast
  ring

/-- **The ratio of the external to the internal degree** (`step5:ratio`) is `μ / (1 - μ)` for a node with
`μ`-value `μ`. Step 5 of the paper calls this ratio the desired share `μ`. -/
theorem externalDegree_div_internalDegree {G : Network V} {c : V → C} {i : V}
    (h : 0 < degree G i) :
    (externalDegree G c i : ℝ) / internalDegree G c i = mixing G c i / (1 - mixing G c i) := by
  rw [externalDegree_eq_mixing_mul, internalDegree_eq_one_sub_mixing_mul,
    mul_div_mul_right _ _ (by exact_mod_cast h.ne')]

/-- The degrees of the image of a network add up over the fibers. -/
theorem degree_map [Fintype V] (f : V → C) (G : Network V) (r : C) :
    degree (G.map (Sym2.map f)) r = ∑ i with f i = r, degree G i := by
  induction G using Multiset.induction_on with
  | empty => simp
  | cons e G ih =>
    rw [Multiset.map_cons, degree_cons, ih]
    simp only [degree_cons, sum_add_distrib]
    congr 1
    induction e with
    | h u v =>
      simp only [Sym2.map_mk, count_mk, sum_add_distrib, sum_filter]
      congr 1 <;>
      · rw [sum_eq_single_of_mem (a := _) (mem_univ _)]
        rotate_left
        · intro b _ hb
          rw [ite_eq_right hb, ite_self]
        · simp [eq_comm]

/-- Each external link has its two ends in different communities, so a community has at most half of
the external link ends. -/
theorem sum_externalDegree_le [Fintype V] (G : Network V) (c : V → C) (r : C) :
    ∑ i with c i = r, externalDegree G c i ≤ ∑ i with c i ≠ r, externalDegree G c i := by
  simp only [externalDegree, externalLinks]
  induction G using Multiset.induction_on with
  | empty => simp
  | cons e G ih =>
    by_cases he : (e.map c).IsDiag
    · rwa [Multiset.filter_cons_of_neg _ (by simpa using he)]
    · rw [Multiset.filter_cons_of_pos _ (by simpa using he)]
      simp only [degree_cons, sum_add_distrib]
      refine Nat.add_le_add ?_ ih
      induction e with
      | h u v =>
        have huv : c u ≠ c v := he
        simp only [count_mk, sum_add_distrib, sum_filter]
        have key : ∀ (P : V → Prop) [DecidablePred P] (w : V),
            (∑ i, if P i then (if i = w then 1 else 0) else 0) = if P w then 1 else 0 := by
          intro P _ w
          rw [sum_eq_single_of_mem w (mem_univ _)]
          · simp
          · intro b _ hb
            rw [ite_eq_right hb, ite_self]
        rw [key, key, key, key]
        split_ifs <;> first | omega | (exfalso; simp_all)

theorem degree_sum {ι : Type*} (S : Finset ι) (K : ι → Network V) (i : V) :
    degree (∑ r ∈ S, K r) i = ∑ r ∈ S, degree (K r) i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [sum_insert ha, sum_insert ha, degree_add, ih]

theorem degree_pos_of_mem {G : Network V} {i j : V} (h : s(i, j) ∈ G) :
    0 < degree G i ∧ 0 < degree G j := by
  obtain ⟨K, rfl⟩ := Multiset.exists_cons_of_mem h
  rw [degree_cons, degree_cons, count_mk, count_mk]
  simp

/-! ### Simple networks -/

/-- In a simple network the degree of a node is the number of its neighbors. -/
theorem degree_val [Fintype V] {E : Finset (Sym2 V)} (hE : ∀ e ∈ E, ¬ e.IsDiag) (i : V) :
    degree (E.val : Network V) i = #{j | s(i, j) ∈ E} := by
  have h : (E.val : Network V) = Fosdick2018.ofSimpleGraph (SimpleGraph.fromEdgeSet (E : Set _)) :=
    (Multiset.Nodup.ext E.nodup (Fosdick2018.allows_simple.1
      (Fosdick2018.allows_ofSimpleGraph _)).2).2 fun e => by
      rw [Fosdick2018.mem_ofSimpleGraph, SimpleGraph.edgeSet_fromEdgeSet, mem_val, Set.mem_sdiff,
        mem_coe]
      exact ⟨fun h => ⟨h, hE e h⟩, fun h => h.1⟩
  rw [h, degree_eq, Fosdick2018.degree_ofSimpleGraph, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  congr 1
  ext j
  simp only [SimpleGraph.mem_neighborSet, SimpleGraph.fromEdgeSet_adj, mem_coe, mem_filter,
    mem_univ, true_and]
  exact ⟨fun h => h.1, fun h => ⟨h, hE _ h⟩⟩

/-! ### Modularity -/

/-- Twice the number of links inside the community `r` is the sum of the internal degrees of its
nodes. -/
theorem two_mul_card_filter_eq [Fintype V] (G : Network V) (c : V → C) (r : C) :
    2 * (G.filter fun e => e.map c = s(r, r)).card = ∑ i with c i = r, internalDegree G c i := by
  simp only [internalDegree]
  rw [← degree_map, internalLinks]
  induction G using Multiset.induction_on with
  | empty => simp
  | cons e G ih =>
    by_cases he : (e.map c).IsDiag
    · rw [Multiset.filter_cons_of_pos (p := fun e : Sym2 V => (e.map c).IsDiag) _ he, Multiset.map_cons,
        degree_cons, ← ih]
      induction e with
      | h u v =>
        have huv : c u = c v := he
        rw [Sym2.map_mk, huv, count_mk]
        by_cases hr : r = c v
        · subst hr
          rw [Multiset.filter_cons_of_pos _ (by simp [huv]), Multiset.card_cons, ite_eq_left rfl]
          ring
        · rw [Multiset.filter_cons_of_neg _ (by simp [huv, Ne.symm hr]), ite_eq_right hr]
          ring
    · rw [Multiset.filter_cons_of_neg (p := fun e : Sym2 V => (e.map c).IsDiag) _ he, ← ih,
        Multiset.filter_cons_of_neg]
      intro h
      exact he (h ▸ rfl)

/-- The modularity of a partition into equal communities, for equal degrees `k` and equal internal
degrees `a`. -/
theorem modularity_of_regular [Fintype V] [Nonempty V] [Fintype C] {G : Network V} {c : V → C}
    {k a s : ℕ} (hk : ∀ i, degree G i = k) (ha : ∀ i, internalDegree G c i = a)
    (hs : ∀ r, size c r = s) (hk0 : 0 < k) :
    modularity G c = a / k - 1 / Fintype.card C := by
  have hN : Fintype.card V = Fintype.card C * s := by
    have h := card_eq_sum_card_fiberwise (f := c) (s := univ) (t := univ) fun i _ => by simp
    rw [card_univ] at h
    exact h.trans ((sum_congr rfl fun r _ => hs r).trans (by simp))
  have hN0 : 0 < Fintype.card V := Fintype.card_pos
  have hC0 : 0 < Fintype.card C := Nat.pos_of_mul_pos_right (hN ▸ hN0)
  have hs0 : 0 < s := Nat.pos_of_mul_pos_left (hN ▸ hN0)
  have hM : 2 * G.card = Fintype.card C * s * k := by
    rw [← sum_degree, sum_congr rfl fun i _ => hk i, sum_const, card_univ, hN, smul_eq_mul]
  have hM' : (2 * G.card : ℝ) = Fintype.card C * s * k := by exact_mod_cast hM
  have hin : ∀ r, ((G.filter fun e => e.map c = s(r, r)).card : ℝ) / G.card =
      s * a / (Fintype.card C * s * k) := fun r => by
    have h := two_mul_card_filter_eq G c r
    rw [sum_congr rfl fun i _ => ha i, sum_const, smul_eq_mul] at h
    have h' : (2 * (G.filter fun e => e.map c = s(r, r)).card : ℝ) = s * a := by
      rw [← hs r]; exact_mod_cast h
    rw [← hM', ← h', mul_div_mul_left _ _ two_ne_zero]
  have hvol : ∀ r, (volume G c r : ℝ) = s * k := fun r => by
    rw [volume, sum_congr rfl fun i _ => hk i, sum_const, smul_eq_mul, ← hs r, size]
    push_cast; rfl
  rw [modularity, sum_congr rfl fun r _ => by rw [hin r, hvol r, hM'], sum_const, card_univ,
    nsmul_eq_mul]
  have h1 : (0 : ℝ) < Fintype.card C := by exact_mod_cast hC0
  have h2 : (0 : ℝ) < s := by exact_mod_cast hs0
  have h3 : (0 : ℝ) < k := by exact_mod_cast hk0
  field_simp

end Lfr
