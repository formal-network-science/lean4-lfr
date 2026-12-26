module

public import Lfr.Network
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Section I: the benchmark of Girvan and Newman -/

@[expose] public section

namespace Lfr

open Finset

/-! ### Independent links -/

section Independent

variable {α : Type*} [DecidableEq α]

/-- The sum over all subsets `E` of `P` of a product of weights, `p` in `E` and `q` outside. -/
theorem sum_powerset_prod_ite (P : Finset α) (p q : α → ℝ) :
    ∑ E ∈ P.powerset, ∏ e ∈ P, (if e ∈ E then p e else q e) = ∏ e ∈ P, (p e + q e) := by
  rw [prod_add]
  refine sum_congr rfl fun E hE => ?_
  rw [prod_ite, filter_mem_eq_inter, inter_eq_right.2 (mem_powerset.1 hE),
    filter_notMem_eq_sdiff]

/-- When each element `e` of `P` is chosen independently, with probability `p e`, it is chosen with
probability `p e`: the marginals of the product law. -/
theorem sum_powerset_prod_ite_mem (P : Finset α) (p : α → ℝ) {a : α} (ha : a ∈ P) :
    ∑ E ∈ P.powerset, (∏ e ∈ P, if e ∈ E then p e else 1 - p e) * (if a ∈ E then 1 else 0) =
      p a := by
  have h := sum_powerset_prod_ite P p (Function.update (fun e => 1 - p e) a 0)
  rw [prod_eq_single a] at h
  · rw [Function.update_self, add_zero] at h
    rw [← h]
    refine sum_congr rfl fun E _ => ?_
    by_cases haE : a ∈ E
    · rw [ite_eq_left haE, mul_one]
      refine prod_congr rfl fun e _ => ?_
      by_cases he : e ∈ E
      · rw [ite_eq_left he, ite_eq_left he]
      · rw [ite_eq_right he, ite_eq_right he,
          Function.update_of_ne (by rintro rfl; exact he haE)]
    · rw [ite_eq_right haE, mul_zero]
      exact (prod_eq_zero ha (by rw [ite_eq_right haE, Function.update_self])).symm
  · intro e _ hea
    rw [Function.update_of_ne hea]
    ring
  · exact fun h => absurd ha h

/-- The expected value of a sum over independently chosen elements. -/
theorem sum_powerset_prod_ite_mul_sum (P : Finset α) (p h : α → ℝ) :
    ∑ E ∈ P.powerset, (∏ e ∈ P, if e ∈ E then p e else 1 - p e) * ∑ e ∈ E, h e =
      ∑ e ∈ P, p e * h e := by
  have h1 : ∀ E ∈ P.powerset, ∑ e ∈ E, h e = ∑ e ∈ P, (if e ∈ E then 1 else 0) * h e := by
    intro E hE
    simp only [ite_mul, one_mul, zero_mul]
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.2 (mem_powerset.1 hE)]
  rw [sum_congr rfl fun E hE => by rw [h1 E hE, mul_sum], sum_comm]
  refine sum_congr rfl fun e he => ?_
  simp only [← mul_assoc]
  rw [← sum_mul, sum_powerset_prod_ite_mem P p he]

end Independent

/-! ### Graphs with planted communities -/

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

/-- The probabilities of all graphs with planted communities add up to 1. -/
theorem sum_plantedProb (c : V → C) (pin pout : ℝ) :
    ∑ E ∈ (nodePairs V).powerset, plantedProb c pin pout E = 1 := by
  simp only [plantedProb]
  rw [sum_powerset_prod_ite (nodePairs V) (fun e => if (e.map c).IsDiag then pin else pout)
    fun e => 1 - if (e.map c).IsDiag then pin else pout]
  exact prod_eq_one fun e _ => by ring

theorem plantedProb_nonneg (c : V → C) {pin pout : ℝ} (h1 : 0 ≤ pin) (h1' : pin ≤ 1)
    (h2 : 0 ≤ pout) (h2' : pout ≤ 1) (E : Finset (Sym2 V)) : 0 ≤ plantedProb c pin pout E :=
  prod_nonneg fun e _ => by split_ifs <;> linarith

theorem mem_nodePairs {e : Sym2 V} : e ∈ nodePairs V ↔ ¬ e.IsDiag := by simp [nodePairs]

omit [Fintype V] in
theorem degree_val_filter (E : Finset (Sym2 V)) (P : Sym2 V → Prop) [DecidablePred P] (i : V) :
    (degree (E.val.filter P : Network V) i : ℝ) =
      ∑ e ∈ E, if P e then (e.toMultiset.count i : ℝ) else 0 := by
  rw [← sum_filter, ← Nat.cast_sum]
  rfl

/-- The expected number of links of the node `i` with a property `P`, when each pair of nodes is
linked independently with probability `p`: the number of possible partners, weighted by `p`. -/
theorem sum_plantedProb_mul_degree (c : V → C) (pin pout : ℝ) (P : Sym2 V → Prop)
    [DecidablePred P] (i : V) :
    ∑ E ∈ (nodePairs V).powerset, plantedProb c pin pout E *
        degree (E.val.filter P : Network V) i =
      ∑ e ∈ nodePairs V, (if (e.map c).IsDiag then pin else pout) *
        if P e then (e.toMultiset.count i : ℝ) else 0 := by
  simp only [degree_val_filter, plantedProb]
  exact sum_powerset_prod_ite_mul_sum (nodePairs V)
    (fun e => if (e.map c).IsDiag then pin else pout) _

/-- The expected internal degree of a node: `pin` times the number of other nodes in its
community. -/
theorem sum_plantedProb_mul_internalDegree (c : V → C) (pin pout : ℝ) (i : V) :
    ∑ E ∈ (nodePairs V).powerset, plantedProb c pin pout E * internalDegree E.val c i =
      pin * #{j | i ≠ j ∧ c i = c j} := by
  simp only [internalDegree, internalLinks]
  rw [sum_plantedProb_mul_degree]
  have h : #{j | i ≠ j ∧ c i = c j} =
      degree ((nodePairs V).filter fun e => (e.map c).IsDiag).val i := by
    rw [degree_val fun e he => mem_nodePairs.1 (mem_filter.1 he).1]
    congr 1
    ext j
    simp [mem_nodePairs]
  rw [h, filter_val, degree_val_filter, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

/-- The expected external degree of a node: `pout` times the number of nodes in other
communities. -/
theorem sum_plantedProb_mul_externalDegree (c : V → C) (pin pout : ℝ) (i : V) :
    ∑ E ∈ (nodePairs V).powerset, plantedProb c pin pout E * externalDegree E.val c i =
      pout * #{j | c i ≠ c j} := by
  simp only [externalDegree, externalLinks]
  rw [sum_plantedProb_mul_degree]
  have h : #{j | c i ≠ c j} =
      degree ((nodePairs V).filter fun e => ¬ (e.map c).IsDiag).val i := by
    rw [degree_val fun e he => mem_nodePairs.1 (mem_filter.1 he).1]
    congr 1
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_nodePairs, Sym2.map_mk, Sym2.mk_isDiag_iff]
    exact ⟨fun h => ⟨fun h' => h (h' ▸ rfl), h⟩, fun h => h.2⟩
  rw [h, filter_val, degree_val_filter, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

/-! ### The benchmark of Girvan and Newman -/

theorem card_same_group (i : GNNode) : #{j : GNNode | i ≠ j ∧ i.1 = j.1} = 31 := by
  have h : univ.filter (fun j : GNNode => i ≠ j ∧ i.1 = j.1) =
      {i.1} ×ˢ (univ.erase i.2 : Finset (Fin 32)) := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton, mem_erase, and_true]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2.symm, fun h3 => h1 (Prod.ext h2 h3.symm)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun h3 => h2 (congrArg Prod.snd h3).symm, h1.symm⟩
  rw [h, card_product, card_singleton, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

theorem card_other_group (i : GNNode) : #{j : GNNode | i.1 ≠ j.1} = 96 := by
  have h : univ.filter (fun j : GNNode => i.1 ≠ j.1) =
      (univ.erase i.1 : Finset (Fin 4)) ×ˢ (univ : Finset (Fin 32)) := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_univ, true_and, mem_product, mem_erase, and_true]
    exact ne_comm
  rw [h, card_product, card_erase_of_mem (mem_univ _), card_univ, card_univ, Fintype.card_fin,
    Fintype.card_fin]

/-- **The benchmark of Girvan and Newman** (`gn:expected`): a node has on average `16 - kout` links
inside its group and `kout` links outside. -/
theorem gn_expected (kout : ℝ) (i : GNNode) :
    ∑ E ∈ (nodePairs GNNode).powerset, gnProb kout E * internalDegree E.val Prod.fst i
      = 16 - kout ∧
    ∑ E ∈ (nodePairs GNNode).powerset, gnProb kout E * externalDegree E.val Prod.fst i
      = kout := by
  simp only [gnProb]
  rw [sum_plantedProb_mul_internalDegree, sum_plantedProb_mul_externalDegree, card_same_group,
    card_other_group]
  constructor <;> push_cast <;> ring

/-- **More links inside than outside** (`gn:share`): on average, a node has more links inside its group
than outside if and only if `kout < 8`. -/
theorem gn_expected_lt_iff (kout : ℝ) (i : GNNode) :
    ∑ E ∈ (nodePairs GNNode).powerset, gnProb kout E * externalDegree E.val Prod.fst i <
      ∑ E ∈ (nodePairs GNNode).powerset, gnProb kout E * internalDegree E.val Prod.fst i ↔
        kout < 8 := by
  rw [(gn_expected kout i).1, (gn_expected kout i).2]
  constructor <;> intro h <;> linarith

/-- **Fluctuations** (`gn:fluctuation`): even for `kout < 8`, each node has with positive probability
more links outside its group than inside. The graph that has every link between different groups, and
no other, has positive probability. -/
theorem gn_fluctuation_pos {kout : ℝ} (h0 : 0 < kout) (h8 : kout < 8) (i : GNNode) :
    0 < ∑ E ∈ (nodePairs GNNode).powerset with
      internalDegree E.val Prod.fst i < externalDegree E.val Prod.fst i, gnProb kout E := by
  set E₀ : Finset (Sym2 GNNode) := (nodePairs GNNode).filter fun e => ¬ (e.map Prod.fst).IsDiag
    with hE₀
  have hext : ∀ e ∈ (E₀.val : Network GNNode), ¬ (e.map Prod.fst).IsDiag := by
    intro e he
    rw [mem_val, hE₀, mem_filter] at he
    exact he.2
  have hdeg : externalDegree (E₀.val : Network GNNode) Prod.fst i = 96 := by
    rw [externalDegree, externalLinks, Multiset.filter_eq_self.2 hext,
      degree_val fun e he => mem_nodePairs.1 (mem_filter.1 he).1, ← card_other_group i]
    congr 1
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_nodePairs, Sym2.map_mk,
      Sym2.mk_isDiag_iff]
    exact ⟨fun h => h.2, fun h => ⟨fun h' => h (h' ▸ rfl), h⟩⟩
  have hint : internalDegree (E₀.val : Network GNNode) Prod.fst i = 0 := by
    rw [internalDegree, internalLinks, Multiset.filter_eq_nil.2 hext, degree_zero]
  refine sum_pos' (fun E _ => plantedProb_nonneg _ (by linarith) (by linarith) (by linarith)
    (by linarith) E) ⟨E₀, ?_, ?_⟩
  · rw [mem_filter, mem_powerset]
    exact ⟨hE₀ ▸ filter_subset _ _, by rw [hdeg, hint]; exact Nat.succ_pos 95⟩
  · rw [gnProb, plantedProb]
    refine Finset.prod_pos fun e he => ?_
    by_cases hd : (e.map Prod.fst).IsDiag
    · rw [ite_eq_right (show e ∉ E₀ from fun h => hext e h hd), ite_eq_left hd]
      linarith
    · rw [ite_eq_left (by rw [hE₀, mem_filter]; exact ⟨he, hd⟩), ite_eq_right hd]
      linarith

end Lfr
