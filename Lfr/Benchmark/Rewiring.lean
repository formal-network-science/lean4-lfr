module

public import Lfr.Benchmark.Degrees
public import Lfr.External.Fosdick2018.Basic

/-! # Section II, step 5: the rewiring -/

@[expose] public section

namespace Lfr

open Finset Relation

variable {V C : Type*} [DecidableEq V] [DecidableEq C]

/-! ### Rewiring steps -/

/-- **A rewiring step keeps the degrees of all nodes** (`step5:degrees`). -/
theorem IsRewiring.degree_eq {G H : Network V} (h : IsRewiring G H) (i : V) :
    degree H i = degree G i := Fosdick2018.IsSwap.degree_eq h i

theorem degree_eq_of_reflTransGen {G H : Network V} (h : ReflTransGen IsRewiring G H) (i : V) :
    degree H i = degree G i := by
  induction h with
  | refl => rfl
  | tail _ h ih => rw [h.degree_eq, ih]

/-- **What the rewiring can reach** (`step5:reaches`): every network with the same degrees, whatever
its split between internal and external degrees. The paper gives no argument; this one is the
connectivity of the space of loopy multigraphs under double edge swaps (Fosdick et al. 2018). -/
theorem reflTransGen_isRewiring [Fintype V] {G H : Network V}
    (h : ∀ i, degree H i = degree G i) : ReflTransGen IsRewiring G H :=
  External.Fosdick2018.swaps_connect h

/-- **What the rewiring can reach through simple graphs** (`step5:reaches-simple`): every simple graph
with the same degrees. -/
theorem reflTransGen_isRewiring_simple [Fintype V] {G H : Network V} (hG : IsSimple G)
    (hH : IsSimple H) (h : ∀ i, degree H i = degree G i) :
    ReflTransGen (fun G' H' => IsRewiring G' H' ∧ IsSimple H') G H :=
  ReflTransGen.mono (fun _ _ h => ⟨h.1, isSimple_iff.2 h.2⟩) _ _ <|
    External.Fosdick2018.swaps_connect_simple (isSimple_iff.1 hG) (isSimple_iff.1 hH) h

/-! ### The splits that networks can have -/

/-- A sequence of external degrees between communities is realized without links inside a community,
if its sum is even and no term exceeds the sum of the others: join stubs of the two communities
with the most stubs left. -/
theorem exists_loopless [Fintype C] (f : C → ℕ) (heven : Even (∑ r, f r))
    (hle : ∀ r, f r ≤ ∑ t ∈ univ.erase r, f t) :
    ∃ H : Network C, (∀ e ∈ H, ¬ e.IsDiag) ∧ ∀ r, degree H r = f r := by
  obtain ⟨n, hn⟩ := heven
  induction n generalizing f with
  | zero =>
    refine ⟨0, by simp, fun r => ?_⟩
    have := single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_univ r)
    simp only [degree_zero]
    omega
  | succ n ih =>
    have hsum : ∀ r, f r + ∑ t ∈ univ.erase r, f t = n + 1 + (n + 1) := fun r => by
      rw [add_sum_erase _ _ (mem_univ r), hn]
    have hne : (univ : Finset C).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      rw [h, sum_empty] at hn
      omega
    obtain ⟨a, -, ha⟩ := exists_max_image univ f hne
    have hne' : (univ.erase a : Finset C).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      have h1 := hsum a
      have h2 := hle a
      rw [h, sum_empty] at h1 h2
      omega
    obtain ⟨b, hb, hbmax⟩ := exists_max_image (univ.erase a) f hne'
    have hba : b ≠ a := ne_of_mem_erase hb
    have hb0 : 0 < f b := by
      by_contra h0
      have h2 : ∑ t ∈ univ.erase a, f t = 0 := sum_eq_zero fun t ht => by
        have := hbmax t ht
        omega
      have h1 := hsum a
      have h3 := hle a
      omega
    have ha0 : 0 < f a := hb0.trans_le (ha b (mem_univ b))
    set g : C → ℕ := fun t => f t - ((if t = a then 1 else 0) + if t = b then 1 else 0) with hg
    have hfg : ∀ t, f t = g t + ((if t = a then 1 else 0) + if t = b then 1 else 0) := by
      intro t
      simp only [hg]
      by_cases h1 : t = a
      · subst h1; simp [hba.symm]; omega
      · by_cases h2 : t = b
        · subst h2; simp [h1]; omega
        · simp [h1, h2]
    have hsumg : ∑ t, g t = n + n := by
      have h1 : ∑ t, f t = ∑ t, g t + 2 := by
        rw [sum_congr rfl fun t _ => hfg t, sum_add_distrib, sum_add_distrib]
        simp
      omega
    have hleg : ∀ t, g t ≤ ∑ u ∈ univ.erase t, g u := by
      intro t
      have h1 : g t + ∑ u ∈ univ.erase t, g u = n + n := by
        rw [add_sum_erase _ _ (mem_univ t), hsumg]
      have h2 := hsum t
      have h3 := hle t
      have h4 := hfg t
      by_cases hta : t = a
      · rw [ite_eq_left hta] at h4; omega
      · by_cases htb : t = b
        · rw [ite_eq_left htb] at h4; omega
        · rw [ite_eq_right hta, ite_eq_right htb] at h4
          have h5 := hbmax t (mem_erase.2 ⟨hta, mem_univ t⟩)
          have h6 := ha b (mem_univ b)
          have h7 : f a + f b + f t ≤ ∑ u, f u := by
            have : ({a, b, t} : Finset C) ⊆ univ := subset_univ _
            have h8 := sum_le_sum_of_subset (f := f) this
            rwa [sum_insert (by simp [hba.symm, Ne.symm hta]),
              sum_insert (by simp [Ne.symm htb]), sum_singleton, ← add_assoc] at h8
          omega
    obtain ⟨H, hH, hdeg⟩ := ih g hleg hsumg
    refine ⟨s(a, b) ::ₘ H, ?_, fun t => ?_⟩
    · intro e he
      rcases Multiset.mem_cons.1 he with rfl | he
      · exact fun h => hba.symm h
      · exact hH e he
    · rw [degree_cons, hdeg, count_mk, hfg t, add_comm]

/-- A network between communities lifts to the nodes: the ends of its links at `r` are distributed
over the nodes of `r` as `e` prescribes. -/
theorem exists_lift [Fintype V] (c : V → C) (e : V → ℕ) (H : Network C)
    (h : ∀ r, degree H r = ∑ i with c i = r, e i) :
    ∃ G : Network V, G.map (Sym2.map c) = H ∧ ∀ i, degree G i = e i := by
  obtain ⟨E, hE, hmap⟩ := Fosdick2018.exists_matching_map (fun a : Stub e => c a.1) H univ
    fun r => by
      rw [card_filter, Fintype.sum_sigma, ← degree_eq, h, sum_filter]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : c i = r <;> simp [hi]
  refine ⟨joinStubs E, ?_, degree_joinStubs fun a => (hE a).trans (by simp)⟩
  rw [← hmap, joinStubs, Multiset.map_map]
  refine Multiset.map_congr rfl fun x _ => ?_
  rw [Function.comp_apply, Sym2.map_map]
  rfl

theorem externalDegree_eq_zero {G : Network V} {c : V → C} (h : ∀ e ∈ G, (e.map c).IsDiag) (i : V) :
    externalDegree G c i = 0 := by
  rw [externalDegree, externalLinks, Multiset.filter_eq_nil.2, degree_zero]
  exact fun e he hne => hne (h e he)

theorem externalDegree_eq_degree {G : Network V} {c : V → C} (h : ∀ e ∈ G, ¬ (e.map c).IsDiag)
    (i : V) : externalDegree G c i = degree G i := by
  rw [externalDegree, externalLinks, Multiset.filter_eq_self.2]
  exact h

/-- **Splits that the rewiring can produce** (`step5:splits`): external degrees `e` can be reached from
`G`, by a network without self-loops, if `e` is at most the degree at each node, the internal degrees
have an even sum in each community and none exceeds the sum of the others, and no community has more
than half of the external link ends. -/
theorem exists_reflTransGen_externalDegree [Fintype V] [Fintype C] (G : Network V) (c : V → C)
    (e : V → ℕ) (hle : ∀ i, e i ≤ degree G i)
    (heven : ∀ r, Even (∑ i with c i = r, (degree G i - e i)))
    (hself : ∀ i, degree G i - e i ≤ ∑ j ∈ (univ.filter fun j => c j = c i).erase i,
      (degree G j - e j))
    (hhalf : ∀ r, ∑ i with c i = r, e i ≤ ∑ i with c i ≠ r, e i) :
    ∃ H, ReflTransGen IsRewiring G H ∧ (∀ x ∈ H, ¬ x.IsDiag) ∧ ∀ i, externalDegree H c i = e i := by
  have hfib : ∀ g : V → ℕ, ∑ r, ∑ i with c i = r, g i = ∑ i, g i := fun g =>
    sum_fiberwise univ c g
  have hevenE : Even (∑ r, ∑ i with c i = r, e i) := by
    have h1 : ∑ i, e i + ∑ i, (degree G i - e i) = 2 * G.card := by
      rw [← sum_add_distrib, ← sum_degree G]
      exact sum_congr rfl fun i _ => Nat.add_sub_cancel' (hle i)
    have h2 : Even (∑ i, (degree G i - e i)) := by
      rw [← hfib]; exact even_sum _ fun r _ => heven r
    rw [hfib]
    obtain ⟨x, hx⟩ := h2
    exact ⟨G.card - x, by omega⟩
  -- the links between the communities
  obtain ⟨H₁, hH₁, hd₁⟩ := exists_loopless (fun r => ∑ i with c i = r, e i) hevenE fun r => by
    refine (hhalf r).trans (le_of_eq ?_)
    have h1 := add_sum_erase univ (fun r => ∑ i with c i = r, e i) (mem_univ r)
    have h2 := sum_filter_add_sum_filter_not univ (fun i => c i = r) e
    have h3 := hfib e
    simp only [ne_eq]
    omega
  obtain ⟨G₁, hG₁, hdeg₁⟩ := exists_lift c e H₁ hd₁
  have hext : ∀ x ∈ G₁, ¬ (x.map c).IsDiag := fun x hx =>
    hH₁ _ (hG₁ ▸ Multiset.mem_map_of_mem _ hx)
  -- the links inside the communities
  have hin : ∀ r, ∃ K : Network V, (∀ x ∈ K, ¬ x.IsDiag) ∧
      ∀ i, degree K i = if c i = r then degree G i - e i else 0 := fun r => by
    refine exists_loopless _ (by rw [← sum_filter]; exact heven r) fun i => ?_
    by_cases hi : c i = r
    · subst hi
      rw [ite_eq_left rfl, ← sum_filter, filter_erase]
      exact hself i
    · rw [ite_eq_right hi]; exact Nat.zero_le _
  choose K hK hdegK using hin
  have hint : ∀ x ∈ ∑ r, K r, (x.map c).IsDiag := by
    intro x hx
    obtain ⟨r, -, hr⟩ := Multiset.mem_sum.1 hx
    induction x with
    | h i j =>
      obtain ⟨h1, h2⟩ := degree_pos_of_mem hr
      rw [hdegK] at h1 h2
      have hi : c i = r := by by_contra h; simp [h] at h1
      have hj : c j = r := by by_contra h; simp [h] at h2
      exact hi.trans hj.symm
  refine ⟨G₁ + ∑ r, K r, reflTransGen_isRewiring fun i => ?_, fun x hx => ?_, fun i => ?_⟩
  · rw [degree_add, hdeg₁, degree_sum]
    simp only [hdegK, sum_ite_eq, mem_univ, ite_true]
    exact Nat.add_sub_cancel' (hle i)
  · rcases Multiset.mem_add.1 hx with hx | hx
    · exact fun h => hext x hx h.map
    · obtain ⟨r, -, hr⟩ := Multiset.mem_sum.1 hx
      exact hK r x hr
  · have h1 := externalDegree_eq_degree hext i
    have h2 := externalDegree_eq_zero hint i
    rw [externalDegree, externalLinks] at h1 h2 ⊢
    rw [Multiset.filter_add, degree_add, h1, h2, hdeg₁, add_zero]

/-! ### The approximation of the desired share -/

/-- Real numbers in a sum can be rounded such that the sum is rounded down. -/
theorem exists_round (x : V → ℝ) (hx : ∀ i, 0 ≤ x i) (S : Finset V) :
    ∃ e : V → ℕ, (∀ i ∈ S, |(e i : ℝ) - x i| < 1) ∧ ∑ i ∈ S, e i = ⌊∑ i ∈ S, x i⌋₊ := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a S ha ih =>
    obtain ⟨e, he, hsum⟩ := ih
    set X := ∑ i ∈ S, x i with hX
    have hX0 : 0 ≤ X := sum_nonneg fun i _ => hx i
    have hmono : ⌊X⌋₊ ≤ ⌊x a + X⌋₊ := Nat.floor_mono (by linarith [hx a])
    refine ⟨Function.update e a (⌊x a + X⌋₊ - ⌊X⌋₊), fun i hi => ?_, ?_⟩
    · rcases mem_insert.1 hi with rfl | hi
      · rw [Function.update_self, Nat.cast_sub hmono, abs_lt]
        have h1 := Nat.floor_le hX0
        have h2 := Nat.lt_floor_add_one X
        have h3 := Nat.floor_le (add_nonneg (hx i) hX0)
        have h4 := Nat.lt_floor_add_one (x i + X)
        constructor <;> linarith
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hi ha)]
        exact he i hi
    · have h1 : ∀ i ∈ S, Function.update e a (⌊x a + X⌋₊ - ⌊X⌋₊) i = e i := fun i hi =>
        Function.update_of_ne (ne_of_mem_of_not_mem hi ha) _ _
      rw [sum_insert ha, sum_insert ha, Function.update_self, sum_congr rfl h1, hsum, ← hX]
      omega

/-- The shares `μ k_i` of the nodes of a community can be rounded to integers such that the remaining
internal degrees have an even sum, with an error of at most 1 at each node and in the sum. -/
theorem exists_round_even (k : V → ℕ) (hk : ∀ i, 0 < k i) {μ : ℝ} (h0 : 0 < μ) (h1 : μ < 1)
    (S : Finset V) : ∃ e : V → ℕ, (∀ i ∈ S, |(e i : ℝ) - μ * k i| ≤ 1 ∧ e i ≤ k i) ∧
      |∑ i ∈ S, (e i : ℝ) - μ * ∑ i ∈ S, (k i : ℝ)| ≤ 1 ∧ Even (∑ i ∈ S, (k i - e i)) := by
  have hk' : ∀ i, (1 : ℝ) ≤ k i := fun i => by exact_mod_cast hk i
  obtain ⟨e, he, hsum⟩ := exists_round (fun i => μ * k i) (fun i => by positivity) S
  have hle : ∀ i ∈ S, e i ≤ k i := fun i hi => by
    have h2 := (abs_lt.1 (he i hi)).2
    have h3 : (e i : ℝ) < k i + 1 := by nlinarith [hk' i]
    exact Nat.lt_add_one_iff.1 (by exact_mod_cast h3)
  set X := ∑ i ∈ S, μ * (k i : ℝ) with hX
  have hX' : μ * ∑ i ∈ S, (k i : ℝ) = X := by rw [hX, mul_sum]
  have hX0 : 0 ≤ X := sum_nonneg fun i _ => by positivity
  have hsum' : ∑ i ∈ S, (e i : ℝ) = (⌊X⌋₊ : ℝ) := by exact_mod_cast hsum
  have hf1 := Nat.floor_le hX0
  have hf2 := Nat.lt_floor_add_one X
  by_cases hev : Even (∑ i ∈ S, (k i - e i))
  · refine ⟨e, fun i hi => ⟨(he i hi).le, hle i hi⟩, ?_, hev⟩
    rw [hX', hsum', abs_le]
    constructor <;> linarith
  · -- one node that is not rounded up gets one more external link
    obtain ⟨a, ha, hax⟩ : ∃ a ∈ S, (e a : ℝ) ≤ μ * k a := by
      by_contra! h
      have hS : S.Nonempty := by
        by_contra h'
        rw [not_nonempty_iff_eq_empty] at h'
        exact hev (by simp [h'])
      have := sum_lt_sum_of_nonempty hS h
      rw [hsum', ← hX] at this
      linarith
    have hak : e a < k a := by
      have : (e a : ℝ) < k a := by nlinarith [hk' a]
      exact_mod_cast this
    have hupd : ∀ i ∈ S.erase a, Function.update e a (e a + 1) i = e i := fun i hi =>
      Function.update_of_ne (ne_of_mem_erase hi) _ _
    refine ⟨Function.update e a (e a + 1), fun i hi => ?_, ?_, ?_⟩
    · by_cases hia : i = a
      · subst hia
        rw [Function.update_self]
        have := abs_lt.1 (he i hi)
        refine ⟨?_, hak⟩
        push_cast
        rw [abs_le]
        constructor <;> linarith
      · rw [Function.update_of_ne hia]
        exact ⟨(he i hi).le, hle i hi⟩
    · rw [hX', ← add_sum_erase _ _ ha, sum_congr rfl fun i hi => by rw [hupd i hi],
        Function.update_self]
      have h5 := add_sum_erase S (fun i => (e i : ℝ)) ha
      push_cast
      rw [abs_le]
      constructor <;> linarith
    · rw [← add_sum_erase _ _ ha, sum_congr rfl fun i hi => by rw [hupd i hi],
        Function.update_self]
      rw [← add_sum_erase _ _ ha] at hev
      rw [Nat.even_iff] at hev ⊢
      omega

/-- **The approximation of the desired share** (`step5:approximation`): rewiring steps lead to a
network without self-loops in which the `μ`-value of every node of degree `k` is within `1 / k` of
`μ`, under two conditions. Each internal degree `(1 - μ) k` is at least 2, and at least 2 less than
the size of the community, which strengthens the constraint of step 4 that the size exceeds the
internal degree; this makes self-loops unnecessary. No community has about half of the external link
ends; `hc` can hold only for at least three communities, and without such a condition the claim is
false (`step5:not-ensured`). -/
theorem exists_mixing_sub_le [Fintype V] [Fintype C] (G : Network V) (c : V → C) {μ : ℝ}
    (h0 : 0 < μ) (h1 : μ < 1) (hd : ∀ i, 2 ≤ (1 - μ) * degree G i)
    (hs : ∀ i, (1 - μ) * degree G i + 2 ≤ size c (c i))
    (hc : ∀ r, 2 * (μ * volume G c r) + Fintype.card C ≤ μ * ∑ i, (degree G i : ℝ)) :
    ∃ H, ReflTransGen IsRewiring G H ∧ (∀ e ∈ H, ¬ e.IsDiag) ∧
      ∀ i, |mixing H c i - μ| ≤ 1 / degree G i := by
  have hG : ∀ i, 0 < degree G i := fun i => by
    by_contra h
    have := hd i
    rw [Nat.eq_zero_of_not_pos h] at this
    norm_num at this
  choose e he hsum heven using fun r =>
    exists_round_even (degree G) hG h0 h1 (univ.filter fun i => c i = r)
  have hmem : ∀ i, i ∈ univ.filter fun j => c j = c i := fun i => by simp
  have hcongr : ∀ {M : Type _} [AddCommMonoid M] (φ : V → ℕ → M) (r : C),
      ∑ i with c i = r, φ i (e (c i) i) = ∑ i with c i = r, φ i (e r i) := fun φ r =>
    sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]
  have hcast : ∀ i, ((degree G i - e (c i) i : ℕ) : ℝ) = degree G i - e (c i) i := fun i =>
    Nat.cast_sub (he (c i) i (hmem i)).2
  obtain ⟨H, hGH, hloop, hH⟩ := exists_reflTransGen_externalDegree G c (fun i => e (c i) i)
    (fun i => (he (c i) i (hmem i)).2)
    (fun r => by rw [hcongr (fun i x => degree G i - x) r]; exact heven r)
    (fun i => by
      -- the other nodes of the community have an internal degree of at least 1
      have h2 : #((univ.filter fun j => c j = c i).erase i) ≤
          ∑ j ∈ (univ.filter fun j => c j = c i).erase i, (degree G j - e (c j) j) := by
        rw [card_eq_sum_ones]
        refine sum_le_sum fun j _ => ?_
        have h3 := (abs_le.1 (he (c j) j (hmem j)).1).2
        have h4 := hd j
        have h5 : (1 : ℝ) ≤ ((degree G j - e (c j) j : ℕ) : ℝ) := by rw [hcast]; linarith
        exact_mod_cast h5
      refine le_trans ?_ h2
      rw [card_erase_of_mem (hmem i)]
      have h3 := (abs_le.1 (he (c i) i (hmem i)).1).1
      have h4 : ((degree G i - e (c i) i : ℕ) : ℝ) + 1 ≤ size c (c i) := by
        rw [hcast]; linarith [hs i]
      have h5 : degree G i - e (c i) i + 1 ≤ size c (c i) := by exact_mod_cast h4
      exact Nat.le_sub_of_add_le h5)
    (fun r => by
      have hvol : ∀ t, ∑ i with c i = t, (degree G i : ℝ) = volume G c t := fun t => by
        rw [volume]; push_cast; rfl
      have hE : ∀ t, |((∑ i with c i = t, e (c i) i : ℕ) : ℝ) - μ * volume G c t| ≤ 1 := fun t => by
        rw [hcongr (fun _ x => x) t, ← hvol]
        push_cast
        exact hsum t
      have hsplit : ∑ i with c i ≠ r, e (c i) i =
          ∑ t ∈ univ.erase r, ∑ i with c i = t, e (c i) i := by
        have h2 := sum_filter_add_sum_filter_not univ (fun i => c i = r) fun i => e (c i) i
        have h3 := sum_fiberwise univ c fun i => e (c i) i
        have h4 := add_sum_erase univ (fun t => ∑ i with c i = t, e (c i) i) (mem_univ r)
        simp only [ne_eq]
        omega
      have hvolsum : ∑ i, (degree G i : ℝ) =
          volume G c r + ∑ t ∈ univ.erase r, (volume G c t : ℝ) := by
        rw [add_sum_erase _ (fun t => (volume G c t : ℝ)) (mem_univ r), ← sum_fiberwise univ c]
        exact sum_congr rfl fun t _ => hvol t
      have hlow : ∑ t ∈ univ.erase r, (μ * volume G c t - 1) ≤
          ((∑ i with c i ≠ r, e (c i) i : ℕ) : ℝ) := by
        rw [hsplit]
        push_cast
        refine sum_le_sum fun t _ => ?_
        have := (abs_le.1 (hE t)).1
        push_cast at this
        linarith
      rw [sum_sub_distrib, ← mul_sum, sum_const, card_erase_of_mem (mem_univ r), card_univ,
        nsmul_eq_mul, mul_one, Nat.cast_sub (Fintype.card_pos_iff.2 ⟨r⟩)] at hlow
      have hup := (abs_le.1 (hE r)).2
      have hr := hc r
      rw [hvolsum] at hr
      push_cast at hlow
      have : ((∑ i with c i = r, e (c i) i : ℕ) : ℝ) ≤ ((∑ i with c i ≠ r, e (c i) i : ℕ) : ℝ) := by
        push_cast at hup ⊢
        nlinarith
      exact_mod_cast this)
  refine ⟨H, hGH, hloop, fun i => ?_⟩
  have hk : (0 : ℝ) < degree G i := by exact_mod_cast hG i
  rw [mixing, hH, degree_eq_of_reflTransGen hGH, div_sub' hk.ne', abs_div, abs_of_pos hk]
  refine div_le_div_of_nonneg_right ?_ hk.le
  rw [mul_comm]
  exact (he (c i) i (hmem i)).1

/-- **An obstruction to the desired share** (`step5:two-communities`): between two communities the
external link ends pair up, so the `μ`-values cannot all be near `μ` when the volumes differ. An
error of at most `δ` at every node forces `μ (K₂ - K₁) ≤ δ (K₁ + K₂)`. -/
theorem mul_volume_sub_le [Fintype V] {G : Network V} {c : V → C} {r t : C} (hrt : r ≠ t)
    (hc : ∀ i, c i = r ∨ c i = t) {μ δ : ℝ} (h : ∀ i, |mixing G c i - μ| ≤ δ) :
    μ * (volume G c t - volume G c r) ≤ δ * (volume G c r + volume G c t) := by
  have hne : univ.filter (fun i => c i ≠ t) = univ.filter fun i => c i = r := by
    ext i
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨(hc i).resolve_right, fun h h' => hrt (h ▸ h')⟩
  have h1 := sum_externalDegree_le G c t
  rw [hne] at h1
  have h2 : ((∑ i with c i = t, externalDegree G c i : ℕ) : ℝ) ≤
      (∑ i with c i = r, externalDegree G c i : ℕ) := by exact_mod_cast h1
  push_cast at h2
  have h3 : (μ - δ) * volume G c t ≤ ∑ i with c i = t, (externalDegree G c i : ℝ) := by
    rw [volume]
    push_cast
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [externalDegree_eq_mixing_mul]
    exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.1 (h i)).1]) (Nat.cast_nonneg _)
  have h4 : ∑ i with c i = r, (externalDegree G c i : ℝ) ≤ (μ + δ) * volume G c r := by
    rw [volume]
    push_cast
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [externalDegree_eq_mixing_mul]
    exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.1 (h i)).2]) (Nat.cast_nonneg _)
  linarith

/-- **The good approximation is not ensured** (`step5:not-ensured`): for degrees `2n` and communities
of sizes `2n + 1` and `3 (2n + 1)`, which satisfy the constraints, every network has a node whose
`μ`-value is off by at least `μ / 2`. -/
theorem approximation_not_ensured {n : ℕ} (hn : 0 < n) :
    ∃ (k : Fin (4 * (2 * n + 1)) → ℕ) (s : Fin 2 → ℕ),
      IsDraw (2 * n) (2 * n) (2 * n + 1) (3 * (2 * n + 1)) k s ∧
      ∀ (G : Network (Fin (4 * (2 * n + 1)))) (c : Fin (4 * (2 * n + 1)) → Fin 2),
        (∀ i, degree G i = k i) → (∀ r, size c r = s r) →
        ∀ μ : ℝ, ∃ i, μ / 2 ≤ |mixing G c i - μ| := by
  refine ⟨fun _ => 2 * n, ![2 * n + 1, 3 * (2 * n + 1)], ?_, ?_⟩
  · refine ⟨by omega, fun _ => ⟨le_rfl, le_rfl⟩, ?_, ?_, ?_, by omega, by omega⟩
    · rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      exact ((even_two_mul n)).mul_left _
    · intro r
      fin_cases r <;> simp
    · simp [Fin.sum_univ_two]
      ring
  · intro G c hk hs μ
    by_contra! h
    have hvol : ∀ r, (volume G c r : ℝ) = 2 * n * size c r := fun r => by
      rw [volume, sum_congr rfl fun i _ => hk i, sum_const, size, smul_eq_mul]
      push_cast
      ring
    -- a common bound for the errors that is less than `μ / 2`
    obtain ⟨a, -, ha⟩ := exists_max_image univ (fun i => |mixing G c i - μ|)
      ⟨(⟨0, by omega⟩ : Fin (4 * (2 * n + 1))), mem_univ _⟩
    have hb := mul_volume_sub_le (G := G) (c := c) (r := 0) (t := 1) (by decide)
      (fun i => by have := (c i).isLt; omega) (μ := μ) (δ := |mixing G c a - μ|)
      fun i => ha i (mem_univ i)
    rw [hvol, hvol, hs, hs] at hb
    have ha' := h a
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hb
    push_cast at hb
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hpos : (0 : ℝ) < 2 * n * (2 * n + 1) := by positivity
    have : μ * 2 * (2 * n * (2 * n + 1)) ≤ |mixing G c a - μ| * 4 * (2 * n * (2 * n + 1)) := by
      nlinarith
    have := le_of_mul_le_mul_right this hpos
    linarith

end Lfr
