module

public import Lfr.Network
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Section II, step 3: the sizes of the communities -/

@[expose] public section

namespace Lfr

open Finset

/-- **The sum of the sizes** (`step3:sum`): sizes between `smin` and `smax` with sum `N` exist if and
only if, for some number `n` of communities, `N` lies between `n * smin` and `n * smax`. -/
theorem exists_sizes_iff {smin smax N : ℕ} :
    (∃ (m : ℕ) (s : Fin m → ℕ), (∀ r, smin ≤ s r ∧ s r ≤ smax) ∧ ∑ r, s r = N) ↔
      ∃ n, n * smin ≤ N ∧ N ≤ n * smax := by
  constructor
  · rintro ⟨m, s, h, rfl⟩
    refine ⟨m, ?_, ?_⟩
    · simpa using card_nsmul_le_sum univ s smin fun r _ => (h r).1
    · simpa using sum_le_card_nsmul univ s smax fun r _ => (h r).2
  · rintro ⟨n, h1, h2⟩
    refine ⟨n, ?_⟩
    induction n generalizing N with
    | zero => exact ⟨Fin.elim0, fun r => r.elim0, by simp at h2 ⊢; omega⟩
    | succ n ih =>
      rw [Nat.succ_mul] at h1 h2
      have hle : smin ≤ smax := by
        by_contra hlt
        have := Nat.mul_le_mul_left n (Nat.le_of_lt (not_le.1 hlt))
        omega
      have hn := Nat.mul_le_mul_left n hle
      obtain ⟨x, hx1, hx2, hx3, hx4⟩ : ∃ x, smin ≤ x ∧ x ≤ smax ∧ x ≤ N ∧
          n * smin ≤ N - x ∧ N - x ≤ n * smax := by
        by_cases h : N - smin ≤ n * smax
        · exact ⟨smin, le_rfl, hle, by omega, by omega, h⟩
        · exact ⟨N - n * smax, by omega, by omega, by omega, by omega, by omega⟩
      obtain ⟨s, hs, hsum⟩ := ih hx4.1 hx4.2
      refine ⟨Fin.cons x s, fun r => ?_, ?_⟩
      · refine Fin.cases ⟨hx1, hx2⟩ (fun r => ?_) r
        simpa using hs r
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, hsum]
        omega

/-- **The constraints on the sizes, when a community has the maximal size** (`step3:included`): it
can include every node, whatever its internal degree. -/
theorem IsDraw.lt_size {V C : Type*} [Fintype V] [Fintype C] {kmin kmax smin smax : ℕ} {k : V → ℕ}
    {s : C → ℕ} (h : IsDraw kmin kmax smin smax k s) {r : C} (hr : s r = smax) (i : V) {d : ℕ}
    (hd : d ≤ k i) : d < s r := by
  have := (h.degree_mem i).2
  have := h.kmax_lt_smax
  omega

/-- **The constraints on the sizes, in general** (`step3:not-ensured`): with `smax` only the largest
size that can be drawn, some node may fit in no community. In a star, all sizes can be the smallest
possible, 2, while the degree of the center is so large that its internal degree `(1 - μ) k` is at
least 2. -/
theorem not_ensured {μ : ℝ} (hμ : μ < 1) :
    ∃ (N m kmin kmax smin smax : ℕ) (G : Network (Fin N)) (s : Fin m → ℕ), IsSimple G ∧
      IsDraw kmin kmax smin smax (degree G) s ∧ ∃ i, ∀ r, (s r : ℝ) ≤ (1 - μ) * degree G i := by
  obtain ⟨K, hK⟩ := exists_nat_ge (2 / (1 - μ))
  have h1 : 0 < 1 - μ := by linarith
  have hK0 : 0 < K := by
    have : (0 : ℝ) < K := lt_of_lt_of_le (by positivity) hK
    exact_mod_cast this
  -- the star with `2 K + 1` leaves
  set E : Finset (Sym2 (Fin (2 * K + 1 + 1))) :=
    univ.image fun j : Fin (2 * K + 1) => s(0, j.succ) with hE
  have hdiag : ∀ e ∈ E, ¬ e.IsDiag := by
    intro e he
    obtain ⟨j, -, rfl⟩ := mem_image.1 he
    exact (Fin.succ_ne_zero j).symm
  have hdeg0 : degree (E.val : Network _) 0 = 2 * K + 1 := by
    rw [degree_val hdiag]
    refine Eq.trans (congrArg card (?_ : _ = univ.map (Fin.succEmb _)))
      ((card_map _).trans (card_fin (2 * K + 1)))
    ext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [hE, Fin.succ_ne_zero]
    · simp [hE]
  have hdeg : ∀ j : Fin (2 * K + 1), degree (E.val : Network _) j.succ = 1 := by
    intro j
    rw [degree_val hdiag, card_eq_one]
    refine ⟨0, ?_⟩
    ext l
    refine Fin.cases ?_ (fun l => ?_) l
    · simp [hE, Sym2.eq_swap]
    · simp [hE, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]
  refine ⟨2 * K + 1 + 1, K + 1, 1, 2 * K + 1, 2, 2 * K + 2, E.val, fun _ => 2,
    ⟨hdiag, E.nodup⟩, ⟨one_pos, fun i => ?_, ?_, fun _ => ⟨le_rfl, by omega⟩, ?_, by omega,
      by omega⟩, 0, fun _ => ?_⟩
  · refine Fin.cases ?_ (fun j => ?_) i
    · rw [hdeg0]; omega
    · rw [hdeg]; omega
  · rw [sum_degree]; exact even_two_mul _
  · simp; ring
  · rw [div_le_iff₀ h1] at hK
    rw [hdeg0]
    push_cast
    nlinarith

/-- **The exponent of the sizes** (`beta:similar`): the paper says that the communities are more
similar to each other in size for larger `β`. In the sense proved here, the sizes concentrate at the
minimal one: the probability that a community has at most `x` nodes grows with `β`, for every `x`
below the maximal size. -/
theorem sum_rpow_div_lt {smin smax x : ℕ} (h0 : 0 < smin) (hx : smin ≤ x) (hx' : x < smax)
    {β β' : ℝ} (hβ : β < β') :
    (∑ s ∈ Icc smin x, (s : ℝ) ^ (-β)) / ∑ s ∈ Icc smin smax, (s : ℝ) ^ (-β) <
      (∑ s ∈ Icc smin x, (s : ℝ) ^ (-β')) / ∑ s ∈ Icc smin smax, (s : ℝ) ^ (-β') := by
  have hpos : ∀ (γ : ℝ), ∀ s ∈ Icc smin smax, 0 < (s : ℝ) ^ (-γ) := fun γ s hs =>
    Real.rpow_pos_of_pos (by exact_mod_cast h0.trans_le (mem_Icc.1 hs).1) _
  have hsplit : ∀ γ : ℝ, ∑ s ∈ Icc smin smax, (s : ℝ) ^ (-γ) =
      ∑ s ∈ Icc smin x, (s : ℝ) ^ (-γ) + ∑ s ∈ Ioc x smax, (s : ℝ) ^ (-γ) := fun γ => by
    rw [← sum_union (disjoint_left.2 fun a h1 h2 => by
      rw [mem_Icc] at h1; rw [mem_Ioc] at h2; omega)]
    congr 1
    ext a
    simp only [mem_union, mem_Icc, mem_Ioc]
    omega
  have hne : (Icc smin smax).Nonempty := ⟨smin, mem_Icc.2 ⟨le_rfl, by omega⟩⟩
  rw [div_lt_div_iff₀ (sum_pos (hpos β) hne) (sum_pos (hpos β') hne), hsplit, hsplit, mul_add,
    mul_add, mul_comm (∑ s ∈ Icc smin x, (s : ℝ) ^ (-β')) (∑ s ∈ Icc smin x, (s : ℝ) ^ (-β)),
    add_lt_add_iff_left, sum_mul_sum, sum_mul_sum]
  refine sum_lt_sum_of_nonempty ⟨x, mem_Icc.2 ⟨hx, le_rfl⟩⟩ fun s hs =>
    sum_lt_sum_of_nonempty ⟨smax, mem_Ioc.2 ⟨hx', le_rfl⟩⟩ fun t ht => ?_
  have hs0 : (0 : ℝ) < s := by exact_mod_cast h0.trans_le (mem_Icc.1 hs).1
  have hst : (s : ℝ) < t := by
    exact_mod_cast (mem_Icc.1 hs).2.trans_lt (mem_Ioc.1 ht).1
  have ht0 := hs0.trans hst
  have h2 : (s : ℝ) ^ (β' - β) < (t : ℝ) ^ (β' - β) :=
    Real.rpow_lt_rpow hs0.le hst (by linarith)
  have h3 : (s : ℝ) ^ (-β) = s ^ (-β') * s ^ (β' - β) := by
    rw [← Real.rpow_add hs0]; congr 1; ring
  have h4 : (t : ℝ) ^ (-β) = t ^ (-β') * t ^ (β' - β) := by
    rw [← Real.rpow_add ht0]; congr 1; ring
  rw [h3, h4]
  have h5 : 0 < (s : ℝ) ^ (-β') * (t : ℝ) ^ (-β') := by positivity
  nlinarith

end Lfr
