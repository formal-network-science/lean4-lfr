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

/-! ### The exponent of the sizes -/

/-- The sums `Z(a) = ∑ s ^ (-a)` over a range of positive integers are strictly logarithmically convex:
`Z(a + h) / Z(a)` increases with `a`, for `h > 0`. -/
theorem sum_rpow_mul_sum_rpow_lt {smin smax : ℕ} (h0 : 0 < smin) (hlt : smin < smax) {a b h : ℝ}
    (hab : a < b) (hh : 0 < h) :
    (∑ s ∈ Icc smin smax, (s : ℝ) ^ (-(a + h))) * ∑ s ∈ Icc smin smax, (s : ℝ) ^ (-b) <
      (∑ s ∈ Icc smin smax, (s : ℝ) ^ (-a)) * ∑ s ∈ Icc smin smax, (s : ℝ) ^ (-(b + h)) := by
  have hpos : ∀ s ∈ Icc smin smax, (0 : ℝ) < s := fun s hs => by
    exact_mod_cast h0.trans_le (mem_Icc.1 hs).1
  -- twice the difference is a sum of products of two differences of the same sign
  have key : ∀ s ∈ Icc smin smax, ∀ t ∈ Icc smin smax, s ≠ t →
      0 < ((s : ℝ) ^ (-a) * t ^ (-b) - t ^ (-a) * s ^ (-b)) * ((t : ℝ) ^ (-h) - s ^ (-h)) := by
    have hlt' : ∀ s ∈ Icc smin smax, ∀ t ∈ Icc smin smax, s < t →
        0 < ((s : ℝ) ^ (-a) * t ^ (-b) - t ^ (-a) * s ^ (-b)) * ((t : ℝ) ^ (-h) - s ^ (-h)) := by
      intro s hs t ht hst
      have hs0 := hpos s hs
      have ht0 := hpos t ht
      have hst' : (s : ℝ) < t := by exact_mod_cast hst
      have h1 : (t : ℝ) ^ (-h) < s ^ (-h) := Real.rpow_lt_rpow_of_neg hs0 hst' (by linarith)
      have h2 : (t : ℝ) ^ (-(b - a)) < s ^ (-(b - a)) :=
        Real.rpow_lt_rpow_of_neg hs0 hst' (by linarith)
      have h3 : (s : ℝ) ^ (-b) = s ^ (-a) * s ^ (-(b - a)) := by
        rw [← Real.rpow_add hs0]; congr 1; ring
      have h4 : (t : ℝ) ^ (-b) = t ^ (-a) * t ^ (-(b - a)) := by
        rw [← Real.rpow_add ht0]; congr 1; ring
      have h5 : 0 < (s : ℝ) ^ (-a) * t ^ (-a) := by positivity
      refine mul_pos_of_neg_of_neg ?_ (by linarith)
      rw [h3, h4]
      nlinarith
    intro s hs t ht hst
    rcases lt_or_gt_of_ne hst with h | h
    · exact hlt' s hs t ht h
    · have := hlt' t ht s hs h
      nlinarith
  have hsum : 0 < ∑ s ∈ Icc smin smax, ∑ t ∈ Icc smin smax,
      ((s : ℝ) ^ (-a) * t ^ (-b) - t ^ (-a) * s ^ (-b)) * ((t : ℝ) ^ (-h) - s ^ (-h)) := by
    have hnn : ∀ s ∈ Icc smin smax, ∀ t ∈ Icc smin smax, 0 ≤
        ((s : ℝ) ^ (-a) * t ^ (-b) - t ^ (-a) * s ^ (-b)) * ((t : ℝ) ^ (-h) - s ^ (-h)) := by
      intro s hs t ht
      rcases eq_or_ne s t with rfl | hst
      · simp
      · exact (key s hs t ht hst).le
    have h1 : smin ∈ Icc smin smax := mem_Icc.2 ⟨le_rfl, hlt.le⟩
    have h2 : smax ∈ Icc smin smax := mem_Icc.2 ⟨hlt.le, le_rfl⟩
    exact sum_pos' (fun s hs => sum_nonneg fun t ht => hnn s hs t ht)
      ⟨smin, h1, sum_pos' (fun t ht => hnn smin h1 t ht) ⟨smax, h2, key smin h1 smax h2 hlt.ne⟩⟩
  have hexp : ∀ s ∈ Icc smin smax, ∀ t ∈ Icc smin smax,
      ((s : ℝ) ^ (-a) * t ^ (-b) - t ^ (-a) * s ^ (-b)) * ((t : ℝ) ^ (-h) - s ^ (-h)) =
        (s : ℝ) ^ (-a) * t ^ (-(b + h)) + s ^ (-(b + h)) * t ^ (-a) -
          (s ^ (-(a + h)) * t ^ (-b) + s ^ (-b) * t ^ (-(a + h))) := by
    intro s hs t ht
    simp only [neg_add, Real.rpow_add (hpos s hs), Real.rpow_add (hpos t ht)]
    ring
  rw [sum_congr rfl fun s hs => sum_congr rfl fun t ht => hexp s hs t ht] at hsum
  simp only [sum_sub_distrib, sum_add_distrib, ← sum_mul_sum] at hsum
  linarith [mul_comm (∑ s ∈ Icc smin smax, (s : ℝ) ^ (-(b + h)))
    (∑ s ∈ Icc smin smax, (s : ℝ) ^ (-a)), mul_comm (∑ s ∈ Icc smin smax, (s : ℝ) ^ (-b))
    (∑ s ∈ Icc smin smax, (s : ℝ) ^ (-(a + h)))]

/-- **The exponent of the sizes** (`beta:similar`): the communities are more similar to each other in
size for larger `β`, in the sense that two sizes drawn independently from the power law are equal
with a larger probability. The paper does not say how it measures similarity. -/
theorem sum_rpow_div_sq_lt {smin smax : ℕ} (h0 : 0 < smin) (hlt : smin < smax) {β β' : ℝ}
    (hβ : 0 ≤ β) (hββ' : β < β') :
    (∑ s ∈ Icc smin smax, ((s : ℝ) ^ (-β)) ^ 2) / (∑ s ∈ Icc smin smax, (s : ℝ) ^ (-β)) ^ 2 <
      (∑ s ∈ Icc smin smax, ((s : ℝ) ^ (-β')) ^ 2) /
        (∑ s ∈ Icc smin smax, (s : ℝ) ^ (-β')) ^ 2 := by
  set Z : ℝ → ℝ := fun a => ∑ s ∈ Icc smin smax, (s : ℝ) ^ (-a) with hZ
  have hs : ∀ s ∈ Icc smin smax, (0 : ℝ) < s := fun s hs => by
    exact_mod_cast h0.trans_le (mem_Icc.1 hs).1
  have hpos : ∀ a, 0 < Z a := fun a => sum_pos (fun s h => Real.rpow_pos_of_pos (hs s h) _)
    ⟨smin, mem_Icc.2 ⟨le_rfl, hlt.le⟩⟩
  have hsq : ∀ a, ∑ s ∈ Icc smin smax, ((s : ℝ) ^ (-a)) ^ 2 = Z (2 * a) := fun a =>
    sum_congr rfl fun s h => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hs s h).le]
      congr 1
      push_cast
      ring
  rw [hsq, hsq]
  change Z (2 * β) / Z β ^ 2 < Z (2 * β') / Z β' ^ 2
  have hh : 0 < β' - β := by linarith
  -- the ratios `Z(a + h) / Z(a)` at `β`, `2 β` and `2 β + h`, where `h = β' - β`
  have h1 : Z β' * Z (2 * β) ≤ Z β * Z (2 * β + (β' - β)) := by
    rcases hβ.eq_or_lt with rfl | hβ0
    · simp [mul_comm]
    · have := sum_rpow_mul_sum_rpow_lt h0 hlt (a := β) (b := 2 * β) (by linarith) hh
      rw [add_sub_cancel] at this
      exact this.le
  have h2 : Z (2 * β + (β' - β)) * Z (2 * β + (β' - β)) < Z (2 * β) * Z (2 * β') := by
    have := sum_rpow_mul_sum_rpow_lt h0 hlt (a := 2 * β) (b := 2 * β + (β' - β)) (by linarith) hh
    rwa [show 2 * β + (β' - β) + (β' - β) = 2 * β' by ring] at this
  rw [div_lt_div_iff₀ (pow_pos (hpos _) 2) (pow_pos (hpos _) 2)]
  have h3 : (Z β' * Z (2 * β)) ^ 2 ≤ (Z β * Z (2 * β + (β' - β))) ^ 2 :=
    pow_le_pow_left₀ (mul_pos (hpos _) (hpos _)).le h1 2
  have h4 : 0 < Z (2 * β) := hpos _
  have h5 : 0 < Z β ^ 2 := pow_pos (hpos _) 2
  have h6 : Z (2 * β) * (Z (2 * β) * Z β' ^ 2) < Z (2 * β) * (Z (2 * β') * Z β ^ 2) := by
    nlinarith
  exact lt_of_mul_lt_mul_left h6 h4.le

end Lfr
