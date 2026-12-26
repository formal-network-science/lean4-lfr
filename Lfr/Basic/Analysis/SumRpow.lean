module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Finset.Nat

/-! # Finite sums of powers are logarithmically convex in the exponent -/

@[expose] public section

namespace Real

open Finset

/-- The sums `Z(a) = ∑ s ^ (-a)` over a range of positive integers are strictly logarithmically convex:
`Z(a + h) / Z(a)` increases with `a`, for `h > 0`. -/
theorem sum_Icc_rpow_mul_sum_Icc_rpow_lt {smin smax : ℕ} (h0 : 0 < smin) (hlt : smin < smax) {a b h : ℝ}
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
      have h1 : (t : ℝ) ^ (-h) < s ^ (-h) := rpow_lt_rpow_of_neg hs0 hst' (by linarith)
      have h2 : (t : ℝ) ^ (-(b - a)) < s ^ (-(b - a)) :=
        rpow_lt_rpow_of_neg hs0 hst' (by linarith)
      have h3 : (s : ℝ) ^ (-b) = s ^ (-a) * s ^ (-(b - a)) := by
        rw [← rpow_add hs0]; congr 1; ring
      have h4 : (t : ℝ) ^ (-b) = t ^ (-a) * t ^ (-(b - a)) := by
        rw [← rpow_add ht0]; congr 1; ring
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
    simp only [neg_add, rpow_add (hpos s hs), rpow_add (hpos t ht)]
    ring
  rw [sum_congr rfl fun s hs => sum_congr rfl fun t ht => hexp s hs t ht] at hsum
  simp only [sum_sub_distrib, sum_add_distrib, ← sum_mul_sum] at hsum
  linarith [mul_comm (∑ s ∈ Icc smin smax, (s : ℝ) ^ (-(b + h)))
    (∑ s ∈ Icc smin smax, (s : ℝ) ^ (-a)), mul_comm (∑ s ∈ Icc smin smax, (s : ℝ) ^ (-b))
    (∑ s ∈ Icc smin smax, (s : ℝ) ^ (-(a + h)))]

end Real
