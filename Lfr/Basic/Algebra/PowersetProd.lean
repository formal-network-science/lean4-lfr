module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

/-! # Sums over subsets of products of weights

The law of a random subset of a finite set whose elements are chosen independently: total mass,
marginals and expected values of sums. -/

@[expose] public section

namespace Finset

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
  rw [Finset.prod_eq_single a] at h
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
  rw [sum_congr rfl fun E hE => by rw [h1 E hE, mul_sum], Finset.sum_comm]
  refine sum_congr rfl fun e he => ?_
  simp only [← mul_assoc]
  rw [← sum_mul, sum_powerset_prod_ite_mem P p he]

end Finset
