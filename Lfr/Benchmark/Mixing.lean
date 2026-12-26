module

public import Lfr.Network

/-! # Section II: the distribution of the `μ`-values -/

@[expose] public section

namespace Lfr

open Finset

variable {V C : Type*} [DecidableEq V] [DecidableEq C]

/-- **The possible `μ`-values** (`mu:values`): those of a node of degree `k` are the `k + 1` fractions
`j / k`. -/
theorem exists_mixing_eq (G : Network V) (c : V → C) (i : V) :
    ∃ j ≤ degree G i, mixing G c i = j / degree G i :=
  ⟨_, externalDegree_le G c i, rfl⟩

/-- **The possible `μ`-values are clearly separated** (`mu:separated`): two different `μ`-values of a
node of degree `k`, in two networks or for two partitions, are at least `1 / k` apart. -/
theorem one_div_le_abs_mixing_sub {G H : Network V} {c c' : V → C} {i : V}
    (h : degree H i = degree G i) (hne : mixing G c i ≠ mixing H c' i) :
    1 / (degree G i : ℝ) ≤ |mixing G c i - mixing H c' i| := by
  rw [mixing, mixing, h] at *
  have h0 : (0 : ℝ) ≤ degree G i := Nat.cast_nonneg _
  rw [← sub_div, abs_div, abs_of_nonneg h0]
  refine div_le_div_of_nonneg_right ?_ h0
  have hne' : (externalDegree G c i : ℤ) - externalDegree H c' i ≠ 0 := fun h' => hne <| by
    rw [sub_eq_zero] at h'
    rw [show (externalDegree G c i : ℝ) = externalDegree H c' i by exact_mod_cast h']
  exact_mod_cast Int.one_le_abs hne'

theorem mixing_nonneg (G : Network V) (c : V → C) (i : V) : 0 ≤ mixing G c i := by
  unfold mixing; positivity

theorem mixing_le_one (G : Network V) (c : V → C) (i : V) : mixing G c i ≤ 1 :=
  div_le_one_of_le₀ (by exact_mod_cast externalDegree_le G c i) (Nat.cast_nonneg _)

/-- **When the distribution of the `μ`-values is a `δ`-function** (`mu:delta`): a common value `μ` of all
nodes is a fraction `j / g` with the greatest common divisor `g` of the degrees. The paper says that
the distribution cannot be a `δ`-function; it can, for these values (`mu:delta-occurs`). -/
theorem exists_eq_div_gcd [Fintype V] [Nonempty V] {G : Network V} {c : V → C} {μ : ℝ}
    (hG : ∀ i, 0 < degree G i) (h : ∀ i, mixing G c i = μ) :
    ∃ j ≤ univ.gcd (degree G), μ = j / univ.gcd (degree G) := by
  obtain ⟨i⟩ := ‹Nonempty V›
  set g := univ.gcd (degree G) with hg
  have hg0 : 0 < g := Nat.pos_of_ne_zero fun h0 =>
    (hG i).ne' (Finset.gcd_eq_zero_iff.1 h0 i (mem_univ i))
  set q : ℚ := externalDegree G c i / degree G i with hq
  have hqμ : (q : ℝ) = μ := by rw [← h i, mixing, hq]; push_cast; rfl
  -- the denominator of `μ` divides every degree
  have hdvd : ∀ j, q.den ∣ degree G j := by
    intro j
    have hj := externalDegree_eq_mixing_mul G c j
    rw [h j, ← hqμ] at hj
    have hj' : (externalDegree G c j : ℚ) = q * degree G j := by exact_mod_cast hj
    have h2 : (q.den : ℤ) * externalDegree G c j = q.num * degree G j := by
      have h3 : (q.den : ℚ) * externalDegree G c j = q.num * degree G j := by
        rw [hj', ← mul_assoc, mul_comm (q.den : ℚ) q, Rat.mul_den_eq_num]
      exact_mod_cast h3
    have h4 : (q.den : ℤ) ∣ q.num * degree G j := ⟨_, h2.symm⟩
    have h5 : IsCoprime (q.den : ℤ) q.num := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
      exact q.reduced
    exact_mod_cast h5.dvd_of_dvd_mul_left h4
  obtain ⟨m, hm⟩ : q.den ∣ g := Finset.dvd_gcd fun j _ => hdvd j
  have hq0 : 0 ≤ q := by positivity
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg0
  have hval : μ * g = (q.num.toNat * m : ℕ) := by
    have h1 : (q.num.toNat : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_nonneg.2 hq0)
    have h2 : (q.num.toNat : ℚ) = q.num := by exact_mod_cast h1
    have h3 : q * g = (q.num.toNat * m : ℕ) := by
      rw [hm]
      push_cast
      rw [h2, ← mul_assoc, Rat.mul_den_eq_num]
    rw [← hqμ]
    exact_mod_cast h3
  refine ⟨q.num.toNat * m, ?_, (eq_div_iff hgR.ne').2 hval⟩
  have h1 : μ * g ≤ 1 * g := mul_le_mul_of_nonneg_right (h i ▸ mixing_le_one G c i) hgR.le
  rw [hval, one_mul] at h1
  exact_mod_cast h1

/-- **The distribution of the `μ`-values can be a `δ`-function** (`mu:delta-occurs`): in the cycle on four
nodes, split into two pairs of neighbors, every node has the `μ`-value `1/2`. -/
theorem exists_forall_mixing_eq : ∃ (G : Network (Fin 4)) (c : Fin 4 → Fin 2), IsSimple G ∧
    (∀ i, degree G i = 2) ∧ (∀ r, size c r = 2) ∧ ∀ i, mixing G c i = 1 / 2 := by
  refine ⟨{s(0, 1), s(1, 2), s(2, 3), s(3, 0)}, ![0, 0, 1, 1], ⟨by decide, by decide⟩, by decide,
    by decide, fun i => ?_⟩
  have h1 : ∀ i : Fin 4, degree {s(0, 1), s(1, 2), s(2, 3), s(3, 0)} i = 2 := by decide
  have h2 : ∀ i : Fin 4, externalDegree {s(0, 1), s(1, 2), s(2, 3), s(3, 0)}
      (![0, 0, 1, 1] : Fin 4 → Fin 2) i = 1 := by decide
  rw [mixing, h1, h2]
  norm_num

end Lfr
