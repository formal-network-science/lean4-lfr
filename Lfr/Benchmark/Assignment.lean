module

public import Lfr.Benchmark.Sizes
public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Section II, step 4: the assignment of the nodes to the communities -/

@[expose] public section

namespace Lfr

open Filter Finset Topology

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
variable {s : C → ℕ} {d : V → ℕ} {R : Rule V C} {x₀ : Placement V C}

/-! ### The procedure as a finite chain -/

omit [Fintype C] [DecidableEq V] in
theorem mem_members {x : Placement V C} {r : C} {i : V} : i ∈ members x r ↔ x i = some r := by
  simp [members]

omit [Fintype C] [DecidableEq V] [DecidableEq C] in
theorem mem_homeless {x : Placement V C} {i : V} : i ∈ homeless x ↔ x i = none := by
  simp [homeless]

omit [DecidableEq V] in
/-- The uniform choice among the homeless nodes is a rule. -/
noncomputable instance : Inhabited (Rule V C) where
  default :=
    { pick := fun _ x i => if x i = none then (#(homeless x) : ℝ)⁻¹ else 0
      nonneg := fun _ x i => by split_ifs <;> positivity
      sum_eq_one := fun _ x hx => by
        have h : (#(homeless x) : ℝ) ≠ 0 := by
          rw [Nat.cast_ne_zero, Ne, card_eq_zero]; exact hx
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        exact mul_inv_cancel₀ h
      eq_zero := fun _ x i hi => ite_eq_right hi }

omit [Fintype C] in
theorem placeProb_nonneg (x : Placement V C) (i : V) (r : C) (y : Placement V C) :
    0 ≤ placeProb s d x i r y := by
  unfold placeProb
  split_ifs
  on_goal 3 => exact div_nonneg (sum_nonneg fun _ _ => by split_ifs <;> norm_num) (Nat.cast_nonneg _)
  all_goals norm_num

theorem sum_placeProb (x : Placement V C) (i : V) (r : C) :
    ∑ y, placeProb s d x i r y = 1 := by
  unfold placeProb
  by_cases h1 : d i < s r
  · by_cases h2 : #(members x r) < s r
    · simp [h1, h2]
    · simp only [ite_eq_left h1, ite_eq_right h2]
      rw [← sum_div, sum_comm]
      have h3 : (#(members x r) : ℝ) ≠ 0 := by
        rw [Nat.cast_ne_zero]; omega
      simp [h3]
  · simp [h1]

theorem stepProb_nonneg (n : ℕ) (x y : Placement V C) : 0 ≤ stepProb s d R n x y := by
  unfold stepProb
  split_ifs
  · exact zero_le_one
  · exact le_rfl
  · exact sum_nonneg fun i _ => mul_nonneg (R.nonneg n x i)
      (div_nonneg (sum_nonneg fun r _ => placeProb_nonneg x i r y) (Nat.cast_nonneg _))

/-- The rows of the chain are probability distributions. -/
theorem sum_stepProb [Nonempty C] (n : ℕ) (x : Placement V C) :
    ∑ y, stepProb s d R n x y = 1 := by
  unfold stepProb
  by_cases h : homeless x = ∅
  · simp [h]
  · simp only [ite_eq_right h]
    rw [sum_comm]
    rw [sum_congr rfl fun i _ => by
      rw [← mul_sum, ← sum_div, sum_comm, sum_congr rfl fun r _ => sum_placeProb x i r, sum_const,
        card_univ, nsmul_eq_mul, mul_one, div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero),
        mul_one]]
    exact R.sum_eq_one n x h

theorem runProb_nonneg (n : ℕ) (y : Placement V C) : 0 ≤ runProb s d R x₀ n y := by
  induction n generalizing y with
  | zero => unfold runProb; split_ifs <;> norm_num
  | succ n ih => exact sum_nonneg fun x _ => mul_nonneg (ih x) (stepProb_nonneg n x y)

theorem sum_runProb [Nonempty C] (n : ℕ) : ∑ y, runProb s d R x₀ n y = 1 := by
  induction n with
  | zero => simp [runProb]
  | succ n ih =>
    simp only [runProb]
    rw [sum_comm, sum_congr rfl fun x _ => by rw [← mul_sum, sum_stepProb, mul_one], ih]

theorem stopProb_le_one [Nonempty C] (n : ℕ) : stopProb s d R x₀ n ≤ 1 := by
  rw [← sum_runProb (s := s) (d := d) (R := R) (x₀ := x₀) n]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => runProb_nonneg n x

/-- The probability that the procedure, in the state `x` after `n` steps, has stopped `m` steps
later. -/
noncomputable def hitProb (s : C → ℕ) (d : V → ℕ) (R : Rule V C) : ℕ → ℕ → Placement V C → ℝ
  | 0, _, x => if homeless x = ∅ then 1 else 0
  | m + 1, n, x => ∑ y, stepProb s d R n x y * hitProb s d R m (n + 1) y

theorem stopProb_add (n m : ℕ) :
    stopProb s d R x₀ (n + m) = ∑ x, runProb s d R x₀ n x * hitProb s d R m n x := by
  induction m generalizing n with
  | zero => simp [stopProb, hitProb, sum_filter]
  | succ m ih =>
    rw [← add_assoc, add_right_comm, ih]
    simp only [runProb, hitProb, sum_mul, mul_sum]
    rw [sum_comm]
    simp only [mul_assoc]

theorem hitProb_nonneg (m n : ℕ) (x : Placement V C) : 0 ≤ hitProb s d R m n x := by
  induction m generalizing n x with
  | zero => unfold hitProb; split_ifs <;> norm_num
  | succ m ih => exact sum_nonneg fun y _ => mul_nonneg (stepProb_nonneg n x y) (ih _ y)

theorem hitProb_of_homeless_eq_empty (m n : ℕ) {x : Placement V C} (hx : homeless x = ∅) :
    hitProb s d R m n x = 1 := by
  induction m generalizing n with
  | zero => simp [hitProb, hx]
  | succ m ih => simp [hitProb, stepProb, hx, ih]

/-! ### Convergence -/

/-- From any state, a homeless node `i` that is placed in its community under an admissible assignment
`σ` raises the number of nodes that agree with `σ`, with probability at least `1 / N`. -/
theorem one_div_le_sum_placeProb {σ : V → C} (hσ : IsAdmissible s d σ) (x : Placement V C) {i : V}
    (hi : x i = none) : (1 : ℝ) / Fintype.card V ≤
      ∑ y with #{j | x j = some (σ j)} < #{j | y j = some (σ j)}, placeProb s d x i (σ i) y := by
  have hN : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
  -- a state that agrees with `σ` where `x` does, and at `i`
  have key : ∀ y : Placement V C, y i = some (σ i) →
      (∀ j, x j = some (σ j) → y j = some (σ j)) →
      #{j | x j = some (σ j)} < #{j | y j = some (σ j)} := by
    intro y hy h
    refine card_lt_card ⟨fun j hj => ?_, fun hsub => ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hj ⊢
      exact h j hj
    · have := hsub (mem_filter.2 ⟨mem_univ i, hy⟩)
      simp [hi] at this
  by_cases hfull : #(members x (σ i)) < s (σ i)
  · refine le_trans ?_ (single_le_sum (fun y _ => placeProb_nonneg x i (σ i) y)
      (mem_filter.2 ⟨mem_univ (Function.update x i (some (σ i))), key _ (by simp) fun j hj => ?_⟩))
    · rw [placeProb, ite_eq_left (hσ.2 i), ite_eq_left hfull, ite_eq_left rfl]
      exact div_le_one_of_le₀ hN (by linarith)
    · rw [Function.update_of_ne (by rintro rfl; simp [hi] at hj)]
      exact hj
  · -- some member of the complete community does not belong there under `σ`
    obtain ⟨j, hj, hji⟩ : ∃ j ∈ members x (σ i), σ j ≠ σ i := by
      by_contra! h
      have h1 : members x (σ i) ⊆ (univ.filter fun j => σ j = σ i).erase i := fun j hj =>
        mem_erase.2 ⟨by rintro rfl; simp [mem_members, hi] at hj, by simp [h j hj]⟩
      have h2 := card_le_card h1
      rw [card_erase_of_mem (by simp)] at h2
      have h3 : #{j | σ j = σ i} = s (σ i) := hσ.1 (σ i)
      have h4 := hσ.2 i
      omega
    have hxj := mem_members.1 hj
    refine le_trans ?_ (single_le_sum (fun y _ => placeProb_nonneg x i (σ i) y)
      (mem_filter.2 ⟨mem_univ (Function.update (Function.update x j none) i (some (σ i))),
        key _ (by simp) fun l hl => ?_⟩))
    · rw [placeProb, ite_eq_left (hσ.2 i), ite_eq_right hfull]
      have hpos : (0 : ℝ) < #(members x (σ i)) := by exact_mod_cast card_pos.2 ⟨j, hj⟩
      refine (one_div_le_one_div_of_le hpos (by exact_mod_cast card_le_univ _)).trans ?_
      refine div_le_div_of_nonneg_right ?_ hpos.le
      refine le_trans ?_ (single_le_sum (fun l _ => by split_ifs <;> norm_num) hj)
      rw [ite_eq_left rfl]
    · rw [Function.update_of_ne (by rintro rfl; simp [hi] at hl), Function.update_of_ne]
      · exact hl
      · rintro rfl
        rw [hxj, Option.some_inj] at hl
        exact hji hl.symm

/-- From any state that is not final, a step raises the number of nodes that agree with an admissible
assignment `σ` with probability at least `1 / (N |C|)`. -/
theorem le_sum_stepProb {σ : V → C} (hσ : IsAdmissible s d σ) (n : ℕ) {x : Placement V C}
    (hx : homeless x ≠ ∅) : (1 : ℝ) / (Fintype.card V * Fintype.card C) ≤
      ∑ y with #{j | x j = some (σ j)} < #{j | y j = some (σ j)}, stepProb s d R n x y := by
  simp only [stepProb, ite_eq_right hx]
  rw [sum_comm]
  refine le_trans (b := ∑ i, R.pick n x i * (1 / (Fintype.card V * Fintype.card C)))
    (by rw [← sum_mul, R.sum_eq_one n x hx, one_mul]) ?_
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sum]
  by_cases hi : x i = none
  · refine mul_le_mul_of_nonneg_left ?_ (R.nonneg n x i)
    rw [← sum_div, sum_comm, ← div_div]
    refine div_le_div_of_nonneg_right ((one_div_le_sum_placeProb hσ x hi).trans ?_)
      (Nat.cast_nonneg _)
    generalize univ.filter (fun y : Placement V C =>
      #{j | x j = some (σ j)} < #{j | y j = some (σ j)}) = S
    exact single_le_sum (f := fun r => ∑ y ∈ S, placeProb s d x i r y)
      (fun r _ => sum_nonneg fun y _ => placeProb_nonneg x i r y) (mem_univ (σ i))
  · rw [R.eq_zero n x i hi, zero_mul, zero_mul]

theorem pow_le_hitProb {σ : V → C} (hσ : IsAdmissible s d σ) (m n : ℕ) (x : Placement V C)
    (hx : Fintype.card V ≤ #{j | x j = some (σ j)} + m) :
    ((1 : ℝ) / (Fintype.card V * Fintype.card C)) ^ m ≤ hitProb s d R m n x := by
  set p : ℝ := 1 / (Fintype.card V * Fintype.card C) with hp
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    rw [hp, ← Nat.cast_mul, one_div]
    exact Nat.cast_inv_le_one _
  induction m generalizing n x with
  | zero =>
    have h : homeless x = ∅ := by
      rw [homeless, filter_eq_empty_iff]
      intro i _ hi
      have h1 : univ.filter (fun j => x j = some (σ j)) = univ :=
        (card_eq_iff_eq_univ _).1 (le_antisymm (card_le_univ _) hx)
      have h2 : x i = some (σ i) := (filter_eq_self.1 h1) i (mem_univ i)
      rw [hi] at h2
      cases h2
    rw [hitProb_of_homeless_eq_empty 0 n h, pow_zero]
  | succ m ih =>
    by_cases h : homeless x = ∅
    · rw [hitProb_of_homeless_eq_empty _ n h]
      exact pow_le_one₀ hp0 hp1
    · rw [hitProb, pow_succ', ← sum_filter_add_sum_filter_not univ
        fun y : Placement V C => #{j | x j = some (σ j)} < #{j | y j = some (σ j)}]
      refine le_add_of_le_of_nonneg ?_ (sum_nonneg fun y _ =>
        mul_nonneg (stepProb_nonneg n x y) (hitProb_nonneg _ _ y))
      refine (mul_le_mul_of_nonneg_right (le_sum_stepProb (R := R) hσ n h)
        (pow_nonneg hp0 m)).trans ?_
      rw [sum_mul]
      refine sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (ih _ y ?_) (stepProb_nonneg n x y)
      have := (mem_filter.1 hy).2
      omega

/-- **Convergence** (`step4:stops`): if some assignment satisfies the constraints, the procedure stops
with probability 1. The probability that it has not stopped after `n` steps decays geometrically,
uniformly in the starting state and in the rule. The paper only observes that the convergence is
fast; from any state, `N` steps in a row lead to the admissible assignment with a probability bounded
below. -/
theorem exists_one_sub_le_stopProb (h : ∃ c, IsAdmissible s d c) :
    ∃ A ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ (R : Rule V C) (x₀ : Placement V C) (n : ℕ), 1 - A * ρ ^ n ≤ stopProb s d R x₀ n := by
  obtain ⟨σ, hσ⟩ := h
  rcases isEmpty_or_nonempty V with hV | hV
  · refine ⟨0, 0, le_rfl, one_pos, fun R x₀ n => ?_⟩
    have h : ∀ x : Placement V C, homeless x = ∅ := fun x => eq_empty_of_isEmpty _
    have h1 := stopProb_add (s := s) (d := d) (R := R) (x₀ := x₀) 0 n
    simp only [zero_add, hitProb_of_homeless_eq_empty _ _ (h _), mul_one] at h1
    rw [h1]
    simp [runProb, Subsingleton.elim _ x₀]
  have : Nonempty C := hV.map σ
  set N := Fintype.card V with hN
  have hN0 : 0 < N := Fintype.card_pos
  set q : ℝ := ((1 : ℝ) / (Fintype.card V * Fintype.card C)) ^ N with hq
  have hC0 : 0 < Fintype.card C := Fintype.card_pos
  have hq0 : 0 < q := by
    have : (0 : ℝ) < Fintype.card V := by exact_mod_cast hN0
    positivity
  have hq1 : q ≤ 1 := by
    refine pow_le_one₀ (by positivity) ?_
    rw [← Nat.cast_mul, one_div]
    exact Nat.cast_inv_le_one _
  -- `N` steps reduce the probability of not having stopped by a factor
  have hstep : ∀ (R : Rule V C) (x₀ : Placement V C) (n : ℕ),
      1 - stopProb s d R x₀ (n + N) ≤ (1 - q / 2) * (1 - stopProb s d R x₀ n) := by
    intro R x₀ n
    have h1 : stopProb s d R x₀ n + q * (1 - stopProb s d R x₀ n) ≤ stopProb s d R x₀ (n + N) := by
      have h2 := sum_filter_add_sum_filter_not univ (fun x : Placement V C => homeless x = ∅)
        (runProb s d R x₀ n)
      rw [sum_runProb] at h2
      have h3 : 1 - stopProb s d R x₀ n =
          ∑ x : Placement V C with ¬ homeless x = ∅, runProb s d R x₀ n x := by
        rw [stopProb]; linarith
      rw [h3, stopProb_add, ← sum_filter_add_sum_filter_not univ
        (fun x : Placement V C => homeless x = ∅)]
      refine add_le_add (le_of_eq ?_) ?_
      · exact sum_congr rfl fun x hx => by
          rw [hitProb_of_homeless_eq_empty _ _ (mem_filter.1 hx).2, mul_one]
      · rw [mul_sum]
        refine sum_le_sum fun x _ => ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (pow_le_hitProb hσ N n x (Nat.le_add_left _ _))
          (runProb_nonneg n x)
    have h4 := stopProb_le_one (s := s) (d := d) (R := R) (x₀ := x₀) n
    nlinarith
  set θ : ℝ := 1 - q / 2 with hθ
  have hθ0 : 0 < θ := by linarith
  have hθ1 : θ < 1 := by linarith
  have hiter : ∀ (R : Rule V C) (x₀ : Placement V C) (n m : ℕ),
      1 - stopProb s d R x₀ (n + N * m) ≤ θ ^ m := by
    intro R x₀ n m
    induction m with
    | zero =>
      have : 0 ≤ stopProb s d R x₀ n := sum_nonneg fun x _ => runProb_nonneg n x
      simpa using this
    | succ m ih =>
      rw [mul_add, mul_one, ← add_assoc, pow_succ']
      exact (hstep R x₀ _).trans (mul_le_mul_of_nonneg_left ih hθ0.le)
  refine ⟨θ⁻¹, θ ^ ((N : ℝ)⁻¹), by positivity, Real.rpow_lt_one hθ0.le hθ1 (by positivity),
    fun R x₀ n => ?_⟩
  have hρ : (θ ^ ((N : ℝ)⁻¹)) ^ N = θ := Real.rpow_inv_natCast_pow hθ0.le hN0.ne'
  have h1 := hiter R x₀ (n % N) (n / N)
  rw [Nat.mod_add_div] at h1
  have h2 : θ ^ (n / N + 1) ≤ (θ ^ ((N : ℝ)⁻¹)) ^ n := by
    rw [← hρ, ← pow_mul, hρ]
    refine pow_le_pow_of_le_one (by positivity) (Real.rpow_le_one hθ0.le hθ1.le (by positivity)) ?_
    have := Nat.lt_div_mul_add (a := n) hN0
    rw [mul_add, mul_one, mul_comm]
    omega
  have h3 : θ ^ (n / N) = θ⁻¹ * θ ^ (n / N + 1) := by
    rw [pow_succ']; field_simp
  have h4 : θ⁻¹ * θ ^ (n / N + 1) ≤ θ⁻¹ * (θ ^ ((N : ℝ)⁻¹)) ^ n :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  linarith

/-! ### The final state -/

omit [Fintype C] in
theorem eq_or_of_placeProb_ne_zero {x y : Placement V C} {i : V} {r : C}
    (h : placeProb s d x i r y ≠ 0) : y = x ∨ d i < s r ∧
      (#(members x r) < s r ∧ y = Function.update x i (some r) ∨
        ∃ j ∈ members x r, y = Function.update (Function.update x j none) i (some r)) := by
  unfold placeProb at h
  by_cases h1 : d i < s r
  · by_cases h2 : #(members x r) < s r
    · rw [ite_eq_left h1, ite_eq_left h2] at h
      exact Or.inr ⟨h1, Or.inl ⟨h2, by by_contra h3; exact h (ite_eq_right h3)⟩⟩
    · rw [ite_eq_left h1, ite_eq_right h2] at h
      refine Or.inr ⟨h1, Or.inr ?_⟩
      by_contra! h3
      exact h (by rw [sum_eq_zero fun j hj => ite_eq_right (h3 j hj), zero_div])
  · rw [ite_eq_right h1] at h
    exact Or.inl (by by_contra h3; exact h (ite_eq_right h3))

/-- The states that the procedure reaches: no community has more nodes than its size, and each node
is in a community of size larger than its internal degree. -/
theorem valid_of_runProb_ne_zero {n : ℕ} {x : Placement V C}
    (hx : runProb s d R (fun _ => none) n x ≠ 0) :
    (∀ r, #(members x r) ≤ s r) ∧ ∀ i r, x i = some r → d i < s r := by
  induction n generalizing x with
  | zero =>
    obtain rfl : x = fun _ => none := by by_contra h; exact hx (ite_eq_right h)
    simp [members]
  | succ n ih =>
    obtain ⟨w, -, hw⟩ := exists_ne_zero_of_sum_ne_zero hx
    obtain ⟨hcard, hfit⟩ := ih (left_ne_zero_of_mul hw)
    have hstep := right_ne_zero_of_mul hw
    unfold stepProb at hstep
    by_cases hh : homeless w = ∅
    · rw [ite_eq_left hh] at hstep
      obtain rfl : x = w := by by_contra h; exact hstep (ite_eq_right h)
      exact ⟨hcard, hfit⟩
    rw [ite_eq_right hh] at hstep
    obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero hstep
    have hwi : w i = none := by
      by_contra h
      exact left_ne_zero_of_mul hi (R.eq_zero n w i h)
    obtain ⟨r, -, hr⟩ := exists_ne_zero_of_sum_ne_zero
      (fun h => right_ne_zero_of_mul hi (by rw [h, zero_div]))
    rcases eq_or_of_placeProb_ne_zero hr with rfl | ⟨hir, ⟨hlt, rfl⟩ | ⟨j, hj, rfl⟩⟩
    · exact ⟨hcard, hfit⟩
    · constructor
      · intro t
        by_cases ht : t = r
        · subst ht
          have : members (Function.update w i (some t)) t ⊆ insert i (members w t) := by
            intro l hl
            by_cases hli : l = i
            · exact mem_insert.2 (Or.inl hli)
            · rw [mem_members, Function.update_of_ne hli] at hl
              exact mem_insert_of_mem (mem_members.2 hl)
          exact (card_le_card this).trans ((card_insert_le _ _).trans hlt)
        · refine (card_le_card fun l hl => ?_).trans (hcard t)
          rw [mem_members] at hl ⊢
          by_cases hli : l = i
          · subst hli
            rw [Function.update_self, Option.some_inj] at hl
            exact absurd hl.symm ht
          · rwa [Function.update_of_ne hli] at hl
      · intro l t hl
        by_cases hli : l = i
        · subst hli
          rw [Function.update_self, Option.some_inj] at hl
          exact hl ▸ hir
        · rw [Function.update_of_ne hli] at hl
          exact hfit l t hl
    · constructor
      · intro t
        by_cases ht : t = r
        · subst ht
          have : members (Function.update (Function.update w j none) i (some t)) t ⊆
              insert i ((members w t).erase j) := by
            intro l hl
            by_cases hli : l = i
            · exact mem_insert.2 (Or.inl hli)
            · rw [mem_members, Function.update_of_ne hli] at hl
              by_cases hlj : l = j
              · subst hlj; simp at hl
              · rw [Function.update_of_ne hlj] at hl
                exact mem_insert_of_mem (mem_erase.2 ⟨hlj, mem_members.2 hl⟩)
          have h1 := (card_le_card this).trans (card_insert_le _ _)
          rw [card_erase_of_mem hj, Nat.sub_add_cancel (card_pos.2 ⟨j, hj⟩)] at h1
          exact h1.trans (hcard t)
        · refine (card_le_card fun l hl => ?_).trans (hcard t)
          rw [mem_members] at hl ⊢
          by_cases hli : l = i
          · subst hli
            rw [Function.update_self, Option.some_inj] at hl
            exact absurd hl.symm ht
          · rw [Function.update_of_ne hli] at hl
            by_cases hlj : l = j
            · subst hlj; simp at hl
            · rwa [Function.update_of_ne hlj] at hl
      · intro l t hl
        by_cases hli : l = i
        · subst hli
          rw [Function.update_self, Option.some_inj] at hl
          exact hl ▸ hir
        · rw [Function.update_of_ne hli] at hl
          by_cases hlj : l = j
          · subst hlj; simp at hl
          · rw [Function.update_of_ne hlj] at hl
            exact hfit l t hl

/-- **The result of the assignment** (`step4:result`): when the procedure, started with all nodes
homeless, stops, every node is in a community, each community has its size, and the size exceeds the
internal degree of each of its nodes. -/
theorem exists_isAdmissible (hs : ∑ r, s r = Fintype.card V) {n : ℕ} {x : Placement V C}
    (hx : runProb s d R (fun _ => none) n x ≠ 0) (hstop : homeless x = ∅) :
    ∃ c, IsAdmissible s d c ∧ ∀ i, x i = some (c i) := by
  obtain ⟨hcard, hfit⟩ := valid_of_runProb_ne_zero hx
  have h : ∀ i, ∃ r, x i = some r := fun i => by
    rw [← Option.ne_none_iff_exists']
    exact fun h => (eq_empty_iff_forall_notMem.1 hstop i) (mem_homeless.2 h)
  choose c hc using h
  have hsize : ∀ r, size c r = #(members x r) := fun r => by
    rw [size, members]
    congr 1
    ext i
    simp [hc]
  refine ⟨c, ⟨fun r => ?_, fun i => hfit i _ (hc i)⟩, hc⟩
  have hsum : ∑ r, size c r = ∑ r, s r := by
    rw [hs, ← card_univ]
    exact (card_eq_sum_card_fiberwise fun i _ => mem_coe.2 (mem_univ (c i))).symm
  exact (sum_eq_sum_iff_of_le fun r _ => (hsize r).trans_le (hcard r)).1 hsum r (mem_univ r)

theorem stopProb_eq_zero (hs : ∑ r, s r = Fintype.card V) (h : ¬ ∃ c, IsAdmissible s d c) (n : ℕ) :
    stopProb s d R (fun _ => none) n = 0 :=
  sum_eq_zero fun x hx => by
    by_contra hne
    obtain ⟨c, hc, -⟩ := exists_isAdmissible hs hne (mem_filter.1 hx).2
    exact h ⟨c, hc⟩

/-- **When the procedure converges** (`step4:converges-iff`): it stops with probability 1 if and only
if some assignment satisfies its constraints. -/
theorem tendsto_stopProb_iff (hs : ∑ r, s r = Fintype.card V) (R : Rule V C) :
    Tendsto (stopProb s d R fun _ => none) atTop (𝓝 1) ↔ ∃ c, IsAdmissible s d c := by
  constructor
  · intro h
    by_contra hne
    have h0 : (stopProb s d R fun _ => none) = fun _ => 0 := funext (stopProb_eq_zero hs hne)
    rw [h0] at h
    exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h)
  · intro h
    obtain ⟨A, ρ, h0, h1, hle⟩ := exists_one_sub_le_stopProb h
    obtain ⟨c, hc⟩ := h
    have hub : ∀ n, stopProb s d R (fun _ => none) n ≤ 1 := by
      intro n
      rcases isEmpty_or_nonempty C with hC | hC
      · have : IsEmpty V := ⟨fun i => hC.elim (c i)⟩
        have h1 := stopProb_add (s := s) (d := d) (R := R) (x₀ := fun _ => none) 0 n
        simp only [zero_add, hitProb_of_homeless_eq_empty _ _ (eq_empty_of_isEmpty _), mul_one]
          at h1
        rw [h1]
        simp [runProb, Subsingleton.elim _ (fun _ => none : Placement V C)]
      · exact stopProb_le_one n
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
      (fun n => hle R _ n) hub
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul A).const_sub 1

/-! ### When the constraints can be satisfied -/

omit [DecidableEq V] in
/-- **The instances that converge** (`step4:admissible`): an assignment that satisfies the constraints
exists if and only if, for each `t`, the nodes of internal degree at least `t` are at most as many as
the places in the communities of size greater than `t`. This is Hall's condition; the communities
that can take a node are nested, so only these sets of nodes matter. -/
theorem exists_isAdmissible_iff (hs : ∑ r, s r = Fintype.card V) :
    (∃ c, IsAdmissible s d c) ↔ ∀ t, #{i | t ≤ d i} ≤ ∑ r with t < s r, s r := by
  constructor
  · rintro ⟨c, hc, hd⟩ t
    calc #{i | t ≤ d i} ≤ #{i | t < s (c i)} :=
          card_le_card fun i hi => by
            simp only [mem_filter, mem_univ, true_and] at hi ⊢
            exact hi.trans_lt (hd i)
      _ = ∑ r with t < s r, #{i ∈ univ.filter fun i => t < s (c i) | c i = r} :=
          card_eq_sum_card_fiberwise fun i hi => by simpa using hi
      _ ≤ ∑ r with t < s r, s r := sum_le_sum fun r _ => by
          rw [← hc r]
          exact card_le_card (filter_subset_filter _ (filter_subset _ _))
  · intro h
    -- the places of the communities that can take the node `i`
    let T : V → Finset (Σ r, Fin (s r)) := fun i => univ.filter fun a => d i < s a.1
    have hT : ∀ t, #{a : Σ r, Fin (s r) | t < s a.1} = ∑ r with t < s r, s r := fun t => by
      rw [card_filter, Fintype.sum_sigma, sum_filter]
      refine sum_congr rfl fun r _ => ?_
      by_cases hr : t < s r <;> simp [hr]
    obtain ⟨f, hf, hfT⟩ := (all_card_le_biUnion_card_iff_exists_injective T).1 fun S => by
      rcases S.eq_empty_or_nonempty with rfl | hS
      · simp
      obtain ⟨a, ha, hmin⟩ := exists_min_image S d hS
      calc #S ≤ #{i | d a ≤ d i} := card_le_card fun i hi => by simpa using hmin i hi
        _ ≤ ∑ r with d a < s r, s r := h _
        _ = #(T a) := (hT _).symm
        _ ≤ #(S.biUnion T) := card_le_card (subset_biUnion_of_mem T ha)
    have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2
      ⟨hf, by simp [hs]⟩
    refine ⟨fun i => (f i).1, fun r => ?_, fun i => (mem_filter.1 (hfT i)).2⟩
    rw [size, ← card_map ⟨f, hf⟩]
    have : (univ.filter fun i => (f i).1 = r).map ⟨f, hf⟩ =
        univ.filter fun a : Σ r, Fin (s r) => a.1 = r := by
      ext a
      simp only [Finset.mem_map, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro ha
        obtain ⟨i, rfl⟩ := hbij.2 a
        exact ⟨i, ha, rfl⟩
    rw [this, card_filter, Fintype.sum_sigma, sum_eq_single r]
    · simp
    · intro t _ ht; simp [ht]
    · simp

/-- **Instances without convergence** (`step4:may-fail`): eight nodes of degree 6 and two of degree 2
satisfy all the constraints on degrees and sizes with communities of 3 and 7 nodes, and the larger
community has room for a node of any degree. For `μ = 1/2` the eight nodes of internal degree 3 need
the larger community, which has seven places, so the procedure never stops. -/
theorem exists_stopProb_eq_zero :
    ∃ (k : Fin 10 → ℕ) (s : Fin 2 → ℕ), IsDraw 2 6 3 7 k s ∧ (∃ r, s r = 7) ∧ (∀ i, Even (k i)) ∧
      ∀ (R : Rule (Fin 10) (Fin 2)) (n : ℕ),
        stopProb s (fun i => k i / 2) R (fun _ => none) n = 0 := by
  refine ⟨fun i => if i.val < 8 then 6 else 2, ![3, 7],
    ⟨by norm_num, by decide, by decide, by decide, by decide, by norm_num, by norm_num⟩,
    ⟨1, rfl⟩, by decide, fun R n => stopProb_eq_zero (by decide) ?_ n⟩
  rw [exists_isAdmissible_iff (by decide)]
  intro h
  exact absurd (h 3) (by decide)

end Lfr
