module

public import Lfr.Network
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Section II, step 1: the degrees and the configuration model -/

@[expose] public section

namespace Lfr

open Finset MeasureTheory Set intervalIntegral

/-! ### The extremes of the power law -/

section PowerLaw

variable {γ a b m : ℝ}

theorem continuousOn_sub_mul_rpow (γ m : ℝ) {s : Set ℝ} (hs : ∀ x ∈ s, 0 < x) :
    ContinuousOn (fun x : ℝ => (x - m) * x ^ (-γ)) s :=
  (continuousOn_id.sub continuousOn_const).mul
    (continuousOn_id.rpow_const fun x hx => Or.inl (hs x hx).ne')

theorem uIcc_pos (ha : 0 < a) (hb : 0 < b) : ∀ x ∈ uIcc a b, 0 < x := fun _ hx =>
  lt_of_lt_of_le (lt_min ha hb) hx.1

theorem intervalIntegrable_sub_mul_rpow (γ m : ℝ) (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun x : ℝ => (x - m) * x ^ (-γ)) MeasureTheory.volume a b :=
  (continuousOn_sub_mul_rpow γ m (uIcc_pos ha hb)).intervalIntegrable

theorem intervalIntegrable_rpow_neg (γ : ℝ) (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun x : ℝ => x ^ (-γ)) MeasureTheory.volume a b :=
  (continuousOn_id.rpow_const fun x hx => Or.inl (uIcc_pos ha hb x hx).ne').intervalIntegrable

/-- The mean is `m` when the deviations from `m` cancel. -/
theorem powerLawMean_eq_iff (ha : 0 < a) (hab : a < b) :
    powerLawMean γ a b = m ↔ ∫ x in a..b, (x - m) * x ^ (-γ) = 0 := by
  have hb := ha.trans hab
  have hw := intervalIntegrable_rpow_neg γ ha hb
  have hD : 0 < ∫ x in a..b, x ^ (-γ) := intervalIntegral_pos_of_pos_on hw
    (fun x hx => Real.rpow_pos_of_pos (ha.trans hx.1) _) hab
  have hxw : IntervalIntegrable (fun x : ℝ => x * x ^ (-γ)) MeasureTheory.volume a b := by
    simpa using intervalIntegrable_sub_mul_rpow γ 0 ha hb
  have h : ∫ x in a..b, (x - m) * x ^ (-γ) =
      (∫ x in a..b, x * x ^ (-γ)) - m * ∫ x in a..b, x ^ (-γ) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hxw (hw.const_mul m)]
    exact intervalIntegral.integral_congr fun x _ => by ring
  rw [powerLawMean, div_eq_iff hD.ne', h, sub_eq_zero]

/-- For `γ ≥ 1` the power law has so much mass near 0 that its mean falls below `m` when the lower
cutoff tends to 0. -/
theorem exists_integral_neg (hγ : 1 ≤ γ) (hm : 0 < m) (hb : 0 < b) :
    ∃ a, 0 < a ∧ a < m ∧ a < b ∧ ∫ x in a..b, (x - m) * x ^ (-γ) < 0 := by
  obtain ⟨c, hc0, hc1, hcm, hcb⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ c ≤ m / 2 ∧ c < b :=
    ⟨min 1 (min (m / 2) (b / 2)), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _),
      ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)⟩
  set K := ∫ x in c..b, (x - m) * x ^ (-γ) with hK
  set L := |K| / (m / 2) + 1 with hL
  have hL0 : 0 < L := by positivity
  have hac : c * Real.exp (-L) < c := by
    have : Real.exp (-L) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    nlinarith
  have ha0 : 0 < c * Real.exp (-L) := by positivity
  refine ⟨c * Real.exp (-L), ha0, by linarith, by linarith, ?_⟩
  set a := c * Real.exp (-L) with ha
  rw [← integral_add_adjacent_intervals (intervalIntegrable_sub_mul_rpow γ m ha0 hc0)
    (intervalIntegrable_sub_mul_rpow γ m hc0 hb), ← hK]
  have hinv : IntervalIntegrable (fun x : ℝ => x⁻¹) MeasureTheory.volume a c := by
    refine ContinuousOn.intervalIntegrable ?_
    exact continuousOn_id.inv₀ fun x hx => (uIcc_pos ha0 hc0 x hx).ne'
  have h1 : ∫ x in a..c, (x - m) * x ^ (-γ) ≤ ∫ x in a..c, -(m / 2) * x⁻¹ := by
    refine integral_mono_on hac.le (intervalIntegrable_sub_mul_rpow γ m ha0 hc0)
      (hinv.const_mul _) fun x hx => ?_
    have hx0 : 0 < x := ha0.trans_le hx.1
    have hpow : x⁻¹ ≤ x ^ (-γ) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge hx0 (hx.2.trans hc1) (by linarith)
    have hxm : x - m ≤ -(m / 2) := by linarith [hx.2]
    have : 0 < x ^ (-γ) := Real.rpow_pos_of_pos hx0 _
    nlinarith
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha0 hc0] at h1
  have hlog : Real.log (c / a) = L := by
    rw [ha, div_mul_cancel_left₀ hc0.ne', ← Real.exp_neg, neg_neg, Real.log_exp]
  rw [hlog] at h1
  have h2 : m / 2 * L = |K| + m / 2 := by rw [hL]; field_simp
  linarith [le_abs_self K]

/-- **The extremes of the degree distribution** (`step1:extremes`): for an upper cutoff `b` and an
average `m < b`, exactly one lower cutoff gives the average `m`, for every exponent `γ ≥ 1`. -/
theorem existsUnique_powerLawMean_eq (hγ : 1 ≤ γ) (hm : 0 < m) (hmb : m < b) :
    ∃! a, (0 < a ∧ a < b) ∧ powerLawMean γ a b = m := by
  have hb := hm.trans hmb
  have hpos : ∀ a, m ≤ a → a < b → 0 < ∫ x in a..b, (x - m) * x ^ (-γ) := fun a hma hab =>
    intervalIntegral_pos_of_pos_on (intervalIntegrable_sub_mul_rpow γ m (hm.trans_le hma) hb)
      (fun x hx => mul_pos (by linarith [hx.1])
        (Real.rpow_pos_of_pos (by linarith [hx.1]) _)) hab
  obtain ⟨a₁, h0, h1m, h1b, hneg⟩ := exists_integral_neg hγ hm hb
  have hcont : ContinuousOn (fun a => ∫ x in a..b, (x - m) * x ^ (-γ)) (uIcc a₁ b) :=
    continuousOn_primitive_interval_left
      ((continuousOn_sub_mul_rpow γ m (uIcc_pos h0 hb)).integrableOn_uIcc)
  have hsub : Icc a₁ m ⊆ uIcc a₁ b := by
    rw [uIcc_of_le h1b.le]
    exact Icc_subset_Icc_right hmb.le
  obtain ⟨a, ha, haz⟩ := intermediate_value_Icc h1m.le (hcont.mono hsub)
    ⟨hneg.le, (hpos m le_rfl hmb).le⟩
  have ha0 : 0 < a := h0.trans_le ha.1
  have hab : a < b := ha.2.trans_lt hmb
  have huniq : ∀ x y, 0 < x → x < y → y < b → ∫ t in x..b, (t - m) * t ^ (-γ) = 0 →
      ∫ t in y..b, (t - m) * t ^ (-γ) = 0 → False := by
    intro x y hx hxy hy hxz hyz
    have hym : y < m := by
      by_contra! h
      exact (hpos y h hy).ne' hyz
    have hy0 := hx.trans hxy
    rw [← integral_add_adjacent_intervals (intervalIntegrable_sub_mul_rpow γ m hx hy0)
      (intervalIntegrable_sub_mul_rpow γ m hy0 hb), hyz, add_zero] at hxz
    have h := intervalIntegral_pos_of_pos_on
      (intervalIntegrable_sub_mul_rpow γ m hx hy0).neg (fun t ht => by
        have : 0 < t ^ (-γ) := Real.rpow_pos_of_pos (hx.trans ht.1) _
        have : t - m < 0 := by linarith [ht.2]
        simp only [Pi.neg_apply]
        nlinarith) hxy
    simp only [Pi.neg_apply, intervalIntegral.integral_neg] at h
    linarith
  refine ⟨a, ⟨⟨ha0, hab⟩, (powerLawMean_eq_iff ha0 hab).2 haz⟩, ?_⟩
  rintro y ⟨⟨hy0, hyb⟩, hy⟩
  rw [powerLawMean_eq_iff hy0 hyb] at hy
  rcases lt_trichotomy y a with h | h | h
  · exact (huniq y a hy0 h hab hy haz).elim
  · exact h
  · exact (huniq a y ha0 h hyb haz hy).elim

/-- The mean of the power law with exponent `γ` on the integers from `kmin` to `kmax`. -/
noncomputable def discretePowerLawMean (γ : ℝ) (kmin kmax : ℕ) : ℝ :=
  (∑ k ∈ Finset.Icc kmin kmax, (k : ℝ) * (k : ℝ) ^ (-γ)) / ∑ k ∈ Finset.Icc kmin kmax, (k : ℝ) ^ (-γ)

/-- **Integer degrees** (`step1:integers`): with integer extremes the average degree cannot be prescribed
exactly, since the averages that a power law on integers can have are countably many. -/
theorem countable_discretePowerLawMean (γ : ℝ) :
    {m : ℝ | ∃ kmin kmax : ℕ, discretePowerLawMean γ kmin kmax = m}.Countable := by
  refine (countable_range fun p : ℕ × ℕ => discretePowerLawMean γ p.1 p.2).mono ?_
  rintro m ⟨a, b, h⟩
  exact ⟨(a, b), h⟩

end PowerLaw

/-! ### The configuration model -/

section Configuration

variable {V : Type*} [Fintype V] [DecidableEq V] {k : V → ℕ}

omit [Fintype V] in
/-- **The configuration model keeps the degree sequence** (`step1:configuration`). -/
theorem degree_joinStubs {E : Network (Stub k)} (hE : IsMatching E) (i : V) :
    degree (joinStubs E) i = k i :=
  Fosdick2018.degree_unlabel_of_forall_eq_one hE i

/-- **The configuration model can connect the nodes** (`step1:parity`) if and only if the sum of the
degrees is even. -/
theorem exists_isMatching_iff : (∃ E : Network (Stub k), IsMatching E) ↔ Even (∑ i, k i) := by
  constructor
  · rintro ⟨E, hE⟩
    refine ⟨E.card, ?_⟩
    have h := sum_degree E
    simp only [hE _, sum_const, card_univ, smul_eq_mul, mul_one, Fintype.card_sigma,
      Fintype.card_fin] at h
    omega
  · rintro ⟨n, hn⟩
    obtain ⟨E, hE, -⟩ := Fosdick2018.exists_matching_map (fun _ : Stub k => ())
      (Multiset.replicate n s((), ())) Finset.univ fun i => by
        have h : ∀ n, Fosdick2018.degree (Multiset.replicate n s((), ())) i = n + n := by
          intro n
          induction n with
          | zero => rfl
          | succ n ih =>
            rw [Multiset.replicate_succ, Fosdick2018.degree_cons, ih,
              Fosdick2018.count_toMultiset_mk]
            simp
            omega
        simp [h, hn]
    exact ⟨E, fun a => (hE a).trans (by simp)⟩

/-- Every degree sequence with an even sum is that of a network. -/
theorem exists_network (h : Even (∑ i, k i)) : ∃ G : Network V, ∀ i, degree G i = k i := by
  obtain ⟨E, hE⟩ := exists_isMatching_iff.2 h
  exact ⟨joinStubs E, degree_joinStubs hE⟩

end Configuration

end Lfr
