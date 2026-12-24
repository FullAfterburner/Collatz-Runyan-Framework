import Mathlib

noncomputable section

/-! Private candidate. Finite analytic bound for the v1.6 radial metric repair.
This is not yet a proof of smooth extension or modular invariance. The
identification of the expression below with the geometric mixed derivative
is a separate obligation. No added axioms. -/

namespace CollatzRunyan.Cosmology.KahlerAnalytic

-- Local helpers to avoid relying on library-specific power lemma names.
private theorem exp_nat_mul_local (x : ℝ) (n : ℕ) :
    Real.exp ((n : ℝ) * x) = Real.exp x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, Real.exp_add, ih, pow_succ]

private theorem pow_mono_local {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (n : ℕ) : a ^ n ≤ b ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact mul_le_mul ih hab ha (pow_nonneg (ha.trans hab) n)

-- exp(3) > 16, using exp(x) >= 1+x at x=1/8 and exact rational arithmetic.
theorem exp_three_gt_sixteen : (16 : ℝ) < Real.exp 3 := by
  have h : (9 / 8 : ℝ) ≤ Real.exp (1 / 8) := by
    linarith only [Real.add_one_le_exp (1 / 8 : ℝ)]
  have hp := pow_mono_local (by norm_num : (0 : ℝ) ≤ 9 / 8) h 24
  have he := exp_nat_mul_local (1 / 8 : ℝ) 24
  norm_num at he
  calc
    (16 : ℝ) < (9 / 8 : ℝ) ^ 24 := by norm_num
    _ ≤ Real.exp (1 / 8) ^ 24 := hp
    _ = Real.exp 3 := he.symm

theorem exp_neg_three_lt : Real.exp (-3) < (1 / 16 : ℝ) := by
  rw [Real.exp_neg, inv_eq_one_div]
  apply (div_lt_iff₀ (Real.exp_pos (3 : ℝ))).2
  linarith only [exp_three_gt_sixteen]

-- s^4 exp(1-s) <= 256 exp(-3), for all s >= 0.
theorem fourth_exp_bound (s : ℝ) (hs : 0 ≤ s) :
    s ^ 4 * Real.exp (1 - s) ≤ 256 * Real.exp (-3) := by
  have h : s / 4 ≤ Real.exp (s / 4 - 1) := by
    linarith only [Real.add_one_le_exp (s / 4 - 1)]
  have hp := pow_mono_local (by positivity : 0 ≤ s / 4) h 4
  have he := exp_nat_mul_local (s / 4 - 1) 4
  have he' : Real.exp (s / 4 - 1) ^ 4 = Real.exp (s - 4) := by
    rw [← he]
    congr 1 <;> ring
  rw [he'] at hp
  have hm := mul_le_mul_of_nonneg_right hp (Real.exp_pos (1 - s)).le
  have hsum : (s - 4) + (1 - s) = -3 := by ring
  rw [← Real.exp_add, hsum] at hm
  calc
    s ^ 4 * Real.exp (1 - s) = 256 * ((s / 4) ^ 4 * Real.exp (1 - s)) := by ring
    _ ≤ 256 * Real.exp (-3) := mul_le_mul_of_nonneg_left hm (by norm_num)

noncomputable def chi (s : ℝ) : ℝ := Real.exp (1 - s)
noncomputable def chiPrime (s : ℝ) : ℝ := -(s ^ 2) * chi s
noncomputable def chiSecond (s : ℝ) : ℝ := (s ^ 4 - 2 * s ^ 3) * chi s
noncomputable def bracket (v s : ℝ) : ℝ :=
  4 * v * chi s + 5 * v ^ 2 * chiPrime s + v ^ 3 * chiSecond s

-- This estimate holds on the larger domain v in [0,1], s >= 1.
-- The physical interior cutoff uses s = 1/(1-v), v < 1.
theorem bracket_lt_twenty (v s : ℝ) (hv : 0 ≤ v) (hv1 : v ≤ 1)
    (hs : 1 ≤ s) : bracket v s < 20 := by
  have hs0 : 0 ≤ s := by linarith
  have hc0 : 0 ≤ chi s := (Real.exp_pos (1 - s)).le
  have hc1 : chi s ≤ 1 := by
    unfold chi
    calc
      Real.exp (1 - s) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  have hv3 : v ^ 3 ≤ 1 := by
    simpa using pow_mono_local hv hv1 3
  have ht1 : 4 * v * chi s ≤ 4 := by
    calc
      4 * v * chi s = 4 * (v * chi s) := by ring
      _ ≤ 4 * (1 * 1) := mul_le_mul_of_nonneg_left
        (mul_le_mul hv1 hc1 hc0 (by norm_num)) (by norm_num)
      _ = 4 := by norm_num
  have ht2 : 5 * v ^ 2 * chiPrime s ≤ 0 := by
    unfold chiPrime
    have hn : 0 ≤ 5 * v ^ 2 * (s ^ 2 * chi s) :=
      mul_nonneg (by positivity) (mul_nonneg (sq_nonneg s) hc0)
    linarith only [hn]
  have ht3 : v ^ 3 * chiSecond s ≤ s ^ 4 * chi s := by
    have hsub : s ^ 4 - 2 * s ^ 3 ≤ s ^ 4 := by
      have hn : 0 ≤ 2 * s ^ 3 := by positivity
      linarith
    unfold chiSecond
    calc
      v ^ 3 * ((s ^ 4 - 2 * s ^ 3) * chi s) ≤ v ^ 3 * (s ^ 4 * chi s) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsub hc0) (by positivity)
      _ ≤ 1 * (s ^ 4 * chi s) := mul_le_mul_of_nonneg_right hv3
        (mul_nonneg (by positivity) hc0)
      _ = s ^ 4 * chi s := by ring
  have h4 : s ^ 4 * chi s ≤ 256 * Real.exp (-3) := fourth_exp_bound s hs0
  have h5 : (256 : ℝ) * Real.exp (-3) < 16 := by
    linarith only [exp_neg_three_lt]
  unfold bracket
  linarith only [ht1, ht2, ht3, h4, h5]

-- The explicit interior reciprocal substitution.
theorem interior_bracket_bound (v : ℝ) (hv : 0 ≤ v) (hv1 : v < 1) :
    bracket v (1 / (1 - v)) < 20 := by
  apply bracket_lt_twenty v _ hv hv1.le
  apply (le_div_iff₀ (by linarith : 0 < 1 - v)).2
  linarith

noncomputable def radialMetric (alpha R2 v s : ℝ) : ℝ :=
  -(alpha * R2) * bracket v s

theorem radial_metric_lower_bound (alpha R2 v s : ℝ)
    (ha : 0 ≤ alpha) (hR : 0 ≤ R2) (hv : 0 ≤ v) (hv1 : v ≤ 1)
    (hs : 1 ≤ s) : -(20 * alpha * R2) ≤ radialMetric alpha R2 v s := by
  have h := mul_le_mul_of_nonneg_left (bracket_lt_twenty v s hv hv1 hs).le
    (mul_nonneg ha hR)
  unfold radialMetric
  linarith only [h]

-- Algebraic combination with the earlier KahlerPositivity certificate.
-- base >= 1 refers to the disk-coordinate uncorrected metric.
theorem disk_metric_margin (alpha R2 v s base : ℝ)
    (ha : 0 ≤ alpha) (ha1 : alpha ≤ 1 / 8)
    (hR : 0 ≤ R2) (hR1 : R2 ≤ 1 / 64)
    (hv : 0 ≤ v) (hv1 : v ≤ 1) (hs : 1 ≤ s) (hb : 1 ≤ base) :
    (123 / 128 : ℝ) * base ≤ base + radialMetric alpha R2 v s := by
  have hp := mul_le_mul ha1 hR1 hR (by norm_num : (0 : ℝ) ≤ 1 / 8)
  have hd := radial_metric_lower_bound alpha R2 v s ha hR hv hv1 hs
  linarith only [hp, hd, hb]

theorem disk_metric_positive (alpha R2 v s base : ℝ)
    (ha : 0 ≤ alpha) (ha1 : alpha ≤ 1 / 8)
    (hR : 0 ≤ R2) (hR1 : R2 ≤ 1 / 64)
    (hv : 0 ≤ v) (hv1 : v ≤ 1) (hs : 1 ≤ s) (hb : 1 ≤ base) :
    0 < base + radialMetric alpha R2 v s := by
  have hm := disk_metric_margin alpha R2 v s base ha ha1 hR hR1 hv hv1 hs hb
  linarith only [hm, hb]

#print axioms exp_three_gt_sixteen
#print axioms exp_neg_three_lt
#print axioms fourth_exp_bound
#print axioms bracket_lt_twenty
#print axioms interior_bracket_bound
#print axioms radial_metric_lower_bound
#print axioms disk_metric_margin
#print axioms disk_metric_positive
end CollatzRunyan.Cosmology.KahlerAnalytic
