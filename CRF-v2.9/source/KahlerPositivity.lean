import Mathlib

/-! Algebraic certificate for the v1.6 Kähler repair.
The analytic derivative bound, smooth modular extension and geometric
identification of the Schur complement are inputs, not proved here. -/

namespace CollatzRunyan.KahlerPositivity

noncomputable def alpha : ℝ := Real.sqrt 2 / 12
noncomputable def radiusSq (D : ℝ) : ℝ := 3 / (64 * D)

theorem alpha_nonneg : 0 ≤ alpha := by
  unfold alpha
  positivity

theorem alpha_le_eighth : alpha ≤ 1 / 8 := by
  unfold alpha
  have hs : (Real.sqrt (2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hb : Real.sqrt (2 : ℝ) ≤ 3 / 2 := by
    by_contra! h
    have hp : 0 < (Real.sqrt (2 : ℝ) - 3 / 2) * (Real.sqrt (2 : ℝ) + 3 / 2) :=
      mul_pos (sub_pos.mpr h) (by positivity)
    nlinarith
  linarith

theorem radiusSq_nonneg (D : ℝ) (hD : 3 ≤ D) : 0 ≤ radiusSq D := by
  unfold radiusSq
  have hd : 0 < D := by linarith
  positivity

theorem radiusSq_le (D : ℝ) (hD : 3 ≤ D) : radiusSq D ≤ 1 / 64 := by
  unfold radiusSq
  have hd : 0 < 64 * D := by linarith
  apply (div_le_iff₀ hd).2
  linarith

theorem uniform_margin (D : ℝ) (hD : 3 ≤ D) :
    123 / 128 ≤ 1 - 20 * alpha * radiusSq D := by
  have hp : alpha * radiusSq D ≤ (1 / 8 : ℝ) * (1 / 64) :=
    mul_le_mul alpha_le_eighth (radiusSq_le D hD)
      (radiusSq_nonneg D hD) (by norm_num)
  nlinarith only [hp]

-- Conditional on the analytic mixed-derivative estimate in the disk chart.
theorem modulus_metric_bound (D base delta : ℝ) (hD : 3 ≤ D)
    (hb : 1 ≤ base) (hd : -(20 * alpha * radiusSq D) ≤ delta) :
    (123 / 128 : ℝ) * base ≤ base + delta := by
  have ha : 0 ≤ 20 * alpha * radiusSq D := by
    exact mul_nonneg (mul_nonneg (by norm_num) alpha_nonneg) (radiusSq_nonneg D hD)
  have hb0 : 0 ≤ base := by linarith
  have hp := mul_nonneg ha (sub_nonneg.mpr hb)
  have hm := mul_le_mul_of_nonneg_right (uniform_margin D hD) hb0
  nlinarith only [hp, hm, hd]

-- Conditional on the explicit Schur complement identity and correction bound.
theorem schur_metric_positive (D base schur delta : ℝ) (hD : 3 ≤ D)
    (hb : 0 < base) (hs : base ≤ schur)
    (hd : -(20 * alpha * radiusSq D) * base ≤ delta) :
    0 < schur + delta := by
  have hm := mul_le_mul_of_nonneg_right (uniform_margin D hD) hb.le
  have hp : 0 < (123 / 128 : ℝ) * base := mul_pos (by norm_num) hb
  nlinarith only [hm, hp, hs, hd]

end CollatzRunyan.KahlerPositivity

#print axioms CollatzRunyan.KahlerPositivity.alpha_nonneg
#print axioms CollatzRunyan.KahlerPositivity.alpha_le_eighth
#print axioms CollatzRunyan.KahlerPositivity.radiusSq_nonneg
#print axioms CollatzRunyan.KahlerPositivity.radiusSq_le
#print axioms CollatzRunyan.KahlerPositivity.uniform_margin
#print axioms CollatzRunyan.KahlerPositivity.modulus_metric_bound
#print axioms CollatzRunyan.KahlerPositivity.schur_metric_positive
