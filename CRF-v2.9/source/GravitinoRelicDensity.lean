import Mathlib

noncomputable section

/-! Private Stage 3. Conditional nonrelativistic relic model. Mass m is in GeV,
Y = n/s is dimensionless, C is the present conversion coefficient for Omega h^2.
The decay law assumes constant rest-frame lifetime, nonrelativistic particles,
conserved comoving entropy, and no further production after the initial yield.
No existence, production mechanism, lifetime prediction or coldness proof. -/
namespace CollatzRunyan.Cosmology.GravitinoRelic

def relicDensity (C m Y : ℝ) : ℝ := C * m * Y
def requiredYield (C m D : ℝ) : ℝ := D / (C*m)
def coldReference : ℝ := 12/100
def conversionReference : ℝ := 274200000

def survival (t tau : ℝ) : ℝ := Real.exp (-(t/tau))
def survivingDensity (C m Y t tau : ℝ) : ℝ := relicDensity C m Y * survival t tau

def coldBudget (gravitino other : ℝ) : ℝ := gravitino + other
def combinedBudget (nu gravitino other : ℝ) : ℝ := nu + coldBudget gravitino other

theorem density_nonnegative (C m Y : ℝ) (hC : 0 ≤ C) (hm : 0 ≤ m) (hY : 0 ≤ Y) :
    0 ≤ relicDensity C m Y := by
  unfold relicDensity
  exact mul_nonneg (mul_nonneg hC hm) hY

theorem density_positive (C m Y : ℝ) (hC : 0 < C) (hm : 0 < m) (hY : 0 < Y) :
    0 < relicDensity C m Y := by
  unfold relicDensity
  exact mul_pos (mul_pos hC hm) hY

theorem required_yield_positive (C m D : ℝ) (hC : 0 < C) (hm : 0 < m) (hD : 0 < D) :
    0 < requiredYield C m D := by
  unfold requiredYield
  exact div_pos hD (mul_pos hC hm)

theorem density_at_required_yield (C m D : ℝ) (hC : 0 < C) (hm : 0 < m) :
    relicDensity C m (requiredYield C m D) = D := by
  unfold relicDensity requiredYield
  field_simp [ne_of_gt hC, ne_of_gt hm] <;> ring

theorem yield_unique_for_fixed_mass (C m Y D : ℝ) (hC : 0 < C) (hm : 0 < m)
    (h : relicDensity C m Y = D) : Y = requiredYield C m D := by
  unfold requiredYield
  apply (eq_div_iff (ne_of_gt (mul_pos hC hm))).2
  unfold relicDensity at h
  calc
    Y * (C*m) = C*m*Y := by ring
    _ = D := h

theorem mass_yield_rescale (C m Y c : ℝ) (hc : c ≠ 0) :
    relicDensity C (c*m) (Y/c) = relicDensity C m Y := by
  unfold relicDensity
  field_simp [hc] <;> ring

-- A continuum of masses is compatible with the density constraint if yield is free.
theorem any_positive_mass_matches (C m D : ℝ) (hC : 0 < C) (hm : 0 < m) (hD : 0 < D) :
    ∃ Y : ℝ, 0 < Y ∧ relicDensity C m Y = D := by
  exact ⟨requiredYield C m D, required_yield_positive C m D hC hm hD,
    density_at_required_yield C m D hC hm⟩

theorem two_distinct_masses_match (C D : ℝ) (hC : 0 < C) (hD : 0 < D) :
    ∃ m1 m2 Y1 Y2 : ℝ, 0 < m1 ∧ m1 < m2 ∧ 0 < Y1 ∧ 0 < Y2 ∧
      relicDensity C m1 Y1 = D ∧ relicDensity C m2 Y2 = D := by
  obtain ⟨Y1, hY1, h1⟩ := any_positive_mass_matches C 1 D hC (by norm_num) hD
  obtain ⟨Y2, hY2, h2⟩ := any_positive_mass_matches C 2 D hC (by norm_num) hD
  exact ⟨1, 2, Y1, Y2, by norm_num, by norm_num, hY1, hY2, h1, h2⟩

theorem survival_positive (t tau : ℝ) : 0 < survival t tau := by
  unfold survival
  exact Real.exp_pos _

theorem survival_at_zero (tau : ℝ) : survival 0 tau = 1 := by
  simp [survival]

theorem survival_le_one (t tau : ℝ) (ht : 0 ≤ t) (hTau : 0 < tau) :
    survival t tau ≤ 1 := by
  unfold survival
  rw [← Real.exp_zero]
  exact Real.exp_le_exp.mpr (neg_nonpos.mpr (div_nonneg ht hTau.le))

theorem survival_lt_one (t tau : ℝ) (ht : 0 < t) (hTau : 0 < tau) :
    survival t tau < 1 := by
  unfold survival
  rw [← Real.exp_zero]
  exact Real.exp_lt_exp.mpr (neg_neg_of_pos (div_pos ht hTau))

-- Exact survival threshold in terms of an externally chosen decay exponent r.
theorem survival_threshold_iff (t tau r : ℝ) (hTau : 0 < tau) :
    Real.exp (-r) ≤ survival t tau ↔ t ≤ r*tau := by
  unfold survival
  rw [Real.exp_le_exp]
  constructor
  · intro h
    apply (div_le_iff₀ hTau).1
    linarith only [h]
  · intro h
    have hh := (div_le_iff₀ hTau).2 h
    linarith only [hh]

theorem e_fold_threshold (t tau : ℝ) (hTau : 0 < tau) :
    Real.exp (-1) ≤ survival t tau ↔ t ≤ tau := by
  simpa only [one_mul] using survival_threshold_iff t tau 1 hTau

-- Sufficient condition for retaining at least 90%, not a measured lifetime limit.
theorem ninety_percent_survival (t tau : ℝ) (hTau : 0 < tau) (h : 10*t ≤ tau) :
    (9/10 : ℝ) ≤ survival t tau := by
  have hd : t/tau ≤ 1/10 := by
    apply (div_le_iff₀ hTau).2
    linarith only [h]
  have he := Real.add_one_le_exp (-(t/tau))
  unfold survival
  linarith only [hd, he]

theorem decay_reduces_density (C m Y t tau : ℝ) (hC : 0 ≤ C) (hm : 0 ≤ m)
    (hY : 0 ≤ Y) (ht : 0 ≤ t) (hTau : 0 < tau) :
    survivingDensity C m Y t tau ≤ relicDensity C m Y := by
  unfold survivingDensity
  calc
    relicDensity C m Y * survival t tau ≤ relicDensity C m Y * 1 :=
      mul_le_mul_of_nonneg_left (survival_le_one t tau ht hTau)
        (density_nonnegative C m Y hC hm hY)
    _ = relicDensity C m Y := by ring

-- Even after imposing a positive lifetime, free initial yield can match any target.
theorem any_mass_lifetime_matches (C m D t tau : ℝ) (hC : 0 < C) (hm : 0 < m)
    (hD : 0 < D) (hTau : 0 < tau) :
    ∃ Y : ℝ, 0 < Y ∧ survivingDensity C m Y t tau = D := by
  have hs := survival_positive t tau
  have hden : 0 < C*m*survival t tau := mul_pos (mul_pos hC hm) hs
  refine ⟨D/(C*m*survival t tau), div_pos hD hden, ?_⟩
  unfold survivingDensity relicDensity
  field_simp [ne_of_gt hC, ne_of_gt hm, ne_of_gt hs] <;> ring

-- Independent initial yield cap produces a necessary lower mass bound.
theorem yield_cap_mass_bound (C m Y cap D t tau : ℝ) (hC : 0 < C) (hm : 0 ≤ m)
    (hY : 0 ≤ Y) (hcap : 0 < cap) (hYcap : Y ≤ cap)
    (ht : 0 ≤ t) (hTau : 0 < tau) (hD : survivingDensity C m Y t tau = D) :
    D/(C*cap) ≤ m := by
  have hdec := decay_reduces_density C m Y t tau hC.le hm hY ht hTau
  rw [hD] at hdec
  have hy := mul_le_mul_of_nonneg_left hYcap (mul_nonneg hC.le hm)
  unfold relicDensity at hdec
  apply (div_le_iff₀ (mul_pos hC hcap)).2
  calc
    D ≤ C*m*Y := hdec
    _ ≤ C*m*cap := hy
    _ = m*(C*cap) := by ring

-- Stage 2 used omegaCold = 0.12, NOT an inclusive total with neutrinos.
theorem cold_budget_upper (g other : ℝ) (ho : 0 ≤ other)
    (h : coldBudget g other = coldReference) : g ≤ coldReference := by
  unfold coldBudget at h
  linarith only [h, ho]

theorem cold_budget_lower_with_cap (g other cap : ℝ) (ho : other ≤ cap)
    (h : coldBudget g other = coldReference) : coldReference-cap ≤ g := by
  unfold coldBudget at h
  linarith only [h, ho]

theorem full_cold_iff_no_other (g other : ℝ) (h : coldBudget g other = coldReference) :
    g = coldReference ↔ other = 0 := by
  unfold coldBudget at h
  constructor <;> intro he <;> linarith only [h, he]

theorem combined_reference_bounds (nu g other : ℝ)
    (hlo : 64/100000 < nu) (hhi : nu < 67/100000)
    (h : coldBudget g other = coldReference) :
    (12064/100000 : ℝ) < combinedBudget nu g other ∧
      combinedBudget nu g other < 12067/100000 := by
  unfold combinedBudget
  rw [h]
  unfold coldReference
  constructor <;> linarith only [hlo, hhi]

theorem cold_yield_at_100_GeV :
    (437/10^14 : ℝ) < requiredYield conversionReference 100 coldReference ∧
      requiredYield conversionReference 100 coldReference < 438/10^14 := by
  norm_num [requiredYield, conversionReference, coldReference]

theorem cold_yield_at_1000_GeV :
    (437/10^15 : ℝ) < requiredYield conversionReference 1000 coldReference ∧
      requiredYield conversionReference 1000 coldReference < 438/10^15 := by
  norm_num [requiredYield, conversionReference, coldReference]

end CollatzRunyan.Cosmology.GravitinoRelic

#print axioms CollatzRunyan.Cosmology.GravitinoRelic.density_nonnegative
#print axioms CollatzRunyan.Cosmology.GravitinoRelic.density_positive
#print axioms CollatzRunyan.Cosmology.GravitinoRelic.required_yield_positive
#print axioms CollatzRunyan.Cosmology.GravitinoRelic.density_at_required_yield
#print axioms CollatzRunyan.Cosmology.GravitinoRelic.yield_unique_for_fixed_mass
#print axioms CollatzRunyan.Cosmology.GravitinoRelic.mass_yield_rescale
#print axioms CollatzRunyan.Cosmology.GravitinoRelic.any_positive_mass_matches
#print axioms CollatzRunyan.Cosmology.GravitinoRelic.two_distinct_masses_match
#print axioms CollatzRunyan.Cosmology.GravitinoRelic.survival_positive
#print axioms CollatzRunyan.Cosmology.GravitinoRelic.survival_at_zero
#print axioms CollatzRunyan.Cosmology.GravitinoRelic.survival_le_one
#print axioms CollatzRunyan.Cosmology.GravitinoRelic.survival_lt_one
#print axioms CollatzRunyan.Cosmology.GravitinoRelic.survival_threshold_iff
#print axioms CollatzRunyan.Cosmology.GravitinoRelic.e_fold_threshold
#print axioms CollatzRunyan.Cosmology.GravitinoRelic.ninety_percent_survival
#print axioms CollatzRunyan.Cosmology.GravitinoRelic.decay_reduces_density
#print axioms CollatzRunyan.Cosmology.GravitinoRelic.any_mass_lifetime_matches
#print axioms CollatzRunyan.Cosmology.GravitinoRelic.yield_cap_mass_bound
#print axioms CollatzRunyan.Cosmology.GravitinoRelic.cold_budget_upper
#print axioms CollatzRunyan.Cosmology.GravitinoRelic.cold_budget_lower_with_cap
#print axioms CollatzRunyan.Cosmology.GravitinoRelic.full_cold_iff_no_other
#print axioms CollatzRunyan.Cosmology.GravitinoRelic.combined_reference_bounds
#print axioms CollatzRunyan.Cosmology.GravitinoRelic.cold_yield_at_100_GeV
#print axioms CollatzRunyan.Cosmology.GravitinoRelic.cold_yield_at_1000_GeV
