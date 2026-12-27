import Mathlib

noncomputable section

/-! Private Stage 2 candidate. All masses are in meV, splittings in meV^2.
The thermal relic conversion and reference cold density are assumptions,
not derived from arithmetic. No field-theoretic flavor identification is claimed. -/
namespace CollatzRunyan.Cosmology.NeutrinoBounds

private theorem square_mono_nonneg (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    a^2 ≤ b^2 := by
  have hb : 0 ≤ b := le_trans ha hab
  have hp := mul_nonneg (sub_nonneg.mpr hab) (add_nonneg hb ha)
  nlinarith only [hp]

private theorem sqrt_between (x l u : ℝ) (hx : 0 ≤ x) (hl : 0 ≤ l)
    (hu : 0 ≤ u) (hlo : l^2 < x) (hhi : x < u^2) :
    l < Real.sqrt x ∧ Real.sqrt x < u := by
  have hs := Real.sq_sqrt hx
  have hn := Real.sqrt_nonneg x
  constructor
  · by_contra h
    push_neg at h
    have hm := square_mono_nonneg (Real.sqrt x) l hn h
    linarith only [hm, hs, hlo]
  · by_contra h
    push_neg at h
    have hm := square_mono_nonneg u (Real.sqrt x) hu h
    linarith only [hm, hs, hhi]

def r : ℝ := Real.sqrt 234

def mass1 (M : ℝ) : ℝ := M * (r - 10)
def mass2 (M : ℝ) : ℝ := M * (r + 10)
def mass3 (M A : ℝ) : ℝ := Real.sqrt (mass1 M ^ 2 + A)
def massSum (M A : ℝ) : ℝ := mass1 M + mass2 M + mass3 M A

def solarSplit (M : ℝ) : ℝ := mass2 M ^ 2 - mass1 M ^ 2

def fixedScale : ℝ := 40 / 114
def calibratedScale (S : ℝ) : ℝ := Real.sqrt (S / (40 * r))

-- The coefficient 93.14 eV is a prescribed standard thermal-history approximation.
def omegaNu (M A : ℝ) : ℝ := massSum M A / 1000 / (9314 / 100)
def omegaCold : ℝ := 12 / 100
def neutrinoFraction (M A : ℝ) : ℝ := omegaNu M A / (omegaCold + omegaNu M A)

theorem root_bounds : (15297 / 1000 : ℝ) < r ∧ r < 15298 / 1000 := by
  unfold r
  apply sqrt_between <;> norm_num

theorem root_sq : r^2 = 234 := by
  unfold r
  exact Real.sq_sqrt (by norm_num)

theorem first_mass_positive (M : ℝ) (hM : 0 < M) : 0 < mass1 M := by
  unfold mass1
  exact mul_pos hM (by linarith [root_bounds.1])

theorem first_second_gap (M : ℝ) : mass2 M - mass1 M = 20*M := by
  unfold mass1 mass2
  ring

theorem pair_product (M : ℝ) : mass1 M * mass2 M = 134*M^2 := by
  unfold mass1 mass2
  calc
    M * (r - 10) * (M * (r + 10)) = M^2 * (r^2 - 100) := by ring
    _ = 134*M^2 := by rw [root_sq]; ring

theorem solar_split_formula (M : ℝ) : solarSplit M = 40*r*M^2 := by
  unfold solarSplit mass1 mass2
  ring

theorem atmospheric_split_formula (M A : ℝ) (hA : 0 ≤ A) :
    mass3 M A ^ 2 - mass1 M ^ 2 = A := by
  unfold mass3
  rw [Real.sq_sqrt (add_nonneg (sq_nonneg (mass1 M)) hA)]
  ring

theorem normal_order (M A : ℝ) (hM : 0 < M) (hA : 0 ≤ A)
    (hgap : solarSplit M < A) :
    0 < mass1 M ∧ mass1 M < mass2 M ∧ mass2 M < mass3 M A := by
  have h1 := first_mass_positive M hM
  have h12 : mass1 M < mass2 M := by linarith [first_second_gap M]
  have h3 : 0 ≤ mass3 M A := Real.sqrt_nonneg _
  refine ⟨h1, h12, ?_⟩
  by_contra h
  push_neg at h
  have hm := square_mono_nonneg (mass3 M A) (mass2 M) h3 h
  have ha := atmospheric_split_formula M A hA
  unfold solarSplit at hgap
  linarith only [hm, ha, hgap]

theorem calibrated_scale_sq (S : ℝ) (hS : 0 ≤ S) :
    calibratedScale S ^ 2 = S / (40*r) := by
  unfold calibratedScale
  exact Real.sq_sqrt (div_nonneg hS (by linarith [root_bounds.1]))

theorem calibrated_solar (S : ℝ) (hS : 0 ≤ S) :
    solarSplit (calibratedScale S) = S := by
  have hr : r ≠ 0 := by linarith [root_bounds.1]
  rw [solar_split_formula, calibrated_scale_sq S hS]
  field_simp [hr] <;> ring

-- Archived NuFIT 6.1 benchmark intervals; not joint confidence regions.
theorem calibrated_scale_bounds (S : ℝ) (hlo : 7236/100 ≤ S)
    (hhi : S ≤ 7823/100) :
    (3438/10000 : ℝ) < calibratedScale S ∧ calibratedScale S < 3577/10000 := by
  have hd : 0 < 40*r := by linarith [root_bounds.1]
  have hs : 0 ≤ S := by linarith
  unfold calibratedScale
  apply sqrt_between _ _ _ (div_nonneg hs hd.le) (by norm_num) (by norm_num)
  · apply (lt_div_iff₀ hd).2
    linarith only [hlo, root_bounds.2]
  · apply (div_lt_iff₀ hd).2
    linarith only [hhi, root_bounds.1]

theorem fixed_scale_bounds : (3438/10000 : ℝ) < fixedScale ∧ fixedScale < 3577/10000 := by
  norm_num [fixedScale]

-- Uniform outward rational bounds; valid for either scale branch.
theorem first_mass_bounds (M : ℝ) (hlo : 3438/10000 ≤ M)
    (hhi : M ≤ 3577/10000) : (182/100 : ℝ) < mass1 M ∧ mass1 M < 190/100 := by
  have hM : 0 ≤ M := by linarith
  have hr : 0 ≤ r-10 := by linarith [root_bounds.1]
  have hl := mul_le_mul hlo (show (5297/1000 : ℝ) ≤ r-10 by linarith [root_bounds.1])
    (by norm_num : (0:ℝ) ≤ 5297/1000) hM
  have hu := mul_le_mul hhi (show r-10 ≤ (5298/1000 : ℝ) by linarith [root_bounds.2])
    hr (by norm_num : (0:ℝ) ≤ 3577/10000)
  unfold mass1
  constructor <;> linarith only [hl, hu]

theorem second_mass_bounds (M : ℝ) (hlo : 3438/10000 ≤ M)
    (hhi : M ≤ 3577/10000) : (869/100 : ℝ) < mass2 M ∧ mass2 M < 905/100 := by
  have hM : 0 ≤ M := by linarith
  have hr : 0 ≤ r+10 := by linarith [root_bounds.1]
  have hl := mul_le_mul hlo (show (25297/1000 : ℝ) ≤ r+10 by linarith [root_bounds.1])
    (by norm_num : (0:ℝ) ≤ 25297/1000) hM
  have hu := mul_le_mul hhi (show r+10 ≤ (25298/1000 : ℝ) by linarith [root_bounds.2])
    hr (by norm_num : (0:ℝ) ≤ 3577/10000)
  unfold mass2
  constructor <;> linarith only [hl, hu]

theorem third_mass_bounds (M A : ℝ) (hlo : 3438/10000 ≤ M)
    (hhi : M ≤ 3577/10000) (ha : 2454 ≤ A) (hb : A ≤ 2592) :
    (4957/100 : ℝ) < mass3 M A ∧ mass3 M A < 5095/100 := by
  have h1 := first_mass_bounds M hlo hhi
  have hs1 := square_mono_nonneg (182/100) (mass1 M) (by norm_num) h1.1.le
  have hs2 := square_mono_nonneg (mass1 M) (190/100) (by linarith [h1.1]) h1.2.le
  unfold mass3
  apply sqrt_between _ _ _ (by nlinarith [sq_nonneg (mass1 M)]) (by norm_num) (by norm_num)
  · linarith only [hs1, ha]
  · linarith only [hs2, hb]

theorem uniform_sum_bounds (M A : ℝ) (hlo : 3438/10000 ≤ M)
    (hhi : M ≤ 3577/10000) (ha : 2454 ≤ A) (hb : A ≤ 2592) :
    60 < massSum M A ∧ massSum M A < 62 := by
  have h1 := first_mass_bounds M hlo hhi
  have h2 := second_mass_bounds M hlo hhi
  have h3 := third_mass_bounds M A hlo hhi ha hb
  unfold massSum
  constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

theorem fixed_sum_bounds (A : ℝ) (ha : 2454 ≤ A) (hb : A ≤ 2592) :
    60 < massSum fixedScale A ∧ massSum fixedScale A < 62 :=
  uniform_sum_bounds fixedScale A fixed_scale_bounds.1.le fixed_scale_bounds.2.le ha hb

theorem calibrated_sum_bounds (S A : ℝ) (hs : 7236/100 ≤ S) (ht : S ≤ 7823/100)
    (ha : 2454 ≤ A) (hb : A ≤ 2592) :
    60 < massSum (calibratedScale S) A ∧ massSum (calibratedScale S) A < 62 := by
  have h := calibrated_scale_bounds S hs ht
  exact uniform_sum_bounds _ _ h.1.le h.2.le ha hb

theorem omega_unit_conversion (M A : ℝ) : omegaNu M A = massSum M A / 93140 := by
  unfold omegaNu
  ring

theorem density_bounds (M A : ℝ) (hlo : 60 < massSum M A) (hhi : massSum M A < 62) :
    (64/100000 : ℝ) < omegaNu M A ∧ omegaNu M A < 67/100000 := by
  rw [omega_unit_conversion]
  constructor <;> linarith only [hlo, hhi]

-- Fraction of the combined reference cold plus thermal neutrino matter density.
theorem fraction_bounds (M A : ℝ) (hlo : 60 < massSum M A) (hhi : massSum M A < 62) :
    (5/1000 : ℝ) < neutrinoFraction M A ∧ neutrinoFraction M A < 6/1000 := by
  have h := density_bounds M A hlo hhi
  have hd : 0 < omegaCold + omegaNu M A := by unfold omegaCold; linarith [h.1]
  unfold neutrinoFraction
  constructor
  · apply (lt_div_iff₀ hd).2
    unfold omegaCold
    linarith only [h.1]
  · apply (div_lt_iff₀ hd).2
    unfold omegaCold
    linarith only [h.2]

theorem fixed_fraction_bounds (A : ℝ) (ha : 2454 ≤ A) (hb : A ≤ 2592) :
    (5/1000 : ℝ) < neutrinoFraction fixedScale A ∧ neutrinoFraction fixedScale A < 6/1000 := by
  have h := fixed_sum_bounds A ha hb
  exact fraction_bounds _ _ h.1 h.2

theorem calibrated_fraction_bounds (S A : ℝ) (hs : 7236/100 ≤ S) (ht : S ≤ 7823/100)
    (ha : 2454 ≤ A) (hb : A ≤ 2592) :
    (5/1000 : ℝ) < neutrinoFraction (calibratedScale S) A ∧
      neutrinoFraction (calibratedScale S) A < 6/1000 := by
  have h := calibrated_sum_bounds S A hs ht ha hb
  exact fraction_bounds _ _ h.1 h.2

theorem insufficient_for_reference_cold (M A : ℝ) (hlo : 60 < massSum M A)
    (hhi : massSum M A < 62) : omegaNu M A < omegaCold := by
  unfold omegaCold
  linarith [(density_bounds M A hlo hhi).2]

-- Necessary mass sum for matching the numerical cold-density benchmark only.
-- This is not a viable heavy thermal-neutrino model or a measured mass.
theorem required_sum_for_reference_cold (M A : ℝ) (h : omegaNu M A = omegaCold) :
    massSum M A = 111768/10 := by
  rw [omega_unit_conversion, omegaCold] at h
  linarith only [h]

end CollatzRunyan.Cosmology.NeutrinoBounds

#print axioms CollatzRunyan.Cosmology.NeutrinoBounds.root_bounds
#print axioms CollatzRunyan.Cosmology.NeutrinoBounds.root_sq
#print axioms CollatzRunyan.Cosmology.NeutrinoBounds.first_mass_positive
#print axioms CollatzRunyan.Cosmology.NeutrinoBounds.first_second_gap
#print axioms CollatzRunyan.Cosmology.NeutrinoBounds.pair_product
#print axioms CollatzRunyan.Cosmology.NeutrinoBounds.solar_split_formula
#print axioms CollatzRunyan.Cosmology.NeutrinoBounds.atmospheric_split_formula
#print axioms CollatzRunyan.Cosmology.NeutrinoBounds.normal_order
#print axioms CollatzRunyan.Cosmology.NeutrinoBounds.calibrated_scale_sq
#print axioms CollatzRunyan.Cosmology.NeutrinoBounds.calibrated_solar
#print axioms CollatzRunyan.Cosmology.NeutrinoBounds.calibrated_scale_bounds
#print axioms CollatzRunyan.Cosmology.NeutrinoBounds.fixed_scale_bounds
#print axioms CollatzRunyan.Cosmology.NeutrinoBounds.first_mass_bounds
#print axioms CollatzRunyan.Cosmology.NeutrinoBounds.second_mass_bounds
#print axioms CollatzRunyan.Cosmology.NeutrinoBounds.third_mass_bounds
#print axioms CollatzRunyan.Cosmology.NeutrinoBounds.uniform_sum_bounds
#print axioms CollatzRunyan.Cosmology.NeutrinoBounds.fixed_sum_bounds
#print axioms CollatzRunyan.Cosmology.NeutrinoBounds.calibrated_sum_bounds
#print axioms CollatzRunyan.Cosmology.NeutrinoBounds.omega_unit_conversion
#print axioms CollatzRunyan.Cosmology.NeutrinoBounds.density_bounds
#print axioms CollatzRunyan.Cosmology.NeutrinoBounds.fraction_bounds
#print axioms CollatzRunyan.Cosmology.NeutrinoBounds.fixed_fraction_bounds
#print axioms CollatzRunyan.Cosmology.NeutrinoBounds.calibrated_fraction_bounds
#print axioms CollatzRunyan.Cosmology.NeutrinoBounds.insufficient_for_reference_cold
#print axioms CollatzRunyan.Cosmology.NeutrinoBounds.required_sum_for_reference_cold
