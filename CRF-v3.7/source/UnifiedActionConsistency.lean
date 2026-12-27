import KahlerAnalyticCompletion
import SupergravityMassRigidity
import VacuumEnergyRigidity
import NeutrinoCosmologicalBounds
import GravitinoRelicDensity
import FriedmannDynamics

noncomputable section

/-! Private cross-module consistency certificate. NOT a common action.
P and g are positive masses in GeV; K and w are dimensionless normalizations
in reduced Planck units. rhoVac is GeV^4, while omegaNu and relicDensity are
Omega h^2, NOT energy densities. B converts the latter to GeV^4.
Present-day dust treatment is an assumption, not a neutrino transport proof.
The stable family below concerns only the local quadratic scalar coefficient.
-/
namespace CollatzRunyan.Cosmology.Unified

open CollatzRunyan.Cosmology

-- Exact reconciliation of the two independently introduced cold benchmarks.
theorem cold_reference_agrees : NeutrinoBounds.omegaCold = GravitinoRelic.coldReference := by
  rfl

def alphaStar : ℝ := Real.sqrt 2 / 12

theorem alpha_star_bounds : 0 < alphaStar ∧ alphaStar ≤ 1/8 := by
  have hs : (Real.sqrt (2 : ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  unfold alphaStar
  constructor
  · positivity
  · nlinarith only [hs, hp, sq_nonneg (Real.sqrt (2 : ℝ) - 3/2)]

-- Uses the actual Stage 1 disk certificate, with the same alpha as the mass jet.
theorem selected_disk_margin (R2 v s base : ℝ) (hR : 0 ≤ R2) (hR1 : R2 ≤ 1/64)
    (hv : 0 ≤ v) (hv1 : v ≤ 1) (hs : 1 ≤ s) (hb : 1 ≤ base) :
    (123/128 : ℝ)*base ≤ base + KahlerAnalytic.radialMetric alphaStar R2 v s :=
  KahlerAnalytic.disk_metric_margin alphaStar R2 v s base alpha_star_bounds.1.le
    alpha_star_bounds.2 hR hR1 hv hv1 hs hb

-- The normalized gravitino mass is g/P. The dimensionless potential is
-- converted to a physical energy density with P^4.
theorem vacuum_unit_bridge (P gamma g : ℝ) (hP : 0 < P) :
    P^4 * SupergravityMass.vacuum gamma (g/P) = Friedmann.vacuumEnergy P gamma g := by
  unfold SupergravityMass.vacuum Friedmann.vacuumEnergy
  field_simp [ne_of_gt hP] <;> ring

theorem physical_mass_exists (P K g : ℝ) (hP : 0 < P) (hg : 0 < g) :
    ∃ w : ℝ, 0 < w ∧ P * SupergravityMass.gravitinoMass K w = g := by
  obtain ⟨w, hw, he⟩ := SupergravityMass.arbitrary_positive_gravitino_mass K (g/P) (div_pos hg hP)
  refine ⟨w, hw, ?_⟩
  rw [he]
  field_simp [ne_of_gt hP] <;> ring

-- Compare Stage 1 physical moment definitions to the actual scalar mass formula.
theorem minkowski_second_bridge (alpha g : ℝ) :
    VacuumEnergy.physicalMoment2 alpha g = 2*SupergravityMass.scalarMassSq alpha 0 g - 4*g^2 := by
  unfold VacuumEnergy.physicalMoment2 VacuumEnergy.moment2 SupergravityMass.scalarMassSq
  ring

theorem minkowski_fourth_bridge (alpha g : ℝ) :
    VacuumEnergy.physicalMoment4 alpha g = 2*(SupergravityMass.scalarMassSq alpha 0 g)^2 - 4*g^4 := by
  unfold VacuumEnergy.physicalMoment4 VacuumEnergy.moment4 SupergravityMass.scalarMassSq
  ring

theorem actual_mass_moment_obstruction (alpha g : ℝ) (hg : 0 < g) :
    ¬ (2*SupergravityMass.scalarMassSq alpha 0 g - 4*g^2 = 0 ∧
       2*(SupergravityMass.scalarMassSq alpha 0 g)^2 - 4*g^4 = 0) := by
  rw [← minkowski_second_bridge, ← minkowski_fourth_bridge]
  exact VacuumEnergy.physical_no_simultaneous_cancellation alpha g hg

-- Uses both Stage 2 and Stage 3 theorems, not a duplicate numerical proof.
theorem fixed_combined_bounds (A g other : ℝ) (ha : 2454 ≤ A) (hb : A ≤ 2592)
    (hc : GravitinoRelic.coldBudget g other = NeutrinoBounds.omegaCold) :
    (12064/100000 : ℝ) < GravitinoRelic.combinedBudget (NeutrinoBounds.omegaNu NeutrinoBounds.fixedScale A) g other ∧
      GravitinoRelic.combinedBudget (NeutrinoBounds.omegaNu NeutrinoBounds.fixedScale A) g other < 12067/100000 := by
  have hs := NeutrinoBounds.fixed_sum_bounds A ha hb
  have hd := NeutrinoBounds.density_bounds _ _ hs.1 hs.2
  rw [cold_reference_agrees] at hc
  exact GravitinoRelic.combined_reference_bounds _ _ _ hd.1 hd.2 hc

theorem calibrated_combined_bounds (S A g other : ℝ) (hs : 7236/100 ≤ S) (ht : S ≤ 7823/100)
    (ha : 2454 ≤ A) (hb : A ≤ 2592)
    (hc : GravitinoRelic.coldBudget g other = NeutrinoBounds.omegaCold) :
    (12064/100000 : ℝ) < GravitinoRelic.combinedBudget (NeutrinoBounds.omegaNu (NeutrinoBounds.calibratedScale S) A) g other ∧
      GravitinoRelic.combinedBudget (NeutrinoBounds.omegaNu (NeutrinoBounds.calibratedScale S) A) g other < 12067/100000 := by
  have hsum := NeutrinoBounds.calibrated_sum_bounds S A hs ht ha hb
  have hd := NeutrinoBounds.density_bounds _ _ hsum.1 hsum.2
  rw [cold_reference_agrees] at hc
  exact GravitinoRelic.combined_reference_bounds _ _ _ hd.1 hd.2 hc

-- B = rho_critical/h^2 in the chosen physical energy density units.
-- baryon and radiation arguments below are already physical densities.
def matterDensity (B baryon M A C g Y other : ℝ) : ℝ :=
  baryon + B * GravitinoRelic.combinedBudget (NeutrinoBounds.omegaNu M A)
    (GravitinoRelic.relicDensity C g Y) other

theorem physical_acceleration_iff (P B baryon M A C g Y other radiation gamma : ℝ)
    (hP : 0 < P) :
    0 < Friedmann.acceleration P
      (Friedmann.density (matterDensity B baryon M A C g Y other) radiation (Friedmann.vacuumEnergy P gamma g))
      (Friedmann.pressure radiation (Friedmann.vacuumEnergy P gamma g)) ↔
      matterDensity B baryon M A C g Y other + 2*radiation < 2*Friedmann.vacuumEnergy P gamma g :=
  Friedmann.mixture_accelerates_iff P _ _ _ hP

-- The Stage 4 joint symmetry is also a symmetry of the imported Stage 3 relic.
theorem joint_imported_rescale (P C g gamma Y c : ℝ) (hc : 0 < c) :
    Friedmann.vacuumEnergy P (gamma/c^2) (c*g) = Friedmann.vacuumEnergy P gamma g ∧
      GravitinoRelic.relicDensity C (c*g) (Y/c) = GravitinoRelic.relicDensity C g Y :=
  ⟨(Friedmann.joint_rescale P C g gamma Y c (ne_of_gt hc)).1,
    GravitinoRelic.mass_yield_rescale C g Y c (ne_of_gt hc)⟩

-- A sufficient (not necessary) stable local parameter interval at alphaStar.
theorem local_scalar_positive (gamma g : ℝ) (hgamma : 0 ≤ gamma) (hgamma1 : gamma ≤ 1)
    (hg : 0 < g) : 0 < SupergravityMass.scalarMassSq alphaStar gamma g := by
  have hs : (Real.sqrt (2 : ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hl : 1 < Real.sqrt (2 : ℝ) := by
    by_contra! h
    nlinarith only [hs, hp, h, mul_nonneg hp.le (sub_nonneg.mpr h)]
  have hu : Real.sqrt (2 : ℝ) ≤ 2 := by
    nlinarith only [hs, hp, sq_nonneg (Real.sqrt (2 : ℝ) - 2)]
  have hm := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hgamma1)
  have hc : 0 < 12*alphaStar*(1+gamma)-2*gamma := by
    unfold alphaStar
    nlinarith only [hl, hm]
  unfold SupergravityMass.scalarMassSq
  exact mul_pos (pow_pos hg 2) hc

-- Main result: local positivity still leaves all sufficiently large masses
-- possible, if W normalization, gamma and yield are independently adjustable.
-- No assertion of a global solution, lifetime, UV validity or production model.
theorem stable_joint_family (P C K g v d : ℝ) (hP : 0 < P) (hC : 0 < C)
    (hg : 0 < g) (hv : 0 < v) (hd : 0 < d) (hlarge : v ≤ 3*g^2*P^2) :
    ∃ w gamma Y : ℝ, 0 < w ∧ 0 < gamma ∧ gamma ≤ 1 ∧ 0 < Y ∧
      P * SupergravityMass.gravitinoMass K w = g ∧
      Friedmann.vacuumEnergy P gamma g = v ∧ GravitinoRelic.relicDensity C g Y = d ∧
      0 < SupergravityMass.scalarMassSq alphaStar gamma (g/P) := by
  obtain ⟨w, hw, hmass⟩ := physical_mass_exists P K g hP hg
  obtain ⟨gamma, hgamma, hV⟩ := Friedmann.arbitrary_positive_mass_matches_vacuum P g v hP hg hv
  obtain ⟨Y, hY, hD⟩ := GravitinoRelic.any_positive_mass_matches C g d hC hg hd
  have hgamma1 : gamma ≤ 1 := by
    rw [Friedmann.vacuum_gamma_unique P g v gamma hP hg hV]
    apply (div_le_iff₀ (show 0 < 3*g^2*P^2 by positivity)).2
    simpa using hlarge
  exact ⟨w, gamma, Y, hw, hgamma, hgamma1, hY, hmass, hV, hD,
    local_scalar_positive gamma (g/P) hgamma.le hgamma1 (div_pos hg hP)⟩

-- Rescaling upward from a stable-family mass keeps the sufficient bound.
theorem larger_mass_sufficient (P g v c : ℝ) (hP : 0 < P) (hg : 0 < g)
    (hc : 1 ≤ c) (hlarge : v ≤ 3*g^2*P^2) : v ≤ 3*(c*g)^2*P^2 := by
  have hc0 : 0 ≤ c := by linarith only [hc]
  have hcg : g ≤ c*g := by nlinarith only [mul_nonneg (sub_nonneg.mpr hc) hg.le]
  have hsq : g^2 ≤ (c*g)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hcg) (show 0 ≤ c*g+g by positivity)]
  have h := mul_le_mul_of_nonneg_right hsq (sq_nonneg P)
  nlinarith only [hlarge, h]

end CollatzRunyan.Cosmology.Unified

#print axioms CollatzRunyan.Cosmology.Unified.cold_reference_agrees
#print axioms CollatzRunyan.Cosmology.Unified.alpha_star_bounds
#print axioms CollatzRunyan.Cosmology.Unified.selected_disk_margin
#print axioms CollatzRunyan.Cosmology.Unified.vacuum_unit_bridge
#print axioms CollatzRunyan.Cosmology.Unified.physical_mass_exists
#print axioms CollatzRunyan.Cosmology.Unified.minkowski_second_bridge
#print axioms CollatzRunyan.Cosmology.Unified.minkowski_fourth_bridge
#print axioms CollatzRunyan.Cosmology.Unified.actual_mass_moment_obstruction
#print axioms CollatzRunyan.Cosmology.Unified.fixed_combined_bounds
#print axioms CollatzRunyan.Cosmology.Unified.calibrated_combined_bounds
#print axioms CollatzRunyan.Cosmology.Unified.physical_acceleration_iff
#print axioms CollatzRunyan.Cosmology.Unified.joint_imported_rescale
#print axioms CollatzRunyan.Cosmology.Unified.local_scalar_positive
#print axioms CollatzRunyan.Cosmology.Unified.stable_joint_family
#print axioms CollatzRunyan.Cosmology.Unified.larger_mass_sufficient
