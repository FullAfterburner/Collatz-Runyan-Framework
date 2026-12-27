import Mathlib

noncomputable section

/-! Private Stage 4. Conditional spatially flat FLRW, c = hbar = 1.
P is the positive reduced Planck mass; P^2 = 1/(8*pi*G).
All densities are energy densities in the same units. Vacuum energy is included
in rho and pressure, not added again as an independent Lambda term.
Derivative relations are pointwise jet hypotheses, not a formal derivation
from the Einstein tensor or a proof of existence of an FLRW solution.
Nonrelativistic matter includes neutrinos only in the late-time dust regime. -/
namespace CollatzRunyan.Cosmology.Friedmann

def density (m r v : ℝ) : ℝ := m+r+v
def pressure (r v : ℝ) : ℝ := r/3-v
def hubbleSq (P rho : ℝ) : ℝ := rho/(3*P^2)
def acceleration (P rho p : ℝ) : ℝ := -(rho+3*p)/(6*P^2)
def hubbleDot (P rho p : ℝ) : ℝ := -(rho+p)/(2*P^2)
def vacuumEnergy (P gamma g : ℝ) : ℝ := 3*gamma*g^2*P^2
def cosmologicalConstant (P v : ℝ) : ℝ := v/P^2

theorem density_nonnegative (m r v : ℝ) (hm : 0 ≤ m) (hr : 0 ≤ r) (hv : 0 ≤ v) :
    0 ≤ density m r v := by
  unfold density
  linarith

theorem active_density (m r v : ℝ) :
    density m r v + 3*pressure r v = m+2*r-2*v := by
  unfold density pressure
  ring

theorem inertial_density (m r v : ℝ) :
    density m r v + pressure r v = m+4*r/3 := by
  unfold density pressure
  ring

theorem hubble_sq_nonnegative (P rho : ℝ) (hr : 0 ≤ rho) :
    0 ≤ hubbleSq P rho := by
  unfold hubbleSq
  exact div_nonneg hr (by positivity)

theorem hubble_sq_positive (P rho : ℝ) (hP : 0 < P) (hr : 0 < rho) :
    0 < hubbleSq P rho := by
  unfold hubbleSq
  exact div_pos hr (by positivity)

theorem acceleration_iff (P rho p : ℝ) (hP : 0 < P) :
    0 < acceleration P rho p ↔ rho+3*p < 0 := by
  unfold acceleration
  rw [lt_div_iff₀ (show 0 < 6*P^2 by positivity), zero_mul]
  constructor <;> intro h <;> linarith only [h]

theorem mixture_accelerates_iff (P m r v : ℝ) (hP : 0 < P) :
    0 < acceleration P (density m r v) (pressure r v) ↔ m+2*r < 2*v := by
  rw [acceleration_iff P _ _ hP, active_density]
  constructor <;> intro h <;> linarith only [h]

theorem no_acceleration_without_vacuum (P m r : ℝ) (hP : 0 < P)
    (hm : 0 ≤ m) (hr : 0 ≤ r) :
    acceleration P (density m r 0) (pressure r 0) ≤ 0 := by
  apply le_of_not_gt
  intro h
  have hh := (mixture_accelerates_iff P m r 0 hP).1 h
  linarith only [hh, hm, hr]

theorem vacuum_accelerates (P v : ℝ) (hP : 0 < P) (hv : 0 < v) :
    0 < acceleration P (density 0 0 v) (pressure 0 v) := by
  apply (mixture_accelerates_iff P 0 0 v hP).2
  linarith only [hv]

theorem acceleration_hubble_identity (P rho p : ℝ) (hP : 0 < P) :
    acceleration P rho p = hubbleSq P rho + hubbleDot P rho p := by
  unfold acceleration hubbleSq hubbleDot
  field_simp [ne_of_gt hP] <;> ring

theorem hubble_dot_nonpositive (P m r v : ℝ) (hm : 0 ≤ m) (hr : 0 ≤ r) :
    hubbleDot P (density m r v) (pressure r v) ≤ 0 := by
  unfold hubbleDot
  rw [inertial_density]
  rw [neg_div]
  exact neg_nonpos.mpr (div_nonneg (by linarith only [hm, hr]) (by positivity))

-- Derivative of the first Friedmann constraint and energy continuity are inputs.
-- dH and drho denote time derivatives at a point. The cancellation needs H != 0.
theorem differentiated_constraint (P H dH rho p drho : ℝ) (hH : H ≠ 0)
    (hd : 6*P^2*H*dH = drho) (hc : drho = -3*H*(rho+p)) :
    2*P^2*dH = -(rho+p) := by
  have hz : H*(2*P^2*dH+rho+p) = 0 := by
    calc
      H*(2*P^2*dH+rho+p) = (6*P^2*H*dH + 3*H*(rho+p))/3 := by ring
      _ = 0 := by rw [hd, hc]; ring
  have hh := (mul_eq_zero.mp hz).resolve_left hH
  linarith only [hh]

theorem continuity_implies_hubble_dot (P H dH rho p drho : ℝ) (hP : 0 < P) (hH : H ≠ 0)
    (hd : 6*P^2*H*dH = drho) (hc : drho = -3*H*(rho+p)) :
    dH = hubbleDot P rho p := by
  have hh := differentiated_constraint P H dH rho p drho hH hd hc
  unfold hubbleDot
  apply (eq_div_iff (ne_of_gt (show 0 < 2*P^2 by positivity))).2
  calc
    dH*(2*P^2) = 2*P^2*dH := by ring
    _ = -(rho+p) := hh

theorem pointwise_acceleration_consistency (P H dH rho p drho : ℝ)
    (hP : 0 < P) (hH : H ≠ 0) (hf : H^2 = hubbleSq P rho)
    (hd : 6*P^2*H*dH = drho) (hc : drho = -3*H*(rho+p)) :
    H^2+dH = acceleration P rho p := by
  rw [hf, continuity_implies_hubble_dot P H dH rho p drho hP hH hd hc,
    acceleration_hubble_identity P rho p hP]

-- Separate conservation laws with constant equations of state give these
-- standard scale-factor profiles. Here only algebraic consequences are proved.
def matterAt (m a : ℝ) : ℝ := m/a^3
def radiationAt (r a : ℝ) : ℝ := r/a^4
def expansionProfile (m r v a : ℝ) : ℝ := density (matterAt m a) (radiationAt r a) v

theorem profile_at_one (m r v : ℝ) : expansionProfile m r v 1 = density m r v := by
  simp [expansionProfile, matterAt, radiationAt]

theorem matter_comoving (m a : ℝ) (ha : 0 < a) : matterAt m a * a^3 = m := by
  unfold matterAt
  field_simp [ne_of_gt ha] <;> ring

theorem radiation_comoving (r a : ℝ) (ha : 0 < a) : radiationAt r a * a^4 = r := by
  unfold radiationAt
  field_simp [ne_of_gt ha] <;> ring

theorem scaled_acceleration_iff (P m r v a : ℝ) (hP : 0 < P) (ha : 0 < a) :
    0 < acceleration P (expansionProfile m r v a) (pressure (radiationAt r a) v) ↔
      m*a+2*r < 2*v*a^4 := by
  unfold expansionProfile
  rw [mixture_accelerates_iff P _ _ _ hP]
  unfold matterAt radiationAt
  have ha3 : a^3 ≠ 0 := pow_ne_zero 3 (ne_of_gt ha)
  have ha4 : 0 < a^4 := pow_pos ha 4
  have he : (m/a^3+2*(r/a^4))*a^4 = m*a+2*r := by
    field_simp [ha3, ne_of_gt ha4, ne_of_gt ha] <;> ring
  constructor
  · intro h
    have hh := mul_lt_mul_of_pos_right h ha4
    rw [he] at hh
    exact hh
  · intro h
    apply (mul_lt_mul_right ha4).1
    rw [he]
    exact h

-- In the radiation-free approximation, the transition occurs at a^3=m/(2v).
theorem matter_vacuum_acceleration_iff (P m v a : ℝ) (hP : 0 < P) (ha : 0 < a)
    (hv : 0 < v) :
    0 < acceleration P (density (matterAt m a) 0 v) (pressure 0 v) ↔ m/(2*v) < a^3 := by
  rw [mixture_accelerates_iff P _ _ _ hP]
  simp only [mul_zero, add_zero, matterAt]
  rw [div_lt_iff₀ (pow_pos ha 3), div_lt_iff₀ (show 0 < 2*v by positivity)]
  constructor <;> intro h <;> nlinarith only [h]

-- q = -(a''/a)/H^2 for a nonzero H, using rho>0 and the first constraint.
def deceleration (rho p : ℝ) : ℝ := (rho+3*p)/(2*rho)

theorem deceleration_identity (P rho p : ℝ) (hP : 0 < P) (hr : 0 < rho) :
    -acceleration P rho p / hubbleSq P rho = deceleration rho p := by
  unfold acceleration hubbleSq deceleration
  field_simp [ne_of_gt hP, ne_of_gt hr] <;> ring

-- Dimensionless illustrative fractions, not an observational fit.
theorem reference_acceleration : (32/100 : ℝ) + 2*0 < 2*(68/100) := by norm_num

theorem reference_deceleration :
    deceleration (density (32/100) 0 (68/100)) (pressure 0 (68/100)) = -(52/100) := by
  norm_num [deceleration, density, pressure]

theorem reference_transition_cube : (32/100 : ℝ)/(2*(68/100)) = 4/17 := by norm_num

-- Stage 1 used reduced Planck units: V=3 gamma g^2. Restoring units gives
-- energy density V=3 gamma g^2 P^2 with g a physical mass, P the Planck mass.
theorem vacuum_lambda_relation (P gamma g : ℝ) (hP : 0 < P) :
    cosmologicalConstant P (vacuumEnergy P gamma g) = 3*gamma*g^2 := by
  unfold cosmologicalConstant vacuumEnergy
  field_simp [ne_of_gt hP] <;> ring

theorem pure_vacuum_hubble (P gamma g : ℝ) (hP : 0 < P) :
    hubbleSq P (vacuumEnergy P gamma g) = gamma*g^2 := by
  unfold hubbleSq vacuumEnergy
  field_simp [ne_of_gt hP] <;> ring

theorem pure_vacuum_acceleration (P gamma g : ℝ) (hP : 0 < P) :
    acceleration P (vacuumEnergy P gamma g) (-vacuumEnergy P gamma g) = gamma*g^2 := by
  unfold acceleration vacuumEnergy
  field_simp [ne_of_gt hP] <;> ring

-- If gamma remains free, a positive target vacuum density fixes only a product.
theorem arbitrary_positive_mass_matches_vacuum (P g target : ℝ)
    (hP : 0 < P) (hg : 0 < g) (ht : 0 < target) :
    ∃ gamma : ℝ, 0 < gamma ∧ vacuumEnergy P gamma g = target := by
  have hd : 0 < 3*g^2*P^2 := by positivity
  refine ⟨target/(3*g^2*P^2), div_pos ht hd, ?_⟩
  unfold vacuumEnergy
  field_simp [ne_of_gt hP, ne_of_gt hg] <;> ring

theorem vacuum_gamma_unique (P g target gamma : ℝ) (hP : 0 < P) (hg : 0 < g)
    (h : vacuumEnergy P gamma g = target) : gamma = target/(3*g^2*P^2) := by
  unfold vacuumEnergy at h
  apply (eq_div_iff (ne_of_gt (show 0 < 3*g^2*P^2 by positivity))).2
  calc
    gamma*(3*g^2*P^2) = 3*gamma*g^2*P^2 := by ring
    _ = target := h

-- Joint constraint with Stage 3's conditional density C*g*Y. Unit conversion
-- of g and P to a common mass unit is assumed; C absorbs the yield convention.
theorem joint_targets_any_positive_mass (P C g v d : ℝ) (hP : 0 < P) (hC : 0 < C)
    (hg : 0 < g) (hv : 0 < v) (hd : 0 < d) :
    ∃ gamma Y : ℝ, 0 < gamma ∧ 0 < Y ∧ vacuumEnergy P gamma g = v ∧ C*g*Y = d := by
  obtain ⟨gamma, hgamma, hV⟩ := arbitrary_positive_mass_matches_vacuum P g v hP hg hv
  refine ⟨gamma, d/(C*g), hgamma, div_pos hd (mul_pos hC hg), hV, ?_⟩
  field_simp [ne_of_gt hC, ne_of_gt hg] <;> ring

-- A joint rescaling preserves both target equations (not necessarily stability).
theorem joint_rescale (P C g gamma Y c : ℝ) (hc : c ≠ 0) :
    vacuumEnergy P (gamma/c^2) (c*g) = vacuumEnergy P gamma g ∧
      C*(c*g)*(Y/c) = C*g*Y := by
  constructor
  · unfold vacuumEnergy
    field_simp [hc] <;> ring
  · field_simp [hc] <;> ring

-- Stage 1's local scalar mass coefficient imposes an additional constraint.
-- For alpha < 1/6, a positive vacuum is not automatically a stable vacuum.
theorem scalar_stability_threshold (alpha gamma : ℝ) (ha : alpha < 1/6) :
    0 < 12*alpha*(1+gamma)-2*gamma ↔ gamma < (12*alpha)/(2-12*alpha) := by
  have hd : 0 < 2-12*alpha := by linarith only [ha]
  rw [lt_div_iff₀ hd]
  constructor <;> intro h <;> nlinarith only [h]

-- Necessary mass lower bound if the vacuum parameter is independently capped.
theorem vacuum_mass_sq_lower_bound (P gamma g v cap : ℝ) (hP : 0 < P)
    (hcap : 0 < cap) (hgamma : gamma ≤ cap) (h : vacuumEnergy P gamma g = v) :
    v/(3*cap*P^2) ≤ g^2 := by
  have hp : 0 ≤ 3*g^2*P^2 := by positivity
  have hh := mul_le_mul_of_nonneg_right hgamma hp
  unfold vacuumEnergy at h
  apply (div_le_iff₀ (show 0 < 3*cap*P^2 by positivity)).2
  calc
    v = gamma*(3*g^2*P^2) := by rw [← h]; ring
    _ ≤ cap*(3*g^2*P^2) := hh
    _ = g^2*(3*cap*P^2) := by ring

end CollatzRunyan.Cosmology.Friedmann

#print axioms CollatzRunyan.Cosmology.Friedmann.density_nonnegative
#print axioms CollatzRunyan.Cosmology.Friedmann.active_density
#print axioms CollatzRunyan.Cosmology.Friedmann.inertial_density
#print axioms CollatzRunyan.Cosmology.Friedmann.hubble_sq_nonnegative
#print axioms CollatzRunyan.Cosmology.Friedmann.hubble_sq_positive
#print axioms CollatzRunyan.Cosmology.Friedmann.acceleration_iff
#print axioms CollatzRunyan.Cosmology.Friedmann.mixture_accelerates_iff
#print axioms CollatzRunyan.Cosmology.Friedmann.no_acceleration_without_vacuum
#print axioms CollatzRunyan.Cosmology.Friedmann.vacuum_accelerates
#print axioms CollatzRunyan.Cosmology.Friedmann.acceleration_hubble_identity
#print axioms CollatzRunyan.Cosmology.Friedmann.hubble_dot_nonpositive
#print axioms CollatzRunyan.Cosmology.Friedmann.differentiated_constraint
#print axioms CollatzRunyan.Cosmology.Friedmann.continuity_implies_hubble_dot
#print axioms CollatzRunyan.Cosmology.Friedmann.pointwise_acceleration_consistency
#print axioms CollatzRunyan.Cosmology.Friedmann.profile_at_one
#print axioms CollatzRunyan.Cosmology.Friedmann.matter_comoving
#print axioms CollatzRunyan.Cosmology.Friedmann.radiation_comoving
#print axioms CollatzRunyan.Cosmology.Friedmann.scaled_acceleration_iff
#print axioms CollatzRunyan.Cosmology.Friedmann.matter_vacuum_acceleration_iff
#print axioms CollatzRunyan.Cosmology.Friedmann.deceleration_identity
#print axioms CollatzRunyan.Cosmology.Friedmann.reference_acceleration
#print axioms CollatzRunyan.Cosmology.Friedmann.reference_deceleration
#print axioms CollatzRunyan.Cosmology.Friedmann.reference_transition_cube
#print axioms CollatzRunyan.Cosmology.Friedmann.vacuum_lambda_relation
#print axioms CollatzRunyan.Cosmology.Friedmann.pure_vacuum_hubble
#print axioms CollatzRunyan.Cosmology.Friedmann.pure_vacuum_acceleration
#print axioms CollatzRunyan.Cosmology.Friedmann.arbitrary_positive_mass_matches_vacuum
#print axioms CollatzRunyan.Cosmology.Friedmann.vacuum_gamma_unique
#print axioms CollatzRunyan.Cosmology.Friedmann.joint_targets_any_positive_mass
#print axioms CollatzRunyan.Cosmology.Friedmann.joint_rescale
#print axioms CollatzRunyan.Cosmology.Friedmann.scalar_stability_threshold
#print axioms CollatzRunyan.Cosmology.Friedmann.vacuum_mass_sq_lower_bound
