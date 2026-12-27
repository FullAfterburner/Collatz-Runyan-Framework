import Mathlib

noncomputable section

/-! Private candidate. Real normal-coordinate quadratic jet of the v1.6
classical one-modulus benchmark, with real superpotential Taylor data.
This is a finite algebraic certificate, not a field-theory derivation of SUGRA.
The input jet is obtained by truncating the standard SUGRA potential. -/
namespace CollatzRunyan.Cosmology.SupergravityMass

-- q and r are formal real placeholders for q and conjugate(q) in the jet.
-- The terms are the degree <= 2 contributions of DW DWbar, -3 W Wbar,
-- inverse metric correction and exp(K) correction, respectively.
def potentialJet (q r w a b c alpha : ℝ) : ℝ :=
  (a^2 + a*(b+w)*(q+r) + a*c/2*(q^2+r^2) + 2*a^2*q*r
    + (b*q+w*r)*(b*r+w*q))
  - 3*(w^2+w*a*(q+r)+w*b/2*(q^2+r^2)+a^2*q*r)
  - (2/3-4*alpha)*a^2*q*r + (a^2-3*w^2)*q*r

theorem jet_normal_form (q r w a b c alpha : ℝ) :
    potentialJet q r w a b c alpha =
    a^2-3*w^2 + a*(b-2*w)*(q+r) + (a*c-b*w)/2*(q^2+r^2)
      + (b^2-2*w^2-(2/3-4*alpha)*a^2)*q*r := by
  unfold potentialJet
  ring

def scalarMassSq (alpha gamma g : ℝ) : ℝ :=
  g^2 * (12*alpha*(1+gamma)-2*gamma)

def vacuum (gamma g : ℝ) : ℝ := 3*gamma*g^2

-- In the normal gauge K(0)=0 and w>0, the gravitino mass equals w.
-- The imposed jet constraints cancel the linear and holomorphic quadratic terms.
theorem stationary_jet (q r w a b c alpha gamma : ℝ)
    (ha : a^2 = 3*(1+gamma)*w^2) (hb : b = 2*w)
    (hc : a*c = b*w) :
    potentialJet q r w a b c alpha = vacuum gamma w + scalarMassSq alpha gamma w*q*r := by
  rw [jet_normal_form, hc, hb, ha]
  unfold vacuum scalarMassSq
  ring

theorem minkowski_vacuum (g : ℝ) : vacuum 0 g = 0 := by
  simp [vacuum]

theorem positive_vacuum (gamma g : ℝ) (hgamma : 0 < gamma) (hg : 0 < g) :
    0 < vacuum gamma g := by
  unfold vacuum
  positivity

theorem minkowski_mass_sq (g : ℝ) :
    scalarMassSq (Real.sqrt 2 / 12) 0 g = Real.sqrt 2 * g^2 := by
  unfold scalarMassSq
  ring

theorem minkowski_scalar_positive (g : ℝ) (hg : 0 < g) :
    0 < scalarMassSq (Real.sqrt 2 / 12) 0 g := by
  rw [minkowski_mass_sq]
  positivity

-- General pointwise classical mass formula in reduced Planck units.
noncomputable def gravitinoMass (K w : ℝ) : ℝ := Real.exp (K/2) * |w|

theorem gravitino_rescale (K w c : ℝ) (hc : 0 ≤ c) :
    gravitinoMass K (c*w) = c*gravitinoMass K w := by
  unfold gravitinoMass
  rw [abs_mul, abs_of_nonneg hc]
  ring

-- contraction models the Hermitian contraction of covariant derivatives of W.
-- A constant rescaling of W is assumed to rescale this contraction by c^2.
noncomputable def potentialAt (K contraction w : ℝ) : ℝ :=
  Real.exp K * (contraction-3*w^2)

theorem potential_rescale (K contraction w c : ℝ) :
    potentialAt K (c^2*contraction) (c*w) = c^2*potentialAt K contraction w := by
  unfold potentialAt
  ring

theorem scalar_rescale (alpha gamma g c : ℝ) :
    scalarMassSq alpha gamma (c*g) = c^2*scalarMassSq alpha gamma g := by
  unfold scalarMassSq
  ring

theorem vacuum_rescale (gamma g c : ℝ) :
    vacuum gamma (c*g) = c^2*vacuum gamma g := by
  unfold vacuum
  ring

theorem normalized_scalar_mass (alpha gamma g : ℝ) (hg : g ≠ 0) :
    scalarMassSq alpha gamma g / g^2 = 12*alpha*(1+gamma)-2*gamma := by
  unfold scalarMassSq
  field_simp [hg] <;> ring

-- Any positive target gravitino mass is achievable by normalizing w,
-- at fixed K. This is a freedom of the stated mass formula, not a physical fit.
theorem arbitrary_positive_gravitino_mass (K target : ℝ) (ht : 0 < target) :
    ∃ w : ℝ, 0 < w ∧ gravitinoMass K w = target := by
  have he := Real.exp_pos (K/2)
  have hw : 0 < target / Real.exp (K/2) := div_pos ht he
  refine ⟨target / Real.exp (K/2), hw, ?_⟩
  unfold gravitinoMass
  rw [abs_of_pos hw]
  field_simp [ne_of_gt he] <;> ring

#print axioms jet_normal_form
#print axioms stationary_jet
#print axioms minkowski_vacuum
#print axioms positive_vacuum
#print axioms minkowski_mass_sq
#print axioms minkowski_scalar_positive
#print axioms gravitino_rescale
#print axioms potential_rescale
#print axioms scalar_rescale
#print axioms vacuum_rescale
#print axioms normalized_scalar_mass
#print axioms arbitrary_positive_gravitino_mass
end CollatzRunyan.Cosmology.SupergravityMass
