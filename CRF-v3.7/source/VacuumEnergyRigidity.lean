import Mathlib

noncomputable section

/-! Private candidate. Mass-moment diagnostics at the specified broken
Minkowski benchmark: two real scalar modes with normalized mass square
12*alpha, a four-helicity massive gravitino of normalized mass 1, a massless
graviton and cancelling matched spectators. No claim of renormalized vacuum
energy cancellation or of a general supergravity obstruction. -/
namespace CollatzRunyan.Cosmology.VacuumEnergy

def moment2 (alpha : ℝ) : ℝ := 2*(12*alpha)-4
def moment4 (alpha : ℝ) : ℝ := 2*(12*alpha)^2-4

theorem moment2_formula (alpha : ℝ) : moment2 alpha = 24*alpha-4 := by
  unfold moment2
  ring

theorem moment4_formula (alpha : ℝ) : moment4 alpha = 288*alpha^2-4 := by
  unfold moment4
  ring

theorem second_zero_iff (alpha : ℝ) : moment2 alpha = 0 ↔ alpha = 1/6 := by
  rw [moment2_formula]
  constructor <;> intro h <;> linarith

theorem fourth_at_second_zero : moment4 (1/6) = 4 := by
  norm_num [moment4]

theorem fourth_at_sqrt_two : moment4 (Real.sqrt 2 / 12) = 0 := by
  rw [moment4_formula]
  have hs : (Real.sqrt (2 : ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith only [hs]

theorem second_at_sqrt_two : moment2 (Real.sqrt 2 / 12) = 2*Real.sqrt 2-4 := by
  rw [moment2_formula]
  ring

theorem no_simultaneous_cancellation (alpha : ℝ) :
    ¬ (moment2 alpha = 0 ∧ moment4 alpha = 0) := by
  intro h
  have ha := (second_zero_iff alpha).mp h.1
  have hf := h.2
  rw [ha, fourth_at_second_zero] at hf
  norm_num at hf

theorem second_nonzero_at_fourth_zero (alpha : ℝ) (h : moment4 alpha = 0) :
    moment2 alpha ≠ 0 := by
  intro h2
  exact no_simultaneous_cancellation alpha ⟨h2,h⟩

-- For g>0 the normalized obstruction is equivalent to the physical moment
-- obstruction within the chosen particle spectrum.
def physicalMoment2 (alpha g : ℝ) : ℝ := moment2 alpha * g^2
def physicalMoment4 (alpha g : ℝ) : ℝ := moment4 alpha * g^4

theorem physical_no_simultaneous_cancellation (alpha g : ℝ) (hg : 0 < g) :
    ¬ (physicalMoment2 alpha g = 0 ∧ physicalMoment4 alpha g = 0) := by
  intro h
  have h2 := h.1
  have h4 := h.2
  unfold physicalMoment2 at h2
  unfold physicalMoment4 at h4
  have hn2 : g^2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hg)
  have hn4 : g^4 ≠ 0 := pow_ne_zero 4 (ne_of_gt hg)
  exact no_simultaneous_cancellation alpha
    ⟨(mul_eq_zero.mp h2).resolve_right hn2, (mul_eq_zero.mp h4).resolve_right hn4⟩

-- In Planck units V=3 gamma g^2 alone does not constrain the vacuum density:
-- for every positive g and every target V, a real gamma exists.
-- This does not assert that the selected gamma gives a stable global vacuum.
theorem vacuum_target_underdetermined (g target : ℝ) (hg : 0 < g) :
    ∃ gamma : ℝ, 3*gamma*g^2 = target := by
  refine ⟨target / (3*g^2), ?_⟩
  have hn : g ≠ 0 := ne_of_gt hg
  field_simp [hn]
  <;> ring

#print axioms moment2_formula
#print axioms moment4_formula
#print axioms second_zero_iff
#print axioms fourth_at_second_zero
#print axioms fourth_at_sqrt_two
#print axioms second_at_sqrt_two
#print axioms no_simultaneous_cancellation
#print axioms second_nonzero_at_fourth_zero
#print axioms physical_no_simultaneous_cancellation
#print axioms vacuum_target_underdetermined
end CollatzRunyan.Cosmology.VacuumEnergy
