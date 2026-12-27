import Mathlib

/-! Candidate Stage 10: exact arithmetic provenance and conditional mass-ladder
consistency. No empirical constants are introduced as axioms. The rational
benchmark bounds below are comparison inputs, not formalized measurements.
Standalone module; compilation and axiom audit required before integration. -/
namespace CollatzRunyan.LeptonScaleRigidity

set_option maxRecDepth 10000
set_option maxHeartbeats 0

def ordinaryStep (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3*n+1

def shortcutStep (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3*n+1)/2

def firstHit (step : ℕ → ℕ) : ℕ → ℕ → Option ℕ
  | 0, n => if n = 1 then some 0 else none
  | k+1, n => if n = 1 then some 0 else (firstHit step k (step n)).map (fun j => j+1)

theorem bernoulli_factorization : (7709321041217 : ℕ) = 37*683*305065927 := by decide

theorem seed_ordinary_first_hit : firstHit ordinaryStep 243 305065927 = some 243 := by decide

theorem seed_shortcut_first_hit : firstHit shortcutStep 160 305065927 = some 160 := by decide

theorem seed_not_114 : firstHit ordinaryStep 114 305065927 = none := by decide

theorem pell_norm (x y : ℤ) :
    (2*x+3*y)^2 - 3*(x+2*y)^2 = x^2-3*y^2 := by ring

theorem pell_horizon : (33 : ℤ)^2-3*19^2=6 ∧ (6:ℤ)*19=114 := by norm_num

def triangular (n : ℚ) : ℚ := n*(n+1)/2

theorem triangular_horizon : triangular 16=136 ∧ triangular 16=3*triangular 9+1 := by
  norm_num [triangular]

-- Conditional equations only. n is an arithmetic parameter, not a stopping time.
noncomputable def skew : ℝ := 20+14/17

theorem scale_elimination (n r s split : ℝ) (hn : n ≠ 0)
    (hr : r = 17-skew/n) (hs : split = 192000*s/n^2) :
    split * skew^2 = 192000*s*(17-r)^2 := by
  rw [hr, hs]
  field_simp [hn]

-- Squared solar splitting in units of meV^4. Since sqrt(26)>0, comparison
-- of positive splittings can be performed with exact rational arithmetic.
def solarSquared (n : ℚ) : ℚ := 26*(192000/n^2)^2

theorem solar_114_in_archived_interval :
    (7236/100 : ℚ)^2 < solarSquared 114 ∧
    solarSquared 114 < (7823/100 : ℚ)^2 := by norm_num [solarSquared]

theorem solar_243_below_archived_interval :
    solarSquared 243 < (7236/100 : ℚ)^2 := by norm_num [solarSquared]

theorem solar_160_below_archived_interval :
    solarSquared 160 < (7236/100 : ℚ)^2 := by norm_num [solarSquared]

theorem solar_111_above_archived_interval :
    (7823/100 : ℚ)^2 < solarSquared 111 := by norm_num [solarSquared]

theorem solar_117_below_archived_interval :
    solarSquared 117 < (7236/100 : ℚ)^2 := by norm_num [solarSquared]

#print axioms bernoulli_factorization
#print axioms seed_ordinary_first_hit
#print axioms seed_shortcut_first_hit
#print axioms seed_not_114
#print axioms pell_norm
#print axioms pell_horizon
#print axioms triangular_horizon
#print axioms scale_elimination
#print axioms solar_114_in_archived_interval
#print axioms solar_243_below_archived_interval
#print axioms solar_160_below_archived_interval
#print axioms solar_111_above_archived_interval
#print axioms solar_117_below_archived_interval
end CollatzRunyan.LeptonScaleRigidity
