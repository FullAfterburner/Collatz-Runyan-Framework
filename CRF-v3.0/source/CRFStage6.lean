import Mathlib

/-!
CRF cosmology • Stage 6 candidate • independent of the existing audit.
Local orthonormal frame, signature (-,+,+,+), c = G = 1.
For k = (1,1,0,0), T(k,k) = rho + 2 T_01 + p_r.
The scalar stress formula and regular static throat equations below are
hypotheses. No spacetime, curvature computation or CRF action is imported.
-/
namespace CRF.Stage6

-- A metric-proportional term vanishes on a null direction.
theorem vacuum_null (V gkk : ℝ) (h : gkk = 0) : -V * gkk = 0 := by
  rw [h, mul_zero]

-- t, r are orthonormal derivatives. u collects transverse kinetic terms,
-- potential and vacuum density. The mixed component is t*r.
theorem scalar_null (t r u : ℝ) :
    ((t^2 + r^2)/2 + u) + 2*(t*r) + ((t^2 + r^2)/2 - u)
      = (t+r)^2 := by ring

-- For a static diagonal stress tensor, the mixed component vanishes.
-- More generally Q is the field-space kinetic form on null derivatives.
theorem throat_negative (R b rho p : ℝ) (hr : 0 < R) (hf : b < 1)
    (hd : 8 * Real.pi * R^2 * rho = b)
    (hp : 8 * Real.pi * R^2 * p = -1) : rho + p < 0 := by
  have h : 0 < 8 * Real.pi * R^2 := by positivity
  by_contra! hn
  have ha := mul_nonneg h.le hn
  rw [mul_add, hd, hp] at ha
  linarith

theorem exclude_psd {E : Type*} (Q : E → ℝ) (v : E)
    (pos : ∀ w, 0 ≤ Q w) (R b rho p : ℝ)
    (hr : 0 < R) (hf : b < 1)
    (hd : 8 * Real.pi * R^2 * rho = b)
    (hp : 8 * Real.pi * R^2 * p = -1)
    (matter : rho + p = Q v) : False := by
  have h := throat_negative R b rho p hr hf hd hp
  rw [matter] at h
  exact (not_lt_of_ge (pos v)) h

-- A static radial canonical scalar, with unrestricted potential offset u.
theorem exclude_static_scalar (R b r u : ℝ) (hr : 0 < R) (hf : b < 1)
    (hd : 8 * Real.pi * R^2 * (r^2/2 + u) = b)
    (hp : 8 * Real.pi * R^2 * (r^2/2 - u) = -1) : False := by
  have h := throat_negative R b (r^2/2 + u) (r^2/2 - u) hr hf hd hp
  linarith [sq_nonneg r]

-- If another sector contributes x, quantify the NEC deficit it must supply.
theorem extra_sector (R b rho p q x : ℝ) (hr : 0 < R) (hf : b < 1)
    (hd : 8 * Real.pi * R^2 * rho = b)
    (hp : 8 * Real.pi * R^2 * p = -1)
    (hm : rho + p = q + x) : x < -q := by
  have h := throat_negative R b rho p hr hf hd hp
  linarith

#print axioms CRF.Stage6.vacuum_null
#print axioms CRF.Stage6.scalar_null
#print axioms CRF.Stage6.throat_negative
#print axioms CRF.Stage6.exclude_psd
#print axioms CRF.Stage6.exclude_static_scalar
#print axioms CRF.Stage6.extra_sector
end CRF.Stage6
