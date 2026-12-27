import InverseTheta33
namespace CollatzRunyan.GeometricSpectral
open Filter
set_option autoImplicit false

/-- A necessary and sufficient small-scale test. The limit is an open obligation. -/
theorem theta_sample_criterion :
    Converges ↔ Tendsto (fun k : ℕ => missingTheta (1 / ((16 : ℝ)^k)^2) / 2^k)
      atTop (nhds 0) := by
  constructor
  · intro hc
    have hz (t : ℝ) (ht : 0 < t) : missingTheta t = 0 := by
      unfold missingTheta
      rw [(gaussian_missing_zero_iff _ (mul_pos Real.pi_pos ht)).mp hc, mul_zero]
    have he (k : ℕ) := hz (1 / ((16 : ℝ)^k)^2) (by positivity)
    simp only [he, zero_div]
    exact tendsto_const_nhds
  · intro h
    by_contra hn
    rw [converges_iff_no_positive_missing] at hn
    push_neg at hn
    obtain ⟨a, ha, hm, h3⟩ := missing_seed_nonmultiple_three hn
    have ha' : (a : ℝ) ≤ 16^a := by
      exact_mod_cast (Nat.lt_two_pow_self (n := a)).le.trans
        (Nat.pow_le_pow_left (by decide : 2 ≤ 16) a)
    obtain ⟨N,hN⟩ := eventually_atTop.1 (h.eventually
      (gt_mem_nhds (show (0 : ℝ) < 2 * Real.exp (-Real.pi) / 2^a by positivity)))
    have low := theta_inverse_power a ha hm h3 N (1 / ((16 : ℝ)^(N+a))^2)
      (by positivity) (by
        rw [one_div, inv_mul_le_iff₀ (by positivity), mul_one, pow_add]
        gcongr)
    have up := hN (N+a) (by omega)
    change missingTheta _ / (2 : ℝ)^(N+a) < _ at up
    rw [div_lt_iff₀ (by positivity), pow_add (2 : ℝ)] at up
    apply (not_lt_of_ge low)
    convert up using 1
    field_simp
    ring

end CollatzRunyan.GeometricSpectral
