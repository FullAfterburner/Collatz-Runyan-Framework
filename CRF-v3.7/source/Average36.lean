import Moment36
namespace CollatzRunyan.GeometricSpectral
open Finset
set_option autoImplicit false

def Relaxed36 : Prop :=
  ∃ b : ℝ, b < 1/8 ∧ ∀ K : ℕ, ∃ k ≥ K, P36 k 1 ≤ (2:ℝ)^k * Real.exp (b*k)

theorem obstruction36 (external : Mazur36) (bad : ¬ Converges) :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∀ k ≥ K,
      c * (2:ℝ)^k * Real.exp ((k:ℝ)/8) ≤ P36 k 1 := by
  obtain ⟨c,hc,K,h⟩ := amplification36 external bad
  refine ⟨c,hc,K+1,?_⟩
  intro k hk
  exact le_trans (mul_le_mul (h k (by omega)) (tilt_lower36 k (by omega))
    (Real.exp_pos _).le (by positivity)) (moment_lower36 k)

theorem conditional36 (external : Mazur36) (estimate : Relaxed36) : Converges := by
  by_contra bad
  obtain ⟨c,hc,K,h⟩ := obstruction36 external bad
  obtain ⟨b,hb,good⟩ := estimate
  obtain ⟨N,hN⟩ := exists_nat_gt (-Real.log c / (1/8-b))
  obtain ⟨k,hk,upper⟩ := good (max N K)
  have hn : -Real.log c / (1/8-b) < (k:ℝ) :=
    hN.trans_le (Nat.cast_le.mpr (le_of_max_le_left hk))
  have e := (div_lt_iff₀ (sub_pos.mpr hb)).mp hn
  have lt : Real.exp (b*k) < c * Real.exp ((k:ℝ)/8) := by
    have q : b*k < Real.log c + (k:ℝ)/8 := by nlinarith
    simpa only [Real.exp_add, Real.exp_log hc] using Real.exp_lt_exp.mpr q
  have r := mul_lt_mul_of_pos_left lt (by positivity : 0 < (2:ℝ)^k)
  rw [← mul_assoc, mul_comm ((2:ℝ)^k) c] at r
  exact (not_lt_of_ge ((h k (le_of_max_le_right hk)).trans upper)) r

/-- A possibly different logarithmic budget at each scale. -/
theorem budget36 (k : ℕ) (u : ℕ → ℝ) (m : ℕ)
    (h : ∀ i < m, P36 k (i+1) ≤ Real.exp (u i) * P36 k (i+2)) :
    P36 k 1 ≤ Real.exp (∑ i ∈ range m, u i) * P36 k (m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, Real.exp_add, mul_assoc]
    exact (ih (fun i hi => h i (by omega))).trans
      (mul_le_mul_of_nonneg_left (h m (by omega)) (Real.exp_pos _).le)

theorem averaged36 (external : Mazur36) (b : ℝ) (hb : b < 1/8)
    (h : ∀ K : ℕ, ∃ k ≥ K, ∃ u : ℕ → ℝ,
      (∀ i < k-1, P36 k (i+1) ≤ Real.exp (u i) * P36 k (i+2)) ∧
      (∑ i ∈ range (k-1), u i) ≤ b*k) : Converges := by
  apply conditional36 external
  refine ⟨b,hb,?_⟩
  intro K
  obtain ⟨k,hk,u,hu,hb'⟩ := h (K+1)
  refine ⟨k, by omega, ?_⟩
  have p := budget36 k u (k-1) hu
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at p
  rw [mul_comm ((2:ℝ)^k)]
  exact p.trans ((mul_le_mul_of_nonneg_left (moment_top36 k) (Real.exp_pos _).le).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hb') (by positivity)))

end CollatzRunyan.GeometricSpectral

namespace CollatzRunyan.GeometricSpectral
open Finset
set_option autoImplicit false

theorem moment_upper36 (k : ℕ) (hk : 0 < k) :
    P36 k 1 ≤ (2:ℝ)^k * Real.exp ((k:ℝ)/8 + 3/8) := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hz : 1 ≤ z36 k := by unfold z36; exact le_add_of_nonneg_right (by positivity)
  have he : (z36 k)^((k+1)^2) ≤ Real.exp ((k:ℝ)/8 + 3/8) := by
    have hpos : 0 < z36 k := by linarith
    apply (Real.log_le_iff_le_exp (by positivity)).mp
    rw [Real.log_pow]
    apply (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hpos)
      (by positivity : 0 ≤ (((k+1)^2 : ℕ) : ℝ))).trans
    unfold z36
    push_cast
    rw [add_sub_cancel_left]
    field_simp
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  let A := Real.exp ((k:ℝ)/8 + 3/8)
  calc
    P36 k 1 ≤ ∑ _n ∈ (range (2^k)).erase 0, A := by
      unfold P36
      apply sum_le_sum
      intro n _
      have ht : entry36 k 1 n ≤ (k+1)^2 :=
        Nat.sInf_le (show (k+1)^2 ∈ {t : ℕ | t = (k+1)^2 ∨ shortcutOrbit t n < 2^1}
          from Or.inl rfl)
      exact (pow_le_pow_right₀ hz ht).trans he
    _ ≤ ∑ _n ∈ range (2^k), A :=
      sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (by intros; exact (Real.exp_pos _).le)
    _ = _ := by simp [A]

theorem sparse36 (external : Mazur36)
    (gap : ∀ c : ℝ, 0 < c → ∀ K : ℕ, ∃ k ≥ K,
      P36 k 1 < c * (2:ℝ)^k * Real.exp ((k:ℝ)/8)) : Converges := by
  by_contra bad
  obtain ⟨c,hc,K,h⟩ := obstruction36 external bad
  obtain ⟨k,hk,lt⟩ := gap c hc K
  exact (not_lt_of_ge (h k hk)) lt

end CollatzRunyan.GeometricSpectral
