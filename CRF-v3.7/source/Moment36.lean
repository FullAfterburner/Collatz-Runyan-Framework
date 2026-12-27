import Bridge36
namespace CollatzRunyan.GeometricSpectral
open Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

def entry36 (k j n : ℕ) := sInf {t : ℕ | t = (k+1)^2 ∨ shortcutOrbit t n < 2^j}
def z36 (k : ℕ) : ℝ := 1 + 1 / (8*(k:ℝ))
def P36 (k j : ℕ) : ℝ :=
  ∑ n ∈ (range (2^k)).erase 0, (z36 k)^entry36 k j n

theorem entry_spec36 (k j n : ℕ) :
    entry36 k j n = (k+1)^2 ∨ shortcutOrbit (entry36 k j n) n < 2^j :=
  Nat.sInf_mem (show {t : ℕ | t = (k+1)^2 ∨ shortcutOrbit t n < 2^j}.Nonempty from
    ⟨(k+1)^2, Or.inl rfl⟩)

theorem cap36 (k n : ℕ) (hp : 0 < n) (hm : Missing n) :
    entry36 k 1 n = (k+1)^2 := by
  rcases entry_spec36 k 1 n with h|h
  · exact h
  have p := orbit_positive35 (entry36 k 1 n) n hp
  have eq : shortcutOrbit (entry36 k 1 n) n = 1 := by norm_num at h; omega
  exact False.elim (hm ((shortcut_orbit_basin_iff _ n).mp (eq.symm ▸ basin_one : Basin (shortcutOrbit (entry36 k 1 n) n))))

theorem moment_lower36 (k : ℕ) :
    ((missingBlock34 k).card : ℝ) * (z36 k)^((k+1)^2) ≤ P36 k 1 := by
  have sub : missingBlock34 k ⊆ (range (2^k)).erase 0 := by
    intro n hn
    obtain ⟨hr,hp,_⟩ := mem_filter.mp hn
    exact mem_erase.mpr ⟨hp.ne',hr⟩
  calc
    _ = ∑ _n ∈ missingBlock34 k, (z36 k)^((k+1)^2) := by simp
    _ = ∑ n ∈ missingBlock34 k, (z36 k)^entry36 k 1 n := by
      apply sum_congr rfl
      intro n hn
      obtain ⟨_,hp,hm⟩ := mem_filter.mp hn
      rw [cap36 k n hp hm]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (by intros; unfold z36; positivity)

theorem moment_top36 (k : ℕ) : P36 k k ≤ (2:ℝ)^k := by
  unfold P36
  calc
    _ ≤ ∑ _n ∈ (range (2^k)).erase 0, (1:ℝ) := by
      apply sum_le_sum
      intro n hn
      have h : entry36 k k n ≤ 0 :=
        Nat.sInf_le (show (0:ℕ) ∈ {t : ℕ | t = (k+1)^2 ∨ shortcutOrbit t n < 2^k}
          from Or.inr (mem_range.mp (mem_of_mem_erase hn)))
      rw [Nat.eq_zero_of_le_zero h,pow_zero]
    _ ≤ ∑ _n ∈ range (2^k), (1:ℝ) :=
      sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (by intros; norm_num)
    _ = _ := by simp

theorem tilt_lower36 (k : ℕ) (hk : 0 < k) :
    Real.exp ((k:ℝ)/8) ≤ (z36 k)^((k+1)^2) := by
  have hz : 0 < z36 k := by unfold z36; positivity
  apply (Real.le_log_iff_exp_le (by positivity)).mp
  rw [Real.log_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hz) (by positivity))
  push_cast
  have h : 1 - (z36 k)⁻¹ = 1 / (8*(k:ℝ)+1) := by
    unfold z36
    field_simp
  rw [h, ← div_eq_mul_one_div, div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

end
end CollatzRunyan.GeometricSpectral
