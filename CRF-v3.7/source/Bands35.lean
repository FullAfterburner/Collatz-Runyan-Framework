import Transfer35
namespace CollatzRunyan.GeometricSpectral
set_option autoImplicit false
open Finset

noncomputable def bandLoad35 (k : ℕ) : ℕ :=
  ∑ y ∈ endpoints35 k, 2^Nat.log 2 (mass35 k y) * gate35 (k^2+1) y

theorem mass_pos35 (k y : ℕ) (hy : y ∈ endpoints35 k) : 0 < mass35 k y := by
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hy
  exact card_pos.mpr ⟨n, mem_filter.mpr ⟨hn,rfl⟩⟩

theorem bands35 (k : ℕ) :
    bandLoad35 k ≤ (late34 k ((k+1)^2)).card ∧
    (late34 k ((k+1)^2)).card ≤ 2 * bandLoad35 k := by
  rw [show (k+1)^2 = 2*k+(k^2+1) by ring, transfer35]
  unfold bandLoad35
  constructor
  · apply sum_le_sum
    intro y hy
    exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 (mass_pos35 k y hy).ne')
  · rw [Finset.mul_sum]
    apply sum_le_sum
    intro y _
    rw [← mul_assoc]
    apply Nat.mul_le_mul_right
    simpa only [pow_succ'] using (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (mass35 k y)).le

theorem missing_bands35 (k : ℕ) :
    (missingBlock34 k).card * 64^k ≤ 4 * 90^k + 2 * bandLoad35 k * 64^k :=
  (late_bound34 k ((k+1)^2)).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (bands35 k).2) _)

theorem late_delay35 (k n : ℕ) (h : n ∈ late34 k ((k+1)^2)) :
    ∃ j < k, ∃ s, s + (j+2)^2 ≤ (k+1)^2 ∧
      2^(j+1) ≤ shortcutOrbit s n ∧ shortcutOrbit s n < 2^(j+2) ∧
      ¬ Drop35 j (shortcutOrbit s n) := by
  classical
  obtain ⟨hr,hp,_,hs⟩ := mem_filter.mp h
  exact delayed_scale35 k n hp ((mem_range.mp hr).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))) hs

end CollatzRunyan.GeometricSpectral
