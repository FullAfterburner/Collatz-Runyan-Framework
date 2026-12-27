import Average36
namespace CollatzRunyan.GeometricSpectral
open Finset
open scoped Classical
set_option autoImplicit false

-- A supplementary statement check. No named declaration is added.
example (external : Mazur36)
    (small : ∀ c : ℝ, 0 < c → ∀ K : ℕ, ∃ k ≥ K,
      (∑ n ∈ (range (2^k)).erase 0, (entry36 k 1 n : ℝ)) <
        c * (2:ℝ)^k * ((k+1:ℕ) : ℝ)^2) : Converges := by
  by_contra bad
  obtain ⟨c,hc,K,h⟩ := amplification36 external bad
  obtain ⟨k,hk,lt⟩ := small c hc K
  have sub : missingBlock34 k ⊆ (range (2^k)).erase 0 := by
    intro n hn
    obtain ⟨hr,hp,_⟩ := mem_filter.mp hn
    exact mem_erase.mpr ⟨hp.ne',hr⟩
  apply (not_le_of_gt lt)
  calc
    _ ≤ ((missingBlock34 k).card : ℝ) * ((k+1:ℕ) : ℝ)^2 :=
      mul_le_mul_of_nonneg_right (h k hk) (sq_nonneg _)
    _ = ∑ _n ∈ missingBlock34 k, ((k+1:ℕ) : ℝ)^2 := by simp
    _ = ∑ n ∈ missingBlock34 k, (entry36 k 1 n : ℝ) := by
      apply sum_congr rfl
      intro n hn
      obtain ⟨_,hp,hm⟩ := mem_filter.mp hn
      rw [cap36 k n hp hm, Nat.cast_pow]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
end CollatzRunyan.GeometricSpectral
