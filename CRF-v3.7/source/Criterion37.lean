import Tails37
namespace CollatzRunyan.GeometricSpectral
open Finset
open scoped Classical
set_option autoImplicit false

def SmallMean37 : Prop :=
  ∀ c : ℝ, 0 < c → ∀ K : ℕ, ∃ k ≥ K,
    (total37 k : ℝ) < c * (2:ℝ)^k * ((k:ℝ)+1)^2

def SmallTail37 : Prop :=
  ∀ e : ℝ, 0 < e → e < 1 → ∀ K : ℕ, ∃ k ≥ K,
    ((survivors37 k ⌊e * ((k:ℝ)+1)^2⌋₊).card : ℝ) < e * (2:ℝ)^k

theorem mean_tail37 : SmallMean37 ↔ SmallTail37 := by
  constructor
  · intro h e he _ K
    obtain ⟨k,hk,b⟩ := h (e^2) (by positivity) K
    refine ⟨k,hk,?_⟩
    let t := ⌊e * ((k:ℝ)+1)^2⌋₊
    have l : ((t:ℝ)+1) * (survivors37 k t).card ≤ (total37 k : ℝ) := by
      exact_mod_cast tail_lower37 k t
    by_contra! big
    have f : e*((k:ℝ)+1)^2 ≤ (t:ℝ)+1 := (Nat.lt_floor_add_one _).le
    have q := mul_le_mul f big (by positivity) (by positivity)
    exact (not_lt_of_ge (q.trans l)) (by convert b using 1; ring)
  · intro h c hc K
    let e := min (c/2) (1/2)
    have he : 0 < e := by unfold e; positivity
    have he1 : e < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    obtain ⟨k,hk,b⟩ := h e he he1 K
    refine ⟨k,hk,?_⟩
    let t := ⌊e * ((k:ℝ)+1)^2⌋₊
    have l : (total37 k : ℝ) ≤ (t:ℝ)*2^k + ((k:ℝ)+1)^2 * (survivors37 k t).card := by
      exact_mod_cast tail_upper37 k t
    have f : (t:ℝ) ≤ e*((k:ℝ)+1)^2 := Nat.floor_le (by positivity)
    have q := add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_right f (by positivity : (0:ℝ) ≤ 2^k))
      (mul_lt_mul_of_pos_left b (by positivity : (0:ℝ) < ((k:ℝ)+1)^2))
    apply lt_of_lt_of_le (l.trans_lt q)
    have h2 : 2*e ≤ c := by linarith [show e ≤ c/2 from min_le_left _ _]
    convert mul_le_mul_of_nonneg_right h2 (by positivity : (0:ℝ) ≤ 2^k * ((k:ℝ)+1)^2) using 1 <;> ring

theorem mean_converges37 (external : Mazur36)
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

theorem tail_converges37 (external : Mazur36) (small : SmallTail37) : Converges := by
  apply mean_converges37 external
  simpa only [SmallMean37,total37,block37,Nat.cast_sum,Nat.cast_add,Nat.cast_one]
    using mean_tail37.mpr small

end CollatzRunyan.GeometricSpectral
