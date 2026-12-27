import Average36
namespace CollatzRunyan.GeometricSpectral
open Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

def block37 (k : ℕ) := (range (2^k)).erase 0
def total37 (k : ℕ) := ∑ n ∈ block37 k, entry36 k 1 n
def survivors37 (k t : ℕ) := (block37 k).filter (fun n => t < entry36 k 1 n)

theorem entry_le37 (k n : ℕ) : entry36 k 1 n ≤ (k+1)^2 :=
  Nat.sInf_le (show (k+1)^2 ∈ {t : ℕ | t = (k+1)^2 ∨ shortcutOrbit t n < 2^1}
    from Or.inl rfl)

theorem tail_alive37 (k t n : ℕ) (hp : 0 < n) (ht : t < (k+1)^2) :
    t < entry36 k 1 n ↔ Alive35 t n := by
  constructor
  · intro h i hi e
    have b : entry36 k 1 n ≤ i := Nat.sInf_le
      (show i ∈ {s : ℕ | s = (k+1)^2 ∨ shortcutOrbit s n < 2^1} from
        Or.inr (by rw [e]; decide))
    omega
  · intro h
    by_contra! b
    rcases entry_spec36 k 1 n with e|e
    · omega
    have p := orbit_positive35 (entry36 k 1 n) n hp
    norm_num at e
    exact h _ b (by omega)

theorem tail_sum37 (k : ℕ) :
    total37 k = ∑ t ∈ range ((k+1)^2), (survivors37 k t).card := by
  have row (n : ℕ) : (∑ t ∈ range ((k+1)^2), if t < entry36 k 1 n then 1 else 0 : ℕ)
      = entry36 k 1 n := by
    rw [← sum_filter, show (range ((k+1)^2)).filter (fun t => t < entry36 k 1 n) =
        range (entry36 k 1 n) by
          ext i
          simp only [mem_filter, mem_range]
          have := entry_le37 k n
          omega]
    simp
  unfold total37
  calc
    _ = ∑ n ∈ block37 k, ∑ t ∈ range ((k+1)^2), if t < entry36 k 1 n then 1 else 0 :=
      sum_congr rfl (fun n _ => (row n).symm)
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro t _
      rw [← sum_filter]
      simp [survivors37]

theorem tail_lower37 (k t : ℕ) :
    (t+1) * (survivors37 k t).card ≤ total37 k := by
  calc
    _ = ∑ _n ∈ survivors37 k t, (t+1) := by simp [mul_comm]
    _ ≤ ∑ n ∈ survivors37 k t, entry36 k 1 n :=
      sum_le_sum (fun _ hn => (mem_filter.mp hn).2)
    _ ≤ total37 k := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; omega)

theorem tail_upper37 (k t : ℕ) :
    total37 k ≤ t * 2^k + (k+1)^2 * (survivors37 k t).card := by
  have b : (block37 k).card ≤ 2^k := by
    simp [block37]
  calc
    total37 k ≤ ∑ n ∈ block37 k, (t + if t < entry36 k 1 n then (k+1)^2 else 0) := by
      apply sum_le_sum
      intro n _
      have := entry_le37 k n
      split <;> omega
    _ = t * (block37 k).card + (k+1)^2 * (survivors37 k t).card := by
      rw [sum_add_distrib, ← sum_filter]
      simp [survivors37, mul_comm]
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ b) _

end
end CollatzRunyan.GeometricSpectral
