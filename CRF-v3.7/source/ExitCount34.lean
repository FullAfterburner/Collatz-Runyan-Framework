import Escape34
namespace CollatzRunyan.GeometricSpectral
set_option autoImplicit false

theorem shortcut_add34 (k j n : ℕ) :
    shortcutOrbit (k+j) n = shortcutOrbit j (shortcutOrbit k n) := by
  induction k generalizing n with
  | zero => simp [shortcutOrbit]
  | succ k ih => rw [Nat.succ_add, shortcutOrbit, ih]; rfl

def Escapes34 (k n : ℕ) : Prop :=
  ∃ j ≤ 2*k, 4^k < shortcutOrbit j n

theorem exit_cost34 (k n : ℕ) (hn : n < 2^k) (he : Escapes34 k n) :
    64^k ≤ 4 * 9^k * 9^shortcutOddCount k n := by
  obtain ⟨j,hj,h⟩ := he
  have hkj : k < j := by
    by_contra! hle
    have b := window34 k j n hle
    have c := Nat.mul_le_mul (Nat.pow_le_pow_left (show 3 ≤ 4 by decide) k)
      (show n+1 ≤ 2^k from hn)
    rw [mul_comm (4^k)] at c
    have hh := Nat.le_of_mul_le_mul_left (b.trans c) (show 0 < 2^k by positivity)
    omega
  have m : shortcutOrbit k n + 1 ≤ 2 * 3^shortcutOddCount k n := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^k by positivity)
    apply (weighted_orbit34 k n).trans
    calc
      _ ≤ 3^shortcutOddCount k n * (2^k + 2^k) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have b := window34 k (j-k) (shortcutOrbit k n) (by omega)
  rw [← shortcut_add34, Nat.add_sub_of_le hkj.le] at b
  have c : 8^k ≤ 3^k * (2 * 3^shortcutOddCount k n) := by
    rw [show (8:ℕ) = 2 * 4 by decide, mul_pow]
    exact (Nat.mul_le_mul_left _ (show 4^k ≤ shortcutOrbit j n + 1 by omega)).trans
      (b.trans (Nat.mul_le_mul_left _ m))
  calc
    64^k = (8^k)^2 := by rw [← pow_mul, mul_comm k, pow_mul]; norm_num
    _ ≤ (3^k * (2 * 3^shortcutOddCount k n))^2 := Nat.pow_le_pow_left c _
    _ = _ := by
      simp only [mul_pow, ← pow_mul]
      rw [show (9:ℕ) = 3^2 by decide, ← pow_mul, ← pow_mul, mul_comm k 2,
        mul_comm (shortcutOddCount k n) 2]
      ring

noncomputable def exits34 (k : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (2^k)).filter (Escapes34 k)

theorem exit_count34 (k : ℕ) :
    (exits34 k).card * 64^k ≤ 4 * 90^k := by
  classical
  have sub : exits34 k ⊆ Finset.range (2^k) := Finset.filter_subset _ _
  calc
    _ = ∑ _n ∈ exits34 k, 64^k := by simp
    _ ≤ ∑ n ∈ exits34 k, 4 * 9^k * 9^shortcutOddCount k n := by
      apply Finset.sum_le_sum
      intro n hn
      exact exit_cost34 k n (Finset.mem_range.mp (sub hn)) (Finset.mem_filter.mp hn).2
    _ ≤ ∑ n ∈ Finset.range (2^k), 4 * 9^k * 9^shortcutOddCount k n :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; exact Nat.zero_le _)
    _ = _ := by rw [← Finset.mul_sum, moment34, mul_assoc, ← mul_pow]; norm_num

end CollatzRunyan.GeometricSpectral
