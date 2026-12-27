import ThetaCriterion33

namespace CollatzRunyan.GeometricSpectral
set_option autoImplicit false

theorem oddCount_last34 (k n : ℕ) :
    shortcutOddCount (k+1) n = shortcutOddCount k n + parity (shortcutOrbit k n) := by
  induction k generalizing n with
  | zero => simp [shortcutOddCount, shortcutOrbit]
  | succ k ih =>
    change shortcutOddCount (k+1) (shortcut n) + parity n =
      shortcutOddCount k (shortcut n) + parity n + parity (shortcutOrbit k (shortcut n))
    rw [ih]
    omega

theorem moment_pair34 (k n : ℕ) :
    9 ^ shortcutOddCount (k+1) n + 9 ^ shortcutOddCount (k+1) (n + 2^k) =
      10 * 9 ^ shortcutOddCount k n := by
  obtain ⟨h,g⟩ := binary_cylinder_affine k n 1
  simp only [mul_one] at h g
  rw [oddCount_last34, oddCount_last34 k (n+2^k), g, h, pow_add, pow_add]
  have ho : 3 ^ shortcutOddCount k n % 2 = 1 := by
    rw [Nat.pow_mod]; simp
  unfold parity
  rcases (show shortcutOrbit k n % 2 = 0 ∨ shortcutOrbit k n % 2 = 1 by omega) with e|e
  · rw [e, show (shortcutOrbit k n + 3 ^ shortcutOddCount k n) % 2 = 1 by omega]
    ring
  · rw [e, show (shortcutOrbit k n + 3 ^ shortcutOddCount k n) % 2 = 0 by omega]
    ring

theorem moment34 (k : ℕ) :
    ∑ n ∈ Finset.range (2^k), 9 ^ shortcutOddCount k n = 10^k := by
  induction k with
  | zero => simp [shortcutOddCount]
  | succ k ih =>
    rw [pow_succ, mul_two, Finset.sum_range_add, ← Finset.sum_add_distrib, pow_succ', ← ih,
        Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [Nat.add_comm (2^k) n]
    exact moment_pair34 k n

theorem weighted_orbit34 (k n : ℕ) :
    2^k * (shortcutOrbit k n + 1) ≤ 3^shortcutOddCount k n * (n + 2^k) := by
  induction k generalizing n with
  | zero => simp [shortcutOrbit, shortcutOddCount]
  | succ k ih =>
    have H : 2 * (shortcut n + 2^k) ≤ 3^parity n * (n + 2^(k+1)) := by
      have hp : 0 < (2:ℕ)^k := by positivity
      unfold shortcut parity
      rw [pow_succ]
      split
      · rename_i hn
        rw [hn, pow_zero]; omega
      · rw [show n % 2 = 1 by omega, pow_one]; omega
    simp only [shortcutOrbit, shortcutOddCount, pow_add]
    calc
      _ = 2 * (2^k * (shortcutOrbit k (shortcut n) + 1)) := by ring
      _ ≤ 2 * (3^shortcutOddCount k (shortcut n) * (shortcut n + 2^k)) :=
        Nat.mul_le_mul_left _ (ih _)
      _ = 3^shortcutOddCount k (shortcut n) * (2 * (shortcut n + 2^k)) := by ring
      _ ≤ _ := by rw [mul_assoc (3 ^ _) (3 ^ _)]; exact Nat.mul_le_mul_left _ H

theorem window34 (k j n : ℕ) (hj : j ≤ k) :
    2^k * (shortcutOrbit j n + 1) ≤ 3^k * (n+1) := by
  induction k generalizing j n with
  | zero => have : j = 0 := by omega
            simp [this, shortcutOrbit]
  | succ k ih =>
    cases j with
    | zero =>
      simp only [shortcutOrbit]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
    | succ j =>
      have H : 2 * (shortcut n+1) ≤ 3 * (n+1) := by unfold shortcut; split <;> omega
      calc
        _ = 2 * (2^k * (shortcutOrbit j (shortcut n)+1)) := by rw [shortcutOrbit]; ring
        _ ≤ 2 * (3^k * (shortcut n+1)) := Nat.mul_le_mul_left _ (ih j _ (by omega))
        _ = 3^k * (2 * (shortcut n+1)) := by ring
        _ ≤ _ := by rw [pow_succ 3, mul_assoc]; exact Nat.mul_le_mul_left _ H

end CollatzRunyan.GeometricSpectral
