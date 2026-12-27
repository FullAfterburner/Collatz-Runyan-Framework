import BoundedCrossing29

/- CRF v2.9 Stage 7. Keep the unused part of the Stage 6 envelope.
   No subtraction on naturals is needed to propagate the credit. -/
namespace CRF.Block29

def Credit29 (n k w : ℕ) : Prop :=
  2^k * run k n + w ≤ 3^prefixOdds k n*n + envelope29 (prefixOdds k n)

theorem credit_step29 {n k w : ℕ} (h : Credit29 n k w)
    (prior : 2^k ≤ 3^prefixOdds k n) :
    Credit29 n (k+1) (3^(run k n % 2)*w) := by
  unfold Credit29 at *
  have idx : k ≤ Nat.log2 (3^prefixOdds k n) :=
    (Nat.le_log2 (by positivity : (3:ℕ)^prefixOdds k n ≠ 0)).2 prior
  have wt : (2:ℕ)^k ≤ 2^Nat.log2 (3^prefixOdds k n) :=
    Nat.pow_le_pow_right (by decide) idx
  rw [orbit_end29, odds_end29, pow_succ, Nat.mul_assoc]
  rcases (show run k n % 2 = 0 ∨ run k n % 2 = 1 by omega) with e | e
  · have he : 2 * step (run k n) = run k n := by
      unfold step
      rw [if_pos e]
      omega
    rw [e, Nat.add_zero, he, pow_zero, one_mul]
    exact h
  · have ho : 2 * step (run k n) = 3 * run k n + 1 := by
      unfold step
      rw [if_neg (by omega)]
      omega
    rw [e, ho, envelope29, pow_one, pow_succ]
    calc
      _ = 3 * (2^k * run k n + w) + 2^k := by ring
      _ ≤ 3 * (3^prefixOdds k n*n + envelope29 (prefixOdds k n)) +
          2^Nat.log2 (3^prefixOdds k n) := Nat.add_le_add (Nat.mul_le_mul_left 3 h) wt
      _ = _ := by ring

theorem propagate29 {n j w : ℕ} (start : Credit29 n j w) (k : ℕ) (hj : j ≤ k)
    (prior : ∀ t : ℕ, t < k → 2^t ≤ 3^prefixOdds t n) :
    j ≤ k ∧ prefixOdds j n ≤ prefixOdds k n ∧
      Credit29 n k (3^(prefixOdds k n - prefixOdds j n)*w) := by
  induction k with
  | zero =>
    have e : j = 0 := by omega
    subst j
    simpa [Credit29] using start
  | succ k ih =>
    by_cases eq : j = k+1
    · subst j
      simpa [Credit29] using start
    obtain ⟨_, le, h⟩ := ih (by omega) (fun t ht => prior t (by omega))
    have nextStep := credit_step29 h (prior k (by omega))
    refine ⟨hj, ?_, ?_⟩
    · rw [odds_end29]
      omega
    · have ex : prefixOdds (k+1) n - prefixOdds j n =
          run k n % 2 + (prefixOdds k n - prefixOdds j n) := by
        rw [odds_end29]
        omega
      rw [ex, pow_add, Nat.mul_assoc]
      exact nextStep

theorem refined_descent29 {n k j w : ℕ} (cross : FirstCross29 n k)
    (hj : j ≤ k) (start : Credit29 n j w)
    (budget : envelope29 (prefixOdds k n) <
      (2^k - 3^prefixOdds k n)*n + 3^(prefixOdds k n - prefixOdds j n)*w) :
    run k n < n := by
  have h := (propagate29 start k hj cross.2).2.2
  unfold Credit29 at h
  rw [Nat.sub_mul] at budget
  have pos := Nat.mul_le_mul_right n cross.1.le
  by_contra! nd
  have ge := Nat.mul_le_mul_left (2^k) nd
  omega

#print axioms credit_step29
#print axioms propagate29
#print axioms refined_descent29
end CRF.Block29
