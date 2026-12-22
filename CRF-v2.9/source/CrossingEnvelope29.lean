import FirstCrossing29

/- Stage 6. Adapt the archived SurvivingResidueTree envelope to the
   natural-valued shortcut and prefix counts used in CRF.Block29. -/
namespace CRF.Block29

def envelope29 : ℕ → ℕ
  | 0 => 0
  | s+1 => 3 * envelope29 s + 2 ^ Nat.log2 (3^s)

theorem odds_end29 (k n : ℕ) :
    prefixOdds (k+1) n = prefixOdds k n + run k n % 2 := by
  induction k generalizing n with
  | zero => simp [prefixOdds, run]
  | succ k ih =>
    change n%2 + prefixOdds (k+1) (step n) =
      (n%2 + prefixOdds k (step n)) + run k (step n)%2
    rw [ih, Nat.add_assoc]

theorem orbit_end29 (k n : ℕ) : run (k+1) n = step (run k n) := by
  exact run_join k 1 n

theorem prefix_envelope29 (k n : ℕ)
    (hp : ∀ j : ℕ, j < k → 2^j ≤ 3^prefixOdds j n) :
    2^k * run k n ≤ 3^prefixOdds k n * n + envelope29 (prefixOdds k n) := by
  induction k with
  | zero => simp [run, prefixOdds, envelope29]
  | succ k ih =>
    have prev := ih (fun j hj => hp j (by omega))
    have idx : k ≤ Nat.log2 (3^prefixOdds k n) :=
      (Nat.le_log2 (by positivity : (3:ℕ)^prefixOdds k n ≠ 0)).2 (hp k (by omega))
    have w : (2:ℕ)^k ≤ 2^Nat.log2 (3^prefixOdds k n) :=
      Nat.pow_le_pow_right (by decide) idx
    rw [orbit_end29, odds_end29, pow_succ, Nat.mul_assoc]
    rcases (show run k n % 2 = 0 ∨ run k n % 2 = 1 by omega) with e | e
    · have he : 2 * step (run k n) = run k n := by
        unfold step
        rw [if_pos e]
        omega
      rw [e, Nat.add_zero, he]
      exact prev
    · have ho : 2 * step (run k n) = 3 * run k n + 1 := by
        unfold step
        rw [if_neg (by omega)]
        omega
      rw [e, ho, envelope29, pow_succ]
      calc
        _ = 3 * (2^k * run k n) + 2^k := by ring
        _ ≤ 3 * (3^prefixOdds k n*n + envelope29 (prefixOdds k n)) +
            2^Nat.log2 (3^prefixOdds k n) := Nat.add_le_add (Nat.mul_le_mul_left 3 prev) w
        _ = _ := by ring

theorem crossing_cutoff29 {n k : ℕ} (h : FirstCross29 n k) (nd : n ≤ run k n) :
    n ≤ envelope29 (prefixOdds k n) / (2^k - 3^prefixOdds k n) := by
  have p : 0 < (2:ℕ)^k - 3^prefixOdds k n := Nat.sub_pos_of_lt h.1
  apply (Nat.le_div_iff_mul_le p).2
  rw [Nat.mul_comm]
  exact exception_budget29 (prefix_envelope29 k n h.2) nd

#print axioms odds_end29
#print axioms orbit_end29
#print axioms prefix_envelope29
#print axioms crossing_cutoff29
end CRF.Block29
