import ResidueDescent29

/- Stage 5. Conditional reduction only. Neither the numeric table nor the
   archived integer-orbit envelope bridge is certified by this file. -/
namespace CRF.Block29

def FirstCross29 (n k : ℕ) : Prop :=
  3^prefixOdds k n < 2^k ∧ ∀ j : ℕ, j < k → 2^j ≤ 3^prefixOdds j n

theorem no_earlier_drop29 {n k : ℕ} (h : FirstCross29 n k) :
    ∀ j : ℕ, j < k → n ≤ run j n := by
  intro j hj
  by_contra! hd
  exact (not_lt_of_ge (h.2 j hj)) (drop_forces_contraction29 j n hd)

theorem exception_budget29 {n k E : ℕ}
    (env : 2^k*run k n ≤ 3^prefixOdds k n*n + E)
    (nd : n ≤ run k n) :
    (2^k-3^prefixOdds k n)*n ≤ E := by
  have le := Nat.mul_le_mul_left (2^k) nd
  rw [Nat.sub_mul]
  omega

theorem finite_reduction29 {n k E B : ℕ} (hn : 2 ≤ n)
    (h : FirstCross29 n k)
    (env : 2^k*run k n ≤ 3^prefixOdds k n*n + E)
    (cap : E < (2^k-3^prefixOdds k n)*(B+1))
    (small : ∀ r : ℕ, 2 ≤ r → r ≤ B → FirstCross29 r k → run k r < r) :
    run k n < n := by
  by_cases hb : n ≤ B
  · exact small n hn hb h
  · by_contra! nd
    have t := exception_budget29 env nd
    have le := Nat.mul_le_mul_left (2^k-3^prefixOdds k n)
      (show B+1 ≤ n by omega)
    omega

#print axioms no_earlier_drop29
#print axioms exception_budget29
#print axioms finite_reduction29
end CRF.Block29
