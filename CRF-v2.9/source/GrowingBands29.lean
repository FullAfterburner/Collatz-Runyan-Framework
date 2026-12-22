import QuantitativeEscape29
namespace CRF.Block29

-- L = K+1 samples. Every integral band with A^q <= L^p is covered.
theorem growing_power19 {n A K p q : ℕ} (hn : 2 ≤ n)
    (no : ¬ ∃ j, FirstCross29 n j) (band : A^q ≤ (K+1)^p) :
    (visits18 n A K).card^(3*q) ≤ (K+1)^(q+3*p)*n^(3*q) := by
  calc
    _ = ((visits18 n A K).card^3)^q := pow_mul _ _ _
    _ ≤ ((K+1)*(A*n)^3)^q := Nat.pow_le_pow_left (visit_cube18 hn no A K) q
    _ = (K+1)^q * ((A^q)^3 * n^(3*q)) := by
      rw [mul_pow, ← pow_mul, mul_pow, ← pow_mul A q 3, Nat.mul_comm q 3]
    _ ≤ (K+1)^q * (((K+1)^p)^3 * n^(3*q)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left band 3))
    _ = _ := by
      rw [← pow_mul, Nat.mul_comm p 3, pow_add (K+1) q (3*p), Nat.mul_assoc]

theorem growing_sparse19 {n A K p q : ℕ} (hn : 2 ≤ n)
    (no : ¬ ∃ j, FirstCross29 n j) (band : A^q ≤ (K+1)^p)
    (sub : 3*p < 2*q) (r : ℕ)
    (large : (r*n)^(3*q) < (K+1)^(2*q-3*p)) :
    r*(visits18 n A K).card < K+1 := by
  have h : (r*(visits18 n A K).card)^(3*q) < (K+1)^(3*q) := by
    calc
      _ = r^(3*q)*(visits18 n A K).card^(3*q) := mul_pow _ _ _
      _ ≤ r^(3*q)*((K+1)^(q+3*p)*n^(3*q)) :=
        Nat.mul_le_mul_left _ (growing_power19 hn no band)
      _ = (K+1)^(q+3*p)*(r*n)^(3*q) := by rw [mul_pow r n]; ring
      _ < (K+1)^(q+3*p)*(K+1)^(2*q-3*p) :=
        Nat.mul_lt_mul_of_pos_left large (by positivity)
      _ = _ := by
        rw [← pow_add, show q+3*p+(2*q-3*p) = 3*q by omega]
  exact lt_of_not_ge (fun ge => (not_lt_of_ge (Nat.pow_le_pow_left ge (3*q))) h)

theorem eventual_band19 {n p q : ℕ} (hn : 2 ≤ n)
    (no : ¬ ∃ j, FirstCross29 n j) (sub : 3*p < 2*q) (r : ℕ) :
    ∀ K ≥ (r*n)^(3*q), ∀ A : ℕ, A^q ≤ (K+1)^p →
      r*(visits18 n A K).card < K+1 := by
  intro K hk A band
  apply growing_sparse19 hn no band sub r
  calc
    _ < K+1 := Nat.lt_succ_of_le hk
    _ = (K+1)^1 := (pow_one _).symm
    _ ≤ _ := Nat.pow_le_pow_right (Nat.zero_lt_succ K) (by omega)

theorem sqrt_band19 (K : ℕ) : (Nat.sqrt K)^2 ≤ (K+1)^1 := by
  rw [pow_two, pow_one]
  exact le_trans (Nat.sqrt_le K) (Nat.le_succ K)

theorem sqrt_count19 {n : ℕ} (hn : 2 ≤ n)
    (no : ¬ ∃ j, FirstCross29 n j) (K : ℕ) :
    (visits18 n (Nat.sqrt K) K).card^6 ≤ (K+1)^5*n^6 := by
  exact growing_power19 hn no (sqrt_band19 K)

theorem sqrt_sparse19 {n : ℕ} (hn : 2 ≤ n)
    (no : ¬ ∃ j, FirstCross29 n j) (r K : ℕ) (hk : (r*n)^6 ≤ K) :
    r*(visits18 n (Nat.sqrt K) K).card < K+1 := by
  exact eventual_band19 (p := 1) (q := 2) hn no (by decide) r K hk _ (sqrt_band19 K)

#print axioms growing_power19
#print axioms growing_sparse19
#print axioms eventual_band19
#print axioms sqrt_band19
#print axioms sqrt_count19
#print axioms sqrt_sparse19
end CRF.Block29
