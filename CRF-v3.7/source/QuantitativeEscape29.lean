import ParityBand29
namespace CRF.Block29

theorem escape_gap18 {n A K : ℕ} (hn : 2 ≤ n) (ha : 1 ≤ A)
    (size : 2*A^3*n^2 ≤ K^2) :
    (n-1+K)*(A*n)^3 < (n-1)*(n+K)^3 := by
  have pn : 0 < n := by omega
  have pa : 0 < A := by omega
  have h : (A*n)^3 ≤ (n-1)*(n+K)^2 := by
    calc
      _ = n*(A^3*n^2) := by ring
      _ ≤ (2*(n-1))*(A^3*n^2) := Nat.mul_le_mul_right _ (by omega)
      _ = (n-1)*(2*A^3*n^2) := by ring
      _ ≤ (n-1)*(n+K)^2 := Nat.mul_le_mul_left _
        (le_trans size (Nat.pow_le_pow_left (by omega) 2))
  calc
    _ < (n+K)*(A*n)^3 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ ≤ (n+K)*((n-1)*(n+K)^2) := Nat.mul_le_mul_left _ h
    _ = _ := by ring

theorem escape_at18 {n A K : ℕ} (hn : 2 ≤ n)
    (no : ¬ ∃ j, FirstCross29 n j) (ha : 1 ≤ A)
    (size : 2*A^3*n^2 ≤ K^2) :
    ∃ i ≤ K, A*2^i < 3^prefixOdds i n := by
  have gap := escape_gap18 hn ha size
  have g : (n-1+K)*(A*n)^3 < (n-1)*(1*(n+K))^3 := by
    rw [one_mul]
    exact gap
  simpa only [one_mul] using forced_exit17 hn no g

theorem quadratic_escape18 {n : ℕ} (hn : 2 ≤ n)
    (no : ¬ ∃ j, FirstCross29 n j) (A : ℕ) (ha : 1 ≤ A) :
    ∃ i ≤ 2*A^2*n, A*2^i < 3^prefixOdds i n := by
  apply escape_at18 hn no ha
  calc
    _ = 1*(2*A^3*n^2) := by ring
    _ ≤ (2*A)*(2*A^3*n^2) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

def visits18 (n A K : ℕ) : Finset ℕ :=
  (Finset.range (K+1)).filter (fun i => 3^prefixOdds i n ≤ A*2^i)

theorem visit_cube18 {n : ℕ} (hn : 2 ≤ n)
    (no : ¬ ∃ j, FirstCross29 n j) (A K : ℕ) :
    (visits18 n A K).card^3 ≤ (K+1)*(A*n)^3 := by
  let S := visits18 n A K
  by_cases ne : S.Nonempty
  · have d : ∀ i ∈ S, i ≤ K := by
      intro i hi
      exact Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
    have b : ∀ i ∈ S, 1*3^prefixOdds i n ≤ A*2^i := by
      intro i hi
      rw [one_mul]
      exact (Finset.mem_filter.mp hi).2
    have t := band_count17 hn no S ne d b
    rw [one_mul] at t
    have p : 0 < n-1 := by omega
    have u : n-1+K ≤ (K+1)*(n-1) := by
      have e := Nat.le_mul_of_pos_right K p
      rw [Nat.add_mul, one_mul]
      omega
    change S.card^3 ≤ _
    refine Nat.le_of_mul_le_mul_right ?_ p
    calc
      _ = (n-1)*S.card^3 := by ring
      _ ≤ (n-1)*(n-1+S.card)^3 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
      _ ≤ (n-1+K)*(A*n)^3 := t
      _ ≤ ((K+1)*(n-1))*(A*n)^3 := Nat.mul_le_mul_right _ u
      _ = _ := by ring
  · have z : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp ne
    change S.card^3 ≤ _
    simp [z]

theorem sparse18 {n : ℕ} (hn : 2 ≤ n)
    (no : ¬ ∃ j, FirstCross29 n j) (A q K : ℕ)
    (large : (q*A*n)^3 < (K+1)^2) :
    q*(visits18 n A K).card < K+1 := by
  have h : (q*(visits18 n A K).card)^3 < (K+1)^3 := by
    calc
      _ = q^3*(visits18 n A K).card^3 := by ring
      _ ≤ q^3*((K+1)*(A*n)^3) := Nat.mul_le_mul_left _ (visit_cube18 hn no A K)
      _ = (K+1)*(q*A*n)^3 := by ring
      _ < (K+1)*(K+1)^2 := Nat.mul_lt_mul_of_pos_left large (Nat.zero_lt_succ K)
      _ = _ := by ring
  exact lt_of_not_ge (fun ge => (not_lt_of_ge (Nat.pow_le_pow_left ge 3)) h)

#print axioms escape_gap18
#print axioms escape_at18
#print axioms quadratic_escape18
#print axioms visit_cube18
#print axioms sparse18
end CRF.Block29
