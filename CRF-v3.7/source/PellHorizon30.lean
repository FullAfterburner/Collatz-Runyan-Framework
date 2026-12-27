import PellDensity30
namespace CRF.Pell30

theorem index_ratio (m : Nat) : 2*N m+1 ≤ K m := by
  cases m with
  | zero => decide
  | succ m =>
    change 2*(5*N m+2*K m+3)+1 ≤ 12*N m+5*K m+8
    omega

theorem gap_growth (n : Nat) : 64*gap n < gap (9*n+5) := by
  rw [gap_formula,gap_formula]
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.one_mul,
    Nat.mul_one, Nat.mul_comm, Nat.mul_left_comm]
  simp only [← Nat.mul_assoc]
  omega

theorem pell_growth (m : Nat) : 64*A m < A (m+1) := by
  have h : 9*N m+5 ≤ N (m+1) := by
    change 9*N m+5 ≤ 5*N m+2*K m+3
    have := index_ratio m
    omega
  apply Nat.lt_of_lt_of_le (gap_growth (N m))
  unfold A
  rw [gap_formula,gap_formula]
  exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h)
    (Nat.add_le_add_right h 1)) 1

theorem horizon_size (m : Nat) (hm : 0 < m) : 4^(3*m) < A m := by
  rw [Nat.pow_mul]
  change 64^m < A m
  induction m with
  | zero => omega
  | succ m ih =>
    rw [Nat.pow_succ,Nat.mul_comm]
    apply Nat.lt_of_le_of_lt _ (pell_growth m)
    apply Nat.mul_le_mul_left
    cases m with
    | zero => decide
    | succ j => exact Nat.le_of_lt (ih (by omega))

theorem horizon_drop (m k : Nat) (hm : 0 < m) (hk : k ≤ 3*m)
    (h : 3^(odds m k) < 2^k) : afterSteps k (A m) < A m := by
  have h1 := Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 4) hk)
    (horizon_size m hm)
  have h2 := affine_upper m k
  have h3 := Nat.mul_le_mul_right (A m) (show 3^(odds m k)+1 ≤ 2^k from h)
  rw [Nat.add_mul,Nat.one_mul] at h3
  apply Nat.lt_of_not_ge
  intro e
  have h4 := Nat.mul_le_mul_left (2^k) e
  omega

theorem horizon_obstruction (m : Nat) (hm : 0 < m) (h : NeverDrop m) :
    ∀ k, k ≤ 3*m → 2^k ≤ 3^(odds m k) := by
  intro k hk
  exact Nat.le_of_not_gt (fun t => Nat.not_lt_of_ge (h k) (horizon_drop m k hm hk t))

theorem linear_test (P : Nat → Prop) (q : Nat) (hq : 0 < q)
    (test : ∀ m, 27*q ≤ m → P m → 2^(8*(10*q)) ≤ 3^(odds m (8*(10*q)))) :
    ∀ b n : Nat, 2*q*(27*q+2^(8*(10*q))) < n →
      q*window b (mark P) n < n := by
  let k := 8*(10*q)
  let B := 27*q
  let d := 2^k
  have hd : 0 < d := Nat.pow_pos (by decide)
  have bound (a : Nat) (ha : B ≤ a) : 2*q*window a (mark P) d ≤ d := by
    let g := fun i => if 2^k ≤ 3^(odds i k) then 1 else 0
    have step_bound (l : Nat) : window a (mark P) l ≤ window a g l := by
      induction l with
      | zero => exact Nat.le_refl _
      | succ l ih =>
        rw [window,window]
        apply Nat.add_le_add ih
        unfold mark
        split
        next hp =>
          have u := test (a+l) (Nat.le_trans ha (Nat.le_add_right _ _)) hp
          simp [g,k,u]
        next => exact Nat.zero_le _
    exact Nat.le_trans (Nat.mul_le_mul_left _ (step_bound d)) (sparse_block a q hq)
  intro b n hn
  change 2*q*(B+d) < n at hn
  have cap (i) : mark P i ≤ 1 := by unfold mark; split <;> omega
  have t := tile _ cap B d q hd bound b n
  rw [Nat.mul_assoc 2 q] at t
  change q*window b (mark P) n < n
  omega

theorem linear_depth_descent (q : Nat) (hq : 0 < q) :
    ∀ b n : Nat, 2*q*(27*q+2^(8*(10*q))) < n →
      q*window b (mark (fun m => A m ≤ afterSteps (8*(10*q)) (A m))) n < n := by
  apply linear_test _ q hq
  intro m hm h
  exact Nat.le_of_not_gt (fun t => Nat.not_lt_of_ge h (horizon_drop m (8*(10*q)) (by omega) (by omega) t))

end CRF.Pell30
#print axioms CRF.Pell30.index_ratio
#print axioms CRF.Pell30.gap_growth
#print axioms CRF.Pell30.pell_growth
#print axioms CRF.Pell30.horizon_size
#print axioms CRF.Pell30.horizon_drop
#print axioms CRF.Pell30.horizon_obstruction
#print axioms CRF.Pell30.linear_test
#print axioms CRF.Pell30.linear_depth_descent
