import PellCounts30
namespace CRF.Pell30

-- Integer epsilon formulation, uniform over starting indices.
def UniformZero (P : Nat → Prop) : Prop :=
  ∀ q : Nat, 0 < q → ∃ L : Nat, ∀ b n : Nat, L ≤ n →
    q * window b (fun i => @ite Nat (P i) (Classical.propDecidable _) 1 0) n < n

def Survivor (m : Nat) := ∀ k, 2^k ≤ 3^(odds m k)
def NeverDrop (m : Nat) := ∀ k, A m ≤ afterSteps k (A m)

theorem index_lt_A (m : Nat) : m < A m := by
  induction m with
  | zero => decide
  | succ m ih => have := increasing m; omega

theorem step_end (x k : Nat) : afterSteps (k+1) x = step (afterSteps k x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => exact ih (step x)

theorem affine_upper (m k : Nat) :
    2^k * afterSteps k (A m) ≤ 3^(odds m k)*A m + 4^k := by
  induction k with
  | zero => simp [afterSteps,odds,window]
  | succ k ih =>
    have o : odds m (k+1) = odds m k + afterSteps k (A m)%2 := by
      unfold odds; rw [window,Nat.zero_add]; rfl
    have t : 2^k ≤ 4^k := Nat.pow_le_pow_left (by decide) k
    rw [step_end,o,Nat.pow_succ 2,Nat.mul_assoc,Nat.pow_succ 4]
    by_cases e : afterSteps k (A m)%2=0
    · have u : 2*step (afterSteps k (A m))=afterSteps k (A m) := by
        unfold step; rw [if_pos e]; omega
      rw [u,e,Nat.add_zero]; omega
    · have u : 2*step (afterSteps k (A m))=3*afterSteps k (A m)+1 := by
        unfold step; rw [if_neg e]; omega
      rw [u,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (2^k) 3,
        show afterSteps k (A m)%2=1 by omega,Nat.pow_succ 3,
        Nat.mul_right_comm (3^(odds m k)) 3]
      omega

theorem large_drop (m k : Nat) (hm : 4^k ≤ m) (h : 3^(odds m k)<2^k) :
    afterSteps k (A m) < A m := by
  have h1 := index_lt_A m
  have h2 := affine_upper m k
  have h3 := Nat.mul_le_mul_right (A m) (show 3^(odds m k)+1 ≤ 2^k from h)
  rw [Nat.add_mul,Nat.one_mul] at h3
  apply Nat.lt_of_not_ge
  intro e
  have h4 := Nat.mul_le_mul_left (2^k) e
  omega

theorem geometric_compare (j : Nat) : (5+j)*6561^j ≤ 5*8192^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [Nat.pow_succ,Nat.pow_succ,← Nat.mul_assoc,← Nat.mul_assoc 5]
    rw [show 5+j.succ=5+j+1 by omega,Nat.add_mul,Nat.one_mul]
    have h := Nat.mul_le_mul_right (6561^j) (show 5 ≤ 5+j by omega)
    omega

theorem sparse_block (b q : Nat) (hq : 0 < q) :
    2*q*noncontract b (8*(10*q)) ≤ 2^(8*(10*q)) := by
  let j := 10*q
  have p : 0 < j := by unfold j; omega
  have a := eight_block_bound b j p
  have g := geometric_compare j
  have u := Nat.mul_le_mul_right (6561^j) (show 10*q ≤ 5+j by unfold j; omega)
  rw [Nat.mul_assoc] at u
  have v : 2*q*6561^j ≤ 8192^j := by rw [Nat.mul_assoc]; omega
  have w := Nat.mul_le_mul_left (2*q) a
  rw [← Nat.mul_assoc (2*q) 2,Nat.mul_right_comm (2*q) 2,
      Nat.mul_left_comm (2*q) (3*32^j),Nat.mul_assoc 3] at w
  change 2*q*noncontract b (8*j) ≤ 2^(8*j)
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < 32) (n:=j))
  rw [Nat.pow_mul 2 8 j,← Nat.mul_pow]
  change 32^j*(2*q*noncontract b (8*j)) ≤ 8192^j
  omega

theorem window_cap (f : Nat → Nat) (h : ∀ i, f i ≤ 1) (b n : Nat) :
    window b f n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [window]; exact Nat.add_le_add ih (h _)

theorem tile (f : Nat → Nat) (h : ∀ i, f i ≤ 1) (B d q : Nat) (hd : 0 < d)
    (block : ∀ a, B ≤ a → 2*q*window a f d ≤ d) (b n : Nat) :
    2*q*window b f n ≤ n+2*q*(B+d) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases c : B+d ≤ n
    · have s := ih (n-d) (by omega)
      have t := block (b+(n-d)) (by omega)
      have e := window_add b (n-d) d f
      rw [Nat.sub_add_cancel (by omega : d ≤ n)] at e
      rw [e,Nat.mul_add]
      omega
    · have a := window_cap f h b n
      have g := Nat.mul_le_mul_left (2*q) (show window b f n ≤ B+d by omega)
      omega

noncomputable def mark (P : Nat → Prop) (i : Nat) : Nat :=
  @ite Nat (P i) (Classical.propDecidable _) 1 0

theorem fixed_test (P : Nat → Prop) (q : Nat) (hq : 0 < q)
    (test : ∀ m, 4^(8*(10*q)) ≤ m → P m → 2^(8*(10*q)) ≤ 3^(odds m (8*(10*q)))) :
    ∀ b n : Nat, 2*q*(4^(8*(10*q))+2^(8*(10*q))) < n →
      q*window b (mark P) n < n := by
  let k := 8*(10*q)
  let B := 4^k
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

theorem fixed_depth_descent (q : Nat) (hq : 0 < q) :
    ∀ b n : Nat, 2*q*(4^(8*(10*q))+2^(8*(10*q))) < n →
      q*window b (mark (fun m => A m ≤ afterSteps (8*(10*q)) (A m))) n < n := by
  apply fixed_test _ q hq
  intro m hm h
  exact Nat.le_of_not_gt (fun t => Nat.not_lt_of_ge h (large_drop _ _ hm t))

theorem zero_by_test (P : Nat → Prop)
    (test : ∀ k m, 4^k ≤ m → P m → 2^k ≤ 3^(odds m k)) : UniformZero P := by
  intro q hq
  exact ⟨2*q*(4^(8*(10*q))+2^(8*(10*q)))+1, fixed_test P q hq (test _)⟩

theorem survivor_density : UniformZero Survivor :=
  zero_by_test _ (fun k _ _ hp => hp k)

theorem never_drop_density : UniformZero NeverDrop := by
  apply zero_by_test
  intro k m hm h
  exact Nat.le_of_not_gt (fun t => Nat.not_lt_of_ge (h k) (large_drop m k hm t))

end CRF.Pell30
#print axioms CRF.Pell30.index_lt_A
#print axioms CRF.Pell30.step_end
#print axioms CRF.Pell30.affine_upper
#print axioms CRF.Pell30.large_drop
#print axioms CRF.Pell30.geometric_compare
#print axioms CRF.Pell30.sparse_block
#print axioms CRF.Pell30.window_cap
#print axioms CRF.Pell30.tile
#print axioms CRF.Pell30.fixed_test
#print axioms CRF.Pell30.fixed_depth_descent
#print axioms CRF.Pell30.zero_by_test
#print axioms CRF.Pell30.survivor_density
#print axioms CRF.Pell30.never_drop_density
