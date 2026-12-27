import PellRuns30
namespace CRF.Pell30

def falls : Nat → Nat → Prop
  | 0, _ => True
  | s+1, x => step x < x ∧ falls s (step x)

theorem halve_block (s x u : Nat) (hu : 0 < u) (hx : x = 2^s*u) :
    falls s x ∧ afterSteps s x = u := by
  induction s generalizing x with
  | zero => simp [falls,afterSteps,hx]
  | succ s ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2^s) 2, Nat.mul_assoc] at hx
    have g : step x = 2^s*u := by unfold step; split <;> omega
    have pos := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2) (n := s)) hu
    obtain ⟨a,b⟩ := ih _ g
    exact ⟨⟨by omega,a⟩,b⟩

theorem oddpow (r : Nat) : 3^r%2 = 1 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Nat.pow_succ,Nat.mul_mod,ih]

-- Changing m by 2^(r+s) preserves r rises and changes the peak
-- quotient by an odd number. The two indices split at the next bit.
theorem peak_split (r s m q u : Nat) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hm : 0 < m) (hb : m < 2^(r+s))
    (hx : A m+1 = 2^r*q) (hp : 3^r*q = 2^s*u+1) :
    (∃ i a b, 0 < i ∧ i < 2^(r+s+1) ∧ A i+1=2^r*a ∧ 3^r*a=2^s*b+1 ∧ b%2=1) ∧
    (∃ j a b, 0 < j ∧ j < 2^(r+(s+1)) ∧ A j+1=2^r*a ∧ 3^r*a=2^(s+1)*b+1) := by
  obtain ⟨w,e,o⟩ := value_stride (r+s) m (by omega)
  let j := m+2^(r+s)
  let a := q+2^s*w
  let b := u+3^r*w
  have f : A j+1 = 2^r*a := by
    unfold j a
    rw [e,Nat.mul_add,← Nat.mul_assoc (2^r),← Nat.pow_add]
    omega
  have g : 3^r*a = 2^s*b+1 := by
    unfold a b
    rw [Nat.mul_add,Nat.mul_add, Nat.mul_left_comm (3^r) (2^s),hp]
    omega
  have p : (3^r*w)%2=1 := by rw [Nat.mul_mod,oddpow,o]
  have hj : 0 < j ∧ j < 2^(r+s+1) := by unfold j; rw [Nat.pow_succ]; omega
  have hi : m < 2^(r+s+1) := by rw [Nat.pow_succ]; omega
  rw [← Nat.add_assoc r s 1]
  by_cases z : u%2=1
  · refine ⟨⟨m,q,u,hm,hi,hx,hp,z⟩,j,a,b/2,hj.1,hj.2,f,?_⟩
    have t : 2*(b/2)=b := by unfold b; omega
    rw [Nat.pow_succ,Nat.mul_assoc,t,g]
  · refine ⟨⟨j,a,b,hj.1,hj.2,f,g,by unfold b; omega⟩,m,q,u/2,hm,hi,hx,?_⟩
    rw [Nat.pow_succ,Nat.mul_assoc,show 2*(u/2)=u by omega,hp]

theorem peak_candidates (r s : Nat) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    ∃ m q u, 0 < m ∧ m < 2^(r+s) ∧ A m+1=2^r*q ∧ 3^r*q=2^s*u+1 := by
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases z : s=0
    · subst s
      obtain ⟨m,q,h,b,e,o⟩ := exact_power r hr
      have t : (3^r*q)%2=1 := by rw [Nat.mul_mod,oddpow,o]
      exact ⟨m,q,(3^r*q)/2,h,b,e,by rw [Nat.pow_one]; omega⟩
    obtain ⟨m,q,u,h,b,e,o⟩ := ih (by omega)
    exact (peak_split r s m q u hr (by omega) h b e o).2

theorem prescribed_blocks (r s : Nat) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    ∃ m, 0 < m ∧ m < 2^(r+s+1) ∧ rises r (A m) ∧
      falls s (afterSteps r (A m)) ∧
      afterSteps s (afterSteps r (A m)) < step (afterSteps s (afterSteps r (A m))) := by
  obtain ⟨i,a,b,h,bnd,x,y⟩ := peak_candidates r s hr hs
  obtain ⟨m,q,u,hm,hb,hx,hp,o⟩ := (peak_split r s i a b hr hs h bnd x y).1
  obtain ⟨rise,t⟩ := run_formula r _ q hx
  obtain ⟨fall,e⟩ := halve_block s (afterSteps r (A m)) u (by omega) (by omega)
  refine ⟨m,hm,hb,rise,fall,?_⟩
  rw [e]
  unfold step
  split <;> omega

theorem fall_identity (s x : Nat) (h : falls s x) :
    x = 2^s * afterSteps s x := by
  induction s generalizing x with
  | zero => simp [afterSteps]
  | succ s ih =>
    obtain ⟨lt,h'⟩ := h
    have e : x=2*step x := by unfold step at *; split at lt <;> split <;> omega
    rw [afterSteps,Nat.pow_succ,Nat.mul_comm (2^s) 2,Nat.mul_assoc,← ih _ h']
    exact e

theorem recovery_test (r s x q : Nat) (hx : x+1=2^r*q)
    (hf : falls s (afterSteps r x)) :
    afterSteps s (afterSteps r x) < x ↔ 3^r*q ≤ 2^s*x := by
  have t := (run_formula r x q hx).2
  rw [fall_identity _ _ hf] at t
  have p : 0 < 2^s := Nat.pow_pos (by decide)
  constructor
  · intro h
    have a := Nat.mul_lt_mul_of_pos_left h p
    omega
  · intro h
    apply Nat.lt_of_not_ge
    intro g
    have b := Nat.mul_le_mul_left (2^s) g
    omega

theorem both_outcomes (r : Nat) (hr : 2 ≤ r) :
    (∃ m, 0 < m ∧ rises r (A m) ∧ falls 1 (afterSteps r (A m)) ∧
      A m < afterSteps 1 (afterSteps r (A m))) ∧
    (∃ m, 0 < m ∧ rises r (A m) ∧ falls (2*r) (afterSteps r (A m)) ∧
      afterSteps (2*r) (afterSteps r (A m)) < A m) := by
  have pick (s : Nat) (hs : 1 ≤ s) :
      ∃ m q, 0 < m ∧ A m+1 = 2^r*q ∧ rises r (A m) ∧ falls s (afterSteps r (A m)) := by
    obtain ⟨i,a,b,h,bnd,x,y⟩ := peak_candidates r s (by omega) hs
    obtain ⟨m,q,u,hm,_,hx,hp,o⟩ := (peak_split r s i a b (by omega) hs h bnd x y).1
    obtain ⟨rise,t⟩ := run_formula r _ q hx
    exact ⟨m,q,hm,hx,rise,(halve_block s _ u (by omega) (by omega)).1⟩
  constructor
  · obtain ⟨m,q,h,e,a,b⟩ := pick 1 (by decide)
    refine ⟨m,h,a,b,?_⟩
    have p (j : Nat) : 2 ≤ j → 2*2^j ≤ 3^j := by
      induction j with
      | zero => omega
      | succ j ih =>
        intro hj
        by_cases c : j=1
        · subst j; decide
        have t := ih (by omega)
        rw [Nat.pow_succ,Nat.pow_succ]; omega
    have t := (run_formula r _ q e).2
    rw [fall_identity _ _ b,Nat.pow_one] at t
    have d := Nat.mul_le_mul_right q (p r hr)
    rw [Nat.mul_assoc,← e] at d
    omega
  · obtain ⟨m,q,h,e,a,b⟩ := pick (2*r) (by omega)
    refine ⟨m,h,a,b,(recovery_test r (2*r) _ q e b).mpr ?_⟩
    have p (j : Nat) : 1 ≤ j → 2*3^j ≤ 2^(2*j)*2^j := by
      induction j with
      | zero => omega
      | succ j ih =>
        intro hj
        by_cases c : j=0
        · subst j; decide
        have t := ih (by omega)
        rw [Nat.pow_succ,Nat.mul_succ 2 j,Nat.pow_add 2 (2*j) 2,Nat.pow_succ 2 j,
          Nat.mul_mul_mul_comm (2^(2*j)) (2^2) (2^j) 2]
        omega
    have d := Nat.mul_le_mul_right q (p r (by omega))
    rw [Nat.mul_assoc,Nat.mul_assoc,← e] at d
    have z := Nat.mul_le_mul_left (2^(2*r)) (show A m+1 ≤ 2*A m by have := exceeds_one m h; omega)
    rw [Nat.mul_left_comm _ 2] at z
    omega
end CRF.Pell30
#print axioms CRF.Pell30.halve_block
#print axioms CRF.Pell30.oddpow
#print axioms CRF.Pell30.peak_split
#print axioms CRF.Pell30.peak_candidates
#print axioms CRF.Pell30.prescribed_blocks
#print axioms CRF.Pell30.fall_identity
#print axioms CRF.Pell30.recovery_test
#print axioms CRF.Pell30.both_outcomes
