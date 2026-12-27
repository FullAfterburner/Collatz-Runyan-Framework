import PellTriangularDynamics30
namespace CRF.Pell30

-- A stride of length 2^r changes N by precisely 2^r times an odd number.
theorem stride (r : Nat) (hr : 1 ≤ r) :
    ∀ m, ∃ u, N (m+2^r) = N m + 2^r*u ∧ u%2=1 := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases z : r = 0
    · subst r
      intro m
      have h := (recurrence m).1
      have h1 := (index_four m).1
      have h2 := (index_four (m+2)).1
      refine ⟨(N (m+2)-N m)/2, ?_⟩
      have inc : N m < N (m+1) := by
        change N m < 5*N m+2*K m+3
        omega
      change N (m+2) = N m + 2*((N (m+2)-N m)/2) ∧ _
      omega
    have prev := ih (by omega)
    let d := fun i => Classical.choose (prev i)
    have ds (i) : N (i+2^r) = N i + 2^r*d i ∧ d i%2=1 :=
      Classical.choose_spec (prev i)
    have hp : 0 < 2^r := Nat.pow_pos (by decide)
    have period (i) : d (i+2)%4 = d i%4 := by
      have h := (recurrence (i+2^r)).1
      rw [show i+2^r+2 = i+2+2^r by omega, show i+2^r+1 = i+1+2^r by omega,
          (ds (i+2)).1, (ds (i+1)).1, (ds i).1] at h
      have g := (recurrence i).1
      have e : d (i+2)+d i = 10*d (i+1) := by
        apply Nat.eq_of_mul_eq_mul_left hp
        rw [Nat.mul_add, Nat.mul_left_comm (2^r) 10]
        omega
      have o := (ds i).2
      have p := (ds (i+1)).2
      omega
    intro m
    have same (t : Nat) : d (m+2*t)%4 = d m%4 := by
      induction t with
      | zero => rfl
      | succ t ih' =>
        rw [Nat.mul_succ,← Nat.add_assoc,period,ih']
    have s := same (2^(r-1))
    rw [show 2*2^(r-1)=2^r by
      rw [Nat.mul_comm, ← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ r)]] at s
    have o := (ds m).2
    let u := (d m + d (m+2^r))/2
    have hu : 2*u = d m+d (m+2^r) ∧ u%2=1 := by unfold u; omega
    refine ⟨u,?_,hu.2⟩
    rw [Nat.pow_succ, Nat.mul_assoc, hu.1, Nat.mul_add, Nat.mul_two,
      ← Nat.add_assoc, (ds (m+2^r)).1, (ds m).1, Nat.add_assoc]

theorem value_stride (r m : Nat) (hr : 1 ≤ r) :
    ∃ v, A (m+2^r) = A m + 2^r*v ∧ v%2=1 := by
  obtain ⟨u,e,o⟩ := stride r hr m
  refine ⟨3*u*(2*N m+1+2^r*u),?_,?_⟩
  · unfold A
    rw [gap_formula,gap_formula,e, Nat.two_mul (N m)]
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.one_mul,Nat.mul_one,
      Nat.mul_comm,Nat.mul_left_comm]
    simp only [← Nat.mul_assoc]
    omega
  · have p : 2^r%2=0 := by
      cases r with
      | zero => omega
      | succ k => rw [Nat.pow_succ]; omega
    rw [Nat.mul_mod, Nat.mul_mod 3, Nat.add_mod, Nat.mul_mod (2^r),p,o]
    have t : (2*N m+1)%2 = 1 := by omega
    rw [t]

theorem lift (r m q : Nat) (hr : 1 ≤ r) (h : A m+1 = 2^r*q) :
    ∃ i u, (i=m ∨ i=m+2^r) ∧ A i+1 = 2^r*u ∧ u%2=1 ∧
    ∃ j v, (j=m ∨ j=m+2^r) ∧ j ≠ i ∧ A j+1 = 2^(r+1)*v := by
  obtain ⟨w,e,o⟩ := value_stride r m hr
  have hp : 0 < 2^r := Nat.pow_pos (by decide)
  have h' : A (m+2^r)+1 = 2^r*(q+w) := by rw [Nat.mul_add,e]; omega
  by_cases c : q%2=1
  · refine ⟨m,q,.inl rfl,h,c,m+2^r,(q+w)/2,.inr rfl,by omega,?_⟩
    rw [Nat.pow_succ,Nat.mul_assoc,show 2*((q+w)/2)=q+w by omega,h']
  · refine ⟨m+2^r,q+w,.inr rfl,h',by omega,m,q/2,.inl rfl,by omega,?_⟩
    rw [Nat.pow_succ,Nat.mul_assoc,show 2*(q/2)=q by omega,h]

def rises : Nat → Nat → Prop
  | 0, _ => True
  | r+1,x => x < step x ∧ rises r (step x)
def afterSteps : Nat → Nat → Nat
  | 0,x => x
  | r+1,x => afterSteps r (step x)

theorem run_formula (r x q : Nat) (h : x+1 = 2^r*q) :
    rises r x ∧ afterSteps r x + 1 = 3^r*q := by
  induction r generalizing x q with
  | zero => simp [rises,afterSteps,h]
  | succ r ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2^r) 2, Nat.mul_assoc] at h
    have s : step x = (3*x+1)/2 := if_neg (by omega)
    have p : step x+1 = 2^r*(3*q) := by rw [Nat.mul_left_comm,s]; omega
    obtain ⟨a,b⟩ := ih _ _ p
    exact ⟨⟨by omega,a⟩,by rw [afterSteps,b,Nat.pow_succ,Nat.mul_assoc]⟩

theorem candidates (r : Nat) (hr : 1 ≤ r) :
    ∃ m q, 0 < m ∧ m < 2^r ∧ A m+1 = 2^r*q := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases e : r = 0
    · subst r
      exact ⟨1,46,by decide,by decide,rfl⟩
    obtain ⟨m,q,a,b,h⟩ := ih (by omega)
    obtain ⟨_,_,_,_,_,j,v,t,_,g⟩ := lift r m q (by omega) h
    exact ⟨j,v,by omega,by rw [Nat.pow_succ]; omega,g⟩

theorem exact_power (r : Nat) (hr : 1 ≤ r) :
    ∃ m q, 0 < m ∧ m < 2^(r+1) ∧ A m+1 = 2^r*q ∧ q%2=1 := by
  obtain ⟨m,q,a,b,h⟩ := candidates r hr
  obtain ⟨i,u,t,g,o,_⟩ := lift r m q hr h
  exact ⟨i,u,by omega,by rw [Nat.pow_succ]; omega,g,o⟩

theorem exact_runs (r : Nat) (hr : 1 ≤ r) :
    ∃ m, 0 < m ∧ m < 2^(r+1) ∧ rises r (A m) ∧
      step (afterSteps r (A m)) < afterSteps r (A m) := by
  obtain ⟨m,q,a,b,h,o⟩ := exact_power r hr
  obtain ⟨u,v⟩ := run_formula _ _ _ h
  refine ⟨m,a,b,u,?_⟩
  have p (j : Nat) : 3^j%2=1 := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Nat.pow_succ,Nat.mul_mod,ih]
  have t : (3^r*q)%2=1 := by rw [Nat.mul_mod,p,o]
  have s : 3 ≤ 3^r := by
    cases r with
    | zero => omega
    | succ i =>
      have z : 0 < 3^i := Nat.pow_pos (by decide)
      rw [Nat.pow_succ]
      omega
  have y : 3 ≤ 3^r*q := Nat.le_trans s (Nat.le_mul_of_pos_right _ (by omega))
  unfold step
  split <;> omega

end CRF.Pell30
#print axioms CRF.Pell30.stride
#print axioms CRF.Pell30.value_stride
#print axioms CRF.Pell30.lift
#print axioms CRF.Pell30.run_formula
#print axioms CRF.Pell30.candidates
#print axioms CRF.Pell30.exact_power
#print axioms CRF.Pell30.exact_runs
