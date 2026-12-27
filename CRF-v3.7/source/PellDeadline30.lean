import PellDelay30

namespace CRF.Pell30

def FirstDeadlineFailure (m : Nat) : Prop :=
  3 ≤ m ∧ Delayed m ∧
  ∀ j, 3 ≤ j → j < m → ¬ Delayed j

def DeadlinePlateau (m : Nat) : Prop :=
  3 ≤ m ∧
  ∀ k, 3*m-3 ≤ k → k ≤ 3*m → LeastAlive k m

theorem delayed_alive_iff (m : Nat) :
    Delayed m ↔ Alive m (3*m) := by
  rfl

theorem deadline_smaller_excluded
    {m j k : Nat}
    (h : FirstDeadlineFailure m)
    (hj : 3 ≤ j)
    (lt : j < m)
    (hk : 3*m-3 ≤ k) :
    ¬ Alive j k := by
  intro a
  apply h.2.2 j hj lt
  intro i hi
  exact a i (by omega)

theorem deadline_least
    {m k : Nat}
    (h : FirstDeadlineFailure m)
    (lo : 3*m-3 ≤ k)
    (hi : k ≤ 3*m) :
    LeastAlive k m := by
  refine ⟨h.1, ?_, ?_⟩
  · intro i h_i
    exact h.2.1 i (by omega)
  · intro j hj a
    by_cases t : j < m
    · exact False.elim
        (deadline_smaller_excluded h hj t lo a)
    · omega

theorem deadline_plateau
    {m : Nat}
    (h : FirstDeadlineFailure m) :
    DeadlinePlateau m := by
  refine ⟨h.1, ?_⟩
  intro k lo hi
  exact deadline_least h lo hi

theorem deadline_four
    {m : Nat}
    (h : FirstDeadlineFailure m) :
    LeastAlive (3*m-3) m ∧
    LeastAlive (3*m-2) m ∧
    LeastAlive (3*m-1) m ∧
    LeastAlive (3*m) m := by
  have a := deadline_plateau h
  exact ⟨a.2 (3*m-3) (by omega) (by omega),
         a.2 (3*m-2) (by omega) (by omega),
         a.2 (3*m-1) (by omega) (by omega),
         a.2 (3*m) (by omega) (by omega)⟩

theorem plateau_implies_delayed
    {m : Nat}
    (h : DeadlinePlateau m) :
    Delayed m := by
  exact (h.2 (3*m) (by omega) (by omega)).2.1

theorem deadline_minimal_exists
    (n : Nat)
    (hn : 3 ≤ n)
    (h : Delayed n) :
    ∃ m, m ≤ n ∧ FirstDeadlineFailure m := by
  classical
  revert hn h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn h
    by_cases e : ∃ j, 3 ≤ j ∧ j < n ∧ Delayed j
    · obtain ⟨j,hj,lt,d⟩ := e
      obtain ⟨m,hm,f⟩ := ih j lt hj d
      exact ⟨m,by omega,f⟩
    · refine ⟨n,Nat.le_refl _,hn,h,?_⟩
      intro j hj lt d
      exact e ⟨j,hj,lt,d⟩

theorem deadline_plateau_criterion :
    (∀ m, 3 ≤ m → ¬ Delayed m) ↔
    (∀ m, ¬ DeadlinePlateau m) := by
  constructor
  · intro h m p
    exact h m p.1 (plateau_implies_delayed p)
  · intro h m hm d
    obtain ⟨j,_,f⟩ :=
      deadline_minimal_exists m hm d
    exact h j (deadline_plateau f)

theorem deadline_odd_floor
    {m : Nat}
    (hm : 0 < m)
    (h : Delayed m) :
    m < odds m (3*m) := by
  have a := h (3*m) (Nat.le_refl _)
  have b : 3^m < 2^(3*m) := by
    rw [Nat.pow_mul]
    exact Nat.pow_lt_pow_left
      (by decide : 3 < 2^3) (Nat.ne_of_gt hm)
  by_cases t : odds m (3*m) ≤ m
  · have c := Nat.pow_le_pow_right
      (by decide : 0 < 3) t
    exact False.elim
      (Nat.not_lt_of_ge (Nat.le_trans a c) b)
  · omega

theorem plateau_odd_floor
    {m : Nat}
    (h : DeadlinePlateau m) :
    m < odds m (3*m) := by
  have hm := h.1
  exact deadline_odd_floor (by omega)
    (plateau_implies_delayed h)

end CRF.Pell30

#print axioms CRF.Pell30.delayed_alive_iff
#print axioms CRF.Pell30.deadline_smaller_excluded
#print axioms CRF.Pell30.deadline_least
#print axioms CRF.Pell30.deadline_plateau
#print axioms CRF.Pell30.deadline_four
#print axioms CRF.Pell30.plateau_implies_delayed
#print axioms CRF.Pell30.deadline_minimal_exists
#print axioms CRF.Pell30.deadline_plateau_criterion
#print axioms CRF.Pell30.deadline_odd_floor
#print axioms CRF.Pell30.plateau_odd_floor
