import PellIndexRigidity30

namespace CRF.Pell30

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def Residue19 (j : Nat) : Prop :=
  j = 1 ∨ j = 2 ∨ j = 5 ∨
  j = 10 ∨ j = 13 ∨ j = 14

def FourTest19 (j : Nat) : Prop :=
  2^0 ≤ 3^(odds j 0) ∧
  2^1 ≤ 3^(odds j 1) ∧
  2^2 ≤ 3^(odds j 2) ∧
  2^3 ≤ 3^(odds j 3) ∧
  2^4 ≤ 3^(odds j 4)

theorem four_test_iff19 (j : Nat) :
    Alive j 4 ↔ FourTest19 j := by
  constructor
  · intro h
    exact ⟨ h 0 (by decide), h 1 (by decide),
      h 2 (by decide), h 3 (by decide),
      h 4 (by decide) ⟩
  · intro h i hi
    unfold FourTest19 at h
    have c : i = 0 ∨ i = 1 ∨ i = 2 ∨
        i = 3 ∨ i = 4 := by omega
    rcases c with rfl | rfl | rfl | rfl | rfl
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2.1
    · exact h.2.2.2.2

private theorem residue19_case_0 :
    FourTest19 0 ↔ Residue19 0 := by
  unfold FourTest19 Residue19
  decide

private theorem residue19_case_1 :
    FourTest19 1 ↔ Residue19 1 := by
  unfold FourTest19 Residue19
  decide

private theorem residue19_case_2 :
    FourTest19 2 ↔ Residue19 2 := by
  unfold FourTest19 Residue19
  decide

private theorem residue19_case_3 :
    FourTest19 3 ↔ Residue19 3 := by
  unfold FourTest19 Residue19
  decide

private theorem residue19_case_4 :
    FourTest19 4 ↔ Residue19 4 := by
  unfold FourTest19 Residue19
  decide

private theorem residue19_case_5 :
    FourTest19 5 ↔ Residue19 5 := by
  unfold FourTest19 Residue19
  decide

private theorem residue19_case_6 :
    FourTest19 6 ↔ Residue19 6 := by
  unfold FourTest19 Residue19
  decide

private theorem residue19_case_7 :
    FourTest19 7 ↔ Residue19 7 := by
  unfold FourTest19 Residue19
  decide

private theorem residue19_case_8 :
    FourTest19 8 ↔ Residue19 8 := by
  unfold FourTest19 Residue19
  decide

private theorem residue19_case_9 :
    FourTest19 9 ↔ Residue19 9 := by
  unfold FourTest19 Residue19
  decide

private theorem residue19_case_10 :
    FourTest19 10 ↔ Residue19 10 := by
  unfold FourTest19 Residue19
  decide

private theorem residue19_case_11 :
    FourTest19 11 ↔ Residue19 11 := by
  unfold FourTest19 Residue19
  decide

private theorem residue19_case_12 :
    FourTest19 12 ↔ Residue19 12 := by
  unfold FourTest19 Residue19
  decide

private theorem residue19_case_13 :
    FourTest19 13 ↔ Residue19 13 := by
  unfold FourTest19 Residue19
  decide

private theorem residue19_case_14 :
    FourTest19 14 ↔ Residue19 14 := by
  unfold FourTest19 Residue19
  decide

private theorem residue19_case_15 :
    FourTest19 15 ↔ Residue19 15 := by
  unfold FourTest19 Residue19
  decide

theorem residue_table19
    (j : Nat) (hj : j < 16) :
    Alive j 4 ↔ Residue19 j := by
  rw [four_test_iff19]
  have c : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by omega
  rcases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact residue19_case_0
  · exact residue19_case_1
  · exact residue19_case_2
  · exact residue19_case_3
  · exact residue19_case_4
  · exact residue19_case_5
  · exact residue19_case_6
  · exact residue19_case_7
  · exact residue19_case_8
  · exact residue19_case_9
  · exact residue19_case_10
  · exact residue19_case_11
  · exact residue19_case_12
  · exact residue19_case_13
  · exact residue19_case_14
  · exact residue19_case_15

theorem residue_reduce19 (m : Nat) :
    Alive m 4 ↔ Alive (m % 16) 4 := by
  have a := rigidity_alive_transfer
    (m % 16) 4 (m / 16) 4
    (by decide) (by decide)
  have e : m % 16 + 2^4 * (m / 16) = m := by
    exact Nat.mod_add_div m 16
  rw [e] at a
  exact a.symm

theorem residue_exact19 (m : Nat) :
    Alive m 4 ↔ Residue19 (m % 16) := by
  exact (residue_reduce19 m).trans
    (residue_table19 (m % 16)
      (Nat.mod_lt m (by decide)))

theorem deadline_residue19
    {m : Nat}
    (hm : 3 ≤ m)
    (h : Delayed m) :
    Residue19 (m % 16) := by
  apply (residue_exact19 m).mp
  intro i hi
  exact h i (by omega)

theorem deadline_exclusion19
    {m : Nat}
    (hm : 3 ≤ m)
    (h : ¬ Residue19 (m % 16)) :
    ¬ Delayed m := by
  intro d
  exact h (deadline_residue19 hm d)

theorem failure_residue19
    {m : Nat}
    (h : FirstDeadlineFailure m) :
    Residue19 (m % 16) := by
  exact deadline_residue19 h.1 h.2.1

theorem plateau_residue19
    {m : Nat}
    (h : DeadlinePlateau m) :
    Residue19 (m % 16) := by
  exact deadline_residue19 h.1
    (plateau_implies_delayed h)

theorem combined_residue19
    {m : Nat}
    (h : FirstDeadlineFailure m) :
    DeadlinePlateau m ∧
    Residue19 (m % 16) ∧
    46803*m < 24727*odds m (3*m) := by
  have a := unbounded_first_failure h
  exact ⟨ a.1, failure_residue19 h, a.2.1 ⟩

theorem residue_descent19
    {m : Nat}
    (hm : 3 ≤ m)
    (h : ¬ Residue19 (m % 16)) :
    ¬ NoEarlyDrop m := by
  intro d
  exact deadline_exclusion19 hm h
    (early_obstruction m d)

end CRF.Pell30

#print axioms CRF.Pell30.four_test_iff19
#print axioms CRF.Pell30.residue_table19
#print axioms CRF.Pell30.residue_reduce19
#print axioms CRF.Pell30.residue_exact19
#print axioms CRF.Pell30.deadline_residue19
#print axioms CRF.Pell30.deadline_exclusion19
#print axioms CRF.Pell30.failure_residue19
#print axioms CRF.Pell30.plateau_residue19
#print axioms CRF.Pell30.combined_residue19
#print axioms CRF.Pell30.residue_descent19
