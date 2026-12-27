import PellUnboundedParity30

namespace CRF.Pell30

theorem rigidity_bit_shift
    (m r i : Nat)
    (hr : 1 ≤ r)
    (hi : i < r) :
    bitAt (A m) i =
      bitAt (A (m + 2^r)) i := by
  exact (pell_bit_split r m hr).1 i hi

theorem rigidity_bit_multiple
    (m r q i : Nat)
    (hr : 1 ≤ r)
    (hi : i < r) :
    bitAt (A m) i =
      bitAt (A (m + 2^r*q)) i := by
  induction q with
  | zero =>
    simp
  | succ q ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact ih.trans
      (rigidity_bit_shift (m + 2^r*q) r i hr hi)

theorem rigidity_odds_succ
    (m i : Nat) :
    odds m (i+1) =
      odds m i + bitAt (A m) i := by
  unfold odds
  rw [window, Nat.zero_add]

theorem rigidity_odds_multiple
    (m r q i : Nat)
    (hr : 1 ≤ r)
    (hi : i ≤ r) :
    odds m i =
      odds (m + 2^r*q) i := by
  induction i with
  | zero =>
    simp [odds, window]
  | succ i ih =>
    rw [rigidity_odds_succ,
        rigidity_odds_succ]
    rw [ih (by omega)]
    rw [rigidity_bit_multiple m r q i hr (by omega)]

theorem rigidity_alive_transfer
    (m r q k : Nat)
    (hr : 1 ≤ r)
    (hk : k ≤ r) :
    Alive m k ↔
      Alive (m + 2^r*q) k := by
  constructor
  · intro h i hi
    rw [← rigidity_odds_multiple m r q i hr (by omega)]
    exact h i hi
  · intro h i hi
    rw [rigidity_odds_multiple m r q i hr (by omega)]
    exact h i hi

theorem rigidity_contraction_transfer
    (m r q k : Nat)
    (hr : 1 ≤ r)
    (hk : k ≤ r)
    (h : 3^(odds m k) < 2^k) :
    3^(odds (m + 2^r*q) k) < 2^k := by
  rw [← rigidity_odds_multiple m r q k hr hk]
  exact h

theorem rigidity_progression_exit
    (m r q : Nat)
    (hr : 1 ≤ r)
    (hk : 3*m ≤ r)
    (h : ¬ Delayed m) :
    ¬ Delayed (m + 2^r*q) := by
  intro d
  apply h
  intro i hi
  rw [rigidity_odds_multiple m r q i hr (by omega)]
  exact d i (by omega)

theorem rigidity_failure_exclusion
    {m : Nat}
    (h : FirstDeadlineFailure m)
    (j r q : Nat)
    (hr : 1 ≤ r)
    (hj : 3 ≤ j)
    (lt : j < m)
    (eq : m = j + 2^r*q) :
    r < 3*j := by
  by_cases t : r < 3*j
  · exact t
  · have no : ¬ Delayed j :=
      h.2.2 j hj lt
    have e := rigidity_progression_exit
      j r q hr (by omega) no
    have d : Delayed (j + 2^r*q) := by
      rw [← eq]
      exact h.2.1
    exact False.elim (e d)

theorem rigidity_residue_obstruction
    {m : Nat}
    (h : FirstDeadlineFailure m)
    (r : Nat)
    (hr : 1 ≤ r)
    (lt : m % (2^r) < m) :
    m % (2^r) < 3 ∨
      r < 3*(m % (2^r)) := by
  by_cases small : m % (2^r) < 3
  · exact Or.inl small
  · apply Or.inr
    have hj : 3 ≤ m % (2^r) := by omega
    exact rigidity_failure_exclusion h
      (m % (2^r)) r (m / (2^r))
      hr hj lt (Nat.mod_add_div m (2^r)).symm

theorem rigidity_residue_floor
    {m : Nat}
    (h : FirstDeadlineFailure m)
    (r : Nat)
    (hr : 1 ≤ r)
    (lt : m % (2^r) < m)
    (hj : 3 ≤ m % (2^r)) :
    r < 3*(m % (2^r)) := by
  have a := rigidity_residue_obstruction h r hr lt
  omega

theorem rigidity_combined_obstruction
    {m : Nat}
    (h : FirstDeadlineFailure m)
    (r : Nat)
    (hr : 1 ≤ r)
    (lt : m % (2^r) < m) :
    DeadlinePlateau m ∧
    46803*m < 24727*odds m (3*m) ∧
    (m % (2^r) < 3 ∨
      r < 3*(m % (2^r))) := by
  have a := unbounded_first_failure h
  constructor
  · exact a.1
  · constructor
    · exact a.2.1
    · exact rigidity_residue_obstruction h r hr lt

end CRF.Pell30

#print axioms CRF.Pell30.rigidity_bit_shift
#print axioms CRF.Pell30.rigidity_bit_multiple
#print axioms CRF.Pell30.rigidity_odds_succ
#print axioms CRF.Pell30.rigidity_odds_multiple
#print axioms CRF.Pell30.rigidity_alive_transfer
#print axioms CRF.Pell30.rigidity_contraction_transfer
#print axioms CRF.Pell30.rigidity_progression_exit
#print axioms CRF.Pell30.rigidity_failure_exclusion
#print axioms CRF.Pell30.rigidity_residue_obstruction
#print axioms CRF.Pell30.rigidity_residue_floor
#print axioms CRF.Pell30.rigidity_combined_obstruction
