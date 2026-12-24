import PellSharpParity30

namespace CRF.Pell30

set_option exponentiation.threshold 100000 in
set_option maxHeartbeats 0 in
theorem unbounded_power15601 :
    3^15601 < (2:Nat)^24727 := by
  decide

theorem unbounded_ratio15601
    {k s : Nat}
    (hk : 0 < k)
    (h : 2^k ≤ (3:Nat)^s) :
    15601*k < 24727*s := by
  exact sharp_ratio_general hk
    unbounded_power15601 h

theorem unbounded_alive15601
    {m k : Nat}
    (hk : 0 < k)
    (h : Alive m k) :
    15601*k < 24727*odds m k := by
  exact unbounded_ratio15601 hk
    (h k (Nat.le_refl _))

theorem unbounded_prefix15601
    {m i : Nat}
    (h : Delayed m)
    (hi : 0 < i)
    (lim : i ≤ 3*m) :
    15601*i < 24727*odds m i := by
  exact unbounded_ratio15601 hi (h i lim)

theorem unbounded_deadline15601
    {m : Nat}
    (hm : 0 < m)
    (h : Delayed m) :
    46803*m < 24727*odds m (3*m) := by
  have a := unbounded_prefix15601
    (m := m) (i := 3*m)
    h (by omega) (Nat.le_refl _)
  omega

theorem unbounded_even_prefix
    {m i : Nat}
    (h : Delayed m)
    (hi : 0 < i)
    (lim : i ≤ 3*m) :
    24727*(i - odds m i) < 9126*i := by
  have a := unbounded_prefix15601 h hi lim
  omega

theorem unbounded_even_deadline
    {m : Nat}
    (hm : 0 < m)
    (h : Delayed m) :
    24727*(3*m - odds m (3*m)) < 27378*m := by
  have a := unbounded_deadline15601 hm h
  omega

theorem unbounded_odd_exit
    {m i : Nat}
    (hi : 0 < i)
    (lim : i ≤ 3*m)
    (low : 24727*odds m i ≤ 15601*i) :
    ¬ Delayed m := by
  intro h
  exact Nat.not_lt_of_ge low
    (unbounded_prefix15601 h hi lim)

theorem unbounded_even_exit
    {m i : Nat}
    (hi : 0 < i)
    (lim : i ≤ 3*m)
    (high : 9126*i ≤ 24727*(i - odds m i)) :
    ¬ Delayed m := by
  intro h
  exact Nat.not_lt_of_ge high
    (unbounded_even_prefix h hi lim)

theorem unbounded_plateau
    {m : Nat}
    (h : DeadlinePlateau m) :
    46803*m < 24727*odds m (3*m) ∧
    24727*(3*m - odds m (3*m)) < 27378*m := by
  have hm := h.1
  have d := plateau_implies_delayed h
  constructor
  · exact unbounded_deadline15601 (by omega) d
  · exact unbounded_even_deadline (by omega) d

theorem unbounded_first_failure
    {m : Nat}
    (h : FirstDeadlineFailure m) :
    DeadlinePlateau m ∧
    46803*m < 24727*odds m (3*m) ∧
    24727*(3*m - odds m (3*m)) < 27378*m := by
  have p := deadline_plateau h
  constructor
  · exact p
  · exact unbounded_plateau p

theorem unbounded_failure_prefix
    {m i : Nat}
    (h : FirstDeadlineFailure m)
    (hi : 0 < i)
    (lim : i ≤ 3*m) :
    15601*i < 24727*odds m i ∧
    24727*(i - odds m i) < 9126*i := by
  have d := h.2.1
  constructor
  · exact unbounded_prefix15601 d hi lim
  · exact unbounded_even_prefix d hi lim

end CRF.Pell30

#print axioms CRF.Pell30.unbounded_power15601
#print axioms CRF.Pell30.unbounded_ratio15601
#print axioms CRF.Pell30.unbounded_alive15601
#print axioms CRF.Pell30.unbounded_prefix15601
#print axioms CRF.Pell30.unbounded_deadline15601
#print axioms CRF.Pell30.unbounded_even_prefix
#print axioms CRF.Pell30.unbounded_even_deadline
#print axioms CRF.Pell30.unbounded_odd_exit
#print axioms CRF.Pell30.unbounded_even_exit
#print axioms CRF.Pell30.unbounded_plateau
#print axioms CRF.Pell30.unbounded_first_failure
#print axioms CRF.Pell30.unbounded_failure_prefix
