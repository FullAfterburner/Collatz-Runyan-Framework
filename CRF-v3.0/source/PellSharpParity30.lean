import PellDeadline30

namespace CRF.Pell30

set_option exponentiation.threshold 1024 in
theorem sharp_power306 :
    3^306 < (2:Nat)^485 := by
  decide

theorem sharp_ratio_general
    {a b k s : Nat}
    (hk : 0 < k)
    (gap : 3^a < (2:Nat)^b)
    (survive : 2^k ≤ (3:Nat)^s) :
    a*k < b*s := by
  have h1 :
      (3^a)^k < ((2:Nat)^b)^k :=
    Nat.pow_lt_pow_left gap (Nat.ne_of_gt hk)
  have h2 :
      (2^k)^b ≤ ((3:Nat)^s)^b :=
    Nat.pow_le_pow_left survive b
  have h3 : (3:Nat)^(a*k) < 3^(b*s) := by
    calc
      (3:Nat)^(a*k) = (3^a)^k := Nat.pow_mul 3 a k
      _ < (2^b)^k := h1
      _ = 2^(b*k) := (Nat.pow_mul 2 b k).symm
      _ = 2^(k*b) := by rw [Nat.mul_comm b k]
      _ = (2^k)^b := Nat.pow_mul 2 k b
      _ ≤ (3^s)^b := h2
      _ = 3^(s*b) := (Nat.pow_mul 3 s b).symm
      _ = 3^(b*s) := by rw [Nat.mul_comm s b]
  by_cases e : a*k < b*s
  · exact e
  · have f : b*s ≤ a*k := by omega
    have g := Nat.pow_le_pow_right
      (by decide : 0 < 3) f
    exact False.elim (Nat.not_lt_of_ge g h3)

theorem sharp_alive306
    {m k : Nat}
    (hk : 0 < k)
    (h : Alive m k) :
    306*k < 485*odds m k := by
  exact sharp_ratio_general hk sharp_power306
    (h k (Nat.le_refl _))

theorem sharp_delayed306
    {m : Nat}
    (hm : 0 < m)
    (h : Delayed m) :
    918*m < 485*odds m (3*m) := by
  have a := sharp_alive306
    (m := m) (k := 3*m) (by omega)
    ((delayed_alive_iff m).mp h)
  omega

theorem sharp_plateau306
    {m : Nat}
    (h : DeadlinePlateau m) :
    918*m < 485*odds m (3*m) := by
  have hm := h.1
  exact sharp_delayed306 (by omega)
    (plateau_implies_delayed h)

theorem sharp_failure306
    {m : Nat}
    (h : FirstDeadlineFailure m) :
    918*m < 485*odds m (3*m) := by
  exact sharp_plateau306 (deadline_plateau h)

theorem sharp_prefix306
    {m i : Nat}
    (h : Delayed m)
    (hi : 0 < i)
    (lim : i ≤ 3*m) :
    306*i < 485*odds m i := by
  exact sharp_ratio_general hi sharp_power306
    (h i lim)

theorem sharp_exit306
    {m i : Nat}
    (hi : 0 < i)
    (lim : i ≤ 3*m)
    (low : 485*odds m i ≤ 306*i) :
    ¬ Delayed m := by
  intro h
  exact Nat.not_lt_of_ge low
    (sharp_prefix306 h hi lim)

theorem sharp_refined_prefix
    {m i : Nat}
    (h : Delayed m)
    (hi : 0 < i)
    (lim : i ≤ 3*m)
    (cap : i < 75235) :
    15601*i < 24727*odds m i := by
  have a : Alive m i := by
    intro j hj
    exact h j (by omega)
  exact (refined_alive cap).mp a i hi
    (Nat.le_refl _)

theorem sharp_refined_deadline
    {m : Nat}
    (hm : 0 < m)
    (cap : 3*m < 75235)
    (h : Delayed m) :
    46803*m < 24727*odds m (3*m) := by
  have a := sharp_refined_prefix
    (m := m) (i := 3*m)
    h (by omega) (Nat.le_refl _) cap
  omega

end CRF.Pell30

#print axioms CRF.Pell30.sharp_power306
#print axioms CRF.Pell30.sharp_ratio_general
#print axioms CRF.Pell30.sharp_alive306
#print axioms CRF.Pell30.sharp_delayed306
#print axioms CRF.Pell30.sharp_plateau306
#print axioms CRF.Pell30.sharp_failure306
#print axioms CRF.Pell30.sharp_prefix306
#print axioms CRF.Pell30.sharp_exit306
#print axioms CRF.Pell30.sharp_refined_prefix
#print axioms CRF.Pell30.sharp_refined_deadline
