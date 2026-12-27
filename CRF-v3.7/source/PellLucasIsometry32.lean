import PellLucas32
namespace CRF.Pell32
open CRF.Pell30

theorem step_two (j : Nat) :
    ∃ s, N (j+2) = N j + 2*(2*s+1) := by
  have a := (index_four j).1
  have b := (index_four (j+2)).1
  have c : N j < N (j+2) := by simp only [N, pair, nextPair]; omega
  have d : (N (j+2)-N j)%4 = 2 := by omega
  exact ⟨(N (j+2)-N j)/4, by omega⟩

theorem even_gap (n r t : Nat) :
    ∃ q, N (n+2^(r+1)*(2*t+1)) = N n + 2^(r+1)*(2*q+1) := by
  have hp : 0 < 2^r*(2*t+1) := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  obtain ⟨h,e⟩ : ∃ h, 2^r*(2*t+1) = h+1 := ⟨_, (Nat.succ_pred_eq_of_pos hp).symm⟩
  obtain ⟨u,a⟩ := exact_order r t
  rw [e] at a
  obtain ⟨s,b⟩ := step_two (n+h)
  have c := pell_center n h
  rw [b, Nat.mul_add (U (h+1)) (N (n+h)), a] at c
  have w : (2*u+1)*(2*s+1) = 2*(u*(2*s+1)+s)+1 := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_add 2 (u*(2*s+1))]
    omega
  refine ⟨u*(2*s+1)+s, ?_⟩
  have z : 2^(r+1)*(2*t+1) = 2*(h+1) := by
    rw [Nat.pow_succ, Nat.mul_comm (2^r) 2, Nat.mul_assoc, e]
  rw [z, ← w, Nat.pow_succ, Nat.mul_assoc (2^r) 2, Nat.mul_left_comm 2 (2*u+1),
      ← Nat.mul_assoc (2^r)]
  omega

theorem exact_gap (n r t : Nat) :
    ∃ q, N (n+2^r*(2*t+1)) = N n + 2^r*(2*q+1) := by
  cases r with
  | succ r => exact even_gap n r t
  | zero =>
    simp only [Nat.pow_zero, Nat.one_mul]
    have a := (index_four n).1
    have b := (index_four (n+(2*t+1))).1
    have mono : ∀ i, N i < N (i+1) := by
      intro i
      simp only [N, pair, nextPair]
      omega
    have c : N n ≤ N (n+(2*t+1)) := by
      generalize 2*t+1 = k
      induction k with
      | zero => exact Nat.le_refl _
      | succ k ih => exact Nat.le_trans ih (Nat.le_of_lt (mono (n+k)))
    exact ⟨(N (n+(2*t+1))-N n)/2, by omega⟩

theorem offset (x d p : Nat) (hp : 0 < p) :
    (x+d)%p = x%p ↔ d%p = 0 := by
  rw [Nat.add_mod]
  have a := Nat.mod_lt x hp
  have b := Nat.mod_lt d hp
  by_cases h : x%p+d%p < p
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt h), Nat.mod_eq_of_lt (by omega : x%p+d%p-p < p)]
    omega

theorem decompose (d : Nat) (hd : 0 < d) : ∃ r t : Nat, d = 2^r*(2*t+1) := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases h : d%2 = 0
    · obtain ⟨r,t,e⟩ := ih (d/2) (by omega) (by omega)
      refine ⟨r+1,t,?_⟩
      rw [Nat.pow_succ, Nat.mul_comm (2^r) 2, Nat.mul_assoc, ← e]
      omega
    · exact ⟨0,d/2,by simp; omega⟩

theorem cutoff (k r t : Nat) :
    (2^r*(2*t+1))%2^k = 0 ↔ k ≤ r := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro e
    have m := Nat.mod_mod_of_dvd (2^r*(2*t+1))
      (Nat.pow_dvd_pow 2 (by omega : r+1 ≤ k))
    rw [h, Nat.zero_mod, Nat.pow_succ, Nat.mul_mod_mul_left,
      show (2*t+1)%2=1 by omega, Nat.mul_one] at m
    exact (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 2))) m.symm
  · intro h
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 h) _)

theorem ordered_iso (k x y : Nat) (lt : x < y) :
    N x % 2^k = N y % 2^k ↔ x%2^k = y%2^k := by
  obtain ⟨r,t,e⟩ := decompose (y-x) (by omega)
  obtain ⟨q,a⟩ := exact_gap x r t
  have p : 0 < 2^k := Nat.pow_pos (by decide)
  rw [show y=x+2^r*(2*t+1) by omega, a, eq_comm, offset _ _ _ p, cutoff,
    eq_comm (a := x%2^k), offset _ _ _ p, cutoff]

theorem lucas_isometry (k x y : Nat) :
    N x % 2^k = N y % 2^k ↔ x%2^k = y%2^k := by
  by_cases h : x < y
  · exact ordered_iso k x y h
  by_cases e : x = y
  · simp [e]
  rw [eq_comm, eq_comm (a := x%2^k)]
  exact ordered_iso k y x (by omega)

end CRF.Pell32
