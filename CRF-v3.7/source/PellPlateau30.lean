import PellFrontier30
namespace CRF.Pell30

theorem frontier_mono {k l m n : Nat} (a : LeastAlive k m) (b : LeastAlive l n)
    (h : k ≤ l) : m ≤ n := a.2.2 n b.1 (alive_short b.2.1 h)

theorem plateau_iff {k l m : Nat} (a : LeastAlive k m) (h : k ≤ l) :
    LeastAlive l m ↔ Alive m l := by
  exact ⟨fun b => b.2.1,fun t => ⟨a.1,t,fun n hn u => a.2.2 n hn (alive_short u h)⟩⟩

theorem jump_iff {k l m n : Nat} (a : LeastAlive k m) (b : LeastAlive l n)
    (h : k ≤ l) : m < n ↔ ¬ Alive m l := by
  constructor
  · exact fun lt u => Nat.not_lt_of_ge (b.2.2 m a.1 u) lt
  intro u
  have := frontier_mono a b h
  have ne : m ≠ n := fun e => u (e.symm ▸ b.2.1)
  omega

theorem jump_bit {k m n : Nat} (a : LeastAlive k m) (b : LeastAlive (k+1) n) :
    m < n ↔ bitAt (A m) k = 0 ∧ 3^(odds m k) < 2^(k+1) := by
  rw [jump_iff a b (by omega),alive_next, and_iff_right a.2.1, Nat.not_le]
  have g : odds m (k+1) = odds m k + bitAt (A m) k := by
    unfold odds; rw [window,Nat.zero_add]
  rw [g]
  by_cases e : bitAt (A m) k = 0
  · simp [e]
  have o : bitAt (A m) k = 1 := by unfold bitAt at *; omega
  have := a.2.1 k (by omega)
  rw [o,Nat.pow_succ 3,Nat.pow_succ 2]
  omega

theorem flat_count {m k r : Nat} (h : odds m (k+r) = odds m k) :
    ∀ i, k ≤ i → i ≤ k+r → odds m i = odds m k := by
  have mono (x y : Nat) (e : x ≤ y) : odds m x ≤ odds m y := by
    unfold odds
    conv => rhs; rw [← Nat.add_sub_of_le e,window_add]
    exact Nat.le_add_right _ _
  intro i hi u
  have := mono k i hi
  have := mono i (k+r) u
  omega

theorem even_deadline {k m n r : Nat} (a : LeastAlive k m) (b : LeastAlive (k+r) n)
    (e : odds m (k+r) = odds m k) :
    m < n ↔ 3^(odds m k) < 2^(k+r) := by
  rw [jump_iff a b (by omega)]
  constructor
  · intro f
    apply Nat.lt_of_not_ge
    intro u
    apply f
    intro i hi
    by_cases t : i ≤ k
    · exact a.2.1 i t
    rw [flat_count e i (by omega) hi]
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hi) u
  · intro lt h
    have := h (k+r) (by omega)
    rw [e] at this
    omega

theorem permanent_iff {k m : Nat} (a : LeastAlive k m) :
    (∀ l, k ≤ l → LeastAlive l m) ↔ Survivor m := by
  constructor
  · intro h i
    exact (h (k+i) (by omega)).2.1 i (by omega)
  · intro h l hl
    exact (plateau_iff a hl).mpr (fun i _ => h i)

end CRF.Pell30
#print axioms CRF.Pell30.frontier_mono
#print axioms CRF.Pell30.plateau_iff
#print axioms CRF.Pell30.jump_iff
#print axioms CRF.Pell30.jump_bit
#print axioms CRF.Pell30.flat_count
#print axioms CRF.Pell30.even_deadline
#print axioms CRF.Pell30.permanent_iff
