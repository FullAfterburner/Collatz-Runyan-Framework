import PellIndexRigidity30
namespace CRF.Pell30

-- X is the reflected negative-index coordinate, expressed over Nat.
def back20 : Nat → Nat
  | 0 => 0
  | n+1 => N n + 1

theorem back_rec20 (m : Nat) :
    back20 (m+2) + back20 m + 4 = 10 * back20 (m+1) := by
  cases m with
  | zero => decide
  | succ n =>
    have h := (recurrence n).1
    simp only [back20]
    omega

private theorem cancel20 {d x y z : Nat} (a : d ∣ x) (b : d ∣ y)
    (h : z + y = 10*x) : d ∣ z := by
  obtain ⟨u,hu⟩ := a
  obtain ⟨v,hv⟩ := b
  refine ⟨10*u-v, ?_⟩
  rw [Nat.mul_sub, Nat.mul_left_comm d 10 u]
  omega

-- Combine the two recurrences at abstract coordinates before instantiation.
private theorem balance20 {x y z u v w : Nat}
    (hs : z + x + 4 = 10*y) (hr : w + u = 10*v + 4) :
    (z + u) + (x + w) = 10*(y + v) := by
  omega

theorem reflected_sum20 (k : Nat) (hk : 1 ≤ k) :
    ∀ m j : Nat, m+j = 2^k → 2^k ∣ back20 m + N j := by
  have base : 2^k ∣ N (2^k) := by
    obtain ⟨u,h,_⟩ := stride k hk 0
    rw [Nat.zero_add, show N 0 = 0 by decide, Nat.zero_add] at h
    exact ⟨u,h⟩
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro j e
    cases m with
    | zero =>
      rw [Nat.zero_add] at e
      rw [e, back20, Nat.zero_add]
      exact base
    | succ n =>
      cases n with
      | zero =>
        obtain ⟨u,h,_⟩ := stride k hk 1
        have h1 : N (j+2) = 5 + 2^k*u := by
          rw [show j+2 = 1+2^k by omega, h, show N 1 = 5 by decide]
        have r := (recurrence j).1
        rw [show j+1 = 2^k by omega] at r
        have b : 2^k ∣ 2^k*u := ⟨u,rfl⟩
        rw [show back20 1 = 1 by decide]
        exact cancel20 base b (by omega)
      | succ t =>
        have a := ih (t+1) (by omega) (j+1) (by omega)
        have b := ih t (by omega) (j+2) (by omega)
        have r := (recurrence j).1
        have s := back_rec20 t
        have combined : (back20 (t+2) + N j) + (back20 t + N (j+2)) =
            10 * (back20 (t+1) + N (j+1)) :=
          balance20 s r
        exact cancel20 a b combined

theorem reflected_N20 (k m j : Nat) (hk : 1 ≤ k) (e : m+j+1 = 2^k) :
    2^k ∣ N m + N j + 1 := by
  have h := reflected_sum20 k hk (m+1) j (by omega)
  rw [back20] at h
  rw [show N m + N j + 1 = N m + 1 + N j by omega]
  exact h

private theorem poly20 (x y : Nat) :
    3*x*(x+1)+1 + (x+y+1)*(3*y) =
    3*y*(y+1)+1 + (x+y+1)*(3*x) := by
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul,
    Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.add_assoc,
    Nat.add_comm, Nat.add_left_comm]

theorem reflected_A20 (k m j : Nat) (hk : 1 ≤ k) (e : m+j+1 = 2^k) :
    A m % (2^k) = A j % (2^k) := by
  obtain ⟨u,hu⟩ := reflected_N20 k m j hk e
  have h := poly20 (N m) (N j)
  rw [hu, Nat.mul_assoc (2^k) u, Nat.mul_assoc (2^k) u] at h
  have g := congrArg (fun z : Nat => z % (2^k)) h
  simp only [Nat.add_mul_mod_self_left] at g
  unfold A
  rw [gap_formula, gap_formula]
  exact g

private theorem move20 (k x q i : Nat) (hi : i < k) :
    bitAt x i = bitAt (x+2^k*q) i := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact ih.trans ((shift_bit k (x+2^k*q) (x+2^k*q+2^k) 1
      (by rw [Nat.mul_one]) (by decide)).1 i hi)

theorem reflected_bit20 (k m j i : Nat) (e : m+j+1 = 2^k) (hi : i < k) :
    bitAt (A m) i = bitAt (A j) i := by
  have f (x : Nat) : bitAt (x % (2^k)) i = bitAt x i := by
    have a := move20 k (x % (2^k)) (x / (2^k)) i hi
    rw [Nat.mod_add_div] at a
    exact a
  rw [← f (A m), ← f (A j), reflected_A20 k m j (by omega) e]

theorem reflected_odds20 (k m j : Nat) (e : m+j+1 = 2^k) :
    ∀ i, i ≤ k → odds m i = odds j i := by
  intro i
  induction i with
  | zero => intro _; simp [odds, window]
  | succ i ih =>
    intro hi
    rw [rigidity_odds_succ, rigidity_odds_succ, ih (by omega),
      reflected_bit20 k m j i e (by omega)]

theorem reflected_alive20 (k m : Nat) (hm : m < 2^k) :
    Alive m k ↔ Alive (2^k-1-m) k := by
  have h := reflected_odds20 k m (2^k-1-m) (by omega)
  constructor
  · intro a i hi
    rw [← h i hi]
    exact a i hi
  · intro a i hi
    rw [h i hi]
    exact a i hi

theorem frontier_half20 {k m : Nat} (a : LeastAlive k m)
    (room : m+4 ≤ 2^k) : 2*m < 2^k := by
  have h := (reflected_alive20 k m (by omega)).mp a.2.1
  have g := a.2.2 (2^k-1-m) (by omega) h
  omega

end CRF.Pell30
#print axioms CRF.Pell30.back_rec20
#print axioms CRF.Pell30.reflected_sum20
#print axioms CRF.Pell30.reflected_N20
#print axioms CRF.Pell30.reflected_A20
#print axioms CRF.Pell30.reflected_bit20
#print axioms CRF.Pell30.reflected_odds20
#print axioms CRF.Pell30.reflected_alive20
#print axioms CRF.Pell30.frontier_half20
