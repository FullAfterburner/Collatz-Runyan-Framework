import PellExceptions30
namespace CRF.Pell30

def Alive (m k : Nat) := ∀ i, i ≤ k → 2^i ≤ 3^(odds m i)
def LeastAlive (k m : Nat) :=
  3 ≤ m ∧ Alive m k ∧ ∀ n, 3 ≤ n → Alive n k → m ≤ n

theorem alive_short {m k i : Nat} (h : Alive m k) (hi : i ≤ k) : Alive m i :=
  fun j hj => h j (Nat.le_trans hj hi)

theorem alive_next (m k : Nat) :
    Alive m (k+1) ↔ Alive m k ∧ 2^(k+1) ≤ 3^(odds m (k+1)) := by
  constructor
  · intro h; exact ⟨alive_short h (by omega), h _ (by omega)⟩
  · rintro ⟨h,t⟩ i hi
    by_cases e : i = k+1
    · subst i; exact t
    exact h i (by omega)

theorem alive_shift {m k : Nat} (hk : 1 ≤ k) (h : Alive m k) :
    Alive (m+2^k) k := by
  have aux (i : Nat) (hi : i ≤ k) : odds (m+2^k) i = odds m i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have g (j : Nat) : odds j (i+1) = odds j i + bitAt (A j) i := by
        unfold odds; rw [window,Nat.zero_add]
      rw [g,g,ih (by omega),(pell_bit_split k m hk).1 i (by omega)]
  intro i hi
  rw [aux i hi]
  exact h i hi

theorem forced_lift {m k : Nat} (hk : 1 ≤ k) (h : Alive m k)
    (f : ¬ Alive m (k+1)) : Alive (m+2^k) (k+1) := by
  have g (j : Nat) : odds j (k+1) = odds j k + bitAt (A j) k := by
    unfold odds; rw [window,Nat.zero_add]
  have good (j : Nat) (e : odds j k = odds m k) (o : bitAt (A j) k = 1) :
      2^(k+1) ≤ 3^(odds j (k+1)) := by
    rw [g,e,o,Nat.pow_succ 2,Nat.pow_succ 3]
    have := h k (by omega)
    omega
  have a : bitAt (A m) k ≠ 1 := fun o => f ((alive_next m k).mpr ⟨h,good m rfl o⟩)
  have b := (pell_bit_split k m hk).2
  apply (alive_next _ _).mpr
  refine ⟨alive_shift hk h,good _ (odds_shift k m hk) ?_⟩
  unfold bitAt at *
  omega

theorem alive_exists (k : Nat) : ∃ m, 3 ≤ m ∧ Alive m k := by
  induction k with
  | zero => exact ⟨3,by decide,fun i hi => by have : i=0 := (by omega); subst i; decide⟩
  | succ k ih =>
    obtain ⟨m,hm,h⟩ := ih
    by_cases z : k = 0
    · subst k
      exact ⟨3,by decide, (alive_next 3 0).mpr ⟨fun i hi => by
        have : i=0 := by omega
        subst i
        decide,by decide⟩⟩
    by_cases t : Alive m (k+1)
    · exact ⟨m,hm,t⟩
    exact ⟨m+2^k,Nat.le_trans hm (Nat.le_add_right _ _),forced_lift (by omega) h t⟩

theorem least_exists (k : Nat) : ∃ m, LeastAlive k m := by
  obtain ⟨m,hm,h⟩ := alive_exists k
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases t : ∃ n, n < m ∧ 3 ≤ n ∧ Alive n k
    · obtain ⟨n,lt,a,b⟩ := t
      exact ih n lt a b
    exact ⟨m,hm,h,fun n a b => Nat.le_of_not_gt (fun lt => t ⟨n,lt,a,b⟩)⟩

theorem frontier_move {k m n : Nat} (hk : 1 ≤ k)
    (a : LeastAlive k m) (b : LeastAlive (k+1) n) :
    m ≤ n ∧ n ≤ m+2^k ∧ (m = n ↔ Alive m (k+1)) := by
  have lo := a.2.2 n b.1 (alive_short b.2.1 (by omega))
  have hm := a.1
  by_cases t : Alive m (k+1)
  · have hi := b.2.2 m hm t
    exact ⟨lo,Nat.le_trans hi (Nat.le_add_right _ _),fun _ => t,fun _ => by omega⟩
  have hi := b.2.2 (m+2^k) (Nat.le_trans hm (Nat.le_add_right _ _)) (forced_lift hk a.2.1 t)
  exact ⟨lo,hi,fun e => e.symm ▸ b.2.1,fun u => False.elim (t u)⟩

theorem frontier_criterion :
    (∀ m, 3 ≤ m → ¬ Delayed m) ↔ (∀ k m, LeastAlive k m → k < 3*m) := by
  constructor
  · intro h k m a
    exact Nat.lt_of_not_ge (fun e => h m a.1 (alive_short a.2.1 e))
  · intro h m hm d
    obtain ⟨n,a⟩ := least_exists (3*m)
    have := a.2.2 m hm d
    have := h _ _ a
    omega

end CRF.Pell30
#print axioms CRF.Pell30.alive_short
#print axioms CRF.Pell30.alive_next
#print axioms CRF.Pell30.alive_shift
#print axioms CRF.Pell30.forced_lift
#print axioms CRF.Pell30.alive_exists
#print axioms CRF.Pell30.least_exists
#print axioms CRF.Pell30.frontier_move
#print axioms CRF.Pell30.frontier_criterion
