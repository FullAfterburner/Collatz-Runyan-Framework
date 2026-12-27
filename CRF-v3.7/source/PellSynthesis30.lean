import PellResidueElimination30
import PellReflection30
namespace CRF.Pell30

def mirror21 (k m : Nat) := 2^k - 1 - m
def partner21 (k m : Nat) := mirror21 k (m % (2^k))

theorem mirror_distinct21 {k m : Nat} (hk : 1 ≤ k) (hm : m < 2^k) :
    mirror21 k m ≠ m := by
  unfold mirror21
  cases k with
  | zero => omega
  | succ k =>
    rw [Nat.pow_succ] at hm ⊢
    omega

theorem pair_exact21 {k m j : Nat} (hk : 1 ≤ k) (hm : m < 2^k) (hj : j < 2^k) :
    matchesWord (bitAt (A m)) k j ↔ j = m ∨ j = mirror21 k m := by
  have b : ∀ i, i < k → bitAt (A m) i < 2 :=
    fun i _ => Nat.mod_lt _ (by decide)
  obtain ⟨x,y,_,_,_,_,_,_,_,u⟩ :=
    exactly_two (bitAt (A m)) (odd_start m) k hk b 0
  have a := (u m (by omega) (by omega)).mp (fun _ _ => rfl)
  have h : m + mirror21 k m + 1 = 2^k := by unfold mirror21; omega
  have z : matchesWord (bitAt (A m)) k (mirror21 k m) :=
    fun i hi => (reflected_bit20 k m _ i h hi).symm
  have c := (u (mirror21 k m) (by omega) (by omega)).mp z
  have d := mirror_distinct21 hk hm
  rw [u j (by omega) (by omega)]
  constructor <;> intro hj' <;> omega

theorem prefix_mirror21 {k m i : Nat} (hm : m < 2^k) (hi : i ≤ k) :
    Alive m i ↔ Alive (mirror21 k m) i := by
  have h := reflected_odds20 k m (mirror21 k m) (by unfold mirror21; omega)
  constructor
  · intro a j hj
    rw [← h j (by omega)]
    exact a j hj
  · intro a j hj
    rw [h j (by omega)]
    exact a j hj

theorem partner_alive21 (r m : Nat) (hr : 1 ≤ r) :
    Alive m r ↔ Alive (partner21 r m) r := by
  have a := rigidity_alive_transfer (m % (2^r)) r (m / (2^r)) r hr (Nat.le_refl _)
  rw [Nat.mod_add_div] at a
  exact a.symm.trans (reflected_alive20 r (m % (2^r)) (Nat.mod_lt m (Nat.pow_pos (by decide : 0 < 2))))

theorem frontier_partner21 {k m : Nat} (a : LeastAlive k m) (hk : 1 ≤ k)
    (eligible : 3 ≤ partner21 k m) : m ≤ partner21 k m :=
  a.2.2 _ eligible ((partner_alive21 k m hk).mp a.2.1)

private theorem exp21 (r : Nat) : r < 2^r := by
  induction r with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

theorem reflected_deadline21 {m : Nat} (h : FirstDeadlineFailure m)
    (r : Nat) (hr : 1 ≤ r) (lt : partner21 r m < m) :
    partner21 r m < 3 ∨ r < 3 * partner21 r m := by
  by_cases small : partner21 r m < 3
  · exact Or.inl small
  · right
    apply Nat.lt_of_not_ge
    intro late
    apply h.2.2 _ (by omega : 3 ≤ partner21 r m) lt
    by_cases p : r ≤ 3*m
    · have a : Alive m r := fun i hi => h.2.1 i (by omega)
      exact alive_short ((partner_alive21 r m hr).mp a) late
    · have t := exp21 r
      have u : m < 2^r := by omega
      unfold partner21 mirror21 at lt
      rw [Nat.mod_eq_of_lt u] at lt
      omega

def Candidate21 (m : Nat) : Prop :=
  DeadlinePlateau m ∧ Residue19 (m % 16) ∧
  (∀ i, 0 < i → i ≤ 3*m → 15601*i < 24727*odds m i) ∧
  (∀ r, 1 ≤ r → m % (2^r) < m → m % (2^r) < 3 ∨ r < 3*(m % (2^r))) ∧
  (∀ r, 1 ≤ r → partner21 r m < m → partner21 r m < 3 ∨ r < 3*partner21 r m)

theorem first_candidate21 {m : Nat} (h : FirstDeadlineFailure m) : Candidate21 m :=
  ⟨deadline_plateau h, failure_residue19 h,
    fun _ hi lim => unbounded_prefix15601 h.2.1 hi lim,
    rigidity_residue_obstruction h, reflected_deadline21 h⟩

theorem candidate_criterion21 :
    (∀ m, 3 ≤ m → ¬ Delayed m) ↔ (∀ m, ¬ Candidate21 m) := by
  constructor
  · intro a m c
    exact a m c.1.1 (plateau_implies_delayed c.1)
  · intro a m hm d
    obtain ⟨j,_,f⟩ := deadline_minimal_exists m hm d
    exact a j (first_candidate21 f)

end CRF.Pell30
#print axioms CRF.Pell30.mirror_distinct21
#print axioms CRF.Pell30.pair_exact21
#print axioms CRF.Pell30.prefix_mirror21
#print axioms CRF.Pell30.partner_alive21
#print axioms CRF.Pell30.frontier_partner21
#print axioms CRF.Pell30.reflected_deadline21
#print axioms CRF.Pell30.first_candidate21
#print axioms CRF.Pell30.candidate_criterion21
