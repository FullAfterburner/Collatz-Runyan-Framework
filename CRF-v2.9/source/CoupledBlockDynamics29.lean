import BlockThreshold29

/- CRF v2.9 Stage 3. A segment records the actual shortcut iterate
   together with its affine equation. A counts odd steps and K counts
   all steps in segments constructed by ofBlock and appendSegment.
   These witnesses are sufficient; maximal runs are not required.
   The abstract structure alone does not certify a unique parity word. -/
namespace CRF.Block29

theorem run_join (k l n : ℕ) : run (k+l) n = run l (run k n) := by
  induction k generalizing n with
  | zero => simp [run]
  | succ k ih =>
    rw [Nat.succ_add]
    change run (k+l) (step n) = run l (run k (step n))
    exact ih (step n)

structure Segment (n m A K C : ℕ) : Prop where
  orbit : run K n = m
  balance : 2^K * m = 3^A * n + C
  positive : 0 < C

theorem ofBlock (a b n u m : ℕ) (ha : 0 < a)
    (h : n+1 = 2^a*u) (g : 3^a*u = 2^b*m+1) :
    Segment n m a (a+b) (3^a-2^a) := by
  have lt : (2:ℕ)^a < 3^a := by
    clear h g
    revert ha
    induction a with
    | zero => intro hzero; omega
    | succ a ih =>
      intro _hp
      rw [pow_succ, pow_succ]
      rcases Nat.eq_zero_or_pos a with z | p
      · subst a; norm_num
      · have t := ih p
        omega
  have e : 2^(a+b)*m + 2^a = 3^a*n + 3^a := by
    calc
      _ = 2^a*(2^b*m+1) := by rw [pow_add]; ring
      _ = 2^a*(3^a*u) := by rw [g]
      _ = 3^a*(2^a*u) := by ring
      _ = 3^a*(n+1) := by rw [h]
      _ = _ := by ring
  constructor
  · rw [run_join]
    exact block a b n u m h g
  · omega
  · omega

variable {n m z A K C B L D : ℕ}

-- This rule can be applied repeatedly, with no fixed bound on block count.
theorem appendSegment (s : Segment n m A K C) (t : Segment m z B L D) :
    Segment n z (A+B) (K+L) (3^B*C + 2^K*D) := by
  constructor
  · rw [run_join, s.orbit, t.orbit]
  · calc
      2^(K+L)*z = 2^K*(2^L*z) := by rw [pow_add]; ring
      _ = 2^K*(3^B*m+D) := by rw [t.balance]
      _ = 3^B*(2^K*m)+2^K*D := by ring
      _ = 3^B*(3^A*n+C)+2^K*D := by rw [s.balance]
      _ = _ := by rw [pow_add]; ring
  · have hc := s.positive
    have hd := t.positive
    positivity

theorem segment_descent (s : Segment n m A K C) :
    run K n < n ↔ C < (2^K-3^A)*n := by
  rw [s.orbit, Nat.sub_mul]
  have eq := s.balance
  constructor
  · intro h
    have l := Nat.mul_lt_mul_of_pos_left h (show 0 < (2:ℕ)^K by positivity)
    omega
  · intro h
    by_contra! hn
    have l := Nat.mul_le_mul_left (2^K) hn
    omega

theorem segment_expands (s : Segment n m A K C) (h : 2^K ≤ 3^A) :
    n < run K n := by
  rw [s.orbit]
  by_contra! hm
  have le := Nat.mul_le_mul h hm
  have e := s.balance
  have p := s.positive
  omega

theorem segment_return (s : Segment n m A K C) (h : run K n = n) :
    3^A < 2^K ∧ (2^K-3^A)*n = C ∧ (2^K-3^A) ∣ C := by
  have lt : (3:ℕ)^A < 2^K := by
    by_contra! le
    have g := segment_expands s le
    omega
  have same : m = n := s.orbit.symm.trans h
  have e := s.balance
  rw [same] at e
  have f : (2^K-3^A)*n = C := by rw [Nat.sub_mul]; omega
  exact ⟨lt, f, ⟨n, f.symm⟩⟩

-- Exact family: 128k+11 -> 144k+13 -> 54k+5, with block lengths 3 and 3.
theorem class_11_pair (k : ℕ) :
    Segment (128*k+11) (54*k+5) 3 6 23 := by
  have s := ofBlock 2 1 (128*k+11) (32*k+3) (144*k+13)
    (by decide) (by ring) (by ring)
  have t := ofBlock 1 2 (144*k+13) (72*k+7) (54*k+5)
    (by decide) (by ring) (by ring)
  exact appendSegment s t

theorem class_11_recovery (k : ℕ) :
    128*k+11 < run 3 (128*k+11) ∧ run 6 (128*k+11) < 128*k+11 := by
  have s := ofBlock 2 1 (128*k+11) (32*k+3) (144*k+13)
    (by decide) (by ring) (by ring)
  refine ⟨segment_expands s (by decide), ?_⟩
  rw [(class_11_pair k).orbit]
  omega

#print axioms run_join
#print axioms ofBlock
#print axioms appendSegment
#print axioms segment_descent
#print axioms segment_expands
#print axioms segment_return
#print axioms class_11_pair
#print axioms class_11_recovery
end CRF.Block29
