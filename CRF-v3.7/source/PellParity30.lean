import PellRecovery30
namespace CRF.Pell30

-- Input at time zero is included. Only the first k entries of w matter.
def bitAt (x i : Nat) := afterSteps i x % 2
def matchesWord (w : Nat → Nat) (k m : Nat) :=
  ∀ i, i < k → bitAt (A m) i = w i

theorem shift_bit (k x y u : Nat) (h : y=x+2^k*u) (o : u%2=1) :
    (∀ i, i<k → bitAt x i = bitAt y i) ∧ bitAt x k ≠ bitAt y k := by
  induction k generalizing x y u with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at h
    simp only [bitAt,afterSteps]
    constructor
    · intro i hi; omega
    · omega
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_comm (2^k) 2,Nat.mul_assoc] at h
    have e : x%2=y%2 := by omega
    have t : ∃ v, step y = step x + 2^k*v ∧ v%2=1 := by
      by_cases b : x%2=0
      · refine ⟨u,?_,o⟩
        unfold step
        rw [← e,if_pos b,if_pos b]; omega
      · refine ⟨3*u,?_,by omega⟩
        unfold step
        rw [← e,if_neg b,if_neg b,Nat.mul_left_comm (2^k) 3]
        omega
    obtain ⟨v,g,a⟩ := t
    obtain ⟨eq,ne⟩ := ih _ _ _ g a
    refine ⟨?_,ne⟩
    intro i hi
    cases i with
    | zero => exact e
    | succ i => exact eq i (by omega)

theorem pell_bit_split (k m : Nat) (hk : 1 ≤ k) :
    (∀ i, i<k → bitAt (A m) i = bitAt (A (m+2^k)) i) ∧
    bitAt (A m) k ≠ bitAt (A (m+2^k)) k := by
  obtain ⟨u,h,o⟩ := value_stride k m hk
  exact shift_bit _ _ _ u h o

theorem odd_start (m : Nat) : bitAt (A m) 0 = 1 := by
  change A m%2=1
  have t := residue_four m
  split at t <;> omega

theorem extend_word (w : Nat → Nat) (k m : Nat) :
    matchesWord w (k+1) m ↔ matchesWord w k m ∧ bitAt (A m) k=w k := by
  constructor
  · intro h; exact ⟨fun i hi => h i (by omega), h k (by omega)⟩
  · rintro ⟨h,t⟩ i hi
    by_cases c : i=k
    · exact c.symm ▸ t
    · exact h i (by omega)

-- One match in each index parity, in any consecutive block.
theorem one_per_parity (w : Nat → Nat) (hw : w 0=1) (k : Nat) (hk : 1 ≤ k)
    (bits : ∀ i, i<k → w i<2) (b p : Nat) (hp : p<2) :
    ∃ m, b ≤ m ∧ m < b+2^k ∧ m%2=p ∧ matchesWord w k m ∧
      ∀ j, b ≤ j → j < b+2^k → j%2=p → matchesWord w k j → j=m := by
  induction k generalizing b with
  | zero => omega
  | succ k ih =>
    by_cases z : k=0
    · subst k
      have t : ∃ m, b ≤ m ∧ m < b+2 ∧ m%2=p := by
        by_cases c : b%2=p
        · exact ⟨b,by omega⟩
        · exact ⟨b+1,by omega⟩
      obtain ⟨m,l,h,e⟩ := t
      rw [Nat.pow_one]
      refine ⟨m,l,h,e,?_,?_⟩
      · intro i hi
        rw [show i=0 by omega,hw,odd_start]
      · intro j jl jh je _; omega
    have pos : 1 ≤ k := by omega
    have small := ih pos (fun i hi => bits i (by omega))
    obtain ⟨m,l,h,e,f,unique⟩ := small b
    obtain ⟨_,_,_,_,_,other⟩ := small (b+2^k)
    obtain ⟨eq,ne⟩ := pell_bit_split k m pos
    have g : matchesWord w k (m+2^k) := fun i hi => (eq i hi).symm.trans (f i hi)
    have even : 2^k%2=0 := by
      cases k with
      | zero => omega
      | succ k => rw [Nat.pow_succ]; omega
    have ep : (m+2^k)%2=p := by omega
    have right (j) (jl : b+2^k ≤ j) (jh : j<b+2^k+2^k)
        (je : j%2=p) (jf : matchesWord w k j) : j=m+2^k :=
      (other j jl jh je jf).trans (other _ (by omega) (by omega) ep g).symm
    have either (j) (jl : b≤j) (jh : j<b+2^(k+1)) (je : j%2=p)
        (jf : matchesWord w (k+1) j) : j=m ∨ j=m+2^k := by
      rw [Nat.pow_succ] at jh
      have a := ((extend_word _ _ _).mp jf).1
      by_cases c : j<b+2^k
      · exact .inl (unique j jl c je a)
      · exact .inr (right j (by omega) (by omega) je a)
    have bk := bits k (by omega)
    by_cases c : bitAt (A m) k=w k
    · refine ⟨m,l,by rw [Nat.pow_succ]; omega,e,(extend_word _ _ _).mpr ⟨f,c⟩,?_⟩
      intro j jl jh je jf
      rcases either j jl jh je jf with t|t
      · exact t
      · subst j; exact False.elim (ne (c.trans ((extend_word _ _ _).mp jf).2.symm))
    · have d : bitAt (A (m+2^k)) k=w k := by unfold bitAt at *; omega
      refine ⟨m+2^k,by omega,by rw [Nat.pow_succ]; omega,ep,(extend_word _ _ _).mpr ⟨g,d⟩,?_⟩
      intro j jl jh je jf
      rcases either j jl jh je jf with t|t
      · subst j; exact False.elim (c ((extend_word _ _ _).mp jf).2)
      · exact t

theorem exactly_two (w : Nat → Nat) (hw : w 0=1) (k : Nat) (hk : 1 ≤ k)
    (bits : ∀ i, i<k → w i<2) (b : Nat) :
    ∃ e o, b ≤ e ∧ e < b+2^k ∧ b ≤ o ∧ o < b+2^k ∧ e%2=0 ∧ o%2=1 ∧ e ≠ o ∧
      ∀ j, b ≤ j → j < b+2^k → (matchesWord w k j ↔ j=e ∨ j=o) := by
  obtain ⟨e,l,h,p,f,u⟩ := one_per_parity w hw k hk bits b 0 (by decide)
  obtain ⟨o,a,c,q,g,v⟩ := one_per_parity w hw k hk bits b 1 (by decide)
  refine ⟨e,o,l,h,a,c,p,q,by omega,?_⟩
  intro j jl jh
  constructor
  · intro t
    by_cases d : j%2=0
    · exact .inl (u j jl jh d t)
    · exact .inr (v j jl jh (by omega) t)
  · rintro (rfl|rfl) <;> assumption

theorem shadow_odd (x k b : Nat) (h : x%2=1) (hk : 1 ≤ k) :
    ∃ m, b ≤ m ∧ m < b+2^k ∧ ∀ i, i < k → bitAt (A m) i = bitAt x i := by
  obtain ⟨m,l,u,_,e,_⟩ := one_per_parity (bitAt x) h k hk
    (fun i _ => Nat.mod_lt _ (by decide)) b 1 (by decide)
  exact ⟨m,l,u,e⟩

theorem least_period (k : Nat) (hk : 2 ≤ k) :
    (∀ m i, i<k → bitAt (A m) i = bitAt (A (m+2^k)) i) ∧
    ∀ d, 0<d → d<2^k → ∃ m i, i<k ∧ bitAt (A m) i ≠ bitAt (A (m+d)) i := by
  refine ⟨fun m => (pell_bit_split k m (by omega)).1,?_⟩
  intro d hd h
  cases Classical.em (∃ m i, i<k ∧ bitAt (A m) i ≠ bitAt (A (m+d)) i) with
  | inl a => exact a
  | inr no =>
    have per (m i) (hi : i<k) : bitAt (A m) i = bitAt (A (m+d)) i :=
      Classical.byContradiction (fun c => no ⟨m,i,hi,c⟩)
    obtain ⟨e,_,_,_,_,u⟩ := one_per_parity (bitAt (A 0)) (odd_start 0) k (by omega)
      (fun i _ => Nat.mod_lt _ (by decide)) 0 0 (by decide)
    have hz : 0=e := u 0 (by omega) (by omega) rfl (fun _ _ => rfl)
    have odd : d%2=1 := by
      by_cases t : d%2=0
      · have v := u d (by omega) (by omega) t (fun i hi => by simpa using (per 0 i hi).symm)
        omega
      · omega
    have h4 : 4 ≤ 2^k := by
      have r : 0 < 2^(k-2) := Nat.pow_pos (by decide)
      calc
        4 ≤ 2^(k-2)*2^2 := by omega
        _ = 2^k := by rw [← Nat.pow_add,Nat.sub_add_cancel hk]
    have z : 2^k%2=0 := by
      cases k with
      | zero => omega
      | succ k => rw [Nat.pow_succ]; omega
    by_cases t : d+d<2^k
    · have f := u (d+d) (by omega) (by omega) (by omega) (fun i hi =>
        (per d i hi).symm.trans (by simpa using (per 0 i hi).symm))
      omega
    · have neq : d+d ≠ 2^k := by
        have m4 : 2^k%4=0 := by
          have a : 2^k = 2^(k-2)*2^2 := by rw [← Nat.pow_add,Nat.sub_add_cancel hk]
          rw [a]; omega
        omega
      have f := u (d+d-2^k) (by omega) (by omega) (by omega) (fun i hi => by
        have a := (pell_bit_split k (d+d-2^k) (by omega)).1 i hi
        rw [Nat.sub_add_cancel (by omega : 2^k ≤ d+d)] at a
        exact a.trans ((per d i hi).symm.trans (by simpa using (per 0 i hi).symm)))
      omega
end CRF.Pell30
#print axioms CRF.Pell30.shift_bit
#print axioms CRF.Pell30.pell_bit_split
#print axioms CRF.Pell30.odd_start
#print axioms CRF.Pell30.extend_word
#print axioms CRF.Pell30.one_per_parity
#print axioms CRF.Pell30.exactly_two
#print axioms CRF.Pell30.shadow_odd
#print axioms CRF.Pell30.least_period
