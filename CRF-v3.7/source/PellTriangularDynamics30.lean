import Std
namespace CRF.Pell30

def tri (k : Nat) := k*(k+1)/2
def gap (n : Nat) := (n+1)^3 - n^3
def Pell (n k : Nat) := (2*k+1)^2 = 6*(2*n+1)^2 + 3
def step (x : Nat) := if x%2 = 0 then x/2 else (3*x+1)/2

local macro "expand30" : tactic => `(tactic|
  (simp only [Nat.pow_succ, Nat.pow_zero, Nat.mul_add, Nat.add_mul,
    Nat.mul_assoc, Nat.one_mul, Nat.mul_one, Nat.mul_comm, Nat.mul_left_comm] at *
   simp only [← Nat.mul_assoc] at *
   omega))

theorem gap_formula (n : Nat) : gap n = 3*n*(n+1)+1 := by
  unfold gap
  expand30

theorem twice_tri (k : Nat) : 2*tri k = k*(k+1) := by
  unfold tri
  have h : k*(k+1)%2 = 0 := by
    rw [Nat.mul_mod]
    rcases Nat.mod_two_eq_zero_or_one k with e|e <;>
      have t : (k+1)%2 = 1-k%2 := by omega
    all_goals rw [t,e] <;> decide
  omega

theorem triangular_iff_pell (n k : Nat) : gap n = tri k ↔ Pell n k := by
  rw [gap_formula]
  have h := twice_tri k
  unfold Pell
  expand30

def nextPair (n k : Nat) := (5*n+2*k+3,12*n+5*k+8)
def pair : Nat → Nat × Nat
  | 0 => (0,1)
  | m+1 => nextPair (pair m).1 (pair m).2
def N (m : Nat) := (pair m).1
def K (m : Nat) := (pair m).2
def A (m : Nat) := gap (N m)

theorem preserve (n k : Nat) (h : Pell n k) :
    Pell (5*n+2*k+3) (12*n+5*k+8) := by
  unfold Pell at *
  expand30

theorem family (m : Nat) : A m = tri (K m) := by
  apply (triangular_iff_pell _ _).mpr
  induction m with
  | zero => rfl
  | succ m ih => exact preserve _ _ ih

theorem recurrence (m : Nat) :
    N (m+2)+N m = 10*N (m+1)+4 ∧ K (m+2)+K m = 10*K (m+1)+4 := by
  simp only [N,K,pair,nextPair]
  omega

theorem index_four (m : Nat) : N m % 4 = m % 4 ∧ K m % 4 = 1 := by
  induction m with
  | zero => decide
  | succ m ih =>
    change (5*N m+2*K m+3)%4 = (m+1)%4 ∧ (12*N m+5*K m+8)%4 = 1
    omega

theorem exceeds_one (m : Nat) (hm : 0 < m) : 1 < A m := by
  cases m with
  | zero => omega
  | succ i =>
    unfold A
    rw [gap_formula]
    have hn : 0 < N (i+1) := by
      change 0 < 5*N i+2*K i+3
      omega
    exact Nat.succ_lt_succ (Nat.mul_pos (Nat.mul_pos (by decide) hn) (Nat.succ_pos _))

theorem index_eight (m : Nat) :
    N m % 8 = (3*m + 2*(m%2))%8 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h := index_four m
    change (5*N m+2*K m+3)%8 = _
    have e : (m+1)%2 = 1-m%2 := by omega
    rw [e]
    have eq : 5*N m+2*K m+3 + 8*((3*m+2*(m%2))/8) = 3*(m+1)+2*(1-m%2)+8*(N m/8+K m/4+N m/2+m%2) := by omega
    exact (Nat.add_mul_mod_self_left _ 8 _).symm.trans ((congrArg (fun z => z%8) eq).trans (Nat.add_mul_mod_self_left _ 8 _))

theorem residue_eight (m : Nat) :
    A m % 8 = [1,3,7,5,5,7,3,1][m%8]! := by
  unfold A
  rw [gap_formula, Nat.add_mod, Nat.mul_mod, Nat.mul_mod 3, Nat.add_mod (N m), index_eight]
  have t : (3*m+2*(m%2))%8 = (3*(m%8)+2*((m%8)%2))%8 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8)]
    conv => lhs; rw [Nat.add_mod, Nat.mul_mod 3]
    conv => rhs; rw [Nat.add_mod, Nat.mul_mod 3, Nat.mod_mod]
  rw [t]
  generalize he : m%8 = r
  have hr : r < 8 := by omega
  have all8 : ∀ i : Fin 8, (3%8*((3*i.val+2*(i.val%2))%8)%8 *
      (((3*i.val+2*(i.val%2))%8+1%8)%8)%8+1%8)%8 =
      [1,3,7,5,5,7,3,1][i.val]! := by decide
  exact all8 ⟨r,hr⟩

theorem residue_four (m : Nat) :
    A m % 4 = if m%4 = 0 ∨ m%4 = 3 then 1 else 3 := by
  unfold A
  rw [gap_formula, Nat.add_mod, Nat.mul_mod, Nat.mul_mod 3, Nat.add_mod (N m), (index_four m).1]
  have h : m%4 = 0 ∨ m%4 = 1 ∨ m%4 = 2 ∨ m%4 = 3 := by omega
  rcases h with h|h|h|h <;> rw [h] <;> decide

theorem two_drop (m : Nat) (hm : 0 < m) (h : m%4 = 0 ∨ m%4 = 3) :
    step (step (A m)) < A m := by
  have x := exceeds_one m hm
  have r := residue_four m
  rw [if_pos h] at r
  unfold step
  split <;> split <;> omega

theorem two_rises (m : Nat) (h : m%4 = 1 ∨ m%4 = 2) :
    A m < step (A m) ∧ step (A m) < step (step (A m)) := by
  have r := residue_four m
  rw [if_neg (by omega)] at r
  unfold step
  split <;> split <;> omega

theorem third_step (x : Nat) (h : x%8 = 3 ∨ x%8 = 7) :
    (step (step (step x)) > step (step x) ↔ x%8 = 7) ∧
    (step (step (step x)) < step (step x) ↔ x%8 = 3) := by
  unfold step
  split <;> split <;> split <;> omega

theorem increasing (m : Nat) : A m < A (m+1) := by
  have h : N m < N (m+1) := by
    change N m < 5*N m+2*K m+3
    omega
  unfold A
  rw [gap_formula,gap_formula]
  have a := Nat.mul_lt_mul_of_pos_left h (by decide : 0 < 3)
  have b := Nat.mul_lt_mul_of_pos_right a (Nat.succ_pos (N m))
  exact Nat.succ_lt_succ (Nat.lt_of_lt_of_le b
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.le_of_lt h))))

theorem expanding_split (m : Nat) (h : m%4 = 1 ∨ m%4 = 2) :
    (step (step (step (A m))) > step (step (A m)) ↔ m%8 = 2 ∨ m%8 = 5) ∧
    (step (step (step (A m))) < step (step (A m)) ↔ m%8 = 1 ∨ m%8 = 6) := by
  have r := residue_eight m
  have e : m%8 = 1 ∨ m%8 = 2 ∨ m%8 = 5 ∨ m%8 = 6 := by
    rw [← Nat.mod_mod_of_dvd m (by decide : 4 ∣ 8)] at h
    omega
  rcases e with e|e|e|e <;> rw [e] at r
  all_goals
    first | change A m % 8 = 3 at r | change A m % 8 = 7 at r
    have t := third_step (A m) (by omega)
    rw [t.1,t.2]
    omega
end CRF.Pell30
#print axioms CRF.Pell30.gap_formula
#print axioms CRF.Pell30.twice_tri
#print axioms CRF.Pell30.triangular_iff_pell
#print axioms CRF.Pell30.preserve
#print axioms CRF.Pell30.family
#print axioms CRF.Pell30.recurrence
#print axioms CRF.Pell30.index_four
#print axioms CRF.Pell30.exceeds_one
#print axioms CRF.Pell30.index_eight
#print axioms CRF.Pell30.residue_eight
#print axioms CRF.Pell30.residue_four
#print axioms CRF.Pell30.two_drop
#print axioms CRF.Pell30.two_rises
#print axioms CRF.Pell30.third_step
#print axioms CRF.Pell30.increasing
#print axioms CRF.Pell30.expanding_split
