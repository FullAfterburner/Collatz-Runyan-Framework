import PellParity30
namespace CRF.Pell30

-- Sum f over [b,b+n). Input at time zero counts.
def window (b : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => window b f n + f (b+n)
def odds (m : Nat) (k : Nat) := window 0 (bitAt (A m)) k
def weight (b k : Nat) (f : Nat → Nat) := window b (fun m => f (odds m k)) (2^k)
def countOdds (b k s : Nat) := weight b k (fun t => if t=s then 1 else 0)

-- Pascal's definition, including zero outside the row.
def binom : Nat → Nat → Nat
  | 0, j => if j=0 then 1 else 0
  | _+1, 0 => 1
  | n+1, j+1 => binom n j + binom n (j+1)

theorem window_add (b n t : Nat) (f : Nat → Nat) :
    window b f (n+t) = window b f n + window (b+n) f t := by
  induction t with
  | zero => simp [window]
  | succ t ih =>
    rw [← Nat.add_assoc,window,ih,window,Nat.add_assoc b n t,Nat.add_assoc]

theorem window_pair (b n : Nat) (f g h : Nat → Nat)
    (e : ∀ i, i<n → f (b+i)+g (b+i)=h (b+i)) :
    window b f n + window b g n = window b h n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have t := ih (fun i hi => e i (by omega))
    have a := e n (by omega)
    rw [window,window,window]
    omega

theorem window_shift (b n d : Nat) (f : Nat → Nat) :
    window (b+d) f n = window b (fun i => f (i+d)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [window,window,ih,show b+d+n=b+n+d by omega]

theorem odds_shift (k m : Nat) (hk : 1 ≤ k) :
    odds (m+2^k) k = odds m k := by
  have e := (pell_bit_split k m hk).1
  have aux (i : Nat) (hi : i ≤ k) : odds (m+2^k) i = odds m i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have a := ih (by omega)
      unfold odds at *
      rw [window,window,a,Nat.zero_add,e i hi]
  exact aux k (Nat.le_refl _)

theorem split_weight (k m : Nat) (hk : 1 ≤ k) (f : Nat → Nat) :
    f (odds m (k+1))+f (odds (m+2^k) (k+1)) =
      f (odds m k)+f (odds m k+1) := by
  have g (j : Nat) : odds j (k+1) = odds j k + bitAt (A j) k := by
    unfold odds; rw [window,Nat.zero_add]
  rw [g,g,odds_shift k m hk]
  have ne := (pell_bit_split k m hk).2
  have bd (j) : bitAt (A j) k < 2 := Nat.mod_lt _ (by decide)
  have a := bd m
  have b := bd (m+2^k)
  by_cases h : bitAt (A m) k = 0
  · rw [h,show bitAt (A (m+2^k)) k = 1 by omega] <;> rfl
  · rw [show bitAt (A m) k = 1 by omega,show bitAt (A (m+2^k)) k = 0 by omega,Nat.add_comm (f _)] <;> rfl

theorem weight_succ (b k : Nat) (hk : 1 ≤ k) (f : Nat → Nat) :
    weight b (k+1) f = weight b k f + weight b k (fun s => f (s+1)) := by
  unfold weight
  rw [Nat.pow_succ,Nat.mul_two,window_add,window_shift]
  let H := fun m => f (odds m k) + f (odds m k+1)
  apply Eq.trans (b := window b H (2^k))
  · apply window_pair
    exact fun i _ => split_weight k (b+i) hk f
  · symm; apply window_pair; intros; rfl

theorem weight_one (b : Nat) (f : Nat → Nat) : weight b 1 f = 2*f 1 := by
  have h (m) : odds m 1 = 1 := by simp [odds,window,odd_start]
  simp [weight,window,h,Nat.two_mul]

theorem no_zero (b n : Nat) : countOdds b (n+1) 0 = 0 := by
  induction n with
  | zero => unfold countOdds; rw [weight_one]; decide
  | succ n ih =>
    unfold countOdds at *
    rw [weight_succ b (n+1) (by omega),ih]
    have z (d) : window b (fun _ => 0) d = 0 := by
      induction d with
      | zero => rfl
      | succ d hd => rw [window,hd]
    simp [weight,z]

theorem binomial_counts (b n j : Nat) :
    countOdds b (n+1) (j+1) = 2*binom n j := by
  induction n generalizing j with
  | zero =>
    unfold countOdds; rw [weight_one,binom]
    by_cases h : j=0 <;> simp [h,eq_comm]
  | succ n ih =>
    have recu (s : Nat) : countOdds b (n+1+1) (s+1) =
        countOdds b (n+1) (s+1)+countOdds b (n+1) s := by
      unfold countOdds
      rw [weight_succ b (n+1) (by omega)]
      simp
    cases j with
    | zero =>
      rw [recu,no_zero,ih,binom]
      cases n <;> simp [binom]
    | succ j => rw [recu,ih,ih,binom]; omega

theorem window_scale (b n c : Nat) (f : Nat → Nat) :
    window b (fun i => c*f i) n = c*window b f n := by
  induction n with
  | zero => simp [window]
  | succ n ih => rw [window,window,ih,Nat.mul_add]

theorem exponential_sum (b n : Nat) :
    weight b (n+1) (fun s => 2^s) = 4*3^n := by
  induction n with
  | zero => rw [weight_one]
  | succ n ih =>
    have e : weight b (n+1) (fun s => 2^(s+1)) =
        2*weight b (n+1) (fun s => 2^s) := by
      have h : (fun s : Nat => 2^(s+1)) = (fun s => 2*2^s) := by
        funext s; rw [Nat.pow_succ,Nat.mul_comm]
      rw [h]
      unfold weight
      exact window_scale _ _ _ _
    rw [weight_succ b (n+1) (by omega),e,ih,Nat.pow_succ]
    omega

theorem window_mono (b n : Nat) (f g : Nat → Nat) (h : ∀ i, f i ≤ g i) :
    window b f n ≤ window b g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [window,window]; exact Nat.add_le_add ih (h _)

def noncontract (b k : Nat) :=
  weight b k (fun s => if 2^k ≤ 3^s then 1 else 0)

theorem noncontract_bound (b n t : Nat) (h : 3^t < 2^(n+1)) :
    2^(t+1)*noncontract b (n+1) ≤ 4*3^n := by
  rw [← exponential_sum b n]
  unfold noncontract weight
  rw [← window_scale]
  apply window_mono
  intro i
  dsimp only
  split
  next e =>
    rw [Nat.mul_one]
    apply Nat.pow_le_pow_right (by decide)
    by_cases a : odds i (n+1) ≤ t
    · have g := Nat.pow_le_pow_right (by decide : 0 < 3) a
      omega
    · omega
  next => simp

-- At k=8j, dividing by 3*32^j*256^j gives (2/3)*(6561/8192)^j.
theorem eight_block_bound (b j : Nat) (hj : 0 < j) :
    3*32^j*noncontract b (8*j) ≤ 2*6561^j := by
  have lt : 3^(5*j) < 2^(8*j) := by
    rw [Nat.pow_mul,Nat.pow_mul]
    exact Nat.pow_lt_pow_left (by decide) (by omega)
  have e : 8*j-1+1 = 8*j := by omega
  have h := noncontract_bound b (8*j-1) (5*j) (by rw [e]; exact lt)
  rw [e,Nat.pow_succ,Nat.pow_mul] at h
  have g := Nat.mul_le_mul_right 3 h
  have u : 3^(8*j-1)*3=6561^j := by
    rw [← Nat.pow_succ,Nat.succ_eq_add_one,e,Nat.pow_mul]
  rw [Nat.mul_assoc 4,u] at g
  change 32^j*2*noncontract b (8*j)*3 ≤ 4*6561^j at g
  rw [Nat.mul_right_comm (32^j) 2] at g
  rw [Nat.mul_assoc 3]
  omega
end CRF.Pell30
#print axioms CRF.Pell30.window_add
#print axioms CRF.Pell30.window_pair
#print axioms CRF.Pell30.window_shift
#print axioms CRF.Pell30.odds_shift
#print axioms CRF.Pell30.split_weight
#print axioms CRF.Pell30.weight_succ
#print axioms CRF.Pell30.weight_one
#print axioms CRF.Pell30.no_zero
#print axioms CRF.Pell30.binomial_counts
#print axioms CRF.Pell30.window_scale
#print axioms CRF.Pell30.exponential_sum
#print axioms CRF.Pell30.window_mono
#print axioms CRF.Pell30.noncontract_bound
#print axioms CRF.Pell30.eight_block_bound
