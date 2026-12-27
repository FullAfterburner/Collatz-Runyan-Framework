import PellTriangularDynamics30
namespace CRF.Pell32
open CRF.Pell30

def U : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => 10 * U (n+1) - U n

theorem grows (n : Nat) : U n < U (n+1) := by
  induction n with
  | zero => decide
  | succ n ih => rw [U.eq_3 n]; omega

theorem lucas_rec (n : Nat) : U (n+2) + U n = 10 * U (n+1) := by
  have := grows n
  rw [U.eq_3 n]
  omega

theorem twoStep {motive : Nat → Prop} (zero : motive 0) (one : motive 1)
    (more : ∀ i, motive i → motive (i+1) → motive (i+2)) (n : Nat) : motive n := by
  have p : motive n ∧ motive (n+1) := by
    induction n with
    | zero => exact ⟨zero,one⟩
    | succ i ih => exact ⟨ih.2,more i ih.1 ih.2⟩
  exact p.1

theorem mod_four (n : Nat) : U n % 4 = n % 4 := by
  induction n using twoStep with
  | zero => decide
  | one => decide
  | more n a b => have := lucas_rec n; omega

-- Center is n+h+1. Avoid signed subtraction by moving both terms.
theorem center (f : Nat → Nat) (c : Nat)
    (r : ∀ i, f (i+2) + f i = 10*f (i+1)+c) (n h : Nat) :
    f (n+2*(h+1)) + U (h+1)*f (n+h) =
    f n + U (h+1)*f (n+h+2) := by
  induction h using twoStep generalizing n with
  | zero => simp [U, Nat.add_comm]
  | one =>
    have a := r n
    have b := r (n+2)
    change f (n+2+2) + 10*f (n+1) = f n + 10*f (n+2+1)
    omega
  | more h a b =>
    specialize a (n+2)
    specialize b (n+1)
    rw [show n+2+h=n+(h+2) by omega] at a
    rw [show n+1+(h+1)=n+(h+2) by omega] at b
    have x := r (n+2*(h+3)-2)
    have y := r n
    rw [show n+2*(h+3)-2=n+2+2*(h+1) by omega,
        show n+2+2*(h+1)+1=n+1+2*(h+2) by omega,
        show n+2+2*(h+1)+2=n+2*(h+3) by omega] at x
    have p (z : Nat) := congrArg (fun w => w*z) (lucas_rec (h+1))
    simp only [Nat.add_mul, Nat.mul_assoc] at p
    have l := p (f (n+(h+2)))
    have t := p (f (n+(h+2)+2))
    rw [show h+1+2=h+2+1 by omega] at l t
    rw [show h+3=h+2+1 by omega] at x
    rw [show 2*(h+2)=2*(h+1+1) by omega] at x
    omega

theorem pell_center (n h : Nat) :
    N (n+2*(h+1)) + U (h+1)*N (n+h) =
    N n + U (h+1)*N (n+h+2) :=
  center N 4 (fun i => (recurrence i).1) n h

theorem double_factor (h : Nat) :
    ∃ q, U (2*(h+1)) = 2*U (h+1)*(2*q+1) := by
  have a := center U 0 (fun i => by simpa using lucas_rec i) 0 h
  simp only [Nat.zero_add, U.eq_1] at a
  have b := mod_four h
  have d := mod_four (h+2)
  have e := grows h
  have g : U (h+1) < U (h+2) := grows (h+1)
  let q := (U (h+2) - U h)/4
  have w : U (h+2) = U h + 2*(2*q+1) := by
    unfold q
    have : (U (h+2) - U h)%4 = 2 := by omega
    omega
  refine ⟨q, ?_⟩
  rw [w, Nat.mul_add (U (h+1)) (U h), ← Nat.mul_assoc, Nat.mul_comm (U (h+1)) 2] at a
  omega

-- Exactly r factors of two, for every odd cofactor.
theorem exact_order (r t : Nat) :
    ∃ q, U (2^r*(2*t+1)) = 2^r*(2*q+1) := by
  induction r with
  | zero =>
    simp only [Nat.pow_zero, Nat.one_mul]
    have := mod_four (2*t+1)
    exact ⟨U (2*t+1)/2, by omega⟩
  | succ r ih =>
    obtain ⟨q,hq⟩ := ih
    have hp : 0 < 2^r*(2*t+1) := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
    obtain ⟨h,he⟩ : ∃ h, 2^r*(2*t+1) = h+1 := ⟨_, (Nat.succ_pred_eq_of_pos hp).symm⟩
    obtain ⟨s,hs⟩ := double_factor h
    rw [← he, hq] at hs
    have w : (2*q+1)*(2*s+1) = 2*(q*(2*s+1)+s)+1 := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_add 2 (q*(2*s+1))]
      omega
    refine ⟨q*(2*s+1)+s, ?_⟩
    rw [Nat.pow_succ, Nat.mul_comm (2^r) 2, Nat.mul_assoc, hs, ← w]
    simp only [Nat.mul_assoc]

end CRF.Pell32
