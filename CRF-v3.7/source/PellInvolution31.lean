import PellTwoAdicExtension31
namespace CRF.Pell31
open CRF.Pell30

theorem compMod (k a b : Nat) (e : a+b+1 = 2^(k+1)) :
    a%2^k + b%2^k + 1 = 2^k := by
  have u := split_digit k a (by omega)
  have v := split_digit k b (by omega)
  have s := Nat.mod_lt a (by exact Nat.pow_pos (by decide) : 0 < 2^k)
  have t := Nat.mod_lt b (by exact Nat.pow_pos (by decide) : 0 < 2^k)
  rw [Nat.pow_succ] at e
  omega

def R (x : Z) : Z where
  digit k := 2^k-1-x.digit k
  bound k := by have := x.bound k; omega
  compat k := by
    have b := x.bound (k+1)
    have a := compMod k (x.digit (k+1)) (2^(k+1)-1-x.digit (k+1)) (by omega)
    rw [x.compat] at a
    omega

theorem complement (x : Z) (k : Nat) : x.digit k + (R x).digit k + 1 = 2^k := by
  have := x.bound k
  simp only [R]; omega

theorem involution (x : Z) : R (R x) = x := by
  apply Z.ext
  funext k
  have := complement x k
  have := complement (R x) k
  omega

theorem flip (x : Z) : (R x).digit 1 ≠ x.digit 1 := by
  have := complement x 1
  omega

theorem no_fixed (x : Z) : R x ≠ x := fun e => flip x (congrArg (fun t => t.digit 1) e)

theorem continuous_R : Continuous2 R := by
  intro x k
  exact ⟨k, fun y e => congrArg (fun n => 2^k-1-n) e⟩

theorem reflected_A (x : Z) : ah (R x) = ah x := by
  apply Z.ext
  funext k
  cases k with
  | zero => have := (ah (R x)).bound 0; have := (ah x).bound 0; omega
  | succ k => exact (reflected_A20 _ _ _ (by omega) (complement x (k+1))).symm

theorem reflected_N (x : Z) : nh (R x) = R (nh x) := by
  apply Z.ext
  funext k
  cases k with
  | zero => have := (nh (R x)).bound 0; have := (R (nh x)).bound 0; omega
  | succ k =>
    have e := Nat.mod_eq_zero_of_dvd (reflected_N20 _ _ _ (by omega) (complement x (k+1)))
    let d := 2^(k+1)
    let a := N (x.digit (k+1))
    let b := N ((R x).digit (k+1))
    change (a+b+1)%d = 0 at e
    rw [← Nat.mod_add_mod, Nat.add_mod a b, Nat.mod_add_mod] at e
    have p : 0 < d := Nat.pow_pos (by decide)
    have u := Nat.mod_lt a p
    have v := Nat.mod_lt b p
    change b%d = d-1-a%d
    by_cases h : a%d+b%d+1 < d
    · rw [Nat.mod_eq_of_lt h] at e; omega
    · rw [Nat.mod_eq_sub_mod (by omega : d ≤ a%d+b%d+1),
          Nat.mod_eq_of_lt (by omega : a%d+b%d+1-d < d)] at e
      omega
end CRF.Pell31
