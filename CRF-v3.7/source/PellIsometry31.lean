import PellSynthesis30
namespace CRF.Pell31
open CRF.Pell30

def Strides (f : Nat → Nat) := ∀ r, 1 ≤ r → ∀ m,
  ∃ u, f (m+2^r) = f m + 2^r*u ∧ u%2=1

theorem ns : Strides N := stride
theorem av : Strides A := fun r hr m => value_stride r m hr

theorem reduce {f : Nat → Nat} (h : Strides f) (k x : Nat) :
    f x % 2^k = f (x % 2^k) % 2^k := by
  by_cases e : k = 0
  · simp [e]; omega
  have t (m q : Nat) : f (m+2^k*q) % 2^k = f m % 2^k := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      obtain ⟨u,hu,_⟩ := h k (by omega) (m+2^k*q)
      rw [hu, Nat.add_mul_mod_self_left, ih]
  have a := t (x%2^k) (x/2^k)
  rw [Nat.mod_add_div] at a
  exact a

theorem lower (k x : Nat) : x % 2^(k+1) % 2^k = x % 2^k :=
  Nat.mod_mod_of_dvd x (by rw [Nat.pow_succ]; exact Nat.dvd_mul_right _ _)

theorem split_digit (k x : Nat) (b : x < 2^(k+1)) :
    x = x%2^k ∨ x = x%2^k + 2^k := by
  rw [Nat.pow_succ] at b
  by_cases e : x < 2^k
  · exact .inl (Nat.mod_eq_of_lt e).symm
  · rw [Nat.mod_eq_sub_mod (by omega : 2^k ≤ x), Nat.mod_eq_of_lt (by omega : x-2^k < 2^k)]
    omega

theorem toggle {f : Nat → Nat} (h : Strides f) (k m : Nat) (hk : 1 ≤ k) :
    f (m+2^k) % 2^(k+1) ≠ f m % 2^(k+1) := by
  obtain ⟨u,hu,o⟩ := h k hk m
  have a : u = 1 + 2*(u/2) := by omega
  rw [hu,a,Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,← Nat.pow_succ,
      ← Nat.add_assoc,Nat.add_mul_mod_self_left]
  generalize f m = x
  rw [Nat.pow_succ, ← Nat.mod_add_mod]
  have p : 0 < 2^k := Nat.pow_pos (by decide)
  have b := Nat.mod_lt x (by omega : 0 < 2^k*2)
  generalize x % (2^k*2) = y at *
  by_cases e : y+2^k < 2^k*2
  · rw [Nat.mod_eq_of_lt e]; omega
  · rw [Nat.mod_eq_sub_mod (by omega : 2^k*2 ≤ y+2^k),
        Nat.mod_eq_of_lt (by omega : y+2^k-2^k*2 < 2^k*2)]
    omega

theorem same {f : Nat → Nat} (h : Strides f) {k x y : Nat}
    (e : x % 2^k = y % 2^k) : f x % 2^k = f y % 2^k := by
  rw [reduce h k x, reduce h k y,e]

theorem iso {f : Nat → Nat} (h : Strides f) (k x y : Nat)
    (b : ∀ k, 1 ≤ k → f x % 2^k = f y % 2^k → x%2 = y%2)
    (e : f x % 2^k = f y % 2^k) : x % 2^k = y % 2^k := by
  induction k with
  | zero => simp; omega
  | succ k ih =>
    by_cases z : k = 0
    · subst k; exact b 1 (by decide) e
    have p := congrArg (fun t => t % 2^k) e
    simp only [lower] at p
    have eq := ih p
    have a := split_digit k (x%2^(k+1)) (Nat.mod_lt _ (Nat.pow_pos (by decide)))
    have c := split_digit k (y%2^(k+1)) (Nat.mod_lt _ (Nat.pow_pos (by decide)))
    rw [lower,eq] at a
    rw [lower] at c
    rw [reduce h _ x, reduce h _ y] at e
    have ne := toggle h k (y%2^k) (by omega)
    rcases a with a|a <;> rcases c with c|c <;> rw [a,c] at e ⊢ <;> first | rfl | exact (ne e).elim | exact (ne e.symm).elim

theorem modTwo (k x : Nat) (hk : 1 ≤ k) : x%2^k%2 = x%2 := by
  cases k with
  | zero => omega
  | succ k => exact Nat.mod_mod_of_dvd x (by rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _)

theorem nParity (x : Nat) : N x % 2 = x%2 := by
  have e := (index_four x).1
  omega

theorem nIso (k x y : Nat) : N x % 2^k = N y % 2^k ↔ x%2^k = y%2^k := by
  refine ⟨iso ns k x y ?_,fun e => same ns e⟩
  intro r hr e
  rw [← nParity x, ← nParity y, ← modTwo r _ hr, ← modTwo r (N y) hr,e]
end CRF.Pell31
