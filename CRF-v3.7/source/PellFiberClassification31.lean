import PellInvolution31
namespace CRF.Pell31
open CRF.Pell30

theorem iso_side (x y : Z) (e : x.digit 1 = y.digit 1) (k : Nat) :
    (ah x).digit k = (ah y).digit k ↔ x.digit k = y.digit k := by
  refine ⟨fun b => ?_, fun b => congrArg (fun n => A n % 2^k) b⟩
  by_cases hk : k = 0
  · subst k; have := x.bound 0; have := y.bound 0; omega
  have t := iso av k (x.digit k) (y.digit k) (by
    intro r hr _
    exact (project x (by omega : 1 ≤ k)).trans (e.trans (project y (by omega : 1 ≤ k)).symm)) b
  rwa [Nat.mod_eq_of_lt (x.bound k), Nat.mod_eq_of_lt (y.bound k)] at t

theorem other (x y : Z) (e : x.digit 1 ≠ y.digit 1) : x.digit 1 = (R y).digit 1 := by
  have := x.bound 1
  have := complement y 1
  omega

theorem fibers (x y : Z) : ah x = ah y ↔ x = y ∨ x = R y := by
  constructor
  · intro h
    by_cases e : x.digit 1 = y.digit 1
    · left; apply Z.ext; funext k; apply (iso_side _ _ e k).mp; rw [h]
    · right; apply Z.ext; funext k; apply (iso_side _ _ (other x y e) k).mp
      rw [h, reflected_A]
  · rintro (e|e)
    · rw [e]
    · rw [e,reflected_A]

theorem nOntoFinite (y k : Nat) : ∃ m, N m % 2^k = y % 2^k := by
  induction k with
  | zero => exact ⟨0, by simp; omega⟩
  | succ k ih =>
    by_cases z : k = 0
    · subst k; exact ⟨y,nParity y⟩
    obtain ⟨m,e⟩ := ih
    have s (a : Nat) : a%2^(k+1) = a%2^k ∨ a%2^(k+1) = a%2^k + 2^k := by
      have t := split_digit k (a%2^(k+1)) (Nat.mod_lt _ (Nat.pow_pos (by decide)))
      rwa [lower] at t
    have eq : N (m+2^k)%2^k = N m%2^k := same ns (Nat.add_mod_right _ _)
    have t := toggle ns k m (by omega)
    have := s (N m)
    have := s (N (m+2^k))
    have := s y
    by_cases h : N m % 2^(k+1) = y % 2^(k+1)
    · exact ⟨m,h⟩
    · exact ⟨m+2^k,by omega⟩

theorem nh_onto (y : Z) : ∃ x, nh x = y := by
  have s (k : Nat) : ∃ m, N m%2^k = y.digit k := by
    obtain ⟨m,e⟩ := nOntoFinite (y.digit k) k
    exact ⟨m,e.trans (Nat.mod_eq_of_lt (y.bound k))⟩
  let f := fun k => Classical.choose (s k)
  have a (k) : N (f k)%2^k = y.digit k := Classical.choose_spec (s k)
  have b (k) : f (k+1)%2^(k+1)%2^k = f k%2^k := by
    rw [lower, ← nIso, ← lower k (N (f (k+1))), a, y.compat,a]
  refine ⟨⟨fun k => f k%2^k,fun _ => Nat.mod_lt _ (Nat.pow_pos (by decide)),b⟩,?_⟩
  apply Z.ext
  funext k
  exact (reduce ns k (f k)).symm.trans (a k)
end CRF.Pell31
