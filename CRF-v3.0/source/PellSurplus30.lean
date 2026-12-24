import PellPlateau30
namespace CRF.Pell30
set_option exponentiation.threshold 2048

theorem lower_gap : 3^306 < (2:Nat)^485 := by decide
theorem upper_gap : 2^1054 < (3:Nat)^665 := by decide

theorem low_contract {s k : Nat} (hk : 0 < k) (h : 485*s ≤ 306*k) :
    3^s < 2^k := by
  have u : (3^s)^485 < ((2:Nat)^k)^485 := by
    rw [← Nat.pow_mul, Nat.mul_comm s, ← Nat.pow_mul, Nat.mul_comm k]
    have a := Nat.pow_le_pow_right (by decide : 0 < 3) h
    rw [Nat.pow_mul 3 306 k] at a
    rw [Nat.pow_mul 2 485 k]
    exact Nat.lt_of_le_of_lt a (Nat.pow_lt_pow_left lower_gap (Nat.ne_of_gt hk))
  exact Nat.lt_of_not_ge (fun e => Nat.not_lt_of_ge (Nat.pow_le_pow_left e 485) u)

theorem high_safe {s k : Nat} (h : 665*k ≤ 1054*s) : 2^k ≤ 3^s := by
  have u : (2^k)^1054 ≤ ((3:Nat)^s)^1054 := by
    rw [← Nat.pow_mul, Nat.mul_comm k, ← Nat.pow_mul, Nat.mul_comm s]
    have a := Nat.pow_le_pow_right (by decide : 0 < 3) h
    rw [Nat.pow_mul 3 665 k] at a
    rw [Nat.pow_mul 2 1054 k]
    exact Nat.le_trans (Nat.pow_le_pow_left (Nat.le_of_lt upper_gap) k) a
  exact Nat.le_of_not_gt (fun e => Nat.not_lt_of_ge u (Nat.pow_lt_pow_left e (by decide)))

theorem narrow_gap {k s : Nat} (lo : 306*k < 485*s) (hi : 1054*s < 665*k) :
    1539 ≤ k := by
  have a : k = 1054*(485*s-306*k)+485*(665*k-1054*s) := by omega
  omega

theorem exact_surplus {k s : Nat} (hk : 0 < k) (b : k < 1539) :
    2^k ≤ 3^s ↔ 306*k < 485*s := by
  constructor
  · intro h
    exact Nat.lt_of_not_ge (fun e => Nat.not_lt_of_ge h (low_contract hk e))
  · intro h
    exact high_safe (Nat.le_of_not_gt (fun e => Nat.not_lt_of_ge (narrow_gap h e) b))

theorem alive_surplus (m k : Nat) (b : k < 1539) :
    Alive m k ↔ ∀ i, 0 < i → i ≤ k → 306*i < 485*odds m i := by
  constructor
  · intro h i hi u
    exact (exact_surplus hi (by omega)).mp (h i u)
  · intro h i u
    by_cases z : i = 0
    · subst i; exact Nat.pow_pos (by decide)
    exact (exact_surplus (by omega) (by omega)).mpr (h i (by omega) u)

theorem deficit_drop {m k : Nat} (hm : 0 < m) (hk : 0 < k) (u : k ≤ 3*m)
    (h : 485*odds m k ≤ 306*k) : afterSteps k (A m) < A m :=
  horizon_drop m k hm u (low_contract hk h)

theorem delayed_surplus {m : Nat} (h : Delayed m) (i : Nat) (hi : 0 < i) (u : i ≤ 3*m) :
    306*i < 485*odds m i :=
  Nat.lt_of_not_ge (fun e => Nat.not_lt_of_ge (h i u) (low_contract hi e))
theorem sharp_failure : 306*1539 < 485*971 ∧ (3:Nat)^971 < 2^1539 := by decide
end CRF.Pell30
#print axioms CRF.Pell30.lower_gap
#print axioms CRF.Pell30.upper_gap
#print axioms CRF.Pell30.low_contract
#print axioms CRF.Pell30.high_safe
#print axioms CRF.Pell30.narrow_gap
#print axioms CRF.Pell30.exact_surplus
#print axioms CRF.Pell30.alive_surplus
#print axioms CRF.Pell30.deficit_drop
#print axioms CRF.Pell30.delayed_surplus
#print axioms CRF.Pell30.sharp_failure
