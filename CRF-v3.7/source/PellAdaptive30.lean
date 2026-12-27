import PellBlindSpot30
namespace CRF.Pell30
set_option exponentiation.threshold 100000

theorem rational_low {a b k s : Nat} (l : 3^a < 2^b) (p : 0 < k)
    (h : b*s ≤ a*k) : 3^s < 2^k := by
  have u : (3^s)^b < ((2:Nat)^k)^b := by
    rw [← Nat.pow_mul, Nat.mul_comm s, ← Nat.pow_mul, Nat.mul_comm k]
    have t := Nat.pow_le_pow_right (by decide : 0 < 3) h
    rw [Nat.pow_mul 3 a k] at t
    rw [Nat.pow_mul 2 b k]
    exact Nat.lt_of_le_of_lt t (Nat.pow_lt_pow_left l (Nat.ne_of_gt p))
  exact Nat.lt_of_not_ge (fun e => Nat.not_lt_of_ge (Nat.pow_le_pow_left e b) u)

theorem rational_high {c d k s : Nat} (l : 2^d ≤ 3^c) (p : 0 < d)
    (h : c*k ≤ d*s) : 2^k ≤ 3^s := by
  have u : (2^k)^d ≤ ((3:Nat)^s)^d := by
    rw [← Nat.pow_mul, Nat.mul_comm k, ← Nat.pow_mul, Nat.mul_comm s]
    have t := Nat.pow_le_pow_right (by decide : 0 < 3) h
    rw [Nat.pow_mul 3 c k] at t
    rw [Nat.pow_mul 2 d k]
    exact Nat.le_trans (Nat.pow_le_pow_left l k) t
  exact Nat.le_of_not_gt (fun e => Nat.not_lt_of_ge u (Nat.pow_lt_pow_left e (Nat.ne_of_gt p)))

theorem neighbor_bound {a b c d k s : Nat} (det : b*c = a*d+1)
    (l : a*k < b*s) (u : d*s < c*k) : b+d ≤ k := by
  have x := Nat.mul_le_mul_left d (show a*k+1 ≤ b*s from l)
  have y := Nat.mul_le_mul_left b (show d*s+1 ≤ c*k from u)
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm d a,Nat.mul_left_comm d b] at x
  rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc b c,det,Nat.add_mul,Nat.one_mul,
    Nat.mul_assoc a d] at y
  omega

theorem adaptive_exact {a b c d k s : Nat} (det : b*c = a*d+1)
    (lo : 3^a < 2^b) (hi : 2^d ≤ 3^c) (pd : 0 < d)
    (p : 0 < k) (lim : k < b+d) : 2^k ≤ 3^s ↔ a*k < b*s := by
  constructor
  · exact fun h => Nat.lt_of_not_ge (fun e => Nat.not_lt_of_ge h (rational_low lo p e))
  · exact fun h => rational_high hi pd (Nat.le_of_not_gt
      (fun e => Nat.not_lt_of_ge (neighbor_bound det h e) lim))

theorem refined_low : 3^15601 < (2:Nat)^24727 := by decide
theorem refined_high : 2^50508 ≤ (3:Nat)^31867 := by decide

theorem refined_exact {k s : Nat} (p : 0 < k) (lim : k < 75235) :
    2^k ≤ 3^s ↔ 15601*k < 24727*s :=
  adaptive_exact (by decide) refined_low refined_high (by decide) p lim

theorem refined_alive {m k : Nat} (lim : k < 75235) :
    Alive m k ↔ ∀ i, 0 < i → i ≤ k → 15601*i < 24727*odds m i := by
  constructor
  · exact fun h i p t => (refined_exact p (by omega)).mp (h i t)
  · intro h i t
    by_cases z : i=0
    · subst i; exact Nat.pow_pos (by decide)
    exact (refined_exact (by omega) (by omega)).mpr (h i (by omega) t)

theorem refined_drop {m k : Nat} (hm : 0 < m) (hk : 0 < k) (u : k ≤ 3*m)
    (h : 24727*odds m k ≤ 15601*k) : afterSteps k (A m) < A m :=
  horizon_drop m k hm u (rational_low refined_low hk h)

theorem refined_boundary : 24727*47468 = 15601*75235+1 ∧
    (3:Nat)^47468 < 2^75235 := by decide
end CRF.Pell30
#print axioms CRF.Pell30.rational_low
#print axioms CRF.Pell30.rational_high
#print axioms CRF.Pell30.neighbor_bound
#print axioms CRF.Pell30.adaptive_exact
#print axioms CRF.Pell30.refined_low
#print axioms CRF.Pell30.refined_high
#print axioms CRF.Pell30.refined_exact
#print axioms CRF.Pell30.refined_alive
#print axioms CRF.Pell30.refined_drop
#print axioms CRF.Pell30.refined_boundary

namespace CRF.Pell30
theorem refined_witness (b : Nat) :
    ∃ m, b ≤ m ∧ Alive m 75234 ∧ 24727*odds m 75235 = 15601*75235+1 ∧
      3^(odds m 75235) < 2^75235 ∧ afterSteps 75235 (A m) < A m := by
  obtain ⟨m,l,_,_,h,_⟩ := one_per_parity (frontWord 47468) (by decide) 75235
    (by decide) (by intro i _; unfold frontWord; split <;> decide) (b+25079) 0 (by decide)
  have e : odds m 75235 = 47468 := by
    rw [front_count h _ (by decide)]
    decide
  have t : 3^(odds m 75235) < 2^75235 := by rw [e]; exact refined_boundary.2
  refine ⟨m,by omega,(refined_alive (by decide)).mpr ?_,?_,t,
    horizon_drop m _ (by omega) (by omega) t⟩
  · intro i p u
    rw [front_count h i (by omega)]
    omega
  · rw [e]
end CRF.Pell30
#print axioms CRF.Pell30.refined_witness
