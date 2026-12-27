import CoupledBlockDynamics29

/- CRF v2.9 Stage 4. Natural-number shortcut, as defined in Stage 1.
   Adapt the archive's binary_cylinder_affine argument to CRF.Block29.run.
   Only the general identities and the class certificate are formalized.
   The companion Python enumeration is separate computational evidence. -/
namespace CRF.Block29

def prefixOdds : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, r => r % 2 + prefixOdds k (step r)

theorem step_shift29 (r t : ℕ) :
    step (r+2*t) = step r + 3^(r%2)*t := by
  have hp : (r+2*t)%2 = r%2 := by omega
  rcases (show r%2 = 0 ∨ r%2 = 1 by omega) with e | e
  · simp only [step, hp, e, if_true, pow_zero, one_mul]
    omega
  · simp only [step, hp, e, show (1:ℕ) ≠ 0 by decide, if_false, pow_one]
    omega

theorem lift29 (k r q : ℕ) :
    run k (r+2^k*q) = run k r + 3^prefixOdds k r*q ∧
    prefixOdds k (r+2^k*q) = prefixOdds k r := by
  induction k generalizing r q with
  | zero => simp [run, prefixOdds]
  | succ k ih =>
    have e : r+2^(k+1)*q = r+2*(2^k*q) := by rw [pow_succ]; ring
    have hs : step (r+2^(k+1)*q) = step r + 2^k*(3^(r%2)*q) := by
      rw [e, step_shift29]
      ring
    have hp : (r+2^(k+1)*q)%2 = r%2 := by rw [e]; omega
    have h := ih (step r) (3^(r%2)*q)
    simp only [run, prefixOdds, hs, hp]
    constructor
    · rw [h.1, pow_add]
      ring
    · rw [h.2]

theorem prefix_lower29 (k r : ℕ) :
    3^prefixOdds k r*r ≤ 2^k*run k r := by
  induction k generalizing r with
  | zero => simp [run, prefixOdds]
  | succ k ih =>
    have h : 3^(r%2)*r ≤ 2*step r := by
      rcases (show r%2 = 0 ∨ r%2 = 1 by omega) with e | e
      · simp only [step, e, if_true, pow_zero, one_mul]
        omega
      · simp only [step, e, show (1:ℕ) ≠ 0 by decide, if_false, pow_one]
        omega
    rw [prefixOdds, pow_add, pow_succ, run]
    calc
      _ = 3^prefixOdds k (step r)*(3^(r%2)*r) := by ring
      _ ≤ 3^prefixOdds k (step r)*(2*step r) := Nat.mul_le_mul_left _ h
      _ = 2*(3^prefixOdds k (step r)*step r) := by ring
      _ ≤ 2*(2^k*run k (step r)) := Nat.mul_le_mul_left 2 (ih (step r))
      _ = _ := by ring

theorem drop_forces_contraction29 (k r : ℕ) (h : run k r < r) :
    3^prefixOdds k r < 2^k := by
  by_contra! he
  have l := Nat.mul_le_mul_right r he
  have t := Nat.mul_lt_mul_of_pos_left h (show 0 < (2:ℕ)^k by positivity)
  have b := prefix_lower29 k r
  omega

theorem class_drop_iff29 (k r : ℕ) :
    (∀ q : ℕ, run k (r+2^k*q) < r+2^k*q) ↔ run k r < r := by
  constructor
  · intro h
    simpa using h 0
  · intro h q
    rw [(lift29 k r q).1]
    have le := Nat.mul_le_mul_right q (drop_forces_contraction29 k r h).le
    omega

theorem prefix_prune29 (j k r : ℕ) (hj : j ≤ k) (h : run j r < r)
    (q : ℕ) : run j (r+2^k*q) < r+2^k*q := by
  have e : 2^k*q = 2^j*(2^(k-j)*q) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hj]
  rw [e]
  exact (class_drop_iff29 j r).mpr h _

theorem class11_exact29 (q : ℕ) : run 5 (32*q+11) = 27*q+10 := by
  have e := (lift29 5 11 q).1
  rw [show run 5 11 = 10 by decide, show prefixOdds 5 11 = 3 by decide] at e
  rw [show 32*q+11 = 11+2^5*q by ring, e]
  ring

theorem class11_margin29 (q : ℕ) :
    run 5 (32*q+11) + (5*q+1) = 32*q+11 := by
  rw [class11_exact29]
  ring

#print axioms step_shift29
#print axioms lift29
#print axioms prefix_lower29
#print axioms drop_forces_contraction29
#print axioms class_drop_iff29
#print axioms prefix_prune29
#print axioms class11_exact29
#print axioms class11_margin29
end CRF.Block29
