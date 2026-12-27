import CrossingWitnesses29

/- Stage 8. The certificate is specific to the Stage 7 envelope.
   No assertion that every positive starting value has a crossing. -/
namespace CRF.Block29

def Pass29 (n k j : ℕ) : Prop :=
  ∃ w : ℕ, Credit29 n j w ∧
    envelope29 (prefixOdds k n) <
    (2^k - 3^prefixOdds k n)*n + 3^(prefixOdds k n - prefixOdds j n)*w

theorem pass_mono29 {n k i j : ℕ} (h : FirstCross29 n k)
    (ij : i ≤ j) (jk : j ≤ k) (hi : Pass29 n k i) : Pass29 n k j := by
  obtain ⟨w, cw, budget⟩ := hi
  obtain ⟨_, a, cj⟩ := propagate29 cw j ij (fun t ht => h.2 t (by omega))
  have b := (propagate29 cj k jk h.2).2.1
  refine ⟨_, cj, ?_⟩
  have ex : prefixOdds k n - prefixOdds j n + (prefixOdds j n - prefixOdds i n)
      = prefixOdds k n - prefixOdds i n := by omega
  rw [← Nat.mul_assoc, ← pow_add, ex]
  exact budget

theorem pass_same_step29 {n k : ℕ} (h : FirstCross29 n k) :
    Pass29 n k k ↔ run k n < n := by
  constructor
  · rintro ⟨w, hw, budget⟩
    exact refined_descent29 h le_rfl hw budget
  · intro hd
    have he := prefix_envelope29 k n h.2
    have lower := Nat.mul_le_mul_right n h.1.le
    have gap := Nat.mul_lt_mul_of_pos_left hd (show 0 < (2:ℕ)^k by positivity)
    refine ⟨3^prefixOdds k n*n + envelope29 (prefixOdds k n) - 2^k*run k n, ?_, ?_⟩
    · unfold Credit29
      omega
    · rw [Nat.sub_self, pow_zero, one_mul, Nat.sub_mul]
      omega

set_option maxHeartbeats 8000000 in
theorem boundary47_29 : ¬ Pass29 47 54 38 ∧ Pass29 47 54 39 := by
  have t0 : CheckedPrefix29 47 0 47 0 := by
    constructor
    · rfl
    · rfl
    · intro i hi
      omega
  have t1 : CheckedPrefix29 47 1 71 1 := extendChecked29 t0 71 1 (by decide) (by decide) (by decide)
  have t2 : CheckedPrefix29 47 2 107 2 := extendChecked29 t1 107 2 (by decide) (by decide) (by decide)
  have t3 : CheckedPrefix29 47 3 161 3 := extendChecked29 t2 161 3 (by decide) (by decide) (by decide)
  have t4 : CheckedPrefix29 47 4 242 4 := extendChecked29 t3 242 4 (by decide) (by decide) (by decide)
  have t5 : CheckedPrefix29 47 5 121 4 := extendChecked29 t4 121 4 (by decide) (by decide) (by decide)
  have t6 : CheckedPrefix29 47 6 182 5 := extendChecked29 t5 182 5 (by decide) (by decide) (by decide)
  have t7 : CheckedPrefix29 47 7 91 5 := extendChecked29 t6 91 5 (by decide) (by decide) (by decide)
  have t8 : CheckedPrefix29 47 8 137 6 := extendChecked29 t7 137 6 (by decide) (by decide) (by decide)
  have t9 : CheckedPrefix29 47 9 206 7 := extendChecked29 t8 206 7 (by decide) (by decide) (by decide)
  have t10 : CheckedPrefix29 47 10 103 7 := extendChecked29 t9 103 7 (by decide) (by decide) (by decide)
  have t11 : CheckedPrefix29 47 11 155 8 := extendChecked29 t10 155 8 (by decide) (by decide) (by decide)
  have t12 : CheckedPrefix29 47 12 233 9 := extendChecked29 t11 233 9 (by decide) (by decide) (by decide)
  have t13 : CheckedPrefix29 47 13 350 10 := extendChecked29 t12 350 10 (by decide) (by decide) (by decide)
  have t14 : CheckedPrefix29 47 14 175 10 := extendChecked29 t13 175 10 (by decide) (by decide) (by decide)
  have t15 : CheckedPrefix29 47 15 263 11 := extendChecked29 t14 263 11 (by decide) (by decide) (by decide)
  have t16 : CheckedPrefix29 47 16 395 12 := extendChecked29 t15 395 12 (by decide) (by decide) (by decide)
  have t17 : CheckedPrefix29 47 17 593 13 := extendChecked29 t16 593 13 (by decide) (by decide) (by decide)
  have t18 : CheckedPrefix29 47 18 890 14 := extendChecked29 t17 890 14 (by decide) (by decide) (by decide)
  have t19 : CheckedPrefix29 47 19 445 14 := extendChecked29 t18 445 14 (by decide) (by decide) (by decide)
  have t20 : CheckedPrefix29 47 20 668 15 := extendChecked29 t19 668 15 (by decide) (by decide) (by decide)
  have t21 : CheckedPrefix29 47 21 334 15 := extendChecked29 t20 334 15 (by decide) (by decide) (by decide)
  have t22 : CheckedPrefix29 47 22 167 15 := extendChecked29 t21 167 15 (by decide) (by decide) (by decide)
  have t23 : CheckedPrefix29 47 23 251 16 := extendChecked29 t22 251 16 (by decide) (by decide) (by decide)
  have t24 : CheckedPrefix29 47 24 377 17 := extendChecked29 t23 377 17 (by decide) (by decide) (by decide)
  have t25 : CheckedPrefix29 47 25 566 18 := extendChecked29 t24 566 18 (by decide) (by decide) (by decide)
  have t26 : CheckedPrefix29 47 26 283 18 := extendChecked29 t25 283 18 (by decide) (by decide) (by decide)
  have t27 : CheckedPrefix29 47 27 425 19 := extendChecked29 t26 425 19 (by decide) (by decide) (by decide)
  have t28 : CheckedPrefix29 47 28 638 20 := extendChecked29 t27 638 20 (by decide) (by decide) (by decide)
  have t29 : CheckedPrefix29 47 29 319 20 := extendChecked29 t28 319 20 (by decide) (by decide) (by decide)
  have t30 : CheckedPrefix29 47 30 479 21 := extendChecked29 t29 479 21 (by decide) (by decide) (by decide)
  have t31 : CheckedPrefix29 47 31 719 22 := extendChecked29 t30 719 22 (by decide) (by decide) (by decide)
  have t32 : CheckedPrefix29 47 32 1079 23 := extendChecked29 t31 1079 23 (by decide) (by decide) (by decide)
  have t33 : CheckedPrefix29 47 33 1619 24 := extendChecked29 t32 1619 24 (by decide) (by decide) (by decide)
  have t34 : CheckedPrefix29 47 34 2429 25 := extendChecked29 t33 2429 25 (by decide) (by decide) (by decide)
  have t35 : CheckedPrefix29 47 35 3644 26 := extendChecked29 t34 3644 26 (by decide) (by decide) (by decide)
  have t36 : CheckedPrefix29 47 36 1822 26 := extendChecked29 t35 1822 26 (by decide) (by decide) (by decide)
  have t37 : CheckedPrefix29 47 37 911 26 := extendChecked29 t36 911 26 (by decide) (by decide) (by decide)
  have t38 : CheckedPrefix29 47 38 1367 27 := extendChecked29 t37 1367 27 (by decide) (by decide) (by decide)
  have t39 : CheckedPrefix29 47 39 2051 28 := extendChecked29 t38 2051 28 (by decide) (by decide) (by decide)
  have t40 : CheckedPrefix29 47 40 3077 29 := extendChecked29 t39 3077 29 (by decide) (by decide) (by decide)
  have t41 : CheckedPrefix29 47 41 4616 30 := extendChecked29 t40 4616 30 (by decide) (by decide) (by decide)
  have t42 : CheckedPrefix29 47 42 2308 30 := extendChecked29 t41 2308 30 (by decide) (by decide) (by decide)
  have t43 : CheckedPrefix29 47 43 1154 30 := extendChecked29 t42 1154 30 (by decide) (by decide) (by decide)
  have t44 : CheckedPrefix29 47 44 577 30 := extendChecked29 t43 577 30 (by decide) (by decide) (by decide)
  have t45 : CheckedPrefix29 47 45 866 31 := extendChecked29 t44 866 31 (by decide) (by decide) (by decide)
  have t46 : CheckedPrefix29 47 46 433 31 := extendChecked29 t45 433 31 (by decide) (by decide) (by decide)
  have t47 : CheckedPrefix29 47 47 650 32 := extendChecked29 t46 650 32 (by decide) (by decide) (by decide)
  have t48 : CheckedPrefix29 47 48 325 32 := extendChecked29 t47 325 32 (by decide) (by decide) (by decide)
  have t49 : CheckedPrefix29 47 49 488 33 := extendChecked29 t48 488 33 (by decide) (by decide) (by decide)
  have t50 : CheckedPrefix29 47 50 244 33 := extendChecked29 t49 244 33 (by decide) (by decide) (by decide)
  have t51 : CheckedPrefix29 47 51 122 33 := extendChecked29 t50 122 33 (by decide) (by decide) (by decide)
  have t52 : CheckedPrefix29 47 52 61 33 := extendChecked29 t51 61 33 (by decide) (by decide) (by decide)
  have t53 : CheckedPrefix29 47 53 92 34 := extendChecked29 t52 92 34 (by decide) (by decide) (by decide)
  have t54 : CheckedPrefix29 47 54 46 34 := extendChecked29 t53 46 34 (by decide) (by decide) (by decide)
  obtain ⟨ev13, ev25, ev28, ev34, ev37⟩ := recordedEnvelope29
  have advance : ∀ i d v w : ℕ, envelope29 i = v →
      (2:ℕ)^d ≤ 3^i → (3:ℕ)^i < 2^(d+1) →
      3*v + 2^d = w → envelope29 (i+1) = w := by
    intro i d v w hv lo hi hw
    have nz : (3:ℕ)^i ≠ 0 := by positivity
    have lb : d ≤ Nat.log2 (3^i) := (Nat.le_log2 nz).2 lo
    have ub : ¬ d+1 ≤ Nat.log2 (3^i) := by
      intro bad
      exact (not_lt_of_ge ((Nat.le_log2 nz).1 bad)) hi
    have eq : Nat.log2 (3^i) = d := by omega
    rw [envelope29, hv, eq]
    exact hw
  have ev26 : envelope29 26 = 16279421764493 :=
    advance 25 39 5243221983535 16279421764493 ev25 (by decide) (by decide) (by decide)
  have ev27 : envelope29 27 = 51037288549031 :=
    advance 26 41 16279421764493 51037288549031 ev26 (by decide) (by decide) (by decide)
  constructor
  · rintro ⟨w, hw, budget⟩
    unfold Credit29 at hw
    rw [t38.count, t38.endpoint, ev27] at hw
    rw [t54.count, t38.count, ev34] at budget
    norm_num at hw budget
    omega
  · refine ⟨105169983257076, ?_, ?_⟩
    · unfold Credit29
      rw [t39.count, t39.endpoint, ev28]
      decide
    · rw [t54.count, t39.count, ev34]
      decide

theorem threshold47_29 (J : ℕ) :
    Pass29 47 54 (min J 54) ↔ 39 ≤ J := by
  have h := witness47_29.1
  constructor
  · intro good
    by_contra! small
    exact boundary47_29.1 (pass_mono29 h (le_trans (min_le_left J 54) (by omega)) (by decide) good)
  · intro large
    exact pass_mono29 h (le_min large (by decide)) (min_le_right J 54) boundary47_29.2

#print axioms pass_mono29
#print axioms pass_same_step29
#print axioms boundary47_29
#print axioms threshold47_29
end CRF.Block29
