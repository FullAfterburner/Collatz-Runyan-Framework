import CrossingEnvelope29

/- Stage 6B. Fixed finite target. Uses kernel reduction via decide.
   No native_decide, external CSV, or assumptions about injectivity. -/
namespace CRF.Block29

theorem cap_from_power29 (s k d : ℕ) (hc : 3^s < (2:ℕ)^k)
    (lo : (2:ℕ)^(d-1) ≤ 3^s)
    (bound : envelope29 s < (2^d-3^s)*25) :
    envelope29 s < (2^k-3^s)*25 := by
  have hd : d ≤ k := by
    by_contra! h
    have e : (2:ℕ)^k ≤ 2^(d-1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have t : (2:ℕ)^d ≤ 2^k := Nat.pow_le_pow_right (by decide) hd
  omega

set_option maxHeartbeats 4000000 in
theorem cap26_29 (s k : ℕ) (hk : k ≤ 26) (hc : 3^s < (2:ℕ)^k) :
    envelope29 s < (2^k-3^s)*25 := by
  have hs : s ≤ 16 := by
    by_contra! gt
    have e : (3:ℕ)^17 ≤ 3^s := Nat.pow_le_pow_right (by decide) gt
    have f : (2:ℕ)^k ≤ 2^26 := Nat.pow_le_pow_right (by decide) hk
    have g : (2:ℕ)^26 < 3^17 := by decide
    omega
  -- Prove each logarithm by bracketing its argument between powers of two.
  -- Only closed, log-free natural arithmetic is left to decide.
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
  have ev0 : envelope29 0 = 0 := by rw [envelope29]
  have ev1 : envelope29 1 = 1 :=
    advance 0 0 0 1 ev0 (by decide) (by decide) (by decide)
  have ev2 : envelope29 2 = 5 :=
    advance 1 1 1 5 ev1 (by decide) (by decide) (by decide)
  have ev3 : envelope29 3 = 23 :=
    advance 2 3 5 23 ev2 (by decide) (by decide) (by decide)
  have ev4 : envelope29 4 = 85 :=
    advance 3 4 23 85 ev3 (by decide) (by decide) (by decide)
  have ev5 : envelope29 5 = 319 :=
    advance 4 6 85 319 ev4 (by decide) (by decide) (by decide)
  have ev6 : envelope29 6 = 1085 :=
    advance 5 7 319 1085 ev5 (by decide) (by decide) (by decide)
  have ev7 : envelope29 7 = 3767 :=
    advance 6 9 1085 3767 ev6 (by decide) (by decide) (by decide)
  have ev8 : envelope29 8 = 13349 :=
    advance 7 11 3767 13349 ev7 (by decide) (by decide) (by decide)
  have ev9 : envelope29 9 = 44143 :=
    advance 8 12 13349 44143 ev8 (by decide) (by decide) (by decide)
  have ev10 : envelope29 10 = 148813 :=
    advance 9 14 44143 148813 ev9 (by decide) (by decide) (by decide)
  have ev11 : envelope29 11 = 479207 :=
    advance 10 15 148813 479207 ev10 (by decide) (by decide) (by decide)
  have ev12 : envelope29 12 = 1568693 :=
    advance 11 17 479207 1568693 ev11 (by decide) (by decide) (by decide)
  have ev13 : envelope29 13 = 5230367 :=
    advance 12 19 1568693 5230367 ev12 (by decide) (by decide) (by decide)
  have ev14 : envelope29 14 = 16739677 :=
    advance 13 20 5230367 16739677 ev13 (by decide) (by decide) (by decide)
  have ev15 : envelope29 15 = 54413335 :=
    advance 14 22 16739677 54413335 ev14 (by decide) (by decide) (by decide)
  have ev16 : envelope29 16 = 171628613 :=
    advance 15 23 54413335 171628613 ev15 (by decide) (by decide) (by decide)
  interval_cases s
  · exact cap_from_power29 0 k 1 hc (by decide) (by rw [ev0]; decide)
  · exact cap_from_power29 1 k 2 hc (by decide) (by rw [ev1]; decide)
  · exact cap_from_power29 2 k 4 hc (by decide) (by rw [ev2]; decide)
  · exact cap_from_power29 3 k 5 hc (by decide) (by rw [ev3]; decide)
  · exact cap_from_power29 4 k 7 hc (by decide) (by rw [ev4]; decide)
  · exact cap_from_power29 5 k 8 hc (by decide) (by rw [ev5]; decide)
  · exact cap_from_power29 6 k 10 hc (by decide) (by rw [ev6]; decide)
  · exact cap_from_power29 7 k 12 hc (by decide) (by rw [ev7]; decide)
  · exact cap_from_power29 8 k 13 hc (by decide) (by rw [ev8]; decide)
  · exact cap_from_power29 9 k 15 hc (by decide) (by rw [ev9]; decide)
  · exact cap_from_power29 10 k 16 hc (by decide) (by rw [ev10]; decide)
  · exact cap_from_power29 11 k 18 hc (by decide) (by rw [ev11]; decide)
  · exact cap_from_power29 12 k 20 hc (by decide) (by rw [ev12]; decide)
  · exact cap_from_power29 13 k 21 hc (by decide) (by rw [ev13]; decide)
  · exact cap_from_power29 14 k 23 hc (by decide) (by rw [ev14]; decide)
  · exact cap_from_power29 15 k 24 hc (by decide) (by rw [ev15]; decide)
  · exact cap_from_power29 16 k 26 hc (by decide) (by rw [ev16]; decide)

theorem drop_witness29 (r k d : ℕ) (h : FirstCross29 r k)
    (hit : run d r < r)
    (pre : ∀ j : ℕ, j < d → 2^j ≤ 3^prefixOdds j r) : run k r < r := by
  rcases lt_trichotomy k d with lt | eq | gt
  · exact False.elim ((not_lt_of_ge (pre k lt)) h.1)
  · rw [eq]
    exact hit
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h d gt)) hit)

set_option maxHeartbeats 4000000 in
theorem small24_29 (r k : ℕ) (lo : 2 ≤ r) (hi : r ≤ 24)
    (h : FirstCross29 r k) : run k r < r := by
  interval_cases r
  · apply drop_witness29 2 k 1 h (by decide)
    intro j hj
    interval_cases j
    decide
  · apply drop_witness29 3 k 4 h (by decide)
    intro j hj
    interval_cases j <;> decide
  · apply drop_witness29 4 k 1 h (by decide)
    intro j hj
    interval_cases j
    decide
  · apply drop_witness29 5 k 2 h (by decide)
    intro j hj
    interval_cases j <;> decide
  · apply drop_witness29 6 k 1 h (by decide)
    intro j hj
    interval_cases j
    decide
  · apply drop_witness29 7 k 7 h (by decide)
    intro j hj
    interval_cases j <;> decide
  · apply drop_witness29 8 k 1 h (by decide)
    intro j hj
    interval_cases j
    decide
  · apply drop_witness29 9 k 2 h (by decide)
    intro j hj
    interval_cases j <;> decide
  · apply drop_witness29 10 k 1 h (by decide)
    intro j hj
    interval_cases j
    decide
  · apply drop_witness29 11 k 5 h (by decide)
    intro j hj
    interval_cases j <;> decide
  · apply drop_witness29 12 k 1 h (by decide)
    intro j hj
    interval_cases j
    decide
  · apply drop_witness29 13 k 2 h (by decide)
    intro j hj
    interval_cases j <;> decide
  · apply drop_witness29 14 k 1 h (by decide)
    intro j hj
    interval_cases j
    decide
  · apply drop_witness29 15 k 7 h (by decide)
    intro j hj
    interval_cases j <;> decide
  · apply drop_witness29 16 k 1 h (by decide)
    intro j hj
    interval_cases j
    decide
  · apply drop_witness29 17 k 2 h (by decide)
    intro j hj
    interval_cases j <;> decide
  · apply drop_witness29 18 k 1 h (by decide)
    intro j hj
    interval_cases j
    decide
  · apply drop_witness29 19 k 4 h (by decide)
    intro j hj
    interval_cases j <;> decide
  · apply drop_witness29 20 k 1 h (by decide)
    intro j hj
    interval_cases j
    decide
  · apply drop_witness29 21 k 2 h (by decide)
    intro j hj
    interval_cases j <;> decide
  · apply drop_witness29 22 k 1 h (by decide)
    intro j hj
    interval_cases j
    decide
  · apply drop_witness29 23 k 5 h (by decide)
    intro j hj
    interval_cases j <;> decide
  · apply drop_witness29 24 k 1 h (by decide)
    intro j hj
    interval_cases j
    decide

theorem first_cross_through26_29 (n k : ℕ) (hn : 2 ≤ n)
    (hk : k ≤ 26) (h : FirstCross29 n k) : run k n < n := by
  exact finite_reduction29 (B := 24) hn h (prefix_envelope29 k n h.2)
    (cap26_29 _ k hk h.1) (fun r lo hi hr => small24_29 r k lo hi hr)

#print axioms cap_from_power29
#print axioms cap26_29
#print axioms drop_witness29
#print axioms small24_29
#print axioms first_cross_through26_29
end CRF.Block29
