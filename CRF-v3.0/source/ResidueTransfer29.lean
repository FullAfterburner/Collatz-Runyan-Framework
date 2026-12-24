import Transfer232

/- Stage 13. Exact transport of the existing CRF certificate along 2-adic
   cylinders, and reusable finite descent-screen combinators. Neither an
   unbounded first crossing nor global Collatz convergence is asserted. -/
namespace CRF.Block29

theorem prefix_lift_le29 (j k r q : ℕ) (hj : j ≤ k) :
    prefixOdds j (r + 2^k*q) = prefixOdds j r := by
  have e : 2^k*q = 2^j*(2^(k-j)*q) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hj]
  rw [e, (lift29 j r (2^(k-j)*q)).2]

theorem first_cross_lift_iff29 (k r q : ℕ) :
    FirstCross29 (r + 2^k*q) k ↔ FirstCross29 r k := by
  unfold FirstCross29
  rw [(lift29 k r q).2]
  constructor
  · rintro ⟨hc, prior⟩
    refine ⟨hc, fun j hj => ?_⟩
    have h := prior j hj
    rwa [prefix_lift_le29 j k r q hj.le] at h
  · rintro ⟨hc, prior⟩
    refine ⟨hc, fun j hj => ?_⟩
    rw [prefix_lift_le29 j k r q hj.le]
    exact prior j hj

theorem credit_lift_iff29 (j r q w : ℕ) :
    Credit29 (r+2^j*q) j w ↔ Credit29 r j w := by
  unfold Credit29
  rw [(lift29 j r q).1, (lift29 j r q).2]
  simp only [Nat.mul_add]
  have e : 2^j*(3^prefixOdds j r*q) =
      3^prefixOdds j r*(2^j*q) := by ring
  rw [e]
  omega

theorem pass_lift29 {r k j q : ℕ} (hj : j ≤ k)
    (p : Pass29 r k j) : Pass29 (r+2^k*q) k j := by
  obtain ⟨w, credit, budget⟩ := p
  refine ⟨w, ?_, ?_⟩
  · have e : 2^k*q = 2^j*(2^(k-j)*q) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hj]
    rw [e]
    exact (credit_lift_iff29 j r (2^(k-j)*q) w).mpr credit
  · rw [(lift29 k r q).2, prefix_lift_le29 j k r q hj]
    have inc := Nat.mul_le_mul_left (2^k-3^prefixOdds k r)
      (show r ≤ r+2^k*q by omega)
    omega

theorem failed_lift_base29 {r k j q : ℕ} (hj : j ≤ k)
    (bad : ¬ Pass29 (r+2^k*q) k j) : ¬ Pass29 r k j := by
  intro p
  exact bad (pass_lift29 hj p)

theorem crossing_last_even29 {n k : ℕ} (h : FirstCross29 n (k+1)) :
    run k n % 2 = 0 := by
  have prior := h.2 k (by omega)
  have small := h.1
  rcases (show run k n % 2 = 0 ∨ run k n % 2 = 1 by omega) with e | e
  · exact e
  · rw [odds_end29, e, pow_succ, pow_succ] at small
    omega

theorem crossing_depth29 {n k : ℕ} (h : FirstCross29 n k) :
    k = Nat.log2 (3^prefixOdds k n)+1 := by
  cases k with
  | zero =>
    simp [FirstCross29, prefixOdds] at h
  | succ k =>
    have ev := crossing_last_even29 h
    have count : prefixOdds (k+1) n = prefixOdds k n := by
      rw [odds_end29, ev, Nat.add_zero]
    have low : (2:ℕ)^k ≤ 3^prefixOdds (k+1) n := by
      rw [count]
      exact h.2 k (by omega)
    have nz : (3:ℕ)^prefixOdds (k+1) n ≠ 0 := by positivity
    have lb := (Nat.le_log2 nz).2 low
    have ub : ¬ k+1 ≤ Nat.log2 (3^prefixOdds (k+1) n) := by
      intro ge
      exact (not_lt_of_ge ((Nat.le_log2 nz).1 ge)) h.1
    omega

-- Every n>=2 belongs to a cylinder with a least representative >=2.
-- The two residues 0,1 must be shifted by one modulus, not discarded.
theorem cover_representatives29 {J D : ℕ} :
    Covers29 J D ↔
    ∀ n k : ℕ, 2 ≤ n → n ≤ 2^k+1 → k ≤ D →
      FirstCross29 n k → Pass29 n k (min J k) := by
  constructor
  · intro cover n k hn _ hk cross
    exact cover n k hn hk cross
  · intro test n k hn hk cross
    let r := 2 + (n-2) % 2^k
    let q := (n-2) / 2^k
    have rem : (n-2) % 2^k < 2^k := Nat.mod_lt _ (by positivity)
    have lo : 2 ≤ r := Nat.le_add_right _ _
    have hi : r ≤ 2^k+1 := by
      unfold r
      omega
    have eq : r+2^k*q = n := by
      unfold r q
      rw [Nat.add_assoc, Nat.mod_add_div, Nat.add_sub_of_le hn]
    have hc : FirstCross29 (r+2^k*q) k := by rwa [eq]
    have base := (first_cross_lift_iff29 k r q).mp hc
    have p := test r k lo hi hk base
    have lift := pass_lift29 (q := q) (min_le_right J k) p
    rwa [eq] at lift

-- A screen covers only starting values 2 <= n <= B in one residue class.
def ScreenClass29 (B L w r : ℕ) : Prop :=
  ∀ q : ℕ, 2 ≤ r+2^w*q → r+2^w*q ≤ B →
    ∃ j : ℕ, j ≤ L ∧ run j (r+2^w*q) < r+2^w*q

theorem screen_branch29 {B L w r : ℕ}
    (left : ScreenClass29 B L (w+1) r)
    (right : ScreenClass29 B L (w+1) (r+2^w)) :
    ScreenClass29 B L w r := by
  intro q hn hb
  rcases (show q%2=0 ∨ q%2=1 by omega) with e | e
  · have hq : q=2*(q/2) := by omega
    have eq : r+2^w*q = r+2^(w+1)*(q/2) := by
      calc
        _ = r+2^w*(2*(q/2)) := congrArg (fun t => r+2^w*t) hq
        _ = _ := by rw [pow_succ]; ring
    rw [eq] at hn hb ⊢
    exact left (q/2) hn hb
  · have hq : q=2*(q/2)+1 := by omega
    have eq : r+2^w*q = (r+2^w)+2^(w+1)*(q/2) := by
      calc
        _ = r+2^w*(2*(q/2)+1) := congrArg (fun t => r+2^w*t) hq
        _ = _ := by rw [pow_succ]; ring
    rw [eq] at hn hb ⊢
    exact right (q/2) hn hb

theorem screen_prune29 {B L w r j : ℕ} (hj : j ≤ w)
    (hL : j ≤ L) (hd : run j r < r) : ScreenClass29 B L w r := by
  intro q _ _
  exact ⟨j, hL, prefix_prune29 j w r hj hd q⟩

theorem screen_shift29 {B L w r j : ℕ} (hr : r < 2) (hj : j ≤ w)
    (hL : j ≤ L) (hd : run j (r+2^w) < r+2^w) :
    ScreenClass29 B L w r := by
  intro q hn _
  have qp : 0 < q := by
    by_contra! no
    have z : q=0 := by omega
    rw [z, mul_zero, add_zero] at hn
    omega
  have eq : r+2^w*q = (r+2^w)+2^w*(q-1) := by
    calc
      _ = r+2^w*(1+(q-1)) := congrArg (fun t => r+2^w*t) (by omega)
      _ = _ := by ring
  refine ⟨j,hL,?_⟩
  rw [eq]
  exact prefix_prune29 j w (r+2^w) hj hd (q-1)

theorem screen_single29 {B L w r j : ℕ}
    (outside : B < r+2^w) (hL : j ≤ L) (hd : run j r < r) :
    ScreenClass29 B L w r := by
  intro q _ hb
  have z : q=0 := by
    by_contra! no
    have t := Nat.mul_le_mul_left (2^w) (show 1≤q by omega)
    rw [mul_one] at t
    omega
  subst q
  refine ⟨j,hL,?_⟩
  simpa only [mul_zero, add_zero] using hd

theorem screen_empty29 {B L w r : ℕ} (outside : B < r) :
    ScreenClass29 B L w r := by
  intro q _ hb
  omega

#print axioms prefix_lift_le29
#print axioms first_cross_lift_iff29
#print axioms credit_lift_iff29
#print axioms pass_lift29
#print axioms failed_lift_base29
#print axioms crossing_last_even29
#print axioms crossing_depth29
#print axioms cover_representatives29
#print axioms screen_branch29
#print axioms screen_prune29
#print axioms screen_shift29
#print axioms screen_single29
#print axioms screen_empty29
end CRF.Block29
