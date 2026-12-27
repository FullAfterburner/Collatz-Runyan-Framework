import Uniform64

/- Stage 10. A general reduction for the existing Stage 7 test.
   No numerical Python claim is imported as an axiom. -/
namespace CRF.Block29

def Covers29 (J D : ℕ) : Prop :=
  ∀ n k : ℕ, 2 ≤ n → k ≤ D → FirstCross29 n k → Pass29 n k (min J k)

theorem coarse_envelope29 (s : ℕ) :
    3 * envelope29 s ≤ s * 3^s := by
  induction s with
  | zero => simp [envelope29]
  | succ s ih =>
    have wt : (2:ℕ)^Nat.log2 (3^s) ≤ 3^s :=
      (Nat.le_log2 (by positivity : (3:ℕ)^s ≠ 0)).1 le_rfl
    rw [envelope29, pow_succ]
    calc
      _ = 3*(3*envelope29 s + 2^Nat.log2 (3^s)) := rfl
      _ ≤ 3*(s*3^s + 3^s) := Nat.mul_le_mul_left 3 (Nat.add_le_add ih wt)
      _ = _ := by ring

theorem zero_lifts29 {n k J : ℕ} (h : FirstCross29 n k)
    (b : envelope29 (prefixOdds k n) < (2^k-3^prefixOdds k n)*n) :
    Pass29 n k (min J k) := by
  apply pass_mono29 h (Nat.zero_le _) (min_le_right J k)
  refine ⟨0, ?_, ?_⟩
  · simp [Credit29, run, prefixOdds, envelope29]
  · simpa only [mul_zero, add_zero] using b

theorem failed_budget29 {n k J : ℕ} (h : FirstCross29 n k)
    (bad : ¬ Pass29 n k (min J k)) :
    (2^k-3^prefixOdds k n)*n ≤ envelope29 (prefixOdds k n) := by
  by_contra! b
  exact bad (zero_lifts29 h b)

theorem failed_gap29 {n k J : ℕ} (h : FirstCross29 n k)
    (bad : ¬ Pass29 n k (min J k)) :
    3*((2^k-3^prefixOdds k n)*n) ≤ prefixOdds k n * 3^prefixOdds k n := by
  exact le_trans (Nat.mul_le_mul_left 3 (failed_budget29 h bad))
    (coarse_envelope29 _)

-- A later failure must start below the cap and survive the earlier depth.
theorem transfer29 {J L D B : ℕ} (early : Covers29 J L)
    (cap : ∀ s k : ℕ, L < k → k ≤ D → 3^s < (2:ℕ)^k →
      envelope29 s < (2^k-3^s)*(B+1))
    (drop : ∀ n : ℕ, 2 ≤ n → n ≤ B → ∃ j : ℕ, j ≤ L ∧ run j n < n) :
    Covers29 J D := by
  intro n k hn hk cross
  by_cases small : k ≤ L
  · exact early n k hn small cross
  by_cases hb : n ≤ B
  · obtain ⟨j, hj, hd⟩ := drop n hn hb
    exact False.elim ((not_lt_of_ge (no_earlier_drop29 cross j (by omega))) hd)
  apply zero_lifts29 cross
  exact lt_of_lt_of_le (cap _ k (by omega) hk cross.1)
    (Nat.mul_le_mul_left _ (by omega : B+1 ≤ n))

theorem transfer_coarse29 {J L D B : ℕ} (early : Covers29 J L)
    (cap : ∀ s k : ℕ, L < k → k ≤ D → 3^s < (2:ℕ)^k →
      s*3^s < 3*((2^k-3^s)*(B+1)))
    (drop : ∀ n : ℕ, 2 ≤ n → n ≤ B → ∃ j : ℕ, j ≤ L ∧ run j n < n) :
    Covers29 J D := by
  refine transfer29 early ?_ drop
  intro s k lo hi hc
  have h := cap s k lo hi hc
  have e := coarse_envelope29 s
  omega

theorem threshold_from_cover29 {D : ℕ} (hd : 54 ≤ D)
    (cover : Covers29 39 D) (J : ℕ) : Covers29 J D ↔ 39 ≤ J := by
  constructor
  · intro a
    exact (threshold47_29 J).mp (a 47 54 (by decide) hd witness47_29.1)
  · intro big n k hn hk h
    have le : min 39 k ≤ min J k :=
      le_min (le_trans (min_le_left _ _) big) (min_le_right _ _)
    exact pass_mono29 h le (min_le_right _ _) (cover n k hn hk h)

-- A prospective failure beyond the checked depth must obey both restrictions.
theorem beyond64_29 {n k : ℕ} (hn : 2 ≤ n) (h : FirstCross29 n k)
    (bad : ¬ Pass29 n k (min 39 k)) :
    64 < k ∧ (∀ j : ℕ, j ≤ 64 → n ≤ run j n) ∧
    3*((2^k-3^prefixOdds k n)*n) ≤ prefixOdds k n * 3^prefixOdds k n := by
  have late : 64 < k := by
    by_contra! small
    exact bad (pass39_through64_29 n k hn small h)
  exact ⟨late, fun j hj => no_earlier_drop29 h j (by omega), failed_gap29 h bad⟩

#print axioms coarse_envelope29
#print axioms zero_lifts29
#print axioms failed_budget29
#print axioms failed_gap29
#print axioms transfer29
#print axioms transfer_coarse29
#print axioms threshold_from_cover29
#print axioms beyond64_29
end CRF.Block29
