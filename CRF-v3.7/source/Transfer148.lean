import Screen867
namespace CRF.Block29
set_option maxHeartbeats 20000000
set_option maxRecDepth 4096

theorem cover81_29 : Covers29 39 81 := by
  intro n k hn hk h
  by_cases low : k ≤ 64
  · exact pass39_through64_29 n k hn low h
  by_cases small : n ≤ 867
  · rcases screen867_29 n hn small with eq | ⟨j, hj, hd⟩
    · subst n
      have same := cross_unique29 h trace703_29.1
      subst k
      by_contra bad
      have test := failed_gap29 h bad
      rw [trace703_29.2.1] at test
      exact (by decide : ¬ (3*(((2:ℕ)^81-3^51)*703) ≤ 51*3^51)) test
    · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h j (by omega))) hd)
  apply zero_lifts29 h
  exact lt_of_lt_of_le (cap148_29 _ k (by omega) h.1)
    (Nat.mul_le_mul_left _ (by omega : 868 ≤ n))

theorem drops867_29 (n : ℕ) (hn : 2 ≤ n) (hi : n ≤ 867) :
    ∃ j : ℕ, j ≤ 81 ∧ run j n < n := by
  rcases screen867_29 n hn hi with eq | ⟨j, hj, hd⟩
  · subst n
    refine ⟨81, le_rfl, ?_⟩
    rw [trace703_29.2.2]
    decide
  · exact ⟨j, by omega, hd⟩

theorem cover148_29 : Covers29 39 148 := by
  exact transfer29 (B := 867) cover81_29
    (fun s k _ hk hc => cap148_29 s k hk hc) drops867_29

theorem threshold54to148_29 (D J : ℕ) (lo : 54 ≤ D) (hi : D ≤ 148) :
    Covers29 J D ↔ 39 ≤ J := by
  apply threshold_from_cover29 lo
  intro n k hn hk h
  exact cover148_29 n k hn (le_trans hk hi) h

theorem first_cross_through148_29 (n k : ℕ) (hn : 2 ≤ n) (hk : k ≤ 148)
    (h : FirstCross29 n k) : run k n < n := by
  obtain ⟨w, cw, b⟩ := cover148_29 n k hn hk h
  exact refined_descent29 h (min_le_right _ _) cw b

#print axioms cover81_29
#print axioms drops867_29
#print axioms cover148_29
#print axioms threshold54to148_29
#print axioms first_cross_through148_29
end CRF.Block29
