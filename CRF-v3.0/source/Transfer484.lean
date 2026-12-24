import Screen27071
namespace CRF.Block29

theorem cover484_29 : Covers29 39 484 := by
  refine transfer_coarse29 (B := 27071) cover232_29 ?_ ?_
  · intro s k _ hk hc
    exact coarse_cap484_29 s k hk hc
  · intro n hn hi
    obtain ⟨j,hj,hd⟩ := drops27071_29 n hn hi
    exact ⟨j,by omega,hd⟩

theorem threshold54to484_29 (D J : ℕ) (lo : 54 ≤ D) (hi : D ≤ 484) :
    Covers29 J D ↔ 39 ≤ J := by
  apply threshold_from_cover29 lo
  intro n k hn hk h
  exact cover484_29 n k hn (le_trans hk hi) h

theorem first_cross_through484_29 (n k : ℕ) (hn : 2 ≤ n) (hk : k ≤ 484)
    (h : FirstCross29 n k) : run k n < n := by
  obtain ⟨w,cw,b⟩ := cover484_29 n k hn hk h
  exact refined_descent29 h (min_le_right _ _) cw b

#print axioms cover484_29
#print axioms threshold54to484_29
#print axioms first_cross_through484_29
end CRF.Block29
