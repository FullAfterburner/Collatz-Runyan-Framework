import Screen2419
namespace CRF.Block29
set_option maxHeartbeats 20000000
set_option maxRecDepth 4096

theorem cover232_29 : Covers29 39 232 :=
  transfer29 (B := 2419) cover81_29
    (fun s k _ hk hc => cap232_29 s k hk hc) drops2419_29

theorem threshold54to232_29 (D J : ℕ) (lo : 54 ≤ D) (hi : D ≤ 232) :
    Covers29 J D ↔ 39 ≤ J := by
  apply threshold_from_cover29 lo
  intro n k hn hk h
  exact cover232_29 n k hn (le_trans hk hi) h

theorem first_cross_through232_29 (n k : ℕ) (hn : 2 ≤ n) (hk : k ≤ 232)
    (h : FirstCross29 n k) : run k n < n := by
  obtain ⟨w, cw, b⟩ := cover232_29 n k hn hk h
  exact refined_descent29 h (min_le_right _ _) cw b

#print axioms cover232_29
#print axioms threshold54to232_29
#print axioms first_cross_through232_29
end CRF.Block29
