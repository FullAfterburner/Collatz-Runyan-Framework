import SlowCases64
namespace CRF.Block29
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096

theorem casesFrom2_29 (n k : ℕ) (lo : 2 ≤ n) (hi : n ≤ 21)
    (hk : 26 < k) (h : FirstCross29 n k) : Pass29 n k (min 39 k) := by
  interval_cases n
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 4 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 7 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 5 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 7 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 4 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))

theorem casesFrom22_29 (n k : ℕ) (lo : 22 ≤ n) (hi : n ≤ 41)
    (hk : 26 < k) (h : FirstCross29 n k) : Pass29 n k (min 39 k) := by
  interval_cases n
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 5 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact case27_29 k h
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact case31_29 k h
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 4 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 8 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))

theorem casesFrom42_29 (n k : ℕ) (lo : 42 ≤ n) (hi : n ≤ 61)
    (hk : 26 < k) (h : FirstCross29 n k) : Pass29 n k (min 39 k) := by
  interval_cases n
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 5 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact case47_29 k h
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 4 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 5 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 7 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))

theorem casesFrom62_29 (n k : ℕ) (lo : 62 ≤ n) (hi : n ≤ 81)
    (hk : 26 < k) (h : FirstCross29 n k) : Pass29 n k (min 39 k) := by
  interval_cases n
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact case63_29 k h
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 4 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact case71_29 k h
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 5 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 8 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))

theorem casesFrom82_29 (n k : ℕ) (lo : 82 ≤ n) (hi : n ≤ 101)
    (hk : 26 < k) (h : FirstCross29 n k) : Pass29 n k (min 39 k) := by
  interval_cases n
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 4 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 5 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact case91_29 k h
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 8 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 4 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))

theorem casesFrom102_29 (n k : ℕ) (lo : 102 ≤ n) (hi : n ≤ 121)
    (hk : 26 < k) (h : FirstCross29 n k) : Pass29 n k (min 39 k) := by
  interval_cases n
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact case103_29 k h
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 5 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact case111_29 k h
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 4 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 5 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))

theorem casesFrom122_29 (n k : ℕ) (lo : 122 ≤ n) (hi : n ≤ 141)
    (hk : 26 < k) (h : FirstCross29 n k) : Pass29 n k (min 39 k) := by
  interval_cases n
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 8 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 15 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 4 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 7 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 5 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))

theorem casesFrom142_29 (n k : ℕ) (lo : 142 ≤ n) (hi : n ≤ 161)
    (hk : 26 < k) (h : FirstCross29 n k) : Pass29 n k (min 39 k) := by
  interval_cases n
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 7 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 4 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 5 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact case155_29 k h
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 21 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))

theorem casesFrom162_29 (n k : ℕ) (lo : 162 ≤ n) (hi : n ≤ 181)
    (hk : 26 < k) (h : FirstCross29 n k) : Pass29 n k (min 39 k) := by
  interval_cases n
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 4 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact case167_29 k h
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 5 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 8 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 4 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))

theorem casesFrom182_29 (n k : ℕ) (lo : 182 ≤ n) (hi : n ≤ 201)
    (hk : 26 < k) (h : FirstCross29 n k) : Pass29 n k (min 39 k) := by
  interval_cases n
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 5 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 7 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 13 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 4 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 8 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))

theorem casesFrom202_29 (n k : ℕ) (lo : 202 ≤ n) (hi : n ≤ 221)
    (hk : 26 < k) (h : FirstCross29 n k) : Pass29 n k (min 39 k) := by
  interval_cases n
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 5 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 13 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 4 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 5 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 8 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))

theorem casesFrom222_29 (n k : ℕ) (lo : 222 ≤ n) (hi : n ≤ 241)
    (hk : 26 < k) (h : FirstCross29 n k) : Pass29 n k (min 39 k) := by
  interval_cases n
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact case223_29 k h
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 4 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 12 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 5 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 20 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))

theorem casesFrom242_29 (n k : ℕ) (lo : 242 ≤ n) (hi : n ≤ 261)
    (hk : 26 < k) (h : FirstCross29 n k) : Pass29 n k (min 39 k) := by
  interval_cases n
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 4 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 5 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact case251_29 k h
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 13 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 4 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))

theorem casesFrom262_29 (n k : ℕ) (lo : 262 ≤ n) (hi : n ≤ 281)
    (hk : 26 < k) (h : FirstCross29 n k) : Pass29 n k (min 39 k) := by
  interval_cases n
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 7 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 5 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 7 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 4 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 5 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 1 (by omega))) (by decide))
  · exact False.elim ((not_lt_of_ge (no_earlier_drop29 h 2 (by omega))) (by decide))

theorem pass39_through64_29 (n k : ℕ) (hn : 2 ≤ n) (hk : k ≤ 64)
    (h : FirstCross29 n k) : Pass29 n k (min 39 k) := by
  by_cases early : k ≤ 26
  · rw [min_eq_right (by omega : k ≤ 39)]
    exact (pass_same_step29 h).mpr (first_cross_through26_29 n k hn early h)
  by_cases top2 : n ≤ 21
  · exact casesFrom2_29 n k (by omega) top2 (by omega) h
  by_cases top22 : n ≤ 41
  · exact casesFrom22_29 n k (by omega) top22 (by omega) h
  by_cases top42 : n ≤ 61
  · exact casesFrom42_29 n k (by omega) top42 (by omega) h
  by_cases top62 : n ≤ 81
  · exact casesFrom62_29 n k (by omega) top62 (by omega) h
  by_cases top82 : n ≤ 101
  · exact casesFrom82_29 n k (by omega) top82 (by omega) h
  by_cases top102 : n ≤ 121
  · exact casesFrom102_29 n k (by omega) top102 (by omega) h
  by_cases top122 : n ≤ 141
  · exact casesFrom122_29 n k (by omega) top122 (by omega) h
  by_cases top142 : n ≤ 161
  · exact casesFrom142_29 n k (by omega) top142 (by omega) h
  by_cases top162 : n ≤ 181
  · exact casesFrom162_29 n k (by omega) top162 (by omega) h
  by_cases top182 : n ≤ 201
  · exact casesFrom182_29 n k (by omega) top182 (by omega) h
  by_cases top202 : n ≤ 221
  · exact casesFrom202_29 n k (by omega) top202 (by omega) h
  by_cases top222 : n ≤ 241
  · exact casesFrom222_29 n k (by omega) top222 (by omega) h
  by_cases top242 : n ≤ 261
  · exact casesFrom242_29 n k (by omega) top242 (by omega) h
  by_cases top262 : n ≤ 281
  · exact casesFrom262_29 n k (by omega) top262 (by omega) h

  apply pass_zero29 h
  exact lt_of_lt_of_le (cap64_29 _ k hk h.1) (Nat.mul_le_mul_left _ (by omega : 282 ≤ n))

theorem uniform_threshold64_29 (J : ℕ) :
    (∀ n k : ℕ, 2 ≤ n → k ≤ 64 → FirstCross29 n k → Pass29 n k (min J k)) ↔
    39 ≤ J := by
  constructor
  · intro allCases
    exact (threshold47_29 J).mp (allCases 47 54 (by decide) (by decide) witness47_29.1)
  · intro big n k hn hk h
    have le : min 39 k ≤ min J k :=
      le_min (le_trans (min_le_left _ _) big) (min_le_right _ _)
    exact pass_mono29 h le (min_le_right _ _) (pass39_through64_29 n k hn hk h)

theorem first_cross_through64_29 (n k : ℕ) (hn : 2 ≤ n) (hk : k ≤ 64)
    (h : FirstCross29 n k) : run k n < n := by
  obtain ⟨w, cw, b⟩ := pass39_through64_29 n k hn hk h
  exact refined_descent29 h (min_le_right _ _) cw b

#print axioms casesFrom2_29
#print axioms casesFrom22_29
#print axioms casesFrom42_29
#print axioms casesFrom62_29
#print axioms casesFrom82_29
#print axioms casesFrom102_29
#print axioms casesFrom122_29
#print axioms casesFrom142_29
#print axioms casesFrom162_29
#print axioms casesFrom182_29
#print axioms casesFrom202_29
#print axioms casesFrom222_29
#print axioms casesFrom242_29
#print axioms casesFrom262_29
#print axioms pass39_through64_29
#print axioms uniform_threshold64_29
#print axioms first_cross_through64_29
end CRF.Block29
