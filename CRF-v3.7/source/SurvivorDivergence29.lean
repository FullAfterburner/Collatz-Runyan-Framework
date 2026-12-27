import SurvivalPath29
namespace CRF.Block29

-- A finite-prefix estimate. The input is positive and the orbit is
-- bounded by B up to time k. No survival hypothesis is needed here.
theorem odd_budget15 {n B : ℕ} (hn : 1 ≤ n) (k : ℕ)
    (bound : ∀ i, i ≤ k → run i n ≤ B) :
    prefixOdds k n * 3^prefixOdds k n ≤ 3*B*(2^k*run k n) := by
  induction k with
  | zero => simp [prefixOdds]
  | succ k ih =>
    have prev := ih (fun i hi => bound i (by omega))
    have ge : (3:ℕ)^prefixOdds k n ≤ 2^k*B := by
      calc
        _ = 3^prefixOdds k n*1 := (mul_one _).symm
        _ ≤ 3^prefixOdds k n*n := Nat.mul_le_mul_left _ hn
        _ ≤ 2^k*run k n := prefix_lower29 k n
        _ ≤ 2^k*B := Nat.mul_le_mul_left _ (bound k (by omega))
    rw [odds_end29, orbit_end29, pow_succ 2 k, Nat.mul_assoc (2^k) 2]
    rcases (show run k n % 2 = 0 ∨ run k n % 2 = 1 by omega) with e | e
    · have he : 2*step (run k n) = run k n := by
        unfold step
        rw [if_pos e]
        omega
      rw [e, Nat.add_zero, he]
      exact prev
    · have ho : 2*step (run k n) = 3*run k n+1 := by
        unfold step
        rw [if_neg (by omega)]
        omega
      rw [e, ho, pow_succ]
      calc
        _ = 3*(prefixOdds k n * 3^prefixOdds k n + 3^prefixOdds k n) := by ring
        _ ≤ 3*(3*B*(2^k*run k n) + 2^k*B) :=
          Nat.mul_le_mul_left 3 (Nat.add_le_add prev ge)
        _ = _ := by ring

theorem bounded_odds15 {n B k : ℕ} (hn : 1 ≤ n)
    (bound : ∀ i, i ≤ k → run i n ≤ B) (h : Alive14 n k) :
    prefixOdds k n ≤ 3*B*B := by
  have le : prefixOdds k n * 2^k ≤ 3*B*B * 2^k := by
    calc
      _ ≤ prefixOdds k n * 3^prefixOdds k n := Nat.mul_le_mul_left _ (h k le_rfl)
      _ ≤ 3*B*(2^k*run k n) := odd_budget15 hn k bound
      _ ≤ 3*B*(2^k*B) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (bound k le_rfl))
      _ = _ := by ring
  by_contra! gt
  exact (not_lt_of_ge le) (Nat.mul_lt_mul_of_pos_right gt (by positivity))

theorem bounded_depth15 {n B k : ℕ} (hn : 1 ≤ n)
    (bound : ∀ i, i ≤ k → run i n ≤ B) (h : Alive14 n k) :
    k ≤ 2*(3*B*B) := by
  have le : (2:ℕ)^k ≤ 2^(2*(3*B*B)) := by
    calc
      _ ≤ 3^prefixOdds k n := h k le_rfl
      _ ≤ 3^(3*B*B) := Nat.pow_le_pow_right (by decide) (bounded_odds15 hn bound h)
      _ ≤ (2^2)^(3*B*B) := Nat.pow_le_pow_left (by decide) _
      _ = _ := (pow_mul _ _ _).symm
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp le

theorem escape15 {n : ℕ} (hn : 1 ≤ n) (all : ∀ d, Alive14 n d) (B : ℕ) :
    ∃ j, j ≤ 2*(3*B*B)+1 ∧ B < run j n := by
  by_contra! bad
  have h := bounded_depth15 (B := B) hn bad (all (2*(3*B*B)+1))
  omega

private theorem finite_bound15 (n k : ℕ) :
    ∃ B : ℕ, ∀ i, i ≤ k → run i n ≤ B := by
  induction k with
  | zero =>
    refine ⟨n, ?_⟩
    intro i hi
    have z : i = 0 := by omega
    simp [z, run]
  | succ k ih =>
    obtain ⟨B,h⟩ := ih
    refine ⟨max B (run (k+1) n), ?_⟩
    intro i hi
    by_cases eq : i = k+1
    · rw [eq]
      exact le_max_right _ _
    · exact le_trans (h i (by omega)) (le_max_left _ _)

theorem repeated_bounded15 {n a b : ℕ} (lt : a < b)
    (eq : run a n = run b n) : ∃ B, ∀ i, run i n ≤ B := by
  obtain ⟨B,initial⟩ := finite_bound15 n b
  refine ⟨B, ?_⟩
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases small : i ≤ b
    · exact initial i small
    have same : run i n = run (a+(i-b)) n := by
      calc
        _ = run (b+(i-b)) n := congrArg (fun t => run t n) (by omega)
        _ = run (i-b) (run b n) := run_join _ _ _
        _ = run (i-b) (run a n) := by rw [eq]
        _ = _ := (run_join _ _ _).symm
    rw [same]
    exact ih _ (by omega)

theorem no_repeat15 {n : ℕ} (hn : 1 ≤ n) (all : ∀ d, Alive14 n d)
    {a b : ℕ} (lt : a < b) : run a n ≠ run b n := by
  intro eq
  obtain ⟨B,h⟩ := repeated_bounded15 lt eq
  obtain ⟨j,_,gt⟩ := escape15 hn all B
  exact (not_lt_of_ge (h j)) gt

theorem escapes_forever15 (f : ℕ → ℕ) (uniq : ∀ a b, a < b → f a ≠ f b)
    (B : ℕ) : ∃ N, ∀ j, N ≤ j → B ≤ f j := by
  induction B with
  | zero => exact ⟨0, fun j _ => Nat.zero_le _⟩
  | succ B ih =>
    obtain ⟨N,hN⟩ := ih
    by_cases hit : ∃ i, f i = B
    · obtain ⟨i,hi⟩ := hit
      refine ⟨N+i+1, ?_⟩
      intro j hj
      have ge := hN j (by omega)
      have ne := uniq i j (by omega)
      omega
    · refine ⟨N, ?_⟩
      intro j hj
      have ge := hN j hj
      have ne : f j ≠ B := fun e => hit ⟨j,e⟩
      omega

theorem survivor_diverges15 {n : ℕ} (hn : 1 ≤ n) (no : ¬ ∃ k, FirstCross29 n k) :
    ∀ B : ℕ, ∃ N, ∀ j, N ≤ j → B < run j n := by
  intro B
  have all := (crossing_or_survival14 n).mp no
  obtain ⟨N,h⟩ := escapes_forever15 (fun j => run j n)
    (fun _ _ lt => no_repeat15 hn all lt) (B+1)
  exact ⟨N, fun j hj => h j hj⟩

theorem bounded_path_diverges15 {r : ℕ → ℕ} (p : Path14 r)
    {B : ℕ} (hb : ∀ d, r d ≤ B) :
    ∀ M : ℕ, ∃ N, ∀ j, N ≤ j → M < run j (r B) := by
  obtain ⟨hn,all⟩ := stable_path_survives14 p (bounded_path_stable14 p hb)
  exact survivor_diverges15 (by omega) ((crossing_or_survival14 _).mpr all)

#print axioms odd_budget15
#print axioms bounded_odds15
#print axioms bounded_depth15
#print axioms escape15
#print axioms repeated_bounded15
#print axioms no_repeat15
#print axioms escapes_forever15
#print axioms survivor_diverges15
#print axioms bounded_path_diverges15
end CRF.Block29
