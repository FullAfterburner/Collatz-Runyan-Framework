import Transfer484
namespace CRF.Block29

def Alive14 (n d : ℕ) : Prop :=
  ∀ j : ℕ, j ≤ d → 2^j ≤ 3^prefixOdds j n

-- Least admissible representatives are in [2, 2^d+1].
def Path14 (r : ℕ → ℕ) : Prop :=
  (∀ d, 2 ≤ r d ∧ r d ≤ 2^d+1 ∧ Alive14 (r d) d) ∧
  (∀ d e : ℕ, d ≤ e → ∃ q : ℕ, r e = r d + 2^d*q)

theorem alive_lift14 (r d q : ℕ) :
    Alive14 (r+2^d*q) d ↔ Alive14 r d := by
  constructor
  · intro h j hj
    have a := h j hj
    rwa [prefix_lift_le29 j d r q hj] at a
  · intro h j hj
    rw [prefix_lift_le29 j d r q hj]
    exact h j hj

private theorem power_big14 (b : ℕ) : b < (2:ℕ)^b := by
  induction b with
  | zero => decide
  | succ t ih =>
    rw [pow_succ]
    omega

theorem bounded_path_stable14 {r : ℕ → ℕ} (p : Path14 r)
    {B : ℕ} (hb : ∀ d, r d ≤ B) :
    ∀ e : ℕ, B ≤ e → r e = r B := by
  intro e he
  obtain ⟨q,hq⟩ := p.2 B e he
  by_cases h : q = 0
  · simpa [h] using hq
  have m := Nat.mul_le_mul_left (2^B) (Nat.one_le_iff_ne_zero.mpr h)
  rw [mul_one] at m
  have big := power_big14 B
  have bound := hb e
  omega

theorem stable_path_survives14 {r : ℕ → ℕ} (p : Path14 r)
    {b : ℕ} (hs : ∀ e : ℕ, b ≤ e → r e = r b) :
    2 ≤ r b ∧ ∀ d, Alive14 (r b) d := by
  refine ⟨(p.1 b).1, ?_⟩
  intro d j hj
  have h := (p.1 (b+d)).2.2 j (by omega)
  rw [hs (b+d) (by omega)] at h
  exact h

def rep14 (n d : ℕ) := 2 + (n-2) % 2^d

theorem rep_decomp14 {n : ℕ} (hn : 2 ≤ n) (d : ℕ) :
    rep14 n d + 2^d*((n-2)/2^d) = n := by
  unfold rep14
  rw [Nat.add_assoc, Nat.mod_add_div, Nat.add_sub_of_le hn]

theorem rep_path14 {n : ℕ} (hn : 2 ≤ n) (h : ∀ d, Alive14 n d) :
    Path14 (rep14 n) ∧ ∀ d, rep14 n d ≤ n := by
  have bound : ∀ d, rep14 n d ≤ n := by
    intro d
    have a := rep_decomp14 hn d
    exact le_trans (Nat.le_add_right _ _) a.le
  refine ⟨⟨?_, ?_⟩, bound⟩
  · intro d
    have rem : (n-2) % 2^d < 2^d := Nat.mod_lt _ (by positivity)
    refine ⟨Nat.le_add_right _ _, ?_, ?_⟩
    · unfold rep14
      omega
    · apply (alive_lift14 (rep14 n d) d ((n-2)/2^d)).mp
      rw [rep_decomp14 hn d]
      exact h d
  · intro d e hde
    have div : (2:ℕ)^d ∣ 2^e := pow_dvd_pow 2 hde
    have rem := Nat.mod_mod_of_dvd (n-2) div
    refine ⟨((n-2)%2^e)/2^d, ?_⟩
    unfold rep14
    rw [Nat.add_assoc]
    have a := Nat.mod_add_div ((n-2)%2^e) (2^d)
    rw [rem] at a
    rw [a]

theorem crossing_or_survival14 (n : ℕ) :
    (¬ ∃ k, FirstCross29 n k) ↔ ∀ d, Alive14 n d := by
  classical
  constructor
  · intro no d j _
    by_contra! small
    have ex : ∃ k : ℕ, 3^prefixOdds k n < 2^k := ⟨j,small⟩
    apply no
    refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
    intro i hi
    exact le_of_not_gt (Nat.find_min ex hi)
  · rintro all ⟨k,c⟩
    exact (not_lt_of_ge (all k k le_rfl)) c.1

theorem bounded_path_iff14 :
    (∃ r : ℕ → ℕ, Path14 r ∧ ∃ B, ∀ d, r d ≤ B) ↔
    ∃ n : ℕ, 2 ≤ n ∧ ¬ ∃ k, FirstCross29 n k := by
  constructor
  · rintro ⟨r,p,B,hb⟩
    obtain ⟨hn,h⟩ := stable_path_survives14 p (bounded_path_stable14 p hb)
    exact ⟨r B,hn,(crossing_or_survival14 _).mpr h⟩
  · rintro ⟨n,hn,no⟩
    obtain ⟨p,hb⟩ := rep_path14 hn ((crossing_or_survival14 n).mp no)
    exact ⟨rep14 n,p,n,hb⟩

theorem no_cross_no_drop14 {n : ℕ} (no : ¬ ∃ k, FirstCross29 n k) (j : ℕ) :
    n ≤ run j n := by
  have h := (crossing_or_survival14 n).mp no j j le_rfl
  exact le_of_not_gt (fun hd => (not_lt_of_ge h) (drop_forces_contraction29 j n hd))

theorem survivor_floor14 {n : ℕ} (hn : 2 ≤ n) (h : Alive14 n 105) :
    27071 < n := by
  by_contra! small
  obtain ⟨j,hj,hd⟩ := drops27071_29 n hn small
  exact (not_lt_of_ge (h j hj)) (drop_forces_contraction29 j n hd)

theorem obstruction14 {n : ℕ} (hn : 2 ≤ n) (nd : ∀ j, n ≤ run j n) :
    27071 < n ∧ ((¬ ∃ k, FirstCross29 n k) ∨
      ∃ k, 484 < k ∧ FirstCross29 n k ∧ ¬ Pass29 n k (min 39 k)) := by
  constructor
  · by_contra! small
    obtain ⟨j,_,hd⟩ := drops27071_29 n hn small
    exact (not_lt_of_ge (nd j)) hd
  · by_cases ex : ∃ k, FirstCross29 n k
    · obtain ⟨k,c⟩ := ex
      right
      refine ⟨k,?_,c,?_⟩
      · by_contra! hk
        exact (not_lt_of_ge (nd k)) (first_cross_through484_29 n k hn hk c)
      · rintro ⟨w,cw,b⟩
        exact (not_lt_of_ge (nd k)) (refined_descent29 c (min_le_right _ _) cw b)
    · exact Or.inl ex

#print axioms alive_lift14
#print axioms bounded_path_stable14
#print axioms stable_path_survives14
#print axioms rep_decomp14
#print axioms rep_path14
#print axioms crossing_or_survival14
#print axioms bounded_path_iff14
#print axioms no_cross_no_drop14
#print axioms survivor_floor14
#print axioms obstruction14
end CRF.Block29
