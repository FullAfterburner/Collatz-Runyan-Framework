import SurvivorProduct29
namespace CRF.Block29

theorem band_height17 {n K i A B : ℕ} (hn : 2 ≤ n)
    (no : ¬ ∃ j, FirstCross29 n j) (hi : i ≤ K)
    (band : B * 3^prefixOdds i n ≤ A * 2^i) :
    (n-1)*(B*run i n)^3 ≤ (n-1+K)*(A*n)^3 := by
  have hp : 0 < ((2:ℕ)^i)^3 := by positivity
  refine Nat.le_of_mul_le_mul_right ?_ hp
  calc
    _ = B^3 * ((n-1)*(2^i * run i n)^3) := by ring
    _ ≤ B^3 * ((n-1+i)*(3^prefixOdds i n * n)^3) :=
      Nat.mul_le_mul_left _ (survivor_growth16 hn no i)
    _ = (n-1+i)*((B*3^prefixOdds i n)*n)^3 := by ring
    _ ≤ (n-1+K)*((A*2^i)*n)^3 :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (Nat.mul_le_mul_right n band) 3)
    _ = _ := by ring

theorem rank_time17 {n : ℕ} (hn : 2 ≤ n)
    (no : ¬ ∃ j, FirstCross29 n j) (S : Finset ℕ) (ne : S.Nonempty) :
    ∃ i ∈ S, n-1+S.card ≤ run i n := by
  let f : ℕ → ℕ := fun i => run i n
  have all := (crossing_or_survival14 n).mp no
  have hp : 1 ≤ n := by omega
  have inj : Function.Injective f := by
    intro a b eq
    rcases lt_trichotomy a b with lt | same | gt
    · exact False.elim (no_repeat15 hp all lt eq)
    · exact same
    · exact False.elim (no_repeat15 hp all gt eq.symm)
  let T := S.image f
  have nt : T.Nonempty := ne.image f
  let m := T.max' nt
  have hm : m ∈ T := T.max'_mem nt
  have sub : T ⊆ Finset.Icc n m := by
    intro x hx
    refine Finset.mem_Icc.mpr ⟨?_, Finset.le_max' T x hx⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact no_cross_no_drop14 no j
  have t := Finset.card_le_card sub
  rw [Nat.card_Icc] at t
  have hc : T.card = S.card := Finset.card_image_of_injOn inj.injOn
  obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hm
  refine ⟨i, hi, ?_⟩
  change n-1+S.card ≤ f i
  rw [he]
  have hmn := (Finset.mem_Icc.mp (sub hm)).1
  omega

theorem band_count17 {n K A B : ℕ} (hn : 2 ≤ n)
    (no : ¬ ∃ j, FirstCross29 n j) (S : Finset ℕ) (ne : S.Nonempty)
    (depth : ∀ i ∈ S, i ≤ K)
    (band : ∀ i ∈ S, B * 3^prefixOdds i n ≤ A * 2^i) :
    (n-1)*(B*(n-1+S.card))^3 ≤ (n-1+K)*(A*n)^3 := by
  obtain ⟨i, hi, rank⟩ := rank_time17 hn no S ne
  exact le_trans (Nat.mul_le_mul_left (n-1)
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left B rank) 3))
    (band_height17 hn no (depth i hi) (band i hi))

theorem forced_exit17 {n K A B : ℕ} (hn : 2 ≤ n)
    (no : ¬ ∃ j, FirstCross29 n j)
    (gap : (n-1+K)*(A*n)^3 < (n-1)*(B*(n+K))^3) :
    ∃ i ≤ K, A * 2^i < B * 3^prefixOdds i n := by
  by_contra h
  have d : ∀ i ∈ Finset.range (K+1), i ≤ K := by
    intro i hi
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have b : ∀ i ∈ Finset.range (K+1), B * 3^prefixOdds i n ≤ A * 2^i := by
    intro i hi
    exact le_of_not_gt (fun lt => h ⟨i, d i hi, lt⟩)
  have t := band_count17 hn no (Finset.range (K+1))
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ K)⟩ d b
  rw [Finset.card_range, show n-1+(K+1) = n+K by omega] at t
  exact (not_lt_of_ge t) gap

theorem unbounded_ratio17 {n : ℕ} (hn : 2 ≤ n)
    (no : ¬ ∃ j, FirstCross29 n j) (A : ℕ) :
    ∃ i ≤ (A*n)^3, A * 2^i < 3^prefixOdds i n := by
  let K := (A*n)^3
  have p : 0 < n+K := by omega
  have gap : (n-1+K)*(A*n)^3 < (n-1)*(1*(n+K))^3 := by
    rw [one_mul]
    calc
      _ ≤ (n+K)*K := Nat.mul_le_mul_right K (by omega)
      _ < (n+K)*(n+K) := Nat.mul_lt_mul_of_pos_left (by omega) p
      _ = (n+K)^2 := by ring
      _ ≤ (n+K)^2*(n+K) := Nat.le_mul_of_pos_right _ p
      _ = (n+K)^3 := by ring
      _ ≤ (n-1)*(n+K)^3 := Nat.le_mul_of_pos_left _ (by omega)
  simpa only [one_mul] using forced_exit17 hn no gap

#print axioms unbounded_ratio17
#print axioms band_height17
#print axioms rank_time17
#print axioms band_count17
#print axioms forced_exit17
end CRF.Block29
