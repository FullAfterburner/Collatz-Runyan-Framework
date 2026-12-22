import SurvivorDivergence29
namespace CRF.Block29

def num16 (x : ℕ) := (3*x+x%2)^3
def den16 (x : ℕ) := (3*x)^3

theorem local16 (x a : ℕ) (h : a+1 ≤ x) :
    a * num16 x ≤ (a+1) * den16 x := by
  unfold num16 den16
  have e : x%2 ≤ 1 := by omega
  calc
    _ ≤ a * (3*x+1)^3 := by exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : 3*x+x%2 ≤ 3*x+1) 3)
    _ ≤ (a+1) * (3*x)^3 := by
      have t := Nat.mul_le_mul_right (27*x^2+9*x+1) h
      nlinarith [Nat.zero_le (x^2)]

theorem ranked16 (b k : ℕ) (S : Finset ℕ) (hc : S.card = k)
    (lo : ∀ x ∈ S, b+1 ≤ x) :
    b * (∏ x ∈ S, num16 x) ≤ (b+k) * (∏ x ∈ S, den16 x) := by
  induction k generalizing S with
  | zero =>
    have z : S = ∅ := Finset.card_eq_zero.mp hc
    simp [z]
  | succ k ih =>
    have ne : S.Nonempty := Finset.card_pos.mp (by omega)
    let m := S.max' ne
    have hm : m ∈ S := S.max'_mem ne
    have rank : b+k+1 ≤ m := by
      have sub : S ⊆ Finset.Icc (b+1) m :=
        fun x hx => Finset.mem_Icc.mpr ⟨lo x hx, Finset.le_max' S x hx⟩
      have t := Finset.card_le_card sub
      rw [Nat.card_Icc] at t
      omega
    have ec : (S.erase m).card = k := by
      rw [Finset.card_erase_of_mem hm]
      omega
    have prev := ih (S.erase m) ec (fun x hx => lo x (Finset.mem_of_mem_erase hx))
    rw [← Finset.prod_erase_mul S num16 hm, ← Finset.prod_erase_mul S den16 hm]
    calc
      _ = (b * (∏ x ∈ S.erase m, num16 x)) * num16 m := by ring
      _ ≤ ((b+k) * (∏ x ∈ S.erase m, den16 x)) * num16 m :=
        Nat.mul_le_mul_right _ prev
      _ = ((b+k) * num16 m) * (∏ x ∈ S.erase m, den16 x) := by ring
      _ ≤ ((b+k+1) * den16 m) * (∏ x ∈ S.erase m, den16 x) :=
        Nat.mul_le_mul_right _ (local16 m (b+k) rank)
      _ = _ := by ring

theorem survivor_product16 {n : ℕ} (hn : 2 ≤ n)
    (no : ¬ ∃ j, FirstCross29 n j) (k : ℕ) :
    (n-1) * (∏ i ∈ Finset.range k, num16 (run i n)) ≤
      (n-1+k) * (∏ i ∈ Finset.range k, den16 (run i n)) := by
  let f : ℕ → ℕ := fun i => run i n
  have all := (crossing_or_survival14 n).mp no
  have hp : 1 ≤ n := by omega
  have inj : Function.Injective f := by
    intro a b eq
    rcases lt_trichotomy a b with lt | same | gt
    · exact False.elim (no_repeat15 hp all lt eq)
    · exact same
    · exact False.elim (no_repeat15 hp all gt eq.symm)
  have hi : Set.InjOn f ↑(Finset.range k) := inj.injOn
  have hc : ((Finset.range k).image f).card = k := by
    rw [Finset.card_image_of_injOn hi, Finset.card_range]
  have lo : ∀ x ∈ (Finset.range k).image f, n-1+1 ≤ x := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    change n-1+1 ≤ run i n
    exact le_trans (by omega : n-1+1 ≤ n) (no_cross_no_drop14 no i)
  have h := ranked16 (n-1) k _ hc lo
  rw [Finset.prod_image hi, Finset.prod_image hi] at h
  exact h

theorem step_identity16 (x : ℕ) :
    (2*step x)^3 * den16 x = (3^(x%2)*x)^3 * num16 x := by
  unfold num16 den16
  by_cases h : x%2 = 0
  · have t : 2*step x = x := by
      simp only [step, if_pos h]
      omega
    rw [t, h]
    ring
  · have r : x%2 = 1 := by omega
    have t : 2*step x = 3*x+1 := by
      simp only [step, if_neg h]
      omega
    rw [t, r]
    ring

theorem orbit_identity16 (n k : ℕ) :
    (2^k * run k n)^3 * (∏ i ∈ Finset.range k, den16 (run i n)) =
    (3^prefixOdds k n * n)^3 * (∏ i ∈ Finset.range k, num16 (run i n)) := by
  induction k with
  | zero => simp [run, prefixOdds]
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, orbit_end29, odds_end29,
        pow_succ 2 k, pow_add 3]
    calc
      _ = (2^k)^3 * (∏ i ∈ Finset.range k, den16 (run i n)) *
          ((2*step (run k n))^3 * den16 (run k n)) := by ring
      _ = ((2^k * run k n)^3 * (∏ i ∈ Finset.range k, den16 (run i n))) *
          (3^(run k n%2))^3 * num16 (run k n) := by rw [step_identity16]; ring
      _ = _ := by rw [ih]; ring

theorem survivor_growth16 {n : ℕ} (hn : 2 ≤ n)
    (no : ¬ ∃ j, FirstCross29 n j) (k : ℕ) :
    (n-1)*(2^k * run k n)^3 ≤ (n-1+k)*(3^prefixOdds k n * n)^3 := by
  let B := ∏ i ∈ Finset.range k, den16 (run i n)
  have pos : 0 < B := by
    apply Finset.prod_pos
    intro i _
    have hi : 0 < run i n := lt_of_lt_of_le (by omega : 0 < n) (no_cross_no_drop14 no i)
    unfold den16
    positivity
  refine Nat.le_of_mul_le_mul_right ?_ pos
  unfold B
  rw [Nat.mul_assoc (n-1), orbit_identity16]
  calc
    _ = (3^prefixOdds k n * n)^3 * ((n-1)*(∏ i ∈ Finset.range k, num16 (run i n))) := by ring
    _ ≤ (3^prefixOdds k n * n)^3 * ((n-1+k)*(∏ i ∈ Finset.range k, den16 (run i n))) :=
      Nat.mul_le_mul_left _ (survivor_product16 hn no k)
    _ = _ := by ring

#print axioms step_identity16
#print axioms orbit_identity16
#print axioms survivor_growth16
#print axioms local16
#print axioms ranked16
#print axioms survivor_product16
end CRF.Block29
