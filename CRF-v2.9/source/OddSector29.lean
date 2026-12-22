import GrowingBands29
import UniversalDescentRigidity

namespace CRF.Block29

theorem odd_rank20 (k x : ℕ) (odd : x%2 = 1) (rank : 2*k+3 ≤ x) :
    (k+1)*(num16 x)^2 ≤ (k+2)*(den16 x)^2 := by
  have h := CollatzRunyan.UniversalDescentRigidity.ranked_correction_bound
    (2*(k:ℤ)+3) (x:ℤ) (by omega) (by omega)
  have t : ((k:ℤ)+1)*((3*(x:ℤ)+1)^3)^2 ≤
      ((k:ℤ)+2)*((3*(x:ℤ))^3)^2 := by
    linarith only [h]
  unfold num16 den16
  rw [odd]
  exact_mod_cast t

theorem remove_time20 (S : Finset ℕ) (k : ℕ) (hc : S.card = k+1)
    (lo : ∀ x ∈ S, 2 ≤ x) :
    ∃ m ∈ S, (k+1)*(num16 m)^2 ≤ (k+2)*(den16 m)^2 := by
  by_cases ev : ∃ x ∈ S, x%2 = 0
  · obtain ⟨x,hx,e⟩ := ev
    refine ⟨x,hx,?_⟩
    have same : num16 x = den16 x := by simp [num16,den16,e]
    rw [same]
    exact Nat.mul_le_mul_right _ (by omega)
  have odd : ∀ x ∈ S, x%2 = 1 := by
    intro x hx
    have h : x%2 ≠ 0 := fun e => ev ⟨x,hx,e⟩
    omega
  have ne : S.Nonempty := Finset.card_pos.mp (by omega)
  let m := S.max' ne
  have hm : m ∈ S := S.max'_mem ne
  refine ⟨m,hm,odd_rank20 k m (odd m hm) ?_⟩
  let f : ℕ → ℕ := fun x => x/2
  have inj : Set.InjOn f ↑S := by
    intro x hx y hy eq
    have ox := odd x hx
    have oy := odd y hy
    change x/2 = y/2 at eq
    omega
  have sub : S.image f ⊆ Finset.Icc 1 (m/2) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    have a := lo x hx
    have b : x ≤ m := Finset.le_max' S x hx
    apply Finset.mem_Icc.mpr
    change 1 ≤ x/2 ∧ x/2 ≤ m/2
    omega
  have t := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn inj, Nat.card_Icc] at t
  have om := odd m hm
  omega

theorem ranked20 (k : ℕ) (S : Finset ℕ) (hc : S.card = k)
    (lo : ∀ x ∈ S, 2 ≤ x) :
    (∏ x ∈ S, num16 x)^2 ≤ (k+1)*(∏ x ∈ S, den16 x)^2 := by
  induction k generalizing S with
  | zero =>
    have z : S = ∅ := Finset.card_eq_zero.mp hc
    simp [z]
  | succ k ih =>
    obtain ⟨m,hm,h⟩ := remove_time20 S k hc lo
    have ec : (S.erase m).card = k := by
      rw [Finset.card_erase_of_mem hm]
      omega
    have prev := ih (S.erase m) ec (fun x hx => lo x (Finset.mem_of_mem_erase hx))
    rw [← Finset.prod_erase_mul S num16 hm, ← Finset.prod_erase_mul S den16 hm]
    calc
      _ = (∏ x ∈ S.erase m, num16 x)^2 * (num16 m)^2 := by ring
      _ ≤ ((k+1)*(∏ x ∈ S.erase m, den16 x)^2)*(num16 m)^2 :=
        Nat.mul_le_mul_right _ prev
      _ = ((k+1)*(num16 m)^2)*(∏ x ∈ S.erase m, den16 x)^2 := by ring
      _ ≤ ((k+2)*(den16 m)^2)*(∏ x ∈ S.erase m, den16 x)^2 :=
        Nat.mul_le_mul_right _ h
      _ = _ := by ring

theorem survivor_product20 {n : ℕ} (hn : 2 ≤ n)
    (no : ¬ ∃ j, FirstCross29 n j) (k : ℕ) :
    (∏ i ∈ Finset.range k, num16 (run i n))^2 ≤
      (k+1)*(∏ i ∈ Finset.range k, den16 (run i n))^2 := by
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
  have lo : ∀ x ∈ (Finset.range k).image f, 2 ≤ x := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    change 2 ≤ run i n
    exact le_trans (by omega : 2 ≤ n) (no_cross_no_drop14 no i)
  have h := ranked20 k _ hc lo
  rw [Finset.prod_image hi, Finset.prod_image hi] at h
  exact h

theorem survivor_growth20 {n : ℕ} (hn : 2 ≤ n)
    (no : ¬ ∃ j, FirstCross29 n j) (k : ℕ) :
    (2^k * run k n)^6 ≤ (k+1)*(3^prefixOdds k n*n)^6 := by
  let B := ∏ i ∈ Finset.range k, den16 (run i n)
  have pos : 0 < B := by
    apply Finset.prod_pos
    intro i _
    have hi : 0 < run i n := lt_of_lt_of_le (by omega : 0 < n) (no_cross_no_drop14 no i)
    unfold den16
    positivity
  refine Nat.le_of_mul_le_mul_right ?_ (show 0 < B^2 by positivity)
  unfold B
  calc
    _ = ((2^k * run k n)^3 * (∏ i ∈ Finset.range k, den16 (run i n)))^2 := by ring
    _ = (3^prefixOdds k n*n)^6 * (∏ i ∈ Finset.range k, num16 (run i n))^2 := by
      rw [orbit_identity16]
      ring
    _ ≤ (3^prefixOdds k n*n)^6 * ((k+1)*(∏ i ∈ Finset.range k, den16 (run i n))^2) :=
      Nat.mul_le_mul_left _ (survivor_product20 hn no k)
    _ = _ := by ring

theorem visit_six20 {n : ℕ} (hn : 2 ≤ n)
    (no : ¬ ∃ j, FirstCross29 n j) (A K : ℕ) :
    (visits18 n A K).card^6 ≤ (K+1)*(A*n)^6 := by
  let S := visits18 n A K
  by_cases ne : S.Nonempty
  · obtain ⟨i,hi,rank⟩ := rank_time17 hn no S ne
    have d : i ≤ K := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
    have b : 3^prefixOdds i n ≤ A*2^i := (Finset.mem_filter.mp hi).2
    change S.card^6 ≤ _
    refine Nat.le_of_mul_le_mul_right ?_ (show 0 < ((2:ℕ)^i)^6 by positivity)
    calc
      _ = (2^i*S.card)^6 := by ring
      _ ≤ (2^i*run i n)^6 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) 6
      _ ≤ (i+1)*(3^prefixOdds i n*n)^6 := survivor_growth20 hn no i
      _ ≤ (K+1)*(A*2^i*n)^6 :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (Nat.mul_le_mul_right n b) 6)
      _ = _ := by ring
  · have z : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp ne
    change S.card^6 ≤ _
    simp [z]

theorem growing_power20 {n A K p q : ℕ} (hn : 2 ≤ n)
    (no : ¬ ∃ j, FirstCross29 n j) (band : A^q ≤ (K+1)^p) :
    (visits18 n A K).card^(6*q) ≤ (K+1)^(q+6*p)*n^(6*q) := by
  calc
    _ = ((visits18 n A K).card^6)^q := pow_mul _ _ _
    _ ≤ ((K+1)*(A*n)^6)^q := Nat.pow_le_pow_left (visit_six20 hn no A K) q
    _ = (K+1)^q * ((A^q)^6 * n^(6*q)) := by
      rw [mul_pow, ← pow_mul, mul_pow, ← pow_mul A q 6, Nat.mul_comm q 6]
    _ ≤ (K+1)^q * (((K+1)^p)^6 * n^(6*q)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left band 6))
    _ = _ := by
      rw [← pow_mul, Nat.mul_comm p 6, pow_add (K+1) q (6*p), Nat.mul_assoc]

theorem growing_sparse20 {n A K p q : ℕ} (hn : 2 ≤ n)
    (no : ¬ ∃ j, FirstCross29 n j) (band : A^q ≤ (K+1)^p)
    (sub : 6*p < 5*q) (r : ℕ)
    (large : (r*n)^(6*q) < (K+1)^(5*q-6*p)) :
    r*(visits18 n A K).card < K+1 := by
  have h : (r*(visits18 n A K).card)^(6*q) < (K+1)^(6*q) := by
    calc
      _ = r^(6*q)*(visits18 n A K).card^(6*q) := mul_pow _ _ _
      _ ≤ r^(6*q)*((K+1)^(q+6*p)*n^(6*q)) :=
        Nat.mul_le_mul_left _ (growing_power20 hn no band)
      _ = (K+1)^(q+6*p)*(r*n)^(6*q) := by rw [mul_pow r n]; ring
      _ < (K+1)^(q+6*p)*(K+1)^(5*q-6*p) :=
        Nat.mul_lt_mul_of_pos_left large (by positivity)
      _ = _ := by
        rw [← pow_add, show q+6*p+(5*q-6*p) = 6*q by omega]
  exact lt_of_not_ge (fun ge => (not_lt_of_ge (Nat.pow_le_pow_left ge (6*q))) h)

theorem eventual_band20 {n p q : ℕ} (hn : 2 ≤ n)
    (no : ¬ ∃ j, FirstCross29 n j) (sub : 6*p < 5*q) (r : ℕ) :
    ∀ K ≥ (r*n)^(6*q), ∀ A : ℕ, A^q ≤ (K+1)^p →
      r*(visits18 n A K).card < K+1 := by
  intro K hk A band
  apply growing_sparse20 hn no band sub r
  calc
    _ < K+1 := Nat.lt_succ_of_le hk
    _ = (K+1)^1 := (pow_one _).symm
    _ ≤ _ := Nat.pow_le_pow_right (Nat.zero_lt_succ K) (by omega)

#print axioms odd_rank20
#print axioms remove_time20
#print axioms ranked20
#print axioms survivor_product20
#print axioms survivor_growth20
#print axioms visit_six20
#print axioms growing_power20
#print axioms growing_sparse20
#print axioms eventual_band20
end CRF.Block29
