import TriangularTwoAdicDynamics

/- CRF v2.9 Stage 2. The bound 64 applies only to the first odd run.
   Assumes the Stage 1 factorizations. No restriction on the size of u. -/
namespace CRF.Block29

theorem return_balance (a b n u : ℕ) (h : n+1 = 2^a*u)
    (g : 3^a*u = 2^b*n+1) :
    (2^(a+b)-3^a)*u = 2^b-1 := by
  have e : 2^(a+b)*u = 2^b*(n+1) := by rw [h, pow_add]; ring
  rw [Nat.sub_mul, e, g, mul_add, mul_one]
  omega

theorem return_divisor (a b n u : ℕ) (h : n+1 = 2^a*u)
    (g : 3^a*u = 2^b*n+1) :
    (2^(a+b)-3^a) ∣ (2^b-1) :=
  ⟨u, (return_balance a b n u h g).symm⟩

set_option maxHeartbeats 4000000 in
theorem threshold_certificate (a : ℕ) (lo : 2 ≤ a) (hi : a ≤ 64) :
    ∃ c : ℕ, 2^(a+(c-1)) < (3:ℕ)^a ∧ 3^a + 2^c ≤ (2:ℕ)^(a+c) := by
  interval_cases a
  · exact ⟨2, by constructor <;> norm_num⟩
  · exact ⟨2, by constructor <;> norm_num⟩
  · exact ⟨3, by constructor <;> norm_num⟩
  · exact ⟨3, by constructor <;> norm_num⟩
  · exact ⟨4, by constructor <;> norm_num⟩
  · exact ⟨5, by constructor <;> norm_num⟩
  · exact ⟨5, by constructor <;> norm_num⟩
  · exact ⟨6, by constructor <;> norm_num⟩
  · exact ⟨6, by constructor <;> norm_num⟩
  · exact ⟨7, by constructor <;> norm_num⟩
  · exact ⟨8, by constructor <;> norm_num⟩
  · exact ⟨8, by constructor <;> norm_num⟩
  · exact ⟨9, by constructor <;> norm_num⟩
  · exact ⟨9, by constructor <;> norm_num⟩
  · exact ⟨10, by constructor <;> norm_num⟩
  · exact ⟨10, by constructor <;> norm_num⟩
  · exact ⟨11, by constructor <;> norm_num⟩
  · exact ⟨12, by constructor <;> norm_num⟩
  · exact ⟨12, by constructor <;> norm_num⟩
  · exact ⟨13, by constructor <;> norm_num⟩
  · exact ⟨13, by constructor <;> norm_num⟩
  · exact ⟨14, by constructor <;> norm_num⟩
  · exact ⟨15, by constructor <;> norm_num⟩
  · exact ⟨15, by constructor <;> norm_num⟩
  · exact ⟨16, by constructor <;> norm_num⟩
  · exact ⟨16, by constructor <;> norm_num⟩
  · exact ⟨17, by constructor <;> norm_num⟩
  · exact ⟨17, by constructor <;> norm_num⟩
  · exact ⟨18, by constructor <;> norm_num⟩
  · exact ⟨19, by constructor <;> norm_num⟩
  · exact ⟨19, by constructor <;> norm_num⟩
  · exact ⟨20, by constructor <;> norm_num⟩
  · exact ⟨20, by constructor <;> norm_num⟩
  · exact ⟨21, by constructor <;> norm_num⟩
  · exact ⟨22, by constructor <;> norm_num⟩
  · exact ⟨22, by constructor <;> norm_num⟩
  · exact ⟨23, by constructor <;> norm_num⟩
  · exact ⟨23, by constructor <;> norm_num⟩
  · exact ⟨24, by constructor <;> norm_num⟩
  · exact ⟨24, by constructor <;> norm_num⟩
  · exact ⟨25, by constructor <;> norm_num⟩
  · exact ⟨26, by constructor <;> norm_num⟩
  · exact ⟨26, by constructor <;> norm_num⟩
  · exact ⟨27, by constructor <;> norm_num⟩
  · exact ⟨27, by constructor <;> norm_num⟩
  · exact ⟨28, by constructor <;> norm_num⟩
  · exact ⟨29, by constructor <;> norm_num⟩
  · exact ⟨29, by constructor <;> norm_num⟩
  · exact ⟨30, by constructor <;> norm_num⟩
  · exact ⟨30, by constructor <;> norm_num⟩
  · exact ⟨31, by constructor <;> norm_num⟩
  · exact ⟨32, by constructor <;> norm_num⟩
  · exact ⟨32, by constructor <;> norm_num⟩
  · exact ⟨33, by constructor <;> norm_num⟩
  · exact ⟨33, by constructor <;> norm_num⟩
  · exact ⟨34, by constructor <;> norm_num⟩
  · exact ⟨34, by constructor <;> norm_num⟩
  · exact ⟨35, by constructor <;> norm_num⟩
  · exact ⟨36, by constructor <;> norm_num⟩
  · exact ⟨36, by constructor <;> norm_num⟩
  · exact ⟨37, by constructor <;> norm_num⟩
  · exact ⟨37, by constructor <;> norm_num⟩
  · exact ⟨38, by constructor <;> norm_num⟩

theorem threshold_split (a b c n u m : ℕ) (h : n+1 = 2^a*u)
    (g : 3^a*u = 2^b*m+1)
    (low : 2^(a+(c-1)) < (3:ℕ)^a)
    (high : 3^a + 2^c ≤ (2:ℕ)^(a+c)) :
    (b < c → n < m) ∧ (c ≤ b → m < n) := by
  have hu : 1 ≤ u := by
    by_contra! hz
    have : u = 0 := by omega
    simp [this] at h
  have scale : ∀ j : ℕ, 2^(a+j)*u = 2^j*n + 2^j := by
    intro j
    calc
      _ = 2^j*(n+1) := by rw [h, pow_add]; ring
      _ = _ := by ring
  constructor
  · intro hb
    have le : (2:ℕ)^(a+b) ≤ 2^(a+(c-1)) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have lt := Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt le low) hu
    rw [scale b, g] at lt
    have hp : 0 < (2:ℕ)^b := by positivity
    by_contra! hn
    have he := Nat.mul_le_mul_left (2^b) hn
    omega
  · intro hb
    have l := Nat.mul_le_mul_right u high
    rw [add_mul, scale c, g] at l
    have hu' := Nat.mul_le_mul_left (2^c) hu
    rw [mul_one] at hu'
    have le : (2:ℕ)^c ≤ 2^b := Nat.pow_le_pow_right (by decide) hb
    by_contra! hn
    have he := Nat.mul_le_mul le hn
    omega

theorem no_return_2_to_64 (a b n u m : ℕ) (lo : 2 ≤ a) (hi : a ≤ 64)
    (h : n+1 = 2^a*u) (g : 3^a*u = 2^b*m+1) :
    run b (run a n) ≠ n := by
  obtain ⟨c, low, high⟩ := threshold_certificate a lo hi
  obtain ⟨up, down⟩ := threshold_split a b c n u m h g low high
  rw [block a b n u m h g]
  rcases lt_or_ge b c with lt | ge
  · exact (up lt).ne'
  · exact (down ge).ne

#print axioms return_balance
#print axioms return_divisor
#print axioms threshold_certificate
#print axioms threshold_split
#print axioms no_return_2_to_64
end CRF.Block29
