import Mathlib

namespace CRF.Block29

def step (n : ℕ) := if n % 2 = 0 then n / 2 else (3*n+1)/2
def tri (n : ℕ) := n*(n+1)/2
def run : ℕ → ℕ → ℕ
  | 0, n => n
  | k+1, n => run k (step n)

theorem tri_factor (n a u : ℕ) (h : n+1 = 2^(a+1)*u) :
    tri n = 2^a * (n*u) := by
  unfold tri
  rw [h, pow_succ]
  have e : n*(2^a*2*u) = 2*(2^a*(n*u)) := by ring
  rw [e]
  omega

theorem odd_prefix (a n u : ℕ) (h : n+1 = 2^a*u) :
    run a n + 1 = 3^a*u := by
  induction a generalizing n u with
  | zero => simpa [run] using h
  | succ a ih =>
    rw [pow_succ] at h
    have e : n+1 = 2*(2^a*u) := by rw [h]; ring
    have hn : n % 2 ≠ 0 := by omega
    have hs : step n + 1 = 2^a*(3*u) := by
      simp only [step, if_neg hn]
      rw [show 2^a*(3*u) = 3*(2^a*u) by ring]
      omega
    rw [run, ih (step n) (3*u) hs, pow_succ]
    ring

theorem even_prefix (b m : ℕ) : run b (2^b*m) = m := by
  induction b with
  | zero => simp [run]
  | succ b ih =>
    have e : 2^(b+1)*m = 2*(2^b*m) := by rw [pow_succ]; ring
    rw [e, run, show step (2*(2^b*m)) = 2^b*m by simp [step]]
    exact ih

theorem block (a b n u m : ℕ) (h : n+1 = 2^a*u)
    (g : 3^a*u = 2^b*m+1) : run b (run a n) = m := by
  have e := odd_prefix a n u h
  rw [show run a n = 2^b*m by omega, even_prefix]

theorem descent_iff (a b n u m : ℕ) (h : n+1 = 2^a*u)
    (g : 3^a*u = 2^b*m+1) :
    run b (run a n) < n ↔ 3^a*u + 2^b < 2^(a+b)*u + 1 := by
  have e : 2^(a+b)*u = 2^b*(n+1) := by rw [h, pow_add]; ring
  rw [block a b n u m h g, g, e, mul_add, mul_one]
  have hp : 0 < (2:ℕ)^b := by positivity
  constructor
  · intro hm
    have ht := Nat.mul_lt_mul_of_pos_left hm hp
    omega
  · intro ht
    by_contra! hn
    have hl := Nat.mul_le_mul_left (2^b) hn
    omega

-- A contracting coefficient excludes strict growth by integrality.
theorem nonincrease (a b n u m : ℕ) (h : n+1 = 2^a*u)
    (g : 3^a*u = 2^b*m+1) (hc : 3^a ≤ 2^(a+b)) :
    run b (run a n) ≤ n := by
  rw [block a b n u m h g]
  have e : 2^(a+b)*u = 2^b*(n+1) := by rw [h, pow_add]; ring
  have hl := Nat.mul_le_mul_right u hc
  rw [g, e] at hl
  by_contra! hmn
  have hg := Nat.mul_le_mul_left (2^b) (show n+1 ≤ m by omega)
  omega

theorem class_three (k : ℕ) : run 4 (16*k+3) < 16*k+3 := by
  have h := block 2 2 (16*k+3) (4*k+1) (9*k+2) (by ring) (by ring)
  change run 2 (run 2 (16*k+3)) < 16*k+3
  omega

#print axioms tri_factor
#print axioms odd_prefix
#print axioms even_prefix
#print axioms block
#print axioms descent_iff
#print axioms nonincrease
#print axioms class_three
end CRF.Block29
