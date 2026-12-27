import Bands35
namespace CollatzRunyan.GeometricSpectral
open Finset
open scoped Classical
set_option autoImplicit false

-- Statement model of Lech Mazur's Positive Lower Density of Collatz
-- Predecessors v1.1. No external proof or new axiom is imported.
def ordinary36 (n : ℕ) := if Even n then n / 2 else 3 * n + 1
def reaches36 (n a : ℕ) : Prop := ∃ m : ℕ, ordinary36^[m] n = a
noncomputable def predCount36 (a X : ℕ) :=
  Nat.count (fun n => 0 < n ∧ reaches36 n a) X

def Mazur36 : Prop := ∀ a : ℕ, 0 < a → ¬ 3 ∣ a →
  ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, c * (X : ℝ) ≤ predCount36 a X

theorem step36 (n : ℕ) : ordinary36 n = step n := by
  simp [ordinary36, step, Nat.even_iff]

theorem iterate36 (m n : ℕ) : ordinary36^[m] n = orbit m n := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, ih, step36, orbit]

theorem basin36 (n : ℕ) : reaches36 n 1 ↔ Basin n := by
  simp only [reaches36, Basin, iterate36]

theorem pred_le_missing36 (a k : ℕ) (ha : Missing a) :
    predCount36 a (2^k) ≤ (missingBlock34 k).card := by
  unfold predCount36
  rw [Nat.count_eq_card_filter_range]
  apply card_le_card
  intro n hn
  obtain ⟨hr,hp,m,hm⟩ := mem_filter.mp hn
  rw [iterate36] at hm
  exact mem_filter.mpr ⟨hr,hp,(missing_orbit_iff m n).mp (by rw [hm]; exact ha)⟩

theorem amplification36 (external : Mazur36) (bad : ¬ Converges) :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∀ k ≥ K,
      c * (2 : ℝ)^k ≤ (missingBlock34 k).card := by
  rw [converges_iff_no_positive_missing] at bad
  push_neg at bad
  obtain ⟨a,hp,hm,h3⟩ := missing_seed_nonmultiple_three bad
  obtain ⟨c,hc,K,h⟩ := external a hp (by omega)
  refine ⟨c,hc,K,?_⟩
  intro k hk
  have b := (h (2^k) (hk.trans (Nat.lt_two_pow_self.le))).trans
    (Nat.cast_le.mpr (pred_le_missing36 a k hm))
  push_cast at b
  exact b

end CollatzRunyan.GeometricSpectral
