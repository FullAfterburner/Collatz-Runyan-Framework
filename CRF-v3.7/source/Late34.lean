import ExitCount34
namespace CollatzRunyan.GeometricSpectral
set_option autoImplicit false

noncomputable def missingBlock34 (k : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (2^k)).filter fun n => 0 < n ∧ Missing n

/-- Starts not escaping early and not hitting the anchor through L.
After time 2k no upper spatial cut is imposed. -/
noncomputable def late34 (k L : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (2^k)).filter fun n =>
    0 < n ∧ ¬ Escapes34 k n ∧ ∀ j ≤ L, shortcutOrbit j n ≠ 1

theorem split34 (k L : ℕ) :
    missingBlock34 k ⊆ exits34 k ∪ late34 k L := by
  classical
  intro n hn
  obtain ⟨hr,hp,hm⟩ := Finset.mem_filter.mp hn
  apply Finset.mem_union.mpr
  by_cases he : Escapes34 k n
  · exact Or.inl (Finset.mem_filter.mpr ⟨hr,he⟩)
  right
  apply Finset.mem_filter.mpr
  refine ⟨hr,hp,he,?_⟩
  intro j _ hj
  apply hm
  apply (shortcut_orbit_basin_iff j n).mp
  rw [hj]
  exact basin_one

theorem late_bound34 (k L : ℕ) :
    (missingBlock34 k).card * 64^k ≤ 4 * 90^k + (late34 k L).card * 64^k := by
  have h := (Finset.card_le_card (split34 k L)).trans (Finset.card_union_le _ _)
  apply (Nat.mul_le_mul_right (64^k) h).trans
  rw [add_mul]
  exact Nat.add_le_add_right (exit_count34 k) _

end CollatzRunyan.GeometricSpectral
