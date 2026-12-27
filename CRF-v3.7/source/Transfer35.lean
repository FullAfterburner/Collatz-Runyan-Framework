import Renewal35
namespace CollatzRunyan.GeometricSpectral
set_option autoImplicit false
open Finset
open scoped Classical

noncomputable def endpoints35 (k : ℕ) :=
  (late34 k (2*k)).image (shortcutOrbit (2*k))

noncomputable def mass35 (k y : ℕ) :=
  ((late34 k (2*k)).filter fun n => shortcutOrbit (2*k) n = y).card

noncomputable def gate35 (t y : ℕ) : ℕ := if Alive35 t y then 1 else 0

theorem endpoint_cap35 (k y : ℕ) (hy : y ∈ endpoints35 k) : 0 < y ∧ y ≤ 4^k := by
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hy
  obtain ⟨_,hp,he,_⟩ := mem_filter.mp hn
  exact ⟨orbit_positive35 _ _ hp, le_of_not_gt fun h => he ⟨2*k,le_rfl,h⟩⟩

theorem late_filter35 (k t : ℕ) :
    late34 k (2*k+t) =
      (late34 k (2*k)).filter (fun n => Alive35 t (shortcutOrbit (2*k) n)) := by
  ext n
  simp only [late34, mem_filter, ← show ∀ s m, Alive35 s m ↔ ∀ j ≤ s, shortcutOrbit j m ≠ 1
    from fun _ _ => Iff.rfl, alive_split35, and_assoc]

theorem transfer35 (k t : ℕ) :
    (late34 k (2*k+t)).card =
      ∑ y ∈ endpoints35 k, mass35 k y * gate35 t y := by
  rw [late_filter35]
  have hb := Finset.sum_boole (α := ℕ) (fun n => Alive35 t (shortcutOrbit (2*k) n)) (late34 k (2*k))
  rw [Nat.cast_id] at hb
  rw [← hb]
  have h : ∀ n ∈ late34 k (2*k), shortcutOrbit (2*k) n ∈ endpoints35 k :=
    fun n hn => mem_image_of_mem _ hn
  change (∑ n ∈ late34 k (2*k), gate35 t (shortcutOrbit (2*k) n)) = _
  rw [← sum_fiberwise_of_maps_to h]
  apply sum_congr rfl
  intro y _
  rw [← smul_eq_mul (mass35 k y)]
  unfold mass35
  rw [← sum_const]
  apply sum_congr rfl
  intro n hn
  rw [(mem_filter.mp hn).2]

theorem energy35 (k : ℕ) :
    (late34 k ((k+1)^2)).card ^ 2 ≤
      (∑ y ∈ endpoints35 k, mass35 k y ^ 2) *
      ∑ y ∈ endpoints35 k, gate35 (k^2+1) y ^ 2 := by
  rw [show (k+1)^2 = 2*k+(k^2+1) by ring, transfer35]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

end CollatzRunyan.GeometricSpectral
