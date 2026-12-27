import MissingTheta33

namespace CollatzRunyan.GeometricSpectral
set_option autoImplicit false

theorem theta_second_child (a : ℕ) (ha : a % 3 ≠ 0) :
    ∃ y : ℕ, 0 < y ∧ y < 16*a ∧ y % 3 ≠ 0 ∧ shortcutOrbit 4 y = a := by
  have cases9 : a % 9 = 1 ∨ a % 9 = 2 ∨ a % 9 = 4 ∨ a % 9 = 5 ∨
      a % 9 = 7 ∨ a % 9 = 8 := by omega
  have key (r s : ℕ) (hr : a % 9 = r) (h : shortcutOrbit 4 s = r)
      (hc : shortcutOddCount 4 s = 1) (hs : 0 < s ∧ s < 16*r ∧ s % 3 ≠ 0) :
      ∃ y : ℕ, 0 < y ∧ y < 16*a ∧ y % 3 ≠ 0 ∧ shortcutOrbit 4 y = a := by
    refine ⟨s + 2^4 * (3 * (a / 9)), ?_, ?_, ?_, ?_⟩
    · omega
    · omega
    · omega
    · rw [(binary_cylinder_affine 4 s _).1, h, hc]
      omega
  rcases cases9 with h|h|h|h|h|h
  · exact key 1 4 h (by decide) (by decide) (by decide)
  · exact key 2 8 h (by decide) (by decide) (by decide)
  · exact key 4 20 h (by decide) (by decide) (by decide)
  · exact key 5 26 h (by decide) (by decide) (by decide)
  · exact key 7 37 h (by decide) (by decide) (by decide)
  · exact key 8 40 h (by decide) (by decide) (by decide)

theorem theta_binary_level (a : ℕ) (ha : 0 < a) (hm : Missing a) (h3 : a % 3 ≠ 0)
    (d : ℕ) : ∃ (ι : Type) (_ : Fintype ι) (f : ι → ℕ),
      Fintype.card ι = 2^d ∧ Function.Injective f ∧
      ∀ i, 0 < f i ∧ f i ≤ 16^d * a ∧ Missing (f i) ∧ f i % 3 ≠ 0 := by
  classical
  induction d with
  | zero =>
    exact ⟨Unit, inferInstance, fun _ => a, by simp, fun i j _ => Subsingleton.elim i j,
      fun _ => ⟨ha, by simp, hm, h3⟩⟩
  | succ d ih =>
    obtain ⟨ι, inst, f, card, inj, H⟩ := ih
    choose y hy using fun i => theta_second_child (f i) (H i).2.2.2
    let g : ι × Bool → ℕ := fun p => if p.2 then y p.1 else 16 * f p.1
    have G (p : ι × Bool) : 0 < g p ∧ g p ≤ 16 * f p.1 ∧ g p % 3 ≠ 0 ∧
        shortcutOrbit 4 (g p) = f p.1 := by
      rcases p with ⟨i, _|_⟩
      · have a1 := (H i).1
        have a3 := (H i).2.2.2
        change 0 < 16*f i ∧ 16*f i ≤ 16*f i ∧ 16*f i % 3 ≠ 0 ∧ shortcutOrbit 4 (16*f i) = f i
        refine ⟨by omega, le_rfl, by omega, ?_⟩
        simpa using (binary_cylinder_affine 4 0 (f i)).1.trans
          (show shortcutOrbit 4 0 + 3 ^ shortcutOddCount 4 0 * f i = f i by
            rw [show shortcutOrbit 4 0 = 0 by decide, show shortcutOddCount 4 0 = 0 by decide]
            simp)
      · exact ⟨(hy i).1, (hy i).2.1.le, (hy i).2.2⟩
    refine ⟨ι × Bool, inferInstance, g, by simp [card, pow_succ], ?_, ?_⟩
    · intro p q e
      have h := inj ((G p).2.2.2.symm.trans ((congrArg (shortcutOrbit 4) e).trans (G q).2.2.2))
      rcases p with ⟨i,b⟩
      rcases q with ⟨j,c⟩
      change i = j at h
      subst j
      have lt := (hy i).2.1
      cases b <;> cases c <;> simp [g] at e ⊢ <;> omega
    · intro p
      have b := (H p.1).2.1
      refine ⟨(G p).1, (G p).2.1.trans ?_, ?_, (G p).2.2.1⟩
      · rw [pow_succ', mul_assoc]
        exact Nat.mul_le_mul_left _ b
      · unfold Missing
        rw [← shortcut_orbit_basin_iff 4, (G p).2.2.2]
        exact (H p.1).2.2.1

theorem theta_inverse_power (a : ℕ) (ha : 0 < a) (hm : Missing a) (h3 : a % 3 ≠ 0)
    (d : ℕ) (t : ℝ) (ht : 0 < t) (h : t * (16^d * (a : ℝ))^2 ≤ 1) :
    2 * Real.exp (-Real.pi) * (2 : ℝ)^d ≤ missingTheta t := by
  obtain ⟨ι, inst, f, card, inj, H⟩ := theta_binary_level a ha hm h3 d
  have b := theta_packing f inj (fun i => (H i).1) (fun i => (H i).2.2.1) t ht
  rw [card, Nat.cast_pow, Nat.cast_ofNat] at b
  apply b
  intro i
  apply le_trans _ h
  have hi : (f i : ℝ) ≤ 16^d * (a : ℝ) := by exact_mod_cast (H i).2.1
  gcongr

end CollatzRunyan.GeometricSpectral
