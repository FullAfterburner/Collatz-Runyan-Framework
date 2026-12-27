import Late34
namespace CollatzRunyan.GeometricSpectral
set_option autoImplicit false

def Alive35 (t n : ℕ) : Prop := ∀ j ≤ t, shortcutOrbit j n ≠ 1

theorem alive_split35 (s t n : ℕ) :
    Alive35 (s+t) n ↔ Alive35 s n ∧ Alive35 t (shortcutOrbit s n) := by
  constructor
  · intro h
    refine ⟨fun j hj => h j (by omega), ?_⟩
    intro j hj
    rw [← shortcut_add34]
    exact h _ (by omega)
  · rintro ⟨h,g⟩ j hj
    by_cases b : j ≤ s
    · exact h j b
    have e := g (j-s) (by omega)
    rwa [← shortcut_add34, Nat.add_sub_of_le (by omega : s ≤ j)] at e

theorem parity_transfer35 (s t r q : ℕ) :
    Alive35 (s+t) (r+2^s*q) ↔ Alive35 s (r+2^s*q) ∧
      Alive35 t (shortcutOrbit s r + 3^shortcutOddCount s r * q) := by
  rw [alive_split35, (binary_cylinder_affine s r q).1]

/-- Successful descent may use less than the allocated budget. -/
def Drop35 (j n : ℕ) : Prop :=
  ∃ t ≤ 2*j+3, shortcutOrbit t n < 2^(j+1)

theorem orbit_positive35 (t n : ℕ) (hn : 0 < n) : 0 < shortcutOrbit t n := by
  induction t generalizing n with
  | zero => exact hn
  | succ t ih =>
    rw [shortcutOrbit]
    apply ih
    unfold shortcut
    split <;> omega

theorem delayed_scale35 (k n : ℕ) (hp : 0 < n) (hn : n < 2^(k+1))
    (h : Alive35 ((k+1)^2) n) :
    ∃ j < k, ∃ s, s + (j+2)^2 ≤ (k+1)^2 ∧
      2^(j+1) ≤ shortcutOrbit s n ∧ shortcutOrbit s n < 2^(j+2) ∧
      ¬ Drop35 j (shortcutOrbit s n) := by
  induction k generalizing n with
  | zero =>
    norm_num at hn
    exact False.elim (h 0 (by omega) (by rw [shortcutOrbit]; omega))
  | succ k ih =>
    by_cases d : Drop35 k n
    · obtain ⟨t,ht,lt⟩ := d
      have budget : t + (k+1)^2 ≤ (k+1+1)^2 := by nlinarith
      have a : Alive35 (t+(k+1)^2) n := fun i hi => h i (hi.trans budget)
      obtain ⟨j,hj,s,b,l,u,g⟩ := ih _ (orbit_positive35 t n hp) lt ((alive_split35 _ _ _).mp a).2
      refine ⟨j,by omega,t+s,by omega,?_⟩
      rw [shortcut_add34]
      exact ⟨l,u,g⟩
    · have l : 2^(k+1) ≤ n := by
        by_contra! b
        exact d ⟨0,by omega,b⟩
      exact ⟨k,by omega,0,by simp,l,hn,d⟩

end CollatzRunyan.GeometricSpectral
