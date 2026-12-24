import PellAdaptive30

namespace CRF.Pell30

theorem delay_rises {m s d : Nat} (w : matchesWord (frontWord s) d m)
    (sd : s ≤ d) (i : Nat) (hi : i < s) :
    afterSteps i (A m) < afterSteps (i+1) (A m) := by
  have h := w i (Nat.lt_of_lt_of_le hi sd)
  change afterSteps i (A m) % 2 = frontWord s i at h
  rw [frontWord, if_pos hi] at h
  rw [step_end]
  unfold step
  rw [if_neg (by omega : afterSteps i (A m) % 2 ≠ 0)]
  omega

theorem delay_exact {m s d : Nat} (w : matchesWord (frontWord s) d m)
    (sd : s ≤ d) (lo : 2^(d-1) ≤ 3^s) (hi : 3^s < 2^d) :
    Alive m (d-1) ∧ 3^(odds m d) < 2^d := by
  constructor
  · intro i h
    rw [front_count w i (by omega)]
    by_cases t : i ≤ s
    · rw [show min i s = i by omega]
      exact Nat.pow_le_pow_left (by decide : 2 ≤ 3) i
    · rw [show min i s = s by omega]
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) h) lo
  · rw [front_count w d (Nat.le_refl d), show min d s = s by omega]
    exact hi

theorem delay_window (s b p : Nat) (hs : 0 < s) (hp : p < 2) :
    ∃ m, b+s ≤ m ∧ m < b+s+2^(2*s) ∧ m%2 = p ∧
      (∀ i, i < s → afterSteps i (A m) < afterSteps (i+1) (A m)) ∧
      Alive m s ∧ 3^(odds m (2*s)) < 2^(2*s) ∧
      2*s ≤ 3*m ∧ afterSteps (2*s) (A m) < A m := by
  have bits : ∀ i, i < 2*s → frontWord s i < 2 := by
    intro i _
    unfold frontWord
    split <;> decide
  obtain ⟨m,l,u,r,w,_⟩ := one_per_parity (frontWord s)
    (by simp [frontWord, hs]) (2*s) (by omega) bits (b+s) p hp
  have c : 3^(odds m (2*s)) < 2^(2*s) := by
    rw [front_count w (2*s) (Nat.le_refl _), show min (2*s) s = s by omega,
      Nat.pow_mul]
    exact Nat.pow_lt_pow_left (by decide : 3 < 2^2) (Nat.ne_of_gt hs)
  refine ⟨m,l,u,r,delay_rises w (by omega),?_,c,by omega,
    horizon_drop m (2*s) (by omega) (by omega) c⟩
  intro i hi
  rw [front_count w i (by omega), show min i s = i by omega]
  exact Nat.pow_le_pow_left (by decide : 2 ≤ 3) i

end CRF.Pell30
