import PellSurplus30
namespace CRF.Pell30
set_option exponentiation.threshold 2048

def frontWord (s i : Nat) := if i < s then 1 else 0

theorem front_count {m k s : Nat} (h : matchesWord (frontWord s) k m) :
    ∀ i, i ≤ k → odds m i = min i s := by
  intro i hi
  induction i with
  | zero => simp [odds,window]
  | succ i ih =>
    have g : odds m (i+1) = odds m i + bitAt (A m) i := by
      unfold odds; rw [window,Nat.zero_add]
    rw [g,ih (by omega),h i (by omega)]
    unfold frontWord
    split <;> omega

def ScorePositive (m k : Nat) :=
  ∀ i, 0 < i → i ≤ k → 306*i < 485*odds m i

theorem front_positive {m k s : Nat} (h : matchesWord (frontWord s) k m)
    (e : 306*k < 485*s) : ScorePositive m k := by
  intro i hi u
  rw [front_count h i u]
  omega

theorem exact_prefix_score (m k : Nat) (hk : k < 1539) :
    Alive m k ↔ ScorePositive m k := alive_surplus m k hk

theorem blind_cross {m : Nat} (h : matchesWord (frontWord 971) 1539 m) :
    ScorePositive m 1539 ∧ Alive m 1538 ∧
    485*odds m 1539 = 306*1539+1 ∧ 3^(odds m 1539) < 2^1539 := by
  have a := front_positive h sharp_failure.1
  refine ⟨a,(exact_prefix_score m 1538 (by decide)).mpr ?_,?_⟩
  · exact fun i hi u => a i hi (by omega)
  · rw [front_count h 1539 (by decide)]
    exact ⟨by decide, sharp_failure.2⟩

theorem blind_windows (b p : Nat) (hp : p < 2) :
    ∃ m, b ≤ m ∧ m < b+2^1539 ∧ m%2=p ∧ ScorePositive m 1539 ∧
      Alive m 1538 ∧ 485*odds m 1539 = 306*1539+1 ∧ 3^(odds m 1539) < 2^1539 := by
  obtain ⟨m,l,u,r,h,_⟩ := one_per_parity (frontWord 971) (by decide) 1539
    (by decide) (by intro i _; unfold frontWord; split <;> decide) b p hp
  exact ⟨m,l,u,r,blind_cross h⟩

theorem blind_descent (b : Nat) :
    ∃ m, b ≤ m ∧ 1539 ≤ 3*m ∧ ScorePositive m 1539 ∧ Alive m 1538 ∧
      3^(odds m 1539) < 2^1539 ∧ afterSteps 1539 (A m) < A m := by
  obtain ⟨m,l,_,_,s,a,_,t⟩ := blind_windows (b+513) 0 (by decide)
  exact ⟨m,by omega,by omega,s,a,t,horizon_drop m _ (by omega) (by omega) t⟩

end CRF.Pell30
#print axioms CRF.Pell30.front_count
#print axioms CRF.Pell30.front_positive
#print axioms CRF.Pell30.exact_prefix_score
#print axioms CRF.Pell30.blind_cross
#print axioms CRF.Pell30.blind_windows
#print axioms CRF.Pell30.blind_descent
