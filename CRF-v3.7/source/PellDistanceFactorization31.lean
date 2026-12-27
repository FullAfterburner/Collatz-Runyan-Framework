import PellFiberClassification31
namespace CRF.Pell31

-- A positive code d denotes 1/d. Code 0 denotes distance zero.
-- This encoding preserves multiplication, including a zero factor.
def MetricCode (x y : Z) (d : Nat) :=
  (x = y ∧ d = 0) ∨ ∃ n, d = 2^n ∧ x.digit n = y.digit n ∧
    x.digit (n+1) ≠ y.digit (n+1)

theorem first_mismatch (x y : Z) (k : Nat) (e : x.digit k ≠ y.digit k) :
    ∃ n, x.digit n = y.digit n ∧ x.digit (n+1) ≠ y.digit (n+1) := by
  induction k with
  | zero => have := x.bound 0; have := y.bound 0; omega
  | succ k ih =>
    by_cases h : x.digit k = y.digit k
    · exact ⟨k,h,e⟩
    · exact ih h

theorem metric_exists (x y : Z) : ∃ d, MetricCode x y d := by
  by_cases e : x = y
  · exact ⟨0,.inl ⟨e,rfl⟩⟩
  have t : ∃ k, x.digit k ≠ y.digit k := by
    apply Classical.byContradiction
    intro h
    apply e; apply Z.ext; funext k
    exact Classical.byContradiction (fun a => h ⟨k,a⟩)
  obtain ⟨k,h⟩ := t
  obtain ⟨n,a,b⟩ := first_mismatch x y k h
  exact ⟨2^n,.inr ⟨n,rfl,a,b⟩⟩

theorem down {x y : Z} {k r : Nat} (e : x.digit k = y.digit k) (le : r ≤ k) :
    x.digit r = y.digit r := by
  rw [← project x le, ← project y le, e]

theorem unique_code {x y : Z} {a b : Nat} (u : MetricCode x y a)
    (v : MetricCode x y b) : a = b := by
  rcases u with ⟨rfl,rfl⟩|⟨m,rfl,p,q⟩
  · rcases v with ⟨_,rfl⟩|⟨_,_,_,ne⟩
    · rfl
    · exact (ne rfl).elim
  rcases v with ⟨rfl,_⟩|⟨n,rfl,s,t⟩
  · exact (q rfl).elim
  have h : m = n := by
    have l : ¬ m+1 ≤ n := fun a => q (down s a)
    have r : ¬ n+1 ≤ m := fun a => t (down p a)
    omega
  rw [h]

noncomputable def D (x y : Z) := Classical.choose (metric_exists x y)
theorem code (x y : Z) : MetricCode x y (D x y) := Classical.choose_spec (metric_exists x y)

theorem unit {x y : Z} (e : x.digit 1 ≠ y.digit 1) : D x y = 1 := by
  apply unique_code (code x y)
  exact .inr ⟨0,rfl,by have := x.bound 0; have := y.bound 0; omega,e⟩

theorem side {x y : Z} (e : x.digit 1 = y.digit 1) : D (ah x) (ah y) = D x y := by
  apply unique_code (code _ _)
  rcases code x y with ⟨eq,z⟩|⟨n,d,p,q⟩
  · exact .inl ⟨congrArg ah eq,z⟩
  · exact .inr ⟨n,d,(iso_side _ _ e n).mpr p,fun a => q ((iso_side _ _ e _).mp a)⟩

theorem distance_product (x y : Z) : D (ah x) (ah y) = D x y * D x (R y) := by
  by_cases e : x.digit 1 = y.digit 1
  · have t : x.digit 1 ≠ (R y).digit 1 := by rw [e]; exact Ne.symm (flip y)
    rw [side e,unit t,Nat.mul_one]
  · rw [unit e,Nat.one_mul,← side (other _ _ e),reflected_A]
end CRF.Pell31
