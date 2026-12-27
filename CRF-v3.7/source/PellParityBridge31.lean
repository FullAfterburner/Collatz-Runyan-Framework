import PellDistanceFactorization31
namespace CRF.Pell31
open CRF.Pell30

def stream (x : Z) (i : Nat) := bitAt (A (x.digit (i+1))) i

theorem representative (x : Z) {k i : Nat} (h : i < k) :
    stream x i = bitAt (A (x.digit k)) i := by
  have a := rigidity_bit_multiple (x.digit k % 2^(i+1)) (i+1)
    (x.digit k / 2^(i+1)) i (by omega) (by omega)
  rw [Nat.mod_add_div, project x (by omega : i+1 ≤ k)] at a
  exact a

theorem stream_embed (m i : Nat) : stream (embed m) i = bitAt (A m) i := by
  have a := rigidity_bit_multiple (m % 2^(i+1)) (i+1) (m / 2^(i+1)) i (by omega) (by omega)
  rw [Nat.mod_add_div] at a
  exact a

theorem prefix_pair (x y : Z) (k : Nat) (hk : 1 ≤ k) :
    (∀ i, i < k → stream x i = stream y i) ↔
    y.digit k = x.digit k ∨ y.digit k = (R x).digit k := by
  change _ ↔ y.digit k = x.digit k ∨ y.digit k = mirror21 k (x.digit k)
  rw [← pair_exact21 hk (x.bound k) (y.bound k)]
  constructor
  · intro h i hi
    exact (representative y hi).symm.trans ((h i hi).symm.trans (representative x hi))
  · intro h i hi
    exact (representative x hi).trans ((h i hi).symm.trans (representative y hi).symm)

theorem stream_pair (x y : Z) : stream x = stream y ↔ y = x ∨ y = R x := by
  constructor
  · intro e
    have a (k) (hk : 1 ≤ k) := (prefix_pair x y k hk).mp (by rw [e]; intros; rfl)
    by_cases p : y.digit 1 = x.digit 1
    · left; apply Z.ext; funext k
      by_cases h : k = 0
      · subst k; have := x.bound 0; have := y.bound 0; omega
      rcases a k (by omega) with b|b
      · exact b
      · exact (flip x ((down b (by omega : 1 ≤ k)).symm.trans p)).elim
    · right; apply Z.ext; funext k
      by_cases h : k = 0
      · subst k; have := (R x).bound 0; have := y.bound 0; omega
      rcases a k (by omega) with b|b
      · exact (p (down b (by omega))).elim
      · exact b
  · rintro (e|e) <;> funext i <;> apply (prefix_pair x y (i+1) (by omega)).mpr _ i (by omega)
    · left; rw [e]
    · right; rw [e]

theorem bridge (x y : Z) : stream x = stream y ↔ ah x = ah y := by
  exact (stream_pair x y).trans ((fibers y x).symm.trans eq_comm)
end CRF.Pell31
