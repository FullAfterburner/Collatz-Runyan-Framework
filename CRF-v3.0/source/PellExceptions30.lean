import PellHorizon30
namespace CRF.Pell30

def Delayed (m : Nat) := ∀ k, k ≤ 3*m → 2^k ≤ 3^(odds m k)
def NoEarlyDrop (m : Nat) := ∀ k, k ≤ 3*m → A m ≤ afterSteps k (A m)

theorem early_obstruction (m : Nat) (h : NoEarlyDrop m) : Delayed m := by
  intro k hk
  by_cases e : m = 0
  · have z : k = 0 := by omega
    subst k
    exact Nat.pow_pos (by decide)
  exact Nat.le_of_not_gt (fun t => Nat.not_lt_of_ge (h k hk)
    (horizon_drop m k (by omega) hk t))

theorem exception_block (P : Nat → Prop) (h : ∀ m, P m → Delayed m)
    (b j : Nat) (hj : 0 < j) (hb : 8*j ≤ 3*b) :
    3*32^j*window b (mark P) (2^(8*j)) ≤ 2*6561^j := by
  let k := 8*j
  let g := fun i => if 2^k ≤ 3^(odds i k) then 1 else 0
  have aux (l : Nat) : window b (mark P) l ≤ window b g l := by
    induction l with
    | zero => exact Nat.le_refl _
    | succ l ih =>
      rw [window,window]
      apply Nat.add_le_add ih
      unfold mark
      split
      next hp =>
        have u := h (b+l) hp k (by unfold k; omega)
        simp [g,u]
      next => exact Nat.zero_le _
  exact Nat.le_trans (Nat.mul_le_mul_left _ (aux (2^k))) (eight_block_bound b j hj)

theorem delayed_block (b j : Nat) (hj : 0 < j) (hb : 8*j ≤ 3*b) :
    3*32^j*window b (mark Delayed) (2^(8*j)) ≤ 2*6561^j :=
  exception_block _ (fun _ h => h) b j hj hb

theorem no_early_block (b j : Nat) (hj : 0 < j) (hb : 8*j ≤ 3*b) :
    3*32^j*window b (mark NoEarlyDrop) (2^(8*j)) ≤ 2*6561^j :=
  exception_block _ early_obstruction b j hj hb

theorem delayed_density : UniformZero Delayed := by
  intro q hq
  refine ⟨2*q*(27*q+2^(8*(10*q)))+1, ?_⟩
  intro b n hn
  exact linear_test Delayed q hq (fun m hm h => h _ (by omega)) b n hn

end CRF.Pell30
#print axioms CRF.Pell30.early_obstruction
#print axioms CRF.Pell30.exception_block
#print axioms CRF.Pell30.delayed_block
#print axioms CRF.Pell30.no_early_block
#print axioms CRF.Pell30.delayed_density
