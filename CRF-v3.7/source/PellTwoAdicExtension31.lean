import PellIsometry31
namespace CRF.Pell31
open CRF.Pell30

@[ext] structure Z where
  digit : Nat → Nat
  bound : ∀ k, digit k < 2^k
  compat : ∀ k, digit (k+1) % 2^k = digit k

def embed (x : Nat) : Z :=
  ⟨fun k => x % 2^k, fun _ => Nat.mod_lt _ (Nat.pow_pos (by decide)), fun k => lower k x⟩

def lift (f : Nat → Nat) (h : Strides f) : Z → Z := fun x =>
  ⟨fun k => f (x.digit k) % 2^k, fun _ => Nat.mod_lt _ (Nat.pow_pos (by decide)), by
    intro k
    rw [lower, reduce h k (x.digit (k+1)), x.compat]⟩

def nh := lift N ns
def ah := lift A av

def Compatible (F : Z → Z) := ∀ k x y, x.digit k = y.digit k → (F x).digit k = (F y).digit k
def Continuous2 (F : Z → Z) := ∀ x : Z, ∀ k, ∃ r, ∀ y : Z,
  x.digit r = y.digit r → (F x).digit k = (F y).digit k

theorem lift_embed {f : Nat → Nat} (h : Strides f) (x : Nat) :
    lift f h (embed x) = embed (f x) := by
  apply Z.ext
  funext k
  exact (reduce h k x).symm

theorem continuous_lift {f : Nat → Nat} (h : Strides f) : Continuous2 (lift f h) := by
  intro x k
  exact ⟨k, fun y e => congrArg (fun n => f n % 2^k) e⟩

theorem project (x : Z) {r k : Nat} (e : k ≤ r) : x.digit r % 2^k = x.digit k := by
  induction r with
  | zero =>
    have : k = 0 := by omega
    subst k; exact Nat.mod_eq_of_lt (x.bound _)
  | succ r ih =>
    by_cases t : k = r+1
    · subst k; exact Nat.mod_eq_of_lt (x.bound _)
    have le : k ≤ r := by omega
    rw [← Nat.mod_mod_of_dvd (x.digit (r+1)) (Nat.pow_dvd_pow 2 le), x.compat, ih le]

theorem unique_lift {f : Nat → Nat} (h : Strides f) {F : Z → Z}
    (c : Continuous2 F) (extn : ∀ m, F (embed m) = embed (f m)) : F = lift f h := by
  funext x
  apply Z.ext
  funext k
  obtain ⟨r,hr⟩ := c x k
  have b := hr (embed (x.digit (r+k))) (project x (by omega : r ≤ r+k)).symm
  rw [extn] at b
  exact b.trans (same h (by rw [project x (by omega : k ≤ r+k), Nat.mod_eq_of_lt (x.bound k)] : x.digit (r+k)%2^k = x.digit k%2^k))

theorem nh_iso (x y : Z) (k : Nat) :
    (nh x).digit k = (nh y).digit k ↔ x.digit k = y.digit k := by
  have e := nIso k (x.digit k) (y.digit k)
  rw [Nat.mod_eq_of_lt (x.bound k), Nat.mod_eq_of_lt (y.bound k)] at e
  exact e
end CRF.Pell31
