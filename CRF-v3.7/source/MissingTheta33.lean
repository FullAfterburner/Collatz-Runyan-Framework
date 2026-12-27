import CRFGeometricSpectral

namespace CollatzRunyan.GeometricSpectral
set_option autoImplicit false

theorem theta_packing {ι : Type} [Fintype ι] (f : ι → ℕ)
    (hi : Function.Injective f) (hp : ∀ i, 0 < f i) (hm : ∀ i, Missing (f i))
    (t : ℝ) (ht : 0 < t) (hc : ∀ i, t * (f i : ℝ)^2 ≤ 1) :
    2 * Real.exp (-Real.pi) * Fintype.card ι ≤ missingTheta t := by
  classical
  let g := fun i => f i - 1
  have hg : ∀ i, g i + 1 = f i := fun i => Nat.sub_add_cancel (hp i)
  have inj : Function.Injective g := by
    intro i j h
    apply hi
    rw [← hg i, ← hg j, h]
  let w := gaussianWeight (Real.pi * t)
  let S := Finset.univ.image g
  have card : S.card = Fintype.card ι := Finset.card_image_of_injective _ inj
  have hs : Summable (missingWeight w) := gaussian_missing_summable _ (mul_pos Real.pi_pos ht)
  have bound : ∑ _i ∈ S, Real.exp (-Real.pi) ≤ ∑ i ∈ S, missingWeight w i := by
    apply Finset.sum_le_sum
    intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
    have h : ¬ Basin (f i) := hm i
    simp only [missingWeight, hg, if_neg h, w, gaussianWeight]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left (hc i) Real.pi_pos.le]
  have b := bound.trans (hs.sum_le_tsum S (fun i _ =>
    missingWeight_nonneg w (fun n _ => (gaussianWeight_pos _ n).le) i))
  rw [Finset.sum_const, card, nsmul_eq_mul] at b
  unfold missingTheta
  rw [mul_assoc, mul_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_left b (by norm_num)

theorem theta_doubling_log (n : ℕ) (hn : 0 < n) (hm : Missing n)
    (t : ℝ) (ht : 0 < t) (hsmall : t * (n : ℝ)^2 ≤ 1) :
    2 * Real.exp (-Real.pi) * Real.logb 4 (1 / (t * (n : ℝ)^2)) ≤ missingTheta t := by
  let x := 1 / (t * (n : ℝ)^2)
  have hx : 1 ≤ x := (le_div_iff₀ (by positivity : 0 < t * (n : ℝ)^2)).2 (by simpa)
  let L := Real.logb 4 x
  have hl : 0 ≤ L := Real.logb_nonneg (by norm_num) hx
  let f := fun i : Fin (⌊L⌋₊ + 1) => 2 ^ i.val * n
  have hi : Function.Injective f := by
    intro i j h
    apply Fin.ext
    exact (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).injective
      (Nat.eq_of_mul_eq_mul_right hn h)
  have hc : ∀ i, t * (f i : ℝ)^2 ≤ 1 := by
    intro i
    have h : (i.val : ℝ) ≤ L :=
      (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)).trans (Nat.floor_le hl)
    have p := (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 4)
      (show 0 < x by positivity)).mp h
    rw [Real.rpow_natCast, show (4 : ℝ) = 2^2 by norm_num, ← pow_mul, mul_comm, pow_mul] at p
    have q := (le_div_iff₀ (by positivity : 0 < t * (n : ℝ)^2)).mp p
    dsimp [f]
    push_cast
    linarith
  have b := theta_packing f hi (fun i => by dsimp [f]; positivity)
    (fun i => (missing_pow_two_iff _ n).2 hm) t ht hc
  rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at b
  exact le_trans (mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one L).le (by positivity)) b

end CollatzRunyan.GeometricSpectral
