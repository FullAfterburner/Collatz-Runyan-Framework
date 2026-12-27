import Cap64
namespace CRF.Block29
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096

theorem case27_29 (k : ℕ) (h : FirstCross29 27 k) : Pass29 27 k (min 39 k) := by
  have t0 : CheckedPrefix29 27 0 27 0 := by
    constructor
    · rfl
    · rfl
    · intro i hi
      omega
  have t1 : CheckedPrefix29 27 1 41 1 := extendChecked29 t0 41 1 (by decide) (by decide) (by decide)
  have t2 : CheckedPrefix29 27 2 62 2 := extendChecked29 t1 62 2 (by decide) (by decide) (by decide)
  have t3 : CheckedPrefix29 27 3 31 2 := extendChecked29 t2 31 2 (by decide) (by decide) (by decide)
  have t4 : CheckedPrefix29 27 4 47 3 := extendChecked29 t3 47 3 (by decide) (by decide) (by decide)
  have t5 : CheckedPrefix29 27 5 71 4 := extendChecked29 t4 71 4 (by decide) (by decide) (by decide)
  have t6 : CheckedPrefix29 27 6 107 5 := extendChecked29 t5 107 5 (by decide) (by decide) (by decide)
  have t7 : CheckedPrefix29 27 7 161 6 := extendChecked29 t6 161 6 (by decide) (by decide) (by decide)
  have t8 : CheckedPrefix29 27 8 242 7 := extendChecked29 t7 242 7 (by decide) (by decide) (by decide)
  have t9 : CheckedPrefix29 27 9 121 7 := extendChecked29 t8 121 7 (by decide) (by decide) (by decide)
  have t10 : CheckedPrefix29 27 10 182 8 := extendChecked29 t9 182 8 (by decide) (by decide) (by decide)
  have t11 : CheckedPrefix29 27 11 91 8 := extendChecked29 t10 91 8 (by decide) (by decide) (by decide)
  have t12 : CheckedPrefix29 27 12 137 9 := extendChecked29 t11 137 9 (by decide) (by decide) (by decide)
  have t13 : CheckedPrefix29 27 13 206 10 := extendChecked29 t12 206 10 (by decide) (by decide) (by decide)
  have t14 : CheckedPrefix29 27 14 103 10 := extendChecked29 t13 103 10 (by decide) (by decide) (by decide)
  have t15 : CheckedPrefix29 27 15 155 11 := extendChecked29 t14 155 11 (by decide) (by decide) (by decide)
  have t16 : CheckedPrefix29 27 16 233 12 := extendChecked29 t15 233 12 (by decide) (by decide) (by decide)
  have t17 : CheckedPrefix29 27 17 350 13 := extendChecked29 t16 350 13 (by decide) (by decide) (by decide)
  have t18 : CheckedPrefix29 27 18 175 13 := extendChecked29 t17 175 13 (by decide) (by decide) (by decide)
  have t19 : CheckedPrefix29 27 19 263 14 := extendChecked29 t18 263 14 (by decide) (by decide) (by decide)
  have t20 : CheckedPrefix29 27 20 395 15 := extendChecked29 t19 395 15 (by decide) (by decide) (by decide)
  have t21 : CheckedPrefix29 27 21 593 16 := extendChecked29 t20 593 16 (by decide) (by decide) (by decide)
  have t22 : CheckedPrefix29 27 22 890 17 := extendChecked29 t21 890 17 (by decide) (by decide) (by decide)
  have t23 : CheckedPrefix29 27 23 445 17 := extendChecked29 t22 445 17 (by decide) (by decide) (by decide)
  have t24 : CheckedPrefix29 27 24 668 18 := extendChecked29 t23 668 18 (by decide) (by decide) (by decide)
  have t25 : CheckedPrefix29 27 25 334 18 := extendChecked29 t24 334 18 (by decide) (by decide) (by decide)
  have t26 : CheckedPrefix29 27 26 167 18 := extendChecked29 t25 167 18 (by decide) (by decide) (by decide)
  have t27 : CheckedPrefix29 27 27 251 19 := extendChecked29 t26 251 19 (by decide) (by decide) (by decide)
  have t28 : CheckedPrefix29 27 28 377 20 := extendChecked29 t27 377 20 (by decide) (by decide) (by decide)
  have t29 : CheckedPrefix29 27 29 566 21 := extendChecked29 t28 566 21 (by decide) (by decide) (by decide)
  have t30 : CheckedPrefix29 27 30 283 21 := extendChecked29 t29 283 21 (by decide) (by decide) (by decide)
  have t31 : CheckedPrefix29 27 31 425 22 := extendChecked29 t30 425 22 (by decide) (by decide) (by decide)
  have t32 : CheckedPrefix29 27 32 638 23 := extendChecked29 t31 638 23 (by decide) (by decide) (by decide)
  have t33 : CheckedPrefix29 27 33 319 23 := extendChecked29 t32 319 23 (by decide) (by decide) (by decide)
  have t34 : CheckedPrefix29 27 34 479 24 := extendChecked29 t33 479 24 (by decide) (by decide) (by decide)
  have t35 : CheckedPrefix29 27 35 719 25 := extendChecked29 t34 719 25 (by decide) (by decide) (by decide)
  have t36 : CheckedPrefix29 27 36 1079 26 := extendChecked29 t35 1079 26 (by decide) (by decide) (by decide)
  have t37 : CheckedPrefix29 27 37 1619 27 := extendChecked29 t36 1619 27 (by decide) (by decide) (by decide)
  have t38 : CheckedPrefix29 27 38 2429 28 := extendChecked29 t37 2429 28 (by decide) (by decide) (by decide)
  have t39 : CheckedPrefix29 27 39 3644 29 := extendChecked29 t38 3644 29 (by decide) (by decide) (by decide)
  have t40 : CheckedPrefix29 27 40 1822 29 := extendChecked29 t39 1822 29 (by decide) (by decide) (by decide)
  have t41 : CheckedPrefix29 27 41 911 29 := extendChecked29 t40 911 29 (by decide) (by decide) (by decide)
  have t42 : CheckedPrefix29 27 42 1367 30 := extendChecked29 t41 1367 30 (by decide) (by decide) (by decide)
  have t43 : CheckedPrefix29 27 43 2051 31 := extendChecked29 t42 2051 31 (by decide) (by decide) (by decide)
  have t44 : CheckedPrefix29 27 44 3077 32 := extendChecked29 t43 3077 32 (by decide) (by decide) (by decide)
  have t45 : CheckedPrefix29 27 45 4616 33 := extendChecked29 t44 4616 33 (by decide) (by decide) (by decide)
  have t46 : CheckedPrefix29 27 46 2308 33 := extendChecked29 t45 2308 33 (by decide) (by decide) (by decide)
  have t47 : CheckedPrefix29 27 47 1154 33 := extendChecked29 t46 1154 33 (by decide) (by decide) (by decide)
  have t48 : CheckedPrefix29 27 48 577 33 := extendChecked29 t47 577 33 (by decide) (by decide) (by decide)
  have t49 : CheckedPrefix29 27 49 866 34 := extendChecked29 t48 866 34 (by decide) (by decide) (by decide)
  have t50 : CheckedPrefix29 27 50 433 34 := extendChecked29 t49 433 34 (by decide) (by decide) (by decide)
  have t51 : CheckedPrefix29 27 51 650 35 := extendChecked29 t50 650 35 (by decide) (by decide) (by decide)
  have t52 : CheckedPrefix29 27 52 325 35 := extendChecked29 t51 325 35 (by decide) (by decide) (by decide)
  have t53 : CheckedPrefix29 27 53 488 36 := extendChecked29 t52 488 36 (by decide) (by decide) (by decide)
  have t54 : CheckedPrefix29 27 54 244 36 := extendChecked29 t53 244 36 (by decide) (by decide) (by decide)
  have t55 : CheckedPrefix29 27 55 122 36 := extendChecked29 t54 122 36 (by decide) (by decide) (by decide)
  have t56 : CheckedPrefix29 27 56 61 36 := extendChecked29 t55 61 36 (by decide) (by decide) (by decide)
  have t57 : CheckedPrefix29 27 57 92 37 := extendChecked29 t56 92 37 (by decide) (by decide) (by decide)
  have t58 : CheckedPrefix29 27 58 46 37 := extendChecked29 t57 46 37 (by decide) (by decide) (by decide)
  have t59 : CheckedPrefix29 27 59 23 37 := extendChecked29 t58 23 37 (by decide) (by decide) (by decide)
  have first : FirstCross29 27 59 := by
    refine ⟨?_, t59.safe⟩
    rw [t59.count]
    decide
  have same := cross_unique29 h first
  subst k
  obtain ⟨ev13, ev25, ev28, ev34, ev37⟩ := recordedEnvelope29
  have ok : Pass29 27 59 17 := by
    refine ⟨2401888, ?_, ?_⟩
    · unfold Credit29
      rw [t17.count, t17.endpoint, ev13]
      decide
    · rw [t59.count, t17.count, ev37]
      decide
  exact pass_mono29 first (by decide : 17 ≤ min 39 59) (min_le_right _ _) ok

theorem case31_29 (k : ℕ) (h : FirstCross29 31 k) : Pass29 31 k (min 39 k) := by
  have t0 : CheckedPrefix29 31 0 31 0 := by
    constructor
    · rfl
    · rfl
    · intro i hi
      omega
  have t1 : CheckedPrefix29 31 1 47 1 := extendChecked29 t0 47 1 (by decide) (by decide) (by decide)
  have t2 : CheckedPrefix29 31 2 71 2 := extendChecked29 t1 71 2 (by decide) (by decide) (by decide)
  have t3 : CheckedPrefix29 31 3 107 3 := extendChecked29 t2 107 3 (by decide) (by decide) (by decide)
  have t4 : CheckedPrefix29 31 4 161 4 := extendChecked29 t3 161 4 (by decide) (by decide) (by decide)
  have t5 : CheckedPrefix29 31 5 242 5 := extendChecked29 t4 242 5 (by decide) (by decide) (by decide)
  have t6 : CheckedPrefix29 31 6 121 5 := extendChecked29 t5 121 5 (by decide) (by decide) (by decide)
  have t7 : CheckedPrefix29 31 7 182 6 := extendChecked29 t6 182 6 (by decide) (by decide) (by decide)
  have t8 : CheckedPrefix29 31 8 91 6 := extendChecked29 t7 91 6 (by decide) (by decide) (by decide)
  have t9 : CheckedPrefix29 31 9 137 7 := extendChecked29 t8 137 7 (by decide) (by decide) (by decide)
  have t10 : CheckedPrefix29 31 10 206 8 := extendChecked29 t9 206 8 (by decide) (by decide) (by decide)
  have t11 : CheckedPrefix29 31 11 103 8 := extendChecked29 t10 103 8 (by decide) (by decide) (by decide)
  have t12 : CheckedPrefix29 31 12 155 9 := extendChecked29 t11 155 9 (by decide) (by decide) (by decide)
  have t13 : CheckedPrefix29 31 13 233 10 := extendChecked29 t12 233 10 (by decide) (by decide) (by decide)
  have t14 : CheckedPrefix29 31 14 350 11 := extendChecked29 t13 350 11 (by decide) (by decide) (by decide)
  have t15 : CheckedPrefix29 31 15 175 11 := extendChecked29 t14 175 11 (by decide) (by decide) (by decide)
  have t16 : CheckedPrefix29 31 16 263 12 := extendChecked29 t15 263 12 (by decide) (by decide) (by decide)
  have t17 : CheckedPrefix29 31 17 395 13 := extendChecked29 t16 395 13 (by decide) (by decide) (by decide)
  have t18 : CheckedPrefix29 31 18 593 14 := extendChecked29 t17 593 14 (by decide) (by decide) (by decide)
  have t19 : CheckedPrefix29 31 19 890 15 := extendChecked29 t18 890 15 (by decide) (by decide) (by decide)
  have t20 : CheckedPrefix29 31 20 445 15 := extendChecked29 t19 445 15 (by decide) (by decide) (by decide)
  have t21 : CheckedPrefix29 31 21 668 16 := extendChecked29 t20 668 16 (by decide) (by decide) (by decide)
  have t22 : CheckedPrefix29 31 22 334 16 := extendChecked29 t21 334 16 (by decide) (by decide) (by decide)
  have t23 : CheckedPrefix29 31 23 167 16 := extendChecked29 t22 167 16 (by decide) (by decide) (by decide)
  have t24 : CheckedPrefix29 31 24 251 17 := extendChecked29 t23 251 17 (by decide) (by decide) (by decide)
  have t25 : CheckedPrefix29 31 25 377 18 := extendChecked29 t24 377 18 (by decide) (by decide) (by decide)
  have t26 : CheckedPrefix29 31 26 566 19 := extendChecked29 t25 566 19 (by decide) (by decide) (by decide)
  have t27 : CheckedPrefix29 31 27 283 19 := extendChecked29 t26 283 19 (by decide) (by decide) (by decide)
  have t28 : CheckedPrefix29 31 28 425 20 := extendChecked29 t27 425 20 (by decide) (by decide) (by decide)
  have t29 : CheckedPrefix29 31 29 638 21 := extendChecked29 t28 638 21 (by decide) (by decide) (by decide)
  have t30 : CheckedPrefix29 31 30 319 21 := extendChecked29 t29 319 21 (by decide) (by decide) (by decide)
  have t31 : CheckedPrefix29 31 31 479 22 := extendChecked29 t30 479 22 (by decide) (by decide) (by decide)
  have t32 : CheckedPrefix29 31 32 719 23 := extendChecked29 t31 719 23 (by decide) (by decide) (by decide)
  have t33 : CheckedPrefix29 31 33 1079 24 := extendChecked29 t32 1079 24 (by decide) (by decide) (by decide)
  have t34 : CheckedPrefix29 31 34 1619 25 := extendChecked29 t33 1619 25 (by decide) (by decide) (by decide)
  have t35 : CheckedPrefix29 31 35 2429 26 := extendChecked29 t34 2429 26 (by decide) (by decide) (by decide)
  have t36 : CheckedPrefix29 31 36 3644 27 := extendChecked29 t35 3644 27 (by decide) (by decide) (by decide)
  have t37 : CheckedPrefix29 31 37 1822 27 := extendChecked29 t36 1822 27 (by decide) (by decide) (by decide)
  have t38 : CheckedPrefix29 31 38 911 27 := extendChecked29 t37 911 27 (by decide) (by decide) (by decide)
  have t39 : CheckedPrefix29 31 39 1367 28 := extendChecked29 t38 1367 28 (by decide) (by decide) (by decide)
  have t40 : CheckedPrefix29 31 40 2051 29 := extendChecked29 t39 2051 29 (by decide) (by decide) (by decide)
  have t41 : CheckedPrefix29 31 41 3077 30 := extendChecked29 t40 3077 30 (by decide) (by decide) (by decide)
  have t42 : CheckedPrefix29 31 42 4616 31 := extendChecked29 t41 4616 31 (by decide) (by decide) (by decide)
  have t43 : CheckedPrefix29 31 43 2308 31 := extendChecked29 t42 2308 31 (by decide) (by decide) (by decide)
  have t44 : CheckedPrefix29 31 44 1154 31 := extendChecked29 t43 1154 31 (by decide) (by decide) (by decide)
  have t45 : CheckedPrefix29 31 45 577 31 := extendChecked29 t44 577 31 (by decide) (by decide) (by decide)
  have t46 : CheckedPrefix29 31 46 866 32 := extendChecked29 t45 866 32 (by decide) (by decide) (by decide)
  have t47 : CheckedPrefix29 31 47 433 32 := extendChecked29 t46 433 32 (by decide) (by decide) (by decide)
  have t48 : CheckedPrefix29 31 48 650 33 := extendChecked29 t47 650 33 (by decide) (by decide) (by decide)
  have t49 : CheckedPrefix29 31 49 325 33 := extendChecked29 t48 325 33 (by decide) (by decide) (by decide)
  have t50 : CheckedPrefix29 31 50 488 34 := extendChecked29 t49 488 34 (by decide) (by decide) (by decide)
  have t51 : CheckedPrefix29 31 51 244 34 := extendChecked29 t50 244 34 (by decide) (by decide) (by decide)
  have t52 : CheckedPrefix29 31 52 122 34 := extendChecked29 t51 122 34 (by decide) (by decide) (by decide)
  have t53 : CheckedPrefix29 31 53 61 34 := extendChecked29 t52 61 34 (by decide) (by decide) (by decide)
  have t54 : CheckedPrefix29 31 54 92 35 := extendChecked29 t53 92 35 (by decide) (by decide) (by decide)
  have t55 : CheckedPrefix29 31 55 46 35 := extendChecked29 t54 46 35 (by decide) (by decide) (by decide)
  have t56 : CheckedPrefix29 31 56 23 35 := extendChecked29 t55 23 35 (by decide) (by decide) (by decide)
  have first : FirstCross29 31 56 := by
    refine ⟨?_, t56.safe⟩
    rw [t56.count]
    decide
  have same := cross_unique29 h first
  subst k
  have advance : ∀ i d v w : ℕ, envelope29 i = v →
      (2:ℕ)^d ≤ 3^i → (3:ℕ)^i < 2^(d+1) →
      3*v + 2^d = w → envelope29 (i+1) = w := by
    intro i d v w hv lo hi hw
    have nz : (3:ℕ)^i ≠ 0 := by positivity
    have lb : d ≤ Nat.log2 (3^i) := (Nat.le_log2 nz).2 lo
    have ub : ¬ d+1 ≤ Nat.log2 (3^i) := by
      intro bad
      exact (not_lt_of_ge ((Nat.le_log2 nz).1 bad)) hi
    have eq : Nat.log2 (3^i) = d := by omega
    rw [envelope29, hv, eq]
    exact hw
  have ev0 : envelope29 0 = 0 := by rw [envelope29]
  have ev1 : envelope29 1 = 1 :=
    advance 0 0 0 1 ev0 (by decide) (by decide) (by decide)
  have ev2 : envelope29 2 = 5 :=
    advance 1 1 1 5 ev1 (by decide) (by decide) (by decide)
  have ev3 : envelope29 3 = 23 :=
    advance 2 3 5 23 ev2 (by decide) (by decide) (by decide)
  have ev4 : envelope29 4 = 85 :=
    advance 3 4 23 85 ev3 (by decide) (by decide) (by decide)
  have ev5 : envelope29 5 = 319 :=
    advance 4 6 85 319 ev4 (by decide) (by decide) (by decide)
  have ev6 : envelope29 6 = 1085 :=
    advance 5 7 319 1085 ev5 (by decide) (by decide) (by decide)
  have ev7 : envelope29 7 = 3767 :=
    advance 6 9 1085 3767 ev6 (by decide) (by decide) (by decide)
  have ev8 : envelope29 8 = 13349 :=
    advance 7 11 3767 13349 ev7 (by decide) (by decide) (by decide)
  have ev9 : envelope29 9 = 44143 :=
    advance 8 12 13349 44143 ev8 (by decide) (by decide) (by decide)
  have ev10 : envelope29 10 = 148813 :=
    advance 9 14 44143 148813 ev9 (by decide) (by decide) (by decide)
  have ev11 : envelope29 11 = 479207 :=
    advance 10 15 148813 479207 ev10 (by decide) (by decide) (by decide)
  have ev12 : envelope29 12 = 1568693 :=
    advance 11 17 479207 1568693 ev11 (by decide) (by decide) (by decide)
  have ev13 : envelope29 13 = 5230367 :=
    advance 12 19 1568693 5230367 ev12 (by decide) (by decide) (by decide)
  have ev14 : envelope29 14 = 16739677 :=
    advance 13 20 5230367 16739677 ev13 (by decide) (by decide) (by decide)
  have ev15 : envelope29 15 = 54413335 :=
    advance 14 22 16739677 54413335 ev14 (by decide) (by decide) (by decide)
  have ev16 : envelope29 16 = 171628613 :=
    advance 15 23 54413335 171628613 ev15 (by decide) (by decide) (by decide)
  have ev17 : envelope29 17 = 548440271 :=
    advance 16 25 171628613 548440271 ev16 (by decide) (by decide) (by decide)
  have ev18 : envelope29 18 = 1712429677 :=
    advance 17 26 548440271 1712429677 ev17 (by decide) (by decide) (by decide)
  have ev19 : envelope29 19 = 5405724487 :=
    advance 18 28 1712429677 5405724487 ev18 (by decide) (by decide) (by decide)
  have ev20 : envelope29 20 = 17290915285 :=
    advance 19 30 5405724487 17290915285 ev19 (by decide) (by decide) (by decide)
  have ev21 : envelope29 21 = 54020229503 :=
    advance 20 31 17290915285 54020229503 ev20 (by decide) (by decide) (by decide)
  have ev22 : envelope29 22 = 170650623101 :=
    advance 21 33 54020229503 170650623101 ev21 (by decide) (by decide) (by decide)
  have ev23 : envelope29 23 = 529131738487 :=
    advance 22 34 170650623101 529131738487 ev22 (by decide) (by decide) (by decide)
  have ev24 : envelope29 24 = 1656114692197 :=
    advance 23 36 529131738487 1656114692197 ev23 (by decide) (by decide) (by decide)
  have ev25 : envelope29 25 = 5243221983535 :=
    advance 24 38 1656114692197 5243221983535 ev24 (by decide) (by decide) (by decide)
  have ev26 : envelope29 26 = 16279421764493 :=
    advance 25 39 5243221983535 16279421764493 ev25 (by decide) (by decide) (by decide)
  have ev27 : envelope29 27 = 51037288549031 :=
    advance 26 41 16279421764493 51037288549031 ev26 (by decide) (by decide) (by decide)
  have ev28 : envelope29 28 = 157509912158197 :=
    advance 27 42 51037288549031 157509912158197 ev27 (by decide) (by decide) (by decide)
  have ev29 : envelope29 29 = 490121922519007 :=
    advance 28 44 157509912158197 490121922519007 ev28 (by decide) (by decide) (by decide)
  have ev30 : envelope29 30 = 1505550139645853 :=
    advance 29 45 490121922519007 1505550139645853 ev29 (by decide) (by decide) (by decide)
  have ev31 : envelope29 31 = 4657387907292887 :=
    advance 30 47 1505550139645853 4657387907292887 ev30 (by decide) (by decide) (by decide)
  have ev32 : envelope29 32 = 14535113675299973 :=
    advance 31 49 4657387907292887 14535113675299973 ev31 (by decide) (by decide) (by decide)
  have ev33 : envelope29 33 = 44731240932742543 :=
    advance 32 50 14535113675299973 44731240932742543 ev32 (by decide) (by decide) (by decide)
  have ev34 : envelope29 34 = 138697322425598125 :=
    advance 33 52 44731240932742543 138697322425598125 ev33 (by decide) (by decide) (by decide)
  have ev35 : envelope29 35 = 425099166531535367 :=
    advance 34 53 138697322425598125 425099166531535367 ev34 (by decide) (by decide) (by decide)
  apply pass_zero29 first
  rw [t56.count, ev35]
  decide

theorem case47_29 (k : ℕ) (h : FirstCross29 47 k) : Pass29 47 k (min 39 k) := by
  have eq := cross_unique29 h witness47_29.1
  subst k
  exact (threshold47_29 39).mpr le_rfl

theorem case63_29 (k : ℕ) (h : FirstCross29 63 k) : Pass29 63 k (min 39 k) := by
  have t0 : CheckedPrefix29 63 0 63 0 := by
    constructor
    · rfl
    · rfl
    · intro i hi
      omega
  have t1 : CheckedPrefix29 63 1 95 1 := extendChecked29 t0 95 1 (by decide) (by decide) (by decide)
  have t2 : CheckedPrefix29 63 2 143 2 := extendChecked29 t1 143 2 (by decide) (by decide) (by decide)
  have t3 : CheckedPrefix29 63 3 215 3 := extendChecked29 t2 215 3 (by decide) (by decide) (by decide)
  have t4 : CheckedPrefix29 63 4 323 4 := extendChecked29 t3 323 4 (by decide) (by decide) (by decide)
  have t5 : CheckedPrefix29 63 5 485 5 := extendChecked29 t4 485 5 (by decide) (by decide) (by decide)
  have t6 : CheckedPrefix29 63 6 728 6 := extendChecked29 t5 728 6 (by decide) (by decide) (by decide)
  have t7 : CheckedPrefix29 63 7 364 6 := extendChecked29 t6 364 6 (by decide) (by decide) (by decide)
  have t8 : CheckedPrefix29 63 8 182 6 := extendChecked29 t7 182 6 (by decide) (by decide) (by decide)
  have t9 : CheckedPrefix29 63 9 91 6 := extendChecked29 t8 91 6 (by decide) (by decide) (by decide)
  have t10 : CheckedPrefix29 63 10 137 7 := extendChecked29 t9 137 7 (by decide) (by decide) (by decide)
  have t11 : CheckedPrefix29 63 11 206 8 := extendChecked29 t10 206 8 (by decide) (by decide) (by decide)
  have t12 : CheckedPrefix29 63 12 103 8 := extendChecked29 t11 103 8 (by decide) (by decide) (by decide)
  have t13 : CheckedPrefix29 63 13 155 9 := extendChecked29 t12 155 9 (by decide) (by decide) (by decide)
  have t14 : CheckedPrefix29 63 14 233 10 := extendChecked29 t13 233 10 (by decide) (by decide) (by decide)
  have t15 : CheckedPrefix29 63 15 350 11 := extendChecked29 t14 350 11 (by decide) (by decide) (by decide)
  have t16 : CheckedPrefix29 63 16 175 11 := extendChecked29 t15 175 11 (by decide) (by decide) (by decide)
  have t17 : CheckedPrefix29 63 17 263 12 := extendChecked29 t16 263 12 (by decide) (by decide) (by decide)
  have t18 : CheckedPrefix29 63 18 395 13 := extendChecked29 t17 395 13 (by decide) (by decide) (by decide)
  have t19 : CheckedPrefix29 63 19 593 14 := extendChecked29 t18 593 14 (by decide) (by decide) (by decide)
  have t20 : CheckedPrefix29 63 20 890 15 := extendChecked29 t19 890 15 (by decide) (by decide) (by decide)
  have t21 : CheckedPrefix29 63 21 445 15 := extendChecked29 t20 445 15 (by decide) (by decide) (by decide)
  have t22 : CheckedPrefix29 63 22 668 16 := extendChecked29 t21 668 16 (by decide) (by decide) (by decide)
  have t23 : CheckedPrefix29 63 23 334 16 := extendChecked29 t22 334 16 (by decide) (by decide) (by decide)
  have t24 : CheckedPrefix29 63 24 167 16 := extendChecked29 t23 167 16 (by decide) (by decide) (by decide)
  have t25 : CheckedPrefix29 63 25 251 17 := extendChecked29 t24 251 17 (by decide) (by decide) (by decide)
  have t26 : CheckedPrefix29 63 26 377 18 := extendChecked29 t25 377 18 (by decide) (by decide) (by decide)
  have t27 : CheckedPrefix29 63 27 566 19 := extendChecked29 t26 566 19 (by decide) (by decide) (by decide)
  have t28 : CheckedPrefix29 63 28 283 19 := extendChecked29 t27 283 19 (by decide) (by decide) (by decide)
  have t29 : CheckedPrefix29 63 29 425 20 := extendChecked29 t28 425 20 (by decide) (by decide) (by decide)
  have t30 : CheckedPrefix29 63 30 638 21 := extendChecked29 t29 638 21 (by decide) (by decide) (by decide)
  have t31 : CheckedPrefix29 63 31 319 21 := extendChecked29 t30 319 21 (by decide) (by decide) (by decide)
  have t32 : CheckedPrefix29 63 32 479 22 := extendChecked29 t31 479 22 (by decide) (by decide) (by decide)
  have t33 : CheckedPrefix29 63 33 719 23 := extendChecked29 t32 719 23 (by decide) (by decide) (by decide)
  have t34 : CheckedPrefix29 63 34 1079 24 := extendChecked29 t33 1079 24 (by decide) (by decide) (by decide)
  have t35 : CheckedPrefix29 63 35 1619 25 := extendChecked29 t34 1619 25 (by decide) (by decide) (by decide)
  have t36 : CheckedPrefix29 63 36 2429 26 := extendChecked29 t35 2429 26 (by decide) (by decide) (by decide)
  have t37 : CheckedPrefix29 63 37 3644 27 := extendChecked29 t36 3644 27 (by decide) (by decide) (by decide)
  have t38 : CheckedPrefix29 63 38 1822 27 := extendChecked29 t37 1822 27 (by decide) (by decide) (by decide)
  have t39 : CheckedPrefix29 63 39 911 27 := extendChecked29 t38 911 27 (by decide) (by decide) (by decide)
  have t40 : CheckedPrefix29 63 40 1367 28 := extendChecked29 t39 1367 28 (by decide) (by decide) (by decide)
  have t41 : CheckedPrefix29 63 41 2051 29 := extendChecked29 t40 2051 29 (by decide) (by decide) (by decide)
  have t42 : CheckedPrefix29 63 42 3077 30 := extendChecked29 t41 3077 30 (by decide) (by decide) (by decide)
  have t43 : CheckedPrefix29 63 43 4616 31 := extendChecked29 t42 4616 31 (by decide) (by decide) (by decide)
  have t44 : CheckedPrefix29 63 44 2308 31 := extendChecked29 t43 2308 31 (by decide) (by decide) (by decide)
  have t45 : CheckedPrefix29 63 45 1154 31 := extendChecked29 t44 1154 31 (by decide) (by decide) (by decide)
  have t46 : CheckedPrefix29 63 46 577 31 := extendChecked29 t45 577 31 (by decide) (by decide) (by decide)
  have t47 : CheckedPrefix29 63 47 866 32 := extendChecked29 t46 866 32 (by decide) (by decide) (by decide)
  have t48 : CheckedPrefix29 63 48 433 32 := extendChecked29 t47 433 32 (by decide) (by decide) (by decide)
  have t49 : CheckedPrefix29 63 49 650 33 := extendChecked29 t48 650 33 (by decide) (by decide) (by decide)
  have t50 : CheckedPrefix29 63 50 325 33 := extendChecked29 t49 325 33 (by decide) (by decide) (by decide)
  have t51 : CheckedPrefix29 63 51 488 34 := extendChecked29 t50 488 34 (by decide) (by decide) (by decide)
  have t52 : CheckedPrefix29 63 52 244 34 := extendChecked29 t51 244 34 (by decide) (by decide) (by decide)
  have t53 : CheckedPrefix29 63 53 122 34 := extendChecked29 t52 122 34 (by decide) (by decide) (by decide)
  have t54 : CheckedPrefix29 63 54 61 34 := extendChecked29 t53 61 34 (by decide) (by decide) (by decide)
  have first : FirstCross29 63 54 := by
    refine ⟨?_, t54.safe⟩
    rw [t54.count]
    decide
  have same := cross_unique29 h first
  subst k
  obtain ⟨ev13, ev25, ev28, ev34, ev37⟩ := recordedEnvelope29
  have ok : Pass29 63 54 35 := by
    refine ⟨2993987960652, ?_, ?_⟩
    · unfold Credit29
      rw [t35.count, t35.endpoint, ev25]
      decide
    · rw [t54.count, t35.count, ev34]
      decide
  exact pass_mono29 first (by decide : 35 ≤ min 39 54) (min_le_right _ _) ok

theorem case71_29 (k : ℕ) (h : FirstCross29 71 k) : Pass29 71 k (min 39 k) := by
  have t0 : CheckedPrefix29 71 0 71 0 := by
    constructor
    · rfl
    · rfl
    · intro i hi
      omega
  have t1 : CheckedPrefix29 71 1 107 1 := extendChecked29 t0 107 1 (by decide) (by decide) (by decide)
  have t2 : CheckedPrefix29 71 2 161 2 := extendChecked29 t1 161 2 (by decide) (by decide) (by decide)
  have t3 : CheckedPrefix29 71 3 242 3 := extendChecked29 t2 242 3 (by decide) (by decide) (by decide)
  have t4 : CheckedPrefix29 71 4 121 3 := extendChecked29 t3 121 3 (by decide) (by decide) (by decide)
  have t5 : CheckedPrefix29 71 5 182 4 := extendChecked29 t4 182 4 (by decide) (by decide) (by decide)
  have t6 : CheckedPrefix29 71 6 91 4 := extendChecked29 t5 91 4 (by decide) (by decide) (by decide)
  have t7 : CheckedPrefix29 71 7 137 5 := extendChecked29 t6 137 5 (by decide) (by decide) (by decide)
  have t8 : CheckedPrefix29 71 8 206 6 := extendChecked29 t7 206 6 (by decide) (by decide) (by decide)
  have t9 : CheckedPrefix29 71 9 103 6 := extendChecked29 t8 103 6 (by decide) (by decide) (by decide)
  have t10 : CheckedPrefix29 71 10 155 7 := extendChecked29 t9 155 7 (by decide) (by decide) (by decide)
  have t11 : CheckedPrefix29 71 11 233 8 := extendChecked29 t10 233 8 (by decide) (by decide) (by decide)
  have t12 : CheckedPrefix29 71 12 350 9 := extendChecked29 t11 350 9 (by decide) (by decide) (by decide)
  have t13 : CheckedPrefix29 71 13 175 9 := extendChecked29 t12 175 9 (by decide) (by decide) (by decide)
  have t14 : CheckedPrefix29 71 14 263 10 := extendChecked29 t13 263 10 (by decide) (by decide) (by decide)
  have t15 : CheckedPrefix29 71 15 395 11 := extendChecked29 t14 395 11 (by decide) (by decide) (by decide)
  have t16 : CheckedPrefix29 71 16 593 12 := extendChecked29 t15 593 12 (by decide) (by decide) (by decide)
  have t17 : CheckedPrefix29 71 17 890 13 := extendChecked29 t16 890 13 (by decide) (by decide) (by decide)
  have t18 : CheckedPrefix29 71 18 445 13 := extendChecked29 t17 445 13 (by decide) (by decide) (by decide)
  have t19 : CheckedPrefix29 71 19 668 14 := extendChecked29 t18 668 14 (by decide) (by decide) (by decide)
  have t20 : CheckedPrefix29 71 20 334 14 := extendChecked29 t19 334 14 (by decide) (by decide) (by decide)
  have t21 : CheckedPrefix29 71 21 167 14 := extendChecked29 t20 167 14 (by decide) (by decide) (by decide)
  have t22 : CheckedPrefix29 71 22 251 15 := extendChecked29 t21 251 15 (by decide) (by decide) (by decide)
  have t23 : CheckedPrefix29 71 23 377 16 := extendChecked29 t22 377 16 (by decide) (by decide) (by decide)
  have t24 : CheckedPrefix29 71 24 566 17 := extendChecked29 t23 566 17 (by decide) (by decide) (by decide)
  have t25 : CheckedPrefix29 71 25 283 17 := extendChecked29 t24 283 17 (by decide) (by decide) (by decide)
  have t26 : CheckedPrefix29 71 26 425 18 := extendChecked29 t25 425 18 (by decide) (by decide) (by decide)
  have t27 : CheckedPrefix29 71 27 638 19 := extendChecked29 t26 638 19 (by decide) (by decide) (by decide)
  have t28 : CheckedPrefix29 71 28 319 19 := extendChecked29 t27 319 19 (by decide) (by decide) (by decide)
  have t29 : CheckedPrefix29 71 29 479 20 := extendChecked29 t28 479 20 (by decide) (by decide) (by decide)
  have t30 : CheckedPrefix29 71 30 719 21 := extendChecked29 t29 719 21 (by decide) (by decide) (by decide)
  have t31 : CheckedPrefix29 71 31 1079 22 := extendChecked29 t30 1079 22 (by decide) (by decide) (by decide)
  have t32 : CheckedPrefix29 71 32 1619 23 := extendChecked29 t31 1619 23 (by decide) (by decide) (by decide)
  have t33 : CheckedPrefix29 71 33 2429 24 := extendChecked29 t32 2429 24 (by decide) (by decide) (by decide)
  have t34 : CheckedPrefix29 71 34 3644 25 := extendChecked29 t33 3644 25 (by decide) (by decide) (by decide)
  have t35 : CheckedPrefix29 71 35 1822 25 := extendChecked29 t34 1822 25 (by decide) (by decide) (by decide)
  have t36 : CheckedPrefix29 71 36 911 25 := extendChecked29 t35 911 25 (by decide) (by decide) (by decide)
  have t37 : CheckedPrefix29 71 37 1367 26 := extendChecked29 t36 1367 26 (by decide) (by decide) (by decide)
  have t38 : CheckedPrefix29 71 38 2051 27 := extendChecked29 t37 2051 27 (by decide) (by decide) (by decide)
  have t39 : CheckedPrefix29 71 39 3077 28 := extendChecked29 t38 3077 28 (by decide) (by decide) (by decide)
  have t40 : CheckedPrefix29 71 40 4616 29 := extendChecked29 t39 4616 29 (by decide) (by decide) (by decide)
  have t41 : CheckedPrefix29 71 41 2308 29 := extendChecked29 t40 2308 29 (by decide) (by decide) (by decide)
  have t42 : CheckedPrefix29 71 42 1154 29 := extendChecked29 t41 1154 29 (by decide) (by decide) (by decide)
  have t43 : CheckedPrefix29 71 43 577 29 := extendChecked29 t42 577 29 (by decide) (by decide) (by decide)
  have t44 : CheckedPrefix29 71 44 866 30 := extendChecked29 t43 866 30 (by decide) (by decide) (by decide)
  have t45 : CheckedPrefix29 71 45 433 30 := extendChecked29 t44 433 30 (by decide) (by decide) (by decide)
  have t46 : CheckedPrefix29 71 46 650 31 := extendChecked29 t45 650 31 (by decide) (by decide) (by decide)
  have t47 : CheckedPrefix29 71 47 325 31 := extendChecked29 t46 325 31 (by decide) (by decide) (by decide)
  have t48 : CheckedPrefix29 71 48 488 32 := extendChecked29 t47 488 32 (by decide) (by decide) (by decide)
  have t49 : CheckedPrefix29 71 49 244 32 := extendChecked29 t48 244 32 (by decide) (by decide) (by decide)
  have t50 : CheckedPrefix29 71 50 122 32 := extendChecked29 t49 122 32 (by decide) (by decide) (by decide)
  have t51 : CheckedPrefix29 71 51 61 32 := extendChecked29 t50 61 32 (by decide) (by decide) (by decide)
  have first : FirstCross29 71 51 := by
    refine ⟨?_, t51.safe⟩
    rw [t51.count]
    decide
  have same := cross_unique29 h first
  subst k
  have advance : ∀ i d v w : ℕ, envelope29 i = v →
      (2:ℕ)^d ≤ 3^i → (3:ℕ)^i < 2^(d+1) →
      3*v + 2^d = w → envelope29 (i+1) = w := by
    intro i d v w hv lo hi hw
    have nz : (3:ℕ)^i ≠ 0 := by positivity
    have lb : d ≤ Nat.log2 (3^i) := (Nat.le_log2 nz).2 lo
    have ub : ¬ d+1 ≤ Nat.log2 (3^i) := by
      intro bad
      exact (not_lt_of_ge ((Nat.le_log2 nz).1 bad)) hi
    have eq : Nat.log2 (3^i) = d := by omega
    rw [envelope29, hv, eq]
    exact hw
  have ev0 : envelope29 0 = 0 := by rw [envelope29]
  have ev1 : envelope29 1 = 1 :=
    advance 0 0 0 1 ev0 (by decide) (by decide) (by decide)
  have ev2 : envelope29 2 = 5 :=
    advance 1 1 1 5 ev1 (by decide) (by decide) (by decide)
  have ev3 : envelope29 3 = 23 :=
    advance 2 3 5 23 ev2 (by decide) (by decide) (by decide)
  have ev4 : envelope29 4 = 85 :=
    advance 3 4 23 85 ev3 (by decide) (by decide) (by decide)
  have ev5 : envelope29 5 = 319 :=
    advance 4 6 85 319 ev4 (by decide) (by decide) (by decide)
  have ev6 : envelope29 6 = 1085 :=
    advance 5 7 319 1085 ev5 (by decide) (by decide) (by decide)
  have ev7 : envelope29 7 = 3767 :=
    advance 6 9 1085 3767 ev6 (by decide) (by decide) (by decide)
  have ev8 : envelope29 8 = 13349 :=
    advance 7 11 3767 13349 ev7 (by decide) (by decide) (by decide)
  have ev9 : envelope29 9 = 44143 :=
    advance 8 12 13349 44143 ev8 (by decide) (by decide) (by decide)
  have ev10 : envelope29 10 = 148813 :=
    advance 9 14 44143 148813 ev9 (by decide) (by decide) (by decide)
  have ev11 : envelope29 11 = 479207 :=
    advance 10 15 148813 479207 ev10 (by decide) (by decide) (by decide)
  have ev12 : envelope29 12 = 1568693 :=
    advance 11 17 479207 1568693 ev11 (by decide) (by decide) (by decide)
  have ev13 : envelope29 13 = 5230367 :=
    advance 12 19 1568693 5230367 ev12 (by decide) (by decide) (by decide)
  have ev14 : envelope29 14 = 16739677 :=
    advance 13 20 5230367 16739677 ev13 (by decide) (by decide) (by decide)
  have ev15 : envelope29 15 = 54413335 :=
    advance 14 22 16739677 54413335 ev14 (by decide) (by decide) (by decide)
  have ev16 : envelope29 16 = 171628613 :=
    advance 15 23 54413335 171628613 ev15 (by decide) (by decide) (by decide)
  have ev17 : envelope29 17 = 548440271 :=
    advance 16 25 171628613 548440271 ev16 (by decide) (by decide) (by decide)
  have ev18 : envelope29 18 = 1712429677 :=
    advance 17 26 548440271 1712429677 ev17 (by decide) (by decide) (by decide)
  have ev19 : envelope29 19 = 5405724487 :=
    advance 18 28 1712429677 5405724487 ev18 (by decide) (by decide) (by decide)
  have ev20 : envelope29 20 = 17290915285 :=
    advance 19 30 5405724487 17290915285 ev19 (by decide) (by decide) (by decide)
  have ev21 : envelope29 21 = 54020229503 :=
    advance 20 31 17290915285 54020229503 ev20 (by decide) (by decide) (by decide)
  have ev22 : envelope29 22 = 170650623101 :=
    advance 21 33 54020229503 170650623101 ev21 (by decide) (by decide) (by decide)
  have ev23 : envelope29 23 = 529131738487 :=
    advance 22 34 170650623101 529131738487 ev22 (by decide) (by decide) (by decide)
  have ev24 : envelope29 24 = 1656114692197 :=
    advance 23 36 529131738487 1656114692197 ev23 (by decide) (by decide) (by decide)
  have ev25 : envelope29 25 = 5243221983535 :=
    advance 24 38 1656114692197 5243221983535 ev24 (by decide) (by decide) (by decide)
  have ev26 : envelope29 26 = 16279421764493 :=
    advance 25 39 5243221983535 16279421764493 ev25 (by decide) (by decide) (by decide)
  have ev27 : envelope29 27 = 51037288549031 :=
    advance 26 41 16279421764493 51037288549031 ev26 (by decide) (by decide) (by decide)
  have ev28 : envelope29 28 = 157509912158197 :=
    advance 27 42 51037288549031 157509912158197 ev27 (by decide) (by decide) (by decide)
  have ev29 : envelope29 29 = 490121922519007 :=
    advance 28 44 157509912158197 490121922519007 ev28 (by decide) (by decide) (by decide)
  have ev30 : envelope29 30 = 1505550139645853 :=
    advance 29 45 490121922519007 1505550139645853 ev29 (by decide) (by decide) (by decide)
  have ev31 : envelope29 31 = 4657387907292887 :=
    advance 30 47 1505550139645853 4657387907292887 ev30 (by decide) (by decide) (by decide)
  have ev32 : envelope29 32 = 14535113675299973 :=
    advance 31 49 4657387907292887 14535113675299973 ev31 (by decide) (by decide) (by decide)
  apply pass_zero29 first
  rw [t51.count, ev32]
  decide

theorem case91_29 (k : ℕ) (h : FirstCross29 91 k) : Pass29 91 k (min 39 k) := by
  have t0 : CheckedPrefix29 91 0 91 0 := by
    constructor
    · rfl
    · rfl
    · intro i hi
      omega
  have t1 : CheckedPrefix29 91 1 137 1 := extendChecked29 t0 137 1 (by decide) (by decide) (by decide)
  have t2 : CheckedPrefix29 91 2 206 2 := extendChecked29 t1 206 2 (by decide) (by decide) (by decide)
  have t3 : CheckedPrefix29 91 3 103 2 := extendChecked29 t2 103 2 (by decide) (by decide) (by decide)
  have t4 : CheckedPrefix29 91 4 155 3 := extendChecked29 t3 155 3 (by decide) (by decide) (by decide)
  have t5 : CheckedPrefix29 91 5 233 4 := extendChecked29 t4 233 4 (by decide) (by decide) (by decide)
  have t6 : CheckedPrefix29 91 6 350 5 := extendChecked29 t5 350 5 (by decide) (by decide) (by decide)
  have t7 : CheckedPrefix29 91 7 175 5 := extendChecked29 t6 175 5 (by decide) (by decide) (by decide)
  have t8 : CheckedPrefix29 91 8 263 6 := extendChecked29 t7 263 6 (by decide) (by decide) (by decide)
  have t9 : CheckedPrefix29 91 9 395 7 := extendChecked29 t8 395 7 (by decide) (by decide) (by decide)
  have t10 : CheckedPrefix29 91 10 593 8 := extendChecked29 t9 593 8 (by decide) (by decide) (by decide)
  have t11 : CheckedPrefix29 91 11 890 9 := extendChecked29 t10 890 9 (by decide) (by decide) (by decide)
  have t12 : CheckedPrefix29 91 12 445 9 := extendChecked29 t11 445 9 (by decide) (by decide) (by decide)
  have t13 : CheckedPrefix29 91 13 668 10 := extendChecked29 t12 668 10 (by decide) (by decide) (by decide)
  have t14 : CheckedPrefix29 91 14 334 10 := extendChecked29 t13 334 10 (by decide) (by decide) (by decide)
  have t15 : CheckedPrefix29 91 15 167 10 := extendChecked29 t14 167 10 (by decide) (by decide) (by decide)
  have t16 : CheckedPrefix29 91 16 251 11 := extendChecked29 t15 251 11 (by decide) (by decide) (by decide)
  have t17 : CheckedPrefix29 91 17 377 12 := extendChecked29 t16 377 12 (by decide) (by decide) (by decide)
  have t18 : CheckedPrefix29 91 18 566 13 := extendChecked29 t17 566 13 (by decide) (by decide) (by decide)
  have t19 : CheckedPrefix29 91 19 283 13 := extendChecked29 t18 283 13 (by decide) (by decide) (by decide)
  have t20 : CheckedPrefix29 91 20 425 14 := extendChecked29 t19 425 14 (by decide) (by decide) (by decide)
  have t21 : CheckedPrefix29 91 21 638 15 := extendChecked29 t20 638 15 (by decide) (by decide) (by decide)
  have t22 : CheckedPrefix29 91 22 319 15 := extendChecked29 t21 319 15 (by decide) (by decide) (by decide)
  have t23 : CheckedPrefix29 91 23 479 16 := extendChecked29 t22 479 16 (by decide) (by decide) (by decide)
  have t24 : CheckedPrefix29 91 24 719 17 := extendChecked29 t23 719 17 (by decide) (by decide) (by decide)
  have t25 : CheckedPrefix29 91 25 1079 18 := extendChecked29 t24 1079 18 (by decide) (by decide) (by decide)
  have t26 : CheckedPrefix29 91 26 1619 19 := extendChecked29 t25 1619 19 (by decide) (by decide) (by decide)
  have t27 : CheckedPrefix29 91 27 2429 20 := extendChecked29 t26 2429 20 (by decide) (by decide) (by decide)
  have t28 : CheckedPrefix29 91 28 3644 21 := extendChecked29 t27 3644 21 (by decide) (by decide) (by decide)
  have t29 : CheckedPrefix29 91 29 1822 21 := extendChecked29 t28 1822 21 (by decide) (by decide) (by decide)
  have t30 : CheckedPrefix29 91 30 911 21 := extendChecked29 t29 911 21 (by decide) (by decide) (by decide)
  have t31 : CheckedPrefix29 91 31 1367 22 := extendChecked29 t30 1367 22 (by decide) (by decide) (by decide)
  have t32 : CheckedPrefix29 91 32 2051 23 := extendChecked29 t31 2051 23 (by decide) (by decide) (by decide)
  have t33 : CheckedPrefix29 91 33 3077 24 := extendChecked29 t32 3077 24 (by decide) (by decide) (by decide)
  have t34 : CheckedPrefix29 91 34 4616 25 := extendChecked29 t33 4616 25 (by decide) (by decide) (by decide)
  have t35 : CheckedPrefix29 91 35 2308 25 := extendChecked29 t34 2308 25 (by decide) (by decide) (by decide)
  have t36 : CheckedPrefix29 91 36 1154 25 := extendChecked29 t35 1154 25 (by decide) (by decide) (by decide)
  have t37 : CheckedPrefix29 91 37 577 25 := extendChecked29 t36 577 25 (by decide) (by decide) (by decide)
  have t38 : CheckedPrefix29 91 38 866 26 := extendChecked29 t37 866 26 (by decide) (by decide) (by decide)
  have t39 : CheckedPrefix29 91 39 433 26 := extendChecked29 t38 433 26 (by decide) (by decide) (by decide)
  have t40 : CheckedPrefix29 91 40 650 27 := extendChecked29 t39 650 27 (by decide) (by decide) (by decide)
  have t41 : CheckedPrefix29 91 41 325 27 := extendChecked29 t40 325 27 (by decide) (by decide) (by decide)
  have t42 : CheckedPrefix29 91 42 488 28 := extendChecked29 t41 488 28 (by decide) (by decide) (by decide)
  have t43 : CheckedPrefix29 91 43 244 28 := extendChecked29 t42 244 28 (by decide) (by decide) (by decide)
  have t44 : CheckedPrefix29 91 44 122 28 := extendChecked29 t43 122 28 (by decide) (by decide) (by decide)
  have t45 : CheckedPrefix29 91 45 61 28 := extendChecked29 t44 61 28 (by decide) (by decide) (by decide)
  have first : FirstCross29 91 45 := by
    refine ⟨?_, t45.safe⟩
    rw [t45.count]
    decide
  have same := cross_unique29 h first
  subst k
  have advance : ∀ i d v w : ℕ, envelope29 i = v →
      (2:ℕ)^d ≤ 3^i → (3:ℕ)^i < 2^(d+1) →
      3*v + 2^d = w → envelope29 (i+1) = w := by
    intro i d v w hv lo hi hw
    have nz : (3:ℕ)^i ≠ 0 := by positivity
    have lb : d ≤ Nat.log2 (3^i) := (Nat.le_log2 nz).2 lo
    have ub : ¬ d+1 ≤ Nat.log2 (3^i) := by
      intro bad
      exact (not_lt_of_ge ((Nat.le_log2 nz).1 bad)) hi
    have eq : Nat.log2 (3^i) = d := by omega
    rw [envelope29, hv, eq]
    exact hw
  have ev0 : envelope29 0 = 0 := by rw [envelope29]
  have ev1 : envelope29 1 = 1 :=
    advance 0 0 0 1 ev0 (by decide) (by decide) (by decide)
  have ev2 : envelope29 2 = 5 :=
    advance 1 1 1 5 ev1 (by decide) (by decide) (by decide)
  have ev3 : envelope29 3 = 23 :=
    advance 2 3 5 23 ev2 (by decide) (by decide) (by decide)
  have ev4 : envelope29 4 = 85 :=
    advance 3 4 23 85 ev3 (by decide) (by decide) (by decide)
  have ev5 : envelope29 5 = 319 :=
    advance 4 6 85 319 ev4 (by decide) (by decide) (by decide)
  have ev6 : envelope29 6 = 1085 :=
    advance 5 7 319 1085 ev5 (by decide) (by decide) (by decide)
  have ev7 : envelope29 7 = 3767 :=
    advance 6 9 1085 3767 ev6 (by decide) (by decide) (by decide)
  have ev8 : envelope29 8 = 13349 :=
    advance 7 11 3767 13349 ev7 (by decide) (by decide) (by decide)
  have ev9 : envelope29 9 = 44143 :=
    advance 8 12 13349 44143 ev8 (by decide) (by decide) (by decide)
  have ev10 : envelope29 10 = 148813 :=
    advance 9 14 44143 148813 ev9 (by decide) (by decide) (by decide)
  have ev11 : envelope29 11 = 479207 :=
    advance 10 15 148813 479207 ev10 (by decide) (by decide) (by decide)
  have ev12 : envelope29 12 = 1568693 :=
    advance 11 17 479207 1568693 ev11 (by decide) (by decide) (by decide)
  have ev13 : envelope29 13 = 5230367 :=
    advance 12 19 1568693 5230367 ev12 (by decide) (by decide) (by decide)
  have ev14 : envelope29 14 = 16739677 :=
    advance 13 20 5230367 16739677 ev13 (by decide) (by decide) (by decide)
  have ev15 : envelope29 15 = 54413335 :=
    advance 14 22 16739677 54413335 ev14 (by decide) (by decide) (by decide)
  have ev16 : envelope29 16 = 171628613 :=
    advance 15 23 54413335 171628613 ev15 (by decide) (by decide) (by decide)
  have ev17 : envelope29 17 = 548440271 :=
    advance 16 25 171628613 548440271 ev16 (by decide) (by decide) (by decide)
  have ev18 : envelope29 18 = 1712429677 :=
    advance 17 26 548440271 1712429677 ev17 (by decide) (by decide) (by decide)
  have ev19 : envelope29 19 = 5405724487 :=
    advance 18 28 1712429677 5405724487 ev18 (by decide) (by decide) (by decide)
  have ev20 : envelope29 20 = 17290915285 :=
    advance 19 30 5405724487 17290915285 ev19 (by decide) (by decide) (by decide)
  have ev21 : envelope29 21 = 54020229503 :=
    advance 20 31 17290915285 54020229503 ev20 (by decide) (by decide) (by decide)
  have ev22 : envelope29 22 = 170650623101 :=
    advance 21 33 54020229503 170650623101 ev21 (by decide) (by decide) (by decide)
  have ev23 : envelope29 23 = 529131738487 :=
    advance 22 34 170650623101 529131738487 ev22 (by decide) (by decide) (by decide)
  have ev24 : envelope29 24 = 1656114692197 :=
    advance 23 36 529131738487 1656114692197 ev23 (by decide) (by decide) (by decide)
  have ev25 : envelope29 25 = 5243221983535 :=
    advance 24 38 1656114692197 5243221983535 ev24 (by decide) (by decide) (by decide)
  have ev26 : envelope29 26 = 16279421764493 :=
    advance 25 39 5243221983535 16279421764493 ev25 (by decide) (by decide) (by decide)
  have ev27 : envelope29 27 = 51037288549031 :=
    advance 26 41 16279421764493 51037288549031 ev26 (by decide) (by decide) (by decide)
  have ev28 : envelope29 28 = 157509912158197 :=
    advance 27 42 51037288549031 157509912158197 ev27 (by decide) (by decide) (by decide)
  apply pass_zero29 first
  rw [t45.count, ev28]
  decide

theorem case103_29 (k : ℕ) (h : FirstCross29 103 k) : Pass29 103 k (min 39 k) := by
  have t0 : CheckedPrefix29 103 0 103 0 := by
    constructor
    · rfl
    · rfl
    · intro i hi
      omega
  have t1 : CheckedPrefix29 103 1 155 1 := extendChecked29 t0 155 1 (by decide) (by decide) (by decide)
  have t2 : CheckedPrefix29 103 2 233 2 := extendChecked29 t1 233 2 (by decide) (by decide) (by decide)
  have t3 : CheckedPrefix29 103 3 350 3 := extendChecked29 t2 350 3 (by decide) (by decide) (by decide)
  have t4 : CheckedPrefix29 103 4 175 3 := extendChecked29 t3 175 3 (by decide) (by decide) (by decide)
  have t5 : CheckedPrefix29 103 5 263 4 := extendChecked29 t4 263 4 (by decide) (by decide) (by decide)
  have t6 : CheckedPrefix29 103 6 395 5 := extendChecked29 t5 395 5 (by decide) (by decide) (by decide)
  have t7 : CheckedPrefix29 103 7 593 6 := extendChecked29 t6 593 6 (by decide) (by decide) (by decide)
  have t8 : CheckedPrefix29 103 8 890 7 := extendChecked29 t7 890 7 (by decide) (by decide) (by decide)
  have t9 : CheckedPrefix29 103 9 445 7 := extendChecked29 t8 445 7 (by decide) (by decide) (by decide)
  have t10 : CheckedPrefix29 103 10 668 8 := extendChecked29 t9 668 8 (by decide) (by decide) (by decide)
  have t11 : CheckedPrefix29 103 11 334 8 := extendChecked29 t10 334 8 (by decide) (by decide) (by decide)
  have t12 : CheckedPrefix29 103 12 167 8 := extendChecked29 t11 167 8 (by decide) (by decide) (by decide)
  have t13 : CheckedPrefix29 103 13 251 9 := extendChecked29 t12 251 9 (by decide) (by decide) (by decide)
  have t14 : CheckedPrefix29 103 14 377 10 := extendChecked29 t13 377 10 (by decide) (by decide) (by decide)
  have t15 : CheckedPrefix29 103 15 566 11 := extendChecked29 t14 566 11 (by decide) (by decide) (by decide)
  have t16 : CheckedPrefix29 103 16 283 11 := extendChecked29 t15 283 11 (by decide) (by decide) (by decide)
  have t17 : CheckedPrefix29 103 17 425 12 := extendChecked29 t16 425 12 (by decide) (by decide) (by decide)
  have t18 : CheckedPrefix29 103 18 638 13 := extendChecked29 t17 638 13 (by decide) (by decide) (by decide)
  have t19 : CheckedPrefix29 103 19 319 13 := extendChecked29 t18 319 13 (by decide) (by decide) (by decide)
  have t20 : CheckedPrefix29 103 20 479 14 := extendChecked29 t19 479 14 (by decide) (by decide) (by decide)
  have t21 : CheckedPrefix29 103 21 719 15 := extendChecked29 t20 719 15 (by decide) (by decide) (by decide)
  have t22 : CheckedPrefix29 103 22 1079 16 := extendChecked29 t21 1079 16 (by decide) (by decide) (by decide)
  have t23 : CheckedPrefix29 103 23 1619 17 := extendChecked29 t22 1619 17 (by decide) (by decide) (by decide)
  have t24 : CheckedPrefix29 103 24 2429 18 := extendChecked29 t23 2429 18 (by decide) (by decide) (by decide)
  have t25 : CheckedPrefix29 103 25 3644 19 := extendChecked29 t24 3644 19 (by decide) (by decide) (by decide)
  have t26 : CheckedPrefix29 103 26 1822 19 := extendChecked29 t25 1822 19 (by decide) (by decide) (by decide)
  have t27 : CheckedPrefix29 103 27 911 19 := extendChecked29 t26 911 19 (by decide) (by decide) (by decide)
  have t28 : CheckedPrefix29 103 28 1367 20 := extendChecked29 t27 1367 20 (by decide) (by decide) (by decide)
  have t29 : CheckedPrefix29 103 29 2051 21 := extendChecked29 t28 2051 21 (by decide) (by decide) (by decide)
  have t30 : CheckedPrefix29 103 30 3077 22 := extendChecked29 t29 3077 22 (by decide) (by decide) (by decide)
  have t31 : CheckedPrefix29 103 31 4616 23 := extendChecked29 t30 4616 23 (by decide) (by decide) (by decide)
  have t32 : CheckedPrefix29 103 32 2308 23 := extendChecked29 t31 2308 23 (by decide) (by decide) (by decide)
  have t33 : CheckedPrefix29 103 33 1154 23 := extendChecked29 t32 1154 23 (by decide) (by decide) (by decide)
  have t34 : CheckedPrefix29 103 34 577 23 := extendChecked29 t33 577 23 (by decide) (by decide) (by decide)
  have t35 : CheckedPrefix29 103 35 866 24 := extendChecked29 t34 866 24 (by decide) (by decide) (by decide)
  have t36 : CheckedPrefix29 103 36 433 24 := extendChecked29 t35 433 24 (by decide) (by decide) (by decide)
  have t37 : CheckedPrefix29 103 37 650 25 := extendChecked29 t36 650 25 (by decide) (by decide) (by decide)
  have t38 : CheckedPrefix29 103 38 325 25 := extendChecked29 t37 325 25 (by decide) (by decide) (by decide)
  have t39 : CheckedPrefix29 103 39 488 26 := extendChecked29 t38 488 26 (by decide) (by decide) (by decide)
  have t40 : CheckedPrefix29 103 40 244 26 := extendChecked29 t39 244 26 (by decide) (by decide) (by decide)
  have t41 : CheckedPrefix29 103 41 122 26 := extendChecked29 t40 122 26 (by decide) (by decide) (by decide)
  have t42 : CheckedPrefix29 103 42 61 26 := extendChecked29 t41 61 26 (by decide) (by decide) (by decide)
  have first : FirstCross29 103 42 := by
    refine ⟨?_, t42.safe⟩
    rw [t42.count]
    decide
  have same := cross_unique29 h first
  subst k
  have advance : ∀ i d v w : ℕ, envelope29 i = v →
      (2:ℕ)^d ≤ 3^i → (3:ℕ)^i < 2^(d+1) →
      3*v + 2^d = w → envelope29 (i+1) = w := by
    intro i d v w hv lo hi hw
    have nz : (3:ℕ)^i ≠ 0 := by positivity
    have lb : d ≤ Nat.log2 (3^i) := (Nat.le_log2 nz).2 lo
    have ub : ¬ d+1 ≤ Nat.log2 (3^i) := by
      intro bad
      exact (not_lt_of_ge ((Nat.le_log2 nz).1 bad)) hi
    have eq : Nat.log2 (3^i) = d := by omega
    rw [envelope29, hv, eq]
    exact hw
  have ev0 : envelope29 0 = 0 := by rw [envelope29]
  have ev1 : envelope29 1 = 1 :=
    advance 0 0 0 1 ev0 (by decide) (by decide) (by decide)
  have ev2 : envelope29 2 = 5 :=
    advance 1 1 1 5 ev1 (by decide) (by decide) (by decide)
  have ev3 : envelope29 3 = 23 :=
    advance 2 3 5 23 ev2 (by decide) (by decide) (by decide)
  have ev4 : envelope29 4 = 85 :=
    advance 3 4 23 85 ev3 (by decide) (by decide) (by decide)
  have ev5 : envelope29 5 = 319 :=
    advance 4 6 85 319 ev4 (by decide) (by decide) (by decide)
  have ev6 : envelope29 6 = 1085 :=
    advance 5 7 319 1085 ev5 (by decide) (by decide) (by decide)
  have ev7 : envelope29 7 = 3767 :=
    advance 6 9 1085 3767 ev6 (by decide) (by decide) (by decide)
  have ev8 : envelope29 8 = 13349 :=
    advance 7 11 3767 13349 ev7 (by decide) (by decide) (by decide)
  have ev9 : envelope29 9 = 44143 :=
    advance 8 12 13349 44143 ev8 (by decide) (by decide) (by decide)
  have ev10 : envelope29 10 = 148813 :=
    advance 9 14 44143 148813 ev9 (by decide) (by decide) (by decide)
  have ev11 : envelope29 11 = 479207 :=
    advance 10 15 148813 479207 ev10 (by decide) (by decide) (by decide)
  have ev12 : envelope29 12 = 1568693 :=
    advance 11 17 479207 1568693 ev11 (by decide) (by decide) (by decide)
  have ev13 : envelope29 13 = 5230367 :=
    advance 12 19 1568693 5230367 ev12 (by decide) (by decide) (by decide)
  have ev14 : envelope29 14 = 16739677 :=
    advance 13 20 5230367 16739677 ev13 (by decide) (by decide) (by decide)
  have ev15 : envelope29 15 = 54413335 :=
    advance 14 22 16739677 54413335 ev14 (by decide) (by decide) (by decide)
  have ev16 : envelope29 16 = 171628613 :=
    advance 15 23 54413335 171628613 ev15 (by decide) (by decide) (by decide)
  have ev17 : envelope29 17 = 548440271 :=
    advance 16 25 171628613 548440271 ev16 (by decide) (by decide) (by decide)
  have ev18 : envelope29 18 = 1712429677 :=
    advance 17 26 548440271 1712429677 ev17 (by decide) (by decide) (by decide)
  have ev19 : envelope29 19 = 5405724487 :=
    advance 18 28 1712429677 5405724487 ev18 (by decide) (by decide) (by decide)
  have ev20 : envelope29 20 = 17290915285 :=
    advance 19 30 5405724487 17290915285 ev19 (by decide) (by decide) (by decide)
  have ev21 : envelope29 21 = 54020229503 :=
    advance 20 31 17290915285 54020229503 ev20 (by decide) (by decide) (by decide)
  have ev22 : envelope29 22 = 170650623101 :=
    advance 21 33 54020229503 170650623101 ev21 (by decide) (by decide) (by decide)
  have ev23 : envelope29 23 = 529131738487 :=
    advance 22 34 170650623101 529131738487 ev22 (by decide) (by decide) (by decide)
  have ev24 : envelope29 24 = 1656114692197 :=
    advance 23 36 529131738487 1656114692197 ev23 (by decide) (by decide) (by decide)
  have ev25 : envelope29 25 = 5243221983535 :=
    advance 24 38 1656114692197 5243221983535 ev24 (by decide) (by decide) (by decide)
  have ev26 : envelope29 26 = 16279421764493 :=
    advance 25 39 5243221983535 16279421764493 ev25 (by decide) (by decide) (by decide)
  apply pass_zero29 first
  rw [t42.count, ev26]
  decide

theorem case111_29 (k : ℕ) (h : FirstCross29 111 k) : Pass29 111 k (min 39 k) := by
  have t0 : CheckedPrefix29 111 0 111 0 := by
    constructor
    · rfl
    · rfl
    · intro i hi
      omega
  have t1 : CheckedPrefix29 111 1 167 1 := extendChecked29 t0 167 1 (by decide) (by decide) (by decide)
  have t2 : CheckedPrefix29 111 2 251 2 := extendChecked29 t1 251 2 (by decide) (by decide) (by decide)
  have t3 : CheckedPrefix29 111 3 377 3 := extendChecked29 t2 377 3 (by decide) (by decide) (by decide)
  have t4 : CheckedPrefix29 111 4 566 4 := extendChecked29 t3 566 4 (by decide) (by decide) (by decide)
  have t5 : CheckedPrefix29 111 5 283 4 := extendChecked29 t4 283 4 (by decide) (by decide) (by decide)
  have t6 : CheckedPrefix29 111 6 425 5 := extendChecked29 t5 425 5 (by decide) (by decide) (by decide)
  have t7 : CheckedPrefix29 111 7 638 6 := extendChecked29 t6 638 6 (by decide) (by decide) (by decide)
  have t8 : CheckedPrefix29 111 8 319 6 := extendChecked29 t7 319 6 (by decide) (by decide) (by decide)
  have t9 : CheckedPrefix29 111 9 479 7 := extendChecked29 t8 479 7 (by decide) (by decide) (by decide)
  have t10 : CheckedPrefix29 111 10 719 8 := extendChecked29 t9 719 8 (by decide) (by decide) (by decide)
  have t11 : CheckedPrefix29 111 11 1079 9 := extendChecked29 t10 1079 9 (by decide) (by decide) (by decide)
  have t12 : CheckedPrefix29 111 12 1619 10 := extendChecked29 t11 1619 10 (by decide) (by decide) (by decide)
  have t13 : CheckedPrefix29 111 13 2429 11 := extendChecked29 t12 2429 11 (by decide) (by decide) (by decide)
  have t14 : CheckedPrefix29 111 14 3644 12 := extendChecked29 t13 3644 12 (by decide) (by decide) (by decide)
  have t15 : CheckedPrefix29 111 15 1822 12 := extendChecked29 t14 1822 12 (by decide) (by decide) (by decide)
  have t16 : CheckedPrefix29 111 16 911 12 := extendChecked29 t15 911 12 (by decide) (by decide) (by decide)
  have t17 : CheckedPrefix29 111 17 1367 13 := extendChecked29 t16 1367 13 (by decide) (by decide) (by decide)
  have t18 : CheckedPrefix29 111 18 2051 14 := extendChecked29 t17 2051 14 (by decide) (by decide) (by decide)
  have t19 : CheckedPrefix29 111 19 3077 15 := extendChecked29 t18 3077 15 (by decide) (by decide) (by decide)
  have t20 : CheckedPrefix29 111 20 4616 16 := extendChecked29 t19 4616 16 (by decide) (by decide) (by decide)
  have t21 : CheckedPrefix29 111 21 2308 16 := extendChecked29 t20 2308 16 (by decide) (by decide) (by decide)
  have t22 : CheckedPrefix29 111 22 1154 16 := extendChecked29 t21 1154 16 (by decide) (by decide) (by decide)
  have t23 : CheckedPrefix29 111 23 577 16 := extendChecked29 t22 577 16 (by decide) (by decide) (by decide)
  have t24 : CheckedPrefix29 111 24 866 17 := extendChecked29 t23 866 17 (by decide) (by decide) (by decide)
  have t25 : CheckedPrefix29 111 25 433 17 := extendChecked29 t24 433 17 (by decide) (by decide) (by decide)
  have t26 : CheckedPrefix29 111 26 650 18 := extendChecked29 t25 650 18 (by decide) (by decide) (by decide)
  have t27 : CheckedPrefix29 111 27 325 18 := extendChecked29 t26 325 18 (by decide) (by decide) (by decide)
  have t28 : CheckedPrefix29 111 28 488 19 := extendChecked29 t27 488 19 (by decide) (by decide) (by decide)
  have t29 : CheckedPrefix29 111 29 244 19 := extendChecked29 t28 244 19 (by decide) (by decide) (by decide)
  have t30 : CheckedPrefix29 111 30 122 19 := extendChecked29 t29 122 19 (by decide) (by decide) (by decide)
  have t31 : CheckedPrefix29 111 31 61 19 := extendChecked29 t30 61 19 (by decide) (by decide) (by decide)
  have first : FirstCross29 111 31 := by
    refine ⟨?_, t31.safe⟩
    rw [t31.count]
    decide
  have same := cross_unique29 h first
  subst k
  rw [min_eq_right (by decide : 31 ≤ 39)]
  exact (pass_same_step29 first).mpr (by rw [t31.endpoint]; decide)

theorem case155_29 (k : ℕ) (h : FirstCross29 155 k) : Pass29 155 k (min 39 k) := by
  have t0 : CheckedPrefix29 155 0 155 0 := by
    constructor
    · rfl
    · rfl
    · intro i hi
      omega
  have t1 : CheckedPrefix29 155 1 233 1 := extendChecked29 t0 233 1 (by decide) (by decide) (by decide)
  have t2 : CheckedPrefix29 155 2 350 2 := extendChecked29 t1 350 2 (by decide) (by decide) (by decide)
  have t3 : CheckedPrefix29 155 3 175 2 := extendChecked29 t2 175 2 (by decide) (by decide) (by decide)
  have t4 : CheckedPrefix29 155 4 263 3 := extendChecked29 t3 263 3 (by decide) (by decide) (by decide)
  have t5 : CheckedPrefix29 155 5 395 4 := extendChecked29 t4 395 4 (by decide) (by decide) (by decide)
  have t6 : CheckedPrefix29 155 6 593 5 := extendChecked29 t5 593 5 (by decide) (by decide) (by decide)
  have t7 : CheckedPrefix29 155 7 890 6 := extendChecked29 t6 890 6 (by decide) (by decide) (by decide)
  have t8 : CheckedPrefix29 155 8 445 6 := extendChecked29 t7 445 6 (by decide) (by decide) (by decide)
  have t9 : CheckedPrefix29 155 9 668 7 := extendChecked29 t8 668 7 (by decide) (by decide) (by decide)
  have t10 : CheckedPrefix29 155 10 334 7 := extendChecked29 t9 334 7 (by decide) (by decide) (by decide)
  have t11 : CheckedPrefix29 155 11 167 7 := extendChecked29 t10 167 7 (by decide) (by decide) (by decide)
  have t12 : CheckedPrefix29 155 12 251 8 := extendChecked29 t11 251 8 (by decide) (by decide) (by decide)
  have t13 : CheckedPrefix29 155 13 377 9 := extendChecked29 t12 377 9 (by decide) (by decide) (by decide)
  have t14 : CheckedPrefix29 155 14 566 10 := extendChecked29 t13 566 10 (by decide) (by decide) (by decide)
  have t15 : CheckedPrefix29 155 15 283 10 := extendChecked29 t14 283 10 (by decide) (by decide) (by decide)
  have t16 : CheckedPrefix29 155 16 425 11 := extendChecked29 t15 425 11 (by decide) (by decide) (by decide)
  have t17 : CheckedPrefix29 155 17 638 12 := extendChecked29 t16 638 12 (by decide) (by decide) (by decide)
  have t18 : CheckedPrefix29 155 18 319 12 := extendChecked29 t17 319 12 (by decide) (by decide) (by decide)
  have t19 : CheckedPrefix29 155 19 479 13 := extendChecked29 t18 479 13 (by decide) (by decide) (by decide)
  have t20 : CheckedPrefix29 155 20 719 14 := extendChecked29 t19 719 14 (by decide) (by decide) (by decide)
  have t21 : CheckedPrefix29 155 21 1079 15 := extendChecked29 t20 1079 15 (by decide) (by decide) (by decide)
  have t22 : CheckedPrefix29 155 22 1619 16 := extendChecked29 t21 1619 16 (by decide) (by decide) (by decide)
  have t23 : CheckedPrefix29 155 23 2429 17 := extendChecked29 t22 2429 17 (by decide) (by decide) (by decide)
  have t24 : CheckedPrefix29 155 24 3644 18 := extendChecked29 t23 3644 18 (by decide) (by decide) (by decide)
  have t25 : CheckedPrefix29 155 25 1822 18 := extendChecked29 t24 1822 18 (by decide) (by decide) (by decide)
  have t26 : CheckedPrefix29 155 26 911 18 := extendChecked29 t25 911 18 (by decide) (by decide) (by decide)
  have t27 : CheckedPrefix29 155 27 1367 19 := extendChecked29 t26 1367 19 (by decide) (by decide) (by decide)
  have t28 : CheckedPrefix29 155 28 2051 20 := extendChecked29 t27 2051 20 (by decide) (by decide) (by decide)
  have t29 : CheckedPrefix29 155 29 3077 21 := extendChecked29 t28 3077 21 (by decide) (by decide) (by decide)
  have t30 : CheckedPrefix29 155 30 4616 22 := extendChecked29 t29 4616 22 (by decide) (by decide) (by decide)
  have t31 : CheckedPrefix29 155 31 2308 22 := extendChecked29 t30 2308 22 (by decide) (by decide) (by decide)
  have t32 : CheckedPrefix29 155 32 1154 22 := extendChecked29 t31 1154 22 (by decide) (by decide) (by decide)
  have t33 : CheckedPrefix29 155 33 577 22 := extendChecked29 t32 577 22 (by decide) (by decide) (by decide)
  have t34 : CheckedPrefix29 155 34 866 23 := extendChecked29 t33 866 23 (by decide) (by decide) (by decide)
  have t35 : CheckedPrefix29 155 35 433 23 := extendChecked29 t34 433 23 (by decide) (by decide) (by decide)
  have t36 : CheckedPrefix29 155 36 650 24 := extendChecked29 t35 650 24 (by decide) (by decide) (by decide)
  have t37 : CheckedPrefix29 155 37 325 24 := extendChecked29 t36 325 24 (by decide) (by decide) (by decide)
  have t38 : CheckedPrefix29 155 38 488 25 := extendChecked29 t37 488 25 (by decide) (by decide) (by decide)
  have t39 : CheckedPrefix29 155 39 244 25 := extendChecked29 t38 244 25 (by decide) (by decide) (by decide)
  have t40 : CheckedPrefix29 155 40 122 25 := extendChecked29 t39 122 25 (by decide) (by decide) (by decide)
  have first : FirstCross29 155 40 := by
    refine ⟨?_, t40.safe⟩
    rw [t40.count]
    decide
  have same := cross_unique29 h first
  subst k
  have advance : ∀ i d v w : ℕ, envelope29 i = v →
      (2:ℕ)^d ≤ 3^i → (3:ℕ)^i < 2^(d+1) →
      3*v + 2^d = w → envelope29 (i+1) = w := by
    intro i d v w hv lo hi hw
    have nz : (3:ℕ)^i ≠ 0 := by positivity
    have lb : d ≤ Nat.log2 (3^i) := (Nat.le_log2 nz).2 lo
    have ub : ¬ d+1 ≤ Nat.log2 (3^i) := by
      intro bad
      exact (not_lt_of_ge ((Nat.le_log2 nz).1 bad)) hi
    have eq : Nat.log2 (3^i) = d := by omega
    rw [envelope29, hv, eq]
    exact hw
  have ev0 : envelope29 0 = 0 := by rw [envelope29]
  have ev1 : envelope29 1 = 1 :=
    advance 0 0 0 1 ev0 (by decide) (by decide) (by decide)
  have ev2 : envelope29 2 = 5 :=
    advance 1 1 1 5 ev1 (by decide) (by decide) (by decide)
  have ev3 : envelope29 3 = 23 :=
    advance 2 3 5 23 ev2 (by decide) (by decide) (by decide)
  have ev4 : envelope29 4 = 85 :=
    advance 3 4 23 85 ev3 (by decide) (by decide) (by decide)
  have ev5 : envelope29 5 = 319 :=
    advance 4 6 85 319 ev4 (by decide) (by decide) (by decide)
  have ev6 : envelope29 6 = 1085 :=
    advance 5 7 319 1085 ev5 (by decide) (by decide) (by decide)
  have ev7 : envelope29 7 = 3767 :=
    advance 6 9 1085 3767 ev6 (by decide) (by decide) (by decide)
  have ev8 : envelope29 8 = 13349 :=
    advance 7 11 3767 13349 ev7 (by decide) (by decide) (by decide)
  have ev9 : envelope29 9 = 44143 :=
    advance 8 12 13349 44143 ev8 (by decide) (by decide) (by decide)
  have ev10 : envelope29 10 = 148813 :=
    advance 9 14 44143 148813 ev9 (by decide) (by decide) (by decide)
  have ev11 : envelope29 11 = 479207 :=
    advance 10 15 148813 479207 ev10 (by decide) (by decide) (by decide)
  have ev12 : envelope29 12 = 1568693 :=
    advance 11 17 479207 1568693 ev11 (by decide) (by decide) (by decide)
  have ev13 : envelope29 13 = 5230367 :=
    advance 12 19 1568693 5230367 ev12 (by decide) (by decide) (by decide)
  have ev14 : envelope29 14 = 16739677 :=
    advance 13 20 5230367 16739677 ev13 (by decide) (by decide) (by decide)
  have ev15 : envelope29 15 = 54413335 :=
    advance 14 22 16739677 54413335 ev14 (by decide) (by decide) (by decide)
  have ev16 : envelope29 16 = 171628613 :=
    advance 15 23 54413335 171628613 ev15 (by decide) (by decide) (by decide)
  have ev17 : envelope29 17 = 548440271 :=
    advance 16 25 171628613 548440271 ev16 (by decide) (by decide) (by decide)
  have ev18 : envelope29 18 = 1712429677 :=
    advance 17 26 548440271 1712429677 ev17 (by decide) (by decide) (by decide)
  have ev19 : envelope29 19 = 5405724487 :=
    advance 18 28 1712429677 5405724487 ev18 (by decide) (by decide) (by decide)
  have ev20 : envelope29 20 = 17290915285 :=
    advance 19 30 5405724487 17290915285 ev19 (by decide) (by decide) (by decide)
  have ev21 : envelope29 21 = 54020229503 :=
    advance 20 31 17290915285 54020229503 ev20 (by decide) (by decide) (by decide)
  have ev22 : envelope29 22 = 170650623101 :=
    advance 21 33 54020229503 170650623101 ev21 (by decide) (by decide) (by decide)
  have ev23 : envelope29 23 = 529131738487 :=
    advance 22 34 170650623101 529131738487 ev22 (by decide) (by decide) (by decide)
  have ev24 : envelope29 24 = 1656114692197 :=
    advance 23 36 529131738487 1656114692197 ev23 (by decide) (by decide) (by decide)
  have ev25 : envelope29 25 = 5243221983535 :=
    advance 24 38 1656114692197 5243221983535 ev24 (by decide) (by decide) (by decide)
  apply pass_zero29 first
  rw [t40.count, ev25]
  decide

theorem case167_29 (k : ℕ) (h : FirstCross29 167 k) : Pass29 167 k (min 39 k) := by
  have t0 : CheckedPrefix29 167 0 167 0 := by
    constructor
    · rfl
    · rfl
    · intro i hi
      omega
  have t1 : CheckedPrefix29 167 1 251 1 := extendChecked29 t0 251 1 (by decide) (by decide) (by decide)
  have t2 : CheckedPrefix29 167 2 377 2 := extendChecked29 t1 377 2 (by decide) (by decide) (by decide)
  have t3 : CheckedPrefix29 167 3 566 3 := extendChecked29 t2 566 3 (by decide) (by decide) (by decide)
  have t4 : CheckedPrefix29 167 4 283 3 := extendChecked29 t3 283 3 (by decide) (by decide) (by decide)
  have t5 : CheckedPrefix29 167 5 425 4 := extendChecked29 t4 425 4 (by decide) (by decide) (by decide)
  have t6 : CheckedPrefix29 167 6 638 5 := extendChecked29 t5 638 5 (by decide) (by decide) (by decide)
  have t7 : CheckedPrefix29 167 7 319 5 := extendChecked29 t6 319 5 (by decide) (by decide) (by decide)
  have t8 : CheckedPrefix29 167 8 479 6 := extendChecked29 t7 479 6 (by decide) (by decide) (by decide)
  have t9 : CheckedPrefix29 167 9 719 7 := extendChecked29 t8 719 7 (by decide) (by decide) (by decide)
  have t10 : CheckedPrefix29 167 10 1079 8 := extendChecked29 t9 1079 8 (by decide) (by decide) (by decide)
  have t11 : CheckedPrefix29 167 11 1619 9 := extendChecked29 t10 1619 9 (by decide) (by decide) (by decide)
  have t12 : CheckedPrefix29 167 12 2429 10 := extendChecked29 t11 2429 10 (by decide) (by decide) (by decide)
  have t13 : CheckedPrefix29 167 13 3644 11 := extendChecked29 t12 3644 11 (by decide) (by decide) (by decide)
  have t14 : CheckedPrefix29 167 14 1822 11 := extendChecked29 t13 1822 11 (by decide) (by decide) (by decide)
  have t15 : CheckedPrefix29 167 15 911 11 := extendChecked29 t14 911 11 (by decide) (by decide) (by decide)
  have t16 : CheckedPrefix29 167 16 1367 12 := extendChecked29 t15 1367 12 (by decide) (by decide) (by decide)
  have t17 : CheckedPrefix29 167 17 2051 13 := extendChecked29 t16 2051 13 (by decide) (by decide) (by decide)
  have t18 : CheckedPrefix29 167 18 3077 14 := extendChecked29 t17 3077 14 (by decide) (by decide) (by decide)
  have t19 : CheckedPrefix29 167 19 4616 15 := extendChecked29 t18 4616 15 (by decide) (by decide) (by decide)
  have t20 : CheckedPrefix29 167 20 2308 15 := extendChecked29 t19 2308 15 (by decide) (by decide) (by decide)
  have t21 : CheckedPrefix29 167 21 1154 15 := extendChecked29 t20 1154 15 (by decide) (by decide) (by decide)
  have t22 : CheckedPrefix29 167 22 577 15 := extendChecked29 t21 577 15 (by decide) (by decide) (by decide)
  have t23 : CheckedPrefix29 167 23 866 16 := extendChecked29 t22 866 16 (by decide) (by decide) (by decide)
  have t24 : CheckedPrefix29 167 24 433 16 := extendChecked29 t23 433 16 (by decide) (by decide) (by decide)
  have t25 : CheckedPrefix29 167 25 650 17 := extendChecked29 t24 650 17 (by decide) (by decide) (by decide)
  have t26 : CheckedPrefix29 167 26 325 17 := extendChecked29 t25 325 17 (by decide) (by decide) (by decide)
  have t27 : CheckedPrefix29 167 27 488 18 := extendChecked29 t26 488 18 (by decide) (by decide) (by decide)
  have t28 : CheckedPrefix29 167 28 244 18 := extendChecked29 t27 244 18 (by decide) (by decide) (by decide)
  have t29 : CheckedPrefix29 167 29 122 18 := extendChecked29 t28 122 18 (by decide) (by decide) (by decide)
  have first : FirstCross29 167 29 := by
    refine ⟨?_, t29.safe⟩
    rw [t29.count]
    decide
  have same := cross_unique29 h first
  subst k
  rw [min_eq_right (by decide : 29 ≤ 39)]
  exact (pass_same_step29 first).mpr (by rw [t29.endpoint]; decide)

theorem case223_29 (k : ℕ) (h : FirstCross29 223 k) : Pass29 223 k (min 39 k) := by
  have t0 : CheckedPrefix29 223 0 223 0 := by
    constructor
    · rfl
    · rfl
    · intro i hi
      omega
  have t1 : CheckedPrefix29 223 1 335 1 := extendChecked29 t0 335 1 (by decide) (by decide) (by decide)
  have t2 : CheckedPrefix29 223 2 503 2 := extendChecked29 t1 503 2 (by decide) (by decide) (by decide)
  have t3 : CheckedPrefix29 223 3 755 3 := extendChecked29 t2 755 3 (by decide) (by decide) (by decide)
  have t4 : CheckedPrefix29 223 4 1133 4 := extendChecked29 t3 1133 4 (by decide) (by decide) (by decide)
  have t5 : CheckedPrefix29 223 5 1700 5 := extendChecked29 t4 1700 5 (by decide) (by decide) (by decide)
  have t6 : CheckedPrefix29 223 6 850 5 := extendChecked29 t5 850 5 (by decide) (by decide) (by decide)
  have t7 : CheckedPrefix29 223 7 425 5 := extendChecked29 t6 425 5 (by decide) (by decide) (by decide)
  have t8 : CheckedPrefix29 223 8 638 6 := extendChecked29 t7 638 6 (by decide) (by decide) (by decide)
  have t9 : CheckedPrefix29 223 9 319 6 := extendChecked29 t8 319 6 (by decide) (by decide) (by decide)
  have t10 : CheckedPrefix29 223 10 479 7 := extendChecked29 t9 479 7 (by decide) (by decide) (by decide)
  have t11 : CheckedPrefix29 223 11 719 8 := extendChecked29 t10 719 8 (by decide) (by decide) (by decide)
  have t12 : CheckedPrefix29 223 12 1079 9 := extendChecked29 t11 1079 9 (by decide) (by decide) (by decide)
  have t13 : CheckedPrefix29 223 13 1619 10 := extendChecked29 t12 1619 10 (by decide) (by decide) (by decide)
  have t14 : CheckedPrefix29 223 14 2429 11 := extendChecked29 t13 2429 11 (by decide) (by decide) (by decide)
  have t15 : CheckedPrefix29 223 15 3644 12 := extendChecked29 t14 3644 12 (by decide) (by decide) (by decide)
  have t16 : CheckedPrefix29 223 16 1822 12 := extendChecked29 t15 1822 12 (by decide) (by decide) (by decide)
  have t17 : CheckedPrefix29 223 17 911 12 := extendChecked29 t16 911 12 (by decide) (by decide) (by decide)
  have t18 : CheckedPrefix29 223 18 1367 13 := extendChecked29 t17 1367 13 (by decide) (by decide) (by decide)
  have t19 : CheckedPrefix29 223 19 2051 14 := extendChecked29 t18 2051 14 (by decide) (by decide) (by decide)
  have t20 : CheckedPrefix29 223 20 3077 15 := extendChecked29 t19 3077 15 (by decide) (by decide) (by decide)
  have t21 : CheckedPrefix29 223 21 4616 16 := extendChecked29 t20 4616 16 (by decide) (by decide) (by decide)
  have t22 : CheckedPrefix29 223 22 2308 16 := extendChecked29 t21 2308 16 (by decide) (by decide) (by decide)
  have t23 : CheckedPrefix29 223 23 1154 16 := extendChecked29 t22 1154 16 (by decide) (by decide) (by decide)
  have t24 : CheckedPrefix29 223 24 577 16 := extendChecked29 t23 577 16 (by decide) (by decide) (by decide)
  have t25 : CheckedPrefix29 223 25 866 17 := extendChecked29 t24 866 17 (by decide) (by decide) (by decide)
  have t26 : CheckedPrefix29 223 26 433 17 := extendChecked29 t25 433 17 (by decide) (by decide) (by decide)
  have t27 : CheckedPrefix29 223 27 650 18 := extendChecked29 t26 650 18 (by decide) (by decide) (by decide)
  have t28 : CheckedPrefix29 223 28 325 18 := extendChecked29 t27 325 18 (by decide) (by decide) (by decide)
  have t29 : CheckedPrefix29 223 29 488 19 := extendChecked29 t28 488 19 (by decide) (by decide) (by decide)
  have t30 : CheckedPrefix29 223 30 244 19 := extendChecked29 t29 244 19 (by decide) (by decide) (by decide)
  have t31 : CheckedPrefix29 223 31 122 19 := extendChecked29 t30 122 19 (by decide) (by decide) (by decide)
  have first : FirstCross29 223 31 := by
    refine ⟨?_, t31.safe⟩
    rw [t31.count]
    decide
  have same := cross_unique29 h first
  subst k
  rw [min_eq_right (by decide : 31 ≤ 39)]
  exact (pass_same_step29 first).mpr (by rw [t31.endpoint]; decide)

theorem case251_29 (k : ℕ) (h : FirstCross29 251 k) : Pass29 251 k (min 39 k) := by
  have t0 : CheckedPrefix29 251 0 251 0 := by
    constructor
    · rfl
    · rfl
    · intro i hi
      omega
  have t1 : CheckedPrefix29 251 1 377 1 := extendChecked29 t0 377 1 (by decide) (by decide) (by decide)
  have t2 : CheckedPrefix29 251 2 566 2 := extendChecked29 t1 566 2 (by decide) (by decide) (by decide)
  have t3 : CheckedPrefix29 251 3 283 2 := extendChecked29 t2 283 2 (by decide) (by decide) (by decide)
  have t4 : CheckedPrefix29 251 4 425 3 := extendChecked29 t3 425 3 (by decide) (by decide) (by decide)
  have t5 : CheckedPrefix29 251 5 638 4 := extendChecked29 t4 638 4 (by decide) (by decide) (by decide)
  have t6 : CheckedPrefix29 251 6 319 4 := extendChecked29 t5 319 4 (by decide) (by decide) (by decide)
  have t7 : CheckedPrefix29 251 7 479 5 := extendChecked29 t6 479 5 (by decide) (by decide) (by decide)
  have t8 : CheckedPrefix29 251 8 719 6 := extendChecked29 t7 719 6 (by decide) (by decide) (by decide)
  have t9 : CheckedPrefix29 251 9 1079 7 := extendChecked29 t8 1079 7 (by decide) (by decide) (by decide)
  have t10 : CheckedPrefix29 251 10 1619 8 := extendChecked29 t9 1619 8 (by decide) (by decide) (by decide)
  have t11 : CheckedPrefix29 251 11 2429 9 := extendChecked29 t10 2429 9 (by decide) (by decide) (by decide)
  have t12 : CheckedPrefix29 251 12 3644 10 := extendChecked29 t11 3644 10 (by decide) (by decide) (by decide)
  have t13 : CheckedPrefix29 251 13 1822 10 := extendChecked29 t12 1822 10 (by decide) (by decide) (by decide)
  have t14 : CheckedPrefix29 251 14 911 10 := extendChecked29 t13 911 10 (by decide) (by decide) (by decide)
  have t15 : CheckedPrefix29 251 15 1367 11 := extendChecked29 t14 1367 11 (by decide) (by decide) (by decide)
  have t16 : CheckedPrefix29 251 16 2051 12 := extendChecked29 t15 2051 12 (by decide) (by decide) (by decide)
  have t17 : CheckedPrefix29 251 17 3077 13 := extendChecked29 t16 3077 13 (by decide) (by decide) (by decide)
  have t18 : CheckedPrefix29 251 18 4616 14 := extendChecked29 t17 4616 14 (by decide) (by decide) (by decide)
  have t19 : CheckedPrefix29 251 19 2308 14 := extendChecked29 t18 2308 14 (by decide) (by decide) (by decide)
  have t20 : CheckedPrefix29 251 20 1154 14 := extendChecked29 t19 1154 14 (by decide) (by decide) (by decide)
  have t21 : CheckedPrefix29 251 21 577 14 := extendChecked29 t20 577 14 (by decide) (by decide) (by decide)
  have t22 : CheckedPrefix29 251 22 866 15 := extendChecked29 t21 866 15 (by decide) (by decide) (by decide)
  have t23 : CheckedPrefix29 251 23 433 15 := extendChecked29 t22 433 15 (by decide) (by decide) (by decide)
  have t24 : CheckedPrefix29 251 24 650 16 := extendChecked29 t23 650 16 (by decide) (by decide) (by decide)
  have t25 : CheckedPrefix29 251 25 325 16 := extendChecked29 t24 325 16 (by decide) (by decide) (by decide)
  have t26 : CheckedPrefix29 251 26 488 17 := extendChecked29 t25 488 17 (by decide) (by decide) (by decide)
  have t27 : CheckedPrefix29 251 27 244 17 := extendChecked29 t26 244 17 (by decide) (by decide) (by decide)
  have first : FirstCross29 251 27 := by
    refine ⟨?_, t27.safe⟩
    rw [t27.count]
    decide
  have same := cross_unique29 h first
  subst k
  rw [min_eq_right (by decide : 27 ≤ 39)]
  exact (pass_same_step29 first).mpr (by rw [t27.endpoint]; decide)

#print axioms case27_29
#print axioms case31_29
#print axioms case47_29
#print axioms case63_29
#print axioms case71_29
#print axioms case91_29
#print axioms case103_29
#print axioms case111_29
#print axioms case155_29
#print axioms case167_29
#print axioms case223_29
#print axioms case251_29
end CRF.Block29
