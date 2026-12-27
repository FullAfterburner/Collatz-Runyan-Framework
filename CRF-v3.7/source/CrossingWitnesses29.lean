import PrefixCredit29
namespace CRF.Block29

structure CheckedPrefix29 (n j x a : ℕ) : Prop where
  endpoint : run j n = x
  count : prefixOdds j n = a
  safe : ∀ i : ℕ, i < j → 2^i ≤ 3^prefixOdds i n

theorem extendChecked29 {n j x a : ℕ} (h : CheckedPrefix29 n j x a)
    (y b : ℕ) (ok : (2:ℕ)^j ≤ 3^a) (hy : step x = y) (hb : a+x%2 = b) :
    CheckedPrefix29 n (j+1) y b := by
  constructor
  · rw [orbit_end29, h.endpoint, hy]
  · rw [odds_end29, h.count, h.endpoint, hb]
  · intro i hi
    by_cases e : i = j
    · subst i
      rw [h.count]
      exact ok
    exact h.safe i (by omega)

set_option maxHeartbeats 8000000 in
theorem recordedEnvelope29 :

    envelope29 13 = 5230367 ∧
    envelope29 25 = 5243221983535 ∧
    envelope29 28 = 157509912158197 ∧
    envelope29 34 = 138697322425598125 ∧
    envelope29 37 = 4078094077916566079 := by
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
  have ev36 : envelope29 36 = 1311326296613570069 :=
    advance 35 55 425099166531535367 1311326296613570069 ev35 (by decide) (by decide) (by decide)
  have ev37 : envelope29 37 = 4078094077916566079 :=
    advance 36 57 1311326296613570069 4078094077916566079 ev36 (by decide) (by decide) (by decide)
  exact ⟨ev13, ev25, ev28, ev34, ev37⟩

set_option maxHeartbeats 8000000 in
theorem witness27_29 :
    FirstCross29 27 59 ∧
    (2^59 - 3^prefixOdds 59 27)*27 ≤ envelope29 (prefixOdds 59 27) ∧
    run 59 27 = 23 ∧ run 59 27 < 27 := by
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
  obtain ⟨ev13, ev25, ev28, ev34, ev37⟩ := recordedEnvelope29
  have cross : FirstCross29 27 59 := by
    refine ⟨?_, t59.safe⟩
    rw [t59.count]
    decide
  have saved : Credit29 27 17 2401888 := by
    unfold Credit29
    rw [t17.count, t17.endpoint, ev13]
    decide
  refine ⟨cross, ?_, t59.endpoint, ?_⟩
  · rw [t59.count, ev37]
    decide
  · apply refined_descent29 cross (by decide : 17 ≤ 59) saved
    rw [t59.count, t17.count, ev37]
    decide

set_option maxHeartbeats 8000000 in
theorem witness47_29 :
    FirstCross29 47 54 ∧
    (2^54 - 3^prefixOdds 54 47)*47 ≤ envelope29 (prefixOdds 54 47) ∧
    run 54 47 = 46 ∧ run 54 47 < 47 := by
  have t0 : CheckedPrefix29 47 0 47 0 := by
    constructor
    · rfl
    · rfl
    · intro i hi
      omega
  have t1 : CheckedPrefix29 47 1 71 1 := extendChecked29 t0 71 1 (by decide) (by decide) (by decide)
  have t2 : CheckedPrefix29 47 2 107 2 := extendChecked29 t1 107 2 (by decide) (by decide) (by decide)
  have t3 : CheckedPrefix29 47 3 161 3 := extendChecked29 t2 161 3 (by decide) (by decide) (by decide)
  have t4 : CheckedPrefix29 47 4 242 4 := extendChecked29 t3 242 4 (by decide) (by decide) (by decide)
  have t5 : CheckedPrefix29 47 5 121 4 := extendChecked29 t4 121 4 (by decide) (by decide) (by decide)
  have t6 : CheckedPrefix29 47 6 182 5 := extendChecked29 t5 182 5 (by decide) (by decide) (by decide)
  have t7 : CheckedPrefix29 47 7 91 5 := extendChecked29 t6 91 5 (by decide) (by decide) (by decide)
  have t8 : CheckedPrefix29 47 8 137 6 := extendChecked29 t7 137 6 (by decide) (by decide) (by decide)
  have t9 : CheckedPrefix29 47 9 206 7 := extendChecked29 t8 206 7 (by decide) (by decide) (by decide)
  have t10 : CheckedPrefix29 47 10 103 7 := extendChecked29 t9 103 7 (by decide) (by decide) (by decide)
  have t11 : CheckedPrefix29 47 11 155 8 := extendChecked29 t10 155 8 (by decide) (by decide) (by decide)
  have t12 : CheckedPrefix29 47 12 233 9 := extendChecked29 t11 233 9 (by decide) (by decide) (by decide)
  have t13 : CheckedPrefix29 47 13 350 10 := extendChecked29 t12 350 10 (by decide) (by decide) (by decide)
  have t14 : CheckedPrefix29 47 14 175 10 := extendChecked29 t13 175 10 (by decide) (by decide) (by decide)
  have t15 : CheckedPrefix29 47 15 263 11 := extendChecked29 t14 263 11 (by decide) (by decide) (by decide)
  have t16 : CheckedPrefix29 47 16 395 12 := extendChecked29 t15 395 12 (by decide) (by decide) (by decide)
  have t17 : CheckedPrefix29 47 17 593 13 := extendChecked29 t16 593 13 (by decide) (by decide) (by decide)
  have t18 : CheckedPrefix29 47 18 890 14 := extendChecked29 t17 890 14 (by decide) (by decide) (by decide)
  have t19 : CheckedPrefix29 47 19 445 14 := extendChecked29 t18 445 14 (by decide) (by decide) (by decide)
  have t20 : CheckedPrefix29 47 20 668 15 := extendChecked29 t19 668 15 (by decide) (by decide) (by decide)
  have t21 : CheckedPrefix29 47 21 334 15 := extendChecked29 t20 334 15 (by decide) (by decide) (by decide)
  have t22 : CheckedPrefix29 47 22 167 15 := extendChecked29 t21 167 15 (by decide) (by decide) (by decide)
  have t23 : CheckedPrefix29 47 23 251 16 := extendChecked29 t22 251 16 (by decide) (by decide) (by decide)
  have t24 : CheckedPrefix29 47 24 377 17 := extendChecked29 t23 377 17 (by decide) (by decide) (by decide)
  have t25 : CheckedPrefix29 47 25 566 18 := extendChecked29 t24 566 18 (by decide) (by decide) (by decide)
  have t26 : CheckedPrefix29 47 26 283 18 := extendChecked29 t25 283 18 (by decide) (by decide) (by decide)
  have t27 : CheckedPrefix29 47 27 425 19 := extendChecked29 t26 425 19 (by decide) (by decide) (by decide)
  have t28 : CheckedPrefix29 47 28 638 20 := extendChecked29 t27 638 20 (by decide) (by decide) (by decide)
  have t29 : CheckedPrefix29 47 29 319 20 := extendChecked29 t28 319 20 (by decide) (by decide) (by decide)
  have t30 : CheckedPrefix29 47 30 479 21 := extendChecked29 t29 479 21 (by decide) (by decide) (by decide)
  have t31 : CheckedPrefix29 47 31 719 22 := extendChecked29 t30 719 22 (by decide) (by decide) (by decide)
  have t32 : CheckedPrefix29 47 32 1079 23 := extendChecked29 t31 1079 23 (by decide) (by decide) (by decide)
  have t33 : CheckedPrefix29 47 33 1619 24 := extendChecked29 t32 1619 24 (by decide) (by decide) (by decide)
  have t34 : CheckedPrefix29 47 34 2429 25 := extendChecked29 t33 2429 25 (by decide) (by decide) (by decide)
  have t35 : CheckedPrefix29 47 35 3644 26 := extendChecked29 t34 3644 26 (by decide) (by decide) (by decide)
  have t36 : CheckedPrefix29 47 36 1822 26 := extendChecked29 t35 1822 26 (by decide) (by decide) (by decide)
  have t37 : CheckedPrefix29 47 37 911 26 := extendChecked29 t36 911 26 (by decide) (by decide) (by decide)
  have t38 : CheckedPrefix29 47 38 1367 27 := extendChecked29 t37 1367 27 (by decide) (by decide) (by decide)
  have t39 : CheckedPrefix29 47 39 2051 28 := extendChecked29 t38 2051 28 (by decide) (by decide) (by decide)
  have t40 : CheckedPrefix29 47 40 3077 29 := extendChecked29 t39 3077 29 (by decide) (by decide) (by decide)
  have t41 : CheckedPrefix29 47 41 4616 30 := extendChecked29 t40 4616 30 (by decide) (by decide) (by decide)
  have t42 : CheckedPrefix29 47 42 2308 30 := extendChecked29 t41 2308 30 (by decide) (by decide) (by decide)
  have t43 : CheckedPrefix29 47 43 1154 30 := extendChecked29 t42 1154 30 (by decide) (by decide) (by decide)
  have t44 : CheckedPrefix29 47 44 577 30 := extendChecked29 t43 577 30 (by decide) (by decide) (by decide)
  have t45 : CheckedPrefix29 47 45 866 31 := extendChecked29 t44 866 31 (by decide) (by decide) (by decide)
  have t46 : CheckedPrefix29 47 46 433 31 := extendChecked29 t45 433 31 (by decide) (by decide) (by decide)
  have t47 : CheckedPrefix29 47 47 650 32 := extendChecked29 t46 650 32 (by decide) (by decide) (by decide)
  have t48 : CheckedPrefix29 47 48 325 32 := extendChecked29 t47 325 32 (by decide) (by decide) (by decide)
  have t49 : CheckedPrefix29 47 49 488 33 := extendChecked29 t48 488 33 (by decide) (by decide) (by decide)
  have t50 : CheckedPrefix29 47 50 244 33 := extendChecked29 t49 244 33 (by decide) (by decide) (by decide)
  have t51 : CheckedPrefix29 47 51 122 33 := extendChecked29 t50 122 33 (by decide) (by decide) (by decide)
  have t52 : CheckedPrefix29 47 52 61 33 := extendChecked29 t51 61 33 (by decide) (by decide) (by decide)
  have t53 : CheckedPrefix29 47 53 92 34 := extendChecked29 t52 92 34 (by decide) (by decide) (by decide)
  have t54 : CheckedPrefix29 47 54 46 34 := extendChecked29 t53 46 34 (by decide) (by decide) (by decide)
  obtain ⟨ev13, ev25, ev28, ev34, ev37⟩ := recordedEnvelope29
  have cross : FirstCross29 47 54 := by
    refine ⟨?_, t54.safe⟩
    rw [t54.count]
    decide
  have saved : Credit29 47 39 105169983257076 := by
    unfold Credit29
    rw [t39.count, t39.endpoint, ev28]
    decide
  refine ⟨cross, ?_, t54.endpoint, ?_⟩
  · rw [t54.count, ev34]
    decide
  · apply refined_descent29 cross (by decide : 39 ≤ 54) saved
    rw [t54.count, t39.count, ev34]
    decide

set_option maxHeartbeats 8000000 in
theorem witness63_29 :
    FirstCross29 63 54 ∧
    (2^54 - 3^prefixOdds 54 63)*63 ≤ envelope29 (prefixOdds 54 63) ∧
    run 54 63 = 61 ∧ run 54 63 < 63 := by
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
  obtain ⟨ev13, ev25, ev28, ev34, ev37⟩ := recordedEnvelope29
  have cross : FirstCross29 63 54 := by
    refine ⟨?_, t54.safe⟩
    rw [t54.count]
    decide
  have saved : Credit29 63 35 2993987960652 := by
    unfold Credit29
    rw [t35.count, t35.endpoint, ev25]
    decide
  refine ⟨cross, ?_, t54.endpoint, ?_⟩
  · rw [t54.count, ev34]
    decide
  · apply refined_descent29 cross (by decide : 35 ≤ 54) saved
    rw [t54.count, t35.count, ev34]
    decide

#print axioms extendChecked29
#print axioms recordedEnvelope29
#print axioms witness27_29
#print axioms witness47_29
#print axioms witness63_29
end CRF.Block29
