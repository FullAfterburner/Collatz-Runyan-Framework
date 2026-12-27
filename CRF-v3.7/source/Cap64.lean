import PrefixThreshold29
namespace CRF.Block29
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096

theorem cap64_29 (s k : ℕ) (hk : k ≤ 64) (hc : 3^s < (2:ℕ)^k) :
    envelope29 s < (2^k-3^s)*282 := by
  have hs : s ≤ 40 := by
    by_contra! gt
    have e : (3:ℕ)^41 ≤ 3^s := Nat.pow_le_pow_right (by decide) gt
    have f : (2:ℕ)^k ≤ 2^64 := Nat.pow_le_pow_right (by decide) hk
    have g : (2:ℕ)^64 < 3^41 := by decide
    omega
  have transfer : ∀ i d : ℕ, 3^i < (2:ℕ)^k → (2:ℕ)^(d-1) ≤ 3^i →
      envelope29 i < (2^d-3^i)*282 → envelope29 i < (2^k-3^i)*282 := by
    intro i d small lo bound
    have hd : d ≤ k := by
      by_contra! bad
      have e : (2:ℕ)^k ≤ 2^(d-1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have t : (2:ℕ)^d ≤ 2^k := Nat.pow_le_pow_right (by decide) hd
    omega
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
  have ev38 : envelope29 38 = 12522512609901409981 :=
    advance 37 58 4078094077916566079 12522512609901409981 ev37 (by decide) (by decide) (by decide)
  have ev39 : envelope29 39 = 38720459334311076919 :=
    advance 38 60 12522512609901409981 38720459334311076919 ev38 (by decide) (by decide) (by decide)
  have ev40 : envelope29 40 = 118467221012146924709 :=
    advance 39 61 38720459334311076919 118467221012146924709 ev39 (by decide) (by decide) (by decide)
  interval_cases s
  · exact transfer 0 1 hc (by decide) (by rw [ev0]; decide)
  · exact transfer 1 2 hc (by decide) (by rw [ev1]; decide)
  · exact transfer 2 4 hc (by decide) (by rw [ev2]; decide)
  · exact transfer 3 5 hc (by decide) (by rw [ev3]; decide)
  · exact transfer 4 7 hc (by decide) (by rw [ev4]; decide)
  · exact transfer 5 8 hc (by decide) (by rw [ev5]; decide)
  · exact transfer 6 10 hc (by decide) (by rw [ev6]; decide)
  · exact transfer 7 12 hc (by decide) (by rw [ev7]; decide)
  · exact transfer 8 13 hc (by decide) (by rw [ev8]; decide)
  · exact transfer 9 15 hc (by decide) (by rw [ev9]; decide)
  · exact transfer 10 16 hc (by decide) (by rw [ev10]; decide)
  · exact transfer 11 18 hc (by decide) (by rw [ev11]; decide)
  · exact transfer 12 20 hc (by decide) (by rw [ev12]; decide)
  · exact transfer 13 21 hc (by decide) (by rw [ev13]; decide)
  · exact transfer 14 23 hc (by decide) (by rw [ev14]; decide)
  · exact transfer 15 24 hc (by decide) (by rw [ev15]; decide)
  · exact transfer 16 26 hc (by decide) (by rw [ev16]; decide)
  · exact transfer 17 27 hc (by decide) (by rw [ev17]; decide)
  · exact transfer 18 29 hc (by decide) (by rw [ev18]; decide)
  · exact transfer 19 31 hc (by decide) (by rw [ev19]; decide)
  · exact transfer 20 32 hc (by decide) (by rw [ev20]; decide)
  · exact transfer 21 34 hc (by decide) (by rw [ev21]; decide)
  · exact transfer 22 35 hc (by decide) (by rw [ev22]; decide)
  · exact transfer 23 37 hc (by decide) (by rw [ev23]; decide)
  · exact transfer 24 39 hc (by decide) (by rw [ev24]; decide)
  · exact transfer 25 40 hc (by decide) (by rw [ev25]; decide)
  · exact transfer 26 42 hc (by decide) (by rw [ev26]; decide)
  · exact transfer 27 43 hc (by decide) (by rw [ev27]; decide)
  · exact transfer 28 45 hc (by decide) (by rw [ev28]; decide)
  · exact transfer 29 46 hc (by decide) (by rw [ev29]; decide)
  · exact transfer 30 48 hc (by decide) (by rw [ev30]; decide)
  · exact transfer 31 50 hc (by decide) (by rw [ev31]; decide)
  · exact transfer 32 51 hc (by decide) (by rw [ev32]; decide)
  · exact transfer 33 53 hc (by decide) (by rw [ev33]; decide)
  · exact transfer 34 54 hc (by decide) (by rw [ev34]; decide)
  · exact transfer 35 56 hc (by decide) (by rw [ev35]; decide)
  · exact transfer 36 58 hc (by decide) (by rw [ev36]; decide)
  · exact transfer 37 59 hc (by decide) (by rw [ev37]; decide)
  · exact transfer 38 61 hc (by decide) (by rw [ev38]; decide)
  · exact transfer 39 62 hc (by decide) (by rw [ev39]; decide)
  · exact transfer 40 64 hc (by decide) (by rw [ev40]; decide)

theorem pass_zero29 {n k : ℕ} (h : FirstCross29 n k)
    (b : envelope29 (prefixOdds k n) < (2^k-3^prefixOdds k n)*n) :
    Pass29 n k (min 39 k) := by
  apply pass_mono29 h (Nat.zero_le _) (min_le_right 39 k)
  refine ⟨0, ?_, ?_⟩
  · simp [Credit29, run, prefixOdds, envelope29]
  · simpa only [mul_zero, add_zero] using b

theorem cross_unique29 {n k l : ℕ} (h : FirstCross29 n k) (g : FirstCross29 n l) :
    k = l := by
  rcases lt_trichotomy k l with left | same | right
  · exact False.elim ((not_lt_of_ge (g.2 k left)) h.1)
  · exact same
  · exact False.elim ((not_lt_of_ge (h.2 l right)) g.1)

#print axioms cap64_29
#print axioms pass_zero29
#print axioms cross_unique29
end CRF.Block29
