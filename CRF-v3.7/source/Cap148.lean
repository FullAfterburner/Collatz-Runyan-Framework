import DepthTransfer29
namespace CRF.Block29
set_option maxHeartbeats 40000000
set_option maxRecDepth 4096

theorem cap148_29 (s k : ℕ) (hk : k ≤ 148) (hc : 3^s < (2:ℕ)^k) :
    envelope29 s < (2^k-3^s)*868 := by
  have hs : s ≤ 93 := by
    by_contra! gt
    have e : (3:ℕ)^94 ≤ 3^s := Nat.pow_le_pow_right (by decide) gt
    have f : (2:ℕ)^k ≤ 2^148 := Nat.pow_le_pow_right (by decide) hk
    have g : (2:ℕ)^148 < 3^94 := by decide
    omega
  have transfer : ∀ i d : ℕ, 3^i < (2:ℕ)^k → (2:ℕ)^(d-1) ≤ 3^i →
      envelope29 i < (2^d-3^i)*868 → envelope29 i < (2^k-3^i)*868 := by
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
  have ev41 : envelope29 41 = 364625035073295549935 :=
    advance 40 63 118467221012146924709 364625035073295549935 ev40 (by decide) (by decide) (by decide)
  have ev42 : envelope29 42 = 1112321849293596201421 :=
    advance 41 64 364625035073295549935 1112321849293596201421 ev41 (by decide) (by decide) (by decide)
  have ev43 : envelope29 43 = 3410752524175626810727 :=
    advance 42 66 1112321849293596201421 3410752524175626810727 ev42 (by decide) (by decide) (by decide)
  have ev44 : envelope29 44 = 10527405477706233258037 :=
    advance 43 68 3410752524175626810727 10527405477706233258037 ev43 (by decide) (by decide) (by decide)
  have ev45 : envelope29 45 = 32172512243477405425823 :=
    advance 44 69 10527405477706233258037 32172512243477405425823 ev44 (by decide) (by decide) (by decide)
  have ev46 : envelope29 46 = 98878719971867038884317 :=
    advance 45 71 32172512243477405425823 98878719971867038884317 ev45 (by decide) (by decide) (by decide)
  have ev47 : envelope29 47 = 301358526398470761866647 :=
    advance 46 72 98878719971867038884317 301358526398470761866647 ev46 (by decide) (by decide) (by decide)
  have ev48 : envelope29 48 = 922965045126890866454725 :=
    advance 47 74 301358526398470761866647 922965045126890866454725 ev47 (by decide) (by decide) (by decide)
  have ev49 : envelope29 49 = 2844452999106586922783311 :=
    advance 48 76 922965045126890866454725 2844452999106586922783311 ev48 (by decide) (by decide) (by decide)
  have ev50 : envelope29 50 = 8684474724771589415188205 :=
    advance 49 77 2844452999106586922783311 8684474724771589415188205 ev49 (by decide) (by decide) (by decide)
  have ev51 : envelope29 51 = 26657887084122082832917703 :=
    advance 50 79 8684474724771589415188205 26657887084122082832917703 ev50 (by decide) (by decide) (by decide)
  have ev52 : envelope29 52 = 81182587071980877673459285 :=
    advance 51 80 26657887084122082832917703 81182587071980877673459285 ev51 (by decide) (by decide) (by decide)
  have ev53 : envelope29 53 = 248383464494401149719202559 :=
    advance 52 82 81182587071980877673459285 248383464494401149719202559 ev52 (by decide) (by decide) (by decide)
  have ev54 : envelope29 54 = 764493206597037515952906493 :=
    advance 53 84 248383464494401149719202559 764493206597037515952906493 ev53 (by decide) (by decide) (by decide)
  have ev55 : envelope29 55 = 2332165246018780681449317111 :=
    advance 54 85 764493206597037515952906493 2332165246018780681449317111 ev54 (by decide) (by decide) (by decide)
  have ev56 : envelope29 56 = 7151238242967014578710341861 :=
    advance 55 87 2332165246018780681449317111 7151238242967014578710341861 ev55 (by decide) (by decide) (by decide)
  have ev57 : envelope29 57 = 21763199738722388804855806639 :=
    advance 56 88 7151238242967014578710341861 21763199738722388804855806639 ev56 (by decide) (by decide) (by decide)
  have ev58 : envelope29 58 = 66527539255452546689466544141 :=
    advance 57 90 21763199738722388804855806639 66527539255452546689466544141 ev57 (by decide) (by decide) (by decide)
  have ev59 : envelope29 59 = 202058497844928400618197880871 :=
    advance 58 91 66527539255452546689466544141 202058497844928400618197880871 ev58 (by decide) (by decide) (by decide)
  have ev60 : envelope29 60 = 616079013849068244053786636405 :=
    advance 59 93 202058497844928400618197880871 616079013849068244053786636405 ev59 (by decide) (by decide) (by decide)
  have ev61 : envelope29 61 = 1887851122804336900958131884383 :=
    advance 60 95 616079013849068244053786636405 1887851122804336900958131884383 ev60 (by decide) (by decide) (by decide)
  have ev62 : envelope29 62 = 5742781530927275040467939603485 :=
    advance 61 96 1887851122804336900958131884383 5742781530927275040467939603485 ev61 (by decide) (by decide) (by decide)
  have ev63 : envelope29 63 = 17545257242838882471777994611799 :=
    advance 62 98 5742781530927275040467939603485 17545257242838882471777994611799 ev62 (by decide) (by decide) (by decide)
  have ev64 : envelope29 64 = 53269597028630762116082335438085 :=
    advance 63 99 17545257242838882471777994611799 53269597028630762116082335438085 ev63 (by decide) (by decide) (by decide)
  have ev65 : envelope29 65 = 162344092286348745151240412725007 :=
    advance 64 101 53269597028630762116082335438085 162344092286348745151240412725007 ev64 (by decide) (by decide) (by decide)
  have ev66 : envelope29 66 = 497173481660872070665694863818029 :=
    advance 65 103 162344092286348745151240412725007 497173481660872070665694863818029 ev65 (by decide) (by decide) (by decide)
  have ev67 : envelope29 67 = 1511802854586267882421031842740103 :=
    advance 66 104 497173481660872070665694863818029 1511802854586267882421031842740103 ev66 (by decide) (by decide) (by decide)
  have ev68 : envelope29 68 = 4616538202173410328958884533364373 :=
    advance 67 106 1511802854586267882421031842740103 4616538202173410328958884533364373 ev67 (by decide) (by decide) (by decide)
  have ev69 : envelope29 69 = 14011873883349444350268231610381247 :=
    advance 68 107 4616538202173410328958884533364373 14011873883349444350268231610381247 ev68 (by decide) (by decide) (by decide)
  have ev70 : envelope29 70 = 42684658757365186504371006872296253 :=
    advance 69 109 14011873883349444350268231610381247 42684658757365186504371006872296253 ev69 (by decide) (by decide) (by decide)
  have ev71 : envelope29 71 = 129352050486729266420245644699193783 :=
    advance 70 110 42684658757365186504371006872296253 129352050486729266420245644699193783 ev70 (by decide) (by decide) (by decide)
  have ev72 : envelope29 72 = 393248448318722626889267430426801445 :=
    advance 71 112 129352050486729266420245644699193783 393248448318722626889267430426801445 ev71 (by decide) (by decide) (by decide)
  have ev73 : envelope29 73 = 1200514532390307191181924276597284719 :=
    advance 72 114 393248448318722626889267430426801445 1200514532390307191181924276597284719 ev72 (by decide) (by decide) (by decide)
  have ev74 : envelope29 74 = 3643081972039200194574016800425614925 :=
    advance 73 115 1200514532390307191181924276597284719 3643081972039200194574016800425614925 ev73 (by decide) (by decide) (by decide)
  have ev75 : envelope29 75 = 11095399415590715067835026283811887847 :=
    advance 74 117 3643081972039200194574016800425614925 11095399415590715067835026283811887847 ev74 (by decide) (by decide) (by decide)
  have ev76 : envelope29 76 = 33618505245718374171731030616505749685 :=
    advance 75 118 11095399415590715067835026283811887847 33618505245718374171731030616505749685 ev75 (by decide) (by decide) (by decide)
  have ev77 : envelope29 77 = 102184743732940038388096898909797593631 :=
    advance 76 120 33618505245718374171731030616505749685 102184743732940038388096898909797593631 ev76 (by decide) (by decide) (by decide)
  have ev78 : envelope29 78 = 311871143181959778655905924970514159197 :=
    advance 77 122 102184743732940038388096898909797593631 311871143181959778655905924970514159197 ev77 (by decide) (by decide) (by decide)
  have ev79 : envelope29 79 = 946247253512158662950948231393785234199 :=
    advance 78 123 311871143181959778655905924970514159197 946247253512158662950948231393785234199 ev78 (by decide) (by decide) (by decide)
  have ev80 : envelope29 80 = 2881277056401593296785766520110326729029 :=
    advance 79 125 946247253512158662950948231393785234199 2881277056401593296785766520110326729029 ev79 (by decide) (by decide) (by decide)
  have ev81 : envelope29 81 = 8728901760935014506223143212188922239951 :=
    advance 80 126 2881277056401593296785766520110326729029 8728901760935014506223143212188922239951 ev80 (by decide) (by decide) (by decide)
  have ev82 : envelope29 82 = 26526987649725981982132804243998534931309 :=
    advance 81 128 8728901760935014506223143212188922239951 26526987649725981982132804243998534931309 ev81 (by decide) (by decide) (by decide)
  have ev83 : envelope29 83 = 80261527683019822873325161946859141216839 :=
    advance 82 129 26526987649725981982132804243998534931309 80261527683019822873325161946859141216839 ev82 (by decide) (by decide) (by decide)
  have ev84 : envelope29 84 = 243506841984426976327682482700031569342165 :=
    advance 83 131 80261527683019822873325161946859141216839 243506841984426976327682482700031569342165 ev83 (by decide) (by decide) (by decide)
  have ev85 : envelope29 85 = 741409561694750959813875435537911290793087 :=
    advance 84 133 243506841984426976327682482700031569342165 741409561694750959813875435537911290793087 ev84 (by decide) (by decide) (by decide)
  have ev86 : envelope29 86 = 2246006756567192941103282281489367037912445 :=
    advance 85 134 741409561694750959813875435537911290793087 2246006756567192941103282281489367037912445 ev85 (by decide) (by decide) (by decide)
  have ev87 : envelope29 87 = 6825132555633339069956470743970633775870071 :=
    advance 86 136 2246006756567192941103282281489367037912445 6825132555633339069956470743970633775870071 ev86 (by decide) (by decide) (by decide)
  have ev88 : envelope29 88 = 20649622238763537703162660030916966651875685 :=
    advance 87 137 6825132555633339069956470743970633775870071 20649622238763537703162660030916966651875685 ev87 (by decide) (by decide) (by decide)
  have ev89 : envelope29 89 = 62645765003744695082660971288771161252688943 :=
    advance 88 139 20649622238763537703162660030916966651875685 62645765003744695082660971288771161252688943 ev88 (by decide) (by decide) (by decide)
  have ev90 : envelope29 90 = 190724888161050413140674878650394528946314381 :=
    advance 89 141 62645765003744695082660971288771161252688943 190724888161050413140674878650394528946314381 ev89 (by decide) (by decide) (by decide)
  have ev91 : envelope29 91 = 577749850782783895207408565519345677215438247 :=
    advance 90 142 190724888161050413140674878650394528946314381 577749850782783895207408565519345677215438247 ev90 (by decide) (by decide) (by decide)
  have ev92 : envelope29 92 = 1755550297546882308763761414830685393152295157 :=
    advance 91 144 577749850782783895207408565519345677215438247 1755550297546882308763761414830685393152295157 ev91 (by decide) (by decide) (by decide)
  have ev93 : envelope29 93 = 5311252383037708172574355681037352902468846303 :=
    advance 92 145 1755550297546882308763761414830685393152295157 5311252383037708172574355681037352902468846303 ev92 (by decide) (by decide) (by decide)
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
  · exact transfer 41 65 hc (by decide) (by rw [ev41]; decide)
  · exact transfer 42 67 hc (by decide) (by rw [ev42]; decide)
  · exact transfer 43 69 hc (by decide) (by rw [ev43]; decide)
  · exact transfer 44 70 hc (by decide) (by rw [ev44]; decide)
  · exact transfer 45 72 hc (by decide) (by rw [ev45]; decide)
  · exact transfer 46 73 hc (by decide) (by rw [ev46]; decide)
  · exact transfer 47 75 hc (by decide) (by rw [ev47]; decide)
  · exact transfer 48 77 hc (by decide) (by rw [ev48]; decide)
  · exact transfer 49 78 hc (by decide) (by rw [ev49]; decide)
  · exact transfer 50 80 hc (by decide) (by rw [ev50]; decide)
  · exact transfer 51 81 hc (by decide) (by rw [ev51]; decide)
  · exact transfer 52 83 hc (by decide) (by rw [ev52]; decide)
  · exact transfer 53 85 hc (by decide) (by rw [ev53]; decide)
  · exact transfer 54 86 hc (by decide) (by rw [ev54]; decide)
  · exact transfer 55 88 hc (by decide) (by rw [ev55]; decide)
  · exact transfer 56 89 hc (by decide) (by rw [ev56]; decide)
  · exact transfer 57 91 hc (by decide) (by rw [ev57]; decide)
  · exact transfer 58 92 hc (by decide) (by rw [ev58]; decide)
  · exact transfer 59 94 hc (by decide) (by rw [ev59]; decide)
  · exact transfer 60 96 hc (by decide) (by rw [ev60]; decide)
  · exact transfer 61 97 hc (by decide) (by rw [ev61]; decide)
  · exact transfer 62 99 hc (by decide) (by rw [ev62]; decide)
  · exact transfer 63 100 hc (by decide) (by rw [ev63]; decide)
  · exact transfer 64 102 hc (by decide) (by rw [ev64]; decide)
  · exact transfer 65 104 hc (by decide) (by rw [ev65]; decide)
  · exact transfer 66 105 hc (by decide) (by rw [ev66]; decide)
  · exact transfer 67 107 hc (by decide) (by rw [ev67]; decide)
  · exact transfer 68 108 hc (by decide) (by rw [ev68]; decide)
  · exact transfer 69 110 hc (by decide) (by rw [ev69]; decide)
  · exact transfer 70 111 hc (by decide) (by rw [ev70]; decide)
  · exact transfer 71 113 hc (by decide) (by rw [ev71]; decide)
  · exact transfer 72 115 hc (by decide) (by rw [ev72]; decide)
  · exact transfer 73 116 hc (by decide) (by rw [ev73]; decide)
  · exact transfer 74 118 hc (by decide) (by rw [ev74]; decide)
  · exact transfer 75 119 hc (by decide) (by rw [ev75]; decide)
  · exact transfer 76 121 hc (by decide) (by rw [ev76]; decide)
  · exact transfer 77 123 hc (by decide) (by rw [ev77]; decide)
  · exact transfer 78 124 hc (by decide) (by rw [ev78]; decide)
  · exact transfer 79 126 hc (by decide) (by rw [ev79]; decide)
  · exact transfer 80 127 hc (by decide) (by rw [ev80]; decide)
  · exact transfer 81 129 hc (by decide) (by rw [ev81]; decide)
  · exact transfer 82 130 hc (by decide) (by rw [ev82]; decide)
  · exact transfer 83 132 hc (by decide) (by rw [ev83]; decide)
  · exact transfer 84 134 hc (by decide) (by rw [ev84]; decide)
  · exact transfer 85 135 hc (by decide) (by rw [ev85]; decide)
  · exact transfer 86 137 hc (by decide) (by rw [ev86]; decide)
  · exact transfer 87 138 hc (by decide) (by rw [ev87]; decide)
  · exact transfer 88 140 hc (by decide) (by rw [ev88]; decide)
  · exact transfer 89 142 hc (by decide) (by rw [ev89]; decide)
  · exact transfer 90 143 hc (by decide) (by rw [ev90]; decide)
  · exact transfer 91 145 hc (by decide) (by rw [ev91]; decide)
  · exact transfer 92 146 hc (by decide) (by rw [ev92]; decide)
  · exact transfer 93 148 hc (by decide) (by rw [ev93]; decide)

#print axioms cap148_29
end CRF.Block29
