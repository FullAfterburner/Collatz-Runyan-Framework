import ResidueTransfer29
namespace CRF.Block29
set_option maxHeartbeats 40000000
set_option maxRecDepth 4096

-- Only a coarse integer envelope is needed here; no real logarithms.
theorem coarse_cap_transfer29 (s k d B : ℕ) (hc : 3^s < (2:ℕ)^k)
    (lo : (2:ℕ)^(d-1) ≤ 3^s)
    (bound : s*3^s < 3*((2^d-3^s)*(B+1))) :
    s*3^s < 3*((2^k-3^s)*(B+1)) := by
  have hd : d ≤ k := by
    by_contra! bad
    have e : (2:ℕ)^k ≤ 2^(d-1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have t : (2:ℕ)^d ≤ 2^k := Nat.pow_le_pow_right (by decide) hd
  have a : (2:ℕ)^d-3^s ≤ 2^k-3^s := by omega
  exact lt_of_lt_of_le bound
    (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right (B+1) a))

private theorem capBand0to24 (s k : ℕ) (lo : 0 ≤ s) (hi : s ≤ 24)
    (hc : 3^s < (2:ℕ)^k) : s*3^s < 3*((2^k-3^s)*27072) := by
  interval_cases s
  · exact coarse_cap_transfer29 0 k 1 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 1 k 2 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 2 k 4 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 3 k 5 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 4 k 7 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 5 k 8 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 6 k 10 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 7 k 12 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 8 k 13 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 9 k 15 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 10 k 16 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 11 k 18 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 12 k 20 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 13 k 21 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 14 k 23 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 15 k 24 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 16 k 26 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 17 k 27 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 18 k 29 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 19 k 31 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 20 k 32 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 21 k 34 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 22 k 35 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 23 k 37 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 24 k 39 27071 hc (by decide) (by decide)
private theorem capBand25to49 (s k : ℕ) (lo : 25 ≤ s) (hi : s ≤ 49)
    (hc : 3^s < (2:ℕ)^k) : s*3^s < 3*((2^k-3^s)*27072) := by
  interval_cases s
  · exact coarse_cap_transfer29 25 k 40 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 26 k 42 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 27 k 43 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 28 k 45 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 29 k 46 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 30 k 48 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 31 k 50 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 32 k 51 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 33 k 53 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 34 k 54 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 35 k 56 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 36 k 58 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 37 k 59 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 38 k 61 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 39 k 62 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 40 k 64 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 41 k 65 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 42 k 67 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 43 k 69 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 44 k 70 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 45 k 72 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 46 k 73 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 47 k 75 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 48 k 77 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 49 k 78 27071 hc (by decide) (by decide)
private theorem capBand50to74 (s k : ℕ) (lo : 50 ≤ s) (hi : s ≤ 74)
    (hc : 3^s < (2:ℕ)^k) : s*3^s < 3*((2^k-3^s)*27072) := by
  interval_cases s
  · exact coarse_cap_transfer29 50 k 80 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 51 k 81 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 52 k 83 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 53 k 85 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 54 k 86 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 55 k 88 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 56 k 89 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 57 k 91 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 58 k 92 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 59 k 94 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 60 k 96 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 61 k 97 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 62 k 99 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 63 k 100 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 64 k 102 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 65 k 104 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 66 k 105 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 67 k 107 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 68 k 108 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 69 k 110 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 70 k 111 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 71 k 113 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 72 k 115 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 73 k 116 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 74 k 118 27071 hc (by decide) (by decide)
private theorem capBand75to99 (s k : ℕ) (lo : 75 ≤ s) (hi : s ≤ 99)
    (hc : 3^s < (2:ℕ)^k) : s*3^s < 3*((2^k-3^s)*27072) := by
  interval_cases s
  · exact coarse_cap_transfer29 75 k 119 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 76 k 121 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 77 k 123 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 78 k 124 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 79 k 126 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 80 k 127 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 81 k 129 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 82 k 130 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 83 k 132 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 84 k 134 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 85 k 135 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 86 k 137 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 87 k 138 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 88 k 140 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 89 k 142 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 90 k 143 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 91 k 145 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 92 k 146 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 93 k 148 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 94 k 149 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 95 k 151 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 96 k 153 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 97 k 154 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 98 k 156 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 99 k 157 27071 hc (by decide) (by decide)
private theorem capBand100to124 (s k : ℕ) (lo : 100 ≤ s) (hi : s ≤ 124)
    (hc : 3^s < (2:ℕ)^k) : s*3^s < 3*((2^k-3^s)*27072) := by
  interval_cases s
  · exact coarse_cap_transfer29 100 k 159 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 101 k 161 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 102 k 162 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 103 k 164 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 104 k 165 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 105 k 167 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 106 k 169 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 107 k 170 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 108 k 172 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 109 k 173 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 110 k 175 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 111 k 176 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 112 k 178 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 113 k 180 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 114 k 181 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 115 k 183 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 116 k 184 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 117 k 186 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 118 k 188 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 119 k 189 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 120 k 191 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 121 k 192 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 122 k 194 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 123 k 195 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 124 k 197 27071 hc (by decide) (by decide)
private theorem capBand125to149 (s k : ℕ) (lo : 125 ≤ s) (hi : s ≤ 149)
    (hc : 3^s < (2:ℕ)^k) : s*3^s < 3*((2^k-3^s)*27072) := by
  interval_cases s
  · exact coarse_cap_transfer29 125 k 199 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 126 k 200 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 127 k 202 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 128 k 203 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 129 k 205 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 130 k 207 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 131 k 208 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 132 k 210 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 133 k 211 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 134 k 213 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 135 k 214 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 136 k 216 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 137 k 218 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 138 k 219 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 139 k 221 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 140 k 222 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 141 k 224 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 142 k 226 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 143 k 227 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 144 k 229 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 145 k 230 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 146 k 232 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 147 k 233 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 148 k 235 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 149 k 237 27071 hc (by decide) (by decide)
private theorem capBand150to174 (s k : ℕ) (lo : 150 ≤ s) (hi : s ≤ 174)
    (hc : 3^s < (2:ℕ)^k) : s*3^s < 3*((2^k-3^s)*27072) := by
  interval_cases s
  · exact coarse_cap_transfer29 150 k 238 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 151 k 240 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 152 k 241 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 153 k 243 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 154 k 245 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 155 k 246 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 156 k 248 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 157 k 249 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 158 k 251 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 159 k 253 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 160 k 254 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 161 k 256 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 162 k 257 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 163 k 259 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 164 k 260 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 165 k 262 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 166 k 264 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 167 k 265 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 168 k 267 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 169 k 268 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 170 k 270 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 171 k 272 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 172 k 273 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 173 k 275 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 174 k 276 27071 hc (by decide) (by decide)
private theorem capBand175to199 (s k : ℕ) (lo : 175 ≤ s) (hi : s ≤ 199)
    (hc : 3^s < (2:ℕ)^k) : s*3^s < 3*((2^k-3^s)*27072) := by
  interval_cases s
  · exact coarse_cap_transfer29 175 k 278 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 176 k 279 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 177 k 281 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 178 k 283 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 179 k 284 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 180 k 286 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 181 k 287 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 182 k 289 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 183 k 291 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 184 k 292 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 185 k 294 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 186 k 295 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 187 k 297 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 188 k 298 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 189 k 300 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 190 k 302 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 191 k 303 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 192 k 305 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 193 k 306 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 194 k 308 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 195 k 310 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 196 k 311 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 197 k 313 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 198 k 314 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 199 k 316 27071 hc (by decide) (by decide)
private theorem capBand200to224 (s k : ℕ) (lo : 200 ≤ s) (hi : s ≤ 224)
    (hc : 3^s < (2:ℕ)^k) : s*3^s < 3*((2^k-3^s)*27072) := by
  interval_cases s
  · exact coarse_cap_transfer29 200 k 317 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 201 k 319 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 202 k 321 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 203 k 322 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 204 k 324 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 205 k 325 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 206 k 327 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 207 k 329 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 208 k 330 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 209 k 332 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 210 k 333 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 211 k 335 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 212 k 337 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 213 k 338 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 214 k 340 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 215 k 341 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 216 k 343 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 217 k 344 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 218 k 346 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 219 k 348 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 220 k 349 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 221 k 351 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 222 k 352 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 223 k 354 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 224 k 356 27071 hc (by decide) (by decide)
private theorem capBand225to249 (s k : ℕ) (lo : 225 ≤ s) (hi : s ≤ 249)
    (hc : 3^s < (2:ℕ)^k) : s*3^s < 3*((2^k-3^s)*27072) := by
  interval_cases s
  · exact coarse_cap_transfer29 225 k 357 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 226 k 359 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 227 k 360 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 228 k 362 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 229 k 363 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 230 k 365 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 231 k 367 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 232 k 368 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 233 k 370 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 234 k 371 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 235 k 373 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 236 k 375 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 237 k 376 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 238 k 378 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 239 k 379 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 240 k 381 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 241 k 382 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 242 k 384 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 243 k 386 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 244 k 387 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 245 k 389 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 246 k 390 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 247 k 392 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 248 k 394 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 249 k 395 27071 hc (by decide) (by decide)
private theorem capBand250to274 (s k : ℕ) (lo : 250 ≤ s) (hi : s ≤ 274)
    (hc : 3^s < (2:ℕ)^k) : s*3^s < 3*((2^k-3^s)*27072) := by
  interval_cases s
  · exact coarse_cap_transfer29 250 k 397 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 251 k 398 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 252 k 400 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 253 k 401 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 254 k 403 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 255 k 405 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 256 k 406 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 257 k 408 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 258 k 409 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 259 k 411 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 260 k 413 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 261 k 414 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 262 k 416 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 263 k 417 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 264 k 419 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 265 k 421 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 266 k 422 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 267 k 424 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 268 k 425 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 269 k 427 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 270 k 428 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 271 k 430 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 272 k 432 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 273 k 433 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 274 k 435 27071 hc (by decide) (by decide)
private theorem capBand275to299 (s k : ℕ) (lo : 275 ≤ s) (hi : s ≤ 299)
    (hc : 3^s < (2:ℕ)^k) : s*3^s < 3*((2^k-3^s)*27072) := by
  interval_cases s
  · exact coarse_cap_transfer29 275 k 436 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 276 k 438 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 277 k 440 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 278 k 441 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 279 k 443 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 280 k 444 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 281 k 446 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 282 k 447 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 283 k 449 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 284 k 451 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 285 k 452 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 286 k 454 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 287 k 455 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 288 k 457 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 289 k 459 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 290 k 460 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 291 k 462 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 292 k 463 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 293 k 465 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 294 k 466 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 295 k 468 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 296 k 470 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 297 k 471 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 298 k 473 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 299 k 474 27071 hc (by decide) (by decide)
private theorem capBand300to305 (s k : ℕ) (lo : 300 ≤ s) (hi : s ≤ 305)
    (hc : 3^s < (2:ℕ)^k) : s*3^s < 3*((2^k-3^s)*27072) := by
  interval_cases s
  · exact coarse_cap_transfer29 300 k 476 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 301 k 478 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 302 k 479 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 303 k 481 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 304 k 482 27071 hc (by decide) (by decide)
  · exact coarse_cap_transfer29 305 k 484 27071 hc (by decide) (by decide)
theorem coarse_cap484_29 (s k : ℕ) (hk : k ≤ 484)
    (hc : 3^s < (2:ℕ)^k) : s*3^s < 3*((2^k-3^s)*27072) := by
  have hs : s ≤ 305 := by
    by_contra! gt
    have e : (3:ℕ)^306 ≤ 3^s := Nat.pow_le_pow_right (by decide) gt
    have f : (2:ℕ)^k ≤ 2^484 := Nat.pow_le_pow_right (by decide) hk
    have g : (2:ℕ)^484 < 3^306 := by decide
    omega
  by_cases a0 : s ≤ 24
  · exact capBand0to24 s k (by omega) a0 hc
  ·
    by_cases a1 : s ≤ 49
    · exact capBand25to49 s k (by omega) a1 hc
    ·
      by_cases a2 : s ≤ 74
      · exact capBand50to74 s k (by omega) a2 hc
      ·
        by_cases a3 : s ≤ 99
        · exact capBand75to99 s k (by omega) a3 hc
        ·
          by_cases a4 : s ≤ 124
          · exact capBand100to124 s k (by omega) a4 hc
          ·
            by_cases a5 : s ≤ 149
            · exact capBand125to149 s k (by omega) a5 hc
            ·
              by_cases a6 : s ≤ 174
              · exact capBand150to174 s k (by omega) a6 hc
              ·
                by_cases a7 : s ≤ 199
                · exact capBand175to199 s k (by omega) a7 hc
                ·
                  by_cases a8 : s ≤ 224
                  · exact capBand200to224 s k (by omega) a8 hc
                  ·
                    by_cases a9 : s ≤ 249
                    · exact capBand225to249 s k (by omega) a9 hc
                    ·
                      by_cases a10 : s ≤ 274
                      · exact capBand250to274 s k (by omega) a10 hc
                      ·
                        by_cases a11 : s ≤ 299
                        · exact capBand275to299 s k (by omega) a11 hc
                        ·
                          exact capBand300to305 s k (by omega) hs hc

#print axioms coarse_cap_transfer29
#print axioms coarse_cap484_29
end CRF.Block29
