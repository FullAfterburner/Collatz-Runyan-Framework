import Cap148
namespace CRF.Block29
set_option maxHeartbeats 20000000
set_option maxRecDepth 4096

def Early64Or703 (n : ℕ) : Prop := n = 703 ∨ ∃ j : ℕ, j ≤ 64 ∧ run j n < n

private theorem band2to29 (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 29) : Early64Or703 n := by
  interval_cases n
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨4, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨7, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨5, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨7, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨4, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨5, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨59, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩

private theorem band30to56 (n : ℕ) (lo : 30 ≤ n) (hi : n ≤ 56) : Early64Or703 n := by
  interval_cases n
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨56, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨4, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨8, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨5, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨54, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨4, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨5, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩

private theorem band2to56 (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 56) : Early64Or703 n := by
  by_cases h : n ≤ 29
  · exact band2to29 n lo h
  · exact band30to56 n (by omega) hi

private theorem band57to83 (n : ℕ) (lo : 57 ≤ n) (hi : n ≤ 83) : Early64Or703 n := by
  interval_cases n
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨7, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨54, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨4, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨51, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨5, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨8, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨4, by decide, by decide⟩

private theorem band84to110 (n : ℕ) (lo : 84 ≤ n) (hi : n ≤ 110) : Early64Or703 n := by
  interval_cases n
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨5, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨45, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨8, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨4, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨42, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨5, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩

private theorem band57to110 (n : ℕ) (lo : 57 ≤ n) (hi : n ≤ 110) : Early64Or703 n := by
  by_cases h : n ≤ 83
  · exact band57to83 n lo h
  · exact band84to110 n (by omega) hi

private theorem band2to110 (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 110) : Early64Or703 n := by
  by_cases h : n ≤ 56
  · exact band2to56 n lo h
  · exact band57to110 n (by omega) hi

private theorem band111to137 (n : ℕ) (lo : 111 ≤ n) (hi : n ≤ 137) : Early64Or703 n := by
  interval_cases n
  · exact Or.inr ⟨31, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨4, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨5, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨8, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨15, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨4, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨7, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩

private theorem band138to164 (n : ℕ) (lo : 138 ≤ n) (hi : n ≤ 164) : Early64Or703 n := by
  interval_cases n
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨5, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨7, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨4, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨5, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨40, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨21, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨4, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩

private theorem band111to164 (n : ℕ) (lo : 111 ≤ n) (hi : n ≤ 164) : Early64Or703 n := by
  by_cases h : n ≤ 137
  · exact band111to137 n lo h
  · exact band138to164 n (by omega) hi

private theorem band165to191 (n : ℕ) (lo : 165 ≤ n) (hi : n ≤ 191) : Early64Or703 n := by
  interval_cases n
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨29, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨5, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨8, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨4, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨5, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨7, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨13, by decide, by decide⟩

private theorem band192to218 (n : ℕ) (lo : 192 ≤ n) (hi : n ≤ 218) : Early64Or703 n := by
  interval_cases n
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨4, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨8, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨5, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨13, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨4, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨5, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩

private theorem band165to218 (n : ℕ) (lo : 165 ≤ n) (hi : n ≤ 218) : Early64Or703 n := by
  by_cases h : n ≤ 191
  · exact band165to191 n lo h
  · exact band192to218 n (by omega) hi

private theorem band111to218 (n : ℕ) (lo : 111 ≤ n) (hi : n ≤ 218) : Early64Or703 n := by
  by_cases h : n ≤ 164
  · exact band111to164 n lo h
  · exact band165to218 n (by omega) hi

private theorem band2to218 (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 218) : Early64Or703 n := by
  by_cases h : n ≤ 110
  · exact band2to110 n lo h
  · exact band111to218 n (by omega) hi

private theorem band219to245 (n : ℕ) (lo : 219 ≤ n) (hi : n ≤ 245) : Early64Or703 n := by
  interval_cases n
  · exact Or.inr ⟨8, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨31, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨4, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨12, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨5, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨20, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨4, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩

private theorem band246to272 (n : ℕ) (lo : 246 ≤ n) (hi : n ≤ 272) : Early64Or703 n := by
  interval_cases n
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨5, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨27, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨13, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨4, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨7, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨5, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨7, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩

private theorem band219to272 (n : ℕ) (lo : 219 ≤ n) (hi : n ≤ 272) : Early64Or703 n := by
  by_cases h : n ≤ 245
  · exact band219to245 n lo h
  · exact band246to272 n (by omega) hi

private theorem band273to299 (n : ℕ) (lo : 273 ≤ n) (hi : n ≤ 299) : Early64Or703 n := by
  interval_cases n
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨4, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨5, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨24, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨10, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨4, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨8, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨5, by decide, by decide⟩

private theorem band300to326 (n : ℕ) (lo : 300 ≤ n) (hi : n ≤ 326) : Early64Or703 n := by
  interval_cases n
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨13, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨4, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨5, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨7, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨21, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨4, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩

private theorem band273to326 (n : ℕ) (lo : 273 ≤ n) (hi : n ≤ 326) : Early64Or703 n := by
  by_cases h : n ≤ 299
  · exact band273to299 n lo h
  · exact band300to326 n (by omega) hi

private theorem band219to326 (n : ℕ) (lo : 219 ≤ n) (hi : n ≤ 326) : Early64Or703 n := by
  by_cases h : n ≤ 272
  · exact band219to272 n lo h
  · exact band273to326 n (by omega) hi

private theorem band327to353 (n : ℕ) (lo : 327 ≤ n) (hi : n ≤ 353) : Early64Or703 n := by
  interval_cases n
  · exact Or.inr ⟨21, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨5, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨8, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨4, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨5, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨10, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨8, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩

private theorem band354to380 (n : ℕ) (lo : 354 ≤ n) (hi : n ≤ 380) : Early64Or703 n := by
  interval_cases n
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨4, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨16, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨5, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨10, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨4, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨5, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨8, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩

private theorem band327to380 (n : ℕ) (lo : 327 ≤ n) (hi : n ≤ 380) : Early64Or703 n := by
  by_cases h : n ≤ 353
  · exact band327to353 n lo h
  · exact band354to380 n (by omega) hi

private theorem band381to407 (n : ℕ) (lo : 381 ≤ n) (hi : n ≤ 407) : Early64Or703 n := by
  interval_cases n
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨12, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨4, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨7, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨5, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨7, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨4, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨5, by decide, by decide⟩

private theorem band408to434 (n : ℕ) (lo : 408 ≤ n) (hi : n ≤ 434) : Early64Or703 n := by
  interval_cases n
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨15, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨15, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨4, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨10, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨5, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨8, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩

private theorem band381to434 (n : ℕ) (lo : 381 ≤ n) (hi : n ≤ 434) : Early64Or703 n := by
  by_cases h : n ≤ 407
  · exact band381to407 n lo h
  · exact band408to434 n (by omega) hi

private theorem band327to434 (n : ℕ) (lo : 327 ≤ n) (hi : n ≤ 434) : Early64Or703 n := by
  by_cases h : n ≤ 380
  · exact band327to380 n lo h
  · exact band381to434 n (by omega) hi

private theorem band219to434 (n : ℕ) (lo : 219 ≤ n) (hi : n ≤ 434) : Early64Or703 n := by
  by_cases h : n ≤ 326
  · exact band219to326 n lo h
  · exact band327to434 n (by omega) hi

private theorem band2to434 (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 434) : Early64Or703 n := by
  by_cases h : n ≤ 218
  · exact band2to218 n lo h
  · exact band219to434 n (by omega) hi

private theorem band435to462 (n : ℕ) (lo : 435 ≤ n) (hi : n ≤ 462) : Early64Or703 n := by
  interval_cases n
  · exact Or.inr ⟨4, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨5, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨7, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨40, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨4, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨8, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨5, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩

private theorem band463to489 (n : ℕ) (lo : 463 ≤ n) (hi : n ≤ 489) : Early64Or703 n := by
  interval_cases n
  · exact Or.inr ⟨12, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨4, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨5, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨8, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨16, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨4, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨20, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩

private theorem band435to489 (n : ℕ) (lo : 435 ≤ n) (hi : n ≤ 489) : Early64Or703 n := by
  by_cases h : n ≤ 462
  · exact band435to462 n lo h
  · exact band463to489 n (by omega) hi

private theorem band490to516 (n : ℕ) (lo : 490 ≤ n) (hi : n ≤ 516) : Early64Or703 n := by
  interval_cases n
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨5, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨27, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨4, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨5, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨10, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨18, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨4, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩

private theorem band517to543 (n : ℕ) (lo : 517 ≤ n) (hi : n ≤ 543) : Early64Or703 n := by
  interval_cases n
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨7, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨5, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨7, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨4, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨5, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨13, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨13, by decide, by decide⟩

private theorem band490to543 (n : ℕ) (lo : 490 ≤ n) (hi : n ≤ 543) : Early64Or703 n := by
  by_cases h : n ≤ 516
  · exact band490to516 n lo h
  · exact band517to543 n (by omega) hi

private theorem band435to543 (n : ℕ) (lo : 435 ≤ n) (hi : n ≤ 543) : Early64Or703 n := by
  by_cases h : n ≤ 489
  · exact band435to489 n lo h
  · exact band490to543 n (by omega) hi

private theorem band544to570 (n : ℕ) (lo : 544 ≤ n) (hi : n ≤ 570) : Early64Or703 n := by
  interval_cases n
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨4, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨8, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨5, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨16, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨4, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨5, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩

private theorem band571to597 (n : ℕ) (lo : 571 ≤ n) (hi : n ≤ 597) : Early64Or703 n := by
  interval_cases n
  · exact Or.inr ⟨7, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨10, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨4, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨10, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨5, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨8, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨4, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩

private theorem band544to597 (n : ℕ) (lo : 544 ≤ n) (hi : n ≤ 597) : Early64Or703 n := by
  by_cases h : n ≤ 570
  · exact band544to570 n lo h
  · exact band571to597 n (by omega) hi

private theorem band598to624 (n : ℕ) (lo : 598 ≤ n) (hi : n ≤ 624) : Early64Or703 n := by
  interval_cases n
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨5, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨16, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨8, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨4, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨12, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨5, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨13, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩

private theorem band625to651 (n : ℕ) (lo : 625 ≤ n) (hi : n ≤ 651) : Early64Or703 n := by
  interval_cases n
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨4, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨5, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨8, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨23, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨4, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨7, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨5, by decide, by decide⟩

private theorem band598to651 (n : ℕ) (lo : 598 ≤ n) (hi : n ≤ 651) : Early64Or703 n := by
  by_cases h : n ≤ 624
  · exact band598to624 n lo h
  · exact band625to651 n (by omega) hi

private theorem band544to651 (n : ℕ) (lo : 544 ≤ n) (hi : n ≤ 651) : Early64Or703 n := by
  by_cases h : n ≤ 597
  · exact band544to597 n lo h
  · exact band598to651 n (by omega) hi

private theorem band435to651 (n : ℕ) (lo : 435 ≤ n) (hi : n ≤ 651) : Early64Or703 n := by
  by_cases h : n ≤ 543
  · exact band435to543 n lo h
  · exact band544to651 n (by omega) hi

private theorem band652to678 (n : ℕ) (lo : 652 ≤ n) (hi : n ≤ 678) : Early64Or703 n := by
  interval_cases n
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨7, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨4, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨5, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨24, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨39, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨4, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩

private theorem band679to705 (n : ℕ) (lo : 679 ≤ n) (hi : n ≤ 705) : Early64Or703 n := by
  interval_cases n
  · exact Or.inr ⟨13, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨5, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨8, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨4, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨5, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨7, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩

private theorem band652to705 (n : ℕ) (lo : 652 ≤ n) (hi : n ≤ 705) : Early64Or703 n := by
  by_cases h : n ≤ 678
  · exact band652to678 n lo h
  · exact band679to705 n (by omega) hi

private theorem band706to732 (n : ℕ) (lo : 706 ≤ n) (hi : n ≤ 732) : Early64Or703 n := by
  interval_cases n
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨4, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨8, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨5, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨13, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨4, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨5, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨8, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩

private theorem band733to759 (n : ℕ) (lo : 733 ≤ n) (hi : n ≤ 759) : Early64Or703 n := by
  interval_cases n
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨10, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨4, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨24, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨5, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨21, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨4, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨5, by decide, by decide⟩

private theorem band706to759 (n : ℕ) (lo : 706 ≤ n) (hi : n ≤ 759) : Early64Or703 n := by
  by_cases h : n ≤ 732
  · exact band706to732 n lo h
  · exact band733to759 n (by omega) hi

private theorem band652to759 (n : ℕ) (lo : 652 ≤ n) (hi : n ≤ 759) : Early64Or703 n := by
  by_cases h : n ≤ 705
  · exact band652to705 n lo h
  · exact band706to759 n (by omega) hi

private theorem band760to786 (n : ℕ) (lo : 760 ≤ n) (hi : n ≤ 786) : Early64Or703 n := by
  interval_cases n
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨20, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨16, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨4, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨7, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨5, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨7, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩

private theorem band787to813 (n : ℕ) (lo : 787 ≤ n) (hi : n ≤ 813) : Early64Or703 n := by
  interval_cases n
  · exact Or.inr ⟨4, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨5, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨27, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨13, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨4, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨8, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨5, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩

private theorem band760to813 (n : ℕ) (lo : 760 ≤ n) (hi : n ≤ 813) : Early64Or703 n := by
  by_cases h : n ≤ 786
  · exact band760to786 n lo h
  · exact band787to813 n (by omega) hi

private theorem band814to840 (n : ℕ) (lo : 814 ≤ n) (hi : n ≤ 840) : Early64Or703 n := by
  interval_cases n
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨10, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨4, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨5, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨7, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨15, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨4, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨15, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩

private theorem band841to867 (n : ℕ) (lo : 841 ≤ n) (hi : n ≤ 867) : Early64Or703 n := by
  interval_cases n
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨5, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨8, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨4, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨5, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨16, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨8, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨4, by decide, by decide⟩

private theorem band814to867 (n : ℕ) (lo : 814 ≤ n) (hi : n ≤ 867) : Early64Or703 n := by
  by_cases h : n ≤ 840
  · exact band814to840 n lo h
  · exact band841to867 n (by omega) hi

private theorem band760to867 (n : ℕ) (lo : 760 ≤ n) (hi : n ≤ 867) : Early64Or703 n := by
  by_cases h : n ≤ 813
  · exact band760to813 n lo h
  · exact band814to867 n (by omega) hi

private theorem band652to867 (n : ℕ) (lo : 652 ≤ n) (hi : n ≤ 867) : Early64Or703 n := by
  by_cases h : n ≤ 759
  · exact band652to759 n lo h
  · exact band760to867 n (by omega) hi

private theorem band435to867 (n : ℕ) (lo : 435 ≤ n) (hi : n ≤ 867) : Early64Or703 n := by
  by_cases h : n ≤ 651
  · exact band435to651 n lo h
  · exact band652to867 n (by omega) hi

private theorem band2to867 (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 867) : Early64Or703 n := by
  by_cases h : n ≤ 434
  · exact band2to434 n lo h
  · exact band435to867 n (by omega) hi

theorem screen867_29 (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 867) : Early64Or703 n :=
  band2to867 n lo hi

theorem trace703_29 : FirstCross29 703 81 ∧ prefixOdds 81 703 = 51 ∧ run 81 703 = 628 := by
  have t0 : CheckedPrefix29 703 0 703 0 := by
    constructor
    · rfl
    · rfl
    · intro i hi
      omega
  have t1 : CheckedPrefix29 703 1 1055 1 := extendChecked29 t0 1055 1 (by decide) (by decide) (by decide)
  have t2 : CheckedPrefix29 703 2 1583 2 := extendChecked29 t1 1583 2 (by decide) (by decide) (by decide)
  have t3 : CheckedPrefix29 703 3 2375 3 := extendChecked29 t2 2375 3 (by decide) (by decide) (by decide)
  have t4 : CheckedPrefix29 703 4 3563 4 := extendChecked29 t3 3563 4 (by decide) (by decide) (by decide)
  have t5 : CheckedPrefix29 703 5 5345 5 := extendChecked29 t4 5345 5 (by decide) (by decide) (by decide)
  have t6 : CheckedPrefix29 703 6 8018 6 := extendChecked29 t5 8018 6 (by decide) (by decide) (by decide)
  have t7 : CheckedPrefix29 703 7 4009 6 := extendChecked29 t6 4009 6 (by decide) (by decide) (by decide)
  have t8 : CheckedPrefix29 703 8 6014 7 := extendChecked29 t7 6014 7 (by decide) (by decide) (by decide)
  have t9 : CheckedPrefix29 703 9 3007 7 := extendChecked29 t8 3007 7 (by decide) (by decide) (by decide)
  have t10 : CheckedPrefix29 703 10 4511 8 := extendChecked29 t9 4511 8 (by decide) (by decide) (by decide)
  have t11 : CheckedPrefix29 703 11 6767 9 := extendChecked29 t10 6767 9 (by decide) (by decide) (by decide)
  have t12 : CheckedPrefix29 703 12 10151 10 := extendChecked29 t11 10151 10 (by decide) (by decide) (by decide)
  have t13 : CheckedPrefix29 703 13 15227 11 := extendChecked29 t12 15227 11 (by decide) (by decide) (by decide)
  have t14 : CheckedPrefix29 703 14 22841 12 := extendChecked29 t13 22841 12 (by decide) (by decide) (by decide)
  have t15 : CheckedPrefix29 703 15 34262 13 := extendChecked29 t14 34262 13 (by decide) (by decide) (by decide)
  have t16 : CheckedPrefix29 703 16 17131 13 := extendChecked29 t15 17131 13 (by decide) (by decide) (by decide)
  have t17 : CheckedPrefix29 703 17 25697 14 := extendChecked29 t16 25697 14 (by decide) (by decide) (by decide)
  have t18 : CheckedPrefix29 703 18 38546 15 := extendChecked29 t17 38546 15 (by decide) (by decide) (by decide)
  have t19 : CheckedPrefix29 703 19 19273 15 := extendChecked29 t18 19273 15 (by decide) (by decide) (by decide)
  have t20 : CheckedPrefix29 703 20 28910 16 := extendChecked29 t19 28910 16 (by decide) (by decide) (by decide)
  have t21 : CheckedPrefix29 703 21 14455 16 := extendChecked29 t20 14455 16 (by decide) (by decide) (by decide)
  have t22 : CheckedPrefix29 703 22 21683 17 := extendChecked29 t21 21683 17 (by decide) (by decide) (by decide)
  have t23 : CheckedPrefix29 703 23 32525 18 := extendChecked29 t22 32525 18 (by decide) (by decide) (by decide)
  have t24 : CheckedPrefix29 703 24 48788 19 := extendChecked29 t23 48788 19 (by decide) (by decide) (by decide)
  have t25 : CheckedPrefix29 703 25 24394 19 := extendChecked29 t24 24394 19 (by decide) (by decide) (by decide)
  have t26 : CheckedPrefix29 703 26 12197 19 := extendChecked29 t25 12197 19 (by decide) (by decide) (by decide)
  have t27 : CheckedPrefix29 703 27 18296 20 := extendChecked29 t26 18296 20 (by decide) (by decide) (by decide)
  have t28 : CheckedPrefix29 703 28 9148 20 := extendChecked29 t27 9148 20 (by decide) (by decide) (by decide)
  have t29 : CheckedPrefix29 703 29 4574 20 := extendChecked29 t28 4574 20 (by decide) (by decide) (by decide)
  have t30 : CheckedPrefix29 703 30 2287 20 := extendChecked29 t29 2287 20 (by decide) (by decide) (by decide)
  have t31 : CheckedPrefix29 703 31 3431 21 := extendChecked29 t30 3431 21 (by decide) (by decide) (by decide)
  have t32 : CheckedPrefix29 703 32 5147 22 := extendChecked29 t31 5147 22 (by decide) (by decide) (by decide)
  have t33 : CheckedPrefix29 703 33 7721 23 := extendChecked29 t32 7721 23 (by decide) (by decide) (by decide)
  have t34 : CheckedPrefix29 703 34 11582 24 := extendChecked29 t33 11582 24 (by decide) (by decide) (by decide)
  have t35 : CheckedPrefix29 703 35 5791 24 := extendChecked29 t34 5791 24 (by decide) (by decide) (by decide)
  have t36 : CheckedPrefix29 703 36 8687 25 := extendChecked29 t35 8687 25 (by decide) (by decide) (by decide)
  have t37 : CheckedPrefix29 703 37 13031 26 := extendChecked29 t36 13031 26 (by decide) (by decide) (by decide)
  have t38 : CheckedPrefix29 703 38 19547 27 := extendChecked29 t37 19547 27 (by decide) (by decide) (by decide)
  have t39 : CheckedPrefix29 703 39 29321 28 := extendChecked29 t38 29321 28 (by decide) (by decide) (by decide)
  have t40 : CheckedPrefix29 703 40 43982 29 := extendChecked29 t39 43982 29 (by decide) (by decide) (by decide)
  have t41 : CheckedPrefix29 703 41 21991 29 := extendChecked29 t40 21991 29 (by decide) (by decide) (by decide)
  have t42 : CheckedPrefix29 703 42 32987 30 := extendChecked29 t41 32987 30 (by decide) (by decide) (by decide)
  have t43 : CheckedPrefix29 703 43 49481 31 := extendChecked29 t42 49481 31 (by decide) (by decide) (by decide)
  have t44 : CheckedPrefix29 703 44 74222 32 := extendChecked29 t43 74222 32 (by decide) (by decide) (by decide)
  have t45 : CheckedPrefix29 703 45 37111 32 := extendChecked29 t44 37111 32 (by decide) (by decide) (by decide)
  have t46 : CheckedPrefix29 703 46 55667 33 := extendChecked29 t45 55667 33 (by decide) (by decide) (by decide)
  have t47 : CheckedPrefix29 703 47 83501 34 := extendChecked29 t46 83501 34 (by decide) (by decide) (by decide)
  have t48 : CheckedPrefix29 703 48 125252 35 := extendChecked29 t47 125252 35 (by decide) (by decide) (by decide)
  have t49 : CheckedPrefix29 703 49 62626 35 := extendChecked29 t48 62626 35 (by decide) (by decide) (by decide)
  have t50 : CheckedPrefix29 703 50 31313 35 := extendChecked29 t49 31313 35 (by decide) (by decide) (by decide)
  have t51 : CheckedPrefix29 703 51 46970 36 := extendChecked29 t50 46970 36 (by decide) (by decide) (by decide)
  have t52 : CheckedPrefix29 703 52 23485 36 := extendChecked29 t51 23485 36 (by decide) (by decide) (by decide)
  have t53 : CheckedPrefix29 703 53 35228 37 := extendChecked29 t52 35228 37 (by decide) (by decide) (by decide)
  have t54 : CheckedPrefix29 703 54 17614 37 := extendChecked29 t53 17614 37 (by decide) (by decide) (by decide)
  have t55 : CheckedPrefix29 703 55 8807 37 := extendChecked29 t54 8807 37 (by decide) (by decide) (by decide)
  have t56 : CheckedPrefix29 703 56 13211 38 := extendChecked29 t55 13211 38 (by decide) (by decide) (by decide)
  have t57 : CheckedPrefix29 703 57 19817 39 := extendChecked29 t56 19817 39 (by decide) (by decide) (by decide)
  have t58 : CheckedPrefix29 703 58 29726 40 := extendChecked29 t57 29726 40 (by decide) (by decide) (by decide)
  have t59 : CheckedPrefix29 703 59 14863 40 := extendChecked29 t58 14863 40 (by decide) (by decide) (by decide)
  have t60 : CheckedPrefix29 703 60 22295 41 := extendChecked29 t59 22295 41 (by decide) (by decide) (by decide)
  have t61 : CheckedPrefix29 703 61 33443 42 := extendChecked29 t60 33443 42 (by decide) (by decide) (by decide)
  have t62 : CheckedPrefix29 703 62 50165 43 := extendChecked29 t61 50165 43 (by decide) (by decide) (by decide)
  have t63 : CheckedPrefix29 703 63 75248 44 := extendChecked29 t62 75248 44 (by decide) (by decide) (by decide)
  have t64 : CheckedPrefix29 703 64 37624 44 := extendChecked29 t63 37624 44 (by decide) (by decide) (by decide)
  have t65 : CheckedPrefix29 703 65 18812 44 := extendChecked29 t64 18812 44 (by decide) (by decide) (by decide)
  have t66 : CheckedPrefix29 703 66 9406 44 := extendChecked29 t65 9406 44 (by decide) (by decide) (by decide)
  have t67 : CheckedPrefix29 703 67 4703 44 := extendChecked29 t66 4703 44 (by decide) (by decide) (by decide)
  have t68 : CheckedPrefix29 703 68 7055 45 := extendChecked29 t67 7055 45 (by decide) (by decide) (by decide)
  have t69 : CheckedPrefix29 703 69 10583 46 := extendChecked29 t68 10583 46 (by decide) (by decide) (by decide)
  have t70 : CheckedPrefix29 703 70 15875 47 := extendChecked29 t69 15875 47 (by decide) (by decide) (by decide)
  have t71 : CheckedPrefix29 703 71 23813 48 := extendChecked29 t70 23813 48 (by decide) (by decide) (by decide)
  have t72 : CheckedPrefix29 703 72 35720 49 := extendChecked29 t71 35720 49 (by decide) (by decide) (by decide)
  have t73 : CheckedPrefix29 703 73 17860 49 := extendChecked29 t72 17860 49 (by decide) (by decide) (by decide)
  have t74 : CheckedPrefix29 703 74 8930 49 := extendChecked29 t73 8930 49 (by decide) (by decide) (by decide)
  have t75 : CheckedPrefix29 703 75 4465 49 := extendChecked29 t74 4465 49 (by decide) (by decide) (by decide)
  have t76 : CheckedPrefix29 703 76 6698 50 := extendChecked29 t75 6698 50 (by decide) (by decide) (by decide)
  have t77 : CheckedPrefix29 703 77 3349 50 := extendChecked29 t76 3349 50 (by decide) (by decide) (by decide)
  have t78 : CheckedPrefix29 703 78 5024 51 := extendChecked29 t77 5024 51 (by decide) (by decide) (by decide)
  have t79 : CheckedPrefix29 703 79 2512 51 := extendChecked29 t78 2512 51 (by decide) (by decide) (by decide)
  have t80 : CheckedPrefix29 703 80 1256 51 := extendChecked29 t79 1256 51 (by decide) (by decide) (by decide)
  have t81 : CheckedPrefix29 703 81 628 51 := extendChecked29 t80 628 51 (by decide) (by decide) (by decide)
  refine ⟨⟨?_, t81.safe⟩, t81.count, t81.endpoint⟩
  rw [t81.count]
  decide

#print axioms screen867_29
#print axioms trace703_29
end CRF.Block29
