module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boon Suan Ho, "A new lower bound for the
   kissing number in 19 dimensions", arXiv:2603.10425, https://arxiv.org/abs/2603.10425.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_10425.AmbientCode

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import TauCeti.InformationTheory.Coding.Puncture.Coherence

/-!
# Low-Weight Words of the Ambient Punctured Golay Code

Proves that every nonzero codeword of `ambientCodeD` has Hamming weight at least `3`, classifies
the `21` codewords of Hamming weight `3` or `4` (`lowWeightSet`), partitions them across five
`subcodeM`-cosets (`tableCosetWords`, `tableWords`), and identifies their `F₂`-span `subcodeK` as
`subcodeM ⊔ span {s₁, s₂, s₃, s₄}`.

## Main declarations

- `three_le_hammingMinDist_ambientCodeD`, `three_le_hammingNorm_ambientCodeD`: minimum distance
  lower bound `3 ≤ d(D)` and minimum nonzero weight `3 ≤ wt(x)` on `ambientCodeD`.
- `lowWeightSet`, `subcodeK`, `tableCosetWords`, `tableWords`, `tableWords_card`: the set `S` of
  codewords of weight `3` or `4` in `D`, its linear span `K`, and the explicit `21`-word coset
  listing.
- `lowWeightSet_eq_tableWords`, `mem_lowWeightSet_of_mem_tableWords`,
  `tableCosetWords_subset_coset`: exact classification of `S` and membership in the five `M`-cosets
  `s₁ + M, ..., s₅ + M`.
- `mVec_mem_subcodeK`, `subcodeM_le_subcodeK`, `sVec_mem_subcodeK`, `s5Word_mem_subcodeK`,
  `subcodeK_eq_sup`: generator inclusion and span identity `K = span(M, s₁, s₂, s₃, s₄)`.

## Source correspondence

- `kissing_v2.tex`: Section 3 (`tab:lowweight`, `prop:structure`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_10425

open Matrix TauCeti

/-! ### Minimum nonzero weight of `ambientCodeD` and low-weight set `S` -/

/-- The minimum Hamming distance of `ambientCodeD` is at least `3`. -/
theorem three_le_hammingMinDist_ambientCodeD :
    3 ≤ Set.hammingMinDist (ambientCodeD : Set (Fin 19 → ZMod 2)) := by
  have h1 := hammingMinDist_le_hammingMinDist_puncture_add_card_compl
    extendedCodeDtilde {i : Fin 24 | i.val < 19}
  have hcard : Fintype.card ({i : Fin 24 | i.val < 19}ᶜ : Set (Fin 24)) = 5 := by decide
  rw [hammingMinDist_extendedCodeDtilde, hcard] at h1
  have hr : Set.hammingMinDist (ambientCodeD : Set (Fin 19 → ZMod 2)) =
      Set.hammingMinDist
        (TauCeti.puncture extendedCodeDtilde {i : Fin 24 | i.val < 19} :
          Set ({i : Fin 24 | i.val < 19} → ZMod 2)) := by
    rw [← ambientCodeD_eq_puncture_extendedCodeDtilde, hammingMinDist_reindex]
  omega

/-- Every nonzero codeword of `ambientCodeD` has Hamming weight at least `3`. -/
theorem three_le_hammingNorm_ambientCodeD {x : Fin 19 → ZMod 2}
    (hx : x ∈ ambientCodeD) (hx0 : x ≠ 0) : 3 ≤ hammingNorm x :=
  three_le_hammingMinDist_ambientCodeD.trans
    (Set.hammingMinDist_le_hammingNorm ambientCodeD.zero_mem hx hx0)

/-- The set `S` of codewords of `ambientCodeD` of Hamming weight `3` or `4`. -/
def lowWeightSet : Set (Fin 19 → ZMod 2) :=
  {x ∈ ambientCodeD | hammingNorm x = 3 ∨ hammingNorm x = 4}

/-- Definitional unfolding of `lowWeightSet`. -/
theorem lowWeightSet_def :
    lowWeightSet = {x ∈ ambientCodeD | hammingNorm x = 3 ∨ hammingNorm x = 4} := (rfl)

/-- Membership characterization for `lowWeightSet`. -/
@[simp]
theorem mem_lowWeightSet_iff {x : Fin 19 → ZMod 2} :
    x ∈ lowWeightSet ↔ x ∈ ambientCodeD ∧ (hammingNorm x = 3 ∨ hammingNorm x = 4) :=
  Iff.rfl

/-- The linear span `K = span S` of the low-weight words in `ambientCodeD`. -/
def subcodeK : LinearCode (ZMod 2) (Fin 19) :=
  Submodule.span (ZMod 2) lowWeightSet

/-- Definitional unfolding of `subcodeK`. -/
theorem subcodeK_def : subcodeK = Submodule.span (ZMod 2) lowWeightSet := (rfl)

/-- `subcodeK` is a subcode of `ambientCodeD`. -/
theorem subcodeK_le_ambientCodeD : subcodeK ≤ ambientCodeD := by
  rw [subcodeK_def, Submodule.span_le]
  intro x hx
  exact hx.1

/-! ### Explicit coset blocks of the 21 low-weight words -/

/-- The five blocks of low-weight words lying in the cosets `s₁ + M, ..., s₅ + M`. -/
@[expose] def tableCosetWords (i : Fin 5) : Finset (Fin 19 → ZMod 2) :=
  match i with
  | 0 => {supportWord19 {2, 11, 14}, supportWord19 {1, 4, 7, 9},
      supportWord19 {3, 6, 8, 19}, supportWord19 {5, 12, 13, 16},
      supportWord19 {10, 15, 17, 18}}
  | 1 => {supportWord19 {1, 5, 6, 18}, supportWord19 {3, 9, 13, 17},
      supportWord19 {4, 8, 10, 12}, supportWord19 {7, 15, 16, 19}}
  | 2 => {supportWord19 {1, 3, 12, 15}, supportWord19 {4, 5, 17, 19},
      supportWord19 {6, 9, 10, 16}, supportWord19 {7, 8, 13, 18}}
  | 3 => {supportWord19 {1, 10, 13, 19}, supportWord19 {3, 4, 16, 18},
      supportWord19 {5, 8, 9, 15}, supportWord19 {6, 7, 12, 17}}
  | 4 => {supportWord19 {1, 8, 16, 17}, supportWord19 {3, 5, 7, 10},
      supportWord19 {4, 6, 13, 15}, supportWord19 {9, 12, 18, 19}}

/-- The finite set of all `21` low-weight words across the five coset blocks. -/
@[expose] def tableWords : Finset (Fin 19 → ZMod 2) :=
  Finset.univ.biUnion tableCosetWords

/-- Definitional unfolding of `tableWords`. -/
theorem tableWords_def : tableWords = Finset.univ.biUnion tableCosetWords := rfl

/-- Membership characterization for `tableWords`. -/
@[simp]
theorem mem_tableWords_iff {x : Fin 19 → ZMod 2} :
    x ∈ tableWords ↔ ∃ i : Fin 5, x ∈ tableCosetWords i := by
  simp [tableWords]

/-- Each of the five low-weight blocks lies in the corresponding coset `s₁ + M, ..., s₅ + M`. -/
theorem tableCosetWords_subset_coset (i : Fin 5) {x : Fin 19 → ZMod 2}
    (hx : x ∈ tableCosetWords i) :
    x - (if h : i.val < 4 then sVec ⟨i.val, h⟩ else s5Word) ∈ subcodeM := by
  have hm : ∀ k : Fin 6, mVec k ∈ subcodeM := fun k ↦ by
    rw [subcodeM_def]; exact Submodule.subset_span ⟨k, rfl⟩
  have hsub : ∀ z ∈ tableCosetWords i,
      ∃ a : Fin 6 → ZMod 2,
        z - (if h : i.val < 4 then sVec ⟨i.val, h⟩ else s5Word) = ∑ k : Fin 6, a k • mVec k := by
    fin_cases i
    · intro z hz
      simp only [tableCosetWords, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl
      · refine ⟨![1, 1, 0, 1, 0, 0], ?_⟩; ext c; fin_cases c <;> decide
      · refine ⟨![0, 0, 0, 0, 0, 0], ?_⟩; ext c; fin_cases c <;> decide
      · refine ⟨![1, 0, 1, 1, 0, 1], ?_⟩; ext c; fin_cases c <;> decide
      · refine ⟨![1, 0, 0, 1, 1, 0], ?_⟩; ext c; fin_cases c <;> decide
      · refine ⟨![1, 0, 0, 1, 0, 0], ?_⟩; ext c; fin_cases c <;> decide
    · intro z hz
      simp only [tableCosetWords, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · refine ⟨![0, 0, 0, 0, 0, 0], ?_⟩; ext c; fin_cases c <;> decide
      · refine ⟨![1, 0, 1, 0, 1, 1], ?_⟩; ext c; fin_cases c <;> decide
      · refine ⟨![1, 0, 0, 1, 1, 1], ?_⟩; ext c; fin_cases c <;> decide
      · refine ⟨![1, 0, 0, 0, 1, 1], ?_⟩; ext c; fin_cases c <;> decide
    · intro z hz
      simp only [tableCosetWords, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · refine ⟨![0, 0, 0, 0, 0, 0], ?_⟩; ext c; fin_cases c <;> decide
      · refine ⟨![1, 0, 1, 1, 1, 0], ?_⟩; ext c; fin_cases c <;> decide
      · refine ⟨![1, 0, 1, 0, 0, 1], ?_⟩; ext c; fin_cases c <;> decide
      · refine ⟨![1, 0, 1, 0, 0, 0], ?_⟩; ext c; fin_cases c <;> decide
    · intro z hz
      simp only [tableCosetWords, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · refine ⟨![0, 0, 0, 0, 0, 0], ?_⟩; ext c; fin_cases c <;> decide
      · refine ⟨![1, 0, 1, 1, 0, 0], ?_⟩; ext c; fin_cases c <;> decide
      · refine ⟨![1, 0, 0, 0, 1, 0], ?_⟩; ext c; fin_cases c <;> decide
      · refine ⟨![1, 0, 0, 0, 0, 1], ?_⟩; ext c; fin_cases c <;> decide
    · intro z hz
      simp only [tableCosetWords, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · refine ⟨![1, 0, 1, 0, 1, 0], ?_⟩; ext c; fin_cases c <;> decide
      · refine ⟨![0, 0, 0, 0, 0, 0], ?_⟩; ext c; fin_cases c <;> decide
      · refine ⟨![0, 0, 1, 1, 1, 1], ?_⟩; ext c; fin_cases c <;> decide
      · refine ⟨![0, 0, 1, 0, 1, 0], ?_⟩; ext c; fin_cases c <;> decide
  obtain ⟨a, ha⟩ := hsub x hx
  rw [ha]
  exact subcodeM.sum_mem fun k _ ↦ subcodeM.smul_mem _ (hm k)

/-! ### Bitmask representation and tail-weight decomposition for `lowWeightSet` -/

private theorem zmod2_val_eq_one_iff : ∀ z : ZMod 2, z.val = 1 ↔ z = 1 := by
  decide

private theorem zmod2_val_eq_one_decide : ∀ z : ZMod 2, decide (z.val = 1) = decide (z = 1) := by
  decide

private theorem zmod2_add_eq_one_decide :
    ∀ a b : ZMod 2, decide (a + b = 1) = (decide (a = 1) ^^ decide (b = 1)) := by
  decide

private theorem zmod2_eq_of_decide_eq_one :
    ∀ {a b : ZMod 2}, decide (a = 1) = decide (b = 1) → a = b := by
  decide

/-- Recursive binary-mask encoding of a word in `Fin n → ZMod 2`. -/
private def encodeBits : ∀ {n : ℕ}, (Fin n → ZMod 2) → ℕ
  | 0, _ => 0
  | _ + 1, w => (w 0).val + 2 * encodeBits (fun i ↦ w i.succ)

private theorem encodeBits_testBit :
    ∀ {n : ℕ} (w : Fin n → ZMod 2) (i : ℕ),
      (encodeBits w).testBit i = if h : i < n then decide (w ⟨i, h⟩ = 1) else false
  | 0, _, i => by simp [encodeBits]
  | n + 1, w, 0 => by
    simp only [encodeBits, Nat.testBit_zero, Nat.zero_lt_succ, ↓reduceDIte]
    have hv : (w 0).val < 2 := ZMod.val_lt (w 0)
    have hmod : ((w 0).val + 2 * encodeBits (fun j ↦ w j.succ)) % 2 = (w 0).val := by omega
    rw [hmod]
    exact zmod2_val_eq_one_decide (w 0)
  | n + 1, w, i + 1 => by
    rw [encodeBits, Nat.testBit_add_one]
    have hv : (w 0).val < 2 := ZMod.val_lt (w 0)
    have hdiv : ((w 0).val + 2 * encodeBits (fun j ↦ w j.succ)) / 2 =
        encodeBits (fun j ↦ w j.succ) := by omega
    rw [hdiv, encodeBits_testBit]
    by_cases hi : i < n
    · have hi' : i + 1 < n + 1 := by omega
      simp [hi, hi', Fin.succ]
    · have hi' : ¬ (i + 1 < n + 1) := by omega
      simp [hi, hi']

private theorem encodeBits_injective {n : ℕ} : Function.Injective (encodeBits (n := n)) := by
  intro u v h
  ext j
  have hb := congrArg (fun m ↦ m.testBit j.val) h
  simp only [encodeBits_testBit, j.isLt, ↓reduceDIte] at hb
  exact zmod2_eq_of_decide_eq_one hb

private theorem encodeBits_zero (n : ℕ) : encodeBits (0 : Fin n → ZMod 2) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp [encodeBits_testBit]

private theorem encodeBits_add {n : ℕ} (u v : Fin n → ZMod 2) :
    encodeBits (u + v) = encodeBits u ^^^ encodeBits v := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, encodeBits_testBit, encodeBits_testBit, encodeBits_testBit]
  by_cases hi : i < n
  · simp only [hi, ↓reduceDIte, Pi.add_apply]
    exact zmod2_add_eq_one_decide (u ⟨i, hi⟩) (v ⟨i, hi⟩)
  · simp [hi]

private theorem encodeBits_smul {n : ℕ} (c : ZMod 2) (u : Fin n → ZMod 2) :
    encodeBits (c • u) = if c = 1 then encodeBits u else 0 := by
  fin_cases c
  · change encodeBits ((0 : ZMod 2) • u) = if (0 : ZMod 2) = 1 then encodeBits u else 0
    rw [zero_smul, encodeBits_zero]
    simp
  · change encodeBits ((1 : ZMod 2) • u) = if (1 : ZMod 2) = 1 then encodeBits u else 0
    simp

private theorem encodeBits_lt : ∀ {n : ℕ} (w : Fin n → ZMod 2), encodeBits w < 2 ^ n
  | 0, _ => by simp [encodeBits]
  | n + 1, w => by
    simp only [encodeBits, Nat.pow_succ']
    have hv : (w 0).val < 2 := ZMod.val_lt (w 0)
    have hlt := encodeBits_lt (fun j ↦ w j.succ)
    omega

/-- Bit-count of the lowest `k` bits of a natural number. -/
private def popcountN : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, m => m % 2 + popcountN k (m / 2)

private theorem zmod2_val_eq_ite_ne_zero (z : ZMod 2) :
    z.val = if z ≠ 0 then 1 else 0 := by
  fin_cases z <;> decide

private theorem popcountN_encodeBits :
    ∀ {n : ℕ} (w : Fin n → ZMod 2), popcountN n (encodeBits w) = hammingNorm w
  | 0, w => by simp [popcountN, hammingNorm]
  | n + 1, w => by
    have hv : (w 0).val < 2 := ZMod.val_lt (w 0)
    have hmod : ((w 0).val + 2 * encodeBits (fun j ↦ w j.succ)) % 2 = (w 0).val := by omega
    have hdiv : ((w 0).val + 2 * encodeBits (fun j ↦ w j.succ)) / 2 =
        encodeBits (fun j ↦ w j.succ) := by omega
    simp only [popcountN, encodeBits, hmod, hdiv, popcountN_encodeBits]
    simp only [hammingNorm, Finset.card_filter]
    rw [Fin.sum_univ_succ, zmod2_val_eq_ite_ne_zero]

/-- Bitwise XOR linear combination of `n` masks driven by the bits of `m`. -/
private def xorSpan : ∀ {n : ℕ}, (Fin n → ℕ) → ℕ → ℕ
  | 0, _, _ => 0
  | _ + 1, f, m => (if m % 2 = 1 then f 0 else 0) ^^^ xorSpan (fun i ↦ f i.succ) (m / 2)

private theorem xorSpan_encodeBits :
    ∀ {n m : ℕ} (B : Matrix (Fin n) (Fin m) (ZMod 2)) (c : Fin n → ZMod 2),
      encodeBits (c ᵥ* B) = xorSpan (fun r ↦ encodeBits (B.row r)) (encodeBits c)
  | 0, m, B, c => by
    have hc : c ᵥ* B = 0 := by ext j; simp [Matrix.vecMul, dotProduct]
    rw [hc, encodeBits_zero, xorSpan]
  | n + 1, m, B, c => by
    have hsplit : c ᵥ* B = c 0 • B.row 0 + (fun i ↦ c i.succ) ᵥ* B.submatrix Fin.succ id := by
      ext j
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hv : (c 0).val < 2 := ZMod.val_lt (c 0)
    have hmod : ((c 0).val + 2 * encodeBits (fun j ↦ c j.succ)) % 2 = (c 0).val := by omega
    have hdiv : ((c 0).val + 2 * encodeBits (fun j ↦ c j.succ)) / 2 =
        encodeBits (fun j ↦ c j.succ) := by omega
    rw [hsplit, encodeBits_add, encodeBits_smul, xorSpan_encodeBits]
    simp only [xorSpan, encodeBits, hmod, hdiv, zmod2_val_eq_one_iff]
    rfl

/-- Explicit `19`-bit integer masks of the `21` words in `tableWords`. -/
private def tableMasksLit : List ℕ :=
  [9218, 329, 262308, 38928, 213504, 131121, 69892, 2696, 311360, 18437, 327704,
   33568, 135360, 266753, 163852, 16784, 67680, 98433, 596, 20520, 395520]

private theorem tableWords_image_encodeBits :
    tableWords.image (encodeBits (n := 19)) = tableMasksLit.toFinset := by
  decide

/-- `tableWords` contains exactly `21` distinct codewords. -/
theorem tableWords_card : tableWords.card = 21 := by
  rw [← Finset.card_image_of_injective tableWords encodeBits_injective,
    tableWords_image_encodeBits]
  decide

/-- Right-inverse `5 × 12` matrix `L_P` satisfying `L_P * P = I₅`. -/
private def matLP : Matrix (Fin 5) (Fin 12) (ZMod 2) :=
  Matrix.of fun i j ↦
    let row : Fin 12 → ZMod 2 := match i with
      | 0 => ![0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0]
      | 1 => ![0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0]
      | 2 => ![0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0]
      | 3 => ![0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0]
      | 4 => ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    row j

/-- Basis `7 × 12` matrix `K_P` for the left kernel of `matP`. -/
private def matKP : Matrix (Fin 7) (Fin 12) (ZMod 2) :=
  Matrix.of fun i j ↦
    let row : Fin 12 → ZMod 2 := match i with
      | 0 => ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
      | 1 => ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
      | 2 => ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]
      | 3 => ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]
      | 4 => ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]
      | 5 => ![0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0]
      | 6 => ![0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1]
    row j

/-- Coordinate projection `12 × 7` matrix selecting the free kernel coordinates
`{0, 2, 3, 4, 5, 10, 11}`. -/
private def projFree : Matrix (Fin 12) (Fin 7) (ZMod 2) :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 0) ∨ (i = 2 ∧ j = 1) ∨ (i = 3 ∧ j = 2) ∨ (i = 4 ∧ j = 3) ∨
        (i = 5 ∧ j = 4) ∨ (i = 10 ∧ j = 5) ∨ (i = 11 ∧ j = 6) then 1 else 0

private theorem projFree_mul_matKP_add_matP_mul_matLP :
    projFree * matKP + matP * matLP = 1 := by
  decide

private theorem hammingNorm_vecMul_genMatGtilde (a : Fin 12 → ZMod 2) :
    hammingNorm (a ᵥ* genMatGtilde) = hammingNorm (a ᵥ* genMatG) + hammingNorm (a ᵥ* matP) := by
  simp only [hammingNorm, Finset.card_filter]
  have hsplit := @Fin.sum_univ_add _ _ 19 5
    (fun i : Fin 24 ↦ if (a ᵥ* genMatGtilde) i ≠ 0 then 1 else 0)
  rw [hsplit]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Matrix.vecMul, dotProduct]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hnat : (Fin.natAdd 19 j : Fin 24) = j.addNat 19 := Fin.ext (Nat.add_comm 19 j.val)
    rw [hnat]
    simp [Matrix.vecMul, dotProduct]

/-- The six vectors in `Fin 5 → ZMod 2` of Hamming weight `4` or `5`. -/
private def heavyTails (s : Fin 6) : Fin 5 → ZMod 2 :=
  match s with
  | 0 => ![1, 1, 1, 1, 0]
  | 1 => ![0, 1, 1, 1, 1]
  | 2 => ![1, 0, 1, 1, 1]
  | 3 => ![1, 1, 0, 1, 1]
  | 4 => ![1, 1, 1, 0, 1]
  | 5 => ![1, 1, 1, 1, 1]

private theorem exists_heavyTails_of_four_le_hammingNorm (t : Fin 5 → ZMod 2)
    (ht : 4 ≤ hammingNorm t) : ∃ s : Fin 6, t = heavyTails s := by
  have hor : ∀ v : Fin 5 → ZMod 2, 4 ≤ hammingNorm v →
      v = heavyTails 0 ∨ v = heavyTails 1 ∨ v = heavyTails 2 ∨
      v = heavyTails 3 ∨ v = heavyTails 4 ∨ v = heavyTails 5 := by
    decide
  rcases hor t ht with h | h | h | h | h | h
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩
  · exact ⟨2, h⟩
  · exact ⟨3, h⟩
  · exact ⟨4, h⟩
  · exact ⟨5, h⟩

/-- Precomputed `19`-bit masks of the seven rows of `matKP * genMatG`. -/
private def kpMasksLit : Fin 7 → ℕ :=
  ![493953, 381252, 314056, 252432, 168928, 459847, 129431]

private theorem encodeBits_matKP_genMatG_row :
    (fun r : Fin 7 ↦ encodeBits ((matKP * genMatG).row r)) = kpMasksLit := by
  ext r
  fin_cases r <;> decide

/-- Precomputed `19`-bit masks of `(heavyTails s ᵥ* matLP) ᵥ* genMatG`. -/
private def lpMasksLit : Fin 6 → ℕ :=
  ![329, 131121, 18437, 266753, 416636, 223051]

private theorem encodeBits_heavyTails_matLP_genMatG (s : Fin 6) :
    encodeBits ((heavyTails s ᵥ* matLP) ᵥ* genMatG) = lpMasksLit s := by
  fin_cases s <;> decide

private theorem lowWeight_coset_masks_mem (s : Fin 6) :
    ∀ m : Fin 128,
      (popcountN 19 (xorSpan kpMasksLit m.val ^^^ lpMasksLit s) = 3 ∨
        popcountN 19 (xorSpan kpMasksLit m.val ^^^ lpMasksLit s) = 4) →
        xorSpan kpMasksLit m.val ^^^ lpMasksLit s ∈ tableMasksLit := by
  fin_cases s <;> decide

private theorem tableWords_subset_lowWeightSet :
    (tableWords : Set (Fin 19 → ZMod 2)) ⊆ lowWeightSet := by
  intro x hx
  rw [Finset.mem_coe] at hx
  have hx_bi := hx
  rw [tableWords, Finset.mem_biUnion] at hx_bi
  obtain ⟨i, _, hxi⟩ := hx_bi
  have hcos := subcodeM_le_ambientCodeD (tableCosetWords_subset_coset i hxi)
  have hrep : (if h : i.val < 4 then sVec ⟨i.val, h⟩ else s5Word) ∈ ambientCodeD := by
    by_cases hi : i.val < 4
    · simp only [hi, ↓reduceDIte]; exact sVec_mem_ambientCodeD ⟨i.val, hi⟩
    · simp only [hi, ↓reduceDIte]; exact s5Word_mem_ambientCodeD
  have hxD : x ∈ ambientCodeD := by
    simpa [sub_add_cancel] using ambientCodeD.add_mem hcos hrep
  have hmem_mask : encodeBits x ∈ tableMasksLit := by
    have himg : encodeBits x ∈ tableWords.image (encodeBits (n := 19)) :=
      Finset.mem_image_of_mem _ hx
    rwa [tableWords_image_encodeBits, List.mem_toFinset] at himg
  have hwt_lit : ∀ k ∈ tableMasksLit, popcountN 19 k = 3 ∨ popcountN 19 k = 4 := by
    decide
  have hxwt := hwt_lit (encodeBits x) hmem_mask
  rw [popcountN_encodeBits] at hxwt
  exact ⟨hxD, hxwt⟩

/-- The set `lowWeightSet` of weight-`3` and weight-`4` codewords in `ambientCodeD` equals
`tableWords`. -/
theorem lowWeightSet_eq_tableWords :
    lowWeightSet = (tableWords : Set (Fin 19 → ZMod 2)) := by
  refine Set.Subset.antisymm ?_ tableWords_subset_lowWeightSet
  rintro x ⟨hxD, hwt⟩
  rw [ambientCodeD_def, Matrix.mem_generatedBy_iff] at hxD
  obtain ⟨a, rfl⟩ := hxD
  have hy_mem : a ᵥ* genMatGtilde ∈ extendedCodeDtilde :=
    extendedCodeDtilde_def ▸ Matrix.mem_generatedBy_iff.mpr ⟨a, rfl⟩
  have hy_ne : a ᵥ* genMatGtilde ≠ 0 := by
    intro hy0
    have hx0 : a ᵥ* genMatG = 0 := by
      ext j
      have hj := congrFun hy0 (j.castAdd 5)
      simpa [Matrix.vecMul, dotProduct] using hj
    rw [hx0, hammingNorm_zero] at hwt
    omega
  have h8 : 8 ≤ hammingNorm (a ᵥ* genMatGtilde) :=
    eight_le_hammingNorm_extendedCodeDtilde hy_mem hy_ne
  rw [hammingNorm_vecMul_genMatGtilde] at h8
  obtain ⟨s, hs⟩ := exists_heavyTails_of_four_le_hammingNorm (a ᵥ* matP) (by omega)
  have ha_decomp : a = (a ᵥ* projFree) ᵥ* matKP + (a ᵥ* matP) ᵥ* matLP := by
    calc
      a = a ᵥ* (1 : Matrix (Fin 12) (Fin 12) (ZMod 2)) := (Matrix.vecMul_one a).symm
      _ = a ᵥ* (projFree * matKP + matP * matLP) := by
        rw [projFree_mul_matKP_add_matP_mul_matLP]
      _ = (a ᵥ* projFree) ᵥ* matKP + (a ᵥ* matP) ᵥ* matLP := by
        rw [Matrix.vecMul_add, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul]
  have hx_decomp : a ᵥ* genMatG =
      (a ᵥ* projFree) ᵥ* (matKP * genMatG) + ((heavyTails s ᵥ* matLP) ᵥ* genMatG) := by
    calc
      a ᵥ* genMatG = ((a ᵥ* projFree) ᵥ* matKP + (a ᵥ* matP) ᵥ* matLP) ᵥ* genMatG := by
        rw [← ha_decomp]
      _ = (a ᵥ* projFree) ᵥ* (matKP * genMatG) + ((heavyTails s ᵥ* matLP) ᵥ* genMatG) := by
        rw [hs, Matrix.add_vecMul, Matrix.vecMul_vecMul]
  let m : Fin 128 := ⟨encodeBits (a ᵥ* projFree), encodeBits_lt (a ᵥ* projFree)⟩
  have hmask : encodeBits (a ᵥ* genMatG) = xorSpan kpMasksLit m.val ^^^ lpMasksLit s := by
    rw [hx_decomp, encodeBits_add, xorSpan_encodeBits, encodeBits_matKP_genMatG_row,
      encodeBits_heavyTails_matLP_genMatG]
  have hpop : popcountN 19 (encodeBits (a ᵥ* genMatG)) = 3 ∨
      popcountN 19 (encodeBits (a ᵥ* genMatG)) = 4 := by
    rwa [popcountN_encodeBits]
  have hmem_lit : encodeBits (a ᵥ* genMatG) ∈ tableMasksLit := by
    rw [hmask]
    exact lowWeight_coset_masks_mem s m (hmask ▸ hpop)
  have hmem_img : encodeBits (a ᵥ* genMatG) ∈ tableWords.image (encodeBits (n := 19)) := by
    rwa [tableWords_image_encodeBits, List.mem_toFinset]
  rw [Finset.mem_coe]
  rcases Finset.mem_image.mp hmem_img with ⟨w, hw, hweq⟩
  exact encodeBits_injective hweq ▸ hw

/-- Every word in `tableWords` lies in `lowWeightSet`. -/
theorem mem_lowWeightSet_of_mem_tableWords {x : Fin 19 → ZMod 2} (hx : x ∈ tableWords) :
    x ∈ lowWeightSet :=
  lowWeightSet_eq_tableWords ▸ hx

/-! ### Generator inclusions and span identification `K = span(M, s₁, s₂, s₃, s₄)` -/

/-- Each generator `mVec k` is a sum of two words in `tableWords`, hence lies in `subcodeK`. -/
theorem mVec_mem_subcodeK (k : Fin 6) : mVec k ∈ subcodeK := by
  have hm : ∀ i : Fin 5, ∀ x ∈ tableCosetWords i, x ∈ subcodeK := fun i x hx ↦
    Submodule.subset_span (mem_lowWeightSet_of_mem_tableWords
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩))
  fin_cases k
  · change mVec 0 ∈ subcodeK
    have h : mVec 0 = supportWord19 {1, 8, 16, 17} + supportWord19 {9, 12, 18, 19} := by
      ext c; fin_cases c <;> decide
    rw [h]
    exact subcodeK.add_mem (hm 4 _ (by decide)) (hm 4 _ (by decide))
  · change mVec 1 ∈ subcodeK
    have h : mVec 1 = supportWord19 {2, 11, 14} + supportWord19 {10, 15, 17, 18} := by
      ext c; fin_cases c <;> decide
    rw [h]
    exact subcodeK.add_mem (hm 0 _ (by decide)) (hm 0 _ (by decide))
  · change mVec 2 ∈ subcodeK
    have h : mVec 2 = supportWord19 {3, 9, 13, 17} + supportWord19 {7, 15, 16, 19} := by
      ext c; fin_cases c <;> decide
    rw [h]
    exact subcodeK.add_mem (hm 1 _ (by decide)) (hm 1 _ (by decide))
  · change mVec 3 ∈ subcodeK
    have h : mVec 3 = supportWord19 {4, 8, 10, 12} + supportWord19 {7, 15, 16, 19} := by
      ext c; fin_cases c <;> decide
    rw [h]
    exact subcodeK.add_mem (hm 1 _ (by decide)) (hm 1 _ (by decide))
  · change mVec 4 ∈ subcodeK
    have h : mVec 4 = supportWord19 {5, 12, 13, 16} + supportWord19 {10, 15, 17, 18} := by
      ext c; fin_cases c <;> decide
    rw [h]
    exact subcodeK.add_mem (hm 0 _ (by decide)) (hm 0 _ (by decide))
  · change mVec 5 ∈ subcodeK
    have h : mVec 5 = supportWord19 {6, 9, 10, 16} + supportWord19 {7, 8, 13, 18} := by
      ext c; fin_cases c <;> decide
    rw [h]
    exact subcodeK.add_mem (hm 2 _ (by decide)) (hm 2 _ (by decide))

/-- `subcodeM` is contained in `subcodeK`. -/
theorem subcodeM_le_subcodeK : subcodeM ≤ subcodeK := by
  rw [subcodeM_def, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  exact mVec_mem_subcodeK k

/-- Each low-weight representative `sVec k` belongs to `lowWeightSet`. -/
theorem sVec_mem_lowWeightSet (k : Fin 4) : sVec k ∈ lowWeightSet := by
  have hk : sVec k ∈ tableCosetWords ⟨k.val, by omega⟩ := by fin_cases k <;> decide
  exact mem_lowWeightSet_of_mem_tableWords (Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, hk⟩)

/-- `s5Word` belongs to `lowWeightSet`. -/
theorem s5Word_mem_lowWeightSet : s5Word ∈ lowWeightSet := by
  have hk : s5Word ∈ tableCosetWords 4 := by decide
  exact mem_lowWeightSet_of_mem_tableWords (Finset.mem_biUnion.mpr ⟨4, Finset.mem_univ 4, hk⟩)

/-- Each `sVec k` belongs to `subcodeK`. -/
theorem sVec_mem_subcodeK (k : Fin 4) : sVec k ∈ subcodeK :=
  Submodule.subset_span (sVec_mem_lowWeightSet k)

/-- `s5Word` belongs to `subcodeK`. -/
theorem s5Word_mem_subcodeK : s5Word ∈ subcodeK :=
  Submodule.subset_span s5Word_mem_lowWeightSet

/-- The low-weight span `subcodeK` equals `subcodeM ⊔ span {s₁, s₂, s₃, s₄}`. -/
theorem subcodeK_eq_sup :
    subcodeK = subcodeM ⊔ Submodule.span (ZMod 2) (Set.range sVec) := by
  refine le_antisymm ?_ ?_
  · rw [subcodeK_def, Submodule.span_le, lowWeightSet_eq_tableWords]
    intro x hx
    rw [Finset.mem_coe, tableWords, Finset.mem_biUnion] at hx
    obtain ⟨i, _, hxi⟩ := hx
    have hcos := tableCosetWords_subset_coset i hxi
    have hrep : (if h : i.val < 4 then sVec ⟨i.val, h⟩ else s5Word) ∈
        subcodeM ⊔ Submodule.span (ZMod 2) (Set.range sVec) := by
      by_cases hi : i.val < 4
      · simp only [hi, ↓reduceDIte]
        exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨i.val, hi⟩, rfl⟩)
      · simp only [hi, ↓reduceDIte, s5Word_eq_sum]
        have hs : ∀ j : Fin 4, sVec j ∈ subcodeM ⊔ Submodule.span (ZMod 2) (Set.range sVec) :=
          fun j ↦ Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩)
        have hm : ∀ k : Fin 6, mVec k ∈ subcodeM ⊔ Submodule.span (ZMod 2) (Set.range sVec) :=
          fun k ↦ Submodule.mem_sup_left (subcodeM_def ▸ Submodule.subset_span ⟨k, rfl⟩)
        exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
          (Submodule.add_mem _ (Submodule.add_mem _ (hs 0) (hs 1)) (hs 2)) (hs 3))
          (hm 3)) (hm 5)
    have hadd := Submodule.add_mem _ (Submodule.mem_sup_left hcos) hrep
    simpa [sub_add_cancel] using hadd
  · refine sup_le subcodeM_le_subcodeK ?_
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact sVec_mem_subcodeK k

end Papers.arxiv_2603_10425
