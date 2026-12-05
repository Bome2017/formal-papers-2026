module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lebedev, "Quaternary Legendre Pairs
   of Lengths 42, 46, 52, 58, 66, 72, and 80", arXiv:2609.04589,
   https://arxiv.org/abs/2609.04589. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_04589.TreeCheck

/-!
# Explicit Quaternary Legendre Pairs at Already-Resolved Lengths 34, 74, 82, 122, and 158

Exact Gaussian-integer verification of the five explicit quaternary Legendre pairs at lengths
`34`, `74`, `82`, `122`, and `158` recorded in Nikita Lebedev, *Quaternary Legendre Pairs of
Lengths 42, 46, 52, 58, 66, 72, and 80* (`arXiv:2609.04589`), using balanced `StringTree`
decoding and packed kernel shift checks from `Papers.arxiv_2609_04589.TreeCheck`.

## Main declarations

* Length `34` (`seqA34`, `seqB34`): `isQuaternaryLegendrePair_34`, `sums_34`, `real_34`,
  `midpoint_psd_34`, `not_even_34`
* Length `74` (`seqU74`, `seqV74`): `isQuaternaryLegendrePair_74`, `sums_74`,
  `normalized_swap_74`, `real_74`, `midpoint_psd_74`, `reversible_74`
* Length `82` (`seqU82`, `seqV82`): `isQuaternaryLegendrePair_82`, `sums_82`,
  `normalized_swap_82`, `real_82`, `midpoint_psd_82`, `reversible_82`
* Length `122` (`seqU122`, `seqV122`): `isQuaternaryLegendrePair_122`, `sums_122`,
  `normalized_swap_122`, `real_122`, `midpoint_psd_122`
* Length `158` (`seqU158`, `seqV158`): `isQuaternaryLegendrePair_158`, `sums_158`,
  `normalized_swap_158`, `real_158`, `midpoint_psd_158`

## Source correspondence

* `main.tex`:
  - Section `\label{sec:known}` (`The applicability boundary of the Jedwab--Pender second family`
    and `An explicit pair whose displayed orientation is not reversible`) and Appendix
    `\label{app:known}` (`Literal words at lengths 34, 74, 82, 122, and 158`):
    - Length `34` pair `(A_34, B_34)`: `isQuaternaryLegendrePair_34`, `sums_34`, `real_34`,
      `midpoint_psd_34`, `not_even_34`.
    - Length `74` pair `(U_74, V_74)`: `isQuaternaryLegendrePair_74`, `sums_74`,
      `normalized_swap_74`, `real_74`, `midpoint_psd_74`, `reversible_74`.
    - Length `82` pair `(U_82, V_82)`: `isQuaternaryLegendrePair_82`, `sums_82`,
      `normalized_swap_82`, `real_82`, `midpoint_psd_82`, `reversible_82`.
    - Length `122` pair `(U_122, V_122)`: `isQuaternaryLegendrePair_122`, `sums_122`,
      `normalized_swap_122`, `real_122`, `midpoint_psd_122`.
    - Length `158` pair `(U_158, V_158)`: `isQuaternaryLegendrePair_158`, `sums_158`,
      `normalized_swap_158`, `real_158`, `midpoint_psd_158`.
  - Section `\label{sec:structure}` (reversibility classification at lengths `74` and `82`):
    `reversible_74`, `reversible_82`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_04589

open scoped BigOperators Finset ZMod

section Helpers

private lemma zipDiffPack_nil_left (l : List ℕ) : zipDiffPack [] l = 0 := rfl

private lemma zipDiffPack_nil_right (l : List ℕ) : zipDiffPack l [] = 0 := by
  cases l <;> rfl

private lemma zipDiffPack_cons_cons (x y : ℕ) (xs ys : List ℕ) :
    zipDiffPack (x :: xs) (y :: ys) = diffPack x y + zipDiffPack xs ys := rfl

private def zipDiffPackPrefix : ℕ → List ℕ → List ℕ → ℕ
  | 0, _, _ => 0
  | _ + 1, [], _ => 0
  | _ + 1, _, [] => 0
  | n + 1, x :: xs, y :: ys => diffPack x y + zipDiffPackPrefix n xs ys

private lemma zipDiffPack_eq_prefix_add_drop :
    ∀ (n : ℕ) (l₁ l₂ : List ℕ),
      zipDiffPack l₁ l₂ = zipDiffPackPrefix n l₁ l₂ + zipDiffPack (l₁.drop n) (l₂.drop n)
  | 0, _, _ => by simp [zipDiffPackPrefix]
  | _ + 1, [], _ => by simp [zipDiffPackPrefix, zipDiffPack_nil_left]
  | _ + 1, _ :: _, [] => by simp [zipDiffPackPrefix, zipDiffPack_nil_right]
  | n + 1, x :: xs, y :: ys => by
    simp only [zipDiffPack_cons_cons, zipDiffPackPrefix, List.drop_succ_cons]
    rw [zipDiffPack_eq_prefix_add_drop n xs ys, Nat.add_assoc]

private lemma zipDiffPack_eq_zero_of_length_le_drop {n : ℕ} {l₁ l₂ : List ℕ}
    (h : l₁.length ≤ n ∨ l₂.length ≤ n) :
    zipDiffPack (l₁.drop n) (l₂.drop n) = 0 := by
  rcases h with h1 | h2
  · rw [List.drop_eq_nil_of_le h1, zipDiffPack_nil_left]
  · rw [List.drop_eq_nil_of_le h2, zipDiffPack_nil_right]

private def zipDiffPack160 (l₁ l₂ : List ℕ) : ℕ :=
  zipDiffPackPrefix 32 l₁ l₂ +
    zipDiffPackPrefix 32 (l₁.drop 32) (l₂.drop 32) +
    zipDiffPackPrefix 32 (l₁.drop 64) (l₂.drop 64) +
    zipDiffPackPrefix 32 (l₁.drop 96) (l₂.drop 96) +
    zipDiffPackPrefix 32 (l₁.drop 128) (l₂.drop 128)

private lemma digitTree_toList_node (l r : DigitTree) :
    (DigitTree.node l r).toList = l.toList ++ r.toList := rfl

private lemma digitTree_length_node (l r : DigitTree) :
    (DigitTree.node l r).length = l.length + r.length := rfl

private lemma digitTree_toList_length (t : DigitTree) : t.toList.length = t.length := by
  induction t with
  | leaf _ => rfl
  | node _ _ ihl ihr =>
    rw [digitTree_toList_node, digitTree_length_node, List.length_append, ihl, ihr]

private lemma zipDiffPack_eq_160 {l₁ l₂ : List ℕ} (h : l₁.length ≤ 160 ∨ l₂.length ≤ 160) :
    zipDiffPack l₁ l₂ = zipDiffPack160 l₁ l₂ := by
  have h1 := zipDiffPack_eq_prefix_add_drop 32 l₁ l₂
  have h2 := zipDiffPack_eq_prefix_add_drop 32 (l₁.drop 32) (l₂.drop 32)
  have h3 := zipDiffPack_eq_prefix_add_drop 32 (l₁.drop 64) (l₂.drop 64)
  have h4 := zipDiffPack_eq_prefix_add_drop 32 (l₁.drop 96) (l₂.drop 96)
  have h5 := zipDiffPack_eq_prefix_add_drop 32 (l₁.drop 128) (l₂.drop 128)
  simp only [List.drop_drop, show 32 + 32 = 64 from rfl, show 32 + 64 = 96 from rfl,
    show 32 + 96 = 128 from rfl, show 32 + 128 = 160 from rfl] at h2 h3 h4 h5
  have h0 : zipDiffPack (l₁.drop 160) (l₂.drop 160) = 0 :=
    zipDiffPack_eq_zero_of_length_le_drop h
  rw [h1, h2, h3, h4, h5, h0]
  simp only [zipDiffPack160]
  omega

private def checkShiftPair160 (k ℓ : ℕ) (da db : List ℕ) : Bool :=
  let acc :=
    zipDiffPack160 da (da.drop k) + zipDiffPack160 (da.drop (ℓ - k)) da +
      zipDiffPack160 db (db.drop k) + zipDiffPack160 (db.drop (ℓ - k)) db
  let c0 := acc % 1024
  let c1 := (acc / 1024) % 1024
  let c2 := (acc / 1048576) % 1024
  let c3 := acc / 1073741824
  (c0 + 2 == c2) && (c1 == c3)

private lemma checkShiftPair_congr (k ℓ : ℕ) (da db : List ℕ) (z1 z2 z3 z4 : ℕ)
    (h1 : zipDiffPack da (da.drop k) = z1)
    (h2 : zipDiffPack (da.drop (ℓ - k)) da = z2)
    (h3 : zipDiffPack db (db.drop k) = z3)
    (h4 : zipDiffPack (db.drop (ℓ - k)) db = z4) :
    checkShiftPair k ℓ da db =
      (let acc := z1 + z2 + z3 + z4
       let c0 := acc % 1024
       let c1 := (acc / 1024) % 1024
       let c2 := (acc / 1048576) % 1024
       let c3 := acc / 1073741824
       (c0 + 2 == c2) && (c1 == c3)) := by
  subst h1 h2 h3 h4; rfl

private lemma checkShiftPair160_eq (k ℓ : ℕ) (da db : List ℕ)
    (hda : da.length ≤ 160) (hdb : db.length ≤ 160) :
    checkShiftPair160 k ℓ da db = checkShiftPair k ℓ da db := by
  symm
  exact checkShiftPair_congr k ℓ da db _ _ _ _
    (zipDiffPack_eq_160 (Or.inl hda)) (zipDiffPack_eq_160 (Or.inr hda))
    (zipDiffPack_eq_160 (Or.inl hdb)) (zipDiffPack_eq_160 (Or.inr hdb))

private def checkShiftsRange160 : ℕ → ℕ → ℕ → List ℕ → List ℕ → Bool
  | 0, _, _, _, _ => true
  | rem + 1, k, ℓ, da, db =>
    checkShiftPair160 k ℓ da db && checkShiftsRange160 rem (k + 1) ℓ da db

private lemma checkShiftsRange_zero (k ℓ : ℕ) (da db : List ℕ) :
    checkShiftsRange 0 k ℓ da db = true := rfl

private lemma checkShiftsRange_succ (rem k ℓ : ℕ) (da db : List ℕ) :
    checkShiftsRange (rem + 1) k ℓ da db =
      (checkShiftPair k ℓ da db && checkShiftsRange rem (k + 1) ℓ da db) := rfl

private lemma checkShiftsRange160_eq (rem : ℕ) :
    ∀ k ℓ da db, da.length ≤ 160 → db.length ≤ 160 →
      checkShiftsRange160 rem k ℓ da db = checkShiftsRange rem k ℓ da db := by
  induction rem with
  | zero =>
    intro k ℓ da db _ _
    exact (checkShiftsRange_zero k ℓ da db).symm
  | succ rem ih =>
    intro k ℓ da db hda hdb
    rw [checkShiftsRange_succ, checkShiftsRange160,
      checkShiftPair160_eq k ℓ da db hda hdb, ih (k + 1) ℓ da db hda hdb]

end Helpers

/-! ### Length 34 Pair `(A_34, B_34)` -/

section Length34

private def stA34 : StringTree :=
  .node
    (.node (.leaf "2202202000") (.leaf "0220202222"))
    (.node (.leaf "0200022020") (.leaf "0020"))

private def stB34 : StringTree :=
  .node
    (.node (.leaf "1133303133") (.leaf "1123111011"))
    (.node (.leaf "1321133130") (.leaf "3331"))

/-- Explicit real first sequence `A_34` of length `34`. -/
def seqA34 : ZMod 34 → GaussianInt := seqOfDigits 34 stA34.toString

/-- Explicit quaternary second sequence `B_34` of length `34`. -/
def seqB34 : ZMod 34 → GaussianInt := seqOfDigits 34 stB34.toString

/-- `(seqA34, seqB34)` is a quaternary Legendre pair of length `34`. -/
theorem isQuaternaryLegendrePair_34 : ZMod.IsQuaternaryLegendrePair seqA34 seqB34 := by
  have h1 : checkShiftsRange 17 1 34 stA34.toDigitTree.toList stB34.toDigitTree.toList = true := by
    rfl
  exact isQuaternaryLegendrePair_of_stringTree (ℓ := 34) (by decide) (by decide)
    stA34 stB34 rfl rfl rfl rfl h1

/-- Total sums of `seqA34` and `seqB34`: `∑ j, seqA34 j = 0` and `∑ j, seqB34 j = 1 + i`. -/
theorem sums_34 :
    (∑ j : ZMod 34, seqA34 j) = 0 ∧ (∑ j : ZMod 34, seqB34 j) = ⟨1, 1⟩ :=
  ⟨sum_seqOfDigits_of_stringTree stA34 rfl, sum_seqOfDigits_of_stringTree stB34 rfl⟩

/-- Every entry of `seqA34` is real (`1` or `-1`). -/
theorem real_34 : ∀ j : ZMod 34, seqA34 j = 1 ∨ seqA34 j = -1 :=
  seqOfDigits_real_of_stringTree stA34 rfl rfl

/-- Midpoint power spectral densities of `(seqA34, seqB34)` at frequency `17`: `(36, 34)`. -/
theorem midpoint_psd_34 :
    ZMod.powerSpectralDensity (fun j ↦ (seqA34 j : ℂ)) (17 : ZMod 34) = 36 ∧
      ZMod.powerSpectralDensity (fun j ↦ (seqB34 j : ℂ)) (17 : ZMod 34) = 34 := by
  have hEA : ZMod.evenIndexSum 17 seqA34 = ⟨-3, 0⟩ :=
    (evenIndexSum_seqOfDigits_of_stringTree (m := 17) stA34 rfl).trans rfl
  have hEB : ZMod.evenIndexSum 17 seqB34 = ⟨-2, -1⟩ :=
    (evenIndexSum_seqOfDigits_of_stringTree (m := 17) stB34 rfl).trans rfl
  have hA : ZMod.powerSpectralDensity (fun j ↦ (seqA34 j : ℂ)) (17 : ZMod 34) =
      ((4 * ((ZMod.evenIndexSum 17 seqA34).re ^ 2 +
        (ZMod.evenIndexSum 17 seqA34).im ^ 2) : ℤ) : ℝ) := by
    simpa only [Nat.cast_ofNat] using
      ZMod.powerSpectralDensity_midpoint_of_sum_eq_zero (m := 17) sums_34.1
  have hB : ZMod.powerSpectralDensity (fun j ↦ (seqB34 j : ℂ)) (17 : ZMod 34) =
      (((2 * (ZMod.evenIndexSum 17 seqB34).re - 1) ^ 2 +
        (2 * (ZMod.evenIndexSum 17 seqB34).im - 1) ^ 2 : ℤ) : ℝ) := by
    simpa only [Nat.cast_ofNat] using
      ZMod.powerSpectralDensity_midpoint_of_sum_eq_one_add_I (m := 17) sums_34.2
  refine ⟨?_, ?_⟩
  · rw [hA, hEA]; norm_num
  · rw [hB, hEB]; norm_num

/-- The displayed orientation `seqA34` is not reflection-symmetric, nor is either of its
inverse Gray rows `grayRowPos seqA34` or `grayRowNeg seqA34`. -/
theorem not_even_34 :
    ¬ Function.Even seqA34 ∧
      ¬ Function.Even (ZMod.grayRowPos seqA34) ∧
      ¬ Function.Even (ZMod.grayRowNeg seqA34) := by
  have hpos_eq_neg : ZMod.grayRowPos seqA34 = ZMod.grayRowNeg seqA34 := by
    funext j
    rw [ZMod.grayRowPos_apply, ZMod.grayRowNeg_apply]
    rcases real_34 j with hj | hj <;> rw [hj] <;> decide
  have hnot : ¬ (Function.Even (ZMod.grayRowPos seqA34) ∧
      Function.Even (ZMod.grayRowNeg seqA34)) :=
    not_even_grayRows_of_stringTree stA34 rfl rfl rfl
  have hnpos : ¬ Function.Even (ZMod.grayRowPos seqA34) := fun h ↦
    hnot ⟨h, hpos_eq_neg ▸ h⟩
  have hnneg : ¬ Function.Even (ZMod.grayRowNeg seqA34) := fun h ↦
    hnot ⟨hpos_eq_neg.symm ▸ h, h⟩
  exact ⟨fun h ↦ hnpos (ZMod.even_grayRowPos h), hnpos, hnneg⟩

end Length34

/-! ### Length 74 Pair `(U_74, V_74)` -/

section Length74

private def stU74 : StringTree :=
  .node
    (.node
      (.node (.leaf "0002030113") (.leaf "2003232231"))
      (.node (.leaf "0010122013") (.leaf "3212022122")))
    (.node
      (.node (.leaf "0212331022") (.leaf "1010013223"))
      (.node (.leaf "2300231103") (.leaf "0200")))

private def stV74 : StringTree :=
  .node
    (.node
      (.node (.leaf "0020022020") (.leaf "0002220222"))
      (.node (.leaf "2022200002") (.leaf "0220020202")))
    (.node
      (.node (.leaf "0022020000") (.leaf "2220222202"))
      (.node (.leaf "2200002022") (.leaf "0020")))

/-- Explicit quaternary first sequence `U_74` of length `74`. -/
def seqU74 : ZMod 74 → GaussianInt := seqOfDigits 74 stU74.toString

/-- Explicit real second sequence `V_74` of length `74`. -/
def seqV74 : ZMod 74 → GaussianInt := seqOfDigits 74 stV74.toString

/-- `(seqU74, seqV74)` is a quaternary Legendre pair of length `74`. -/
theorem isQuaternaryLegendrePair_74 : ZMod.IsQuaternaryLegendrePair seqU74 seqV74 := by
  have h1 : checkShiftsRange 19 1 74 stU74.toDigitTree.toList stV74.toDigitTree.toList = true := by
    rfl
  have h2 : checkShiftsRange 18 20 74 stU74.toDigitTree.toList stV74.toDigitTree.toList = true := by
    rfl
  have hall : checkShiftsRange 37 1 74
      stU74.toDigitTree.toList stV74.toDigitTree.toList = true :=
    checkShiftsRange_add 19 18 1 74 stU74.toDigitTree.toList stV74.toDigitTree.toList h1 h2
  exact isQuaternaryLegendrePair_of_stringTree (ℓ := 74) (by decide) (by decide)
    stU74 stV74 rfl rfl rfl rfl hall

/-- Total sums of `seqU74` and `seqV74`: `∑ j, seqU74 j = 1 + i` and `∑ j, seqV74 j = 0`. -/
theorem sums_74 :
    (∑ j : ZMod 74, seqU74 j) = ⟨1, 1⟩ ∧ (∑ j : ZMod 74, seqV74 j) = 0 :=
  ⟨sum_seqOfDigits_of_stringTree stU74 rfl, sum_seqOfDigits_of_stringTree stV74 rfl⟩

/-- Swapping `(seqU74, seqV74)` yields the normalized quaternary Legendre pair `(seqV74, seqU74)`.
-/
theorem normalized_swap_74 :
    ZMod.QLPEquiv (seqU74, seqV74) (seqV74, seqU74) ∧
      ZMod.IsQuaternaryLegendrePair seqV74 seqU74 ∧
      (∑ j : ZMod 74, seqV74 j) = 0 ∧ (∑ j : ZMod 74, seqU74 j) = ⟨1, 1⟩ :=
  ⟨ZMod.QLPEquiv.swap seqU74 seqV74, isQuaternaryLegendrePair_74.swap, sums_74.2, sums_74.1⟩

/-- Every entry of `seqV74` is real (`1` or `-1`). -/
theorem real_74 : ∀ j : ZMod 74, seqV74 j = 1 ∨ seqV74 j = -1 :=
  seqOfDigits_real_of_stringTree stV74 rfl rfl

/-- Midpoint power spectral densities of `(seqU74, seqV74)` at frequency `37`: `(146, 4)`. -/
theorem midpoint_psd_74 :
    ZMod.powerSpectralDensity (fun j ↦ (seqU74 j : ℂ)) (37 : ZMod 74) = 146 ∧
      ZMod.powerSpectralDensity (fun j ↦ (seqV74 j : ℂ)) (37 : ZMod 74) = 4 := by
  have hEU : ZMod.evenIndexSum 37 seqU74 = ⟨3, 6⟩ :=
    (evenIndexSum_seqOfDigits_of_stringTree (m := 37) stU74 rfl).trans rfl
  have hEV : ZMod.evenIndexSum 37 seqV74 = ⟨1, 0⟩ :=
    (evenIndexSum_seqOfDigits_of_stringTree (m := 37) stV74 rfl).trans rfl
  have hU : ZMod.powerSpectralDensity (fun j ↦ (seqU74 j : ℂ)) (37 : ZMod 74) =
      (((2 * (ZMod.evenIndexSum 37 seqU74).re - 1) ^ 2 +
        (2 * (ZMod.evenIndexSum 37 seqU74).im - 1) ^ 2 : ℤ) : ℝ) := by
    simpa only [Nat.cast_ofNat] using
      ZMod.powerSpectralDensity_midpoint_of_sum_eq_one_add_I (m := 37) sums_74.1
  have hV : ZMod.powerSpectralDensity (fun j ↦ (seqV74 j : ℂ)) (37 : ZMod 74) =
      ((4 * ((ZMod.evenIndexSum 37 seqV74).re ^ 2 +
        (ZMod.evenIndexSum 37 seqV74).im ^ 2) : ℤ) : ℝ) := by
    simpa only [Nat.cast_ofNat] using
      ZMod.powerSpectralDensity_midpoint_of_sum_eq_zero (m := 37) sums_74.2
  refine ⟨?_, ?_⟩
  · rw [hU, hEU]; norm_num
  · rw [hV, hEV]; norm_num

/-- All four inverse Gray rows of `(seqU74, seqV74)` are reflection-symmetric (`Function.Even`).
-/
theorem reversible_74 :
    Function.Even (ZMod.grayRowPos seqU74) ∧
      Function.Even (ZMod.grayRowNeg seqU74) ∧
      Function.Even (ZMod.grayRowPos seqV74) ∧
      Function.Even (ZMod.grayRowNeg seqV74) := by
  have hU := even_grayRows_of_stringTree (ℓ := 74) stU74 rfl rfl rfl
  have hV := even_grayRows_of_stringTree (ℓ := 74) stV74 rfl rfl rfl
  exact ⟨hU.1, hU.2, hV.1, hV.2⟩

end Length74

/-! ### Length 82 Pair `(U_82, V_82)` -/

section Length82

private def stU82 : StringTree :=
  .node
    (.node
      (.node (.leaf "0201133332") (.leaf "3221302203"))
      (.node (.leaf "2012002130") (.leaf "0101111332")))
    (.node
      (.node (.leaf "0102331111") (.leaf "0100312002"))
      (.node (.leaf "1023022031") (.node (.leaf "2232333311") (.leaf "02"))))

private def stV82 : StringTree :=
  .node
    (.node
      (.node (.leaf "0002002200") (.leaf "0222220202"))
      (.node (.leaf "0020202222") (.leaf "2000220020")))
    (.node
      (.node (.leaf "0200200220") (.leaf "0022222020"))
      (.node (.leaf "2002020222") (.node (.leaf "2200022002") (.leaf "00"))))

/-- Explicit quaternary first sequence `U_82` of length `82`. -/
def seqU82 : ZMod 82 → GaussianInt := seqOfDigits 82 stU82.toString

/-- Explicit real second sequence `V_82` of length `82`. -/
def seqV82 : ZMod 82 → GaussianInt := seqOfDigits 82 stV82.toString

/-- `(seqU82, seqV82)` is a quaternary Legendre pair of length `82`. -/
theorem isQuaternaryLegendrePair_82 : ZMod.IsQuaternaryLegendrePair seqU82 seqV82 := by
  have h1 : checkShiftsRange 14 1 82 stU82.toDigitTree.toList stV82.toDigitTree.toList = true := by
    rfl
  have h2 : checkShiftsRange 14 15 82 stU82.toDigitTree.toList stV82.toDigitTree.toList = true := by
    rfl
  have h3 : checkShiftsRange 13 29 82 stU82.toDigitTree.toList stV82.toDigitTree.toList = true := by
    rfl
  have h23 : checkShiftsRange 27 15 82
      stU82.toDigitTree.toList stV82.toDigitTree.toList = true :=
    checkShiftsRange_add 14 13 15 82 stU82.toDigitTree.toList stV82.toDigitTree.toList h2 h3
  have hall : checkShiftsRange 41 1 82
      stU82.toDigitTree.toList stV82.toDigitTree.toList = true :=
    checkShiftsRange_add 14 27 1 82 stU82.toDigitTree.toList stV82.toDigitTree.toList h1 h23
  exact isQuaternaryLegendrePair_of_stringTree (ℓ := 82) (by decide) (by decide)
    stU82 stV82 rfl rfl rfl rfl hall

/-- Total sums of `seqU82` and `seqV82`: `∑ j, seqU82 j = 1 + i` and `∑ j, seqV82 j = 0`. -/
theorem sums_82 :
    (∑ j : ZMod 82, seqU82 j) = ⟨1, 1⟩ ∧ (∑ j : ZMod 82, seqV82 j) = 0 :=
  ⟨sum_seqOfDigits_of_stringTree stU82 rfl, sum_seqOfDigits_of_stringTree stV82 rfl⟩

/-- Swapping `(seqU82, seqV82)` yields the normalized quaternary Legendre pair `(seqV82, seqU82)`.
-/
theorem normalized_swap_82 :
    ZMod.QLPEquiv (seqU82, seqV82) (seqV82, seqU82) ∧
      ZMod.IsQuaternaryLegendrePair seqV82 seqU82 ∧
      (∑ j : ZMod 82, seqV82 j) = 0 ∧ (∑ j : ZMod 82, seqU82 j) = ⟨1, 1⟩ :=
  ⟨ZMod.QLPEquiv.swap seqU82 seqV82, isQuaternaryLegendrePair_82.swap, sums_82.2, sums_82.1⟩

/-- Every entry of `seqV82` is real (`1` or `-1`). -/
theorem real_82 : ∀ j : ZMod 82, seqV82 j = 1 ∨ seqV82 j = -1 :=
  seqOfDigits_real_of_stringTree stV82 rfl rfl

/-- Midpoint power spectral densities of `(seqU82, seqV82)` at frequency `41`: `(162, 4)`. -/
theorem midpoint_psd_82 :
    ZMod.powerSpectralDensity (fun j ↦ (seqU82 j : ℂ)) (41 : ZMod 82) = 162 ∧
      ZMod.powerSpectralDensity (fun j ↦ (seqV82 j : ℂ)) (41 : ZMod 82) = 4 := by
  have hEU : ZMod.evenIndexSum 41 seqU82 = ⟨5, -4⟩ :=
    (evenIndexSum_seqOfDigits_of_stringTree (m := 41) stU82 rfl).trans rfl
  have hEV : ZMod.evenIndexSum 41 seqV82 = ⟨1, 0⟩ :=
    (evenIndexSum_seqOfDigits_of_stringTree (m := 41) stV82 rfl).trans rfl
  have hU : ZMod.powerSpectralDensity (fun j ↦ (seqU82 j : ℂ)) (41 : ZMod 82) =
      (((2 * (ZMod.evenIndexSum 41 seqU82).re - 1) ^ 2 +
        (2 * (ZMod.evenIndexSum 41 seqU82).im - 1) ^ 2 : ℤ) : ℝ) := by
    simpa only [Nat.cast_ofNat] using
      ZMod.powerSpectralDensity_midpoint_of_sum_eq_one_add_I (m := 41) sums_82.1
  have hV : ZMod.powerSpectralDensity (fun j ↦ (seqV82 j : ℂ)) (41 : ZMod 82) =
      ((4 * ((ZMod.evenIndexSum 41 seqV82).re ^ 2 +
        (ZMod.evenIndexSum 41 seqV82).im ^ 2) : ℤ) : ℝ) := by
    simpa only [Nat.cast_ofNat] using
      ZMod.powerSpectralDensity_midpoint_of_sum_eq_zero (m := 41) sums_82.2
  refine ⟨?_, ?_⟩
  · rw [hU, hEU]; norm_num
  · rw [hV, hEV]; norm_num

/-- All four inverse Gray rows of `(seqU82, seqV82)` are reflection-symmetric (`Function.Even`).
-/
theorem reversible_82 :
    Function.Even (ZMod.grayRowPos seqU82) ∧
      Function.Even (ZMod.grayRowNeg seqU82) ∧
      Function.Even (ZMod.grayRowPos seqV82) ∧
      Function.Even (ZMod.grayRowNeg seqV82) := by
  have hU := even_grayRows_of_stringTree (ℓ := 82) stU82 rfl rfl rfl
  have hV := even_grayRows_of_stringTree (ℓ := 82) stV82 rfl rfl rfl
  exact ⟨hU.1, hU.2, hV.1, hV.2⟩

end Length82

/-! ### Length 122 Pair `(U_122, V_122)` -/

section Length122

private def stU122 : StringTree :=
  .node
    (.node
      (.node (.leaf "0332201213") (.leaf "0031133323"))
      (.node (.leaf "0200332030") (.node (.leaf "2021201122") (.leaf "0210111331"))))
    (.node
      (.node
        (.node (.leaf "2213032001") (.leaf "1111002303"))
        (.node (.leaf "1221331110") (.leaf "1202211021")))
      (.node
        (.node (.leaf "2020302330") (.leaf "0203233311"))
        (.node (.leaf "3003121022") (.leaf "33"))))

private def stV122 : StringTree :=
  .node
    (.node
      (.node (.leaf "0020002220") (.leaf "2200000220"))
      (.node (.leaf "0202202022") (.node (.leaf "2222020220") (.leaf "2002200000"))))
    (.node
      (.node
        (.node (.leaf "2202220002") (.leaf "0202000222"))
        (.node (.leaf "0220000022") (.leaf "0020220202")))
      (.node
        (.node (.leaf "2222202022") (.leaf "0200220000"))
        (.node (.leaf "0220222000") (.leaf "20"))))

/-- Explicit quaternary first sequence `U_122` of length `122`. -/
def seqU122 : ZMod 122 → GaussianInt := seqOfDigits 122 stU122.toString

/-- Explicit real second sequence `V_122` of length `122`. -/
def seqV122 : ZMod 122 → GaussianInt := seqOfDigits 122 stV122.toString

/-- `(seqU122, seqV122)` is a quaternary Legendre pair of length `122`. -/
theorem isQuaternaryLegendrePair_122 : ZMod.IsQuaternaryLegendrePair seqU122 seqV122 := by
  have hlenU : stU122.toDigitTree.toList.length ≤ 160 := by
    rw [digitTree_toList_length, show stU122.toDigitTree.length = 122 from rfl]; omega
  have hlenV : stV122.toDigitTree.toList.length ≤ 160 := by
    rw [digitTree_toList_length, show stV122.toDigitTree.length = 122 from rfl]; omega
  have h1 : checkShiftsRange 15 1 122
      stU122.toDigitTree.toList stV122.toDigitTree.toList = true :=
    (checkShiftsRange160_eq 15 1 122 _ _ hlenU hlenV).symm.trans (by rfl)
  have h2 : checkShiftsRange 15 16 122
      stU122.toDigitTree.toList stV122.toDigitTree.toList = true :=
    (checkShiftsRange160_eq 15 16 122 _ _ hlenU hlenV).symm.trans (by rfl)
  have h3 : checkShiftsRange 15 31 122
      stU122.toDigitTree.toList stV122.toDigitTree.toList = true := by rfl
  have h4 : checkShiftsRange 16 46 122
      stU122.toDigitTree.toList stV122.toDigitTree.toList = true := by rfl
  have h34 : checkShiftsRange 31 31 122
      stU122.toDigitTree.toList stV122.toDigitTree.toList = true :=
    checkShiftsRange_add 15 16 31 122 stU122.toDigitTree.toList stV122.toDigitTree.toList h3 h4
  have h234 : checkShiftsRange 46 16 122
      stU122.toDigitTree.toList stV122.toDigitTree.toList = true :=
    checkShiftsRange_add 15 31 16 122 stU122.toDigitTree.toList stV122.toDigitTree.toList h2 h34
  have hall : checkShiftsRange 61 1 122
      stU122.toDigitTree.toList stV122.toDigitTree.toList = true :=
    checkShiftsRange_add 15 46 1 122 stU122.toDigitTree.toList stV122.toDigitTree.toList h1 h234
  exact isQuaternaryLegendrePair_of_stringTree (ℓ := 122) (by decide) (by decide)
    stU122 stV122 rfl rfl rfl rfl hall

/-- Total sums of `seqU122` and `seqV122`: `∑ j, seqU122 j = 1 + i` and `∑ j, seqV122 j = 0`.
-/
theorem sums_122 :
    (∑ j : ZMod 122, seqU122 j) = ⟨1, 1⟩ ∧ (∑ j : ZMod 122, seqV122 j) = 0 :=
  ⟨sum_seqOfDigits_of_stringTree stU122 rfl, sum_seqOfDigits_of_stringTree stV122 rfl⟩

/-- Swapping `(seqU122, seqV122)` yields the normalized quaternary Legendre pair
`(seqV122, seqU122)`. -/
theorem normalized_swap_122 :
    ZMod.QLPEquiv (seqU122, seqV122) (seqV122, seqU122) ∧
      ZMod.IsQuaternaryLegendrePair seqV122 seqU122 ∧
      (∑ j : ZMod 122, seqV122 j) = 0 ∧ (∑ j : ZMod 122, seqU122 j) = ⟨1, 1⟩ :=
  ⟨ZMod.QLPEquiv.swap seqU122 seqV122, isQuaternaryLegendrePair_122.swap, sums_122.2, sums_122.1⟩

/-- Every entry of `seqV122` is real (`1` or `-1`). -/
theorem real_122 : ∀ j : ZMod 122, seqV122 j = 1 ∨ seqV122 j = -1 :=
  seqOfDigits_real_of_stringTree stV122 rfl rfl

/-- Midpoint power spectral densities of `(seqU122, seqV122)` at frequency `61`: `(242, 4)`. -/
theorem midpoint_psd_122 :
    ZMod.powerSpectralDensity (fun j ↦ (seqU122 j : ℂ)) (61 : ZMod 122) = 242 ∧
      ZMod.powerSpectralDensity (fun j ↦ (seqV122 j : ℂ)) (61 : ZMod 122) = 4 := by
  have hEU : ZMod.evenIndexSum 61 seqU122 = ⟨-5, 6⟩ :=
    (evenIndexSum_seqOfDigits_of_stringTree (m := 61) stU122 rfl).trans rfl
  have hEV : ZMod.evenIndexSum 61 seqV122 = ⟨1, 0⟩ :=
    (evenIndexSum_seqOfDigits_of_stringTree (m := 61) stV122 rfl).trans rfl
  have hU : ZMod.powerSpectralDensity (fun j ↦ (seqU122 j : ℂ)) (61 : ZMod 122) =
      (((2 * (ZMod.evenIndexSum 61 seqU122).re - 1) ^ 2 +
        (2 * (ZMod.evenIndexSum 61 seqU122).im - 1) ^ 2 : ℤ) : ℝ) := by
    simpa only [Nat.cast_ofNat] using
      ZMod.powerSpectralDensity_midpoint_of_sum_eq_one_add_I (m := 61) sums_122.1
  have hV : ZMod.powerSpectralDensity (fun j ↦ (seqV122 j : ℂ)) (61 : ZMod 122) =
      ((4 * ((ZMod.evenIndexSum 61 seqV122).re ^ 2 +
        (ZMod.evenIndexSum 61 seqV122).im ^ 2) : ℤ) : ℝ) := by
    simpa only [Nat.cast_ofNat] using
      ZMod.powerSpectralDensity_midpoint_of_sum_eq_zero (m := 61) sums_122.2
  refine ⟨?_, ?_⟩
  · rw [hU, hEU]; norm_num
  · rw [hV, hEV]; norm_num

end Length122

/-! ### Length 158 Pair `(U_158, V_158)` -/

section Length158

private def stU158 : StringTree :=
  .node
    (.node
      (.node
        (.node (.leaf "0113001330") (.leaf "3101020022"))
        (.node (.leaf "0213210033") (.leaf "3032223030")))
      (.node
        (.node (.leaf "2121000121") (.leaf "1122301302"))
        (.node (.leaf "0022023231") (.leaf "2113221331"))))
    (.node
      (.node
        (.node (.leaf "3312231121") (.leaf "3232022002"))
        (.node (.leaf "0310322111") (.leaf "2100012120")))
      (.node
        (.node (.leaf "3032223033") (.leaf "3001231202"))
        (.node (.leaf "2002010130") (.leaf "33100311"))))

private def stV158 : StringTree :=
  .node
    (.node
      (.node
        (.node (.leaf "0002002200") (.leaf "0020220200"))
        (.node (.leaf "0000200222") (.leaf "2002220202")))
      (.node
        (.node (.leaf "0202000220") (.leaf "0002202222"))
        (.node (.leaf "2202002022") (.leaf "2200220222"))))
    (.node
      (.node
        (.node (.leaf "0020022000") (.leaf "0202202000"))
        (.node (.leaf "0002002222") (.leaf "0022202020")))
      (.node
        (.node (.leaf "2020002200") (.leaf "0022022222"))
        (.node (.leaf "2020020222") (.leaf "20022022"))))

/-- Explicit quaternary first sequence `U_158` of length `158`. -/
def seqU158 : ZMod 158 → GaussianInt := seqOfDigits 158 stU158.toString

/-- Explicit real second sequence `V_158` of length `158`. -/
def seqV158 : ZMod 158 → GaussianInt := seqOfDigits 158 stV158.toString

/-- `(seqU158, seqV158)` is a quaternary Legendre pair of length `158`. -/
theorem isQuaternaryLegendrePair_158 : ZMod.IsQuaternaryLegendrePair seqU158 seqV158 := by
  have hlenU : stU158.toDigitTree.toList.length ≤ 160 := by
    rw [digitTree_toList_length, show stU158.toDigitTree.length = 158 from rfl]; omega
  have hlenV : stV158.toDigitTree.toList.length ≤ 160 := by
    rw [digitTree_toList_length, show stV158.toDigitTree.length = 158 from rfl]; omega
  have h1 : checkShiftsRange 16 1 158
      stU158.toDigitTree.toList stV158.toDigitTree.toList = true :=
    (checkShiftsRange160_eq 16 1 158 _ _ hlenU hlenV).symm.trans (by rfl)
  have h2 : checkShiftsRange 16 17 158
      stU158.toDigitTree.toList stV158.toDigitTree.toList = true :=
    (checkShiftsRange160_eq 16 17 158 _ _ hlenU hlenV).symm.trans (by rfl)
  have h3 : checkShiftsRange 16 33 158
      stU158.toDigitTree.toList stV158.toDigitTree.toList = true :=
    (checkShiftsRange160_eq 16 33 158 _ _ hlenU hlenV).symm.trans (by rfl)
  have h4 : checkShiftsRange 16 49 158
      stU158.toDigitTree.toList stV158.toDigitTree.toList = true :=
    (checkShiftsRange160_eq 16 49 158 _ _ hlenU hlenV).symm.trans (by rfl)
  have h5 : checkShiftsRange 15 65 158
      stU158.toDigitTree.toList stV158.toDigitTree.toList = true := by rfl
  have h45 : checkShiftsRange 31 49 158
      stU158.toDigitTree.toList stV158.toDigitTree.toList = true :=
    checkShiftsRange_add 16 15 49 158 stU158.toDigitTree.toList stV158.toDigitTree.toList h4 h5
  have h345 : checkShiftsRange 47 33 158
      stU158.toDigitTree.toList stV158.toDigitTree.toList = true :=
    checkShiftsRange_add 16 31 33 158 stU158.toDigitTree.toList stV158.toDigitTree.toList h3 h45
  have h2345 : checkShiftsRange 63 17 158
      stU158.toDigitTree.toList stV158.toDigitTree.toList = true :=
    checkShiftsRange_add 16 47 17 158 stU158.toDigitTree.toList stV158.toDigitTree.toList h2 h345
  have hall : checkShiftsRange 79 1 158
      stU158.toDigitTree.toList stV158.toDigitTree.toList = true :=
    checkShiftsRange_add 16 63 1 158 stU158.toDigitTree.toList stV158.toDigitTree.toList h1 h2345
  exact isQuaternaryLegendrePair_of_stringTree (ℓ := 158) (by decide) (by decide)
    stU158 stV158 rfl rfl rfl rfl hall

/-- Total sums of `seqU158` and `seqV158`: `∑ j, seqU158 j = 1 + i` and `∑ j, seqV158 j = 0`.
-/
theorem sums_158 :
    (∑ j : ZMod 158, seqU158 j) = ⟨1, 1⟩ ∧ (∑ j : ZMod 158, seqV158 j) = 0 :=
  ⟨sum_seqOfDigits_of_stringTree stU158 rfl, sum_seqOfDigits_of_stringTree stV158 rfl⟩

/-- Swapping `(seqU158, seqV158)` yields the normalized quaternary Legendre pair
`(seqV158, seqU158)`. -/
theorem normalized_swap_158 :
    ZMod.QLPEquiv (seqU158, seqV158) (seqV158, seqU158) ∧
      ZMod.IsQuaternaryLegendrePair seqV158 seqU158 ∧
      (∑ j : ZMod 158, seqV158 j) = 0 ∧ (∑ j : ZMod 158, seqU158 j) = ⟨1, 1⟩ :=
  ⟨ZMod.QLPEquiv.swap seqU158 seqV158, isQuaternaryLegendrePair_158.swap, sums_158.2, sums_158.1⟩

/-- Every entry of `seqV158` is real (`1` or `-1`). -/
theorem real_158 : ∀ j : ZMod 158, seqV158 j = 1 ∨ seqV158 j = -1 :=
  seqOfDigits_real_of_stringTree stV158 rfl rfl

/-- Midpoint power spectral densities of `(seqU158, seqV158)` at frequency `79`: `(314, 4)`. -/
theorem midpoint_psd_158 :
    ZMod.powerSpectralDensity (fun j ↦ (seqU158 j : ℂ)) (79 : ZMod 158) = 314 ∧
      ZMod.powerSpectralDensity (fun j ↦ (seqV158 j : ℂ)) (79 : ZMod 158) = 4 := by
  have hEU : ZMod.evenIndexSum 79 seqU158 = ⟨3, -8⟩ :=
    (evenIndexSum_seqOfDigits_of_stringTree (m := 79) stU158 rfl).trans rfl
  have hEV : ZMod.evenIndexSum 79 seqV158 = ⟨1, 0⟩ :=
    (evenIndexSum_seqOfDigits_of_stringTree (m := 79) stV158 rfl).trans rfl
  have hU : ZMod.powerSpectralDensity (fun j ↦ (seqU158 j : ℂ)) (79 : ZMod 158) =
      (((2 * (ZMod.evenIndexSum 79 seqU158).re - 1) ^ 2 +
        (2 * (ZMod.evenIndexSum 79 seqU158).im - 1) ^ 2 : ℤ) : ℝ) := by
    simpa only [Nat.cast_ofNat] using
      ZMod.powerSpectralDensity_midpoint_of_sum_eq_one_add_I (m := 79) sums_158.1
  have hV : ZMod.powerSpectralDensity (fun j ↦ (seqV158 j : ℂ)) (79 : ZMod 158) =
      ((4 * ((ZMod.evenIndexSum 79 seqV158).re ^ 2 +
        (ZMod.evenIndexSum 79 seqV158).im ^ 2) : ℤ) : ℝ) := by
    simpa only [Nat.cast_ofNat] using
      ZMod.powerSpectralDensity_midpoint_of_sum_eq_zero (m := 79) sums_158.2
  refine ⟨?_, ?_⟩
  · rw [hU, hEU]; norm_num
  · rw [hV, hEV]; norm_num

end Length158

end Papers.arxiv_2609_04589
