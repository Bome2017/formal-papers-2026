module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Roldan, "Graph Energy Maximisation
   for Integral Circulant Graphs of Order $n = p^2q^3$", arXiv:2604.09491,
   https://arxiv.org/abs/2604.09491. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_09491.UniversalityPoly

/-!
# Cone 1 (`p = 3 + u, q = 5 + u + v`) Universality Certificate

Precomputed 12-cell spectral polynomials and kernel-checked binary-tree certificate for
Cone 1 (`p = 3 + u, q = 5 + u + v`), establishing strict dominance of `dStar` over all `2046`
nonempty proper-divisor subsets `S ≠ dStarExpPairs`.

## Main declarations

* `Papers.arxiv_2604_09491.cone1Item`, `Papers.arxiv_2604_09491.cone1Item_eq`:
  indexed 12-cell spectral polynomials matching `itemCell true`.
* `Papers.arxiv_2604_09491.checkTreeAcc_cone1`:
  complete `2048`-mask binary-tree strict-dominance certificate.

## Source correspondence

`icg_p2q3_arxiv__1_.tex` (`arXiv:2604.09491`):
* Binary-tree verification of `\label{conj:universal}` on Cone 1 (`p = 3 + u, q = 5 + u + v`).

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2604_09491

/-- Indexed 12-cell spectral polynomial on Cone 1 (`p = 3 + u, q = 5 + u + v`). -/
def cone1Item : ℕ → CellSums
  | 0 =>
    ⟨.zero,
     .zero,
     .zero,
     .zero,
     .zero,
     .zero,
     ⟨600, 890, 509, 141, 19, 1, 390, 493, 223, 43, 3, 84, 88, 29, 3, 6, 5, 1⟩,
     ⟨-600, -890, -509, -141, -19, -1, -390, -493, -223, -43, -3, -84, -88, -29, -3, -6, -5, -1⟩,
     .zero,
     .zero,
     ⟨-600, -890, -509, -141, -19, -1, -390, -493, -223, -43, -3, -84, -88, -29, -3, -6, -5, -1⟩,
     ⟨600, 890, 509, 141, 19, 1, 390, 493, 223, 43, 3, 84, 88, 29, 3, 6, 5, 1⟩⟩
  | 1 =>
    ⟨.zero,
     .zero,
     .zero,
     .zero,
     .zero,
     ⟨600, 890, 509, 141, 19, 1, 390, 493, 223, 43, 3, 84, 88, 29, 3, 6, 5, 1⟩,
     ⟨-480, -736, -438, -127, -18, -1, -336, -436, -204, -41, -3, -78, -83, -28, -3, -6, -5, -1⟩,
     ⟨-120, -154, -71, -14, -1, 0, -54, -57, -19, -2, 0, -6, -5, -1, 0, 0, 0, 0⟩,
     .zero,
     ⟨-600, -890, -509, -141, -19, -1, -390, -493, -223, -43, -3, -84, -88, -29, -3, -6, -5, -1⟩,
     ⟨480, 736, 438, 127, 18, 1, 336, 436, 204, 41, 3, 78, 83, 28, 3, 6, 5, 1⟩,
     ⟨120, 154, 71, 14, 1, 0, 54, 57, 19, 2, 0, 6, 5, 1, 0, 0, 0, 0⟩⟩
  | 2 =>
    ⟨.zero,
     .zero,
     .zero,
     .zero,
     ⟨600, 890, 509, 141, 19, 1, 390, 493, 223, 43, 3, 84, 88, 29, 3, 6, 5, 1⟩,
     ⟨-480, -736, -438, -127, -18, -1, -336, -436, -204, -41, -3, -78, -83, -28, -3, -6, -5, -1⟩,
     ⟨-96, -128, -62, -13, -1, 0, -48, -52, -18, -2, 0, -6, -5, -1, 0, 0, 0, 0⟩,
     ⟨-24, -26, -9, -1, 0, 0, -6, -5, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩,
     ⟨-600, -890, -509, -141, -19, -1, -390, -493, -223, -43, -3, -84, -88, -29, -3, -6, -5, -1⟩,
     ⟨480, 736, 438, 127, 18, 1, 336, 436, 204, 41, 3, 78, 83, 28, 3, 6, 5, 1⟩,
     ⟨96, 128, 62, 13, 1, 0, 48, 52, 18, 2, 0, 6, 5, 1, 0, 0, 0, 0⟩,
     ⟨24, 26, 9, 1, 0, 0, 6, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
  | 3 =>
    ⟨.zero,
     .zero,
     .zero,
     .zero,
     ⟨-600, -890, -509, -141, -19, -1, -390, -493, -223, -43, -3, -84, -88, -29, -3, -6, -5, -1⟩,
     ⟨-120, -154, -71, -14, -1, 0, -54, -57, -19, -2, 0, -6, -5, -1, 0, 0, 0, 0⟩,
     ⟨-24, -26, -9, -1, 0, 0, -6, -5, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩,
     ⟨-6, -5, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩,
     ⟨600, 890, 509, 141, 19, 1, 390, 493, 223, 43, 3, 84, 88, 29, 3, 6, 5, 1⟩,
     ⟨120, 154, 71, 14, 1, 0, 54, 57, 19, 2, 0, 6, 5, 1, 0, 0, 0, 0⟩,
     ⟨24, 26, 9, 1, 0, 0, 6, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩,
     ⟨6, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
  | 4 =>
    ⟨.zero,
     .zero,
     ⟨600, 890, 509, 141, 19, 1, 390, 493, 223, 43, 3, 84, 88, 29, 3, 6, 5, 1⟩,
     ⟨-600, -890, -509, -141, -19, -1, -390, -493, -223, -43, -3, -84, -88, -29, -3, -6, -5, -1⟩,
     .zero,
     .zero,
     ⟨-400, -660, -416, -125, -18, -1, -260, -372, -189, -40, -3, -56, -68, -26, -3, -4, -4, -1⟩,
     ⟨400, 660, 416, 125, 18, 1, 260, 372, 189, 40, 3, 56, 68, 26, 3, 4, 4, 1⟩,
     .zero,
     .zero,
     ⟨-200, -230, -93, -16, -1, 0, -130, -121, -34, -3, 0, -28, -20, -3, 0, -2, -1, 0⟩,
     ⟨200, 230, 93, 16, 1, 0, 130, 121, 34, 3, 0, 28, 20, 3, 0, 2, 1, 0⟩⟩
  | 5 =>
    ⟨.zero,
     ⟨600, 890, 509, 141, 19, 1, 390, 493, 223, 43, 3, 84, 88, 29, 3, 6, 5, 1⟩,
     ⟨-480, -736, -438, -127, -18, -1, -336, -436, -204, -41, -3, -78, -83, -28, -3, -6, -5, -1⟩,
     ⟨-120, -154, -71, -14, -1, 0, -54, -57, -19, -2, 0, -6, -5, -1, 0, 0, 0, 0⟩,
     .zero,
     ⟨-400, -660, -416, -125, -18, -1, -260, -372, -189, -40, -3, -56, -68, -26, -3, -4, -4, -1⟩,
     ⟨320, 544, 356, 112, 17, 1, 224, 328, 172, 38, 3, 52, 64, 25, 3, 4, 4, 1⟩,
     ⟨80, 116, 60, 13, 1, 0, 36, 44, 17, 2, 0, 4, 4, 1, 0, 0, 0, 0⟩,
     .zero,
     ⟨-200, -230, -93, -16, -1, 0, -130, -121, -34, -3, 0, -28, -20, -3, 0, -2, -1, 0⟩,
     ⟨160, 192, 82, 15, 1, 0, 112, 108, 32, 3, 0, 26, 19, 3, 0, 2, 1, 0⟩,
     ⟨40, 38, 11, 1, 0, 0, 18, 13, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0⟩⟩
  | 6 =>
    ⟨⟨600, 890, 509, 141, 19, 1, 390, 493, 223, 43, 3, 84, 88, 29, 3, 6, 5, 1⟩,
     ⟨-480, -736, -438, -127, -18, -1, -336, -436, -204, -41, -3, -78, -83, -28, -3, -6, -5, -1⟩,
     ⟨-96, -128, -62, -13, -1, 0, -48, -52, -18, -2, 0, -6, -5, -1, 0, 0, 0, 0⟩,
     ⟨-24, -26, -9, -1, 0, 0, -6, -5, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩,
     ⟨-400, -660, -416, -125, -18, -1, -260, -372, -189, -40, -3, -56, -68, -26, -3, -4, -4, -1⟩,
     ⟨320, 544, 356, 112, 17, 1, 224, 328, 172, 38, 3, 52, 64, 25, 3, 4, 4, 1⟩,
     ⟨64, 96, 52, 12, 1, 0, 32, 40, 16, 2, 0, 4, 4, 1, 0, 0, 0, 0⟩,
     ⟨16, 20, 8, 1, 0, 0, 4, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩,
     ⟨-200, -230, -93, -16, -1, 0, -130, -121, -34, -3, 0, -28, -20, -3, 0, -2, -1, 0⟩,
     ⟨160, 192, 82, 15, 1, 0, 112, 108, 32, 3, 0, 26, 19, 3, 0, 2, 1, 0⟩,
     ⟨32, 32, 10, 1, 0, 0, 16, 12, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0⟩,
     ⟨8, 6, 1, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
  | 7 =>
    ⟨⟨-600, -890, -509, -141, -19, -1, -390, -493, -223, -43, -3, -84, -88, -29, -3, -6, -5, -1⟩,
     ⟨-120, -154, -71, -14, -1, 0, -54, -57, -19, -2, 0, -6, -5, -1, 0, 0, 0, 0⟩,
     ⟨-24, -26, -9, -1, 0, 0, -6, -5, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩,
     ⟨-6, -5, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩,
     ⟨400, 660, 416, 125, 18, 1, 260, 372, 189, 40, 3, 56, 68, 26, 3, 4, 4, 1⟩,
     ⟨80, 116, 60, 13, 1, 0, 36, 44, 17, 2, 0, 4, 4, 1, 0, 0, 0, 0⟩,
     ⟨16, 20, 8, 1, 0, 0, 4, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩,
     ⟨4, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩,
     ⟨200, 230, 93, 16, 1, 0, 130, 121, 34, 3, 0, 28, 20, 3, 0, 2, 1, 0⟩,
     ⟨40, 38, 11, 1, 0, 0, 18, 13, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0⟩,
     ⟨8, 6, 1, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩,
     ⟨2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
  | 8 =>
    ⟨.zero,
     .zero,
     ⟨-600, -890, -509, -141, -19, -1, -390, -493, -223, -43, -3, -84, -88, -29, -3, -6, -5, -1⟩,
     ⟨600, 890, 509, 141, 19, 1, 390, 493, 223, 43, 3, 84, 88, 29, 3, 6, 5, 1⟩,
     .zero,
     .zero,
     ⟨-200, -230, -93, -16, -1, 0, -130, -121, -34, -3, 0, -28, -20, -3, 0, -2, -1, 0⟩,
     ⟨200, 230, 93, 16, 1, 0, 130, 121, 34, 3, 0, 28, 20, 3, 0, 2, 1, 0⟩,
     .zero,
     .zero,
     ⟨-100, -65, -14, -1, 0, 0, -65, -28, -3, 0, 0, -14, -3, 0, 0, -1, 0, 0⟩,
     ⟨100, 65, 14, 1, 0, 0, 65, 28, 3, 0, 0, 14, 3, 0, 0, 1, 0, 0⟩⟩
  | 9 =>
    ⟨.zero,
     ⟨-600, -890, -509, -141, -19, -1, -390, -493, -223, -43, -3, -84, -88, -29, -3, -6, -5, -1⟩,
     ⟨480, 736, 438, 127, 18, 1, 336, 436, 204, 41, 3, 78, 83, 28, 3, 6, 5, 1⟩,
     ⟨120, 154, 71, 14, 1, 0, 54, 57, 19, 2, 0, 6, 5, 1, 0, 0, 0, 0⟩,
     .zero,
     ⟨-200, -230, -93, -16, -1, 0, -130, -121, -34, -3, 0, -28, -20, -3, 0, -2, -1, 0⟩,
     ⟨160, 192, 82, 15, 1, 0, 112, 108, 32, 3, 0, 26, 19, 3, 0, 2, 1, 0⟩,
     ⟨40, 38, 11, 1, 0, 0, 18, 13, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0⟩,
     .zero,
     ⟨-100, -65, -14, -1, 0, 0, -65, -28, -3, 0, 0, -14, -3, 0, 0, -1, 0, 0⟩,
     ⟨80, 56, 13, 1, 0, 0, 56, 26, 3, 0, 0, 13, 3, 0, 0, 1, 0, 0⟩,
     ⟨20, 9, 1, 0, 0, 0, 9, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩⟩
  | _ =>
    ⟨⟨-600, -890, -509, -141, -19, -1, -390, -493, -223, -43, -3, -84, -88, -29, -3, -6, -5, -1⟩,
     ⟨480, 736, 438, 127, 18, 1, 336, 436, 204, 41, 3, 78, 83, 28, 3, 6, 5, 1⟩,
     ⟨96, 128, 62, 13, 1, 0, 48, 52, 18, 2, 0, 6, 5, 1, 0, 0, 0, 0⟩,
     ⟨24, 26, 9, 1, 0, 0, 6, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩,
     ⟨-200, -230, -93, -16, -1, 0, -130, -121, -34, -3, 0, -28, -20, -3, 0, -2, -1, 0⟩,
     ⟨160, 192, 82, 15, 1, 0, 112, 108, 32, 3, 0, 26, 19, 3, 0, 2, 1, 0⟩,
     ⟨32, 32, 10, 1, 0, 0, 16, 12, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0⟩,
     ⟨8, 6, 1, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩,
     ⟨-100, -65, -14, -1, 0, 0, -65, -28, -3, 0, 0, -14, -3, 0, 0, -1, 0, 0⟩,
     ⟨80, 56, 13, 1, 0, 0, 56, 26, 3, 0, 0, 13, 3, 0, 0, 1, 0, 0⟩,
     ⟨16, 8, 1, 0, 0, 0, 8, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩,
     ⟨4, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩

/-- Identification of `cone1Item` with `itemCell true`. -/
theorem cone1Item_eq (i : Fin 11) :
    cone1Item i.val =
      itemCell true (expPairC i) (expPairF i) := by
  fin_cases i <;> rfl

private theorem cert1_0 :
    checkTreeAcc cone1Item eStarCone1Nat 6 0 (CellSums.zero) = true := by rfl

private theorem cert1_1 :
    checkTreeAcc cone1Item eStarCone1Nat 6 64
        (CellSums.add (CellSums.zero) (cone1Item 6)) = true := by
  rfl

private theorem cert1_2 :
    checkTreeAcc cone1Item eStarCone1Nat 6 128
        (CellSums.add (CellSums.zero) (cone1Item 7)) = true := by
  rfl

private theorem cert1_3 :
    checkTreeAcc cone1Item eStarCone1Nat 6 192
        (CellSums.add (CellSums.add (CellSums.zero) (cone1Item 7)) (cone1Item 6)) = true := by
  rfl

private theorem cert1_4 :
    checkTreeAcc cone1Item eStarCone1Nat 6 256
        (CellSums.add (CellSums.zero) (cone1Item 8)) = true := by
  rfl

private theorem cert1_5 :
    checkTreeAcc cone1Item eStarCone1Nat 6 320
        (CellSums.add (CellSums.add (CellSums.zero) (cone1Item 8)) (cone1Item 6)) = true := by
  rfl

private theorem cert1_6 :
    checkTreeAcc cone1Item eStarCone1Nat 6 384
        (CellSums.add (CellSums.add (CellSums.zero) (cone1Item 8)) (cone1Item 7)) = true := by
  rfl

private theorem cert1_7 :
    checkTreeAcc cone1Item eStarCone1Nat 6 448
        (CellSums.add (CellSums.add (CellSums.add (CellSums.zero) (cone1Item 8))
          (cone1Item 7)) (cone1Item 6)) = true := by
  rfl

private theorem cert1_8 :
    checkTreeAcc cone1Item eStarCone1Nat 6 512
        (CellSums.add (CellSums.zero) (cone1Item 9)) = true := by
  rfl

private theorem cert1_9 :
    checkTreeAcc cone1Item eStarCone1Nat 6 576
        (CellSums.add (CellSums.add (CellSums.zero) (cone1Item 9)) (cone1Item 6)) = true := by
  rfl

private theorem cert1_10 :
    checkTreeAcc cone1Item eStarCone1Nat 6 640
        (CellSums.add (CellSums.add (CellSums.zero) (cone1Item 9)) (cone1Item 7)) = true := by
  rfl

private theorem cert1_11 :
    checkTreeAcc cone1Item eStarCone1Nat 6 704
        (CellSums.add (CellSums.add (CellSums.add (CellSums.zero) (cone1Item 9))
          (cone1Item 7)) (cone1Item 6)) = true := by
  rfl

private theorem cert1_12 :
    checkTreeAcc cone1Item eStarCone1Nat 6 768
        (CellSums.add (CellSums.add (CellSums.zero) (cone1Item 9)) (cone1Item 8)) = true := by
  rfl

private theorem cert1_13 :
    checkTreeAcc cone1Item eStarCone1Nat 6 832
        (CellSums.add (CellSums.add (CellSums.add (CellSums.zero) (cone1Item 9))
          (cone1Item 8)) (cone1Item 6)) = true := by
  rfl

private theorem cert1_14 :
    checkTreeAcc cone1Item eStarCone1Nat 6 896
        (CellSums.add (CellSums.add (CellSums.add (CellSums.zero) (cone1Item 9))
          (cone1Item 8)) (cone1Item 7)) = true := by
  rfl

private theorem cert1_15 :
    checkTreeAcc cone1Item eStarCone1Nat 6 960
        (CellSums.add (CellSums.add (CellSums.add (CellSums.add (CellSums.zero)
          (cone1Item 9)) (cone1Item 8)) (cone1Item 7)) (cone1Item 6)) = true := by
  rfl

private theorem cert1_16 :
    checkTreeAcc cone1Item eStarCone1Nat 6 1024
        (CellSums.add (CellSums.zero) (cone1Item 10)) = true := by
  rfl

private theorem cert1_17 :
    checkTreeAcc cone1Item eStarCone1Nat 6 1088
        (CellSums.add (CellSums.add (CellSums.zero) (cone1Item 10)) (cone1Item 6)) = true := by
  rfl

private theorem cert1_18 :
    checkTreeAcc cone1Item eStarCone1Nat 6 1152
        (CellSums.add (CellSums.add (CellSums.zero) (cone1Item 10)) (cone1Item 7)) = true := by
  rfl

private theorem cert1_19 :
    checkTreeAcc cone1Item eStarCone1Nat 6 1216
        (CellSums.add (CellSums.add (CellSums.add (CellSums.zero) (cone1Item 10))
          (cone1Item 7)) (cone1Item 6)) = true := by
  rfl

private theorem cert1_20 :
    checkTreeAcc cone1Item eStarCone1Nat 6 1280
        (CellSums.add (CellSums.add (CellSums.zero) (cone1Item 10)) (cone1Item 8)) = true := by
  rfl

private theorem cert1_21 :
    checkTreeAcc cone1Item eStarCone1Nat 6 1344
        (CellSums.add (CellSums.add (CellSums.add (CellSums.zero) (cone1Item 10))
          (cone1Item 8)) (cone1Item 6)) = true := by
  rfl

private theorem cert1_22 :
    checkTreeAcc cone1Item eStarCone1Nat 6 1408
        (CellSums.add (CellSums.add (CellSums.add (CellSums.zero) (cone1Item 10))
          (cone1Item 8)) (cone1Item 7)) = true := by
  rfl

private theorem cert1_23 :
    checkTreeAcc cone1Item eStarCone1Nat 6 1472
        (CellSums.add (CellSums.add (CellSums.add (CellSums.add (CellSums.zero)
          (cone1Item 10)) (cone1Item 8)) (cone1Item 7)) (cone1Item 6)) = true := by
  rfl

private theorem cert1_24 :
    checkTreeAcc cone1Item eStarCone1Nat 6 1536
        (CellSums.add (CellSums.add (CellSums.zero) (cone1Item 10)) (cone1Item 9)) = true := by
  rfl

private theorem cert1_25 :
    checkTreeAcc cone1Item eStarCone1Nat 6 1600
        (CellSums.add (CellSums.add (CellSums.add (CellSums.zero) (cone1Item 10))
          (cone1Item 9)) (cone1Item 6)) = true := by
  rfl

private theorem cert1_26 :
    checkTreeAcc cone1Item eStarCone1Nat 6 1664
        (CellSums.add (CellSums.add (CellSums.add (CellSums.zero) (cone1Item 10))
          (cone1Item 9)) (cone1Item 7)) = true := by
  rfl

private theorem cert1_27 :
    checkTreeAcc cone1Item eStarCone1Nat 6 1728
        (CellSums.add (CellSums.add (CellSums.add (CellSums.add (CellSums.zero)
          (cone1Item 10)) (cone1Item 9)) (cone1Item 7)) (cone1Item 6)) = true := by
  rfl

private theorem cert1_28 :
    checkTreeAcc cone1Item eStarCone1Nat 6 1792
        (CellSums.add (CellSums.add (CellSums.add (CellSums.zero) (cone1Item 10))
          (cone1Item 9)) (cone1Item 8)) = true := by
  rfl

private theorem cert1_29 :
    checkTreeAcc cone1Item eStarCone1Nat 6 1856
        (CellSums.add (CellSums.add (CellSums.add (CellSums.add (CellSums.zero)
          (cone1Item 10)) (cone1Item 9)) (cone1Item 8)) (cone1Item 6)) = true := by
  rfl

private theorem cert1_30 :
    checkTreeAcc cone1Item eStarCone1Nat 6 1920
        (CellSums.add (CellSums.add (CellSums.add (CellSums.add (CellSums.zero)
          (cone1Item 10)) (cone1Item 9)) (cone1Item 8)) (cone1Item 7)) = true := by
  rfl

private theorem cert1_31 :
    checkTreeAcc cone1Item eStarCone1Nat 6 1984
        (CellSums.add (CellSums.add (CellSums.add (CellSums.add (CellSums.add (CellSums.zero)
        (cone1Item 10)) (cone1Item 9)) (cone1Item 8)) (cone1Item 7)) (cone1Item 6)) = true := by
  rfl

/-- Binary-tree certificate establishing `checkTreeAcc` over all `2048` bitmasks on
Cone 1 (`p = 3 + u, q = 5 + u + v`). -/
theorem checkTreeAcc_cone1 :
    checkTreeAcc cone1Item eStarCone1Nat 11 0 CellSums.zero = true := by
  have h7_0 := checkTreeAcc_of_both rfl rfl cert1_0 cert1_1
  have h7_1 := checkTreeAcc_of_both rfl rfl cert1_2 cert1_3
  have h7_2 := checkTreeAcc_of_both rfl rfl cert1_4 cert1_5
  have h7_3 := checkTreeAcc_of_both rfl rfl cert1_6 cert1_7
  have h7_4 := checkTreeAcc_of_both rfl rfl cert1_8 cert1_9
  have h7_5 := checkTreeAcc_of_both rfl rfl cert1_10 cert1_11
  have h7_6 := checkTreeAcc_of_both rfl rfl cert1_12 cert1_13
  have h7_7 := checkTreeAcc_of_both rfl rfl cert1_14 cert1_15
  have h7_8 := checkTreeAcc_of_both rfl rfl cert1_16 cert1_17
  have h7_9 := checkTreeAcc_of_both rfl rfl cert1_18 cert1_19
  have h7_10 := checkTreeAcc_of_both rfl rfl cert1_20 cert1_21
  have h7_11 := checkTreeAcc_of_both rfl rfl cert1_22 cert1_23
  have h7_12 := checkTreeAcc_of_both rfl rfl cert1_24 cert1_25
  have h7_13 := checkTreeAcc_of_both rfl rfl cert1_26 cert1_27
  have h7_14 := checkTreeAcc_of_both rfl rfl cert1_28 cert1_29
  have h7_15 := checkTreeAcc_of_both rfl rfl cert1_30 cert1_31
  have h8_0 := checkTreeAcc_of_both rfl rfl h7_0 h7_1
  have h8_1 := checkTreeAcc_of_both rfl rfl h7_2 h7_3
  have h8_2 := checkTreeAcc_of_both rfl rfl h7_4 h7_5
  have h8_3 := checkTreeAcc_of_both rfl rfl h7_6 h7_7
  have h8_4 := checkTreeAcc_of_both rfl rfl h7_8 h7_9
  have h8_5 := checkTreeAcc_of_both rfl rfl h7_10 h7_11
  have h8_6 := checkTreeAcc_of_both rfl rfl h7_12 h7_13
  have h8_7 := checkTreeAcc_of_both rfl rfl h7_14 h7_15
  have h9_0 := checkTreeAcc_of_both rfl rfl h8_0 h8_1
  have h9_1 := checkTreeAcc_of_both rfl rfl h8_2 h8_3
  have h9_2 := checkTreeAcc_of_both rfl rfl h8_4 h8_5
  have h9_3 := checkTreeAcc_of_both rfl rfl h8_6 h8_7
  have h10_0 := checkTreeAcc_of_both rfl rfl h9_0 h9_1
  have h10_1 := checkTreeAcc_of_both rfl rfl h9_2 h9_3
  exact checkTreeAcc_of_both rfl rfl h10_0 h10_1

end Papers.arxiv_2604_09491
