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
# Cone 2 (`q = 3 + u, p = 5 + u + v`) Universality Certificate

Precomputed 12-cell spectral polynomials and kernel-checked binary-tree certificate for
Cone 2 (`q = 3 + u, p = 5 + u + v`), establishing strict dominance of `dStar` over all `2046`
nonempty proper-divisor subsets `S ≠ dStarExpPairs`.

## Main declarations

* `Papers.arxiv_2604_09491.cone2Item`, `Papers.arxiv_2604_09491.cone2Item_eq`:
  indexed 12-cell spectral polynomials matching `itemCell false`.
* `Papers.arxiv_2604_09491.checkTreeAcc_cone2`:
  complete `2048`-mask binary-tree strict-dominance certificate.

## Source correspondence

`icg_p2q3_arxiv__1_.tex` (`arXiv:2604.09491`):
* Binary-tree verification of `\label{conj:universal}` on Cone 2 (`q = 3 + u, p = 5 + u + v`).

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2604_09491

/-- Indexed 12-cell spectral polynomial on Cone 2 (`q = 3 + u, p = 5 + u + v`). -/
def cone2Item : ℕ → CellSums
  | 0 =>
    ⟨.zero,
     .zero,
     .zero,
     .zero,
     .zero,
     .zero,
     ⟨360, 582, 367, 113, 17, 1, 162, 225, 114, 25, 2, 18, 21, 8, 1, 0, 0, 0⟩,
     ⟨-360, -582, -367, -113, -17, -1, -162, -225, -114, -25, -2, -18, -21, -8, -1, 0, 0, 0⟩,
     .zero,
     .zero,
     ⟨-360, -582, -367, -113, -17, -1, -162, -225, -114, -25, -2, -18, -21, -8, -1, 0, 0, 0⟩,
     ⟨360, 582, 367, 113, 17, 1, 162, 225, 114, 25, 2, 18, 21, 8, 1, 0, 0, 0⟩⟩
  | 1 =>
    ⟨.zero,
     .zero,
     .zero,
     .zero,
     .zero,
     ⟨360, 582, 367, 113, 17, 1, 162, 225, 114, 25, 2, 18, 21, 8, 1, 0, 0, 0⟩,
     ⟨-240, -428, -296, -99, -16, -1, -108, -168, -95, -23, -2, -12, -16, -7, -1, 0, 0, 0⟩,
     ⟨-120, -154, -71, -14, -1, 0, -54, -57, -19, -2, 0, -6, -5, -1, 0, 0, 0, 0⟩,
     .zero,
     ⟨-360, -582, -367, -113, -17, -1, -162, -225, -114, -25, -2, -18, -21, -8, -1, 0, 0, 0⟩,
     ⟨240, 428, 296, 99, 16, 1, 108, 168, 95, 23, 2, 12, 16, 7, 1, 0, 0, 0⟩,
     ⟨120, 154, 71, 14, 1, 0, 54, 57, 19, 2, 0, 6, 5, 1, 0, 0, 0, 0⟩⟩
  | 2 =>
    ⟨.zero,
     .zero,
     .zero,
     .zero,
     ⟨360, 582, 367, 113, 17, 1, 162, 225, 114, 25, 2, 18, 21, 8, 1, 0, 0, 0⟩,
     ⟨-240, -428, -296, -99, -16, -1, -108, -168, -95, -23, -2, -12, -16, -7, -1, 0, 0, 0⟩,
     ⟨-80, -116, -60, -13, -1, 0, -36, -44, -17, -2, 0, -4, -4, -1, 0, 0, 0, 0⟩,
     ⟨-40, -38, -11, -1, 0, 0, -18, -13, -2, 0, 0, -2, -1, 0, 0, 0, 0, 0⟩,
     ⟨-360, -582, -367, -113, -17, -1, -162, -225, -114, -25, -2, -18, -21, -8, -1, 0, 0, 0⟩,
     ⟨240, 428, 296, 99, 16, 1, 108, 168, 95, 23, 2, 12, 16, 7, 1, 0, 0, 0⟩,
     ⟨80, 116, 60, 13, 1, 0, 36, 44, 17, 2, 0, 4, 4, 1, 0, 0, 0, 0⟩,
     ⟨40, 38, 11, 1, 0, 0, 18, 13, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0⟩⟩
  | 3 =>
    ⟨.zero,
     .zero,
     .zero,
     .zero,
     ⟨-360, -582, -367, -113, -17, -1, -162, -225, -114, -25, -2, -18, -21, -8, -1, 0, 0, 0⟩,
     ⟨-120, -154, -71, -14, -1, 0, -54, -57, -19, -2, 0, -6, -5, -1, 0, 0, 0, 0⟩,
     ⟨-40, -38, -11, -1, 0, 0, -18, -13, -2, 0, 0, -2, -1, 0, 0, 0, 0, 0⟩,
     ⟨-20, -9, -1, 0, 0, 0, -9, -2, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0⟩,
     ⟨360, 582, 367, 113, 17, 1, 162, 225, 114, 25, 2, 18, 21, 8, 1, 0, 0, 0⟩,
     ⟨120, 154, 71, 14, 1, 0, 54, 57, 19, 2, 0, 6, 5, 1, 0, 0, 0, 0⟩,
     ⟨40, 38, 11, 1, 0, 0, 18, 13, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0⟩,
     ⟨20, 9, 1, 0, 0, 0, 9, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩⟩
  | 4 =>
    ⟨.zero,
     .zero,
     ⟨360, 582, 367, 113, 17, 1, 162, 225, 114, 25, 2, 18, 21, 8, 1, 0, 0, 0⟩,
     ⟨-360, -582, -367, -113, -17, -1, -162, -225, -114, -25, -2, -18, -21, -8, -1, 0, 0, 0⟩,
     .zero,
     .zero,
     ⟨-288, -480, -314, -101, -16, -1, -144, -204, -106, -24, -2, -18, -21, -8, -1, 0, 0, 0⟩,
     ⟨288, 480, 314, 101, 16, 1, 144, 204, 106, 24, 2, 18, 21, 8, 1, 0, 0, 0⟩,
     .zero,
     .zero,
     ⟨-72, -102, -53, -12, -1, 0, -18, -21, -8, -1, 0, 0, 0, 0, 0, 0, 0, 0⟩,
     ⟨72, 102, 53, 12, 1, 0, 18, 21, 8, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
  | 5 =>
    ⟨.zero,
     ⟨360, 582, 367, 113, 17, 1, 162, 225, 114, 25, 2, 18, 21, 8, 1, 0, 0, 0⟩,
     ⟨-240, -428, -296, -99, -16, -1, -108, -168, -95, -23, -2, -12, -16, -7, -1, 0, 0, 0⟩,
     ⟨-120, -154, -71, -14, -1, 0, -54, -57, -19, -2, 0, -6, -5, -1, 0, 0, 0, 0⟩,
     .zero,
     ⟨-288, -480, -314, -101, -16, -1, -144, -204, -106, -24, -2, -18, -21, -8, -1, 0, 0, 0⟩,
     ⟨192, 352, 252, 88, 15, 1, 96, 152, 88, 22, 2, 12, 16, 7, 1, 0, 0, 0⟩,
     ⟨96, 128, 62, 13, 1, 0, 48, 52, 18, 2, 0, 6, 5, 1, 0, 0, 0, 0⟩,
     .zero,
     ⟨-72, -102, -53, -12, -1, 0, -18, -21, -8, -1, 0, 0, 0, 0, 0, 0, 0, 0⟩,
     ⟨48, 76, 44, 11, 1, 0, 12, 16, 7, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩,
     ⟨24, 26, 9, 1, 0, 0, 6, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
  | 6 =>
    ⟨⟨360, 582, 367, 113, 17, 1, 162, 225, 114, 25, 2, 18, 21, 8, 1, 0, 0, 0⟩,
     ⟨-240, -428, -296, -99, -16, -1, -108, -168, -95, -23, -2, -12, -16, -7, -1, 0, 0, 0⟩,
     ⟨-80, -116, -60, -13, -1, 0, -36, -44, -17, -2, 0, -4, -4, -1, 0, 0, 0, 0⟩,
     ⟨-40, -38, -11, -1, 0, 0, -18, -13, -2, 0, 0, -2, -1, 0, 0, 0, 0, 0⟩,
     ⟨-288, -480, -314, -101, -16, -1, -144, -204, -106, -24, -2, -18, -21, -8, -1, 0, 0, 0⟩,
     ⟨192, 352, 252, 88, 15, 1, 96, 152, 88, 22, 2, 12, 16, 7, 1, 0, 0, 0⟩,
     ⟨64, 96, 52, 12, 1, 0, 32, 40, 16, 2, 0, 4, 4, 1, 0, 0, 0, 0⟩,
     ⟨32, 32, 10, 1, 0, 0, 16, 12, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0⟩,
     ⟨-72, -102, -53, -12, -1, 0, -18, -21, -8, -1, 0, 0, 0, 0, 0, 0, 0, 0⟩,
     ⟨48, 76, 44, 11, 1, 0, 12, 16, 7, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩,
     ⟨16, 20, 8, 1, 0, 0, 4, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩,
     ⟨8, 6, 1, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
  | 7 =>
    ⟨⟨-360, -582, -367, -113, -17, -1, -162, -225, -114, -25, -2, -18, -21, -8, -1, 0, 0, 0⟩,
     ⟨-120, -154, -71, -14, -1, 0, -54, -57, -19, -2, 0, -6, -5, -1, 0, 0, 0, 0⟩,
     ⟨-40, -38, -11, -1, 0, 0, -18, -13, -2, 0, 0, -2, -1, 0, 0, 0, 0, 0⟩,
     ⟨-20, -9, -1, 0, 0, 0, -9, -2, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0⟩,
     ⟨288, 480, 314, 101, 16, 1, 144, 204, 106, 24, 2, 18, 21, 8, 1, 0, 0, 0⟩,
     ⟨96, 128, 62, 13, 1, 0, 48, 52, 18, 2, 0, 6, 5, 1, 0, 0, 0, 0⟩,
     ⟨32, 32, 10, 1, 0, 0, 16, 12, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0⟩,
     ⟨16, 8, 1, 0, 0, 0, 8, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩,
     ⟨72, 102, 53, 12, 1, 0, 18, 21, 8, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩,
     ⟨24, 26, 9, 1, 0, 0, 6, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩,
     ⟨8, 6, 1, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩,
     ⟨4, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
  | 8 =>
    ⟨.zero,
     .zero,
     ⟨-360, -582, -367, -113, -17, -1, -162, -225, -114, -25, -2, -18, -21, -8, -1, 0, 0, 0⟩,
     ⟨360, 582, 367, 113, 17, 1, 162, 225, 114, 25, 2, 18, 21, 8, 1, 0, 0, 0⟩,
     .zero,
     .zero,
     ⟨-72, -102, -53, -12, -1, 0, -18, -21, -8, -1, 0, 0, 0, 0, 0, 0, 0, 0⟩,
     ⟨72, 102, 53, 12, 1, 0, 18, 21, 8, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩,
     .zero,
     .zero,
     ⟨-18, -21, -8, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩,
     ⟨18, 21, 8, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
  | 9 =>
    ⟨.zero,
     ⟨-360, -582, -367, -113, -17, -1, -162, -225, -114, -25, -2, -18, -21, -8, -1, 0, 0, 0⟩,
     ⟨240, 428, 296, 99, 16, 1, 108, 168, 95, 23, 2, 12, 16, 7, 1, 0, 0, 0⟩,
     ⟨120, 154, 71, 14, 1, 0, 54, 57, 19, 2, 0, 6, 5, 1, 0, 0, 0, 0⟩,
     .zero,
     ⟨-72, -102, -53, -12, -1, 0, -18, -21, -8, -1, 0, 0, 0, 0, 0, 0, 0, 0⟩,
     ⟨48, 76, 44, 11, 1, 0, 12, 16, 7, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩,
     ⟨24, 26, 9, 1, 0, 0, 6, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩,
     .zero,
     ⟨-18, -21, -8, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩,
     ⟨12, 16, 7, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩,
     ⟨6, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
  | _ =>
    ⟨⟨-360, -582, -367, -113, -17, -1, -162, -225, -114, -25, -2, -18, -21, -8, -1, 0, 0, 0⟩,
     ⟨240, 428, 296, 99, 16, 1, 108, 168, 95, 23, 2, 12, 16, 7, 1, 0, 0, 0⟩,
     ⟨80, 116, 60, 13, 1, 0, 36, 44, 17, 2, 0, 4, 4, 1, 0, 0, 0, 0⟩,
     ⟨40, 38, 11, 1, 0, 0, 18, 13, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0⟩,
     ⟨-72, -102, -53, -12, -1, 0, -18, -21, -8, -1, 0, 0, 0, 0, 0, 0, 0, 0⟩,
     ⟨48, 76, 44, 11, 1, 0, 12, 16, 7, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩,
     ⟨16, 20, 8, 1, 0, 0, 4, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩,
     ⟨8, 6, 1, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩,
     ⟨-18, -21, -8, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩,
     ⟨12, 16, 7, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩,
     ⟨4, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩,
     ⟨2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩

/-- Identification of `cone2Item` with `itemCell false`. -/
theorem cone2Item_eq (i : Fin 11) :
    cone2Item i.val =
      itemCell false (expPairC i) (expPairF i) := by
  fin_cases i <;> rfl

private theorem cert2_0 :
    checkTreeAcc cone2Item eStarCone2Nat 6 0 (CellSums.zero) = true := by rfl

private theorem cert2_1 :
    checkTreeAcc cone2Item eStarCone2Nat 6 64
        (CellSums.add (CellSums.zero) (cone2Item 6)) = true := by
  rfl

private theorem cert2_2 :
    checkTreeAcc cone2Item eStarCone2Nat 6 128
        (CellSums.add (CellSums.zero) (cone2Item 7)) = true := by
  rfl

private theorem cert2_3 :
    checkTreeAcc cone2Item eStarCone2Nat 6 192
        (CellSums.add (CellSums.add (CellSums.zero) (cone2Item 7)) (cone2Item 6)) = true := by
  rfl

private theorem cert2_4 :
    checkTreeAcc cone2Item eStarCone2Nat 6 256
        (CellSums.add (CellSums.zero) (cone2Item 8)) = true := by
  rfl

private theorem cert2_5 :
    checkTreeAcc cone2Item eStarCone2Nat 6 320
        (CellSums.add (CellSums.add (CellSums.zero) (cone2Item 8)) (cone2Item 6)) = true := by
  rfl

private theorem cert2_6 :
    checkTreeAcc cone2Item eStarCone2Nat 6 384
        (CellSums.add (CellSums.add (CellSums.zero) (cone2Item 8)) (cone2Item 7)) = true := by
  rfl

private theorem cert2_7 :
    checkTreeAcc cone2Item eStarCone2Nat 6 448
        (CellSums.add (CellSums.add (CellSums.add (CellSums.zero) (cone2Item 8))
          (cone2Item 7)) (cone2Item 6)) = true := by
  rfl

private theorem cert2_8 :
    checkTreeAcc cone2Item eStarCone2Nat 6 512
        (CellSums.add (CellSums.zero) (cone2Item 9)) = true := by
  rfl

private theorem cert2_9 :
    checkTreeAcc cone2Item eStarCone2Nat 6 576
        (CellSums.add (CellSums.add (CellSums.zero) (cone2Item 9)) (cone2Item 6)) = true := by
  rfl

private theorem cert2_10 :
    checkTreeAcc cone2Item eStarCone2Nat 6 640
        (CellSums.add (CellSums.add (CellSums.zero) (cone2Item 9)) (cone2Item 7)) = true := by
  rfl

private theorem cert2_11 :
    checkTreeAcc cone2Item eStarCone2Nat 6 704
        (CellSums.add (CellSums.add (CellSums.add (CellSums.zero) (cone2Item 9))
          (cone2Item 7)) (cone2Item 6)) = true := by
  rfl

private theorem cert2_12 :
    checkTreeAcc cone2Item eStarCone2Nat 6 768
        (CellSums.add (CellSums.add (CellSums.zero) (cone2Item 9)) (cone2Item 8)) = true := by
  rfl

private theorem cert2_13 :
    checkTreeAcc cone2Item eStarCone2Nat 6 832
        (CellSums.add (CellSums.add (CellSums.add (CellSums.zero) (cone2Item 9))
          (cone2Item 8)) (cone2Item 6)) = true := by
  rfl

private theorem cert2_14 :
    checkTreeAcc cone2Item eStarCone2Nat 6 896
        (CellSums.add (CellSums.add (CellSums.add (CellSums.zero) (cone2Item 9))
          (cone2Item 8)) (cone2Item 7)) = true := by
  rfl

private theorem cert2_15 :
    checkTreeAcc cone2Item eStarCone2Nat 6 960
        (CellSums.add (CellSums.add (CellSums.add (CellSums.add (CellSums.zero)
          (cone2Item 9)) (cone2Item 8)) (cone2Item 7)) (cone2Item 6)) = true := by
  rfl

private theorem cert2_16 :
    checkTreeAcc cone2Item eStarCone2Nat 6 1024
        (CellSums.add (CellSums.zero) (cone2Item 10)) = true := by
  rfl

private theorem cert2_17 :
    checkTreeAcc cone2Item eStarCone2Nat 6 1088
        (CellSums.add (CellSums.add (CellSums.zero) (cone2Item 10)) (cone2Item 6)) = true := by
  rfl

private theorem cert2_18 :
    checkTreeAcc cone2Item eStarCone2Nat 6 1152
        (CellSums.add (CellSums.add (CellSums.zero) (cone2Item 10)) (cone2Item 7)) = true := by
  rfl

private theorem cert2_19 :
    checkTreeAcc cone2Item eStarCone2Nat 6 1216
        (CellSums.add (CellSums.add (CellSums.add (CellSums.zero) (cone2Item 10))
          (cone2Item 7)) (cone2Item 6)) = true := by
  rfl

private theorem cert2_20 :
    checkTreeAcc cone2Item eStarCone2Nat 6 1280
        (CellSums.add (CellSums.add (CellSums.zero) (cone2Item 10)) (cone2Item 8)) = true := by
  rfl

private theorem cert2_21 :
    checkTreeAcc cone2Item eStarCone2Nat 6 1344
        (CellSums.add (CellSums.add (CellSums.add (CellSums.zero) (cone2Item 10))
          (cone2Item 8)) (cone2Item 6)) = true := by
  rfl

private theorem cert2_22 :
    checkTreeAcc cone2Item eStarCone2Nat 6 1408
        (CellSums.add (CellSums.add (CellSums.add (CellSums.zero) (cone2Item 10))
          (cone2Item 8)) (cone2Item 7)) = true := by
  rfl

private theorem cert2_23 :
    checkTreeAcc cone2Item eStarCone2Nat 6 1472
        (CellSums.add (CellSums.add (CellSums.add (CellSums.add (CellSums.zero)
          (cone2Item 10)) (cone2Item 8)) (cone2Item 7)) (cone2Item 6)) = true := by
  rfl

private theorem cert2_24 :
    checkTreeAcc cone2Item eStarCone2Nat 6 1536
        (CellSums.add (CellSums.add (CellSums.zero) (cone2Item 10)) (cone2Item 9)) = true := by
  rfl

private theorem cert2_25 :
    checkTreeAcc cone2Item eStarCone2Nat 6 1600
        (CellSums.add (CellSums.add (CellSums.add (CellSums.zero) (cone2Item 10))
          (cone2Item 9)) (cone2Item 6)) = true := by
  rfl

private theorem cert2_26 :
    checkTreeAcc cone2Item eStarCone2Nat 6 1664
        (CellSums.add (CellSums.add (CellSums.add (CellSums.zero) (cone2Item 10))
          (cone2Item 9)) (cone2Item 7)) = true := by
  rfl

private theorem cert2_27 :
    checkTreeAcc cone2Item eStarCone2Nat 6 1728
        (CellSums.add (CellSums.add (CellSums.add (CellSums.add (CellSums.zero)
          (cone2Item 10)) (cone2Item 9)) (cone2Item 7)) (cone2Item 6)) = true := by
  rfl

private theorem cert2_28 :
    checkTreeAcc cone2Item eStarCone2Nat 6 1792
        (CellSums.add (CellSums.add (CellSums.add (CellSums.zero) (cone2Item 10))
          (cone2Item 9)) (cone2Item 8)) = true := by
  rfl

private theorem cert2_29 :
    checkTreeAcc cone2Item eStarCone2Nat 6 1856
        (CellSums.add (CellSums.add (CellSums.add (CellSums.add (CellSums.zero)
          (cone2Item 10)) (cone2Item 9)) (cone2Item 8)) (cone2Item 6)) = true := by
  rfl

private theorem cert2_30 :
    checkTreeAcc cone2Item eStarCone2Nat 6 1920
        (CellSums.add (CellSums.add (CellSums.add (CellSums.add (CellSums.zero)
          (cone2Item 10)) (cone2Item 9)) (cone2Item 8)) (cone2Item 7)) = true := by
  rfl

private theorem cert2_31 :
    checkTreeAcc cone2Item eStarCone2Nat 6 1984
        (CellSums.add (CellSums.add (CellSums.add (CellSums.add (CellSums.add (CellSums.zero)
        (cone2Item 10)) (cone2Item 9)) (cone2Item 8)) (cone2Item 7)) (cone2Item 6)) = true := by
  rfl

/-- Binary-tree certificate establishing `checkTreeAcc` over all `2048` bitmasks on
Cone 2 (`q = 3 + u, p = 5 + u + v`). -/
theorem checkTreeAcc_cone2 :
    checkTreeAcc cone2Item eStarCone2Nat 11 0 CellSums.zero = true := by
  have h7_0 := checkTreeAcc_of_both rfl rfl cert2_0 cert2_1
  have h7_1 := checkTreeAcc_of_both rfl rfl cert2_2 cert2_3
  have h7_2 := checkTreeAcc_of_both rfl rfl cert2_4 cert2_5
  have h7_3 := checkTreeAcc_of_both rfl rfl cert2_6 cert2_7
  have h7_4 := checkTreeAcc_of_both rfl rfl cert2_8 cert2_9
  have h7_5 := checkTreeAcc_of_both rfl rfl cert2_10 cert2_11
  have h7_6 := checkTreeAcc_of_both rfl rfl cert2_12 cert2_13
  have h7_7 := checkTreeAcc_of_both rfl rfl cert2_14 cert2_15
  have h7_8 := checkTreeAcc_of_both rfl rfl cert2_16 cert2_17
  have h7_9 := checkTreeAcc_of_both rfl rfl cert2_18 cert2_19
  have h7_10 := checkTreeAcc_of_both rfl rfl cert2_20 cert2_21
  have h7_11 := checkTreeAcc_of_both rfl rfl cert2_22 cert2_23
  have h7_12 := checkTreeAcc_of_both rfl rfl cert2_24 cert2_25
  have h7_13 := checkTreeAcc_of_both rfl rfl cert2_26 cert2_27
  have h7_14 := checkTreeAcc_of_both rfl rfl cert2_28 cert2_29
  have h7_15 := checkTreeAcc_of_both rfl rfl cert2_30 cert2_31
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
