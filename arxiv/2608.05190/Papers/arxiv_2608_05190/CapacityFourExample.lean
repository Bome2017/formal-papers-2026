module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pang Ern Thang, Gerard Sayson, "Some
   Generalizations of the Bridge and Torch Problem", arXiv:2608.05190 (v1),
   https://arxiv.org/abs/2608.05190v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_05190.OrderCounting
public import Papers.arxiv_2608_05190.ReturnOrder

/-!
# Capacity-Four Bridge and Torch Exact Table for `n = 1, ..., 20` (Section 3)

Exact dynamic-programming potential lower bound `pot4Cost` and matching optimal schedules
establishing the exact minimum total crossing times `T_4(1), ..., T_4(20)` in Section 3 of
*"Some Generalizations of the Bridge and Torch Problem"* (`arXiv:2608.05190v1`) by Pang Ern
Thang and Gerard Sayson, verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_05190.fastMask6`: 6-bit mask of `{0, 1, 2, 3, 4, 5} ∩ u.left`.
- `Papers.arxiv_2608_05190.rem4Cost`: exact capacity-`4` DP remainder table (`r ≤ 14`).
- `Papers.arxiv_2608_05190.pot4Cost`: capacity-`4` cost potential
  `normStride 4 7 (slowSet 6 u) + rem4Cost u.torch (fastMask6 u) (slowSet 6 u).card`.
- `Papers.arxiv_2608_05190.pot4_step`, `Papers.arxiv_2608_05190.pot4_schedule`,
  `Papers.arxiv_2608_05190.pot4Cost_terminal`: step and schedule potential inequalities for
  `n ≤ 20` and vanishing at the terminal state.
- `Papers.arxiv_2608_05190.example_c4_table`: exact values of `minCrossingTime 4 n` for
  `n = 1, ..., 20`.

## Source correspondence

- Section 3, Example (`c = 4`, `n = 1, ..., 20`) of `arXiv:2608.05190v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_05190

/-! ### Row Binary Tree and DP Remainder Table `rem4Cost` -/

private inductive RowBT4 : Type
  | leaf : List ℕ → RowBT4
  | node : RowBT4 → RowBT4 → RowBT4

private def RowBT4.get : ℕ → RowBT4 → ℕ → List ℕ
  | _, .leaf xs, _ => xs
  | 0, .node l _, _ => RowBT4.get 0 l 0
  | d + 1, .node l r, idx =>
    let half := 2 ^ d
    if idx < half then RowBT4.get d l idx else RowBT4.get d r (idx - half)

private def rem4Tree : RowBT4 :=
  (.node (.node (.node (.node (.node (.node
    (.node (.leaf [0, 7, 7, 7, 7, 15, 15, 15, 19, 24, 24, 27, 30, 33, 36])
      (.leaf [1, 7, 7, 7, 11, 16, 16, 19, 22, 25, 28, 30, 33, 37, 39]))
    (.node (.leaf [2, 7, 7, 7, 10, 15, 15, 18, 21, 24, 27, 29, 32, 36, 38])
      (.leaf [2, 7, 7, 10, 13, 16, 19, 21, 24, 28, 30, 32, 36, 39, 41])))
    (.node (.node (.leaf [3, 7, 7, 7, 11, 15, 15, 19, 20, 24, 27, 28, 32, 36, 37])
      (.leaf [3, 7, 7, 11, 12, 16, 19, 20, 24, 28, 29, 32, 35, 38, 41]))
    (.node (.leaf [3, 7, 7, 10, 11, 15, 18, 19, 23, 27, 28, 31, 34, 37, 40])
      (.leaf [3, 7, 10, 11, 15, 19, 20, 23, 26, 29, 32, 34, 37, 41, 43]))))
    (.node (.node (.node (.leaf [4, 7, 7, 7, 12, 15, 15, 19, 21, 24, 27, 29, 31, 36, 38])
      (.leaf [4, 7, 7, 11, 13, 16, 19, 21, 23, 28, 30, 31, 35, 39, 40]))
    (.node (.leaf [4, 7, 7, 10, 12, 15, 18, 20, 22, 27, 29, 30, 34, 38, 39])
      (.leaf [4, 7, 10, 12, 14, 19, 21, 22, 26, 30, 31, 34, 37, 40, 43])))
    (.node (.node (.leaf [4, 7, 7, 11, 12, 15, 19, 20, 21, 27, 28, 29, 33, 37, 38])
      (.leaf [4, 7, 11, 12, 13, 19, 20, 21, 25, 29, 30, 33, 36, 39, 42]))
    (.node (.leaf [4, 7, 10, 11, 12, 18, 19, 20, 24, 28, 29, 32, 35, 38, 41])
      (.leaf [4, 10, 11, 12, 16, 20, 21, 24, 27, 30, 33, 35, 38, 42, 44])))))
    (.node (.node (.node (.node (.leaf [5, 7, 7, 7, 13, 15, 15, 19, 22, 24, 27, 30, 32, 36, 38])
      (.leaf [5, 7, 7, 11, 14, 16, 19, 22, 24, 28, 30, 32, 36, 39, 41]))
    (.node (.leaf [5, 7, 7, 10, 13, 15, 18, 21, 23, 27, 29, 31, 35, 38, 40])
      (.leaf [5, 7, 10, 13, 15, 19, 21, 23, 27, 30, 32, 35, 38, 41, 44])))
    (.node (.node (.leaf [5, 7, 7, 11, 13, 15, 19, 20, 22, 27, 28, 30, 34, 37, 39])
      (.leaf [5, 7, 11, 12, 14, 19, 20, 22, 26, 29, 31, 34, 37, 40, 43]))
    (.node (.leaf [5, 7, 10, 11, 13, 18, 19, 21, 25, 28, 30, 33, 36, 39, 42])
      (.leaf [5, 10, 11, 13, 17, 20, 22, 25, 28, 31, 34, 36, 39, 43, 45]))))
    (.node (.node (.node (.leaf [5, 7, 7, 12, 13, 15, 19, 21, 22, 27, 29, 30, 34, 38, 39])
      (.leaf [5, 7, 11, 13, 14, 19, 21, 22, 26, 30, 31, 34, 37, 40, 43]))
    (.node (.leaf [5, 7, 10, 12, 13, 18, 20, 21, 25, 29, 30, 33, 36, 39, 42])
      (.leaf [5, 10, 12, 13, 17, 21, 22, 25, 28, 31, 34, 36, 39, 43, 45])))
    (.node (.node (.leaf [5, 7, 11, 12, 13, 19, 20, 21, 25, 28, 29, 33, 35, 38, 41])
      (.leaf [5, 11, 12, 13, 17, 20, 21, 25, 27, 30, 33, 35, 38, 42, 44]))
    (.node (.leaf [5, 10, 11, 12, 16, 19, 20, 24, 26, 29, 32, 34, 37, 41, 43])
      (.leaf [8, 11, 12, 16, 18, 21, 24, 26, 29, 33, 35, 37, 41, 44, 46]))))))
    (.node (.node (.node (.node
    (.node (.leaf [6, 7, 7, 7, 14, 15, 15, 19, 23, 24, 27, 30, 32, 36, 38])
      (.leaf [6, 7, 7, 11, 15, 16, 19, 22, 24, 28, 30, 32, 36, 39, 41]))
    (.node (.leaf [6, 7, 7, 10, 14, 15, 18, 21, 23, 27, 29, 31, 35, 38, 40])
      (.leaf [6, 7, 10, 13, 15, 19, 21, 23, 27, 30, 32, 35, 38, 41, 44])))
    (.node (.node (.leaf [6, 7, 7, 11, 14, 15, 19, 20, 23, 27, 28, 31, 35, 37, 40])
      (.leaf [6, 7, 11, 12, 15, 19, 20, 23, 27, 29, 32, 35, 37, 41, 43]))
    (.node (.leaf [6, 7, 10, 11, 14, 18, 19, 22, 26, 28, 31, 34, 36, 40, 42])
      (.leaf [6, 10, 11, 14, 18, 20, 23, 26, 28, 32, 34, 36, 40, 43, 45]))))
    (.node (.node (.node (.leaf [6, 7, 7, 12, 14, 15, 19, 21, 23, 27, 29, 31, 35, 38, 39])
      (.leaf [6, 7, 11, 13, 15, 19, 21, 23, 27, 30, 31, 35, 38, 40, 43]))
    (.node (.leaf [6, 7, 10, 12, 14, 18, 20, 22, 26, 29, 30, 34, 37, 39, 42])
      (.leaf [6, 10, 12, 14, 18, 21, 22, 26, 29, 31, 34, 37, 39, 43, 45])))
    (.node (.node (.leaf [6, 7, 11, 12, 14, 19, 20, 21, 26, 28, 29, 33, 36, 38, 41])
      (.leaf [6, 11, 12, 13, 18, 20, 21, 25, 28, 30, 33, 36, 38, 42, 44]))
    (.node (.leaf [6, 10, 11, 12, 17, 19, 20, 24, 27, 29, 32, 35, 37, 41, 43])
      (.leaf [9, 11, 12, 16, 19, 21, 24, 27, 29, 33, 35, 37, 41, 44, 46])))))
    (.node (.node (.node
    (.node (.leaf [6, 7, 7, 13, 14, 15, 19, 22, 23, 27, 30, 31, 35, 38, 40])
      (.leaf [6, 7, 11, 14, 15, 19, 22, 23, 27, 30, 32, 35, 38, 41, 44]))
    (.node (.leaf [6, 7, 10, 13, 14, 18, 21, 22, 26, 29, 31, 34, 37, 40, 43])
      (.leaf [6, 10, 13, 14, 18, 21, 23, 26, 29, 32, 35, 37, 40, 44, 46])))
    (.node (.node (.leaf [6, 7, 11, 13, 14, 19, 20, 22, 26, 28, 30, 34, 36, 39, 42])
      (.leaf [6, 11, 12, 14, 18, 20, 22, 26, 28, 31, 34, 36, 39, 43, 45]))
    (.node (.leaf [6, 10, 11, 13, 17, 19, 21, 25, 27, 30, 33, 35, 38, 42, 44])
      (.leaf [9, 11, 13, 17, 19, 22, 25, 27, 30, 34, 36, 38, 42, 45, 47]))))
    (.node (.node (.node (.leaf [6, 7, 12, 13, 14, 19, 21, 22, 26, 29, 30, 34, 37, 39, 42])
      (.leaf [6, 11, 13, 14, 18, 21, 22, 26, 29, 31, 34, 37, 39, 43, 45]))
    (.node (.leaf [6, 10, 12, 13, 17, 20, 21, 25, 28, 30, 33, 36, 38, 42, 44])
      (.leaf [9, 12, 13, 17, 20, 22, 25, 28, 30, 34, 36, 38, 42, 45, 47])))
    (.node (.node (.leaf [6, 11, 12, 13, 18, 20, 21, 25, 27, 29, 33, 35, 37, 41, 43])
      (.leaf [10, 12, 13, 17, 19, 21, 25, 27, 29, 33, 35, 37, 41, 44, 46]))
    (.node (.leaf [9, 11, 12, 16, 18, 20, 24, 26, 28, 32, 34, 36, 40, 43, 45])
      (.leaf [10, 12, 16, 18, 20, 24, 26, 28, 32, 35, 37, 40, 43, 46, 49])))))))
    (.node (.node (.node (.node (.node
    (.node (.leaf [0, 8, 8, 8, 12, 17, 17, 20, 23, 26, 29, 31, 34, 38, 40])
      (.leaf [4, 9, 9, 12, 15, 18, 21, 23, 26, 30, 32, 34, 38, 41, 43]))
    (.node (.leaf [3, 8, 8, 11, 14, 17, 20, 22, 25, 29, 31, 33, 37, 40, 42])
      (.leaf [6, 10, 13, 14, 18, 22, 23, 26, 29, 32, 35, 37, 40, 44, 46])))
    (.node (.node (.leaf [4, 8, 8, 12, 13, 17, 20, 21, 25, 29, 30, 33, 36, 39, 42])
      (.leaf [5, 9, 12, 13, 17, 21, 22, 25, 28, 31, 34, 36, 39, 43, 45]))
    (.node (.leaf [4, 8, 11, 12, 16, 20, 21, 24, 27, 30, 33, 35, 38, 42, 44])
      (.leaf [8, 14, 15, 16, 20, 24, 25, 28, 31, 34, 37, 39, 42, 46, 48]))))
    (.node (.node (.node (.leaf [5, 8, 8, 12, 14, 17, 20, 22, 24, 29, 31, 32, 36, 40, 41])
      (.leaf [6, 9, 12, 14, 16, 21, 23, 24, 28, 32, 33, 36, 39, 42, 45]))
    (.node (.leaf [5, 8, 11, 13, 15, 20, 22, 23, 27, 31, 32, 35, 38, 41, 44])
      (.leaf [7, 13, 14, 15, 19, 23, 24, 27, 30, 33, 36, 38, 41, 45, 47])))
    (.node (.node (.leaf [5, 8, 12, 13, 14, 20, 21, 22, 26, 30, 31, 34, 37, 40, 43])
      (.leaf [6, 12, 13, 14, 18, 22, 23, 26, 29, 32, 35, 37, 40, 44, 46]))
    (.node (.leaf [5, 11, 12, 13, 17, 21, 22, 25, 28, 31, 34, 36, 39, 43, 45])
      (.leaf [13, 16, 17, 21, 23, 26, 29, 31, 34, 38, 40, 42, 46, 49, 51])))))
    (.node (.node (.node
    (.node (.leaf [6, 8, 8, 12, 15, 17, 20, 23, 25, 29, 31, 33, 37, 40, 42])
      (.leaf [7, 9, 12, 15, 17, 21, 23, 25, 29, 32, 34, 37, 40, 43, 46]))
    (.node (.leaf [6, 8, 11, 14, 16, 20, 22, 24, 28, 31, 33, 36, 39, 42, 45])
      (.leaf [8, 13, 14, 16, 20, 23, 25, 28, 31, 34, 37, 39, 42, 46, 48])))
    (.node (.node (.leaf [6, 8, 12, 13, 15, 20, 21, 23, 27, 30, 32, 35, 38, 41, 44])
      (.leaf [7, 12, 13, 15, 19, 22, 24, 27, 30, 33, 36, 38, 41, 45, 47]))
    (.node (.leaf [6, 11, 12, 14, 18, 21, 23, 26, 29, 32, 35, 37, 40, 44, 46])
      (.leaf [12, 15, 16, 20, 22, 25, 28, 30, 33, 37, 39, 41, 45, 48, 50]))))
    (.node (.node (.node (.leaf [6, 8, 12, 14, 15, 20, 22, 23, 27, 31, 32, 35, 38, 41, 44])
      (.leaf [7, 12, 14, 15, 19, 23, 24, 27, 30, 33, 36, 38, 41, 45, 47]))
    (.node (.leaf [6, 11, 13, 14, 18, 22, 23, 26, 29, 32, 35, 37, 40, 44, 46])
      (.leaf [11, 14, 15, 19, 21, 24, 27, 29, 32, 36, 38, 40, 44, 47, 49])))
    (.node (.node (.leaf [6, 12, 13, 14, 18, 21, 22, 26, 28, 31, 34, 36, 39, 43, 45])
      (.leaf [10, 13, 14, 18, 20, 23, 26, 28, 31, 35, 37, 39, 43, 46, 48]))
    (.node (.leaf [9, 12, 13, 17, 19, 22, 25, 27, 30, 34, 36, 38, 42, 45, 47])
      (.leaf [16, 18, 22, 24, 26, 30, 32, 34, 38, 41, 43, 46, 49, 52, 55]))))))
    (.node (.node (.node (.node
    (.node (.leaf [7, 8, 8, 12, 16, 17, 20, 23, 25, 29, 31, 33, 37, 40, 42])
      (.leaf [8, 9, 12, 15, 17, 21, 23, 25, 29, 32, 34, 37, 40, 43, 46]))
    (.node (.leaf [7, 8, 11, 14, 16, 20, 22, 24, 28, 31, 33, 36, 39, 42, 45])
      (.leaf [9, 13, 14, 17, 21, 23, 26, 29, 31, 35, 37, 39, 43, 46, 48])))
    (.node (.node (.leaf [7, 8, 12, 13, 16, 20, 21, 24, 28, 30, 33, 36, 38, 42, 44])
      (.leaf [8, 12, 13, 16, 20, 22, 25, 28, 30, 34, 36, 38, 42, 45, 47]))
    (.node (.leaf [7, 11, 12, 15, 19, 21, 24, 27, 29, 33, 35, 37, 41, 44, 46])
      (.leaf [13, 15, 16, 20, 23, 25, 28, 31, 33, 37, 39, 41, 45, 48, 50]))))
    (.node (.node (.node (.leaf [7, 8, 12, 14, 16, 20, 22, 24, 28, 31, 32, 36, 39, 41, 44])
      (.leaf [8, 12, 14, 16, 20, 23, 24, 28, 31, 33, 36, 39, 41, 45, 47]))
    (.node (.leaf [7, 11, 13, 15, 19, 22, 23, 27, 30, 32, 35, 38, 40, 44, 46])
      (.leaf [12, 14, 15, 19, 22, 24, 27, 30, 32, 36, 38, 40, 44, 47, 49])))
    (.node (.node (.leaf [7, 12, 13, 14, 19, 21, 22, 26, 29, 31, 34, 37, 39, 43, 45])
      (.leaf [11, 13, 14, 18, 21, 23, 26, 29, 31, 35, 37, 39, 43, 46, 48]))
    (.node (.leaf [10, 12, 13, 17, 20, 22, 25, 28, 30, 34, 36, 38, 42, 45, 47])
      (.leaf [15, 17, 21, 23, 25, 29, 31, 33, 37, 40, 42, 45, 48, 51, 54])))))
    (.node (.node (.node
    (.node (.leaf [7, 8, 12, 15, 16, 20, 23, 24, 28, 31, 33, 36, 39, 42, 45])
      (.leaf [8, 12, 15, 16, 20, 23, 25, 28, 31, 34, 37, 39, 42, 46, 48]))
    (.node (.leaf [7, 11, 14, 15, 19, 22, 24, 27, 30, 33, 36, 38, 41, 45, 47])
      (.leaf [12, 14, 16, 20, 22, 25, 28, 30, 33, 37, 39, 41, 45, 48, 50])))
    (.node (.node (.leaf [7, 12, 13, 15, 19, 21, 23, 27, 29, 32, 35, 37, 40, 44, 46])
      (.leaf [11, 13, 15, 19, 21, 24, 27, 29, 32, 36, 38, 40, 44, 47, 49]))
    (.node (.leaf [10, 12, 14, 18, 20, 23, 26, 28, 31, 35, 37, 39, 43, 46, 48])
      (.leaf [14, 16, 20, 22, 24, 28, 30, 32, 36, 39, 41, 44, 47, 50, 53]))))
    (.node (.node (.node (.leaf [7, 12, 14, 15, 19, 22, 23, 27, 30, 32, 35, 38, 40, 44, 46])
      (.leaf [11, 14, 15, 19, 22, 24, 27, 30, 32, 36, 38, 40, 44, 47, 49]))
    (.node (.leaf [10, 13, 14, 18, 21, 23, 26, 29, 31, 35, 37, 39, 43, 46, 48])
      (.leaf [13, 15, 19, 21, 23, 27, 29, 31, 35, 38, 40, 43, 46, 49, 52])))
    (.node (.node (.leaf [11, 13, 14, 18, 20, 22, 26, 28, 30, 34, 36, 38, 42, 45, 47])
      (.leaf [12, 14, 18, 20, 22, 26, 28, 30, 34, 37, 39, 42, 45, 48, 51]))
    (.node (.leaf [11, 13, 17, 19, 21, 25, 27, 29, 33, 36, 38, 41, 44, 47, 50])
      (.leaf [19, 23, 25, 27, 31, 33, 35, 39, 42, 44, 47, 50, 53, 56, 1000000000]))))))))

private def bankIdx4 : Bank → ℕ
  | .left => 0
  | .right => 1

private def rem4Row (side : Bank) (S : ℕ) : List ℕ :=
  RowBT4.get 7 rem4Tree (bankIdx4 side * 64 + S)

/-- Exact DP remainder `rem4Cost side S r` (`r ≤ 14`) for the capacity-`4` cost lower bound on
`n ≤ 20` people. -/
def rem4Cost (side : Bank) (S r : ℕ) : ℕ :=
  (rem4Row side S).getD r 0

/-! ### 6-Bit Fast-Person Bitmasks and Row-Zipped Verification -/

/-- Fast bitmask of the fastest 6 people `{0, 1, 2, 3, 4, 5}` present on `u.left` (in `0..63`). -/
def fastMask6 {n : ℕ} (u : BridgeState n) : ℕ :=
  (if h0 : 0 < n then if (⟨0, h0⟩ : Fin n) ∈ u.left then 1 else 0 else 0) +
  (if h1 : 1 < n then if (⟨1, h1⟩ : Fin n) ∈ u.left then 2 else 0 else 0) +
  (if h2 : 2 < n then if (⟨2, h2⟩ : Fin n) ∈ u.left then 4 else 0 else 0) +
  (if h3 : 3 < n then if (⟨3, h3⟩ : Fin n) ∈ u.left then 8 else 0 else 0) +
  (if h4 : 4 < n then if (⟨4, h4⟩ : Fin n) ∈ u.left then 16 else 0 else 0) +
  (if h5 : 5 < n then if (⟨5, h5⟩ : Fin n) ∈ u.left then 32 else 0 else 0)

theorem fastMask6_def {n : ℕ} (u : BridgeState n) :
    fastMask6 u =
      (if h0 : 0 < n then if (⟨0, h0⟩ : Fin n) ∈ u.left then 1 else 0 else 0) +
      (if h1 : 1 < n then if (⟨1, h1⟩ : Fin n) ∈ u.left then 2 else 0 else 0) +
      (if h2 : 2 < n then if (⟨2, h2⟩ : Fin n) ∈ u.left then 4 else 0 else 0) +
      (if h3 : 3 < n then if (⟨3, h3⟩ : Fin n) ∈ u.left then 8 else 0 else 0) +
      (if h4 : 4 < n then if (⟨4, h4⟩ : Fin n) ∈ u.left then 16 else 0 else 0) +
      (if h5 : 5 < n then if (⟨5, h5⟩ : Fin n) ∈ u.left then 32 else 0 else 0) := by
  rfl

theorem fastMask6_lt {n : ℕ} (u : BridgeState n) : fastMask6 u < 64 := by
  rw [fastMask6_def]
  split_ifs <;> omega

private def pop6 (m : ℕ) : ℕ :=
  (if m % 2 = 1 then 1 else 0) + (if (m / 2) % 2 = 1 then 1 else 0) +
  (if (m / 4) % 2 = 1 then 1 else 0) + (if (m / 8) % 2 = 1 then 1 else 0) +
  (if (m / 16) % 2 = 1 then 1 else 0) + (if (m / 32) % 2 = 1 then 1 else 0)

private def maxFast6 (m : ℕ) : ℕ :=
  if (m / 32) % 2 = 1 then 6 else if (m / 16) % 2 = 1 then 5
  else if (m / 8) % 2 = 1 then 4 else if (m / 4) % 2 = 1 then 3
  else if (m / 2) % 2 = 1 then 2 else if m % 2 = 1 then 1 else 0

private def bitAnd6 (a b : ℕ) : ℕ :=
  (if a % 2 = 1 ∧ b % 2 = 1 then 1 else 0) +
  (if (a / 2) % 2 = 1 ∧ (b / 2) % 2 = 1 then 2 else 0) +
  (if (a / 4) % 2 = 1 ∧ (b / 4) % 2 = 1 then 4 else 0) +
  (if (a / 8) % 2 = 1 ∧ (b / 8) % 2 = 1 then 8 else 0) +
  (if (a / 16) % 2 = 1 ∧ (b / 16) % 2 = 1 then 16 else 0) +
  (if (a / 32) % 2 = 1 ∧ (b / 32) % 2 = 1 then 32 else 0)

private def bitXor6 (a b : ℕ) : ℕ :=
  (if a % 2 ≠ b % 2 then 1 else 0) + (if (a / 2) % 2 ≠ (b / 2) % 2 then 2 else 0) +
  (if (a / 4) % 2 ≠ (b / 4) % 2 then 4 else 0) + (if (a / 8) % 2 ≠ (b / 8) % 2 then 8 else 0) +
  (if (a / 16) % 2 ≠ (b / 16) % 2 then 16 else 0) +
  (if (a / 32) % 2 ≠ (b / 32) % 2 then 32 else 0)

private def zipCheckLeft4 (kU maxF : ℕ) : ℕ → ℕ → List ℕ → List ℕ → Bool
  | 0, _, _, _ => true
  | _ + 1, _, [], _ => false
  | _ + 1, _, _, [] => false
  | n + 1, r, a :: as, b :: bs =>
    let g := if kU == 0 then maxF
      else if (r % 4 == 1 && (kU == 2 || kU == 3)) || (r % 4 == 2 && kU == 3) then 8 else 7
    Nat.ble a (g + b) && zipCheckLeft4 kU maxF n (r + 1) as bs

private def zipCheckRight4 (g : ℕ) : ℕ → List ℕ → List ℕ → Bool
  | 0, _, _ => true
  | _ + 1, [], _ => false
  | _ + 1, _, [] => false
  | n + 1, a :: as, b :: bs => Nat.ble a (g + b) && zipCheckRight4 g n as bs

private def checkSide0S4 (S : ℕ) : Bool :=
  let rowCur := rem4Row .left S
  (List.range 64).all fun mask ↦
    if bitAnd6 mask S != mask then true
    else
      let kS := pop6 mask
      let rowNext := rem4Row .right (bitXor6 S mask)
      (List.range 5).all fun kU ↦
        if !(1 ≤ kS + kU && kS + kU ≤ 4) then true
        else zipCheckLeft4 kU (maxFast6 mask) (15 - kU) kU (rowCur.drop kU) rowNext

private def checkSide1S4 (S : ℕ) : Bool :=
  let rowCur := rem4Row .right S
  (List.range 64).all fun mask ↦
    if bitAnd6 mask (bitXor6 63 S) != mask then true
    else
      let kS := pop6 mask
      let rowNext := rem4Row .left (bitXor6 S mask)
      (List.range 5).all fun kU ↦
        if !(1 ≤ kS + kU && kS + kU ≤ 4) then true
        else zipCheckRight4 (if kU == 0 then maxFast6 mask else 7) (15 - kU)
          rowCur (rowNext.drop kU)

private lemma ok0_4 : (List.range 64).all checkSide0S4 = true := by decide

private lemma ok1_4 : (List.range 64).all checkSide1S4 = true := by decide

private lemma getD_drop4 (xs : List ℕ) (k t : ℕ) :
    (xs.drop k).getD t 0 = xs.getD (k + t) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

private lemma zipCheckLeft4_ok (kU maxF : ℕ) :
    ∀ (n r : ℕ) (xs ys : List ℕ),
      zipCheckLeft4 kU maxF n r xs ys = true → ∀ t < n,
        xs.getD t 0 ≤
          (if kU = 0 then maxF
           else 7 + if ((r + t) % 4 = 1 ∧ (kU = 2 ∨ kU = 3)) ∨
             ((r + t) % 4 = 2 ∧ kU = 3) then 1 else 0) + ys.getD t 0 := by
  intro n
  induction n with
  | zero => intro r xs ys _ t ht; omega
  | succ n ih =>
    intro r xs ys h t ht
    rcases xs with _ | ⟨a, as⟩
    · simp [zipCheckLeft4] at h
    · rcases ys with _ | ⟨b, bs⟩
      · simp [zipCheckLeft4] at h
      · simp only [zipCheckLeft4, Bool.and_eq_true, Nat.ble_eq] at h
        rcases t with _ | t
        · simp only [List.getD_cons_zero, Nat.add_zero]
          have h1 := h.1
          by_cases hk0 : kU = 0
          · simp_all
          · by_cases hmod : (r % 4 = 1 ∧ (kU = 2 ∨ kU = 3)) ∨ (r % 4 = 2 ∧ kU = 3)
            · simp_all
            · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, hk0, ↓reduceIte] at h1
              simp only [hk0, ↓reduceIte, hmod] at h1 ⊢
              omega
        · have hsub := ih (r + 1) as bs h.2 t (by omega)
          have hidx : r + (t + 1) = r + 1 + t := by omega
          simpa [List.getD_cons_succ, hidx] using hsub

private lemma zipCheckRight4_ok (g : ℕ) :
    ∀ (n : ℕ) (xs ys : List ℕ),
      zipCheckRight4 g n xs ys = true → ∀ t < n, xs.getD t 0 ≤ g + ys.getD t 0 := by
  intro n
  induction n with
  | zero => intro xs ys _ t ht; omega
  | succ n ih =>
    intro xs ys h t ht
    rcases xs with _ | ⟨a, as⟩
    · simp [zipCheckRight4] at h
    · rcases ys with _ | ⟨b, bs⟩
      · simp [zipCheckRight4] at h
      · simp only [zipCheckRight4, Bool.and_eq_true, Nat.ble_eq] at h
        rcases t with _ | t
        · simpa using h.1
        · simpa [List.getD_cons_succ] using ih as bs h.2 t (by omega)

private lemma bitXor6_lt64 (a b : ℕ) : bitXor6 a b < 64 := by
  dsimp [bitXor6]
  split_ifs <;> omega

private lemma validStep4_left {S r mask kU : ℕ}
    (hS : S < 64) (hr : r ≤ 14) (hmask : mask < 64) (hkU : kU ≤ 4)
    (hokMask : bitAnd6 mask S = mask)
    (hkMin : 1 ≤ pop6 mask + kU) (hkMax : pop6 mask + kU ≤ 4) (hle : kU ≤ r) :
    rem4Cost .left S r ≤
      (if kU = 0 then maxFast6 mask
       else 7 + if (r % 4 = 1 ∧ (kU = 2 ∨ kU = 3)) ∨ (r % 4 = 2 ∧ kU = 3) then 1 else 0) +
        rem4Cost .right (bitXor6 S mask) (r - kU) := by
  have h0 := List.all_eq_true.mp ok0_4 S (List.mem_range.mpr hS)
  dsimp only [checkSide0S4] at h0
  have hm := List.all_eq_true.mp h0 mask (List.mem_range.mpr hmask)
  have hm' : ((List.range 5).all fun kU ↦
      if !(1 ≤ pop6 mask + kU && pop6 mask + kU ≤ 4) then true
      else zipCheckLeft4 kU (maxFast6 mask) (15 - kU) kU
        ((rem4Row .left S).drop kU) (rem4Row .right (bitXor6 S mask))) = true := by
    have hpre : (bitAnd6 mask S != mask) = false := by simp [hokMask]
    simpa [hpre] using hm
  have hk : zipCheckLeft4 kU (maxFast6 mask) (15 - kU) kU
      ((rem4Row .left S).drop kU) (rem4Row .right (bitXor6 S mask)) = true := by
    have hpre : (!(decide (1 ≤ pop6 mask + kU) && decide (pop6 mask + kU ≤ 4))) = false := by
      simp only [Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hkMin, hkMax⟩
    simpa [hpre] using List.all_eq_true.mp hm' kU (List.mem_range.mpr (by omega))
  have hzip := zipCheckLeft4_ok kU (maxFast6 mask) (15 - kU) kU
    ((rem4Row .left S).drop kU) (rem4Row .right (bitXor6 S mask)) hk (r - kU) (by omega)
  rw [getD_drop4] at hzip
  have hr1 : kU + (r - kU) = r := by omega
  rw [hr1] at hzip
  dsimp only [rem4Cost]
  simpa [hr1] using hzip

private lemma validStep4_right {S r mask kU : ℕ}
    (hS : S < 64) (hr : r + kU ≤ 14) (hmask : mask < 64) (hkU : kU ≤ 4)
    (hokMask : bitAnd6 mask (bitXor6 63 S) = mask)
    (hkMin : 1 ≤ pop6 mask + kU) (hkMax : pop6 mask + kU ≤ 4) :
    rem4Cost .right S r ≤
      (if kU = 0 then maxFast6 mask else 7) +
        rem4Cost .left (bitXor6 S mask) (r + kU) := by
  have h1 := List.all_eq_true.mp ok1_4 S (List.mem_range.mpr hS)
  dsimp only [checkSide1S4] at h1
  have hm := List.all_eq_true.mp h1 mask (List.mem_range.mpr hmask)
  have hm' : ((List.range 5).all fun kU ↦
      if !(1 ≤ pop6 mask + kU && pop6 mask + kU ≤ 4) then true
      else zipCheckRight4 (if kU == 0 then maxFast6 mask else 7) (15 - kU)
        (rem4Row .right S) ((rem4Row .left (bitXor6 S mask)).drop kU)) = true := by
    have hpre : (bitAnd6 mask (bitXor6 63 S) != mask) = false := by simp [hokMask]
    simpa [hpre] using hm
  have hk : zipCheckRight4 (if kU == 0 then maxFast6 mask else 7) (15 - kU)
      (rem4Row .right S) ((rem4Row .left (bitXor6 S mask)).drop kU) = true := by
    have hpre : (!(decide (1 ≤ pop6 mask + kU) && decide (pop6 mask + kU ≤ 4))) = false := by
      simp only [Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hkMin, hkMax⟩
    simpa [hpre] using List.all_eq_true.mp hm' kU (List.mem_range.mpr (by omega))
  have hzip := zipCheckRight4_ok (if kU == 0 then maxFast6 mask else 7) (15 - kU)
    (rem4Row .right S) ((rem4Row .left (bitXor6 S mask)).drop kU) hk r (by omega)
  rw [getD_drop4] at hzip
  have hr1 : kU + r = r + kU := by omega
  rw [hr1] at hzip
  dsimp only [rem4Cost]
  simpa using hzip

private def stepFastMask6 {n : ℕ} (A : Finset (Fin n)) : ℕ :=
  (if h0 : 0 < n then if (⟨0, h0⟩ : Fin n) ∈ A then 1 else 0 else 0) +
  (if h1 : 1 < n then if (⟨1, h1⟩ : Fin n) ∈ A then 2 else 0 else 0) +
  (if h2 : 2 < n then if (⟨2, h2⟩ : Fin n) ∈ A then 4 else 0 else 0) +
  (if h3 : 3 < n then if (⟨3, h3⟩ : Fin n) ∈ A then 8 else 0 else 0) +
  (if h4 : 4 < n then if (⟨4, h4⟩ : Fin n) ∈ A then 16 else 0 else 0) +
  (if h5 : 5 < n then if (⟨5, h5⟩ : Fin n) ∈ A then 32 else 0 else 0)

private lemma stepFastMask6_lt {n : ℕ} (A : Finset (Fin n)) : stepFastMask6 A < 64 := by
  dsimp [stepFastMask6]
  split_ifs <;> omega

private def bitHex (b0 b1 b2 b3 b4 b5 : Bool) : ℕ :=
  (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
  (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0)

private lemma bitHex_bits (b0 b1 b2 b3 b4 b5 : Bool) :
    bitHex b0 b1 b2 b3 b4 b5 % 2 = (if b0 then 1 else 0) ∧
    (bitHex b0 b1 b2 b3 b4 b5 / 2) % 2 = (if b1 then 1 else 0) ∧
    (bitHex b0 b1 b2 b3 b4 b5 / 4) % 2 = (if b2 then 1 else 0) ∧
    (bitHex b0 b1 b2 b3 b4 b5 / 8) % 2 = (if b3 then 1 else 0) ∧
    (bitHex b0 b1 b2 b3 b4 b5 / 16) % 2 = (if b4 then 1 else 0) ∧
    (bitHex b0 b1 b2 b3 b4 b5 / 32) % 2 = (if b5 then 1 else 0) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma bitXor6_bitHex (b0 b1 b2 b3 b4 b5 a0 a1 a2 a3 a4 a5 : Bool) :
    bitXor6 (bitHex b0 b1 b2 b3 b4 b5) (bitHex a0 a1 a2 a3 a4 a5) =
      bitHex (bne b0 a0) (bne b1 a1) (bne b2 a2) (bne b3 a3) (bne b4 a4) (bne b5 a5) := by
  obtain ⟨hb0, hb1, hb2, hb3, hb4, hb5⟩ := bitHex_bits b0 b1 b2 b3 b4 b5
  obtain ⟨ha0, ha1, ha2, ha3, ha4, ha5⟩ := bitHex_bits a0 a1 a2 a3 a4 a5
  dsimp only [bitXor6]
  rw [hb0, hb1, hb2, hb3, hb4, hb5, ha0, ha1, ha2, ha3, ha4, ha5]
  have e0 : (if (if b0 then 1 else 0) ≠ (if a0 then 1 else 0) then 1 else 0) =
      if bne b0 a0 then 1 else 0 := by cases b0 <;> cases a0 <;> rfl
  have e1 : (if (if b1 then 1 else 0) ≠ (if a1 then 1 else 0) then 2 else 0) =
      if bne b1 a1 then 2 else 0 := by cases b1 <;> cases a1 <;> rfl
  have e2 : (if (if b2 then 1 else 0) ≠ (if a2 then 1 else 0) then 4 else 0) =
      if bne b2 a2 then 4 else 0 := by cases b2 <;> cases a2 <;> rfl
  have e3 : (if (if b3 then 1 else 0) ≠ (if a3 then 1 else 0) then 8 else 0) =
      if bne b3 a3 then 8 else 0 := by cases b3 <;> cases a3 <;> rfl
  have e4 : (if (if b4 then 1 else 0) ≠ (if a4 then 1 else 0) then 16 else 0) =
      if bne b4 a4 then 16 else 0 := by cases b4 <;> cases a4 <;> rfl
  have e5 : (if (if b5 then 1 else 0) ≠ (if a5 then 1 else 0) then 32 else 0) =
      if bne b5 a5 then 32 else 0 := by cases b5 <;> cases a5 <;> rfl
  rw [e0, e1, e2, e3, e4, e5]
  rfl

private lemma bitAnd6_bitHex (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : Bool) :
    bitAnd6 (bitHex a0 a1 a2 a3 a4 a5) (bitHex b0 b1 b2 b3 b4 b5) =
      bitHex (a0 && b0) (a1 && b1) (a2 && b2) (a3 && b3) (a4 && b4) (a5 && b5) := by
  obtain ⟨ha0, ha1, ha2, ha3, ha4, ha5⟩ := bitHex_bits a0 a1 a2 a3 a4 a5
  obtain ⟨hb0, hb1, hb2, hb3, hb4, hb5⟩ := bitHex_bits b0 b1 b2 b3 b4 b5
  dsimp only [bitAnd6]
  rw [ha0, ha1, ha2, ha3, ha4, ha5, hb0, hb1, hb2, hb3, hb4, hb5]
  have e0 : (if (if a0 then 1 else 0) = 1 ∧ (if b0 then 1 else 0) = 1 then 1 else 0) =
      if a0 && b0 then 1 else 0 := by cases a0 <;> cases b0 <;> rfl
  have e1 : (if (if a1 then 1 else 0) = 1 ∧ (if b1 then 1 else 0) = 1 then 2 else 0) =
      if a1 && b1 then 2 else 0 := by cases a1 <;> cases b1 <;> rfl
  have e2 : (if (if a2 then 1 else 0) = 1 ∧ (if b2 then 1 else 0) = 1 then 4 else 0) =
      if a2 && b2 then 4 else 0 := by cases a2 <;> cases b2 <;> rfl
  have e3 : (if (if a3 then 1 else 0) = 1 ∧ (if b3 then 1 else 0) = 1 then 8 else 0) =
      if a3 && b3 then 8 else 0 := by cases a3 <;> cases b3 <;> rfl
  have e4 : (if (if a4 then 1 else 0) = 1 ∧ (if b4 then 1 else 0) = 1 then 16 else 0) =
      if a4 && b4 then 16 else 0 := by cases a4 <;> cases b4 <;> rfl
  have e5 : (if (if a5 then 1 else 0) = 1 ∧ (if b5 then 1 else 0) = 1 then 32 else 0) =
      if a5 && b5 then 32 else 0 := by cases a5 <;> cases b5 <;> rfl
  rw [e0, e1, e2, e3, e4, e5]
  rfl

private lemma bitXor6_63_bitHex (b0 b1 b2 b3 b4 b5 : Bool) :
    bitXor6 63 (bitHex b0 b1 b2 b3 b4 b5) = bitHex (!b0) (!b1) (!b2) (!b3) (!b4) (!b5) := by
  have h63 : (63 : ℕ) = bitHex true true true true true true := rfl
  rw [h63, bitXor6_bitHex]
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl

private lemma bool_sdiff_eq6 (b a : Bool) (h : a = true → b = true) :
    (b && !a) = bne b a ∧ (a && b) = a := by cases b <;> cases a <;> simp_all

private lemma bool_union_eq6 (b a : Bool) (h : a = true → b = false) :
    (b || a) = bne b a ∧ (a && !b) = a := by cases b <;> cases a <;> simp_all

private def memBit6 {n : ℕ} (k : ℕ) (s : Finset (Fin n)) : Bool :=
  if h : k < n then decide ((⟨k, h⟩ : Fin n) ∈ s) else false

private lemma memBit6_sdiff {n : ℕ} (k : ℕ) (L A : Finset (Fin n)) :
    memBit6 k (L \ A) = (memBit6 k L && !(memBit6 k A)) := by
  by_cases h : k < n <;> simp [memBit6, h, Finset.mem_sdiff]

private lemma memBit6_union {n : ℕ} (k : ℕ) (L A : Finset (Fin n)) :
    memBit6 k (L ∪ A) = (memBit6 k L || memBit6 k A) := by
  by_cases h : k < n <;> simp [memBit6, h, Finset.mem_union]

private lemma fastMask6_eq_bitHex {n : ℕ} (u : BridgeState n) :
    fastMask6 u = bitHex (memBit6 0 u.left) (memBit6 1 u.left) (memBit6 2 u.left)
      (memBit6 3 u.left) (memBit6 4 u.left) (memBit6 5 u.left) := by
  simp only [fastMask6_def, bitHex, memBit6]
  congr 1
  · congr 1
    · congr 1
      · congr 1
        · congr 1
          · split_ifs <;> simp_all
          · split_ifs <;> simp_all
        · split_ifs <;> simp_all
      · split_ifs <;> simp_all
    · split_ifs <;> simp_all
  · split_ifs <;> simp_all

private lemma stepFastMask6_eq_bitHex {n : ℕ} (A : Finset (Fin n)) :
    stepFastMask6 A = bitHex (memBit6 0 A) (memBit6 1 A) (memBit6 2 A)
      (memBit6 3 A) (memBit6 4 A) (memBit6 5 A) := by
  simp only [stepFastMask6, bitHex, memBit6]
  congr 1
  · congr 1
    · congr 1
      · congr 1
        · congr 1
          · split_ifs <;> simp_all
          · split_ifs <;> simp_all
        · split_ifs <;> simp_all
      · split_ifs <;> simp_all
    · split_ifs <;> simp_all
  · split_ifs <;> simp_all

private lemma memBit6_subset_imp {n : ℕ} {A L : Finset (Fin n)} (hsub : A ⊆ L) (k : ℕ) :
    memBit6 k A = true → memBit6 k L = true := by
  intro ha
  simp only [memBit6] at ha ⊢
  split_ifs at ha ⊢ with h
  exact decide_eq_true (hsub (of_decide_eq_true ha))

private lemma memBit6_compl_imp {n : ℕ} {A L : Finset (Fin n)} (hsub : A ⊆ Lᶜ) (k : ℕ) :
    memBit6 k A = true → memBit6 k L = false := by
  intro ha
  simp only [memBit6] at ha ⊢
  split_ifs at ha ⊢ with h
  exact decide_eq_false (Finset.mem_compl.mp (hsub (of_decide_eq_true ha)))

private lemma fastMask6_sdiff {n : ℕ} {L A : Finset (Fin n)} (hsub : A ⊆ L) :
    fastMask6 (⟨L \ A, .right⟩ : BridgeState n) =
      bitXor6 (fastMask6 ⟨L, .left⟩) (stepFastMask6 A) ∧
    bitAnd6 (stepFastMask6 A) (fastMask6 ⟨L, .left⟩) = stepFastMask6 A := by
  have h0 := bool_sdiff_eq6 (memBit6 0 L) (memBit6 0 A) (memBit6_subset_imp hsub 0)
  have h1 := bool_sdiff_eq6 (memBit6 1 L) (memBit6 1 A) (memBit6_subset_imp hsub 1)
  have h2 := bool_sdiff_eq6 (memBit6 2 L) (memBit6 2 A) (memBit6_subset_imp hsub 2)
  have h3 := bool_sdiff_eq6 (memBit6 3 L) (memBit6 3 A) (memBit6_subset_imp hsub 3)
  have h4 := bool_sdiff_eq6 (memBit6 4 L) (memBit6 4 A) (memBit6_subset_imp hsub 4)
  have h5 := bool_sdiff_eq6 (memBit6 5 L) (memBit6 5 A) (memBit6_subset_imp hsub 5)
  rw [fastMask6_eq_bitHex, fastMask6_eq_bitHex, stepFastMask6_eq_bitHex]
  simp only [memBit6_sdiff]
  rw [h0.1, h1.1, h2.1, h3.1, h4.1, h5.1, bitXor6_bitHex, bitAnd6_bitHex,
    h0.2, h1.2, h2.2, h3.2, h4.2, h5.2]
  exact ⟨rfl, rfl⟩

private lemma fastMask6_union {n : ℕ} {L A : Finset (Fin n)} (hsub : A ⊆ Lᶜ) :
    fastMask6 (⟨L ∪ A, .left⟩ : BridgeState n) =
      bitXor6 (fastMask6 ⟨L, .right⟩) (stepFastMask6 A) ∧
    bitAnd6 (stepFastMask6 A) (bitXor6 63 (fastMask6 ⟨L, .right⟩)) = stepFastMask6 A := by
  have h0 := bool_union_eq6 (memBit6 0 L) (memBit6 0 A) (memBit6_compl_imp hsub 0)
  have h1 := bool_union_eq6 (memBit6 1 L) (memBit6 1 A) (memBit6_compl_imp hsub 1)
  have h2 := bool_union_eq6 (memBit6 2 L) (memBit6 2 A) (memBit6_compl_imp hsub 2)
  have h3 := bool_union_eq6 (memBit6 3 L) (memBit6 3 A) (memBit6_compl_imp hsub 3)
  have h4 := bool_union_eq6 (memBit6 4 L) (memBit6 4 A) (memBit6_compl_imp hsub 4)
  have h5 := bool_union_eq6 (memBit6 5 L) (memBit6 5 A) (memBit6_compl_imp hsub 5)
  rw [fastMask6_eq_bitHex, fastMask6_eq_bitHex, stepFastMask6_eq_bitHex]
  simp only [memBit6_union]
  rw [h0.1, h1.1, h2.1, h3.1, h4.1, h5.1, bitXor6_bitHex, bitXor6_63_bitHex, bitAnd6_bitHex,
    h0.2, h1.2, h2.2, h3.2, h4.2, h5.2]
  exact ⟨rfl, rfl⟩

private lemma pop6_bitHex (b0 b1 b2 b3 b4 b5 : Bool) :
    pop6 (bitHex b0 b1 b2 b3 b4 b5) =
      (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) +
      (if b3 then 1 else 0) + (if b4 then 1 else 0) + (if b5 then 1 else 0) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl

private lemma pop6_stepFastMask6 {n : ℕ} (A : Finset (Fin n)) :
    pop6 (stepFastMask6 A) = (A.filter (fun i : Fin n ↦ i.val < 6)).card := by
  have hbij : (A.filter (fun i : Fin n ↦ i.val < 6)).card =
      ((Finset.range 6).filter (fun k ↦ memBit6 k A = true)).card := by
    refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨hi.2, by simp [memBit6, i.isLt, hi.1]⟩
    · intro a _ b _ hab
      exact Fin.ext hab
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_range] at hk
      have hkn : k < n := by
        by_contra hnot
        simp [memBit6, hnot] at hk
      exact ⟨⟨k, hkn⟩, Finset.mem_filter.mpr ⟨by simpa [memBit6, hkn] using hk.2, hk.1⟩, rfl⟩
  rw [hbij, Finset.card_filter, stepFastMask6_eq_bitHex, pop6_bitHex]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.add_assoc]

private lemma card_split_fast6 {n : ℕ} (A : Finset (Fin n)) :
    pop6 (stepFastMask6 A) + (stepSlowSet 6 A).card = A.card := by
  have hslow : (stepSlowSet 6 A).card = (A.filter (fun i : Fin n ↦ 6 ≤ i.val)).card := by
    rw [stepSlowSet_def]
    exact Finset.card_image_of_injective _ strictMono_crossingTime.injective
  have hcongr : A.filter (fun i : Fin n ↦ ¬ i.val < 6) =
      A.filter (fun i : Fin n ↦ 6 ≤ i.val) := by
    ext i
    simp only [Finset.mem_filter, not_lt]
  rw [pop6_stepFastMask6, hslow, ← hcongr,
    Finset.card_filter_add_card_filter_not (fun i : Fin n ↦ i.val < 6)]

private lemma maxFast6_bitHex (b0 b1 b2 b3 b4 b5 : Bool) :
    maxFast6 (bitHex b0 b1 b2 b3 b4 b5) =
      if b5 then 6 else if b4 then 5 else if b3 then 4
      else if b2 then 3 else if b1 then 2 else if b0 then 1 else 0 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl

private lemma maxFast6_le_moveCost {n : ℕ} (A : Finset (Fin n)) :
    maxFast6 (stepFastMask6 A) ≤ moveCost A := by
  rw [stepFastMask6_eq_bitHex, maxFast6_bitHex]
  have hmem : ∀ (k : ℕ), memBit6 k A = true → k + 1 ≤ moveCost A := by
    intro k hk
    simp only [memBit6] at hk
    split_ifs at hk with hkn
    have hle := crossingTime_le_moveCost (of_decide_eq_true hk)
    rw [crossingTime_def] at hle
    exact hle
  split_ifs with h5 h4 h3 h2 h1 h0
  · exact hmem 5 h5
  · exact hmem 4 h4
  · exact hmem 3 h3
  · exact hmem 2 h2
  · exact hmem 1 h1
  · exact hmem 0 h0
  · omega

/-! ### Refined Capacity-4 Removal Bound `normStride_four_sdiff_le` -/

private lemma filter_gt_card_le_index4 {s : Finset ℕ} {i : ℕ} (hi : i < (descList s).length)
    {y : ℕ} (hy : (descList s)[i] ≤ y) :
    (s.filter (fun x ↦ y < x)).card ≤ i := by
  have hmaps : ∀ x ∈ s.filter (fun x ↦ y < x), (descList s).idxOf x ∈ Finset.range i := by
    intro x hx
    rw [Finset.mem_filter] at hx
    have hlt_len : (descList s).idxOf x < (descList s).length :=
      List.idxOf_lt_length_of_mem (mem_descList.mpr hx.1)
    have hget : (descList s)[(descList s).idxOf x]'hlt_len = x := List.getElem_idxOf hlt_len
    rw [Finset.mem_range]
    by_contra! hle
    rcases eq_or_lt_of_le hle with rfl | hlt_idx
    · omega
    · have hanti := List.pairwise_iff_getElem.mp (descList_pairwise_gt s) i
        ((descList s).idxOf x) hi hlt_len hlt_idx
      omega
  have hinj : Set.InjOn (fun x ↦ (descList s).idxOf x) ↑(s.filter (fun x ↦ y < x)) := by
    intro a ha b hb hab
    have ha_lt : (descList s).idxOf a < (descList s).length :=
      List.idxOf_lt_length_of_mem (mem_descList.mpr (Finset.mem_filter.mp ha).1)
    have hb_lt : (descList s).idxOf b < (descList s).length :=
      List.idxOf_lt_length_of_mem (mem_descList.mpr (Finset.mem_filter.mp hb).1)
    calc
      a = (descList s)[(descList s).idxOf a]'ha_lt := (List.getElem_idxOf ha_lt).symm
      _ = (descList s)[(descList s).idxOf b]'hb_lt := by simp [hab]
      _ = b := List.getElem_idxOf hb_lt
  simpa using Finset.card_le_card_of_injOn (fun x ↦ (descList s).idxOf x) hmaps hinj

private lemma filter_ge_card_le_index4 {s : Finset ℕ} {i : ℕ} (hi : i < (descList s).length)
    {y : ℕ} (hy : (descList s)[i] ≤ y) :
    (s.filter (fun x ↦ y ≤ x)).card ≤ i + 1 := by
  have hsub : s.filter (fun x ↦ y ≤ x) ⊆ s.filter (fun x ↦ y < x) ∪ {y} := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
    rcases eq_or_lt_of_le hx.2 with rfl | hlt
    · exact Or.inr rfl
    · exact Or.inl ⟨hx.1, hlt⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (s.filter (fun x ↦ y < x)) {y}
  have h3 := filter_gt_card_le_index4 hi hy
  simp only [Finset.card_singleton] at h2
  omega

private lemma normStride_four_sdiff_le {U D : Finset ℕ}
    (hsub : D ⊆ U) (hD : D.Nonempty) (hcard : D.card ≤ 4) (hU : ∀ x ∈ U, 7 ≤ x) :
    let extra : ℤ :=
      if (U.card % 4 = 1 ∧ (D.card = 2 ∨ D.card = 3)) ∨
         (U.card % 4 = 2 ∧ D.card = 3) then 1 else 0
    normStride 4 7 U + 7 + extra ≤ (D.max' hD : ℤ) + normStride 4 7 (U \ D) := by
  intro extra
  by_cases hcase : (U.card % 4 = 1 ∧ (D.card = 2 ∨ D.card = 3)) ∨ (U.card % 4 = 2 ∧ D.card = 3)
  · have hex : extra = 1 := ite_eq_left_iff.mpr (fun h ↦ absurd hcase h)
    set U' := U \ D
    have hdisj : Disjoint U' D := disjoint_sdiff_self_left
    have hunion : U' ∪ D = U := Finset.sdiff_union_of_subset hsub
    have hcard_sum : U.card = U'.card + D.card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have hDleU : D.card ≤ U.card := Finset.card_le_card hsub
    set q := U.card / 4
    have hq_pos : 1 ≤ q := by omega
    have hceilU : ceilDiv U.card 4 = q + 1 := by rw [ceilDiv_def]; omega
    have hceilU' : ceilDiv U'.card 4 = q := by rw [ceilDiv_def]; omega
    set d0 := D.max' hD
    let val : ℕ → ℕ := fun idx ↦ match idx with | 0 => d0 | m + 1 => strideNth 4 U' m
    set jStar := ((Finset.range q).filter (fun m ↦ d0 < strideNth 4 U' m)).card
    have hanti : ∀ a b, a < q → b < q → a < b → strideNth 4 U' b < strideNth 4 U' a := by
      intro a b ha hb hab
      rw [strideNth_eq (hceilU'.symm ▸ hb), strideNth_eq (hceilU'.symm ▸ ha)]
      exact List.pairwise_iff_getElem.mp (descList_pairwise_gt U') (a * 4) (b * 4)
        (by rw [length_descList]; exact mul_lt_of_lt_ceilDiv (hceilU'.symm ▸ ha))
        (by rw [length_descList]; exact mul_lt_of_lt_ceilDiv (hceilU'.symm ▸ hb)) (by omega)
    have hmem_filter : ∀ m < q, (d0 < strideNth 4 U' m) ↔ m < jStar := by
      intro m hm
      have hsub_eq :
          (Finset.range q).filter (fun m ↦ d0 < strideNth 4 U' m) = Finset.range jStar := by
        ext t
        rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
        by_cases ht : t < q
        · constructor
          · intro hpt
            have hsub_r : Finset.range (t + 1) ⊆
                (Finset.range q).filter (fun m ↦ d0 < strideNth 4 U' m) := by
              intro s hs
              rw [Finset.mem_range] at hs
              rw [Finset.mem_filter, Finset.mem_range]
              refine ⟨by omega, ?_⟩
              rcases eq_or_lt_of_le (Nat.le_of_lt_succ hs) with rfl | hst
              · exact hpt.2
              · exact lt_trans hpt.2 (hanti s t (by omega) ht hst)
            simpa using Finset.card_le_card hsub_r
          · intro hlt
            refine ⟨ht, ?_⟩
            by_contra! hle
            have hsub_r :
                (Finset.range q).filter (fun m ↦ d0 < strideNth 4 U' m) ⊆ Finset.range t := by
              intro s hs
              rw [Finset.mem_filter, Finset.mem_range] at hs
              rw [Finset.mem_range]
              by_contra! hts
              rcases eq_or_lt_of_le hts with rfl | hts'
              · omega
              · have := hanti t s ht hs.1 hts'
                omega
            have hcard_r := Finset.card_le_card hsub_r
            rw [Finset.card_range] at hcard_r
            omega
        · constructor
          · intro h; omega
          · intro h
            have hjle : jStar ≤ q := le_trans (Finset.card_filter_le _ _) (by simp)
            omega
      have hiff :
          m ∈ (Finset.range q).filter (fun m ↦ d0 < strideNth 4 U' m) ↔
            m ∈ Finset.range jStar := by
        rw [hsub_eq]
      simpa [hm] using hiff
    have hjStar_le : jStar ≤ q := le_trans (Finset.card_filter_le _ _) (by simp)
    let slot : ℕ → ℕ := fun j ↦ if j < jStar then j + 1 else if j = jStar then 0 else j
    have hinj : Set.InjOn slot (Finset.range (q + 1)) := by
      intro a _ b _ hab
      dsimp [slot] at hab
      split_ifs at hab <;> omega
    let target : Finset ℕ := insert 0 ((Finset.range q).image (· + 1))
    have hmaps : (Finset.range (q + 1)).image slot ⊆ target := by
      intro x hx
      rw [Finset.mem_image] at hx
      rcases hx with ⟨j, hj, rfl⟩
      rw [Finset.mem_range] at hj
      dsimp [slot, target]
      split_ifs with h1 h2
      · exact Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩)
      · exact Finset.mem_insert_self 0 _
      · exact Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩)
    have hle_slot : ∀ j ∈ Finset.range (q + 1), strideNth 4 U j ≤ val (slot j) := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [strideNth_eq (hceilU.symm ▸ hj)]
      by_cases hj1 : j < jStar
      · have hj_q : j < q := by omega
        have hgt_d0 : d0 < strideNth 4 U' j := (hmem_filter j hj_q).mpr hj1
        rw [strideNth_eq (hceilU'.symm ▸ hj_q)] at hgt_d0
        have hslot_eq : val (slot j) =
            (descList U')[j * 4]'(by
              rw [length_descList]; exact mul_lt_of_lt_ceilDiv (hceilU'.symm ▸ hj_q)) := by
          simp [slot, hj1, val, strideNth_eq (hceilU'.symm ▸ hj_q)]
        rw [hslot_eq]
        apply descList_getElem_le_of_filter_le
        set y := (descList U')[j * 4]'(by
          rw [length_descList]; exact mul_lt_of_lt_ceilDiv (hceilU'.symm ▸ hj_q))
        have hsubF : U.filter (fun x ↦ y < x) ⊆ U'.filter (fun x ↦ y < x) := by
          intro x hx
          rw [Finset.mem_filter, ← hunion, Finset.mem_union] at hx
          rcases hx with ⟨hxU' | hxD, hlt⟩
          · exact Finset.mem_filter.mpr ⟨hxU', hlt⟩
          · have hxle : x ≤ d0 := Finset.le_max' D x hxD
            omega
        exact le_trans (Finset.card_le_card hsubF)
          (filter_gt_card_le_index4 (by rw [length_descList]; omega) (le_refl y))
      · by_cases hj2 : j = jStar
        · subst hj2
          have hslot_eq : val (slot jStar) = d0 := by simp [slot, val]
          rw [hslot_eq]
          apply descList_getElem_le_of_filter_le
          have hsubF : U.filter (fun x ↦ d0 < x) ⊆ U'.filter (fun x ↦ d0 < x) := by
            intro x hx
            rw [Finset.mem_filter, ← hunion, Finset.mem_union] at hx
            rcases hx with ⟨hxU' | hxD, hlt⟩
            · exact Finset.mem_filter.mpr ⟨hxU', hlt⟩
            · have hxle : x ≤ d0 := Finset.le_max' D x hxD
              omega
          have hcntU' : (U'.filter (fun x ↦ d0 < x)).card ≤ jStar * 4 := by
            by_cases hjq : jStar < q
            · have hnot : ¬ (d0 < strideNth 4 U' jStar) := by rw [hmem_filter jStar hjq]; omega
              rw [strideNth_eq (hceilU'.symm ▸ hjq)] at hnot
              exact filter_gt_card_le_index4 (by rw [length_descList]; omega) (by omega)
            · have hj_eq : jStar = q := by omega
              rw [hj_eq]
              exact le_trans (Finset.card_filter_le U' _) (by omega)
          exact le_trans (Finset.card_le_card hsubF) hcntU'
        · have hjgt : jStar < j := by omega
          have hj_q : j - 1 < q := by omega
          have hposj : j - 1 + 1 = j := by omega
          have hslot_eq : val (slot j) =
              (descList U')[(j - 1) * 4]'(by rw [length_descList]; omega) := by
            dsimp [slot]
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj1),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hj2)]
            have hj_eq : j = (j - 1) + 1 := hposj.symm
            conv_lhs => rw [hj_eq]
            exact strideNth_eq (hceilU'.symm ▸ hj_q)
          rw [hslot_eq]
          apply descList_getElem_le_of_filter_le
          set y := (descList U')[(j - 1) * 4]'(by rw [length_descList]; omega)
          have hsubF : U.filter (fun x ↦ y < x) ⊆ U'.filter (fun x ↦ y < x) ∪ D := by
            intro x hx
            rw [Finset.mem_filter, ← hunion, Finset.mem_union] at hx
            rw [Finset.mem_union, Finset.mem_filter]
            tauto
          have hcntU' := filter_gt_card_le_index4 (s := U')
            (by rw [length_descList]; omega) (le_refl y)
          have hcard_un := Finset.card_union_le (U'.filter (fun x ↦ y < x)) D
          have hcard_f := Finset.card_le_card hsubF
          omega
    have hstrict_q : strideNth 4 U q + 1 ≤ val (slot q) := by
      rw [strideNth_eq (hceilU.symm ▸ Nat.lt_succ_self q)]
      have hnot1 : ¬ (q < jStar) := by omega
      by_cases hj2 : q = jStar
      · have hslot_eq : val (slot q) = d0 := by dsimp [slot]; split_ifs; rfl
        rw [hslot_eq]
        have hd0_ge : 7 ≤ d0 := hU d0 (hsub (Finset.max'_mem D hD))
        have hsubD : D.filter (fun x ↦ d0 ≤ x) ⊆ {d0} := by
          intro x hx
          rw [Finset.mem_filter] at hx
          rw [Finset.mem_singleton]
          exact Nat.le_antisymm (Finset.le_max' D x hx.1) hx.2
        have hcntD : (D.filter (fun x ↦ d0 ≤ x)).card ≤ 1 :=
          le_trans (Finset.card_le_card hsubD) (by simp)
        have hcntU' : (U'.filter (fun x ↦ d0 ≤ x)).card ≤ U'.card := Finset.card_filter_le U' _
        have hsubU : U.filter (fun x ↦ d0 - 1 < x) ⊆
            U'.filter (fun x ↦ d0 ≤ x) ∪ D.filter (fun x ↦ d0 ≤ x) := by
          intro x hx
          rw [Finset.mem_filter, ← hunion, Finset.mem_union] at hx
          rcases hx with ⟨hxU' | hxD, hlt⟩
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxU', by omega⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxD, by omega⟩)
        have h1 := Finset.card_le_card hsubU
        have h2 := Finset.card_union_le (U'.filter (fun x ↦ d0 ≤ x)) (D.filter (fun x ↦ d0 ≤ x))
        have hcntU : (U.filter (fun x ↦ d0 - 1 < x)).card ≤ q * 4 := by omega
        have hle_d0m1 := descList_getElem_le_of_filter_le
          (by rw [length_descList]; omega : q * 4 < (descList U).length) hcntU
        omega
      · have hqm1 : q - 1 < q := by omega
        have hposq : q - 1 + 1 = q := by omega
        have hslot_eq : val (slot q) =
            (descList U')[(q - 1) * 4]'(by rw [length_descList]; omega) := by
          dsimp [slot]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hj2)]
          have hq_eq : q = (q - 1) + 1 := hposq.symm
          conv_lhs => rw [hq_eq]
          exact strideNth_eq (hceilU'.symm ▸ hqm1)
        rw [hslot_eq]
        set y := (descList U')[(q - 1) * 4]'(by rw [length_descList]; omega)
        have hy_ge : 7 ≤ y :=
          hU y (Finset.sdiff_subset (mem_descList.mp (List.getElem_mem _)))
        have hcntU' : (U'.filter (fun x ↦ y ≤ x)).card ≤ (q - 1) * 4 + 1 :=
          filter_ge_card_le_index4 (s := U') (by rw [length_descList]; omega) (le_refl y)
        have hcntD : (D.filter (fun x ↦ y ≤ x)).card ≤ 3 := by
          have := Finset.card_filter_le D (fun x ↦ y ≤ x); omega
        have hsubU : U.filter (fun x ↦ y - 1 < x) ⊆
            U'.filter (fun x ↦ y ≤ x) ∪ D.filter (fun x ↦ y ≤ x) := by
          intro x hx
          rw [Finset.mem_filter, ← hunion, Finset.mem_union] at hx
          rcases hx with ⟨hxU' | hxD, hlt⟩
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxU', by omega⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxD, by omega⟩)
        have h1 := Finset.card_le_card hsubU
        have h2 := Finset.card_union_le (U'.filter (fun x ↦ y ≤ x)) (D.filter (fun x ↦ y ≤ x))
        have hcntU : (U.filter (fun x ↦ y - 1 < x)).card ≤ q * 4 := by omega
        have hle_ym1 := descList_getElem_le_of_filter_le
          (by rw [length_descList]; omega : q * 4 < (descList U).length) hcntU
        omega
    have hnot : (0 : ℕ) ∉ (Finset.range q).image (· + 1) := by simp
    have hsum_img : ∑ j ∈ Finset.range (q + 1), val (slot j) =
        ∑ x ∈ (Finset.range (q + 1)).image slot, val x :=
      (Finset.sum_image (fun a ha b hb hab ↦ hinj ha hb hab)).symm
    have hsum_target : ∑ x ∈ target, val x = d0 + strideSum 4 (descList U') := by
      dsimp [target]
      rw [Finset.sum_insert hnot,
        Finset.sum_image (fun a _ b _ h ↦ Nat.add_right_cancel h),
        strideSum_descList_eq (by omega), hceilU']
    have hsum_le :
        (∑ j ∈ Finset.range (q + 1), (strideNth 4 U j + if j = q then 1 else 0)) ≤
          ∑ j ∈ Finset.range (q + 1), val (slot j) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      by_cases hjq : j = q
      · subst hjq; simpa using hstrict_q
      · simpa [hjq] using hle_slot j hj
    have hsum_split :
        (∑ j ∈ Finset.range (q + 1), (strideNth 4 U j + if j = q then 1 else 0)) =
          (∑ j ∈ Finset.range (q + 1), strideNth 4 U j) + 1 := by
      rw [Finset.sum_add_distrib]; congr 1; simp
    have hsub_le : ∑ x ∈ (Finset.range (q + 1)).image slot, val x ≤ ∑ x ∈ target, val x :=
      Finset.sum_le_sum_of_subset hmaps
    have hnat : strideSum 4 (descList U) + 1 ≤ d0 + strideSum 4 (descList U') := by
      rw [strideSum_descList_eq (by omega), hceilU]
      calc
        (∑ j ∈ Finset.range (q + 1), strideNth 4 U j) + 1
            = ∑ j ∈ Finset.range (q + 1), (strideNth 4 U j + if j = q then 1 else 0) :=
              hsum_split.symm
        _ ≤ ∑ j ∈ Finset.range (q + 1), val (slot j) := hsum_le
        _ = ∑ x ∈ (Finset.range (q + 1)).image slot, val x := hsum_img
        _ ≤ ∑ x ∈ target, val x := hsub_le
        _ = d0 + strideSum 4 (descList U') := hsum_target
    rw [normStride_def, normStride_def, hceilU, hceilU', hex]
    have hnatZ : ((strideSum 4 (descList U) + 1 : ℕ) : ℤ) ≤
        ((d0 + strideSum 4 (descList U') : ℕ) : ℤ) := Int.ofNat_le.mpr hnat
    push_cast at hnatZ ⊢
    omega
  · have hex : extra = 0 := ite_eq_right_iff.mpr (fun h ↦ absurd h hcase)
    have hbase := normStride_sdiff_le (c := 4) (by omega) 7 hsub hD hcard hU
    rw [hex]
    omega

/-! ### Capacity-4 Cost Potential and Step/Schedule Invariants (`n ≤ 20`) -/

/-- Exact capacity-`4` cost potential `pot4Cost u : ℤ` for `n ≤ 20` people. -/
def pot4Cost {n : ℕ} (u : BridgeState n) : ℤ :=
  normStride 4 7 (slowSet 6 u) + (rem4Cost u.torch (fastMask6 u) (slowSet 6 u).card : ℤ)

theorem pot4Cost_def {n : ℕ} (u : BridgeState n) :
    pot4Cost u =
      normStride 4 7 (slowSet 6 u) + (rem4Cost u.torch (fastMask6 u) (slowSet 6 u).card : ℤ) := by
  rfl

private lemma slowSet_six_card_le {n : ℕ} (hn : n ≤ 20) (u : BridgeState n) :
    (slowSet 6 u).card ≤ 14 := by
  have hsub : slowSet 6 u ⊆ Finset.Icc 7 20 := by
    intro x hx
    rw [Finset.mem_Icc]
    refine ⟨slowSet_ge hx, ?_⟩
    rw [slowSet_def, Finset.mem_image] at hx
    rcases hx with ⟨i, _, rfl⟩
    have hle := crossingTime_le i
    omega
  calc
    (slowSet 6 u).card ≤ (Finset.Icc 7 20).card := Finset.card_le_card hsub
    _ = 14 := by simp

/-- Core step invariant for capacity `c = 4` (`n ≤ 20`): every valid crossing
`BridgeStep 4 n u v A` satisfies `pot4Cost u ≤ moveCost A + pot4Cost v`. -/
theorem pot4_step {n : ℕ} (hn : n ≤ 20) {u v : BridgeState n} {A : Finset (Fin n)}
    (hstep : BridgeStep 4 n u v A) :
    pot4Cost u ≤ (moveCost A : ℤ) + pot4Cost v := by
  have hne : A.Nonempty := hstep.nonempty
  have hcap : A.card ≤ 4 := hstep.card_le
  have hcard_split := card_split_fast6 A
  have hk_min : 1 ≤ pop6 (stepFastMask6 A) + (stepSlowSet 6 A).card := by
    have := hne.card_pos; omega
  have hk_max : pop6 (stepFastMask6 A) + (stepSlowSet 6 A).card ≤ 4 := by omega
  cases hstep with
  | @forward L A hsub hne hcap =>
    obtain ⟨hmask_next, hokMask⟩ := fastMask6_sdiff hsub
    obtain ⟨hDslow, hsdiff_eq⟩ := stepSlowSet_sdiff (K := 6) hsub
    have hr14 : (slowSet 6 (⟨L, .left⟩ : BridgeState n)).card ≤ 14 :=
      slowSet_six_card_le hn ⟨L, .left⟩
    have hrem := validStep4_left (S := fastMask6 ⟨L, .left⟩)
      (r := (slowSet 6 ⟨L, .left⟩).card)
      (mask := stepFastMask6 A) (kU := (stepSlowSet 6 A).card)
      (fastMask6_lt _) hr14 (stepFastMask6_lt A) (by omega)
      hokMask hk_min hk_max (Finset.card_le_card hDslow)
    have hrnext : (slowSet 6 (⟨L \ A, .right⟩ : BridgeState n)).card =
        (slowSet 6 ⟨L, .left⟩).card - (stepSlowSet 6 A).card := by
      rw [hsdiff_eq, Finset.card_sdiff_of_subset hDslow]
    rcases Nat.eq_zero_or_pos (stepSlowSet 6 A).card with hk0 | hkpos
    · have hDslow_empty : stepSlowSet 6 A = ∅ := Finset.card_eq_zero.mp hk0
      have hU_eq : slowSet 6 (⟨L \ A, .right⟩ : BridgeState n) = slowSet 6 ⟨L, .left⟩ := by
        rw [hsdiff_eq, hDslow_empty, Finset.sdiff_empty]
      have hmf : (maxFast6 (stepFastMask6 A) : ℤ) ≤ (moveCost A : ℤ) :=
        Int.ofNat_le.mpr (maxFast6_le_moveCost A)
      simp only [hk0, ↓reduceIte, Nat.sub_zero] at hrem
      have hremZ : (rem4Cost .left (fastMask6 ⟨L, .left⟩) (slowSet 6 ⟨L, .left⟩).card : ℤ) ≤
          (maxFast6 (stepFastMask6 A) : ℤ) +
            (rem4Cost .right (bitXor6 (fastMask6 ⟨L, .left⟩) (stepFastMask6 A))
              (slowSet 6 ⟨L, .left⟩).card : ℤ) := by exact_mod_cast hrem
      simp only [pot4Cost_def, hmask_next, hU_eq]
      omega
    · have Dne : (stepSlowSet 6 A).Nonempty := Finset.card_pos.mp hkpos
      have hnorm := normStride_four_sdiff_le hDslow Dne (by omega) (fun x hx ↦ slowSet_ge hx)
      rw [← hsdiff_eq] at hnorm
      have hd0_le : ((stepSlowSet 6 A).max' Dne : ℤ) ≤ (moveCost A : ℤ) := by
        have hmem : (stepSlowSet 6 A).max' Dne ∈
            (A.filter (fun i : Fin n ↦ 6 ≤ i.val)).image crossingTime := by
          rw [← stepSlowSet_def]; exact Finset.max'_mem _ Dne
        rcases Finset.mem_image.mp hmem with ⟨i, hi, hi_eq⟩
        rw [Finset.mem_filter] at hi
        exact Int.ofNat_le.mpr (hi_eq ▸ crossingTime_le_moveCost hi.1)
      have hk_ne : (stepSlowSet 6 A).card ≠ 0 := by omega
      simp only [hk_ne, ↓reduceIte] at hrem
      have hremZ : (rem4Cost .left (fastMask6 ⟨L, .left⟩) (slowSet 6 ⟨L, .left⟩).card : ℤ) ≤
          7 + (if ((slowSet 6 ⟨L, .left⟩).card % 4 = 1 ∧
                ((stepSlowSet 6 A).card = 2 ∨ (stepSlowSet 6 A).card = 3)) ∨
              ((slowSet 6 ⟨L, .left⟩).card % 4 = 2 ∧ (stepSlowSet 6 A).card = 3)
            then (1 : ℤ) else 0) +
            (rem4Cost .right (bitXor6 (fastMask6 ⟨L, .left⟩) (stepFastMask6 A))
              ((slowSet 6 ⟨L, .left⟩).card - (stepSlowSet 6 A).card) : ℤ) := by
        exact_mod_cast hrem
      simp only [pot4Cost_def, hmask_next, hrnext]
      split_ifs at hnorm hremZ <;> omega
  | @backward L A hsub hne hcap =>
    obtain ⟨hmask_next, hokMask⟩ := fastMask6_union hsub
    obtain ⟨hdisj, hunion_eq⟩ := stepSlowSet_union (K := 6) hsub
    have hrnext : (slowSet 6 (⟨L ∪ A, .left⟩ : BridgeState n)).card =
        (slowSet 6 ⟨L, .right⟩).card + (stepSlowSet 6 A).card := by
      rw [hunion_eq, Finset.card_union_of_disjoint hdisj]
    have hr14' : (slowSet 6 ⟨L, .right⟩).card + (stepSlowSet 6 A).card ≤ 14 := by
      rw [← hrnext]; exact slowSet_six_card_le hn ⟨L ∪ A, .left⟩
    have hrem := validStep4_right (S := fastMask6 ⟨L, .right⟩)
      (r := (slowSet 6 ⟨L, .right⟩).card)
      (mask := stepFastMask6 A) (kU := (stepSlowSet 6 A).card)
      (fastMask6_lt _) hr14' (stepFastMask6_lt A) (by omega)
      hokMask hk_min hk_max
    rcases Nat.eq_zero_or_pos (stepSlowSet 6 A).card with hk0 | hkpos
    · have hDslow_empty : stepSlowSet 6 A = ∅ := Finset.card_eq_zero.mp hk0
      have hU_eq : slowSet 6 (⟨L ∪ A, .left⟩ : BridgeState n) = slowSet 6 ⟨L, .right⟩ := by
        rw [hunion_eq, hDslow_empty, Finset.union_empty]
      have hmf : (maxFast6 (stepFastMask6 A) : ℤ) ≤ (moveCost A : ℤ) :=
        Int.ofNat_le.mpr (maxFast6_le_moveCost A)
      simp only [hk0, ↓reduceIte, Nat.add_zero] at hrem
      have hremZ : (rem4Cost .right (fastMask6 ⟨L, .right⟩) (slowSet 6 ⟨L, .right⟩).card : ℤ) ≤
          (maxFast6 (stepFastMask6 A) : ℤ) +
            (rem4Cost .left (bitXor6 (fastMask6 ⟨L, .right⟩) (stepFastMask6 A))
              (slowSet 6 ⟨L, .right⟩).card : ℤ) := by exact_mod_cast hrem
      simp only [pot4Cost_def, hmask_next, hU_eq]
      omega
    · have Dne : (stepSlowSet 6 A).Nonempty := Finset.card_pos.mp hkpos
      have hsubU : slowSet 6 (⟨L, .right⟩ : BridgeState n) ⊆
          slowSet 6 (⟨L ∪ A, .left⟩ : BridgeState n) := by
        rw [hunion_eq]; exact Finset.subset_union_left
      have hnorm : normStride 4 7 (slowSet 6 (⟨L, .right⟩ : BridgeState n)) ≤
          normStride 4 7 (slowSet 6 (⟨L ∪ A, .left⟩ : BridgeState n)) :=
        normStride_subset_le (by omega) 7 hsubU (fun x hx ↦ slowSet_ge hx)
      have h7_le : (7 : ℤ) ≤ (moveCost A : ℤ) := by
        obtain ⟨d0, hd0⟩ := Dne
        have hd0_ge : 7 ≤ d0 := stepSlowSet_ge hd0
        rw [stepSlowSet_def, Finset.mem_image] at hd0
        rcases hd0 with ⟨i, hi, rfl⟩
        rw [Finset.mem_filter] at hi
        have hle := crossingTime_le_moveCost hi.1
        omega
      have hk_ne : (stepSlowSet 6 A).card ≠ 0 := by omega
      simp only [hk_ne, ↓reduceIte] at hrem
      have hremZ : (rem4Cost .right (fastMask6 ⟨L, .right⟩) (slowSet 6 ⟨L, .right⟩).card : ℤ) ≤
          7 + (rem4Cost .left (bitXor6 (fastMask6 ⟨L, .right⟩) (stepFastMask6 A))
            ((slowSet 6 ⟨L, .right⟩).card + (stepSlowSet 6 A).card) : ℤ) := by
        exact_mod_cast hrem
      simp only [pot4Cost_def, hmask_next, hrnext]
      omega

/-- Schedule potential lower bound for capacity `c = 4` (`n ≤ 20`). -/
theorem pot4_schedule {n : ℕ} (hn : n ≤ 20) {u v : BridgeState n} (s : BridgeSchedule 4 n u v) :
    pot4Cost u ≤ (s.cost : ℤ) + pot4Cost v := by
  induction s with
  | nil => simp
  | @cons u v w A h rest ih =>
    have h1 := pot4_step hn h
    rw [BridgeSchedule.cost_cons]
    push_cast
    omega

/-- Vanishing of `pot4Cost` at the terminal state. -/
@[simp]
theorem pot4Cost_terminal (n : ℕ) : pot4Cost (terminalState n) = 0 := by
  have hs : slowSet 6 (terminalState n) = ∅ := by simp [slowSet_def, terminalState_def]
  have hf : fastMask6 (terminalState n) = 0 := by simp [fastMask6_def, terminalState_def]
  have hd : descList (∅ : Finset ℕ) = [] := by simp [descList_def]
  have htorch : (terminalState n).torch = .right := by simp [terminalState_def]
  rw [pot4Cost_def, hs, hf, htorch, normStride_def, hd, strideSum_nil, Finset.card_empty,
    ceilDiv_zero_left]
  simp only [Nat.cast_zero, mul_zero, sub_zero, zero_add]
  rfl

/-! ### Exact Evaluation of `T_4(1..20)` (Section 3 Example) -/

private lemma initialState_eq_canonicalState (n : ℕ) :
    initialState n = canonicalState n n := by
  rw [initialState_def, canonicalState_def]
  ext i <;> simp

private lemma fastMask6_initialState (n : ℕ) :
    fastMask6 (initialState n) =
      (if 0 < n then 1 else 0) + (if 1 < n then 2 else 0) +
      (if 2 < n then 4 else 0) + (if 3 < n then 8 else 0) +
      (if 4 < n then 16 else 0) + (if 5 < n then 32 else 0) := by
  simp [fastMask6_def, initialState_def]

private lemma strideSum_four_Icc (n : ℕ) (hn : n ≤ 20) :
    strideSum 4 (descList (Finset.Icc 7 n)) =
      if n ≤ 6 then 0
      else if n ≤ 10 then n
      else n + strideSum 4 (descList (Finset.Icc 7 (n - 4))) := by
  by_cases h6 : n ≤ 6
  · have hIcc : Finset.Icc 7 n = ∅ := Finset.Icc_eq_empty (by omega)
    simp [h6, hIcc, descList_def]
  · by_cases h10 : n ≤ 10
    · simp only [h6, h10, ↓reduceIte]
      have hIcc6 : Finset.Icc 7 6 = ∅ := rfl
      have hcases : n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · rw [descList_Icc_cons 7 7 (by omega) (by omega), hIcc6]; simp [descList_def]
      · rw [descList_Icc_cons 7 8 (by omega) (by omega),
          descList_Icc_cons 7 7 (by omega) (by omega), hIcc6]; simp [descList_def]
      · rw [descList_Icc_cons 7 9 (by omega) (by omega),
          descList_Icc_cons 7 8 (by omega) (by omega),
          descList_Icc_cons 7 7 (by omega) (by omega), hIcc6]; simp [descList_def]
      · rw [descList_Icc_cons 7 10 (by omega) (by omega),
          descList_Icc_cons 7 9 (by omega) (by omega),
          descList_Icc_cons 7 8 (by omega) (by omega),
          descList_Icc_cons 7 7 (by omega) (by omega), hIcc6]; simp [descList_def]
    · simp only [h6, h10, ↓reduceIte]
      exact strideSum_Icc_add 4 6 n (by omega) (by omega)

private def c4StrideVal (n : ℕ) : ℕ :=
  match n with
  | 7 => 7 | 8 => 8 | 9 => 9 | 10 => 10
  | 11 => 18 | 12 => 20 | 13 => 22 | 14 => 24
  | 15 => 33 | 16 => 36 | 17 => 39 | 18 => 42
  | 19 => 52 | 20 => 56 | _ => 0

private lemma strideSum_four_Icc_val (n : ℕ) (hn : n ≤ 20) :
    strideSum 4 (descList (Finset.Icc 7 n)) = c4StrideVal n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [strideSum_four_Icc n hn]
    split_ifs with h6 h10
    · rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · rcases (by omega : n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10) with
        rfl | rfl | rfl | rfl <;> rfl
    · rw [ih (n - 4) (by omega) (by omega)]
      rcases (by omega : n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨
          n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private def c4Target (n : ℕ) : ℕ :=
  match n with
  | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 8
  | 6 => 10 | 7 => 12 | 8 => 17 | 9 => 20 | 10 => 23
  | 11 => 28 | 12 => 32 | 13 => 36 | 14 => 42 | 15 => 47
  | 16 => 52 | 17 => 58 | 18 => 64 | 19 => 70 | _ => 77

private lemma pot4Cost_initialState (n : ℕ) (hn1 : 1 ≤ n) (hn20 : n ≤ 20) :
    pot4Cost (initialState n) = (c4Target n : ℤ) := by
  have htorch : (initialState n).torch = .left := by simp [initialState_def]
  have hs : slowSet 6 (initialState n) = Finset.Icc 7 n := by
    rw [initialState_eq_canonicalState, slowSet_canonicalState 6 n n le_rfl]
  have hcard : (Finset.Icc 7 n).card = n + 1 - 7 := Nat.card_Icc 7 n
  rw [pot4Cost_def, htorch, hs, normStride_def, hcard, fastMask6_initialState,
    strideSum_four_Icc_val n hn20, ceilDiv_def]
  have hcases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨
      n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨
      n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨
      n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 := by omega
  clear hn1 hn20
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private def c4Certs : List (ℕ × ℕ × List (List ℕ)) :=
  [ (1, 1, [[1]]), (2, 2, [[1, 2]]), (3, 3, [[1, 2, 3]]), (4, 4, [[1, 2, 3, 4]]),
    (5, 8, [[1, 2], [1], [1, 3, 4, 5]]), (6, 10, [[1, 2, 3], [1], [1, 4, 5, 6]]),
    (7, 12, [[1, 2, 3, 4], [1], [1, 5, 6, 7]]),
    (8, 17, [[1, 2], [1], [1, 3, 4, 5], [1], [1, 6, 7, 8]]),
    (9, 20, [[1, 2, 3], [1], [1, 4, 5, 6], [1], [1, 7, 8, 9]]),
    (10, 23, [[1, 2, 3, 4], [1], [1, 5, 6, 7], [1], [1, 8, 9, 10]]),
    (11, 28, [[1, 2], [1], [8, 9, 10, 11], [2], [1, 2, 3, 4], [1], [1, 5, 6, 7]]),
    (12, 32, [[1, 2, 3], [1], [9, 10, 11, 12], [2], [1, 2, 4, 5], [1], [1, 6, 7, 8]]),
    (13, 36, [[1, 2, 3, 4], [1], [10, 11, 12, 13], [2], [1, 2, 5, 6], [1], [1, 7, 8, 9]]),
    (14, 42, [[1, 2], [1], [11, 12, 13, 14], [2], [1, 2, 3, 4], [1], [1, 5, 6, 7],
      [1], [1, 8, 9, 10]]),
    (15, 47, [[1, 2, 3], [1], [12, 13, 14, 15], [2], [1, 2, 4, 5], [1], [1, 6, 7, 8],
      [1], [1, 9, 10, 11]]),
    (16, 52, [[1, 2, 3, 4], [1], [13, 14, 15, 16], [2], [1, 2, 5, 6], [1], [1, 7, 8, 9],
      [1], [1, 10, 11, 12]]),
    (17, 58, [[1, 2], [1], [10, 11, 12, 13], [2], [1, 2, 3, 4], [1], [14, 15, 16, 17],
      [2], [1, 2, 5, 6], [1], [1, 7, 8, 9]]),
    (18, 64, [[1, 2, 3], [1], [11, 12, 13, 14], [2], [1, 2, 4, 5], [1], [15, 16, 17, 18],
      [2], [1, 2, 6, 7], [1], [1, 8, 9, 10]]),
    (19, 70, [[1, 2, 3, 4], [1], [12, 13, 14, 15], [2], [1, 2, 5, 6], [1], [16, 17, 18, 19],
      [2], [1, 2, 7, 8], [1], [1, 9, 10, 11]]),
    (20, 77, [[1, 2], [1], [13, 14, 15, 16], [2], [1, 2, 3, 4], [1], [17, 18, 19, 20],
      [2], [1, 2, 5, 6], [1], [1, 7, 8, 9], [1], [1, 10, 11, 12]]) ]

private lemma c4Certs_ok :
    (c4Certs.all fun ⟨n, cost, moves⟩ ↦
      decide (1 ≤ n ∧ n ≤ 20 ∧ cost = c4Target n) &&
        checkScheduleLists 4 n (initialState n) (terminalState n) moves cost) = true := by
  decide

private lemma minCrossingTime_four_of_mem_c4Certs {n cost : ℕ} {moves : List (List ℕ)}
    (hmem : (n, cost, moves) ∈ c4Certs) :
    minCrossingTime 4 n = cost := by
  have hall := List.all_eq_true.mp c4Certs_ok (n, cost, moves) hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
  rcases hall with ⟨⟨hn1, hn20, hcost⟩, hchk⟩
  have hle : minCrossingTime 4 n ≤ cost := minCrossingTime_le_of_checkScheduleLists hchk
  obtain ⟨s₀, _⟩ := exists_schedule_of_checkScheduleLists hchk
  have hge : cost ≤ minCrossingTime 4 n := by
    rw [minCrossingTime_def]
    refine le_optCost_of_forall ⟨s₀⟩ fun s ↦ ?_
    have hp := pot4_schedule hn20 s
    rw [pot4Cost_initialState n hn1 hn20, ← hcost, pot4Cost_terminal] at hp
    omega
  omega

/-- Exact minimum total crossing times `T_4(n) = minCrossingTime 4 n` for `n = 1, ..., 20`:
`[1, 2, 3, 4, 8, 10, 12, 17, 20, 23, 28, 32, 36, 42, 47, 52, 58, 64, 70, 77]`. -/
theorem example_c4_table :
    (List.range 20).map (fun i ↦ minCrossingTime 4 (i + 1)) =
      [1, 2, 3, 4, 8, 10, 12, 17, 20, 23, 28, 32, 36, 42, 47, 52, 58, 64, 70, 77] := by
  have h1 : (List.range 20).map (fun i ↦ i + 1) = c4Certs.map Prod.fst := by decide
  have h2 : c4Certs.map (fun p ↦ p.2.1) =
      [1, 2, 3, 4, 8, 10, 12, 17, 20, 23, 28, 32, 36, 42, 47, 52, 58, 64, 70, 77] := by
    decide
  have hmap : c4Certs.map (fun p ↦ minCrossingTime 4 p.1) = c4Certs.map (fun p ↦ p.2.1) := by
    refine List.map_congr_left fun p hp ↦ ?_
    rcases p with ⟨n, cost, moves⟩
    exact minCrossingTime_four_of_mem_c4Certs hp
  calc
    (List.range 20).map (fun i ↦ minCrossingTime 4 (i + 1))
        = ((List.range 20).map (fun i ↦ i + 1)).map (minCrossingTime 4) := by
            rw [List.map_map]
            rfl
    _ = (c4Certs.map Prod.fst).map (minCrossingTime 4) := by rw [h1]
    _ = c4Certs.map (fun p ↦ minCrossingTime 4 p.1) := by rw [List.map_map]; rfl
    _ = c4Certs.map (fun p ↦ p.2.1) := hmap
    _ = [1, 2, 3, 4, 8, 10, 12, 17, 20, 23, 28, 32, 36, 42, 47, 52, 58, 64, 70, 77] := h2

end Papers.arxiv_2608_05190
