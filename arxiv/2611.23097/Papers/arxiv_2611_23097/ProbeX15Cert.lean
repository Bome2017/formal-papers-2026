module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domonkos Czifra, Ákos Dúcz, Péter Madarasi,
   Dániel Varga, Pál Zsámboki, "New bounds on simplex-avoiding sets in two dimensions",
   arXiv:2611.23097, https://arxiv.org/abs/2611.23097. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2611_23097.DualBuckets

/-!
# Exact Dual LP Certificate for the 15-Point Projective Probe $X_{15}$

Exact integer coordinates for the 15-point projective probe $X_{15}$ (Table 1,
lines 908–946 of `main.tex`, `arXiv:2611.23097v1`),
the 6 orthogonal triples, and the 247-row rational dual LP certificate verified by kernel
reduction (`rfl`) via `MeasureTheory.checkBucketPrefix`.

## Main declarations

- **Probe coordinates & triples**: `EuclideanGeometry.pts15Vec`, `EuclideanGeometry.dot15`,
  `EuclideanGeometry.D15`, `EuclideanGeometry.rhs15`, `EuclideanGeometry.tris15`.
- **Dual witness chunks & initial bucket state**: `EuclideanGeometry.wit15Chunks`,
  `EuclideanGeometry.rows15Chunks`, `EuclideanGeometry.init15`.
- **Kernel-verified certificate predicates & lemmas**: `EuclideanGeometry.wit15_den_dvd`,
  `EuclideanGeometry.wit15_gram_ok`, `EuclideanGeometry.tris15_orth_ok`,
  `EuclideanGeometry.pts15_noncollinear_ok`,
  `EuclideanGeometry.checkBucketPrefix15_000` .. `EuclideanGeometry.checkBucketPrefix15_111`,
  `EuclideanGeometry.dot15_pos_of_fin`, `EuclideanGeometry.mem_tris15_orth`,
  `EuclideanGeometry.eq_of_pts15_collinear`,
  `EuclideanGeometry.exists_gram_of_mem_rows15Chunks`.
-/

@[expose] public section

namespace Papers.arxiv_2611_23097

namespace EuclideanGeometry

section ProbeX15Cert

/-- Integer direction vectors representing $X_{15}$ (Table 1, 0-indexed). -/
def pts15Vec : Fin 15 → Int × Int × Int
  | 0 => (-2, -1, 1)
  | 1 => (-1, -1, 1)
  | 2 => (-1, 1, 1)
  | 3 => (-1, 2, 1)
  | 4 => (0, -1, 1)
  | 5 => (0, 0, 1)
  | 6 => (0, 1, 1)
  | 7 => (0, 1, 0)
  | 8 => (1, -2, 0)
  | 9 => (1, -1, 1)
  | 10 => (1, 1, 1)
  | 11 => (1, 0, 1)
  | 12 => (2, 1, 1)
  | 13 => (2, 1, 0)
  | 14 => (1, 0, 0)

/-- Integer dot product on `Int × Int × Int`. -/
def dot15 (u v : Int × Int × Int) : Int :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

/-- Common integer denominator $D_{15}$ of the dual LP certificate. -/
def D15 : Int := 312180000000

/-- Scaled dual objective upper bound `rhs15 = (7 / 11) * D15`. -/
def rhs15 : Int := 198660000000

/-- The 6 mutually orthogonal 3-point subsets of $X_{15}$ (0-indexed). -/
def tris15 : List (List Nat) :=
  [[0, 6, 9], [1, 3, 11], [2, 4, 12], [4, 6, 14], [5, 7, 14], [5, 8, 13]]

/-- Dual witness chunk `0` for $X_{15}$. -/
def chunk15P0 : List (List (Fin 15) × List (Fin 15) × List Int × Int × Nat) :=
  [
    ([0], [2], [1], 1324010819, 28380000000),
    ([0], [3], [1], 2127, 100000),
    ([0], [4], [1], 399127463, 7095000000),
    ([0], [5], [1], 2487544357, 156090000000),
    ([0], [6], [1], 11525974231, 78045000000),
    ([0], [7], [1], 6183258707, 156090000000),
    ([0], [8], [1], 3997175207, 14190000000),
    ([0], [9], [1], 726045959, 52030000000),
    ([0], [11], [1], 17169266659, 312180000000),
    ([0], [12], [1], 5430663413, 156090000000),
    ([0], [13], [1], 3187818031, 52030000000),
    ([0], [14], [1], 4969, 500000),
    ([0, 1], [10, 12], [1, 1], -9, 1000000),
    ([0, 4], [1, 5], [1, 1], 23092919, 1290000000),
    ([0, 4], [2, 5], [1, 1], 24285527, 709500000),
    ([0, 4], [5, 10], [1, 1], 12533, 1000000),
    ([0, 4], [6, 12], [1, 1], 10653, 1000000),
    ([0, 5], [3, 14], [1, -1], 2869, 200000),
    ([0, 6], [0, 8], [1, -1], -14198637509, 78045000000),
    ([0, 6], [0, 9], [1, -1], 6109661293, 62436000000),
    ([0, 6], [1, 3], [1, -1], 20843331, 520300000),
    ([0, 6], [1, 6], [1, -1], 24221, 1000000),
    ([0, 6], [2, 11], [1, -1], -1323159419, 28380000000),
    ([0, 6], [2, 12], [1, -1], 3898213433, 52030000000),
    ([0, 6], [3, 11], [1, -1], 10885397, 325187500)
  ]

/-- Dual witness chunk `1` for $X_{15}$. -/
def chunk15P1 : List (List (Fin 15) × List (Fin 15) × List Int × Int × Nat) :=
  [
    ([0, 6], [3, 13], [1, -1], -159555763, 2601500000),
    ([0, 6], [4, 6], [1, -1], 287015203, 20812000000),
    ([0, 6], [4, 12], [1, -1], 3898317493, 52030000000),
    ([0, 6], [4, 14], [1, -1], 670017853, 7095000000),
    ([0, 6], [5, 7], [1, -1], 2414313703, 78045000000),
    ([0, 6], [5, 8], [1, -1], -1864957297, 39022500000),
    ([0, 6], [5, 13], [1, -1], -32879, 1000000),
    ([0, 6], [5, 14], [1, -1], 423333397, 13007500000),
    ([0, 6], [6, 14], [1, -1], 2954505591, 104060000000),
    ([0, 6], [7, 11], [1, -1], -6399, 1000000),
    ([0, 6], [8, 12], [1, -1], -854062691, 7095000000),
    ([0, 6], [8, 13], [1, -1], 322761863, 15609000000),
    ([0, 14], [1, 4], [1, -1], 1992337339, 78045000000),
    ([1, 2], [2, 10], [1, 1], 3, 500000),
    ([1, 8], [2, 13], [1, -1], -23, 1000000),
    ([1, 8], [9, 13], [1, 1], 23, 1000000),
    ([1, 13], [8, 9], [1, -1], -727242649, 52030000000),
    ([4, 5], [6, 7], [1, 1], -6258358691, 156090000000),
    ([4, 13], [8, 11], [1, -1], 1, 500000),
    ([0, 1, 2], [3, 2, 10], [1, 1, 1], -9, 1000000),
    ([0, 1, 2], [12, 10, 9], [1, 1, 1], 1, 500000),
    ([0, 1, 4], [12, 10, 6], [1, 1, 1], -13, 1000000),
    ([0, 1, 5], [3, 2, 14], [1, 1, -1], 4089, 1000000),
    ([0, 1, 5], [12, 10, 5], [1, 1, 1], 3, 200000),
    ([0, 1, 5], [12, 10, 7], [1, 1, 1], -7, 500000)
  ]

/-- Dual witness chunk `2` for $X_{15}$. -/
def chunk15P2 : List (List (Fin 15) × List (Fin 15) × List Int × Int × Nat) :=
  [
    ([0, 1, 6], [10, 12, 4], [1, 1, -1], -3, 250000),
    ([0, 1, 8], [12, 10, 8], [1, 1, -1], 3, 250000),
    ([0, 2, 4], [12, 1, 6], [1, -1, 1], -2663, 250000),
    ([0, 2, 7], [3, 9, 5], [1, -1, -1], -5979, 500000),
    ([0, 2, 6], [12, 1, 4], [1, -1, -1], 2663, 250000),
    ([0, 2, 9], [12, 1, 2], [1, -1, 1], 611906849, 31218000000),
    ([0, 2, 13], [12, 9, 13], [1, 1, -1], 3, 250000),
    ([0, 2, 14], [3, 9, 7], [1, -1, -1], -693, 125000),
    ([0, 4, 5], [12, 6, 7], [1, 1, 1], 63101171, 1290000000),
    ([0, 4, 6], [1, 14, 6], [1, -1, -1], -18281401, 567600000),
    ([0, 4, 6], [1, 7, 11], [1, -1, -1], -6260847499, 156090000000),
    ([0, 4, 6], [2, 14, 4], [1, -1, -1], -867805529, 19511250000),
    ([0, 4, 9], [7, 9, 11], [1, -1, -1], 3789059707, 312180000000),
    ([0, 4, 9], [7, 10, 11], [1, 1, 1], 133966499, 7095000000),
    ([0, 5, 8], [5, 12, 8], [1, 1, -1], -1177838129, 78045000000),
    ([0, 5, 14], [3, 14, 7], [1, -1, -1], 7815019, 520300000),
    ([0, 5, 14], [12, 7, 14], [1, 1, -1], 5457, 500000),
    ([0, 6, 13], [3, 11, 8], [1, 1, 1], 1, 100000),
    ([0, 6, 14], [1, 6, 4], [1, -1, -1], -1989630229, 31218000000),
    ([0, 8, 10], [3, 13, 9], [1, -1, 1], 3, 1000000),
    ([0, 9, 13], [3, 1, 8], [1, 1, 1], 7, 500000),
    ([1, 2, 4], [2, 1, 6], [1, 1, 1], 1477, 500000),
    ([1, 2, 5], [1, 10, 7], [1, -1, -1], 1303, 250000),
    ([1, 2, 5], [2, 10, 5], [1, 1, 1], 17, 1000000),
    ([1, 2, 5], [2, 10, 7], [1, 1, 1], 1, 100000)
  ]

/-- Dual witness chunk `3` for $X_{15}$. -/
def chunk15P3 : List (List (Fin 15) × List (Fin 15) × List Int × Int × Nat) :=
  [
    ([1, 2, 7], [9, 10, 7], [1, 1, 1], -2361, 1000000),
    ([1, 2, 8], [9, 1, 13], [1, 1, 1], -1, 1000000),
    ([1, 2, 8], [2, 10, 13], [1, 1, -1], 11, 1000000),
    ([1, 2, 9], [2, 9, 10], [1, -1, 1], 17, 1000000),
    ([1, 2, 11], [2, 10, 4], [1, 1, -1], -3, 1000000),
    ([1, 4, 5], [10, 6, 7], [1, 1, 1], -4049, 500000),
    ([1, 4, 9], [2, 6, 10], [1, 1, 1], -9, 1000000),
    ([1, 5, 6], [10, 7, 4], [1, 1, -1], -9219, 1000000),
    ([1, 5, 6], [9, 5, 6], [1, 1, 1], 1631789987, 52030000000),
    ([1, 5, 7], [2, 5, 14], [1, 1, 1], -11911938763, 312180000000),
    ([1, 5, 13], [10, 5, 13], [1, 1, -1], 659, 125000),
    ([1, 6, 8], [2, 11, 13], [1, 1, -1], -19, 1000000),
    ([1, 6, 13], [2, 11, 8], [1, 1, 1], 3, 250000),
    ([1, 8, 10], [2, 13, 9], [1, -1, 1], 11, 1000000),
    ([1, 8, 14], [2, 13, 7], [1, -1, -1], 9, 500000),
    ([1, 8, 14], [9, 13, 7], [1, 1, 1], -3, 1000000),
    ([1, 8, 14], [10, 8, 14], [1, -1, -1], -6581, 1000000),
    ([1, 13, 14], [2, 8, 7], [1, 1, -1], 3481, 250000),
    ([2, 3, 6], [10, 12, 11], [1, 1, 1], 13, 1000000),
    ([3, 6, 13], [12, 11, 8], [1, 1, 1], -1, 500000),
    ([4, 5, 8], [11, 5, 13], [1, 1, 1], 137005349, 4877812500),
    ([4, 5, 14], [11, 14, 7], [1, 1, -1], 91, 50000),
    ([4, 7, 11], [11, 14, 4], [1, -1, 1], 4712014987, 312180000000),
    ([4, 7, 11], [6, 7, 11], [1, -1, 1], 3093, 500000),
    ([4, 7, 11], [11, 14, 6], [1, -1, 1], 575469619, 31218000000)
  ]

/-- Dual witness chunk `4` for $X_{15}$. -/
def chunk15P4 : List (List (Fin 15) × List (Fin 15) × List Int × Int × Nat) :=
  [
    ([4, 7, 13], [11, 14, 8], [1, -1, -1], -9, 1000000),
    ([5, 7, 13], [5, 8, 14], [1, -1, -1], -3951, 500000),
    ([7, 8, 13], [8, 7, 14], [1, 1, 1], 322761863, 15609000000),
    ([0, 1, 2, 4], [12, 10, 9, 6], [1, 1, 1, 1], -1, 100000),
    ([0, 1, 2, 5], [0, 1, 10, 7], [1, 1, -1, -1], -1187490223, 78045000000),
    ([0, 1, 2, 5], [3, 2, 10, 5], [1, 1, 1, 1], -1, 125000),
    ([0, 1, 2, 5], [3, 2, 9, 14], [1, 1, -1, -1], -10701, 1000000),
    ([0, 1, 2, 5], [12, 10, 9, 5], [1, 1, 1, 1], 1, 200000),
    ([0, 1, 2, 7], [12, 10, 9, 7], [1, 1, 1, -1], 1, 100000),
    ([0, 1, 2, 6], [12, 10, 9, 4], [1, 1, 1, 1], 1, 125000),
    ([0, 1, 2, 8], [3, 2, 10, 13], [1, 1, 1, -1], -3, 500000),
    ([0, 1, 2, 8], [12, 10, 9, 8], [1, 1, 1, -1], 1, 500000),
    ([0, 1, 2, 11], [3, 2, 10, 4], [1, 1, 1, 1], 13, 1000000),
    ([0, 1, 2, 14], [3, 2, 10, 7], [1, 1, 1, -1], 7, 1000000),
    ([0, 1, 3, 8], [3, 2, 12, 13], [1, 1, 1, -1], -1, 250000),
    ([0, 1, 4, 5], [0, 1, 4, 7], [1, 1, 1, -1], 852035039, 39022500000),
    ([0, 1, 4, 5], [12, 10, 6, 5], [1, 1, 1, 1], -1, 1000000),
    ([0, 1, 4, 5], [12, 10, 6, 7], [1, 1, 1, 1], 7, 1000000),
    ([0, 1, 4, 6], [12, 10, 6, 4], [1, 1, 1, -1], 3, 1000000),
    ([0, 1, 4, 8], [12, 10, 6, 8], [1, 1, 1, -1], 13, 1000000),
    ([0, 1, 5, 7], [12, 10, 5, 7], [1, 1, 1, -1], -3, 250000),
    ([0, 1, 5, 8], [12, 10, 5, 8], [1, 1, 1, -1], -3, 500000),
    ([0, 1, 6, 8], [3, 2, 11, 13], [1, 1, 1, -1], 1, 250000),
    ([0, 1, 6, 8], [12, 10, 4, 8], [1, 1, 1, -1], 1, 200000),
    ([0, 1, 6, 13], [3, 2, 11, 8], [1, 1, 1, 1], -3, 1000000)
  ]

/-- Dual witness chunk `5` for $X_{15}$. -/
def chunk15P5 : List (List (Fin 15) × List (Fin 15) × List Int × Int × Nat) :=
  [
    ([0, 1, 7, 8], [3, 2, 14, 13], [1, 1, 1, -1], 6601, 1000000),
    ([0, 1, 7, 8], [12, 10, 7, 8], [1, 1, -1, -1], 1, 500000),
    ([0, 1, 7, 13], [3, 2, 14, 8], [1, 1, 1, 1], 13, 1000000),
    ([0, 1, 8, 14], [3, 2, 13, 7], [1, 1, -1, -1], 1, 500000),
    ([0, 2, 3, 5], [3, 10, 12, 5], [1, 1, 1, 1], -7, 1000000),
    ([0, 2, 3, 14], [3, 10, 12, 7], [1, 1, 1, -1], 7, 1000000),
    ([0, 2, 3, 8], [3, 10, 12, 13], [1, 1, 1, -1], 1, 250000),
    ([0, 2, 3, 11], [3, 10, 12, 4], [1, 1, 1, 1], 1, 200000),
    ([0, 2, 3, 13], [3, 10, 12, 8], [1, 1, 1, 1], -9, 1000000),
    ([0, 2, 4, 5], [0, 10, 4, 7], [1, -1, 1, -1], -3461, 200000),
    ([0, 2, 4, 5], [12, 1, 6, 7], [1, -1, 1, 1], -5826036523, 156090000000),
    ([0, 2, 4, 9], [0, 10, 4, 9], [1, -1, 1, 1], 10739, 1000000),
    ([0, 2, 4, 14], [12, 1, 6, 14], [1, -1, 1, -1], -6017717903, 156090000000),
    ([0, 2, 4, 14], [12, 9, 6, 14], [1, 1, 1, -1], 589582447, 39022500000),
    ([0, 2, 5, 6], [0, 10, 7, 6], [1, -1, -1, -1], 1413664633, 78045000000),
    ([0, 2, 6, 7], [12, 1, 4, 5], [1, -1, -1, -1], 703, 200000),
    ([0, 2, 5, 9], [3, 9, 14, 1], [1, -1, -1, 1], -89810113, 5203000000),
    ([0, 2, 7, 9], [12, 1, 5, 2], [1, -1, -1, 1], 1755839399, 78045000000),
    ([0, 2, 7, 9], [3, 9, 5, 1], [1, -1, -1, 1], 17517, 1000000),
    ([0, 2, 7, 9], [12, 9, 7, 2], [1, 1, -1, 1], -589426357, 39022500000),
    ([0, 2, 5, 10], [3, 9, 14, 10], [1, -1, -1, -1], 10753, 1000000),
    ([0, 2, 5, 14], [3, 10, 5, 7], [1, 1, 1, -1], 2151, 200000),
    ([0, 2, 7, 13], [12, 9, 7, 13], [1, 1, -1, -1], 9, 1000000),
    ([0, 2, 8, 11], [3, 10, 13, 4], [1, 1, -1, 1], -1, 250000),
    ([0, 2, 8, 13], [12, 9, 8, 13], [1, 1, -1, -1], -1, 125000)
  ]

/-- Dual witness chunk `6` for $X_{15}$. -/
def chunk15P6 : List (List (Fin 15) × List (Fin 15) × List Int × Int × Nat) :=
  [
    ([0, 2, 8, 14], [12, 9, 8, 14], [1, 1, -1, -1], -1, 250000),
    ([0, 2, 9, 14], [12, 1, 2, 14], [1, -1, 1, -1], 1421, 200000),
    ([0, 2, 9, 14], [3, 10, 1, 7], [1, 1, 1, -1], -5377, 500000),
    ([0, 2, 13, 14], [12, 9, 13, 14], [1, 1, -1, -1], -17, 1000000),
    ([0, 3, 9, 13], [3, 12, 1, 8], [1, 1, 1, 1], 1, 500000),
    ([0, 5, 6, 14], [3, 14, 11, 7], [1, -1, -1, -1], -6685518317, 312180000000),
    ([0, 5, 7, 11], [3, 5, 14, 4], [1, 1, 1, 1], 99445867, 4162400000),
    ([0, 6, 7, 11], [3, 11, 14, 4], [1, 1, 1, 1], 6694798271, 312180000000),
    ([0, 6, 7, 13], [3, 11, 14, 8], [1, 1, 1, 1], -1, 50000),
    ([0, 6, 8, 13], [12, 4, 8, 13], [1, 1, -1, -1], 1, 125000),
    ([0, 6, 10, 13], [3, 11, 9, 8], [1, 1, 1, 1], -3, 1000000),
    ([0, 6, 11, 13], [3, 11, 4, 8], [1, 1, 1, 1], 411, 62500),
    ([0, 7, 8, 10], [3, 14, 13, 9], [1, 1, -1, 1], -6533, 1000000),
    ([0, 7, 9, 13], [3, 14, 1, 8], [1, 1, 1, 1], -1, 50000),
    ([0, 7, 9, 13], [12, 7, 2, 13], [1, -1, 1, -1], -409, 62500),
    ([0, 8, 9, 10], [3, 13, 1, 9], [1, -1, 1, 1], -7, 500000),
    ([0, 8, 10, 14], [3, 13, 9, 7], [1, -1, 1, -1], -3, 1000000),
    ([0, 8, 11, 14], [3, 13, 4, 7], [1, -1, 1, -1], -9, 1000000),
    ([0, 9, 10, 13], [12, 2, 1, 13], [1, 1, 1, -1], 1637, 250000),
    ([1, 2, 4, 5], [2, 1, 6, 5], [1, 1, 1, 1], -2892569641, 62436000000),
    ([1, 2, 4, 5], [9, 10, 4, 5], [1, 1, 1, 1], -2536621339, 156090000000),
    ([1, 2, 4, 7], [10, 1, 6, 5], [1, -1, 1, -1], 7601, 1000000),
    ([1, 4, 6, 9], [2, 6, 4, 10], [1, 1, -1, 1], -1, 200000),
    ([1, 2, 4, 9], [2, 9, 6, 10], [1, -1, 1, 1], -17, 1000000),
    ([1, 2, 4, 9], [9, 2, 11, 10], [1, -1, 1, 1], 7, 500000)
  ]

/-- Dual witness chunk `7` for $X_{15}$. -/
def chunk15P7 : List (List (Fin 15) × List (Fin 15) × List Int × Int × Nat) :=
  [
    ([1, 2, 4, 10], [9, 2, 4, 10], [1, -1, 1, -1], 23, 1000000),
    ([1, 2, 4, 11], [2, 1, 6, 11], [1, 1, 1, 1], -493241407, 31218000000),
    ([1, 2, 4, 11], [10, 2, 11, 4], [1, 1, 1, 1], -13, 1000000),
    ([1, 2, 6, 13], [2, 10, 11, 8], [1, 1, 1, 1], 11, 1000000),
    ([1, 2, 4, 14], [9, 1, 11, 7], [1, 1, 1, 1], 6978558343, 312180000000),
    ([1, 2, 4, 14], [10, 1, 11, 7], [1, -1, 1, -1], 1111, 100000),
    ([1, 2, 5, 7], [1, 2, 14, 7], [1, 1, -1, 1], 337588851, 10406000000),
    ([1, 2, 5, 7], [1, 10, 7, 5], [1, -1, -1, -1], 1601, 250000),
    ([1, 2, 5, 7], [1, 9, 5, 14], [1, 1, 1, 1], -65741077, 2081200000),
    ([1, 2, 5, 7], [1, 10, 14, 5], [1, -1, -1, -1], 54020191, 3121800000),
    ([1, 2, 5, 7], [2, 9, 14, 5], [1, -1, -1, -1], 1470438829, 20812000000),
    ([1, 2, 5, 7], [2, 10, 5, 14], [1, 1, 1, 1], -1993717719, 52030000000),
    ([1, 2, 5, 7], [9, 10, 14, 7], [1, 1, 1, 1], 3369, 1000000),
    ([1, 2, 5, 14], [2, 10, 5, 7], [1, 1, 1, -1], 3, 250000),
    ([1, 2, 5, 13], [2, 10, 5, 8], [1, 1, 1, 1], -23, 1000000),
    ([1, 2, 5, 9], [10, 1, 7, 2], [1, -1, 1, 1], 21, 5000),
    ([1, 2, 5, 9], [2, 1, 14, 9], [1, 1, -1, -1], 671177701, 39022500000),
    ([1, 2, 5, 9], [10, 2, 5, 9], [1, 1, 1, 1], -1, 31250),
    ([1, 2, 5, 9], [2, 9, 7, 10], [1, -1, 1, 1], -13, 1000000),
    ([1, 2, 5, 9], [9, 2, 14, 10], [1, -1, 1, 1], 1607216233, 78045000000),
    ([1, 2, 5, 11], [1, 2, 14, 11], [1, 1, -1, -1], 3654901463, 104060000000),
    ([1, 2, 5, 11], [2, 10, 5, 4], [1, 1, 1, 1], -1, 500000),
    ([1, 2, 5, 11], [2, 10, 7, 4], [1, 1, 1, -1], 1, 1000000),
    ([1, 2, 13, 14], [9, 1, 8, 7], [1, 1, -1, 1], 1651, 250000),
    ([1, 2, 13, 14], [2, 10, 8, 7], [1, 1, 1, -1], -9, 500000)
  ]

/-- Dual witness chunk `8` for $X_{15}$. -/
def chunk15P8 : List (List (Fin 15) × List (Fin 15) × List Int × Int × Nat) :=
  [
    ([1, 2, 8, 14], [9, 1, 13, 7], [1, 1, 1, 1], 1, 1000000),
    ([1, 2, 8, 14], [2, 10, 13, 7], [1, 1, -1, -1], -3, 1000000),
    ([1, 2, 8, 9], [10, 9, 8, 2], [1, 1, -1, 1], -7, 500000),
    ([1, 2, 8, 10], [2, 10, 13, 9], [1, 1, -1, 1], -23, 1000000),
    ([1, 8, 10, 13], [2, 13, 9, 8], [1, -1, 1, 1], -1, 125000),
    ([1, 2, 11, 13], [2, 10, 4, 8], [1, 1, 1, 1], -11, 1000000),
    ([1, 3, 6, 8], [2, 12, 11, 13], [1, 1, 1, -1], 7, 1000000),
    ([1, 3, 6, 13], [2, 12, 11, 8], [1, 1, 1, 1], -3, 1000000),
    ([1, 4, 5, 6], [2, 6, 5, 4], [1, 1, 1, 1], 5619, 500000),
    ([1, 4, 5, 6], [2, 6, 7, 4], [1, 1, 1, -1], 107, 40000),
    ([1, 4, 5, 9], [2, 6, 5, 10], [1, 1, 1, 1], 9, 500000),
    ([1, 4, 5, 9], [2, 6, 7, 10], [1, 1, 1, 1], -3, 200000),
    ([1, 4, 5, 9], [9, 11, 14, 10], [1, 1, 1, 1], -85711073, 4730000000),
    ([1, 4, 5, 11], [2, 6, 5, 11], [1, 1, 1, 1], -80541841, 3902250000),
    ([1, 4, 5, 11], [10, 11, 5, 4], [1, 1, 1, 1], -1958898349, 156090000000),
    ([1, 4, 5, 13], [9, 11, 5, 8], [1, 1, 1, -1], 1, 500000),
    ([1, 4, 5, 14], [2, 6, 7, 14], [1, 1, 1, 1], -4576292519, 156090000000),
    ([1, 4, 5, 14], [10, 6, 5, 14], [1, 1, 1, -1], 298988791, 15609000000),
    ([1, 4, 11, 14], [2, 6, 11, 14], [1, 1, 1, 1], -8829, 1000000),
    ([1, 4, 8, 9], [10, 6, 8, 2], [1, 1, -1, 1], 1, 250000),
    ([1, 4, 9, 11], [2, 6, 10, 11], [1, 1, 1, 1], 9, 1000000),
    ([1, 4, 9, 14], [9, 11, 10, 7], [1, 1, 1, 1], 6337, 1000000),
    ([1, 4, 10, 13], [9, 11, 2, 8], [1, 1, 1, -1], -3, 500000),
    ([1, 5, 6, 13], [2, 5, 11, 8], [1, 1, 1, 1], -17, 1000000),
    ([1, 5, 6, 14], [1, 14, 11, 7], [1, -1, -1, 1], -3017767807, 104060000000)
  ]

/-- Dual witness chunk `9` for $X_{15}$. -/
def chunk15P9 : List (List (Fin 15) × List (Fin 15) × List Int × Int × Nat) :=
  [
    ([1, 5, 6, 14], [2, 14, 11, 7], [1, -1, -1, -1], -105561947, 3630000000),
    ([1, 6, 7, 8], [2, 11, 14, 13], [1, 1, 1, -1], -7, 1000000),
    ([1, 6, 7, 13], [2, 11, 14, 8], [1, 1, 1, 1], -1, 100000),
    ([1, 6, 8, 14], [2, 11, 13, 7], [1, 1, -1, -1], -1, 1000000),
    ([1, 7, 8, 10], [2, 14, 13, 9], [1, 1, -1, 1], -1, 50000),
    ([1, 7, 10, 13], [2, 14, 9, 8], [1, 1, 1, 1], -11051, 1000000),
    ([1, 8, 10, 11], [9, 13, 2, 6], [1, 1, 1, 1], 3, 1000000),
    ([1, 8, 10, 14], [2, 13, 9, 7], [1, -1, 1, -1], -1, 250000),
    ([1, 10, 13, 14], [2, 9, 8, 7], [1, 1, 1, -1], 1123, 250000),
    ([2, 3, 6, 10], [10, 12, 11, 9], [1, 1, 1, 1], -1, 500000),
    ([2, 3, 6, 11], [10, 12, 11, 4], [1, 1, 1, 1], -7, 1000000),
    ([2, 3, 6, 13], [10, 12, 11, 8], [1, 1, 1, 1], -1, 200000),
    ([2, 3, 6, 14], [10, 12, 11, 7], [1, 1, 1, -1], -1, 125000),
    ([2, 5, 6, 13], [9, 5, 4, 13], [1, 1, 1, -1], -2405178097, 78045000000),
    ([2, 6, 7, 8], [10, 11, 14, 13], [1, 1, 1, -1], 629270159, 52030000000),
    ([2, 6, 8, 14], [9, 4, 8, 14], [1, 1, -1, -1], 3691, 500000),
    ([2, 6, 8, 14], [10, 11, 13, 7], [1, 1, -1, -1], -69, 12500),
    ([3, 5, 6, 8], [12, 5, 11, 13], [1, 1, 1, -1], 751, 200000),
    ([3, 6, 7, 13], [12, 11, 14, 8], [1, 1, 1, 1], 1, 250000),
    ([3, 6, 10, 13], [12, 11, 9, 8], [1, 1, 1, 1], -1, 250000),
    ([4, 5, 7, 8], [11, 5, 14, 13], [1, 1, -1, 1], 6117, 1000000),
    ([4, 5, 7, 13], [11, 5, 14, 8], [1, 1, -1, -1], -1, 100000)
  ]

/-- All 10 dual witness chunks for $X_{15}$ (`247` rows total). -/
def wit15Chunks : List (List (List (Fin 15) × List (Fin 15) × List Int × Int × Nat)) :=
  [chunk15P0, chunk15P1, chunk15P2, chunk15P3, chunk15P4,
   chunk15P5, chunk15P6, chunk15P7, chunk15P8, chunk15P9]

/-- Scaled `DualCongruenceRow 15` chunks obtained by multiplying `num` by `D15 / den`. -/
def rows15Chunks : List (List (MeasureTheory.DualCongruenceRow 15)) :=
  wit15Chunks.map (·.map fun (lhs, rhs, _, num, den) ↦ ⟨lhs, rhs, -(num * (D15 / den))⟩)

/-- Initial `BucketState` for $X_{15}$ anchored at vertex `0` with multiplier `D15`. -/
def init15 : MeasureTheory.BucketState :=
  MeasureTheory.bucketStateOfChunks 0 D15 rows15Chunks

/-- Boolean check that a single witness row has positive denominator dividing `D15`. -/
def rowDenOk15 (r : List (Fin 15) × List (Fin 15) × List Int × Int × Nat) : Bool :=
  D15 % r.2.2.2.2 == 0 && 0 < r.2.2.2.2

/-- Boolean check that every denominator `den` divides `D15` and is positive. -/
def wit15DenOk : Bool :=
  wit15Chunks.all (·.all rowDenOk15)

/-- Boolean Gram-matrix congruence check for a single witness row. -/
def rowGramOk15 (r : List (Fin 15) × List (Fin 15) × List Int × Int × Nat) : Bool :=
  let (lhs, rhs, sgn, _, _) := r
  lhs.length == rhs.length && sgn.length == lhs.length &&
    sgn.all (fun s ↦ s == 1 || s == -1) &&
    (List.range lhs.length).all fun a ↦
      (List.range lhs.length).all fun b ↦
        let uL := pts15Vec lhs[a]!
        let vL := pts15Vec lhs[b]!
        let uR := pts15Vec rhs[a]!
        let vR := pts15Vec rhs[b]!
        let dL := sgn[a]! * sgn[b]! * dot15 uL vL
        let dR := dot15 uR vR
        let nL := dot15 uL uL * dot15 vL vL
        let nR := dot15 uR uR * dot15 vR vR
        (dL == 0) == (dR == 0) && (0 < dL) == (0 < dR) && dL * dL * nR == dR * dR * nL

/-- Boolean check that all 247 witness rows pass `rowGramOk15`. -/
def wit15GramOk : Bool :=
  wit15Chunks.all (·.all rowGramOk15)

/-- Boolean check that all 15 vectors are nonzero and all 6 triples in `tris15` are
pairwise orthogonal. -/
def tris15OrthOk : Bool :=
  (List.finRange 15).all (fun i ↦ 0 < dot15 (pts15Vec i) (pts15Vec i)) &&
    tris15.all fun T ↦ match T with
      | [i, j, k] =>
        if hi : i < 15 then if hj : j < 15 then if hk : k < 15 then
          dot15 (pts15Vec ⟨i, hi⟩) (pts15Vec ⟨j, hj⟩) == 0 &&
          dot15 (pts15Vec ⟨i, hi⟩) (pts15Vec ⟨k, hk⟩) == 0 &&
          dot15 (pts15Vec ⟨j, hj⟩) (pts15Vec ⟨k, hk⟩) == 0
        else false else false else false
      | _ => false

/-- Boolean check that no two vectors in `pts15Vec` are scalar multiples of each other. -/
def pts15NonCollinearOk : Bool :=
  (List.finRange 15).all fun i ↦
    (List.finRange 15).all fun j ↦
      let p := pts15Vec i
      let q := pts15Vec j
      if p.1 * q.2.1 == p.2.1 * q.1 && p.1 * q.2.2 == p.2.2 * q.1 &&
          p.2.1 * q.2.2 == p.2.2 * q.2.1
      then i == j else true

/-- Kernel check that every denominator divides `D15` and is positive. -/
theorem wit15_den_dvd : wit15DenOk = true := by rfl

/-- Kernel check of Gram-matrix congruence for all 247 dual witness rows. -/
theorem wit15_gram_ok : wit15GramOk = true := by rfl

/-- Kernel check that all 15 vectors have positive norm and all 6 triples in `tris15` are
pairwise orthogonal. -/
theorem tris15_orth_ok : tris15OrthOk = true := by rfl

/-- Kernel check that all 15 vectors represent distinct projective points in $\mathbb{RP}^2$. -/
theorem pts15_noncollinear_ok : pts15NonCollinearOk = true := by rfl

/-- Depth-3 dual bucket verification on prefix `[false, false, false]`. -/
theorem checkBucketPrefix15_000 :
    MeasureTheory.checkBucketPrefix rhs15 15 [false, false, false] init15 tris15 = true := by
  rfl

/-- Depth-3 dual bucket verification on prefix `[false, false, true]`. -/
theorem checkBucketPrefix15_001 :
    MeasureTheory.checkBucketPrefix rhs15 15 [false, false, true] init15 tris15 = true := by
  rfl

/-- Depth-3 dual bucket verification on prefix `[false, true, false]`. -/
theorem checkBucketPrefix15_010 :
    MeasureTheory.checkBucketPrefix rhs15 15 [false, true, false] init15 tris15 = true := by
  rfl

/-- Depth-3 dual bucket verification on prefix `[false, true, true]`. -/
theorem checkBucketPrefix15_011 :
    MeasureTheory.checkBucketPrefix rhs15 15 [false, true, true] init15 tris15 = true := by
  rfl

/-- Depth-3 dual bucket verification on prefix `[true, false, false]`. -/
theorem checkBucketPrefix15_100 :
    MeasureTheory.checkBucketPrefix rhs15 15 [true, false, false] init15 tris15 = true := by
  rfl

/-- Depth-3 dual bucket verification on prefix `[true, false, true]`. -/
theorem checkBucketPrefix15_101 :
    MeasureTheory.checkBucketPrefix rhs15 15 [true, false, true] init15 tris15 = true := by
  rfl

/-- Depth-3 dual bucket verification on prefix `[true, true, false]`. -/
theorem checkBucketPrefix15_110 :
    MeasureTheory.checkBucketPrefix rhs15 15 [true, true, false] init15 tris15 = true := by
  rfl

/-- Depth-3 dual bucket verification on prefix `[true, true, true]`. -/
theorem checkBucketPrefix15_111 :
    MeasureTheory.checkBucketPrefix rhs15 15 [true, true, true] init15 tris15 = true := by
  rfl

/-- Definitional formula for `dot15`. -/
theorem dot15_def (u v : Int × Int × Int) :
    dot15 u v = u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2 := rfl

/-- Definitional formula for `D15`. -/
theorem D15_def : D15 = 312180000000 := rfl

/-- Definitional formula for `rhs15`. -/
theorem rhs15_def : rhs15 = 198660000000 := rfl

/-- Definitional formula for `init15`. -/
theorem init15_def :
    init15 = MeasureTheory.bucketStateOfChunks 0 D15 rows15Chunks := rfl

/-- Every direction vector in `pts15Vec` has strictly positive squared norm. -/
theorem dot15_pos_of_fin (i : Fin 15) : 0 < dot15 (pts15Vec i) (pts15Vec i) := by
  have h := tris15_orth_ok
  rw [tris15OrthOk, Bool.and_eq_true, List.all_eq_true] at h
  have hi := h.1 i (List.mem_finRange i)
  simpa using hi

/-- Every triple in `tris15` consists of three indices `< 15` with pairwise zero dot product. -/
theorem mem_tris15_orth {T : List Nat} (hT : T ∈ tris15) :
    ∃ (i j k : Nat) (hi : i < 15) (hj : j < 15) (hk : k < 15),
      T = [i, j, k] ∧
      dot15 (pts15Vec ⟨i, hi⟩) (pts15Vec ⟨j, hj⟩) = 0 ∧
      dot15 (pts15Vec ⟨i, hi⟩) (pts15Vec ⟨k, hk⟩) = 0 ∧
      dot15 (pts15Vec ⟨j, hj⟩) (pts15Vec ⟨k, hk⟩) = 0 := by
  have h := tris15_orth_ok
  rw [tris15OrthOk, Bool.and_eq_true, List.all_eq_true] at h
  have hT' := List.all_eq_true.mp h.2 T hT
  match T with
  | [i, j, k] =>
    dsimp only at hT'
    split_ifs at hT' with hi hj hk
    simp only [Bool.and_eq_true, beq_iff_eq] at hT'
    exact ⟨i, j, k, hi, hj, hk, rfl, hT'.1.1, hT'.1.2, hT'.2⟩
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => contradiction

/-- Two indices in `Fin 15` whose `pts15Vec` vectors have all vanishing 2×2 minors are equal. -/
theorem eq_of_pts15_collinear {i j : Fin 15}
    (h01 : (pts15Vec i).1 * (pts15Vec j).2.1 = (pts15Vec i).2.1 * (pts15Vec j).1)
    (h02 : (pts15Vec i).1 * (pts15Vec j).2.2 = (pts15Vec i).2.2 * (pts15Vec j).1)
    (h12 : (pts15Vec i).2.1 * (pts15Vec j).2.2 = (pts15Vec i).2.2 * (pts15Vec j).2.1) :
    i = j := by
  have h := pts15_noncollinear_ok
  rw [pts15NonCollinearOk, List.all_eq_true] at h
  have hij := h i (List.mem_finRange i)
  rw [List.all_eq_true] at hij
  have hij' := hij j (List.mem_finRange j)
  dsimp only at hij'
  simp only [h01, h02, h12, beq_self_eq_true, Bool.and_self, ↓reduceIte, beq_iff_eq] at hij'
  exact hij'

/-- Every row in `rows15Chunks.flatten` arises from a Gram-congruent witness row in
`wit15Chunks.flatten`. -/
theorem exists_gram_of_mem_rows15Chunks {r : MeasureTheory.DualCongruenceRow 15}
    (hr : r ∈ rows15Chunks.flatten) :
    ∃ (sgn : List Int) (hlenR : r.lhs.length = r.rhs.length) (hlenS : sgn.length = r.lhs.length),
      (∀ s ∈ sgn, s = 1 ∨ s = -1) ∧
      ∀ (a b : Nat) (ha : a < r.lhs.length) (hb : b < r.lhs.length),
        let uL := pts15Vec r.lhs[a]
        let vL := pts15Vec r.lhs[b]
        let uR := pts15Vec (r.rhs[a]'(ha.trans_eq hlenR))
        let vR := pts15Vec (r.rhs[b]'(hb.trans_eq hlenR))
        let dL := sgn[a]'(ha.trans_eq hlenS.symm) * sgn[b]'(hb.trans_eq hlenS.symm) *
          dot15 uL vL
        let dR := dot15 uR vR
        let nL := dot15 uL uL * dot15 vL vL
        let nR := dot15 uR uR * dot15 vR vR
        0 ≤ dL * dR ∧ dL * dL * nR = dR * dR * nL := by
  rw [rows15Chunks, List.mem_flatten] at hr
  obtain ⟨ch', hch', hr_ch'⟩ := hr
  obtain ⟨ch, hch, rfl⟩ := List.mem_map.mp hch'
  obtain ⟨w, hw_ch, rfl⟩ := List.mem_map.mp hr_ch'
  rcases w with ⟨lhs, rhs, sgn, num, den⟩
  have hgram := wit15_gram_ok
  rw [wit15GramOk, List.all_eq_true] at hgram
  have hch_ok := hgram ch hch
  rw [List.all_eq_true] at hch_ok
  have hw_ok := hch_ok (lhs, rhs, sgn, num, den) hw_ch
  dsimp only [rowGramOk15] at hw_ok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true,
    List.mem_range] at hw_ok
  rcases hw_ok with ⟨⟨⟨hlenR, hlenS⟩, hsgn⟩, hpairs⟩
  refine ⟨sgn, hlenR, hlenS, hsgn, fun a b ha hb ↦ ?_⟩
  have hab := hpairs a ha b hb
  simp only [decide_eq_decide] at hab
  have haR : a < rhs.length := ha.trans_eq hlenR
  have hbR : b < rhs.length := hb.trans_eq hlenR
  have haS : a < sgn.length := ha.trans_eq hlenS.symm
  have hbS : b < sgn.length := hb.trans_eq hlenS.symm
  rw [getElem!_pos lhs a ha, getElem!_pos lhs b hb,
    getElem!_pos rhs a haR, getElem!_pos rhs b hbR,
    getElem!_pos sgn a haS, getElem!_pos sgn b hbS] at hab
  rcases hab with ⟨⟨hzero, hpos⟩, hsq⟩
  refine ⟨?_, hsq⟩
  set dL := sgn[a] * sgn[b] * dot15 (pts15Vec lhs[a]) (pts15Vec lhs[b])
  set dR := dot15 (pts15Vec rhs[a]) (pts15Vec rhs[b])
  rcases lt_trichotomy dL 0 with hL | hL | hL <;>
    rcases lt_trichotomy dR 0 with hR | hR | hR
  · nlinarith
  · simp [hR, ne_of_lt hL] at hzero
  · have h1 : ¬ (0 < dL) := not_lt.mpr (le_of_lt hL)
    simp [h1, hR] at hpos
  · simp [hL, ne_of_lt hR] at hzero
  · simp [hL, hR]
  · simp [hL, ne_of_gt hR] at hzero
  · have h2 : ¬ (0 < dR) := not_lt.mpr (le_of_lt hR)
    simp [hL, h2] at hpos
  · simp [ne_of_gt hL, hR] at hzero
  · nlinarith

end ProbeX15Cert

end EuclideanGeometry

end Papers.arxiv_2611_23097
