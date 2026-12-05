module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roozbeh Pournader, "Completing the Boundary
   Case of the Mahmoodian-Mirzakhani Conjecture and 117 New Computational 5-Cycle Decompositions
   of Complete Tripartite Graphs", arXiv:2608.17227 (arXiv:2608.17227v1),
   https://arxiv.org/abs/2608.17227v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17227.NecessaryConditions

import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Papers.arxiv_2608_17227.CertBatch01
import Papers.arxiv_2608_17227.CertBatch02
import Papers.arxiv_2608_17227.CertBatch03
import Papers.arxiv_2608_17227.CertBatch04
import Papers.arxiv_2608_17227.CertBatch05
import Papers.arxiv_2608_17227.CertBatch06
import Papers.arxiv_2608_17227.CertBatch07
import Papers.arxiv_2608_17227.CertBatch08
import Papers.arxiv_2608_17227.CertBatch09
import Papers.arxiv_2608_17227.CertBatch10
import Papers.arxiv_2608_17227.CertBatch11
import Papers.arxiv_2608_17227.CertBatch12
import Papers.arxiv_2608_17227.CertBatch13
import Papers.arxiv_2608_17227.CertBatch14
import Papers.arxiv_2608_17227.CertBatch15
import Papers.arxiv_2608_17227.CertBatch16
import Papers.arxiv_2608_17227.CertBatch17
import Papers.arxiv_2608_17227.CertBatch18
import Papers.arxiv_2608_17227.CertBatch19
import Papers.arxiv_2608_17227.CertBatch20
import Papers.arxiv_2608_17227.CertBatch21
import Papers.arxiv_2608_17227.CertBatch22
import Papers.arxiv_2608_17227.CertBatch23
import Papers.arxiv_2608_17227.CertBatch24
import Papers.arxiv_2608_17227.CertBatch25
import Papers.arxiv_2608_17227.CertBatch26
import Papers.arxiv_2608_17227.CertBatch27
import Papers.arxiv_2608_17227.CertBatch28
import Papers.arxiv_2608_17227.CertBatch29
import Papers.arxiv_2608_17227.CertBatch30
import Papers.arxiv_2608_17227.CertBatch31
import Papers.arxiv_2608_17227.CertBatch32
import Papers.arxiv_2608_17227.CertBatch33
import Papers.arxiv_2608_17227.CertBatch34
import Papers.arxiv_2608_17227.CertBatch35
import Papers.arxiv_2608_17227.CertBatch36
import Papers.arxiv_2608_17227.CertBatch37
import Papers.arxiv_2608_17227.CertBatch38
import Papers.arxiv_2608_17227.CertBatch39
import Papers.arxiv_2608_17227.CertBatch40
import Papers.arxiv_2608_17227.CertK9

/-!
# The 117 Computational 5-Cycle Decompositions of Complete Tripartite Graphs

This module assembles the 117 verified computational $5$-cycle decomposition certificates for
complete tripartite graphs $K_{r,s,t}$ with $|E(K_{r,s,t})| < 4400$, verifies their
Mahmoodian–Mirzakhani admissibility and forced singleton-type cycle counts, and proves
existence of $5$-cycle decompositions with exact singleton counts for all 117 triples under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_17227.computationalTableEntries`,
  `Papers.arxiv_2608_17227.computationalTableEntries_def`,
  `Papers.arxiv_2608_17227.computationalTableEntries_length`: the 117 tuples
  `(r, s, t, E, x_A, x_B, x_C)` of verified computational instances in exact table order.
* `Papers.arxiv_2608_17227.computationalTableTriples`,
  `Papers.arxiv_2608_17227.computationalTableTriples_def`,
  `Papers.arxiv_2608_17227.computationalTableTriples_length`,
  `Papers.arxiv_2608_17227.computationalTableTriples_nodup`: the 117 distinct triples
  `(r, s, t)` of verified computational instances.
* `Papers.arxiv_2608_17227.computationalTableEntries_admissible_and_counts`,
  `Papers.arxiv_2608_17227.computationalTableTriples_admissible`,
  `Papers.arxiv_2608_17227.computationalTableTriples_boundary_filter`: verification of oddness,
  ordering `r ≤ s ≤ t`, edge count `E = r * s + r * t + s * t < 4400`, Mahmoodian–Mirzakhani
  admissibility, forced singleton counts `(x_A, x_B, x_C)`, and uniqueness of the boundary
  instance `(15, 21, 35)` in the computational table.
* `Papers.arxiv_2608_17227.computational_table_hasFiveCycleDecomposition`: every triple
  `(r, s, t)` in `computationalTableTriples` admits a $5$-cycle decomposition of
  `completeTripartiteGraph r s t`.
* `Papers.arxiv_2608_17227.computational_table_exists_decomp_with_counts`: every entry
  `(r, s, t, E, x_A, x_B, x_C)` in `computationalTableEntries` admits an indexed `(E / 5)`-cycle
  decomposition of `completeTripartiteGraph r s t` with `#edgeFinset = E` and singleton-part
  cycle counts `(x_A, x_B, x_C)`.

## Source correspondence

Anchored to `tripartite_5_cycle.tex` (arXiv:2608.17227v1):

* Section 5.3 (`\label{subsec:117cases}`, lines 581–616) and Table 1
  (`\label{tab:computational-cases}`, lines 633–713): `computationalTableEntries`,
  `computationalTableTriples`, `computationalTableEntries_admissible_and_counts`,
  `computationalTableTriples_boundary_filter`, `computational_table_exists_decomp_with_counts`.
* Proposition 5.1 (`\label{prop:computational}`, lines 617–627):
  `computational_table_hasFiveCycleDecomposition`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_17227

open SimpleGraph Finset

/-! ### The 117-Entry Computational Table -/

/-- All 117 tuples `(r, s, t, E, x_A, x_B, x_C)` of computationally certified complete
tripartite graphs $K_{r,s,t}$ with edge count `E = r * s + r * t + s * t < 4400` and forced
singleton-type counts `(x_A, x_B, x_C)`. -/
def computationalTableEntries : List (ℕ × ℕ × ℕ × ℕ × ℤ × ℤ × ℤ) :=
  [(9, 19, 23, 815, 137, 22, 4), (11, 17, 21, 775, 101, 38, 16),
   (11, 21, 27, 1095, 174, 39, 6), (11, 27, 31, 1475, 271, 23, 1),
   (13, 19, 29, 1175, 158, 71, 6), (13, 21, 23, 1055, 136, 44, 31),
   (13, 23, 31, 1415, 215, 60, 8), (13, 31, 33, 1855, 326, 29, 16),
   (15, 21, 25, 1215, 141, 66, 36), (15, 21, 35, 1575, 210, 105, 0),
   (15, 23, 25, 1295, 158, 58, 43), (15, 23, 35, 1675, 235, 95, 5),
   (15, 25, 27, 1455, 192, 57, 42), (15, 25, 29, 1535, 209, 64, 34),
   (15, 25, 31, 1615, 226, 71, 26), (15, 25, 33, 1695, 243, 78, 18),
   (15, 25, 35, 1775, 260, 85, 10), (15, 25, 37, 1855, 277, 92, 2),
   (15, 27, 35, 1875, 285, 75, 15), (15, 29, 35, 1975, 310, 65, 20),
   (15, 31, 35, 2075, 335, 55, 25), (15, 33, 35, 2175, 360, 45, 30),
   (15, 35, 37, 2375, 410, 40, 25), (15, 35, 39, 2475, 435, 45, 15),
   (15, 35, 41, 2575, 460, 50, 5), (17, 19, 27, 1295, 127, 100, 32),
   (17, 21, 31, 1535, 172, 110, 25), (17, 25, 35, 1895, 248, 108, 23),
   (17, 27, 29, 1735, 218, 73, 56), (17, 27, 39, 2175, 309, 114, 12),
   (17, 29, 37, 2195, 317, 95, 27), (17, 31, 41, 2495, 386, 99, 14),
   (17, 35, 45, 2935, 494, 89, 4), (17, 37, 39, 2735, 448, 58, 41),
   (17, 39, 47, 3295, 587, 70, 2), (17, 47, 49, 3935, 758, 23, 6),
   (19, 23, 29, 1655, 168, 110, 53), (19, 23, 39, 2075, 241, 163, 11),
   (19, 25, 35, 2015, 236, 131, 36), (19, 27, 37, 2215, 278, 130, 35),
   (19, 29, 33, 2135, 265, 100, 62), (19, 29, 43, 2615, 362, 147, 14),
   (19, 33, 39, 2655, 378, 105, 48), (19, 35, 45, 3095, 478, 118, 23),
   (19, 37, 47, 3335, 536, 113, 18), (19, 39, 43, 3235, 515, 85, 47),
   (19, 43, 49, 3855, 668, 80, 23), (21, 23, 33, 1935, 186, 153, 48),
   (21, 23, 43, 2375, 257, 214, 4), (21, 25, 35, 2135, 224, 154, 49),
   (21, 25, 45, 2595, 303, 213, 3), (21, 27, 31, 2055, 213, 120, 78),
   (21, 27, 41, 2535, 300, 177, 30), (21, 31, 37, 2575, 316, 131, 68),
   (21, 31, 47, 3095, 419, 184, 16), (21, 33, 43, 3015, 408, 150, 45),
   (21, 35, 45, 3255, 462, 147, 42), (21, 37, 41, 3155, 443, 115, 73),
   (21, 37, 51, 3735, 570, 162, 15), (21, 41, 47, 3775, 586, 116, 53),
   (21, 43, 53, 4295, 710, 127, 22), (23, 25, 35, 2255, 212, 177, 62),
   (23, 25, 45, 2735, 289, 244, 14), (23, 29, 39, 2695, 296, 179, 64),
   (23, 29, 49, 3215, 389, 242, 12), (23, 31, 33, 2495, 262, 130, 107),
   (23, 31, 43, 3035, 363, 191, 53), (23, 33, 41, 3055, 371, 166, 74),
   (23, 33, 51, 3615, 480, 225, 18), (23, 35, 45, 3415, 446, 176, 61),
   (23, 35, 55, 3995, 563, 233, 3), (23, 39, 49, 3935, 562, 170, 55),
   (23, 41, 43, 3695, 512, 125, 102), (23, 41, 53, 4335, 653, 176, 38),
   (23, 43, 51, 4355, 661, 151, 59), (25, 27, 35, 2495, 223, 188, 88),
   (25, 27, 45, 3015, 306, 261, 36), (25, 29, 35, 2615, 246, 176, 101),
   (25, 29, 45, 3155, 337, 247, 47), (25, 31, 35, 2735, 269, 164, 114),
   (25, 31, 45, 3295, 368, 233, 58), (25, 31, 55, 3855, 467, 302, 2),
   (25, 33, 35, 2855, 292, 152, 127), (25, 33, 45, 3435, 399, 219, 69),
   (25, 33, 55, 4015, 506, 286, 11), (25, 35, 37, 3095, 338, 153, 128),
   (25, 35, 39, 3215, 361, 166, 116), (25, 35, 41, 3335, 384, 179, 104),
   (25, 35, 43, 3455, 407, 192, 92), (25, 35, 45, 3575, 430, 205, 80),
   (25, 35, 47, 3695, 453, 218, 68), (25, 35, 49, 3815, 476, 231, 56),
   (25, 35, 51, 3935, 499, 244, 44), (25, 35, 53, 4055, 522, 257, 32),
   (25, 35, 55, 4175, 545, 270, 20), (25, 35, 57, 4295, 568, 283, 8),
   (25, 37, 45, 3715, 461, 191, 91), (25, 37, 55, 4335, 584, 254, 29),
   (25, 39, 45, 3855, 492, 177, 102), (25, 41, 45, 3995, 523, 163, 113),
   (25, 43, 45, 4135, 554, 149, 124), (27, 29, 37, 2855, 251, 214, 106),
   (27, 29, 47, 3415, 340, 293, 50), (27, 31, 41, 3215, 314, 232, 97),
   (27, 31, 51, 3795, 411, 309, 39), (27, 35, 45, 3735, 414, 234, 99),
   (27, 35, 55, 4355, 527, 307, 37), (27, 37, 49, 4135, 493, 248, 86),
   (29, 33, 39, 3375, 306, 228, 141), (29, 33, 49, 3995, 409, 311, 79),
   (29, 35, 45, 3895, 398, 263, 118), (29, 37, 47, 4175, 452, 264, 119),
   (29, 39, 43, 4055, 433, 218, 160), (31, 33, 43, 3775, 332, 289, 134),
   (31, 35, 45, 4055, 382, 292, 137), (31, 37, 41, 3935, 365, 242, 180),
   (33, 35, 45, 4215, 366, 321, 156)]

/-- Definitional expansion of `computationalTableEntries`. -/
theorem computationalTableEntries_def :
    computationalTableEntries =
      [(9, 19, 23, 815, 137, 22, 4), (11, 17, 21, 775, 101, 38, 16),
       (11, 21, 27, 1095, 174, 39, 6), (11, 27, 31, 1475, 271, 23, 1),
       (13, 19, 29, 1175, 158, 71, 6), (13, 21, 23, 1055, 136, 44, 31),
       (13, 23, 31, 1415, 215, 60, 8), (13, 31, 33, 1855, 326, 29, 16),
       (15, 21, 25, 1215, 141, 66, 36), (15, 21, 35, 1575, 210, 105, 0),
       (15, 23, 25, 1295, 158, 58, 43), (15, 23, 35, 1675, 235, 95, 5),
       (15, 25, 27, 1455, 192, 57, 42), (15, 25, 29, 1535, 209, 64, 34),
       (15, 25, 31, 1615, 226, 71, 26), (15, 25, 33, 1695, 243, 78, 18),
       (15, 25, 35, 1775, 260, 85, 10), (15, 25, 37, 1855, 277, 92, 2),
       (15, 27, 35, 1875, 285, 75, 15), (15, 29, 35, 1975, 310, 65, 20),
       (15, 31, 35, 2075, 335, 55, 25), (15, 33, 35, 2175, 360, 45, 30),
       (15, 35, 37, 2375, 410, 40, 25), (15, 35, 39, 2475, 435, 45, 15),
       (15, 35, 41, 2575, 460, 50, 5), (17, 19, 27, 1295, 127, 100, 32),
       (17, 21, 31, 1535, 172, 110, 25), (17, 25, 35, 1895, 248, 108, 23),
       (17, 27, 29, 1735, 218, 73, 56), (17, 27, 39, 2175, 309, 114, 12),
       (17, 29, 37, 2195, 317, 95, 27), (17, 31, 41, 2495, 386, 99, 14),
       (17, 35, 45, 2935, 494, 89, 4), (17, 37, 39, 2735, 448, 58, 41),
       (17, 39, 47, 3295, 587, 70, 2), (17, 47, 49, 3935, 758, 23, 6),
       (19, 23, 29, 1655, 168, 110, 53), (19, 23, 39, 2075, 241, 163, 11),
       (19, 25, 35, 2015, 236, 131, 36), (19, 27, 37, 2215, 278, 130, 35),
       (19, 29, 33, 2135, 265, 100, 62), (19, 29, 43, 2615, 362, 147, 14),
       (19, 33, 39, 2655, 378, 105, 48), (19, 35, 45, 3095, 478, 118, 23),
       (19, 37, 47, 3335, 536, 113, 18), (19, 39, 43, 3235, 515, 85, 47),
       (19, 43, 49, 3855, 668, 80, 23), (21, 23, 33, 1935, 186, 153, 48),
       (21, 23, 43, 2375, 257, 214, 4), (21, 25, 35, 2135, 224, 154, 49),
       (21, 25, 45, 2595, 303, 213, 3), (21, 27, 31, 2055, 213, 120, 78),
       (21, 27, 41, 2535, 300, 177, 30), (21, 31, 37, 2575, 316, 131, 68),
       (21, 31, 47, 3095, 419, 184, 16), (21, 33, 43, 3015, 408, 150, 45),
       (21, 35, 45, 3255, 462, 147, 42), (21, 37, 41, 3155, 443, 115, 73),
       (21, 37, 51, 3735, 570, 162, 15), (21, 41, 47, 3775, 586, 116, 53),
       (21, 43, 53, 4295, 710, 127, 22), (23, 25, 35, 2255, 212, 177, 62),
       (23, 25, 45, 2735, 289, 244, 14), (23, 29, 39, 2695, 296, 179, 64),
       (23, 29, 49, 3215, 389, 242, 12), (23, 31, 33, 2495, 262, 130, 107),
       (23, 31, 43, 3035, 363, 191, 53), (23, 33, 41, 3055, 371, 166, 74),
       (23, 33, 51, 3615, 480, 225, 18), (23, 35, 45, 3415, 446, 176, 61),
       (23, 35, 55, 3995, 563, 233, 3), (23, 39, 49, 3935, 562, 170, 55),
       (23, 41, 43, 3695, 512, 125, 102), (23, 41, 53, 4335, 653, 176, 38),
       (23, 43, 51, 4355, 661, 151, 59), (25, 27, 35, 2495, 223, 188, 88),
       (25, 27, 45, 3015, 306, 261, 36), (25, 29, 35, 2615, 246, 176, 101),
       (25, 29, 45, 3155, 337, 247, 47), (25, 31, 35, 2735, 269, 164, 114),
       (25, 31, 45, 3295, 368, 233, 58), (25, 31, 55, 3855, 467, 302, 2),
       (25, 33, 35, 2855, 292, 152, 127), (25, 33, 45, 3435, 399, 219, 69),
       (25, 33, 55, 4015, 506, 286, 11), (25, 35, 37, 3095, 338, 153, 128),
       (25, 35, 39, 3215, 361, 166, 116), (25, 35, 41, 3335, 384, 179, 104),
       (25, 35, 43, 3455, 407, 192, 92), (25, 35, 45, 3575, 430, 205, 80),
       (25, 35, 47, 3695, 453, 218, 68), (25, 35, 49, 3815, 476, 231, 56),
       (25, 35, 51, 3935, 499, 244, 44), (25, 35, 53, 4055, 522, 257, 32),
       (25, 35, 55, 4175, 545, 270, 20), (25, 35, 57, 4295, 568, 283, 8),
       (25, 37, 45, 3715, 461, 191, 91), (25, 37, 55, 4335, 584, 254, 29),
       (25, 39, 45, 3855, 492, 177, 102), (25, 41, 45, 3995, 523, 163, 113),
       (25, 43, 45, 4135, 554, 149, 124), (27, 29, 37, 2855, 251, 214, 106),
       (27, 29, 47, 3415, 340, 293, 50), (27, 31, 41, 3215, 314, 232, 97),
       (27, 31, 51, 3795, 411, 309, 39), (27, 35, 45, 3735, 414, 234, 99),
       (27, 35, 55, 4355, 527, 307, 37), (27, 37, 49, 4135, 493, 248, 86),
       (29, 33, 39, 3375, 306, 228, 141), (29, 33, 49, 3995, 409, 311, 79),
       (29, 35, 45, 3895, 398, 263, 118), (29, 37, 47, 4175, 452, 264, 119),
       (29, 39, 43, 4055, 433, 218, 160), (31, 33, 43, 3775, 332, 289, 134),
       (31, 35, 45, 4055, 382, 292, 137), (31, 37, 41, 3935, 365, 242, 180),
       (33, 35, 45, 4215, 366, 321, 156)]
  := by
  rfl

/-- The computational table contains `117` entries. -/
@[simp]
theorem computationalTableEntries_length : computationalTableEntries.length = 117 := by
  rfl

/-- All 117 triples `(r, s, t)` in `computationalTableEntries`, in exact order. -/
def computationalTableTriples : List (ℕ × ℕ × ℕ) :=
  computationalTableEntries.map (fun row ↦ (row.1, row.2.1, row.2.2.1))

/-- Definitional expansion of `computationalTableTriples`. -/
theorem computationalTableTriples_def :
    computationalTableTriples =
      computationalTableEntries.map (fun row ↦ (row.1, row.2.1, row.2.2.1)) := by
  rfl

/-- The list `computationalTableTriples` has length `117`. -/
@[simp]
theorem computationalTableTriples_length : computationalTableTriples.length = 117 := by
  rfl

/-! ### Distinctness, Admissibility, and Forced Singleton Counts -/

private def tripleLexLt (p q : ℕ × ℕ × ℕ) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ (p.2.1 < q.2.1 ∨ (p.2.1 = q.2.1 ∧ p.2.2 < q.2.2)))

private def decideTripleLexLt (p q : ℕ × ℕ × ℕ) : Bool :=
  decide (p.1 < q.1) ||
    (decide (p.1 = q.1) &&
      (decide (p.2.1 < q.2.1) || (decide (p.2.1 = q.2.1) && decide (p.2.2 < q.2.2))))

private lemma decideTripleLexLt_iff (p q : ℕ × ℕ × ℕ) :
    decideTripleLexLt p q = true ↔ tripleLexLt p q := by
  simp [decideTripleLexLt, tripleLexLt]

private lemma tripleLexLt_trans {a b c : ℕ × ℕ × ℕ}
    (hab : tripleLexLt a b) (hbc : tripleLexLt b c) : tripleLexLt a c := by
  dsimp only [tripleLexLt] at hab hbc ⊢
  omega

private lemma tripleLexLt_irrefl (a : ℕ × ℕ × ℕ) : ¬ tripleLexLt a a := by
  dsimp only [tripleLexLt]
  omega

private def checkStrictlySorted : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decideTripleLexLt a b && checkStrictlySorted (b :: rest)

private lemma sorted_all_lt_and_nodup :
    ∀ (a : ℕ × ℕ × ℕ) (rest : List (ℕ × ℕ × ℕ)),
      checkStrictlySorted (a :: rest) = true →
        (∀ x ∈ rest, tripleLexLt a x) ∧ (a :: rest).Nodup
  | a, [], _ => ⟨by simp, List.nodup_singleton a⟩
  | a, b :: rest, h => by
    simp only [checkStrictlySorted, Bool.and_eq_true, decideTripleLexLt_iff] at h
    obtain ⟨ih_lt, ih_nodup⟩ := sorted_all_lt_and_nodup b rest h.2
    have hall : ∀ x ∈ b :: rest, tripleLexLt a x := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact h.1
      · exact tripleLexLt_trans h.1 (ih_lt x hmem)
    refine ⟨hall, List.nodup_cons.mpr ⟨?_, ih_nodup⟩⟩
    intro ha
    exact tripleLexLt_irrefl a (hall a ha)

private lemma nodup_of_checkStrictlySorted :
    ∀ {l : List (ℕ × ℕ × ℕ)}, checkStrictlySorted l = true → l.Nodup
  | [], _ => List.nodup_nil
  | a :: rest, h => (sorted_all_lt_and_nodup a rest h).2

private lemma computationalTableTriples_strictlySorted :
    checkStrictlySorted computationalTableTriples = true :=
  rfl

/-- All `117` triples in `computationalTableTriples` are pairwise distinct. -/
theorem computationalTableTriples_nodup : computationalTableTriples.Nodup := by
  exact nodup_of_checkStrictlySorted computationalTableTriples_strictlySorted

private def checkTableEntry (row : ℕ × ℕ × ℕ × ℕ × ℤ × ℤ × ℤ) : Bool :=
  let (r, s, t, E, xA, xB, xC) := row
  decide (r % 2 = 1) && decide (s % 2 = 1) && decide (t % 2 = 1) &&
    decide (r ≤ s) && decide (s ≤ t) &&
    decide (E = r * s + r * t + s * t) && decide (E < 4400) &&
    decide (E % 5 = 0) && decide (t * (r + s) ≤ 4 * r * s) &&
    decide (10 * xA = 4 * (s : ℤ) * t - r * s - r * t) &&
    decide (10 * xB = 4 * (r : ℤ) * t - r * s - s * t) &&
    decide (10 * xC = 4 * (r : ℤ) * s - r * t - s * t) &&
    decide (5 * (xA + xB + xC) = (E : ℤ))

private lemma computationalTableEntries_all_check :
    computationalTableEntries.all checkTableEntry = true :=
  rfl

/-- Every entry `(r, s, t, E, xA, xB, xC)` of `computationalTableEntries` consists of odd part
sizes `r ≤ s ≤ t` with `E = r * s + r * t + s * t < 4400`, satisfies
`IsMahmoodianMirzakhaniAdmissible r s t`, and matches the forced singleton-part counts
`forcedSingletonA`, `forcedSingletonB`, `forcedSingletonC` with `5 * (xA + xB + xC) = E`. -/
theorem computationalTableEntries_admissible_and_counts
    {r s t E : ℕ} {xA xB xC : ℤ}
    (hmem : (r, s, t, E, xA, xB, xC) ∈ computationalTableEntries) :
    Odd r ∧ Odd s ∧ Odd t ∧ r ≤ s ∧ s ≤ t ∧
      E = r * s + r * t + s * t ∧ E < 4400 ∧
      IsMahmoodianMirzakhaniAdmissible r s t ∧
      forcedSingletonA r s t = xA ∧
      forcedSingletonB r s t = xB ∧
      forcedSingletonC r s t = xC ∧
      5 * (xA + xB + xC) = (E : ℤ) := by
  have hchk : checkTableEntry (r, s, t, E, xA, xB, xC) = true :=
    List.all_eq_true.mp computationalTableEntries_all_check _ hmem
  dsimp only [checkTableEntry] at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hchk
  rcases hchk with ⟨hr2, hs2, ht2, hrs, hst, hE, hElt, hE5, hbd, hxA, hxB, hxC, hsum⟩
  have hpar : r % 2 = s % 2 ∧ s % 2 = t % 2 := ⟨hr2.trans hs2.symm, hs2.trans ht2.symm⟩
  have hdvd : 5 ∣ (r * s + r * t + s * t) := by omega
  have hadm : IsMahmoodianMirzakhaniAdmissible r s t :=
    isMahmoodianMirzakhaniAdmissible_of_le (by omega) hrs hst hpar hdvd hbd
  have hA := ten_mul_forcedSingletonA hpar hdvd
  have hB := ten_mul_forcedSingletonB hpar hdvd
  have hC := ten_mul_forcedSingletonC hpar hdvd
  exact ⟨Nat.odd_iff.mpr hr2, Nat.odd_iff.mpr hs2, Nat.odd_iff.mpr ht2, hrs, hst,
    hE, hElt, hadm, by linarith, by linarith, by linarith, hsum⟩

/-- Every triple `(r, s, t)` in `computationalTableTriples` consists of odd part sizes `r ≤ s ≤ t`
with fewer than `4400` edges satisfying `IsMahmoodianMirzakhaniAdmissible r s t`. -/
theorem computationalTableTriples_admissible {r s t : ℕ}
    (hmem : (r, s, t) ∈ computationalTableTriples) :
    Odd r ∧ Odd s ∧ Odd t ∧ r ≤ s ∧ s ≤ t ∧
      r * s + r * t + s * t < 4400 ∧
      IsMahmoodianMirzakhaniAdmissible r s t := by
  rw [computationalTableTriples_def, List.mem_map] at hmem
  rcases hmem with ⟨⟨r0, s0, t0, E, xA, xB, xC⟩, hrow, heq⟩
  simp only [Prod.mk.injEq] at heq
  rcases heq with ⟨rfl, rfl, rfl⟩
  obtain ⟨hrodd, hsodd, htodd, hrs, hst, hE, hElt, hadm, -⟩ :=
    computationalTableEntries_admissible_and_counts hrow
  exact ⟨hrodd, hsodd, htodd, hrs, hst, hE ▸ hElt, hadm⟩

/-- Among the `117` triples in `computationalTableTriples`, `(15, 21, 35)` is the unique triple
lying on the extremal Mahmoodian–Mirzakhani boundary `t * (r + s) = 4 * r * s`. -/
theorem computationalTableTriples_boundary_filter :
    computationalTableTriples.filter
      (fun p ↦ decide (p.2.2 * (p.1 + p.2.1) = 4 * p.1 * p.2.1)) = [(15, 21, 35)] := by
  rfl

/-! ### Existence of 5-Cycle Decompositions for All 117 Triples -/

private lemma mem_cons_decomp {r s t a b c : ℕ} {rest : List (ℕ × ℕ × ℕ)}
    (hhead : HasFiveCycleDecomposition (completeTripartiteGraph a b c))
    (htail : (r, s, t) ∈ rest →
      HasFiveCycleDecomposition (completeTripartiteGraph r s t))
    (hmem : (r, s, t) ∈ (a, b, c) :: rest) :
    HasFiveCycleDecomposition (completeTripartiteGraph r s t) := by
  rcases List.mem_cons.mp hmem with heq | hrest
  · rcases Prod.mk.inj heq with ⟨rfl, heq1⟩
    rcases Prod.mk.inj heq1 with ⟨rfl, rfl⟩
    exact hhead
  · exact htail hrest

private lemma mem_nil_decomp {r s t : ℕ}
    (hmem : (r, s, t) ∈ ([] : List (ℕ × ℕ × ℕ))) :
    HasFiveCycleDecomposition (completeTripartiteGraph r s t) :=
  False.elim (List.not_mem_nil hmem)

private def triplesChunk1 : List (ℕ × ℕ × ℕ) :=
  [(9, 19, 23), (11, 17, 21), (11, 21, 27), (11, 27, 31),
   (13, 19, 29), (13, 21, 23), (13, 23, 31), (13, 31, 33),
   (15, 21, 25), (15, 21, 35), (15, 23, 25), (15, 23, 35),
   (15, 25, 27), (15, 25, 29), (15, 25, 31), (15, 25, 33),
   (15, 25, 35), (15, 25, 37), (15, 27, 35), (15, 29, 35),
   (15, 31, 35), (15, 33, 35), (15, 35, 37), (15, 35, 39),
   (15, 35, 41), (17, 19, 27), (17, 21, 31), (17, 25, 35),
   (17, 27, 29), (17, 27, 39), (17, 29, 37), (17, 31, 41),
   (17, 35, 45), (17, 37, 39), (17, 39, 47), (17, 47, 49),
   (19, 23, 29), (19, 23, 39), (19, 25, 35)]

private lemma hasFiveCycleDecomposition_chunk1 {r s t : ℕ} :
    (r, s, t) ∈ triplesChunk1 →
      HasFiveCycleDecomposition (completeTripartiteGraph r s t) :=
  mem_cons_decomp hasFiveCycleDecomposition_K_9_19_23 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_11_17_21 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_11_21_27 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_11_27_31 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_13_19_29 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_13_21_23 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_13_23_31 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_13_31_33 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_15_21_25 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_15_21_35 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_15_23_25 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_15_23_35 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_15_25_27 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_15_25_29 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_15_25_31 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_15_25_33 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_15_25_35 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_15_25_37 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_15_27_35 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_15_29_35 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_15_31_35 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_15_33_35 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_15_35_37 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_15_35_39 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_15_35_41 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_17_19_27 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_17_21_31 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_17_25_35 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_17_27_29 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_17_27_39 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_17_29_37 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_17_31_41 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_17_35_45 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_17_37_39 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_17_39_47 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_17_47_49 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_19_23_29 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_19_23_39 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_19_25_35 <|
  mem_nil_decomp

private def triplesChunk2 : List (ℕ × ℕ × ℕ) :=
  [(19, 27, 37), (19, 29, 33), (19, 29, 43), (19, 33, 39),
   (19, 35, 45), (19, 37, 47), (19, 39, 43), (19, 43, 49),
   (21, 23, 33), (21, 23, 43), (21, 25, 35), (21, 25, 45),
   (21, 27, 31), (21, 27, 41), (21, 31, 37), (21, 31, 47),
   (21, 33, 43), (21, 35, 45), (21, 37, 41), (21, 37, 51),
   (21, 41, 47), (21, 43, 53), (23, 25, 35), (23, 25, 45),
   (23, 29, 39), (23, 29, 49), (23, 31, 33), (23, 31, 43),
   (23, 33, 41), (23, 33, 51), (23, 35, 45), (23, 35, 55),
   (23, 39, 49), (23, 41, 43), (23, 41, 53), (23, 43, 51),
   (25, 27, 35), (25, 27, 45), (25, 29, 35)]

private lemma hasFiveCycleDecomposition_chunk2 {r s t : ℕ} :
    (r, s, t) ∈ triplesChunk2 →
      HasFiveCycleDecomposition (completeTripartiteGraph r s t) :=
  mem_cons_decomp hasFiveCycleDecomposition_K_19_27_37 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_19_29_33 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_19_29_43 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_19_33_39 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_19_35_45 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_19_37_47 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_19_39_43 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_19_43_49 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_21_23_33 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_21_23_43 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_21_25_35 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_21_25_45 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_21_27_31 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_21_27_41 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_21_31_37 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_21_31_47 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_21_33_43 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_21_35_45 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_21_37_41 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_21_37_51 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_21_41_47 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_21_43_53 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_23_25_35 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_23_25_45 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_23_29_39 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_23_29_49 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_23_31_33 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_23_31_43 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_23_33_41 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_23_33_51 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_23_35_45 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_23_35_55 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_23_39_49 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_23_41_43 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_23_41_53 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_23_43_51 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_25_27_35 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_25_27_45 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_25_29_35 <|
  mem_nil_decomp

private def triplesChunk3 : List (ℕ × ℕ × ℕ) :=
  [(25, 29, 45), (25, 31, 35), (25, 31, 45), (25, 31, 55),
   (25, 33, 35), (25, 33, 45), (25, 33, 55), (25, 35, 37),
   (25, 35, 39), (25, 35, 41), (25, 35, 43), (25, 35, 45),
   (25, 35, 47), (25, 35, 49), (25, 35, 51), (25, 35, 53),
   (25, 35, 55), (25, 35, 57), (25, 37, 45), (25, 37, 55),
   (25, 39, 45), (25, 41, 45), (25, 43, 45), (27, 29, 37),
   (27, 29, 47), (27, 31, 41), (27, 31, 51), (27, 35, 45),
   (27, 35, 55), (27, 37, 49), (29, 33, 39), (29, 33, 49),
   (29, 35, 45), (29, 37, 47), (29, 39, 43), (31, 33, 43),
   (31, 35, 45), (31, 37, 41), (33, 35, 45)]

private lemma hasFiveCycleDecomposition_chunk3 {r s t : ℕ} :
    (r, s, t) ∈ triplesChunk3 →
      HasFiveCycleDecomposition (completeTripartiteGraph r s t) :=
  mem_cons_decomp hasFiveCycleDecomposition_K_25_29_45 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_25_31_35 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_25_31_45 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_25_31_55 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_25_33_35 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_25_33_45 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_25_33_55 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_25_35_37 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_25_35_39 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_25_35_41 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_25_35_43 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_25_35_45 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_25_35_47 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_25_35_49 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_25_35_51 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_25_35_53 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_25_35_55 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_25_35_57 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_25_37_45 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_25_37_55 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_25_39_45 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_25_41_45 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_25_43_45 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_27_29_37 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_27_29_47 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_27_31_41 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_27_31_51 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_27_35_45 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_27_35_55 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_27_37_49 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_29_33_39 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_29_33_49 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_29_35_45 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_29_37_47 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_29_39_43 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_31_33_43 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_31_35_45 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_31_37_41 <|
  mem_cons_decomp hasFiveCycleDecomposition_K_33_35_45 <|
  mem_nil_decomp

private lemma computationalTableTriples_eq_chunks :
    computationalTableTriples = triplesChunk1 ++ (triplesChunk2 ++ triplesChunk3) :=
  rfl

/-- Every triple `(r, s, t)` in the 117-entry computational table admits a $5$-cycle
decomposition of `completeTripartiteGraph r s t`. -/
theorem computational_table_hasFiveCycleDecomposition {r s t : ℕ}
    (hmem : (r, s, t) ∈ computationalTableTriples) :
    HasFiveCycleDecomposition (completeTripartiteGraph r s t) := by
  rw [computationalTableTriples_eq_chunks] at hmem
  simp only [List.mem_append] at hmem
  rcases hmem with h1 | h2 | h3
  · exact hasFiveCycleDecomposition_chunk1 h1
  · exact hasFiveCycleDecomposition_chunk2 h2
  · exact hasFiveCycleDecomposition_chunk3 h3

/-- Every entry `(r, s, t, E, xA, xB, xC)` in `computationalTableEntries` admits an indexed
`(E / 5)`-cycle decomposition of `completeTripartiteGraph r s t` whose graph has `E` edges and
whose singleton-part cycle counts equal `(xA, xB, xC)`. -/
theorem computational_table_exists_decomp_with_counts
    {r s t E : ℕ} {xA xB xC : ℤ}
    (hmem : (r, s, t, E, xA, xB, xC) ∈ computationalTableEntries) :
    ∃ (u : Fin (E / 5) → Σ i : Fin 3, TripartitePart r s t i)
      (c : ∀ idx, (completeTripartiteGraph r s t).Walk (u idx) (u idx)),
      IsFiveCycleDecomp (completeTripartiteGraph r s t) u c ∧
        #(completeTripartiteGraph r s t).edgeFinset = E ∧
        (decompCountA c : ℤ) = xA ∧
        (decompCountB c : ℤ) = xB ∧
        (decompCountC c : ℤ) = xC := by
  obtain ⟨_, _, _, _, _, hE, _, _, hxA, hxB, hxC, _⟩ :=
    computationalTableEntries_admissible_and_counts hmem
  have htriple : (r, s, t) ∈ computationalTableTriples := by
    rw [computationalTableTriples_def]
    exact List.mem_map_of_mem (f := fun row ↦ (row.1, row.2.1, row.2.2.1)) hmem
  obtain ⟨k, u, c, hc⟩ :=
    (hasFiveCycleDecomposition_iff_exists_isFiveCycleDecomp _).mp
      (computational_table_hasFiveCycleDecomposition htriple)
  have hcard : #(completeTripartiteGraph r s t).edgeFinset = E := by
    rw [card_edgeFinset_completeTripartiteGraph, hE]
  have h5k : 5 * k = E := (IsFiveCycleDecomp.card_edgeFinset_eq hc).symm.trans hcard
  have hk : k = E / 5 := by omega
  subst hk
  exact ⟨u, c, hc, hcard,
    (decompCountA_eq_forcedSingletonA hc).trans hxA,
    (decompCountB_eq_forcedSingletonB hc).trans hxB,
    (decompCountC_eq_forcedSingletonC hc).trans hxC⟩

end Papers.arxiv_2608_17227
