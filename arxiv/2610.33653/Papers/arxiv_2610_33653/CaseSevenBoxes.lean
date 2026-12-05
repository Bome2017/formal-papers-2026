module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Javaheri, "A new arrangement
   inequality (revised and extended version)", arXiv:2610.33653 (v1),
   https://arxiv.org/abs/2610.33653. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2610_33653.CaseEightBoxes

/-!
# Exact Rational Certificate Data for `n = 7`

This module stores the exact rational polynomial coefficients and Bernstein subdivision intervals
for the 28 symmetric shapes of `n = 7` (Remark 5.3) from Mohammad Javaheri, "A new arrangement
inequality (revised and extended version)" (`arXiv:2610.33653v1`), verified under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2610.33653».n7Const_1_0` .. `Papers.«arxiv-2610.33653».n7FactorOne_6_1`:
  univariate rational polynomials and subdivision intervals for `n = 7`.

## Source correspondence

From `arrangement_revised.tex` (`arXiv:2610.33653v1`):
- Section 5.3 (`\label{rem:n7}`): `n7Const_*`, `n7Poly_*`, `n7FactorOne_*`, and intervals.

-/

@[expose] public section

namespace Papers.arxiv_2610_33653

/-! ### 6. `n = 7` Symmetric Rational Polynomials and Intervals -/

/-- Rational value for `n = 7` shape `(1, 0)`. -/
def n7Const_1_0 : ℚ := (9 / 28)

/-- Polynomial on `[0, 2]` for `n = 7` shape `(1, 1)`. -/
def n7Poly_1_1 : Fin 7 → QPair := poly1DOfList [(9, 28), (0, 1), (-11, 14), (2, 1), (-11, 14),
    (0, 1), (9, 28)]

lemma n7Poly_1_1_def :
    n7Poly_1_1 = poly1DOfList [(9, 28), (0, 1), (-11, 14), (2, 1), (-11, 14), (0, 1), (9, 28)]
    := rfl

/-- Intervals on `[0, 2]` for `n = 7` shape `(1, 1)`. -/
def n7Ivs02_1_1 : List (QPair × QPair) := [((0, 1), (2, 1))]

/-- Intervals on `[0, 1/2]` for `n = 7` shape `(1, 1)`. -/
def n7IvsInf_1_1 : List (QPair × QPair) := [((0, 1), (1, 2))]

/-- Polynomial on `[0, 2]` for `n = 7` shape `(1, 2)`. -/
def n7Poly_1_2 : Fin 7 → QPair := poly1DOfList [(9, 28), (0, 1), (-11, 7), (4, 1), (-53, 28), (0,
    1), (15, 14)]

lemma n7Poly_1_2_def :
    n7Poly_1_2 = poly1DOfList [(9, 28), (0, 1), (-11, 7), (4, 1), (-53, 28), (0, 1), (15, 14)]
    := rfl

/-- Intervals on `[0, 2]` for `n = 7` shape `(1, 2)`. -/
def n7Ivs02_1_2 : List (QPair × QPair) := [((0, 1), (1, 1)), ((1, 1), (2, 1))]

/-- Intervals on `[0, 1/2]` for `n = 7` shape `(1, 2)`. -/
def n7IvsInf_1_2 : List (QPair × QPair) := [((0, 1), (1, 2))]

/-- Polynomial on `[0, 2]` for `n = 7` shape `(1, 3)`. -/
def n7Poly_1_3 : Fin 7 → QPair := poly1DOfList [(9, 28), (0, 1), (-33, 14), (6, 1), (-93, 28),
    (0, 1), (27, 14)]

lemma n7Poly_1_3_def :
    n7Poly_1_3 = poly1DOfList [(9, 28), (0, 1), (-33, 14), (6, 1), (-93, 28), (0, 1), (27, 14)]
    := rfl

/-- Intervals on `[0, 2]` for `n = 7` shape `(1, 3)`. -/
def n7Ivs02_1_3 : List (QPair × QPair) := [((0, 1), (1, 1)), ((1, 1), (2, 1))]

/-- Intervals on `[0, 1/2]` for `n = 7` shape `(1, 3)`. -/
def n7IvsInf_1_3 : List (QPair × QPair) := [((0, 1), (1, 2))]

/-- Polynomial on `[0, 2]` for `n = 7` shape `(1, 4)`. -/
def n7Poly_1_4 : Fin 7 → QPair := poly1DOfList [(9, 28), (0, 1), (-22, 7), (8, 1), (-71, 14), (0,
    1), (18, 7)]

lemma n7Poly_1_4_def :
    n7Poly_1_4 = poly1DOfList [(9, 28), (0, 1), (-22, 7), (8, 1), (-71, 14), (0, 1), (18, 7)] := rfl

/-- Intervals on `[0, 2]` for `n = 7` shape `(1, 4)`. -/
def n7Ivs02_1_4 : List (QPair × QPair) := [((0, 1), (1, 1)), ((1, 1), (2, 1))]

/-- Intervals on `[0, 1/2]` for `n = 7` shape `(1, 4)`. -/
def n7IvsInf_1_4 : List (QPair × QPair) := [((0, 1), (1, 2))]

/-- Polynomial on `[0, 2]` for `n = 7` shape `(1, 5)`. -/
def n7Poly_1_5 : Fin 7 → QPair := poly1DOfList [(9, 28), (0, 1), (-55, 14), (10, 1), (-50, 7),
    (0, 1), (75, 28)]

lemma n7Poly_1_5_def :
    n7Poly_1_5 = poly1DOfList [(9, 28), (0, 1), (-55, 14), (10, 1), (-50, 7), (0, 1), (75, 28)]
    := rfl

/-- Intervals on `[0, 2]` for `n = 7` shape `(1, 5)`. -/
def n7Ivs02_1_5 : List (QPair × QPair) := [((0, 1), (1, 1)), ((1, 1), (2, 1))]

/-- Intervals on `[0, 1/2]` for `n = 7` shape `(1, 5)`. -/
def n7IvsInf_1_5 : List (QPair × QPair) := [((0, 1), (1, 2))]

/-- Polynomial on `[0, 2]` for `n = 7` shape `(1, 6)`. -/
def n7Poly_1_6 : Fin 7 → QPair := poly1DOfList [(9, 28), (0, 1), (-33, 7), (12, 1), (-267, 28),
    (0, 1), (27, 14)]

lemma n7Poly_1_6_def :
    n7Poly_1_6 = poly1DOfList [(9, 28), (0, 1), (-33, 7), (12, 1), (-267, 28), (0, 1), (27, 14)]
    := rfl

/-- Quartic factor around `t = 1` for `n = 7` shape `(1, 6)`. -/
def n7FactorOne_1_6 : Fin 7 → QPair := poly1DOfList [(3, 1), (87, 7), (543, 28), (81, 7), (27,
    14), (0, 1), (0, 1)]

lemma n7FactorOne_1_6_def :
    n7FactorOne_1_6 = poly1DOfList [(3, 1), (87, 7), (543, 28), (81, 7), (27, 14), (0, 1), (0, 1)]
    := rfl

/-- Rational value for `n = 7` shape `(2, 0)`. -/
def n7Const_2_0 : ℚ := (15 / 14)

/-- Polynomial on `[0, 2]` for `n = 7` shape `(2, 1)`. -/
def n7Poly_2_1 : Fin 7 → QPair := poly1DOfList [(15, 14), (0, 1), (-53, 28), (4, 1), (-11, 7),
    (0, 1), (9, 28)]

lemma n7Poly_2_1_def :
    n7Poly_2_1 = poly1DOfList [(15, 14), (0, 1), (-53, 28), (4, 1), (-11, 7), (0, 1), (9, 28)]
    := rfl

/-- Intervals on `[0, 2]` for `n = 7` shape `(2, 1)`. -/
def n7Ivs02_2_1 : List (QPair × QPair) := [((0, 1), (2, 1))]

/-- Intervals on `[0, 1/2]` for `n = 7` shape `(2, 1)`. -/
def n7IvsInf_2_1 : List (QPair × QPair) := [((0, 1), (1, 2))]

/-- Polynomial on `[0, 2]` for `n = 7` shape `(2, 2)`. -/
def n7Poly_2_2 : Fin 7 → QPair := poly1DOfList [(15, 14), (0, 1), (-53, 14), (8, 1), (-53, 14),
    (0, 1), (15, 14)]

lemma n7Poly_2_2_def :
    n7Poly_2_2 = poly1DOfList [(15, 14), (0, 1), (-53, 14), (8, 1), (-53, 14), (0, 1), (15, 14)]
    := rfl

/-- Intervals on `[0, 2]` for `n = 7` shape `(2, 2)`. -/
def n7Ivs02_2_2 : List (QPair × QPair) := [((0, 1), (2, 1))]

/-- Intervals on `[0, 1/2]` for `n = 7` shape `(2, 2)`. -/
def n7IvsInf_2_2 : List (QPair × QPair) := [((0, 1), (1, 2))]

/-- Polynomial on `[0, 2]` for `n = 7` shape `(2, 3)`. -/
def n7Poly_2_3 : Fin 7 → QPair := poly1DOfList [(15, 14), (0, 1), (-159, 28), (12, 1), (-93, 14),
    (0, 1), (27, 14)]

lemma n7Poly_2_3_def :
    n7Poly_2_3 = poly1DOfList [(15, 14), (0, 1), (-159, 28), (12, 1), (-93, 14), (0, 1), (27, 14)]
    := rfl

/-- Intervals on `[0, 2]` for `n = 7` shape `(2, 3)`. -/
def n7Ivs02_2_3 : List (QPair × QPair) := [((0, 1), (1, 1)), ((1, 1), (2, 1))]

/-- Intervals on `[0, 1/2]` for `n = 7` shape `(2, 3)`. -/
def n7IvsInf_2_3 : List (QPair × QPair) := [((0, 1), (1, 2))]

/-- Polynomial on `[0, 2]` for `n = 7` shape `(2, 4)`. -/
def n7Poly_2_4 : Fin 7 → QPair := poly1DOfList [(15, 14), (0, 1), (-53, 7), (16, 1), (-71, 7),
    (0, 1), (18, 7)]

lemma n7Poly_2_4_def :
    n7Poly_2_4 = poly1DOfList [(15, 14), (0, 1), (-53, 7), (16, 1), (-71, 7), (0, 1), (18, 7)]
    := rfl

/-- Intervals on `[0, 2]` for `n = 7` shape `(2, 4)`. -/
def n7Ivs02_2_4 : List (QPair × QPair) := [((0, 1), (1, 1)), ((1, 1), (2, 1))]

/-- Intervals on `[0, 1/2]` for `n = 7` shape `(2, 4)`. -/
def n7IvsInf_2_4 : List (QPair × QPair) := [((0, 1), (1, 2))]

/-- Polynomial on `[0, 2]` for `n = 7` shape `(2, 5)`. -/
def n7Poly_2_5 : Fin 7 → QPair := poly1DOfList [(15, 14), (0, 1), (-265, 28), (20, 1), (-100, 7),
    (0, 1), (75, 28)]

lemma n7Poly_2_5_def :
    n7Poly_2_5 = poly1DOfList [(15, 14), (0, 1), (-265, 28), (20, 1), (-100, 7), (0, 1), (75, 28)]
    := rfl

/-- Quartic factor around `t = 1` for `n = 7` shape `(2, 5)`. -/
def n7FactorOne_2_5 : Fin 7 → QPair := poly1DOfList
  [(5, 1), (115, 7), (725, 28), (225, 14), (75, 28), (0, 1), (0, 1)]

lemma n7FactorOne_2_5_def :
    n7FactorOne_2_5 = poly1DOfList [(5, 1), (115, 7), (725, 28), (225, 14), (75, 28), (0, 1), (0,
      1)] := rfl

/-- Rational value for `n = 7` shape `(3, 0)`. -/
def n7Const_3_0 : ℚ := (27 / 14)

/-- Polynomial on `[0, 2]` for `n = 7` shape `(3, 1)`. -/
def n7Poly_3_1 : Fin 7 → QPair := poly1DOfList [(27, 14), (0, 1), (-93, 28), (6, 1), (-33, 14),
    (0, 1), (9, 28)]

lemma n7Poly_3_1_def :
    n7Poly_3_1 = poly1DOfList [(27, 14), (0, 1), (-93, 28), (6, 1), (-33, 14), (0, 1), (9, 28)]
    := rfl

/-- Intervals on `[0, 2]` for `n = 7` shape `(3, 1)`. -/
def n7Ivs02_3_1 : List (QPair × QPair) := [((0, 1), (2, 1))]

/-- Intervals on `[0, 1/2]` for `n = 7` shape `(3, 1)`. -/
def n7IvsInf_3_1 : List (QPair × QPair) := [((0, 1), (1, 2))]

/-- Polynomial on `[0, 2]` for `n = 7` shape `(3, 2)`. -/
def n7Poly_3_2 : Fin 7 → QPair := poly1DOfList [(27, 14), (0, 1), (-93, 14), (12, 1), (-159, 28),
    (0, 1), (15, 14)]

lemma n7Poly_3_2_def :
    n7Poly_3_2 = poly1DOfList [(27, 14), (0, 1), (-93, 14), (12, 1), (-159, 28), (0, 1), (15, 14)]
    := rfl

/-- Intervals on `[0, 2]` for `n = 7` shape `(3, 2)`. -/
def n7Ivs02_3_2 : List (QPair × QPair) := [((0, 1), (2, 1))]

/-- Intervals on `[0, 1/2]` for `n = 7` shape `(3, 2)`. -/
def n7IvsInf_3_2 : List (QPair × QPair) := [((0, 1), (1, 2))]

/-- Polynomial on `[0, 2]` for `n = 7` shape `(3, 3)`. -/
def n7Poly_3_3 : Fin 7 → QPair := poly1DOfList
  [(27, 14), (0, 1), (-279, 28), (18, 1), (-279, 28), (0, 1), (27, 14)]

lemma n7Poly_3_3_def :
    n7Poly_3_3 = poly1DOfList [(27, 14), (0, 1), (-279, 28), (18, 1), (-279, 28), (0, 1), (27,
      14)] := rfl

/-- Intervals on `[0, 2]` for `n = 7` shape `(3, 3)`. -/
def n7Ivs02_3_3 : List (QPair × QPair) := [((0, 1), (1, 1)), ((1, 1), (2, 1))]

/-- Intervals on `[0, 1/2]` for `n = 7` shape `(3, 3)`. -/
def n7IvsInf_3_3 : List (QPair × QPair) := [((0, 1), (1, 2))]

/-- Polynomial on `[0, 2]` for `n = 7` shape `(3, 4)`. -/
def n7Poly_3_4 : Fin 7 → QPair := poly1DOfList [(27, 14), (0, 1), (-93, 7), (24, 1), (-213, 14),
    (0, 1), (18, 7)]

lemma n7Poly_3_4_def :
    n7Poly_3_4 = poly1DOfList [(27, 14), (0, 1), (-93, 7), (24, 1), (-213, 14), (0, 1), (18, 7)]
    := rfl

/-- Quartic factor around `t = 1` for `n = 7` shape `(3, 4)`. -/
def n7FactorOne_3_4 : Fin 7 → QPair := poly1DOfList
  [(6, 1), (102, 7), (327, 14), (108, 7), (18, 7), (0, 1), (0, 1)]

lemma n7FactorOne_3_4_def :
    n7FactorOne_3_4 = poly1DOfList [(6, 1), (102, 7), (327, 14), (108, 7), (18, 7), (0, 1), (0,
      1)] := rfl

/-- Rational value for `n = 7` shape `(4, 0)`. -/
def n7Const_4_0 : ℚ := (18 / 7)

/-- Polynomial on `[0, 2]` for `n = 7` shape `(4, 1)`. -/
def n7Poly_4_1 : Fin 7 → QPair := poly1DOfList [(18, 7), (0, 1), (-71, 14), (8, 1), (-22, 7), (0,
    1), (9, 28)]

lemma n7Poly_4_1_def :
    n7Poly_4_1 = poly1DOfList [(18, 7), (0, 1), (-71, 14), (8, 1), (-22, 7), (0, 1), (9, 28)] := rfl

/-- Intervals on `[0, 2]` for `n = 7` shape `(4, 1)`. -/
def n7Ivs02_4_1 : List (QPair × QPair) := [((0, 1), (2, 1))]

/-- Intervals on `[0, 1/2]` for `n = 7` shape `(4, 1)`. -/
def n7IvsInf_4_1 : List (QPair × QPair) := [((0, 1), (1, 2))]

/-- Polynomial on `[0, 2]` for `n = 7` shape `(4, 2)`. -/
def n7Poly_4_2 : Fin 7 → QPair := poly1DOfList [(18, 7), (0, 1), (-71, 7), (16, 1), (-53, 7), (0,
    1), (15, 14)]

lemma n7Poly_4_2_def :
    n7Poly_4_2 = poly1DOfList [(18, 7), (0, 1), (-71, 7), (16, 1), (-53, 7), (0, 1), (15, 14)]
    := rfl

/-- Intervals on `[0, 2]` for `n = 7` shape `(4, 2)`. -/
def n7Ivs02_4_2 : List (QPair × QPair) := [((0, 1), (1, 1)), ((1, 1), (2, 1))]

/-- Intervals on `[0, 1/2]` for `n = 7` shape `(4, 2)`. -/
def n7IvsInf_4_2 : List (QPair × QPair) := [((0, 1), (1, 2))]

/-- Polynomial on `[0, 2]` for `n = 7` shape `(4, 3)`. -/
def n7Poly_4_3 : Fin 7 → QPair := poly1DOfList [(18, 7), (0, 1), (-213, 14), (24, 1), (-93, 7),
    (0, 1), (27, 14)]

lemma n7Poly_4_3_def :
    n7Poly_4_3 = poly1DOfList [(18, 7), (0, 1), (-213, 14), (24, 1), (-93, 7), (0, 1), (27, 14)]
    := rfl

/-- Quartic factor around `t = 1` for `n = 7` shape `(4, 3)`. -/
def n7FactorOne_4_3 : Fin 7 → QPair := poly1DOfList [(6, 1), (66, 7), (219, 14), (81, 7), (27,
    14), (0, 1), (0, 1)]

lemma n7FactorOne_4_3_def :
    n7FactorOne_4_3 = poly1DOfList [(6, 1), (66, 7), (219, 14), (81, 7), (27, 14), (0, 1), (0, 1)]
    := rfl

/-- Rational value for `n = 7` shape `(5, 0)`. -/
def n7Const_5_0 : ℚ := (75 / 28)

/-- Polynomial on `[0, 2]` for `n = 7` shape `(5, 1)`. -/
def n7Poly_5_1 : Fin 7 → QPair := poly1DOfList [(75, 28), (0, 1), (-50, 7), (10, 1), (-55, 14),
    (0, 1), (9, 28)]

lemma n7Poly_5_1_def :
    n7Poly_5_1 = poly1DOfList [(75, 28), (0, 1), (-50, 7), (10, 1), (-55, 14), (0, 1), (9, 28)]
    := rfl

/-- Intervals on `[0, 2]` for `n = 7` shape `(5, 1)`. -/
def n7Ivs02_5_1 : List (QPair × QPair) := [((0, 1), (2, 1))]

/-- Intervals on `[0, 1/2]` for `n = 7` shape `(5, 1)`. -/
def n7IvsInf_5_1 : List (QPair × QPair) := [((0, 1), (1, 2))]

/-- Polynomial on `[0, 2]` for `n = 7` shape `(5, 2)`. -/
def n7Poly_5_2 : Fin 7 → QPair := poly1DOfList [(75, 28), (0, 1), (-100, 7), (20, 1), (-265, 28),
    (0, 1), (15, 14)]

lemma n7Poly_5_2_def :
    n7Poly_5_2 = poly1DOfList [(75, 28), (0, 1), (-100, 7), (20, 1), (-265, 28), (0, 1), (15, 14)]
    := rfl

/-- Quartic factor around `t = 1` for `n = 7` shape `(5, 2)`. -/
def n7FactorOne_5_2 : Fin 7 → QPair := poly1DOfList [(5, 1), (25, 7), (185, 28), (45, 7), (15,
    14), (0, 1), (0, 1)]

lemma n7FactorOne_5_2_def :
    n7FactorOne_5_2 = poly1DOfList [(5, 1), (25, 7), (185, 28), (45, 7), (15, 14), (0, 1), (0, 1)]
    := rfl

/-- Rational value for `n = 7` shape `(6, 0)`. -/
def n7Const_6_0 : ℚ := (27 / 14)

/-- Polynomial on `[0, 2]` for `n = 7` shape `(6, 1)`. -/
def n7Poly_6_1 : Fin 7 → QPair := poly1DOfList [(27, 14), (0, 1), (-267, 28), (12, 1), (-33, 7),
    (0, 1), (9, 28)]

lemma n7Poly_6_1_def :
    n7Poly_6_1 = poly1DOfList [(27, 14), (0, 1), (-267, 28), (12, 1), (-33, 7), (0, 1), (9, 28)]
    := rfl

/-- Quartic factor around `t = 1` for `n = 7` shape `(6, 1)`. -/
def n7FactorOne_6_1 : Fin 7 → QPair := poly1DOfList [(3, 1), (-3, 7), (3, 28), (27, 14), (9, 28),
    (0, 1), (0, 1)]

lemma n7FactorOne_6_1_def :
    n7FactorOne_6_1 = poly1DOfList [(3, 1), (-3, 7), (3, 28), (27, 14), (9, 28), (0, 1), (0, 1)]
    := rfl

/-- Rational value for `n = 7` shape `(7, 0)`. -/
def n7Const_7_0 : ℚ := 0

end Papers.arxiv_2610_33653
