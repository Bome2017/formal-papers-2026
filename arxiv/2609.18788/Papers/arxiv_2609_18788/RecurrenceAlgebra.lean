module

/- Source paper attribution (adapted work):
   Adapted from: Sergey Korotov and Jérôme Michaud, "Largest-dihedral-angle bisection algorithm
   does not preserve mesh regularity for tetrahedral partitions", arXiv:2609.18788v1,
   https://arxiv.org/abs/2609.18788v1. Copyright (c) 2026 Sergey Korotov, Jérôme Michaud, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Exact Recurrence Algebra and Angle Estimates for Largest-Dihedral-Angle Bisection

This module develops the exact real-algebraic recurrence, invariant parameter region, exponential
decay bounds, and trigonometric angle estimates underlying the fixed-seed tetrahedral counterexample
to mesh regularity under largest-dihedral-angle bisection (LAB) in Sergey Korotov and Jérôme
Michaud, *Largest-dihedral-angle bisection algorithm does not preserve mesh regularity for
tetrahedral partitions* (`arXiv:2609.18788v1`), formalized under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_2609_18788`:

- **Base directional cosines and uniform angle bounds**:
  - `labCos`, `labSin`, `labCos_sq_add_labSin_sq`.
  - `labMinDihedralBound`, `labMaxAngleBound`, `labMinDihedralBound_lt_labMaxAngleBound`.
- **Parameter region, edge/area auxiliaries, and exact return map**:
  - `InLABParamRange`, `inLABParamRange_iff`.
  - `labBaseEdge`, `labFaceDoubleArea`, `labNormFactor`, `labRatioMap`, `labParamStep`.
  - `labRatioMap_anti_right`, `labRatioMap_anti_left`, `labRatioMap_le_four_fifths`,
    `ten_thirteenths_lt_labRatioMap`, `three_fourths_le_labRatioMap`.
  - `ratio_labParamStep`, `inLABParamRange_labParamStep`.
- **Seed parameters and iterated sequence asymptotics**:
  - `labSeedA`, `labSeedB`, `inLABParamRange_seed`.
  - `labParamSeq`, `labASeq`, `labBSeq`, `labTSeq`, `inLABParamRange_seq`, `strictAnti_labBSeq`.
  - `labBSeq_lower_bound`, `labBSeq_upper_bound`, `labASeq_upper_bound`, `tendsto_labBSeq_zero`,
    `tendsto_labASeq_zero`, `tendsto_sqrt_one_add_labBSeq_sq`.
- **Trigonometric, dihedral/face-cosine, edge-length, and aspect-ratio estimates**:
  - `arctan_le_self_of_nonneg`, `arccos_inv_sqrt_one_add_sq_le`.
  - `InLABParamRange.neg_one_fourth_le_cos_baseAngle`,
    `InLABParamRange.neg_one_fourth_le_cos_dihedralPA`,
    `InLABParamRange.neg_one_fourth_le_cos_facePAB`,
    `InLABParamRange.cos_dihedralPB_le_eleven_sixteenths`,
    `InLABParamRange.cos_dihedralAB_le_a`.
  - `InLABParamRange.labBaseEdge_lt_sqrt_one_add_b_sq`, `aspect_ratio_lower_bound`.

## Source correspondence

Corresponds to `Version-ArXiV-CP.tex` (`arXiv:2609.18788v1`):
- Section 1: seed parameters (Equation (1.1)) and angle bounds (Equation (1.4))
  (`labSeedA`, `labSeedB`, `labMinDihedralBound`, `labMaxAngleBound`).
- Section 2: base constants (Equation (2.1)) (`labCos`, `labSin`), invariant parameter region
  (Equation (2.3)) (`InLABParamRange`), edge and double-area quantities (Equation (2.4))
  (`labBaseEdge`, `labFaceDoubleArea`), bisector division ratio (Equation (2.7)), exact return map
  (Equation (2.8)) (`labParamStep`), normalized ratio map (Equation (2.9)) (`labNormFactor`,
  `labRatioMap`), and invariant-range Lemma 2.3 (`inLABParamRange_labParamStep`).
- Section 3: geometric decay and aspect-ratio estimates (Equation (3.1))
  (`labBSeq_lower_bound`, `labBSeq_upper_bound`, `labASeq_upper_bound`,
  `arctan_le_self_of_nonneg`, `arccos_inv_sqrt_one_add_sq_le`, `aspect_ratio_lower_bound`,
  `tendsto_sqrt_one_add_labBSeq_sq`), together with base-angle and dihedral/face cosine estimates
  (Equations (3.2)–(3.3)).
-/

@[expose] public section

namespace Papers.arxiv_2609_18788

/-! ### Angular and base constants -/

/-- The base-ray cosine constant $c = 7 / 8$ of the invariant tetrahedral family. -/
noncomputable def labCos : ℝ := 7 / 8

theorem labCos_def : labCos = 7 / 8 := rfl

/-- The base-ray cosine constant `labCos` is strictly positive. -/
theorem labCos_pos : 0 < labCos := by rw [labCos_def]; norm_num

/-- The base-ray cosine constant `labCos` is strictly less than $1$. -/
theorem labCos_lt_one : labCos < 1 := by rw [labCos_def]; norm_num

/-- The base-ray sine constant $s = \sqrt{15} / 8$ of the invariant tetrahedral family. -/
noncomputable def labSin : ℝ := Real.sqrt 15 / 8

theorem labSin_def : labSin = Real.sqrt 15 / 8 := rfl

/-- The base-ray sine constant `labSin` is strictly positive. -/
theorem labSin_pos : 0 < labSin := by rw [labSin_def]; positivity

/-- The square of `labSin` equals $15 / 64$. -/
theorem labSin_sq : labSin ^ 2 = 15 / 64 := by
  rw [labSin_def, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- The base-ray constants `labCos` and `labSin` satisfy the unit-circle identity
$c^2 + s^2 = 1$. -/
theorem labCos_sq_add_labSin_sq : labCos ^ 2 + labSin ^ 2 = 1 := by
  rw [labCos_def, labSin_sq]
  norm_num

/-- Uniform lower bound $\gamma = \arccos(7 / 8)$ for all internal dihedral angles along the
constructed largest-dihedral-angle bisection branch. -/
noncomputable def labMinDihedralBound : ℝ := Real.arccos (7 / 8)

theorem labMinDihedralBound_def : labMinDihedralBound = Real.arccos (7 / 8) := rfl

/-- `labMinDihedralBound` equals $\arccos(\mathrm{labCos})$. -/
theorem labMinDihedralBound_eq_arccos_labCos : labMinDihedralBound = Real.arccos labCos := rfl

/-- Uniform upper bound $G = \arccos(-1 / 4)$ for all face and internal dihedral angles along the
constructed largest-dihedral-angle bisection branch. -/
noncomputable def labMaxAngleBound : ℝ := Real.arccos (-1 / 4)

theorem labMaxAngleBound_def : labMaxAngleBound = Real.arccos (-1 / 4) := rfl

/-- The uniform dihedral lower bound $\gamma = \arccos(7 / 8)$ is strictly positive. -/
theorem labMinDihedralBound_pos : 0 < labMinDihedralBound := by
  rw [labMinDihedralBound_def, Real.arccos_pos]; norm_num

/-- The uniform dihedral lower bound $\gamma = \arccos(7 / 8)$ is strictly acute. -/
theorem labMinDihedralBound_lt_pi_div_two : labMinDihedralBound < Real.pi / 2 := by
  rw [labMinDihedralBound_def, Real.arccos_lt_pi_div_two]; norm_num

/-- The uniform angle upper bound $G = \arccos(-1 / 4)$ is strictly obtuse. -/
theorem pi_div_two_lt_labMaxAngleBound : Real.pi / 2 < labMaxAngleBound := by
  rw [labMaxAngleBound_def, Real.pi_div_two_lt_arccos]; norm_num

/-- The uniform angle upper bound $G = \arccos(-1 / 4)$ is strictly less than $\pi$. -/
theorem labMaxAngleBound_lt_pi : labMaxAngleBound < Real.pi := by
  rw [labMaxAngleBound_def, Real.arccos_lt_pi]; norm_num

/-- The uniform dihedral lower bound $\gamma$ is strictly less than the uniform angle upper bound
$G$. -/
theorem labMinDihedralBound_lt_labMaxAngleBound : labMinDihedralBound < labMaxAngleBound :=
  labMinDihedralBound_lt_pi_div_two.trans pi_div_two_lt_labMaxAngleBound

/-- Evaluating cosine at `labMinDihedralBound` recovers `labCos`. -/
theorem cos_labMinDihedralBound : Real.cos labMinDihedralBound = labCos := by
  rw [labMinDihedralBound_def, labCos_def, Real.cos_arccos (by norm_num) (by norm_num)]

/-- Evaluating cosine at `labMaxAngleBound` recovers $-1 / 4$. -/
theorem cos_labMaxAngleBound : Real.cos labMaxAngleBound = -1 / 4 := by
  rw [labMaxAngleBound_def, Real.cos_arccos (by norm_num) (by norm_num)]

/-- Any cosine value bounded below by $-1 / 4$ has `arccos` bounded above by `labMaxAngleBound`. -/
theorem arccos_le_labMaxAngleBound {x : ℝ} (hx : -1 / 4 ≤ x) :
    Real.arccos x ≤ labMaxAngleBound := by
  rw [labMaxAngleBound_def]; exact Real.arccos_le_arccos hx

/-- Any cosine value bounded above by `labCos` has `arccos` bounded below by
`labMinDihedralBound`. -/
theorem labMinDihedralBound_le_arccos {x : ℝ} (hx : x ≤ labCos) :
    labMinDihedralBound ≤ Real.arccos x := by
  rw [labMinDihedralBound_eq_arccos_labCos]; exact Real.arccos_le_arccos hx

/-! ### Parameter region, auxiliary functions $L, W, Q, F$, and return map -/

/-- The invariant parameter region $0 < b \le 1 / 4$ and $3 / 4 \le a / b \le 4 / 5$ for the
tetrahedral family $T(a, b)$. -/
def InLABParamRange (a b : ℝ) : Prop :=
  0 < b ∧ b ≤ 1 / 4 ∧ 3 / 4 ≤ a / b ∧ a / b ≤ 4 / 5

theorem inLABParamRange_def (a b : ℝ) :
    InLABParamRange a b ↔ 0 < b ∧ b ≤ 1 / 4 ∧ 3 / 4 ≤ a / b ∧ a / b ≤ 4 / 5 := Iff.rfl

@[simp, grind =]
theorem inLABParamRange_iff {a b : ℝ} :
    InLABParamRange a b ↔ 0 < b ∧ b ≤ 1 / 4 ∧ 3 / 4 ≤ a / b ∧ a / b ≤ 4 / 5 := Iff.rfl

/-- For `(a, b)` in `InLABParamRange`, the second parameter `b` is strictly positive. -/
theorem InLABParamRange.b_pos {a b : ℝ} (h : InLABParamRange a b) : 0 < b := h.1

/-- For `(a, b)` in `InLABParamRange`, the second parameter `b` is nonnegative. -/
theorem InLABParamRange.b_nonneg {a b : ℝ} (h : InLABParamRange a b) : 0 ≤ b := h.1.le

/-- For `(a, b)` in `InLABParamRange`, the second parameter `b` is nonzero. -/
theorem InLABParamRange.b_ne_zero {a b : ℝ} (h : InLABParamRange a b) : b ≠ 0 := h.1.ne'

/-- For `(a, b)` in `InLABParamRange`, $b \le 1 / 4$. -/
theorem InLABParamRange.b_le_one_fourth {a b : ℝ} (h : InLABParamRange a b) : b ≤ 1 / 4 := h.2.1

/-- For `(a, b)` in `InLABParamRange`, $3 / 4 \le a / b$. -/
theorem InLABParamRange.three_fourths_le_div {a b : ℝ} (h : InLABParamRange a b) :
    3 / 4 ≤ a / b := h.2.2.1

/-- For `(a, b)` in `InLABParamRange`, $a / b \le 4 / 5$. -/
theorem InLABParamRange.div_le_four_fifths {a b : ℝ} (h : InLABParamRange a b) :
    a / b ≤ 4 / 5 := h.2.2.2

/-- For `(a, b)` in `InLABParamRange`, $(3 / 4) b \le a$. -/
theorem InLABParamRange.three_fourths_b_le_a {a b : ℝ} (h : InLABParamRange a b) :
    3 / 4 * b ≤ a := (le_div_iff₀ h.b_pos).mp h.2.2.1

/-- For `(a, b)` in `InLABParamRange`, $a \le (4 / 5) b$. -/
theorem InLABParamRange.a_le_four_fifths_b {a b : ℝ} (h : InLABParamRange a b) :
    a ≤ 4 / 5 * b := (div_le_iff₀ h.b_pos).mp h.2.2.2

/-- For `(a, b)` in `InLABParamRange`, the first parameter `a` is strictly positive. -/
theorem InLABParamRange.a_pos {a b : ℝ} (h : InLABParamRange a b) : 0 < a := by
  linarith [h.b_pos, h.three_fourths_b_le_a]

/-- For `(a, b)` in `InLABParamRange`, the first parameter `a` is nonnegative. -/
theorem InLABParamRange.a_nonneg {a b : ℝ} (h : InLABParamRange a b) : 0 ≤ a := h.a_pos.le

/-- For `(a, b)` in `InLABParamRange`, the first parameter `a` is nonzero. -/
theorem InLABParamRange.a_ne_zero {a b : ℝ} (h : InLABParamRange a b) : a ≠ 0 := h.a_pos.ne'

/-- For `(a, b)` in `InLABParamRange`, $a < b$. -/
theorem InLABParamRange.a_lt_b {a b : ℝ} (h : InLABParamRange a b) : a < b := by
  linarith [h.b_pos, h.a_le_four_fifths_b]

/-- For `(a, b)` in `InLABParamRange`, $a \le 1 / 5$. -/
theorem InLABParamRange.a_le_one_fifth {a b : ℝ} (h : InLABParamRange a b) : a ≤ 1 / 5 := by
  linarith [h.b_le_one_fourth, h.a_le_four_fifths_b]

/-- Base-edge length $L(a, b) = \sqrt{a^2 + b^2 - 2 a b c}$ of the lateral base edge $AB$ in
$T(a, b)$. -/
noncomputable def labBaseEdge (a b : ℝ) : ℝ :=
  Real.sqrt (a ^ 2 + b ^ 2 - 2 * a * b * labCos)

theorem labBaseEdge_def (a b : ℝ) :
    labBaseEdge a b = Real.sqrt (a ^ 2 + b ^ 2 - 2 * a * b * labCos) :=
  rfl

/-- Twice the area $W(a, b) = \sqrt{a^2 + b^2 - 2 a b c + a^2 b^2 s^2}$ of the slanted face $PAB$
in $T(a, b)$. -/
noncomputable def labFaceDoubleArea (a b : ℝ) : ℝ :=
  Real.sqrt (a ^ 2 + b ^ 2 - 2 * a * b * labCos + a ^ 2 * b ^ 2 * labSin ^ 2)

theorem labFaceDoubleArea_def (a b : ℝ) :
    labFaceDoubleArea a b =
      Real.sqrt (a ^ 2 + b ^ 2 - 2 * a * b * labCos + a ^ 2 * b ^ 2 * labSin ^ 2) :=
  rfl

private lemma labBaseEdge_radicand_eq (a b : ℝ) :
    a ^ 2 + b ^ 2 - 2 * a * b * labCos = (a - b * labCos) ^ 2 + (b * labSin) ^ 2 := by
  calc
    a ^ 2 + b ^ 2 - 2 * a * b * labCos =
        a ^ 2 + b ^ 2 * (labCos ^ 2 + labSin ^ 2) - 2 * a * b * labCos := by
      rw [labCos_sq_add_labSin_sq, mul_one]
    _ = (a - b * labCos) ^ 2 + (b * labSin) ^ 2 := by ring

private lemma labFaceDoubleArea_radicand_eq (a b : ℝ) :
    a ^ 2 + b ^ 2 - 2 * a * b * labCos + a ^ 2 * b ^ 2 * labSin ^ 2 =
      (b * labSin) ^ 2 + (a - b * labCos) ^ 2 + (a * b * labSin) ^ 2 := by
  rw [labBaseEdge_radicand_eq]; ring

/-- `labBaseEdge a b` is always nonnegative. -/
theorem labBaseEdge_nonneg (a b : ℝ) : 0 ≤ labBaseEdge a b := Real.sqrt_nonneg _

/-- `labFaceDoubleArea a b` is always nonnegative. -/
theorem labFaceDoubleArea_nonneg (a b : ℝ) : 0 ≤ labFaceDoubleArea a b := Real.sqrt_nonneg _

/-- The square of `labBaseEdge a b` equals $a^2 + b^2 - 2 a b c$ for all real $a, b$. -/
theorem sq_labBaseEdge (a b : ℝ) :
    (labBaseEdge a b) ^ 2 = a ^ 2 + b ^ 2 - 2 * a * b * labCos := by
  rw [labBaseEdge_def, Real.sq_sqrt]; rw [labBaseEdge_radicand_eq]; positivity

/-- Decomposition of `(labBaseEdge a b) ^ 2` as a sum of two squares $(a - b c)^2 + (b s)^2$. -/
theorem labBaseEdge_sq_eq_sum_sq (a b : ℝ) :
    (labBaseEdge a b) ^ 2 = (a - b * labCos) ^ 2 + (b * labSin) ^ 2 := by
  rw [sq_labBaseEdge, labBaseEdge_radicand_eq]

/-- The square of `labFaceDoubleArea a b` equals $a^2 + b^2 - 2 a b c + a^2 b^2 s^2$ for all real
$a, b$. -/
theorem sq_labFaceDoubleArea (a b : ℝ) :
    (labFaceDoubleArea a b) ^ 2 =
      a ^ 2 + b ^ 2 - 2 * a * b * labCos + a ^ 2 * b ^ 2 * labSin ^ 2 := by
  rw [labFaceDoubleArea_def, Real.sq_sqrt]; rw [labFaceDoubleArea_radicand_eq]; positivity

/-- Decomposition of `(labFaceDoubleArea a b) ^ 2` as the squared norm of
$(b s, a - b c, a b s)$. -/
theorem labFaceDoubleArea_sq_eq_sum_sq (a b : ℝ) :
    (labFaceDoubleArea a b) ^ 2 =
      (b * labSin) ^ 2 + (a - b * labCos) ^ 2 + (a * b * labSin) ^ 2 := by
  rw [sq_labFaceDoubleArea, labFaceDoubleArea_radicand_eq]

/-- Whenever $0 < b$, the base-edge length `labBaseEdge a b` is strictly positive. -/
theorem labBaseEdge_pos {a b : ℝ} (hb : 0 < b) : 0 < labBaseEdge a b := by
  rw [labBaseEdge_def, Real.sqrt_pos, labBaseEdge_radicand_eq]
  have hbs : 0 < b * labSin := mul_pos hb labSin_pos
  positivity

/-- For `(a, b)` in `InLABParamRange`, `labBaseEdge a b` is strictly positive. -/
theorem InLABParamRange.labBaseEdge_pos {a b : ℝ} (h : InLABParamRange a b) :
    0 < labBaseEdge a b := Papers.arxiv_2609_18788.labBaseEdge_pos h.b_pos

/-- Whenever $0 < b$, the face double-area `labFaceDoubleArea a b` is strictly positive. -/
theorem labFaceDoubleArea_pos {a b : ℝ} (hb : 0 < b) : 0 < labFaceDoubleArea a b := by
  rw [labFaceDoubleArea_def, Real.sqrt_pos, labFaceDoubleArea_radicand_eq]
  have hbs : 0 < b * labSin := mul_pos hb labSin_pos
  positivity

/-- For `(a, b)` in `InLABParamRange`, `labFaceDoubleArea a b` is strictly positive. -/
theorem InLABParamRange.labFaceDoubleArea_pos {a b : ℝ} (h : InLABParamRange a b) :
    0 < labFaceDoubleArea a b := Papers.arxiv_2609_18788.labFaceDoubleArea_pos h.b_pos

/-- The base-edge length $L(a, b)$ never exceeds the face double-area $W(a, b)$. -/
theorem labBaseEdge_le_labFaceDoubleArea (a b : ℝ) :
    labBaseEdge a b ≤ labFaceDoubleArea a b := by
  rw [labBaseEdge_def, labFaceDoubleArea_def]
  apply Real.sqrt_le_sqrt
  have h_extra : 0 ≤ a ^ 2 * b ^ 2 * labSin ^ 2 := by positivity
  linarith

/-- Normalized factor $Q(t, b) = \sqrt{1 + t^2 - 2 c t + s^2 t^2 b^2}$ satisfying
$W(t b, b) = b Q(t, b)$ for $b \ge 0$. -/
noncomputable def labNormFactor (t b : ℝ) : ℝ :=
  Real.sqrt (1 + t ^ 2 - 2 * labCos * t + labSin ^ 2 * t ^ 2 * b ^ 2)

theorem labNormFactor_def (t b : ℝ) :
    labNormFactor t b = Real.sqrt (1 + t ^ 2 - 2 * labCos * t + labSin ^ 2 * t ^ 2 * b ^ 2) := rfl

/-- Ratio transition function $F(t, b) = (t + Q(t, b))^{-1}$ governing $t' = a' / b'$ under the
exact return map. -/
noncomputable def labRatioMap (t b : ℝ) : ℝ := (t + labNormFactor t b)⁻¹

theorem labRatioMap_def (t b : ℝ) : labRatioMap t b = (t + labNormFactor t b)⁻¹ := rfl

private lemma labNormFactor_radicand_eq (t b : ℝ) :
    1 + t ^ 2 - 2 * labCos * t + labSin ^ 2 * t ^ 2 * b ^ 2 =
      (t - labCos) ^ 2 + labSin ^ 2 * (1 + t ^ 2 * b ^ 2) := by
  calc
    1 + t ^ 2 - 2 * labCos * t + labSin ^ 2 * t ^ 2 * b ^ 2 =
        (labCos ^ 2 + labSin ^ 2) + t ^ 2 - 2 * labCos * t + labSin ^ 2 * t ^ 2 * b ^ 2 := by
      rw [labCos_sq_add_labSin_sq]
    _ = (t - labCos) ^ 2 + labSin ^ 2 * (1 + t ^ 2 * b ^ 2) := by ring

/-- The square of `labNormFactor t b` equals $1 + t^2 - 2 c t + s^2 t^2 b^2$ for all real $t, b$. -/
theorem sq_labNormFactor (t b : ℝ) :
    (labNormFactor t b) ^ 2 = 1 + t ^ 2 - 2 * labCos * t + labSin ^ 2 * t ^ 2 * b ^ 2 := by
  rw [labNormFactor_def, Real.sq_sqrt]
  rw [labNormFactor_radicand_eq]
  positivity

/-- Sum-of-squares decomposition $Q(t, b)^2 = (t - c)^2 + s^2 (1 + t^2 b^2)$. -/
theorem labNormFactor_sq_eq_add_sq (t b : ℝ) :
    (labNormFactor t b) ^ 2 = (t - labCos) ^ 2 + labSin ^ 2 * (1 + t ^ 2 * b ^ 2) := by
  rw [sq_labNormFactor, labNormFactor_radicand_eq]

/-- `labNormFactor t b` is bounded below uniformly by `labSin`. -/
theorem labSin_le_labNormFactor (t b : ℝ) : labSin ≤ labNormFactor t b := by
  rw [← Real.sqrt_sq labSin_pos.le, labNormFactor_def]
  apply Real.sqrt_le_sqrt
  rw [labNormFactor_radicand_eq]
  have h1 : 0 ≤ (t - labCos) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ labSin ^ 2 * (t ^ 2 * b ^ 2) := by positivity
  linarith

/-- `labNormFactor t b` is strictly positive for all real $t, b$. -/
theorem labNormFactor_pos (t b : ℝ) : 0 < labNormFactor t b :=
  labSin_pos.trans_le (labSin_le_labNormFactor t b)

/-- Strict inequality $|t - c| < Q(t, b)$ ensuring strict monotonicity of $t + Q(t, b)$. -/
theorem abs_sub_labCos_lt_labNormFactor (t b : ℝ) :
    |t - labCos| < labNormFactor t b := by
  rw [← Real.sqrt_sq_eq_abs, labNormFactor_def]
  apply Real.sqrt_lt_sqrt (sq_nonneg _)
  rw [labNormFactor_radicand_eq]
  have hs : 0 < labSin ^ 2 := sq_pos_of_pos labSin_pos
  have htb : 0 ≤ t ^ 2 * b ^ 2 := by positivity
  nlinarith

/-- The denominator $t + Q(t, b)$ of `labRatioMap t b` is strictly positive for all real $t, b$. -/
theorem add_labNormFactor_pos (t b : ℝ) : 0 < t + labNormFactor t b := by
  rcases le_or_gt 0 t with ht | ht
  · have hq := labNormFactor_pos t b
    linarith
  · have hnt : 0 ≤ -t := by linarith
    have hlt : -t < labNormFactor t b := by
      rw [← Real.sqrt_sq hnt, labNormFactor_def]
      apply Real.sqrt_lt_sqrt (sq_nonneg _)
      have hc := labCos_pos
      have htb : 0 ≤ labSin ^ 2 * t ^ 2 * b ^ 2 := by positivity
      nlinarith
    linarith

/-- `labRatioMap t b` is strictly positive for all real $t, b$. -/
theorem labRatioMap_pos (t b : ℝ) : 0 < labRatioMap t b :=
  inv_pos.mpr (add_labNormFactor_pos t b)

/-- Homogeneous factorization $W(t b, b) = b Q(t, b)$ for $b \ge 0$. -/
theorem labFaceDoubleArea_eq_mul_labNormFactor {t b : ℝ} (hb : 0 ≤ b) :
    labFaceDoubleArea (t * b) b = b * labNormFactor t b := by
  rw [labFaceDoubleArea_def, labNormFactor_def]
  have hfac :
      (t * b) ^ 2 + b ^ 2 - 2 * (t * b) * b * labCos + (t * b) ^ 2 * b ^ 2 * labSin ^ 2 =
        b ^ 2 * (1 + t ^ 2 - 2 * labCos * t + labSin ^ 2 * t ^ 2 * b ^ 2) := by
    ring
  rw [hfac, Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb]

/-- Ratio factorization $W(a, b) = b Q(a / b, b)$ for $0 < b$. -/
theorem labFaceDoubleArea_eq_mul_labNormFactor_div {a b : ℝ} (hb : 0 < b) :
    labFaceDoubleArea a b = b * labNormFactor (a / b) b := by
  have ha : a / b * b = a := div_mul_cancel₀ a hb.ne'
  simpa [ha] using labFaceDoubleArea_eq_mul_labNormFactor (t := a / b) hb.le

/-- Homogeneous factorization $L(t b, b) = b \sqrt{1 + t^2 - 2 c t}$ for $b \ge 0$. -/
theorem labBaseEdge_eq_mul_sqrt {t b : ℝ} (hb : 0 ≤ b) :
    labBaseEdge (t * b) b = b * Real.sqrt (1 + t ^ 2 - 2 * labCos * t) := by
  rw [labBaseEdge_def]
  have hfac :
      (t * b) ^ 2 + b ^ 2 - 2 * (t * b) * b * labCos =
        b ^ 2 * (1 + t ^ 2 - 2 * labCos * t) := by
    ring
  rw [hfac, Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb]

/-- Ratio factorization $L(a, b) = b \sqrt{1 + (a / b)^2 - 2 c (a / b)}$ for $0 < b$. -/
theorem labBaseEdge_eq_mul_sqrt_div {a b : ℝ} (hb : 0 < b) :
    labBaseEdge a b = b * Real.sqrt (1 + (a / b) ^ 2 - 2 * labCos * (a / b)) := by
  have ha : a / b * b = a := div_mul_cancel₀ a hb.ne'
  simpa [ha] using labBaseEdge_eq_mul_sqrt (t := a / b) hb.le

/-- Exact parameter return map $(a, b) \mapsto (a b / (a + W(a, b)), a)$ induced by bisecting the
dihedral angle along $PA$ and exchanging the two base rays. -/
noncomputable def labParamStep (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * p.2 / (p.1 + labFaceDoubleArea p.1 p.2), p.1)

theorem labParamStep_def (p : ℝ × ℝ) :
    labParamStep p = (p.1 * p.2 / (p.1 + labFaceDoubleArea p.1 p.2), p.1) := rfl

@[simp, grind =]
theorem labParamStep_fst (p : ℝ × ℝ) :
    (labParamStep p).1 = p.1 * p.2 / (p.1 + labFaceDoubleArea p.1 p.2) := rfl

@[simp, grind =]
theorem labParamStep_snd (p : ℝ × ℝ) : (labParamStep p).2 = p.1 := rfl

/-- For `(a, b)` in `InLABParamRange`, the bisector segment length $e = a b / (a + W)$ is strictly
positive and strictly less than $b$. -/
theorem InLABParamRange.labParamStep_fst_mem_Ioo {a b : ℝ} (h : InLABParamRange a b) :
    0 < (labParamStep (a, b)).1 ∧ (labParamStep (a, b)).1 < b := by
  rw [labParamStep_fst]
  have ha := h.a_pos
  have hb := h.b_pos
  have hw := h.labFaceDoubleArea_pos
  refine ⟨by positivity, ?_⟩
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

/-- Spatial angle-bisector division identity $e / (b - e) = a / W$ for $e = a b / (a + W)$ when
`(a, b)` lies in `InLABParamRange`. -/
theorem InLABParamRange.bisector_ratio_eq {a b : ℝ} (h : InLABParamRange a b) :
    (labParamStep (a, b)).1 / (b - (labParamStep (a, b)).1) = a / labFaceDoubleArea a b := by
  rw [labParamStep_fst]
  have ha := h.a_pos
  have hb := h.b_pos
  have hw := h.labFaceDoubleArea_pos
  have haw : a + labFaceDoubleArea a b ≠ 0 := (add_pos ha hw).ne'
  have hsub :
      b - a * b / (a + labFaceDoubleArea a b) =
        b * labFaceDoubleArea a b / (a + labFaceDoubleArea a b) := by
    field_simp
    ring
  rw [hsub]
  field_simp

/-! ### Invariant range and monotonicity of $F$ -/

/-- At the upper-maximum corner $(t, b) = (3 / 4, 0)$, the normalized factor equals $1 / 2$. -/
theorem labNormFactor_three_fourths_zero : labNormFactor (3 / 4) 0 = 1 / 2 := by
  rw [labNormFactor_def, labCos_def]
  have hrad :
      (1 : ℝ) + (3 / 4) ^ 2 - 2 * (7 / 8) * (3 / 4) + labSin ^ 2 * (3 / 4) ^ 2 * 0 ^ 2 =
        (1 / 2) ^ 2 := by
    ring
  rw [hrad, Real.sqrt_sq (by norm_num)]

/-- At the corner $(t, b) = (3 / 4, 0)$, the ratio transition function evaluates to $4 / 5$. -/
theorem labRatioMap_eq_four_fifths_at_corner : labRatioMap (3 / 4) 0 = 4 / 5 := by
  rw [labRatioMap_def, labNormFactor_three_fourths_zero]
  norm_num

/-- At the opposite corner $(t, b) = (4 / 5, 1 / 4)$, $Q(4 / 5, 1 / 4)^2 = 399 / 1600$. -/
theorem labNormFactor_sq_at_corner : (labNormFactor (4 / 5) (1 / 4)) ^ 2 = 399 / 1600 := by
  rw [sq_labNormFactor, labCos_def, labSin_sq]
  norm_num

/-- `labNormFactor t b` is monotone in $b$ on $[0, \infty)$. -/
theorem labNormFactor_mono_right (t : ℝ) {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb : b₁ ≤ b₂) :
    labNormFactor t b₁ ≤ labNormFactor t b₂ := by
  rw [labNormFactor_def, labNormFactor_def]
  apply Real.sqrt_le_sqrt
  have hsq : b₁ ^ 2 ≤ b₂ ^ 2 := pow_le_pow_left₀ hb₁ hb 2
  have hst : 0 ≤ labSin ^ 2 * t ^ 2 := by positivity
  have hmul : labSin ^ 2 * t ^ 2 * b₁ ^ 2 ≤ labSin ^ 2 * t ^ 2 * b₂ ^ 2 :=
    mul_le_mul_of_nonneg_left hsq hst
  linarith

/-- `labRatioMap t b` is antitone in $b$ on $[0, \infty)$. -/
theorem labRatioMap_anti_right {t b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb : b₁ ≤ b₂) :
    labRatioMap t b₂ ≤ labRatioMap t b₁ := by
  rw [labRatioMap_def, labRatioMap_def]
  exact inv_anti₀ (add_labNormFactor_pos t b₁)
    (add_le_add_right (labNormFactor_mono_right t hb₁ hb) t)

/-- `t ↦ labRatioMap t b` is strictly decreasing on $[0, \infty)$ for every real $b$. -/
theorem labRatioMap_lt_of_lt_left {t₁ t₂ : ℝ} (b : ℝ) (ht₁ : 0 ≤ t₁) (ht : t₁ < t₂) :
    labRatioMap t₂ b < labRatioMap t₁ b := by
  rw [labRatioMap_def, labRatioMap_def]
  apply inv_strictAnti₀ (add_labNormFactor_pos t₁ b)
  let q₁ := labNormFactor t₁ b
  let q₂ := labNormFactor t₂ b
  have hq₁ : 0 < q₁ := labNormFactor_pos t₁ b
  have hq₂ : 0 < q₂ := labNormFactor_pos t₂ b
  have hc₁ : -q₁ < t₁ - labCos := (abs_lt.mp (abs_sub_labCos_lt_labNormFactor t₁ b)).1
  have hc₂ : -q₂ < t₂ - labCos := (abs_lt.mp (abs_sub_labCos_lt_labNormFactor t₂ b)).1
  have hdiff_sq :
      q₂ ^ 2 - q₁ ^ 2 =
        (t₂ - t₁) * (t₁ + t₂ - 2 * labCos + labSin ^ 2 * b ^ 2 * (t₁ + t₂)) := by
    dsimp [q₁, q₂]
    rw [sq_labNormFactor, sq_labNormFactor]
    ring
  have hprod :
      ((t₂ + q₂) - (t₁ + q₁)) * (q₁ + q₂) =
        (t₂ - t₁) *
          ((q₁ + (t₁ - labCos)) + (q₂ + (t₂ - labCos)) + labSin ^ 2 * b ^ 2 * (t₁ + t₂)) := by
    calc
      ((t₂ + q₂) - (t₁ + q₁)) * (q₁ + q₂) = (t₂ - t₁) * (q₁ + q₂) + (q₂ ^ 2 - q₁ ^ 2) := by ring
      _ = (t₂ - t₁) *
            ((q₁ + (t₁ - labCos)) + (q₂ + (t₂ - labCos)) + labSin ^ 2 * b ^ 2 * (t₁ + t₂)) := by
        rw [hdiff_sq]
        ring
  have hterm : 0 ≤ labSin ^ 2 * b ^ 2 * (t₁ + t₂) := by
    have ht_sum : 0 ≤ t₁ + t₂ := by linarith
    positivity
  have hpos_rhs :
      0 < (t₂ - t₁) *
          ((q₁ + (t₁ - labCos)) + (q₂ + (t₂ - labCos)) + labSin ^ 2 * b ^ 2 * (t₁ + t₂)) := by
    apply mul_pos (by linarith)
    linarith
  have hpos_lhs : 0 < ((t₂ + q₂) - (t₁ + q₁)) * (q₁ + q₂) := by
    rwa [hprod]
  have hsub : 0 < (t₂ + q₂) - (t₁ + q₁) :=
    pos_of_mul_pos_left hpos_lhs (by linarith)
  dsimp [q₁, q₂] at hsub
  linarith

/-- `t ↦ labRatioMap t b` is antitone on $[0, \infty)$ for every real $b$. -/
theorem labRatioMap_anti_left {t₁ t₂ : ℝ} (b : ℝ) (ht₁ : 0 ≤ t₁) (ht : t₁ ≤ t₂) :
    labRatioMap t₂ b ≤ labRatioMap t₁ b := by
  rcases ht.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (labRatioMap_lt_of_lt_left b ht₁ hlt).le

/-- Joint antitonicity of `labRatioMap` on $[0, \infty) \times [0, \infty)$. -/
theorem labRatioMap_anti {t₁ t₂ b₁ b₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht : t₁ ≤ t₂) (hb₁ : 0 ≤ b₁)
    (hb : b₁ ≤ b₂) :
    labRatioMap t₂ b₂ ≤ labRatioMap t₁ b₁ :=
  (labRatioMap_anti_right hb₁ hb).trans (labRatioMap_anti_left b₁ ht₁ ht)

/-- For all $t \ge 3 / 4$ and all real $b$, the ratio map satisfies $F(t, b) \le 4 / 5$. -/
theorem labRatioMap_le_four_fifths {t b : ℝ} (ht : 3 / 4 ≤ t) :
    labRatioMap t b ≤ 4 / 5 := by
  have habs : labRatioMap t b = labRatioMap t |b| := by
    simp [labRatioMap_def, labNormFactor_def, sq_abs]
  rw [habs, ← labRatioMap_eq_four_fifths_at_corner]
  exact labRatioMap_anti (by norm_num) ht (le_refl 0) (abs_nonneg b)

/-- At the opposite corner $(4 / 5, 1 / 4)$, $10 / 13 < F(4 / 5, 1 / 4)$. -/
theorem ten_thirteenths_lt_labRatioMap_at_corner :
    10 / 13 < labRatioMap (4 / 5) (1 / 4) := by
  rw [labRatioMap_def]
  have hq : labNormFactor (4 / 5) (1 / 4) < 1 / 2 := by
    have hpos : 0 ≤ labNormFactor (4 / 5) (1 / 4) := (labNormFactor_pos _ _).le
    rw [← Real.sqrt_sq hpos, labNormFactor_sq_at_corner]
    have hhalf : (1 / 2 : ℝ) = Real.sqrt (400 / 1600) := by
      have hsq : (400 / 1600 : ℝ) = (1 / 2) ^ 2 := by norm_num
      rw [hsq, Real.sqrt_sq (by norm_num)]
    rw [hhalf]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hden : 4 / 5 + labNormFactor (4 / 5) (1 / 4) < 13 / 10 := by linarith
  have hpos : 0 < 4 / 5 + labNormFactor (4 / 5) (1 / 4) := add_labNormFactor_pos _ _
  rw [lt_inv_comm₀ (by norm_num) hpos]
  norm_num at hden ⊢
  linarith

/-- On $[0, 4 / 5] \times [0, 1 / 4]$, the ratio map satisfies the strict lower bound
$10 / 13 < F(t, b)$. -/
theorem ten_thirteenths_lt_labRatioMap {t b : ℝ} (ht₀ : 0 ≤ t) (ht : t ≤ 4 / 5) (hb₀ : 0 ≤ b)
    (hb : b ≤ 1 / 4) :
    10 / 13 < labRatioMap t b :=
  ten_thirteenths_lt_labRatioMap_at_corner.trans_le (labRatioMap_anti ht₀ ht hb₀ hb)

/-- On $[0, 4 / 5] \times [0, 1 / 4]$, the ratio map satisfies $3 / 4 \le F(t, b)$. -/
theorem three_fourths_le_labRatioMap {t b : ℝ} (ht₀ : 0 ≤ t) (ht : t ≤ 4 / 5) (hb₀ : 0 ≤ b)
    (hb : b ≤ 1 / 4) :
    3 / 4 ≤ labRatioMap t b := by
  have hlt := ten_thirteenths_lt_labRatioMap ht₀ ht hb₀ hb
  linarith

/-- For `(a, b)` in `InLABParamRange`, the parameter ratio after one step of `labParamStep` equals
`labRatioMap (a / b) b`. -/
theorem ratio_labParamStep {a b : ℝ} (h : InLABParamRange a b) :
    (labParamStep (a, b)).1 / (labParamStep (a, b)).2 = labRatioMap (a / b) b := by
  rw [labParamStep_fst, labParamStep_snd, labRatioMap_def]
  have ha := h.a_pos
  have hb := h.b_pos
  have hw := labFaceDoubleArea_eq_mul_labNormFactor_div (a := a) hb
  have hab : a = a / b * b := (div_mul_cancel₀ a hb.ne').symm
  have hden_eq : a + labFaceDoubleArea a b = b * (a / b + labNormFactor (a / b) b) := by
    rw [hw]
    nth_rw 1 [hab]
    ring
  have hq_pos : 0 < a / b + labNormFactor (a / b) b := add_labNormFactor_pos (a / b) b
  rw [hden_eq]
  field_simp [ha.ne', hb.ne', hq_pos.ne']

/-- The exact return map `labParamStep` maps the invariant parameter region `InLABParamRange` into
itself. -/
theorem inLABParamRange_labParamStep {a b : ℝ} (h : InLABParamRange a b) :
    InLABParamRange (labParamStep (a, b)).1 (labParamStep (a, b)).2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using h.a_pos
  · simp only [labParamStep_snd]
    linarith [h.a_le_one_fifth]
  · rw [ratio_labParamStep h]
    exact three_fourths_le_labRatioMap (by linarith [h.three_fourths_le_div])
      h.div_le_four_fifths h.b_nonneg h.b_le_one_fourth
  · rw [ratio_labParamStep h]
    exact labRatioMap_le_four_fifths h.three_fourths_le_div

/-! ### Seed parameters and iterated sequence bounds -/

/-- Initial parameter $a_0 = 3 / 16$ of the fixed-seed tetrahedron $T_0$. -/
noncomputable def labSeedA : ℝ := 3 / 16

theorem labSeedA_def : labSeedA = 3 / 16 := rfl

/-- Initial parameter $b_0 = 1 / 4$ of the fixed-seed tetrahedron $T_0$. -/
noncomputable def labSeedB : ℝ := 1 / 4

theorem labSeedB_def : labSeedB = 1 / 4 := rfl

/-- The seed parameters $(a_0, b_0) = (3 / 16, 1 / 4)$ belong to `InLABParamRange`. -/
theorem inLABParamRange_seed : InLABParamRange labSeedA labSeedB := by
  rw [inLABParamRange_iff, labSeedA_def, labSeedB_def]; norm_num

/-- Iterated parameter sequence $(a_n, b_n) = \mathrm{labParamStep}^n(a_0, b_0)$. -/
noncomputable def labParamSeq (n : ℕ) : ℝ × ℝ := labParamStep^[n] (labSeedA, labSeedB)

theorem labParamSeq_def (n : ℕ) : labParamSeq n = labParamStep^[n] (labSeedA, labSeedB) := rfl

@[simp, grind =]
theorem labParamSeq_zero : labParamSeq 0 = (labSeedA, labSeedB) := rfl

/-- One-step unfolding of `labParamSeq` at $n + 1$. -/
theorem labParamSeq_succ (n : ℕ) : labParamSeq (n + 1) = labParamStep (labParamSeq n) :=
  Function.iterate_succ_apply' labParamStep n (labSeedA, labSeedB)

/-- First parameter sequence $a_n$ along the constructed LAB branch. -/
noncomputable def labASeq (n : ℕ) : ℝ := (labParamSeq n).1

theorem labASeq_def (n : ℕ) : labASeq n = (labParamSeq n).1 := rfl

/-- Second parameter sequence $b_n$ along the constructed LAB branch. -/
noncomputable def labBSeq (n : ℕ) : ℝ := (labParamSeq n).2

theorem labBSeq_def (n : ℕ) : labBSeq n = (labParamSeq n).2 := rfl

/-- Parameter ratio sequence $t_n = a_n / b_n$ along the constructed LAB branch. -/
noncomputable def labTSeq (n : ℕ) : ℝ := labASeq n / labBSeq n

theorem labTSeq_def (n : ℕ) : labTSeq n = labASeq n / labBSeq n := rfl

@[simp, grind =]
theorem labASeq_zero : labASeq 0 = labSeedA := rfl

@[simp, grind =]
theorem labBSeq_zero : labBSeq 0 = labSeedB := rfl

@[simp, grind =]
theorem labTSeq_zero : labTSeq 0 = 3 / 4 := by
  rw [labTSeq_def, labASeq_zero, labBSeq_zero, labSeedA_def, labSeedB_def]
  norm_num

/-- Recurrence $b_{n + 1} = a_n$ along the constructed LAB branch. -/
theorem labBSeq_succ (n : ℕ) : labBSeq (n + 1) = labASeq n := by
  rw [labBSeq_def, labParamSeq_succ, labParamStep_snd, labASeq_def]

/-- Recurrence $a_{n + 1} = a_n b_n / (a_n + W(a_n, b_n))$ along the constructed LAB branch. -/
theorem labASeq_succ (n : ℕ) :
    labASeq (n + 1) =
      labASeq n * labBSeq n / (labASeq n + labFaceDoubleArea (labASeq n) (labBSeq n)) := by
  rw [labASeq_def, labParamSeq_succ, labParamStep_fst, labASeq_def, labBSeq_def]

/-- Every iterate $(a_n, b_n)$ of the seed belongs to the invariant region `InLABParamRange`. -/
theorem inLABParamRange_seq (n : ℕ) : InLABParamRange (labASeq n) (labBSeq n) := by
  induction n with
  | zero =>
    simpa using inLABParamRange_seed
  | succ n ih =>
    rw [labASeq_def, labBSeq_def, labParamSeq_succ]
    exact inLABParamRange_labParamStep ih

/-- Ratio recurrence $t_{n + 1} = F(t_n, b_n)$ along the constructed LAB branch. -/
theorem labTSeq_succ (n : ℕ) :
    labTSeq (n + 1) = labRatioMap (labTSeq n) (labBSeq n) := by
  rw [labTSeq_def, labASeq_def, labBSeq_def, labParamSeq_succ, ← Prod.eta (labParamSeq n)]
  simpa [labASeq_def, labBSeq_def, labTSeq_def] using ratio_labParamStep (inLABParamRange_seq n)

/-- `labASeq n` is strictly positive for every $n$. -/
theorem labASeq_pos (n : ℕ) : 0 < labASeq n := (inLABParamRange_seq n).a_pos

/-- `labBSeq n` is strictly positive for every $n$. -/
theorem labBSeq_pos (n : ℕ) : 0 < labBSeq n := (inLABParamRange_seq n).b_pos

/-- The sequence $b_n$ is strictly decreasing. -/
theorem strictAnti_labBSeq : StrictAnti labBSeq :=
  strictAnti_nat_of_succ_lt fun n ↦ by rw [labBSeq_succ]; exact (inLABParamRange_seq n).a_lt_b

/-- Exponential lower bound $(1 / 4) (3 / 4)^n \le b_n$ for every $n$. -/
theorem labBSeq_lower_bound (n : ℕ) : (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ n ≤ labBSeq n := by
  induction n with
  | zero => simp [labSeedB_def]
  | succ n ih =>
    rw [labBSeq_succ, pow_succ]
    linarith [(inLABParamRange_seq n).three_fourths_b_le_a]

/-- Exponential upper bound $b_n \le (1 / 4) (4 / 5)^n$ for every $n$. -/
theorem labBSeq_upper_bound (n : ℕ) : labBSeq n ≤ (1 / 4 : ℝ) * (4 / 5 : ℝ) ^ n := by
  induction n with
  | zero => simp [labSeedB_def]
  | succ n ih =>
    rw [labBSeq_succ, pow_succ]
    linarith [(inLABParamRange_seq n).a_le_four_fifths_b]

/-- Exponential upper bound $a_n \le (1 / 5) (4 / 5)^n$ for every $n$. -/
theorem labASeq_upper_bound (n : ℕ) : labASeq n ≤ (1 / 5 : ℝ) * (4 / 5 : ℝ) ^ n := by
  linarith [(inLABParamRange_seq n).a_le_four_fifths_b, labBSeq_upper_bound n]

/-- The parameter sequence $b_n$ converges to $0$ as $n \to \infty$. -/
theorem tendsto_labBSeq_zero : Filter.Tendsto labBSeq Filter.atTop (nhds 0) := by
  have hpow : Filter.Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) * (4 / 5 : ℝ) ^ n) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 4 / 5)
      (by norm_num : (4 / 5 : ℝ) < 1)).const_mul (1 / 4 : ℝ)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
    (fun n ↦ (labBSeq_pos n).le) labBSeq_upper_bound

/-- The parameter sequence $a_n$ converges to $0$ as $n \to \infty$. -/
theorem tendsto_labASeq_zero : Filter.Tendsto labASeq Filter.atTop (nhds 0) := by
  have hpow : Filter.Tendsto (fun n : ℕ ↦ (1 / 5 : ℝ) * (4 / 5 : ℝ) ^ n) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 4 / 5)
      (by norm_num : (4 / 5 : ℝ) < 1)).const_mul (1 / 5 : ℝ)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
    (fun n ↦ (labASeq_pos n).le) labASeq_upper_bound

/-- The longest edge length $\sqrt{1 + b_n^2}$ converges to $1$ as $n \to \infty$. -/
theorem tendsto_sqrt_one_add_labBSeq_sq :
    Filter.Tendsto (fun n ↦ Real.sqrt (1 + (labBSeq n) ^ 2)) Filter.atTop (nhds 1) := by
  have hcont : Continuous (fun x : ℝ ↦ Real.sqrt (1 + x ^ 2)) := by fun_prop
  have hlim := (hcont.tendsto 0).comp tendsto_labBSeq_zero
  simpa [Function.comp_def] using hlim

/-! ### Trigonometric, dihedral/face-cosine, edge-length, and aspect-ratio estimates -/

/-- For every nonnegative real $x$, $\arctan x \le x$. -/
theorem arctan_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.arctan x ≤ x :=
  Real.arctan_le_self hx

/-- For every nonnegative real $x$, $\arccos((1 + x^2)^{-1 / 2}) \le x$. -/
theorem arccos_inv_sqrt_one_add_sq_le {x : ℝ} (hx : 0 ≤ x) :
    Real.arccos ((Real.sqrt (1 + x ^ 2))⁻¹) ≤ x := by
  rw [← Real.arctan_eq_arccos hx]
  exact Real.arctan_le_self hx

/-- Along the constructed LAB branch, $\arctan a_n \le (1 / 5) (4 / 5)^n$. -/
theorem arctan_labASeq_le (n : ℕ) :
    Real.arctan (labASeq n) ≤ (1 / 5 : ℝ) * (4 / 5 : ℝ) ^ n :=
  (arctan_le_self_of_nonneg (labASeq_pos n).le).trans (labASeq_upper_bound n)

/-- Along the constructed LAB branch, $\arccos((1 + a_n^2)^{-1 / 2}) \le (1 / 5) (4 / 5)^n$. -/
theorem arccos_inv_sqrt_one_add_labASeq_sq_le (n : ℕ) :
    Real.arccos ((Real.sqrt (1 + (labASeq n) ^ 2))⁻¹) ≤ (1 / 5 : ℝ) * (4 / 5 : ℝ) ^ n :=
  (arccos_inv_sqrt_one_add_sq_le (labASeq_pos n).le).trans (labASeq_upper_bound n)

/-- For `(a, b)` in `InLABParamRange`, $a - b c < 0$ (so the dihedral angle at $PA$ is obtuse). -/
theorem InLABParamRange.a_sub_b_mul_labCos_neg {a b : ℝ} (h : InLABParamRange a b) :
    a - b * labCos < 0 := by
  rw [labCos_def]
  linarith [h.b_pos, h.a_le_four_fifths_b]

/-- For `(a, b)` in `InLABParamRange`, $0 < b - a c$ (so the dihedral angle at $PB$ is acute). -/
theorem InLABParamRange.b_sub_a_mul_labCos_pos {a b : ℝ} (h : InLABParamRange a b) :
    0 < b - a * labCos := by
  rw [labCos_def]
  linarith [h.b_pos, h.a_le_four_fifths_b]

private lemma one_add_sq_sub_two_labCos_pos (t : ℝ) :
    0 < 1 + t ^ 2 - 2 * labCos * t := by
  have hrad : 1 + t ^ 2 - 2 * labCos * t = (t - labCos) ^ 2 + labSin ^ 2 := by
    calc
      1 + t ^ 2 - 2 * labCos * t = (labCos ^ 2 + labSin ^ 2) + t ^ 2 - 2 * labCos * t := by
        rw [labCos_sq_add_labSin_sq]
      _ = (t - labCos) ^ 2 + labSin ^ 2 := by ring
  rw [hrad]
  have hs : 0 < labSin ^ 2 := sq_pos_of_pos labSin_pos
  positivity

/-- For $t \in [3 / 4, 4 / 5]$, the base-angle cosine $(t - c) / \sqrt{1 + t^2 - 2 c t}$ is bounded
below by $-1 / 4$. -/
theorem neg_one_fourth_le_sub_labCos_div_sqrt {t : ℝ} (ht₁ : 3 / 4 ≤ t) (ht₂ : t ≤ 4 / 5) :
    -1 / 4 ≤ (t - labCos) / Real.sqrt (1 + t ^ 2 - 2 * labCos * t) := by
  have hrad := one_add_sq_sub_two_labCos_pos t
  have hsqrt : 0 < Real.sqrt (1 + t ^ 2 - 2 * labCos * t) := Real.sqrt_pos.mpr hrad
  rw [le_div_iff₀ hsqrt]
  have hct : 0 ≤ labCos - t := by
    rw [labCos_def]
    linarith
  have hsq :
      (labCos - t) ^ 2 ≤ (1 / 4 * Real.sqrt (1 + t ^ 2 - 2 * labCos * t)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hrad.le, labCos_def]
    have hident :
        (1 / 4 : ℝ) ^ 2 * (1 + t ^ 2 - 2 * (7 / 8) * t) - (7 / 8 - t) ^ 2 =
          (15 / 64) * (4 * t - 3) * (1 - t) := by
      ring
    have hprod : 0 ≤ (15 / 64 : ℝ) * (4 * t - 3) * (1 - t) := by
      apply mul_nonneg
      · exact mul_nonneg (by norm_num) (by linarith)
      · linarith
    linarith
  have hle : labCos - t ≤ 1 / 4 * Real.sqrt (1 + t ^ 2 - 2 * labCos * t) := by
    have hnonneg : 0 ≤ 1 / 4 * Real.sqrt (1 + t ^ 2 - 2 * labCos * t) := by positivity
    simpa [Real.sqrt_sq hct, Real.sqrt_sq hnonneg] using Real.sqrt_le_sqrt hsq
  linarith

/-- For $t \le 4 / 5$, the base-angle cosine $(t - c) / \sqrt{1 + t^2 - 2 c t}$ is strictly
negative. -/
theorem sub_labCos_div_sqrt_neg {t : ℝ} (ht₂ : t ≤ 4 / 5) :
    (t - labCos) / Real.sqrt (1 + t ^ 2 - 2 * labCos * t) < 0 := by
  have hsqrt : 0 < Real.sqrt (1 + t ^ 2 - 2 * labCos * t) :=
    Real.sqrt_pos.mpr (one_add_sq_sub_two_labCos_pos t)
  have hnum : t - labCos < 0 := by
    rw [labCos_def]
    linarith
  exact div_neg_of_neg_of_pos hnum hsqrt

/-- For `(a, b)` in `InLABParamRange`, $(a - b c) / L(a, b)$ equals
$(t - c) / \sqrt{1 + t^2 - 2 c t}$ with $t = a / b$. -/
theorem InLABParamRange.sub_mul_labCos_div_labBaseEdge_eq {a b : ℝ} (h : InLABParamRange a b) :
    (a - b * labCos) / labBaseEdge a b =
      (a / b - labCos) / Real.sqrt (1 + (a / b) ^ 2 - 2 * labCos * (a / b)) := by
  have hb := h.b_pos
  rw [labBaseEdge_eq_mul_sqrt_div hb]
  have hnum : a - b * labCos = b * (a / b - labCos) := by
    have hab : a / b * b = a := div_mul_cancel₀ a hb.ne'
    linear_combination -hab
  rw [hnum, mul_div_mul_left _ _ hb.ne']

/-- For `(a, b)` in `InLABParamRange`, the cosine $(a - b c) / L(a, b)$ of $\angle OAB$ is bounded
below by $-1 / 4$. -/
theorem InLABParamRange.neg_one_fourth_le_cos_baseAngle {a b : ℝ} (h : InLABParamRange a b) :
    -1 / 4 ≤ (a - b * labCos) / labBaseEdge a b := by
  rw [h.sub_mul_labCos_div_labBaseEdge_eq]
  exact neg_one_fourth_le_sub_labCos_div_sqrt h.three_fourths_le_div h.div_le_four_fifths

/-- For `(a, b)` in `InLABParamRange`, the cosine $(a - b c) / L(a, b)$ of $\angle OAB$ is strictly
negative. -/
theorem InLABParamRange.cos_baseAngle_neg {a b : ℝ} (h : InLABParamRange a b) :
    (a - b * labCos) / labBaseEdge a b < 0 :=
  div_neg_of_neg_of_pos h.a_sub_b_mul_labCos_neg h.labBaseEdge_pos

/-- For `(a, b)` in `InLABParamRange`, $(a - b c) / L(a, b) \le (a - b c) / W(a, b)$. -/
theorem InLABParamRange.cos_baseAngle_le_cos_dihedralPA {a b : ℝ} (h : InLABParamRange a b) :
    (a - b * labCos) / labBaseEdge a b ≤ (a - b * labCos) / labFaceDoubleArea a b := by
  have hpos : 0 ≤ b * labCos - a := by linarith [h.a_sub_b_mul_labCos_neg]
  have hdiv :
      (b * labCos - a) / labFaceDoubleArea a b ≤ (b * labCos - a) / labBaseEdge a b :=
    div_le_div_of_nonneg_left hpos h.labBaseEdge_pos (labBaseEdge_le_labFaceDoubleArea a b)
  linarith [show (a - b * labCos) / labBaseEdge a b = -((b * labCos - a) / labBaseEdge a b) by ring,
    show (a - b * labCos) / labFaceDoubleArea a b =
      -((b * labCos - a) / labFaceDoubleArea a b) by ring]

/-- For `(a, b)` in `InLABParamRange`, the dihedral cosine $(a - b c) / W(a, b)$ at $PA$ is bounded
below by $-1 / 4$. -/
theorem InLABParamRange.neg_one_fourth_le_cos_dihedralPA {a b : ℝ} (h : InLABParamRange a b) :
    -1 / 4 ≤ (a - b * labCos) / labFaceDoubleArea a b :=
  h.neg_one_fourth_le_cos_baseAngle.trans h.cos_baseAngle_le_cos_dihedralPA

/-- For `(a, b)` in `InLABParamRange`, the dihedral cosine $(a - b c) / W(a, b)$ at $PA$ is
strictly negative. -/
theorem InLABParamRange.cos_dihedralPA_neg {a b : ℝ} (h : InLABParamRange a b) :
    (a - b * labCos) / labFaceDoubleArea a b < 0 :=
  div_neg_of_neg_of_pos h.a_sub_b_mul_labCos_neg h.labFaceDoubleArea_pos

/-- For `(a, b)` in `InLABParamRange`, the cosine of $\angle PAB$ is strictly greater than the
cosine of $\angle OAB$. -/
theorem InLABParamRange.cos_baseAngle_lt_cos_facePAB {a b : ℝ} (h : InLABParamRange a b) :
    (a - b * labCos) / labBaseEdge a b <
      a / Real.sqrt (1 + a ^ 2) * ((a - b * labCos) / labBaseEdge a b) := by
  have ha := h.a_pos
  have hsqrt_gt : a < Real.sqrt (1 + a ^ 2) := by
    nth_rw 1 [← Real.sqrt_sq ha.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg a) (by linarith)
  have hsqrt_pos : 0 < Real.sqrt (1 + a ^ 2) := ha.trans hsqrt_gt
  have hfac_lt_one : a / Real.sqrt (1 + a ^ 2) < 1 := (div_lt_one hsqrt_pos).mpr hsqrt_gt
  have hneg := h.cos_baseAngle_neg
  nlinarith

/-- For `(a, b)` in `InLABParamRange`, the cosine of $\angle PAB$ is bounded below by $-1 / 4$. -/
theorem InLABParamRange.neg_one_fourth_le_cos_facePAB {a b : ℝ} (h : InLABParamRange a b) :
    -1 / 4 ≤ a / Real.sqrt (1 + a ^ 2) * ((a - b * labCos) / labBaseEdge a b) :=
  h.neg_one_fourth_le_cos_baseAngle.trans h.cos_baseAngle_lt_cos_facePAB.le

/-- For `(a, b)` in `InLABParamRange`, the cosine of $\angle PAB$ is strictly negative. -/
theorem InLABParamRange.cos_facePAB_neg {a b : ℝ} (h : InLABParamRange a b) :
    a / Real.sqrt (1 + a ^ 2) * ((a - b * labCos) / labBaseEdge a b) < 0 := by
  have ha := h.a_pos
  have hfac_pos : 0 < a / Real.sqrt (1 + a ^ 2) := by positivity
  exact mul_neg_of_pos_of_neg hfac_pos h.cos_baseAngle_neg

/-- For $t \in [3 / 4, 4 / 5]$, $(1 - c t) / \sqrt{1 + t^2 - 2 c t} \le 11 / 16$. -/
theorem one_sub_labCos_mul_div_sqrt_le {t : ℝ} (ht₁ : 3 / 4 ≤ t) (ht₂ : t ≤ 4 / 5) :
    (1 - labCos * t) / Real.sqrt (1 + t ^ 2 - 2 * labCos * t) ≤ 11 / 16 := by
  have hrad := one_add_sq_sub_two_labCos_pos t
  have hsqrt : 0 < Real.sqrt (1 + t ^ 2 - 2 * labCos * t) := Real.sqrt_pos.mpr hrad
  rw [div_le_iff₀ hsqrt]
  have hnum : 0 ≤ 1 - labCos * t := by
    rw [labCos_def]
    linarith
  have hsq :
      (1 - labCos * t) ^ 2 ≤ (11 / 16 * Real.sqrt (1 + t ^ 2 - 2 * labCos * t)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hrad.le, labCos_def]
    have hident :
        (11 / 16 : ℝ) ^ 2 * (1 + t ^ 2 - 2 * (7 / 8) * t) - (1 - (7 / 8) * t) ^ 2 =
          (15 / 1024) * (4 * t - 3) * (12 - 5 * t) := by
      ring
    have hprod : 0 ≤ (15 / 1024 : ℝ) * (4 * t - 3) * (12 - 5 * t) := by
      apply mul_nonneg
      · exact mul_nonneg (by norm_num) (by linarith)
      · linarith
    linarith
  have hrhs : 0 ≤ 11 / 16 * Real.sqrt (1 + t ^ 2 - 2 * labCos * t) := by positivity
  simpa [Real.sqrt_sq hnum, Real.sqrt_sq hrhs] using Real.sqrt_le_sqrt hsq

/-- For `(a, b)` in `InLABParamRange`, the dihedral cosine $(b - a c) / W(a, b)$ at $PB$ is
strictly positive. -/
theorem InLABParamRange.cos_dihedralPB_pos {a b : ℝ} (h : InLABParamRange a b) :
    0 < (b - a * labCos) / labFaceDoubleArea a b :=
  div_pos h.b_sub_a_mul_labCos_pos h.labFaceDoubleArea_pos

/-- For `(a, b)` in `InLABParamRange`, $(b - a c) / W(a, b) \le 11 / 16$. -/
theorem InLABParamRange.cos_dihedralPB_le_eleven_sixteenths {a b : ℝ} (h : InLABParamRange a b) :
    (b - a * labCos) / labFaceDoubleArea a b ≤ 11 / 16 := by
  have hle_L :
      (b - a * labCos) / labFaceDoubleArea a b ≤ (b - a * labCos) / labBaseEdge a b :=
    div_le_div_of_nonneg_left h.b_sub_a_mul_labCos_pos.le h.labBaseEdge_pos
      (labBaseEdge_le_labFaceDoubleArea a b)
  have hb := h.b_pos
  have h_eq :
      (b - a * labCos) / labBaseEdge a b =
        (1 - labCos * (a / b)) / Real.sqrt (1 + (a / b) ^ 2 - 2 * labCos * (a / b)) := by
    rw [labBaseEdge_eq_mul_sqrt_div hb]
    have hnum : b - a * labCos = b * (1 - labCos * (a / b)) := by
      have hab : a / b * b = a := div_mul_cancel₀ a hb.ne'
      calc
        b - a * labCos = b - a / b * b * labCos := by rw [hab]
        _ = b * (1 - labCos * (a / b)) := by ring
    rw [hnum, mul_div_mul_left _ _ hb.ne']
  exact hle_L.trans (h_eq.le.trans
    (one_sub_labCos_mul_div_sqrt_le h.three_fourths_le_div h.div_le_four_fifths))

/-- For `(a, b)` in `InLABParamRange`, $(b - a c) / W(a, b) < c$. -/
theorem InLABParamRange.cos_dihedralPB_lt_labCos {a b : ℝ} (h : InLABParamRange a b) :
    (b - a * labCos) / labFaceDoubleArea a b < labCos :=
  h.cos_dihedralPB_le_eleven_sixteenths.trans_lt (by rw [labCos_def]; norm_num)

/-- For `(a, b)` in `InLABParamRange`, the dihedral cosine $a b s / W(a, b)$ at $AB$ is strictly
positive. -/
theorem InLABParamRange.cos_dihedralAB_pos {a b : ℝ} (h : InLABParamRange a b) :
    0 < a * b * labSin / labFaceDoubleArea a b := by
  have ha := h.a_pos; have hb := h.b_pos; have hs := labSin_pos; have hw := h.labFaceDoubleArea_pos
  positivity

/-- For `(a, b)` in `InLABParamRange`, $a b s / W(a, b) \le a$. -/
theorem InLABParamRange.cos_dihedralAB_le_a {a b : ℝ} (h : InLABParamRange a b) :
    a * b * labSin / labFaceDoubleArea a b ≤ a := by
  have ha := h.a_pos
  have hb := h.b_pos
  have hs := labSin_pos
  rw [labFaceDoubleArea_eq_mul_labNormFactor_div hb]
  have hq : b * labSin ≤ b * labNormFactor (a / b) b :=
    mul_le_mul_of_nonneg_left (labSin_le_labNormFactor (a / b) b) hb.le
  have hdiv :
      a * b * labSin / (b * labNormFactor (a / b) b) ≤ a * b * labSin / (b * labSin) :=
    div_le_div_of_nonneg_left (by positivity) (mul_pos hb hs) hq
  have hcancel : a * b * labSin / (b * labSin) = a := by field_simp [hb.ne', hs.ne']
  exact hdiv.trans_eq hcancel

/-- For `(a, b)` in `InLABParamRange`, $a b s / W(a, b) \le 1 / 5$. -/
theorem InLABParamRange.cos_dihedralAB_le_one_fifth {a b : ℝ} (h : InLABParamRange a b) :
    a * b * labSin / labFaceDoubleArea a b ≤ 1 / 5 :=
  h.cos_dihedralAB_le_a.trans h.a_le_one_fifth

/-- For `(a, b)` in `InLABParamRange`, $a b s / W(a, b) < c$. -/
theorem InLABParamRange.cos_dihedralAB_lt_labCos {a b : ℝ} (h : InLABParamRange a b) :
    a * b * labSin / labFaceDoubleArea a b < labCos :=
  h.cos_dihedralAB_le_one_fifth.trans_lt (by rw [labCos_def]; norm_num)

/-- For `(a, b)` in `InLABParamRange`, $1 < \sqrt{1 + b^2}$. -/
theorem InLABParamRange.one_lt_sqrt_one_add_b_sq {a b : ℝ} (h : InLABParamRange a b) :
    1 < Real.sqrt (1 + b ^ 2) := by
  have hb : 0 < b ^ 2 := sq_pos_of_pos h.b_pos
  nth_rw 1 [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt zero_le_one (by linarith)

/-- For `(a, b)` in `InLABParamRange`, $1 \le \sqrt{1 + b^2}$. -/
theorem InLABParamRange.one_le_sqrt_one_add_b_sq {a b : ℝ} (h : InLABParamRange a b) :
    1 ≤ Real.sqrt (1 + b ^ 2) :=
  h.one_lt_sqrt_one_add_b_sq.le

/-- For `(a, b)` in `InLABParamRange`, $b < \sqrt{1 + b^2}$. -/
theorem InLABParamRange.b_lt_sqrt_one_add_b_sq {a b : ℝ} (h : InLABParamRange a b) :
    b < Real.sqrt (1 + b ^ 2) := by
  linarith [h.b_le_one_fourth, h.one_lt_sqrt_one_add_b_sq]

/-- For `(a, b)` in `InLABParamRange`, $a < \sqrt{1 + b^2}$. -/
theorem InLABParamRange.a_lt_sqrt_one_add_b_sq {a b : ℝ} (h : InLABParamRange a b) :
    a < Real.sqrt (1 + b ^ 2) :=
  h.a_lt_b.trans h.b_lt_sqrt_one_add_b_sq

/-- For `(a, b)` in `InLABParamRange`, the base edge $L(a, b)$ is strictly shorter than $b$. -/
theorem InLABParamRange.labBaseEdge_lt_b {a b : ℝ} (h : InLABParamRange a b) :
    labBaseEdge a b < b := by
  have hsq : (labBaseEdge a b) ^ 2 < b ^ 2 := by
    rw [sq_labBaseEdge, labCos_def]
    nlinarith [h.a_pos, h.a_lt_b]
  simpa [Real.sqrt_sq (labBaseEdge_nonneg a b), Real.sqrt_sq h.b_nonneg] using
    Real.sqrt_lt_sqrt (sq_nonneg _) hsq

/-- For `(a, b)` in `InLABParamRange`, $L(a, b) < 1$. -/
theorem InLABParamRange.labBaseEdge_lt_one {a b : ℝ} (h : InLABParamRange a b) :
    labBaseEdge a b < 1 :=
  h.labBaseEdge_lt_b.trans_le (h.b_le_one_fourth.trans (by norm_num))

/-- For `(a, b)` in `InLABParamRange`, $L(a, b) < \sqrt{1 + b^2}$. -/
theorem InLABParamRange.labBaseEdge_lt_sqrt_one_add_b_sq {a b : ℝ} (h : InLABParamRange a b) :
    labBaseEdge a b < Real.sqrt (1 + b ^ 2) :=
  h.labBaseEdge_lt_b.trans h.b_lt_sqrt_one_add_b_sq

/-- For `(a, b)` in `InLABParamRange`, $\sqrt{1 + a^2} < \sqrt{1 + b^2}$. -/
theorem InLABParamRange.sqrt_one_add_a_sq_lt_sqrt_one_add_b_sq {a b : ℝ}
    (h : InLABParamRange a b) :
    Real.sqrt (1 + a ^ 2) < Real.sqrt (1 + b ^ 2) := by
  apply Real.sqrt_lt_sqrt (by positivity)
  have hsq : a ^ 2 < b ^ 2 := sq_lt_sq' (by linarith [h.a_pos, h.b_pos]) h.a_lt_b
  linarith

/-- Exponential aspect-ratio divergence lower bound
$(64 / \sqrt{15}) (5 / 4)^n \le 2 / (s b_n)$ for every $n$. -/
theorem aspect_ratio_lower_bound (n : ℕ) :
    (64 / Real.sqrt 15) * (5 / 4 : ℝ) ^ n ≤ 2 / (labSin * labBSeq n) := by
  have hb_pos := labBSeq_pos n
  have hs_pos := labSin_pos
  have hb_le := labBSeq_upper_bound n
  have hprod_le :
      labSin * labBSeq n ≤ (Real.sqrt 15 / 32) * (4 / 5 : ℝ) ^ n := by
    calc
      labSin * labBSeq n ≤ (Real.sqrt 15 / 8) * ((1 / 4 : ℝ) * (4 / 5 : ℝ) ^ n) := by
        rw [← labSin_def]
        exact mul_le_mul_of_nonneg_left hb_le hs_pos.le
      _ = (Real.sqrt 15 / 32) * (4 / 5 : ℝ) ^ n := by ring
  have hdiv :
      2 / ((Real.sqrt 15 / 32) * (4 / 5 : ℝ) ^ n) ≤ 2 / (labSin * labBSeq n) :=
    div_le_div_of_nonneg_left (by norm_num) (mul_pos hs_pos hb_pos) hprod_le
  have h_eq :
      (64 / Real.sqrt 15) * (5 / 4 : ℝ) ^ n =
        2 / ((Real.sqrt 15 / 32) * (4 / 5 : ℝ) ^ n) := by
    have hs15 : Real.sqrt 15 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hpow45 : (4 / 5 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    field_simp [hs15, hpow45]
    rw [mul_assoc, ← mul_pow]
    norm_num
  rwa [← h_eq] at hdiv

end Papers.arxiv_2609_18788
