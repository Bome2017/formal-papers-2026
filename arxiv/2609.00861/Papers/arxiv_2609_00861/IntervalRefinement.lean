module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carmine Giordano, "Low-Thrust Trajectory
   Optimization with Quantum Computing and Sequential Convex Programming", arXiv:2609.00861,
   https://arxiv.org/abs/2609.00861v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_00861.Defs
public import Papers.arxiv_2609_00861.QuboEncoding

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Iterative Interval Refinement for Fixed-Point QUBO Encodings

Formalization of Section 3.2 iterative interval refinement (lines 381--400) of Carmine Giordano,
*Low-Thrust Trajectory Optimization with Quantum Computing and Sequential Convex Programming*
(`arXiv:2609.00861`), built directly on `fixedPointStep`, `fixedPointDecode`,
`vecFixedPointDecode`, `lInfNorm`, and `Optimization.Qubo.binaryAncillaOfNat`.

## Main declarations

- **Scalar interval refinement**: `refinedWidth`,
  `centerGridIndex`, `refinedStep`, `refinedMin`, `refinedMax`, `refinedMax_sub_refinedMin`,
  `refinedMin_le_refinedMax`, `centerGridIndex_lt_two_pow`, `fixedPointDecode_refined_center`,
  `fixedPointStep_refined_eq`, `refinedStep_eq_max`, `fixedPointStep_refined_eq_max`,
  `refinedStep_eq_beta_mul_of_le`, `exists_isBinaryVec_abs_sub_fixedPointDecode_refined_le`.
- **Iterated contraction and interval updates**: `iterRefinedWidth`, `iterRefinedStep`,
  `iterRefinedWidth_eq_max`, `iterRefinedWidth_le_max`, `iterRefinedWidth_antitone`,
  `exists_iterRefinedStep_le`, `refineInterval`, `iterRefinedInterval`,
  `iterRefinedInterval_width`, `fixedPointStep_iterRefinedInterval`,
  `fixedPointDecode_iterRefinedInterval_succ`.
- **Vector refinement and $\ell_\infty$ tolerance stopping**: `centerBinaryVec`,
  `isBinaryVec_centerBinaryVec`, `vecRefinedMin`, `vecRefinedMax`,
  `vecRefinedMin_le_vecRefinedMax`, `vecFixedPointDecode_refined_center`,
  `exists_iterRefinedStep_uniform_le`, `exists_isBinaryVec_lInfNorm_sub_vecFixedPointDecode_le`.
- **Clipped physical bounds (line 397)**: `clippedBounds`, `clippedBounds_sub`,
  `clippedBounds_fst_le_snd`, `clippedBounds_subset_Icc`, `mem_Icc_clippedBounds`,
  `clippedBounds_refined_props`, `exists_isBinaryVec_fixedPointDecode_clipped_left_iff`,
  `clippedBounds_exact_representability_counterexample`.

## Source correspondence

Corresponds to Section 3.2 (`main.tex`, lines 381--400,
`arXiv:2609.00861v1`):
- `\label{eq:Wi}` and discretization step: `refinedWidth`, `refinedStep`,
  `refinedStep_eq_max`, `iterRefinedWidth`, `iterRefinedStep`, `iterRefinedWidth_eq_max`.
- `\label{eq:bnds}` and exact center representability: `centerGridIndex`, `refinedMin`,
  `refinedMax`, `refinedMax_sub_refinedMin`, `refinedMin_le_refinedMax`,
  `centerGridIndex_lt_two_pow`, `fixedPointDecode_refined_center`,
  `fixedPointStep_refined_eq`, `vecRefinedMin`, `vecRefinedMax`,
  `vecFixedPointDecode_refined_center`.
- Physical bound clipping (line 397): `clippedBounds`, `clippedBounds_subset_Icc`,
  `clippedBounds_sub`, `mem_Icc_clippedBounds`,
  `exists_isBinaryVec_fixedPointDecode_clipped_left_iff`,
  `clippedBounds_exact_representability_counterexample`.
- Step-size tolerance stopping criterion (line 400): `exists_iterRefinedStep_le`,
  `exists_iterRefinedStep_uniform_le`, `exists_isBinaryVec_lInfNorm_sub_vecFixedPointDecode_le`.

## Formalization Notes

None. Routine formalization preconditions ($1 \le n_b$, $0 \le W_{\min}$, $0 < \beta < 1$, and
$W \le U - L$ for interval sliding) guard denominators and interval feasibility. As noted in the
source, left-clipping to a fixed physical bound $L$ preserves exact representability at fixed step
$\Delta$ only when $y^\star - L$ is a grid multiple of $\Delta$.
-/

@[expose] public section

open PaperLib

namespace Papers.arxiv_2609_00861

private lemma two_pow_sub_one_pos_refine {nb : ℕ} (hnb : 1 ≤ nb) : (0 : ℝ) < (2 : ℝ) ^ nb - 1 := by
  have hpow : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ nb := pow_le_pow_right₀ (by norm_num) hnb
  linarith

/-! ### 1. Scalar interval refinement -/

section ScalarRefinement

/-- Refined interval width $\max(\beta w, W_{\min})$ preventing over-refinement below
$W_{\min}$. -/
def refinedWidth (beta wMin w : ℝ) : ℝ := max (beta * w) wMin
lemma refinedWidth_def (beta wMin w : ℝ) : refinedWidth beta wMin w = max (beta * w) wMin := rfl
@[simp, grind =] lemma refinedWidth_apply (beta wMin w : ℝ) :
    refinedWidth beta wMin w = max (beta * w) wMin := rfl

/-- When $0 \le W_{\min}$, `refinedWidth beta wMin w` is nonnegative. -/
theorem refinedWidth_nonneg {beta wMin : ℝ} (hwMin : 0 ≤ wMin) (w : ℝ) :
    0 ≤ refinedWidth beta wMin w :=
  le_trans hwMin (le_max_right _ _)

/-- Correcting grid index $\gamma = \lfloor (2^{n_b} - 1) / 2 \rfloor$ centering the optimal value
on an $n_b$-bit unsigned binary grid. -/
def centerGridIndex (nb : ℕ) : ℕ := (2 ^ nb - 1) / 2
lemma centerGridIndex_def (nb : ℕ) : centerGridIndex nb = (2 ^ nb - 1) / 2 := rfl
@[simp, grind =] lemma centerGridIndex_apply (nb : ℕ) :
    centerGridIndex nb = (2 ^ nb - 1) / 2 := rfl

/-- The centering index `centerGridIndex nb` is strictly less than $2^{n_b}$. -/
theorem centerGridIndex_lt_two_pow (nb : ℕ) : centerGridIndex nb < 2 ^ nb := by
  rw [centerGridIndex_def]
  have hpow : 1 ≤ 2 ^ nb := Nat.one_le_pow nb 2 (by norm_num)
  exact lt_of_le_of_lt (Nat.div_le_self _ 2) (Nat.sub_lt hpow Nat.one_pos)

/-- Refined quantization step size $\Delta = \mathrm{refinedWidth}\,\beta\,W_{\min}\,(y_{\max} -
y_{\min}) / (2^{n_b} - 1)$. -/
noncomputable def refinedStep (beta wMin : ℝ) (nb : ℕ) (yMin yMax : ℝ) : ℝ :=
  refinedWidth beta wMin (yMax - yMin) / ((2 : ℝ) ^ nb - 1)
lemma refinedStep_def (beta wMin : ℝ) (nb : ℕ) (yMin yMax : ℝ) :
    refinedStep beta wMin nb yMin yMax =
      refinedWidth beta wMin (yMax - yMin) / ((2 : ℝ) ^ nb - 1) := rfl
@[simp, grind =] lemma refinedStep_apply (beta wMin : ℝ) (nb : ℕ) (yMin yMax : ℝ) :
    refinedStep beta wMin nb yMin yMax =
      refinedWidth beta wMin (yMax - yMin) / ((2 : ℝ) ^ nb - 1) := rfl

/-- When $1 \le n_b$ and $0 \le W_{\min}$, `refinedStep` is nonnegative. -/
theorem refinedStep_nonneg (beta : ℝ) {wMin : ℝ} {nb : ℕ} (hnb : 1 ≤ nb) (hwMin : 0 ≤ wMin)
    (yMin yMax : ℝ) : 0 ≤ refinedStep beta wMin nb yMin yMax :=
  div_nonneg (refinedWidth_nonneg hwMin _) (two_pow_sub_one_pos_refine hnb).le

/-- Refined lower bound $y_{\min}' = y^\star - \gamma \Delta$ centering $y^\star$ on the grid. -/
noncomputable def refinedMin (beta wMin : ℝ) (nb : ℕ) (yMin yMax yStar : ℝ) : ℝ :=
  yStar - (centerGridIndex nb : ℝ) * refinedStep beta wMin nb yMin yMax
lemma refinedMin_def (beta wMin : ℝ) (nb : ℕ) (yMin yMax yStar : ℝ) :
    refinedMin beta wMin nb yMin yMax yStar =
      yStar - (centerGridIndex nb : ℝ) * refinedStep beta wMin nb yMin yMax := rfl
@[simp, grind =] lemma refinedMin_apply (beta wMin : ℝ) (nb : ℕ) (yMin yMax yStar : ℝ) :
    refinedMin beta wMin nb yMin yMax yStar =
      yStar - (centerGridIndex nb : ℝ) * refinedStep beta wMin nb yMin yMax := rfl

/-- Refined upper bound $y_{\max}' = y_{\min}' + (2^{n_b} - 1)\Delta$. -/
noncomputable def refinedMax (beta wMin : ℝ) (nb : ℕ) (yMin yMax yStar : ℝ) : ℝ :=
  refinedMin beta wMin nb yMin yMax yStar +
    ((2 : ℝ) ^ nb - 1) * refinedStep beta wMin nb yMin yMax
lemma refinedMax_def (beta wMin : ℝ) (nb : ℕ) (yMin yMax yStar : ℝ) :
    refinedMax beta wMin nb yMin yMax yStar =
      refinedMin beta wMin nb yMin yMax yStar +
        ((2 : ℝ) ^ nb - 1) * refinedStep beta wMin nb yMin yMax := rfl
@[simp, grind =] lemma refinedMax_apply (beta wMin : ℝ) (nb : ℕ) (yMin yMax yStar : ℝ) :
    refinedMax beta wMin nb yMin yMax yStar =
      refinedMin beta wMin nb yMin yMax yStar +
        ((2 : ℝ) ^ nb - 1) * refinedStep beta wMin nb yMin yMax := rfl

/-- For $1 \le n_b$, the refined interval width $y_{\max}' - y_{\min}'$ equals
`refinedWidth beta wMin (yMax - yMin)`. -/
theorem refinedMax_sub_refinedMin (beta wMin : ℝ) {nb : ℕ} (hnb : 1 ≤ nb)
    (yMin yMax yStar : ℝ) :
    refinedMax beta wMin nb yMin yMax yStar - refinedMin beta wMin nb yMin yMax yStar =
      refinedWidth beta wMin (yMax - yMin) := by
  rw [refinedMax_def, add_sub_cancel_left, refinedStep_def,
    mul_div_cancel₀ _ (two_pow_sub_one_pos_refine hnb).ne']

/-- For $1 \le n_b$ and $0 \le W_{\min}$, the refined bounds satisfy
`refinedMin ≤ refinedMax`. -/
theorem refinedMin_le_refinedMax (beta : ℝ) {wMin : ℝ} {nb : ℕ} (hnb : 1 ≤ nb) (hwMin : 0 ≤ wMin)
    (yMin yMax yStar : ℝ) :
    refinedMin beta wMin nb yMin yMax yStar ≤ refinedMax beta wMin nb yMin yMax yStar := by
  rw [← sub_nonneg, refinedMax_sub_refinedMin beta wMin hnb]
  exact refinedWidth_nonneg hwMin _

/-- For $1 \le n_b$, the fixed-point step of `[refinedMin, refinedMax]` equals `refinedStep`. -/
theorem fixedPointStep_refined_eq (beta wMin : ℝ) {nb : ℕ} (hnb : 1 ≤ nb)
    (yMin yMax yStar : ℝ) :
    fixedPointStep (refinedMin beta wMin nb yMin yMax yStar)
      (refinedMax beta wMin nb yMin yMax yStar) nb =
      refinedStep beta wMin nb yMin yMax := by
  rw [fixedPointStep_def, refinedMax_sub_refinedMin beta wMin hnb, refinedStep_def]

/-- For $1 \le n_b$, `refinedStep` equals $\max(\beta\,\Delta_{\mathrm{prev}},
W_{\min} / (2^{n_b} - 1))$. -/
theorem refinedStep_eq_max (beta wMin : ℝ) {nb : ℕ} (hnb : 1 ≤ nb) (yMin yMax : ℝ) :
    refinedStep beta wMin nb yMin yMax =
      max (beta * fixedPointStep yMin yMax nb) (wMin / ((2 : ℝ) ^ nb - 1)) := by
  have hD : 0 < (2 : ℝ) ^ nb - 1 := two_pow_sub_one_pos_refine hnb
  rw [refinedStep_def, refinedWidth_def, fixedPointStep_def, div_eq_mul_inv,
    max_mul_of_nonneg _ _ (inv_nonneg.mpr hD.le)]
  simp only [← div_eq_mul_inv, mul_div_assoc]

/-- Combined identification of `fixedPointStep` on the refined interval with
$\max(\beta\,\Delta_{\mathrm{prev}}, W_{\min} / (2^{n_b} - 1))$ for $1 \le n_b$. -/
theorem fixedPointStep_refined_eq_max (beta wMin : ℝ) {nb : ℕ} (hnb : 1 ≤ nb)
    (yMin yMax yStar : ℝ) :
    fixedPointStep (refinedMin beta wMin nb yMin yMax yStar)
      (refinedMax beta wMin nb yMin yMax yStar) nb =
      max (beta * fixedPointStep yMin yMax nb) (wMin / ((2 : ℝ) ^ nb - 1)) := by
  rw [fixedPointStep_refined_eq beta wMin hnb, refinedStep_eq_max beta wMin hnb]

/-- **Exact Representability Theorem**: for $1 \le n_b$ and $0 \le W_{\min}$, the center ancilla
`binaryAncillaOfNat nb (centerGridIndex nb)` decodes exactly to $y^\star$ on the refined
interval, and $y^\star \in [\mathrm{refinedMin}, \mathrm{refinedMax}]$. -/
theorem fixedPointDecode_refined_center (beta : ℝ) {wMin : ℝ} {nb : ℕ} (hnb : 1 ≤ nb)
    (hwMin : 0 ≤ wMin) (yMin yMax yStar : ℝ) :
    fixedPointDecode (refinedMin beta wMin nb yMin yMax yStar)
      (refinedMax beta wMin nb yMin yMax yStar) nb
      (Optimization.Qubo.binaryAncillaOfNat nb (centerGridIndex nb)) = yStar ∧
    yStar ∈ Set.Icc (refinedMin beta wMin nb yMin yMax yStar)
      (refinedMax beta wMin nb yMin yMax yStar) := by
  have hdec :
      fixedPointDecode (refinedMin beta wMin nb yMin yMax yStar)
        (refinedMax beta wMin nb yMin yMax yStar) nb
        (Optimization.Qubo.binaryAncillaOfNat nb (centerGridIndex nb)) = yStar := by
    rw [fixedPointDecode_binaryAncillaOfNat _ _ (centerGridIndex_lt_two_pow nb),
      fixedPointStep_refined_eq beta wMin hnb, refinedMin_def]
    ring
  have hmem := fixedPointDecode_mem_Icc hnb
    (refinedMin_le_refinedMax beta hnb hwMin yMin yMax yStar)
    (Optimization.Qubo.isBinaryVec_binaryAncillaOfNat nb (centerGridIndex nb))
  rw [hdec] at hmem
  exact ⟨hdec, hmem⟩

/-- When $W_{\min} \le \beta (y_{\max} - y_{\min})$, refinement scales the quantization step by
exact factor $\beta$. -/
theorem refinedStep_eq_beta_mul_of_le {beta wMin yMin yMax : ℝ} (nb : ℕ)
    (hw : wMin ≤ beta * (yMax - yMin)) :
    refinedStep beta wMin nb yMin yMax = beta * fixedPointStep yMin yMax nb := by
  rw [refinedStep_def, refinedWidth_def, max_eq_left hw, fixedPointStep_def, mul_div_assoc]

/-- Quantization error on `[refinedMin, refinedMax]` is bounded by half of `refinedStep`. -/
theorem exists_isBinaryVec_abs_sub_fixedPointDecode_refined_le (beta : ℝ) {wMin : ℝ} {nb : ℕ}
    (hnb : 1 ≤ nb) (yMin yMax yStar y : ℝ)
    (hy : y ∈ Set.Icc (refinedMin beta wMin nb yMin yMax yStar)
      (refinedMax beta wMin nb yMin yMax yStar)) :
    ∃ z : Fin nb → ℝ, UnitCommitment.IsBinaryVec z ∧
      |y - fixedPointDecode (refinedMin beta wMin nb yMin yMax yStar)
        (refinedMax beta wMin nb yMin yMax yStar) nb z| ≤
        refinedStep beta wMin nb yMin yMax / 2 := by
  simpa only [fixedPointStep_refined_eq beta wMin hnb] using
    exists_isBinaryVec_abs_sub_fixedPointDecode_le hnb hy

end ScalarRefinement

/-! ### 2. Iterated refinement contraction -/

section IteratedContraction

/-- Iterated refined width $W_k$ after $k$ applications of $w \mapsto \max(\beta w, W_{\min})$
starting from $w_0$. -/
def iterRefinedWidth (beta wMin w0 : ℝ) (k : ℕ) : ℝ :=
  Nat.rec w0 (fun _ w ↦ refinedWidth beta wMin w) k
lemma iterRefinedWidth_def (beta wMin w0 : ℝ) (k : ℕ) :
    iterRefinedWidth beta wMin w0 k = Nat.rec w0 (fun _ w ↦ refinedWidth beta wMin w) k := rfl
@[simp, grind =] lemma iterRefinedWidth_zero (beta wMin w0 : ℝ) :
    iterRefinedWidth beta wMin w0 0 = w0 := rfl
@[simp, grind =] lemma iterRefinedWidth_succ (beta wMin w0 : ℝ) (k : ℕ) :
    iterRefinedWidth beta wMin w0 (k + 1) =
      refinedWidth beta wMin (iterRefinedWidth beta wMin w0 k) := rfl

/-- Closed-form expression $W_k = \max(\beta^k w_0, W_{\min})$ when $\beta \in [0, 1]$ and
$W_{\min} \le w_0$. -/
theorem iterRefinedWidth_eq_max {beta wMin w0 : ℝ} (hbeta0 : 0 ≤ beta) (hbeta1 : beta ≤ 1)
    (hw : wMin ≤ w0) (k : ℕ) :
    iterRefinedWidth beta wMin w0 k = max (beta ^ k * w0) wMin := by
  induction k with
  | zero => simp [max_eq_left hw]
  | succ k ih =>
    rw [iterRefinedWidth_succ, ih, refinedWidth_def, mul_max_of_nonneg _ _ hbeta0,
      show beta * (beta ^ k * w0) = beta ^ (k + 1) * w0 by rw [pow_succ', mul_assoc]]
    rcases le_total 0 wMin with hwMin0 | hwMin0
    · rw [max_assoc, max_eq_right (mul_le_of_le_one_left hwMin0 hbeta1)]
    · have hle : beta * wMin ≤ beta ^ (k + 1) * w0 := by
        calc
          beta * wMin = 1 * (beta * wMin) := (one_mul _).symm
          _ ≤ beta ^ k * (beta * wMin) :=
            mul_le_mul_of_nonpos_right (pow_le_one₀ hbeta0 hbeta1)
              (mul_nonpos_of_nonneg_of_nonpos hbeta0 hwMin0)
          _ = beta ^ (k + 1) * wMin := by rw [← mul_assoc, pow_succ]
          _ ≤ beta ^ (k + 1) * w0 := mul_le_mul_of_nonneg_left hw (pow_nonneg hbeta0 _)
      rw [max_eq_left hle]

/-- Universal upper bound $W_k \le \max(\beta^k \max(w_0, 0), W_{\min})$ for $\beta \in [0, 1]$
and arbitrary $w_0, W_{\min} \in \mathbb{R}$. -/
theorem iterRefinedWidth_le_max {beta wMin w0 : ℝ} (hbeta0 : 0 ≤ beta) (hbeta1 : beta ≤ 1)
    (k : ℕ) :
    iterRefinedWidth beta wMin w0 k ≤ max (beta ^ k * max w0 0) wMin := by
  induction k with
  | zero =>
    rw [iterRefinedWidth_zero, pow_zero, one_mul]
    exact le_trans (le_max_left w0 0) (le_max_left _ _)
  | succ k ih =>
    rw [iterRefinedWidth_succ, refinedWidth_def]
    refine max_le ?_ (le_max_right _ _)
    have hmul : beta * iterRefinedWidth beta wMin w0 k ≤
        max (beta ^ (k + 1) * max w0 0) (beta * wMin) := by
      calc
        beta * iterRefinedWidth beta wMin w0 k
            ≤ beta * max (beta ^ k * max w0 0) wMin := mul_le_mul_of_nonneg_left ih hbeta0
        _ = max (beta * (beta ^ k * max w0 0)) (beta * wMin) :=
          mul_max_of_nonneg _ _ hbeta0
        _ = max (beta ^ (k + 1) * max w0 0) (beta * wMin) := by rw [pow_succ', mul_assoc]
    refine le_trans hmul (max_le (le_max_left _ _) ?_)
    rcases le_total 0 wMin with hwMin0 | hwMin0
    · exact le_trans (mul_le_of_le_one_left hwMin0 hbeta1) (le_max_right _ _)
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hbeta0 hwMin0)
        (le_trans (mul_nonneg (pow_nonneg hbeta0 _) (le_max_right w0 0)) (le_max_left _ _))

/-- Monotonicity (non-increasing property) of `iterRefinedWidth` when $\beta \in [0, 1]$ and
$0 \le W_{\min} \le w_0$. -/
theorem iterRefinedWidth_antitone {beta wMin w0 : ℝ} (hbeta0 : 0 ≤ beta) (hbeta1 : beta ≤ 1)
    (hwMin : 0 ≤ wMin) (hw : wMin ≤ w0) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    iterRefinedWidth beta wMin w0 k₂ ≤ iterRefinedWidth beta wMin w0 k₁ := by
  rw [iterRefinedWidth_eq_max hbeta0 hbeta1 hw k₂, iterRefinedWidth_eq_max hbeta0 hbeta1 hw k₁]
  refine max_le_max_right wMin ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hbeta0 hbeta1 hk) (hwMin.trans hw)

/-- Quantization step size $\Delta_k = W_k / (2^{n_b} - 1)$ at refinement iteration $k$. -/
noncomputable def iterRefinedStep (beta wMin w0 : ℝ) (nb k : ℕ) : ℝ :=
  iterRefinedWidth beta wMin w0 k / ((2 : ℝ) ^ nb - 1)
lemma iterRefinedStep_def (beta wMin w0 : ℝ) (nb k : ℕ) :
    iterRefinedStep beta wMin w0 nb k = iterRefinedWidth beta wMin w0 k / ((2 : ℝ) ^ nb - 1) :=
  rfl
@[simp, grind =] lemma iterRefinedStep_apply (beta wMin w0 : ℝ) (nb k : ℕ) :
    iterRefinedStep beta wMin w0 nb k = iterRefinedWidth beta wMin w0 k / ((2 : ℝ) ^ nb - 1) :=
  rfl

/-- At iteration $k = 1$, `iterRefinedStep` on initial width $y_{\max} - y_{\min}$ recovers
`refinedStep`. -/
theorem iterRefinedStep_one (beta wMin : ℝ) (nb : ℕ) (yMin yMax : ℝ) :
    iterRefinedStep beta wMin (yMax - yMin) nb 1 = refinedStep beta wMin nb yMin yMax := rfl

/-- **Iterated Refinement Contraction Theorem**: for $\beta \in (0, 1)$, $1 \le n_b$, and any
tolerance $\varepsilon > 0$ with $W_{\min} / (2^{n_b} - 1) \le \varepsilon$, there exists an
iteration index $k$ at which `iterRefinedStep beta wMin w0 nb k ≤ eps`. -/
theorem exists_iterRefinedStep_le {beta wMin w0 eps : ℝ} {nb : ℕ}
    (hbeta0 : 0 < beta) (hbeta1 : beta < 1) (hnb : 1 ≤ nb)
    (hwMin : wMin / ((2 : ℝ) ^ nb - 1) ≤ eps) (heps : 0 < eps) :
    ∃ k : ℕ, iterRefinedStep beta wMin w0 nb k ≤ eps := by
  have hD : 0 < (2 : ℝ) ^ nb - 1 := two_pow_sub_one_pos_refine hnb
  have hM : 0 < max w0 1 := lt_of_lt_of_le zero_lt_one (le_max_right w0 1)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos (mul_pos heps hD) hM) hbeta1
  refine ⟨k, ?_⟩
  rw [iterRefinedStep_def, div_le_iff₀ hD]
  refine le_trans (iterRefinedWidth_le_max hbeta0.le hbeta1.le k) (max_le ?_ ?_)
  · have h1 : beta ^ k * max w0 0 ≤ beta ^ k * max w0 1 :=
      mul_le_mul_of_nonneg_left (max_le_max_left w0 zero_le_one) (pow_nonneg hbeta0.le k)
    have h2 : beta ^ k * max w0 1 < eps * ((2 : ℝ) ^ nb - 1) := (lt_div_iff₀ hM).mp hk
    exact le_trans h1 h2.le
  · exact (div_le_iff₀ hD).mp hwMin

/-- Single interval refinement update `(yMin, yMax) ↦ (refinedMin ..., refinedMax ...)`. -/
noncomputable def refineInterval (beta wMin : ℝ) (nb : ℕ) (bounds : ℝ × ℝ) (yStar : ℝ) :
    ℝ × ℝ :=
  (refinedMin beta wMin nb bounds.1 bounds.2 yStar,
   refinedMax beta wMin nb bounds.1 bounds.2 yStar)
lemma refineInterval_def (beta wMin : ℝ) (nb : ℕ) (bounds : ℝ × ℝ) (yStar : ℝ) :
    refineInterval beta wMin nb bounds yStar =
      (refinedMin beta wMin nb bounds.1 bounds.2 yStar,
       refinedMax beta wMin nb bounds.1 bounds.2 yStar) := rfl
@[simp, grind =] lemma refineInterval_fst (beta wMin : ℝ) (nb : ℕ) (bounds : ℝ × ℝ)
    (yStar : ℝ) :
    (refineInterval beta wMin nb bounds yStar).1 =
      refinedMin beta wMin nb bounds.1 bounds.2 yStar := rfl
@[simp, grind =] lemma refineInterval_snd (beta wMin : ℝ) (nb : ℕ) (bounds : ℝ × ℝ)
    (yStar : ℝ) :
    (refineInterval beta wMin nb bounds yStar).2 =
      refinedMax beta wMin nb bounds.1 bounds.2 yStar := rfl

/-- Iterated interval refinement trajectory driven by a sequence of decoded centers
`centers : ℕ → ℝ`. -/
noncomputable def iterRefinedInterval (beta wMin : ℝ) (nb : ℕ) (bounds0 : ℝ × ℝ)
    (centers : ℕ → ℝ) (k : ℕ) : ℝ × ℝ :=
  Nat.rec bounds0 (fun n b ↦ refineInterval beta wMin nb b (centers n)) k
lemma iterRefinedInterval_def (beta wMin : ℝ) (nb : ℕ) (bounds0 : ℝ × ℝ)
    (centers : ℕ → ℝ) (k : ℕ) :
    iterRefinedInterval beta wMin nb bounds0 centers k =
      Nat.rec bounds0 (fun n b ↦ refineInterval beta wMin nb b (centers n)) k := rfl
@[simp, grind =] lemma iterRefinedInterval_zero (beta wMin : ℝ) (nb : ℕ) (bounds0 : ℝ × ℝ)
    (centers : ℕ → ℝ) :
    iterRefinedInterval beta wMin nb bounds0 centers 0 = bounds0 := rfl
@[simp, grind =] lemma iterRefinedInterval_succ (beta wMin : ℝ) (nb : ℕ) (bounds0 : ℝ × ℝ)
    (centers : ℕ → ℝ) (k : ℕ) :
    iterRefinedInterval beta wMin nb bounds0 centers (k + 1) =
      refineInterval beta wMin nb (iterRefinedInterval beta wMin nb bounds0 centers k)
        (centers k) := rfl

/-- For $1 \le n_b$, the width of the $k$-th iterated refined interval equals
`iterRefinedWidth beta wMin (bounds0.2 - bounds0.1) k`. -/
theorem iterRefinedInterval_width (beta wMin : ℝ) {nb : ℕ} (hnb : 1 ≤ nb) (bounds0 : ℝ × ℝ)
    (centers : ℕ → ℝ) (k : ℕ) :
    (iterRefinedInterval beta wMin nb bounds0 centers k).2 -
      (iterRefinedInterval beta wMin nb bounds0 centers k).1 =
      iterRefinedWidth beta wMin (bounds0.2 - bounds0.1) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterRefinedInterval_succ, refineInterval_snd, refineInterval_fst,
      refinedMax_sub_refinedMin beta wMin hnb, ih, iterRefinedWidth_succ]

/-- For $1 \le n_b$, the fixed-point step size on the $k$-th iterated refined interval equals
`iterRefinedStep beta wMin (bounds0.2 - bounds0.1) nb k`. -/
theorem fixedPointStep_iterRefinedInterval (beta wMin : ℝ) {nb : ℕ} (hnb : 1 ≤ nb)
    (bounds0 : ℝ × ℝ) (centers : ℕ → ℝ) (k : ℕ) :
    fixedPointStep (iterRefinedInterval beta wMin nb bounds0 centers k).1
      (iterRefinedInterval beta wMin nb bounds0 centers k).2 nb =
      iterRefinedStep beta wMin (bounds0.2 - bounds0.1) nb k := by
  rw [fixedPointStep_def, iterRefinedInterval_width beta wMin hnb, iterRefinedStep_def]

/-- For $1 \le n_b$ and $0 \le W_{\min}$, the center `centers k` is exactly representable in the
$(k + 1)$-th iterated refined interval. -/
theorem fixedPointDecode_iterRefinedInterval_succ (beta : ℝ) {wMin : ℝ} {nb : ℕ} (hnb : 1 ≤ nb)
    (hwMin : 0 ≤ wMin) (bounds0 : ℝ × ℝ) (centers : ℕ → ℝ) (k : ℕ) :
    fixedPointDecode (iterRefinedInterval beta wMin nb bounds0 centers (k + 1)).1
      (iterRefinedInterval beta wMin nb bounds0 centers (k + 1)).2 nb
      (Optimization.Qubo.binaryAncillaOfNat nb (centerGridIndex nb)) = centers k ∧
    centers k ∈ Set.Icc (iterRefinedInterval beta wMin nb bounds0 centers (k + 1)).1
      (iterRefinedInterval beta wMin nb bounds0 centers (k + 1)).2 := by
  rw [iterRefinedInterval_succ, refineInterval_fst, refineInterval_snd]
  exact fixedPointDecode_refined_center beta hnb hwMin _ _ (centers k)

end IteratedContraction

/-! ### 3. Vector refinement and clipped physical bounds -/

section VectorAndClippedRefinement

/-- Binary vector `(i, k) ↦ binaryAncillaOfNat nb (centerGridIndex nb) k` placing every
coordinate at the grid center index $\gamma$. -/
def centerBinaryVec (m nb : ℕ) : Fin m × Fin nb → ℝ :=
  fun p ↦ Optimization.Qubo.binaryAncillaOfNat nb (centerGridIndex nb) p.2
lemma centerBinaryVec_def (m nb : ℕ) :
    centerBinaryVec m nb =
      fun p ↦ Optimization.Qubo.binaryAncillaOfNat nb (centerGridIndex nb) p.2 := rfl
@[simp, grind =] lemma centerBinaryVec_apply (m nb : ℕ) (p : Fin m × Fin nb) :
    centerBinaryVec m nb p = Optimization.Qubo.binaryAncillaOfNat nb (centerGridIndex nb) p.2 :=
  rfl

/-- `centerBinaryVec m nb` is a binary vector in $\{0, 1\}^{m \times n_b}$. -/
theorem isBinaryVec_centerBinaryVec (m nb : ℕ) :
    UnitCommitment.IsBinaryVec (centerBinaryVec m nb) :=
  (UnitCommitment.isBinaryVec_iff _).mpr fun p ↦
    (UnitCommitment.isBinaryVec_iff _).mp
      (Optimization.Qubo.isBinaryVec_binaryAncillaOfNat nb (centerGridIndex nb)) p.2

/-- Coordinatewise refined lower bounds on `Fin m → ℝ`. -/
noncomputable def vecRefinedMin {m : ℕ} (beta : ℝ) (wMin : Fin m → ℝ) (nb : ℕ)
    (yMin yMax yStar : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ refinedMin beta (wMin i) nb (yMin i) (yMax i) (yStar i)
lemma vecRefinedMin_def {m : ℕ} (beta : ℝ) (wMin : Fin m → ℝ) (nb : ℕ)
    (yMin yMax yStar : Fin m → ℝ) :
    vecRefinedMin beta wMin nb yMin yMax yStar =
      fun i ↦ refinedMin beta (wMin i) nb (yMin i) (yMax i) (yStar i) := rfl
@[simp, grind =] lemma vecRefinedMin_apply {m : ℕ} (beta : ℝ) (wMin : Fin m → ℝ) (nb : ℕ)
    (yMin yMax yStar : Fin m → ℝ) (i : Fin m) :
    vecRefinedMin beta wMin nb yMin yMax yStar i =
      refinedMin beta (wMin i) nb (yMin i) (yMax i) (yStar i) := rfl

/-- Coordinatewise refined upper bounds on `Fin m → ℝ`. -/
noncomputable def vecRefinedMax {m : ℕ} (beta : ℝ) (wMin : Fin m → ℝ) (nb : ℕ)
    (yMin yMax yStar : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ refinedMax beta (wMin i) nb (yMin i) (yMax i) (yStar i)
lemma vecRefinedMax_def {m : ℕ} (beta : ℝ) (wMin : Fin m → ℝ) (nb : ℕ)
    (yMin yMax yStar : Fin m → ℝ) :
    vecRefinedMax beta wMin nb yMin yMax yStar =
      fun i ↦ refinedMax beta (wMin i) nb (yMin i) (yMax i) (yStar i) := rfl
@[simp, grind =] lemma vecRefinedMax_apply {m : ℕ} (beta : ℝ) (wMin : Fin m → ℝ) (nb : ℕ)
    (yMin yMax yStar : Fin m → ℝ) (i : Fin m) :
    vecRefinedMax beta wMin nb yMin yMax yStar i =
      refinedMax beta (wMin i) nb (yMin i) (yMax i) (yStar i) := rfl

/-- For $1 \le n_b$ and $0 \le W_{i, \min}$, `vecRefinedMin ≤ vecRefinedMax` holds
coordinatewise. -/
theorem vecRefinedMin_le_vecRefinedMax {m nb : ℕ} (beta : ℝ) {wMin : Fin m → ℝ}
    (hnb : 1 ≤ nb) (hwMin : ∀ i, 0 ≤ wMin i) (yMin yMax yStar : Fin m → ℝ) (i : Fin m) :
    vecRefinedMin beta wMin nb yMin yMax yStar i ≤
      vecRefinedMax beta wMin nb yMin yMax yStar i :=
  refinedMin_le_refinedMax beta hnb (hwMin i) (yMin i) (yMax i) (yStar i)

/-- **Vector Exact Representability Theorem**: for $1 \le n_b$ and $0 \le W_{i, \min}$,
`centerBinaryVec m nb` decodes under `vecFixedPointDecode` on `[vecRefinedMin, vecRefinedMax]`
exactly to `yStar`, and every coordinate `yStar i` lies in its refined interval. -/
theorem vecFixedPointDecode_refined_center {m nb : ℕ} (beta : ℝ) {wMin : Fin m → ℝ}
    (hnb : 1 ≤ nb) (hwMin : ∀ i, 0 ≤ wMin i) (yMin yMax yStar : Fin m → ℝ) :
    vecFixedPointDecode (vecRefinedMin beta wMin nb yMin yMax yStar)
      (vecRefinedMax beta wMin nb yMin yMax yStar) nb (centerBinaryVec m nb) = yStar ∧
    ∀ i : Fin m, yStar i ∈ Set.Icc (vecRefinedMin beta wMin nb yMin yMax yStar i)
      (vecRefinedMax beta wMin nb yMin yMax yStar i) := by
  refine ⟨funext fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [vecFixedPointDecode_eq_fixedPointDecode, vecRefinedMin_apply, vecRefinedMax_apply]
    exact (fixedPointDecode_refined_center beta hnb (hwMin i)
      (yMin i) (yMax i) (yStar i)).1
  · exact (fixedPointDecode_refined_center beta hnb (hwMin i)
      (yMin i) (yMax i) (yStar i)).2

/-- Uniform multi-variable contraction: for $\beta \in (0, 1)$, $1 \le n_b$, and per-coordinate
minimum steps $W_{i, \min} / (2^{n_b} - 1) \le \varepsilon$ with $\varepsilon > 0$, there exists
a single iteration count $k$ where every coordinate step size is at most $\varepsilon$. -/
theorem exists_iterRefinedStep_uniform_le {m nb : ℕ} {beta eps : ℝ} {wMin yMin yMax : Fin m → ℝ}
    (hbeta0 : 0 < beta) (hbeta1 : beta < 1) (hnb : 1 ≤ nb)
    (hwMin : ∀ i, wMin i / ((2 : ℝ) ^ nb - 1) ≤ eps) (heps : 0 < eps) :
    ∃ k : ℕ, ∀ i : Fin m, iterRefinedStep beta (wMin i) (yMax i - yMin i) nb k ≤ eps := by
  have hD : 0 < (2 : ℝ) ^ nb - 1 := two_pow_sub_one_pos_refine hnb
  let wMax : ℝ := ∑ i : Fin m, max (yMax i - yMin i) 0
  obtain ⟨k, hk⟩ := exists_iterRefinedStep_le (wMin := 0) (w0 := wMax) (eps := eps)
    hbeta0 hbeta1 hnb (by simpa using heps.le) heps
  have hk_pow : beta ^ k * max wMax 0 / ((2 : ℝ) ^ nb - 1) ≤ eps := by
    have heq : iterRefinedWidth beta 0 wMax k = beta ^ k * max wMax 0 := by
      have hwMax0 : 0 ≤ wMax := Finset.sum_nonneg fun i _ ↦ le_max_right _ _
      rw [iterRefinedWidth_eq_max hbeta0.le hbeta1.le hwMax0, max_eq_left hwMax0,
        max_eq_left (mul_nonneg (pow_nonneg hbeta0.le k) hwMax0)]
    rwa [iterRefinedStep_def, heq] at hk
  refine ⟨k, fun i ↦ ?_⟩
  rw [iterRefinedStep_def, div_le_iff₀ hD]
  have hi_le : max (yMax i - yMin i) 0 ≤ wMax :=
    Finset.single_le_sum (f := fun j : Fin m ↦ max (yMax j - yMin j) 0)
      (fun j _ ↦ le_max_right _ _) (Finset.mem_univ i)
  have hmax_le : max (yMax i - yMin i) 0 ≤ max wMax 0 := le_trans hi_le (le_max_left _ _)
  have hstep_i := iterRefinedWidth_le_max (wMin := wMin i) (w0 := yMax i - yMin i)
    hbeta0.le hbeta1.le k
  refine le_trans hstep_i (max_le ?_ ((div_le_iff₀ hD).mp (hwMin i)))
  exact le_trans (mul_le_mul_of_nonneg_left hmax_le (pow_nonneg hbeta0.le k))
    ((div_le_iff₀ hD).mp hk_pow)

/-- Under `lInfNorm`, any vector `y` inside a refined box with per-coordinate step size bounded
by `eps` is approximated within `eps / 2` by a binary-encoded vector. -/
theorem exists_isBinaryVec_lInfNorm_sub_vecFixedPointDecode_le {m nb : ℕ} {eps : ℝ}
    {a b y : Fin m → ℝ} (hnb : 1 ≤ nb) (heps : 0 ≤ eps)
    (hy : ∀ i, y i ∈ Set.Icc (a i) (b i)) (hstep : ∀ i, fixedPointStep (a i) (b i) nb ≤ eps) :
    ∃ z : Fin m × Fin nb → ℝ, UnitCommitment.IsBinaryVec z ∧
      lInfNorm (y - vecFixedPointDecode a b nb z) ≤ eps / 2 := by
  obtain ⟨z, hz, herr⟩ := exists_isBinaryVec_abs_sub_vecFixedPointDecode_le hnb hy
  refine ⟨z, hz, (lInfNorm_le_iff (div_nonneg heps (by norm_num))).mpr fun i ↦ ?_⟩
  rw [Pi.sub_apply]
  exact le_trans (herr i) (div_le_div_of_nonneg_right (hstep i) (by norm_num))

/-- Slides `[yMin, yMax]` of width `W = yMax - yMin` to fit inside physical bounds `[L, U]` via
`yMin'' = min (max yMin L) (U - W)` and `yMax'' = yMin'' + W`. -/
def clippedBounds (L U yMin yMax : ℝ) : ℝ × ℝ :=
  let w := yMax - yMin
  let yMin' := min (max yMin L) (U - w)
  (yMin', yMin' + w)
lemma clippedBounds_def (L U yMin yMax : ℝ) :
    clippedBounds L U yMin yMax =
      (min (max yMin L) (U - (yMax - yMin)),
       min (max yMin L) (U - (yMax - yMin)) + (yMax - yMin)) := rfl
@[simp, grind =] lemma clippedBounds_fst (L U yMin yMax : ℝ) :
    (clippedBounds L U yMin yMax).1 = min (max yMin L) (U - (yMax - yMin)) := rfl
@[simp, grind =] lemma clippedBounds_snd (L U yMin yMax : ℝ) :
    (clippedBounds L U yMin yMax).2 = min (max yMin L) (U - (yMax - yMin)) + (yMax - yMin) :=
  rfl

/-- `clippedBounds` preserves interval width `yMax - yMin`. -/
theorem clippedBounds_sub (L U yMin yMax : ℝ) :
    (clippedBounds L U yMin yMax).2 - (clippedBounds L U yMin yMax).1 = yMax - yMin := by
  rw [clippedBounds_snd, clippedBounds_fst, add_sub_cancel_left]

/-- When `yMin ≤ yMax`, the clipped bounds satisfy `(clippedBounds ...).1 ≤
(clippedBounds ...).2`. -/
theorem clippedBounds_fst_le_snd (L U : ℝ) {yMin yMax : ℝ} (hy : yMin ≤ yMax) :
    (clippedBounds L U yMin yMax).1 ≤ (clippedBounds L U yMin yMax).2 := by
  rw [clippedBounds_fst, clippedBounds_snd]
  linarith

/-- When `yMax - yMin ≤ U - L`, the clipped interval lies inside `[L, U]`. -/
theorem clippedBounds_subset_Icc {L U yMin yMax : ℝ} (hW : yMax - yMin ≤ U - L) :
    Set.Icc (clippedBounds L U yMin yMax).1 (clippedBounds L U yMin yMax).2 ⊆ Set.Icc L U := by
  refine Set.Icc_subset_Icc ?_ ?_
  · rw [clippedBounds_fst]
    exact le_min (le_max_right _ _) (by linarith)
  · rw [clippedBounds_snd]
    linarith [min_le_right (max yMin L) (U - (yMax - yMin))]

/-- If `yStar ∈ [L, U]` and `yStar ∈ [yMin, yMax]`, then `yStar` remains inside the clipped
interval `clippedBounds L U yMin yMax`. -/
theorem mem_Icc_clippedBounds {L U yMin yMax yStar : ℝ}
    (hLU : yStar ∈ Set.Icc L U) (hy : yStar ∈ Set.Icc yMin yMax) :
    yStar ∈ Set.Icc (clippedBounds L U yMin yMax).1 (clippedBounds L U yMin yMax).2 := by
  rw [clippedBounds_fst, clippedBounds_snd]
  refine ⟨le_trans (min_le_left _ _) (max_le hy.1 hLU.1), ?_⟩
  rw [min_add]
  refine le_min ?_ (by linarith [hLU.2])
  linarith [le_max_left yMin L, hy.2]

/-- Clipped refined interval properties: when `1 ≤ nb`, `0 ≤ wMin`,
`refinedWidth beta wMin (yMax - yMin) ≤ U - L`, and `yStar ∈ [L, U]`, clipping `[refinedMin,
refinedMax]` into `[L, U]` preserves nonemptiness, containment in `[L, U]`, containment of
`yStar`, exact width `refinedWidth beta wMin (yMax - yMin)`, and step size `refinedStep`. -/
theorem clippedBounds_refined_props {beta wMin L U yMin yMax yStar : ℝ} {nb : ℕ}
    (hnb : 1 ≤ nb) (hwMin : 0 ≤ wMin)
    (hW : refinedWidth beta wMin (yMax - yMin) ≤ U - L) (hLU : yStar ∈ Set.Icc L U) :
    let b := clippedBounds L U (refinedMin beta wMin nb yMin yMax yStar)
      (refinedMax beta wMin nb yMin yMax yStar)
    b.1 ≤ b.2 ∧ Set.Icc b.1 b.2 ⊆ Set.Icc L U ∧ yStar ∈ Set.Icc b.1 b.2 ∧
      b.2 - b.1 = refinedWidth beta wMin (yMax - yMin) ∧
      fixedPointStep b.1 b.2 nb = refinedStep beta wMin nb yMin yMax := by
  have hle := refinedMin_le_refinedMax beta hnb hwMin yMin yMax yStar
  have hsub : refinedMax beta wMin nb yMin yMax yStar -
      refinedMin beta wMin nb yMin yMax yStar = refinedWidth beta wMin (yMax - yMin) :=
    refinedMax_sub_refinedMin beta wMin hnb yMin yMax yStar
  have hyStar := (fixedPointDecode_refined_center beta hnb hwMin yMin yMax yStar).2
  refine ⟨clippedBounds_fst_le_snd L U hle, clippedBounds_subset_Icc (hsub ▸ hW),
    mem_Icc_clippedBounds hLU hyStar, ?_, ?_⟩
  · rw [clippedBounds_sub, hsub]
  · rw [fixedPointStep_def, clippedBounds_sub, hsub, refinedStep_def]

/-- When left-clipping shifts the interval lower bound to `L` (`yMin ≤ L` and `yMax - yMin ≤
U - L`), `yStar` is exact-grid representable on `clippedBounds L U yMin yMax` at fixed step
`fixedPointStep yMin yMax nb` if and only if `yStar - L = fixedPointStep yMin yMax nb * k`
for some `k < 2^nb`. -/
theorem exists_isBinaryVec_fixedPointDecode_clipped_left_iff {L U yMin yMax yStar : ℝ} {nb : ℕ}
    (hyMin : yMin ≤ L) (hW : yMax - yMin ≤ U - L) :
    let b := clippedBounds L U yMin yMax
    (∃ z : Fin nb → ℝ, UnitCommitment.IsBinaryVec z ∧ fixedPointDecode b.1 b.2 nb z = yStar) ↔
      ∃ k : ℕ, k < 2 ^ nb ∧ yStar - L = fixedPointStep yMin yMax nb * (k : ℝ) := by
  have hb1 : (clippedBounds L U yMin yMax).1 = L := by
    rw [clippedBounds_fst, max_eq_right hyMin, min_eq_left (by linarith)]
  have hstep : fixedPointStep (clippedBounds L U yMin yMax).1
      (clippedBounds L U yMin yMax).2 nb = fixedPointStep yMin yMax nb := by
    rw [fixedPointStep_def, clippedBounds_sub, fixedPointStep_def]
  constructor
  · rintro ⟨z, hz, hdec⟩
    obtain ⟨k, hk, hkval⟩ := exists_lt_two_pow_binaryAncillaVal_eq hz
    refine ⟨k, hk, ?_⟩
    have hdec' : L + fixedPointStep yMin yMax nb * (k : ℝ) = yStar := by
      rw [← hdec, fixedPointDecode_def, hstep, hb1, hkval]
    linarith
  · rintro ⟨k, hk, heq⟩
    obtain ⟨z, hz, hdec⟩ := exists_isBinaryVec_fixedPointDecode_eq
      (clippedBounds L U yMin yMax).1 (clippedBounds L U yMin yMax).2 hk
    refine ⟨z, hz, ?_⟩
    have hdec' : fixedPointDecode (clippedBounds L U yMin yMax).1
        (clippedBounds L U yMin yMax).2 nb z =
        L + fixedPointStep yMin yMax nb * (k : ℝ) := by
      rw [hdec, hstep, hb1]
    linarith

/-- **Clipping Exact-Representability Counterexample**: when `L = 0`, `U = 4`, `nb = 2`,
`beta = 1/2`, `wMin = 1`, `yMin = 0`, `yMax = 4`, and `yStar = 1/2`, refinement gives
`[-1/6, 11/6]`, sliding into `[L, U]` shifts `y''_min = 0` (`y''_max = 2`, step `Δ = 2/3`),
and `yStar = 1/2` is contained in `[0, 2]` yet fails to be represented by any 2-bit binary
vector at fixed step `2/3`; moreover, for tight bounds `[0, 2]`, no integer index `γ` satisfies
`0 ≤ yStar - γ * (2/3)` and `yStar - γ * (2/3) + 2 ≤ 2`. -/
theorem clippedBounds_exact_representability_counterexample :
    let L : ℝ := 0
    let U : ℝ := 4
    let nb : ℕ := 2
    let beta : ℝ := 1 / 2
    let wMin : ℝ := 1
    let yMin : ℝ := 0
    let yMax : ℝ := 4
    let yStar : ℝ := 1 / 2
    let b := clippedBounds L U (refinedMin beta wMin nb yMin yMax yStar)
      (refinedMax beta wMin nb yMin yMax yStar)
    yStar ∈ Set.Icc L U ∧ yStar ∈ Set.Icc yMin yMax ∧
      refinedWidth beta wMin (yMax - yMin) ≤ U - L ∧
      refinedMin beta wMin nb yMin yMax yStar < L ∧
      b = (0, 2) ∧ yStar ∈ Set.Icc b.1 b.2 ∧
      (∀ z : Fin nb → ℝ, UnitCommitment.IsBinaryVec z → fixedPointDecode b.1 b.2 nb z ≠ yStar) ∧
      (∀ gamma : ℕ, ¬ (0 ≤ yStar - (gamma : ℝ) * (2 / 3) ∧
        yStar - (gamma : ℝ) * (2 / 3) + ((2 : ℝ) ^ nb - 1) * (2 / 3) ≤ 2)) := by
  intro L U nb beta wMin yMin yMax yStar b
  have hmin_eq : refinedMin beta wMin nb yMin yMax yStar = -(1 / 6 : ℝ) := by
    norm_num [refinedMin_def, refinedStep_def, refinedWidth_def, centerGridIndex_def,
      beta, wMin, nb, yMin, yMax, yStar]
  have hmax_eq : refinedMax beta wMin nb yMin yMax yStar = (11 / 6 : ℝ) := by
    rw [refinedMax_def, hmin_eq]
    norm_num [refinedStep_def, refinedWidth_def, beta, wMin, nb, yMin, yMax]
  have hb_eq : b = (0, 2) := by
    change clippedBounds L U (refinedMin beta wMin nb yMin yMax yStar)
      (refinedMax beta wMin nb yMin yMax yStar) = (0, 2)
    rw [hmin_eq, hmax_eq, clippedBounds_def]
    ext <;> norm_num [L, U]
  refine ⟨⟨by norm_num [L, yStar], by norm_num [U, yStar]⟩,
    ⟨by norm_num [yMin, yStar], by norm_num [yMax, yStar]⟩,
    by norm_num [refinedWidth_def, beta, wMin, yMin, yMax, L, U],
    by rw [hmin_eq]; norm_num [L], hb_eq, ?_, ?_, ?_⟩
  · rw [hb_eq]; exact ⟨by norm_num [yStar], by norm_num [yStar]⟩
  · intro z hz
    rw [hb_eq]
    obtain ⟨k, hk, hkval⟩ := exists_lt_two_pow_binaryAncillaVal_eq hz
    rw [fixedPointDecode_def, fixedPointStep_def, hkval]
    have hstep : ((2 : ℝ) - 0) / ((2 : ℝ) ^ nb - 1) = 2 / 3 := by norm_num [nb]
    rw [hstep]
    have hk_lt : k < 4 := by simpa [nb] using hk
    interval_cases k <;> norm_num [yStar]
  · intro gamma ⟨h1, h2⟩
    norm_num [nb] at h2
    have hle : (4 : ℝ) * (gamma : ℝ) ≤ 3 := by dsimp [yStar] at h1; linarith
    have hge : (3 : ℝ) ≤ 4 * (gamma : ℝ) := by linarith
    have hleN : 4 * gamma ≤ 3 := by exact_mod_cast hle
    have hgeN : 3 ≤ 4 * gamma := by exact_mod_cast hge
    omega

end VectorAndClippedRefinement

end Papers.arxiv_2609_00861
