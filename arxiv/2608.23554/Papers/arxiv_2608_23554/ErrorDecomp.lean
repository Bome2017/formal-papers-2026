module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Dmitriev, Zhihan Huang, Yuting Wei,
   "Provably adaptive sampling with uniform and remasking discrete diffusion models",
   arXiv:2608.23554 (v1), https://arxiv.org/abs/2608.23554. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_23554.Sampler
public import PaperLib.InformationTheory.Divergence.Bregman.Scalar
public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Auxiliary Score, Conditional Expectation Identity, and Pythagorean Rate Decomposition

This module formalizes the Bayes-optimal auxiliary score, conditional
expectation characterization, step approximation and discretization
error functionals, and exact Pythagorean
Itakura–Saito score decomposition from Sections 3.2 and 4 (`setting.tex`, lines 250–274;
`results.tex`, lines 38–55) and Appendices B.2 and C.3 (`appendix/proofs_tech.tex`, lines 78–101;
`appendix/proofs_main.tex`, lines 146–171) of `arXiv:2608.23554v1`:

1. **Bayes-optimal auxiliary score**:
   `bayesOptCoordScore`, `bayesOptScore`, `bayesOptReverseRate`, and `bayesOptScore_updateCoord`.
2. **Conditional expectation characterization (Lemma 1)**:
   `sum_forwardMarginal_mul_looTransition`, `prop_cond_exp`, `prop_cond_exp_div`.
3. **Pythagorean score decomposition and canonical divergence bridges**:
   `approxErrRate`, `approxErrStep`, `discrErrRate`, `discrErrStep`,
   `err_decomp_rate_pythagorean`, `bregmanIS_eq_scalarBregmanDivReal`, and
   `discreteKLDiv_eq_sum_klTerm`.

## Main declarations

- `Papers.arxiv_2608_23554.bayesOptCoordScore`, `Papers.arxiv_2608_23554.bayesOptScore`,
  `Papers.arxiv_2608_23554.bayesOptReverseRate`.
- `Papers.arxiv_2608_23554.sum_forwardMarginal_mul_looTransition`,
  `Papers.arxiv_2608_23554.prop_cond_exp`, `Papers.arxiv_2608_23554.prop_cond_exp_div`.
- `Papers.arxiv_2608_23554.approxErrRate`, `Papers.arxiv_2608_23554.approxErrStep`,
  `Papers.arxiv_2608_23554.discrErrRate`, `Papers.arxiv_2608_23554.discrErrStep`,
  `Papers.arxiv_2608_23554.err_decomp_rate_pythagorean`,
  `Papers.arxiv_2608_23554.bregmanIS_eq_scalarBregmanDivReal`,
  `Papers.arxiv_2608_23554.discreteKLDiv_eq_sum_klTerm`.

## Source correspondence

- `setting.tex`:
  - `\label{def:wt-score}` (lines 252–260): `bayesOptCoordScore`, `bayesOptScore`,
    `bayesOptReverseRate`.
  - `\label{prop:cond-exp}` (lines 265–273): `prop_cond_exp`, `prop_cond_exp_div`.
- `results.tex`:
  - `\label{eq:def-approx}`, `\label{eq:def-discr}` (lines 45–54):
    `approxErrRate`, `approxErrStep`, `discrErrRate`, `discrErrStep`.
- `appendix/proofs_main.tex`:
  - Section C.3 (lines 146–171): `err_decomp_rate_pythagorean`.
- `appendix/proofs_tech.tex`:
  - Section D.2 (lines 78–101): `sum_forwardMarginal_mul_looTransition`, `prop_cond_exp`,
    `prop_cond_exp_div`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory PaperLib Real
open scoped BigOperators Matrix

namespace Papers.arxiv_2608_23554

/-! ### 1. Auxiliary Score, Conditional Expectation (Lemma 1), and Error Decomposition -/

section AuxScoreAndErrorDecomp

variable {α V : Type*} {d : ℕ}

/-- **Definition 2 (`\label{def:wt-score}`, `setting.tex`, lines 269–276), coordinate form**:
the auxiliary (Bayes-optimal conditional) score at coordinate $i \in [d]$ and replacement token
$b \in \mathcal{V}$ conditioned on $X_\ell^{-i} = x_\ell^{-i}$,
$$\widetilde{s}_t^i(a, b \mid x_\ell^{-i}) =
  \frac{\Pr(X_t^i = b \mid X_\ell^{-i} = x_\ell^{-i})}
       {\Pr(X_t^i = a \mid X_\ell^{-i} = x_\ell^{-i})}.$$ -/
def bayesOptCoordScore [Fintype V] [DecidableEq V]
    (q0 : (Fin d → V) → ℝ) (Pt PΔ : Fin d → Matrix V V ℝ)
    (i : Fin d) (xEllMinus : {j : Fin d // j ≠ i} → V) (a b : V) : ℝ :=
  estCoordScore (twoTimeLooCondProb q0 Pt PΔ i xEllMinus) b a

/-- Definitional unfolding of `bayesOptCoordScore`. -/
lemma bayesOptCoordScore_def [Fintype V] [DecidableEq V]
    (q0 : (Fin d → V) → ℝ) (Pt PΔ : Fin d → Matrix V V ℝ)
    (i : Fin d) (xEllMinus : {j : Fin d // j ≠ i} → V) (a b : V) :
    bayesOptCoordScore q0 Pt PΔ i xEllMinus a b =
      twoTimeLooCondProb q0 Pt PΔ i xEllMinus b /
        twoTimeLooCondProb q0 Pt PΔ i xEllMinus a := rfl

/-- **Definition 2 (`\label{def:wt-score}`, `setting.tex`, lines 269–276)**:
the full auxiliary score matrix $\widetilde{s}_t(\cdot, \cdot \mid X_\ell = x_\ell)$ on
$\mathcal{V}^d \times \mathcal{V}^d$, supported on Hamming-1 neighbors $y = x \odot_i b$. -/
def bayesOptScore [Fintype V] [DecidableEq V]
    (q0 : (Fin d → V) → ℝ) (Pt PΔ : Fin d → Matrix V V ℝ)
    (xEll : Fin d → V) : Matrix (Fin d → V) (Fin d → V) ℝ :=
  Matrix.of (estScore (fun i _ ↦ twoTimeLooCondProb q0 Pt PΔ i (eraseCoord xEll i)))

/-- Definitional unfolding of `bayesOptScore`. -/
lemma bayesOptScore_def [Fintype V] [DecidableEq V]
    (q0 : (Fin d → V) → ℝ) (Pt PΔ : Fin d → Matrix V V ℝ) (xEll : Fin d → V) :
    bayesOptScore q0 Pt PΔ xEll =
      Matrix.of (estScore (fun i _ ↦ twoTimeLooCondProb q0 Pt PΔ i (eraseCoord xEll i))) := rfl

@[simp, grind =]
theorem bayesOptScore_updateCoord [Fintype V] [DecidableEq V]
    (q0 : (Fin d → V) → ℝ) (Pt PΔ : Fin d → Matrix V V ℝ)
    (xEll x : Fin d → V) (i : Fin d) (b : V)
    (hpos : twoTimeLooCondProb q0 Pt PΔ i (eraseCoord xEll i) (x i) ≠ 0) :
    bayesOptScore q0 Pt PΔ xEll (updateCoord x i b) x =
      bayesOptCoordScore q0 Pt PΔ i (eraseCoord xEll i) (x i) b := by
  by_cases hb : b = x i
  · subst hb
    rw [updateCoord_self, bayesOptScore, Matrix.of_apply, estScore_self, bayesOptCoordScore,
      estCoordScore_self hpos]
  · rw [bayesOptScore, Matrix.of_apply, estScore_updateCoord _ x i hb, bayesOptCoordScore,
      estCoordScore_apply]

/-- Auxiliary reverse rate matrix $\widetilde{Q}_{T-t}(\cdot, \cdot \mid x_\ell)$ driven by the
Bayes-optimal conditional score `bayesOptScore` (`setting.tex`, line 259). -/
def bayesOptReverseRate [Fintype V] [DecidableEq V]
    (qtok : Matrix V V ℝ) (q0 : (Fin d → V) → ℝ) (Pt PΔ : Fin d → Matrix V V ℝ)
    (xEll : Fin d → V) : Matrix (Fin d → V) (Fin d → V) ℝ :=
  reverseRateMatrix (productRateMatrix d qtok) (bayesOptScore q0 Pt PΔ xEll)

/-- Definitional unfolding of `bayesOptReverseRate`. -/
lemma bayesOptReverseRate_def [Fintype V] [DecidableEq V]
    (qtok : Matrix V V ℝ) (q0 : (Fin d → V) → ℝ) (Pt PΔ : Fin d → Matrix V V ℝ)
    (xEll : Fin d → V) :
    bayesOptReverseRate qtok q0 Pt PΔ xEll =
      reverseRateMatrix (productRateMatrix d qtok) (bayesOptScore q0 Pt PΔ xEll) := rfl

/-- Ratio of `twoTimeLooCondProb` equals ratio of `twoTimeLooJoint` whenever the conditioning
leave-one-out marginal $\Pr(X_\ell^{-i} = x_\ell^{-i})$ is non-zero. -/
theorem bayesOptCoordScore_eq_div_twoTimeLooJoint [Fintype V] [DecidableEq V]
    (q0 : (Fin d → V) → ℝ) {Pt PΔ : Fin d → Matrix V V ℝ}
    (i : Fin d) (hPt : ∀ a, ∑ b : V, Pt i a b = 1) (hPΔ : ∀ a, ∑ b : V, PΔ i a b = 1)
    (xEllMinus : {j : Fin d // j ≠ i} → V)
    (hmarg : looMarginal (forwardMarginal q0 (fun j ↦ Pt j * PΔ j)) i xEllMinus ≠ 0)
    (a b : V) :
    bayesOptCoordScore q0 Pt PΔ i xEllMinus a b =
      twoTimeLooJoint q0 Pt PΔ i xEllMinus b /
        twoTimeLooJoint q0 Pt PΔ i xEllMinus a := by
  rw [bayesOptCoordScore_def,
    twoTimeLooCondProb_eq_div_looMarginal q0 i hPt hPΔ xEllMinus b,
    twoTimeLooCondProb_eq_div_looMarginal q0 i hPt hPΔ xEllMinus a,
    div_div_div_cancel_right₀ hmarg]

/-- **Chapman–Kolmogorov marginalization over $X_t^{-i}$ (`appendix/proofs_main.tex`,
lines 165–176)**:
summing the time-$t$ marginal $q_t(\mathrm{insertCoord}\, i\, x^{-i}\, b)$ weighted by the
leave-one-out transition $\prod_{j \neq i} P_\Delta^j(x^{-i, j}, x_\ell^{-i, j})$ over all
$x^{-i} \in \mathcal{V}^{d-1}$ yields `twoTimeLooJoint q0 Pt PΔ i xEllMinus b`. -/
theorem sum_forwardMarginal_mul_looTransition [Fintype V]
    (q0 : (Fin d → V) → ℝ) (Pt PΔ : Fin d → Matrix V V ℝ)
    (i : Fin d) (xEllMinus : {j : Fin d // j ≠ i} → V) (b : V) :
    (∑ xMinus : {j : Fin d // j ≠ i} → V,
      forwardMarginal q0 Pt (insertCoord i xMinus b) *
        ∏ j : {j : Fin d // j ≠ i}, PΔ j.1 (xMinus j) (xEllMinus j)) =
      twoTimeLooJoint q0 Pt PΔ i xEllMinus b := by
  classical
  simp only [forwardMarginal_def, twoTimeLooJoint_def, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x0 _ ↦ ?_
  have hsplit : ∀ xMinus : {j : Fin d // j ≠ i} → V,
      q0 x0 * productTransition Pt x0 (insertCoord i xMinus b) *
        (∏ j : {j : Fin d // j ≠ i}, PΔ j.1 (xMinus j) (xEllMinus j)) =
      q0 x0 * Pt i (x0 i) b *
        ∏ j : {j : Fin d // j ≠ i},
          (Pt j.1 (x0 j.1) (xMinus j) * PΔ j.1 (xMinus j) (xEllMinus j)) := fun xMinus ↦ by
    rw [productTransition_eq_mul_erase Pt x0 (insertCoord i xMinus b) i, insertCoord_same]
    have hprod : (∏ j : {j : Fin d // j ≠ i}, Pt j.1 (x0 j.1) (insertCoord i xMinus b j.1)) =
        ∏ j : {j : Fin d // j ≠ i}, Pt j.1 (x0 j.1) (xMinus j) :=
      prod_congr rfl fun j _ ↦ by rw [insertCoord_other i xMinus b j.2]
    rw [hprod]
    calc q0 x0 * (Pt i (x0 i) b * ∏ j : {j : Fin d // j ≠ i}, Pt j.1 (x0 j.1) (xMinus j)) *
          ∏ j : {j : Fin d // j ≠ i}, PΔ j.1 (xMinus j) (xEllMinus j)
        = q0 x0 * Pt i (x0 i) b *
            ((∏ j : {j : Fin d // j ≠ i}, Pt j.1 (x0 j.1) (xMinus j)) *
              ∏ j : {j : Fin d // j ≠ i}, PΔ j.1 (xMinus j) (xEllMinus j)) := by ring
      _ = q0 x0 * Pt i (x0 i) b *
            ∏ j : {j : Fin d // j ≠ i},
              (Pt j.1 (x0 j.1) (xMinus j) * PΔ j.1 (xMinus j) (xEllMinus j)) := by
          rw [← prod_mul_distrib]
  simp_rw [hsplit, ← mul_sum]
  congr 1
  rw [← Fintype.prod_sum
    (fun (j : {j : Fin d // j ≠ i}) (c : V) ↦ Pt j.1 (x0 j.1) c * PΔ j.1 c (xEllMinus j))]
  rfl

/-- **Lemma 1 (`\label{prop:cond-exp}`, `setting.tex`, lines 265–273, proved in
`appendix/proofs_tech.tex`, lines 78–101), cleared-denominator identity**:
for every coordinate $i \in [d]$, tokens $a, b \in \mathcal{V}$, and leave-one-out context
$x_\ell^{-i} \in \mathcal{V}^{d-1}$, the joint-weighted sum of the true concrete score
$s_t(\mathrm{insertCoord}\, i\, x^{-i}\, b, \mathrm{insertCoord}\, i\, x^{-i}\, a)$ over
$x^{-i} \in \mathcal{V}^{d-1}$ equals the joint weight of $(X_t^i = a, X_\ell^{-i} = x_\ell^{-i})$
multiplied by the auxiliary score $\widetilde{s}_t^i(a, b \mid x_\ell^{-i})$. -/
theorem prop_cond_exp [Fintype V] [DecidableEq V]
    (q0 : (Fin d → V) → ℝ) {Pt PΔ : Fin d → Matrix V V ℝ}
    (i : Fin d) (hPt : ∀ c, ∑ b : V, Pt i c b = 1) (hPΔ : ∀ c, ∑ b : V, PΔ i c b = 1)
    (xEllMinus : {j : Fin d // j ≠ i} → V) (a b : V)
    (hqt_ne : ∀ xMinus : {j : Fin d // j ≠ i} → V,
      forwardMarginal q0 Pt (insertCoord i xMinus a) ≠ 0)
    (hjoint_ne : twoTimeLooJoint q0 Pt PΔ i xEllMinus a ≠ 0)
    (hmarg_ne : looMarginal (forwardMarginal q0 (fun j ↦ Pt j * PΔ j)) i xEllMinus ≠ 0) :
    (∑ xMinus : {j : Fin d // j ≠ i} → V,
      (forwardMarginal q0 Pt (insertCoord i xMinus a) *
        ∏ j : {j : Fin d // j ≠ i}, PΔ j.1 (xMinus j) (xEllMinus j)) *
      concreteScore (forwardMarginal q0 Pt)
        (updateCoord (insertCoord i xMinus a) i b) (insertCoord i xMinus a)) =
    (∑ xMinus : {j : Fin d // j ≠ i} → V,
      forwardMarginal q0 Pt (insertCoord i xMinus a) *
        ∏ j : {j : Fin d // j ≠ i}, PΔ j.1 (xMinus j) (xEllMinus j)) *
      bayesOptCoordScore q0 Pt PΔ i xEllMinus a b := by
  have hlhs : (∑ xMinus : {j : Fin d // j ≠ i} → V,
      (forwardMarginal q0 Pt (insertCoord i xMinus a) *
        ∏ j : {j : Fin d // j ≠ i}, PΔ j.1 (xMinus j) (xEllMinus j)) *
      concreteScore (forwardMarginal q0 Pt)
        (updateCoord (insertCoord i xMinus a) i b) (insertCoord i xMinus a)) =
      twoTimeLooJoint q0 Pt PΔ i xEllMinus b := by
    rw [← sum_forwardMarginal_mul_looTransition q0 Pt PΔ i xEllMinus b]
    refine sum_congr rfl fun xMinus _ ↦ ?_
    rw [concreteScore_updateCoord, updateCoord_insertCoord,
      mul_right_comm (forwardMarginal q0 Pt (insertCoord i xMinus a)),
      mul_div_cancel₀ _ (hqt_ne xMinus), mul_comm]
  rw [hlhs, sum_forwardMarginal_mul_looTransition q0 Pt PΔ i xEllMinus a,
    bayesOptCoordScore_eq_div_twoTimeLooJoint q0 i hPt hPΔ xEllMinus hmarg_ne a b,
    mul_div_cancel₀ _ hjoint_ne]

/-- **Lemma 1 (`\label{prop:cond-exp}`, `setting.tex`, lines 265–273, conditional expectation
quotient form)**:
$$\mathbb{E}\bigl[s_t(X_t \odot_i b, X_t) \,\big|\, X_t^i = a,\, X_\ell^{-i} = x_\ell^{-i}\bigr]
  = \widetilde{s}_t^i(a, b \mid x_\ell^{-i}).$$ -/
theorem prop_cond_exp_div [Fintype V] [DecidableEq V]
    (q0 : (Fin d → V) → ℝ) {Pt PΔ : Fin d → Matrix V V ℝ}
    (i : Fin d) (hPt : ∀ c, ∑ b : V, Pt i c b = 1) (hPΔ : ∀ c, ∑ b : V, PΔ i c b = 1)
    (xEllMinus : {j : Fin d // j ≠ i} → V) (a b : V)
    (hqt_ne : ∀ xMinus : {j : Fin d // j ≠ i} → V,
      forwardMarginal q0 Pt (insertCoord i xMinus a) ≠ 0)
    (hjoint_ne : twoTimeLooJoint q0 Pt PΔ i xEllMinus a ≠ 0)
    (hmarg_ne : looMarginal (forwardMarginal q0 (fun j ↦ Pt j * PΔ j)) i xEllMinus ≠ 0) :
    (∑ xMinus : {j : Fin d // j ≠ i} → V,
      (forwardMarginal q0 Pt (insertCoord i xMinus a) *
        ∏ j : {j : Fin d // j ≠ i}, PΔ j.1 (xMinus j) (xEllMinus j)) *
      concreteScore (forwardMarginal q0 Pt)
        (updateCoord (insertCoord i xMinus a) i b) (insertCoord i xMinus a)) /
    (∑ xMinus : {j : Fin d // j ≠ i} → V,
      forwardMarginal q0 Pt (insertCoord i xMinus a) *
        ∏ j : {j : Fin d // j ≠ i}, PΔ j.1 (xMinus j) (xEllMinus j)) =
      bayesOptCoordScore q0 Pt PΔ i xEllMinus a b := by
  rw [prop_cond_exp q0 i hPt hPΔ xEllMinus a b hqt_ne hjoint_ne hmarg_ne,
    sum_forwardMarginal_mul_looTransition q0 Pt PΔ i xEllMinus a,
    mul_div_cancel_left₀ _ hjoint_ne]

/-- **Instantaneous approximation error rate (`\label{eq:def-approx}`, `results.tex`, line 47)**:
$$\sum_{x, x_\ell \in \mathcal{V}^d} q_{t,\ell}(x, x_\ell)
  \sum_{i \in [d]} \sum_{b \in \mathcal{V}} \mathcal{Q}_t(b, x^i)\,
    \widetilde{s}_t(x \odot_i b, x \mid x_\ell)\,
    D\bigl(\widehat{s}_t(x \odot_i b, x \mid x_\ell),\,
      \widetilde{s}_t(x \odot_i b, x \mid x_\ell)\bigr).$$ -/
def approxErrRate [Fintype V]
    (qtok : Matrix V V ℝ) (qJoint : (Fin d → V) → (Fin d → V) → ℝ)
    (sTilde sHat : (Fin d → V) → (Fin d → V) → (Fin d → V) → ℝ) : ℝ :=
  ∑ x : Fin d → V, ∑ xEll : Fin d → V, qJoint x xEll *
    ∑ i : Fin d, ∑ b : V,
      qtok b (x i) * sTilde xEll (updateCoord x i b) x *
        bregmanIS (sHat xEll (updateCoord x i b) x) (sTilde xEll (updateCoord x i b) x)

/-- Definitional unfolding of `approxErrRate`. -/
lemma approxErrRate_def [Fintype V]
    (qtok : Matrix V V ℝ) (qJoint : (Fin d → V) → (Fin d → V) → ℝ)
    (sTilde sHat : (Fin d → V) → (Fin d → V) → (Fin d → V) → ℝ) :
    approxErrRate qtok qJoint sTilde sHat =
      ∑ x : Fin d → V, ∑ xEll : Fin d → V, qJoint x xEll *
        ∑ i : Fin d, ∑ b : V,
          qtok b (x i) * sTilde xEll (updateCoord x i b) x *
            bregmanIS (sHat xEll (updateCoord x i b) x) (sTilde xEll (updateCoord x i b) x) := rfl

/-- Step approximation error $\mathcal{L}_{\mathrm{approx}}^{(k)}$ integrated over the interval
$[u, \ell]$ (`\label{eq:def-approx}`, `results.tex`, line 47). -/
def approxErrStep [Fintype V]
    (qtok : ℝ → Matrix V V ℝ) (qJoint : ℝ → (Fin d → V) → (Fin d → V) → ℝ)
    (sTilde sHat : ℝ → (Fin d → V) → (Fin d → V) → (Fin d → V) → ℝ) (u ℓ : ℝ) : ℝ :=
  ∫ t in u..ℓ, approxErrRate (qtok t) (qJoint t) (sTilde t) (sHat t)

/-- Definitional unfolding of `approxErrStep`. -/
lemma approxErrStep_def [Fintype V]
    (qtok : ℝ → Matrix V V ℝ) (qJoint : ℝ → (Fin d → V) → (Fin d → V) → ℝ)
    (sTilde sHat : ℝ → (Fin d → V) → (Fin d → V) → (Fin d → V) → ℝ) (u ℓ : ℝ) :
    approxErrStep qtok qJoint sTilde sHat u ℓ =
      ∫ t in u..ℓ, approxErrRate (qtok t) (qJoint t) (sTilde t) (sHat t) := rfl

/-- **Instantaneous discretization error rate (`\label{eq:def-discr}`, `results.tex`, line 52)**:
$$\sum_{x, x_\ell \in \mathcal{V}^d} q_{t,\ell}(x, x_\ell)
  \sum_{i \in [d]} \sum_{b \in \mathcal{V}} \mathcal{Q}_t(b, x^i)\,
    s_t(x \odot_i b, x)\, D\bigl(\widetilde{s}_t(x \odot_i b, x \mid x_\ell),\,
      s_t(x \odot_i b, x)\bigr).$$ -/
def discrErrRate [Fintype V]
    (qtok : Matrix V V ℝ) (qJoint : (Fin d → V) → (Fin d → V) → ℝ)
    (sTrue : (Fin d → V) → (Fin d → V) → ℝ)
    (sTilde : (Fin d → V) → (Fin d → V) → (Fin d → V) → ℝ) : ℝ :=
  ∑ x : Fin d → V, ∑ xEll : Fin d → V, qJoint x xEll *
    ∑ i : Fin d, ∑ b : V,
      qtok b (x i) * sTrue (updateCoord x i b) x *
        bregmanIS (sTilde xEll (updateCoord x i b) x) (sTrue (updateCoord x i b) x)

/-- Definitional unfolding of `discrErrRate`. -/
lemma discrErrRate_def [Fintype V]
    (qtok : Matrix V V ℝ) (qJoint : (Fin d → V) → (Fin d → V) → ℝ)
    (sTrue : (Fin d → V) → (Fin d → V) → ℝ)
    (sTilde : (Fin d → V) → (Fin d → V) → (Fin d → V) → ℝ) :
    discrErrRate qtok qJoint sTrue sTilde =
      ∑ x : Fin d → V, ∑ xEll : Fin d → V, qJoint x xEll *
        ∑ i : Fin d, ∑ b : V,
          qtok b (x i) * sTrue (updateCoord x i b) x *
            bregmanIS (sTilde xEll (updateCoord x i b) x) (sTrue (updateCoord x i b) x) := rfl

/-- Step discretization error $\mathcal{L}_{\mathrm{discr}}^{(k)}$ integrated over the interval
$[u, \ell]$ (`\label{eq:def-discr}`, `results.tex`, line 52). -/
def discrErrStep [Fintype V]
    (qtok : ℝ → Matrix V V ℝ) (qJoint : ℝ → (Fin d → V) → (Fin d → V) → ℝ)
    (sTrue : ℝ → (Fin d → V) → (Fin d → V) → ℝ)
    (sTilde : ℝ → (Fin d → V) → (Fin d → V) → (Fin d → V) → ℝ) (u ℓ : ℝ) : ℝ :=
  ∫ t in u..ℓ, discrErrRate (qtok t) (qJoint t) (sTrue t) (sTilde t)

/-- Definitional unfolding of `discrErrStep`. -/
lemma discrErrStep_def [Fintype V]
    (qtok : ℝ → Matrix V V ℝ) (qJoint : ℝ → (Fin d → V) → (Fin d → V) → ℝ)
    (sTrue : ℝ → (Fin d → V) → (Fin d → V) → ℝ)
    (sTilde : ℝ → (Fin d → V) → (Fin d → V) → (Fin d → V) → ℝ) (u ℓ : ℝ) :
    discrErrStep qtok qJoint sTrue sTilde u ℓ =
      ∫ t in u..ℓ, discrErrRate (qtok t) (qJoint t) (sTrue t) (sTilde t) := rfl

/-- **Pythagorean score-divergence decomposition (`appendix/proofs_main.tex`, lines 148–171)**:
under the conditional expectation property
$\mathbb{E}[s_t(X_t \odot_i b, X_t) \mid X_t^i = a, X_\ell = x_\ell] =
\widetilde{s}_t^i(a, b \mid x_\ell)$ (Lemma 1), the total Itakura–Saito divergence rate between the
estimator $\widehat{s}_t$ and the true score $s_t$ decomposes exactly into the sum of
`approxErrRate` and `discrErrRate`. -/
theorem err_decomp_rate_pythagorean [Fintype V] [DecidableEq V]
    (qtok : Matrix V V ℝ) (qJoint : (Fin d → V) → (Fin d → V) → ℝ)
    (sTrue : (Fin d → V) → (Fin d → V) → ℝ)
    (sTildeP sHatP : (Fin d → V) → Fin d → V → ℝ)
    (hsTrue_pos : ∀ x i b, 0 < sTrue (updateCoord x i b) x)
    (hsTildeP : ∀ xEll i a, 0 < sTildeP xEll i a)
    (hsHatP : ∀ xEll i a, 0 < sHatP xEll i a)
    (hcond : ∀ (xEll : Fin d → V) (i : Fin d) (a b : V),
      (∑ xMinus : {j : Fin d // j ≠ i} → V,
        qJoint (insertCoord i xMinus a) xEll *
          sTrue (insertCoord i xMinus b) (insertCoord i xMinus a)) =
      (∑ xMinus : {j : Fin d // j ≠ i} → V, qJoint (insertCoord i xMinus a) xEll) *
        (sTildeP xEll i b / sTildeP xEll i a)) :
    let sTilde := fun xEll ↦ estScore (fun i _ ↦ sTildeP xEll i)
    let sHat := fun xEll ↦ estScore (fun i _ ↦ sHatP xEll i)
    (∑ x : Fin d → V, ∑ xEll : Fin d → V, qJoint x xEll *
      ∑ i : Fin d, ∑ b : V,
        qtok b (x i) * sTrue (updateCoord x i b) x *
          bregmanIS (sHat xEll (updateCoord x i b) x) (sTrue (updateCoord x i b) x)) =
      approxErrRate qtok qJoint sTilde sHat + discrErrRate qtok qJoint sTrue sTilde := by
  intro sTilde sHat
  have hTilde_upd : ∀ xEll x i b,
      sTilde xEll (updateCoord x i b) x = sTildeP xEll i b / sTildeP xEll i (x i) := by
    intro xEll x i b
    by_cases h : b = x i
    · subst h
      rw [updateCoord_self]
      simp [sTilde, div_self (hsTildeP xEll i (x i)).ne']
    · simpa [sTilde] using estScore_updateCoord (fun i _ ↦ sTildeP xEll i) x i h
  have hHat_upd : ∀ xEll x i b,
      sHat xEll (updateCoord x i b) x = sHatP xEll i b / sHatP xEll i (x i) := by
    intro xEll x i b
    by_cases h : b = x i
    · subst h
      rw [updateCoord_self]
      simp [sHat, div_self (hsHatP xEll i (x i)).ne']
    · simpa [sHat] using estScore_updateCoord (fun i _ ↦ sHatP xEll i) x i h
  have hTilde_pos : ∀ xEll x i b, 0 < sTilde xEll (updateCoord x i b) x := fun xEll x i b ↦ by
    rw [hTilde_upd]
    exact div_pos (hsTildeP xEll i b) (hsTildeP xEll i (x i))
  have hHat_pos : ∀ xEll x i b, 0 < sHat xEll (updateCoord x i b) x := fun xEll x i b ↦ by
    rw [hHat_upd]
    exact div_pos (hsHatP xEll i b) (hsHatP xEll i (x i))
  have hpt : ∀ (x xEll : Fin d → V) (i : Fin d) (b : V),
      qtok b (x i) * sTrue (updateCoord x i b) x *
        bregmanIS (sHat xEll (updateCoord x i b) x) (sTrue (updateCoord x i b) x) =
      qtok b (x i) * sTilde xEll (updateCoord x i b) x *
        bregmanIS (sHat xEll (updateCoord x i b) x) (sTilde xEll (updateCoord x i b) x) +
      qtok b (x i) * sTrue (updateCoord x i b) x *
        bregmanIS (sTilde xEll (updateCoord x i b) x) (sTrue (updateCoord x i b) x) +
      qtok b (x i) * (sTilde xEll (updateCoord x i b) x - sTrue (updateCoord x i b) x) *
        Real.log (sHat xEll (updateCoord x i b) x / sTilde xEll (updateCoord x i b) x) :=
    fun x xEll i b ↦ by
      have h3 := mul_bregmanIS_three_point (hHat_pos xEll x i b) (hTilde_pos xEll x i b)
        (hsTrue_pos x i b)
      linear_combination qtok b (x i) * h3
  simp_rw [hpt, sum_add_distrib, mul_add, sum_add_distrib]
  rw [← approxErrRate_def, ← discrErrRate_def, add_eq_left]
  rw [sum_comm]
  refine sum_eq_zero fun xEll _ ↦ ?_
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun i _ ↦ ?_
  rw [sum_equivCoordSplit i]
  rw [sum_comm (s := (univ : Finset ({j : Fin d // j ≠ i} → V))) (t := (univ : Finset V))]
  refine sum_eq_zero fun a _ ↦ ?_
  rw [sum_comm]
  refine sum_eq_zero fun b _ ↦ ?_
  have h_ins_a : ∀ xMinus : {j : Fin d // j ≠ i} → V,
      insertCoord i xMinus a i = a := fun xMinus ↦ insertCoord_same i xMinus a
  have h_upd_b : ∀ xMinus : {j : Fin d // j ≠ i} → V,
      updateCoord (insertCoord i xMinus a) i b = insertCoord i xMinus b :=
    fun xMinus ↦ updateCoord_insertCoord i xMinus a b
  have hT_const : ∀ xMinus : {j : Fin d // j ≠ i} → V,
      sTilde xEll (updateCoord (insertCoord i xMinus a) i b) (insertCoord i xMinus a) =
        sTildeP xEll i b / sTildeP xEll i a := fun xMinus ↦ by
    rw [hTilde_upd, h_ins_a]
  have hH_const : ∀ xMinus : {j : Fin d // j ≠ i} → V,
      sHat xEll (updateCoord (insertCoord i xMinus a) i b) (insertCoord i xMinus a) =
        sHatP xEll i b / sHatP xEll i a := fun xMinus ↦ by
    rw [hHat_upd, h_ins_a]
  simp_rw [hT_const, hH_const, h_ins_a, h_upd_b]
  have hfactor : (∑ xMinus : {j : Fin d // j ≠ i} → V,
      qJoint (insertCoord i xMinus a) xEll *
        (qtok b a * (sTildeP xEll i b / sTildeP xEll i a -
          sTrue (insertCoord i xMinus b) (insertCoord i xMinus a)) *
          Real.log ((sHatP xEll i b / sHatP xEll i a) /
            (sTildeP xEll i b / sTildeP xEll i a)))) =
    qtok b a *
      Real.log ((sHatP xEll i b / sHatP xEll i a) / (sTildeP xEll i b / sTildeP xEll i a)) *
      ((∑ xMinus : {j : Fin d // j ≠ i} → V, qJoint (insertCoord i xMinus a) xEll) *
        (sTildeP xEll i b / sTildeP xEll i a) -
      ∑ xMinus : {j : Fin d // j ≠ i} → V,
        qJoint (insertCoord i xMinus a) xEll *
          sTrue (insertCoord i xMinus b) (insertCoord i xMinus a)) := by
    rw [mul_sub, sum_mul, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun xMinus _ ↦ by ring
  rw [hfactor, hcond xEll i a b, sub_self, mul_zero]

/-- Canonical bridge between `bregmanIS` ($D(a, b) = \frac{a}{b} - 1 - \log\frac{a}{b}$) and
`InformationTheory.scalarBregmanDivReal` with generator $\varphi(x) = -\log x$ (`introduction.tex`,
line 88). -/
theorem bregmanIS_eq_scalarBregmanDivReal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    bregmanIS a b = InformationTheory.scalarBregmanDivReal (fun x ↦ -Real.log x) a b := by
  rw [InformationTheory.scalarBregmanDivReal_of_pos _ a hb, bregmanIS_def,
    Real.log_div ha.ne' hb.ne']
  have hd : deriv (fun x : ℝ ↦ -Real.log x) b = -b⁻¹ :=
    ((Real.hasDerivAt_log hb.ne').neg).deriv
  rw [hd]
  field_simp [hb.ne']
  ring

/-- For probability distributions $p, q$ with $\sum_x p(x) = \sum_x q(x) = 1$ and $q(x) > 0$,
`InformationTheory.discreteKLDiv p q` equals $\sum_x \mathrm{klTerm}(p(x), q(x))$. -/
theorem discreteKLDiv_eq_sum_klTerm [Fintype α] {p q : α → ℝ}
    (hp : ∑ x : α, p x = 1) (hq : ∑ x : α, q x = 1) (hq_pos : ∀ x : α, 0 < q x) :
    InformationTheory.discreteKLDiv p q = ∑ x : α, klTerm (p x) (q x) := by
  have hpt : ∀ x : α, klTerm (p x) (q x) = p x * Real.log (p x / q x) - p x + q x :=
    fun x ↦ klTerm_eq_of_ne_zero (p x) (hq_pos x).ne'
  simp_rw [hpt]
  rw [sum_add_distrib, sum_sub_distrib, hp, hq, InformationTheory.discreteKLDiv_eq_sum]
  ring

/-- Single-coordinate embedding of a distribution $p_0 : \mathrm{Fin}\, S \to \mathbb{R}$ on $[S]$
into `RemaskState S`, assigning mass $0$ to `.remask` and `.mask`. -/
def remaskTokenLift {S : ℕ} (p0 : Fin S → ℝ) : RemaskState S → ℝ
  | .token c => p0 c
  | .remask => 0
  | .mask => 0

@[simp, grind =]
lemma remaskTokenLift_token {S : ℕ} (p0 : Fin S → ℝ) (c : Fin S) :
    remaskTokenLift p0 (.token c) = p0 c := rfl

@[simp, grind =]
lemma remaskTokenLift_remask {S : ℕ} (p0 : Fin S → ℝ) :
    remaskTokenLift p0 .remask = 0 := rfl

@[simp, grind =]
lemma remaskTokenLift_mask {S : ℕ} (p0 : Fin S → ℝ) :
    remaskTokenLift p0 .mask = 0 := rfl

theorem remaskTokenLift_nonneg {S : ℕ} {p0 : Fin S → ℝ} (hp0 : ∀ c, 0 ≤ p0 c)
    (b : RemaskState S) : 0 ≤ remaskTokenLift p0 b := by
  cases b <;> simp [hp0]

@[simp]
theorem sum_remaskTokenLift {S : ℕ} (p0 : Fin S → ℝ) :
    ∑ b : RemaskState S, remaskTokenLift p0 b = ∑ c : Fin S, p0 c := by
  rw [sum_remaskState]
  simp

/-- Embedding of a data distribution $q_0 : (\mathrm{Fin}\, d \to \mathrm{Fin}\, S) \to \mathbb{R}$
on $[S]^d$ into $(\mathrm{Fin}\, d \to \mathrm{RemaskState}\, S) \to \mathbb{R}$ supported on token
strings (`introduction.tex`, line 88). -/
def remaskLiftDist {d S : ℕ} (q0 : (Fin d → Fin S) → ℝ)
    (x : Fin d → RemaskState S) : ℝ :=
  ∑ x0 : Fin d → Fin S, if x = (fun i ↦ RemaskState.token (x0 i)) then q0 x0 else 0

/-- Definitional unfolding of `remaskLiftDist`. -/
lemma remaskLiftDist_def {d S : ℕ} (q0 : (Fin d → Fin S) → ℝ)
    (x : Fin d → RemaskState S) :
    remaskLiftDist q0 x =
      ∑ x0 : Fin d → Fin S, if x = (fun i ↦ RemaskState.token (x0 i)) then q0 x0 else 0 := rfl

@[simp]
theorem remaskLiftDist_token {d S : ℕ} (q0 : (Fin d → Fin S) → ℝ)
    (x0 : Fin d → Fin S) :
    remaskLiftDist q0 (fun i ↦ RemaskState.token (x0 i)) = q0 x0 := by
  rw [remaskLiftDist_def, sum_eq_single x0]
  · simp
  · intro y0 _ hne
    rw [ite_eq_right_iff]
    intro heq
    exact False.elim (hne (funext fun i ↦ RemaskState.token.inj (congrFun heq i).symm))
  · simp

theorem remaskLiftDist_of_exists_nonToken {d S : ℕ} (q0 : (Fin d → Fin S) → ℝ)
    {x : Fin d → RemaskState S} (i : Fin d) (hx : ∀ c : Fin S, x i ≠ .token c) :
    remaskLiftDist q0 x = 0 := by
  rw [remaskLiftDist_def]
  refine sum_eq_zero fun x0 _ ↦ ?_
  rw [ite_eq_right_iff]
  intro heq
  exact absurd (congrFun heq i) (hx (x0 i))

theorem remaskLiftDist_nonneg {d S : ℕ} {q0 : (Fin d → Fin S) → ℝ}
    (hq0 : ∀ x0, 0 ≤ q0 x0) (x : Fin d → RemaskState S) :
    0 ≤ remaskLiftDist q0 x := by
  rw [remaskLiftDist_def]
  refine sum_nonneg fun x0 _ ↦ ?_
  split_ifs
  · exact hq0 x0
  · exact le_rfl

@[simp]
theorem sum_remaskLiftDist {d S : ℕ} (q0 : (Fin d → Fin S) → ℝ) :
    ∑ x : Fin d → RemaskState S, remaskLiftDist q0 x = ∑ x0 : Fin d → Fin S, q0 x0 := by
  simp_rw [remaskLiftDist_def]
  rw [sum_comm]
  refine sum_congr rfl fun x0 _ ↦ ?_
  rw [sum_eq_single (fun i ↦ RemaskState.token (x0 i))]
  · simp
  · intro x _ hne; simp [hne]
  · simp

/-- Forward marginal of `remaskLiftDist q0` reduces to summing over $x_0 \in [S]^d$. -/
theorem forwardMarginal_remaskLiftDist {d S : ℕ} (q0 : (Fin d → Fin S) → ℝ)
    (P : Fin d → Matrix (RemaskState S) (RemaskState S) ℝ)
    (x : Fin d → RemaskState S) :
    forwardMarginal (remaskLiftDist q0) P x =
      ∑ x0 : Fin d → Fin S,
        q0 x0 * ∏ i : Fin d, P i (.token (x0 i)) (x i) := by
  rw [forwardMarginal_def]
  simp_rw [remaskLiftDist_def, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x0 _ ↦ ?_
  rw [sum_eq_single (fun i ↦ RemaskState.token (x0 i))]
  · simp [productTransition_apply]
  · intro z _ hne; simp [hne]
  · simp

end AuxScoreAndErrorDecomp

end Papers.arxiv_2608_23554
