module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sambit Mishra, Urbashi Mitra, "On the
   Identifiability of Mixed Ordinal and Exponential Family Causal DAGs under Linear Parametric
   Models", arXiv:2609.17942 (v1), https://arxiv.org/abs/2609.17942v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17942.OrderedLogitMismatch

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Bivariate Forward and Reverse Causal Models and Conditional Log-Odds-Ratio Geometry

This module formalizes the competing forward ($X \to Y$) and reverse ($Y \to X$) bivariate causal
models, distributional identifiability of edge direction, conditional log-odds-ratios, the forward
affine log-odds-ratio lemma, and the closed forms and opposing curvature of the reverse extreme
adjacent log-odds-ratios from `arXiv:2609.17942v1` (Section 3.1 & Appendices A.2–A.4) under
standard Lean axioms:

1. **Distributional identifiability, normalized bivariate models, and conditional log-odds-ratios**:
   `IsBivarIdentifiable`, `ForwardBivarModel` ($X \to Y$, with induced normalized $Y$-marginal
   `ForwardBivarModel.isProbDensityOn_marginalY`, Bayes' rule posterior `ForwardBivarModel.condX`,
   and one-parameter exponential-family posterior structure `isOneParamExpFamilyOn_forwardCondX`),
   `forwardModelSet`, `ReverseBivarModel` ($Y \to X$, with normalized root density
   `IsProbDensityOn Y μ marginalY`), `reverseModelSet`, and `condLogOddsRatio`.
2. **Affineness of the forward log-odds-ratio in the sufficient statistic**:
   `forwardLogOddsSlope`, `forwardLogOddsIntercept`, `forwardLogOddsSlope_ne_zero`,
   `forwardLogOddsSlope_two_one_mul_last_pos`, `forwardLogOddsSlope_last_div_two_one_pos`, and
   `forward_condLogOddsRatio_eq_affine`.
3. **Closed forms and opposing curvature of the reverse extreme adjacent log-odds-ratios**:
   `revLowerConst`, `revUpperConst`, `revLowerLogOddsExt`, `revUpperLogOddsExt`,
   `reverse_lowerLogOdds_eq`, `reverse_upperLogOdds_eq`, `deriv2_revLowerLogOddsExt`,
   `deriv2_revUpperLogOddsExt`, `strictConcaveOn_revLowerLogOddsExt`, and
   `strictConvexOn_revUpperLogOddsExt`.

## Main declarations

- `Papers.arxiv_2609_17942.IsBivarIdentifiable`,
  `Papers.arxiv_2609_17942.ForwardBivarModel`,
  `Papers.arxiv_2609_17942.ForwardBivarModel.isProbDensityOn_marginalY`,
  `Papers.arxiv_2609_17942.isOneParamExpFamilyOn_forwardCondX`,
  `Papers.arxiv_2609_17942.forwardModelSet`,
  `Papers.arxiv_2609_17942.ReverseBivarModel`,
  `Papers.arxiv_2609_17942.reverseModelSet`,
  `Papers.arxiv_2609_17942.condLogOddsRatio`
- `Papers.arxiv_2609_17942.forwardLogOddsSlope`,
  `Papers.arxiv_2609_17942.forwardLogOddsIntercept`,
  `Papers.arxiv_2609_17942.forwardLogOddsSlope_ne_zero`,
  `Papers.arxiv_2609_17942.forwardLogOddsSlope_two_one_mul_last_pos`,
  `Papers.arxiv_2609_17942.forward_condLogOddsRatio_eq_affine`
- `Papers.arxiv_2609_17942.revLowerConst`,
  `Papers.arxiv_2609_17942.revUpperConst`,
  `Papers.arxiv_2609_17942.revLowerLogOddsExt`,
  `Papers.arxiv_2609_17942.revUpperLogOddsExt`,
  `Papers.arxiv_2609_17942.reverse_lowerLogOdds_eq`,
  `Papers.arxiv_2609_17942.reverse_upperLogOdds_eq`,
  `Papers.arxiv_2609_17942.deriv2_revLowerLogOddsExt`,
  `Papers.arxiv_2609_17942.deriv2_revUpperLogOddsExt`,
  `Papers.arxiv_2609_17942.strictConcaveOn_revLowerLogOddsExt`,
  `Papers.arxiv_2609_17942.strictConvexOn_revUpperLogOddsExt`

## Source correspondence

- `bare_jrnl_0.tex` (`arXiv:2609.17942v1`):
  - Section 3.1, Definition 2,
    `\label{eq:fwd_mar_X}`–`\label{eq:log_odds_ratio}`, and Appendix A.4
    (`\label{eq:p2_bayes}`–`\label{eq:p2_is_ef}`):
    `IsBivarIdentifiable`, `ForwardBivarModel`, `ForwardBivarModel.isProbDensityOn_marginalY`,
    `ForwardBivarModel.condX_eq_bayes_ratio`, `isOneParamExpFamilyOn_forwardCondX`,
    `forwardModelSet`, `ReverseBivarModel`, `reverseModelSet`, `condLogOddsRatio`.
  - Section 3.1, Lemma 1, and Appendix A.2:
    `forwardLogOddsSlope`, `forwardLogOddsIntercept`, `forwardLogOddsSlope_ne_zero`,
    `forwardLogOddsSlope_two_one_mul_last_pos`, `ForwardBivarModel.marginalY_pos`,
    `forward_condLogOddsRatio_eq_affine`.
  - Section 3.1, Lemma 2, and Appendix A.3
    (`\label{app:proof_rev_bounds}`, lines 1010–1043):
    `revLowerConst`, `revUpperConst`, `revLowerLogOddsExt`, `revUpperLogOddsExt`,
    `reverse_lowerLogOdds_eq`, `reverse_upperLogOdds_eq`, `deriv2_revLowerLogOddsExt`,
    `deriv2_revUpperLogOddsExt`, `strictConcaveOn_revLowerLogOddsExt`,
    `strictConvexOn_revUpperLogOddsExt`.

## Formalization Notes

None.
-/

@[expose] public section

open Function MeasureTheory
open scoped ENNReal

namespace Papers.arxiv_2609_17942

/-! ### 1. Distributional Identifiability, Forward and Reverse Bivariate Models, and Log-Odds -/

section BivariateModels

/-- Distributional identifiability of the edge direction between an $s$-category ordinal variable
$X \in \{1, \dots, s\}$ and a variable $Y \in Y$: no joint distribution $P \in \mathrm{Mfwd}$
agrees on $\{1, \dots, s\} \times Y$ with any joint distribution $Q \in \mathrm{Mrev}$. -/
def IsBivarIdentifiable (s : ℕ) (Y : Set ℝ) (Mfwd Mrev : Set (ℕ → ℝ → ℝ)) : Prop :=
  ∀ P ∈ Mfwd, ∀ Q ∈ Mrev, ¬ (∀ x ∈ Finset.Icc 1 s, ∀ y ∈ Y, P x y = Q x y)

/-- Definitional unfolding of `IsBivarIdentifiable`. -/
lemma isBivarIdentifiable_def (s : ℕ) (Y : Set ℝ) (Mfwd Mrev : Set (ℕ → ℝ → ℝ)) :
    IsBivarIdentifiable s Y Mfwd Mrev =
      (∀ P ∈ Mfwd, ∀ Q ∈ Mrev, ¬ (∀ x ∈ Finset.Icc 1 s, ∀ y ∈ Y, P x y = Q x y)) := rfl

/-- Characterization of `IsBivarIdentifiable`. -/
@[simp, grind =] theorem isBivarIdentifiable_iff {s : ℕ} {Y : Set ℝ}
    {Mfwd Mrev : Set (ℕ → ℝ → ℝ)} :
    IsBivarIdentifiable s Y Mfwd Mrev ↔
      ∀ P ∈ Mfwd, ∀ Q ∈ Mrev, ¬ (∀ x ∈ Finset.Icc 1 s, ∀ y ∈ Y, P x y = Q x y) := .rfl

/-- Symmetry of bivariate distributional identifiability under exchanging the two model classes. -/
theorem IsBivarIdentifiable.symm {s : ℕ} {Y : Set ℝ} {Mfwd Mrev : Set (ℕ → ℝ → ℝ)}
    (h : IsBivarIdentifiable s Y Mfwd Mrev) : IsBivarIdentifiable s Y Mrev Mfwd :=
  fun Q hQ P hP hQP ↦ h P hP Q hQ fun x hx y hy ↦ (hQP x hx y hy).symm

/-- A forward bivariate model $\mathcal{M}_{X \to Y}$ in which the root node $X$ follows a strictly
positive categorical marginal distribution $\pi$ on $\{1, \dots, s\}$ and $Y \mid X = x$ follows
the regular one-parameter exponential family `E` with linear predictor $w x$ ($w \ne 0$). -/
structure ForwardBivarModel (s : ℕ) (E : OneParamExpFamily) where
  /-- The categorical root marginal $p_X(x) = \pi_x$ on $\{1, \dots, s\}$. -/
  marginalX : ℕ → ℝ
  /-- Strict positivity and normalization of `marginalX` on $\{1, \dots, s\}$ with $s \ge 2$. -/
  isCategorical_marginalX : IsCategoricalDist s marginalX
  /-- The directed edge weight $w$ on $X \to Y$. -/
  weight : ℝ
  /-- Nonvanishing of the edge weight $w \ne 0$. -/
  weight_ne_zero : weight ≠ 0

namespace ForwardBivarModel
variable {s : ℕ} {E : OneParamExpFamily}

/-- The forward conditional density $p_{Y \mid X}(y \mid x; \mathcal{M}_{X \to Y}) =
H(y) \exp(\eta(wx) T(y) - a(\eta(wx)))$ of $Y$ given $X = x$. -/
noncomputable def condY (M : ForwardBivarModel s E) (x : ℕ) (y : ℝ) : ℝ :=
  E.condDensity (M.weight * (x : ℝ)) y

/-- Definitional unfolding of `ForwardBivarModel.condY`. -/
lemma condY_def (M : ForwardBivarModel s E) (x : ℕ) (y : ℝ) :
    M.condY x y = E.condDensity (M.weight * (x : ℝ)) y := rfl

/-- Evaluation of `ForwardBivarModel.condY`. -/
@[simp, grind =] theorem condY_apply (M : ForwardBivarModel s E) (x : ℕ) (y : ℝ) :
    M.condY x y = E.baseMeasure y * Real.exp (E.link (M.weight * (x : ℝ)) * E.suffStat y -
      E.logPartition (E.link (M.weight * (x : ℝ)))) := rfl

/-- Strict positivity of `M.condY x y` for every $y \in E.\mathrm{support}$. -/
theorem condY_pos (M : ForwardBivarModel s E) (x : ℕ) {y : ℝ} (hy : y ∈ E.support) :
    0 < M.condY x y := E.condDensity_pos (M.weight * (x : ℝ)) hy

/-- Measurability of `M.condY x`. -/
theorem measurable_condY (M : ForwardBivarModel s E) (x : ℕ) :
    Measurable (M.condY x) :=
  E.measurable_condDensity (M.weight * (x : ℝ))

/-- The forward joint distribution $p_{X, Y}(x, y) = \pi_x p_{Y \mid X}(y \mid x)$. -/
noncomputable def jointDist (M : ForwardBivarModel s E) (x : ℕ) (y : ℝ) : ℝ :=
  M.marginalX x * M.condY x y

/-- Definitional unfolding of `ForwardBivarModel.jointDist`. -/
lemma jointDist_def (M : ForwardBivarModel s E) (x : ℕ) (y : ℝ) :
    M.jointDist x y = M.marginalX x * M.condY x y := rfl

/-- Evaluation of `ForwardBivarModel.jointDist`. -/
@[simp, grind =] theorem jointDist_apply (M : ForwardBivarModel s E) (x : ℕ) (y : ℝ) :
    M.jointDist x y = M.marginalX x * M.condY x y := rfl

/-- Strict positivity of `M.jointDist x y` on $\{1, \dots, s\} \times E.\mathrm{support}$. -/
theorem jointDist_pos (M : ForwardBivarModel s E) {x : ℕ} (hx : x ∈ Finset.Icc 1 s)
    {y : ℝ} (hy : y ∈ E.support) : 0 < M.jointDist x y :=
  mul_pos (M.isCategorical_marginalX.pos hx) (M.condY_pos x hy)

/-- Measurability of `M.jointDist x`. -/
theorem measurable_jointDist (M : ForwardBivarModel s E) (x : ℕ) :
    Measurable (M.jointDist x) :=
  measurable_const.mul (M.measurable_condY x)

/-- The induced $Y$-marginal $p_Y(y; \mathcal{M}_{X \to Y}) = \sum_{x=1}^s p_{X, Y}(x, y)$. -/
noncomputable def marginalY (M : ForwardBivarModel s E) (y : ℝ) : ℝ :=
  ∑ x ∈ Finset.Icc 1 s, M.jointDist x y

/-- Definitional unfolding of `ForwardBivarModel.marginalY`. -/
lemma marginalY_def (M : ForwardBivarModel s E) (y : ℝ) :
    M.marginalY y = ∑ x ∈ Finset.Icc 1 s, M.jointDist x y := rfl

/-- Evaluation of `ForwardBivarModel.marginalY`. -/
@[simp, grind =] theorem marginalY_apply (M : ForwardBivarModel s E) (y : ℝ) :
    M.marginalY y = ∑ x ∈ Finset.Icc 1 s, M.jointDist x y := rfl

/-- Strict positivity of `M.marginalY y` for every $y \in E.\mathrm{support}$. -/
theorem marginalY_pos (M : ForwardBivarModel s E) {y : ℝ} (hy : y ∈ E.support) :
    0 < M.marginalY y := by
  have hs : 2 ≤ s := M.isCategorical_marginalX.two_le
  exact Finset.sum_pos (fun x hx ↦ M.jointDist_pos hx hy)
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩

/-- Measurability of `M.marginalY`. -/
theorem measurable_marginalY (M : ForwardBivarModel s E) :
    Measurable M.marginalY :=
  Finset.measurable_sum (Finset.Icc 1 s) fun x _ ↦ M.measurable_jointDist x

/-- Unit Lebesgue integral of `M.marginalY` on `(E.support, E.domMeasure)`. -/
theorem lintegral_marginalY_eq_one (M : ForwardBivarModel s E) :
    (∫⁻ y in E.support, ENNReal.ofReal (M.marginalY y) ∂E.domMeasure) = 1 := by
  have hcongr :
      Set.EqOn (fun y ↦ ENNReal.ofReal (M.marginalY y))
        (fun y ↦ ∑ x ∈ Finset.Icc 1 s,
          ENNReal.ofReal (M.marginalX x) * ENNReal.ofReal (M.condY x y)) E.support := by
    intro y hy
    dsimp only
    rw [marginalY_def, ENNReal.ofReal_sum_of_nonneg fun x hx ↦ (M.jointDist_pos hx hy).le]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [jointDist_def, ENNReal.ofReal_mul (M.isCategorical_marginalX.pos hx).le]
  rw [setLIntegral_congr_fun E.measurableSet_support hcongr,
    lintegral_finsetSum (Finset.Icc 1 s)
      (f := fun x y ↦ ENNReal.ofReal (M.marginalX x) * ENNReal.ofReal (M.condY x y))
      fun x _ ↦ by have := M.measurable_condY x; fun_prop]
  have hterm :
      ∀ x ∈ Finset.Icc 1 s,
        (∫⁻ y in E.support,
          ENNReal.ofReal (M.marginalX x) * ENNReal.ofReal (M.condY x y) ∂E.domMeasure) =
          ENNReal.ofReal (M.marginalX x) := by
    intro x _
    rw [lintegral_const_mul _ (by have := M.measurable_condY x; fun_prop)]
    simp_rw [condY_def]
    rw [(E.isProbDensityOn_condDensity (M.weight * (x : ℝ))).lintegral_eq_one, mul_one]
  rw [Finset.sum_congr rfl hterm,
    ← ENNReal.ofReal_sum_of_nonneg fun x hx ↦ (M.isCategorical_marginalX.pos hx).le,
    M.isCategorical_marginalX.sum_eq_one, ENNReal.ofReal_one]

/-- The induced $Y$-marginal `M.marginalY` is a normalized probability density on
`(E.support, E.domMeasure)`. -/
theorem isProbDensityOn_marginalY (M : ForwardBivarModel s E) :
    IsProbDensityOn E.support E.domMeasure M.marginalY :=
  ⟨M.measurable_marginalY, fun _ hy ↦ M.marginalY_pos hy, M.lintegral_marginalY_eq_one⟩

/-- The posterior conditional $p_{X \mid Y}(x \mid y) = p_{X, Y}(x, y) / p_Y(y)$. -/
noncomputable def condX (M : ForwardBivarModel s E) (x : ℕ) (y : ℝ) : ℝ :=
  M.jointDist x y / M.marginalY y

/-- Definitional unfolding of `ForwardBivarModel.condX`. -/
lemma condX_def (M : ForwardBivarModel s E) (x : ℕ) (y : ℝ) :
    M.condX x y = M.jointDist x y / M.marginalY y := rfl

/-- Evaluation of `ForwardBivarModel.condX`. -/
@[simp, grind =] theorem condX_apply (M : ForwardBivarModel s E) (x : ℕ) (y : ℝ) :
    M.condX x y = M.jointDist x y / M.marginalY y := rfl

/-- Strict positivity of `M.condX x y` on $\{1, \dots, s\} \times E.\mathrm{support}$. -/
theorem condX_pos (M : ForwardBivarModel s E) {x : ℕ} (hx : x ∈ Finset.Icc 1 s)
    {y : ℝ} (hy : y ∈ E.support) : 0 < M.condX x y :=
  div_pos (M.jointDist_pos hx hy) (M.marginalY_pos hy)

/-- For every $y \in E.\mathrm{support}$, `M.condX x y` sums to $1$ over $x \in \{1, \dots, s\}$. -/
theorem sum_condX (M : ForwardBivarModel s E) {y : ℝ} (hy : y ∈ E.support) :
    ∑ x ∈ Finset.Icc 1 s, M.condX x y = 1 := by
  simp only [condX_def, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← marginalY_def, mul_inv_cancel₀ (M.marginalY_pos hy).ne']

/-- Product rule $p_{X \mid Y}(x \mid y) p_Y(y) = p_{X, Y}(x, y)$ for $y \in E.\mathrm{support}$. -/
theorem condX_mul_marginalY (M : ForwardBivarModel s E) (x : ℕ) {y : ℝ} (hy : y ∈ E.support) :
    M.condX x y * M.marginalY y = M.jointDist x y :=
  div_mul_cancel₀ (M.jointDist x y) (M.marginalY_pos hy).ne'

/-- Bayes' rule expression for the forward posterior conditional $p_{X \mid Y}(x \mid y;
\mathcal{M}_{X \to Y})$ obtained by canceling the positive base measure $H(y) > 0$. -/
theorem condX_eq_bayes_ratio (M : ForwardBivarModel s E) (x : ℕ) {y : ℝ} (hy : y ∈ E.support) :
    M.condX x y =
      (M.marginalX x * Real.exp (E.link (M.weight * (x : ℝ)) * E.suffStat y -
        E.logPartition (E.link (M.weight * (x : ℝ))))) /
      (∑ x' ∈ Finset.Icc 1 s, M.marginalX x' *
        Real.exp (E.link (M.weight * (x' : ℝ)) * E.suffStat y -
          E.logPartition (E.link (M.weight * (x' : ℝ))))) := by
  rw [condX_def, marginalY_def]
  have hH : E.baseMeasure y ≠ 0 := (E.baseMeasure_pos y hy).ne'
  have hnum : M.jointDist x y = E.baseMeasure y * (M.marginalX x *
      Real.exp (E.link (M.weight * (x : ℝ)) * E.suffStat y -
        E.logPartition (E.link (M.weight * (x : ℝ))))) := by
    rw [jointDist_def, condY_apply]; ring
  have hden : (∑ x' ∈ Finset.Icc 1 s, M.jointDist x' y) = E.baseMeasure y *
      (∑ x' ∈ Finset.Icc 1 s, M.marginalX x' *
        Real.exp (E.link (M.weight * (x' : ℝ)) * E.suffStat y -
          E.logPartition (E.link (M.weight * (x' : ℝ))))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    rw [jointDist_def, condY_apply]; ring
  rw [hnum, hden, mul_div_mul_left _ _ hH]

end ForwardBivarModel

/-- In any forward bivariate model `M : ForwardBivarModel s E`, the posterior conditional
distribution `M.condX` is a one-parameter exponential family on $\{1, \dots, s\}$ indexed by
$y \in E.\mathrm{support}$. -/
theorem isOneParamExpFamilyOn_forwardCondX {s : ℕ} {E : OneParamExpFamily}
    (M : ForwardBivarModel s E) : IsOneParamExpFamilyOn s E.support M.condX := by
  let h : ℕ → ℝ := fun x ↦
    M.marginalX x * Real.exp (-E.logPartition (E.link (M.weight * (x : ℝ))))
  let T : ℕ → ℝ := fun x ↦ E.link (M.weight * (x : ℝ))
  let θ : ℝ → ℝ := E.suffStat
  let A : ℝ → ℝ := fun t ↦ Real.log (∑ x' ∈ Finset.Icc 1 s, h x' * Real.exp (t * T x'))
  refine ⟨h, T, θ, A, fun x hx ↦ mul_pos (M.isCategorical_marginalX.pos hx) (Real.exp_pos _), ?_⟩
  intro x _ y hy
  have hterm : ∀ x' : ℕ, h x' * Real.exp (θ y * T x') = M.marginalX x' *
      Real.exp (E.link (M.weight * (x' : ℝ)) * E.suffStat y -
        E.logPartition (E.link (M.weight * (x' : ℝ)))) := by
    intro x'; dsimp only [h, T, θ]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hsum_pos : 0 < ∑ x' ∈ Finset.Icc 1 s, h x' * Real.exp (θ y * T x') := by
    have hs : 2 ≤ s := M.isCategorical_marginalX.two_le
    refine Finset.sum_pos (fun x' hx' ↦ ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    exact mul_pos (mul_pos (M.isCategorical_marginalX.pos hx') (Real.exp_pos _)) (Real.exp_pos _)
  have hA : Real.exp (θ y * T x - A (θ y)) =
      Real.exp (θ y * T x) / (∑ x' ∈ Finset.Icc 1 s, h x' * Real.exp (θ y * T x')) := by
    dsimp only [A]; rw [Real.exp_sub, Real.exp_log hsum_pos]
  rw [hA, ← mul_div_assoc, hterm x, M.condX_eq_bayes_ratio x hy]
  congr 1
  exact Finset.sum_congr rfl fun x' _ ↦ (hterm x').symm

/-- The forward model class $\mathcal{M}_{X \to Y}$ of joint distributions on
$\{1, \dots, s\} \times E.\mathrm{support}$ induced by `ForwardBivarModel s E`. -/
def forwardModelSet (s : ℕ) (E : OneParamExpFamily) : Set (ℕ → ℝ → ℝ) :=
  {P | ∃ M : ForwardBivarModel s E,
    ∀ x ∈ Finset.Icc 1 s, ∀ y ∈ E.support, P x y = M.jointDist x y}

/-- Definitional unfolding of `forwardModelSet`. -/
lemma forwardModelSet_def (s : ℕ) (E : OneParamExpFamily) :
    forwardModelSet s E = {P | ∃ M : ForwardBivarModel s E,
      ∀ x ∈ Finset.Icc 1 s, ∀ y ∈ E.support, P x y = M.jointDist x y} := rfl

/-- Membership characterization for `forwardModelSet`. -/
@[simp, grind =] theorem mem_forwardModelSet_iff {s : ℕ} {E : OneParamExpFamily} {P : ℕ → ℝ → ℝ} :
    P ∈ forwardModelSet s E ↔ ∃ M : ForwardBivarModel s E,
      ∀ x ∈ Finset.Icc 1 s, ∀ y ∈ E.support, P x y = M.jointDist x y := .rfl

/-- The joint distribution `M.jointDist` belongs to `forwardModelSet s E`. -/
theorem ForwardBivarModel.jointDist_mem_forwardModelSet {s : ℕ} {E : OneParamExpFamily}
    (M : ForwardBivarModel s E) : M.jointDist ∈ forwardModelSet s E :=
  ⟨M, fun _ _ _ _ ↦ rfl⟩

/-- A reverse bivariate model $\mathcal{M}_{Y \to X}$ in which the root node $Y$ has a normalized,
strictly positive marginal probability density or mass function on `(Y, μ)` (`IsProbDensityOn Y μ
marginalY`) and $X \mid Y = y$ follows the $s$-category ordered-logit conditional model with
strictly ordered cutpoints $\gamma$ and weight $v \ne 0$. -/
structure ReverseBivarModel (s : ℕ) (Y : Set ℝ) (μ : Measure ℝ) where
  /-- The root marginal density or probability mass function $p_Y(y; \mathcal{M}_{Y \to X})$. -/
  marginalY : ℝ → ℝ
  /-- Measurability, strict positivity on `Y`, and unit normalization of `marginalY` with respect to
  `μ`. -/
  isProbDensity_marginalY : IsProbDensityOn Y μ marginalY
  /-- The cutpoint sequence $\gamma : \mathbb{N} \to \mathbb{R}$. -/
  cutpoints : ℕ → ℝ
  /-- Strict ordering $\gamma_1 < \dots < \gamma_{s-1}$ of the cutpoints with $s \ge 2$. -/
  isOrdered_cutpoints : IsOrderedCutpoints s cutpoints
  /-- The directed edge weight $v$ on $Y \to X$. -/
  weight : ℝ
  /-- Nonvanishing of the edge weight $v \ne 0$. -/
  weight_ne_zero : weight ≠ 0

namespace ReverseBivarModel
variable {s : ℕ} {Y : Set ℝ} {μ : Measure ℝ}

/-- Strict positivity of `M.marginalY` on the support `Y`. -/
theorem marginalY_pos (M : ReverseBivarModel s Y μ) {y : ℝ} (hy : y ∈ Y) :
    0 < M.marginalY y :=
  M.isProbDensity_marginalY.pos hy

/-- Unit Lebesgue integral `∫⁻ y in Y, ENNReal.ofReal (M.marginalY y) ∂μ = 1` of `M.marginalY`. -/
theorem lintegral_marginalY_eq_one (M : ReverseBivarModel s Y μ) :
    (∫⁻ y in Y, ENNReal.ofReal (M.marginalY y) ∂μ) = 1 :=
  M.isProbDensity_marginalY.lintegral_eq_one

/-- The reverse conditional $p_{X \mid Y}(x \mid y; \mathcal{M}_{Y \to X}) =
\sigma(\gamma_x - vy) - \sigma(\gamma_{x-1} - vy)$. -/
noncomputable def condX (M : ReverseBivarModel s Y μ) (x : ℕ) (y : ℝ) : ℝ :=
  orderedLogitCondProb s M.cutpoints M.weight y x

/-- Definitional unfolding of `ReverseBivarModel.condX`. -/
lemma condX_def (M : ReverseBivarModel s Y μ) (x : ℕ) (y : ℝ) :
    M.condX x y = orderedLogitCondProb s M.cutpoints M.weight y x := rfl

/-- Evaluation of `ReverseBivarModel.condX`. -/
@[simp, grind =] theorem condX_apply (M : ReverseBivarModel s Y μ) (x : ℕ) (y : ℝ) :
    M.condX x y = orderedLogitCondProb s M.cutpoints M.weight y x := rfl

/-- Strict positivity of `M.condX x y` for $x \in \{1, \dots, s\}$ and $y \in \mathbb{R}$. -/
theorem condX_pos (M : ReverseBivarModel s Y μ) {x : ℕ} (hx : x ∈ Finset.Icc 1 s) (y : ℝ) :
    0 < M.condX x y := orderedLogitCondProb_pos M.isOrdered_cutpoints M.weight y hx

/-- The reverse conditional probabilities `M.condX x y` sum to $1$ over $x \in \{1, \dots, s\}$. -/
theorem sum_condX (M : ReverseBivarModel s Y μ) (y : ℝ) :
    ∑ x ∈ Finset.Icc 1 s, M.condX x y = 1 :=
  sum_orderedLogitCondProb (by linarith [M.isOrdered_cutpoints.two_le]) M.cutpoints M.weight y

/-- The reverse joint distribution $p_{X, Y}(x, y) = p_Y(y) p_{X \mid Y}(x \mid y)$. -/
noncomputable def jointDist (M : ReverseBivarModel s Y μ) (x : ℕ) (y : ℝ) : ℝ :=
  M.marginalY y * M.condX x y

/-- Definitional unfolding of `ReverseBivarModel.jointDist`. -/
lemma jointDist_def (M : ReverseBivarModel s Y μ) (x : ℕ) (y : ℝ) :
    M.jointDist x y = M.marginalY y * M.condX x y := rfl

/-- Evaluation of `ReverseBivarModel.jointDist`. -/
@[simp, grind =] theorem jointDist_apply (M : ReverseBivarModel s Y μ) (x : ℕ) (y : ℝ) :
    M.jointDist x y = M.marginalY y * M.condX x y := rfl

/-- Strict positivity of `M.jointDist x y` on $\{1, \dots, s\} \times Y$. -/
theorem jointDist_pos (M : ReverseBivarModel s Y μ) {x : ℕ} (hx : x ∈ Finset.Icc 1 s)
    {y : ℝ} (hy : y ∈ Y) : 0 < M.jointDist x y :=
  mul_pos (M.marginalY_pos hy) (M.condX_pos hx y)

/-- Summing `M.jointDist x y` over $x \in \{1, \dots, s\}$ recovers `M.marginalY y`. -/
theorem sum_jointDist_eq_marginalY (M : ReverseBivarModel s Y μ) (y : ℝ) :
    ∑ x ∈ Finset.Icc 1 s, M.jointDist x y = M.marginalY y := by
  simp only [jointDist_def, ← Finset.mul_sum, M.sum_condX y, mul_one]

/-- Dividing `M.jointDist x y` by `M.marginalY y` for $y \in Y$ recovers `M.condX x y`. -/
theorem jointDist_div_marginalY_eq_condX (M : ReverseBivarModel s Y μ) (x : ℕ)
    {y : ℝ} (hy : y ∈ Y) : M.jointDist x y / M.marginalY y = M.condX x y :=
  mul_div_cancel_left₀ (M.condX x y) (M.marginalY_pos hy).ne'

/-- Dividing `M.jointDist x y` by its sum over $x' \in \{1, \dots, s\}$ recovers `M.condX x y`. -/
theorem jointDist_div_sum_eq_condX (M : ReverseBivarModel s Y μ) (x : ℕ)
    {y : ℝ} (hy : y ∈ Y) :
    M.jointDist x y / (∑ x' ∈ Finset.Icc 1 s, M.jointDist x' y) = M.condX x y := by
  rw [M.sum_jointDist_eq_marginalY y, M.jointDist_div_marginalY_eq_condX x hy]

end ReverseBivarModel

/-- The reverse model class $\mathcal{M}_{Y \to X}$ of joint distributions on
$\{1, \dots, s\} \times Y$ induced by `ReverseBivarModel s Y μ`. -/
def reverseModelSet (s : ℕ) (Y : Set ℝ) (μ : Measure ℝ) : Set (ℕ → ℝ → ℝ) :=
  {Q | ∃ M : ReverseBivarModel s Y μ,
    ∀ x ∈ Finset.Icc 1 s, ∀ y ∈ Y, Q x y = M.jointDist x y}

/-- Definitional unfolding of `reverseModelSet`. -/
lemma reverseModelSet_def (s : ℕ) (Y : Set ℝ) (μ : Measure ℝ) :
    reverseModelSet s Y μ = {Q | ∃ M : ReverseBivarModel s Y μ,
      ∀ x ∈ Finset.Icc 1 s, ∀ y ∈ Y, Q x y = M.jointDist x y} := rfl

/-- Membership characterization for `reverseModelSet`. -/
@[simp, grind =] theorem mem_reverseModelSet_iff {s : ℕ} {Y : Set ℝ} {μ : Measure ℝ}
    {Q : ℕ → ℝ → ℝ} :
    Q ∈ reverseModelSet s Y μ ↔ ∃ M : ReverseBivarModel s Y μ,
      ∀ x ∈ Finset.Icc 1 s, ∀ y ∈ Y, Q x y = M.jointDist x y := .rfl

/-- The joint distribution `M.jointDist` belongs to `reverseModelSet s Y μ`. -/
theorem ReverseBivarModel.jointDist_mem_reverseModelSet {s : ℕ} {Y : Set ℝ} {μ : Measure ℝ}
    (M : ReverseBivarModel s Y μ) : M.jointDist ∈ reverseModelSet s Y μ :=
  ⟨M, fun _ _ _ _ ↦ rfl⟩

/-- The conditional log-odds-ratio
$R(y, u, x; \mathcal{M}) = \log(p_{X \mid Y}(u \mid y) / p_{X \mid Y}(x \mid y))$. -/
noncomputable def condLogOddsRatio (pCond : ℕ → ℝ → ℝ) (y : ℝ) (u x : ℕ) : ℝ :=
  Real.log (pCond u y / pCond x y)

/-- Definitional unfolding of `condLogOddsRatio`. -/
lemma condLogOddsRatio_def (pCond : ℕ → ℝ → ℝ) (y : ℝ) (u x : ℕ) :
    condLogOddsRatio pCond y u x = Real.log (pCond u y / pCond x y) := rfl

/-- Evaluation of `condLogOddsRatio`. -/
@[simp, grind =] theorem condLogOddsRatio_apply (pCond : ℕ → ℝ → ℝ) (y : ℝ) (u x : ℕ) :
    condLogOddsRatio pCond y u x = Real.log (pCond u y / pCond x y) := rfl

/-- Self-comparison conditional log-odds-ratio $R(y, x, x) = \log(p(x \mid y) / p(x \mid y)) = 0$
when $p(x \mid y) \ne 0$. -/
theorem condLogOddsRatio_self {pCond : ℕ → ℝ → ℝ} {y : ℝ} {x : ℕ}
    (h : pCond x y ≠ 0) : condLogOddsRatio pCond y x x = 0 := by
  rw [condLogOddsRatio_def, div_self h, Real.log_one]

/-- For any conditional obtained by normalizing a joint distribution $P(x, y)$ by $p_Y(y) \ne 0$,
the conditional log-odds-ratio equals the joint log-ratio $\log(P(u, y) / P(x, y))$. -/
theorem condLogOddsRatio_div_eq_log_div (P : ℕ → ℝ → ℝ) (pY : ℝ → ℝ) {y : ℝ}
    (hpY : pY y ≠ 0) (u x : ℕ) :
    condLogOddsRatio (fun x' y' ↦ P x' y' / pY y') y u x = Real.log (P u y / P x y) := by
  rw [condLogOddsRatio_def, div_div_div_cancel_right₀ hpY]

/-- In a forward bivariate model `M`, `condLogOddsRatio M.condX y u x` at $y \in E.\mathrm{support}$
equals the joint log-ratio $\log(M.\mathrm{jointDist}\ u\ y / M.\mathrm{jointDist}\ x\ y)$. -/
theorem ForwardBivarModel.condLogOddsRatio_eq_log_jointDist_div {s : ℕ} {E : OneParamExpFamily}
    (M : ForwardBivarModel s E) {y : ℝ} (hy : y ∈ E.support) (u x : ℕ) :
    condLogOddsRatio M.condX y u x = Real.log (M.jointDist u y / M.jointDist x y) :=
  condLogOddsRatio_div_eq_log_div M.jointDist M.marginalY (M.marginalY_pos hy).ne' u x

/-- If a forward model `M` and a reverse model `N` induce the same joint distribution on
$\{1, \dots, s\} \times E.\mathrm{support}$, then their $Y$-marginals agree. -/
theorem marginalY_eq_of_jointDist_eq {s : ℕ} {E : OneParamExpFamily} {μ : Measure ℝ}
    (M : ForwardBivarModel s E) (N : ReverseBivarModel s E.support μ)
    (hJ : ∀ x ∈ Finset.Icc 1 s, ∀ y ∈ E.support, M.jointDist x y = N.jointDist x y)
    {y : ℝ} (hy : y ∈ E.support) : M.marginalY y = N.marginalY y := by
  rw [M.marginalY_def, ← N.sum_jointDist_eq_marginalY y]
  exact Finset.sum_congr rfl fun x hx ↦ hJ x hx y hy

/-- If a forward model `M` and a reverse model `N` induce the same joint distribution on
$\{1, \dots, s\} \times E.\mathrm{support}$, then their $X \mid Y$ conditionals agree. -/
theorem condX_eq_of_jointDist_eq {s : ℕ} {E : OneParamExpFamily} {μ : Measure ℝ}
    (M : ForwardBivarModel s E) (N : ReverseBivarModel s E.support μ)
    (hJ : ∀ x ∈ Finset.Icc 1 s, ∀ y ∈ E.support, M.jointDist x y = N.jointDist x y)
    {x : ℕ} (hx : x ∈ Finset.Icc 1 s) {y : ℝ} (hy : y ∈ E.support) :
    M.condX x y = N.condX x y := by
  rw [M.condX_def, hJ x hx y hy, marginalY_eq_of_jointDist_eq M N hJ hy,
    N.jointDist_div_marginalY_eq_condX x hy]

/-- If a forward model `M` and a reverse model `N` induce the same joint distribution on
$\{1, \dots, s\} \times E.\mathrm{support}$, then their conditional log-odds-ratios coincide. -/
theorem condLogOddsRatio_eq_of_jointDist_eq {s : ℕ} {E : OneParamExpFamily} {μ : Measure ℝ}
    (M : ForwardBivarModel s E) (N : ReverseBivarModel s E.support μ)
    (hJ : ∀ x ∈ Finset.Icc 1 s, ∀ y ∈ E.support, M.jointDist x y = N.jointDist x y)
    {u x : ℕ} (hu : u ∈ Finset.Icc 1 s) (hx : x ∈ Finset.Icc 1 s)
    {y : ℝ} (hy : y ∈ E.support) :
    condLogOddsRatio M.condX y u x = condLogOddsRatio N.condX y u x := by
  rw [condLogOddsRatio_def, condLogOddsRatio_def,
    condX_eq_of_jointDist_eq M N hJ hu hy, condX_eq_of_jointDist_eq M N hJ hx hy]

end BivariateModels

/-! ### 2. Affineness of the Forward Log-Odds-Ratio in the Sufficient Statistic -/

section ForwardAffineLogOdds

/-- The slope $\alpha_{u, x} = \eta(w u) - \eta(w x)$ of the forward conditional log-odds-ratio
between categories $u$ and $x$ with respect to the sufficient statistic $T(y)$. -/
def forwardLogOddsSlope (E : OneParamExpFamily) (w : ℝ) (u x : ℕ) : ℝ :=
  E.link (w * (u : ℝ)) - E.link (w * (x : ℝ))

/-- Definitional unfolding of `forwardLogOddsSlope`. -/
lemma forwardLogOddsSlope_def (E : OneParamExpFamily) (w : ℝ) (u x : ℕ) :
    forwardLogOddsSlope E w u x = E.link (w * (u : ℝ)) - E.link (w * (x : ℝ)) := rfl

/-- Evaluation of `forwardLogOddsSlope`. -/
@[simp, grind =] theorem forwardLogOddsSlope_apply (E : OneParamExpFamily) (w : ℝ) (u x : ℕ) :
    forwardLogOddsSlope E w u x = E.link (w * (u : ℝ)) - E.link (w * (x : ℝ)) := rfl

/-- The intercept $\beta_{u, x} = a(\eta(wx)) - a(\eta(wu)) + \log(\pi_u / \pi_x)$ of the forward
conditional log-odds-ratio between categories $u$ and $x$. -/
noncomputable def forwardLogOddsIntercept (s : ℕ) (E : OneParamExpFamily)
    (M : ForwardBivarModel s E) (u x : ℕ) : ℝ :=
  E.logPartition (E.link (M.weight * (x : ℝ))) -
    E.logPartition (E.link (M.weight * (u : ℝ))) + Real.log (M.marginalX u / M.marginalX x)

/-- Definitional unfolding of `forwardLogOddsIntercept`. -/
lemma forwardLogOddsIntercept_def (s : ℕ) (E : OneParamExpFamily)
    (M : ForwardBivarModel s E) (u x : ℕ) :
    forwardLogOddsIntercept s E M u x = E.logPartition (E.link (M.weight * (x : ℝ))) -
      E.logPartition (E.link (M.weight * (u : ℝ))) + Real.log (M.marginalX u / M.marginalX x) := rfl

/-- Evaluation of `forwardLogOddsIntercept`. -/
@[simp, grind =] theorem forwardLogOddsIntercept_apply (s : ℕ) (E : OneParamExpFamily)
    (M : ForwardBivarModel s E) (u x : ℕ) :
    forwardLogOddsIntercept s E M u x = E.logPartition (E.link (M.weight * (x : ℝ))) -
      E.logPartition (E.link (M.weight * (u : ℝ))) + Real.log (M.marginalX u / M.marginalX x) := rfl

/-- For nonzero edge weight $w \ne 0$ and distinct categories $u \ne x$, the forward log-odds slope
$\alpha_{u, x} = \eta(wu) - \eta(wx)$ is nonzero. -/
theorem forwardLogOddsSlope_ne_zero (E : OneParamExpFamily) {w : ℝ} (hw : w ≠ 0)
    {u x : ℕ} (hux : u ≠ x) : forwardLogOddsSlope E w u x ≠ 0 :=
  E.isStrictlyMonotone_link.sub_ne_zero ((mul_right_injective₀ hw).ne (Nat.cast_injective.ne hux))

/-- For $s \ge 3$ and nonzero weight $w \ne 0$, the extreme adjacent forward log-odds slopes
$\alpha_{2, 1}$ and $\alpha_{s, s-1}$ have the same strict sign. -/
theorem forwardLogOddsSlope_two_one_mul_last_pos {s : ℕ} (E : OneParamExpFamily) {w : ℝ}
    (hs : 3 ≤ s) (hw : w ≠ 0) :
    0 < forwardLogOddsSlope E w 2 1 * forwardLogOddsSlope E w s (s - 1) := by
  rw [forwardLogOddsSlope_def, forwardLogOddsSlope_def]
  exact E.isStrictlyMonotone_link.mul_sub_pos hw (by norm_num) (Nat.cast_lt.mpr (by omega))

/-- Helper deriving `0 < b / a` from `0 < a * b`. -/
private lemma div_pos_of_mul_pos {a b : ℝ} (h : 0 < a * b) : 0 < b / a := by
  rcases mul_pos_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact div_pos hb ha
  · exact div_pos_of_neg_of_neg hb ha

/-- For $s \ge 3$ and nonzero weight $w \ne 0$, the ratio $\alpha_{s, s-1} / \alpha_{2, 1}$ of the
extreme adjacent forward log-odds slopes is strictly positive. -/
theorem forwardLogOddsSlope_last_div_two_one_pos {s : ℕ} (E : OneParamExpFamily) {w : ℝ}
    (hs : 3 ≤ s) (hw : w ≠ 0) :
    0 < forwardLogOddsSlope E w s (s - 1) / forwardLogOddsSlope E w 2 1 :=
  div_pos_of_mul_pos (forwardLogOddsSlope_two_one_mul_last_pos E hs hw)

/-- In the forward bivariate model $\mathcal{M}_{X \to Y}$, for all categories
$u, x \in \{1, \dots, s\}$ and every $y \in E.\mathrm{support}$, the conditional log-odds-ratio
$R(y, u, x; \mathcal{M}_{X \to Y})$ is affine in the sufficient statistic $T(y)$:
$R(y, u, x; \mathcal{M}_{X \to Y}) = \alpha_{u, x} T(y) + \beta_{u, x}$. -/
theorem forward_condLogOddsRatio_eq_affine {s : ℕ} {E : OneParamExpFamily}
    (M : ForwardBivarModel s E) {u x : ℕ}
    (hu : u ∈ Finset.Icc 1 s) (hx : x ∈ Finset.Icc 1 s) {y : ℝ} (hy : y ∈ E.support) :
    condLogOddsRatio M.condX y u x =
      forwardLogOddsSlope E M.weight u x * E.suffStat y +
        forwardLogOddsIntercept s E M u x := by
  rw [M.condLogOddsRatio_eq_log_jointDist_div hy u x]
  have hπu : 0 < M.marginalX u := M.isCategorical_marginalX.pos hu
  have hπx : 0 < M.marginalX x := M.isCategorical_marginalX.pos hx
  have hH : 0 < E.baseMeasure y := E.baseMeasure_pos y hy
  have hquot : M.jointDist u y / M.jointDist x y = (M.marginalX u / M.marginalX x) *
      (Real.exp (E.link (M.weight * (u : ℝ)) * E.suffStat y -
          E.logPartition (E.link (M.weight * (u : ℝ)))) /
        Real.exp (E.link (M.weight * (x : ℝ)) * E.suffStat y -
          E.logPartition (E.link (M.weight * (x : ℝ))))) := by
    rw [M.jointDist_def, M.jointDist_def, M.condY_apply, M.condY_apply]
    have hHx : E.baseMeasure y ≠ 0 := hH.ne'
    field_simp
  rw [hquot, ← Real.exp_sub, Real.log_mul (div_pos hπu hπx).ne' (Real.exp_pos _).ne',
    Real.log_exp, forwardLogOddsSlope_def, forwardLogOddsIntercept_def]
  ring

end ForwardAffineLogOdds

/-! ### 3. Closed Forms and Opposing Curvature of the Reverse Extreme Log-Odds-Ratios -/

section ReverseBoundsAndCurvature

/-- The constant $c_B = \log((e^{\gamma_2} - e^{\gamma_1}) / e^{\gamma_1})$ in the closed form of
the lower extreme reverse log-odds-ratio $B(y) = R(y, 2, 1; \mathcal{M}_{Y \to X})$. -/
noncomputable def revLowerConst (γ : ℕ → ℝ) : ℝ :=
  Real.log ((Real.exp (γ 2) - Real.exp (γ 1)) / Real.exp (γ 1))

/-- Definitional unfolding of `revLowerConst`. -/
lemma revLowerConst_def (γ : ℕ → ℝ) :
    revLowerConst γ = Real.log ((Real.exp (γ 2) - Real.exp (γ 1)) / Real.exp (γ 1)) := rfl

/-- The constant $c_U = \log(e^{\gamma_{s-2}} / (e^{\gamma_{s-1}} - e^{\gamma_{s-2}}))$ in the
closed form of $U(y) = R(y, s, s - 1; \mathcal{M}_{Y \to X})$. -/
noncomputable def revUpperConst (s : ℕ) (γ : ℕ → ℝ) : ℝ :=
  Real.log (Real.exp (γ (s - 2)) / (Real.exp (γ (s - 1)) - Real.exp (γ (s - 2))))

/-- Definitional unfolding of `revUpperConst`. -/
lemma revUpperConst_def (s : ℕ) (γ : ℕ → ℝ) :
    revUpperConst s γ =
      Real.log (Real.exp (γ (s - 2)) / (Real.exp (γ (s - 1)) - Real.exp (γ (s - 2)))) := rfl

/-- The real-line extension $\bar{B}(y) = c_B - \log(1 + e^{\gamma_2 - vy})$ of
$R(y, 2, 1; \mathcal{M}_{Y \to X})$. -/
noncomputable def revLowerLogOddsExt (γ : ℕ → ℝ) (v y : ℝ) : ℝ :=
  revLowerConst γ - Real.log (1 + Real.exp (γ 2 - v * y))

/-- Definitional unfolding of `revLowerLogOddsExt`. -/
lemma revLowerLogOddsExt_def (γ : ℕ → ℝ) (v y : ℝ) :
    revLowerLogOddsExt γ v y = revLowerConst γ - Real.log (1 + Real.exp (γ 2 - v * y)) := rfl

/-- Evaluation of `revLowerLogOddsExt`. -/
@[simp, grind =] theorem revLowerLogOddsExt_apply (γ : ℕ → ℝ) (v y : ℝ) :
    revLowerLogOddsExt γ v y = revLowerConst γ - Real.log (1 + Real.exp (γ 2 - v * y)) := rfl

/-- The real-line extension $\bar{U}(y) = c_U + \log(1 + e^{vy - \gamma_{s-2}})$ of
$R(y, s, s - 1; \mathcal{M}_{Y \to X})$. -/
noncomputable def revUpperLogOddsExt (s : ℕ) (γ : ℕ → ℝ) (v y : ℝ) : ℝ :=
  revUpperConst s γ + Real.log (1 + Real.exp (v * y - γ (s - 2)))

/-- Definitional unfolding of `revUpperLogOddsExt`. -/
lemma revUpperLogOddsExt_def (s : ℕ) (γ : ℕ → ℝ) (v y : ℝ) :
    revUpperLogOddsExt s γ v y =
      revUpperConst s γ + Real.log (1 + Real.exp (v * y - γ (s - 2))) := rfl

/-- Evaluation of `revUpperLogOddsExt`. -/
@[simp, grind =] theorem revUpperLogOddsExt_apply (s : ℕ) (γ : ℕ → ℝ) (v y : ℝ) :
    revUpperLogOddsExt s γ v y =
      revUpperConst s γ + Real.log (1 + Real.exp (v * y - γ (s - 2))) := rfl

/-- Closed-form identity for the lower extreme ordered-logit conditional log-odds-ratio:
$\log(p(2 \mid y) / p(1 \mid y)) = c_B - \log(1 + e^{\gamma_2 - vy})$. -/
theorem log_orderedLogitCondProb_two_div_one_eq_revLowerLogOddsExt {s : ℕ} {γ : ℕ → ℝ}
    (hs : 3 ≤ s) (hγ : IsOrderedCutpoints s γ) (v y : ℝ) :
    Real.log (orderedLogitCondProb s γ v y 2 / orderedLogitCondProb s γ v y 1) =
      revLowerLogOddsExt γ v y := by
  have h12 : γ 1 < γ 2 := hγ.lt_of_lt le_rfl Nat.one_lt_two (by omega)
  have hdiff : 0 < Real.exp (γ 2) - Real.exp (γ 1) := sub_pos.mpr (Real.exp_lt_exp.mpr h12)
  have he1 : 0 < Real.exp (γ 1) := Real.exp_pos (γ 1)
  have hez : 0 < Real.exp (v * y) := Real.exp_pos (v * y)
  have hsum1 : 0 < Real.exp (γ 1) + Real.exp (v * y) := by positivity
  have hsum2 : 0 < 1 + Real.exp (γ 2 - v * y) := by positivity
  have hexp_split :
      Real.exp (γ 2) + Real.exp (v * y) = Real.exp (v * y) * (1 + Real.exp (γ 2 - v * y)) := by
    rw [mul_add, mul_one, ← Real.exp_add]; ring_nf
  rw [orderedLogitCondProb_apply, orderedLogitCondProb_apply,
    orderedLogitProb_two_eq_exp_div hs, orderedLogitProb_one_eq_exp_div (by omega)]
  have hquot :
      (Real.exp (γ 2) - Real.exp (γ 1)) * Real.exp (v * y) /
          ((Real.exp (γ 1) + Real.exp (v * y)) * (Real.exp (γ 2) + Real.exp (v * y))) /
          (Real.exp (γ 1) / (Real.exp (γ 1) + Real.exp (v * y))) =
        ((Real.exp (γ 2) - Real.exp (γ 1)) / Real.exp (γ 1)) / (1 + Real.exp (γ 2 - v * y)) := by
    rw [hexp_split]; field_simp
  rw [hquot, Real.log_div (div_pos hdiff he1).ne' hsum2.ne',
     ← revLowerConst_def, revLowerLogOddsExt_def]

/-- Closed-form identity for the upper extreme ordered-logit conditional log-odds-ratio:
$\log(p(s \mid y) / p(s - 1 \mid y)) = c_U + \log(1 + e^{vy - \gamma_{s-2}})$. -/
theorem log_orderedLogitCondProb_last_div_pred_eq_revUpperLogOddsExt {s : ℕ} {γ : ℕ → ℝ}
    (hs : 3 ≤ s) (hγ : IsOrderedCutpoints s γ) (v y : ℝ) :
    Real.log (orderedLogitCondProb s γ v y s / orderedLogitCondProb s γ v y (s - 1)) =
      revUpperLogOddsExt s γ v y := by
  have hcut : γ (s - 2) < γ (s - 1) := hγ.lt_of_lt (by omega) (by omega) le_rfl
  have hdiff : 0 < Real.exp (γ (s - 1)) - Real.exp (γ (s - 2)) :=
    sub_pos.mpr (Real.exp_lt_exp.mpr hcut)
  have hes2 : 0 < Real.exp (γ (s - 2)) := Real.exp_pos (γ (s - 2))
  have hez : 0 < Real.exp (v * y) := Real.exp_pos (v * y)
  have hsum1 : 0 < Real.exp (γ (s - 1)) + Real.exp (v * y) := by positivity
  have hsum2 : 0 < 1 + Real.exp (v * y - γ (s - 2)) := by positivity
  have hexp_split : Real.exp (γ (s - 2)) + Real.exp (v * y) =
      Real.exp (γ (s - 2)) * (1 + Real.exp (v * y - γ (s - 2))) := by
    rw [mul_add, mul_one, ← Real.exp_add]; ring_nf
  rw [orderedLogitCondProb_apply, orderedLogitCondProb_apply,
    orderedLogitProb_last_eq_exp_div (by omega), orderedLogitProb_pred_last_eq_exp_div hs]
  have hquot :
      (Real.exp (v * y) / (Real.exp (γ (s - 1)) + Real.exp (v * y))) /
          ((Real.exp (γ (s - 1)) - Real.exp (γ (s - 2))) * Real.exp (v * y) /
            ((Real.exp (γ (s - 1)) + Real.exp (v * y)) *
              (Real.exp (γ (s - 2)) + Real.exp (v * y)))) =
        (Real.exp (γ (s - 2)) / (Real.exp (γ (s - 1)) - Real.exp (γ (s - 2)))) *
          (1 + Real.exp (v * y - γ (s - 2))) := by
    rw [hexp_split]; field_simp
  rw [hquot, Real.log_mul (div_pos hes2 hdiff).ne' hsum2.ne',
    ← revUpperConst_def, revUpperLogOddsExt_def]

/-- In a reverse bivariate model `M` with $s \ge 3$, $B(y) = R(y, 2, 1; \mathcal{M}_{Y \to X})$
equals `revLowerLogOddsExt M.cutpoints M.weight y`. -/
theorem reverse_lowerLogOdds_eq {s : ℕ} {Y : Set ℝ} {μ : Measure ℝ} (hs : 3 ≤ s)
    (M : ReverseBivarModel s Y μ) (y : ℝ) :
    condLogOddsRatio M.condX y 2 1 = revLowerLogOddsExt M.cutpoints M.weight y :=
  log_orderedLogitCondProb_two_div_one_eq_revLowerLogOddsExt hs M.isOrdered_cutpoints M.weight y

/-- In a reverse bivariate model `M` with $s \ge 3$, $U(y) = R(y, s, s - 1; \mathcal{M}_{Y \to X})$
equals `revUpperLogOddsExt s M.cutpoints M.weight y`. -/
theorem reverse_upperLogOdds_eq {s : ℕ} {Y : Set ℝ} {μ : Measure ℝ} (hs : 3 ≤ s)
    (M : ReverseBivarModel s Y μ) (y : ℝ) :
    condLogOddsRatio M.condX y s (s - 1) = revUpperLogOddsExt s M.cutpoints M.weight y :=
  log_orderedLogitCondProb_last_div_pred_eq_revUpperLogOddsExt hs M.isOrdered_cutpoints M.weight y

/-- Identity $\sigma(z)(1 - \sigma(z)) = e^z / (1 + e^z)^2$ for the sigmoid derivative. -/
private lemma sigmoid_mul_one_sub_sigmoid_eq (z : ℝ) :
    Real.sigmoid z * (1 - Real.sigmoid z) = Real.exp z / (1 + Real.exp z) ^ 2 := by
  rw [← Real.sigmoid_neg z, Real.sigmoid_def (-z), neg_neg, ← one_div, sigmoid_eq_exp_div,
    div_mul_div_comm, mul_one, sq]

/-- The first derivative of $\bar{B}(y) = \mathrm{revLowerLogOddsExt}\ \gamma\ v\ y$ is
$v \sigma(\gamma_2 - vy)$. -/
theorem hasDerivAt_revLowerLogOddsExt (γ : ℕ → ℝ) (v y : ℝ) :
    HasDerivAt (revLowerLogOddsExt γ v) (v * Real.sigmoid (γ 2 - v * y)) y := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (γ 2 - v * t))
      (Real.exp (γ 2 - v * y) * (-v)) y := by
    simpa using (((hasDerivAt_id y).const_mul v).const_sub (γ 2)).exp.const_add 1
  have hpos : 1 + Real.exp (γ 2 - v * y) ≠ 0 := by positivity
  have hsub : HasDerivAt (revLowerLogOddsExt γ v)
      (-(Real.exp (γ 2 - v * y) * (-v) / (1 + Real.exp (γ 2 - v * y)))) y :=
    (h1.log hpos).const_sub (revLowerConst γ)
  convert hsub using 1; rw [sigmoid_eq_exp_div]; ring

/-- Explicit first derivative formula for `revLowerLogOddsExt γ v`. -/
theorem deriv_revLowerLogOddsExt (γ : ℕ → ℝ) (v y : ℝ) :
    deriv (revLowerLogOddsExt γ v) y = v * Real.sigmoid (γ 2 - v * y) :=
  (hasDerivAt_revLowerLogOddsExt γ v y).deriv

/-- The first derivative of $\bar{U}(y) = \mathrm{revUpperLogOddsExt}\ s\ \gamma\ v\ y$ is
$v \sigma(vy - \gamma_{s-2})$. -/
theorem hasDerivAt_revUpperLogOddsExt (s : ℕ) (γ : ℕ → ℝ) (v y : ℝ) :
    HasDerivAt (revUpperLogOddsExt s γ v) (v * Real.sigmoid (v * y - γ (s - 2))) y := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (v * t - γ (s - 2)))
      (Real.exp (v * y - γ (s - 2)) * v) y := by
    simpa using (((hasDerivAt_id y).const_mul v).sub_const (γ (s - 2))).exp.const_add 1
  have hpos : 1 + Real.exp (v * y - γ (s - 2)) ≠ 0 := by positivity
  have hadd : HasDerivAt (revUpperLogOddsExt s γ v)
      (Real.exp (v * y - γ (s - 2)) * v / (1 + Real.exp (v * y - γ (s - 2)))) y :=
    (h1.log hpos).const_add (revUpperConst s γ)
  convert hadd using 1; rw [sigmoid_eq_exp_div]; ring

/-- Explicit first derivative formula for `revUpperLogOddsExt s γ v`. -/
theorem deriv_revUpperLogOddsExt (s : ℕ) (γ : ℕ → ℝ) (v y : ℝ) :
    deriv (revUpperLogOddsExt s γ v) y = v * Real.sigmoid (v * y - γ (s - 2)) :=
  (hasDerivAt_revUpperLogOddsExt s γ v y).deriv

/-- The second derivative of $\bar{B}(y) = \mathrm{revLowerLogOddsExt}\ \gamma\ v\ y$ with respect
to $y$ is $-v^2 e^{\gamma_2 - vy} / (1 + e^{\gamma_2 - vy})^2$. -/
theorem deriv2_revLowerLogOddsExt (γ : ℕ → ℝ) (v y : ℝ) :
    deriv (deriv (revLowerLogOddsExt γ v)) y =
      -(v ^ 2 * Real.exp (γ 2 - v * y) / (1 + Real.exp (γ 2 - v * y)) ^ 2) := by
  have hfun : deriv (revLowerLogOddsExt γ v) = fun t ↦ v * Real.sigmoid (γ 2 - v * t) := by
    ext t; exact deriv_revLowerLogOddsExt γ v t
  rw [hfun]
  have hinner : HasDerivAt (fun t : ℝ ↦ γ 2 - v * t) (-v) y := by
    simpa using ((hasDerivAt_id y).const_mul v).const_sub (γ 2)
  have hcomp := ((Real.hasDerivAt_sigmoid (γ 2 - v * y)).comp y hinner).const_mul v
  exact hcomp.deriv.trans (by rw [sigmoid_mul_one_sub_sigmoid_eq]; ring)

/-- For nonzero weight $v \ne 0$, the second derivative of $\bar{B}$ is strictly negative. -/
theorem deriv2_revLowerLogOddsExt_neg (γ : ℕ → ℝ) {v : ℝ} (hv : v ≠ 0) (y : ℝ) :
    deriv (deriv (revLowerLogOddsExt γ v)) y < 0 := by
  rw [deriv2_revLowerLogOddsExt, neg_lt_zero]; positivity

/-- The second derivative of $\bar{U}(y) = \mathrm{revUpperLogOddsExt}\ s\ \gamma\ v\ y$ with
respect to $y$ is $v^2 e^{vy - \gamma_{s-2}} / (1 + e^{vy - \gamma_{s-2}})^2$. -/
theorem deriv2_revUpperLogOddsExt (s : ℕ) (γ : ℕ → ℝ) (v y : ℝ) :
    deriv (deriv (revUpperLogOddsExt s γ v)) y =
      v ^ 2 * Real.exp (v * y - γ (s - 2)) / (1 + Real.exp (v * y - γ (s - 2))) ^ 2 := by
  have hfun : deriv (revUpperLogOddsExt s γ v) = fun t ↦ v * Real.sigmoid (v * t - γ (s - 2)) := by
    ext t; exact deriv_revUpperLogOddsExt s γ v t
  rw [hfun]
  have hinner : HasDerivAt (fun t : ℝ ↦ v * t - γ (s - 2)) v y := by
    simpa using ((hasDerivAt_id y).const_mul v).sub_const (γ (s - 2))
  have hcomp := ((Real.hasDerivAt_sigmoid (v * y - γ (s - 2))).comp y hinner).const_mul v
  exact hcomp.deriv.trans (by rw [sigmoid_mul_one_sub_sigmoid_eq]; ring)

/-- For nonzero weight $v \ne 0$, the second derivative of $\bar{U}$ is strictly positive. -/
theorem deriv2_revUpperLogOddsExt_pos (s : ℕ) (γ : ℕ → ℝ) {v : ℝ} (hv : v ≠ 0) (y : ℝ) :
    0 < deriv (deriv (revUpperLogOddsExt s γ v)) y := by
  rw [deriv2_revUpperLogOddsExt]; positivity

/-- For nonzero edge weight $v \ne 0$, $\bar{U}(y) = \mathrm{revUpperLogOddsExt}\ s\ \gamma\ v\ y$
is strictly convex on $\mathbb{R}$. -/
theorem strictConvexOn_revUpperLogOddsExt (s : ℕ) (γ : ℕ → ℝ) {v : ℝ} (hv : v ≠ 0) :
    StrictConvexOn ℝ Set.univ (revUpperLogOddsExt s γ v) := by
  have hdiff : Differentiable ℝ (revUpperLogOddsExt s γ v) :=
    fun y ↦ (hasDerivAt_revUpperLogOddsExt s γ v y).differentiableAt
  apply StrictMono.strictConvexOn_univ_of_deriv hdiff.continuous
  exact strictMono_of_deriv_pos (deriv2_revUpperLogOddsExt_pos s γ hv)

/-- For nonzero edge weight $v \ne 0$, $\bar{B}(y) = \mathrm{revLowerLogOddsExt}\ \gamma\ v\ y$ is
strictly concave on $\mathbb{R}$. -/
theorem strictConcaveOn_revLowerLogOddsExt (γ : ℕ → ℝ) {v : ℝ} (hv : v ≠ 0) :
    StrictConcaveOn ℝ Set.univ (revLowerLogOddsExt γ v) := by
  have hneg_convex : StrictConvexOn ℝ Set.univ (-revLowerLogOddsExt γ v) := by
    have hdiff : Differentiable ℝ (-revLowerLogOddsExt γ v) :=
      fun y ↦ (hasDerivAt_revLowerLogOddsExt γ v y).neg.differentiableAt
    apply StrictMono.strictConvexOn_univ_of_deriv hdiff.continuous
    apply strictMono_of_deriv_pos
    intro y
    have hd1 : deriv (-revLowerLogOddsExt γ v) = -deriv (revLowerLogOddsExt γ v) := by
      ext t; exact deriv.neg
    rw [hd1, deriv.neg, neg_pos]
    exact deriv2_revLowerLogOddsExt_neg γ hv y
  simpa using hneg_convex.neg

end ReverseBoundsAndCurvature

end Papers.arxiv_2609_17942
