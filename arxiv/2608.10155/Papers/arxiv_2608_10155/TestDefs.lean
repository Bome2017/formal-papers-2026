module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Kania, Abhinav Chakraborty, Edward
   Kennedy, Larry Wasserman, Sivaraman Balakrishnan, "Optimal Inference with Black-box
   Predictions", arXiv:2608.10155, https://arxiv.org/abs/2608.10155. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_10155.Defs

import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Geometric Quantities, Invariance Properties, and Test Procedures (`arXiv:2608.10155`)

This module defines the spherical-cap projection quantities, minimum-norm points, separation-curve
invariance properties, concrete test procedures ($\psi_{\chi^2}$, $\psi_{\mathrm{LR}}$,
$\psi_{\mathrm{CS}}$, $\psi_{\mathrm{Oracle}}$, $\psi_{\mathrm{Proj}}$,
$\psi_{\mathrm{Proj}^\perp}$, $\psi_{\mathrm{Int}}$, and their Bonferroni aggregations), and
extended-real sample-complexity rate expressions from Sections 3–5 of `arXiv:2608.10155`, proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_10155.coordLowerBound`, `coordLowerBoundPos`, `coordLowerVec`,
  `coordLowerPosVec`: alignment lower bounds $A_i(\epsilon, r)$ and $A_{i,+}(\epsilon, r)$.
* `Papers.arxiv_2608_10155.minProjNorm`, `worstCosineSim`, `closestBallPoint`,
  `closestAltPoint`, `minProjVec`, `minIntrinsicProjNormSqSphere`, `minIntrinsicProjNormSqAlt`,
  `minIntrinsicProjNormSqBall`, `looseIntrinsicGamma`: spherical-cap and alternative-set projection
  extrema.
* `Papers.arxiv_2608_10155.HasSameSeparationForEquivAccuracies`,
  `HasLooseSameSeparationForEquivAccuracies`, `HasIntrinsicSameSeparation`: invariance properties
  for separation curves.
* `Papers.arxiv_2608_10155.chiSqTest`, `likelihoodRatioTest`, `worstCosineTest`, `oracleTest`,
  `projTest`, `orthProjTest`, `adaptiveStdProjTest`, `intrinsicProjTest`,
  `adaptiveIntrinsicProjTest`: test procedures.
* `Papers.arxiv_2608_10155.oracleCapRate`, `orthAdaptiveCapRate`, `stdProjAdaptiveCapRate`,
  `intrinsicAdaptiveRateAlt`, `intrinsicAdaptiveCapRateSphere`, `looseIntrinsicCapRate`:
  extended-real sample-complexity rates.

## Source correspondence

* `guess.tex` (`arXiv:2608.10155`):
  - `\label{eq:theta_star}`,
    `\label{eq:worst_correlation}`
  - `\label{property:separation_curve_orthogonal_predictions}`,
    `\label{property:separation_curve_arbitary_predictions}`
  - `\label{eq:chi_squared_test}`, `\label{eq:bonferroni_test_with_intrinsic_projection}`

## Formalization Notes

Both the spherical-boundary intrinsic quantity `minIntrinsicProjNormSqSphere`
($\tilde{\gamma}_*^2(\epsilon, r)$) and the full-alternative quantity `minIntrinsicProjNormSqAlt`
($\tilde{\gamma}_{\mathrm{alt},*}^2(\epsilon, r)$), as well as `closestBallPoint` and
`closestAltPoint`, are defined here; see `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_10155

open MeasureTheory ProbabilityTheory Metric Set Submodule Real
open scoped ENNReal NNReal Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### 1. Projection Lower Bounds, Closest Points, and Invariance Properties -/

/-- Coordinate alignment threshold $A_i(\epsilon, r) = (\epsilon^2 + h_i^2 - r_i^2) / (2 h_i)$. -/
def coordLowerBound {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (r : Fin m → ℝ≥0) (i : Fin m) : ℝ :=
  (ε ^ 2 + predNorm θHat i ^ 2 - (r i : ℝ) ^ 2) / (2 * predNorm θHat i)

lemma coordLowerBound_def {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (r : Fin m → ℝ≥0) (i : Fin m) :
    coordLowerBound θHat ε r i =
      (ε ^ 2 + predNorm θHat i ^ 2 - (r i : ℝ) ^ 2) / (2 * predNorm θHat i) := by rfl

/-- Positive part $A_{i,+}(\epsilon, r) = \max(0, A_i(\epsilon, r))$. -/
def coordLowerBoundPos {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (r : Fin m → ℝ≥0) (i : Fin m) : ℝ :=
  max 0 (coordLowerBound θHat ε r i)

lemma coordLowerBoundPos_def {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (r : Fin m → ℝ≥0) (i : Fin m) :
    coordLowerBoundPos θHat ε r i = max 0 (coordLowerBound θHat ε r i) := by rfl

/-- Vector $A(\epsilon, r) \in \mathbb{R}^m$ with entries $A_i(\epsilon, r)$. -/
def coordLowerVec {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (r : Fin m → ℝ≥0) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (coordLowerBound θHat ε r)

lemma coordLowerVec_def {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (r : Fin m → ℝ≥0) :
    coordLowerVec θHat ε r = WithLp.toLp 2 (coordLowerBound θHat ε r) := by rfl

@[simp, grind =]
lemma coordLowerVec_apply {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (r : Fin m → ℝ≥0) (i : Fin m) :
    (coordLowerVec θHat ε r).ofLp i = coordLowerBound θHat ε r i := by rfl

/-- Vector $A_+(\epsilon, r) \in \mathbb{R}^m$ with entries $A_{i,+}(\epsilon, r)$. -/
def coordLowerPosVec {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (r : Fin m → ℝ≥0) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (coordLowerBoundPos θHat ε r)

lemma coordLowerPosVec_def {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (r : Fin m → ℝ≥0) :
    coordLowerPosVec θHat ε r = WithLp.toLp 2 (coordLowerBoundPos θHat ε r) := by rfl

@[simp, grind =]
lemma coordLowerPosVec_apply {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (r : Fin m → ℝ≥0) (i : Fin m) :
    (coordLowerPosVec θHat ε r).ofLp i = coordLowerBoundPos θHat ε r i := by rfl

/-- Minimum projected norm $\gamma_*(\epsilon, r) = \inf_{\theta \in S_\epsilon \cap B_r}
\|\Pi_{\hat{U}} \theta\|_2$ onto the predictions' span over the spherical cap
$S_\epsilon \cap B_r$. -/
def minProjNorm {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (r : Fin m → ℝ≥0) : ℝ :=
  sInf ((fun θ ↦ ‖predProj θHat θ‖) '' (sepSphere d ε ∩ predBall θHat r))

lemma minProjNorm_def {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (r : Fin m → ℝ≥0) :
    minProjNorm θHat ε r =
      sInf ((fun θ ↦ ‖predProj θHat θ‖) '' (sepSphere d ε ∩ predBall θHat r)) := by rfl

/-- Worst-case cosine similarity $\mathrm{CS}(\epsilon, r) =
\inf_{\theta \in S_\epsilon \cap B_r} \mathrm{CS}(\Pi_{\hat{U}} \theta, \theta)$. -/
def worstCosineSim {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (r : Fin m → ℝ≥0) : ℝ :=
  sInf ((fun θ ↦ cosineSimilarity (predProj θHat θ) θ) '' (sepSphere d ε ∩ predBall θHat r))

lemma worstCosineSim_def {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (r : Fin m → ℝ≥0) :
    worstCosineSim θHat ε r =
      sInf ((fun θ ↦ cosineSimilarity (predProj θHat θ) θ) '' (sepSphere d ε ∩ predBall θHat r)) :=
  by rfl

private lemma isClosed_predBall {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (r : Fin m → ℝ≥0) : IsClosed (predBall θHat r) := by
  rw [predBall_def]
  exact isClosed_iInter fun _ ↦ isClosed_closedBall

private lemma exists_min_norm_of_isClosed {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hClosed : IsClosed S) (hNe : S.Nonempty) :
    ∃ v ∈ S, ∀ w ∈ S, ‖v‖ ≤ ‖w‖ := by
  obtain ⟨v₀, hv₀⟩ := hNe
  let K := S ∩ Metric.closedBall 0 ‖v₀‖
  have hKne : K.Nonempty := ⟨v₀, hv₀, by simp⟩
  have hKcomp : IsCompact K :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) ‖v₀‖).of_isClosed_subset
      (hClosed.inter isClosed_closedBall) Set.inter_subset_right
  obtain ⟨vStar, ⟨hvStar, _⟩, hMin⟩ :=
    hKcomp.exists_isMinOn hKne continuous_norm.continuousOn
  refine ⟨vStar, hvStar, fun w hw ↦ ?_⟩
  by_cases hle : ‖w‖ ≤ ‖v₀‖
  · exact isMinOn_iff.mp hMin w ⟨hw, by simpa using hle⟩
  · exact (isMinOn_iff.mp hMin v₀ ⟨hv₀, by simp⟩).trans (le_of_not_ge hle)

/-- Unique minimum-norm point $\theta_*(r) = \mathrm{arginf}_{\theta \in B_r} \|\theta\|_2^2$ of
$B_r$ when $B_r \neq \emptyset$ (`0` if $B_r = \emptyset$). -/
def closestBallPoint {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (r : Fin m → ℝ≥0) : EuclideanSpace ℝ (Fin d) :=
  by
    classical
    exact if h : (predBall θHat r).Nonempty then
      (exists_min_norm_of_isClosed (isClosed_predBall θHat r) h).choose
    else 0

/-- Specification of `closestBallPoint`: when $B_r \neq \emptyset$, $\theta_*(r) \in B_r$ and
$\|\theta_*(r)\|_2 = \inf_{\theta \in B_r} \|\theta\|_2$. -/
theorem closestBallPoint_spec {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (r : Fin m → ℝ≥0) (h : (predBall θHat r).Nonempty) :
    closestBallPoint θHat r ∈ predBall θHat r ∧
      ∀ θ ∈ predBall θHat r, ‖closestBallPoint θHat r‖ ≤ ‖θ‖ := by
  classical
  unfold closestBallPoint
  split_ifs
  exact (exists_min_norm_of_isClosed (isClosed_predBall θHat r) h).choose_spec

private lemma isClosed_altParamSet {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (r : Fin m → ℝ≥0) : IsClosed (altParamSet θHat ε r) := by
  rw [altParamSet_def]
  exact (isClosed_le continuous_const continuous_norm).inter (isClosed_predBall θHat r)

/-- Minimum-norm point of the alternative parameter set $H_1(\epsilon, r)$ when nonempty (`0` if
empty). -/
def closestAltPoint {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (r : Fin m → ℝ≥0) : EuclideanSpace ℝ (Fin d) :=
  by
    classical
    exact if h : (altParamSet θHat ε r).Nonempty then
      (exists_min_norm_of_isClosed (isClosed_altParamSet θHat ε r) h).choose
    else 0

/-- Specification of `closestAltPoint`: when $H_1(\epsilon, r) \neq \emptyset$, it lies in
$H_1(\epsilon, r)$ and minimizes $\|\theta\|_2$ over $H_1(\epsilon, r)$. -/
theorem closestAltPoint_spec {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (r : Fin m → ℝ≥0) (h : (altParamSet θHat ε r).Nonempty) :
    closestAltPoint θHat ε r ∈ altParamSet θHat ε r ∧
      ∀ θ ∈ altParamSet θHat ε r, ‖closestAltPoint θHat ε r‖ ≤ ‖θ‖ := by
  classical
  unfold closestAltPoint
  split_ifs
  exact (exists_min_norm_of_isClosed (isClosed_altParamSet θHat ε r) h).choose_spec

/-- Minimum squared intrinsic projection $\tilde{\gamma}_*^2(\epsilon, r) =
\inf_{\theta \in S_\epsilon \cap B_r} \|\Pi^{\mathrm{Int}}_{\hat{U}} \theta\|_2^2$ over the
spherical boundary $S_\epsilon \cap B_r$. -/
def minIntrinsicProjNormSqSphere {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (r : Fin m → ℝ≥0) : ℝ :=
  sInf (intrinsicProjNormSq θHat '' (sepSphere d ε ∩ predBall θHat r))

lemma minIntrinsicProjNormSqSphere_def {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (r : Fin m → ℝ≥0) :
    minIntrinsicProjNormSqSphere θHat ε r =
      sInf (intrinsicProjNormSq θHat '' (sepSphere d ε ∩ predBall θHat r)) := by rfl

/-- Minimum squared intrinsic projection $\tilde{\gamma}_{\mathrm{alt},*}^2(\epsilon, r) =
\inf_{\theta \in H_1(\epsilon, r)} \|\Pi^{\mathrm{Int}}_{\hat{U}} \theta\|_2^2$ over the full
localized alternative set $H_1(\epsilon, r)$. -/
def minIntrinsicProjNormSqAlt {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (r : Fin m → ℝ≥0) : ℝ :=
  sInf (intrinsicProjNormSq θHat '' altParamSet θHat ε r)

lemma minIntrinsicProjNormSqAlt_def {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (r : Fin m → ℝ≥0) :
    minIntrinsicProjNormSqAlt θHat ε r =
      sInf (intrinsicProjNormSq θHat '' altParamSet θHat ε r) := by rfl

/-- Minimum squared intrinsic projection $\|\tilde{\theta}_*(r)\|_2^2 =
\inf_{\theta \in B_r} \|\Pi^{\mathrm{Int}}_{\hat{U}} \theta\|_2^2$ over $B_r$. -/
def minIntrinsicProjNormSqBall {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (r : Fin m → ℝ≥0) : ℝ :=
  sInf (intrinsicProjNormSq θHat '' predBall θHat r)

lemma minIntrinsicProjNormSqBall_def {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (r : Fin m → ℝ≥0) :
    minIntrinsicProjNormSqBall θHat r =
      sInf (intrinsicProjNormSq θHat '' predBall θHat r) := by rfl

/-- Surrogate intrinsic alignment quantity
$\tilde{\gamma}(\epsilon, r) = \|A(\epsilon, r)\|_2 / \|\hat{U}\|_{\mathrm{op}}$. -/
def looseIntrinsicGamma {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (r : Fin m → ℝ≥0) : ℝ :=
  ‖coordLowerVec θHat ε r‖ / ‖predDirMatrix θHat‖

lemma looseIntrinsicGamma_def {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (r : Fin m → ℝ≥0) :
    looseIntrinsicGamma θHat ε r = ‖coordLowerVec θHat ε r‖ / ‖predDirMatrix θHat‖ := by rfl

/-- Invariance of a separation curve under equal minimal span projection on nonempty spherical
caps: if $\tilde{\epsilon}(r) = \epsilon$,
$S_\epsilon \cap B_r \neq \emptyset$, $S_\epsilon \cap B_{r'} \neq \emptyset$, and
$\gamma_*(\epsilon, r) = \gamma_*(\epsilon, r')$, then $\tilde{\epsilon}(r') = \epsilon$. -/
def HasSameSeparationForEquivAccuracies {d m : ℕ}
    (θHat : Fin m → EuclideanSpace ℝ (Fin d)) (εCurve : (Fin m → ℝ≥0) → ℝ) : Prop :=
  ∀ (r r' : Fin m → ℝ≥0) (ε : ℝ),
    εCurve r = ε →
    (sepSphere d ε ∩ predBall θHat r).Nonempty →
    (sepSphere d ε ∩ predBall θHat r').Nonempty →
    minProjNorm θHat ε r = minProjNorm θHat ε r' →
    εCurve r' = ε

lemma hasSameSeparationForEquivAccuracies_def {d m : ℕ}
    (θHat : Fin m → EuclideanSpace ℝ (Fin d)) (εCurve : (Fin m → ℝ≥0) → ℝ) :
    HasSameSeparationForEquivAccuracies θHat εCurve =
      (∀ (r r' : Fin m → ℝ≥0) (ε : ℝ),
        εCurve r = ε →
        (sepSphere d ε ∩ predBall θHat r).Nonempty →
        (sepSphere d ε ∩ predBall θHat r').Nonempty →
        minProjNorm θHat ε r = minProjNorm θHat ε r' →
        εCurve r' = ε) := by rfl

@[simp, grind =]
lemma hasSameSeparationForEquivAccuracies_iff {d m : ℕ}
    {θHat : Fin m → EuclideanSpace ℝ (Fin d)} {εCurve : (Fin m → ℝ≥0) → ℝ} :
    HasSameSeparationForEquivAccuracies θHat εCurve ↔
      ∀ (r r' : Fin m → ℝ≥0) (ε : ℝ),
        εCurve r = ε →
        (sepSphere d ε ∩ predBall θHat r).Nonempty →
        (sepSphere d ε ∩ predBall θHat r').Nonempty →
        minProjNorm θHat ε r = minProjNorm θHat ε r' →
        εCurve r' = ε := by rfl

/-- Loose invariance of a separation curve under equal $\|A(\epsilon, r)\|_2$. -/
def HasLooseSameSeparationForEquivAccuracies {d m : ℕ}
    (θHat : Fin m → EuclideanSpace ℝ (Fin d)) (εCurve : (Fin m → ℝ≥0) → ℝ) : Prop :=
  ∀ (r r' : Fin m → ℝ≥0) (ε : ℝ),
    εCurve r = ε → ‖coordLowerVec θHat ε r‖ = ‖coordLowerVec θHat ε r'‖ → εCurve r' = ε

lemma hasLooseSameSeparationForEquivAccuracies_def {d m : ℕ}
    (θHat : Fin m → EuclideanSpace ℝ (Fin d)) (εCurve : (Fin m → ℝ≥0) → ℝ) :
    HasLooseSameSeparationForEquivAccuracies θHat εCurve =
      (∀ (r r' : Fin m → ℝ≥0) (ε : ℝ),
        εCurve r = ε → ‖coordLowerVec θHat ε r‖ = ‖coordLowerVec θHat ε r'‖ → εCurve r' = ε) :=
  by rfl

@[simp, grind =]
lemma hasLooseSameSeparationForEquivAccuracies_iff {d m : ℕ}
    {θHat : Fin m → EuclideanSpace ℝ (Fin d)} {εCurve : (Fin m → ℝ≥0) → ℝ} :
    HasLooseSameSeparationForEquivAccuracies θHat εCurve ↔
      ∀ (r r' : Fin m → ℝ≥0) (ε : ℝ),
        εCurve r = ε → ‖coordLowerVec θHat ε r‖ = ‖coordLowerVec θHat ε r'‖ → εCurve r' = ε :=
  by rfl

/-- Invariance of a separation curve under equal $\tilde{\gamma}(\epsilon, r) =
\|A(\epsilon, r)\|_2 / \|\hat{U}\|_{\mathrm{op}}$. -/
def HasIntrinsicSameSeparation {d m : ℕ}
    (θHat : Fin m → EuclideanSpace ℝ (Fin d)) (εCurve : (Fin m → ℝ≥0) → ℝ) : Prop :=
  ∀ (r r' : Fin m → ℝ≥0) (ε : ℝ),
    εCurve r = ε → looseIntrinsicGamma θHat ε r = looseIntrinsicGamma θHat ε r' → εCurve r' = ε

lemma hasIntrinsicSameSeparation_def {d m : ℕ}
    (θHat : Fin m → EuclideanSpace ℝ (Fin d)) (εCurve : (Fin m → ℝ≥0) → ℝ) :
    HasIntrinsicSameSeparation θHat εCurve =
      (∀ (r r' : Fin m → ℝ≥0) (ε : ℝ),
        εCurve r = ε → looseIntrinsicGamma θHat ε r = looseIntrinsicGamma θHat ε r' →
          εCurve r' = ε) := by rfl

@[simp, grind =]
lemma hasIntrinsicSameSeparation_iff {d m : ℕ}
    {θHat : Fin m → EuclideanSpace ℝ (Fin d)} {εCurve : (Fin m → ℝ≥0) → ℝ} :
    HasIntrinsicSameSeparation θHat εCurve ↔
      ∀ (r r' : Fin m → ℝ≥0) (ε : ℝ),
        εCurve r = ε → looseIntrinsicGamma θHat ε r = looseIntrinsicGamma θHat ε r' →
          εCurve r' = ε := by rfl

/-! ### 2. Test Statistics and Test Procedures (Sections 3–5) -/

/-- Chi-squared test statistic $T_{\chi^2}(x) = n \|x\|_2^2$. -/
def chiSqStat (d n : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (n : ℝ) * ‖x‖ ^ 2

@[simp, grind =]
lemma chiSqStat_apply (d n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    chiSqStat d n x = (n : ℝ) * ‖x‖ ^ 2 := by rfl

/-- Chi-squared test $\psi_{\chi^2}^\alpha(X)$, rejecting when
$n \|X\|_2^2$ exceeds its $(1 - \alpha)$-quantile under $P_0$. -/
def chiSqTest (d n : ℕ) (α : ℝ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  quantileTest {nullSeqMeasure d n} (chiSqStat d n) α

lemma chiSqTest_def (d n : ℕ) (α : ℝ) :
    chiSqTest d n α = quantileTest {nullSeqMeasure d n} (chiSqStat d n) α := by rfl

/-- Directional projection statistic
$T_{\mathrm{dir}}(x) = \sqrt{n} \langle x, v / \|v\|_2 \rangle$ for a target vector
$v \in \mathbb{R}^d$. -/
def dirStat {d : ℕ} (n : ℕ) (v : EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (n : ℝ) * ⟪x, (‖v‖)⁻¹ • v⟫

@[simp, grind =]
lemma dirStat_apply {d : ℕ} (n : ℕ) (v x : EuclideanSpace ℝ (Fin d)) :
    dirStat n v x = Real.sqrt (n : ℝ) * ⟪x, (‖v‖)⁻¹ • v⟫ := by rfl

/-- Likelihood-ratio test $\psi_{\mathrm{LR}}^\alpha(X)$
along the closest point $\theta_*(r) \in B_r$. -/
def likelihoodRatioTest {d m : ℕ} (n : ℕ) (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (r : Fin m → ℝ≥0) (α : ℝ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  quantileTest {nullSeqMeasure d n} (dirStat n (closestBallPoint θHat r)) α

lemma likelihoodRatioTest_def {d m : ℕ} (n : ℕ) (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (r : Fin m → ℝ≥0) (α : ℝ) :
    likelihoodRatioTest n θHat r α =
      quantileTest {nullSeqMeasure d n} (dirStat n (closestBallPoint θHat r)) α := by rfl

/-- Unique minimum-norm projected vector $v_*(\epsilon, r) = \tilde{U}_k A_*(\epsilon, r)$ in
$\mathrm{span}(\hat{U})$ over $\{\Pi_{\hat{U}} \theta : \theta \in S_\epsilon \cap B_r\}$
when nonempty (`0` otherwise), via closure of the projected set. -/
def minProjVec {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (r : Fin m → ℝ≥0) : EuclideanSpace ℝ (Fin d) :=
  by
    classical
    exact if h : (closure ((predProj θHat) '' (sepSphere d ε ∩ predBall θHat r))).Nonempty then
      (exists_min_norm_of_isClosed isClosed_closure h).choose
    else 0

/-- Specification of `minProjVec`: when the closure $S$ of the projected spherical cap is nonempty,
`minProjVec` belongs to $S$ and attains $\inf_{w \in S} \|w\|_2$. -/
theorem minProjVec_spec {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (r : Fin m → ℝ≥0)
    (h : (closure ((predProj θHat) '' (sepSphere d ε ∩ predBall θHat r))).Nonempty) :
    minProjVec θHat ε r ∈ closure ((predProj θHat) '' (sepSphere d ε ∩ predBall θHat r)) ∧
      ∀ w ∈ closure ((predProj θHat) '' (sepSphere d ε ∩ predBall θHat r)),
        ‖minProjVec θHat ε r‖ ≤ ‖w‖ := by
  classical
  unfold minProjVec
  split_ifs
  exact (exists_min_norm_of_isClosed isClosed_closure h).choose_spec

/-- Worst-case cosine similarity test $\psi_{\mathrm{CS}}^\alpha(X)$, rejecting when $\sqrt{n}
\langle \Pi_{\hat{U}} X,
\tilde{\theta} / \|\tilde{\theta}\|_2 \rangle$ exceeds its $(1 - \alpha)$-quantile under $P_0$. -/
def worstCosineTest {d m : ℕ} (n : ℕ) (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (r : Fin m → ℝ≥0) (α : ℝ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  quantileTest {nullSeqMeasure d n}
    (fun x ↦ dirStat n (minProjVec θHat ε r) (predProj θHat x)) α

lemma worstCosineTest_def {d m : ℕ} (n : ℕ) (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (r : Fin m → ℝ≥0) (α : ℝ) :
    worstCosineTest n θHat ε r α =
      quantileTest {nullSeqMeasure d n}
        (fun x ↦ dirStat n (minProjVec θHat ε r) (predProj θHat x)) α := by rfl

/-- Oracle test $\psi_{\mathrm{Oracle}}(X)$, combining
$\psi_{\chi^2}^{\alpha/2} \lor \psi_{\mathrm{CS}}^{\alpha/2}$ when $S_\epsilon \cap B_r \neq
\emptyset$ and running $\psi_{\mathrm{LR}}^\alpha$ when $S_\epsilon \cap B_r = \emptyset$. -/
def oracleTest {d m : ℕ} (n : ℕ) (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (r : Fin m → ℝ≥0) (α : ℝ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  by
    classical
    exact if (sepSphere d ε ∩ predBall θHat r).Nonempty then
      bonferroniTest (chiSqTest d n (α / 2)) (worstCosineTest n θHat ε r (α / 2))
    else
      likelihoodRatioTest n θHat r α

lemma oracleTest_of_nonempty {d m : ℕ} (n : ℕ) (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (r : Fin m → ℝ≥0) (α : ℝ) (h : (sepSphere d ε ∩ predBall θHat r).Nonempty) :
    oracleTest n θHat ε r α =
      bonferroniTest (chiSqTest d n (α / 2)) (worstCosineTest n θHat ε r (α / 2)) := by
  classical
  unfold oracleTest
  split_ifs
  rfl

lemma oracleTest_of_not_nonempty {d m : ℕ} (n : ℕ) (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (r : Fin m → ℝ≥0) (α : ℝ) (h : ¬ (sepSphere d ε ∩ predBall θHat r).Nonempty) :
    oracleTest n θHat ε r α = likelihoodRatioTest n θHat r α := by
  classical
  unfold oracleTest
  split_ifs
  rfl

/-- Standard span-projection statistic $T_{\mathrm{Proj}}(x) = n \|\Pi_{\hat{U}} x\|_2^2$. -/
def projStat {d m : ℕ} (n : ℕ) (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (n : ℝ) * ‖predProj θHat x‖ ^ 2

@[simp, grind =]
lemma projStat_apply {d m : ℕ} (n : ℕ) (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    projStat n θHat x = (n : ℝ) * ‖predProj θHat x‖ ^ 2 := by rfl

/-- Standard projection test $\psi_{\mathrm{Proj}}^\alpha(X)$. -/
def projTest {d m : ℕ} (n : ℕ) (θHat : Fin m → EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  quantileTest {nullSeqMeasure d n} (projStat n θHat) α

lemma projTest_def {d m : ℕ} (n : ℕ) (θHat : Fin m → EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    projTest n θHat α = quantileTest {nullSeqMeasure d n} (projStat n θHat) α := by rfl

/-- Orthogonal-complement projection statistic
$T_{\mathrm{Proj}^\perp}(x) = n \|\Pi_{\hat{U}^\perp} x\|_2^2$. -/
def orthProjStat {d m : ℕ} (n : ℕ) (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (n : ℝ) * ‖predOrthProj θHat x‖ ^ 2

@[simp, grind =]
lemma orthProjStat_apply {d m : ℕ} (n : ℕ) (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    orthProjStat n θHat x = (n : ℝ) * ‖predOrthProj θHat x‖ ^ 2 := by rfl

/-- Orthogonal-complement projection test $\psi_{\mathrm{Proj}^\perp}^\alpha(X)$. -/
def orthProjTest {d m : ℕ} (n : ℕ) (θHat : Fin m → EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  quantileTest {nullSeqMeasure d n} (orthProjStat n θHat) α

lemma orthProjTest_def {d m : ℕ} (n : ℕ) (θHat : Fin m → EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    orthProjTest n θHat α = quantileTest {nullSeqMeasure d n} (orthProjStat n θHat) α := by rfl

/-- Adaptive Bonferroni test using standard projection
$\max(\psi_{\mathrm{Proj}}^{\alpha/2}(X), \psi_{\mathrm{Proj}^\perp}^{\alpha/2}(X))$. -/
def adaptiveStdProjTest {d m : ℕ} (n : ℕ) (θHat : Fin m → EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  bonferroniTest (projTest n θHat (α / 2)) (orthProjTest n θHat (α / 2))

lemma adaptiveStdProjTest_def {d m : ℕ} (n : ℕ)
    (θHat : Fin m → EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    adaptiveStdProjTest n θHat α =
      bonferroniTest (projTest n θHat (α / 2)) (orthProjTest n θHat (α / 2)) := by rfl

/-- Intrinsic projection statistic $T_{\hat{U}}(x) = n \|\Pi^{\mathrm{Int}}_{\hat{U}} x\|_2^2$. -/
def intrinsicProjStat {d m : ℕ} (n : ℕ) (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (n : ℝ) * intrinsicProjNormSq θHat x

@[simp, grind =]
lemma intrinsicProjStat_apply {d m : ℕ} (n : ℕ) (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    intrinsicProjStat n θHat x = (n : ℝ) * intrinsicProjNormSq θHat x := by rfl

/-- Intrinsic projection test $\psi_{\mathrm{Int}}^\alpha(X)$. -/
def intrinsicProjTest {d m : ℕ} (n : ℕ) (θHat : Fin m → EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  quantileTest {nullSeqMeasure d n} (intrinsicProjStat n θHat) α

lemma intrinsicProjTest_def {d m : ℕ} (n : ℕ) (θHat : Fin m → EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    intrinsicProjTest n θHat α =
      quantileTest {nullSeqMeasure d n} (intrinsicProjStat n θHat) α := by rfl

/-- Adaptive Bonferroni test using intrinsic projection
$\max(\psi_{\mathrm{Int}}^{\alpha/2}(X), \psi_{\chi^2}^{\alpha/2}(X))$. -/
def adaptiveIntrinsicProjTest {d m : ℕ} (n : ℕ) (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (α : ℝ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  bonferroniTest (intrinsicProjTest n θHat (α / 2)) (chiSqTest d n (α / 2))

lemma adaptiveIntrinsicProjTest_def {d m : ℕ} (n : ℕ)
    (θHat : Fin m → EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    adaptiveIntrinsicProjTest n θHat α =
      bonferroniTest (intrinsicProjTest n θHat (α / 2)) (chiSqTest d n (α / 2)) := by rfl

/-! ### 3. Extended-Real Sample-Complexity Rate Expressions -/

/-- Oracle spherical-cap sample-complexity rate
$\frac{1}{\gamma_*^2(\epsilon, r)} \wedge \frac{\sqrt{d}}{\epsilon^2}$ in
$\mathbb{R}_{\ge 0 \infty}$, where $\gamma_*(\epsilon, r) = 0$ yields
$\infty \wedge (\sqrt{d}/\epsilon^2) = \sqrt{d}/\epsilon^2$. -/
def oracleCapRate {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (r : Fin m → ℝ≥0) : ℝ≥0∞ :=
  (ENNReal.ofReal (minProjNorm θHat ε r ^ 2))⁻¹ ⊓
    (ENNReal.ofReal (Real.sqrt (d : ℝ)) / ENNReal.ofReal (ε ^ 2))

lemma oracleCapRate_def {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (r : Fin m → ℝ≥0) :
    oracleCapRate θHat ε r =
      (ENNReal.ofReal (minProjNorm θHat ε r ^ 2))⁻¹ ⊓
        (ENNReal.ofReal (Real.sqrt (d : ℝ)) / ENNReal.ofReal (ε ^ 2)) := by rfl

/-- Orthogonal-prediction adaptive spherical-cap sample-complexity rate
$\frac{\sqrt{m}}{\gamma_*^2(\epsilon, r)} \wedge \frac{\sqrt{d}}{\epsilon^2}$ in
$\mathbb{R}_{\ge 0 \infty}$. -/
def orthAdaptiveCapRate {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (r : Fin m → ℝ≥0) : ℝ≥0∞ :=
  (ENNReal.ofReal (Real.sqrt (m : ℝ)) / ENNReal.ofReal (minProjNorm θHat ε r ^ 2)) ⊓
    (ENNReal.ofReal (Real.sqrt (d : ℝ)) / ENNReal.ofReal (ε ^ 2))

lemma orthAdaptiveCapRate_def {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (r : Fin m → ℝ≥0) :
    orthAdaptiveCapRate θHat ε r =
      (ENNReal.ofReal (Real.sqrt (m : ℝ)) / ENNReal.ofReal (minProjNorm θHat ε r ^ 2)) ⊓
        (ENNReal.ofReal (Real.sqrt (d : ℝ)) / ENNReal.ofReal (ε ^ 2)) := by rfl

/-- Standard-projection adaptive spherical-cap sample-complexity rate
$\frac{\sqrt{\mathrm{rank}\,\hat{U}}}{\gamma_*^2(\epsilon, r)} \wedge \frac{\sqrt{d}}{\epsilon^2}$
in $\mathbb{R}_{\ge 0 \infty}$. -/
def stdProjAdaptiveCapRate {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (r : Fin m → ℝ≥0) : ℝ≥0∞ :=
  (ENNReal.ofReal (Real.sqrt (Module.finrank ℝ (predSpan θHat) : ℝ)) /
      ENNReal.ofReal (minProjNorm θHat ε r ^ 2)) ⊓
    (ENNReal.ofReal (Real.sqrt (d : ℝ)) / ENNReal.ofReal (ε ^ 2))

lemma stdProjAdaptiveCapRate_def {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (r : Fin m → ℝ≥0) :
    stdProjAdaptiveCapRate θHat ε r =
      (ENNReal.ofReal (Real.sqrt (Module.finrank ℝ (predSpan θHat) : ℝ)) /
          ENNReal.ofReal (minProjNorm θHat ε r ^ 2)) ⊓
        (ENNReal.ofReal (Real.sqrt (d : ℝ)) / ENNReal.ofReal (ε ^ 2)) := by rfl

/-- Repaired intrinsic-projection adaptive sample-complexity rate
$\frac{\sqrt{\mathrm{Int}\,\Sigma^2}}{\tilde{\gamma}_{\mathrm{alt},*}^2(\epsilon, r)} \wedge
\frac{\sqrt{d}}{\epsilon^2}$ in $\mathbb{R}_{\ge 0 \infty}$. -/
def intrinsicAdaptiveRateAlt {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (r : Fin m → ℝ≥0) : ℝ≥0∞ :=
  (ENNReal.ofReal (Real.sqrt (predIntrinsicDim θHat)) /
      ENNReal.ofReal (minIntrinsicProjNormSqAlt θHat ε r)) ⊓
    (ENNReal.ofReal (Real.sqrt (d : ℝ)) / ENNReal.ofReal (ε ^ 2))

lemma intrinsicAdaptiveRateAlt_def {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (r : Fin m → ℝ≥0) :
    intrinsicAdaptiveRateAlt θHat ε r =
      (ENNReal.ofReal (Real.sqrt (predIntrinsicDim θHat)) /
          ENNReal.ofReal (minIntrinsicProjNormSqAlt θHat ε r)) ⊓
        (ENNReal.ofReal (Real.sqrt (d : ℝ)) / ENNReal.ofReal (ε ^ 2)) := by rfl

/-- Spherical-boundary intrinsic-projection rate
$\frac{\sqrt{\mathrm{Int}\,\Sigma^2}}{\tilde{\gamma}_*^2(\epsilon, r)} \wedge
\frac{\sqrt{d}}{\epsilon^2}$ from the un-repaired source statement. -/
def intrinsicAdaptiveCapRateSphere {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (r : Fin m → ℝ≥0) : ℝ≥0∞ :=
  (ENNReal.ofReal (Real.sqrt (predIntrinsicDim θHat)) /
      ENNReal.ofReal (minIntrinsicProjNormSqSphere θHat ε r)) ⊓
    (ENNReal.ofReal (Real.sqrt (d : ℝ)) / ENNReal.ofReal (ε ^ 2))

lemma intrinsicAdaptiveCapRateSphere_def {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (r : Fin m → ℝ≥0) :
    intrinsicAdaptiveCapRateSphere θHat ε r =
      (ENNReal.ofReal (Real.sqrt (predIntrinsicDim θHat)) /
          ENNReal.ofReal (minIntrinsicProjNormSqSphere θHat ε r)) ⊓
        (ENNReal.ofReal (Real.sqrt (d : ℝ)) / ENNReal.ofReal (ε ^ 2)) := by rfl

/-- Loose intrinsic-dimension lower-bound rate
$\frac{\sqrt{\mathrm{Int}\,\Sigma^2}}{\tilde{\gamma}^2(\epsilon, r)} \wedge
\frac{\sqrt{d}}{\epsilon^2}$ in $\mathbb{R}_{\ge 0 \infty}$. -/
def looseIntrinsicCapRate {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (r : Fin m → ℝ≥0) : ℝ≥0∞ :=
  (ENNReal.ofReal (Real.sqrt (predIntrinsicDim θHat)) /
      ENNReal.ofReal (looseIntrinsicGamma θHat ε r ^ 2)) ⊓
    (ENNReal.ofReal (Real.sqrt (d : ℝ)) / ENNReal.ofReal (ε ^ 2))

lemma looseIntrinsicCapRate_def {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (r : Fin m → ℝ≥0) :
    looseIntrinsicCapRate θHat ε r =
      (ENNReal.ofReal (Real.sqrt (predIntrinsicDim θHat)) /
          ENNReal.ofReal (looseIntrinsicGamma θHat ε r ^ 2)) ⊓
        (ENNReal.ofReal (Real.sqrt (d : ℝ)) / ENNReal.ofReal (ε ^ 2)) := by rfl

end Papers.arxiv_2608_10155
