module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Malandii, Stan Uryasev, "Biased Mean
   Quadrangle and Applications", arXiv:2603.26901 (v1), https://arxiv.org/abs/2603.26901.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Estimation.QuantileRegression.Basic
public import Papers.arxiv_2603_26901.CVaRDuality
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Generalized Regression within the Biased Mean Quadrangle

This module formalizes the general regression framework in Section 4 of Malandii and Uryasev
(`arXiv:2603.26901v1`), establishing generalized regression equivalences within the Biased Mean
Quadrangle (BMQ), the minimax inclusion of Biased Mean Regression (BMR) solutions in Quantile
Regression (QR) solutions (Theorem 4.1) including constant-closed quantile localization, and the
affine predictor class `Lin(ℝ^d)` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_26901.regResidual`: regression residual `Z_f = Y - f(X)` in `Lp ℝ 1 P`.
* `Papers.arxiv_2603_26901.isBMROptimal`, `Papers.arxiv_2603_26901.isQROptimal`,
  `Papers.arxiv_2603_26901.isOLSOptimal`, `Papers.arxiv_2603_26901.isConstrainedBMROptimal`:
  optimality predicates for BMR, QR, Ordinary Least Squares (OLS), and constrained deviation
  minimization.
* `Papers.arxiv_2603_26901.isBMROptimal_iff_isConstrainedBMROptimal`,
  `Papers.arxiv_2603_26901.exists_isConstrainedBMROptimal_of_isBMROptimal`: error-shaping
  decomposition equivalence over constant-closed function classes.
* `Papers.arxiv_2603_26901.bmr_subset_qr_unnormalized`,
  `Papers.arxiv_2603_26901.bmr_subset_qr_checkLoss`,
  `Papers.arxiv_2603_26901.bmr_subset_qr`,
  `Papers.arxiv_2603_26901.bmr_subset_qr_of_closed_add_const`,
  `bmr_subset_qr_interior`: Theorem 4.1, minimax existence (bridged to `Statistics.checkLoss`)
  and quantile-interval localization of `α*` yielding the uniform inclusion `S_se ⊆ S_kb(α*)`
  over a convex class.
* `Papers.arxiv_2603_26901.affineFn`, `Papers.arxiv_2603_26901.linClass`: affine predictor
  class `Lin(ℝ^d)` with measurability and `L¹` integrability lemmas.

## Source correspondence

* Equations (4.1)–(4.5) (`main.tex:900-922`): `regResidual`, `isBMROptimal`, `isQROptimal`,
  `isOLSOptimal`, `isConstrainedBMROptimal`, `isBMROptimal_iff_isConstrainedBMROptimal`,
  `exists_isConstrainedBMROptimal_of_isBMROptimal`.
* Theorem 4.1 (`\label{Th: equivalence of qr and bmr}`, `main.tex:923-940`):
  `bmr_subset_qr_unnormalized`, `bmr_subset_qr_checkLoss`, `bmr_subset_qr`,
  `bmr_subset_qr_of_closed_add_const`, `bmr_subset_qr_interior`.
* Affine class (`main.tex:950, 1026`): `affineFn`, `linClass`.

## Formalization Notes

* Theorem 4.1 (`\label{Th: equivalence of qr and bmr}`, `main.tex:923-940`) omits convexity of `𝒞`
  and invokes Proposition 3.7 to claim QR optimality for *any*
  `α* ∈ [ℙ(Z_{f*} < 0), ℙ(Z_{f*} ≤ 0)]`.
  When `𝒞` is non-convex, minimax duality fails, and when `0` is an atom or `P(Z_{f*} ≤ 0) = 1`,
  an arbitrary choice can hit the boundary `α* = 1`; see
  `Papers/arxiv_2603_26901/README.md` (`## Formalization Notes`).
-/

public section

open Filter MeasureTheory PaperLib ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2603_26901

/-! ### Generalized Regression Residuals and Optimality Predicates -/

section GeneralizedRegression

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)

lemma continuous_posPart : Continuous posPart := by
  rw [posPart_def]
  exact continuous_const.max continuous_id

lemma continuous_negPart : Continuous negPart := by
  rw [negPart_def]
  exact continuous_const.max continuous_neg

/-- Regression residual `Z_f = Y - f(X)` in `Lp ℝ 1 P`. -/
noncomputable def regResidual {d : ℕ} (Y : Lp ℝ 1 P) (Xvec : Ω → (Fin d → ℝ))
    (f : (Fin d → ℝ) → ℝ) (hf : MemLp (fun ω ↦ f (Xvec ω)) 1 P) : Lp ℝ 1 P :=
  Y - hf.toLp (fun ω ↦ f (Xvec ω))

/-- Definitional equality for `regResidual`. -/
lemma regResidual_def {d : ℕ} (Y : Lp ℝ 1 P) (Xvec : Ω → (Fin d → ℝ))
    (f : (Fin d → ℝ) → ℝ) (hf : MemLp (fun ω ↦ f (Xvec ω)) 1 P) :
    regResidual P Y Xvec f hf = Y - hf.toLp (fun ω ↦ f (Xvec ω)) := by rfl

lemma regResidual_coeFn {d : ℕ} (Y : Lp ℝ 1 P) (Xvec : Ω → (Fin d → ℝ))
    (f : (Fin d → ℝ) → ℝ) (hf : MemLp (fun ω ↦ f (Xvec ω)) 1 P) :
    (regResidual P Y Xvec f hf : Ω → ℝ) =ᵐ[P] fun ω ↦ Y ω - f (Xvec ω) := by
  rw [regResidual_def]
  filter_upwards [Lp.coeFn_sub Y (hf.toLp (fun ω ↦ f (Xvec ω))), hf.coeFn_toLp] with ω hsub hto
  rw [hsub, Pi.sub_apply, hto]

lemma regResidual_add_const [IsFiniteMeasure P] {d : ℕ} (Y : Lp ℝ 1 P)
    (Xvec : Ω → (Fin d → ℝ)) (f : (Fin d → ℝ) → ℝ)
    (hf : MemLp (fun ω ↦ f (Xvec ω)) 1 P) (c : ℝ)
    (hfc : MemLp (fun ω ↦ f (Xvec ω) + c) 1 P) :
    regResidual P Y Xvec (fun u ↦ f u + c) hfc =
      regResidual P Y Xvec f hf - l1Const P c := by
  rw [Lp.ext_iff]
  filter_upwards [regResidual_coeFn P Y Xvec (fun u ↦ f u + c) hfc,
    Lp.coeFn_sub (regResidual P Y Xvec f hf) (l1Const P c),
    regResidual_coeFn P Y Xvec f hf, Lp.coeFn_const 1 P c] with ω h1 h2 h3 h4
  simp only [l1Const_apply, Function.const_apply] at h2 h4 ⊢
  rw [h1, h2, Pi.sub_apply, h3, h4]
  ring

/-- Optimality predicate for unconstrained Biased Mean Regression (BMR) at bias `x`:
`fStar ∈ 𝒞` minimizes `bmqError P x (regResidual P Y Xvec f hf)` over `f ∈ 𝒞`. -/
def isBMROptimal {d : ℕ} (Y : Lp ℝ 1 P) (Xvec : Ω → (Fin d → ℝ))
    (𝒞 : Set ((Fin d → ℝ) → ℝ)) (x : ℝ) (fStar : (Fin d → ℝ) → ℝ) : Prop :=
  fStar ∈ 𝒞 ∧ ∃ hfStar : MemLp (fun ω ↦ fStar (Xvec ω)) 1 P,
    ∀ f ∈ 𝒞, ∀ hf : MemLp (fun ω ↦ f (Xvec ω)) 1 P,
      bmqError P x (regResidual P Y Xvec fStar hfStar) ≤
        bmqError P x (regResidual P Y Xvec f hf)

/-- Characterization of `isBMROptimal`. -/
@[simp, grind =] lemma isBMROptimal_iff {d : ℕ} (Y : Lp ℝ 1 P) (Xvec : Ω → (Fin d → ℝ))
    (𝒞 : Set ((Fin d → ℝ) → ℝ)) (x : ℝ) (fStar : (Fin d → ℝ) → ℝ) :
    isBMROptimal P Y Xvec 𝒞 x fStar ↔
      fStar ∈ 𝒞 ∧ ∃ hfStar : MemLp (fun ω ↦ fStar (Xvec ω)) 1 P,
        ∀ f ∈ 𝒞, ∀ hf : MemLp (fun ω ↦ f (Xvec ω)) 1 P,
          bmqError P x (regResidual P Y Xvec fStar hfStar) ≤
            bmqError P x (regResidual P Y Xvec f hf) := Iff.rfl

/-- Optimality predicate for Quantile Regression (QR) at level `α`:
`fStar ∈ 𝒞` minimizes `quantileError P α (regResidual P Y Xvec f hf)` over `f ∈ 𝒞`. -/
def isQROptimal {d : ℕ} (Y : Lp ℝ 1 P) (Xvec : Ω → (Fin d → ℝ))
    (𝒞 : Set ((Fin d → ℝ) → ℝ)) (α : ℝ) (fStar : (Fin d → ℝ) → ℝ) : Prop :=
  fStar ∈ 𝒞 ∧ ∃ hfStar : MemLp (fun ω ↦ fStar (Xvec ω)) 1 P,
    ∀ f ∈ 𝒞, ∀ hf : MemLp (fun ω ↦ f (Xvec ω)) 1 P,
      quantileError P α (regResidual P Y Xvec fStar hfStar) ≤
        quantileError P α (regResidual P Y Xvec f hf)

/-- Characterization of `isQROptimal`. -/
@[simp, grind =] lemma isQROptimal_iff {d : ℕ} (Y : Lp ℝ 1 P) (Xvec : Ω → (Fin d → ℝ))
    (𝒞 : Set ((Fin d → ℝ) → ℝ)) (α : ℝ) (fStar : (Fin d → ℝ) → ℝ) :
    isQROptimal P Y Xvec 𝒞 α fStar ↔
      fStar ∈ 𝒞 ∧ ∃ hfStar : MemLp (fun ω ↦ fStar (Xvec ω)) 1 P,
        ∀ f ∈ 𝒞, ∀ hf : MemLp (fun ω ↦ f (Xvec ω)) 1 P,
          quantileError P α (regResidual P Y Xvec fStar hfStar) ≤
            quantileError P α (regResidual P Y Xvec f hf) := Iff.rfl

/-- Optimality predicate for Ordinary Least Squares (`L²`) regression:
`fStar ∈ 𝒞` minimizes the `L²` norm of `regResidual P Y Xvec f hf` over `f ∈ 𝒞`. -/
def isOLSOptimal {d : ℕ} (Y : Lp ℝ 1 P) (Xvec : Ω → (Fin d → ℝ))
    (𝒞 : Set ((Fin d → ℝ) → ℝ)) (fStar : (Fin d → ℝ) → ℝ) : Prop :=
  fStar ∈ 𝒞 ∧ ∃ (hfStar : MemLp (fun ω ↦ fStar (Xvec ω)) 1 P)
    (h2Star : MemLp (regResidual P Y Xvec fStar hfStar) 2 P),
    ∀ f ∈ 𝒞, ∀ (hf : MemLp (fun ω ↦ f (Xvec ω)) 1 P)
      (h2f : MemLp (regResidual P Y Xvec f hf) 2 P),
      ‖h2Star.toLp (regResidual P Y Xvec fStar hfStar)‖ ≤
        ‖h2f.toLp (regResidual P Y Xvec f hf)‖

/-- Characterization of `isOLSOptimal`. -/
@[simp, grind =] lemma isOLSOptimal_iff {d : ℕ} (Y : Lp ℝ 1 P) (Xvec : Ω → (Fin d → ℝ))
    (𝒞 : Set ((Fin d → ℝ) → ℝ)) (fStar : (Fin d → ℝ) → ℝ) :
    isOLSOptimal P Y Xvec 𝒞 fStar ↔
      fStar ∈ 𝒞 ∧ ∃ (hfStar : MemLp (fun ω ↦ fStar (Xvec ω)) 1 P)
        (h2Star : MemLp (regResidual P Y Xvec fStar hfStar) 2 P),
        ∀ f ∈ 𝒞, ∀ (hf : MemLp (fun ω ↦ f (Xvec ω)) 1 P)
          (h2f : MemLp (regResidual P Y Xvec f hf) 2 P),
          ‖h2Star.toLp (regResidual P Y Xvec fStar hfStar)‖ ≤
            ‖h2f.toLp (regResidual P Y Xvec f hf)‖ := Iff.rfl

/-- Optimality predicate for constrained BMR deviation minimization:
`fStar ∈ 𝒞` satisfies `bmqStatistic P x Z_{fStar} = 0` and minimizes
`bmqDeviation P x Z_f` over `f ∈ 𝒞` satisfying `bmqStatistic P x Z_f = 0`. -/
def isConstrainedBMROptimal [IsFiniteMeasure P] {d : ℕ} (Y : Lp ℝ 1 P)
    (Xvec : Ω → (Fin d → ℝ)) (𝒞 : Set ((Fin d → ℝ) → ℝ)) (x : ℝ)
    (fStar : (Fin d → ℝ) → ℝ) : Prop :=
  fStar ∈ 𝒞 ∧ ∃ hfStar : MemLp (fun ω ↦ fStar (Xvec ω)) 1 P,
    bmqStatistic P x (regResidual P Y Xvec fStar hfStar) = 0 ∧
    ∀ f ∈ 𝒞, ∀ hf : MemLp (fun ω ↦ f (Xvec ω)) 1 P,
      bmqStatistic P x (regResidual P Y Xvec f hf) = 0 →
        bmqDeviation P x (regResidual P Y Xvec fStar hfStar) ≤
          bmqDeviation P x (regResidual P Y Xvec f hf)

/-- Characterization of `isConstrainedBMROptimal`. -/
@[simp, grind =] lemma isConstrainedBMROptimal_iff [IsFiniteMeasure P] {d : ℕ}
    (Y : Lp ℝ 1 P) (Xvec : Ω → (Fin d → ℝ)) (𝒞 : Set ((Fin d → ℝ) → ℝ)) (x : ℝ)
    (fStar : (Fin d → ℝ) → ℝ) :
    isConstrainedBMROptimal P Y Xvec 𝒞 x fStar ↔
      fStar ∈ 𝒞 ∧ ∃ hfStar : MemLp (fun ω ↦ fStar (Xvec ω)) 1 P,
        bmqStatistic P x (regResidual P Y Xvec fStar hfStar) = 0 ∧
        ∀ f ∈ 𝒞, ∀ hf : MemLp (fun ω ↦ f (Xvec ω)) 1 P,
          bmqStatistic P x (regResidual P Y Xvec f hf) = 0 →
            bmqDeviation P x (regResidual P Y Xvec fStar hfStar) ≤
              bmqDeviation P x (regResidual P Y Xvec f hf) := Iff.rfl

lemma sub_l1Const_zero [IsFiniteMeasure P] (Z : Lp ℝ 1 P) : Z - l1Const P 0 = Z := by
  rw [Lp.ext_iff]
  filter_upwards [Lp.coeFn_sub Z (l1Const P 0), Lp.coeFn_const 1 P (0 : ℝ)] with ω h1 h2
  simp only [l1Const_apply, Function.const_apply] at h1 h2 ⊢
  rw [h1, Pi.sub_apply, h2, sub_zero]

lemma neg_sub_l1Const [IsFiniteMeasure P] (Z : Lp ℝ 1 P) (c : ℝ) :
    -(Z - l1Const P c) = -Z - l1Const P (-c) := by
  rw [Lp.ext_iff]
  filter_upwards [Lp.coeFn_neg (Z - l1Const P c), Lp.coeFn_sub Z (l1Const P c),
    Lp.coeFn_const 1 P c, Lp.coeFn_sub (-Z) (l1Const P (-c)), Lp.coeFn_neg Z,
    Lp.coeFn_const 1 P (-c)] with ω h1 h2 h3 h4 h5 h6
  simp only [l1Const_apply, Function.const_apply] at h1 h2 h3 h4 h5 h6 ⊢
  rw [h1, Pi.neg_apply, h2, Pi.sub_apply, h3, h4, Pi.sub_apply, h5, Pi.neg_apply, h6]; ring

private lemma bmqStatistic_sub_self [IsProbabilityMeasure P] (x : ℝ) (Z : Lp ℝ 1 P) :
    bmqStatistic P x (Z - l1Const P (bmqStatistic P x Z)) = 0 := by
  rw [bmqStatistic_apply, l1Mean_sub, l1Mean_l1Const, bmqStatistic_apply]; ring

private lemma bmqError_eq_bmqDeviation_of_bmqStatistic_eq_zero [IsProbabilityMeasure P]
    {x : ℝ} {Z : Lp ℝ 1 P} (hS : bmqStatistic P x Z = 0) :
    bmqError P x Z = bmqDeviation P x Z := by
  rw [bmqStatistic_apply] at hS
  have hmean : l1Mean P Z + x = 0 := by linarith
  have hbal : l1NegPartMean P Z - posPart x = l1PosPartMean P Z - negPart x := by
    linarith [l1Mean_eq_posPart_sub_negPart P Z, posPart_sub_negPart x]
  rw [bmqError_apply, bmqDeviation_apply, hmean, sub_l1Const_zero, hbal, max_self]

private lemma bmqDeviation_eq_bmqError_sub_statistic [IsProbabilityMeasure P]
    (x : ℝ) (Z : Lp ℝ 1 P) :
    bmqDeviation P x Z = bmqError P x (Z - l1Const P (bmqStatistic P x Z)) := by
  let c := bmqStatistic P x Z
  rw [bmqError_eq_bmqDeviation_of_bmqStatistic_eq_zero P (bmqStatistic_sub_self P x Z),
    bmqDeviation_apply, bmqDeviation_apply, l1Mean_sub, l1Mean_l1Const]
  have hc_eq : l1Mean P Z - c + x = 0 := by dsimp only [c]; rw [bmqStatistic_apply]; ring
  have hsub : Z - l1Const P c - l1Const P (l1Mean P Z - c + x) =
      Z - l1Const P (l1Mean P Z + x) := by
    rw [hc_eq, sub_l1Const_zero, Lp.ext_iff]
    filter_upwards [Lp.coeFn_sub Z (l1Const P c), Lp.coeFn_sub Z (l1Const P (l1Mean P Z + x)),
      Lp.coeFn_const 1 P c, Lp.coeFn_const 1 P (l1Mean P Z + x)] with ω h1 h2 h3 h4
    simp only [l1Const_apply, Function.const_apply] at h1 h2 h3 h4 ⊢
    rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, h4]; dsimp only [c]; rw [bmqStatistic_apply]; ring
  rw [hsub]

private lemma bmqDeviation_le_bmqError [IsProbabilityMeasure P] (x : ℝ) (Z : Lp ℝ 1 P) :
    bmqDeviation P x Z ≤ bmqError P x Z := by
  let c := bmqStatistic P x Z
  rw [bmqDeviation_eq_bmqError_sub_statistic P x Z,
    bmqError_eq_bmqDeviation_of_bmqStatistic_eq_zero P (bmqStatistic_sub_self P x Z),
    bmqDeviation_apply, l1Mean_sub, l1Mean_l1Const]
  have hc_eq : l1Mean P Z - c + x = 0 := by dsimp only [c]; rw [bmqStatistic_apply]; ring
  rw [hc_eq, sub_l1Const_zero]
  rcases le_total 0 c with hc | hc
  · have hpos : l1PosPartMean P (Z - l1Const P c) ≤ l1PosPartMean P Z := by
      rw [l1PosPartMean_apply, l1PosPartMean_apply]
      refine integral_mono_ae (integrable_posPart_coeFn P _) (integrable_posPart_coeFn P _) ?_
      filter_upwards [Lp.coeFn_sub Z (l1Const P c), Lp.coeFn_const 1 P c] with ω h1 h2
      simp only [l1Const_apply, Function.const_apply] at h1 h2 ⊢
      rw [h1, Pi.sub_apply, h2, posPart_apply, posPart_apply]
      exact max_le_max_left 0 (by linarith)
    rw [bmqError_apply]; exact (sub_le_sub_right hpos _).trans (le_max_right _ _)
  · have hbal : l1PosPartMean P (Z - l1Const P c) - negPart x =
        l1NegPartMean P (Z - l1Const P c) - posPart x := by
      have h1 := l1Mean_eq_posPart_sub_negPart P (Z - l1Const P c)
      rw [l1Mean_sub, l1Mean_l1Const] at h1
      have hc' : x + l1Mean P Z - c = 0 := by dsimp only [c]; rw [bmqStatistic_apply]; ring
      linarith [posPart_sub_negPart x]
    have hneg : l1NegPartMean P (Z - l1Const P c) ≤ l1NegPartMean P Z := by
      rw [l1NegPartMean_apply, l1NegPartMean_apply]
      refine integral_mono_ae (integrable_negPart_coeFn P _) (integrable_negPart_coeFn P _) ?_
      filter_upwards [Lp.coeFn_sub Z (l1Const P c), Lp.coeFn_const 1 P c] with ω h1 h2
      simp only [l1Const_apply, Function.const_apply] at h1 h2 ⊢
      rw [h1, Pi.sub_apply, h2, negPart_apply, negPart_apply]
      exact max_le_max_left 0 (by linarith)
    rw [hbal, bmqError_apply]; exact (sub_le_sub_right hneg _).trans (le_max_left _ _)

/-- **Error-Shaping Decomposition Equivalence** (`main.tex:912-916`):
When `𝒞` is closed under adding constants, a function `f* ∈ 𝒞` solves the unconstrained BMR
problem (4.2) with `bmqStatistic P x Z_{f*} = 0` if and only if it solves the constrained
deviation minimization problem (4.4)–(4.5). -/
theorem isBMROptimal_iff_isConstrainedBMROptimal [IsProbabilityMeasure P]
    {d : ℕ} (Y : Lp ℝ 1 P) (Xvec : Ω → (Fin d → ℝ)) (𝒞 : Set ((Fin d → ℝ) → ℝ))
    (hconst : ∀ f ∈ 𝒞, ∀ c : ℝ, (fun u ↦ f u + c) ∈ 𝒞)
    (x : ℝ) (fStar : (Fin d → ℝ) → ℝ) :
    (isBMROptimal P Y Xvec 𝒞 x fStar ∧
      ∃ hfStar : MemLp (fun ω ↦ fStar (Xvec ω)) 1 P,
        bmqStatistic P x (regResidual P Y Xvec fStar hfStar) = 0) ↔
      isConstrainedBMROptimal P Y Xvec 𝒞 x fStar := by
  constructor
  · rintro ⟨⟨hfStarMem, hfStar, hmin⟩, hfStar', hstat⟩
    refine ⟨hfStarMem, hfStar, hstat, fun f hfMem hf hstat_f ↦ ?_⟩
    rw [← bmqError_eq_bmqDeviation_of_bmqStatistic_eq_zero P hstat,
      ← bmqError_eq_bmqDeviation_of_bmqStatistic_eq_zero P hstat_f]
    exact hmin f hfMem hf
  · rintro ⟨hfStarMem, hfStar, hstat, hmin⟩
    refine ⟨⟨hfStarMem, hfStar, fun f hfMem hf ↦ ?_⟩, hfStar, hstat⟩
    let c := bmqStatistic P x (regResidual P Y Xvec f hf)
    have hfcMem : (fun u ↦ f u + c) ∈ 𝒞 := hconst f hfMem c
    have hfc : MemLp (fun ω ↦ f (Xvec ω) + c) 1 P := hf.add (memLp_const c)
    have hres_fc : regResidual P Y Xvec (fun u ↦ f u + c) hfc =
        regResidual P Y Xvec f hf - l1Const P c :=
      regResidual_add_const P Y Xvec f hf c hfc
    have hstat_fc : bmqStatistic P x (regResidual P Y Xvec (fun u ↦ f u + c) hfc) = 0 := by
      rw [hres_fc, bmqStatistic_apply, l1Mean_sub, l1Mean_l1Const]
      dsimp only [c]
      rw [bmqStatistic_apply]
      ring
    have hdev_fc : bmqDeviation P x (regResidual P Y Xvec (fun u ↦ f u + c) hfc) =
        bmqDeviation P x (regResidual P Y Xvec f hf) := by
      rw [← bmqError_eq_bmqDeviation_of_bmqStatistic_eq_zero P hstat_fc, hres_fc,
        bmqDeviation_eq_bmqError_sub_statistic]
    calc bmqError P x (regResidual P Y Xvec fStar hfStar)
        = bmqDeviation P x (regResidual P Y Xvec fStar hfStar) :=
          bmqError_eq_bmqDeviation_of_bmqStatistic_eq_zero P hstat
      _ ≤ bmqDeviation P x (regResidual P Y Xvec (fun u ↦ f u + c) hfc) :=
          hmin _ hfcMem hfc hstat_fc
      _ = bmqDeviation P x (regResidual P Y Xvec f hf) := hdev_fc
      _ ≤ bmqError P x (regResidual P Y Xvec f hf) :=
          bmqDeviation_le_bmqError P x _

/-- Shifting any unconstrained BMR minimizer `f*` by `c* = bmqStatistic P x Z_{f*}` yields a
feasible constrained BMR minimizer in `𝒞` when `𝒞` is closed under constants. -/
theorem exists_isConstrainedBMROptimal_of_isBMROptimal [IsProbabilityMeasure P]
    {d : ℕ} (Y : Lp ℝ 1 P) (Xvec : Ω → (Fin d → ℝ)) (𝒞 : Set ((Fin d → ℝ) → ℝ))
    (hconst : ∀ f ∈ 𝒞, ∀ c : ℝ, (fun u ↦ f u + c) ∈ 𝒞)
    {x : ℝ} {fStar : (Fin d → ℝ) → ℝ} (hopt : isBMROptimal P Y Xvec 𝒞 x fStar) :
    ∃ fStar' ∈ 𝒞, isConstrainedBMROptimal P Y Xvec 𝒞 x fStar' := by
  rcases hopt with ⟨hfStarMem, hfStar, hmin⟩
  let cStar := bmqStatistic P x (regResidual P Y Xvec fStar hfStar)
  let fStar' : (Fin d → ℝ) → ℝ := fun u ↦ fStar u + cStar
  have hfStar'Mem : fStar' ∈ 𝒞 := hconst fStar hfStarMem cStar
  have hfStar' : MemLp (fun ω ↦ fStar' (Xvec ω)) 1 P := hfStar.add (memLp_const cStar)
  have hres' : regResidual P Y Xvec fStar' hfStar' =
      regResidual P Y Xvec fStar hfStar - l1Const P cStar :=
    regResidual_add_const P Y Xvec fStar hfStar cStar hfStar'
  have hstat' : bmqStatistic P x (regResidual P Y Xvec fStar' hfStar') = 0 := by
    rw [hres', bmqStatistic_apply, l1Mean_sub, l1Mean_l1Const]
    dsimp only [cStar]
    rw [bmqStatistic_apply]
    ring
  have herr' : bmqError P x (regResidual P Y Xvec fStar' hfStar') ≤
      bmqError P x (regResidual P Y Xvec fStar hfStar) := by
    rw [hres', ← bmqDeviation_eq_bmqError_sub_statistic]
    exact bmqDeviation_le_bmqError P x _
  have hbmr' : isBMROptimal P Y Xvec 𝒞 x fStar' :=
    ⟨hfStar'Mem, hfStar', fun f hfMem hf ↦ herr'.trans (hmin f hfMem hf)⟩
  exact ⟨fStar', hfStar'Mem,
    (isBMROptimal_iff_isConstrainedBMROptimal P Y Xvec 𝒞 hconst x fStar').mp
      ⟨hbmr', hfStar', hstat'⟩⟩

end GeneralizedRegression

/-! ### Theorem 4.1: Minimax Equivalence of QR and BMR -/

section EquivalenceQRBMR

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)

private lemma regResidual_smul_add_smul {d : ℕ} (Y : Lp ℝ 1 P) (Xvec : Ω → (Fin d → ℝ))
    {f₁ f₂ : (Fin d → ℝ) → ℝ}
    (hf₁ : MemLp (fun ω ↦ f₁ (Xvec ω)) 1 P) (hf₂ : MemLp (fun ω ↦ f₂ (Xvec ω)) 1 P)
    {a b : ℝ} (hab : a + b = 1) :
    ∃ hf : MemLp (fun ω ↦ (a • f₁ + b • f₂) (Xvec ω)) 1 P,
      a • regResidual P Y Xvec f₁ hf₁ + b • regResidual P Y Xvec f₂ hf₂ =
        regResidual P Y Xvec (a • f₁ + b • f₂) hf := by
  have hf : MemLp (fun ω ↦ (a • f₁ + b • f₂) (Xvec ω)) 1 P :=
    (hf₁.const_mul a).add (hf₂.const_mul b)
  refine ⟨hf, ?_⟩
  rw [Lp.ext_iff]
  filter_upwards [Lp.coeFn_add (a • regResidual P Y Xvec f₁ hf₁) (b • regResidual P Y Xvec f₂ hf₂),
    Lp.coeFn_smul a (regResidual P Y Xvec f₁ hf₁),
    Lp.coeFn_smul b (regResidual P Y Xvec f₂ hf₂),
    regResidual_coeFn P Y Xvec f₁ hf₁, regResidual_coeFn P Y Xvec f₂ hf₂,
    regResidual_coeFn P Y Xvec (a • f₁ + b • f₂) hf] with ω hadd ha hb hr1 hr2 hr
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd ha hb hr ⊢
  rw [hadd, ha, hb, hr1, hr2, hr]
  have h1 : a * (Y ω - f₁ (Xvec ω)) + b * (Y ω - f₂ (Xvec ω)) =
      (a + b) * Y ω - (a * f₁ (Xvec ω) + b * f₂ (Xvec ω)) := by ring
  rw [h1, hab, one_mul]

lemma integral_checkLoss_eq_pinball (α : ℝ) (Z : Lp ℝ 1 P) :
    ∫ ω, Statistics.checkLoss α (Z ω) ∂P =
      α * l1PosPartMean P Z + (1 - α) * l1NegPartMean P Z := by
  have hpt : ∀ ω : Ω, Statistics.checkLoss α (Z ω) =
      α * posPart (Z ω) + (1 - α) * negPart (Z ω) := fun ω ↦ by
    rw [Statistics.checkLoss_eq_pos_neg_part, posPart_apply, negPart_apply, max_comm 0 (Z ω),
      max_comm 0 (-(Z ω))]
  simp_rw [hpt]
  rw [integral_add ((integrable_posPart_coeFn P Z).const_mul α)
      ((integrable_negPart_coeFn P Z).const_mul (1 - α)),
    integral_const_mul, integral_const_mul, ← l1PosPartMean_apply, ← l1NegPartMean_apply]

/-- **Theorem 4.1 (Unnormalized Minimax Pinball Form)**
(`\label{Th: equivalence of qr and bmr}`, `main.tex:923-940`):
When `𝒞` is convex and `f* ∈ 𝒞` minimizes `bmqError P x Z_f` over `f ∈ 𝒞`, Sion's minimax theorem
yields a single multiplier `α* ∈ [0, 1]` such that every BMR-optimal `g* ∈ 𝒞` minimizes the
unnormalized Koenker–Bassett pinball error `α* 𝔼[Z₊] + (1 - α*) 𝔼[Z₋]` over `f ∈ 𝒞`
(uniform inclusion `S_se ⊆ S_kb(α*)`). -/
theorem bmr_subset_qr_unnormalized {d : ℕ}
    (Y : Lp ℝ 1 P) (Xvec : Ω → (Fin d → ℝ)) (𝒞 : Set ((Fin d → ℝ) → ℝ))
    (hconv : Convex ℝ 𝒞)
    (x : ℝ) {fStar : (Fin d → ℝ) → ℝ} (hfStar : MemLp (fun ω ↦ fStar (Xvec ω)) 1 P)
    (hopt : isBMROptimal P Y Xvec 𝒞 x fStar) :
    ∃ αStar ∈ Set.Icc (0 : ℝ) 1,
      ∀ gStar : (Fin d → ℝ) → ℝ, isBMROptimal P Y Xvec 𝒞 x gStar →
        ∀ hgStar : MemLp (fun ω ↦ gStar (Xvec ω)) 1 P,
          ∀ f ∈ 𝒞, ∀ hf : MemLp (fun ω ↦ f (Xvec ω)) 1 P,
            αStar * l1PosPartMean P (regResidual P Y Xvec gStar hgStar) +
                (1 - αStar) * l1NegPartMean P (regResidual P Y Xvec gStar hgStar) ≤
              αStar * l1PosPartMean P (regResidual P Y Xvec f hf) +
                (1 - αStar) * l1NegPartMean P (regResidual P Y Xvec f hf) := by
  let ℱ : Set (Lp ℝ 1 P) :=
    {Z : Lp ℝ 1 P | ∃ f ∈ 𝒞, ∃ hf : MemLp (fun ω ↦ f (Xvec ω)) 1 P, Z = regResidual P Y Xvec f hf}
  have hℱ_conv : Convex ℝ ℱ := by
    rintro Z₁ ⟨f₁, hf₁Mem, hf₁, rfl⟩ Z₂ ⟨f₂, hf₂Mem, hf₂, rfl⟩ a b ha hb hab
    obtain ⟨hf, heq⟩ := regResidual_smul_add_smul P Y Xvec hf₁ hf₂ hab
    exact ⟨a • f₁ + b • f₂, hconv hf₁Mem hf₂Mem ha hb hab, hf, heq⟩
  let L : Lp ℝ 1 P → ℝ → ℝ := fun Z α ↦
    α * l1PosPartMean P Z + (1 - α) * l1NegPartMean P Z - ((1 - α) * posPart x + α * negPart x)
  let c := bmqError P x (regResidual P Y Xvec fStar hfStar)
  have hcont_x : ∀ α ∈ Set.Icc (0 : ℝ) 1, ContinuousOn (fun Z ↦ L Z α) ℱ := by
    intro α _
    exact (((continuous_const.mul (lipschitzWith_l1PosPartMean P).continuous).add
      (continuous_const.mul (lipschitzWith_l1NegPartMean P).continuous)).sub
      continuous_const).continuousOn
  have hconv_L : ∀ α ∈ Set.Icc (0 : ℝ) 1, ConvexOn ℝ ℱ (fun Z ↦ L Z α) := by
    intro α hα
    have h1 : ConvexOn ℝ Set.univ (fun Z : Lp ℝ 1 P ↦
        α * l1PosPartMean P Z + (1 - α) * l1NegPartMean P Z) :=
      ((convexOn_l1PosPartMean P).smul hα.1).add
        ((convexOn_l1NegPartMean P).smul (sub_nonneg.mpr hα.2))
    have h2 : ConvexOn ℝ Set.univ (fun Z ↦ L Z α) := by
      refine ⟨convex_univ, fun Z₁ _ Z₂ _ a b ha hb hab ↦ ?_⟩
      have hconv1 := h1.2 (Set.mem_univ Z₁) (Set.mem_univ Z₂) ha hb hab
      simp only [smul_eq_mul] at hconv1 ⊢
      dsimp only [L] at hconv1 ⊢
      have hconst_eq : a * ((1 - α) * posPart x + α * negPart x) +
          b * ((1 - α) * posPart x + α * negPart x) =
          (1 - α) * posPart x + α * negPart x := by
        linear_combination ((1 - α) * posPart x + α * negPart x) * hab
      linarith
    exact h2.subset (Set.subset_univ ℱ) hℱ_conv
  have hcont_y : ∀ Z ∈ ℱ, ContinuousOn (fun α ↦ L Z α) (Set.Icc (0 : ℝ) 1) := by
    intro Z _
    dsimp only [L]
    fun_prop
  have hconc_L : ∀ Z ∈ ℱ, ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun α ↦ L Z α) := by
    intro Z _
    refine ⟨convex_Icc 0 1, fun α₁ _ α₂ _ a b _ _ hab ↦ ?_⟩
    dsimp only [L]
    have haff : (a * α₁ + b * α₂) * l1PosPartMean P Z +
        (1 - (a * α₁ + b * α₂)) * l1NegPartMean P Z -
        ((1 - (a * α₁ + b * α₂)) * posPart x + (a * α₁ + b * α₂) * negPart x) =
        a * (α₁ * l1PosPartMean P Z + (1 - α₁) * l1NegPartMean P Z -
          ((1 - α₁) * posPart x + α₁ * negPart x)) +
        b * (α₂ * l1PosPartMean P Z + (1 - α₂) * l1NegPartMean P Z -
          ((1 - α₂) * posPart x + α₂ * negPart x)) := by
      linear_combination (posPart x - l1NegPartMean P Z) * hab
    exact haff.ge
  rcases hopt with ⟨hfStarMem, _, hmin⟩
  have hex : ∀ Z ∈ ℱ, ∃ α ∈ Set.Icc (0 : ℝ) 1, c ≤ L Z α := by
    rintro Z ⟨f, hfMem, hf, rfl⟩
    have hle : c ≤ bmqError P x (regResidual P Y Xvec f hf) := hmin f hfMem hf
    rw [bmqError_apply] at hle
    rcases le_total (l1NegPartMean P (regResidual P Y Xvec f hf) - posPart x)
        (l1PosPartMean P (regResidual P Y Xvec f hf) - negPart x) with hbranch | hbranch
    · refine ⟨1, right_mem_Icc.mpr zero_le_one, ?_⟩
      rw [max_eq_right hbranch] at hle
      dsimp only [L]
      linarith
    · refine ⟨0, left_mem_Icc.mpr zero_le_one, ?_⟩
      rw [max_eq_left hbranch] at hle
      dsimp only [L]
      linarith
  obtain ⟨αStar, hα01, hmin_all⟩ :=
    (Optimization.forall_exists_le_iff_exists_forall_le_of_convexOn_concaveOn
      ⟨0, left_mem_Icc.mpr zero_le_one⟩ (convex_Icc 0 1) isCompact_Icc
      hcont_x hconv_L hcont_y hconc_L).mp hex
  have hL_le_bmqError : ∀ Z : Lp ℝ 1 P, L Z αStar ≤ bmqError P x Z := by
    intro Z
    dsimp only [L]
    have hα0 : 0 ≤ αStar := hα01.1
    have h1α : 0 ≤ 1 - αStar := sub_nonneg.mpr hα01.2
    rw [bmqError_apply]
    have h1 := le_max_right (l1NegPartMean P Z - posPart x) (l1PosPartMean P Z - negPart x)
    have h2 := le_max_left (l1NegPartMean P Z - posPart x) (l1PosPartMean P Z - negPart x)
    have hdecomp : αStar * l1PosPartMean P Z + (1 - αStar) * l1NegPartMean P Z -
        ((1 - αStar) * posPart x + αStar * negPart x) =
        αStar * (l1PosPartMean P Z - negPart x) +
        (1 - αStar) * (l1NegPartMean P Z - posPart x) := by ring
    rw [hdecomp]
    nlinarith
  refine ⟨αStar, hα01, fun gStar hgopt hgStar f hfMem hf ↦ ?_⟩
  rcases hgopt with ⟨hgStarMem, _, hgmin⟩
  have hbmq_le : c ≤ bmqError P x (regResidual P Y Xvec gStar hgStar) :=
    hmin gStar hgStarMem hgStar
  have hbmq_ge : bmqError P x (regResidual P Y Xvec gStar hgStar) ≤ c :=
    hgmin fStar hfStarMem hfStar
  have hbmq_eq : bmqError P x (regResidual P Y Xvec gStar hgStar) = c :=
    le_antisymm hbmq_ge hbmq_le
  have hg_le : c ≤ L (regResidual P Y Xvec gStar hgStar) αStar :=
    hmin_all _ ⟨gStar, hgStarMem, hgStar, rfl⟩
  have hg_ge : L (regResidual P Y Xvec gStar hgStar) αStar ≤ c :=
    le_trans (hL_le_bmqError (regResidual P Y Xvec gStar hgStar)) (le_of_eq hbmq_eq)
  have hg_eq : L (regResidual P Y Xvec gStar hgStar) αStar = c := le_antisymm hg_ge hg_le
  have hf_le : c ≤ L (regResidual P Y Xvec f hf) αStar :=
    hmin_all _ ⟨f, hfMem, hf, rfl⟩
  have hL_le :
      L (regResidual P Y Xvec gStar hgStar) αStar ≤ L (regResidual P Y Xvec f hf) αStar :=
    le_trans (le_of_eq hg_eq) hf_le
  dsimp only [L] at hL_le
  linarith

/-- **Theorem 4.1 (`Statistics.checkLoss` Pinball Form)**:
equivalent uniform inclusion statement of `bmr_subset_qr_unnormalized` in terms of
`Statistics.checkLoss`, yielding a single `α* ∈ [0, 1]` for all BMR-optimal `g* ∈ 𝒞`. -/
theorem bmr_subset_qr_checkLoss {d : ℕ}
    (Y : Lp ℝ 1 P) (Xvec : Ω → (Fin d → ℝ)) (𝒞 : Set ((Fin d → ℝ) → ℝ))
    (hconv : Convex ℝ 𝒞)
    (x : ℝ) {fStar : (Fin d → ℝ) → ℝ} (hfStar : MemLp (fun ω ↦ fStar (Xvec ω)) 1 P)
    (hopt : isBMROptimal P Y Xvec 𝒞 x fStar) :
    ∃ αStar ∈ Set.Icc (0 : ℝ) 1,
      ∀ gStar : (Fin d → ℝ) → ℝ, isBMROptimal P Y Xvec 𝒞 x gStar →
        ∀ hgStar : MemLp (fun ω ↦ gStar (Xvec ω)) 1 P,
          ∀ f ∈ 𝒞, ∀ hf : MemLp (fun ω ↦ f (Xvec ω)) 1 P,
            ∫ ω, Statistics.checkLoss αStar ((regResidual P Y Xvec gStar hgStar) ω) ∂P ≤
              ∫ ω, Statistics.checkLoss αStar ((regResidual P Y Xvec f hf) ω) ∂P := by
  obtain ⟨αStar, hα01, hpin⟩ := bmr_subset_qr_unnormalized P Y Xvec 𝒞 hconv x hfStar hopt
  refine ⟨αStar, hα01, fun gStar hgopt hgStar f hfMem hf ↦ ?_⟩
  rw [integral_checkLoss_eq_pinball, integral_checkLoss_eq_pinball]
  exact hpin gStar hgopt hgStar f hfMem hf

/-- **Theorem 4.1 (Normalized Quantile Regression Inclusion)**
(`\label{Th: equivalence of qr and bmr}`, `main.tex:923-940`):
When `𝒞` is convex and `f* ∈ 𝒞` solves BMR at bias `x`, there exists a single `α* ∈ [0, 1]` such
that every BMR-optimal `g* ∈ 𝒞` minimizes the unnormalized Koenker–Bassett pinball error at `α*`
over `𝒞`, and whenever `α* ∈ (0, 1)`, every BMR-optimal `g* ∈ 𝒞` is an optimal solution to the
normalized Quantile Regression problem (4.3) at level `α*` (`S_se ⊆ S_kb(α*)`). -/
theorem bmr_subset_qr {d : ℕ}
    (Y : Lp ℝ 1 P) (Xvec : Ω → (Fin d → ℝ)) (𝒞 : Set ((Fin d → ℝ) → ℝ))
    (hconv : Convex ℝ 𝒞)
    (x : ℝ) {fStar : (Fin d → ℝ) → ℝ} (hfStar : MemLp (fun ω ↦ fStar (Xvec ω)) 1 P)
    (hopt : isBMROptimal P Y Xvec 𝒞 x fStar) :
    ∃ αStar ∈ Set.Icc (0 : ℝ) 1,
      (∀ gStar : (Fin d → ℝ) → ℝ, isBMROptimal P Y Xvec 𝒞 x gStar →
        ∀ hgStar : MemLp (fun ω ↦ gStar (Xvec ω)) 1 P,
          ∀ f ∈ 𝒞, ∀ hf : MemLp (fun ω ↦ f (Xvec ω)) 1 P,
            αStar * l1PosPartMean P (regResidual P Y Xvec gStar hgStar) +
                (1 - αStar) * l1NegPartMean P (regResidual P Y Xvec gStar hgStar) ≤
              αStar * l1PosPartMean P (regResidual P Y Xvec f hf) +
                (1 - αStar) * l1NegPartMean P (regResidual P Y Xvec f hf)) ∧
      (αStar ∈ Set.Ioo (0 : ℝ) 1 →
        ∀ gStar : (Fin d → ℝ) → ℝ, isBMROptimal P Y Xvec 𝒞 x gStar →
          isQROptimal P Y Xvec 𝒞 αStar gStar) := by
  obtain ⟨αStar, hα01, hpinball⟩ := bmr_subset_qr_unnormalized P Y Xvec 𝒞 hconv x hfStar hopt
  refine ⟨αStar, hα01, hpinball, fun hαOpen gStar hgopt ↦ ?_⟩
  obtain ⟨hgMem, hgStar, hgmin⟩ := hgopt
  refine ⟨hgMem, hgStar, fun f hfMem hf ↦ ?_⟩
  have h1α : 1 - αStar ≠ 0 := sub_ne_zero.mpr (ne_of_gt hαOpen.2)
  have h1α_pos : 0 < (1 - αStar)⁻¹ := inv_pos.mpr (sub_pos.mpr hαOpen.2)
  have hq : ∀ Z : Lp ℝ 1 P,
      quantileError P αStar Z =
        (1 - αStar)⁻¹ * (αStar * l1PosPartMean P Z + (1 - αStar) * l1NegPartMean P Z) := by
    intro Z
    rw [quantileError_apply]
    field_simp [h1α]
  rw [hq, hq]
  exact mul_le_mul_of_nonneg_left
    (hpinball gStar ⟨hgMem, hgStar, hgmin⟩ hgStar f hfMem hf) h1α_pos.le

/-- Membership `c ∈ varInterval P α Z` for `α ∈ (0, 1)` is equivalent to
`α ∈ [ℙ(Z < c), ℙ(Z ≤ c)]`. -/
lemma mem_varInterval_iff_mem_Icc_real [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (Z : Lp ℝ 1 P) (c : ℝ) :
    c ∈ varInterval P α Z ↔
      α ∈ Set.Icc (P.real {ω | Z ω < c}) (P.real {ω | Z ω ≤ c}) := by
  have : IsProbabilityMeasure (P.map Z) := inferInstance
  have hcdf : cdf (P.map Z) c = P.real {ω | Z ω ≤ c} :=
    Measure.cdf_map P Z (L1.aemeasurable_coeFn Z) c
  have hlt : (P.map Z).real (Set.Iio c) = P.real {ω | Z ω < c} := by
    simp only [Measure.real]
    rw [Measure.map_apply_of_aemeasurable (L1.aemeasurable_coeFn Z) measurableSet_Iio]
    rfl
  rw [mem_varInterval_iff, varLower_apply, rvValueAtRisk_apply, valueAtRisk_apply,
    varUpper_apply, (P.map Z).quantile_le_iff hα.1 hα.2,
    (P.map Z).le_upperQuantile_iff hα.1 hα.2, hcdf, hlt]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩

lemma pinball_eq_posPart_sub (α : ℝ) (W : Lp ℝ 1 P) :
    α * l1PosPartMean P W + (1 - α) * l1NegPartMean P W =
      l1PosPartMean P W - (1 - α) * l1Mean P W := by
  rw [l1Mean_eq_posPart_sub_negPart P W]
  ring

private lemma mem_Icc_real_of_forall_pinball_le_shift [IsProbabilityMeasure P]
    {Z : Lp ℝ 1 P} {α : ℝ}
    (hshift : ∀ c : ℝ,
      α * l1PosPartMean P Z + (1 - α) * l1NegPartMean P Z ≤
        α * l1PosPartMean P (Z - l1Const P c) +
          (1 - α) * l1NegPartMean P (Z - l1Const P c)) :
    α ∈ Set.Icc (P.real {ω | Z ω < 0}) (P.real {ω | Z ω ≤ 0}) := by
  have hpos_diff : ∀ c : ℝ,
      -(1 - α) * c ≤ l1PosPartMean P (Z - l1Const P c) - l1PosPartMean P Z := by
    intro c
    have hle := hshift c
    rw [pinball_eq_posPart_sub, pinball_eq_posPart_sub, l1Mean_sub, l1Mean_l1Const] at hle
    linarith
  let eps : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have heps_pos : ∀ n : ℕ, 0 < eps n := fun n ↦ inv_pos.mpr (by positivity)
  have hpos_meas : Measurable posPart := continuous_posPart.measurable
  have hupper : α ≤ P.real {ω | Z ω ≤ 0} := by
    let F : ℕ → Ω → ℝ := fun n ω ↦ (posPart (Z ω) - posPart (Z ω - eps n)) / eps n
    let f : Ω → ℝ := {ω | 0 < Z ω}.indicator (fun _ ↦ (1 : ℝ))
    have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) P := fun n ↦ by
      have hm : Measurable (fun ω ↦ (posPart (Z ω) - posPart (Z ω - eps n)) / eps n) :=
        ((hpos_meas.comp (L1.measurable_coeFn Z)).sub
          (hpos_meas.comp ((L1.measurable_coeFn Z).sub measurable_const))).div_const _
      exact hm.aestronglyMeasurable
    have hF_bound : ∀ n : ℕ, ∀ᵐ ω ∂P, ‖F n ω‖ ≤ (1 : ℝ) := fun n ↦
      Filter.Eventually.of_forall fun ω ↦ by
        have hε := heps_pos n
        have hnonneg : 0 ≤ F n ω := by
          refine div_nonneg (sub_nonneg.mpr ?_) hε.le
          rw [posPart_apply, posPart_apply]
          exact max_le_max_left 0 (by linarith)
        have hle1 : F n ω ≤ 1 := by
          rw [div_le_one hε, posPart_apply, posPart_apply]
          rcases le_total (Z ω) 0 with hz | hz
          · rw [max_eq_left hz, max_eq_left (by linarith)]; linarith
          · rw [max_eq_right hz]; linarith [le_max_right (0 : ℝ) (Z ω - eps n)]
        rw [Real.norm_of_nonneg hnonneg]; exact hle1
    have hF_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ F n ω) atTop (nhds (f ω)) :=
      Filter.Eventually.of_forall fun ω ↦ by
        by_cases hpos : 0 < Z ω
        · have hfω : f ω = 1 := Set.indicator_of_mem hpos (fun _ ↦ (1 : ℝ))
          rw [hfω]
          obtain ⟨N, hN⟩ := exists_nat_gt (1 / Z ω)
          refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
          have hN' : 1 / Z ω < (n : ℝ) + 1 :=
            hN.trans_le (le_trans (Nat.cast_le.mpr hn) (by linarith))
          have heps_lt : eps n < Z ω := by
            dsimp only [eps]
            rw [inv_lt_comm₀ (by positivity) hpos]
            rwa [← one_div]
          have hε := heps_pos n
          dsimp only [F]
          rw [posPart_apply, posPart_apply, max_eq_right hpos.le,
            max_eq_right (sub_nonneg.mpr heps_lt.le)]
          field_simp [hε.ne']
          ring
        · have hfω : f ω = 0 := Set.indicator_of_notMem hpos (fun _ ↦ (1 : ℝ))
          rw [hfω]
          refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨0, fun n _ ↦ ?_⟩)
          have hzn : Z ω ≤ 0 := not_lt.mp hpos
          have hε := heps_pos n
          dsimp only [F]
          rw [posPart_apply, posPart_apply, max_eq_left hzn, max_eq_left (by linarith),
            sub_self, zero_div]
    have htend := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ hF_meas n) (integrable_const 1) (fun n ↦ hF_bound n) hF_lim
    have hF_le : ∀ n : ℕ, ∫ ω, F n ω ∂P ≤ 1 - α := fun n ↦ by
      have hε := heps_pos n
      have hsub_lp : l1PosPartMean P (Z - l1Const P (eps n)) =
          ∫ ω, posPart (Z ω - eps n) ∂P := by
        rw [l1PosPartMean_apply]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub Z (l1Const P (eps n)),
          Lp.coeFn_const 1 P (eps n)] with ω hsub hc
        simp only [l1Const_apply, Function.const_apply] at hsub hc ⊢
        rw [hsub, Pi.sub_apply, hc]
      have hint_eq : ∫ ω, F n ω ∂P =
          (l1PosPartMean P Z - l1PosPartMean P (Z - l1Const P (eps n))) / eps n := by
        have hint_sub : Integrable (fun ω ↦ posPart (Z ω - eps n)) P := by
          have hae : (fun ω ↦ posPart ((Z - l1Const P (eps n)) ω)) =ᵐ[P]
              fun ω ↦ posPart (Z ω - eps n) := by
            filter_upwards [Lp.coeFn_sub Z (l1Const P (eps n)),
              Lp.coeFn_const 1 P (eps n)] with ω hsub hc
            simp only [l1Const_apply, Function.const_apply] at hsub hc ⊢
            rw [hsub, Pi.sub_apply, hc]
          exact (integrable_posPart_coeFn P (Z - l1Const P (eps n))).congr hae
        dsimp only [F]
        simp_rw [div_eq_inv_mul]
        rw [integral_const_mul, integral_sub (integrable_posPart_coeFn P Z) hint_sub,
          ← l1PosPartMean_apply, hsub_lp, inv_mul_eq_div]
      rw [hint_eq, div_le_iff₀ hε]
      linarith [hpos_diff (eps n)]
    have hlim_le : ∫ ω, f ω ∂P ≤ 1 - α :=
      le_of_tendsto htend (Filter.Eventually.of_forall hF_le)
    have hf_int : ∫ ω, f ω ∂P = P.real {ω | 0 < Z ω} := by
      dsimp only [f]
      exact integral_indicator_one (measurableSet_lt measurable_const (L1.measurable_coeFn Z))
    have hcompl : P.real {ω | Z ω ≤ 0} = 1 - P.real {ω | 0 < Z ω} := by
      have heq : {ω | 0 < Z ω} = {ω | Z ω ≤ 0}ᶜ := by ext ω; simp [not_le]
      rw [heq, measureReal_compl (measurableSet_le (L1.measurable_coeFn Z) measurable_const),
        probReal_univ]
      ring
    linarith
  have hlower : P.real {ω | Z ω < 0} ≤ α := by
    let F : ℕ → Ω → ℝ := fun n ω ↦ (posPart (Z ω + eps n) - posPart (Z ω)) / eps n
    let f : Ω → ℝ := {ω | 0 ≤ Z ω}.indicator (fun _ ↦ (1 : ℝ))
    have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) P := fun n ↦ by
      have hm : Measurable (fun ω ↦ (posPart (Z ω + eps n) - posPart (Z ω)) / eps n) :=
        ((hpos_meas.comp ((L1.measurable_coeFn Z).add measurable_const)).sub
          (hpos_meas.comp (L1.measurable_coeFn Z))).div_const _
      exact hm.aestronglyMeasurable
    have hF_bound : ∀ n : ℕ, ∀ᵐ ω ∂P, ‖F n ω‖ ≤ (1 : ℝ) := fun n ↦
      Filter.Eventually.of_forall fun ω ↦ by
        have hε := heps_pos n
        have hnonneg : 0 ≤ F n ω := by
          refine div_nonneg (sub_nonneg.mpr ?_) hε.le
          rw [posPart_apply, posPart_apply]
          exact max_le_max_left 0 (by linarith)
        have hle1 : F n ω ≤ 1 := by
          rw [div_le_one hε, posPart_apply, posPart_apply]
          exact sub_le_iff_le_add.mpr (max_le (by linarith [le_max_left (0 : ℝ) (Z ω)])
            (by linarith [le_max_right (0 : ℝ) (Z ω)]))
        rw [Real.norm_of_nonneg hnonneg]; exact hle1
    have hF_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ F n ω) atTop (nhds (f ω)) :=
      Filter.Eventually.of_forall fun ω ↦ by
        by_cases hnonneg : 0 ≤ Z ω
        · have hfω : f ω = 1 := Set.indicator_of_mem hnonneg (fun _ ↦ (1 : ℝ))
          rw [hfω]
          refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨0, fun n _ ↦ ?_⟩)
          have hε := heps_pos n
          dsimp only [F]
          rw [posPart_apply, posPart_apply, max_eq_right (by linarith), max_eq_right hnonneg]
          field_simp [hε.ne']
          ring
        · have hfω : f ω = 0 := Set.indicator_of_notMem hnonneg (fun _ ↦ (1 : ℝ))
          rw [hfω]
          have hlt : Z ω < 0 := not_le.mp hnonneg
          obtain ⟨N, hN⟩ := exists_nat_gt (1 / (-Z ω))
          refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
          have hN' : 1 / (-Z ω) < (n : ℝ) + 1 :=
            hN.trans_le (le_trans (Nat.cast_le.mpr hn) (by linarith))
          have heps_lt : eps n < -Z ω := by
            dsimp only [eps]
            rw [inv_lt_comm₀ (by positivity) (neg_pos.mpr hlt)]
            rwa [← one_div]
          dsimp only [F]
          rw [posPart_apply, posPart_apply, max_eq_left (by linarith), max_eq_left hlt.le,
            sub_self, zero_div]
    have htend := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ hF_meas n) (integrable_const 1) (fun n ↦ hF_bound n) hF_lim
    have hle_F : ∀ n : ℕ, 1 - α ≤ ∫ ω, F n ω ∂P := fun n ↦ by
      have hε := heps_pos n
      have hsub_lp : l1PosPartMean P (Z - l1Const P (-eps n)) =
          ∫ ω, posPart (Z ω + eps n) ∂P := by
        rw [l1PosPartMean_apply]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub Z (l1Const P (-eps n)),
          Lp.coeFn_const 1 P (-eps n)] with ω hsub hc
        simp only [l1Const_apply, Function.const_apply] at hsub hc ⊢
        rw [hsub, Pi.sub_apply, hc, sub_neg_eq_add]
      have hint_eq : ∫ ω, F n ω ∂P =
          (l1PosPartMean P (Z - l1Const P (-eps n)) - l1PosPartMean P Z) / eps n := by
        have hint_add : Integrable (fun ω ↦ posPart (Z ω + eps n)) P := by
          have hae : (fun ω ↦ posPart ((Z - l1Const P (-eps n)) ω)) =ᵐ[P]
              fun ω ↦ posPart (Z ω + eps n) := by
            filter_upwards [Lp.coeFn_sub Z (l1Const P (-eps n)),
              Lp.coeFn_const 1 P (-eps n)] with ω hsub hc
            simp only [l1Const_apply, Function.const_apply] at hsub hc ⊢
            rw [hsub, Pi.sub_apply, hc, sub_neg_eq_add]
          exact (integrable_posPart_coeFn P (Z - l1Const P (-eps n))).congr hae
        dsimp only [F]
        simp_rw [div_eq_inv_mul]
        rw [integral_const_mul, integral_sub hint_add (integrable_posPart_coeFn P Z),
          hsub_lp, ← l1PosPartMean_apply, inv_mul_eq_div]
      rw [hint_eq, le_div_iff₀ hε]
      linarith [hpos_diff (-eps n)]
    have hle_lim : 1 - α ≤ ∫ ω, f ω ∂P :=
      ge_of_tendsto htend (Filter.Eventually.of_forall hle_F)
    have hf_int : ∫ ω, f ω ∂P = P.real {ω | 0 ≤ Z ω} := by
      dsimp only [f]
      exact integral_indicator_one (measurableSet_le measurable_const (L1.measurable_coeFn Z))
    have hcompl : P.real {ω | Z ω < 0} = 1 - P.real {ω | 0 ≤ Z ω} := by
      have heq : {ω | 0 ≤ Z ω} = {ω | Z ω < 0}ᶜ := by ext ω; simp [not_lt]
      rw [heq, measureReal_compl (measurableSet_lt (L1.measurable_coeFn Z) measurable_const),
        probReal_univ]
      ring
    linarith
  exact ⟨hlower, hupper⟩

/-- **Theorem 4.1 (Constant-Closed Localization)** (`\label{Th: equivalence of qr and bmr}`,
`main.tex:923-940`): when `𝒞` is convex and closed under adding constants and `f* ∈ 𝒞` solves
BMR at bias `x`, the minimax multiplier `α*` lies in `[ℙ(Z_{g*} < 0), ℙ(Z_{g*} ≤ 0)]`
(`α* ∈ I(Z_{g*})`) and minimizes the unnormalized pinball error at `α*` for every BMR-optimal
`g* ∈ 𝒞` (`S_se ⊆ S_kb(α*)`), and whenever `α* ∈ (0, 1)`, every BMR-optimal `g* ∈ 𝒞` satisfies
both `isQROptimal P Y Xvec 𝒞 α* g*` and `0 ∈ varInterval P α* Z_{g*}`. -/
theorem bmr_subset_qr_of_closed_add_const [IsProbabilityMeasure P] {d : ℕ}
    (Y : Lp ℝ 1 P) (Xvec : Ω → (Fin d → ℝ)) (𝒞 : Set ((Fin d → ℝ) → ℝ))
    (hconv : Convex ℝ 𝒞)
    (hconst : ∀ f ∈ 𝒞, ∀ c : ℝ, (fun u ↦ f u + c) ∈ 𝒞)
    (x : ℝ) {fStar : (Fin d → ℝ) → ℝ} (hfStar : MemLp (fun ω ↦ fStar (Xvec ω)) 1 P)
    (hopt : isBMROptimal P Y Xvec 𝒞 x fStar) :
    ∃ αStar ∈ Set.Icc
        (P.real {ω | (regResidual P Y Xvec fStar hfStar) ω < 0})
        (P.real {ω | (regResidual P Y Xvec fStar hfStar) ω ≤ 0}),
      (∀ gStar : (Fin d → ℝ) → ℝ, isBMROptimal P Y Xvec 𝒞 x gStar →
        ∀ hgStar : MemLp (fun ω ↦ gStar (Xvec ω)) 1 P,
          αStar ∈ Set.Icc
              (P.real {ω | (regResidual P Y Xvec gStar hgStar) ω < 0})
              (P.real {ω | (regResidual P Y Xvec gStar hgStar) ω ≤ 0}) ∧
          ∀ f ∈ 𝒞, ∀ hf : MemLp (fun ω ↦ f (Xvec ω)) 1 P,
            αStar * l1PosPartMean P (regResidual P Y Xvec gStar hgStar) +
                (1 - αStar) * l1NegPartMean P (regResidual P Y Xvec gStar hgStar) ≤
              αStar * l1PosPartMean P (regResidual P Y Xvec f hf) +
                (1 - αStar) * l1NegPartMean P (regResidual P Y Xvec f hf)) ∧
      (αStar ∈ Set.Ioo (0 : ℝ) 1 →
        ∀ gStar : (Fin d → ℝ) → ℝ, isBMROptimal P Y Xvec 𝒞 x gStar →
          isQROptimal P Y Xvec 𝒞 αStar gStar ∧
          ∀ hgStar : MemLp (fun ω ↦ gStar (Xvec ω)) 1 P,
            (0 : ℝ) ∈ varInterval P αStar (regResidual P Y Xvec gStar hgStar)) := by
  obtain ⟨αStar, _, hpinball, hqr⟩ := bmr_subset_qr P Y Xvec 𝒞 hconv x hfStar hopt
  have hloc_of : ∀ gStar : (Fin d → ℝ) → ℝ, isBMROptimal P Y Xvec 𝒞 x gStar →
      ∀ hgStar : MemLp (fun ω ↦ gStar (Xvec ω)) 1 P,
        αStar ∈ Set.Icc
          (P.real {ω | (regResidual P Y Xvec gStar hgStar) ω < 0})
          (P.real {ω | (regResidual P Y Xvec gStar hgStar) ω ≤ 0}) := by
    intro gStar hgopt hgStar
    refine mem_Icc_real_of_forall_pinball_le_shift P
      (Z := regResidual P Y Xvec gStar hgStar) (α := αStar) fun c ↦ ?_
    have hmem : (fun u ↦ gStar u + c) ∈ 𝒞 := hconst gStar hgopt.1 c
    have hfc : MemLp (fun ω ↦ gStar (Xvec ω) + c) 1 P := hgStar.add (memLp_const c)
    rw [← regResidual_add_const P Y Xvec gStar hgStar c hfc]
    exact hpinball gStar hgopt hgStar _ hmem hfc
  refine ⟨αStar, hloc_of fStar hopt hfStar,
    fun gStar hgopt hgStar ↦ ⟨hloc_of gStar hgopt hgStar, hpinball gStar hgopt hgStar⟩,
    fun hαOpen gStar hgopt ↦ ⟨hqr hαOpen gStar hgopt, fun hgStar ↦ ?_⟩⟩
  exact (mem_varInterval_iff_mem_Icc_real P hαOpen
    (regResidual P Y Xvec gStar hgStar) 0).mpr (hloc_of gStar hgopt hgStar)

/-- **Theorem 4.1 (Interior Quantile Level Localization)**
(`\label{Th: equivalence of qr and bmr}`, `main.tex:923-940`):
When `𝒞` is convex and closed under adding constants, and the BMR-optimal residual `Z_{f*}` puts
positive probability on both `{Z_{f*} < 0}` and `{0 < Z_{f*}}`, the minimax level `α*` lies in
`(0, 1) ∩ [ℙ(Z_{f*} < 0), ℙ(Z_{f*} ≤ 0)]` and yields uniform QR optimality (`S_se ⊆ S_kb(α*)`),
`α* ∈ I(Z_{g*}) = [ℙ(Z_{g*} < 0), ℙ(Z_{g*} ≤ 0)]`, and `0 ∈ varInterval P α* Z_{g*}` for every
BMR-optimal `g* ∈ 𝒞`. -/
theorem bmr_subset_qr_interior [IsProbabilityMeasure P] {d : ℕ}
    (Y : Lp ℝ 1 P) (Xvec : Ω → (Fin d → ℝ)) (𝒞 : Set ((Fin d → ℝ) → ℝ))
    (hconv : Convex ℝ 𝒞)
    (hconst : ∀ f ∈ 𝒞, ∀ c : ℝ, (fun u ↦ f u + c) ∈ 𝒞)
    (x : ℝ) {fStar : (Fin d → ℝ) → ℝ} (hfStar : MemLp (fun ω ↦ fStar (Xvec ω)) 1 P)
    (hopt : isBMROptimal P Y Xvec 𝒞 x fStar)
    (hnegPos : 0 < P.real {ω | (regResidual P Y Xvec fStar hfStar) ω < 0})
    (hposPos : 0 < P.real {ω | 0 < (regResidual P Y Xvec fStar hfStar) ω}) :
    ∃ αStar ∈ Set.Ioo (0 : ℝ) 1,
      αStar ∈ Set.Icc
          (P.real {ω | (regResidual P Y Xvec fStar hfStar) ω < 0})
          (P.real {ω | (regResidual P Y Xvec fStar hfStar) ω ≤ 0}) ∧
        ∀ gStar : (Fin d → ℝ) → ℝ, isBMROptimal P Y Xvec 𝒞 x gStar →
          isQROptimal P Y Xvec 𝒞 αStar gStar ∧
          ∀ hgStar : MemLp (fun ω ↦ gStar (Xvec ω)) 1 P,
            αStar ∈ Set.Icc
                (P.real {ω | (regResidual P Y Xvec gStar hgStar) ω < 0})
                (P.real {ω | (regResidual P Y Xvec gStar hgStar) ω ≤ 0}) ∧
              (0 : ℝ) ∈ varInterval P αStar (regResidual P Y Xvec gStar hgStar) := by
  obtain ⟨αStar, hloc, huni, hqr⟩ :=
    bmr_subset_qr_of_closed_add_const P Y Xvec 𝒞 hconv hconst x hfStar hopt
  have hle_compl :
      P.real {ω | (regResidual P Y Xvec fStar hfStar) ω ≤ 0} =
        1 - P.real {ω | 0 < (regResidual P Y Xvec fStar hfStar) ω} := by
    have heq : {ω | 0 < (regResidual P Y Xvec fStar hfStar) ω} =
        {ω | (regResidual P Y Xvec fStar hfStar) ω ≤ 0}ᶜ := by ext ω; simp [not_le]
    rw [heq, measureReal_compl
      (measurableSet_le (L1.measurable_coeFn _) measurable_const), probReal_univ]
    ring
  have hαOpen : αStar ∈ Set.Ioo (0 : ℝ) 1 := ⟨hnegPos.trans_le hloc.1, by linarith [hloc.2]⟩
  have hqrOpen := hqr hαOpen
  refine ⟨αStar, hαOpen, hloc, fun gStar hgopt ↦ ?_⟩
  obtain ⟨hqr_g, hvar_g⟩ := hqrOpen gStar hgopt
  exact ⟨hqr_g, fun hgStar ↦ ⟨(huni gStar hgopt hgStar).1, hvar_g hgStar⟩⟩

end EquivalenceQRBMR

/-! ### Affine Function Class `Lin(ℝ^d)` -/

section AffineClass

/-- Affine predictor `f(u) = c₀ + ∑ j, c_j * u_j` on `Fin d → ℝ`. -/
def affineFn {d : ℕ} (c₀ : ℝ) (c : Fin d → ℝ) (u : Fin d → ℝ) : ℝ :=
  c₀ + ∑ j : Fin d, c j * u j

/-- Definitional equality for `affineFn`. -/
lemma affineFn_def {d : ℕ} (c₀ : ℝ) (c : Fin d → ℝ) :
    affineFn c₀ c = fun u : Fin d → ℝ ↦ c₀ + ∑ j : Fin d, c j * u j := by rfl

/-- Pointwise evaluation of `affineFn`. -/
@[simp, grind =] lemma affineFn_apply {d : ℕ} (c₀ : ℝ) (c : Fin d → ℝ) (u : Fin d → ℝ) :
    affineFn c₀ c u = c₀ + ∑ j : Fin d, c j * u j := by rfl

/-- The class `Lin(ℝ^d)` of affine functions on `Fin d → ℝ`. -/
def linClass (d : ℕ) : Set ((Fin d → ℝ) → ℝ) :=
  {f | ∃ (c₀ : ℝ) (c : Fin d → ℝ), f = affineFn c₀ c}

/-- Membership characterization for `linClass`. -/
@[simp, grind =] lemma mem_linClass_iff {d : ℕ} {f : (Fin d → ℝ) → ℝ} :
    f ∈ linClass d ↔ ∃ (c₀ : ℝ) (c : Fin d → ℝ), f = affineFn c₀ c := Iff.rfl

lemma affineFn_mem_linClass {d : ℕ} (c₀ : ℝ) (c : Fin d → ℝ) :
    affineFn c₀ c ∈ linClass d := ⟨c₀, c, rfl⟩

lemma linClass_closed_add_const (d : ℕ) :
    ∀ f ∈ linClass d, ∀ k : ℝ, (fun u ↦ f u + k) ∈ linClass d := by
  rintro f ⟨c₀, c, rfl⟩ k
  refine ⟨c₀ + k, c, funext fun u ↦ ?_⟩
  simp only [affineFn_apply]
  ring

lemma convex_linClass (d : ℕ) : Convex ℝ (linClass d) := by
  rintro _ ⟨c₀, c, rfl⟩ _ ⟨b₀, b, rfl⟩ a t _ _ _
  refine ⟨a * c₀ + t * b₀, fun j ↦ a * c j + t * b j, funext fun u ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, affineFn_apply, mul_add, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  ring

lemma measurable_affineFn {d : ℕ} (c₀ : ℝ) (c : Fin d → ℝ) :
    Measurable (affineFn c₀ c) := by
  have hcont : Continuous (affineFn c₀ c) := by
    rw [affineFn_def]
    fun_prop
  exact hcont.measurable

lemma measurable_linClass {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : f ∈ linClass d) :
    Measurable f := by
  obtain ⟨c₀, c, rfl⟩ := mem_linClass_iff.mp hf
  exact measurable_affineFn c₀ c

lemma memLp_affineFn {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {d : ℕ} {Xvec : Ω → (Fin d → ℝ)} (hX : ∀ j : Fin d, MemLp (fun ω ↦ Xvec ω j) 1 P)
    (c₀ : ℝ) (c : Fin d → ℝ) :
    MemLp (fun ω ↦ affineFn c₀ c (Xvec ω)) 1 P := by
  have hsum : ∀ s : Finset (Fin d), MemLp (fun ω ↦ ∑ j ∈ s, c j * Xvec ω j) 1 P := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact MemLp.zero
    | insert j s hj ih =>
      have hterm : MemLp (fun ω ↦ c j * Xvec ω j) 1 P := (hX j).const_mul (c j)
      have hadd := hterm.add ih
      convert hadd using 1
      ext ω
      simp [Finset.sum_insert hj]
  exact (memLp_const c₀).add (hsum Finset.univ)

end AffineClass

end Papers.arxiv_2603_26901
