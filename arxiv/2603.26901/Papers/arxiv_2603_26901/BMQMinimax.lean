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

public import Papers.arxiv_2603_26901.BMQQuantile

/-!
# Biased Mean Quadrangle: Minimax Equivalence and Portfolio Optimization

This module formalizes Proposition 3.7, Corollary 3.8, and Example 3.1 of Malandii and Uryasev
(`arXiv:2603.26901v1`), establishing Sion minimax duality, saddle-point existence, and argmin
inclusion between superexpectation deviation/risk and CVaR deviation/risk, together with their
specialization to expectation-constrained and multi-asset portfolio optimization.

## Main declarations

* `Papers.arxiv_2603_26901.bmqKusuokaKernel`,
  `Papers.arxiv_2603_26901.isGreatest_bmqDeviation_bmqKusuokaKernel`,
  `Papers.arxiv_2603_26901.bmqDeviation_eq_sSup_bmqKusuokaKernel`,
  `Papers.arxiv_2603_26901.bmqDeviation_minimax_duality`,
  `Papers.arxiv_2603_26901.bmqDeviation_saddlePoint_argmin_inclusion`,
  `Papers.arxiv_2603_26901.exists_saddlePoint_bmqDeviation_of_isMinOn`,
  `exists_saddlePoint_bmqDeviation_of_isCompact`: Proposition 3.7, Sion minimax duality,
  saddle-point existence, and argmin inclusion
  between superexpectation deviation and CVaR deviation.
* `Papers.arxiv_2603_26901.expectationSlice`,
  `Papers.arxiv_2603_26901.bmqRisk_minimax_duality_expectationSlice`,
  `Papers.arxiv_2603_26901.bmqRisk_saddlePoint_argmin_inclusion_expectationSlice`,
  `Papers.arxiv_2603_26901.exists_saddlePoint_bmqRisk_of_isMinOn_expectationSlice`:
  Corollary 3.8, equivalence of superexpectation risk and CVaR
  minimization under an expectation constraint `𝔼[X] = μ`.
* `Papers.arxiv_2603_26901.portfolioSlice`,
  `Papers.arxiv_2603_26901.portfolio_risk_minimax_duality`,
  `Papers.arxiv_2603_26901.portfolio_risk_saddlePoint_argmin_inclusion`,
  `exists_saddlePoint_portfolio_of_isMinOn`: Example 3.1, equivalence of superexpectation risk
  and CVaR portfolio
  optimization over convex portfolio losses `-∑ w_i X_i` with `∑ w_i = 1` and `𝔼[-X] = μ > 0`.

## Source correspondence

* Proposition 3.7 (`\label{prop:equivalence}`, `main.tex:826-860`): `bmqKusuokaKernel`,
  `bmqKusuokaKernel_eq_quantileDeviation`, `isGreatest_bmqDeviation_bmqKusuokaKernel`,
  `bmqDeviation_eq_sSup_bmqKusuokaKernel`, `bmqDeviation_minimax_duality`,
  `bmqDeviation_saddlePoint_argmin_inclusion`, `exists_saddlePoint_bmqDeviation_of_isMinOn`,
  `exists_saddlePoint_bmqDeviation_of_isCompact`.
* Corollary 3.8 (`\label{risk opt cor}`, `main.tex:866-877`): `expectationSlice`,
  `bmqRisk_minimax_duality_expectationSlice`,
  `bmqRisk_saddlePoint_argmin_inclusion_expectationSlice`,
  `exists_saddlePoint_bmqRisk_of_isMinOn_expectationSlice`.
* Example 3.1 (`\label{portfolio opt example}`, `main.tex:879-886`): `portfolioSlice`,
  `portfolio_risk_minimax_duality`, `portfolio_risk_saddlePoint_argmin_inclusion`,
  `exists_saddlePoint_portfolio_of_isMinOn`.

## Formalization notes

See `Papers/arxiv_2603_26901/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2603_26901/Counterexamples.lean`:
1. In Proposition 3.7 (`main.tex:835-859`), at a saddle point `(X*, α*)` of the Kusuoka kernel on
   `𝒳 × [0, 1]`, every `X' ∈ argmin_{𝒳} D_x` satisfies
   `α* ∈ [ℙ(X' < x + 𝔼[X']), ℙ(X' ≤ x + 𝔼[X'])]` and (when `α* < 1`) minimizes `D_{α*}` on `𝒳`,
   while any `X' ∈ argmin_{𝒳} D_{α*}` minimizes `L_x(·, α*)` on `𝒳` and minimizes `D_x` on `𝒳`
   provided `α* ∈ [ℙ(X' < x + 𝔼[X']), ℙ(X' ≤ x + 𝔼[X'])]` (unconditional equality of argmin
   sets can fail).
2. Corollary 3.8 (`main.tex:870`) and Example 3.1 (`main.tex:883`) assert an interior level
   `α ∈ (0, 1)`; in general the dual minimax multiplier `α*` ranges over `[0, 1]` and can hit `0`
   or `1` when the optimal portfolio/random variable has an atom at the boundary or the shift `x`
   lies outside its support.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2603_26901

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)

/-! ### Proposition 3.7: Minimax Duality and Saddle-Point Argmin Inclusion -/

section Proposition33

/-- Continuous convex–concave Kusuoka kernel
`L_x(X, α) = (1 - α) CVaR_α(X - 𝔼[X]) - (1 - α) x₊ - α x₋` on `Lp ℝ 1 P × [0, 1]`. -/
noncomputable def bmqKusuokaKernel [IsFiniteMeasure P] (x : ℝ) (X : Lp ℝ 1 P) (α : ℝ) : ℝ :=
  cvarScaled P α (X - l1Const P (l1Mean P X)) - (1 - α) * posPart x - α * negPart x

/-- Definitional equality for `bmqKusuokaKernel`. -/
lemma bmqKusuokaKernel_def [IsFiniteMeasure P] (x : ℝ) :
    bmqKusuokaKernel P x = fun (X : Lp ℝ 1 P) (α : ℝ) ↦
      cvarScaled P α (X - l1Const P (l1Mean P X)) - (1 - α) * posPart x - α * negPart x := by rfl

/-- Pointwise evaluation of `bmqKusuokaKernel`. -/
@[simp, grind =] lemma bmqKusuokaKernel_apply [IsFiniteMeasure P] (x : ℝ) (X : Lp ℝ 1 P) (α : ℝ) :
    bmqKusuokaKernel P x X α =
      cvarScaled P α (X - l1Const P (l1Mean P X)) - (1 - α) * posPart x - α * negPart x := by rfl

lemma bmqKusuokaKernel_eq_quantileDeviation [IsProbabilityMeasure P] (x : ℝ) (X : Lp ℝ 1 P)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) (hα1 : α ≠ 1) :
    bmqKusuokaKernel P x X α =
      (1 - α) * (quantileDeviation P α X - posPart x) - α * negPart x := by
  rw [bmqKusuokaKernel_apply, cvarScaled_sub_l1Const P hα,
    cvarScaled_eq_mul_cvar P hα1, quantileDeviation_apply]
  ring

lemma bmqKusuokaKernel_one [IsFiniteMeasure P] (x : ℝ) (X : Lp ℝ 1 P) :
    bmqKusuokaKernel P x X 1 = -negPart x := by
  simp [bmqKusuokaKernel_apply]

private lemma cvarScaled_nonneg_of_mean_zero [IsProbabilityMeasure P] {α : ℝ}
    (hα : α ∈ Icc (0 : ℝ) 1) {Z : Lp ℝ 1 P} (hZ : l1Mean P Z = 0) :
    0 ≤ cvarScaled P α Z := by
  rcases eq_or_lt_of_le hα.2 with rfl | hα1
  · rw [cvarScaled_one]
  have : IsProbabilityMeasure (P.map Z) := inferInstance
  have hint : Integrable id (P.map Z) :=
    (integrable_map_measure aestronglyMeasurable_id (L1.aemeasurable_coeFn Z)).mpr
      (L1.integrable_coeFn Z)
  have hle := integral_le_expectedShortfall hint ⟨hα.1, hα1⟩
  have hid : ∫ x, x ∂(P.map Z) = ∫ ω, Z ω ∂P :=
    integral_map (L1.aemeasurable_coeFn Z) aestronglyMeasurable_id
  rw [cvarScaled_eq_mul_cvar P (ne_of_lt hα1), cvar_apply, l1ExpectedShortfall_apply,
    rvExpectedShortfall_apply]
  rw [l1Mean_apply] at hZ
  exact mul_nonneg (sub_nonneg.mpr hα.2) (by linarith)

/-- `D_x(X)` is the maximum over `α ∈ [0, 1]` of `bmqKusuokaKernel P x X α`. -/
theorem isGreatest_bmqDeviation_bmqKusuokaKernel [IsProbabilityMeasure P] (x : ℝ) (X : Lp ℝ 1 P) :
    IsGreatest ((fun α : ℝ ↦ bmqKusuokaKernel P x X α) '' Icc (0 : ℝ) 1) (bmqDeviation P x X) := by
  rw [Set.image_congr (g := fun α : ℝ ↦
    cvarScaled P α X - (1 - α) * l1Mean P X - (1 - α) * posPart x - α * negPart x)
    (fun α hα ↦ by rw [bmqKusuokaKernel_apply, cvarScaled_sub_l1Const P hα])]
  exact isGreatest_bmqDeviation_quantile P x X

/-- `D_x(X) = sup_{α ∈ [0, 1]} bmqKusuokaKernel P x X α`. -/
theorem bmqDeviation_eq_sSup_bmqKusuokaKernel [IsProbabilityMeasure P] (x : ℝ) (X : Lp ℝ 1 P) :
    bmqDeviation P x X = sSup ((fun α : ℝ ↦ bmqKusuokaKernel P x X α) '' Icc (0 : ℝ) 1) :=
  (isGreatest_bmqDeviation_bmqKusuokaKernel P x X).csSup_eq.symm

private lemma bmqKusuokaKernel_continuous_left [IsProbabilityMeasure P] (x : ℝ) {α : ℝ}
    (hα : α ∈ Icc (0 : ℝ) 1) :
    Continuous fun X : Lp ℝ 1 P ↦ bmqKusuokaKernel P x X α := by
  rcases eq_or_lt_of_le hα.1 with rfl | hα0
  · rw [show (fun X : Lp ℝ 1 P ↦ bmqKusuokaKernel P x X 0) = fun _ ↦ -posPart x from funext fun X ↦
      by rw [bmqKusuokaKernel_apply, cvarScaled_zero, l1Mean_sub, l1Mean_l1Const, sub_self]; ring]
    exact continuous_const
  rcases eq_or_lt_of_le hα.2 with rfl | hα1
  · rw [show (fun X : Lp ℝ 1 P ↦ bmqKusuokaKernel P x X 1) = fun _ ↦ -negPart x from
      funext (bmqKusuokaKernel_one P x)]
    exact continuous_const
  rw [show (fun X : Lp ℝ 1 P ↦ bmqKusuokaKernel P x X α) = fun X ↦
      (1 - α) * (quantileDeviation P α X - posPart x) - α * negPart x from
    funext fun X ↦ bmqKusuokaKernel_eq_quantileDeviation P x X hα (ne_of_lt hα1)]
  have hdev_cont : Continuous (quantileDeviation P α) :=
    ((isRegularDeviation_iff P).mp
      ((isRegularRiskQuadrangle_iff P).mp (isRegularRiskQuadrangle_quantile P ⟨hα0, hα1⟩)).2.1).1
  exact (continuous_const.mul (hdev_cont.sub continuous_const)).sub continuous_const

private lemma bmqKusuokaKernel_convexOn_left [IsProbabilityMeasure P] (x : ℝ) {α : ℝ}
    (hα : α ∈ Icc (0 : ℝ) 1) :
    ConvexOn ℝ Set.univ (fun X : Lp ℝ 1 P ↦ bmqKusuokaKernel P x X α) := by
  rcases eq_or_lt_of_le hα.1 with rfl | hα0
  · rw [show (fun X : Lp ℝ 1 P ↦ bmqKusuokaKernel P x X 0) = fun _ ↦ -posPart x from funext fun X ↦
      by rw [bmqKusuokaKernel_apply, cvarScaled_zero, l1Mean_sub, l1Mean_l1Const, sub_self]; ring]
    exact convexOn_const _ convex_univ
  rcases eq_or_lt_of_le hα.2 with rfl | hα1
  · rw [show (fun X : Lp ℝ 1 P ↦ bmqKusuokaKernel P x X 1) = fun _ ↦ -negPart x from
      funext (bmqKusuokaKernel_one P x)]
    exact convexOn_const _ convex_univ
  rw [show (fun X : Lp ℝ 1 P ↦ bmqKusuokaKernel P x X α) = fun X ↦
      (1 - α) * (quantileDeviation P α X - posPart x) - α * negPart x from
    funext fun X ↦ bmqKusuokaKernel_eq_quantileDeviation P x X hα (ne_of_lt hα1)]
  have hdev_conv : ConvexOn ℝ Set.univ (quantileDeviation P α) :=
    ((isRegularDeviation_iff P).mp
      ((isRegularRiskQuadrangle_iff P).mp (isRegularRiskQuadrangle_quantile P ⟨hα0, hα1⟩)).2.1).2.1
  exact ((hdev_conv.sub (concaveOn_const _ convex_univ)).smul (sub_nonneg.mpr hα.2)).sub
    (concaveOn_const _ convex_univ)

private lemma bmqKusuokaKernel_continuousOn_right [IsProbabilityMeasure P] (x : ℝ)
    (X : Lp ℝ 1 P) :
    ContinuousOn (fun α : ℝ ↦ bmqKusuokaKernel P x X α) (Icc (0 : ℝ) 1) := by
  rw [bmqKusuokaKernel_def]
  exact ((cvarScaled_continuousOn_Icc P (X - l1Const P (l1Mean P X))).sub
    (((continuous_const.sub continuous_id).mul continuous_const).continuousOn)).sub
    ((continuous_id.mul continuous_const).continuousOn)

private lemma bmqKusuokaKernel_concaveOn_right [IsProbabilityMeasure P] (x : ℝ)
    (X : Lp ℝ 1 P) :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun α : ℝ ↦ bmqKusuokaKernel P x X α) := by
  rw [bmqKusuokaKernel_def]
  have haff : ConvexOn ℝ (Icc (0 : ℝ) 1)
      (fun α : ℝ ↦ (1 - α) * posPart x + α * negPart x) := by
    refine ⟨convex_Icc 0 1, fun α _ β _ a b _ _ hab ↦ ?_⟩
    simp only [smul_eq_mul]
    rw [show 1 - (a * α + b * β) = a * (1 - α) + b * (1 - β) by linear_combination -hab]
    linarith [show (a * (1 - α) + b * (1 - β)) * posPart x + (a * α + b * β) * negPart x =
      a * ((1 - α) * posPart x + α * negPart x) +
        b * ((1 - β) * posPart x + β * negPart x) by ring]
  rw [show (fun α : ℝ ↦
      cvarScaled P α (X - l1Const P (l1Mean P X)) - (1 - α) * posPart x - α * negPart x) =
      fun α : ℝ ↦ cvarScaled P α (X - l1Const P (l1Mean P X)) -
        ((1 - α) * posPart x + α * negPart x) from funext fun α ↦ by ring]
  exact (cvarScaled_concaveOn_Icc P (X - l1Const P (l1Mean P X))).sub haff

private lemma bmqKusuokaKernel_bddBelow [IsProbabilityMeasure P] (x : ℝ)
    (𝒳 : Set (Lp ℝ 1 P)) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    BddBelow ((fun X : Lp ℝ 1 P ↦ bmqKusuokaKernel P x X α) '' 𝒳) := by
  refine ⟨-(1 - α) * posPart x - α * negPart x, fun _ ⟨X, _, h⟩ ↦ ?_⟩
  have hmean : l1Mean P (X - l1Const P (l1Mean P X)) = 0 := by
    rw [l1Mean_sub, l1Mean_l1Const, sub_self]
  dsimp only at h
  rw [← h, bmqKusuokaKernel_apply]
  linarith [cvarScaled_nonneg_of_mean_zero P hα hmean]

/-- **Proposition 3.7 (Minimax duality for superexpectation deviation)**
(`\label{prop:equivalence}`, `main.tex:826-848`): for any nonempty convex set `𝒳 ⊆ Lp ℝ 1 P` and
any `x : ℝ`, there exists `α* ∈ [0, 1]` such that
`inf_{X ∈ 𝒳} L_x(X, α*) = inf_{X ∈ 𝒳} D_x(X)`. -/
theorem bmqDeviation_minimax_duality [IsProbabilityMeasure P] (x : ℝ)
    {𝒳 : Set (Lp ℝ 1 P)} (h𝒳_ne : 𝒳.Nonempty) (h𝒳_conv : Convex ℝ 𝒳) :
    ∃ αStar ∈ Set.Icc (0 : ℝ) 1,
      sInf ((fun X ↦ bmqKusuokaKernel P x X αStar) '' 𝒳) =
        sInf ((bmqDeviation P x) '' 𝒳) := by
  obtain ⟨αStar, hαStar, hval, _⟩ :=
    Optimization.exists_sInf_eq_minimaxValue_of_quasiconvexOn
      (X := 𝒳) (Y := Set.Icc (0 : ℝ) 1) (L := bmqKusuokaKernel P x)
      h𝒳_ne ⟨0, ⟨le_rfl, zero_le_one⟩⟩ isCompact_Icc
      (fun α hα ↦ bmqKusuokaKernel_bddBelow P x 𝒳 hα)
      (fun α hα ↦ (bmqKusuokaKernel_continuous_left P x hα).continuousOn.lowerSemicontinuousOn)
      (fun α hα ↦ ((bmqKusuokaKernel_convexOn_left P x hα).subset (subset_univ _)
        h𝒳_conv).quasiconvexOn)
      (fun X _ ↦ (bmqKusuokaKernel_continuousOn_right P x X).upperSemicontinuousOn)
      (fun X _ ↦ (bmqKusuokaKernel_concaveOn_right P x X).quasiconcaveOn)
  refine ⟨αStar, hαStar, ?_⟩
  rw [hval, GameTheory.minimaxValue_def]
  congr 1; ext y; simp only [Set.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨X, hX, rfl⟩; exact ⟨X, hX, bmqDeviation_eq_sSup_bmqKusuokaKernel P x X⟩
  · rintro ⟨X, hX, rfl⟩; exact ⟨X, hX, (bmqDeviation_eq_sSup_bmqKusuokaKernel P x X).symm⟩

/-- **Proposition 3.7 (Saddle-point optimality, quantile localization, and argmin inclusion)**
(`\label{prop:equivalence}`, `main.tex:826-860`): if `(X*, α*) ∈ 𝒳 × [0, 1]` is a saddle point of
`bmqKusuokaKernel P x` on `𝒳 × [0, 1]`, then:
1. `X*` minimizes `D_x` on `𝒳`;
2. every minimizer `X'` of `D_x` on `𝒳` satisfies
   `α* ∈ [ℙ(X' < x + 𝔼[X']), ℙ(X' ≤ x + 𝔼[X'])]`;
3. when `α* < 1`, every minimizer `X'` of `D_x` on `𝒳` also minimizes `D_{α*}` on `𝒳` with
   `α* ∈ [ℙ(X' < x + 𝔼[X']), ℙ(X' ≤ x + 𝔼[X'])]`, and every minimizer `X'` of `D_{α*}` on `𝒳`
   minimizes `L_x(·, α*)` on `𝒳` and minimizes `D_x` on `𝒳` whenever
   `α* ∈ [ℙ(X' < x + 𝔼[X']), ℙ(X' ≤ x + 𝔼[X'])]`. -/
theorem bmqDeviation_saddlePoint_argmin_inclusion [IsProbabilityMeasure P] (x : ℝ)
    {𝒳 : Set (Lp ℝ 1 P)} {XStar : Lp ℝ 1 P} {αStar : ℝ}
    (hXStar : XStar ∈ 𝒳) (hαStar : αStar ∈ Set.Icc (0 : ℝ) 1)
    (hsaddle : IsSaddlePointOn 𝒳 (Set.Icc (0 : ℝ) 1) (bmqKusuokaKernel P x) XStar αStar) :
    IsMinOn (bmqDeviation P x) 𝒳 XStar ∧
      (∀ X' ∈ 𝒳, IsMinOn (bmqDeviation P x) 𝒳 X' →
        αStar ∈ Set.Icc (P.real {ω | X' ω < x + l1Mean P X'})
          (P.real {ω | X' ω ≤ x + l1Mean P X'})) ∧
      (αStar < 1 →
        (∀ X' ∈ 𝒳, IsMinOn (bmqDeviation P x) 𝒳 X' →
          IsMinOn (quantileDeviation P αStar) 𝒳 X' ∧
            αStar ∈ Set.Icc (P.real {ω | X' ω < x + l1Mean P X'})
              (P.real {ω | X' ω ≤ x + l1Mean P X'})) ∧
        ∀ X' ∈ 𝒳, IsMinOn (quantileDeviation P αStar) 𝒳 X' →
          IsMinOn (fun X ↦ bmqKusuokaKernel P x X αStar) 𝒳 X' ∧
            (αStar ∈ Set.Icc (P.real {ω | X' ω < x + l1Mean P X'})
                (P.real {ω | X' ω ≤ x + l1Mean P X'}) →
              IsMinOn (bmqDeviation P x) 𝒳 X')) := by
  have hloc_iff : ∀ Y : Lp ℝ 1 P,
      bmqDeviation P x Y = bmqKusuokaKernel P x Y αStar ↔
        αStar ∈ Set.Icc (P.real {ω | Y ω < x + l1Mean P Y})
          (P.real {ω | Y ω ≤ x + l1Mean P Y}) := by
    intro Y
    have hse : bmqDeviation P x Y = bmqKusuokaKernel P x Y αStar ↔
        superExp P (Y - l1Const P (l1Mean P Y)) x =
          αStar * x + cvarScaled P αStar (Y - l1Const P (l1Mean P Y)) := by
      rw [bmqDeviation_eq_superExp_sub, bmqKusuokaKernel_apply]
      have hx : αStar * (x - posPart x) = αStar * (-negPart x) :=
        congrArg (αStar * ·) (by linarith [posPart_sub_negPart x])
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [hse, mem_Icc_real_iff_superExp_eq P (Y - l1Const P (l1Mean P Y)) x hαStar]
    have hae_lt : {ω | (Y - l1Const P (l1Mean P Y)) ω < x} =ᵐ[P]
        {ω | Y ω < x + l1Mean P Y} := by
      filter_upwards [coeFn_sub_l1Const P Y (l1Mean P Y)] with ω hsub
      rw [hsub]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    have hae_le : {ω | (Y - l1Const P (l1Mean P Y)) ω ≤ x} =ᵐ[P]
        {ω | Y ω ≤ x + l1Mean P Y} := by
      filter_upwards [coeFn_sub_l1Const P Y (l1Mean P Y)] with ω hsub
      rw [hsub]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [measureReal_congr hae_lt, measureReal_congr hae_le]
  have hgreat := isGreatest_bmqDeviation_bmqKusuokaKernel P x XStar
  have hval : bmqDeviation P x XStar = bmqKusuokaKernel P x XStar αStar := by
    refine le_antisymm ?_ (hgreat.2 ⟨αStar, hαStar, rfl⟩)
    rcases hgreat.1 with ⟨α, hα, hα_eq⟩
    rw [← hα_eq]; exact hsaddle XStar hXStar α hα
  have hmin_bmq : IsMinOn (bmqDeviation P x) 𝒳 XStar := by
    rw [isMinOn_iff]; intro X hX; rw [hval]
    exact (hsaddle X hX αStar hαStar).trans
      ((isGreatest_bmqDeviation_bmqKusuokaKernel P x X).2 ⟨αStar, hαStar, rfl⟩)
  have hfwd_eq : ∀ X' ∈ 𝒳, IsMinOn (bmqDeviation P x) 𝒳 X' →
      bmqKusuokaKernel P x X' αStar = bmqKusuokaKernel P x XStar αStar ∧
        αStar ∈ Set.Icc (P.real {ω | X' ω < x + l1Mean P X'})
          (P.real {ω | X' ω ≤ x + l1Mean P X'}) := by
    intro X' hX' hmin_X'
    have h_eq : bmqDeviation P x X' = bmqKusuokaKernel P x XStar αStar := by
      rw [← hval]
      exact le_antisymm (isMinOn_iff.mp hmin_X' XStar hXStar)
        (isMinOn_iff.mp hmin_bmq X' hX')
    have hk_eq : bmqDeviation P x X' = bmqKusuokaKernel P x X' αStar :=
      le_antisymm (h_eq.le.trans (hsaddle X' hX' αStar hαStar))
        ((isGreatest_bmqDeviation_bmqKusuokaKernel P x X').2 ⟨αStar, hαStar, rfl⟩)
    exact ⟨hk_eq.symm.trans h_eq, (hloc_iff X').mp hk_eq⟩
  refine ⟨hmin_bmq, fun X' hX' hmin_X' ↦ (hfwd_eq X' hX' hmin_X').2, fun hα1 ↦ ?_⟩
  have h1α : 0 < 1 - αStar := sub_pos.mpr hα1
  refine ⟨fun X' hX' hmin_X' ↦ ?_, fun X' _hX' hmin_X' ↦ ?_⟩
  · obtain ⟨hk_eq, hloc'⟩ := hfwd_eq X' hX' hmin_X'
    refine ⟨?_, hloc'⟩
    rw [isMinOn_iff]; intro X hX
    have hle : bmqKusuokaKernel P x X' αStar ≤ bmqKusuokaKernel P x X αStar :=
      hk_eq.le.trans (hsaddle X hX αStar hαStar)
    rw [bmqKusuokaKernel_eq_quantileDeviation P x X' hαStar (ne_of_lt hα1),
      bmqKusuokaKernel_eq_quantileDeviation P x X hαStar (ne_of_lt hα1)] at hle
    have hsub := le_of_mul_le_mul_left (show (1 - αStar) *
      (quantileDeviation P αStar X' - posPart x) ≤
      (1 - αStar) * (quantileDeviation P αStar X - posPart x) by linarith) h1α
    linarith
  · have hk_le : bmqKusuokaKernel P x X' αStar ≤ bmqKusuokaKernel P x XStar αStar := by
      rw [bmqKusuokaKernel_eq_quantileDeviation P x X' hαStar (ne_of_lt hα1),
        bmqKusuokaKernel_eq_quantileDeviation P x XStar hαStar (ne_of_lt hα1)]
      have hmul : (1 - αStar) * (quantileDeviation P αStar X' - posPart x) ≤
          (1 - αStar) * (quantileDeviation P αStar XStar - posPart x) :=
        mul_le_mul_of_nonneg_left (by linarith [isMinOn_iff.mp hmin_X' XStar hXStar]) h1α.le
      linarith
    refine ⟨by rw [isMinOn_iff]; intro X hX; exact hk_le.trans (hsaddle X hX αStar hαStar),
      fun hloc' ↦ ?_⟩
    rw [isMinOn_iff]; intro X hX; rw [(hloc_iff X').mpr hloc']
    exact hk_le.trans (hval ▸ isMinOn_iff.mp hmin_bmq X hX)

/-- **Existence of a saddle point from a minimizer** (Proposition 3.7, `main.tex:834, 847-849`):
when `𝒳 ⊆ Lp ℝ 1 P` is convex and `X* ∈ 𝒳` attains the minimum of `bmqDeviation P x` on `𝒳`,
there exists `α* ∈ [0, 1]` such that `(X*, α*)` is a saddle point of `bmqKusuokaKernel P x` on
`𝒳 × [0, 1]`. -/
theorem exists_saddlePoint_bmqDeviation_of_isMinOn [IsProbabilityMeasure P] (x : ℝ)
    {𝒳 : Set (Lp ℝ 1 P)} (h𝒳_conv : Convex ℝ 𝒳) {XStar : Lp ℝ 1 P}
    (hXStar : XStar ∈ 𝒳) (hmin : IsMinOn (bmqDeviation P x) 𝒳 XStar) :
    ∃ αStar ∈ Set.Icc (0 : ℝ) 1,
      IsSaddlePointOn 𝒳 (Set.Icc (0 : ℝ) 1) (bmqKusuokaKernel P x) XStar αStar := by
  obtain ⟨αStar, hαStar, hdual⟩ := bmqDeviation_minimax_duality P x ⟨XStar, hXStar⟩ h𝒳_conv
  have hinf_eq : sInf ((bmqDeviation P x) '' 𝒳) = bmqDeviation P x XStar := by
    refine le_antisymm (csInf_le ⟨0, ?_⟩ ⟨XStar, hXStar, rfl⟩)
      (le_csInf (Set.Nonempty.image _ ⟨XStar, hXStar⟩) fun _ ⟨X, hX, h⟩ ↦
        h ▸ isMinOn_iff.mp hmin X hX)
    rintro _ ⟨X, _, rfl⟩; rw [← bmqError_bmqStatistic P x X]; exact bmqError_nonneg P x _
  refine ⟨αStar, hαStar, fun X hX α hα ↦ ?_⟩
  have h1 : bmqKusuokaKernel P x XStar α ≤ bmqDeviation P x XStar :=
    (isGreatest_bmqDeviation_bmqKusuokaKernel P x XStar).2 ⟨α, hα, rfl⟩
  have h2 : sInf ((fun Y ↦ bmqKusuokaKernel P x Y αStar) '' 𝒳) ≤
      bmqKusuokaKernel P x X αStar :=
    csInf_le (bmqKusuokaKernel_bddBelow P x 𝒳 hαStar) ⟨X, hX, rfl⟩
  linarith

/-- **Existence of a saddle point on compact convex sets** (Proposition 3.7,
`main.tex:847-849`): when `𝒳 ⊆ Lp ℝ 1 P` is nonempty, compact, and convex, `bmqKusuokaKernel P x`
admits a saddle point `(X*, α*) ∈ 𝒳 × [0, 1]`. -/
theorem exists_saddlePoint_bmqDeviation_of_isCompact [IsProbabilityMeasure P] (x : ℝ)
    {𝒳 : Set (Lp ℝ 1 P)} (h𝒳_ne : 𝒳.Nonempty) (h𝒳_comp : IsCompact 𝒳) (h𝒳_conv : Convex ℝ 𝒳) :
    ∃ XStar ∈ 𝒳, ∃ αStar ∈ Set.Icc (0 : ℝ) 1,
      IsSaddlePointOn 𝒳 (Set.Icc (0 : ℝ) 1) (bmqKusuokaKernel P x) XStar αStar := by
  obtain ⟨XStar, hXStar, hmin⟩ :=
    h𝒳_comp.exists_isMinOn h𝒳_ne (bmqDeviation_continuous P x).continuousOn
  obtain ⟨αStar, hαStar, hsaddle⟩ :=
    exists_saddlePoint_bmqDeviation_of_isMinOn P x h𝒳_conv hXStar hmin
  exact ⟨XStar, hXStar, αStar, hαStar, hsaddle⟩

/-! ### Corollary 3.8 and Example 3.1: Risk Minimization and Portfolio Optimization -/

/-- Expectation-constrained slice `𝒳_μ = {X ∈ 𝒳 | 𝔼[X] = μ}` of a feasible set `𝒳 ⊆ Lp ℝ 1 P`
(Corollary 3.8, `main.tex:868`). -/
def expectationSlice (𝒳 : Set (Lp ℝ 1 P)) (μ : ℝ) : Set (Lp ℝ 1 P) :=
  {X ∈ 𝒳 | l1Mean P X = μ}

/-- Definitional equality for `expectationSlice`. -/
lemma expectationSlice_def (𝒳 : Set (Lp ℝ 1 P)) (μ : ℝ) :
    expectationSlice P 𝒳 μ = {X ∈ 𝒳 | l1Mean P X = μ} := by rfl

/-- Membership characterization for `expectationSlice`. -/
@[simp, grind =] lemma mem_expectationSlice_iff {𝒳 : Set (Lp ℝ 1 P)} {μ : ℝ} {X : Lp ℝ 1 P} :
    X ∈ expectationSlice P 𝒳 μ ↔ X ∈ 𝒳 ∧ l1Mean P X = μ := Iff.rfl

lemma expectationSlice_convex {𝒳 : Set (Lp ℝ 1 P)} (h𝒳 : Convex ℝ 𝒳) (μ : ℝ) :
    Convex ℝ (expectationSlice P 𝒳 μ) := by
  intro X hX Y hY a b ha hb hab
  refine ⟨h𝒳 hX.1 hY.1 ha hb hab, ?_⟩
  rw [l1Mean_add, l1Mean_smul, l1Mean_smul, hX.2, hY.2]; linear_combination μ * hab

lemma expectationSlice_isCompact {𝒳 : Set (Lp ℝ 1 P)} (h𝒳 : IsCompact 𝒳) (μ : ℝ) :
    IsCompact (expectationSlice P 𝒳 μ) := by
  rw [show expectationSlice P 𝒳 μ = 𝒳 ∩ (l1Mean P) ⁻¹' {μ} by ext X; simp]
  exact h𝒳.inter_right (isClosed_singleton.preimage (lipschitzWith_l1Mean P).continuous)

private lemma sInf_image_add_const {α : Type*} {s : Set α} (hs : s.Nonempty)
    {f : α → ℝ} (hbdd : BddBelow (f '' s)) (c : ℝ) :
    sInf ((fun x ↦ f x + c) '' s) = sInf (f '' s) + c := by
  have hbdd' : BddBelow ((fun x ↦ f x + c) '' s) := by
    obtain ⟨b, hb⟩ := hbdd
    exact ⟨b + c, by rintro _ ⟨x, hx, rfl⟩; linarith [hb (Set.mem_image_of_mem f hx)]⟩
  refine le_antisymm ?_ (le_csInf (hs.image _) (by
    rintro _ ⟨x, hx, rfl⟩; linarith [csInf_le hbdd (Set.mem_image_of_mem f hx)]))
  have hinf : sInf ((fun x ↦ f x + c) '' s) - c ≤ sInf (f '' s) := le_csInf (hs.image f) (by
    rintro _ ⟨x, hx, rfl⟩; linarith [csInf_le hbdd' (Set.mem_image_of_mem (fun y ↦ f y + c) hx)])
  linarith

private lemma bmqDeviation_bddBelow [IsProbabilityMeasure P] (x : ℝ) (𝒳 : Set (Lp ℝ 1 P)) :
    BddBelow ((bmqDeviation P x) '' 𝒳) :=
  ⟨0, fun _ ⟨X, _, h⟩ ↦ h ▸ by rw [← bmqError_bmqStatistic P x X]; exact bmqError_nonneg P x _⟩

/-- **Corollary 3.8 (Minimax duality for superexpectation risk on `𝒳_μ`)**
(`\label{risk opt cor}`, `main.tex:866-877`): when `𝒳_μ = {X ∈ 𝒳 | 𝔼[X] = μ}` is nonempty and
convex, `∃ α* ∈ [0, 1]` such that `inf_{X ∈ 𝒳_μ} (L_x(X, α*) + μ) = inf_{X ∈ 𝒳_μ} R_x(X)`. -/
theorem bmqRisk_minimax_duality_expectationSlice [IsProbabilityMeasure P] (x μ : ℝ)
    {𝒳 : Set (Lp ℝ 1 P)} (h𝒳_conv : Convex ℝ 𝒳)
    (hne : (expectationSlice P 𝒳 μ).Nonempty) :
    ∃ αStar ∈ Set.Icc (0 : ℝ) 1,
      sInf ((fun X ↦ bmqKusuokaKernel P x X αStar + μ) '' expectationSlice P 𝒳 μ) =
        sInf ((bmqRisk P x) '' expectationSlice P 𝒳 μ) := by
  obtain ⟨αStar, hαStar, hdual⟩ :=
    bmqDeviation_minimax_duality P x hne (expectationSlice_convex P h𝒳_conv μ)
  refine ⟨αStar, hαStar, ?_⟩
  have hrisk_eq : (bmqRisk P x) '' expectationSlice P 𝒳 μ =
      (fun X ↦ bmqDeviation P x X + μ) '' expectationSlice P 𝒳 μ :=
    Set.image_congr fun X hX ↦ by rw [bmqRisk_apply, ((mem_expectationSlice_iff P).mp hX).2]
  rw [hrisk_eq,
    sInf_image_add_const hne (bmqKusuokaKernel_bddBelow P x (expectationSlice P 𝒳 μ) hαStar) μ,
    sInf_image_add_const hne (bmqDeviation_bddBelow P x (expectationSlice P 𝒳 μ)) μ, hdual]

/-- **Corollary 3.8 (Saddle-point optimality and argmin inclusion on `𝒳_μ`)**
(`\label{risk opt cor}`, `main.tex:866-877`): if `(X*, α*) ∈ 𝒳_μ × [0, 1]` is a saddle point of
`bmqKusuokaKernel P x` on `𝒳_μ × [0, 1]`, then `X*` minimizes `R_x` on `𝒳_μ`, every minimizer
`X'` of `R_x` on `𝒳_μ` satisfies `α* ∈ [ℙ(X' < x + μ), ℙ(X' ≤ x + μ)]`, and when `α* < 1`,
every minimizer `X'` of `R_x` on `𝒳_μ` minimizes `R_{α*}` on `𝒳_μ` with
`α* ∈ [ℙ(X' < x + μ), ℙ(X' ≤ x + μ)]`, while any `X' ∈ argmin_{𝒳_μ} R_{α*}` minimizes `R_x` on
`𝒳_μ` whenever `α* ∈ [ℙ(X' < x + μ), ℙ(X' ≤ x + μ)]`. -/
theorem bmqRisk_saddlePoint_argmin_inclusion_expectationSlice [IsProbabilityMeasure P] (x μ : ℝ)
    {𝒳 : Set (Lp ℝ 1 P)} {XStar : Lp ℝ 1 P} {αStar : ℝ}
    (hXStar : XStar ∈ expectationSlice P 𝒳 μ) (hαStar : αStar ∈ Set.Icc (0 : ℝ) 1)
    (hsaddle : IsSaddlePointOn (expectationSlice P 𝒳 μ) (Set.Icc (0 : ℝ) 1)
      (bmqKusuokaKernel P x) XStar αStar) :
    IsMinOn (bmqRisk P x) (expectationSlice P 𝒳 μ) XStar ∧
      (∀ X' ∈ expectationSlice P 𝒳 μ, IsMinOn (bmqRisk P x) (expectationSlice P 𝒳 μ) X' →
        αStar ∈ Set.Icc (P.real {ω | X' ω < x + μ}) (P.real {ω | X' ω ≤ x + μ})) ∧
      (αStar < 1 →
        (∀ X' ∈ expectationSlice P 𝒳 μ, IsMinOn (bmqRisk P x) (expectationSlice P 𝒳 μ) X' →
          IsMinOn (quantileRisk P αStar) (expectationSlice P 𝒳 μ) X' ∧
            αStar ∈ Set.Icc (P.real {ω | X' ω < x + μ}) (P.real {ω | X' ω ≤ x + μ})) ∧
        ∀ X' ∈ expectationSlice P 𝒳 μ,
          IsMinOn (quantileRisk P αStar) (expectationSlice P 𝒳 μ) X' →
            αStar ∈ Set.Icc (P.real {ω | X' ω < x + μ}) (P.real {ω | X' ω ≤ x + μ}) →
              IsMinOn (bmqRisk P x) (expectationSlice P 𝒳 μ) X') := by
  obtain ⟨hmin_dev, hfwd_dev, hlt⟩ :=
    bmqDeviation_saddlePoint_argmin_inclusion P x hXStar hαStar hsaddle
  have hrisk_iff : ∀ Y ∈ expectationSlice P 𝒳 μ,
      IsMinOn (bmqRisk P x) (expectationSlice P 𝒳 μ) Y ↔
        IsMinOn (bmqDeviation P x) (expectationSlice P 𝒳 μ) Y := fun Y hY ↦ by
    have hmeanY : l1Mean P Y = μ := ((mem_expectationSlice_iff P).mp hY).2
    rw [isMinOn_iff, isMinOn_iff]
    refine ⟨fun h Z hZ ↦ ?_, fun h Z hZ ↦ ?_⟩
    · have hle := h Z hZ
      rw [bmqRisk_apply, bmqRisk_apply, hmeanY, ((mem_expectationSlice_iff P).mp hZ).2] at hle
      linarith
    · have hle := h Z hZ
      rw [bmqRisk_apply, bmqRisk_apply, hmeanY, ((mem_expectationSlice_iff P).mp hZ).2]; linarith
  refine ⟨(hrisk_iff XStar hXStar).mpr hmin_dev, fun X' hX' hmin' ↦ ?_, fun hα1 ↦ ?_⟩
  · have hloc' := hfwd_dev X' hX' ((hrisk_iff X' hX').mp hmin')
    rwa [((mem_expectationSlice_iff P).mp hX').2] at hloc'
  · obtain ⟨hfwd_qdev, hbwd_qdev⟩ := hlt hα1
    have hqrisk_iff : ∀ Y ∈ expectationSlice P 𝒳 μ,
        IsMinOn (quantileRisk P αStar) (expectationSlice P 𝒳 μ) Y ↔
          IsMinOn (quantileDeviation P αStar) (expectationSlice P 𝒳 μ) Y := fun Y hY ↦ by
      have hmeanY : l1Mean P Y = μ := ((mem_expectationSlice_iff P).mp hY).2
      rw [isMinOn_iff, isMinOn_iff]
      refine ⟨fun h Z hZ ↦ ?_, fun h Z hZ ↦ ?_⟩
      · have hle := h Z hZ
        rw [quantileRisk_apply, quantileRisk_apply] at hle
        rw [quantileDeviation_apply, quantileDeviation_apply, hmeanY,
          ((mem_expectationSlice_iff P).mp hZ).2]; linarith
      · have hle := h Z hZ
        rw [quantileDeviation_apply, quantileDeviation_apply, hmeanY,
          ((mem_expectationSlice_iff P).mp hZ).2] at hle
        rw [quantileRisk_apply, quantileRisk_apply]; linarith
    refine ⟨fun X' hX' hmin' ↦ ?_, fun X' hX' hmin' hloc' ↦ ?_⟩
    · obtain ⟨hmin_qdev, hloc'⟩ := hfwd_qdev X' hX' ((hrisk_iff X' hX').mp hmin')
      rw [((mem_expectationSlice_iff P).mp hX').2] at hloc'
      exact ⟨(hqrisk_iff X' hX').mpr hmin_qdev, hloc'⟩
    · rw [← ((mem_expectationSlice_iff P).mp hX').2] at hloc'
      exact (hrisk_iff X' hX').mpr ((hbwd_qdev X' hX' ((hqrisk_iff X' hX').mp hmin')).2 hloc')

/-- **Existence of a saddle point on `𝒳_μ` from a risk minimizer** (Corollary 3.8,
`main.tex:866-877`): when `𝒳` is convex and `X* ∈ 𝒳_μ` minimizes `R_x` on `𝒳_μ`, there exists
`α* ∈ [0, 1]` such that `(X*, α*)` is a saddle point of `bmqKusuokaKernel P x` on `𝒳_μ × [0, 1]`.
-/
theorem exists_saddlePoint_bmqRisk_of_isMinOn_expectationSlice [IsProbabilityMeasure P]
    (x μ : ℝ) {𝒳 : Set (Lp ℝ 1 P)} (h𝒳_conv : Convex ℝ 𝒳) {XStar : Lp ℝ 1 P}
    (hXStar : XStar ∈ expectationSlice P 𝒳 μ)
    (hmin : IsMinOn (bmqRisk P x) (expectationSlice P 𝒳 μ) XStar) :
    ∃ αStar ∈ Set.Icc (0 : ℝ) 1,
      IsSaddlePointOn (expectationSlice P 𝒳 μ) (Set.Icc (0 : ℝ) 1)
        (bmqKusuokaKernel P x) XStar αStar := by
  have hmin_dev : IsMinOn (bmqDeviation P x) (expectationSlice P 𝒳 μ) XStar := by
    rw [isMinOn_iff] at hmin ⊢
    intro X hX
    have hle := hmin X hX
    rw [bmqRisk_apply, bmqRisk_apply, ((mem_expectationSlice_iff P).mp hXStar).2,
      ((mem_expectationSlice_iff P).mp hX).2] at hle
    linarith
  exact exists_saddlePoint_bmqDeviation_of_isMinOn P x
    (expectationSlice_convex P h𝒳_conv μ) hXStar hmin_dev

/-- Portfolio loss slice
`𝒳_{w, μ} = {X ∈ 𝒳 | 𝔼[-X] = μ ∧ ∃ w : Fin n → ℝ, ∑ i, w_i = 1 ∧ X = -∑ i, w_i X_i}`
with target expected return `μ` (Example 3.1, `main.tex:881`). -/
def portfolioSlice {n : ℕ} (𝒳 : Set (Lp ℝ 1 P))
    (X_assets : Fin n → Lp ℝ 1 P) (μ : ℝ) : Set (Lp ℝ 1 P) :=
  {X ∈ expectationSlice P 𝒳 (-μ) | ∃ w : Fin n → ℝ, (∑ i, w i = 1) ∧ X = -∑ i, w i • X_assets i}

/-- Definitional equality for `portfolioSlice`. -/
lemma portfolioSlice_def {n : ℕ} (𝒳 : Set (Lp ℝ 1 P))
    (X_assets : Fin n → Lp ℝ 1 P) (μ : ℝ) :
    portfolioSlice P 𝒳 X_assets μ =
      {X ∈ expectationSlice P 𝒳 (-μ) |
        ∃ w : Fin n → ℝ, (∑ i, w i = 1) ∧ X = -∑ i, w i • X_assets i} := by rfl

/-- Membership characterization for `portfolioSlice`. -/
@[simp, grind =] lemma mem_portfolioSlice_iff {n : ℕ} {𝒳 : Set (Lp ℝ 1 P)}
    {X_assets : Fin n → Lp ℝ 1 P} {μ : ℝ} {X : Lp ℝ 1 P} :
    X ∈ portfolioSlice P 𝒳 X_assets μ ↔
      (X ∈ 𝒳 ∧ l1Mean P X = -μ) ∧ ∃ w : Fin n → ℝ, (∑ i, w i = 1) ∧ X = -∑ i, w i • X_assets i :=
  Iff.rfl

private def portfolioSet {n : ℕ} (X_assets : Fin n → Lp ℝ 1 P) : Set (Lp ℝ 1 P) :=
  {X | ∃ w : Fin n → ℝ, (∑ i, w i = 1) ∧ X = -∑ i, w i • X_assets i}

private lemma portfolioSet_convex {n : ℕ} (X_assets : Fin n → Lp ℝ 1 P) :
    Convex ℝ (portfolioSet P X_assets) := by
  rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩ a b _ _ hab
  refine ⟨fun i ↦ a * w₁ i + b * w₂ i, ?_, ?_⟩
  · simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw₁, hw₂, mul_one]; exact hab
  · simp only [smul_neg, ← neg_add, Finset.smul_sum, smul_smul, add_smul, Finset.sum_add_distrib]

private lemma portfolioSlice_eq_expectationSlice {n : ℕ} (𝒳 : Set (Lp ℝ 1 P))
    (X_assets : Fin n → Lp ℝ 1 P) (μ : ℝ) :
    portfolioSlice P 𝒳 X_assets μ =
      expectationSlice P (𝒳 ∩ portfolioSet P X_assets) (-μ) := by
  ext X
  simp only [mem_portfolioSlice_iff, mem_expectationSlice_iff, Set.mem_inter_iff]
  change (X ∈ 𝒳 ∧ l1Mean P X = -μ) ∧ X ∈ portfolioSet P X_assets ↔
    (X ∈ 𝒳 ∧ X ∈ portfolioSet P X_assets) ∧ l1Mean P X = -μ
  tauto

lemma portfolioSlice_convex {n : ℕ} {𝒳 : Set (Lp ℝ 1 P)} (h𝒳 : Convex ℝ 𝒳)
    (X_assets : Fin n → Lp ℝ 1 P) (μ : ℝ) :
    Convex ℝ (portfolioSlice P 𝒳 X_assets μ) := by
  rw [portfolioSlice_eq_expectationSlice]
  exact expectationSlice_convex P (h𝒳.inter (portfolioSet_convex P X_assets)) (-μ)

/-- **Example 3.1 (Portfolio optimization minimax duality)** (`\label{portfolio opt example}`,
`main.tex:879-886`): when `μ > 0`, `𝒳_{w, μ}` is nonempty, and `𝒳` is convex, there exists
`α* ∈ [0, 1]` such that `inf_{X ∈ 𝒳_{w, μ}} (L_x(X, α*) - μ) = inf_{X ∈ 𝒳_{w, μ}} R_x(X)`. -/
theorem portfolio_risk_minimax_duality [IsProbabilityMeasure P] {n : ℕ} (x : ℝ) {μ : ℝ}
    (_hμ : 0 < μ) {𝒳 : Set (Lp ℝ 1 P)} (h𝒳_conv : Convex ℝ 𝒳)
    (X_assets : Fin n → Lp ℝ 1 P) (hne : (portfolioSlice P 𝒳 X_assets μ).Nonempty) :
    ∃ αStar ∈ Set.Icc (0 : ℝ) 1,
      sInf ((fun X ↦ bmqKusuokaKernel P x X αStar + (-μ)) ''
        portfolioSlice P 𝒳 X_assets μ) =
        sInf ((bmqRisk P x) '' portfolioSlice P 𝒳 X_assets μ) := by
  rw [portfolioSlice_eq_expectationSlice] at hne ⊢
  exact bmqRisk_minimax_duality_expectationSlice P x (-μ)
    (h𝒳_conv.inter (portfolioSet_convex P X_assets)) hne

/-- **Example 3.1 (Portfolio optimization saddle-point argmin inclusion)**
(`\label{portfolio opt example}`, `main.tex:879-886`): for `μ > 0`, if
`(X*, α*) ∈ 𝒳_{w, μ} × [0, 1]` is a saddle point of `bmqKusuokaKernel P x` on `𝒳_{w, μ} × [0, 1]`,
then `X*` minimizes `R_x` on `𝒳_{w, μ}`, every minimizer `X'` of `R_x` on `𝒳_{w, μ}` satisfies
`α* ∈ [ℙ(X' < x - μ), ℙ(X' ≤ x - μ)]`, and when `α* < 1`, every minimizer `X'` of `R_x` on
`𝒳_{w, μ}` minimizes `R_{α*}` on `𝒳_{w, μ}` with `α* ∈ [ℙ(X' < x - μ), ℙ(X' ≤ x - μ)]`, while
any `X' ∈ argmin_{𝒳_{w, μ}} R_{α*}` minimizes `R_x` on `𝒳_{w, μ}` whenever
`α* ∈ [ℙ(X' < x - μ), ℙ(X' ≤ x - μ)]`. -/
theorem portfolio_risk_saddlePoint_argmin_inclusion [IsProbabilityMeasure P] {n : ℕ} (x : ℝ)
    {μ : ℝ} (_hμ : 0 < μ) {𝒳 : Set (Lp ℝ 1 P)} (X_assets : Fin n → Lp ℝ 1 P)
    {XStar : Lp ℝ 1 P} {αStar : ℝ}
    (hXStar : XStar ∈ portfolioSlice P 𝒳 X_assets μ) (hαStar : αStar ∈ Set.Icc (0 : ℝ) 1)
    (hsaddle : IsSaddlePointOn (portfolioSlice P 𝒳 X_assets μ) (Set.Icc (0 : ℝ) 1)
      (bmqKusuokaKernel P x) XStar αStar) :
    IsMinOn (bmqRisk P x) (portfolioSlice P 𝒳 X_assets μ) XStar ∧
      (∀ X' ∈ portfolioSlice P 𝒳 X_assets μ,
        IsMinOn (bmqRisk P x) (portfolioSlice P 𝒳 X_assets μ) X' →
          αStar ∈ Set.Icc (P.real {ω | X' ω < x + (-μ)}) (P.real {ω | X' ω ≤ x + (-μ)})) ∧
      (αStar < 1 →
        (∀ X' ∈ portfolioSlice P 𝒳 X_assets μ,
          IsMinOn (bmqRisk P x) (portfolioSlice P 𝒳 X_assets μ) X' →
            IsMinOn (quantileRisk P αStar) (portfolioSlice P 𝒳 X_assets μ) X' ∧
              αStar ∈ Set.Icc (P.real {ω | X' ω < x + (-μ)})
                (P.real {ω | X' ω ≤ x + (-μ)})) ∧
        ∀ X' ∈ portfolioSlice P 𝒳 X_assets μ,
          IsMinOn (quantileRisk P αStar) (portfolioSlice P 𝒳 X_assets μ) X' →
            αStar ∈ Set.Icc (P.real {ω | X' ω < x + (-μ)}) (P.real {ω | X' ω ≤ x + (-μ)}) →
              IsMinOn (bmqRisk P x) (portfolioSlice P 𝒳 X_assets μ) X') := by
  rw [portfolioSlice_eq_expectationSlice] at hXStar hsaddle ⊢
  exact bmqRisk_saddlePoint_argmin_inclusion_expectationSlice P x (-μ) hXStar hαStar hsaddle

/-- **Existence of a portfolio saddle point from a risk minimizer** (Example 3.1,
`main.tex:879-886`): for `μ > 0`, when `𝒳` is convex and `X* ∈ 𝒳_{w, μ}` minimizes `R_x` on
`𝒳_{w, μ}`, there exists `α* ∈ [0, 1]` such that `(X*, α*)` is a saddle point of
`bmqKusuokaKernel P x` on `𝒳_{w, μ} × [0, 1]`. -/
theorem exists_saddlePoint_portfolio_of_isMinOn [IsProbabilityMeasure P] {n : ℕ} (x : ℝ)
    {μ : ℝ} (_hμ : 0 < μ) {𝒳 : Set (Lp ℝ 1 P)} (h𝒳_conv : Convex ℝ 𝒳)
    (X_assets : Fin n → Lp ℝ 1 P) {XStar : Lp ℝ 1 P}
    (hXStar : XStar ∈ portfolioSlice P 𝒳 X_assets μ)
    (hmin : IsMinOn (bmqRisk P x) (portfolioSlice P 𝒳 X_assets μ) XStar) :
    ∃ αStar ∈ Set.Icc (0 : ℝ) 1,
      IsSaddlePointOn (portfolioSlice P 𝒳 X_assets μ) (Set.Icc (0 : ℝ) 1)
        (bmqKusuokaKernel P x) XStar αStar := by
  rw [portfolioSlice_eq_expectationSlice] at hXStar hmin ⊢
  exact exists_saddlePoint_bmqRisk_of_isMinOn_expectationSlice P x (-μ)
    (h𝒳_conv.inter (portfolioSet_convex P X_assets)) hXStar hmin

end Proposition33

end Papers.arxiv_2603_26901
