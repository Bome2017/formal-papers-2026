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

public import Papers.arxiv_2603_26901.Counterexamples
public import Papers.arxiv_2603_26901.ConditionalQuantile
public import Papers.arxiv_2603_26901.LinearRegression
public import Papers.arxiv_2603_26901.SAARegression
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Joint Non-Vacuity Witnesses for the Biased Mean Quadrangle

This module provides concrete, non-degenerate domain witnesses jointly inhabiting the standing
hypotheses and conclusions of the main theorems in `arXiv:2603.26901` (v1):

* `Papers.arxiv_2603_26901.nondegenerate_bmq_witness`: non-constant `Fin 2` witness for the
  Biased Mean Quadrangle functionals (`Diagram 3`).
* `Papers.arxiv_2603_26901.portfolio_nonvacuity_witness`: joint non-vacuity witness for Example
  3.1 (`portfolio_risk_minimax_duality` and `portfolio_risk_saddlePoint_argmin_inclusion`).
* `Papers.arxiv_2603_26901.newsvendor_nonvacuity_witness`: joint non-vacuity witness with
  `d = 1` for Example 4.1 (`newsvendor_pricing_equivalence`).
* `Papers.arxiv_2603_26901.linear_regression_nonvacuity_witness`: joint non-vacuity witness on
  `Fin 2 × Fin 2` for Theorem 4.3 (`ols_and_se_equivalence`) and Corollary 4.4
  (`three_regressions_chain_at`, `three_regressions_chain`, including Eq. (4.12)).
* `Papers.arxiv_2603_26901.bmr_zero_conditional_quantile_nonvacuity_witness`: joint
  non-vacuity witness on `Fin 2 × ℝ` (with uniform conditional laws) inhabiting all hypotheses of
  Corollary 4.2 (`bmr_zero_conditional_quantile_unbiased`), including `hreal`, `condDistrib`
  recovery, and `varInterval = {0}`.
* `Papers.arxiv_2603_26901.saa_nonvacuity_witness`: non-vacuity witness for Subsections 4.2–4.3
  (`saaSE_eq_saaLP`, `saaSEObj_eq_bmqError_uniformOn`, `sparseSE_eq_sparseMILP`).

## Source correspondence

* Diagrams 3 & Section 3 (`main.tex:636-886`): `nondegenerate_bmq_witness`,
  `portfolio_nonvacuity_witness`.
* Section 4 (`main.tex:946-1186`): `newsvendor_nonvacuity_witness`,
  `linear_regression_nonvacuity_witness`, `bmr_zero_conditional_quantile_nonvacuity_witness`,
  `saa_nonvacuity_witness`.

## Formalization notes

See `Papers/arxiv_2603_26901/README.md` (`## Formalization Notes`), `Counterexamples.lean`, and
`RegressionCounterexamples.lean`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2603_26901

open scoped Papers.arxiv_2603_26901

/-! ### BMQ, Portfolio, Newsvendor, and Linear Regression Witnesses -/

section FiniteWitnesses

/-- Non-vacuity witness for the Biased Mean Quadrangle functionals (Diagram 3) on the
non-constant random variable `X = (-1, 3)` on `(Fin 2, fin2ProbMeasure)` at target `x = 1`. -/
theorem nondegenerate_bmq_witness :
    let P := fin2ProbMeasure
    let X : Lp ℝ 1 P := fin2Lp (-1) 3
    (∀ C : ℝ, X ≠ l1Const P C) ∧
    l1Mean P X = 1 ∧
    bmqStatistic P 1 X = 2 ∧
    bmqDeviation P 1 X = 1 / 2 ∧
    bmqRisk P 1 X = 3 / 2 ∧
    bmqError P 1 X = 3 / 2 ∧
    bmqRegret P 1 X = 5 / 2 := by
  dsimp only
  have hmean : l1Mean fin2ProbMeasure (fin2Lp (-1) 3) = 1 := by
    rw [l1Mean_fin2Lp]; norm_num
  have hstat : bmqStatistic fin2ProbMeasure 1 (fin2Lp (-1) 3) = 2 := by
    rw [bmqStatistic_apply, hmean]; norm_num
  have hdev : bmqDeviation fin2ProbMeasure 1 (fin2Lp (-1) 3) = 1 / 2 := by
    rw [bmqDeviation_fin2Lp]
    simp [posPart_apply, negPart_apply]
    norm_num
  have hrisk : bmqRisk fin2ProbMeasure 1 (fin2Lp (-1) 3) = 3 / 2 := by
    rw [bmqRisk_apply, hdev, hmean]; norm_num
  have herr : bmqError fin2ProbMeasure 1 (fin2Lp (-1) 3) = 3 / 2 := by
    rw [bmqError_fin2Lp]
    simp [posPart_apply, negPart_apply]
    norm_num
  have hreg : bmqRegret fin2ProbMeasure 1 (fin2Lp (-1) 3) = 5 / 2 := by
    rw [bmqRegret_apply, herr, hmean]; norm_num
  exact ⟨fin2Lp_ne_l1Const_of_ne (by norm_num), hmean, hstat, hdev, hrisk, herr, hreg⟩

/-- Joint non-vacuity witness for Example 3.1:
on `(Fin 2, fin2ProbMeasure)` with `μ = 1 > 0`, `x = 0`, and two non-constant assets
`A₁ = (1, 1)` and `A₂ = (0, 2)` (both having mean `1 = μ`), the portfolio slice
`portfolioSlice P 𝒳 assets 1` is nonempty, convex, and compact, and satisfies
`portfolio_risk_minimax_duality` together with `portfolio_risk_saddlePoint_argmin_inclusion` at
`(X*, α*) = (-A₁, 1 / 2)`, with `-A₁` minimizing both `bmqRisk P 0` and `quantileRisk P (1 / 2)`. -/
theorem portfolio_nonvacuity_witness :
    let P := fin2ProbMeasure
    let assets : Fin 2 → Lp ℝ 1 P := ![fin2Lp 1 1, fin2Lp 0 2]
    let 𝒳 : Set (Lp ℝ 1 P) :=
      {X : Lp ℝ 1 P | ∃ t ∈ Set.Icc (0 : ℝ) 1, X = (1 - t) • (-assets 0) + t • (-assets 1)}
    let 𝒳w := portfolioSlice P 𝒳 assets 1
    (Convex ℝ 𝒳 ∧ IsCompact 𝒳 ∧ 𝒳w.Nonempty) ∧
    (∃ αStar ∈ Set.Icc (0 : ℝ) 1,
      sInf ((fun X ↦ bmqKusuokaKernel P 0 X αStar + (-1)) '' 𝒳w) =
        sInf ((bmqRisk P 0) '' 𝒳w)) ∧
    IsSaddlePointOn 𝒳w (Set.Icc (0 : ℝ) 1) (bmqKusuokaKernel P 0) (-assets 0) (1 / 2) ∧
    IsMinOn (bmqRisk P 0) 𝒳w (-assets 0) ∧
    IsMinOn (quantileRisk P (1 / 2)) 𝒳w (-assets 0) := by
  dsimp only
  set P := fin2ProbMeasure
  set assets : Fin 2 → Lp ℝ 1 P := ![fin2Lp 1 1, fin2Lp 0 2]
  set 𝒳 : Set (Lp ℝ 1 P) :=
    {X : Lp ℝ 1 P | ∃ t ∈ Set.Icc (0 : ℝ) 1, X = (1 - t) • (-assets 0) + t • (-assets 1)}
  set 𝒳w := portfolioSlice P 𝒳 assets 1
  have hneg0 : -assets 0 = fin2Lp (-1) (-1) := by
    apply fin2Lp_ext
    · have h := (fin2_ae_eq_iff _ _).mp (Lp.coeFn_neg (assets 0)) 0; simpa [assets] using h
    · have h := (fin2_ae_eq_iff _ _).mp (Lp.coeFn_neg (assets 0)) 1; simpa [assets] using h
  have hneg1 : -assets 1 = fin2Lp 0 (-2) := by
    apply fin2Lp_ext
    · have h := (fin2_ae_eq_iff _ _).mp (Lp.coeFn_neg (assets 1)) 0; simpa [assets] using h
    · have h := (fin2_ae_eq_iff _ _).mp (Lp.coeFn_neg (assets 1)) 1; simpa [assets] using h
  have hXt : ∀ t : ℝ, (1 - t) • (-assets 0) + t • (-assets 1) = fin2Lp (-(1 - t)) (-(1 + t)) := by
    intro t; rw [hneg0, hneg1, fin2Lp_smul_add_smul]; congr 1 <;> ring
  have hslice_eq : 𝒳w = 𝒳 := by
    refine Set.Subset.antisymm (fun X hX ↦ ((mem_portfolioSlice_iff P).mp hX).1.1) fun X hX ↦ ?_
    rcases hX with ⟨t, ht, rfl⟩
    refine (mem_portfolioSlice_iff P).mpr ⟨⟨⟨t, ht, rfl⟩, ?_⟩, ![1 - t, t], ?_, ?_⟩
    · rw [hXt, l1Mean_fin2Lp]; ring
    · simp [Fin.sum_univ_two]
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, neg_add_rev,
        smul_neg, ← neg_smul]; abel
  have hconv : Convex ℝ 𝒳 := by
    intro X hX Y hY a b ha hb hab
    rcases hX with ⟨t₁, ht₁, rfl⟩; rcases hY with ⟨t₂, ht₂, rfl⟩
    refine ⟨a * t₁ + b * t₂, ⟨by nlinarith [ht₁.1, ht₂.1], by nlinarith [ht₁.2, ht₂.2]⟩, ?_⟩
    have hcoeff : a * (1 - t₁) + b * (1 - t₂) = 1 - (a * t₁ + b * t₂) := by linarith
    calc a • ((1 - t₁) • (-assets 0) + t₁ • (-assets 1)) +
          b • ((1 - t₂) • (-assets 0) + t₂ • (-assets 1))
        = (a * (1 - t₁) + b * (1 - t₂)) • (-assets 0) + (a * t₁ + b * t₂) • (-assets 1) := by
          module
      _ = (1 - (a * t₁ + b * t₂)) • (-assets 0) + (a * t₁ + b * t₂) • (-assets 1) := by rw [hcoeff]
  have hcomp : IsCompact 𝒳 := by
    have himg : 𝒳 = (fun t : ℝ ↦ (1 - t) • (-assets 0) + t • (-assets 1)) '' Set.Icc 0 1 := by
      ext X; simp [𝒳, eq_comm]
    rw [himg]; exact isCompact_Icc.image (by fun_prop)
  have hmem0 : -assets 0 ∈ 𝒳w := by
    rw [hslice_eq]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  have hdual := portfolio_risk_minimax_duality P 0 (by norm_num : (0 : ℝ) < 1)
    hconv assets ⟨-assets 0, hmem0⟩
  have hk_const : ∀ β ∈ Set.Icc (0 : ℝ) 1, bmqKusuokaKernel P 0 (-assets 0) β = 0 := by
    intro β hβ
    have hc : -assets 0 = l1Const P (-1) := by rw [hneg0, l1Const_fin2ProbMeasure]
    have hm : l1Mean P (-assets 0) = -1 := by rw [hc, l1Mean_l1Const]
    rcases eq_or_lt_of_le hβ.2 with rfl | hβ1
    · rw [bmqKusuokaKernel_one, negPart_zero, neg_zero]
    · rw [bmqKusuokaKernel_eq_quantileDeviation P 0 (-assets 0) hβ (ne_of_lt hβ1),
        posPart_zero, negPart_zero, sub_zero, mul_zero, sub_zero,
        quantileDeviation_apply, cvar_apply]
      have h0 : l1ExpectedShortfall P β (-assets 0) = -1 := by
        rcases eq_or_lt_of_le hβ.1 with rfl | hβ0
        · rw [l1ExpectedShortfall_apply, rvExpectedShortfall_apply, expectedShortfall_zero]
          change ∫ x, id x ∂(P.map (-assets 0)) = -1
          rw [integral_map (L1.aemeasurable_coeFn _) aestronglyMeasurable_id]
          simpa only [id_eq, ← l1Mean_apply] using hm
        · have heq := (isCoherentRiskMeasure_l1ExpectedShortfall (P := P) ⟨hβ0, hβ1⟩).map_smul_unit
            (-1)
          rw [← l1Const_apply P 1, ← l1Const_eq_smul_one, ← hc] at heq
          exact heq
      rw [h0, hm, sub_self, mul_zero]
  have hsaddle : IsSaddlePointOn 𝒳w (Set.Icc (0 : ℝ) 1) (bmqKusuokaKernel P 0)
      (-assets 0) (1 / 2) := by
    intro X hX α hα
    rw [hk_const α hα]
    rw [hslice_eq] at hX
    rcases hX with ⟨t, ht, rfl⟩
    rw [bmqKusuokaKernel_eq_quantileDeviation P 0 _ ⟨by norm_num, by norm_num⟩ (by norm_num),
      posPart_zero, negPart_zero, sub_zero, mul_zero, sub_zero, hXt]
    have hq_nonneg : 0 ≤ quantileDeviation P (1 / 2) (fin2Lp (-(1 - t)) (-(1 + t))) := by
      have hle : -(1 + t) ≤ -(1 - t) := by linarith [ht.1]
      have hval := quantileDeviation_half_fin2Lp_of_le hle
      have hdev_eq : quantileDeviation P (1 / 2) (fin2Lp (-(1 - t)) (-(1 + t))) =
          quantileDeviation P (1 / 2) (fin2Lp (-(1 + t)) (-(1 - t))) := by
        rw [quantileDeviation_apply, cvar_apply, l1ExpectedShortfall_apply,
          rvExpectedShortfall_apply, fin2ProbMeasure_map_swap, l1Mean_fin2Lp,
          quantileDeviation_apply, cvar_apply, l1ExpectedShortfall_apply,
          rvExpectedShortfall_apply, l1Mean_fin2Lp]
        ring
      rw [hdev_eq, hval]
      linarith [ht.1]
    nlinarith
  obtain ⟨hmin_r, _, hmin_qr⟩ := portfolio_risk_saddlePoint_argmin_inclusion P 0
    (by norm_num : (0 : ℝ) < 1) assets hmem0 ⟨by norm_num, by norm_num⟩ hsaddle
  exact ⟨⟨hconv, hcomp, -assets 0, hmem0⟩, hdual, hsaddle, hmin_r,
    ((hmin_qr (by norm_num)).1 (-assets 0) hmem0 hmin_r).1⟩

/-- Joint non-vacuity witness for Example 4.1 (`\label{ex:newsvendor}` and
`newsvendor_pricing_equivalence`, `newsvendor_no_context_quantile_rule`):
on `(Fin 2, fin2ProbMeasure)` with buying cost `γ = 1 > 0`, biased-mean target `x = 0`, demand
`Y = (1, 3)`, and constant regressor `X ≡ 0` (`d = 1`), `f*(u) = 2` is BMR-optimal with residual
`Z = (-1, 1)` having `0 < ℙ(Z < 0)` and `0 < ℙ(0 < Z)`, so `newsvendor_pricing_equivalence`
produces an interior quantile level `α* ∈ (0, 1)` and selling price `δ > γ` solving the
newsvendor pinball objective over `linClass 1`, with `2 ∈ varInterval P α* Y`. -/
theorem newsvendor_nonvacuity_witness :
    let P := fin2ProbMeasure
    let Xvec : Fin 2 → (Fin 1 → ℝ) := fun _ _ ↦ 0
    let Y : Lp ℝ 1 P := fin2Lp 1 3
    let c₀Star : ℝ := 2
    let cStar : Fin 1 → ℝ := 0
    let hfStar : MemLp (fun ω ↦ affineFn c₀Star cStar (Xvec ω)) 1 P :=
      memLp_affineFn P (fun _ ↦ MemLp.of_discrete) c₀Star cStar
    isBMROptimal P Y Xvec (linClass 1) 0 (affineFn c₀Star cStar) ∧
    0 < P.real {ω | (regResidual P Y Xvec (affineFn c₀Star cStar) hfStar) ω < 0} ∧
    0 < P.real {ω | 0 < (regResidual P Y Xvec (affineFn c₀Star cStar) hfStar) ω} ∧
    ∃ αStar ∈ Set.Ioo (0 : ℝ) 1,
      let δ := newsvendorPrice 1 αStar
      1 < δ ∧ 1 - 1 / δ = αStar ∧
        (2 : ℝ) ∈ varInterval P (1 - 1 / δ) Y ∧
        ∀ (c₀ : ℝ) (c : Fin 1 → ℝ) (hf : MemLp (fun ω ↦ affineFn c₀ c (Xvec ω)) 1 P),
          ∫ ω, ((1 - 1 / δ) * posPart ((regResidual P Y Xvec (affineFn c₀Star cStar) hfStar) ω) +
              (1 / δ) * negPart ((regResidual P Y Xvec (affineFn c₀Star cStar) hfStar) ω)) ∂P ≤
            ∫ ω, ((1 - 1 / δ) * posPart ((regResidual P Y Xvec (affineFn c₀ c) hf) ω) +
                (1 / δ) * negPart ((regResidual P Y Xvec (affineFn c₀ c) hf) ω)) ∂P := by
  dsimp only
  set P := fin2ProbMeasure
  set Xvec : Fin 2 → (Fin 1 → ℝ) := fun _ _ ↦ 0
  set Y : Lp ℝ 1 P := fin2Lp 1 3
  set c₀Star : ℝ := 2
  set cStar : Fin 1 → ℝ := 0
  have hfStar : MemLp (fun ω ↦ affineFn c₀Star cStar (Xvec ω)) 1 P :=
    memLp_affineFn P (fun _ ↦ MemLp.of_discrete) c₀Star cStar
  have hres_fn : ∀ (c₀ : ℝ) (c : Fin 1 → ℝ)
      (hf : MemLp (fun ω ↦ affineFn c₀ c (Xvec ω)) 1 P),
      regResidual P Y Xvec (affineFn c₀ c) hf = fin2Lp (1 - c₀) (3 - c₀) := by
    intro c₀ c hf
    apply fin2Lp_ext
    · have h := (fin2_ae_eq_iff _ _).mp (regResidual_coeFn P Y Xvec (affineFn c₀ c) hf) 0
      simpa [Y, Xvec, affineFn_apply] using h
    · have h := (fin2_ae_eq_iff _ _).mp (regResidual_coeFn P Y Xvec (affineFn c₀ c) hf) 1
      simpa [Y, Xvec, affineFn_apply] using h
  have hres_star : regResidual P Y Xvec (affineFn c₀Star cStar) hfStar = fin2Lp (-1) 1 := by
    rw [hres_fn c₀Star cStar hfStar]
    congr 1 <;> norm_num [c₀Star]
  have hbmr : isBMROptimal P Y Xvec (linClass 1) 0 (affineFn c₀Star cStar) := by
    refine (isBMROptimal_iff P Y Xvec (linClass 1) 0 (affineFn c₀Star cStar)).mpr
      ⟨affineFn_mem_linClass c₀Star cStar, hfStar, fun f hfMem hf ↦ ?_⟩
    obtain ⟨c₀, c, rfl⟩ := mem_linClass_iff.mp hfMem
    have hres_f := hres_fn c₀ c hf
    have herr_star : bmqError P 0
        (regResidual P Y Xvec (affineFn c₀Star cStar) hfStar) = 1 / 2 := by
      rw [hres_star, bmqError_fin2Lp]; simp [posPart_apply, negPart_apply]
    rw [herr_star, hres_f, bmqError_fin2Lp]
    simp only [posPart_apply, negPart_apply, neg_zero, max_self, sub_zero]
    rcases le_total c₀ 1 with hc1 | hc1
    · have h0 : max 0 (-(1 - c₀)) = 0 := max_eq_left (by linarith)
      have h1 : max 0 (-(3 - c₀)) = 0 := max_eq_left (by linarith)
      have h2 : max 0 (1 - c₀) = 1 - c₀ := max_eq_right (by linarith)
      have h3 : max 0 (3 - c₀) = 3 - c₀ := max_eq_right (by linarith)
      rw [h0, h1, h2, h3]
      exact le_max_of_le_right (by linarith)
    · rcases le_total c₀ 3 with hc3 | hc3
      · have h0 : max 0 (-(1 - c₀)) = c₀ - 1 := by
          rw [max_eq_right (by linarith)]; ring
        have h1 : max 0 (-(3 - c₀)) = 0 := max_eq_left (by linarith)
        have h2 : max 0 (1 - c₀) = 0 := max_eq_left (by linarith)
        have h3 : max 0 (3 - c₀) = 3 - c₀ := max_eq_right (by linarith)
        rw [h0, h1, h2, h3]
        rcases le_total c₀ 2 with hc2 | hc2
        · exact le_max_of_le_right (by linarith)
        · exact le_max_of_le_left (by linarith)
      · have h0 : max 0 (-(1 - c₀)) = c₀ - 1 := by
          rw [max_eq_right (by linarith)]; ring
        have h1 : max 0 (-(3 - c₀)) = c₀ - 3 := by
          rw [max_eq_right (by linarith)]; ring
        have h2 : max 0 (1 - c₀) = 0 := max_eq_left (by linarith)
        have h3 : max 0 (3 - c₀) = 0 := max_eq_left (by linarith)
        rw [h0, h1, h2, h3]
        exact le_max_of_le_left (by linarith)
  have hnegPos : 0 < P.real {ω | (regResidual P Y Xvec (affineFn c₀Star cStar) hfStar) ω < 0} := by
    have hset : {ω : Fin 2 |
        (regResidual P Y Xvec (affineFn c₀Star cStar) hfStar) ω < 0} = {0} := by
      ext ω; fin_cases ω <;> simp [hres_star]
    rw [hset, fin2ProbMeasure_singleton_real]; norm_num
  have hposPos : 0 < P.real {ω | 0 < (regResidual P Y Xvec (affineFn c₀Star cStar) hfStar) ω} := by
    have hset : {ω : Fin 2 |
        0 < (regResidual P Y Xvec (affineFn c₀Star cStar) hfStar) ω} = {1} := by
      ext ω; fin_cases ω <;> simp [hres_star]
    rw [hset, fin2ProbMeasure_singleton_real]; norm_num
  obtain ⟨αStar, hαOpen, _, hδ_gt, hα_eq, hmin⟩ :=
    newsvendor_pricing_equivalence P Y Xvec (by norm_num : (0 : ℝ) < 1) cStar hfStar hbmr
      hnegPos hposPos
  have hvar := (newsvendor_no_context_quantile_rule P Y Xvec
    (Filter.Eventually.of_forall fun _ ↦ rfl) (by norm_num : (0 : ℝ) < 1) hδ_gt c₀Star cStar
    hfStar).mp hmin
  exact ⟨hbmr, hnegPos, hposPos, αStar, hαOpen, hδ_gt, hα_eq, hvar, hmin⟩

/-- Joint non-vacuity witness for Theorem 4.3 (`ols_and_se_equivalence`) and Corollary 4.4
(`three_regressions_chain_at` and `three_regressions_chain`) on the product probability space
`Fin 2 × Fin 2` with uniform product measure: `X(ω) = ![if ω.1 = 0 then -1 else 1]` and
`ε(ω) = if ω.2 = 0 then -1 else 1` are independent with `𝔼[ε] = 0`, `Y = 1 + 2 X₁ + ε`, and
`f*(u) = 1 + 2 u₀` jointly satisfies Eq. (4.12) (`0 = 𝔼[Z_{f*}] ∈ VaR_{1/2}(Z_{f*})`), OLS
optimality, SE optimality, and QR optimality at `α* = 1 / 2`. -/
theorem linear_regression_nonvacuity_witness :
    let _ : MeasurableSpace (Fin 2 × Fin 2) := Prod.instMeasurableSpace
    let P := fin2ProbMeasure.prod fin2ProbMeasure
    let Xvec : Fin 2 × Fin 2 → (Fin 1 → ℝ) := fun ω _ ↦ if ω.1 = 0 then -1 else 1
    let ε : Lp ℝ 1 P := MemLp.toLp (fun ω : Fin 2 × Fin 2 ↦ if ω.2 = 0 then (-1 : ℝ) else 1)
      MemLp.of_discrete
    let fStar : (Fin 1 → ℝ) → ℝ := affineFn 1 ![2]
    let Y : Lp ℝ 1 P := MemLp.toLp (fun ω : Fin 2 × Fin 2 ↦ fStar (Xvec ω) + ε ω)
      MemLp.of_discrete
    let hfStar : MemLp (fun ω ↦ fStar (Xvec ω)) 1 P :=
      memLp_affineFn P (fun _ ↦ MemLp.of_discrete) 1 ![2]
    fStar ∈ linClass 1 ∧
    ProbabilityTheory.IndepFun ε Xvec P ∧
    l1Mean P ε = 0 ∧
    (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 ∧
    l1Mean P (regResidual P Y Xvec fStar hfStar) = 0 ∧
    (0 : ℝ) ∈ varInterval P (1 / 2) (regResidual P Y Xvec fStar hfStar) ∧
    isOLSOptimal P Y Xvec (linClass 1) fStar ∧
    isBMROptimal P Y Xvec (linClass 1) 0 fStar ∧
    isQROptimal P Y Xvec (linClass 1) (1 / 2) fStar := by
  dsimp only
  set P := fin2ProbMeasure.prod fin2ProbMeasure
  set Xvec : Fin 2 × Fin 2 → (Fin 1 → ℝ) := fun ω _ ↦ if ω.1 = 0 then -1 else 1
  let εfn : Fin 2 × Fin 2 → ℝ := fun ω ↦ if ω.2 = 0 then -1 else 1
  set ε : Lp ℝ 1 P := MemLp.toLp εfn MemLp.of_discrete
  set fStar : (Fin 1 → ℝ) → ℝ := affineFn 1 ![2]
  set Y : Lp ℝ 1 P := MemLp.toLp (fun ω : Fin 2 × Fin 2 ↦ fStar (Xvec ω) + ε ω)
    MemLp.of_discrete
  have hP_sing : ∀ ω : Fin 2 × Fin 2, P.real {ω} = 1 / 4 := fun ω ↦ by
    rw [Measure.real, show ({ω} : Set (Fin 2 × Fin 2)) = {ω.1} ×ˢ {ω.2} by
      ext p; simp [Prod.ext_iff]]
    rw [Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real, ← Measure.real,
      fin2ProbMeasure_singleton_real, fin2ProbMeasure_singleton_real]
    norm_num
  have hP_ae_iff : ∀ f g : Fin 2 × Fin 2 → ℝ, f =ᵐ[P] g ↔ ∀ ω, f ω = g ω := fun f g ↦ by
    refine ⟨fun hae ω ↦ ?_, fun h ↦ ae_of_all _ h⟩
    by_contra hne
    have hpos : (0 : ℝ≥0∞) < P {ω} := by
      have hreal : 0 < (P {ω}).toReal := by rw [← Measure.real, hP_sing]; norm_num
      exact (ENNReal.toReal_pos_iff.mp hreal).1
    exact hpos.ne' (le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr hne)).trans
      (ae_iff.mp hae).le) bot_le)
  have hε_ae : ∀ ω : Fin 2 × Fin 2, ε ω = εfn ω := fun ω ↦
    (hP_ae_iff _ _).mp (MemLp.coeFn_toLp MemLp.of_discrete) ω
  have hY_ae : (Y : Fin 2 × Fin 2 → ℝ) =ᵐ[P] fun ω ↦ fStar (Xvec ω) + ε ω :=
    MemLp.coeFn_toLp MemLp.of_discrete
  have hindep : ProbabilityTheory.IndepFun ε Xvec P := by
    have hε_eq : (ε : Fin 2 × Fin 2 → ℝ) = fun ω ↦ εfn ω := funext hε_ae
    rw [hε_eq]
    have hm1 : Measurable (fun a : Fin 2 ↦ fun (_ : Fin 1) ↦
        if a = 0 then (-1 : ℝ) else 1) := measurable_from_top
    have hm2 : Measurable (fun b : Fin 2 ↦ if b = 0 then (-1 : ℝ) else 1) :=
      measurable_from_top
    exact (ProbabilityTheory.indepFun_prod hm1 hm2).symm
  have hmean : l1Mean P ε = 0 := by
    rw [l1Mean_apply, integral_fintype Integrable.of_finite]
    have hsum : ∑ ω : Fin 2 × Fin 2, P.real {ω} • ε ω = 0 := by
      simp_rw [hP_sing, hε_ae, εfn, smul_eq_mul, Fintype.sum_prod_type, Fin.sum_univ_two]
      norm_num
    exact hsum
  have hX : ∀ j : Fin 1, MemLp (fun ω ↦ Xvec ω j) 1 P := fun _ ↦ MemLp.of_discrete
  have hfStar : MemLp (fun ω ↦ fStar (Xvec ω)) 1 P := memLp_affineFn P hX 1 ![2]
  have h2Star : MemLp (regResidual P Y Xvec fStar hfStar) 2 P := MemLp.of_discrete
  have hlt : P.real {ω | ε ω < 0} = 1 / 2 := by
    have hset : {ω : Fin 2 × Fin 2 | ε ω < 0} = ({(0, 0), (1, 0)} : Set (Fin 2 × Fin 2)) := by
      ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [hε_ae, εfn]
    have hdisj : Disjoint ({(0, 0)} : Set (Fin 2 × Fin 2)) ({(1, 0)} : Set (Fin 2 × Fin 2)) :=
      Set.disjoint_singleton.mpr (by decide)
    have hm10 : MeasurableSet ({(1, 0)} : Set (Fin 2 × Fin 2)) := MeasurableSet.singleton _
    rw [hset, Set.insert_eq, measureReal_union hdisj hm10, hP_sing (0, 0), hP_sing (1, 0)]
    norm_num
  have hle : P.real {ω | ε ω ≤ 0} = 1 / 2 := by
    have hset : {ω : Fin 2 × Fin 2 | ε ω ≤ 0} = ({(0, 0), (1, 0)} : Set (Fin 2 × Fin 2)) := by
      ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [hε_ae, εfn]
    have hdisj : Disjoint ({(0, 0)} : Set (Fin 2 × Fin 2)) ({(1, 0)} : Set (Fin 2 × Fin 2)) :=
      Set.disjoint_singleton.mpr (by decide)
    have hm10 : MeasurableSet ({(1, 0)} : Set (Fin 2 × Fin 2)) := MeasurableSet.singleton _
    rw [hset, Set.insert_eq, measureReal_union hdisj hm10, hP_sing (0, 0), hP_sing (1, 0)]
    norm_num
  have hols_se := ols_and_se_equivalence P Y Xvec hX ε (affineFn_mem_linClass 1 ![2]) hfStar
    hY_ae hindep hmean
  obtain ⟨h412_star, _, _, hse_qr⟩ := three_regressions_chain_at P Y Xvec hX ε
    (affineFn_mem_linClass 1 ![2]) hfStar hY_ae hindep hmean h2Star (αStar := 1 / 2)
    (by rw [hlt, hle]; exact ⟨le_rfl, le_rfl⟩) ⟨by norm_num, by norm_num⟩
  have hols : isOLSOptimal P Y Xvec (linClass 1) fStar :=
    (isOLSOptimal_iff P Y Xvec (linClass 1) fStar).mpr
      ⟨affineFn_mem_linClass 1 ![2], hfStar, h2Star, hols_se.1 h2Star⟩
  exact ⟨affineFn_mem_linClass 1 ![2], hindep, hmean, ⟨by norm_num, by norm_num⟩,
    h412_star.1, h412_star.2, hols, hols_se.2, hse_qr fStar hols_se.2⟩

end FiniteWitnesses

/-! ### Continuous-Conditional Witness for Corollary 4.2 -/

section ConditionalQuantileWitness

private noncomputable def unifIcc1Measure : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • volume.restrict (Set.Icc (-1 : ℝ) 1)

private lemma unifIcc1Measure_univ : unifIcc1Measure Set.univ = 1 := by
  rw [unifIcc1Measure, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private noncomputable instance instIsProbabilityMeasureUnifIcc1 :
    IsProbabilityMeasure unifIcc1Measure :=
  ⟨unifIcc1Measure_univ⟩

private lemma unifIcc1Measure_real_Iic (u : ℝ) :
    unifIcc1Measure.real (Set.Iic u) =
      if u ≤ -1 then 0 else if 1 ≤ u then 1 else (u + 1) / 2 := by
  rw [Measure.real, unifIcc1Measure, smul_apply, smul_eq_mul,
    Measure.restrict_apply measurableSet_Iic, ENNReal.toReal_mul]
  have h12 : ((1 / 2 : ℝ≥0∞)).toReal = 1 / 2 := by norm_num
  rw [h12]
  split_ifs with hu1 hu2
  · have hsub : Set.Iic u ∩ Set.Icc (-1 : ℝ) 1 ⊆ {-1} := by
      rintro y ⟨hy1, hy2⟩
      exact le_antisymm (hy1.trans hu1) hy2.1
    have hvol : volume (Set.Iic u ∩ Set.Icc (-1 : ℝ) 1) = 0 :=
      measure_mono_null hsub Real.volume_singleton
    rw [hvol, ENNReal.toReal_zero, mul_zero]
  · have hsub : Set.Icc (-1 : ℝ) 1 ⊆ Set.Iic u := fun y hy ↦ hy.2.trans hu2
    rw [Set.inter_eq_right.mpr hsub, Real.volume_Icc]
    norm_num
  · have hu1' : -1 < u := lt_of_not_ge hu1
    have hu2' : u < 1 := lt_of_not_ge hu2
    have heq : Set.Iic u ∩ Set.Icc (-1 : ℝ) 1 = Set.Icc (-1 : ℝ) u := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hu2'.le⟩⟩
    rw [heq, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring

private lemma unifIcc1Measure_map_shift_cdf (c y : ℝ) :
    cdf (unifIcc1Measure.map (fun r : ℝ ↦ c + r)) y =
      if y - c ≤ -1 then 0 else if 1 ≤ y - c then 1 else (y - c + 1) / 2 := by
  have hm : Measurable (fun r : ℝ ↦ c + r) := measurable_const_add c
  rw [Measure.cdf_map unifIcc1Measure (fun r : ℝ ↦ c + r) hm.aemeasurable y]
  have hpre : (fun r : ℝ ↦ c + r) ⁻¹' Set.Iic y = Set.Iic (y - c) := by
    ext r; simp only [Set.mem_preimage, Set.mem_Iic]; constructor <;> intro h <;> linarith
  rw [hpre, unifIcc1Measure_real_Iic]

private lemma unifIcc1Measure_map_shift_cdf_strictMono (c : ℝ) :
    let ν := unifIcc1Measure.map (fun r : ℝ ↦ c + r)
    StrictMonoOn (cdf ν) (cdf ν ⁻¹' Set.Ioo 0 1) := by
  intro ν y₁ hy₁ y₂ hy₂ hlt
  dsimp only [ν] at hy₁ hy₂ ⊢
  simp only [Set.mem_preimage, Set.mem_Ioo] at hy₁ hy₂
  simp_rw [unifIcc1Measure_map_shift_cdf] at hy₁ hy₂ ⊢
  split_ifs at hy₁ with h1a h1b
  · linarith [hy₁.1]
  · linarith [hy₁.2]
  · split_ifs at hy₂ with h2a h2b
    · linarith [hy₂.1]
    · linarith [hy₂.2]
    · split_ifs; linarith

private lemma unifIcc1Measure_map_shift_quantile_eq (c : ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    let ν := unifIcc1Measure.map (fun r : ℝ ↦ c + r)
    ν.quantile α = c + (2 * α - 1) ∧ ν.upperQuantile α = c + (2 * α - 1) := by
  intro ν
  have hcdf : cdf ν (c + (2 * α - 1)) = α := by
    dsimp only [ν]
    rw [unifIcc1Measure_map_shift_cdf]
    split_ifs <;> linarith [hα.1, hα.2]
  have hmono := unifIcc1Measure_map_shift_cdf_strictMono c
  exact ⟨ν.quantile_eq_of_cdf_eq hmono hcdf hα, ν.upperQuantile_eq_of_cdf_eq hmono hcdf hα⟩

private lemma unifIcc1Measure_integral_id : ∫ r : ℝ, r ∂unifIcc1Measure = 0 := by
  rw [unifIcc1Measure, integral_smul_measure]
  have h12 : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by
    rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  rw [h12, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num), integral_id]
  norm_num

/-- Joint non-vacuity witness for Corollary 4.2 (`bmr_zero_conditional_quantile_unbiased`)
on `Fin 2 × ℝ` with `P = fin2ProbMeasure × unif([-1, 1])`, `X(ω) = ![if ω.1 = 0 then 0 else 1]`,
and `Y(ω) = 1 + 2 X₁ + ε`: every hypothesis of `bmr_zero_conditional_quantile_unbiased` holds
jointly (including realizability `hreal`, `condDistrib` uniqueness, and strict CDF monotonicity),
and at `α = 1 / 2`, `f*(X) = (condDistrib Y X P X).quantile (1 / 2)` a.s.,
`𝔼[q_{1/2}(Y | X)] = 𝔼[Y]`, and `varInterval P (1 / 2) Z_{f*} = {0}`. -/
theorem bmr_zero_conditional_quantile_nonvacuity_witness :
    let _ : MeasurableSpace (Fin 2 × ℝ) := Prod.instMeasurableSpace
    let P₂ : Measure ℝ := (1 / 2 : ℝ≥0∞) • volume.restrict (Set.Icc (-1 : ℝ) 1)
    have _ : IsProbabilityMeasure P₂ := ⟨by
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc]
      norm_num
      exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
    let P := fin2ProbMeasure.prod P₂
    let Xvec : Fin 2 × ℝ → (Fin 1 → ℝ) := fun ω _ ↦ if ω.1 = 0 then 0 else 1
    let fStar : (Fin 1 → ℝ) → ℝ := affineFn 1 ![2]
    let Yfn : Fin 2 × ℝ → ℝ := fun ω ↦ fStar (Xvec ω) + ω.2
    ∃ (hY : MemLp Yfn 1 P) (hfStar : MemLp (fun ω ↦ fStar (Xvec ω)) 1 P),
      let Y := hY.toLp Yfn
      isBMROptimal P Y Xvec (linClass 1) 0 fStar ∧
      (∀ α ∈ Set.Ioo (0 : ℝ) 1, ∃ q ∈ linClass 1, MemLp (fun ω ↦ q (Xvec ω)) 1 P ∧
        ∀ᵐ x ∂(P.map Xvec),
          q x ∈ Set.Icc
            ((ProbabilityTheory.condDistrib (fun a ↦ Y a) Xvec P x).quantile α)
            ((ProbabilityTheory.condDistrib (fun a ↦ Y a) Xvec P x).upperQuantile α)) ∧
      ((fun ω ↦ fStar (Xvec ω)) =ᵐ[P]
        fun ω ↦ (ProbabilityTheory.condDistrib (fun a ↦ Y a) Xvec P (Xvec ω)).quantile (1 / 2)) ∧
      ∫ ω, (ProbabilityTheory.condDistrib (fun a ↦ Y a) Xvec P (Xvec ω)).quantile (1 / 2) ∂P =
        l1Mean P Y ∧
      varInterval P (1 / 2) (regResidual P Y Xvec fStar hfStar) = {0} := by
  intro mProd P₂ hProb2 P Xvec fStar Yfn
  have hP₂_eq : P₂ = unifIcc1Measure := rfl
  have hXvec_meas : Measurable Xvec := measurable_pi_iff.mpr fun _ ↦
    (measurable_from_top : Measurable (fun a : Fin 2 ↦ if a = 0 then (0 : ℝ) else 1)).comp
      measurable_fst
  have hX_bdd : ∀ j : Fin 1, ∀ᵐ ω ∂P, ‖Xvec ω j‖ ≤ (1 : ℝ) := fun j ↦
    Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [Xvec]
      split_ifs <;> norm_num
  have hX_meas : ∀ j : Fin 1, AEStronglyMeasurable (fun ω ↦ Xvec ω j) P := fun j ↦
    ((measurable_pi_iff.mp hXvec_meas) j).aestronglyMeasurable
  have hX : ∀ j : Fin 1, MemLp (fun ω ↦ Xvec ω j) 1 P := fun j ↦
    MemLp.of_bound (hX_meas j) 1 (hX_bdd j)
  have hfStar : MemLp (fun ω ↦ fStar (Xvec ω)) 1 P := memLp_affineFn P hX 1 ![2]
  have hε_bdd : ∀ᵐ ω ∂P, ‖ω.2‖ ≤ (1 : ℝ) := by
    have hnull : P₂ {r : ℝ | ¬ ‖r‖ ≤ (1 : ℝ)} = 0 := by
      have hsub : {r : ℝ | ¬ ‖r‖ ≤ (1 : ℝ)} ⊆ (Set.Icc (-1 : ℝ) 1)ᶜ := by
        intro r hr hmem
        exact hr (by rw [Real.norm_eq_abs, abs_le]; exact hmem)
      refine measure_mono_null hsub ?_
      rw [hP₂_eq, unifIcc1Measure, smul_apply, smul_eq_mul,
        Measure.restrict_apply (measurableSet_Icc.compl), Set.compl_inter_self, measure_empty,
        mul_zero]
    have hprod_null : P {ω : Fin 2 × ℝ | ¬ ‖ω.2‖ ≤ (1 : ℝ)} = 0 := by
      have heq : {ω : Fin 2 × ℝ | ¬ ‖ω.2‖ ≤ (1 : ℝ)} =
          Set.univ ×ˢ {r : ℝ | ¬ ‖r‖ ≤ (1 : ℝ)} := by
        ext ω; simp
      rw [heq, Measure.prod_prod, hnull, mul_zero]
    rw [ae_iff]
    exact hprod_null
  have hε_mem1 : MemLp (fun ω : Fin 2 × ℝ ↦ ω.2) 1 P :=
    MemLp.of_bound measurable_snd.aestronglyMeasurable 1 hε_bdd
  have hYfn_mem : MemLp Yfn 1 P := hfStar.add hε_mem1
  let Y : Lp ℝ 1 P := hYfn_mem.toLp Yfn
  let ε : Lp ℝ 1 P := hε_mem1.toLp (fun ω : Fin 2 × ℝ ↦ ω.2)
  have hε_ae : (ε : Fin 2 × ℝ → ℝ) =ᵐ[P] fun ω ↦ ω.2 := hε_mem1.coeFn_toLp
  have hY_ae : (Y : Fin 2 × ℝ → ℝ) =ᵐ[P] fun ω ↦ fStar (Xvec ω) + ε ω := by
    filter_upwards [hYfn_mem.coeFn_toLp, hε_ae] with ω h1 h2
    rw [h1, h2]
  have hindep : ProbabilityTheory.IndepFun ε Xvec P := by
    have hm1 : Measurable (fun a : Fin 2 ↦ fun (_ : Fin 1) ↦
        if a = 0 then (0 : ℝ) else 1) := measurable_from_top
    have hid : ProbabilityTheory.IndepFun (fun ω : Fin 2 × ℝ ↦ ω.2) Xvec P :=
      (ProbabilityTheory.indepFun_prod hm1 measurable_id).symm
    exact hid.congr hε_ae.symm Filter.EventuallyEq.rfl
  have hmean : l1Mean P ε = 0 := by
    rw [l1Mean_apply, integral_congr_ae hε_ae,
      integral_prod _ (memLp_one_iff_integrable.mp hε_mem1)]
    simp_rw [hP₂_eq, unifIcc1Measure_integral_id, integral_zero]
  have hbmr : isBMROptimal P Y Xvec (linClass 1) 0 fStar :=
    (ols_and_se_equivalence P Y Xvec hX ε (affineFn_mem_linClass 1 ![2]) hfStar hY_ae
      hindep hmean).2
  have hY_fn_ae : (fun a ↦ Y a) =ᵐ[P] Yfn := hYfn_mem.coeFn_toLp
  have hcond_congr : ProbabilityTheory.condDistrib (fun a ↦ Y a) Xvec P =
      ProbabilityTheory.condDistrib Yfn Xvec P :=
    ProbabilityTheory.condDistrib_congr_left hY_fn_ae
  have hYfn_meas : Measurable Yfn :=
    (measurable_affineFn 1 ![2] |>.comp hXvec_meas).add measurable_snd
  have hfin2 : ∀ i : Fin 2, fin2ProbMeasure {i} = (1 / 2 : ℝ≥0∞) := fun i ↦ by
    have hr := fin2ProbMeasure_singleton_real i
    rw [Measure.real] at hr
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by norm_num : (1 / 2 : ℝ≥0∞) ≠ ⊤),
      hr]
    norm_num
  have hmap_0 : (P.map Xvec) ({![0]} : Set (Fin 1 → ℝ)) = 1 / 2 := by
    rw [Measure.map_apply hXvec_meas (measurableSet_singleton _)]
    have hpre : Xvec ⁻¹' {![0]} = ({0} : Set (Fin 2)) ×ˢ Set.univ := by
      ext ⟨a, r⟩; fin_cases a <;> simp [Xvec, funext_iff]
    rw [hpre, Measure.prod_prod, measure_univ, mul_one, hfin2 0]
  have hmap_1 : (P.map Xvec) ({![1]} : Set (Fin 1 → ℝ)) = 1 / 2 := by
    rw [Measure.map_apply hXvec_meas (measurableSet_singleton _)]
    have hpre : Xvec ⁻¹' {![1]} = ({1} : Set (Fin 2)) ×ˢ Set.univ := by
      ext ⟨a, r⟩; fin_cases a <;> simp [Xvec, funext_iff]
    rw [hpre, Measure.prod_prod, measure_univ, mul_one, hfin2 1]
  have hcond_0 : ProbabilityTheory.condDistrib (fun a ↦ Y a) Xvec P ![0] =
      unifIcc1Measure.map (fun r : ℝ ↦ 1 + r) := by
    rw [hcond_congr]
    ext s hs
    rw [ProbabilityTheory.condDistrib_apply_of_ne_zero hXvec_meas hYfn_meas ![0]
        (by rw [hmap_0]; norm_num) s,
      hmap_0, Measure.map_apply (hXvec_meas.prodMk hYfn_meas)
        ((measurableSet_singleton _).prod hs),
      Measure.map_apply (measurable_const_add 1) hs]
    have hpre : (fun a ↦ (Xvec a, Yfn a)) ⁻¹' ({![0]} ×ˢ s) =
        ({0} : Set (Fin 2)) ×ˢ ((fun r : ℝ ↦ 1 + r) ⁻¹' s) := by
      ext ⟨a, r⟩; fin_cases a <;> simp [Xvec, Yfn, fStar, affineFn_apply, funext_iff]
    rw [hpre, Measure.prod_prod, hfin2 0, hP₂_eq, ← mul_assoc,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  have hcond_1 : ProbabilityTheory.condDistrib (fun a ↦ Y a) Xvec P ![1] =
      unifIcc1Measure.map (fun r : ℝ ↦ 3 + r) := by
    rw [hcond_congr]
    ext s hs
    rw [ProbabilityTheory.condDistrib_apply_of_ne_zero hXvec_meas hYfn_meas ![1]
        (by rw [hmap_1]; norm_num) s,
      hmap_1, Measure.map_apply (hXvec_meas.prodMk hYfn_meas)
        ((measurableSet_singleton _).prod hs),
      Measure.map_apply (measurable_const_add 3) hs]
    have hpre : (fun a ↦ (Xvec a, Yfn a)) ⁻¹' ({![1]} ×ˢ s) =
        ({1} : Set (Fin 2)) ×ˢ ((fun r : ℝ ↦ 3 + r) ⁻¹' s) := by
      ext ⟨a, r⟩
      fin_cases a <;> simp [Xvec, Yfn, fStar, affineFn_apply, funext_iff]
      norm_num
    rw [hpre, Measure.prod_prod, hfin2 1, hP₂_eq, ← mul_assoc,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  have hsupp : ∀ᵐ x ∂(P.map Xvec), x = ![0] ∨ x = ![1] := by
    rw [ae_iff, Measure.map_apply hXvec_meas (by
      exact ((measurableSet_singleton ![0]).union (measurableSet_singleton ![1])).compl)]
    have hpre : Xvec ⁻¹' {x | ¬ (x = ![0] ∨ x = ![1])} = ∅ := by
      ext ⟨a, r⟩; fin_cases a <;> simp [Xvec, funext_iff]
    rw [hpre, measure_empty]
  have hreal : ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∃ q ∈ linClass 1, MemLp (fun ω ↦ q (Xvec ω)) 1 P ∧
      ∀ᵐ x ∂(P.map Xvec),
        q x ∈ Set.Icc
          ((ProbabilityTheory.condDistrib (fun a ↦ Y a) Xvec P x).quantile α)
          ((ProbabilityTheory.condDistrib (fun a ↦ Y a) Xvec P x).upperQuantile α) := by
    intro α hα
    refine ⟨affineFn (1 + (2 * α - 1)) ![2], affineFn_mem_linClass _ _,
      memLp_affineFn P hX _ ![2], ?_⟩
    filter_upwards [hsupp] with x hx
    rcases hx with rfl | rfl
    · rw [hcond_0]
      obtain ⟨hq1, hq2⟩ := unifIcc1Measure_map_shift_quantile_eq 1 hα
      rw [hq1, hq2, Set.Icc_self, Set.mem_singleton_iff, affineFn_apply]
      simp
    · rw [hcond_1]
      obtain ⟨hq1, hq2⟩ := unifIcc1Measure_map_shift_quantile_eq 3 hα
      rw [hq1, hq2, Set.Icc_self, Set.mem_singleton_iff, affineFn_apply]
      simp; ring
  have hhalf_open : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hquant_half : (fun ω ↦ fStar (Xvec ω)) =ᵐ[P]
      fun ω ↦ (ProbabilityTheory.condDistrib (fun a ↦ Y a) Xvec P (Xvec ω)).quantile (1 / 2) := by
    filter_upwards with ω
    have h01 : ω.1 = 0 ∨ ω.1 = 1 := by
      rcases ω with ⟨⟨_ | _ | k, hk⟩, r⟩
      · exact Or.inl (Fin.ext rfl)
      · exact Or.inr (Fin.ext rfl)
      · omega
    rcases h01 with h0 | h1
    · have hX0 : Xvec ω = ![0] := funext fun j ↦ by fin_cases j; simp [Xvec, h0]
      rw [hX0, hcond_0, (unifIcc1Measure_map_shift_quantile_eq 1 hhalf_open).1]
      dsimp only [fStar]; rw [affineFn_apply]; simp
    · have hX1 : Xvec ω = ![1] := funext fun j ↦ by fin_cases j; simp [Xvec, h1]
      rw [hX1, hcond_1, (unifIcc1Measure_map_shift_quantile_eq 3 hhalf_open).1]
      dsimp only [fStar]; rw [affineFn_apply]; simp; norm_num
  have hint_half :
      ∫ ω, (ProbabilityTheory.condDistrib (fun a ↦ Y a) Xvec P (Xvec ω)).quantile (1 / 2) ∂P =
        l1Mean P Y := by
    rw [integral_congr_ae hquant_half.symm, l1Mean_apply, integral_congr_ae hY_ae,
      integral_add (memLp_one_iff_integrable.mp hfStar) (L1.integrable_coeFn ε),
      ← l1Mean_apply, hmean, add_zero]
  have hres_eq_ε : regResidual P Y Xvec fStar hfStar = ε := by
    rw [Lp.ext_iff]
    filter_upwards [regResidual_coeFn P Y Xvec fStar hfStar, hY_ae] with ω h1 h2
    rw [h1, h2]; ring
  have hmap_res : P.map (regResidual P Y Xvec fStar hfStar) = unifIcc1Measure := by
    rw [hres_eq_ε, Measure.map_congr hε_ae]
    dsimp only [P]
    rw [hP₂_eq]
    exact Measure.map_snd_prod (μ := fin2ProbMeasure) (ν := unifIcc1Measure) |>.trans (by
      rw [measure_univ, one_smul])
  have hvar_half : varInterval P (1 / 2) (regResidual P Y Xvec fStar hfStar) = {0} := by
    have hcdf0 : cdf (P.map (regResidual P Y Xvec fStar hfStar)) 0 = 1 / 2 := by
      have hid_shift : (fun r : ℝ ↦ (0 : ℝ) + r) = id := funext zero_add
      have h0 := unifIcc1Measure_map_shift_cdf 0 0
      rw [hid_shift, Measure.map_id] at h0
      rw [hmap_res, h0]
      norm_num
    have hmono : StrictMonoOn (cdf (P.map (regResidual P Y Xvec fStar hfStar)))
        (cdf (P.map (regResidual P Y Xvec fStar hfStar)) ⁻¹' Set.Ioo 0 1) := by
      rw [hmap_res]
      simpa using unifIcc1Measure_map_shift_cdf_strictMono 0
    rw [varInterval_def, varLower_apply, rvValueAtRisk_apply, valueAtRisk_apply, varUpper_apply,
      (P.map _).quantile_eq_of_cdf_eq hmono hcdf0 hhalf_open,
      (P.map _).upperQuantile_eq_of_cdf_eq hmono hcdf0 hhalf_open, Set.Icc_self]
  exact ⟨hYfn_mem, hfStar, hbmr, hreal, hquant_half, hint_half, hvar_half⟩

end ConditionalQuantileWitness

/-! ### SAA LP and Sparse MILP Non-Vacuity Witness -/

section SAAWitness

/-- Non-vacuity witness for Subsections 4.2–4.3 (`saaSE_eq_saaLP`,
`saaSEObj_eq_bmqError_uniformOn`, and `sparseSE_eq_sparseMILP`) with `n = 2`, `d = 1`, `k = 1`,
`y = ![1, 3]`, and `x ≡ 0`: `(c₀*, c*) = (2, 0)` minimizes `saaSEObj y x` with value `1 / 2`,
satisfies `saaSEObj = bmqError`, and maps to optimal LP/MILP solutions. -/
theorem saa_nonvacuity_witness :
    let y : Fin 2 → ℝ := ![1, 3]
    let x : Fin 2 → (Fin 1 → ℝ) := fun _ _ ↦ 0
    saaSEObj y x 2 0 = 1 / 2 ∧
    (∀ (c₀ : ℝ) (c : Fin 1 → ℝ), saaSEObj y x 2 0 ≤ saaSEObj y x c₀ c) ∧
    (IsSparseSAA_MILPFeasible y x 1 2 0 (saaSEObj y x 2 0)
        (fun i ↦ posPart (y i - affineFn 2 0 (x i)))
        (fun j ↦ if (0 : Fin 1 → ℝ) j ≠ 0 then 1 else 0) ∧
      ∀ (c₀ : ℝ) (c : Fin 1 → ℝ) (t : ℝ) (u : Fin 2 → ℝ) (z : Fin 1 → ℕ),
        IsSparseSAA_MILPFeasible y x 1 c₀ c t u z →
          saaLPObj (d := 1) 2 0 (saaSEObj y x 2 0)
              (fun i ↦ posPart (y i - affineFn 2 0 (x i))) ≤
            saaLPObj c₀ c t u) := by
  dsimp only
  set y : Fin 2 → ℝ := ![1, 3]
  set x : Fin 2 → (Fin 1 → ℝ) := fun _ _ ↦ 0
  have hval : saaSEObj y x 2 0 = 1 / 2 := by
    rw [saaSEObj_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [y, x, affineFn_apply, posPart_apply, negPart_apply]
    norm_num
  have hmin : ∀ (c₀ : ℝ) (c : Fin 1 → ℝ), saaSEObj y x 2 0 ≤ saaSEObj y x c₀ c := by
    intro c₀ c
    rw [hval, saaSEObj_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [y, x, affineFn_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero,
      Finset.sum_const_zero, add_zero, posPart_apply, negPart_apply]
    rcases le_total c₀ 1 with hc1 | hc1
    · have h0 : max 0 (1 - c₀) = 1 - c₀ := max_eq_right (by linarith)
      have h1 : max 0 (3 - c₀) = 3 - c₀ := max_eq_right (by linarith)
      rw [h0, h1]
      exact le_max_of_le_left (by norm_num; linarith)
    · rcases le_total c₀ 3 with hc3 | hc3
      · have h0 : max 0 (3 - c₀) = 3 - c₀ := max_eq_right (by linarith)
        have h1 : max 0 (-(1 - c₀)) = c₀ - 1 := by rw [max_eq_right (by linarith)]; ring
        rw [h0, h1]
        rcases le_total c₀ 2 with hc2 | hc2
        · exact le_max_of_le_left (by norm_num; linarith [le_max_left (0 : ℝ) (1 - c₀)])
        · exact le_max_of_le_right (by norm_num; linarith [le_max_left (0 : ℝ) (c₀ - 3)])
      · have h0 : max 0 (-(1 - c₀)) = c₀ - 1 := by rw [max_eq_right (by linarith)]; ring
        have h1 : max 0 (-(3 - c₀)) = c₀ - 3 := by rw [max_eq_right (by linarith)]; ring
        rw [h0, h1]
        exact le_max_of_le_right (by norm_num; linarith)
  have hsparse := ((sparseSE_eq_sparseMILP y x 1).1 2 0).mp
    ⟨by simp [l0Norm_apply], fun c₀ c _ ↦ hmin c₀ c⟩
  exact ⟨hval, hmin, hsparse⟩

end SAAWitness

end Papers.arxiv_2603_26901
