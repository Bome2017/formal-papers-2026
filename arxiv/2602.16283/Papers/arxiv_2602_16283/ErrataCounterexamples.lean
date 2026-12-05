module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Huet, Ilaria Prosdocimi, "Orthogonal
   parametrisations of Extreme-Value distributions", arXiv:2602.16283,
   https://arxiv.org/abs/2602.16283. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_16283.GumbelFisher
public import Papers.arxiv_2602_16283.GEV2Fisher

/-!
# Counterexamples for Display-Equation Sign Discrepancies (`arXiv:2602.16283`)

This module records compiling counterexamples on the genuine Gumbel and two-parameter GEV
probability measures for two sign typos in intermediate display equations in Appendix A of Nathan
Huet and Ilaria Prosdocimi, *Orthogonal parametrisations of Extreme-Value distributions*
(`arXiv:2602.16283`).

## Main Results

* `gumbel_erratum_counterexample`: on `TauCeti.Probability.gumbelMeasure 0 1` (`μ = 0`, `σ = 1`),
  negating the score-product expectations `-𝔼[(∂_σ log f)^2]` and `-𝔼[∂_μ log f · ∂_σ log f]`
  (Appendix A.2, `sec:gumbel_fisher`, lines 402–406) produces `-i_{σσ} < 0 < i_{σσ}` and
  `-i_{μσ} > 0 > i_{μσ}`, whereas the positive score-product expectations
  (`gumbel_fisher_sigma_sigma` and `gumbel_fisher_mu_sigma`) and negative Hessian expectations
  (`gumbel_neg_hess_sigma_sigma` and `gumbel_neg_hess_mu_sigma`) match the stated Fisher information
  matrix entries.
* `gev2_erratum_counterexample`: on `gev2Measure 1 1` (`σ = 1`, `ξ = 1`), negating the
  score-product expectations `-𝔼[(∂_ξ log f)^2]` and `-𝔼[∂_σ log f · ∂_ξ log f]` (Appendix A.3,
  `sec:GEV2_fisher`, lines 456–460) produces `-i_{ξξ} < 0 < i_{ξξ}` and `-i_{σξ} > 0 > i_{σξ}`,
  whereas the positive score-product expectations (`gev2_fisher_xi_xi` and `gev2_fisher_sigma_xi`)
  match the stated Fisher information matrix entries.

## Axioms

All results rely only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2602_16283

open MeasureTheory

public section

/-- **Erratum 1 Counterexample (`sec:gumbel_fisher`, lines 402–406)**: On the standard Gumbel
distribution `gumbelMeasure 0 1` (`μ = 0`, `σ = 1 > 0`), the negated score-product expectations
`-𝔼[(∂_σ log f)^2]` and `-𝔼[∂_μ log f · ∂_σ log f]` differ strictly from the Fisher information
entries `i_{σσ} = gumbelFisherMatrix 0 1 1 1 > 0` and `i_{μσ} = gumbelFisherMatrix 0 1 0 1 < 0`. -/
theorem gumbel_erratum_counterexample :
    -(∫ x, gumbelScoreSigma 0 1 x ^ 2 ∂(TauCeti.Probability.gumbelMeasure 0 1)) ≠
        gumbelFisherMatrix 0 1 1 1 ∧
      -(∫ x, gumbelScoreMu 0 1 x * gumbelScoreSigma 0 1 x
          ∂(TauCeti.Probability.gumbelMeasure 0 1)) ≠
        gumbelFisherMatrix 0 1 0 1 := by
  have h1 : 0 < gumbelFisherMatrix 0 1 1 1 := by
    rw [gumbelFisherMatrix_one_one, one_pow, div_one]
    exact gumbelSigmaDenom_pos
  have h2 : gumbelFisherMatrix 0 1 0 1 < 0 := by
    rw [gumbelFisherMatrix_zero_one, one_pow, div_one]
    have hγ : Real.eulerMascheroniConstant < 1 :=
      Real.eulerMascheroniConstant_lt_two_thirds.trans (by norm_num)
    linarith
  rw [gumbel_fisher_sigma_sigma zero_lt_one 0, gumbel_fisher_mu_sigma zero_lt_one 0]
  exact ⟨by linarith, by linarith⟩

/-- **Erratum 2 Counterexample (`sec:GEV2_fisher`, lines 456–460)**: On the two-parameter GEV
distribution `gev2Measure 1 1` (`σ = 1 > 0`, `ξ = 1 ≠ 0`), the negated score-product expectations
`-𝔼[(∂_ξ log f)^2]` and `-𝔼[∂_σ log f · ∂_ξ log f]` differ strictly from the Fisher information
entries `i_{ξξ} = gev2FisherMatrix 1 1 1 1 > 0` and `i_{σξ} = gev2FisherMatrix 1 1 0 1 < 0`. -/
theorem gev2_erratum_counterexample :
    -(∫ x, gev2ScoreXi 1 1 x ^ 2 ∂(gev2Measure 1 1)) ≠ gev2FisherMatrix 1 1 1 1 ∧
      -(∫ x, gev2ScoreSigma 1 1 x * gev2ScoreXi 1 1 x ∂(gev2Measure 1 1)) ≠
        gev2FisherMatrix 1 1 0 1 := by
  have h1 : 0 < gev2FisherMatrix 1 1 1 1 := by
    rw [gev2FisherMatrix_one_one]
    have hpi : 0 < Real.pi ^ 2 / 6 := div_pos (sq_pos_of_pos Real.pi_pos) (by norm_num)
    have hsq : 0 ≤ (Real.eulerMascheroniConstant - 2) ^ 2 := sq_nonneg _
    linarith
  have h2 : gev2FisherMatrix 1 1 0 1 < 0 := by
    rw [gev2FisherMatrix_zero_one]
    have hγ : Real.eulerMascheroniConstant < 1 :=
      Real.eulerMascheroniConstant_lt_two_thirds.trans (by norm_num)
    linarith
  rw [gev2_fisher_xi_xi zero_lt_one one_ne_zero, gev2_fisher_sigma_xi zero_lt_one one_ne_zero]
  exact ⟨by linarith, by linarith⟩

end

end Papers.arxiv_2602_16283
