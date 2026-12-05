module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron De Clercq, Merijn Moody, Clélia de
   Mulatier, "Modeling Discrete Data with High-Order Vector Potts Models", arXiv:2606.03429
   (v1), https://arxiv.org/abs/2606.03429. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.StirlingBinet
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2606_03429.MCMEvidence

/-!
# Large-$N$ Log-Evidence Asymptotics and MDL Expansion for ICCs and MCMs

This module formalizes the large-$N$ Stirling–Binet expansion of the Bayesian model evidence for
ICCs and MCMs and its relation to Rissanen's Minimum Description Length (MDL) principle from
Appendix D.10 (`app:log-Evidence:expansion`, Eq. `SM:eq:CM:LogEvidence:expansion`), Section 5.3,
Section 5.4 (`sec:complexity`), and Section 1 (Eq. `eq:MDL`) of Aaron De Clercq, Merijn Moody, and
Clélia de Mulatier, *"Modeling Discrete Data with High-Order Vector Potts Models"*
(`arXiv:2606.03429v1`).

## Main declarations

* `iccLogEvidenceRemainder`, `log_iccEvidence_expansion_eq`, `abs_log_iccEvidence_sub_expansion_le`:
  exact finite-sample identity and explicit non-asymptotic error bound for
  $\log P(\boldsymbol{D} \mid \mathcal{M}_{\mathrm{icc}})$ via Binet's first formula
  `Real.log_Gamma_eq_binetMu` and the bound `Real.binetMu_lt_inv_twelve_mul`.
* `log_iccEvidence_isBigO`: asymptotic $O(1/N)$ expansion of
  $\log P(\boldsymbol{D} \mid \mathcal{M}_{\mathrm{icc}})$ when empirical probabilities are
  uniformly bounded away from zero (Eq. `SM:eq:CM:LogEvidence:expansion`).
* `log_preferredBasisMCMEvidence_sub_expansion_le`, `log_mcmEvidence_sub_expansion_le`:
  finite-sample expansion bounds for MCM log-evidence in a preferred basis and canonically with
  total parameter count $K = |\mathcal{M}| = \sum_C (q^{r_C} - 1)$.
* `le_datasetStateCount_reducedDataset`, `mcm_maxLogLikelihood_eq`,
  `log_preferredBasisMCMEvidence_isBigO`, `log_mcmEvidence_isBigO`,
  `log_mcmEvidence_eq_maxLogLikelihood_isBigO`: $O(1/N)$ MCM log-evidence expansion matching
  the goodness-of-fit maximum log-likelihood, BIC/MDL complexity penalty, and geometric complexity.
* `neg_log_mcmEvidence_eq_maxLogLikelihood_isBigO`, `iccComplexity_two_one_eq_log_pi`: comparison
  between positive Rissanen stochastic complexity $-\log P(\boldsymbol{D} \mid \mathcal{M})$ (whose
  minimum is `dataMCMComplexity`) and the sign-flipped expression printed in `0_intro.tex:260`
  (`eq:MDL`).

## Source correspondence

* Appendix D.10 (`app:log-Evidence:expansion`, `SM:eq:CM:LogEvidence:expansion`):
  `iccLogEvidenceRemainder`, `log_iccEvidence_expansion_eq`,
  `abs_log_iccEvidence_sub_expansion_le`, `log_iccEvidence_isBigO`,
  `log_preferredBasisMCMEvidence_sub_expansion_le`, `log_mcmEvidence_sub_expansion_le`,
  `log_mcmEvidence_isBigO`, `log_mcmEvidence_eq_maxLogLikelihood_isBigO`.
* Section 1 (`eq:MDL`) & Section 5.4 (`sec:complexity`):
  `mcm_maxLogLikelihood_eq`, `neg_log_mcmEvidence_eq_maxLogLikelihood_isBigO`,
  `iccComplexity_two_one_eq_log_pi`.

## Formalization Notes

* In `0_intro.tex:260` (Eq. `eq:MDL`), the printed formula for the description length
  $L(\boldsymbol{\hat{s}} \mid \mathcal{M})$ equals
  $\max_{\boldsymbol{g}} \log P - \frac{K}{2}\log(N/2\pi) - c_{\mathcal{M}} + O(1/N)$, which is
  actually the expansion of $+\log P(\boldsymbol{\hat{s}} \mid \mathcal{M})$ rather than the
  positive description length $-\log P(\boldsymbol{\hat{s}} \mid \mathcal{M})$ (compare
  Section 5.4 `dataMCMComplexity` and Appendix D.10 Eq. `SM:eq:CM:LogEvidence:expansion`). See
  `neg_log_mcmEvidence_eq_maxLogLikelihood_isBigO` and `iccComplexity_two_one_eq_log_pi`.
-/

public section

open scoped BigOperators
open Asymptotics Filter

namespace Papers.arxiv_2606_03429

/-! ### Elementary logarithmic inequalities for the Stirling remainder -/

private lemma log_one_add_le {x : ℝ} (hx : 0 < x) : Real.log (1 + x) ≤ x := by
  have h := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)
  linarith

private lemma div_one_add_le_log_one_add {x : ℝ} (hx : 0 < x) :
    x / (1 + x) ≤ Real.log (1 + x) := by
  have h1 : 0 < 1 + x := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1)
  rw [Real.log_inv] at h
  have hdiff : (1 + x)⁻¹ - 1 = -(x / (1 + x)) := by
    field_simp [h1.ne']
    ring
  linarith

private lemma abs_mul_log_one_add_inv_two_mul_sub_half_le {k : ℝ} (hk : 0 < k) :
    |k * Real.log (1 + 1 / (2 * k)) - 1 / 2| ≤ 1 / (4 * k) := by
  have hx : 0 < 1 / (2 * k) := by positivity
  have hup_log := log_one_add_le hx
  have hlo_log := div_one_add_le_log_one_add hx
  have hup : k * Real.log (1 + 1 / (2 * k)) - 1 / 2 ≤ 1 / (4 * k) := by
    have hmul : k * Real.log (1 + 1 / (2 * k)) ≤ k * (1 / (2 * k)) :=
      mul_le_mul_of_nonneg_left hup_log hk.le
    have hEq : k * (1 / (2 * k)) = 1 / 2 := by field_simp [hk.ne']
    have hpos : (0 : ℝ) ≤ 1 / (4 * k) := by positivity
    linarith
  have hlo : -(1 / (4 * k)) ≤ k * Real.log (1 + 1 / (2 * k)) - 1 / 2 := by
    have hmul : k * ((1 / (2 * k)) / (1 + 1 / (2 * k))) ≤ k * Real.log (1 + 1 / (2 * k)) :=
      mul_le_mul_of_nonneg_left hlo_log hk.le
    have hfrac : k * ((1 / (2 * k)) / (1 + 1 / (2 * k))) = k / (2 * k + 1) := by
      field_simp [hk.ne']
    have hdiff : 1 / 2 - k / (2 * k + 1) = 1 / (2 * (2 * k + 1)) := by
      have hne : 2 * k + 1 ≠ 0 := by positivity
      field_simp [hne]
      ring
    have hbd : 1 / (2 * (2 * k + 1)) ≤ 1 / (4 * k) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  exact abs_le.mpr ⟨hlo, hup⟩

private lemma abs_add_log_one_add_div_two_mul_sub_half_le {N Q : ℝ} (hN : 0 < N) (hQ : 1 ≤ Q) :
    |(N + (Q - 1) / 2) * Real.log (1 + Q / (2 * N)) - Q / 2| ≤ Q ^ 2 / (4 * N) := by
  have hQ_pos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  have hx : 0 < Q / (2 * N) := by positivity
  have hc_pos : 0 < N + (Q - 1) / 2 := by linarith
  have hup_log := log_one_add_le hx
  have hlo_log := div_one_add_le_log_one_add hx
  have hup : (N + (Q - 1) / 2) * Real.log (1 + Q / (2 * N)) - Q / 2 ≤ Q ^ 2 / (4 * N) := by
    have hmul : (N + (Q - 1) / 2) * Real.log (1 + Q / (2 * N)) ≤
        (N + (Q - 1) / 2) * (Q / (2 * N)) :=
      mul_le_mul_of_nonneg_left hup_log hc_pos.le
    have hEq : (N + (Q - 1) / 2) * (Q / (2 * N)) - Q / 2 = Q * (Q - 1) / (4 * N) := by
      field_simp [hN.ne']
      ring
    have hle : Q * (Q - 1) / (4 * N) ≤ Q ^ 2 / (4 * N) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      nlinarith
    linarith
  have hlo : -(Q ^ 2 / (4 * N)) ≤
      (N + (Q - 1) / 2) * Real.log (1 + Q / (2 * N)) - Q / 2 := by
    have hmul : (N + (Q - 1) / 2) * ((Q / (2 * N)) / (1 + Q / (2 * N))) ≤
        (N + (Q - 1) / 2) * Real.log (1 + Q / (2 * N)) :=
      mul_le_mul_of_nonneg_left hlo_log hc_pos.le
    have h2NQ : 2 * N + Q ≠ 0 := by positivity
    have hfrac : (N + (Q - 1) / 2) * ((Q / (2 * N)) / (1 + Q / (2 * N))) =
        (N + (Q - 1) / 2) * Q / (2 * N + Q) := by
      field_simp [hN.ne', h2NQ]
    have hdiff : Q / 2 - (N + (Q - 1) / 2) * Q / (2 * N + Q) = Q / (2 * (2 * N + Q)) := by
      field_simp [h2NQ]
      ring
    have hbd1 : Q / (2 * (2 * N + Q)) ≤ Q / (4 * N) :=
      div_le_div_of_nonneg_left hQ_pos.le (by positivity) (by linarith)
    have hbd2 : Q / (4 * N) ≤ Q ^ 2 / (4 * N) :=
      div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    linarith
  exact abs_le.mpr ⟨hlo, hup⟩

/-! ### Exact expansion and non-asymptotic bound for `Real.log (iccEvidence D)` -/

/-- Exact finite-sample remainder in the Stirling–Binet expansion of `Real.log (iccEvidence D)`
(Appendix D.10, Eqs. `SM:eq:CM:LogEvidence`–`SM:eq:CM:LogEvidence:expansion`). -/
noncomputable def iccLogEvidenceRemainder {q r N : ℕ} [NeZero q]
    (D : Fin N → ColorState q r) : ℝ :=
  (∑ ν : ColorState q r,
    ((datasetStateCount D ν : ℝ) *
      Real.log (1 + 1 / (2 * (datasetStateCount D ν : ℝ))) - 1 / 2)) -
  (((N : ℝ) + ((q : ℝ) ^ r - 1) / 2) * Real.log (1 + (q : ℝ) ^ r / (2 * (N : ℝ))) -
    (q : ℝ) ^ r / 2) +
  (∑ ν : ColorState q r, Real.binetMu ((datasetStateCount D ν : ℝ) + 1 / 2)) -
  Real.binetMu ((N : ℝ) + (q : ℝ) ^ r / 2)

theorem iccLogEvidenceRemainder_def {q r N : ℕ} [NeZero q]
    (D : Fin N → ColorState q r) :
    iccLogEvidenceRemainder D =
      (∑ ν : ColorState q r,
        ((datasetStateCount D ν : ℝ) *
          Real.log (1 + 1 / (2 * (datasetStateCount D ν : ℝ))) - 1 / 2)) -
      (((N : ℝ) + ((q : ℝ) ^ r - 1) / 2) * Real.log (1 + (q : ℝ) ^ r / (2 * (N : ℝ))) -
        (q : ℝ) ^ r / 2) +
      (∑ ν : ColorState q r, Real.binetMu ((datasetStateCount D ν : ℝ) + 1 / 2)) -
      Real.binetMu ((N : ℝ) + (q : ℝ) ^ r / 2) := by
  rfl

private lemma card_colorState_real (q r : ℕ) [NeZero q] :
    (Fintype.card (ColorState q r) : ℝ) = (q : ℝ) ^ r := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  push_cast
  rfl

/-- Exact Stirling–Binet decomposition of the ICC log-evidence when every state is observed at
least once (`hN : 0 < N`, `hobs : ∀ ν, 0 < datasetStateCount D ν`), expressing
`Real.log (iccEvidence D)` as `-N * S(D) - ((q^r - 1)/2) * log(N/(2π)) - c_icc(q, r)` plus the
explicit remainder `iccLogEvidenceRemainder D`. -/
theorem log_iccEvidence_expansion_eq {q r N : ℕ} [NeZero q] (hN : 0 < N)
    (D : Fin N → ColorState q r) (hobs : ∀ ν : ColorState q r, 0 < datasetStateCount D ν) :
    Real.log (iccEvidence D) =
      -(N : ℝ) * datasetEntropy D -
        (((q : ℝ) ^ r - 1) / 2) * Real.log ((N : ℝ) / (2 * Real.pi)) -
        iccComplexity q r +
        ((∑ ν : ColorState q r,
            ((datasetStateCount D ν : ℝ) *
              Real.log (1 + 1 / (2 * (datasetStateCount D ν : ℝ))) - 1 / 2)) -
          (((N : ℝ) + ((q : ℝ) ^ r - 1) / 2) * Real.log (1 + (q : ℝ) ^ r / (2 * (N : ℝ))) -
            (q : ℝ) ^ r / 2) +
          (∑ ν : ColorState q r, Real.binetMu ((datasetStateCount D ν : ℝ) + 1 / 2)) -
          Real.binetMu ((N : ℝ) + (q : ℝ) ^ r / 2)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hQ_pos : (0 : ℝ) < (q : ℝ) ^ r := pow_pos hq_pos r
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hk_pos : ∀ ν : ColorState q r, (0 : ℝ) < (datasetStateCount D ν : ℝ) := fun ν ↦
    Nat.cast_pos.mpr (hobs ν)
  have hsqrt_pi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hGQ : Real.Gamma ((q : ℝ) ^ r / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hGN : Real.Gamma ((N : ℝ) + (q : ℝ) ^ r / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hGprod : ∀ ν : ColorState q r,
      Real.Gamma ((datasetStateCount D ν : ℝ) + 1 / 2) / Real.sqrt Real.pi ≠ 0 := fun ν ↦
    (div_pos (Real.Gamma_pos_of_pos (by positivity)) hsqrt_pi_pos).ne'
  have hprod_ne : (∏ ν : ColorState q r,
      Real.Gamma ((datasetStateCount D ν : ℝ) + 1 / 2) / Real.sqrt Real.pi) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun ν _ ↦ hGprod ν
  have hlog_ev : Real.log (iccEvidence D) =
      (∑ ν : ColorState q r, Real.log (Real.Gamma ((datasetStateCount D ν : ℝ) + 1 / 2))) -
        Real.log (Real.Gamma ((N : ℝ) + (q : ℝ) ^ r / 2)) - iccComplexity q r := by
    rw [iccEvidence_def, Real.log_mul (div_ne_zero hGQ hGN) hprod_ne, Real.log_div hGQ hGN,
      Real.log_prod (fun ν _ ↦ hGprod ν)]
    have hterm : ∀ ν : ColorState q r,
        Real.log (Real.Gamma ((datasetStateCount D ν : ℝ) + 1 / 2) / Real.sqrt Real.pi) =
          Real.log (Real.Gamma ((datasetStateCount D ν : ℝ) + 1 / 2)) -
            (1 / 2 : ℝ) * Real.log Real.pi := fun ν ↦ by
      rw [Real.log_div (Real.Gamma_pos_of_pos (by positivity)).ne' hsqrt_pi_pos.ne',
        Real.sqrt_eq_rpow, Real.log_rpow Real.pi_pos]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      card_colorState_real, iccComplexity_eq q r]
    ring
  have hbinet_k : ∀ ν : ColorState q r,
      Real.log (Real.Gamma ((datasetStateCount D ν : ℝ) + 1 / 2)) =
        (datasetStateCount D ν : ℝ) * Real.log (datasetStateCount D ν : ℝ) +
          ((datasetStateCount D ν : ℝ) *
            Real.log (1 + 1 / (2 * (datasetStateCount D ν : ℝ))) - 1 / 2) -
          (datasetStateCount D ν : ℝ) + Real.log (2 * Real.pi) / 2 +
          Real.binetMu ((datasetStateCount D ν : ℝ) + 1 / 2) := fun ν ↦ by
    have hk := hk_pos ν
    have hsplit : (datasetStateCount D ν : ℝ) + 1 / 2 =
        (datasetStateCount D ν : ℝ) * (1 + 1 / (2 * (datasetStateCount D ν : ℝ))) := by
      field_simp [hk.ne']
    have h1x : (0 : ℝ) < 1 + 1 / (2 * (datasetStateCount D ν : ℝ)) := by positivity
    have hlog_add : Real.log ((datasetStateCount D ν : ℝ) + 1 / 2) =
        Real.log (datasetStateCount D ν : ℝ) +
          Real.log (1 + 1 / (2 * (datasetStateCount D ν : ℝ))) := by
      rw [hsplit, Real.log_mul hk.ne' h1x.ne']
    rw [Real.log_Gamma_eq_binetMu (by positivity), hlog_add]
    ring
  have hbinet_N :
      Real.log (Real.Gamma ((N : ℝ) + (q : ℝ) ^ r / 2)) =
        (N : ℝ) * Real.log (N : ℝ) + (((q : ℝ) ^ r - 1) / 2) * Real.log (N : ℝ) +
          (((N : ℝ) + ((q : ℝ) ^ r - 1) / 2) * Real.log (1 + (q : ℝ) ^ r / (2 * (N : ℝ))) -
            (q : ℝ) ^ r / 2) -
          (N : ℝ) + Real.log (2 * Real.pi) / 2 +
          Real.binetMu ((N : ℝ) + (q : ℝ) ^ r / 2) := by
    have hsplit : (N : ℝ) + (q : ℝ) ^ r / 2 =
        (N : ℝ) * (1 + (q : ℝ) ^ r / (2 * (N : ℝ))) := by
      field_simp [hN_pos.ne']
    have h1x : (0 : ℝ) < 1 + (q : ℝ) ^ r / (2 * (N : ℝ)) := by positivity
    have hlog_add : Real.log ((N : ℝ) + (q : ℝ) ^ r / 2) =
        Real.log (N : ℝ) + Real.log (1 + (q : ℝ) ^ r / (2 * (N : ℝ))) := by
      rw [hsplit, Real.log_mul hN_pos.ne' h1x.ne']
    rw [Real.log_Gamma_eq_binetMu (by positivity), hlog_add]
    ring
  have hsum_k : (∑ ν : ColorState q r, (datasetStateCount D ν : ℝ)) = (N : ℝ) := by
    exact_mod_cast sum_datasetStateCount D
  have hentropy : (∑ ν : ColorState q r,
      (datasetStateCount D ν : ℝ) * Real.log (datasetStateCount D ν : ℝ)) -
      (N : ℝ) * Real.log (N : ℝ) = -(N : ℝ) * datasetEntropy D := by
    rw [datasetEntropy_def]
    have hN_log : (N : ℝ) * Real.log (N : ℝ) =
        ∑ ν : ColorState q r, (datasetStateCount D ν : ℝ) * Real.log (N : ℝ) := by
      rw [← Finset.sum_mul, hsum_k]
    rw [hN_log, ← Finset.sum_sub_distrib, neg_mul_neg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    have hk := hk_pos ν
    rw [empiricalProb_def, Real.log_div hk.ne' hN_pos.ne']
    have hkN : (N : ℝ) * ((datasetStateCount D ν : ℝ) / (N : ℝ)) = (datasetStateCount D ν : ℝ) := by
      field_simp [hN_pos.ne']
    calc (datasetStateCount D ν : ℝ) * Real.log (datasetStateCount D ν : ℝ) -
          (datasetStateCount D ν : ℝ) * Real.log (N : ℝ)
        = (datasetStateCount D ν : ℝ) *
            (Real.log (datasetStateCount D ν : ℝ) - Real.log (N : ℝ)) := by ring
      _ = (N : ℝ) * ((datasetStateCount D ν : ℝ) / (N : ℝ) *
            (Real.log (datasetStateCount D ν : ℝ) - Real.log (N : ℝ))) := by
          rw [← mul_assoc, hkN]
  let rem1 : ColorState q r → ℝ := fun ν ↦
    (datasetStateCount D ν : ℝ) * Real.log (1 + 1 / (2 * (datasetStateCount D ν : ℝ))) - 1 / 2
  have hsum_binet : ∑ ν : ColorState q r,
      Real.log (Real.Gamma ((datasetStateCount D ν : ℝ) + 1 / 2)) =
      (∑ ν : ColorState q r,
        (datasetStateCount D ν : ℝ) * Real.log (datasetStateCount D ν : ℝ)) +
        (∑ ν : ColorState q r, rem1 ν) -
        (N : ℝ) + (q : ℝ) ^ r * (Real.log (2 * Real.pi) / 2) +
        (∑ ν : ColorState q r, Real.binetMu ((datasetStateCount D ν : ℝ) + 1 / 2)) := by
    have hrew : ∀ ν : ColorState q r,
        Real.log (Real.Gamma ((datasetStateCount D ν : ℝ) + 1 / 2)) =
          ((datasetStateCount D ν : ℝ) * Real.log (datasetStateCount D ν : ℝ) + rem1 ν) -
            (datasetStateCount D ν : ℝ) + Real.log (2 * Real.pi) / 2 +
            Real.binetMu ((datasetStateCount D ν : ℝ) + 1 / 2) := fun ν ↦ hbinet_k ν
    simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum_k, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, card_colorState_real]
    rw [Finset.sum_add_distrib]
  have hlog_N2pi : Real.log ((N : ℝ) / (2 * Real.pi)) =
      Real.log (N : ℝ) - Real.log (2 * Real.pi) :=
    Real.log_div hN_pos.ne' (by positivity)
  rw [hlog_ev, hsum_binet, hbinet_N, hlog_N2pi]
  dsimp only [rem1]
  linear_combination hentropy

/-- Equivalent form of `log_iccEvidence_expansion_eq` in terms of `iccLogEvidenceRemainder D`. -/
theorem log_iccEvidence_eq_expansion_add_remainder {q r N : ℕ} [NeZero q] (hN : 0 < N)
    (D : Fin N → ColorState q r) (hobs : ∀ ν : ColorState q r, 0 < datasetStateCount D ν) :
    Real.log (iccEvidence D) =
      -(N : ℝ) * datasetEntropy D -
        (((q : ℝ) ^ r - 1) / 2) * Real.log ((N : ℝ) / (2 * Real.pi)) -
        iccComplexity q r + iccLogEvidenceRemainder D := by
  rw [iccLogEvidenceRemainder_def]
  exact log_iccEvidence_expansion_eq hN D hobs

/-- Non-asymptotic bound on the error of the Stirling–Binet expansion of
`Real.log (iccEvidence D)` when every state is observed (`0 < datasetStateCount D ν`). -/
theorem abs_log_iccEvidence_sub_expansion_le {q r N : ℕ} [NeZero q] (hN : 0 < N)
    (D : Fin N → ColorState q r) (hobs : ∀ ν : ColorState q r, 0 < datasetStateCount D ν) :
    |Real.log (iccEvidence D) -
        (-(N : ℝ) * datasetEntropy D -
          (((q : ℝ) ^ r - 1) / 2) * Real.log ((N : ℝ) / (2 * Real.pi)) -
          iccComplexity q r)| ≤
      (∑ ν : ColorState q r, 1 / (3 * (datasetStateCount D ν : ℝ))) +
        ((q : ℝ) ^ (2 * r) + 1) / (4 * (N : ℝ)) := by
  have hq_one : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hQ_one : (1 : ℝ) ≤ (q : ℝ) ^ r := one_le_pow₀ hq_one
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hk_pos : ∀ ν : ColorState q r, (0 : ℝ) < (datasetStateCount D ν : ℝ) := fun ν ↦
    Nat.cast_pos.mpr (hobs ν)
  have hdiff : Real.log (iccEvidence D) -
      (-(N : ℝ) * datasetEntropy D -
        (((q : ℝ) ^ r - 1) / 2) * Real.log ((N : ℝ) / (2 * Real.pi)) -
        iccComplexity q r) =
      (∑ ν : ColorState q r,
        ((datasetStateCount D ν : ℝ) *
          Real.log (1 + 1 / (2 * (datasetStateCount D ν : ℝ))) - 1 / 2 +
          Real.binetMu ((datasetStateCount D ν : ℝ) + 1 / 2))) -
      ((((N : ℝ) + ((q : ℝ) ^ r - 1) / 2) * Real.log (1 + (q : ℝ) ^ r / (2 * (N : ℝ))) -
        (q : ℝ) ^ r / 2) +
        Real.binetMu ((N : ℝ) + (q : ℝ) ^ r / 2)) := by
    rw [log_iccEvidence_expansion_eq hN D hobs, Finset.sum_add_distrib]
    ring
  rw [hdiff]
  have hsum_bd : |∑ ν : ColorState q r,
      ((datasetStateCount D ν : ℝ) *
        Real.log (1 + 1 / (2 * (datasetStateCount D ν : ℝ))) - 1 / 2 +
        Real.binetMu ((datasetStateCount D ν : ℝ) + 1 / 2))| ≤
      ∑ ν : ColorState q r, 1 / (3 * (datasetStateCount D ν : ℝ)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ν _ ↦ ?_)
    have hk := hk_pos ν
    have h1 := abs_mul_log_one_add_inv_two_mul_sub_half_le hk
    have hmu_pos := Real.binetMu_pos (by positivity : 0 < (datasetStateCount D ν : ℝ) + 1 / 2)
    have hmu_lt :=
      Real.binetMu_lt_inv_twelve_mul (by positivity : 0 < (datasetStateCount D ν : ℝ) + 1 / 2)
    have hmu_bd : |Real.binetMu ((datasetStateCount D ν : ℝ) + 1 / 2)| ≤
        1 / (12 * (datasetStateCount D ν : ℝ)) := by
      rw [abs_of_pos hmu_pos]
      exact hmu_lt.le.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
    have h3 : 1 / (4 * (datasetStateCount D ν : ℝ)) +
        1 / (12 * (datasetStateCount D ν : ℝ)) =
        1 / (3 * (datasetStateCount D ν : ℝ)) := by
      field_simp [hk.ne']
      ring
    calc |(datasetStateCount D ν : ℝ) *
            Real.log (1 + 1 / (2 * (datasetStateCount D ν : ℝ))) - 1 / 2 +
            Real.binetMu ((datasetStateCount D ν : ℝ) + 1 / 2)|
        ≤ |(datasetStateCount D ν : ℝ) *
              Real.log (1 + 1 / (2 * (datasetStateCount D ν : ℝ))) - 1 / 2| +
            |Real.binetMu ((datasetStateCount D ν : ℝ) + 1 / 2)| := abs_add_le _ _
      _ ≤ 1 / (4 * (datasetStateCount D ν : ℝ)) + 1 / (12 * (datasetStateCount D ν : ℝ)) :=
          add_le_add h1 hmu_bd
      _ = 1 / (3 * (datasetStateCount D ν : ℝ)) := h3
  have hN_bd : |(((N : ℝ) + ((q : ℝ) ^ r - 1) / 2) *
        Real.log (1 + (q : ℝ) ^ r / (2 * (N : ℝ))) - (q : ℝ) ^ r / 2) +
        Real.binetMu ((N : ℝ) + (q : ℝ) ^ r / 2)| ≤
      ((q : ℝ) ^ (2 * r) + 1) / (4 * (N : ℝ)) := by
    have hQ_pos : (0 : ℝ) < (q : ℝ) ^ r := by positivity
    have h1 := abs_add_log_one_add_div_two_mul_sub_half_le hN_pos hQ_one
    have hmu_pos := Real.binetMu_pos (by positivity : 0 < (N : ℝ) + (q : ℝ) ^ r / 2)
    have hmu_lt := Real.binetMu_lt_inv_twelve_mul (by positivity : 0 < (N : ℝ) + (q : ℝ) ^ r / 2)
    have hmu_bd : |Real.binetMu ((N : ℝ) + (q : ℝ) ^ r / 2)| ≤ 1 / (4 * (N : ℝ)) := by
      rw [abs_of_pos hmu_pos]
      exact hmu_lt.le.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
    have hpow : ((q : ℝ) ^ r) ^ 2 = (q : ℝ) ^ (2 * r) := by
      rw [← pow_mul, mul_comm r 2]
    have hsum_eq : ((q : ℝ) ^ r) ^ 2 / (4 * (N : ℝ)) + 1 / (4 * (N : ℝ)) =
        ((q : ℝ) ^ (2 * r) + 1) / (4 * (N : ℝ)) := by
      rw [hpow, add_div]
    calc |(((N : ℝ) + ((q : ℝ) ^ r - 1) / 2) *
            Real.log (1 + (q : ℝ) ^ r / (2 * (N : ℝ))) - (q : ℝ) ^ r / 2) +
            Real.binetMu ((N : ℝ) + (q : ℝ) ^ r / 2)|
        ≤ |((N : ℝ) + ((q : ℝ) ^ r - 1) / 2) *
              Real.log (1 + (q : ℝ) ^ r / (2 * (N : ℝ))) - (q : ℝ) ^ r / 2| +
            |Real.binetMu ((N : ℝ) + (q : ℝ) ^ r / 2)| := abs_add_le _ _
      _ ≤ ((q : ℝ) ^ r) ^ 2 / (4 * (N : ℝ)) + 1 / (4 * (N : ℝ)) := add_le_add h1 hmu_bd
      _ = ((q : ℝ) ^ (2 * r) + 1) / (4 * (N : ℝ)) := hsum_eq
  exact (abs_sub _ _).trans (add_le_add hsum_bd hN_bd)

/-! ### Large-$N$ $O(1/N)$ asymptotics for ICC log-evidence (`SM:eq:CM:LogEvidence:expansion`) -/

/-- Large-$N$ asymptotic expansion of the ICC log-evidence (Appendix D.10, Eq.
`SM:eq:CM:LogEvidence:expansion`): when every empirical state probability is uniformly bounded away
from zero (`c * N ≤ k_ν` for some `c > 0` and all sufficiently large `N`),
$\log P(\boldsymbol{D}_N \mid \mathcal{M}_{\mathrm{icc}}) = -N S(\boldsymbol{D}_N) -
\frac{q^r - 1}{2}\log\bigl(\frac{N}{2\pi}\bigr) - c_{\mathrm{icc}}(q, r) + O(1/N)$. -/
theorem log_iccEvidence_isBigO {q r : ℕ} [NeZero q]
    (D : (N : ℕ) → Fin N → ColorState q r) {c : ℝ} (hc : 0 < c)
    (hobs : ∀ᶠ (N : ℕ) in Filter.atTop,
      ∀ ν : ColorState q r, c * (N : ℝ) ≤ (datasetStateCount (D N) ν : ℝ)) :
    (fun N : ℕ ↦ Real.log (iccEvidence (D N)) -
      (-(N : ℝ) * datasetEntropy (D N) -
        (((q : ℝ) ^ r - 1) / 2) * Real.log ((N : ℝ) / (2 * Real.pi)) -
        iccComplexity q r)) =O[Filter.atTop] fun N : ℕ ↦ (N : ℝ)⁻¹ := by
  refine IsBigO.of_bound ((q : ℝ) ^ r / (3 * c) + ((q : ℝ) ^ (2 * r) + 1) / 4) ?_
  filter_upwards [eventually_gt_atTop 0, hobs] with N hN hobsN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hcnt_pos : ∀ ν : ColorState q r, 0 < datasetStateCount (D N) ν := fun ν ↦ by
    have hcN : 0 < (datasetStateCount (D N) ν : ℝ) := lt_of_lt_of_le (by positivity) (hobsN ν)
    exact_mod_cast hcN
  have hbd := abs_log_iccEvidence_sub_expansion_le hN (D N) hcnt_pos
  have hsum_le : (∑ ν : ColorState q r, 1 / (3 * (datasetStateCount (D N) ν : ℝ))) ≤
      ((q : ℝ) ^ r / (3 * c)) * (N : ℝ)⁻¹ := by
    have hterm : ∀ ν : ColorState q r,
        1 / (3 * (datasetStateCount (D N) ν : ℝ)) ≤ (1 / (3 * c)) * (N : ℝ)⁻¹ := fun ν ↦ by
      have h1 : 3 * (c * (N : ℝ)) ≤ 3 * (datasetStateCount (D N) ν : ℝ) :=
        mul_le_mul_of_nonneg_left (hobsN ν) (by norm_num)
      have h2 := one_div_le_one_div_of_le (by positivity : 0 < 3 * (c * (N : ℝ))) h1
      calc 1 / (3 * (datasetStateCount (D N) ν : ℝ))
          ≤ 1 / (3 * (c * (N : ℝ))) := h2
        _ = (1 / (3 * c)) * (N : ℝ)⁻¹ := by field_simp [hc.ne', hN_pos.ne']
    calc (∑ ν : ColorState q r, 1 / (3 * (datasetStateCount (D N) ν : ℝ)))
        ≤ ∑ _ : ColorState q r, (1 / (3 * c)) * (N : ℝ)⁻¹ :=
          Finset.sum_le_sum fun ν _ ↦ hterm ν
      _ = ((q : ℝ) ^ r / (3 * c)) * (N : ℝ)⁻¹ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_colorState_real]
          ring
  have hN_rew : ((q : ℝ) ^ (2 * r) + 1) / (4 * (N : ℝ)) =
      (((q : ℝ) ^ (2 * r) + 1) / 4) * (N : ℝ)⁻¹ := by
    field_simp [hN_pos.ne']
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hN_pos.le)]
  linarith

/-! ### Generalization to Minimally Complex Models (MCMs) and comparison with `eq:MDL` -/

/-- Finite-sample Stirling–Binet expansion error bound for `preferredBasisMCMEvidence` obtained by
summing `abs_log_iccEvidence_sub_expansion_le` across all ICCs `C ∈ parts`. -/
theorem log_preferredBasisMCMEvidence_sub_expansion_le {q n N : ℕ} [NeZero q] (hN : 0 < N)
    (parts : Finset (Finset (InteractionVec q n))) (T : GaugeTransform q n)
    (block : Finset (InteractionVec q n) → Finset (Fin n))
    (hcard : ∀ C ∈ parts, (block C).card = modelRank C)
    (D : Fin N → ColorState q n)
    (hobs : ∀ C ∈ parts, ∀ ν : ColorState q (block C).card,
      0 < datasetStateCount (reducedDataset T (block C) D) ν) :
    |Real.log (preferredBasisMCMEvidence parts T block D) -
        (-(N : ℝ) * ((n - modelRank (parts.biUnion id) : ℕ) : ℝ) * Real.log (q : ℝ) -
          (N : ℝ) * ∑ C ∈ parts, datasetEntropy (reducedDataset T (block C) D) -
          ((∑ C ∈ parts, ((q : ℝ) ^ modelRank C - 1)) / 2) *
            Real.log ((N : ℝ) / (2 * Real.pi)) -
          mcmComplexity q parts)| ≤
      ∑ C ∈ parts,
        ((∑ ν : ColorState q (block C).card,
            1 / (3 * (datasetStateCount (reducedDataset T (block C) D) ν : ℝ))) +
          ((q : ℝ) ^ (2 * modelRank C) + 1) / (4 * (N : ℝ))) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hpref_ne : (1 / (q : ℝ) ^ (N * (n - modelRank (parts.biUnion id)))) ≠ 0 := by positivity
  have hprod_ne : (∏ C ∈ parts, iccEvidence (reducedDataset T (block C) D)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun C _ ↦ (iccEvidence_pos _).ne'
  have hlog_pref : Real.log (preferredBasisMCMEvidence parts T block D) =
      -(N : ℝ) * ((n - modelRank (parts.biUnion id) : ℕ) : ℝ) * Real.log (q : ℝ) +
        ∑ C ∈ parts, Real.log (iccEvidence (reducedDataset T (block C) D)) := by
    rw [preferredBasisMCMEvidence_def, Real.log_mul hpref_ne hprod_ne, one_div, Real.log_inv,
      Real.log_pow, Real.log_prod (fun C _ ↦ (iccEvidence_pos _).ne')]
    push_cast
    ring
  have hdiff : Real.log (preferredBasisMCMEvidence parts T block D) -
      (-(N : ℝ) * ((n - modelRank (parts.biUnion id) : ℕ) : ℝ) * Real.log (q : ℝ) -
        (N : ℝ) * ∑ C ∈ parts, datasetEntropy (reducedDataset T (block C) D) -
        ((∑ C ∈ parts, ((q : ℝ) ^ modelRank C - 1)) / 2) *
          Real.log ((N : ℝ) / (2 * Real.pi)) -
        mcmComplexity q parts) =
      ∑ C ∈ parts,
        (Real.log (iccEvidence (reducedDataset T (block C) D)) -
          (-(N : ℝ) * datasetEntropy (reducedDataset T (block C) D) -
            (((q : ℝ) ^ modelRank C - 1) / 2) * Real.log ((N : ℝ) / (2 * Real.pi)) -
            iccComplexity q (modelRank C))) := by
    rw [hlog_pref, mcmComplexity_def, Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
    calc (-(N : ℝ) * ((n - modelRank (parts.biUnion id) : ℕ) : ℝ) * Real.log (q : ℝ) +
            ∑ C ∈ parts, Real.log (iccEvidence (reducedDataset T (block C) D))) -
          (-(N : ℝ) * ((n - modelRank (parts.biUnion id) : ℕ) : ℝ) * Real.log (q : ℝ) -
            ∑ C ∈ parts, (N : ℝ) * datasetEntropy (reducedDataset T (block C) D) -
            ∑ C ∈ parts, ((q : ℝ) ^ modelRank C - 1) / 2 * Real.log ((N : ℝ) / (2 * Real.pi)) -
            ∑ C ∈ parts, iccComplexity q (modelRank C))
        = (∑ C ∈ parts, Real.log (iccEvidence (reducedDataset T (block C) D))) +
            ((∑ C ∈ parts, (N : ℝ) * datasetEntropy (reducedDataset T (block C) D)) +
              (∑ C ∈ parts,
                ((q : ℝ) ^ modelRank C - 1) / 2 * Real.log ((N : ℝ) / (2 * Real.pi))) +
              ∑ C ∈ parts, iccComplexity q (modelRank C)) := by ring
      _ = ∑ C ∈ parts,
            (Real.log (iccEvidence (reducedDataset T (block C) D)) -
              (-(N : ℝ) * datasetEntropy (reducedDataset T (block C) D) -
                (((q : ℝ) ^ modelRank C - 1) / 2) * Real.log ((N : ℝ) / (2 * Real.pi)) -
                iccComplexity q (modelRank C))) := by
          simp_rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun C _ ↦ by ring
  rw [hdiff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun C hC ↦ ?_)
  have hC_card := hcard C hC
  have hbd := abs_log_iccEvidence_sub_expansion_le hN (reducedDataset T (block C) D) (hobs C hC)
  have hq1 : (q : ℝ) ^ (block C).card = (q : ℝ) ^ modelRank C := by rw [hC_card]
  have hq2 : (q : ℝ) ^ (2 * (block C).card) = (q : ℝ) ^ (2 * modelRank C) := by rw [hC_card]
  have hcc : iccComplexity q (block C).card = iccComplexity q (modelRank C) := by rw [hC_card]
  rw [hq1, hq2, hcc] at hbd
  exact hbd

/-- Canonical finite-sample Stirling–Binet expansion error bound for `mcmEvidence hq M D`, where
`M = parts.biUnion id` has `K = M.card = ∑ C ∈ parts, (q ^ modelRank C - 1)` operators. -/
theorem log_mcmEvidence_sub_expansion_le {q n N : ℕ} [NeZero q] (hq : 2 ≤ q) (hN : 0 < N)
    {parts : Finset (Finset (InteractionVec q n))} (hparts : IsMCMPartition parts)
    {T : GaugeTransform q n} {block : Finset (InteractionVec q n) → Finset (Fin n)}
    (hblock : ∀ C ∈ parts, (block C).card = modelRank C ∧ gtModel T C = completeBlock (block C))
    (D : Fin N → ColorState q n)
    (hobs : ∀ C ∈ parts, ∀ ν : ColorState q (block C).card,
      0 < datasetStateCount (reducedDataset T (block C) D) ν) :
    |Real.log (mcmEvidence hq (parts.biUnion id) D) -
        (-(N : ℝ) * ((n - modelRank (parts.biUnion id) : ℕ) : ℝ) * Real.log (q : ℝ) -
          (N : ℝ) * ∑ C ∈ parts, datasetEntropy (reducedDataset T (block C) D) -
          (((parts.biUnion id).card : ℝ) / 2) * Real.log ((N : ℝ) / (2 * Real.pi)) -
          mcmComplexity q parts)| ≤
      ∑ C ∈ parts,
        ((∑ ν : ColorState q (block C).card,
            1 / (3 * (datasetStateCount (reducedDataset T (block C) D) ν : ℝ))) +
          ((q : ℝ) ^ (2 * modelRank C) + 1) / (4 * (N : ℝ))) := by
  have hcard_eq : ((parts.biUnion id).card : ℝ) = ∑ C ∈ parts, ((q : ℝ) ^ modelRank C - 1) := by
    rw [IsMCMPartition.card_eq_sum hq hparts]
    push_cast
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    have hpow : 1 ≤ q ^ modelRank C := Nat.one_le_pow _ _ (by omega)
    rw [Nat.cast_sub hpow]
    push_cast
    rfl
  rw [mcmEvidence_eq_preferredBasis hq hparts rfl hblock D, hcard_eq]
  exact log_preferredBasisMCMEvidence_sub_expansion_le hN parts T block
    (fun C hC ↦ (hblock C hC).1) D hobs

/-- Surjectivity of coordinate restriction onto any preferred block implies that a uniform lower
bound on full-state counts transfers verbatim to every reduced dataset `reducedDataset T A D`. -/
theorem le_datasetStateCount_reducedDataset {q n N : ℕ}
    (T : GaugeTransform q n) (A : Finset (Fin n)) (D : Fin N → ColorState q n)
    {b : ℝ} (hD : ∀ α : ColorState q n, b ≤ (datasetStateCount D α : ℝ))
    (ν : ColorState q A.card) :
    b ≤ (datasetStateCount (reducedDataset T A D) ν : ℝ) := by
  let α₀ : ColorState q n := gtColor T⁻¹ (coordEmbed A ν)
  have hsub : (Finset.univ.filter fun i : Fin N ↦ D i = α₀) ⊆
      Finset.univ.filter fun i : Fin N ↦ reducedDataset T A D i = ν := by
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨Finset.mem_univ i, ?_⟩
    rw [reducedDataset_def]
    dsimp only
    rw [hi.2]
    dsimp only [α₀]
    rw [gtColor_gtColor_inv, coordRestrict_coordEmbed]
  have hcard : datasetStateCount D α₀ ≤ datasetStateCount (reducedDataset T A D) ν := by
    rw [datasetStateCount_def, datasetStateCount_def]
    exact Finset.card_le_card hsub
  exact (hD α₀).trans (Nat.cast_le.mpr hcard)

private lemma pairwiseDisjoint_of_preferredBasis {q n : ℕ} [NeZero q] (hq : 2 ≤ q)
    {parts : Finset (Finset (InteractionVec q n))} (hparts : IsMCMPartition parts)
    {T : GaugeTransform q n} {block : Finset (InteractionVec q n) → Finset (Fin n)}
    (hblock : ∀ C ∈ parts, (block C).card = modelRank C ∧ gtModel T C = completeBlock (block C)) :
    (parts : Set (Finset (InteractionVec q n))).PairwiseDisjoint block := by
  have _ : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr (by omega)
  rw [IsMCMPartition_def] at hparts
  rcases (IsIndependentComponents_def parts).mp hparts.2 with ⟨B, hB⟩
  have hdisjC := ((IsIndependentWithBases_def parts B).mp hB).1
  intro C₁ hC₁ C₂ hC₂ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro i hi₁ hi₂
  have hsing : ∀ {C : Finset (InteractionVec q n)}, i ∈ block C →
      (Pi.single i (1 : ZMod q) : InteractionVec q n) ∈ completeBlock (block C) := fun hi ↦ by
    rw [mem_completeBlock_iff]
    refine ⟨fun h0 ↦ (one_ne_zero : (1 : ZMod q) ≠ 0) (by simpa using congrFun h0 i), fun j hj ↦ ?_⟩
    by_cases hji : j = i
    · subst hji; exact hi
    · exfalso; exact hj (Pi.single_eq_of_ne hji 1)
  have h1 := hsing hi₁
  have h2 := hsing hi₂
  rw [← (hblock C₁ hC₁).2, mem_gtModel_iff] at h1
  rw [← (hblock C₂ hC₂).2, mem_gtModel_iff] at h2
  exact Finset.disjoint_left.mp (hdisjC hC₁ hC₂ hne) h1 h2

/-- Exact attainment of the MCM maximum log-likelihood over conjugate-symmetric parameters
`IsConjugateParam g` whenever `0 < N` and every ICC reduced dataset observes all states. -/
theorem mcm_maxLogLikelihood_eq {q n N : ℕ} [NeZero q] (hq : 2 ≤ q) (hN : 0 < N)
    {parts : Finset (Finset (InteractionVec q n))} (hparts : IsMCMPartition parts)
    {T : GaugeTransform q n} {block : Finset (InteractionVec q n) → Finset (Fin n)}
    (hblock : ∀ C ∈ parts, (block C).card = modelRank C ∧ gtModel T C = completeBlock (block C))
    (D : Fin N → ColorState q n)
    (hobs : ∀ C ∈ parts, ∀ ν : ColorState q (block C).card,
      0 < datasetStateCount (reducedDataset T (block C) D) ν) :
    (⨆ g : {g : InteractionVec q n → ℂ // IsConjugateParam g},
        Real.log (datasetLikelihood (parts.biUnion id) g.1 D)) =
      -(N : ℝ) * ((n - modelRank (parts.biUnion id) : ℕ) : ℝ) * Real.log (q : ℝ) -
        (N : ℝ) * ∑ C ∈ parts, datasetEntropy (reducedDataset T (block C) D) := by
  classical
  have hdisj := pairwiseDisjoint_of_preferredBasis hq hparts hblock
  let mleVal : ℝ := (1 / (q : ℝ) ^ (N * (n - modelRank (parts.biUnion id)))) *
    ∏ C : parts, ∏ ν : ColorState q (block C.1).card,
      (empiricalProb (reducedDataset T (block C.1) D) ν) ^
        datasetStateCount (reducedDataset T (block C.1) D) ν
  have hmle_pos : 0 < mleVal := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
    refine mul_pos (by positivity) (Finset.prod_pos fun C _ ↦ Finset.prod_pos fun ν _ ↦ ?_)
    have hk_pos : 0 < datasetStateCount (reducedDataset T (block C.1) D) ν := hobs C.1 C.2 ν
    have hp_pos : 0 < empiricalProb (reducedDataset T (block C.1) D) ν := by
      rw [empiricalProb_def]
      exact div_pos (Nat.cast_pos.mpr hk_pos) (Nat.cast_pos.mpr hN)
    exact pow_pos hp_pos _
  have hlog_eq : Real.log mleVal =
      -(N : ℝ) * ((n - modelRank (parts.biUnion id) : ℕ) : ℝ) * Real.log (q : ℝ) -
        (N : ℝ) * ∑ C ∈ parts, datasetEntropy (reducedDataset T (block C) D) := by
    have h := (preferredBasis_mcm_maxLikelihood_eq hq hN hparts hdisj hblock
      (g := fun _ ↦ 0) (by rw [IsConjugateParam_def]; intro _; simp) D).2
    simpa only [Finset.sum_coe_sort parts (fun C ↦ datasetEntropy (reducedDataset T (block C) D))]
      using h
  have hle : ∀ g : {g : InteractionVec q n → ℂ // IsConjugateParam g},
      Real.log (datasetLikelihood (parts.biUnion id) g.1 D) ≤ Real.log mleVal := fun g ↦ by
    have hlik_pos : 0 < datasetLikelihood (parts.biUnion id) g.1 D := by
      rw [datasetLikelihood_def]
      exact Finset.prod_pos fun i _ ↦ realSpinModelProb_pos _ _ _
    have hlik_le := (preferredBasis_mcm_maxLikelihood_eq hq hN hparts hdisj hblock g.2 D).1
    exact (Real.log_le_log_iff hlik_pos hmle_pos).mpr hlik_le
  let gC : ∀ C : parts, iccParamSet q (block C.1).card := fun C ↦
    (iccParamEquivChart q (block C.1).card).symm
      ⟨fun ν ↦ empiricalProb (reducedDataset T (block C.1) D) ν.1,
        (iccLikelihood_mle_attained hN (reducedDataset T (block C.1) D) (hobs C.1 C.2)).1⟩
  have hgC_mem : ∀ C : parts, (gC C).1 0 = 0 ∧ IsConjugateParam (gC C).1 := fun C ↦
    (mem_iccParamSet_iff _).mp (gC C).2
  let g' : InteractionVec q n → ℂ := fun μ' ↦
    ∑ C : parts, if μ' ∈ completeBlock (block C.1) then
      (gC C).1 (coordRestrict (block C.1) μ') else 0
  have hg'_conj : IsConjugateParam g' := by
    rw [IsConjugateParam_def]
    intro μ'
    dsimp only [g']
    rw [map_sum]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    have hmem_neg : -μ' ∈ completeBlock (block C.1) ↔ μ' ∈ completeBlock (block C.1) := by
      simp only [mem_completeBlock_iff, neg_ne_zero, Pi.neg_apply]
    by_cases hμ : μ' ∈ completeBlock (block C.1)
    · have hμ' : -μ' ∈ completeBlock (block C.1) := hmem_neg.mpr hμ
      simp only [hμ, hμ', ↓reduceIte]
      have hcr : coordRestrict (block C.1) (-μ') = -coordRestrict (block C.1) μ' := by
        ext j; simp [coordRestrict_apply]
      rw [hcr]
      exact (IsConjugateParam_def _).mp (hgC_mem C).2 _
    · have hμ' : -μ' ∉ completeBlock (block C.1) := fun h ↦ hμ (hmem_neg.mp h)
      simp [hμ, hμ']
  let g₀ : InteractionVec q n → ℂ := gtParam T⁻¹ g'
  have hg₀_conj : IsConjugateParam g₀ := hg'_conj.gtParam T⁻¹
  have hgt_g₀ : gtParam T g₀ = g' := by
    dsimp only [g₀]
    rw [← gtParam_mul, inv_mul_cancel, gtParam_one]
  have hsub_eq : ∀ C : parts, subModelParam (block C.1) (gtParam T g₀) = (gC C).1 := fun C ↦ by
    rw [hgt_g₀]
    ext ν
    rw [subModelParam_def]
    dsimp only
    by_cases hν : ν = 0
    · subst hν; simp [(hgC_mem C).1]
    · simp only [hν, ↓reduceIte]
      dsimp only [g']
      rw [Finset.sum_eq_single C]
      · have hmem : coordEmbed (block C.1) ν ∈ completeBlock (block C.1) :=
          (coordEmbed_mem_completeBlock_iff (block C.1) ν).mpr hν
        simp [hmem]
      · intro C' _ hC'ne
        have hnot : coordEmbed (block C.1) ν ∉ completeBlock (block C'.1) := by
          intro hmem'
          rcases (mem_completeBlock_iff (block C'.1) _).mp hmem' with ⟨_, hsupp'⟩
          have hex : ∃ j : Fin (block C.1).card, ν j ≠ 0 := by
            by_contra hall; push Not at hall; exact hν (funext hall)
          rcases hex with ⟨j, hj⟩
          have hj_coord :
              coordEmbed (block C.1) ν ((block C.1).orderEmbOfFin rfl j) ≠ 0 := by
            rw [coordEmbed_apply_orderEmb]; exact hj
          have hin1 : (block C.1).orderEmbOfFin rfl j ∈ block C.1 :=
            (block C.1).orderEmbOfFin_mem rfl j
          have hin2 : (block C.1).orderEmbOfFin rfl j ∈ block C'.1 := hsupp' _ hj_coord
          have hC_ne : C'.1 ≠ C.1 := fun h ↦ hC'ne (Subtype.ext h)
          exact Finset.disjoint_left.mp (hdisj C'.2 C.2 hC_ne) hin2 hin1
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ C) h
  have hlik_att : datasetLikelihood (parts.biUnion id) g₀ D = mleVal := by
    rw [preferredBasis_mcm_likelihood_eq hq hparts hdisj hblock g₀ D]
    congr 1
    refine Finset.prod_congr rfl fun C _ ↦ ?_
    rw [hsub_eq C, datasetLikelihood_def]
    have hprob : ∀ i : Fin N,
        realSpinModelProb (Finset.univ.erase 0) (gC C).1 (reducedDataset T (block C.1) D i) =
          iccProb ((iccParamEquivChart q (block C.1).card (gC C)).1)
            (reducedDataset T (block C.1) D i) := fun i ↦
      realSpinModelProb_eq_iccProb_of_equiv (gC C) _
    simp_rw [hprob]
    have heqv : iccParamEquivChart q (block C.1).card (gC C) =
        ⟨fun ν ↦ empiricalProb (reducedDataset T (block C.1) D) ν.1,
          (iccLikelihood_mle_attained hN (reducedDataset T (block C.1) D) (hobs C.1 C.2)).1⟩ :=
      (iccParamEquivChart q (block C.1).card).apply_symm_apply _
    rw [heqv, ← iccLikelihood_def]
    exact (iccLikelihood_mle_attained hN (reducedDataset T (block C.1) D) (hobs C.1 C.2)).2.2
  have _ : Nonempty {g : InteractionVec q n → ℂ // IsConjugateParam g} :=
    ⟨⟨0, (IsConjugateParam_def _).mpr fun _ ↦ by simp⟩⟩
  have hbnd : BddAbove (Set.range fun g : {g : InteractionVec q n → ℂ // IsConjugateParam g} ↦
      Real.log (datasetLikelihood (parts.biUnion id) g.1 D)) :=
    ⟨Real.log mleVal, by rintro _ ⟨g, rfl⟩; exact hle g⟩
  rw [← hlog_eq]
  exact le_antisymm (ciSup_le hle) (hlik_att ▸ le_ciSup hbnd ⟨g₀, hg₀_conj⟩)

/-- Large-$N$ asymptotic $O(1/N)$ expansion of MCM evidence in any preferred basis, assuming every
reduced ICC state has empirical probability uniformly bounded below by `c > 0`. -/
theorem log_preferredBasisMCMEvidence_isBigO {q n : ℕ} [NeZero q] (hq : 2 ≤ q)
    {parts : Finset (Finset (InteractionVec q n))} (hparts : IsMCMPartition parts)
    {T : GaugeTransform q n} {block : Finset (InteractionVec q n) → Finset (Fin n)}
    (hblock : ∀ C ∈ parts, (block C).card = modelRank C ∧ gtModel T C = completeBlock (block C))
    (D : (N : ℕ) → Fin N → ColorState q n) {c : ℝ} (hc : 0 < c)
    (hobs : ∀ᶠ (N : ℕ) in Filter.atTop, ∀ C ∈ parts, ∀ ν : ColorState q (block C).card,
      c * (N : ℝ) ≤ (datasetStateCount (reducedDataset T (block C) (D N)) ν : ℝ)) :
    (fun N : ℕ ↦ Real.log (mcmEvidence hq (parts.biUnion id) (D N)) -
      (-(N : ℝ) * ((n - modelRank (parts.biUnion id) : ℕ) : ℝ) * Real.log (q : ℝ) -
        (N : ℝ) * ∑ C ∈ parts, datasetEntropy (reducedDataset T (block C) (D N)) -
        (((parts.biUnion id).card : ℝ) / 2) * Real.log ((N : ℝ) / (2 * Real.pi)) -
        mcmComplexity q parts)) =O[Filter.atTop] fun N : ℕ ↦ (N : ℝ)⁻¹ := by
  let K : ℝ := ∑ C ∈ parts,
    ((q : ℝ) ^ modelRank C / (3 * c) + ((q : ℝ) ^ (2 * modelRank C) + 1) / 4)
  refine IsBigO.of_bound K ?_
  filter_upwards [eventually_gt_atTop 0, hobs] with N hN hobsN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hcnt_pos : ∀ C ∈ parts, ∀ ν : ColorState q (block C).card,
      0 < datasetStateCount (reducedDataset T (block C) (D N)) ν := fun C hC ν ↦ by
    have hcN : 0 < (datasetStateCount (reducedDataset T (block C) (D N)) ν : ℝ) :=
      lt_of_lt_of_le (by positivity) (hobsN C hC ν)
    exact_mod_cast hcN
  have hbd := log_mcmEvidence_sub_expansion_le hq hN hparts hblock (D N) hcnt_pos
  have hsum_le : (∑ C ∈ parts,
      ((∑ ν : ColorState q (block C).card,
          1 / (3 * (datasetStateCount (reducedDataset T (block C) (D N)) ν : ℝ))) +
        ((q : ℝ) ^ (2 * modelRank C) + 1) / (4 * (N : ℝ)))) ≤ K * (N : ℝ)⁻¹ := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun C hC ↦ ?_
    have hC_card := (hblock C hC).1
    have hsum_C : (∑ ν : ColorState q (block C).card,
        1 / (3 * (datasetStateCount (reducedDataset T (block C) (D N)) ν : ℝ))) ≤
        ((q : ℝ) ^ modelRank C / (3 * c)) * (N : ℝ)⁻¹ := by
      have hterm : ∀ ν : ColorState q (block C).card,
          1 / (3 * (datasetStateCount (reducedDataset T (block C) (D N)) ν : ℝ)) ≤
            (1 / (3 * c)) * (N : ℝ)⁻¹ := fun ν ↦ by
        have h1 : 3 * (c * (N : ℝ)) ≤
            3 * (datasetStateCount (reducedDataset T (block C) (D N)) ν : ℝ) :=
          mul_le_mul_of_nonneg_left (hobsN C hC ν) (by norm_num)
        have h2 := one_div_le_one_div_of_le (by positivity : 0 < 3 * (c * (N : ℝ))) h1
        calc 1 / (3 * (datasetStateCount (reducedDataset T (block C) (D N)) ν : ℝ))
            ≤ 1 / (3 * (c * (N : ℝ))) := h2
          _ = (1 / (3 * c)) * (N : ℝ)⁻¹ := by field_simp [hc.ne', hN_pos.ne']
      calc (∑ ν : ColorState q (block C).card,
            1 / (3 * (datasetStateCount (reducedDataset T (block C) (D N)) ν : ℝ)))
          ≤ ∑ _ : ColorState q (block C).card, (1 / (3 * c)) * (N : ℝ)⁻¹ :=
            Finset.sum_le_sum fun ν _ ↦ hterm ν
        _ = ((q : ℝ) ^ modelRank C / (3 * c)) * (N : ℝ)⁻¹ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_colorState_real, hC_card]
            ring
    have hN_rew : ((q : ℝ) ^ (2 * modelRank C) + 1) / (4 * (N : ℝ)) =
        (((q : ℝ) ^ (2 * modelRank C) + 1) / 4) * (N : ℝ)⁻¹ := by
      field_simp [hN_pos.ne']
    linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hN_pos.le)]
  exact hbd.trans hsum_le

/-- Large-$N$ asymptotic $O(1/N)$ expansion of MCM log-evidence when every full spin state
$\boldsymbol{\alpha} \in (\mathbb{Z}/q\mathbb{Z})^n$ has empirical frequency uniformly bounded below
by `c > 0`, matching `SM:eq:CM:LogEvidence:expansion` and `eq:MDL`. -/
theorem log_mcmEvidence_isBigO {q n : ℕ} [NeZero q] (hq : 2 ≤ q)
    {parts : Finset (Finset (InteractionVec q n))} (hparts : IsMCMPartition parts)
    {T : GaugeTransform q n} {block : Finset (InteractionVec q n) → Finset (Fin n)}
    (hblock : ∀ C ∈ parts, (block C).card = modelRank C ∧ gtModel T C = completeBlock (block C))
    (D : (N : ℕ) → Fin N → ColorState q n) {c : ℝ} (hc : 0 < c)
    (hobs : ∀ᶠ (N : ℕ) in Filter.atTop,
      ∀ α : ColorState q n, c * (N : ℝ) ≤ (datasetStateCount (D N) α : ℝ)) :
    (fun N : ℕ ↦ Real.log (mcmEvidence hq (parts.biUnion id) (D N)) -
      (-(N : ℝ) * ((n - modelRank (parts.biUnion id) : ℕ) : ℝ) * Real.log (q : ℝ) -
        (N : ℝ) * ∑ C ∈ parts, datasetEntropy (reducedDataset T (block C) (D N)) -
        (((parts.biUnion id).card : ℝ) / 2) * Real.log ((N : ℝ) / (2 * Real.pi)) -
        mcmComplexity q parts)) =O[Filter.atTop] fun N : ℕ ↦ (N : ℝ)⁻¹ := by
  refine log_preferredBasisMCMEvidence_isBigO hq hparts hblock D hc ?_
  filter_upwards [hobs] with N hobsN C _ ν
  exact le_datasetStateCount_reducedDataset T (block C) (D N) hobsN ν

/-- Basis-free MDL asymptotic expansion of `Real.log (mcmEvidence hq M (D N))` (Appendix D.10 &
Section 1 Eq. `eq:MDL`):
$\log P(\boldsymbol{D}_N \mid \mathcal{M}) = \max_{\boldsymbol{g}} \log P(\boldsymbol{D}_N \mid
\boldsymbol{g}, \mathcal{M}) - \frac{|\mathcal{M}|}{2}\log\bigl(\frac{N}{2\pi}\bigr) -
c_{\mathcal{M}} + O(1/N)$. -/
theorem log_mcmEvidence_eq_maxLogLikelihood_isBigO {q n : ℕ} [NeZero q] (hq : 2 ≤ q)
    {M : Finset (InteractionVec q n)} {parts : Finset (Finset (InteractionVec q n))}
    (hparts : IsMCMPartition parts) (hunion : parts.biUnion id = M)
    (D : (N : ℕ) → Fin N → ColorState q n) {c : ℝ} (hc : 0 < c)
    (hobs : ∀ᶠ (N : ℕ) in Filter.atTop,
      ∀ α : ColorState q n, c * (N : ℝ) ≤ (datasetStateCount (D N) α : ℝ)) :
    (fun N : ℕ ↦ Real.log (mcmEvidence hq M (D N)) -
      ((⨆ g : {g : InteractionVec q n → ℂ // IsConjugateParam g},
          Real.log (datasetLikelihood M g.1 (D N))) -
        ((M.card : ℝ) / 2) * Real.log ((N : ℝ) / (2 * Real.pi)) -
        mcmComplexity q parts)) =O[Filter.atTop] fun N : ℕ ↦ (N : ℝ)⁻¹ := by
  subst hunion
  rcases exists_preferredBasis_of_isMCMPartition hq hparts with ⟨T, hpref⟩
  rcases (IsPreferredBasis_def T parts).mp hpref with ⟨block, _, hblock⟩
  have hbigO := log_mcmEvidence_isBigO hq hparts hblock D hc hobs
  obtain ⟨C₀, hC₀⟩ := hbigO.bound
  refine IsBigO.of_bound C₀ ?_
  filter_upwards [eventually_gt_atTop 0, hobs, hC₀] with N hN hobsN hbd
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hobs_red : ∀ C ∈ parts, ∀ ν : ColorState q (block C).card,
      0 < datasetStateCount (reducedDataset T (block C) (D N)) ν := fun C _ ν ↦ by
    have hcN := le_datasetStateCount_reducedDataset T (block C) (D N) hobsN ν
    have : 0 < (datasetStateCount (reducedDataset T (block C) (D N)) ν : ℝ) :=
      lt_of_lt_of_le (by positivity) hcN
    exact_mod_cast this
  rw [mcm_maxLogLikelihood_eq hq hN hparts hblock (D N) hobs_red]
  exact hbd

/-- Positive Rissanen description length (negative log-evidence, matching Section 5.4
`dataMCMComplexity`) has asymptotic expansion
$-\log P(\boldsymbol{D}_N \mid \mathcal{M}) = -\max_{\boldsymbol{g}} \log P(\boldsymbol{D}_N \mid
\boldsymbol{g}, \mathcal{M}) + \frac{|\mathcal{M}|}{2}\log\bigl(\frac{N}{2\pi}\bigr) +
c_{\mathcal{M}} + O(1/N)$, which is the negation of the expression printed in `0_intro.tex:260`
(`eq:MDL`). -/
theorem neg_log_mcmEvidence_eq_maxLogLikelihood_isBigO {q n : ℕ} [NeZero q] (hq : 2 ≤ q)
    {M : Finset (InteractionVec q n)} {parts : Finset (Finset (InteractionVec q n))}
    (hparts : IsMCMPartition parts) (hunion : parts.biUnion id = M)
    (D : (N : ℕ) → Fin N → ColorState q n) {c : ℝ} (hc : 0 < c)
    (hobs : ∀ᶠ (N : ℕ) in Filter.atTop,
      ∀ α : ColorState q n, c * (N : ℝ) ≤ (datasetStateCount (D N) α : ℝ)) :
    (fun N : ℕ ↦ -Real.log (mcmEvidence hq M (D N)) -
      (-(⨆ g : {g : InteractionVec q n → ℂ // IsConjugateParam g},
          Real.log (datasetLikelihood M g.1 (D N))) +
        ((M.card : ℝ) / 2) * Real.log ((N : ℝ) / (2 * Real.pi)) +
        mcmComplexity q parts)) =O[Filter.atTop] fun N : ℕ ↦ (N : ℝ)⁻¹ := by
  have h := log_mcmEvidence_eq_maxLogLikelihood_isBigO hq hparts hunion D hc hobs
  obtain ⟨C₀, hC₀⟩ := h.bound
  refine IsBigO.of_bound C₀ ?_
  filter_upwards [hC₀] with N hbd
  have hneg : -Real.log (mcmEvidence hq M (D N)) -
      (-(⨆ g : {g : InteractionVec q n → ℂ // IsConjugateParam g},
          Real.log (datasetLikelihood M g.1 (D N))) +
        ((M.card : ℝ) / 2) * Real.log ((N : ℝ) / (2 * Real.pi)) +
        mcmComplexity q parts) =
      -(Real.log (mcmEvidence hq M (D N)) -
        ((⨆ g : {g : InteractionVec q n → ℂ // IsConjugateParam g},
            Real.log (datasetLikelihood M g.1 (D N))) -
          ((M.card : ℝ) / 2) * Real.log ((N : ℝ) / (2 * Real.pi)) -
          mcmComplexity q parts)) := by
    ring
  rwa [hneg, norm_neg]

/-- Sign check for `0_intro.tex:260` (`eq:MDL`): for $q = 2, r = 1$, $c_{\mathrm{icc}}(2, 1) =
\log \pi > 0$, so for any $N \ge 9$ and any dataset `D : Fin N → ColorState 2 1`, the positive
description length $-\log P(\boldsymbol{D} \mid \mathcal{M}_{\mathrm{icc}})$ is nonnegative,
whereas the printed RHS of `eq:MDL` is strictly negative. -/
theorem iccComplexity_two_one_eq_log_pi {N : ℕ} (hN : 9 ≤ N) (D : Fin N → ColorState 2 1) :
    iccComplexity 2 1 = Real.log Real.pi ∧
      0 ≤ -Real.log (iccEvidence D) ∧
      -(N : ℝ) * datasetEntropy D -
        (((2 : ℝ) ^ 1 - 1) / 2) * Real.log ((N : ℝ) / (2 * Real.pi)) -
        iccComplexity 2 1 < 0 := by
  have hc : iccComplexity 2 1 = Real.log Real.pi := by
    rw [iccComplexity_q_two (le_refl 1)]
    simp
  have hlog_ev : 0 ≤ -Real.log (iccEvidence D) :=
    neg_nonneg.mpr (Real.log_nonpos (iccEvidence_pos D).le (iccEvidence_le_one D))
  have hent_nn : 0 ≤ datasetEntropy D := by
    rw [datasetEntropy_def, neg_nonneg]
    refine Finset.sum_nonpos fun ν _ ↦ ?_
    have hp0 : 0 ≤ empiricalProb D ν := empiricalProb_nonneg D ν
    have hp1 : empiricalProb D ν ≤ 1 := by
      rw [empiricalProb_def, div_le_one (Nat.cast_pos.mpr (by omega))]
      have hsum : datasetStateCount D ν ≤ ∑ μ : ColorState 2 1, datasetStateCount D μ :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ν)
      rw [sum_datasetStateCount D] at hsum
      exact_mod_cast hsum
    exact mul_nonpos_of_nonneg_of_nonpos hp0 (Real.log_nonpos hp0 hp1)
  have hpi1 : 1 < Real.pi := by linarith [Real.two_le_pi]
  have hlog_pi : 0 < Real.log Real.pi := Real.log_pos hpi1
  have hN_ge : 2 * Real.pi < (N : ℝ) := by
    have hN9 : (9 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith [Real.pi_le_four]
  have hlog_N : 0 < Real.log ((N : ℝ) / (2 * Real.pi)) :=
    Real.log_pos ((one_lt_div (by positivity : 0 < 2 * Real.pi)).mpr hN_ge)
  refine ⟨hc, hlog_ev, ?_⟩
  rw [hc]
  have h1 : 0 ≤ (N : ℝ) * datasetEntropy D := mul_nonneg (by positivity) hent_nn
  have h2 : 0 < (((2 : ℝ) ^ 1 - 1) / 2) * Real.log ((N : ℝ) / (2 * Real.pi)) := by
    norm_num
    exact hlog_N
  linarith

end Papers.arxiv_2606_03429
