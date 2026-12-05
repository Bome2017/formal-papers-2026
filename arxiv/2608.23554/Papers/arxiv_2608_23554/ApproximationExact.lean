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

public import Papers.arxiv_2608_23554.ErrorDecomp

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Exact Approximation Error Representation (Proposition 7)

This module formalizes the exact pointwise and integrated approximation error representations
(Proposition 7), the $t = \ell$ score entropy loss specialization, and
the positivity and leave-one-out jump-law bridge lemmas from Appendix C.5
(`appendix/proofs_main.tex`, lines 329–339 and 360–437) of `arXiv:2608.23554v1`, proved under
standard Lean axioms:

1. **Exact pointwise rate and score entropy identities**:
   `approxErrRate_eq_sum_kl_add_inflow`, `scoreEntropyLoss_eq_sum_kl_add_inflow`,
   `scoreEntropyLoss_uniform_eq`, and `scoreEntropyLoss_remask_eq`.
2. **Positivity and two-time leave-one-out conditional law bridges**:
   `forwardMarginal_uniform_pos`, `remaskNu_pos_of_lt_one_exact`,
   `remaskTransition_token_pos_of_lt_one`, `remaskNu_nonneg_of_pos_exact`,
   `remaskTransition_nonneg_of_pos`, `forwardMarginal_remaskLiftDist_pos`,
   `twoTimeLooJoint_uniform_pos`, `twoTimeLooJoint_remask_pos`, `twoTimeLooCondProb_eq_sum_one`,
   `twoTimeLooCondProb_one_eq_looCondProb'`, `twoTimeLooCondProb_uniform_eq`,
   `twoTimeLooCondProb_remask_init_props`, and `twoTimeLooCondProb_remask_eq`.
3. **Integrated Proposition 7**:
   `lem_approx_exact`, `lem_approx_exact_uniform`, `lem_approx_exact_remask`, and
   `lem_approx_exact_remask_token`.

## Main declarations

- `Papers.arxiv_2608_23554.approxErrRate_eq_sum_kl_add_inflow`,
  `Papers.arxiv_2608_23554.scoreEntropyLoss_eq_sum_kl_add_inflow`,
  `Papers.arxiv_2608_23554.scoreEntropyLoss_uniform_eq`,
  `Papers.arxiv_2608_23554.scoreEntropyLoss_remask_eq`.
- `Papers.arxiv_2608_23554.forwardMarginal_uniform_pos`,
  `Papers.arxiv_2608_23554.remaskNu_pos_of_lt_one_exact`,
  `Papers.arxiv_2608_23554.remaskTransition_token_pos_of_lt_one`,
  `Papers.arxiv_2608_23554.remaskNu_nonneg_of_pos_exact`,
  `Papers.arxiv_2608_23554.remaskTransition_nonneg_of_pos`,
  `Papers.arxiv_2608_23554.forwardMarginal_remaskLiftDist_pos`,
  `Papers.arxiv_2608_23554.twoTimeLooJoint_uniform_pos`,
  `Papers.arxiv_2608_23554.twoTimeLooJoint_remask_pos`,
  `Papers.arxiv_2608_23554.twoTimeLooCondProb_eq_sum_one`,
  `Papers.arxiv_2608_23554.twoTimeLooCondProb_one_eq_looCondProb'`,
  `Papers.arxiv_2608_23554.twoTimeLooCondProb_uniform_eq`,
  `Papers.arxiv_2608_23554.twoTimeLooCondProb_remask_init_props`,
  `Papers.arxiv_2608_23554.twoTimeLooCondProb_remask_eq`.
- `Papers.arxiv_2608_23554.lem_approx_exact`,
  `Papers.arxiv_2608_23554.lem_approx_exact_uniform`,
  `Papers.arxiv_2608_23554.lem_approx_exact_remask`,
  `Papers.arxiv_2608_23554.lem_approx_exact_remask_token`.

## Source correspondence

- `appendix/proofs_main.tex`:
  - `\label{lem:approx-exact}` (lines 329–339, proved in lines 360–437):
    `approxErrRate_eq_sum_kl_add_inflow`, `lem_approx_exact`, `lem_approx_exact_uniform`,
    `lem_approx_exact_remask`, `lem_approx_exact_remask_token`,
    `scoreEntropyLoss_eq_sum_kl_add_inflow`, `scoreEntropyLoss_uniform_eq`,
    `scoreEntropyLoss_remask_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset InformationTheory MeasureTheory Real
open scoped BigOperators Matrix

namespace Papers.arxiv_2608_23554

/-! ### 1. Exact Pointwise Rate and Score Entropy Identities -/

section PointwiseApproxExact

variable {α V : Type*} {d : ℕ}

private lemma sum_qtok_bregmanIS_score_eq [Fintype V]
    (qtok : Matrix V V ℝ) (u v inflow : V → ℝ)
    (hq_row : ∀ b : V, ∑ a : V, qtok b a = 1)
    (hu_pos : ∀ b : V, 0 < u b)
    (hv_pos : ∀ b : V, 0 < v b)
    (hinflow_u : ∀ a : V, ∑ b : V, qtok b a * u b = inflow a)
    (hinflow_v : ∀ a : V, ∑ b : V, qtok b a * v b = inflow a) :
    (∑ a : V, ∑ b : V, qtok b a * u b * bregmanIS (v b / v a) (u b / u a)) =
      discreteKLDiv u v + ∑ b : V, inflow b * bregmanIS (u b) (v b) := by
  have hpt : ∀ a b : V,
      qtok b a * u b * bregmanIS (v b / v a) (u b / u a) =
        qtok b a * v b * (u a / v a) - qtok b a * u b +
          qtok b a * (u b * Real.log (u b / v b)) -
          qtok b a * u b * Real.log (u a / v a) := fun a b ↦ by
    have hua := (hu_pos a).ne'
    have hub := (hu_pos b).ne'
    have hva := (hv_pos a).ne'
    have hvb := (hv_pos b).ne'
    have hratio : (v b / v a) / (u b / u a) = (u a / v a) / (u b / v b) := by
      field_simp [hua, hub, hva, hvb]
    rw [bregmanIS_def, hratio,
      Real.log_div (div_pos (hu_pos a) (hv_pos a)).ne' (div_pos (hu_pos b) (hv_pos b)).ne']
    field_simp [hua, hub, hva, hvb]
    ring
  simp_rw [hpt, sum_sub_distrib, sum_add_distrib, sum_sub_distrib]
  have hI1 : (∑ a : V, ∑ b : V, qtok b a * v b * (u a / v a)) =
      ∑ a : V, inflow a * (u a / v a) := by
    refine sum_congr rfl fun a _ ↦ ?_
    rw [← sum_mul, hinflow_v a]
  have hI2 : (∑ a : V, ∑ b : V, qtok b a * u b) = ∑ a : V, inflow a :=
    sum_congr rfl fun a _ ↦ hinflow_u a
  have hI3 : (∑ a : V, ∑ b : V, qtok b a * (u b * Real.log (u b / v b))) =
      discreteKLDiv u v := by
    rw [sum_comm, discreteKLDiv_eq_sum]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [← sum_mul, hq_row b, one_mul]
  have hI4 : (∑ a : V, ∑ b : V, qtok b a * u b * Real.log (u a / v a)) =
      ∑ a : V, inflow a * Real.log (u a / v a) := by
    refine sum_congr rfl fun a _ ↦ ?_
    rw [← sum_mul, hinflow_u a]
  rw [hI1, hI2, hI3, hI4]
  have hinflow_breg :
      (∑ b : V, inflow b * bregmanIS (u b) (v b)) =
        (∑ a : V, inflow a * (u a / v a)) - (∑ a : V, inflow a) -
          ∑ a : V, inflow a * Real.log (u a / v a) := by
    simp_rw [bregmanIS_def]
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun a _ ↦ by ring
  linarith

/-- **Pointwise Proposition 7 (`\label{lem:approx-exact}`, `appendix/proofs_main.tex`,
lines 360–437)**:
exact decomposition of the instantaneous approximation error rate `approxErrRate` into the
expected leave-one-out KL divergence plus the probability-inflow-weighted Itakura–Saito Bregman
divergence between $\Pr(X_t^i = \cdot \mid X_\ell^{-i})$ and
$\widehat{\Pr}(X_t^i = \cdot \mid X_\ell^{-i})$. -/
theorem approxErrRate_eq_sum_kl_add_inflow [Fintype V] [DecidableEq V]
    (qtok : Matrix V V ℝ) (q0 : (Fin d → V) → ℝ)
    (Pt PΔ : Fin d → Matrix V V ℝ)
    (pHat_t : (i : Fin d) → ({j : Fin d // j ≠ i} → V) → V → ℝ)
    (inflow : V → ℝ)
    (hq_row : ∀ b : V, ∑ a : V, qtok b a = 1)
    (hPt_stoch : ∀ i a, ∑ b : V, Pt i a b = 1)
    (hPΔ_stoch : ∀ i a, ∑ b : V, PΔ i a b = 1)
    (hjoint_pos : ∀ (i : Fin d) (xMinus : {j : Fin d // j ≠ i} → V) (b : V),
      0 < twoTimeLooJoint q0 Pt PΔ i xMinus b)
    (hpHat_pos : ∀ i xMinus b, 0 < pHat_t i xMinus b)
    (hinflow_true : ∀ i xMinus b,
      ∑ a : V, qtok a b * twoTimeLooCondProb q0 Pt PΔ i xMinus a = inflow b)
    (hinflow_hat : ∀ i xMinus b,
      ∑ a : V, qtok a b * pHat_t i xMinus a = inflow b) :
    let qJoint := twoTimeJoint (forwardMarginal q0 Pt) PΔ
    let sTilde := fun xEll ↦ fun y x ↦ bayesOptScore q0 Pt PΔ xEll y x
    let sHat := fun xEll ↦ estScore (fun i _ ↦ pHat_t i (eraseCoord xEll i))
    approxErrRate qtok qJoint sTilde sHat =
      ∑ i : Fin d, ∑ xMinus : {j : Fin d // j ≠ i} → V,
        looMarginal (forwardMarginal q0 (fun j ↦ Pt j * PΔ j)) i xMinus *
          (discreteKLDiv (twoTimeLooCondProb q0 Pt PΔ i xMinus) (pHat_t i xMinus) +
            ∑ b : V, inflow b *
              bregmanIS (twoTimeLooCondProb q0 Pt PΔ i xMinus b) (pHat_t i xMinus b)) := by
  intro qJoint sTilde sHat
  erw [approxErrRate_def]
  simp_rw [mul_sum]
  rw [sum_comm]
  conv_lhs =>
    arg 2; ext xEll
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_equivCoordSplit i]
  refine sum_congr rfl fun xMinus _ ↦ ?_
  by_cases hV : Nonempty V
  · have hmarg_pos : 0 < looMarginal (forwardMarginal q0 (fun j ↦ Pt j * PΔ j)) i xMinus := by
      rw [← sum_twoTimeLooJoint q0 i (hPt_stoch i) (hPΔ_stoch i) xMinus]
      exact sum_pos (fun b _ ↦ hjoint_pos i xMinus b) Finset.univ_nonempty
    have hpTrue_pos : ∀ b : V, 0 < twoTimeLooCondProb q0 Pt PΔ i xMinus b := fun b ↦ by
      rw [twoTimeLooCondProb_eq_div_looMarginal q0 i (hPt_stoch i) (hPΔ_stoch i) xMinus b]
      exact div_pos (hjoint_pos i xMinus b) hmarg_pos
    have hc_sum : ∀ c : V,
        (∑ x : Fin d → V, ∑ b : V,
          qJoint x (insertCoord i xMinus c) *
            (qtok b (x i) *
              sTilde (insertCoord i xMinus c) (updateCoord x i b) x *
              bregmanIS (sHat (insertCoord i xMinus c) (updateCoord x i b) x)
                (sTilde (insertCoord i xMinus c) (updateCoord x i b) x))) =
        ∑ xtMinus : {j : Fin d // j ≠ i} → V, ∑ a : V,
          PΔ i a c *
            (forwardMarginal q0 Pt (insertCoord i xtMinus a) *
              ∏ j : {j : Fin d // j ≠ i}, PΔ j.1 (xtMinus j) (xMinus j)) *
            ∑ b : V,
              qtok b a *
                (twoTimeLooCondProb q0 Pt PΔ i xMinus b /
                  twoTimeLooCondProb q0 Pt PΔ i xMinus a) *
                bregmanIS (pHat_t i xMinus b / pHat_t i xMinus a)
                  (twoTimeLooCondProb q0 Pt PΔ i xMinus b /
                    twoTimeLooCondProb q0 Pt PΔ i xMinus a) := fun c ↦ by
      rw [sum_equivCoordSplit i]
      refine sum_congr rfl fun xtMinus _ ↦ sum_congr rfl fun a _ ↦ ?_
      rw [← mul_sum]
      have hqJ : qJoint (insertCoord i xtMinus a) (insertCoord i xMinus c) =
          PΔ i a c *
            (forwardMarginal q0 Pt (insertCoord i xtMinus a) *
              ∏ j : {j : Fin d // j ≠ i}, PΔ j.1 (xtMinus j) (xMinus j)) := by
        dsimp only [qJoint]
        rw [twoTimeJoint_def, productTransition_insertCoord]
        ring
      rw [hqJ]
      congr 1
      refine sum_congr rfl fun b _ ↦ ?_
      have hxi : insertCoord i xtMinus a i = a := insertCoord_same i xtMinus a
      have herase_c : eraseCoord (insertCoord i xMinus c) i = xMinus :=
        eraseCoord_insertCoord i xMinus c
      have hsT : sTilde (insertCoord i xMinus c)
          (updateCoord (insertCoord i xtMinus a) i b) (insertCoord i xtMinus a) =
          twoTimeLooCondProb q0 Pt PΔ i xMinus b /
            twoTimeLooCondProb q0 Pt PΔ i xMinus a := by
        dsimp only [sTilde]
        rw [bayesOptScore_updateCoord q0 Pt PΔ _ _ i b
          (by rw [herase_c, hxi]; exact (hpTrue_pos a).ne'),
          bayesOptCoordScore_def, herase_c, hxi]
      have hsH : sHat (insertCoord i xMinus c)
          (updateCoord (insertCoord i xtMinus a) i b) (insertCoord i xtMinus a) =
          pHat_t i xMinus b / pHat_t i xMinus a := by
        dsimp only [sHat]
        by_cases hba : b = a
        · subst hba
          rw [updateCoord_insertCoord, estScore_self,
            div_self (hpHat_pos i xMinus b).ne']
        · have hba' : b ≠ insertCoord i xtMinus a i := by rwa [hxi]
          rw [estScore_updateCoord _ _ i hba', herase_c, hxi]
      rw [hsT, hsH, hxi]
    simp_rw [hc_sum]
    rw [sum_comm]
    conv_lhs =>
      arg 2; ext xtMinus
      rw [sum_comm]
    rw [sum_comm]
    have hcollapse :
        (∑ a : V, ∑ xtMinus : {j : Fin d // j ≠ i} → V, ∑ c : V,
          PΔ i a c *
            (forwardMarginal q0 Pt (insertCoord i xtMinus a) *
              ∏ j : {j : Fin d // j ≠ i}, PΔ j.1 (xtMinus j) (xMinus j)) *
            ∑ b : V,
              qtok b a *
                (twoTimeLooCondProb q0 Pt PΔ i xMinus b /
                  twoTimeLooCondProb q0 Pt PΔ i xMinus a) *
                bregmanIS (pHat_t i xMinus b / pHat_t i xMinus a)
                  (twoTimeLooCondProb q0 Pt PΔ i xMinus b /
                    twoTimeLooCondProb q0 Pt PΔ i xMinus a)) =
        looMarginal (forwardMarginal q0 (fun j ↦ Pt j * PΔ j)) i xMinus *
          ∑ a : V, ∑ b : V,
            qtok b a * twoTimeLooCondProb q0 Pt PΔ i xMinus b *
              bregmanIS (pHat_t i xMinus b / pHat_t i xMinus a)
                (twoTimeLooCondProb q0 Pt PΔ i xMinus b /
                  twoTimeLooCondProb q0 Pt PΔ i xMinus a) := by
      rw [mul_sum]
      refine sum_congr rfl fun a _ ↦ ?_
      have hsum_c : ∀ xtMinus : {j : Fin d // j ≠ i} → V,
          (∑ c : V,
            PΔ i a c *
              (forwardMarginal q0 Pt (insertCoord i xtMinus a) *
                ∏ j : {j : Fin d // j ≠ i}, PΔ j.1 (xtMinus j) (xMinus j)) *
              ∑ b : V,
                qtok b a *
                  (twoTimeLooCondProb q0 Pt PΔ i xMinus b /
                    twoTimeLooCondProb q0 Pt PΔ i xMinus a) *
                  bregmanIS (pHat_t i xMinus b / pHat_t i xMinus a)
                    (twoTimeLooCondProb q0 Pt PΔ i xMinus b /
                      twoTimeLooCondProb q0 Pt PΔ i xMinus a)) =
          (forwardMarginal q0 Pt (insertCoord i xtMinus a) *
            ∏ j : {j : Fin d // j ≠ i}, PΔ j.1 (xtMinus j) (xMinus j)) *
            ∑ b : V,
              qtok b a *
                (twoTimeLooCondProb q0 Pt PΔ i xMinus b /
                  twoTimeLooCondProb q0 Pt PΔ i xMinus a) *
                bregmanIS (pHat_t i xMinus b / pHat_t i xMinus a)
                  (twoTimeLooCondProb q0 Pt PΔ i xMinus b /
                    twoTimeLooCondProb q0 Pt PΔ i xMinus a) := fun xtMinus ↦ by
        simp_rw [mul_assoc (PΔ i a _), ← sum_mul, hPΔ_stoch i a, one_mul]
      simp_rw [hsum_c, ← sum_mul, sum_forwardMarginal_mul_looTransition]
      have hj_eq : twoTimeLooJoint q0 Pt PΔ i xMinus a =
          looMarginal (forwardMarginal q0 (fun j ↦ Pt j * PΔ j)) i xMinus *
            twoTimeLooCondProb q0 Pt PΔ i xMinus a := by
        rw [twoTimeLooCondProb_eq_div_looMarginal q0 i (hPt_stoch i) (hPΔ_stoch i) xMinus a,
          mul_div_cancel₀ _ hmarg_pos.ne']
      rw [hj_eq, mul_sum, mul_sum]
      refine sum_congr rfl fun b _ ↦ ?_
      have hpa := (hpTrue_pos a).ne'
      calc looMarginal (forwardMarginal q0 (fun j ↦ Pt j * PΔ j)) i xMinus *
            twoTimeLooCondProb q0 Pt PΔ i xMinus a *
            (qtok b a *
              (twoTimeLooCondProb q0 Pt PΔ i xMinus b /
                twoTimeLooCondProb q0 Pt PΔ i xMinus a) *
              bregmanIS (pHat_t i xMinus b / pHat_t i xMinus a)
                (twoTimeLooCondProb q0 Pt PΔ i xMinus b /
                  twoTimeLooCondProb q0 Pt PΔ i xMinus a))
          = looMarginal (forwardMarginal q0 (fun j ↦ Pt j * PΔ j)) i xMinus *
              (qtok b a *
                (twoTimeLooCondProb q0 Pt PΔ i xMinus a *
                  (twoTimeLooCondProb q0 Pt PΔ i xMinus b /
                    twoTimeLooCondProb q0 Pt PΔ i xMinus a)) *
                bregmanIS (pHat_t i xMinus b / pHat_t i xMinus a)
                  (twoTimeLooCondProb q0 Pt PΔ i xMinus b /
                    twoTimeLooCondProb q0 Pt PΔ i xMinus a)) := by ring
        _ = looMarginal (forwardMarginal q0 (fun j ↦ Pt j * PΔ j)) i xMinus *
              (qtok b a * twoTimeLooCondProb q0 Pt PΔ i xMinus b *
                bregmanIS (pHat_t i xMinus b / pHat_t i xMinus a)
                  (twoTimeLooCondProb q0 Pt PΔ i xMinus b /
                    twoTimeLooCondProb q0 Pt PΔ i xMinus a)) := by
            rw [mul_div_cancel₀ _ hpa]
    rw [hcollapse]
    congr 1
    exact sum_qtok_bregmanIS_score_eq qtok
      (twoTimeLooCondProb q0 Pt PΔ i xMinus) (pHat_t i xMinus) inflow
      hq_row hpTrue_pos (hpHat_pos i xMinus) (hinflow_true i xMinus) (hinflow_hat i xMinus)
  · have : IsEmpty V := not_nonempty_iff.mp hV
    rw [discreteKLDiv_eq_sum]
    simp

/-- **Score entropy loss specialization at $t = \ell$ (`appendix/proofs_main.tex`,
lines 360–437 and 480–495)**:
for any strictly positive distribution $q$ on $\mathcal{V}^d$ and leave-one-out probability
estimator $\widehat{p}_\ell$, the score entropy loss
`scoreEntropyLoss (productRateMatrix d qtok) q (estScore pHat_ℓ) (concreteScore q)` equals the
expected leave-one-out KL divergence plus the inflow-weighted Itakura–Saito divergence. -/
theorem scoreEntropyLoss_eq_sum_kl_add_inflow [Fintype V] [DecidableEq V]
    (qtok : Matrix V V ℝ) (q : (Fin d → V) → ℝ)
    (pHat_ℓ : (i : Fin d) → ({j : Fin d // j ≠ i} → V) → V → ℝ)
    (inflow : V → ℝ)
    (hq_row : ∀ b : V, ∑ a : V, qtok b a = 1)
    (hq_pos : ∀ x : Fin d → V, 0 < q x)
    (hpHat_pos : ∀ i xMinus b, 0 < pHat_ℓ i xMinus b)
    (hinflow_true : ∀ i xMinus b,
      ∑ a : V, qtok a b * looCondProb q i xMinus a = inflow b)
    (hinflow_hat : ∀ i xMinus b,
      ∑ a : V, qtok a b * pHat_ℓ i xMinus a = inflow b) :
    scoreEntropyLoss (productRateMatrix d qtok) q (estScore pHat_ℓ) (concreteScore q) =
      ∑ i : Fin d, ∑ xMinus : {j : Fin d // j ≠ i} → V,
        looMarginal q i xMinus *
          (discreteKLDiv (looCondProb q i xMinus) (pHat_ℓ i xMinus) +
            ∑ b : V, inflow b *
              bregmanIS (looCondProb q i xMinus b) (pHat_ℓ i xMinus b)) := by
  rw [scoreEntropyLoss_def]
  have hinner : ∀ x : Fin d → V,
      (∑ y ∈ univ.erase x,
        productRateMatrix d qtok y x * concreteScore q y x *
          bregmanIS (estScore pHat_ℓ y x) (concreteScore q y x)) =
      ∑ i : Fin d, ∑ b : V,
        qtok b (x i) * concreteScore q (updateCoord x i b) x *
          bregmanIS (estScore pHat_ℓ (updateCoord x i b) x)
            (concreteScore q (updateCoord x i b) x) := fun x ↦ by
    have hmul := sum_ne_productRateMatrix_incoming_mul qtok x
      (fun y ↦ concreteScore q y x * bregmanIS (estScore pHat_ℓ y x) (concreteScore q y x))
    simp_rw [← mul_assoc] at hmul
    rw [hmul]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← add_sum_erase univ _ (mem_univ (x i)), updateCoord_self, estScore_self,
      concreteScore_self (hq_pos x).ne', bregmanIS_self one_ne_zero, mul_zero, zero_add]
  simp_rw [hinner, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_equivCoordSplit i]
  refine sum_congr rfl fun xMinus _ ↦ ?_
  by_cases hV : Nonempty V
  · have hmarg_pos : 0 < looMarginal q i xMinus := by
      rw [looMarginal_def]
      exact sum_pos (fun c _ ↦ hq_pos (insertCoord i xMinus c)) Finset.univ_nonempty
    have hpTrue_pos : ∀ b : V, 0 < looCondProb q i xMinus b := fun b ↦ by
      rw [looCondProb_def]
      exact div_pos (hq_pos (insertCoord i xMinus b)) hmarg_pos
    have ha_eq : ∀ a : V,
        (∑ b : V,
          q (insertCoord i xMinus a) *
            (qtok b (insertCoord i xMinus a i) *
              concreteScore q (updateCoord (insertCoord i xMinus a) i b)
                (insertCoord i xMinus a) *
              bregmanIS
                (estScore pHat_ℓ (updateCoord (insertCoord i xMinus a) i b)
                  (insertCoord i xMinus a))
                (concreteScore q (updateCoord (insertCoord i xMinus a) i b)
                  (insertCoord i xMinus a)))) =
        looMarginal q i xMinus *
          ∑ b : V,
            qtok b a * looCondProb q i xMinus b *
              bregmanIS (pHat_ℓ i xMinus b / pHat_ℓ i xMinus a)
                (looCondProb q i xMinus b / looCondProb q i xMinus a) := fun a ↦ by
      rw [mul_sum]
      refine sum_congr rfl fun b _ ↦ ?_
      have hxi : insertCoord i xMinus a i = a := insertCoord_same i xMinus a
      have herase : eraseCoord (insertCoord i xMinus a) i = xMinus :=
        eraseCoord_insertCoord i xMinus a
      have hsT : concreteScore q (updateCoord (insertCoord i xMinus a) i b)
          (insertCoord i xMinus a) =
          looCondProb q i xMinus b / looCondProb q i xMinus a := by
        rw [concreteScore_updateCoord_eq_div_looCondProb _ i b
          (by rw [herase]; exact hmarg_pos.ne'), herase, hxi]
      have hsH : estScore pHat_ℓ (updateCoord (insertCoord i xMinus a) i b)
          (insertCoord i xMinus a) =
          pHat_ℓ i xMinus b / pHat_ℓ i xMinus a := by
        by_cases hba : b = a
        · subst hba
          rw [updateCoord_insertCoord, estScore_self,
            div_self (hpHat_pos i xMinus b).ne']
        · have hba' : b ≠ insertCoord i xMinus a i := by rwa [hxi]
          rw [estScore_updateCoord _ _ i hba', herase, hxi]
      have hq_mul : q (insertCoord i xMinus a) =
          looMarginal q i xMinus * looCondProb q i xMinus a := by
        rw [looCondProb_def, mul_div_cancel₀ _ hmarg_pos.ne']
      rw [hsT, hsH, hxi, hq_mul]
      have hpa := (hpTrue_pos a).ne'
      calc looMarginal q i xMinus * looCondProb q i xMinus a *
            (qtok b a * (looCondProb q i xMinus b / looCondProb q i xMinus a) *
              bregmanIS (pHat_ℓ i xMinus b / pHat_ℓ i xMinus a)
                (looCondProb q i xMinus b / looCondProb q i xMinus a))
          = looMarginal q i xMinus *
              (qtok b a *
                (looCondProb q i xMinus a *
                  (looCondProb q i xMinus b / looCondProb q i xMinus a)) *
                bregmanIS (pHat_ℓ i xMinus b / pHat_ℓ i xMinus a)
                  (looCondProb q i xMinus b / looCondProb q i xMinus a)) := by ring
        _ = looMarginal q i xMinus *
              (qtok b a * looCondProb q i xMinus b *
                bregmanIS (pHat_ℓ i xMinus b / pHat_ℓ i xMinus a)
                  (looCondProb q i xMinus b / looCondProb q i xMinus a)) := by
            rw [mul_div_cancel₀ _ hpa]
    simp_rw [ha_eq, ← mul_sum]
    congr 1
    exact sum_qtok_bregmanIS_score_eq qtok
      (looCondProb q i xMinus) (pHat_ℓ i xMinus) inflow
      hq_row hpTrue_pos (hpHat_pos i xMinus) (hinflow_true i xMinus) (hinflow_hat i xMinus)
  · have : IsEmpty V := not_nonempty_iff.mp hV
    rw [discreteKLDiv_eq_sum]
    simp

private lemma exists_pos_of_sum_eq_one {ι : Type*} [Fintype ι]
    {q : ι → ℝ} (hq_nn : ∀ x, 0 ≤ q x) (hq_sum : ∑ x : ι, q x = 1) :
    ∃ x : ι, 0 < q x := by
  have hex : ∃ x : ι, q x ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : ∑ x : ι, q x = 0 := sum_eq_zero fun x _ ↦ h x
    linarith
  obtain ⟨x, hx⟩ := hex
  exact ⟨x, lt_of_le_of_ne (hq_nn x) (Ne.symm hx)⟩

/-- Strict positivity of the uniform forward marginal for $t > 0$. -/
theorem forwardMarginal_uniform_pos (S : ℕ) [NeZero S]
    {q0 : (Fin d → Fin S) → ℝ} (hq0_nn : ∀ x0, 0 ≤ q0 x0)
    (hq0_sum : ∑ x0 : Fin d → Fin S, q0 x0 = 1)
    {t : ℝ} (ht : 0 < t) (x : Fin d → Fin S) :
    0 < forwardMarginal q0 (fun _ ↦ uniformTransition S t) x := by
  rw [forwardMarginal_def]
  obtain ⟨x0, hx0_pos⟩ := exists_pos_of_sum_eq_one hq0_nn hq0_sum
  have hprod_pos :
      0 < productTransition (fun _ : Fin d ↦ uniformTransition S t) x0 x := by
    rw [productTransition_apply]
    exact prod_pos fun _ _ ↦ uniformTransition_pos S ht _ _
  have hterm_nn : ∀ y0 : Fin d → Fin S,
      0 ≤ q0 y0 * productTransition (fun _ : Fin d ↦ uniformTransition S t) y0 x := fun y0 ↦
    mul_nonneg (hq0_nn y0)
      (productTransition_nonneg (fun _ a b ↦ uniformTransition_nonneg S ht.le a b) y0 x)
  exact lt_of_lt_of_le (mul_pos hx0_pos hprod_pos)
    (single_le_sum (fun y0 _ ↦ hterm_nn y0) (mem_univ x0))

/-- Strict positivity of `remaskNu S pM s` for $0 < p_M < 1$ and $s > 0$. -/
theorem remaskNu_pos_of_lt_one_exact (S : ℕ) [NeZero S] {pM s : ℝ}
    (hp0 : 0 < pM) (hp1 : pM < 1) (hs : 0 < s) (b : RemaskState S) :
    0 < remaskNu S pM s b := by
  set ρ := Real.sqrt (1 - pM)
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (by linarith)
  have hρ_lt : ρ < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have h1s_pos : 0 < 1 - Real.exp (-s) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hsρ_pos : 0 < s * ρ := mul_pos hs hρ_pos
  have hS_pos : 0 < (S : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne S))
  cases b with
  | token c =>
    rw [remaskNu_token]
    have hc : 0 < Real.cosh (s * ρ) - 1 := sub_pos.mpr (Real.one_lt_cosh.mpr hsρ_pos.ne')
    positivity
  | remask =>
    rw [remaskNu_remask]
    have hsh : 0 < Real.sinh (s * ρ) := Real.sinh_pos_iff.mpr hsρ_pos
    positivity
  | mask =>
    rw [remaskNu_mask]
    refine mul_pos (inv_pos.mpr h1s_pos) ?_
    have hsh_pos : 0 < Real.sinh (s * ρ) := Real.sinh_pos_iff.mpr hsρ_pos
    have hlt1 : Real.cosh (s * ρ) + ρ * Real.sinh (s * ρ) < Real.exp (s * ρ) := by
      rw [← Real.cosh_add_sinh (s * ρ)]
      nlinarith
    have hlt2 : Real.exp (s * ρ) < Real.exp s := Real.exp_lt_exp.mpr (by nlinarith)
    have hprod : Real.exp (-s) * Real.exp s = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (-s)]

/-- Strict positivity of `remaskTransition S pM s (.token c) b` for $0 < p_M < 1$ and $s > 0$. -/
theorem remaskTransition_token_pos_of_lt_one (S : ℕ) [NeZero S] {pM s : ℝ}
    (hp0 : 0 < pM) (hp1 : pM < 1) (hs : 0 < s) (c : Fin S) (b : RemaskState S) :
    0 < remaskTransition S pM s (.token c) b := by
  rw [remaskTransition_token_eq_nu S pM hs.ne' c b]
  have h1s : 0 < 1 - Real.exp (-s) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hnu := remaskNu_pos_of_lt_one_exact S hp0 hp1 hs b
  have h1_nn : 0 ≤ (if RemaskState.token c = b then (1 : ℝ) else 0) * Real.exp (-s) := by
    refine mul_nonneg ?_ (Real.exp_pos _).le
    split_ifs <;> norm_num
  exact add_pos_of_nonneg_of_pos h1_nn (mul_pos hnu h1s)

/-- Nonnegativity of `remaskNu S pM s` for $0 \le p_M \le 1$ and $s > 0$. -/
theorem remaskNu_nonneg_of_pos_exact (S : ℕ) {pM s : ℝ}
    (hp0 : 0 ≤ pM) (hp1 : pM ≤ 1) (hs : 0 < s) (b : RemaskState S) :
    0 ≤ remaskNu S pM s b := by
  set ρ := Real.sqrt (1 - pM)
  have hρ_nn : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ_sq : ρ ^ 2 = 1 - pM := Real.sq_sqrt (sub_nonneg.mpr hp1)
  have h1s_pos : 0 < 1 - Real.exp (-s) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  cases b with
  | token c =>
    rw [remaskNu_token]
    have hc : 0 ≤ Real.cosh (s * ρ) - 1 := sub_nonneg.mpr (Real.one_le_cosh _)
    positivity
  | remask =>
    rw [remaskNu_remask]
    have hsh : 0 ≤ Real.sinh (s * ρ) := Real.sinh_nonneg_iff.mpr (mul_nonneg hs.le hρ_nn)
    positivity
  | mask =>
    rw [remaskNu_mask]
    refine mul_nonneg (inv_nonneg.mpr h1s_pos.le) ?_
    let f : ℝ → ℝ := fun r ↦ Real.exp (-r) * (Real.cosh (r * ρ) + ρ * Real.sinh (r * ρ))
    have hcont : ContinuousOn f (Set.Icc 0 s) := by dsimp [f]; fun_prop
    have hderiv : ∀ r ∈ interior (Set.Icc 0 s),
        HasDerivAt f (-pM * Real.exp (-r) * Real.cosh (r * ρ)) r := by
      intro r _
      have he : HasDerivAt (fun z : ℝ ↦ Real.exp (-z)) (-Real.exp (-r)) r := by
        simpa using (hasDerivAt_neg r).exp
      have hlin : HasDerivAt (fun z : ℝ ↦ z * ρ) ρ r := by
        simpa using (hasDerivAt_id r).mul_const ρ
      have hc : HasDerivAt (fun z : ℝ ↦ Real.cosh (z * ρ)) (Real.sinh (r * ρ) * ρ) r := hlin.cosh
      have hs' : HasDerivAt (fun z : ℝ ↦ ρ * Real.sinh (z * ρ))
          (ρ * (Real.cosh (r * ρ) * ρ)) r := (hlin.sinh).const_mul ρ
      refine (he.mul (hc.add hs')).congr_deriv ?_
      dsimp only [Pi.add_apply]
      have hpM : pM = 1 - ρ ^ 2 := by linarith
      rw [hpM]
      ring
    have hanti := antitoneOn_of_deriv_nonpos (convex_Icc 0 s) hcont
      (fun r hr ↦ (hderiv r hr).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ by
        rw [(hderiv r hr).deriv]
        have hpos : 0 ≤ pM * Real.exp (-r) * Real.cosh (r * ρ) :=
          mul_nonneg (mul_nonneg hp0 (Real.exp_pos _).le) (Real.cosh_pos _).le
        linarith)
    have hle : f s ≤ f 0 :=
      hanti (Set.left_mem_Icc.mpr hs.le) (Set.right_mem_Icc.mpr hs.le) hs.le
    dsimp [f] at hle
    simp only [neg_zero, Real.exp_zero, zero_mul, Real.cosh_zero, Real.sinh_zero, mul_zero,
      add_zero, one_mul] at hle
    linarith

/-- Entrywise nonnegativity of `remaskTransition S pM s` for $0 \le p_M \le 1$ and $s \ge 0$. -/
theorem remaskTransition_nonneg_of_pos (S : ℕ) {pM s : ℝ}
    (hp0 : 0 ≤ pM) (hp1 : pM ≤ 1) (hs : 0 ≤ s) (a b : RemaskState S) :
    0 ≤ remaskTransition S pM s a b := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · rw [remaskTransition_zero]
    by_cases hab : a = b
    · subst hab; simp
    · simp [Matrix.one_apply_ne hab]
  · set ρ := Real.sqrt (1 - pM) with hρ_def
    have hρ_nn : 0 ≤ ρ := Real.sqrt_nonneg _
    have h1s_pos : 0 < 1 - Real.exp (-s) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    cases a with
    | token c =>
      rw [remaskTransition_token_eq_nu S pM hs_pos.ne' c b]
      have hnu := remaskNu_nonneg_of_pos_exact S hp0 hp1 hs_pos b
      have h1_nn : 0 ≤ (if RemaskState.token c = b then (1 : ℝ) else 0) * Real.exp (-s) := by
        refine mul_nonneg ?_ (Real.exp_pos _).le
        split_ifs <;> norm_num
      exact add_nonneg h1_nn (mul_nonneg hnu h1s_pos.le)
    | remask =>
      cases b with
      | token c' =>
        rw [remaskTransition_remask_token, ← hρ_def]
        have hsinhDiv_nn : 0 ≤ sinhDiv s ρ := by
          rw [sinhDiv_def]
          split_ifs with hρ
          · exact hs_pos.le
          · have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ_nn (Ne.symm hρ)
            exact div_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg hs_pos.le hρ_pos.le)) hρ_pos.le
        positivity
      | remask =>
        rw [remaskTransition_remask_remask]
        exact mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le
      | mask =>
        rw [remaskTransition_remask_mask, ← hρ_def]
        have hdiff_le : Real.cosh (s * ρ) + sinhDiv s ρ ≤ Real.exp s := by
          by_cases hρ : ρ = 0
          · rw [hρ]
            simp only [mul_zero, Real.cosh_zero, sinhDiv_zero_right]
            linarith [Real.add_one_le_exp s]
          · have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ_nn (Ne.symm hρ)
            have hρ_le1 : ρ ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
            rw [sinhDiv_of_ne_zero s hρ]
            have hsinh_le : Real.sinh (s * ρ) / ρ ≤ Real.sinh s := by
              have hsinh_mul_cosh : ∀ x : ℝ, 0 ≤ x → Real.sinh x ≤ x * Real.cosh x := by
                intro x hx
                let f : ℝ → ℝ := fun z ↦ z * Real.cosh z - Real.sinh z
                have hf_cont : ContinuousOn f (Set.Ici 0) := by dsimp [f]; fun_prop
                have hf_deriv : ∀ z ∈ interior (Set.Ici (0 : ℝ)),
                    HasDerivAt f (z * Real.sinh z) z := fun z _ ↦ by
                  have h1 := ((hasDerivAt_id' z).mul (Real.hasDerivAt_cosh z)).sub
                    (Real.hasDerivAt_sinh z)
                  exact h1.congr_deriv (by ring)
                have hf_mono := monotoneOn_of_deriv_nonneg (convex_Ici 0) hf_cont
                  (fun z hz ↦ (hf_deriv z hz).differentiableAt.differentiableWithinAt)
                  (fun z hz ↦ by
                    rw [(hf_deriv z hz).deriv]
                    have hz_pos : 0 ≤ z := (interior_subset hz : (0 : ℝ) ≤ z)
                    exact mul_nonneg hz_pos (Real.sinh_nonneg_iff.mpr hz_pos))
                have h0 := hf_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
                dsimp [f] at h0
                rw [zero_mul, Real.sinh_zero, sub_self] at h0
                linarith
              let g : ℝ → ℝ := fun r ↦ Real.sinh (s * r) / r
              have hg_cont : ContinuousOn g (Set.Icc ρ 1) := by
                dsimp [g]
                refine ContinuousOn.div (by fun_prop) continuousOn_id fun r hr ↦ ?_
                exact (lt_of_lt_of_le hρ_pos hr.1).ne'
              have hg_deriv : ∀ r ∈ interior (Set.Icc ρ 1),
                  HasDerivAt g
                    ((s * r * Real.cosh (s * r) - Real.sinh (s * r)) / r ^ 2) r := by
                intro r hr
                have hr_pos : 0 < r := lt_of_lt_of_le hρ_pos (interior_subset hr).1
                have hlin : HasDerivAt (fun z : ℝ ↦ s * z) s r := by
                  simpa using (hasDerivAt_id' r).const_mul s
                have hd := (HasDerivAt.sinh hlin).fun_div (hasDerivAt_id' r) hr_pos.ne'
                refine hd.congr_deriv ?_
                congr 1; ring
              have hg_mono := monotoneOn_of_deriv_nonneg (convex_Icc ρ 1) hg_cont
                (fun r hr ↦ (hg_deriv r hr).differentiableAt.differentiableWithinAt)
                (fun r hr ↦ by
                  rw [(hg_deriv r hr).deriv]
                  have hr_pos : 0 < r := lt_of_lt_of_le hρ_pos (interior_subset hr).1
                  have hle := hsinh_mul_cosh (s * r) (mul_nonneg hs_pos.le hr_pos.le)
                  exact div_nonneg (by linarith) (sq_nonneg r))
              have hle := hg_mono (Set.left_mem_Icc.mpr hρ_le1)
                (Set.right_mem_Icc.mpr hρ_le1) hρ_le1
              dsimp [g] at hle
              simpa [mul_one, div_one] using hle
            have hcosh_le : Real.cosh (s * ρ) ≤ Real.cosh s := by
              rw [Real.cosh_le_cosh, abs_of_nonneg (mul_nonneg hs_pos.le hρ_nn),
                abs_of_nonneg hs_pos.le]
              exact mul_le_of_le_one_right hs_pos.le hρ_le1
            calc Real.cosh (s * ρ) + Real.sinh (s * ρ) / ρ
                ≤ Real.cosh s + Real.sinh s := add_le_add hcosh_le hsinh_le
              _ = Real.exp s := Real.cosh_add_sinh s
        have hprod : Real.exp (-s) * Real.exp s = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        have hmul := mul_le_mul_of_nonneg_left hdiff_le (Real.exp_pos (-s)).le
        linarith
    | mask =>
      cases b with
      | token c' => rw [remaskTransition_mask_token]
      | remask => rw [remaskTransition_mask_remask]
      | mask => rw [remaskTransition_mask_mask]; norm_num

/-- Strict positivity of the remasking forward marginal for $0 < p_M < 1$ and $s > 0$. -/
theorem forwardMarginal_remaskLiftDist_pos (S : ℕ) [NeZero S] {pM s : ℝ}
    (hp0 : 0 < pM) (hp1 : pM < 1) (hs : 0 < s)
    {q0 : (Fin d → Fin S) → ℝ} (hq0_nn : ∀ x0, 0 ≤ q0 x0)
    (hq0_sum : ∑ x0 : Fin d → Fin S, q0 x0 = 1) (x : Fin d → RemaskState S) :
    0 < forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S pM s) x := by
  rw [forwardMarginal_remaskLiftDist]
  obtain ⟨x0, hx0_pos⟩ := exists_pos_of_sum_eq_one hq0_nn hq0_sum
  have hprod_pos :
      0 < ∏ i : Fin d, remaskTransition S pM s (.token (x0 i)) (x i) :=
    prod_pos fun i _ ↦ remaskTransition_token_pos_of_lt_one S hp0 hp1 hs (x0 i) (x i)
  have hterm_nn : ∀ y0 : Fin d → Fin S,
      0 ≤ q0 y0 * ∏ i : Fin d, remaskTransition S pM s (.token (y0 i)) (x i) := fun y0 ↦
    mul_nonneg (hq0_nn y0)
      (prod_nonneg fun i _ ↦ (remaskTransition_token_pos_of_lt_one S hp0 hp1 hs (y0 i) (x i)).le)
  exact lt_of_lt_of_le (mul_pos hx0_pos hprod_pos)
    (single_le_sum (fun y0 _ ↦ hterm_nn y0) (mem_univ x0))

/-- Strict positivity of `twoTimeLooJoint` for the uniform process when $0 < t \le \ell$. -/
theorem twoTimeLooJoint_uniform_pos (S : ℕ) [NeZero S]
    {q0 : (Fin d → Fin S) → ℝ} (hq0_nn : ∀ x0, 0 ≤ q0 x0)
    (hq0_sum : ∑ x0 : Fin d → Fin S, q0 x0 = 1)
    {t ℓ : ℝ} (ht : 0 < t) (htℓ : t ≤ ℓ)
    (i : Fin d) (xMinus : {j : Fin d // j ≠ i} → Fin S) (b : Fin S) :
    0 < twoTimeLooJoint q0 (fun _ ↦ uniformTransition S t)
      (fun _ ↦ uniformTransition S (ℓ - t)) i xMinus b := by
  rw [twoTimeLooJoint_def]
  obtain ⟨x0, hx0_pos⟩ := exists_pos_of_sum_eq_one hq0_nn hq0_sum
  have hprod_pos : ∀ y0 : Fin d → Fin S,
      0 < ∏ j : {j : Fin d // j ≠ i},
        (uniformTransition S t * uniformTransition S (ℓ - t)) (y0 j.1) (xMinus j) := by
    intro y0
    refine prod_pos fun j _ ↦ ?_
    rw [uniformTransition_mul, show t + (ℓ - t) = ℓ by ring]
    exact uniformTransition_pos S (lt_of_lt_of_le ht htℓ) _ _
  have hsingle_pos :
      0 < q0 x0 * uniformTransition S t (x0 i) b *
        ∏ j : {j : Fin d // j ≠ i},
          (uniformTransition S t * uniformTransition S (ℓ - t)) (x0 j.1) (xMinus j) :=
    mul_pos (mul_pos hx0_pos (uniformTransition_pos S ht (x0 i) b)) (hprod_pos x0)
  have hterm_nn : ∀ y0 : Fin d → Fin S,
      0 ≤ q0 y0 * uniformTransition S t (y0 i) b *
        ∏ j : {j : Fin d // j ≠ i},
          (uniformTransition S t * uniformTransition S (ℓ - t)) (y0 j.1) (xMinus j) :=
    fun y0 ↦
      mul_nonneg (mul_nonneg (hq0_nn y0) (uniformTransition_nonneg S ht.le _ _))
        (hprod_pos y0).le
  exact lt_of_lt_of_le hsingle_pos (single_le_sum (fun y0 _ ↦ hterm_nn y0) (mem_univ x0))

/-- Strict positivity of `twoTimeLooJoint` for the remasking process when $0 < p_M < 1$ and
$0 < t \le \ell$. -/
theorem twoTimeLooJoint_remask_pos (S : ℕ) [NeZero S] {pM t ℓ : ℝ}
    (hp0 : 0 < pM) (hp1 : pM < 1) (ht : 0 < t) (htℓ : t ≤ ℓ)
    {q0 : (Fin d → Fin S) → ℝ} (hq0_nn : ∀ x0, 0 ≤ q0 x0)
    (hq0_sum : ∑ x0 : Fin d → Fin S, q0 x0 = 1)
    (i : Fin d) (xMinus : {j : Fin d // j ≠ i} → RemaskState S) (b : RemaskState S) :
    0 < twoTimeLooJoint (remaskLiftDist q0) (fun _ ↦ remaskTransition S pM t)
      (fun _ ↦ remaskTransition S pM (ℓ - t)) i xMinus b := by
  rw [twoTimeLooJoint_def]
  have hℓ : 0 < ℓ := lt_of_lt_of_le ht htℓ
  obtain ⟨x0, hx0_pos⟩ := exists_pos_of_sum_eq_one hq0_nn hq0_sum
  let x0Lift : Fin d → RemaskState S := fun j ↦ .token (x0 j)
  have hx0L : remaskLiftDist q0 x0Lift = q0 x0 := remaskLiftDist_token q0 x0
  have hprod_pos :
      0 < ∏ j : {j : Fin d // j ≠ i},
        (remaskTransition S pM t * remaskTransition S pM (ℓ - t)) (x0Lift j.1) (xMinus j) := by
    refine prod_pos fun j _ ↦ ?_
    rw [remaskTransition_mul S hp1.le, show t + (ℓ - t) = ℓ by ring]
    exact remaskTransition_token_pos_of_lt_one S hp0 hp1 hℓ (x0 j.1) (xMinus j)
  have hsingle_pos :
      0 < remaskLiftDist q0 x0Lift * remaskTransition S pM t (x0Lift i) b *
        ∏ j : {j : Fin d // j ≠ i},
          (remaskTransition S pM t * remaskTransition S pM (ℓ - t)) (x0Lift j.1) (xMinus j) := by
    rw [hx0L]
    exact mul_pos (mul_pos hx0_pos (remaskTransition_token_pos_of_lt_one S hp0 hp1 ht (x0 i) b))
      hprod_pos
  have hterm_nn : ∀ y0 : Fin d → RemaskState S,
      0 ≤ remaskLiftDist q0 y0 * remaskTransition S pM t (y0 i) b *
        ∏ j : {j : Fin d // j ≠ i},
          (remaskTransition S pM t * remaskTransition S pM (ℓ - t)) (y0 j.1) (xMinus j) := by
    intro y0
    have h1 : 0 ≤ remaskLiftDist q0 y0 := remaskLiftDist_nonneg hq0_nn y0
    have h2 : 0 ≤ remaskTransition S pM t (y0 i) b :=
      remaskTransition_nonneg_of_pos S hp0.le hp1.le ht.le _ _
    have h3 : 0 ≤ ∏ j : {j : Fin d // j ≠ i},
        (remaskTransition S pM t * remaskTransition S pM (ℓ - t)) (y0 j.1) (xMinus j) := by
      refine prod_nonneg fun j _ ↦ ?_
      rw [remaskTransition_mul S hp1.le, show t + (ℓ - t) = ℓ by ring]
      exact remaskTransition_nonneg_of_pos S hp0.le hp1.le hℓ.le _ _
    exact mul_nonneg (mul_nonneg h1 h2) h3
  exact lt_of_lt_of_le hsingle_pos (single_le_sum (fun y0 _ ↦ hterm_nn y0) (mem_univ x0Lift))

private lemma looMarginal_forwardMarginal_update_one [Fintype V] [DecidableEq V]
    (q0 : (Fin d → V) → ℝ) {Pℓ : Fin d → Matrix V V ℝ}
    (i : Fin d) (hPℓ : ∀ a : V, ∑ b : V, Pℓ i a b = 1)
    (xMinus : {j : Fin d // j ≠ i} → V) :
    looMarginal (forwardMarginal q0 (Function.update Pℓ i 1)) i xMinus =
      looMarginal (forwardMarginal q0 Pℓ) i xMinus := by
  have h1_row : ∀ a : V, ∑ c : V, (1 : Matrix V V ℝ) a c = 1 := fun a ↦ by
    simp [Matrix.one_apply]
  have hsum_fn : ∀ (M : Matrix V V ℝ), (∀ a : V, ∑ c : V, M a c = 1) →
      looMarginal (forwardMarginal q0 (Function.update Pℓ i M)) i xMinus =
        ∑ x0 : Fin d → V, q0 x0 * ∏ j : {j : Fin d // j ≠ i}, Pℓ j.1 (x0 j.1) (xMinus j) := by
    intro M hM
    rw [looMarginal_def]
    simp_rw [forwardMarginal_def]
    rw [sum_comm]
    refine sum_congr rfl fun x0 _ ↦ ?_
    have hterm : ∀ c : V,
        q0 x0 * productTransition (Function.update Pℓ i M) x0 (insertCoord i xMinus c) =
          q0 x0 * M (x0 i) c *
            ∏ j : {j : Fin d // j ≠ i}, Pℓ j.1 (x0 j.1) (xMinus j) := fun c ↦ by
      rw [productTransition_eq_mul_erase _ x0 (insertCoord i xMinus c) i,
        Function.update_self, insertCoord_same]
      have hprod : (∏ j : {j : Fin d // j ≠ i},
          Function.update Pℓ i M j.1 (x0 j.1) (insertCoord i xMinus c j.1)) =
          ∏ j : {j : Fin d // j ≠ i}, Pℓ j.1 (x0 j.1) (xMinus j) :=
        prod_congr rfl fun j _ ↦ by
          rw [Function.update_of_ne j.2, insertCoord_other i xMinus c j.2]
      rw [hprod, mul_assoc]
    simp_rw [hterm, mul_right_comm (q0 x0) (M (x0 i) _), ← mul_sum, hM (x0 i), mul_one]
  conv_rhs => rw [← Function.update_eq_self i Pℓ]
  rw [hsum_fn 1 h1_row, hsum_fn (Pℓ i) hPℓ]

/-- Forward transition representation of `twoTimeLooCondProb` from initial time $0$. -/
theorem twoTimeLooCondProb_eq_sum_one [Fintype V] [DecidableEq V]
    (q0 : (Fin d → V) → ℝ) {Pt PΔ Pℓ : Fin d → Matrix V V ℝ}
    (i : Fin d) (hmul : ∀ j : Fin d, Pt j * PΔ j = Pℓ j)
    (hPℓ : ∀ a : V, ∑ b : V, Pℓ i a b = 1)
    (xMinus : {j : Fin d // j ≠ i} → V) (b : V) :
    twoTimeLooCondProb q0 Pt PΔ i xMinus b =
      ∑ c : V, twoTimeLooCondProb q0 (fun _ ↦ 1) Pℓ i xMinus c * Pt i c b := by
  have h1_row : ∀ a : V, ∑ c : V, (1 : Matrix V V ℝ) a c = 1 := fun a ↦ by
    simp [Matrix.one_apply]
  have hPℓ_fn : (fun j : Fin d ↦ Pt j * PΔ j) = Pℓ := funext hmul
  have h1Pℓ : (fun j : Fin d ↦ (1 : Matrix V V ℝ) * Pℓ j) = Pℓ :=
    funext fun j ↦ Matrix.one_mul (Pℓ j)
  rw [twoTimeLooCondProb_def, hPℓ_fn]
  refine sum_congr rfl fun c _ ↦ ?_
  congr 1
  rw [twoTimeLooCondProb_eq_div_looMarginal q0 i h1_row hPℓ xMinus c, looCondProb_def,
    twoTimeLooJoint_eq_forwardMarginal q0 (fun _ ↦ 1) Pℓ i xMinus c, h1Pℓ,
    looMarginal_forwardMarginal_update_one q0 i hPℓ xMinus]

/-- At $\Delta = 0$ ($P_\Delta = I$), `twoTimeLooCondProb` agrees with `looCondProb` of the time-$t$
marginal. -/
theorem twoTimeLooCondProb_one_eq_looCondProb' [Fintype V] [DecidableEq V]
    (q0 : (Fin d → V) → ℝ) {Pt : Fin d → Matrix V V ℝ}
    (i : Fin d) (hPt : ∀ a : V, ∑ b : V, Pt i a b = 1)
    (xMinus : {j : Fin d // j ≠ i} → V) (b : V) :
    twoTimeLooCondProb q0 Pt (fun _ ↦ (1 : Matrix V V ℝ)) i xMinus b =
      looCondProb (forwardMarginal q0 Pt) i xMinus b := by
  have h1 : ∀ a : V, ∑ c : V, (1 : Matrix V V ℝ) a c = 1 := fun a ↦ by
    simp [Matrix.one_apply]
  have hPt1 : (fun j : Fin d ↦ Pt j * (1 : Matrix V V ℝ)) = Pt :=
    funext fun j ↦ Matrix.mul_one (Pt j)
  rw [twoTimeLooCondProb_eq_div_looMarginal q0 i hPt h1 xMinus b,
    twoTimeLooJoint_eq_forwardMarginal, hPt1, Function.update_eq_self, looCondProb_def]

/-- Closed-form jump-law representation of `twoTimeLooCondProb` for the uniform process. -/
theorem twoTimeLooCondProb_uniform_eq (S : ℕ) [NeZero S]
    {q0 : (Fin d → Fin S) → ℝ} (hq0_nn : ∀ x0, 0 ≤ q0 x0)
    (hq0_sum : ∑ x0 : Fin d → Fin S, q0 x0 = 1)
    (t ℓ : ℝ) (ht : 0 < t) (htℓ : t ≤ ℓ)
    (i : Fin d) (xMinus : {j : Fin d // j ≠ i} → Fin S) (b : Fin S) :
    twoTimeLooCondProb q0 (fun _ ↦ uniformTransition S t)
      (fun _ ↦ uniformTransition S (ℓ - t)) i xMinus b =
      estTimeCondProb
        (twoTimeLooCondProb q0 (fun _ ↦ 1) (fun _ ↦ uniformTransition S ℓ) i xMinus)
        (uniformNu S t) t b := by
  have h1_row : ∀ a : Fin S, ∑ c : Fin S, (1 : Matrix (Fin S) (Fin S) ℝ) a c = 1 := fun a ↦ by
    simp [Matrix.one_apply]
  have hPℓ_row : ∀ a : Fin S, ∑ c : Fin S, uniformTransition S ℓ a c = 1 :=
    sum_uniformTransition_row S ℓ
  have hmarg_pos :
      0 < looMarginal (forwardMarginal q0 (fun _ ↦ uniformTransition S ℓ)) i xMinus := by
    have h := sum_twoTimeLooJoint q0 (Pt := fun _ ↦ uniformTransition S t)
      (PΔ := fun _ ↦ uniformTransition S (ℓ - t)) i (sum_uniformTransition_row S t)
      (sum_uniformTransition_row S (ℓ - t)) xMinus
    have hfn : (fun j : Fin d ↦ uniformTransition S t * uniformTransition S (ℓ - t)) =
        fun _ ↦ uniformTransition S ℓ := by
      ext j a c
      rw [uniformTransition_mul, show t + (ℓ - t) = ℓ by ring]
    rw [hfn] at h
    rw [← h]
    exact sum_pos
      (fun c _ ↦ twoTimeLooJoint_uniform_pos S hq0_nn hq0_sum ht htℓ i xMinus c)
      Finset.univ_nonempty
  have h1Pℓ : (fun _ : Fin d ↦ (1 : Matrix (Fin S) (Fin S) ℝ) * uniformTransition S ℓ) =
      fun _ ↦ uniformTransition S ℓ := funext fun _ ↦ Matrix.one_mul _
  have hp0_sum :
      ∑ c : Fin S,
        twoTimeLooCondProb q0 (fun _ ↦ 1) (fun _ ↦ uniformTransition S ℓ) i xMinus c = 1 := by
    refine sum_twoTimeLooCondProb q0 i h1_row hPℓ_row xMinus ?_
    rw [h1Pℓ]
    exact hmarg_pos.ne'
  rw [estTimeCondProb_uniform_eq S t hp0_sum b]
  exact twoTimeLooCondProb_eq_sum_one q0 i
    (fun _ ↦ by rw [uniformTransition_mul, show t + (ℓ - t) = ℓ by ring])
    hPℓ_row xMinus b

/-- Support, nonnegativity, and unit-sum properties of the initial remasking leave-one-out
conditional distribution $\Pr(X_0^i = \cdot \mid X_\ell^{-i})$. -/
theorem twoTimeLooCondProb_remask_init_props (S : ℕ) [NeZero S] {pM ℓ : ℝ}
    (hp0 : 0 < pM) (hp1 : pM < 1) (hℓ : 0 < ℓ)
    {q0 : (Fin d → Fin S) → ℝ} (hq0_nn : ∀ x0, 0 ≤ q0 x0)
    (hq0_sum : ∑ x0 : Fin d → Fin S, q0 x0 = 1)
    (i : Fin d) (xMinus : {j : Fin d // j ≠ i} → RemaskState S) :
    (∀ a : RemaskState S, (∀ c : Fin S, a ≠ .token c) →
      twoTimeLooCondProb (remaskLiftDist q0) (fun _ ↦ 1)
        (fun _ ↦ remaskTransition S pM ℓ) i xMinus a = 0) ∧
    (∀ c : Fin S,
      0 ≤ twoTimeLooCondProb (remaskLiftDist q0) (fun _ ↦ 1)
        (fun _ ↦ remaskTransition S pM ℓ) i xMinus (.token c)) ∧
    ∑ c : Fin S,
      twoTimeLooCondProb (remaskLiftDist q0) (fun _ ↦ 1)
        (fun _ ↦ remaskTransition S pM ℓ) i xMinus (.token c) = 1 := by
  have h1_row : ∀ a : RemaskState S,
      ∑ c : RemaskState S, (1 : Matrix (RemaskState S) (RemaskState S) ℝ) a c = 1 := fun a ↦ by
    simp [Matrix.one_apply]
  have hPℓ_row : ∀ a : RemaskState S,
      ∑ c : RemaskState S, remaskTransition S pM ℓ a c = 1 :=
    sum_remaskTransition_row S pM ℓ
  have hqℓ_pos := forwardMarginal_remaskLiftDist_pos S hp0 hp1 hℓ hq0_nn hq0_sum
  have hmarg_pos :
      0 < looMarginal (forwardMarginal (remaskLiftDist q0)
        (fun _ ↦ remaskTransition S pM ℓ)) i xMinus := by
    have : Nonempty (RemaskState S) := ⟨.mask⟩
    rw [looMarginal_def]
    exact sum_pos (fun c _ ↦ hqℓ_pos (insertCoord i xMinus c)) Finset.univ_nonempty
  have hzero_nonTok : ∀ a : RemaskState S, (∀ c : Fin S, a ≠ .token c) →
      twoTimeLooCondProb (remaskLiftDist q0) (fun _ ↦ 1)
        (fun _ ↦ remaskTransition S pM ℓ) i xMinus a = 0 := by
    intro a ha
    rw [twoTimeLooCondProb_eq_div_looMarginal (remaskLiftDist q0) i h1_row hPℓ_row xMinus a]
    have hj0 : twoTimeLooJoint (remaskLiftDist q0) (fun _ ↦ (1 : Matrix (RemaskState S) _ ℝ))
        (fun _ ↦ remaskTransition S pM ℓ) i xMinus a = 0 := by
      rw [twoTimeLooJoint_def]
      refine sum_eq_zero fun x0 _ ↦ ?_
      by_cases hxi : ∀ c : Fin S, x0 i ≠ .token c
      · rw [remaskLiftDist_of_exists_nonToken q0 i hxi, zero_mul, zero_mul]
      · push Not at hxi
        obtain ⟨c, hxc⟩ := hxi
        have hne : x0 i ≠ a := by rw [hxc]; exact (ha c).symm
        simp [Matrix.one_apply_ne hne]
    rw [hj0, zero_div]
  have hnn : ∀ c : Fin S,
      0 ≤ twoTimeLooCondProb (remaskLiftDist q0) (fun _ ↦ 1)
        (fun _ ↦ remaskTransition S pM ℓ) i xMinus (.token c) := by
    intro c
    rw [twoTimeLooCondProb_eq_div_looMarginal (remaskLiftDist q0) i h1_row hPℓ_row
      xMinus (.token c)]
    have h1Pℓ : (fun _ : Fin d ↦ (1 : Matrix (RemaskState S) (RemaskState S) ℝ) *
        remaskTransition S pM ℓ) = fun _ ↦ remaskTransition S pM ℓ :=
      funext fun _ ↦ Matrix.one_mul _
    rw [h1Pℓ]
    refine div_nonneg ?_ hmarg_pos.le
    rw [twoTimeLooJoint_def]
    refine sum_nonneg fun x0 _ ↦ mul_nonneg (mul_nonneg (remaskLiftDist_nonneg hq0_nn x0) ?_) ?_
    · by_cases hx : x0 i = .token c
      · simp [Matrix.one_apply, hx]
      · simp [Matrix.one_apply_ne hx]
    · refine prod_nonneg fun j _ ↦ ?_
      rw [Matrix.one_mul]
      exact remaskTransition_nonneg_of_pos S hp0.le hp1.le hℓ.le _ _
  have h1Pℓ : (fun _ : Fin d ↦ (1 : Matrix (RemaskState S) (RemaskState S) ℝ) *
      remaskTransition S pM ℓ) = fun _ ↦ remaskTransition S pM ℓ :=
    funext fun _ ↦ Matrix.one_mul _
  have hsum_all := sum_twoTimeLooCondProb (remaskLiftDist q0) i h1_row hPℓ_row xMinus
    (by rw [h1Pℓ]; exact hmarg_pos.ne')
  rw [sum_remaskState, hzero_nonTok .remask (fun c h ↦ by cases h),
    hzero_nonTok .mask (fun c h ↦ by cases h), add_zero, add_zero] at hsum_all
  exact ⟨hzero_nonTok, hnn, hsum_all⟩

/-- Closed-form jump-law representation of `twoTimeLooCondProb` for the remasking process. -/
theorem twoTimeLooCondProb_remask_eq (S : ℕ) [NeZero S] {pM t ℓ : ℝ}
    (hp0 : 0 < pM) (hp1 : pM < 1) (ht : 0 < t) (htℓ : t ≤ ℓ)
    {q0 : (Fin d → Fin S) → ℝ} (hq0_nn : ∀ x0, 0 ≤ q0 x0)
    (hq0_sum : ∑ x0 : Fin d → Fin S, q0 x0 = 1)
    (i : Fin d) (xMinus : {j : Fin d // j ≠ i} → RemaskState S) (b : RemaskState S) :
    twoTimeLooCondProb (remaskLiftDist q0) (fun _ ↦ remaskTransition S pM t)
      (fun _ ↦ remaskTransition S pM (ℓ - t)) i xMinus b =
      estTimeCondProb
        (remaskTokenLift fun c : Fin S ↦
          twoTimeLooCondProb (remaskLiftDist q0) (fun _ ↦ 1)
            (fun _ ↦ remaskTransition S pM ℓ) i xMinus (.token c))
        (remaskNu S pM t) t b := by
  have hPℓ_row : ∀ a : RemaskState S,
      ∑ c : RemaskState S, remaskTransition S pM ℓ a c = 1 :=
    sum_remaskTransition_row S pM ℓ
  obtain ⟨hp0_zero_nonTok, _, hp0_sum_tok⟩ :=
    twoTimeLooCondProb_remask_init_props S hp0 hp1 (lt_of_lt_of_le ht htℓ) hq0_nn hq0_sum i xMinus
  have hest :
      estTimeCondProb
        (remaskTokenLift fun c : Fin S ↦
          twoTimeLooCondProb (remaskLiftDist q0) (fun _ ↦ 1)
            (fun _ ↦ remaskTransition S pM ℓ) i xMinus (.token c))
        (remaskNu S pM t) t b =
      ∑ c : Fin S,
        twoTimeLooCondProb (remaskLiftDist q0) (fun _ ↦ 1)
          (fun _ ↦ remaskTransition S pM ℓ) i xMinus (.token c) *
        remaskTransition S pM t (.token c) b := by
    rw [← estTimeCondProb_remask_eq S pM ht.ne' hp0_sum_tok b]
    exact congrArg (fun p ↦ estTimeCondProb p (remaskNu S pM t) t b)
      (funext fun x ↦ by cases x <;> rfl)
  rw [hest, twoTimeLooCondProb_eq_sum_one (remaskLiftDist q0) i
    (fun _ ↦ by rw [remaskTransition_mul S hp1.le, show t + (ℓ - t) = ℓ by ring])
    hPℓ_row xMinus b, sum_remaskState,
    hp0_zero_nonTok .remask (fun c h ↦ by cases h),
    hp0_zero_nonTok .mask (fun c h ↦ by cases h),
    zero_mul, zero_mul, add_zero, add_zero]

/-- **Score entropy specialization for the uniform process (`appendix/proofs_main.tex`,
lines 360–437 and 489–495)**:
at time $\ell > 0$, `scoreEntropyLoss` decomposes into the leave-one-out KL divergence plus the
$1 / S$-weighted Itakura–Saito divergence at time $\ell$. -/
theorem scoreEntropyLoss_uniform_eq (S : ℕ) [NeZero S]
    (q0 : (Fin d → Fin S) → ℝ) (hq0_nn : ∀ x0, 0 ≤ q0 x0)
    (hq0_sum : ∑ x0 : Fin d → Fin S, q0 x0 = 1)
    {ℓ : ℝ} (hℓ : 0 < ℓ)
    (p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → Fin S) → Fin S → ℝ)
    (hp0Hat_nn : ∀ i xMinus c, 0 ≤ p0Hat i xMinus c)
    (hp0Hat_sum : ∀ i xMinus, ∑ c : Fin S, p0Hat i xMinus c = 1) :
    let qℓ := forwardMarginal q0 (fun _ ↦ uniformTransition S ℓ)
    let pHat_ℓ := fun i xMinus ↦ estTimeCondProb (p0Hat i xMinus) (uniformNu S ℓ) ℓ
    scoreEntropyLoss (productRateMatrix d (uniformQtok S)) qℓ
      (estScore pHat_ℓ) (concreteScore qℓ) =
      ∑ i : Fin d, ∑ xMinus : {j : Fin d // j ≠ i} → Fin S,
        looMarginal qℓ i xMinus *
          (discreteKLDiv (looCondProb qℓ i xMinus) (pHat_ℓ i xMinus) +
            ∑ b : Fin S, uniformInflow S ℓ b *
              bregmanIS (looCondProb qℓ i xMinus b) (pHat_ℓ i xMinus b)) := by
  intro qℓ pHat_ℓ
  have h1ℓ : 0 < 1 - Real.exp (-ℓ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hS_inv : 0 < (S : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne S)))
  have hpHat_pos : ∀ i xMinus b, 0 < pHat_ℓ i xMinus b := by
    intro i xMinus b
    dsimp only [pHat_ℓ]
    rw [estTimeCondProb_apply, uniformNu_apply]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (hp0Hat_nn i xMinus b) (Real.exp_pos _).le)
      (mul_pos hS_inv h1ℓ)
  have hpHat_sum : ∀ i xMinus, ∑ b : Fin S, pHat_ℓ i xMinus b = 1 := fun i xMinus ↦
    sum_estTimeCondProb (hp0Hat_sum i xMinus) (sum_uniformNu S ℓ) ℓ
  have hqℓ_pos : ∀ x : Fin d → Fin S, 0 < qℓ x :=
    forwardMarginal_uniform_pos S hq0_nn hq0_sum hℓ
  have hinflow_true : ∀ i xMinus b,
      ∑ a : Fin S, uniformQtok S a b * looCondProb qℓ i xMinus a = uniformInflow S ℓ b := by
    intro i xMinus b
    have hmarg_pos : 0 < looMarginal qℓ i xMinus := by
      rw [looMarginal_def]
      exact sum_pos (fun c _ ↦ hqℓ_pos (insertCoord i xMinus c)) Finset.univ_nonempty
    exact sum_uniformQtok_mul_condProb S ℓ (sum_looCondProb hmarg_pos.ne') b
  have hinflow_hat : ∀ i xMinus b,
      ∑ a : Fin S, uniformQtok S a b * pHat_ℓ i xMinus a = uniformInflow S ℓ b :=
    fun i xMinus b ↦ sum_uniformQtok_mul_condProb S ℓ (hpHat_sum i xMinus) b
  exact scoreEntropyLoss_eq_sum_kl_add_inflow (uniformQtok S) qℓ pHat_ℓ (uniformInflow S ℓ)
    (sum_uniformQtok_row S) hqℓ_pos hpHat_pos hinflow_true hinflow_hat

/-- **Score entropy specialization for the remasking process (`appendix/proofs_main.tex`,
lines 360–437 and 545–579)**:
for $0 < p_M < 1$ and $\ell > 0$, `scoreEntropyLoss` decomposes into the leave-one-out KL
divergence plus the `remaskInflow S pM ℓ`-weighted Itakura–Saito divergence at time $\ell$. -/
theorem scoreEntropyLoss_remask_eq (S : ℕ) [NeZero S] {pM ℓ : ℝ}
    (hp0 : 0 < pM) (hp1 : pM < 1) (hℓ : 0 < ℓ)
    (q0 : (Fin d → Fin S) → ℝ) (hq0_nn : ∀ x0, 0 ≤ q0 x0)
    (hq0_sum : ∑ x0 : Fin d → Fin S, q0 x0 = 1)
    (p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → RemaskState S) → Fin S → ℝ)
    (hp0Hat_nn : ∀ i xMinus c, 0 ≤ p0Hat i xMinus c)
    (hp0Hat_sum : ∀ i xMinus, ∑ c : Fin S, p0Hat i xMinus c = 1) :
    let qℓ := forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S pM ℓ)
    let pHat_ℓ := fun i xMinus ↦
      estTimeCondProb (remaskTokenLift (p0Hat i xMinus)) (remaskNu S pM ℓ) ℓ
    scoreEntropyLoss (productRateMatrix d (remaskQtok S pM)) qℓ
      (estScore pHat_ℓ) (concreteScore qℓ) =
      ∑ i : Fin d, ∑ xMinus : {j : Fin d // j ≠ i} → RemaskState S,
        looMarginal qℓ i xMinus *
          (discreteKLDiv (looCondProb qℓ i xMinus) (pHat_ℓ i xMinus) +
            ∑ b : RemaskState S, remaskInflow S pM ℓ b *
              bregmanIS (looCondProb qℓ i xMinus b) (pHat_ℓ i xMinus b)) := by
  intro qℓ pHat_ℓ
  have h1ℓ : 0 < 1 - Real.exp (-ℓ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hpHat_pos : ∀ i xMinus b, 0 < pHat_ℓ i xMinus b := by
    intro i xMinus b
    dsimp only [pHat_ℓ]
    rw [estTimeCondProb_apply]
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (remaskTokenLift_nonneg (hp0Hat_nn i xMinus) b) (Real.exp_pos _).le)
      (mul_pos (remaskNu_pos_of_lt_one_exact S hp0 hp1 hℓ b) h1ℓ)
  have hqℓ_pos : ∀ x : Fin d → RemaskState S, 0 < qℓ x :=
    forwardMarginal_remaskLiftDist_pos S hp0 hp1 hℓ hq0_nn hq0_sum
  have hinflow_hat : ∀ i xMinus b,
      ∑ a : RemaskState S, remaskQtok S pM a b * pHat_ℓ i xMinus a = remaskInflow S pM ℓ b := by
    intro i xMinus b
    have hmatch :
        (fun a : RemaskState S ↦ pHat_ℓ i xMinus a) =
        fun a : RemaskState S ↦
          (match a with | .token c => p0Hat i xMinus c | _ => 0) * Real.exp (-ℓ) +
            remaskNu S pM ℓ a * (1 - Real.exp (-ℓ)) := by
      ext a
      dsimp only [pHat_ℓ]
      rw [estTimeCondProb_apply]
      cases a <;> simp
    simp_rw [hmatch]
    exact sum_remaskQtok_mul_nu_form S pM hℓ.ne' (hp0Hat_sum i xMinus) b
  have hinflow_true : ∀ i xMinus b,
      ∑ a : RemaskState S, remaskQtok S pM a b * looCondProb qℓ i xMinus a =
        remaskInflow S pM ℓ b := by
    intro i xMinus b
    have hcond_from_zero : ∀ a : RemaskState S,
        looCondProb qℓ i xMinus a =
          estTimeCondProb
            (remaskTokenLift fun c : Fin S ↦
              twoTimeLooCondProb (remaskLiftDist q0) (fun _ ↦ 1)
                (fun _ ↦ remaskTransition S pM ℓ) i xMinus (.token c))
            (remaskNu S pM ℓ) ℓ a := fun a ↦ by
      rw [← twoTimeLooCondProb_one_eq_looCondProb' (remaskLiftDist q0) i
        (sum_remaskTransition_row S pM ℓ) xMinus a]
      have h1_sub :
          twoTimeLooCondProb (remaskLiftDist q0) (fun _ ↦ remaskTransition S pM ℓ)
            (fun _ ↦ 1) i xMinus a =
          twoTimeLooCondProb (remaskLiftDist q0) (fun _ ↦ remaskTransition S pM ℓ)
            (fun _ ↦ remaskTransition S pM (ℓ - ℓ)) i xMinus a := by
        simp [sub_self, remaskTransition_zero]
      rw [h1_sub]
      exact twoTimeLooCondProb_remask_eq S hp0 hp1 hℓ le_rfl hq0_nn hq0_sum i xMinus a
    obtain ⟨_, _, hp0_sum_tok⟩ :=
      twoTimeLooCondProb_remask_init_props S hp0 hp1 hℓ hq0_nn hq0_sum i xMinus
    have hmatch :
        (fun a : RemaskState S ↦ looCondProb qℓ i xMinus a) =
        fun a : RemaskState S ↦
          (match a with
            | .token c => twoTimeLooCondProb (remaskLiftDist q0) (fun _ ↦ 1)
                (fun _ ↦ remaskTransition S pM ℓ) i xMinus (.token c)
            | _ => 0) * Real.exp (-ℓ) +
            remaskNu S pM ℓ a * (1 - Real.exp (-ℓ)) := by
      ext a
      rw [hcond_from_zero a, estTimeCondProb_apply]
      cases a <;> simp
    simp_rw [hmatch]
    exact sum_remaskQtok_mul_nu_form S pM hℓ.ne' hp0_sum_tok b
  exact scoreEntropyLoss_eq_sum_kl_add_inflow (remaskQtok S pM) qℓ pHat_ℓ
    (remaskInflow S pM ℓ) (sum_remaskQtok_row S pM) hqℓ_pos hpHat_pos hinflow_true hinflow_hat

end PointwiseApproxExact

/-! ### 2. Integrated Proposition 7 -/

section IntegratedApproxExact

variable {V : Type*} {d : ℕ}

/-- **Proposition 7 (`\label{lem:approx-exact}`, `appendix/proofs_main.tex`, lines 329–339)**:
general integrated exact representation of `approxErrStep` over $[u, \ell]$. -/
theorem lem_approx_exact [Fintype V] [DecidableEq V]
    (qtok : Matrix V V ℝ) (q0 : (Fin d → V) → ℝ)
    (P : ℝ → Fin d → Matrix V V ℝ)
    (pHat : ℝ → (i : Fin d) → ({j : Fin d // j ≠ i} → V) → V → ℝ)
    (inflow : ℝ → V → ℝ)
    (u ℓ : ℝ) (huℓ : u ≤ ℓ)
    (hq_row : ∀ b : V, ∑ a : V, qtok b a = 1)
    (hP_stoch : ∀ r i a, ∑ b : V, P r i a b = 1)
    (hP_mul : ∀ t ∈ Set.Icc u ℓ, ∀ j, P t j * P (ℓ - t) j = P ℓ j)
    (hjoint_pos : ∀ t ∈ Set.Icc u ℓ, ∀ (i : Fin d) (xMinus : {j : Fin d // j ≠ i} → V) (b : V),
      0 < twoTimeLooJoint q0 (P t) (P (ℓ - t)) i xMinus b)
    (hpHat_pos : ∀ t ∈ Set.Icc u ℓ, ∀ i xMinus b, 0 < pHat t i xMinus b)
    (hinflow_true : ∀ t ∈ Set.Icc u ℓ, ∀ i xMinus b,
      ∑ a : V, qtok a b * twoTimeLooCondProb q0 (P t) (P (ℓ - t)) i xMinus a = inflow t b)
    (hinflow_hat : ∀ t ∈ Set.Icc u ℓ, ∀ i xMinus b,
      ∑ a : V, qtok a b * pHat t i xMinus a = inflow t b) :
    let qJoint := fun t ↦ twoTimeJoint (forwardMarginal q0 (P t)) (P (ℓ - t))
    let sTilde := fun t xEll y x ↦ bayesOptScore q0 (P t) (P (ℓ - t)) xEll y x
    let sHat := fun t xEll ↦ estScore (fun i _ ↦ pHat t i (eraseCoord xEll i))
    approxErrStep (fun _ ↦ qtok) qJoint sTilde sHat u ℓ =
      ∫ t in u..ℓ, ∑ i : Fin d, ∑ xMinus : {j : Fin d // j ≠ i} → V,
        looMarginal (forwardMarginal q0 (P ℓ)) i xMinus *
          (discreteKLDiv (twoTimeLooCondProb q0 (P t) (P (ℓ - t)) i xMinus) (pHat t i xMinus) +
            ∑ b : V, inflow t b *
              bregmanIS (twoTimeLooCondProb q0 (P t) (P (ℓ - t)) i xMinus b)
                (pHat t i xMinus b)) := by
  intro qJoint sTilde sHat
  rw [approxErrStep_def]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le huℓ] at ht
  have hrate := approxErrRate_eq_sum_kl_add_inflow qtok q0 (P t) (P (ℓ - t)) (pHat t) (inflow t)
    hq_row (hP_stoch t) (hP_stoch (ℓ - t)) (hjoint_pos t ht) (hpHat_pos t ht)
    (hinflow_true t ht) (hinflow_hat t ht)
  have hP_fn : (fun j : Fin d ↦ P t j * P (ℓ - t) j) = P ℓ := funext (hP_mul t ht)
  rwa [hP_fn] at hrate

/-- **Proposition 7 for the uniform process**:
for $0 < u \le \ell$, `approxErrStep` equals the integral of the expected leave-one-out KL
divergence plus the $1/S$-weighted Itakura–Saito divergence between `twoTimeLooCondProb` and
`estTimeCondProb (p0Hat i xMinus) (uniformNu S t) t`. -/
theorem lem_approx_exact_uniform (S : ℕ) [NeZero S]
    (q0 : (Fin d → Fin S) → ℝ) (hq0_nn : ∀ x0, 0 ≤ q0 x0)
    (hq0_sum : ∑ x0 : Fin d → Fin S, q0 x0 = 1)
    {u ℓ : ℝ} (hu : 0 < u) (huℓ : u ≤ ℓ)
    (p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → Fin S) → Fin S → ℝ)
    (hp0Hat_nn : ∀ i xMinus c, 0 ≤ p0Hat i xMinus c)
    (hp0Hat_sum : ∀ i xMinus, ∑ c : Fin S, p0Hat i xMinus c = 1) :
    let P := fun r (_ : Fin d) ↦ uniformTransition S r
    let qJoint := fun t ↦ twoTimeJoint (forwardMarginal q0 (P t)) (P (ℓ - t))
    let sTilde := fun t xEll y x ↦ bayesOptScore q0 (P t) (P (ℓ - t)) xEll y x
    let pHat := fun t i xMinus ↦ estTimeCondProb (p0Hat i xMinus) (uniformNu S t) t
    let sHat := fun t xEll ↦ estScore (fun i _ ↦ pHat t i (eraseCoord xEll i))
    approxErrStep (fun _ ↦ uniformQtok S) qJoint sTilde sHat u ℓ =
      ∫ t in u..ℓ, ∑ i : Fin d, ∑ xMinus : {j : Fin d // j ≠ i} → Fin S,
        looMarginal (forwardMarginal q0 (P ℓ)) i xMinus *
          (discreteKLDiv (twoTimeLooCondProb q0 (P t) (P (ℓ - t)) i xMinus) (pHat t i xMinus) +
            ∑ b : Fin S, uniformInflow S t b *
              bregmanIS (twoTimeLooCondProb q0 (P t) (P (ℓ - t)) i xMinus b)
                (pHat t i xMinus b)) := by
  intro P qJoint sTilde pHat sHat
  have hS_inv : 0 < (S : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne S)))
  refine lem_approx_exact (uniformQtok S) q0 P pHat (uniformInflow S) u ℓ huℓ
    (sum_uniformQtok_row S) (fun r _ ↦ sum_uniformTransition_row S r) ?_ ?_ ?_ ?_ ?_
  · intro t _ _
    rw [uniformTransition_mul, show t + (ℓ - t) = ℓ by ring]
  · intro t ht i xMinus b
    exact twoTimeLooJoint_uniform_pos S hq0_nn hq0_sum (lt_of_lt_of_le hu ht.1) ht.2 i xMinus b
  · intro t ht i xMinus b
    have ht_pos : 0 < t := lt_of_lt_of_le hu ht.1
    have h1t : 0 < 1 - Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    dsimp only [pHat]
    rw [estTimeCondProb_apply, uniformNu_apply]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (hp0Hat_nn i xMinus b) (Real.exp_pos _).le)
      (mul_pos hS_inv h1t)
  · intro t ht i xMinus b
    have ht_pos : 0 < t := lt_of_lt_of_le hu ht.1
    have hmarg_pos : 0 < looMarginal (forwardMarginal q0 (P ℓ)) i xMinus := by
      have hℓ_pos : 0 < ℓ := lt_of_lt_of_le ht_pos ht.2
      have hqℓ := forwardMarginal_uniform_pos S hq0_nn hq0_sum hℓ_pos
      rw [looMarginal_def]
      exact sum_pos (fun c _ ↦ hqℓ (insertCoord i xMinus c)) Finset.univ_nonempty
    have hP_fn : (fun j : Fin d ↦ P t j * P (ℓ - t) j) = P ℓ := by
      ext j a c
      rw [uniformTransition_mul, show t + (ℓ - t) = ℓ by ring]
    have hsum := sum_twoTimeLooCondProb q0 i (sum_uniformTransition_row S t)
      (sum_uniformTransition_row S (ℓ - t)) xMinus (by rw [hP_fn]; exact hmarg_pos.ne')
    exact sum_uniformQtok_mul_condProb S t hsum b
  · intro t _ i xMinus b
    have hsum := sum_estTimeCondProb (hp0Hat_sum i xMinus) (sum_uniformNu S t) t
    exact sum_uniformQtok_mul_condProb S t hsum b

/-- **Proposition 7 for the remasking process** ($0 < p_M < 1$):
full sum over `RemaskState S`. -/
theorem lem_approx_exact_remask (S : ℕ) [NeZero S] {pM : ℝ} (hp0 : 0 < pM) (hp1 : pM < 1)
    (q0 : (Fin d → Fin S) → ℝ) (hq0_nn : ∀ x0, 0 ≤ q0 x0)
    (hq0_sum : ∑ x0 : Fin d → Fin S, q0 x0 = 1)
    {u ℓ : ℝ} (hu : 0 < u) (huℓ : u ≤ ℓ)
    (p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → RemaskState S) → Fin S → ℝ)
    (hp0Hat_nn : ∀ i xMinus c, 0 ≤ p0Hat i xMinus c)
    (hp0Hat_sum : ∀ i xMinus, ∑ c : Fin S, p0Hat i xMinus c = 1) :
    let P := fun r (_ : Fin d) ↦ remaskTransition S pM r
    let qJoint := fun t ↦ twoTimeJoint (forwardMarginal (remaskLiftDist q0) (P t)) (P (ℓ - t))
    let sTilde := fun t xEll y x ↦ bayesOptScore (remaskLiftDist q0) (P t) (P (ℓ - t)) xEll y x
    let pHat := fun t i xMinus ↦
      estTimeCondProb (remaskTokenLift (p0Hat i xMinus)) (remaskNu S pM t) t
    let sHat := fun t xEll ↦ estScore (fun i _ ↦ pHat t i (eraseCoord xEll i))
    approxErrStep (fun _ ↦ remaskQtok S pM) qJoint sTilde sHat u ℓ =
      ∫ t in u..ℓ, ∑ i : Fin d, ∑ xMinus : {j : Fin d // j ≠ i} → RemaskState S,
        looMarginal (forwardMarginal (remaskLiftDist q0) (P ℓ)) i xMinus *
          (discreteKLDiv (twoTimeLooCondProb (remaskLiftDist q0) (P t) (P (ℓ - t)) i xMinus)
              (pHat t i xMinus) +
            ∑ b : RemaskState S, remaskInflow S pM t b *
              bregmanIS (twoTimeLooCondProb (remaskLiftDist q0) (P t) (P (ℓ - t)) i xMinus b)
                (pHat t i xMinus b)) := by
  intro P qJoint sTilde pHat sHat
  refine lem_approx_exact (remaskQtok S pM) (remaskLiftDist q0) P pHat (remaskInflow S pM) u ℓ huℓ
    (sum_remaskQtok_row S pM) (fun r _ ↦ sum_remaskTransition_row S pM r) ?_ ?_ ?_ ?_ ?_
  · intro t _ _
    rw [remaskTransition_mul S hp1.le, show t + (ℓ - t) = ℓ by ring]
  · intro t ht i xMinus b
    exact twoTimeLooJoint_remask_pos S hp0 hp1 (lt_of_lt_of_le hu ht.1) ht.2
      hq0_nn hq0_sum i xMinus b
  · intro t ht i xMinus b
    have ht_pos : 0 < t := lt_of_lt_of_le hu ht.1
    have h1t : 0 < 1 - Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    dsimp only [pHat]
    rw [estTimeCondProb_apply]
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (remaskTokenLift_nonneg (hp0Hat_nn i xMinus) b) (Real.exp_pos _).le)
      (mul_pos (remaskNu_pos_of_lt_one_exact S hp0 hp1 ht_pos b) h1t)
  · intro t ht i xMinus b
    have ht_pos : 0 < t := lt_of_lt_of_le hu ht.1
    have hℓ_pos : 0 < ℓ := lt_of_lt_of_le ht_pos ht.2
    obtain ⟨_, _, hp0_sum_tok⟩ :=
      twoTimeLooCondProb_remask_init_props S hp0 hp1 hℓ_pos hq0_nn hq0_sum i xMinus
    have hmatch :
        (fun a : RemaskState S ↦
          twoTimeLooCondProb (remaskLiftDist q0) (P t) (P (ℓ - t)) i xMinus a) =
        fun a : RemaskState S ↦
          (match a with
            | .token c => twoTimeLooCondProb (remaskLiftDist q0) (fun _ ↦ 1)
                (P ℓ) i xMinus (.token c)
            | _ => 0) * Real.exp (-t) +
            remaskNu S pM t a * (1 - Real.exp (-t)) := by
      ext a
      dsimp only [P]
      rw [twoTimeLooCondProb_remask_eq S hp0 hp1 ht_pos ht.2 hq0_nn hq0_sum i xMinus a,
        estTimeCondProb_apply]
      cases a <;> simp
    simp_rw [hmatch]
    exact sum_remaskQtok_mul_nu_form S pM ht_pos.ne' hp0_sum_tok b
  · intro t ht i xMinus b
    have ht_pos : 0 < t := lt_of_lt_of_le hu ht.1
    have hmatch :
        (fun a : RemaskState S ↦ pHat t i xMinus a) =
        fun a : RemaskState S ↦
          (match a with | .token c => p0Hat i xMinus c | _ => 0) * Real.exp (-t) +
            remaskNu S pM t a * (1 - Real.exp (-t)) := by
      ext a
      dsimp only [pHat]
      rw [estTimeCondProb_apply]
      cases a <;> simp
    simp_rw [hmatch]
    exact sum_remaskQtok_mul_nu_form S pM ht_pos.ne' (hp0Hat_sum i xMinus) b

/-- **Proposition 7 for the remasking process, token-only reduction**:
because `twoTimeLooCondProb` and `estTimeCondProb` both equal $(1 - e^{-t}) \nu(t, b)$ on
`.remask` and `.mask`, non-token states contribute $0$ to both `discreteKLDiv` and the
inflow-weighted `bregmanIS` sum (`appendix/proofs_main.tex`, lines 449–450). -/
theorem lem_approx_exact_remask_token (S : ℕ) [NeZero S] {pM : ℝ} (hp0 : 0 < pM) (hp1 : pM < 1)
    (q0 : (Fin d → Fin S) → ℝ) (hq0_nn : ∀ x0, 0 ≤ q0 x0)
    (hq0_sum : ∑ x0 : Fin d → Fin S, q0 x0 = 1)
    {u ℓ : ℝ} (hu : 0 < u) (huℓ : u ≤ ℓ)
    (p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → RemaskState S) → Fin S → ℝ)
    (hp0Hat_nn : ∀ i xMinus c, 0 ≤ p0Hat i xMinus c)
    (hp0Hat_sum : ∀ i xMinus, ∑ c : Fin S, p0Hat i xMinus c = 1) :
    let P := fun r (_ : Fin d) ↦ remaskTransition S pM r
    let qJoint := fun t ↦ twoTimeJoint (forwardMarginal (remaskLiftDist q0) (P t)) (P (ℓ - t))
    let sTilde := fun t xEll y x ↦ bayesOptScore (remaskLiftDist q0) (P t) (P (ℓ - t)) xEll y x
    let pHat := fun t i xMinus ↦
      estTimeCondProb (remaskTokenLift (p0Hat i xMinus)) (remaskNu S pM t) t
    let sHat := fun t xEll ↦ estScore (fun i _ ↦ pHat t i (eraseCoord xEll i))
    approxErrStep (fun _ ↦ remaskQtok S pM) qJoint sTilde sHat u ℓ =
      ∫ t in u..ℓ, ∑ i : Fin d, ∑ xMinus : {j : Fin d // j ≠ i} → RemaskState S,
        looMarginal (forwardMarginal (remaskLiftDist q0) (P ℓ)) i xMinus *
          ∑ c : Fin S,
            (klTerm (twoTimeLooCondProb (remaskLiftDist q0) (P t) (P (ℓ - t)) i xMinus (.token c))
                (pHat t i xMinus (.token c)) +
              remaskInflow S pM t (.token c) *
                bregmanIS
                  (twoTimeLooCondProb (remaskLiftDist q0) (P t) (P (ℓ - t)) i xMinus (.token c))
                  (pHat t i xMinus (.token c))) := by
  intro P qJoint sTilde pHat sHat
  rw [lem_approx_exact_remask S hp0 hp1 q0 hq0_nn hq0_sum hu huℓ p0Hat hp0Hat_nn hp0Hat_sum]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le huℓ] at ht
  have ht_pos : 0 < t := lt_of_lt_of_le hu ht.1
  have hℓ_pos : 0 < ℓ := lt_of_lt_of_le ht_pos ht.2
  have h1t : 0 < 1 - Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun xMinus _ ↦ ?_
  congr 1
  have hp_pos : ∀ b : RemaskState S, 0 < pHat t i xMinus b := fun b ↦ by
    dsimp only [pHat]
    rw [estTimeCondProb_apply]
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (remaskTokenLift_nonneg (hp0Hat_nn i xMinus) b) (Real.exp_pos _).le)
      (mul_pos (remaskNu_pos_of_lt_one_exact S hp0 hp1 ht_pos b) h1t)
  have hp_sum : ∑ b : RemaskState S, pHat t i xMinus b = 1 :=
    sum_estTimeCondProb ((sum_remaskTokenLift (p0Hat i xMinus)).trans (hp0Hat_sum i xMinus))
      (sum_remaskNu S pM ht_pos.ne') t
  have hmarg_pos : 0 < looMarginal (forwardMarginal (remaskLiftDist q0) (P ℓ)) i xMinus := by
    have hqℓ := forwardMarginal_remaskLiftDist_pos S hp0 hp1 hℓ_pos hq0_nn hq0_sum
    have : Nonempty (RemaskState S) := ⟨.mask⟩
    rw [looMarginal_def]
    exact sum_pos (fun c _ ↦ hqℓ (insertCoord i xMinus c)) Finset.univ_nonempty
  have hP_fn : (fun j : Fin d ↦ P t j * P (ℓ - t) j) = P ℓ := by
    ext j a c
    rw [remaskTransition_mul S hp1.le, show t + (ℓ - t) = ℓ by ring]
  have htrue_sum :
      ∑ b : RemaskState S,
        twoTimeLooCondProb (remaskLiftDist q0) (P t) (P (ℓ - t)) i xMinus b = 1 := by
    refine sum_twoTimeLooCondProb (remaskLiftDist q0) i (sum_remaskTransition_row S pM t)
      (sum_remaskTransition_row S pM (ℓ - t)) xMinus ?_
    rw [hP_fn]
    exact hmarg_pos.ne'
  have hkl :
      discreteKLDiv (twoTimeLooCondProb (remaskLiftDist q0) (P t) (P (ℓ - t)) i xMinus)
        (pHat t i xMinus) =
      ∑ c : Fin S,
        klTerm (twoTimeLooCondProb (remaskLiftDist q0) (P t) (P (ℓ - t)) i xMinus (.token c))
          (pHat t i xMinus (.token c)) := by
    rw [discreteKLDiv_eq_sum_klTerm htrue_sum hp_sum hp_pos, sum_remaskState]
    have hrem :
        twoTimeLooCondProb (remaskLiftDist q0) (P t) (P (ℓ - t)) i xMinus .remask =
          pHat t i xMinus .remask := by
      rw [twoTimeLooCondProb_remask_eq S hp0 hp1 ht_pos ht.2 hq0_nn hq0_sum i xMinus .remask]
      dsimp only [pHat]
      simp [estTimeCondProb_apply]
    have hmsk :
        twoTimeLooCondProb (remaskLiftDist q0) (P t) (P (ℓ - t)) i xMinus .mask =
          pHat t i xMinus .mask := by
      rw [twoTimeLooCondProb_remask_eq S hp0 hp1 ht_pos ht.2 hq0_nn hq0_sum i xMinus .mask]
      dsimp only [pHat]
      simp [estTimeCondProb_apply]
    rw [hrem, klTerm_self, hmsk, klTerm_self, add_zero, add_zero]
  have his :
      (∑ b : RemaskState S, remaskInflow S pM t b *
        bregmanIS (twoTimeLooCondProb (remaskLiftDist q0) (P t) (P (ℓ - t)) i xMinus b)
          (pHat t i xMinus b)) =
      ∑ c : Fin S, remaskInflow S pM t (.token c) *
        bregmanIS
          (twoTimeLooCondProb (remaskLiftDist q0) (P t) (P (ℓ - t)) i xMinus (.token c))
          (pHat t i xMinus (.token c)) := by
    rw [sum_remaskState]
    have hrem :
        twoTimeLooCondProb (remaskLiftDist q0) (P t) (P (ℓ - t)) i xMinus .remask =
          pHat t i xMinus .remask := by
      rw [twoTimeLooCondProb_remask_eq S hp0 hp1 ht_pos ht.2 hq0_nn hq0_sum i xMinus .remask]
      dsimp only [pHat]
      simp [estTimeCondProb_apply]
    have hmsk :
        twoTimeLooCondProb (remaskLiftDist q0) (P t) (P (ℓ - t)) i xMinus .mask =
          pHat t i xMinus .mask := by
      rw [twoTimeLooCondProb_remask_eq S hp0 hp1 ht_pos ht.2 hq0_nn hq0_sum i xMinus .mask]
      dsimp only [pHat]
      simp [estTimeCondProb_apply]
    rw [hrem, bregmanIS_self (hp_pos .remask).ne',
      hmsk, bregmanIS_self (hp_pos .mask).ne',
      mul_zero, mul_zero, add_zero, add_zero]
  rw [hkl, his, ← sum_add_distrib]

end IntegratedApproxExact

end Papers.arxiv_2608_23554
