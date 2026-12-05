module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjukta Krishnagopal, "Spectral Graph
   Sparsification Preserves Representation Geometry in Graph Neural Networks", arXiv:2605.01136
   (v2), https://arxiv.org/abs/2605.01136. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01136.MultilayerGradient
public import Papers.arxiv_2605_01136.MultilayerLipschitz

/-!
# Multilayer GNN Training Dynamics Stability

This module formalizes finite-time multilayer gradient-descent trajectory stability under
$\varepsilon$-spectral graph sparsification (Proposition 1) and concrete non-degenerate 2-layer
`Real.sin` witnesses from Sanjukta Krishnagopal, *Spectral Graph Sparsification Preserves
Representation Geometry in Graph Neural Networks* (`arXiv:2605.01136v2`), under standard Lean
axioms.

## Main declarations

* `multilayerTrainStabilityConst`, `multilayerTrainStabilityConst_nonneg`,
  `paramFrobNorm_multilayerGDIter_succ_sub_le`, `paramFrobNorm_multilayerGDIter_sub_le`,
  `paramFrobNorm_multilayerGDIter_sub_le_of_isSpectralSparsifier`,
  `multilayer_training_stability`: finite-time multilayer training stability (Proposition 1),
  including both intermediate and final bounds and without invented cross-graph state hypotheses.
* `witness_multilayer_training_stability`, `witness_multilayer_training_stability_traj`:
  non-degenerate 2-layer `Real.sin` witnesses on `Fin 3`, including uniform iterate boundedness
  for `s ≤ 1`, direct instantiation of `multilayer_training_stability` at `T = 1`, and genuine
  trajectory separation at `t = 1`.

## Source correspondence

* Section 2.5, Proposition 1 (`\label{prop:multilayer_training_stability}`,
  `\label{eq:theorem_training_multi_layer_main}`) and Appendix A.7
  (`\label{app:multilayer_training_stability}`, `\label{eq:app_multilayer_gd_difference}`,
  `\label{eq:app_multilayer_basic_recursion}`, `\label{eq:app_multilayer_gradient_split}`,
  `\label{eq:theta}`): `paramFrobNorm_multilayerGDIter_succ_sub_le`,
  `paramFrobNorm_multilayerGDIter_sub_le`, `multilayerTrainStabilityConst`,
  `paramFrobNorm_multilayerGDIter_sub_le_of_isSpectralSparsifier`,
  `multilayer_training_stability`, `witness_multilayer_training_stability`,
  `witness_multilayer_training_stability_traj`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_01136

open Matrix
open scoped BigOperators Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Multilayer Training Stability (Proposition 1) -/

/-- One-step product Frobenius-norm perturbation bound for multilayer gradient-descent iterates
(Section 2.5, Equation (12)). Hidden-state bounds on `L` and `Ltilde` are derived automatically
from Assumption (A4) (`‖X‖_F ≤ B_X`) via `frobNorm_gnnHidden_le_uniform`. -/
theorem paramFrobNorm_multilayerGDIter_succ_sub_le {d : ℕ → ℕ} (p : ℕ → Polynomial ℝ)
    {σ : ℕ → ℝ → ℝ} {B_σ' L_σ' : ℕ → ℝ} {B_X B_L R B_Y η : ℝ} {K : ℕ}
    (hσ_c1 : ∀ k < K, ContDiff ℝ 1 (σ k)) (hB_σ' : ∀ k < K, 0 ≤ B_σ' k)
    (hσ'_bdd : ∀ k < K, ∀ u : ℝ, |deriv (σ k) u| ≤ B_σ' k)
    (hL_σ' : ∀ k < K, 0 ≤ L_σ' k)
    (hσ'_lip : ∀ k < K, ∀ u v : ℝ, |deriv (σ k) u - deriv (σ k) v| ≤ L_σ' k * |u - v|)
    (hR : 0 ≤ R) (hη : 0 ≤ η)
    {L Ltilde : Matrix V V ℝ} (hL : opNorm L ≤ B_L) (hLtilde : opNorm Ltilde ≤ B_L)
    {X : Matrix V (Fin (d 0)) ℝ} (hX : frobNorm X ≤ B_X)
    {Y : Matrix V (Fin (d K)) ℝ} (hY : frobNorm Y ≤ B_Y)
    (Θ₀ : ParamTuple d) (t : ℕ)
    (hΘt : ∀ k < K, opNorm (multilayerGDIter d p σ K L X Y η Θ₀ t k) ≤ R)
    (hΘt_tilde : ∀ k < K, opNorm (multilayerGDIter d p σ K Ltilde X Y η Θ₀ t k) ≤ R) :
    let B_H := uniformHiddenBound (Fintype.card V) d p σ B_σ' B_X R B_L K
    paramFrobNorm K (multilayerGDIter d p σ K L X Y η Θ₀ (t + 1) -
        multilayerGDIter d p σ K Ltilde X Y η Θ₀ (t + 1)) ≤
      (1 + η * multilayerGradLipThetaConst p B_σ' L_σ' B_L R B_H B_Y K) *
          paramFrobNorm K (multilayerGDIter d p σ K L X Y η Θ₀ t -
            multilayerGDIter d p σ K Ltilde X Y η Θ₀ t) +
        η * multilayerGradLipFilterConst p B_σ' L_σ' B_L R B_H B_Y K *
          ∑ k ∈ Finset.range K, opNorm (polyFilter (p k) L - polyFilter (p k) Ltilde) := by
  dsimp only
  let B_H := uniformHiddenBound (Fintype.card V) d p σ B_σ' B_X R B_L K
  let Θt := multilayerGDIter d p σ K L X Y η Θ₀ t
  let Θt_tilde := multilayerGDIter d p σ K Ltilde X Y η Θ₀ t
  let G₁ := multilayerGrad d p σ K L X Y Θt - multilayerGrad d p σ K L X Y Θt_tilde
  let G₂ := multilayerGrad d p σ K L X Y Θt_tilde - multilayerGrad d p σ K Ltilde X Y Θt_tilde
  have hHt : ∀ k ≤ K, frobNorm (gnnHidden d p σ Θt L X k) ≤ B_H :=
    frobNorm_gnnHidden_le_uniform hσ_c1 hB_σ' hσ'_bdd hL hX hR hΘt
  have hHt_tilde_L : ∀ k ≤ K, frobNorm (gnnHidden d p σ Θt_tilde L X k) ≤ B_H :=
    frobNorm_gnnHidden_le_uniform hσ_c1 hB_σ' hσ'_bdd hL hX hR hΘt_tilde
  have hHt_tilde : ∀ k ≤ K, frobNorm (gnnHidden d p σ Θt_tilde Ltilde X k) ≤ B_H :=
    frobNorm_gnnHidden_le_uniform hσ_c1 hB_σ' hσ'_bdd hLtilde hX hR hΘt_tilde
  have hstep : multilayerGDIter d p σ K L X Y η Θ₀ (t + 1) -
        multilayerGDIter d p σ K Ltilde X Y η Θ₀ (t + 1) =
      (Θt - Θt_tilde) - η • (G₁ + G₂) := by
    rw [multilayerGDIter_succ, multilayerGDIter_succ]
    dsimp only [Θt, Θt_tilde, G₁, G₂]
    rw [sub_add_sub_cancel, smul_sub]
    abel
  have hΘ_lip := paramFrobNorm_multilayerGrad_sub_left_le hσ_c1 hB_σ' hσ'_bdd hL_σ' hσ'_lip
    hL hY hΘt hΘt_tilde (fun k hk ↦ hHt k (Nat.le_of_lt hk)) hHt_tilde_L
  have hS_lip := paramFrobNorm_multilayerGrad_sub_right_le hσ_c1 hB_σ' hσ'_bdd hL_σ' hσ'_lip
    hL hLtilde hY hΘt_tilde hHt_tilde_L hHt_tilde
  have hsub := paramFrobNorm_sub_le K (Θt - Θt_tilde) (η • (G₁ + G₂))
  rw [paramFrobNorm_smul, abs_of_nonneg hη] at hsub
  have hadd := mul_le_mul_of_nonneg_left
    ((paramFrobNorm_add_le K G₁ G₂).trans (add_le_add hΘ_lip hS_lip)) hη
  rw [hstep]
  linarith

/-- Unrolled finite-time trajectory bound for multilayer gradient descent in terms of the filter
perturbations `∑_{k=0}^{K-1} ‖p_k(L) - p_k(Ltilde)‖₂` (Appendix A.7, Equation (21)). -/
theorem paramFrobNorm_multilayerGDIter_sub_le {d : ℕ → ℕ} (p : ℕ → Polynomial ℝ)
    {σ : ℕ → ℝ → ℝ} {B_σ' L_σ' : ℕ → ℝ} {B_X B_L R B_Y η : ℝ} {K : ℕ}
    (hσ_c1 : ∀ k < K, ContDiff ℝ 1 (σ k)) (hB_σ' : ∀ k < K, 0 ≤ B_σ' k)
    (hσ'_bdd : ∀ k < K, ∀ u : ℝ, |deriv (σ k) u| ≤ B_σ' k)
    (hL_σ' : ∀ k < K, 0 ≤ L_σ' k)
    (hσ'_lip : ∀ k < K, ∀ u v : ℝ, |deriv (σ k) u - deriv (σ k) v| ≤ L_σ' k * |u - v|)
    (hR : 0 ≤ R) (hη : 0 ≤ η)
    {L Ltilde : Matrix V V ℝ} (hL : opNorm L ≤ B_L) (hLtilde : opNorm Ltilde ≤ B_L)
    {X : Matrix V (Fin (d 0)) ℝ} (hX : frobNorm X ≤ B_X)
    {Y : Matrix V (Fin (d K)) ℝ} (hY : frobNorm Y ≤ B_Y)
    (Θ₀ : ParamTuple d) {T : ℕ}
    (hΘ_bdd : ∀ s < T, ∀ k < K, opNorm (multilayerGDIter d p σ K L X Y η Θ₀ s k) ≤ R)
    (hΘtilde_bdd : ∀ s < T, ∀ k < K, opNorm (multilayerGDIter d p σ K Ltilde X Y η Θ₀ s k) ≤ R)
    {t : ℕ} (ht : t ≤ T) :
    let B_H := uniformHiddenBound (Fintype.card V) d p σ B_σ' B_X R B_L K
    paramFrobNorm K (multilayerGDIter d p σ K L X Y η Θ₀ t -
        multilayerGDIter d p σ K Ltilde X Y η Θ₀ t) ≤
      (η * multilayerGradLipFilterConst p B_σ' L_σ' B_L R B_H B_Y K *
          ∑ k ∈ Finset.range K, opNorm (polyFilter (p k) L - polyFilter (p k) Ltilde)) *
        ∑ j ∈ Finset.range t,
          (1 + η * multilayerGradLipThetaConst p B_σ' L_σ' B_L R B_H B_Y K) ^ j := by
  dsimp only
  let B_H := uniformHiddenBound (Fintype.card V) d p σ B_σ' B_X R B_L K
  have hLΘ_pos := multilayerGradLipThetaConst_pos p B_σ' L_σ' B_L R B_H B_Y K
  exact linear_recursion_unroll (a := fun s ↦ paramFrobNorm K
      (multilayerGDIter d p σ K L X Y η Θ₀ s - multilayerGDIter d p σ K Ltilde X Y η Θ₀ s))
    (by simp) (by positivity)
    (fun s hs ↦ paramFrobNorm_multilayerGDIter_succ_sub_le p hσ_c1 hB_σ' hσ'_bdd hL_σ' hσ'_lip
      hR hη hL hLtilde hX hY Θ₀ s (hΘ_bdd s hs) (hΘtilde_bdd s hs))
    t ht

/-- Explicit trajectory stability constant `C_train^{(K)} = η L_S ∑_{k=0}^{K-1} C_{p_k}` for
multilayer gradient descent. -/
def multilayerTrainStabilityConst (n : ℕ) (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ)
    (σ : ℕ → ℝ → ℝ) (B_σ' L_σ' : ℕ → ℝ) (B_X B_L R B_Y η : ℝ) (K : ℕ) : ℝ :=
  let B_H := uniformHiddenBound n d p σ B_σ' B_X R B_L K
  η * multilayerGradLipFilterConst p B_σ' L_σ' B_L R B_H B_Y K *
    ∑ k ∈ Finset.range K, polyStabilityConst (p k) B_L

/-- `multilayerTrainStabilityConst` is nonnegative whenever `0 ≤ B_L` and `0 ≤ η`. -/
theorem multilayerTrainStabilityConst_nonneg (n : ℕ) (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ)
    (σ : ℕ → ℝ → ℝ) (B_σ' L_σ' : ℕ → ℝ) (B_X : ℝ) {B_L : ℝ} (R B_Y : ℝ) {η : ℝ} (K : ℕ)
    (hB_L : 0 ≤ B_L) (hη : 0 ≤ η) :
    0 ≤ multilayerTrainStabilityConst n d p σ B_σ' L_σ' B_X B_L R B_Y η K :=
  mul_nonneg
    (mul_nonneg hη (multilayerGradLipFilterConst_pos p B_σ' L_σ' B_L R _ B_Y K).le)
    (Finset.sum_nonneg fun k _ ↦ polyStabilityConst_nonneg (p k) hB_L)

/-- Finite-time stability of multilayer gradient descent under `ε`-spectral sparsification
(Section 2.5, Proposition 1). -/
theorem paramFrobNorm_multilayerGDIter_sub_le_of_isSpectralSparsifier {d : ℕ → ℕ}
    (p : ℕ → Polynomial ℝ) {σ : ℕ → ℝ → ℝ} {B_σ' L_σ' : ℕ → ℝ} {B_X B_L R B_Y η ε : ℝ} {K : ℕ}
    (hσ_c1 : ∀ k < K, ContDiff ℝ 1 (σ k)) (hB_σ' : ∀ k < K, 0 ≤ B_σ' k)
    (hσ'_bdd : ∀ k < K, ∀ u : ℝ, |deriv (σ k) u| ≤ B_σ' k)
    (hL_σ' : ∀ k < K, 0 ≤ L_σ' k)
    (hσ'_lip : ∀ k < K, ∀ u v : ℝ, |deriv (σ k) u - deriv (σ k) v| ≤ L_σ' k * |u - v|)
    (hR : 0 ≤ R) (hη : 0 ≤ η)
    {L Ltilde : Matrix V V ℝ} (hL_psd : L.PosSemidef) (hsp : IsSpectralSparsifier L Ltilde ε)
    (hL : opNorm L ≤ B_L) (hLtilde : opNorm Ltilde ≤ B_L)
    {X : Matrix V (Fin (d 0)) ℝ} (hX : frobNorm X ≤ B_X)
    {Y : Matrix V (Fin (d K)) ℝ} (hY : frobNorm Y ≤ B_Y)
    (Θ₀ : ParamTuple d) {T : ℕ}
    (hΘ_bdd : ∀ s < T, ∀ k < K, opNorm (multilayerGDIter d p σ K L X Y η Θ₀ s k) ≤ R)
    (hΘtilde_bdd : ∀ s < T, ∀ k < K, opNorm (multilayerGDIter d p σ K Ltilde X Y η Θ₀ s k) ≤ R)
    {t : ℕ} (ht : t ≤ T) :
    let B_H := uniformHiddenBound (Fintype.card V) d p σ B_σ' B_X R B_L K
    paramFrobNorm K (multilayerGDIter d p σ K L X Y η Θ₀ t -
        multilayerGDIter d p σ K Ltilde X Y η Θ₀ t) ≤
      multilayerTrainStabilityConst (Fintype.card V) d p σ B_σ' L_σ' B_X B_L R B_Y η K * ε *
        ∑ j ∈ Finset.range t,
          (1 + η * multilayerGradLipThetaConst p B_σ' L_σ' B_L R B_H B_Y K) ^ j := by
  dsimp only
  let B_H := uniformHiddenBound (Fintype.card V) d p σ B_σ' B_X R B_L K
  have hLΘ_pos := multilayerGradLipThetaConst_pos p B_σ' L_σ' B_L R B_H B_Y K
  have hLS_pos := multilayerGradLipFilterConst_pos p B_σ' L_σ' B_L R B_H B_Y K
  have hpoly_sum : ∑ k ∈ Finset.range K, opNorm (polyFilter (p k) L - polyFilter (p k) Ltilde) ≤
      (∑ k ∈ Finset.range K, polyStabilityConst (p k) B_L) * ε := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun k _ ↦ poly_filter_stability (p k) hL_psd hsp hL hLtilde
  have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range t,
      (1 + η * multilayerGradLipThetaConst p B_σ' L_σ' B_L R B_H B_Y K) ^ j :=
    Finset.sum_nonneg fun _ _ ↦ pow_nonneg (by positivity) _
  have hunroll := paramFrobNorm_multilayerGDIter_sub_le p hσ_c1 hB_σ' hσ'_bdd hL_σ' hσ'_lip
    hR hη hL hLtilde hX hY Θ₀ hΘ_bdd hΘtilde_bdd ht
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpoly_sum (mul_nonneg hη hLS_pos.le)) hsum_nonneg
  unfold multilayerTrainStabilityConst
  linarith

/-- Existential finite-time multilayer training stability up to horizon `T`
(Section 2.5, Proposition 1): yields constants `L_Θ > 0`, `L_S > 0`, and `C_train ≥ 0` independent
of `ε`, giving the one-step recurrence (Equation (12)) and both the intermediate bound
`η L_S (∑ C_{p_k}) ε ∑_{j=0}^{t-1} (1 + η L_Θ)^j` and the final bound
`C_train ε ∑_{j=0}^{t-1} (1 + η L_Θ)^j`. All hidden-state bounds in (A7') follow automatically from
Assumptions (A4), (A5), (A6'), and the weight-iterate bounds via `frobNorm_gnnHidden_le_uniform`. -/
theorem multilayer_training_stability {d : ℕ → ℕ} (p : ℕ → Polynomial ℝ)
    {σ : ℕ → ℝ → ℝ} {B_σ' L_σ' : ℕ → ℝ} {B_X B_Y B_L R η : ℝ} {K : ℕ}
    (hσ_c1 : ∀ k < K, ContDiff ℝ 1 (σ k)) (hB_σ' : ∀ k < K, 0 ≤ B_σ' k)
    (hσ'_bdd : ∀ k < K, ∀ u : ℝ, |deriv (σ k) u| ≤ B_σ' k)
    (hL_σ' : ∀ k < K, 0 ≤ L_σ' k)
    (hσ'_lip : ∀ k < K, ∀ u v : ℝ, |deriv (σ k) u - deriv (σ k) v| ≤ L_σ' k * |u - v|)
    (hB_L : 0 ≤ B_L) (hR : 0 ≤ R) (hη : 0 ≤ η) :
    ∃ L_Θ > 0, ∃ L_S > 0, ∃ C_train ≥ 0,
      ∀ {L Ltilde : Matrix V V ℝ} {ε : ℝ}
        {X : Matrix V (Fin (d 0)) ℝ} {Y : Matrix V (Fin (d K)) ℝ}
        (Θ₀ : ParamTuple d) {T : ℕ},
        L.PosSemidef → IsSpectralSparsifier L Ltilde ε →
        opNorm L ≤ B_L → opNorm Ltilde ≤ B_L →
        frobNorm X ≤ B_X → frobNorm Y ≤ B_Y →
        (∀ s ≤ T, ∀ k < K, opNorm (multilayerGDIter d p σ K L X Y η Θ₀ s k) ≤ R) →
        (∀ s ≤ T, ∀ k < K, opNorm (multilayerGDIter d p σ K Ltilde X Y η Θ₀ s k) ≤ R) →
        (∀ t ≤ T,
          paramFrobNorm K (multilayerGDIter d p σ K L X Y η Θ₀ (t + 1) -
              multilayerGDIter d p σ K Ltilde X Y η Θ₀ (t + 1)) ≤
            (1 + η * L_Θ) * paramFrobNorm K (multilayerGDIter d p σ K L X Y η Θ₀ t -
                multilayerGDIter d p σ K Ltilde X Y η Θ₀ t) +
              η * L_S * ∑ k ∈ Finset.range K,
                opNorm (polyFilter (p k) L - polyFilter (p k) Ltilde)) ∧
        (∀ t ≤ T,
          paramFrobNorm K (multilayerGDIter d p σ K L X Y η Θ₀ t -
              multilayerGDIter d p σ K Ltilde X Y η Θ₀ t) ≤
            η * L_S * (∑ k ∈ Finset.range K, polyStabilityConst (p k) B_L) * ε *
              ∑ j ∈ Finset.range t, (1 + η * L_Θ) ^ j ∧
          η * L_S * (∑ k ∈ Finset.range K, polyStabilityConst (p k) B_L) * ε *
              ∑ j ∈ Finset.range t, (1 + η * L_Θ) ^ j ≤
            C_train * ε * ∑ j ∈ Finset.range t, (1 + η * L_Θ) ^ j) := by
  let B_H := uniformHiddenBound (Fintype.card V) d p σ B_σ' B_X R B_L K
  refine ⟨multilayerGradLipThetaConst p B_σ' L_σ' B_L R B_H B_Y K,
    multilayerGradLipThetaConst_pos p B_σ' L_σ' B_L R B_H B_Y K,
    multilayerGradLipFilterConst p B_σ' L_σ' B_L R B_H B_Y K,
    multilayerGradLipFilterConst_pos p B_σ' L_σ' B_L R B_H B_Y K,
    multilayerTrainStabilityConst (Fintype.card V) d p σ B_σ' L_σ' B_X B_L R B_Y η K,
    multilayerTrainStabilityConst_nonneg (Fintype.card V) d p σ B_σ' L_σ' B_X R B_Y K hB_L hη,
    ?_⟩
  intro L Ltilde ε X Y Θ₀ T hL_psd hsp hL hLtilde hX hY hΘ_bdd hΘtilde_bdd
  refine ⟨fun t ht ↦ paramFrobNorm_multilayerGDIter_succ_sub_le p hσ_c1 hB_σ' hσ'_bdd
      hL_σ' hσ'_lip hR hη hL hLtilde hX hY Θ₀ t (hΘ_bdd t ht) (hΘtilde_bdd t ht),
    fun t ht ↦ ⟨?_, le_rfl⟩⟩
  exact paramFrobNorm_multilayerGDIter_sub_le_of_isSpectralSparsifier p hσ_c1 hB_σ' hσ'_bdd
    hL_σ' hσ'_lip hR hη hL_psd hsp hL hLtilde hX hY Θ₀
    (fun s hs ↦ hΘ_bdd s (Nat.le_of_lt hs)) (fun s hs ↦ hΘtilde_bdd s (Nat.le_of_lt hs)) ht

/-! ### Non-Degenerate Nonlinear 2-Layer Witness -/

private theorem frobNorm_one_fin3_le' : frobNorm (1 : Matrix (Fin 3) (Fin 3) ℝ) ≤ 2 := by
  refine (sq_le_sq₀ (frobNorm_nonneg _) (by norm_num)).mp ?_
  rw [frobNorm_sq_eq_sum]
  simp [Matrix.one_apply]
  norm_num

open scoped Matrix.Norms.Frobenius in
/-- Non-degenerate 2-layer (`K = 2`) nonlinear witness instantiating
`hasGradientAt_multilayerLossFin` and
`paramFrobNorm_multilayerGDIter_sub_le_of_isSpectralSparsifier` for `σ_k = Real.sin`,
`p_k = syntheticFilterPoly`, the 3-node combinatorial graph Laplacian witness pair
(`witnessLaplacian`, `witnessSparsifier`), and nonzero `X = Y = W_k^{(0)} = 1` over horizon
`T = 1`. -/
theorem witness_multilayer_training_stability :
    let d : ℕ → ℕ := fun _ ↦ 3
    let p : ℕ → Polynomial ℝ := fun _ ↦ syntheticFilterPoly
    let σ : ℕ → ℝ → ℝ := fun _ ↦ Real.sin
    let I : Matrix (Fin 3) (Fin 3) ℝ := 1
    let Θ₀ : ParamTuple d := fun _ ↦ 1
    let B_H := uniformHiddenBound 3 d p σ (fun _ ↦ 1) 2 1 5 2
    I ≠ 0 ∧ witnessLaplacian * I ≠ witnessSparsifier * I ∧
      HasGradientAt (multilayerLossFin d p σ 2 witnessLaplacian I I)
        (multilayerGradFin d p σ 2 witnessLaplacian I I (paramTupleToFin 2 Θ₀))
        (paramTupleToFin 2 Θ₀) ∧
      ∀ t ≤ 1,
        paramFrobNorm 2 (multilayerGDIter d p σ 2 witnessLaplacian I I (1 / 10 : ℝ) Θ₀ t -
            multilayerGDIter d p σ 2 witnessSparsifier I I (1 / 10 : ℝ) Θ₀ t) ≤
          multilayerTrainStabilityConst 3 d p σ (fun _ ↦ 1) (fun _ ↦ 1) 2 5 1 2 (1 / 10 : ℝ) 2 *
            (1 / 4 : ℝ) * ∑ j ∈ Finset.range t, (1 + (1 / 10 : ℝ) *
              multilayerGradLipThetaConst p (fun _ ↦ 1) (fun _ ↦ 1) 5 1 B_H 2 2) ^ j := by
  let d : ℕ → ℕ := fun _ ↦ 3
  let p : ℕ → Polynomial ℝ := fun _ ↦ syntheticFilterPoly
  let σ : ℕ → ℝ → ℝ := fun _ ↦ Real.sin
  let I : Matrix (Fin 3) (Fin 3) ℝ := 1
  let Θ₀ : ParamTuple d := fun _ ↦ 1
  have hI_ne : I ≠ 0 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp [I] at h00
  have hLI_ne : witnessLaplacian * I ≠ witnessSparsifier * I := by
    simpa [I, Matrix.mul_one] using witnessLaplacian_ne_witnessSparsifier
  have hsin_c1 : ∀ k < 2, ContDiff ℝ 1 (σ k) := fun _ _ ↦ Real.contDiff_sin.of_le le_top
  have hsin_bdd : ∀ k < 2, ∀ u : ℝ, |deriv (σ k) u| ≤ 1 := fun _ _ u ↦ by
    simp only [σ, Real.deriv_sin]
    exact Real.abs_cos_le_one u
  have hsin_lip : ∀ k < 2, ∀ u v : ℝ, |deriv (σ k) u - deriv (σ k) v| ≤ 1 * |u - v| :=
    fun _ _ u v ↦ by
      simp only [σ, Real.deriv_sin, one_mul]
      exact Real.abs_cos_sub_cos_le u v
  have hbdd : ∀ M s, s < 1 → ∀ k < 2,
      opNorm (multilayerGDIter d p σ 2 M I I (1 / 10 : ℝ) Θ₀ s k) ≤ 1 := by
    intro M s hs k _
    obtain rfl := Nat.lt_one_iff.mp hs
    simpa [Θ₀] using opNorm_one_le (n := Fin 3)
  refine ⟨hI_ne, hLI_ne,
    hasGradientAt_multilayerLossFin d p 2 (fun _ _ ↦ Real.differentiable_sin)
      witnessLaplacian I I (paramTupleToFin 2 Θ₀),
    fun t ht ↦ ?_⟩
  simpa only [Fintype.card_fin] using
    paramFrobNorm_multilayerGDIter_sub_le_of_isSpectralSparsifier (V := Fin 3) (d := d) p
      (σ := σ) (B_σ' := fun _ ↦ 1) (L_σ' := fun _ ↦ 1) (B_X := 2) (B_L := 5) (R := 1) (B_Y := 2)
      (η := 1 / 10) (ε := 1 / 4) (K := 2)
      hsin_c1 (fun _ _ ↦ zero_le_one) hsin_bdd (fun _ _ ↦ zero_le_one) hsin_lip
      zero_le_one (by norm_num) witnessLaplacian_posSemidef witness_isSpectralSparsifier
      opNorm_witnessLaplacian_le opNorm_witnessSparsifier_le
      frobNorm_one_fin3_le' frobNorm_one_fin3_le' Θ₀ (hbdd _) (hbdd _) ht

private theorem polyNormBound_syntheticFilterPoly_five' :
    polyNormBound syntheticFilterPoly 5 = 31 / 4 := by
  have hcoeff : ∀ r : ℕ, syntheticFilterPoly.coeff r =
      (if r = 0 then (1 : ℝ) else 0) - (3 / 5 : ℝ) * (if 1 = r then 1 else 0) +
        (3 / 20 : ℝ) * (if r = 2 then 1 else 0) := fun r ↦ by
    rw [syntheticFilterPoly_def]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
      Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]
  have hdeg : syntheticFilterPoly.natDegree = 2 := by
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_) (by rw [hcoeff 2]; norm_num)
    rw [hcoeff m]; simp [show m ≠ 0 by omega, show 1 ≠ m by omega, show m ≠ 2 by omega]
  rw [polyNormBound_def, hdeg, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    hcoeff 0, hcoeff 1, hcoeff 2]; norm_num

private theorem opNorm_multilayerGDIter_witness_le {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : opNorm M ≤ 5) {s k : ℕ} (hs : s ≤ 1) (hk : k < 2) :
    opNorm (multilayerGDIter (fun _ ↦ 3) (fun _ ↦ syntheticFilterPoly) (fun _ ↦ Real.sin)
      2 M (1 : Matrix (Fin 3) (Fin 3) ℝ) (1 : Matrix (Fin 3) (Fin 3) ℝ) (1 / 10 : ℝ)
      (fun _ ↦ 1) s k) ≤ 20000 := by
  let d : ℕ → ℕ := fun _ ↦ 3
  let p : ℕ → Polynomial ℝ := fun _ ↦ syntheticFilterPoly
  let σ : ℕ → ℝ → ℝ := fun _ ↦ Real.sin
  let Θ₀ : ParamTuple d := fun _ ↦ 1
  let I : Matrix (Fin 3) (Fin 3) ℝ := 1
  change opNorm (multilayerGDIter d p σ 2 M I I (1 / 10 : ℝ) Θ₀ s k) ≤ 20000
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with rfl | rfl
  · rw [multilayerGDIter_zero]; exact (opNorm_one_le (n := Fin 3)).trans (by norm_num)
  · rw [multilayerGDIter_succ, multilayerGDIter_zero]
    have hsin_c1 : ∀ j < 2, ContDiff ℝ 1 (σ j) := fun _ _ ↦ Real.contDiff_sin.of_le le_top
    have hsin_bdd : ∀ j < 2, ∀ u : ℝ, |deriv (σ j) u| ≤ 1 := fun _ _ u ↦ by
      simp only [σ, Real.deriv_sin]; exact Real.abs_cos_le_one u
    have hΘ₀ : ∀ j < 2, opNorm (Θ₀ j) ≤ 1 := fun _ _ ↦ by
      simpa [Θ₀] using opNorm_one_le (n := Fin 3)
    have hp : ∀ j, polyNormBound (p j) 5 = 31 / 4 :=
      fun _ ↦ polyNormBound_syntheticFilterPoly_five'
    have hBH_eq : uniformHiddenBound 3 d p σ (fun _ ↦ 1) 2 1 5 2 = 1101 / 8 := by
      rw [uniformHiddenBound_def, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one]
      simp only [hiddenFrobBound_zero, hiddenFrobBound_succ, hp, σ, Real.sin_zero]
      norm_num
    have hH : ∀ j ≤ 2, frobNorm (gnnHidden d p σ Θ₀ M I j) ≤ 1101 / 8 := by
      simpa only [Fintype.card_fin, hBH_eq] using
        frobNorm_gnnHidden_le_uniform (p := p) (X := I) hsin_c1 (fun _ _ ↦ zero_le_one) hsin_bdd
          hM frobNorm_one_fin3_le' zero_le_one hΘ₀
    have hS : ∀ j, opNorm (polyFilter (p j) M)ᵀ ≤ 31 / 4 := fun j ↦ by
      dsimp only [p]; rw [opNorm_transpose, ← polyNormBound_syntheticFilterPoly_five']
      exact opNorm_polyFilter_le syntheticFilterPoly hM
    have hΔ2 : frobNorm (gnnBackpropDelta d p σ Θ₀ 2 M I I 2) ≤ 1117 / 8 := by
      rw [gnnBackpropDelta_self, gnnFinal_def]
      exact (frobNorm_sub_le _ _).trans (by linarith [hH 2 le_rfl, frobNorm_one_fin3_le'])
    have hG1 : frobNorm (gnnBackpropDelta d p σ Θ₀ 2 M I I 2 ⊙
        (gnnPreactivation d p σ Θ₀ M I 1).map (deriv (σ 1))) ≤ 1117 / 8 := by
      refine (frobNorm_hadamard_le_of_abs_le _ _ zero_le_one fun _ _ ↦ ?_).trans
        (by linarith [hΔ2])
      simpa only [Matrix.map_apply] using hsin_bdd 1 (by norm_num) _
    have hgrad : frobNorm (multilayerGrad d p σ 2 M I I Θ₀ k) ≤ 150000 := by
      rcases show k = 0 ∨ k = 1 by omega with rfl | rfl
      · have hΘ1T : opNorm (Θ₀ 1)ᵀ ≤ 1 := by
          rw [opNorm_transpose]; exact hΘ₀ 1 (by norm_num)
        have hΔ1 : frobNorm (gnnBackpropDelta d p σ Θ₀ 2 M I I 1) ≤ (31 / 4) * (1117 / 8) := by
          rw [gnnBackpropDelta_of_lt d p σ Θ₀ 2 M I I (by norm_num), ← Matrix.mul_assoc]
          simpa only [mul_one] using frobNorm_mul3_op_frob_op (hS 1) hG1 hΘ1T
        have hG0 : frobNorm (gnnBackpropDelta d p σ Θ₀ 2 M I I 1 ⊙
            (gnnPreactivation d p σ Θ₀ M I 0).map (deriv (σ 0))) ≤ (31 / 4) * (1117 / 8) := by
          refine (frobNorm_hadamard_le_of_abs_le _ _ zero_le_one fun _ _ ↦ ?_).trans
            (by linarith [hΔ1])
          simpa only [Matrix.map_apply] using hsin_bdd 0 (by norm_num) _
        have hH0T : frobNorm (gnnHidden d p σ Θ₀ M I 0)ᵀ ≤ 2 := by
          rw [frobNorm_transpose, gnnHidden_zero]; exact frobNorm_one_fin3_le'
        rw [multilayerGrad_apply_of_lt d p σ 2 M I I Θ₀ (by norm_num)]
        exact (frobNorm_mul3_frob_op_frob hH0T (hS 0) hG0).trans (by norm_num)
      · have hH1T : frobNorm (gnnHidden d p σ Θ₀ M I 1)ᵀ ≤ 1101 / 8 := by
          rw [frobNorm_transpose]; exact hH 1 (by norm_num)
        rw [multilayerGrad_apply_of_lt d p σ 2 M I I Θ₀ (by norm_num)]
        exact (frobNorm_mul3_frob_op_frob hH1T (hS 1) hG1).trans (by norm_num)
    have hstep : opNorm (((1 / 10 : ℝ) • multilayerGrad d p σ 2 M I I Θ₀) k) ≤ 15000 := by
      rw [Pi.smul_apply, opNorm_smul, abs_of_nonneg (by norm_num)]
      exact (mul_le_mul_of_nonneg_left ((opNorm_le_frobNorm _).trans hgrad) (by norm_num)).trans
        (by norm_num)
    exact (opNorm_sub_le _ _).trans (by linarith [hΘ₀ k hk])

private theorem polyFilter_witnessLaplacian_eq' :
    polyFilter syntheticFilterPoly witnessLaplacian =
      Matrix.of ![![(7 / 10 : ℝ), 3 / 20, 3 / 20],
        ![3 / 20, 7 / 10, 3 / 20], ![3 / 20, 3 / 20, 7 / 10]] := by
  rw [polyFilter_syntheticFilterPoly, witnessLaplacian_eq, sq]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num

private theorem polyFilter_witnessSparsifier_eq' :
    polyFilter syntheticFilterPoly witnessSparsifier =
      Matrix.of ![![(127 / 160 : ℝ), 21 / 320, 9 / 64],
        ![21 / 320, 23 / 32, 69 / 320], ![9 / 64, 69 / 320, 103 / 160]] := by
  rw [polyFilter_syntheticFilterPoly, witnessSparsifier_eq, sq]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num

private theorem sin_bounds_of_mem_Icc {a x b : ℝ}
    (ha : 0 ≤ a) (hax : a ≤ x) (hxb : x ≤ b) (hb : b ≤ 1) :
    a - a ^ 3 / 6 ≤ Real.sin x ∧ Real.sin x ≤ b - b ^ 3 / 6 + b ^ 5 / 100 := by
  have hsb := abs_sub_le_iff.mp
    (Real.sin_bound (x := b) (by rw [abs_of_nonneg (by linarith)]; exact hb))
  rw [abs_of_nonneg (by linarith)] at hsb
  exact ⟨(Real.sin_ge_sub_cube ha).trans (Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.two_le_pi]) (by linarith [Real.two_le_pi]) hax),
    (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.two_le_pi])
      (by linarith [Real.two_le_pi]) hxb).trans (by linarith [hsb.1])⟩

private theorem cos_bounds_of_mem_Icc {a x b : ℝ}
    (ha : 0 ≤ a) (hax : a ≤ x) (hxb : x ≤ b) (hb : b ≤ 1) :
    1 - b ^ 2 / 2 ≤ Real.cos x ∧ Real.cos x ≤ 1 - a ^ 2 / 2 + a ^ 4 * (5 / 96) := by
  have hca := abs_sub_le_iff.mp
    (Real.cos_bound (x := a) (by rw [abs_of_nonneg ha]; linarith))
  rw [abs_of_nonneg ha] at hca
  exact ⟨Real.one_sub_sq_div_two_le_cos.trans (Real.cos_le_cos_of_nonneg_of_le_pi
      (by linarith) (by linarith [Real.two_le_pi]) hxb),
    (Real.cos_le_cos_of_nonneg_of_le_pi ha (by linarith [Real.two_le_pi]) hax).trans
      (by linarith [hca.1])⟩

private theorem sin_mem_Icc_pt (c lo hi : ℝ) (hc : 0 ≤ c ∧ c ≤ 1)
    (hb : lo ≤ c - c ^ 3 / 6 ∧ c - c ^ 3 / 6 + c ^ 5 / 100 ≤ hi) :
    lo ≤ Real.sin c ∧ Real.sin c ≤ hi :=
  let hs := sin_bounds_of_mem_Icc hc.1 le_rfl le_rfl hc.2; ⟨hb.1.trans hs.1, hs.2.trans hb.2⟩

private theorem sin_mul_cos_ge_of_mem_Icc (lo : ℝ) {a x b : ℝ} (ha : 0 ≤ a) (hax : a ≤ x)
    (hxb : x ≤ b) (hb : b ≤ 1) (hlo : lo ≤ (a - a ^ 3 / 6) * (1 - b ^ 2 / 2)) :
    lo ≤ Real.sin x * Real.cos x := by
  have hs := (sin_bounds_of_mem_Icc ha hax hxb hb).1
  have hc := (cos_bounds_of_mem_Icc ha hax hxb hb).1
  have ha0 : 0 ≤ a - a ^ 3 / 6 := by nlinarith [show a ^ 2 ≤ 1 by nlinarith]
  have hb0 : 0 ≤ 1 - b ^ 2 / 2 := by nlinarith [show b ^ 2 ≤ 1 by nlinarith]
  exact hlo.trans (mul_le_mul hs hc hb0 (ha0.trans hs))

private theorem sin_mul_cos_le_of_mem_Icc (hi : ℝ) {a x b : ℝ} (ha : 0 ≤ a) (hax : a ≤ x)
    (hxb : x ≤ b) (hb : b ≤ 1)
    (hhi : (b - b ^ 3 / 6 + b ^ 5 / 100) * (1 - a ^ 2 / 2 + a ^ 4 * (5 / 96)) ≤ hi) :
    0 ≤ Real.sin x * Real.cos x ∧ Real.sin x * Real.cos x ≤ hi := by
  have hs := sin_bounds_of_mem_Icc ha hax hxb hb
  have hc := cos_bounds_of_mem_Icc ha hax hxb hb
  have ha0 : 0 ≤ a - a ^ 3 / 6 := by nlinarith [show a ^ 2 ≤ 1 by nlinarith]
  have hb0 : 0 ≤ 1 - b ^ 2 / 2 := by nlinarith [show b ^ 2 ≤ 1 by nlinarith]
  exact ⟨mul_nonneg (ha0.trans hs.1) (hb0.trans hc.1),
    (mul_le_mul hs.2 hc.2 (hb0.trans hc.1) (by linarith)).trans hhi⟩

private theorem sin_sub_one_mul_cos_ge_of_mem_Icc (lo : ℝ) {a x b : ℝ} (ha : 0 ≤ a) (hax : a ≤ x)
    (hxb : x ≤ b) (hb : b ≤ 1)
    (hlo : lo ≤ (a - a ^ 3 / 6 - 1) * (1 - a ^ 2 / 2 + a ^ 4 * (5 / 96))) :
    lo ≤ (Real.sin x - 1) * Real.cos x := by
  have hs := sin_bounds_of_mem_Icc ha hax hxb hb
  have hc := cos_bounds_of_mem_Icc ha hax hxb hb
  have hb0 : 0 ≤ b := ha.trans (hax.trans hxb)
  have hb3 : 0 ≤ b ^ 3 := pow_nonneg hb0 3
  have hb5 : b ^ 5 ≤ b ^ 3 := by nlinarith [show b ^ 2 ≤ 1 by nlinarith]
  have hD0 : 0 ≤ 1 - a ^ 2 / 2 + a ^ 4 * (5 / 96) := by
    nlinarith [show a ^ 2 ≤ 1 by nlinarith, pow_nonneg ha 4]
  exact hlo.trans ((mul_le_mul_of_nonneg_right (sub_le_sub_right hs.1 1) hD0).trans
    (mul_le_mul_of_nonpos_left hc.2 (by linarith [hs.2, hb, hb3, hb5])))

private theorem sin_sub_one_mul_cos_le_of_mem_Icc (hi : ℝ) {a x b : ℝ} (ha : 0 ≤ a) (hax : a ≤ x)
    (hxb : x ≤ b) (hb : b ≤ 1)
    (hhi : (b - b ^ 3 / 6 + b ^ 5 / 100 - 1) * (1 - b ^ 2 / 2) ≤ hi) :
    (Real.sin x - 1) * Real.cos x ≤ hi := by
  have hs := sin_bounds_of_mem_Icc ha hax hxb hb
  have hc := cos_bounds_of_mem_Icc ha hax hxb hb
  have hb0 : 0 ≤ b := ha.trans (hax.trans hxb)
  have hb2 : b ^ 2 ≤ 1 := by nlinarith
  have hb3 : 0 ≤ b ^ 3 := pow_nonneg hb0 3
  have hb5 : b ^ 5 ≤ b ^ 3 := by nlinarith
  have hc0 : 0 ≤ Real.cos x := (by nlinarith : 0 ≤ 1 - b ^ 2 / 2).trans hc.1
  exact ((mul_le_mul_of_nonneg_right (sub_le_sub_right hs.2 1) hc0).trans
    (mul_le_mul_of_nonpos_left hc.1 (by linarith [hb, hb3, hb5]))).trans hhi

private theorem multilayerGrad_witness_block1_apply (M : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    let S := polyFilter syntheticFilterPoly M
    let U := S * S.map Real.sin
    multilayerGrad (fun _ ↦ 3) (fun _ ↦ syntheticFilterPoly) (fun _ ↦ Real.sin)
        2 M 1 1 (fun _ ↦ 1) 1 i j =
      ∑ r : Fin 3, U r i * ((Real.sin (U r j) - (1 : Matrix (Fin 3) (Fin 3) ℝ) r j) *
        Real.cos (U r j)) := by
  dsimp only
  rw [multilayerGrad_apply_of_lt _ _ _ _ _ _ _ _ (by norm_num)]
  simp only [gnnHidden_succ, gnnHidden_zero, gnnPreactivation_def, gnnBackpropDelta_self,
    gnnFinal_def, Matrix.mul_one, ← Matrix.transpose_mul, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.hadamard_apply, Matrix.sub_apply, Matrix.map_apply, Real.deriv_sin]

private theorem multilayerGDIter_witness_one_ne :
    multilayerGDIter (fun _ ↦ 3) (fun _ ↦ syntheticFilterPoly) (fun _ ↦ Real.sin)
        2 witnessLaplacian (1 : Matrix (Fin 3) (Fin 3) ℝ) (1 : Matrix (Fin 3) (Fin 3) ℝ)
        (1 / 10 : ℝ) (fun _ ↦ 1) 1 ≠
      multilayerGDIter (fun _ ↦ 3) (fun _ ↦ syntheticFilterPoly) (fun _ ↦ Real.sin)
        2 witnessSparsifier (1 : Matrix (Fin 3) (Fin 3) ℝ) (1 : Matrix (Fin 3) (Fin 3) ℝ)
        (1 / 10 : ℝ) (fun _ ↦ 1) 1 := by
  have hL_grad : (19 / 500 : ℝ) ≤ multilayerGrad (fun _ ↦ 3) (fun _ ↦ syntheticFilterPoly)
      (fun _ ↦ Real.sin) 2 witnessLaplacian 1 1 (fun _ ↦ 1) 1 1 2 := by
    rw [multilayerGrad_witness_block1_apply, Fin.sum_univ_three]
    set S := polyFilter syntheticFilterPoly witnessLaplacian
    set U := S * S.map Real.sin
    have hU_eq (a b : Fin 3) : U a b =
        S a 0 * Real.sin (S 0 b) + S a 1 * Real.sin (S 1 b) + S a 2 * Real.sin (S 2 b) := by
      simp [U, Matrix.mul_apply, Fin.sum_univ_three]
    have hS : S = Matrix.of ![![(7 / 10 : ℝ), 3 / 20, 3 / 20],
        ![3 / 20, 7 / 10, 3 / 20], ![3 / 20, 3 / 20, 7 / 10]] := polyFilter_witnessLaplacian_eq'
    have hs7 := sin_mem_Icc_pt (7 / 10) (16 / 25) (129 / 200) (by norm_num) (by norm_num)
    have hs3 := sin_mem_Icc_pt (3 / 20) (29 / 200) (3 / 20) (by norm_num) (by norm_num)
    have hU02 : U 0 2 = (3 / 20 : ℝ) * Real.sin (7 / 10) + (17 / 20) * Real.sin (3 / 20) := by
      rw [hU_eq, hS]; simp; ring
    have hU11 : U 1 1 = (7 / 10 : ℝ) * Real.sin (7 / 10) + (3 / 10) * Real.sin (3 / 20) := by
      rw [hU_eq, hS]; simp; ring
    have hU_sym : U 0 1 = U 0 2 ∧ U 1 2 = U 0 2 ∧ U 2 1 = U 0 2 ∧ U 2 2 = U 1 1 := by
      simp only [hU_eq, hS, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, of_apply, cons_val',
        cons_val_zero, cons_val_fin_one, cons_val_one, cons_val, add_left_inj]
      exact ⟨by ring, by ring, by ring, by ring⟩
    have huo : 43 / 200 ≤ U 0 2 ∧ U 0 2 ≤ 9 / 40 := by rw [hU02]; constructor <;> linarith
    have hud : 49 / 100 ≤ U 1 1 ∧ U 1 1 ≤ 1 / 2 := by rw [hU11]; constructor <;> linarith
    have hgo := sin_mul_cos_ge_of_mem_Icc (41 / 200) (by norm_num) huo.1 huo.2 (by norm_num)
      (by norm_num)
    have hgd := sin_sub_one_mul_cos_ge_of_mem_Icc (-47 / 100) (by norm_num) hud.1 hud.2
      (by norm_num) (by norm_num)
    rw [hU_sym.1, hU_sym.2.1, hU_sym.2.2.1, hU_sym.2.2.2]
    simp only [Matrix.one_apply]; norm_num [Fin.ext_iff]; nlinarith
  have hLt_grad : multilayerGrad (fun _ ↦ 3) (fun _ ↦ syntheticFilterPoly) (fun _ ↦ Real.sin)
      2 witnessSparsifier 1 1 (fun _ ↦ 1) 1 1 2 ≤ (7 / 200 : ℝ) := by
    rw [multilayerGrad_witness_block1_apply, Fin.sum_univ_three]
    set S := polyFilter syntheticFilterPoly witnessSparsifier
    set U := S * S.map Real.sin
    have hU_eq (a b : Fin 3) : U a b =
        S a 0 * Real.sin (S 0 b) + S a 1 * Real.sin (S 1 b) + S a 2 * Real.sin (S 2 b) := by
      simp [U, Matrix.mul_apply, Fin.sum_univ_three]
    have hS : S = Matrix.of ![![(127 / 160 : ℝ), 21 / 320, 9 / 64],
        ![21 / 320, 23 / 32, 69 / 320], ![9 / 64, 69 / 320, 103 / 160]] :=
      polyFilter_witnessSparsifier_eq'
    have hs01 := sin_mem_Icc_pt (21 / 320) (13 / 200) (7 / 100) (by norm_num) (by norm_num)
    have hs02 := sin_mem_Icc_pt (9 / 64) (7 / 50) (29 / 200) (by norm_num) (by norm_num)
    have hs11 := sin_mem_Icc_pt (23 / 32) (131 / 200) (33 / 50) (by norm_num) (by norm_num)
    have hs12 := sin_mem_Icc_pt (69 / 320) (21 / 100) (43 / 200) (by norm_num) (by norm_num)
    have hs22 := sin_mem_Icc_pt (103 / 160) (119 / 200) (121 / 200) (by norm_num) (by norm_num)
    have hU01 : 0 ≤ U 0 1 ∧ U 0 1 ≤ 13 / 100 := by rw [hU_eq, hS]; simp; constructor <;> linarith
    have hU11 : 0 ≤ U 1 1 ∧ U 1 1 ≤ 53 / 100 := by rw [hU_eq, hS]; simp; constructor <;> linarith
    have hU21 : 57 / 200 ≤ U 2 1 := by rw [hU_eq, hS]; simp; linarith
    have hU02 : 41 / 200 ≤ U 0 2 ∧ U 0 2 ≤ 43 / 200 := by
      rw [hU_eq, hS]; simp; constructor <;> linarith
    have hU12 : 57 / 200 ≤ U 1 2 ∧ U 1 2 ≤ 59 / 200 := by
      rw [hU_eq, hS]; simp; constructor <;> linarith
    have hU22 : 89 / 200 ≤ U 2 2 ∧ U 2 2 ≤ 23 / 50 := by
      rw [hU_eq, hS]; simp; constructor <;> linarith
    have hg02 := sin_mul_cos_le_of_mem_Icc (21 / 100) (by norm_num) hU02.1 hU02.2 (by norm_num)
      (by norm_num)
    have hg12 := sin_mul_cos_le_of_mem_Icc (7 / 25) (by norm_num) hU12.1 hU12.2 (by norm_num)
      (by norm_num)
    have hg22 := sin_sub_one_mul_cos_le_of_mem_Icc (-99 / 200) (by norm_num) hU22.1 hU22.2
      (by norm_num) (by norm_num)
    simp only [Matrix.one_apply]; norm_num [Fin.ext_iff]; nlinarith
  intro hEq
  have h112 := congrFun (congrFun (congrFun hEq 1) 1) 2
  rw [multilayerGDIter_succ, multilayerGDIter_zero, multilayerGDIter_succ,
    multilayerGDIter_zero] at h112
  simp only [Pi.sub_apply, Pi.smul_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h112
  linarith

/-- Non-degenerate 2-layer (`K = 2`) trajectory witness at `T = 1` with `R = 20000`:
proves uniform iterate boundedness (`opNorm ≤ 20000`) for `s ≤ 1`, trajectory separation at
`t = 1`, and directly instantiates `multilayer_training_stability` at `T = 1` (one-step
recurrence plus intermediate and final unrolled bounds). -/
theorem witness_multilayer_training_stability_traj :
    let d : ℕ → ℕ := fun _ ↦ 3
    let p : ℕ → Polynomial ℝ := fun _ ↦ syntheticFilterPoly
    let σ : ℕ → ℝ → ℝ := fun _ ↦ Real.sin
    let I : Matrix (Fin 3) (Fin 3) ℝ := 1
    let Θ₀ : ParamTuple d := fun _ ↦ 1
    I ≠ 0 ∧ witnessLaplacian * I ≠ witnessSparsifier * I ∧
      (∀ M : Matrix (Fin 3) (Fin 3) ℝ, opNorm M ≤ 5 →
        ∀ s ≤ 1, ∀ k < 2,
          opNorm (multilayerGDIter d p σ 2 M I I (1 / 10 : ℝ) Θ₀ s k) ≤ 20000) ∧
      multilayerGDIter d p σ 2 witnessLaplacian I I (1 / 10 : ℝ) Θ₀ 1 ≠
        multilayerGDIter d p σ 2 witnessSparsifier I I (1 / 10 : ℝ) Θ₀ 1 ∧
      ∃ L_Θ > 0, ∃ L_S > 0, ∃ C_train ≥ 0,
        (∀ t ≤ 1,
          paramFrobNorm 2 (multilayerGDIter d p σ 2 witnessLaplacian I I (1 / 10 : ℝ) Θ₀ (t + 1) -
              multilayerGDIter d p σ 2 witnessSparsifier I I (1 / 10 : ℝ) Θ₀ (t + 1)) ≤
            (1 + (1 / 10 : ℝ) * L_Θ) *
              paramFrobNorm 2 (multilayerGDIter d p σ 2 witnessLaplacian I I (1 / 10 : ℝ) Θ₀ t -
                multilayerGDIter d p σ 2 witnessSparsifier I I (1 / 10 : ℝ) Θ₀ t) +
              (1 / 10 : ℝ) * L_S *
                ∑ k ∈ Finset.range 2,
                  opNorm (polyFilter (p k) witnessLaplacian -
                    polyFilter (p k) witnessSparsifier)) ∧
        (∀ t ≤ 1,
          paramFrobNorm 2 (multilayerGDIter d p σ 2 witnessLaplacian I I (1 / 10 : ℝ) Θ₀ t -
              multilayerGDIter d p σ 2 witnessSparsifier I I (1 / 10 : ℝ) Θ₀ t) ≤
            (1 / 10 : ℝ) * L_S * (∑ k ∈ Finset.range 2, polyStabilityConst (p k) 5) *
              (1 / 4 : ℝ) * ∑ j ∈ Finset.range t, (1 + (1 / 10 : ℝ) * L_Θ) ^ j ∧
          (1 / 10 : ℝ) * L_S * (∑ k ∈ Finset.range 2, polyStabilityConst (p k) 5) *
              (1 / 4 : ℝ) * ∑ j ∈ Finset.range t, (1 + (1 / 10 : ℝ) * L_Θ) ^ j ≤
            C_train * (1 / 4 : ℝ) * ∑ j ∈ Finset.range t, (1 + (1 / 10 : ℝ) * L_Θ) ^ j) := by
  intro d p σ I Θ₀
  have hbdd : ∀ M : Matrix (Fin 3) (Fin 3) ℝ, opNorm M ≤ 5 →
      ∀ s ≤ 1, ∀ k < 2, opNorm (multilayerGDIter d p σ 2 M I I (1 / 10 : ℝ) Θ₀ s k) ≤ 20000 :=
    fun M hM s hs k hk ↦ opNorm_multilayerGDIter_witness_le hM hs hk
  obtain ⟨L_Θ, hLΘ, L_S, hLS, C_train, hC, hstab⟩ :=
    multilayer_training_stability (V := Fin 3) (d := d) p (σ := σ)
      (B_σ' := fun _ ↦ 1) (L_σ' := fun _ ↦ 1) (B_X := 2) (B_Y := 2) (B_L := 5)
      (R := 20000) (η := 1 / 10) (K := 2) (fun _ _ ↦ Real.contDiff_sin.of_le le_top)
      (fun _ _ ↦ zero_le_one)
      (fun _ _ u ↦ by simp only [σ, Real.deriv_sin]; exact Real.abs_cos_le_one u)
      (fun _ _ ↦ zero_le_one)
      (fun _ _ u v ↦ by simp only [σ, Real.deriv_sin, one_mul]; exact Real.abs_cos_sub_cos_le u v)
      (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hrec, hunroll⟩ := hstab (L := witnessLaplacian) (Ltilde := witnessSparsifier)
    (ε := (1 / 4 : ℝ)) (X := I) (Y := I) Θ₀ (T := 1)
    witnessLaplacian_posSemidef witness_isSpectralSparsifier opNorm_witnessLaplacian_le
    opNorm_witnessSparsifier_le frobNorm_one_fin3_le' frobNorm_one_fin3_le'
    (hbdd witnessLaplacian opNorm_witnessLaplacian_le)
    (hbdd witnessSparsifier opNorm_witnessSparsifier_le)
  exact ⟨fun h ↦ by
      have h00 : (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 0 = 0 := congrFun (congrFun h 0) 0
      simp at h00,
    by simpa [I, Matrix.mul_one] using witnessLaplacian_ne_witnessSparsifier,
    hbdd, multilayerGDIter_witness_one_ne, L_Θ, hLΘ, L_S, hLS, C_train, hC, hrec, hunroll⟩

end Papers.arxiv_2605_01136
