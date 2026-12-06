module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gengze Xu, Anxin Guo, Yifei Hu, Xiangyu Wu,
   Yong Liu, Ziqiao Wang, "Learning Rules, Memorizing Facts: An Information-Theoretic View of
   Hallucination", arXiv:2610.16233 (v1), https://arxiv.org/abs/2610.16233v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_16233.GeneralizationRisks

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Uniform

/-!
# Random-Coordinate Weighted JS Divergence and Generalization Bounds

This module re-exports `GeneralizationRisks` and formalizes the random-coordinate conditional
mutual information $I(U; T \mid \tilde Z, J)$, its coordinatewise average identity, the conditional
expected risk identities $\mathbb E[\hat L_n] = \mathbb E[T \mid U = 1]$ and
$\mathbb E[\hat L_m] = \mathbb E[T \mid U = 0]$ on the product space with an independent uniform
coordinate $J \sim \mathrm{Unif}([N])$, the full weighted Jensen–Shannon mutual-information chain,
and the resulting square-root generalization bound for *Learning Rules, Memorizing Facts: An
Information-Theoretic View of Hallucination* (`arXiv:2610.16233v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_16233.randomCoordinateCMI`,
  `Papers.arxiv_2610_16233.randomCoordinateCMIReal`,
  `Papers.arxiv_2610_16233.randomCoordinateCMI_eq_average`,
  `Papers.arxiv_2610_16233.randomCoordinateCMIReal_eq_average`,
  `Papers.arxiv_2610_16233.randomCoordinateCMIReal_le_log_two`:
  random-coordinate selector CMI $I(U; T \mid \tilde Z, J)$, coordinatewise average decomposition
  $\frac{1}{N} \sum_{j=1}^N I(U_j; T_j \mid \tilde Z)$, and $\log 2$ binary-alphabet upper bound.
* `Papers.arxiv_2610_16233.integral_empiricalRisk_eq_cond_prod`,
  `Papers.arxiv_2610_16233.integral_heldOutRisk_eq_cond_prod`,
  `Papers.arxiv_2610_16233.binaryWeightedJSDiv_expectedRisks_le_condMutualInfoRV_coord`,
  `Papers.arxiv_2610_16233.randomCoordinateBound_full`,
  `Papers.arxiv_2610_16233.randomCoordinateBound_full_supersample`:
  exact conditional-expectation representations of $\mathbb E[\hat L_n]$ and $\mathbb E[\hat L_m]$
  on `P.prod (uniformOn Set.univ)`, coordinatewise binary weighted JS contraction, and the full
  four-part chain
  $d_{\mathrm{JS},\rho}(\mathbb E[\hat L_n], \mathbb E[\hat L_m]) \le I(U; T)
  \le I(U; T \mid \tilde Z, J) = \frac{1}{N}\sum_{j=1}^N I(U_j; T_j \mid \tilde Z)$ together with
  the square-root generalization bound.
* `Papers.arxiv_2610_16233.abs_expectedGenErrorRV_le_sqrt_randomCoordinate`,
  `Papers.arxiv_2610_16233.abs_expectedGenError_supersample_le_sqrt_randomCoordinate`,
  `Papers.arxiv_2610_16233.indepFun_selector_supersampleMeasure`,
  `Papers.arxiv_2610_16233.map_selector_supersampleMeasure`:
  random-coordinate square-root generalization bounds on arbitrary joint spaces and on the
  canonical `supersampleMeasure`.

## Source correspondence

* `CMI_framework.tex`:
  `abs_expectedGenErrorRV_le_sqrt_randomCoordinate`,
  `abs_expectedGenError_supersample_le_sqrt_randomCoordinate`.
* `Appendix.tex` (Theorem D.1, Lines 130–217):
  `integral_empiricalRisk_eq_cond_prod`, `integral_heldOutRisk_eq_cond_prod`,
  `binaryWeightedJSDiv_expectedRisks_le_condMutualInfoRV_coord`,
  `randomCoordinateCMI_eq_average`, `randomCoordinateCMIReal_eq_average`,
  `randomCoordinateBound_full`, `randomCoordinateBound_full_supersample`.

## Formalization Notes

None.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2610_16233

/-! ### 1. Random-coordinate CMI and coordinatewise average decomposition -/

section RandomCoordinateCMI

variable {Ω W Z E : Type*} [MeasurableSpace Ω] [MeasurableSpace W] [MeasurableSpace Z]

private lemma isProbabilityMeasure_uniformOn_univ (N : ℕ) [NeZero N] :
    IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin N))) :=
  isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

/-- Random-coordinate selector-density CMI: $I_P(U_J; T_J \mid \tilde Z, J)$, where
$J \sim \mathrm{Unif}([N])$ is drawn independently of $(\tilde Z, K, W)$ on `Ω × Fin N`,
$U_J = \mathbf{1}\{J \in K\}$, and $T_J = q(W, \tilde Z_J)$. -/
@[nolint defsWithUnderscore]
noncomputable def randomCoordinateCMI {N n : ℕ} [NeZero N]
    [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    (q : W → Z → E) (W_rv : Ω → W) (U_rv : Ω → Selector N n) (Z_tilde : Ω → (Fin N → Z))
    (P : Measure Ω) [IsFiniteMeasure P] : ℝ≥0∞ :=
  let _ : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin N))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  condMutualInfoRV
    (fun ωj : Ω × Fin N ↦ membershipIndicator ωj.2 (U_rv ωj.1))
    (fun ωj : Ω × Fin N ↦ q (W_rv ωj.1) (Z_tilde ωj.1 ωj.2))
    (fun ωj : Ω × Fin N ↦ (Z_tilde ωj.1, ωj.2))
    (P.prod (uniformOn (Set.univ : Set (Fin N))))

omit [MeasurableSpace W] in
/-- Definitional unfolding of `randomCoordinateCMI`. -/
theorem randomCoordinateCMI_def {N n : ℕ} [NeZero N]
    [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    (q : W → Z → E) (W_rv : Ω → W) (U_rv : Ω → Selector N n) (Z_tilde : Ω → (Fin N → Z))
    (P : Measure Ω) [IsFiniteMeasure P] :
    randomCoordinateCMI q W_rv U_rv Z_tilde P =
      let _ : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin N))) :=
        isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
      condMutualInfoRV
        (fun ωj : Ω × Fin N ↦ membershipIndicator ωj.2 (U_rv ωj.1))
        (fun ωj : Ω × Fin N ↦ q (W_rv ωj.1) (Z_tilde ωj.1 ωj.2))
        (fun ωj : Ω × Fin N ↦ (Z_tilde ωj.1, ωj.2))
        (P.prod (uniformOn (Set.univ : Set (Fin N)))) := by rfl

/-- Real-valued random-coordinate CMI `(randomCoordinateCMI q W_rv U_rv Z_tilde P).toReal`. -/
@[nolint defsWithUnderscore]
noncomputable def randomCoordinateCMIReal {N n : ℕ} [NeZero N]
    [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    (q : W → Z → E) (W_rv : Ω → W) (U_rv : Ω → Selector N n) (Z_tilde : Ω → (Fin N → Z))
    (P : Measure Ω) [IsFiniteMeasure P] : ℝ :=
  (randomCoordinateCMI q W_rv U_rv Z_tilde P).toReal

omit [MeasurableSpace W] in
/-- Definitional unfolding of `randomCoordinateCMIReal`. -/
theorem randomCoordinateCMIReal_def {N n : ℕ} [NeZero N]
    [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    (q : W → Z → E) (W_rv : Ω → W) (U_rv : Ω → Selector N n) (Z_tilde : Ω → (Fin N → Z))
    (P : Measure Ω) [IsFiniteMeasure P] :
    randomCoordinateCMIReal q W_rv U_rv Z_tilde P =
      (randomCoordinateCMI q W_rv U_rv Z_tilde P).toReal := by rfl

omit [MeasurableSpace W] in
/-- Nonnegativity of `randomCoordinateCMIReal`. -/
theorem randomCoordinateCMIReal_nonneg {N n : ℕ} [NeZero N]
    [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    (q : W → Z → E) (W_rv : Ω → W) (U_rv : Ω → Selector N n) (Z_tilde : Ω → (Fin N → Z))
    (P : Measure Ω) [IsFiniteMeasure P] :
    0 ≤ randomCoordinateCMIReal q W_rv U_rv Z_tilde P := ENNReal.toReal_nonneg

private lemma aemeasurable_membership_prod {N n : ℕ} [NeZero N]
    {P : Measure Ω} {U_rv : Ω → Selector N n} (hU : AEMeasurable U_rv P) :
    let _ : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin N))) :=
      isProbabilityMeasure_uniformOn_univ N
    AEMeasurable (fun ωj : Ω × Fin N ↦ membershipIndicator ωj.2 (U_rv ωj.1))
      (P.prod (uniformOn (Set.univ : Set (Fin N)))) := by
  let _ : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin N))) :=
    isProbabilityMeasure_uniformOn_univ N
  have hm_pair : AEMeasurable (fun ωj : Ω × Fin N ↦ (U_rv ωj.1, ωj.2))
      (P.prod (uniformOn (Set.univ : Set (Fin N)))) :=
    (hU.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
      measurable_snd.aemeasurable
  exact (measurable_of_countable
    (fun p : Selector N n × Fin N ↦ membershipIndicator p.2 p.1)).comp_aemeasurable hm_pair

private lemma aemeasurable_eval_prod {N : ℕ} [NeZero N] [MeasurableSpace E]
    {q : W → Z → E} (hq : Measurable (Function.uncurry q))
    {P : Measure Ω}
    {W_rv : Ω → W} (hW : AEMeasurable W_rv P)
    {Z_tilde : Ω → (Fin N → Z)} (hZ : AEMeasurable Z_tilde P) :
    let _ : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin N))) :=
      isProbabilityMeasure_uniformOn_univ N
    AEMeasurable (fun ωj : Ω × Fin N ↦ q (W_rv ωj.1) (Z_tilde ωj.1 ωj.2))
      (P.prod (uniformOn (Set.univ : Set (Fin N)))) := by
  let μJ : Measure (Fin N) := uniformOn (Set.univ : Set (Fin N))
  let _ : IsProbabilityMeasure μJ := isProbabilityMeasure_uniformOn_univ N
  have hm_W : AEMeasurable (fun ωj : Ω × Fin N ↦ W_rv ωj.1) (P.prod μJ) :=
    hW.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hm_Z : AEMeasurable (fun ωj : Ω × Fin N ↦ Z_tilde ωj.1) (P.prod μJ) :=
    hZ.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hev : Measurable (fun p : (Fin N → Z) × Fin N ↦ p.1 p.2) :=
    measurable_from_prod_countable_left (fun j ↦ measurable_pi_apply j)
  have hm_Zi : AEMeasurable (fun ωj : Ω × Fin N ↦ Z_tilde ωj.1 ωj.2) (P.prod μJ) :=
    hev.comp_aemeasurable (hm_Z.prodMk measurable_snd.aemeasurable)
  exact hq.comp_aemeasurable (hm_W.prodMk hm_Zi)

private lemma condDistrib_prod_uniform_ae_eq {E₀ : Type*} {N : ℕ} [NeZero N]
    [MeasurableSpace E₀] [StandardBorelSpace E₀] [Nonempty E₀]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Z_tilde : Ω → (Fin N → Z)} (hZ : AEMeasurable Z_tilde P)
    {Y : Fin N → Ω → E₀} (hY : ∀ j, AEMeasurable (fun ω ↦ Y j ω) P)
    (hYp : AEMeasurable (fun ωj : Ω × Fin N ↦ Y ωj.2 ωj.1)
      (P.prod (uniformOn (Set.univ : Set (Fin N))))) (j : Fin N) :
    ∀ᵐ z ∂(P.map Z_tilde),
      condDistrib (fun ωj : Ω × Fin N ↦ Y ωj.2 ωj.1)
        (fun ωj : Ω × Fin N ↦ (Z_tilde ωj.1, ωj.2))
        (P.prod (uniformOn (Set.univ : Set (Fin N)))) (z, j) =
        condDistrib (fun ω ↦ Y j ω) Z_tilde P z := by
  let μJ : Measure (Fin N) := uniformOn (Set.univ : Set (Fin N))
  have : IsProbabilityMeasure μJ := isProbabilityMeasure_uniformOn_univ N
  let P' : Measure (Ω × Fin N) := P.prod μJ
  let ZJ : Ω × Fin N → (Fin N → Z) × Fin N := fun ωj ↦ (Z_tilde ωj.1, ωj.2)
  let Y' : Ω × Fin N → E₀ := fun ωj ↦ Y ωj.2 ωj.1
  have hZJ_prod : AEMeasurable ZJ P' :=
    (hZ.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
      measurable_snd.aemeasurable
  have hmap_ZJ : P'.map ZJ = (P.map Z_tilde).prod μJ := by
    change P'.map (Prod.map Z_tilde id) = _
    rw [← Measure.map_prod_map_of_aemeasurable P μJ hZ aemeasurable_id, Measure.map_id]
  let κ_base := condDistrib (fun ω ↦ Y j ω) Z_tilde P
  let κ_orig := condDistrib Y' ZJ P'
  let κ_mix : Kernel ((Fin N → Z) × Fin N) E₀ :=
    Kernel.piecewise (MeasurableSet.prod MeasurableSet.univ (measurableSet_singleton j))
      (κ_base.comap Prod.fst measurable_fst) κ_orig
  have : IsMarkovKernel κ_mix := by dsimp [κ_mix]; infer_instance
  have hμ_sing_ne0 (k : Fin N) : μJ {k} ≠ 0 := by
    rw [uniformOn_univ, Measure.count_singleton, Fintype.card_fin, one_div]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top N)
  have hcomp_eq : (P'.map ZJ) ⊗ₘ κ_mix = P'.map (fun ωj ↦ (ZJ ωj, Y' ωj)) := by
    rw [← compProd_map_condDistrib hZJ_prod hYp]
    ext s hs
    rw [Measure.compProd_apply hs, Measure.compProd_apply hs, hmap_ZJ,
      lintegral_prod_symm _ (Kernel.measurable_kernel_prodMk_left hs).aemeasurable,
      lintegral_prod_symm _ (Kernel.measurable_kernel_prodMk_left hs).aemeasurable,
      lintegral_fintype, lintegral_fintype]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hkj : k = j
    · subst hkj; congr 1
      have hlhs : (∫⁻ z, κ_mix (z, k) (Prod.mk (z, k) ⁻¹' s) ∂(P.map Z_tilde)) =
          ∫⁻ z, κ_base z (Prod.mk (z, k) ⁻¹' s) ∂(P.map Z_tilde) :=
        lintegral_congr fun z ↦ by
          rw [Kernel.piecewise_apply, ite_eq_left ⟨Set.mem_univ _, rfl⟩, Kernel.comap_apply]
      have h1 : ∫⁻ z, κ_base z (Prod.mk (z, k) ⁻¹' s) ∂(P.map Z_tilde) =
          P.map (fun ω ↦ ((Z_tilde ω, k), Y k ω)) s := by
        have hs_lift : MeasurableSet {p : (Fin N → Z) × E₀ | ((p.1, k), p.2) ∈ s} :=
          ((measurable_id.prodMk measurable_const).prodMap measurable_id) hs
        have hcb := congrArg (fun μ ↦ μ {p : (Fin N → Z) × E₀ | ((p.1, k), p.2) ∈ s})
          (compProd_map_condDistrib hZ (hY k))
        rw [Measure.compProd_apply hs_lift,
          Measure.map_apply_of_aemeasurable (hZ.prodMk (hY k)) hs_lift] at hcb
        rw [Measure.map_apply_of_aemeasurable ((hZ.prodMk aemeasurable_const).prodMk (hY k)) hs]
        exact hcb
      have h2 : ∫⁻ z, κ_orig (z, k) (Prod.mk (z, k) ⁻¹' s) ∂(P.map Z_tilde) =
          P.map (fun ω ↦ ((Z_tilde ω, k), Y k ω)) s := by
        let ek := (Set.univ ×ˢ ({k} : Set (Fin N))) ×ˢ Set.univ ∩ s
        have hs_e : MeasurableSet ek :=
          ((MeasurableSet.univ.prod (measurableSet_singleton k)).prod MeasurableSet.univ).inter hs
        have hps : (P'.map (fun ωj ↦ (ZJ ωj, Y' ωj))) ek = ((P.map Z_tilde).prod μJ ⊗ₘ κ_orig) ek :=
          by rw [← hmap_ZJ, compProd_map_condDistrib hZJ_prod hYp]
        have hleft : (P'.map (fun ωj ↦ (ZJ ωj, Y' ωj))) ek =
            μJ {k} * P.map (fun ω ↦ ((Z_tilde ω, k), Y k ω)) s := by
          rw [Measure.map_apply_of_aemeasurable (hZJ_prod.prodMk hYp) hs_e,
            Measure.map_apply_of_aemeasurable ((hZ.prodMk aemeasurable_const).prodMk (hY k)) hs]
          have hpre : (fun ωj ↦ (ZJ ωj, Y' ωj)) ⁻¹' ek =
              ((fun ω : Ω ↦ ((Z_tilde ω, k), Y k ω)) ⁻¹' s) ×ˢ ({k} : Set (Fin N)) := by
            ext ⟨ω, i⟩; simp only [ek, ZJ, Y', Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod,
              Set.mem_univ, Set.mem_singleton_iff, true_and, and_true]
            exact ⟨fun ⟨hik, hi⟩ ↦ hik ▸ ⟨hi, rfl⟩, fun ⟨hi, hik⟩ ↦ hik.symm ▸ ⟨rfl, hi⟩⟩
          rw [hpre, Measure.prod_prod, mul_comm]
        have hright : ((P.map Z_tilde).prod μJ ⊗ₘ κ_orig) ek =
            μJ {k} * ∫⁻ z, κ_orig (z, k) (Prod.mk (z, k) ⁻¹' s) ∂(P.map Z_tilde) := by
          rw [Measure.compProd_apply hs_e,
            lintegral_prod_symm _ (Kernel.measurable_kernel_prodMk_left hs_e).aemeasurable,
            lintegral_fintype, Finset.sum_eq_single k]
          · rw [mul_comm]; congr 1; refine lintegral_congr fun z ↦ ?_
            congr 1; ext e; simp [ek]
          · intro i _ hik
            have h0 : ∀ z, Prod.mk (z, i) ⁻¹' ek = ∅ := fun z ↦ by ext e; simp [ek, hik]
            simp [h0]
          · intro hk_abs; exact (hk_abs (Finset.mem_univ k)).elim
        rw [hleft, hright] at hps
        exact (ENNReal.mul_right_inj (hμ_sing_ne0 k) (measure_ne_top μJ {k})).mp hps.symm
      rw [hlhs, h1, h2]
    · congr 1; refine lintegral_congr fun z ↦ ?_
      rw [Kernel.piecewise_apply, ite_eq_right (by simp [hkj])]
  have hae := condDistrib_ae_eq_of_measure_eq_compProd hZJ_prod hYp hcomp_eq.symm
  rw [hmap_ZJ] at hae
  have hae_j := Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap : MeasurePreserving Prod.swap (μJ.prod (P.map Z_tilde))
      ((P.map Z_tilde).prod μJ)).quasiMeasurePreserving.ae hae.symm)
  have hj_ae : ∀ᵐ z ∂(P.map Z_tilde), κ_mix (z, j) = κ_orig (z, j) := by
    by_contra hnot
    have hsub : ∀ᵐ x ∂μJ, x ∉ ({j} : Set (Fin N)) := by
      filter_upwards [hae_j] with x hx (hxj : x = j); exact hnot (hxj ▸ hx)
    rw [ae_iff] at hsub
    exact hμ_sing_ne0 j (by simpa using hsub)
  filter_upwards [hj_ae] with z hz
  rw [← hz, Kernel.piecewise_apply, ite_eq_left ⟨Set.mem_univ _, rfl⟩, Kernel.comap_apply]

/-- Coordinatewise average decomposition of `randomCoordinateCMI` in `ℝ≥0∞`:
$I(U; T \mid \tilde Z, J) = \frac{1}{N} \sum_{j=1}^N I(U_j; T_j \mid \tilde Z)$. -/
theorem randomCoordinateCMI_eq_average {N n : ℕ} [NeZero N]
    [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    {q : W → Z → E} (hq : Measurable (Function.uncurry q))
    {W_rv : Ω → W} {U_rv : Ω → Selector N n} {Z_tilde : Ω → (Fin N → Z)}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : AEMeasurable W_rv P) (hU : AEMeasurable U_rv P) (hZ : AEMeasurable Z_tilde P) :
    randomCoordinateCMI q W_rv U_rv Z_tilde P =
      (∑ j : Fin N,
        condMutualInfoRV (fun ω ↦ membershipIndicator j (U_rv ω))
          (fun ω ↦ q (W_rv ω) (Z_tilde ω j)) Z_tilde P) / (N : ℝ≥0∞) := by
  let μJ : Measure (Fin N) := uniformOn (Set.univ : Set (Fin N))
  have : IsProbabilityMeasure μJ := isProbabilityMeasure_uniformOn_univ N
  let P' : Measure (Ω × Fin N) := P.prod μJ
  let U' : Ω × Fin N → Bool := fun ωj ↦ membershipIndicator ωj.2 (U_rv ωj.1)
  let T' : Ω × Fin N → E := fun ωj ↦ q (W_rv ωj.1) (Z_tilde ωj.1 ωj.2)
  let ZJ' : Ω × Fin N → (Fin N → Z) × Fin N := fun ωj ↦ (Z_tilde ωj.1, ωj.2)
  have hU_prod : AEMeasurable U' P' := aemeasurable_membership_prod hU
  have hT_prod : AEMeasurable T' P' := aemeasurable_eval_prod hq hW hZ
  have hZJ_prod : AEMeasurable ZJ' P' :=
    (hZ.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
      measurable_snd.aemeasurable
  rw [randomCoordinateCMI_def]
  change condMutualInfoRV U' T' ZJ' P' = _
  rw [condMutualInfoRV_eq_lintegral hU_prod hT_prod hZJ_prod]
  have hmap_ZJ : P'.map ZJ' = (P.map Z_tilde).prod μJ := by
    change P'.map (Prod.map Z_tilde id) = _
    rw [← Measure.map_prod_map_of_aemeasurable P μJ hZ aemeasurable_id, Measure.map_id]
  have : IsProbabilityMeasure (P.map Z_tilde) :=
    (Measure.isProbabilityMeasure_map_iff hZ).mpr inferInstance
  have hkl_meas : Measurable (fun p : (Fin N → Z) × Fin N ↦
      klDiv (condDistrib (fun ωj ↦ (U' ωj, T' ωj)) ZJ' P' p)
        ((condDistrib U' ZJ' P' ×ₖ condDistrib T' ZJ' P') p)) :=
    Kernel.measurable_klDiv _ _
  have hrew :
      (∫⁻ z, klDiv (condDistrib (fun ωj ↦ (U' ωj, T' ωj)) ZJ' P' z)
          ((condDistrib U' ZJ' P' z).prod (condDistrib T' ZJ' P' z)) ∂(P'.map ZJ')) =
        ∫⁻ z, klDiv (condDistrib (fun ωj ↦ (U' ωj, T' ωj)) ZJ' P' z)
          ((condDistrib U' ZJ' P' ×ₖ condDistrib T' ZJ' P') z) ∂((P.map Z_tilde).prod μJ) := by
    rw [hmap_ZJ]; exact lintegral_congr fun z ↦ by rw [Kernel.prod_apply]
  rw [hrew, lintegral_prod_symm _ hkl_meas.aemeasurable, lintegral_fintype,
    div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hμJ_sing : μJ {j} = (N : ℝ≥0∞)⁻¹ := by
    rw [uniformOn_univ, Measure.count_singleton, Fintype.card_fin, one_div]
  have hUj : ∀ k, AEMeasurable (fun ω ↦ membershipIndicator k (U_rv ω)) P := fun k ↦
    (measurable_membershipIndicator k).comp_aemeasurable hU
  have hTj : ∀ k, AEMeasurable (fun ω ↦ q (W_rv ω) (Z_tilde ω k)) P := fun k ↦
    hq.comp_aemeasurable (hW.prodMk ((measurable_pi_apply k).comp_aemeasurable hZ))
  have h1 := condDistrib_prod_uniform_ae_eq hZ (fun k ↦ (hUj k).prodMk (hTj k))
    (hU_prod.prodMk hT_prod) j
  have h2 := condDistrib_prod_uniform_ae_eq hZ hUj hU_prod j
  have h3 := condDistrib_prod_uniform_ae_eq hZ hTj hT_prod j
  rw [hμJ_sing, condMutualInfoRV_eq_lintegral (hUj j) (hTj j) hZ]
  congr 1; refine lintegral_congr_ae ?_
  filter_upwards [h1, h2, h3] with z hz1 hz2 hz3
  rw [Kernel.prod_apply, hz1, hz2, hz3]

/-- Real-valued coordinatewise average decomposition of `randomCoordinateCMIReal`:
$I(U; T \mid \tilde Z, J) = \frac{1}{N} \sum_{j=1}^N I(U_j; T_j \mid \tilde Z)$. -/
theorem randomCoordinateCMIReal_eq_average {N n : ℕ} [NeZero N]
    [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    {q : W → Z → E} (hq : Measurable (Function.uncurry q))
    {W_rv : Ω → W} {U_rv : Ω → Selector N n} {Z_tilde : Ω → (Fin N → Z)}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : AEMeasurable W_rv P) (hU : AEMeasurable U_rv P) (hZ : AEMeasurable Z_tilde P) :
    randomCoordinateCMIReal q W_rv U_rv Z_tilde P =
      (∑ j : Fin N,
        condMutualInfoRVReal (fun ω ↦ membershipIndicator j (U_rv ω))
          (fun ω ↦ q (W_rv ω) (Z_tilde ω j)) Z_tilde P) / (N : ℝ) := by
  rw [randomCoordinateCMIReal_def, randomCoordinateCMI_eq_average hq hW hU hZ, div_eq_mul_inv,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← div_eq_mul_inv]
  congr 1
  simp_rw [condMutualInfoRVReal_def]
  refine ENNReal.toReal_sum fun j _ ↦ ?_
  have hUj : AEMeasurable (fun ω ↦ membershipIndicator j (U_rv ω)) P :=
    (measurable_membershipIndicator j).comp_aemeasurable hU
  have hTj : AEMeasurable (fun ω ↦ q (W_rv ω) (Z_tilde ω j)) P :=
    hq.comp_aemeasurable (hW.prodMk ((measurable_pi_apply j).comp_aemeasurable hZ))
  exact (lt_of_le_of_lt (condMutualInfoRV_fintype_le_log_card hUj hTj hZ)
    ENNReal.ofReal_lt_top).ne

/-- Binary alphabet upper bound `randomCoordinateCMI q W_rv U_rv Z_tilde P ≤ ofReal (log 2)`. -/
theorem randomCoordinateCMI_le_log_two {N n : ℕ} [NeZero N]
    [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    {q : W → Z → E} (hq : Measurable (Function.uncurry q))
    {W_rv : Ω → W} {U_rv : Ω → Selector N n} {Z_tilde : Ω → (Fin N → Z)}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : AEMeasurable W_rv P) (hU : AEMeasurable U_rv P) (hZ : AEMeasurable Z_tilde P) :
    randomCoordinateCMI q W_rv U_rv Z_tilde P ≤ ENNReal.ofReal (Real.log 2) := by
  let _ : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin N))) :=
    isProbabilityMeasure_uniformOn_univ N
  have hU_prod := aemeasurable_membership_prod hU
  have hT_prod := aemeasurable_eval_prod hq hW hZ
  have hZJ_prod : AEMeasurable (fun ωj : Ω × Fin N ↦ (Z_tilde ωj.1, ωj.2))
      (P.prod (uniformOn (Set.univ : Set (Fin N)))) :=
    (hZ.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
      measurable_snd.aemeasurable
  have hle := condMutualInfoRV_fintype_le_log_card hU_prod hT_prod hZJ_prod
  rw [Fintype.card_bool, Nat.cast_ofNat] at hle
  rw [randomCoordinateCMI_def]
  exact hle

/-- Binary alphabet upper bound `randomCoordinateCMIReal q W_rv U_rv Z_tilde P ≤ Real.log 2`. -/
theorem randomCoordinateCMIReal_le_log_two {N n : ℕ} [NeZero N]
    [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    {q : W → Z → E} (hq : Measurable (Function.uncurry q))
    {W_rv : Ω → W} {U_rv : Ω → Selector N n} {Z_tilde : Ω → (Fin N → Z)}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : AEMeasurable W_rv P) (hU : AEMeasurable U_rv P) (hZ : AEMeasurable Z_tilde P) :
    randomCoordinateCMIReal q W_rv U_rv Z_tilde P ≤ Real.log 2 := by
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (randomCoordinateCMI_le_log_two hq hW hU hZ)
  rwa [ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num)),
    ← randomCoordinateCMIReal_def] at hle

end RandomCoordinateCMI

/-! ### 2. Conditional risk identities, weighted JS chain, and random-coordinate bounds -/

section RandomCoordinateBound

variable {Ω W Z : Type*} [MeasurableSpace Ω] [MeasurableSpace W] [MeasurableSpace Z]

private lemma map_cond_bool_eq_condDistrib {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {ρ : ℝ}
    {I_rv : Ω₀ → Bool} {V_rv : Ω₀ → ℝ}
    (hI : AEMeasurable I_rv P₀) (hV : AEMeasurable V_rv P₀)
    (hlawI : P₀.map I_rv = bernoulliProb ρ) (b : Bool) (hb : P₀ (I_rv ⁻¹' {b}) ≠ 0) :
    (P₀[|I_rv ⁻¹' {b}]).map V_rv = condDistrib V_rv I_rv P₀ b := by
  have hcomp := compProd_map_condDistrib hI hV
  rw [hlawI] at hcomp
  have hs_eq : ∀ s : Set ℝ, MeasurableSet s →
      (bernoulliProb ρ ⊗ₘ condDistrib V_rv I_rv P₀) ({b} ×ˢ s) =
        bernoulliProb ρ {b} * condDistrib V_rv I_rv P₀ b s := fun s hs ↦ by
    rw [Measure.compProd_apply (MeasurableSet.prod (measurableSet_singleton b) hs),
      lintegral_fintype, Finset.sum_eq_single b]
    · simp [mul_comm]
    · intro b' _ hb'
      have hemp : Prod.mk b' ⁻¹' ({b} ×ˢ s) = ∅ := by ext x; simp [hb']
      simp [hemp]
    · intro h; exact (h (Finset.mem_univ b)).elim
  ext s hs
  have hcomp_s := congrArg (fun μ : Measure (Bool × ℝ) ↦ μ ({b} ×ˢ s)) hcomp
  have hPb : bernoulliProb ρ {b} = P₀ (I_rv ⁻¹' {b}) := by
    rw [← Measure.map_apply_of_aemeasurable hI (measurableSet_singleton b), hlawI]
  rw [hs_eq s hs, hPb, Measure.map_apply_of_aemeasurable (hI.prodMk hV)
      (MeasurableSet.prod (measurableSet_singleton b) hs)] at hcomp_s
  have hpre : (fun ω ↦ (I_rv ω, V_rv ω)) ⁻¹' ({b} ×ˢ s) = I_rv ⁻¹' {b} ∩ V_rv ⁻¹' s := rfl
  rw [hpre] at hcomp_s
  rw [Measure.map_apply_of_aemeasurable (hV.mono_ac cond_absolutelyContinuous) hs,
    ProbabilityTheory.cond, smul_apply, smul_eq_mul,
    Measure.restrict_apply₀' (hI.nullMeasurableSet_preimage (measurableSet_singleton b)),
    Set.inter_comm]
  have hcomp_s' := congrArg (fun x ↦ (P₀ (I_rv ⁻¹' {b}))⁻¹ * x) hcomp_s
  rw [← mul_assoc, ENNReal.inv_mul_cancel hb (measure_ne_top P₀ _), one_mul] at hcomp_s'
  exact hcomp_s'.symm

private lemma binaryWeightedJSDiv_cond_integral_le_mutualInfoRV {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {ρ : ℝ} (hρ_oo : ρ ∈ Set.Ioo (0 : ℝ) 1)
    {I_rv : Ω₀ → Bool} {V_rv : Ω₀ → ℝ}
    (hI : AEMeasurable I_rv P₀) (hV : AEMeasurable V_rv P₀)
    (hV_mem : ∀ ω, V_rv ω ∈ Set.Icc (0 : ℝ) 1) (hlawI : P₀.map I_rv = bernoulliProb ρ) :
    binaryWeightedJSDiv ρ
        (∫ ω, V_rv ω ∂(P₀[|I_rv ⁻¹' {true}]))
        (∫ ω, V_rv ω ∂(P₀[|I_rv ⁻¹' {false}])) ≤
      (mutualInfoRV I_rv V_rv P₀).toReal := by
  have hρ_cc : ρ ∈ Set.Icc (0 : ℝ) 1 := ⟨hρ_oo.1.le, hρ_oo.2.le⟩
  have hP_pos : P₀ (I_rv ⁻¹' {true}) ≠ 0 := by
    rw [← Measure.map_apply_of_aemeasurable hI (measurableSet_singleton true), hlawI,
      bernoulliProb_apply_true hρ_cc]
    exact (ENNReal.ofReal_pos.mpr hρ_oo.1).ne'
  have hP_neg : P₀ (I_rv ⁻¹' {false}) ≠ 0 := by
    rw [← Measure.map_apply_of_aemeasurable hI (measurableSet_singleton false), hlawI,
      bernoulliProb_apply_false hρ_cc]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hρ_oo.2)).ne'
  have : IsProbabilityMeasure (P₀[|I_rv ⁻¹' {true}]) := cond_isProbabilityMeasure hP_pos
  have : IsProbabilityMeasure (P₀[|I_rv ⁻¹' {false}]) := cond_isProbabilityMeasure hP_neg
  have hlaw_pos := map_cond_bool_eq_condDistrib hI hV hlawI true hP_pos
  have hlaw_neg := map_cond_bool_eq_condDistrib hI hV hlawI false hP_neg
  have hsupp (b : Bool) (hb : P₀ (I_rv ⁻¹' {b}) ≠ 0) :
      ∀ᵐ t ∂(condDistrib V_rv I_rv P₀ b), t ∈ Set.Icc (0 : ℝ) 1 := by
    rw [← map_cond_bool_eq_condDistrib hI hV hlawI b hb]
    exact (ae_map_iff (hV.mono_ac cond_absolutelyContinuous) measurableSet_Icc).mpr
      (Eventually.of_forall hV_mem)
  have hp_pos_eq : (∫ ω, V_rv ω ∂(P₀[|I_rv ⁻¹' {true}])) =
      ∫ t, t ∂(condDistrib V_rv I_rv P₀ true) := by
    rw [← hlaw_pos]
    exact (integral_map (hV.mono_ac cond_absolutelyContinuous) aestronglyMeasurable_id).symm
  have hp_neg_eq : (∫ ω, V_rv ω ∂(P₀[|I_rv ⁻¹' {false}])) =
      ∫ t, t ∂(condDistrib V_rv I_rv P₀ false) := by
    rw [← hlaw_neg]
    exact (integral_map (hV.mono_ac cond_absolutelyContinuous) aestronglyMeasurable_id).symm
  rw [hp_pos_eq, hp_neg_eq]
  have hrand := binaryWeightedJSDiv_integral_le_weightedJSDivReal hρ_cc
    (hsupp true hP_pos) (hsupp false hP_neg)
  have hmi_eq :
      weightedJSDiv ρ (condDistrib V_rv I_rv P₀ true) (condDistrib V_rv I_rv P₀ false) =
        mutualInfoRV I_rv V_rv P₀ := by
    rw [mutualInfoRV_comm hI hV]
    exact (mutualInfoRV_membership_eq_weightedJSDiv hρ_cc hV hI hlawI).symm
  refine hrand.trans_eq ?_
  rw [weightedJSDivReal_def, hmi_eq]

/-- Coordinatewise binary weighted Jensen–Shannon contraction: for a bounded loss
$\ell : \mathcal W \times \mathcal Z \to [0, 1]$ and any fixed coordinate $j \in \mathrm{Fin}\,N$,
the binary weighted Jensen–Shannon divergence between the expected selected and unselected losses
at coordinate $j$ satisfies
$d_{\mathrm{JS},\rho}(\mathbb E[T_j \mid U_j = 1], \mathbb E[T_j \mid U_j = 0]) \le
I(U_j; T_j \mid \tilde Z)$. -/
theorem binaryWeightedJSDiv_expectedRisks_le_condMutualInfoRV_coord {N n : ℕ}
    (hn : 1 ≤ n) (hnN : n < N)
    {ℓ : W → Z → ℝ} (hℓm : Measurable (Function.uncurry ℓ))
    (hℓ : ∀ w z, ℓ w z ∈ Set.Icc (0 : ℝ) 1)
    {W_rv : Ω → W} {U_rv : Ω → Selector N n} {Z_tilde : Ω → (Fin N → Z)}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : AEMeasurable W_rv P) (hU : AEMeasurable U_rv P) (hZ : AEMeasurable Z_tilde P)
    (hind : U_rv ⟂ᵢ[P] Z_tilde) (hlawU : P.map U_rv = uniformSelectorMeasure N n) (j : Fin N) :
    let Uj : Ω → Bool := fun ω ↦ membershipIndicator j (U_rv ω)
    let Tj : Ω → ℝ := fun ω ↦ ℓ (W_rv ω) (Z_tilde ω j)
    let p_pos : ℝ := ∫ ω, Tj ω ∂(P[|Uj ⁻¹' {true}])
    let p_neg : ℝ := ∫ ω, Tj ω ∂(P[|Uj ⁻¹' {false}])
    binaryWeightedJSDiv (selectorDensity N n) p_pos p_neg ≤
      condMutualInfoRVReal Uj Tj Z_tilde P := by
  intro Uj Tj p_pos p_neg
  have hUj : AEMeasurable Uj P := (measurable_membershipIndicator j).comp_aemeasurable hU
  have hTj : AEMeasurable Tj P :=
    hℓm.comp_aemeasurable (hW.prodMk ((measurable_pi_apply j).comp_aemeasurable hZ))
  have hlaw_Uj : P.map Uj = bernoulliProb (selectorDensity N n) := by
    have heq : Uj = membershipIndicator j ∘ U_rv := rfl
    rw [heq, ← AEMeasurable.map_map_of_aemeasurable
        (measurable_membershipIndicator j).aemeasurable hU,
      hlawU, map_membershipIndicator_uniformSelectorMeasure hnN.le j]
  have hjs_le_mi := binaryWeightedJSDiv_cond_integral_le_mutualInfoRV
    (selectorDensity_mem_Ioo hn hnN) hUj hTj (fun _ ↦ hℓ _ _) hlaw_Uj
  have hind_UjZ : Uj ⟂ᵢ[P] Z_tilde :=
    hind.comp (measurable_membershipIndicator j) measurable_id
  have hmi_le_cmi : mutualInfoRV Uj Tj P ≤ condMutualInfoRV Uj Tj Z_tilde P := by
    have hadd := mutualInfoRV_prod_right_eq_add_condMutualInfoRV hUj hTj hZ
    have hzero : mutualInfoRV Uj Z_tilde P = 0 :=
      (mutualInfoRV_eq_zero_iff_indepFun hUj hZ).mpr hind_UjZ
    rw [hzero, zero_add] at hadd
    have hcomp_le : mutualInfoRV Uj Tj P ≤ mutualInfoRV Uj (fun ω ↦ (Z_tilde ω, Tj ω)) P :=
      mutualInfoRV_comp_right_le measurable_snd hUj (hZ.prodMk hTj)
    rwa [hadd] at hcomp_le
  have htop_cmi : condMutualInfoRV Uj Tj Z_tilde P ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (condMutualInfoRV_fintype_le_log_card hUj hTj hZ)
  exact hjs_le_mi.trans (by
    rw [condMutualInfoRVReal_def]
    exact ENNReal.toReal_mono htop_cmi hmi_le_cmi)

private lemma integral_uniformOn_univ_fin {N : ℕ} [NeZero N] (f : Fin N → ℝ) :
    (∫ j : Fin N, f j ∂(uniformOn (Set.univ : Set (Fin N)))) =
      (∑ j : Fin N, f j) / (N : ℝ) := by
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin N))) :=
    isProbabilityMeasure_uniformOn_univ N
  rw [integral_fintype Integrable.of_finite]
  have hsing (j : Fin N) : (uniformOn (Set.univ : Set (Fin N))).real {j} = (N : ℝ)⁻¹ := by
    rw [Measure.real, uniformOn_univ, Measure.count_singleton, Fintype.card_fin, one_div,
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp_rw [hsing, smul_eq_mul, ← Finset.mul_sum, inv_mul_eq_div]

private lemma map_membershipIndicator_prod_uniform {N n : ℕ} [NeZero N] (hnN : n ≤ N)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {U_rv : Ω → Selector N n} (hU : AEMeasurable U_rv P)
    (hlawU : P.map U_rv = uniformSelectorMeasure N n) :
    (P.prod (uniformOn (Set.univ : Set (Fin N)))).map
        (fun ωj : Ω × Fin N ↦ membershipIndicator ωj.2 (U_rv ωj.1)) =
      bernoulliProb (selectorDensity N n) := by
  let μJ : Measure (Fin N) := uniformOn (Set.univ : Set (Fin N))
  have : IsProbabilityMeasure μJ := isProbabilityMeasure_uniformOn_univ N
  let P' : Measure (Ω × Fin N) := P.prod μJ
  let U : Ω × Fin N → Bool := fun ωj ↦ membershipIndicator ωj.2 (U_rv ωj.1)
  have : IsProbabilityMeasure (P'.map U) :=
    (Measure.isProbabilityMeasure_map_iff (aemeasurable_membership_prod hU)).mpr inferInstance
  rw [measure_bool_eq_bernoulliProb (P'.map U)]; congr 1
  let g : Selector N n × Fin N → Bool := fun uj ↦ membershipIndicator uj.2 uj.1
  have hm_g : Measurable g := measurable_of_countable _
  have hmeas_true : (P'.map U) {true} = ENNReal.ofReal (selectorDensity N n) := by
    change (P'.map (g ∘ Prod.map U_rv id)) {true} = _
    rw [← AEMeasurable.map_map_of_aemeasurable hm_g.aemeasurable (hU.prodMap aemeasurable_id),
      ← Measure.map_prod_map_of_aemeasurable P μJ hU aemeasurable_id, Measure.map_id, hlawU,
      Measure.map_apply hm_g (measurableSet_singleton true),
      Measure.prod_apply_symm (hm_g (measurableSet_singleton true))]
    simp_rw [show ∀ j : Fin N, uniformSelectorMeasure N n
        ((fun u : Selector N n ↦ (u, j)) ⁻¹' (g ⁻¹' {true})) =
          ENNReal.ofReal (selectorDensity N n) from
        uniformSelectorMeasure_membershipIndicator_true hnN,
      lintegral_const, measure_univ, mul_one]
  rw [Measure.real, hmeas_true, ENNReal.toReal_ofReal (selectorDensity_mem_Icc hnN).1]

private lemma indepFun_membershipIndicator_prod_uniform {N n : ℕ} [NeZero N] (hnN : n ≤ N)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {U_rv : Ω → Selector N n} (hU : AEMeasurable U_rv P)
    {Z_tilde : Ω → (Fin N → Z)} (hZ : AEMeasurable Z_tilde P)
    (hind : U_rv ⟂ᵢ[P] Z_tilde) (hlawU : P.map U_rv = uniformSelectorMeasure N n) :
    let _ : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin N))) :=
      isProbabilityMeasure_uniformOn_univ N
    (fun ωj : Ω × Fin N ↦ membershipIndicator ωj.2 (U_rv ωj.1)) ⟂ᵢ[
      P.prod (uniformOn (Set.univ : Set (Fin N)))]
      (fun ωj : Ω × Fin N ↦ (Z_tilde ωj.1, ωj.2)) := by
  let μJ : Measure (Fin N) := uniformOn (Set.univ : Set (Fin N))
  let _ : IsProbabilityMeasure μJ := isProbabilityMeasure_uniformOn_univ N
  let P' : Measure (Ω × Fin N) := P.prod μJ
  let U : Ω × Fin N → Bool := fun ωj ↦ membershipIndicator ωj.2 (U_rv ωj.1)
  let ZJ : Ω × Fin N → (Fin N → Z) × Fin N := fun ωj ↦ (Z_tilde ωj.1, ωj.2)
  have hZJ_prod : AEMeasurable ZJ P' :=
    (hZ.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
      measurable_snd.aemeasurable
  rw [indepFun_iff_map_prod_eq_prod_map_map (aemeasurable_membership_prod hU) hZJ_prod,
    map_membershipIndicator_prod_uniform hnN hU hlawU]
  have hmap_ZJ : P'.map ZJ = (P.map Z_tilde).prod μJ := by
    change P'.map (Prod.map Z_tilde id) = _
    rw [← Measure.map_prod_map_of_aemeasurable P μJ hZ aemeasurable_id, Measure.map_id]
  rw [hmap_ZJ]
  let νU := uniformSelectorMeasure N n
  let νZ := P.map Z_tilde
  have : IsProbabilityMeasure νU := isProbabilityMeasure_uniformSelectorMeasure hnN
  have : IsProbabilityMeasure νZ := (Measure.isProbabilityMeasure_map_iff hZ).mpr inferInstance
  let φ : (Selector N n × (Fin N → Z)) × Fin N → Bool × ((Fin N → Z) × Fin N) :=
    fun q ↦ (membershipIndicator q.2 q.1.1, (q.1.2, q.2))
  have hφ : Measurable φ :=
    ((measurable_of_countable (fun p : Selector N n × Fin N ↦ membershipIndicator p.2 p.1)).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  change P'.map (φ ∘ Prod.map (fun ω ↦ (U_rv ω, Z_tilde ω)) id) = _
  rw [← AEMeasurable.map_map_of_aemeasurable hφ.aemeasurable
      ((hU.prodMk hZ).prodMap aemeasurable_id),
    ← Measure.map_prod_map_of_aemeasurable P μJ (hU.prodMk hZ) aemeasurable_id,
    Measure.map_id, hind.map_prod_eq_prod_map_map hU hZ, hlawU]
  set ρ := selectorDensity N n
  ext s hs
  rw [Measure.map_apply hφ hs, Measure.prod_apply_symm (hφ hs), lintegral_fintype,
    Measure.prod_apply hs, lintegral_fintype]
  have hfiber (j : Fin N) :
      (νU.prod νZ) ((fun uz : Selector N n × (Fin N → Z) ↦ (uz, j)) ⁻¹' (φ ⁻¹' s)) =
        ∑ b : Bool, νZ ((fun z : Fin N → Z ↦ (b, (z, j))) ⁻¹' s) * bernoulliProb ρ {b} := by
    let fj : Fin N → (Fin N → Z) → (Fin N → Z) × Fin N := fun k z ↦ (z, k)
    have hfj : Measurable (fj j) := measurable_id.prodMk measurable_const
    let ψ : Selector N n × (Fin N → Z) → Bool × ((Fin N → Z) × Fin N) :=
      Prod.map (membershipIndicator j) (fj j)
    have hψ : Measurable ψ := (measurable_membershipIndicator j).prodMap hfj
    have hpre : (fun uz : Selector N n × (Fin N → Z) ↦ (uz, j)) ⁻¹' (φ ⁻¹' s) = ψ ⁻¹' s := rfl
    rw [hpre, ← Measure.map_apply hψ hs]
    dsimp only [ψ]
    rw [← Measure.map_prod_map νU νZ (measurable_membershipIndicator j) hfj,
      map_membershipIndicator_uniformSelectorMeasure hnN j, Measure.prod_apply hs,
      lintegral_fintype]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Measure.map_apply hfj (measurable_prodMk_left hs)]
    rfl
  have hrhs (b : Bool) :
      (νZ.prod μJ) (Prod.mk b ⁻¹' s) =
        ∑ j : Fin N, νZ ((fun z : Fin N → Z ↦ (b, (z, j))) ⁻¹' s) * μJ {j} := by
    rw [Measure.prod_apply_symm (measurable_prodMk_left hs), lintegral_fintype]
    rfl
  rw [show (∑ j : Fin N,
        (νU.prod νZ) ((fun uz : Selector N n × (Fin N → Z) ↦ (uz, j)) ⁻¹' (φ ⁻¹' s)) * μJ {j}) =
      ∑ j : Fin N, (∑ b : Bool, νZ ((fun z : Fin N → Z ↦ (b, (z, j))) ⁻¹' s) *
        bernoulliProb ρ {b}) * μJ {j} from Finset.sum_congr rfl fun j _ ↦ by rw [hfiber j],
    show (∑ b : Bool, (νZ.prod μJ) (Prod.mk b ⁻¹' s) * bernoulliProb ρ {b}) =
      ∑ b : Bool, (∑ j : Fin N, νZ ((fun z : Fin N → Z ↦ (b, (z, j))) ⁻¹' s) * μJ {j}) *
        bernoulliProb ρ {b} from Finset.sum_congr rfl fun b _ ↦ by rw [hrhs b]]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_assoc, mul_comm (bernoulliProb ρ {b}), ← mul_assoc]

/-- Conditional expectation representation of expected empirical risk on the product probability
space `P.prod (uniformOn Set.univ)`:
$$\mathbb{E}_P[\hat L_n] = \mathbb{E}_{P'}[T \mid U = \mathrm{true}],$$
where $U(\omega, j) = \mathbf{1}\{j \in K(\omega)\}$ and
$T(\omega, j) = \ell(W(\omega), \tilde Z(\omega)_j)$. -/
theorem integral_empiricalRisk_eq_cond_prod {N n : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N)
    {ℓ : W → Z → ℝ} (hℓm : Measurable (Function.uncurry ℓ))
    (hℓ : ∀ w z, ℓ w z ∈ Set.Icc (0 : ℝ) 1)
    {W_rv : Ω → W} {U_rv : Ω → Selector N n} {Z_tilde : Ω → (Fin N → Z)}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : AEMeasurable W_rv P) (hU : AEMeasurable U_rv P) (hZ : AEMeasurable Z_tilde P)
    (hlawU : P.map U_rv = uniformSelectorMeasure N n) :
    let _ : NeZero N := ⟨Nat.ne_zero_of_lt (Nat.lt_of_lt_of_le hn hnN)⟩
    let P' : Measure (Ω × Fin N) := P.prod (uniformOn (Set.univ : Set (Fin N)))
    let U : Ω × Fin N → Bool := fun ωj ↦ membershipIndicator ωj.2 (U_rv ωj.1)
    let T : Ω × Fin N → ℝ := fun ωj ↦ ℓ (W_rv ωj.1) (Z_tilde ωj.1 ωj.2)
    (∫ ω, empiricalRisk ℓ (W_rv ω) (Z_tilde ω) (U_rv ω) ∂P) =
      ∫ ωj, T ωj ∂(P'[|U ⁻¹' {true}]) := by
  intro _ P' U T
  have : NeZero N := ⟨Nat.ne_zero_of_lt (Nat.lt_of_lt_of_le hn hnN)⟩
  let μJ : Measure (Fin N) := uniformOn (Set.univ : Set (Fin N))
  have : IsProbabilityMeasure μJ := isProbabilityMeasure_uniformOn_univ N
  set ρ := selectorDensity N n
  have hρ_eq : ρ = (n : ℝ) / (N : ℝ) := selectorDensity_def N n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hρ_pos : 0 < ρ := by rw [hρ_eq]; exact div_pos hn_pos hN_pos
  have hρ_cc : ρ ∈ Set.Icc (0 : ℝ) 1 := selectorDensity_mem_Icc hnN
  have hU_prod : AEMeasurable U P' := aemeasurable_membership_prod hU
  have hT_prod : AEMeasurable T P' := aemeasurable_eval_prod hℓm hW hZ
  have hT_int : Integrable T P' :=
    Integrable.of_mem_Icc 0 1 hT_prod (Eventually.of_forall fun _ ↦ hℓ _ _)
  have hP'_true : P' (U ⁻¹' {true}) = ENNReal.ofReal ρ := by
    rw [← Measure.map_apply_of_aemeasurable hU_prod (measurableSet_singleton true),
      map_membershipIndicator_prod_uniform hnN hU hlawU, bernoulliProb_apply_true hρ_cc]
  have hnull : NullMeasurableSet (U ⁻¹' {true}) P' :=
    hU_prod.nullMeasurableSet_preimage (measurableSet_singleton true)
  have hind_int : Integrable ((U ⁻¹' {true}).indicator T) (P.prod μJ) := hT_int.indicator₀ hnull
  have hpt (ω : Ω) :
      (∫ j : Fin N, (U ⁻¹' {true}).indicator T (ω, j) ∂μJ) =
        ρ * empiricalRisk ℓ (W_rv ω) (Z_tilde ω) (U_rv ω) := by
    rw [integral_uniformOn_univ_fin, empiricalRisk_eq_sum_indicator, hρ_eq]
    have hsum_eq : ∑ j : Fin N, (U ⁻¹' {true}).indicator T (ω, j) =
        ∑ j : Fin N, (if membershipIndicator j (U_rv ω) then (1 : ℝ) else 0) *
          ℓ (W_rv ω) (Z_tilde ω j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : membershipIndicator j (U_rv ω) = true
      · simp [U, T, Set.indicator_of_mem, hj]
      · simp [U, T, Set.indicator_of_notMem, hj]
    rw [hsum_eq]
    field_simp [hn_pos.ne', hN_pos.ne']
  symm
  rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, hP'_true,
    ENNReal.toReal_ofReal hρ_pos.le, ← integral_indicator₀ hnull,
    integral_prod _ hind_int]
  simp_rw [hpt]
  rw [integral_const_mul, inv_mul_cancel_left₀ hρ_pos.ne']

/-- Conditional expectation representation of expected held-out risk on the product probability
space `P.prod (uniformOn Set.univ)`:
$$\mathbb{E}_P[\hat L_m] = \mathbb{E}_{P'}[T \mid U = \mathrm{false}],$$
where $U(\omega, j) = \mathbf{1}\{j \in K(\omega)\}$ and
$T(\omega, j) = \ell(W(\omega), \tilde Z(\omega)_j)$. -/
theorem integral_heldOutRisk_eq_cond_prod {N n : ℕ} (hnN : n < N)
    {ℓ : W → Z → ℝ} (hℓm : Measurable (Function.uncurry ℓ))
    (hℓ : ∀ w z, ℓ w z ∈ Set.Icc (0 : ℝ) 1)
    {W_rv : Ω → W} {U_rv : Ω → Selector N n} {Z_tilde : Ω → (Fin N → Z)}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : AEMeasurable W_rv P) (hU : AEMeasurable U_rv P) (hZ : AEMeasurable Z_tilde P)
    (hlawU : P.map U_rv = uniformSelectorMeasure N n) :
    let _ : NeZero N := ⟨Nat.ne_zero_of_lt hnN⟩
    let P' : Measure (Ω × Fin N) := P.prod (uniformOn (Set.univ : Set (Fin N)))
    let U : Ω × Fin N → Bool := fun ωj ↦ membershipIndicator ωj.2 (U_rv ωj.1)
    let T : Ω × Fin N → ℝ := fun ωj ↦ ℓ (W_rv ωj.1) (Z_tilde ωj.1 ωj.2)
    (∫ ω, heldOutRisk ℓ (W_rv ω) (Z_tilde ω) (U_rv ω) ∂P) =
      ∫ ωj, T ωj ∂(P'[|U ⁻¹' {false}]) := by
  intro _ P' U T
  have : NeZero N := ⟨Nat.ne_zero_of_lt hnN⟩
  let μJ : Measure (Fin N) := uniformOn (Set.univ : Set (Fin N))
  have : IsProbabilityMeasure μJ := isProbabilityMeasure_uniformOn_univ N
  set ρ := selectorDensity N n
  have hρ_eq : ρ = (n : ℝ) / (N : ℝ) := selectorDensity_def N n
  have hm_pos : (0 : ℝ) < ((N - n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hnN)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have h1mρ_eq : 1 - ρ = ((N - n : ℕ) : ℝ) / (N : ℝ) := by
    rw [hρ_eq, Nat.cast_sub hnN.le]; field_simp [hN_pos.ne']
  have h1mρ_pos : 0 < 1 - ρ := by rw [h1mρ_eq]; exact div_pos hm_pos hN_pos
  have hρ_cc : ρ ∈ Set.Icc (0 : ℝ) 1 := selectorDensity_mem_Icc hnN.le
  have hU_prod : AEMeasurable U P' := aemeasurable_membership_prod hU
  have hT_prod : AEMeasurable T P' := aemeasurable_eval_prod hℓm hW hZ
  have hT_int : Integrable T P' :=
    Integrable.of_mem_Icc 0 1 hT_prod (Eventually.of_forall fun _ ↦ hℓ _ _)
  have hP'_false : P' (U ⁻¹' {false}) = ENNReal.ofReal (1 - ρ) := by
    rw [← Measure.map_apply_of_aemeasurable hU_prod (measurableSet_singleton false),
      map_membershipIndicator_prod_uniform hnN.le hU hlawU, bernoulliProb_apply_false hρ_cc]
  have hnull : NullMeasurableSet (U ⁻¹' {false}) P' :=
    hU_prod.nullMeasurableSet_preimage (measurableSet_singleton false)
  have hind_int : Integrable ((U ⁻¹' {false}).indicator T) (P.prod μJ) := hT_int.indicator₀ hnull
  have hpt (ω : Ω) :
      (∫ j : Fin N, (U ⁻¹' {false}).indicator T (ω, j) ∂μJ) =
        (1 - ρ) * heldOutRisk ℓ (W_rv ω) (Z_tilde ω) (U_rv ω) := by
    rw [integral_uniformOn_univ_fin, heldOutRisk_eq_sum_indicator, h1mρ_eq]
    have hsum_eq : ∑ j : Fin N, (U ⁻¹' {false}).indicator T (ω, j) =
        ∑ j : Fin N, (if membershipIndicator j (U_rv ω) then (0 : ℝ) else 1) *
          ℓ (W_rv ω) (Z_tilde ω j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : membershipIndicator j (U_rv ω) = true
      · simp [U, T, Set.indicator_of_notMem, hj]
      · have hjf : membershipIndicator j (U_rv ω) = false := Bool.eq_false_iff.mpr hj
        simp [U, T, Set.indicator_of_mem, hjf]
    rw [hsum_eq]
    field_simp [hm_pos.ne', hN_pos.ne']
  symm
  rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, hP'_false,
    ENNReal.toReal_ofReal h1mρ_pos.le, ← integral_indicator₀ hnull,
    integral_prod _ hind_int]
  simp_rw [hpt]
  rw [integral_const_mul, inv_mul_cancel_left₀ h1mρ_pos.ne']

/-- Full random-coordinate weighted Jensen–Shannon mutual-information chain and square-root
generalization bound on the product space `P' := P.prod (uniformOn Set.univ)`:
1. $d_{\mathrm{JS},\rho}(\mathbb{E}[\hat L_n], \mathbb{E}[\hat L_m]) \le I_{P'}(U; T)$,
2. $I_{P'}(U; T) \le I_P(U_J; T_J \mid \tilde Z, J)$,
3. $I_P(U_J; T_J \mid \tilde Z, J) = \frac{1}{N} \sum_{j=1}^N I_P(U_j; T_j \mid \tilde Z)$,
4. $|\mathbb{E}[\hat L_m - \hat L_n]| \le
   \sqrt{\frac{I_P(U_J; T_J \mid \tilde Z, J)}{2\rho(1-\rho)}}$. -/
theorem randomCoordinateBound_full {N n : ℕ} (hn : 1 ≤ n) (hnN : n < N)
    {ℓ : W → Z → ℝ} (hℓm : Measurable (Function.uncurry ℓ))
    (hℓ : ∀ w z, ℓ w z ∈ Set.Icc (0 : ℝ) 1)
    {W_rv : Ω → W} {U_rv : Ω → Selector N n} {Z_tilde : Ω → (Fin N → Z)}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : AEMeasurable W_rv P) (hU : AEMeasurable U_rv P) (hZ : AEMeasurable Z_tilde P)
    (hind : U_rv ⟂ᵢ[P] Z_tilde) (hlawU : P.map U_rv = uniformSelectorMeasure N n) :
    let _ : NeZero N := ⟨Nat.ne_zero_of_lt (hn.trans_lt hnN)⟩
    let P' : Measure (Ω × Fin N) := P.prod (uniformOn (Set.univ : Set (Fin N)))
    let U : Ω × Fin N → Bool := fun ωj ↦ membershipIndicator ωj.2 (U_rv ωj.1)
    let T : Ω × Fin N → ℝ := fun ωj ↦ ℓ (W_rv ωj.1) (Z_tilde ωj.1 ωj.2)
    binaryWeightedJSDiv (selectorDensity N n)
        (∫ ω, empiricalRisk ℓ (W_rv ω) (Z_tilde ω) (U_rv ω) ∂P)
        (∫ ω, heldOutRisk ℓ (W_rv ω) (Z_tilde ω) (U_rv ω) ∂P) ≤
      (mutualInfoRV U T P').toReal ∧
    (mutualInfoRV U T P').toReal ≤
      randomCoordinateCMIReal ℓ W_rv U_rv Z_tilde P ∧
    randomCoordinateCMIReal ℓ W_rv U_rv Z_tilde P =
      (∑ j : Fin N, condMutualInfoRVReal (fun ω ↦ membershipIndicator j (U_rv ω))
        (fun ω ↦ ℓ (W_rv ω) (Z_tilde ω j)) Z_tilde P) / (N : ℝ) ∧
    |expectedGenErrorRV ℓ W_rv U_rv Z_tilde P| ≤
      Real.sqrt (randomCoordinateCMIReal ℓ W_rv U_rv Z_tilde P /
        (2 * selectorDensity N n * (1 - selectorDensity N n))) := by
  have : NeZero N := ⟨Nat.ne_zero_of_lt (hn.trans_lt hnN)⟩
  let μJ : Measure (Fin N) := uniformOn (Set.univ : Set (Fin N))
  have : IsProbabilityMeasure μJ := isProbabilityMeasure_uniformOn_univ N
  let P' : Measure (Ω × Fin N) := P.prod μJ
  let U : Ω × Fin N → Bool := fun ωj ↦ membershipIndicator ωj.2 (U_rv ωj.1)
  let T : Ω × Fin N → ℝ := fun ωj ↦ ℓ (W_rv ωj.1) (Z_tilde ωj.1 ωj.2)
  let ZJ : Ω × Fin N → (Fin N → Z) × Fin N := fun ωj ↦ (Z_tilde ωj.1, ωj.2)
  set ρ := selectorDensity N n
  have hρ_oo : ρ ∈ Set.Ioo (0 : ℝ) 1 := selectorDensity_mem_Ioo hn hnN
  have hρ_cc : ρ ∈ Set.Icc (0 : ℝ) 1 := ⟨hρ_oo.1.le, hρ_oo.2.le⟩
  have hU_prod : AEMeasurable U P' := aemeasurable_membership_prod hU
  have hT_prod : AEMeasurable T P' := aemeasurable_eval_prod hℓm hW hZ
  have hZJ_prod : AEMeasurable ZJ P' :=
    (hZ.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
      measurable_snd.aemeasurable
  have hlaw_U : P'.map U = bernoulliProb ρ :=
    map_membershipIndicator_prod_uniform hnN.le hU hlawU
  -- Part 1: binary weighted JS contraction on `P'`
  have h1 :
      binaryWeightedJSDiv ρ
          (∫ ω, empiricalRisk ℓ (W_rv ω) (Z_tilde ω) (U_rv ω) ∂P)
          (∫ ω, heldOutRisk ℓ (W_rv ω) (Z_tilde ω) (U_rv ω) ∂P) ≤
        (mutualInfoRV U T P').toReal := by
    rw [integral_empiricalRisk_eq_cond_prod hn hnN.le hℓm hℓ hW hU hZ hlawU,
      integral_heldOutRisk_eq_cond_prod hnN hℓm hℓ hW hU hZ hlawU]
    exact binaryWeightedJSDiv_cond_integral_le_mutualInfoRV hρ_oo hU_prod hT_prod
      (fun _ ↦ hℓ _ _) hlaw_U
  -- Part 2: `I(U; T) ≤ I(U; T | Z̃, J)` via `U ⟂ᵢ[P'] (Z̃, J)` and data processing
  have h2 : (mutualInfoRV U T P').toReal ≤ randomCoordinateCMIReal ℓ W_rv U_rv Z_tilde P := by
    have hind_UZJ : U ⟂ᵢ[P'] ZJ :=
      indepFun_membershipIndicator_prod_uniform hnN.le hU hZ hind hlawU
    have hadd := mutualInfoRV_prod_right_eq_add_condMutualInfoRV hU_prod hT_prod hZJ_prod
    have hzero : mutualInfoRV U ZJ P' = 0 :=
      (mutualInfoRV_eq_zero_iff_indepFun hU_prod hZJ_prod).mpr hind_UZJ
    rw [hzero, zero_add] at hadd
    have hcomp_le : mutualInfoRV U T P' ≤ mutualInfoRV U (fun ωj ↦ (ZJ ωj, T ωj)) P' :=
      mutualInfoRV_comp_right_le measurable_snd hU_prod (hZJ_prod.prodMk hT_prod)
    rw [hadd] at hcomp_le
    have htop : randomCoordinateCMI ℓ W_rv U_rv Z_tilde P ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (randomCoordinateCMI_le_log_two hℓm hW hU hZ)
    rw [randomCoordinateCMIReal_def]
    exact ENNReal.toReal_mono htop hcomp_le
  -- Part 3: coordinatewise average decomposition
  have h3 := randomCoordinateCMIReal_eq_average hℓm hW hU hZ
  -- Part 4: square-root generalization bound via binary Pinsker on `binaryWeightedJSDiv`
  have h4 :
      |expectedGenErrorRV ℓ W_rv U_rv Z_tilde P| ≤
        Real.sqrt (randomCoordinateCMIReal ℓ W_rv U_rv Z_tilde P /
          (2 * ρ * (1 - ρ))) := by
    set L_emp := ∫ ω, empiricalRisk ℓ (W_rv ω) (Z_tilde ω) (U_rv ω) ∂P
    set L_held := ∫ ω, heldOutRisk ℓ (W_rv ω) (Z_tilde ω) (U_rv ω) ∂P
    have hL_emp_cc : L_emp ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨integral_nonneg fun ω ↦ (empiricalRisk_mem_Icc hn hℓ _ _ _).1, ?_⟩
      calc L_emp ≤ ∫ _ω, (1 : ℝ) ∂P :=
            integral_mono (integrable_empiricalRisk hn hℓm hℓ hW hU hZ) (integrable_const 1)
              (fun ω ↦ (empiricalRisk_mem_Icc hn hℓ _ _ _).2)
        _ = 1 := by simp
    have hL_held_cc : L_held ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨integral_nonneg fun ω ↦ (heldOutRisk_mem_Icc hnN hℓ _ _ _).1, ?_⟩
      calc L_held ≤ ∫ _ω, (1 : ℝ) ∂P :=
            integral_mono (integrable_heldOutRisk hnN hℓm hℓ hW hU hZ) (integrable_const 1)
              (fun ω ↦ (heldOutRisk_mem_Icc hnN hℓ _ _ _).2)
        _ = 1 := by simp
    have hpinsker := two_mul_sq_sub_le_binaryWeightedJSDiv hρ_cc hL_emp_cc hL_held_cc
    have hsq : 2 * ρ * (1 - ρ) * |expectedGenErrorRV ℓ W_rv U_rv Z_tilde P| ^ 2 ≤
        randomCoordinateCMIReal ℓ W_rv U_rv Z_tilde P := by
      rw [sq_abs, expectedGenErrorRV_eq_sub hn hnN hℓm hℓ hW hU hZ,
        show (L_held - L_emp) ^ 2 = (L_emp - L_held) ^ 2 by ring]
      exact hpinsker.trans (h1.trans h2)
    have hdenom_pos : 0 < 2 * ρ * (1 - ρ) :=
      mul_pos (mul_pos two_pos hρ_oo.1) (sub_pos.mpr hρ_oo.2)
    exact Real.le_sqrt_of_sq_le ((le_div_iff₀' hdenom_pos).mpr hsq)
  exact ⟨h1, h2, h3, h4⟩

/-- Random-coordinate square-root generalization bound: for any bounded loss
$\ell : \mathcal W \times \mathcal Z \to [0, 1]$, sample size $1 \le n < N$, and joint law `P` where
`U_rv` is uniformly distributed on `Selector N n` and independent of `Z_tilde`,
$$|\mathbb E[\hat L_m - \hat L_n]| \le
  \sqrt{\frac{I_P(U_J; T_J \mid \tilde Z, J)}{2\rho(1-\rho)}}$$
with $\rho = n / N$. -/
theorem abs_expectedGenErrorRV_le_sqrt_randomCoordinate {N n : ℕ} (hn : 1 ≤ n) (hnN : n < N)
    {ℓ : W → Z → ℝ} (hℓm : Measurable (Function.uncurry ℓ))
    (hℓ : ∀ w z, ℓ w z ∈ Set.Icc (0 : ℝ) 1)
    {W_rv : Ω → W} {U_rv : Ω → Selector N n} {Z_tilde : Ω → (Fin N → Z)}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : AEMeasurable W_rv P) (hU : AEMeasurable U_rv P) (hZ : AEMeasurable Z_tilde P)
    (hind : U_rv ⟂ᵢ[P] Z_tilde) (hlawU : P.map U_rv = uniformSelectorMeasure N n) :
    let _ : NeZero N := ⟨Nat.ne_zero_of_lt (hn.trans_lt hnN)⟩
    |expectedGenErrorRV ℓ W_rv U_rv Z_tilde P| ≤
      Real.sqrt (randomCoordinateCMIReal ℓ W_rv U_rv Z_tilde P /
        (2 * selectorDensity N n * (1 - selectorDensity N n))) :=
  (randomCoordinateBound_full hn hnN hℓm hℓ hW hU hZ hind hlawU).2.2.2

/-- Under `supersampleMeasure N μ κ` (`n ≤ N`), the selector projection `p ↦ p.1.2` is independent
of the supersample projection `p ↦ p.1.1`. -/
theorem indepFun_selector_supersampleMeasure {N n : ℕ} (hnN : n ≤ N)
    (μ : Measure Z) [IsProbabilityMeasure μ] (κ : Kernel (Fin n → Z) W) [IsMarkovKernel κ] :
    (fun p : ((Fin N → Z) × Selector N n) × W ↦ p.1.2) ⟂ᵢ[supersampleMeasure N μ κ]
      (fun p : ((Fin N → Z) × Selector N n) × W ↦ p.1.1) := by
  have : IsProbabilityMeasure (supersampleMeasure N μ κ) :=
    isProbabilityMeasure_supersampleMeasure hnN μ κ
  have : IsProbabilityMeasure (uniformSelectorMeasure N n) :=
    isProbabilityMeasure_uniformSelectorMeasure hnN
  have hmap_base : (supersampleMeasure N μ κ).map Prod.fst =
      (Measure.pi fun _ : Fin N ↦ μ).prod (uniformSelectorMeasure N n) := by
    rw [supersampleMeasure_def]; exact Measure.fst_compProd _ _
  have hprod_ind : (Prod.snd : (Fin N → Z) × Selector N n → Selector N n) ⟂ᵢ[
      (Measure.pi fun _ : Fin N ↦ μ).prod (uniformSelectorMeasure N n)] Prod.fst :=
    (indepFun_prod (measurable_id' : Measurable (id : (Fin N → Z) → (Fin N → Z)))
      (measurable_id' : Measurable (id : Selector N n → Selector N n))).symm
  change (Prod.snd ∘ Prod.fst) ⟂ᵢ[supersampleMeasure N μ κ] (Prod.fst ∘ Prod.fst)
  rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_snd.comp measurable_fst).aemeasurable
    (measurable_fst.comp measurable_fst).aemeasurable]
  change (supersampleMeasure N μ κ).map
      ((fun p : (Fin N → Z) × Selector N n ↦ (p.2, p.1)) ∘ Prod.fst) = _
  rw [← Measure.map_map (measurable_snd.prodMk measurable_fst) measurable_fst,
    ← Measure.map_map measurable_snd measurable_fst,
    ← Measure.map_map measurable_fst measurable_fst, hmap_base]
  exact (indepFun_iff_map_prod_eq_prod_map_map measurable_snd.aemeasurable
    measurable_fst.aemeasurable).mp hprod_ind

/-- Under `supersampleMeasure N μ κ` (`n ≤ N`), the selector projection `p ↦ p.1.2` has marginal
law `uniformSelectorMeasure N n`. -/
theorem map_selector_supersampleMeasure {N n : ℕ} (hnN : n ≤ N)
    (μ : Measure Z) [IsProbabilityMeasure μ] (κ : Kernel (Fin n → Z) W) [IsMarkovKernel κ] :
    (supersampleMeasure N μ κ).map (fun p ↦ p.1.2) = uniformSelectorMeasure N n := by
  have : IsProbabilityMeasure (uniformSelectorMeasure N n) :=
    isProbabilityMeasure_uniformSelectorMeasure hnN
  have hmap_base :
      (supersampleMeasure N μ κ).map Prod.fst =
        (Measure.pi fun _ : Fin N ↦ μ).prod (uniformSelectorMeasure N n) := by
    rw [supersampleMeasure_def]
    exact Measure.fst_compProd _ _
  change (supersampleMeasure N μ κ).map (Prod.snd ∘ Prod.fst) = uniformSelectorMeasure N n
  rw [← Measure.map_map measurable_snd measurable_fst, hmap_base, Measure.map_snd_prod,
    measure_univ, one_smul]

/-- Full random-coordinate weighted Jensen–Shannon mutual-information chain and generalization
bound specialized to `supersampleMeasure N μ κ`. -/
theorem randomCoordinateBound_full_supersample {N n : ℕ}
    (hn : 1 ≤ n) (hnN : n < N) (μ : Measure Z) [IsProbabilityMeasure μ]
    (κ : Kernel (Fin n → Z) W) [IsMarkovKernel κ]
    {ℓ : W → Z → ℝ} (hℓm : Measurable (Function.uncurry ℓ))
    (hℓ : ∀ w z, ℓ w z ∈ Set.Icc (0 : ℝ) 1) :
    let _ : NeZero N := ⟨Nat.ne_zero_of_lt (hn.trans_lt hnN)⟩
    let P : Measure (((Fin N → Z) × Selector N n) × W) := supersampleMeasure N μ κ
    let _ : IsProbabilityMeasure P := isProbabilityMeasure_supersampleMeasure hnN.le μ κ
    let P' : Measure ((((Fin N → Z) × Selector N n) × W) × Fin N) :=
      P.prod (uniformOn (Set.univ : Set (Fin N)))
    let U : (((Fin N → Z) × Selector N n) × W) × Fin N → Bool :=
      fun ωj ↦ membershipIndicator ωj.2 ωj.1.1.2
    let T : (((Fin N → Z) × Selector N n) × W) × Fin N → ℝ :=
      fun ωj ↦ ℓ ωj.1.2 (ωj.1.1.1 ωj.2)
    binaryWeightedJSDiv (selectorDensity N n)
        (∫ p, empiricalRisk ℓ p.2 p.1.1 p.1.2 ∂P)
        (∫ p, heldOutRisk ℓ p.2 p.1.1 p.1.2 ∂P) ≤
      (mutualInfoRV U T P').toReal ∧
    (mutualInfoRV U T P').toReal ≤
      randomCoordinateCMIReal ℓ Prod.snd (fun p ↦ p.1.2) (fun p ↦ p.1.1) P ∧
    randomCoordinateCMIReal ℓ Prod.snd (fun p ↦ p.1.2) (fun p ↦ p.1.1) P =
      (∑ j : Fin N, condMutualInfoRVReal (fun p ↦ membershipIndicator j p.1.2)
        (fun p ↦ ℓ p.2 (p.1.1 j)) (fun p ↦ p.1.1) P) / (N : ℝ) ∧
    |expectedGenError N μ κ ℓ| ≤
      Real.sqrt (randomCoordinateCMIReal ℓ Prod.snd (fun p ↦ p.1.2) (fun p ↦ p.1.1) P /
        (2 * selectorDensity N n * (1 - selectorDensity N n))) := by
  have : NeZero N := ⟨Nat.ne_zero_of_lt (hn.trans_lt hnN)⟩
  have : IsProbabilityMeasure (supersampleMeasure N μ κ) :=
    isProbabilityMeasure_supersampleMeasure hnN.le μ κ
  rw [expectedGenError_def]
  exact randomCoordinateBound_full hn hnN hℓm hℓ
    measurable_snd.aemeasurable (measurable_snd.comp measurable_fst).aemeasurable
    (measurable_fst.comp measurable_fst).aemeasurable
    (indepFun_selector_supersampleMeasure hnN.le μ κ)
    (map_selector_supersampleMeasure hnN.le μ κ)

/-- Random-coordinate square-root generalization bound on the canonical supersample measure
`supersampleMeasure N μ κ` for any $1 \le n < N$:
$$|\mathcal{E}(\mathcal{A})| \le
  \sqrt{\frac{I(U_J; T_J \mid \tilde Z, J)}{2\rho(1-\rho)}}.$$ -/
theorem abs_expectedGenError_supersample_le_sqrt_randomCoordinate {N n : ℕ}
    (hn : 1 ≤ n) (hnN : n < N) (μ : Measure Z) [IsProbabilityMeasure μ]
    (κ : Kernel (Fin n → Z) W) [IsMarkovKernel κ]
    {ℓ : W → Z → ℝ} (hℓm : Measurable (Function.uncurry ℓ))
    (hℓ : ∀ w z, ℓ w z ∈ Set.Icc (0 : ℝ) 1) :
    let _ : NeZero N := ⟨Nat.ne_zero_of_lt (hn.trans_lt hnN)⟩
    let _ : IsProbabilityMeasure (supersampleMeasure N μ κ) :=
      isProbabilityMeasure_supersampleMeasure hnN.le μ κ
    |expectedGenError N μ κ ℓ| ≤
      Real.sqrt (randomCoordinateCMIReal ℓ Prod.snd (fun p ↦ p.1.2) (fun p ↦ p.1.1)
          (supersampleMeasure N μ κ) /
        (2 * selectorDensity N n * (1 - selectorDensity N n))) :=
  (randomCoordinateBound_full_supersample hn hnN μ κ hℓm hℓ).2.2.2

end RandomCoordinateBound

end Papers.arxiv_2610_16233
