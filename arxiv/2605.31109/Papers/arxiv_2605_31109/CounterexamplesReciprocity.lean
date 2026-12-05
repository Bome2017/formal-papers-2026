module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabin-Viorel Anton, Bernardo Sousa Alves,
   Christian Siemes, Jose van den IJssel, Pieter N. A. M. Visser, "An extended scattering kernel
   formalism for multi-scale gas-surface dynamics", arXiv:2605.31109 (v2; prev. v1),
   https://arxiv.org/abs/2605.31109. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import PaperLib.Analysis.KineticTransport.SphericalTurnOperator
public import Papers.arxiv_2605_31109.Frames
public import Papers.arxiv_2605_31109.Surfaces
public import Papers.arxiv_2605_31109.SingleReflection
public import Papers.arxiv_2605_31109.MultiReflection
public import Papers.arxiv_2605_31109.Witnesses
public import Papers.arxiv_2605_31109.ReciprocityCounterexampleKernel
public import Papers.arxiv_2605_31109.ReciprocityCounterexampleSetup
public import Papers.arxiv_2605_31109.ReciprocityCounterexampleSplitting
public import Papers.arxiv_2605_31109.ReciprocityCounterexampleBounds

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Multi-Reflection Global Reciprocity Counterexamples (`n ≥ 2`)

Establishes measurability, `L¹` induction bounds, geometric tail bounds (`multiReflectionKernelENN
< ⊤` and `k ≥ 2` series tail `≤ C_tail * c^3`), and `n = 0` term cancellation for
`recGlobalKernel η` and `arctanShadowingSystem c hc`, yielding concrete refutations of global
reciprocity (`lemma:reciprocity_multi_refl`) at `n = 2` and for the full multi-reflection series
with both impermeable (`recKernelImp`) and `pointwiseScatteringKernelSet` (`recKernel`) local
kernels, together with joint standing-hypothesis non-vacuity.

## Source correspondence

- `sn-article.tex` (`arXiv:2605.31109v2`, lines 1886–2340):
  `\label{lemma:reciprocity_multi_refl}`, `\label{lemma:normalisation_multi_refl}`.
-/

public section

namespace Papers.arxiv_2605_31109

open Filter MeasureTheory Set KineticTransport
open scoped ENNReal Topology InnerProductSpace

noncomputable section

/-! ### 1. Measurability and multi-bounce geometric bounds -/

private theorem measurable_ballisticState_rec :
    Measurable (fun p : PhaseState × ℝ ↦ ballisticState p.1 p.2) := by
  have heq : (fun p : PhaseState × ℝ ↦ ballisticState p.1 p.2) =
      fun p ↦ (p.1.1 + p.2 • p.1.2.1, p.1.2.1, p.1.2.2 + p.2) := by
    ext1 p; exact ballisticState_def p.1 p.2
  rw [heq]
  exact ((continuous_fst.comp continuous_fst).add
    (continuous_snd.smul (continuous_fst.comp (continuous_snd.comp continuous_fst)))).prodMk
    ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk
      ((continuous_snd.comp (continuous_snd.comp continuous_fst)).add continuous_snd))
    |>.measurable

private theorem measurable_collisionWeightENN_rec (c : ℝ) (hc : 0 < c) :
    Measurable (Function.uncurry (collisionWeightENN (arctanShadowingSystem c hc))) := by
  have hmeas := arctanShadowingSystem_meas c hc
  have heq : Function.uncurry (collisionWeightENN (arctanShadowingSystem c hc)) =
      fun p : PhaseState × ℝ ↦
        ENNReal.ofReal ((arctanShadowingSystem c hc).twoPoint (ballisticState p.1 p.2) p.1 *
          (arctanShadowingSystem c hc).hazard (ballisticState p.1 p.2)) := by
    ext1 p; exact collisionWeightENN_def _ p.1 p.2
  rw [heq]
  exact ENNReal.measurable_ofReal.comp
    ((hmeas.1.comp (measurable_ballisticState_rec.prodMk measurable_fst)).mul
      (hmeas.2.2.comp measurable_ballisticState_rec))

private theorem measurable_collisionStepENN_rec (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (c : ℝ) (hc : 0 < c) :
    Measurable (Function.uncurry
      (collisionStepENN (recGlobalKernel η hη0 hη1) (arctanShadowingSystem c hc))) := by
  have hm_K := measurable_recGlobalKernel η hη0 hη1
  have hm_cw := measurable_collisionWeightENN_rec c hc
  have heq : Function.uncurry
        (collisionStepENN (recGlobalKernel η hη0 hη1) (arctanShadowingSystem c hc)) =
      fun p : PhaseState × PhaseState ↦
        ∫⁻ τ : ℝ, collisionWeightENN (arctanShadowingSystem c hc) p.1 τ *
            ENNReal.ofReal (recGlobalKernel η hη0 hη1 (ballisticState p.1 τ) p.2)
          ∂(volume.restrict (Set.Ici (0 : ℝ))) := by
    ext1 p; exact collisionStepENN_def _ _ p.1 p.2
  rw [heq]
  have hm_in : Measurable (fun q : (PhaseState × PhaseState) × ℝ ↦
      collisionWeightENN (arctanShadowingSystem c hc) q.1.1 q.2 *
        ENNReal.ofReal (recGlobalKernel η hη0 hη1 (ballisticState q.1.1 q.2) q.1.2)) :=
    (hm_cw.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (ENNReal.measurable_ofReal.comp
        (hm_K.comp ((measurable_ballisticState_rec.comp
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
          (measurable_snd.comp measurable_fst))))
  exact hm_in.lintegral_prod_right'

private theorem measurable_multiReflectionRawENN_rec (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (c : ℝ) (hc : 0 < c) :
    ∀ (n : ℕ) (φi : PhaseState),
      Measurable (multiReflectionRawENN (recGlobalKernel η hη0 hη1)
        (arctanShadowingSystem c hc) n φi)
  | 0, φi => by
    have heq : multiReflectionRawENN (recGlobalKernel η hη0 hη1)
          (arctanShadowingSystem c hc) 0 φi =
        fun φr ↦ ENNReal.ofReal (recGlobalKernel η hη0 hη1 φi φr) := by
      ext φr; exact multiReflectionRawENN_zero _ _ φi φr
    rw [heq]
    exact ENNReal.measurable_ofReal.comp
      ((measurable_recGlobalKernel η hη0 hη1).comp (measurable_const.prodMk measurable_id))
  | n + 1, φi => by
    have ih := measurable_multiReflectionRawENN_rec η hη0 hη1 c hc n φi
    have hstep := measurable_collisionStepENN_rec η hη0 hη1 c hc
    have heq : multiReflectionRawENN (recGlobalKernel η hη0 hη1)
          (arctanShadowingSystem c hc) (n + 1) φi =
        fun φr ↦ ∫⁻ φPrev : PhaseState,
          multiReflectionRawENN (recGlobalKernel η hη0 hη1)
            (arctanShadowingSystem c hc) n φi φPrev *
          collisionStepENN (recGlobalKernel η hη0 hη1)
            (arctanShadowingSystem c hc) φPrev φr := by
      ext φr; exact multiReflectionRawENN_succ _ _ n φi φr
    rw [heq]
    exact ((ih.comp measurable_snd).mul
      (hstep.comp (measurable_snd.prodMk measurable_fst))).lintegral_prod_right'

private theorem lintegral_collisionStepENN_rec_le {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    {c : ℝ} (hc : 0 < c) (φPrev : PhaseState) :
    ∫⁻ φr : PhaseState,
        collisionStepENN (recGlobalKernel η hη.le hη1)
          (arctanShadowingSystem c hc) φPrev φr ≤
      ENNReal.ofReal (c * Real.pi) := by
  let S := arctanShadowingSystem c hc
  let K := recGlobalKernel η hη.le hη1
  simp_rw [collisionStepENN_def]
  have hm_cw := measurable_collisionWeightENN_rec c hc
  have hm_K := measurable_recGlobalKernel η hη.le hη1
  have hm_swap : Measurable (Function.uncurry fun φr τ ↦
      collisionWeightENN S φPrev τ * ENNReal.ofReal (K (ballisticState φPrev τ) φr)) :=
    (hm_cw.comp (measurable_const.prodMk measurable_snd)).mul
      (ENNReal.measurable_ofReal.comp
        (hm_K.comp ((measurable_ballisticState_rec.comp
          (measurable_const.prodMk measurable_snd)).prodMk measurable_fst)))
  rw [MeasureTheory.lintegral_lintegral_swap hm_swap.aemeasurable]
  calc ∫⁻ τ in Set.Ici (0 : ℝ), ∫⁻ φr : PhaseState,
          collisionWeightENN S φPrev τ * ENNReal.ofReal (K (ballisticState φPrev τ) φr)
      = ∫⁻ τ in Set.Ici (0 : ℝ), collisionWeightENN S φPrev τ *
          ∫⁻ φr : PhaseState, ENNReal.ofReal (K (ballisticState φPrev τ) φr) := by
        refine lintegral_congr_ae (ae_of_all _ fun τ ↦ ?_)
        exact lintegral_const_mul' _ _ (collisionWeightENN_ne_top S φPrev τ)
    _ ≤ ∫⁻ τ in Set.Ici (0 : ℝ), collisionWeightENN S φPrev τ * 1 := by
        refine lintegral_mono fun τ ↦ mul_le_mul_right
          (lintegral_recGlobalKernel_le_one hη hη1 (ballisticState φPrev τ)) _
    _ = recollisionProbENN S φPrev := by
        simp_rw [mul_one]; rw [recollisionProbENN_def]
    _ ≤ ENNReal.ofReal (c * Real.pi) := recollisionProbENN_arctan_le hc φPrev

private theorem lintegral_multiReflectionRawENN_rec_le {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    {c : ℝ} (hc : 0 < c) :
    ∀ (n : ℕ) (φa : PhaseState),
      ∫⁻ φr : PhaseState,
          multiReflectionRawENN (recGlobalKernel η hη.le hη1)
            (arctanShadowingSystem c hc) n φa φr ≤
        ENNReal.ofReal ((c * Real.pi) ^ n)
  | 0, φa => by
    simpa [multiReflectionRawENN_zero] using lintegral_recGlobalKernel_le_one hη hη1 φa
  | n + 1, φa => by
    let S := arctanShadowingSystem c hc
    let K := recGlobalKernel η hη.le hη1
    have ih := lintegral_multiReflectionRawENN_rec_le hη hη1 hc n φa
    have hm_raw := measurable_multiReflectionRawENN_rec η hη.le hη1 c hc n φa
    have hm_step := measurable_collisionStepENN_rec η hη.le hη1 c hc
    simp_rw [multiReflectionRawENN_succ]
    have hm_swap : Measurable (Function.uncurry fun φr φPrev : PhaseState ↦
        multiReflectionRawENN K S n φa φPrev * collisionStepENN K S φPrev φr) :=
      (hm_raw.comp measurable_snd).mul
        (hm_step.comp (measurable_snd.prodMk measurable_fst))
    rw [MeasureTheory.lintegral_lintegral_swap hm_swap.aemeasurable]
    calc ∫⁻ φPrev : PhaseState, ∫⁻ φr : PhaseState,
            multiReflectionRawENN K S n φa φPrev * collisionStepENN K S φPrev φr
        = ∫⁻ φPrev : PhaseState, multiReflectionRawENN K S n φa φPrev *
            ∫⁻ φr : PhaseState, collisionStepENN K S φPrev φr := by
          refine lintegral_congr_ae (ae_of_all _ fun φPrev ↦ ?_)
          exact lintegral_const_mul _ (hm_step.comp (measurable_const.prodMk measurable_id))
      _ ≤ ∫⁻ φPrev : PhaseState,
            multiReflectionRawENN K S n φa φPrev * ENNReal.ofReal (c * Real.pi) := by
          refine lintegral_mono fun φPrev ↦
            mul_le_mul_right (lintegral_collisionStepENN_rec_le hη hη1 hc φPrev) _
      _ = (∫⁻ φPrev : PhaseState, multiReflectionRawENN K S n φa φPrev) *
            ENNReal.ofReal (c * Real.pi) := lintegral_mul_const _ hm_raw
      _ ≤ ENNReal.ofReal ((c * Real.pi) ^ n) * ENNReal.ofReal (c * Real.pi) := by gcongr
      _ = ENNReal.ofReal ((c * Real.pi) ^ (n + 1)) := by
          rw [← ENNReal.ofReal_mul (pow_nonneg (mul_nonneg hc.le Real.pi_pos.le) n), pow_succ]

private theorem collisionStepENN_rec_le_bound {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    {c : ℝ} (hc : 0 < c) {M : ℝ} (hK_le : ∀ a b, recGlobalKernel η hη0 hη1 a b ≤ M)
    (φPrev φr : PhaseState) :
    collisionStepENN (recGlobalKernel η hη0 hη1) (arctanShadowingSystem c hc) φPrev φr ≤
      ENNReal.ofReal (M * (c * Real.pi)) := by
  let S := arctanShadowingSystem c hc
  let K := recGlobalKernel η hη0 hη1
  rw [collisionStepENN_def]
  calc ∫⁻ τ in Set.Ici (0 : ℝ),
          collisionWeightENN S φPrev τ * ENNReal.ofReal (K (ballisticState φPrev τ) φr)
      ≤ ∫⁻ τ in Set.Ici (0 : ℝ), collisionWeightENN S φPrev τ * ENNReal.ofReal M :=
        lintegral_mono fun τ ↦ mul_le_mul_right (ENNReal.ofReal_le_ofReal (hK_le _ _)) _
    _ = recollisionProbENN S φPrev * ENNReal.ofReal M := by
        rw [lintegral_mul_const (f := fun τ ↦ collisionWeightENN S φPrev τ) (ENNReal.ofReal M)
            ((measurable_collisionWeightENN_rec c hc).comp (measurable_const.prodMk measurable_id)),
          recollisionProbENN_def]
    _ ≤ ENNReal.ofReal (c * Real.pi) * ENNReal.ofReal M :=
        mul_le_mul_left (recollisionProbENN_arctan_le hc φPrev) _
    _ = ENNReal.ofReal (M * (c * Real.pi)) := by
        rw [← ENNReal.ofReal_mul (mul_nonneg hc.le Real.pi_pos.le), mul_comm M]

private theorem multiReflectionTermENN_rec_le {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    {c : ℝ} (hc : 0 < c) {M : ℝ}
    (hK_le : ∀ a b, recGlobalKernel η hη.le hη1 a b ≤ M) :
    ∀ (n : ℕ) (φa φb : PhaseState),
      multiReflectionTermENN (recGlobalKernel η hη.le hη1)
          (arctanShadowingSystem c hc) n φa φb ≤
        ENNReal.ofReal (M * (c * Real.pi) ^ n) := by
  let S := arctanShadowingSystem c hc
  let K := recGlobalKernel η hη.le hη1
  intro n φa φb
  have hraw : multiReflectionRawENN K S n φa φb ≤ ENNReal.ofReal (M * (c * Real.pi) ^ n) := by
    cases n with
    | zero =>
      simpa [multiReflectionRawENN_zero] using ENNReal.ofReal_le_ofReal (hK_le φa φb)
    | succ n =>
      rw [multiReflectionRawENN_succ]
      have hm_raw := measurable_multiReflectionRawENN_rec η hη.le hη1 c hc n φa
      calc ∫⁻ φPrev : PhaseState,
              multiReflectionRawENN K S n φa φPrev * collisionStepENN K S φPrev φb
          ≤ ∫⁻ φPrev : PhaseState,
              multiReflectionRawENN K S n φa φPrev * ENNReal.ofReal (M * (c * Real.pi)) :=
            lintegral_mono fun φPrev ↦
              mul_le_mul_right (collisionStepENN_rec_le_bound hη.le hη1 hc hK_le φPrev φb) _
        _ = (∫⁻ φPrev : PhaseState, multiReflectionRawENN K S n φa φPrev) *
              ENNReal.ofReal (M * (c * Real.pi)) := lintegral_mul_const _ hm_raw
        _ ≤ ENNReal.ofReal ((c * Real.pi) ^ n) * ENNReal.ofReal (M * (c * Real.pi)) :=
            mul_le_mul_left (lintegral_multiReflectionRawENN_rec_le hη hη1 hc n φa) _
        _ = ENNReal.ofReal (M * (c * Real.pi) ^ (n + 1)) := by
            rw [← ENNReal.ofReal_mul (pow_nonneg (mul_nonneg hc.le Real.pi_pos.le) n)]
            congr 1; ring
  calc multiReflectionTermENN K S n φa φb
      = multiReflectionRawENN K S n φa φb * ENNReal.ofReal (S.onePoint φb) :=
        multiReflectionTermENN_def K S n φa φb
    _ ≤ ENNReal.ofReal (M * (c * Real.pi) ^ n) * 1 :=
        mul_le_mul hraw (ENNReal.ofReal_le_one.mpr (S.onePoint_le_one φb)) bot_le bot_le
    _ = ENNReal.ofReal (M * (c * Real.pi) ^ n) := mul_one _

private theorem ennreal_tsum_le_of_sum_range_le {f : ℕ → ℝ≥0∞} {B : ℝ≥0∞}
    (h : ∀ N : ℕ, ∑ k ∈ Finset.range N, f k ≤ B) : (∑' k : ℕ, f k) ≤ B :=
  le_of_tendsto (CompleteLattice.summable.hasSum.tendsto_sum_nat) (Eventually.of_forall h)

private theorem sum_range_one_sixth_le (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 / 6 : ℝ) ^ k ≤ 6 / 5 := by
  have hid : ∀ n : ℕ, ∑ k ∈ Finset.range n, (1 / 6 : ℝ) ^ k =
      (6 / 5 : ℝ) * (1 - (1 / 6 : ℝ) ^ n) := fun n ↦ by
    induction n with
    | zero => norm_num
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  rw [hid N]
  have hpow : 0 ≤ (1 / 6 : ℝ) ^ N := pow_nonneg (by norm_num) N
  nlinarith

private theorem multiReflectionKernelENN_rec_lt_top {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    {c : ℝ} (hc : 0 < c) (hc_le : c ≤ 1 / (6 * Real.pi)) (φa φb : PhaseState) :
    multiReflectionKernelENN (recGlobalKernel η hη.le hη1)
        (arctanShadowingSystem c hc) φa φb < ⊤ := by
  obtain ⟨M_rec, hM_rec_nn, hM_rec_le⟩ := recGlobalKernel_le_bound
  have hcpi : c * Real.pi ≤ 1 / 6 := by
    calc c * Real.pi ≤ (1 / (6 * Real.pi)) * Real.pi :=
          mul_le_mul_of_nonneg_right hc_le Real.pi_pos.le
      _ = 1 / 6 := by field_simp [Real.pi_pos.ne']
  rw [multiReflectionKernelENN_def]
  have htsum : (∑' n : ℕ, multiReflectionTermENN (recGlobalKernel η hη.le hη1)
        (arctanShadowingSystem c hc) n φa φb) ≤ ENNReal.ofReal ((6 / 5 : ℝ) * M_rec) := by
    refine ennreal_tsum_le_of_sum_range_le fun N ↦ ?_
    calc ∑ n ∈ Finset.range N, multiReflectionTermENN (recGlobalKernel η hη.le hη1)
            (arctanShadowingSystem c hc) n φa φb
        ≤ ∑ n ∈ Finset.range N, ENNReal.ofReal (M_rec * (1 / 6 : ℝ) ^ n) := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          refine (multiReflectionTermENN_rec_le hη hη1 hc
            (hM_rec_le η hη.le hη1) n φa φb).trans (ENNReal.ofReal_le_ofReal ?_)
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (mul_nonneg hc.le Real.pi_pos.le) hcpi n) hM_rec_nn
      _ = ENNReal.ofReal (∑ n ∈ Finset.range N, M_rec * (1 / 6 : ℝ) ^ n) :=
          (ENNReal.ofReal_sum_of_nonneg fun n _ ↦ by positivity [hM_rec_nn]).symm
      _ ≤ ENNReal.ofReal ((6 / 5 : ℝ) * M_rec) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← Finset.mul_sum]
          calc M_rec * ∑ n ∈ Finset.range N, (1 / 6 : ℝ) ^ n
              ≤ M_rec * (6 / 5 : ℝ) :=
                mul_le_mul_of_nonneg_left (sum_range_one_sixth_le N) hM_rec_nn
            _ = (6 / 5 : ℝ) * M_rec := mul_comm _ _
  exact lt_of_le_of_lt htsum ENNReal.ofReal_lt_top

private theorem recRHS_tail_le :
    ∃ C_tail : ℝ, 0 < C_tail ∧ ∀ (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1 / 100)
      (c : ℝ) (hc : 0 < c) (hc_le : c ≤ 1 / (6 * Real.pi)),
      let hη_le : η ≤ 1 := by linarith
      let p := recNormalDensity η hη.le hη_le
      let S := arctanShadowingSystem c hc
      let K := recGlobalKernel η hη.le hη_le
      let fφ0 : PhaseState → ℝ := fun φ ↦ S.hazard φ * recEqWeight φ.2.1
      (∑' k : ℕ, multiReflectionTermENN K S (k + 2)
          (timeReverseState recPhiR) (timeReverseState recPhiI)) *
        ENNReal.ofReal (visibleFlux p (-recPhiR.2.1)) *
        ENNReal.ofReal (fφ0 (timeReverseState recPhiR)) *
        ENNReal.ofReal (S.masking (timeReverseState recPhiR)) ≤
        ENNReal.ofReal (C_tail * c ^ 3) := by
  obtain ⟨M_rec, hM_rec_nn, hM_rec_le⟩ := recGlobalKernel_le_bound
  let M1 : ℝ := max M_rec 1
  have hM1_pos : 0 < M1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let C_tail : ℝ := (7 / 4 : ℝ) * recEqWeight 0 * ((6 / 5 : ℝ) * M1 * Real.pi ^ 2)
  have hC_pos : 0 < C_tail := by
    dsimp only [C_tail]
    positivity [recEqWeight_pos 0, hM1_pos, Real.pi_pos]
  refine ⟨C_tail, hC_pos, fun η hη hη1 c hc hc_le ↦ ?_⟩
  let hη_le : η ≤ 1 := by linarith
  let p := recNormalDensity η hη.le hη_le
  let S := arctanShadowingSystem c hc
  let K := recGlobalKernel η hη.le hη_le
  let fφ0 : PhaseState → ℝ := fun φ ↦ S.hazard φ * recEqWeight φ.2.1
  have hcpi : c * Real.pi ≤ 1 / 6 := by
    calc c * Real.pi ≤ (1 / (6 * Real.pi)) * Real.pi :=
          mul_le_mul_of_nonneg_right hc_le Real.pi_pos.le
      _ = 1 / 6 := by field_simp [Real.pi_pos.ne']
  have hQ_le : visibleFlux p (-recPhiR.2.1) ≤ 7 / 4 := by
    calc visibleFlux p (-recPhiR.2.1) ≤ ‖-recPhiR.2.1‖ := visibleFlux_le_norm _
      _ = 7 / 4 := by
          rw [recPhiR_vel, norm_neg, norm_smul, norm_stdE2, mul_one,
            Real.norm_of_nonneg (by norm_num)]
  have hfφ0_le : fφ0 (timeReverseState recPhiR) ≤ c * recEqWeight 0 := by
    dsimp only [fφ0, S]
    rw [arctanShadowingSystem_hazard_apply, timeReverseState_def]
    simp only [recPhiR_time, neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, div_one, recEqWeight_neg]
    exact mul_le_mul_of_nonneg_left (recEqWeight_le_zero _) hc.le
  have hmask_le : S.masking (timeReverseState recPhiR) ≤ 1 := S.masking_le_one _
  have hW_le : ENNReal.ofReal (visibleFlux p (-recPhiR.2.1)) *
        ENNReal.ofReal (fφ0 (timeReverseState recPhiR)) *
        ENNReal.ofReal (S.masking (timeReverseState recPhiR)) ≤
      ENNReal.ofReal ((7 / 4 : ℝ) * (c * recEqWeight 0)) := by
    have h1 := mul_le_mul (mul_le_mul (ENNReal.ofReal_le_ofReal hQ_le)
      (ENNReal.ofReal_le_ofReal hfφ0_le) bot_le bot_le)
      (ENNReal.ofReal_le_one.mpr hmask_le) bot_le bot_le
    simpa only [mul_one, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 7 / 4)] using h1
  have htail_le :
      (∑' k : ℕ, multiReflectionTermENN K S (k + 2)
          (timeReverseState recPhiR) (timeReverseState recPhiI)) ≤
        ENNReal.ofReal ((6 / 5 : ℝ) * M1 * Real.pi ^ 2 * c ^ 2) := by
    refine ennreal_tsum_le_of_sum_range_le fun N ↦ ?_
    calc ∑ k ∈ Finset.range N, multiReflectionTermENN K S (k + 2)
            (timeReverseState recPhiR) (timeReverseState recPhiI)
        ≤ ∑ k ∈ Finset.range N,
            ENNReal.ofReal ((M1 * Real.pi ^ 2 * c ^ 2) * (1 / 6 : ℝ) ^ k) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          refine (multiReflectionTermENN_rec_le hη hη_le hc (M := M1)
            (fun a b ↦ (hM_rec_le η hη.le hη_le a b).trans (le_max_left M_rec 1))
            (k + 2) _ _).trans (ENNReal.ofReal_le_ofReal ?_)
          have hpow : (c * Real.pi) ^ (k + 2) = Real.pi ^ 2 * c ^ 2 * (c * Real.pi) ^ k := by
            ring
          rw [hpow]
          calc M1 * (Real.pi ^ 2 * c ^ 2 * (c * Real.pi) ^ k)
              = (M1 * Real.pi ^ 2 * c ^ 2) * (c * Real.pi) ^ k := by ring
            _ ≤ (M1 * Real.pi ^ 2 * c ^ 2) * (1 / 6 : ℝ) ^ k :=
                mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (mul_nonneg hc.le Real.pi_pos.le) hcpi k)
                  (by positivity [hM1_pos])
      _ = ENNReal.ofReal
            (∑ k ∈ Finset.range N, (M1 * Real.pi ^ 2 * c ^ 2) * (1 / 6 : ℝ) ^ k) :=
          (ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity [hM1_pos]).symm
      _ ≤ ENNReal.ofReal ((6 / 5 : ℝ) * M1 * Real.pi ^ 2 * c ^ 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← Finset.mul_sum]
          calc (M1 * Real.pi ^ 2 * c ^ 2) * ∑ k ∈ Finset.range N, (1 / 6 : ℝ) ^ k
              ≤ (M1 * Real.pi ^ 2 * c ^ 2) * (6 / 5 : ℝ) :=
                mul_le_mul_of_nonneg_left (sum_range_one_sixth_le N) (by positivity [hM1_pos])
            _ = (6 / 5 : ℝ) * M1 * Real.pi ^ 2 * c ^ 2 := by ring
  calc (∑' k : ℕ, multiReflectionTermENN K S (k + 2)
          (timeReverseState recPhiR) (timeReverseState recPhiI)) *
        ENNReal.ofReal (visibleFlux p (-recPhiR.2.1)) *
        ENNReal.ofReal (fφ0 (timeReverseState recPhiR)) *
        ENNReal.ofReal (S.masking (timeReverseState recPhiR))
      = (∑' k : ℕ, multiReflectionTermENN K S (k + 2)
            (timeReverseState recPhiR) (timeReverseState recPhiI)) *
          (ENNReal.ofReal (visibleFlux p (-recPhiR.2.1)) *
            ENNReal.ofReal (fφ0 (timeReverseState recPhiR)) *
            ENNReal.ofReal (S.masking (timeReverseState recPhiR))) := by ring
    _ ≤ ENNReal.ofReal ((6 / 5 : ℝ) * M1 * Real.pi ^ 2 * c ^ 2) *
          ENNReal.ofReal ((7 / 4 : ℝ) * (c * recEqWeight 0)) :=
        mul_le_mul htail_le hW_le bot_le bot_le
    _ = ENNReal.ofReal (C_tail * c ^ 3) := by
        rw [← ENNReal.ofReal_mul (by positivity [hM1_pos])]
        congr 1; dsimp only [C_tail]; ring

private theorem singleReflectionKernel_recKernelImp_eq
    (pn : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ) :
    singleReflectionKernel recKernelImp pn = singleReflectionKernel recKernel pn := by
  ext φi φr
  rw [singleReflectionKernel_def, singleReflectionKernel_def]
  congr 1 with nL
  have h := recKernel_integrand_eq_recKernelImp pn φi φr nL
  rw [singleReflectionIntegrand_def, singleReflectionIntegrand_def] at h
  exact h

private theorem recGlobalKernel_eq_recKernelImp {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    recGlobalKernel η hη0 hη1 =
      singleReflectionKernel recKernelImp (fun _ ↦ recNormalDensity η hη0 hη1) :=
  (recGlobalKernel_eq_recKernel η hη0 hη1).trans (singleReflectionKernel_recKernelImp_eq _).symm

/-! ### 2. Main counterexamples for `lemma:reciprocity_multi_refl` (`n ≥ 2`) -/

private theorem ennreal_sum_two_le_tsum (f : ℕ → ℝ≥0∞) :
    f 0 + f 1 ≤ ∑' n : ℕ, f n := by
  rw [ENNReal.tsum_eq_iSup_nat]
  calc f 0 + f 1 = ∑ i ∈ Finset.range 2, f i := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]
    _ ≤ ⨆ N : ℕ, ∑ i ∈ Finset.range N, f i := le_iSup (fun N ↦ ∑ i ∈ Finset.range N, f i) 2

private theorem ennreal_tsum_le_two_add_tail (f : ℕ → ℝ≥0∞) :
    (∑' n : ℕ, f n) ≤ f 0 + f 1 + ∑' k : ℕ, f (k + 2) := by
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N ↦ ?_
  cases N with
  | zero => simp
  | succ n =>
    cases n with
    | zero =>
      rw [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      exact le_self_add.trans le_self_add
    | succ m =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have h01 : f (0 + 1) = f 1 := rfl
      have hshift : ∑ x ∈ Finset.range m, f (x + 1 + 1) = ∑ x ∈ Finset.range m, f (x + 2) := rfl
      rw [h01, hshift]
      have htail : ∑ x ∈ Finset.range m, f (x + 2) ≤ ∑' k : ℕ, f (k + 2) := by
        rw [ENNReal.tsum_eq_iSup_nat]
        exact le_iSup (fun N ↦ ∑ k ∈ Finset.range N, f (k + 2)) m
      calc (∑ x ∈ Finset.range m, f (x + 2)) + f 1 + f 0
          = f 0 + f 1 + ∑ x ∈ Finset.range m, f (x + 2) := by ac_rfl
        _ ≤ f 0 + f 1 + ∑' k : ℕ, f (k + 2) := add_le_add_right htail _

private theorem recCounterexample_core :
    ∃ (η : ℝ) (hη : 0 < η) (hη_le : η ≤ 1) (c : ℝ) (hc : 0 < c),
      η ≤ 1 / 100 ∧ c ≤ 1 / (6 * Real.pi) ∧
      let p := recNormalDensity η hη.le hη_le
      let S := arctanShadowingSystem c hc
      let K := singleReflectionKernel recKernelImp (fun _ ↦ p)
      let fφ0 : PhaseState → ℝ := fun φ ↦ S.hazard φ * recEqWeight φ.2.1
      ¬ IsGlobalReciprocal (multiReflectionTerm K S 1) (visibleFlux p) fφ0 S.masking ∧
      ¬ IsGlobalReciprocal (multiReflectionKernel K S) (visibleFlux p) fφ0 S.masking := by
  obtain ⟨L0, hL0_pos, hLHS_ge⟩ := recWeightedTerm1ENN_LHS_ge
  obtain ⟨C1, hC1_pos, hRem1_le⟩ := recRHS_Rem1_le
  obtain ⟨C2, hC2_pos, hRem2_le⟩ := recRHS_Rem2_le
  obtain ⟨C_tail, hC_tail_pos, hTail_le⟩ := recRHS_tail_le
  let η : ℝ := min (1 / 100 : ℝ) (L0 / (6 * (C1 + C2)))
  let c : ℝ := min (1 / (6 * Real.pi)) (L0 / (6 * C_tail))
  have hη : 0 < η := lt_min (by norm_num) (div_pos hL0_pos (by linarith))
  have hη1 : η ≤ 1 / 100 := min_le_left _ _
  have hη_rem : (C1 + C2) * η ≤ L0 / 6 := by
    have h1 : η ≤ L0 / (6 * (C1 + C2)) := min_le_right _ _
    have hpos : 0 < 6 * (C1 + C2) := by linarith
    have hmul : (6 * (C1 + C2)) * η ≤ L0 := (le_div_iff₀' hpos).mp h1
    linarith
  have hc : 0 < c := lt_min (div_pos one_pos (by positivity [Real.pi_pos]))
    (div_pos hL0_pos (by positivity [hC_tail_pos]))
  have hc_le : c ≤ 1 / (6 * Real.pi) := min_le_left _ _
  have hc_tail : C_tail * c ≤ L0 / 6 := by
    have h1 : c ≤ L0 / (6 * C_tail) := min_le_right _ _
    have hpos : 0 < 6 * C_tail := by linarith
    have hmul : (6 * C_tail) * c ≤ L0 := (le_div_iff₀' hpos).mp h1
    linarith
  have hη_le : η ≤ 1 := by linarith
  refine ⟨η, hη, hη_le, c, hc, hη1, hc_le, ?_, ?_⟩
  · intro hrec
    let p := recNormalDensity η hη.le hη_le
    let S := arctanShadowingSystem c hc
    let fφ0 : PhaseState → ℝ := fun φ ↦ S.hazard φ * recEqWeight φ.2.1
    rw [← recGlobalKernel_eq_recKernelImp hη.le hη_le] at hrec
    have hrec_pt := (IsGlobalReciprocal_iff _ _ _ _).mp hrec recPhiI recPhiR
    have hfin_L : multiReflectionTermENN (recGlobalKernel η hη.le hη_le) S 1
        recPhiI recPhiR ≠ ⊤ := by
      obtain ⟨M_rec, _, hM_rec_le⟩ := recGlobalKernel_le_bound
      exact ((multiReflectionTermENN_rec_le hη hη_le hc
        (hM_rec_le η hη.le hη_le) 1 recPhiI recPhiR).trans_lt ENNReal.ofReal_lt_top).ne
    have hfin_R : multiReflectionTermENN (recGlobalKernel η hη.le hη_le) S 1
        (timeReverseState recPhiR) (timeReverseState recPhiI) ≠ ⊤ := by
      obtain ⟨M_rec, _, hM_rec_le⟩ := recGlobalKernel_le_bound
      exact ((multiReflectionTermENN_rec_le hη hη_le hc
        (hM_rec_le η hη.le hη_le) 1 _ _).trans_lt ENNReal.ofReal_lt_top).ne
    have hnn_fφ0 : ∀ φ : PhaseState, 0 ≤ fφ0 φ := fun φ ↦
      mul_nonneg (S.hazard_nonneg φ) (recEqWeight_pos φ.2.1).le
    have hENN : recWeightedTerm1ENN η hη.le hη_le c hc recPhiI recPhiR =
        recWeightedTerm1ENN η hη.le hη_le c hc
          (timeReverseState recPhiR) (timeReverseState recPhiI) := by
      have hof := congrArg ENNReal.ofReal hrec_pt
      rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (multiReflectionTerm_nonneg _ _ _ _ _)
            (visibleFlux_nonneg (fun _ ↦ p.apply_nonneg _) _)) (hnn_fφ0 _)),
        ENNReal.ofReal_mul (mul_nonneg (multiReflectionTerm_nonneg _ _ _ _ _)
          (visibleFlux_nonneg (fun _ ↦ p.apply_nonneg _) _)),
        ENNReal.ofReal_mul (multiReflectionTerm_nonneg _ _ _ _ _),
        ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (multiReflectionTerm_nonneg _ _ _ _ _)
            (visibleFlux_nonneg (fun _ ↦ p.apply_nonneg _) _)) (hnn_fφ0 _)),
        ENNReal.ofReal_mul (mul_nonneg (multiReflectionTerm_nonneg _ _ _ _ _)
          (visibleFlux_nonneg (fun _ ↦ p.apply_nonneg _) _)),
        ENNReal.ofReal_mul (multiReflectionTerm_nonneg _ _ _ _ _)] at hof
      rw [multiReflectionTerm_def, multiReflectionTerm_def, ENNReal.ofReal_toReal hfin_L,
        ENNReal.ofReal_toReal hfin_R] at hof
      dsimp only [p, S, fφ0] at hof
      rw [timeReverseState_snd] at hof
      rw [recWeightedTerm1ENN_def, recWeightedTerm1ENN_def, timeReverseState_snd]
      dsimp only at hof ⊢
      exact hof
    have hLHS := hLHS_ge η hη hη1 c hc hc_le
    have hR1 := hRem1_le η hη hη1 c hc
    have hR2 := hRem2_le η hη hη1 c hc
    have hWW := recRHS_WW_le_one_third_LHS hη hη1 hc
    have hSplit := recRHS_eq_WW_add_rem η hη.le hη_le c hc
    have hL_ne : recWeightedTerm1ENN η hη.le hη_le c hc recPhiI recPhiR ≠ ⊤ := by
      rw [recWeightedTerm1ENN_def]
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hfin_L
        ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
    have hIneq : recWeightedTerm1ENN η hη.le hη_le c hc recPhiI recPhiR ≤
        ENNReal.ofReal (1 / 3 : ℝ) *
          recWeightedTerm1ENN η hη.le hη_le c hc recPhiI recPhiR +
        ENNReal.ofReal ((C1 + C2) * η * c ^ 2) := by
      calc recWeightedTerm1ENN η hη.le hη_le c hc recPhiI recPhiR
          = recRHS_WW η hη.le hη_le c hc + recRHS_Rem1 η hη.le hη_le c hc +
              recRHS_Rem2 η hη.le hη_le c hc := by rw [hENN, hSplit]
        _ ≤ ENNReal.ofReal (1 / 3 : ℝ) *
              recWeightedTerm1ENN η hη.le hη_le c hc recPhiI recPhiR +
              (ENNReal.ofReal (C1 * η * c ^ 2) + ENNReal.ofReal (C2 * η * c ^ 2)) := by
            rw [add_assoc]; exact add_le_add hWW (add_le_add hR1 hR2)
        _ = ENNReal.ofReal (1 / 3 : ℝ) *
              recWeightedTerm1ENN η hη.le hη_le c hc recPhiI recPhiR +
              ENNReal.ofReal ((C1 + C2) * η * c ^ 2) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 2; ring
    have hsplit_one :
        recWeightedTerm1ENN η hη.le hη_le c hc recPhiI recPhiR =
          ENNReal.ofReal (1 / 3 : ℝ) *
              recWeightedTerm1ENN η hη.le hη_le c hc recPhiI recPhiR +
            ENNReal.ofReal (2 / 3 : ℝ) *
              recWeightedTerm1ENN η hη.le hη_le c hc recPhiI recPhiR := by
      rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        show (1 / 3 : ℝ) + 2 / 3 = 1 by norm_num, ENNReal.ofReal_one, one_mul]
    nth_rw 1 [hsplit_one] at hIneq
    have h23 := (ENNReal.add_le_add_iff_left
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hL_ne)).mp hIneq
    have hnum : ENNReal.ofReal ((2 / 3 : ℝ) * L0 * c ^ 2) ≤
        ENNReal.ofReal ((C1 + C2) * η * c ^ 2) := by
      calc ENNReal.ofReal ((2 / 3 : ℝ) * L0 * c ^ 2)
          = ENNReal.ofReal (2 / 3 : ℝ) * ENNReal.ofReal (L0 * c ^ 2) := by
            rw [← ENNReal.ofReal_mul (by norm_num), mul_assoc]
        _ ≤ ENNReal.ofReal (2 / 3 : ℝ) *
              recWeightedTerm1ENN η hη.le hη_le c hc recPhiI recPhiR := mul_le_mul_right hLHS _
        _ ≤ ENNReal.ofReal ((C1 + C2) * η * c ^ 2) := h23
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hnum
    have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
    nlinarith
  · intro hrec
    let p := recNormalDensity η hη.le hη_le
    let S := arctanShadowingSystem c hc
    let fφ0 : PhaseState → ℝ := fun φ ↦ S.hazard φ * recEqWeight φ.2.1
    rw [← recGlobalKernel_eq_recKernelImp hη.le hη_le] at hrec
    have hrec_pt := (IsGlobalReciprocal_iff _ _ _ _).mp hrec recPhiI recPhiR
    have hfin_L : multiReflectionKernelENN (recGlobalKernel η hη.le hη_le) S
        recPhiI recPhiR < ⊤ :=
      multiReflectionKernelENN_rec_lt_top hη hη_le hc hc_le recPhiI recPhiR
    have hfin_R : multiReflectionKernelENN (recGlobalKernel η hη.le hη_le) S
        (timeReverseState recPhiR) (timeReverseState recPhiI) < ⊤ :=
      multiReflectionKernelENN_rec_lt_top hη hη_le hc hc_le _ _
    have hnn_fφ0 : ∀ φ : PhaseState, 0 ≤ fφ0 φ := fun φ ↦
      mul_nonneg (S.hazard_nonneg φ) (recEqWeight_pos φ.2.1).le
    have hENN :
        multiReflectionKernelENN (recGlobalKernel η hη.le hη_le) S recPhiI recPhiR *
            ENNReal.ofReal (visibleFlux p recPhiI.2.1) * ENNReal.ofReal (fφ0 recPhiI) *
            ENNReal.ofReal (S.masking recPhiI) =
          multiReflectionKernelENN (recGlobalKernel η hη.le hη_le) S
              (timeReverseState recPhiR) (timeReverseState recPhiI) *
            ENNReal.ofReal (visibleFlux p (-recPhiR.2.1)) *
            ENNReal.ofReal (fφ0 (timeReverseState recPhiR)) *
            ENNReal.ofReal (S.masking (timeReverseState recPhiR)) := by
      have hof := congrArg ENNReal.ofReal hrec_pt
      rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (multiReflectionKernel_nonneg _ _ |>.apply _ _)
            (visibleFlux_nonneg (fun _ ↦ p.apply_nonneg _) _)) (hnn_fφ0 _)),
        ENNReal.ofReal_mul (mul_nonneg (multiReflectionKernel_nonneg _ _ |>.apply _ _)
          (visibleFlux_nonneg (fun _ ↦ p.apply_nonneg _) _)),
        ENNReal.ofReal_mul (multiReflectionKernel_nonneg _ _ |>.apply _ _),
        ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (multiReflectionKernel_nonneg _ _ |>.apply _ _)
            (visibleFlux_nonneg (fun _ ↦ p.apply_nonneg _) _)) (hnn_fφ0 _)),
        ENNReal.ofReal_mul (mul_nonneg (multiReflectionKernel_nonneg _ _ |>.apply _ _)
          (visibleFlux_nonneg (fun _ ↦ p.apply_nonneg _) _)),
        ENNReal.ofReal_mul (multiReflectionKernel_nonneg _ _ |>.apply _ _)] at hof
      rw [multiReflectionKernel_def, multiReflectionKernel_def,
        ENNReal.ofReal_toReal hfin_L.ne, ENNReal.ofReal_toReal hfin_R.ne] at hof
      exact hof
    let W_L := ENNReal.ofReal (visibleFlux p recPhiI.2.1) * ENNReal.ofReal (fφ0 recPhiI) *
      ENNReal.ofReal (S.masking recPhiI)
    let W_R := ENNReal.ofReal (visibleFlux p (-recPhiR.2.1)) *
      ENNReal.ofReal (fφ0 (timeReverseState recPhiR)) *
      ENNReal.ofReal (S.masking (timeReverseState recPhiR))
    let term0_L := multiReflectionTermENN (recGlobalKernel η hη.le hη_le) S 0
      recPhiI recPhiR * W_L
    let term0_R := multiReflectionTermENN (recGlobalKernel η hη.le hη_le) S 0
      (timeReverseState recPhiR) (timeReverseState recPhiI) * W_R
    have h0_eq : term0_L = term0_R := by
      dsimp only [term0_L, term0_R, W_L, W_R]
      rw [recGlobalKernel_eq_recKernelImp hη.le hη_le]
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc]
      refine multiReflectionTermENN_zero_reciprocal recKernelImp_nonneg recKernelImp_impermeable
        (fun nL ↦ ?_) (fun _ nL ↦ p.apply_nonneg nL) (fun _ ↦ p.integrable) (fun _ ↦ rfl)
        hnn_fφ0 (arctanShadowingSystem_hasTimeReversalSymmetry c hc)
      have heq_f : (fun φ ↦ fφ0 (transformPhaseState (localFrameIsoOfNormal nL).symm φ)) = fφ0 :=
        funext fun φ ↦ by
          simp [fφ0, S, arctanShadowingSystem_hazard_apply, transformPhaseState_def]
      rw [heq_f]
      exact recKernelImp_pointwiseReciprocal c hc
    have h0_ne : term0_L ≠ ⊤ := by
      dsimp only [term0_L, W_L]
      rw [multiReflectionTermENN_zero]
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
          ENNReal.ofReal_ne_top)
    have hL_split :
        term0_L + recWeightedTerm1ENN η hη.le hη_le c hc recPhiI recPhiR ≤
          term0_L + recWeightedTerm1ENN η hη.le hη_le c hc
              (timeReverseState recPhiR) (timeReverseState recPhiI) +
            (∑' k : ℕ, multiReflectionTermENN (recGlobalKernel η hη.le hη_le) S (k + 2)
                (timeReverseState recPhiR) (timeReverseState recPhiI)) *
              ENNReal.ofReal (visibleFlux p (-recPhiR.2.1)) *
              ENNReal.ofReal (fφ0 (timeReverseState recPhiR)) *
              ENNReal.ofReal (S.masking (timeReverseState recPhiR)) := by
      have hsubL :
          multiReflectionTermENN (recGlobalKernel η hη.le hη_le) S 0 recPhiI recPhiR +
            multiReflectionTermENN (recGlobalKernel η hη.le hη_le) S 1 recPhiI recPhiR ≤
          multiReflectionKernelENN (recGlobalKernel η hη.le hη_le) S recPhiI recPhiR := by
        rw [multiReflectionKernelENN_def]
        exact ennreal_sum_two_le_tsum
          (fun n ↦ multiReflectionTermENN (recGlobalKernel η hη.le hη_le) S n recPhiI recPhiR)
      have hsubR :
          multiReflectionKernelENN (recGlobalKernel η hη.le hη_le) S
              (timeReverseState recPhiR) (timeReverseState recPhiI) ≤
            multiReflectionTermENN (recGlobalKernel η hη.le hη_le) S 0
                (timeReverseState recPhiR) (timeReverseState recPhiI) +
              multiReflectionTermENN (recGlobalKernel η hη.le hη_le) S 1
                (timeReverseState recPhiR) (timeReverseState recPhiI) +
              ∑' k : ℕ, multiReflectionTermENN (recGlobalKernel η hη.le hη_le) S (k + 2)
                (timeReverseState recPhiR) (timeReverseState recPhiI) := by
        rw [multiReflectionKernelENN_def]
        exact ennreal_tsum_le_two_add_tail (fun n ↦ multiReflectionTermENN
          (recGlobalKernel η hη.le hη_le) S n (timeReverseState recPhiR) (timeReverseState recPhiI))
      calc term0_L + recWeightedTerm1ENN η hη.le hη_le c hc recPhiI recPhiR
          = (multiReflectionTermENN (recGlobalKernel η hη.le hη_le) S 0 recPhiI recPhiR +
              multiReflectionTermENN (recGlobalKernel η hη.le hη_le) S 1 recPhiI recPhiR) *
              W_L := by
            dsimp only [term0_L, W_L]; rw [recWeightedTerm1ENN_def]; ring
        _ ≤ multiReflectionKernelENN (recGlobalKernel η hη.le hη_le) S recPhiI recPhiR *
              W_L := mul_le_mul_left hsubL W_L
        _ = multiReflectionKernelENN (recGlobalKernel η hη.le hη_le) S
              (timeReverseState recPhiR) (timeReverseState recPhiI) * W_R := by
            simpa only [W_L, W_R, mul_assoc] using hENN
        _ ≤ (multiReflectionTermENN (recGlobalKernel η hη.le hη_le) S 0
                (timeReverseState recPhiR) (timeReverseState recPhiI) +
              multiReflectionTermENN (recGlobalKernel η hη.le hη_le) S 1
                (timeReverseState recPhiR) (timeReverseState recPhiI) +
              ∑' k : ℕ, multiReflectionTermENN (recGlobalKernel η hη.le hη_le) S (k + 2)
                (timeReverseState recPhiR) (timeReverseState recPhiI)) * W_R :=
            mul_le_mul_left hsubR W_R
        _ = term0_L + recWeightedTerm1ENN η hη.le hη_le c hc
              (timeReverseState recPhiR) (timeReverseState recPhiI) +
            (∑' k : ℕ, multiReflectionTermENN (recGlobalKernel η hη.le hη_le) S (k + 2)
                (timeReverseState recPhiR) (timeReverseState recPhiI)) *
              ENNReal.ofReal (visibleFlux p (-recPhiR.2.1)) *
              ENNReal.ofReal (fφ0 (timeReverseState recPhiR)) *
              ENNReal.ofReal (S.masking (timeReverseState recPhiR)) := by
            rw [h0_eq]
            dsimp only [term0_R, W_R, p, S, fφ0]
            rw [recWeightedTerm1ENN_def, timeReverseState_snd]
            ring
    rw [add_assoc] at hL_split
    have hcancel := (ENNReal.add_le_add_iff_left h0_ne).mp hL_split
    have hLHS := hLHS_ge η hη hη1 c hc hc_le
    have hR1 := hRem1_le η hη hη1 c hc
    have hR2 := hRem2_le η hη hη1 c hc
    have hWW := recRHS_WW_le_one_third_LHS hη hη1 hc
    have hSplit := recRHS_eq_WW_add_rem η hη.le hη_le c hc
    have hT := hTail_le η hη hη1 c hc hc_le
    have hL_ne : recWeightedTerm1ENN η hη.le hη_le c hc recPhiI recPhiR ≠ ⊤ := by
      rw [recWeightedTerm1ENN_def]
      have hf : multiReflectionTermENN (recGlobalKernel η hη.le hη_le) S 1
          recPhiI recPhiR ≠ ⊤ := by
        obtain ⟨M_rec, _, hM_rec_le⟩ := recGlobalKernel_le_bound
        exact ((multiReflectionTermENN_rec_le hη hη_le hc
          (hM_rec_le η hη.le hη_le) 1 recPhiI recPhiR).trans_lt ENNReal.ofReal_lt_top).ne
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hf
        ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
    have hIneq : recWeightedTerm1ENN η hη.le hη_le c hc recPhiI recPhiR ≤
        ENNReal.ofReal (1 / 3 : ℝ) *
          recWeightedTerm1ENN η hη.le hη_le c hc recPhiI recPhiR +
        ENNReal.ofReal ((C1 + C2) * η * c ^ 2 + C_tail * c ^ 3) := by
      calc recWeightedTerm1ENN η hη.le hη_le c hc recPhiI recPhiR
          ≤ (recRHS_WW η hη.le hη_le c hc + recRHS_Rem1 η hη.le hη_le c hc +
                recRHS_Rem2 η hη.le hη_le c hc) +
              (∑' k : ℕ, multiReflectionTermENN (recGlobalKernel η hη.le hη_le) S (k + 2)
                  (timeReverseState recPhiR) (timeReverseState recPhiI)) *
                ENNReal.ofReal (visibleFlux p (-recPhiR.2.1)) *
                ENNReal.ofReal (fφ0 (timeReverseState recPhiR)) *
                ENNReal.ofReal (S.masking (timeReverseState recPhiR)) := by
            rwa [← hSplit]
        _ ≤ ENNReal.ofReal (1 / 3 : ℝ) *
              recWeightedTerm1ENN η hη.le hη_le c hc recPhiI recPhiR +
              ((ENNReal.ofReal (C1 * η * c ^ 2) + ENNReal.ofReal (C2 * η * c ^ 2)) +
                ENNReal.ofReal (C_tail * c ^ 3)) := by
            rw [add_assoc _ (recRHS_Rem1 _ _ _ _ _), add_assoc]
            exact add_le_add hWW (add_le_add (add_le_add hR1 hR2) hT)
        _ = ENNReal.ofReal (1 / 3 : ℝ) *
              recWeightedTerm1ENN η hη.le hη_le c hc recPhiI recPhiR +
              ENNReal.ofReal ((C1 + C2) * η * c ^ 2 + C_tail * c ^ 3) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 2; ring
    have hsplit_one :
        recWeightedTerm1ENN η hη.le hη_le c hc recPhiI recPhiR =
          ENNReal.ofReal (1 / 3 : ℝ) *
              recWeightedTerm1ENN η hη.le hη_le c hc recPhiI recPhiR +
            ENNReal.ofReal (2 / 3 : ℝ) *
              recWeightedTerm1ENN η hη.le hη_le c hc recPhiI recPhiR := by
      rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        show (1 / 3 : ℝ) + 2 / 3 = 1 by norm_num, ENNReal.ofReal_one, one_mul]
    nth_rw 1 [hsplit_one] at hIneq
    have h23 := (ENNReal.add_le_add_iff_left
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hL_ne)).mp hIneq
    have hnum : ENNReal.ofReal ((2 / 3 : ℝ) * L0 * c ^ 2) ≤
        ENNReal.ofReal ((C1 + C2) * η * c ^ 2 + C_tail * c ^ 3) := by
      calc ENNReal.ofReal ((2 / 3 : ℝ) * L0 * c ^ 2)
          = ENNReal.ofReal (2 / 3 : ℝ) * ENNReal.ofReal (L0 * c ^ 2) := by
            rw [← ENNReal.ofReal_mul (by norm_num), mul_assoc]
        _ ≤ ENNReal.ofReal (2 / 3 : ℝ) *
              recWeightedTerm1ENN η hη.le hη_le c hc recPhiI recPhiR := mul_le_mul_right hLHS _
        _ ≤ ENNReal.ofReal ((C1 + C2) * η * c ^ 2 + C_tail * c ^ 3) := h23
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hnum
    have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
    have hct : C_tail * c ^ 3 ≤ (L0 / 6) * c ^ 2 := by
      calc C_tail * c ^ 3 = (C_tail * c) * c ^ 2 := by ring
        _ ≤ (L0 / 6) * c ^ 2 := mul_le_mul_of_nonneg_right hc_tail hc2.le
    nlinarith

private theorem recNormal_escape_and_normalised {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    {c : ℝ} (hc : 0 < c) :
    let p : NormalDensity := recNormalDensity η hη.le hη1
    let S : ShadowingSystem := arctanShadowingSystem c hc
    let fφ0 : PhaseState → ℝ := fun φ ↦ S.hazard φ * recEqWeight φ.2.1
    let ε : ℝ := Real.exp (-c * Real.pi) / 2
    0 < ε ∧ ε ≤ 1 ∧
      IsNormalisedOn (singleReflectionKernel recKernel (fun _ ↦ p))
        (fun φ ↦ 0 < visibleFlux p φ.2.1) ∧
      IsNormalisedOn (singleReflectionKernel recKernelImp (fun _ ↦ p))
        (fun φ ↦ 0 < visibleFlux p φ.2.1) ∧
      HasEscapeLowerBoundOn (singleReflectionKernel recKernel (fun _ ↦ p)) S
        (fun φ ↦ 0 < visibleFlux p φ.2.1) ε ∧
      IsNormalisedOn (multiReflectionKernel (singleReflectionKernel recKernel (fun _ ↦ p)) S)
        (fun φ ↦ 0 < visibleFlux p φ.2.1) ∧
      IsNormalisedOn (multiReflectionKernel (singleReflectionKernel recKernelImp (fun _ ↦ p)) S)
        (fun φ ↦ 0 < visibleFlux p φ.2.1) ∧
      IsPointwiseReciprocal (singleReflectionKernel recKernelImp (fun _ ↦ p))
        (visibleFlux p) fφ0 ∧
      IsGlobalReciprocal
        (multiReflectionTerm (singleReflectionKernel recKernelImp (fun _ ↦ p)) S 0)
        (visibleFlux p) fφ0 S.masking := by
  intro p S fφ0 ε
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hε_le : ε ≤ 1 := by
    dsimp [ε]
    have hexp : Real.exp (-c * Real.pi) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hc, Real.pi_pos])
    linarith
  have hm_int : Measurable (fun q : (PhaseState × PhaseState) × UnitSphere 3 ↦
      singleReflectionIntegrand recKernel (fun _ ↦ p) q.1.1 q.1.2 q.2) := by
    have heq : (fun q : (PhaseState × PhaseState) × UnitSphere 3 ↦
          singleReflectionIntegrand recKernel (fun _ ↦ p) q.1.1 q.1.2 q.2) =
        fun q ↦ singleReflectionIntegrand recKernelImp (fun _ ↦ p) q.1.1 q.1.2 q.2 := by
      ext q; exact (recKernel_integrand_eq_recKernelImp _ q.1.1 q.1.2 q.2).symm
    rw [heq]
    exact measurable_singleReflectionIntegrand_recKernelImp η hη.le hη1
  have hsingle_norm : IsNormalisedOn (singleReflectionKernel recKernel (fun _ ↦ p))
      (fun φ ↦ 0 < visibleFlux p φ.2.1) := by
    refine singleReflectionKernel_normalisedOn_of_aesm recKernel_nonneg recKernel_normalised
      (fun _ nL ↦ p.apply_nonneg nL) (fun _ ↦ p.integrable) (fun _ hQ ↦ hQ) fun φi _ ↦ ?_
    exact (hm_int.comp ((measurable_const.prodMk measurable_fst).prodMk
      measurable_snd)).aestronglyMeasurable
  have hkernel_eq : singleReflectionKernel recKernelImp (fun _ ↦ p) =
      singleReflectionKernel recKernel (fun _ ↦ p) :=
    singleReflectionKernel_recKernelImp_eq _
  have hsingle_imp_norm : IsNormalisedOn (singleReflectionKernel recKernelImp (fun _ ↦ p))
      (fun φ ↦ 0 < visibleFlux p φ.2.1) := by
    simpa only [hkernel_eq] using hsingle_norm
  have hmeas := arctanShadowingSystem_meas c hc
  have hS_int := arctanShadowingSystem_hasShadowingIntegralCondition c hc
  have hcond_esc : ∀ φi : PhaseState, 0 < visibleFlux p φi.2.1 → ε < ∫ φr : PhaseState,
      (∫ nL : UnitSphere 3, singleReflectionIntegrand recKernel (fun _ ↦ p) φi φr nL
        ∂(sphereMeasure 3)) * S.onePoint φr := by
    intro φi hQi
    have hint_k : Integrable (singleReflectionKernel recKernel (fun _ ↦ p) φi) :=
      ((IsNormalisedOn_iff _ _).mp hsingle_norm φi hQi).1
    have h1_k : ∫ φr : PhaseState, singleReflectionKernel recKernel (fun _ ↦ p) φi φr = 1 :=
      ((IsNormalisedOn_iff _ _).mp hsingle_norm φi hQi).2
    have h2ε : ∫ φr : PhaseState,
        (2 * ε) * singleReflectionKernel recKernel (fun _ ↦ p) φi φr = 2 * ε := by
      rw [integral_const_mul, h1_k, mul_one]
    have hle : ∫ φr : PhaseState,
        (2 * ε) * singleReflectionKernel recKernel (fun _ ↦ p) φi φr ≤
        ∫ φr : PhaseState, singleReflectionKernel recKernel (fun _ ↦ p) φi φr * S.onePoint φr := by
      refine integral_mono (hint_k.const_mul _) ?_ fun φr ↦ ?_
      · exact (hint_k.bdd_mul hmeas.2.1.aestronglyMeasurable (ae_of_all _ fun φr ↦ by
          rw [Real.norm_of_nonneg (S.onePoint_nonneg φr)]; exact S.onePoint_le_one φr)).congr
          (ae_of_all _ fun φr ↦ mul_comm _ _)
      · have hk_nn :=
          (singleReflectionKernel_nonneg recKernel_nonneg (fun _ nL ↦ p.apply_nonneg nL)).apply
            φi φr
        have hs_ge : 2 * ε ≤ S.onePoint φr := by
          dsimp [ε]; rw [mul_div_cancel₀ _ (by norm_num)]
          exact arctanShadowingSystem_onePoint_ge_exp_neg_pi c hc φr
        calc (2 * ε) * singleReflectionKernel recKernel (fun _ ↦ p) φi φr
            = singleReflectionKernel recKernel (fun _ ↦ p) φi φr * (2 * ε) := mul_comm _ _
          _ ≤ singleReflectionKernel recKernel (fun _ ↦ p) φi φr * S.onePoint φr :=
              mul_le_mul_of_nonneg_left hs_ge hk_nn
    have hfun_lhs : (fun φr ↦ (∫ nL : UnitSphere 3,
        singleReflectionIntegrand recKernel (fun _ ↦ p) φi φr nL ∂(sphereMeasure 3)) *
        S.onePoint φr) =
        fun φr ↦ singleReflectionKernel recKernel (fun _ ↦ p) φi φr * S.onePoint φr := by
      ext φr; rw [singleReflectionKernel_def]
    rw [hfun_lhs]
    linarith
  have hesc : HasEscapeLowerBoundOn (singleReflectionKernel recKernel (fun _ ↦ p)) S
      (fun φ ↦ 0 < visibleFlux p φ.2.1) ε :=
    hasEscapeLowerBoundOn_singleReflection recKernel_nonneg recKernel_normalised
      (fun _ nL ↦ p.apply_nonneg nL) (fun _ ↦ p.integrable) hmeas.2.1.aestronglyMeasurable
      (fun φ _ ↦ (hm_int.comp ((measurable_const.prodMk measurable_fst).prodMk
        measurable_snd)).aestronglyMeasurable) hcond_esc
  have hmulti_norm : IsNormalisedOn
      (multiReflectionKernel (singleReflectionKernel recKernel (fun _ ↦ p)) S)
      (fun φ ↦ 0 < visibleFlux p φ.2.1) :=
    multiReflectionKernel_normalisedOn_singleReflection recKernel_nonneg recKernel_normalised
      (fun _ nL ↦ p.apply_nonneg nL) (fun _ ↦ p.integrable)
      (fun _ hv ↦ visibleFlux_recNormalDensity_pos hη hη1 hv)
      hm_int hmeas.1 hmeas.2.1 hmeas.2.2 hS_int hε_pos hε_le hcond_esc
  have hmulti_imp_norm : IsNormalisedOn
      (multiReflectionKernel (singleReflectionKernel recKernelImp (fun _ ↦ p)) S)
      (fun φ ↦ 0 < visibleFlux p φ.2.1) := by
    simpa only [hkernel_eq] using hmulti_norm
  have hfφ0_inv : ∀ (e : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
      (φ : PhaseState), fφ0 (transformPhaseState e φ) = fφ0 φ := fun e φ ↦ by
    simp [fφ0, S, arctanShadowingSystem_hazard_apply, transformPhaseState_def]
  have hsingle_rec : IsPointwiseReciprocal (singleReflectionKernel recKernelImp (fun _ ↦ p))
      (visibleFlux p) fφ0 := by
    rw [IsPointwiseReciprocal_iff]; intro φi φr
    exact singleReflectionKernel_pointwiseReciprocal_of_rotInv recKernelImp_impermeable
      (recKernelImp_pointwiseReciprocal c hc) hfφ0_inv (fun _ nL ↦ p.apply_nonneg nL)
      (fun _ ↦ p.integrable) (fun _ ↦ rfl)
  have hmulti0_rec : IsGlobalReciprocal
      (multiReflectionTerm (singleReflectionKernel recKernelImp (fun _ ↦ p)) S 0)
      (visibleFlux p) fφ0 S.masking := by
    refine isGlobalReciprocal_multiReflectionTerm_zero_of_normalDensity p recKernelImp_nonneg
      recKernelImp_impermeable (fun nL ↦ ?_) (arctanShadowingSystem_hasTimeReversalSymmetry c hc)
    rw [show (fun φ ↦ fφ0 (transformPhaseState (localFrameIsoOfNormal nL).symm φ)) = fφ0 from
      funext fun φ ↦ hfφ0_inv _ φ]
    exact recKernelImp_pointwiseReciprocal c hc
  exact ⟨hε_pos, hε_le, hsingle_norm, hsingle_imp_norm, hesc, hmulti_norm, hmulti_imp_norm,
    hsingle_rec, hmulti0_rec⟩

private theorem arctanShadowingSystem_admissible (c : ℝ) (hc : 0 < c) :
    let S := arctanShadowingSystem c hc
    HasShadowingLimits S ∧ HasTimeReversalSymmetry S ∧ HasShadowingReciprocity S ∧
      HasCorrectedHazardRate S ∧ HasShadowingIntegralCondition S :=
  ⟨arctanShadowingSystem_hasShadowingLimits c hc,
    arctanShadowingSystem_hasTimeReversalSymmetry c hc,
    arctanShadowingSystem_hasShadowingReciprocity c hc,
    arctanShadowingSystem_hasCorrectedHazardRate c hc,
    arctanShadowingSystem_hasShadowingIntegralCondition c hc⟩

/-- Claimed `n = 2` global reciprocity (`lemma:reciprocity_multi_refl`, `sn-article.tex:1886-2340`)
for `multiReflectionTerm ... 1` under all standing single-scale and `n = 1` reciprocity
hypotheses. -/
def MultiReflectionN2ReciprocityClaim : Prop :=
  ∀ (p : NormalDensity) (S : ShadowingSystem) (KL : PhaseKernel) (fφ0 : PhaseState → ℝ),
    (∀ φ : PhaseState, 0 ≤ fφ0 φ) →
    IsImpermeable KL stdE2 →
    IsNormalisedOn KL (fun φ ↦ ⟪φ.2.1, stdE2⟫_ℝ ≠ 0) →
    IsNonneg KL →
    IsPointwiseReciprocal KL (fun v ↦ visibleFluxSmooth v stdE2) fφ0 →
    HasShadowingLimits S →
    HasTimeReversalSymmetry S →
    HasShadowingReciprocity S →
    HasCorrectedHazardRate S →
    HasShadowingIntegralCondition S →
    (∀ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 → 0 < visibleFlux p v) →
    IsGlobalReciprocal (multiReflectionTerm (singleReflectionKernel KL (fun _ ↦ p)) S 0)
      (visibleFlux p) fφ0 S.masking →
    IsGlobalReciprocal (multiReflectionTerm (singleReflectionKernel KL (fun _ ↦ p)) S 1)
      (visibleFlux p) fφ0 S.masking

theorem MultiReflectionN2ReciprocityClaim_def :
    MultiReflectionN2ReciprocityClaim =
      (∀ (p : NormalDensity) (S : ShadowingSystem) (KL : PhaseKernel) (fφ0 : PhaseState → ℝ),
        (∀ φ : PhaseState, 0 ≤ fφ0 φ) →
        IsImpermeable KL stdE2 →
        IsNormalisedOn KL (fun φ ↦ ⟪φ.2.1, stdE2⟫_ℝ ≠ 0) →
        IsNonneg KL →
        IsPointwiseReciprocal KL (fun v ↦ visibleFluxSmooth v stdE2) fφ0 →
        HasShadowingLimits S →
        HasTimeReversalSymmetry S →
        HasShadowingReciprocity S →
        HasCorrectedHazardRate S →
        HasShadowingIntegralCondition S →
        (∀ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 → 0 < visibleFlux p v) →
        IsGlobalReciprocal (multiReflectionTerm (singleReflectionKernel KL (fun _ ↦ p)) S 0)
          (visibleFlux p) fφ0 S.masking →
        IsGlobalReciprocal (multiReflectionTerm (singleReflectionKernel KL (fun _ ↦ p)) S 1)
          (visibleFlux p) fφ0 S.masking) := by
  rw [MultiReflectionN2ReciprocityClaim]

/-- Claimed full-series global reciprocity (`lemma:reciprocity_multi_refl`,
`sn-article.tex:1886-2340`) for impermeable, on-cone normalized, pointwise-reciprocal local
kernels. -/
def MultiReflectionImpermeableReciprocityClaim : Prop :=
  ∀ (p : NormalDensity) (S : ShadowingSystem) (KL : PhaseKernel) (fφ0 : PhaseState → ℝ),
    (∀ φ : PhaseState, 0 ≤ fφ0 φ) →
    IsImpermeable KL stdE2 →
    IsNormalisedOn KL (fun φ ↦ ⟪φ.2.1, stdE2⟫_ℝ ≠ 0) →
    IsNonneg KL →
    IsPointwiseReciprocal KL (fun v ↦ visibleFluxSmooth v stdE2) fφ0 →
    HasShadowingLimits S →
    HasTimeReversalSymmetry S →
    HasShadowingReciprocity S →
    HasCorrectedHazardRate S →
    HasShadowingIntegralCondition S →
    IsNormalisedOn (multiReflectionKernel (singleReflectionKernel KL (fun _ ↦ p)) S)
      (fun φ ↦ 0 < visibleFlux p φ.2.1) →
    IsNonneg (multiReflectionKernel (singleReflectionKernel KL (fun _ ↦ p)) S) →
    IsGlobalReciprocal
      (multiReflectionKernel (singleReflectionKernel KL (fun _ ↦ p)) S)
      (visibleFlux p) fφ0 S.masking

theorem MultiReflectionImpermeableReciprocityClaim_def :
    MultiReflectionImpermeableReciprocityClaim =
      (∀ (p : NormalDensity) (S : ShadowingSystem) (KL : PhaseKernel) (fφ0 : PhaseState → ℝ),
        (∀ φ : PhaseState, 0 ≤ fφ0 φ) →
        IsImpermeable KL stdE2 →
        IsNormalisedOn KL (fun φ ↦ ⟪φ.2.1, stdE2⟫_ℝ ≠ 0) →
        IsNonneg KL →
        IsPointwiseReciprocal KL (fun v ↦ visibleFluxSmooth v stdE2) fφ0 →
        HasShadowingLimits S →
        HasTimeReversalSymmetry S →
        HasShadowingReciprocity S →
        HasCorrectedHazardRate S →
        HasShadowingIntegralCondition S →
        IsNormalisedOn (multiReflectionKernel (singleReflectionKernel KL (fun _ ↦ p)) S)
          (fun φ ↦ 0 < visibleFlux p φ.2.1) →
        IsNonneg (multiReflectionKernel (singleReflectionKernel KL (fun _ ↦ p)) S) →
        IsGlobalReciprocal
          (multiReflectionKernel (singleReflectionKernel KL (fun _ ↦ p)) S)
          (visibleFlux p) fφ0 S.masking) := by
  rw [MultiReflectionImpermeableReciprocityClaim]

/-- Claimed full-series global reciprocity (`lemma:reciprocity_multi_refl`,
`sn-article.tex:1886-2340`) for local kernels in `pointwiseScatteringKernelSet` with uniform
escape lower bound `ε`. -/
def MultiReflectionPointwiseReciprocityClaim : Prop :=
  ∀ (p : NormalDensity) (S : ShadowingSystem) (KL : PhaseKernel) (fφ0 : PhaseState → ℝ)
    (ε : ℝ),
    0 < ε → ε ≤ 1 →
    (∀ φ : PhaseState, 0 ≤ fφ0 φ) →
    KL ∈ pointwiseScatteringKernelSet (fun v ↦ visibleFluxSmooth v stdE2) fφ0 →
    HasShadowingLimits S →
    HasTimeReversalSymmetry S →
    HasShadowingReciprocity S →
    HasCorrectedHazardRate S →
    HasShadowingIntegralCondition S →
    HasEscapeLowerBoundOn (singleReflectionKernel KL (fun _ ↦ p)) S
      (fun φ ↦ 0 < visibleFlux p φ.2.1) ε →
    IsNormalisedOn (multiReflectionKernel (singleReflectionKernel KL (fun _ ↦ p)) S)
      (fun φ ↦ 0 < visibleFlux p φ.2.1) →
    IsNonneg (multiReflectionKernel (singleReflectionKernel KL (fun _ ↦ p)) S) →
    IsGlobalReciprocal
      (multiReflectionKernel (singleReflectionKernel KL (fun _ ↦ p)) S)
      (visibleFlux p) fφ0 S.masking

theorem MultiReflectionPointwiseReciprocityClaim_def :
    MultiReflectionPointwiseReciprocityClaim =
      (∀ (p : NormalDensity) (S : ShadowingSystem) (KL : PhaseKernel) (fφ0 : PhaseState → ℝ)
        (ε : ℝ),
        0 < ε → ε ≤ 1 →
        (∀ φ : PhaseState, 0 ≤ fφ0 φ) →
        KL ∈ pointwiseScatteringKernelSet (fun v ↦ visibleFluxSmooth v stdE2) fφ0 →
        HasShadowingLimits S →
        HasTimeReversalSymmetry S →
        HasShadowingReciprocity S →
        HasCorrectedHazardRate S →
        HasShadowingIntegralCondition S →
        HasEscapeLowerBoundOn (singleReflectionKernel KL (fun _ ↦ p)) S
          (fun φ ↦ 0 < visibleFlux p φ.2.1) ε →
        IsNormalisedOn (multiReflectionKernel (singleReflectionKernel KL (fun _ ↦ p)) S)
          (fun φ ↦ 0 < visibleFlux p φ.2.1) →
        IsNonneg (multiReflectionKernel (singleReflectionKernel KL (fun _ ↦ p)) S) →
        IsGlobalReciprocal
          (multiReflectionKernel (singleReflectionKernel KL (fun _ ↦ p)) S)
          (visibleFlux p) fφ0 S.masking) := by
  rw [MultiReflectionPointwiseReciprocityClaim]

/-- Refutation of `lemma:reciprocity_multi_refl` already at `n = 2` reflections (`k = 1`): all
standing single-scale and `n = 1` reciprocity hypotheses hold while `multiReflectionTerm ... 1`
violates `IsGlobalReciprocal`. -/
theorem erratum_reciprocity_multi_refl_n2_false :
    ¬ MultiReflectionN2ReciprocityClaim := by
  rw [MultiReflectionN2ReciprocityClaim_def]
  intro h
  obtain ⟨η, hη, hη_le, c, hc, _, _, hfalse2, _⟩ := recCounterexample_core
  let p := recNormalDensity η hη.le hη_le
  let S := arctanShadowingSystem c hc
  let fφ0 : PhaseState → ℝ := fun φ ↦ S.hazard φ * recEqWeight φ.2.1
  have hnorm := recNormal_escape_and_normalised hη hη_le hc
  have hadm := arctanShadowingSystem_admissible c hc
  exact hfalse2 (h p S recKernelImp fφ0
    (fun φ ↦ mul_nonneg (S.hazard_nonneg φ) (recEqWeight_pos φ.2.1).le)
    recKernelImp_impermeable recKernelImp_normalisedOn recKernelImp_nonneg
    (recKernelImp_pointwiseReciprocal c hc)
    hadm.1 hadm.2.1 hadm.2.2.1 hadm.2.2.2.1 hadm.2.2.2.2
    (fun _ hv ↦ visibleFlux_recNormalDensity_pos hη hη_le hv)
    hnorm.2.2.2.2.2.2.2.2)

/-- Refutation of `lemma:reciprocity_multi_refl` for the full series `multiReflectionKernel` on
an impermeable, on-cone normalized, pointwise-reciprocal local kernel `recKernelImp`. -/
theorem erratum_reciprocity_multi_refl_impermeable_false :
    ¬ MultiReflectionImpermeableReciprocityClaim := by
  rw [MultiReflectionImpermeableReciprocityClaim_def]
  intro h
  obtain ⟨η, hη, hη_le, c, hc, _, _, _, hfalse⟩ := recCounterexample_core
  let p := recNormalDensity η hη.le hη_le
  let S := arctanShadowingSystem c hc
  let fφ0 : PhaseState → ℝ := fun φ ↦ S.hazard φ * recEqWeight φ.2.1
  have hnorm := recNormal_escape_and_normalised hη hη_le hc
  have hadm := arctanShadowingSystem_admissible c hc
  exact hfalse (h p S recKernelImp fφ0
    (fun φ ↦ mul_nonneg (S.hazard_nonneg φ) (recEqWeight_pos φ.2.1).le)
    recKernelImp_impermeable recKernelImp_normalisedOn recKernelImp_nonneg
    (recKernelImp_pointwiseReciprocal c hc)
    hadm.1 hadm.2.1 hadm.2.2.1 hadm.2.2.2.1 hadm.2.2.2.2
    hnorm.2.2.2.2.2.2.1 (multiReflectionKernel_nonneg _ _))

/-- Full Case-2 refutation of `lemma:reciprocity_multi_refl` (`sn-article.tex:1886-2340`) using a
local kernel `recKernel ∈ pointwiseScatteringKernelSet (fun v ↦ visibleFluxSmooth v stdE2) fφ0`,
normalised multi-reflection kernel, and physical `ShadowingSystem`. -/
theorem erratum_reciprocity_multi_refl_pointwise_false :
    ¬ MultiReflectionPointwiseReciprocityClaim := by
  rw [MultiReflectionPointwiseReciprocityClaim_def]
  intro h
  obtain ⟨η, hη, hη_le, c, hc, _, _, _, hfalse⟩ := recCounterexample_core
  let p := recNormalDensity η hη.le hη_le
  let S := arctanShadowingSystem c hc
  let fφ0 : PhaseState → ℝ := fun φ ↦ S.hazard φ * recEqWeight φ.2.1
  let ε : ℝ := Real.exp (-c * Real.pi) / 2
  have hnorm := recNormal_escape_and_normalised hη hη_le hc
  have hadm := arctanShadowingSystem_admissible c hc
  have hkernel_eq : singleReflectionKernel recKernelImp (fun _ ↦ p) =
      singleReflectionKernel recKernel (fun _ ↦ p) :=
    singleReflectionKernel_recKernelImp_eq _
  have hrec := h p S recKernel fφ0 ε hnorm.1 hnorm.2.1
    (fun φ ↦ mul_nonneg (S.hazard_nonneg φ) (recEqWeight_pos φ.2.1).le)
    (recKernel_mem_pointwise c hc) hadm.1 hadm.2.1 hadm.2.2.1 hadm.2.2.2.1 hadm.2.2.2.2
    hnorm.2.2.2.2.1 hnorm.2.2.2.2.2.1 (multiReflectionKernel_nonneg _ _)
  rw [← hkernel_eq] at hrec
  exact hfalse hrec

/-- Joint non-vacuity witness confirming all standing hypotheses of `lemma:reciprocity_multi_refl`
and `lemma:normalisation_multi_refl` are simultaneously satisfiable on the counterexample tuple. -/
theorem recCounterexample_hypotheses_satisfied :
    ∃ (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (c : ℝ) (hc : 0 < c),
      let p : NormalDensity := recNormalDensity η hη0 hη1
      let S : ShadowingSystem := arctanShadowingSystem c hc
      let fφ0 : PhaseState → ℝ := fun φ ↦ S.hazard φ * recEqWeight φ.2.1
      let ε : ℝ := Real.exp (-c * Real.pi) / 2
      0 < ε ∧ ε ≤ 1 ∧
      HasShadowingLimits S ∧
      HasTimeReversalSymmetry S ∧
      HasShadowingReciprocity S ∧
      HasCorrectedHazardRate S ∧
      HasShadowingIntegralCondition S ∧
      recKernel ∈ pointwiseScatteringKernelSet (fun v ↦ visibleFluxSmooth v stdE2) fφ0 ∧
      IsImpermeable recKernelImp stdE2 ∧
      IsNonneg recKernelImp ∧
      IsNormalisedOn recKernelImp (fun φ ↦ ⟪φ.2.1, stdE2⟫_ℝ ≠ 0) ∧
      IsPointwiseReciprocal recKernelImp (fun v ↦ visibleFluxSmooth v stdE2) fφ0 ∧
      singleReflectionKernel recKernel (fun _ ↦ p) =
        singleReflectionKernel recKernelImp (fun _ ↦ p) ∧
      (∀ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 → 0 < visibleFlux p v) ∧
      IsNormalisedOn (singleReflectionKernel recKernel (fun _ ↦ p))
        (fun φ ↦ 0 < visibleFlux p φ.2.1) ∧
      IsPointwiseReciprocal (singleReflectionKernel recKernelImp (fun _ ↦ p))
        (visibleFlux p) fφ0 ∧
      HasEscapeLowerBoundOn (singleReflectionKernel recKernel (fun _ ↦ p)) S
        (fun φ ↦ 0 < visibleFlux p φ.2.1) ε ∧
      IsNormalisedOn (multiReflectionKernel (singleReflectionKernel recKernel (fun _ ↦ p)) S)
        (fun φ ↦ 0 < visibleFlux p φ.2.1) ∧
      IsNonneg (multiReflectionKernel (singleReflectionKernel recKernel (fun _ ↦ p)) S) ∧
      IsGlobalReciprocal
        (multiReflectionTerm (singleReflectionKernel recKernelImp (fun _ ↦ p)) S 0)
        (visibleFlux p) fφ0 S.masking := by
  obtain ⟨η, hη, hη_le, c, hc, _, _, _, _⟩ := recCounterexample_core
  have hnorm := recNormal_escape_and_normalised hη hη_le hc
  have hadm := arctanShadowingSystem_admissible c hc
  refine ⟨η, hη.le, hη_le, c, hc, hnorm.1, hnorm.2.1,
    hadm.1, hadm.2.1, hadm.2.2.1, hadm.2.2.2.1, hadm.2.2.2.2,
    recKernel_mem_pointwise c hc, recKernelImp_impermeable, recKernelImp_nonneg,
    recKernelImp_normalisedOn, recKernelImp_pointwiseReciprocal c hc,
    (singleReflectionKernel_recKernelImp_eq _).symm,
    fun _ hv ↦ visibleFlux_recNormalDensity_pos hη hη_le hv,
    hnorm.2.2.1, hnorm.2.2.2.2.2.2.2.1, hnorm.2.2.2.2.1, hnorm.2.2.2.2.2.1,
    multiReflectionKernel_nonneg _ _, hnorm.2.2.2.2.2.2.2.2⟩

end

end Papers.arxiv_2605_31109

end
