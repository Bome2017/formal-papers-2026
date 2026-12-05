module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nomaan A. Kherani, Urbashi Mitra,
   "MaxModShift: Model Privacy via Designed Shifts", arXiv:2608.09328 (v1),
   https://arxiv.org/abs/2608.09328v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2608_09328.FisherDesign
public import Papers.arxiv_2608_09328.MaxModShift

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# End-to-End MaxModShift Synthesis and Intended-Domain Federated Benchmark

This module synthesizes the federated system model, the dynamic-shift Slepian–Bangs Fisher
Information Matrix singularity theory, the closed-form `MaxModShift` optimization solutions, the
unhalved mean-square error empirical objective, and a concrete non-degenerate 60-dimensional,
100-agent federated linear-regression benchmark:

1. **Unhalved MSE sample loss bridge (`mseSampleLoss`)**:
   formalizes the quadratic sample loss `l(w, x, y) = (⟪w, x⟫_ℝ - y)²`, computes its exact
   Euclidean gradient `2 • (⟪w, x⟫_ℝ - y) • x` and client-level `localGradient`, proves the
   global-objective scaling bridge `globalLoss m D mseSampleLoss w = 2 * globalLinearRegressionLoss`
   whenever `∀ k, 0 < m k`, and deduces `(2 * μ)`-strong convexity together with the quadratic
   excess-loss lower bound `μ * ‖wEve - wStar‖ ^ 2 ≤ globalLoss wEve - globalLoss wStar` at any
   global minimizer `wStar`.
2. **End-to-end dynamic-shift Fisher singularity, server compensation, optimality, and power**:
   connects `eveDynamicScoreOp`, `InformationTheory.fisherMatrix`, `gammaMax`, `gammaMin`,
   `bobCompensate`, `eveExpectedTrajectory`, `bobExpectedTrajectory`, and `powerAvg` across single
   transmissions and multi-round federated trajectories, and records the real vector-space
   dimension comparison between scalar shift sharing (`ℝ`) and vector noise sharing (`ℝ^d`).
3. **Non-degenerate 60-dimensional, 100-agent federated benchmark**:
   constructs an explicit `d = 60`, `K = 100` federated linear-regression instance with shift
   direction `allOnesVec 60`, target model `sectionVITargetWeight` (`[1, 2, ..., 60]ᵀ`), power
   budget `α = 3 / 2`, equalized complex Gaussian channel noise ratio `σ_E² / h_E² = 1 / 10`, and
   local gradient-descent updates, proving that all main-theorem hypotheses hold simultaneously.

## Main declarations

* `Papers.arxiv_2608_09328.mseSampleLoss`, `hasGradientAt_mseSampleLoss`,
  `differentiableAt_mseSampleLoss`, `localGradient_mseSampleLoss`,
  `globalLoss_mseSampleLoss_eq_two_mul`, `strongConvexOn_globalLoss_mseSampleLoss`,
  `globalLoss_mseSampleLoss_gap_at_minimizer`.
* `Papers.arxiv_2608_09328.gammaMax_dynamic_fim_and_singularity`,
  `gammaMin_dynamic_fim_and_singularity`, `maxModShift_multiRound_guarantees`,
  `secretChannel_finrank_scalar_vs_vector`.
* `Papers.arxiv_2608_09328.allOnesVec`, `sectionVITargetWeight`, `sectionVISampleCounts`,
  `sectionVIDataset`, `sectionVIUpdate`, `sectionVI_federated_benchmark_joint_nonvacuity`,
  `sectionVI_converged_excess_loss_nonvacuity`.

## Source correspondence

* `main.tex` (`arXiv:2608.09328v1`):
  - `\label{loss}`, `\label{results}` (Section II line 119 and Section VI line 320):
    `mseSampleLoss`, `hasGradientAt_mseSampleLoss`, `differentiableAt_mseSampleLoss`,
    `localGradient_mseSampleLoss`, `globalLoss_mseSampleLoss_eq_two_mul`,
    `strongConvexOn_globalLoss_mseSampleLoss`, `globalLoss_mseSampleLoss_gap_at_minimizer`.
  - `\label{Eve}`, `\label{opt}`
    (Sections III–VI): `gammaMax_dynamic_fim_and_singularity`,
    `gammaMin_dynamic_fim_and_singularity`, `maxModShift_multiRound_guarantees`,
    `secretChannel_finrank_scalar_vs_vector`.
  - `\label{results}` (Section VI lines 316–330): `allOnesVec`, `sectionVITargetWeight`,
    `sectionVISampleCounts`, `sectionVIDataset`, `sectionVIUpdate`,
    `sectionVI_federated_benchmark_joint_nonvacuity`,
    `sectionVI_converged_excess_loss_nonvacuity`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory PaperLib.Optimization.FirstOrder
open scoped Gradient InnerProductSpace Matrix Topology

namespace Papers.arxiv_2608_09328

/-! ### Part 1: Unhalved MSE Sample Loss Bridge to `globalLoss` -/

section UnhalvedMSEBridge

/-- Unhalved quadratic linear-regression sample loss `l(w, x, y) = (⟪w, x⟫_ℝ - y)²`. -/
def mseSampleLoss {d : ℕ} (w x : EuclideanSpace ℝ (Fin d)) (y : ℝ) : ℝ :=
  (⟪w, x⟫_ℝ - y) ^ 2

/-- Definitional formula for `mseSampleLoss`. -/
theorem mseSampleLoss_def {d : ℕ} (w x : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    mseSampleLoss w x y = (⟪w, x⟫_ℝ - y) ^ 2 :=
  rfl

/-- Exact Euclidean gradient `∇_w mseSampleLoss(w, x, y) = (2 : ℝ) • (⟪w, x⟫_ℝ - y) • x`. -/
theorem hasGradientAt_mseSampleLoss {d : ℕ} (w x : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    HasGradientAt (fun w' ↦ mseSampleLoss w' x y) ((2 : ℝ) • (⟪w, x⟫_ℝ - y) • x) w := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  have hlin : HasFDerivAt (fun w' : EuclideanSpace ℝ (Fin d) ↦ ⟪x, w'⟫_ℝ - y)
      (innerSL ℝ x - 0) w :=
    (innerSL ℝ x).hasFDerivAt.sub (hasFDerivAt_const y w)
  have hlin' : HasFDerivAt (fun w' : EuclideanSpace ℝ (Fin d) ↦ ⟪w', x⟫_ℝ - y)
      (innerSL ℝ x) w := by
    have hcomm : (fun w' : EuclideanSpace ℝ (Fin d) ↦ ⟪w', x⟫_ℝ - y) =
        fun w' ↦ ⟪x, w'⟫_ℝ - y :=
      funext fun w' ↦ by rw [real_inner_comm]
    rw [hcomm]
    simpa only [sub_zero] using hlin
  have hpow := hlin'.pow 2
  change HasFDerivAt (fun w' : EuclideanSpace ℝ (Fin d) ↦ (⟪w', x⟫_ℝ - y) ^ 2) _ w
  convert hpow using 1
  ext z
  simp
  ring

/-- Closed-form `gradient` evaluation for `mseSampleLoss`. -/
theorem gradient_mseSampleLoss {d : ℕ} (w x : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    gradient (fun w' ↦ mseSampleLoss w' x y) w = (2 : ℝ) • (⟪w, x⟫_ℝ - y) • x :=
  (hasGradientAt_mseSampleLoss w x y).gradient

/-- Fréchet differentiability of `w' ↦ mseSampleLoss w' x y` at every `w`. -/
theorem differentiableAt_mseSampleLoss {d : ℕ} (w x : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    DifferentiableAt ℝ (fun w' ↦ mseSampleLoss w' x y) w :=
  (hasGradientAt_mseSampleLoss w x y).differentiableAt

/-- Client-level sample-averaged gradient `localGradient D_k mseSampleLoss w` equals
`(2 / m_k) • ∑ i, (⟪w, x_{k,i}⟫_ℝ - y_{k,i}) • x_{k,i}`. -/
theorem localGradient_mseSampleLoss {d m_k : ℕ} (D_k : LocalDataset d m_k)
    (w : EuclideanSpace ℝ (Fin d)) :
    localGradient D_k mseSampleLoss w =
      (2 / (m_k : ℝ)) • ∑ i : Fin m_k, (⟪w, (D_k i).1⟫_ℝ - (D_k i).2) • (D_k i).1 := by
  rw [localGradient_def]
  have hsum : (∑ i : Fin m_k, gradient (fun w' ↦ mseSampleLoss w' (D_k i).1 (D_k i).2) w) =
      (2 : ℝ) • ∑ i : Fin m_k, (⟪w, (D_k i).1⟫_ℝ - (D_k i).2) • (D_k i).1 := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ gradient_mseSampleLoss w (D_k i).1 (D_k i).2
  rw [hsum, smul_smul]
  congr 1
  ring

/-- Exact scaling identity bridging `globalLoss` with `mseSampleLoss` and
`globalLinearRegressionLoss`: when every client has at least one sample (`∀ k, 0 < m k`),
`globalLoss m D mseSampleLoss w = 2 * globalLinearRegressionLoss m ... w`. -/
theorem globalLoss_mseSampleLoss_eq_two_mul {K d : ℕ} {m : Fin K → ℕ}
    (hm : ∀ k, 0 < m k) (D : ∀ k, LocalDataset d (m k))
    (w : EuclideanSpace ℝ (Fin d)) :
    globalLoss m D mseSampleLoss w =
      2 * globalLinearRegressionLoss m (fun k i ↦ (D k i).1) (fun k i ↦ (D k i).2) w := by
  rw [globalLoss_def, globalLinearRegressionLoss_def, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [localLinearRegressionLoss_def]
  have hmk : (m k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hm k).ne'
  have hinner : (∑ i : Fin (m k), mseSampleLoss w (D k i).1 (D k i).2) =
      ∑ i : Fin (m k), ((D k i).2 - ⟪(D k i).1, w⟫_ℝ) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mseSampleLoss_def, real_inner_comm]
    ring
  rw [hinner]
  field_simp [hmk]

/-- Uniform `(2 * μ)`-strong convexity of `globalLoss m D mseSampleLoss` whenever
`0 < totalSamples m`, `∀ k, 0 < m k`, and every client's sample Gram quadratic form satisfies
`μ * ‖z‖² ≤ (1 / m_k) ∑ j, ⟪x_{k,j}, z⟫_ℝ²`. -/
theorem strongConvexOn_globalLoss_mseSampleLoss {K d : ℕ} {m : Fin K → ℕ}
    (hm_tot : 0 < totalSamples m) (hm : ∀ k, 0 < m k)
    (D : ∀ k, LocalDataset d (m k)) {μ : ℝ}
    (hgram : ∀ k (z : EuclideanSpace ℝ (Fin d)),
      μ * ‖z‖ ^ 2 ≤ (1 / (m k : ℝ)) * ∑ j : Fin (m k), ⟪(D k j).1, z⟫_ℝ ^ 2) :
    StrongConvexOn Set.univ (2 * μ) (globalLoss m D mseSampleLoss) := by
  let x : ∀ k : Fin K, Fin (m k) → EuclideanSpace ℝ (Fin d) := fun k i ↦ (D k i).1
  let y : ∀ k : Fin K, Fin (m k) → ℝ := fun k i ↦ (D k i).2
  have hsc := strongConvexOn_globalLinearRegressionLoss m x y hm_tot hgram
  have hgrad_half := hasGradientAt_globalLinearRegressionLoss m x y
  have hgrad_two : ∀ v ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
      HasGradientAt (globalLoss m D mseSampleLoss)
        ((2 : ℝ) • ∑ k : Fin K, ((m k : ℝ) / (totalSamples m : ℝ)) •
          ((1 / (m k : ℝ)) • ∑ j : Fin (m k), (⟪x k j, v⟫_ℝ - y k j) • x k j)) v := by
    intro v _
    have heq : globalLoss m D mseSampleLoss = fun w ↦ 2 * globalLinearRegressionLoss m x y w :=
      funext (globalLoss_mseSampleLoss_eq_two_mul hm D)
    rw [heq, hasGradientAt_iff_hasFDerivAt, map_smul]
    exact (hasGradientAt_iff_hasFDerivAt.mp (hgrad_half v)).fun_const_smul (2 : ℝ)
  refine (strongConvexOn_iff_tangent_le_of_hasGradientAt convex_univ hgrad_two).mpr
    fun v _ w _ ↦ ?_
  have htan := (strongConvexOn_iff_tangent_le_of_hasGradientAt convex_univ
    (fun z _ ↦ hgrad_half z)).mp hsc v (Set.mem_univ v) w (Set.mem_univ w)
  have hmul := mul_le_mul_of_nonneg_left htan (by norm_num : (0 : ℝ) ≤ 2)
  rw [globalLoss_mseSampleLoss_eq_two_mul hm D v, globalLoss_mseSampleLoss_eq_two_mul hm D w,
    inner_smul_left, RCLike.conj_to_real]
  linarith

/-- Quadratic excess-loss lower bound at any global minimizer `wStar` of
`globalLoss m D mseSampleLoss`: under the client sample-Gram lower bound with `0 ≤ μ`,
`μ * ‖wEve - wStar‖² ≤ globalLoss m D mseSampleLoss wEve - globalLoss m D mseSampleLoss wStar`. -/
theorem globalLoss_mseSampleLoss_gap_at_minimizer {K d : ℕ} {m : Fin K → ℕ}
    (hm_tot : 0 < totalSamples m) (hm : ∀ k, 0 < m k)
    (D : ∀ k, LocalDataset d (m k)) {μ : ℝ} (hμ : 0 ≤ μ)
    (hgram : ∀ k (z : EuclideanSpace ℝ (Fin d)),
      μ * ‖z‖ ^ 2 ≤ (1 / (m k : ℝ)) * ∑ j : Fin (m k), ⟪(D k j).1, z⟫_ℝ ^ 2)
    {wStar : EuclideanSpace ℝ (Fin d)}
    (hmin : IsMinOn (globalLoss m D mseSampleLoss) Set.univ wStar)
    (wEve : EuclideanSpace ℝ (Fin d)) :
    μ * ‖wEve - wStar‖ ^ 2 ≤
      globalLoss m D mseSampleLoss wEve - globalLoss m D mseSampleLoss wStar := by
  have hsc := strongConvexOn_globalLoss_mseSampleLoss hm_tot hm D hgram
  have hg : ∀ z, HasGradientAt (globalLoss m D mseSampleLoss)
      (∑ k, ((m k : ℝ) / (totalSamples m : ℝ)) • localGradient (D k) mseSampleLoss z) z :=
    fun z ↦ hasGradientAt_globalLoss hm fun k i ↦
      differentiableAt_mseSampleLoss z (D k i).1 (D k i).2
  have hgap := strongConvex_eve_loss_gap_at_minimizer (mul_nonneg (by norm_num) hμ) hsc hg hmin
    wEve
  linarith

end UnhalvedMSEBridge

/-! ### Part 2: End-to-End Dynamic-Shift Fisher Singularity, Optimality, and Power -/

section EndToEndSynthesis

private lemma ofLp_ne_zero_of_ne_zero {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0) :
    u.ofLp ≠ 0 :=
  fun h0 ↦ hu (WithLp.ofLp_injective 2 h0)

private lemma dynamic_fim_and_singularity_of_feasibleP {d : ℕ} {σ_E h_E α : ℝ}
    (hσ : σ_E ≠ 0) (hh : h_E ≠ 0) {u δ : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hdiff : DifferentiableAt ℝ g δ) (hfeas : IsFeasibleP α u g δ) :
    InformationTheory.HasLinearScoreOpAt
        (fun x : Fin d → ℝ ↦
          receivedSignalLaw (shiftedDiff u (g (WithLp.toLp 2 x)) (WithLp.toLp 2 x)) σ_E h_E)
        δ.ofLp (eveDynamicScoreOp σ_E h_E u g δ) ∧
      InformationTheory.fisherMatrix (eveDynamicScoreOp σ_E h_E u g δ) =
        modShiftFIM σ_E h_E u (g δ) ∧
      (InformationTheory.fisherMatrix (eveDynamicScoreOp σ_E h_E u g δ)).det = 0 ∧
      ¬ (InformationTheory.fisherMatrix (eveDynamicScoreOp σ_E h_E u g δ)).PosDef ∧
      ¬ Function.Injective (eveDynamicScoreOp σ_E h_E u g δ) ∧
      (u.ofLp ≠ 0 ∧
        InformationTheory.fisherMatrix (eveDynamicScoreOp σ_E h_E u g δ) *ᵥ u.ofLp = 0) ∧
      (∀ σ_B h_B : ℝ,
        (receivedSignalLaw (shiftedDiff u (g δ) δ) σ_B h_B).map (bobCompensate u ⟪g δ, δ⟫_ℝ) =
          receivedSignalLaw δ σ_B h_B) := by
  rcases (isFeasibleP_iff α u g δ).mp hfeas with ⟨hγu, hpde, _⟩
  have hfim := modShiftFIM_dynamic_eq_of_pde hσ hh u hdiff hpde
  have hdet : (InformationTheory.fisherMatrix (eveDynamicScoreOp σ_E h_E u g δ)).det = 0 :=
    (dynamic_modShiftFIM_singular_iff_of_pde hσ hh u hdiff hpde).mpr hγu
  have hnot_pd : ¬ (InformationTheory.fisherMatrix (eveDynamicScoreOp σ_E h_E u g δ)).PosDef := by
    rw [hfim]
    exact (not_posDef_modShiftFIM_iff hσ hh u (g δ)).mpr hγu
  have hnot_inj : ¬ Function.Injective (eveDynamicScoreOp σ_E h_E u g δ) := by
    rwa [← InformationTheory.posDef_fisherMatrix_iff_injective]
  have hker : InformationTheory.fisherMatrix (eveDynamicScoreOp σ_E h_E u g δ) *ᵥ u.ofLp = 0 := by
    rw [hfim]
    exact (modShiftFIM_mulVec_self_of_inner_eq_neg_one σ_E h_E hγu).1
  exact ⟨hasLinearScoreOpAt_eveDynamicSignal hσ hh u hdiff, hfim, hdet, hnot_pd, hnot_inj,
    ⟨ofLp_ne_zero_of_ne_zero hu, hker⟩,
    fun σ_B h_B ↦ map_bobCompensate_receivedSignalLaw u (g δ) δ σ_B h_B⟩

/-- **Dynamic-shift Fisher Information Matrix invariance, singularity, and server compensation for
`gammaMax`**: when `σ_E ≠ 0`, `h_E ≠ 0`, `1 ≤ alphaPrime α u`, and `δ` is non-collinear with `u`
(`0 < ‖u‖² ‖δ‖² - ⟪δ, u⟫_ℝ²`), Eve's nonlinearly shifted signal model under `gammaMax α u` admits
the quadratic-mean continuous linear score operator `eveDynamicScoreOp`, has unchanged Fisher
Information Matrix `modShiftFIM σ_E h_E u (gammaMax α u δ)` with determinant `0`, fails positive
definiteness and score injectivity with `u.ofLp ≠ 0` in the nullspace, and is compensated without
distortion at Bob by `bobCompensate u ⟪gammaMax α u δ, δ⟫_ℝ`. -/
theorem gammaMax_dynamic_fim_and_singularity {d : ℕ} {σ_E h_E α : ℝ}
    (hσ : σ_E ≠ 0) (hh : h_E ≠ 0) {u δ : EuclideanSpace ℝ (Fin d)}
    (hα : 1 ≤ alphaPrime α u) (hgap : 0 < ‖u‖ ^ 2 * ‖δ‖ ^ 2 - ⟪δ, u⟫_ℝ ^ 2) :
    InformationTheory.HasLinearScoreOpAt
        (fun x : Fin d → ℝ ↦
          receivedSignalLaw
            (shiftedDiff u (gammaMax α u (WithLp.toLp 2 x)) (WithLp.toLp 2 x)) σ_E h_E)
        δ.ofLp (eveDynamicScoreOp σ_E h_E u (gammaMax α u) δ) ∧
      InformationTheory.fisherMatrix (eveDynamicScoreOp σ_E h_E u (gammaMax α u) δ) =
        modShiftFIM σ_E h_E u (gammaMax α u δ) ∧
      (InformationTheory.fisherMatrix (eveDynamicScoreOp σ_E h_E u (gammaMax α u) δ)).det = 0 ∧
      ¬ (InformationTheory.fisherMatrix (eveDynamicScoreOp σ_E h_E u (gammaMax α u) δ)).PosDef ∧
      ¬ Function.Injective (eveDynamicScoreOp σ_E h_E u (gammaMax α u) δ) ∧
      (u.ofLp ≠ 0 ∧
        InformationTheory.fisherMatrix (eveDynamicScoreOp σ_E h_E u (gammaMax α u) δ) *ᵥ
          u.ofLp = 0) ∧
      (∀ σ_B h_B : ℝ,
        (receivedSignalLaw (shiftedDiff u (gammaMax α u δ) δ) σ_B h_B).map
            (bobCompensate u ⟪gammaMax α u δ, δ⟫_ℝ) =
          receivedSignalLaw δ σ_B h_B) :=
  dynamic_fim_and_singularity_of_feasibleP hσ hh (cauchySchwarzGap_pos_iff.mp hgap).1
    (differentiableAt_gammaMax hgap hα) (isFeasibleP_gammaMax hgap hα)

/-- **Dynamic-shift Fisher Information Matrix invariance, singularity, and server compensation for
`gammaMin`**: when `σ_E ≠ 0`, `h_E ≠ 0`, `1 ≤ alphaPrime α u`, and `δ` is non-collinear with `u`
(`0 < ‖u‖² ‖δ‖² - ⟪δ, u⟫_ℝ²`), Eve's nonlinearly shifted signal model under `gammaMin α u` admits
the quadratic-mean continuous linear score operator `eveDynamicScoreOp`, has unchanged Fisher
Information Matrix `modShiftFIM σ_E h_E u (gammaMin α u δ)` with determinant `0`, fails positive
definiteness and score injectivity with `u.ofLp ≠ 0` in the nullspace, and is compensated without
distortion at Bob by `bobCompensate u ⟪gammaMin α u δ, δ⟫_ℝ`. -/
theorem gammaMin_dynamic_fim_and_singularity {d : ℕ} {σ_E h_E α : ℝ}
    (hσ : σ_E ≠ 0) (hh : h_E ≠ 0) {u δ : EuclideanSpace ℝ (Fin d)}
    (hα : 1 ≤ alphaPrime α u) (hgap : 0 < ‖u‖ ^ 2 * ‖δ‖ ^ 2 - ⟪δ, u⟫_ℝ ^ 2) :
    InformationTheory.HasLinearScoreOpAt
        (fun x : Fin d → ℝ ↦
          receivedSignalLaw
            (shiftedDiff u (gammaMin α u (WithLp.toLp 2 x)) (WithLp.toLp 2 x)) σ_E h_E)
        δ.ofLp (eveDynamicScoreOp σ_E h_E u (gammaMin α u) δ) ∧
      InformationTheory.fisherMatrix (eveDynamicScoreOp σ_E h_E u (gammaMin α u) δ) =
        modShiftFIM σ_E h_E u (gammaMin α u δ) ∧
      (InformationTheory.fisherMatrix (eveDynamicScoreOp σ_E h_E u (gammaMin α u) δ)).det = 0 ∧
      ¬ (InformationTheory.fisherMatrix (eveDynamicScoreOp σ_E h_E u (gammaMin α u) δ)).PosDef ∧
      ¬ Function.Injective (eveDynamicScoreOp σ_E h_E u (gammaMin α u) δ) ∧
      (u.ofLp ≠ 0 ∧
        InformationTheory.fisherMatrix (eveDynamicScoreOp σ_E h_E u (gammaMin α u) δ) *ᵥ
          u.ofLp = 0) ∧
      (∀ σ_B h_B : ℝ,
        (receivedSignalLaw (shiftedDiff u (gammaMin α u δ) δ) σ_B h_B).map
            (bobCompensate u ⟪gammaMin α u δ, δ⟫_ℝ) =
          receivedSignalLaw δ σ_B h_B) :=
  dynamic_fim_and_singularity_of_feasibleP hσ hh (cauchySchwarzGap_pos_iff.mp hgap).1
    (differentiableAt_gammaMin hgap hα) (isFeasibleP_gammaMin hgap hα)

private lemma sum_norm_sq_pos_and_u_norm_sq_pos {K d N : ℕ} {m : Fin K → ℕ}
    (hm : 0 < totalSamples m) (hN : 1 ≤ N) {u : EuclideanSpace ℝ (Fin d)}
    {δ : Fin K → ℕ → EuclideanSpace ℝ (Fin d)}
    (hgap : ∀ k, ∀ n ∈ Finset.range N, 0 < ‖u‖ ^ 2 * ‖δ k n‖ ^ 2 - ⟪δ k n, u⟫_ℝ ^ 2) :
    (0 < ∑ n ∈ Finset.range N, ∑ k : Fin K, ‖δ k n‖ ^ 2) ∧ 0 < ‖u‖ ^ 2 := by
  obtain ⟨k₀, _, hk₀⟩ : ∃ k₀ ∈ (Finset.univ : Finset (Fin K)), 0 < m k₀ := by
    rw [← Finset.sum_pos_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _), ← totalSamples_def]
    exact hm
  have h0_mem : 0 ∈ Finset.range N := Finset.mem_range.mpr hN
  have hg0 := hgap k₀ 0 h0_mem
  have hprod_pos : 0 < ‖u‖ ^ 2 * ‖δ k₀ 0‖ ^ 2 := by linarith [sq_nonneg ⟪δ k₀ 0, u⟫_ℝ]
  have hu2_pos : 0 < ‖u‖ ^ 2 := by
    by_contra hle
    have hu2_eq : ‖u‖ ^ 2 = 0 := le_antisymm (not_lt.mp hle) (sq_nonneg _)
    rw [hu2_eq, zero_mul] at hprod_pos
    exact lt_irrefl 0 hprod_pos
  have hδ_pos : 0 < ‖δ k₀ 0‖ ^ 2 := pos_of_mul_pos_right hprod_pos hu2_pos.le
  have hinner_pos : 0 < ∑ k : Fin K, ‖δ k 0‖ ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨k₀, Finset.mem_univ k₀, hδ_pos⟩
  have houter_pos : 0 < ∑ n ∈ Finset.range N, ∑ k : Fin K, ‖δ k n‖ ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ⟨0, h0_mem, hinner_pos⟩
  exact ⟨houter_pos, hu2_pos⟩

/-- **Multi-round end-to-end `MaxModShift` privacy, optimality, power, and excess-loss theorem**:
for `0 < totalSamples m`, `1 ≤ N`, `σ_E ≠ 0`, `h_E ≠ 0`, `1 ≤ alphaPrime α u`, and non-collinear
client updates `δ` across `N` communication rounds:
1. Both uniform policies `fun _ _ ↦ gammaMax α u` and `fun _ _ ↦ gammaMin α u` satisfy full
   per-round feasibility (`IsFeasibleP α u`), drive Eve's dynamic-shift Fisher Information Matrix
   to singularity (`det = 0`) at every `(k, n)`, and satisfy `powerAvg N u ... δ ≤ α`;
2. Every roundwise `IsFeasibleP1 α u`-feasible shift family `H` has cumulative squared trajectory
   divergence bounded by the maximum of the all-`gammaMax` and all-`gammaMin` trajectories;
3. For any `μ`-strongly convex global objective `F` (`0 < μ`) with gradient `g` whose global
   minimizer equals `bobExpectedTrajectory m δ w₀ N`, whenever either uniform policy produces a
   nonzero sample-weighted cumulative shift sum, Eve's expected model `wEve` suffers strictly
   positive excess loss `0 < (μ / 2) * ‖wEve - wStar‖² ≤ F wEve - F wStar`. -/
theorem maxModShift_multiRound_guarantees {K d N : ℕ} {m : Fin K → ℕ}
    (hm : 0 < totalSamples m) (hN : 1 ≤ N) {σ_E h_E α : ℝ}
    (hσ : σ_E ≠ 0) (hh : h_E ≠ 0) {u : EuclideanSpace ℝ (Fin d)}
    (hα : 1 ≤ alphaPrime α u)
    (δ : Fin K → ℕ → EuclideanSpace ℝ (Fin d))
    (w₀ : EuclideanSpace ℝ (Fin d))
    (hgap : ∀ k, ∀ n ∈ Finset.range N, 0 < ‖u‖ ^ 2 * ‖δ k n‖ ^ 2 - ⟪δ k n, u⟫_ℝ ^ 2) :
    ((∀ k, ∀ n ∈ Finset.range N,
        IsFeasibleP α u (gammaMax α u) (δ k n) ∧
        IsFeasibleP α u (gammaMin α u) (δ k n) ∧
        (InformationTheory.fisherMatrix
          (eveDynamicScoreOp σ_E h_E u (gammaMax α u) (δ k n))).det = 0 ∧
        (InformationTheory.fisherMatrix
          (eveDynamicScoreOp σ_E h_E u (gammaMin α u) (δ k n))).det = 0) ∧
      powerAvg N u (fun _ _ ↦ gammaMax α u) δ ≤ α ∧
      powerAvg N u (fun _ _ ↦ gammaMin α u) δ ≤ α) ∧
    (∀ H : Fin K → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      (∀ k, ∀ n ∈ Finset.range N, IsFeasibleP1 α u (H k n (δ k n))) →
      ‖eveExpectedTrajectory m u (fun k n ↦ H k n (δ k n)) δ w₀ N -
          bobExpectedTrajectory m δ w₀ N‖ ^ 2 ≤
        max
          (‖eveExpectedTrajectory m u (fun k n ↦ gammaMax α u (δ k n)) δ w₀ N -
              bobExpectedTrajectory m δ w₀ N‖ ^ 2)
          (‖eveExpectedTrajectory m u (fun k n ↦ gammaMin α u (δ k n)) δ w₀ N -
              bobExpectedTrajectory m δ w₀ N‖ ^ 2)) ∧
    (∀ (F : EuclideanSpace ℝ (Fin d) → ℝ)
        (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (μ : ℝ),
      0 < μ →
      StrongConvexOn Set.univ μ F →
      (∀ z, HasGradientAt F (g z) z) →
      IsMinOn F Set.univ (bobExpectedTrajectory m δ w₀ N) →
      ∀ H : Fin K → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        (H = (fun _ _ ↦ gammaMax α u) ∨ H = (fun _ _ ↦ gammaMin α u)) →
        (∑ k, ∑ n ∈ Finset.range N, (m k : ℝ) * ⟪H k n (δ k n), δ k n⟫_ℝ) ≠ 0 →
        0 < (μ / 2) *
            ‖eveExpectedTrajectory m u (fun k n ↦ H k n (δ k n)) δ w₀ N -
              bobExpectedTrajectory m δ w₀ N‖ ^ 2 ∧
          (μ / 2) *
              ‖eveExpectedTrajectory m u (fun k n ↦ H k n (δ k n)) δ w₀ N -
                bobExpectedTrajectory m δ w₀ N‖ ^ 2 ≤
            F (eveExpectedTrajectory m u (fun k n ↦ H k n (δ k n)) δ w₀ N) -
              F (bobExpectedTrajectory m δ w₀ N)) := by
  obtain ⟨hden, hu2_pos⟩ := sum_norm_sq_pos_and_u_norm_sq_pos hm hN hgap
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro k n hn
    exact ⟨isFeasibleP_gammaMax (hgap k n hn) hα,
      isFeasibleP_gammaMin (hgap k n hn) hα,
      (gammaMax_dynamic_fim_and_singularity hσ hh hα (hgap k n hn)).2.2.1,
      (gammaMin_dynamic_fim_and_singularity hσ hh hα (hgap k n hn)).2.2.1⟩
  · exact powerAvg_le_of_isFeasibleP N α u (fun _ _ ↦ gammaMax α u) δ hden
      fun k n hn ↦ isFeasibleP_gammaMax (hgap k n hn) hα
  · exact powerAvg_le_of_isFeasibleP N α u (fun _ _ ↦ gammaMin α u) δ hden
      fun k n hn ↦ isFeasibleP_gammaMin (hgap k n hn) hα
  · intro H hfeas
    rw [← maxModShiftObjective_eq_norm_sq_trajectory_diff m u N H δ w₀,
      ← maxModShiftObjective_eq_norm_sq_trajectory_diff m u N (fun _ _ ↦ gammaMax α u) δ w₀,
      ← maxModShiftObjective_eq_norm_sq_trajectory_diff m u N (fun _ _ ↦ gammaMin α u) δ w₀]
    exact maxModShiftObjective_le_max_allMax_allMin m α u N H δ hgap hfeas
  · intro F g μ hμ hF hg hmin H _ hsum_ne
    let wEve := eveExpectedTrajectory m u (fun k n ↦ H k n (δ k n)) δ w₀ N
    let wStar := bobExpectedTrajectory m δ w₀ N
    have hmR_pos : (0 : ℝ) < totalSamples m := Nat.cast_pos.mpr hm
    have hnorm_pos : 0 < ‖wEve - wStar‖ ^ 2 := by
      rw [norm_sq_eveExpectedTrajectory_sub_bobExpectedTrajectory]
      exact mul_pos (mul_pos (one_div_pos.mpr (sq_pos_of_pos hmR_pos))
        (sq_pos_of_ne_zero hsum_ne)) hu2_pos
    exact ⟨mul_pos (half_pos hμ) hnorm_pos,
      strongConvex_eve_loss_gap_at_minimizer hμ.le hF hg hmin wEve⟩

/-- Real vector-space dimension comparison for the per-round secret channel: `MaxModShift`
transmits a single real scalar (`Module.finrank ℝ ℝ = 1`), whereas additive vector noise sharing
transmits a `d`-dimensional vector (`Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d`). -/
theorem secretChannel_finrank_scalar_vs_vector (d : ℕ) :
    Module.finrank ℝ ℝ = 1 ∧
      Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d ∧
      (2 ≤ d → Module.finrank ℝ ℝ < Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) := by
  refine ⟨by simp, by simp, fun hd ↦ ?_⟩
  simp only [Module.finrank_self, finrank_euclideanSpace_fin]
  omega

end EndToEndSynthesis

/-! ### Part 3: Non-Degenerate 60-Dimensional, 100-Agent Federated Benchmark -/

section FederatedBenchmark

/-- All-ones shift direction vector `[1, 1, ..., 1]ᵀ` in `EuclideanSpace ℝ (Fin d)`. -/
def allOnesVec (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun _ : Fin d ↦ (1 : ℝ)

/-- Definitional formula for `allOnesVec`. -/
theorem allOnesVec_def (d : ℕ) :
    allOnesVec d = WithLp.toLp 2 fun _ : Fin d ↦ (1 : ℝ) :=
  rfl

@[simp, grind =]
theorem allOnesVec_apply (d : ℕ) (i : Fin d) :
    allOnesVec d i = 1 :=
  rfl

/-- Squared Euclidean norm `‖allOnesVec d‖² = d`. -/
theorem norm_sq_allOnesVec (d : ℕ) :
    ‖allOnesVec d‖ ^ 2 = (d : ℝ) := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp

/-- Closed-form rescaled power parameter `alphaPrime α (allOnesVec d) = α * (d / (1 + d))`. -/
theorem alphaPrime_allOnesVec (d : ℕ) (α : ℝ) :
    alphaPrime α (allOnesVec d) = α * ((d : ℝ) / (1 + (d : ℝ))) := by
  rw [alphaPrime_def, norm_sq_allOnesVec]

/-- Ground-truth 60-dimensional linear-regression weight vector `[1, 2, ..., 60]ᵀ`. -/
def sectionVITargetWeight : EuclideanSpace ℝ (Fin 60) :=
  WithLp.toLp 2 fun i : Fin 60 ↦ ((i.val + 1 : ℕ) : ℝ)

/-- Definitional formula for `sectionVITargetWeight`. -/
theorem sectionVITargetWeight_def :
    sectionVITargetWeight = WithLp.toLp 2 fun i : Fin 60 ↦ ((i.val + 1 : ℕ) : ℝ) :=
  rfl

@[simp, grind =]
theorem sectionVITargetWeight_apply (i : Fin 60) :
    sectionVITargetWeight i = ((i.val + 1 : ℕ) : ℝ) :=
  rfl

/-- Sample-count profile `m_k = 60` across `K = 100` federated agents. -/
abbrev sectionVISampleCounts : Fin 100 → ℕ :=
  fun _ ↦ 60

/-- Definitional formula for `sectionVISampleCounts`. -/
theorem sectionVISampleCounts_def :
    sectionVISampleCounts = fun _ : Fin 100 ↦ 60 :=
  rfl

theorem sectionVISampleCounts_apply (k : Fin 100) :
    sectionVISampleCounts k = 60 :=
  rfl

/-- Total sample count `totalSamples sectionVISampleCounts = 6000`. -/
theorem totalSamples_sectionVISampleCounts :
    totalSamples sectionVISampleCounts = 6000 := by
  rw [totalSamples_def]
  simp

/-- Explicit 100-agent orthonormal-basis linear-regression datasets `D_k(i) = (e_i, i + 1)` in
dimension `d = 60` realizing exact noiseless labels `y_{k,i} = ⟪sectionVITargetWeight, e_i⟫_ℝ`. -/
def sectionVIDataset : ∀ k : Fin 100, LocalDataset 60 (sectionVISampleCounts k) :=
  fun _ i ↦ (EuclideanSpace.single i 1, ((i.val + 1 : ℕ) : ℝ))

/-- Definitional formula for `sectionVIDataset`. -/
theorem sectionVIDataset_def :
    sectionVIDataset = fun (_ : Fin 100) (i : Fin 60) ↦
      (EuclideanSpace.single i (1 : ℝ), ((i.val + 1 : ℕ) : ℝ)) :=
  rfl

@[simp, grind =]
theorem sectionVIDataset_fst (k : Fin 100) (i : Fin 60) :
    (sectionVIDataset k i).1 = EuclideanSpace.single i 1 :=
  rfl

@[simp, grind =]
theorem sectionVIDataset_snd (k : Fin 100) (i : Fin 60) :
    (sectionVIDataset k i).2 = ((i.val + 1 : ℕ) : ℝ) :=
  rfl

/-- Single-epoch local gradient-descent difference `δ_k(n)` generated from `0` with step size
`η = 1 / 200` on `sectionVIDataset`. -/
def sectionVIUpdate : Fin 100 → ℕ → EuclideanSpace ℝ (Fin 60) :=
  fun k _ ↦ localUpdateDiff (sectionVIDataset k) mseSampleLoss (1 / 200) 1 0

/-- Definitional formula for `sectionVIUpdate`. -/
theorem sectionVIUpdate_def (k : Fin 100) (n : ℕ) :
    sectionVIUpdate k n = localUpdateDiff (sectionVIDataset k) mseSampleLoss (1 / 200) 1 0 :=
  rfl

/-- Exact isotropic sample Gram identity `(1 / 60) ∑ j, ⟪x_{k,j}, z⟫_ℝ² = (1 / 60) * ‖z‖²` for
every client `k : Fin 100`. -/
theorem sectionVIDataset_gram_identity (k : Fin 100) (z : EuclideanSpace ℝ (Fin 60)) :
    (1 / (sectionVISampleCounts k : ℝ)) *
        ∑ j : Fin (sectionVISampleCounts k), ⟪(sectionVIDataset k j).1, z⟫_ℝ ^ 2 =
      (1 / 60 : ℝ) * ‖z‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  have hsum : (∑ j : Fin 60, ⟪(sectionVIDataset k j).1, z⟫_ℝ ^ 2) =
      ∑ j : Fin 60, ‖z j‖ ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [EuclideanSpace.inner_single_left, Real.norm_eq_abs, sq_abs]
  rw [hsum]
  norm_num

/-- Closed-form empirical global loss `(1 / 60) * ‖w - sectionVITargetWeight‖²` on the
60-dimensional, 100-agent benchmark. -/
theorem globalLoss_sectionVIDataset_eq (w : EuclideanSpace ℝ (Fin 60)) :
    globalLoss sectionVISampleCounts sectionVIDataset mseSampleLoss w =
      (1 / 60 : ℝ) * ‖w - sectionVITargetWeight‖ ^ 2 := by
  rw [globalLoss_def, totalSamples_sectionVISampleCounts, PiLp.norm_sq_eq_of_L2]
  have hclient : ∀ k : Fin 100,
      (∑ i : Fin 60, mseSampleLoss w (sectionVIDataset k i).1 (sectionVIDataset k i).2) =
        ∑ i : Fin 60, ‖(w - sectionVITargetWeight) i‖ ^ 2 := by
    intro k
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mseSampleLoss_def, sectionVIDataset_fst, sectionVIDataset_snd, real_inner_comm,
      EuclideanSpace.inner_single_left]
    simp [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  simp_rw [hclient]
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- Unique global minimizer characterization for `globalLoss` on `sectionVIDataset`: `w` minimizes
`globalLoss` on `Set.univ` if and only if `w = sectionVITargetWeight`. -/
theorem isMinOn_globalLoss_sectionVIDataset_iff (w : EuclideanSpace ℝ (Fin 60)) :
    IsMinOn (globalLoss sectionVISampleCounts sectionVIDataset mseSampleLoss) Set.univ w ↔
      w = sectionVITargetWeight := by
  constructor
  · intro hmin
    have hle := hmin (Set.mem_univ sectionVITargetWeight)
    change globalLoss sectionVISampleCounts sectionVIDataset mseSampleLoss w ≤
      globalLoss sectionVISampleCounts sectionVIDataset mseSampleLoss sectionVITargetWeight at hle
    rw [globalLoss_sectionVIDataset_eq w, globalLoss_sectionVIDataset_eq sectionVITargetWeight,
      sub_self, norm_zero] at hle
    have hsq_le : ‖w - sectionVITargetWeight‖ ^ 2 ≤ 0 := by linarith
    have hsq_eq : ‖w - sectionVITargetWeight‖ ^ 2 = 0 :=
      le_antisymm hsq_le (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq_eq))
  · rintro rfl x _
    change globalLoss sectionVISampleCounts sectionVIDataset mseSampleLoss sectionVITargetWeight ≤
      globalLoss sectionVISampleCounts sectionVIDataset mseSampleLoss x
    rw [globalLoss_sectionVIDataset_eq sectionVITargetWeight, globalLoss_sectionVIDataset_eq x,
      sub_self, norm_zero]
    nlinarith [sq_nonneg ‖x - sectionVITargetWeight‖]

private lemma piLp_sum_apply {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, (f i) j := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | @insert a s has ih => rw [Finset.sum_insert has, Finset.sum_insert has, PiLp.add_apply, ih]

/-- Closed-form client gradient `(1 / 30) • (w - sectionVITargetWeight)` on `sectionVIDataset`. -/
theorem localGradient_sectionVIDataset_eq (k : Fin 100) (w : EuclideanSpace ℝ (Fin 60)) :
    localGradient (sectionVIDataset k) mseSampleLoss w =
      (1 / 30 : ℝ) • (w - sectionVITargetWeight) := by
  rw [localGradient_mseSampleLoss]
  apply PiLp.ext
  intro j
  simp only [Nat.cast_ofNat, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
  rw [piLp_sum_apply]
  have hsum : (∑ i : Fin 60,
        ((⟪w, (sectionVIDataset k i).1⟫_ℝ - (sectionVIDataset k i).2) •
          (sectionVIDataset k i).1) j) =
      w j - sectionVITargetWeight j := by
    rw [Finset.sum_eq_single j]
    · rw [sectionVIDataset_fst, sectionVIDataset_snd, real_inner_comm,
        EuclideanSpace.inner_single_left]
      simp
    · intro i _ hij
      simp [sectionVIDataset_fst, hij]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [hsum]
  ring

/-- Closed-form evaluation `localUpdateDiff (sectionVIDataset k) mseSampleLoss η 1 0 =
(η / 30) • sectionVITargetWeight` for arbitrary step size `η`. -/
theorem localUpdateDiff_sectionVIDataset_zero (k : Fin 100) (η : ℝ) :
    localUpdateDiff (sectionVIDataset k) mseSampleLoss η 1 0 =
      (η / 30 : ℝ) • sectionVITargetWeight := by
  apply PiLp.ext
  intro j
  rw [localUpdateDiff_one, localGradient_sectionVIDataset_eq]
  simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul]
  ring

/-- Closed-form update `sectionVIUpdate k n = (1 / 6000) • sectionVITargetWeight`. -/
theorem sectionVIUpdate_eq (k : Fin 100) (n : ℕ) :
    sectionVIUpdate k n = (1 / 6000 : ℝ) • sectionVITargetWeight := by
  rw [sectionVIUpdate_def, localUpdateDiff_sectionVIDataset_zero]
  norm_num

private lemma cauchySchwarzGap_pos_smul_sectionVITargetWeight {c : ℝ} (hc : c ≠ 0) :
    0 < ‖allOnesVec 60‖ ^ 2 * ‖c • sectionVITargetWeight‖ ^ 2 -
      ⟪c • sectionVITargetWeight, allOnesVec 60⟫_ℝ ^ 2 := by
  rw [cauchySchwarzGap_pos_iff_linearIndependent, LinearIndependent.pair_iff]
  intro a b hab
  let i0 : Fin 60 := ⟨0, by omega⟩
  let i1 : Fin 60 := ⟨1, by omega⟩
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 60) ↦ v i0) hab
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 60) ↦ v i1) hab
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, allOnesVec_apply,
    sectionVITargetWeight_apply, i0, i1] at h0 h1
  norm_num at h0 h1
  have hb0 : b * c = 0 := by linarith
  have hb : b = 0 := (mul_eq_zero.mp hb0).resolve_right hc
  subst hb
  exact ⟨by linarith, rfl⟩

private lemma inner_sectionVITargetWeight_allOnesVec_pos :
    0 < ⟪sectionVITargetWeight, allOnesVec 60⟫_ℝ := by
  rw [PiLp.inner_apply]
  refine Finset.sum_pos (fun i _ ↦ ?_) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  simp only [RCLike.inner_apply, conj_trivial, allOnesVec_apply, sectionVITargetWeight_apply,
    one_mul]
  positivity

private lemma inner_gammaMin_smul_sectionVITargetWeight_neg {c : ℝ} (hc : 0 < c) :
    ⟪gammaMin (3 / 2) (allOnesVec 60) (c • sectionVITargetWeight),
      c • sectionVITargetWeight⟫_ℝ < 0 := by
  have hα : 1 ≤ alphaPrime (3 / 2) (allOnesVec 60) := by
    rw [alphaPrime_allOnesVec]
    norm_num
  have hgap := cauchySchwarzGap_pos_smul_sectionVITargetWeight hc.ne'
  rw [inner_gammaMin_eq_sqrt hgap hα]
  have hu2 : (0 : ℝ) < ‖allOnesVec 60‖ ^ 2 := by
    rw [norm_sq_allOnesVec]
    norm_num
  have hinner_pos : 0 < ⟪c • sectionVITargetWeight, allOnesVec 60⟫_ℝ := by
    rw [inner_smul_left, RCLike.conj_to_real]
    exact mul_pos hc inner_sectionVITargetWeight_allOnesVec_pos
  have hterm1 : 0 < ⟪c • sectionVITargetWeight, allOnesVec 60⟫_ℝ / ‖allOnesVec 60‖ ^ 2 :=
    div_pos hinner_pos hu2
  have hterm2 : 0 ≤ √((alphaPrime (3 / 2) (allOnesVec 60) - 1) *
        (‖allOnesVec 60‖ ^ 2 * ‖c • sectionVITargetWeight‖ ^ 2 -
          ⟪c • sectionVITargetWeight, allOnesVec 60⟫_ℝ ^ 2)) / ‖allOnesVec 60‖ ^ 2 :=
    div_nonneg (Real.sqrt_nonneg _) hu2.le
  linarith

/-- Uniform `(1 / 30)`-strong convexity of `globalLoss` on `sectionVIDataset`. -/
theorem strongConvexOn_globalLoss_sectionVIDataset :
    StrongConvexOn Set.univ (1 / 30)
      (globalLoss sectionVISampleCounts sectionVIDataset mseSampleLoss) := by
  have hm_tot : 0 < totalSamples sectionVISampleCounts := by
    rw [totalSamples_sectionVISampleCounts]; omega
  have hm_k : ∀ k : Fin 100, 0 < sectionVISampleCounts k := fun _ ↦ by norm_num
  have h := strongConvexOn_globalLoss_mseSampleLoss hm_tot hm_k sectionVIDataset
    (μ := 1 / 60) fun k z ↦ (sectionVIDataset_gram_identity k z).ge
  convert h using 1
  norm_num

/-- **Joint intended-domain non-vacuity on the 60-dimensional, 100-agent federated benchmark**:
for `d = 60`, `K = 100`, `u = allOnesVec 60`, `α = 3 / 2`, equalized complex Gaussian channel
parameters `σ_E = 1` and `h_E = √10` (`σ_E² / h_E² = 1 / 10`), and single-epoch local gradient
updates `sectionVIUpdate` with step size `η = 1 / 200` from `w₀ = 0`:
1. `alphaPrime (3 / 2) (allOnesVec 60) = 90 / 61 > 1`;
2. Every client's update `sectionVIUpdate k 0` satisfies strict Cauchy–Schwarz positivity with
   `allOnesVec 60`;
3. Both `gammaMax (3 / 2) (allOnesVec 60)` and `gammaMin (3 / 2) (allOnesVec 60)` satisfy
   `IsFeasibleP (3 / 2) (allOnesVec 60)`, drive Eve's dynamic-shift `InformationTheory.fisherMatrix`
   on the `σ_E² / h_E² = 1 / 10` complex Gaussian channel to singularity (`det = 0`), preserve
   Bob's exact unshifted channel law under `bobCompensate`, and satisfy `powerAvg ≤ 3 / 2`;
4. `globalLoss` with `mseSampleLoss` is `(1 / 30)`-strongly convex with unique global minimizer
   `sectionVITargetWeight`, and under `gammaMin` the sample-weighted cumulative shift is strictly
   negative and Eve's expected trajectory strictly diverges from Bob's. -/
theorem sectionVI_federated_benchmark_joint_nonvacuity :
    (alphaPrime (3 / 2) (allOnesVec 60) = 90 / 61 ∧
      1 < alphaPrime (3 / 2) (allOnesVec 60)) ∧
    ((1 : ℝ) ^ 2 / (√(10 : ℝ)) ^ 2 = 1 / 10) ∧
    (∀ k : Fin 100,
      0 < ‖allOnesVec 60‖ ^ 2 * ‖sectionVIUpdate k 0‖ ^ 2 -
        ⟪sectionVIUpdate k 0, allOnesVec 60⟫_ℝ ^ 2) ∧
    ((∀ k : Fin 100,
        IsFeasibleP (3 / 2) (allOnesVec 60) (gammaMax (3 / 2) (allOnesVec 60))
            (sectionVIUpdate k 0) ∧
          IsFeasibleP (3 / 2) (allOnesVec 60) (gammaMin (3 / 2) (allOnesVec 60))
            (sectionVIUpdate k 0) ∧
          (InformationTheory.fisherMatrix
            (eveDynamicScoreOp 1 (√10) (allOnesVec 60) (gammaMax (3 / 2) (allOnesVec 60))
              (sectionVIUpdate k 0))).det = 0 ∧
          (InformationTheory.fisherMatrix
            (eveDynamicScoreOp 1 (√10) (allOnesVec 60) (gammaMin (3 / 2) (allOnesVec 60))
              (sectionVIUpdate k 0))).det = 0 ∧
          (∀ σ_B h_B : ℝ,
            (receivedSignalLaw
                (shiftedDiff (allOnesVec 60)
                  (gammaMax (3 / 2) (allOnesVec 60) (sectionVIUpdate k 0)) (sectionVIUpdate k 0))
                σ_B h_B).map
              (bobCompensate (allOnesVec 60)
                ⟪gammaMax (3 / 2) (allOnesVec 60) (sectionVIUpdate k 0),
                  sectionVIUpdate k 0⟫_ℝ) =
              receivedSignalLaw (sectionVIUpdate k 0) σ_B h_B ∧
            (receivedSignalLaw
                (shiftedDiff (allOnesVec 60)
                  (gammaMin (3 / 2) (allOnesVec 60) (sectionVIUpdate k 0)) (sectionVIUpdate k 0))
                σ_B h_B).map
              (bobCompensate (allOnesVec 60)
                ⟪gammaMin (3 / 2) (allOnesVec 60) (sectionVIUpdate k 0),
                  sectionVIUpdate k 0⟫_ℝ) =
              receivedSignalLaw (sectionVIUpdate k 0) σ_B h_B)) ∧
      powerAvg 1 (allOnesVec 60) (fun _ _ ↦ gammaMax (3 / 2) (allOnesVec 60))
          sectionVIUpdate ≤ 3 / 2 ∧
      powerAvg 1 (allOnesVec 60) (fun _ _ ↦ gammaMin (3 / 2) (allOnesVec 60))
          sectionVIUpdate ≤ 3 / 2) ∧
    (StrongConvexOn Set.univ (1 / 30)
        (globalLoss sectionVISampleCounts sectionVIDataset mseSampleLoss) ∧
      (∀ w, IsMinOn (globalLoss sectionVISampleCounts sectionVIDataset mseSampleLoss) Set.univ w ↔
        w = sectionVITargetWeight) ∧
      (∑ k : Fin 100, ∑ n ∈ Finset.range 1,
          (sectionVISampleCounts k : ℝ) *
            ⟪gammaMin (3 / 2) (allOnesVec 60) (sectionVIUpdate k n),
              sectionVIUpdate k n⟫_ℝ) < 0 ∧
      eveExpectedTrajectory sectionVISampleCounts (allOnesVec 60)
          (fun k n ↦ gammaMin (3 / 2) (allOnesVec 60) (sectionVIUpdate k n))
          sectionVIUpdate 0 1 ≠
        bobExpectedTrajectory sectionVISampleCounts sectionVIUpdate 0 1) := by
  have hα_val : alphaPrime (3 / 2) (allOnesVec 60) = 90 / 61 := by
    rw [alphaPrime_allOnesVec]; norm_num
  have hα_lt : 1 < alphaPrime (3 / 2) (allOnesVec 60) := by rw [hα_val]; norm_num
  have hsnr : (1 : ℝ) ^ 2 / (√(10 : ℝ)) ^ 2 = 1 / 10 := by
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hσ : (1 : ℝ) ≠ 0 := one_ne_zero
  have hh : (√(10 : ℝ)) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hgap0 : ∀ k : Fin 100,
      0 < ‖allOnesVec 60‖ ^ 2 * ‖sectionVIUpdate k 0‖ ^ 2 -
        ⟪sectionVIUpdate k 0, allOnesVec 60⟫_ℝ ^ 2 := fun k ↦ by
    rw [sectionVIUpdate_eq]; exact cauchySchwarzGap_pos_smul_sectionVITargetWeight (by norm_num)
  have hgapN : ∀ k : Fin 100, ∀ n ∈ Finset.range 1,
      0 < ‖allOnesVec 60‖ ^ 2 * ‖sectionVIUpdate k n‖ ^ 2 -
        ⟪sectionVIUpdate k n, allOnesVec 60⟫_ℝ ^ 2 := fun k n _ ↦ by
    rw [sectionVIUpdate_eq]; exact cauchySchwarzGap_pos_smul_sectionVITargetWeight (by norm_num)
  have hm_tot : 0 < totalSamples sectionVISampleCounts := by
    rw [totalSamples_sectionVISampleCounts]; omega
  have hmulti := maxModShift_multiRound_guarantees hm_tot (le_refl 1) hσ hh hα_lt.le
    sectionVIUpdate 0 hgapN
  have hsum_neg : (∑ k : Fin 100, ∑ n ∈ Finset.range 1,
        (sectionVISampleCounts k : ℝ) *
          ⟪gammaMin (3 / 2) (allOnesVec 60) (sectionVIUpdate k n),
            sectionVIUpdate k n⟫_ℝ) < 0 := by
    refine Finset.sum_neg (fun k _ ↦ ?_) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    rw [Finset.sum_range_one, sectionVIUpdate_eq]
    exact mul_neg_of_pos_of_neg (by norm_num)
      (inner_gammaMin_smul_sectionVITargetWeight_neg (by norm_num))
  have htraj_ne : eveExpectedTrajectory sectionVISampleCounts (allOnesVec 60)
        (fun k n ↦ gammaMin (3 / 2) (allOnesVec 60) (sectionVIUpdate k n))
        sectionVIUpdate 0 1 ≠
      bobExpectedTrajectory sectionVISampleCounts sectionVIUpdate 0 1 := by
    intro heq
    have hnorm0 : ‖eveExpectedTrajectory sectionVISampleCounts (allOnesVec 60)
        (fun k n ↦ gammaMin (3 / 2) (allOnesVec 60) (sectionVIUpdate k n))
        sectionVIUpdate 0 1 -
      bobExpectedTrajectory sectionVISampleCounts sectionVIUpdate 0 1‖ ^ 2 = 0 := by
      rw [heq, sub_self, norm_zero]; norm_num
    rw [norm_sq_eveExpectedTrajectory_sub_bobExpectedTrajectory,
      totalSamples_sectionVISampleCounts, norm_sq_allOnesVec] at hnorm0
    have hpos : 0 < (1 / ((6000 : ℕ) : ℝ) ^ 2) *
        (∑ k : Fin 100, ∑ n ∈ Finset.range 1,
          (sectionVISampleCounts k : ℝ) *
            ⟪gammaMin (3 / 2) (allOnesVec 60) (sectionVIUpdate k n),
              sectionVIUpdate k n⟫_ℝ) ^ 2 * ((60 : ℕ) : ℝ) :=
      mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hsum_neg.ne)) (by norm_num)
    linarith
  refine ⟨⟨hα_val, hα_lt⟩, hsnr, hgap0, ⟨fun k ↦ ?_, hmulti.1.2.1, hmulti.1.2.2⟩,
    ⟨strongConvexOn_globalLoss_sectionVIDataset, isMinOn_globalLoss_sectionVIDataset_iff,
      hsum_neg, htraj_ne⟩⟩
  have hmax := gammaMax_dynamic_fim_and_singularity hσ hh hα_lt.le (hgap0 k)
  have hmin := gammaMin_dynamic_fim_and_singularity hσ hh hα_lt.le (hgap0 k)
  exact ⟨isFeasibleP_gammaMax (hgap0 k) hα_lt.le, isFeasibleP_gammaMin (hgap0 k) hα_lt.le,
    hmax.2.2.1, hmin.2.2.1,
    fun σ_B h_B ↦ ⟨hmax.2.2.2.2.2.2 σ_B h_B, hmin.2.2.2.2.2.2 σ_B h_B⟩⟩

/-- **Converged-server excess-loss non-vacuity on the 60-dimensional, 100-agent benchmark**:
with exact isotropic step size `η = 30` from `w₀ = 0`, one round of Federated Averaging lands
Bob's expected trajectory at the exact global minimizer `sectionVITargetWeight`, while `gammaMin`
drives Eve's expected model `wEve` to strictly positive excess global MSE loss
`0 < (1 / 60) * ‖wEve - sectionVITargetWeight‖² ≤ globalLoss wEve - globalLoss wStar`. -/
theorem sectionVI_converged_excess_loss_nonvacuity :
    let δ_opt : Fin 100 → ℕ → EuclideanSpace ℝ (Fin 60) :=
      fun k _ ↦ localUpdateDiff (sectionVIDataset k) mseSampleLoss 30 1 0
    let wBob := bobExpectedTrajectory sectionVISampleCounts δ_opt 0 1
    let wEve := eveExpectedTrajectory sectionVISampleCounts (allOnesVec 60)
      (fun k n ↦ gammaMin (3 / 2) (allOnesVec 60) (δ_opt k n)) δ_opt 0 1
    wBob = sectionVITargetWeight ∧
      IsMinOn (globalLoss sectionVISampleCounts sectionVIDataset mseSampleLoss) Set.univ wBob ∧
      0 < (1 / 60 : ℝ) * ‖wEve - wBob‖ ^ 2 ∧
      (1 / 60 : ℝ) * ‖wEve - wBob‖ ^ 2 ≤
        globalLoss sectionVISampleCounts sectionVIDataset mseSampleLoss wEve -
          globalLoss sectionVISampleCounts sectionVIDataset mseSampleLoss wBob := by
  intro δ_opt wBob wEve
  have hδ_eq : ∀ k n, δ_opt k n = sectionVITargetWeight := fun k n ↦ by
    dsimp [δ_opt]; rw [localUpdateDiff_sectionVIDataset_zero]; norm_num
  have hm_tot : 0 < totalSamples sectionVISampleCounts := by
    rw [totalSamples_sectionVISampleCounts]; omega
  have hm_k : ∀ k : Fin 100, 0 < sectionVISampleCounts k := fun _ ↦ by norm_num
  have hwBob : wBob = sectionVITargetWeight := by
    change (bobExpectedTrajectory sectionVISampleCounts δ_opt 0 (0 + 1)) = sectionVITargetWeight
    rw [bobExpectedTrajectory_succ, bobExpectedTrajectory_zero, fedAvgStep_def, zero_add]
    simp_rw [hδ_eq _ 0, ← Finset.sum_smul, sum_sampleWeight_eq_one hm_tot, one_smul]
  have hmin : IsMinOn (globalLoss sectionVISampleCounts sectionVIDataset mseSampleLoss)
      Set.univ wBob := (isMinOn_globalLoss_sectionVIDataset_iff wBob).mpr hwBob
  have hα_lt : 1 < alphaPrime (3 / 2) (allOnesVec 60) := by
    rw [alphaPrime_allOnesVec]; norm_num
  have hgapN : ∀ k : Fin 100, ∀ n ∈ Finset.range 1,
      0 < ‖allOnesVec 60‖ ^ 2 * ‖δ_opt k n‖ ^ 2 - ⟪δ_opt k n, allOnesVec 60⟫_ℝ ^ 2 :=
    fun k n _ ↦ by
      rw [hδ_eq k n, ← one_smul ℝ sectionVITargetWeight]
      exact cauchySchwarzGap_pos_smul_sectionVITargetWeight one_ne_zero
  have hsum_neg : (∑ k : Fin 100, ∑ n ∈ Finset.range 1,
        (sectionVISampleCounts k : ℝ) *
          ⟪gammaMin (3 / 2) (allOnesVec 60) (δ_opt k n), δ_opt k n⟫_ℝ) < 0 := by
    refine Finset.sum_neg (fun k _ ↦ ?_) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    rw [Finset.sum_range_one, hδ_eq k 0, ← one_smul ℝ sectionVITargetWeight]
    exact mul_neg_of_pos_of_neg (by norm_num)
      (inner_gammaMin_smul_sectionVITargetWeight_neg one_pos)
  have hg : ∀ z, HasGradientAt (globalLoss sectionVISampleCounts sectionVIDataset mseSampleLoss)
      (∑ k, ((sectionVISampleCounts k : ℝ) / (totalSamples sectionVISampleCounts : ℝ)) •
        localGradient (sectionVIDataset k) mseSampleLoss z) z :=
    fun z ↦ hasGradientAt_globalLoss hm_k fun k i ↦
      differentiableAt_mseSampleLoss z (sectionVIDataset k i).1 (sectionVIDataset k i).2
  have hmulti := maxModShift_multiRound_guarantees hm_tot (le_refl 1) one_ne_zero
    (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 10)) hα_lt.le δ_opt 0 hgapN
  have hloss := hmulti.2.2 (globalLoss sectionVISampleCounts sectionVIDataset mseSampleLoss) _
    (1 / 30) (by norm_num) strongConvexOn_globalLoss_sectionVIDataset hg hmin
    (fun _ _ ↦ gammaMin (3 / 2) (allOnesVec 60)) (Or.inr rfl) hsum_neg.ne
  have hhalf : ((1 / 30 : ℝ) / 2) = 1 / 60 := by norm_num
  rw [hhalf] at hloss
  exact ⟨hwBob, hmin, hloss.1, hloss.2⟩

end FederatedBenchmark

end Papers.arxiv_2608_09328

end
