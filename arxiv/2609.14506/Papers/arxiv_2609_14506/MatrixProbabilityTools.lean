module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehmet Siddik Cadirci, Martin Singull,
   "Bootstrap-Calibrated Spectral Divergence Tests for Online Detection of Covariance Matrix
   Changes", arXiv:2609.14506 (v1), https://arxiv.org/abs/2609.14506. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Papers.arxiv_2609_14506.SpectralDivergence
public import TauCeti.Analysis.Matrix.MeasurableSpace

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Matrix Continuity, Measurability, and Convergence-in-Probability Tools (`arXiv:2609.14506v1`)

This module develops the matrix continuity, Borel measurability, continuous-mapping, and
stochastic-order infrastructure supporting Section 3.4 (`\label{ass:consistency}` and
`\label{thm:consistency}`) of Mehmet Sıddık Çadırcı and Martin Singull,
*Bootstrap-Calibrated Spectral Divergence Tests for Online Detection of Covariance Matrix Changes*
(`arXiv:2609.14506v1`, `main.tex` lines 473–505).

## Main declarations

* `Papers.«arxiv-2609.14506».tendsto_covSqrt_of_isSymm`,
  `Papers.«arxiv-2609.14506».tendsto_posDefInvSqrt_of_isSymm`,
  `Papers.«arxiv-2609.14506».tendsto_relativeCov`,
  `Papers.«arxiv-2609.14506».tendsto_spectralDivergence`,
  `Papers.«arxiv-2609.14506».continuous_shrinkageCov`,
  `Papers.«arxiv-2609.14506».continuous_matrixVecMeasurableEquiv`,
  `Papers.«arxiv-2609.14506».continuous_matrixVecMeasurableEquiv_symm`.
* `Papers.«arxiv-2609.14506».measurable_covSqrt`,
  `Papers.«arxiv-2609.14506».measurable_posDefInvSqrt`,
  `Papers.«arxiv-2609.14506».measurable_relativeCov`,
  `Papers.«arxiv-2609.14506».measurable_spectralDivergence`,
  `Papers.«arxiv-2609.14506».measurable_shrinkageCov`,
  `Papers.«arxiv-2609.14506».measurable_shrinkageCov_const`,
  `Papers.«arxiv-2609.14506».measurable_windowSampleMean`,
  `Papers.«arxiv-2609.14506».measurable_windowSampleCov`,
  `Papers.«arxiv-2609.14506».measurable_centeredWindowSampleCov`.
* `Papers.«arxiv-2609.14506».TendstoInProbAtTop`,
  `Papers.«arxiv-2609.14506».IsBoundedInProb`,
  `Papers.«arxiv-2609.14506».tendstoInMeasure_continuousWithinAt_of_eventually_mem`,
  `Papers.«arxiv-2609.14506».tendstoInMeasure_continuousAt`,
  `Papers.«arxiv-2609.14506».tendstoInMeasure_prodMk`,
  `Papers.«arxiv-2609.14506».tendstoInMeasure_matrixVec_iff_entrywise`,
  `Papers.«arxiv-2609.14506».tendstoInProbAtTop_natCast_mul_of_tendstoInMeasure`,
  `Papers.«arxiv-2609.14506».tendsto_measureReal_gt_one_of_tendstoInProbAtTop_of_isBoundedInProb`.

## Source correspondence

* Section 2.1 & 2.3 (`\label{eq:model}`, `\label{eq:shrinkage}`): `continuous_shrinkageCov`,
  `measurable_covSqrt`, `measurable_posDefInvSqrt`, `measurable_relativeCov`,
  `measurable_spectralDivergence`, `measurable_shrinkageCov`, `measurable_shrinkageCov_const`,
  `measurable_windowSampleMean`, `measurable_windowSampleCov`, `measurable_centeredWindowSampleCov`.
* Section 3.4 (`\label{ass:consistency}`, `\label{thm:consistency}`):
  `tendsto_covSqrt_of_isSymm`, `tendsto_posDefInvSqrt_of_isSymm`, `tendsto_relativeCov`,
  `tendsto_spectralDivergence`, `TendstoInProbAtTop`, `IsBoundedInProb`,
  `tendstoInMeasure_continuousWithinAt_of_eventually_mem`, `tendstoInMeasure_continuousAt`,
  `tendstoInMeasure_prodMk`, `tendstoInMeasure_matrixVec_iff_entrywise`,
  `tendstoInProbAtTop_natCast_mul_of_tendstoInMeasure`,
  `tendsto_measureReal_gt_one_of_tendstoInProbAtTop_of_isBoundedInProb`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti Topology
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal

namespace Papers.arxiv_2609_14506

/-! ### 1. Matrix Square-Root, Relative Covariance, and Spectral Divergence Continuity -/

section MatrixContinuity

private lemma continuous_matrix_mul {ι : Type*} [Fintype ι] :
    Continuous (fun q : Matrix ι ι ℝ × Matrix ι ι ℝ ↦ q.1 * q.2) :=
  Continuous.matrix_mul continuous_fst continuous_snd

private lemma continuous_matrix_smul_real {ι : Type*} :
    Continuous (fun q : ℝ × Matrix ι ι ℝ ↦ q.1 • q.2) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact continuous_fst.mul (Continuous.matrix_elem continuous_snd i j)

private lemma continuous_matrix_add {ι : Type*} :
    Continuous (fun q : Matrix ι ι ℝ × Matrix ι ι ℝ ↦ q.1 + q.2) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp only [Matrix.add_apply]
  exact (Continuous.matrix_elem continuous_fst i j).add
    (Continuous.matrix_elem continuous_snd i j)

/-- **Filter continuity of `Matrix.covSqrt` on symmetric matrices**: if `S_seq → S₀` along a
filter `l` with `S₀.PosDef` and eventually `(S_seq n).IsSymm`, then
`Matrix.covSqrt (S_seq n) → Matrix.covSqrt S₀` along `l`. -/
theorem tendsto_covSqrt_of_isSymm {ι : Type*} [Fintype ι]
    {α : Type*} {l : Filter α} {S_seq : α → Matrix ι ι ℝ} {S₀ : Matrix ι ι ℝ}
    (hS₀ : S₀.PosDef) (hlim : Tendsto S_seq l (𝓝 S₀))
    (hsymm : ∀ᶠ n in l, (S_seq n).IsSymm) :
    Tendsto (fun n ↦ Matrix.covSqrt (S_seq n)) l (𝓝 (Matrix.covSqrt S₀)) := by
  classical
  open scoped Matrix.Norms.L2Operator in
  have hcov : ∀ {S : Matrix ι ι ℝ}, S.PosDef → Matrix.covSqrt S = CFC.sqrt S := fun {S} hS ↦
    ((hS.posSemidef.eq_covSqrt_iff (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S))).mpr
      (CFC.sqrt_mul_sqrt_self S (Matrix.nonneg_iff_posSemidef.mpr hS.posSemidef))).symm
  have hherm : ∀ᶠ n in l, (S_seq n).IsHermitian :=
    hsymm.mono fun _ h ↦ Matrix.isHermitian_iff_isSymm.mpr h
  have hpos : ∀ᶠ n in l, (S_seq n).PosDef :=
    hS₀.eventually_posDef_of_isHermitian hlim hherm
  have hcfc : Tendsto (fun n ↦ CFC.sqrt (S_seq n)) l (𝓝 (CFC.sqrt S₀)) :=
    hS₀.tendsto_cfc_sqrt_of_isHermitian hlim hherm
  rw [hcov hS₀]
  exact hcfc.congr' (hpos.mono fun _ hn ↦ (hcov hn).symm)

/-- **Filter continuity of `Matrix.posDefInvSqrt` on symmetric matrices**: if `S_seq → S₀` along
`l` with `S₀.PosDef` and eventually `(S_seq n).IsSymm`, then
`Matrix.posDefInvSqrt (S_seq n) → Matrix.posDefInvSqrt S₀` along `l`. -/
theorem tendsto_posDefInvSqrt_of_isSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} {l : Filter α} {S_seq : α → Matrix ι ι ℝ} {S₀ : Matrix ι ι ℝ}
    (hS₀ : S₀.PosDef) (hlim : Tendsto S_seq l (𝓝 S₀))
    (hsymm : ∀ᶠ n in l, (S_seq n).IsSymm) :
    Tendsto (fun n ↦ Matrix.posDefInvSqrt (S_seq n)) l (𝓝 (Matrix.posDefInvSqrt S₀)) := by
  simp_rw [Matrix.posDefInvSqrt_def]
  exact hS₀.posDef_covSqrt.tendsto_inv (tendsto_covSqrt_of_isSymm hS₀ hlim hsymm)

/-- **Filter continuity of `relativeCov`**: if `S₀_seq → S₀` (`S₀.PosDef`, eventually symmetric)
and `S₁_seq → S₁` along a filter `l`, then
`relativeCov (S₀_seq n) (S₁_seq n) → relativeCov S₀ S₁` along `l`. -/
theorem tendsto_relativeCov {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} {l : Filter α} {S₀_seq S₁_seq : α → Matrix ι ι ℝ} {S₀ S₁ : Matrix ι ι ℝ}
    (hS₀ : S₀.PosDef) (hlim₀ : Tendsto S₀_seq l (𝓝 S₀))
    (hsymm₀ : ∀ᶠ n in l, (S₀_seq n).IsSymm) (hlim₁ : Tendsto S₁_seq l (𝓝 S₁)) :
    Tendsto (fun n ↦ relativeCov (S₀_seq n) (S₁_seq n)) l (𝓝 (relativeCov S₀ S₁)) := by
  simp_rw [relativeCov_def]
  have hinv := tendsto_posDefInvSqrt_of_isSymm hS₀ hlim₀ hsymm₀
  have hleft : Tendsto (fun n ↦ Matrix.posDefInvSqrt (S₀_seq n) * S₁_seq n) l
      (𝓝 (Matrix.posDefInvSqrt S₀ * S₁)) :=
    continuous_matrix_mul.continuousAt.tendsto.comp
      ((hinv.prodMk hlim₁).mono_right nhds_prod_eq.ge)
  exact continuous_matrix_mul.continuousAt.tendsto.comp
    ((hleft.prodMk hinv).mono_right nhds_prod_eq.ge)

/-- **Filter continuity of `spectralDivergence d` at positive-definite matrices**: for every
`d : DivergenceKind`, if `Ψ.PosDef` and `Ψ_seq → Ψ` along `l`, then
`spectralDivergence d (Ψ_seq n) → spectralDivergence d Ψ` along `l`. -/
theorem tendsto_spectralDivergence {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : DivergenceKind) {α : Type*} {l : Filter α} {Ψ_seq : α → Matrix ι ι ℝ}
    {Ψ : Matrix ι ι ℝ} (hΨ : Ψ.PosDef) (hlim : Tendsto Ψ_seq l (𝓝 Ψ)) :
    Tendsto (fun n ↦ spectralDivergence d (Ψ_seq n)) l (𝓝 (spectralDivergence d Ψ)) := by
  have htr : Tendsto (fun n ↦ (Ψ_seq n).trace) l (𝓝 Ψ.trace) :=
    (Continuous.matrix_trace continuous_id).continuousAt.tendsto.comp hlim
  have hdet : Tendsto (fun n ↦ (Ψ_seq n).det) l (𝓝 Ψ.det) :=
    (Continuous.matrix_det continuous_id).continuousAt.tendsto.comp hlim
  have hlog_det : Tendsto (fun n ↦ Real.log (Ψ_seq n).det) l (𝓝 (Real.log Ψ.det)) :=
    (Real.continuousAt_log hΨ.det_pos.ne').tendsto.comp hdet
  have hinv_tr : Tendsto (fun n ↦ (Ψ_seq n)⁻¹.trace) l (𝓝 Ψ⁻¹.trace) :=
    (Continuous.matrix_trace continuous_id).continuousAt.tendsto.comp (hΨ.tendsto_inv hlim)
  cases d with
  | kl10 =>
      simp_rw [spectralDivergence_kl10, klDiv10_def]
      exact tendsto_const_nhds.mul ((htr.sub hlog_det).sub tendsto_const_nhds)
  | kl01 =>
      simp_rw [spectralDivergence_kl01, klDiv01_def]
      exact tendsto_const_nhds.mul ((hinv_tr.add hlog_det).sub tendsto_const_nhds)
  | jeffreys =>
      simp_rw [spectralDivergence_jeffreys, jeffreysDiv_def, klDiv10_def, klDiv01_def]
      exact (tendsto_const_nhds.mul ((htr.sub hlog_det).sub tendsto_const_nhds)).add
        (tendsto_const_nhds.mul ((hinv_tr.add hlog_det).sub tendsto_const_nhds))
  | bhattacharyya =>
      simp_rw [spectralDivergence_bhattacharyya, bhattacharyyaDiv_def]
      have hmid_cont : Continuous (fun M : Matrix ι ι ℝ ↦ ((1 / 2 : ℝ) • (1 + M)).det) := by
        refine Continuous.matrix_det ?_
        exact continuous_matrix_smul_real.comp
          (continuous_const.prodMk
            (continuous_matrix_add.comp (continuous_const.prodMk continuous_id)))
      have hmid_det :
          Tendsto (fun n ↦ ((1 / 2 : ℝ) • (1 + Ψ_seq n)).det) l
            (𝓝 ((1 / 2 : ℝ) • (1 + Ψ)).det) :=
        hmid_cont.continuousAt.tendsto.comp hlim
      have hsqrt_det :
          Tendsto (fun n ↦ Real.sqrt (Ψ_seq n).det) l (𝓝 (Real.sqrt Ψ.det)) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp hdet
      have hsqrt_pos : 0 < Real.sqrt Ψ.det := Real.sqrt_pos.mpr hΨ.det_pos
      have hmid_posDef : ((1 / 2 : ℝ) • (1 + Ψ)).PosDef :=
        (Matrix.PosDef.one.add hΨ).smul (by norm_num : (0 : ℝ) < 1 / 2)
      have hquot_ne : ((1 / 2 : ℝ) • (1 + Ψ)).det / Real.sqrt Ψ.det ≠ 0 :=
        (div_pos hmid_posDef.det_pos hsqrt_pos).ne'
      have hquot := hmid_det.div hsqrt_det hsqrt_pos.ne'
      exact tendsto_const_nhds.mul ((Real.continuousAt_log hquot_ne).tendsto.comp hquot)

/-- Joint continuity of the linear shrinkage operator `(ρ, S) ↦ shrinkageCov ρ S`. -/
theorem continuous_shrinkageCov {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Continuous (fun q : ℝ × Matrix ι ι ℝ ↦ shrinkageCov q.1 q.2) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp_rw [shrinkageCov_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have htr : Continuous (fun q : ℝ × Matrix ι ι ℝ ↦ q.2.trace) :=
    (Continuous.matrix_trace continuous_id).comp continuous_snd
  exact ((continuous_const.sub continuous_fst).mul
    (Continuous.matrix_elem continuous_snd i j)).add
      (continuous_fst.mul ((htr.div_const _).mul continuous_const))

/-- Continuity of the column-major vectorization equivalence `TauCeti.matrixVecMeasurableEquiv 2`
from `Matrix ι ι ℝ` into `EuclideanSpace ℝ (ι × ι)`. -/
theorem continuous_matrixVecMeasurableEquiv {ι : Type*} :
    Continuous (TauCeti.matrixVecMeasurableEquiv (m := ι) (n := ι) (α := ℝ) 2) := by
  have heq : (TauCeti.matrixVecMeasurableEquiv (m := ι) (n := ι) (α := ℝ) 2 :
      Matrix ι ι ℝ → EuclideanSpace ℝ (ι × ι)) = fun A ↦ WithLp.toLp 2 A.vec :=
    funext (TauCeti.matrixVecMeasurableEquiv_apply 2)
  rw [heq]
  refine (PiLp.continuous_toLp 2 (fun _ : ι × ι ↦ ℝ)).comp (continuous_pi fun p ↦ ?_)
  simp_rw [Matrix.vec_eq_uncurry]
  exact Continuous.matrix_elem continuous_id p.2 p.1

/-- Continuity of `(TauCeti.matrixVecMeasurableEquiv 2).symm` from `EuclideanSpace ℝ (ι × ι)`
to `Matrix ι ι ℝ`. -/
theorem continuous_matrixVecMeasurableEquiv_symm {ι : Type*} :
    Continuous (TauCeti.matrixVecMeasurableEquiv (m := ι) (n := ι) (α := ℝ) 2).symm := by
  have heq : ((TauCeti.matrixVecMeasurableEquiv (m := ι) (n := ι) (α := ℝ) 2).symm :
      EuclideanSpace ℝ (ι × ι) → Matrix ι ι ℝ) = fun x ↦ Matrix.of fun i j ↦ x.ofLp (j, i) :=
    funext (TauCeti.matrixVecMeasurableEquiv_symm_apply 2)
  rw [heq]
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  exact (continuous_apply (j, i)).comp (PiLp.continuous_ofLp 2 (fun _ : ι × ι ↦ ℝ))

end MatrixContinuity

/-! ### 2. Measurability of Matrix Operators, Divergences, and Window Estimators -/

section MatrixMeasurability

private lemma measurable_euclideanSpace_apply {Ω ι : Type*} [MeasurableSpace Ω]
    {f : Ω → EuclideanSpace ℝ ι} (hf : Measurable f) (i : ι) :
    Measurable (fun ω ↦ f ω i) :=
  (measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 (ι → ℝ)).comp hf)

/-- Borel measurability of the symmetric matrix square root `Matrix.covSqrt`. -/
theorem measurable_covSqrt {ι : Type*} [Fintype ι] :
    Measurable (Matrix.covSqrt : Matrix ι ι ℝ → Matrix ι ι ℝ) := by
  classical
  have hcov : (Matrix.covSqrt : Matrix ι ι ℝ → Matrix ι ι ℝ) = CFC.sqrt := by
    ext S i j
    rw [Matrix.covSqrt_def]
  rw [hcov]
  open scoped Matrix.Norms.L2Operator in
  exact CFC.measurable_sqrt

/-- Borel measurability of the symmetric inverse matrix square root `Matrix.posDefInvSqrt`. -/
theorem measurable_posDefInvSqrt {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Measurable (Matrix.posDefInvSqrt : Matrix ι ι ℝ → Matrix ι ι ℝ) := by
  change Measurable fun S : Matrix ι ι ℝ ↦ Matrix.posDefInvSqrt S
  simp_rw [Matrix.posDefInvSqrt_def]
  exact TauCeti.measurable_matrix_inv.comp measurable_covSqrt

/-- Joint Borel measurability of the relative covariance operator `(S₀, S₁) ↦ relativeCov S₀ S₁`. -/
theorem measurable_relativeCov {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Measurable (fun q : Matrix ι ι ℝ × Matrix ι ι ℝ ↦ relativeCov q.1 q.2) := by
  simp_rw [relativeCov_def]
  exact ((measurable_posDefInvSqrt.comp measurable_fst).mul measurable_snd).mul
    (measurable_posDefInvSqrt.comp measurable_fst)

/-- Borel measurability of `spectralDivergence d` for every `d : DivergenceKind`. -/
theorem measurable_spectralDivergence {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : DivergenceKind) :
    Measurable (spectralDivergence d : Matrix ι ι ℝ → ℝ) := by
  have htr : Measurable (fun M : Matrix ι ι ℝ ↦ M.trace) :=
    (Continuous.matrix_trace continuous_id).measurable
  have hdet : Measurable (fun M : Matrix ι ι ℝ ↦ M.det) :=
    (Continuous.matrix_det continuous_id).measurable
  have hlog : Measurable (fun M : Matrix ι ι ℝ ↦ Real.log M.det) :=
    Real.measurable_log.comp hdet
  have hinv : Measurable (fun M : Matrix ι ι ℝ ↦ M⁻¹.trace) :=
    htr.comp TauCeti.measurable_matrix_inv
  cases d with
  | kl10 =>
      change Measurable fun M : Matrix ι ι ℝ ↦ spectralDivergence .kl10 M
      simp_rw [spectralDivergence_kl10, klDiv10_def]
      exact measurable_const.mul ((htr.sub hlog).sub measurable_const)
  | kl01 =>
      change Measurable fun M : Matrix ι ι ℝ ↦ spectralDivergence .kl01 M
      simp_rw [spectralDivergence_kl01, klDiv01_def]
      exact measurable_const.mul ((hinv.add hlog).sub measurable_const)
  | jeffreys =>
      change Measurable fun M : Matrix ι ι ℝ ↦ spectralDivergence .jeffreys M
      simp_rw [spectralDivergence_jeffreys, jeffreysDiv_def, klDiv10_def, klDiv01_def]
      exact (measurable_const.mul ((htr.sub hlog).sub measurable_const)).add
        (measurable_const.mul ((hinv.add hlog).sub measurable_const))
  | bhattacharyya =>
      change Measurable fun M : Matrix ι ι ℝ ↦ spectralDivergence .bhattacharyya M
      simp_rw [spectralDivergence_bhattacharyya, bhattacharyyaDiv_def]
      have hmid : Measurable (fun M : Matrix ι ι ℝ ↦ ((1 / 2 : ℝ) • (1 + M)).det) := by
        refine (Continuous.matrix_det ?_).measurable
        exact continuous_matrix_smul_real.comp
          (continuous_const.prodMk
            (continuous_matrix_add.comp (continuous_const.prodMk continuous_id)))
      exact measurable_const.mul
        (Real.measurable_log.comp (hmid.div (Real.continuous_sqrt.measurable.comp hdet)))

/-- Joint Borel measurability of the linear shrinkage operator `(ρ, S) ↦ shrinkageCov ρ S`. -/
theorem measurable_shrinkageCov {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Measurable (fun q : ℝ × Matrix ι ι ℝ ↦ shrinkageCov q.1 q.2) :=
  continuous_shrinkageCov.measurable

/-- Borel measurability of `shrinkageCov ρ` at a fixed shrinkage weight `ρ : ℝ`. -/
theorem measurable_shrinkageCov_const {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : ℝ) :
    Measurable (shrinkageCov ρ : Matrix ι ι ℝ → Matrix ι ι ℝ) :=
  measurable_shrinkageCov.comp (measurable_const.prodMk measurable_id)

/-- Measurability of the sliding-window sample mean `windowSampleMean X t k` for any measurable
observation stream `X`. -/
theorem measurable_windowSampleMean {Ω ι : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → EuclideanSpace ℝ ι} (hX : ∀ m, Measurable (X m)) (t k : ℕ) :
    Measurable (windowSampleMean X t k) := by
  have heq : windowSampleMean X t k =
      fun ω ↦ WithLp.toLp 2 fun i ↦ (k : ℝ)⁻¹ * ∑ j : Fin k, X (t + j.1) ω i := by
    funext ω
    ext i
    exact windowSampleMean_apply X t k ω i
  rw [heq]
  refine (WithLp.measurable_toLp 2 (ι → ℝ)).comp (Measurable.of_eval fun i ↦ ?_)
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
    measurable_euclideanSpace_apply (hX (t + j.1)) i)

/-- Measurability of the uncentered sliding-window sample covariance `windowSampleCov X t k` for
any measurable observation stream `X`. -/
theorem measurable_windowSampleCov {Ω ι : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → EuclideanSpace ℝ ι} (hX : ∀ m, Measurable (X m)) (t k : ℕ) :
    Measurable (windowSampleCov X t k) := by
  rw [Matrix.measurable_iff]
  intro i j
  simp_rw [windowSampleCov_def, windowMatrix_def, Matrix.sampleCovariance_apply,
    Matrix.of_apply, star_trivial, smul_eq_mul]
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun m _ ↦
    (measurable_euclideanSpace_apply (hX (t + m.1)) i).mul
      (measurable_euclideanSpace_apply (hX (t + m.1)) j))

/-- Measurability of the mean-centered sliding-window sample covariance
`centeredWindowSampleCov X t k` for any measurable observation stream `X`. -/
theorem measurable_centeredWindowSampleCov {Ω ι : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → EuclideanSpace ℝ ι} (hX : ∀ m, Measurable (X m)) (t k : ℕ) :
    Measurable (centeredWindowSampleCov X t k) := by
  rw [Matrix.measurable_iff]
  intro i j
  simp_rw [centeredWindowSampleCov_def, centeredWindowMatrix_def,
    Matrix.sampleCovariance_apply, Matrix.of_apply, star_trivial, smul_eq_mul]
  have hmean_i := measurable_euclideanSpace_apply (measurable_windowSampleMean hX t k) i
  have hmean_j := measurable_euclideanSpace_apply (measurable_windowSampleMean hX t k) j
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun m _ ↦
    ((measurable_euclideanSpace_apply (hX (t + m.1)) i).sub hmean_i).mul
      ((measurable_euclideanSpace_apply (hX (t + m.1)) j).sub hmean_j))

end MatrixMeasurability

/-! ### 3. Convergence in Probability, Continuous Mapping, and `O_P(1)` Calculus -/

section ConvergenceInProbability

private lemma tendsto_finset_sum_zero {ι α : Type*} (s : Finset ι)
    {l : Filter α} {f : ι → α → ℝ≥0∞} (hf : ∀ p ∈ s, Tendsto (f p) l (𝓝 0)) :
    Tendsto (fun i ↦ ∑ p ∈ s, f p i) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      simpa using (hf a (Finset.mem_insert_self a s)).add
        (ih fun p hp ↦ hf p (Finset.mem_insert_of_mem hp))

/-- **Convergence in probability to $+\infty$** ($X_i \xrightarrow{P} \infty$ along filter `l`):
for every threshold $M \in \mathbb{R}$, $\mathbb{P}(X_i > M) \to 1$ along `l`. -/
def TendstoInProbAtTop {Ω α : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : α → Ω → ℝ) (l : Filter α) : Prop :=
  ∀ M : ℝ, Tendsto (fun i ↦ P.real {ω | M < X i ω}) l (𝓝 1)

/-- Definitional unfolding of `TendstoInProbAtTop`. -/
theorem tendstoInProbAtTop_def {Ω α : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : α → Ω → ℝ) (l : Filter α) :
    TendstoInProbAtTop P X l ↔ ∀ M : ℝ, Tendsto (fun i ↦ P.real {ω | M < X i ω}) l (𝓝 1) :=
  Iff.rfl

/-- Complement characterization of `TendstoInProbAtTop`: on a probability space with measurable
`X i`, `TendstoInProbAtTop P X l` holds if and only if $\mathbb{P}(X_i \le M) \to 0$ along `l` for
every $M \in \mathbb{R}$. -/
theorem tendstoInProbAtTop_iff_measureReal_le {Ω α : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : α → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) {l : Filter α} :
    TendstoInProbAtTop P X l ↔ ∀ M : ℝ, Tendsto (fun i ↦ P.real {ω | X i ω ≤ M}) l (𝓝 0) := by
  have hcomp : ∀ i (M : ℝ), P.real {ω | X i ω ≤ M} = 1 - P.real {ω | M < X i ω} := by
    intro i M
    have hset : {ω | X i ω ≤ M} = {ω | M < X i ω}ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt]
    have hcompl := measureReal_compl (μ := P) (measurableSet_lt (measurable_const (a := M)) (hX i))
    have huniv : P.real Set.univ = 1 := by simp [Measure.real]
    rw [hset, hcompl, huniv]
  simp_rw [tendstoInProbAtTop_def, hcomp]
  constructor
  · intro h M
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (h M)
  · intro h M
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (h M)

/-- **Stochastic boundedness** ($X_i = O_P(1)$ along filter `l`):
for every $\varepsilon > 0$, there exists $K > 0$ such that eventually along `l`,
$\mathbb{P}(|X_i| > K) \le \varepsilon$. -/
def IsBoundedInProb {Ω α : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : α → Ω → ℝ) (l : Filter α) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in l, P.real {ω | K < |X i ω|} ≤ ε

/-- Definitional unfolding of `IsBoundedInProb`. -/
theorem isBoundedInProb_def {Ω α : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : α → Ω → ℝ) (l : Filter α) :
    IsBoundedInProb P X l ↔
      ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in l, P.real {ω | K < |X i ω|} ≤ ε :=
  Iff.rfl

/-- Any deterministically bounded family `c : α → ℝ` along `l` is $O_P(1)$ under any measure `P`. -/
theorem isBoundedInProb_of_eventually_abs_le {Ω α : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {c : α → ℝ} {l : Filter α} {B : ℝ} (hB : ∀ᶠ i in l, |c i| ≤ B) :
    IsBoundedInProb P (fun i _ ↦ c i) l := by
  intro ε hε
  refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right B 1), ?_⟩
  filter_upwards [hB] with i hi
  have hemp : {ω : Ω | max B 1 < |c i|} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    exact hi.trans (le_max_left B 1)
  rw [hemp, measureReal_empty]
  exact hε.le

/-- **Continuous mapping theorem for `TendstoInMeasure` on a subspace `s`**:
if `X i` takes values in `s` eventually `P`-a.e., `X i → x₀` in probability along `l`, and
`f : E → F` is continuous within `s` at `x₀`, then `f (X i ·) → f x₀` in probability along `l`. -/
theorem tendstoInMeasure_continuousWithinAt_of_eventually_mem
    {Ω α E F : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E] [PseudoMetricSpace F]
    {P : Measure Ω} {l : Filter α} {X : α → Ω → E} {s : Set E} {x₀ : E} {f : E → F}
    (hX_mem : ∀ᶠ i in l, ∀ᵐ ω ∂P, X i ω ∈ s)
    (hX_prob : TendstoInMeasure P X l (fun _ ↦ x₀))
    (hf : ContinuousWithinAt f s x₀) :
    TendstoInMeasure P (fun i ω ↦ f (X i ω)) l (fun _ ↦ f x₀) := by
  intro ε hε
  obtain ⟨r, _, hr0_enn, hr_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have hr : 0 < r := ENNReal.ofReal_pos.mp hr0_enn
  obtain ⟨δ, hδ, hmap⟩ := Metric.continuousWithinAt_iff.mp hf r hr
  have hδ_enn : (0 : ℝ≥0∞) < ENNReal.ofReal δ := ENNReal.ofReal_pos.mpr hδ
  have hle : ∀ᶠ i in l,
      P {ω | ε ≤ edist (f (X i ω)) (f x₀)} ≤ P {ω | ENNReal.ofReal δ ≤ edist (X i ω) x₀} := by
    filter_upwards [hX_mem] with i hi
    have hnull : P {ω | X i ω ∉ s} = 0 := ae_iff.mp hi
    have hsub : {ω | ε ≤ edist (f (X i ω)) (f x₀)} ⊆
        {ω | X i ω ∉ s} ∪ {ω | ENNReal.ofReal δ ≤ edist (X i ω) x₀} := by
      intro ω hω
      by_cases hmem : X i ω ∈ s
      · right
        by_contra hlt_enn
        simp only [Set.mem_ofPred_eq, not_le, edist_dist] at hlt_enn
        have hlt_dist : dist (X i ω) x₀ < δ := (ENNReal.ofReal_lt_ofReal_iff hδ).mp hlt_enn
        have hlt_f : dist (f (X i ω)) (f x₀) < r := hmap hmem hlt_dist
        have hle_enn : edist (f (X i ω)) (f x₀) ≤ ENNReal.ofReal r := by
          rw [edist_dist]
          exact ENNReal.ofReal_le_ofReal hlt_f.le
        exact not_le_of_gt (hle_enn.trans_lt hr_lt) hω
      · exact Or.inl hmem
    calc P {ω | ε ≤ edist (f (X i ω)) (f x₀)}
        ≤ P ({ω | X i ω ∉ s} ∪ {ω | ENNReal.ofReal δ ≤ edist (X i ω) x₀}) :=
          measure_mono hsub
      _ ≤ P {ω | X i ω ∉ s} + P {ω | ENNReal.ofReal δ ≤ edist (X i ω) x₀} :=
          measure_union_le _ _
      _ = P {ω | ENNReal.ofReal δ ≤ edist (X i ω) x₀} := by rw [hnull, zero_add]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hX_prob _ hδ_enn)
    (Eventually.of_forall fun _ ↦ bot_le) hle

/-- **Continuous mapping theorem for `TendstoInMeasure` (unconditional)**:
if `X i → x₀` in probability along `l` and `f : E → F` is continuous at `x₀`, then
`f (X i ·) → f x₀` in probability along `l`. -/
theorem tendstoInMeasure_continuousAt
    {Ω α E F : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E] [PseudoMetricSpace F]
    {P : Measure Ω} {l : Filter α} {X : α → Ω → E} {x₀ : E} {f : E → F}
    (hX_prob : TendstoInMeasure P X l (fun _ ↦ x₀)) (hf : ContinuousAt f x₀) :
    TendstoInMeasure P (fun i ω ↦ f (X i ω)) l (fun _ ↦ f x₀) :=
  tendstoInMeasure_continuousWithinAt_of_eventually_mem
    (Eventually.of_forall fun _ ↦ ae_of_all _ fun _ ↦ Set.mem_univ _) hX_prob
    hf.continuousWithinAt

/-- Joint convergence in probability of a pair of families converging in probability to constants.
-/
theorem tendstoInMeasure_prodMk
    {Ω α E F : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E] [PseudoMetricSpace F]
    {P : Measure Ω} {l : Filter α} {X : α → Ω → E} {Y : α → Ω → F} {x₀ : E} {y₀ : F}
    (hX : TendstoInMeasure P X l (fun _ ↦ x₀)) (hY : TendstoInMeasure P Y l (fun _ ↦ y₀)) :
    TendstoInMeasure P (fun i ω ↦ (X i ω, Y i ω)) l (fun _ ↦ (x₀, y₀)) := by
  intro ε hε
  have hle : ∀ i, P {ω | ε ≤ edist (X i ω, Y i ω) (x₀, y₀)} ≤
      P {ω | ε ≤ edist (X i ω) x₀} + P {ω | ε ≤ edist (Y i ω) y₀} := by
    intro i
    have hset : {ω | ε ≤ edist (X i ω, Y i ω) (x₀, y₀)} =
        {ω | ε ≤ edist (X i ω) x₀} ∪ {ω | ε ≤ edist (Y i ω) y₀} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_union, Prod.edist_eq, le_sup_iff]
    rw [hset]
    exact measure_union_le _ _
  have hsum : Tendsto
      (fun i ↦ P {ω | ε ≤ edist (X i ω) x₀} + P {ω | ε ≤ edist (Y i ω) y₀}) l (𝓝 0) := by
    simpa using (hX ε hε).add (hY ε hε)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ bot_le) (Eventually.of_forall hle)

/-- **Equivalence between Euclidean-vector `TendstoInMeasure` and entrywise convergence in
probability for finite-dimensional matrices**: for `[Fintype ι]`, a matrix family `M i`
converges in probability to a constant matrix `M₀` in `EuclideanSpace ℝ (ι × ι)` if and only if
every entry `M i · r c` converges in probability to `M₀ r c` in `ℝ`. -/
theorem tendstoInMeasure_matrixVec_iff_entrywise {Ω α ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} {l : Filter α} {M : α → Ω → Matrix ι ι ℝ} {M₀ : Matrix ι ι ℝ} :
    TendstoInMeasure P (fun i ω ↦ TauCeti.matrixVecMeasurableEquiv 2 (M i ω)) l
        (fun _ ↦ TauCeti.matrixVecMeasurableEquiv 2 M₀) ↔
      ∀ r c : ι, TendstoInMeasure P (fun i ω ↦ M i ω r c) l (fun _ ↦ M₀ r c) := by
  constructor
  · intro hM r c
    have hcont : Continuous (fun v : EuclideanSpace ℝ (ι × ι) ↦
        (TauCeti.matrixVecMeasurableEquiv (m := ι) (n := ι) (α := ℝ) 2).symm v r c) :=
      (Continuous.matrix_elem continuous_id r c).comp continuous_matrixVecMeasurableEquiv_symm
    have hcomp := tendstoInMeasure_continuousAt hM hcont.continuousAt
    simpa only [MeasurableEquiv.symm_apply_apply] using hcomp
  · intro hentry ε hε
    obtain ⟨r, _, hr0_enn, hr_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
    have hr : 0 < r := ENNReal.ofReal_pos.mp hr0_enn
    have hN_pos : (0 : ℝ) < (Fintype.card (ι × ι) : ℝ) + 1 := by positivity
    set δ : ℝ := r / Real.sqrt ((Fintype.card (ι × ι) : ℝ) + 1)
    have hδ : 0 < δ := div_pos hr (Real.sqrt_pos.mpr hN_pos)
    have hδ_enn : (0 : ℝ≥0∞) < ENNReal.ofReal δ := ENNReal.ofReal_pos.mpr hδ
    have hle : ∀ i,
        P {ω | ε ≤ edist (TauCeti.matrixVecMeasurableEquiv 2 (M i ω))
          (TauCeti.matrixVecMeasurableEquiv 2 M₀)} ≤
        ∑ p : ι × ι, P {ω | ENNReal.ofReal δ ≤ edist (M i ω p.2 p.1) (M₀ p.2 p.1)} := by
      intro i
      have hsub : {ω | ε ≤ edist (TauCeti.matrixVecMeasurableEquiv 2 (M i ω))
            (TauCeti.matrixVecMeasurableEquiv 2 M₀)} ⊆
          ⋃ p ∈ (Finset.univ : Finset (ι × ι)),
            {ω | ENNReal.ofReal δ ≤ edist (M i ω p.2 p.1) (M₀ p.2 p.1)} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_const] at hω ⊢
        by_contra! hlt
        have hlt_real : ∀ p : ι × ι, dist (M i ω p.2 p.1) (M₀ p.2 p.1) < δ := fun p ↦ by
          have hp := hlt p
          rw [edist_dist] at hp
          exact (ENNReal.ofReal_lt_ofReal_iff hδ).mp hp
        have hsq : dist (TauCeti.matrixVecMeasurableEquiv 2 (M i ω))
            (TauCeti.matrixVecMeasurableEquiv 2 M₀) ^ 2 < r ^ 2 := by
          rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
          simp only [TauCeti.matrixVecMeasurableEquiv_apply, WithLp.ofLp_toLp,
            Matrix.vec_eq_uncurry]
          have hsum : ∑ p : ι × ι, dist (M i ω p.2 p.1) (M₀ p.2 p.1) ^ 2 ≤
              (Fintype.card (ι × ι) : ℝ) * δ ^ 2 := by
            calc ∑ p : ι × ι, dist (M i ω p.2 p.1) (M₀ p.2 p.1) ^ 2
                ≤ ∑ _ : ι × ι, δ ^ 2 :=
                  Finset.sum_le_sum fun p _ ↦ pow_le_pow_left₀ dist_nonneg (hlt_real p).le 2
              _ = (Fintype.card (ι × ι) : ℝ) * δ ^ 2 := by simp [nsmul_eq_mul]
          have hstrict : (Fintype.card (ι × ι) : ℝ) * δ ^ 2 < r ^ 2 := by
            simp only [δ, div_pow, Real.sq_sqrt hN_pos.le, mul_div_assoc', div_lt_iff₀ hN_pos]
            nlinarith [sq_pos_of_pos hr]
          exact hsum.trans_lt hstrict
        have hlt_euc : dist (TauCeti.matrixVecMeasurableEquiv 2 (M i ω))
            (TauCeti.matrixVecMeasurableEquiv 2 M₀) < r := by
          nlinarith [dist_nonneg (x := TauCeti.matrixVecMeasurableEquiv 2 (M i ω))
            (y := TauCeti.matrixVecMeasurableEquiv 2 M₀)]
        have hle_euc : edist (TauCeti.matrixVecMeasurableEquiv 2 (M i ω))
            (TauCeti.matrixVecMeasurableEquiv 2 M₀) ≤ ENNReal.ofReal r := by
          rw [edist_dist]
          exact ENNReal.ofReal_le_ofReal hlt_euc.le
        exact not_le_of_gt (hle_euc.trans_lt hr_lt) hω
      exact (measure_mono hsub).trans (measure_biUnion_finset_le Finset.univ _)
    have hsum_lim : Tendsto (fun i ↦ ∑ p : ι × ι,
        P {ω | ENNReal.ofReal δ ≤ edist (M i ω p.2 p.1) (M₀ p.2 p.1)}) l (𝓝 0) :=
      tendsto_finset_sum_zero (Finset.univ : Finset (ι × ι)) fun p _ ↦ hentry p.2 p.1 _ hδ_enn
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
      (Eventually.of_forall fun _ ↦ bot_le) (Eventually.of_forall hle)

/-- **Scaling divergence to $+\infty$ in probability**: if `D i → μ > 0` in probability and
`k i → ∞` along `l`, then `(k i : ℝ) * D i · → ∞` in probability along `l`. -/
theorem tendstoInProbAtTop_natCast_mul_of_tendstoInMeasure {Ω α : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : α → ℕ} {l : Filter α}
    (hk : Tendsto k l atTop) {D : α → Ω → ℝ} (hD_meas : ∀ i, Measurable (D i))
    {μ : ℝ} (hD_prob : TendstoInMeasure P D l (fun _ ↦ μ)) (hμ : 0 < μ) :
    TendstoInProbAtTop P (fun i ω ↦ (k i : ℝ) * D i ω) l := by
  have hkD_meas : ∀ i, Measurable (fun ω ↦ (k i : ℝ) * D i ω) :=
    fun i ↦ measurable_const.mul (hD_meas i)
  rw [tendstoInProbAtTop_iff_measureReal_le hkD_meas]
  intro M
  have hμ2 : 0 < μ / 2 := half_pos hμ
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (M / (μ / 2))
  have hk_ev : ∀ᶠ i in l, K₀ ≤ k i := hk.eventually_ge_atTop K₀
  have hD_ev := hD_prob (ENNReal.ofReal (μ / 2)) (ENNReal.ofReal_pos.mpr hμ2)
  have hle : ∀ᶠ i in l, P.real {ω | (k i : ℝ) * D i ω ≤ M} ≤
      (P {ω | ENNReal.ofReal (μ / 2) ≤ edist (D i ω) μ}).toReal := by
    filter_upwards [hk_ev] with i hi
    have hsub : {ω | (k i : ℝ) * D i ω ≤ M} ⊆
        {ω | ENNReal.ofReal (μ / 2) ≤ edist (D i ω) μ} := by
      intro ω hω
      change (k i : ℝ) * D i ω ≤ M at hω
      by_contra hlt_enn
      simp only [Set.mem_ofPred_eq, not_le, edist_dist, Real.dist_eq] at hlt_enn
      have hlt_dist : |D i ω - μ| < μ / 2 := (ENNReal.ofReal_lt_ofReal_iff hμ2).mp hlt_enn
      have hD_gt : μ / 2 < D i ω := by linarith [(abs_lt.mp hlt_dist).1]
      have hk_gt : M < (k i : ℝ) * (μ / 2) := by
        have h1 : M < (K₀ : ℝ) * (μ / 2) := (div_lt_iff₀ hμ2).mp hK₀
        have h2 : (K₀ : ℝ) ≤ (k i : ℝ) := Nat.cast_le.mpr hi
        nlinarith
      have hmul_gt : M < (k i : ℝ) * D i ω := by
        have hk_nn : (0 : ℝ) ≤ (k i : ℝ) := Nat.cast_nonneg _
        nlinarith
      exact not_le_of_gt hmul_gt hω
    exact measureReal_mono hsub
  have hlim_real : Tendsto
      (fun i ↦ (P {ω | ENNReal.ofReal (μ / 2) ≤ edist (D i ω) μ}).toReal) l (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hD_ev
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_real
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) hle

/-- **Rejection probability converges to $1$**: on a probability space, if
$T_i \xrightarrow{P} \infty$ and $c_i = O_P(1)$ along `l` (with `T i` and `c i` measurable), then
$\mathbb{P}(T_i > c_i) \to 1$ along `l`. -/
theorem tendsto_measureReal_gt_one_of_tendstoInProbAtTop_of_isBoundedInProb
    {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T c : α → Ω → ℝ} (hT_meas : ∀ i, Measurable (T i)) (hc_meas : ∀ i, Measurable (c i))
    {l : Filter α} (hT : TendstoInProbAtTop P T l) (hc : IsBoundedInProb P c l) :
    Tendsto (fun i ↦ P.real {ω | c i ω < T i ω}) l (𝓝 1) := by
  have hcomp : ∀ i, P.real {ω | c i ω < T i ω} = 1 - P.real {ω | T i ω ≤ c i ω} := by
    intro i
    have hset : {ω | T i ω ≤ c i ω} = {ω | c i ω < T i ω}ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt]
    have hcompl := measureReal_compl (μ := P) (measurableSet_lt (hc_meas i) (hT_meas i))
    have huniv : P.real Set.univ = 1 := by simp [Measure.real]
    rw [hset, hcompl, huniv]
    ring
  have hle_zero : Tendsto (fun i ↦ P.real {ω | T i ω ≤ c i ω}) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨K, _, hK⟩ := hc (ε / 2) (half_pos hε)
    have hTK := (tendstoInProbAtTop_iff_measureReal_le hT_meas).mp hT K
    have hTK_ev : ∀ᶠ i in l, P.real {ω | T i ω ≤ K} < ε / 2 :=
      hTK.eventually (gt_mem_nhds (half_pos hε))
    filter_upwards [hK, hTK_ev] with i hi_c hi_T
    have hsub : {ω | T i ω ≤ c i ω} ⊆ {ω | K < |c i ω|} ∪ {ω | T i ω ≤ K} := by
      intro ω hω
      change T i ω ≤ c i ω at hω
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_le] at hnot
      have hc_le : c i ω ≤ K := (le_abs_self _).trans hnot.1
      linarith [hω, hc_le, hnot.2]
    have hbound : P.real {ω | T i ω ≤ c i ω} ≤
        P.real {ω | K < |c i ω|} + P.real {ω | T i ω ≤ K} :=
      (measureReal_mono hsub).trans (measureReal_union_le _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    linarith
  simp_rw [hcomp]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hle_zero

end ConvergenceInProbability

end Papers.arxiv_2609_14506

end
