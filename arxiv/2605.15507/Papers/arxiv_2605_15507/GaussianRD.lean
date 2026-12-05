module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bumsu Park, Chanho Park, Youngmok Park,
   Namyoon Lee, "PrismQuant: Rate-Distortion-Optimal Vector Quantization for Gaussian-Mixture
   Sources", arXiv:2605.15507 (v1), https://arxiv.org/abs/2605.15507v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_15507.Defs
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import TauCeti.Probability.Distributions.Mixture.Basic

import PaperLib.InformationTheory.KullbackLeibler.CoordinateMutualInformation
import PaperLib.InformationTheory.RateDistortion.BasicExtra
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Vector Gaussian Rate–Distortion Bounds and Gaussian-Mixture Operational Converses

Vector Gaussian KLT converse, Markov-chain Gaussian-mixture operational converse (both
unaugmented and two-stage label-aware PrismQuant), and forward vector Gaussian test channel
(`arXiv:2605.15507v1`, Section 5 and Appendices B, C).

## Main declarations
- `Papers.arxiv_2605_15507.vectorGaussian_coupling_kkt_bound`
- `sum_weights_mutualInfo_le_mutualInfo_of_mixture`, `measure_pi_finiteMixtureMeasure`,
  `globalWaterfilling_kkt_le_of_isAchievableEuclideanRDRate`,
  `operationalEuclideanRD_mix_eq_top_of_nonpos`, `condERDFunction_of_nonpos`,
  `condERDFunction_le_operationalEuclideanRD_mix`,
  `globalWaterfilling_kkt_le_of_isAchievablePrismQuantRDRate`,
  `prismQuantOperationalRD_eq_top_of_nonpos`,
  `prismQuantOperationalRD_ge_condERDFunction`
- `vectorGaussianForwardCoupling`, `vectorGaussianForwardCoupling_def`,
  `instIsProbabilityMeasureVectorGaussianForwardCoupling`, `fst_vectorGaussianForwardCoupling`,
  `memLp_snd_vectorGaussianForwardCoupling`, `integral_sq_sub_vectorGaussianForwardCoupling`,
  `integral_sq_sub_vectorGaussianForwardCoupling_le`, `mutualInfo_vectorGaussianForwardCoupling`

## Source correspondence
`arXiv:2605.15507v1`, Sec. 5,
App. B, App. C. Formalization notes: None.
-/

public section
noncomputable section
namespace Papers.arxiv_2605_15507

open Convexity Filter InformationTheory MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace Topology

/-! ### 1. KLT Diagonalization and Vector Gaussian Operational RD Lower Bound -/

section VectorGaussianConverse

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma kltEigenvalues_pos {S : Matrix ι ι ℝ} (hS : S.PosDef) (i : ι) :
    0 < kltEigenvalues hS.isHermitian i := kltEigenvalues_def hS.isHermitian ▸ hS.eigenvalues_pos i

private lemma kltMatrix_transpose_mul_self {S : Matrix ι ι ℝ} (hS : S.IsHermitian) :
    (kltMatrix hS)ᵀ * kltMatrix hS = 1 := by
  simpa [kltMatrix_def, Matrix.star_eq_conjTranspose] using
    Unitary.coe_star_mul_self hS.eigenvectorUnitary

private lemma kltMatrix_mul_transpose_self {S : Matrix ι ι ℝ} (hS : S.IsHermitian) :
    kltMatrix hS * (kltMatrix hS)ᵀ = 1 := by
  simpa [kltMatrix_def, Matrix.star_eq_conjTranspose] using
    Unitary.coe_mul_star_self hS.eigenvectorUnitary

private lemma kltMatrix_transpose_mul_cov_mul {S : Matrix ι ι ℝ} (hS : S.IsHermitian) :
    (kltMatrix hS)ᵀ * S * kltMatrix hS = Matrix.diagonal (kltEigenvalues hS) := by
  simpa [kltMatrix_def, kltEigenvalues_def, Unitary.conjStarAlgAut_apply,
    Matrix.star_eq_conjTranspose] using hS.conjStarAlgAut_star_eigenvectorUnitary

private lemma kltMatrix_mul_diagonal_mul_transpose {S : Matrix ι ι ℝ} (hS : S.IsHermitian) :
    kltMatrix hS * Matrix.diagonal (kltEigenvalues hS) * (kltMatrix hS)ᵀ = S := by
  rw [← kltMatrix_transpose_mul_cov_mul hS]
  simp only [Matrix.mul_assoc, kltMatrix_mul_transpose_self hS, Matrix.mul_one]
  rw [← Matrix.mul_assoc, kltMatrix_mul_transpose_self hS, Matrix.one_mul]

private lemma norm_mul_toEuclideanLin_sq {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1)
    (v : EuclideanSpace ℝ ι) : ‖U.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, Matrix.conjTranspose_eq_transpose_of_trivial]
  simp [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hU]

private lemma norm_sub_kltEncode_sq_aux {S : Matrix ι ι ℝ} (hS : S.IsHermitian)
    (m x y : EuclideanSpace ℝ ι) :
    ‖kltEncode (kltMatrix hS) m x - kltEncode (kltMatrix hS) m y‖ ^ 2 = ‖x - y‖ ^ 2 := by
  simp only [kltEncode_apply, ← map_sub, sub_sub_sub_cancel_right]
  exact norm_mul_toEuclideanLin_sq (by simpa using kltMatrix_mul_transpose_self hS) (x - y)

private lemma multivariateGaussian_diagonal_eq_map_pi {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) :
    multivariateGaussian (0 : EuclideanSpace ℝ ι) (Matrix.diagonal d) =
      (Measure.pi fun i ↦ gaussianReal 0 (d i).toNNReal).map (WithLp.toLp 2) := by
  let L : Matrix ι ι ℝ := Matrix.diagonal fun i ↦ Real.sqrt (d i)
  have hcov : L * 1 * Lᵀ = Matrix.diagonal d := by
    ext i j; by_cases hij : i = j <;> simp [L, hij, Real.mul_self_sqrt (hd _)]
  have haff := map_affine_multivariateGaussian (0 : EuclideanSpace ℝ ι) Matrix.PosSemidef.one L 0
  simp only [map_zero, add_zero, hcov] at haff
  rw [← haff, multivariateGaussian_one_eq_map_pi 0, Measure.map_map (by fun_prop) (by fun_prop),
    show (fun x ↦ L.toEuclideanLin x) ∘ WithLp.toLp 2 = WithLp.toLp 2 ∘ fun x : ι → ℝ ↦
      fun i ↦ Real.sqrt (d i) * x i from by ext x i; simp [L, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, Matrix.mulVec_diagonal],
    ← Measure.map_map (by fun_prop) (by fun_prop),
    Measure.pi_map_pi fun _ ↦ (measurable_const_mul _).aemeasurable]
  refine congr_arg (Measure.map _) (congr_arg Measure.pi (funext fun i ↦ ?_))
  rw [gaussianReal_map_const_mul]
  exact congr_arg₂ gaussianReal (by simp) (Subtype.ext <| by simp [Real.sq_sqrt (hd i), hd i])

end

private lemma modeRate_eq_log_div_aux {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) :
    modeRate lam μ = Real.log (lam / modeDistortion lam μ) / (2 * Real.log 2) := by
  rw [modeRate_def, modeDistortion_def, Real.logb]; rcases le_total lam μ with hle | hle
  · have hnp := Real.log_nonpos (div_nonneg hlam.le hμ.le) ((div_le_one hμ).mpr hle)
    rw [min_eq_left hle, div_self hlam.ne', Real.log_one, zero_div,
      max_eq_left (div_nonpos_of_nonpos_of_nonneg hnp (Real.log_pos one_lt_two).le), mul_zero]
  · rw [min_eq_right hle, max_eq_right (div_nonneg (Real.log_nonneg ((one_le_div hμ).mpr hle))
      (Real.log_pos one_lt_two).le)]; ring

private lemma modeRate_add_sub_div_le_modeRate_aux {lam μ d : ℝ} (hlam : 0 < lam) (hμ : 0 < μ)
    (hd : 0 < d) :
    modeRate lam μ + (modeDistortion lam μ - d) / (2 * Real.log 2 * μ) ≤ modeRate lam d := by
  rw [modeDistortion_def]; set d₀ := min lam μ; set d₁ := min lam d
  have hd₀ := lt_min hlam hμ; have hd₁ := lt_min hlam hd
  have hsub_le : (d₀ - d) / μ ≤ (d₀ - d₁) / d₀ := by
    have hd1_le := min_le_right lam d; rcases le_total μ lam with hle | hle
    · rw [show d₀ = μ from min_eq_right hle]; exact div_le_div_of_nonneg_right (by linarith) hμ.le
    · have heq : d₀ = lam := min_eq_left hle
      exact (div_le_div_of_nonneg_right (by linarith) hμ.le).trans (div_le_div_of_nonneg_left
        (by rw [heq]; exact sub_nonneg.mpr (min_le_left lam d)) hd₀ (heq.symm ▸ hle))
  have hlog_le : (d₀ - d₁) / d₀ ≤ -Real.log (d₁ / d₀) := by
    have : d₁ / d₀ - 1 = -((d₀ - d₁) / d₀) := by rw [sub_div, div_self hd₀.ne']; ring
    linarith [Real.log_le_sub_one_of_pos (div_pos hd₁ hd₀)]
  have hrate_sub : modeRate lam d - modeRate lam μ = -Real.log (d₁ / d₀) / (2 * Real.log 2) := by
    rw [modeRate_eq_log_div_aux hlam hd, modeRate_eq_log_div_aux hlam hμ, modeDistortion_def,
      modeDistortion_def, ← sub_div, ← Real.log_div (div_pos hlam hd₁).ne'
      (div_pos hlam hd₀).ne', show (lam / d₁) / (lam / d₀) = (d₁ / d₀)⁻¹ by
        field_simp [hlam.ne', hd₀.ne', hd₁.ne'], Real.log_inv]
  have hdiv := div_le_div_of_nonneg_right (hsub_le.trans hlog_le)
    (by positivity : 0 ≤ 2 * Real.log 2)
  rw [div_div, mul_comm μ (2 * Real.log 2), ← hrate_sub] at hdiv; linarith

private lemma log_two_mul_modeRate_eq {lam d : ℝ} :
    Real.log 2 * modeRate lam d = 2⁻¹ * max 0 (Real.log (lam / d)) := by
  have hlog2 := Real.log_pos one_lt_two; rw [modeRate_def, Real.logb]
  rcases le_total (Real.log (lam / d)) 0 with hnp | hnn
  · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg hnp hlog2.le), max_eq_left hnp]; ring
  · rw [max_eq_right (div_nonneg hnn hlog2.le), max_eq_right hnn]; field_simp [hlog2.ne']

private lemma modeRate_nonneg_aux (lam d : ℝ) : 0 ≤ modeRate lam d := by
  rw [modeRate_def]; positivity

/-- **Vector Gaussian operational RD KKT lower bound**:
for any probability coupling `γ` on `EuclideanSpace ℝ ι × EuclideanSpace ℝ ι` with first marginal
`multivariateGaussian m S` (`S.PosDef`) and `MemLp Prod.snd 2 γ`, for any water level `μ_level > 0`
and `δ > 0`, the linearized KKT waterfilling lower bound holds on `mutualInfo γ`. -/
theorem vectorGaussian_coupling_kkt_bound {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {γ : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)} [IsProbabilityMeasure γ]
    (hfst : γ.fst = multivariateGaussian m S) (hsnd : MemLp Prod.snd 2 γ)
    {μ_level δ : ℝ} (hμ : 0 < μ_level) (hδ : 0 < δ) :
    let lam := kltEigenvalues hS.isHermitian
    ENNReal.ofReal ((Fintype.card ι : ℝ) * Real.log 2 *
      (componentWaterfillingRate lam μ_level + (componentWaterfillingDistortion lam μ_level -
        ((Fintype.card ι : ℝ)⁻¹ * ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ + δ)) /
        (2 * Real.log 2 * μ_level))) ≤ mutualInfo γ := by
  intro lam; let U := kltMatrix hS.isHermitian; let enc := kltEncode U m
  let X_enc : EuclideanSpace ℝ ι → (ι → ℝ) := fun x ↦ WithLp.ofLp (enc x)
  have hk : Measurable enc := by
    rw [show enc = fun x ↦ Uᵀ.toEuclideanLin (x - m) from funext (kltEncode_apply U m)]; fun_prop
  have hlam (i : ι) := kltEigenvalues_pos hS i
  have hof : Measurable (WithLp.ofLp : EuclideanSpace ℝ ι → ι → ℝ) := by fun_prop
  have hX : Measurable X_enc := hof.comp hk
  have hfst_enc :
      γ.map (fun z ↦ X_enc z.1) = Measure.pi fun i ↦ gaussianReal 0 (lam i).toNNReal := by
    have hmap2 : (multivariateGaussian m S).map enc =
        multivariateGaussian (0 : EuclideanSpace ℝ ι) (Matrix.diagonal lam) := by
      rw [show enc = fun x ↦ Uᵀ.toEuclideanLin x + (-Uᵀ.toEuclideanLin m) from by
          ext x i; simp [enc, kltEncode_apply, sub_eq_add_neg],
        map_affine_multivariateGaussian m hS.posSemidef Uᵀ (-Uᵀ.toEuclideanLin m),
        add_neg_cancel, Matrix.transpose_transpose, kltMatrix_transpose_mul_cov_mul hS.isHermitian]
    rw [show γ.map (fun z ↦ X_enc z.1) = (γ.map (fun z ↦ enc z.1)).map WithLp.ofLp from
        (Measure.map_map hof (hk.comp measurable_fst)).symm,
      show γ.map (fun z ↦ enc z.1) = (multivariateGaussian m S).map enc from by
        rw [← hfst, Measure.fst]; exact (Measure.map_map hk measurable_fst).symm,
      hmap2, multivariateGaussian_diagonal_eq_map_pi fun i ↦ (hlam i).le,
      Measure.map_map hof (by fun_prop),
      show (WithLp.ofLp ∘ WithLp.toLp 2 : (ι → ℝ) → ι → ℝ) = id from rfl, Measure.map_id]
  have heval (i : ι) : γ.map (fun z ↦ X_enc z.1 i) = gaussianReal 0 (lam i).toNNReal := by
    rw [show γ.map (fun z ↦ X_enc z.1 i) = (γ.map (fun z ↦ X_enc z.1)).map (Function.eval i) from
      (Measure.map_map (measurable_pi_apply i) (hX.comp measurable_fst)).symm, hfst_enc,
      (measurePreserving_eval (fun j ↦ gaussianReal 0 (lam j).toNNReal) i).map_eq]
  have hind : iIndepFun (fun i z ↦ X_enc z.1 i) γ :=
    (iIndepFun_iff_map_fun_eq_pi_map fun i ↦
      ((measurable_pi_apply i).comp (hX.comp measurable_fst)).aemeasurable).mpr <| by
      change γ.map (fun z ↦ X_enc z.1) = Measure.pi fun i ↦ γ.map (fun z ↦ X_enc z.1 i)
      simp_rw [hfst_enc, heval]
  have hdiff := (memLp_two_iff_integrable_sq_norm (by fun_prop : Measurable fun z :
      EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ z.1 - z.2).aestronglyMeasurable).mp <|
    ((IsGaussian.memLp_two_id (μ := multivariateGaussian m S)).comp_measurePreserving
      ⟨measurable_fst, by rw [← Measure.fst, hfst]⟩).sub hsnd
  have hci (i : ι) : Integrable (fun z ↦ (X_enc z.1 i - X_enc z.2 i) ^ 2) γ := by
    refine hdiff.mono' ((((measurable_pi_apply i).comp (hX.comp measurable_fst)).sub
      ((measurable_pi_apply i).comp (hX.comp measurable_snd))).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← norm_sub_kltEncode_sq_aux hS.isHermitian m z.1 z.2,
      EuclideanSpace.norm_sq_eq]
    simpa [X_enc, enc, Real.norm_eq_abs, sq_abs] using Finset.single_le_sum (f := fun j ↦
      ‖enc z.1 j - enc z.2 j‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  let d i := (∫ z, (X_enc z.1 i - X_enc z.2 i) ^ 2 ∂γ) + δ; have hl2 := Real.log_pos one_lt_two
  have hd (i : ι) : 0 < d i := add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ sq_nonneg _) hδ
  have hmi (i : ι) : ENNReal.ofReal (Real.log 2 * modeRate (lam i) (d i)) ≤
      mutualInfoRV (fun z ↦ X_enc z.1 i) (fun z ↦ X_enc z.2 i) γ := by
    have hp : Measurable fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        (X_enc z.1 i, X_enc z.2 i) := ((measurable_pi_apply i).comp
      (hX.comp measurable_fst)).prodMk ((measurable_pi_apply i).comp (hX.comp measurable_snd))
    have _ : IsProbabilityMeasure (γ.map fun z ↦ (X_enc z.1 i, X_enc z.2 i)) :=
      (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr inferInstance
    have hsc := ennreal_ofReal_half_log_div_le_mutualInfo_gaussianReal (Real.toNNReal_pos.mpr
      (hlam i)).ne' (by rw [Measure.fst, Measure.map_map measurable_fst hp]; exact heval i)
      ((integrable_map_measure (by fun_prop) hp.aemeasurable).mpr (hci i)) (hd i)
      (by rw [integral_map hp.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
          dsimp [d]; linarith)
    rw [Real.coe_toNNReal (lam i) (hlam i).le, ← log_two_mul_modeRate_eq] at hsc
    exact hsc.trans_eq (mutualInfoRV_def _ _ _).symm
  have hsum : ∑ i : ι, ∫ z, (X_enc z.1 i - X_enc z.2 i) ^ 2 ∂γ = ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ := by
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hci i]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_); dsimp only
    rw [← norm_sub_kltEncode_sq_aux hS.isHermitian m z.1 z.2, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [X_enc, enc, U, sq_abs]
  have hkkt : (Fintype.card ι : ℝ) * Real.log 2 * (componentWaterfillingRate lam μ_level +
      (componentWaterfillingDistortion lam μ_level - ((Fintype.card ι : ℝ)⁻¹ *
        ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ + δ)) / (2 * Real.log 2 * μ_level)) ≤
      ∑ i : ι, Real.log 2 * modeRate (lam i) (d i) := by
    have hm := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      modeRate_add_sub_div_le_modeRate_aux (hlam i) hμ (hd i)) hl2.le
    rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.mul_sum] at hm
    refine le_trans (le_of_eq ?_) hm; rw [componentWaterfillingRate_def,
      componentWaterfillingDistortion_def]
    simp only [d, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum]
    dsimp only [lam]
    field_simp [show (Fintype.card ι : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr Fintype.card_ne_zero]
  refine (ENNReal.ofReal_le_ofReal hkkt).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg hl2.le (modeRate_nonneg_aux _ _)]
  exact (Finset.sum_le_sum fun i _ ↦ hmi i).trans ((sum_mutualInfoRV_coord_coord_le_mutualInfo_pi
    (fun i ↦ ((measurable_pi_apply i).comp (hX.comp measurable_fst)).aemeasurable)
    (hX.comp measurable_snd).aemeasurable hind).trans <| by
      rw [mutualInfoRV_def]; exact mutualInfo_map_prodMap_le γ hX hX)

end VectorGaussianConverse

/-! ### 2. Single-Letter and Block-Level Markov-Chain Mixture Converse -/

section MixtureConverse

/-- **Single-letter mixture mutual-information convexity bound**:
if `γ : Measure (α × β)` has first marginal `finiteMixtureMeasure p P_c`, then disaggregating
`γ` along `κCh := γ.condKernel` gives `∑ c, π_c * I(P_c c ⊗ₘ κCh) ≤ I(γ)`. -/
theorem sum_weights_mutualInfo_le_mutualInfo_of_mixture {κ α β : Type*} [Fintype κ]
    [MeasurableSpace α] [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    (p : StdSimplex ℝ≥0 κ) (P_c : κ → Measure α) [∀ c, IsProbabilityMeasure (P_c c)]
    {γ : Measure (α × β)} [IsProbabilityMeasure γ]
    (hfst : γ.fst = finiteMixtureMeasure p P_c) :
    ∑ c : κ, (p.weights c : ℝ≥0∞) * mutualInfo ((P_c c) ⊗ₘ γ.condKernel) ≤ mutualInfo γ := by
  let κCh := γ.condKernel
  have hcomp (c : κ) : mutualInfo ((P_c c) ⊗ₘ κCh) ≤ ∫⁻ a, klDiv (κCh a) γ.snd ∂(P_c c) := by
    have hmi := mutualInfo_le_klDiv_fst_prod ((P_c c) ⊗ₘ κCh) γ.snd
    rw [Measure.fst_compProd, ← Measure.compProd_const] at hmi
    exact hmi.trans_eq TauCeti.klDiv_compProd_right
  calc ∑ c : κ, (p.weights c : ℝ≥0∞) * mutualInfo ((P_c c) ⊗ₘ κCh)
      ≤ ∑ c : κ, (p.weights c : ℝ≥0∞) * ∫⁻ a, klDiv (κCh a) γ.snd ∂(P_c c) :=
        Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hcomp c) zero_le
    _ = ∫⁻ a, klDiv (κCh a) γ.snd ∂γ.fst := by
        simp_rw [← smul_eq_mul, ← lintegral_smul_measure]
        rw [hfst, finiteMixtureMeasure_def, ← Measure.sum_fintype, lintegral_sum_measure,
          tsum_fintype]
    _ = klDiv (γ.fst ⊗ₘ κCh) (γ.fst ⊗ₘ Kernel.const α γ.snd) :=
        (TauCeti.klDiv_compProd_right (μ := γ.fst) (κ := κCh) (η := Kernel.const α γ.snd)).symm
    _ = mutualInfo γ := by
        rw [γ.disintegrate (ρCond := κCh), Measure.compProd_const, mutualInfo_def]

/-- Expansion of the i.i.d. product measure `(finiteMixtureMeasure p P_c)^⊗m` as a finite mixture
over component sequences `c_seq : Fin m → κ`. -/
theorem measure_pi_finiteMixtureMeasure {κ α : Type*} [Fintype κ] [MeasurableSpace α]
    (m : ℕ) (p : StdSimplex ℝ≥0 κ) (P_c : κ → Measure α) [∀ c, IsProbabilityMeasure (P_c c)] :
    Measure.pi (fun _ : Fin m ↦ finiteMixtureMeasure p P_c) = ∑ c_seq : Fin m → κ,
      (∏ t : Fin m, (p.weights (c_seq t) : ℝ≥0∞)) • Measure.pi (fun t ↦ P_c (c_seq t)) := by
  classical
  refine Measure.pi_eq fun s hs ↦ ?_
  have hlhs : (∑ c_seq : Fin m → κ, (∏ t : Fin m, (p.weights (c_seq t) : ℝ≥0∞)) •
      Measure.pi (fun t ↦ P_c (c_seq t))) (Set.univ.pi s) = ∑ c_seq : Fin m → κ,
        (∏ t : Fin m, (p.weights (c_seq t) : ℝ≥0∞)) * ∏ t : Fin m, P_c (c_seq t) (s t) := by
    rw [← Measure.sum_fintype, Measure.sum_apply _ (MeasurableSet.univ_pi hs), tsum_fintype]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_apply, smul_eq_mul, Measure.pi_pi]
  have hterm (t : Fin m) : finiteMixtureMeasure p P_c (s t) =
      ∑ c : κ, (p.weights c : ℝ≥0∞) * P_c c (s t) := by
    rw [finiteMixtureMeasure_def, ← Measure.sum_fintype, Measure.sum_apply _ (hs t), tsum_fintype]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_apply, smul_eq_mul]
  rw [hlhs]; simp_rw [hterm, Fintype.prod_sum, ← Finset.prod_mul_distrib]

private def piStdSimplex {κ : Type*} [Fintype κ] (p : StdSimplex ℝ≥0 κ) (m : ℕ) :
    StdSimplex ℝ≥0 (Fin m → κ) :=
  ⟨Finsupp.equivFunOnFinite.symm fun c_seq ↦ ∏ t : Fin m, p.weights (c_seq t), fun _ ↦ zero_le,
    by
      classical
      rw [Finsupp.sum_fintype _ _ (by simp)]
      simp [← Fintype.prod_sum, p.total_of_fintype]⟩

private lemma sum_pi_weights_eval_mul_real {κ : Type*} [Fintype κ] (p : StdSimplex ℝ≥0 κ)
    (m : ℕ) (t : Fin m) (g : κ → ℝ) :
    ∑ c_seq : Fin m → κ, (∏ s : Fin m, (p.weights (c_seq s) : ℝ)) * g (c_seq t) =
      ∑ c : κ, (p.weights c : ℝ) * g c := by
  classical
  let f : Fin m → κ → ℝ := fun s c ↦ if s = t then (p.weights c : ℝ) * g c else (p.weights c : ℝ)
  have hprod (c_seq : Fin m → κ) :
      ∏ s, f s (c_seq s) = (∏ s, (p.weights (c_seq s) : ℝ)) * g (c_seq t) := by
    have h2 : ∏ s ∈ Finset.univ.erase t, f s (c_seq s) =
        ∏ s ∈ Finset.univ.erase t, (p.weights (c_seq s) : ℝ) :=
      Finset.prod_congr rfl fun s hs ↦ by simp [f, (Finset.mem_erase.mp hs).1]
    rw [← Finset.mul_prod_erase Finset.univ (fun s ↦ f s (c_seq s)) (Finset.mem_univ t),
      ← Finset.mul_prod_erase Finset.univ (fun s ↦ (p.weights (c_seq s) : ℝ)) (Finset.mem_univ t),
      h2]
    simp [f]; ring
  simp_rw [← hprod, ← Fintype.prod_sum f]
  rw [Finset.prod_eq_single t (fun s _ hne ↦ by
    simp only [f, hne, ↓reduceIte]; exact_mod_cast p.total_of_fintype)
    (fun h ↦ absurd (Finset.mem_univ t) h)]; simp [f]

private lemma ofReal_componentModeRateSum_aux {ι : Type*} [Fintype ι] [Nonempty ι]
    (lam_c : ι → ℝ) {d : ι → ℝ} (hd : ∀ i, 0 < d i) :
    ENNReal.ofReal (componentModeRateSum lam_c d) =
      ∑ i : ι, (Fintype.card ι : ℝ≥0∞)⁻¹ * eModeRate (lam_c i) (d i) := by
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [componentModeRateSum_def]
  simp_rw [eModeRate_of_pos _ (hd _), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hn_pos,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hn_pos.le), ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
      mul_nonneg (inv_nonneg.mpr hn_pos.le) (modeRate_nonneg_aux _ _), ← Finset.mul_sum]

private lemma ofReal_jointModeRate_aux {κ ι : Type*} [Fintype κ] [Fintype ι] [Nonempty ι]
    (p : StdSimplex ℝ≥0 κ) (lam d : κ → ι → ℝ) :
    ENNReal.ofReal (jointModeRate p lam d) =
      ∑ c : κ, (p.weights c : ℝ≥0∞) * ENNReal.ofReal (componentModeRateSum (lam c) (d c)) := by
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  simp_rw [componentModeRateSum_def, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  rw [← ENNReal.ofReal_sum_of_nonneg fun c _ ↦ mul_nonneg (NNReal.coe_nonneg _)
    (mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun i _ ↦ modeRate_nonneg_aux _ _))]
  congr 1; rw [jointModeRate_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Operational KKT converse for Gaussian-mixture sources**: if `R_op` is operationally
achievable on
`multivariateGaussianMixtureMeasure p μ R` at normalized MSE `D`, then for every global water
level `μ_level > 0`,
`globalWaterfillingRate p lam μ_level + (globalWaterfillingDistortion p lam μ_level - D) /
(2 * Real.log 2 * μ_level) ≤ R_op`. -/
theorem globalWaterfilling_kkt_le_of_isAchievableEuclideanRDRate {κ ι : Type*}
    [Fintype κ] [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι) {R : κ → Matrix ι ι ℝ}
    (hR : ∀ c, (R c).PosDef) {D R_op μ_level : ℝ} (hμ : 0 < μ_level)
    (hach : IsAchievableEuclideanRDRate (multivariateGaussianMixtureMeasure p μ R) D R_op) :
    let lam := fun c ↦ kltEigenvalues (hR c).isHermitian
    globalWaterfillingRate p lam μ_level +
        (globalWaterfillingDistortion p lam μ_level - D) / (2 * Real.log 2 * μ_level) ≤
      R_op := by
  classical
  intro lam; set Q_mix := multivariateGaussianMixtureMeasure p μ R; set n := Fintype.card ι
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  have hlog2 := Real.log_pos one_lt_two; let denom := 2 * Real.log 2 * μ_level
  have hdenom_pos : 0 < denom := by positivity
  have h2Q := memLp_id_multivariateGaussianMixtureMeasure p μ R (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  obtain ⟨_, M, C, hM_ge1, hrate, hdist⟩ := isAchievableEuclideanRDRate_iff.mp hach
  let kkt0 c := componentWaterfillingRate (lam c) μ_level +
    componentWaterfillingDistortion (lam c) μ_level / denom
  let gkkt0 := globalWaterfillingRate p lam μ_level +
    globalWaterfillingDistortion p lam μ_level / denom
  have happrox (ε : ℝ) (hε : 0 < ε) : gkkt0 - (D + ε) / denom ≤ R_op + ε := by
    obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp (hrate ε hε)
    obtain ⟨m₁, hm₁⟩ := eventually_atTop.mp (hdist (ε / 2) (by positivity))
    let m := max 1 (max m₀ m₁); have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (le_max_left 1 _)
    have hMm := hM_ge1 m (le_max_left 1 _)
    have hr_m : Real.logb 2 (M m) / ((m : ℝ) * (n : ℝ)) ≤ R_op + ε := by
      simpa [n, finrank_euclideanSpace] using hm₀ m ((le_max_left m₀ m₁).trans (le_max_right 1 _))
    let E := EuclideanSpace ℝ ι; let Pm : Measure (Fin m → E) := Measure.pi fun _ ↦ Q_mix
    let Y := (C m).decoder ∘ (C m).encoder; let γ := Pm.map fun x ↦ (x, Y x)
    have hpair_meas : Measurable fun x : Fin m → E ↦ (x, Y x) :=
      measurable_id.prodMk ((Measurable.of_discrete).comp (C m).measurable_encoder)
    have _ : IsProbabilityMeasure γ :=
      (Measure.isProbabilityMeasure_map_iff hpair_meas.aemeasurable).mpr inferInstance
    have hγ_mi_le : mutualInfo γ ≤ ENNReal.ofReal (Real.log (M m : ℝ)) := by
      have : Nonempty (Fin (M m)) := ⟨⟨0, hMm⟩⟩
      have hcomp := mutualInfoRV_comp_le (P := Pm) (X := id) (Y := (C m).encoder)
        measurable_id.aemeasurable (C m).measurable_encoder.aemeasurable
        measurable_id Measurable.of_discrete (f := id) (g := (C m).decoder)
      rw [Function.id_comp, mutualInfoRV_def, mutualInfoRV_def] at hcomp
      have _ : IsProbabilityMeasure (Pm.map fun x ↦ (x, (C m).encoder x)) :=
        (Measure.isProbabilityMeasure_map_iff
          (measurable_id.prodMk (C m).measurable_encoder).aemeasurable).mpr inferInstance
      exact hcomp.trans ((RateDistortion.mutualInfo_le_log_card
        (Pm.map fun x ↦ (x, (C m).encoder x))).trans_eq (by rw [Fintype.card_fin]))
    let p_pi := piStdSimplex p m
    let P_seq : (Fin m → κ) → Measure (Fin m → E) :=
      fun c_seq ↦ Measure.pi fun t ↦ multivariateGaussian (μ (c_seq t)) (R (c_seq t))
    have hγ_fst : γ.fst = finiteMixtureMeasure p_pi P_seq := by
      rw [Measure.fst, Measure.map_map measurable_fst hpair_meas,
        show Prod.fst ∘ (fun x : Fin m → E ↦ (x, Y x)) = id from rfl, Measure.map_id]
      dsimp [Pm, Q_mix]; rw [multivariateGaussianMixtureMeasure_def, ← finiteMixtureMeasure_def p _,
        measure_pi_finiteMixtureMeasure, finiteMixtureMeasure_def]
      exact Finset.sum_congr rfl fun _ _ ↦ by congr 1; simp [p_pi, piStdSimplex]
    let κCh := γ.condKernel; let γ_seq c := (P_seq c) ⊗ₘ κCh
    have hmix_mi := sum_weights_mutualInfo_le_mutualInfo_of_mixture p_pi P_seq hγ_fst
    have hγ_decomp : γ = finiteMixtureMeasure p_pi γ_seq := Measure.ext fun A hA ↦ by
      have hleft : γ A = ∫⁻ x, κCh x (Prod.mk x ⁻¹' A) ∂(finiteMixtureMeasure p_pi P_seq) := by
        nth_rw 1 [← γ.disintegrate (ρCond := κCh)]; rw [Measure.compProd_apply hA, hγ_fst]
      rw [hleft, finiteMixtureMeasure_def, ← Measure.sum_fintype, lintegral_sum_measure,
        tsum_fintype, eq_comm, finiteMixtureMeasure_def, ← Measure.sum_fintype,
        Measure.sum_apply _ hA, tsum_fintype]
      exact Finset.sum_congr rfl fun c _ ↦ by
        rw [smul_apply, smul_eq_mul, lintegral_smul_measure, smul_eq_mul, Measure.compProd_apply hA]
    have hm_sq (t : Fin m) : Measurable fun z : (Fin m → E) × (Fin m → E) ↦ ‖z.1 t - z.2 t‖ ^ 2 :=
      (((measurable_pi_apply t).comp measurable_fst).sub
        ((measurable_pi_apply t).comp measurable_snd)).norm.pow_const 2
    have hcoord_mse_int (t : Fin m) :
        Integrable (fun z : (Fin m → E) × (Fin m → E) ↦ ‖z.1 t - z.2 t‖ ^ 2) γ :=
      (integrable_map_measure (hm_sq t).aestronglyMeasurable hpair_meas.aemeasurable).mpr
        (integrable_euclideanBlockMSE_coord h2Q (C m) t)
    have hmse_sum_eq : ∑ t : Fin m, ∫ z, ‖z.1 t - z.2 t‖ ^ 2 ∂γ =
        (m : ℝ) * (n : ℝ) * euclideanBlockMSE Q_mix (C m) := by
      have hint (t : Fin m) : ∫ z, ‖z.1 t - z.2 t‖ ^ 2 ∂γ = ∫ x, ‖x t - Y x t‖ ^ 2 ∂Pm :=
        integral_map hpair_meas.aemeasurable (hm_sq t).aestronglyMeasurable
      rw [euclideanBlockMSE_eq_sum h2Q (C m), finrank_euclideanSpace]; simp_rw [hint, Y, Pm]
      rw [← mul_assoc, mul_inv_cancel₀ (mul_pos hm_pos hn_pos).ne', one_mul]; rfl
    let mse_seq (c_seq : Fin m → κ) (t : Fin m) : ℝ :=
      (n : ℝ)⁻¹ * ∫ z, ‖z.1 t - z.2 t‖ ^ 2 ∂(γ_seq c_seq) + ε / 2
    have hseq_kkt (c_seq : Fin m → κ) (hc_pos : 0 < p_pi.weights c_seq) :
        (n : ℝ) * Real.log 2 * ∑ t : Fin m, (kkt0 (c_seq t) - mse_seq c_seq t / denom) ≤
          (mutualInfo (γ_seq c_seq)).toReal := by
      have hw_ne : (p_pi.weights c_seq : ℝ≥0∞) ≠ 0 := by
        simpa [ENNReal.coe_eq_zero] using hc_pos.ne'
      have hseq_mi_fin : mutualInfo (γ_seq c_seq) ≠ ∞ := fun htop ↦ by
        have hlt := lt_of_le_of_lt ((Finset.single_le_sum (f := fun c ↦
          (p_pi.weights c : ℝ≥0∞) * mutualInfo (γ_seq c)) (fun _ _ ↦ zero_le)
          (Finset.mem_univ c_seq)).trans (hmix_mi.trans hγ_mi_le)) ENNReal.ofReal_lt_top
        simp [htop, hw_ne] at hlt
      have hmf : (γ_seq c_seq).fst = P_seq c_seq := Measure.fst_compProd _ _
      have hind_seq : iIndepFun (fun t z ↦ z.1 t) (γ_seq c_seq) :=
        (iIndepFun_iff_map_fun_eq_pi_map fun t ↦
          ((measurable_pi_apply t).comp measurable_fst).aemeasurable).mpr <| by
          change (γ_seq c_seq).fst = Measure.pi fun t ↦ (γ_seq c_seq).map (fun z ↦ z.1 t)
          rw [hmf]; refine congr_arg Measure.pi (funext fun t ↦ ?_)
          rw [show (fun z : (Fin m → E) × (Fin m → E) ↦ z.1 t) = Function.eval t ∘ Prod.fst
            from rfl, ← Measure.map_map (measurable_pi_apply t) measurable_fst, ← Measure.fst,
            hmf, (measurePreserving_eval _ t).map_eq]
      have hsuper_seq : ∑ t : Fin m,
          mutualInfoRV (fun z ↦ z.1 t) (fun z ↦ z.2 t) (γ_seq c_seq) ≤
          mutualInfo (γ_seq c_seq) := by
        simpa [mutualInfoRV_def, show (fun z : (Fin m → E) × (Fin m → E) ↦ (fun t ↦ z.1 t, z.2))
          = id from by ext z <;> rfl] using sum_mutualInfoRV_coord_coord_le_mutualInfo_pi
            (fun t ↦ ((measurable_pi_apply t).comp measurable_fst).aemeasurable)
            measurable_snd.aemeasurable hind_seq
      have hle_γ : (p_pi.weights c_seq : ℝ≥0∞) • γ_seq c_seq ≤ γ := Measure.le_iff.mpr fun A hA ↦ by
        rw [hγ_decomp, finiteMixtureMeasure_def, ← Measure.sum_fintype, Measure.sum_apply _ hA,
          tsum_fintype]
        exact (Finset.single_le_sum (f := fun c ↦ ((p_pi.weights c : ℝ≥0∞) • γ_seq c) A)
          (fun _ _ ↦ zero_le) (Finset.mem_univ c_seq)).trans_eq' (by rw [smul_apply])
      have hmi_t_le (t : Fin m) :
          mutualInfoRV (fun z ↦ z.1 t) (fun z ↦ z.2 t) (γ_seq c_seq) ≤ mutualInfo (γ_seq c_seq) :=
        (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ t)).trans hsuper_seq
      have hcoord_kkt (t : Fin m) : (n : ℝ) * Real.log 2 *
          (kkt0 (c_seq t) - mse_seq c_seq t / denom) ≤
          (mutualInfoRV (fun z ↦ z.1 t) (fun z ↦ z.2 t) (γ_seq c_seq)).toReal := by
        let γ_t := (γ_seq c_seq).map fun z ↦ (z.1 t, z.2 t)
        have ht_meas : Measurable fun z : (Fin m → E) × (Fin m → E) ↦ (z.1 t, z.2 t) :=
          ((measurable_pi_apply t).comp measurable_fst).prodMk
            ((measurable_pi_apply t).comp measurable_snd)
        have _ : IsProbabilityMeasure γ_t :=
          (Measure.isProbabilityMeasure_map_iff ht_meas.aemeasurable).mpr inferInstance
        have hγt_fst : γ_t.fst = multivariateGaussian (μ (c_seq t)) (R (c_seq t)) := by
          rw [Measure.fst, Measure.map_map measurable_fst ht_meas]
          change (γ_seq c_seq).map (Function.eval t ∘ Prod.fst) = _
          rw [← Measure.map_map (measurable_pi_apply t) measurable_fst, ← Measure.fst, hmf,
            (measurePreserving_eval _ t).map_eq]
        have hγt_snd : MemLp Prod.snd 2 γ_t := by
          let B := Finset.sup' Finset.univ ⟨⟨0, hMm⟩, Finset.mem_univ _⟩
            fun k : Fin (M m) ↦ ‖(C m).decoder k t‖
          have hnull : γ {z | ‖z.2 t‖ ≤ B}ᶜ = 0 := by
            change (Pm.map fun x ↦ (x, Y x)) {z | ‖z.2 t‖ ≤ B}ᶜ = 0
            rw [Measure.map_apply hpair_meas (measurableSet_le (Measurable.norm (by fun_prop :
              Measurable fun z : (Fin m → E) × (Fin m → E) ↦ z.2 t)) measurable_const).compl,
              show (fun x ↦ (x, Y x)) ⁻¹' {z | ‖z.2 t‖ ≤ B}ᶜ = ∅ from by
                ext x; simpa [Y] using Finset.le_sup' (fun k ↦ ‖(C m).decoder k t‖)
                  (Finset.mem_univ ((C m).encoder x)), measure_empty]
          have hle_s := hle_γ {z | ‖z.2 t‖ ≤ B}ᶜ
          rw [smul_apply, smul_eq_mul, hnull, nonpos_iff_eq_zero, mul_eq_zero] at hle_s
          exact (memLp_map_measure_iff measurable_snd.aestronglyMeasurable
            ht_meas.aemeasurable).mpr (MemLp.of_bound ((measurable_pi_apply t).comp
              measurable_snd).aestronglyMeasurable B (ae_iff.mpr (hle_s.resolve_left hw_ne)))
        have hint_mse : ∫ w : E × E, ‖w.1 - w.2‖ ^ 2 ∂γ_t =
            ∫ z, ‖z.1 t - z.2 t‖ ^ 2 ∂(γ_seq c_seq) := integral_map ht_meas.aemeasurable
          (((measurable_fst.sub measurable_snd).norm).pow_const 2).aestronglyMeasurable
        have hkkt_t := vectorGaussian_coupling_kkt_bound (μ (c_seq t)) (hR (c_seq t)) hγt_fst
          hγt_snd hμ (by positivity : 0 < ε / 2)
        dsimp only at hkkt_t; rw [hint_mse] at hkkt_t
        change ENNReal.ofReal ((n : ℝ) * Real.log 2 * (componentWaterfillingRate (lam (c_seq t))
          μ_level + (componentWaterfillingDistortion (lam (c_seq t)) μ_level - mse_seq c_seq t) /
          denom)) ≤ mutualInfo γ_t at hkkt_t
        rw [show componentWaterfillingRate (lam (c_seq t)) μ_level +
          (componentWaterfillingDistortion (lam (c_seq t)) μ_level - mse_seq c_seq t) / denom =
          kkt0 (c_seq t) - mse_seq c_seq t / denom from by dsimp [kkt0, denom]; ring] at hkkt_t
        have hmi_t_eq : mutualInfo γ_t = mutualInfoRV (fun z : (Fin m → E) × (Fin m → E) ↦ z.1 t)
            (fun z ↦ z.2 t) (γ_seq c_seq) := (mutualInfoRV_def _ _ _).symm
        have hmi_t_fin := ne_top_of_le_ne_top hseq_mi_fin (hmi_t_eq ▸ hmi_t_le t)
        exact ((ENNReal.ofReal_le_iff_le_toReal hmi_t_fin).mp hkkt_t).trans_eq
          (congrArg ENNReal.toReal hmi_t_eq)
      rw [Finset.mul_sum]; refine (Finset.sum_le_sum fun t _ ↦ hcoord_kkt t).trans ?_
      rw [← ENNReal.toReal_sum fun t _ ↦ ne_top_of_le_ne_top hseq_mi_fin (hmi_t_le t)]
      exact ENNReal.toReal_mono hseq_mi_fin hsuper_seq
    have hsum_real_le : ∑ c_seq : Fin m → κ, (p_pi.weights c_seq : ℝ) *
        ((n : ℝ) * Real.log 2 * ∑ t : Fin m, (kkt0 (c_seq t) - mse_seq c_seq t / denom)) ≤
        Real.log (M m : ℝ) := by
      have hfin_seq (c_seq : Fin m → κ) :
          (p_pi.weights c_seq : ℝ≥0∞) * mutualInfo (γ_seq c_seq) ≠ ∞ :=
        ne_top_of_le_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hγ_mi_le)
          ((Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ c_seq)).trans hmix_mi)
      have hsum_eq : ∑ c_seq : Fin m → κ, (p_pi.weights c_seq : ℝ) *
            (mutualInfo (γ_seq c_seq)).toReal =
          (∑ c_seq : Fin m → κ, (p_pi.weights c_seq : ℝ≥0∞) * mutualInfo (γ_seq c_seq)).toReal := by
        rw [ENNReal.toReal_sum fun c _ ↦ hfin_seq c]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
      refine (Finset.sum_le_sum fun c_seq _ ↦ ?_).trans (hsum_eq ▸ ENNReal.toReal_le_of_le_ofReal
        (Real.log_nonneg (by exact_mod_cast hMm)) (hmix_mi.trans hγ_mi_le))
      rcases eq_or_lt_of_le (p_pi.weights c_seq).coe_nonneg with h0 | hpos
      · simp [← h0]
      · exact mul_le_mul_of_nonneg_left (hseq_kkt c_seq (NNReal.coe_pos.mp hpos))
          (NNReal.coe_nonneg _)
    have hmse_mix (t : Fin m) : ∑ c_seq : Fin m → κ, (p_pi.weights c_seq : ℝ) *
        ∫ z, ‖z.1 t - z.2 t‖ ^ 2 ∂(γ_seq c_seq) = ∫ z, ‖z.1 t - z.2 t‖ ^ 2 ∂γ := by
      have h := integral_finiteMixtureMeasure (hγ_decomp ▸ hcoord_mse_int t)
      rw [← hγ_decomp] at h; exact h.symm
    have hmix_sum (g : κ → ℝ) (t : Fin m) : ∑ c_seq : Fin m → κ,
        (p_pi.weights c_seq : ℝ) * g (c_seq t) = ∑ c : κ, (p.weights c : ℝ) * g c := by
      have hw c_seq : (p_pi.weights c_seq : ℝ) = ∏ s : Fin m, (p.weights (c_seq s) : ℝ) := by
        change ((∏ s : Fin m, p.weights (c_seq s) : ℝ≥0) : ℝ) = _; push_cast; rfl
      simp_rw [hw]; exact sum_pi_weights_eval_mul_real p m t g
    have hsum_eval : ∑ c_seq : Fin m → κ, (p_pi.weights c_seq : ℝ) *
        ∑ t : Fin m, (kkt0 (c_seq t) - mse_seq c_seq t / denom) =
        (m : ℝ) * (gkkt0 - (euclideanBlockMSE Q_mix (C m) + ε / 2) / denom) := by
      have hswap (F : Fin m → (Fin m → κ) → ℝ) : ∑ c_seq, (p_pi.weights c_seq : ℝ) * ∑ t,
          F t c_seq = ∑ t, ∑ c_seq, (p_pi.weights c_seq : ℝ) * F t c_seq := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      have hs1 : ∑ c_seq : Fin m → κ, (p_pi.weights c_seq : ℝ) * ∑ t : Fin m, kkt0 (c_seq t) =
          (m : ℝ) * gkkt0 := by
        rw [hswap (fun t c_seq ↦ kkt0 (c_seq t))]; simp_rw [hmix_sum kkt0, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; congr 1
        dsimp only [gkkt0, kkt0]
        rw [globalWaterfillingRate_def, globalWaterfillingDistortion_def, Finset.mul_sum,
          Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun c _ ↦ by
          rw [componentWaterfillingRate_def, componentWaterfillingDistortion_def]; ring
      have hs2 : ∑ c_seq : Fin m → κ, (p_pi.weights c_seq : ℝ) * ∑ t : Fin m, mse_seq c_seq t =
          (m : ℝ) * (euclideanBlockMSE Q_mix (C m) + ε / 2) := by
        rw [hswap (fun t c_seq ↦ mse_seq c_seq t)]
        have hterm (t : Fin m) : ∑ c_seq : Fin m → κ, (p_pi.weights c_seq : ℝ) * mse_seq c_seq t =
            (n : ℝ)⁻¹ * ∫ z, ‖z.1 t - z.2 t‖ ^ 2 ∂γ + ε / 2 := by
          simp_rw [mse_seq, mul_add, Finset.sum_add_distrib,
            mul_left_comm (p_pi.weights _ : ℝ) (n : ℝ)⁻¹, ← Finset.mul_sum, hmse_mix t,
            ← Finset.sum_mul, p_pi.sum_coe_weights, one_mul]
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hmse_sum_eq, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hm_pos.ne', hn_pos.ne']
      simp_rw [Finset.sum_sub_distrib, ← Finset.sum_div, mul_sub, Finset.sum_sub_distrib,
        ← mul_div_assoc, ← Finset.sum_div, hs1, hs2]
    have hdiv_le : gkkt0 - (euclideanBlockMSE Q_mix (C m) + ε / 2) / denom ≤
        Real.logb 2 (M m) / ((m : ℝ) * (n : ℝ)) := by
      refine le_of_mul_le_mul_left ?_ (by positivity : 0 < (m : ℝ) * n * Real.log 2)
      calc (m : ℝ) * (n : ℝ) * Real.log 2 *
            (gkkt0 - (euclideanBlockMSE Q_mix (C m) + ε / 2) / denom)
          = ∑ c_seq : Fin m → κ, (p_pi.weights c_seq : ℝ) * ((n : ℝ) * Real.log 2 *
              ∑ t : Fin m, (kkt0 (c_seq t) - mse_seq c_seq t / denom)) := by
            simp_rw [mul_left_comm (p_pi.weights _ : ℝ) ((n : ℝ) * Real.log 2), ← Finset.mul_sum,
              hsum_eval]; ring
        _ ≤ Real.log (M m : ℝ) := hsum_real_le
        _ = (m : ℝ) * (n : ℝ) * Real.log 2 * (Real.logb 2 (M m) / ((m : ℝ) * (n : ℝ))) := by
            rw [Real.logb]; field_simp [hm_pos.ne', hn_pos.ne', hlog2.ne']
    have hd_m := hm₁ m ((le_max_right m₀ m₁).trans (le_max_right 1 _))
    exact (sub_le_sub_left (div_le_div_of_nonneg_right (by linarith) hdenom_pos.le) _).trans
      (hdiv_le.trans hr_m)
  by_contra hnot; push Not at hnot
  have hgoal_eq : globalWaterfillingRate p lam μ_level +
      (globalWaterfillingDistortion p lam μ_level - D) / denom = gkkt0 - D / denom := by
    dsimp [gkkt0]; ring
  set gap := (gkkt0 - D / denom) - R_op; let ε := gap / (2 * (1 + denom⁻¹))
  have hgap : 0 < gap := sub_pos.mpr (hgoal_eq ▸ hnot); have h := happrox ε (by positivity)
  have hsub : (D + ε) / denom = D / denom + ε * denom⁻¹ := by rw [add_div, div_eq_mul_inv ε denom]
  have hhalf : ε * (1 + denom⁻¹) = gap / 2 := by
    dsimp [ε]; field_simp [show 1 + denom⁻¹ ≠ 0 by positivity]
  linarith

/-- **Zero-distortion operational rate–distortion singularity**:
for any Gaussian-mixture source with positive-definite component covariances, `D ≤ 0` cannot be
achieved at any finite operational rate, so `operationalEuclideanRD Q_mix D = ⊤`. -/
theorem operationalEuclideanRD_mix_eq_top_of_nonpos {κ ι : Type*}
    [Fintype κ] [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι) {R : κ → Matrix ι ι ℝ}
    (hR : ∀ c, (R c).PosDef) {D : ℝ} (hD : D ≤ 0) :
    operationalEuclideanRD (multivariateGaussianMixtureMeasure p μ R) D = ⊤ := by
  rw [operationalEuclideanRD_def, sInf_eq_top]; rintro r ⟨R_op, hach, _⟩; exfalso
  obtain ⟨c₀, hc₀⟩ := p.support_weights_nonempty; obtain ⟨i₀⟩ := ‹Nonempty ι›
  set lam := fun c ↦ kltEigenvalues (hR c).isHermitian
  have hc₀_pos : 0 < (p.weights c₀ : ℝ) :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hc₀))
  have hlam_pos c i := kltEigenvalues_pos (hR c) i
  set n := Fintype.card ι; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  let C_pow := 2 * (n : ℝ) * (R_op + 1) / (p.weights c₀ : ℝ)
  let μ_level := min (lam c₀ i₀ / 2) (lam c₀ i₀ * (2 : ℝ) ^ (-C_pow))
  have hμ_pos : 0 < μ_level := lt_min (by linarith [hlam_pos c₀ i₀])
    (mul_pos (hlam_pos c₀ i₀) (Real.rpow_pos_of_pos (by norm_num) _))
  have hkkt := globalWaterfilling_kkt_le_of_isAchievableEuclideanRDRate p μ hR hμ_pos hach
  have hdist_nn : 0 ≤ globalWaterfillingDistortion p lam μ_level := by
    rw [globalWaterfillingDistortion_def]; simp_rw [modeDistortion_def]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun c _ ↦
      mul_nonneg (NNReal.coe_nonneg _) (Finset.sum_nonneg fun i _ ↦
        le_min (hlam_pos c i).le hμ_pos.le))
  have hrem_nn : 0 ≤ (globalWaterfillingDistortion p lam μ_level - D) /
      (2 * Real.log 2 * μ_level) := div_nonneg (by linarith) (by positivity)
  have hsingle : (n : ℝ)⁻¹ * ((p.weights c₀ : ℝ) * modeRate (lam c₀ i₀) μ_level) ≤
      globalWaterfillingRate p lam μ_level :=
    globalWaterfillingRate_def p lam μ_level ▸ mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun _ _ ↦ modeRate_nonneg_aux _ _) (Finset.mem_univ i₀))
      (NNReal.coe_nonneg _)).trans (Finset.single_le_sum (fun _ _ ↦ mul_nonneg (NNReal.coe_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ modeRate_nonneg_aux _ _)) (Finset.mem_univ c₀)))
      (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hratio_ge : (2 : ℝ) ^ C_pow ≤ lam c₀ i₀ / μ_level :=
    (show (2 : ℝ) ^ C_pow = lam c₀ i₀ / (lam c₀ i₀ * (2 : ℝ) ^ (-C_pow)) by
      rw [Real.rpow_neg (by norm_num), div_mul_eq_div_div, div_self (hlam_pos c₀ i₀).ne',
        one_div, inv_inv]).trans_le
      (div_le_div_of_nonneg_left (hlam_pos c₀ i₀).le hμ_pos (min_le_right _ _))
  have hlogb_ge : C_pow ≤ Real.logb 2 (lam c₀ i₀ / μ_level) := by
    rw [Real.logb, le_div_iff₀ (Real.log_pos one_lt_two)]
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hratio_ge
    rwa [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
  have hlower : R_op + 1 ≤ (n : ℝ)⁻¹ * ((p.weights c₀ : ℝ) * modeRate (lam c₀ i₀) μ_level) := by
    rw [show R_op + 1 = (n : ℝ)⁻¹ * ((p.weights c₀ : ℝ) * (2⁻¹ * C_pow)) by
      dsimp [C_pow]; field_simp [hn_pos.ne', hc₀_pos.ne']]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (modeRate_def _ _ ▸
      mul_le_mul_of_nonneg_left (hlogb_ge.trans (le_max_right _ _)) (by norm_num)) hc₀_pos.le)
      (inv_nonneg.mpr (Nat.cast_nonneg _))
  change globalWaterfillingRate p lam μ_level + _ ≤ R_op at hkkt; linarith

private lemma exists_waterLevel_for_condRD {κ ι : Type*} [Fintype κ] [Fintype ι] [Nonempty ι]
    (p : StdSimplex ℝ≥0 κ) {lam : κ → ι → ℝ} (hlam : ∀ c i, 0 < lam c i)
    {D : ℝ} (hD : 0 < D) :
    ∃ d : κ → ι → ℝ, (∀ c i, 0 < d c i) ∧ jointModeDistortion p d ≤ D ∧
      ((∃ μ_w > 0, globalWaterfillingDistortion p lam μ_w = D ∧
          jointModeRate p lam d = globalWaterfillingRate p lam μ_w) ∨
        jointModeRate p lam d = 0) := by
  obtain ⟨c₀, _⟩ := p.support_weights_nonempty; obtain ⟨i₀⟩ := ‹Nonempty ι›
  have : Nonempty (κ × ι) := ⟨(c₀, i₀)⟩
  let μ_max := Finset.univ.sup' Finset.univ_nonempty (fun q : κ × ι ↦ lam q.1 q.2)
  have hμ_max_pos : 0 < μ_max :=
    (hlam c₀ i₀).trans_le (Finset.le_sup' (fun q : κ × ι ↦ lam q.1 q.2) (Finset.mem_univ (c₀, i₀)))
  rcases le_or_gt D (globalWaterfillingDistortion p lam μ_max) with hD_le | hD_gt
  · have hD0 : globalWaterfillingDistortion p lam 0 = 0 := by
      rw [globalWaterfillingDistortion_def, mul_eq_zero]; right; simp_rw [modeDistortion_def]
      exact Finset.sum_eq_zero fun c _ ↦ mul_eq_zero_of_right _
        (Finset.sum_eq_zero fun i _ ↦ min_eq_right (hlam c i).le)
    have hcont : Continuous (globalWaterfillingDistortion p lam) := by
      rw [show globalWaterfillingDistortion p lam = fun μ ↦
          (Fintype.card ι : ℝ)⁻¹ * ∑ c : κ, (p.weights c : ℝ) * ∑ i : ι, min (lam c i) μ from
        funext fun μ ↦ by rw [globalWaterfillingDistortion_def]; simp_rw [modeDistortion_def]]
      fun_prop
    obtain ⟨μ_w, hμ_mem, hμ_eq⟩ := intermediate_value_Icc hμ_max_pos.le hcont.continuousOn
      (by rw [hD0]; exact ⟨hD.le, hD_le⟩)
    have hμ_pos : 0 < μ_w := lt_of_le_of_ne hμ_mem.1 (by rintro rfl; linarith)
    let d : κ → ι → ℝ := fun c i ↦ modeDistortion (lam c i) μ_w
    have hd_rate : jointModeRate p lam d = globalWaterfillingRate p lam μ_w := by
      rw [jointModeRate_def, globalWaterfillingRate_def]; congr 1
      refine Finset.sum_congr rfl fun c _ ↦ congr_arg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
      dsimp [d]; rw [modeDistortion_def, modeRate_def, modeRate_def]
      rcases le_total (lam c i) μ_w with hle | hle
      · rw [min_eq_left hle, div_self (hlam c i).ne', Real.logb_one, max_self,
          max_eq_left (Real.logb_nonpos one_lt_two (div_nonneg (hlam c i).le hμ_pos.le)
            ((div_le_one hμ_pos).mpr hle))]
      · rw [min_eq_right hle]
    exact ⟨d, fun c i ↦ by dsimp [d]; rw [modeDistortion_def]; exact lt_min (hlam c i) hμ_pos,
      (by rw [← hμ_eq, globalWaterfillingDistortion_def, jointModeDistortion_def] :
        jointModeDistortion p d = D).le, Or.inl ⟨μ_w, hμ_pos, hμ_eq, hd_rate⟩⟩
  · have hDmax_eq : globalWaterfillingDistortion p lam μ_max = jointModeDistortion p lam := by
      rw [globalWaterfillingDistortion_def, jointModeDistortion_def]; simp_rw [modeDistortion_def]
      congr 1; exact Finset.sum_congr rfl fun c _ ↦ congr_arg _ (Finset.sum_congr rfl fun i _ ↦
        min_eq_left (Finset.le_sup' (fun q : κ × ι ↦ lam q.1 q.2) (Finset.mem_univ (c, i))))
    have hrate0 : jointModeRate p lam lam = 0 := by
      rw [jointModeRate_def, mul_eq_zero]; right
      exact Finset.sum_eq_zero fun c _ ↦ mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ by
        rw [modeRate_def, div_self (hlam c i).ne', Real.logb_one, max_self, mul_zero])
    exact ⟨lam, hlam, hDmax_eq ▸ hD_gt.le, Or.inr hrate0⟩

private lemma condERDFunction_le_of_jointModeDistortion_le {κ ι : Type*}
    [Fintype κ] [Fintype ι] [Nonempty ι] (p : StdSimplex ℝ≥0 κ) (lam : κ → ι → ℝ) {D : ℝ}
    {d : κ → ι → ℝ} (hd_pos : ∀ c i, 0 < d c i) (hd_dist : jointModeDistortion p d ≤ D) :
    condERDFunction p lam D ≤ ENNReal.ofReal (jointModeRate p lam d) := by
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  let D_c (c : κ) := componentModeDistortionSum (d c)
  have hD_c_nn (c : κ) : 0 ≤ D_c c := by
    dsimp [D_c]; rw [componentModeDistortionSum_def]
    exact mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun i _ ↦ (hd_pos c i).le)
  have hD_c_sum : ∑ c : κ, (p.weights c : ℝ) * D_c c ≤ D := by
    refine le_trans (le_of_eq ?_) hd_dist
    rw [jointModeDistortion_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ ↦ by dsimp [D_c]; rw [componentModeDistortionSum_def]; ring
  have hcomp_le (c : κ) : componentERDFunction (lam c) (D_c c) ≤
      ENNReal.ofReal (componentModeRateSum (lam c) (d c)) := by
    rw [componentERDFunction_def, ofReal_componentModeRateSum_aux (lam c) (hd_pos c)]
    exact sInf_le (Set.mem_image_of_mem _ ⟨fun i ↦ (hd_pos c i).le, le_rfl⟩)
  rw [condERDFunction_def]
  refine le_trans (sInf_le (Set.mem_image_of_mem _ ⟨hD_c_nn, hD_c_sum⟩)) ?_
  rw [ofReal_jointModeRate_aux p lam d]
  exact Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hcomp_le c) zero_le

private lemma componentERDFunction_of_nonpos_aux {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam_c : ι → ℝ} (hlam : ∀ i, 0 < lam_c i) {D_c : ℝ} (hD : D_c ≤ 0) :
    componentERDFunction lam_c D_c = ⊤ := by
  rw [componentERDFunction_def, sInf_eq_top]; rintro s ⟨d, ⟨hd_nn, hd_sum⟩, rfl⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hinv : (Fintype.card ι : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  have hdi₀ : d i₀ = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hd_nn i).mp (le_antisymm
    (nonpos_of_mul_nonpos_right (componentModeDistortionSum_def d ▸ hd_sum.trans hD)
      (inv_pos.mpr hn_pos)) (Finset.sum_nonneg fun i _ ↦ hd_nn i)) i₀ (Finset.mem_univ i₀)
  have hle := Finset.single_le_sum (f := fun i ↦
    (Fintype.card ι : ℝ≥0∞)⁻¹ * eModeRate (lam_c i) (d i)) (fun _ _ ↦ zero_le) (Finset.mem_univ i₀)
  rw [eModeRate_of_nonpos_of_pos hdi₀.le (hlam i₀), ENNReal.mul_top hinv] at hle
  exact top_le_iff.mp hle

/-- At any nonpositive distortion target `D ≤ 0` with positive eigenvalues, `condERDFunction`
equals `⊤`. -/
theorem condERDFunction_of_nonpos {κ ι : Type*} [Fintype κ] [Fintype ι] [Nonempty ι]
    (p : StdSimplex ℝ≥0 κ) {lam : κ → ι → ℝ} (hlam : ∀ c i, 0 < lam c i)
    {D : ℝ} (hD : D ≤ 0) :
    condERDFunction p lam D = ⊤ := by
  rw [condERDFunction_def, sInf_eq_top]; rintro r ⟨D_c, ⟨hD_c_nn, hD_c_sum⟩, rfl⟩
  obtain ⟨c₀, hc₀⟩ := p.support_weights_nonempty
  have hc₀_pos : 0 < (p.weights c₀ : ℝ) :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hc₀))
  have hc₀_enn : (p.weights c₀ : ℝ≥0∞) ≠ 0 := by simpa [ENNReal.coe_eq_zero] using hc₀_pos.ne'
  have hDc₀ : D_c c₀ = 0 := (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun c _ ↦
    mul_nonneg (NNReal.coe_nonneg _) (hD_c_nn c)).mp (le_antisymm (hD_c_sum.trans hD)
      (Finset.sum_nonneg fun c _ ↦ mul_nonneg (NNReal.coe_nonneg _) (hD_c_nn c))) c₀
      (Finset.mem_univ c₀))).resolve_left hc₀_pos.ne'
  have hle := Finset.single_le_sum (f := fun c ↦
    (p.weights c : ℝ≥0∞) * componentERDFunction (lam c) (D_c c))
    (fun _ _ ↦ zero_le) (Finset.mem_univ c₀)
  rw [componentERDFunction_of_nonpos_aux (hlam c₀) hDc₀.le, ENNReal.mul_top hc₀_enn] at hle
  exact top_le_iff.mp hle

/-- **Operational genie-aided conditional rate–distortion converse for Gaussian-mixture sources**:
$R_{\mathrm{cond}}(D) \le R^\star(D)$ for every distortion threshold `D : ℝ`. -/
theorem condERDFunction_le_operationalEuclideanRD_mix {κ ι : Type*}
    [Fintype κ] [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι) {R : κ → Matrix ι ι ℝ}
    (hR : ∀ c, (R c).PosDef) (D : ℝ) :
    condERDFunction p (fun c ↦ kltEigenvalues (hR c).isHermitian) D ≤
      operationalEuclideanRD (multivariateGaussianMixtureMeasure p μ R) D := by
  rcases le_or_gt D 0 with hD | hD
  · rw [operationalEuclideanRD_mix_eq_top_of_nonpos p μ hR hD]; exact le_top
  · refine le_operationalEuclideanRD fun R_op hach ↦ ?_
    set lam := fun c ↦ kltEigenvalues (hR c).isHermitian
    obtain ⟨d, hd_pos, hd_dist, hcase⟩ :=
      exists_waterLevel_for_condRD p (fun c i ↦ kltEigenvalues_pos (hR c) i) hD
    have hcond := condERDFunction_le_of_jointModeDistortion_le p lam hd_pos hd_dist
    rcases hcase with ⟨μ_w, hμ_w, hD_w, hR_w⟩ | hrate0
    · have hkkt := globalWaterfilling_kkt_le_of_isAchievableEuclideanRDRate p μ hR hμ_w hach
      change globalWaterfillingRate p lam μ_w +
          (globalWaterfillingDistortion p lam μ_w - D) / (2 * Real.log 2 * μ_w) ≤ R_op at hkkt
      rw [← hR_w, hD_w, sub_self, zero_div, add_zero] at hkkt
      exact hcond.trans (ENNReal.ofReal_le_ofReal hkkt)
    · rw [hrate0, ENNReal.ofReal_zero] at hcond; exact hcond.trans zero_le

private lemma dirac_prod_eq_map_prodMk_aux {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (c : α) (ν : Measure β) [SFinite ν] : (Measure.dirac c).prod ν = ν.map (Prod.mk c) :=
  Measure.ext fun _ hs ↦ by
    rw [Measure.prod_apply hs, lintegral_dirac' _ (measurable_measure_prodMk_left hs),
      Measure.map_apply measurable_prodMk_left hs]

private lemma measurable_embed_aux {κ E : Type*} [MeasurableSpace κ] [MeasurableSpace E]
    {m : ℕ} (c_seq : Fin m → κ) :
    Measurable (fun (x : Fin m → E) (t : Fin m) ↦ (c_seq t, x t)) := by
  fun_prop

private lemma measure_pi_augmentedSourceMeasure_eq {κ ι : Type*}
    [Fintype κ] [MeasurableSpace κ] [Fintype ι] [DecidableEq ι]
    (m : ℕ) (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι) (R : κ → Matrix ι ι ℝ) :
    Measure.pi (fun _ : Fin m ↦ augmentedSourceMeasure p μ R) =
      finiteMixtureMeasure (piStdSimplex p m) fun c_seq : Fin m → κ ↦
        (Measure.pi fun t ↦ multivariateGaussian (μ (c_seq t)) (R (c_seq t))).map
          (fun x t ↦ (c_seq t, x t)) := by
  let E := EuclideanSpace ℝ ι
  let P_aug : κ → Measure (κ × E) :=
    fun c ↦ (Measure.dirac c).prod (multivariateGaussian (μ c) (R c))
  have haug : augmentedSourceMeasure p μ R = finiteMixtureMeasure p P_aug := by
    rw [augmentedSourceMeasure_def, finiteMixtureMeasure_def]
  rw [haug, measure_pi_finiteMixtureMeasure, finiteMixtureMeasure_def]
  refine Finset.sum_congr rfl fun c_seq _ ↦ ?_
  congr 1
  · simp [piStdSimplex]
  · have hpi : Measure.pi (fun t ↦ P_aug (c_seq t)) =
        Measure.pi (fun t ↦ (multivariateGaussian (μ (c_seq t)) (R (c_seq t))).map
          (Prod.mk (c_seq t))) :=
      congr_arg Measure.pi (funext fun t ↦ dirac_prod_eq_map_prodMk_aux (c_seq t) _)
    have _ : ∀ t : Fin m, IsProbabilityMeasure
        ((multivariateGaussian (μ (c_seq t)) (R (c_seq t))).map (Prod.mk (c_seq t))) :=
      fun t ↦ (Measure.isProbabilityMeasure_map_iff
        (measurable_prodMk_left (α := κ) (β := E)).aemeasurable).mpr inferInstance
    rw [hpi, ← Measure.pi_map_pi fun _ ↦ measurable_prodMk_left.aemeasurable]

private lemma integrable_finsetSum_measure_aux {α ι : Type*} [MeasurableSpace α]
    {s : Finset ι} {μ : ι → Measure α} {f : α → ℝ}
    (hf : ∀ i ∈ s, Integrable f (μ i)) : Integrable f (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add_measure
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_finiteMixtureMeasure_of_forall {I B : Type*} [Fintype I]
    [MeasurableSpace B] {p : StdSimplex ℝ≥0 I} {K : I → Measure B} {f : B → ℝ}
    (hf : ∀ i, Integrable f (K i)) : Integrable f (finiteMixtureMeasure p K) := by
  rw [finiteMixtureMeasure_def]
  exact integrable_finsetSum_measure_aux fun i _ ↦ (hf i).smul_measure ENNReal.coe_ne_top

private lemma prismQuant_seq_integrable_coord {κ ι : Type*}
    [MeasurableSpace κ] [Fintype ι] [DecidableEq ι]
    (μ : κ → EuclideanSpace ℝ ι) (R : κ → Matrix ι ι ℝ)
    {m M : ℕ} (hM : 1 ≤ M) (C : AugmentedLossyBlockCode κ (EuclideanSpace ℝ ι) m M)
    (c_seq : Fin m → κ) (t : Fin m) :
    Integrable (fun x : Fin m → EuclideanSpace ℝ ι ↦
      ‖x t - C.vecDecoder (C.encoder fun s ↦ (c_seq s, x s)) t‖ ^ 2)
      (Measure.pi fun s : Fin m ↦ multivariateGaussian (μ (c_seq s)) (R (c_seq s))) := by
  let E := EuclideanSpace ℝ ι
  let P_seq : Measure (Fin m → E) :=
    Measure.pi fun s : Fin m ↦ multivariateGaussian (μ (c_seq s)) (R (c_seq s))
  let embed : (Fin m → E) → (Fin m → κ × E) := fun x s ↦ (c_seq s, x s)
  have hembed : Measurable embed := measurable_embed_aux c_seq
  have hY : Measurable (fun x : Fin m → E ↦ C.vecDecoder (C.encoder (embed x)) t) :=
    (measurable_pi_apply t).comp (C.measurable_vecComp.comp hembed)
  have hx_mem : MemLp (fun x : Fin m → E ↦ x t) 2 P_seq :=
    (IsGaussian.memLp_two_id (μ := multivariateGaussian (μ (c_seq t))
      (R (c_seq t)))).comp_measurePreserving
      (measurePreserving_eval (fun s ↦ multivariateGaussian (μ (c_seq s)) (R (c_seq s))) t)
  let B := Finset.sup' Finset.univ ⟨⟨0, hM⟩, Finset.mem_univ _⟩
    fun k : Fin M ↦ ‖C.vecDecoder k t‖
  have hY_mem : MemLp (fun x : Fin m → E ↦ C.vecDecoder (C.encoder (embed x)) t) 2 P_seq :=
    MemLp.of_bound hY.aestronglyMeasurable B (ae_of_all _ fun x ↦
      Finset.le_sup' (fun k : Fin M ↦ ‖C.vecDecoder k t‖) (Finset.mem_univ (C.encoder (embed x))))
  have hdiff := hx_mem.sub hY_mem
  exact (memLp_two_iff_integrable_sq_norm hdiff.aestronglyMeasurable).mp hdiff

private lemma prismQuant_seq_kkt_le {κ ι : Type*}
    [MeasurableSpace κ] [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (μ : κ → EuclideanSpace ℝ ι) {R : κ → Matrix ι ι ℝ} (hR : ∀ c, (R c).PosDef)
    {m M : ℕ} (hM : 1 ≤ M) (C : AugmentedLossyBlockCode κ (EuclideanSpace ℝ ι) m M)
    (c_seq : Fin m → κ) {μ_level η : ℝ} (hμ : 0 < μ_level) (hη : 0 < η) :
    let lam := fun c ↦ kltEigenvalues (hR c).isHermitian
    let P_seq := Measure.pi fun s : Fin m ↦ multivariateGaussian (μ (c_seq s)) (R (c_seq s))
    let Y_seq : (Fin m → EuclideanSpace ℝ ι) → (Fin m → EuclideanSpace ℝ ι) :=
      fun x ↦ C.vecDecoder (C.encoder fun s ↦ (c_seq s, x s))
    (Fintype.card ι : ℝ) * Real.log 2 * ∑ t : Fin m,
      ((componentWaterfillingRate (lam (c_seq t)) μ_level +
          componentWaterfillingDistortion (lam (c_seq t)) μ_level / (2 * Real.log 2 * μ_level)) -
        ((Fintype.card ι : ℝ)⁻¹ * ∫ x, ‖x t - Y_seq x t‖ ^ 2 ∂P_seq + η) /
          (2 * Real.log 2 * μ_level)) ≤ Real.log (M : ℝ) := by
  intro lam P_seq Y_seq
  let E := EuclideanSpace ℝ ι; set n := Fintype.card ι
  have hl2 := Real.log_pos one_lt_two
  let denom := 2 * Real.log 2 * μ_level
  let kkt0 c := componentWaterfillingRate (lam c) μ_level +
    componentWaterfillingDistortion (lam c) μ_level / denom
  let embed : (Fin m → E) → (Fin m → κ × E) := fun x s ↦ (c_seq s, x s)
  have hembed : Measurable embed := measurable_embed_aux c_seq
  have hY_meas : Measurable Y_seq := C.measurable_vecComp.comp hembed
  have hpair_meas : Measurable (fun x : Fin m → E ↦ (x, Y_seq x)) :=
    measurable_id.prodMk hY_meas
  let γ_seq : Measure ((Fin m → E) × (Fin m → E)) := P_seq.map fun x ↦ (x, Y_seq x)
  have _ : IsProbabilityMeasure γ_seq :=
    (Measure.isProbabilityMeasure_map_iff hpair_meas.aemeasurable).mpr inferInstance
  have hγ_mi_le : mutualInfo γ_seq ≤ ENNReal.ofReal (Real.log (M : ℝ)) := by
    have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
    have hcomp := mutualInfoRV_comp_le (P := P_seq) (X := id) (Y := C.encoder ∘ embed)
      measurable_id.aemeasurable (C.measurable_encoder.comp hembed).aemeasurable
      measurable_id Measurable.of_discrete (f := id) (g := C.vecDecoder)
    rw [Function.id_comp, mutualInfoRV_def, mutualInfoRV_def] at hcomp
    have _ : IsProbabilityMeasure (P_seq.map fun x ↦ (x, C.encoder (embed x))) :=
      (Measure.isProbabilityMeasure_map_iff
        (measurable_id.prodMk (C.measurable_encoder.comp hembed)).aemeasurable).mpr
        inferInstance
    exact hcomp.trans ((RateDistortion.mutualInfo_le_log_card
      (P_seq.map fun x ↦ (x, C.encoder (embed x)))).trans_eq (by rw [Fintype.card_fin]))
  have hγ_mi_fin : mutualInfo γ_seq ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hγ_mi_le
  have hmf : γ_seq.fst = P_seq := by
    rw [Measure.fst, Measure.map_map measurable_fst hpair_meas,
      show Prod.fst ∘ (fun x : Fin m → E ↦ (x, Y_seq x)) = id from rfl, Measure.map_id]
  have hind_seq : iIndepFun (fun t z ↦ z.1 t) γ_seq :=
    (iIndepFun_iff_map_fun_eq_pi_map fun t ↦
      ((measurable_pi_apply t).comp measurable_fst).aemeasurable).mpr <| by
      change γ_seq.fst = Measure.pi fun t ↦ γ_seq.map (fun z ↦ z.1 t)
      rw [hmf]; refine congr_arg Measure.pi (funext fun t ↦ ?_)
      rw [show (fun z : (Fin m → E) × (Fin m → E) ↦ z.1 t) = Function.eval t ∘ Prod.fst from rfl,
        ← Measure.map_map (measurable_pi_apply t) measurable_fst, ← Measure.fst, hmf,
        (measurePreserving_eval _ t).map_eq]
  have hsuper_seq : ∑ t : Fin m, mutualInfoRV (fun z ↦ z.1 t) (fun z ↦ z.2 t) γ_seq ≤
      mutualInfo γ_seq := by
    simpa [mutualInfoRV_def, show (fun z : (Fin m → E) × (Fin m → E) ↦ (fun t ↦ z.1 t, z.2)) =
      id from by ext z <;> rfl] using sum_mutualInfoRV_coord_coord_le_mutualInfo_pi
        (fun t ↦ ((measurable_pi_apply t).comp measurable_fst).aemeasurable)
        measurable_snd.aemeasurable hind_seq
  have hmi_t_le (t : Fin m) :
      mutualInfoRV (fun z ↦ z.1 t) (fun z ↦ z.2 t) γ_seq ≤ mutualInfo γ_seq :=
    (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ t)).trans hsuper_seq
  let mse_t (t : Fin m) : ℝ := (n : ℝ)⁻¹ * ∫ x, ‖x t - Y_seq x t‖ ^ 2 ∂P_seq + η
  have hcoord_kkt (t : Fin m) :
      (n : ℝ) * Real.log 2 * (kkt0 (c_seq t) - mse_t t / denom) ≤
        (mutualInfoRV (fun z ↦ z.1 t) (fun z ↦ z.2 t) γ_seq).toReal := by
    let γ_t := γ_seq.map fun z ↦ (z.1 t, z.2 t)
    have ht_meas : Measurable fun z : (Fin m → E) × (Fin m → E) ↦ (z.1 t, z.2 t) :=
      ((measurable_pi_apply t).comp measurable_fst).prodMk
        ((measurable_pi_apply t).comp measurable_snd)
    have _ : IsProbabilityMeasure γ_t :=
      (Measure.isProbabilityMeasure_map_iff ht_meas.aemeasurable).mpr inferInstance
    have hγt_fst : γ_t.fst = multivariateGaussian (μ (c_seq t)) (R (c_seq t)) := by
      rw [Measure.fst, Measure.map_map measurable_fst ht_meas]
      change γ_seq.map (Function.eval t ∘ Prod.fst) = _
      rw [← Measure.map_map (measurable_pi_apply t) measurable_fst, ← Measure.fst, hmf,
        (measurePreserving_eval _ t).map_eq]
    have hγt_snd : MemLp Prod.snd 2 γ_t := by
      let B := Finset.sup' Finset.univ ⟨⟨0, hM⟩, Finset.mem_univ _⟩
        fun k : Fin M ↦ ‖C.vecDecoder k t‖
      have hnull : γ_seq {z | ‖z.2 t‖ ≤ B}ᶜ = 0 := by
        change (P_seq.map fun x ↦ (x, Y_seq x)) {z | ‖z.2 t‖ ≤ B}ᶜ = 0
        rw [Measure.map_apply hpair_meas (measurableSet_le (Measurable.norm (by fun_prop :
          Measurable fun z : (Fin m → E) × (Fin m → E) ↦ z.2 t)) measurable_const).compl,
          show (fun x ↦ (x, Y_seq x)) ⁻¹' {z | ‖z.2 t‖ ≤ B}ᶜ = ∅ from by
            ext x; simpa [Y_seq] using Finset.le_sup' (fun k ↦ ‖C.vecDecoder k t‖)
              (Finset.mem_univ (C.encoder (embed x))), measure_empty]
      exact (memLp_map_measure_iff measurable_snd.aestronglyMeasurable ht_meas.aemeasurable).mpr
        (MemLp.of_bound ((measurable_pi_apply t).comp measurable_snd).aestronglyMeasurable B
          (ae_iff.mpr hnull))
    have hint_mse : ∫ w : E × E, ‖w.1 - w.2‖ ^ 2 ∂γ_t = ∫ x, ‖x t - Y_seq x t‖ ^ 2 ∂P_seq :=
      (integral_map ht_meas.aemeasurable
        (((measurable_fst.sub measurable_snd).norm).pow_const 2).aestronglyMeasurable).trans
        (integral_map hpair_meas.aemeasurable ((((measurable_pi_apply t).comp measurable_fst).sub
          ((measurable_pi_apply t).comp measurable_snd)).norm.pow_const 2).aestronglyMeasurable)
    have hkkt_t :=
      vectorGaussian_coupling_kkt_bound (μ (c_seq t)) (hR (c_seq t)) hγt_fst hγt_snd hμ hη
    dsimp only at hkkt_t; rw [hint_mse] at hkkt_t
    change ENNReal.ofReal ((n : ℝ) * Real.log 2 * (componentWaterfillingRate (lam (c_seq t))
      μ_level + (componentWaterfillingDistortion (lam (c_seq t)) μ_level - mse_t t) /
      denom)) ≤ mutualInfo γ_t at hkkt_t
    rw [show componentWaterfillingRate (lam (c_seq t)) μ_level +
      (componentWaterfillingDistortion (lam (c_seq t)) μ_level - mse_t t) / denom =
      kkt0 (c_seq t) - mse_t t / denom from by dsimp [kkt0, denom]; ring] at hkkt_t
    have hmi_t_eq : mutualInfo γ_t = mutualInfoRV (fun z : (Fin m → E) × (Fin m → E) ↦ z.1 t)
        (fun z ↦ z.2 t) γ_seq := (mutualInfoRV_def _ _ _).symm
    have hmi_t_fin := ne_top_of_le_ne_top hγ_mi_fin (hmi_t_eq ▸ hmi_t_le t)
    exact ((ENNReal.ofReal_le_iff_le_toReal hmi_t_fin).mp hkkt_t).trans_eq
      (congrArg ENNReal.toReal hmi_t_eq)
  have hsum_le : (n : ℝ) * Real.log 2 * ∑ t : Fin m, (kkt0 (c_seq t) - mse_t t / denom) ≤
      (mutualInfo γ_seq).toReal := by
    rw [Finset.mul_sum]; refine (Finset.sum_le_sum fun t _ ↦ hcoord_kkt t).trans ?_
    rw [← ENNReal.toReal_sum fun t _ ↦ ne_top_of_le_ne_top hγ_mi_fin (hmi_t_le t)]
    exact ENNReal.toReal_mono hγ_mi_fin hsuper_seq
  exact hsum_le.trans
    (ENNReal.toReal_le_of_le_ofReal (Real.log_nonneg (by exact_mod_cast hM)) hγ_mi_le)

/-- **Two-stage PrismQuant operational KKT converse**: if `R_op` is operationally achievable by
a two-stage label-aware
`AugmentedLossyBlockCode` family on `augmentedSourceMeasure p μ R` at normalized MSE `D`, then
for every global water level `μ_level > 0`,
`globalWaterfillingRate p lam μ_level + (globalWaterfillingDistortion p lam μ_level - D) /
(2 * Real.log 2 * μ_level) ≤ R_op`. -/
theorem globalWaterfilling_kkt_le_of_isAchievablePrismQuantRDRate {κ ι : Type*}
    [Fintype κ] [MeasurableSpace κ] [DecidableEq κ] [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι) {R : κ → Matrix ι ι ℝ}
    (hR : ∀ c, (R c).PosDef) {D R_op μ_level : ℝ} (hμ : 0 < μ_level)
    (hach : IsAchievablePrismQuantRDRate p μ R D R_op) :
    let lam := fun c ↦ kltEigenvalues (hR c).isHermitian
    globalWaterfillingRate p lam μ_level +
        (globalWaterfillingDistortion p lam μ_level - D) / (2 * Real.log 2 * μ_level) ≤
      R_op := by
  classical
  intro lam; set n := Fintype.card ι
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  have hlog2 := Real.log_pos one_lt_two; let denom := 2 * Real.log 2 * μ_level
  have hdenom_pos : 0 < denom := by positivity
  obtain ⟨_, M, C, hM_ge1, hrate, hdist, _⟩ := isAchievablePrismQuantRDRate_iff.mp hach
  let kkt0 c := componentWaterfillingRate (lam c) μ_level +
    componentWaterfillingDistortion (lam c) μ_level / denom
  let gkkt0 := globalWaterfillingRate p lam μ_level +
    globalWaterfillingDistortion p lam μ_level / denom
  have happrox (ε : ℝ) (hε : 0 < ε) : gkkt0 - (D + ε) / denom ≤ R_op + ε := by
    obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp (hrate ε hε)
    obtain ⟨m₁, hm₁⟩ := eventually_atTop.mp (hdist (ε / 2) (by positivity))
    let m := max 1 (max m₀ m₁); have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (le_max_left 1 _)
    have hMm := hM_ge1 m (le_max_left 1 _)
    have hr_m : Real.logb 2 (M m) / ((m : ℝ) * (n : ℝ)) ≤ R_op + ε := by
      simpa [n, finrank_euclideanSpace] using hm₀ m ((le_max_left m₀ m₁).trans (le_max_right 1 _))
    let E := EuclideanSpace ℝ ι
    let p_pi := piStdSimplex p m
    let P_seq : (Fin m → κ) → Measure (Fin m → E) :=
      fun c_seq ↦ Measure.pi fun t ↦ multivariateGaussian (μ (c_seq t)) (R (c_seq t))
    let embed : (Fin m → κ) → (Fin m → E) → (Fin m → κ × E) := fun c_seq x t ↦ (c_seq t, x t)
    let Y_seq : (Fin m → κ) → (Fin m → E) → (Fin m → E) :=
      fun c_seq x ↦ (C m).vecDecoder ((C m).encoder (embed c_seq x))
    let mse_seq (c_seq : Fin m → κ) (t : Fin m) : ℝ :=
      (n : ℝ)⁻¹ * ∫ x, ‖x t - Y_seq c_seq x t‖ ^ 2 ∂(P_seq c_seq) + ε / 2
    have hseq_int (c_seq : Fin m → κ) (t : Fin m) :
        Integrable (fun x ↦ ‖x t - Y_seq c_seq x t‖ ^ 2) (P_seq c_seq) :=
      prismQuant_seq_integrable_coord μ R hMm (C m) c_seq t
    have hsum_real_le : ∑ c_seq : Fin m → κ, (p_pi.weights c_seq : ℝ) *
        ((n : ℝ) * Real.log 2 * ∑ t : Fin m, (kkt0 (c_seq t) - mse_seq c_seq t / denom)) ≤
        Real.log (M m : ℝ) := by
      calc ∑ c_seq : Fin m → κ, (p_pi.weights c_seq : ℝ) *
            ((n : ℝ) * Real.log 2 * ∑ t : Fin m, (kkt0 (c_seq t) - mse_seq c_seq t / denom))
          ≤ ∑ c_seq : Fin m → κ, (p_pi.weights c_seq : ℝ) * Real.log (M m : ℝ) :=
            Finset.sum_le_sum fun c_seq _ ↦ mul_le_mul_of_nonneg_left
              (prismQuant_seq_kkt_le μ hR hMm (C m) c_seq hμ (by positivity : 0 < ε / 2))
              (NNReal.coe_nonneg _)
        _ = (∑ c_seq : Fin m → κ, (p_pi.weights c_seq : ℝ)) * Real.log (M m : ℝ) := by
            rw [← Finset.sum_mul]
        _ = Real.log (M m : ℝ) := by rw [p_pi.sum_coe_weights, one_mul]
    have hmse_eq : augmentedBlockMSE p μ R (C m) = ∑ c_seq : Fin m → κ,
        (p_pi.weights c_seq : ℝ) *
          ((∑ t : Fin m, ∫ x, ‖x t - Y_seq c_seq x t‖ ^ 2 ∂(P_seq c_seq)) /
            ((m : ℝ) * (n : ℝ))) := by
      let g : (Fin m → κ × E) → ℝ := fun z ↦
        (∑ t : Fin m, ‖(z t).2 - (C m).vecDecoder ((C m).encoder z) t‖ ^ 2) /
          ((m : ℝ) * (n : ℝ))
      have hg_meas : Measurable g :=
        (Finset.measurable_sum Finset.univ fun t _ ↦
          ((measurable_snd.comp (measurable_pi_apply t)).sub
            ((measurable_pi_apply t).comp (C m).measurable_vecComp)).norm.pow_const 2).div_const _
      let ν : (Fin m → κ) → Measure (Fin m → κ × E) :=
        fun c_seq ↦ (P_seq c_seq).map (embed c_seq)
      have hg_int (c_seq : Fin m → κ) : Integrable g (ν c_seq) := by
        refine (integrable_map_measure hg_meas.aestronglyMeasurable
          (measurable_embed_aux c_seq).aemeasurable).mpr ?_
        exact (integrable_finsetSum Finset.univ fun t _ ↦ hseq_int c_seq t).div_const _
      rw [augmentedBlockMSE_def, measure_pi_augmentedSourceMeasure_eq]
      change ∫ z, g z ∂(finiteMixtureMeasure p_pi ν) = _
      rw [integral_finiteMixtureMeasure (integrable_finiteMixtureMeasure_of_forall hg_int)]
      refine Finset.sum_congr rfl fun c_seq _ ↦ ?_
      rw [smul_eq_mul, integral_map (measurable_embed_aux c_seq).aemeasurable
        hg_meas.aestronglyMeasurable]
      congr 1; change (∫ x, (∑ t : Fin m, ‖x t - Y_seq c_seq x t‖ ^ 2) /
        ((m : ℝ) * (n : ℝ)) ∂(P_seq c_seq)) = _
      rw [integral_div, integral_finsetSum Finset.univ fun t _ ↦ hseq_int c_seq t]
    have hmix_sum (g : κ → ℝ) (t : Fin m) : ∑ c_seq : Fin m → κ,
        (p_pi.weights c_seq : ℝ) * g (c_seq t) = ∑ c : κ, (p.weights c : ℝ) * g c := by
      have hw c_seq : (p_pi.weights c_seq : ℝ) = ∏ s : Fin m, (p.weights (c_seq s) : ℝ) := by
        change ((∏ s : Fin m, p.weights (c_seq s) : ℝ≥0) : ℝ) = _; push_cast; rfl
      simp_rw [hw]; exact sum_pi_weights_eval_mul_real p m t g
    have hsum_eval : ∑ c_seq : Fin m → κ, (p_pi.weights c_seq : ℝ) *
        ∑ t : Fin m, (kkt0 (c_seq t) - mse_seq c_seq t / denom) =
        (m : ℝ) * (gkkt0 - (augmentedBlockMSE p μ R (C m) + ε / 2) / denom) := by
      have hswap (F : Fin m → (Fin m → κ) → ℝ) : ∑ c_seq, (p_pi.weights c_seq : ℝ) * ∑ t,
          F t c_seq = ∑ t, ∑ c_seq, (p_pi.weights c_seq : ℝ) * F t c_seq := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      have hs1 : ∑ c_seq : Fin m → κ, (p_pi.weights c_seq : ℝ) * ∑ t : Fin m, kkt0 (c_seq t) =
          (m : ℝ) * gkkt0 := by
        rw [hswap (fun t c_seq ↦ kkt0 (c_seq t))]; simp_rw [hmix_sum kkt0, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; congr 1
        dsimp only [gkkt0, kkt0]
        rw [globalWaterfillingRate_def, globalWaterfillingDistortion_def, Finset.mul_sum,
          Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun c _ ↦ by
          rw [componentWaterfillingRate_def, componentWaterfillingDistortion_def]; ring
      have hs2 : ∑ c_seq : Fin m → κ, (p_pi.weights c_seq : ℝ) * ∑ t : Fin m, mse_seq c_seq t =
          (m : ℝ) * (augmentedBlockMSE p μ R (C m) + ε / 2) := by
        have hseq_sum (c_seq : Fin m → κ) : ∑ t : Fin m, mse_seq c_seq t =
            (m : ℝ) * ((∑ t : Fin m, ∫ x, ‖x t - Y_seq c_seq x t‖ ^ 2 ∂(P_seq c_seq)) /
              ((m : ℝ) * (n : ℝ)) + ε / 2) := by
          simp_rw [mse_seq, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hm_pos.ne', hn_pos.ne']
        simp_rw [hseq_sum, mul_add, Finset.sum_add_distrib,
          mul_left_comm (p_pi.weights _ : ℝ) (m : ℝ), ← Finset.mul_sum, ← hmse_eq,
          ← Finset.sum_mul, p_pi.sum_coe_weights, one_mul]
      simp_rw [Finset.sum_sub_distrib, ← Finset.sum_div, mul_sub, Finset.sum_sub_distrib,
        ← mul_div_assoc, ← Finset.sum_div, hs1, hs2]
    have hdiv_le : gkkt0 - (augmentedBlockMSE p μ R (C m) + ε / 2) / denom ≤
        Real.logb 2 (M m) / ((m : ℝ) * (n : ℝ)) := by
      refine le_of_mul_le_mul_left ?_ (by positivity : 0 < (m : ℝ) * n * Real.log 2)
      calc (m : ℝ) * (n : ℝ) * Real.log 2 *
            (gkkt0 - (augmentedBlockMSE p μ R (C m) + ε / 2) / denom)
          = ∑ c_seq : Fin m → κ, (p_pi.weights c_seq : ℝ) * ((n : ℝ) * Real.log 2 *
              ∑ t : Fin m, (kkt0 (c_seq t) - mse_seq c_seq t / denom)) := by
            simp_rw [mul_left_comm (p_pi.weights _ : ℝ) ((n : ℝ) * Real.log 2), ← Finset.mul_sum,
              hsum_eval]; ring
        _ ≤ Real.log (M m : ℝ) := hsum_real_le
        _ = (m : ℝ) * (n : ℝ) * Real.log 2 * (Real.logb 2 (M m) / ((m : ℝ) * (n : ℝ))) := by
            rw [Real.logb]; field_simp [hm_pos.ne', hn_pos.ne', hlog2.ne']
    have hd_m := hm₁ m ((le_max_right m₀ m₁).trans (le_max_right 1 _))
    exact (sub_le_sub_left (div_le_div_of_nonneg_right (by linarith) hdenom_pos.le) _).trans
      (hdiv_le.trans hr_m)
  by_contra hnot; push Not at hnot
  have hgoal_eq : globalWaterfillingRate p lam μ_level +
      (globalWaterfillingDistortion p lam μ_level - D) / denom = gkkt0 - D / denom := by
    dsimp [gkkt0]; ring
  set gap := (gkkt0 - D / denom) - R_op; let ε := gap / (2 * (1 + denom⁻¹))
  have hgap : 0 < gap := sub_pos.mpr (hgoal_eq ▸ hnot); have h := happrox ε (by positivity)
  have hsub : (D + ε) / denom = D / denom + ε * denom⁻¹ := by rw [add_div, div_eq_mul_inv ε denom]
  have hhalf : ε * (1 + denom⁻¹) = gap / 2 := by
    dsimp [ε]; field_simp [show 1 + denom⁻¹ ≠ 0 by positivity]
  linarith

/-- **Zero-distortion singularity for two-stage PrismQuant operational RD**: for any
Gaussian-mixture source with positive-definite
component covariances, `D ≤ 0` cannot be achieved at any finite operational rate, so
`prismQuantOperationalRD p μ R D = ⊤`. -/
theorem prismQuantOperationalRD_eq_top_of_nonpos {κ ι : Type*}
    [Fintype κ] [MeasurableSpace κ] [DecidableEq κ] [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι) {R : κ → Matrix ι ι ℝ}
    (hR : ∀ c, (R c).PosDef) {D : ℝ} (hD : D ≤ 0) :
    prismQuantOperationalRD p μ R D = ⊤ := by
  rw [prismQuantOperationalRD_def, sInf_eq_top]; rintro r ⟨R_op, hach, _⟩; exfalso
  obtain ⟨c₀, hc₀⟩ := p.support_weights_nonempty; obtain ⟨i₀⟩ := ‹Nonempty ι›
  set lam := fun c ↦ kltEigenvalues (hR c).isHermitian
  have hc₀_pos : 0 < (p.weights c₀ : ℝ) :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hc₀))
  have hlam_pos c i := kltEigenvalues_pos (hR c) i
  set n := Fintype.card ι; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  let C_pow := 2 * (n : ℝ) * (R_op + 1) / (p.weights c₀ : ℝ)
  let μ_level := min (lam c₀ i₀ / 2) (lam c₀ i₀ * (2 : ℝ) ^ (-C_pow))
  have hμ_pos : 0 < μ_level := lt_min (by linarith [hlam_pos c₀ i₀])
    (mul_pos (hlam_pos c₀ i₀) (Real.rpow_pos_of_pos (by norm_num) _))
  have hkkt := globalWaterfilling_kkt_le_of_isAchievablePrismQuantRDRate p μ hR hμ_pos hach
  have hdist_nn : 0 ≤ globalWaterfillingDistortion p lam μ_level := by
    rw [globalWaterfillingDistortion_def]; simp_rw [modeDistortion_def]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun c _ ↦
      mul_nonneg (NNReal.coe_nonneg _) (Finset.sum_nonneg fun i _ ↦
        le_min (hlam_pos c i).le hμ_pos.le))
  have hrem_nn : 0 ≤ (globalWaterfillingDistortion p lam μ_level - D) /
      (2 * Real.log 2 * μ_level) := div_nonneg (by linarith) (by positivity)
  have hsingle : (n : ℝ)⁻¹ * ((p.weights c₀ : ℝ) * modeRate (lam c₀ i₀) μ_level) ≤
      globalWaterfillingRate p lam μ_level :=
    globalWaterfillingRate_def p lam μ_level ▸ mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun _ _ ↦ modeRate_nonneg_aux _ _) (Finset.mem_univ i₀))
      (NNReal.coe_nonneg _)).trans (Finset.single_le_sum (fun _ _ ↦ mul_nonneg (NNReal.coe_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ modeRate_nonneg_aux _ _)) (Finset.mem_univ c₀)))
      (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hratio_ge : (2 : ℝ) ^ C_pow ≤ lam c₀ i₀ / μ_level :=
    (show (2 : ℝ) ^ C_pow = lam c₀ i₀ / (lam c₀ i₀ * (2 : ℝ) ^ (-C_pow)) by
      rw [Real.rpow_neg (by norm_num), div_mul_eq_div_div, div_self (hlam_pos c₀ i₀).ne',
        one_div, inv_inv]).trans_le
      (div_le_div_of_nonneg_left (hlam_pos c₀ i₀).le hμ_pos (min_le_right _ _))
  have hlogb_ge : C_pow ≤ Real.logb 2 (lam c₀ i₀ / μ_level) := by
    rw [Real.logb, le_div_iff₀ (Real.log_pos one_lt_two)]
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hratio_ge
    rwa [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
  have hlower : R_op + 1 ≤ (n : ℝ)⁻¹ * ((p.weights c₀ : ℝ) * modeRate (lam c₀ i₀) μ_level) := by
    rw [show R_op + 1 = (n : ℝ)⁻¹ * ((p.weights c₀ : ℝ) * (2⁻¹ * C_pow)) by
      dsimp [C_pow]; field_simp [hn_pos.ne', hc₀_pos.ne']]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (modeRate_def _ _ ▸
      mul_le_mul_of_nonneg_left (hlogb_ge.trans (le_max_right _ _)) (by norm_num)) hc₀_pos.le)
      (inv_nonneg.mpr (Nat.cast_nonneg _))
  change globalWaterfillingRate p lam μ_level + _ ≤ R_op at hkkt; linarith

/-- **Operational genie-aided conditional rate–distortion lower bound for two-stage PrismQuant**:
$R_{\mathrm{cond}}(D) \le R_{\mathrm{PQ}}(D)$ for every distortion threshold `D : ℝ`. -/
theorem prismQuantOperationalRD_ge_condERDFunction {κ ι : Type*}
    [Fintype κ] [MeasurableSpace κ] [DecidableEq κ] [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι) {R : κ → Matrix ι ι ℝ}
    (hR : ∀ c, (R c).PosDef) (D : ℝ) :
    condERDFunction p (fun c ↦ kltEigenvalues (hR c).isHermitian) D ≤
      prismQuantOperationalRD p μ R D := by
  rcases le_or_gt D 0 with hD | hD
  · rw [prismQuantOperationalRD_eq_top_of_nonpos p μ hR hD]; exact le_top
  · rw [prismQuantOperationalRD_def]
    refine le_sInf ?_
    rintro _ ⟨R_op, hach, rfl⟩
    set lam := fun c ↦ kltEigenvalues (hR c).isHermitian
    obtain ⟨d, hd_pos, hd_dist, hcase⟩ :=
      exists_waterLevel_for_condRD p (fun c i ↦ kltEigenvalues_pos (hR c) i) hD
    have hcond := condERDFunction_le_of_jointModeDistortion_le p lam hd_pos hd_dist
    rcases hcase with ⟨μ_w, hμ_w, hD_w, hR_w⟩ | hrate0
    · have hkkt := globalWaterfilling_kkt_le_of_isAchievablePrismQuantRDRate p μ hR hμ_w hach
      change globalWaterfillingRate p lam μ_w +
          (globalWaterfillingDistortion p lam μ_w - D) / (2 * Real.log 2 * μ_w) ≤ R_op at hkkt
      rw [← hR_w, hD_w, sub_self, zero_div, add_zero] at hkkt
      exact hcond.trans (ENNReal.ofReal_le_ofReal hkkt)
    · rw [hrate0, ENNReal.ofReal_zero] at hcond; exact hcond.trans zero_le

end MixtureConverse


/-! ### 3. Forward Vector Gaussian Test Channel -/

section ForwardTestChannel

private lemma measurable_kltDecode_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (m : EuclideanSpace ℝ ι) : Measurable (kltDecode U m) := by
  rw [show kltDecode U m = fun x ↦ m + U.toEuclideanLin x from funext (kltDecode_apply U m)]
  fun_prop

private lemma measurable_forwardPair_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (μ_c : EuclideanSpace ℝ ι) :
    Measurable fun z : ι → ℝ × ℝ ↦ (kltDecode U μ_c (WithLp.toLp 2 fun i ↦ (z i).1),
      kltDecode U μ_c (WithLp.toLp 2 fun i ↦ (z i).2)) :=
  have h1 : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) := by fun_prop
  ((measurable_kltDecode_aux U μ_c).comp (h1.comp (by fun_prop))).prodMk
    ((measurable_kltDecode_aux U μ_c).comp (h1.comp (by fun_prop)))

/-- Forward vector Gaussian rate–distortion test channel coupling `(X, Y)` for component
$\mathcal{N}(\mu_c, R_c)$ (`hR : R_c.PosDef`) at per-eigenmode distortion targets `d : ι → ℝ`,
obtained by pushing independent scalar `gaussianForwardCoupling` channels through the orthogonal
KLT synthesis map `kltDecode (kltMatrix hR.isHermitian) μ_c`. -/
def vectorGaussianForwardCoupling {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ_c : EuclideanSpace ℝ ι) {R_c : Matrix ι ι ℝ} (hR : R_c.PosDef) (d : ι → ℝ) :
    Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
  (Measure.pi fun i : ι ↦ gaussianForwardCoupling 0
    (kltEigenvalues hR.isHermitian i).toNNReal (d i)).map fun z : ι → ℝ × ℝ ↦
      (kltDecode (kltMatrix hR.isHermitian) μ_c (WithLp.toLp 2 fun i ↦ (z i).1),
       kltDecode (kltMatrix hR.isHermitian) μ_c (WithLp.toLp 2 fun i ↦ (z i).2))

/-- Definitional unfolding of `vectorGaussianForwardCoupling`. -/
theorem vectorGaussianForwardCoupling_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ_c : EuclideanSpace ℝ ι) {R_c : Matrix ι ι ℝ} (hR : R_c.PosDef) (d : ι → ℝ) :
    vectorGaussianForwardCoupling μ_c hR d = (Measure.pi fun i : ι ↦
      gaussianForwardCoupling 0 (kltEigenvalues hR.isHermitian i).toNNReal (d i)).map
      fun z : ι → ℝ × ℝ ↦ (kltDecode (kltMatrix hR.isHermitian) μ_c (WithLp.toLp 2 fun i ↦
        (z i).1), kltDecode (kltMatrix hR.isHermitian) μ_c (WithLp.toLp 2 fun i ↦ (z i).2)) :=
  by rfl

/-- `vectorGaussianForwardCoupling μ_c hR d` is a probability measure. -/
instance instIsProbabilityMeasureVectorGaussianForwardCoupling {ι : Type*}
    [Fintype ι] [DecidableEq ι] (μ_c : EuclideanSpace ℝ ι) {R_c : Matrix ι ι ℝ}
    (hR : R_c.PosDef) (d : ι → ℝ) :
    IsProbabilityMeasure (vectorGaussianForwardCoupling μ_c hR d) :=
  vectorGaussianForwardCoupling_def μ_c hR d ▸
    (Measure.isProbabilityMeasure_map_iff (measurable_forwardPair_aux _ _).aemeasurable).mpr
      inferInstance

/-- First marginal of `vectorGaussianForwardCoupling μ_c hR d` equals
`multivariateGaussian μ_c R_c`. -/
@[simp]
theorem fst_vectorGaussianForwardCoupling {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ_c : EuclideanSpace ℝ ι) {R_c : Matrix ι ι ℝ} (hR : R_c.PosDef) (d : ι → ℝ) :
    (vectorGaussianForwardCoupling μ_c hR d).fst = multivariateGaussian μ_c R_c := by
  let lam := kltEigenvalues hR.isHermitian; let U := kltMatrix hR.isHermitian
  have hlam i : 0 ≤ lam i := (kltEigenvalues_pos hR i).le
  let γ₀ := Measure.pi fun i : ι ↦ gaussianForwardCoupling 0 (lam i).toNNReal (d i)
  have hto : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) := by fun_prop
  have hm1 : Measurable fun z : ι → ℝ × ℝ ↦ fun i ↦ (z i).1 := by fun_prop
  have hfst : (vectorGaussianForwardCoupling μ_c hR d).fst =
      ((γ₀.map fun z i ↦ (z i).1).map (WithLp.toLp 2)).map (kltDecode U μ_c) := by
    rw [vectorGaussianForwardCoupling_def, Measure.fst, Measure.map_map measurable_fst
      (measurable_forwardPair_aux _ _)]
    change γ₀.map (kltDecode U μ_c ∘ (WithLp.toLp 2 ∘ fun z i ↦ (z i).1)) = _
    rw [← Measure.map_map (measurable_kltDecode_aux U μ_c) (hto.comp hm1),
      ← Measure.map_map hto hm1]
  have hpi : γ₀.map (fun z i ↦ (z i).1) = Measure.pi fun i ↦ gaussianReal 0 (lam i).toNNReal := by
    rw [Measure.pi_map_pi fun _ ↦ measurable_fst.aemeasurable]
    exact congr_arg Measure.pi (funext fun i ↦ fst_gaussianForwardCoupling 0 _ _)
  rw [hfst, hpi, ← multivariateGaussian_diagonal_eq_map_pi hlam,
    show kltDecode U μ_c = fun x ↦ U.toEuclideanLin x + μ_c from funext fun x ↦ by
      ext i; simp [kltDecode_apply, add_comm],
    map_affine_multivariateGaussian 0 (Matrix.PosSemidef.diagonal hlam) U μ_c, map_zero,
    zero_add, kltMatrix_mul_diagonal_mul_transpose hR.isHermitian]

/-- Second coordinate `Prod.snd` belongs to `L²(vectorGaussianForwardCoupling μ_c hR d)`. -/
theorem memLp_snd_vectorGaussianForwardCoupling {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ_c : EuclideanSpace ℝ ι) {R_c : Matrix ι ι ℝ} (hR : R_c.PosDef) (d : ι → ℝ) :
    MemLp Prod.snd 2 (vectorGaussianForwardCoupling μ_c hR d) := by
  let lam := kltEigenvalues hR.isHermitian; let U := kltMatrix hR.isHermitian
  let γ₀ := Measure.pi fun i : ι ↦ gaussianForwardCoupling 0 (lam i).toNNReal (d i)
  rw [vectorGaussianForwardCoupling_def]; refine (memLp_map_measure_iff (measurable_snd :
    Measurable (Prod.snd : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → _)).aestronglyMeasurable
    (measurable_forwardPair_aux _ _).aemeasurable).mpr ?_
  have hLp : MemLp (fun z : ι → ℝ × ℝ ↦ WithLp.toLp 2 fun i ↦ (z i).2) 2 γ₀ := by
    refine (memLp_two_iff_integrable_sq_norm (by fun_prop : Measurable fun z : ι → ℝ × ℝ ↦
      WithLp.toLp 2 fun i ↦ (z i).2).aestronglyMeasurable).mpr ?_
    rw [show (fun z : ι → ℝ × ℝ ↦ ‖WithLp.toLp 2 fun i ↦ (z i).2‖ ^ 2) = fun z ↦ ∑ i : ι,
      ‖(z i).2‖ ^ 2 from funext fun z ↦ EuclideanSpace.norm_sq_eq _]
    refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
    have hm := (memLp_snd_gaussianForwardCoupling 0 (lam i).toNNReal (d i)).comp_measurePreserving
      (measurePreserving_eval (fun j : ι ↦ gaussianForwardCoupling 0 (lam j).toNNReal (d j)) i)
    exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  change MemLp (fun z : ι → ℝ × ℝ ↦ kltDecode U μ_c (WithLp.toLp 2 fun i ↦ (z i).2)) 2 γ₀
  rw [show (fun z : ι → ℝ × ℝ ↦ kltDecode U μ_c (WithLp.toLp 2 fun i ↦ (z i).2)) = fun z ↦
    μ_c + U.toEuclideanLin.toContinuousLinearMap (WithLp.toLp 2 fun i ↦ (z i).2) from
    funext fun z ↦ by ext i; simp [kltDecode_apply]]
  exact (memLp_const μ_c).add (U.toEuclideanLin.toContinuousLinearMap.comp_memLp' hLp)

/-- Exact squared error of `vectorGaussianForwardCoupling μ_c hR d` for `∀ i, 0 ≤ d i`. -/
theorem integral_sq_sub_vectorGaussianForwardCoupling {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ_c : EuclideanSpace ℝ ι) {R_c : Matrix ι ι ℝ} (hR : R_c.PosDef)
    {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) :
    ∫ z, ‖z.1 - z.2‖ ^ 2 ∂(vectorGaussianForwardCoupling μ_c hR d) =
      ∑ i : ι, min (d i) (kltEigenvalues hR.isHermitian i) := by
  let lam := kltEigenvalues hR.isHermitian; let U := kltMatrix hR.isHermitian
  let γ₀ := Measure.pi fun i : ι ↦ gaussianForwardCoupling 0 (lam i).toNNReal (d i)
  let z1 (z : ι → ℝ × ℝ) := WithLp.toLp 2 fun i ↦ (z i).1
  let z2 (z : ι → ℝ × ℝ) := WithLp.toLp 2 fun i ↦ (z i).2
  rw [vectorGaussianForwardCoupling_def, integral_map (measurable_forwardPair_aux _ _).aemeasurable
    (by fun_prop : Measurable fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ‖z.1 - z.2‖ ^ 2).aestronglyMeasurable]
  have heq : (fun z ↦ ‖kltDecode U μ_c (z1 z) - kltDecode U μ_c (z2 z)‖ ^ 2) =
      fun z ↦ ∑ i : ι, ‖(z i).1 - (z i).2‖ ^ 2 := funext fun z ↦ by
    rw [show kltDecode U μ_c (z1 z) - kltDecode U μ_c (z2 z) = U.toEuclideanLin (z1 z - z2 z) by
        simp only [kltDecode_apply, add_sub_add_left_eq_sub, ← map_sub],
      norm_mul_toEuclideanLin_sq (kltMatrix_transpose_mul_self hR.isHermitian),
      EuclideanSpace.norm_sq_eq]; rfl
  have hint (i : ι) : Integrable (fun z : ι → ℝ × ℝ ↦ ‖(z i).1 - (z i).2‖ ^ 2) γ₀ :=
    have hdiff := (((memLp_id_gaussianReal' 2 (by norm_num)).comp_measurePreserving ⟨measurable_fst,
      by rw [← Measure.fst, fst_gaussianForwardCoupling]⟩).sub
      (memLp_snd_gaussianForwardCoupling 0 _ _)).comp_measurePreserving (measurePreserving_eval
        (fun j : ι ↦ gaussianForwardCoupling 0 (lam j).toNNReal (d j)) i)
    (memLp_two_iff_integrable_sq_norm hdiff.aestronglyMeasurable).mp hdiff
  change ∫ z, ‖kltDecode U μ_c (z1 z) - kltDecode U μ_c (z2 z)‖ ^ 2 ∂γ₀ = _
  rw [heq, integral_finsetSum Finset.univ fun i _ ↦ hint i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(integral_map (measurable_pi_apply i : Measurable fun z : ι → ℝ × ℝ ↦ z i).aemeasurable
      (by fun_prop : Measurable fun p : ℝ × ℝ ↦ ‖p.1 - p.2‖ ^ 2).aestronglyMeasurable).symm,
    (measurePreserving_eval (fun j : ι ↦ gaussianForwardCoupling 0 (lam j).toNNReal (d j))
      i).map_eq, integral_sq_sub_gaussianForwardCoupling 0 (lam i).toNNReal (hd i),
    Real.coe_toNNReal (lam i) (kltEigenvalues_pos hR i).le]

/-- Upper bound `∫ z, ‖z.1 - z.2‖ ^ 2 ∂vectorGaussianForwardCoupling ≤ ∑ i, d i`. -/
theorem integral_sq_sub_vectorGaussianForwardCoupling_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ_c : EuclideanSpace ℝ ι) {R_c : Matrix ι ι ℝ} (hR : R_c.PosDef)
    {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) :
    ∫ z, ‖z.1 - z.2‖ ^ 2 ∂(vectorGaussianForwardCoupling μ_c hR d) ≤ ∑ i : ι, d i :=
  (integral_sq_sub_vectorGaussianForwardCoupling μ_c hR hd).trans_le
    (Finset.sum_le_sum fun _ _ ↦ min_le_left _ _)

/-- Mutual information upper bound for `vectorGaussianForwardCoupling μ_c hR d` when
`∀ i, 0 < d i`. -/
theorem mutualInfo_vectorGaussianForwardCoupling {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ_c : EuclideanSpace ℝ ι) {R_c : Matrix ι ι ℝ} (hR : R_c.PosDef)
    {d : ι → ℝ} (hd : ∀ i, 0 < d i) :
    mutualInfo (vectorGaussianForwardCoupling μ_c hR d) ≤
      ENNReal.ofReal ((Fintype.card ι : ℝ) * Real.log 2 *
        componentModeRateSum (kltEigenvalues hR.isHermitian) d) := by
  set lam := kltEigenvalues hR.isHermitian; set U := kltMatrix hR.isHermitian
  let γ₀ := Measure.pi fun i : ι ↦ gaussianForwardCoupling 0 (lam i).toNNReal (d i)
  let g : (ι → ℝ) → EuclideanSpace ℝ ι := fun x ↦ kltDecode U μ_c (WithLp.toLp 2 x)
  have hg : Measurable g := (measurable_kltDecode_aux U μ_c).comp (by fun_prop)
  have hpi : Measurable fun z : ι → ℝ × ℝ ↦ (fun i ↦ (z i).1, fun i ↦ (z i).2) := by fun_prop
  have hmap : vectorGaussianForwardCoupling μ_c hR d =
      (γ₀.map fun z : ι → ℝ × ℝ ↦ (fun i ↦ (z i).1, fun i ↦ (z i).2)).map (Prod.map g g) := by
    rw [vectorGaussianForwardCoupling_def, Measure.map_map (hg.prodMap hg) hpi]; rfl
  have hlam i := kltEigenvalues_pos hR i
  have hdpi : mutualInfo (vectorGaussianForwardCoupling μ_c hR d) ≤
      ∑ i : ι, ENNReal.ofReal (Real.log 2 * modeRate (lam i) (d i)) := by
    rw [hmap]
    refine (mutualInfo_map_prodMap_le _ hg hg).trans_eq ?_
    rw [mutualInfo_pi_prod_eq_sum (fun i ↦ gaussianForwardCoupling 0 (lam i).toNNReal (d i))]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [mutualInfo_gaussianForwardCoupling 0 (Real.toNNReal_pos.mpr (hlam i)).ne' (hd i),
        Real.coe_toNNReal (lam i) (hlam i).le, ← log_two_mul_modeRate_eq]
  refine hdpi.trans_eq ?_
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hn_pos
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0; simp
  · have hn_r : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hn_pos
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
      mul_nonneg (Real.log_pos one_lt_two).le (modeRate_nonneg_aux _ _)]
    congr 1; rw [componentModeRateSum_def, ← Finset.mul_sum]; field_simp [hn_r.ne']

end ForwardTestChannel

end Papers.arxiv_2605_15507

end
