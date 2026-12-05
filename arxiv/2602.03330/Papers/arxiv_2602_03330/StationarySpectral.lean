module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Kennerberg, "An Extremal
   Reconstruction Principle under Covariance Domination", arXiv:2602.03330v2,
   https://arxiv.org/abs/2602.03330. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2602_03330.Defs
public import PaperLib.Analysis.Bochner.MatrixSpectralDensity
public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import TauCeti.Analysis.Convolution.Young
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Measure.WithDensity
/-!
# Wide-Sense Stationary Restrictions and Spectral Covariance Domination

This module formalizes Proposition 2.6 (`WSS`) and Section 4.3 of `arXiv:2602.03330v2`
(`SIMA__11_.tex`) under standard Lean axioms:
1. **Windowed $L^2$ spaces and matrix Fourier transforms** (`WindowSpace`, `realKernelToComplex`,
   `matrixFourierTransform`, `isHermitian_matrixFourierTransform`,
   `continuous_matrixFourierTransform`).
2. **Wide-sense stationary restrictions** (`WSSProcess`, `restrictWSS`,
   `inner_covOp_restrictWSS_eq_double_integral`).
3. **Plancherel identity and fixed-window sufficiency** (`zeroExtendWindow`, `windowFourier`,
   `vecWindowFourier`, `inner_covOp_restrictWSS_eq_spectral`,
   `mem_stabilitySet_wss_of_ae_posSemidef`).
4. **Counterexample and multi-window equivalence** (`exists_counterexample_wss_fixed_window`,
   `forall_window_covOp_wss_le_iff_ae_posSemidef`,
   `forall_window_mem_stabilitySet_wss_iff_ae_posSemidef`). See `README.md#formalization-notes`
   for details on the fixed-window converse counterexample and multi-window repair.
-/
public section
noncomputable section
open ComplexConjugate Filter FourierTransform MeasureTheory Set Topology
open scoped Convolution ComplexOrder ENNReal InnerProduct InnerProductSpace Matrix lp
namespace Papers.arxiv_2602_03330
private lemma memLp_conv_l1 {p : ℝ≥0∞} {κ f : ℝ → ℝ} (hκ : Integrable κ volume) (hf : MemLp f p
    volume) (hp : 1 ≤ p) : MemLp (κ ⋆ f) p volume := memLp_iff.mpr
    ((MeasureTheory.eLpNorm_convolution_le (ContinuousLinearMap.lsmul ℝ ℝ) hκ.aestronglyMeasurable
    hf.aestronglyMeasurable hp).trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top
    (memLp_one_iff_integrable.mpr hκ)) hf))
private def realFourier (f : ℝ → ℝ) (ω : ℝ) : ℂ := ∫ t : ℝ, Complex.exp (-(Complex.ofReal ω *
    Complex.ofReal t) * Complex.I) * (f t : ℂ)
private lemma realFourier_neg (f : ℝ → ℝ) (ω : ℝ) : realFourier f (-ω) = conj (realFourier f ω) :=
    by
  rw [realFourier, realFourier, ← integral_conj]; exact integral_congr_ae
    (Filter.Eventually.of_forall fun τ ↦ by
      dsimp only; rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]; congr 2; simp
        [Complex.conj_ofReal])
private lemma realFourier_comp_neg (f : ℝ → ℝ) (ω : ℝ) : realFourier (fun τ ↦ f (-τ)) ω =
    realFourier f (-ω) := by
  let g : ℝ → ℂ := fun τ ↦ Complex.exp (-(Complex.ofReal ω * Complex.ofReal (-τ)) * Complex.I) * (f
    τ : ℂ); have h1 : realFourier (fun τ ↦ f (-τ)) ω = ∫ τ : ℝ, g (-τ) := by
    simp only [realFourier, g, neg_neg]
  have h2 : (∫ τ : ℝ, g τ) = realFourier f (-ω) := integral_congr_ae (Filter.Eventually.of_forall
    fun τ ↦ by dsimp only [g]; congr 2; push_cast; ring)
  rw [h1, integral_neg_eq_self g volume, h2]
private lemma realFourier_eq_smul_bochnerFourier (f : ℝ → ℝ) (ω : ℝ) : realFourier f ω = ((2 *
    Real.pi) ^ ((1 : ℝ) / 2) : ℝ) • MeasureTheory.bochnerFourier (fun t : ℝ ↦ (f t : ℂ)) ω := by
  rw [realFourier, MeasureTheory.bochnerFourier_apply, Module.finrank_self, Nat.cast_one,
    smul_smul, ← Real.rpow_add (by positivity), show (1 : ℝ) / 2 + -(1 : ℝ) / 2 = 0 by ring,
    Real.rpow_zero, one_smul]; exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
    dsimp only; rw [RCLike.inner_apply, conj_trivial, Complex.ofReal_mul, smul_eq_mul])
private lemma realFourier_eq_smul_spectralDensity (f : ℝ → ℝ) (ω : ℝ) : realFourier f ω = (2 *
    Real.pi : ℝ) • MeasureTheory.spectralDensityTransform (fun t : ℝ ↦ (f t : ℂ)) ω := by
  rw [realFourier, MeasureTheory.spectralDensityTransform_apply, Module.finrank_self, Nat.cast_one,
    Real.rpow_neg_one, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]; exact
    integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
    dsimp only; congr 2; rw [RCLike.inner_apply, conj_trivial, mul_comm t ω, Complex.ofReal_mul])
private lemma continuous_realFourier {f : ℝ → ℝ} (hf : Integrable f volume) : Continuous
    (realFourier f) := by
  rw [funext (realFourier_eq_smul_spectralDensity f)]; exact
    (MeasureTheory.continuous_spectralDensityTransform (Complex.ofRealCLM.integrable_comp
    hf)).const_smul (2 * Real.pi : ℝ)
private lemma norm_realFourier_le {f : ℝ → ℝ} (ω : ℝ) : ‖realFourier f ω‖ ≤ ∫ t : ℝ, ‖f t‖ :=
    (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae
    (Filter.Eventually.of_forall
    fun t ↦ by dsimp only; rw [norm_mul, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
      Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real])))
private lemma memLp_realFourier_two {f : ℝ → ℝ} (hf₁ : Integrable f volume) (hf₂ : MemLp f 2
    volume) : MemLp (realFourier f) 2 volume := by
  rw [funext (realFourier_eq_smul_bochnerFourier f)]; exact ((Complex.ofRealCLM.integrable_comp
    hf₁).memLp_bochnerFourier_two (Complex.ofRealCLM.comp_memLp' hf₂)).const_smul ((2 * Real.pi) ^
    ((1 : ℝ) / 2) : ℝ)
/-! ### Part 1: Windowed $L^2$ spaces and matrix Fourier transforms -/
/-- Windowed observation Hilbert space $\mathbb{H}_o = L^2([t_1, t_2]; \mathbb{R})$. -/
abbrev WindowSpace (t₁ t₂ : ℝ) : Type := Lp ℝ 2 (volume.restrict (Set.Icc t₁ t₂))
/-- Complexification $K(\tau) \mapsto K(\tau)_{\mathbb{C}}$ of a real matrix kernel. -/
def realKernelToComplex {d : ℕ} (K : ℝ → Matrix (Fin d) (Fin d) ℝ) : ℝ → Matrix (Fin d) (Fin d) ℂ
    := fun τ ↦ (K τ).map Complex.ofReal
theorem realKernelToComplex_def {d : ℕ} (K : ℝ → Matrix (Fin d) (Fin d) ℝ) : realKernelToComplex K
    = fun τ ↦ (K τ).map Complex.ofReal := by rfl
@[simp] theorem realKernelToComplex_apply {d : ℕ} (K : ℝ → Matrix (Fin d) (Fin d) ℝ) (τ : ℝ) (i j :
    Fin d) : realKernelToComplex K τ i j = (K τ i j : ℂ) := by rfl
/-- Entrywise angular-frequency matrix Fourier transform $\widehat{K}_{ij}(\omega) =
\int_{\mathbb{R}} e^{-i\omega\tau} K(\tau)_{ij}\,d\tau$. -/
def matrixFourierTransform {d : ℕ} (K : ℝ → Matrix (Fin d) (Fin d) ℝ) (ω : ℝ) : Matrix (Fin d) (Fin
    d) ℂ := (2 * Real.pi : ℝ) • Matrix.spectralDensityTransform (realKernelToComplex K) ω
theorem matrixFourierTransform_def {d : ℕ} (K : ℝ → Matrix (Fin d) (Fin d) ℝ) :
    matrixFourierTransform K = fun ω ↦ (2 * Real.pi : ℝ) • Matrix.spectralDensityTransform
    (realKernelToComplex K) ω := by rfl
@[simp] theorem matrixFourierTransform_apply {d : ℕ} (K : ℝ → Matrix (Fin d) (Fin d) ℝ) (ω : ℝ) :
    matrixFourierTransform K ω = (2 * Real.pi : ℝ) • Matrix.spectralDensityTransform
    (realKernelToComplex K) ω := by rfl
/-- Explicit Bochner integral formula for entries of `matrixFourierTransform`. -/
theorem matrixFourierTransform_entry {d : ℕ} (K : ℝ → Matrix (Fin d) (Fin d) ℝ) (ω : ℝ) (i j : Fin
    d) : matrixFourierTransform K ω i j = ∫ τ : ℝ, Complex.exp (-(Complex.ofReal ω * Complex.ofReal
    τ) * Complex.I) * (K τ i j : ℂ) := by
  rw [matrixFourierTransform_apply, Matrix.smul_apply, Matrix.spectralDensityTransform_apply];
    exact (realFourier_eq_smul_spectralDensity (fun τ ↦ K τ i j) ω).symm
theorem matrixFourierTransform_neg_entry {d : ℕ} (K : ℝ → Matrix (Fin d) (Fin d) ℝ) (ω : ℝ) (i j :
    Fin d) : matrixFourierTransform K (-ω) i j = conj (matrixFourierTransform K ω i j) := by
  rw [matrixFourierTransform_entry, matrixFourierTransform_entry, ← realFourier, ← realFourier,
    realFourier_neg]
/-- Hermitian symmetry of `matrixFourierTransform K ω` when $K(-\tau)^\top = K(\tau)$. -/
theorem isHermitian_matrixFourierTransform {d : ℕ} {K : ℝ → Matrix (Fin d) (Fin d) ℝ} (hK : ∀ τ :
    ℝ, (K (-τ))ᵀ = K τ) (ω : ℝ) : (matrixFourierTransform K ω).IsHermitian := by
  ext i j; have hswap : (fun τ ↦ K τ j i) = fun τ ↦ K (-τ) i j :=
    funext fun τ ↦ by simpa [Matrix.transpose_apply] using congrArg (fun M ↦ M i j) (hK (-τ))
  rw [Matrix.conjTranspose_apply, RCLike.star_def, matrixFourierTransform_entry,
    matrixFourierTransform_entry, ← realFourier, ← realFourier, ← realFourier_neg, hswap,
    realFourier_comp_neg (fun τ ↦ K τ i j) (-ω), neg_neg]
private lemma continuous_matrixFourierTransform_entry {d : ℕ} {K : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hK : ∀ i j : Fin d, Integrable (fun τ ↦ K τ i j) volume) (i j : Fin d) : Continuous (fun ω ↦
    matrixFourierTransform K ω i j) := by
  rw [show (fun ω ↦ matrixFourierTransform K ω i j) = realFourier (fun τ ↦ K τ i j) from funext fun
    ω ↦ matrixFourierTransform_entry K ω i j]; exact continuous_realFourier (hK i j)
/-- Continuity of `matrixFourierTransform K` when every entry of `K` lies in $L^1(\mathbb{R})$. -/
theorem continuous_matrixFourierTransform {d : ℕ} {K : ℝ → Matrix (Fin d) (Fin d) ℝ} (hK : ∀ i j :
    Fin d, Integrable (fun τ ↦ K τ i j) volume) : Continuous (matrixFourierTransform K) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_matrixFourierTransform_entry hK i j
/-! ### Part 2: Wide-sense stationary processes and windowed restrictions -/
/-- A mean-zero $d$-variate wide-sense stationary second-order measurable process on $\mathbb{R}$
with integrable covariance kernel $K \in L^1(\mathbb{R}; \mathbb{R}^{d \times d})$. -/
structure WSSProcess (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) (d : ℕ) where
  /-- Ambient $d$-variate stochastic process $Z : \Omega \to \mathbb{R} \to \mathbb{R}^d$. -/
  proc : Ω → ℝ → Fin d → ℝ
  /-- Matrix-valued covariance kernel $K : \mathbb{R} \to \mathbb{R}^{d \times d}$. -/
  K : ℝ → Matrix (Fin d) (Fin d) ℝ
  /-- Joint measurability of each coordinate sample path $(\omega, t) \mapsto Z(\omega, t)_i$. -/
  jointly_measurable : ∀ i : Fin d, Measurable (fun p : Ω × ℝ ↦ proc p.1 p.2 i)
  /-- Square-integrability $Z(\cdot, t)_i \in L^2(\Omega, \mu)$ at every time $t \in \mathbb{R}$. -/
  memLp_two : ∀ (t : ℝ) (i : Fin d), MemLp (fun ω ↦ proc ω t i) 2 μ
  /-- Mean-zero condition $\int_\Omega Z(\omega, t)_i\,d\mu(\omega) = 0$. -/
  mean_zero : ∀ (t : ℝ) (i : Fin d), ∫ ω, proc ω t i ∂μ = 0
  /-- Translation-invariant second-moment identity $\mathbb{E}[Z(s)_i Z(t)_j] = K(s - t)_{ij}$. -/
  cov_eq : ∀ (s t : ℝ) (i j : Fin d), ∫ ω, proc ω s i * proc ω t j ∂μ = K (s - t) i j
  /-- Entrywise Lebesgue integrability of the covariance kernel on $\mathbb{R}$. -/
  integrable_K : ∀ i j : Fin d, Integrable (fun τ ↦ K τ i j) volume
section WSS
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}
/-- Transpose-reflection symmetry $K(-\tau)^\top = K(\tau)$ of a wide-sense stationary process. -/
theorem WSSProcess.transpose_neg (Z : WSSProcess Ω μ d) (τ : ℝ) : (Z.K (-τ))ᵀ = Z.K τ := by
  ext i j; rw [Matrix.transpose_apply]; have h1 := Z.cov_eq 0 τ j i; have h2 := Z.cov_eq τ 0 i j;
    rw [zero_sub] at h1; rw [sub_zero] at h2; rw [← h1, ← h2]; exact integral_congr_ae
    (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
/-- Hermitian symmetry of `matrixFourierTransform Z.K ω` for any `Z : WSSProcess Ω μ d`. -/
theorem WSSProcess.isHermitian_matrixFourierTransform (Z : WSSProcess Ω μ d) (ω : ℝ) :
    (matrixFourierTransform Z.K ω).IsHermitian :=
    Papers.arxiv_2602_03330.isHermitian_matrixFourierTransform Z.transpose_neg ω
private lemma aestronglyMeasurable_of_forall_inner {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [CompleteSpace U] [TopologicalSpace.SeparableSpace U] {u : Ω → U} (hu :
    ∀ g : U, AEStronglyMeasurable (fun ω ↦ ⟪g, u ω⟫_ℝ) μ) : AEStronglyMeasurable u μ := by
  classical
  obtain ⟨κ, b, -⟩ := exists_hilbertBasis ℝ U; have : Countable κ :=
    Pairwise.countable_of_isOpen_disjoint (s := fun k : κ ↦ Metric.ball (b k) (1 / 2)) (fun i j hij
    ↦ Set.disjoint_left.mpr fun x hxi hxj ↦ by
        have hsq : ‖b i - b j‖ ^ 2 = 2 := by
          rw [norm_sub_sq_real, b.orthonormal.1 i, b.orthonormal.1 j, b.orthonormal.2 hij]; ring
        have hlt : ‖b i - b j‖ < 1 := by
          rw [← dist_eq_norm]; linarith [dist_triangle_left (b i) (b j) x, Metric.mem_ball.mp hxi,
            Metric.mem_ball.mp hxj]
        nlinarith [norm_nonneg (b i - b j)])
    (fun _ ↦ Metric.isOpen_ball) (fun _ ↦ Metric.nonempty_ball.mpr (by norm_num))
  by_cases hne : Nonempty κ
  · obtain ⟨f, hf⟩ := exists_surjective_nat κ
    let idx : κ → ℕ := fun a ↦ Classical.choose (hf a); let F : ℕ → Finset κ := fun m ↦
      (Finset.range m).image f; have hF : Tendsto F atTop atTop := tendsto_atTop.mpr fun s ↦
      eventually_atTop.mpr ⟨s.sup idx + 1, fun m hm a ha ↦ Finset.mem_image.mpr ⟨idx a,
      Finset.mem_range.mpr ((Nat.lt_succ_of_le (Finset.le_sup ha)).trans_le hm),
      Classical.choose_spec (hf a)⟩⟩; exact aestronglyMeasurable_of_tendsto_ae atTop (fun m ↦
      Finset.aestronglyMeasurable_fun_sum (F m) fun k _ ↦ (hu (b k)).smul_const (b k))
      (Filter.Eventually.of_forall fun ω ↦ (b.hasSum_repr (u ω) |>.congr_fun
      fun k ↦ by rw [b.repr_apply_apply]).comp hF)
  · have : IsEmpty κ := not_nonempty_iff.mp hne
    rw [show u = 0 by ext ω; simpa using (b.hasSum_repr (u ω)).tsum_eq.symm]
    exact aestronglyMeasurable_zero
private lemma variance_proc_eq (Z : WSSProcess Ω μ d) (t : ℝ) (i : Fin d) :
    ∫ ω, (Z.proc ω t i) ^ 2 ∂μ = Z.K 0 i i := by simpa only [sub_self, sq] using Z.cov_eq t t i i
private lemma lintegral_slice_sq_lt_top [SigmaFinite μ] (Z : WSSProcess Ω μ d) (t₁ t₂ : ℝ) (i : Fin
    d) : (∫⁻ ω, (∫⁻ t, ‖Z.proc ω t i‖ₑ ^ 2 ∂(volume.restrict (Set.Icc t₁ t₂))) ∂μ) < ⊤ := by
  set ν := volume.restrict (Set.Icc t₁ t₂); have hmeas := Z.jointly_measurable i; have hpt (t : ℝ)
    : ∫⁻ ω, ‖Z.proc ω t i‖ₑ ^ 2 ∂μ = ENNReal.ofReal (Z.K 0 i i) := by
    rw [show (∫⁻ ω, ‖Z.proc ω t i‖ₑ ^ 2 ∂μ) = ∫⁻ ω, ENNReal.ofReal ((Z.proc ω t i) ^ 2) ∂μ from
      lintegral_congr fun _ ↦ by
        rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs],
      ← ofReal_integral_eq_lintegral_ofReal (Z.memLp_two t i).integrable_sq
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _), variance_proc_eq]
  rw [← lintegral_prod _ (hmeas.eNorm.pow_const 2).aemeasurable, lintegral_prod_symm _
    (hmeas.eNorm.pow_const 2).aemeasurable]; simp_rw [hpt]; rw [lintegral_const]; exact
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν Set.univ)
private def sliceCoord (proc : Ω → ℝ → Fin d → ℝ) (t₁ t₂ : ℝ) (i : Fin d) (ω : Ω) :
    WindowSpace t₁ t₂ := by
  classical
  exact if h : MemLp (fun t ↦ proc ω t i) 2 (volume.restrict (Set.Icc t₁ t₂)) then
    h.toLp (fun t ↦ proc ω t i) else 0
private lemma sliceCoord_ae_eq_toLp [SigmaFinite μ] (Z : WSSProcess Ω μ d) (t₁ t₂ : ℝ) (i : Fin d)
    : ∀ᵐ ω ∂μ, ∃ h : MemLp (fun t ↦ Z.proc ω t i) 2 (volume.restrict (Set.Icc t₁ t₂)), sliceCoord
    Z.proc t₁ t₂ i ω = h.toLp (fun t ↦ Z.proc ω t i) := by
  set ν := volume.restrict (Set.Icc t₁ t₂); have hmeas := Z.jointly_measurable i
  filter_upwards [ae_lt_top (hmeas.eNorm.pow_const 2).lintegral_prod_right'
    (lintegral_slice_sq_lt_top Z t₁ t₂ i).ne] with ω hω
  have hmω : AEStronglyMeasurable (fun t ↦ Z.proc ω t i) ν := (hmeas.comp
    measurable_prodMk_left).aestronglyMeasurable; have hmem : MemLp (fun t ↦ Z.proc ω t i) 2 ν :=
    by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hmω,
      ENNReal.toReal_ofNat, show (∫⁻ t, ‖Z.proc ω t i‖ₑ ^ (2 : ℝ) ∂ν) = ∫⁻ t, ‖Z.proc ω t i‖ₑ ^ 2
      ∂ν from lintegral_congr fun _ ↦ by norm_cast]; exact ENNReal.rpow_lt_top_of_nonneg
      (by positivity) hω.ne
  refine ⟨hmem, ?_⟩; dsimp only [sliceCoord]; split_ifs with h <;> [rfl; exact absurd hmem h]
private lemma memLp_sliceCoord [SigmaFinite μ] (Z : WSSProcess Ω μ d) (t₁ t₂ : ℝ) (i : Fin d) :
    MemLp (sliceCoord Z.proc t₁ t₂ i) 2 μ := by
  set ν := volume.restrict (Set.Icc t₁ t₂); have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩;
    have : SecondCountableTopology (WindowSpace t₁ t₂) := inferInstance; have :
    TopologicalSpace.SeparableSpace (WindowSpace t₁ t₂) := inferInstance; have hasm :
    AEStronglyMeasurable (sliceCoord Z.proc t₁ t₂ i) μ := aestronglyMeasurable_of_forall_inner fun
    g ↦ by
      have hprod : AEStronglyMeasurable (fun p : Ω × ℝ ↦ g p.2 * Z.proc p.1 p.2 i) (μ.prod ν) :=
        (Lp.aestronglyMeasurable g).comp_snd.mul (Z.jointly_measurable i).aestronglyMeasurable;
        refine hprod.integral_prod_right'.congr ((sliceCoord_ae_eq_toLp Z t₁ t₂ i).mono fun ω ⟨hω,
        heq⟩ ↦ ?_)
      dsimp only; rw [heq, L2.inner_def]; exact integral_congr_ae (hω.coeFn_toLp.mono fun t ht ↦ by
        dsimp only; rw [ht, RCLike.inner_apply, conj_trivial, mul_comm])
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hasm,
    ENNReal.toReal_ofNat]; have hnorm_ae : ∀ᵐ ω ∂μ, ‖sliceCoord Z.proc t₁ t₂ i ω‖ₑ ^ (2 : ℝ) = ∫⁻
    t, ‖Z.proc ω t i‖ₑ ^ 2 ∂ν := by
    filter_upwards [sliceCoord_ae_eq_toLp Z t₁ t₂ i] with ω ⟨hω, heq⟩
    rw [heq, Lp.eNorm_toLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hω.aestronglyMeasurable, ENNReal.toReal_ofNat, ← ENNReal.rpow_mul,
      show (1 : ℝ) / 2 * 2 = 1 by norm_num, ENNReal.rpow_one]; exact lintegral_congr
      fun _ ↦ by norm_cast
  rw [lintegral_congr_ae hnorm_ae]; exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
    (lintegral_slice_sq_lt_top Z t₁ t₂ i).ne
private lemma memLp_sliceVec [SigmaFinite μ] (Z : WSSProcess Ω μ d) (t₁ t₂ : ℝ) : MemLp (fun ω ↦
    WithLp.toLp 2 (fun i : Fin d ↦ sliceCoord Z.proc t₁ t₂ i ω)) 2 μ := by
  rw [show (fun ω ↦ WithLp.toLp 2 (fun i : Fin d ↦ sliceCoord Z.proc t₁ t₂ i ω)) = fun ω ↦ ∑ i :
    Fin d, coordEmbed (WindowSpace t₁ t₂) d i (sliceCoord Z.proc t₁ t₂ i ω) from funext
    fun ω ↦ by simpa [coordProj_apply] using (sum_coordEmbed_coordProj (WindowSpace t₁ t₂) d
    (WithLp.toLp 2 fun i ↦ sliceCoord Z.proc t₁ t₂ i ω)).symm]; have hsum_mem (s : Finset (Fin d))
    : MemLp (fun ω ↦ ∑ i ∈ s, coordEmbed (WindowSpace t₁ t₂) d i (sliceCoord Z.proc t₁ t₂ i ω)) 2 μ
    := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]; exact ((coordEmbed (WindowSpace t₁ t₂) d a).comp_memLp'
        (memLp_sliceCoord Z t₁ t₂ a)).add ih
  exact hsum_mem Finset.univ
/-- Restriction of a $d$-variate wide-sense stationary process `Z` to $[t_1, t_2]$. -/
def restrictWSS [SigmaFinite μ] (Z : WSSProcess Ω μ d) (t₁ t₂ : ℝ) : SourceSpace Ω (WindowSpace t₁
    t₂) μ d := (memLp_sliceVec Z t₁ t₂).toLp (fun ω ↦ WithLp.toLp 2 fun i ↦ sliceCoord Z.proc t₁ t₂
    i ω)
/-- Almost-everywhere coordinate sample-path characterization of `restrictWSS Z t₁ t₂`. -/
theorem restrictWSS_ae_coord [SigmaFinite μ] (Z : WSSProcess Ω μ d) (t₁ t₂ : ℝ) (i : Fin d) : ∀ᵐ ω
    ∂μ, (restrictWSS Z t₁ t₂ ω i : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc t₁ t₂)] fun t ↦ Z.proc ω t i
    := by
  filter_upwards [(memLp_sliceVec Z t₁ t₂).coeFn_toLp, sliceCoord_ae_eq_toLp Z t₁ t₂ i] with ω hvec
    ⟨hω, hslice⟩
  rw [show restrictWSS Z t₁ t₂ ω i = hω.toLp (fun t ↦ Z.proc ω t i) by
    simpa only [restrictWSS, hvec, WithLp.ofLp_toLp] using hslice]
  exact hω.coeFn_toLp
/-- Fubini double-integral formula for the covariance quadratic form of `restrictWSS Z t₁ t₂`. -/
theorem inner_covOp_restrictWSS_eq_double_integral [SigmaFinite μ] (Z : WSSProcess Ω μ d) (t₁ t₂ :
    ℝ) (g : WithLp 2 (Fin d → WindowSpace t₁ t₂)) : ⟪g, MeasureTheory.covOp μ (restrictWSS Z t₁ t₂)
    g⟫_ℝ = ∑ i : Fin d, ∑ j : Fin d, ∫ s in Set.Icc t₁ t₂, ∫ t in Set.Icc t₁ t₂, g i s * Z.K (s -
    t) i j * g j t := by
  set ν := volume.restrict (Set.Icc t₁ t₂); rw [MeasureTheory.inner_covOp_self]; have hae_coord :
    ∀ᵐ ω ∂μ, ∀ i : Fin d, ⟪g i, restrictWSS Z t₁ t₂ ω i⟫_ℝ = ∫ s, g i s * Z.proc ω s i ∂ν := by
    rw [ae_all_iff]; intro i; filter_upwards [restrictWSS_ae_coord Z t₁ t₂ i] with ω hω
    rw [L2.inner_def]; exact integral_congr_ae (hω.mono fun s hs ↦ by
      dsimp only; rw [hs, RCLike.inner_apply, conj_trivial, mul_comm])
  have hsq_ae : (fun ω ↦ ⟪g, restrictWSS Z t₁ t₂ ω⟫_ℝ ^ 2) =ᵐ[μ] fun ω ↦ ∑ i : Fin d, ∑ j : Fin d,
    (∫ s, g i s * Z.proc ω s i ∂ν) * (∫ t, g j t * Z.proc ω t j ∂ν) := hae_coord.mono fun ω hω ↦ by
      dsimp only; rw [PiLp.inner_apply, sq, Finset.sum_mul]; exact Finset.sum_congr rfl
        fun i _ ↦ by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hω i, hω j]
  rw [integral_congr_ae hsq_ae]; have hterm_int (i j : Fin d) : Integrable (fun ω ↦ (∫ s, g i s *
    Z.proc ω s i ∂ν) * (∫ t, g j t * Z.proc ω t j ∂ν)) μ := by
    have hL (k : Fin d) : MemLp (fun ω ↦ ∫ s, g k s * Z.proc ω s k ∂ν) 2 μ := (((innerSL ℝ (g
      k)).comp (coordProj (WindowSpace t₁ t₂) d k)).comp_memLp' (Lp.memLp (restrictWSS Z t₁
      t₂))).ae_eq (hae_coord.mono fun ω hω ↦ by simpa using hω k); exact (hL i).integrable_mul (hL
      j)
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
    hterm_int i j]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hterm_int i j]; refine Finset.sum_congr rfl
    fun j _ ↦ ?_
  let H : (ℝ × ℝ) × Ω → ℝ := fun q ↦ (g i q.1.1 * Z.proc q.2 q.1.1 i) * (g j q.1.2 * Z.proc q.2
    q.1.2 j); have hH_asm : AEStronglyMeasurable H ((ν.prod ν).prod μ) :=
    ((((Lp.aestronglyMeasurable (g i)).comp_fst).comp_fst).mul ((Z.jointly_measurable i).comp
    (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).aestronglyMeasurable).mul
    ((((Lp.aestronglyMeasurable (g j)).comp_snd).comp_fst).mul ((Z.jointly_measurable j).comp
    (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).aestronglyMeasurable); have
    hH_slice (p : ℝ × ℝ) : Integrable (fun ω ↦ H (p, ω)) μ := by
    rw [show (fun ω ↦ H (p, ω)) = fun ω ↦ (g i p.1 * g j p.2) * (Z.proc ω p.1 i * Z.proc ω p.2 j)
      from funext fun _ ↦ by dsimp only [H]; ring]; exact ((Z.memLp_two p.1 i).integrable_mul
      (Z.memLp_two p.2 j)).const_mul _
  have hH_int : Integrable H ((ν.prod ν).prod μ) := by
    rw [integrable_prod_iff hH_asm]; refine ⟨Filter.Eventually.of_forall hH_slice, ?_⟩
    set C : ℝ := Z.K 0 i i + Z.K 0 j j; refine Integrable.mono' ((((Lp.memLp (g i)).integrable
      one_le_two).norm.mul_prod ((Lp.memLp (g j)).integrable one_le_two).norm).mul_const C)
      hH_asm.norm.integral_prod_right' (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]; have hadd_sq : Integrable
      (fun ω ↦ (Z.proc ω p.1 i) ^ 2 + (Z.proc ω p.2 j) ^ 2) μ := (Z.memLp_two p.1
      i).integrable_sq.add (Z.memLp_two p.2 j).integrable_sq; refine (integral_mono (hH_slice
      p).norm (hadd_sq.const_mul (‖g i p.1‖ * ‖g j p.2‖)) fun ω ↦ ?_).trans_eq ?_
    · dsimp only [H]; rw [norm_mul, norm_mul, norm_mul, Real.norm_eq_abs (Z.proc ω p.1 i),
      Real.norm_eq_abs (Z.proc ω p.2 j)]
      have hab : |Z.proc ω p.1 i| * |Z.proc ω p.2 j| ≤ (Z.proc ω p.1 i) ^ 2 + (Z.proc ω p.2 j) ^ 2
        := by
        nlinarith [sq_nonneg (|Z.proc ω p.1 i| - |Z.proc ω p.2 j|), sq_abs (Z.proc ω p.1 i), sq_abs
          (Z.proc ω p.2 j)]
      exact (by ring : ‖g i p.1‖ * |Z.proc ω p.1 i| * (‖g j p.2‖ * |Z.proc ω p.2 j|) =
        (‖g i p.1‖ * ‖g j p.2‖) * (|Z.proc ω p.1 i| * |Z.proc ω p.2 j|)).trans_le
        (mul_le_mul_of_nonneg_left hab (by positivity))
    · rw [integral_const_mul, integral_add (Z.memLp_two p.1 i).integrable_sq (Z.memLp_two p.2
      j).integrable_sq, variance_proc_eq, variance_proc_eq]
  have h_left : ∫ q, H q ∂((ν.prod ν).prod μ) = ∫ ω, (∫ s, g i s * Z.proc ω s i ∂ν) * (∫ t, g j t *
    Z.proc ω t j ∂ν) ∂μ := by
    rw [integral_prod_symm _ hH_int]; exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
      integral_prod_mul (fun s ↦ g i s * Z.proc ω s i) (fun t ↦ g j t * Z.proc ω t j))
  have h_right : ∫ q, H q ∂((ν.prod ν).prod μ) = ∫ s, ∫ t, g i s * Z.K (s - t) i j * g j t ∂ν ∂ν :=
    by
    rw [integral_prod _ hH_int]; have hinner (p : ℝ × ℝ) : ∫ ω, H (p, ω) ∂μ = g i p.1 * Z.K (p.1 -
      p.2) i j * g j p.2 := by
      rcases p with ⟨s, t⟩; rw [show (fun ω ↦ H ((s, t), ω)) = fun ω ↦ (g i s * g j t) * (Z.proc ω
        s i * Z.proc ω t j) from funext fun _ ↦ by dsimp only [H]; ring, integral_const_mul,
        Z.cov_eq s t i j]; ring
    have hprod_int : Integrable (fun p : ℝ × ℝ ↦ g i p.1 * Z.K (p.1 - p.2) i j * g j p.2)
        (ν.prod ν) := by simpa only [hinner] using hH_int.integral_prod_left
    simp_rw [hinner]; exact integral_prod _ hprod_int
  linarith
/-! ### Part 3: Plancherel quadratic-form identity and fixed-window sufficiency -/
/-- Zero-extension of $u \in L^2([t_1, t_2]; \mathbb{R})$ to $\mathbb{R}$. -/
def zeroExtendWindow {t₁ t₂ : ℝ} (u : WindowSpace t₁ t₂) : ℝ → ℝ := (Set.Icc t₁ t₂).indicator (u :
    ℝ → ℝ)
theorem zeroExtendWindow_def {t₁ t₂ : ℝ} (u : WindowSpace t₁ t₂) : zeroExtendWindow u = (Set.Icc t₁
    t₂).indicator (u : ℝ → ℝ) := by rfl
@[simp] theorem zeroExtendWindow_apply {t₁ t₂ : ℝ} (u : WindowSpace t₁ t₂) (t : ℝ) :
    zeroExtendWindow u t = (Set.Icc t₁ t₂).indicator (u : ℝ → ℝ) t := by rfl
theorem memLp_zeroExtendWindow_two {t₁ t₂ : ℝ} (u : WindowSpace t₁ t₂) : MemLp (zeroExtendWindow u)
    2 volume := by
  rw [zeroExtendWindow_def, memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet];
    exact Lp.memLp u
theorem integrable_zeroExtendWindow {t₁ t₂ : ℝ} (u : WindowSpace t₁ t₂) : Integrable
    (zeroExtendWindow u) volume := by
  rw [← memLp_one_iff_integrable, zeroExtendWindow_def, memLp_indicator_iff_restrict
    measurableSet_Icc.nullMeasurableSet]; exact (Lp.memLp u).mono_exponent one_le_two
/-- Scalar Fourier transform $\widehat{u}(\omega) = \int_{t_1}^{t_2} e^{-i\omega t} u(t)\,dt$. -/
def windowFourier {t₁ t₂ : ℝ} (u : WindowSpace t₁ t₂) (ω : ℝ) : ℂ := ∫ t : ℝ, Complex.exp
    (-(Complex.ofReal ω * Complex.ofReal t) * Complex.I) * (zeroExtendWindow u t : ℂ)
theorem windowFourier_def {t₁ t₂ : ℝ} (u : WindowSpace t₁ t₂) : windowFourier u = fun ω ↦ ∫ t : ℝ,
    Complex.exp (-(Complex.ofReal ω * Complex.ofReal t) * Complex.I) * (zeroExtendWindow u t : ℂ)
    := by rfl
@[simp] theorem windowFourier_apply {t₁ t₂ : ℝ} (u : WindowSpace t₁ t₂) (ω : ℝ) : windowFourier u ω
    = ∫ t : ℝ, Complex.exp (-(Complex.ofReal ω * Complex.ofReal t) * Complex.I) * (zeroExtendWindow
    u t : ℂ) := by rfl
/-- Coordinatewise vector Fourier transform $\widehat{g}(\omega) \in \mathbb{C}^d$. -/
def vecWindowFourier {t₁ t₂ : ℝ} (g : WithLp 2 (Fin d → WindowSpace t₁ t₂)) (ω : ℝ) : Fin d → ℂ :=
    fun i ↦ windowFourier (g i) ω
theorem vecWindowFourier_def {t₁ t₂ : ℝ} (g : WithLp 2 (Fin d → WindowSpace t₁ t₂)) :
    vecWindowFourier g = fun ω i ↦ windowFourier (g i) ω := by rfl
@[simp] theorem vecWindowFourier_apply {t₁ t₂ : ℝ} (g : WithLp 2 (Fin d → WindowSpace t₁ t₂)) (ω :
    ℝ) (i : Fin d) : vecWindowFourier g ω i = windowFourier (g i) ω := by rfl
private lemma integrable_re_quad {a m b : ℝ → ℂ} {C : ℝ} (ha : MemLp a 2 volume) (hm :
    AEStronglyMeasurable m volume) (hb : MemLp b 2 volume) (hle : ∀ ω, ‖m ω‖ ≤ C) : Integrable (fun
    ω : ℝ ↦ RCLike.re (conj (a ω) * m ω * b ω)) volume := Integrable.mono' ((ha.norm.integrable_mul
    hb.norm).const_mul C) (RCLike.reCLM.continuous.comp_aestronglyMeasurable
    (((Complex.conjCLE.continuous.comp_aestronglyMeasurable ha.aestronglyMeasurable).mul hm).mul
    hb.aestronglyMeasurable)) (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, RCLike.re_eq_complex_re]; refine (Complex.abs_re_le_norm _).trans ?_;
        rw [norm_mul, norm_mul, RCLike.norm_conj]
      exact (by ring : ‖a ω‖ * ‖m ω‖ * ‖b ω‖ = ‖m ω‖ * (‖a ω‖ * ‖b ω‖)).trans_le
        (mul_le_mul_of_nonneg_right (hle ω) (by positivity)))
private lemma integral_quadRe_eq_sum {A : ℝ → Matrix (Fin d) (Fin d) ℂ} {v : ℝ → Fin d → ℂ} {B :
    Fin d → Fin d → ℝ} (hA_meas : ∀ i j, AEStronglyMeasurable (fun ω ↦ A ω i j) volume) (hA_le : ∀
    ω i j, ‖A ω i j‖ ≤ B i j) (hv : ∀ i, MemLp (fun ω ↦ v ω i) 2 volume) : Integrable (fun ω ↦
    RCLike.re (star (v ω) ⬝ᵥ (A ω *ᵥ v ω))) volume ∧ (∫ ω, RCLike.re (star (v ω) ⬝ᵥ (A ω *ᵥ v ω)))
    = ∑ i : Fin d, ∑ j : Fin d, ∫ ω, RCLike.re (conj (v ω i) * A ω i j * v ω j) := by
  have hpt (ω : ℝ) : RCLike.re (star (v ω) ⬝ᵥ (A ω *ᵥ v ω)) = ∑ i : Fin d, ∑ j : Fin d, RCLike.re
    (conj (v ω i) * A ω i j * v ω j) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, Finset.mul_sum, ←
      mul_assoc, map_sum]
  have hint (i j : Fin d) := integrable_re_quad (hv i) (hA_meas i j) (hv j) (fun ω ↦ hA_le ω i j);
    simp_rw [hpt]; refine ⟨integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum
    Finset.univ fun j _ ↦ hint i j, ?_⟩
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
    hint i j]; exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum Finset.univ fun j _ ↦
    hint i j
private lemma bochnerFourier_convolution_real {κ f : ℝ → ℝ} (hκ : Integrable κ volume) (hf :
    Integrable f volume) (ω : ℝ) : MeasureTheory.bochnerFourier (fun x : ℝ ↦ ((κ ⋆ f) x : ℂ)) ω =
    realFourier κ ω * MeasureTheory.bochnerFourier (fun x : ℝ ↦ (f x : ℂ)) ω := by
  have hconv : (fun x : ℝ ↦ ((κ ⋆ f) x : ℂ)) = (fun x : ℝ ↦ (κ x : ℂ)) ⋆[ContinuousLinearMap.mul ℂ
    ℂ] (fun x : ℝ ↦ (f x : ℂ)) := by
    ext x; simp only [convolution_def, ContinuousLinearMap.lsmul_apply,
      ContinuousLinearMap.mul_apply', smul_eq_mul, ← integral_complex_ofReal]; congr 1; ext y;
      exact Complex.ofReal_mul (κ y) (f (x - y))
  have hκC : Integrable (fun x : ℝ ↦ (κ x : ℂ)) volume := Complex.ofRealCLM.integrable_comp hκ;
    have hfC : Integrable (fun x : ℝ ↦ (f x : ℂ)) volume := Complex.ofRealCLM.integrable_comp hf;
    rw [MeasureTheory.bochnerFourier_eq_smul_fourier, MeasureTheory.bochnerFourier_eq_smul_fourier,
    hconv, Real.fourier_mul_convolution_eq hκC hfC ((2 * Real.pi)⁻¹ • ω)]; have hκ_eq : realFourier
    κ ω = 𝓕 (fun τ : ℝ ↦ (κ τ : ℂ)) ((2 * Real.pi)⁻¹ • ω) := by
    rw [realFourier, Real.fourier_eq']; refine integral_congr_ae (Filter.Eventually.of_forall fun τ
      ↦ ?_); dsimp only; rw [smul_eq_mul]; congr 2; rw [RCLike.inner_apply, conj_trivial,
      smul_eq_mul]; have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    rw [show (-2 * Real.pi * ((2 * Real.pi)⁻¹ * ω * τ) : ℝ) = -(ω * τ) by field_simp [hpi],
      Complex.ofReal_neg, Complex.ofReal_mul]
  rw [hκ_eq, Complex.real_smul, Complex.real_smul]; ring
private lemma realFourier_convolution {f g : ℝ → ℝ} (hf : Integrable f volume) (hg : Integrable g
    volume) (ω : ℝ) : realFourier (f ⋆ g) ω = realFourier f ω * realFourier g ω := by
  rw [realFourier_eq_smul_bochnerFourier, bochnerFourier_convolution_real hf hg ω,
    realFourier_eq_smul_bochnerFourier g ω, Complex.real_smul, Complex.real_smul]; ring
private lemma integrable_inner_l2 {u v : ℝ → ℂ} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    Integrable (fun x : ℝ ↦ ⟪u x, v x⟫_ℂ) volume := Integrable.mono' (hu.norm.integrable_mul
    hv.norm) ((continuous_inner (𝕜 := ℂ)).comp_aestronglyMeasurable (hu.aestronglyMeasurable.prodMk
    hv.aestronglyMeasurable)) (Filter.Eventually.of_forall fun _ ↦ norm_inner_le_norm _ _)
private lemma plancherel_bilinear_real_line {κ G F : ℝ → ℝ} (hκ : Integrable κ volume) (hG₁ :
    Integrable G volume) (hG₂ : MemLp G 2 volume) (hF₁ : Integrable F volume) (hF₂ : MemLp F 2
    volume) : (∫ s : ℝ, G s * (κ ⋆ F) s) = (2 * Real.pi)⁻¹ * ∫ ω : ℝ, RCLike.re (conj (realFourier
    G ω) * realFourier κ ω * realFourier F ω) := by
  have hconv₁ := memLp_one_iff_integrable.mp (memLp_conv_l1 hκ (memLp_one_iff_integrable.mpr hF₁)
    le_rfl); let Gc : ℝ → ℂ := fun x ↦ (G x : ℂ); let Hc : ℝ → ℂ := fun x ↦ ((κ ⋆ F) x : ℂ); have
    hGc₁ : Integrable Gc volume := Complex.ofRealCLM.integrable_comp hG₁; have hGc₂ : MemLp Gc 2
    volume := Complex.ofRealCLM.comp_memLp' hG₂; have hHc₁ : Integrable Hc volume :=
    Complex.ofRealCLM.integrable_comp hconv₁; have hHc₂ : MemLp Hc 2 volume :=
    Complex.ofRealCLM.comp_memLp' (memLp_conv_l1 hκ hF₂ one_le_two); have hre := congrArg RCLike.re
    (MeasureTheory.Integrable.integral_inner_bochnerFourier_eq hGc₁ hGc₂ hHc₁ hHc₂); rw [←
    integral_re (integrable_inner_l2 (hGc₁.memLp_bochnerFourier_two hGc₂)
    (hHc₁.memLp_bochnerFourier_two hHc₂)), ← integral_re (integrable_inner_l2 hGc₂ hHc₂)] at hre;
    have hre_rhs : (∫ x : ℝ, RCLike.re ⟪Gc x, Hc x⟫_ℂ) = ∫ s : ℝ, G s * (κ ⋆ F) s :=
    integral_congr_ae (Filter.Eventually.of_forall fun s ↦ by
      dsimp only [Gc, Hc]; rw [RCLike.inner_apply, Complex.conj_ofReal, mul_comm, ←
        Complex.ofReal_mul]; simp)
  rw [← hre_rhs, ← hre, ← integral_const_mul]; refine integral_congr_ae
    (Filter.Eventually.of_forall fun ω ↦ ?_); dsimp only; have hcC : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
    ((((2 * Real.pi) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * (((2 * Real.pi) ^ ((1 : ℝ) / 2) : ℝ) : ℂ)) = 1 :=
    by
    norm_cast; rw [← Real.rpow_add (by positivity), show (1 : ℝ) / 2 + (1 : ℝ) / 2 = 1 by ring,
      Real.rpow_one, inv_mul_cancel₀ (by positivity)]
  have hcomplex : ⟪MeasureTheory.bochnerFourier Gc ω, MeasureTheory.bochnerFourier Hc ω⟫_ℂ = ((2 *
    Real.pi)⁻¹ : ℝ) • (conj (realFourier G ω) * realFourier κ ω * realFourier F ω) := by
    dsimp only [Gc, Hc]; rw [bochnerFourier_convolution_real hκ hF₁ ω, RCLike.inner_apply,
      realFourier_eq_smul_bochnerFourier G ω, realFourier_eq_smul_bochnerFourier F ω,
      Complex.real_smul, Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal]
    linear_combination -(conj (MeasureTheory.bochnerFourier (fun t : ℝ ↦ (G t : ℂ)) ω) *
      realFourier κ ω * MeasureTheory.bochnerFourier (fun t : ℝ ↦ (F t : ℂ)) ω) * hcC
  rw [hcomplex]; simp [Complex.real_smul]
theorem integrable_spectralQuadraticForm {t₁ t₂ : ℝ} {K : ℝ → Matrix (Fin d) (Fin d) ℝ} (hK : ∀ i j
    : Fin d, Integrable (fun τ ↦ K τ i j) volume) (g : WithLp 2 (Fin d → WindowSpace t₁ t₂)) :
    Integrable (fun ω : ℝ ↦ RCLike.re (star (vecWindowFourier g ω) ⬝ᵥ (matrixFourierTransform K ω
    *ᵥ vecWindowFourier g ω))) volume := (integral_quadRe_eq_sum (fun i j ↦
    (continuous_matrixFourierTransform_entry hK i j).aestronglyMeasurable)
    (fun ω i j ↦ by rw [matrixFourierTransform_entry, ← realFourier]; exact norm_realFourier_le ω)
    (fun i ↦ memLp_realFourier_two (integrable_zeroExtendWindow (g i)) (memLp_zeroExtendWindow_two
      (g i)))).1
/-- **Plancherel quadratic-form identity** for wide-sense stationary restrictions on $[t_1, t_2]$.
-/
theorem inner_covOp_restrictWSS_eq_spectral [SigmaFinite μ] (Z : WSSProcess Ω μ d) (t₁ t₂ : ℝ) (g :
    WithLp 2 (Fin d → WindowSpace t₁ t₂)) : ⟪g, MeasureTheory.covOp μ (restrictWSS Z t₁ t₂) g⟫_ℝ =
    (2 * Real.pi)⁻¹ * ∫ ω : ℝ, RCLike.re (star (vecWindowFourier g ω) ⬝ᵥ (matrixFourierTransform
    Z.K ω *ᵥ vecWindowFourier g ω)) := by
  have hspec := (integral_quadRe_eq_sum (v := vecWindowFourier g) (fun i j ↦
    (continuous_matrixFourierTransform_entry Z.integrable_K i j).aestronglyMeasurable)
    (fun ω i j ↦ by rw [matrixFourierTransform_entry, ← realFourier]; exact norm_realFourier_le ω)
    (fun i ↦ memLp_realFourier_two (integrable_zeroExtendWindow (g i)) (memLp_zeroExtendWindow_two
      (g i)))).2
  rw [inner_covOp_restrictWSS_eq_double_integral, hspec, Finset.mul_sum]; refine Finset.sum_congr
    rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hinner (s : ℝ) : ((fun τ ↦ Z.K τ i j) ⋆ zeroExtendWindow (g j)) s = ∫ t in Set.Icc t₁ t₂,
    Z.K (s - t) i j * g j t := by
    rw [convolution_lsmul_swap]; simp only [smul_eq_mul, zeroExtendWindow_apply]; rw [show (fun t :
      ℝ ↦ Z.K (s - t) i j * (Set.Icc t₁ t₂).indicator (g j) t) = (Set.Icc t₁ t₂).indicator (fun t ↦
      Z.K (s - t) i j * g j t) from funext fun t ↦ by
        by_cases ht : t ∈ Set.Icc t₁ t₂ <;> simp [ht], integral_indicator measurableSet_Icc]
  have hconv_eq : (∫ s in Set.Icc t₁ t₂, ∫ t in Set.Icc t₁ t₂, g i s * Z.K (s - t) i j * g j t) = ∫
    s : ℝ, zeroExtendWindow (g i) s * ((fun τ ↦ Z.K τ i j) ⋆ zeroExtendWindow (g j)) s := by
    simp_rw [hinner, zeroExtendWindow_apply]; rw [show (fun s : ℝ ↦ (Set.Icc t₁ t₂).indicator (g i)
      s * ∫ t in Set.Icc t₁ t₂, Z.K (s - t) i j * g j t) = (Set.Icc t₁ t₂).indicator (fun s ↦ g i s
      * ∫ t in Set.Icc t₁ t₂, Z.K (s - t) i j * g j t)
      from funext fun s ↦ by by_cases hs : s ∈ Set.Icc t₁ t₂ <;> simp [hs],
      integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_); dsimp only; rw [←
      integral_const_mul]; exact integral_congr_ae (Filter.Eventually.of_forall
      fun _ ↦ by dsimp only; ring)
  rw [hconv_eq, plancherel_bilinear_real_line (Z.integrable_K i j) (integrable_zeroExtendWindow (g
    i)) (memLp_zeroExtendWindow_two (g i)) (integrable_zeroExtendWindow (g j))
    (memLp_zeroExtendWindow_two (g j))]; simp only [vecWindowFourier_apply, windowFourier_apply,
    matrixFourierTransform_entry, realFourier]
private lemma inner_covOp_restrictWSS_sub_eq_spectral [SigmaFinite μ] (Z Z' : WSSProcess Ω μ d) (t₁
    t₂ : ℝ) (g : WithLp 2 (Fin d → WindowSpace t₁ t₂)) : ⟪g, MeasureTheory.covOp μ (restrictWSS Z
    t₁ t₂) g⟫_ℝ - ⟪g, MeasureTheory.covOp μ (restrictWSS Z' t₁ t₂) g⟫_ℝ = (2 * Real.pi)⁻¹ * ∫ ω :
    ℝ, RCLike.re (star (vecWindowFourier g ω) ⬝ᵥ ((matrixFourierTransform Z.K ω -
    matrixFourierTransform Z'.K ω) *ᵥ vecWindowFourier g ω)) := by
  rw [inner_covOp_restrictWSS_eq_spectral Z t₁ t₂ g, inner_covOp_restrictWSS_eq_spectral Z' t₁ t₂
    g, ← mul_sub, ← integral_sub (integrable_spectralQuadraticForm Z.integrable_K g)
    (integrable_spectralQuadraticForm Z'.integrable_K g)]; congr 1; refine integral_congr_ae
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only; rw [← map_sub, Matrix.sub_mulVec, dotProduct_sub]
/-- Fixed-window covariance domination from a.e. positive semidefiniteness of $\widehat{K}_Z -
\widehat{K}_{Z'}$. -/
theorem covOp_restrictWSS_le_of_ae_posSemidef [SigmaFinite μ] (Z Z' : WSSProcess Ω μ d) (t₁ t₂ : ℝ)
    (hpsd : ∀ᵐ ω ∂volume, (matrixFourierTransform Z.K ω - matrixFourierTransform Z'.K
    ω).PosSemidef) : MeasureTheory.covOp μ (restrictWSS Z' t₁ t₂) ≤ MeasureTheory.covOp μ
    (restrictWSS Z t₁ t₂) := by
  rw [MeasureTheory.covOp_le_iff]; intro g; rw [← sub_nonneg,
    inner_covOp_restrictWSS_sub_eq_spectral]; exact mul_nonneg (by positivity)
    (integral_nonneg_of_ae (hpsd.mono fun ω hω ↦ hω.re_dotProduct_nonneg (vecWindowFourier g ω)))
/-- **One-way sufficiency on any fixed window $[t_1, t_2]$**: a.e. positive semidefiniteness of
$\widehat{K}_Z - \widehat{K}_{Z'}$ implies $A' \in C_{\mathcal{A}}(A)$. -/
theorem mem_stabilitySet_wss_of_ae_posSemidef [SigmaFinite μ] (Z Z' : WSSProcess Ω μ d) (t₁ t₂ : ℝ)
    {𝒜 : Set (SourceSpace Ω (WindowSpace t₁ t₂) μ d)} (hmem : restrictWSS Z' t₁ t₂ ∈ 𝒜) (hpsd : ∀ᵐ
    ω ∂volume, (matrixFourierTransform Z.K ω - matrixFourierTransform Z'.K ω).PosSemidef) :
    restrictWSS Z' t₁ t₂ ∈ stabilitySet μ (restrictWSS Z t₁ t₂) 𝒜 := by
  rw [stabilitySet_eq_covOp_le]; exact ⟨hmem, covOp_restrictWSS_le_of_ae_posSemidef Z Z' t₁ t₂
    hpsd⟩
end WSS
/-! ### Part 4: Fixed-window converse counterexample -/
section Counterexample
private def pulseW : ℝ → ℝ := (Set.Icc (-1 / 4 : ℝ) (1 / 4)).indicator fun _ ↦ 1
private def pulseU (sgn : ℝ) (x : ℝ) : ℝ := pulseW x + sgn * pulseW (x - 2)
private def pulseK (sgn : ℝ) (τ : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (pulseU sgn
    ⋆ fun y ↦ pulseU sgn (-y)) τ
private lemma integrable_pulseW : Integrable pulseW volume := memLp_one_iff_integrable.mp
    (memLp_indicator_const 1 measurableSet_Icc.nullMeasurableSet 1 (Or.inr
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)))
private lemma integrable_pulseU (sgn : ℝ) : Integrable (pulseU sgn) volume := integrable_pulseW.add
    ((integrable_pulseW.comp_sub_right 2).const_mul sgn)
private lemma integrable_sq_pulseU (sgn : ℝ) : Integrable (fun y ↦ (pulseU sgn y) ^ 2) volume := by
  have hw (z : ℝ) : |pulseW z| ≤ 1 := by
    by_cases hz : z ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4)
    · rw [pulseW, Set.indicator_of_mem hz]; norm_num
    · rw [pulseW, Set.indicator_of_notMem hz]; norm_num
  have hub (y : ℝ) : |pulseU sgn y| ≤ 1 + |sgn| := ((abs_add_le _ _).trans (by rw [abs_mul])).trans
    (add_le_add (hw y) ((mul_le_mul_of_nonneg_left (hw (y - 2)) (abs_nonneg sgn)).trans_eq (mul_one
    _))); exact Integrable.mono' ((integrable_pulseU sgn).norm.const_mul (1 + |sgn|))
    ((integrable_pulseU sgn).aestronglyMeasurable.pow 2) (Filter.Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, sq, Real.norm_eq_abs]; exact
        mul_le_mul_of_nonneg_right (hub y) (abs_nonneg _))
private lemma integrable_pulseK (sgn : ℝ) (i j : Fin 1) : Integrable (fun τ ↦ pulseK sgn τ i j)
    volume := memLp_one_iff_integrable.mp (memLp_conv_l1 (integrable_pulseU sgn)
    (memLp_one_iff_integrable.mpr (integrable_pulseU sgn).comp_neg) le_rfl)
private lemma pulseK_eq_on_Icc {τ : ℝ} (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) : pulseK 1 τ = pulseK (-1) τ
    := by
  ext i j; fin_cases i; fin_cases j; change (pulseU 1 ⋆ fun y ↦ pulseU 1 (-y)) τ = (pulseU (-1) ⋆
    fun y ↦ pulseU (-1) (-y)) τ; simp only [convolution_def, ContinuousLinearMap.lsmul_apply,
    smul_eq_mul]; refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_); dsimp only;
    have h1 : pulseW y * pulseW (-(τ - y) - 2) = 0 := by
    by_cases hy : y ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4)
    · simp only [pulseW, Set.indicator_of_notMem (show -(τ - y) - 2 ∉ Set.Icc (-1 / 4 : ℝ) (1 / 4)
      from fun h ↦ by linarith [hy.2, hτ.1, h.1]), mul_zero]
    · simp only [pulseW, Set.indicator_of_notMem hy, zero_mul]
  have h2 : pulseW (y - 2) * pulseW (-(τ - y)) = 0 := by
    by_cases hy : y - 2 ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4)
    · simp only [pulseW, Set.indicator_of_notMem (show -(τ - y) ∉ Set.Icc (-1 / 4 : ℝ) (1 / 4) from
      fun h ↦ by linarith [hy.1, hτ.2, h.2]), mul_zero]
    · simp only [pulseW, Set.indicator_of_notMem hy, zero_mul]
  simp only [pulseU]; linear_combination 2 * h1 + 2 * h2
private def shotGaussDensity (ξ : ℝ) : ℝ := (√Real.pi)⁻¹ * Real.exp (-(1 : ℝ) * ξ ^ 2)
private lemma shotGaussDensity_pos (ξ : ℝ) : 0 < shotGaussDensity ξ := by
  unfold shotGaussDensity; positivity
private def rademacherBoolMeasure : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true +
    Measure.dirac false)
private lemma isProbabilityMeasure_rademacherBoolMeasure :
    IsProbabilityMeasure rademacherBoolMeasure := ⟨by
  simp only [rademacherBoolMeasure, smul_apply, add_apply, Measure.dirac_apply' _
    MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul]; rw
    [show (1 : ℝ≥0∞) + 1 = 2 by norm_num]; exact ENNReal.inv_mul_cancel two_ne_zero
    ENNReal.ofNat_ne_top⟩
private def shotMeasure : Measure (ℝ × Bool) := (volume.withDensity fun ξ ↦ ENNReal.ofReal
    (shotGaussDensity ξ)).prod rademacherBoolMeasure
private lemma isProbabilityMeasure_shotMeasure : IsProbabilityMeasure shotMeasure := by
  have : IsProbabilityMeasure (volume.withDensity fun ξ ↦ ENNReal.ofReal (shotGaussDensity ξ)) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; unfold shotGaussDensity
        rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_exp_neg_mul_sq
          zero_lt_one).const_mul (√Real.pi)⁻¹) (Filter.Eventually.of_forall fun _ ↦ by positivity),
          integral_const_mul, integral_gaussian 1, div_one, inv_mul_cancel₀ (by positivity),
          ENNReal.ofReal_one]⟩
  have := isProbabilityMeasure_rademacherBoolMeasure; dsimp only [shotMeasure]; infer_instance
private def shotWSSProcess (sgn : ℝ) : WSSProcess (ℝ × Bool) shotMeasure 1 := by
  have := isProbabilityMeasure_shotMeasure; have := isProbabilityMeasure_rademacherBoolMeasure; let
    proc : (ℝ × Bool) → ℝ → Fin 1 → ℝ := fun ω t _ ↦ (if ω.2 then (1 : ℝ) else -1) *
    (√(shotGaussDensity ω.1))⁻¹ * pulseU sgn (t - ω.1); have hmeas_d : Measurable (fun ξ ↦
    ENNReal.ofReal (shotGaussDensity ξ)) := (Continuous.measurable
    (by unfold shotGaussDensity; fun_prop)).ennreal_ofReal
  have hjoint : ∀ i : Fin 1, Measurable (fun p : (ℝ × Bool) × ℝ ↦ proc p.1 p.2 i) := fun _ ↦
    ((Measurable.ite ((measurableSet_singleton true).preimage (measurable_snd.comp measurable_fst))
      measurable_const measurable_const).mul ((Continuous.inv₀ (Continuous.sqrt
        (by unfold shotGaussDensity; fun_prop)) fun ξ ↦ (Real.sqrt_pos.mpr (shotGaussDensity_pos
        ξ)).ne').measurable.comp (measurable_fst.comp measurable_fst))).mul
      (((measurable_const.indicator measurableSet_Icc).add (((measurable_const.indicator
        measurableSet_Icc).comp (measurable_id.sub measurable_const)).const_mul sgn)).comp
        (measurable_snd.sub (measurable_fst.comp measurable_fst)))
  have hb_prod (ξ s t : ℝ) (b : Bool) (i j : Fin 1) : proc (ξ, b) s i * proc (ξ, b) t j =
    (shotGaussDensity ξ)⁻¹ * (pulseU sgn (s - ξ) * pulseU sgn (t - ξ)) := by
    have hsq : ((√(shotGaussDensity ξ))⁻¹) ^ 2 = (shotGaussDensity ξ)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt (shotGaussDensity_pos ξ).le]
    cases b <;> simp only [proc, ↓reduceIte, Bool.false_eq_true] <;> linear_combination pulseU sgn
      (s - ξ) * pulseU sgn (t - ξ) * hsq
  have hmemLp (t : ℝ) (i : Fin 1) : MemLp (fun ω ↦ proc ω t i) 2 shotMeasure := by
    refine (memLp_two_iff_integrable_sq (hjoint i |>.comp
      measurable_prodMk_right).aestronglyMeasurable).mpr ?_
    dsimp only [Function.comp_apply]; have hf1 : Integrable (fun ξ : ℝ ↦ (shotGaussDensity ξ)⁻¹ *
      (pulseU sgn (t - ξ)) ^ 2) (volume.withDensity fun ξ ↦ ENNReal.ofReal (shotGaussDensity ξ)) :=
      by
      rw [integrable_withDensity_iff hmeas_d (Filter.Eventually.of_forall fun _ ↦
        ENNReal.ofReal_lt_top)]; refine ((integrable_sq_pulseU sgn).comp_sub_left t).congr
        (Filter.Eventually.of_forall fun ξ ↦ ?_)
      dsimp only; rw [ENNReal.toReal_ofReal (shotGaussDensity_pos ξ).le]
      field_simp [(shotGaussDensity_pos ξ).ne']
    rw [show (fun ω : ℝ × Bool ↦ (proc ω t i) ^ 2) = fun ω ↦ ((shotGaussDensity ω.1)⁻¹ * (pulseU
      sgn (t - ω.1)) ^ 2) * (1 : ℝ) from funext fun ⟨ξ, b⟩ ↦ by
        simp only [sq, mul_one]; exact hb_prod ξ t t b i i]
    exact hf1.mul_prod (integrable_const (μ := rademacherBoolMeasure) (1 : ℝ))
  refine ⟨proc, pulseK sgn, hjoint, hmemLp, fun t i ↦ ?_, fun s t i j ↦ ?_, integrable_pulseK sgn⟩
  · have hint : Integrable (fun ω ↦ proc ω t i) shotMeasure := (hmemLp t i).integrable one_le_two
    dsimp only [shotMeasure] at hint ⊢; rw [integral_prod _ hint]; refine integral_eq_zero_of_ae
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [proc, rademacherBoolMeasure]; rw [integral_smul_measure, integral_add_measure
      (integrable_dirac eNorm_lt_top) (integrable_dirac eNorm_lt_top), integral_dirac,
      integral_dirac]; simp [ENNReal.toReal_inv]
  · fin_cases i; fin_cases j
    have hint : Integrable (fun ω ↦ proc ω s 0 * proc ω t 0) shotMeasure := (hmemLp s
      0).integrable_mul (hmemLp t 0); dsimp only [shotMeasure] at hint ⊢; rw [integral_prod _
      hint]; simp_rw [hb_prod _ s t _ 0 0, integral_const, probReal_univ, one_smul]; rw
      [integral_withDensity_eq_integral_toReal_smul hmeas_d (Filter.Eventually.of_forall fun _ ↦
      ENNReal.ofReal_lt_top)]; simp_rw [show ∀ ξ : ℝ, (ENNReal.ofReal (shotGaussDensity ξ)).toReal
      • ((shotGaussDensity ξ)⁻¹ * (pulseU sgn (s - ξ) * pulseU sgn (t - ξ))) = pulseU sgn (s - ξ) *
      pulseU sgn (t - ξ) from fun ξ ↦ by
      rw [ENNReal.toReal_ofReal (shotGaussDensity_pos ξ).le, smul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ (shotGaussDensity_pos ξ).ne', one_mul]]
    let f : ℝ → ℝ := fun y ↦ pulseU sgn y * pulseU sgn (-(s - t - y)); rw [show (fun ξ : ℝ ↦ pulseU
      sgn (s - ξ) * pulseU sgn (t - ξ)) = fun ξ ↦ f (s - ξ) from funext
      fun _ ↦ by dsimp only [f]; congr 2; ring, integral_sub_left_eq_self f volume s]; rfl
/-- **Fixed-window converse counterexample**: on $[0, 1]$ with $d = 1$, there exist a probability
space $(\Omega, \mathcal{F}, \mathbb{P})$ and wide-sense stationary processes $Z_+, Z_-$ with equal
covariance operators on $L^2([0, 1]; \mathbb{R})$ while $\widehat{K}_+ - \widehat{K}_-$ fails a.e.
positive semidefiniteness. -/
theorem exists_counterexample_wss_fixed_window : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ℙ : Measure
    Ω) (_ : IsProbabilityMeasure ℙ) (Zpos Zneg : WSSProcess Ω ℙ 1), MeasureTheory.covOp ℙ
    (restrictWSS Zneg 0 1) = MeasureTheory.covOp ℙ (restrictWSS Zpos 0 1) ∧ restrictWSS Zneg 0 1 ∈
    stabilitySet ℙ (restrictWSS Zpos 0 1) Set.univ ∧ ¬ (∀ᵐ ω ∂volume, (matrixFourierTransform
    Zpos.K ω - matrixFourierTransform Zneg.K ω).PosSemidef) := by
  have := isProbabilityMeasure_shotMeasure
  let Zpos := shotWSSProcess (-1); let Zneg := shotWSSProcess 1; have hq (g) : ⟪g,
    MeasureTheory.covOp shotMeasure (restrictWSS Zneg 0 1) g⟫_ℝ = ⟪g, MeasureTheory.covOp
    shotMeasure (restrictWSS Zpos 0 1) g⟫_ℝ := by
    rw [inner_covOp_restrictWSS_eq_double_integral, inner_covOp_restrictWSS_eq_double_integral];
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ setIntegral_congr_fun
      measurableSet_Icc fun s hs ↦ setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
    have hK : Zneg.K (s - t) = Zpos.K (s - t) := pulseK_eq_on_Icc
      ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩; rw [hK]
  have hcov_eq : MeasureTheory.covOp shotMeasure (restrictWSS Zneg 0 1) = MeasureTheory.covOp
    shotMeasure (restrictWSS Zpos 0 1) := le_antisymm ((MeasureTheory.covOp_le_iff _ _ _).mpr fun g
    ↦ (hq g).le) ((MeasureTheory.covOp_le_iff _ _ _).mpr fun g ↦ (hq g).ge); refine ⟨ℝ × Bool,
    inferInstance, shotMeasure, isProbabilityMeasure_shotMeasure, Zpos, Zneg, hcov_eq, ?_, fun hae
    ↦ ?_⟩
  · rw [stabilitySet_eq_covOp_le, Set.mem_sep_iff]; exact ⟨Set.mem_univ _, hcov_eq.le⟩
  · have hft (sgn ω : ℝ) : matrixFourierTransform (pulseK sgn) ω 0 0 = ((‖realFourier (pulseU sgn)
    ω‖ ^ 2 : ℝ) : ℂ) := by
      rw [matrixFourierTransform_entry, ← realFourier]; change realFourier (pulseU sgn ⋆ fun y ↦
        pulseU sgn (-y)) ω = _; rw [realFourier_convolution (integrable_pulseU sgn)
        (integrable_pulseU sgn).comp_neg ω, realFourier_comp_neg, realFourier_neg,
        Complex.mul_conj', ← Complex.ofReal_pow]
    have hu0 (sgn : ℝ) : realFourier (pulseU sgn) 0 = (((1 + sgn) / 2 : ℝ) : ℂ) := by
      simp only [realFourier, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul,
        integral_complex_ofReal]; congr 1; unfold pulseU; rw [integral_add integrable_pulseW
        ((integrable_pulseW.comp_sub_right 2).const_mul sgn), integral_const_mul,
        integral_sub_right_eq_self (μ := volume) pulseW 2, pulseW, integral_indicator
        measurableSet_Icc, setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal
        (by norm_num)]; ring
    let diffRe : ℝ → ℝ := fun ω ↦ RCLike.re ((matrixFourierTransform Zpos.K ω -
      matrixFourierTransform Zneg.K ω) 0 0); have hcont_diff : Continuous diffRe :=
      RCLike.reCLM.continuous.comp ((continuous_matrixFourierTransform_entry Zpos.integrable_K 0
      0).sub (continuous_matrixFourierTransform_entry Zneg.integrable_K 0 0)); have hat_zero :
      diffRe 0 < 0 := by
      dsimp only [diffRe, Zpos, Zneg, shotWSSProcess, Matrix.sub_apply]; rw [hft (-1), hft 1, hu0
        (-1), hu0 1]; norm_num
    have hae_nonneg : ∀ᵐ ω ∂volume, 0 ≤ diffRe ω := hae.mono fun ω hω ↦ by
      simpa [diffRe, dotProduct, Matrix.mulVec] using hω.re_dotProduct_nonneg (fun _ ↦ 1)
    exact (isOpen_Iio.preimage hcont_diff).measure_ne_zero volume ⟨0, hat_zero⟩
      (by simpa only [Set.preimage, Set.mem_Iio, not_le] using ae_iff.mp hae_nonneg)
end Counterexample
/-! ### Part 5: Sharp multi-window equivalence -/
section AllWindows
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}
private lemma tendsto_bounded_bilinear_l2 {m : ℝ → ℂ} (hm_meas : AEStronglyMeasurable m volume) {C
    : ℝ} (hm_le : ∀ ω, ‖m ω‖ ≤ C) {u v : ℕ → Lp (α := ℝ) ℂ 2 volume} {u₀ v₀ : Lp (α := ℝ) ℂ 2
    volume} (hu : Tendsto u atTop (𝓝 u₀)) (hv : Tendsto v atTop (𝓝 v₀)) : Tendsto (fun n ↦ ∫ ω : ℝ,
    RCLike.re (conj (u n ω) * m ω * v n ω)) atTop (𝓝 (∫ ω : ℝ, RCLike.re (conj (u₀ ω) * m ω * v₀
    ω))) := by
  have hw (w : Lp (α := ℝ) ℂ 2 volume) : MemLp (fun ω ↦ m ω * w ω) 2 volume := (Lp.memLp
    w).of_le_mul (hm_meas.mul (Lp.aestronglyMeasurable w)) (Filter.Eventually.of_forall fun ω ↦
    (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_right (hm_le ω) (norm_nonneg _))); let Mw (w : Lp
    (α := ℝ) ℂ 2 volume) : Lp (α := ℝ) ℂ 2 volume := (hw w).toLp (fun ω ↦ m ω * w ω); have hMv :
    Tendsto (fun n ↦ Mw (v n)) atTop (𝓝 (Mw v₀)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]; refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦
      Lp.norm_le_mul_norm_of_ae_le_mul (c := C) (g := v n - v₀) ?_)
      (by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hv).const_mul C)
    filter_upwards [Lp.coeFn_sub (Mw (v n)) (Mw v₀), (hw (v n)).coeFn_toLp, (hw v₀).coeFn_toLp,
      Lp.coeFn_sub (v n) v₀] with ω h1 h2 h3 h4
    simp only [Pi.sub_apply] at h1 h4; rw [h1, h2, h3, ← mul_sub, norm_mul, ← h4]; exact
      mul_le_mul_of_nonneg_right (hm_le ω) (norm_nonneg _)
  have heq (a b : Lp (α := ℝ) ℂ 2 volume) : RCLike.re ⟪a, Mw b⟫_ℂ = ∫ ω : ℝ, RCLike.re (conj (a ω)
    * m ω * b ω) := by
    rw [L2.inner_def, ← integral_re (integrable_inner_l2 (Lp.memLp a) (Lp.memLp (Mw b)))]; exact
      integral_congr_ae ((hw b).coeFn_toLp.mono fun ω hω ↦ by
      dsimp only; rw [RCLike.inner_apply, hω]; congr 1; ring)
  simpa only [Function.comp_def, RCLike.reCLM_apply, heq] using (RCLike.reCLM.continuous.tendsto
    _).comp (((continuous_inner (𝕜 := ℂ)).tendsto _).comp (hu.prodMk_nhds hMv))
/-- **Sharp multi-window spectral equivalence**: for mean-zero wide-sense stationary processes $Z,
Z'$ with integrable covariance kernels, $\Sigma_{A'} \le \Sigma_A$ holds across all bounded windows
$[t_1, t_2]$ ($t_1 < t_2$) iff $\widehat{K}_Z - \widehat{K}_{Z'} \succeq 0$ a.e. -/
theorem forall_window_covOp_wss_le_iff_ae_posSemidef [SigmaFinite μ] (Z Z' : WSSProcess Ω μ d) : (∀
    t₁ t₂ : ℝ, t₁ < t₂ → MeasureTheory.covOp μ (restrictWSS Z' t₁ t₂) ≤ MeasureTheory.covOp μ
    (restrictWSS Z t₁ t₂)) ↔ (∀ᵐ ω ∂volume, (matrixFourierTransform Z.K ω - matrixFourierTransform
    Z'.K ω).PosSemidef) := by
  refine ⟨fun hdom ↦ ?_, fun hpsd t₁ t₂ _ ↦ covOp_restrictWSS_le_of_ae_posSemidef Z Z' t₁ t₂ hpsd⟩
  by_contra hnot_ae; let M : ℝ → Matrix (Fin d) (Fin d) ℂ := fun ω ↦ matrixFourierTransform Z.K ω -
    matrixFourierTransform Z'.K ω; have hM_entry_cont (i j : Fin d) : Continuous (fun ω ↦ M ω i j)
    := (continuous_matrixFourierTransform_entry Z.integrable_K i j).sub
    (continuous_matrixFourierTransform_entry Z'.integrable_K i j); have hM_herm (ω : ℝ) : (M
    ω).IsHermitian := (Z.isHermitian_matrixFourierTransform ω).sub
    (Z'.isHermitian_matrixFourierTransform ω); have hnot_all_ne : ¬ ∀ ω : ℝ, ω ≠ 0 → (M
    ω).PosSemidef := fun hall ↦ hnot_ae ((ae_iff.mpr (by simp) : ∀ᵐ ω : ℝ ∂volume, ω ≠ 0).mono
    hall); push Not at hnot_all_ne; obtain ⟨ω₀, hω₀, hnot_psd⟩ := hnot_all_ne; have hex_z : ∃ z :
    Fin d → ℂ, RCLike.re (star z ⬝ᵥ (M ω₀ *ᵥ z)) < 0 := by
    by_contra hge; push Not at hge; refine hnot_psd (Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (hM_herm ω₀) fun z ↦ ?_)
    have hconj : star (star z ⬝ᵥ (M ω₀ *ᵥ z)) = star z ⬝ᵥ (M ω₀ *ᵥ z) := by
      conv_lhs => rw [Matrix.star_dotProduct, star_star, Matrix.star_mulVec, ←
        Matrix.dotProduct_mulVec, (hM_herm ω₀).eq]
    have him := congrArg Complex.im hconj; simp at him
    exact Complex.nonneg_iff.mpr ⟨hge z, (by linarith : (star z ⬝ᵥ (M ω₀ *ᵥ z)).im = 0).symm⟩
  obtain ⟨z, hq₀⟩ := hex_z; let q : ℝ → ℝ := fun ω ↦ RCLike.re (star z ⬝ᵥ (M ω *ᵥ z)); have hq_cont
    : Continuous q := by
    rw [show q = fun ω ↦ ∑ i : Fin d, ∑ j : Fin d, RCLike.re (conj (z i) * M ω i j * z j) by
      ext ω; simp [q, dotProduct, Matrix.mulVec, Finset.mul_sum, ← mul_assoc]]
    exact continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
      RCLike.reCLM.continuous.comp ((continuous_const.mul (hM_entry_cont i j)).mul
      continuous_const)
  set ε : ℝ := -q ω₀ / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_Iio.preimage hq_cont) ω₀
    (show q ω₀ < -ε by dsimp [ε]; linarith)
  set r : ℝ := min (δ / 2) (|ω₀| / 2); have hr : 0 < r := lt_min (by positivity) (half_pos
    (abs_pos.mpr hω₀)); let Ipos : Set ℝ := Set.Icc (ω₀ - r) (ω₀ + r); let Ineg : Set ℝ := Set.Icc
    (-ω₀ - r) (-ω₀ + r)
  have hq_Ipos (ω : ℝ) (hω : ω ∈ Ipos) : q ω ≤ -ε := (hball (Metric.mem_ball.mpr (by
    rw [Real.dist_eq]; have habs : |ω - ω₀| ≤ r := abs_le.mpr
      ⟨by linarith [hω.1], by linarith [hω.2]⟩; linarith [min_le_left (δ / 2) (|ω₀| / 2)]))).le
  have hdisj : Disjoint Ipos Ineg := Set.disjoint_left.mpr fun ω hp hn ↦ by
    have hr_le : r ≤ |ω₀| / 2 := min_le_right _ _; rcases lt_trichotomy ω₀ 0 with hlt | rfl | hgt
    · rw [abs_of_neg hlt] at hr_le; linarith [hp.2, hn.1]
    · exact hω₀ rfl
    · rw [abs_of_pos hgt] at hr_le; linarith [hp.1, hn.2]
  let ψ (i : Fin d) (ω : ℝ) : ℂ := Ipos.indicator (fun _ ↦ z i) ω + Ineg.indicator (fun _ ↦ conj (z
    i)) ω; let Φ (i : Fin d) (ω : ℝ) : ℂ := ((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) • ψ i ω; have
    hind_mem (p : ℝ≥0∞) (a b : ℝ) (c : ℂ) : MemLp ((Set.Icc a b).indicator fun _ ↦ c) p volume :=
    memLp_indicator_const p measurableSet_Icc.nullMeasurableSet c (Or.inr
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
  have hψ₁ (i : Fin d) : Integrable (ψ i) volume := memLp_one_iff_integrable.mp ((hind_mem 1 _ _
    _).add (hind_mem 1 _ _ _)); have hψ₂ (i : Fin d) : MemLp (ψ i) 2 volume := (hind_mem 2 _ _
    _).add (hind_mem 2 _ _ _); have hΦ₁ (i : Fin d) : Integrable (Φ i) volume := Integrable.smul
    ((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) (hψ₁ i); have hΦ₂ (i : Fin d) : MemLp (Φ i) 2 volume :=
    (hψ₂ i).const_smul ((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ); have hψ_symm (i : Fin d) (ω : ℝ) : ψ i
    (-ω) = conj (ψ i ω) := by
    have hp : -ω ∈ Ipos ↔ ω ∈ Ineg := ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦
      ⟨by linarith, by linarith⟩⟩; have hn : -ω ∈ Ineg ↔ ω ∈ Ipos := ⟨fun ⟨h1, h2⟩ ↦
      ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    by_cases h1 : ω ∈ Ipos <;> by_cases h2 : ω ∈ Ineg <;> simp [ψ, h1, h2, hp, hn, add_comm]
  let fC (i : Fin d) (t : ℝ) : ℂ := MeasureTheory.bochnerFourierInv (Φ i) t; let h (i : Fin d) (t :
    ℝ) : ℝ := (fC i t).re; have hfC_real (i : Fin d) (t : ℝ) : (h i t : ℂ) = fC i t := by
    have hconj : conj (fC i t) = fC i t := by
      dsimp only [fC]; rw [MeasureTheory.bochnerFourierInv_apply, Complex.real_smul, map_mul,
        Complex.conj_ofReal, ← integral_conj]; congr 1; let θ : ℝ → ℂ := fun ω ↦ Complex.exp ((⟪ω,
        t⟫_ℝ : ℂ) * Complex.I) • Φ i ω; have hpt (ω : ℝ) : conj (θ ω) = θ (-ω) := by
        dsimp only [θ, Φ]; rw [Complex.real_smul, Complex.real_smul, smul_eq_mul, smul_eq_mul,
          map_mul, map_mul, Complex.conj_ofReal, ← hψ_symm i ω, ← Complex.exp_conj]; congr 2; rw
          [map_mul, RCLike.inner_apply, RCLike.inner_apply, Complex.conj_ofReal, Complex.conj_I];
          simp only [starRingEnd_apply, star_trivial]; push_cast; ring
      change (∫ ω : ℝ, conj (θ ω)) = ∫ ω : ℝ, θ ω; simp_rw [hpt]; exact integral_neg_eq_self θ
        volume
    have him : (fC i t).im = 0 := by
      have := congrArg Complex.im hconj; rw [Complex.conj_im] at this; linarith
    exact Complex.ext rfl him.symm
  let W (i : Fin d) : Lp (α := ℝ) ℂ 2 volume := (Lp.bochnerPlancherelEquiv ℝ ℂ).symm ((hΦ₂ i).toLp
    (Φ i)); have hW_ae (i : Fin d) : (W i : ℝ → ℂ) =ᵐ[volume] fun t ↦ (h i t : ℂ) := ((hΦ₁
    i).coeFn_bochnerPlancherelEquiv_symm_toLp (hΦ₂ i)).trans (Filter.Eventually.of_forall fun t ↦
    (hfC_real i t).symm); have hh₂ (i : Fin d) : MemLp (h i) 2 volume := (RCLike.reCLM.comp_memLp'
    (Lp.memLp (W i))).ae_eq
      ((hW_ae i).mono fun t ht ↦ by change RCLike.re (W i t) = h i t; rw [ht]; simp)
  let T (n : ℕ) : ℝ := (n : ℝ) + 1; let g_n (n : ℕ) : WithLp 2 (Fin d → WindowSpace (-T n) (T n))
    := WithLp.toLp 2 fun i ↦ ((hh₂ i).restrict (Set.Icc (-T n) (T n))).toLp (h i); let zeC (n : ℕ)
    (i : Fin d) : ℝ → ℂ := fun t ↦ (zeroExtendWindow (g_n n i) t : ℂ); have hWn_mem (n : ℕ) (i :
    Fin d) : MemLp (zeC n i) 2 volume := Complex.ofRealCLM.comp_memLp' (memLp_zeroExtendWindow_two
    (g_n n i)); have hWn_int (n : ℕ) (i : Fin d) : Integrable (zeC n i) volume :=
    Complex.ofRealCLM.integrable_comp (integrable_zeroExtendWindow (g_n n i)); let W_n (n : ℕ) (i :
    Fin d) : Lp (α := ℝ) ℂ 2 volume := (hWn_mem n i).toLp (zeC n i); have hW_tend (i : Fin d) :
    Tendsto (fun n ↦ W_n n i) atTop (𝓝 (W i)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]; let Fn (n : ℕ) (t : ℝ) : ℝ := (Set.Icc (-T n) (T
      n))ᶜ.indicator (fun s ↦ (h i s) ^ 2) t; have hsq_eq (n : ℕ) : ‖W_n n i - W i‖ ^ 2 = ∫ t : ℝ,
      Fn n t := by
      have hre := congrArg RCLike.re (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (W_n n i - W i)); rw [←
        RCLike.ofReal_pow, RCLike.ofReal_re] at hre; rw [← hre, L2.inner_def, ← integral_re
        (integrable_inner_l2 (Lp.memLp _) (Lp.memLp _))]; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (W_n n i) (W i), (hWn_mem n i).coeFn_toLp, hW_ae i,
        (ae_restrict_iff' measurableSet_Icc).mp (((hh₂ i).restrict (Set.Icc (-T n) (T
        n))).coeFn_toLp)] with t hsub hze hh ht_in
      simp only [Pi.sub_apply, RCLike.inner_apply, Fn, zeC] at hsub hze ⊢; rw [hsub, hze, hh,
        zeroExtendWindow_apply]; dsimp only [g_n, WithLp.ofLp_toLp]
      by_cases ht : t ∈ Set.Icc (-T n) (T n)
      · simp [ht, ht_in ht]
      · simp [ht, sq]
    have hFn_tend : Tendsto (fun n ↦ ∫ t : ℝ, Fn n t) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) by simp]; refine
        tendsto_integral_of_dominated_convergence (fun t ↦ (h i t) ^ 2) (fun _ ↦ (hh₂
        i).integrable_sq.aestronglyMeasurable.indicator measurableSet_Icc.compl) (hh₂
        i).integrable_sq (fun n ↦ Filter.Eventually.of_forall fun t ↦ by
          dsimp only [Fn]; by_cases ht : t ∈ (Set.Icc (-T n) (T n))ᶜ
          · rw [Set.indicator_of_mem ht, Real.norm_of_nonneg (sq_nonneg _)]
          · rw [Set.indicator_of_notMem ht, norm_zero]; exact sq_nonneg _)
        (Filter.Eventually.of_forall fun t ↦ tendsto_atTop_of_eventually_const (i₀ := Nat.ceil |t|)
          fun n hn ↦ Set.indicator_of_notMem (not_not.mpr (abs_le.mp
            (by dsimp only [T]; linarith [Nat.le_ceil |t|, (Nat.cast_le (α := ℝ)).mpr hn]))) _)
    exact (by simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hFn_tend :
      Tendsto (fun n ↦ √(∫ t : ℝ, Fn n t)) atTop (𝓝 0)).congr fun n ↦ by
        rw [← hsq_eq n, Real.sqrt_sq (norm_nonneg _)]
  have hG_mem (n : ℕ) (i : Fin d) : MemLp (windowFourier (g_n n i)) 2 volume :=
    memLp_realFourier_two (integrable_zeroExtendWindow (g_n n i)) (memLp_zeroExtendWindow_two (g_n
    n i)); let G_Lp (n : ℕ) (i : Fin d) : Lp (α := ℝ) ℂ 2 volume := (hG_mem n i).toLp
    (windowFourier (g_n n i)); let Ψ_Lp (i : Fin d) : Lp (α := ℝ) ℂ 2 volume := (hψ₂ i).toLp (ψ i);
    have hG_tend (i : Fin d) : Tendsto (fun n ↦ G_Lp n i) atTop (𝓝 (Ψ_Lp i)) := by
    let c : ℝ := (2 * Real.pi) ^ ((1 : ℝ) / 2); have hS := (((Lp.bochnerPlancherelEquiv ℝ
      ℂ).continuous.tendsto _).comp (hW_tend i)).const_smul c; have hlim : c •
      Lp.bochnerPlancherelEquiv ℝ ℂ (W i) = Ψ_Lp i := by
      rw [(Lp.bochnerPlancherelEquiv ℝ ℂ).apply_symm_apply, Lp.ext_iff]
      filter_upwards [Lp.coeFn_smul c ((hΦ₂ i).toLp (Φ i)), (hΦ₂ i).coeFn_toLp, (hψ₂ i).coeFn_toLp]
        with ω h1 h2 h3
      rw [h1, Pi.smul_apply, h2, h3]; dsimp only [Φ, c]; rw [smul_smul, ← Real.rpow_add
        (by positivity), show (1 : ℝ) / 2 + -(1 : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_smul]
    rw [hlim] at hS; refine hS.congr fun n ↦ ?_; dsimp only [Function.comp_apply]; rw [Lp.ext_iff]
    filter_upwards [Lp.coeFn_smul c (Lp.bochnerPlancherelEquiv ℝ ℂ (W_n n i)), (hWn_int n
      i).coeFn_bochnerPlancherelEquiv_toLp (hWn_mem n i), (hG_mem n i).coeFn_toLp] with ω h1 h2 h3
    rw [h1, Pi.smul_apply, h2, h3, windowFourier_apply, ← realFourier,
      realFourier_eq_smul_bochnerFourier]
  let B (i j : Fin d) : ℝ := (∫ τ : ℝ, ‖Z.K τ i j‖) + (∫ τ : ℝ, ‖Z'.K τ i j‖); have hM_meas (i j :
    Fin d) : AEStronglyMeasurable (fun ω ↦ M ω i j) volume := (hM_entry_cont i
    j).aestronglyMeasurable; have hM_le (ω : ℝ) (i j : Fin d) : ‖M ω i j‖ ≤ B i j := by
    dsimp only [M, B, Matrix.sub_apply]; rw [matrixFourierTransform_entry,
      matrixFourierTransform_entry, ← realFourier, ← realFourier]; exact (norm_sub_le _ _).trans
      (add_le_add (norm_realFourier_le ω) (norm_realFourier_le ω))
  have hentry_tend (i j : Fin d) : Tendsto (fun n ↦ ∫ ω : ℝ, RCLike.re (conj (windowFourier (g_n n
    i) ω) * M ω i j * windowFourier (g_n n j) ω)) atTop (𝓝 (∫ ω : ℝ, RCLike.re (conj (ψ i ω) * M ω
    i j * ψ j ω))) := by
    rw [← integral_congr_ae (((hψ₂ i).coeFn_toLp.and (hψ₂ j).coeFn_toLp).mono fun ω ⟨hi, hj⟩ ↦ by
      dsimp only; rw [hi, hj] : (fun ω ↦ RCLike.re (conj (Ψ_Lp i ω) * M ω i j * Ψ_Lp j ω))
        =ᵐ[volume] fun ω ↦ RCLike.re (conj (ψ i ω) * M ω i j * ψ j ω))]
    exact (tendsto_bounded_bilinear_l2 (hM_meas i j) (fun ω ↦ hM_le ω i j) (hG_tend i) (hG_tend
      j)).congr fun n ↦ integral_congr_ae (((hG_mem n i).coeFn_toLp.and (hG_mem n
      j).coeFn_toLp).mono fun ω ⟨hi, hj⟩ ↦ by dsimp only; rw [hi, hj])
  have hsum_nonneg (n : ℕ) : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, ∫ ω : ℝ, RCLike.re (conj (windowFourier
    (g_n n i) ω) * M ω i j * windowFourier (g_n n j) ω) := by
    have hle := (MeasureTheory.covOp_le_iff _ _ _).mp
      (hdom (-T n) (T n) (by dsimp only [T]; linarith [Nat.cast_nonneg (α := ℝ) n])) (g_n n)
    rw [← sub_nonneg, inner_covOp_restrictWSS_sub_eq_spectral, (integral_quadRe_eq_sum (v :=
      vecWindowFourier (g_n n)) hM_meas hM_le fun i ↦ hG_mem n i).2] at hle
    exact (mul_nonneg_iff_of_pos_left (by positivity)).mp hle
  have hψ_quad := integral_quadRe_eq_sum hM_meas hM_le (v := fun ω i ↦ ψ i ω) hψ₂; have hlim_nonneg
    : 0 ≤ ∫ ω : ℝ, RCLike.re (star (fun i ↦ ψ i ω) ⬝ᵥ (M ω *ᵥ fun i ↦ ψ i ω)) := by
    rw [hψ_quad.2]; exact isClosed_Ici.mem_of_tendsto (tendsto_finsetSum Finset.univ fun i _ ↦
      tendsto_finsetSum Finset.univ fun j _ ↦ hentry_tend i j) (Filter.Eventually.of_forall
      hsum_nonneg)
  have hpt_le (ω : ℝ) : RCLike.re (star (fun i ↦ ψ i ω) ⬝ᵥ (M ω *ᵥ fun i ↦ ψ i ω)) ≤ Ipos.indicator
    (fun _ ↦ -ε) ω := by
    by_cases hp : ω ∈ Ipos
    · have hψ_eq : (fun i ↦ ψ i ω) = z := funext fun k ↦ by simp [ψ, hp, Set.disjoint_left.mp hdisj
      hp]
      rw [hψ_eq, Set.indicator_of_mem hp]; exact hq_Ipos ω hp
    · rw [Set.indicator_of_notMem hp]; by_cases hn : ω ∈ Ineg
      · have hψ_eq : (fun i ↦ ψ i ω) = fun k ↦ conj (z k) := funext fun k ↦ by simp [ψ, hp, hn]
        rw [hψ_eq, show RCLike.re (star (fun k ↦ conj (z k)) ⬝ᵥ (M ω *ᵥ fun k ↦ conj (z k))) =
          q (-ω) by
            simp only [q, dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def,
              RingHomCompTriple.comp_apply, RingHom.id_apply, Finset.mul_sum, ← mul_assoc,
              map_sum]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            have hM_neg : conj (M (-ω) i j) = M ω i j := by
              dsimp only [M, Matrix.sub_apply]; rw [map_sub, ← matrixFourierTransform_neg_entry, ←
                matrixFourierTransform_neg_entry, neg_neg]
            rw [show z i * M ω i j * conj (z j) = conj (conj (z i) * M (-ω) i j * z j) by
              simp [hM_neg], RCLike.re_eq_complex_re, Complex.conj_re]]
        linarith [hq_Ipos (-ω) ⟨by linarith [hn.2], by linarith [hn.1]⟩]
      · have hψ_eq : (fun i ↦ ψ i ω) = 0 := funext fun k ↦ by simp [ψ, hp, hn]
        simp [hψ_eq]
  have hupp := integral_mono hψ_quad.1 (memLp_one_iff_integrable.mp (memLp_indicator_const 1
    measurableSet_Icc.nullMeasurableSet (-ε) (Or.inr
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)))) hpt_le
  rw [integral_indicator measurableSet_Icc, setIntegral_const, Measure.real, Real.volume_Icc,
    show ω₀ + r - (ω₀ - r) = 2 * r by ring, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    at hupp; nlinarith
/-- **Sharp multi-window stability-set characterization** across all bounded windows $t_1 < t_2$. -/
theorem forall_window_mem_stabilitySet_wss_iff_ae_posSemidef [SigmaFinite μ] (Z Z' : WSSProcess Ω μ
    d) {𝒜 : ∀ t₁ t₂ : ℝ, Set (SourceSpace Ω (WindowSpace t₁ t₂) μ d)} (hmem : ∀ t₁ t₂ : ℝ, t₁ < t₂
    → restrictWSS Z' t₁ t₂ ∈ 𝒜 t₁ t₂) : (∀ t₁ t₂ : ℝ, t₁ < t₂ → restrictWSS Z' t₁ t₂ ∈ stabilitySet
    μ (restrictWSS Z t₁ t₂) (𝒜 t₁ t₂)) ↔ (∀ᵐ ω ∂volume, (matrixFourierTransform Z.K ω -
    matrixFourierTransform Z'.K ω).PosSemidef) := by
  rw [← forall_window_covOp_wss_le_iff_ae_posSemidef Z Z']; refine ⟨fun h t₁ t₂ ht ↦ ?_, fun h t₁
    t₂ ht ↦ ?_⟩
  · have hm := h t₁ t₂ ht; rw [stabilitySet_eq_covOp_le, Set.mem_sep_iff] at hm; exact hm.2
  · rw [stabilitySet_eq_covOp_le, Set.mem_sep_iff]; exact ⟨hmem t₁ t₂ ht, h t₁ t₂ ht⟩
end AllWindows
end Papers.arxiv_2602_03330
end
