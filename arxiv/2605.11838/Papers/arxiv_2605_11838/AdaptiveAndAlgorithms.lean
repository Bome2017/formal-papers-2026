module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Yukhimchuk, Mladen Kolar, Martin
   Takáč, Sayantan Choudhury, "Gradient Clipping Beyond Vector Norms: A Spectral Approach for
   Matrix-Valued Parameters", arXiv:2605.11838 (v1), https://arxiv.org/abs/2605.11838v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Multiset.Count
public import Mathlib.Data.Multiset.Sort
public import Papers.arxiv_2605_11838.SpectralClipping
public import Papers.arxiv_2605_11838.SpectralClippingCases
public import Papers.arxiv_2605_11838.TechnicalLemmas
public import TauCeti.Probability.Cdf
public import TauCeti.Probability.Quantile.Finite

/-!
# Adaptive Spectral Clipping, SGDM Algorithms, Layer-Wise Clipping, and Trace Regression

Formalizes Section 4 adaptive clipping (`eq:ema_clip`, `eq:quantile_clip1`–`eq:quantile_clip2`),
trace regression (`eq:trace_reg`), SGDM (`alg:SGDM_ema`, `alg:SGDM_quantile`), and layer-wise
clipping (`sec:layerwise_ema`) from `neurips26_submission.tex` (`arXiv:2605.11838v1`).

## Source correspondence
* `eq:ema_clip`, `alg:SGDM_ema`: `emaRawThreshold`, `emaThreshold`, `emaRawThreshold_eq_sum`,
  `emaThreshold_{nonneg,const}`, `inf'_le_emaThreshold`, `emaThreshold_le_sup'`, `sgdmEmaMomentum`,
  `sgdmEmaIterates`, `IsSGDMEma`, and uniform momentum/iterate bounds.
* `eq:quantile_clip1`–`eq:quantile_clip2`, `alg:SGDM_quantile`: `empiricalMeasure`,
  `empiricalQuantile`, `cdf_empiricalMeasure`, `empiricalQuantile_eq_sort_getElem`, `slidingWindow`,
  `slidingWindow_update_of_{lt,le}`, `quantileWindow_off_by_one_card`,
  `exists_quantileWindow_off_by_one_witness`, `sgdmQuantile{Momentum,Iterates}`, `IsSGDMQuantile`.
* `sec:layerwise_ema`: `layerwiseEmaThreshold`, `layerwiseQuantileThreshold`,
  `layerwiseSpectralClip`, `layerwiseSpectralClipTruncated`.
* `eq:trace_reg`: `traceRegression{Obj,Grad}`, `traceRegressionObj_has{FDerivAt,GradientAt}`,
  `fderiv_traceRegressionObj_apply`, `gradient_traceRegressionObj`, `isLSmooth_traceRegressionObj`.

## Formalization Notes
In `neurips26_submission.tex:414,1232` (`eq:quantile_clip2`, `alg:SGDM_quantile`), erasing
`\sigma_{\max}(G_{k-w-1})` at `k = w` tries to drop `G_{-1}`, leaving `w + 1` elements
(`quantileWindow_off_by_one_card`, `exists_quantileWindow_off_by_one_witness`), whereas the exact
size-`w` window drops `G_{k-w}` (`slidingWindow_update_of_le`). Also `eq:quantile_clip1` (line 413)
sets `\tau_k = Q_q(S_{k-1})` before clipping `G_k`, shifted by 1 from `alg:SGDM_quantile`.
-/

public section
noncomputable section
namespace Papers.arxiv_2605_11838
open Filter MeasureTheory ProbabilityTheory Set
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace ENNReal Gradient Topology

/-! ### 1. EMA Thresholds and SGDM with EMA Spectral Clipping (`eq:ema_clip`, `alg:SGDM_ema`) -/

/-- Bias-correction weight sum `(1 - θ) ∑_{j ≤ k} θ^{k - j} = 1 - θ^{k + 1}`. -/
theorem one_sub_mul_sum_pow_sub (θ : ℝ) (k : ℕ) :
    (1 - θ) * ∑ j ∈ Finset.range (k + 1), θ ^ (k - j) = 1 - θ ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hs : (1 - θ) * ∑ j ∈ Finset.range (k + 1), θ ^ (k + 1 - j) =
          θ * ((1 - θ) * ∑ j ∈ Finset.range (k + 1), θ ^ (k - j)) := by
        rw [mul_left_comm]; congr 1; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j h ↦ by
          rw [Nat.sub_add_comm (Nat.lt_succ_iff.mp (Finset.mem_range.mp h)), pow_succ']
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_add, mul_one, hs, ih]; ring
/-- Positivity of the bias-correction denominator `1 - θ ^ (k + 1)` for `0 ≤ θ < 1`. -/
theorem one_sub_pow_succ_pos {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (k : ℕ) :
    0 < 1 - θ ^ (k + 1) := sub_pos.mpr (pow_lt_one₀ hθ0 hθ1 (Nat.succ_ne_zero k))

section MatrixEMA
variable {m n : ℕ}

/-- Uncorrected EMA `\hat{\tau}_k` of top singular values (`eq:ema_clip`, `\hat{\tau}_{-1} = 0`). -/
def emaRawThreshold (θ : ℝ) (g : ℕ → Matrix (Fin m) (Fin n) ℝ) (k : ℕ) : ℝ :=
  Nat.rec ((1 - θ) * Matrix.spectralNorm (g 0))
    (fun j prev ↦ θ * prev + (1 - θ) * Matrix.spectralNorm (g (j + 1))) k
theorem emaRawThreshold_def (θ : ℝ) (g : ℕ → Matrix (Fin m) (Fin n) ℝ) : emaRawThreshold θ g =
    fun k ↦ Nat.rec ((1 - θ) * Matrix.spectralNorm (g 0))
      (fun j prev ↦ θ * prev + (1 - θ) * Matrix.spectralNorm (g (j + 1))) k := by rfl
@[simp, grind =] theorem emaRawThreshold_zero (θ : ℝ) (g : ℕ → Matrix (Fin m) (Fin n) ℝ) :
    emaRawThreshold θ g 0 = (1 - θ) * Matrix.spectralNorm (g 0) := by rfl
@[simp, grind =] theorem emaRawThreshold_succ (θ : ℝ) (g : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (k : ℕ) : emaRawThreshold θ g (k + 1) =
    θ * emaRawThreshold θ g k + (1 - θ) * Matrix.spectralNorm (g (k + 1)) := by rfl
/-- Bias-corrected EMA threshold `\tau_k = \hat{\tau}_k / (1 - θ^{k+1})` (`eq:ema_clip`). -/
def emaThreshold (θ : ℝ) (g : ℕ → Matrix (Fin m) (Fin n) ℝ) (k : ℕ) : ℝ :=
  emaRawThreshold θ g k / (1 - θ ^ (k + 1))
theorem emaThreshold_def (θ : ℝ) (g : ℕ → Matrix (Fin m) (Fin n) ℝ) :
    emaThreshold θ g = fun k ↦ emaRawThreshold θ g k / (1 - θ ^ (k + 1)) := by rfl
theorem emaThreshold_apply (θ : ℝ) (g : ℕ → Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    emaThreshold θ g k = emaRawThreshold θ g k / (1 - θ ^ (k + 1)) := by rfl
/-- Initial EMA threshold at `k = 0`: `\tau_0 = \sigma_{\max}(G_0)` for `θ ≠ 1`. -/
theorem emaThreshold_zero {θ : ℝ} (hθ : θ ≠ 1) (g : ℕ → Matrix (Fin m) (Fin n) ℝ) :
    emaThreshold θ g 0 = Matrix.spectralNorm (g 0) := by
  rw [emaThreshold_apply, emaRawThreshold_zero, pow_one,
    mul_div_cancel_left₀ _ (sub_ne_zero.mpr hθ.symm)]
/-- Closed-form geometric sum formula for `emaRawThreshold`. -/
theorem emaRawThreshold_eq_sum (θ : ℝ) (g : ℕ → Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    emaRawThreshold θ g k =
      (1 - θ) * ∑ j ∈ Finset.range (k + 1), θ ^ (k - j) * Matrix.spectralNorm (g j) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hs :
          θ * ((1 - θ) * ∑ j ∈ Finset.range (k + 1), θ ^ (k - j) * Matrix.spectralNorm (g j)) =
          (1 - θ) * ∑ j ∈ Finset.range (k + 1), θ ^ (k + 1 - j) * Matrix.spectralNorm (g j) := by
        rw [mul_left_comm]; congr 1; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j h ↦ by
          rw [← mul_assoc, Nat.sub_add_comm (Nat.lt_succ_iff.mp (Finset.mem_range.mp h)), pow_succ']
      rw [emaRawThreshold_succ, ih, hs]
      conv_rhs => rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
      ring

section EMABounds
variable {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
include hθ0 hθ1
private lemma le_emaThreshold_of {g : ℕ → Matrix (Fin m) (Fin n) ℝ} {k : ℕ} {a : ℝ}
    (ha : ∀ j ≤ k, a ≤ Matrix.spectralNorm (g j)) : a ≤ emaThreshold θ g k := by
  rw [emaThreshold_apply, le_div_iff₀ (one_sub_pow_succ_pos hθ0 hθ1 k), emaRawThreshold_eq_sum,
    ← one_sub_mul_sum_pow_sub θ k, mul_comm a, mul_assoc,
    mul_le_mul_iff_right₀ (sub_pos.mpr hθ1), Finset.sum_mul]
  exact Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
    (ha j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) (pow_nonneg hθ0 _)
private lemma emaThreshold_le_of {g : ℕ → Matrix (Fin m) (Fin n) ℝ} {k : ℕ} {b : ℝ}
    (hb : ∀ j ≤ k, Matrix.spectralNorm (g j) ≤ b) : emaThreshold θ g k ≤ b := by
  rw [emaThreshold_apply, div_le_iff₀ (one_sub_pow_succ_pos hθ0 hθ1 k), emaRawThreshold_eq_sum,
    ← one_sub_mul_sum_pow_sub θ k, mul_comm b, mul_assoc,
    mul_le_mul_iff_right₀ (sub_pos.mpr hθ1), Finset.sum_mul]
  exact Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
    (hb j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) (pow_nonneg hθ0 _)
/-- Nonnegativity of `emaThreshold` for `0 ≤ θ < 1`. -/
theorem emaThreshold_nonneg (g : ℕ → Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    0 ≤ emaThreshold θ g k :=
  le_emaThreshold_of hθ0 hθ1 fun _ _ ↦ Matrix.spectralNorm_nonneg _
/-- Constant invariance of `emaThreshold`: if `\sigma_{\max}(G_j) = c` for `j ≤ k`, `\tau_k = c`. -/
theorem emaThreshold_const {g : ℕ → Matrix (Fin m) (Fin n) ℝ} {k : ℕ} {c : ℝ}
    (hc : ∀ j ≤ k, Matrix.spectralNorm (g j) = c) : emaThreshold θ g k = c :=
  le_antisymm (emaThreshold_le_of hθ0 hθ1 fun j hj ↦ (hc j hj).le)
    (le_emaThreshold_of hθ0 hθ1 fun j hj ↦ (hc j hj).ge)
/-- Lower range bound on `emaThreshold`: `\min_{j ≤ k} \sigma_{\max}(G_j) ≤ \tau_k`. -/
theorem inf'_le_emaThreshold (g : ℕ → Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.mpr k.succ_pos⟩
        (fun j ↦ Matrix.spectralNorm (g j)) ≤
      emaThreshold θ g k := le_emaThreshold_of hθ0 hθ1 fun _ hj ↦
  Finset.inf'_le (fun i ↦ Matrix.spectralNorm (g i)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
/-- Upper range bound on `emaThreshold`: `\tau_k ≤ \max_{j ≤ k} \sigma_{\max}(G_j)`. -/
theorem emaThreshold_le_sup' (g : ℕ → Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    emaThreshold θ g k ≤ (Finset.range (k + 1)).sup'
      ⟨0, Finset.mem_range.mpr k.succ_pos⟩ (fun j ↦ Matrix.spectralNorm (g j)) :=
  emaThreshold_le_of hθ0 hθ1 fun _ hj ↦
    Finset.le_sup' (fun i ↦ Matrix.spectralNorm (g i)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
end EMABounds

/-- Momentum sequence `B_k` of SGDM with EMA spectral clipping (`alg:SGDM_ema`, `B_{-1} = 0`). -/
def sgdmEmaMomentum (β θ τInit : ℝ) (g : ℕ → Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    Matrix (Fin m) (Fin n) ℝ := Nat.rec ((1 - β) • spectralClip τInit (g 0))
  (fun j prev ↦ β • prev + (1 - β) • spectralClip (emaThreshold θ g j) (g (j + 1))) k
theorem sgdmEmaMomentum_def (β θ τInit : ℝ) (g : ℕ → Matrix (Fin m) (Fin n) ℝ) :
    sgdmEmaMomentum β θ τInit g = fun k ↦ Nat.rec ((1 - β) • spectralClip τInit (g 0))
      (fun j p ↦ β • p + (1 - β) • spectralClip (emaThreshold θ g j) (g (j + 1))) k := by rfl
@[simp, grind =] theorem sgdmEmaMomentum_zero (β θ τInit : ℝ) (g : ℕ → Matrix (Fin m) (Fin n) ℝ) :
    sgdmEmaMomentum β θ τInit g 0 = (1 - β) • spectralClip τInit (g 0) := by rfl
@[simp, grind =] theorem sgdmEmaMomentum_succ (β θ τInit : ℝ)
    (g : ℕ → Matrix (Fin m) (Fin n) ℝ) (k : ℕ) : sgdmEmaMomentum β θ τInit g (k + 1) =
    β • sgdmEmaMomentum β θ τInit g k +
      (1 - β) • spectralClip (emaThreshold θ g k) (g (k + 1)) := by rfl
/-- Iterate sequence `X_k` of SGDM with EMA spectral clipping (`alg:SGDM_ema`). -/
def sgdmEmaIterates (X₀ : Matrix (Fin m) (Fin n) ℝ) (η β θ τInit : ℝ)
    (g : ℕ → Matrix (Fin m) (Fin n) ℝ) (k : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  Nat.rec X₀ (fun j prev ↦ prev - η • sgdmEmaMomentum β θ τInit g j) k
theorem sgdmEmaIterates_def (X₀ : Matrix (Fin m) (Fin n) ℝ) (η β θ τInit : ℝ)
    (g : ℕ → Matrix (Fin m) (Fin n) ℝ) : sgdmEmaIterates X₀ η β θ τInit g =
      fun k ↦ Nat.rec X₀ (fun j prev ↦ prev - η • sgdmEmaMomentum β θ τInit g j) k := by rfl
@[simp, grind =] theorem sgdmEmaIterates_zero (X₀ : Matrix (Fin m) (Fin n) ℝ) (η β θ τInit : ℝ)
    (g : ℕ → Matrix (Fin m) (Fin n) ℝ) : sgdmEmaIterates X₀ η β θ τInit g 0 = X₀ := by rfl
@[simp, grind =] theorem sgdmEmaIterates_succ (X₀ : Matrix (Fin m) (Fin n) ℝ) (η β θ τInit : ℝ)
    (g : ℕ → Matrix (Fin m) (Fin n) ℝ) (k : ℕ) : sgdmEmaIterates X₀ η β θ τInit g (k + 1) =
    sgdmEmaIterates X₀ η β θ τInit g k - η • sgdmEmaMomentum β θ τInit g k := by rfl
/-- Specification predicate for **Algorithm 1 (`alg:SGDM_ema`)**. -/
def IsSGDMEma (X B G : ℕ → Matrix (Fin m) (Fin n) ℝ) (η β θ τInit : ℝ) (τ : ℕ → ℝ) : Prop :=
  B 0 = (1 - β) • spectralClip τInit (G 0) ∧ (∀ k, B (k + 1) =
    β • B k + (1 - β) • spectralClip (τ k) (G (k + 1))) ∧
    (∀ k, X (k + 1) = X k - η • B k) ∧ (∀ k, τ k = emaThreshold θ G k)
theorem isSGDMEma_def (X B G : ℕ → Matrix (Fin m) (Fin n) ℝ) (η β θ τInit : ℝ) (τ : ℕ → ℝ) :
    IsSGDMEma X B G η β θ τInit τ = (B 0 = (1 - β) • spectralClip τInit (G 0) ∧
      (∀ k, B (k + 1) = β • B k + (1 - β) • spectralClip (τ k) (G (k + 1))) ∧
      (∀ k, X (k + 1) = X k - η • B k) ∧ (∀ k, τ k = emaThreshold θ G k)) := by rfl
@[simp, grind =] theorem isSGDMEma_iff {X B G : ℕ → Matrix (Fin m) (Fin n) ℝ}
    {η β θ τInit : ℝ} {τ : ℕ → ℝ} : IsSGDMEma X B G η β θ τInit τ ↔
    B 0 = (1 - β) • spectralClip τInit (G 0) ∧ (∀ k, B (k + 1) =
      β • B k + (1 - β) • spectralClip (τ k) (G (k + 1))) ∧
      (∀ k, X (k + 1) = X k - η • B k) ∧ (∀ k, τ k = emaThreshold θ G k) := Iff.rfl
/-- `sgdmEmaIterates` and `sgdmEmaMomentum` satisfy `IsSGDMEma`. -/
theorem isSGDMEma_sgdmEmaIterates (X₀ : Matrix (Fin m) (Fin n) ℝ) (η β θ τInit : ℝ)
    (g : ℕ → Matrix (Fin m) (Fin n) ℝ) :
    IsSGDMEma (sgdmEmaIterates X₀ η β θ τInit g) (sgdmEmaMomentum β θ τInit g) g
      η β θ τInit (emaThreshold θ g) := ⟨by rfl, fun _ ↦ by rfl, fun _ ↦ by rfl, fun _ ↦ by rfl⟩

private lemma sgdm_range_bounds {X B G : ℕ → Matrix (Fin m) (Fin n) ℝ}
    {η β τInit : ℝ} {τ : ℕ → ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hB0 : B 0 = (1 - β) • spectralClip τInit (G 0))
    (hBsucc : ∀ j, B (j + 1) = β • B j + (1 - β) • spectralClip (τ j) (G (j + 1)))
    (hXsucc : ∀ j, X (j + 1) = X j - η • B j) (hτInit : 0 ≤ τInit) (hτ : ∀ j, 0 ≤ τ j) (k : ℕ) :
    let M := (insert τInit ((Finset.range k).image τ)).max' (Finset.insert_nonempty _ _)
    Matrix.spectralNorm (B k) ≤ M ∧ ‖B k‖ ≤ Real.sqrt (min m n : ℝ) * M ∧
      ‖X k - X 0‖ ≤ (k : ℝ) * |η| * Real.sqrt (min m n : ℝ) * M := by
  set M := (insert τInit ((Finset.range k).image τ)).max' (Finset.insert_nonempty _ _)
  have hI : τInit ≤ M := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  have hT : ∀ j < k, τ j ≤ M := fun _ hj ↦ Finset.le_max' _ _
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem τ (Finset.mem_range.mpr hj)))
  have h0 : 0 ≤ 1 - β := sub_nonneg.mpr hβ1
  have hstep : ∀ {A : Matrix (Fin m) (Fin n) ℝ} (G' : Matrix (Fin m) (Fin n) ℝ) {c : ℝ},
      0 ≤ c → c ≤ M → Matrix.spectralNorm A ≤ M → ‖A‖ ≤ Real.sqrt (min m n : ℝ) * M →
      Matrix.spectralNorm (β • A + (1 - β) • spectralClip c G') ≤ M ∧
        ‖β • A + (1 - β) • spectralClip c G'‖ ≤ Real.sqrt (min m n : ℝ) * M := by
    intro A G' c hc0 hcM hAs hAf
    have hs := (frobenius_norm_spectralClip_le_sqrt_min_mul hc0 G').trans
      (mul_le_mul_of_nonneg_left hcM (Real.sqrt_nonneg _))
    refine ⟨(Matrix.spectralNorm_add_le _ _).trans ?_, (norm_add_le _ _).trans ?_⟩
    · rw [Matrix.spectralNorm_smul, Matrix.spectralNorm_smul, abs_of_nonneg hβ0, abs_of_nonneg h0]
      nlinarith [spectralNorm_spectralClip_le hc0 G']
    · rw [norm_smul, norm_smul, Real.norm_of_nonneg hβ0, Real.norm_of_nonneg h0]; nlinarith
  clear_value M; induction k with
  | zero =>
      have hz := hstep (A := 0) (G 0) hτInit hI
        (by simpa using hτInit.trans hI)
        (by simpa using mul_nonneg (Real.sqrt_nonneg _) (hτInit.trans hI))
      rw [smul_zero, zero_add, ← hB0] at hz; exact ⟨hz.1, hz.2, by simp⟩
  | succ k ih =>
      obtain ⟨ihs, ihf, ihd⟩ := ih fun j hj ↦ hT j (Nat.lt_succ_of_lt hj)
      have hk := hstep (G (k + 1)) (hτ k) (hT k (Nat.lt_succ_self k)) ihs ihf
      rw [← hBsucc k] at hk; refine ⟨hk.1, hk.2, ?_⟩
      rw [hXsucc k, show X k - η • B k - X 0 = (X k - X 0) - η • B k by abel]
      refine (norm_sub_le _ _).trans ?_; rw [norm_smul, Real.norm_eq_abs, Nat.cast_succ]
      nlinarith [abs_nonneg η]

section EmaAlgorithmBounds
variable {X B G : ℕ → Matrix (Fin m) (Fin n) ℝ} {η β θ τInit : ℝ} {τ : ℕ → ℝ}
  (hAlg : IsSGDMEma X B G η β θ τInit τ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
  (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hτInit : 0 ≤ τInit) (k : ℕ)
include hAlg hβ0 hβ1 hθ0 hθ1 hτInit k
/-- Uniform momentum spectral-norm bound for Algorithm 1 (`alg:SGDM_ema`). -/
theorem spectralNorm_le_of_isSGDMEma : Matrix.spectralNorm (B k) ≤
    (insert τInit ((Finset.range k).image τ)).max' (Finset.insert_nonempty _ _) :=
  (sgdm_range_bounds hβ0 hβ1 hAlg.1 hAlg.2.1 hAlg.2.2.1 hτInit
    (fun j ↦ hAlg.2.2.2 j ▸ emaThreshold_nonneg hθ0 hθ1 G j) k).1
/-- Uniform momentum Frobenius-norm bound for Algorithm 1 (`alg:SGDM_ema`). -/
theorem frobenius_norm_le_of_isSGDMEma : ‖B k‖ ≤ Real.sqrt (min m n : ℝ) *
    (insert τInit ((Finset.range k).image τ)).max' (Finset.insert_nonempty _ _) :=
  (sgdm_range_bounds hβ0 hβ1 hAlg.1 hAlg.2.1 hAlg.2.2.1 hτInit
    (fun j ↦ hAlg.2.2.2 j ▸ emaThreshold_nonneg hθ0 hθ1 G j) k).2.1
/-- Iterate displacement bound `‖X_k - X_0‖_F` for Algorithm 1 (`alg:SGDM_ema`). -/
theorem norm_sub_init_le_of_isSGDMEma : ‖X k - X 0‖ ≤ (k : ℝ) * |η| * Real.sqrt (min m n : ℝ) *
    (insert τInit ((Finset.range k).image τ)).max' (Finset.insert_nonempty _ _) :=
  (sgdm_range_bounds hβ0 hβ1 hAlg.1 hAlg.2.1 hAlg.2.2.1 hτInit
    (fun j ↦ hAlg.2.2.2 j ▸ emaThreshold_nonneg hθ0 hθ1 G j) k).2.2
end EmaAlgorithmBounds
end MatrixEMA

/-! ### 2. Empirical Quantiles, Sliding Windows, and Algorithm 3 -/

/-- Empirical measure supported on a finite multiset `S : Multiset ℝ`. -/
def empiricalMeasure (S : Multiset ℝ) : Measure ℝ := ((S.card : ℝ≥0∞)⁻¹) • (S.map Measure.dirac).sum
theorem empiricalMeasure_def (S : Multiset ℝ) :
    empiricalMeasure S = ((S.card : ℝ≥0∞)⁻¹) • (S.map Measure.dirac).sum := by rfl
@[simp, grind =] theorem empiricalMeasure_zero : empiricalMeasure 0 = 0 := by
  simp [empiricalMeasure_def]
theorem empiricalMeasure_apply (S : Multiset ℝ) (A : Set ℝ) :
    empiricalMeasure S A = (S.card : ℝ≥0∞)⁻¹ * (S.map Measure.dirac).sum A := by rfl
private lemma multiset_dirac_sum_apply (S : Multiset ℝ) (A : Set ℝ) : (S.map Measure.dirac).sum A =
    (@Multiset.countP ℝ (· ∈ A) (Classical.decPred _) S : ℝ≥0∞) := by
  classical
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a T ih => rw [Multiset.map_cons, Multiset.sum_cons, add_apply, Measure.dirac_apply a A,
      ih, Multiset.countP_cons]; by_cases ha : a ∈ A <;> simp [ha, add_comm]
/-- For every nonempty multiset `S`, `empiricalMeasure S` is a probability measure. -/
theorem isProbabilityMeasure_empiricalMeasure {S : Multiset ℝ} (hS : S ≠ 0) :
    IsProbabilityMeasure (empiricalMeasure S) := by
  refine ⟨?_⟩; rw [empiricalMeasure_apply, multiset_dirac_sum_apply]
  have hc : (@Multiset.countP ℝ (· ∈ Set.univ) (Classical.decPred _) S) = S.card :=
    (@Multiset.countP_eq_card ℝ (· ∈ Set.univ) (Classical.decPred _) S).mpr fun _ _ ↦ trivial
  rw [hc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Multiset.card_pos.mpr hS).ne')
    (ENNReal.natCast_ne_top S.card)]
/-- Exact CDF formula `cdf (empiricalMeasure S) x = (S.countP (· ≤ x) : ℝ) / S.card`. -/
theorem cdf_empiricalMeasure {S : Multiset ℝ} (hS : S ≠ 0) (x : ℝ) :
    cdf (empiricalMeasure S) x = (S.countP (· ≤ x) : ℝ) / S.card := by
  have := isProbabilityMeasure_empiricalMeasure hS
  rw [cdf_eq_real, measureReal_def, empiricalMeasure_apply, multiset_dirac_sum_apply,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    ← div_eq_inv_mul]; congr 2
/-- Empirical `q`-quantile of `S`, defined via `MeasureTheory.Measure.quantile`. -/
def empiricalQuantile (S : Multiset ℝ) (q : ℝ) : ℝ := (empiricalMeasure S).quantile q
theorem empiricalQuantile_def (S : Multiset ℝ) :
    empiricalQuantile S = fun q ↦ (empiricalMeasure S).quantile q := by rfl
theorem empiricalQuantile_apply (S : Multiset ℝ) (q : ℝ) :
    empiricalQuantile S q = (empiricalMeasure S).quantile q := by rfl
@[simp, grind =] theorem empiricalQuantile_zero (q : ℝ) : empiricalQuantile 0 q = 0 := by
  rw [empiricalQuantile_apply, empiricalMeasure_zero, Measure.quantile_zero]
@[simp, grind =] theorem empiricalQuantile_of_nonpos (S : Multiset ℝ) {q : ℝ} (hq : q ≤ 0) :
    empiricalQuantile S q = 0 := by rw [empiricalQuantile_apply, Measure.quantile_of_nonpos _ hq]
@[simp, grind =] theorem empiricalQuantile_of_one_lt (S : Multiset ℝ) {q : ℝ} (hq : 1 < q) :
    empiricalQuantile S q = 0 := by rw [empiricalQuantile_apply, Measure.quantile_of_one_lt _ hq]

private lemma list_getElem_le_iff_le_countP {L : List ℝ} (hL : L.Pairwise (· ≤ ·))
    {idx : ℕ} (hidx : idx < L.length) (x : ℝ) :
    L[idx] ≤ x ↔ idx + 1 ≤ L.countP (fun y ↦ decide (y ≤ x)) := by
  induction L generalizing idx with
  | nil => simp at hidx
  | cons a t ih =>
      rw [List.pairwise_cons] at hL; cases idx with
      | zero =>
          simp only [List.getElem_cons_zero, zero_add, List.countP_cons, decide_eq_true_eq]
          refine ⟨fun h ↦ by simp [h], fun h1 ↦ ?_⟩; by_contra hnax
          have ht0 : t.countP (fun y ↦ decide (y ≤ x)) = 0 := List.countP_eq_zero.mpr fun y hy ↦
            by simp only [decide_eq_true_eq]; exact fun hyx ↦ hnax ((hL.1 y hy).trans hyx)
          simp [hnax, ht0] at h1
      | succ j =>
          have hidx' : j < t.length := Nat.lt_of_succ_lt_succ hidx
          simp only [List.getElem_cons_succ, List.countP_cons, decide_eq_true_eq, ih hL.2 hidx']
          refine ⟨fun h ↦ ?_, fun h ↦ by split_ifs at h <;> omega⟩
          have hax : a ≤ x := (hL.1 t[j] (List.getElem_mem hidx')).trans ((ih hL.2 hidx').mpr h)
          simp only [hax, ↓reduceIte]; omega

section QuantileIoc
variable {S : Multiset ℝ} (hS : S ≠ 0) {q : ℝ} (hq : q ∈ Set.Ioc (0 : ℝ) 1)
include hS hq
/-- Bounds-check lemma for the order-statistic index `Nat.ceil (q * S.card) - 1`. -/
theorem ceil_mul_card_sub_one_lt_length_sort :
    Nat.ceil (q * S.card) - 1 < (S.sort (· ≤ ·)).length := by
  have hp : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (Multiset.card_pos.mpr hS)
  have h1 := Nat.ceil_pos.mpr (mul_pos hq.1 hp)
  have h2 := Nat.ceil_le.mpr (by simpa using mul_le_mul_of_nonneg_right hq.2 hp.le)
  rw [Multiset.length_sort]; omega
/-- Unified order-statistic formula for `empiricalQuantile` on all `q ∈ Set.Ioc 0 1`. -/
theorem empiricalQuantile_eq_sort_getElem : empiricalQuantile S q =
    (S.sort (· ≤ ·))[Nat.ceil (q * S.card) - 1]'(ceil_mul_card_sub_one_lt_length_sort hS hq) := by
  let L := S.sort (· ≤ ·); let idx := Nat.ceil (q * S.card) - 1
  have hlt := ceil_mul_card_sub_one_lt_length_sort hS hq
  have hp : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (Multiset.card_pos.mpr hS)
  have hadd : idx + 1 = Nat.ceil (q * S.card) :=
    Nat.sub_add_cancel (Nat.ceil_pos.mpr (mul_pos hq.1 hp))
  have hset : {x : ℝ | q ≤ cdf (empiricalMeasure S) x} = Set.Ici (L[idx]'hlt) := by
    ext x; rw [Set.mem_ofPred_eq, cdf_empiricalMeasure hS x, le_div_iff₀ hp, ← Nat.ceil_le,
      ← hadd, mem_Ici, (by rw [(Multiset.sort_eq S (· ≤ ·)).symm, Multiset.coe_countP] :
        S.countP (· ≤ x) = L.countP (fun y ↦ decide (y ≤ x)))]
    exact (list_getElem_le_iff_le_countP (Multiset.pairwise_sort S (· ≤ ·)) hlt x).symm
  rw [empiricalQuantile_apply, Measure.quantile_def, hset, csInf_Ici]
/-- Any `q`-quantile (`q ∈ Set.Ioc 0 1`) of a nonempty multiset `S` belongs to `S`. -/
theorem empiricalQuantile_mem : empiricalQuantile S q ∈ S := by
  rw [empiricalQuantile_eq_sort_getElem hS hq, ← Multiset.mem_sort (· ≤ ·)]
  exact List.getElem_mem _
/-- Minimum bound on `empiricalQuantile S q` for `q ∈ Set.Ioc 0 1`. -/
theorem inf'_le_empiricalQuantile :
    S.toFinset.inf' (Multiset.toFinset_nonempty.mpr hS) id ≤ empiricalQuantile S q :=
  Finset.inf'_le id (Multiset.mem_toFinset.mpr (empiricalQuantile_mem hS hq))
/-- Maximum bound on `empiricalQuantile S q` for `q ∈ Set.Ioc 0 1`. -/
theorem empiricalQuantile_le_sup' :
    empiricalQuantile S q ≤ S.toFinset.sup' (Multiset.toFinset_nonempty.mpr hS) id :=
  Finset.le_sup' id (Multiset.mem_toFinset.mpr (empiricalQuantile_mem hS hq))
end QuantileIoc

/-- Nonnegativity of `empiricalQuantile` when all elements of `S` are nonnegative. -/
theorem empiricalQuantile_nonneg {S : Multiset ℝ} (hS : ∀ x ∈ S, 0 ≤ x) (q : ℝ) :
    0 ≤ empiricalQuantile S q := by
  by_cases hSne : S = 0; · subst hSne; simp
  · by_cases hq0 : q ≤ 0; · simp [hq0]
    · by_cases hq1 : 1 < q; · simp [hq1]
      · exact hS _ (empiricalQuantile_mem hSne ⟨lt_of_not_ge hq0, le_of_not_gt hq1⟩)
/-- Monotonicity of `empiricalQuantile S` on `Set.Ioc 0 1`. -/
theorem empiricalQuantile_mono (S : Multiset ℝ) :
    MonotoneOn (empiricalQuantile S) (Set.Ioc 0 1) := by
  intro q₁ hq₁ q₂ hq₂ hq; by_cases hS : S = 0; · subst hS; simp
  · rw [empiricalQuantile_eq_sort_getElem hS hq₁, empiricalQuantile_eq_sort_getElem hS hq₂]
    exact (Multiset.pairwise_sort S (· ≤ ·)).rel_get_of_le
      (a := ⟨_, ceil_mul_card_sub_one_lt_length_sort hS hq₁⟩)
      (b := ⟨_, ceil_mul_card_sub_one_lt_length_sort hS hq₂⟩)
      (Nat.sub_le_sub_right
        (Nat.ceil_le_ceil (mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg _))) 1)

section MatrixQuantile
variable {m n : ℕ}
/-- Exact size-`w` sliding window of top singular values `{\sigma_{\max}(G_j)}` ending at `k`. -/
def slidingWindow (w : ℕ) (g : ℕ → Matrix (Fin m) (Fin n) ℝ) (k : ℕ) : Multiset ℝ :=
  ((Finset.Icc (k + 1 - min (k + 1) w) k).val).map fun j ↦ Matrix.spectralNorm (g j)
theorem slidingWindow_def (w : ℕ) (g : ℕ → Matrix (Fin m) (Fin n) ℝ) : slidingWindow w g =
    fun k ↦ ((Finset.Icc (k + 1 - min (k + 1) w) k).val).map fun j ↦
      Matrix.spectralNorm (g j) := by rfl
theorem slidingWindow_apply (w : ℕ) (g : ℕ → Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    slidingWindow w g k =
      ((Finset.Icc (k + 1 - min (k + 1) w) k).val).map fun j ↦ Matrix.spectralNorm (g j) := by rfl
@[simp, grind =] theorem slidingWindow_zero {w : ℕ} (hw : 1 ≤ w)
    (g : ℕ → Matrix (Fin m) (Fin n) ℝ) :
    slidingWindow w g 0 = {Matrix.spectralNorm (g 0)} := by
  simp [slidingWindow_apply, min_eq_left hw]
/-- Cardinality of `slidingWindow w g k` is `min (k + 1) w`. -/
theorem slidingWindow_card (w : ℕ) (g : ℕ → Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    (slidingWindow w g k).card = min (k + 1) w := by
  rw [slidingWindow_apply, Multiset.card_map]
  change (Finset.Icc (k + 1 - min (k + 1) w) k).card = min (k + 1) w; rw [Nat.card_Icc]; omega
/-- For `1 ≤ w`, `slidingWindow w g k` is nonempty. -/
theorem slidingWindow_ne_zero {w : ℕ} (hw : 1 ≤ w) (g : ℕ → Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    slidingWindow w g k ≠ 0 := by
  rw [← Multiset.card_pos, slidingWindow_card]; exact lt_min k.succ_pos hw
/-- Every element of `slidingWindow w g k` is nonnegative. -/
theorem slidingWindow_mem_nonneg (w : ℕ) (g : ℕ → Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    ∀ x ∈ slidingWindow w g k, 0 ≤ x := by
  intro x hx; rw [slidingWindow_apply, Multiset.mem_map] at hx
  rcases hx with ⟨j, _, rfl⟩; exact Matrix.spectralNorm_nonneg _
/-- Exact sliding-window update during warm-up (`1 ≤ k < w`): inserts `\sigma_{\max}(G_k)`. -/
theorem slidingWindow_update_of_lt {w k : ℕ} (hk0 : 1 ≤ k) (hkw : k < w)
    (g : ℕ → Matrix (Fin m) (Fin n) ℝ) :
    slidingWindow w g k = slidingWindow w g (k - 1) + {Matrix.spectralNorm (g k)} := by
  have hm2 : min (k - 1 + 1) w = k := by rw [Nat.sub_add_cancel hk0]; exact min_eq_left hkw.le
  rw [slidingWindow_apply, slidingWindow_apply, min_eq_left hkw, hm2, Nat.sub_self,
    Nat.sub_add_cancel hk0, Nat.sub_self, show Finset.Icc 0 k = insert k (Finset.Icc 0 (k - 1)) by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.insert_val_of_notMem (by simp; omega), Multiset.map_cons, ← Multiset.singleton_add,
    add_comm]
/-- Exact sliding-window update once full (`1 ≤ w ≤ k`): inserts `\sigma_{\max}(G_k)` and erases
`\sigma_{\max}(G_{k - w})`. -/
theorem slidingWindow_update_of_le {w k : ℕ} (hw : 1 ≤ w) (hwk : w ≤ k)
    (g : ℕ → Matrix (Fin m) (Fin n) ℝ) : slidingWindow w g k =
    (slidingWindow w g (k - 1) + {Matrix.spectralNorm (g k)}).erase
      (Matrix.spectralNorm (g (k - w))) := by
  have hm2 : min (k - 1 + 1) w = w := by
    rw [Nat.sub_add_cancel (hw.trans hwk)]; exact min_eq_right hwk
  have hval : (Finset.Icc (k - w) (k - 1)).val + {k} =
      (k - w) ::ₘ (Finset.Icc (k + 1 - w) k).val := by
    rw [add_comm, Multiset.singleton_add, ← Finset.insert_val_of_notMem (by simp; omega),
      ← show Finset.Icc (k - w) k = insert k (Finset.Icc (k - w) (k - 1)) by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      show Finset.Icc (k - w) k = insert (k - w) (Finset.Icc (k + 1 - w) k) by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.insert_val_of_notMem (by simp; omega)]
  rw [slidingWindow_apply, slidingWindow_apply, min_eq_right (hwk.trans k.le_succ), hm2,
    Nat.sub_add_cancel (hw.trans hwk),
    ← Multiset.map_singleton (fun j ↦ Matrix.spectralNorm (g j)) k,
    ← Multiset.map_add, hval, Multiset.map_cons, Multiset.erase_cons_head]
/-- Discrepancy for `eq:quantile_clip2`/`alg:SGDM_quantile` (`neurips26_submission.tex:414,1232`):
the `k - w - 1` rule at `k = w` tries to erase `G_{-1}`, leaving `w + 1` elements. -/
theorem quantileWindow_off_by_one_card {w : ℕ} (G : ℤ → Matrix (Fin m) (Fin n) ℝ)
    (hdist : ∀ j : ℕ, j ≤ w → Matrix.spectralNorm (G (-1)) ≠ Matrix.spectralNorm (G j)) :
    let SPrev := ((Finset.range w).val).map fun j : ℕ ↦ Matrix.spectralNorm (G j)
    ((SPrev + {Matrix.spectralNorm (G w)}).erase
      (Matrix.spectralNorm (G ((w : ℤ) - w - 1)))).card = w + 1 := by
  intro SPrev
  have hnot : Matrix.spectralNorm (G (-1)) ∉ SPrev + {Matrix.spectralNorm (G w)} := by
    simp only [SPrev, Multiset.mem_add, Multiset.mem_map, Finset.mem_val, Finset.mem_range,
      Multiset.mem_singleton, not_or]
    exact ⟨fun ⟨j, hj, h⟩ ↦ hdist j hj.le h.symm, hdist w le_rfl⟩
  rw [show ((w : ℤ) - w - 1) = -1 by ring, Multiset.erase_of_notMem hnot,
    Multiset.card_add, Multiset.card_singleton]; simp [SPrev]
/-- Explicit witness refuting the literal `k - w - 1` window-size claim at `k = w` (`w ≥ 1`). -/
theorem exists_quantileWindow_off_by_one_witness {w : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hw : 1 ≤ w) :
    ∃ G : ℤ → Matrix (Fin m) (Fin n) ℝ,
      let SPrev := ((Finset.range w).val).map fun j : ℕ ↦ Matrix.spectralNorm (G j)
      SPrev.card = w ∧ ((SPrev + {Matrix.spectralNorm (G w)}).erase
        (Matrix.spectralNorm (G ((w : ℤ) - w - 1)))).card = w + 1 ∧
      (slidingWindow w (fun j : ℕ ↦ G j) w).card = w ∧
      slidingWindow w (fun j : ℕ ↦ G j) w ≠ 0 := by
  let E₀ : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then 1 else 0
  let G : ℤ → Matrix (Fin m) (Fin n) ℝ := fun k ↦ if k < 0 then E₀ else 0
  have hE₀ : Matrix.spectralNorm E₀ ≠ 0 := fun h0 ↦ by
    have hv := Matrix.norm_toEuclideanLin_le_spectralNorm E₀ (EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ))
    rw [h0, zero_mul, norm_le_zero_iff] at hv
    simpa [E₀, Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
      congr_fun (congrArg WithLp.ofLp hv) ⟨0, hm⟩
  refine ⟨G, by simp, quantileWindow_off_by_one_card G fun j _ ↦ ?_,
    by rw [slidingWindow_card]; exact min_eq_right (Nat.le_succ w), slidingWindow_ne_zero hw _ w⟩
  simpa [G, not_lt.mpr (Int.natCast_nonneg j)] using hE₀

/-- Momentum sequence `B_k` of SGDM with quantile spectral clipping (`alg:SGDM_quantile`). -/
def sgdmQuantileMomentum (β q : ℝ) (w : ℕ) (g : ℕ → Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    Matrix (Fin m) (Fin n) ℝ := Nat.rec 0 (fun j prev ↦
  β • prev + (1 - β) • spectralClip (empiricalQuantile (slidingWindow w g j) q) (g (j + 1))) k
theorem sgdmQuantileMomentum_def (β q : ℝ) (w : ℕ) (g : ℕ → Matrix (Fin m) (Fin n) ℝ) :
    sgdmQuantileMomentum β q w g = fun k ↦ Nat.rec 0 (fun j prev ↦ β • prev +
      (1 - β) • spectralClip (empiricalQuantile (slidingWindow w g j) q) (g (j + 1))) k := by rfl
@[simp, grind =] theorem sgdmQuantileMomentum_zero (β q : ℝ) (w : ℕ)
    (g : ℕ → Matrix (Fin m) (Fin n) ℝ) : sgdmQuantileMomentum β q w g 0 = 0 := by rfl
@[simp, grind =] theorem sgdmQuantileMomentum_succ (β q : ℝ) (w : ℕ)
    (g : ℕ → Matrix (Fin m) (Fin n) ℝ) (k : ℕ) : sgdmQuantileMomentum β q w g (k + 1) =
    β • sgdmQuantileMomentum β q w g k +
      (1 - β) • spectralClip (empiricalQuantile (slidingWindow w g k) q) (g (k + 1)) := by rfl
/-- Iterate sequence `X_k` of SGDM with quantile spectral clipping (`alg:SGDM_quantile`). -/
def sgdmQuantileIterates (X₀ : Matrix (Fin m) (Fin n) ℝ) (η β q : ℝ) (w : ℕ)
    (g : ℕ → Matrix (Fin m) (Fin n) ℝ) (k : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  Nat.rec X₀ (fun j prev ↦ prev - η • sgdmQuantileMomentum β q w g j) k
theorem sgdmQuantileIterates_def (X₀ : Matrix (Fin m) (Fin n) ℝ) (η β q : ℝ) (w : ℕ)
    (g : ℕ → Matrix (Fin m) (Fin n) ℝ) : sgdmQuantileIterates X₀ η β q w g = fun k ↦
      Nat.rec X₀ (fun j prev ↦ prev - η • sgdmQuantileMomentum β q w g j) k := by rfl
@[simp, grind =] theorem sgdmQuantileIterates_zero (X₀ : Matrix (Fin m) (Fin n) ℝ) (η β q : ℝ)
    (w : ℕ) (g : ℕ → Matrix (Fin m) (Fin n) ℝ) :
    sgdmQuantileIterates X₀ η β q w g 0 = X₀ := by rfl
@[simp, grind =] theorem sgdmQuantileIterates_succ (X₀ : Matrix (Fin m) (Fin n) ℝ) (η β q : ℝ)
    (w : ℕ) (g : ℕ → Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    sgdmQuantileIterates X₀ η β q w g (k + 1) =
      sgdmQuantileIterates X₀ η β q w g k - η • sgdmQuantileMomentum β q w g k := by rfl
/-- Specification predicate for **Algorithm 3 (`alg:SGDM_quantile`)** using `slidingWindow`. -/
def IsSGDMQuantile (X B G : ℕ → Matrix (Fin m) (Fin n) ℝ) (η β q : ℝ) (w : ℕ)
    (S : ℕ → Multiset ℝ) (τ : ℕ → ℝ) : Prop :=
  B 0 = 0 ∧ (∀ k, B (k + 1) = β • B k + (1 - β) • spectralClip (τ k) (G (k + 1))) ∧
    (∀ k, X (k + 1) = X k - η • B k) ∧
    (∀ k, S k = slidingWindow w G k) ∧ (∀ k, τ k = empiricalQuantile (S k) q)
theorem isSGDMQuantile_def (X B G : ℕ → Matrix (Fin m) (Fin n) ℝ) (η β q : ℝ) (w : ℕ)
    (S : ℕ → Multiset ℝ) (τ : ℕ → ℝ) : IsSGDMQuantile X B G η β q w S τ =
    (B 0 = 0 ∧ (∀ k, B (k + 1) = β • B k + (1 - β) • spectralClip (τ k) (G (k + 1))) ∧
      (∀ k, X (k + 1) = X k - η • B k) ∧
      (∀ k, S k = slidingWindow w G k) ∧ (∀ k, τ k = empiricalQuantile (S k) q)) := by rfl
@[simp, grind =] theorem isSGDMQuantile_iff {X B G : ℕ → Matrix (Fin m) (Fin n) ℝ}
    {η β q : ℝ} {w : ℕ} {S : ℕ → Multiset ℝ} {τ : ℕ → ℝ} : IsSGDMQuantile X B G η β q w S τ ↔
    B 0 = 0 ∧ (∀ k, B (k + 1) = β • B k + (1 - β) • spectralClip (τ k) (G (k + 1))) ∧
      (∀ k, X (k + 1) = X k - η • B k) ∧
      (∀ k, S k = slidingWindow w G k) ∧ (∀ k, τ k = empiricalQuantile (S k) q) := Iff.rfl
/-- `sgdmQuantileIterates` and `sgdmQuantileMomentum` satisfy `IsSGDMQuantile`. -/
theorem isSGDMQuantile_sgdmQuantileIterates (X₀ : Matrix (Fin m) (Fin n) ℝ) (η β q : ℝ) (w : ℕ)
    (g : ℕ → Matrix (Fin m) (Fin n) ℝ) :
    IsSGDMQuantile (sgdmQuantileIterates X₀ η β q w g) (sgdmQuantileMomentum β q w g) g
      η β q w (slidingWindow w g) (fun k ↦ empiricalQuantile (slidingWindow w g k) q) :=
  ⟨by rfl, fun _ ↦ by rfl, fun _ ↦ by rfl, fun _ ↦ by rfl, fun _ ↦ by rfl⟩

section QuantileAlgorithmBounds
variable {X B G : ℕ → Matrix (Fin m) (Fin n) ℝ} {η β q : ℝ} {w : ℕ} {S : ℕ → Multiset ℝ}
  {τ : ℕ → ℝ} (hAlg : IsSGDMQuantile X B G η β q w S τ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (k : ℕ)
include hAlg hβ0 hβ1 k
/-- Uniform momentum spectral-norm bound for Algorithm 3 (`alg:SGDM_quantile`). -/
theorem spectralNorm_le_of_isSGDMQuantile : Matrix.spectralNorm (B k) ≤
    (insert 0 ((Finset.range k).image τ)).max' (Finset.insert_nonempty _ _) :=
  (sgdm_range_bounds hβ0 hβ1 (by rw [hAlg.1, spectralClip_zero_threshold, smul_zero]) hAlg.2.1
    hAlg.2.2.1 le_rfl (fun j ↦ hAlg.2.2.2.2 j ▸ hAlg.2.2.2.1 j ▸
      empiricalQuantile_nonneg (slidingWindow_mem_nonneg w G j) q) k).1
/-- Uniform momentum Frobenius-norm bound for Algorithm 3 (`alg:SGDM_quantile`). -/
theorem frobenius_norm_le_of_isSGDMQuantile : ‖B k‖ ≤ Real.sqrt (min m n : ℝ) *
    (insert 0 ((Finset.range k).image τ)).max' (Finset.insert_nonempty _ _) :=
  (sgdm_range_bounds hβ0 hβ1 (by rw [hAlg.1, spectralClip_zero_threshold, smul_zero]) hAlg.2.1
    hAlg.2.2.1 le_rfl (fun j ↦ hAlg.2.2.2.2 j ▸ hAlg.2.2.2.1 j ▸
      empiricalQuantile_nonneg (slidingWindow_mem_nonneg w G j) q) k).2.1
/-- Iterate displacement bound `‖X_k - X_0‖_F` for Algorithm 3 (`alg:SGDM_quantile`). -/
theorem norm_sub_init_le_of_isSGDMQuantile : ‖X k - X 0‖ ≤ (k : ℝ) * |η| * Real.sqrt (min m n : ℝ) *
    (insert 0 ((Finset.range k).image τ)).max' (Finset.insert_nonempty _ _) :=
  (sgdm_range_bounds hβ0 hβ1 (by rw [hAlg.1, spectralClip_zero_threshold, smul_zero]) hAlg.2.1
    hAlg.2.2.1 le_rfl (fun j ↦ hAlg.2.2.2.2 j ▸ hAlg.2.2.2.1 j ▸
      empiricalQuantile_nonneg (slidingWindow_mem_nonneg w G j) q) k).2.2
end QuantileAlgorithmBounds
end MatrixQuantile

/-! ### 3. Layer-wise Adaptive Spectral Clipping (`sec:layerwise_ema`) -/
section LayerwiseAdaptive
variable {L : ℕ} {m n : Fin L → ℕ}
/-- Per-layer EMA threshold `\tau_k^{(\ell)}` (`sec:layerwise_ema`) for `L` heterogeneous layers. -/
def layerwiseEmaThreshold (θ : ℝ) (G : ℕ → (ℓ : Fin L) → Matrix (Fin (m ℓ)) (Fin (n ℓ)) ℝ)
    (k : ℕ) (ℓ : Fin L) : ℝ := emaThreshold θ (fun j ↦ G j ℓ) k
theorem layerwiseEmaThreshold_def (θ : ℝ) (G : ℕ → (ℓ : Fin L) → Matrix (Fin (m ℓ)) (Fin (n ℓ)) ℝ)
    (k : ℕ) : layerwiseEmaThreshold θ G k = fun ℓ ↦ emaThreshold θ (fun j ↦ G j ℓ) k := by rfl
@[simp, grind =] theorem layerwiseEmaThreshold_apply (θ : ℝ)
    (G : ℕ → (ℓ : Fin L) → Matrix (Fin (m ℓ)) (Fin (n ℓ)) ℝ) (k : ℕ) (ℓ : Fin L) :
    layerwiseEmaThreshold θ G k ℓ = emaThreshold θ (fun j ↦ G j ℓ) k := by rfl
/-- Per-layer sliding-window quantile threshold `\tau_k^{(\ell)}` (`sec:layerwise_ema`). -/
def layerwiseQuantileThreshold (q : ℝ) (w : ℕ)
    (G : ℕ → (ℓ : Fin L) → Matrix (Fin (m ℓ)) (Fin (n ℓ)) ℝ) (k : ℕ) (ℓ : Fin L) : ℝ :=
  empiricalQuantile (slidingWindow w (fun j ↦ G j ℓ) k) q
theorem layerwiseQuantileThreshold_def (q : ℝ) (w : ℕ)
    (G : ℕ → (ℓ : Fin L) → Matrix (Fin (m ℓ)) (Fin (n ℓ)) ℝ) (k : ℕ) :
    layerwiseQuantileThreshold q w G k =
      fun ℓ ↦ empiricalQuantile (slidingWindow w (fun j ↦ G j ℓ) k) q := by rfl
@[simp, grind =] theorem layerwiseQuantileThreshold_apply (q : ℝ) (w : ℕ)
    (G : ℕ → (ℓ : Fin L) → Matrix (Fin (m ℓ)) (Fin (n ℓ)) ℝ) (k : ℕ) (ℓ : Fin L) :
    layerwiseQuantileThreshold q w G k ℓ =
      empiricalQuantile (slidingWindow w (fun j ↦ G j ℓ) k) q := by rfl
/-- Layer-wise full spectral clipping (`sec:layerwise_ema`). -/
def layerwiseSpectralClip (τ : Fin L → ℝ) (G : (ℓ : Fin L) → Matrix (Fin (m ℓ)) (Fin (n ℓ)) ℝ)
    (ℓ : Fin L) : Matrix (Fin (m ℓ)) (Fin (n ℓ)) ℝ := spectralClip (τ ℓ) (G ℓ)
theorem layerwiseSpectralClip_def (τ : Fin L → ℝ)
    (G : (ℓ : Fin L) → Matrix (Fin (m ℓ)) (Fin (n ℓ)) ℝ) :
    layerwiseSpectralClip τ G = fun ℓ ↦ spectralClip (τ ℓ) (G ℓ) := by rfl
@[simp, grind =] theorem layerwiseSpectralClip_apply (τ : Fin L → ℝ)
    (G : (ℓ : Fin L) → Matrix (Fin (m ℓ)) (Fin (n ℓ)) ℝ) (ℓ : Fin L) :
    layerwiseSpectralClip τ G ℓ = spectralClip (τ ℓ) (G ℓ) := by rfl
/-- Layer-wise truncated-SVD spectral clipping (`sec:layerwise_ema`, Algorithm 2 per layer). -/
def layerwiseSpectralClipTruncated (τ : Fin L → ℝ) (r : Fin L → ℕ)
    (G : (ℓ : Fin L) → Matrix (Fin (m ℓ)) (Fin (n ℓ)) ℝ) (ℓ : Fin L) :
    Matrix (Fin (m ℓ)) (Fin (n ℓ)) ℝ := spectralClipTruncated (τ ℓ) (r ℓ) (G ℓ)
theorem layerwiseSpectralClipTruncated_def (τ : Fin L → ℝ) (r : Fin L → ℕ)
    (G : (ℓ : Fin L) → Matrix (Fin (m ℓ)) (Fin (n ℓ)) ℝ) : layerwiseSpectralClipTruncated τ r G =
    fun ℓ ↦ spectralClipTruncated (τ ℓ) (r ℓ) (G ℓ) := by rfl
@[simp, grind =] theorem layerwiseSpectralClipTruncated_apply (τ : Fin L → ℝ) (r : Fin L → ℕ)
    (G : (ℓ : Fin L) → Matrix (Fin (m ℓ)) (Fin (n ℓ)) ℝ) (ℓ : Fin L) :
    layerwiseSpectralClipTruncated τ r G ℓ = spectralClipTruncated (τ ℓ) (r ℓ) (G ℓ) := by rfl
/-- Nonnegativity of `layerwiseEmaThreshold` for `0 ≤ θ < 1`. -/
theorem layerwiseEmaThreshold_nonneg {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (G : ℕ → (ℓ : Fin L) → Matrix (Fin (m ℓ)) (Fin (n ℓ)) ℝ) (k : ℕ) (ℓ : Fin L) :
    0 ≤ layerwiseEmaThreshold θ G k ℓ := emaThreshold_nonneg hθ0 hθ1 (fun j ↦ G j ℓ) k
/-- Nonnegativity of `layerwiseQuantileThreshold`. -/
theorem layerwiseQuantileThreshold_nonneg (q : ℝ) (w : ℕ)
    (G : ℕ → (ℓ : Fin L) → Matrix (Fin (m ℓ)) (Fin (n ℓ)) ℝ) (k : ℕ) (ℓ : Fin L) :
    0 ≤ layerwiseQuantileThreshold q w G k ℓ :=
  empiricalQuantile_nonneg (slidingWindow_mem_nonneg w (fun j ↦ G j ℓ) k) q
section LayerwiseBounds
variable {τ : Fin L → ℝ} (hτ : ∀ ℓ, 0 ≤ τ ℓ)
  (G : (ℓ : Fin L) → Matrix (Fin (m ℓ)) (Fin (n ℓ)) ℝ) (ℓ : Fin L)
include hτ G ℓ
/-- Per-layer spectral-norm bound under `layerwiseSpectralClip`. -/
theorem spectralNorm_layerwiseSpectralClip_le :
    Matrix.spectralNorm (layerwiseSpectralClip τ G ℓ) ≤ τ ℓ :=
  spectralNorm_spectralClip_le (hτ ℓ) (G ℓ)
/-- Per-layer Frobenius-norm bound `‖C_{τ^{(\ell)}}(G^{(\ell)})‖_F ≤ √(min m_ℓ n_ℓ) * τ_ℓ`. -/
theorem frobenius_norm_layerwiseSpectralClip_le_sqrt_min_mul :
    ‖layerwiseSpectralClip τ G ℓ‖ ≤ Real.sqrt (min (m ℓ) (n ℓ) : ℝ) * τ ℓ :=
  frobenius_norm_spectralClip_le_sqrt_min_mul (hτ ℓ) (G ℓ)
/-- Per-layer Frobenius-norm contraction `‖C_{τ^{(\ell)}}(G^{(\ell)})‖_F ≤ ‖G^{(\ell)}‖_F`. -/
theorem frobenius_norm_layerwiseSpectralClip_le : ‖layerwiseSpectralClip τ G ℓ‖ ≤ ‖G ℓ‖ :=
  frobenius_norm_spectralClip_le (hτ ℓ) (G ℓ)
end LayerwiseBounds
section LayerwiseTruncated
variable {τ : Fin L → ℝ} {r : Fin L → ℕ} (hτ : ∀ ℓ, 0 ≤ τ ℓ)
  {G : (ℓ : Fin L) → Matrix (Fin (m ℓ)) (Fin (n ℓ)) ℝ} (ℓ : Fin L)
  (hr : (Matrix.toEuclideanLin (G ℓ)).singularValues (r ℓ) ≤ τ ℓ)
include hτ hr
/-- Layer-wise truncated-SVD agrees with full spectral clipping when
`\sigma_{r_\ell}(G^{(\ell)}) ≤ \tau^{(\ell)}`. -/
theorem layerwiseSpectralClipTruncated_eq_layerwiseSpectralClip :
    layerwiseSpectralClipTruncated τ r G ℓ = layerwiseSpectralClip τ G ℓ :=
  spectralClipTruncated_eq_spectralClip_of_singularValues_le (hτ ℓ) hr
/-- Per-layer spectral-norm bound under `layerwiseSpectralClipTruncated`. -/
theorem spectralNorm_layerwiseSpectralClipTruncated_le :
    Matrix.spectralNorm (layerwiseSpectralClipTruncated τ r G ℓ) ≤ τ ℓ :=
  (layerwiseSpectralClipTruncated_eq_layerwiseSpectralClip hτ ℓ hr).symm ▸
    spectralNorm_layerwiseSpectralClip_le hτ G ℓ
end LayerwiseTruncated
end LayerwiseAdaptive

/-! ### 4. Trace Regression Objective and Smoothness (`eq:trace_reg`) -/

/-- **Trace Regression Objective** (`eq:trace_reg`): `(1 / N) ∑ i, (⟪A_i, X⟫_ℝ - b_i)^2`. -/
def traceRegressionObj {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ) (b : Fin N → ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : ℝ := (N : ℝ)⁻¹ * ∑ i : Fin N, (⟪A i, X⟫_ℝ - b i) ^ 2
theorem traceRegressionObj_def {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ) (b : Fin N → ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    traceRegressionObj A b X = (N : ℝ)⁻¹ * ∑ i : Fin N, (⟪A i, X⟫_ℝ - b i) ^ 2 := by rfl
@[simp, grind =] theorem traceRegressionObj_zero_samples {n : ℕ}
    (A : Fin 0 → Matrix (Fin n) (Fin n) ℝ) (b : Fin 0 → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    traceRegressionObj A b X = 0 := by simp [traceRegressionObj_def]
/-- Exact Frobenius gradient `(2 / N) • ∑ i, (⟪A_i, X⟫_ℝ - b_i) • A_i` of `traceRegressionObj`. -/
def traceRegressionGrad {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ) (b : Fin N → ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (2 / (N : ℝ)) • ∑ i : Fin N, (⟪A i, X⟫_ℝ - b i) • A i
theorem traceRegressionGrad_def {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ) (b : Fin N → ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    traceRegressionGrad A b X = (2 / (N : ℝ)) • ∑ i : Fin N, (⟪A i, X⟫_ℝ - b i) • A i := by rfl
@[simp, grind =] theorem traceRegressionGrad_zero_samples {n : ℕ}
    (A : Fin 0 → Matrix (Fin n) (Fin n) ℝ) (b : Fin 0 → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    traceRegressionGrad A b X = 0 := by simp [traceRegressionGrad_def]

section TraceProps
variable {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ) (b : Fin N → ℝ)
/-- Nonnegativity of `traceRegressionObj`. -/
theorem traceRegressionObj_nonneg (X : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ traceRegressionObj A b X :=
  mul_nonneg (inv_nonneg.mpr N.cast_nonneg) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
/-- `traceRegressionObj A b` is bounded below on `Matrix (Fin n) (Fin n) ℝ`. -/
theorem bddBelow_range_traceRegressionObj : BddBelow (Set.range (traceRegressionObj A b)) :=
  ⟨0, Set.forall_mem_range.mpr (traceRegressionObj_nonneg A b)⟩
private lemma traceRegressionObj_taylor_eq (X Y : Matrix (Fin n) (Fin n) ℝ) :
    traceRegressionObj A b Y - traceRegressionObj A b X - ⟪traceRegressionGrad A b X, Y - X⟫_ℝ =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ⟪A i, Y - X⟫_ℝ ^ 2 := by
  have hinner : ⟪traceRegressionGrad A b X, Y - X⟫_ℝ =
      (N : ℝ)⁻¹ * ∑ i : Fin N, 2 * (⟪A i, X⟫_ℝ - b i) * ⟪A i, Y - X⟫_ℝ := by
    rw [traceRegressionGrad_def, Matrix.frobenius_inner_smul_left, conj_trivial, sum_inner,
      show (2 / (N : ℝ)) = (N : ℝ)⁻¹ * 2 by ring, mul_assoc, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by
      rw [Matrix.frobenius_inner_smul_left, conj_trivial, mul_assoc])
  rw [traceRegressionObj_def, traceRegressionObj_def, hinner, ← mul_sub, ← mul_sub,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by rw [inner_sub_right]; ring)
private lemma traceRegressionObj_taylor_bound (X Y : Matrix (Fin n) (Fin n) ℝ) :
    |traceRegressionObj A b Y - traceRegressionObj A b X - ⟪traceRegressionGrad A b X, Y - X⟫_ℝ| ≤
      ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖A i‖ ^ 2) * ‖Y - X‖ ^ 2 := by
  rw [traceRegressionObj_taylor_eq, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr N.cast_nonneg)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)), mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (inv_nonneg.mpr N.cast_nonneg)
  rw [← sq_abs ⟪A i, Y - X⟫_ℝ, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (A i) (Y - X)) 2
private lemma traceRegression_eventually_le (X : Matrix (Fin n) (Fin n) ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ Y in 𝓝 X, |traceRegressionObj A b Y - traceRegressionObj A b X -
        ⟪traceRegressionGrad A b X, Y - X⟫_ℝ| ≤ c * ‖Y - X‖ := by
  let C : ℝ := (N : ℝ)⁻¹ * ∑ i : Fin N, ‖A i‖ ^ 2; have hC : 0 ≤ C := by positivity
  rcases eq_or_lt_of_le hC with hC0 | hCpos
  · exact Eventually.of_forall fun Y ↦ ((traceRegressionObj_taylor_bound A b X Y).trans_eq
      (by change C * ‖Y - X‖ ^ 2 = 0; rw [← hC0, zero_mul])).trans (by positivity)
  · refine Filter.Eventually.mono (Metric.ball_mem_nhds X (div_pos hc hCpos)) fun Y hY ↦ ?_
    rw [dist_eq_norm] at hY; refine (traceRegressionObj_taylor_bound A b X Y).trans ?_
    rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hY.le hC).trans_eq (mul_div_cancel₀ _ hCpos.ne')) (norm_nonneg _)
private lemma traceRegressionObj_hasFDerivAt_and_apply (X : Matrix (Fin n) (Fin n) ℝ) :
    HasFDerivAt (traceRegressionObj A b) (fderiv ℝ (traceRegressionObj A b) X) X ∧
      ∀ H, fderiv ℝ (traceRegressionObj A b) X H = ⟪traceRegressionGrad A b X, H⟫_ℝ := by
  let L := LinearMap.mkContinuous
    { toFun := fun H ↦ ⟪traceRegressionGrad A b X, H⟫_ℝ
      map_add' := fun H₁ H₂ ↦ inner_add_right _ H₁ H₂
      map_smul' := fun r H ↦ by
        rw [real_inner_comm, Matrix.frobenius_inner_smul_left, conj_trivial, real_inner_comm]; rfl }
    ‖traceRegressionGrad A b X‖ fun H ↦ by simpa [Real.norm_eq_abs] using abs_real_inner_le_norm _ H
  have hL : HasFDerivAt (traceRegressionObj A b) L X := HasFDerivAt.of_isLittleO
    (Asymptotics.isLittleO_iff.mpr fun c hc ↦ (traceRegression_eventually_le A b X hc).mono
      fun Y hY ↦ by simpa [L, Real.norm_eq_abs] using hY)
  have hf : fderiv ℝ (traceRegressionObj A b) X = L := hL.fderiv
  exact ⟨hf ▸ hL, fun H ↦ by rw [hf]; rfl⟩
/-- Exact Fréchet derivative `HasFDerivAt` of `traceRegressionObj A b` under the Frobenius norm. -/
theorem traceRegressionObj_hasFDerivAt (X : Matrix (Fin n) (Fin n) ℝ) :
    HasFDerivAt (traceRegressionObj A b) (fderiv ℝ (traceRegressionObj A b) X) X :=
  (traceRegressionObj_hasFDerivAt_and_apply A b X).1
/-- Pointwise action of `fderiv ℝ (traceRegressionObj A b) X` via `traceRegressionGrad`. -/
theorem fderiv_traceRegressionObj_apply (X H : Matrix (Fin n) (Fin n) ℝ) :
    fderiv ℝ (traceRegressionObj A b) X H = ⟪traceRegressionGrad A b X, H⟫_ℝ :=
  (traceRegressionObj_hasFDerivAt_and_apply A b X).2 H
/-- Exact `HasGradientAt` of `traceRegressionObj A b` under the Frobenius inner product. -/
theorem traceRegressionObj_hasGradientAt (X : Matrix (Fin n) (Fin n) ℝ) :
    HasGradientAt (traceRegressionObj A b) (traceRegressionGrad A b X) X := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine @HasFDerivAt.of_isLittleO ℝ _ (Matrix (Fin n) (Fin n) ℝ) _
    Matrix.frobeniusInnerProductSpace.toNormedSpace ℝ _ _ (traceRegressionObj A b)
    (InnerProductSpace.toDual ℝ (Matrix (Fin n) (Fin n) ℝ) (traceRegressionGrad A b X)) X
    (Asymptotics.isLittleO_iff.mpr fun c hc ↦ (traceRegression_eventually_le A b X hc).mono
      fun Y hY ↦ by simpa [Real.norm_eq_abs] using hY)
/-- Explicit formula for `gradient (traceRegressionObj A b) X`. -/
theorem gradient_traceRegressionObj (X : Matrix (Fin n) (Fin n) ℝ) :
    gradient (traceRegressionObj A b) X = (2 / (N : ℝ)) • ∑ i : Fin N, (⟪A i, X⟫_ℝ - b i) • A i :=
  (traceRegressionObj_hasGradientAt A b X).gradient
/-- Smoothness (`IsLSmooth`) of `traceRegressionObj A b` (`eq:trace_reg`) with constant
`L = (2 / N) * ∑ i, ‖A_i‖_F^2`. -/
theorem isLSmooth_traceRegressionObj :
    IsLSmooth ((2 / (N : ℝ)) * ∑ i : Fin N, ‖A i‖ ^ 2) (traceRegressionObj A b) := by
  refine IsLSmooth.of_hasGradientAt (by positivity) (traceRegressionObj_hasGradientAt A b)
    fun X Y ↦ ?_
  have hb := (le_abs_self _).trans (traceRegressionObj_taylor_bound A b Y X)
  linarith [show ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖A i‖ ^ 2) * ‖X - Y‖ ^ 2 =
    ((2 / (N : ℝ)) * ∑ i : Fin N, ‖A i‖ ^ 2) / 2 * ‖X - Y‖ ^ 2 by ring]
end TraceProps
end Papers.arxiv_2605_11838
end
