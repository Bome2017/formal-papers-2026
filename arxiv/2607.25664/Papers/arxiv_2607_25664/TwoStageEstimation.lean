module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Forouhesh, "Contextual
   Deconvolution for Variance-Stable Demand Sensing: Kernel-Modulated Operators in Promotional
   Retail", arXiv:2607.25664 (v1), https://arxiv.org/abs/2607.25664v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2607_25664.Operators

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Probability.Notation

/-!
# Two-Stage Kernel Estimation, Huber Detrending, and Two-Stream Forecasting

Formalization of the two-stage estimation pipeline and two-stream forecasting architecture from
Mohammad Forouhesh, *Contextual Deconvolution for Variance-Stable Demand Sensing:
Kernel-Modulated Operators in Promotional Retail* (`arXiv:2607.25664v1`).

## Main declarations

* **Stage 1 Huber detrending and IRLS normal equations**: `huberLoss`, `huberLoss_def`,
  `huberLoss_of_abs_le`, `huberLoss_of_le_abs`, `huberLoss_nonneg`, `huberLoss_neg`,
  `huberLoss_zero`, `convexOn_univ_huberLoss`, `stage1HuberObjective`,
  `stage1HuberObjective_def`, `convexOn_stage1HuberObjective`,
  `firstDiff_norm_sq_ge_of_sum_eq_zero`, `strongConvexOn_stage1HuberObjective`,
  `strictConvexOn_stage1HuberObjective`, `strictConvexOn_stage1HuberObjective_coset`,
  `posDef_tridiagNormalMatrix`, `tridiagNormalMatrix_mulVec_eq_iff`,
  `tridiagNormalMatrix_unique_solution`.
* **Stage 2 distributed lag design and ridge estimation**: `stage2DesignMatrix`,
  `stage2DesignMatrix_def`, `stage2DesignMatrix_apply`, `stage2DesignMatrix_mem_Icc`,
  `stage2DesignMatrix_mulVec_eq_contextModulatedOp`, `stage2RidgeObjective`,
  `stage2RidgeObjective_def`, `stage2RidgeEstimator`, `stage2RidgeEstimator_def`,
  `stage2RidgeEstimator_apply`, `posDef_ridgeNormalMatrix`, `posDef_ridgeNormalMatrix_of_posDef`,
  `stage2RidgeEstimator_isMinOn_and_unique`, `stage2RidgeEstimator_isMinOn_and_unique_of_posDef`,
  `l2_opNorm_le_sqrt_mul_of_mem_Icc`, `ridge_kernel_estimation_bound`,
  `ridge_kernel_estimation_bound_of_eigenvalues`.
* **Two-stream forecasting architecture**: `twoStreamForecast`, `twoStreamForecast_def`,
  `twoStreamForecast_apply`, `twoStreamForecast_eq_baseline_of_zero_events`,
  `twoStreamForecast_error_le`, `twoStreamForecast_error_le_l2`.

## Source correspondence

Read against `arXiv:2607.25664v1`:
* `sections/method.tex` (`sec:method`, Stage 1) and `sections/appendix.tex` (`app:convergence`):
  `huberLoss`, `convexOn_univ_huberLoss`, `stage1HuberObjective`, `convexOn_stage1HuberObjective`,
  `firstDiff_norm_sq_ge_of_sum_eq_zero`, `strongConvexOn_stage1HuberObjective`,
  `strictConvexOn_stage1HuberObjective`, `posDef_tridiagNormalMatrix`,
  `tridiagNormalMatrix_unique_solution`.
* `sections/method.tex` (`sec:method`, Stage 2) and `sections/appendix.tex` (`app:convergence`,
  `prop:ridge`, `eq:ridge-bound`): `stage2DesignMatrix`, `stage2DesignMatrix_mem_Icc`,
  `stage2DesignMatrix_mulVec_eq_contextModulatedOp`, `stage2RidgeObjective`,
  `stage2RidgeEstimator`, `posDef_ridgeNormalMatrix`, `stage2RidgeEstimator_isMinOn_and_unique`,
  `l2_opNorm_le_sqrt_mul_of_mem_Icc`, `ridge_kernel_estimation_bound`,
  `ridge_kernel_estimation_bound_of_eigenvalues`.
* `sections/method.tex` (`sec:method`, Two-Stream) and `sections/appendix.tex`
  (`app:architecture`): `twoStreamForecast`, `twoStreamForecast_apply`,
  `twoStreamForecast_eq_baseline_of_zero_events`, `twoStreamForecast_error_le`,
  `twoStreamForecast_error_le_l2`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_25664

open Matrix MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

/-! ### Stage 1 Huber Detrending and IRLS Normal Equations -/

section Stage1Huber

/-- Huber loss with threshold `delta`: quadratic `(1 / 2) * u ^ 2` for `|u| ≤ delta` and linear
`delta * (|u| - delta / 2)` for `|u| > delta`. -/
noncomputable def huberLoss (delta u : ℝ) : ℝ :=
  if |u| ≤ delta then (1 / 2 : ℝ) * u ^ 2 else delta * (|u| - delta / 2)

/-- Definitional unfolding of `Papers.arxiv_2607_25664.huberLoss`. -/
theorem huberLoss_def (delta u : ℝ) :
    huberLoss delta u = if |u| ≤ delta then (1 / 2 : ℝ) * u ^ 2 else delta * (|u| - delta / 2) :=
  rfl

/-- Quadratic branch of `Papers.arxiv_2607_25664.huberLoss` when `|u| ≤ delta`. -/
@[simp, grind =]
theorem huberLoss_of_abs_le {delta u : ℝ} (h : |u| ≤ delta) :
    huberLoss delta u = (1 / 2 : ℝ) * u ^ 2 := by
  simp only [huberLoss_def, h, ↓reduceIte]

/-- Linear branch of `Papers.arxiv_2607_25664.huberLoss` when `delta ≤ |u|`. -/
@[simp, grind =]
theorem huberLoss_of_le_abs {delta u : ℝ} (h : delta ≤ |u|) :
    huberLoss delta u = delta * (|u| - delta / 2) := by
  rw [huberLoss_def]
  split_ifs with hle
  · have heq : |u| = delta := le_antisymm hle h
    have hu2 : u ^ 2 = delta ^ 2 := by rw [← sq_abs, heq]
    rw [heq, hu2]
    ring
  · rfl

/-- Nonnegativity of `Papers.arxiv_2607_25664.huberLoss` for `0 ≤ delta`. -/
theorem huberLoss_nonneg {delta u : ℝ} (hdelta : 0 ≤ delta) :
    0 ≤ huberLoss delta u := by
  rw [huberLoss_def]
  split_ifs with h
  · positivity
  · exact mul_nonneg hdelta (by linarith [lt_of_not_ge h])

/-- Even symmetry `huberLoss delta (-u) = huberLoss delta u`. -/
theorem huberLoss_neg (delta u : ℝ) :
    huberLoss delta (-u) = huberLoss delta u := by
  simp only [huberLoss_def, abs_neg, neg_sq]

/-- Value at zero: `huberLoss delta 0 = 0` when `0 ≤ delta`. -/
theorem huberLoss_zero {delta : ℝ} (hdelta : 0 ≤ delta) :
    huberLoss delta 0 = 0 := by
  have habs : |(0 : ℝ)| ≤ delta := by simpa using hdelta
  simp [huberLoss_of_abs_le habs]

private lemma affine_minorant_le_huberLoss {delta w u : ℝ} (hw : |w| ≤ delta) :
    w * u - (1 / 2 : ℝ) * w ^ 2 ≤ huberLoss delta u := by
  rw [huberLoss_def]
  split_ifs with hu
  · nlinarith [sq_nonneg (u - w)]
  · have hlt : delta < |u| := lt_of_not_ge hu
    have hwu : w * u ≤ |w| * |u| := le_trans (le_abs_self _) (by rw [abs_mul])
    have hdiff : (delta - |w|) * delta ≤ (delta - |w|) * |u| :=
      mul_le_mul_of_nonneg_left hlt.le (sub_nonneg.mpr hw)
    have hsqw : w ^ 2 = |w| ^ 2 := (sq_abs w).symm
    nlinarith [sq_nonneg (delta - |w|)]

private lemma huberLoss_eq_clamp_minorant {delta u : ℝ} (hdelta : 0 ≤ delta) :
    let w : ℝ := max (-delta) (min delta u)
    |w| ≤ delta ∧ huberLoss delta u = w * u - (1 / 2 : ℝ) * w ^ 2 := by
  intro w
  refine ⟨abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩, ?_⟩
  rcases le_total u (-delta) with hlo | hlo
  · have hw : w = -delta := by
      rw [show w = max (-delta) (min delta u) from rfl, min_eq_right (by linarith), max_eq_left hlo]
    have habs : delta ≤ |u| := by rw [abs_of_nonpos (by linarith)]; linarith
    rw [huberLoss_of_le_abs habs, hw, abs_of_nonpos (by linarith)]; ring
  · rcases le_total u delta with hhi | hhi
    · have hw : w = u := by
        rw [show w = max (-delta) (min delta u) from rfl, min_eq_right hhi, max_eq_right hlo]
      rw [huberLoss_of_abs_le (abs_le.mpr ⟨hlo, hhi⟩), hw]; ring
    · have hw : w = delta := by
        rw [show w = max (-delta) (min delta u) from rfl, min_eq_left hhi,
          max_eq_right (by linarith)]
      have habs : delta ≤ |u| := by rw [abs_of_nonneg (by linarith)]; exact hhi
      rw [huberLoss_of_le_abs habs, hw, abs_of_nonneg (by linarith)]; ring

/-- Global convexity of `Papers.arxiv_2607_25664.huberLoss delta` on `ℝ` for `0 ≤ delta`. -/
theorem convexOn_univ_huberLoss {delta : ℝ} (hdelta : 0 ≤ delta) :
    ConvexOn ℝ Set.univ (huberLoss delta) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  obtain ⟨hw, heq⟩ := huberLoss_eq_clamp_minorant hdelta (u := a • x + b • y)
  set w : ℝ := max (-delta) (min delta (a • x + b • y))
  have hx := affine_minorant_le_huberLoss (u := x) hw
  have hy := affine_minorant_le_huberLoss (u := y) hw
  have hcomb : w * (a • x + b • y) - (1 / 2 : ℝ) * w ^ 2 =
      a * (w * x - (1 / 2 : ℝ) * w ^ 2) + b * (w * y - (1 / 2 : ℝ) * w ^ 2) := by
    simp only [smul_eq_mul]; obtain rfl := eq_sub_of_add_eq hab; ring
  rw [heq, hcomb]; simp only [smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

/-- Stage 1 Huber-regularized detrending objective
`∑ t, huberLoss delta (b t - mu t) + lamSmooth * ‖L mu‖₂²`. -/
noncomputable def stage1HuberObjective {T m : ℕ} (b : EuclideanSpace ℝ (Fin T))
    (L : Matrix (Fin m) (Fin T) ℝ) (delta lamSmooth : ℝ)
    (mu : EuclideanSpace ℝ (Fin T)) : ℝ :=
  ∑ t : Fin T, huberLoss delta (b t - mu t) + lamSmooth * ‖L.toEuclideanLin mu‖ ^ 2

/-- Definitional unfolding of `Papers.arxiv_2607_25664.stage1HuberObjective`. -/
theorem stage1HuberObjective_def {T m : ℕ} (b : EuclideanSpace ℝ (Fin T))
    (L : Matrix (Fin m) (Fin T) ℝ) (delta lamSmooth : ℝ)
    (mu : EuclideanSpace ℝ (Fin T)) :
    stage1HuberObjective b L delta lamSmooth mu =
      ∑ t : Fin T, huberLoss delta (b t - mu t) + lamSmooth * ‖L.toEuclideanLin mu‖ ^ 2 :=
  rfl

private lemma convexOn_finset_sum_univ {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) convex_univ
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Global convexity of `Papers.arxiv_2607_25664.stage1HuberObjective` when `0 ≤ delta` and
`0 ≤ lamSmooth`. -/
theorem convexOn_stage1HuberObjective {T m : ℕ} (b : EuclideanSpace ℝ (Fin T))
    (L : Matrix (Fin m) (Fin T) ℝ) {delta lamSmooth : ℝ}
    (hdelta : 0 ≤ delta) (hSmooth : 0 ≤ lamSmooth) :
    ConvexOn ℝ Set.univ (stage1HuberObjective b L delta lamSmooth) := by
  change ConvexOn ℝ Set.univ
    (fun mu : EuclideanSpace ℝ (Fin T) ↦
      (∑ t : Fin T, huberLoss delta (b t - mu t)) + lamSmooth * ‖L.toEuclideanLin mu‖ ^ 2)
  have hterm : ∀ t : Fin T,
      ConvexOn ℝ Set.univ (fun mu : EuclideanSpace ℝ (Fin T) ↦ huberLoss delta (b t - mu t)) :=
    fun t ↦ ⟨convex_univ, fun x _ y _ a c ha hc hac ↦ by
      have harg : b t - (a • x + c • y) t = a • (b t - x t) + c • (b t - y t) := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        obtain rfl := eq_sub_of_add_eq hac; ring
      dsimp only; rw [harg]
      exact (convexOn_univ_huberLoss hdelta).2 (Set.mem_univ _) (Set.mem_univ _) ha hc hac⟩
  have hsum : ConvexOn ℝ Set.univ
      (fun mu : EuclideanSpace ℝ (Fin T) ↦ ∑ t : Fin T, huberLoss delta (b t - mu t)) :=
    convexOn_finset_sum_univ Finset.univ _ fun t _ ↦ hterm t
  have hsq : ConvexOn ℝ Set.univ (fun w : EuclideanSpace ℝ (Fin m) ↦ ‖w‖ ^ 2) :=
    convexOn_univ_norm.pow (fun _ _ ↦ norm_nonneg _) 2
  have hreg : ConvexOn ℝ Set.univ
      (fun mu : EuclideanSpace ℝ (Fin T) ↦ lamSmooth * ‖L.toEuclideanLin mu‖ ^ 2) := by
    have hcomp : ConvexOn ℝ Set.univ
        (fun mu : EuclideanSpace ℝ (Fin T) ↦ ‖L.toEuclideanLin mu‖ ^ 2) :=
      hsq.comp_linearMap L.toEuclideanLin
    simpa only [smul_eq_mul] using hcomp.smul hSmooth
  exact hsum.add hreg

private lemma sq_sum_le_card_mul_sum_sq' {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) f

private lemma sub_sq_le_mul_firstDiff_of_le {T : ℕ} (v : EuclideanSpace ℝ (Fin T))
    {i j : Fin T} (hji : (j : ℕ) ≤ (i : ℕ)) :
    (v i - v j) ^ 2 ≤
      ((i : ℕ) - (j : ℕ) : ℝ) * ‖(firstDiffMatrix T).toEuclideanLin v‖ ^ 2 := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hji
  rcases eq_or_ne d 0 with rfl | hd_ne
  · simp [show i = j from Fin.ext (by omega)]
  have hiT : (i : ℕ) < T := i.isLt
  have hjT : (j : ℕ) < T := j.isLt
  have hT2 : 2 ≤ T := by omega
  have hsub_eq : ((i : ℕ) - (j : ℕ) : ℝ) = (d : ℝ) := by
    rw [← Nat.cast_sub hji]; congr 1; omega
  let g : ℕ → ℝ := fun k ↦ if hk : k < T then v ⟨k, hk⟩ else 0
  let term : ℕ → ℝ := fun k ↦
    if hk : (j : ℕ) + k < T - 1 then (firstDiffMatrix T *ᵥ v.ofLp) ⟨(j : ℕ) + k, hk⟩ else 0
  have htele : v i - v j = ∑ k ∈ Finset.range d, term k := by
    have hsub : ∑ k ∈ Finset.range d, (g ((j : ℕ) + (k + 1)) - g ((j : ℕ) + k)) =
        g ((j : ℕ) + d) - g (j : ℕ) := by
      simpa using Finset.sum_range_sub (fun k ↦ g ((j : ℕ) + k)) d
    have hg_end : g ((j : ℕ) + d) - g (j : ℕ) = v i - v j := by
      simp only [g, ← hd, hiT, hjT, ↓reduceDIte, Fin.eta]
    rw [← hg_end, ← hsub]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hk1 : (j : ℕ) + (k + 1) < T := by omega
    have hk0 : (j : ℕ) + k < T := by omega
    have hk_lt : (j : ℕ) + k < T - 1 := by omega
    simp only [g, term, hk1, hk0, hk_lt, ↓reduceDIte]
    rw [firstDiffMatrix_mulVec_apply]; rfl
  rw [htele, hsub_eq]
  have hcs := sq_sum_le_card_mul_sum_sq' (Finset.range d) term
  rw [Finset.card_range] at hcs
  refine hcs.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d))
  have hnorm_sq : ‖(firstDiffMatrix T).toEuclideanLin v‖ ^ 2 =
      ∑ r : Fin (T - 1), (firstDiffMatrix T *ᵥ v.ofLp) r ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; exact Finset.sum_congr rfl fun r _ ↦ rfl
  rw [hnorm_sq]
  let emb : ℕ → Fin (T - 1) := fun k ↦
    if hk : (j : ℕ) + k < T - 1 then ⟨(j : ℕ) + k, hk⟩ else ⟨0, by omega⟩
  have hemb_inj : ∀ k₁ ∈ Finset.range d, ∀ k₂ ∈ Finset.range d, emb k₁ = emb k₂ → k₁ = k₂ := by
    intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_range] at hk₁ hk₂
    have h1 : (j : ℕ) + k₁ < T - 1 := by omega
    have h2 : (j : ℕ) + k₂ < T - 1 := by omega
    simp only [emb, h1, h2, ↓reduceDIte] at heq
    have hval := congrArg Fin.val heq; dsimp at hval; omega
  have himg : ∑ k ∈ Finset.range d, term k ^ 2 =
      ∑ k ∈ Finset.range d, (firstDiffMatrix T *ᵥ v.ofLp) (emb k) ^ 2 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hk_lt : (j : ℕ) + k < T - 1 := by omega
    simp only [term, emb, hk_lt, ↓reduceDIte]
  rw [himg, ← Finset.sum_image (f := fun r : Fin (T - 1) ↦ (firstDiffMatrix T *ᵥ v.ofLp) r ^ 2)
    hemb_inj]
  exact Finset.sum_le_univ_sum_of_nonneg fun r ↦ sq_nonneg _

private lemma sub_sq_le_mul_firstDiff {T : ℕ} (v : EuclideanSpace ℝ (Fin T)) (i j : Fin T) :
    (v i - v j) ^ 2 ≤ (T : ℝ) * ‖(firstDiffMatrix T).toEuclideanLin v‖ ^ 2 := by
  have hiT : ((i : ℕ) : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr i.isLt.le
  have hjT : ((j : ℕ) : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr j.isLt.le
  have hi0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
  rcases le_total (j : ℕ) (i : ℕ) with hji | hij
  · exact (sub_sq_le_mul_firstDiff_of_le v hji).trans
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  · rw [← neg_sub (v j) (v i), neg_sq]
    exact (sub_sq_le_mul_firstDiff_of_le v hij).trans
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))

/-- Discrete Poincaré inequality on mean-zero vectors: for `1 ≤ T` and `∑ t, v t = 0`,
`‖v‖₂² ≤ T² ‖L₁ v‖₂²`. -/
theorem firstDiff_norm_sq_ge_of_sum_eq_zero {T : ℕ} (hT : 1 ≤ T)
    (v : EuclideanSpace ℝ (Fin T)) (hv : ∑ t : Fin T, v t = 0) :
    ‖v‖ ^ 2 ≤ ((T * T : ℕ) : ℝ) * ‖(firstDiffMatrix T).toEuclideanLin v‖ ^ 2 := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hcoord : ∀ i : Fin T,
      (T : ℝ) ^ 2 * v i ^ 2 ≤ (T : ℝ) ^ 3 * ‖(firstDiffMatrix T).toEuclideanLin v‖ ^ 2 := by
    intro i
    have hsum_eq : ∑ j : Fin T, (v i - v j) = (T : ℝ) * v i := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hv, sub_zero]
    have hcs := sq_sum_le_card_mul_sum_sq' Finset.univ (fun j : Fin T ↦ v i - v j)
    rw [Finset.card_univ, Fintype.card_fin, hsum_eq, mul_pow] at hcs
    have hsum_le : ∑ j : Fin T, (v i - v j) ^ 2 ≤
        (T : ℝ) * ((T : ℝ) * ‖(firstDiffMatrix T).toEuclideanLin v‖ ^ 2) := by
      calc ∑ j : Fin T, (v i - v j) ^ 2
        _ ≤ ∑ _j : Fin T, (T : ℝ) * ‖(firstDiffMatrix T).toEuclideanLin v‖ ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ sub_sq_le_mul_firstDiff v i j
        _ = (T : ℝ) * ((T : ℝ) * ‖(firstDiffMatrix T).toEuclideanLin v‖ ^ 2) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    calc (T : ℝ) ^ 2 * v i ^ 2
      _ ≤ (T : ℝ) * ∑ j : Fin T, (v i - v j) ^ 2 := hcs
      _ ≤ (T : ℝ) * ((T : ℝ) * ((T : ℝ) * ‖(firstDiffMatrix T).toEuclideanLin v‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_le hT_pos.le
      _ = (T : ℝ) ^ 3 * ‖(firstDiffMatrix T).toEuclideanLin v‖ ^ 2 := by ring
  have hnorm_v : ‖v‖ ^ 2 = ∑ i : Fin T, v i ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq]
  have htotal : (T : ℝ) ^ 2 * ‖v‖ ^ 2 ≤
      (T : ℝ) ^ 2 * (((T * T : ℕ) : ℝ) * ‖(firstDiffMatrix T).toEuclideanLin v‖ ^ 2) := by
    calc (T : ℝ) ^ 2 * ‖v‖ ^ 2
      _ = ∑ i : Fin T, (T : ℝ) ^ 2 * v i ^ 2 := by rw [hnorm_v, Finset.mul_sum]
      _ ≤ ∑ _i : Fin T, (T : ℝ) ^ 3 * ‖(firstDiffMatrix T).toEuclideanLin v‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = (T : ℝ) ^ 2 * (((T * T : ℕ) : ℝ) * ‖(firstDiffMatrix T).toEuclideanLin v‖ ^ 2) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  exact le_of_mul_le_mul_left htotal (sq_pos_of_pos hT_pos)

private lemma norm_sq_convex_combination_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u w : E) {a b : ℝ} (hab : a + b = 1) :
    ‖a • u + b • w‖ ^ 2 = a * ‖u‖ ^ 2 + b * ‖w‖ ^ 2 - a * b * ‖u - w‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, inner_smul_right]
  obtain rfl := eq_sub_of_add_eq hab; ring

/-- Strong convexity of `Papers.arxiv_2607_25664.stage1HuberObjective` with `firstDiffMatrix T`
on each constant-sum hyperplane `{mu | ∑ t, mu t = c}` when `1 ≤ T`, `0 ≤ delta`, and
`0 ≤ lamSmooth`. -/
theorem strongConvexOn_stage1HuberObjective {T : ℕ} (hT : 1 ≤ T)
    (b : EuclideanSpace ℝ (Fin T)) {delta lamSmooth : ℝ}
    (hdelta : 0 ≤ delta) (hSmooth : 0 ≤ lamSmooth) (c : ℝ) :
    StrongConvexOn {mu : EuclideanSpace ℝ (Fin T) | ∑ t : Fin T, mu t = c}
      (2 * lamSmooth / ((T * T : ℕ) : ℝ))
      (stage1HuberObjective b (firstDiffMatrix T) delta lamSmooth) := by
  let S : Set (EuclideanSpace ℝ (Fin T)) := {mu | ∑ t : Fin T, mu t = c}
  have hS_conv : Convex ℝ S := fun x hx y hy a d _ _ had ↦ by
    simp only [S, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx, hy]
    obtain rfl := eq_sub_of_add_eq had; ring
  refine ⟨hS_conv, fun x hx y hy a d ha hd had ↦ ?_⟩
  simp only [stage1HuberObjective_def, smul_eq_mul]
  have hhub_sum : (∑ t : Fin T, huberLoss delta (b t - (a • x + d • y) t)) ≤
      a * (∑ t : Fin T, huberLoss delta (b t - x t)) +
        d * (∑ t : Fin T, huberLoss delta (b t - y t)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have harg : b t - (a • x + d • y) t = a • (b t - x t) + d • (b t - y t) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      obtain rfl := eq_sub_of_add_eq had; ring
    rw [harg]
    exact (convexOn_univ_huberLoss hdelta).2 (Set.mem_univ _) (Set.mem_univ _) ha hd had
  let L₁ := (firstDiffMatrix T).toEuclideanLin
  have hdiff_sum : ∑ t : Fin T, (x - y) t = 0 := by
    simp only [PiLp.sub_apply, Finset.sum_sub_distrib]
    have hx' : ∑ t : Fin T, x t = c := hx
    have hy' : ∑ t : Fin T, y t = c := hy
    linarith
  have hpoinc := firstDiff_norm_sq_ge_of_sum_eq_zero hT (x - y) hdiff_sum
  have hT2_pos : (0 : ℝ) < ((T * T : ℕ) : ℝ) := by positivity
  have hpoinc_div : ‖x - y‖ ^ 2 / ((T * T : ℕ) : ℝ) ≤ ‖L₁ (x - y)‖ ^ 2 :=
    (div_le_iff₀ hT2_pos).mpr (by linarith)
  have hquad_id : ‖L₁ (a • x + d • y)‖ ^ 2 =
      a * ‖L₁ x‖ ^ 2 + d * ‖L₁ y‖ ^ 2 - a * d * ‖L₁ (x - y)‖ ^ 2 := by
    have hsub : L₁ x - L₁ y = L₁ (x - y) := (map_sub L₁ x y).symm
    rw [map_add, map_smul, map_smul, norm_sq_convex_combination_inner (L₁ x) (L₁ y) had, hsub]
  have hterm_le : 2 * lamSmooth / ((T * T : ℕ) : ℝ) / 2 * ‖x - y‖ ^ 2 ≤
      lamSmooth * ‖L₁ (x - y)‖ ^ 2 := by
    have heq : 2 * lamSmooth / ((T * T : ℕ) : ℝ) / 2 * ‖x - y‖ ^ 2 =
        lamSmooth * (‖x - y‖ ^ 2 / ((T * T : ℕ) : ℝ)) := by ring
    rw [heq]; exact mul_le_mul_of_nonneg_left hpoinc_div hSmooth
  have hscaled := mul_le_mul_of_nonneg_left hterm_le (mul_nonneg ha hd)
  have hquad_le : lamSmooth * ‖L₁ (a • x + d • y)‖ ^ 2 ≤
      a * (lamSmooth * ‖L₁ x‖ ^ 2) + d * (lamSmooth * ‖L₁ y‖ ^ 2) -
        a * d * (2 * lamSmooth / ((T * T : ℕ) : ℝ) / 2 * ‖x - y‖ ^ 2) := by
    rw [hquad_id]; linarith
  linarith

/-- Strict convexity of `Papers.arxiv_2607_25664.stage1HuberObjective` with `firstDiffMatrix T`
on each constant-sum hyperplane `{mu | ∑ t, mu t = c}` when `1 ≤ T`, `0 ≤ delta`, and
`0 < lamSmooth`. -/
theorem strictConvexOn_stage1HuberObjective {T : ℕ} (hT : 1 ≤ T)
    (b : EuclideanSpace ℝ (Fin T)) {delta lamSmooth : ℝ}
    (hdelta : 0 ≤ delta) (hSmooth : 0 < lamSmooth) (c : ℝ) :
    StrictConvexOn ℝ {mu : EuclideanSpace ℝ (Fin T) | ∑ t : Fin T, mu t = c}
      (stage1HuberObjective b (firstDiffMatrix T) delta lamSmooth) :=
  (strongConvexOn_stage1HuberObjective hT b hdelta hSmooth.le c).strictConvexOn (by positivity)

/-- Strict convexity of `Papers.arxiv_2607_25664.stage1HuberObjective` with `firstDiffMatrix T`
on any coset `mu0 + {v | ∑ t, v t = 0}` when `1 ≤ T`, `0 ≤ delta`, and `0 < lamSmooth`. -/
theorem strictConvexOn_stage1HuberObjective_coset {T : ℕ} (hT : 1 ≤ T)
    (b mu0 : EuclideanSpace ℝ (Fin T)) {delta lamSmooth : ℝ}
    (hdelta : 0 ≤ delta) (hSmooth : 0 < lamSmooth) :
    StrictConvexOn ℝ
      ((fun v : EuclideanSpace ℝ (Fin T) ↦ mu0 + v) ''
        {v : EuclideanSpace ℝ (Fin T) | ∑ t : Fin T, v t = 0})
      (stage1HuberObjective b (firstDiffMatrix T) delta lamSmooth) := by
  have hcoset :
      ((fun v : EuclideanSpace ℝ (Fin T) ↦ mu0 + v) ''
        {v : EuclideanSpace ℝ (Fin T) | ∑ t : Fin T, v t = 0}) =
      {mu : EuclideanSpace ℝ (Fin T) | ∑ t : Fin T, mu t = ∑ t : Fin T, mu0 t} := by
    ext mu; simp only [Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨?_, fun hmu ↦ ⟨mu - mu0, ?_, add_sub_cancel mu0 mu⟩⟩
    · rintro ⟨v, hv, rfl⟩; simp only [PiLp.add_apply, Finset.sum_add_distrib, hv, add_zero]
    · simp only [PiLp.sub_apply, Finset.sum_sub_distrib, hmu, sub_self]
  rw [hcoset]
  exact strictConvexOn_stage1HuberObjective hT b hdelta hSmooth (∑ t : Fin T, mu0 t)

/-- Positive definiteness of the IRLS tridiagonal normal-equations matrix
`Matrix.diagonal w + lam • ((firstDiffMatrix T)ᵀ * firstDiffMatrix T)` under either strictly
positive weights with `0 ≤ lam` or nonnegative weights with at least one positive weight and
`0 < lam` (`1 ≤ T`). -/
theorem posDef_tridiagNormalMatrix {T : ℕ} (w : Fin T → ℝ) (lam : ℝ)
    (h : ((∀ t, 0 < w t) ∧ 0 ≤ lam) ∨
      (1 ≤ T ∧ (∀ t, 0 ≤ w t) ∧ (∃ t, 0 < w t) ∧ 0 < lam)) :
    (Matrix.diagonal w + lam • ((firstDiffMatrix T)ᵀ * firstDiffMatrix T)).PosDef := by
  let L₁ := firstDiffMatrix T
  let M : Matrix (Fin T) (Fin T) ℝ := Matrix.diagonal w + lam • (L₁ᵀ * L₁)
  have hHerm : M.IsHermitian := by
    have hw : (Matrix.diagonal w).IsHermitian :=
      Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun t ↦ IsSelfAdjoint.all (w t))
    have hLL : (L₁ᵀ * L₁).IsHermitian := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.isHermitian_conjTranspose_mul_self L₁
    exact hw.add ((IsSelfAdjoint.all lam).smul hLL)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  rw [star_trivial]
  have hquad : x ⬝ᵥ (M *ᵥ x) =
      (∑ t : Fin T, w t * x t ^ 2) + lam * ((L₁ *ᵥ x) ⬝ᵥ (L₁ *ᵥ x)) := by
    have h1 : x ⬝ᵥ (Matrix.diagonal w *ᵥ x) = ∑ t : Fin T, w t * x t ^ 2 := by
      simp only [dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun t _ ↦ by ring
    have h2 : x ⬝ᵥ ((L₁ᵀ * L₁) *ᵥ x) = (L₁ *ᵥ x) ⬝ᵥ (L₁ *ᵥ x) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp only [M, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul, h1, h2]
  rw [hquad]
  have hLL_nn : 0 ≤ (L₁ *ᵥ x) ⬝ᵥ (L₁ *ᵥ x) := by
    simpa using dotProduct_self_star_nonneg (L₁ *ᵥ x)
  rcases h with ⟨hw_pos, hlam_nn⟩ | ⟨hT, hw_nn, ⟨t0, ht0_pos⟩, hlam_pos⟩
  · obtain ⟨t0, ht0⟩ := Function.ne_iff.mp hx
    have hsum_pos : 0 < ∑ t : Fin T, w t * x t ^ 2 :=
      Finset.sum_pos' (fun t _ ↦ mul_nonneg (hw_pos t).le (sq_nonneg _))
        ⟨t0, Finset.mem_univ t0, mul_pos (hw_pos t0) (sq_pos_of_ne_zero ht0)⟩
    exact add_pos_of_pos_of_nonneg hsum_pos (mul_nonneg hlam_nn hLL_nn)
  · have hsum_nn : 0 ≤ ∑ t : Fin T, w t * x t ^ 2 :=
      Finset.sum_nonneg fun t _ ↦ mul_nonneg (hw_nn t) (sq_nonneg _)
    have hterm_nn : 0 ≤ lam * ((L₁ *ᵥ x) ⬝ᵥ (L₁ *ᵥ x)) := mul_nonneg hlam_pos.le hLL_nn
    refine lt_of_le_of_ne (add_nonneg hsum_nn hterm_nn) (fun heq ↦ ?_)
    have hsum0 : ∑ t : Fin T, w t * x t ^ 2 = 0 := by linarith
    have hterm0 : lam * ((L₁ *ᵥ x) ⬝ᵥ (L₁ *ᵥ x)) = 0 := by linarith
    have hLL0 : (L₁ *ᵥ x) ⬝ᵥ (L₁ *ᵥ x) = 0 :=
      (mul_eq_zero.mp hterm0).resolve_left hlam_pos.ne'
    have hLx0 : L₁ *ᵥ x = 0 := by
      simpa using dotProduct_star_self_eq_zero.mp (by simpa using hLL0)
    have hconst : ∀ i j : Fin T, x i = x j := (firstDiffMatrix_mulVec_eq_zero_iff hT x).mp hLx0
    have hterm_t0 : w t0 * x t0 ^ 2 = 0 :=
      Finset.sum_eq_zero_iff_of_nonneg (fun t _ ↦ mul_nonneg (hw_nn t) (sq_nonneg _)) |>.mp
        hsum0 t0 (Finset.mem_univ t0)
    have xt0_zero : x t0 = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm_t0).resolve_left ht0_pos.ne')
    exact hx (funext fun i ↦ (hconst i t0).trans xt0_zero)

/-- Linear system equivalence for the invertible IRLS tridiagonal normal-equations matrix. -/
theorem tridiagNormalMatrix_mulVec_eq_iff {T : ℕ} (w rhs : Fin T → ℝ) (lam : ℝ)
    (h : ((∀ t, 0 < w t) ∧ 0 ≤ lam) ∨
      (1 ≤ T ∧ (∀ t, 0 ≤ w t) ∧ (∃ t, 0 < w t) ∧ 0 < lam))
    (mu : Fin T → ℝ) :
    let M : Matrix (Fin T) (Fin T) ℝ :=
      Matrix.diagonal w + lam • ((firstDiffMatrix T)ᵀ * firstDiffMatrix T)
    M *ᵥ mu = rhs ↔ mu = M⁻¹ *ᵥ rhs := by
  intro M
  have hM : M.PosDef := posDef_tridiagNormalMatrix w lam h
  have hdet : IsUnit M.det := Ne.isUnit hM.det_pos.ne'
  refine ⟨fun hmu ↦ ?_, fun hmu ↦ ?_⟩
  · rw [← hmu, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]
  · rw [hmu, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]

/-- Existence and uniqueness of the solution to the IRLS tridiagonal normal equations
`(W + lam • L₁ᵀ L₁) mu = W b`. -/
theorem tridiagNormalMatrix_unique_solution {T : ℕ} (w b : Fin T → ℝ) (lam : ℝ)
    (h : ((∀ t, 0 < w t) ∧ 0 ≤ lam) ∨
      (1 ≤ T ∧ (∀ t, 0 ≤ w t) ∧ (∃ t, 0 < w t) ∧ 0 < lam)) :
    let M : Matrix (Fin T) (Fin T) ℝ :=
      Matrix.diagonal w + lam • ((firstDiffMatrix T)ᵀ * firstDiffMatrix T)
    ∃! mu : Fin T → ℝ, M *ᵥ mu = Matrix.diagonal w *ᵥ b := by
  intro M
  refine ⟨M⁻¹ *ᵥ (Matrix.diagonal w *ᵥ b),
    (tridiagNormalMatrix_mulVec_eq_iff w (Matrix.diagonal w *ᵥ b) lam h _).mpr rfl,
    fun mu hmu ↦ (tridiagNormalMatrix_mulVec_eq_iff w (Matrix.diagonal w *ᵥ b) lam h mu).mp hmu⟩

end Stage1Huber

/-! ### Stage 2 Distributed Lag Design and Ridge Estimator -/

section Stage2Ridge

/-- Stage 2 distributed lag design matrix `Phi ∈ ℝ^{T × (K × (n + 1))}` whose entry at row `t`
and column `(m, k)` is `f m (t - k)` if `k ≤ t` and `0` otherwise. -/
def stage2DesignMatrix (T K n : ℕ) (f : Fin K → Fin T → ℝ) :
    Matrix (Fin T) (Fin K × Fin (n + 1)) ℝ :=
  Matrix.of fun (t : Fin T) (col : Fin K × Fin (n + 1)) ↦
    if (col.2 : ℕ) ≤ (t : ℕ) then f col.1 ⟨(t : ℕ) - (col.2 : ℕ), by omega⟩ else 0

/-- Definitional unfolding of `Papers.arxiv_2607_25664.stage2DesignMatrix`. -/
theorem stage2DesignMatrix_def (T K n : ℕ) (f : Fin K → Fin T → ℝ) :
    stage2DesignMatrix T K n f =
      Matrix.of fun (t : Fin T) (col : Fin K × Fin (n + 1)) ↦
        if (col.2 : ℕ) ≤ (t : ℕ) then f col.1 ⟨(t : ℕ) - (col.2 : ℕ), by omega⟩ else 0 :=
  rfl

/-- Entrywise evaluation of `Papers.arxiv_2607_25664.stage2DesignMatrix`. -/
@[simp, grind =]
theorem stage2DesignMatrix_apply (T K n : ℕ) (f : Fin K → Fin T → ℝ)
    (t : Fin T) (col : Fin K × Fin (n + 1)) :
    stage2DesignMatrix T K n f t col =
      if (col.2 : ℕ) ≤ (t : ℕ) then f col.1 ⟨(t : ℕ) - (col.2 : ℕ), by omega⟩ else 0 :=
  rfl

/-- If all event feature indicators take values in `[0, 1]`, then every entry of
`Papers.arxiv_2607_25664.stage2DesignMatrix` lies in `[0, 1]`. -/
theorem stage2DesignMatrix_mem_Icc (T K n : ℕ) (f : Fin K → Fin T → ℝ)
    (hf : ∀ m t, f m t ∈ Set.Icc (0 : ℝ) 1)
    (t : Fin T) (col : Fin K × Fin (n + 1)) :
    stage2DesignMatrix T K n f t col ∈ Set.Icc (0 : ℝ) 1 := by
  rw [stage2DesignMatrix_apply]
  split_ifs
  · exact hf col.1 _
  · exact ⟨le_rfl, zero_le_one⟩

/-- Equivalence between multiplying `Papers.arxiv_2607_25664.stage2DesignMatrix` by a flattened
kernel vector and applying `Papers.arxiv_2607_25664.contextModulatedOp` to the all-ones
vector. -/
theorem stage2DesignMatrix_mulVec_eq_contextModulatedOp {T K n : ℕ}
    (f : Fin K → Fin T → ℝ) (phi : Fin K → ℕ → ℝ) :
    stage2DesignMatrix T K n f *ᵥ (fun col : Fin K × Fin (n + 1) ↦ phi col.1 col.2) =
      contextModulatedOp n f phi *ᵥ (fun _ ↦ 1) := by
  ext t
  simp only [Matrix.mulVec, dotProduct, stage2DesignMatrix_apply, contextModulatedOp_apply,
    mul_one, Fintype.sum_prod_type]
  have hrhs :
      (∑ j : Fin T,
        if (j : ℕ) ≤ (t : ℕ) ∧ (t : ℕ) - (j : ℕ) ≤ n then
          ∑ m : Fin K, phi m ((t : ℕ) - (j : ℕ)) * f m j
        else 0) =
      ∑ m : Fin K, ∑ j : Fin T,
        if (j : ℕ) ≤ (t : ℕ) ∧ (t : ℕ) - (j : ℕ) ≤ n then
          phi m ((t : ℕ) - (j : ℕ)) * f m j
        else 0 := by
    trans (∑ j : Fin T, ∑ m : Fin K,
      if (j : ℕ) ≤ (t : ℕ) ∧ (t : ℕ) - (j : ℕ) ≤ n then
        phi m ((t : ℕ) - (j : ℕ)) * f m j
      else 0)
    · exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
    · exact Finset.sum_comm
  rw [hrhs]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have h1 :
      (∑ k : Fin (n + 1),
        (if (k : ℕ) ≤ (t : ℕ) then f m ⟨(t : ℕ) - (k : ℕ), by omega⟩ else 0) * phi m k) =
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k ↦ k ≤ (t : ℕ)),
        phi m k * f m ⟨(t : ℕ) - k, by omega⟩ := by
    have h0 :
        (∑ k : Fin (n + 1),
          (if (k : ℕ) ≤ (t : ℕ) then f m ⟨(t : ℕ) - (k : ℕ), by omega⟩ else 0) * phi m k) =
        ∑ k : Fin (n + 1),
          (if (k : ℕ) ≤ (t : ℕ) then phi m k * f m ⟨(t : ℕ) - (k : ℕ), by omega⟩ else 0) :=
      Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
    rw [h0, Fin.sum_univ_eq_sum_range (fun k ↦
      if k ≤ (t : ℕ) then phi m k * f m ⟨(t : ℕ) - k, by omega⟩ else 0) (n + 1),
      Finset.sum_filter]
  have h2 :
      (∑ j : Fin T,
        if (j : ℕ) ≤ (t : ℕ) ∧ (t : ℕ) - (j : ℕ) ≤ n then
          phi m ((t : ℕ) - (j : ℕ)) * f m j
        else 0) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin T ↦ (j : ℕ) ≤ (t : ℕ) ∧ (t : ℕ) - (j : ℕ) ≤ n),
        phi m ((t : ℕ) - (j : ℕ)) * f m j :=
    (Finset.sum_filter _ _).symm
  rw [h1, h2]
  refine Finset.sum_bij (fun k hk ↦ ⟨(t : ℕ) - k, by omega⟩) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hk ⊢; omega
  · intro k₁ hk₁ k₂ hk₂ heq
    simp only [Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
    have hval := congrArg Fin.val heq; dsimp at hval; omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hj ⊢
    refine ⟨(t : ℕ) - (j : ℕ), ⟨by omega, by omega⟩, Fin.ext ?_⟩; dsimp; omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk; dsimp only; congr 2; omega

/-- Stage 2 ridge regression objective `‖r - Phi phi‖₂² + lamKernel * ‖phi‖₂²`. -/
noncomputable def stage2RidgeObjective {T p : ℕ} (r : EuclideanSpace ℝ (Fin T))
    (Phi : Matrix (Fin T) (Fin p) ℝ) (lamKernel : ℝ)
    (phi : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ‖r - Phi.toEuclideanLin phi‖ ^ 2 + lamKernel * ‖phi‖ ^ 2

/-- Definitional unfolding of `Papers.arxiv_2607_25664.stage2RidgeObjective`. -/
theorem stage2RidgeObjective_def {T p : ℕ} (r : EuclideanSpace ℝ (Fin T))
    (Phi : Matrix (Fin T) (Fin p) ℝ) (lamKernel : ℝ)
    (phi : EuclideanSpace ℝ (Fin p)) :
    stage2RidgeObjective r Phi lamKernel phi =
      ‖r - Phi.toEuclideanLin phi‖ ^ 2 + lamKernel * ‖phi‖ ^ 2 :=
  rfl

/-- Closed-form Stage 2 ridge estimator
`phiHat = (Phiᵀ * Phi + lamKernel • 1)⁻¹ *ᵥ (Phiᵀ *ᵥ r)`. -/
noncomputable def stage2RidgeEstimator {T p : ℕ} (Phi : Matrix (Fin T) (Fin p) ℝ)
    (lamKernel : ℝ) (r : EuclideanSpace ℝ (Fin T)) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2
    ((Phiᵀ * Phi + lamKernel • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ *ᵥ (Phiᵀ *ᵥ r.ofLp))

/-- Definitional unfolding of `Papers.arxiv_2607_25664.stage2RidgeEstimator`. -/
theorem stage2RidgeEstimator_def {T p : ℕ} (Phi : Matrix (Fin T) (Fin p) ℝ)
    (lamKernel : ℝ) (r : EuclideanSpace ℝ (Fin T)) :
    stage2RidgeEstimator Phi lamKernel r =
      WithLp.toLp 2
        ((Phiᵀ * Phi + lamKernel • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ *ᵥ (Phiᵀ *ᵥ r.ofLp)) :=
  rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2607_25664.stage2RidgeEstimator`. -/
@[simp, grind =]
theorem stage2RidgeEstimator_apply {T p : ℕ} (Phi : Matrix (Fin T) (Fin p) ℝ)
    (lamKernel : ℝ) (r : EuclideanSpace ℝ (Fin T)) (j : Fin p) :
    stage2RidgeEstimator Phi lamKernel r j =
      ((Phiᵀ * Phi + lamKernel • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ *ᵥ (Phiᵀ *ᵥ r.ofLp)) j :=
  rfl

/-- Positive definiteness of the ridge normal-equations matrix `Phiᵀ * Phi + lamKernel • 1`
whenever `0 < lamKernel`. -/
theorem posDef_ridgeNormalMatrix {T p : ℕ} (Phi : Matrix (Fin T) (Fin p) ℝ)
    {lamKernel : ℝ} (hlam : 0 < lamKernel) :
    (Phiᵀ * Phi + lamKernel • (1 : Matrix (Fin p) (Fin p) ℝ)).PosDef := by
  have hPhi : (Phiᵀ * Phi).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self Phi
  exact (Matrix.PosDef.one.smul hlam).posSemidef_add hPhi

/-- Positive definiteness of `Phiᵀ * Phi + lamKernel • 1` when `0 ≤ lamKernel` and
`Phiᵀ * Phi` is positive definite. -/
theorem posDef_ridgeNormalMatrix_of_posDef {T p : ℕ} (Phi : Matrix (Fin T) (Fin p) ℝ)
    {lamKernel : ℝ} (hlam : 0 ≤ lamKernel) (hPhi : (Phiᵀ * Phi).PosDef) :
    (Phiᵀ * Phi + lamKernel • (1 : Matrix (Fin p) (Fin p) ℝ)).PosDef := by
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · simpa using hPhi
  · exact posDef_ridgeNormalMatrix Phi hlam_pos

private lemma vecMul_eq_transpose_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : Fin m → ℝ) :
    y ᵥ* A = Aᵀ *ᵥ y := by
  rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose]

private lemma stage2RidgeObjective_quadratic_expansion {T p : ℕ}
    (Phi : Matrix (Fin T) (Fin p) ℝ) (lamKernel : ℝ)
    (hM : (Phiᵀ * Phi + lamKernel • (1 : Matrix (Fin p) (Fin p) ℝ)).PosDef)
    (r : EuclideanSpace ℝ (Fin T)) (phi : EuclideanSpace ℝ (Fin p)) :
    let phiHat := stage2RidgeEstimator Phi lamKernel r
    let M := Phiᵀ * Phi + lamKernel • (1 : Matrix (Fin p) (Fin p) ℝ)
    stage2RidgeObjective r Phi lamKernel phi =
      stage2RidgeObjective r Phi lamKernel phiHat +
        (phi - phiHat).ofLp ⬝ᵥ (M *ᵥ (phi - phiHat).ofLp) := by
  intro phiHat M
  set d : EuclideanSpace ℝ (Fin p) := phi - phiHat
  have hphi_eq : phi = phiHat + d := (add_sub_cancel phiHat phi).symm
  have hdet : IsUnit M.det := Ne.isUnit hM.det_pos.ne'
  have hM_phiHat : M *ᵥ phiHat.ofLp = Phiᵀ *ᵥ r.ofLp := by
    change M *ᵥ (M⁻¹ *ᵥ (Phiᵀ *ᵥ r.ofLp)) = Phiᵀ *ᵥ r.ofLp
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]
  have hcross :
      ⟪r - Phi.toEuclideanLin phiHat, Phi.toEuclideanLin d⟫ = lamKernel * ⟪phiHat, d⟫ := by
    have hinner1 : ⟪r, Phi.toEuclideanLin d⟫ = (Phiᵀ *ᵥ r.ofLp) ⬝ᵥ d.ofLp := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      change r.ofLp ⬝ᵥ (Phi *ᵥ d.ofLp) = (Phiᵀ *ᵥ r.ofLp) ⬝ᵥ d.ofLp
      rw [Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec]
    have hinner2 :
        ⟪Phi.toEuclideanLin phiHat, Phi.toEuclideanLin d⟫ =
          ((Phiᵀ * Phi) *ᵥ phiHat.ofLp) ⬝ᵥ d.ofLp := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      change (Phi *ᵥ phiHat.ofLp) ⬝ᵥ (Phi *ᵥ d.ofLp) = ((Phiᵀ * Phi) *ᵥ phiHat.ofLp) ⬝ᵥ d.ofLp
      rw [Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec, Matrix.mulVec_mulVec]
    have hinner3 : lamKernel * ⟪phiHat, d⟫ = (lamKernel • phiHat.ofLp) ⬝ᵥ d.ofLp := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
        smul_dotProduct, smul_eq_mul]
    have hsum_M : lamKernel • phiHat.ofLp + (Phiᵀ * Phi) *ᵥ phiHat.ofLp = M *ᵥ phiHat.ofLp := by
      simp only [M, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]; abel
    rw [inner_sub_left, hinner1, hinner2, hinner3, sub_eq_iff_eq_add, ← add_dotProduct,
      hsum_M, hM_phiHat]
  have hquad_d : (d.ofLp ⬝ᵥ (M *ᵥ d.ofLp)) = ‖Phi.toEuclideanLin d‖ ^ 2 + lamKernel * ‖d‖ ^ 2 := by
    have h1 : ‖Phi.toEuclideanLin d‖ ^ 2 = d.ofLp ⬝ᵥ ((Phiᵀ * Phi) *ᵥ d.ofLp) := by
      have hnorm : ‖Phi.toEuclideanLin d‖ ^ 2 = ∑ i : Fin T, (Phi *ᵥ d.ofLp) i ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]; exact Finset.sum_congr rfl fun i _ ↦ rfl
      have hdot : (∑ i : Fin T, (Phi *ᵥ d.ofLp) i ^ 2) = (Phi *ᵥ d.ofLp) ⬝ᵥ (Phi *ᵥ d.ofLp) := by
        simp only [dotProduct, sq]
      rw [hnorm, hdot, Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec, Matrix.mulVec_mulVec,
        dotProduct_comm]
    have h2 : ‖d‖ ^ 2 = d.ofLp ⬝ᵥ d.ofLp := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp only [dotProduct, sq]
    simp only [M, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul, h1, h2]
  rw [hphi_eq]; simp only [stage2RidgeObjective_def, map_add]
  have hsub : r - (Phi.toEuclideanLin phiHat + Phi.toEuclideanLin d) =
      (r - Phi.toEuclideanLin phiHat) - Phi.toEuclideanLin d := by abel
  rw [hsub, norm_sub_sq_real, norm_add_sq_real, hquad_d]; linarith

private lemma stage2RidgeEstimator_isMinOn_and_unique_aux {T p : ℕ}
    (Phi : Matrix (Fin T) (Fin p) ℝ) (lamKernel : ℝ)
    (hM : (Phiᵀ * Phi + lamKernel • (1 : Matrix (Fin p) (Fin p) ℝ)).PosDef)
    (r : EuclideanSpace ℝ (Fin T)) :
    IsMinOn (stage2RidgeObjective r Phi lamKernel) Set.univ
      (stage2RidgeEstimator Phi lamKernel r) ∧
    ∀ phi : EuclideanSpace ℝ (Fin p),
      IsMinOn (stage2RidgeObjective r Phi lamKernel) Set.univ phi →
        phi = stage2RidgeEstimator Phi lamKernel r := by
  let phiHat := stage2RidgeEstimator Phi lamKernel r
  have hmin : IsMinOn (stage2RidgeObjective r Phi lamKernel) Set.univ phiHat := fun phi _ ↦ by
    change stage2RidgeObjective r Phi lamKernel phiHat ≤ stage2RidgeObjective r Phi lamKernel phi
    rw [stage2RidgeObjective_quadratic_expansion Phi lamKernel hM r phi]
    have hnn : 0 ≤ (phi - phiHat).ofLp ⬝ᵥ
        ((Phiᵀ * Phi + lamKernel • (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ (phi - phiHat).ofLp) := by
      simpa using hM.posSemidef.dotProduct_mulVec_nonneg (phi - phiHat).ofLp
    linarith
  refine ⟨hmin, fun phi hphi ↦ ?_⟩
  by_contra hne
  have hpos : 0 < (phi - phiHat).ofLp ⬝ᵥ
      ((Phiᵀ * Phi + lamKernel • (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ (phi - phiHat).ofLp) := by
    simpa using hM.dotProduct_mulVec_pos
      (fun h0 ↦ hne (sub_eq_zero.mp (WithLp.ofLp_injective 2 h0)))
  have hlt : stage2RidgeObjective r Phi lamKernel phiHat <
      stage2RidgeObjective r Phi lamKernel phi := by
    rw [stage2RidgeObjective_quadratic_expansion Phi lamKernel hM r phi]; linarith
  exact (not_le_of_gt hlt) (hphi (Set.mem_univ phiHat))

/-- Global optimality and uniqueness of `Papers.arxiv_2607_25664.stage2RidgeEstimator` for
`0 < lamKernel`. -/
theorem stage2RidgeEstimator_isMinOn_and_unique {T p : ℕ}
    (Phi : Matrix (Fin T) (Fin p) ℝ) {lamKernel : ℝ} (hlam : 0 < lamKernel)
    (r : EuclideanSpace ℝ (Fin T)) :
    IsMinOn (stage2RidgeObjective r Phi lamKernel) Set.univ
      (stage2RidgeEstimator Phi lamKernel r) ∧
    ∀ phi : EuclideanSpace ℝ (Fin p),
      IsMinOn (stage2RidgeObjective r Phi lamKernel) Set.univ phi →
        phi = stage2RidgeEstimator Phi lamKernel r :=
  stage2RidgeEstimator_isMinOn_and_unique_aux Phi lamKernel
    (posDef_ridgeNormalMatrix Phi hlam) r

/-- Global optimality and uniqueness of `Papers.arxiv_2607_25664.stage2RidgeEstimator` when
`0 ≤ lamKernel` and `Phiᵀ * Phi` is positive definite. -/
theorem stage2RidgeEstimator_isMinOn_and_unique_of_posDef {T p : ℕ}
    (Phi : Matrix (Fin T) (Fin p) ℝ) {lamKernel : ℝ} (hlam : 0 ≤ lamKernel)
    (hPhi : (Phiᵀ * Phi).PosDef) (r : EuclideanSpace ℝ (Fin T)) :
    IsMinOn (stage2RidgeObjective r Phi lamKernel) Set.univ
      (stage2RidgeEstimator Phi lamKernel r) ∧
    ∀ phi : EuclideanSpace ℝ (Fin p),
      IsMinOn (stage2RidgeObjective r Phi lamKernel) Set.univ phi →
        phi = stage2RidgeEstimator Phi lamKernel r :=
  stage2RidgeEstimator_isMinOn_and_unique_aux Phi lamKernel
    (posDef_ridgeNormalMatrix_of_posDef Phi hlam hPhi) r

section L2OperatorNorm

open scoped Matrix.Norms.L2Operator

/-- Spectral norm bound `‖Phi‖ ≤ √(T * p)` for any `T × p` matrix `Phi` with entries in
`[0, 1]`. -/
theorem l2_opNorm_le_sqrt_mul_of_mem_Icc {T p : ℕ} (Phi : Matrix (Fin T) (Fin p) ℝ)
    (hPhi : ∀ t j, Phi t j ∈ Set.Icc (0 : ℝ) 1) :
    ‖Phi‖ ≤ √((T * p : ℕ) : ℝ) := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
  change ‖Phi.toEuclideanLin x‖ ≤ √((T * p : ℕ) : ℝ) * ‖x‖
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  have hnorm_y : ‖Phi.toEuclideanLin x‖ ^ 2 = ∑ t : Fin T, (∑ j : Fin p, Phi t j * x j) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; exact Finset.sum_congr rfl fun t _ ↦ rfl
  have hnorm_x : ‖x‖ ^ 2 = ∑ j : Fin p, x j ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq]
  have hrow : ∀ t : Fin T, (∑ j : Fin p, Phi t j * x j) ^ 2 ≤ (p : ℝ) * ‖x‖ ^ 2 := fun t ↦ by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin p))
      (fun j ↦ Phi t j) (fun j ↦ x j)
    have hphi_sq : ∑ j : Fin p, Phi t j ^ 2 ≤ (p : ℝ) := by
      calc ∑ j : Fin p, Phi t j ^ 2
        _ ≤ ∑ _j : Fin p, (1 : ℝ) :=
            Finset.sum_le_sum fun j _ ↦ by nlinarith [(hPhi t j).1, (hPhi t j).2]
        _ = (p : ℝ) := by simp
    rw [← hnorm_x] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right hphi_sq (sq_nonneg ‖x‖))
  have hsum : ‖Phi.toEuclideanLin x‖ ^ 2 ≤ (T : ℝ) * ((p : ℝ) * ‖x‖ ^ 2) := by
    rw [hnorm_y]
    calc ∑ t : Fin T, (∑ j : Fin p, Phi t j * x j) ^ 2
      _ ≤ ∑ _t : Fin T, (p : ℝ) * ‖x‖ ^ 2 := Finset.sum_le_sum fun t _ ↦ hrow t
      _ = (T : ℝ) * ((p : ℝ) * ‖x‖ ^ 2) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hrhs : (√((T * p : ℕ) : ℝ) * ‖x‖) ^ 2 = (T : ℝ) * ((p : ℝ) * ‖x‖ ^ 2) := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Nat.cast_mul]; ring
  linarith

private lemma l2_opNorm_inv_le_of_quad_ge {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.PosDef) {c : ℝ} (hc : 0 < c)
    (hquad : ∀ u : Fin p → ℝ, c * (u ⬝ᵥ u) ≤ u ⬝ᵥ (M *ᵥ u)) :
    ‖M⁻¹‖ ≤ 1 / c := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
  change ‖M⁻¹.toEuclideanLin y‖ ≤ (1 / c) * ‖y‖
  let x : EuclideanSpace ℝ (Fin p) := M⁻¹.toEuclideanLin y
  have hdet : IsUnit M.det := Ne.isUnit hM.det_pos.ne'
  have hMx : M *ᵥ x.ofLp = y.ofLp := by
    change M *ᵥ (M⁻¹ *ᵥ y.ofLp) = y.ofLp
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]
  have hnorm_x : ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp only [dotProduct, sq]
  have hinner_xy : x.ofLp ⬝ᵥ y.ofLp ≤ ‖x‖ * ‖y‖ := by
    have h := real_inner_le_norm x y
    rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h
  have hle : c * ‖x‖ ^ 2 ≤ ‖x‖ * ‖y‖ := by
    calc c * ‖x‖ ^ 2 = c * (x.ofLp ⬝ᵥ x.ofLp) := by rw [hnorm_x]
      _ ≤ x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) := hquad x.ofLp
      _ = x.ofLp ⬝ᵥ y.ofLp := by rw [hMx]
      _ ≤ ‖x‖ * ‖y‖ := hinner_xy
  rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hx_pos
  · change ‖x‖ ≤ (1 / c) * ‖y‖; rw [← hx0]; positivity
  · have hcx : c * ‖x‖ ≤ ‖y‖ := le_of_mul_le_mul_right (by linarith) hx_pos
    change ‖x‖ ≤ (1 / c) * ‖y‖; rw [one_div_mul_eq_div, le_div_iff₀ hc]; linarith

end L2OperatorNorm

private lemma abs_subgaussian_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {v t : ℝ} (ht : 0 ≤ t)
    (hsubg : ProbabilityTheory.HasSubgaussianMGF X ⟨v ^ 2, sq_nonneg v⟩ P) :
    P.real {ω | t < |X ω|} ≤ 2 * Real.exp (-t ^ 2 / (2 * v ^ 2)) := by
  have hup : P.real {ω | t < X ω} ≤ Real.exp (-t ^ 2 / (2 * v ^ 2)) :=
    (measureReal_mono fun ω hω ↦ le_of_lt (by simpa using hω)).trans (hsubg.measure_ge_le ht)
  have hlo : P.real {ω | t < -X ω} ≤ Real.exp (-t ^ 2 / (2 * v ^ 2)) :=
    (measureReal_mono fun ω hω ↦ le_of_lt (by simpa using hω)).trans (hsubg.neg.measure_ge_le ht)
  have hsub : {ω | t < |X ω|} ⊆ {ω | t < X ω} ∪ {ω | t < -X ω} := fun ω hω ↦ by
    simpa only [Set.mem_ofPred_eq, Set.mem_union, lt_abs] using hω
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith))

private lemma subgaussian_coord_abs_le_prob {T p : ℕ} (hT : 1 ≤ T) (hp : 1 ≤ p)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Fin p → Ω → ℝ) {sigma delta : ℝ} (hsigma : 0 ≤ sigma)
    (hdelta : delta ∈ Set.Ioo (0 : ℝ) 1)
    (hsubg : ∀ j : Fin p,
      ProbabilityTheory.HasSubgaussianMGF
        (X j) ⟨(sigma * √(T : ℝ)) ^ 2, sq_nonneg _⟩ P) :
    let tCoord : ℝ := sigma * √(2 * (T : ℝ) * Real.log (2 * (p : ℝ) / delta))
    1 - delta ≤ P.real {ω | ∀ j : Fin p, |X j ω| ≤ tCoord} := by
  intro tCoord
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hdelta_pos : 0 < delta := hdelta.1
  have hlog_pos : 0 < Real.log (2 * (p : ℝ) / delta) := by
    rw [Real.log_pos_iff (by positivity), one_lt_div hdelta_pos]
    have hp_ge : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith [hdelta.2]
  have htCoord_nn : 0 ≤ tCoord := mul_nonneg hsigma (Real.sqrt_nonneg _)
  have hcoord_tail : ∀ j : Fin p, P.real {ω | tCoord < |X j ω|} ≤ delta / (p : ℝ) := by
    intro j
    rcases eq_or_lt_of_le hsigma with rfl | hsigma_pos
    · have ht0 : tCoord = 0 := by simp [tCoord]
      have hc0 : (⟨(0 * √(T : ℝ)) ^ 2, sq_nonneg _⟩ : ℝ≥0) = 0 := by ext; simp
      have hae : X j =ᵐ[P] 0 := (hc0 ▸ hsubg j).ae_eq_zero_of_hasSubgaussianMGF_zero
      have hnull : P {ω | tCoord < |X j ω|} = 0 := by
        refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae)
        simp only [Set.mem_ofPred_eq, ht0] at hω ⊢
        intro hx0; change X j ω = 0 at hx0; rw [hx0, abs_zero] at hω; exact lt_irrefl 0 hω
      simp only [Measure.real, hnull, ENNReal.toReal_zero]; positivity
    · have htail := abs_subgaussian_tail_le htCoord_nn (hsubg j)
      have hsq_t : tCoord ^ 2 = sigma ^ 2 * (2 * (T : ℝ) * Real.log (2 * (p : ℝ) / delta)) := by
        dsimp [tCoord]; rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hsq_v : (sigma * √(T : ℝ)) ^ 2 = sigma ^ 2 * (T : ℝ) := by
        rw [mul_pow, Real.sq_sqrt hT_pos.le]
      have hdiv : -tCoord ^ 2 / (2 * (sigma * √(T : ℝ)) ^ 2) =
          Real.log (delta / (2 * (p : ℝ))) := by
        rw [hsq_t, hsq_v]
        have h1 :
            -(sigma ^ 2 * (2 * (T : ℝ) * Real.log (2 * (p : ℝ) / delta))) /
              (2 * (sigma ^ 2 * (T : ℝ))) =
            -Real.log (2 * (p : ℝ) / delta) := by field_simp
        rw [h1, ← Real.log_inv, inv_div]
      rw [hdiv, Real.exp_log (by positivity)] at htail
      have h2 : 2 * (delta / (2 * (p : ℝ))) = delta / (p : ℝ) := by field_simp
      linarith
  let G : Set Ω := {ω | ∀ j : Fin p, |X j ω| ≤ tCoord}
  have hG_null : NullMeasurableSet G P := by
    have hG_eq : G = ⋂ j : Fin p, {ω | |X j ω| ≤ tCoord} := by ext ω; simp [G]
    rw [hG_eq]
    exact NullMeasurableSet.iInter fun j ↦ nullMeasurableSet_le
      (continuous_abs.measurable.comp_aemeasurable (hsubg j).aemeasurable) aemeasurable_const
  have hcompl_sub : Gᶜ ⊆ ⋃ j : Fin p, {ω | tCoord < |X j ω|} := fun ω hω ↦ by
    simpa [G] using hω
  have hcompl_le : P.real Gᶜ ≤ delta := by
    calc P.real Gᶜ
      _ ≤ P.real (⋃ j : Fin p, {ω | tCoord < |X j ω|}) := measureReal_mono hcompl_sub
      _ ≤ ∑ j : Fin p, P.real {ω | tCoord < |X j ω|} := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _j : Fin p, (delta / (p : ℝ)) := Finset.sum_le_sum fun j _ ↦ hcoord_tail j
      _ = delta := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  have hprob_compl : P.real Gᶜ = 1 - P.real G := probReal_compl_eq_one_sub₀ hG_null
  linarith

private lemma ridge_estimator_error_eq {T p : ℕ} (Phi : Matrix (Fin T) (Fin p) ℝ)
    (phiStar : EuclideanSpace ℝ (Fin p)) (etaDet eps : EuclideanSpace ℝ (Fin T))
    (lamKernel : ℝ)
    (hM : (Phiᵀ * Phi + lamKernel • (1 : Matrix (Fin p) (Fin p) ℝ)).PosDef) :
    let M : Matrix (Fin p) (Fin p) ℝ :=
      Phiᵀ * Phi + lamKernel • (1 : Matrix (Fin p) (Fin p) ℝ)
    stage2RidgeEstimator Phi lamKernel (Phi.toEuclideanLin phiStar + etaDet + eps) - phiStar =
      M⁻¹.toEuclideanLin
        (WithLp.toLp 2 (Phiᵀ *ᵥ eps.ofLp) + WithLp.toLp 2 (Phiᵀ *ᵥ etaDet.ofLp) -
          lamKernel • phiStar) := by
  intro M
  apply WithLp.ofLp_injective 2
  have hdetM : IsUnit M.det := Ne.isUnit hM.det_pos.ne'
  have hmul_assoc : Phiᵀ *ᵥ (Phi *ᵥ phiStar.ofLp) = (Phiᵀ * Phi) *ᵥ phiStar.ofLp :=
    Matrix.mulVec_mulVec phiStar.ofLp Phiᵀ Phi
  have hM_phiStar :
      (Phiᵀ * Phi) *ᵥ phiStar.ofLp = M *ᵥ phiStar.ofLp - lamKernel • phiStar.ofLp := by
    simp only [M, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]; abel
  have hr_ofLp : (Phi.toEuclideanLin phiStar + etaDet + eps).ofLp =
      Phi *ᵥ phiStar.ofLp + etaDet.ofLp + eps.ofLp := rfl
  have hr_vec : Phiᵀ *ᵥ (Phi.toEuclideanLin phiStar + etaDet + eps).ofLp =
      M *ᵥ phiStar.ofLp +
        (WithLp.toLp 2 (Phiᵀ *ᵥ eps.ofLp) + WithLp.toLp 2 (Phiᵀ *ᵥ etaDet.ofLp) -
          lamKernel • phiStar).ofLp := by
    rw [hr_ofLp, Matrix.mulVec_add, Matrix.mulVec_add, hmul_assoc, hM_phiStar]
    simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul]; abel
  have hhat_ofLp :
      (stage2RidgeEstimator Phi lamKernel (Phi.toEuclideanLin phiStar + etaDet + eps)).ofLp =
        M⁻¹ *ᵥ (Phiᵀ *ᵥ (Phi.toEuclideanLin phiStar + etaDet + eps).ofLp) := rfl
  have hminv_ofLp :
      (M⁻¹.toEuclideanLin (WithLp.toLp 2 (Phiᵀ *ᵥ eps.ofLp) +
        WithLp.toLp 2 (Phiᵀ *ᵥ etaDet.ofLp) - lamKernel • phiStar)).ofLp =
      M⁻¹ *ᵥ (WithLp.toLp 2 (Phiᵀ *ᵥ eps.ofLp) +
        WithLp.toLp 2 (Phiᵀ *ᵥ etaDet.ofLp) - lamKernel • phiStar).ofLp := rfl
  rw [WithLp.ofLp_sub, hhat_ofLp, hr_vec, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul M hdetM, Matrix.one_mulVec, hminv_ofLp]; abel

/-- High-probability `ℓ₂` estimation error bound for the Stage 2 ridge kernel estimator:
when `Phi` has entries in `[0, 1]` and restricted strong convexity `(T * mu0) I ⪯ Phiᵀ Phi`
(`mu0 > 0`), deterministic residual `‖etaDet‖₂ ≤ B √T`, and coordinatewise `(sigma √T)`-sub-Gaussian
projected noise `Phiᵀ eps`, the ridge estimator `phiHat` satisfies the finite-sample error bound
with probability at least `1 - delta`. -/
theorem ridge_kernel_estimation_bound {T n : ℕ} (hT : 1 ≤ T)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Phi : Matrix (Fin T) (Fin (n + 1)) ℝ)
    (phiStar : EuclideanSpace ℝ (Fin (n + 1)))
    (etaDet : EuclideanSpace ℝ (Fin T))
    (eps : Ω → EuclideanSpace ℝ (Fin T))
    {B sigma mu0 lamKernel delta : ℝ}
    (hPhi : ∀ t j, Phi t j ∈ Set.Icc (0 : ℝ) 1)
    (heta : ‖etaDet‖ ≤ B * √(T : ℝ))
    (hsigma : 0 ≤ sigma)
    (hsubg : ∀ j : Fin (n + 1),
      ProbabilityTheory.HasSubgaussianMGF
        (fun ω ↦ (Phiᵀ *ᵥ (eps ω).ofLp) j) ⟨(sigma * √(T : ℝ)) ^ 2, sq_nonneg _⟩ P)
    (hmu0_pos : 0 < mu0)
    (hmu0 : ∀ u : Fin (n + 1) → ℝ, (T : ℝ) * mu0 * (u ⬝ᵥ u) ≤ u ⬝ᵥ ((Phiᵀ * Phi) *ᵥ u))
    (hlam : 0 ≤ lamKernel)
    (hdelta : delta ∈ Set.Ioo (0 : ℝ) 1) :
    let r : Ω → EuclideanSpace ℝ (Fin T) := fun ω ↦ Phi.toEuclideanLin phiStar + etaDet + eps ω
    let phiHat : Ω → EuclideanSpace ℝ (Fin (n + 1)) :=
      fun ω ↦ stage2RidgeEstimator Phi lamKernel (r ω)
    1 - delta ≤ P.real {ω | ‖phiHat ω - phiStar‖ ≤
      (sigma / mu0) *
        √(2 * ((n + 1 : ℕ) : ℝ) * Real.log (2 * ((n + 1 : ℕ) : ℝ) / delta) / (T : ℝ)) +
      √((n + 1 : ℕ) : ℝ) * B / mu0 +
      lamKernel * ‖phiStar‖ / ((T : ℝ) * mu0 + lamKernel)} := by
  intro r phiHat
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hsqrtT_pos : 0 < √(T : ℝ) := Real.sqrt_pos.mpr hT_pos
  have hB_nn : 0 ≤ B := nonneg_of_mul_nonneg_left ((norm_nonneg etaDet).trans heta) hsqrtT_pos
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hTmu_pos : 0 < (T : ℝ) * mu0 := mul_pos hT_pos hmu0_pos
  have hden_pos : 0 < (T : ℝ) * mu0 + lamKernel := by linarith
  have hdelta_pos : 0 < delta := hdelta.1
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Phiᵀ * Phi + lamKernel • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
  have hM_quad : ∀ u : Fin (n + 1) → ℝ,
      ((T : ℝ) * mu0 + lamKernel) * (u ⬝ᵥ u) ≤ u ⬝ᵥ (M *ᵥ u) := fun u ↦ by
    have h2 : u ⬝ᵥ (M *ᵥ u) = u ⬝ᵥ ((Phiᵀ * Phi) *ᵥ u) + lamKernel * (u ⬝ᵥ u) := by
      simp only [M, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
    linarith [hmu0 u]
  have hM_posDef : M.PosDef := by
    have hHerm : M.IsHermitian :=
      (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.isHermitian_conjTranspose_mul_self Phi : (Phiᵀ * Phi).IsHermitian).add
        ((IsSelfAdjoint.all lamKernel).smul Matrix.isHermitian_one)
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun u hu ↦ ?_
    rw [star_trivial]; obtain ⟨j, hj⟩ := Function.ne_iff.mp hu
    exact lt_of_lt_of_le (mul_pos hden_pos (Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (u i))
      ⟨j, Finset.mem_univ j, mul_self_pos.mpr hj⟩)) (hM_quad u)
  let tCoord : ℝ := sigma * √(2 * (T : ℝ) * Real.log (2 * ((n + 1 : ℕ) : ℝ) / delta))
  have hlog_pos : 0 < Real.log (2 * ((n + 1 : ℕ) : ℝ) / delta) := by
    rw [Real.log_pos_iff (by positivity), one_lt_div hdelta_pos]
    have hn1_ge : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    linarith [hdelta.2]
  let X : Fin (n + 1) → Ω → ℝ := fun j ω ↦ (Phiᵀ *ᵥ (eps ω).ofLp) j
  have hG_prob : 1 - delta ≤ P.real {ω | ∀ j : Fin (n + 1), |X j ω| ≤ tCoord} :=
    subgaussian_coord_abs_le_prob hT (Nat.succ_pos n) X hsigma hdelta hsubg
  open scoped Matrix.Norms.L2Operator in
  have hMinv_norm : ‖M⁻¹‖ ≤ 1 / ((T : ℝ) * mu0 + lamKernel) :=
    l2_opNorm_inv_le_of_quad_ge hM_posDef hden_pos hM_quad
  let etaVec : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 (Phiᵀ *ᵥ etaDet.ofLp)
  let epsVec : Ω → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun ω ↦ WithLp.toLp 2 (Phiᵀ *ᵥ (eps ω).ofLp)
  open scoped Matrix.Norms.L2Operator in
  have heta_norm : ‖etaVec‖ ≤ √((n + 1 : ℕ) : ℝ) * B * (T : ℝ) := by
    have hPhiT_norm : ‖Phiᵀ‖ ≤ √((T * (n + 1) : ℕ) : ℝ) := by
      have hconj : ‖Phiᵀ‖ = ‖Phi‖ := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.l2_opNorm_conjTranspose Phi
      exact hconj ▸ l2_opNorm_le_sqrt_mul_of_mem_Icc Phi hPhi
    have heta_mul : ‖etaVec‖ ≤ ‖Phiᵀ‖ * ‖etaDet‖ := by
      change ‖WithLp.toLp 2 (Phiᵀ *ᵥ etaDet.ofLp)‖ ≤ ‖Phiᵀ‖ * ‖etaDet‖
      exact Matrix.l2_opNorm_mulVec Phiᵀ etaDet
    refine heta_mul.trans ((mul_le_mul hPhiT_norm heta (norm_nonneg etaDet)
      (Real.sqrt_nonneg _)).trans_eq ?_)
    rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg T)]
    have hsqT : √(T : ℝ) * √(T : ℝ) = (T : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg T)
    calc √(T : ℝ) * √((n + 1 : ℕ) : ℝ) * (B * √(T : ℝ))
      _ = √((n + 1 : ℕ) : ℝ) * B * (√(T : ℝ) * √(T : ℝ)) := by ring
      _ = √((n + 1 : ℕ) : ℝ) * B * (T : ℝ) := by rw [hsqT]
  have heps_norm : ∀ ω, (∀ j : Fin (n + 1), |X j ω| ≤ tCoord) →
      ‖epsVec ω‖ ≤
        sigma * √(2 * ((n + 1 : ℕ) : ℝ) * (T : ℝ) *
          Real.log (2 * ((n + 1 : ℕ) : ℝ) / delta)) := fun ω hω ↦ by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    have hnorm_sq : ‖epsVec ω‖ ^ 2 = ∑ j : Fin (n + 1), X j ω ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
    have hsum_le : ‖epsVec ω‖ ^ 2 ≤ ((n + 1 : ℕ) : ℝ) * tCoord ^ 2 := by
      rw [hnorm_sq]
      calc ∑ j : Fin (n + 1), X j ω ^ 2
        _ ≤ ∑ _j : Fin (n + 1), tCoord ^ 2 := Finset.sum_le_sum fun j _ ↦ by
            rw [← sq_abs (X j ω)]; exact pow_le_pow_left₀ (abs_nonneg _) (hω j) 2
        _ = ((n + 1 : ℕ) : ℝ) * tCoord ^ 2 := by simp
    have hrhs_eq :
        (sigma * √(2 * ((n + 1 : ℕ) : ℝ) * (T : ℝ) *
          Real.log (2 * ((n + 1 : ℕ) : ℝ) / delta))) ^ 2 =
        ((n + 1 : ℕ) : ℝ) * tCoord ^ 2 := by
      dsimp [tCoord]
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
    linarith
  have hterm1 :
      (sigma * √(2 * ((n + 1 : ℕ) : ℝ) * (T : ℝ) *
        Real.log (2 * ((n + 1 : ℕ) : ℝ) / delta))) / ((T : ℝ) * mu0 + lamKernel) ≤
      (sigma / mu0) *
        √(2 * ((n + 1 : ℕ) : ℝ) * Real.log (2 * ((n + 1 : ℕ) : ℝ) / delta) / (T : ℝ)) := by
    have hdiv1 := div_le_div_of_nonneg_left (a := sigma * √(2 * ((n + 1 : ℕ) : ℝ) * (T : ℝ) *
      Real.log (2 * ((n + 1 : ℕ) : ℝ) / delta))) (by positivity) hTmu_pos
      (by linarith : (T : ℝ) * mu0 ≤ (T : ℝ) * mu0 + lamKernel)
    have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'
    have hdiv_eq :
        2 * ((n + 1 : ℕ) : ℝ) * Real.log (2 * ((n + 1 : ℕ) : ℝ) / delta) / (T : ℝ) =
        (2 * ((n + 1 : ℕ) : ℝ) * (T : ℝ) *
          Real.log (2 * ((n + 1 : ℕ) : ℝ) / delta)) / (T : ℝ) ^ 2 := by field_simp
    have hsqrt_eq :
        √(2 * ((n + 1 : ℕ) : ℝ) * (T : ℝ) *
          Real.log (2 * ((n + 1 : ℕ) : ℝ) / delta)) / (T : ℝ) =
        √(2 * ((n + 1 : ℕ) : ℝ) * Real.log (2 * ((n + 1 : ℕ) : ℝ) / delta) / (T : ℝ)) := by
      rw [hdiv_eq, Real.sqrt_div (by positivity), Real.sqrt_sq hT_pos.le]
    calc (sigma * √(2 * ((n + 1 : ℕ) : ℝ) * (T : ℝ) *
            Real.log (2 * ((n + 1 : ℕ) : ℝ) / delta))) / ((T : ℝ) * mu0 + lamKernel)
      _ ≤ (sigma * √(2 * ((n + 1 : ℕ) : ℝ) * (T : ℝ) *
            Real.log (2 * ((n + 1 : ℕ) : ℝ) / delta))) / ((T : ℝ) * mu0) := hdiv1
      _ = (sigma / mu0) * (√(2 * ((n + 1 : ℕ) : ℝ) * (T : ℝ) *
            Real.log (2 * ((n + 1 : ℕ) : ℝ) / delta)) / (T : ℝ)) := by ring
      _ = (sigma / mu0) *
            √(2 * ((n + 1 : ℕ) : ℝ) * Real.log (2 * ((n + 1 : ℕ) : ℝ) / delta) / (T : ℝ)) := by
            rw [hsqrt_eq]
  have hterm2 :
      (√((n + 1 : ℕ) : ℝ) * B * (T : ℝ)) / ((T : ℝ) * mu0 + lamKernel) ≤
      √((n + 1 : ℕ) : ℝ) * B / mu0 := by
    have hdiv1 := div_le_div_of_nonneg_left (a := √((n + 1 : ℕ) : ℝ) * B * (T : ℝ))
      (by positivity) hTmu_pos (by linarith : (T : ℝ) * mu0 ≤ (T : ℝ) * mu0 + lamKernel)
    have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'
    have hdiv2 : (√((n + 1 : ℕ) : ℝ) * B * (T : ℝ)) / ((T : ℝ) * mu0) =
        √((n + 1 : ℕ) : ℝ) * B / mu0 := by field_simp
    linarith
  refine hG_prob.trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [ridge_estimator_error_eq Phi phiStar etaDet (eps ω) lamKernel hM_posDef]
  open scoped Matrix.Norms.L2Operator in
  have hmul : ‖M⁻¹.toEuclideanLin (epsVec ω + etaVec - lamKernel • phiStar)‖ ≤
      ‖M⁻¹‖ * ‖epsVec ω + etaVec - lamKernel • phiStar‖ := by
    change ‖WithLp.toLp 2 (M⁻¹ *ᵥ (epsVec ω + etaVec - lamKernel • phiStar).ofLp)‖ ≤
      ‖M⁻¹‖ * ‖epsVec ω + etaVec - lamKernel • phiStar‖
    exact Matrix.l2_opNorm_mulVec M⁻¹ _
  have htri : ‖epsVec ω + etaVec - lamKernel • phiStar‖ ≤
      ‖epsVec ω‖ + ‖etaVec‖ + lamKernel * ‖phiStar‖ := by
    have h1 := norm_sub_le (epsVec ω + etaVec) (lamKernel • phiStar)
    have h2 := norm_add_le (epsVec ω) etaVec
    have h3 : ‖lamKernel • phiStar‖ = lamKernel * ‖phiStar‖ := by
      rw [norm_smul, Real.norm_of_nonneg hlam]
    linarith
  open scoped Matrix.Norms.L2Operator in
  have hprod_le : ‖M⁻¹‖ * ‖epsVec ω + etaVec - lamKernel • phiStar‖ ≤
      (1 / ((T : ℝ) * mu0 + lamKernel)) *
        (sigma * √(2 * ((n + 1 : ℕ) : ℝ) * (T : ℝ) *
          Real.log (2 * ((n + 1 : ℕ) : ℝ) / delta)) +
        √((n + 1 : ℕ) : ℝ) * B * (T : ℝ) + lamKernel * ‖phiStar‖) :=
    mul_le_mul hMinv_norm (by linarith [heps_norm ω hω, heta_norm]) (norm_nonneg _) (by positivity)
  have hsplit :
      (1 / ((T : ℝ) * mu0 + lamKernel)) *
          (sigma * √(2 * ((n + 1 : ℕ) : ℝ) * (T : ℝ) *
            Real.log (2 * ((n + 1 : ℕ) : ℝ) / delta)) +
          √((n + 1 : ℕ) : ℝ) * B * (T : ℝ) + lamKernel * ‖phiStar‖) =
      (sigma * √(2 * ((n + 1 : ℕ) : ℝ) * (T : ℝ) *
          Real.log (2 * ((n + 1 : ℕ) : ℝ) / delta))) / ((T : ℝ) * mu0 + lamKernel) +
        (√((n + 1 : ℕ) : ℝ) * B * (T : ℝ)) / ((T : ℝ) * mu0 + lamKernel) +
        lamKernel * ‖phiStar‖ / ((T : ℝ) * mu0 + lamKernel) := by ring
  linarith

private lemma quad_ge_of_eigenvalues_ge {p : ℕ} {B : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.IsHermitian) {c : ℝ} (hc : ∀ i : Fin p, c ≤ hB.eigenvalues i)
    (u : Fin p → ℝ) :
    c * (u ⬝ᵥ u) ≤ u ⬝ᵥ (B *ᵥ u) := by
  let U : Matrix (Fin p) (Fin p) ℝ := hB.eigenvectorUnitary
  have hSpec : B = U * Matrix.diagonal hB.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hB.spectral_theorem
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hB.eigenvectorUnitary
  have hstarT : (star U)ᵀ = U := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
  let w : Fin p → ℝ := (star U) *ᵥ u
  have hU_vec : star U *ᵥ u = u ᵥ* U := by rw [← Matrix.vecMul_transpose]; congr 1
  have hww : w ⬝ᵥ w = u ⬝ᵥ u := by
    have h1 : u ᵥ* U ᵥ* star U = u ᵥ* (U * star U) := by
      ext j
      simp only [Matrix.vecMul, dotProduct, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul,
        mul_assoc]
      exact Finset.sum_comm
    dsimp [w]; rw [Matrix.dotProduct_mulVec, hU_vec, h1, hUU, Matrix.vecMul_one]
  have huBu : u ⬝ᵥ (B *ᵥ u) = ∑ i : Fin p, hB.eigenvalues i * w i ^ 2 := by
    conv_lhs => rw [hSpec]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← hU_vec]
    change w ⬝ᵥ (Matrix.diagonal hB.eigenvalues *ᵥ w) = ∑ i : Fin p, hB.eigenvalues i * w i ^ 2
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hcuu : c * (u ⬝ᵥ u) = ∑ i : Fin p, c * w i ^ 2 := by
    rw [← hww]; simp only [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hcuu, huBu]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hc i) (sq_nonneg (w i))

/-- Eigenvalue-hypothesis corollary of
`Papers.arxiv_2607_25664.ridge_kernel_estimation_bound`: assuming every eigenvalue of
`(Phiᵀ * Phi) / T` is at least `mu0 > 0` yields the same Stage 2 ridge error bound. -/
theorem ridge_kernel_estimation_bound_of_eigenvalues {T n : ℕ} (hT : 1 ≤ T)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Phi : Matrix (Fin T) (Fin (n + 1)) ℝ)
    (phiStar : EuclideanSpace ℝ (Fin (n + 1)))
    (etaDet : EuclideanSpace ℝ (Fin T))
    (eps : Ω → EuclideanSpace ℝ (Fin T))
    {B sigma mu0 lamKernel delta : ℝ}
    (hPhi : ∀ t j, Phi t j ∈ Set.Icc (0 : ℝ) 1)
    (heta : ‖etaDet‖ ≤ B * √(T : ℝ))
    (hsigma : 0 ≤ sigma)
    (hsubg : ∀ j : Fin (n + 1),
      ProbabilityTheory.HasSubgaussianMGF
        (fun ω ↦ (Phiᵀ *ᵥ (eps ω).ofLp) j) ⟨(sigma * √(T : ℝ)) ^ 2, sq_nonneg _⟩ P)
    (hmu0_pos : 0 < mu0)
    (heig : ∀ i : Fin (n + 1),
      mu0 ≤ (by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          (Matrix.posSemidef_conjTranspose_mul_self Phi).1 :
        (Phiᵀ * Phi).IsHermitian).eigenvalues i / (T : ℝ))
    (hlam : 0 ≤ lamKernel)
    (hdelta : delta ∈ Set.Ioo (0 : ℝ) 1) :
    let r : Ω → EuclideanSpace ℝ (Fin T) := fun ω ↦ Phi.toEuclideanLin phiStar + etaDet + eps ω
    let phiHat : Ω → EuclideanSpace ℝ (Fin (n + 1)) :=
      fun ω ↦ stage2RidgeEstimator Phi lamKernel (r ω)
    1 - delta ≤ P.real {ω | ‖phiHat ω - phiStar‖ ≤
      (sigma / mu0) *
        √(2 * ((n + 1 : ℕ) : ℝ) * Real.log (2 * ((n + 1 : ℕ) : ℝ) / delta) / (T : ℝ)) +
      √((n + 1 : ℕ) : ℝ) * B / mu0 +
      lamKernel * ‖phiStar‖ / ((T : ℝ) * mu0 + lamKernel)} := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  let hHerm : (Phiᵀ * Phi).IsHermitian := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_conjTranspose_mul_self Phi).1
  have hmu0 : ∀ u : Fin (n + 1) → ℝ, (T : ℝ) * mu0 * (u ⬝ᵥ u) ≤ u ⬝ᵥ ((Phiᵀ * Phi) *ᵥ u) :=
    quad_ge_of_eigenvalues_ge hHerm fun i ↦ by linarith [(le_div_iff₀ hT_pos).mp (heig i)]
  exact ridge_kernel_estimation_bound hT Phi phiStar etaDet eps hPhi heta hsigma hsubg
    hmu0_pos hmu0 hlam hdelta

end Stage2Ridge

/-! ### Two-Stream Forecasting Architecture -/

section TwoStreamForecast

/-- Two-stream future demand forecast combining Stream A (extrapolated smooth baseline
`xBaseFut`) with Stream B (deterministic event injection via `contextModulatedOp n fFut phiHat`
applied to `xSpecFut`). -/
noncomputable def twoStreamForecast {Tfut K : ℕ} (n : ℕ)
    (xBaseFut : EuclideanSpace ℝ (Fin Tfut))
    (fFut : Fin K → Fin Tfut → ℝ) (phiHat : Fin K → ℕ → ℝ)
    (xSpecFut : EuclideanSpace ℝ (Fin Tfut)) : EuclideanSpace ℝ (Fin Tfut) :=
  xBaseFut + (contextModulatedOp n fFut phiHat).toEuclideanLin xSpecFut

/-- Definitional unfolding of `Papers.arxiv_2607_25664.twoStreamForecast`. -/
theorem twoStreamForecast_def {Tfut K : ℕ} (n : ℕ)
    (xBaseFut : EuclideanSpace ℝ (Fin Tfut))
    (fFut : Fin K → Fin Tfut → ℝ) (phiHat : Fin K → ℕ → ℝ)
    (xSpecFut : EuclideanSpace ℝ (Fin Tfut)) :
    twoStreamForecast n xBaseFut fFut phiHat xSpecFut =
      xBaseFut + (contextModulatedOp n fFut phiHat).toEuclideanLin xSpecFut :=
  rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2607_25664.twoStreamForecast`. -/
@[simp]
theorem twoStreamForecast_apply {Tfut K : ℕ} (n : ℕ)
    (xBaseFut : EuclideanSpace ℝ (Fin Tfut))
    (fFut : Fin K → Fin Tfut → ℝ) (phiHat : Fin K → ℕ → ℝ)
    (xSpecFut : EuclideanSpace ℝ (Fin Tfut)) (t : Fin Tfut) :
    twoStreamForecast n xBaseFut fFut phiHat xSpecFut t =
      xBaseFut t + ∑ j : Fin Tfut,
        (if (j : ℕ) ≤ (t : ℕ) ∧ (t : ℕ) - (j : ℕ) ≤ n then
          ∑ m : Fin K, phiHat m ((t : ℕ) - (j : ℕ)) * fFut m j
        else 0) * xSpecFut j := by
  simp [twoStreamForecast_def, Matrix.mulVec, dotProduct, contextModulatedOp_apply]

/-- When no future events are active (`fFut m j = 0` for all `m` and `j`), the two-stream
forecast reduces to the Stream A baseline `xBaseFut`. -/
theorem twoStreamForecast_eq_baseline_of_zero_events {Tfut K : ℕ} (n : ℕ)
    (xBaseFut : EuclideanSpace ℝ (Fin Tfut))
    (fFut : Fin K → Fin Tfut → ℝ) (phiHat : Fin K → ℕ → ℝ)
    (xSpecFut : EuclideanSpace ℝ (Fin Tfut))
    (hf : ∀ m j, fFut m j = 0) :
    twoStreamForecast n xBaseFut fFut phiHat xSpecFut = xBaseFut := by
  ext t; simp [twoStreamForecast_apply, hf]

private lemma twoStreamForecast_diff_norm_le {Tfut K : ℕ} (n : ℕ)
    (xBaseFutHat xBaseFutStar : EuclideanSpace ℝ (Fin Tfut))
    (fFut : Fin K → Fin Tfut → ℝ) (phiHat phiStar : Fin K → ℕ → ℝ)
    (xSpecFutHat xSpecFutStar : EuclideanSpace ℝ (Fin Tfut)) :
    let dPhi : Fin K → ℕ → ℝ := fun m k ↦ phiHat m k - phiStar m k
    open scoped Matrix.Norms.L2Operator in
    ‖twoStreamForecast n xBaseFutHat fFut phiHat xSpecFutHat -
        twoStreamForecast n xBaseFutStar fFut phiStar xSpecFutStar‖ ≤
      ‖xBaseFutHat - xBaseFutStar‖ +
        ‖contextModulatedOp n fFut dPhi‖ * ‖xSpecFutHat‖ +
        ‖contextModulatedOp n fFut phiStar‖ * ‖xSpecFutHat - xSpecFutStar‖ := by
  intro dPhi
  open scoped Matrix.Norms.L2Operator in
  let Ahat := contextModulatedOp n fFut phiHat
  let Astar := contextModulatedOp n fFut phiStar
  have hdecomp :
      twoStreamForecast n xBaseFutHat fFut phiHat xSpecFutHat -
          twoStreamForecast n xBaseFutStar fFut phiStar xSpecFutStar =
        (xBaseFutHat - xBaseFutStar) +
          (Ahat - Astar).toEuclideanLin xSpecFutHat +
          Astar.toEuclideanLin (xSpecFutHat - xSpecFutStar) := by
    simp only [twoStreamForecast_def, LinearMap.sub_apply, map_sub]; abel
  rw [hdecomp, contextModulatedOp_sub n fFut phiHat phiStar]
  have h1 := norm_add_le
    ((xBaseFutHat - xBaseFutStar) + (contextModulatedOp n fFut dPhi).toEuclideanLin xSpecFutHat)
    (Astar.toEuclideanLin (xSpecFutHat - xSpecFutStar))
  have h2 := norm_add_le (xBaseFutHat - xBaseFutStar)
    ((contextModulatedOp n fFut dPhi).toEuclideanLin xSpecFutHat)
  have h3 : ‖(contextModulatedOp n fFut dPhi).toEuclideanLin xSpecFutHat‖ ≤
      ‖contextModulatedOp n fFut dPhi‖ * ‖xSpecFutHat‖ := by
    change ‖WithLp.toLp 2 (contextModulatedOp n fFut dPhi *ᵥ xSpecFutHat.ofLp)‖ ≤
      ‖contextModulatedOp n fFut dPhi‖ * ‖xSpecFutHat‖
    exact Matrix.l2_opNorm_mulVec (contextModulatedOp n fFut dPhi) xSpecFutHat
  have h4 : ‖Astar.toEuclideanLin (xSpecFutHat - xSpecFutStar)‖ ≤
      ‖Astar‖ * ‖xSpecFutHat - xSpecFutStar‖ := by
    change ‖WithLp.toLp 2 (Astar *ᵥ (xSpecFutHat - xSpecFutStar).ofLp)‖ ≤
      ‖Astar‖ * ‖xSpecFutHat - xSpecFutStar‖
    exact Matrix.l2_opNorm_mulVec Astar (xSpecFutHat - xSpecFutStar)
  linarith

/-- Forecast error decomposition bound in `ℓ₂` norm using `ℓ₁` kernel norms: when future event
features lie in `[0, 1]`, the forecast error decomposes into baseline error, kernel estimation
error amplified by `‖xSpecFutHat‖₂`, and shock injection error amplified by `‖phiStar‖₁`. -/
theorem twoStreamForecast_error_le {Tfut K : ℕ} (n : ℕ)
    (xBaseFutHat xBaseFutStar : EuclideanSpace ℝ (Fin Tfut))
    (fFut : Fin K → Fin Tfut → ℝ) (phiHat phiStar : Fin K → ℕ → ℝ)
    (xSpecFutHat xSpecFutStar : EuclideanSpace ℝ (Fin Tfut))
    (hfFut : ∀ m t, fFut m t ∈ Set.Icc (0 : ℝ) 1) :
    ‖twoStreamForecast n xBaseFutHat fFut phiHat xSpecFutHat -
        twoStreamForecast n xBaseFutStar fFut phiStar xSpecFutStar‖ ≤
      ‖xBaseFutHat - xBaseFutStar‖ +
        (∑ m : Fin K, ∑ k ∈ Finset.range (n + 1), |phiHat m k - phiStar m k|) *
          ‖xSpecFutHat‖ +
        (∑ m : Fin K, ∑ k ∈ Finset.range (n + 1), |phiStar m k|) *
          ‖xSpecFutHat - xSpecFutStar‖ := by
  open scoped Matrix.Norms.L2Operator in
  have hbase := twoStreamForecast_diff_norm_le n xBaseFutHat xBaseFutStar fFut phiHat phiStar
    xSpecFutHat xSpecFutStar
  have hm1 := mul_le_mul_of_nonneg_right
    (l2_opNorm_contextModulatedOp_le_l1 n fFut (fun m k ↦ phiHat m k - phiStar m k) hfFut)
    (norm_nonneg xSpecFutHat)
  have hm2 := mul_le_mul_of_nonneg_right
    (l2_opNorm_contextModulatedOp_le_l1 n fFut phiStar hfFut)
    (norm_nonneg (xSpecFutHat - xSpecFutStar))
  linarith

/-- Forecast error decomposition bound in `ℓ₂` norm using `ℓ₂` kernel norms: when future event
features lie in `[0, 1]`, the kernel error term is controlled by `√(K * (n + 1))` times the
`ℓ₂` kernel estimation error. -/
theorem twoStreamForecast_error_le_l2 {Tfut K : ℕ} (n : ℕ)
    (xBaseFutHat xBaseFutStar : EuclideanSpace ℝ (Fin Tfut))
    (fFut : Fin K → Fin Tfut → ℝ) (phiHat phiStar : Fin K → ℕ → ℝ)
    (xSpecFutHat xSpecFutStar : EuclideanSpace ℝ (Fin Tfut))
    (hfFut : ∀ m t, fFut m t ∈ Set.Icc (0 : ℝ) 1) :
    ‖twoStreamForecast n xBaseFutHat fFut phiHat xSpecFutHat -
        twoStreamForecast n xBaseFutStar fFut phiStar xSpecFutStar‖ ≤
      ‖xBaseFutHat - xBaseFutStar‖ +
        √((K * (n + 1) : ℕ) : ℝ) *
          √(∑ m : Fin K, ∑ k ∈ Finset.range (n + 1), (phiHat m k - phiStar m k) ^ 2) *
          ‖xSpecFutHat‖ +
        √((K * (n + 1) : ℕ) : ℝ) *
          √(∑ m : Fin K, ∑ k ∈ Finset.range (n + 1), phiStar m k ^ 2) *
          ‖xSpecFutHat - xSpecFutStar‖ := by
  open scoped Matrix.Norms.L2Operator in
  have hbase := twoStreamForecast_diff_norm_le n xBaseFutHat xBaseFutStar fFut phiHat phiStar
    xSpecFutHat xSpecFutStar
  have hm1 := mul_le_mul_of_nonneg_right
    (l2_opNorm_contextModulatedOp_le_l2 n fFut (fun m k ↦ phiHat m k - phiStar m k) hfFut)
    (norm_nonneg xSpecFutHat)
  have hm2 := mul_le_mul_of_nonneg_right
    (l2_opNorm_contextModulatedOp_le_l2 n fFut phiStar hfFut)
    (norm_nonneg (xSpecFutHat - xSpecFutStar))
  linarith

end TwoStreamForecast

end Papers.arxiv_2607_25664

end
