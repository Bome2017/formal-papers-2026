/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartosz Bieganowski, Jarosław Mederski,
   "Explicit counterexamples to Frank-Loss optimizer conjectures for critical Dirac and vector
   Sobolev inequalities", arXiv:2610.15787, https://arxiv.org/abs/2610.15787. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Convolution
public import Papers.arxiv_2610_15787.Gauge

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Module.Determinant
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Geometry.Euclidean.Inversion
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.Topology.Algebra.Module.Determinant

/-!
# Smooth Density in $Y_d$

This module formalizes the density of smooth compactly supported vector fields in the
$d$-dimensional vector curl space
`Y_d = {A ∈ L^d(ℝ^d; ℝ^d) : ∇ ∧ A ∈ L^{d/2}(ℝ^d; ℝ^{d(d-1)/2})}` (`2 ≤ d`) from
`arXiv:2610.15787`:

* Cutoff truncation (`exists_compact_hasWeakExtDeriv_eLpNorm_lt`) and bump mollification
  (`mollify_extDerivClassic`) yield density of `C_c^∞(ℝ^d; ℝ^d)` in `Y_d`
  (`exists_contDiff_hasCompactSupport_tendsto_curlSpaceD`).
* Passage to the limit for weak exterior derivatives (`hasWeakExtDeriv_of_tendsto_lpNorm`) and the
  smooth-compact-support characterizations `sharpCurlSD_eq_sInf_contDiff` (`2 ≤ d`) and
  `sharpCurlS3D_eq_sInf_contDiff` (`d = 3`).

## Source correspondence

* `Frank_Loss_conjectures17.tex` (lines 298--300, 952--969):
  `exists_contDiff_hasCompactSupport_tendsto_curlSpaceD`, `sharpCurlSD_eq_sInf_contDiff`, and
  `sharpCurlS3D_eq_sInf_contDiff`.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_15787

open Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ContDiff Convolution Distributions ENNReal Gradient InnerProductSpace Matrix NNReal
  Topology

/-! ### 1. Density of $C_c^\infty(\mathbb{R}^d; \mathbb{R}^d)$ in $Y_d$ -/

section SmoothDensity

private lemma holderTriple_double_half {d : ℕ} (hd : 0 < (d : ℝ)) :
    Real.HolderTriple (d : ℝ) (d : ℝ) ((d : ℝ) / 2) where
  left_pos := hd
  right_pos := hd
  inv_add_inv_eq_inv := by
    have hd0 : (d : ℝ) ≠ 0 := hd.ne'
    field_simp; ring

private lemma gradient_eq_zero_of_notMem_tsupport {d : ℕ}
    {η : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∉ tsupport η) : ∇ η x = 0 := by
  simp [gradient, fderiv_of_notMem_tsupport ℝ hx]

private lemma tendsto_lpNorm_sub_of_tendsto_eLpNorm {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    {p : ℝ} {f : ℕ → EuclideanSpace ℝ (Fin d) → F} {g : EuclideanSpace ℝ (Fin d) → F}
    (h : Tendsto (fun k ↦ eLpNorm (f k - g) (ENNReal.ofReal p) volume) atTop (𝓝 0)) :
    Tendsto (fun k ↦ lpNorm p (g - f k)) atTop (𝓝 0) := by
  have heq : (fun k ↦ lpNorm p (g - f k)) =
      ENNReal.toReal ∘ fun k ↦ eLpNorm (f k - g) (ENNReal.ofReal p) volume := by
    ext k
    rw [Function.comp_apply, lpNorm_def,
      show g - f k = -(f k - g) from (neg_sub _ _).symm, eLpNorm_neg]
  rw [heq]
  simpa only [ENNReal.toReal_zero] using
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h

private lemma tendsto_lpNorm_smul_sub_zero {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {p : ℝ} {χ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (_hχ_diff : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (χ k))
    (hχ_Icc : ∀ k x, χ k x ∈ Icc (0 : ℝ) 1)
    (hχ_one : ∀ x, ∀ᶠ k in atTop, χ k x = 1)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : MemLp f (ENNReal.ofReal p) volume)
    (hmem : ∀ k, MemLp (fun x ↦ χ k x • f x) (ENNReal.ofReal p) volume) :
    Tendsto (fun k ↦ lpNorm p (f - fun x ↦ χ k x • f x)) atTop (𝓝 0) := by
  refine tendsto_lpNorm_sub_of_tendsto_eLpNorm ?_
  refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto ENNReal.ofReal_ne_top
    (Eventually.of_forall fun k ↦ (hmem k).aestronglyMeasurable) hf (C := 1)
    (Eventually.of_forall fun k ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
  · change ‖χ k x • f x - f x‖ₑ ≤ ((1 : ℝ≥0) : ℝ≥0∞) * ‖f x‖ₑ
    rw [show χ k x • f x - f x = (χ k x - 1) • f x by rw [sub_smul, one_smul],
      eNorm_smul, Real.eNorm_eq_ofReal_abs, ENNReal.coe_one, one_mul]
    have hle1 : |χ k x - 1| ≤ 1 :=
      abs_le.2 ⟨by linarith [(hχ_Icc k x).1], by linarith [(hχ_Icc k x).2]⟩
    exact mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.2 hle1)
  · exact tendsto_const_nhds.congr' ((hχ_one x).mono fun k hk ↦ by simp [hk])

private lemma tendsto_of_norm_sub_le_mul {α : Type*} [NormedAddCommGroup α]
    {x : ℕ → α} {y : α} {C : ℝ} {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (hle : ∀ n, ‖x n - y‖ ≤ C * r n) :
    Tendsto x atTop (𝓝 y) := by
  have hC : Tendsto (fun n ↦ C * r n) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hr
  exact tendsto_iff_norm_sub_tendsto_zero.2
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hC
      (fun _ ↦ norm_nonneg _) hle)

private lemma integrable_of_memLp_restrict_compact {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) {p : ℝ} (hp : 1 ≤ p)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : MemLp f (ENNReal.ofReal p) volume) :
    IntegrableOn f K volume ∧
      ∫ x in K, ‖f x‖ ≤ (volume.real K) ^ (1 - 1 / p) * lpNorm p f := by
  let E := EuclideanSpace ℝ (Fin d)
  have hp_pos : 0 < p := by linarith
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  let μK : Measure E := volume.restrict K
  have : IsFiniteMeasure μK := ⟨by simp [μK, hK.measure_lt_top]⟩
  have hfK : MemLp f (ENNReal.ofReal p) μK := hf.restrict K
  have hcmp : eLpNorm f 1 μK ≤
      eLpNorm f (ENNReal.ofReal p) μK * (μK Set.univ) ^ (1 / (1 : ℝ≥0∞).toReal -
        1 / (ENNReal.ofReal p).toReal) :=
    eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos hp1 (by norm_num)
  have hfin_K : μK Set.univ ≠ ⊤ := (measure_lt_top μK Set.univ).ne
  have hpow_nn : 0 ≤ 1 - 1 / p :=
    sub_nonneg.2 (div_le_one_of_le₀ hp (by positivity))
  have hint : IntegrableOn f K volume := hfK.integrable hp1
  refine ⟨hint, ?_⟩
  have hl1 : ∫ x in K, ‖f x‖ = (eLpNorm f 1 μK).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm hfK.aestronglyMeasurable, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun x ↦ norm_nonneg _) hint.norm.aestronglyMeasurable]
    congr 1
    exact (lintegral_congr_ae (ae_of_all _ fun x ↦ by simp [eNorm_eq_nnNorm])).symm
  have hmono_real : (eLpNorm f 1 μK).toReal ≤
      (eLpNorm f (ENNReal.ofReal p) volume * (μK Set.univ) ^ (1 - 1 / p)).toReal := by
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hpow_nn hfin_K)) (hcmp.trans ?_)
    rw [ENNReal.toReal_one, div_one, ENNReal.toReal_ofReal hp_pos.le]
    exact mul_le_mul_of_nonneg_right (eLpNorm_mono_measure f Measure.restrict_le_self) zero_le
  have hvol_K : (μK Set.univ).toReal = volume.real K := by simp [μK, measureReal_def]
  rw [← hl1, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← lpNorm_def, hvol_K,
    mul_comm] at hmono_real
  exact hmono_real

/-- Truncation by large smooth cutoffs approximates any `(A, B)` with `HasWeakExtDeriv A B`,
`A ∈ L^d`, `B ∈ L^{d/2}` (`2 ≤ d`) arbitrarily closely in `L^d × L^{d/2}` by compactly
supported pairs with weak exterior derivative. -/
theorem exists_compact_hasWeakExtDeriv_eLpNorm_lt {d : ℕ} (hd : 2 ≤ d)
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (AntisymPair d)}
    (hB : HasWeakExtDeriv A B)
    (hA : MemLp A (ENNReal.ofReal d) volume)
    (hBm : MemLp B (ENNReal.ofReal ((d : ℝ) / 2)) volume)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (A' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (B' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (AntisymPair d)),
      HasWeakExtDeriv A' B' ∧ HasCompactSupport A' ∧ HasCompactSupport B' ∧
        MemLp A' (ENNReal.ofReal d) volume ∧
        MemLp B' (ENNReal.ofReal ((d : ℝ) / 2)) volume ∧
        lpNorm d (A - A') < ε ∧ lpNorm ((d : ℝ) / 2) (B - B') < ε := by
  let E := EuclideanSpace ℝ (Fin d)
  have hd_pos : (0 : ℝ) < d := by positivity
  have hd2_pos : (0 : ℝ) < (d : ℝ) / 2 := by positivity
  obtain ⟨c, hc_nn, hcut⟩ := TauCeti.exists_forall_contDiff_cutoff_closedBall (E := E)
  have hχ_ex (k : ℕ) : ∃ ψ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ range ψ ⊆ Icc 0 1 ∧
      EqOn ψ 1 (closedBall 0 (k + 1 : ℝ)) ∧ tsupport ψ ⊆ closedBall 0 (2 * (k + 1 : ℝ)) ∧
      (∀ x, ‖∇ ψ x‖ ≤ c / (k + 1 : ℝ)) := by
    obtain ⟨ψ, h1, h2, h3, h4, h5, _⟩ :=
      hcut (0 : E) (r := (k + 1 : ℝ)) (R := 2 * (k + 1 : ℝ)) (by positivity) (by linarith)
    exact ⟨ψ, h1, h2, h3, h4, fun x ↦ by simpa [two_mul] using h5 x⟩
  choose χ hχ_diff hχ_range hχ_one hχ_tsupp hχ_grad using hχ_ex
  let A_k : ℕ → E → E := fun k x ↦ χ k x • A x
  let B_k : ℕ → E → EuclideanSpace ℝ (AntisymPair d) :=
    fun k x ↦ χ k x • B x + wedgeVec (∇ (χ k) x) (A x)
  have hχ_one_pt (x : E) : ∀ᶠ k in atTop, χ k x = 1 := by
    obtain ⟨K, hK⟩ := exists_nat_gt ‖x‖
    refine eventually_atTop.2 ⟨K, fun k hk ↦ hχ_one k ?_⟩
    rw [mem_closedBall, dist_zero_right]
    have hle : (K : ℝ) ≤ k + 1 := by exact_mod_cast hk.trans (Nat.le_succ k)
    linarith
  have hχ_Icc (k : ℕ) (x : E) : χ k x ∈ Icc (0 : ℝ) 1 := hχ_range k ⟨x, rfl⟩
  have hsmul_mem {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ}
      {f : E → F} (hf : MemLp f (ENNReal.ofReal p) volume) (k : ℕ) :
      MemLp (fun x ↦ χ k x • f x) (ENNReal.ofReal p) volume :=
    hf.mono ((hχ_diff k).continuous.aestronglyMeasurable.smul hf.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ_Icc k x).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hχ_Icc k x).2)
  have hAk_mem (k : ℕ) : MemLp (A_k k) (ENNReal.ofReal d) volume := hsmul_mem hA k
  have hB_scale_mem (k : ℕ) :
      MemLp (fun x ↦ χ k x • B x) (ENNReal.ofReal ((d : ℝ) / 2)) volume := hsmul_mem hBm k
  have hAk_tendsto : Tendsto (fun k ↦ lpNorm d (A - A_k k)) atTop (𝓝 0) :=
    tendsto_lpNorm_smul_sub_zero hχ_diff hχ_Icc hχ_one_pt hA hAk_mem
  have hB1_tendsto :
      Tendsto (fun k ↦ lpNorm ((d : ℝ) / 2) (B - fun x ↦ χ k x • B x)) atTop (𝓝 0) :=
    tendsto_lpNorm_smul_sub_zero hχ_diff hχ_Icc hχ_one_pt hBm hB_scale_mem
  have hgrad_zero_ball (k : ℕ) {x : E} (hx : x ∈ ball (0 : E) (k + 1 : ℝ)) :
      ∇ (χ k) x = 0 := by
    have hev : χ k =ᶠ[𝓝 x] (1 : E → ℝ) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy ↦
        hχ_one k (ball_subset_closedBall hy)
    simp [gradient, hev.fderiv_eq]
  have hgrad_cont (k : ℕ) : Continuous (∇ (χ k)) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp ((hχ_diff k).continuous_fderiv (by simp))
  have hgrad_eLp (k : ℕ) : eLpNorm (∇ (χ k)) (ENNReal.ofReal d) volume ≤
      ENNReal.ofReal (2 * c) * (volume (ball (0 : E) 1)) ^ (1 / (d : ℝ)) := by
    let ind : E → ℝ :=
      (closedBall (0 : E) (2 * (k + 1 : ℝ))).indicator (fun _ ↦ c / (k + 1 : ℝ))
    have hmono : eLpNorm (∇ (χ k)) (ENNReal.ofReal d) volume ≤
        eLpNorm ind (ENNReal.ofReal d) volume := by
      refine eLpNorm_mono_eNorm (hgrad_cont k).aestronglyMeasurable fun x ↦ ?_
      by_cases hx : x ∈ closedBall (0 : E) (2 * (k + 1 : ℝ))
      · dsimp only [ind]
        rw [indicator_of_mem hx, ← eNorm_norm (∇ (χ k) x), Real.eNorm_eq_ofReal_abs,
          Real.eNorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg _),
          abs_of_nonneg (div_nonneg hc_nn (by positivity))]
        exact ENNReal.ofReal_le_ofReal (hχ_grad k x)
      · rw [gradient_eq_zero_of_notMem_tsupport (fun h ↦ hx (hχ_tsupp k h)), eNorm_zero]
        exact zero_le
    have hp0 : ENNReal.ofReal d ≠ 0 := ENNReal.ofReal_ne_zero_iff.2 hd_pos
    have hind_eq := eLpNorm_indicator_const (s := closedBall (0 : E) (2 * (k + 1 : ℝ)))
      (c := c / (k + 1 : ℝ)) (p := ENNReal.ofReal d)
      (μ := volume) measurableSet_closedBall.nullMeasurableSet hp0 ENNReal.ofReal_ne_top
    have hfd : finrank ℝ E = d := by dsimp [E]; simp
    have hvol : volume (closedBall (0 : E) (2 * (k + 1 : ℝ))) =
        ENNReal.ofReal ((2 * (k + 1 : ℝ)) ^ d) * volume (ball (0 : E) 1) := by
      simpa [hfd] using
        Measure.addHaar_closedBall (μ := volume) (0 : E) (r := 2 * (k + 1 : ℝ)) (by positivity)
    have hpow : ENNReal.ofReal ((2 * (k + 1 : ℝ)) ^ d) ^ (1 / (d : ℝ)) =
        ENNReal.ofReal (2 * (k + 1 : ℝ)) := by
      rw [← Real.rpow_natCast, ← ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.rpow_mul]
      simp [hd_pos.ne']
    have hconst_eq : ‖c / (k + 1 : ℝ)‖ₑ * ENNReal.ofReal (2 * (k + 1 : ℝ)) =
        ENNReal.ofReal (2 * c) := by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (div_nonneg hc_nn (by positivity)),
        ← ENNReal.ofReal_mul (div_nonneg hc_nn (by positivity))]
      congr 1; field_simp
    refine hmono.trans_eq ?_
    rw [hind_eq, hvol, ENNReal.toReal_ofReal hd_pos.le,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity), hpow, ← mul_assoc, hconst_eq]
  have hgrad_lp_bound (k : ℕ) :
      lpNorm d (∇ (χ k)) ≤ 2 * c * (volume.real (ball (0 : E) 1)) ^ (1 / (d : ℝ)) := by
    have hfin : (ENNReal.ofReal (2 * c) * (volume (ball (0 : E) 1)) ^ (1 / (d : ℝ))) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ball_lt_top).ne)
    rw [lpNorm_def]
    refine (ENNReal.toReal_mono hfin (hgrad_eLp k)).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← ENNReal.toReal_rpow,
      measureReal_def]
  let tail : ℕ → E → E := fun k ↦ (ball (0 : E) (k + 1 : ℝ))ᶜ.indicator A
  have htail_mem (k : ℕ) : MemLp (tail k) (ENNReal.ofReal d) volume :=
    hA.indicator measurableSet_ball.compl.nullMeasurableSet
  have htail_tendsto : Tendsto (fun k ↦ lpNorm d (tail k)) atTop (𝓝 0) := by
    have heLp : Tendsto (fun k ↦ eLpNorm (tail k - 0) (ENNReal.ofReal d) volume) atTop (𝓝 0) := by
      refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto ENNReal.ofReal_ne_top
        (Eventually.of_forall fun k ↦ (htail_mem k).aestronglyMeasurable) hA (C := 1)
        (Eventually.of_forall fun k ↦ ae_of_all _ fun x ↦ by
          simpa using eNorm_indicator_le_eNorm_self _ _)
        (ae_of_all _ fun x ↦ ?_)
      have h0 : ∀ᶠ k in atTop, tail k x = 0 := by
        obtain ⟨K, hK⟩ := exists_nat_gt ‖x‖
        refine eventually_atTop.2 ⟨K, fun k hk ↦ indicator_of_notMem ?_ _⟩
        rw [notMem_compl_iff, mem_ball, dist_zero_right]
        have hle : (K : ℝ) ≤ k + 1 := by exact_mod_cast hk.trans (Nat.le_succ k)
        linarith
      exact tendsto_const_nhds.congr' (h0.mono fun k hk ↦ by simp [hk])
    simpa only [zero_sub, lpNorm_neg] using tendsto_lpNorm_sub_of_tendsto_eLpNorm heLp
  have hw_meas (k : ℕ) : AEStronglyMeasurable (fun x ↦ wedgeVec (∇ (χ k) x) (A x)) volume := by
    have heq : (fun x ↦ wedgeVec (∇ (χ k) x) (A x)) = fun x ↦ ∑ p : AntisymPair d,
        (∇ (χ k) x p.1.1 * A x p.1.2 - ∇ (χ k) x p.1.2 * A x p.1.1) •
          EuclideanSpace.single p (1 : ℝ) := by
      ext1 x; ext p; simp [Pi.single_apply]
    rw [heq]
    refine Finset.aestronglyMeasurable_fun_sum _ fun p _ ↦ ?_
    have hg_i (i : Fin d) :=
      ((PiLp.continuous_apply 2 _ i).comp (hgrad_cont k)).aestronglyMeasurable (μ := volume)
    have hA_i (i : Fin d) := (PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable
      hA.aestronglyMeasurable
    exact (((hg_i p.1.1).mul (hA_i p.1.2)).sub
      ((hg_i p.1.2).mul (hA_i p.1.1))).smul continuous_const.aestronglyMeasurable
  have hwedge_le (k : ℕ) :
      eLpNorm (fun x ↦ wedgeVec (∇ (χ k) x) (A x)) (ENNReal.ofReal ((d : ℝ) / 2)) volume ≤
        eLpNorm (∇ (χ k)) (ENNReal.ofReal d) volume *
          eLpNorm (tail k) (ENNReal.ofReal d) volume := by
    have hmono : eLpNorm (fun x ↦ wedgeVec (∇ (χ k) x) (A x))
          (ENNReal.ofReal ((d : ℝ) / 2)) volume ≤
        eLpNorm (fun x ↦ ‖∇ (χ k) x‖ • tail k x) (ENNReal.ofReal ((d : ℝ) / 2)) volume := by
      refine eLpNorm_mono_eNorm (hw_meas k) fun x ↦ ?_
      by_cases hx : x ∈ ball (0 : E) (k + 1 : ℝ)
      · have hw0 : wedgeVec (∇ (χ k) x) (A x) = 0 := by ext p; simp [hgrad_zero_ball k hx]
        rw [hw0, eNorm_zero]; exact zero_le
      · dsimp only [tail]
        rw [indicator_of_mem (mem_compl hx) A]
        simp only [eNorm_eq_nnNorm, ENNReal.coe_le_coe]
        exact_mod_cast (norm_wedgeVec_le (∇ (χ k) x) (A x)).trans_eq (by simp [norm_smul])
    have : ENNReal.HolderTriple (ENNReal.ofReal d) (ENNReal.ofReal d)
        (ENNReal.ofReal ((d : ℝ) / 2)) := (holderTriple_double_half hd_pos).ennrealOfReal
    have hholder : eLpNorm (fun x ↦ ‖∇ (χ k) x‖ • tail k x)
        (ENNReal.ofReal ((d : ℝ) / 2)) volume ≤
        eLpNorm (fun x ↦ ‖∇ (χ k) x‖) (ENNReal.ofReal d) volume *
          eLpNorm (tail k) (ENNReal.ofReal d) volume :=
      eLpNorm_smul_le_mul_eLpNorm_of_pos (φ := fun x ↦ ‖∇ (χ k) x‖) (f := tail k)
        (ENNReal.ofReal_pos.2 hd2_pos)
    have heq_n : eLpNorm (fun x ↦ ‖∇ (χ k) x‖) (ENNReal.ofReal d) volume =
        eLpNorm (∇ (χ k)) (ENNReal.ofReal d) volume :=
      eLpNorm_congr_norm_ae (hgrad_cont k).norm.aestronglyMeasurable
        (hgrad_cont k).aestronglyMeasurable (ae_of_all _ fun x ↦ by simp)
    exact hmono.trans (heq_n ▸ hholder)
  have hwedge_mem (k : ℕ) :
      MemLp (fun x ↦ wedgeVec (∇ (χ k) x) (A x)) (ENNReal.ofReal ((d : ℝ) / 2)) volume :=
    lt_of_le_of_lt (hwedge_le k) (ENNReal.mul_lt_top
      (lt_of_le_of_lt (hgrad_eLp k) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) (measure_ball_lt_top).ne)))
      (htail_mem k).eLpNorm_lt_top)
  have hwedge_tendsto :
      Tendsto (fun k ↦ lpNorm ((d : ℝ) / 2) (fun x ↦ wedgeVec (∇ (χ k) x) (A x))) atTop (𝓝 0) := by
    let M : ℝ := 2 * c * (volume.real (ball (0 : E) 1)) ^ (1 / (d : ℝ))
    refine tendsto_of_norm_sub_le_mul (C := M) htail_tendsto fun k ↦ ?_
    rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg (lpNorm_nonneg _ _), lpNorm_def]
    have hfin_g : eLpNorm (∇ (χ k)) (ENNReal.ofReal d) volume ≠ ⊤ :=
      (lt_of_le_of_lt (hgrad_eLp k) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) (measure_ball_lt_top).ne))).ne
    have hfin := ENNReal.mul_ne_top hfin_g (htail_mem k).eLpNorm_ne_top
    calc
      (eLpNorm (fun x ↦ wedgeVec (∇ (χ k) x) (A x))
          (ENNReal.ofReal ((d : ℝ) / 2)) volume).toReal
        ≤ (eLpNorm (∇ (χ k)) (ENNReal.ofReal d) volume *
            eLpNorm (tail k) (ENNReal.ofReal d) volume).toReal :=
          ENNReal.toReal_mono hfin (hwedge_le k)
      _ = lpNorm d (∇ (χ k)) * lpNorm d (tail k) := by
          rw [ENNReal.toReal_mul, lpNorm_def, lpNorm_def]
      _ ≤ M * lpNorm d (tail k) := mul_le_mul_of_nonneg_right (hgrad_lp_bound k) (lpNorm_nonneg _ _)
  have hd2_ge1 : (1 : ℝ) ≤ (d : ℝ) / 2 := by
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hB_tendsto : Tendsto (fun k ↦ lpNorm ((d : ℝ) / 2) (B - B_k k)) atTop (𝓝 0) := by
    have hsum : Tendsto (fun k ↦ lpNorm ((d : ℝ) / 2) (B - fun x ↦ χ k x • B x) +
        lpNorm ((d : ℝ) / 2) (fun x ↦ wedgeVec (∇ (χ k) x) (A x))) atTop (𝓝 (0 + 0)) :=
      hB1_tendsto.add hwedge_tendsto
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun k ↦ lpNorm_nonneg _ _) fun k ↦ ?_
    rw [show B - B_k k = (B - fun x ↦ χ k x • B x) + (-fun x ↦ wedgeVec (∇ (χ k) x) (A x)) by
      ext1 x; dsimp [B_k]; abel]
    simpa [lpNorm_neg] using lpNorm_add_le hd2_ge1 (hBm.sub (hB_scale_mem k)) (hwedge_mem k).neg
  obtain ⟨kA, hkA⟩ := eventually_atTop.1 (hAk_tendsto (Iio_mem_nhds hε))
  obtain ⟨kB, hkB⟩ := eventually_atTop.1 (hB_tendsto (Iio_mem_nhds hε))
  let k := max kA kB
  refine ⟨A_k k, B_k k, hasWeakExtDeriv_smul_of_contDiff (hχ_diff k) hB, ?_, ?_,
    hAk_mem k, (hB_scale_mem k).add (hwedge_mem k), hkA k (le_max_left _ _),
    hkB k (le_max_right _ _)⟩
  · refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * (k + 1 : ℝ)))
      fun x hx ↦ hχ_tsupp k (subset_tsupport _ fun h0 ↦ hx (by simp [A_k, h0]))
  · refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * (k + 1 : ℝ)))
      fun x hx ↦ ?_
    by_contra hnt
    have h1 : x ∉ tsupport (χ k) := fun h ↦ hnt (hχ_tsupp k h)
    have hB0 : B_k k x = 0 := by
      dsimp only [B_k]
      rw [image_eq_zero_of_notMem_tsupport h1, gradient_eq_zero_of_notMem_tsupport h1, zero_smul,
        zero_add]
      ext p; simp
    exact hx hB0

/-- Mollification commutes with the distributional exterior derivative: for compactly supported
`A, B` with `HasWeakExtDeriv A B`, `ρ.normed volume ⋆ A` is `C^∞_c` and its classical exterior
derivative equals `ρ.normed volume ⋆ B` everywhere. -/
theorem mollify_extDerivClassic {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (AntisymPair d)}
    (hB : HasWeakExtDeriv A B) (hAc : HasCompactSupport A)
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) :
    ContDiff ℝ (⊤ : ℕ∞) (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] A) ∧
      HasCompactSupport (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] A) ∧
      extDerivClassic (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] A) =
        (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] B) := by
  let E := EuclideanSpace ℝ (Fin d)
  let f : E → ℝ := ρ.normed volume
  have hf_diff : ContDiff ℝ (⊤ : ℕ∞) f := ρ.contDiff_normed
  have hf_cpt : HasCompactSupport f := ρ.hasCompactSupport_normed
  rcases hasWeakExtDeriv_iff.1 hB with ⟨hA_loc, hB_loc, hpair⟩
  refine ⟨hf_cpt.contDiff_convolution_left _ hf_diff hA_loc, ?_, ?_⟩
  · exact HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (0 : E) ρ.rOut).add hAc.isCompact)
      ((subset_tsupport _).trans ρ.tsupport_normed_convolution_subset)
  · ext x₀ p
    have hfd := hf_cpt.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (hf_diff.of_le (by simp)) hA_loc x₀
    have hint_A : Integrable (fun t ↦
        ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).precompL E)
          (fderiv ℝ f (x₀ - t)) (A t)) volume :=
      convolutionExistsAt_iff_integrable_swap.1 <| (hf_cpt.fderiv ℝ).convolutionExists_left
        ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).precompL E)
        (hf_diff.continuous_fderiv (by simp)) hA_loc x₀
    have hint_B : Integrable (fun t ↦ f (x₀ - t) • B t) volume :=
      (convolutionExistsAt_iff_integrable_swap.1 <| hf_cpt.convolutionExists_left
        (ContinuousLinearMap.lsmul ℝ ℝ :
          ℝ →L[ℝ] EuclideanSpace ℝ (AntisymPair d) →L[ℝ] EuclideanSpace ℝ (AntisymPair d))
        hf_diff.continuous hB_loc x₀).congr (ae_of_all _ fun _ ↦ rfl)
    have hint_Ai (i : Fin d) : Integrable (fun t ↦
        fderiv ℝ f (x₀ - t) (EuclideanSpace.single i 1) • A t) volume := by
      refine (ContinuousLinearMap.apply ℝ E (EuclideanSpace.single i 1) |>.integrable_comp
        hint_A).congr (ae_of_all _ fun t ↦ ?_)
      change (((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).precompL E)
        (fderiv ℝ f (x₀ - t)) (A t)) (EuclideanSpace.single i 1) = _
      rw [ContinuousLinearMap.precompL_apply]; rfl
    have hint_Aij (i j : Fin d) : Integrable (fun t ↦
        fderiv ℝ f (x₀ - t) (EuclideanSpace.single i 1) * A t j) volume :=
      ((EuclideanSpace.proj j : E →L[ℝ] ℝ).integrable_comp (hint_Ai i)).congr
        (ae_of_all _ fun t ↦ by simp [PiLp.proj_apply, smul_eq_mul])
    have hfd_comp (i j : Fin d) :
        fderiv ℝ (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] A) x₀ (EuclideanSpace.single i 1) j =
          ∫ t, fderiv ℝ f (x₀ - t) (EuclideanSpace.single i 1) * A t j := by
      rw [hfd.fderiv, convolution_eq_swap,
        ContinuousLinearMap.integral_apply hint_A (EuclideanSpace.single i 1)]
      have heq : (∫ t, (((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).precompL E)
          (fderiv ℝ f (x₀ - t)) (A t)) (EuclideanSpace.single i 1)) =
          ∫ t, fderiv ℝ f (x₀ - t) (EuclideanSpace.single i 1) • A t := by
        refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
        change (((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).precompL E)
          (fderiv ℝ f (x₀ - t)) (A t)) (EuclideanSpace.single i 1) = _
        rw [ContinuousLinearMap.precompL_apply]; rfl
      have h1 : (∫ t, (((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).precompL E)
          (fderiv ℝ f (x₀ - t)) (A t)) (EuclideanSpace.single i 1)) j =
          (∫ t, fderiv ℝ f (x₀ - t) (EuclideanSpace.single i 1) • A t) j :=
        congrArg (fun v : E ↦ v j) heq
      rw [h1]
      change (EuclideanSpace.proj j : E →L[ℝ] ℝ)
        (∫ t, fderiv ℝ f (x₀ - t) (EuclideanSpace.single i 1) • A t) = _
      rw [← (EuclideanSpace.proj j : E →L[ℝ] ℝ).integral_comp_comm (hint_Ai i)]
      exact integral_congr_ae (ae_of_all _ fun t ↦ by
        simp [PiLp.proj_apply, smul_eq_mul])
    let ψ : 𝓓((⊤ : Opens E), ℝ) :=
      ⟨fun y ↦ f (x₀ - y), hf_diff.comp (contDiff_const.sub contDiff_id),
        hf_cpt.comp_homeomorph (Homeomorph.subLeft x₀), fun _ _ ↦ trivial⟩
    have hψ_line (i : Fin d) (t : E) :
        lineDeriv ℝ (ψ : E → ℝ) t (EuclideanSpace.single i 1) =
          -fderiv ℝ f (x₀ - t) (EuclideanSpace.single i 1) := by
      have hdf := (hf_diff.differentiable (by simp) (x₀ - t)).hasFDerivAt
      have hsub : HasFDerivAt (fun y ↦ x₀ - y) (-ContinuousLinearMap.id ℝ E) t :=
        (hasFDerivAt_id t).const_sub x₀
      rw [show (ψ : E → ℝ) = f ∘ (fun y ↦ x₀ - y) from rfl,
        (hdf.comp t hsub).hasLineDerivAt (EuclideanSpace.single i 1) |>.lineDeriv]; simp
    have hLHS : extDerivClassic (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] A) x₀ p =
        -∫ t, (A t p.1.2 * lineDeriv ℝ (ψ : E → ℝ) t (EuclideanSpace.single p.1.1 1) -
          A t p.1.1 * lineDeriv ℝ (ψ : E → ℝ) t (EuclideanSpace.single p.1.2 1)) := by
      rw [extDerivClassic_apply, hfd_comp p.1.1 p.1.2, hfd_comp p.1.2 p.1.1,
        ← integral_sub (hint_Aij p.1.1 p.1.2) (hint_Aij p.1.2 p.1.1), ← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      simp only [hψ_line]; ring
    have hRHS : (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] B) x₀ p =
        ∫ t, (ψ : E → ℝ) t * B t p := by
      rw [convolution_eq_swap]
      change (EuclideanSpace.proj p (∫ t, f (x₀ - t) • B t)) = _
      rw [← (EuclideanSpace.proj p :
          EuclideanSpace ℝ (AntisymPair d) →L[ℝ] ℝ).integral_comp_comm hint_B]
      exact integral_congr_ae (ae_of_all _ fun t ↦ rfl)
    rw [hLHS, hpair p ψ, neg_neg, hRHS]

/-- Density of `C_c^∞(ℝ^d; ℝ^d)` in `Y_d` (`2 ≤ d`): every `(A, B)` with `HasWeakExtDeriv A B`,
`A ∈ L^d`, `B ∈ L^{d/2}` can be approximated arbitrarily closely in `L^d × L^{d/2}` by smooth
compactly supported fields and their classical exterior derivatives. -/
theorem exists_contDiff_hasCompactSupport_tendsto_curlSpaceD {d : ℕ} (hd : 2 ≤ d)
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (AntisymPair d)}
    (hB : HasWeakExtDeriv A B)
    (hA : MemLp A (ENNReal.ofReal d) volume)
    (hBm : MemLp B (ENNReal.ofReal ((d : ℝ) / 2)) volume)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A_s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      ContDiff ℝ (⊤ : ℕ∞) A_s ∧ HasCompactSupport A_s ∧
        lpNorm d (A - A_s) < ε ∧ lpNorm ((d : ℝ) / 2) (B - extDerivClassic A_s) < ε := by
  let E := EuclideanSpace ℝ (Fin d)
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hd2_ge1 : (1 : ℝ) ≤ (d : ℝ) / 2 := by
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have : Fact (1 ≤ ENNReal.ofReal (d : ℝ)) := ⟨by simpa using ENNReal.ofReal_le_ofReal hd_ge1⟩
  have : Fact (1 ≤ ENNReal.ofReal ((d : ℝ) / 2)) :=
    ⟨by simpa using ENNReal.ofReal_le_ofReal hd2_ge1⟩
  obtain ⟨A', B', hB', hA'_cpt, _, hA'_mem, hB'_mem, hA_err, hB_err⟩ :=
    exists_compact_hasWeakExtDeriv_eLpNorm_lt hd hB hA hBm (by positivity : 0 < ε / 2)
  let phi : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking (one_pos : (0 : ℝ) < 1)
  have hphi : Tendsto (fun n ↦ (phi n).rOut) atTop (𝓝 0) :=
    ContDiffBump.tendsto_rOut_shrinking one_pos
  have htA : Tendsto (fun n ↦ lpNorm d (A' -
      ((phi n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] A'))) atTop (𝓝 0) :=
    tendsto_lpNorm_sub_of_tendsto_eLpNorm
      (TauCeti.tendsto_eLpNorm_normed_convolution_sub ENNReal.ofReal_ne_top hphi
        (mu := volume) hA'_mem)
  have htB : Tendsto (fun n ↦ lpNorm ((d : ℝ) / 2) (B' -
      ((phi n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] B'))) atTop (𝓝 0) :=
    tendsto_lpNorm_sub_of_tendsto_eLpNorm
      (TauCeti.tendsto_eLpNorm_normed_convolution_sub ENNReal.ofReal_ne_top hphi
        (mu := volume) hB'_mem)
  obtain ⟨nA, hnA⟩ := eventually_atTop.1 (htA (Iio_mem_nhds (by positivity : 0 < ε / 2)))
  obtain ⟨nB, hnB⟩ := eventually_atTop.1 (htB (Iio_mem_nhds (by positivity : 0 < ε / 2)))
  let n := max nA nB
  let A_s := (phi n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] A'
  obtain ⟨hAs_diff, hAs_cpt, hAs_ext⟩ := mollify_extDerivClassic hB' hA'_cpt (phi n)
  have hAs_mem : MemLp A_s (ENNReal.ofReal d) volume :=
    hAs_diff.continuous.memLp_of_hasCompactSupport hAs_cpt (μ := volume)
  have hBs_mem : MemLp (extDerivClassic A_s) (ENNReal.ofReal ((d : ℝ) / 2)) volume :=
    (contDiff_extDerivClassic hAs_diff).continuous.memLp_of_hasCompactSupport
      (hasCompactSupport_extDerivClassic hAs_cpt) (μ := volume)
  have hA_tri : lpNorm d (A - A_s) ≤ lpNorm d (A - A') + lpNorm d (A' - A_s) := by
    rw [show A - A_s = (A - A') + (A' - A_s) from (sub_add_sub_cancel A A' A_s).symm]
    exact lpNorm_add_le hd_ge1 (hA.sub hA'_mem) (hA'_mem.sub hAs_mem)
  have hB_tri : lpNorm ((d : ℝ) / 2) (B - extDerivClassic A_s) ≤
      lpNorm ((d : ℝ) / 2) (B - B') + lpNorm ((d : ℝ) / 2) (B' - extDerivClassic A_s) := by
    rw [show B - extDerivClassic A_s = (B - B') + (B' - extDerivClassic A_s) from
      (sub_add_sub_cancel B B' (extDerivClassic A_s)).symm]
    exact lpNorm_add_le hd2_ge1 (hBm.sub hB'_mem) (hB'_mem.sub hBs_mem)
  refine ⟨A_s, hAs_diff, hAs_cpt,
    hA_tri.trans_lt (by linarith [mem_Iio.mp (hnA n (le_max_left _ _))]),
    hB_tri.trans_lt (by rw [hAs_ext]; linarith [mem_Iio.mp (hnB n (le_max_right _ _))])⟩

/-- Weak exterior derivatives pass to limits in `L^d × L^{d/2}` (`2 ≤ d`). -/
theorem hasWeakExtDeriv_of_tendsto_lpNorm {d : ℕ} (hd : 2 ≤ d)
    {A_n : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B_n : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (AntisymPair d)}
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (AntisymPair d)}
    (hBn : ∀ n, HasWeakExtDeriv (A_n n) (B_n n))
    (hA : MemLp A (ENNReal.ofReal d) volume)
    (hBm : MemLp B (ENNReal.ofReal ((d : ℝ) / 2)) volume)
    (hAn_mem : ∀ n, MemLp (A_n n) (ENNReal.ofReal d) volume)
    (hBn_mem : ∀ n, MemLp (B_n n) (ENNReal.ofReal ((d : ℝ) / 2)) volume)
    (htA : Tendsto (fun n ↦ lpNorm d (A_n n - A)) atTop (𝓝 0))
    (htB : Tendsto (fun n ↦ lpNorm ((d : ℝ) / 2) (B_n n - B)) atTop (𝓝 0)) :
    HasWeakExtDeriv A B := by
  let E := EuclideanSpace ℝ (Fin d)
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hd2_ge1 : (1 : ℝ) ≤ (d : ℝ) / 2 := by
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hd1' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal d := by simpa using ENNReal.ofReal_le_ofReal hd_ge1
  have hd2' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((d : ℝ) / 2) := by
    simpa using ENNReal.ofReal_le_ofReal hd2_ge1
  refine hasWeakExtDeriv_iff.2 ⟨hA.locallyIntegrable hd1', hBm.locallyIntegrable hd2',
    fun p φ ↦ ?_⟩
  let K : Set E := tsupport (φ : E → ℝ)
  have hK : IsCompact K := φ.hasCompactSupport.isCompact
  obtain ⟨Mφ, hMφ_nn, hMφ_val, hMφ_g⟩ :=
    ContDiff.exists_abs_le_and_norm_gradient_le (φ.contDiff.of_le (by simp)) φ.hasCompactSupport
  have hMφ_ld (i : Fin d) (x : E) :
      |lineDeriv ℝ (φ : E → ℝ) x (EuclideanSpace.single i 1)| ≤ Mφ := by
    have hfd := (φ.contDiff.differentiable (by simp) x).hasFDerivAt
    have hgrad_i : lineDeriv ℝ (φ : E → ℝ) x (EuclideanSpace.single i 1) =
        ∇ (φ : E → ℝ) x i := by
      rw [(hfd.hasLineDerivAt _).lineDeriv,
        (φ.contDiff.differentiable (by simp) x).hasGradientAt.hasFDerivAt.fderiv,
        InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_right]
      simp
    rw [hgrad_i]
    exact (PiLp.norm_apply_le (∇ (φ : E → ℝ) x) i).trans (hMφ_g x)
  let LA (f : E → E) (x : E) : ℝ :=
    f x p.1.2 * lineDeriv ℝ (φ : E → ℝ) x (EuclideanSpace.single p.1.1 1) -
      f x p.1.1 * lineDeriv ℝ (φ : E → ℝ) x (EuclideanSpace.single p.1.2 1)
  have hL_int (f : E → E) (hf : LocallyIntegrable f volume) : Integrable (LA f) volume := by
    have hc (i j : Fin d) : Integrable (fun x ↦
        f x j * lineDeriv ℝ (φ : E → ℝ) x (EuclideanSpace.single i 1)) volume :=
      ((EuclideanSpace.proj j : E →L[ℝ] ℝ).integrable_comp
        (TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn
          (hf.locallyIntegrableOn Set.univ) φ (EuclideanSpace.single i 1))).congr
        (ae_of_all _ fun x ↦ by simp [PiLp.proj_apply, mul_comm])
    exact (hc p.1.1 p.1.2).sub (hc p.1.2 p.1.1)
  have hL_tend : Tendsto (fun n ↦ ∫ x, LA (A_n n) x) atTop (𝓝 (∫ x, LA A x)) := by
    refine tendsto_of_norm_sub_le_mul (C := 2 * Mφ * (volume.real K) ^ (1 - 1 / (d : ℝ))) htA
      fun n ↦ ?_
    rw [← integral_sub (hL_int (A_n n) ((hAn_mem n).locallyIntegrable hd1'))
      (hL_int A (hA.locallyIntegrable hd1'))]
    have hset : ∫ x, (LA (A_n n) x - LA A x) = ∫ x in K, (LA (A_n n) x - LA A x) := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
      have h0 (v : E) : lineDeriv ℝ (φ : E → ℝ) x v = 0 := by
        have hd_φ := (φ.contDiff.differentiable (by simp) x).hasFDerivAt
        rw [(hd_φ.hasLineDerivAt v).lineDeriv, fderiv_of_notMem_tsupport ℝ hx]; simp
      simp [LA, h0]
    obtain ⟨hint_diff, hint_bd⟩ := integrable_of_memLp_restrict_compact hK hd_ge1
      ((hAn_mem n).sub hA)
    rw [hset]
    refine ((norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (ae_of_all _ fun _ ↦ norm_nonneg _) (hint_diff.norm.const_mul (2 * Mφ))
      (ae_of_all _ fun x ↦ ?_))).trans ?_
    · have hpt (i j : Fin d) : |(A_n n x j - A x j) *
          lineDeriv ℝ (φ : E → ℝ) x (EuclideanSpace.single i 1)| ≤ Mφ * ‖(A_n n - A) x‖ := by
        rw [abs_mul, mul_comm Mφ]
        exact mul_le_mul ((PiLp.norm_apply_le ((A_n n - A) x) j).trans_eq rfl)
          (hMφ_ld i x) (abs_nonneg _) (norm_nonneg _)
      have hsub_eq : LA (A_n n) x - LA A x =
          (A_n n x p.1.2 - A x p.1.2) *
            lineDeriv ℝ (φ : E → ℝ) x (EuclideanSpace.single p.1.1 1) -
          (A_n n x p.1.1 - A x p.1.1) *
            lineDeriv ℝ (φ : E → ℝ) x (EuclideanSpace.single p.1.2 1) := by dsimp [LA]; ring
      dsimp only
      rw [Real.norm_eq_abs, hsub_eq]
      exact (abs_sub _ _).trans (by linarith [hpt p.1.1 p.1.2, hpt p.1.2 p.1.1])
    · rw [integral_const_mul, mul_assoc]
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left hint_bd (by positivity : 0 ≤ 2 * Mφ)
  have hR_int (g : E → EuclideanSpace ℝ (AntisymPair d)) (hg : LocallyIntegrable g volume) :
      Integrable (fun x ↦ (φ : E → ℝ) x * g x p) volume :=
    ((EuclideanSpace.proj p : EuclideanSpace ℝ (AntisymPair d) →L[ℝ] ℝ).integrable_comp
      (φ.integrable_smul (hg.locallyIntegrableOn Set.univ))).congr
      (ae_of_all _ fun x ↦ by simp [PiLp.proj_apply])
  have hR_tend : Tendsto (fun n ↦ -∫ x, (φ : E → ℝ) x * B_n n x p) atTop
      (𝓝 (-∫ x, (φ : E → ℝ) x * B x p)) := by
    refine tendsto_of_norm_sub_le_mul (C := Mφ * (volume.real K) ^ (1 - 1 / ((d : ℝ) / 2))) htB
      fun n ↦ ?_
    rw [show (-∫ x, (φ : E → ℝ) x * B_n n x p) - (-∫ x, (φ : E → ℝ) x * B x p) =
        -((∫ x, (φ : E → ℝ) x * B_n n x p) - ∫ x, (φ : E → ℝ) x * B x p) from by ring,
      norm_neg, ← integral_sub (hR_int (B_n n) ((hBn_mem n).locallyIntegrable hd2'))
        (hR_int B (hBm.locallyIntegrable hd2'))]
    have hset : ∫ x, ((φ : E → ℝ) x * B_n n x p - (φ : E → ℝ) x * B x p) =
        ∫ x in K, ((φ : E → ℝ) x * B_n n x p - (φ : E → ℝ) x * B x p) := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
      simp [image_eq_zero_of_notMem_tsupport hx]
    obtain ⟨hint_diff, hint_bd⟩ := integrable_of_memLp_restrict_compact hK hd2_ge1
      ((hBn_mem n).sub hBm)
    rw [hset]
    refine ((norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (ae_of_all _ fun _ ↦ norm_nonneg _) (hint_diff.norm.const_mul Mφ)
      (ae_of_all _ fun x ↦ ?_))).trans ?_
    · dsimp only
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
      exact mul_le_mul (hMφ_val x) ((PiLp.norm_apply_le ((B_n n - B) x) p).trans_eq rfl)
        (abs_nonneg _) hMφ_nn
    · rw [integral_const_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left hint_bd hMφ_nn
  have heq_n : (fun n ↦ ∫ x, LA (A_n n) x) = fun n ↦ -∫ x, (φ : E → ℝ) x * B_n n x p :=
    funext fun n ↦ (hasWeakExtDeriv_iff.1 (hBn n)).2.2 p φ
  rw [heq_n] at hL_tend
  exact tendsto_nhds_unique hL_tend hR_tend

private lemma exists_contDiff_hasCompactSupport_nonzero_extDeriv {d : ℕ} (hd : 2 ≤ d) :
    ∃ A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      ContDiff ℝ (⊤ : ℕ∞) A ∧ HasCompactSupport A ∧ ¬ (extDerivClassic A =ᵐ[volume] 0) := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨_, _, hcut⟩ := TauCeti.exists_forall_contDiff_cutoff_closedBall (E := E)
  obtain ⟨χ, hχ_diff, _, hχ_one, hχ_tsupp, _, _⟩ :=
    hcut (0 : E) (r := 1) (R := 2) zero_le_one (by norm_num)
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have h01 : i0 < i1 := by simp [i0, i1]
  let p0 : AntisymPair d := ⟨(i0, i1), h01⟩
  let A : E → E := fun x ↦ (χ x * x i0) • EuclideanSpace.single i1 (1 : ℝ)
  have hA_diff : ContDiff ℝ (⊤ : ℕ∞) A :=
    (hχ_diff.mul (EuclideanSpace.proj i0 : E →L[ℝ] ℝ).contDiff).smul contDiff_const
  have hA_cpt : HasCompactSupport A :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 2)
      fun x hx ↦ hχ_tsupp (subset_tsupport _ fun h0 ↦ hx (by simp [A, h0]))
  refine ⟨A, hA_diff, hA_cpt, fun hzero ↦ ?_⟩
  have hball_nz : ∀ x ∈ ball (0 : E) 1, extDerivClassic A x p0 = 1 := by
    intro x hx
    have hev : A =ᶠ[𝓝 x] fun y ↦ y i0 • EuclideanSpace.single i1 (1 : ℝ) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy ↦ by
        simp [A, hχ_one (ball_subset_closedBall hy)]
    let L : E →L[ℝ] E :=
      (EuclideanSpace.proj i0 : E →L[ℝ] ℝ).smulRight (EuclideanSpace.single i1 (1 : ℝ))
    have hL : (fun y : E ↦ y i0 • EuclideanSpace.single i1 (1 : ℝ)) = L := rfl
    have hfd : fderiv ℝ A x = L := by rw [hev.fderiv_eq, hL, L.fderiv]
    rw [extDerivClassic_apply, hfd]
    have hne1 : i1 ≠ i0 := h01.ne'
    simp [L, p0, hne1]
  have hpos : 0 < volume (ball (0 : E) 1) := Metric.measure_ball_pos volume 0 one_pos
  have hinter : (ball (0 : E) 1 ∩ {x | extDerivClassic A x = 0}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : ball (0 : E) 1 ⊆ {x | extDerivClassic A x ≠ 0} := fun x hx h0 ↦ by
      have : x ∈ ball (0 : E) 1 ∩ {x | extDerivClassic A x = 0} := ⟨hx, h0⟩
      rw [hemp] at this; exact this
    exact hpos.ne' (measure_mono_null hsub hzero)
  obtain ⟨x, hx, hx0⟩ := hinter
  have h1 := hball_nz x hx
  rw [hx0] at h1; simp at h1

/-- The sharp $d$-dimensional vector Sobolev constant `S_d^v` (`2 ≤ d`) equals the infimum
over `C_c^∞(ℝ^d; ℝ^d)` fields with non-vanishing exterior derivative. -/
theorem sharpCurlSD_eq_sInf_contDiff {d : ℕ} (hd : 2 ≤ d) :
    sharpCurlSD d = sInf {r : ℝ | ∃ A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      ContDiff ℝ (⊤ : ℕ∞) A ∧ HasCompactSupport A ∧ ¬ (extDerivClassic A =ᵐ[volume] 0) ∧
        r = Q_d_v d A (extDerivClassic A)} := by
  let E := EuclideanSpace ℝ (Fin d)
  let S_smooth : Set ℝ := {r : ℝ | ∃ A : E → E, ContDiff ℝ (⊤ : ℕ∞) A ∧ HasCompactSupport A ∧
    ¬ (extDerivClassic A =ᵐ[volume] 0) ∧ r = Q_d_v d A (extDerivClassic A)}
  have hS_ne : S_smooth.Nonempty := by
    obtain ⟨A₀, h1, h2, h3⟩ := exists_contDiff_hasCompactSupport_nonzero_extDeriv hd
    exact ⟨_, A₀, h1, h2, h3, rfl⟩
  have hS_bdd : BddBelow S_smooth := ⟨0, fun r ⟨_, _, _, _, hr⟩ ↦ by
    rw [hr, Q_d_v_def, R_d_v_def, curlNormD_def, gaugeSeminormD_def]
    exact Real.rpow_nonneg (div_nonneg (lpNorm_nonneg _ _) (gaugeSeminorm_nonneg _ _ _)) _⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hS_ne fun r ⟨A, hA_diff, hA_cpt, hne, hr⟩ ↦ hr ▸ sharpCurlSD_le
      (hasWeakExtDeriv_of_contDiff (hA_diff.of_le (by simp)))
      (hA_diff.continuous.memLp_of_hasCompactSupport hA_cpt)
      ((contDiff_extDerivClassic hA_diff).continuous.memLp_of_hasCompactSupport
        (hasCompactSupport_extDerivClassic hA_cpt)) hne
  · rw [sharpCurlSD_def]
    have hS_all_ne : {r : ℝ | ∃ A B, HasWeakExtDeriv A B ∧ MemLp A (ENNReal.ofReal d) volume ∧
        MemLp B (ENNReal.ofReal ((d : ℝ) / 2)) volume ∧ ¬ (B =ᵐ[volume] 0) ∧
        r = Q_d_v d A B}.Nonempty := by
      obtain ⟨A₀, h1, h2, h3⟩ := exists_contDiff_hasCompactSupport_nonzero_extDeriv hd
      exact ⟨_, A₀, extDerivClassic A₀, hasWeakExtDeriv_of_contDiff (h1.of_le (by simp)),
        h1.continuous.memLp_of_hasCompactSupport h2,
        (contDiff_extDerivClassic h1).continuous.memLp_of_hasCompactSupport
          (hasCompactSupport_extDerivClassic h2), h3, rfl⟩
    refine le_csInf hS_all_ne fun r ⟨A, B, hB, hA, hBm, hne, hr⟩ ↦ ?_
    rw [hr]
    have hd2_pos : (0 : ℝ) < (d : ℝ) / 2 := by positivity
    have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    have hd2_ge1 : (1 : ℝ) ≤ (d : ℝ) / 2 := by
      have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have hden_pos : 0 < gaugeSeminormD d A :=
      gaugeSeminormD_def d A ▸ gaugeSeminorm_pos_of_hasWeakExtDeriv hd hd_ge1 hA hB hne
    have hnum_pos : 0 < lpNorm ((d : ℝ) / 2) B := lpNorm_pos_of_not_ae_zero hd2_pos hBm hne
    have hex_seq (k : ℕ) : ∃ A_k : E → E, ContDiff ℝ (⊤ : ℕ∞) A_k ∧ HasCompactSupport A_k ∧
        lpNorm d (A - A_k) < 1 / (k + 1 : ℝ) ∧
        lpNorm ((d : ℝ) / 2) (B - extDerivClassic A_k) < 1 / (k + 1 : ℝ) :=
      exists_contDiff_hasCompactSupport_tendsto_curlSpaceD hd hB hA hBm (by positivity)
    choose A_k hAk_diff hAk_cpt hAk_A hAk_B using hex_seq
    have ht_inv : Tendsto (fun k : ℕ ↦ 1 / (k + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hAk_mem (k : ℕ) : MemLp (A_k k) (ENNReal.ofReal d) volume :=
      (hAk_diff k).continuous.memLp_of_hasCompactSupport (hAk_cpt k)
    have hBk_mem (k : ℕ) :
        MemLp (extDerivClassic (A_k k)) (ENNReal.ofReal ((d : ℝ) / 2)) volume :=
      (contDiff_extDerivClassic (hAk_diff k)).continuous.memLp_of_hasCompactSupport
        (hasCompactSupport_extDerivClassic (hAk_cpt k))
    have ht_num : Tendsto (fun k ↦ curlNormD d (extDerivClassic (A_k k))) atTop
        (𝓝 (curlNormD d B)) :=
      tendsto_of_norm_sub_le_mul (C := 1) ht_inv fun k ↦ by
        rw [one_mul, Real.norm_eq_abs, curlNormD_def, curlNormD_def, abs_sub_comm]
        exact (abs_lpNorm_sub_le hd2_ge1 hBm (hBk_mem k)).trans (hAk_B k).le
    have ht_den : Tendsto (fun k ↦ gaugeSeminormD d (A_k k)) atTop (𝓝 (gaugeSeminormD d A)) :=
      tendsto_of_norm_sub_le_mul (C := 1) ht_inv fun k ↦ by
        rw [one_mul, Real.norm_eq_abs, gaugeSeminormD_def, gaugeSeminormD_def, abs_sub_comm]
        exact (abs_gaugeSeminorm_sub_le_lpNorm hd_ge1 hA (hAk_mem k)).trans (hAk_A k).le
    have ht_Q : Tendsto (fun k ↦ Q_d_v d (A_k k) (extDerivClassic (A_k k))) atTop
        (𝓝 (Q_d_v d A B)) := by
      have hR : Tendsto (fun k ↦ R_d_v d (A_k k) (extDerivClassic (A_k k))) atTop
          (𝓝 (R_d_v d A B)) := by
        simp_rw [R_d_v_def]; exact ht_num.div ht_den hden_pos.ne'
      simp_rw [Q_d_v_def]; exact hR.rpow_const (Or.inr (by positivity))
    have hev_nz : ∀ᶠ k in atTop, ¬ (extDerivClassic (A_k k) =ᵐ[volume] 0) := by
      filter_upwards [ht_num (Ioi_mem_nhds (by simpa [curlNormD_def] using hnum_pos))] with k hk
      intro hz
      have h0 : curlNormD d (extDerivClassic (A_k k)) = 0 := by
        rw [curlNormD_def, lpNorm_congr_ae hz, lpNorm_zero]
      have hk' : 0 < curlNormD d (extDerivClassic (A_k k)) := hk
      linarith [h0, hk']
    refine ge_of_tendsto ht_Q (hev_nz.mono fun k hk ↦
      csInf_le hS_bdd ⟨A_k k, hAk_diff k, hAk_cpt k, hk, rfl⟩)

/-- In dimension three, the sharp constant `S = S_{3/2,curl}` equals the infimum over
`C_c^∞(ℝ^3; ℝ^3)` fields with non-vanishing classical curl. -/
theorem sharpCurlS3D_eq_sInf_contDiff :
    sharpCurlS3D = sInf {r : ℝ | ∃ A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ (⊤ : ℕ∞) A ∧ HasCompactSupport A ∧
        ¬ ((fun x ↦ curl3DEquiv (extDerivClassic A x)) =ᵐ[volume] 0) ∧
        r = sobolevCurlQuotient3D A (fun x ↦ curl3DEquiv (extDerivClassic A x))} := by
  rw [← sharpCurlSD_three_eq, sharpCurlSD_eq_sInf_contDiff (by norm_num)]
  congr 1; ext r
  have hnorm (A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (h1 : ContDiff ℝ (⊤ : ℕ∞) A) :
      lpNorm (3 / 2 : ℝ) (fun x ↦ curl3DEquiv (extDerivClassic A x)) =
        lpNorm (3 / 2 : ℝ) (extDerivClassic A) := by
    simp only [lpNorm_def]; congr 1
    have hm := (contDiff_extDerivClassic h1).continuous.aestronglyMeasurable (μ := volume)
    exact eLpNorm_congr_norm_ae (curl3DEquiv.continuous.comp_aestronglyMeasurable hm) hm
      (ae_of_all _ fun x ↦ curl3DEquiv.norm_map _)
  constructor <;> rintro ⟨A, h1, h2, h3, hr⟩ <;> refine ⟨A, h1, h2, ?_, ?_⟩
  · exact fun hz ↦ h3 (hz.mono fun x hx ↦ curl3DEquiv.injective (by simpa using hx))
  · rw [hr, Q_d_v_def, R_d_v_def, curlNormD_def, gaugeSeminormD_def, sobolevCurlQuotient3D_def,
      Nat.cast_ofNat, Real.div_rpow (lpNorm_nonneg _ _) (gaugeSeminorm_nonneg _ _ _), hnorm A h1]
  · exact fun hz ↦ h3 (hz.mono fun x hx ↦ by simp [hx])
  · rw [hr, Q_d_v_def, R_d_v_def, curlNormD_def, gaugeSeminormD_def, sobolevCurlQuotient3D_def,
      Nat.cast_ofNat, Real.div_rpow (lpNorm_nonneg _ _) (gaugeSeminorm_nonneg _ _ _), hnorm A h1]

end SmoothDensity

end Papers.arxiv_2610_15787
