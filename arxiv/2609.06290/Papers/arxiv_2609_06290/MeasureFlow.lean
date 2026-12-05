module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weinan Wang, "The entropy production is not
   always monotone for the Kac equation", arXiv:2609.06290v1,
   https://arxiv.org/abs/2609.06290. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06290.Defs
public import PaperLib.MeasureTheory.Measure.SignedRieszMarkov
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Measure-Valued Kac Flow on Temperature Intervals

Constructs the bilinear collision operator $\mathcal{B}$ on `RadonSignedMeasure (Set.Icc 1 R)`,
its mild contraction on $[0, h]$ ($h = \frac{1}{2}\log 2$), and the concatenated global solution
$\mu_t$ on $[0, \infty)$ from $\mu_0 = (1 - p)\delta_1 + p\delta_R$, with $\mu_t \ge e^{-t}\mu_0$,
$C^\infty$ TV smoothness, and $\|\partial_t^j \mu_t\|_{\mathrm{TV}} \le j!\,2^j$ for $t \ge 0$.

## Source correspondence
- `main0905.tex` (`arXiv:2609.06290v1`): Lemma 2.2 (`lem:flow`),
  measure-valued ODE `\eqref{eq:measure-ode}`, and total-variation derivative bounds.

## Formalization notes
None.
-/

public section
noncomputable section

open Filter MeasureTheory Real Set
open scoped BoundedContinuousFunction ContDiff NNReal Topology

namespace Papers.arxiv_2609_06290

/-! ### 1. Signed measure pairing helpers on `[1, R]` -/

/-- Evaluation of a `RadonSignedMeasure K` against `φ : C(K, ℝ)` as a bounded functional. -/
def evalTempCLM (K : Type*) [MetricSpace K] [CompactSpace K] [MeasurableSpace K]
    [BorelSpace K] (φ : C(K, ℝ)) : RadonSignedMeasure K →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ φ).comp
    RadonSignedMeasure.toContinuousMapDual.toContinuousLinearMap

@[simp] theorem evalTempCLM_apply {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K]
    [BorelSpace K] (φ : C(K, ℝ)) (μ : RadonSignedMeasure K) :
    evalTempCLM K φ μ = μ.toContinuousMapDual φ := by rw [evalTempCLM]; rfl

theorem norm_evalTempCLM_le {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K]
    [BorelSpace K] (φ : C(K, ℝ)) : ‖evalTempCLM K φ‖ ≤ ‖φ‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) fun μ ↦ by
    rw [evalTempCLM_apply, mul_comm, ← RadonSignedMeasure.toContinuousMapDual.norm_map μ]
    exact μ.toContinuousMapDual.le_opNorm φ

/-- For a nonnegative `RadonSignedMeasure K`, its norm equals its pairing with `1`. -/
theorem norm_eq_toContinuousMapDual_one {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] {μ : RadonSignedMeasure K} (hμ : 0 ≤ μ) :
    ‖μ‖ = μ.toContinuousMapDual 1 := by
  have hneg := RadonSignedMeasure.negPart_eq_zero_of_nonneg hμ
  rw [RadonSignedMeasure.toContinuousMapDual_apply, hneg, integral_zero_measure, sub_zero,
    RadonSignedMeasure.norm_def, SignedMeasure.radonNorm_def, SignedMeasure.totalVariation,
    measureReal_add_apply, hneg]; simp [measureReal_def]

private theorem nonneg_iff_dual {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K]
    [BorelSpace K] {μ : RadonSignedMeasure K} :
    0 ≤ μ ↔ ∀ φ : C(K, ℝ), 0 ≤ φ → 0 ≤ μ.toContinuousMapDual φ := by
  rw [signedRieszMarkovEquiv_symm_nonneg_iff]; simp_rw [signedRieszMarkovEquiv_symm_apply]

/-- Order on `RadonSignedMeasure K` in terms of nonnegative continuous test functions. -/
theorem le_iff_toContinuousMapDual {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] {μ ν : RadonSignedMeasure K} :
    μ ≤ ν ↔ ∀ φ : C(K, ℝ), 0 ≤ φ → μ.toContinuousMapDual φ ≤ ν.toContinuousMapDual φ := by
  rw [← sub_nonneg, nonneg_iff_dual]; exact forall₂_congr fun φ _ ↦ by
    rw [← evalTempCLM_apply, map_sub, evalTempCLM_apply, evalTempCLM_apply, sub_nonneg]

/-- A nonnegative `RadonSignedMeasure K` equals `ofMeasure` of its positive Jordan part. -/
theorem eq_ofMeasure_posPart_of_nonneg {K : Type*} [MeasurableSpace K]
    {μ : RadonSignedMeasure K} (hμ : 0 ≤ μ) :
    μ = RadonSignedMeasure.ofMeasure μ.toSignedMeasure.toJordanDecomposition.posPart := by
  ext s hs; rw [RadonSignedMeasure.coe_toSignedMeasure, RadonSignedMeasure.coe_toSignedMeasure,
    RadonSignedMeasure.ofMeasure_apply hs, ← RadonSignedMeasure.coe_toSignedMeasure,
    μ.toSignedMeasure.apply_eq_posPart_real_sub_negPart_real hs,
    RadonSignedMeasure.negPart_eq_zero_of_nonneg hμ]; simp [measureReal_def]

/-! ### 2. Bilinear temperature-averaging operator `B` -/

/-- Convexly blended temperature `a cos² θ + b sin² θ` in `[1, R]`. -/
def tempBlend {R : ℝ} (a b : Set.Icc (1 : ℝ) R) (θ : ℝ) : Set.Icc (1 : ℝ) R :=
  ⟨a.1 * Real.cos θ ^ 2 + b.1 * Real.sin θ ^ 2, by
    have hc := sq_nonneg (Real.cos θ); have hs := sq_nonneg (Real.sin θ)
    have hsum := Real.cos_sq_add_sin_sq θ
    exact ⟨by nlinarith [a.2.1, b.2.1], (add_le_add (mul_le_mul_of_nonneg_right a.2.2 hc)
      (mul_le_mul_of_nonneg_right b.2.2 hs)).trans_eq (by rw [← mul_add, hsum, mul_one])⟩⟩

@[simp] theorem tempBlend_coe {R : ℝ} (a b : Set.Icc (1 : ℝ) R) (θ : ℝ) :
    ((tempBlend a b θ : Set.Icc (1 : ℝ) R) : ℝ) =
      a.1 * Real.cos θ ^ 2 + b.1 * Real.sin θ ^ 2 := by rw [tempBlend]

private theorem continuous_tempBlend {R : ℝ} : Continuous
    (fun p : Set.Icc (1 : ℝ) R × Set.Icc (1 : ℝ) R × ℝ ↦ tempBlend p.1 p.2.1 p.2.2) :=
  Continuous.subtype_mk (((continuous_subtype_val.comp continuous_fst).mul
    ((Real.continuous_cos.comp (continuous_snd.comp continuous_snd)).pow 2)).add
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).mul
    ((Real.continuous_sin.comp (continuous_snd.comp continuous_snd)).pow 2))) _

private theorem continuous_tempBlend_theta {R : ℝ} (a b : Set.Icc (1 : ℝ) R) :
    Continuous (fun θ : ℝ ↦ tempBlend a b θ) :=
  continuous_tempBlend.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))

private theorem tempAvg_unif {R : ℝ} (φ : C(Set.Icc (1 : ℝ) R, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ a₁ a₂ b₁ b₂ : Set.Icc (1 : ℝ) R, dist a₁ a₂ < δ → dist b₁ b₂ < δ →
      |angularAvg (fun θ ↦ φ (tempBlend a₁ b₁ θ)) -
        angularAvg (fun θ ↦ φ (tempBlend a₂ b₂ θ))| ≤ ε / 2 := by
  have huc : UniformContinuous (fun p : Set.Icc (1 : ℝ) R × Set.Icc (1 : ℝ) R ×
      Set.Icc (0 : ℝ) (2 * π) ↦ φ (tempBlend p.1 p.2.1 p.2.2.1)) :=
    CompactSpace.uniformContinuous_of_continuous <| φ.continuous.comp <| continuous_tempBlend.comp
      (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuous_iff.mp huc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun a₁ a₂ b₁ b₂ ha hb ↦ ?_⟩
  have hc (a b : Set.Icc (1 : ℝ) R) :
      IntervalIntegrable (fun θ ↦ φ (tempBlend a b θ)) volume 0 (2 * π) :=
    (φ.continuous.comp (continuous_tempBlend_theta a b)).intervalIntegrable 0 (2 * π)
  rw [← angularAvg_sub (hc a₁ b₁) (hc a₂ b₂)]
  exact (abs_angularAvg_le _).trans ((angularAvg_mono ((hc a₁ b₁).sub (hc a₂ b₂)).abs
    intervalIntegrable_const fun θ hθ ↦ by simpa [Real.dist_eq] using
      (hunif (a := (a₁, b₁, ⟨θ, hθ⟩)) (b := (a₂, b₂, ⟨θ, hθ⟩))
        (by simpa [Prod.dist_eq, hδ] using ⟨ha, hb⟩)).le).trans_eq (angularAvg_const _))

/-- Averaging kernel `b ↦ ⟨φ(a cos² θ + b sin² θ)⟩_θ` in `C([1, R], ℝ)`. -/
def kacTempKernel (R : ℝ) (φ : C(Set.Icc (1 : ℝ) R, ℝ)) (a : Set.Icc (1 : ℝ) R) :
    C(Set.Icc (1 : ℝ) R, ℝ) :=
  ⟨fun b ↦ angularAvg fun θ ↦ φ (tempBlend a b θ), by
    rw [Metric.continuous_iff]; intro b₀ ε hε; obtain ⟨δ, hδ, hu⟩ := tempAvg_unif φ hε
    exact ⟨δ, hδ, fun b hb ↦ by rw [Real.dist_eq]; linarith [hu a a b b₀ (by simp [hδ]) hb]⟩⟩

@[simp] theorem kacTempKernel_apply (R : ℝ) (φ : C(Set.Icc (1 : ℝ) R, ℝ))
    (a b : Set.Icc (1 : ℝ) R) : kacTempKernel R φ a b = angularAvg fun θ ↦ φ (tempBlend a b θ) :=
  by rw [kacTempKernel]; rfl

theorem kacTempKernel_add (R : ℝ) (φ ψ : C(Set.Icc (1 : ℝ) R, ℝ)) (a : Set.Icc (1 : ℝ) R) :
    kacTempKernel R (φ + ψ) a = kacTempKernel R φ a + kacTempKernel R ψ a := by
  ext b; simp only [kacTempKernel_apply, ContinuousMap.add_apply]
  exact angularAvg_add ((φ.continuous.comp (continuous_tempBlend_theta a b)).intervalIntegrable
    _ _) ((ψ.continuous.comp (continuous_tempBlend_theta a b)).intervalIntegrable _ _)

theorem kacTempKernel_smul (R : ℝ) (c : ℝ) (φ : C(Set.Icc (1 : ℝ) R, ℝ))
    (a : Set.Icc (1 : ℝ) R) : kacTempKernel R (c • φ) a = c • kacTempKernel R φ a := by
  ext b; simp [kacTempKernel_apply, angularAvg_const_mul]

@[simp] theorem kacTempKernel_one (R : ℝ) (a : Set.Icc (1 : ℝ) R) : kacTempKernel R 1 a = 1 := by
  ext b; simp only [kacTempKernel_apply, ContinuousMap.one_apply, angularAvg_const]

theorem kacTempKernel_nonneg {R : ℝ} {φ : C(Set.Icc (1 : ℝ) R, ℝ)} (hφ : 0 ≤ φ)
    (a : Set.Icc (1 : ℝ) R) : 0 ≤ kacTempKernel R φ a := fun b ↦ by
  change 0 ≤ kacTempKernel R φ a b; rw [kacTempKernel_apply]
  exact angularAvg_nonneg fun θ _ ↦ hφ _

theorem norm_kacTempKernel_le (R : ℝ) (φ : C(Set.Icc (1 : ℝ) R, ℝ)) (a : Set.Icc (1 : ℝ) R) :
    ‖kacTempKernel R φ a‖ ≤ ‖φ‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg φ)]; intro b
  rw [kacTempKernel_apply, Real.norm_eq_abs]
  refine (abs_angularAvg_le _).trans ((angularAvg_mono ((φ.continuous.comp
    (continuous_tempBlend_theta a b)).abs.intervalIntegrable (μ := volume) 0 (2 * π))
    intervalIntegrable_const fun θ _ ↦ ?_).trans_eq (angularAvg_const _))
  simpa [Real.norm_eq_abs] using φ.norm_coe_le_norm (tempBlend a b θ)

theorem continuous_kacTempKernel (R : ℝ) (φ : C(Set.Icc (1 : ℝ) R, ℝ)) :
    Continuous (kacTempKernel R φ) := by
  rw [Metric.continuous_iff]; intro a₀ ε hε; obtain ⟨δ, hδ, hu⟩ := tempAvg_unif φ hε
  refine ⟨δ, hδ, fun a ha ↦ lt_of_le_of_lt ((ContinuousMap.dist_le (half_pos hε).le).mpr
    fun b ↦ ?_) (half_lt_self hε)⟩
  rw [Real.dist_eq, kacTempKernel_apply, kacTempKernel_apply]; exact hu a a₀ b b ha (by simp [hδ])

/-- Outer integration of `kacTempKernel` against `ν : RadonSignedMeasure (Set.Icc (1 : ℝ) R)`. -/
def kacTempOuter (R : ℝ) (ν : RadonSignedMeasure (Set.Icc (1 : ℝ) R)) :
    C(Set.Icc (1 : ℝ) R, ℝ) →L[ℝ] C(Set.Icc (1 : ℝ) R, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ ⟨fun a ↦ ν.toContinuousMapDual (kacTempKernel R φ a),
        ν.toContinuousMapDual.continuous.comp (continuous_kacTempKernel R φ)⟩
      map_add' := fun φ ψ ↦ by ext a; dsimp; simp [kacTempKernel_add]
      map_smul' := fun c φ ↦ by ext a; dsimp; simp [kacTempKernel_smul] }
    ‖ν‖ fun φ ↦ (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg ν) (norm_nonneg φ))).mpr
      fun a ↦ (ν.toContinuousMapDual.le_opNorm _).trans
        (RadonSignedMeasure.toContinuousMapDual.norm_map ν ▸
          mul_le_mul_of_nonneg_left (norm_kacTempKernel_le R φ a) (norm_nonneg _))

@[simp] theorem kacTempOuter_apply (R : ℝ) (ν : RadonSignedMeasure (Set.Icc (1 : ℝ) R))
    (φ : C(Set.Icc (1 : ℝ) R, ℝ)) (a : Set.Icc (1 : ℝ) R) :
    kacTempOuter R ν φ a = ν.toContinuousMapDual (kacTempKernel R φ a) := by
  rw [kacTempOuter]; rfl

theorem norm_kacTempOuter_le (R : ℝ) (ν : RadonSignedMeasure (Set.Icc (1 : ℝ) R)) :
    ‖kacTempOuter R ν‖ ≤ ‖ν‖ := LinearMap.mkContinuous_norm_le _ (norm_nonneg ν) _

/-- Continuous bilinear collision operator `B` on `RadonSignedMeasure (Set.Icc (1 : ℝ) R)`. -/
def kacTempBilinear (R : ℝ) :
    RadonSignedMeasure (Set.Icc (1 : ℝ) R) →L[ℝ]
      RadonSignedMeasure (Set.Icc (1 : ℝ) R) →L[ℝ] RadonSignedMeasure (Set.Icc (1 : ℝ) R) :=
  LinearMap.mkContinuous₂
    { toFun := fun μ ↦
        { toFun := fun ν ↦ signedRieszMarkovEquiv (μ.toContinuousMapDual.comp (kacTempOuter R ν))
          map_add' := fun ν₁ ν₂ ↦ by
            rw [← map_add]; congr 1; ext1 φ
            simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, add_apply, ← map_add]
            congr 1; ext a; simp [← evalTempCLM_apply]
          map_smul' := fun c ν ↦ by
            rw [RingHom.id_apply, ← map_smul]; congr 1; ext1 φ
            simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, smul_apply, ← map_smul]
            congr 1; ext a; simp [← evalTempCLM_apply] }
      map_add' := fun μ₁ μ₂ ↦ by
        ext1 ν; dsimp; rw [← map_add]; congr 1; ext φ; simp [← evalTempCLM_apply]
      map_smul' := fun c μ ↦ by
        ext1 ν; dsimp; rw [← map_smul]; congr 1; ext φ; simp [← evalTempCLM_apply] }
    1 fun μ ν ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul, LinearIsometryEquiv.norm_map]
      rw [← RadonSignedMeasure.toContinuousMapDual.norm_map μ]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (norm_kacTempOuter_le R ν) (norm_nonneg _))

theorem kacTempBilinear_integral (R : ℝ) (μ ν : RadonSignedMeasure (Set.Icc (1 : ℝ) R))
    (φ : C(Set.Icc (1 : ℝ) R, ℝ)) :
    (kacTempBilinear R μ ν).toContinuousMapDual φ =
      μ.toContinuousMapDual (kacTempOuter R ν φ) := by
  rw [kacTempBilinear, LinearMap.mkContinuous₂_apply]; dsimp
  rw [← signedRieszMarkovEquiv_symm_apply, LinearIsometryEquiv.symm_apply_apply]; rfl

theorem norm_kacTempBilinear_le (R : ℝ) (μ ν : RadonSignedMeasure (Set.Icc (1 : ℝ) R)) :
    ‖kacTempBilinear R μ ν‖ ≤ ‖μ‖ * ‖ν‖ := by
  have hB : ‖kacTempBilinear R‖ ≤ 1 := by
    rw [kacTempBilinear]; exact LinearMap.mkContinuous₂_norm_le _ zero_le_one _
  nlinarith [(kacTempBilinear R).le_opNorm₂ μ ν, mul_nonneg (norm_nonneg μ) (norm_nonneg ν)]

theorem kacTempBilinear_nonneg {R : ℝ} {μ ν : RadonSignedMeasure (Set.Icc (1 : ℝ) R)}
    (hμ : 0 ≤ μ) (hν : 0 ≤ ν) : 0 ≤ kacTempBilinear R μ ν := by
  rw [nonneg_iff_dual]; intro φ hφ; rw [kacTempBilinear_integral]
  exact nonneg_iff_dual.mp hμ _ fun a ↦ by
    dsimp; rw [kacTempOuter_apply]; exact nonneg_iff_dual.mp hν _ (kacTempKernel_nonneg hφ a)

theorem kacTempBilinear_prob {R : ℝ} {μ ν : RadonSignedMeasure (Set.Icc (1 : ℝ) R)}
    (hμ0 : 0 ≤ μ) (hμ1 : ‖μ‖ = 1) (hν0 : 0 ≤ ν) (hν1 : ‖ν‖ = 1) :
    0 ≤ kacTempBilinear R μ ν ∧ ‖kacTempBilinear R μ ν‖ = 1 :=
  ⟨kacTempBilinear_nonneg hμ0 hν0, by
    rw [norm_eq_toContinuousMapDual_one (kacTempBilinear_nonneg hμ0 hν0),
      kacTempBilinear_integral, show kacTempOuter R ν 1 = 1 from ContinuousMap.ext fun a ↦
        by simp [← norm_eq_toContinuousMapDual_one hν0, hν1],
      ← norm_eq_toContinuousMapDual_one hμ0, hμ1]⟩

/-! ### 3. Local mild contraction on `[0, h]` -/

/-- Step length `h = (1 / 2) * log 2 < log 2` for the local contraction argument. -/
def hStep : ℝ := (1 / 2 : ℝ) * Real.log 2

theorem hStep_pos : 0 < hStep := mul_pos (by norm_num) (Real.log_pos one_lt_two)

theorem hStep_lt_log_two : hStep < Real.log 2 := by
  rw [hStep]; linarith [Real.log_pos one_lt_two]

/-- Contraction factor `2 * (1 - exp (-h)) < 1` on `[0, h]`. -/
def kacContractionConst : ℝ≥0 :=
  ⟨2 * (1 - Real.exp (-hStep)), by
    linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hStep_pos.le)]⟩

theorem kacContractionConst_coe :
    (kacContractionConst : ℝ) = 2 * (1 - Real.exp (-hStep)) := by rw [kacContractionConst]; rfl

theorem kacContractionConst_lt_one : kacContractionConst < 1 := by
  rw [← NNReal.coe_lt_coe, kacContractionConst_coe, NNReal.coe_one]
  have hexp := Real.exp_lt_exp.mpr (neg_lt_neg hStep_lt_log_two)
  rw [Real.exp_neg, Real.exp_log zero_lt_two] at hexp; linarith

/-- Continuous probability-measure paths on `[0, hStep]` starting at `ν₀`. -/
@[ext]
structure ProbMeasurePath (R : ℝ) (ν₀ : RadonSignedMeasure (Set.Icc (1 : ℝ) R)) where
  /-- Underlying continuous path `[0, hStep] → RadonSignedMeasure [1, R]`. -/
  toContinuousMap : C(Set.Icc (0 : ℝ) hStep, RadonSignedMeasure (Set.Icc (1 : ℝ) R))
  /-- Initial value at `t = 0`. -/
  init_eq : toContinuousMap ⟨0, ⟨le_rfl, hStep_pos.le⟩⟩ = ν₀
  /-- Positivity at every time in `[0, hStep]`. -/
  nonneg : ∀ t : Set.Icc (0 : ℝ) hStep, 0 ≤ toContinuousMap t
  /-- Unit total-variation mass at every time in `[0, hStep]`. -/
  norm_eq_one : ∀ t : Set.Icc (0 : ℝ) hStep, ‖toContinuousMap t‖ = 1

instance instFunLikeProbMeasurePath {R : ℝ} (ν₀ : RadonSignedMeasure (Set.Icc (1 : ℝ) R)) :
    FunLike (ProbMeasurePath R ν₀) (Set.Icc (0 : ℝ) hStep)
      (RadonSignedMeasure (Set.Icc (1 : ℝ) R)) where
  coe γ := γ.toContinuousMap
  coe_injective _ _ h := ProbMeasurePath.ext (DFunLike.coe_injective h)

instance instMetricSpaceProbMeasurePath {R : ℝ} (ν₀ : RadonSignedMeasure (Set.Icc (1 : ℝ) R)) :
    MetricSpace (ProbMeasurePath R ν₀) :=
  MetricSpace.induced ProbMeasurePath.toContinuousMap
    (fun _ _ h ↦ ProbMeasurePath.ext h) inferInstance

theorem probMeasurePath_dist_eq {R : ℝ} {ν₀ : RadonSignedMeasure (Set.Icc (1 : ℝ) R)}
    (γ₁ γ₂ : ProbMeasurePath R ν₀) :
    dist γ₁ γ₂ = dist γ₁.toContinuousMap γ₂.toContinuousMap := rfl

instance instCompleteSpaceProbMeasurePath {R : ℝ} (ν₀ : RadonSignedMeasure (Set.Icc (1 : ℝ) R)) :
    CompleteSpace (ProbMeasurePath R ν₀) := by
  let J := Set.Icc (0 : ℝ) hStep; let K := Set.Icc (1 : ℝ) R
  let E := BoundedContinuousFunction J (RadonSignedMeasure K)
  let iso := ContinuousMap.isometryEquivBoundedOfCompact J (RadonSignedMeasure K)
  let S : Set E := { f | f ⟨0, ⟨le_rfl, hStep_pos.le⟩⟩ = ν₀ } ∩
    ⋂ t : J, ({ f | 0 ≤ f t } ∩ { f | ‖f t‖ = 1 })
  have heval (t : J) : Continuous (fun f : E ↦ f t) :=
    (continuous_apply t).comp BoundedContinuousFunction.continuous_coe
  have : CompleteSpace S := IsComplete.completeSpace_coe (IsClosed.isComplete <|
    (isClosed_eq (heval _) continuous_const).inter <| isClosed_iInter fun t ↦
      ((show { f : E | 0 ≤ f t } = ⋂ (φ : C(K, ℝ)) (_ : 0 ≤ φ),
        { f : E | 0 ≤ (f t).toContinuousMapDual φ } from by ext f; simp [nonneg_iff_dual]) ▸
        isClosed_iInter fun φ ↦ isClosed_iInter fun _ ↦ isClosed_le continuous_const
          ((evalTempCLM K φ).continuous.comp (heval t))).inter
        (isClosed_eq (continuous_norm.comp (heval t)) continuous_const))
  let e : ProbMeasurePath R ν₀ ≃ᵢ S :=
    { toFun := fun γ ↦ ⟨iso γ.toContinuousMap, γ.init_eq,
        mem_iInter.mpr fun t ↦ ⟨γ.nonneg t, γ.norm_eq_one t⟩⟩
      invFun := fun f ↦ ⟨iso.symm f.1, f.2.1, fun t ↦ (mem_iInter.mp f.2.2 t).1,
        fun t ↦ (mem_iInter.mp f.2.2 t).2⟩
      left_inv := fun γ ↦ ProbMeasurePath.ext (iso.symm_apply_apply _)
      right_inv := fun f ↦ Subtype.ext (iso.apply_symm_apply _)
      isometry_toFun := fun γ₁ γ₂ ↦ iso.edist_eq _ _ }
  exact Metric.complete_of_cauchySeq_tendsto fun u hu ↦
    let ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (e.isometry.uniformContinuous.comp_cauchySeq hu)
    ⟨e.symm x, by simpa [Function.comp_def] using (e.symm.continuous.tendsto x).comp hx⟩

/-- Mild integral operator on `[0, hStep]` (extended via `Set.projIcc`). -/
def kacMildMap (R : ℝ) (ν₀ : RadonSignedMeasure (Set.Icc (1 : ℝ) R))
    (γ : C(Set.Icc (0 : ℝ) hStep, RadonSignedMeasure (Set.Icc (1 : ℝ) R))) (t : ℝ) :
    RadonSignedMeasure (Set.Icc (1 : ℝ) R) :=
  Real.exp (-t) • (ν₀ + ∫ s in (0 : ℝ)..t, Real.exp s • kacTempBilinear R
    (γ (Set.projIcc 0 hStep hStep_pos.le s)) (γ (Set.projIcc 0 hStep hStep_pos.le s)))

private theorem continuous_kacMildIntegrand {R : ℝ}
    (γ : C(Set.Icc (0 : ℝ) hStep, RadonSignedMeasure (Set.Icc (1 : ℝ) R))) :
    Continuous (fun s : ℝ ↦ Real.exp s • kacTempBilinear R
      (γ (Set.projIcc 0 hStep hStep_pos.le s)) (γ (Set.projIcc 0 hStep hStep_pos.le s))) :=
  have hγ := γ.continuous.comp (LipschitzWith.projIcc hStep_pos.le).continuous
  Real.continuous_exp.smul (((kacTempBilinear R).continuous.comp hγ).clm_apply hγ)

theorem kacMildMap_eq_sub_exp {R : ℝ} (ν₀ : RadonSignedMeasure (Set.Icc (1 : ℝ) R))
    (γ : C(Set.Icc (0 : ℝ) hStep, RadonSignedMeasure (Set.Icc (1 : ℝ) R))) (t : ℝ) :
    kacMildMap R ν₀ γ t = Real.exp (-t) • ν₀ + ∫ s in (0 : ℝ)..t, Real.exp (s - t) •
      kacTempBilinear R (γ (Set.projIcc 0 hStep hStep_pos.le s))
        (γ (Set.projIcc 0 hStep hStep_pos.le s)) := by
  rw [kacMildMap, smul_add]; congr 1; rw [← intervalIntegral.integral_smul]
  exact intervalIntegral.integral_congr fun s _ ↦ by rw [smul_smul, ← Real.exp_add]; congr 2; ring

private theorem kacMildMap_nonneg {R : ℝ} {ν₀ : RadonSignedMeasure (Set.Icc (1 : ℝ) R)}
    (hν₀ : 0 ≤ ν₀) (γ : ProbMeasurePath R ν₀) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ kacMildMap R ν₀ γ.toContinuousMap t := by
  rw [kacMildMap, nonneg_iff_dual]; intro φ hφ
  rw [← evalTempCLM_apply, map_smul, map_add, smul_eq_mul, evalTempCLM_apply,
    ← ContinuousLinearMap.intervalIntegral_comp_comm (evalTempCLM _ φ)
      ((continuous_kacMildIntegrand γ.toContinuousMap).intervalIntegrable (μ := volume) 0 t)]
  exact mul_nonneg (Real.exp_pos _).le (add_nonneg (nonneg_iff_dual.mp hν₀ φ hφ)
    (intervalIntegral.integral_nonneg ht fun s _ ↦ by
      rw [map_smul, smul_eq_mul, evalTempCLM_apply]
      exact mul_nonneg (Real.exp_pos _).le <|
        nonneg_iff_dual.mp (kacTempBilinear_nonneg (γ.nonneg _) (γ.nonneg _)) φ hφ))

private theorem kacMildMap_norm_eq_one {R : ℝ} {ν₀ : RadonSignedMeasure (Set.Icc (1 : ℝ) R)}
    (hν₀ : 0 ≤ ν₀) (hν₁ : ‖ν₀‖ = 1) (γ : ProbMeasurePath R ν₀) {t : ℝ} (ht : 0 ≤ t) :
    ‖kacMildMap R ν₀ γ.toContinuousMap t‖ = 1 := by
  let clamp := Set.projIcc 0 hStep hStep_pos.le
  rw [norm_eq_toContinuousMapDual_one (kacMildMap_nonneg hν₀ γ ht), kacMildMap,
    ← evalTempCLM_apply, map_smul, map_add, smul_eq_mul, evalTempCLM_apply,
    ← norm_eq_toContinuousMapDual_one hν₀, hν₁, ← ContinuousLinearMap.intervalIntegral_comp_comm
      (evalTempCLM _ 1) ((continuous_kacMildIntegrand γ.toContinuousMap).intervalIntegrable
      (μ := volume) 0 t),
    intervalIntegral.integral_congr (g := Real.exp) fun s _ ↦ by
      have hp := kacTempBilinear_prob (γ.nonneg (clamp s)) (γ.norm_eq_one (clamp s))
        (γ.nonneg (clamp s)) (γ.norm_eq_one (clamp s))
      rw [map_smul, smul_eq_mul, evalTempCLM_apply, ← norm_eq_toContinuousMapDual_one hp.1,
        hp.2, mul_one],
    integral_exp, Real.exp_zero, add_sub_cancel, ← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- Self-map on `ProbMeasurePath R ν₀` given by the Duhamel mild operator. -/
def kacMildOp (R : ℝ) (ν₀ : RadonSignedMeasure (Set.Icc (1 : ℝ) R)) (hν₀ : 0 ≤ ν₀)
    (hν₁ : ‖ν₀‖ = 1) (γ : ProbMeasurePath R ν₀) : ProbMeasurePath R ν₀ where
  toContinuousMap := ⟨fun t ↦ kacMildMap R ν₀ γ.toContinuousMap t.1,
    ((Real.continuous_exp.comp continuous_neg).smul (continuous_const.add <|
      intervalIntegral.continuous_primitive (fun a b ↦ (continuous_kacMildIntegrand
        γ.toContinuousMap).intervalIntegrable (μ := volume) a b) 0)).comp continuous_subtype_val⟩
  init_eq := by simp [kacMildMap]
  nonneg t := kacMildMap_nonneg hν₀ γ t.2.1
  norm_eq_one t := kacMildMap_norm_eq_one hν₀ hν₁ γ t.2.1

theorem kacMildOp_apply (R : ℝ) (ν₀ : RadonSignedMeasure (Set.Icc (1 : ℝ) R)) (hν₀ : 0 ≤ ν₀)
    (hν₁ : ‖ν₀‖ = 1) (γ : ProbMeasurePath R ν₀) (t : Set.Icc (0 : ℝ) hStep) :
    kacMildOp R ν₀ hν₀ hν₁ γ t = kacMildMap R ν₀ γ.toContinuousMap t.1 := by rw [kacMildOp]; rfl

theorem contractingWith_kacMildOp (R : ℝ) (ν₀ : RadonSignedMeasure (Set.Icc (1 : ℝ) R))
    (hν₀ : 0 ≤ ν₀) (hν₁ : ‖ν₀‖ = 1) :
    ContractingWith kacContractionConst (kacMildOp R ν₀ hν₀ hν₁) := by
  refine ⟨kacContractionConst_lt_one, LipschitzWith.of_dist_le_mul fun γ₁ γ₂ ↦ ?_⟩
  rw [probMeasurePath_dist_eq, probMeasurePath_dist_eq,
    ContinuousMap.dist_le (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg),
    kacContractionConst_coe]
  let clamp := Set.projIcc 0 hStep hStep_pos.le
  intro t; change ‖kacMildOp R ν₀ hν₀ hν₁ γ₁ t - kacMildOp R ν₀ hν₀ hν₁ γ₂ t‖ ≤ _
  rw [kacMildOp_apply, kacMildOp_apply, kacMildMap, kacMildMap, smul_add, smul_add,
    add_sub_add_left_eq_sub, ← smul_sub, ← intervalIntegral.integral_sub
      ((continuous_kacMildIntegrand γ₁.toContinuousMap).intervalIntegrable (μ := volume) 0 t.1)
      ((continuous_kacMildIntegrand γ₂.toContinuousMap).intervalIntegrable (μ := volume) 0 t.1),
    norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hbd : ∀ s ∈ Set.Icc (0 : ℝ) t.1, ‖Real.exp s • kacTempBilinear R
      (γ₁.toContinuousMap (clamp s)) (γ₁.toContinuousMap (clamp s)) - Real.exp s •
      kacTempBilinear R (γ₂.toContinuousMap (clamp s)) (γ₂.toContinuousMap (clamp s))‖ ≤
      2 * dist γ₁.toContinuousMap γ₂.toContinuousMap * Real.exp s := fun s _ ↦ by
    let u := γ₁.toContinuousMap (clamp s); let v := γ₂.toContinuousMap (clamp s)
    have hduv : ‖u - v‖ ≤ dist γ₁.toContinuousMap γ₂.toContinuousMap :=
      (dist_eq_norm u v).symm ▸ ContinuousMap.dist_apply_le_dist (clamp s)
    have h1 := norm_kacTempBilinear_le R (u - v) u; rw [γ₁.norm_eq_one _] at h1
    have h2 := norm_kacTempBilinear_le R v (u - v); rw [γ₂.norm_eq_one _] at h2
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      show kacTempBilinear R u u - kacTempBilinear R v v =
        kacTempBilinear R (u - v) u + kacTempBilinear R v (u - v) by simp [map_sub]]
    exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (show _ ≤
      2 * dist γ₁.toContinuousMap γ₂.toContinuousMap by linarith))
      (Real.exp_pos _).le).trans_eq (by ring)
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le t.2.1
    (Filter.Eventually.of_forall fun s hs ↦ hbd s (Set.Ioc_subset_Icc_self hs))
    ((continuous_const.mul Real.continuous_exp).intervalIntegrable (μ := volume) 0 t.1)
  rw [intervalIntegral.integral_const_mul, integral_exp, Real.exp_zero] at hint_le
  have hcancel : Real.exp (-t.1) * Real.exp t.1 = 1 := (Real.exp_add _ _).symm.trans (by simp)
  nlinarith [mul_le_mul_of_nonneg_left hint_le (Real.exp_pos (-t.1)).le,
    Real.exp_le_exp.mpr (neg_le_neg t.2.2),
    dist_nonneg (x := γ₁.toContinuousMap) (y := γ₂.toContinuousMap)]

/-- Unique fixed point of the local mild operator on `[0, hStep]` starting at `ν₀`. -/
def kacLocalFlow (R : ℝ) (ν₀ : RadonSignedMeasure (Set.Icc (1 : ℝ) R)) (hν₀ : 0 ≤ ν₀)
    (hν₁ : ‖ν₀‖ = 1) : ProbMeasurePath R ν₀ :=
  let : Nonempty (ProbMeasurePath R ν₀) :=
    ⟨⟨ContinuousMap.const _ ν₀, rfl, fun _ ↦ hν₀, fun _ ↦ hν₁⟩⟩
  (contractingWith_kacMildOp R ν₀ hν₀ hν₁).fixedPoint (kacMildOp R ν₀ hν₀ hν₁)

theorem kacLocalFlow_eq (R : ℝ) (ν₀ : RadonSignedMeasure (Set.Icc (1 : ℝ) R))
    (hν₀ : 0 ≤ ν₀) (hν₁ : ‖ν₀‖ = 1) (t : Set.Icc (0 : ℝ) hStep) :
    kacLocalFlow R ν₀ hν₀ hν₁ t = Real.exp (-t.1) • ν₀ + ∫ s in (0 : ℝ)..t.1, Real.exp (s - t.1) •
      kacTempBilinear R (kacLocalFlow R ν₀ hν₀ hν₁ (Set.projIcc 0 hStep hStep_pos.le s))
        (kacLocalFlow R ν₀ hν₀ hν₁ (Set.projIcc 0 hStep hStep_pos.le s)) := by
  let : Nonempty (ProbMeasurePath R ν₀) :=
    ⟨⟨ContinuousMap.const _ ν₀, rfl, fun _ ↦ hν₀, fun _ ↦ hν₁⟩⟩
  have hfp := congrArg (fun γ : ProbMeasurePath R ν₀ ↦ γ t)
    ((contractingWith_kacMildOp R ν₀ hν₀ hν₁).fixedPoint_isFixedPt :
      kacMildOp R ν₀ hν₀ hν₁ (kacLocalFlow R ν₀ hν₀ hν₁) = kacLocalFlow R ν₀ hν₀ hν₁)
  rw [kacMildOp_apply, kacMildMap_eq_sub_exp] at hfp; exact hfp.symm

/-! ### 4. Global measure flow `μ_t` on `[0, ∞)` and ODE regularity -/

/-- Initial two-point probability measure `(1 - p) δ_1 + p δ_R` on `[1, R]`. -/
def kacInitMeasure (p R : ℝ) (hR : 1 ≤ R) : RadonSignedMeasure (Set.Icc (1 : ℝ) R) :=
  (1 - p) • RadonSignedMeasure.dirac ⟨1, ⟨le_rfl, hR⟩⟩ +
    p • RadonSignedMeasure.dirac ⟨R, ⟨hR, le_rfl⟩⟩

theorem kacInitMeasure_toContinuousMapDual (p R : ℝ) (hR : 1 ≤ R) (φ : C(Set.Icc (1 : ℝ) R, ℝ)) :
    (kacInitMeasure p R hR).toContinuousMapDual φ =
      (1 - p) * φ ⟨1, ⟨le_rfl, hR⟩⟩ + p * φ ⟨R, ⟨hR, le_rfl⟩⟩ := by
  rw [kacInitMeasure]; simp [RadonSignedMeasure.toContinuousMapDual_dirac]

theorem kacInitMeasure_prob {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ kacInitMeasure p R hR ∧ ‖kacInitMeasure p R hR‖ = 1 := by
  have hnn : 0 ≤ kacInitMeasure p R hR := add_nonneg (smul_nonneg (sub_nonneg.mpr hp1)
    (RadonSignedMeasure.dirac_nonneg _)) (smul_nonneg hp0 (RadonSignedMeasure.dirac_nonneg _))
  exact ⟨hnn, by simp [norm_eq_toContinuousMapDual_one hnn, kacInitMeasure_toContinuousMapDual]⟩

private def kacStepState (p R : ℝ) (hR : 1 ≤ R) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ℕ → { ν : RadonSignedMeasure (Set.Icc (1 : ℝ) R) // 0 ≤ ν ∧ ‖ν‖ = 1 }
  | 0 => ⟨kacInitMeasure p R hR, kacInitMeasure_prob hR hp0 hp1⟩
  | n + 1 => let prev := kacStepState p R hR hp0 hp1 n
      let path := kacLocalFlow R prev.1 prev.2.1 prev.2.2
      ⟨path ⟨hStep, ⟨hStep_pos.le, le_rfl⟩⟩, path.nonneg _, path.norm_eq_one _⟩

private abbrev kacStepPath (p R : ℝ) (hR : 1 ≤ R) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    ProbMeasurePath R (kacStepState p R hR hp0 hp1 n).1 :=
  kacLocalFlow R _ (kacStepState p R hR hp0 hp1 n).2.1 (kacStepState p R hR hp0 hp1 n).2.2

/-- Global measure-valued solution `μ_t` on `[0, ∞)` constructed by concatenating local
contraction fixed points across intervals `[n h, (n + 1) h]`. -/
def kacMeasureFlow (p R : ℝ) (hR : 1 ≤ R) (t : ℝ) : RadonSignedMeasure (Set.Icc (1 : ℝ) R) :=
  if hp : 0 ≤ p ∧ p ≤ 1 then if 0 ≤ t then
    let n := Nat.floor (t / hStep)
    kacStepPath p R hR hp.1 hp.2 n (Set.projIcc 0 hStep hStep_pos.le (t - n * hStep))
  else kacInitMeasure p R hR else kacInitMeasure p R hR

theorem kacMeasureFlow_zero (p R : ℝ) (hR : 1 ≤ R) :
    kacMeasureFlow p R hR 0 = kacInitMeasure p R hR := by
  rw [kacMeasureFlow]; split_ifs with hp _ <;> try rfl
  rw [show Nat.floor ((0 : ℝ) / hStep) = 0 by simp]
  simp only [Nat.cast_zero, zero_mul, sub_zero, Set.projIcc_left]
  exact (kacStepPath p R hR hp.1 hp.2 0).init_eq

theorem kacMeasureFlow_prob {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ kacMeasureFlow p R hR t ∧ ‖kacMeasureFlow p R hR t‖ = 1 := by
  rw [kacMeasureFlow]; split_ifs with hp
  · exact ⟨(kacLocalFlow R _ _ _).nonneg _, (kacLocalFlow R _ _ _).norm_eq_one _⟩
  · exact absurd ⟨hp0, hp1⟩ hp

private theorem kacMeasureFlow_eq_stepPath {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc ((n : ℝ) * hStep) (((n + 1 : ℕ) : ℝ) * hStep)) :
    kacMeasureFlow p R hR t =
      kacStepPath p R hR hp0 hp1 n (Set.projIcc 0 hStep hStep_pos.le (t - n * hStep)) := by
  have ht0 : 0 ≤ t := (mul_nonneg (Nat.cast_nonneg n) hStep_pos.le).trans ht.1
  rw [kacMeasureFlow]; split_ifs with hp
  · dsimp only; rcases ht.2.eq_or_lt with rfl | hlt
    · rw [mul_div_cancel_right₀ _ hStep_pos.ne', Nat.floor_natCast, sub_self, Set.projIcc_left,
        show ((n + 1 : ℕ) : ℝ) * hStep - (n : ℝ) * hStep = hStep by push_cast; ring,
        Set.projIcc_right]; exact (kacLocalFlow R _ _ _).init_eq
    · rw [(Nat.floor_eq_iff (div_nonneg ht0 hStep_pos.le)).mpr ⟨(le_div_iff₀ hStep_pos).mpr ht.1,
        (div_lt_iff₀ hStep_pos).mpr (by simpa [Nat.cast_add, Nat.cast_one] using hlt)⟩]
  · exact absurd ⟨hp0, hp1⟩ hp

theorem kacMeasureFlow_continuousOn {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ContinuousOn (kacMeasureFlow p R hR) (Set.Ici 0) := by
  intro t₀ ht₀; let n : ℕ := Nat.floor (t₀ / hStep)
  have hlo : (n : ℝ) * hStep ≤ t₀ :=
    (le_div_iff₀ hStep_pos).mp (Nat.floor_le (div_nonneg ht₀ hStep_pos.le))
  have hhi : t₀ < ((n + 1 : ℕ) : ℝ) * hStep := (div_lt_iff₀ hStep_pos).mp
    (by rw [Nat.cast_add_one]; exact Nat.lt_floor_add_one (t₀ / hStep))
  let f (k : ℕ) (t : ℝ) :=
    kacStepPath p R hR hp0 hp1 k (Set.projIcc 0 hStep hStep_pos.le (t - k * hStep))
  have hf_cont (k : ℕ) : Continuous (f k) :=
    (kacStepPath p R hR hp0 hp1 k).toContinuousMap.continuous.comp
      ((LipschitzWith.projIcc hStep_pos.le).continuous.comp (continuous_id.sub continuous_const))
  rcases hlo.eq_or_lt with hEq | hgt
  · rcases n with _ | m
    · refine (hf_cont 0).continuousWithinAt.congr_of_eventuallyEq (eventually_nhdsWithin_iff.mpr
        (Filter.eventually_of_mem (Iio_mem_nhds (by simpa [← hEq] using hStep_pos : t₀ < hStep))
          fun t ht h0 ↦ kacMeasureFlow_eq_stepPath hR hp0 hp1 0
            ⟨by simpa using h0, by simpa using ht.le⟩))
        (kacMeasureFlow_eq_stepPath hR hp0 hp1 0 ⟨by linarith, hhi.le⟩)
    · have hIeq : Set.Icc ((m : ℝ) * hStep) (((m + 2 : ℕ) : ℝ) * hStep) =
          Set.Icc ((m : ℝ) * hStep) (((m + 1 : ℕ) : ℝ) * hStep) ∪
            Set.Icc (((m + 1 : ℕ) : ℝ) * hStep) (((m + 2 : ℕ) : ℝ) * hStep) :=
        (Set.Icc_union_Icc_eq_Icc (by push_cast; linarith [hStep_pos])
          (by push_cast; linarith [hStep_pos])).symm
      exact ((hIeq ▸ ((hf_cont m).continuousOn.congr fun _ ↦ kacMeasureFlow_eq_stepPath
        hR hp0 hp1 m).union_of_isClosed ((hf_cont (m + 1)).continuousOn.congr fun _ ↦
        kacMeasureFlow_eq_stepPath hR hp0 hp1 (m + 1)) isClosed_Icc isClosed_Icc).continuousAt
        (Icc_mem_nhds (by rw [← hEq]; push_cast; linarith [hStep_pos])
          (by rw [← hEq]; push_cast; linarith [hStep_pos]))).continuousWithinAt
  · exact ((hf_cont n).continuousAt.congr_of_eventuallyEq (Filter.eventually_of_mem
      (isOpen_Ioo.mem_nhds ⟨hgt, hhi⟩) fun t ht ↦
      kacMeasureFlow_eq_stepPath hR hp0 hp1 n ⟨ht.1.le, ht.2.le⟩)).continuousWithinAt

private theorem continuousOn_kacFlowIntegrand {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (t : ℝ) : ContinuousOn (fun s : ℝ ↦ Real.exp (s - t) •
      kacTempBilinear R (kacMeasureFlow p R hR s) (kacMeasureFlow p R hR s)) (Set.Ici 0) :=
  let hcf := kacMeasureFlow_continuousOn hR hp0 hp1
  (Real.continuous_exp.comp (continuous_id.sub continuous_const)).continuousOn.smul
    (((kacTempBilinear R).continuous.comp_continuousOn hcf).clm_apply hcf)

theorem kacMeasureFlow_mild {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) : kacMeasureFlow p R hR t = Real.exp (-t) • kacInitMeasure p R hR +
      ∫ s in (0 : ℝ)..t, Real.exp (s - t) •
        kacTempBilinear R (kacMeasureFlow p R hR s) (kacMeasureFlow p R hR s) := by
  let μ := kacMeasureFlow p R hR
  have hclaim : ∀ n : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) ((n : ℝ) * hStep),
      μ t = Real.exp (-t) • kacInitMeasure p R hR +
        ∫ s in (0 : ℝ)..t, Real.exp (s - t) • kacTempBilinear R (μ s) (μ s) := by
    intro n; induction n with
    | zero => intro t ht; obtain rfl : t = 0 := le_antisymm (by simpa using ht.2) ht.1
              simp [μ, kacMeasureFlow_zero]
    | succ n ih =>
      intro t ht; rcases le_or_gt t ((n : ℝ) * hStep) with hle | hgt
      · exact ih t ⟨ht.1, hle⟩
      · let t₀ : ℝ := (n : ℝ) * hStep; let u : ℝ := t - t₀
        have ht0 : t₀ ∈ Set.Icc 0 (n * hStep) := ⟨mul_nonneg n.cast_nonneg hStep_pos.le, le_rfl⟩
        have hu : u ∈ Set.Icc (0 : ℝ) hStep :=
          ⟨sub_nonneg.mpr hgt.le, by have := ht.2; push_cast at this; linarith⟩
        have hinit_eq : (kacStepState p R hR hp0 hp1 n).1 = μ t₀ := by
          have h1 := kacMeasureFlow_eq_stepPath hR hp0 hp1 n (t := t₀)
            ⟨le_rfl, by push_cast; linarith [hStep_pos]⟩
          rw [show t₀ - (n : ℝ) * hStep = 0 by simp [t₀], Set.projIcc_left] at h1
          exact (kacLocalFlow R _ _ _).init_eq.symm.trans h1.symm
        rw [show μ t = kacStepPath p R hR hp0 hp1 n ⟨u, hu⟩ by
            rw [← Set.projIcc_of_mem hStep_pos.le hu]
            exact kacMeasureFlow_eq_stepPath hR hp0 hp1 n ⟨hgt.le, ht.2⟩,
          kacLocalFlow_eq R _ _ _ ⟨u, hu⟩]; rw (occs := .pos [1]) [hinit_eq]
        let F := fun s : ℝ ↦ Real.exp (s - t) • kacTempBilinear R (μ s) (μ s)
        have hF := continuousOn_kacFlowIntegrand hR hp0 hp1 t
        have hfirst : Real.exp (-u) • μ t₀ = Real.exp (-t) • kacInitMeasure p R hR +
            ∫ s in (0 : ℝ)..t₀, F s := by
          rw [ih t₀ ht0, smul_add, smul_smul, ← Real.exp_add,
            show -u + -t₀ = -t by simp [u]; ring, ← intervalIntegral.integral_smul]
          exact congrArg (_ + ·) (intervalIntegral.integral_congr fun s _ ↦ by
            rw [smul_smul, ← Real.exp_add, show -u + (s - t₀) = s - t by simp [u]])
        have hsecond : (∫ r in (0 : ℝ)..u, Real.exp (r - u) • kacTempBilinear R
              (kacStepPath p R hR hp0 hp1 n (Set.projIcc 0 hStep hStep_pos.le r))
              (kacStepPath p R hR hp0 hp1 n (Set.projIcc 0 hStep hStep_pos.le r))) =
            ∫ s in t₀..t, F s := by
          refine (intervalIntegral.integral_congr fun r hr ↦ ?_).trans
            ((intervalIntegral.integral_comp_add_left F t₀).trans (by simp [u]))
          rw [Set.uIcc_of_le hu.1] at hr
          have hμ := kacMeasureFlow_eq_stepPath hR hp0 hp1 n (t := t₀ + r)
            ⟨by linarith [hr.1], by linarith [hr.2, ht.2, show u = t - t₀ from rfl]⟩
          rw [show t₀ + r - (n : ℝ) * hStep = r by simp [t₀]] at hμ
          rw [← hμ, show r - u = t₀ + r - t by simp [u]; ring]
        rw [hfirst, hsecond, add_assoc, intervalIntegral.integral_add_adjacent_intervals
          ((hF.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht0.1)
          ((hF.mono (Set.Icc_subset_Ici_self.trans
            (Set.Ici_subset_Ici.mpr ht0.1))).intervalIntegrable_of_Icc hgt.le)]
  exact hclaim (Nat.floor (t / hStep) + 1) t ⟨ht, ((div_lt_iff₀ hStep_pos).mp
    (by rw [Nat.cast_add_one]; exact Nat.lt_floor_add_one (t / hStep))).le⟩

theorem kacMeasureFlow_lower_bound {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) : Real.exp (-t) • kacInitMeasure p R hR ≤ kacMeasureFlow p R hR t := by
  rw [kacMeasureFlow_mild hR hp0 hp1 ht, le_add_iff_nonneg_right, nonneg_iff_dual]
  intro φ hφ; rw [← evalTempCLM_apply, ← ContinuousLinearMap.intervalIntegral_comp_comm
    (evalTempCLM _ φ) (((continuousOn_kacFlowIntegrand hR hp0 hp1 t).mono
      Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc (μ := volume) ht)]
  refine intervalIntegral.integral_nonneg ht fun s hs ↦ ?_
  rw [map_smul, smul_eq_mul, evalTempCLM_apply]
  have hp := (kacMeasureFlow_prob hR hp0 hp1 hs.1).1
  exact mul_nonneg (Real.exp_pos _).le (nonneg_iff_dual.mp (kacTempBilinear_nonneg hp hp) φ hφ)

theorem kacMeasureFlow_hasDerivWithinAt {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) : HasDerivWithinAt (kacMeasureFlow p R hR) (kacTempBilinear R
      (kacMeasureFlow p R hR t) (kacMeasureFlow p R hR t) - kacMeasureFlow p R hR t)
      (Set.Ici 0) t := by
  let g := fun s : ℝ ↦ kacMeasureFlow p R hR (max s 0)
  have hg_cont : Continuous g := (kacMeasureFlow_continuousOn hR hp0 hp1).comp_continuous
    (continuous_id.max continuous_const) fun _ ↦ le_max_right _ _
  let h := fun s : ℝ ↦ Real.exp s • kacTempBilinear R (g s) (g s)
  have hh_cont : Continuous h :=
    Real.continuous_exp.smul (((kacTempBilinear R).continuous.comp hg_cont).clm_apply hg_cont)
  let G := fun u : ℝ ↦ kacInitMeasure p R hR + ∫ s in (0 : ℝ)..u, h s
  have hG_deriv : HasDerivAt G (h t) t := by
    simpa [G] using (intervalIntegral.integral_hasDerivAt_right (hh_cont.intervalIntegrable
      (μ := volume) 0 t) hh_cont.stronglyMeasurable.stronglyMeasurableAtFilter
      hh_cont.continuousAt).const_add (kacInitMeasure p R hR)
  have hF_eq {u : ℝ} (hu : 0 ≤ u) : Real.exp (-u) • G u = kacMeasureFlow p R hR u := by
    rw [kacMeasureFlow_mild hR hp0 hp1 hu]
    simp only [G, smul_add, ← intervalIntegral.integral_smul]
    exact congrArg (_ + ·) (intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le hu] at hs
      simp only [h, g, max_eq_left hs.1, smul_smul, ← Real.exp_add]; congr 2; ring)
  have hderiv_eq : Real.exp (-t) • h t + (Real.exp (-t) * -1) • G t = kacTempBilinear R
      (kacMeasureFlow p R hR t) (kacMeasureFlow p R hR t) - kacMeasureFlow p R hR t := by
    rw [mul_neg_one, neg_smul, hF_eq ht, sub_eq_add_neg]; congr 1
    simp [h, g, max_eq_left ht, smul_smul, ← Real.exp_add]
  exact ((hderiv_eq ▸ (hasDerivAt_neg t).exp.smul hG_deriv).hasDerivWithinAt).congr
    (fun u hu ↦ (hF_eq hu).symm) (hF_eq ht).symm

theorem kacMeasureFlow_hasDerivAt {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {t : ℝ} (ht : 0 < t) : HasDerivAt (kacMeasureFlow p R hR) (kacTempBilinear R
      (kacMeasureFlow p R hR t) (kacMeasureFlow p R hR t) - kacMeasureFlow p R hR t) t :=
  (kacMeasureFlow_hasDerivWithinAt hR hp0 hp1 ht.le).hasDerivAt (Ici_mem_nhds ht)

theorem kacMeasureFlow_contDiffOn {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ContDiffOn ℝ ∞ (kacMeasureFlow p R hR) (Set.Ici 0) := by
  rw [contDiffOn_infty]; intro n; induction n with
  | zero => exact contDiffOn_zero.mpr (kacMeasureFlow_continuousOn hR hp0 hp1)
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0)]
    refine ⟨fun t ht ↦ (kacMeasureFlow_hasDerivWithinAt hR hp0 hp1 ht).differentiableWithinAt,
      fun h ↦ by simp at h, ((((kacTempBilinear R).contDiff.comp_contDiffOn ih).clm_apply
        ih).sub ih).congr fun t ht ↦ (kacMeasureFlow_hasDerivWithinAt hR hp0 hp1 ht).derivWithin
        ((uniqueDiffOn_Ici 0) t ht)⟩

private theorem iteratedDerivWithin_clm_bilinear {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] E₃) {s : Set ℝ} (hs : UniqueDiffOn ℝ s) :
    ∀ (n : ℕ) {f : ℝ → E₁} {g : ℝ → E₂}, ContDiffOn ℝ ∞ f s → ContDiffOn ℝ ∞ g s → ∀ x ∈ s,
      iteratedDerivWithin n (fun y ↦ B (f y) (g y)) s x = ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) • B (iteratedDerivWithin i f s x) (iteratedDerivWithin (n - i) g s x)
  | 0, _, _, _, _, _, _ => by simp
  | n + 1, f, g, hf, hg, x, hx => by
    have hderiv : ∀ y ∈ s, derivWithin (fun z ↦ B (f z) (g z)) s y =
        B (derivWithin f s y) (g y) + B (f y) (derivWithin g s y) := fun y hy ↦
      ((B.hasFDerivAt.comp_hasDerivWithinAt y (hf.differentiableOn (by simp) y
        hy).hasDerivWithinAt).clm_apply (hg.differentiableOn (by simp) y
        hy).hasDerivWithinAt).derivWithin (hs y hy)
    have hf' := ((contDiffOn_infty_iff_derivWithin hs).mp hf).2
    have hg' := ((contDiffOn_infty_iff_derivWithin hs).mp hg).2
    have hB1 : ContDiffOn ℝ ∞ (fun y ↦ B (derivWithin f s y) (g y)) s :=
      (B.contDiff.comp_contDiffOn hf').clm_apply hg
    have hB2 : ContDiffOn ℝ ∞ (fun y ↦ B (f y) (derivWithin g s y)) s :=
      (B.contDiff.comp_contDiffOn hf).clm_apply hg'
    rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr hderiv hx,
      iteratedDerivWithin_fun_add hx hs ((hB1 x hx).of_le (by simp)) ((hB2 x hx).of_le (by simp)),
      iteratedDerivWithin_clm_bilinear B hs n hf' hg x hx,
      iteratedDerivWithin_clm_bilinear B hs n hf hg' x hx]
    let T (i : ℕ) := B (iteratedDerivWithin i f s x) (iteratedDerivWithin (n + 1 - i) g s x)
    have hshift1 : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) •
        B (iteratedDerivWithin i (derivWithin f s) s x) (iteratedDerivWithin (n - i) g s x)) =
        ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) • T (i + 1) := Finset.sum_congr rfl fun i _ ↦
      by simp only [T, ← iteratedDerivWithin_succ', show n + 1 - (i + 1) = n - i by omega]
    have hshift2 : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) •
        B (iteratedDerivWithin i f s x) (iteratedDerivWithin (n - i) (derivWithin g s) s x)) =
        ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) • T i := Finset.sum_congr rfl fun i hi ↦ by
      simp only [T, ← iteratedDerivWithin_succ', show n - i + 1 = n + 1 - i by
        have := Finset.mem_range.mp hi; omega]
    have hpad : (∑ i ∈ Finset.range n, (n.choose (i + 1) : ℝ) • T (i + 1)) =
        ∑ i ∈ Finset.range (n + 1), (n.choose (i + 1) : ℝ) • T (i + 1) := by
      rw [Finset.sum_range_succ]; simp
    rw [hshift1, hshift2, Finset.sum_range_succ' (fun i ↦ ((n + 1).choose i : ℝ) • T i),
      Finset.sum_range_succ' (fun i ↦ (n.choose i : ℝ) • T i), ← add_assoc, hpad,
      ← Finset.sum_add_distrib]
    congr 1; exacts [Finset.sum_congr rfl fun i _ ↦ by
      rw [Nat.choose_succ_succ', Nat.cast_add, add_smul], by simp]

theorem kacMeasureFlow_norm_iteratedDerivWithin_le {p R : ℝ} (hR : 1 ≤ R)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : ∀ (j : ℕ) {t : ℝ}, 0 ≤ t →
      ‖iteratedDerivWithin j (kacMeasureFlow p R hR) (Set.Ici 0) t‖ ≤
        (j.factorial : ℝ) * (2 : ℝ) ^ j := by
  let μ := kacMeasureFlow p R hR; let s := Set.Ici (0 : ℝ)
  intro j; induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro t ht; rcases j with _ | j
    · simp [(kacMeasureFlow_prob hR hp0 hp1 ht).2]
    · have hs := uniqueDiffOn_Ici (0 : ℝ); have hC := kacMeasureFlow_contDiffOn hR hp0 hp1
      have hderiv : Set.EqOn (derivWithin μ s) (fun u ↦ kacTempBilinear R (μ u) (μ u) - μ u) s :=
        fun u hu ↦ (kacMeasureFlow_hasDerivWithinAt hR hp0 hp1 hu).derivWithin (hs u hu)
      have hB_cont : ContDiffOn ℝ ∞ (fun u ↦ kacTempBilinear R (μ u) (μ u)) s :=
        ((kacTempBilinear R).contDiff.comp_contDiffOn hC).clm_apply hC
      rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr hderiv ht, ← Pi.sub_def,
        iteratedDerivWithin_sub ht hs ((hB_cont t ht).of_le (by simp))
          ((hC t ht).of_le (by simp)),
        iteratedDerivWithin_clm_bilinear (kacTempBilinear R) hs j hC hC t ht]
      let d (i : ℕ) := iteratedDerivWithin i μ s t
      have hsum_le : ‖∑ i ∈ Finset.range (j + 1),
            (j.choose i : ℝ) • kacTempBilinear R (d i) (d (j - i))‖ ≤
          ((j : ℝ) + 1) * ((j.factorial : ℝ) * (2 : ℝ) ^ j) := by
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦
          (j.factorial : ℝ) * (2 : ℝ) ^ j) fun i hi ↦ ?_).trans_eq
          (by simp [Finset.sum_const, nsmul_eq_mul]))
        have hij := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have h1 := ih i (by omega) ht; have h2 := ih (j - i) (by omega) ht
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
        refine (mul_le_mul_of_nonneg_left ((norm_kacTempBilinear_le R _ _).trans
          (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))) (Nat.cast_nonneg _)).trans_eq ?_
        have hc : (j.choose i : ℝ) * i.factorial * (j - i).factorial = j.factorial := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hij
        rw [mul_mul_mul_comm, ← mul_assoc (j.choose i : ℝ), ← mul_assoc (j.choose i : ℝ), hc,
          ← pow_add, Nat.add_sub_cancel' hij]
      refine (norm_sub_le _ (d j)).trans
        ((add_le_add hsum_le (ih j (Nat.lt_succ_self j) ht)).trans ?_)
      rw [Nat.factorial_succ, pow_succ]; push_cast
      nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j),
        (by positivity : (0 : ℝ) ≤ (j.factorial : ℝ) * 2 ^ j)]

theorem kacMeasureFlow_iteratedDerivWithin_bound {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) : ∃ C : ℕ → ℝ, ∀ (j : ℕ) {t : ℝ}, 0 ≤ t →
      ‖iteratedDerivWithin j (kacMeasureFlow p R hR) (Set.Ici 0) t‖ ≤ C j :=
  ⟨fun j ↦ (j.factorial : ℝ) * (2 : ℝ) ^ j, kacMeasureFlow_norm_iteratedDerivWithin_le hR hp0 hp1⟩

/-- Pairing a `ContDiffOn ℝ ∞` path in `RadonSignedMeasure K` with `evalTempCLM K φ` commutes
with `iteratedDerivWithin` on `Set.Ici 0`. -/
theorem evalTempCLM_iteratedDerivWithin {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (φ : C(K, ℝ))
    {μ : ℝ → RadonSignedMeasure K} (hμ : ContDiffOn ℝ ∞ μ (Set.Ici 0)) :
    ∀ (j : ℕ) {t : ℝ}, 0 ≤ t →
      iteratedDerivWithin j (fun s ↦ (μ s).toContinuousMapDual φ) (Set.Ici 0) t =
        (iteratedDerivWithin j μ (Set.Ici 0) t).toContinuousMapDual φ
  | 0, _, _ => by simp
  | j + 1, t, ht => by
    have hs := uniqueDiffOn_Ici (0 : ℝ)
    have heq : Set.EqOn (iteratedDerivWithin j (fun s ↦ (μ s).toContinuousMapDual φ) (Set.Ici 0))
        (fun s ↦ evalTempCLM K φ (iteratedDerivWithin j μ (Set.Ici 0) s)) (Set.Ici 0) :=
      fun _ hs' ↦ evalTempCLM_iteratedDerivWithin φ hμ j hs'
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ, derivWithin_congr heq (heq ht)]
    exact ((evalTempCLM K φ).hasFDerivAt.comp_hasDerivWithinAt t
      ((hμ.differentiableOn_iteratedDerivWithin (WithTop.coe_lt_coe.mpr
        (ENat.natCast_lt_top j)) hs) t ht).hasDerivWithinAt).derivWithin (hs t ht)

end Papers.arxiv_2609_06290
