module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim N. Demchenko, "Asymptotic properties
   of solutions to the characteristic problem for the ultrahyperbolic equation",
   arXiv:2605.05839, https://arxiv.org/abs/2605.05839. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_05839.CharProblemPairing

import Papers.arxiv_2605_05839.CharProblemExistence
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-!
# Uniqueness and Well-Posedness of the Characteristic Problem

This module proves uniqueness and $L^2$-norm conservation for any continuous
$L^2(\mathbb{R}^{N+1})$-valued solution to the distributional characteristic ultrahyperbolic
problem (1.1)–(1.2) from `arXiv:2605.05839`.

## Main declarations

- `Papers.arxiv_2605_05839.eq_charProblemSol_of_isCharProblemSolution`: any solution $v$ of
  `IsCharProblemSolution v₀ v` equals `charProblemSol v₀`.
- `Papers.arxiv_2605_05839.norm_isCharProblemSolution`: $L^2$-norm conservation
  $\|v(t)\|_{L^2} = \|v_0\|_{L^2}$ for every solution $v$.

## Source correspondence

- `char-asymp-engout.tex` (`arXiv:2605.05839`):
  - Well-posedness, uniqueness, and $L^2$-norm conservation (lines 74–106).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_05839

open Complex Filter Function InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal FourierTransform LineDeriv NNReal
  RealInnerProductSpace SchwartzMap Topology

/-! ### Difference solution and separated product test functions -/

private theorem isCharProblemSolution_sub {d n : ℕ}
    {v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n))}
    {v₁ v₂ : ℝ → Lp ℂ 2 (volume : Measure (InitSpace d n))}
    (hv₁ : IsCharProblemSolution v₀ v₁) (hv₂ : IsCharProblemSolution v₀ v₂) :
    IsCharProblemSolution 0 (fun t ↦ v₁ t - v₂ t) := by
  refine ⟨hv₁.continuous_sol.sub hv₂.continuous_sol, by simp [hv₁.init_eq, hv₂.init_eq], ?_⟩
  obtain ⟨T₁, hT₁, hode₁⟩ := hv₁.exists_dist_pde
  obtain ⟨T₂, hT₂, hode₂⟩ := hv₂.exists_dist_pde
  refine ⟨T₁ - T₂, fun φ ↦ ?_, ?_⟩
  · rw [sub_apply, hT₁ φ, hT₂ φ]
    simp only [curveCharPairing_def]
    have hsub_in (t : ℝ) :
        ∫ w : InitSpace d n, (φ (mkChar t w) : ℂ) * (v₁ t - v₂ t) w =
          (∫ w : InitSpace d n, (φ (mkChar t w) : ℂ) * v₁ t w) -
            (∫ w : InitSpace d n, (φ (mkChar t w) : ℂ) * v₂ t w) := by
      have hae : (fun w ↦ (φ (mkChar t w) : ℂ) * (v₁ t - v₂ t) w) =ᵐ[volume]
          fun w ↦ (φ (mkChar t w) : ℂ) * v₁ t w - (φ (mkChar t w) : ℂ) * v₂ t w := by
        filter_upwards [Lp.coeFn_sub (v₁ t) (v₂ t)] with w hw
        rw [hw, Pi.sub_apply, mul_sub]
      rw [integral_congr_ae hae,
        integral_sub (integrable_slice_test_mul_Lp φ (v₁ t) t)
          (integrable_slice_test_mul_Lp φ (v₂ t) t)]
    simp_rw [hsub_in]
    exact (integral_sub (integrable_charT_slice_mul_Lp v₁ hv₁.continuous_sol φ)
      (integrable_charT_slice_mul_Lp v₂ hv₂.continuous_sol φ)).symm
  · ext φ
    have h1 := congrArg (fun S : 𝓓'((⊤ : Opens (CharSpacetime d n)), ℂ) ↦ S φ) hode₁
    have h2 := congrArg (fun S : 𝓓'((⊤ : Opens (CharSpacetime d n)), ℂ) ↦ S φ) hode₂
    simp only [ultrahyperbolicCharOp_def, sub_apply, add_apply, sum_apply,
      Distribution.lineDerivOp_apply_apply, map_neg, neg_neg, zero_apply] at h1 h2 ⊢
    calc (T₁ (∂_{basisCharS d n} (∂_{basisCharT d n} φ)) -
            T₂ (∂_{basisCharS d n} (∂_{basisCharT d n} φ))) +
          ∑ i : Fin d, (T₁ (∂_{basisCharBarX n i} (∂_{basisCharBarX n i} φ)) -
            T₂ (∂_{basisCharBarX n i} (∂_{basisCharBarX n i} φ))) -
          ∑ j : Fin n, (T₁ (∂_{basisCharBarY d j} (∂_{basisCharBarY d j} φ)) -
            T₂ (∂_{basisCharBarY d j} (∂_{basisCharBarY d j} φ)))
        = (T₁ (∂_{basisCharS d n} (∂_{basisCharT d n} φ)) +
            ∑ i : Fin d, T₁ (∂_{basisCharBarX n i} (∂_{basisCharBarX n i} φ)) -
            ∑ j : Fin n, T₁ (∂_{basisCharBarY d j} (∂_{basisCharBarY d j} φ))) -
          (T₂ (∂_{basisCharS d n} (∂_{basisCharT d n} φ)) +
            ∑ i : Fin d, T₂ (∂_{basisCharBarX n i} (∂_{basisCharBarX n i} φ)) -
            ∑ j : Fin n, T₂ (∂_{basisCharBarY d j} (∂_{basisCharBarY d j} φ))) := by
            simp only [Finset.sum_sub_distrib]; abel
      _ = 0 - 0 := by rw [h1, h2]
      _ = 0 := sub_zero 0

private def charTCLM (d n : ℕ) : CharSpacetime d n →L[ℝ] ℝ :=
  { toFun := charT
    map_add' := charT_add
    map_smul' := charT_smul
    cont := by
      rw [show charT (d := d) (n := n) = fun q ↦ q.ofLp (Fin.castAdd (d + n) 0) from
        funext charT_def]
      exact (continuous_apply _).comp (PiLp.continuous_ofLp 2 _) }

private def charSliceCLM (d n : ℕ) : CharSpacetime d n →L[ℝ] InitSpace d n :=
  { toFun := charSlice
    map_add' := charSlice_add
    map_smul' := charSlice_smul
    cont := by
      have heq : (charSlice (d := d) (n := n)) =
          fun q ↦ ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (InitSpace d n))
            ((mkCharLIE d n).symm q)).2 := by
        ext q; simp only [mkCharLIE_symm_apply]; rfl
      rw [heq]
      exact continuous_snd.comp
        ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (InitSpace d n)).continuous.comp
          (mkCharLIE d n).symm.continuous) }

private def testProdChar {d n : ℕ} (ψ : 𝓓((⊤ : Opens ℝ), ℝ))
    (η : 𝓓((⊤ : Opens (InitSpace d n)), ℝ)) : 𝓓((⊤ : Opens (CharSpacetime d n)), ℝ) where
  toFun q := ψ (charT q) * η (charSlice q)
  contDiff' :=
    (ψ.contDiff.comp (charTCLM d n).contDiff).mul (η.contDiff.comp (charSliceCLM d n).contDiff)
  hasCompactSupport' := by
    obtain ⟨R₁, hR₁⟩ := ψ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℝ)
    obtain ⟨R₂, hR₂⟩ :=
      η.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : InitSpace d n)
    let R : ℝ := Real.sqrt (R₁ ^ 2 + R₂ ^ 2)
    refine HasCompactSupport.intro (isCompact_closedBall (0 : CharSpacetime d n) R) fun q hq ↦ ?_
    rw [mem_closedBall_zero_iff, not_le] at hq
    have hsq : R₁ ^ 2 + R₂ ^ 2 < charT q ^ 2 + ‖charSlice q‖ ^ 2 := by
      rw [← norm_sq_charSpacetime_eq]
      calc R₁ ^ 2 + R₂ ^ 2 = R ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ < ‖q‖ ^ 2 := pow_lt_pow_left₀ hq (Real.sqrt_nonneg _) two_ne_zero
    by_cases h1 : R₁ < |charT q|
    · have hnotin : charT q ∉ tsupport (ψ : ℝ → ℝ) := fun hm ↦ by
        have hle := mem_closedBall_zero_iff.mp (hR₁ hm)
        rw [Real.norm_eq_abs] at hle; linarith
      simp [image_eq_zero_of_notMem_tsupport hnotin]
    · push Not at h1
      have h2 : R₂ < ‖charSlice q‖ := by
        have ht2 : charT q ^ 2 ≤ R₁ ^ 2 := by
          rw [← sq_abs (charT q)]
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        have hs2 : R₂ ^ 2 < ‖charSlice q‖ ^ 2 := by linarith
        nlinarith [norm_nonneg (charSlice q)]
      have hnotin : charSlice q ∉ tsupport (η : InitSpace d n → ℝ) := fun hm ↦ by
        have hle := mem_closedBall_zero_iff.mp (hR₂ hm)
        linarith
      simp [image_eq_zero_of_notMem_tsupport hnotin]
  tsupport_subset' := subset_univ _

private theorem testProdChar_mkChar {d n : ℕ} (ψ : 𝓓((⊤ : Opens ℝ), ℝ))
    (η : 𝓓((⊤ : Opens (InitSpace d n)), ℝ)) (t : ℝ) (w : InitSpace d n) :
    testProdChar ψ η (mkChar t w) = ψ t * η w := by
  change ψ (charT (mkChar t w)) * η (charSlice (mkChar t w)) = ψ t * η w
  simp

private theorem lineDerivOp_testProdChar_T {d n : ℕ} (ψ : 𝓓((⊤ : Opens ℝ), ℝ))
    (η : 𝓓((⊤ : Opens (InitSpace d n)), ℝ)) :
    ∂_{basisCharT d n} (testProdChar ψ η) = testProdChar (∂_{(1 : ℝ)} ψ) η := by
  ext q
  rw [TestFunction.lineDerivOp_apply_eq_fderiv]
  have hT : HasFDerivAt (charT (d := d) (n := n)) (charTCLM d n) q := (charTCLM d n).hasFDerivAt
  have hS : HasFDerivAt (charSlice (d := d) (n := n)) (charSliceCLM d n) q :=
    (charSliceCLM d n).hasFDerivAt
  have hψ : HasFDerivAt (ψ : ℝ → ℝ) (fderiv ℝ (ψ : ℝ → ℝ) (charT q)) (charT q) :=
    (ψ.contDiff.differentiable (by simp) _).hasFDerivAt
  have hη : HasFDerivAt (η : InitSpace d n → ℝ)
      (fderiv ℝ (η : InitSpace d n → ℝ) (charSlice q)) (charSlice q) :=
    (η.contDiff.differentiable (by simp) _).hasFDerivAt
  have hmul := (hψ.comp q hT).mul (hη.comp q hS)
  have heq : (testProdChar ψ η : CharSpacetime d n → ℝ) = (⇑ψ ∘ charT) * (⇑η ∘ charSlice) := rfl
  have hbT_t : charT (basisCharT d n) = 1 := by simp [charT_def, basisCharT_def]
  have hbT_s : charSlice (basisCharT d n) = 0 := by
    have h0 : basisCharT d n = mkChar 1 (0 : InitSpace d n) :=
      ((mkChar_zero_eq_smul_basisCharT 1).trans (one_smul _ _)).symm
    rw [h0, charSlice_mkChar]
  have hL : fderiv ℝ (testProdChar ψ η : CharSpacetime d n → ℝ) q (basisCharT d n) =
      fderiv ℝ (ψ : ℝ → ℝ) (charT q) 1 * η (charSlice q) := by
    rw [heq, hmul.fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
      charTCLM, charSliceCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      hbT_t, hbT_s, map_zero, mul_zero, zero_add]
    ring
  have hR : testProdChar (∂_{(1 : ℝ)} ψ) η q =
      fderiv ℝ (ψ : ℝ → ℝ) (charT q) 1 * η (charSlice q) := by
    change (∂_{(1 : ℝ)} ψ) (charT q) * η (charSlice q) = _
    rw [TestFunction.lineDerivOp_apply_eq_fderiv]
  exact hL.trans hR.symm

private theorem lineDerivOp_testProdChar_slice {d n : ℕ} (ψ : 𝓓((⊤ : Opens ℝ), ℝ))
    (η : 𝓓((⊤ : Opens (InitSpace d n)), ℝ)) (v : InitSpace d n) :
    ∂_{mkChar 0 v} (testProdChar ψ η) = testProdChar ψ (∂_{v} η) := by
  ext q
  rw [TestFunction.lineDerivOp_apply_eq_fderiv]
  have hT : HasFDerivAt (charT (d := d) (n := n)) (charTCLM d n) q := (charTCLM d n).hasFDerivAt
  have hS : HasFDerivAt (charSlice (d := d) (n := n)) (charSliceCLM d n) q :=
    (charSliceCLM d n).hasFDerivAt
  have hψ : HasFDerivAt (ψ : ℝ → ℝ) (fderiv ℝ (ψ : ℝ → ℝ) (charT q)) (charT q) :=
    (ψ.contDiff.differentiable (by simp) _).hasFDerivAt
  have hη : HasFDerivAt (η : InitSpace d n → ℝ)
      (fderiv ℝ (η : InitSpace d n → ℝ) (charSlice q)) (charSlice q) :=
    (η.contDiff.differentiable (by simp) _).hasFDerivAt
  have hmul := (hψ.comp q hT).mul (hη.comp q hS)
  have heq : (testProdChar ψ η : CharSpacetime d n → ℝ) = (⇑ψ ∘ charT) * (⇑η ∘ charSlice) := rfl
  have hL : fderiv ℝ (testProdChar ψ η : CharSpacetime d n → ℝ) q (mkChar 0 v) =
      ψ (charT q) * fderiv ℝ (η : InitSpace d n → ℝ) (charSlice q) v := by
    rw [heq, hmul.fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
      charTCLM, charSliceCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      charT_mkChar, charSlice_mkChar, map_zero, mul_zero, add_zero]
  have hR : testProdChar ψ (∂_{v} η) q =
      ψ (charT q) * fderiv ℝ (η : InitSpace d n → ℝ) (charSlice q) v := by
    change ψ (charT q) * (∂_{v} η) (charSlice q) = _
    rw [TestFunction.lineDerivOp_apply_eq_fderiv]
  exact hL.trans hR.symm

/-! ### Schwartz weak PDE form on Fourier side -/

private def initVecS (d n : ℕ) : InitSpace d n := mkInit 1 (0 : BarX d) (0 : BarY n)

private def initVecX {d : ℕ} (n : ℕ) (i : Fin d) : InitSpace d n :=
  mkInit 0 (EuclideanSpace.single i 1) (0 : BarY n)

private def initVecY (d : ℕ) {n : ℕ} (j : Fin n) : InitSpace d n :=
  mkInit 0 (0 : BarX d) (EuclideanSpace.single j 1)

private def diffOpS {d n : ℕ} :
    𝓢(InitSpace d n, ℂ) →L[ℝ] Lp ℂ 2 (volume : Measure (InitSpace d n)) :=
  let conjOp := Complex.conjCLE.toContinuousLinearMap
  (SchwartzMap.toLpCLM ℝ ℂ 2 volume) ∘L
    (SchwartzMap.postcompCLM conjOp) ∘L
    ((FourierTransform.fourierInvCLM ℂ 𝓢(InitSpace d n, ℂ)).restrictScalars ℝ) ∘L
    ((LineDeriv.lineDerivOpCLM ℂ 𝓢(InitSpace d n, ℂ) (initVecS d n)).restrictScalars ℝ)

private def diffOpWave {d n : ℕ} :
    𝓢(InitSpace d n, ℂ) →L[ℝ] Lp ℂ 2 (volume : Measure (InitSpace d n)) :=
  let conjOp := Complex.conjCLE.toContinuousLinearMap
  let lapX : 𝓢(InitSpace d n, ℂ) →L[ℂ] 𝓢(InitSpace d n, ℂ) :=
    ∑ i : Fin d, (LineDeriv.lineDerivOpCLM ℂ 𝓢(InitSpace d n, ℂ) (initVecX n i)) ∘L
      (LineDeriv.lineDerivOpCLM ℂ 𝓢(InitSpace d n, ℂ) (initVecX n i))
  let lapY : 𝓢(InitSpace d n, ℂ) →L[ℂ] 𝓢(InitSpace d n, ℂ) :=
    ∑ j : Fin n, (LineDeriv.lineDerivOpCLM ℂ 𝓢(InitSpace d n, ℂ) (initVecY d j)) ∘L
      (LineDeriv.lineDerivOpCLM ℂ 𝓢(InitSpace d n, ℂ) (initVecY d j))
  (SchwartzMap.toLpCLM ℝ ℂ 2 volume) ∘L
    (SchwartzMap.postcompCLM conjOp) ∘L
    ((FourierTransform.fourierInvCLM ℂ 𝓢(InitSpace d n, ℂ)).restrictScalars ℝ) ∘L
    ((lapX - lapY).restrictScalars ℝ)

private theorem diffOpS_inner_eq {d n : ℕ}
    (f : 𝓢(InitSpace d n, ℂ)) (g : Lp ℂ 2 (volume : Measure (InitSpace d n))) :
    ⟪diffOpS f, g⟫_ℂ = ∫ w : InitSpace d n, 𝓕⁻ (∂_{initVecS d n} f) w * g w := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  let h : 𝓢(InitSpace d n, ℂ) := 𝓕⁻ (∂_{initVecS d n} f)
  let hc : 𝓢(InitSpace d n, ℂ) := h.postcompCLM Complex.conjCLE.toContinuousLinearMap
  have heq : diffOpS f = hc.toLp 2 := by
    simp only [diffOpS, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', FourierTransform.fourierInvCLM_apply,
      LineDeriv.lineDerivOpCLM_apply, SchwartzMap.toLpCLM_apply]
    rfl
  rw [heq]
  filter_upwards [SchwartzMap.coeFn_toLp hc 2 (μ := volume)] with w hw
  have hw' : (hc.toLp 2 (volume : Measure (InitSpace d n))) w = starRingEnd ℂ (h w) := hw
  rw [hw', RCLike.inner_apply, Complex.conj_conj, mul_comm]

private theorem diffOpWave_inner_eq {d n : ℕ}
    (f : 𝓢(InitSpace d n, ℂ)) (g : Lp ℂ 2 (volume : Measure (InitSpace d n))) :
    ⟪diffOpWave f, g⟫_ℂ =
      ∫ w : InitSpace d n,
        𝓕⁻ ((∑ i : Fin d, ∂_{initVecX n i} (∂_{initVecX n i} f)) -
          (∑ j : Fin n, ∂_{initVecY d j} (∂_{initVecY d j} f))) w * g w := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  let h : 𝓢(InitSpace d n, ℂ) :=
    𝓕⁻ ((∑ i : Fin d, ∂_{initVecX n i} (∂_{initVecX n i} f)) -
      (∑ j : Fin n, ∂_{initVecY d j} (∂_{initVecY d j} f)))
  let hc : 𝓢(InitSpace d n, ℂ) := h.postcompCLM Complex.conjCLE.toContinuousLinearMap
  have heq : diffOpWave f = hc.toLp 2 := by
    simp only [diffOpWave, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', sub_apply, sum_apply,
      FourierTransform.fourierInvCLM_apply, LineDeriv.lineDerivOpCLM_apply,
      SchwartzMap.toLpCLM_apply]
    rfl
  rw [heq]
  filter_upwards [SchwartzMap.coeFn_toLp hc 2 (μ := volume)] with w hw
  have hw' : (hc.toLp 2 (volume : Measure (InitSpace d n))) w = starRingEnd ℂ (h w) := hw
  rw [hw', RCLike.inner_apply, Complex.conj_conj, mul_comm]

private def waveOpTest {d n : ℕ} (η : 𝓓((⊤ : Opens (InitSpace d n)), ℝ)) :
    𝓓((⊤ : Opens (InitSpace d n)), ℝ) :=
  (∑ i : Fin d, ∂_{initVecX n i} (∂_{initVecX n i} η)) -
    (∑ j : Fin n, ∂_{initVecY d j} (∂_{initVecY d j} η))

private theorem toSchwartzComplexCLM_waveOpTest {d n : ℕ}
    (η : 𝓓((⊤ : Opens (InitSpace d n)), ℝ)) :
    (∑ i : Fin d, ∂_{initVecX n i} (∂_{initVecX n i} (toSchwartzComplexCLM η))) -
      (∑ j : Fin n, ∂_{initVecY d j} (∂_{initVecY d j} (toSchwartzComplexCLM η))) =
    toSchwartzComplexCLM (waveOpTest η) := by
  dsimp [waveOpTest]
  rw [map_sub, map_sum, map_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ ?_ <;>
    simp only [toSchwartzComplexCLM_lineDerivOp]

private theorem testFunc_charWave_integral_eq_zero {d n : ℕ}
    {u : ℝ → Lp ℂ 2 (volume : Measure (InitSpace d n))} (hu : IsCharProblemSolution 0 u)
    (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) (ηr : 𝓓((⊤ : Opens (InitSpace d n)), ℝ)) :
    ∫ t : ℝ, ((deriv (ψ : ℝ → ℝ) t : ℝ) : ℂ) *
        (∫ w : InitSpace d n, ((∂_{initVecS d n} ηr) w : ℂ) * u t w) +
      (ψ t : ℂ) * (∫ w : InitSpace d n, (waveOpTest ηr w : ℂ) * u t w) = 0 := by
  obtain ⟨T, hT, hode⟩ := hu.exists_dist_pde
  have heval := congrArg (fun S ↦ S (testProdChar ψ ηr)) hode
  rw [zero_apply, ultrahyperbolicCharOp_def] at heval
  simp only [sub_apply, add_apply, sum_apply, Distribution.lineDerivOp_apply_apply,
    map_neg, neg_neg] at heval
  simp only [hT, curveCharPairing_def] at heval
  have hts : ∂_{basisCharS d n} (∂_{basisCharT d n} (testProdChar ψ ηr)) =
      testProdChar (∂_{(1 : ℝ)} ψ) (∂_{initVecS d n} ηr) := by
    rw [lineDerivOp_testProdChar_T, basisCharS_eq_mkChar, lineDerivOp_testProdChar_slice]; rfl
  have hx2 (i : Fin d) : ∂_{basisCharBarX n i} (∂_{basisCharBarX n i} (testProdChar ψ ηr)) =
      testProdChar ψ (∂_{initVecX n i} (∂_{initVecX n i} ηr)) := by
    rw [basisCharBarX_eq_mkChar i, lineDerivOp_testProdChar_slice,
      lineDerivOp_testProdChar_slice]
    rfl
  have hy2 (j : Fin n) : ∂_{basisCharBarY d j} (∂_{basisCharBarY d j} (testProdChar ψ ηr)) =
      testProdChar ψ (∂_{initVecY d j} (∂_{initVecY d j} ηr)) := by
    rw [basisCharBarY_eq_mkChar j, lineDerivOp_testProdChar_slice,
      lineDerivOp_testProdChar_slice]
    rfl
  rw [hts] at heval
  simp_rw [hx2, hy2, testProdChar_mkChar] at heval
  have hint_t (f : 𝓓((⊤ : Opens ℝ), ℝ)) (g : 𝓓((⊤ : Opens (InitSpace d n)), ℝ)) :
      Integrable (fun t : ℝ ↦ (f t : ℂ) * ∫ w : InitSpace d n, (g w : ℂ) * u t w) := by
    have heq : (fun t : ℝ ↦ (f t : ℂ) * ∫ w : InitSpace d n, (g w : ℂ) * u t w) =
        fun t ↦ ∫ w : InitSpace d n, ((testProdChar f g (mkChar t w) : ℝ) : ℂ) * u t w := by
      ext t
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
      dsimp only
      rw [testProdChar_mkChar]; push_cast; ring
    rw [heq]
    exact integrable_charT_slice_mul_Lp u hu.continuous_sol (testProdChar f g)
  have hint_w (g : 𝓓((⊤ : Opens (InitSpace d n)), ℝ)) (t : ℝ) :
      Integrable (fun w : InitSpace d n ↦ (g w : ℂ) * u t w) := by
    let gs : 𝓢(InitSpace d n, ℂ) := toSchwartzComplexCLM g
    have hmem : MemLp (fun w : InitSpace d n ↦ (g w : ℂ)) 2 volume :=
      (gs.memLp 2 volume).ae_eq (Eventually.of_forall fun w ↦ toSchwartzComplexCLM_apply g w)
    exact hmem.integrable_mul (Lp.memLp (u t))
  have h_pull (f : 𝓓((⊤ : Opens ℝ), ℝ)) (g : 𝓓((⊤ : Opens (InitSpace d n)), ℝ)) :
      (∫ t : ℝ, ∫ w : InitSpace d n, ((f t * g w : ℝ) : ℂ) * u t w) =
        ∫ t : ℝ, (f t : ℂ) * ∫ w : InitSpace d n, (g w : ℂ) * u t w := by
    congr 1 with t
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    dsimp only
    push_cast; ring
  have hsumX :
      (∑ i : Fin d, ∫ t : ℝ, ∫ w : InitSpace d n,
          ((ψ t * (∂_{initVecX n i} (∂_{initVecX n i} ηr)) w : ℝ) : ℂ) * u t w) =
        ∑ i : Fin d, ∫ t : ℝ, (ψ t : ℂ) * ∫ w : InitSpace d n,
          (((∂_{initVecX n i} (∂_{initVecX n i} ηr)) w : ℝ) : ℂ) * u t w :=
    Finset.sum_congr rfl fun i _ ↦ h_pull ψ (∂_{initVecX n i} (∂_{initVecX n i} ηr))
  have hsumY :
      (∑ j : Fin n, ∫ t : ℝ, ∫ w : InitSpace d n,
          ((ψ t * (∂_{initVecY d j} (∂_{initVecY d j} ηr)) w : ℝ) : ℂ) * u t w) =
        ∑ j : Fin n, ∫ t : ℝ, (ψ t : ℂ) * ∫ w : InitSpace d n,
          (((∂_{initVecY d j} (∂_{initVecY d j} ηr)) w : ℝ) : ℂ) * u t w :=
    Finset.sum_congr rfl fun j _ ↦ h_pull ψ (∂_{initVecY d j} (∂_{initVecY d j} ηr))
  have h_comb :
      Integrable (fun t : ℝ ↦
        ((∂_{(1 : ℝ)} ψ t : ℝ) : ℂ) *
            (∫ w : InitSpace d n, ((∂_{initVecS d n} ηr) w : ℂ) * u t w) +
          ∑ i : Fin d, (ψ t : ℂ) * ∫ w : InitSpace d n,
            (((∂_{initVecX n i} (∂_{initVecX n i} ηr)) w : ℝ) : ℂ) * u t w) volume :=
    (hint_t (∂_{(1 : ℝ)} ψ) (∂_{initVecS d n} ηr)).add
      (integrable_finsetSum (Finset.univ : Finset (Fin d)) fun i _ ↦
        hint_t ψ (∂_{initVecX n i} (∂_{initVecX n i} ηr)))
  have h_add :
      (∫ t : ℝ, ((∂_{(1 : ℝ)} ψ t : ℝ) : ℂ) *
          ∫ w : InitSpace d n, ((∂_{initVecS d n} ηr) w : ℂ) * u t w) +
        (∫ t : ℝ, ∑ i : Fin d, (ψ t : ℂ) * ∫ w : InitSpace d n,
          (((∂_{initVecX n i} (∂_{initVecX n i} ηr)) w : ℝ) : ℂ) * u t w) =
      ∫ t : ℝ, ((∂_{(1 : ℝ)} ψ t : ℝ) : ℂ) *
          (∫ w : InitSpace d n, ((∂_{initVecS d n} ηr) w : ℂ) * u t w) +
        ∑ i : Fin d, (ψ t : ℂ) * ∫ w : InitSpace d n,
          (((∂_{initVecX n i} (∂_{initVecX n i} ηr)) w : ℝ) : ℂ) * u t w := by
    simpa only [Pi.add_apply] using
      (integral_add (hint_t (∂_{(1 : ℝ)} ψ) (∂_{initVecS d n} ηr))
        (integrable_finsetSum (Finset.univ : Finset (Fin d)) fun i _ ↦
          hint_t ψ (∂_{initVecX n i} (∂_{initVecX n i} ηr)))).symm
  have h_sub :
      (∫ t : ℝ, ((∂_{(1 : ℝ)} ψ t : ℝ) : ℂ) *
          (∫ w : InitSpace d n, ((∂_{initVecS d n} ηr) w : ℂ) * u t w) +
        ∑ i : Fin d, (ψ t : ℂ) * ∫ w : InitSpace d n,
          (((∂_{initVecX n i} (∂_{initVecX n i} ηr)) w : ℝ) : ℂ) * u t w) -
        (∫ t : ℝ, ∑ j : Fin n, (ψ t : ℂ) * ∫ w : InitSpace d n,
          (((∂_{initVecY d j} (∂_{initVecY d j} ηr)) w : ℝ) : ℂ) * u t w) =
      ∫ t : ℝ, (((∂_{(1 : ℝ)} ψ t : ℝ) : ℂ) *
          (∫ w : InitSpace d n, ((∂_{initVecS d n} ηr) w : ℂ) * u t w) +
        ∑ i : Fin d, (ψ t : ℂ) * ∫ w : InitSpace d n,
          (((∂_{initVecX n i} (∂_{initVecX n i} ηr)) w : ℝ) : ℂ) * u t w) -
        ∑ j : Fin n, (ψ t : ℂ) * ∫ w : InitSpace d n,
          (((∂_{initVecY d j} (∂_{initVecY d j} ηr)) w : ℝ) : ℂ) * u t w := by
    simpa only [Pi.sub_apply] using
      (integral_sub h_comb (integrable_finsetSum (Finset.univ : Finset (Fin n)) fun j _ ↦
        hint_t ψ (∂_{initVecY d j} (∂_{initVecY d j} ηr)))).symm
  have heq_main :
      (∫ t : ℝ, ((deriv (ψ : ℝ → ℝ) t : ℝ) : ℂ) *
          (∫ w : InitSpace d n, ((∂_{initVecS d n} ηr) w : ℂ) * u t w) +
        (ψ t : ℂ) * (∫ w : InitSpace d n, (waveOpTest ηr w : ℂ) * u t w)) =
      (∫ t : ℝ, ∫ w : InitSpace d n,
          ((∂_{(1 : ℝ)} ψ t * (∂_{initVecS d n} ηr) w : ℝ) : ℂ) * u t w) +
        (∑ i : Fin d, ∫ t : ℝ, ∫ w : InitSpace d n,
          ((ψ t * (∂_{initVecX n i} (∂_{initVecX n i} ηr)) w : ℝ) : ℂ) * u t w) -
        (∑ j : Fin n, ∫ t : ℝ, ∫ w : InitSpace d n,
          ((ψ t * (∂_{initVecY d j} (∂_{initVecY d j} ηr)) w : ℝ) : ℂ) * u t w) := by
    rw [h_pull (∂_{(1 : ℝ)} ψ), hsumX, hsumY,
      ← integral_finsetSum (Finset.univ : Finset (Fin d)) fun i _ ↦
        hint_t ψ (∂_{initVecX n i} (∂_{initVecX n i} ηr)),
      ← integral_finsetSum (Finset.univ : Finset (Fin n)) fun j _ ↦
        hint_t ψ (∂_{initVecY d j} (∂_{initVecY d j} ηr)),
      h_add, h_sub]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    simp only [TestFunction.lineDerivOp_one_apply_eq_deriv]
    have hint_sub :
        ∫ w : InitSpace d n, (waveOpTest ηr w : ℂ) * u t w =
        (∑ i : Fin d, ∫ w : InitSpace d n,
          (((∂_{initVecX n i} (∂_{initVecX n i} ηr)) w : ℝ) : ℂ) * u t w) -
        (∑ j : Fin n, ∫ w : InitSpace d n,
          (((∂_{initVecY d j} (∂_{initVecY d j} ηr)) w : ℝ) : ℂ) * u t w) := by
      rw [← integral_finsetSum (Finset.univ : Finset (Fin d)) fun i _ ↦ hint_w _ t,
        ← integral_finsetSum (Finset.univ : Finset (Fin n)) fun j _ ↦ hint_w _ t,
        ← integral_sub (integrable_finsetSum _ fun i _ ↦ hint_w _ t)
          (integrable_finsetSum _ fun j _ ↦ hint_w _ t)]
      refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
      dsimp only [waveOpTest]
      simp only [sub_apply, sum_apply, Complex.ofReal_sub, Complex.ofReal_sum, sub_mul,
        Finset.sum_mul]
    rw [hint_sub, mul_sub, Finset.mul_sum, Finset.mul_sum]
    ring
  rw [heq_main]
  exact heval

private def charWavePairing {d n : ℕ} (u : ℝ → Lp ℂ 2 (volume : Measure (InitSpace d n)))
    (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) (f : 𝓢(InitSpace d n, ℂ)) : ℂ :=
  ∫ t : ℝ, ((deriv (ψ : ℝ → ℝ) t : ℝ) : ℂ) * ⟪diffOpS f, 𝓕 (u t)⟫_ℂ +
    (ψ t : ℂ) * ⟪diffOpWave f, 𝓕 (u t)⟫_ℂ

private theorem charWavePairing_integrable {d n : ℕ}
    {u : ℝ → Lp ℂ 2 (volume : Measure (InitSpace d n))} (hu_cont : Continuous u)
    (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) (f : 𝓢(InitSpace d n, ℂ)) :
    Integrable (fun t : ℝ ↦ ((deriv (ψ : ℝ → ℝ) t : ℝ) : ℂ) * ⟪diffOpS f, 𝓕 (u t)⟫_ℂ +
      (ψ t : ℂ) * ⟪diffOpWave f, 𝓕 (u t)⟫_ℂ) := by
  obtain ⟨R, hR⟩ := ψ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let R' : ℝ := max 0 R
  have hFu_cont :
      Continuous (fun t : ℝ ↦ (𝓕 (u t) : Lp ℂ 2 (volume : Measure (InitSpace d n)))) :=
    FourierTransform.continuous_fourier.comp hu_cont
  have hcont : Continuous (fun t : ℝ ↦
      ((deriv (ψ : ℝ → ℝ) t : ℝ) : ℂ) * ⟪diffOpS f, 𝓕 (u t)⟫_ℂ +
        (ψ t : ℂ) * ⟪diffOpWave f, 𝓕 (u t)⟫_ℂ) := by
    have hψd : Continuous (fun t : ℝ ↦ ((deriv (ψ : ℝ → ℝ) t : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (ψ.contDiff.continuous_deriv (by simp))
    have hψc : Continuous (fun t : ℝ ↦ (ψ t : ℂ)) :=
      Complex.continuous_ofReal.comp ψ.continuous
    exact (hψd.mul (continuous_const.inner hFu_cont)).add
      (hψc.mul (continuous_const.inner hFu_cont))
  refine hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) R') fun t ht ↦ ?_)
  rw [mem_closedBall_zero_iff, not_le, Real.norm_eq_abs] at ht
  have hnotin : t ∉ tsupport (ψ : ℝ → ℝ) := fun hm ↦ by
    have hle := mem_closedBall_zero_iff.mp (hR hm)
    rw [Real.norm_eq_abs] at hle; linarith [le_max_right (0 : ℝ) R]
  have hnotin_d : t ∉ tsupport (deriv (ψ : ℝ → ℝ)) := fun hm ↦
    hnotin (tsupport_deriv_subset hm)
  simp [image_eq_zero_of_notMem_tsupport hnotin, image_eq_zero_of_notMem_tsupport hnotin_d]

private theorem charWavePairing_add {d n : ℕ}
    {u : ℝ → Lp ℂ 2 (volume : Measure (InitSpace d n))} (hu_cont : Continuous u)
    (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) (g₁ g₂ : 𝓢(InitSpace d n, ℂ)) :
    charWavePairing u ψ (g₁ + g₂) = charWavePairing u ψ g₁ + charWavePairing u ψ g₂ := by
  dsimp [charWavePairing]
  rw [← integral_add (charWavePairing_integrable hu_cont ψ g₁)
    (charWavePairing_integrable hu_cont ψ g₂)]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [map_add, map_add, inner_add_left, inner_add_left]
  ring

private theorem charWavePairing_smul {d n : ℕ}
    {u : ℝ → Lp ℂ 2 (volume : Measure (InitSpace d n))}
    (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) (c : ℂ) (g : 𝓢(InitSpace d n, ℂ)) :
    charWavePairing u ψ (c • g) = c * charWavePairing u ψ g := by
  have heq (f : 𝓢(InitSpace d n, ℂ)) : charWavePairing u ψ f =
      ∫ t : ℝ, ((deriv (ψ : ℝ → ℝ) t : ℝ) : ℂ) *
          (∫ w : InitSpace d n, 𝓕⁻ (∂_{initVecS d n} f) w *
            (𝓕 (u t) : Lp ℂ 2 (volume : Measure (InitSpace d n))) w) +
        (ψ t : ℂ) *
          (∫ w : InitSpace d n,
            𝓕⁻ ((∑ i : Fin d, ∂_{initVecX n i} (∂_{initVecX n i} f)) -
              (∑ j : Fin n, ∂_{initVecY d j} (∂_{initVecY d j} f))) w *
            (𝓕 (u t) : Lp ℂ 2 (volume : Measure (InitSpace d n))) w) := by
    dsimp [charWavePairing]
    congr 1 with t
    rw [diffOpS_inner_eq, diffOpWave_inner_eq]
  rw [heq (c • g), heq g, ← integral_const_mul c]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  have hs : ∫ w : InitSpace d n, 𝓕⁻ (∂_{initVecS d n} (c • g)) w *
        (𝓕 (u t) : Lp ℂ 2 (volume : Measure (InitSpace d n))) w =
      c * ∫ w : InitSpace d n, 𝓕⁻ (∂_{initVecS d n} g) w *
        (𝓕 (u t) : Lp ℂ 2 (volume : Measure (InitSpace d n))) w := by
    rw [← integral_const_mul c]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    rw [LineDeriv.lineDerivOp_smul, FourierTransform.fourierInv_smul]
    simp [smul_eq_mul, mul_assoc]
  have hwv : ∫ w : InitSpace d n,
        𝓕⁻ ((∑ i : Fin d, ∂_{initVecX n i} (∂_{initVecX n i} (c • g))) -
          (∑ j : Fin n, ∂_{initVecY d j} (∂_{initVecY d j} (c • g)))) w *
        (𝓕 (u t) : Lp ℂ 2 (volume : Measure (InitSpace d n))) w =
      c * ∫ w : InitSpace d n,
        𝓕⁻ ((∑ i : Fin d, ∂_{initVecX n i} (∂_{initVecX n i} g)) -
          (∑ j : Fin n, ∂_{initVecY d j} (∂_{initVecY d j} g))) w *
        (𝓕 (u t) : Lp ℂ 2 (volume : Measure (InitSpace d n))) w := by
    rw [← integral_const_mul c]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    simp_rw [LineDeriv.lineDerivOp_smul, ← Finset.smul_sum, ← smul_sub,
      FourierTransform.fourierInv_smul]
    simp [smul_eq_mul, mul_assoc]
  dsimp only
  rw [hs, hwv]
  ring

private theorem charWavePairing_eq_zero_of_hasCompactSupport {d n : ℕ}
    {u : ℝ → Lp ℂ 2 (volume : Measure (InitSpace d n))} (hu : IsCharProblemSolution 0 u)
    (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) {f : 𝓢(InitSpace d n, ℂ)}
    (hfcs : HasCompactSupport (f : InitSpace d n → ℂ)) :
    charWavePairing u ψ f = 0 := by
  let fr : 𝓢(InitSpace d n, ℝ) := f.postcompCLM Complex.reCLM
  let fi : 𝓢(InitSpace d n, ℝ) := f.postcompCLM Complex.imCLM
  have hfr_cs : HasCompactSupport (fr : InitSpace d n → ℝ) := by
    have hcoe : (fr : InitSpace d n → ℝ) = Complex.reCLM ∘ (f : InitSpace d n → ℂ) := rfl
    rw [hcoe]
    exact hfcs.comp_left Complex.reCLM.map_zero
  have hfi_cs : HasCompactSupport (fi : InitSpace d n → ℝ) := by
    have hcoe : (fi : InitSpace d n → ℝ) = Complex.imCLM ∘ (f : InitSpace d n → ℂ) := rfl
    rw [hcoe]
    exact hfcs.comp_left Complex.imCLM.map_zero
  let ηr : 𝓓((⊤ : Opens (InitSpace d n)), ℝ) := ⟨fr, fr.smooth', hfr_cs, subset_univ _⟩
  let ηi : 𝓓((⊤ : Opens (InitSpace d n)), ℝ) := ⟨fi, fi.smooth', hfi_cs, subset_univ _⟩
  have hdecom : f = toSchwartzComplexCLM ηr + Complex.I • toSchwartzComplexCLM ηi := by
    ext w
    simp only [add_apply, smul_apply, smul_eq_mul, toSchwartzComplexCLM_apply]
    change f w = (Complex.re (f w) : ℂ) + Complex.I * (Complex.im (f w) : ℂ)
    rw [mul_comm Complex.I]
    exact (Complex.re_add_im (f w)).symm
  have hlin_test (ηt : 𝓓((⊤ : Opens (InitSpace d n)), ℝ)) :
      charWavePairing u ψ (toSchwartzComplexCLM ηt) = 0 := by
    dsimp [charWavePairing]
    have h1 (t : ℝ) : ⟪diffOpS (toSchwartzComplexCLM ηt), 𝓕 (u t)⟫_ℂ =
        ∫ w : InitSpace d n, ((∂_{initVecS d n} ηt) w : ℂ) * u t w := by
      rw [diffOpS_inner_eq, ← integral_schwartz_mul_Lp]
      refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
      dsimp only
      rw [toSchwartzComplexCLM_lineDerivOp, toSchwartzComplexCLM_apply]
    have h2 (t : ℝ) : ⟪diffOpWave (toSchwartzComplexCLM ηt), 𝓕 (u t)⟫_ℂ =
        ∫ w : InitSpace d n, (waveOpTest ηt w : ℂ) * u t w := by
      rw [diffOpWave_inner_eq, toSchwartzComplexCLM_waveOpTest, ← integral_schwartz_mul_Lp]
      refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
      dsimp only
      rw [toSchwartzComplexCLM_apply]
    simp_rw [h1, h2]
    exact testFunc_charWave_integral_eq_zero hu ψ ηt
  rw [hdecom, charWavePairing_add hu.continuous_sol, charWavePairing_smul,
    hlin_test ηr, hlin_test ηi, mul_zero, add_zero]

private theorem continuous_charWavePairing {d n : ℕ}
    {u : ℝ → Lp ℂ 2 (volume : Measure (InitSpace d n))} (hu_cont : Continuous u)
    (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    Continuous (charWavePairing u ψ) := by
  obtain ⟨R, hR⟩ := ψ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let R' : ℝ := max 0 R
  have hR'_nn : 0 ≤ R' := le_max_left 0 R
  have hFu_cont :
      Continuous (fun t : ℝ ↦ (𝓕 (u t) : Lp ℂ 2 (volume : Measure (InitSpace d n)))) :=
    FourierTransform.continuous_fourier.comp hu_cont
  have hK_Icc : IsCompact (Icc (-R') R') := isCompact_Icc
  obtain ⟨M₁, hM₁⟩ := hK_Icc.exists_bound_of_continuousOn
    ((continuous_norm.comp ((Complex.continuous_ofReal.comp
      (ψ.contDiff.continuous_deriv (by simp))))).mul
      (continuous_norm.comp hFu_cont)).continuousOn
  obtain ⟨M₂, hM₂⟩ := hK_Icc.exists_bound_of_continuousOn
    ((continuous_norm.comp (Complex.continuous_ofReal.comp ψ.continuous)).mul
      (continuous_norm.comp hFu_cont)).continuousOn
  let C₁ : ℝ := (2 * R') * max 0 M₁
  let C₂ : ℝ := (2 * R') * max 0 M₂
  have hbound : ∀ h : 𝓢(InitSpace d n, ℂ),
      ‖charWavePairing u ψ h‖ ≤ C₁ * ‖diffOpS h‖ + C₂ * ‖diffOpWave h‖ := by
    intro h
    change ‖∫ t : ℝ, ((deriv (ψ : ℝ → ℝ) t : ℝ) : ℂ) * ⟪diffOpS h, 𝓕 (u t)⟫_ℂ +
      (ψ t : ℂ) * ⟪diffOpWave h, 𝓕 (u t)⟫_ℂ‖ ≤ C₁ * ‖diffOpS h‖ + C₂ * ‖diffOpWave h‖
    have hcompl : ∀ t ∉ Icc (-R') R',
        ((deriv (ψ : ℝ → ℝ) t : ℝ) : ℂ) * ⟪diffOpS h, 𝓕 (u t)⟫_ℂ +
          (ψ t : ℂ) * ⟪diffOpWave h, 𝓕 (u t)⟫_ℂ = 0 := by
      intro t ht
      have hgt : R' < |t| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at ht
        rcases ht with hlt | hgt
        · rw [abs_of_neg (by linarith [hR'_nn])]; linarith
        · rw [abs_of_pos (by linarith [hR'_nn])]; exact hgt
      have hnotin : t ∉ tsupport (ψ : ℝ → ℝ) := fun hm ↦ by
        have hle := mem_closedBall_zero_iff.mp (hR hm)
        rw [Real.norm_eq_abs] at hle; linarith [le_max_right (0 : ℝ) R]
      have hnotin_d : t ∉ tsupport (deriv (ψ : ℝ → ℝ)) := fun hm ↦
        hnotin (tsupport_deriv_subset hm)
      simp [image_eq_zero_of_notMem_tsupport hnotin, image_eq_zero_of_notMem_tsupport hnotin_d]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
    have hpt : ∀ t ∈ Icc (-R') R',
        ‖((deriv (ψ : ℝ → ℝ) t : ℝ) : ℂ) * ⟪diffOpS h, 𝓕 (u t)⟫_ℂ +
          (ψ t : ℂ) * ⟪diffOpWave h, 𝓕 (u t)⟫_ℂ‖ ≤
        max 0 M₁ * ‖diffOpS h‖ + max 0 M₂ * ‖diffOpWave h‖ := by
      intro t ht
      have h1_le : ‖((deriv (ψ : ℝ → ℝ) t : ℝ) : ℂ)‖ * ‖𝓕 (u t)‖ ≤ max 0 M₁ := by
        have h1 := hM₁ t ht
        dsimp [Function.comp_def] at h1
        rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at h1
        exact h1.trans (le_max_right _ _)
      have h2_le : ‖(ψ t : ℂ)‖ * ‖𝓕 (u t)‖ ≤ max 0 M₂ := by
        have h2 := hM₂ t ht
        dsimp [Function.comp_def] at h2
        rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at h2
        exact h2.trans (le_max_right _ _)
      calc ‖((deriv (ψ : ℝ → ℝ) t : ℝ) : ℂ) * ⟪diffOpS h, 𝓕 (u t)⟫_ℂ +
            (ψ t : ℂ) * ⟪diffOpWave h, 𝓕 (u t)⟫_ℂ‖
          ≤ ‖((deriv (ψ : ℝ → ℝ) t : ℝ) : ℂ)‖ * ‖⟪diffOpS h, 𝓕 (u t)⟫_ℂ‖ +
              ‖(ψ t : ℂ)‖ * ‖⟪diffOpWave h, 𝓕 (u t)⟫_ℂ‖ :=
            (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
        _ ≤ ‖((deriv (ψ : ℝ → ℝ) t : ℝ) : ℂ)‖ * (‖diffOpS h‖ * ‖𝓕 (u t)‖) +
              ‖(ψ t : ℂ)‖ * (‖diffOpWave h‖ * ‖𝓕 (u t)‖) := by
            gcongr <;> exact norm_inner_le_norm _ _
        _ = (‖((deriv (ψ : ℝ → ℝ) t : ℝ) : ℂ)‖ * ‖𝓕 (u t)‖) * ‖diffOpS h‖ +
              (‖(ψ t : ℂ)‖ * ‖𝓕 (u t)‖) * ‖diffOpWave h‖ := by ring
        _ ≤ max 0 M₁ * ‖diffOpS h‖ + max 0 M₂ * ‖diffOpWave h‖ := by
            gcongr
    refine (norm_setIntegral_le_of_norm_le_const (by simp) hpt).trans_eq ?_
    rw [Real.volume_real_Icc_of_le (by linarith [hR'_nn])]
    have hlen : (R' - -R') = 2 * R' := by ring
    rw [hlen]
    dsimp [C₁, C₂]; ring
  rw [continuous_iff_continuousAt]
  intro f₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  let g : 𝓢(InitSpace d n, ℂ) → ℝ :=
    fun f ↦ C₁ * ‖diffOpS (f - f₀)‖ + C₂ * ‖diffOpWave (f - f₀)‖
  have hg_cont : Continuous g :=
    (continuous_const.mul
      (diffOpS.continuous.comp (continuous_id.sub continuous_const)).norm).add
      (continuous_const.mul
        (diffOpWave.continuous.comp (continuous_id.sub continuous_const)).norm)
  have hg0 : g f₀ = 0 := by simp [g]
  have hg_tend : Tendsto g (𝓝 f₀) (𝓝 0) := hg0 ▸ hg_cont.continuousAt.tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg_tend
    (fun _ ↦ norm_nonneg _) (fun f ↦ ?_)
  have hdiff : charWavePairing u ψ f - charWavePairing u ψ f₀ = charWavePairing u ψ (f - f₀) := by
    have heq : f = (f - f₀) + f₀ := (sub_add_cancel f f₀).symm
    conv_lhs => rw [heq, charWavePairing_add hu_cont]
    ring
  rw [hdiff]
  exact hbound (f - f₀)

private theorem inner_fourierInv_schwartz_mul_zero_of_isCharProblemSolution_zero {d n : ℕ}
    {u : ℝ → Lp ℂ 2 (volume : Measure (InitSpace d n))} (hu : IsCharProblemSolution 0 u)
    (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) (η : 𝓢(InitSpace d n, ℂ)) :
    ∫ t : ℝ, ((deriv (ψ : ℝ → ℝ) t : ℝ) : ℂ) *
        (∫ w : InitSpace d n, 𝓕⁻ (∂_{initVecS d n} η) w *
          (𝓕 (u t) : Lp ℂ 2 (volume : Measure (InitSpace d n))) w) +
      (ψ t : ℂ) *
        (∫ w : InitSpace d n,
          𝓕⁻ ((∑ i : Fin d, ∂_{initVecX n i} (∂_{initVecX n i} η)) -
            (∑ j : Fin n, ∂_{initVecY d j} (∂_{initVecY d j} η))) w *
          (𝓕 (u t) : Lp ℂ 2 (volume : Measure (InitSpace d n))) w) = 0 := by
  have hF_eq :
      (∫ t : ℝ, ((deriv (ψ : ℝ → ℝ) t : ℝ) : ℂ) *
          (∫ w : InitSpace d n, 𝓕⁻ (∂_{initVecS d n} η) w *
            (𝓕 (u t) : Lp ℂ 2 (volume : Measure (InitSpace d n))) w) +
        (ψ t : ℂ) *
          (∫ w : InitSpace d n,
            𝓕⁻ ((∑ i : Fin d, ∂_{initVecX n i} (∂_{initVecX n i} η)) -
              (∑ j : Fin n, ∂_{initVecY d j} (∂_{initVecY d j} η))) w *
            (𝓕 (u t) : Lp ℂ 2 (volume : Measure (InitSpace d n))) w)) =
      charWavePairing u ψ η := by
    dsimp [charWavePairing]
    congr 1 with t
    rw [diffOpS_inner_eq, diffOpWave_inner_eq]
  rw [hF_eq]
  have hmem : η ∈ closure {f : 𝓢(InitSpace d n, ℂ) | HasCompactSupport (f : InitSpace d n → ℂ)} :=
    (SchwartzMap.dense_hasCompactSupport (E := InitSpace d n) (F := ℂ)) η
  exact (isClosed_singleton.preimage
      (continuous_charWavePairing hu.continuous_sol ψ)).closure_subset_iff.mpr
    (fun _ hf ↦ charWavePairing_eq_zero_of_hasCompactSupport hu ψ hf) hmem

/-! ### Uniqueness via Gronwall-type iterated integral estimates on Fourier side -/

private def initSCLM (d n : ℕ) : InitSpace d n →L[ℝ] ℝ :=
  { toFun := initS, map_add' := initS_add, map_smul' := initS_smul, cont := continuous_initS }

private def initBarXCLM (d n : ℕ) : InitSpace d n →L[ℝ] BarX d :=
  { toFun := initBarX
    map_add' := initBarX_add
    map_smul' := initBarX_smul
    cont := continuous_initBarX }

private def initBarYCLM (d n : ℕ) : InitSpace d n →L[ℝ] BarY n :=
  { toFun := initBarY
    map_add' := initBarY_add
    map_smul' := initBarY_smul
    cont := continuous_initBarY }

private theorem fourier_zero_of_isCharProblemSolution_zero {d n : ℕ}
    {u : ℝ → Lp ℂ 2 (volume : Measure (InitSpace d n))} (hu : IsCharProblemSolution 0 u)
    (t : ℝ) (θ₀ : 𝓓((⊤ : Opens (InitSpace d n)), ℝ))
    (hsupp : tsupport (θ₀ : InitSpace d n → ℝ) ⊆ {w : InitSpace d n | initS w ≠ 0}) :
    ∫ w : InitSpace d n, (θ₀ w : ℂ) *
      (𝓕 (u t) : Lp ℂ 2 (volume : Measure (InitSpace d n))) w = 0 := by
  let U₀ : Set (InitSpace d n) := {w | initS w ≠ 0}
  have hU₀ : IsOpen U₀ := isOpen_ne.preimage continuous_initS
  let alphaReal : InitSpace d n → ℝ := fun w ↦
    2 * Real.pi * (‖initBarY w‖ ^ 2 - ‖initBarX w‖ ^ 2) / initS w
  let alphaFun : InitSpace d n → ℂ := fun w ↦ Complex.I * (alphaReal w : ℂ)
  let invDenom : InitSpace d n → ℂ := fun w ↦ (-(2 * Real.pi * Complex.I * (initS w : ℂ)))⁻¹
  have h_alpha_cd : ContDiffOn ℝ ∞ alphaFun U₀ := by
    have hBY : ContDiff ℝ ∞ (fun w : InitSpace d n ↦ ‖initBarY w‖ ^ 2) := by
      have heq : (fun w : InitSpace d n ↦ ‖initBarY w‖ ^ 2) =
          fun w ↦ ⟪initBarYCLM d n w, initBarYCLM d n w⟫_ℝ := by
        ext w; exact (real_inner_self_eq_norm_sq _).symm
      rw [heq]; exact (initBarYCLM d n).contDiff.inner ℝ (initBarYCLM d n).contDiff
    have hBX : ContDiff ℝ ∞ (fun w : InitSpace d n ↦ ‖initBarX w‖ ^ 2) := by
      have heq : (fun w : InitSpace d n ↦ ‖initBarX w‖ ^ 2) =
          fun w ↦ ⟪initBarXCLM d n w, initBarXCLM d n w⟫_ℝ := by
        ext w; exact (real_inner_self_eq_norm_sq _).symm
      rw [heq]; exact (initBarXCLM d n).contDiff.inner ℝ (initBarXCLM d n).contDiff
    have hS : ContDiff ℝ ∞ (initS (d := d) (n := n)) := (initSCLM d n).contDiff
    have hreal : ContDiffOn ℝ ∞ alphaReal U₀ :=
      (contDiffOn_const.mul (hBY.contDiffOn.sub hBX.contDiffOn)).div hS.contDiffOn fun _ hw ↦ hw
    exact contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn hreal)
  have h_inv_cd : ContDiffOn ℝ ∞ invDenom U₀ := by
    have hden :
        ContDiff ℝ ∞ (fun w : InitSpace d n ↦ -(2 * Real.pi * Complex.I * (initS w : ℂ))) :=
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (initSCLM d n).contDiff)).neg
    refine hden.contDiffOn.inv fun w hw ↦ ?_
    have hw' : initS w ≠ 0 := hw
    simp [Real.pi_ne_zero, Complex.I_ne_zero, hw']
  let Θ : ℕ → 𝓢(InitSpace d n, ℂ) := fun k ↦
    (θ₀.hasCompactSupport.smul_right).toSchwartzMap
      (ContDiffOn.contDiff_smul_of_tsupport_subset (h_alpha_cd.pow k) hU₀
        θ₀.contDiff.contDiffOn hsupp)
  let Ψ : ℕ → 𝓢(InitSpace d n, ℂ) := fun k ↦
    (θ₀.hasCompactSupport.smul_right).toSchwartzMap
      (ContDiffOn.contDiff_smul_of_tsupport_subset (h_inv_cd.mul (h_alpha_cd.pow k)) hU₀
        θ₀.contDiff.contDiffOn hsupp)
  have hΘ_apply (k : ℕ) (w : InitSpace d n) : Θ k w = (θ₀ w : ℂ) * alphaFun w ^ k := by
    rw [HasCompactSupport.toSchwartzMap_toFun]
    change θ₀ w • (alphaFun w ^ k) = (θ₀ w : ℂ) * alphaFun w ^ k
    exact Complex.real_smul
  have hΨ_apply (k : ℕ) (w : InitSpace d n) :
      Ψ k w = (θ₀ w : ℂ) * (invDenom w * alphaFun w ^ k) := by
    rw [HasCompactSupport.toSchwartzMap_toFun]
    change θ₀ w • (invDenom w * alphaFun w ^ k) = (θ₀ w : ℂ) * (invDenom w * alphaFun w ^ k)
    exact Complex.real_smul
  have h_multS (k : ℕ) (w : InitSpace d n) :
      -(2 * Real.pi * Complex.I * (initS w : ℂ)) * Ψ k w = Θ k w := by
    rw [hΨ_apply, hΘ_apply]
    by_cases hw : initS w = 0
    · have hnotin : w ∉ tsupport (θ₀ : InitSpace d n → ℝ) := fun hm ↦ hsupp hm hw
      simp [image_eq_zero_of_notMem_tsupport hnotin]
    · have hne : -(2 * (Real.pi : ℂ) * Complex.I * (initS w : ℂ)) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero, hw]
      have hsc : (initS w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw
      dsimp [invDenom]
      field_simp [hne, hsc]
  have h_multW (k : ℕ) (w : InitSpace d n) :
      (-4 * (Real.pi : ℂ) ^ 2 * ((‖initBarX w‖ ^ 2 : ℂ) - (‖initBarY w‖ ^ 2 : ℂ))) * Ψ k w =
        Θ (k + 1) w := by
    rw [hΨ_apply, hΘ_apply]
    by_cases hw : initS w = 0
    · have hnotin : w ∉ tsupport (θ₀ : InitSpace d n → ℝ) := fun hm ↦ hsupp hm hw
      simp [image_eq_zero_of_notMem_tsupport hnotin]
    · have hne : -(2 * (Real.pi : ℂ) * Complex.I * (initS w : ℂ)) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero, hw]
      have hsc : (initS w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw
      rw [pow_succ' (alphaFun w)]
      dsimp [invDenom, alphaFun, alphaReal]
      push_cast
      field_simp [hne, hsc]
      ring_nf
      rw [Complex.I_sq]
      ring
  let F : ℕ → ℝ → ℂ := fun k s ↦
    ∫ w : InitSpace d n, Θ k w * (𝓕 (u s) : Lp ℂ 2 (volume : Measure (InitSpace d n))) w
  have hF_zero (k : ℕ) : F k 0 = 0 := by
    dsimp [F]
    have hu0 : (𝓕 (u 0) : Lp ℂ 2 (volume : Measure (InitSpace d n))) = 0 := by
      rw [hu.init_eq, FourierTransform.fourier_zero]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (InitSpace d n))] with w hw
    have h0 : (𝓕 (u 0) : Lp ℂ 2 (volume : Measure (InitSpace d n))) w = 0 := by
      rw [hu0]; exact hw.trans (Pi.zero_apply w)
    rw [h0, mul_zero, Pi.zero_apply]
  have hFu_cont :
      Continuous (fun s : ℝ ↦ (𝓕 (u s) : Lp ℂ 2 (volume : Measure (InitSpace d n)))) :=
    FourierTransform.continuous_fourier.comp hu.continuous_sol
  have hF_cont (k : ℕ) : Continuous (F k) := by
    let conjOp := Complex.conjCLE.toContinuousLinearMap
    let Θc : Lp ℂ 2 (volume : Measure (InitSpace d n)) := ((Θ k).postcompCLM conjOp).toLp 2
    have heq : F k = fun s ↦ ⟪Θc, 𝓕 (u s)⟫_ℂ := by
      ext s
      dsimp [F, Θc]
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [SchwartzMap.coeFn_toLp ((Θ k).postcompCLM conjOp) 2 (μ := volume)]
        with w hw
      have hw' : (((Θ k).postcompCLM conjOp).toLp 2 (volume : Measure (InitSpace d n))) w =
          starRingEnd ℂ (Θ k w) := hw
      rw [hw', RCLike.inner_apply, Complex.conj_conj, mul_comm]
    rw [heq]
    exact continuous_const.inner hFu_cont
  have hF_pde (k : ℕ) (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) :
      ∫ s : ℝ, ((deriv (ψ : ℝ → ℝ) s : ℝ) : ℂ) * F k s + (ψ s : ℂ) * F (k + 1) s = 0 := by
    have hsch := inner_fourierInv_schwartz_mul_zero_of_isCharProblemSolution_zero hu ψ (𝓕 (Ψ k))
    have h1 (s : ℝ) :
        (∫ w : InitSpace d n, 𝓕⁻ (∂_{initVecS d n} (𝓕 (Ψ k))) w *
          (𝓕 (u s) : Lp ℂ 2 (volume : Measure (InitSpace d n))) w) = F k s := by
      refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
      have htg : (fun x : InitSpace d n ↦ ⟪x, initVecS d n⟫_ℝ).HasTemperateGrowth := by fun_prop
      rw [SchwartzMap.fourierInv_lineDerivOp_eq]
      simp only [smul_apply, smul_eq_mul, SchwartzMap.smulLeftCLM_apply_apply htg]
      rw [FourierTransform.fourierInv_fourier_eq]
      have hin : ⟪w, initVecS d n⟫_ℝ = initS w := by
        dsimp [initVecS]; rw [inner_initSpace_eq]; simp
      rw [Complex.real_smul, hin]
      have heq : -(2 * (Real.pi : ℂ) * Complex.I) * (initS w : ℂ) * Ψ k w = Θ k w := by
        have := h_multS k w
        simpa [mul_assoc] using this
      rw [← mul_assoc _ (initS w : ℂ) (Ψ k w), heq]
    have h2 (s : ℝ) :
        (∫ w : InitSpace d n,
          𝓕⁻ ((∑ i : Fin d, ∂_{initVecX n i} (∂_{initVecX n i} (𝓕 (Ψ k)))) -
            (∑ j : Fin n, ∂_{initVecY d j} (∂_{initVecY d j} (𝓕 (Ψ k))))) w *
          (𝓕 (u s) : Lp ℂ 2 (volume : Measure (InitSpace d n))) w) = F (k + 1) s := by
      refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
      have hX_eq (i : Fin d) :
          𝓕⁻ (∂_{initVecX n i} (∂_{initVecX n i} (𝓕 (Ψ k)))) w =
            -((2 * (Real.pi : ℂ) * (initBarX w i : ℂ)) ^ 2) * Ψ k w := by
        have htg : (fun x : InitSpace d n ↦ ⟪x, initVecX n i⟫_ℝ).HasTemperateGrowth := by fun_prop
        rw [SchwartzMap.fourierInv_lineDerivOp_eq]
        simp only [smul_apply, smul_eq_mul, SchwartzMap.smulLeftCLM_apply_apply htg]
        rw [SchwartzMap.fourierInv_lineDerivOp_eq]
        simp only [smul_apply, smul_eq_mul, SchwartzMap.smulLeftCLM_apply_apply htg]
        rw [FourierTransform.fourierInv_fourier_eq]
        have hin : ⟪w, initVecX n i⟫_ℝ = initBarX w i := by
          dsimp [initVecX]; rw [inner_initSpace_eq]; simp [EuclideanSpace.inner_single_right]
        rw [Complex.real_smul, Complex.real_smul, hin]
        calc -(2 * (Real.pi : ℂ) * Complex.I) * ((initBarX w i : ℂ) *
              (-(2 * (Real.pi : ℂ) * Complex.I) * ((initBarX w i : ℂ) * Ψ k w)))
            = (2 * (Real.pi : ℂ) * (initBarX w i : ℂ)) ^ 2 * Complex.I ^ 2 * Ψ k w := by ring
          _ = -((2 * (Real.pi : ℂ) * (initBarX w i : ℂ)) ^ 2) * Ψ k w := by
              rw [Complex.I_sq]; ring
      have hY_eq (j : Fin n) :
          𝓕⁻ (∂_{initVecY d j} (∂_{initVecY d j} (𝓕 (Ψ k)))) w =
            -((2 * (Real.pi : ℂ) * (initBarY w j : ℂ)) ^ 2) * Ψ k w := by
        have htg : (fun x : InitSpace d n ↦ ⟪x, initVecY d j⟫_ℝ).HasTemperateGrowth := by fun_prop
        rw [SchwartzMap.fourierInv_lineDerivOp_eq]
        simp only [smul_apply, smul_eq_mul, SchwartzMap.smulLeftCLM_apply_apply htg]
        rw [SchwartzMap.fourierInv_lineDerivOp_eq]
        simp only [smul_apply, smul_eq_mul, SchwartzMap.smulLeftCLM_apply_apply htg]
        rw [FourierTransform.fourierInv_fourier_eq]
        have hin : ⟪w, initVecY d j⟫_ℝ = initBarY w j := by
          dsimp [initVecY]; rw [inner_initSpace_eq]; simp [EuclideanSpace.inner_single_right]
        rw [Complex.real_smul, Complex.real_smul, hin]
        calc -(2 * (Real.pi : ℂ) * Complex.I) * ((initBarY w j : ℂ) *
              (-(2 * (Real.pi : ℂ) * Complex.I) * ((initBarY w j : ℂ) * Ψ k w)))
            = (2 * (Real.pi : ℂ) * (initBarY w j : ℂ)) ^ 2 * Complex.I ^ 2 * Ψ k w := by ring
          _ = -((2 * (Real.pi : ℂ) * (initBarY w j : ℂ)) ^ 2) * Ψ k w := by
              rw [Complex.I_sq]; ring
      have hnormX : ∑ i : Fin d, (initBarX w i : ℂ) ^ 2 = (‖initBarX w‖ ^ 2 : ℂ) := by
        exact_mod_cast (by
          rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs] :
            ∑ i : Fin d, (initBarX w i) ^ 2 = ‖initBarX w‖ ^ 2)
      have hnormY : ∑ j : Fin n, (initBarY w j : ℂ) ^ 2 = (‖initBarY w‖ ^ 2 : ℂ) := by
        exact_mod_cast (by
          rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs] :
            ∑ j : Fin n, (initBarY w j) ^ 2 = ‖initBarY w‖ ^ 2)
      dsimp only
      rw [← FourierTransform.fourierInvCLM_apply (R := ℂ), map_sub, map_sum, map_sum]
      simp only [FourierTransform.fourierInvCLM_apply, sub_apply, sum_apply, hX_eq, hY_eq,
        ← Finset.sum_mul]
      have hcoeff :
          (∑ i : Fin d, -((2 * (Real.pi : ℂ) * (initBarX w i : ℂ)) ^ 2)) -
            (∑ j : Fin n, -((2 * (Real.pi : ℂ) * (initBarY w j : ℂ)) ^ 2)) =
          -4 * (Real.pi : ℂ) ^ 2 * ((‖initBarX w‖ ^ 2 : ℂ) - (‖initBarY w‖ ^ 2 : ℂ)) := by
        have h1 : ∀ i : Fin d, -((2 * (Real.pi : ℂ) * (initBarX w i : ℂ)) ^ 2) =
            -4 * (Real.pi : ℂ) ^ 2 * (initBarX w i : ℂ) ^ 2 := fun i ↦ by ring
        have h2' : ∀ j : Fin n, -((2 * (Real.pi : ℂ) * (initBarY w j : ℂ)) ^ 2) =
            -4 * (Real.pi : ℂ) ^ 2 * (initBarY w j : ℂ) ^ 2 := fun j ↦ by ring
        simp_rw [h1, h2', ← Finset.mul_sum, hnormX, hnormY]
        ring
      rw [← sub_mul, hcoeff, h_multW k w]
    simp_rw [h1, h2] at hsch
    exact hsch
  have hF_int (k : ℕ) (s : ℝ) : F k s = ∫ r in (0 : ℝ)..s, F (k + 1) r := by
    let R₁ : ℝ := |s| + 1
    have hR₁ : 0 < R₁ := by positivity
    let G : ℝ → ℂ := fun r ↦ ∫ y in (0 : ℝ)..r, F (k + 1) y
    have hG_deriv : ∀ r : ℝ, HasDerivAt G (F (k + 1) r) r := fun r ↦
      intervalIntegral.integral_hasDerivAt_right ((hF_cont (k + 1)).intervalIntegrable 0 r)
        ((hF_cont (k + 1)).stronglyMeasurableAtFilter volume (𝓝 r))
        (hF_cont (k + 1)).continuousAt
    have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun r ↦
      (hG_deriv r).continuousAt
    have hdiff_const : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Ioo (-R₁) R₁ →
        ∫ r : ℝ, deriv ψ r • (F k r - G r) = 0 := by
      intro ψ hψ hψ_supp
      have hψ_cs : HasCompactSupport ψ :=
        HasCompactSupport.of_support_subset_isCompact isCompact_Icc
          ((subset_tsupport ψ).trans (hψ_supp.trans Ioo_subset_Icc_self))
      let ψD : 𝓓((⊤ : Opens ℝ), ℝ) := ⟨ψ, hψ, hψ_cs, subset_univ _⟩
      have hpde := hF_pde k ψD
      have h_int_d : Integrable (fun r : ℝ ↦ ((deriv ψ r : ℝ) : ℂ) * F k r) := by
        refine (Complex.continuous_ofReal.comp
          (hψ.continuous_deriv (by simp)) |>.mul (hF_cont k)).integrable_of_hasCompactSupport ?_
        refine HasCompactSupport.intro (isCompact_Icc (a := -R₁) (b := R₁)) fun r hr ↦ ?_
        have hnotin : r ∉ tsupport ψ := fun hm ↦ hr (Ioo_subset_Icc_self (hψ_supp hm))
        have hnotin_d : r ∉ tsupport (deriv ψ) := fun hm ↦ hnotin (tsupport_deriv_subset hm)
        simp [image_eq_zero_of_notMem_tsupport hnotin_d]
      have h_int_p : Integrable (fun r : ℝ ↦ (ψ r : ℂ) * F (k + 1) r) := by
        refine (Complex.continuous_ofReal.comp hψ.continuous |>.mul
          (hF_cont (k + 1))).integrable_of_hasCompactSupport ?_
        refine HasCompactSupport.intro (isCompact_Icc (a := -R₁) (b := R₁)) fun r hr ↦ ?_
        have hnotin : r ∉ tsupport ψ := fun hm ↦ hr (Ioo_subset_Icc_self (hψ_supp hm))
        simp [image_eq_zero_of_notMem_tsupport hnotin]
      have h_int_G : Integrable (fun r : ℝ ↦ ((deriv ψ r : ℝ) : ℂ) * G r) := by
        refine (Complex.continuous_ofReal.comp
          (hψ.continuous_deriv (by simp)) |>.mul hG_cont).integrable_of_hasCompactSupport ?_
        refine HasCompactSupport.intro (isCompact_Icc (a := -R₁) (b := R₁)) fun r hr ↦ ?_
        have hnotin : r ∉ tsupport ψ := fun hm ↦ hr (Ioo_subset_Icc_self (hψ_supp hm))
        have hnotin_d : r ∉ tsupport (deriv ψ) := fun hm ↦ hnotin (tsupport_deriv_subset hm)
        simp [image_eq_zero_of_notMem_tsupport hnotin_d]
      have hibp :
          ∫ r : ℝ, ((deriv ψ r : ℝ) : ℂ) * G r = - ∫ r : ℝ, (ψ r : ℂ) * F (k + 1) r := by
        have h_eq1 : ∫ r : ℝ, ((deriv ψ r : ℝ) : ℂ) * G r =
            ∫ r in (-R₁)..R₁, ((deriv ψ r : ℝ) : ℂ) * G r := by
          rw [intervalIntegral.integral_of_le (by linarith),
            setIntegral_eq_integral_of_forall_compl_eq_zero]
          intro r hr
          have hnotin : r ∉ tsupport ψ := fun hm ↦ hr (Ioo_subset_Ioc_self (hψ_supp hm))
          have hnotin_d : r ∉ tsupport (deriv ψ) := fun hm ↦ hnotin (tsupport_deriv_subset hm)
          simp [image_eq_zero_of_notMem_tsupport hnotin_d]
        have h_eq2 : ∫ r : ℝ, (ψ r : ℂ) * F (k + 1) r =
            ∫ r in (-R₁)..R₁, (ψ r : ℂ) * F (k + 1) r := by
          rw [intervalIntegral.integral_of_le (by linarith),
            setIntegral_eq_integral_of_forall_compl_eq_zero]
          intro r hr
          have hnotin : r ∉ tsupport ψ := fun hm ↦ hr (Ioo_subset_Ioc_self (hψ_supp hm))
          simp [image_eq_zero_of_notMem_tsupport hnotin]
        rw [h_eq1, h_eq2]
        have hψc : ∀ r ∈ Set.uIcc (-R₁) R₁,
            HasDerivAt (fun y : ℝ ↦ (ψ y : ℂ)) ((deriv ψ r : ℝ) : ℂ) r :=
          fun r _ ↦ Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r
            ((hψ.differentiable (by simp) r).hasDerivAt)
        have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hψc
          (fun r _ ↦ hG_deriv r)
          ((Complex.continuous_ofReal.comp
            (hψ.continuous_deriv (by simp))).intervalIntegrable (-R₁) R₁)
          ((hF_cont (k + 1)).intervalIntegrable (-R₁) R₁)
        have hR_zero : ψ R₁ = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦ (hψ_supp hm).2.ne rfl
        have hnR_zero : ψ (-R₁) = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦ (hψ_supp hm).1.ne rfl
        rw [hR_zero, hnR_zero] at h1
        simp only [Complex.ofReal_zero, zero_mul, sub_self, zero_sub] at h1
        rw [h1, neg_neg]
      have hpde' : (∫ r : ℝ, ((deriv ψ r : ℝ) : ℂ) * F k r) +
          ∫ r : ℝ, (ψ r : ℂ) * F (k + 1) r = 0 := by
        rw [← integral_add h_int_d h_int_p]
        exact hpde
      have heq_sub : (fun r : ℝ ↦ deriv ψ r • (F k r - G r)) =
          fun r ↦ ((deriv ψ r : ℝ) : ℂ) * F k r - ((deriv ψ r : ℝ) : ℂ) * G r := by
        ext r; rw [Complex.real_smul]; ring
      rw [heq_sub, integral_sub h_int_d h_int_G, hibp, sub_neg_eq_add]
      exact hpde'
    obtain ⟨c, hc⟩ :=
      ((hF_cont k).sub hG_cont).continuousOn.exists_eqOn_const_Ioo_of_integral_deriv_smul_eq_zero
        hdiff_const
    have hc0 : c = 0 := by
      have h0mem : (0 : ℝ) ∈ Ioo (-R₁) R₁ := ⟨by linarith, hR₁⟩
      have h0 := hc h0mem
      rw [Pi.sub_apply, hF_zero, zero_sub] at h0
      dsimp [G] at h0
      rw [intervalIntegral.integral_same, neg_zero] at h0
      exact h0.symm
    have hsmem : s ∈ Ioo (-R₁) R₁ := ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩
    have hs := hc hsmem
    rw [Pi.sub_apply, hc0, sub_eq_zero] at hs
    exact hs
  let K : Set (InitSpace d n) := tsupport (θ₀ : InitSpace d n → ℝ)
  have hK : IsCompact K := θ₀.hasCompactSupport
  have hM : ∃ M : ℝ, 0 ≤ M ∧ ∀ w ∈ K, ‖alphaFun w‖ ≤ M := by
    by_cases hKne : K.Nonempty
    · have hcont_a : ContinuousOn (fun w ↦ ‖alphaFun w‖) K :=
        ((h_alpha_cd.mono hsupp).continuousOn).norm
      obtain ⟨w₀, _, hw₀⟩ := hK.exists_isMaxOn hKne hcont_a
      exact ⟨max 0 ‖alphaFun w₀‖, le_max_left _ _, fun w hw ↦ (hw₀ hw).trans (le_max_right _ _)⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      exact ⟨0, le_rfl, fun w hw ↦ False.elim (by simp [hKne] at hw)⟩
  obtain ⟨M, hM_nn, hM_le⟩ := hM
  let C₀ : ℝ := ‖(toSchwartzComplexCLM θ₀).toLp 2 (μ := volume)‖
  have hC₀_nn : 0 ≤ C₀ := norm_nonneg _
  have hF_bound (k : ℕ) (s : ℝ) : ‖F k s‖ ≤ M ^ k * C₀ * ‖u s‖ := by
    let conjOp := Complex.conjCLE.toContinuousLinearMap
    let Θc : Lp ℂ 2 (volume : Measure (InitSpace d n)) := ((Θ k).postcompCLM conjOp).toLp 2
    have h_inner : F k s = ⟪Θc, 𝓕 (u s)⟫_ℂ := by
      dsimp [F, Θc]; rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [SchwartzMap.coeFn_toLp ((Θ k).postcompCLM conjOp) 2 (μ := volume)]
        with w hw
      have hw' : (((Θ k).postcompCLM conjOp).toLp 2 (volume : Measure (InitSpace d n))) w =
          starRingEnd ℂ (Θ k w) := hw
      rw [hw', RCLike.inner_apply, Complex.conj_conj, mul_comm]
    have hΘ_norm : ‖Θc‖ ≤ M ^ k * C₀ := by
      let θLp : Lp ℂ 2 (volume : Measure (InitSpace d n)) := (toSchwartzComplexCLM θ₀).toLp 2
      have hae : ∀ᵐ w ∂volume, ‖Θc w‖ ≤ ‖((M ^ k) • θLp) w‖ := by
        filter_upwards [SchwartzMap.coeFn_toLp ((Θ k).postcompCLM conjOp) 2 (μ := volume),
          SchwartzMap.coeFn_toLp (toSchwartzComplexCLM θ₀) 2 (μ := volume),
          Lp.coeFn_smul (M ^ k) θLp] with w hw1 hw2 hw3
        have hw1' : Θc w = starRingEnd ℂ (Θ k w) := hw1
        have hw2' : θLp w = (θ₀ w : ℂ) := hw2.trans (toSchwartzComplexCLM_apply θ₀ w)
        rw [hw1', Complex.norm_conj, hΘ_apply, norm_mul, norm_pow, hw3, Pi.smul_apply,
          norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hM_nn k), hw2']
        by_cases hwK : w ∈ K
        · rw [mul_comm (M ^ k)]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hM_le w hwK) k)
            (norm_nonneg _)
        · have h0 : θ₀ w = 0 := image_eq_zero_of_notMem_tsupport hwK
          simp [h0]
      have hle := Lp.norm_le_norm_of_ae_le hae
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hM_nn k)] at hle
      exact hle
    calc ‖F k s‖ = ‖⟪Θc, 𝓕 (u s)⟫_ℂ‖ := by rw [h_inner]
      _ ≤ ‖Θc‖ * ‖𝓕 (u s)‖ := norm_inner_le_norm _ _
      _ = ‖Θc‖ * ‖u s‖ := by rw [MeasureTheory.Lp.norm_fourier_eq]
      _ ≤ (M ^ k * C₀) * ‖u s‖ := mul_le_mul_of_nonneg_right hΘ_norm (norm_nonneg _)
      _ = M ^ k * C₀ * ‖u s‖ := rfl
  let R_T : ℝ := |t| + 1
  obtain ⟨U₀_bd, hU₀_bd⟩ := (isCompact_Icc (a := -R_T) (b := R_T)).exists_bound_of_continuousOn
    (continuous_norm.comp hu.continuous_sol).continuousOn
  let U_max : ℝ := max 0 U₀_bd
  have hU_max_nn : 0 ≤ U_max := le_max_left _ _
  have hind : ∀ m k : ℕ, ∀ s : ℝ, |s| ≤ R_T →
      ‖F k s‖ ≤ M ^ (k + m) * C₀ * U_max * (|s| ^ m / (m.factorial : ℝ)) := by
    intro m
    induction m with
    | zero =>
      intro k s hsR
      have hus : ‖u s‖ ≤ U_max := by
        have hmem : s ∈ Icc (-R_T) R_T := (abs_le.mp hsR)
        have hle : ‖u s‖ ≤ U₀_bd := by
          simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (u s))] using hU₀_bd s hmem
        exact hle.trans (le_max_right 0 U₀_bd)
      simp only [add_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
      exact (hF_bound k s).trans (mul_le_mul_of_nonneg_left hus (by positivity))
    | succ m ih =>
      intro k s hsR
      rw [hF_int k s]
      let B : ℝ := M ^ (k + 1 + m) * C₀ * U_max / (m.factorial : ℝ)
      have hB_nn : 0 ≤ B := by positivity
      have hpow_eq : M ^ (k + (m + 1)) * C₀ * U_max / ((m + 1).factorial : ℝ) =
          B / (m + 1 : ℝ) := by
        dsimp [B]
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have h_exp : k + 1 + m = k + (m + 1) := by ring
        rw [h_exp]
        have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
        field_simp [hfac, hm1]
      rcases le_total 0 s with hs0 | hs0
      · have hnorm := intervalIntegral.norm_integral_le_integral_norm
          (f := F (k + 1)) (μ := volume) hs0
        have hint_le : ∫ r in (0 : ℝ)..s, ‖F (k + 1) r‖ ≤
            ∫ r in (0 : ℝ)..s, B * r ^ m := by
          refine intervalIntegral.integral_mono_on hs0
            ((continuous_norm.comp (hF_cont (k + 1))).intervalIntegrable 0 s)
            ((continuous_const.mul (continuous_pow m)).intervalIntegrable 0 s) fun r hr ↦ ?_
          have hr_abs : |r| ≤ R_T := by
            rw [abs_of_nonneg hr.1]; exact hr.2.trans ((le_abs_self s).trans hsR)
          have hr_ih := ih (k + 1) r hr_abs
          rw [abs_of_nonneg hr.1] at hr_ih
          refine hr_ih.trans_eq ?_
          dsimp [B]; ring
        have hpow_int : ∫ r in (0 : ℝ)..s, B * r ^ m = B * (s ^ (m + 1) / (m + 1 : ℝ)) := by
          rw [intervalIntegral.integral_const_mul, integral_pow]; ring
        refine hnorm.trans (hint_le.trans ?_)
        rw [hpow_int, abs_of_nonneg hs0,
          show B * (s ^ (m + 1) / (m + 1 : ℝ)) = (B / (m + 1 : ℝ)) * s ^ (m + 1) by ring,
          ← hpow_eq]
        ring_nf; rfl
      · have hnorm : ‖∫ r in (0 : ℝ)..s, F (k + 1) r‖ ≤ ∫ r in s..(0 : ℝ), ‖F (k + 1) r‖ := by
          rw [intervalIntegral.integral_symm s 0, norm_neg]
          exact intervalIntegral.norm_integral_le_integral_norm hs0
        have hint_le : ∫ r in s..(0 : ℝ), ‖F (k + 1) r‖ ≤
            ∫ r in s..(0 : ℝ), B * (-r) ^ m := by
          refine intervalIntegral.integral_mono_on hs0
            ((continuous_norm.comp (hF_cont (k + 1))).intervalIntegrable s 0)
            ((continuous_const.mul ((continuous_neg).pow m)).intervalIntegrable s 0)
            fun r hr ↦ ?_
          have hr_abs : |r| ≤ R_T := by
            rw [abs_of_nonpos hr.2]
            calc -r ≤ -s := neg_le_neg hr.1
              _ = |s| := (abs_of_nonpos hs0).symm
              _ ≤ R_T := hsR
          have hr_ih := ih (k + 1) r hr_abs
          rw [abs_of_nonpos hr.2] at hr_ih
          refine hr_ih.trans_eq ?_
          dsimp [B]; ring
        have hpow_int : ∫ r in s..(0 : ℝ), B * (-r) ^ m =
            B * ((-s) ^ (m + 1) / (m + 1 : ℝ)) := by
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_comp_neg (fun r : ℝ ↦ r ^ m), neg_zero, integral_pow]
          ring
        refine hnorm.trans (hint_le.trans ?_)
        rw [hpow_int, abs_of_nonpos hs0,
          show B * ((-s) ^ (m + 1) / (m + 1 : ℝ)) = (B / (m + 1 : ℝ)) * (-s) ^ (m + 1) by ring,
          ← hpow_eq]
        ring_nf; rfl
  have ht_le : |t| ≤ R_T := by dsimp [R_T]; linarith
  have hF0_le : ∀ m : ℕ, ‖F 0 t‖ ≤ C₀ * U_max * ((M * |t|) ^ m / (m.factorial : ℝ)) := by
    intro m
    have h1 := hind m 0 t ht_le
    simp only [zero_add] at h1
    refine h1.trans_eq ?_
    rw [mul_pow]; ring
  have htend : Tendsto (fun m : ℕ ↦ C₀ * U_max * ((M * |t|) ^ m / (m.factorial : ℝ)))
      atTop (𝓝 0) := by
    simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop (M * |t|)).const_mul (C₀ * U_max)
  have hle0 : ‖F 0 t‖ ≤ 0 := ge_of_tendsto htend (Eventually.of_forall hF0_le)
  have hF00 : F 0 t = 0 := norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _))
  rw [← hF00]
  dsimp [F]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  dsimp only
  rw [hΘ_apply, pow_zero, mul_one]

/-- Uniqueness of solutions to the distributional characteristic problem (1.1)–(1.2). -/
theorem eq_charProblemSol_of_isCharProblemSolution {d n : ℕ}
    {v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n))}
    {v : ℝ → Lp ℂ 2 (volume : Measure (InitSpace d n))} (hv : IsCharProblemSolution v₀ v) :
    v = charProblemSol v₀ := by
  have hu : IsCharProblemSolution 0 (fun t ↦ v t - charProblemSol v₀ t) :=
    isCharProblemSolution_sub hv (isCharProblemSolution_charProblemSol v₀)
  let u : ℝ → Lp ℂ 2 (volume : Measure (InitSpace d n)) := fun t ↦ v t - charProblemSol v₀ t
  suffices hzero : ∀ t : ℝ, u t = 0 by
    ext1 t; exact sub_eq_zero.mp (hzero t)
  intro t
  let U₀ : Set (InitSpace d n) := {w | initS w ≠ 0}
  have hU₀ : IsOpen U₀ := isOpen_ne.preimage continuous_initS
  have hae_U₀ : ∀ᵐ w ∂volume, w ∈ U₀ →
      (𝓕 (u t) : Lp ℂ 2 (volume : Measure (InitSpace d n))) w = 0 := by
    refine hU₀.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (((Lp.memLp (𝓕 (u t))).locallyIntegrable one_le_two).locallyIntegrableOn U₀)
      fun g hg hg_cs hg_supp ↦ ?_
    let θ₀ : 𝓓((⊤ : Opens (InitSpace d n)), ℝ) := ⟨g, hg, hg_cs, subset_univ _⟩
    have hsmul : (fun w : InitSpace d n ↦
        g w • (𝓕 (u t) : Lp ℂ 2 (volume : Measure (InitSpace d n))) w) =
        fun w ↦ (θ₀ w : ℂ) * (𝓕 (u t) : Lp ℂ 2 (volume : Measure (InitSpace d n))) w := by
      ext w; exact Complex.real_smul
    rw [hsmul]
    exact fourier_zero_of_isCharProblemSolution_zero hu t θ₀ hg_supp
  have hFu_zero : (𝓕 (u t) : Lp ℂ 2 (volume : Measure (InitSpace d n))) = 0 := by
    apply Lp.ext
    filter_upwards [hae_U₀, ae_initS_ne_zero d n,
      Lp.coeFn_zero ℂ 2 (volume : Measure (InitSpace d n))] with w hw1 hw2 hw0
    rw [hw1 hw2, hw0, Pi.zero_apply]
  have hinv := congrArg (fun z : Lp ℂ 2 (volume : Measure (InitSpace d n)) ↦ 𝓕⁻ z) hFu_zero
  rw [FourierTransform.fourierInv_fourier_eq, FourierTransform.fourierInv_zero] at hinv
  exact hinv

/-- $L^2$-norm conservation for any solution to the distributional characteristic problem
(1.1)–(1.2): $\|v(t)\|_{L^2} = \|v_0\|_{L^2}$ for all $t \in \mathbb{R}$. -/
theorem norm_isCharProblemSolution {d n : ℕ}
    {v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n))}
    {v : ℝ → Lp ℂ 2 (volume : Measure (InitSpace d n))} (hv : IsCharProblemSolution v₀ v)
    (t : ℝ) :
    ‖v t‖ = ‖v₀‖ := by
  rw [eq_charProblemSol_of_isCharProblemSolution hv, norm_charProblemSol]

end Papers.arxiv_2605_05839

end
