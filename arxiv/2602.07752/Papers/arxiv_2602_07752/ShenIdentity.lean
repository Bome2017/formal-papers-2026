module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Runkai Feng, Jie Shen, Haijun Yu, "Fast
   Jacobi Spectral Methods and Closure Approximations for the Homogeneous FENE Model of Complex
   Fluids", arXiv:2602.07752, https://arxiv.org/abs/2602.07752. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07752.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Lemma 3.1: Shen Weighted Hardy Identity and Potential Form Bounds

Proves Lemma 3.1 of Feng, Shen, and Yu (`arXiv:2602.07752`) for all exponents `s > 1` on the
canonical weighted Sobolev space `FeneH1 s`:
1. The weighted Hardy embedding `u ∈ L^2_{s-2}(Ω)` and explicit quantitative bound
   `weightedNormSq_sub_two_le`, obtained via smooth radial cutoffs, `W^{1,2}_0` approximation on
   interior balls `B(0, R)`, and Fatou's lemma.
2. The exact integration-by-parts identity `shen_identity` and positivity inequality
   `shen_positivity`, passed to the limit via dominated convergence.
3. Integrability, Cauchy–Schwarz bound `abs_fenePotentialForm_le`, and continuous bilinear map
   `fenePotentialCLM` for the FENE potential pairing.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_07752

open Filter MeasureTheory Set TauCeti TopologicalSpace WeightedSobolev
open scoped ContDiff Distributions ENNReal InnerProductSpace Real Topology

/-! ### Measure-Theoretic, Pointwise, and Weighted-$L^2$ Helpers -/

private theorem aestronglyMeasurable_vol_of_fene {E : Type*} [NormedAddCommGroup E]
    {α : ℝ} {f : ConfigSpace → E} (hf : AEStronglyMeasurable f (feneMeasure α)) :
    AEStronglyMeasurable f (volume.restrict (unitBall : Set ConfigSpace)) := by
  obtain ⟨g, hg, hfg⟩ := hf
  exact ⟨g, hg, (ae_restrict_weightedLebesgue_iff (aemeasurable_feneWeight α)
    (ae_pos_feneWeight α)).mp hfg⟩

private theorem aestronglyMeasurable_fene_of_vol {E : Type*} [NormedAddCommGroup E]
    {α : ℝ} {f : ConfigSpace → E}
    (hf : AEStronglyMeasurable f (volume.restrict (unitBall : Set ConfigSpace))) :
    AEStronglyMeasurable f (feneMeasure α) := by
  obtain ⟨g, hg, hfg⟩ := hf
  exact ⟨g, hg, (ae_restrict_weightedLebesgue_iff (aemeasurable_feneWeight α)
    (ae_pos_feneWeight α)).mpr hfg⟩

private theorem integrable_feneMeasure_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ} {f : ConfigSpace → F} :
    Integrable f (feneMeasure α) ↔
      Integrable (fun q ↦ feneWeight α q • f q) (volume.restrict (unitBall : Set ConfigSpace)) := by
  rw [feneMeasure_def, MeasureTheory.weightedLebesgue_def,
    MeasureTheory.restrict_withDensity unitBall.isOpen.measurableSet,
    integrable_withDensity_iff_integrable_smul₀'
      (aemeasurable_feneWeight α).restrict.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr ?_
  filter_upwards [ae_restrict_mem unitBall.isOpen.measurableSet] with q hq
  rw [ENNReal.toReal_ofReal (feneWeight_nonneg hq)]

private theorem integrable_sq_feneWeight_of_memLp {E : Type*} [NormedAddCommGroup E]
    {α : ℝ} {f : ConfigSpace → E} (hf : MemLp f 2 (feneMeasure α)) :
    Integrable (fun q ↦ ‖f q‖ ^ 2 * feneWeight α q)
      (volume.restrict (unitBall : Set ConfigSpace)) := by
  have h2 := integrable_feneMeasure_iff.mp hf.norm.integrable_sq
  refine h2.congr (Filter.Eventually.of_forall fun q ↦ ?_)
  simp only [smul_eq_mul, mul_comm]

private theorem integrable_sq_real_feneWeight_of_memLp {α : ℝ} {f : ConfigSpace → ℝ}
    (hf : MemLp f 2 (feneMeasure α)) :
    Integrable (fun q ↦ (f q) ^ 2 * feneWeight α q)
      (volume.restrict (unitBall : Set ConfigSpace)) :=
  (integrable_sq_feneWeight_of_memLp hf).congr (Filter.Eventually.of_forall fun q ↦ by
    simp only [Real.norm_eq_abs, sq_abs])

private theorem memLp_two_of_integrable_sq {μ : Measure ConfigSpace} {f : ConfigSpace → ℝ}
    (hfm : AEStronglyMeasurable f μ) (hf2 : Integrable (fun q ↦ (f q) ^ 2) μ) :
    MemLp f 2 μ :=
  (memLp_two_iff_integrable_sq_norm hfm).mpr
    (hf2.congr (Filter.Eventually.of_forall fun q ↦ by simp only [Real.norm_eq_abs, sq_abs]))

private theorem integral_abs_mul_le_sqrt {μ : Measure ConfigSpace} {f g : ConfigSpace → ℝ}
    (hfm : AEStronglyMeasurable f μ) (hgm : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun q ↦ (f q) ^ 2) μ) (hg2 : Integrable (fun q ↦ (g q) ^ 2) μ) :
    ∫ q, |f q * g q| ∂μ ≤ Real.sqrt (∫ q, (f q) ^ 2 ∂μ) * Real.sqrt (∫ q, (g q) ^ 2 ∂μ) := by
  have hfL : MemLp (fun q ↦ ‖f q‖) 2 μ :=
    memLp_two_of_integrable_sq hfm.norm (hf2.congr (Filter.Eventually.of_forall fun q ↦ by
      simp only [Real.norm_eq_abs, sq_abs]))
  have hgL : MemLp (fun q ↦ ‖g q‖) 2 μ :=
    memLp_two_of_integrable_sq hgm.norm (hg2.congr (Filter.Eventually.of_forall fun q ↦ by
      simp only [Real.norm_eq_abs, sq_abs]))
  let F := hfL.toLp (fun q ↦ ‖f q‖)
  let G := hgL.toLp (fun q ↦ ‖g q‖)
  have hinner : ∫ q, |f q * g q| ∂μ = ⟪F, G⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hfL.coeFn_toLp, hgL.coeFn_toLp] with q hFq hGq
    dsimp only [F, G]
    rw [hFq, hGq, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul, mul_comm]
  have hFsq : ‖F‖ ^ 2 = ∫ q, (f q) ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hfL.coeFn_toLp] with q hFq
    dsimp only [F]
    rw [hFq, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, ← sq, sq_abs]
  have hGsq : ‖G‖ ^ 2 = ∫ q, (g q) ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hgL.coeFn_toLp] with q hGq
    dsimp only [G]
    rw [hGq, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, ← sq, sq_abs]
  rw [hinner, ← hFsq, ← hGsq, Real.sqrt_sq (norm_nonneg F), Real.sqrt_sq (norm_nonneg G)]
  exact real_inner_le_norm F G

private theorem feneWeight_mul_one_sub_norm_sq {α : ℝ} {q : ConfigSpace} (hq : q ∈ unitBall) :
    (1 - ‖q‖ ^ 2) * feneWeight α q = feneWeight (α + 1) q := by
  rw [feneWeight_add hq, feneWeight_def 1 q, Real.rpow_one, mul_comm]

private theorem feneWeight_sq_half {α : ℝ} {q : ConfigSpace} (hq : q ∈ unitBall) :
    (feneWeight (α / 2) q) ^ 2 = feneWeight α q := by
  rw [sq, ← feneWeight_add hq, add_halves]

private theorem shen_quad_pointwise {s γ : ℝ} (hs : 1 < s) (hγ : 0 < γ)
    {q : ConfigSpace} (hq : q ∈ unitBall) (a : ℝ) :
    betaDissipation s γ * (a ^ 2 * feneWeight (s - 2) q) ≤
      γ * (a ^ 2 * feneWeight s q) +
        (s - 1) * (‖q‖ ^ 2 * a ^ 2 * feneWeight (s - 2) q) -
        (3 / 2 : ℝ) * (a ^ 2 * feneWeight (s - 1) q) := by
  have hq_quad := shen_quadratic_ge_beta hs hγ (1 - ‖q‖ ^ 2)
  have h1sub : 1 - (1 - ‖q‖ ^ 2) = ‖q‖ ^ 2 := by ring
  rw [h1sub] at hq_quad
  have hw1 : (1 - ‖q‖ ^ 2) * feneWeight (s - 2) q = feneWeight (s - 1) q := by
    have h := feneWeight_mul_one_sub_norm_sq (α := s - 2) hq
    have heq : s - 2 + 1 = s - 1 := by ring
    rwa [heq] at h
  have hw2 : (1 - ‖q‖ ^ 2) ^ 2 * feneWeight (s - 2) q = feneWeight s q := by
    calc (1 - ‖q‖ ^ 2) ^ 2 * feneWeight (s - 2) q
        = (1 - ‖q‖ ^ 2) * ((1 - ‖q‖ ^ 2) * feneWeight (s - 2) q) := by ring
      _ = (1 - ‖q‖ ^ 2) * feneWeight (s - 1) q := by rw [hw1]
      _ = feneWeight s q := by
          have h := feneWeight_mul_one_sub_norm_sq (α := s - 1) hq
          have heq : s - 1 + 1 = s := by ring
          rwa [heq] at h
  have hmul := mul_le_mul_of_nonneg_right hq_quad
    (mul_nonneg (sq_nonneg a) (feneWeight_nonneg (s := s - 2) hq))
  calc betaDissipation s γ * (a ^ 2 * feneWeight (s - 2) q)
      ≤ (γ * (1 - ‖q‖ ^ 2) ^ 2 + (s - 1) * ‖q‖ ^ 2 - 3 / 2 * (1 - ‖q‖ ^ 2)) *
          (a ^ 2 * feneWeight (s - 2) q) := hmul
    _ = γ * (a ^ 2 * ((1 - ‖q‖ ^ 2) ^ 2 * feneWeight (s - 2) q)) +
          (s - 1) * (‖q‖ ^ 2 * a ^ 2 * feneWeight (s - 2) q) -
          3 / 2 * (a ^ 2 * ((1 - ‖q‖ ^ 2) * feneWeight (s - 2) q)) := by ring
    _ = γ * (a ^ 2 * feneWeight s q) + (s - 1) * (‖q‖ ^ 2 * a ^ 2 * feneWeight (s - 2) q) -
          (3 / 2 : ℝ) * (a ^ 2 * feneWeight (s - 1) q) := by rw [hw1, hw2]

private theorem abs_potential_integrand_le (s : ℝ) {q : ConfigSpace} (hq : q ∈ unitBall)
    (a : ℝ) (g : ConfigSpace) :
    |a * ⟪q, g⟫_ℝ * feneWeight (s - 1) q| ≤
      (|a| * feneWeight ((s - 2) / 2) q) * (‖g‖ * feneWeight (s / 2) q) := by
  have hq1 : ‖q‖ ≤ 1 := (mem_unitBall_iff.mp hq).le
  have hw_split : feneWeight (s - 1) q = feneWeight ((s - 2) / 2) q * feneWeight (s / 2) q := by
    rw [← feneWeight_add hq]; congr 1; ring
  have hw0 : 0 ≤ feneWeight ((s - 2) / 2) q * feneWeight (s / 2) q :=
    mul_nonneg (feneWeight_nonneg hq) (feneWeight_nonneg hq)
  rw [hw_split, abs_mul, abs_mul, abs_of_nonneg hw0]
  calc |a| * |⟪q, g⟫_ℝ| * (feneWeight ((s - 2) / 2) q * feneWeight (s / 2) q)
      ≤ |a| * (‖q‖ * ‖g‖) * (feneWeight ((s - 2) / 2) q * feneWeight (s / 2) q) := by
        gcongr; exact abs_real_inner_le_norm q g
    _ ≤ |a| * (1 * ‖g‖) * (feneWeight ((s - 2) / 2) q * feneWeight (s / 2) q) := by gcongr
    _ = (|a| * feneWeight ((s - 2) / 2) q) * (‖g‖ * feneWeight (s / 2) q) := by ring

/-! ### Step 1: Smooth Compactly Supported Shen Identity -/

private theorem hasFDerivAt_one_sub_norm_sq (q : ConfigSpace) :
    HasFDerivAt (fun x : ConfigSpace ↦ 1 - ‖x‖ ^ 2) (innerSL ℝ (-(2 : ℝ) • q)) q := by
  have hnorm : HasFDerivAt (fun x : ConfigSpace ↦ ‖x‖ ^ 2) (innerSL ℝ ((2 : ℝ) • q)) q := by
    have h1 := (hasFDerivAt_id q).inner ℝ (hasFDerivAt_id q)
    convert h1 using 1
    · ext x; exact (real_inner_self_eq_norm_sq x).symm
    · ext v
      simp only [innerSL_apply_apply, real_inner_smul_left, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply, id_eq]
      rw [real_inner_comm v q]; ring
  have hsub := (hasFDerivAt_const (1 : ℝ) q).sub hnorm
  convert hsub using 1
  ext v
  simp [innerSL_apply_apply]

private theorem hasFDerivAt_feneWeight (α : ℝ) {q : ConfigSpace} (hq : q ∈ unitBall) :
    HasFDerivAt (feneWeight α)
      ((α * feneWeight (α - 1) q) • innerSL ℝ (-(2 : ℝ) • q)) q := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ α) (α * (1 - ‖q‖ ^ 2) ^ (α - 1)) (1 - ‖q‖ ^ 2) :=
    Real.hasDerivAt_rpow_const (Or.inl (one_sub_norm_sq_pos hq).ne')
  have h2 := h1.comp_hasFDerivAt q (hasFDerivAt_one_sub_norm_sq q)
  have hfun : feneWeight α = (fun t : ℝ ↦ t ^ α) ∘ (fun x : ConfigSpace ↦ 1 - ‖x‖ ^ 2) :=
    funext fun x ↦ feneWeight_def α x
  rw [hfun, feneWeight_def (α - 1) q]
  exact h2

private theorem shen_identity_testFunction (s : ℝ) (φ : 𝓓(unitBall, ℝ)) :
    (∫ q in (unitBall : Set ConfigSpace),
        (φ : ConfigSpace → ℝ) q * ⟪q, gradient (φ : ConfigSpace → ℝ) q⟫_ℝ * feneWeight (s - 1) q) =
      (s - 1) * (∫ q in (unitBall : Set ConfigSpace),
        ‖q‖ ^ 2 * ((φ : ConfigSpace → ℝ) q) ^ 2 * feneWeight (s - 2) q) -
      (3 / 2 : ℝ) * (∫ q in (unitBall : Set ConfigSpace),
        ((φ : ConfigSpace → ℝ) q) ^ 2 * feneWeight (s - 1) q) := by
  let F : Fin 3 → ConfigSpace → ℝ := fun i q ↦
    (1 / 2 : ℝ) * (φ q) ^ 2 * q i * feneWeight (s - 1) q
  let e : Fin 3 → ConfigSpace := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  have hF_supp : ∀ i, Function.support (F i) ⊆ tsupport (φ : ConfigSpace → ℝ) := fun i q hq ↦
    subset_tsupport _ fun hφ0 ↦ hq (by simp [F, hφ0])
  have hF_tsupp : ∀ i, tsupport (F i) ⊆ (unitBall : Set ConfigSpace) := fun i ↦
    (closure_minimal (hF_supp i) (isClosed_tsupport _)).trans φ.tsupport_subset
  have hF_cs : ∀ i, HasCompactSupport (F i) := fun i ↦
    HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport.isCompact (hF_supp i)
  have hF_cd : ∀ i, ContDiff ℝ ∞ (F i) := fun i ↦ by
    rw [contDiff_iff_contDiffAt]
    intro q
    by_cases hq : q ∈ (unitBall : Set ConfigSpace)
    · have h1 : ContDiffAt ℝ ∞ (fun x : ConfigSpace ↦ (1 / 2 : ℝ) * (φ x) ^ 2 * x i) q :=
        (contDiffAt_const.mul (φ.contDiff.contDiffAt.pow 2)).mul
          (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt
      have h2 : ContDiffAt ℝ ∞ (feneWeight (s - 1)) q := by
        have hfun : feneWeight (s - 1) = fun x : ConfigSpace ↦ (1 - ‖x‖ ^ 2) ^ (s - 1) :=
          funext fun x ↦ feneWeight_def (s - 1) x
        rw [hfun]
        exact ((contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffAt).rpow_const_of_ne
          (one_sub_norm_sq_pos hq).ne'
      exact h1.mul h2
    · have hnot : q ∉ tsupport (φ : ConfigSpace → ℝ) := fun h ↦ hq (φ.tsupport_subset h)
      have hev : F i =ᶠ[𝓝 q] 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with x hx
        simp [F, image_eq_zero_of_notMem_tsupport hx]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hF_deriv : ∀ i q,
      lineDeriv ℝ (F i) q (e i) =
        φ q * (gradient (φ : ConfigSpace → ℝ) q i) * q i * feneWeight (s - 1) q +
          (1 / 2 : ℝ) * (φ q) ^ 2 * feneWeight (s - 1) q -
          (s - 1) * (φ q) ^ 2 * (q i) ^ 2 * feneWeight (s - 2) q := fun i q ↦ by
    by_cases hq : q ∈ (unitBall : Set ConfigSpace)
    · have hφd : HasFDerivAt (φ : ConfigSpace → ℝ)
          (innerSL ℝ (gradient (φ : ConfigSpace → ℝ) q)) q := by
        convert hasGradientAt_iff_hasFDerivAt.mp
          ((φ.contDiff.differentiable (by simp) q).hasGradientAt) using 1
        ext v; simp [innerSL_apply_apply]
      have hsq : HasFDerivAt (fun x : ConfigSpace ↦ (1 / 2 : ℝ) * (φ x) ^ 2)
          ((φ q) • innerSL ℝ (gradient (φ : ConfigSpace → ℝ) q)) q := by
        convert ((hφd.pow 2).const_mul (1 / 2 : ℝ)) using 1
        ext v; simp [innerSL_apply_apply]; ring
      have hw : HasFDerivAt (feneWeight (s - 1))
          (((s - 1) * feneWeight (s - 2) q) • innerSL ℝ (-(2 : ℝ) • q)) q := by
        have h := hasFDerivAt_feneWeight (s - 1) hq
        have hsub : s - 1 - 1 = s - 2 := by ring
        rwa [hsub] at h
      have hprod : HasFDerivAt (F i) _ q :=
        ((hsq.mul (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt).mul hw).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x ↦ by simp [F, Pi.mul_apply])
      rw [(hprod.hasLineDerivAt (e i)).lineDeriv]
      have hgrad_e : ⟪gradient (φ : ConfigSpace → ℝ) q, e i⟫_ℝ =
          gradient (φ : ConfigSpace → ℝ) q i := by
        dsimp only [e]; rw [EuclideanSpace.inner_single_right]; simp
      have hq_e : ⟪q, e i⟫_ℝ = q i := by
        dsimp only [e]; rw [EuclideanSpace.inner_single_right]; simp
      have hproj_e : EuclideanSpace.proj (𝕜 := ℝ) i (e i) = 1 := by
        change (EuclideanSpace.single i (1 : ℝ)) i = 1
        simp [EuclideanSpace.single]
      have hproj_q : EuclideanSpace.proj (𝕜 := ℝ) i q = q i := rfl
      simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
        real_inner_smul_left, hgrad_e, hq_e, hproj_e, hproj_q, smul_eq_mul, Pi.mul_apply]
      ring
    · have hnot : q ∉ tsupport (φ : ConfigSpace → ℝ) := fun h ↦ hq (φ.tsupport_subset h)
      have hev : F i =ᶠ[𝓝 q] 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with x hx
        simp [F, image_eq_zero_of_notMem_tsupport hx]
      have hd0 : lineDeriv ℝ (F i) q (e i) = 0 := by
        have h0 : HasFDerivAt (F i) (0 : ConfigSpace →L[ℝ] ℝ) q :=
          (hasFDerivAt_const (0 : ℝ) q).congr_of_eventuallyEq hev
        simpa using (h0.hasLineDerivAt (e i)).lineDeriv
      simp [hd0, image_eq_zero_of_notMem_tsupport hnot]
  have hint_Fi : ∀ i : Fin 3, Integrable (fun q ↦ lineDeriv ℝ (F i) q (e i)) volume := fun i ↦ by
    have hcont : Continuous (fun q ↦ lineDeriv ℝ (F i) q (e i)) :=
      (((hF_cd i).continuous_fderiv (by simp)).clm_apply continuous_const).congr fun q ↦
        (((hF_cd i).differentiable (by simp) q).hasFDerivAt.hasLineDerivAt (e i)).lineDeriv.symm
    refine hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (hF_cs i).isCompact fun q hq ↦ ?_)
    by_contra hnot
    have hev : F i =ᶠ[𝓝 q] 0 := by
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with x hx
      exact image_eq_zero_of_notMem_tsupport hx
    exact hq (by simpa using ((hasFDerivAt_const (0 : ℝ) q).congr_of_eventuallyEq hev
      |>.hasLineDerivAt (e i)).lineDeriv)
  have hsum_zero : ∫ q, (∑ i : Fin 3, lineDeriv ℝ (F i) q (e i)) = 0 := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ hint_Fi i]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    let Φ : 𝓓(unitBall, ℝ) := TestFunction.mk (F i) (hF_cd i) (hF_cs i) (hF_tsupp i)
    simpa [Φ] using TestFunction.integral_lineDeriv_eq_zero (μ := volume) Φ (e i)
  have hsum_eq : ∀ q : ConfigSpace, (∑ i : Fin 3, lineDeriv ℝ (F i) q (e i)) =
      φ q * ⟪q, gradient (φ : ConfigSpace → ℝ) q⟫_ℝ * feneWeight (s - 1) q +
        (3 / 2 : ℝ) * (φ q) ^ 2 * feneWeight (s - 1) q -
        (s - 1) * ‖q‖ ^ 2 * (φ q) ^ 2 * feneWeight (s - 2) q := fun q ↦ by
    simp_rw [hF_deriv, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : (∑ i : Fin 3, φ q * (gradient (φ : ConfigSpace → ℝ) q i) * q i *
        feneWeight (s - 1) q) =
        φ q * ⟪q, gradient (φ : ConfigSpace → ℝ) q⟫_ℝ * feneWeight (s - 1) q := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h2 : (∑ _i : Fin 3, (1 / 2 : ℝ) * (φ q) ^ 2 * feneWeight (s - 1) q) =
        (3 / 2 : ℝ) * (φ q) ^ 2 * feneWeight (s - 1) q := by
      simp [Finset.sum_const]; ring
    have h3 : (∑ i : Fin 3, (s - 1) * (φ q) ^ 2 * (q i) ^ 2 * feneWeight (s - 2) q) =
        (s - 1) * ‖q‖ ^ 2 * (φ q) ^ 2 * feneWeight (s - 2) q := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h1, h2, h3]
  have hint_term : ∀ (g : ConfigSpace → ℝ),
      (∀ q ∈ (unitBall : Set ConfigSpace), ContinuousAt g q) →
      (∀ q ∉ tsupport (φ : ConfigSpace → ℝ), g q = 0) →
      Integrable g (volume.restrict (unitBall : Set ConfigSpace)) := fun g hg_cont hg_zero ↦ by
    have hg_all : Continuous g := continuous_iff_continuousAt.mpr fun q ↦ by
      by_cases hq : q ∈ (unitBall : Set ConfigSpace)
      · exact hg_cont q hq
      · have hev : g =ᶠ[𝓝 q] 0 := by
          filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds
            (fun h ↦ hq (φ.tsupport_subset h))] with x hx
          exact hg_zero x hx
        exact continuousAt_const.congr hev.symm
    exact (hg_all.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport.isCompact
        fun q hq ↦ by_contra fun hnot ↦ hq (hg_zero q hnot))).integrableOn
  have ht1 := hint_term
    (fun q ↦ φ q * ⟪q, gradient (φ : ConfigSpace → ℝ) q⟫_ℝ * feneWeight (s - 1) q)
    (fun q hq ↦ ((φ.contDiff.continuous.continuousAt.mul
      (continuous_id.inner (contDiff_gradient_testFunction φ).continuous).continuousAt).mul
      ((continuousOn_feneWeight (s - 1)).continuousAt (unitBall.isOpen.mem_nhds hq))))
    (fun q hq ↦ by simp [image_eq_zero_of_notMem_tsupport hq])
  have ht2 := hint_term (fun q ↦ (3 / 2 : ℝ) * (φ q) ^ 2 * feneWeight (s - 1) q)
    (fun q hq ↦ ((continuousAt_const.mul (φ.contDiff.continuous.pow 2).continuousAt).mul
      ((continuousOn_feneWeight (s - 1)).continuousAt (unitBall.isOpen.mem_nhds hq))))
    (fun q hq ↦ by simp [image_eq_zero_of_notMem_tsupport hq])
  have ht3 := hint_term (fun q ↦ (s - 1) * ‖q‖ ^ 2 * (φ q) ^ 2 * feneWeight (s - 2) q)
    (fun q hq ↦ (((continuousAt_const.mul (continuous_norm.pow 2).continuousAt).mul
      (φ.contDiff.continuous.pow 2).continuousAt).mul
      ((continuousOn_feneWeight (s - 2)).continuousAt (unitBall.isOpen.mem_nhds hq))))
    (fun q hq ↦ by simp [image_eq_zero_of_notMem_tsupport hq])
  have hzero_ball : ∫ q in (unitBall : Set ConfigSpace),
        (φ q * ⟪q, gradient (φ : ConfigSpace → ℝ) q⟫_ℝ * feneWeight (s - 1) q +
          (3 / 2 : ℝ) * (φ q) ^ 2 * feneWeight (s - 1) q -
          (s - 1) * ‖q‖ ^ 2 * (φ q) ^ 2 * feneWeight (s - 2) q) = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · simpa [hsum_eq] using hsum_zero
    · intro q hq; simp [image_eq_zero_of_notMem_tsupport fun ht ↦ hq (φ.tsupport_subset ht)]
  have ht12 : Integrable (fun q ↦ φ q * ⟪q, gradient (φ : ConfigSpace → ℝ) q⟫_ℝ *
      feneWeight (s - 1) q + (3 / 2 : ℝ) * (φ q) ^ 2 * feneWeight (s - 1) q)
      (volume.restrict (unitBall : Set ConfigSpace)) := ht1.add ht2
  rw [integral_sub ht12 ht3, integral_add ht1 ht2] at hzero_ball
  have hc2 : (∫ q in (unitBall : Set ConfigSpace), (3 / 2 : ℝ) * (φ q) ^ 2 * feneWeight (s - 1) q) =
      (3 / 2 : ℝ) * ∫ q in (unitBall : Set ConfigSpace), (φ q) ^ 2 * feneWeight (s - 1) q := by
    rw [← integral_const_mul]; exact setIntegral_congr_fun unitBall.isOpen.measurableSet
      fun q _ ↦ by ring
  have hc3 : (∫ q in (unitBall : Set ConfigSpace),
        (s - 1) * ‖q‖ ^ 2 * (φ q) ^ 2 * feneWeight (s - 2) q) =
      (s - 1) * ∫ q in (unitBall : Set ConfigSpace),
        ‖q‖ ^ 2 * (φ q) ^ 2 * feneWeight (s - 2) q := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun unitBall.isOpen.measurableSet fun q _ ↦ by ring
  rw [hc2, hc3] at hzero_ball
  linarith

/-! ### Step 2: Extension to `w1p0Submodule` on Interior Balls -/

private def openBall (R : ℝ) : Opens ConfigSpace :=
  ⟨Metric.ball 0 R, Metric.isOpen_ball⟩

private theorem openBall_le_unitBall {R : ℝ} (hR : R ≤ 1) : openBall R ≤ unitBall := by
  change (openBall R : Set ConfigSpace) ⊆ (unitBall : Set ConfigSpace)
  rw [unitBall_coe]
  exact Metric.ball_subset_ball hR

private theorem feneWeight_le_on_openBall {R : ℝ} (hR : R < 1) (α : ℝ)
    {q : ConfigSpace} (hq : q ∈ (openBall R : Set ConfigSpace)) :
    feneWeight α q ≤ max 1 ((1 - R ^ 2) ^ α) := by
  have hqR : ‖q‖ < R := by simpa [openBall, Metric.mem_ball, dist_zero_right] using hq
  have hR0 : 0 < R := (norm_nonneg q).trans_lt hqR
  have h1R : 0 < 1 - R ^ 2 := by nlinarith
  have hle : 1 - R ^ 2 ≤ 1 - ‖q‖ ^ 2 := by nlinarith [norm_nonneg q]
  rw [feneWeight_def]
  rcases le_or_gt 0 α with hα | hα
  · exact (Real.rpow_le_one (h1R.le.trans hle) (one_sub_norm_sq_le_one q) hα).trans
      (le_max_left _ _)
  · exact (Real.rpow_le_rpow_of_nonpos h1R hle hα.le).trans (le_max_right _ _)

private theorem memLp_boundedMul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure ConfigSpace} {T : ConfigSpace → E →L[ℝ] ℝ}
    (hT_meas : ∀ f : Lp E 2 μ, AEStronglyMeasurable (fun q ↦ T q (f q)) μ)
    {M : ℝ} (hT_bound : ∀ᵐ q ∂μ, ∀ x : E, |T q x| ≤ M * ‖x‖) (f : Lp E 2 μ) :
    MemLp (fun q ↦ T q (f q)) 2 μ := by
  refine memLp_two_of_integrable_sq (hT_meas f) ?_
  refine ((Lp.memLp f).norm.integrable_sq.const_mul (M ^ 2)).mono' ((hT_meas f).pow 2) ?_
  filter_upwards [hT_bound] with q hq
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 := hq (f q)
  calc (T q (f q)) ^ 2 = |T q (f q)| ^ 2 := (sq_abs _).symm
    _ ≤ (M * ‖f q‖) ^ 2 := by gcongr
    _ = M ^ 2 * ‖f q‖ ^ 2 := mul_pow _ _ _

private def mkBoundedMulLpCLM {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure ConfigSpace} (T : ConfigSpace → E →L[ℝ] ℝ)
    (hT_meas : ∀ f : Lp E 2 μ, AEStronglyMeasurable (fun q ↦ T q (f q)) μ)
    {M : ℝ} (hM : 0 ≤ M) (hT_bound : ∀ᵐ q ∂μ, ∀ x : E, |T q x| ≤ M * ‖x‖) :
    Lp E 2 μ →L[ℝ] Lp ℝ 2 μ := by
  let hmem := fun f ↦ memLp_boundedMul hT_meas hT_bound f
  refine LinearMap.mkContinuous
    { toFun := fun f ↦ (hmem f).toLp (fun q ↦ T q (f q))
      map_add' := fun f g ↦ by
        refine Lp.ext_iff.mpr ?_
        filter_upwards [(hmem (f + g)).coeFn_toLp, (hmem f).coeFn_toLp, (hmem g).coeFn_toLp,
          Lp.coeFn_add f g, Lp.coeFn_add ((hmem f).toLp _) ((hmem g).toLp _)]
          with q h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h4 h5
        rw [h1, h4, map_add, h5, h2, h3]
      map_smul' := fun c f ↦ by
        refine Lp.ext_iff.mpr ?_
        filter_upwards [(hmem (c • f)).coeFn_toLp, (hmem f).coeFn_toLp,
          Lp.coeFn_smul c f, Lp.coeFn_smul c ((hmem f).toLp _)] with q h1 h2 h3 h4
        simp only [RingHom.id_apply, Pi.smul_apply] at h3 h4 ⊢
        rw [h1, h3, map_smul, h4, h2] }
    M fun f ↦ ?_
  change ‖(hmem f).toLp (fun q ↦ T q (f q))‖ ≤ M * ‖f‖
  have hsq : ‖(hmem f).toLp (fun q ↦ T q (f q))‖ ^ 2 ≤ (M * ‖f‖) ^ 2 := by
    have hL : ‖(hmem f).toLp (fun q ↦ T q (f q))‖ ^ 2 = ∫ q, (T q (f q)) ^ 2 ∂μ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hmem f).coeFn_toLp] with q hq
      simp only [hq, RCLike.inner_apply, conj_trivial, sq]
    have hR : ‖f‖ ^ 2 = ∫ q, ‖f q‖ ^ 2 ∂μ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (Filter.Eventually.of_forall fun q ↦ real_inner_self_eq_norm_sq (f q))
    rw [hL, mul_pow, hR, ← integral_const_mul]
    refine integral_mono_ae ((hmem f).norm.integrable_sq.congr
        (Filter.Eventually.of_forall fun q ↦ by simp only [Real.norm_eq_abs, sq_abs]))
      ((Lp.memLp f).norm.integrable_sq.const_mul (M ^ 2)) ?_
    filter_upwards [hT_bound] with q hq
    calc (T q (f q)) ^ 2 = |T q (f q)| ^ 2 := (sq_abs _).symm
      _ ≤ (M * ‖f q‖) ^ 2 := by gcongr; exact hq (f q)
      _ = M ^ 2 * ‖f q‖ ^ 2 := mul_pow _ _ _
  nlinarith [norm_nonneg ((hmem f).toLp (fun q ↦ T q (f q))),
    mul_nonneg hM (norm_nonneg f)]

private theorem continuous_inner_mul_lp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure ConfigSpace} (T : ConfigSpace → E →L[ℝ] ℝ)
    (hT_meas : ∀ f : Lp E 2 μ, AEStronglyMeasurable (fun q ↦ T q (f q)) μ)
    {M : ℝ} (hM : 0 ≤ M) (hT_bound : ∀ᵐ q ∂μ, ∀ x : E, |T q x| ≤ M * ‖x‖) :
    Continuous (fun p : Lp ℝ 2 μ × Lp E 2 μ ↦ ∫ q, p.1 q * T q (p.2 q) ∂μ) := by
  let L := mkBoundedMulLpCLM T hT_meas hM hT_bound
  refine (continuous_fst.inner (L.continuous.comp continuous_snd)).congr fun p ↦ ?_
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_boundedMul hT_meas hT_bound p.2).coeFn_toLp] with q hq
  change ⟪p.1 q, ((memLp_boundedMul hT_meas hT_bound p.2).toLp (fun q ↦ T q (p.2 q)) :
    ConfigSpace → ℝ) q⟫_ℝ = p.1 q * T q (p.2 q)
  rw [hq, RCLike.inner_apply, conj_trivial, mul_comm]

private theorem shen_identity_w1p0 {R : ℝ} (hR : R < 1) (s : ℝ)
    {v : W1p volume (openBall R) 2} (hv : v ∈ w1p0Submodule volume (openBall R) 2) :
    (∫ q in (openBall R : Set ConfigSpace),
        W1p.value v q * ⟪q, W1p.gradient v q⟫_ℝ * feneWeight (s - 1) q) =
      (s - 1) * (∫ q in (openBall R : Set ConfigSpace),
        ‖q‖ ^ 2 * (W1p.value v q) ^ 2 * feneWeight (s - 2) q) -
      (3 / 2 : ℝ) * (∫ q in (openBall R : Set ConfigSpace),
        (W1p.value v q) ^ 2 * feneWeight (s - 1) q) := by
  set μ := volume.restrict (openBall R : Set ConfigSpace)
  let M1 := max 1 ((1 - R ^ 2) ^ (s - 1))
  let M2 := max 1 ((1 - R ^ 2) ^ (s - 2))
  have hM1 : 0 ≤ M1 := le_trans zero_le_one (le_max_left _ _)
  have hM2 : 0 ≤ M2 := le_trans zero_le_one (le_max_left _ _)
  have hc1 : Continuous (fun w : W1p volume (openBall R) 2 ↦
      ∫ q in (openBall R : Set ConfigSpace),
        W1p.value w q * ⟪q, W1p.gradient w q⟫_ℝ * feneWeight (s - 1) q) := by
    refine ((continuous_inner_mul_lp (μ := μ) (fun q ↦ feneWeight (s - 1) q • innerSL ℝ q)
      (fun f ↦ (measurable_feneWeight (s - 1)).aestronglyMeasurable.mul
        (continuous_id.aestronglyMeasurable.inner (Lp.aestronglyMeasurable f))) hM1 (by
        filter_upwards [ae_restrict_mem (openBall R).isOpen.measurableSet] with q hq x
        have hq1 : ‖q‖ ≤ 1 := (mem_unitBall_iff.mp (openBall_le_unitBall hR.le hq)).le
        simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul,
          abs_mul, abs_of_nonneg (feneWeight_nonneg (openBall_le_unitBall hR.le hq))]
        calc feneWeight (s - 1) q * |⟪q, x⟫_ℝ|
            ≤ M1 * (‖q‖ * ‖x‖) := by
              gcongr
              · exact feneWeight_le_on_openBall hR (s - 1) hq
              · exact abs_real_inner_le_norm q x
          _ ≤ M1 * (1 * ‖x‖) := by gcongr
          _ = M1 * ‖x‖ := by ring)).comp
      (W1p.valueL.continuous.prodMk W1p.gradientL.continuous)).congr fun w ↦ ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
    simp only [W1p.valueL_apply, W1p.gradientL_apply, FunLike.coe_smul, Pi.smul_apply,
      innerSL_apply_apply, smul_eq_mul]; ring
  have hc2 : Continuous (fun w : W1p volume (openBall R) 2 ↦
      ∫ q in (openBall R : Set ConfigSpace),
        ‖q‖ ^ 2 * (W1p.value w q) ^ 2 * feneWeight (s - 2) q) := by
    refine ((continuous_inner_mul_lp (μ := μ)
      (fun q ↦ (‖q‖ ^ 2 * feneWeight (s - 2) q) • ContinuousLinearMap.id ℝ ℝ)
      (fun f ↦ ((continuous_norm.measurable.pow_const 2).mul
        (measurable_feneWeight (s - 2))).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
      hM2 (by
        filter_upwards [ae_restrict_mem (openBall R).isOpen.measurableSet] with q hq x
        have hq1 : ‖q‖ ≤ 1 := (mem_unitBall_iff.mp (openBall_le_unitBall hR.le hq)).le
        have hw0 : 0 ≤ feneWeight (s - 2) q := feneWeight_nonneg (openBall_le_unitBall hR.le hq)
        simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
          abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) hw0), Real.norm_eq_abs]
        calc ‖q‖ ^ 2 * feneWeight (s - 2) q * |x| ≤ 1 ^ 2 * M2 * |x| := by
              gcongr; exact feneWeight_le_on_openBall hR (s - 2) hq
          _ = M2 * |x| := by ring)).comp
      (W1p.valueL.continuous.prodMk W1p.valueL.continuous)).congr fun w ↦ ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
    simp only [W1p.valueL_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul]; ring
  have hc3 : Continuous (fun w : W1p volume (openBall R) 2 ↦
      ∫ q in (openBall R : Set ConfigSpace), (W1p.value w q) ^ 2 * feneWeight (s - 1) q) := by
    refine ((continuous_inner_mul_lp (μ := μ)
      (fun q ↦ feneWeight (s - 1) q • ContinuousLinearMap.id ℝ ℝ)
      (fun f ↦ (measurable_feneWeight (s - 1)).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
      hM1 (by
        filter_upwards [ae_restrict_mem (openBall R).isOpen.measurableSet] with q hq x
        simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
          abs_mul, abs_of_nonneg (feneWeight_nonneg (openBall_le_unitBall hR.le hq)),
          Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (feneWeight_le_on_openBall hR (s - 1) hq)
          (abs_nonneg x))).comp
      (W1p.valueL.continuous.prodMk W1p.valueL.continuous)).congr fun w ↦ ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
    simp only [W1p.valueL_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul]; ring
  have hS_closed : IsClosed {w : W1p volume (openBall R) 2 |
      (∫ q in (openBall R : Set ConfigSpace),
          W1p.value w q * ⟪q, W1p.gradient w q⟫_ℝ * feneWeight (s - 1) q) =
        (s - 1) * (∫ q in (openBall R : Set ConfigSpace),
          ‖q‖ ^ 2 * (W1p.value w q) ^ 2 * feneWeight (s - 2) q) -
        (3 / 2 : ℝ) * (∫ q in (openBall R : Set ConfigSpace),
          (W1p.value w q) ^ 2 * feneWeight (s - 1) q)} :=
    isClosed_eq hc1 ((continuous_const.mul hc2).sub (continuous_const.mul hc3))
  exact w1p0Submodule_subset_of_isClosed hS_closed (fun φ ↦ by
    let φ' : 𝓓(unitBall, ℝ) :=
      TestFunction.mk (φ : ConfigSpace → ℝ) φ.contDiff φ.hasCompactSupport
        (φ.tsupport_subset.trans (openBall_le_unitBall hR.le))
    have hval := W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ
    have hgrad : ∀ᵐ q ∂μ, W1p.gradient (W1p.ofTestFunctionₗ volume (openBall R) 2 φ) q =
        gradient (φ : ConfigSpace → ℝ) q := by
      rw [W1p.gradient_ofTestFunctionₗ]; exact gradientTestFunctionLp_apply_ae (mu := volume) 2 φ
    have hext : ∀ (g : ConfigSpace → ℝ),
        (∀ q ∈ (unitBall : Set ConfigSpace), q ∉ (openBall R : Set ConfigSpace) → g q = 0) →
        ∫ q in (openBall R : Set ConfigSpace), g q = ∫ q in (unitBall : Set ConfigSpace), g q :=
      fun _ hg ↦ (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero unitBall.isOpen.measurableSet
        (openBall_le_unitBall hR.le) fun q hq ↦ hg q hq.1 hq.2).symm
    have h0_out : ∀ q, q ∉ (openBall R : Set ConfigSpace) → (φ : ConfigSpace → ℝ) q = 0 :=
      fun q hq ↦ image_eq_zero_of_notMem_tsupport fun ht ↦ hq (φ.tsupport_subset ht)
    have hI1 : ∫ q in (openBall R : Set ConfigSpace),
        W1p.value (W1p.ofTestFunctionₗ volume (openBall R) 2 φ) q *
          ⟪q, W1p.gradient (W1p.ofTestFunctionₗ volume (openBall R) 2 φ) q⟫_ℝ *
          feneWeight (s - 1) q =
        ∫ q in (openBall R : Set ConfigSpace), (φ : ConfigSpace → ℝ) q *
          ⟪q, gradient (φ : ConfigSpace → ℝ) q⟫_ℝ * feneWeight (s - 1) q :=
      integral_congr_ae (by filter_upwards [hval, hgrad] with q h1 h2; rw [h1, h2])
    have hI2 : ∫ q in (openBall R : Set ConfigSpace),
        ‖q‖ ^ 2 * (W1p.value (W1p.ofTestFunctionₗ volume (openBall R) 2 φ) q) ^ 2 *
          feneWeight (s - 2) q =
        ∫ q in (openBall R : Set ConfigSpace),
          ‖q‖ ^ 2 * ((φ : ConfigSpace → ℝ) q) ^ 2 * feneWeight (s - 2) q :=
      integral_congr_ae (by filter_upwards [hval] with q h1; rw [h1])
    have hI3 : ∫ q in (openBall R : Set ConfigSpace),
        (W1p.value (W1p.ofTestFunctionₗ volume (openBall R) 2 φ) q) ^ 2 * feneWeight (s - 1) q =
        ∫ q in (openBall R : Set ConfigSpace),
          ((φ : ConfigSpace → ℝ) q) ^ 2 * feneWeight (s - 1) q :=
      integral_congr_ae (by filter_upwards [hval] with q h1; rw [h1])
    change (∫ q in (openBall R : Set ConfigSpace), _) = _
    rw [hI1, hI2, hI3,
      hext _ (fun q _ hq ↦ by simp [h0_out q hq]),
      hext _ (fun q _ hq ↦ by simp [h0_out q hq]),
      hext _ (fun q _ hq ↦ by simp [h0_out q hq])]
    simpa [φ', TestFunction.coe_mk] using shen_identity_testFunction s φ') hv

/-! ### Step 3: Smooth Radial Cutoff and Cutoff Shen Identity -/

private def radialCutoff (δ : ℝ) (q : ConfigSpace) : ℝ :=
  Real.smoothTransition ((1 - ‖q‖ ^ 2) / δ - 1)

private theorem contDiff_radialCutoff (δ : ℝ) : ContDiff ℝ ∞ (radialCutoff δ) :=
  Real.smoothTransition.contDiff.comp
    (((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const δ).sub contDiff_const)

private theorem radialCutoff_nonneg (δ : ℝ) (q : ConfigSpace) : 0 ≤ radialCutoff δ q :=
  Real.smoothTransition.nonneg _

private theorem radialCutoff_le_one (δ : ℝ) (q : ConfigSpace) : radialCutoff δ q ≤ 1 :=
  Real.smoothTransition.le_one _

private theorem radialCutoff_sq_le_one (δ : ℝ) (q : ConfigSpace) : (radialCutoff δ q) ^ 2 ≤ 1 := by
  have h0 := radialCutoff_nonneg δ q; have h1 := radialCutoff_le_one δ q; nlinarith

private theorem radialCutoff_eq_zero_of_le {δ : ℝ} (hδ : 0 < δ) {q : ConfigSpace}
    (hq : 1 - ‖q‖ ^ 2 ≤ δ) : radialCutoff δ q = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((div_le_one hδ).mpr hq))

private theorem radialCutoff_eq_one_of_ge {δ : ℝ} (hδ : 0 < δ) {q : ConfigSpace}
    (hq : 2 * δ ≤ 1 - ‖q‖ ^ 2) : radialCutoff δ q = 1 :=
  Real.smoothTransition.one_of_one_le <| by
    rw [le_sub_iff_add_le, one_add_one_eq_two, le_div_iff₀ hδ]
    linarith

private theorem hasGradientAt_radialCutoff (δ : ℝ) (q : ConfigSpace) :
    HasGradientAt (radialCutoff δ)
      ((-(2 / δ) * deriv Real.smoothTransition ((1 - ‖q‖ ^ 2) / δ - 1)) • q) q := by
  have h1 : HasFDerivAt (fun x : ConfigSpace ↦ (1 - ‖x‖ ^ 2) / δ - 1)
      ((1 / δ) • innerSL ℝ (-(2 : ℝ) • q)) q := by
    have h := ((hasFDerivAt_one_sub_norm_sq q).const_mul (1 / δ)).sub_const 1
    convert h using 1
    ext x; simp [div_eq_inv_mul]
  rw [hasGradientAt_iff_hasFDerivAt]
  have hst : HasFDerivAt (radialCutoff δ)
      (deriv Real.smoothTransition ((1 - ‖q‖ ^ 2) / δ - 1) •
        ((1 / δ) • innerSL ℝ (-(2 : ℝ) • q))) q :=
    h1.smoothTransition
  convert hst using 1
  ext v
  simp only [FunLike.coe_smul, Pi.smul_apply, InnerProductSpace.toDual_apply_apply,
    innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
  ring

private theorem gradient_radialCutoff (δ : ℝ) (q : ConfigSpace) :
    gradient (radialCutoff δ) q =
      (-(2 / δ) * deriv Real.smoothTransition ((1 - ‖q‖ ^ 2) / δ - 1)) • q :=
  (hasGradientAt_radialCutoff δ q).gradient

private theorem continuous_gradient_radialCutoff (δ : ℝ) :
    Continuous (gradient (radialCutoff δ)) := by
  have h : gradient (radialCutoff δ) = fun q ↦
      (-(2 / δ) * deriv Real.smoothTransition ((1 - ‖q‖ ^ 2) / δ - 1)) • q :=
    funext (gradient_radialCutoff δ)
  rw [h]
  exact (continuous_const.mul
    (((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).comp
      (((continuous_const.sub (continuous_norm.pow 2)).div_const δ).sub continuous_const))).smul
    continuous_id

private theorem inner_gradient_radialCutoff_nonpos {δ : ℝ} (hδ : 0 < δ) (q : ConfigSpace) :
    ⟪q, gradient (radialCutoff δ) q⟫_ℝ ≤ 0 := by
  rw [gradient_radialCutoff, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hderiv : 0 ≤ deriv Real.smoothTransition ((1 - ‖q‖ ^ 2) / δ - 1) :=
    Real.smoothTransition.monotone.deriv_nonneg
  have hpos : 0 ≤ (2 / δ) * deriv Real.smoothTransition ((1 - ‖q‖ ^ 2) / δ - 1) * ‖q‖ ^ 2 :=
    by positivity
  linarith

private theorem support_radialCutoff_subset_closedBall {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    Function.support (radialCutoff δ) ⊆ Metric.closedBall (0 : ConfigSpace) (Real.sqrt (1 - δ)) :=
  fun q hq ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    push Not at hgt
    have hsq : 1 - δ < ‖q‖ ^ 2 := by
      have h1 := Real.sq_sqrt (by linarith : 0 ≤ 1 - δ)
      nlinarith [Real.sqrt_nonneg (1 - δ)]
    exact hq (radialCutoff_eq_zero_of_le hδ (by linarith))

private theorem tsupport_radialCutoff_subset_openBall {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    tsupport (radialCutoff δ) ⊆ (openBall (Real.sqrt (1 - δ / 2)) : Set ConfigSpace) := by
  refine (closure_minimal (support_radialCutoff_subset_closedBall hδ hδ1)
    Metric.isClosed_closedBall).trans fun q hq ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right] at hq
  change ‖q - 0‖ < Real.sqrt (1 - δ / 2)
  rw [sub_zero]
  exact hq.trans_lt (Real.sqrt_lt_sqrt (by linarith) (by linarith))

private theorem integrable_cutoff_sq_feneWeight {s : ℝ} (hs : 1 < s) (u : FeneH1 s)
    {δ : ℝ} (hδ : 0 < δ) (hδ4 : δ < 1 / 4) (α : ℝ) :
    Integrable (fun q ↦ (radialCutoff δ q * WeightedH1.value u q) ^ 2 * feneWeight α q)
      (volume.restrict (unitBall : Set ConfigSpace)) := by
  let R : ℝ := Real.sqrt (1 - δ / 2)
  have hR_lt : R < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  let Mw := max 1 ((1 - R ^ 2) ^ α)
  have hc : 0 < (δ / 2) ^ s := Real.rpow_pos_of_pos (by linarith) s
  have hu2_s := integrable_sq_real_feneWeight_of_memLp (Lp.memLp (WeightedH1.value u))
  refine (hu2_s.const_mul (Mw / (δ / 2) ^ s)).mono'
    ((((contDiff_radialCutoff δ).continuous.aestronglyMeasurable.mul
      (aestronglyMeasurable_vol_of_fene (Lp.aestronglyMeasurable (WeightedH1.value u)))).pow 2).mul
      (measurable_feneWeight α).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem unitBall.isOpen.measurableSet] with q hq
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (feneWeight_nonneg hq))]
  by_cases hqR : q ∈ (openBall R : Set ConfigSpace)
  · have hR_sq : R ^ 2 = 1 - δ / 2 := Real.sq_sqrt (by linarith)
    have hqR' : ‖q‖ < R := by simpa [openBall, Metric.mem_ball, dist_zero_right] using hqR
    have hlow : (δ / 2) ^ s ≤ feneWeight s q := by
      rw [feneWeight_def]
      exact Real.rpow_le_rpow (by positivity) (by nlinarith [norm_nonneg q]) (by linarith)
    have hχ1 := radialCutoff_sq_le_one δ q
    calc (radialCutoff δ q * WeightedH1.value u q) ^ 2 * feneWeight α q
        = (radialCutoff δ q) ^ 2 * (WeightedH1.value u q) ^ 2 * feneWeight α q := by ring
      _ ≤ 1 * (WeightedH1.value u q) ^ 2 * Mw := by
          have hw0 := feneWeight_nonneg (s := α) hq
          have hwM := feneWeight_le_on_openBall hR_lt α hqR
          gcongr
      _ = (Mw / (δ / 2) ^ s) * ((WeightedH1.value u q) ^ 2 * (δ / 2) ^ s) := by
          field_simp [hc.ne']
      _ ≤ (Mw / (δ / 2) ^ s) * ((WeightedH1.value u q) ^ 2 * feneWeight s q) := by gcongr
  · have h0 : radialCutoff δ q = 0 :=
      image_eq_zero_of_notMem_tsupport fun ht ↦
        hqR (tsupport_radialCutoff_subset_openBall hδ (by linarith) ht)
    simp only [h0, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact mul_nonneg (div_nonneg (le_trans zero_le_one (le_max_left _ _)) hc.le)
      (mul_nonneg (sq_nonneg _) (feneWeight_nonneg hq))

private theorem shen_identity_cutoff {s : ℝ} (hs : 1 < s) (u : FeneH1 s)
    {δ : ℝ} (hδ : 0 < δ) (hδ4 : δ < 1 / 4) :
    (∫ q in (unitBall : Set ConfigSpace),
        (radialCutoff δ q) ^ 2 * WeightedH1.value u q * ⟪q, WeightedH1.gradient u q⟫_ℝ *
          feneWeight (s - 1) q) +
      (∫ q in (unitBall : Set ConfigSpace),
        radialCutoff δ q * (WeightedH1.value u q) ^ 2 * ⟪q, gradient (radialCutoff δ) q⟫_ℝ *
          feneWeight (s - 1) q) =
      (s - 1) * (∫ q in (unitBall : Set ConfigSpace),
        ‖q‖ ^ 2 * (radialCutoff δ q * WeightedH1.value u q) ^ 2 * feneWeight (s - 2) q) -
      (3 / 2 : ℝ) * (∫ q in (unitBall : Set ConfigSpace),
        (radialCutoff δ q * WeightedH1.value u q) ^ 2 * feneWeight (s - 1) q) := by
  let R : ℝ := Real.sqrt (1 - δ / 2)
  have hR_sq : R ^ 2 = 1 - δ / 2 := Real.sq_sqrt (by linarith)
  have hR_lt : R < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hB_le : openBall R ≤ unitBall := openBall_le_unitBall hR_lt.le
  have hmem_vol : ∀ {E : Type} [NormedAddCommGroup E] {f : ConfigSpace → E},
      MemLp f 2 (feneMeasure s) → MemLp f 2 (volume.restrict (openBall R : Set ConfigSpace)) := by
    intro E _ f hf
    have hmeas : AEStronglyMeasurable f (volume.restrict (openBall R : Set ConfigSpace)) :=
      (aestronglyMeasurable_vol_of_fene hf.aestronglyMeasurable).mono_measure
        (Measure.restrict_mono hB_le le_rfl)
    refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
    have hf2 := (integrable_sq_feneWeight_of_memLp hf).mono_measure
      (Measure.restrict_mono hB_le le_rfl)
    have hc : 0 < (δ / 2) ^ s := Real.rpow_pos_of_pos (by linarith) s
    refine (hf2.const_mul ((δ / 2) ^ s)⁻¹).mono' (hmeas.norm.pow 2) ?_
    filter_upwards [ae_restrict_mem (openBall R).isOpen.measurableSet] with q hq
    have hqR : ‖q‖ < R := by simpa [openBall, Metric.mem_ball, dist_zero_right] using hq
    have hlow : (δ / 2) ^ s ≤ feneWeight s q := by
      rw [feneWeight_def]
      exact Real.rpow_le_rpow (by positivity) (by nlinarith [norm_nonneg q]) (by linarith)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc ‖f q‖ ^ 2 = ((δ / 2) ^ s)⁻¹ * (‖f q‖ ^ 2 * (δ / 2) ^ s) := by field_simp [hc.ne']
      _ ≤ ((δ / 2) ^ s)⁻¹ * (‖f q‖ ^ 2 * feneWeight s q) := by gcongr
  have hu_mem := hmem_vol (by rw [feneMeasure_def]; exact Lp.memLp (WeightedH1.value u))
  have hg_mem := hmem_vol (by rw [feneMeasure_def]; exact Lp.memLp (WeightedH1.gradient u))
  have hwd_R : HasWeakFDerivOn volume (openBall R) (hu_mem.toLp (WeightedH1.value u))
      (fun q ↦ innerSL ℝ (hg_mem.toLp (WeightedH1.gradient u) q)) := by
    have h0 := (WeightedH1.hasWeakFDerivOn u (aemeasurable_feneWeight s)
      (ae_pos_feneWeight s)).mono hB_le
    refine (h0.congr_ae hu_mem.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hg_mem.coeFn_toLp] with q hq; rw [hq]
  let uR : W1p volume (openBall R) 2 := W1p.mk (hu_mem.toLp _) (hg_mem.toLp _) hwd_R
  obtain ⟨L, hL⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  let M : ℝ := max 1 ((2 / δ) * L)
  have hM : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
  have hψM : ∀ q ∈ (openBall R : Set ConfigSpace), |radialCutoff δ q| ≤ M := fun q _ ↦ by
    rw [abs_of_nonneg (radialCutoff_nonneg δ q)]
    exact (radialCutoff_le_one δ q).trans (le_max_left _ _)
  have hgradM : ∀ q ∈ (openBall R : Set ConfigSpace), ‖gradient (radialCutoff δ) q‖ ≤ M :=
    fun q hq ↦ by
      have hq1 : ‖q‖ ≤ 1 := (mem_unitBall_iff.mp (hB_le hq)).le
      rw [gradient_radialCutoff, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_pos (div_pos two_pos hδ)]
      calc (2 / δ) * |deriv Real.smoothTransition ((1 - ‖q‖ ^ 2) / δ - 1)| * ‖q‖
          ≤ (2 / δ) * L * 1 := by
            gcongr; simpa [Real.norm_eq_abs] using hL ((1 - ‖q‖ ^ 2) / δ - 1)
        _ = (2 / δ) * L := mul_one _
        _ ≤ M := le_max_right _ _
  let vδ := W1p.contDiffSMul (radialCutoff δ) (contDiff_radialCutoff δ) hM hψM hgradM uR
  have hid := shen_identity_w1p0 hR_lt s
    (W1p.contDiffSMul_mem_w1p0Submodule_of_hasCompactSupport (by simp) (contDiff_radialCutoff δ)
      hM hψM hgradM
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
        (support_radialCutoff_subset_closedBall hδ (by linarith)))
      (tsupport_radialCutoff_subset_openBall hδ (by linarith)) uR)
  have huR_val : W1p.value uR =ᵐ[volume.restrict (openBall R : Set ConfigSpace)]
      WeightedH1.value u := by rw [W1p.value_mk]; exact hu_mem.coeFn_toLp
  have huR_grad : W1p.gradient uR =ᵐ[volume.restrict (openBall R : Set ConfigSpace)]
      WeightedH1.gradient u := by rw [W1p.gradient_mk]; exact hg_mem.coeFn_toLp
  have hvδ_val : ∀ᵐ q ∂volume.restrict (openBall R : Set ConfigSpace),
      W1p.value vδ q = radialCutoff δ q * WeightedH1.value u q := by
    filter_upwards [W1p.value_contDiffSMul_ae (contDiff_radialCutoff δ) hM hψM hgradM uR,
      huR_val] with q h1 h2; rw [h1, h2, smul_eq_mul]
  have hvδ_grad : ∀ᵐ q ∂volume.restrict (openBall R : Set ConfigSpace),
      W1p.gradient vδ q = radialCutoff δ q • WeightedH1.gradient u q +
        WeightedH1.value u q • gradient (radialCutoff δ) q := by
    filter_upwards [W1p.gradient_contDiffSMul_ae (contDiff_radialCutoff δ) hM hψM hgradM uR,
      huR_val, huR_grad] with q h1 h2 h3; rw [h1, h2, h3]
  have hvanish : ∀ q ∈ (unitBall : Set ConfigSpace), q ∉ (openBall R : Set ConfigSpace) →
      radialCutoff δ q = 0 := fun q _ hq ↦
    image_eq_zero_of_notMem_tsupport fun ht ↦
      hq (tsupport_radialCutoff_subset_openBall hδ (by linarith) ht)
  let Mw := max 1 ((1 - R ^ 2) ^ (s - 1))
  have hint_A : Integrable (fun q ↦ (radialCutoff δ q) ^ 2 * WeightedH1.value u q *
      ⟪q, WeightedH1.gradient u q⟫_ℝ * feneWeight (s - 1) q)
      (volume.restrict (openBall R : Set ConfigSpace)) := by
    have hdom : Integrable (fun q ↦ Mw * (|WeightedH1.value u q| * ‖WeightedH1.gradient u q‖))
        (volume.restrict (openBall R : Set ConfigSpace)) :=
      ((hu_mem.integrable_mul hg_mem.norm).norm.const_mul Mw).congr
        (Filter.Eventually.of_forall fun q ↦ by
          simp only [Real.norm_eq_abs, Pi.mul_apply, abs_mul, abs_norm])
    refine hdom.mono' (((((contDiff_radialCutoff δ).continuous.pow 2).aestronglyMeasurable.mul
      hu_mem.aestronglyMeasurable).mul
      (continuous_id.aestronglyMeasurable.inner hg_mem.aestronglyMeasurable)).mul
      (measurable_feneWeight (s - 1)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (openBall R).isOpen.measurableSet] with q hq
    have hq1 : ‖q‖ ≤ 1 := (mem_unitBall_iff.mp (hB_le hq)).le
    have hχ1 := radialCutoff_sq_le_one δ q
    have hw0 := feneWeight_nonneg (s := s - 1) (hB_le hq)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg hw0]
    calc (radialCutoff δ q) ^ 2 * |WeightedH1.value u q| * |⟪q, WeightedH1.gradient u q⟫_ℝ| *
            feneWeight (s - 1) q
        ≤ 1 * |WeightedH1.value u q| * (‖q‖ * ‖WeightedH1.gradient u q‖) * Mw := by
          gcongr
          · exact abs_real_inner_le_norm q _
          · exact feneWeight_le_on_openBall hR_lt (s - 1) hq
      _ ≤ 1 * |WeightedH1.value u q| * (1 * ‖WeightedH1.gradient u q‖) * Mw := by gcongr
      _ = Mw * (|WeightedH1.value u q| * ‖WeightedH1.gradient u q‖) := by ring
  have hint_B : Integrable (fun q ↦ radialCutoff δ q * (WeightedH1.value u q) ^ 2 *
      ⟪q, gradient (radialCutoff δ) q⟫_ℝ * feneWeight (s - 1) q)
      (volume.restrict (openBall R : Set ConfigSpace)) := by
    have hu2 : Integrable (fun q ↦ (WeightedH1.value u q) ^ 2)
        (volume.restrict (openBall R : Set ConfigSpace)) :=
      hu_mem.norm.integrable_sq.congr (Filter.Eventually.of_forall fun q ↦ by
        simp only [Real.norm_eq_abs, sq_abs])
    refine (hu2.const_mul (M * Mw)).mono'
      ((((contDiff_radialCutoff δ).continuous.aestronglyMeasurable.mul
        (hu_mem.aestronglyMeasurable.pow 2)).mul
        (continuous_id.aestronglyMeasurable.inner
          (continuous_gradient_radialCutoff δ).aestronglyMeasurable)).mul
        (measurable_feneWeight (s - 1)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (openBall R).isOpen.measurableSet] with q hq
    have hq1 : ‖q‖ ≤ 1 := (mem_unitBall_iff.mp (hB_le hq)).le
    have hw0 := feneWeight_nonneg (s := s - 1) (hB_le hq)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (radialCutoff_nonneg δ q), abs_of_nonneg (sq_nonneg _), abs_of_nonneg hw0]
    calc radialCutoff δ q * (WeightedH1.value u q) ^ 2 * |⟪q, gradient (radialCutoff δ) q⟫_ℝ| *
            feneWeight (s - 1) q
        ≤ 1 * (WeightedH1.value u q) ^ 2 * (‖q‖ * ‖gradient (radialCutoff δ) q‖) * Mw := by
          gcongr
          · exact radialCutoff_le_one δ q
          · exact abs_real_inner_le_norm q _
          · exact feneWeight_le_on_openBall hR_lt (s - 1) hq
      _ ≤ 1 * (WeightedH1.value u q) ^ 2 * (1 * M) * Mw := by gcongr; exact hgradM q hq
      _ = M * Mw * (WeightedH1.value u q) ^ 2 := by ring
  have hext : ∀ (g : ConfigSpace → ℝ),
      (∀ q ∈ (unitBall : Set ConfigSpace), q ∉ (openBall R : Set ConfigSpace) → g q = 0) →
      ∫ q in (openBall R : Set ConfigSpace), g q = ∫ q in (unitBall : Set ConfigSpace), g q :=
    fun _ hg ↦ (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero unitBall.isOpen.measurableSet
      hB_le fun q hq ↦ hg q hq.1 hq.2).symm
  have hLHS : ∫ q in (openBall R : Set ConfigSpace),
        W1p.value vδ q * ⟪q, W1p.gradient vδ q⟫_ℝ * feneWeight (s - 1) q =
      (∫ q in (unitBall : Set ConfigSpace), (radialCutoff δ q) ^ 2 * WeightedH1.value u q *
        ⟪q, WeightedH1.gradient u q⟫_ℝ * feneWeight (s - 1) q) +
      (∫ q in (unitBall : Set ConfigSpace), radialCutoff δ q * (WeightedH1.value u q) ^ 2 *
        ⟪q, gradient (radialCutoff δ) q⟫_ℝ * feneWeight (s - 1) q) := by
    have h1 : ∫ q in (openBall R : Set ConfigSpace),
        W1p.value vδ q * ⟪q, W1p.gradient vδ q⟫_ℝ * feneWeight (s - 1) q =
        ∫ q in (openBall R : Set ConfigSpace),
          ((radialCutoff δ q) ^ 2 * WeightedH1.value u q * ⟪q, WeightedH1.gradient u q⟫_ℝ *
            feneWeight (s - 1) q + radialCutoff δ q * (WeightedH1.value u q) ^ 2 *
              ⟪q, gradient (radialCutoff δ) q⟫_ℝ * feneWeight (s - 1) q) :=
      integral_congr_ae (by
        filter_upwards [hvδ_val, hvδ_grad] with q h1 h2
        rw [h1, h2, inner_add_right, real_inner_smul_right, real_inner_smul_right]; ring)
    rw [h1, integral_add hint_A hint_B]
    congr 1 <;> exact hext _ fun q hqu hqR ↦ by simp [hvanish q hqu hqR]
  have hR1 : ∫ q in (openBall R : Set ConfigSpace),
        ‖q‖ ^ 2 * (W1p.value vδ q) ^ 2 * feneWeight (s - 2) q =
      ∫ q in (unitBall : Set ConfigSpace),
        ‖q‖ ^ 2 * (radialCutoff δ q * WeightedH1.value u q) ^ 2 * feneWeight (s - 2) q :=
    (integral_congr_ae (by filter_upwards [hvδ_val] with q h1; rw [h1])).trans
      (hext _ fun q hqu hqR ↦ by simp [hvanish q hqu hqR])
  have hR2 : ∫ q in (openBall R : Set ConfigSpace), (W1p.value vδ q) ^ 2 * feneWeight (s - 1) q =
      ∫ q in (unitBall : Set ConfigSpace),
        (radialCutoff δ q * WeightedH1.value u q) ^ 2 * feneWeight (s - 1) q :=
    (integral_congr_ae (by filter_upwards [hvδ_val] with q h1; rw [h1])).trans
      (hext _ fun q hqu hqR ↦ by simp [hvanish q hqu hqR])
  rw [← hLHS, ← hR1, ← hR2]
  exact hid

/-! ### Step 4: Uniform Hardy Bound and Fatou Limit -/

private theorem cutoff_hardy_bound {s : ℝ} (hs : 1 < s) (u : FeneH1 s)
    {δ : ℝ} (hδ : 0 < δ) (hδ4 : δ < 1 / 4) :
    ∫ q in (unitBall : Set ConfigSpace),
        (radialCutoff δ q * WeightedH1.value u q) ^ 2 * feneWeight (s - 2) q ≤
      (8 * gammaThreshold s / (s - 1)) * ‖WeightedH1.value u‖ ^ 2 +
        (4 / (s - 1) ^ 2) * ‖WeightedH1.gradient u‖ ^ 2 := by
  let γ : ℝ := 2 * gammaThreshold s
  have hγ_pos : 0 < γ := mul_pos two_pos (gammaThreshold_pos hs)
  have hβ_eq : betaDissipation s γ = (s - 1) / 2 := by
    rw [betaDissipation_def]; have hgt := (gammaThreshold_pos hs).ne'
    dsimp [γ]; field_simp [hgt]; ring
  have hid := shen_identity_cutoff hs u hδ hδ4
  have hB_nonpos :
      ∫ q in (unitBall : Set ConfigSpace),
        radialCutoff δ q * (WeightedH1.value u q) ^ 2 * ⟪q, gradient (radialCutoff δ) q⟫_ℝ *
          feneWeight (s - 1) q ≤ 0 :=
    setIntegral_nonpos unitBall.isOpen.measurableSet fun q hq ↦
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (radialCutoff_nonneg δ q) (sq_nonneg _))
          (inner_gradient_radialCutoff_nonpos hδ q)) (feneWeight_nonneg hq)
  have hu2_s := integrable_sq_real_feneWeight_of_memLp (Lp.memLp (WeightedH1.value u))
  have hg2_s := integrable_sq_feneWeight_of_memLp (Lp.memLp (WeightedH1.gradient u))
  have huv := aestronglyMeasurable_vol_of_fene (Lp.aestronglyMeasurable (WeightedH1.value u))
  have hgv := aestronglyMeasurable_vol_of_fene (Lp.aestronglyMeasurable (WeightedH1.gradient u))
  have hint_s2 := integrable_cutoff_sq_feneWeight hs u hδ hδ4 (s - 2)
  have hint_s1 := integrable_cutoff_sq_feneWeight hs u hδ hδ4 (s - 1)
  have hint_s0 := integrable_cutoff_sq_feneWeight hs u hδ hδ4 s
  have hint_q2 : Integrable (fun q ↦ ‖q‖ ^ 2 * (radialCutoff δ q * WeightedH1.value u q) ^ 2 *
      feneWeight (s - 2) q) (volume.restrict (unitBall : Set ConfigSpace)) := by
    refine hint_s2.mono' (((continuous_norm.measurable.pow_const 2).aestronglyMeasurable.mul
      (((contDiff_radialCutoff δ).continuous.aestronglyMeasurable.mul huv).pow 2)).mul
      (measurable_feneWeight (s - 2)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem unitBall.isOpen.measurableSet] with q hq
    have hq1 : ‖q‖ ≤ 1 := (mem_unitBall_iff.mp hq).le
    have hw0 := feneWeight_nonneg (s := s - 2) hq
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hw0)]
    calc ‖q‖ ^ 2 * (radialCutoff δ q * WeightedH1.value u q) ^ 2 * feneWeight (s - 2) q
        ≤ 1 ^ 2 * (radialCutoff δ q * WeightedH1.value u q) ^ 2 * feneWeight (s - 2) q := by gcongr
      _ = (radialCutoff δ q * WeightedH1.value u q) ^ 2 * feneWeight (s - 2) q := by ring
  have hquad_int :
      ((s - 1) / 2) * (∫ q in (unitBall : Set ConfigSpace),
          (radialCutoff δ q * WeightedH1.value u q) ^ 2 * feneWeight (s - 2) q) ≤
        γ * (∫ q in (unitBall : Set ConfigSpace),
          (radialCutoff δ q * WeightedH1.value u q) ^ 2 * feneWeight s q) +
        (s - 1) * (∫ q in (unitBall : Set ConfigSpace),
          ‖q‖ ^ 2 * (radialCutoff δ q * WeightedH1.value u q) ^ 2 * feneWeight (s - 2) q) -
        (3 / 2 : ℝ) * (∫ q in (unitBall : Set ConfigSpace),
          (radialCutoff δ q * WeightedH1.value u q) ^ 2 * feneWeight (s - 1) q) := by
    have h0q : Integrable (fun q ↦ γ * ((radialCutoff δ q * WeightedH1.value u q) ^ 2 *
        feneWeight s q) + (s - 1) * (‖q‖ ^ 2 * (radialCutoff δ q * WeightedH1.value u q) ^ 2 *
          feneWeight (s - 2) q)) (volume.restrict (unitBall : Set ConfigSpace)) :=
      (hint_s0.const_mul γ).add (hint_q2.const_mul (s - 1))
    rw [← hβ_eq, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_const_mul, ← integral_add (hint_s0.const_mul γ) (hint_q2.const_mul (s - 1)),
      ← integral_sub h0q (hint_s1.const_mul (3 / 2))]
    exact setIntegral_mono_on (hint_s2.const_mul _) (h0q.sub (hint_s1.const_mul (3 / 2)))
      unitBall.isOpen.measurableSet fun q hq ↦
        shen_quad_pointwise hs hγ_pos hq (radialCutoff δ q * WeightedH1.value u q)
  have hpt_abs : ∀ q ∈ (unitBall : Set ConfigSpace),
      |(radialCutoff δ q) ^ 2 * WeightedH1.value u q * ⟪q, WeightedH1.gradient u q⟫_ℝ *
          feneWeight (s - 1) q| ≤
        ((s - 1) / 4) * ((radialCutoff δ q * WeightedH1.value u q) ^ 2 * feneWeight (s - 2) q) +
          (1 / (s - 1)) * (‖WeightedH1.gradient u q‖ ^ 2 * feneWeight s q) := fun q hq ↦ by
    let x : ℝ := |radialCutoff δ q * WeightedH1.value u q| * feneWeight ((s - 2) / 2) q
    let y : ℝ := ‖WeightedH1.gradient u q‖ * feneWeight (s / 2) q
    have hxy : x * y ≤ ((s - 1) / 4) * x ^ 2 + (1 / (s - 1)) * y ^ 2 := by
      have hsq : 0 ≤ ((s - 1) * x - 2 * y) ^ 2 / (4 * (s - 1)) :=
        div_nonneg (sq_nonneg _) (by linarith)
      have hne : s - 1 ≠ 0 := by linarith
      have hid_y : ((s - 1) / 4) * x ^ 2 + (1 / (s - 1)) * y ^ 2 - x * y =
          ((s - 1) * x - 2 * y) ^ 2 / (4 * (s - 1)) := by field_simp [hne]; ring
      linarith
    have hx2 : x ^ 2 = (radialCutoff δ q * WeightedH1.value u q) ^ 2 * feneWeight (s - 2) q := by
      dsimp [x]; rw [mul_pow, sq_abs, feneWeight_sq_half hq]
    have hy2 : y ^ 2 = ‖WeightedH1.gradient u q‖ ^ 2 * feneWeight s q := by
      dsimp [y]; rw [mul_pow, feneWeight_sq_half hq]
    rw [← hx2, ← hy2]
    have hrew : (radialCutoff δ q) ^ 2 * WeightedH1.value u q * ⟪q, WeightedH1.gradient u q⟫_ℝ *
          feneWeight (s - 1) q = radialCutoff δ q * ((radialCutoff δ q * WeightedH1.value u q) *
            ⟪q, WeightedH1.gradient u q⟫_ℝ * feneWeight (s - 1) q) := by ring
    rw [hrew, abs_mul, abs_of_nonneg (radialCutoff_nonneg δ q)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (radialCutoff_le_one δ q)).trans
      ((abs_potential_integrand_le s hq _ _).trans hxy)
  have hint_A : Integrable (fun q ↦ (radialCutoff δ q) ^ 2 * WeightedH1.value u q *
      ⟪q, WeightedH1.gradient u q⟫_ℝ * feneWeight (s - 1) q)
      (volume.restrict (unitBall : Set ConfigSpace)) := by
    refine ((hint_s2.const_mul ((s - 1) / 4)).add (hg2_s.const_mul (1 / (s - 1)))).mono'
      (((((contDiff_radialCutoff δ).continuous.pow 2).aestronglyMeasurable.mul huv).mul
        (continuous_id.aestronglyMeasurable.inner hgv)).mul
        (measurable_feneWeight (s - 1)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem unitBall.isOpen.measurableSet] with q hq; exact hpt_abs q hq
  have hTermA_le :
      (∫ q in (unitBall : Set ConfigSpace),
          (radialCutoff δ q) ^ 2 * WeightedH1.value u q * ⟪q, WeightedH1.gradient u q⟫_ℝ *
            feneWeight (s - 1) q) ≤
        ((s - 1) / 4) * (∫ q in (unitBall : Set ConfigSpace),
          (radialCutoff δ q * WeightedH1.value u q) ^ 2 * feneWeight (s - 2) q) +
        (1 / (s - 1)) * ‖WeightedH1.gradient u‖ ^ 2 := by
    rw [norm_sq_gradient_eq_weightedVecNormSq, weightedVecNormSq_def, ← integral_const_mul,
      ← integral_const_mul, ← integral_add (hint_s2.const_mul _) (hg2_s.const_mul _)]
    exact setIntegral_mono_on hint_A
      ((hint_s2.const_mul _).add (hg2_s.const_mul _)) unitBall.isOpen.measurableSet fun q hq ↦
        (le_abs_self _).trans (hpt_abs q hq)
  have hcut_le_norm :
      (∫ q in (unitBall : Set ConfigSpace),
          (radialCutoff δ q * WeightedH1.value u q) ^ 2 * feneWeight s q) ≤
        ‖WeightedH1.value u‖ ^ 2 := by
    rw [norm_sq_feneL2_eq_weightedNormSq, weightedNormSq_def]
    refine setIntegral_mono_on hint_s0 hu2_s unitBall.isOpen.measurableSet fun q hq ↦ ?_
    have hχ1 := radialCutoff_sq_le_one δ q
    calc (radialCutoff δ q * WeightedH1.value u q) ^ 2 * feneWeight s q
        = (radialCutoff δ q) ^ 2 * ((WeightedH1.value u q) ^ 2 * feneWeight s q) := by ring
      _ ≤ 1 * ((WeightedH1.value u q) ^ 2 * feneWeight s q) := by
          gcongr; exact mul_nonneg (sq_nonneg _) (feneWeight_nonneg hq)
      _ = (WeightedH1.value u q) ^ 2 * feneWeight s q := one_mul _
  have hcomb :
      ((s - 1) / 4) * (∫ q in (unitBall : Set ConfigSpace),
          (radialCutoff δ q * WeightedH1.value u q) ^ 2 * feneWeight (s - 2) q) ≤
        γ * ‖WeightedH1.value u‖ ^ 2 + (1 / (s - 1)) * ‖WeightedH1.gradient u‖ ^ 2 := by
    have hγmul := mul_le_mul_of_nonneg_left hcut_le_norm hγ_pos.le
    linarith
  have hdiv : 0 < (s - 1) / 4 := by linarith
  have hne : s - 1 ≠ 0 := by linarith
  rw [← mul_le_mul_iff_right₀ hdiv]
  calc ((s - 1) / 4) * (∫ q in (unitBall : Set ConfigSpace),
          (radialCutoff δ q * WeightedH1.value u q) ^ 2 * feneWeight (s - 2) q)
      ≤ γ * ‖WeightedH1.value u‖ ^ 2 + (1 / (s - 1)) * ‖WeightedH1.gradient u‖ ^ 2 := hcomb
    _ = ((s - 1) / 4) * ((8 * gammaThreshold s / (s - 1)) * ‖WeightedH1.value u‖ ^ 2 +
          (4 / (s - 1) ^ 2) * ‖WeightedH1.gradient u‖ ^ 2) := by
        dsimp [γ]; field_simp [hne]; ring

private theorem tendsto_radialCutoff_one {q : ConfigSpace} (hq : q ∈ unitBall) :
    Tendsto (fun k : ℕ ↦ radialCutoff (1 / ((k : ℝ) + 5)) q) atTop (𝓝 1) := by
  have hpos : 0 < 1 - ‖q‖ ^ 2 := one_sub_norm_sq_pos hq
  refine tendsto_const_nhds.congr' ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / (1 - ‖q‖ ^ 2))
  filter_upwards [eventually_ge_atTop N] with k hk
  symm
  refine radialCutoff_eq_one_of_ge (by positivity) ?_
  have hk' : (N : ℝ) ≤ k := Nat.cast_le.mpr hk
  have hden : 0 < (k : ℝ) + 5 := by positivity
  rw [mul_one_div, div_le_iff₀ hden]
  have h1 : 2 < (N : ℝ) * (1 - ‖q‖ ^ 2) := (div_lt_iff₀ hpos).mp hN
  nlinarith

/-- Weighted Hardy embedding: for $s > 1$ and $u \in H^1_s(\Omega)$, $u \in L^2_{s-2}(\Omega)$. -/
theorem memLp_feneMeasure_sub_two {s : ℝ} (hs : 1 < s) (u : FeneH1 s) :
    MemLp (WeightedH1.value u) 2 (feneMeasure (s - 2)) := by
  let C : ℝ := (8 * gammaThreshold s / (s - 1)) * ‖WeightedH1.value u‖ ^ 2 +
    (4 / (s - 1) ^ 2) * ‖WeightedH1.gradient u‖ ^ 2
  set μ := volume.restrict (unitBall : Set ConfigSpace)
  let f : ℕ → ConfigSpace → ℝ≥0∞ := fun k q ↦
    ENNReal.ofReal ((radialCutoff (1 / ((k : ℝ) + 5)) q * WeightedH1.value u q) ^ 2 *
      feneWeight (s - 2) q)
  have huv := aestronglyMeasurable_vol_of_fene (Lp.aestronglyMeasurable (WeightedH1.value u))
  have hf_meas : ∀ k, AEMeasurable (f k) μ := fun k ↦
    (((((contDiff_radialCutoff _).continuous.aestronglyMeasurable.mul huv).pow 2).mul
      (measurable_feneWeight (s - 2)).aestronglyMeasurable).aemeasurable).ennreal_ofReal
  have hliminf_eq :
      ∀ᵐ q ∂μ, ENNReal.ofReal ((WeightedH1.value u q) ^ 2 * feneWeight (s - 2) q) =
        liminf (fun k ↦ f k q) atTop := by
    filter_upwards [ae_restrict_mem unitBall.isOpen.measurableSet] with q hq
    have h1 := ((tendsto_radialCutoff_one hq).mul_const (WeightedH1.value u q)).pow 2
    have htend : Tendsto (fun k ↦ f k q) atTop
        (𝓝 (ENNReal.ofReal ((WeightedH1.value u q) ^ 2 * feneWeight (s - 2) q))) := by
      simpa [f, Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (h1.mul_const (feneWeight (s - 2) q))
    exact htend.liminf_eq.symm
  have hle_C : ∀ k : ℕ, ∫⁻ q, f k q ∂μ ≤ ENNReal.ofReal C := fun k ↦ by
    have hδ : 0 < 1 / ((k : ℝ) + 5) := by positivity
    have hδ4 : 1 / ((k : ℝ) + 5) < 1 / 4 := by
      rw [one_div_lt_one_div (by positivity) (by norm_num)]; linarith
    have hnonneg : ∀ᵐ q ∂μ,
        0 ≤ (radialCutoff (1 / ((k : ℝ) + 5)) q * WeightedH1.value u q) ^ 2 *
          feneWeight (s - 2) q := by
      filter_upwards [ae_restrict_mem unitBall.isOpen.measurableSet] with q hq
      exact mul_nonneg (sq_nonneg _) (feneWeight_nonneg hq)
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_cutoff_sq_feneWeight hs u hδ hδ4 (s - 2))
      hnonneg]
    exact ENNReal.ofReal_le_ofReal (cutoff_hardy_bound hs u hδ hδ4)
  have hlint_le : ∫⁻ q, ENNReal.ofReal ((WeightedH1.value u q) ^ 2 * feneWeight (s - 2) q) ∂μ ≤
      ENNReal.ofReal C := by
    calc ∫⁻ q, ENNReal.ofReal ((WeightedH1.value u q) ^ 2 * feneWeight (s - 2) q) ∂μ
        = ∫⁻ q, liminf (fun k ↦ f k q) atTop ∂μ := lintegral_congr_ae hliminf_eq
      _ ≤ liminf (fun k ↦ ∫⁻ q, f k q ∂μ) atTop := lintegral_liminf_le' hf_meas
      _ ≤ ENNReal.ofReal C := liminf_le_of_frequently_le' (Frequently.of_forall hle_C)
  have hfin : Integrable (fun q ↦ (WeightedH1.value u q) ^ 2 * feneWeight (s - 2) q) μ := by
    refine ⟨(huv.pow 2).mul (measurable_feneWeight (s - 2)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal]
    · exact hlint_le.trans_lt ENNReal.ofReal_lt_top
    · filter_upwards [ae_restrict_mem unitBall.isOpen.measurableSet] with q hq
      exact mul_nonneg (sq_nonneg _) (feneWeight_nonneg hq)
  refine (memLp_two_iff_integrable_sq_norm (aestronglyMeasurable_fene_of_vol huv)).mpr ?_
  rw [integrable_feneMeasure_iff]
  exact hfin.congr (Filter.Eventually.of_forall fun q ↦ by
    simp only [Real.norm_eq_abs, sq_abs, smul_eq_mul, mul_comm])

/-- Quantitative weighted Hardy bound: for $s > 1$ and $u \in H^1_s(\Omega)$,
$\|u\|_{s-2}^2 \le \frac{8\gamma(s)}{s - 1}\|u\|_s^2 + \frac{4}{(s - 1)^2}\|\nabla u\|_s^2$. -/
theorem weightedNormSq_sub_two_le {s : ℝ} (hs : 1 < s) (u : FeneH1 s) :
    weightedNormSq (s - 2) (WeightedH1.value u) ≤
      (8 * gammaThreshold s / (s - 1)) * ‖WeightedH1.value u‖ ^ 2 +
        (4 / (s - 1) ^ 2) * ‖WeightedH1.gradient u‖ ^ 2 := by
  have hint := integrable_sq_real_feneWeight_of_memLp (memLp_feneMeasure_sub_two hs u)
  have huv := aestronglyMeasurable_vol_of_fene (Lp.aestronglyMeasurable (WeightedH1.value u))
  have htend : Tendsto (fun k : ℕ ↦
      ∫ q in (unitBall : Set ConfigSpace),
        (radialCutoff (1 / ((k : ℝ) + 5)) q * WeightedH1.value u q) ^ 2 * feneWeight (s - 2) q)
      atTop (𝓝 (weightedNormSq (s - 2) (WeightedH1.value u))) := by
    rw [weightedNormSq_def]
    refine tendsto_integral_of_dominated_convergence
      (fun q ↦ (WeightedH1.value u q) ^ 2 * feneWeight (s - 2) q)
      (fun k ↦ ((((contDiff_radialCutoff _).continuous.aestronglyMeasurable.mul huv).pow 2).mul
        (measurable_feneWeight (s - 2)).aestronglyMeasurable)) hint (fun k ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem unitBall.isOpen.measurableSet] with q hq
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (feneWeight_nonneg hq))]
      have hχ1 := radialCutoff_sq_le_one (1 / ((k : ℝ) + 5)) q
      calc (radialCutoff (1 / ((k : ℝ) + 5)) q * WeightedH1.value u q) ^ 2 * feneWeight (s - 2) q
          = (radialCutoff (1 / ((k : ℝ) + 5)) q) ^ 2 *
              ((WeightedH1.value u q) ^ 2 * feneWeight (s - 2) q) := by ring
        _ ≤ 1 * ((WeightedH1.value u q) ^ 2 * feneWeight (s - 2) q) := by
            gcongr; exact mul_nonneg (sq_nonneg _) (feneWeight_nonneg hq)
        _ = (WeightedH1.value u q) ^ 2 * feneWeight (s - 2) q := one_mul _
    · filter_upwards [ae_restrict_mem unitBall.isOpen.measurableSet] with q hq
      have h1 := ((tendsto_radialCutoff_one hq).mul_const (WeightedH1.value u q)).pow 2
      simpa using h1.mul_const (feneWeight (s - 2) q)
  refine le_of_tendsto htend (Filter.Eventually.of_forall fun k ↦ ?_)
  exact cutoff_hardy_bound hs u (by positivity)
    (by rw [one_div_lt_one_div (by positivity) (by norm_num)]; linarith)

/-! ### Step 5: Main Theorems of Lemma 3.1 -/

/-- Integrability of the FENE potential pairing integrand on `unitBall` for $s > 1$ and
$u, v \in H^1_s(\Omega)$. -/
theorem integrable_fenePotentialForm_integrand {s : ℝ} (hs : 1 < s) (u v : FeneH1 s) :
    Integrable (fun q ↦
      WeightedH1.value u q * ⟪q, WeightedH1.gradient v q⟫_ℝ * feneWeight (s - 1) q)
      (volume.restrict (unitBall : Set ConfigSpace)) := by
  have hu2 := integrable_sq_real_feneWeight_of_memLp (memLp_feneMeasure_sub_two hs u)
  have hv2 := integrable_sq_feneWeight_of_memLp (Lp.memLp (WeightedH1.gradient v))
  refine ((hu2.const_mul (1 / 2 : ℝ)).add (hv2.const_mul (1 / 2 : ℝ))).mono'
    (((aestronglyMeasurable_vol_of_fene (Lp.aestronglyMeasurable (WeightedH1.value u))).mul
      (continuous_id.aestronglyMeasurable.inner
        (aestronglyMeasurable_vol_of_fene (Lp.aestronglyMeasurable (WeightedH1.gradient v))))).mul
      (measurable_feneWeight (s - 1)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem unitBall.isOpen.measurableSet] with q hq
  let x : ℝ := |WeightedH1.value u q| * feneWeight ((s - 2) / 2) q
  let y : ℝ := ‖WeightedH1.gradient v q‖ * feneWeight (s / 2) q
  have hx2 : x ^ 2 = (WeightedH1.value u q) ^ 2 * feneWeight (s - 2) q := by
    dsimp [x]; rw [mul_pow, sq_abs, feneWeight_sq_half hq]
  have hy2 : y ^ 2 = ‖WeightedH1.gradient v q‖ ^ 2 * feneWeight s q := by
    dsimp [y]; rw [mul_pow, feneWeight_sq_half hq]
  have hxy : x * y ≤ (1 / 2 : ℝ) * x ^ 2 + (1 / 2 : ℝ) * y ^ 2 := by nlinarith [sq_nonneg (x - y)]
  rw [hx2, hy2] at hxy
  exact (abs_potential_integrand_le s hq _ _).trans hxy

/-- Cauchy–Schwarz bound for the FENE potential pairing:
$\left|\left(u, \frac{\bm{q}\cdot\nabla v}{1-|\bm{q}|^2}\right)_s\right|
  \le \|u\|_{s-2} \|\nabla v\|_s$. -/
theorem abs_fenePotentialForm_le {s : ℝ} (hs : 1 < s) (u v : FeneH1 s) :
    |fenePotentialForm s u v| ≤
      Real.sqrt (weightedNormSq (s - 2) (WeightedH1.value u)) * ‖WeightedH1.gradient v‖ := by
  set μ := volume.restrict (unitBall : Set ConfigSpace)
  let f : ConfigSpace → ℝ := fun q ↦ |WeightedH1.value u q| * feneWeight ((s - 2) / 2) q
  let g : ConfigSpace → ℝ := fun q ↦ ‖WeightedH1.gradient v q‖ * feneWeight (s / 2) q
  have hfm : AEStronglyMeasurable f μ :=
    (aestronglyMeasurable_vol_of_fene (Lp.aestronglyMeasurable (WeightedH1.value u))).norm.mul
      (measurable_feneWeight _).aestronglyMeasurable
  have hgm : AEStronglyMeasurable g μ :=
    (aestronglyMeasurable_vol_of_fene (Lp.aestronglyMeasurable (WeightedH1.gradient v))).norm.mul
      (measurable_feneWeight _).aestronglyMeasurable
  have hf2 : Integrable (fun q ↦ (f q) ^ 2) μ :=
    (integrable_sq_real_feneWeight_of_memLp (memLp_feneMeasure_sub_two hs u)).congr (by
      filter_upwards [ae_restrict_mem unitBall.isOpen.measurableSet] with q hq
      dsimp [f]; rw [mul_pow, sq_abs, feneWeight_sq_half hq])
  have hg2 : Integrable (fun q ↦ (g q) ^ 2) μ :=
    (integrable_sq_feneWeight_of_memLp (Lp.memLp (WeightedH1.gradient v))).congr (by
      filter_upwards [ae_restrict_mem unitBall.isOpen.measurableSet] with q hq
      dsimp [g]; rw [mul_pow, feneWeight_sq_half hq])
  have hcs := integral_abs_mul_le_sqrt hfm hgm hf2 hg2
  have hf_int : ∫ q, (f q) ^ 2 ∂μ = weightedNormSq (s - 2) (WeightedH1.value u) := by
    rw [weightedNormSq_def]
    refine setIntegral_congr_fun unitBall.isOpen.measurableSet fun q hq ↦ ?_
    dsimp [f]; rw [mul_pow, sq_abs, feneWeight_sq_half hq]
  have hg_int : ∫ q, (g q) ^ 2 ∂μ = ‖WeightedH1.gradient v‖ ^ 2 := by
    rw [norm_sq_gradient_eq_weightedVecNormSq, weightedVecNormSq_def]
    refine setIntegral_congr_fun unitBall.isOpen.measurableSet fun q hq ↦ ?_
    dsimp [g]; rw [mul_pow, feneWeight_sq_half hq]
  rw [hf_int, hg_int, Real.sqrt_sq (norm_nonneg _)] at hcs
  rw [fenePotentialForm_def]
  have hfg_int : Integrable (fun q ↦ |f q * g q|) μ :=
    ((memLp_two_of_integrable_sq hfm hf2).integrable_mul
      (memLp_two_of_integrable_sq hgm hg2)).norm.congr
      (Filter.Eventually.of_forall fun q ↦ by simp only [Real.norm_eq_abs, Pi.mul_apply])
  refine (abs_integral_le_integral_abs).trans
    ((integral_mono_ae (integrable_fenePotentialForm_integrand hs u v).abs hfg_int ?_).trans hcs)
  filter_upwards [ae_restrict_mem unitBall.isOpen.measurableSet] with q hq
  have hfg0 : 0 ≤ f q * g q := mul_nonneg (mul_nonneg (abs_nonneg _) (feneWeight_nonneg hq))
    (mul_nonneg (norm_nonneg _) (feneWeight_nonneg hq))
  rw [abs_of_nonneg hfg0]
  exact abs_potential_integrand_le s hq _ _

/-- Shen's weighted integration-by-parts identity: for $s > 1$ and $u \in H^1_s(\Omega)$,
$$\left(u, \frac{\bm{q}\cdot\nabla u}{1 - |\bm{q}|^2}\right)_s
  = (s - 1) \int_\Omega |\bm{q}|^2 u(\bm{q})^2 (1 - |\bm{q}|^2)^{s-2}\,\mathrm{d}\bm{q}
    - \frac{3}{2}\|u\|_{s-1}^2.$$ -/
theorem shen_identity {s : ℝ} (hs : 1 < s) (u : FeneH1 s) :
    fenePotentialForm s u u =
      (s - 1) * (∫ q in (unitBall : Set ConfigSpace),
        ‖q‖ ^ 2 * (WeightedH1.value u q) ^ 2 * feneWeight (s - 2) q) -
      (3 / 2 : ℝ) * weightedNormSq (s - 1) (WeightedH1.value u) := by
  let δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 5)
  have hu2_s2 := integrable_sq_real_feneWeight_of_memLp (memLp_feneMeasure_sub_two hs u)
  have huv := aestronglyMeasurable_vol_of_fene (Lp.aestronglyMeasurable (WeightedH1.value u))
  have hgv := aestronglyMeasurable_vol_of_fene (Lp.aestronglyMeasurable (WeightedH1.gradient u))
  obtain ⟨L, hL⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hA : Tendsto (fun k : ℕ ↦
      ∫ q in (unitBall : Set ConfigSpace),
        (radialCutoff (δ k) q) ^ 2 * WeightedH1.value u q * ⟪q, WeightedH1.gradient u q⟫_ℝ *
          feneWeight (s - 1) q) atTop (𝓝 (fenePotentialForm s u u)) := by
    rw [fenePotentialForm_def]
    refine tendsto_integral_of_dominated_convergence
      (fun q ↦ |WeightedH1.value u q * ⟪q, WeightedH1.gradient u q⟫_ℝ * feneWeight (s - 1) q|)
      (fun k ↦ (((((contDiff_radialCutoff _).continuous.pow 2).aestronglyMeasurable.mul huv).mul
        (continuous_id.aestronglyMeasurable.inner hgv)).mul
        (measurable_feneWeight (s - 1)).aestronglyMeasurable))
      (integrable_fenePotentialForm_integrand hs u u).abs (fun k ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem unitBall.isOpen.measurableSet] with q _
      have hrew : (radialCutoff (δ k) q) ^ 2 * WeightedH1.value u q *
            ⟪q, WeightedH1.gradient u q⟫_ℝ * feneWeight (s - 1) q =
          (radialCutoff (δ k) q) ^ 2 *
            (WeightedH1.value u q * ⟪q, WeightedH1.gradient u q⟫_ℝ * feneWeight (s - 1) q) := by
        ring
      rw [Real.norm_eq_abs, hrew, abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (radialCutoff_sq_le_one (δ k) q)
    · filter_upwards [ae_restrict_mem unitBall.isOpen.measurableSet] with q hq
      have h1 := ((tendsto_radialCutoff_one hq).pow 2).mul_const
        (WeightedH1.value u q * ⟪q, WeightedH1.gradient u q⟫_ℝ * feneWeight (s - 1) q)
      convert h1 using 1
      · ext k; dsimp [δ]; ring
      · simp
  have hB : Tendsto (fun k : ℕ ↦
      ∫ q in (unitBall : Set ConfigSpace),
        radialCutoff (δ k) q * (WeightedH1.value u q) ^ 2 * ⟪q, gradient (radialCutoff (δ k)) q⟫_ℝ *
          feneWeight (s - 1) q) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _q in (unitBall : Set ConfigSpace), (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence
      (fun q ↦ (4 * L) * ((WeightedH1.value u q) ^ 2 * feneWeight (s - 2) q))
      (fun k ↦ ((((contDiff_radialCutoff _).continuous.aestronglyMeasurable.mul (huv.pow 2)).mul
        (continuous_id.aestronglyMeasurable.inner
          (continuous_gradient_radialCutoff _).aestronglyMeasurable)).mul
        (measurable_feneWeight (s - 1)).aestronglyMeasurable))
      (hu2_s2.const_mul (4 * L)) (fun k ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem unitBall.isOpen.measurableSet] with q hq
      have hδk : 0 < δ k := by dsimp [δ]; positivity
      have hq1 : ‖q‖ ^ 2 ≤ 1 := by
        have h := (mem_unitBall_iff.mp hq).le; nlinarith [norm_nonneg q]
      have hpos : 0 < 1 - ‖q‖ ^ 2 := one_sub_norm_sq_pos hq
      rw [Real.norm_eq_abs, gradient_radialCutoff, real_inner_smul_right,
        real_inner_self_eq_norm_sq, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (radialCutoff_nonneg _ q), abs_of_nonneg (sq_nonneg _),
        abs_of_nonneg (feneWeight_nonneg hq)]
      set t : ℝ := (1 - ‖q‖ ^ 2) / δ k - 1
      have hder_bound : |(-(2 / δ k) * deriv Real.smoothTransition t) * ‖q‖ ^ 2| ≤
          (4 * L) / (1 - ‖q‖ ^ 2) := by
        by_cases ht0 : t < 0
        · rw [Real.smoothTransition.deriv_of_neg ht0]
          simp only [mul_zero, zero_mul, abs_zero]; exact div_nonneg (by positivity) hpos.le
        · by_cases ht1 : 1 < t
          · rw [Real.smoothTransition.deriv_of_one_lt ht1]
            simp only [mul_zero, zero_mul, abs_zero]; exact div_nonneg (by positivity) hpos.le
          · push Not at ht0 ht1
            have hinv : 1 / δ k ≤ 2 / (1 - ‖q‖ ^ 2) := by
              rw [div_le_div_iff₀ hδk hpos]
              have hle2 : 1 - ‖q‖ ^ 2 ≤ 2 * δ k :=
                (div_le_iff₀ hδk).mp (by dsimp [t] at ht1; linarith)
              linarith
            rw [abs_mul, abs_mul, abs_neg, abs_of_pos (div_pos two_pos hδk),
              abs_of_nonneg (sq_nonneg ‖q‖)]
            calc (2 / δ k) * |deriv Real.smoothTransition t| * ‖q‖ ^ 2
                ≤ (2 / δ k) * L * 1 := by gcongr; simpa [Real.norm_eq_abs] using hL t
              _ = 2 * (1 / δ k) * L := by ring
              _ ≤ 2 * (2 / (1 - ‖q‖ ^ 2)) * L := by gcongr
              _ = (4 * L) / (1 - ‖q‖ ^ 2) := by ring
      have hw_div : feneWeight (s - 1) q / (1 - ‖q‖ ^ 2) = feneWeight (s - 2) q := by
        have h := feneWeight_div_one_sub_norm_sq (s := s - 1) hq
        have heq : s - 1 - 1 = s - 2 := by ring
        rwa [heq] at h
      calc radialCutoff (δ k) q * (WeightedH1.value u q) ^ 2 *
              |(-(2 / δ k) * deriv Real.smoothTransition t) * ‖q‖ ^ 2| * feneWeight (s - 1) q
          ≤ 1 * (WeightedH1.value u q) ^ 2 * ((4 * L) / (1 - ‖q‖ ^ 2)) * feneWeight (s - 1) q := by
            have hw0 := feneWeight_nonneg (s := s - 1) hq
            have hχ := radialCutoff_le_one (δ k) q; gcongr
        _ = (4 * L) * ((WeightedH1.value u q) ^ 2 * (feneWeight (s - 1) q / (1 - ‖q‖ ^ 2))) := by
            ring
        _ = (4 * L) * ((WeightedH1.value u q) ^ 2 * feneWeight (s - 2) q) := by rw [hw_div]
    · filter_upwards [ae_restrict_mem unitBall.isOpen.measurableSet] with q hq
      have hpos : 0 < 1 - ‖q‖ ^ 2 := one_sub_norm_sq_pos hq
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / (1 - ‖q‖ ^ 2))
      filter_upwards [eventually_ge_atTop N] with k hk
      have hk' : (N : ℝ) ≤ k := Nat.cast_le.mpr hk
      have h1 : 2 < (N : ℝ) * (1 - ‖q‖ ^ 2) := (div_lt_iff₀ hpos).mp hN
      have hgt : 1 < (1 - ‖q‖ ^ 2) / δ k - 1 := by
        dsimp [δ]; rw [one_div, div_inv_eq_mul]; nlinarith
      rw [gradient_radialCutoff, Real.smoothTransition.deriv_of_one_lt hgt]; simp
  have hC : Tendsto (fun k : ℕ ↦
      ∫ q in (unitBall : Set ConfigSpace),
        ‖q‖ ^ 2 * (radialCutoff (δ k) q * WeightedH1.value u q) ^ 2 * feneWeight (s - 2) q)
      atTop (𝓝 (∫ q in (unitBall : Set ConfigSpace),
        ‖q‖ ^ 2 * (WeightedH1.value u q) ^ 2 * feneWeight (s - 2) q)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun q ↦ (WeightedH1.value u q) ^ 2 * feneWeight (s - 2) q)
      (fun k ↦ (((continuous_norm.measurable.pow_const 2).aestronglyMeasurable.mul
        (((contDiff_radialCutoff _).continuous.aestronglyMeasurable.mul huv).pow 2)).mul
        (measurable_feneWeight (s - 2)).aestronglyMeasurable))
      hu2_s2 (fun k ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem unitBall.isOpen.measurableSet] with q hq
      have hq1 : ‖q‖ ≤ 1 := (mem_unitBall_iff.mp hq).le
      have hχ1 := radialCutoff_sq_le_one (δ k) q
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (feneWeight_nonneg hq))]
      calc ‖q‖ ^ 2 * (radialCutoff (δ k) q * WeightedH1.value u q) ^ 2 * feneWeight (s - 2) q
          = ‖q‖ ^ 2 * (radialCutoff (δ k) q) ^ 2 *
              ((WeightedH1.value u q) ^ 2 * feneWeight (s - 2) q) := by ring
        _ ≤ 1 ^ 2 * 1 * ((WeightedH1.value u q) ^ 2 * feneWeight (s - 2) q) := by
            gcongr; exact mul_nonneg (sq_nonneg _) (feneWeight_nonneg hq)
        _ = (WeightedH1.value u q) ^ 2 * feneWeight (s - 2) q := by ring
    · filter_upwards [ae_restrict_mem unitBall.isOpen.measurableSet] with q hq
      have h1 := ((tendsto_radialCutoff_one hq).mul_const (WeightedH1.value u q)).pow 2
      simpa [δ] using (h1.const_mul (‖q‖ ^ 2)).mul_const (feneWeight (s - 2) q)
  have hD : Tendsto (fun k : ℕ ↦
      ∫ q in (unitBall : Set ConfigSpace),
        (radialCutoff (δ k) q * WeightedH1.value u q) ^ 2 * feneWeight (s - 1) q)
      atTop (𝓝 (weightedNormSq (s - 1) (WeightedH1.value u))) := by
    rw [weightedNormSq_def]
    refine tendsto_integral_of_dominated_convergence
      (fun q ↦ (WeightedH1.value u q) ^ 2 * feneWeight (s - 2) q)
      (fun k ↦ ((((contDiff_radialCutoff _).continuous.aestronglyMeasurable.mul huv).pow 2).mul
        (measurable_feneWeight (s - 1)).aestronglyMeasurable))
      hu2_s2 (fun k ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem unitBall.isOpen.measurableSet] with q hq
      have hχ1 := radialCutoff_sq_le_one (δ k) q
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (feneWeight_nonneg hq))]
      calc (radialCutoff (δ k) q * WeightedH1.value u q) ^ 2 * feneWeight (s - 1) q
          = (radialCutoff (δ k) q) ^ 2 * (WeightedH1.value u q) ^ 2 * feneWeight (s - 1) q := by
            ring
        _ ≤ 1 * (WeightedH1.value u q) ^ 2 * feneWeight (s - 2) q := by
            have hw0 := feneWeight_nonneg (s := s - 1) hq
            have hwle := feneWeight_le_feneWeight (s₁ := s - 2) (s₂ := s - 1) (by linarith) hq
            gcongr
        _ = (WeightedH1.value u q) ^ 2 * feneWeight (s - 2) q := by ring
    · filter_upwards [ae_restrict_mem unitBall.isOpen.measurableSet] with q hq
      have h1 := ((tendsto_radialCutoff_one hq).mul_const (WeightedH1.value u q)).pow 2
      simpa [δ] using h1.mul_const (feneWeight (s - 1) q)
  have hLHS_lim : Tendsto (fun k : ℕ ↦
      (s - 1) * (∫ q in (unitBall : Set ConfigSpace),
        ‖q‖ ^ 2 * (radialCutoff (δ k) q * WeightedH1.value u q) ^ 2 * feneWeight (s - 2) q) -
      (3 / 2 : ℝ) * (∫ q in (unitBall : Set ConfigSpace),
        (radialCutoff (δ k) q * WeightedH1.value u q) ^ 2 * feneWeight (s - 1) q))
      atTop (𝓝 (fenePotentialForm s u u)) := by
    have h := add_zero (fenePotentialForm s u u) ▸ hA.add hB
    refine h.congr fun k ↦ shen_identity_cutoff hs u (by dsimp [δ]; positivity)
      (by dsimp [δ]; rw [one_div_lt_one_div (by positivity) (by norm_num)]; linarith)
  exact tendsto_nhds_unique hLHS_lim ((hC.const_mul (s - 1)).sub (hD.const_mul (3 / 2 : ℝ)))

/-- Shen's positivity inequality: for $s > 1$, $\gamma > \gamma(s)$, and $u \in H^1_s(\Omega)$,
$$\beta(\gamma)\|u\|_{s-2}^2 \le \gamma\|u\|_s^2 + \left(u, \frac{\bm{q}\cdot\nabla u}{1-|\bm{q}|^2}
\right)_s.$$ -/
theorem shen_positivity {s γ : ℝ} (hs : 1 < s) (hγ : gammaThreshold s < γ) (u : FeneH1 s) :
    betaDissipation s γ * weightedNormSq (s - 2) (WeightedH1.value u) ≤
      γ * ‖WeightedH1.value u‖ ^ 2 + fenePotentialForm s u u := by
  have hγ_pos : 0 < γ := (gammaThreshold_pos hs).trans hγ
  have hu2_s2 := integrable_sq_real_feneWeight_of_memLp (memLp_feneMeasure_sub_two hs u)
  have hu2_s0 := integrable_sq_real_feneWeight_of_memLp (Lp.memLp (WeightedH1.value u))
  have huv := aestronglyMeasurable_vol_of_fene (Lp.aestronglyMeasurable (WeightedH1.value u))
  have hu2_s1 : Integrable (fun q ↦ (WeightedH1.value u q) ^ 2 * feneWeight (s - 1) q)
      (volume.restrict (unitBall : Set ConfigSpace)) := by
    refine hu2_s2.mono' ((huv.pow 2).mul (measurable_feneWeight (s - 1)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem unitBall.isOpen.measurableSet] with q hq
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (feneWeight_nonneg hq))]
    exact mul_le_mul_of_nonneg_left (feneWeight_le_feneWeight (by linarith) hq) (sq_nonneg _)
  have hq2_s2 : Integrable (fun q ↦ ‖q‖ ^ 2 * (WeightedH1.value u q) ^ 2 * feneWeight (s - 2) q)
      (volume.restrict (unitBall : Set ConfigSpace)) := by
    refine hu2_s2.mono' (((continuous_norm.measurable.pow_const 2).aestronglyMeasurable.mul
      (huv.pow 2)).mul (measurable_feneWeight (s - 2)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem unitBall.isOpen.measurableSet] with q hq
    have hq1 : ‖q‖ ≤ 1 := (mem_unitBall_iff.mp hq).le
    have hw0 := feneWeight_nonneg (s := s - 2) hq
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hw0)]
    calc ‖q‖ ^ 2 * (WeightedH1.value u q) ^ 2 * feneWeight (s - 2) q
        ≤ 1 ^ 2 * (WeightedH1.value u q) ^ 2 * feneWeight (s - 2) q := by gcongr
      _ = (WeightedH1.value u q) ^ 2 * feneWeight (s - 2) q := by ring
  have hadd : Integrable (fun q ↦ γ * ((WeightedH1.value u q) ^ 2 * feneWeight s q) +
      (s - 1) * (‖q‖ ^ 2 * (WeightedH1.value u q) ^ 2 * feneWeight (s - 2) q))
      (volume.restrict (unitBall : Set ConfigSpace)) :=
    (hu2_s0.const_mul γ).add (hq2_s2.const_mul (s - 1))
  rw [shen_identity hs u, norm_sq_feneL2_eq_weightedNormSq, weightedNormSq_def, weightedNormSq_def,
    weightedNormSq_def, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_const_mul, ← add_sub_assoc,
    ← integral_add (hu2_s0.const_mul γ) (hq2_s2.const_mul (s - 1)),
    ← integral_sub hadd (hu2_s1.const_mul (3 / 2))]
  exact setIntegral_mono_on (hu2_s2.const_mul _) (hadd.sub (hu2_s1.const_mul (3 / 2)))
    unitBall.isOpen.measurableSet fun q hq ↦ shen_quad_pointwise hs hγ_pos hq (WeightedH1.value u q)

/-- The FENE potential pairing as a continuous bilinear map `FeneH1 s →L[ℝ] FeneH1 s →L[ℝ] ℝ` for
$s > 1$. -/
def fenePotentialCLM {s : ℝ} (hs : 1 < s) : FeneH1 s →L[ℝ] FeneH1 s →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ fenePotentialForm s u v
          map_add' := fun v₁ v₂ ↦ by
            rw [fenePotentialForm_def, fenePotentialForm_def, fenePotentialForm_def,
              ← integral_add (integrable_fenePotentialForm_integrand hs u v₁)
                (integrable_fenePotentialForm_integrand hs u v₂)]
            refine integral_congr_ae ?_
            have hgrad := (ae_restrict_weightedLebesgue_iff (aemeasurable_feneWeight s)
              (ae_pos_feneWeight s)).mp (WeightedH1.gradient_add v₁ v₂ ▸ Lp.coeFn_add
                (WeightedH1.gradient v₁) (WeightedH1.gradient v₂))
            filter_upwards [hgrad] with q hq; rw [hq, Pi.add_apply, inner_add_right]; ring
          map_smul' := fun c v ↦ by
            simp only [RingHom.id_apply, smul_eq_mul]
            rw [fenePotentialForm_def, fenePotentialForm_def, ← integral_const_mul]
            refine integral_congr_ae ?_
            have hgrad := (ae_restrict_weightedLebesgue_iff (aemeasurable_feneWeight s)
              (ae_pos_feneWeight s)).mp (WeightedH1.gradient_smul c v ▸ Lp.coeFn_smul c
                (WeightedH1.gradient v))
            filter_upwards [hgrad] with q hq; rw [hq, Pi.smul_apply, real_inner_smul_right]; ring }
      map_add' := fun u₁ u₂ ↦ by
        ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [fenePotentialForm_def, fenePotentialForm_def, fenePotentialForm_def,
          ← integral_add (integrable_fenePotentialForm_integrand hs u₁ v)
            (integrable_fenePotentialForm_integrand hs u₂ v)]
        refine integral_congr_ae ?_
        have hval := (ae_restrict_weightedLebesgue_iff (aemeasurable_feneWeight s)
          (ae_pos_feneWeight s)).mp (WeightedH1.value_add u₁ u₂ ▸ Lp.coeFn_add
            (WeightedH1.value u₁) (WeightedH1.value u₂))
        filter_upwards [hval] with q hq; rw [hq, Pi.add_apply]; ring
      map_smul' := fun c u ↦ by
        ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
          smul_eq_mul]
        rw [fenePotentialForm_def, fenePotentialForm_def, ← integral_const_mul]
        refine integral_congr_ae ?_
        have hval := (ae_restrict_weightedLebesgue_iff (aemeasurable_feneWeight s)
          (ae_pos_feneWeight s)).mp (WeightedH1.value_smul c u ▸ Lp.coeFn_smul c
            (WeightedH1.value u))
        filter_upwards [hval] with q hq; rw [hq, Pi.smul_apply, smul_eq_mul]; ring }
    (Real.sqrt (8 * gammaThreshold s / (s - 1) + 4 / (s - 1) ^ 2))
    (fun u v ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      have hgt := (gammaThreshold_pos hs).le; have hs1 : 0 < s - 1 := by linarith
      have hC_nonneg : 0 ≤ 8 * gammaThreshold s / (s - 1) + 4 / (s - 1) ^ 2 := by positivity
      have hw_le : weightedNormSq (s - 2) (WeightedH1.value u) ≤
          (8 * gammaThreshold s / (s - 1) + 4 / (s - 1) ^ 2) * ‖u‖ ^ 2 := by
        calc weightedNormSq (s - 2) (WeightedH1.value u)
            ≤ (8 * gammaThreshold s / (s - 1)) * ‖WeightedH1.value u‖ ^ 2 +
                (4 / (s - 1) ^ 2) * ‖WeightedH1.gradient u‖ ^ 2 := weightedNormSq_sub_two_le hs u
          _ ≤ (8 * gammaThreshold s / (s - 1)) * ‖u‖ ^ 2 + (4 / (s - 1) ^ 2) * ‖u‖ ^ 2 := by
              have := WeightedH1.norm_value_le u; have := WeightedH1.norm_gradient_le u; gcongr
          _ = (8 * gammaThreshold s / (s - 1) + 4 / (s - 1) ^ 2) * ‖u‖ ^ 2 := by ring
      calc |fenePotentialForm s u v|
          ≤ Real.sqrt (weightedNormSq (s - 2) (WeightedH1.value u)) * ‖WeightedH1.gradient v‖ :=
            abs_fenePotentialForm_le hs u v
        _ ≤ Real.sqrt ((8 * gammaThreshold s / (s - 1) + 4 / (s - 1) ^ 2) * ‖u‖ ^ 2) * ‖v‖ := by
            gcongr; exact WeightedH1.norm_gradient_le v
        _ = Real.sqrt (8 * gammaThreshold s / (s - 1) + 4 / (s - 1) ^ 2) * ‖u‖ * ‖v‖ := by
            rw [Real.sqrt_mul hC_nonneg, Real.sqrt_sq (norm_nonneg u)])

/-- Evaluation formula for `fenePotentialCLM`. -/
@[simp] theorem fenePotentialCLM_apply {s : ℝ} (hs : 1 < s) (u v : FeneH1 s) :
    fenePotentialCLM hs u v = fenePotentialForm s u v := by
  rfl

end Papers.arxiv_2602_07752
