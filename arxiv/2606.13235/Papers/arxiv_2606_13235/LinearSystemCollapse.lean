module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefanos Georgiadis, "Analysis of a
   nonisothermal Maxwell--Stefan system with degenerate thermal conductivity", arXiv:2606.13235,
   https://arxiv.org/abs/2606.13235. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_13235.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Structural Collapse of the Nonisothermal Maxwell--Stefan Linear System (`arXiv:2606.13235`)

This module proves that the distributional Maxwell--Stefan linear system `\eqref{linearsystem}`
(`L87`) with `d_i = \nabla(\rho_i \theta)` and total mass normalization `\sum_i \rho_i = 1`
(`L106`) forces `\nabla\theta = 0` in `\mathcal{D}'((0, T) \times \Omega)` and thereby collapses
every `WeakSolution` and every `ApproxSolution` (`\label{defmeas}`, Section 3)
to a spatially and temporally constant temperature matching the initial datum `\theta^0` weakly
against `H^1(\Omega)`.

## Main declarations

* `Papers.arxiv_2606_13235.maxwellStefan_skew_sum_zero`: pointwise cancellation of
  `\sum_{i=1}^n \sum_{j \neq i} D_{ij}^{-1} (\rho_j J_i - \rho_i J_j)` for symmetric `D_{ij}`.
* `Papers.arxiv_2606_13235.spatialGradDistPairing_temp_eq_zero`: summing `\eqref{linearsystem}`
  over `i` and using `\sum_i \rho_i = 1` yields `\langle \nabla\theta, \Phi \rangle = 0` for all
  `\Phi \in \mathcal{D}((0, T) \times \Omega, \mathbb{R}^3)`.
* `Papers.arxiv_2606_13235.WeakSolution.heatFlux_ae_zero`: every `WeakSolution` satisfies
  `J_e = 0` a.e. on `(0, T) × \Omega`.
* `Papers.arxiv_2606_13235.WeakSolution.initialTemp_orthogonal_h1`: every `WeakSolution`
  forces the initial temperature `\theta^0` to satisfy
  `\int_\Omega (\theta^0(x) - c_0) v(x) dx = 0` for some `c_0 \in \mathbb{R}` and all
  `v \in H^1(\Omega)`.
* `Papers.arxiv_2606_13235.ApproxSolution.grads_ae_zero`,
  `Papers.arxiv_2606_13235.ApproxSolution.heatFlux_ae_zero`, and
  `Papers.arxiv_2606_13235.ApproxSolution.initialTemp_orthogonal_w1p`: exact Section 3
  counterparts showing `\nabla(\theta^{\sigma,\epsilon})^{\alpha/2} = 0`,
  `\nabla\log\theta^{\sigma,\epsilon} = 0`, `\nabla\theta^{\sigma,\epsilon} = 0` a.e.,
  `J_e^{\sigma,\epsilon} = 0` a.e., and initial-datum orthogonality for `\theta^\sigma(\cdot, 0)`
  against `W^{1,16/5}(\Omega)`.

## Source correspondence

* `main.tex` lines 85--107:
  `maxwellStefan_skew_sum_zero`, `spatialGradDistPairing_temp_eq_zero`.
* `main.tex` lines 188--220:
  `WeakSolution.heatFlux_ae_zero`, `WeakSolution.initialTemp_orthogonal_h1`.
* `main.tex` lines 222--246, 270--297:
  `ApproxSolution.grads_ae_zero`, `ApproxSolution.heatFlux_ae_zero`,
  `ApproxSolution.initialTemp_orthogonal_w1p`.
-/

public section

noncomputable section

open MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2606_13235

/-! ### Helper Measure, Sobolev Slice, and Constant-in-Time Lemmas -/

section Helpers

private lemma cyl_measure_eq_prod (T : ℝ) (Ω : Opens Space3) :
    spaceTimeMeasure T Ω = (timeMeasure T).prod (spaceMeasure Ω) := by
  rw [spaceTimeMeasure_def, timeMeasure_def, spaceMeasure_def, spaceTimeCylinder_def,
    PaperLib.PDE.spaceTimeCylOpens_def, Measure.prod_restrict, ← Measure.volume_eq_prod]

private lemma finiteMeasure_space {Ω : Opens Space3}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set Space3)) :
    IsFiniteMeasure (spaceMeasure Ω) := by
  rw [spaceMeasure_def]
  exact isFiniteMeasure_restrict.mpr ((isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top.ne)

private lemma finiteMeasure_time {T : ℝ} : IsFiniteMeasure (timeMeasure T) := by
  rw [timeMeasure_def]
  exact isFiniteMeasure_restrict.mpr (Metric.isBounded_Ioo 0 T).measure_lt_top.ne

private lemma finiteMeasure_spaceTime {T : ℝ} {Ω : Opens Space3}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set Space3)) :
    IsFiniteMeasure (spaceTimeMeasure T Ω) := by
  rw [cyl_measure_eq_prod]
  have : IsFiniteMeasure (timeMeasure T) := finiteMeasure_time (T := T)
  have : IsFiniteMeasure (spaceMeasure Ω) := finiteMeasure_space hΩ
  infer_instance

private lemma continuous_sliceRight_div (T : ℝ) (Ω : Opens Space3)
    (Φ : 𝓓(spaceTimeCylinder T Ω, Space3)) :
    Continuous (fun p : ℝ × Space3 ↦ TestFunction.divergenceCLM
      (TestFunction.sliceRight (O := Ω) (V := spaceTimeCylinder T Ω)
        (fun q hq ↦ ((mem_spaceTimeCylinder T Ω q).mp hq).2) Φ p.1) p.2) := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ)
  have hdiv_eq : ∀ p : ℝ × Space3, TestFunction.divergenceCLM
      (TestFunction.sliceRight (O := Ω) (V := spaceTimeCylinder T Ω)
        (fun q hq ↦ ((mem_spaceTimeCylinder T Ω q).mp hq).2) Φ p.1) p.2 =
      ∑ k : Fin 3, (fderiv ℝ (Φ : ℝ × Space3 → Space3) p
        (0, EuclideanSpace.single k (1 : ℝ))).ofLp k := by
    intro p
    rw [TestFunction.divergenceCLM_apply_eq_sum b.toBasis]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcoord : ∀ x : Space3, b.toBasis.repr
        (TestFunction.sliceRight (O := Ω) (V := spaceTimeCylinder T Ω)
          (fun q hq ↦ ((mem_spaceTimeCylinder T Ω q).mp hq).2) Φ p.1 x) k =
        (Φ (p.1, x)).ofLp k := fun x ↦ by
      rw [b.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
      exact congrArg (fun z : Space3 ↦ z.ofLp k)
        (TestFunction.sliceRight_apply (hO := (fun q hq ↦ ((mem_spaceTimeCylinder T Ω q).mp hq).2))
          Φ p.1 x)
    have hslice_fun : ∀ x,
        lineDeriv ℝ (fun y ↦ b.toBasis.repr
          (TestFunction.sliceRight (O := Ω) (V := spaceTimeCylinder T Ω)
            (fun q hq ↦ ((mem_spaceTimeCylinder T Ω q).mp hq).2) Φ p.1 y) k) x (b.toBasis k) =
        (fderiv ℝ (Φ : ℝ × Space3 → Space3) (p.1, x) (0, b.toBasis k)).ofLp k := fun x ↦ by
      simp_rw [hcoord]
      let hproj : Space3 →L[ℝ] ℝ := EuclideanSpace.proj k
      have hcomp : HasFDerivAt (fun y ↦ Φ (p.1, y))
          ((fderiv ℝ (Φ : ℝ × Space3 → Space3) (p.1, x)).comp
            (ContinuousLinearMap.inr ℝ ℝ Space3)) x :=
        (Φ.contDiff.differentiable (by simp) (p.1, x)).hasFDerivAt.comp x
          (hasFDerivAt_prodMk_right p.1 x)
      have hfun_eq : (hproj ∘ fun y ↦ Φ (p.1, y)) = fun y ↦ (Φ (p.1, y)).ofLp k := by
        funext y; simp [hproj]
      have hd : HasFDerivAt (fun y ↦ (Φ (p.1, y)).ofLp k)
          (hproj.comp ((fderiv ℝ (Φ : ℝ × Space3 → Space3) (p.1, x)).comp
            (ContinuousLinearMap.inr ℝ ℝ Space3))) x :=
        hfun_eq ▸ hproj.hasFDerivAt.comp x hcomp
      rw [hd.differentiableAt.lineDeriv_eq_fderiv, hd.fderiv]
      simp [hproj]
    rw [hslice_fun p.2]
    have hbk : b.toBasis k = EuclideanSpace.single k (1 : ℝ) := by
      simp [b, EuclideanSpace.basisFun_apply]
    rw [hbk]
  simp_rw [hdiv_eq]
  refine continuous_finsetSum _ fun k _ ↦ ?_
  have hfd : Continuous (fun p : ℝ × Space3 ↦ fderiv ℝ (Φ : ℝ × Space3 → Space3) p
      (0, EuclideanSpace.single k (1 : ℝ))) :=
    (Φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  exact (EuclideanSpace.proj k).continuous.comp hfd

private lemma memLp_inf_sliceRight_div (A : SystemAssumptions)
    (Φ : 𝓓(spaceTimeCylinder A.T A.Ω, Space3)) :
    MemLp (fun p : ℝ × Space3 ↦ TestFunction.divergenceCLM
      (TestFunction.sliceRight (O := A.Ω) (V := spaceTimeCylinder A.T A.Ω)
        (fun q hq ↦ ((mem_spaceTimeCylinder A.T A.Ω q).mp hq).2) Φ p.1) p.2)
      ∞ (spaceTimeMeasure A.T A.Ω) := by
  have hcont := continuous_sliceRight_div A.T A.Ω Φ
  have hsupp_sub : Function.support (fun p : ℝ × Space3 ↦ TestFunction.divergenceCLM
      (TestFunction.sliceRight (O := A.Ω) (V := spaceTimeCylinder A.T A.Ω)
        (fun q hq ↦ ((mem_spaceTimeCylinder A.T A.Ω q).mp hq).2) Φ p.1) p.2) ⊆
      tsupport (Φ : ℝ × Space3 → Space3) := by
    intro p hp
    rw [Function.mem_support] at hp
    by_contra hnot
    refine hp ?_
    have hnear : ∀ᶠ q in nhds p, Φ q = 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp hnot)
    rw [nhds_prod_eq] at hnear
    obtain ⟨U, hU, V, hV, hUV⟩ := Filter.eventually_prod_iff.mp hnear
    have hV_zero : (fun y ↦ (TestFunction.sliceRight (O := A.Ω)
        (V := spaceTimeCylinder A.T A.Ω)
        (fun q hq ↦ ((mem_spaceTimeCylinder A.T A.Ω q).mp hq).2) Φ p.1) y) =ᶠ[nhds p.2] 0 := by
      filter_upwards [hV] with y hy
      have hsr := TestFunction.sliceRight_apply
        (hO := (fun q hq ↦ ((mem_spaceTimeCylinder A.T A.Ω q).mp hq).2)) Φ p.1 y
      rw [hsr, Pi.zero_apply]
      exact hUV (mem_of_mem_nhds hU) hy
    have hfd_zero :
        fderiv ℝ (TestFunction.sliceRight (O := A.Ω) (V := spaceTimeCylinder A.T A.Ω)
          (fun q hq ↦ ((mem_spaceTimeCylinder A.T A.Ω q).mp hq).2) Φ p.1 :
          Space3 → Space3) p.2 = 0 := by
      rw [hV_zero.fderiv_eq]; simp
    rw [TestFunction.divergenceCLM_apply, hfd_zero]
    simp
  have hcpt : HasCompactSupport (fun p : ℝ × Space3 ↦ TestFunction.divergenceCLM
      (TestFunction.sliceRight (O := A.Ω) (V := spaceTimeCylinder A.T A.Ω)
        (fun q hq ↦ ((mem_spaceTimeCylinder A.T A.Ω q).mp hq).2) Φ p.1) p.2) :=
    HasCompactSupport.of_support_subset_isCompact Φ.hasCompactSupport hsupp_sub
  rw [spaceTimeMeasure_def]
  exact (hcont.memLp_of_hasCompactSupport (p := ∞) hcpt).restrict _

private lemma testFunction_prod_inner_grad_eq (T : ℝ) (Ω : Opens Space3)
    (η : 𝓓(⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩, ℝ)) (ψ : 𝓓(Ω, ℝ)) (v : Space3) :
    let hQ : ((⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ) ×ˢ (Ω : Set Space3) ⊆
        (spaceTimeCylinder T Ω : Set (ℝ × Space3)) := by
      intro p hp; exact (mem_spaceTimeCylinder T Ω p).mpr hp
    let Φ : 𝓓(spaceTimeCylinder T Ω, Space3) :=
      TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ v)
        (TestFunction.prodSMulCLM ψ hQ η)
    ∀ p : ℝ × Space3,
      TestFunction.divergenceCLM
        (TestFunction.sliceRight (O := Ω) (V := spaceTimeCylinder T Ω)
          (fun q hq ↦ ((mem_spaceTimeCylinder T Ω q).mp hq).2) Φ p.1) p.2 =
      η p.1 * lineDeriv ℝ (ψ : Space3 → ℝ) p.2 v := by
  intro hQ Φ p
  have hslice :
      TestFunction.sliceRight (O := Ω) (V := spaceTimeCylinder T Ω)
        (fun q hq ↦ ((mem_spaceTimeCylinder T Ω q).mp hq).2) Φ p.1 =
      TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ v) (η p.1 • ψ) := by
    ext x i
    have hsr := TestFunction.sliceRight_apply
      (hO := (fun q hq ↦ ((mem_spaceTimeCylinder T Ω q).mp hq).2)) Φ p.1 x
    rw [hsr]
    simp only [Φ, TestFunction.postcompCLM_apply]
    simp [Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [hslice, TestFunction.divergenceCLM_postcompCLM_toSpanSingleton,
    TestFunction.lineDerivOp_apply]
  have hd : DifferentiableAt ℝ (ψ : Space3 → ℝ) p.2 := ψ.contDiff.differentiable (by simp) p.2
  have hcoe : (⇑(η p.1 • ψ) : Space3 → ℝ) = η p.1 • (ψ : Space3 → ℝ) := rfl
  rw [hcoe, (hd.const_smul (η p.1)).lineDeriv_eq_fderiv, hd.lineDeriv_eq_fderiv,
    fderiv_const_smul hd, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]

private lemma hasSpaceTimeWeakGrad_self_zero {T : ℝ} {Ω : Opens Space3}
    (hΩ_lip : IsBoundedLipschitzDomain (Ω : Set Space3))
    {θ : ℝ × Space3 → ℝ} (hθ : MemLp θ 2 (spaceTimeMeasure T Ω))
    (hdist : ∀ Φ : 𝓓(spaceTimeCylinder T Ω, Space3), spatialGradDistPairing T Ω θ Φ = 0) :
    PaperLib.PDE.HasSpaceTimeWeakGrad T Ω θ 0 := by
  have _ : IsFiniteMeasure (spaceTimeMeasure T Ω) := finiteMeasure_spaceTime (T := T) hΩ_lip
  rw [PaperLib.PDE.hasSpaceTimeWeakGrad_iff_sep]
  refine ⟨by
    simpa [spaceTimeMeasure_def, spaceTimeCylinder_def, PaperLib.PDE.spaceTimeCylOpens_def]
      using hθ, MemLp.zero, fun η ψ hη hηc hηs hψ hψc hψs v ↦ ?_⟩
  let I : Opens ℝ := ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩
  let η' : 𝓓(I, ℝ) := ⟨η, hη, hηc, hηs⟩
  let ψ' : 𝓓(Ω, ℝ) := ⟨ψ, hψ, hψc, hψs⟩
  have hQ : (I : Set ℝ) ×ˢ (Ω : Set Space3) ⊆
      (spaceTimeCylinder T Ω : Set (ℝ × Space3)) := by
    intro p hp; exact (mem_spaceTimeCylinder T Ω p).mpr hp
  let Φ : 𝓓(spaceTimeCylinder T Ω, Space3) :=
    TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ v)
      (TestFunction.prodSMulCLM ψ' hQ η')
  have hpair := hdist Φ
  rw [spatialGradDistPairing_def, neg_eq_zero] at hpair
  simp only [Pi.zero_apply, inner_zero_left, mul_zero, add_zero]
  refine Eq.trans ?_ hpair
  rw [← PaperLib.PDE.spaceTimeCylOpens_def, ← spaceTimeCylinder_def]
  congr 1
  funext p
  have hdiv := testFunction_prod_inner_grad_eq T Ω η' ψ' v p
  dsimp only [η', ψ', Φ] at hdiv
  change η p.1 * lineDeriv ℝ ψ p.2 v * θ p = _
  rw [hdiv]
  change η p.1 * lineDeriv ℝ ψ p.2 v * θ p = θ p * (η p.1 * lineDeriv ℝ ψ p.2 v)
  ring

private lemma ae_slice_const_of_hasSpaceTimeWeakGrad_zero {T : ℝ} {Ω : Opens Space3}
    (hΩ_conn : IsConnected (Ω : Set Space3))
    {θ : ℝ × Space3 → ℝ} (hθ_grad : PaperLib.PDE.HasSpaceTimeWeakGrad T Ω θ 0) :
    ∀ᵐ t ∂timeMeasure T,
      ∃ c : ℝ, (fun x ↦ θ (t, x)) =ᵐ[spaceMeasure Ω] fun _ ↦ c := by
  obtain ⟨-, -, hw1p⟩ := PaperLib.PDE.hasSpaceTimeWeakGrad_iff_ae_w1p.mp hθ_grad
  rw [timeMeasure_def]
  filter_upwards [hw1p] with t ⟨w, hwv, hwg⟩
  have hwg0 : TauCeti.W1p.gradient w = 0 := by
    ext1
    filter_upwards [hwg, Lp.coeFn_zero Space3 2 (volume.restrict (Ω : Set Space3))] with x hx hx0
    exact hx.trans hx0.symm
  obtain ⟨c, hc⟩ :=
    TauCeti.W1p.exists_value_ae_eq_const_of_gradient_eq_zero hΩ_conn.isPreconnected hwg0
  refine ⟨c, ?_⟩
  rw [spaceMeasure_def]
  filter_upwards [hwv, hc] with x hxv hxc
  exact hxv.symm.trans hxc

private lemma hasSpaceTimeWeakGrad_comp_zero {T : ℝ} {Ω : Opens Space3}
    (hΩ_conn : IsConnected (Ω : Set Space3))
    (hΩ_lip : IsBoundedLipschitzDomain (Ω : Set Space3))
    {θ : ℝ × Space3 → ℝ} (hθ_grad : PaperLib.PDE.HasSpaceTimeWeakGrad T Ω θ 0)
    (f : ℝ → ℝ) (u : ℝ × Space3 → ℝ) (hu_mem : MemLp u 2 (spaceTimeMeasure T Ω))
    (hu_eq : u =ᵐ[spaceTimeMeasure T Ω] fun p ↦ f (θ p)) :
    PaperLib.PDE.HasSpaceTimeWeakGrad T Ω u 0 := by
  have _ : IsFiniteMeasure (spaceMeasure Ω) := finiteMeasure_space hΩ_lip
  have _ : IsFiniteMeasure (volume.restrict (Ω : Set Space3)) := by
    rwa [← spaceMeasure_def]
  have _ : IsFiniteMeasure (timeMeasure T) := finiteMeasure_time (T := T)
  have hprod := cyl_measure_eq_prod T Ω
  have hslice_θ := ae_slice_const_of_hasSpaceTimeWeakGrad_zero hΩ_conn hθ_grad
  have hslice_u : ∀ᵐ t ∂timeMeasure T, (fun x ↦ u (t, x)) =ᵐ[spaceMeasure Ω]
      fun x ↦ f (θ (t, x)) := by
    rw [hprod] at hu_eq
    exact Measure.ae_ae_of_ae_prod hu_eq
  rw [PaperLib.PDE.hasSpaceTimeWeakGrad_iff_ae_w1p]
  refine ⟨by
    simpa [spaceTimeMeasure_def, spaceTimeCylinder_def, PaperLib.PDE.spaceTimeCylOpens_def]
      using hu_mem, MemLp.zero, ?_⟩
  rw [← timeMeasure_def]
  filter_upwards [hslice_θ, hslice_u] with t ⟨c, htc⟩ htu
  refine ⟨TauCeti.W1p.const (f c), ?_, ?_⟩
  · rw [TauCeti.W1p.value_const]
    have hc_ae := Lp.coeFn_const 2 (volume.restrict (Ω : Set Space3)) (f c)
    rw [spaceMeasure_def] at htc htu
    filter_upwards [hc_ae, htc, htu] with x hxconst hxc hxu
    rw [hxconst, Function.const_apply, hxu, hxc]
  · rw [TauCeti.W1p.gradient_const]
    filter_upwards [Lp.coeFn_zero Space3 2 (volume.restrict (Ω : Set Space3))] with x hx0
    exact hx0

private def sepTestFunctionLpW1p (T : ℝ) (Ω : Opens Space3) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (η : ℝ → ℝ) (hη_cont : Continuous η) (v : W1pSpace Ω p) : TestFunctionLpW1p T Ω p where
  slice t := η t • v
  memLp_val := by
    have hsm : Continuous (fun t ↦ η t • TauCeti.W1p.value v) :=
      hη_cont.smul continuous_const
    have heq : (fun t ↦ TauCeti.W1p.value (η t • v)) = fun t ↦ η t • TauCeti.W1p.value v := by
      funext t
      ext1
      exact (TauCeti.W1p.value_smul_ae (η t) v).trans
        (Lp.coeFn_smul (η t) (TauCeti.W1p.value v)).symm
    rw [heq]
    have hmem_Icc : MemLp (fun t ↦ η t • TauCeti.W1p.value v) p
        (volume.restrict (Icc (0 : ℝ) T)) :=
      hsm.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
        measurableSet_Icc Subset.rfl p
    rw [timeMeasure_def]
    exact hmem_Icc.mono_measure (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  memLp_grad := by
    have hsm : Continuous (fun t ↦ η t • TauCeti.W1p.gradient v) :=
      hη_cont.smul continuous_const
    have heq : (fun t ↦ TauCeti.W1p.gradient (η t • v)) =
        fun t ↦ η t • TauCeti.W1p.gradient v := by
      funext t
      rw [TauCeti.W1p.gradient_coe, TauCeti.W1p.gradient_coe]
      change TauCeti.Sobolev1JetLp.gradient (η t • (v : TauCeti.Sobolev1JetLp volume Ω p)) =
        η t • TauCeti.Sobolev1JetLp.gradient (v : TauCeti.Sobolev1JetLp volume Ω p)
      rw [← TauCeti.Sobolev1JetLp.gradientL_apply, ← TauCeti.Sobolev1JetLp.gradientL_apply,
        map_smul]
    rw [heq]
    have hmem_Icc : MemLp (fun t ↦ η t • TauCeti.W1p.gradient v) p
        (volume.restrict (Icc (0 : ℝ) T)) :=
      hsm.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
        measurableSet_Icc Subset.rfl p
    rw [timeMeasure_def]
    exact hmem_Icc.mono_measure (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)

private lemma fluxGradPairingLp_eq_zero_of_ae_zero {T : ℝ} {Ω : Opens Space3}
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hΩ_lip : IsBoundedLipschitzDomain (Ω : Set Space3))
    {Je : ℝ × Space3 → Space3} (hJe0 : Je =ᵐ[spaceTimeMeasure T Ω] 0)
    (ψ : TestFunctionLpW1p T Ω p) :
    fluxGradPairingLp T Ω p Je ψ = 0 := by
  have _ : IsFiniteMeasure (spaceMeasure Ω) := finiteMeasure_space hΩ_lip
  have hprod := cyl_measure_eq_prod T Ω
  rw [hprod] at hJe0
  have hslice : ∀ᵐ t ∂timeMeasure T,
      (fun x ↦ Je (t, x)) =ᵐ[spaceMeasure Ω] fun _ ↦ 0 := Measure.ae_ae_of_ae_prod hJe0
  rw [fluxGradPairingLp_def, ← timeMeasure_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hslice] with t hJe_t
  rw [spaceMeasure_def] at hJe_t
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hJe_t] with x hx
  simp [hx]

private lemma time_avg_ae_eq_initial_of_dualTimePairingLp_zero {T : ℝ} (hT : 0 < T)
    {Ω : Opens Space3} {q p : ℝ≥0∞} [Fact (1 ≤ p)] (h2p : 2 ≤ p)
    (hΩ_lip : IsBoundedLipschitzDomain (Ω : Set Space3))
    {θ : ℝ × Space3 → ℝ} (hθ_mem : MemLp θ 2 (spaceTimeMeasure T Ω))
    {dtθ : ℝ → W1pDual Ω p} {θ₀ : Space3 → ℝ}
    (hdtθ_trace : HasWeakTimeDerivWithInitialLp T Ω q p θ dtθ θ₀)
    (hdual0 : ∀ ψ : TestFunctionLpW1p T Ω p, dualTimePairingLp T Ω p dtθ ψ = 0)
    (v : W1pSpace Ω p) :
    (fun t ↦ ∫ x in (Ω : Set Space3), θ (t, x) * TauCeti.W1p.value v x) =ᵐ[timeMeasure T]
      (fun _ ↦ ∫ x in (Ω : Set Space3), θ₀ x * TauCeti.W1p.value v x) := by
  have _ : IsFiniteMeasure (spaceMeasure Ω) := finiteMeasure_space hΩ_lip
  have _ : IsFiniteMeasure (timeMeasure T) := finiteMeasure_time (T := T)
  have hprod := cyl_measure_eq_prod T Ω
  have hdt_zero : ∀ (η : ℝ → ℝ), Continuous η →
      ∫ t in Ioo (0 : ℝ) T, η t * dtθ t v = 0 := by
    intro η hη
    have hpair := hdual0 (sepTestFunctionLpW1p T Ω p η hη v)
    rw [dualTimePairingLp_def] at hpair
    refine Eq.trans ?_ hpair
    congr 1
    funext t
    exact ((dtθ t).map_smul (η t) v).symm
  let F : ℝ → ℝ := fun t ↦ ∫ x in (Ω : Set Space3), θ (t, x) * TauCeti.W1p.value v x
  have hF_int : Integrable F (timeMeasure T) := by
    have hv_mem : MemLp (fun p : ℝ × Space3 ↦ TauCeti.W1p.value v p.2) 2
        (spaceTimeMeasure T Ω) := by
      have _ : IsFiniteMeasure (volume.restrict (Ω : Set Space3)) := by
        rwa [← spaceMeasure_def]
      have hv_sp : MemLp (TauCeti.W1p.value v) 2 (spaceMeasure Ω) := by
        rw [spaceMeasure_def]; exact (Lp.memLp _).mono_exponent h2p
      rw [hprod]
      exact hv_sp.comp_snd (timeMeasure T)
    have hprod_int : Integrable (fun p : ℝ × Space3 ↦ θ p * TauCeti.W1p.value v p.2)
        ((timeMeasure T).prod (spaceMeasure Ω)) := by
      rw [← hprod]
      exact hθ_mem.integrable_mul hv_mem
    simpa [F, spaceMeasure_def] using hprod_int.integral_prod_left
  have hF_loc : LocallyIntegrableOn F (Ioo (0 : ℝ) T) volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict
      (by simpa [timeMeasure_def] using hF_int.locallyIntegrable)
  have hF_deriv0 : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Ioo 0 T →
      ∫ t, deriv ψ t • F t = 0 := by
    intro ψ hψ hψs
    have hψT : ψ T = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ (hψs hm).2.ne rfl
    have hψ0 : ψ 0 = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ (hψs hm).1.ne' rfl
    have hibp := ((hasWeakTimeDerivWithInitialLp_iff T Ω q p θ dtθ θ₀).mp hdtθ_trace).2 ψ
      (hψ.of_le (WithTop.coe_le_coe.mpr le_top)) hψT v
    rw [hψ0, zero_mul] at hibp
    have hdt0 := hdt_zero ψ hψ.continuous
    rw [hdt0, sub_zero, neg_eq_zero] at hibp
    have hcompl : ∫ t, deriv ψ t • F t = ∫ t in Ioo 0 T, deriv ψ t • F t :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
        have h0 : deriv ψ t = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
          ht (hψs (tsupport_deriv_subset hm))
        rw [h0, zero_smul]).symm
    rw [hcompl]
    simpa [F] using hibp
  obtain ⟨c, hc⟩ := hF_loc.exists_ae_eq_const_Ioo_of_integral_deriv_smul_eq_zero hF_deriv0
  rw [← timeMeasure_def] at hc
  let φ₀ : ℝ → ℝ := fun t ↦ T - t
  have hφ₀_cd : ContDiff ℝ 1 φ₀ := contDiff_const.sub contDiff_id
  have hφ₀_T : φ₀ T = 0 := sub_self T
  have hibp₀ := ((hasWeakTimeDerivWithInitialLp_iff T Ω q p θ dtθ θ₀).mp hdtθ_trace).2 φ₀
    hφ₀_cd hφ₀_T v
  have hdt₀ := hdt_zero φ₀ hφ₀_cd.continuous
  rw [hdt₀, sub_zero] at hibp₀
  have hderiv_φ₀ : ∀ t, deriv φ₀ t = -1 := fun t ↦ by
    have hd : HasDerivAt (fun s : ℝ ↦ T - s) (-1 : ℝ) t := by
      have hd1 : HasDerivAt (fun _ : ℝ ↦ T) (0 : ℝ) t := hasDerivAt_const t T
      have hd2 : HasDerivAt (fun s : ℝ ↦ s) (1 : ℝ) t := hasDerivAt_id t
      have hsub := hd1.sub hd2
      have heq : (fun s : ℝ ↦ T - s) = (fun _ : ℝ ↦ T) - (fun s : ℝ ↦ s) := rfl
      rw [heq, show (-1 : ℝ) = 0 - 1 by ring]
      exact hsub
    exact hd.deriv
  simp_rw [hderiv_φ₀] at hibp₀
  have hc_eval : -(∫ t in Ioo (0 : ℝ) T, (-1 : ℝ) * F t) = c * T := by
    calc
      -(∫ t in Ioo (0 : ℝ) T, (-1 : ℝ) * F t)
        = ∫ t in Ioo (0 : ℝ) T, F t := by
          simp_rw [neg_one_mul, integral_neg, neg_neg]
      _ = ∫ _t in Ioo (0 : ℝ) T, c := setIntegral_congr_ae measurableSet_Ioo
          (by rw [timeMeasure_def] at hc; exact (ae_restrict_iff' measurableSet_Ioo).mp hc)
      _ = c * T := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hT.le, sub_zero,
            mul_comm]
  rw [hc_eval] at hibp₀
  have hφ₀_0 : φ₀ 0 = T := sub_zero T
  rw [hφ₀_0, mul_comm T _] at hibp₀
  have hc_eq : c = ∫ x in (Ω : Set Space3), θ₀ x * TauCeti.W1p.value v x :=
    mul_right_cancel₀ hT.ne' hibp₀
  rw [hc_eq] at hc
  exact hc

private lemma exists_const_eq_initial_integral_of_slice_const_and_avg_w1p {T : ℝ} (hT : 0 < T)
    {Ω : Opens Space3} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hΩ_ne : (Ω : Set Space3).Nonempty)
    (hΩ_lip : IsBoundedLipschitzDomain (Ω : Set Space3))
    {θ : ℝ × Space3 → ℝ} {θ₀ : Space3 → ℝ}
    (hθ_slice : ∀ᵐ t ∂timeMeasure T,
      ∃ c : ℝ, (fun x ↦ θ (t, x)) =ᵐ[spaceMeasure Ω] fun _ ↦ c)
    (havg : ∀ v : W1pSpace Ω p,
      (fun t ↦ ∫ x in (Ω : Set Space3), θ (t, x) * TauCeti.W1p.value v x) =ᵐ[timeMeasure T]
        (fun _ ↦ ∫ x in (Ω : Set Space3), θ₀ x * TauCeti.W1p.value v x)) :
    ∃ c₀ : ℝ, ∀ v : W1pSpace Ω p,
      ∫ x in (Ω : Set Space3), θ₀ x * TauCeti.W1p.value v x =
        c₀ * ∫ x in (Ω : Set Space3), TauCeti.W1p.value v x := by
  have _ : IsFiniteMeasure (spaceMeasure Ω) := finiteMeasure_space hΩ_lip
  have _ : IsFiniteMeasure (volume.restrict (Ω : Set Space3)) := by
    rwa [← spaceMeasure_def]
  have hΩ_meas_pos : 0 < volume (Ω : Set Space3) :=
    Ω.isOpen.measure_pos volume hΩ_ne
  have hΩ_meas_ne : volume.real (Ω : Set Space3) ≠ 0 := by
    rw [measureReal_def]
    refine ENNReal.toReal_ne_zero.mpr
      ⟨hΩ_meas_pos.ne', (isBoundedLipschitzDomain_iff.mp hΩ_lip).1.measure_lt_top.ne⟩
  have htime_ne : timeMeasure T ≠ 0 := by
    rw [timeMeasure_def]
    intro h0
    have hm : volume (Ioo (0 : ℝ) T) = 0 := by
      simpa [Measure.restrict_apply_univ] using congrArg (fun μ : Measure ℝ ↦ μ univ) h0
    have hpos : 0 < volume (Ioo (0 : ℝ) T) :=
      isOpen_Ioo.measure_pos volume ⟨T / 2, by linarith, by linarith⟩
    exact hpos.ne' hm
  let v₁ : W1pSpace Ω p := TauCeti.W1p.const 1
  have hv₁_ae : ⇑(TauCeti.W1p.value v₁) =ᵐ[volume.restrict (Ω : Set Space3)] fun _ ↦ (1 : ℝ) := by
    change ⇑(TauCeti.W1p.value (TauCeti.W1p.const 1 : W1pSpace Ω p)) =ᵐ[volume.restrict ↑Ω]
      fun _ ↦ 1
    rw [TauCeti.W1p.value_const]
    exact Lp.coeFn_const p (volume.restrict (Ω : Set Space3)) 1
  have hmem_t0 : ∃ t₀ : ℝ, (∃ c, (fun x ↦ θ (t₀, x)) =ᵐ[spaceMeasure Ω] fun _ ↦ c) ∧
      (∫ x in (Ω : Set Space3), θ (t₀, x) * TauCeti.W1p.value v₁ x) =
        ∫ x in (Ω : Set Space3), θ₀ x * TauCeti.W1p.value v₁ x := by
    have hev : ∀ᵐ t ∂timeMeasure T,
        (∃ c, (fun x ↦ θ (t, x)) =ᵐ[spaceMeasure Ω] fun _ ↦ c) ∧
        (∫ x in (Ω : Set Space3), θ (t, x) * TauCeti.W1p.value v₁ x) =
          ∫ x in (Ω : Set Space3), θ₀ x * TauCeti.W1p.value v₁ x :=
      hθ_slice.and (havg v₁)
    by_contra hnone
    push Not at hnone
    have hzero : ∀ᵐ t ∂timeMeasure T, False := by
      filter_upwards [hev] with t ⟨ht1, ht2⟩
      exact hnone t ht1 ht2
    rw [ae_iff, not_false_eq_true] at hzero
    exact htime_ne (Measure.measure_univ_eq_zero.mp (by simpa using hzero))
  obtain ⟨t₀, ⟨c₀, hc₀⟩, ht₀_avg⟩ := hmem_t0
  refine ⟨c₀, fun v ↦ ?_⟩
  have hmem_t : ∃ t : ℝ, (∃ c, (fun x ↦ θ (t, x)) =ᵐ[spaceMeasure Ω] fun _ ↦ c) ∧
      (∫ x in (Ω : Set Space3), θ (t, x) * TauCeti.W1p.value v₁ x) =
        ∫ x in (Ω : Set Space3), θ₀ x * TauCeti.W1p.value v₁ x ∧
      (∫ x in (Ω : Set Space3), θ (t, x) * TauCeti.W1p.value v x) =
        ∫ x in (Ω : Set Space3), θ₀ x * TauCeti.W1p.value v x := by
    have hev : ∀ᵐ t ∂timeMeasure T,
        (∃ c, (fun x ↦ θ (t, x)) =ᵐ[spaceMeasure Ω] fun _ ↦ c) ∧
        (∫ x in (Ω : Set Space3), θ (t, x) * TauCeti.W1p.value v₁ x) =
          ∫ x in (Ω : Set Space3), θ₀ x * TauCeti.W1p.value v₁ x ∧
        (∫ x in (Ω : Set Space3), θ (t, x) * TauCeti.W1p.value v x) =
          ∫ x in (Ω : Set Space3), θ₀ x * TauCeti.W1p.value v x :=
      hθ_slice.and ((havg v₁).and (havg v))
    by_contra hnone
    push Not at hnone
    have hzero : ∀ᵐ t ∂timeMeasure T, False := by
      filter_upwards [hev] with t ⟨ht1, ht2, ht3⟩
      exact hnone t ht1 ht2 ht3
    rw [ae_iff] at hzero
    exact htime_ne (Measure.measure_univ_eq_zero.mp (by simpa using hzero))
  obtain ⟨t, ⟨ct, hct⟩, ht_avg_v₁, ht_avg_v⟩ := hmem_t
  have hc_val : ∀ (s cs : ℝ),
      (fun x ↦ θ (s, x)) =ᵐ[spaceMeasure Ω] (fun _ ↦ cs) →
      (∫ x in (Ω : Set Space3), θ (s, x) * TauCeti.W1p.value v₁ x) =
        ∫ x in (Ω : Set Space3), θ₀ x * TauCeti.W1p.value v₁ x →
      cs * volume.real (Ω : Set Space3) =
        ∫ x in (Ω : Set Space3), θ₀ x * TauCeti.W1p.value v₁ x := fun s cs hcs havg1 ↦ by
    rw [spaceMeasure_def] at hcs
    rw [← havg1]
    calc
      cs * volume.real (Ω : Set Space3)
        = ∫ _x in (Ω : Set Space3), cs * (1 : ℝ) := by
          rw [mul_one, setIntegral_const, smul_eq_mul, mul_comm]
      _ = ∫ x in (Ω : Set Space3), θ (s, x) * TauCeti.W1p.value v₁ x := by
          refine integral_congr_ae ?_
          filter_upwards [hcs, hv₁_ae] with x hxθ hx1
          rw [hxθ, hx1]
  have hc₀_eq : c₀ = ct := by
    have h1 := hc_val t₀ c₀ hc₀ ht₀_avg
    have h2 := hc_val t ct hct ht_avg_v₁
    exact mul_right_cancel₀ hΩ_meas_ne (h1.trans h2.symm)
  rw [spaceMeasure_def] at hct
  rw [← ht_avg_v]
  calc
    ∫ x in (Ω : Set Space3), θ (t, x) * TauCeti.W1p.value v x
      = ∫ x in (Ω : Set Space3), c₀ * TauCeti.W1p.value v x := by
        refine integral_congr_ae ?_
        filter_upwards [hct] with x hx
        rw [hx, ← hc₀_eq]
    _ = c₀ * ∫ x in (Ω : Set Space3), TauCeti.W1p.value v x := by
        rw [integral_const_mul]

end Helpers

/-! ### Skew-Symmetry Cancellation and Distributional Gradient Collapse -/

/-- Pointwise skew-symmetry cancellation (`L87`): whenever `D i j = D j i`, summing the
Maxwell--Stefan friction terms `-(D i j)⁻¹ • (ρ j • J i - ρ i • J j)` over `i` gives `0`. -/
theorem maxwellStefan_skew_sum_zero {n : ℕ} (D : Fin n → Fin n → ℝ) (hD_symm : ∀ i j, D i j = D j i)
    (ρ : Fin n → ℝ) (J : Fin n → Space3) :
    ∑ i : Fin n, (-∑ j : Fin n with j ≠ i, (D i j)⁻¹ • (ρ j • J i - ρ i • J j)) = 0 := by
  let f : Fin n → Fin n → Space3 := fun i j ↦
    if i = j then 0 else (D i j)⁻¹ • (ρ j • J i - ρ i • J j)
  have hf_sum : ∀ i : Fin n,
      (∑ j : Fin n with j ≠ i, (D i j)⁻¹ • (ρ j • J i - ρ i • J j)) = ∑ j : Fin n, f i j := by
    intro i
    have hflt : (∑ j : Fin n with j ≠ i, f i j) =
        ∑ j : Fin n with j ≠ i, (D i j)⁻¹ • (ρ j • J i - ρ i • J j) :=
      Finset.sum_congr rfl fun j hj ↦ by
        simp [f, (Finset.mem_filter.mp hj).2.symm]
    rw [← hflt]
    have h2 : ∑ j : Fin n with ¬ (j ≠ i), f i j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      simp only [Finset.mem_filter, not_not] at hj
      simp [f, hj.2]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ j ≠ i) (fun j ↦ f i j), h2,
      add_zero]
  have hskew : ∀ i j : Fin n, f i j + f j i = 0 := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp [f]
    · have hji : j ≠ i := Ne.symm hij
      simp only [f, hij, hji, ↓reduceIte, hD_symm j i]
      rw [← smul_add]
      have hcomm : (ρ j • J i - ρ i • J j) + (ρ i • J j - ρ j • J i) = 0 := by abel
      rw [hcomm, smul_zero]
  simp_rw [hf_sum, Finset.sum_neg_distrib, neg_eq_zero]
  have h2 : (∑ i : Fin n, ∑ j : Fin n, f i j) + (∑ i : Fin n, ∑ j : Fin n, f j i) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j _ ↦ hskew i j
  have hswap : (∑ i : Fin n, ∑ j : Fin n, f j i) = ∑ i : Fin n, ∑ j : Fin n, f i j :=
    Finset.sum_comm
  rw [hswap] at h2
  have hzero : (2 : ℝ) • (∑ i : Fin n, ∑ j : Fin n, f i j) = 0 := by
    simpa [two_smul] using h2
  exact (smul_eq_zero.mp hzero).resolve_left two_ne_zero

/-- Summing `\eqref{linearsystem}` (`L87`) over `i : Fin A.n` together with `\sum_i \rho_i = 1`
(`L106`) forces `spatialGradDistPairing A.T A.Ω \theta \Phi = 0` for every test vector field
`\Phi \in \mathcal{D}((0, T) \times \Omega, \mathbb{R}^3)`. -/
theorem spatialGradDistPairing_temp_eq_zero (A : SystemAssumptions)
    {ρ : Fin A.n → ℝ × Space3 → ℝ} {θ : ℝ × Space3 → ℝ}
    {J : Fin A.n → ℝ × Space3 → Space3}
    (hρ_mem : ∀ i, MemLp (ρ i) 2 (spaceTimeMeasure A.T A.Ω))
    (hθ_mem : MemLp θ 2 (spaceTimeMeasure A.T A.Ω))
    (hJ_mem : ∀ i, MemLp (J i) 2 (spaceTimeMeasure A.T A.Ω))
    (hρ_nonneg : ∀ i, ∀ᵐ p ∂spaceTimeMeasure A.T A.Ω, 0 ≤ ρ i p)
    (hρ_sum : ∀ᵐ p ∂spaceTimeMeasure A.T A.Ω, ∑ i : Fin A.n, ρ i p = 1)
    (hlin : IsMaxwellStefanLinearSystem A ρ θ J)
    (Φ : 𝓓(spaceTimeCylinder A.T A.Ω, Space3)) :
    spatialGradDistPairing A.T A.Ω θ Φ = 0 := by
  have _ : IsFiniteMeasure (spaceTimeMeasure A.T A.Ω) := finiteMeasure_spaceTime (T := A.T) A.hΩ_lip
  have hdiv_mem : MemLp (fun p : ℝ × Space3 ↦ TestFunction.divergenceCLM
      (TestFunction.sliceRight (O := A.Ω) (V := spaceTimeCylinder A.T A.Ω)
        (fun q hq ↦ ((mem_spaceTimeCylinder A.T A.Ω q).mp hq).2) Φ p.1) p.2)
      ∞ (spaceTimeMeasure A.T A.Ω) :=
    memLp_inf_sliceRight_div A Φ
  have hΦ_mem : MemLp (Φ : ℝ × Space3 → Space3) ∞ (spaceTimeMeasure A.T A.Ω) := by
    rw [spaceTimeMeasure_def]
    exact (Φ.continuous.memLp_of_hasCompactSupport (p := ∞) Φ.hasCompactSupport).restrict _
  have hρ_bdd : ∀ i : Fin A.n, MemLp (ρ i) ∞ (spaceTimeMeasure A.T A.Ω) := by
    intro i
    refine memLp_top_of_bound (hρ_mem i).aestronglyMeasurable (1 : ℝ) ?_
    have hall : ∀ᵐ p ∂spaceTimeMeasure A.T A.Ω, ∀ j : Fin A.n, 0 ≤ ρ j p :=
      ae_all_iff.mpr hρ_nonneg
    filter_upwards [hall, hρ_sum] with p hp_nonneg hp_sum
    rw [Real.norm_eq_abs, abs_of_nonneg (hp_nonneg i)]
    calc
      ρ i p ≤ ∑ j : Fin A.n, ρ j p :=
          Finset.single_le_sum (fun j _ ↦ hp_nonneg j) (Finset.mem_univ i)
      _ = 1 := hp_sum
  have h_lhs_int : ∀ i : Fin A.n, Integrable (fun p : ℝ × Space3 ↦
      ⟪-∑ j : Fin A.n with j ≠ i, (A.D i j)⁻¹ • (ρ j p • J i p - ρ i p • J j p),
        Φ p⟫_ℝ) (spaceTimeMeasure A.T A.Ω) := by
    intro i
    have hterm_mem : ∀ j : Fin A.n, MemLp (fun p : ℝ × Space3 ↦
        (A.D i j)⁻¹ • (ρ j p • J i p - ρ i p • J j p)) 2 (spaceTimeMeasure A.T A.Ω) := by
      intro j
      have h1 : MemLp (fun p ↦ ρ j p • J i p) 2 (spaceTimeMeasure A.T A.Ω) :=
        (hρ_bdd j).smul (hJ_mem i)
      have h2 : MemLp (fun p ↦ ρ i p • J j p) 2 (spaceTimeMeasure A.T A.Ω) :=
        (hρ_bdd i).smul (hJ_mem j)
      exact (h1.sub h2).const_smul (A.D i j)⁻¹
    have hsum_mem : MemLp (fun p ↦ -∑ j : Fin A.n with j ≠ i,
        (A.D i j)⁻¹ • (ρ j p • J i p - ρ i p • J j p)) 2 (spaceTimeMeasure A.T A.Ω) := by
      have hfin : MemLp (fun p ↦ ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i),
          (A.D i j)⁻¹ • (ρ j p • J i p - ρ i p • J j p)) 2 (spaceTimeMeasure A.T A.Ω) :=
        MeasureTheory.memLp_finsetSum _ fun j _ ↦ hterm_mem j
      exact hfin.neg
    have hmem1 : Integrable (fun p ↦ ‖-∑ j : Fin A.n with j ≠ i,
        (A.D i j)⁻¹ • (ρ j p • J i p - ρ i p • J j p)‖ * ‖Φ p‖)
        (spaceTimeMeasure A.T A.Ω) := by
      have hm := (hsum_mem.norm.integrable one_le_two).mul_of_top_right hΦ_mem.norm
      exact hm.congr (Filter.Eventually.of_forall fun p ↦ mul_comm _ _)
    have hmeas : AEStronglyMeasurable (fun p : ℝ × Space3 ↦
        ⟪-∑ j : Fin A.n with j ≠ i, (A.D i j)⁻¹ • (ρ j p • J i p - ρ i p • J j p),
          Φ p⟫_ℝ) (spaceTimeMeasure A.T A.Ω) :=
      hsum_mem.aestronglyMeasurable.inner hΦ_mem.aestronglyMeasurable
    exact hmem1.mono' hmeas (Filter.Eventually.of_forall fun p ↦ by
      rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
  have h_rhs_int : ∀ i : Fin A.n, Integrable (fun p : ℝ × Space3 ↦
      speciesPartialPressure (ρ i) θ p * TestFunction.divergenceCLM
        (TestFunction.sliceRight (O := A.Ω) (V := spaceTimeCylinder A.T A.Ω)
          (fun q hq ↦ ((mem_spaceTimeCylinder A.T A.Ω q).mp hq).2) Φ p.1) p.2)
      (spaceTimeMeasure A.T A.Ω) := fun i ↦ by
    have hρθ : MemLp (fun p ↦ speciesPartialPressure (ρ i) θ p) 2 (spaceTimeMeasure A.T A.Ω) := by
      simpa only [speciesPartialPressure_def] using (hρ_bdd i).fun_mul hθ_mem
    have hm := (hρθ.integrable one_le_two).mul_of_top_right hdiv_mem
    exact hm.congr (Filter.Eventually.of_forall fun p ↦ mul_comm _ _)
  have hsum_eq :
      (∑ i : Fin A.n, ∫ p in (spaceTimeCylinder A.T A.Ω : Set (ℝ × Space3)),
        ⟪-∑ j : Fin A.n with j ≠ i, (A.D i j)⁻¹ • (ρ j p • J i p - ρ i p • J j p),
          Φ p⟫_ℝ) =
      ∑ i : Fin A.n, spatialGradDistPairing A.T A.Ω (speciesPartialPressure (ρ i) θ) Φ :=
    Finset.sum_congr rfl fun i _ ↦ (isMaxwellStefanLinearSystem_iff A ρ θ J).mp hlin i Φ
  have h_lhs0 :
      (∑ i : Fin A.n, ∫ p in (spaceTimeCylinder A.T A.Ω : Set (ℝ × Space3)),
        ⟪-∑ j : Fin A.n with j ≠ i, (A.D i j)⁻¹ • (ρ j p • J i p - ρ i p • J j p),
          Φ p⟫_ℝ) = 0 := by
    simp_rw [← spaceTimeMeasure_def]
    rw [← integral_finsetSum _ fun i _ ↦ h_lhs_int i]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    change (∑ i : Fin A.n,
        ⟪-∑ j : Fin A.n with j ≠ i, (A.D i j)⁻¹ • (ρ j p • J i p - ρ i p • J j p), Φ p⟫_ℝ) = 0
    have hfun : (∑ i : Fin A.n,
        ⟪-∑ j : Fin A.n with j ≠ i, (A.D i j)⁻¹ • (ρ j p • J i p - ρ i p • J j p), Φ p⟫_ℝ) =
        ⟪∑ i : Fin A.n,
          (-∑ j : Fin A.n with j ≠ i, (A.D i j)⁻¹ • (ρ j p • J i p - ρ i p • J j p)), Φ p⟫_ℝ :=
      (sum_inner Finset.univ _ (Φ p)).symm
    rw [hfun, maxwellStefan_skew_sum_zero A.D A.hD_symm (fun i ↦ ρ i p) (fun i ↦ J i p),
      inner_zero_left]
  rw [h_lhs0] at hsum_eq
  simp_rw [spatialGradDistPairing_def, ← spaceTimeMeasure_def] at hsum_eq
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ ↦ h_rhs_int i] at hsum_eq
  have hsum_neg : ∫ p, (∑ i : Fin A.n, speciesPartialPressure (ρ i) θ p *
        TestFunction.divergenceCLM
          (TestFunction.sliceRight (O := A.Ω) (V := spaceTimeCylinder A.T A.Ω)
            (fun q hq ↦ ((mem_spaceTimeCylinder A.T A.Ω q).mp hq).2) Φ p.1) p.2)
      ∂spaceTimeMeasure A.T A.Ω = 0 := by
    linarith [hsum_eq]
  have hcongr : ∫ p, (∑ i : Fin A.n, speciesPartialPressure (ρ i) θ p *
        TestFunction.divergenceCLM
          (TestFunction.sliceRight (O := A.Ω) (V := spaceTimeCylinder A.T A.Ω)
            (fun q hq ↦ ((mem_spaceTimeCylinder A.T A.Ω q).mp hq).2) Φ p.1) p.2)
      ∂spaceTimeMeasure A.T A.Ω =
      ∫ p, θ p * TestFunction.divergenceCLM
        (TestFunction.sliceRight (O := A.Ω) (V := spaceTimeCylinder A.T A.Ω)
          (fun q hq ↦ ((mem_spaceTimeCylinder A.T A.Ω q).mp hq).2) Φ p.1) p.2
      ∂spaceTimeMeasure A.T A.Ω := by
    refine integral_congr_ae ?_
    filter_upwards [hρ_sum] with p hp
    simp only [speciesPartialPressure_def]
    calc
      ∑ i : Fin A.n, ρ i p * θ p * TestFunction.divergenceCLM _ p.2
        = (∑ i : Fin A.n, ρ i p) * (θ p * TestFunction.divergenceCLM _ p.2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
      _ = θ p * TestFunction.divergenceCLM _ p.2 := by rw [hp, one_mul]
  rw [spatialGradDistPairing_def, ← spaceTimeMeasure_def, neg_eq_zero, ← hcongr]
  exact hsum_neg

/-! ### Collapse of Every `WeakSolution` and `ApproxSolution` -/

/-- For every `WeakSolution A`, the temperature `θ` has space-time weak gradient `0` on
`(0, T) × Ω`, so `θ(t, ·)` is spatially constant a.e. for a.e. `t ∈ (0, T)`. -/
theorem WeakSolution.hasSpaceTimeWeakGrad_zero {A : SystemAssumptions} (W : WeakSolution A) :
    PaperLib.PDE.HasSpaceTimeWeakGrad A.T A.Ω W.θ 0 :=
  hasSpaceTimeWeakGrad_self_zero A.hΩ_lip W.hθ_memLp
    (spatialGradDistPairing_temp_eq_zero A W.hρ_memLp W.hθ_memLp W.hJ_memLp
      W.hρ_nonneg W.hρ_sum W.h_lin)

/-- For every `WeakSolution A`, the conductive energy flux `J_e` vanishes almost everywhere on
`(0, T) × Ω`. -/
theorem WeakSolution.heatFlux_ae_zero {A : SystemAssumptions} (W : WeakSolution A) :
    W.Je =ᵐ[spaceTimeMeasure A.T A.Ω] 0 := by
  obtain ⟨gPow, hgPow, hJe_eq⟩ := (isDegenerateHeatFlux_iff A W.θ W.Je).mp W.h_heat
  have hθ_grad := W.hasSpaceTimeWeakGrad_zero
  have hgPow_mem : MemLp (fun p ↦ if 0 ≤ W.θ p then W.θ p ^ (A.α + 1) else 0) 2
      (spaceTimeMeasure A.T A.Ω) := by
    simpa [spaceTimeMeasure_def, spaceTimeCylinder_def, PaperLib.PDE.spaceTimeCylOpens_def]
      using hgPow.memLp_u
  have h0 : PaperLib.PDE.HasSpaceTimeWeakGrad A.T A.Ω
      (fun p ↦ if 0 ≤ W.θ p then W.θ p ^ (A.α + 1) else 0) 0 :=
    hasSpaceTimeWeakGrad_comp_zero A.hΩ_conn A.hΩ_lip hθ_grad
      (fun s ↦ if 0 ≤ s then s ^ (A.α + 1) else 0) _ hgPow_mem Filter.EventuallyEq.rfl
  have hg_ae : gPow =ᵐ[spaceTimeMeasure A.T A.Ω] 0 := by
    simpa [spaceTimeMeasure_def, spaceTimeCylinder_def, PaperLib.PDE.spaceTimeCylOpens_def]
      using hgPow.ae_eq h0
  filter_upwards [hJe_eq, hg_ae] with p hJp hgp
  simp [hJp, hgp]

/-- For every `WeakSolution A`, there exists a constant `c₀ : ℝ` such that the initial temperature
`A.θ₀` is weakly orthogonal to mean-zero `H^1(\Omega)` functions:
`\int_\Omega \theta^0(x) v(x) dx = c_0 \int_\Omega v(x) dx` for all `v \in H^1(\Omega)`. -/
theorem WeakSolution.initialTemp_orthogonal_h1 {A : SystemAssumptions} (W : WeakSolution A) :
    ∃ c₀ : ℝ, ∀ v : H1Space A.Ω,
      ∫ x in (A.Ω : Set Space3), A.θ₀ x * TauCeti.W1p.value v x =
        c₀ * ∫ x in (A.Ω : Set Space3), TauCeti.W1p.value v x := by
  have hθ_slice := ae_slice_const_of_hasSpaceTimeWeakGrad_zero A.hΩ_conn W.hasSpaceTimeWeakGrad_zero
  have hJe0 := W.heatFlux_ae_zero
  have hdual0 : ∀ ψ : TestFunctionL2H1 A.T A.Ω, dualTimePairing A.T A.Ω W.dtθ ψ = 0 := by
    intro ψ
    have he := (hasWeakEnergyEq_iff A W.dtθ W.Je).mp W.h_weakEnergy ψ
    rw [dualTimePairing_eq_lp, fluxGradPairing_eq_lp,
      fluxGradPairingLp_eq_zero_of_ae_zero 2 A.hΩ_lip hJe0 ψ, sub_zero] at he
    rw [dualTimePairing_eq_lp]
    exact he
  have hdual0_lp : ∀ ψ : TestFunctionLpW1p A.T A.Ω 2,
      dualTimePairingLp A.T A.Ω 2 W.dtθ ψ = 0 :=
    fun ψ ↦ (dualTimePairing_eq_lp A.T A.Ω W.dtθ ψ).symm.trans (hdual0 ψ)
  have htrace_lp : HasWeakTimeDerivWithInitialLp A.T A.Ω 2 2 W.θ W.dtθ A.θ₀ := by
    rw [← hasWeakTimeDerivWithInitial_eq_lp]
    exact W.hdtθ_trace
  have havg : ∀ v : H1Space A.Ω,
      (fun t ↦ ∫ x in (A.Ω : Set Space3), W.θ (t, x) * TauCeti.W1p.value v x) =ᵐ[timeMeasure A.T]
        (fun _ ↦ ∫ x in (A.Ω : Set Space3), A.θ₀ x * TauCeti.W1p.value v x) :=
    fun v ↦ time_avg_ae_eq_initial_of_dualTimePairingLp_zero A.hT_pos le_rfl A.hΩ_lip W.hθ_memLp
      htrace_lp hdual0_lp v
  exact exists_const_eq_initial_integral_of_slice_const_and_avg_w1p A.hT_pos A.hΩ_nonempty
    A.hΩ_lip hθ_slice havg

/-- For every Section 3 `ApproxSolution A σ ε`, the temperature `θ^{σ,ε}` and all three gradients
`∇(θ^{α/2})`, `∇ log θ`, and `∇θ` vanish a.e. on `(0, T) × Ω`. -/
theorem ApproxSolution.grads_ae_zero {A : SystemAssumptions} {σ ε : ℝ}
    (W : ApproxSolution A σ ε) :
    PaperLib.PDE.HasSpaceTimeWeakGrad A.T A.Ω W.θ 0 ∧
      W.gHalf =ᵐ[spaceTimeMeasure A.T A.Ω] 0 ∧
      W.gLog =ᵐ[spaceTimeMeasure A.T A.Ω] 0 ∧
      W.gGrad =ᵐ[spaceTimeMeasure A.T A.Ω] 0 := by
  have hθ_grad : PaperLib.PDE.HasSpaceTimeWeakGrad A.T A.Ω W.θ 0 :=
    hasSpaceTimeWeakGrad_self_zero A.hΩ_lip W.hθ_memLp
      (spatialGradDistPairing_temp_eq_zero A W.hρ_memLp W.hθ_memLp W.hJ_memLp
        W.hρ_nonneg W.hρ_sum W.h_lin)
  have hgGrad : W.gGrad =ᵐ[spaceTimeMeasure A.T A.Ω] 0 := by
    simpa [spaceTimeMeasure_def, spaceTimeCylinder_def, PaperLib.PDE.spaceTimeCylOpens_def]
      using W.hgGrad.ae_eq hθ_grad
  have hgHalf_mem : MemLp (fun p ↦ if 0 ≤ W.θ p then W.θ p ^ (A.α / 2) else 0) 2
      (spaceTimeMeasure A.T A.Ω) := by
    simpa [spaceTimeMeasure_def, spaceTimeCylinder_def, PaperLib.PDE.spaceTimeCylOpens_def]
      using W.hgHalf.memLp_u
  have hgHalf_0 : PaperLib.PDE.HasSpaceTimeWeakGrad A.T A.Ω
      (fun p ↦ if 0 ≤ W.θ p then W.θ p ^ (A.α / 2) else 0) 0 :=
    hasSpaceTimeWeakGrad_comp_zero A.hΩ_conn A.hΩ_lip hθ_grad
      (fun s ↦ if 0 ≤ s then s ^ (A.α / 2) else 0) _ hgHalf_mem Filter.EventuallyEq.rfl
  have hgHalf : W.gHalf =ᵐ[spaceTimeMeasure A.T A.Ω] 0 := by
    simpa [spaceTimeMeasure_def, spaceTimeCylinder_def, PaperLib.PDE.spaceTimeCylOpens_def]
      using W.hgHalf.ae_eq hgHalf_0
  have hgLog_mem : MemLp (fun p ↦ Real.log (W.θ p)) 2 (spaceTimeMeasure A.T A.Ω) := by
    simpa [spaceTimeMeasure_def, spaceTimeCylinder_def, PaperLib.PDE.spaceTimeCylOpens_def]
      using W.hgLog.memLp_u
  have hgLog_0 : PaperLib.PDE.HasSpaceTimeWeakGrad A.T A.Ω (fun p ↦ Real.log (W.θ p)) 0 :=
    hasSpaceTimeWeakGrad_comp_zero A.hΩ_conn A.hΩ_lip hθ_grad Real.log _ hgLog_mem
      Filter.EventuallyEq.rfl
  have hgLog : W.gLog =ᵐ[spaceTimeMeasure A.T A.Ω] 0 := by
    simpa [spaceTimeMeasure_def, spaceTimeCylinder_def, PaperLib.PDE.spaceTimeCylOpens_def]
      using W.hgLog.ae_eq hgLog_0
  exact ⟨hθ_grad, hgHalf, hgLog, hgGrad⟩

/-- For every Section 3 `ApproxSolution A σ ε`, the approximate heat flux `J_e^{σ,ε}` vanishes
almost everywhere on `(0, T) × Ω`. -/
theorem ApproxSolution.heatFlux_ae_zero {A : SystemAssumptions} {σ ε : ℝ}
    (W : ApproxSolution A σ ε) :
    W.Je =ᵐ[spaceTimeMeasure A.T A.Ω] 0 := by
  have hgGrad := W.grads_ae_zero.2.2.2
  filter_upwards [W.h_approxFlux, hgGrad] with p hJp hgp
  simp [hJp, hgp]

/-- For every Section 3 `ApproxSolution A σ ε`, there exists `c₀ : ℝ` such that the regularized
initial temperature `θ^σ(·, 0)` satisfies `\int_\Omega \theta^\sigma(x, 0) v(x) dx =
c_0 \int_\Omega v(x) dx` for all `v \in W^{1,16/5}(\Omega)`. -/
theorem ApproxSolution.initialTemp_orthogonal_w1p {A : SystemAssumptions} {σ ε : ℝ}
    (W : ApproxSolution A σ ε) :
    ∃ c₀ : ℝ, ∀ v : ApproxTestSpace A.Ω,
      ∫ x in (A.Ω : Set Space3), approxInitialTemp A.θ₀ σ x * TauCeti.W1p.value v x =
        c₀ * ∫ x in (A.Ω : Set Space3), TauCeti.W1p.value v x := by
  have hθ_slice := ae_slice_const_of_hasSpaceTimeWeakGrad_zero A.hΩ_conn W.grads_ae_zero.1
  have hJe0 := W.heatFlux_ae_zero
  have hdual0 : ∀ ψ : TestFunctionLpW1p A.T A.Ω approxTestExp,
      dualTimePairingLp A.T A.Ω approxTestExp W.dtθ ψ = 0 := by
    intro ψ
    have he := (hasWeakEnergyEqLp_iff A approxTestExp W.dtθ W.Je).mp W.h_weakEnergy ψ
    rw [fluxGradPairingLp_eq_zero_of_ae_zero approxTestExp A.hΩ_lip hJe0 ψ, sub_zero] at he
    exact he
  have havg : ∀ v : ApproxTestSpace A.Ω,
      (fun t ↦ ∫ x in (A.Ω : Set Space3), W.θ (t, x) * TauCeti.W1p.value v x) =ᵐ[timeMeasure A.T]
        (fun _ ↦ ∫ x in (A.Ω : Set Space3),
          approxInitialTemp A.θ₀ σ x * TauCeti.W1p.value v x) :=
    fun v ↦ time_avg_ae_eq_initial_of_dualTimePairingLp_zero A.hT_pos two_le_approxTestExp
      A.hΩ_lip W.hθ_memLp W.hdtθ_trace hdual0 v
  exact exists_const_eq_initial_integral_of_slice_const_and_avg_w1p A.hT_pos A.hΩ_nonempty
    A.hΩ_lip hθ_slice havg

end Papers.arxiv_2606_13235
