module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shihan Kanungo, "Sobolev Spaces and Their
   Applications to Partial Differential Equations", arXiv:2606.14994 (v1),
   https://arxiv.org/abs/2606.14994v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Distribution.Support
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2606_14994.Defs
public import TauCeti.Analysis.Distribution.Restriction
public import TauCeti.Analysis.Distribution.SmulLeft
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.BesselPotential.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Section 2: Distributions, Basic Examples, and $W^{m,2} \leftrightarrow H^m$ (`arXiv:2606.14994v1`)

This module formalizes Section 2 of Shihan Kanungo's *Sobolev Spaces and Their Applications to
Partial Differential Equations* (`arXiv:2606.14994v1`, lines 197–284).

## Main declarations

* `distribution_eq_on_iUnion`, `distribution_eq_on_iUnion_iff`: locality / gluing of distributions
  across arbitrary open covers (`main.tex:221-223`).
* `distribution_restrictCLM_eq_zero_iff_isVanishingOn`,
  `distribution_dsupport_compl_isGreatest_vanishing`: maximal open vanishing set and support
  characterization (`main.tex:225`).
* `adjointExtendCLM`, `adjointExtendCLM_ofFun`, `partialDerivDistrCLM_eq_adjointExtendCLM`,
  `smulLeftCLM_eq_adjointExtendCLM`, `smulLeftCLM_ofFun`: extension of linear operators to
  distributions via formal adjoints (`main.tex:227-240`).
* `unitIntervalOpen`, `signStepFun`, `deriv_abs_eq_signStepFun`, `exists_w12_abs`,
  `exists_w12_abs_wkp`: Example 1 showing $x \mapsto |x| \in W^{1,2}(-1, 1)$ (`main.tex:246-253`).
* `second_deriv_abs_eq_two_delta`, `smul_delta_not_regular`, `delta_not_regular`,
  `two_delta_not_regular`, `abs_not_mem_w22`: Example 2 showing $\partial^2 |x| = 2\delta_0$ is
  not regular and $|x| \notin W^{2,2}(-1, 1)$ (`main.tex:210, 255-259`).
* `exists_poly_weight_equiv`, `memSobolev_toTemperedDistribution_iff_memLp`,
  `memSobolev_natCast_iff_forall_multiIndex_memLp`, `real_lp_memSobolev_natCast_iff_exists_wkp`,
  `exists_wkp_value_eq_iff_forall_multiIndex_memLp`, `memSobolev_nonneg_iff_exists_lp`,
  `exists_fourier_sobolev_norm_sq_equiv`: polynomial weight equivalence, Fourier characterization,
  and agreement of $W^{m,2}(\mathbb{R}^n)$ with $H^m(\mathbb{R}^n)$ (`main.tex:272-283`).

## Source correspondence

* `main.tex` (`arXiv:2606.14994v1`), Section 2 (lines 197–284).

## Formalization Notes

See `README.md#formalization-notes` for Definition at `main.tex:281` (where $m < 0$ requires
ambient space $\mathcal{S}'(\mathbb{R}^n)$ rather than $L^2(\mathbb{R}^n)$; for $m \ge 0$,
`memSobolev_nonneg_iff_exists_lp` establishes exact agreement).
-/

public section

noncomputable section

open Complex Filter FourierTransform LineDeriv MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff Distributions ENNReal Interval LineDeriv NNReal Real SchwartzMap Topology

namespace Papers.arxiv_2606_14994

/-! ### Section 1: Locality, Gluing, and Support of Distributions -/

section LocalityAndSupport

variable {E F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [AddCommGroup F'] [Module ℝ F'] [TopologicalSpace F']
  [IsTopologicalAddGroup F'] [ContinuousSMul ℝ F']

/-- **Distribution locality / gluing proposition (`main.tex:221-223`)**: if two distributions
$F, G \in \mathcal{D}'(\Omega, F')$ agree on every open set $V_i \subseteq \Omega$, they agree on
$\bigcup_i V_i$. -/
theorem distribution_eq_on_iUnion [FiniteDimensional ℝ E] {ι : Type*}
    {Ω : Opens E} (V : ι → Opens E) (hV : ∀ i, V i ≤ Ω) {F G : 𝓓'(Ω, F')}
    (hFG : ∀ i, Distribution.restrictCLM (Ω' := V i) F =
      Distribution.restrictCLM (Ω' := V i) G) :
    Distribution.restrictCLM (Ω' := ⨆ i, V i) F =
      Distribution.restrictCLM (Ω' := ⨆ i, V i) G := by
  have hW : (⨆ i, V i) ≤ Ω := iSup_le hV
  have hdisj : ∀ i, Disjoint (V i : Set E) (Distribution.dsupport (F - G)) := by
    intro i
    have hVi : V i ≤ Ω := hV i
    rw [← Distribution.isVanishingOn_iff_disjoint_dsupport (F - G) (V i).isOpen]
    intro φ hφ
    let ψ : 𝓓(V i, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩
    have hψ : TestFunction.monoCLM ℝ ψ = φ := TestFunction.ext fun x ↦ by simp [ψ, hVi]
    have hEq := DFunLike.congr_fun (hFG i) ψ
    simp only [Distribution.restrictCLM_apply, hψ] at hEq
    exact sub_eq_zero.mpr hEq
  have hvan : Distribution.IsVanishingOn (F - G) ((⨆ i, V i : Opens E) : Set E) := by
    rw [Distribution.isVanishingOn_iff_disjoint_dsupport (F - G) (⨆ i, V i).isOpen,
      Opens.coe_iSup, Set.disjoint_iUnion_left]
    exact hdisj
  ext φ
  rw [Distribution.restrictCLM_apply, Distribution.restrictCLM_apply, ← sub_eq_zero]
  refine hvan (TestFunction.monoCLM ℝ φ) ?_
  have hcoe : ⇑(TestFunction.monoCLM ℝ φ : 𝓓(Ω, ℝ)) = ⇑φ := funext fun x ↦ by simp [hW]
  rw [hcoe]
  exact φ.tsupport_subset

/-- Two distributions agree on an open union $\bigcup_i V_i \subseteq \Omega$ iff they agree on
every $V_i$ (`main.tex:219-223`). -/
theorem distribution_eq_on_iUnion_iff [FiniteDimensional ℝ E] {ι : Type*}
    {Ω : Opens E} (V : ι → Opens E) (hV : ∀ i, V i ≤ Ω) {F G : 𝓓'(Ω, F')} :
    Distribution.restrictCLM (Ω' := ⨆ i, V i) F =
        Distribution.restrictCLM (Ω' := ⨆ i, V i) G ↔
      ∀ i, Distribution.restrictCLM (Ω' := V i) F =
        Distribution.restrictCLM (Ω' := V i) G := by
  refine ⟨fun h i ↦ ?_, distribution_eq_on_iUnion V hV⟩
  have hW : (⨆ j, V j) ≤ Ω := iSup_le hV
  rw [← Distribution.restrictCLM_restrictCLM (le_iSup V i) hW F,
    ← Distribution.restrictCLM_restrictCLM (le_iSup V i) hW G, h]

/-- A distribution restricts to zero on $V \subseteq \Omega$ iff it vanishes on $V$. -/
theorem distribution_restrictCLM_eq_zero_iff_isVanishingOn {Ω V : Opens E} (hV : V ≤ Ω)
    (F : 𝓓'(Ω, F')) :
    Distribution.restrictCLM (Ω' := V) F = 0 ↔ Distribution.IsVanishingOn F (V : Set E) := by
  constructor
  · intro h φ hφ
    let ψ : 𝓓(V, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩
    have hψ : TestFunction.monoCLM ℝ ψ = φ := TestFunction.ext fun x ↦ by simp [ψ, hV]
    simpa [Distribution.restrictCLM_apply, hψ] using DFunLike.congr_fun h ψ
  · intro h
    ext φ
    rw [Distribution.restrictCLM_apply, zero_apply]
    refine h (TestFunction.monoCLM ℝ φ) ?_
    have hcoe : ⇑(TestFunction.monoCLM ℝ φ : 𝓓(Ω, ℝ)) = ⇑φ := funext fun x ↦ by simp [hV]
    rw [hcoe]
    exact φ.tsupport_subset

omit [IsTopologicalAddGroup F'] [ContinuousSMul ℝ F'] in
/-- **Support characterization (`main.tex:225`)**: `(Distribution.dsupport F)ᶜ` is the largest open
set on which `F` vanishes. -/
theorem distribution_dsupport_compl_isGreatest_vanishing [FiniteDimensional ℝ E] {Ω : Opens E}
    (F : 𝓓'(Ω, F')) :
    IsOpen (Distribution.dsupport F)ᶜ ∧
      Distribution.IsVanishingOn F (Distribution.dsupport F)ᶜ ∧
      ∀ W : Set E, IsOpen W →
        (Distribution.IsVanishingOn F W ↔ W ⊆ (Distribution.dsupport F)ᶜ) := by
  refine ⟨(Distribution.isClosed_dsupport (f := F)).isOpen_compl,
    Distribution.isVanishingOn_compl_dsupport F, fun W hW ↦ ?_⟩
  rw [Distribution.isVanishingOn_iff_disjoint_dsupport F hW, Set.subset_compl_iff_disjoint_right]

end LocalityAndSupport

/-! ### Section 2: Adjoint Extension of Linear Operators to Distributions -/

section AdjointExtension

variable {E F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [AddCommGroup F'] [Module ℝ F'] [TopologicalSpace F']
  [IsTopologicalAddGroup F'] [ContinuousSMul ℝ F']

/-- Extension of a linear operator to distributions via a continuous formal adjoint
$T' : \mathcal{D}(\Omega, \mathbb{R}) \to \mathcal{D}(\Omega, \mathbb{R})$ (`main.tex:229-232`):
$\langle T F, \phi \rangle = \langle F, T' \phi \rangle$. -/
def adjointExtendCLM {Ω : Opens E} (T' : 𝓓(Ω, ℝ) →L[ℝ] 𝓓(Ω, ℝ)) :
    𝓓'(Ω, F') →L[ℝ] 𝓓'(Ω, F') :=
  T'.precompCompactConvergenceCLM F'

/-- Definitional unfolding of `adjointExtendCLM`. -/
theorem adjointExtendCLM_def {Ω : Opens E} (T' : 𝓓(Ω, ℝ) →L[ℝ] 𝓓(Ω, ℝ)) :
    adjointExtendCLM (F' := F') T' = T'.precompCompactConvergenceCLM F' := by rfl

/-- Evaluation of `adjointExtendCLM`: $\langle T F, \phi \rangle = \langle F, T' \phi \rangle$. -/
@[simp]
theorem adjointExtendCLM_apply {Ω : Opens E} (T' : 𝓓(Ω, ℝ) →L[ℝ] 𝓓(Ω, ℝ))
    (F : 𝓓'(Ω, F')) (φ : 𝓓(Ω, ℝ)) : adjointExtendCLM T' F φ = F (T' φ) := by rfl

/-- On regular distributions, `adjointExtendCLM T'` agrees with any operator $f \mapsto Tf$
satisfying $\int \phi \cdot Tf = \int (T'\phi) \cdot f$ (`main.tex:230-231`). -/
theorem adjointExtendCLM_ofFun [MeasurableSpace E] [OpensMeasurableSpace E]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Ω : Opens E} {μ : Measure E} (T' : 𝓓(Ω, ℝ) →L[ℝ] 𝓓(Ω, ℝ))
    {f Tf : E → G} (hf : LocallyIntegrableOn f Ω μ) (hTf : LocallyIntegrableOn Tf Ω μ)
    (hadj : ∀ φ : 𝓓(Ω, ℝ), ∫ x, φ x • Tf x ∂μ = ∫ x, (T' φ) x • f x ∂μ) :
    adjointExtendCLM T' (Distribution.ofFun Ω f μ ⊤) = Distribution.ofFun Ω Tf μ ⊤ := by
  ext φ
  rw [adjointExtendCLM_apply, Distribution.ofFun_apply hf, Distribution.ofFun_apply hTf, hadj φ]

/-- Distributional differentiation $\partial^\alpha$ is the adjoint extension of
$(-1)^{|\alpha|} \partial^\alpha$ on test functions (`main.tex:235-236`). -/
theorem partialDerivDistrCLM_eq_adjointExtendCLM {n : ℕ}
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (α : MultiIndex n) :
    partialDerivDistrCLM (F := G) Ω α =
      adjointExtendCLM ((-1 : ℝ) ^ multiIndexAbs α • partialDerivTestCLM Ω α) := by
  ext F φ
  rw [partialDerivDistrCLM_apply, adjointExtendCLM_apply, smul_apply, map_smul]

/-- Smooth multiplication of distributions is the adjoint extension of multiplication on test
functions (`main.tex:239-240`). -/
theorem smulLeftCLM_eq_adjointExtendCLM {Ω : Opens E} {g : E → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    (Distribution.smulLeftCLM (Ω := Ω) (F := F') hg) =
      adjointExtendCLM (TestFunction.smulLeftCLM hg) := by
  ext F φ
  rw [Distribution.smulLeftCLM_apply, adjointExtendCLM_apply]

/-- Smooth multiplication on a regular distribution agrees with pointwise multiplication
(`main.tex:239-240`). -/
theorem smulLeftCLM_ofFun [FiniteDimensional ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Ω : Opens E} {μ : Measure E} {g : E → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    {f : E → G} (hf : LocallyIntegrableOn f Ω μ) :
    Distribution.smulLeftCLM hg (Distribution.ofFun Ω f μ ⊤) =
      Distribution.ofFun Ω (fun x ↦ g x • f x) μ ⊤ := by
  have hgf : LocallyIntegrableOn (fun x ↦ g x • f x) Ω μ :=
    hf.continuousOn_smul Ω.isOpen.isLocallyClosed hg.continuous.continuousOn
  rw [smulLeftCLM_eq_adjointExtendCLM]
  refine adjointExtendCLM_ofFun (TestFunction.smulLeftCLM hg) hf hgf fun φ ↦
    integral_congr_ae (.of_forall fun x ↦ by
      simp [TestFunction.smulLeftCLM_apply, smul_smul, mul_comm])

end AdjointExtension

/-! ### Section 3: Example 1 — $f(x) = |x| \in W^{1,2}(-1, 1)$ -/

section ExampleOne

/-- The open interval $(-1, 1) \subseteq \mathbb{R}$ (`main.tex:247`). -/
def unitIntervalOpen : Opens ℝ := ⟨Set.Ioo (-1 : ℝ) 1, isOpen_Ioo⟩

/-- Underlying set of `unitIntervalOpen`. -/
@[simp]
theorem unitIntervalOpen_coe : (unitIntervalOpen : Set ℝ) = Set.Ioo (-1 : ℝ) 1 := by rfl

/-- The step function equal to $1$ on $(0, \infty)$ and $-1$ on $(-\infty, 0]$ (`main.tex:248-251`).
-/
def signStepFun (x : ℝ) : ℝ := if 0 < x then 1 else -1

/-- Definitional unfolding of `signStepFun`. -/
theorem signStepFun_def (x : ℝ) : signStepFun x = if 0 < x then 1 else -1 := by rfl

private theorem memLp_signStepFun :
    MemLp signStepFun 2 (volume.restrict (unitIntervalOpen : Set ℝ)) := by
  rw [unitIntervalOpen_coe]
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
    Real.isFiniteMeasure_restrict_Ioo (-1) 1
  have hm : Measurable signStepFun :=
    Measurable.ite (measurableSet_Ioi (a := (0 : ℝ))) measurable_const measurable_const
  refine MemLp.of_bound hm.aestronglyMeasurable 1 (.of_forall fun x ↦ ?_)
  rw [signStepFun_def]; split_ifs <;> norm_num

private theorem locallyIntegrableOn_signStepFun :
    LocallyIntegrableOn signStepFun (Set.Ioo (-1 : ℝ) 1) volume := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
    Real.isFiniteMeasure_restrict_Ioo (-1) 1
  have hlp : MemLp signStepFun 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := by
    simpa only [unitIntervalOpen_coe] using memLp_signStepFun
  exact IntegrableOn.locallyIntegrableOn (hlp.integrable (by norm_num))

private theorem memLp_abs_unitInterval :
    MemLp (fun x : ℝ ↦ |x|) 2 (volume.restrict (unitIntervalOpen : Set ℝ)) := by
  rw [unitIntervalOpen_coe]
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
    Real.isFiniteMeasure_restrict_Ioo (-1) 1
  refine MemLp.of_bound continuous_abs.aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [Real.norm_eq_abs, abs_abs, abs_le]
  exact ⟨hx.1.le, hx.2.le⟩

private theorem lineDeriv_ofFun_eq_of_hasWeakLineDerivOn {E F' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {μ : Measure E} {Ω : Opens E} {f f' : E → F'} {v : E}
    (h : TauCeti.HasWeakLineDerivOn μ Ω f f' v) :
    ∂_{v} (Distribution.ofFun Ω f μ ⊤) = Distribution.ofFun Ω f' μ ⊤ := by
  ext φ
  rw [Distribution.lineDerivOp_eq_lineDerivCLM, Distribution.lineDerivCLM_apply,
    Distribution.ofFun_apply h.locallyIntegrableOn,
    Distribution.ofFun_apply h.locallyIntegrableOn_deriv]
  have hcoe : ∀ x, (TestFunction.lineDerivCLM ℝ v φ : 𝓓(Ω, ℝ)) x =
      lineDeriv ℝ (φ : E → ℝ) x v := fun x ↦ by rw [TestFunction.coe_lineDerivCLM]
  simp_rw [hcoe]
  rw [h.integral_lineDeriv_smul_eq_neg_integral_smul φ, neg_neg]

/-- The absolute value function is the integral of `signStepFun` from $0$. -/
theorem abs_eq_intervalIntegral_signStepFun (x : ℝ) :
    |x| = ∫ s in (0 : ℝ)..x, signStepFun s := by
  rcases le_or_gt 0 x with hx | hx
  · rw [intervalIntegral.integral_of_le hx,
      setIntegral_congr_fun measurableSet_Ioc
        (fun s hs ↦ by simp [signStepFun_def, hs.1] : Set.EqOn signStepFun (fun _ ↦ 1) (Ioc 0 x)),
      setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le hx, sub_zero,
      abs_of_nonneg hx]
  · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hx.le,
      setIntegral_congr_fun measurableSet_Ioc
        (fun s hs ↦ by simp [signStepFun_def, not_lt.mpr hs.2] :
          Set.EqOn signStepFun (fun _ ↦ -1) (Ioc x 0)),
      setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hx.le, zero_sub, abs_of_neg hx]
    ring

/-- The function $x \mapsto |x|$ has weak derivative `signStepFun` on $(-1, 1)$. -/
theorem hasWeakLineDerivOn_abs :
    TauCeti.HasWeakLineDerivOn volume unitIntervalOpen (fun x : ℝ ↦ |x|) signStepFun 1 := by
  have h := TauCeti.hasWeakLineDerivOn_intervalIntegral locallyIntegrableOn_signStepFun
    (t₀ := (0 : ℝ)) ⟨by norm_num, by norm_num⟩
  rwa [show (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, signStepFun s) = fun x : ℝ ↦ |x| from
    funext fun t ↦ (abs_eq_intervalIntegral_signStepFun t).symm] at h

/-- **Example 1 (`main.tex:247-252`)**: the distributional derivative of $|x|$ on $(-1, 1)$ is
the regular distribution given by `signStepFun`. -/
theorem deriv_abs_eq_signStepFun :
    ∂_{(1 : ℝ)} (Distribution.ofFun unitIntervalOpen (fun x : ℝ ↦ |x|) volume ⊤) =
      Distribution.ofFun unitIntervalOpen signStepFun volume ⊤ :=
  lineDeriv_ofFun_eq_of_hasWeakLineDerivOn hasWeakLineDerivOn_abs

/-- **Example 1 (`main.tex:246-253`)**: $x \mapsto |x|$ belongs to $W^{1,2}(-1, 1)$ with weak
gradient `signStepFun`. -/
theorem exists_w12_abs :
    ∃ u : TauCeti.W1p volume unitIntervalOpen 2,
      (TauCeti.W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] (fun x ↦ |x|) ∧
      (TauCeti.W1p.gradient u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] signStepFun := by
  have hfderiv : TauCeti.HasWeakFDerivOn volume unitIntervalOpen (fun x : ℝ ↦ |x|)
      (fun x ↦ innerSL ℝ (signStepFun x)) := by
    rw [TauCeti.hasWeakFDerivOn_iff]
    intro v
    have hv := hasWeakLineDerivOn_abs.smul_direction v
    simp only [smul_eq_mul, mul_one] at hv
    exact hv.congr_ae_deriv (.of_forall fun x ↦ by simp [innerSL_apply_apply, RCLike.inner_apply])
  refine ⟨TauCeti.W1p.mk (memLp_abs_unitInterval.toLp _) (memLp_signStepFun.toLp _)
    ((hfderiv.congr_ae memLp_abs_unitInterval.coeFn_toLp.symm).congr_ae_deriv ?_), ?_, ?_⟩
  · filter_upwards [memLp_signStepFun.coeFn_toLp] with x hx; rw [hx]
  · rw [TauCeti.W1p.value_mk, ← unitIntervalOpen_coe]; exact memLp_abs_unitInterval.coeFn_toLp
  · rw [TauCeti.W1p.gradient_mk, ← unitIntervalOpen_coe]; exact memLp_signStepFun.coeFn_toLp

/-- **Example 1 (`main.tex:246-253`, `Wkp` form)**: $x \mapsto |x| \in W^{1,2}(-1, 1)$. -/
theorem exists_w12_abs_wkp :
    ∃ u : TauCeti.Wkp volume unitIntervalOpen 2 1,
      (TauCeti.Wkp.value 1 u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] (fun x ↦ |x|) ∧
      (TauCeti.Wkp.iteratedGradient 0 u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)]
        signStepFun := by
  obtain ⟨u, hv, hg⟩ := exists_w12_abs
  let u' : TauCeti.Wkp volume unitIntervalOpen 2 1 := u
  exact ⟨u', by rw [TauCeti.Wkp.value_one u']; exact hv,
    by rw [TauCeti.Wkp.iteratedGradient_zero u']; exact hg⟩

end ExampleOne

/-! ### Section 4: Example 2 — $\partial^2 |x| = 2\delta_0$ and $|x| \notin W^{2,2}(-1, 1)$ -/

section ExampleTwo

/-- **Example 2 (`main.tex:255-258`)**: the second distributional derivative of $|x|$ on $(-1, 1)$
is $2 \delta_0$. -/
theorem second_deriv_abs_eq_two_delta :
    ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (Distribution.ofFun unitIntervalOpen (fun x : ℝ ↦ |x|) volume ⊤)) =
      (2 : ℝ) • (Distribution.delta (0 : ℝ) : 𝓓'(unitIntervalOpen, ℝ)) := by
  rw [deriv_abs_eq_signStepFun]
  ext φ
  rw [Distribution.lineDerivOp_eq_lineDerivCLM, Distribution.lineDerivCLM_apply,
    Distribution.ofFun_apply locallyIntegrableOn_signStepFun, smul_apply,
    Distribution.delta_apply, smul_eq_mul]
  have hderiv : ∀ x, (TestFunction.lineDerivCLM ℝ (1 : ℝ) φ : 𝓓(unitIntervalOpen, ℝ)) x =
      deriv (φ : ℝ → ℝ) x := fun x ↦ TestFunction.lineDerivOp_one_apply_eq_deriv φ x
  simp_rw [hderiv, smul_eq_mul]
  have hφ1 : ContDiff ℝ 1 (φ : ℝ → ℝ) := φ.contDiff.of_le (by simp)
  have hφ_diff : ∀ x, DifferentiableAt ℝ (φ : ℝ → ℝ) x := fun x ↦ hφ1.differentiable one_ne_zero x
  have hφ'_cont : Continuous (deriv (φ : ℝ → ℝ)) := hφ1.continuous_deriv le_rfl
  have hsupp : Function.support (fun x ↦ deriv (φ : ℝ → ℝ) x * signStepFun x) ⊆
      Set.Ioc (-1 : ℝ) 1 := fun x hx ↦ Set.Ioo_subset_Ioc_self <| φ.tsupport_subset <|
    support_deriv_subset (Function.mem_support.mpr (left_ne_zero_of_mul hx))
  have hneg_int : IntervalIntegrable (fun x ↦ deriv (φ : ℝ → ℝ) x * signStepFun x) volume (-1) 0 :=
    (hφ'_cont.neg.intervalIntegrable (-1) 0).congr fun x hx ↦ by
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hx
      simp [signStepFun_def, not_lt.mpr hx.2]
  have hpos_int : IntervalIntegrable (fun x ↦ deriv (φ : ℝ → ℝ) x * signStepFun x) volume 0 1 :=
    (hφ'_cont.intervalIntegrable 0 1).congr fun x hx ↦ by
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
      simp [signStepFun_def, hx.1]
  have hI1 : ∫ x in (-1 : ℝ)..0, deriv (φ : ℝ → ℝ) x * signStepFun x = -(φ 0 - φ (-1)) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0),
      setIntegral_congr_fun measurableSet_Ioc (fun x hx ↦ by
        simp [signStepFun_def, not_lt.mpr hx.2] :
        Set.EqOn (fun x ↦ deriv (φ : ℝ → ℝ) x * signStepFun x)
          (fun x ↦ -deriv (φ : ℝ → ℝ) x) (Ioc (-1) 0)),
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0),
      intervalIntegral.integral_neg,
      intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ hφ_diff x)
        (hφ'_cont.intervalIntegrable (-1) 0)]
  have hI2 : ∫ x in (0 : ℝ)..1, deriv (φ : ℝ → ℝ) x * signStepFun x = φ 1 - φ 0 := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      setIntegral_congr_fun measurableSet_Ioc (fun x hx ↦ by simp [signStepFun_def, hx.1] :
        Set.EqOn (fun x ↦ deriv (φ : ℝ → ℝ) x * signStepFun x) (deriv (φ : ℝ → ℝ)) (Ioc 0 1)),
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ hφ_diff x)
        (hφ'_cont.intervalIntegrable 0 1)]
  have hneg1 : φ (-1) = 0 := φ.zero_on_compl (by simp)
  have h1 : φ 1 = 0 := φ.zero_on_compl (by simp)
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hsupp,
    ← intervalIntegral.integral_add_adjacent_intervals hneg_int hpos_int, hI1, hI2, hneg1, h1]
  ring

private def shrunkZeroBump (k : ℕ) : ContDiffBump (0 : ℝ) where
  rIn := (2 * ((k : ℝ) + 2))⁻¹
  rOut := ((k : ℝ) + 2)⁻¹
  rIn_pos := by positivity
  rIn_lt_rOut := by rw [inv_lt_inv₀ (by positivity) (by positivity)]; linarith

private theorem shrunkZeroBump_tsupport_subset_half (k : ℕ) :
    tsupport (shrunkZeroBump k : ℝ → ℝ) ⊆ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := by
  rw [(shrunkZeroBump k).tsupport_eq]
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hx
  have hle : ((k : ℝ) + 2)⁻¹ ≤ 1 / 2 := by
    rw [one_div, inv_le_inv₀ (by positivity) (by norm_num)]; linarith [Nat.cast_nonneg (α := ℝ) k]
  exact abs_le.mp (hx.trans hle)

private def shrunkZeroBumpTest (k : ℕ) : 𝓓(unitIntervalOpen, ℝ) where
  toFun := shrunkZeroBump k
  contDiff' := (shrunkZeroBump k).contDiff
  hasCompactSupport' := (shrunkZeroBump k).hasCompactSupport
  tsupport_subset' := (shrunkZeroBump_tsupport_subset_half k).trans fun x hx ↦
    ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- Any nonzero scalar multiple of the Dirac delta distribution on $(-1, 1)$ is not regular. -/
theorem smul_delta_not_regular {c : ℝ} (hc : c ≠ 0) :
    ¬ ∃ g : ℝ → ℝ, LocallyIntegrableOn g (Set.Ioo (-1 : ℝ) 1) volume ∧
      c • (Distribution.delta (0 : ℝ) : 𝓓'(unitIntervalOpen, ℝ)) =
        Distribution.ofFun unitIntervalOpen g volume ⊤ := by
  rintro ⟨g, hg, hEq⟩
  let bound : ℝ → ℝ := (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)).indicator fun x ↦ ‖g x‖
  have hbound_int : Integrable bound volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (hg.integrableOn_compact_subset (fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
        isCompact_Icc).norm
  have hmeas : ∀ k : ℕ, AEStronglyMeasurable (fun x ↦ shrunkZeroBump k x * g x) volume :=
    fun k ↦ ((shrunkZeroBumpTest k).integrable_smul hg).aestronglyMeasurable
  have hdom : ∀ k : ℕ, ∀ᵐ x ∂volume, ‖shrunkZeroBump k x * g x‖ ≤ bound x := fun k ↦
    .of_forall fun x ↦ by
      by_cases hx : x ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)
      · simp only [bound, Set.indicator_of_mem hx, norm_mul, Real.norm_eq_abs,
          abs_of_nonneg (shrunkZeroBump k).nonneg]
        exact mul_le_of_le_one_left (abs_nonneg (g x)) (shrunkZeroBump k).le_one
      · have hx0 : shrunkZeroBump k x = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦ hx (shrunkZeroBump_tsupport_subset_half k hm)
        rw [hx0, zero_mul, norm_zero]
        exact Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) x
  have hlim : ∀ᵐ x ∂volume, Tendsto (fun k : ℕ ↦ shrunkZeroBump k x * g x) atTop (𝓝 0) := by
    filter_upwards [(by rw [ae_iff]; simp : ∀ᵐ x ∂volume, x ≠ (0 : ℝ))] with x hx
    obtain ⟨N, hN⟩ := exists_nat_gt (|x|⁻¹)
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk ↦ ?_
    have hgt : ((k : ℝ) + 2)⁻¹ < |x| := by
      rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
      have h1 : 1 < (k : ℝ) * |x| :=
        (inv_lt_iff_one_lt_mul₀ (abs_pos.mpr hx)).mp (hN.trans_le (Nat.cast_le.mpr hk))
      nlinarith
    have hnot : x ∉ tsupport (shrunkZeroBump k : ℝ → ℝ) := by
      rw [(shrunkZeroBump k).tsupport_eq, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      exact not_le.mpr hgt
    simp [image_eq_zero_of_notMem_tsupport hnot]
  have htend_zero : Tendsto (fun k : ℕ ↦ ∫ x, shrunkZeroBump k x * g x) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence bound hmeas hbound_int hdom hlim
    rwa [MeasureTheory.integral_zero] at h
  have hconst : ∀ k : ℕ, ∫ x, shrunkZeroBump k x * g x = c := fun k ↦ by
    have hval := DFunLike.congr_fun hEq (shrunkZeroBumpTest k)
    have h0 : (shrunkZeroBumpTest k) 0 = 1 :=
      (shrunkZeroBump k).one_of_mem_closedBall
        (Metric.mem_closedBall_self (shrunkZeroBump k).rIn_pos.le)
    rw [smul_apply, Distribution.delta_apply, smul_eq_mul, Distribution.ofFun_apply hg,
      h0, mul_one] at hval
    simpa [shrunkZeroBumpTest, smul_eq_mul] using hval.symm
  exact hc (tendsto_nhds_unique (by simp_rw [hconst]; exact tendsto_const_nhds) htend_zero)

/-- The Dirac delta distribution on $(-1, 1)$ is not regular (`main.tex:210`). -/
theorem delta_not_regular :
    ¬ ∃ g : ℝ → ℝ, LocallyIntegrableOn g (Set.Ioo (-1 : ℝ) 1) volume ∧
      (Distribution.delta (0 : ℝ) : 𝓓'(unitIntervalOpen, ℝ)) =
        Distribution.ofFun unitIntervalOpen g volume ⊤ := by
  simpa only [one_smul] using smul_delta_not_regular (c := (1 : ℝ)) one_ne_zero

/-- **Example 2 (`main.tex:258`)**: $2\delta_0$ is not a regular distribution on $(-1, 1)$. -/
theorem two_delta_not_regular :
    ¬ ∃ g : ℝ → ℝ, LocallyIntegrableOn g (Set.Ioo (-1 : ℝ) 1) volume ∧
      (2 : ℝ) • (Distribution.delta (0 : ℝ) : 𝓓'(unitIntervalOpen, ℝ)) =
        Distribution.ofFun unitIntervalOpen g volume ⊤ :=
  smul_delta_not_regular two_ne_zero

/-- **Example 2 (`main.tex:255-259`)**: $|x| \notin W^{2,2}(-1, 1)$. -/
theorem abs_not_mem_w22 :
    ¬ ∃ u : TauCeti.Wkp volume unitIntervalOpen 2 2,
      (TauCeti.Wkp.value 2 u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] (fun x ↦ |x|) := by
  rintro ⟨u, hu⟩
  let w : TauCeti.W1p volume unitIntervalOpen 2 := TauCeti.Wkp.lowerOrder 1 u
  have hw_val : (TauCeti.W1p.value w : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)]
      (fun x ↦ |x|) := by simpa only [w, TauCeti.Wkp.value_lowerOrder_one] using hu
  have hw_deriv : TauCeti.HasWeakLineDerivOn volume unitIntervalOpen
      (TauCeti.W1p.value w) (TauCeti.W1p.gradient w) 1 := by
    simpa [innerSL_apply_apply] using (TauCeti.W1p.hasWeakFDerivOn w).hasWeakLineDerivOn (1 : ℝ)
  have hgrad_ae : (TauCeti.W1p.gradient w : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)]
      signStepFun := (hw_deriv.congr_ae hw_val).ae_eq hasWeakLineDerivOn_abs
  let g : ℝ → ℝ := fun x ↦ TauCeti.Wkp.iteratedGradient 1 u x 1
  have hsign_g : TauCeti.HasWeakLineDerivOn volume unitIntervalOpen signStepFun g 1 :=
    (TauCeti.Wkp.hasWeakLineDerivOn_gradient_lowerOrder u).congr_ae hgrad_ae
  refine two_delta_not_regular ⟨g, hsign_g.locallyIntegrableOn_deriv, ?_⟩
  rw [← second_deriv_abs_eq_two_delta, deriv_abs_eq_signStepFun]
  exact lineDeriv_ofFun_eq_of_hasWeakLineDerivOn hsign_g

end ExampleTwo

/-! ### Section 5: Polynomial Weight Equivalence and $W^{m,2} \leftrightarrow H^m$ -/

section FourierSobolevEquivalence

private theorem one_add_norm_sq_pow_le_mul_sum_multiIndexPow (n m : ℕ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    (1 + ‖ξ‖ ^ 2) ^ m ≤
      ((n + 1 : ℝ) ^ m) * ∑ α ∈ multiIndexFinset n m, (multiIndexPow ξ α) ^ 2 := by
  induction m with
  | zero =>
    simp only [pow_zero, one_mul]
    simpa using Finset.single_le_sum (f := fun α ↦ (multiIndexPow ξ α) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (by simp : (0 : MultiIndex n) ∈ multiIndexFinset n 0)
  | succ k ih =>
    have hstep :
        (1 + ‖ξ‖ ^ 2) * ∑ α ∈ multiIndexFinset n k, (multiIndexPow ξ α) ^ 2 ≤
          (n + 1 : ℝ) * ∑ β ∈ multiIndexFinset n (k + 1), (multiIndexPow ξ β) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq ξ, add_mul, one_mul, Finset.sum_mul]
      have hbase : ∑ α ∈ multiIndexFinset n k, (multiIndexPow ξ α) ^ 2 ≤
          ∑ β ∈ multiIndexFinset n (k + 1), (multiIndexPow ξ β) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun α hα ↦ by
          rw [mem_multiIndexFinset] at hα ⊢; omega) (fun _ _ _ ↦ sq_nonneg _)
      have hcoord : ∀ i : Fin n,
          (ξ i) ^ 2 * ∑ α ∈ multiIndexFinset n k, (multiIndexPow ξ α) ^ 2 ≤
            ∑ β ∈ multiIndexFinset n (k + 1), (multiIndexPow ξ β) ^ 2 := fun i ↦ by
        rw [Finset.mul_sum]
        have hrew : ∑ α ∈ multiIndexFinset n k, (ξ i) ^ 2 * (multiIndexPow ξ α) ^ 2 =
            ∑ β ∈ (multiIndexFinset n k).image (fun α ↦ α + Pi.single i 1),
              (multiIndexPow ξ β) ^ 2 := by
          rw [Finset.sum_image (fun _ _ _ _ h ↦ add_right_cancel h)]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [multiIndexPow_add, multiIndexPow_single, pow_one, mul_pow, mul_comm]
        rw [hrew]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun β hβ ↦ ?_) (fun _ _ _ ↦ sq_nonneg _)
        obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hβ
        rw [mem_multiIndexFinset] at hα ⊢
        rw [multiIndexAbs_add, multiIndexAbs_single]; omega
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcoord i
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      linarith
    calc (1 + ‖ξ‖ ^ 2) ^ (k + 1)
        = (1 + ‖ξ‖ ^ 2) * (1 + ‖ξ‖ ^ 2) ^ k := by ring
      _ ≤ ((n + 1 : ℝ) ^ k) * ((1 + ‖ξ‖ ^ 2) *
            ∑ α ∈ multiIndexFinset n k, (multiIndexPow ξ α) ^ 2) := by
          have := mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ 1 + ‖ξ‖ ^ 2); linarith
      _ ≤ ((n + 1 : ℝ) ^ k) * ((n + 1 : ℝ) *
            ∑ β ∈ multiIndexFinset n (k + 1), (multiIndexPow ξ β) ^ 2) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = ((n + 1 : ℝ) ^ (k + 1)) *
            ∑ β ∈ multiIndexFinset n (k + 1), (multiIndexPow ξ β) ^ 2 := by ring

/-- **Polynomial weight equivalence (`main.tex:272-274`)**: there exist positive constants
$C_1, C_2$ depending only on $n$ and $m$ such that
$C_1 (1 + |\xi|^2)^m \le \sum_{|\alpha| \le m} (\xi^\alpha)^2 \le C_2 (1 + |\xi|^2)^m$. -/
theorem exists_poly_weight_equiv (n m : ℕ) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ ξ : EuclideanSpace ℝ (Fin n),
      C₁ * (1 + ‖ξ‖ ^ 2) ^ m ≤ ∑ α ∈ multiIndexFinset n m, (multiIndexPow ξ α) ^ 2 ∧
      ∑ α ∈ multiIndexFinset n m, (multiIndexPow ξ α) ^ 2 ≤ C₂ * (1 + ‖ξ‖ ^ 2) ^ m := by
  have hcard_pos : 0 < ((multiIndexFinset n m).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨(0 : MultiIndex n), by simp⟩
  refine ⟨((n + 1 : ℝ) ^ m)⁻¹, ((multiIndexFinset n m).card : ℝ), by positivity, hcard_pos,
    fun ξ ↦ ⟨(inv_mul_le_iff₀ (by positivity)).mpr
      (one_add_norm_sq_pow_le_mul_sum_multiIndexPow n m ξ), ?_⟩⟩
  calc ∑ α ∈ multiIndexFinset n m, (multiIndexPow ξ α) ^ 2
      ≤ ∑ _α ∈ multiIndexFinset n m, (1 + ‖ξ‖ ^ 2) ^ m := Finset.sum_le_sum fun α hα ↦ by
        calc (multiIndexPow ξ α) ^ 2 = |multiIndexPow ξ α| ^ 2 := (sq_abs _).symm
          _ ≤ (‖ξ‖ ^ multiIndexAbs α) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) (abs_multiIndexPow_le_norm_pow ξ α) 2
          _ = (‖ξ‖ ^ 2) ^ multiIndexAbs α := by ring
          _ ≤ (1 + ‖ξ‖ ^ 2) ^ multiIndexAbs α := pow_le_pow_left₀ (sq_nonneg _) (by linarith) _
          _ ≤ (1 + ‖ξ‖ ^ 2) ^ m :=
              pow_le_pow_right₀ (by linarith [sq_nonneg ‖ξ‖]) (mem_multiIndexFinset.mp hα)
    _ = ((multiIndexFinset n m).card : ℝ) * (1 + ‖ξ‖ ^ 2) ^ m := by simp [nsmul_eq_mul]

private theorem one_add_norm_sq_rpow_half_sq {n : ℕ} (m : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) :
    ((1 + ‖ξ‖ ^ 2) ^ ((m : ℝ) / 2)) ^ 2 = (1 + ‖ξ‖ ^ 2) ^ m := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
  push_cast
  rw [div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]

private theorem exists_lp_eq_smulLeftCLM_iff_memLp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {w : E → ℂ} (hw : w.HasTemperateGrowth) (v : Lp ℂ 2 (volume : Measure E)) :
    (∃ f' : Lp ℂ 2 (volume : Measure E),
      TemperedDistribution.smulLeftCLM ℂ w (v : 𝓢'(E, ℂ)) = (f' : 𝓢'(E, ℂ))) ↔
      MemLp (fun ξ ↦ w ξ * v ξ) 2 (volume : Measure E) := by
  constructor
  · rintro ⟨f', hf'⟩
    have hmul_loc : LocallyIntegrable (fun ξ ↦ w ξ * v ξ) volume :=
      ((Lp.memLp v).locallyIntegrable (by norm_num)).continuous_mul hw.1.continuous
    refine (Lp.memLp f').ae_eq
      (MeasureTheory.Lp.ae_eq_of_toTemperedDistribution_apply_eq f' hmul_loc fun φ ↦ ?_)
    rw [← hf', MeasureTheory.Lp.smulLeftCLM_toTemperedDistribution_apply hw v φ]
    simp [smul_eq_mul]
  · intro hmem
    refine ⟨hmem.toLp _, ?_⟩
    ext φ
    rw [MeasureTheory.Lp.smulLeftCLM_toTemperedDistribution_apply hw v φ,
      MeasureTheory.Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with ξ hξ; simp [hξ, smul_eq_mul]

/-- An $L^2(\mathbb{R}^n)$ function belongs to $H^s(\mathbb{R}^n)$ iff
$\xi \mapsto (1 + |\xi|^2)^{s/2} \widehat{f}(\xi)$ lies in $L^2(\mathbb{R}^n)$. -/
theorem memSobolev_toTemperedDistribution_iff_memLp {n : ℕ} (s : ℝ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (f : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)).MemSobolev s 2 ↔
      MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * (𝓕 f : Lp ℂ 2 volume) ξ) 2 volume := by
  rw [TemperedDistribution.memSobolev_iff_exists_smulLeftCLM_fourier,
    MeasureTheory.Lp.fourier_toTemperedDistribution_eq f]
  exact exists_lp_eq_smulLeftCLM_iff_memLp (by fun_prop) (𝓕 f)

private theorem continuous_multiIndexPow {n : ℕ} (α : MultiIndex n) :
    Continuous (fun ξ : EuclideanSpace ℝ (Fin n) ↦ multiIndexPow ξ α) := by
  rw [show (fun ξ : EuclideanSpace ℝ (Fin n) ↦ multiIndexPow ξ α) =
    fun ξ ↦ ∏ i : Fin n, (ξ i) ^ (α i) from funext fun ξ ↦ multiIndexPow_def ξ α]
  fun_prop

/-- **Fourier multi-index characterization of $H^m(\mathbb{R}^n)$ (`main.tex:272-276`)**: for
$m \in \mathbb{N}$ and $u \in L^2(\mathbb{R}^n, \mathbb{C})$, $u \in H^m(\mathbb{R}^n)$ iff
$\xi^\alpha \widehat{u} \in L^2(\mathbb{R}^n)$ for all $|\alpha| \le m$. -/
theorem memSobolev_natCast_iff_forall_multiIndex_memLp {n : ℕ} (m : ℕ)
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)).MemSobolev (m : ℝ) 2 ↔
      ∀ α ∈ multiIndexFinset n m,
        MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          (multiIndexPow ξ α : ℂ) * (𝓕 u : Lp ℂ 2 volume) ξ) 2 volume := by
  rw [memSobolev_toTemperedDistribution_iff_memLp]
  obtain ⟨C₁, C₂, hC₁, hC₂, hbound⟩ := exists_poly_weight_equiv n m
  let uHat : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) := 𝓕 u
  constructor
  · intro hW α hα
    have hmeas : AEStronglyMeasurable
        (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (multiIndexPow ξ α : ℂ) * uHat ξ) volume :=
      (Complex.continuous_ofReal.comp (continuous_multiIndexPow α)).aestronglyMeasurable.mul
        (Lp.memLp uHat).aestronglyMeasurable
    refine (hW.const_mul (Real.sqrt C₂ : ℂ)).mono hmeas (.of_forall fun ξ ↦ ?_)
    have habs_le : |multiIndexPow ξ α| ≤ Real.sqrt C₂ * (1 + ‖ξ‖ ^ 2) ^ ((m : ℝ) / 2) :=
      le_of_sq_le_sq (by
        rw [sq_abs, mul_pow, Real.sq_sqrt hC₂.le, one_add_norm_sq_rpow_half_sq]
        exact (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) hα).trans (hbound ξ).2) (by positivity)
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg C₂),
      abs_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 1 + ‖ξ‖ ^ 2) _)]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right habs_le (norm_nonneg _)
  · intro hall
    have hmeas : AEStronglyMeasurable
        (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          (((1 + ‖ξ‖ ^ 2) ^ ((m : ℝ) / 2) : ℝ) : ℂ) * uHat ξ) volume :=
      (by fun_prop : Continuous fun ξ : EuclideanSpace ℝ (Fin n) ↦
        (((1 + ‖ξ‖ ^ 2) ^ ((m : ℝ) / 2) : ℝ) : ℂ)).aestronglyMeasurable.mul
        (Lp.memLp uHat).aestronglyMeasurable
    have hfin : MemLp
        (∑ α ∈ multiIndexFinset n m, fun ξ : EuclideanSpace ℝ (Fin n) ↦
          ‖(multiIndexPow ξ α : ℂ) * uHat ξ‖) 2 volume :=
      Finset.sum_induction _ (fun g ↦ MemLp g 2 volume) (fun _ _ ↦ MemLp.add) .zero fun α hα ↦
        (hall α hα).norm
    have hsum_lp : MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        Real.sqrt C₁⁻¹ * ∑ α ∈ multiIndexFinset n m, ‖(multiIndexPow ξ α : ℂ) * uHat ξ‖)
        2 volume := by
      simpa only [Finset.sum_apply] using hfin.const_mul (Real.sqrt C₁⁻¹)
    refine hsum_lp.mono' hmeas (.of_forall fun ξ ↦ le_of_sq_le_sq ?_ (mul_nonneg
      (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)))
    have hwt : (1 + ‖ξ‖ ^ 2) ^ m ≤
        C₁⁻¹ * ∑ α ∈ multiIndexFinset n m, (multiIndexPow ξ α) ^ 2 :=
      (le_inv_mul_iff₀ hC₁).mpr (hbound ξ).1
    have hterm : (∑ α ∈ multiIndexFinset n m, (multiIndexPow ξ α) ^ 2) * ‖uHat ξ‖ ^ 2 =
        ∑ α ∈ multiIndexFinset n m, ‖(multiIndexPow ξ α : ℂ) * uHat ξ‖ ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      one_add_norm_sq_rpow_half_sq, mul_pow, Real.sq_sqrt (inv_nonneg.mpr hC₁.le)]
    calc (1 + ‖ξ‖ ^ 2) ^ m * ‖uHat ξ‖ ^ 2
        ≤ (C₁⁻¹ * ∑ α ∈ multiIndexFinset n m, (multiIndexPow ξ α) ^ 2) * ‖uHat ξ‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hwt (sq_nonneg _)
      _ = C₁⁻¹ * ∑ α ∈ multiIndexFinset n m, ‖(multiIndexPow ξ α : ℂ) * uHat ξ‖ ^ 2 := by
          rw [mul_assoc, hterm]
      _ ≤ C₁⁻¹ * (∑ α ∈ multiIndexFinset n m, ‖(multiIndexPow ξ α : ℂ) * uHat ξ‖) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _)
            (inv_nonneg.mpr hC₁.le)

/-- **Equivalence $H^m(\mathbb{R}^n) \leftrightarrow W^{m,2}(\mathbb{R}^n)$ (`main.tex:272-283`)**:
a real $L^2(\mathbb{R}^n)$ function lies in $H^m(\mathbb{R}^n)$ iff it represents an element of
$W^{m,2}(\mathbb{R}^n)$. -/
theorem real_lp_memSobolev_natCast_iff_exists_wkp {n : ℕ} (m : ℕ)
    (u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    TemperedDistribution.MemSobolev (m : ℝ) 2
        (MeasureTheory.Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u)) ↔
      ∃ w : TauCeti.Wkp volume ⊤ 2 m,
        (TauCeti.Wkp.value m w : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] u :=
  MeasureTheory.Lp.memSobolev_natCast_iff_exists_wkp_value_eq (by norm_num) ENNReal.ofNat_ne_top m u

/-- A real $L^2(\mathbb{R}^n)$ function belongs to $W^{m,2}(\mathbb{R}^n)$ iff
$\xi^\alpha \widehat{u} \in L^2(\mathbb{R}^n)$ for all $|\alpha| \le m$ (`main.tex:272-276`). -/
theorem exists_wkp_value_eq_iff_forall_multiIndex_memLp {n : ℕ} (m : ℕ)
    (u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (∃ w : TauCeti.Wkp volume ⊤ 2 m,
        (TauCeti.Wkp.value m w : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] u) ↔
      ∀ α ∈ multiIndexFinset n m,
        MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          (multiIndexPow ξ α : ℂ) *
            (𝓕 (Complex.ofRealCLM.compLp u) : Lp ℂ 2 volume) ξ) 2 volume := by
  rw [← real_lp_memSobolev_natCast_iff_exists_wkp m u,
    memSobolev_natCast_iff_forall_multiIndex_memLp m (Complex.ofRealCLM.compLp u)]

/-- **Agreement of $L^2$ and $\mathcal{S}'$ definitions of $H^m(\mathbb{R}^n)$ for $m \ge 0$
(`main.tex:279-283`)**. -/
theorem memSobolev_nonneg_iff_exists_lp {n : ℕ} {m : ℝ} (hm : 0 ≤ m)
    (u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) :
    u.MemSobolev m 2 ↔
      ∃ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
        u = (f : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) ∧
        MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          (((1 + ‖ξ‖ ^ 2) ^ (m / 2) : ℝ) : ℂ) * (𝓕 f : Lp ℂ 2 volume) ξ) 2 volume := by
  constructor
  · intro hu
    obtain ⟨f, rfl⟩ := TemperedDistribution.memSobolev_zero_iff.mp (hu.mono hm)
    exact ⟨f, rfl, (memSobolev_toTemperedDistribution_iff_memLp m f).mp hu⟩
  · rintro ⟨f, rfl, hmem⟩
    exact (memSobolev_toTemperedDistribution_iff_memLp m f).mpr hmem

/-- **Equivalence of $H^m$ and multi-index squared $L^2$ norms (`main.tex:275-277`)**. -/
theorem exists_fourier_sobolev_norm_sq_equiv (n m : ℕ) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
        (u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)).MemSobolev (m : ℝ) 2 →
          C₁ * ∫ ξ : EuclideanSpace ℝ (Fin n),
              ‖(((1 + ‖ξ‖ ^ 2) ^ ((m : ℝ) / 2) : ℝ) : ℂ) * (𝓕 u : Lp ℂ 2 volume) ξ‖ ^ 2 ≤
            ∑ α ∈ multiIndexFinset n m, ∫ ξ : EuclideanSpace ℝ (Fin n),
              ‖(multiIndexPow ξ α : ℂ) * (𝓕 u : Lp ℂ 2 volume) ξ‖ ^ 2 ∧
          ∑ α ∈ multiIndexFinset n m, ∫ ξ : EuclideanSpace ℝ (Fin n),
              ‖(multiIndexPow ξ α : ℂ) * (𝓕 u : Lp ℂ 2 volume) ξ‖ ^ 2 ≤
            C₂ * ∫ ξ : EuclideanSpace ℝ (Fin n),
              ‖(((1 + ‖ξ‖ ^ 2) ^ ((m : ℝ) / 2) : ℝ) : ℂ) * (𝓕 u : Lp ℂ 2 volume) ξ‖ ^ 2 := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hbound⟩ := exists_poly_weight_equiv n m
  refine ⟨C₁, C₂, hC₁, hC₂, fun u hu ↦ ?_⟩
  have hW : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ‖(((1 + ‖ξ‖ ^ 2) ^ ((m : ℝ) / 2) : ℝ) : ℂ) * (𝓕 u : Lp ℂ 2 volume) ξ‖ ^ 2) volume :=
    ((memSobolev_toTemperedDistribution_iff_memLp (m : ℝ) u).mp hu).norm.integrable_sq
  have hα : ∀ α ∈ multiIndexFinset n m, Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ‖(multiIndexPow ξ α : ℂ) * (𝓕 u : Lp ℂ 2 volume) ξ‖ ^ 2) volume := fun α hmem ↦
    ((memSobolev_natCast_iff_forall_multiIndex_memLp m u).mp hu α hmem).norm.integrable_sq
  rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
    ← integral_finsetSum _ hα]
  refine ⟨integral_mono (hW.const_mul C₁) (integrable_finsetSum _ hα) fun ξ ↦ ?_,
    integral_mono (integrable_finsetSum _ hα) (hW.const_mul C₂) fun ξ ↦ ?_⟩
  · simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      one_add_norm_sq_rpow_half_sq, ← Finset.sum_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hbound ξ).1 (sq_nonneg _)
  · simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      one_add_norm_sq_rpow_half_sq, ← Finset.sum_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hbound ξ).2 (sq_nonneg _)

end FourierSobolevEquivalence

end Papers.arxiv_2606_14994
