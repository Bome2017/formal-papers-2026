module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mickaël D. Chekroun, Valerio Lucarini,
   "Ruelle--Pollicott Theory for Metastable Systems: A Unified Framework for Tipping
   Transitions", arXiv:2609.02614 (v1), https://arxiv.org/abs/2609.02614. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnboundedOperator.SpectralTheorem
public import PaperLib.Probability.ReversibleDiffusion.Basic
public import Papers.arxiv_2609_02614.RPBlocks
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.CompactSupport

/-!
# RP Non-Normality Index, Dirichlet Form, and Reversible Spectral Bound

Formalizes Section 4.4 (`\label{subsec:nonnormal_index}`) of Chekroun and Lucarini
(`arXiv:2609.02614v1`): the Dirichlet form and autocorrelation derivative (Eq. 57), Euclidean
IBP gradient form, `rpNonNormalityIndex` and block-sum formula (Eqs. 58--59), reversible spectral
bound `prop_nonnormality_bound_le` and equality characterization
`prop_nonnormality_bound_eq_one_iff` on nondegenerate observables (`centeredObs μ f ≠ 0`),
non-self-adjointness certificate `not_isSelfAdjoint_of_one_lt_rpNonNormalityIndex`, and
`Fin 2`/`Fin 3` witnesses.

All statements and proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric ProbabilityTheory Set Topology
open TauCeti TauCeti.Semigroups
open scoped ENNReal NNReal Real InnerProductSpace

namespace Papers.arxiv_2609_02614

section DirichletForm

variable {α : Type*} [MeasurableSpace α]

private lemma re_inner_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (x : H) :
    (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
  simpa only [RCLike.re_to_complex] using (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) x).symm

/-- **Dirichlet form** `ℰ(f, f) = -Re ⟨f^c, K f^c⟩_{L²_μ}` (Eq. 57). -/
def dirichletForm (μ : Measure α) [IsProbabilityMeasure μ]
    (K : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ) (f : Lp ℂ 2 μ) (hf : centeredObs μ f ∈ K.domain) : ℝ :=
  -(⟪centeredObs μ f, K ⟨centeredObs μ f, hf⟩⟫_ℂ).re

theorem dirichletForm_def (μ : Measure α) [IsProbabilityMeasure μ]
    (K : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ) (f : Lp ℂ 2 μ) (hf : centeredObs μ f ∈ K.domain) :
    dirichletForm μ K f hf = -(⟪centeredObs μ f, K ⟨centeredObs μ f, hf⟩⟫_ℂ).re := by
  rw [dirichletForm]

/-- Replacing `f` by its centered observable leaves `dirichletForm` invariant. -/
theorem dirichletForm_centeredObs (μ : Measure α) [IsProbabilityMeasure μ]
    (K : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ) (f : Lp ℂ 2 μ) (hf : centeredObs μ f ∈ K.domain) :
    dirichletForm μ K (centeredObs μ f) (by simpa [centeredObs_centeredObs] using hf) =
      dirichletForm μ K f hf := by simp only [dirichletForm_def, centeredObs_centeredObs]

/-- For a constant observable, `dirichletForm` vanishes. -/
@[simp] theorem dirichletForm_const (μ : Measure α) [IsProbabilityMeasure μ]
    (K : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ) (c : ℂ) :
    dirichletForm μ K (Lp.const 2 μ c) (by simp [centeredObs_const]) = 0 := by
  simp [dirichletForm_def]

/-- If `f` is a.e. real-valued, then `centeredObs μ f` is also a.e. real-valued. -/
theorem ae_im_zero_centeredObs (μ : Measure α) [IsProbabilityMeasure μ] {f : Lp ℂ 2 μ}
    (hf : ∀ᵐ x ∂μ, (f x).im = 0) : ∀ᵐ x ∂μ, ((centeredObs μ f : α → ℂ) x).im = 0 := by
  have him : (l2Mean μ f).im = 0 := by
    rw [l2Mean_apply, ← Complex.imCLM_apply,
      ← Complex.imCLM.integral_comp_comm ((Lp.memLp f).integrable one_le_two),
      integral_congr_ae (by filter_upwards [hf] with x hx; simpa using hx), integral_zero]
  filter_upwards [hf, Lp.coeFn_sub f (centeringProj μ f), Lp.coeFn_const 2 μ (l2Mean μ f)] with
    x hfx hxsub hxconst
  rw [centeredObs_def]; simp only [Pi.sub_apply] at hxsub
  rw [hxsub, centeringProj_apply, hxconst]; simp [hfx, him]

/-- On a.e. real-valued observables, `dirichletForm` equals `-Re μ(f^c K f^c)`. -/
theorem dirichletForm_eq_neg_re_pairL2_of_ae_real (μ : Measure α) [IsProbabilityMeasure μ]
    (K : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ) {f : Lp ℂ 2 μ} (hf : centeredObs μ f ∈ K.domain)
    (hreal : ∀ᵐ x ∂μ, (f x).im = 0) :
    dirichletForm μ K f hf = -(pairL2 μ (centeredObs μ f) (K ⟨centeredObs μ f, hf⟩)).re := by
  rw [dirichletForm_def, pairL2_eq_inner_of_ae_real μ (ae_im_zero_centeredObs μ hreal)]

/-- Real-part autocorrelation function `C_f(t) = Re ⟨f^c, P_t f^c⟩_{L²_μ}` for `t ≥ 0`. -/
def autocorr (μ : Measure α) [IsProbabilityMeasure μ]
    (W : RPWindow α μ) (f : Lp ℂ 2 μ) (t : ℝ) : ℝ :=
  (⟪centeredObs μ f, W.op t.toNNReal (centeredObs μ f)⟫_ℂ).re

theorem autocorr_def (μ : Measure α) [IsProbabilityMeasure μ]
    (W : RPWindow α μ) (f : Lp ℂ 2 μ) (t : ℝ) :
    autocorr μ W f t = (⟪centeredObs μ f, W.op t.toNNReal (centeredObs μ f)⟫_ℂ).re := by
  rw [autocorr]

/-- At `t = 0`, `autocorr μ W f 0 = ‖centeredObs μ f‖ ^ 2`. -/
@[simp] theorem autocorr_zero (μ : Measure α) [IsProbabilityMeasure μ]
    (W : RPWindow α μ) (f : Lp ℂ 2 μ) : autocorr μ W f 0 = ‖centeredObs μ f‖ ^ 2 := by
  rw [autocorr_def, Real.toNNReal_zero, RPWindow.op_def,
    StronglyContinuousSemigroup.complexLinearOperator_zero, ContinuousLinearMap.id_apply,
    re_inner_self]

private lemma apply_eq_of_pmap_eq {𝕜 X Y : Type*} [Ring 𝕜] [AddCommGroup X] [AddCommGroup Y]
    [Module 𝕜 X] [Module 𝕜 Y] {A B : X →ₗ.[𝕜] Y} (h : A = B) {x : X}
    (hxA : x ∈ A.domain) (hxB : x ∈ B.domain) : A ⟨x, hxA⟩ = B ⟨x, hxB⟩ := by cases h; rfl

/-- **Autocorrelation derivative identity (Eq. 57, first equality)**: for `f^c ∈ K.domain`,
`t ↦ Re ⟨f^c, P_t f^c⟩` has right derivative `-ℰ(f, f)` at `t = 0^+`. -/
theorem hasDerivWithinAt_autocorr_zero {μ : Measure α} [IsProbabilityMeasure μ]
    (W : RPWindow α μ) (f : Lp ℂ 2 μ) (hf : centeredObs μ f ∈ W.generator.domain) :
    HasDerivWithinAt (fun t : ℝ ↦ autocorr μ W f t)
      (-dirichletForm μ W.generator f hf) (Set.Ici 0) 0 := by
  have hmem_c : centeredObs μ f ∈ (W.semigroup.complexGenerator W.isComplexLinear).domain := by
    rw [← W.generator_def]; exact hf
  have hmem_s : centeredObs μ f ∈ W.semigroup.domain := by
    rwa [W.semigroup.complexGenerator_domain, W.semigroup.mem_complexDomain_iff] at hmem_c
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt 0
    ((hasDerivWithinAt_const (0 : ℝ) (Set.Ici 0) (centeredObs μ f)).inner ℂ
      (W.semigroup.realOperator_hasDerivWithinAt_zero ⟨centeredObs μ f, hmem_s⟩))
  have hgen : W.semigroup.generator ⟨centeredObs μ f, by
      rw [W.semigroup.generator_domain]; exact hmem_s⟩ = W.generator ⟨centeredObs μ f, hf⟩ := by
    rw [← W.semigroup.complexGenerator_apply W.isComplexLinear ⟨centeredObs μ f, hmem_c⟩,
      apply_eq_of_pmap_eq W.generator_def.symm hmem_c hf]
  rw [hgen] at hre
  refine (hre.congr_of_mem (fun t _ ↦ ?_) Set.self_mem_Ici).congr_deriv ?_
  · simp only [Function.comp_apply, Complex.reCLM_apply, autocorr_def, RPWindow.op_def,
      StronglyContinuousSemigroup.complexLinearOperator_apply,
      StronglyContinuousSemigroup.realOperator_def]
  · simp [Complex.reCLM_apply, dirichletForm_def]

/-- Negative right-derivative form `-d/dt|_{t=0^+} C_f(t) = ℰ(f, f)` (Eq. 57). -/
theorem neg_derivWithin_autocorr_zero {μ : Measure α} [IsProbabilityMeasure μ]
    (W : RPWindow α μ) (f : Lp ℂ 2 μ) (hf : centeredObs μ f ∈ W.generator.domain) :
    -derivWithin (fun t : ℝ ↦ autocorr μ W f t) (Set.Ici 0) 0 =
      dirichletForm μ W.generator f hf := by
  rw [(hasDerivWithinAt_autocorr_zero W f hf).derivWithin (uniqueDiffWithinAt_Ici 0), neg_neg]

end DirichletForm

section EuclideanIBP

variable {d : ℕ}
private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Kolmogorov diffusion generator `K φ = F · ∇φ + (σ²/2) a : ∇²φ` on `ℝ^d`. -/
def diffusionGen (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪F x, eucGrad φ x⟫_ℝ + (σ ^ 2 / 2) * ∑ i : Fin d, ∑ j : Fin d, a x i j * eucHessian i j φ x

theorem diffusionGen_def (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    diffusionGen F σ a φ = fun x ↦ ⟪F x, eucGrad φ x⟫_ℝ +
      (σ ^ 2 / 2) * ∑ i : Fin d, ∑ j : Fin d, a x i j * eucHessian i j φ x := by
  funext x; rw [diffusionGen]

/-- Fokker--Planck operator `ℒ ν = -∇·(F ν) + (σ²/2) ∑_{i,j} ∂_{ij}² (a_{ij} ν)` (Eq. 7). -/
def fokkerPlanckOp (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (ν : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -eucDiv (fun y ↦ ν y • F y) x +
    (σ ^ 2 / 2) * ∑ i : Fin d, ∑ j : Fin d, eucHessian i j (fun y ↦ a y i j * ν y) x

theorem fokkerPlanckOp_def (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (ν : EuclideanSpace ℝ (Fin d) → ℝ) :
    fokkerPlanckOp F σ a ν = fun x ↦ -eucDiv (fun y ↦ ν y • F y) x +
      (σ ^ 2 / 2) * ∑ i : Fin d, ∑ j : Fin d, eucHessian i j (fun y ↦ a y i j * ν y) x := by
  funext x; rw [fokkerPlanckOp]

private lemma contDiff_euc_coord {g : Euc d → Euc d} {k : ℕ∞} (hg : ContDiff ℝ k g)
    (i : Fin d) : ContDiff ℝ k (fun x ↦ g x i) :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
    ).contDiff.comp hg
private lemma diffAt_of_c1 {g : Euc d → ℝ} (hg : ContDiff ℝ 1 g) (x : Euc d) :
    DifferentiableAt ℝ g x := (hg.contDiffAt (x := x)).differentiableAt one_ne_zero
private lemma hasCompactSupport_sq {f : Euc d → ℝ} (h : HasCompactSupport f) :
    HasCompactSupport (fun y ↦ f y ^ 2) := h.comp_left (g := fun t : ℝ ↦ t ^ 2) (by norm_num)
private lemma int_cs {g : Euc d → ℝ} (hs : HasCompactSupport g) (hg : Continuous g) :
    Integrable g := hg.integrable_of_hasCompactSupport hs
private lemma hasCompactSupport_eucPartial {u : Euc d → ℝ} (hsupp : HasCompactSupport u)
    (i : Fin d) : HasCompactSupport (eucPartial i u) :=
  HasCompactSupport.of_support_subset_isCompact hsupp fun x hx ↦ by_contra fun hn ↦
    hx (by simp [eucPartial_apply, fderiv_of_notMem_tsupport ℝ hn])
private lemma integral_double_sum {ι₁ ι₂ E : Type*} [Fintype ι₁] [Fintype ι₂] [MeasurableSpace E]
    {μ : Measure E} (g : ι₁ → ι₂ → E → ℝ) (hg : ∀ i j, Integrable (g i j) μ) :
    ∫ x, (∑ i : ι₁, ∑ j : ι₂, g i j x) ∂μ = ∑ i : ι₁, ∑ j : ι₂, ∫ x, g i j x ∂μ := by
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hg i j]
  exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum Finset.univ fun j _ ↦ hg i j

private lemma integral_eucDiv_eq_zero_of_compactSupport {V : Euc d → Euc d} (hV : ContDiff ℝ 1 V)
    (hsupp : HasCompactSupport V) : ∫ x : Euc d, eucDiv V x = 0 := by
  cases d with
  | zero => simp [eucDiv_apply]
  | succ n =>
    let eH := (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.toHomeomorph
    let eL := WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)
    let Lto := eL.symm.toContinuousLinearEquiv.toContinuousLinearMap
    let Lof := eL.toContinuousLinearEquiv.toContinuousLinearMap
    have hW_supp : HasCompactSupport (⇑Lof ∘ V ∘ ⇑Lto) := (hsupp.comp_homeomorph eH).mono'
      fun y hy ↦ by_contra fun hn ↦ hy <| by
        change Lof (V (eH y)) = 0
        rw [image_eq_zero_of_notMem_tsupport (f := fun z ↦ V (eH z)) hn, map_zero]
    have hdiv := (MeasureTheory.integral_divergence_eq_zero
      (Lof.contDiff.comp (hV.comp Lto.contDiff)) hW_supp).2
    have hdiv_eq (y : Fin (n + 1) → ℝ) : eucDiv V (WithLp.toLp 2 y) =
        ∑ i : Fin (n + 1), fderiv ℝ (⇑Lof ∘ V ∘ ⇑Lto) y (Pi.single i 1) i := by
      rw [eucDiv_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hV_d : DifferentiableAt ℝ V (Lto y) :=
        (hV.contDiffAt (x := Lto y)).differentiableAt one_ne_zero
      let pr : (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) (ι := Fin (n + 1)) (φ := fun _ ↦ ℝ) i
      have hW_d := (Lof.hasFDerivAt.comp y (hV_d.hasFDerivAt.comp y Lto.hasFDerivAt)).fderiv
      have hproj := ((pr.comp Lof).hasFDerivAt.comp (Lto y) hV_d.hasFDerivAt).fderiv
      rw [eucPartial_apply]
      change (fderiv ℝ (⇑(pr ∘SL Lof) ∘ V) (Lto y)) (EuclideanSpace.single i 1) = _
      rw [hW_d, hproj]; exact congrArg (fun v ↦ (fderiv ℝ V (Lto y) v) i) (by
        apply WithLp.ofLp_injective 2; ext j
        by_cases hj : j = i <;> simp [Lto, eL, EuclideanSpace.single, hj])
    rw [← (PiLp.volume_preserving_toLp (Fin (n + 1))).integral_comp
      (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).measurableEmbedding (g := eucDiv V)]
    simpa only [MeasurableEquiv.coe_toLp, hdiv_eq] using hdiv

private lemma integral_eucPartial_mul_eq_neg {u v : Euc d → ℝ} (hu : ContDiff ℝ 1 u)
    (hv : ContDiff ℝ 1 v) (hsupp : HasCompactSupport u) (i : Fin d) :
    ∫ x, eucPartial i u x * v x = -∫ x, u x * eucPartial i v x := by
  let V : Euc d → Euc d := fun x ↦ (u x * v x) • EuclideanSpace.single i (1 : ℝ)
  have hV_supp : HasCompactSupport V := HasCompactSupport.of_support_subset_isCompact hsupp
    fun x hx ↦ by_contra fun hn ↦ hx (by simp [V, image_eq_zero_of_notMem_tsupport hn])
  have hdiv (x : Euc d) : eucDiv V x = eucPartial i u x * v x + u x * eucPartial i v x := by
    rw [eucDiv_apply, Finset.sum_eq_single i (fun j _ hj ↦ by
        rw [show (fun y ↦ V y j) = fun _ ↦ 0 from funext fun y ↦ by
          simp [V, PiLp.smul_apply, EuclideanSpace.single, hj]]; simp [eucPartial_apply])
        fun h ↦ absurd (Finset.mem_univ i) h,
      show (fun y ↦ V y i) = fun y ↦ u y * v y from funext fun y ↦ by
        simp [V, PiLp.smul_apply, EuclideanSpace.single]]
    exact eucPartial_mul i (diffAt_of_c1 hu x) (diffAt_of_c1 hv x)
  have hi1 : Integrable (fun x ↦ eucPartial i u x * v x) :=
    int_cs (hasCompactSupport_eucPartial hsupp i).mul_right
      ((continuous_eucPartial hu i).mul hv.continuous)
  have hi2 : Integrable (fun x ↦ u x * eucPartial i v x) :=
    int_cs hsupp.mul_right (hu.continuous.mul (continuous_eucPartial hv i))
  have h0 := integral_eucDiv_eq_zero_of_compactSupport ((hu.mul hv).smul contDiff_const) hV_supp
  change ∫ x, eucDiv V x = 0 at h0; simp_rw [hdiv] at h0
  rw [integral_add hi1 hi2] at h0; linarith

private lemma integral_mul_eucPartial_eq_neg_half_sq {f w : Euc d → ℝ} (hf : ContDiff ℝ 1 f)
    (hw : ContDiff ℝ 1 w) (hsupp : HasCompactSupport f) (i : Fin d) :
    ∫ x, f x * eucPartial i f x * w x = -(1 / 2 : ℝ) * ∫ x, f x ^ 2 * eucPartial i w x := by
  let u : Euc d → ℝ := fun x ↦ (1 / 2 : ℝ) * f x ^ 2
  have hpart (x : Euc d) : eucPartial i u x = f x * eucPartial i f x := by
    have hd : deriv (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) (f x) = f x := by
      linarith [((hasDerivAt_pow 2 (f x)).const_mul (1 / 2 : ℝ)).deriv]
    exact (eucPartial_comp_scalar i ((differentiableAt_pow 2).const_mul _)
      (diffAt_of_c1 hf x)).trans (by rw [hd])
  have hsupp_u : HasCompactSupport u :=
    (hasCompactSupport_sq hsupp).comp_left (g := fun t : ℝ ↦ (1 / 2 : ℝ) * t) (mul_zero _)
  have h1 := integral_eucPartial_mul_eq_neg (u := u) (v := w)
    (contDiff_const.mul (hf.pow 2)) hw hsupp_u i
  simp_rw [hpart] at h1
  have hR : ∫ x, u x * eucPartial i w x = (1 / 2 : ℝ) * ∫ x, f x ^ 2 * eucPartial i w x := by
    rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp [u]; ring)
  linarith

private lemma ibp_euc_drift {F : Euc d → Euc d} {ρ f : Euc d → ℝ} (hF : ContDiff ℝ 1 F)
    (hρ : ContDiff ℝ 1 ρ) (hf : ContDiff ℝ 1 f) (hsupp : HasCompactSupport f) :
    ∫ x, f x * ⟪F x, eucGrad f x⟫_ℝ * ρ x =
      -(1 / 2 : ℝ) * ∫ x, f x ^ 2 * eucDiv (fun y ↦ ρ y • F y) x := by
  have hi1 (i : Fin d) : Integrable (fun x ↦ f x * eucPartial i f x * (ρ x * F x i)) :=
    int_cs hsupp.mul_right.mul_right ((hf.continuous.mul (continuous_eucPartial hf i)).mul
      (hρ.continuous.mul (contDiff_euc_coord hF i).continuous))
  have hi2 (i : Fin d) : Integrable (fun x ↦ f x ^ 2 * eucPartial i (fun y ↦ ρ y * F y i) x) :=
    int_cs (hasCompactSupport_sq hsupp).mul_right ((hf.pow 2).continuous.mul
      (continuous_eucPartial (hρ.mul (contDiff_euc_coord hF i)) i))
  have hlhs (x : Euc d) :
      f x * ⟪F x, eucGrad f x⟫_ℝ * ρ x = ∑ i : Fin d, f x * eucPartial i f x * (ρ x * F x i) := by
    rw [real_inner_comm, inner_eucGrad_eq_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hrhs (x : Euc d) : f x ^ 2 * eucDiv (fun y ↦ ρ y • F y) x =
      ∑ i : Fin d, f x ^ 2 * eucPartial i (fun y ↦ ρ y * F y i) x := by
    rw [eucDiv_apply, Finset.mul_sum]; simp only [PiLp.smul_apply, smul_eq_mul]
  simp_rw [hlhs, hrhs]
  rw [integral_finsetSum Finset.univ fun i _ ↦ hi1 i,
    integral_finsetSum Finset.univ fun i _ ↦ hi2 i, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦
    integral_mul_eucPartial_eq_neg_half_sq hf (hρ.mul (contDiff_euc_coord hF i)) hsupp i

private lemma ibp_euc_diff {a : Euc d → Matrix (Fin d) (Fin d) ℝ} {ρ f : Euc d → ℝ}
    (ha : ∀ i j, ContDiff ℝ 2 (fun x ↦ a x i j)) (hρ : ContDiff ℝ 2 ρ) (hf : ContDiff ℝ 2 f)
    (ha_symm : ∀ x, (a x).IsSymm) (hsupp : HasCompactSupport f) :
    ∫ x, f x * (∑ i : Fin d, ∑ j : Fin d, a x i j * eucHessian i j f x) * ρ x =
      -(∫ x, ⟪eucGrad f x, (a x).toEuclideanLin (eucGrad f x)⟫_ℝ * ρ x) + (1 / 2 : ℝ) *
        ∫ x, f x ^ 2 * ∑ i : Fin d, ∑ j : Fin d, eucHessian i j (fun y ↦ a y i j * ρ y) x := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le one_le_two; have hρ1 : ContDiff ℝ 1 ρ := hρ.of_le one_le_two
  have ha1 (i j : Fin d) : ContDiff ℝ 1 (fun x ↦ a x i j) := (ha i j).of_le one_le_two
  have hij_grad (i j : Fin d) :
      Integrable (fun x ↦ a x i j * eucPartial i f x * eucPartial j f x * ρ x) :=
    int_cs (hasCompactSupport_eucPartial hsupp i).mul_left.mul_right.mul_right
      ((((ha1 i j).continuous.mul (continuous_eucPartial hf1 i)).mul
        (continuous_eucPartial hf1 j)).mul hρ1.continuous)
  have hij_diff (i j : Fin d) : Integrable (fun x ↦ f x * (a x i j * eucHessian i j f x) * ρ x) :=
    int_cs hsupp.mul_right.mul_right ((hf1.continuous.mul
      ((ha1 i j).continuous.mul (continuous_eucHessian hf i j))).mul hρ1.continuous)
  have hij_hess (i j : Fin d) :
      Integrable (fun x ↦ f x ^ 2 * eucHessian j i (fun y ↦ a y i j * ρ y) x) :=
    int_cs (hasCompactSupport_sq hsupp).mul_right
      ((hf1.pow 2).continuous.mul (continuous_eucHessian ((ha i j).mul hρ) j i))
  have hibp (i j : Fin d) : ∫ x, f x * (a x i j * eucHessian i j f x) * ρ x =
      -(∫ x, a x i j * eucPartial i f x * eucPartial j f x * ρ x) +
        (1 / 2 : ℝ) * ∫ x, f x ^ 2 * eucHessian j i (fun y ↦ a y i j * ρ y) x := by
    have h1 := integral_eucPartial_mul_eq_neg ((hf1.mul (ha1 i j)).mul hρ1)
      (contDiff_one_eucPartial hf j) hsupp.mul_right.mul_right i
    have hint_b : Integrable (fun x ↦ f x * eucPartial j f x *
        eucPartial i (fun y ↦ a y i j * ρ y) x) := int_cs hsupp.mul_right.mul_right
      ((hf1.continuous.mul (continuous_eucPartial hf1 j)).mul
        (continuous_eucPartial ((ha1 i j).mul hρ1) i))
    simp_rw [show ∀ x, eucPartial i (fun y ↦ f y * a y i j * ρ y) x * eucPartial j f x =
        a x i j * eucPartial i f x * eucPartial j f x * ρ x +
          f x * eucPartial j f x * eucPartial i (fun y ↦ a y i j * ρ y) x from fun x ↦ by
        rw [show (fun y ↦ f y * a y i j * ρ y) = fun y ↦ f y * (a y i j * ρ y) from
          funext fun y ↦ by ring,
          eucPartial_mul i (diffAt_of_c1 hf1 x) (diffAt_of_c1 ((ha1 i j).mul hρ1) x)]; ring,
      show ∀ x, f x * a x i j * ρ x * eucPartial i (eucPartial j f) x =
        f x * (a x i j * eucHessian i j f x) * ρ x from fun x ↦ by rw [eucHessian_apply]; ring]
      at h1
    rw [integral_add (hij_grad i j) hint_b] at h1
    have h2 := integral_mul_eucPartial_eq_neg_half_sq hf1
      (contDiff_one_eucPartial ((ha i j).mul hρ) i) hsupp j
    simp_rw [← eucHessian_apply] at h2; linarith
  simp_rw [show ∀ x, f x * (∑ i : Fin d, ∑ j : Fin d, a x i j * eucHessian i j f x) * ρ x =
      ∑ i : Fin d, ∑ j : Fin d, f x * (a x i j * eucHessian i j f x) * ρ x from fun x ↦ by
      simp only [Finset.sum_mul, Finset.mul_sum],
    show ∀ x, ⟪eucGrad f x, (a x).toEuclideanLin (eucGrad f x)⟫_ℝ * ρ x =
      ∑ i : Fin d, ∑ j : Fin d, a x i j * eucPartial i f x * eucPartial j f x * ρ x from fun x ↦ by
      rw [inner_eucGrad_eq_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      change eucPartial i f x * (∑ j : Fin d, a x i j * eucGrad f x j) * ρ x = _
      simp_rw [eucGrad_coord, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring,
    show ∀ x, f x ^ 2 * (∑ i : Fin d, ∑ j : Fin d, eucHessian i j (fun y ↦ a y i j * ρ y) x) =
      ∑ i : Fin d, ∑ j : Fin d, f x ^ 2 * eucHessian j i (fun y ↦ a y i j * ρ y) x from fun x ↦ by
      rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show (fun y ↦ a y j i * ρ y) = fun y ↦ a y i j * ρ y from
        funext fun y ↦ by rw [(ha_symm y).apply i j]]]
  rw [integral_double_sum _ hij_diff, integral_double_sum _ hij_grad, integral_double_sum _
    hij_hess, Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hibp i j]
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]

/-- **Euclidean IBP gradient form of the Dirichlet form** (Eq. 57, second equality):
for compactly supported `C²` observable `f`, symmetric `a`, and stationary density `ρ` solving
`ℒ ρ = 0`, `-∫ f (K f) ρ dx = (σ² / 2) ∫ ⟨∇f, a ∇f⟩ ρ dx`. -/
theorem integral_neg_mul_diffusionGen_eq_grad
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {ρ f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ContDiff ℝ 1 F) (ha : ∀ i j, ContDiff ℝ 2 (fun x ↦ a x i j)) (hρ : ContDiff ℝ 2 ρ)
    (hf : ContDiff ℝ 2 f) (ha_symm : ∀ x, (a x).IsSymm) (hfp : ∀ x, fokkerPlanckOp F σ a ρ x = 0)
    (hsupp : HasCompactSupport f) :
    -∫ x, f x * diffusionGen F σ a f x * ρ x =
      (σ ^ 2 / 2) * ∫ x, ⟪eucGrad f x, (a x).toEuclideanLin (eucGrad f x)⟫_ℝ * ρ x := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le one_le_two; have hρ1 : ContDiff ℝ 1 ρ := hρ.of_le one_le_two
  have hsq : HasCompactSupport (fun y ↦ f y ^ 2) := hasCompactSupport_sq hsupp
  have h_drift : Integrable (fun x ↦ f x * ⟪F x, eucGrad f x⟫_ℝ * ρ x) :=
    int_cs hsupp.mul_right.mul_right ((hf1.continuous.mul (hF.continuous.inner
      (continuous_eucGrad hf1))).mul hρ1.continuous)
  have h_diff : Integrable (fun x ↦ (σ ^ 2 / 2) *
      (f x * (∑ i : Fin d, ∑ j : Fin d, a x i j * eucHessian i j f x) * ρ x)) :=
    int_cs hsupp.mul_right.mul_right.mul_left (continuous_const.mul ((hf1.continuous.mul
      (continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
        ((ha i j).of_le one_le_two).continuous.mul (continuous_eucHessian hf i j))).mul
      hρ1.continuous))
  have h_fp1 : Integrable (fun x ↦ -(f x ^ 2 * eucDiv (fun y ↦ ρ y • F y) x)) :=
    (int_cs hsq.mul_right ((hf1.pow 2).continuous.mul (continuous_finsetSum Finset.univ fun i _ ↦
      continuous_eucPartial (contDiff_euc_coord (hρ1.smul hF) i) i))).neg
  have h_fp2 : Integrable (fun x ↦ (σ ^ 2 / 2) * (f x ^ 2 *
      ∑ i : Fin d, ∑ j : Fin d, eucHessian i j (fun y ↦ a y i j * ρ y) x)) :=
    int_cs hsq.mul_right.mul_left (continuous_const.mul ((hf1.pow 2).continuous.mul
      (continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
        continuous_eucHessian ((ha i j).mul hρ) i j)))
  have hLHS : ∫ x, f x * diffusionGen F σ a f x * ρ x = (∫ x, f x * ⟪F x, eucGrad f x⟫_ℝ * ρ x) +
      (σ ^ 2 / 2) * ∫ x, f x * (∑ i : Fin d, ∑ j : Fin d, a x i j * eucHessian i j f x) * ρ x := by
    simp_rw [show ∀ x, f x * diffusionGen F σ a f x * ρ x = f x * ⟪F x, eucGrad f x⟫_ℝ * ρ x +
        (σ ^ 2 / 2) * (f x * (∑ i : Fin d, ∑ j : Fin d, a x i j * eucHessian i j f x) * ρ x) from
      fun x ↦ by rw [diffusionGen_def]; dsimp only; ring]
    rw [integral_add h_drift h_diff, integral_const_mul]
  have hfp_split : ∫ x, f x ^ 2 * fokkerPlanckOp F σ a ρ x =
      -(∫ x, f x ^ 2 * eucDiv (fun y ↦ ρ y • F y) x) + (σ ^ 2 / 2) *
        ∫ x, f x ^ 2 * ∑ i : Fin d, ∑ j : Fin d, eucHessian i j (fun y ↦ a y i j * ρ y) x := by
    simp_rw [show ∀ x, f x ^ 2 * fokkerPlanckOp F σ a ρ x =
        -(f x ^ 2 * eucDiv (fun y ↦ ρ y • F y) x) + (σ ^ 2 / 2) *
          (f x ^ 2 * ∑ i : Fin d, ∑ j : Fin d, eucHessian i j (fun y ↦ a y i j * ρ y) x) from
      fun x ↦ by rw [fokkerPlanckOp_def]; dsimp only; ring]
    rw [integral_add h_fp1 h_fp2, integral_neg, integral_const_mul]
  rw [hLHS, ibp_euc_drift hF hρ1 hf1 hsupp, ibp_euc_diff ha hρ hf ha_symm hsupp]
  linarith [show ∫ x, f x ^ 2 * fokkerPlanckOp F σ a ρ x = 0 by simp [hfp], hfp_split]

end EuclideanIBP

section NonNormalityIndex

variable {α : Type*} [MeasurableSpace α]

/-- **RP non-normality index** `𝒩(f) = Δ_RP * Var_μ(f) / ℰ(f, f)` (Eq. 58). -/
def nonNormalityIndex (Δ_RP var dirichlet : ℝ) : ℝ := Δ_RP * var / dirichlet
theorem nonNormalityIndex_def (Δ_RP var dirichlet : ℝ) :
    nonNormalityIndex Δ_RP var dirichlet = Δ_RP * var / dirichlet := by rw [nonNormalityIndex]

/-- **RP non-normality index** on an `Lp ℂ 2 μ` observable `f` with `f^c ∈ K.domain` (Eq. 58). -/
def rpNonNormalityIndex (μ : Measure α) [IsProbabilityMeasure μ] (K : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ)
    (Δ_RP : ℝ) (f : Lp ℂ 2 μ) (hf : centeredObs μ f ∈ K.domain) : ℝ :=
  nonNormalityIndex Δ_RP (‖centeredObs μ f‖ ^ 2) (dirichletForm μ K f hf)
theorem rpNonNormalityIndex_def (μ : Measure α) [IsProbabilityMeasure μ]
    (K : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ) (Δ_RP : ℝ) (f : Lp ℂ 2 μ) (hf : centeredObs μ f ∈ K.domain) :
    rpNonNormalityIndex μ K Δ_RP f hf = Δ_RP * ‖centeredObs μ f‖ ^ 2 / dirichletForm μ K f hf := by
  rw [rpNonNormalityIndex, nonNormalityIndex_def]

/-- **Block-sum decomposition of `rpNonNormalityIndex` (Eq. 59)**. -/
theorem rpNonNormalityIndex_eq_block_sum (μ : Measure α) [IsProbabilityMeasure μ]
    (K : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ) (Δ_RP : ℝ) {N : ℕ}
    (P : Fin N → (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) (lam : Fin N → ℂ) (f : Lp ℂ 2 μ)
    (hf : centeredObs μ f ∈ K.domain) (hsum : centeredObs μ f = ∑ j : Fin N, P j (centeredObs μ f))
    (hdom : ∀ j : Fin N, P j (centeredObs μ f) ∈ K.domain)
    (heig : ∀ j : Fin N, K ⟨P j (centeredObs μ f), hdom j⟩ = lam j • P j (centeredObs μ f)) :
    rpNonNormalityIndex μ K Δ_RP f hf =
      Δ_RP * (∑ j : Fin N, (⟪centeredObs μ f, P j (centeredObs μ f)⟫_ℂ).re) /
        (∑ j : Fin N, (-lam j * ⟪centeredObs μ f, P j (centeredObs μ f)⟫_ℂ).re) := by
  let fc := centeredObs μ f; let g : Fin N → K.domain := fun j ↦ ⟨P j fc, hdom j⟩
  have hvar : ‖fc‖ ^ 2 = ∑ j : Fin N, (⟪fc, P j fc⟫_ℂ).re := by
    rw [← re_inner_self fc, show ⟪fc, fc⟫_ℂ = ⟪fc, ∑ j : Fin N, P j fc⟫_ℂ from
      congrArg (⟪fc, ·⟫_ℂ) hsum, inner_sum, Complex.re_sum]
  have hK_sum : K ⟨fc, hf⟩ = ∑ j : Fin N, lam j • P j fc := by
    rw [show (⟨fc, hf⟩ : K.domain) = ∑ j : Fin N, g j from Subtype.ext (by simpa [g] using hsum)]
    change K.toFun (∑ j : Fin N, g j) = _; rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ heig j
  have hdir : dirichletForm μ K f hf = ∑ j : Fin N, (-lam j * ⟪fc, P j fc⟫_ℂ).re := by
    rw [dirichletForm_def]; change -(⟪fc, K ⟨fc, hf⟩⟫_ℂ).re = _
    rw [hK_sum, inner_sum, Complex.re_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [inner_smul_right, neg_mul, Complex.neg_re]
  rw [rpNonNormalityIndex_def, hvar, hdir]

/-- **Eq. 59 on `RPWindow` with semisimple blocks (`W.order j ≤ 1`)**. -/
theorem rpNonNormalityIndex_eq_rpWindow_block_sum {μ : Measure α} [IsProbabilityMeasure μ]
    (W : RPWindow α μ) (Δ_RP : ℝ) (f : Lp ℂ 2 μ) (hf : centeredObs μ f ∈ W.generator.domain)
    (hsemi : ∀ j : Fin W.numBlocks, W.order j ≤ 1)
    (hsum : centeredObs μ f = ∑ j : Fin W.numBlocks, W.proj j (centeredObs μ f)) :
    rpNonNormalityIndex μ W.generator Δ_RP f hf =
      Δ_RP * (∑ j : Fin W.numBlocks, (⟪centeredObs μ f, W.proj j (centeredObs μ f)⟫_ℂ).re) /
        (∑ j : Fin W.numBlocks,
          (-(W.resonance j) * ⟪centeredObs μ f, W.proj j (centeredObs μ f)⟫_ℂ).re) := by
  have hproj : ∀ j, W.proj j = (W.semigroup.complexGenerator W.isComplexLinear).pointRieszProjection
      (W.resonance j) := fun j ↦ by rw [W.proj_def, W.generator_def]
  have hnilp : ∀ j, W.nilp j = (W.semigroup.complexGenerator W.isComplexLinear).pointRieszNilpotent
      (W.resonance j) := fun j ↦ by rw [W.nilp_def, W.generator_def]
  have hord := fun j ↦ W.nilp_pow_order j
  simp_rw [hnilp] at hord; simp_rw [hproj] at hsum ⊢; revert hf hsum; rw [W.generator_def]
  intro hf hsum; let K0 := W.semigroup.complexGenerator W.isComplexLinear
  let P0 := fun j ↦ K0.pointRieszProjection (W.resonance j)
  have hdom (j : Fin W.numBlocks) : P0 j (centeredObs μ f) ∈ K0.domain := by
    simpa only [P0, pow_zero, one_mul] using
      LinearPMap.pointRieszNilpotent_pow_mul_pointRieszProjection_mem_domain
        (W.isFinitePole j).isIsolated 0 (centeredObs μ f)
  have heig (j : Fin W.numBlocks) :
      K0 ⟨P0 j (centeredObs μ f), hdom j⟩ = W.resonance j • P0 j (centeredObs μ f) := by
    have h0 := LinearPMap.apply_pointRieszNilpotent_pow_mul_pointRieszProjection
      (W.isFinitePole j).isIsolated 0 (centeredObs μ f)
    have hnilp1 : (K0.pointRieszNilpotent (W.resonance j) ^ 1 * P0 j) (centeredObs μ f) = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hsemi j) with h0_ord | h1_ord
      · have hle := hord j; rw [h0_ord, pow_zero] at hle
        have hP0 : P0 j (centeredObs μ f) = 0 := by
          simpa using congrArg (fun T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ ↦ T (P0 j (centeredObs μ f))) hle
        rw [pow_one, mul_apply_eq_comp, hP0, map_zero]
      · have hle := hord j; rw [h1_ord, pow_one] at hle
        rw [pow_one, mul_apply_eq_comp, hle, _root_.zero_apply]
    have hdom_eq : (⟨P0 j (centeredObs μ f), hdom j⟩ : K0.domain) =
        ⟨(K0.pointRieszNilpotent (W.resonance j) ^ 0 * P0 j) (centeredObs μ f),
          LinearPMap.pointRieszNilpotent_pow_mul_pointRieszProjection_mem_domain
            (W.isFinitePole j).isIsolated 0 (centeredObs μ f)⟩ :=
      Subtype.ext (by simp [P0, pow_zero, one_mul])
    rw [hdom_eq]; change K0 ⟨_, _⟩ = _; rw [h0, hnilp1, add_zero]; simp [P0, pow_zero, one_mul]; rfl
  exact rpNonNormalityIndex_eq_block_sum μ K0 Δ_RP P0 W.resonance f hf hsum hdom heig

end NonNormalityIndex

section SpectralBound

variable {α : Type*} [MeasurableSpace α]

/-- On a self-adjoint generator `K` whose kernel consists only of constants,
`(K.realSpectralPVM hK).proj {0}` annihilates every centered observable `f^c`. -/
theorem realSpectralPVM_proj_singleton_zero_centeredObs (μ : Measure α) [IsProbabilityMeasure μ]
    {K : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ} (hK : IsSelfAdjoint K)
    (hker : ∀ g (hg : g ∈ K.domain), K ⟨g, hg⟩ = 0 → ∃ c : ℂ, g = Lp.const 2 μ c)
    (f : Lp ℂ 2 μ) :
    (K.realSpectralPVM hK).proj {0} (MeasurableSet.singleton 0) (centeredObs μ f) = 0 := by
  let P := K.realSpectralPVM hK; let fc := centeredObs μ f
  let ξ := P.proj {0} (MeasurableSet.singleton 0) fc
  let ind0 : BoundedBorelFunction ℝ :=
    BoundedBorelFunction.indicator {0} (MeasurableSet.singleton 0) 1
  have hlint0 : ∫⁻ t : ℝ, ENNReal.ofReal (t ^ 2) ∂(P.diag ξ) = 0 := by
    rw [show ξ = P.integral ind0 fc by simp [ξ, ind0, P.integral_indicator],
      P.diag_integral_apply ind0 fc, lintegral_withDensity_eq_lintegral_mul _
        (ind0.measurable.norm.pow_const 2).ennreal_ofReal (by fun_prop)]
    simp_rw [Pi.mul_apply, show (fun t : ℝ ↦ ENNReal.ofReal (‖ind0 t‖ ^ 2) *
        ENNReal.ofReal (t ^ 2)) = fun _ ↦ 0 from funext fun t ↦ by
      by_cases ht : t = 0 <;> simp [ind0, BoundedBorelFunction.indicator_apply, ht], lintegral_zero]
  have hξ_dom : ξ ∈ K.domain := by
    rw [LinearPMap.mem_domain_iff_lintegral_sq_lt_top_realSpectralPVM hK ξ, hlint0]
    exact ENNReal.zero_lt_top
  have hKξ0 : K ⟨ξ, hξ_dom⟩ = 0 := norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
    rw [LinearPMap.norm_sq_apply_eq_integral_realSpectralPVM hK ⟨ξ, hξ_dom⟩,
      MeasureTheory.integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (by fun_prop : Continuous fun t : ℝ ↦ t ^ 2).aestronglyMeasurable,
      hlint0, ENNReal.toReal_zero]
  obtain ⟨c, hξ_const⟩ := hker ξ hξ_dom hKξ0
  have hinner0 : ⟪fc, ξ⟫_ℂ = 0 := by
    rw [hξ_const, show Lp.const 2 μ c = c • Lp.const 2 μ 1 from by
      change (Lp.constL 2 μ ℂ) c = c • (Lp.constL 2 μ ℂ) 1; rw [← map_smul, smul_eq_mul, mul_one],
      inner_smul_right, ← inner_conj_symm, ← innerSL_apply_apply ℂ (Lp.const 2 μ 1) fc,
      show innerSL ℂ (Lp.const 2 μ 1) = l2Mean μ from (l2Mean_def μ).symm,
      l2Mean_centeredObs, map_zero, mul_zero]
  exact norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
    rw [← re_inner_self ξ, show ⟪ξ, ξ⟫_ℂ = 0 by simpa only [ξ, P.proj_apply_proj _ _ fc, hinner0]
      using (P.inner_proj_eq_inner_proj_proj {0} (MeasurableSet.singleton 0) fc ξ).symm,
      Complex.zero_re]

private lemma ae_le_neg_diag_centeredObs (μ : Measure α) [IsProbabilityMeasure μ]
    {K : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ} (hK : IsSelfAdjoint K) {Δ_RP : ℝ} (_ : 0 < Δ_RP)
    (hker : ∀ g (hg : g ∈ K.domain), K ⟨g, hg⟩ = 0 → ∃ c : ℂ, g = Lp.const 2 μ c)
    (hspec : ∀ z ∈ K.spectrum, z ≠ 0 → z.re ≤ -Δ_RP) (f : Lp ℂ 2 μ) :
    ∀ᵐ t ∂((K.realSpectralPVM hK).diag (centeredObs μ f)), t ≤ -Δ_RP := by
  let P := K.realSpectralPVM hK; let fc := centeredObs μ f; let ν := P.diag fc
  have hν0 : ν {0} = 0 := by
    have hsq := P.norm_sq_proj_apply {0} (MeasurableSet.singleton 0) fc
    rw [realSpectralPVM_proj_singleton_zero_centeredObs μ hK hker f, norm_zero,
      zero_pow two_ne_zero] at hsq
    exact (ENNReal.toReal_eq_zero_iff _).mp hsq.symm |>.resolve_right (measure_ne_top ν {0})
  let B : Set ℝ := Set.Ioo (-Δ_RP) 0 ∪ Set.Ioi 0
  have hB : MeasurableSet B := measurableSet_Ioo.union measurableSet_Ioi
  have hdisj : Disjoint B (Complex.ofReal ⁻¹' K.spectrum) := Set.disjoint_left.mpr fun t htB hs ↦ by
    have hst : (t : ℂ) ≠ 0 → t ≤ -Δ_RP := fun hn ↦ by simpa using hspec (t : ℂ) hs hn
    rcases htB with ⟨h1, h2⟩ | hpos
    · exact absurd (hst (Complex.ofReal_ne_zero.mpr h2.ne)) (not_le.mpr h1)
    · have ht0 : 0 < t := hpos; linarith [hst (Complex.ofReal_ne_zero.mpr ht0.ne')]
  have hνB : ν B = 0 := by
    have hsq := P.norm_sq_proj_apply B hB fc
    rw [LinearPMap.realSpectralPVM_proj_eq_zero_of_disjoint_spectrum hK hB hdisj, zero_apply,
      norm_zero, zero_pow two_ne_zero] at hsq
    exact (ENNReal.toReal_eq_zero_iff _).mp hsq.symm |>.resolve_right (measure_ne_top ν B)
  have hsub : (Set.Iic (-Δ_RP))ᶜ ⊆ {0} ∪ B := fun t ht ↦ by
    rw [Set.mem_compl_iff, Set.mem_Iic, not_le] at ht
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · exact Or.inr (Or.inl ⟨ht, hlt⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr hgt)
  rw [ae_iff]; exact measure_mono_null (fun t ht ↦ hsub ht)
    (nonpos_iff_eq_zero.mp ((measure_union_le {0} B).trans (by rw [hν0, hνB, zero_add])))

private lemma integrable_id_diag {μ : Measure α}
    {K : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ} (hK : IsSelfAdjoint K) {g : Lp ℂ 2 μ} (hg : g ∈ K.domain) :
    Integrable (fun t : ℝ ↦ t) ((K.realSpectralPVM hK).diag g) :=
  Integrable.mono' ((integrable_const (1 : ℝ)).add
      ((LinearPMap.mem_domain_iff_integrable_sq_realSpectralPVM hK g).mp hg))
    continuous_id.aestronglyMeasurable <| Eventually.of_forall fun t ↦ by
    rw [Real.norm_eq_abs]; change |t| ≤ 1 + t ^ 2; nlinarith [sq_nonneg (|t| - 1), sq_abs t]

private lemma re_inner_self_apply_diag {μ : Measure α}
    {K : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ} (hK : IsSelfAdjoint K) {g : Lp ℂ 2 μ} (hg : g ∈ K.domain) :
    (⟪g, K ⟨g, hg⟩⟫_ℂ).re = ∫ t : ℝ, t ∂((K.realSpectralPVM hK).diag g) := by
  rw [LinearPMap.inner_self_apply_eq_integral_realSpectralPVM hK ⟨g, hg⟩,
    show (fun t : ℝ ↦ (t : ℂ)) = Complex.ofRealCLM from rfl,
    Complex.ofRealCLM.integral_comp_comm (integrable_id_diag hK hg),
    Complex.ofRealCLM_apply, Complex.ofReal_re]

/-- **Dirichlet-form coercive spectral bound (Proposition `prop:nonnormality_bound`, numerator)**:
`Δ_RP * ‖f^c‖^2 ≤ ℰ(f, f)` for self-adjoint `K` with `ker K ⊆ ℂ·1` and gap `Δ_RP`. -/
theorem prop_nonnormality_bound_dirichlet_ge (μ : Measure α) [IsProbabilityMeasure μ]
    {K : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ} (hK : IsSelfAdjoint K) {Δ_RP : ℝ} (hΔ : 0 < Δ_RP)
    (hker : ∀ g (hg : g ∈ K.domain), K ⟨g, hg⟩ = 0 → ∃ c : ℂ, g = Lp.const 2 μ c)
    (hspec : ∀ z ∈ K.spectrum, z ≠ 0 → z.re ≤ -Δ_RP)
    (f : Lp ℂ 2 μ) (hf : centeredObs μ f ∈ K.domain) :
    Δ_RP * ‖centeredObs μ f‖ ^ 2 ≤ dirichletForm μ K f hf := by
  let ν := (K.realSpectralPVM hK).diag (centeredObs μ f)
  rw [show dirichletForm μ K f hf = ∫ t : ℝ, (-t) ∂ν by
      rw [dirichletForm_def, re_inner_self_apply_diag hK hf, integral_neg],
    show Δ_RP * ‖centeredObs μ f‖ ^ 2 = ∫ _ : ℝ, Δ_RP ∂ν by
      rw [integral_const, smul_eq_mul, (K.realSpectralPVM hK).diag_real_univ (centeredObs μ f),
        mul_comm]]
  exact integral_mono_ae (integrable_const Δ_RP) (integrable_id_diag hK hf).neg
    (by filter_upwards [ae_le_neg_diag_centeredObs μ hK hΔ hker hspec f] with t ht; linarith)

/-- **Reversible non-normality bound (Proposition `prop:nonnormality_bound`, Eq. 60)**:
`𝒩(f) ≤ 1` for every nondegenerate observable `f` (`f^c ≠ 0`) with `f^c ∈ K.domain`. -/
theorem prop_nonnormality_bound_le (μ : Measure α) [IsProbabilityMeasure μ]
    {K : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ} (hK : IsSelfAdjoint K) {Δ_RP : ℝ} (hΔ : 0 < Δ_RP)
    (hker : ∀ g (hg : g ∈ K.domain), K ⟨g, hg⟩ = 0 → ∃ c : ℂ, g = Lp.const 2 μ c)
    (hspec : ∀ z ∈ K.spectrum, z ≠ 0 → z.re ≤ -Δ_RP) (f : Lp ℂ 2 μ)
    (hf : centeredObs μ f ∈ K.domain) (hfc_ne : centeredObs μ f ≠ 0) :
    rpNonNormalityIndex μ K Δ_RP f hf ≤ 1 := by
  rw [rpNonNormalityIndex_def]
  have hle := prop_nonnormality_bound_dirichlet_ge μ hK hΔ hker hspec f hf
  have hpos_num : 0 < Δ_RP * ‖centeredObs μ f‖ ^ 2 :=
    mul_pos hΔ (sq_pos_of_pos (norm_pos_iff.mpr hfc_ne))
  have hdir_pos : 0 < dirichletForm μ K f hf := lt_of_lt_of_le hpos_num hle
  exact (div_le_one hdir_pos).mpr hle

/-- **Equality characterization in Proposition `prop:nonnormality_bound` (Eq. 60)**:
for `f^c ≠ 0` in `K.domain`, `𝒩(f) = 1 ↔ K f^c = -Δ_RP • f^c`. -/
theorem prop_nonnormality_bound_eq_one_iff (μ : Measure α) [IsProbabilityMeasure μ]
    {K : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ} (hK : IsSelfAdjoint K) {Δ_RP : ℝ} (hΔ : 0 < Δ_RP)
    (hker : ∀ g (hg : g ∈ K.domain), K ⟨g, hg⟩ = 0 → ∃ c : ℂ, g = Lp.const 2 μ c)
    (hspec : ∀ z ∈ K.spectrum, z ≠ 0 → z.re ≤ -Δ_RP) {f : Lp ℂ 2 μ}
    (hf : centeredObs μ f ∈ K.domain) (hfc_ne : centeredObs μ f ≠ 0) :
    rpNonNormalityIndex μ K Δ_RP f hf = 1 ↔
      K ⟨centeredObs μ f, hf⟩ = (-Δ_RP : ℂ) • centeredObs μ f := by
  let fc := centeredObs μ f; let ν := (K.realSpectralPVM hK).diag fc
  have hpos_num : 0 < Δ_RP * ‖fc‖ ^ 2 := mul_pos hΔ (sq_pos_of_pos (norm_pos_iff.mpr hfc_ne))
  constructor
  · intro heq1
    have hE_eq : dirichletForm μ K f hf = Δ_RP * ‖fc‖ ^ 2 := by
      rw [rpNonNormalityIndex_def] at heq1
      exact ((div_eq_one_iff_eq fun h0 ↦
        zero_ne_one (by rwa [h0, div_zero] at heq1)).mp heq1).symm
    have hid := integrable_id_diag hK hf
    have hneg : Integrable (fun t : ℝ ↦ -t) ν := hid.neg
    have hsq := (LinearPMap.mem_domain_iff_integrable_sq_realSpectralPVM hK fc).mp hf
    have hint_sub : Integrable (fun t : ℝ ↦ -t - Δ_RP) ν := hneg.sub (integrable_const Δ_RP)
    have hae0 := (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae (by
        filter_upwards [ae_le_neg_diag_centeredObs μ hK hΔ hker hspec f] with t ht
        change 0 ≤ -t - Δ_RP; linarith) hint_sub).mp <| by
      rw [integral_sub hneg (integrable_const Δ_RP), integral_neg, ← re_inner_self_apply_diag hK hf,
        ← dirichletForm_def, integral_const, smul_eq_mul, (K.realSpectralPVM hK).diag_real_univ fc,
        mul_comm, hE_eq, sub_self]
    have hexp := @norm_add_sq ℂ (Lp ℂ 2 μ) _ _ _ (K ⟨fc, hf⟩) ((Δ_RP : ℂ) • fc)
    have hre_in : (⟪K ⟨fc, hf⟩, (Δ_RP : ℂ) • fc⟫_ℂ).re = Δ_RP * (⟪fc, K ⟨fc, hf⟩⟫_ℂ).re := by
      rw [inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, ← inner_conj_symm (K ⟨fc, hf⟩) fc, Complex.conj_re]
    have hsm_sq : ‖(Δ_RP : ℂ) • fc‖ ^ 2 = Δ_RP ^ 2 * ‖fc‖ ^ 2 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hΔ.le, mul_pow]
    have h2 : Integrable (fun t : ℝ ↦ 2 * Δ_RP * t) ν := hid.const_mul (2 * Δ_RP)
    have h12 : Integrable (fun t : ℝ ↦ t ^ 2 + 2 * Δ_RP * t) ν := hsq.add h2
    have hsum_int : (∫ t : ℝ, t ^ 2 ∂ν) + 2 * Δ_RP * (∫ t : ℝ, t ∂ν) + Δ_RP ^ 2 * ‖fc‖ ^ 2 =
        ∫ t : ℝ, (t ^ 2 + 2 * Δ_RP * t + Δ_RP ^ 2) ∂ν := by
      rw [integral_add h12 (integrable_const (Δ_RP ^ 2)), integral_add hsq h2,
        integral_const_mul, integral_const, smul_eq_mul,
        (K.realSpectralPVM hK).diag_real_univ fc]; ring
    have hae_int : (∫ t : ℝ, (t ^ 2 + 2 * Δ_RP * t + Δ_RP ^ 2) ∂ν) = 0 := by
      rw [integral_congr_ae (by
          filter_upwards [hae0] with t ht
          have h0 : -t - Δ_RP = 0 := ht
          change t ^ 2 + 2 * Δ_RP * t + Δ_RP ^ 2 = 0; nlinarith), integral_zero]
    have hsplit : (∫ t : ℝ, t ^ 2 ∂ν) + 2 * Δ_RP * (∫ t : ℝ, t ∂ν) + Δ_RP ^ 2 * ‖fc‖ ^ 2 = 0 :=
      hsum_int.trans hae_int
    simp only [RCLike.re_to_complex] at hexp
    rw [hre_in, hsm_sq, LinearPMap.norm_sq_apply_eq_integral_realSpectralPVM hK ⟨fc, hf⟩,
      re_inner_self_apply_diag hK hf] at hexp
    rw [neg_smul, eq_neg_iff_add_eq_zero]; exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  · intro heig
    have hE : dirichletForm μ K f hf = Δ_RP * ‖fc‖ ^ 2 := by
      rw [dirichletForm_def]; change -(⟪fc, K ⟨fc, hf⟩⟫_ℂ).re = _
      rw [heig, inner_smul_right, Complex.mul_re, Complex.neg_re, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, sub_zero, re_inner_self]; ring
    rw [rpNonNormalityIndex_def, hE, div_self hpos_num.ne']

/-- **Non-self-adjointness certificate (Proposition `prop:nonnormality_bound`, corollary)**:
if `1 < 𝒩(f)`, then `K` cannot be self-adjoint in `L²_μ`. -/
theorem not_isSelfAdjoint_of_one_lt_rpNonNormalityIndex (μ : Measure α) [IsProbabilityMeasure μ]
    {K : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ} {Δ_RP : ℝ} (hΔ : 0 < Δ_RP)
    (hker : ∀ g (hg : g ∈ K.domain), K ⟨g, hg⟩ = 0 → ∃ c : ℂ, g = Lp.const 2 μ c)
    (hspec : ∀ z ∈ K.spectrum, z ≠ 0 → z.re ≤ -Δ_RP) {f : Lp ℂ 2 μ}
    (hf : centeredObs μ f ∈ K.domain) (hgt : 1 < rpNonNormalityIndex μ K Δ_RP f hf) :
    ¬ IsSelfAdjoint K := by
  have hfc_ne : centeredObs μ f ≠ 0 := fun h0 ↦ by
    rw [rpNonNormalityIndex_def, h0, norm_zero, zero_pow two_ne_zero, mul_zero, zero_div] at hgt
    linarith
  exact fun hK ↦
    absurd (prop_nonnormality_bound_le μ hK hΔ hker hspec f hf hfc_ne) (not_le.mpr hgt)

end SpectralBound

section FiniteWitnesses

private abbrev finUnifMeasure (n : ℕ) : Measure (Fin n) := ((n : ℝ≥0∞)⁻¹) • Measure.count
private lemma fin_unif_finite {n : ℕ} : IsFiniteMeasure (finUnifMeasure n) := ⟨by
  cases n with
  | zero => simp [finUnifMeasure]
  | succ m =>
    rw [show finUnifMeasure (m + 1) Set.univ = ((m : ℝ≥0∞) + 1)⁻¹ * ((m : ℝ≥0∞) + 1) by
      simp [finUnifMeasure]]
    rw [ENNReal.inv_mul_cancel (by positivity) (by simp)]
    exact ENNReal.one_lt_top⟩
private lemma fin_unif_prob {n : ℕ} (hn : 0 < n) : IsProbabilityMeasure (finUnifMeasure n) :=
  ⟨by simp [finUnifMeasure, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hn.ne')
    (ENNReal.natCast_ne_top n)]⟩
private lemma fin_unif_singleton_ne_zero {n : ℕ} (i : Fin n) : finUnifMeasure n {i} ≠ 0 := by
  simp [finUnifMeasure, smul_apply, ENNReal.natCast_ne_top n]
private lemma memLp_fin {n : ℕ} (g : Fin n → ℂ) : MemLp g 2 (finUnifMeasure n) :=
  have : IsFiniteMeasure (finUnifMeasure n) := fin_unif_finite
  MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable (∑ i : Fin n, ‖g i‖)
    (Eventually.of_forall fun i ↦ Finset.single_le_sum (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_univ i))
private def mkFinLp {n : ℕ} (g : Fin n → ℂ) : Lp ℂ 2 (finUnifMeasure n) := (memLp_fin g).toLp g
private lemma eq_of_ae_singleton {ι E : Type*} [MeasurableSpace ι]
    {μ : Measure ι} {f g : ι → E} (h : f =ᵐ[μ] g) {i : ι} (hi : μ {i} ≠ 0) : f i = g i :=
  by_contra fun hne ↦ hi (measure_mono_null (fun x hx ↦ by
    simpa [Set.mem_singleton_iff.mp hx] using hne) (ae_iff.mp h))
private lemma mkFinLp_apply {n : ℕ} (g : Fin n → ℂ) (i : Fin n) :
    (mkFinLp g : Fin n → ℂ) i = g i :=
  eq_of_ae_singleton (memLp_fin g).coeFn_toLp (fin_unif_singleton_ne_zero i)
private lemma fin_add_apply {n : ℕ} (f g : Lp ℂ 2 (finUnifMeasure n)) (i : Fin n) :
    (f + g) i = f i + g i := eq_of_ae_singleton (Lp.coeFn_add f g) (fin_unif_singleton_ne_zero i)
private lemma fin_sub_apply {n : ℕ} (f g : Lp ℂ 2 (finUnifMeasure n)) (i : Fin n) :
    (f - g) i = f i - g i := eq_of_ae_singleton (Lp.coeFn_sub f g) (fin_unif_singleton_ne_zero i)
private lemma fin_smul_apply {n : ℕ} (c : ℂ) (f : Lp ℂ 2 (finUnifMeasure n)) (i : Fin n) :
    (c • f) i = c * f i := eq_of_ae_singleton (Lp.coeFn_smul c f) (fin_unif_singleton_ne_zero i)
private lemma fin_zero_apply {n : ℕ} (i : Fin n) : (0 : Lp ℂ 2 (finUnifMeasure n)) i = 0 :=
  eq_of_ae_singleton (Lp.coeFn_zero ℂ 2 (finUnifMeasure n)) (fin_unif_singleton_ne_zero i)
private lemma fin_const_apply {n : ℕ} [IsFiniteMeasure (finUnifMeasure n)] (c : ℂ) (i : Fin n) :
    (Lp.const 2 (finUnifMeasure n) c : Fin n → ℂ) i = c :=
  eq_of_ae_singleton (Lp.coeFn_const 2 (finUnifMeasure n) c) (fin_unif_singleton_ne_zero i)
private lemma finMatCLM_ext {n : ℕ} {f g : Lp ℂ 2 (finUnifMeasure n)}
    (h : ∀ i : Fin n, f i = g i) : f = g := Lp.ext (ae_of_all _ h)

private lemma inner_fin_uniform {n : ℕ} (f g : Lp ℂ 2 (finUnifMeasure n)) :
    ⟪f, g⟫_ℂ = (n : ℂ)⁻¹ * ∑ i : Fin n, starRingEnd ℂ (f i) * g i := by
  have : IsFiniteMeasure (finUnifMeasure n) := fin_unif_finite
  rw [L2.inner_def, MeasureTheory.integral_fintype (L2.integrable_inner f g)]
  simp only [finUnifMeasure, smul_eq_mul, Measure.real_def, smul_apply, Measure.count_singleton,
    mul_one, ENNReal.toReal_inv, ENNReal.toReal_natCast, RCLike.inner_apply, Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_natCast, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring
private lemma norm_sq_fin_uniform {n : ℕ} (f : Lp ℂ 2 (finUnifMeasure n)) :
    ‖f‖ ^ 2 = (n : ℝ)⁻¹ * ∑ i : Fin n, ‖f i‖ ^ 2 := by
  rw [← re_inner_self f, inner_fin_uniform f f, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
  simp only [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
private lemma l2Mean_fin_uniform {n : ℕ} [IsProbabilityMeasure (finUnifMeasure n)]
    (f : Lp ℂ 2 (finUnifMeasure n)) :
    l2Mean (finUnifMeasure n) f = (n : ℂ)⁻¹ * ∑ i : Fin n, f i := by
  rw [l2Mean_apply, MeasureTheory.integral_fintype ((Lp.memLp f).integrable one_le_two)]
  simp [finUnifMeasure, smul_eq_mul, Measure.real_def, smul_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Complex.real_smul, Finset.mul_sum]

private def finMatCLM {n : ℕ} (_ : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ) :
    Lp ℂ 2 (finUnifMeasure n) →L[ℂ] Lp ℂ 2 (finUnifMeasure n) :=
  let L : Lp ℂ 2 (finUnifMeasure n) →ₗ[ℂ] Lp ℂ 2 (finUnifMeasure n) := {
    toFun := fun f ↦ mkFinLp (Matrix.mulVec A (fun i ↦ f i))
    map_add' := fun f g ↦ finMatCLM_ext fun i ↦ by
      simp only [mkFinLp_apply, fin_add_apply, Matrix.mulVec, dotProduct, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ mul_add (A i j) (f j) (g j)
    map_smul' := fun c f ↦ finMatCLM_ext fun i ↦ by
      simp only [RingHom.id_apply, mkFinLp_apply, fin_smul_apply, Matrix.mulVec, dotProduct,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring }
  L.mkContinuous √(∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2) fun f ↦ by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity), norm_sq_fin_uniform (L f), norm_sq_fin_uniform f]
    have hpt (i : Fin n) : ‖(L f) i‖ ^ 2 ≤
        (∑ j : Fin n, ‖A i j‖ ^ 2) * (∑ j : Fin n, ‖f j‖ ^ 2) := by
      change ‖mkFinLp (Matrix.mulVec A (fun j ↦ f j)) i‖ ^ 2 ≤ _; rw [mkFinLp_apply]
      have htri : ‖∑ j : Fin n, A i j * f j‖ ≤ ∑ j : Fin n, ‖A i j‖ * ‖f j‖ := by
        simpa only [norm_mul] using norm_sum_le Finset.univ (fun j ↦ A i j * f j)
      exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖A i j‖) (fun j ↦ ‖f j‖))
    calc (n : ℝ)⁻¹ * ∑ i : Fin n, ‖L f i‖ ^ 2
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (∑ j : Fin n, ‖A i j‖ ^ 2) * (∑ j : Fin n, ‖f j‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hpt i) (by positivity)
      _ = (∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2) * ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖f j‖ ^ 2) := by
          rw [← Finset.sum_mul]; ring
private lemma finMatCLM_apply {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ)
    (f : Lp ℂ 2 (finUnifMeasure n)) (i : Fin n) :
    finMatCLM hn A f i = (Matrix.mulVec A (fun j ↦ f j)) i := mkFinLp_apply _ i
private lemma isUnit_sub_finMatCLM {n : ℕ} (hn : 0 < n) (z : ℂ) (M S : Matrix (Fin n) (Fin n) ℂ)
    (hL : S * (z • 1 - M) = 1) (hR : (z • 1 - M) * S = 1) :
    IsUnit (algebraMap ℂ _ z - finMatCLM hn M) := by
  rw [isUnit_iff_exists]
  refine ⟨finMatCLM hn S, ?_, ?_⟩ <;> ext1 f <;> apply finMatCLM_ext <;> intro i
  · change (z • finMatCLM hn S f - finMatCLM hn M (finMatCLM hn S f)) i = f i
    rw [fin_sub_apply, fin_smul_apply, finMatCLM_apply, finMatCLM_apply,
      show (fun j ↦ finMatCLM hn S f j) = Matrix.mulVec S (fun j ↦ f j) from
        funext fun j ↦ finMatCLM_apply hn S f j]
    simpa [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.mulVec_mulVec] using congrFun (congrArg
      (fun X : Matrix (Fin n) (Fin n) ℂ ↦ Matrix.mulVec X fun j ↦ f j) hR) i
  · change (finMatCLM hn S ((z • 1 - finMatCLM hn M) f)) i = f i
    rw [finMatCLM_apply, show (fun j ↦ ((z • 1 - finMatCLM hn M) f) j) =
        Matrix.mulVec (z • 1 - M) (fun j ↦ f j) from funext fun j ↦ by
      change (z • f - finMatCLM hn M f) j = _
      rw [fin_sub_apply, fin_smul_apply, finMatCLM_apply]; simp [Matrix.sub_mulVec,
        Matrix.smul_mulVec]]
    simpa [Matrix.mulVec_mulVec] using congrFun (congrArg
      (fun X : Matrix (Fin n) (Fin n) ℂ ↦ Matrix.mulVec X fun j ↦ f j) hL) i
private lemma isSelfAdjoint_finMatCLM {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) : IsSelfAdjoint (finMatCLM hn A) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℂ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_fin_uniform, inner_fin_uniform]; congr 1
  have h1 (i : Fin n) : starRingEnd ℂ (finMatCLM hn A u i) * v i =
      ∑ j : Fin n, starRingEnd ℂ (u j) * (A j i * v i) := by
    rw [finMatCLM_apply]; simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← hA.apply j i, RCLike.star_def]; ring
  simp_rw [h1]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_sum]; congr 1; rw [finMatCLM_apply]; simp [Matrix.mulVec, dotProduct]
private lemma fin_mulVec_eq_zero {n : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℂ)
    {g : Lp ℂ 2 (finUnifMeasure n)}
    (hg : (finMatCLM hn M).toLinearMap.toPMap ⊤ ⟨g, trivial⟩ = 0) (i : Fin n) :
    (Matrix.mulVec M (fun j ↦ g j)) i = 0 := by
  rw [← finMatCLM_apply hn M g i, show finMatCLM hn M g = 0 from hg, fin_zero_apply]
private lemma fin_centered_mkFinLp {n : ℕ} [IsProbabilityMeasure (finUnifMeasure n)]
    (v : Fin n → ℂ) (hv : ∑ i : Fin n, v i = 0) :
    centeredObs (finUnifMeasure n) (mkFinLp v) = mkFinLp v := by
  have hm : l2Mean (finUnifMeasure n) (mkFinLp v) = 0 := by
    rw [l2Mean_fin_uniform]; simp_rw [mkFinLp_apply]; rw [hv, mul_zero]
  rw [centeredObs_def, centeringProj_apply, hm]; simp

/-- **Self-adjoint witness on `Fin 2`**: attains `𝒩(f) = 1` on `f^c ≠ 0` with `ℰ(f, f) > 0`. -/
theorem exists_selfAdjoint_fin2_witness :
    ∃ (μ : Measure (Fin 2)) (_ : IsProbabilityMeasure μ) (K : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ)
      (Δ : ℝ) (f : Lp ℂ 2 μ) (hf : centeredObs μ f ∈ K.domain),
      IsSelfAdjoint K ∧ 0 < Δ ∧
      (∀ g (hg : g ∈ K.domain), K ⟨g, hg⟩ = 0 → ∃ c : ℂ, g = Lp.const 2 μ c) ∧
      (∀ z ∈ K.spectrum, z ≠ 0 → z.re ≤ -Δ) ∧
      centeredObs μ f ≠ 0 ∧ 0 < dirichletForm μ K f hf ∧ rpNonNormalityIndex μ K Δ f hf = 1 := by
  let μ := finUnifMeasure 2; have : IsProbabilityMeasure μ := fin_unif_prob (by norm_num)
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![-1, 1], ![1, -1]]
  let T := finMatCLM (by norm_num) M; let K : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ := T.toLinearMap.toPMap ⊤
  have hK : IsSelfAdjoint K := LinearPMap.isSelfAdjoint_toPMap_top
    (isSelfAdjoint_finMatCLM _ (by ext i j; fin_cases i <;> fin_cases j <;> simp [M]))
  have hker : ∀ g (hg : g ∈ K.domain), K ⟨g, hg⟩ = 0 → ∃ c : ℂ, g = Lp.const 2 μ c := by
    intro g _ hg0; have h0 := fin_mulVec_eq_zero (by norm_num) M hg0 0
    simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0
    refine ⟨g 0, finMatCLM_ext fun i ↦ ?_⟩; rw [fin_const_apply]
    fin_cases i <;> simp [show g 1 = g 0 by linear_combination h0]
  have hspec : ∀ z ∈ K.spectrum, z ≠ 0 → z.re ≤ -(2 : ℝ) := by
    intro z hz hzne; rw [ContinuousLinearMap.spectrum_toPMap_top, spectrum.mem_iff] at hz
    by_cases hz2 : z = -2; · rw [hz2]; norm_num
    exfalso; apply hz; have hz2' : z + 2 ≠ 0 := fun h ↦ hz2 (eq_neg_of_add_eq_zero_left h)
    let P0 : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • Matrix.of ![![1, 1], ![1, 1]]
    refine isUnit_sub_finMatCLM (by norm_num) z M (z⁻¹ • P0 + (z + 2)⁻¹ • (1 - P0)) ?_ ?_ <;>
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [P0, M, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [hzne, hz2'] <;> ring
  let f : Lp ℂ 2 μ := mkFinLp ![1, -1]
  have hfc : centeredObs μ f = f := fin_centered_mkFinLp _ (by simp [Fin.sum_univ_two])
  have hfc_ne : centeredObs μ f ≠ 0 := fun h0 ↦ by
    rw [hfc] at h0; have hz0 := congrArg (fun x : Lp ℂ 2 μ ↦ x 0) h0
    rw [mkFinLp_apply, fin_zero_apply] at hz0; norm_num at hz0
  have heig : K ⟨centeredObs μ f, trivial⟩ = (-(2 : ℝ) : ℂ) • centeredObs μ f := by
    change T (centeredObs μ f) = _; rw [hfc]; apply finMatCLM_ext; intro i
    rw [fin_smul_apply, finMatCLM_apply]
    dsimp only [f]
    fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mkFinLp_apply] <;>
      norm_num
  have hdir_pos : 0 < dirichletForm μ K f trivial := lt_of_lt_of_le
    (mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hfc_ne)))
    (prop_nonnormality_bound_dirichlet_ge μ hK (by norm_num) hker hspec f trivial)
  exact ⟨μ, inferInstance, K, 2, f, trivial, hK, by norm_num, hker, hspec, hfc_ne, hdir_pos,
    (prop_nonnormality_bound_eq_one_iff μ hK (by norm_num) hker hspec trivial hfc_ne).mpr heig⟩

/-- **Non-self-adjoint witness on `Fin 3` (`𝒩(f) = 7 / 6 > 1`)**, certifying `¬ IsSelfAdjoint K`. -/
theorem exists_nonSelfAdjoint_fin3_witness :
    ∃ (μ : Measure (Fin 3)) (_ : IsProbabilityMeasure μ) (K : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ)
      (f : Lp ℂ 2 μ) (hf : centeredObs μ f ∈ K.domain),
      (∀ g (hg : g ∈ K.domain), K ⟨g, hg⟩ = 0 → ∃ c : ℂ, g = Lp.const 2 μ c) ∧
      (∀ z ∈ K.spectrum, z ≠ 0 → z.re ≤ -1) ∧
      rpNonNormalityIndex μ K 1 f hf = 7 / 6 ∧
      1 < rpNonNormalityIndex μ K 1 f hf ∧ ¬ IsSelfAdjoint K := by
  let μ := finUnifMeasure 3; have : IsProbabilityMeasure μ := fin_unif_prob (by norm_num)
  let M : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of
    ![![-2 / 3, 1 / 3, 1 / 3], ![1, -2, 1], ![-1 / 3, 5 / 3, -4 / 3]]
  let T := finMatCLM (by norm_num) M; let K : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ := T.toLinearMap.toPMap ⊤
  have hker : ∀ g (hg : g ∈ K.domain), K ⟨g, hg⟩ = 0 → ∃ c : ℂ, g = Lp.const 2 μ c := by
    intro g _ hg0; have e0 := fin_mulVec_eq_zero (by norm_num) M hg0 0
    have e1 := fin_mulVec_eq_zero (by norm_num) M hg0 1
    simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e0 e1
    have hg1 : g 1 = g 0 := by linear_combination e0 - e1 / 3
    refine ⟨g 0, finMatCLM_ext fun i ↦ ?_⟩; rw [fin_const_apply]
    fin_cases i <;> simp [hg1, show g 2 = g 0 by linear_combination e1 + 2 * hg1]
  have hspec : ∀ z ∈ K.spectrum, z ≠ 0 → z.re ≤ -1 := by
    intro z hz hzne; rw [ContinuousLinearMap.spectrum_toPMap_top, spectrum.mem_iff] at hz
    by_cases hz1 : z = -1; · rw [hz1]; norm_num
    by_cases hz3 : z = -3; · rw [hz3]; norm_num
    exfalso; apply hz; have hz1' : z + 1 ≠ 0 := fun h ↦ hz1 (eq_neg_of_add_eq_zero_left h)
    have hz3' : z + 3 ≠ 0 := fun h ↦ hz3 (eq_neg_of_add_eq_zero_left h)
    let P0 : Matrix (Fin 3) (Fin 3) ℂ :=
      (1 / 3 : ℂ) • Matrix.of ![![1, 1, 1], ![1, 1, 1], ![1, 1, 1]]
    refine isUnit_sub_finMatCLM (by norm_num) z M
        (z⁻¹ • P0 + ((z + 1) * (z + 3))⁻¹ • ((z + 4) • (1 - P0) + M)) ?_ ?_ <;>
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [P0, M, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp [hzne, hz1', hz3'] <;>
          ring
  let f : Lp ℂ 2 μ := mkFinLp ![3, -1, -2]
  have hf_dom : centeredObs μ f ∈ K.domain := trivial
  have hfc : centeredObs μ f = f := fin_centered_mkFinLp _ (by simp [Fin.sum_univ_three]; norm_num)
  have hvar : ‖centeredObs μ f‖ ^ 2 = 14 / 3 := by
    rw [hfc, norm_sq_fin_uniform, Fin.sum_univ_three]
    dsimp only [f]
    simp [mkFinLp_apply]; norm_num
  have hdir : dirichletForm μ K f hf_dom = 4 := by
    rw [dirichletForm_def]; change -(⟪centeredObs μ f, T (centeredObs μ f)⟫_ℂ).re = 4
    rw [hfc, inner_fin_uniform, Fin.sum_univ_three]
    have hTi (i : Fin 3) : T f i = (![-3, 3, 0] : Fin 3 → ℂ) i := by
      rw [finMatCLM_apply]
      dsimp only [f]
      fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mkFinLp_apply] <;>
        norm_num
    rw [hTi 0, hTi 1, hTi 2]
    dsimp only [f]
    simp [mkFinLp_apply]; norm_num
  have hrp : rpNonNormalityIndex μ K 1 f hf_dom = 7 / 6 := by
    rw [rpNonNormalityIndex_def, hvar, hdir]; norm_num
  exact ⟨μ, inferInstance, K, f, hf_dom, hker, hspec, hrp, by rw [hrp]; norm_num,
    not_isSelfAdjoint_of_one_lt_rpNonNormalityIndex μ one_pos hker hspec hf_dom
      (by rw [hrp]; norm_num)⟩

end FiniteWitnesses

end Papers.arxiv_2609_02614

end
