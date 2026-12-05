module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weinan Wang, "Formalization of the Galerkin
   Construction for the Two-Dimensional Navier--Stokes Equations in Lean", arXiv:2609.33033,
   https://arxiv.org/abs/2609.33033. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Papers.arxiv_2609_33033.TransportClosures
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Two-Dimensional Ladyzhenskaya Estimate, Convection Form, Poincaré Inequality, and Non-Vacuity

This module formalizes in Lean with standard Lean axioms the two-dimensional analytic estimates on
an axis-aligned rectangle $Q = [a_1, b_1] \times [a_2, b_2] \subset \mathbb{R}^2$: Ladyzhenskaya's
$L^4$ interpolation inequality and continuous realization map $R_Q : V_Q \to L^4(Q; \mathbb{R}^2)$,
space--time Bochner $L^2(I; L^4(Q))$ interpolation, the bounded skew-symmetric trilinear convection
form $b_Q$ and its diagonal dual estimate, the rectangular Poincaré inequality and forcing
absorption estimate, and a smooth stream-function non-vacuity construction producing nontrivial
compactly supported solenoidal core fields inside any nonempty open subset of $Q^\circ$.

## Main declarations

- `Papers.arxiv_2609_33033.BoxL4Vec`, `Papers.arxiv_2609_33033.boxLadyzhenskayaConst`,
  `Papers.arxiv_2609_33033.boxL4Map`, `Papers.arxiv_2609_33033.ae_boxL4Map_eq_boxVelocityProj`,
  `Papers.arxiv_2609_33033.norm_boxL4Map_sq_le`: ambient $L^4(Q; \mathbb{R}^2)$ space, continuous
  linear realization $R_Q : V_Q \to L^4(Q; \mathbb{R}^2)$ agreeing almost everywhere with $J_Q$,
  and Ladyzhenskaya's inequality $\|R_Q u\|_{L^4}^2 \le C_L \|J_Q u\|_{H_Q} \|G_Q u\|_{L^2}$.
- `Papers.arxiv_2609_33033.norm_compLp_boxL4Map_sq_le_mul_grad`,
  `Papers.arxiv_2609_33033.norm_compLp_boxL4Map_sq_le`,
  `Papers.arxiv_2609_33033.norm_compLp_boxL4Map_restrict_sq_le`: space--time Bochner
  $L^2(I; L^4(Q))$ interpolation estimates.
- `Papers.arxiv_2609_33033.boxConvectionConst`, `Papers.arxiv_2609_33033.boxConvectionForm`,
  `Papers.arxiv_2609_33033.boxConvectionForm_apply`,
  `Papers.arxiv_2609_33033.boxConvectionForm_eq_integral_inner`,
  `Papers.arxiv_2609_33033.abs_boxConvectionForm_le`,
  `Papers.arxiv_2609_33033.boxConvectionForm_skew`,
  `Papers.arxiv_2609_33033.norm_boxConvectionForm_diag_le`,
  `Papers.arxiv_2609_33033.exists_box_ladyzhenskaya_convection`: bounded trilinear convection form
  $b_Q$, core agreement, $L^4$--$L^2$--$L^4$ Hölder bound, skew-symmetry, diagonal $V_Q'$ bound,
  and packaged existential summary.
- `Papers.arxiv_2609_33033.boxPoincareConst`,
  `Papers.arxiv_2609_33033.norm_boxVelocityProj_le_poincare`,
  `Papers.arxiv_2609_33033.norm_boxEnergySpace_le_of_poincare`,
  `Papers.arxiv_2609_33033.two_mul_dual_apply_le_of_poincare`,
  `Papers.arxiv_2609_33033.exists_box_poincare`: Poincaré inequality on $V_Q$, graph-gradient
  equivalence bound, and Young absorption of dual forcing functionals.
- `Papers.arxiv_2609_33033.exists_nonzero_solenoidal_core_supported_in_open`,
  `Papers.arxiv_2609_33033.exists_ne_zero_boxEnergySpace`: smooth stream-function solenoidal core
  non-vacuity engine on open subsets of $Q^\circ$ and nontriviality of $V_Q$, $H_Q$, and $R_Q(V_Q)$
  on nondegenerate rectangles.

## Source correspondence

- `main.tex` (`arXiv:2609.33033`, Section 5.2, lines 928–1044):
  Propositions 5.4 (`prop:box-ladyzhenskaya-convection`, `eq:box-ladyzhenskaya`,
  `eq:box-integral-convection`, `eq:box-l4-convection-bound`, `eq:box-convection-skew`,
  `eq:box-diagonal-dual`) and 5.5 (`prop:box-poincare`, `eq:box-poincare`, `eq:box-graph-gradient`,
  `eq:box-forcing-absorption`), together with space--time $L^2(I; L^4(Q))$ interpolation in
  Section 7.2 (lines 1861–1870).

## Formalization Notes

None.
-/

public section

open scoped ContDiff ENNReal InnerProductSpace NNReal Topology
open MeasureTheory Set

namespace Papers.arxiv_2609_33033

/-! ### 1. Ambient $L^4(Q; \mathbb{R}^2)$ Space and Core-Span Representation -/

-- `(1 : ℝ≥0∞) ≤ 4`, kept local for $L^4$ normed space instances on `BoxL4Vec`.
local instance instFactOneLeFourLadyzhenskaya : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Ambient $L^4(Q; \mathbb{R}^2)$ vector field space on `boxIcc a b`. -/
abbrev BoxL4Vec (a b : Fin 2 → ℝ) : Type := Lp (EuclVec 2) 4 (boxMeasure a b)

/-- Canonical element of `boxEnergySpace a b` associated to a solenoidal core pair $(u, Du)$. -/
@[expose] noncomputable def IsBoxSolenoidalCore.toEnergySpace {d : ℕ} {a b : Fin d → ℝ}
    {u : EuclVec d → EuclVec d} {Du : EuclVec d → EuclMat d}
    (h : IsBoxSolenoidalCore a b u Du) : boxEnergySpace a b :=
  ⟨WithLp.toLp 2 (h.memLp_vel.toLp u, h.memLp_grad.toLp Du), by
    rw [boxEnergySpace_def]
    exact Submodule.le_topologicalClosure _
      (Submodule.subset_span (by rw [boxGraphCoreSet_def]; exact ⟨u, Du, h, rfl⟩))⟩

theorem coe_boxVelocityProj_toEnergySpace {d : ℕ} {a b : Fin d → ℝ}
    {u : EuclVec d → EuclVec d} {Du : EuclVec d → EuclMat d}
    (h : IsBoxSolenoidalCore a b u Du) :
    (boxVelocityProj a b h.toEnergySpace : BoxL2Vec a b) = h.memLp_vel.toLp u := by rfl

theorem boxGradProj_toEnergySpace {d : ℕ} {a b : Fin d → ℝ}
    {u : EuclVec d → EuclVec d} {Du : EuclVec d → EuclMat d}
    (h : IsBoxSolenoidalCore a b u Du) :
    boxGradProj a b h.toEnergySpace = h.memLp_grad.toLp Du := by rfl

/-- Almost-everywhere evaluation of $J_Q$ on `h.toEnergySpace`. -/
theorem ae_boxVelocityProj_toEnergySpace {d : ℕ} {a b : Fin d → ℝ}
    {u : EuclVec d → EuclVec d} {Du : EuclVec d → EuclMat d}
    (h : IsBoxSolenoidalCore a b u Du) :
    ∀ᵐ x ∂(boxMeasure a b), (boxVelocityProj a b h.toEnergySpace : BoxL2Vec a b) x = u x := by
  exact h.memLp_vel.coeFn_toLp

/-- Almost-everywhere evaluation of $G_Q$ on `h.toEnergySpace`. -/
theorem ae_boxGradProj_toEnergySpace {d : ℕ} {a b : Fin d → ℝ}
    {u : EuclVec d → EuclVec d} {Du : EuclVec d → EuclMat d}
    (h : IsBoxSolenoidalCore a b u Du) :
    ∀ᵐ x ∂(boxMeasure a b), boxGradProj a b h.toEnergySpace x = Du x := by
  exact h.memLp_grad.coeFn_toLp

private theorem ae_mem_boxInterior {d : ℕ} (a b : Fin d → ℝ) :
    ∀ᵐ x ∂(boxMeasure a b), x ∈ boxInterior a b := by
  rw [ae_iff, boxMeasure_def, Measure.restrict_apply' (measurableSet_boxIcc a b)]
  have hdiff : {x : EuclVec d | x ∉ boxInterior a b} ∩ boxIcc a b =
      boxIcc a b \ boxInterior a b := by ext x; simp [and_comm]
  rw [hdiff]
  exact volume_boxIcc_diff_boxInterior a b

private theorem isBoxSolenoidalCore_zero {d : ℕ} (a b : Fin d → ℝ) :
    IsBoxSolenoidalCore a b 0 0 := by
  rw [isBoxSolenoidalCore_iff]
  refine ⟨contDiff_const, HasCompactSupport.zero, by simp, ?_, fun _ _ ↦ rfl, ?_,
    MemLp.zero, MemLp.zero⟩
  · intro x _
    have h0 : fderiv ℝ (0 : EuclVec d → EuclVec d) x = 0 := fderiv_const_apply 0
    rw [Pi.zero_apply, h0, ← jacobianMatrixCLM_apply, map_zero]
  · intro x _
    rw [Pi.zero_apply, ← matrixTraceCLM_apply, map_zero]

private theorem isBoxSolenoidalCore_add {d : ℕ} {a b : Fin d → ℝ}
    {u₁ u₂ : EuclVec d → EuclVec d} {Du₁ Du₂ : EuclVec d → EuclMat d}
    (h₁ : IsBoxSolenoidalCore a b u₁ Du₁) (h₂ : IsBoxSolenoidalCore a b u₂ Du₂) :
    IsBoxSolenoidalCore a b (u₁ + u₂) (Du₁ + Du₂) := by
  obtain ⟨hc₁, hcs₁, hts₁, hJ₁, hf₁, htr₁, hvel₁, hgrad₁⟩ := isBoxSolenoidalCore_iff.mp h₁
  obtain ⟨hc₂, hcs₂, hts₂, hJ₂, hf₂, htr₂, hvel₂, hgrad₂⟩ := isBoxSolenoidalCore_iff.mp h₂
  rw [isBoxSolenoidalCore_iff]
  refine ⟨hc₁.add hc₂, hcs₁.add hcs₂, ?_, ?_, fun x hx ↦ by simp [hf₁ x hx, hf₂ x hx], ?_,
    hvel₁.add hvel₂, hgrad₁.add hgrad₂⟩
  · exact closure_minimal ((Function.support_add u₁ u₂).trans
      (Set.union_subset ((subset_tsupport u₁).trans hts₁) ((subset_tsupport u₂).trans hts₂)))
      (isClosed_boxIcc a b)
  · intro x hx
    rw [← jacobianMatrixCLM_apply, fderiv_add (hc₁.differentiable one_ne_zero x)
      (hc₂.differentiable one_ne_zero x), map_add, jacobianMatrixCLM_apply, jacobianMatrixCLM_apply,
      hJ₁ x hx, hJ₂ x hx, Pi.add_apply]
  · intro x hx
    rw [Pi.add_apply, ← matrixTraceCLM_apply, map_add, matrixTraceCLM_apply, matrixTraceCLM_apply,
      htr₁ x hx, htr₂ x hx, add_zero]

private theorem isBoxSolenoidalCore_smul {d : ℕ} {a b : Fin d → ℝ} (c : ℝ)
    {u : EuclVec d → EuclVec d} {Du : EuclVec d → EuclMat d}
    (h : IsBoxSolenoidalCore a b u Du) :
    IsBoxSolenoidalCore a b (c • u) (c • Du) := by
  obtain ⟨hc, hcs, hts, hJ, hface, htr, hvel, hgrad⟩ := isBoxSolenoidalCore_iff.mp h
  rw [isBoxSolenoidalCore_iff]
  refine ⟨hc.const_smul c, hcs.smul_left, ?_, ?_, fun x hx ↦ by simp [hface x hx], ?_,
    hvel.const_smul c, hgrad.const_smul c⟩
  · refine closure_minimal (fun x hx ↦ ?_) (isClosed_boxIcc a b)
    exact hts (subset_tsupport u fun h0 ↦ hx (by simp [h0]))
  · intro x hx
    rw [← jacobianMatrixCLM_apply, fderiv_const_smul (hc.differentiable one_ne_zero x),
      map_smul, jacobianMatrixCLM_apply, hJ x hx, Pi.smul_apply]
  · intro x hx
    rw [Pi.smul_apply, ← matrixTraceCLM_apply, map_smul, matrixTraceCLM_apply, htr x hx, smul_zero]

private theorem exists_core_rep_of_mem_span {d : ℕ} {a b : Fin d → ℝ}
    {p : BoxL2Graph a b} (hp : p ∈ Submodule.span ℝ (boxGraphCoreSet a b)) :
    ∃ (u : EuclVec d → EuclVec d) (Du : EuclVec d → EuclMat d)
      (h : IsBoxSolenoidalCore a b u Du),
      WithLp.toLp 2 (h.memLp_vel.toLp u, h.memLp_grad.toLp Du) = p := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
  · intro q hq; rwa [boxGraphCoreSet_def] at hq
  · refine ⟨0, 0, isBoxSolenoidalCore_zero a b, ?_⟩
    apply (WithLp.prodContinuousLinearEquiv 2 ℝ (BoxL2Vec a b) (BoxL2Mat a b)).injective
    ext1 <;> simp
  · rintro p₁ p₂ _ _ ⟨u₁, Du₁, h₁, rfl⟩ ⟨u₂, Du₂, h₂, rfl⟩
    refine ⟨u₁ + u₂, Du₁ + Du₂, isBoxSolenoidalCore_add h₁ h₂, ?_⟩
    apply (WithLp.prodContinuousLinearEquiv 2 ℝ (BoxL2Vec a b) (BoxL2Mat a b)).injective
    ext1
    · exact MemLp.toLp_add h₁.memLp_vel h₂.memLp_vel
    · exact MemLp.toLp_add h₁.memLp_grad h₂.memLp_grad
  · rintro c p₁ _ ⟨u₁, Du₁, h₁, rfl⟩
    refine ⟨c • u₁, c • Du₁, isBoxSolenoidalCore_smul c h₁, ?_⟩
    apply (WithLp.prodContinuousLinearEquiv 2 ℝ (BoxL2Vec a b) (BoxL2Mat a b)).injective
    ext1
    · exact MemLp.toLp_const_smul c h₁.memLp_vel
    · exact MemLp.toLp_const_smul c h₁.memLp_grad

private noncomputable def boxCoreSpanInclusion {d : ℕ} (a b : Fin d → ℝ) :
    Submodule.span ℝ (boxGraphCoreSet a b) →ₗ[ℝ] boxEnergySpace a b :=
  Submodule.inclusion (by rw [boxEnergySpace_def]; exact Submodule.le_topologicalClosure _)

private theorem denseRange_boxCoreSpanInclusion {d : ℕ} (a b : Fin d → ℝ) :
    DenseRange (boxCoreSpanInclusion a b) := by
  rw [Metric.denseRange_iff]
  intro v ε hε
  have hv : (v : BoxL2Graph a b) ∈
      closure ((Submodule.span ℝ (boxGraphCoreSet a b) :
        Submodule ℝ (BoxL2Graph a b)) : Set (BoxL2Graph a b)) := by
    rw [← Submodule.topologicalClosure_coe, ← boxEnergySpace_def]; exact v.2
  obtain ⟨p, hp, hdist⟩ := Metric.mem_closure_iff.mp hv ε hε
  exact ⟨⟨p, hp⟩, by simpa [Subtype.dist_eq, dist_comm, boxCoreSpanInclusion] using hdist⟩

private noncomputable def boxL4ToL2CLM (a b : Fin 2 → ℝ) : BoxL4Vec a b →L[ℝ] BoxL2Vec a b :=
  let μ := boxMeasure a b
  let C : ℝ := ((μ Set.univ) ^ (1 / (2 : ℝ) - 1 / (4 : ℝ))).toReal
  LinearMap.mkContinuous
    { toFun := fun f ↦ ((Lp.memLp f).mono_exponent (by norm_num)).toLp f
      map_add' := fun f g ↦ by
        apply Lp.ext
        have hf : MemLp f 2 μ := (Lp.memLp f).mono_exponent (by norm_num)
        have hg : MemLp g 2 μ := (Lp.memLp g).mono_exponent (by norm_num)
        have hfg : MemLp ⇑(f + g) 2 μ := (Lp.memLp (f + g)).mono_exponent (by norm_num)
        filter_upwards [hfg.coeFn_toLp, Lp.coeFn_add f g,
          Lp.coeFn_add (hf.toLp f) (hg.toLp g), hf.coeFn_toLp, hg.coeFn_toLp] with
          x h1 h2 h3 h4 h5
        rw [h1, h2, h3, Pi.add_apply, Pi.add_apply, h4, h5]
      map_smul' := fun c f ↦ by
        apply Lp.ext
        have hf : MemLp f 2 μ := (Lp.memLp f).mono_exponent (by norm_num)
        have hcf : MemLp ⇑(c • f) 2 μ := (Lp.memLp (c • f)).mono_exponent (by norm_num)
        filter_upwards [hcf.coeFn_toLp, Lp.coeFn_smul c f,
          Lp.coeFn_smul c (hf.toLp f), hf.coeFn_toLp] with x h1 h2 h3 h4
        simp only [RingHom.id_apply] at h1 ⊢
        rw [h1, h2, h3, Pi.smul_apply, Pi.smul_apply, h4] }
    C
    (fun f ↦ by
      have hf : MemLp f 2 μ := (Lp.memLp f).mono_exponent (by norm_num)
      change ‖hf.toLp f‖ ≤ C * ‖f‖
      rw [Lp.norm_toLp]
      have hle : eLpNorm f 2 μ ≤ eLpNorm f 4 μ * (μ Set.univ) ^ (1 / (2 : ℝ) - 1 / (4 : ℝ)) := by
        simpa using (eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos
          (f := f) (μ := μ) (p := 2) (q := 4) (by norm_num) (by norm_num))
      have hfin_μ : (μ Set.univ) ^ (1 / (2 : ℝ) - 1 / (4 : ℝ)) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ Set.univ)
      have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) hfin_μ) hle
      rw [ENNReal.toReal_mul] at hreal
      exact hreal.trans_eq (mul_comm _ _))

private theorem coeFn_boxL4ToL2CLM (a b : Fin 2 → ℝ) (f : BoxL4Vec a b) :
    ∀ᵐ x ∂(boxMeasure a b), boxL4ToL2CLM a b f x = f x :=
  ((Lp.memLp f).mono_exponent (by norm_num)).coeFn_toLp

/-! ### 2. Two-Dimensional Ladyzhenskaya Inequality and $L^4$ Realization Map $R_Q$ -/

/-- Dimension-2 Gagliardo--Nirenberg--Sobolev Ladyzhenskaya constant $C_L \ge 0$ on $\mathbb{R}^2$.
-/
@[expose] noncomputable def boxLadyzhenskayaConst : ℝ :=
  2 * (MeasureTheory.SNormLESNormFDerivOfEqConst ℝ (volume : Measure (EuclVec 2)) 1 : ℝ)

/-- Definitional unfolding of `boxLadyzhenskayaConst`. -/
theorem boxLadyzhenskayaConst_def :
    boxLadyzhenskayaConst =
      2 * (MeasureTheory.SNormLESNormFDerivOfEqConst ℝ (volume : Measure (EuclVec 2)) 1 : ℝ) := by
  rfl

/-- The Ladyzhenskaya constant `boxLadyzhenskayaConst` is nonnegative. -/
theorem boxLadyzhenskayaConst_nonneg : 0 ≤ boxLadyzhenskayaConst := by
  exact mul_nonneg zero_le_two (NNReal.coe_nonneg _)

private theorem norm_fderiv_inner_self_le {d : ℕ} {u : EuclVec d → EuclVec d}
    (hu : ContDiff ℝ 1 u) (x : EuclVec d) :
    ‖fderiv ℝ (fun y ↦ ⟪u y, u y⟫_ℝ) x‖ ≤ 2 * ‖u x‖ * ‖fderiv ℝ u x‖ := by
  have hdiff : HasFDerivAt u (fderiv ℝ u x) x := (hu.differentiable one_ne_zero x).hasFDerivAt
  have hq : HasFDerivAt (fun y ↦ ⟪u y, u y⟫_ℝ)
      ((innerSL ℝ (u x)).comp (fderiv ℝ u x) + (innerSL ℝ (u x)).comp (fderiv ℝ u x)) x := by
    refine (hdiff.inner ℝ hdiff).congr_fderiv ?_
    ext z
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, innerSL_apply_apply, real_inner_comm]
  rw [hq.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
  simp only [add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    Real.norm_eq_abs, ← two_mul, abs_mul, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]
  calc
    2 * |⟪u x, fderiv ℝ u x z⟫_ℝ| ≤ 2 * (‖u x‖ * ‖fderiv ℝ u x z‖) := by
          gcongr; exact abs_real_inner_le_norm _ _
    _ ≤ 2 * (‖u x‖ * (‖fderiv ℝ u x‖ * ‖z‖)) := by
          gcongr; exact (fderiv ℝ u x).le_opNorm z
    _ = 2 * ‖u x‖ * ‖fderiv ℝ u x‖ * ‖z‖ := by ring

private theorem eLpNorm_four_sq_eq_eLpNorm_two_inner_self
    {u : EuclVec 2 → EuclVec 2} (hu : ContDiff ℝ 1 u) :
    (eLpNorm u 4 (volume : Measure (EuclVec 2))) ^ 2 =
      eLpNorm (fun x ↦ ⟪u x, u x⟫_ℝ) 2 (volume : Measure (EuclVec 2)) := by
  let q : EuclVec 2 → ℝ := fun x ↦ ⟪u x, u x⟫_ℝ
  have hq_cont : Continuous q := hu.continuous.inner hu.continuous
  have h4_eq : eLpNorm u (4 : ℝ≥0) (volume : Measure (EuclVec 2)) =
      (∫⁻ x, ‖u x‖ₑ ^ (4 : ℝ) ∂(volume : Measure (EuclVec 2))) ^ (1 / (4 : ℝ)) :=
    eLpNorm_nnreal_eq_lintegral (by norm_num) hu.continuous.aestronglyMeasurable
  have h2_eq : eLpNorm q (2 : ℝ≥0) (volume : Measure (EuclVec 2)) =
      (∫⁻ x, ‖q x‖ₑ ^ (2 : ℝ) ∂(volume : Measure (EuclVec 2))) ^ (1 / (2 : ℝ)) :=
    eLpNorm_nnreal_eq_lintegral (by norm_num) hq_cont.aestronglyMeasurable
  have hlint : (∫⁻ x, ‖u x‖ₑ ^ (4 : ℝ) ∂(volume : Measure (EuclVec 2))) =
      ∫⁻ x, ‖q x‖ₑ ^ (2 : ℝ) ∂(volume : Measure (EuclVec 2)) := by
    refine lintegral_congr fun x ↦ ?_
    have hqx : ‖q x‖ₑ = ‖u x‖ₑ ^ (2 : ℝ) := by
      change ‖⟪u x, u x⟫_ℝ‖ₑ = ‖u x‖ₑ ^ (2 : ℝ)
      rw [real_inner_self_eq_norm_mul_norm, eNorm_mul, eNorm_norm, ← sq, ENNReal.rpow_two]
    rw [hqx, ← ENNReal.rpow_mul]; norm_num
  change (eLpNorm u (4 : ℝ≥0) (volume : Measure (EuclVec 2))) ^ 2 =
    eLpNorm q (2 : ℝ≥0) (volume : Measure (EuclVec 2))
  rw [h4_eq, h2_eq, hlint, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

private theorem norm_core_l4_sq_le (a b : Fin 2 → ℝ)
    {u : EuclVec 2 → EuclVec 2} {Du : EuclVec 2 → EuclMat 2}
    (h : IsBoxSolenoidalCore a b u Du) :
    have hu4 : MemLp u 4 (boxMeasure a b) :=
      (isBoxSolenoidalCore_iff.mp h).1.continuous.memLp_of_hasCompactSupport
        (isBoxSolenoidalCore_iff.mp h).2.1
    ‖hu4.toLp u‖ ^ 2 ≤
      boxLadyzhenskayaConst * ‖h.memLp_vel.toLp u‖ * ‖h.memLp_grad.toLp Du‖ := by
  obtain ⟨hu_c1, hu_cs, hu_ts, hDu_int, _, _, hu_lp, hDu_lp⟩ := isBoxSolenoidalCore_iff.mp h
  intro hu4
  let q : EuclVec 2 → ℝ := fun x ↦ ⟪u x, u x⟫_ℝ
  have hq_c1 : ContDiff ℝ 1 q := hu_c1.inner ℝ hu_c1
  have hq_supp : Function.support q ⊆ Function.support u := fun x hx h0 ↦ hx (by simp [q, h0])
  have hq_cs : HasCompactSupport q :=
    HasCompactSupport.of_support_subset_isCompact hu_cs (hq_supp.trans (subset_tsupport u))
  have hfd_supp : Function.support (fderiv ℝ q) ⊆ boxIcc a b := by
    intro x hx
    by_contra hxQ
    have hu_ev : u =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hxQ (hu_ts hm)
    have hq_ev : q =ᶠ[𝓝 x] 0 := hu_ev.mono fun y hy ↦ by simp [q, hy]
    exact hx (hq_ev.fderiv_eq.trans (fderiv_const_apply (0 : ℝ)))
  have hrank : Module.finrank ℝ (EuclVec 2) = 2 := finrank_euclideanSpace_fin
  have hgns := MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq (F := ℝ)
    (μ := (volume : Measure (EuclVec 2))) hq_c1 hq_cs (p := 1) (p' := 2) le_rfl
    (by rw [hrank]; norm_num) (by rw [hrank]; norm_num)
  let C_gns : ℝ≥0 :=
    MeasureTheory.SNormLESNormFDerivOfEqConst ℝ (volume : Measure (EuclVec 2)) 1
  have h_restr_fd : eLpNorm (fderiv ℝ q) 1 (volume : Measure (EuclVec 2)) =
      eLpNorm (fderiv ℝ q) 1 (boxMeasure a b) := by
    rw [boxMeasure_def, eLpNorm_restrict_eq_of_support_subset
      (hq_c1.continuous_fderiv one_ne_zero).aestronglyMeasurable hfd_supp]
  let bProd : EuclVec 2 → EuclMat 2 → ℝ := fun v M ↦ 2 * ‖v‖ * ‖M‖
  have hb_cont : Continuous bProd.uncurry :=
    (continuous_const.mul continuous_fst.norm).mul continuous_snd.norm
  have hfd_ae_le : ∀ᵐ x ∂(boxMeasure a b), ‖fderiv ℝ q x‖ ≤ ‖bProd (u x) (Du x)‖ := by
    filter_upwards [ae_mem_boxInterior a b] with x hx
    have h2 : ‖fderiv ℝ u x‖ ≤ ‖Du x‖ := by
      rw [← hDu_int x hx]; exact norm_opNorm_le_norm_jacobianMatrix (fderiv ℝ u x)
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ 2 * ‖u x‖ * ‖Du x‖)]
    exact (norm_fderiv_inner_self_le hu_c1 x).trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hfd_l1 : eLpNorm (fderiv ℝ q) 1 (boxMeasure a b) ≤
      (2 : ℝ≥0) * eLpNorm u 2 (boxMeasure a b) * eLpNorm Du 2 (boxMeasure a b) := by
    calc
      eLpNorm (fderiv ℝ q) 1 (boxMeasure a b)
          ≤ eLpNorm (fun x ↦ bProd (u x) (Du x)) 1 (boxMeasure a b) :=
            eLpNorm_mono_ae (hq_c1.continuous_fderiv one_ne_zero).aestronglyMeasurable hfd_ae_le
      _ ≤ (2 : ℝ≥0) * eLpNorm u 2 (boxMeasure a b) * eLpNorm Du 2 (boxMeasure a b) :=
            eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm_of_pos bProd 2 hb_cont
              (Filter.Eventually.of_forall fun x ↦
                le_of_eq (Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * ‖u x‖ * ‖Du x‖)))
              zero_lt_one
  have henn : (eLpNorm u 4 (boxMeasure a b)) ^ 2 ≤
      (2 * (C_gns : ℝ≥0∞)) * eLpNorm u 2 (boxMeasure a b) * eLpNorm Du 2 (boxMeasure a b) := by
    calc
      (eLpNorm u 4 (boxMeasure a b)) ^ 2
          ≤ (eLpNorm u 4 (volume : Measure (EuclVec 2))) ^ 2 := by
            rw [boxMeasure_def]
            exact pow_le_pow_left' (eLpNorm_restrict_le u 4 volume (boxIcc a b)) 2
      _ = eLpNorm q 2 (volume : Measure (EuclVec 2)) :=
            eLpNorm_four_sq_eq_eLpNorm_two_inner_self hu_c1
      _ ≤ C_gns * eLpNorm (fderiv ℝ q) 1 (volume : Measure (EuclVec 2)) := by
            simpa [C_gns] using hgns
      _ = C_gns * eLpNorm (fderiv ℝ q) 1 (boxMeasure a b) := by rw [h_restr_fd]
      _ ≤ C_gns * ((2 : ℝ≥0) * eLpNorm u 2 (boxMeasure a b) * eLpNorm Du 2 (boxMeasure a b)) := by
            gcongr
      _ = (2 * (C_gns : ℝ≥0∞)) * eLpNorm u 2 (boxMeasure a b) * eLpNorm Du 2 (boxMeasure a b) := by
            push_cast; ring
  have hfin_rhs : (2 * (C_gns : ℝ≥0∞)) * eLpNorm u 2 (boxMeasure a b) *
      eLpNorm Du 2 (boxMeasure a b) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) ENNReal.coe_ne_top)
      hu_lp.eLpNorm_lt_top.ne) hDu_lp.eLpNorm_lt_top.ne
  have hreal := ENNReal.toReal_mono hfin_rhs henn
  rw [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul] at hreal
  have hconst : ((2 : ℝ≥0∞).toReal * (C_gns : ℝ≥0∞).toReal) = boxLadyzhenskayaConst := by
    simp [boxLadyzhenskayaConst_def, C_gns]
  rw [Lp.norm_toLp, Lp.norm_toLp, Lp.norm_toLp]
  simpa only [hconst] using hreal

private theorem memLp_four_fst_of_mem_span {a b : Fin 2 → ℝ}
    {p : BoxL2Graph a b} (hp : p ∈ Submodule.span ℝ (boxGraphCoreSet a b)) :
    MemLp (p.fst) 4 (boxMeasure a b) := by
  obtain ⟨u, Du, h, rfl⟩ := exists_core_rep_of_mem_span hp
  have hu4 : MemLp u 4 (boxMeasure a b) :=
    (isBoxSolenoidalCore_iff.mp h).1.continuous.memLp_of_hasCompactSupport
      (isBoxSolenoidalCore_iff.mp h).2.1
  exact hu4.ae_eq h.memLp_vel.coeFn_toLp.symm

private noncomputable def boxCoreSpanL4LinearMap (a b : Fin 2 → ℝ) :
    Submodule.span ℝ (boxGraphCoreSet a b) →ₗ[ℝ] BoxL4Vec a b where
  toFun p := (memLp_four_fst_of_mem_span p.2).toLp (p.1.fst)
  map_add' p₁ p₂ := by
    apply Lp.ext
    have h1 := memLp_four_fst_of_mem_span p₁.2
    have h2 := memLp_four_fst_of_mem_span p₂.2
    have h12 := memLp_four_fst_of_mem_span (p₁ + p₂).2
    filter_upwards [h12.coeFn_toLp, Lp.coeFn_add p₁.1.fst p₂.1.fst,
      Lp.coeFn_add (h1.toLp p₁.1.fst) (h2.toLp p₂.1.fst),
      h1.coeFn_toLp, h2.coeFn_toLp] with x ha hb hc hd he
    have hfst_add : (p₁ + p₂).1.fst = p₁.1.fst + p₂.1.fst := rfl
    rw [ha, hfst_add, hb, hc, Pi.add_apply, Pi.add_apply, hd, he]
  map_smul' c p := by
    apply Lp.ext
    have hp := memLp_four_fst_of_mem_span p.2
    have hcp := memLp_four_fst_of_mem_span (c • p).2
    filter_upwards [hcp.coeFn_toLp, Lp.coeFn_smul c p.1.fst,
      Lp.coeFn_smul c (hp.toLp p.1.fst), hp.coeFn_toLp] with x ha hb hc hd
    have hfst_smul : (c • p).1.fst = c • p.1.fst := rfl
    simp only [RingHom.id_apply] at ha ⊢
    rw [ha, hfst_smul, hb, hc, Pi.smul_apply, Pi.smul_apply, hd]

private theorem norm_boxCoreSpanL4LinearMap_sq_le (a b : Fin 2 → ℝ)
    (p : Submodule.span ℝ (boxGraphCoreSet a b)) :
    ‖boxCoreSpanL4LinearMap a b p‖ ^ 2 ≤
      boxLadyzhenskayaConst * ‖p.1.fst‖ * ‖p.1.snd‖ := by
  obtain ⟨u, Du, h, hp_eq⟩ := exists_core_rep_of_mem_span p.2
  have hu4 : MemLp u 4 (boxMeasure a b) :=
    (isBoxSolenoidalCore_iff.mp h).1.continuous.memLp_of_hasCompactSupport
      (isBoxSolenoidalCore_iff.mp h).2.1
  have hfst : p.1.fst = h.memLp_vel.toLp u := by rw [← hp_eq]; rfl
  have hsnd : p.1.snd = h.memLp_grad.toLp Du := by rw [← hp_eq]; rfl
  have hl4_eq : boxCoreSpanL4LinearMap a b p = hu4.toLp u := by
    apply Lp.ext
    filter_upwards [(memLp_four_fst_of_mem_span p.2).coeFn_toLp,
      hu4.coeFn_toLp, h.memLp_vel.coeFn_toLp] with x hx1 hx2 hx3
    change ((memLp_four_fst_of_mem_span p.2).toLp p.1.fst) x = (hu4.toLp u) x
    rw [hx1, hfst, hx3, hx2]
  rw [hl4_eq, hfst, hsnd]
  exact norm_core_l4_sq_le a b h

private theorem norm_boxCoreSpanL4LinearMap_le (a b : Fin 2 → ℝ)
    (p : Submodule.span ℝ (boxGraphCoreSet a b)) :
    ‖boxCoreSpanL4LinearMap a b p‖ ≤
      Real.sqrt boxLadyzhenskayaConst * ‖boxCoreSpanInclusion a b p‖ := by
  let v : boxEnergySpace a b := boxCoreSpanInclusion a b p
  have hfst_le : ‖p.1.fst‖ ≤ ‖v‖ := norm_boxVelocityProj_apply_le a b v
  have hsnd_le : ‖p.1.snd‖ ≤ ‖v‖ := norm_boxGradProj_apply_le a b v
  have hC := boxLadyzhenskayaConst_nonneg
  have hsq : ‖boxCoreSpanL4LinearMap a b p‖ ^ 2 ≤ (Real.sqrt boxLadyzhenskayaConst * ‖v‖) ^ 2 := by
    calc
      ‖boxCoreSpanL4LinearMap a b p‖ ^ 2
          ≤ boxLadyzhenskayaConst * ‖p.1.fst‖ * ‖p.1.snd‖ := norm_boxCoreSpanL4LinearMap_sq_le a b p
      _ ≤ boxLadyzhenskayaConst * ‖v‖ * ‖v‖ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hfst_le hC) hsnd_le
              (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))
      _ = (Real.sqrt boxLadyzhenskayaConst * ‖v‖) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hC, mul_assoc, sq]
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

/-- Continuous linear $L^4$ realization map $R_Q : V_Q \to L^4(Q; \mathbb{R}^2)$ obtained by
extending the natural inclusion from the solenoidal core span. -/
noncomputable def boxL4Map (a b : Fin 2 → ℝ) : boxEnergySpace a b →L[ℝ] BoxL4Vec a b :=
  (boxCoreSpanL4LinearMap a b).extendOfNorm (boxCoreSpanInclusion a b)

private theorem boxL4Map_inclusion (a b : Fin 2 → ℝ)
    (p : Submodule.span ℝ (boxGraphCoreSet a b)) :
    boxL4Map a b (boxCoreSpanInclusion a b p) = boxCoreSpanL4LinearMap a b p :=
  LinearMap.extendOfNorm_eq (denseRange_boxCoreSpanInclusion a b)
    ⟨Real.sqrt boxLadyzhenskayaConst, norm_boxCoreSpanL4LinearMap_le a b⟩ p

/-- On any solenoidal core pair $(u, Du)$, $R_Q$ evaluates to $u$ almost everywhere on $Q$. -/
theorem ae_boxL4Map_toEnergySpace (a b : Fin 2 → ℝ)
    {u : EuclVec 2 → EuclVec 2} {Du : EuclVec 2 → EuclMat 2}
    (h : IsBoxSolenoidalCore a b u Du) :
    ∀ᵐ x ∂(boxMeasure a b), boxL4Map a b h.toEnergySpace x = u x := by
  let p0 : BoxL2Graph a b := WithLp.toLp 2 (h.memLp_vel.toLp u, h.memLp_grad.toLp Du)
  have hp0 : p0 ∈ Submodule.span ℝ (boxGraphCoreSet a b) :=
    Submodule.subset_span (by rw [boxGraphCoreSet_def]; exact ⟨u, Du, h, rfl⟩)
  have heq : h.toEnergySpace = boxCoreSpanInclusion a b ⟨p0, hp0⟩ := rfl
  rw [heq, boxL4Map_inclusion]
  change ∀ᵐ x ∂(boxMeasure a b), ((memLp_four_fst_of_mem_span hp0).toLp p0.fst) x = u x
  filter_upwards [(memLp_four_fst_of_mem_span hp0).coeFn_toLp,
    h.memLp_vel.coeFn_toLp] with x hx1 hx2
  exact hx1.trans hx2

/-- On a finite-dimensional solenoidal core lift, $R_Q$ represents $\mathcal{E} w$ almost
everywhere on $Q$. -/
theorem ae_boxL4Map_boxSolenoidalCoreLift
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (a b : Fin 2 → ℝ)
    (ℰ : W →ₗ[ℝ] (EuclVec 2 → EuclVec 2))
    (Dℰ : W →ₗ[ℝ] (EuclVec 2 → EuclMat 2))
    (hcore : ∀ w : W, IsBoxSolenoidalCore a b (ℰ w) (Dℰ w)) (w : W) :
    ∀ᵐ x ∂(boxMeasure a b),
      boxL4Map a b (boxSolenoidalCoreLift a b ℰ Dℰ hcore w) x = ℰ w x := by
  have hlift : boxSolenoidalCoreLift a b ℰ Dℰ hcore w = (hcore w).toEnergySpace := by
    apply Subtype.ext
    apply (WithLp.prodContinuousLinearEquiv 2 ℝ (BoxL2Vec a b) (BoxL2Mat a b)).injective
    ext1
    · apply Lp.ext
      filter_upwards [ae_boxVelocityProj_boxSolenoidalCoreLift a b ℰ Dℰ hcore w,
        ae_boxVelocityProj_toEnergySpace (hcore w)] with x hx1 hx2
      exact hx1.trans hx2.symm
    · apply Lp.ext
      filter_upwards [ae_boxGradProj_boxSolenoidalCoreLift a b ℰ Dℰ hcore w,
        ae_boxGradProj_toEnergySpace (hcore w)] with x hx1 hx2
      exact hx1.trans hx2.symm
  rw [hlift]
  exact ae_boxL4Map_toEnergySpace a b (hcore w)

/-- For every $u \in V_Q$, the $L^4$ realization $R_Q u$ agrees with $J_Q u$ almost everywhere on
$Q$. -/
theorem ae_boxL4Map_eq_boxVelocityProj (a b : Fin 2 → ℝ) (u : boxEnergySpace a b) :
    ∀ᵐ x ∂(boxMeasure a b),
      boxL4Map a b u x = (boxVelocityProj a b u : BoxL2Vec a b) x := by
  let T₁ : boxEnergySpace a b →L[ℝ] BoxL2Vec a b := (boxL4ToL2CLM a b).comp (boxL4Map a b)
  let T₂ : boxEnergySpace a b →L[ℝ] BoxL2Vec a b :=
    (boxVelocitySpace a b).subtypeL.comp (boxVelocityProj a b)
  have hT : T₁ u = T₂ u := by
    refine (denseRange_boxCoreSpanInclusion a b).induction_on u
      (isClosed_eq T₁.continuous T₂.continuous) fun p ↦ ?_
    change boxL4ToL2CLM a b (boxL4Map a b (boxCoreSpanInclusion a b p)) = p.1.fst
    rw [boxL4Map_inclusion]
    apply Lp.ext
    filter_upwards [coeFn_boxL4ToL2CLM a b (boxCoreSpanL4LinearMap a b p),
      (memLp_four_fst_of_mem_span p.2).coeFn_toLp] with x hx1 hx2
    exact hx1.trans hx2
  have hval : boxL4ToL2CLM a b (boxL4Map a b u) = (boxVelocityProj a b u : BoxL2Vec a b) := hT
  filter_upwards [coeFn_boxL4ToL2CLM a b (boxL4Map a b u)] with x hx
  rw [← hx, hval]

/-- Two-dimensional Ladyzhenskaya inequality on $V_Q$:
$\|R_Q u\|_{L^4(Q)}^2 \le C_L \|J_Q u\|_{H_Q} \|G_Q u\|_{L^2(Q)}$. -/
theorem norm_boxL4Map_sq_le (a b : Fin 2 → ℝ) (u : boxEnergySpace a b) :
    ‖boxL4Map a b u‖ ^ 2 ≤
      boxLadyzhenskayaConst * ‖boxVelocityProj a b u‖ * ‖boxGradProj a b u‖ := by
  have hclosed : IsClosed {v : boxEnergySpace a b |
      ‖boxL4Map a b v‖ ^ 2 ≤
        boxLadyzhenskayaConst * ‖boxVelocityProj a b v‖ * ‖boxGradProj a b v‖} :=
    isClosed_le (((boxL4Map a b).continuous.norm).pow 2)
      ((continuous_const.mul (boxVelocityProj a b).continuous.norm).mul
        (boxGradProj a b).continuous.norm)
  refine (denseRange_boxCoreSpanInclusion a b).induction_on u hclosed fun p ↦ ?_
  change ‖boxL4Map a b (boxCoreSpanInclusion a b p)‖ ^ 2 ≤
    boxLadyzhenskayaConst * ‖p.1.fst‖ * ‖p.1.snd‖
  rw [boxL4Map_inclusion]
  exact norm_boxCoreSpanL4LinearMap_sq_le a b p

/-- Space--time Bochner $L^2(\nu; L^4(Q))$ Ladyzhenskaya interpolation bound in terms of the
gradient projection:
$\|R_Q \circ w\|_{L^2(\nu; L^4(Q))}^2 \le C_L \|J_Q \circ w\|_{L^2(\nu; H_Q)}
\|G_Q \circ w\|_{L^2(\nu; L^2(Q))}$. -/
theorem norm_compLp_boxL4Map_sq_le_mul_grad {α : Type*} [MeasurableSpace α] (ν : Measure α)
    (a b : Fin 2 → ℝ) (w : Lp (boxEnergySpace a b) 2 ν) :
    ‖(boxL4Map a b).compLp w‖ ^ 2 ≤
      boxLadyzhenskayaConst * ‖(boxVelocityProj a b).compLp w‖ *
        ‖(boxGradProj a b).compLp w‖ := by
  let w₄ := (boxL4Map a b).compLp w
  let w₂ := (boxVelocityProj a b).compLp w
  let wG := (boxGradProj a b).compLp w
  let bProd : boxVelocitySpace a b → BoxL2Mat a b → ℝ :=
    fun y M ↦ boxLadyzhenskayaConst * ‖y‖ * ‖M‖
  have hb_cont : Continuous bProd.uncurry :=
    (continuous_const.mul continuous_fst.norm).mul continuous_snd.norm
  have hae : ∀ᵐ t ∂ν, ‖w₄ t‖ ^ 2 ≤ bProd (w₂ t) (wG t) := by
    filter_upwards [(boxL4Map a b).coeFn_compLp w, (boxVelocityProj a b).coeFn_compLp w,
      (boxGradProj a b).coeFn_compLp w] with t ht4 ht2 htG
    rw [ht4, ht2, htG]
    exact norm_boxL4Map_sq_le a b (w t)
  have h4_pow : (eLpNorm w₄ (2 : ℝ≥0) ν) ^ (2 : ℝ) = ∫⁻ t, ‖w₄ t‖ₑ ^ (2 : ℝ) ∂ν :=
    eLpNorm_nnreal_pow_eq_lintegral (by norm_num) (Lp.aestronglyMeasurable w₄)
  have hC := boxLadyzhenskayaConst_nonneg
  have hlint_le : (∫⁻ t, ‖w₄ t‖ₑ ^ (2 : ℝ) ∂ν) ≤
      eLpNorm (fun t ↦ bProd (w₂ t) (wG t)) 1 ν := by
    rw [eLpNorm_one_eq_lintegral_eNorm
      (hb_cont.comp_aestronglyMeasurable₂ (Lp.aestronglyMeasurable w₂)
        (Lp.aestronglyMeasurable wG))]
    refine lintegral_mono_ae ?_
    filter_upwards [hae] with t ht
    have hnonneg : 0 ≤ bProd (w₂ t) (wG t) :=
      mul_nonneg (mul_nonneg hC (norm_nonneg _)) (norm_nonneg _)
    have hsq_enorm : ‖w₄ t‖ₑ ^ (2 : ℝ) = ‖‖w₄ t‖ ^ 2‖ₑ := by
      rw [ENNReal.rpow_two, sq, ← eNorm_norm (w₄ t), ← eNorm_mul, ← sq]
    rw [hsq_enorm, eNorm_le_iff_norm_le, Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg hnonneg]
    exact ht
  let C_nn : ℝ≥0 := ⟨boxLadyzhenskayaConst, hC⟩
  have hholder : eLpNorm (fun t ↦ bProd (w₂ t) (wG t)) 1 ν ≤
      (C_nn : ℝ≥0∞) * eLpNorm w₂ 2 ν * eLpNorm wG 2 ν :=
    eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm_of_pos bProd C_nn hb_cont
      (Filter.Eventually.of_forall fun t ↦ le_of_eq
        (Real.norm_of_nonneg (mul_nonneg (mul_nonneg hC (norm_nonneg _)) (norm_nonneg _))))
      zero_lt_one
  have henn : (eLpNorm w₄ 2 ν) ^ 2 ≤ (C_nn : ℝ≥0∞) * eLpNorm w₂ 2 ν * eLpNorm wG 2 ν := by
    have hp2 : (eLpNorm w₄ 2 ν) ^ 2 = (eLpNorm w₄ (2 : ℝ≥0) ν) ^ (2 : ℝ) := by
      rw [← ENNReal.rpow_two]; rfl
    rw [hp2, h4_pow]
    exact hlint_le.trans hholder
  have hfin : (C_nn : ℝ≥0∞) * eLpNorm w₂ 2 ν * eLpNorm wG 2 ν ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_ne_top w₂))
      (Lp.eLpNorm_ne_top wG)
  have hreal := ENNReal.toReal_mono hfin henn
  rw [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_mul] at hreal
  exact hreal

/-- Space--time Bochner $L^2(\nu; L^4(Q))$ Ladyzhenskaya interpolation bound in terms of the
$V_Q$ norm:
$\|R_Q \circ w\|_{L^2(\nu; L^4(Q))}^2 \le C_L \|J_Q \circ w\|_{L^2(\nu; H_Q)}
\|w\|_{L^2(\nu; V_Q)}$. -/
theorem norm_compLp_boxL4Map_sq_le {α : Type*} [MeasurableSpace α] (ν : Measure α)
    (a b : Fin 2 → ℝ) (w : Lp (boxEnergySpace a b) 2 ν) :
    ‖(boxL4Map a b).compLp w‖ ^ 2 ≤
      boxLadyzhenskayaConst * ‖(boxVelocityProj a b).compLp w‖ * ‖w‖ := by
  have hgrad_le : ‖(boxGradProj a b).compLp w‖ ≤ ‖w‖ := by
    calc
      ‖(boxGradProj a b).compLp w‖ ≤ ‖boxGradProj a b‖ * ‖w‖ :=
        (boxGradProj a b).norm_compLp_le w
      _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right (norm_boxGradProj_le a b) (norm_nonneg w)
      _ = ‖w‖ := one_mul _
  exact (norm_compLp_boxL4Map_sq_le_mul_grad ν a b w).trans
    (mul_le_mul_of_nonneg_left hgrad_le
      (mul_nonneg boxLadyzhenskayaConst_nonneg (norm_nonneg _)))

/-- Space--time $L^2(I; L^4(Q))$ Ladyzhenskaya interpolation bound on a time set $I \subset
\mathbb{R}$. -/
theorem norm_compLp_boxL4Map_restrict_sq_le (I : Set ℝ) (a b : Fin 2 → ℝ)
    (w : Lp (boxEnergySpace a b) 2 (volume.restrict I)) :
    ‖(boxL4Map a b).compLp w‖ ^ 2 ≤
      boxLadyzhenskayaConst * ‖(boxVelocityProj a b).compLp w‖ * ‖w‖ := by
  exact norm_compLp_boxL4Map_sq_le (volume.restrict I) a b w

/-! ### 3. Bounded Trilinear Convection Form $b_Q$ and Skew-Symmetry -/

/-- Positive trilinear convection constant $c_Q = 1 > 0$. -/
@[expose] def boxConvectionConst : ℝ := 1

/-- Definitional unfolding of `boxConvectionConst`. -/
theorem boxConvectionConst_def : boxConvectionConst = 1 := by rfl

/-- The trilinear convection constant `boxConvectionConst` is strictly positive. -/
theorem boxConvectionConst_pos : 0 < boxConvectionConst := by exact zero_lt_one

private theorem holderTriple_four_four_two : ENNReal.HolderTriple 4 4 2 where
  inv_add_inv_eq_inv := by
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (.inl (by norm_num)) (.inl (by norm_num)), ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

private theorem inner_matrixToCLM_eq_sum {d : ℕ} (M : EuclMat d) (u w : EuclVec d) :
    ⟪matrixToCLM d M u, w⟫_ℝ = ∑ i : Fin d, ∑ j : Fin d, u j * M (i, j) * w i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, matrixToCLM_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private theorem abs_inner_matrixToCLM_le {d : ℕ} (M : EuclMat d) (u w : EuclVec d) :
    |⟪matrixToCLM d M u, w⟫_ℝ| ≤ ‖M‖ * ‖u‖ * ‖w‖ := by
  calc
    |⟪matrixToCLM d M u, w⟫_ℝ| ≤ ‖matrixToCLM d M u‖ * ‖w‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖matrixToCLM d M‖ * ‖u‖) * ‖w‖ :=
          mul_le_mul_of_nonneg_right ((matrixToCLM d M).le_opNorm u) (norm_nonneg w)
    _ ≤ (‖jacobianMatrix (matrixToCLM d M)‖ * ‖u‖) * ‖w‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (norm_opNorm_le_norm_jacobianMatrix _) (norm_nonneg u))
            (norm_nonneg w)
    _ = ‖M‖ * ‖u‖ * ‖w‖ := by rw [jacobianMatrix_matrixToCLM]

private theorem integrable_and_bound_convection (a b : Fin 2 → ℝ)
    (U : BoxL4Vec a b) (M : BoxL2Mat a b) (W : BoxL4Vec a b) :
    Integrable (fun x ↦ ⟪matrixToCLM 2 (M x) (U x), W x⟫_ℝ) (boxMeasure a b) ∧
      |∫ x, ⟪matrixToCLM 2 (M x) (U x), W x⟫_ℝ ∂(boxMeasure a b)| ≤ ‖U‖ * ‖M‖ * ‖W‖ := by
  let _ : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two
  let μ := boxMeasure a b
  let g : EuclVec 2 → ℝ := fun x ↦ ⟪matrixToCLM 2 (M x) (U x), W x⟫_ℝ
  have hg_sum : g = fun x ↦ ∑ i : Fin 2, ∑ j : Fin 2, (U x) j * (M x) (i, j) * (W x) i := by
    ext x; exact inner_matrixToCLM_eq_sum (M x) (U x) (W x)
  have hg_meas : AEStronglyMeasurable g μ := by
    rw [hg_sum]
    refine Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin 2)) fun i _ ↦
      Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin 2)) fun j _ ↦ ?_
    have hU : AEStronglyMeasurable (fun x ↦ (U x) j) μ :=
      (EuclideanSpace.proj j).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable U)
    have hM : AEStronglyMeasurable (fun x ↦ (M x) (i, j)) μ :=
      (EuclideanSpace.proj (i, j)).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable M)
    have hW : AEStronglyMeasurable (fun x ↦ (W x) i) μ :=
      (EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable W)
    exact (hU.mul hM).mul hW
  have hUW_lp : MemLp (fun x ↦ ‖U x‖ * ‖W x‖) 2 μ :=
    ((Lp.memLp U).norm).mul ((Lp.memLp W).norm)
  have hdom_int : Integrable (fun x ↦ ‖M x‖ * (‖U x‖ * ‖W x‖)) μ :=
    ((Lp.memLp M).norm).integrable_mul hUW_lp
  have hpt : ∀ x, ‖g x‖ ≤ ‖M x‖ * (‖U x‖ * ‖W x‖) := fun x ↦ by
    rw [Real.norm_eq_abs, ← mul_assoc]
    exact abs_inner_matrixToCLM_le (M x) (U x) (W x)
  have hg_int : Integrable g μ := hdom_int.mono' hg_meas (Filter.Eventually.of_forall hpt)
  refine ⟨hg_int, ?_⟩
  have hUW_norm : eLpNorm (fun x ↦ ‖U x‖ * ‖W x‖) 2 μ ≤
      (1 : ℝ≥0) * eLpNorm U 4 μ * eLpNorm W 4 μ :=
    eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (fun u w : EuclVec 2 ↦ ‖u‖ * ‖w‖) 1
      (continuous_fst.norm.mul continuous_snd.norm)
      (Lp.aestronglyMeasurable U) (Lp.aestronglyMeasurable W)
      (Filter.Eventually.of_forall fun x ↦ by
        simp [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))])
  have hg_l1 : eLpNorm g 1 μ ≤ eLpNorm U 4 μ * eLpNorm M 2 μ * eLpNorm W 4 μ := by
    calc
      eLpNorm g 1 μ
          ≤ eLpNorm (fun x ↦ ‖M x‖ * (‖U x‖ * ‖W x‖)) 1 μ :=
            eLpNorm_mono_ae hg_meas (Filter.Eventually.of_forall fun x ↦
              (hpt x).trans (le_abs_self _))
      _ ≤ (1 : ℝ≥0) * eLpNorm M 2 μ * eLpNorm (fun x ↦ ‖U x‖ * ‖W x‖) 2 μ :=
            eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm_of_pos (fun A (y : ℝ) ↦ ‖A‖ * y) 1
              (continuous_fst.norm.mul continuous_snd)
              (Filter.Eventually.of_forall fun x ↦ by
                rw [NNReal.coe_one, one_mul, norm_mul, norm_norm])
              zero_lt_one
      _ ≤ (1 : ℝ≥0) * eLpNorm M 2 μ * ((1 : ℝ≥0) * eLpNorm U 4 μ * eLpNorm W 4 μ) := by gcongr
      _ = eLpNorm U 4 μ * eLpNorm M 2 μ * eLpNorm W 4 μ := by push_cast; ring
  have hfin : eLpNorm U 4 μ * eLpNorm M 2 μ * eLpNorm W 4 μ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top U) (Lp.eLpNorm_ne_top M))
      (Lp.eLpNorm_ne_top W)
  have hnorm_int : ∫ x, ‖g x‖ ∂μ = (eLpNorm g 1 μ).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm hg_meas,
      ← ofReal_integral_norm_eq_lintegral_eNorm hg_int,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
  calc
    |∫ x, g x ∂μ| ≤ ∫ x, ‖g x‖ ∂μ := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm g
    _ = (eLpNorm g 1 μ).toReal := hnorm_int
    _ ≤ (eLpNorm U 4 μ * eLpNorm M 2 μ * eLpNorm W 4 μ).toReal := ENNReal.toReal_mono hfin hg_l1
    _ = ‖U‖ * ‖M‖ * ‖W‖ := by rw [ENNReal.toReal_mul, ENNReal.toReal_mul]; rfl

private noncomputable def boxConvectionW (a b : Fin 2 → ℝ) (u v : boxEnergySpace a b) :
    boxEnergySpace a b →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ ∫ x, ⟪matrixToCLM 2 (boxGradProj a b v x) (boxL4Map a b u x),
        boxL4Map a b w x⟫_ℝ ∂(boxMeasure a b)
      map_add' := fun w₁ w₂ ↦ by
        have h1 := (integrable_and_bound_convection a b (boxL4Map a b u)
          (boxGradProj a b v) (boxL4Map a b w₁)).1
        have h2 := (integrable_and_bound_convection a b (boxL4Map a b u)
          (boxGradProj a b v) (boxL4Map a b w₂)).1
        rw [← integral_add h1 h2]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add (boxL4Map a b w₁) (boxL4Map a b w₂)] with x hx
        rw [map_add, hx, Pi.add_apply, inner_add_right]
      map_smul' := fun c w ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c (boxL4Map a b w)] with x hx
        rw [map_smul, hx, Pi.smul_apply, real_inner_smul_right] }
    (‖boxL4Map a b u‖ * ‖boxGradProj a b v‖ * ‖boxL4Map a b‖)
    (fun w ↦ by
      rw [Real.norm_eq_abs]
      calc
        |∫ x, ⟪matrixToCLM 2 (boxGradProj a b v x) (boxL4Map a b u x),
            boxL4Map a b w x⟫_ℝ ∂(boxMeasure a b)|
            ≤ ‖boxL4Map a b u‖ * ‖boxGradProj a b v‖ * ‖boxL4Map a b w‖ :=
              (integrable_and_bound_convection a b (boxL4Map a b u) (boxGradProj a b v)
                (boxL4Map a b w)).2
        _ ≤ ‖boxL4Map a b u‖ * ‖boxGradProj a b v‖ * (‖boxL4Map a b‖ * ‖w‖) :=
              mul_le_mul_of_nonneg_left ((boxL4Map a b).le_opNorm w) (by positivity)
        _ = ‖boxL4Map a b u‖ * ‖boxGradProj a b v‖ * ‖boxL4Map a b‖ * ‖w‖ := by ring)

private noncomputable def boxConvectionV (a b : Fin 2 → ℝ) (u : boxEnergySpace a b) :
    boxEnergySpace a b →L[ℝ] boxEnergySpace a b →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ boxConvectionW a b u v
      map_add' := fun v₁ v₂ ↦ by
        ext w
        change (∫ x, ⟪matrixToCLM 2 (boxGradProj a b (v₁ + v₂) x) (boxL4Map a b u x),
            boxL4Map a b w x⟫_ℝ ∂(boxMeasure a b)) =
          (∫ x, ⟪matrixToCLM 2 (boxGradProj a b v₁ x) (boxL4Map a b u x),
            boxL4Map a b w x⟫_ℝ ∂(boxMeasure a b)) +
          (∫ x, ⟪matrixToCLM 2 (boxGradProj a b v₂ x) (boxL4Map a b u x),
            boxL4Map a b w x⟫_ℝ ∂(boxMeasure a b))
        have h1 := (integrable_and_bound_convection a b (boxL4Map a b u)
          (boxGradProj a b v₁) (boxL4Map a b w)).1
        have h2 := (integrable_and_bound_convection a b (boxL4Map a b u)
          (boxGradProj a b v₂) (boxL4Map a b w)).1
        rw [← integral_add h1 h2]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add (boxGradProj a b v₁) (boxGradProj a b v₂)] with x hx
        rw [map_add, hx, Pi.add_apply, map_add, add_apply, inner_add_left]
      map_smul' := fun c v ↦ by
        ext w
        change (∫ x, ⟪matrixToCLM 2 (boxGradProj a b (c • v) x) (boxL4Map a b u x),
            boxL4Map a b w x⟫_ℝ ∂(boxMeasure a b)) =
          c * ∫ x, ⟪matrixToCLM 2 (boxGradProj a b v x) (boxL4Map a b u x),
            boxL4Map a b w x⟫_ℝ ∂(boxMeasure a b)
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c (boxGradProj a b v)] with x hx
        rw [map_smul, hx, Pi.smul_apply, map_smul, smul_apply, real_inner_smul_left] }
    (‖boxL4Map a b u‖ * ‖boxGradProj a b‖ * ‖boxL4Map a b‖)
    (fun v ↦ by
      have h1 : ‖boxConvectionW a b u v‖ ≤
          ‖boxL4Map a b u‖ * ‖boxGradProj a b v‖ * ‖boxL4Map a b‖ :=
        LinearMap.mkContinuous_norm_le _ (by positivity) _
      calc
        ‖boxConvectionW a b u v‖ ≤ ‖boxL4Map a b u‖ * ‖boxGradProj a b v‖ * ‖boxL4Map a b‖ := h1
        _ ≤ ‖boxL4Map a b u‖ * (‖boxGradProj a b‖ * ‖v‖) * ‖boxL4Map a b‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left ((boxGradProj a b).le_opNorm v) (norm_nonneg _))
                (norm_nonneg _)
        _ = ‖boxL4Map a b u‖ * ‖boxGradProj a b‖ * ‖boxL4Map a b‖ * ‖v‖ := by ring)

/-- Bounded trilinear convection form $b_Q : V_Q \to V_Q \to V_Q \to \mathbb{R}$ on a
two-dimensional rectangle $Q$. -/
noncomputable def boxConvectionForm (a b : Fin 2 → ℝ) :
    boxEnergySpace a b →L[ℝ] boxEnergySpace a b →L[ℝ] boxEnergySpace a b →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ boxConvectionV a b u
      map_add' := fun u₁ u₂ ↦ by
        ext v w
        change (∫ x, ⟪matrixToCLM 2 (boxGradProj a b v x) (boxL4Map a b (u₁ + u₂) x),
            boxL4Map a b w x⟫_ℝ ∂(boxMeasure a b)) =
          (∫ x, ⟪matrixToCLM 2 (boxGradProj a b v x) (boxL4Map a b u₁ x),
            boxL4Map a b w x⟫_ℝ ∂(boxMeasure a b)) +
          (∫ x, ⟪matrixToCLM 2 (boxGradProj a b v x) (boxL4Map a b u₂ x),
            boxL4Map a b w x⟫_ℝ ∂(boxMeasure a b))
        have h1 := (integrable_and_bound_convection a b (boxL4Map a b u₁)
          (boxGradProj a b v) (boxL4Map a b w)).1
        have h2 := (integrable_and_bound_convection a b (boxL4Map a b u₂)
          (boxGradProj a b v) (boxL4Map a b w)).1
        rw [← integral_add h1 h2]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add (boxL4Map a b u₁) (boxL4Map a b u₂)] with x hx
        rw [map_add, hx, Pi.add_apply, map_add, inner_add_left]
      map_smul' := fun c u ↦ by
        ext v w
        change (∫ x, ⟪matrixToCLM 2 (boxGradProj a b v x) (boxL4Map a b (c • u) x),
            boxL4Map a b w x⟫_ℝ ∂(boxMeasure a b)) =
          c * ∫ x, ⟪matrixToCLM 2 (boxGradProj a b v x) (boxL4Map a b u x),
            boxL4Map a b w x⟫_ℝ ∂(boxMeasure a b)
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c (boxL4Map a b u)] with x hx
        rw [map_smul, hx, Pi.smul_apply, map_smul, real_inner_smul_left] }
    (‖boxL4Map a b‖ * ‖boxGradProj a b‖ * ‖boxL4Map a b‖)
    (fun u ↦ by
      have h1 : ‖boxConvectionV a b u‖ ≤
          ‖boxL4Map a b u‖ * ‖boxGradProj a b‖ * ‖boxL4Map a b‖ :=
        LinearMap.mkContinuous_norm_le _ (by positivity) _
      calc
        ‖boxConvectionV a b u‖ ≤ ‖boxL4Map a b u‖ * ‖boxGradProj a b‖ * ‖boxL4Map a b‖ := h1
        _ ≤ (‖boxL4Map a b‖ * ‖u‖) * ‖boxGradProj a b‖ * ‖boxL4Map a b‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right ((boxL4Map a b).le_opNorm u) (norm_nonneg _))
                (norm_nonneg _)
        _ = ‖boxL4Map a b‖ * ‖boxGradProj a b‖ * ‖boxL4Map a b‖ * ‖u‖ := by ring)

/-- Inner-product integral representation of `boxConvectionForm`. -/
theorem boxConvectionForm_eq_integral_inner (a b : Fin 2 → ℝ) (u v w : boxEnergySpace a b) :
    boxConvectionForm a b u v w =
      ∫ x in boxIcc a b,
        ⟪matrixToCLM 2 (boxGradProj a b v x) (boxL4Map a b u x), boxL4Map a b w x⟫_ℝ := by
  rw [← boxMeasure_def]; rfl

/-- Coordinatewise integral representation of `boxConvectionForm`:
$b_Q(u, v, w) = \int_Q \sum_{i,j=1}^2 (R_Q u)_j (G_Q v)_{ij} (R_Q w)_i\,dx$. -/
theorem boxConvectionForm_apply (a b : Fin 2 → ℝ) (u v w : boxEnergySpace a b) :
    boxConvectionForm a b u v w =
      ∫ x in boxIcc a b,
        ∑ i : Fin 2, ∑ j : Fin 2,
          (boxL4Map a b u x) j * (boxGradProj a b v x) (i, j) * (boxL4Map a b w x) i := by
  rw [boxConvectionForm_eq_integral_inner]
  refine setIntegral_congr_fun (measurableSet_boxIcc a b) fun x _ ↦ ?_
  exact inner_matrixToCLM_eq_sum (boxGradProj a b v x) (boxL4Map a b u x) (boxL4Map a b w x)

/-- On solenoidal core pairs $(u, Du), (v, Dv), (w, Dw)$, `boxConvectionForm` agrees with the
classical transport integral $\int_Q \langle Dv(x)[u(x)], w(x) \rangle\,dx$. -/
theorem boxConvectionForm_toEnergySpace (a b : Fin 2 → ℝ)
    {u v w : EuclVec 2 → EuclVec 2} {Du Dv Dw : EuclVec 2 → EuclMat 2}
    (hu : IsBoxSolenoidalCore a b u Du)
    (hv : IsBoxSolenoidalCore a b v Dv)
    (hw : IsBoxSolenoidalCore a b w Dw) :
    boxConvectionForm a b hu.toEnergySpace hv.toEnergySpace hw.toEnergySpace =
      ∫ x in boxIcc a b, ⟪fderiv ℝ v x (u x), w x⟫_ℝ := by
  rw [boxConvectionForm_eq_integral_inner, ← boxMeasure_def]
  change (∫ x, ⟪matrixToCLM 2 (boxGradProj a b hv.toEnergySpace x)
      (boxL4Map a b hu.toEnergySpace x), boxL4Map a b hw.toEnergySpace x⟫_ℝ ∂(boxMeasure a b)) =
    ∫ x, ⟪fderiv ℝ v x (u x), w x⟫_ℝ ∂(boxMeasure a b)
  refine integral_congr_ae ?_
  filter_upwards [ae_boxL4Map_toEnergySpace a b hu, ae_boxGradProj_toEnergySpace hv,
    ae_boxL4Map_toEnergySpace a b hw, ae_mem_boxInterior a b] with x hxu hxv hxw hx_int
  rw [hxu, hxv, hxw, ← (isBoxSolenoidalCore_iff.mp hv).2.2.2.1 x hx_int, matrixToCLM_jacobianMatrix]

/-- Pulling back `boxConvectionForm` along `boxSolenoidalCoreLift` recovers
`boxCoreConvectionForm`. -/
theorem boxConvectionForm_boxSolenoidalCoreLift
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (a b : Fin 2 → ℝ)
    (ℰ : W →ₗ[ℝ] (EuclVec 2 → EuclVec 2))
    (Dℰ : W →ₗ[ℝ] (EuclVec 2 → EuclMat 2))
    (hcore : ∀ w : W, IsBoxSolenoidalCore a b (ℰ w) (Dℰ w)) (u v w : W) :
    boxConvectionForm a b
        (boxSolenoidalCoreLift a b ℰ Dℰ hcore u)
        (boxSolenoidalCoreLift a b ℰ Dℰ hcore v)
        (boxSolenoidalCoreLift a b ℰ Dℰ hcore w) =
      boxCoreConvectionForm a b ℰ Dℰ hcore u v w := by
  rw [boxConvectionForm_eq_integral_inner, boxCoreConvectionForm_apply, ← boxMeasure_def]
  refine integral_congr_ae ?_
  filter_upwards [ae_boxL4Map_boxSolenoidalCoreLift a b ℰ Dℰ hcore u,
    ae_boxGradProj_boxSolenoidalCoreLift a b ℰ Dℰ hcore v,
    ae_boxL4Map_boxSolenoidalCoreLift a b ℰ Dℰ hcore w] with x hxu hxv hxw
  rw [hxu, hxv, hxw]

/-- $L^4$--$L^2$--$L^4$ Hölder bound for the trilinear convection form:
$|b_Q(u, v, w)| \le c_Q \|R_Q u\|_{L^4(Q)} \|G_Q v\|_{L^2(Q)} \|R_Q w\|_{L^4(Q)}$. -/
theorem abs_boxConvectionForm_le (a b : Fin 2 → ℝ) (u v w : boxEnergySpace a b) :
    |boxConvectionForm a b u v w| ≤
      boxConvectionConst * ‖boxL4Map a b u‖ * ‖boxGradProj a b v‖ * ‖boxL4Map a b w‖ := by
  rw [boxConvectionConst_def, one_mul, boxConvectionForm_eq_integral_inner, ← boxMeasure_def]
  exact (integrable_and_bound_convection a b (boxL4Map a b u) (boxGradProj a b v)
    (boxL4Map a b w)).2

private theorem boxConvectionForm_skew_core (a b : Fin 2 → ℝ)
    {u v w : EuclVec 2 → EuclVec 2} {Du Dv Dw : EuclVec 2 → EuclMat 2}
    (hu : IsBoxSolenoidalCore a b u Du)
    (hv : IsBoxSolenoidalCore a b v Dv)
    (hw : IsBoxSolenoidalCore a b w Dw) :
    boxConvectionForm a b hu.toEnergySpace hv.toEnergySpace hw.toEnergySpace =
      -boxConvectionForm a b hu.toEnergySpace hw.toEnergySpace hv.toEnergySpace := by
  rw [boxConvectionForm_toEnergySpace a b hu hv hw, boxConvectionForm_toEnergySpace a b hu hw hv]
  obtain ⟨hu_c1, _, _, hDu_int, _, hDu_tr, _, _⟩ := isBoxSolenoidalCore_iff.mp hu
  obtain ⟨hv_c1, _, _, _, hv_face, _, _, _⟩ := isBoxSolenoidalCore_iff.mp hv
  obtain ⟨hw_c1, _, _, _, _, _, _, _⟩ := isBoxSolenoidalCore_iff.mp hw
  let Du_op : EuclVec 2 → EuclVec 2 →L[ℝ] EuclVec 2 := fun x ↦ matrixToCLM 2 (Du x)
  have hu_diff : ∀ x ∈ boxInterior a b, HasFDerivAt u (Du_op x) x := fun x hx ↦ by
    change HasFDerivAt u (matrixToCLM 2 (Du x)) x
    rw [← hDu_int x hx, matrixToCLM_jacobianMatrix]
    exact (hu_c1.differentiable one_ne_zero x).hasFDerivAt
  have hdiv : ∀ x ∈ boxIcc a b, divergenceAt (Du_op x) = 0 := fun x hx ↦ by
    change divergenceAt (matrixToCLM 2 (Du x)) = 0
    rw [divergenceAt_matrixToCLM]; exact hDu_tr x hx
  have hcont_vw : Continuous (fun x ↦ ⟪fderiv ℝ v x (u x), w x⟫_ℝ) :=
    ((hv_c1.continuous_fderiv one_ne_zero).clm_apply hu_c1.continuous).inner hw_c1.continuous
  have hcont_wv : Continuous (fun x ↦ ⟪v x, fderiv ℝ w x (u x)⟫_ℝ) :=
    hv_c1.continuous.inner ((hw_c1.continuous_fderiv one_ne_zero).clm_apply hu_c1.continuous)
  have hskew := integral_inner_fderiv_eq_neg_of_face_zero a b u v w Du_op (fderiv ℝ v) (fderiv ℝ w)
    hu_c1.continuous.continuousOn hv_c1.continuous.continuousOn hw_c1.continuous.continuousOn
    hu_diff (fun x _ ↦ (hv_c1.differentiable one_ne_zero x).hasFDerivAt)
    (fun x _ ↦ (hw_c1.differentiable one_ne_zero x).hasFDerivAt)
    (fun x hx ↦ Or.inl (hv_face x hx)) hdiv
    (hcont_vw.continuousOn.integrableOn_compact (isCompact_boxIcc a b))
    (hcont_wv.continuousOn.integrableOn_compact (isCompact_boxIcc a b))
  have hcomm : (∫ x in boxIcc a b, ⟪v x, fderiv ℝ w x (u x)⟫_ℝ) =
      ∫ x in boxIcc a b, ⟪fderiv ℝ w x (u x), v x⟫_ℝ :=
    setIntegral_congr_fun (measurableSet_boxIcc a b) fun x _ ↦ real_inner_comm _ _
  rwa [hcomm] at hskew

private theorem trilinear_skew_of_denseRange {α V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : α → V} (he : DenseRange e) (B : V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ)
    (hcore : ∀ a₁ a₂ a₃ : α, B (e a₁) (e a₂) (e a₃) = -B (e a₁) (e a₃) (e a₂))
    (u v w : V) :
    B u v w = -B u w v := by
  have h1 : ∀ (a₁ a₂ : α) (w' : V), B (e a₁) (e a₂) w' = -B (e a₁) w' (e a₂) := fun a₁ a₂ w' ↦
    he.induction_on w'
      (isClosed_eq (B (e a₁) (e a₂)).continuous
        (((B (e a₁)).continuous.clm_apply continuous_const).neg))
      (hcore a₁ a₂)
  have h2 : ∀ (a₁ : α) (v' w' : V), B (e a₁) v' w' = -B (e a₁) w' v' := fun a₁ v' w' ↦
    he.induction_on v'
      (isClosed_eq ((B (e a₁)).continuous.clm_apply continuous_const)
        ((B (e a₁) w').continuous.neg))
      (fun a₂ ↦ h1 a₁ a₂ w')
  exact he.induction_on u
    (isClosed_eq ((B.continuous.clm_apply continuous_const).clm_apply continuous_const)
      (((B.continuous.clm_apply continuous_const).clm_apply continuous_const).neg))
    (fun a₁ ↦ h2 a₁ v w)

private theorem trilinear_skew_congr {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ) {x₁ y₁ z₁ x₂ y₂ z₂ : V}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (hz : z₁ = z₂)
    (h : B x₂ y₂ z₂ = -B x₂ z₂ y₂) :
    B x₁ y₁ z₁ = -B x₁ z₁ y₁ := by
  subst hx hy hz; exact h

private theorem exists_toEnergySpace_of_span {d : ℕ} (a b : Fin d → ℝ)
    (p : Submodule.span ℝ (boxGraphCoreSet a b)) :
    ∃ (u : EuclVec d → EuclVec d) (Du : EuclVec d → EuclMat d)
      (h : IsBoxSolenoidalCore a b u Du),
      boxCoreSpanInclusion a b p = h.toEnergySpace := by
  obtain ⟨u, Du, h, hp_eq⟩ := exists_core_rep_of_mem_span p.2
  exact ⟨u, Du, h, Subtype.ext hp_eq.symm⟩

/-- Skew-symmetry of the convection form in its last two arguments:
$b_Q(u, v, w) = -b_Q(u, w, v)$. -/
theorem boxConvectionForm_skew (a b : Fin 2 → ℝ) (u v w : boxEnergySpace a b) :
    boxConvectionForm a b u v w = -boxConvectionForm a b u w v := by
  refine trilinear_skew_of_denseRange (denseRange_boxCoreSpanInclusion a b)
    (boxConvectionForm a b) (fun p_u p_v p_w ↦ ?_) u v w
  exact (exists_toEnergySpace_of_span a b p_u).elim fun _ h1 ↦
    h1.elim fun _ h2 ↦ h2.elim fun hu hu' ↦
    (exists_toEnergySpace_of_span a b p_v).elim fun _ h3 ↦
    h3.elim fun _ h4 ↦ h4.elim fun hv hv' ↦
    (exists_toEnergySpace_of_span a b p_w).elim fun _ h5 ↦
    h5.elim fun _ h6 ↦ h6.elim fun hw hw' ↦
      trilinear_skew_congr (boxConvectionForm a b) hu' hv' hw'
        (boxConvectionForm_skew_core a b hu hv hw)

/-- Orthogonality of the convection form when its last two arguments coincide:
$b_Q(u, v, v) = 0$. -/
@[simp, grind =]
theorem boxConvectionForm_self_right (a b : Fin 2 → ℝ) (u v : boxEnergySpace a b) :
    boxConvectionForm a b u v v = 0 := by
  linarith [boxConvectionForm_skew a b u v v]

/-- Diagonal dual operator-norm bound for the convection form on $V_Q$:
$\|b_Q(u, u, \cdot)\|_{V_Q'} \le c_Q C_L \|J_Q u\|_{H_Q} \|u\|_{V_Q}$. -/
theorem norm_boxConvectionForm_diag_le (a b : Fin 2 → ℝ) (u : boxEnergySpace a b) :
    ‖boxConvectionForm a b u u‖ ≤
      boxConvectionConst * boxLadyzhenskayaConst * ‖boxVelocityProj a b u‖ * ‖u‖ := by
  have hC : 0 ≤ boxConvectionConst * boxLadyzhenskayaConst * ‖boxVelocityProj a b u‖ * ‖u‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg boxConvectionConst_pos.le boxLadyzhenskayaConst_nonneg)
      (norm_nonneg _)) (norm_nonneg _)
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun φ ↦ ?_
  rw [Real.norm_eq_abs, boxConvectionForm_skew a b u u φ, abs_neg]
  calc
    |boxConvectionForm a b u φ u|
        ≤ boxConvectionConst * ‖boxL4Map a b u‖ * ‖boxGradProj a b φ‖ * ‖boxL4Map a b u‖ :=
          abs_boxConvectionForm_le a b u φ u
    _ = boxConvectionConst * ‖boxL4Map a b u‖ ^ 2 * ‖boxGradProj a b φ‖ := by ring
    _ ≤ boxConvectionConst *
          (boxLadyzhenskayaConst * ‖boxVelocityProj a b u‖ * ‖boxGradProj a b u‖) *
          ‖boxGradProj a b φ‖ := by
          gcongr
          · exact boxConvectionConst_pos.le
          · exact norm_boxL4Map_sq_le a b u
    _ ≤ boxConvectionConst * (boxLadyzhenskayaConst * ‖boxVelocityProj a b u‖ * ‖u‖) * ‖φ‖ := by
          have h1 : 0 ≤ boxConvectionConst := boxConvectionConst_pos.le
          have h2 : 0 ≤ boxLadyzhenskayaConst * ‖boxVelocityProj a b u‖ :=
            mul_nonneg boxLadyzhenskayaConst_nonneg (norm_nonneg _)
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (norm_boxGradProj_apply_le a b u) h2) h1)
            (norm_boxGradProj_apply_le a b φ) (norm_nonneg _)
            (mul_nonneg h1 (mul_nonneg h2 (norm_nonneg _)))
    _ = boxConvectionConst * boxLadyzhenskayaConst * ‖boxVelocityProj a b u‖ * ‖u‖ * ‖φ‖ := by ring

/-- Packaged two-dimensional Ladyzhenskaya estimate and trilinear convection form on a rectangle
$Q = [a_1, b_1] \times [a_2, b_2] \subset \mathbb{R}^2$. -/
theorem exists_box_ladyzhenskaya_convection (a b : Fin 2 → ℝ) :
    ∃ (C_L : ℝ) (R_Q : boxEnergySpace a b →L[ℝ] BoxL4Vec a b)
      (b_Q : boxEnergySpace a b →L[ℝ] boxEnergySpace a b →L[ℝ] boxEnergySpace a b →L[ℝ] ℝ)
      (c_Q : ℝ),
      0 ≤ C_L ∧
      0 < c_Q ∧
      (∀ u : boxEnergySpace a b, ∀ᵐ x ∂(boxMeasure a b),
        R_Q u x = (boxVelocityProj a b u : BoxL2Vec a b) x) ∧
      (∀ u : boxEnergySpace a b,
        ‖R_Q u‖ ^ 2 ≤ C_L * ‖boxVelocityProj a b u‖ * ‖boxGradProj a b u‖) ∧
      (∀ u v w : boxEnergySpace a b,
        b_Q u v w = ∫ x in boxIcc a b,
          ∑ i : Fin 2, ∑ j : Fin 2,
            (R_Q u x) j * (boxGradProj a b v x) (i, j) * (R_Q w x) i) ∧
      (∀ (u v w : EuclVec 2 → EuclVec 2) (Du Dv Dw : EuclVec 2 → EuclMat 2)
        (hu : IsBoxSolenoidalCore a b u Du)
        (hv : IsBoxSolenoidalCore a b v Dv)
        (hw : IsBoxSolenoidalCore a b w Dw),
        b_Q hu.toEnergySpace hv.toEnergySpace hw.toEnergySpace =
          ∫ x in boxIcc a b, ⟪fderiv ℝ v x (u x), w x⟫_ℝ) ∧
      (∀ u v w : boxEnergySpace a b,
        |b_Q u v w| ≤ c_Q * ‖R_Q u‖ * ‖boxGradProj a b v‖ * ‖R_Q w‖) ∧
      (∀ u v w : boxEnergySpace a b, b_Q u v w = -b_Q u w v) ∧
      (∀ u : boxEnergySpace a b,
        ‖b_Q u u‖ ≤ c_Q * C_L * ‖boxVelocityProj a b u‖ * ‖u‖) := by
  exact ⟨boxLadyzhenskayaConst, boxL4Map a b, boxConvectionForm a b, boxConvectionConst,
    boxLadyzhenskayaConst_nonneg, boxConvectionConst_pos,
    ae_boxL4Map_eq_boxVelocityProj a b, norm_boxL4Map_sq_le a b,
    boxConvectionForm_apply a b,
    fun _ _ _ _ _ _ hu hv hw ↦ boxConvectionForm_toEnergySpace a b hu hv hw,
    abs_boxConvectionForm_le a b, boxConvectionForm_skew a b,
    norm_boxConvectionForm_diag_le a b⟩

/-! ### 4. Poincaré Inequality and Forcing Absorption on a Rectangle -/

/-- Rectangular Poincaré constant $C_Q \ge 0$ on $Q = [a_1, b_1] \times [a_2, b_2] \subset
\mathbb{R}^2$. -/
@[expose] noncomputable def boxPoincareConst (a b : Fin 2 → ℝ) : ℝ :=
  (MeasureTheory.SNormLESNormFDerivOfEqConst (EuclVec 2) (volume : Measure (EuclVec 2)) 1 : ℝ) *
    Real.sqrt ((volume (boxIcc a b)).toReal)

/-- Definitional unfolding of `boxPoincareConst`. -/
theorem boxPoincareConst_def (a b : Fin 2 → ℝ) :
    boxPoincareConst a b =
      (MeasureTheory.SNormLESNormFDerivOfEqConst
          (EuclVec 2) (volume : Measure (EuclVec 2)) 1 : ℝ) *
        Real.sqrt ((volume (boxIcc a b)).toReal) := by
  rfl

/-- The Poincaré constant `boxPoincareConst a b` is nonnegative. -/
theorem boxPoincareConst_nonneg (a b : Fin 2 → ℝ) : 0 ≤ boxPoincareConst a b := by
  exact mul_nonneg (NNReal.coe_nonneg _) (Real.sqrt_nonneg _)

private theorem norm_core_l2_le_poincare (a b : Fin 2 → ℝ)
    {u : EuclVec 2 → EuclVec 2} {Du : EuclVec 2 → EuclMat 2}
    (h : IsBoxSolenoidalCore a b u Du) :
    ‖h.memLp_vel.toLp u‖ ≤ boxPoincareConst a b * ‖h.memLp_grad.toLp Du‖ := by
  obtain ⟨hu_c1, hu_cs, hu_ts, hDu_int, _, _, _, hDu_lp⟩ := isBoxSolenoidalCore_iff.mp h
  have hrank : Module.finrank ℝ (EuclVec 2) = 2 := finrank_euclideanSpace_fin
  have hgns := MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq (F := EuclVec 2)
    (μ := (volume : Measure (EuclVec 2))) hu_c1 hu_cs (p := 1) (p' := 2) le_rfl
    (by rw [hrank]; norm_num) (by rw [hrank]; norm_num)
  let C_gns : ℝ≥0 :=
    MeasureTheory.SNormLESNormFDerivOfEqConst (EuclVec 2) (volume : Measure (EuclVec 2)) 1
  have hfd_supp : Function.support (fderiv ℝ u) ⊆ boxIcc a b := by
    intro x hx
    by_contra hxQ
    have hu_ev : u =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hxQ (hu_ts hm)
    exact hx (hu_ev.fderiv_eq.trans (fderiv_const_apply (0 : EuclVec 2)))
  have h_restr_fd : eLpNorm (fderiv ℝ u) 1 (volume : Measure (EuclVec 2)) =
      eLpNorm (fderiv ℝ u) 1 (boxMeasure a b) := by
    rw [boxMeasure_def, eLpNorm_restrict_eq_of_support_subset
      (hu_c1.continuous_fderiv one_ne_zero).aestronglyMeasurable hfd_supp]
  have hfd_le_Du : eLpNorm (fderiv ℝ u) 1 (boxMeasure a b) ≤ eLpNorm Du 1 (boxMeasure a b) := by
    refine eLpNorm_mono_ae (hu_c1.continuous_fderiv one_ne_zero).aestronglyMeasurable ?_
    filter_upwards [ae_mem_boxInterior a b] with x hx
    rw [← hDu_int x hx]
    exact norm_opNorm_le_norm_jacobianMatrix (fderiv ℝ u x)
  have hDu_cs : eLpNorm Du 1 (boxMeasure a b) ≤
      eLpNorm Du 2 (boxMeasure a b) * (volume (boxIcc a b)) ^ (1 / (2 : ℝ)) := by
    have hcmp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos
      (f := Du) (μ := boxMeasure a b) (p := 1) (q := 2) (by norm_num) zero_lt_one
    have huniv : boxMeasure a b Set.univ = volume (boxIcc a b) := by
      rw [boxMeasure_def, Measure.restrict_apply_univ]
    have hexp : 1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = 1 / (2 : ℝ) := by norm_num
    simpa only [huniv, hexp] using hcmp
  have henn : eLpNorm u 2 (boxMeasure a b) ≤
      (C_gns : ℝ≥0∞) * (volume (boxIcc a b)) ^ (1 / (2 : ℝ)) * eLpNorm Du 2 (boxMeasure a b) := by
    calc
      eLpNorm u 2 (boxMeasure a b)
          ≤ eLpNorm u 2 (volume : Measure (EuclVec 2)) := by
            rw [boxMeasure_def]; exact eLpNorm_restrict_le u 2 volume (boxIcc a b)
      _ ≤ C_gns * eLpNorm (fderiv ℝ u) 1 (volume : Measure (EuclVec 2)) := by
            simpa [C_gns] using hgns
      _ = C_gns * eLpNorm (fderiv ℝ u) 1 (boxMeasure a b) := by rw [h_restr_fd]
      _ ≤ C_gns * eLpNorm Du 1 (boxMeasure a b) := by gcongr
      _ ≤ C_gns * (eLpNorm Du 2 (boxMeasure a b) * (volume (boxIcc a b)) ^ (1 / (2 : ℝ))) := by
            gcongr
      _ = (C_gns : ℝ≥0∞) * (volume (boxIcc a b)) ^ (1 / (2 : ℝ)) *
            eLpNorm Du 2 (boxMeasure a b) := by ring
  have hvol_fin : (volume (boxIcc a b)) ^ (1 / (2 : ℝ)) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (volume_boxIcc_lt_top a b).ne
  have hfin : (C_gns : ℝ≥0∞) * (volume (boxIcc a b)) ^ (1 / (2 : ℝ)) *
      eLpNorm Du 2 (boxMeasure a b) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hvol_fin) hDu_lp.eLpNorm_lt_top.ne
  have hreal := ENNReal.toReal_mono hfin henn
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ← Real.sqrt_eq_rpow] at hreal
  rw [Lp.norm_toLp, Lp.norm_toLp]
  simpa only [boxPoincareConst_def, C_gns, ENNReal.coe_toReal] using hreal

/-- Rectangular Poincaré inequality on $V_Q$:
$\|J_Q v\|_{H_Q} \le C_Q \|G_Q v\|_{L^2(Q)}$ for every $v \in V_Q$. -/
theorem norm_boxVelocityProj_le_poincare (a b : Fin 2 → ℝ) (v : boxEnergySpace a b) :
    ‖boxVelocityProj a b v‖ ≤ boxPoincareConst a b * ‖boxGradProj a b v‖ := by
  have hclosed : IsClosed {w : boxEnergySpace a b |
      ‖boxVelocityProj a b w‖ ≤ boxPoincareConst a b * ‖boxGradProj a b w‖} :=
    isClosed_le (boxVelocityProj a b).continuous.norm
      (continuous_const.mul (boxGradProj a b).continuous.norm)
  refine (denseRange_boxCoreSpanInclusion a b).induction_on v hclosed fun p ↦ ?_
  obtain ⟨u, Du, h, hp_eq⟩ := exists_core_rep_of_mem_span p.2
  change ‖p.1.fst‖ ≤ boxPoincareConst a b * ‖p.1.snd‖
  rw [← hp_eq]
  exact norm_core_l2_le_poincare a b h

/-- Graph-gradient norm bound deduced from any Poincaré constant $C_Q \ge 0$ on $V_Q$:
$\|v\|_{V_Q} \le \sqrt{1 + C_Q^2}\,\|G_Q v\|_{L^2(Q)}$. -/
theorem norm_boxEnergySpace_le_of_poincare {d : ℕ} (a b : Fin d → ℝ)
    {C_Q : ℝ} (hC : 0 ≤ C_Q)
    (hP : ∀ v : boxEnergySpace a b, ‖boxVelocityProj a b v‖ ≤ C_Q * ‖boxGradProj a b v‖)
    (v : boxEnergySpace a b) :
    ‖v‖ ≤ Real.sqrt (1 + C_Q ^ 2) * ‖boxGradProj a b v‖ := by
  have hvel_sq : ‖boxVelocityProj a b v‖ ^ 2 ≤ C_Q ^ 2 * ‖boxGradProj a b v‖ ^ 2 := by
    have h1 := hP v
    have h2 : 0 ≤ C_Q * ‖boxGradProj a b v‖ := mul_nonneg hC (norm_nonneg _)
    calc
      ‖boxVelocityProj a b v‖ ^ 2 ≤ (C_Q * ‖boxGradProj a b v‖) ^ 2 := by
            nlinarith [norm_nonneg (boxVelocityProj a b v)]
      _ = C_Q ^ 2 * ‖boxGradProj a b v‖ ^ 2 := mul_pow _ _ _
  have hsq : ‖v‖ ^ 2 ≤ (Real.sqrt (1 + C_Q ^ 2) * ‖boxGradProj a b v‖) ^ 2 := by
    rw [norm_boxEnergySpace_sq, mul_pow, Real.sq_sqrt (by positivity)]
    linarith
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

/-- Specialization of `norm_boxEnergySpace_le_of_poincare` to `boxPoincareConst a b` in dimension
$2$. -/
theorem norm_boxEnergySpace_le_poincare (a b : Fin 2 → ℝ) (v : boxEnergySpace a b) :
    ‖v‖ ≤ Real.sqrt (1 + boxPoincareConst a b ^ 2) * ‖boxGradProj a b v‖ := by
  exact norm_boxEnergySpace_le_of_poincare a b (boxPoincareConst_nonneg a b)
    (norm_boxVelocityProj_le_poincare a b) v

/-- Young-inequality forcing absorption on $V_Q$ deduced from any Poincaré constant $C_Q \ge 0$:
if $|\mathcal{F}(w)| \le f \|w\|_{V_Q}$ with $f \ge 0$, then
$2 \mathcal{F}(v) \le (1 + C_Q^2) f^2 + \|G_Q v\|_{L^2(Q)}^2$. -/
theorem two_mul_dual_apply_le_of_poincare {d : ℕ} (a b : Fin d → ℝ)
    {C_Q : ℝ} (hC : 0 ≤ C_Q)
    (hP : ∀ v : boxEnergySpace a b, ‖boxVelocityProj a b v‖ ≤ C_Q * ‖boxGradProj a b v‖)
    (ℱ : StrongDual ℝ (boxEnergySpace a b)) {f : ℝ} (hf : 0 ≤ f)
    (hℱ : ∀ w : boxEnergySpace a b, |ℱ w| ≤ f * ‖w‖)
    (v : boxEnergySpace a b) :
    2 * ℱ v ≤ (1 + C_Q ^ 2) * f ^ 2 + ‖boxGradProj a b v‖ ^ 2 := by
  let A : ℝ := Real.sqrt (1 + C_Q ^ 2) * f
  let B : ℝ := ‖boxGradProj a b v‖
  have hA_sq : A ^ 2 = (1 + C_Q ^ 2) * f ^ 2 := by
    dsimp [A]; rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hv_le := norm_boxEnergySpace_le_of_poincare a b hC hP v
  calc
    2 * ℱ v ≤ 2 * |ℱ v| := by linarith [le_abs_self (ℱ v)]
    _ ≤ 2 * (f * ‖v‖) := by gcongr; exact hℱ v
    _ ≤ 2 * (f * (Real.sqrt (1 + C_Q ^ 2) * B)) := by gcongr
    _ = 2 * A * B := by dsimp [A]; ring
    _ ≤ A ^ 2 + B ^ 2 := by nlinarith [sq_nonneg (A - B)]
    _ = (1 + C_Q ^ 2) * f ^ 2 + ‖boxGradProj a b v‖ ^ 2 := by rw [hA_sq]

/-- Specialization of `two_mul_dual_apply_le_of_poincare` to `boxPoincareConst a b` in dimension
$2$. -/
theorem two_mul_dual_apply_le_poincare (a b : Fin 2 → ℝ)
    (ℱ : StrongDual ℝ (boxEnergySpace a b)) {f : ℝ} (hf : 0 ≤ f)
    (hℱ : ∀ w : boxEnergySpace a b, |ℱ w| ≤ f * ‖w‖)
    (v : boxEnergySpace a b) :
    2 * ℱ v ≤ (1 + boxPoincareConst a b ^ 2) * f ^ 2 + ‖boxGradProj a b v‖ ^ 2 := by
  exact two_mul_dual_apply_le_of_poincare a b (boxPoincareConst_nonneg a b)
    (norm_boxVelocityProj_le_poincare a b) ℱ hf hℱ v

/-- Packaged Poincaré inequality, graph-gradient bound, and forcing estimate on a rectangle
$Q = [a_1, b_1] \times [a_2, b_2] \subset \mathbb{R}^2$. -/
theorem exists_box_poincare (a b : Fin 2 → ℝ) :
    ∃ C_Q : ℝ, 0 ≤ C_Q ∧
      (∀ v : boxEnergySpace a b, ‖boxVelocityProj a b v‖ ≤ C_Q * ‖boxGradProj a b v‖) ∧
      (∀ v : boxEnergySpace a b, ‖v‖ ≤ Real.sqrt (1 + C_Q ^ 2) * ‖boxGradProj a b v‖) ∧
      (∀ (ℱ : StrongDual ℝ (boxEnergySpace a b)) (f : ℝ), 0 ≤ f →
        (∀ w : boxEnergySpace a b, |ℱ w| ≤ f * ‖w‖) →
        ∀ v : boxEnergySpace a b,
          2 * ℱ v ≤ (1 + C_Q ^ 2) * f ^ 2 + ‖boxGradProj a b v‖ ^ 2) := by
  exact ⟨boxPoincareConst a b, boxPoincareConst_nonneg a b,
    norm_boxVelocityProj_le_poincare a b,
    norm_boxEnergySpace_le_poincare a b,
    fun ℱ _ hf hℱ v ↦ two_mul_dual_apply_le_poincare a b ℱ hf hℱ v⟩

/-! ### 5. Smooth Stream-Function Solenoidal Non-Vacuity Engine -/

private noncomputable def streamRotCLM : (EuclVec 2 →L[ℝ] ℝ) →L[ℝ] EuclVec 2 :=
  let e₀ : EuclVec 2 := EuclideanSpace.single 0 1
  let e₁ : EuclVec 2 := EuclideanSpace.single 1 1
  ContinuousLinearMap.smulRight (ContinuousLinearMap.apply ℝ ℝ e₁) e₀ -
    ContinuousLinearMap.smulRight (ContinuousLinearMap.apply ℝ ℝ e₀) e₁

private theorem streamRotCLM_apply_zero (L : EuclVec 2 →L[ℝ] ℝ) :
    streamRotCLM L 0 = L (EuclideanSpace.single 1 1) := by
  simp [streamRotCLM]

private theorem streamRotCLM_apply_one (L : EuclVec 2 →L[ℝ] ℝ) :
    streamRotCLM L 1 = -L (EuclideanSpace.single 0 1) := by
  simp [streamRotCLM]

/-- Every nonempty open subset $\Omega \subset Q^\circ \subset \mathbb{R}^2$ supports a smooth,
compactly supported, divergence-free core field $(u, Du)$ in `IsBoxSolenoidalCore a b` with
strictly positive $L^2(Q)$ energy. -/
theorem exists_nonzero_solenoidal_core_supported_in_open (a b : Fin 2 → ℝ)
    {Ω : Set (EuclVec 2)} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    (hΩ_sub : Ω ⊆ boxInterior a b) :
    ∃ (u : EuclVec 2 → EuclVec 2) (Du : EuclVec 2 → EuclMat 2),
      ContDiff ℝ ∞ u ∧
      HasCompactSupport u ∧
      tsupport u ⊆ Ω ∧
      IsBoxSolenoidalCore a b u Du ∧
      (∀ x, jacobianMatrix (fderiv ℝ u x) = Du x) ∧
      0 < ∫ x in boxIcc a b, ‖u x‖ ^ 2 := by
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  obtain ⟨R, hR, hball_R⟩ := Metric.isOpen_iff.mp hΩ_open x₀ hx₀
  let r : ℝ := R / 2
  have hr : 0 < r := half_pos hR
  have hcball_sub : Metric.closedBall x₀ r ⊆ Ω := fun x hx ↦
    hball_R (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt (half_lt_self hR)))
  let ψ : ContDiffBump x₀ :=
    { rIn := r / 2, rOut := r, rIn_pos := half_pos hr, rIn_lt_rOut := half_lt_self hr }
  have hψ_smooth : ContDiff ℝ ∞ (ψ : EuclVec 2 → ℝ) := ψ.contDiff
  have hψ_fd_smooth : ContDiff ℝ ∞ (fderiv ℝ (ψ : EuclVec 2 → ℝ)) :=
    hψ_smooth.fderiv_right (m := ∞) (by simp)
  let u : EuclVec 2 → EuclVec 2 := fun x ↦ streamRotCLM (fderiv ℝ (ψ : EuclVec 2 → ℝ) x)
  let Du : EuclVec 2 → EuclMat 2 := fun x ↦ jacobianMatrix (fderiv ℝ u x)
  have hu_smooth : ContDiff ℝ ∞ u := streamRotCLM.contDiff.comp hψ_fd_smooth
  have hu_c1 : ContDiff ℝ 1 u := hu_smooth.of_le (by simp)
  have hu_supp_ball : Function.support u ⊆ Metric.closedBall x₀ r := by
    intro x hx
    by_contra hx_ball
    have hx_ts : x ∉ tsupport (ψ : EuclVec 2 → ℝ) := by rwa [ψ.tsupport_eq]
    have hψ_ev : (ψ : EuclVec 2 → ℝ) =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx_ts
    have hfd0 : fderiv ℝ (ψ : EuclVec 2 → ℝ) x = 0 :=
      hψ_ev.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))
    exact hx (by simp [u, hfd0])
  have hu_ts_ball : tsupport u ⊆ Metric.closedBall x₀ r :=
    closure_minimal hu_supp_ball Metric.isClosed_closedBall
  have hu_ts_Ω : tsupport u ⊆ Ω := hu_ts_ball.trans hcball_sub
  have hu_cs : HasCompactSupport u :=
    (isCompact_closedBall x₀ r).of_isClosed_subset (isClosed_tsupport u) hu_ts_ball
  have hDu_cs : HasCompactSupport Du :=
    (hu_cs.fderiv ℝ).comp_left (map_zero (jacobianMatrixCLM 2))
  have hDu_cont : Continuous Du :=
    (jacobianMatrixCLM 2).continuous.comp (hu_c1.continuous_fderiv one_ne_zero)
  have hu_div : ∀ x : EuclVec 2, divergenceAt (fderiv ℝ u x) = 0 := by
    intro x
    let e₀ : EuclVec 2 := EuclideanSpace.single 0 1
    let e₁ : EuclVec 2 := EuclideanSpace.single 1 1
    have hfd_u : fderiv ℝ u x = streamRotCLM.comp (fderiv ℝ (fderiv ℝ (ψ : EuclVec 2 → ℝ)) x) := by
      change fderiv ℝ (streamRotCLM ∘ fderiv ℝ (ψ : EuclVec 2 → ℝ)) x = _
      rw [fderiv_comp x streamRotCLM.differentiableAt (hψ_fd_smooth.differentiable (by simp) x),
        streamRotCLM.fderiv]
    have hsymm : IsSymmSndFDerivAt ℝ (ψ : EuclVec 2 → ℝ) x :=
      hψ_smooth.contDiffAt.isSymmSndFDerivAt (by simp)
    rw [divergenceAt_def, Fin.sum_univ_two, hfd_u]
    simp only [ContinuousLinearMap.comp_apply, streamRotCLM_apply_zero, streamRotCLM_apply_one]
    linarith [hsymm.eq e₀ e₁]
  have hu_face : ∀ x ∈ boxFaces a b, u x = 0 := by
    intro x hx
    by_contra hux
    have hx_int : x ∈ boxInterior a b :=
      hΩ_sub (hu_ts_Ω (subset_tsupport u (Function.mem_support.mpr hux)))
    have hx_diff : x ∈ boxIcc a b \ boxInterior a b := by
      rwa [boxIcc_diff_boxInterior_eq_boxFaces]
    exact hx_diff.2 hx_int
  have hcore : IsBoxSolenoidalCore a b u Du := by
    rw [isBoxSolenoidalCore_iff]
    refine ⟨hu_c1, hu_cs, hu_ts_Ω.trans (hΩ_sub.trans (boxInterior_subset_boxIcc a b)),
      fun x _ ↦ rfl, hu_face, fun x _ ↦ ?_,
      hu_c1.continuous.memLp_of_hasCompactSupport hu_cs,
      hDu_cont.memLp_of_hasCompactSupport hDu_cs⟩
    dsimp [Du]
    exact hu_div x
  have hu_not_zero : ∃ y₀ : EuclVec 2, u y₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hfd_zero : ∀ x : EuclVec 2, fderiv ℝ (ψ : EuclVec 2 → ℝ) x = 0 := by
      intro x
      ext v
      have h0 : fderiv ℝ (ψ : EuclVec 2 → ℝ) x (EuclideanSpace.single 1 1) = 0 := by
        simpa [u, streamRotCLM_apply_zero] using congrArg (fun z : EuclVec 2 ↦ z 0) (hall x)
      have h1 : fderiv ℝ (ψ : EuclVec 2 → ℝ) x (EuclideanSpace.single 0 1) = 0 := by
        simpa [u, streamRotCLM_apply_one] using congrArg (fun z : EuclVec 2 ↦ z 1) (hall x)
      have hv_eq : v = v 0 • (EuclideanSpace.single 0 (1 : ℝ) : EuclVec 2) +
          v 1 • (EuclideanSpace.single 1 (1 : ℝ) : EuclVec 2) := by
        ext i; fin_cases i <;> simp
      rw [hv_eq, map_add, map_smul, map_smul, h1, h0]; simp
    let x₁ : EuclVec 2 := x₀ + r • (EuclideanSpace.single 0 (1 : ℝ) : EuclVec 2)
    have hψ_x₀ : ψ x₀ = 1 :=
      ψ.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hr).le)
    have hdist_x₁ : dist x₁ x₀ = r := by
      simp [x₁, dist_eq_norm, norm_smul, abs_of_pos hr, PiLp.norm_single]
    have hψ_x₁ : ψ x₁ = 0 := ψ.zero_of_le_dist (by rw [hdist_x₁])
    have heq := is_const_of_fderiv_eq_zero (hψ_smooth.differentiable (by simp)) hfd_zero x₀ x₁
    linarith
  obtain ⟨y₀, hy₀⟩ := hu_not_zero
  let g : EuclVec 2 → ℝ := fun x ↦ ‖u x‖ ^ 2
  have hg_cont : Continuous g := (hu_c1.continuous.norm).pow 2
  have hg_int : IntegrableOn g (boxIcc a b) :=
    hg_cont.continuousOn.integrableOn_compact (isCompact_boxIcc a b)
  have hg_supp_sub : Function.support g ⊆ boxIcc a b := fun x hx ↦
    (hΩ_sub.trans (boxInterior_subset_boxIcc a b))
      (hu_ts_Ω (subset_tsupport u (Function.mem_support.mpr fun h0 ↦ hx (by simp [g, h0]))))
  have hpos : 0 < ∫ x in boxIcc a b, g x := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun x ↦ sq_nonneg (‖u x‖)) hg_int,
      Set.inter_eq_self_of_subset_left hg_supp_sub]
    exact IsOpen.measure_pos volume hg_cont.isOpen_support
      ⟨y₀, Function.mem_support.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hy₀))⟩
  exact ⟨u, Du, hu_smooth, hu_cs, hu_ts_Ω, hcore, fun _ ↦ rfl, hpos⟩

/-- The open interior `boxInterior a b` of a rectangle is nonempty whenever `∀ i, a i < b i`. -/
theorem boxInterior_nonempty_of_lt {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) :
    (boxInterior a b).Nonempty := by
  refine ⟨(EuclideanSpace.equiv (Fin d) ℝ).symm (fun i ↦ (a i + b i) / 2), fun i ↦ ?_⟩
  change a i < (a i + b i) / 2 ∧ (a i + b i) / 2 < b i
  constructor <;> linarith [hab i]

/-- On any nondegenerate rectangle $Q \subset \mathbb{R}^2$ (`∀ i, a i < b i`), the solenoidal
energy space $V_Q$ contains an element $v \ne 0$ whose $H_Q$ velocity projection $J_Q v$ and
$L^4(Q)$ realization $R_Q v$ are both nonzero. -/
theorem exists_ne_zero_boxEnergySpace (a b : Fin 2 → ℝ) (hab : ∀ i, a i < b i) :
    ∃ v : boxEnergySpace a b,
      v ≠ 0 ∧ boxVelocityProj a b v ≠ 0 ∧ boxL4Map a b v ≠ 0 := by
  obtain ⟨u, Du, _, _, _, hcore, _, hpos⟩ :=
    exists_nonzero_solenoidal_core_supported_in_open a b (isOpen_boxInterior a b)
      (boxInterior_nonempty_of_lt hab) Subset.rfl
  let v := hcore.toEnergySpace
  have hnorm_sq : ‖boxVelocityProj a b v‖ ^ 2 = ∫ x in boxIcc a b, ‖u x‖ ^ 2 := by
    change ‖(boxVelocityProj a b v : BoxL2Vec a b)‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂(boxMeasure a b)
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ae_boxVelocityProj_toEnergySpace hcore] with x hx
    rw [hx, real_inner_self_eq_norm_sq]
  have hJ_ne : boxVelocityProj a b v ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero, zero_pow two_ne_zero] at hnorm_sq; linarith
  have hv_ne : v ≠ 0 := fun h0 ↦ hJ_ne (by rw [h0, map_zero])
  have hR_ne : boxL4Map a b v ≠ 0 := by
    intro h0
    apply hJ_ne
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [ae_boxL4Map_eq_boxVelocityProj a b v,
      Lp.coeFn_zero (EuclVec 2) 4 (boxMeasure a b),
      Lp.coeFn_zero (EuclVec 2) 2 (boxMeasure a b)] with x hx1 hx4 hx2
    rw [h0] at hx1
    exact hx1.symm.trans (hx4.trans hx2.symm)
  exact ⟨v, hv_ne, hJ_ne, hR_ne⟩

end Papers.arxiv_2609_33033
