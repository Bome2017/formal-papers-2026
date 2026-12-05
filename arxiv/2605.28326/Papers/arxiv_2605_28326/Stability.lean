module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satoshi Kanno, Rei Nishimura, Hiroshi
   Yamauchi, Yoshi-aki Shimada, "Gauge Geometry of Hodge Zero-Mode Transport in
   Parameter-Dependent Topological Data Analysis", arXiv:2605.28326v1,
   https://arxiv.org/abs/2605.28326. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Papers.arxiv_2605_28326.RieszProjection

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Quantitative Stability on Regular Regions

Formalizes the `C^0`, `C^1`, and `C^2` uniform norms on a parameter region `U`, the Lipschitz
stability bounds for the zero-mode projection, its Fréchet derivative, and the intrinsic
projection curvature on regular regions with a uniform spectral gap, together with the combined
quantitative stability theorem and a non-flat Bloch-sphere regular-region witness from
arXiv:2605.28326v1 (§3.5 and Appendix B).

All proofs rely only on standard Lean axioms.
-/

open scoped ComplexConjugate Topology ContDiff
open Filter Metric Set

namespace Papers.arxiv_2605_28326

public section

/-! ## `C^0`, `C^1`, and `C^2` Uniform Norms on a Region -/

section UniformNorms

variable {E : Type*}

/-- The uniform `C^0` norm of a map `f : E → G` on a region `U ⊆ E`. -/
noncomputable def c0Norm (U : Set E) {G : Type*} [SeminormedAddCommGroup G] (f : E → G) : ℝ :=
  sSup ((fun x ↦ ‖f x‖) '' U)

theorem c0Norm_def (U : Set E) {G : Type*} [SeminormedAddCommGroup G] (f : E → G) :
    c0Norm U f = sSup ((fun x ↦ ‖f x‖) '' U) := by rfl

/-- The uniform `C^0` norm is always nonnegative. -/
theorem c0Norm_nonneg (U : Set E) {G : Type*} [SeminormedAddCommGroup G] (f : E → G) :
    0 ≤ c0Norm U f := by
  rw [c0Norm_def]
  exact Real.sSup_nonneg (by rintro _ ⟨x, _, rfl⟩; exact norm_nonneg (f x))

/-- Pointwise norm control by `c0Norm` when `‖f ·‖` is bounded above on `U`. -/
theorem norm_le_c0Norm {U : Set E} {G : Type*} [SeminormedAddCommGroup G] {f : E → G}
    (hb : BddAbove ((fun x ↦ ‖f x‖) '' U)) {x : E} (hx : x ∈ U) :
    ‖f x‖ ≤ c0Norm U f := by
  rw [c0Norm_def]; exact le_csSup hb ⟨x, hx, rfl⟩

/-- Upper bound on `c0Norm` from a uniform pointwise bound on `U`. -/
theorem c0Norm_le_of_forall_le {U : Set E} {G : Type*} [SeminormedAddCommGroup G] {f : E → G}
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ x ∈ U, ‖f x‖ ≤ C) :
    c0Norm U f ≤ C := by
  rw [c0Norm_def]; exact Real.sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact h x hx) hC

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The uniform `C^1` norm of `f : E → G` on a region `U ⊆ E`. -/
noncomputable def c1Norm (U : Set E) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : E → G) : ℝ :=
  c0Norm U f + c0Norm U (fderiv ℝ f)

theorem c1Norm_def (U : Set E) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (f : E → G) :
    c1Norm U f = c0Norm U f + c0Norm U (fderiv ℝ f) := by rfl

/-- The uniform `C^2` norm of `f : E → G` on a region `U ⊆ E`. -/
noncomputable def c2Norm (U : Set E) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : E → G) : ℝ :=
  c1Norm U f + c0Norm U (iteratedFDeriv ℝ 2 f)

theorem c2Norm_def (U : Set E) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (f : E → G) :
    c2Norm U f = c1Norm U f + c0Norm U (iteratedFDeriv ℝ 2 f) := by rfl

/-- Uniform boundedness of the `C^0`, `C^1`, and `C^2` norms of `f` on `U`. -/
def HasBoundedC2Norm (U : Set E) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : E → G) : Prop :=
  BddAbove ((fun x ↦ ‖f x‖) '' U) ∧
  BddAbove ((fun x ↦ ‖fderiv ℝ f x‖) '' U) ∧
  BddAbove ((fun x ↦ ‖iteratedFDeriv ℝ 2 f x‖) '' U)

theorem hasBoundedC2Norm_def (U : Set E) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : E → G) :
    HasBoundedC2Norm U f =
      (BddAbove ((fun x ↦ ‖f x‖) '' U) ∧
        BddAbove ((fun x ↦ ‖fderiv ℝ f x‖) '' U) ∧
        BddAbove ((fun x ↦ ‖iteratedFDeriv ℝ 2 f x‖) '' U)) := by rfl

@[simp]
theorem hasBoundedC2Norm_iff (U : Set E) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : E → G) :
    HasBoundedC2Norm U f ↔
      BddAbove ((fun x ↦ ‖f x‖) '' U) ∧
      BddAbove ((fun x ↦ ‖fderiv ℝ f x‖) '' U) ∧
      BddAbove ((fun x ↦ ‖iteratedFDeriv ℝ 2 f x‖) '' U) := by rfl

/-- The `C^0` norm is bounded by the `C^1` norm. -/
theorem c0Norm_le_c1Norm (U : Set E) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : E → G) :
    c0Norm U f ≤ c1Norm U f := by
  rw [c1Norm_def]; exact le_add_of_nonneg_right (c0Norm_nonneg U (fderiv ℝ f))

/-- The `C^0` norm of `fderiv ℝ f` is bounded by the `C^1` norm of `f`. -/
theorem c0Norm_fderiv_le_c1Norm (U : Set E) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : E → G) :
    c0Norm U (fderiv ℝ f) ≤ c1Norm U f := by
  rw [c1Norm_def]; exact le_add_of_nonneg_left (c0Norm_nonneg U f)

/-- The `C^1` norm is bounded by the `C^2` norm. -/
theorem c1Norm_le_c2Norm (U : Set E) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : E → G) :
    c1Norm U f ≤ c2Norm U f := by
  rw [c2Norm_def]; exact le_add_of_nonneg_right (c0Norm_nonneg U (iteratedFDeriv ℝ 2 f))

/-- On an open set `U`, `fderiv ℝ (f - g) = fderiv ℝ f - fderiv ℝ g` for `C^1` maps. -/
theorem fderiv_sub_eq_of_contDiffOn {U : Set E} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (hU : IsOpen U) {f g : E → G}
    (hf : ContDiffOn ℝ 1 f U) (hg : ContDiffOn ℝ 1 g U) {x : E} (hx : x ∈ U) :
    fderiv ℝ (fun y ↦ f y - g y) x = fderiv ℝ f x - fderiv ℝ g x :=
  fderiv_sub ((hf.differentiableOn (by decide)).differentiableAt (hU.mem_nhds hx))
    ((hg.differentiableOn (by decide)).differentiableAt (hU.mem_nhds hx))

/-- The difference of two `C^2` maps with bounded `C^2` norms on an open set `U` also has
bounded `C^2` norm on `U`. -/
theorem hasBoundedC2Norm_sub {U : Set E} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hU : IsOpen U) {f g : E → G} (hf : ContDiffOn ℝ 2 f U) (hg : ContDiffOn ℝ 2 g U)
    (hbf : HasBoundedC2Norm U f) (hbg : HasBoundedC2Norm U g) :
    HasBoundedC2Norm U (fun x ↦ f x - g x) := by
  rcases hbf with ⟨⟨M0f, hM0f⟩, ⟨M1f, hM1f⟩, ⟨M2f, hM2f⟩⟩
  rcases hbg with ⟨⟨M0g, hM0g⟩, ⟨M1g, hM1g⟩, ⟨M2g, hM2g⟩⟩
  refine ⟨⟨M0f + M0g, ?_⟩, ⟨M1f + M1g, ?_⟩, ⟨M2f + M2g, ?_⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (norm_sub_le (f x) (g x)).trans (add_le_add (hM0f ⟨x, hx, rfl⟩) (hM0g ⟨x, hx, rfl⟩))
  · rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [fderiv_sub_eq_of_contDiffOn hU (hf.of_le (by norm_num)) (hg.of_le (by norm_num)) hx]
    exact (norm_sub_le _ _).trans (add_le_add (hM1f ⟨x, hx, rfl⟩) (hM1g ⟨x, hx, rfl⟩))
  · rintro _ ⟨x, hx, rfl⟩
    dsimp only
    have hsub : iteratedFDeriv ℝ 2 (fun y ↦ f y - g y) x =
        iteratedFDeriv ℝ 2 f x - iteratedFDeriv ℝ 2 g x :=
      iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := 2)
        (hf.contDiffAt (hU.mem_nhds hx)) (hg.contDiffAt (hU.mem_nhds hx))
    rw [hsub]
    exact (norm_sub_le _ _).trans (add_le_add (hM2f ⟨x, hx, rfl⟩) (hM2g ⟨x, hx, rfl⟩))

end UniformNorms

/-! ## Stability of the Zero-Mode Projection -/

section ProjectionStability

private lemma norm_two_pi_I_inv :
    ‖((2 * (Real.pi : ℂ) * Complex.I)⁻¹ : ℂ)‖ = (2 * Real.pi)⁻¹ := by
  simp

private lemma opNorm_comp₃_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B C : H →L[ℂ] H) : ‖A ∘L B ∘L C‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ := by
  calc ‖A ∘L B ∘L C‖ ≤ ‖A‖ * ‖B ∘L C‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖A‖ * (‖B‖ * ‖C‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ = ‖A‖ * ‖B‖ * ‖C‖ := by ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H]

/-- Pointwise Lipschitz stability of the Riesz zero-mode projection under operator perturbation. -/
theorem norm_rieszZeroProjection_sub_le {L L' : H →L[ℂ] H} {γ : ℝ}
    (hL : HasSpectralGap L γ) (hL' : HasSpectralGap L' γ) :
    ‖rieszZeroProjection L γ - rieszZeroProjection L' γ‖ ≤ (2 / γ) * ‖L - L'‖ := by
  have hγ : 0 < γ := ((hasSpectralGap_iff L γ).mp hL).1
  have hr : 0 ≤ γ / 2 := by linarith
  have hiL := (continuousOn_opResolvent_sphere hL).circleIntegrable hr
  have hiL' := (continuousOn_opResolvent_sphere hL').circleIntegrable hr
  have hsub : rieszZeroProjection L γ - rieszZeroProjection L' γ =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        ∮ z in C((0 : ℂ), γ / 2), opResolvent L z ∘L (L - L') ∘L opResolvent L' z := by
    rw [rieszZeroProjection_def, rieszZeroProjection_def, ← smul_sub,
      ← circleIntegral.integral_sub hiL hiL']
    congr 1
    exact circleIntegral.integral_congr hr (fun z hz ↦
      opResolvent_sub_opResolvent (isUnit_sub_of_hasSpectralGap hL hz)
        (isUnit_sub_of_hasSpectralGap hL' hz))
  rw [hsub, norm_smul, norm_two_pi_I_inv]
  have hint_le :
      ‖∮ z in C((0 : ℂ), γ / 2), opResolvent L z ∘L (L - L') ∘L opResolvent L' z‖ ≤
        2 * Real.pi * (γ / 2) * ((2 / γ) * ‖L - L'‖ * (2 / γ)) :=
    circleIntegral.norm_integral_le_of_norm_le_const hr (fun z hz ↦
      (opNorm_comp₃_le _ _ _).trans (by
        gcongr
        · exact norm_opResolvent_le hL hz
        · exact norm_opResolvent_le hL' hz))
  calc (2 * Real.pi)⁻¹ *
        ‖∮ z in C((0 : ℂ), γ / 2), opResolvent L z ∘L (L - L') ∘L opResolvent L' z‖
      ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * (γ / 2) * ((2 / γ) * ‖L - L'‖ * (2 / γ))) := by gcongr
    _ = (2 / γ) * ‖L - L'‖ := by
        have hpi := Real.pi_ne_zero; have hγ0 := ne_of_gt hγ; field_simp

/-- Pointwise Lipschitz stability of the orthogonal zero-mode projection
`(ker L).starProjection`. -/
theorem norm_starProjection_ker_sub_le {L L' : H →L[ℂ] H} {γ : ℝ}
    (hL : HasSpectralGap L γ) (hL' : HasSpectralGap L' γ) :
    ‖(LinearMap.ker L.toLinearMap).starProjection -
        (LinearMap.ker L'.toLinearMap).starProjection‖ ≤ (2 / γ) * ‖L - L'‖ := by
  rw [← rieszZeroProjection_eq_starProjection hL, ← rieszZeroProjection_eq_starProjection hL']
  exact norm_rieszZeroProjection_sub_le hL hL'

/-- Uniform `C^0` stability of the zero-mode projection on a regular region. -/
theorem c0Norm_zeroModeProjection_sub_le {L L' : E → H →L[ℂ] H} {U : Set E} {γ : ℝ} {m : ℕ}
    (hL : IsRegularRegion L U 2 γ m) (hL' : IsRegularRegion L' U 2 γ m)
    (hbL : HasBoundedC2Norm U L) (hbL' : HasBoundedC2Norm U L') :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      c0Norm U (fun x ↦ (LinearMap.ker (L x).toLinearMap).starProjection -
          (LinearMap.ker (L' x).toLinearMap).starProjection) ≤
        C₀ * c0Norm U (fun x ↦ L x - L' x) := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨1, zero_lt_one, by simp [c0Norm_def]⟩
  · rcases (isRegularRegion_iff L U 2 γ m).mp hL with ⟨hU, hcdL, hgapL, _⟩
    rcases (isRegularRegion_iff L' U 2 γ m).mp hL' with ⟨_, hcdL', hgapL', _⟩
    have hγ : 0 < γ := ((hasSpectralGap_iff (L x₀) γ).mp (hgapL x₀ hx₀)).1
    have hbd := (hasBoundedC2Norm_sub hU hcdL hcdL' hbL hbL').1
    refine ⟨2 / γ, by positivity, c0Norm_le_of_forall_le
      (mul_nonneg (by positivity) (c0Norm_nonneg U _)) (fun x hx ↦ ?_)⟩
    exact (norm_starProjection_ker_sub_le (hgapL x hx) (hgapL' x hx)).trans
      (mul_le_mul_of_nonneg_left (norm_le_c0Norm hbd hx) (by positivity))

end ProjectionStability

/-! ## Stability of the Derivative of the Zero-Mode Projection -/

section DerivativeStability

private lemma resolvent_sandwich_sub {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (R R' A A' : H →L[ℂ] H) :
    R ∘L A ∘L R - R' ∘L A' ∘L R' =
      (R - R') ∘L A ∘L R + R' ∘L (A - A') ∘L R + R' ∘L A' ∘L (R - R') := by
  ext w
  simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, map_sub]
  abel

private lemma circleIntegrable_resolvent_sandwich {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {L : H →L[ℂ] H} {γ : ℝ}
    (hL : HasSpectralGap L γ) (A : H →L[ℂ] H) :
    CircleIntegrable (fun z ↦ opResolvent L z ∘L A ∘L opResolvent L z) 0 (γ / 2) := by
  have hr : 0 ≤ γ / 2 := by linarith [((hasSpectralGap_iff L γ).mp hL).1]
  have hR := continuousOn_opResolvent_sphere hL
  have hmul : ContinuousOn (fun z ↦
      ContinuousLinearMap.mulLeftRight ℝ (H →L[ℂ] H) (opResolvent L z) (opResolvent L z) A)
      (Metric.sphere (0 : ℂ) (γ / 2)) :=
    (ContinuousLinearMap.apply ℝ (H →L[ℂ] H) A).continuous.comp_continuousOn
      (((ContinuousLinearMap.mulLeftRight ℝ (H →L[ℂ] H)).continuous.comp_continuousOn hR).clm_apply
        hR)
  exact (hmul.congr (fun z _ ↦ by
    simp [ContinuousLinearMap.mulLeftRight_apply, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_assoc])).circleIntegrable hr

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H]

private lemma fderiv_starProjection_ker_apply {L : E → H →L[ℂ] H} {U : Set E} {γ : ℝ}
    (hU : IsOpen U) (hL : ContDiffOn ℝ 1 L U) (hgap : ∀ x ∈ U, HasSpectralGap (L x) γ)
    {x : E} (hx : x ∈ U) (v : E) :
    fderiv ℝ (fun y ↦ (LinearMap.ker (L y).toLinearMap).starProjection) x v =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        ∮ z in C((0 : ℂ), γ / 2), opResolvent (L x) z ∘L fderiv ℝ L x v ∘L opResolvent (L x) z := by
  have heq : (fun y ↦ (LinearMap.ker (L y).toLinearMap).starProjection) =ᶠ[𝓝 x]
      (fun y ↦ rieszZeroProjection (L y) γ) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (rieszZeroProjection_eq_starProjection (hgap y hy)).symm
  rw [heq.fderiv_eq]
  exact fderiv_rieszZeroProjection_apply hU le_rfl hL hgap hx v

/-- Uniform pointwise bound on `‖dP_0(x)‖` in terms of `‖dL(x)‖` and the spectral gap `γ`. -/
theorem norm_fderiv_zeroModeProjection_le {L : E → H →L[ℂ] H} {U : Set E} {γ : ℝ}
    (hU : IsOpen U) (hL : ContDiffOn ℝ 1 L U) (hgap : ∀ x ∈ U, HasSpectralGap (L x) γ)
    {x : E} (hx : x ∈ U) :
    ‖fderiv ℝ (fun y ↦ (LinearMap.ker (L y).toLinearMap).starProjection) x‖ ≤
      (2 / γ) * ‖fderiv ℝ L x‖ := by
  have hγ : 0 < γ := ((hasSpectralGap_iff (L x) γ).mp (hgap x hx)).1
  have hr : 0 ≤ γ / 2 := by linarith
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v ↦ ?_)
  rw [fderiv_starProjection_ker_apply hU hL hgap hx v, norm_smul, norm_two_pi_I_inv]
  have hint_le :
      ‖∮ z in C((0 : ℂ), γ / 2), opResolvent (L x) z ∘L fderiv ℝ L x v ∘L opResolvent (L x) z‖ ≤
        2 * Real.pi * (γ / 2) * ((2 / γ) * (‖fderiv ℝ L x‖ * ‖v‖) * (2 / γ)) :=
    circleIntegral.norm_integral_le_of_norm_le_const hr (fun z hz ↦
      (opNorm_comp₃_le _ _ _).trans (by
        gcongr
        · exact norm_opResolvent_le (hgap x hx) hz
        · exact ContinuousLinearMap.le_opNorm _ _
        · exact norm_opResolvent_le (hgap x hx) hz))
  calc (2 * Real.pi)⁻¹ *
        ‖∮ z in C((0 : ℂ), γ / 2), opResolvent (L x) z ∘L fderiv ℝ L x v ∘L opResolvent (L x) z‖
      ≤ (2 * Real.pi)⁻¹ *
          (2 * Real.pi * (γ / 2) * ((2 / γ) * (‖fderiv ℝ L x‖ * ‖v‖) * (2 / γ))) := by gcongr
    _ = (2 / γ) * ‖fderiv ℝ L x‖ * ‖v‖ := by
        have hpi := Real.pi_ne_zero; have hγ0 := ne_of_gt hγ; field_simp

/-- Pointwise bound on `‖dP_0(x) - dP'_0(x)‖` via the three-term resolvent decomposition. -/
theorem norm_fderiv_zeroModeProjection_sub_le {L L' : E → H →L[ℂ] H} {U : Set E} {γ : ℝ}
    (hU : IsOpen U) (hL : ContDiffOn ℝ 1 L U) (hL' : ContDiffOn ℝ 1 L' U)
    (hgap : ∀ x ∈ U, HasSpectralGap (L x) γ) (hgap' : ∀ x ∈ U, HasSpectralGap (L' x) γ)
    {x : E} (hx : x ∈ U) :
    ‖fderiv ℝ (fun y ↦ (LinearMap.ker (L y).toLinearMap).starProjection) x -
        fderiv ℝ (fun y ↦ (LinearMap.ker (L' y).toLinearMap).starProjection) x‖ ≤
      (4 * (‖fderiv ℝ L x‖ + ‖fderiv ℝ L' x‖) / γ ^ 2) * ‖L x - L' x‖ +
        (2 / γ) * ‖fderiv ℝ L x - fderiv ℝ L' x‖ := by
  have hγ : 0 < γ := ((hasSpectralGap_iff (L x) γ).mp (hgap x hx)).1
  have hr : 0 ≤ γ / 2 := by linarith
  set A₀ := fderiv ℝ L x
  set A₀' := fderiv ℝ L' x
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v ↦ ?_)
  rw [sub_apply, fderiv_starProjection_ker_apply hU hL hgap hx v,
    fderiv_starProjection_ker_apply hU hL' hgap' hx v, ← smul_sub,
    ← circleIntegral.integral_sub (circleIntegrable_resolvent_sandwich (hgap x hx) (A₀ v))
      (circleIntegrable_resolvent_sandwich (hgap' x hx) (A₀' v)),
    norm_smul, norm_two_pi_I_inv]
  have hint_le :
      ‖∮ z in C((0 : ℂ), γ / 2),
          (opResolvent (L x) z ∘L A₀ v ∘L opResolvent (L x) z -
            opResolvent (L' x) z ∘L A₀' v ∘L opResolvent (L' x) z)‖ ≤
        2 * Real.pi * (γ / 2) *
          (((8 / γ ^ 3) * (‖A₀‖ + ‖A₀'‖) * ‖L x - L' x‖ + (4 / γ ^ 2) * ‖A₀ - A₀'‖) * ‖v‖) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const hr (fun z hz ↦ ?_)
    rw [resolvent_sandwich_sub]
    have hR := norm_opResolvent_le (hgap x hx) hz
    have hR' := norm_opResolvent_le (hgap' x hx) hz
    have hRsub : ‖opResolvent (L x) z - opResolvent (L' x) z‖ ≤ (4 / γ ^ 2) * ‖L x - L' x‖ := by
      rw [opResolvent_sub_opResolvent (isUnit_sub_of_hasSpectralGap (hgap x hx) hz)
        (isUnit_sub_of_hasSpectralGap (hgap' x hx) hz)]
      exact (opNorm_comp₃_le _ _ _).trans (by
        calc ‖opResolvent (L x) z‖ * ‖L x - L' x‖ * ‖opResolvent (L' x) z‖
            ≤ (2 / γ) * ‖L x - L' x‖ * (2 / γ) := by gcongr
          _ = (4 / γ ^ 2) * ‖L x - L' x‖ := by ring)
    have h1 : ‖(opResolvent (L x) z - opResolvent (L' x) z) ∘L A₀ v ∘L opResolvent (L x) z‖ ≤
        (8 / γ ^ 3) * ‖A₀‖ * ‖L x - L' x‖ * ‖v‖ :=
      (opNorm_comp₃_le _ _ _).trans (by
        calc _ ≤ ((4 / γ ^ 2) * ‖L x - L' x‖) * (‖A₀‖ * ‖v‖) * (2 / γ) := by
                gcongr; exact A₀.le_opNorm v
          _ = (8 / γ ^ 3) * ‖A₀‖ * ‖L x - L' x‖ * ‖v‖ := by ring)
    have h2 : ‖opResolvent (L' x) z ∘L (A₀ v - A₀' v) ∘L opResolvent (L x) z‖ ≤
        (4 / γ ^ 2) * ‖A₀ - A₀'‖ * ‖v‖ :=
      (opNorm_comp₃_le _ _ _).trans (by
        have hv : ‖A₀ v - A₀' v‖ ≤ ‖A₀ - A₀'‖ * ‖v‖ := by
          simpa [sub_apply] using (A₀ - A₀').le_opNorm v
        calc _ ≤ (2 / γ) * (‖A₀ - A₀'‖ * ‖v‖) * (2 / γ) := by gcongr
          _ = (4 / γ ^ 2) * ‖A₀ - A₀'‖ * ‖v‖ := by ring)
    have h3 : ‖opResolvent (L' x) z ∘L A₀' v ∘L (opResolvent (L x) z - opResolvent (L' x) z)‖ ≤
        (8 / γ ^ 3) * ‖A₀'‖ * ‖L x - L' x‖ * ‖v‖ :=
      (opNorm_comp₃_le _ _ _).trans (by
        calc _ ≤ (2 / γ) * (‖A₀'‖ * ‖v‖) * ((4 / γ ^ 2) * ‖L x - L' x‖) := by
                gcongr; exact A₀'.le_opNorm v
          _ = (8 / γ ^ 3) * ‖A₀'‖ * ‖L x - L' x‖ * ‖v‖ := by ring)
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    linarith
  calc (2 * Real.pi)⁻¹ *
        ‖∮ z in C((0 : ℂ), γ / 2),
          (opResolvent (L x) z ∘L A₀ v ∘L opResolvent (L x) z -
            opResolvent (L' x) z ∘L A₀' v ∘L opResolvent (L' x) z)‖
      ≤ (2 * Real.pi)⁻¹ *
          (2 * Real.pi * (γ / 2) *
            (((8 / γ ^ 3) * (‖A₀‖ + ‖A₀'‖) * ‖L x - L' x‖ + (4 / γ ^ 2) * ‖A₀ - A₀'‖) * ‖v‖)) := by
        gcongr
    _ = ((4 * (‖A₀‖ + ‖A₀'‖) / γ ^ 2) * ‖L x - L' x‖ + (2 / γ) * ‖A₀ - A₀'‖) * ‖v‖ := by
        have hpi := Real.pi_ne_zero; have hγ0 := ne_of_gt hγ; field_simp; ring

private lemma norm_fderiv_zeroModeProjection_sub_le_c1Norm {L L' : E → H →L[ℂ] H} {U : Set E}
    {γ : ℝ} {m : ℕ} (hL : IsRegularRegion L U 2 γ m) (hL' : IsRegularRegion L' U 2 γ m)
    (hbL : HasBoundedC2Norm U L) (hbL' : HasBoundedC2Norm U L') (hγ : 0 < γ) {x : E} (hx : x ∈ U) :
    ‖fderiv ℝ (fun y ↦ (LinearMap.ker (L y).toLinearMap).starProjection) x -
        fderiv ℝ (fun y ↦ (LinearMap.ker (L' y).toLinearMap).starProjection) x‖ ≤
      max (4 * (c0Norm U (fderiv ℝ L) + c0Norm U (fderiv ℝ L')) / γ ^ 2) (2 / γ) *
        c1Norm U (fun y ↦ L y - L' y) := by
  rcases (isRegularRegion_iff L U 2 γ m).mp hL with ⟨hU, hcdL, hgapL, _⟩
  rcases (isRegularRegion_iff L' U 2 γ m).mp hL' with ⟨_, hcdL', hgapL', _⟩
  have hL1 : ContDiffOn ℝ 1 L U := hcdL.of_le (by norm_num)
  have hL'1 : ContDiffOn ℝ 1 L' U := hcdL'.of_le (by norm_num)
  have hbSub := hasBoundedC2Norm_sub hU hcdL hcdL' hbL hbL'
  set M₁ := c0Norm U (fderiv ℝ L) + c0Norm U (fderiv ℝ L')
  have hM : ‖fderiv ℝ L x‖ + ‖fderiv ℝ L' x‖ ≤ M₁ :=
    add_le_add (norm_le_c0Norm hbL.2.1 hx) (norm_le_c0Norm hbL'.2.1 hx)
  have hdiff1 : ‖fderiv ℝ L x - fderiv ℝ L' x‖ ≤ c0Norm U (fderiv ℝ (fun y ↦ L y - L' y)) := by
    rw [← fderiv_sub_eq_of_contDiffOn hU hL1 hL'1 hx]
    exact norm_le_c0Norm hbSub.2.1 hx
  calc _ ≤ (4 * (‖fderiv ℝ L x‖ + ‖fderiv ℝ L' x‖) / γ ^ 2) * ‖L x - L' x‖ +
          (2 / γ) * ‖fderiv ℝ L x - fderiv ℝ L' x‖ :=
        norm_fderiv_zeroModeProjection_sub_le hU hL1 hL'1 hgapL hgapL' hx
    _ ≤ (4 * M₁ / γ ^ 2) * c0Norm U (fun y ↦ L y - L' y) +
          (2 / γ) * c0Norm U (fderiv ℝ (fun y ↦ L y - L' y)) := by
        have hM₁ : 0 ≤ M₁ := add_nonneg (c0Norm_nonneg U _) (c0Norm_nonneg U _)
        gcongr
        exact norm_le_c0Norm hbSub.1 hx
    _ ≤ max (4 * M₁ / γ ^ 2) (2 / γ) * c0Norm U (fun y ↦ L y - L' y) +
          max (4 * M₁ / γ ^ 2) (2 / γ) * c0Norm U (fderiv ℝ (fun y ↦ L y - L' y)) :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (c0Norm_nonneg U _))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (c0Norm_nonneg U _))
    _ = max (4 * M₁ / γ ^ 2) (2 / γ) * c1Norm U (fun y ↦ L y - L' y) := by rw [c1Norm_def]; ring

/-- Uniform `C^0` stability of `dP_0 - dP'_0` with respect to the `C^1` perturbation norm. -/
theorem c0Norm_fderiv_zeroModeProjection_sub_le {L L' : E → H →L[ℂ] H} {U : Set E} {γ : ℝ} {m : ℕ}
    (hL : IsRegularRegion L U 2 γ m) (hL' : IsRegularRegion L' U 2 γ m)
    (hbL : HasBoundedC2Norm U L) (hbL' : HasBoundedC2Norm U L') :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      c0Norm U (fun x ↦
          fderiv ℝ (fun y ↦ (LinearMap.ker (L y).toLinearMap).starProjection) x -
          fderiv ℝ (fun y ↦ (LinearMap.ker (L' y).toLinearMap).starProjection) x) ≤
        C₁ * c1Norm U (fun x ↦ L x - L' x) := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨1, zero_lt_one, by simp [c1Norm_def, c0Norm_def]⟩
  · have hγ : 0 < γ :=
      ((hasSpectralGap_iff (L x₀) γ).mp (((isRegularRegion_iff L U 2 γ m).mp hL).2.2.1 x₀ hx₀)).1
    set C₁ := max (4 * (c0Norm U (fderiv ℝ L) + c0Norm U (fderiv ℝ L')) / γ ^ 2) (2 / γ)
    have hC₁ : 0 < C₁ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
    exact ⟨C₁, hC₁, c0Norm_le_of_forall_le
      (mul_nonneg hC₁.le (le_trans (c0Norm_nonneg U _) (c0Norm_le_c1Norm U _)))
      (fun x hx ↦ norm_fderiv_zeroModeProjection_sub_le_c1Norm hL hL' hbL hbL' hγ hx)⟩

end DerivativeStability

/-! ## Stability of the Intrinsic Projection Curvature -/

section CurvatureStability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma projectionCurvature_sub_decomp (P P' : E → H →L[ℂ] H) (x v w : E) :
    projectionCurvature P x v w - projectionCurvature P' x v w =
      (P x - P' x) ∘L (fderiv ℝ P x v ∘L fderiv ℝ P x w - fderiv ℝ P x w ∘L fderiv ℝ P x v) ∘L
        P x +
      P' x ∘L ((fderiv ℝ P x v - fderiv ℝ P' x v) ∘L fderiv ℝ P x w -
          fderiv ℝ P x w ∘L (fderiv ℝ P x v - fderiv ℝ P' x v) +
          (fderiv ℝ P' x v ∘L (fderiv ℝ P x w - fderiv ℝ P' x w) -
            (fderiv ℝ P x w - fderiv ℝ P' x w) ∘L fderiv ℝ P' x v)) ∘L P x +
      P' x ∘L (fderiv ℝ P' x v ∘L fderiv ℝ P' x w - fderiv ℝ P' x w ∘L fderiv ℝ P' x v) ∘L
        (P x - P' x) := by
  ext u
  simp only [projectionCurvature_def, sub_apply, add_apply, ContinuousLinearMap.comp_apply,
    map_sub, map_add]
  abel

private lemma norm_commutator_le (A B : H →L[ℂ] H) :
    ‖A ∘L B - B ∘L A‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  calc ‖A ∘L B - B ∘L A‖ ≤ ‖A ∘L B‖ + ‖B ∘L A‖ := norm_sub_le _ _
    _ ≤ ‖A‖ * ‖B‖ + ‖B‖ * ‖A‖ :=
        add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)
    _ = 2 * ‖A‖ * ‖B‖ := by ring

/-- Pointwise operator-norm bound on the difference of projection curvatures. -/
theorem norm_projectionCurvature_sub_le {P P' : E → H →L[ℂ] H} {x : E}
    (hP : ‖P x‖ ≤ 1) (hP' : ‖P' x‖ ≤ 1) :
    ‖projectionCurvatureCLM P x - projectionCurvatureCLM P' x‖ ≤
      2 * (‖fderiv ℝ P x‖ ^ 2 + ‖fderiv ℝ P' x‖ ^ 2) * ‖P x - P' x‖ +
        2 * (‖fderiv ℝ P x‖ + ‖fderiv ℝ P' x‖) * ‖fderiv ℝ P x - fderiv ℝ P' x‖ := by
  set D := fderiv ℝ P x
  set D' := fderiv ℝ P' x
  set B := 2 * (‖D‖ ^ 2 + ‖D'‖ ^ 2) * ‖P x - P' x‖ + 2 * (‖D‖ + ‖D'‖) * ‖D - D'‖
  have hB : 0 ≤ B := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hB (fun v ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun w ↦ ?_))
  change ‖projectionCurvatureCLM P x v w - projectionCurvatureCLM P' x v w‖ ≤ B * ‖v‖ * ‖w‖
  rw [projectionCurvatureCLM_apply, projectionCurvatureCLM_apply, projectionCurvature_sub_decomp]
  have h1 : ‖(P x - P' x) ∘L (D v ∘L D w - D w ∘L D v) ∘L P x‖ ≤
      2 * ‖D‖ ^ 2 * ‖P x - P' x‖ * ‖v‖ * ‖w‖ :=
    (opNorm_comp₃_le _ _ _).trans (by
      calc _ ≤ ‖P x - P' x‖ * (2 * (‖D‖ * ‖v‖) * (‖D‖ * ‖w‖)) * 1 := by
              gcongr
              exact (norm_commutator_le _ _).trans (by
                gcongr
                · exact D.le_opNorm v
                · exact D.le_opNorm w)
        _ = 2 * ‖D‖ ^ 2 * ‖P x - P' x‖ * ‖v‖ * ‖w‖ := by ring)
  have h2a : ‖(D v - D' v) ∘L D w - D w ∘L (D v - D' v)‖ ≤ 2 * ‖D‖ * ‖D - D'‖ * ‖v‖ * ‖w‖ := by
    have hv : ‖D v - D' v‖ ≤ ‖D - D'‖ * ‖v‖ := by simpa [sub_apply] using (D - D').le_opNorm v
    exact (norm_commutator_le _ _).trans (by
      calc _ ≤ 2 * (‖D - D'‖ * ‖v‖) * (‖D‖ * ‖w‖) := by gcongr; exact D.le_opNorm w
        _ = 2 * ‖D‖ * ‖D - D'‖ * ‖v‖ * ‖w‖ := by ring)
  have h2b : ‖D' v ∘L (D w - D' w) - (D w - D' w) ∘L D' v‖ ≤ 2 * ‖D'‖ * ‖D - D'‖ * ‖v‖ * ‖w‖ := by
    have hw : ‖D w - D' w‖ ≤ ‖D - D'‖ * ‖w‖ := by simpa [sub_apply] using (D - D').le_opNorm w
    exact (norm_commutator_le _ _).trans (by
      calc _ ≤ 2 * (‖D'‖ * ‖v‖) * (‖D - D'‖ * ‖w‖) := by gcongr; exact D'.le_opNorm v
        _ = 2 * ‖D'‖ * ‖D - D'‖ * ‖v‖ * ‖w‖ := by ring)
  have h2 : ‖P' x ∘L ((D v - D' v) ∘L D w - D w ∘L (D v - D' v) +
        (D' v ∘L (D w - D' w) - (D w - D' w) ∘L D' v)) ∘L P x‖ ≤
      2 * (‖D‖ + ‖D'‖) * ‖D - D'‖ * ‖v‖ * ‖w‖ :=
    (opNorm_comp₃_le _ _ _).trans (by
      calc _ ≤ 1 * (2 * ‖D‖ * ‖D - D'‖ * ‖v‖ * ‖w‖ + 2 * ‖D'‖ * ‖D - D'‖ * ‖v‖ * ‖w‖) * 1 := by
              gcongr; exact (norm_add_le _ _).trans (add_le_add h2a h2b)
        _ = 2 * (‖D‖ + ‖D'‖) * ‖D - D'‖ * ‖v‖ * ‖w‖ := by ring)
  have h3 : ‖P' x ∘L (D' v ∘L D' w - D' w ∘L D' v) ∘L (P x - P' x)‖ ≤
      2 * ‖D'‖ ^ 2 * ‖P x - P' x‖ * ‖v‖ * ‖w‖ :=
    (opNorm_comp₃_le _ _ _).trans (by
      calc _ ≤ 1 * (2 * (‖D'‖ * ‖v‖) * (‖D'‖ * ‖w‖)) * ‖P x - P' x‖ := by
              gcongr
              exact (norm_commutator_le _ _).trans (by
                gcongr
                · exact D'.le_opNorm v
                · exact D'.le_opNorm w)
        _ = 2 * ‖D'‖ ^ 2 * ‖P x - P' x‖ * ‖v‖ * ‖w‖ := by ring)
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  simp only [B]; linarith

private lemma norm_starProjection_le_one [FiniteDimensional ℂ H] (K : Submodule ℂ H) :
    ‖K.starProjection‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v ↦ by
    simpa using K.norm_starProjection_apply_le v)

variable [CompleteSpace H] [FiniteDimensional ℂ H]

/-- Sharp `C^1` stability of the intrinsic projection curvature on a regular region. -/
theorem c0Norm_projectionCurvature_sub_le_c1Norm {L L' : E → H →L[ℂ] H} {U : Set E} {γ : ℝ}
    {m : ℕ} (hL : IsRegularRegion L U 2 γ m) (hL' : IsRegularRegion L' U 2 γ m)
    (hbL : HasBoundedC2Norm U L) (hbL' : HasBoundedC2Norm U L') :
    ∃ C₂ : ℝ, 0 < C₂ ∧
      c0Norm U (fun x ↦
          projectionCurvatureCLM (fun y ↦ (LinearMap.ker (L y).toLinearMap).starProjection) x -
          projectionCurvatureCLM (fun y ↦ (LinearMap.ker (L' y).toLinearMap).starProjection) x) ≤
        C₂ * c1Norm U (fun x ↦ L x - L' x) := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨1, zero_lt_one, by simp [c1Norm_def, c0Norm_def]⟩
  · rcases (isRegularRegion_iff L U 2 γ m).mp hL with ⟨hU, hcdL, hgapL, _⟩
    rcases (isRegularRegion_iff L' U 2 γ m).mp hL' with ⟨_, hcdL', hgapL', _⟩
    set P₀ : E → H →L[ℂ] H := fun x ↦ (LinearMap.ker (L x).toLinearMap).starProjection
    set P₀' : E → H →L[ℂ] H := fun x ↦ (LinearMap.ker (L' x).toLinearMap).starProjection
    have hγ : 0 < γ := ((hasSpectralGap_iff (L x₀) γ).mp (hgapL x₀ hx₀)).1
    have hL1 : ContDiffOn ℝ 1 L U := hcdL.of_le (by norm_num)
    have hL'1 : ContDiffOn ℝ 1 L' U := hcdL'.of_le (by norm_num)
    have hbSub := hasBoundedC2Norm_sub hU hcdL hcdL' hbL hbL'
    set B₁ := (2 / γ) * c0Norm U (fderiv ℝ L)
    set B₁' := (2 / γ) * c0Norm U (fderiv ℝ L')
    have hB₁ : 0 ≤ B₁ := mul_nonneg (by positivity) (c0Norm_nonneg U _)
    have hB₁' : 0 ≤ B₁' := mul_nonneg (by positivity) (c0Norm_nonneg U _)
    set D₁ := max (4 * (c0Norm U (fderiv ℝ L) + c0Norm U (fderiv ℝ L')) / γ ^ 2) (2 / γ)
    have hD₁ : 0 < D₁ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
    set C₂ := 2 * (B₁ ^ 2 + B₁' ^ 2) * (2 / γ) + 2 * (B₁ + B₁') * D₁ + 1
    have hC₂ : 0 < C₂ := by positivity
    have hc1_nn : 0 ≤ c1Norm U (fun y ↦ L y - L' y) :=
      le_trans (c0Norm_nonneg U _) (c0Norm_le_c1Norm U _)
    refine ⟨C₂, hC₂, c0Norm_le_of_forall_le (mul_nonneg hC₂.le hc1_nn) (fun x hx ↦ ?_)⟩
    have hdP : ‖fderiv ℝ P₀ x‖ ≤ B₁ :=
      (norm_fderiv_zeroModeProjection_le hU hL1 hgapL hx).trans
        (mul_le_mul_of_nonneg_left (norm_le_c0Norm hbL.2.1 hx) (by positivity))
    have hdP' : ‖fderiv ℝ P₀' x‖ ≤ B₁' :=
      (norm_fderiv_zeroModeProjection_le hU hL'1 hgapL' hx).trans
        (mul_le_mul_of_nonneg_left (norm_le_c0Norm hbL'.2.1 hx) (by positivity))
    have hPsub : ‖P₀ x - P₀' x‖ ≤ (2 / γ) * c1Norm U (fun y ↦ L y - L' y) :=
      (norm_starProjection_ker_sub_le (hgapL x hx) (hgapL' x hx)).trans
        (mul_le_mul_of_nonneg_left ((norm_le_c0Norm hbSub.1 hx).trans (c0Norm_le_c1Norm U _))
          (by positivity))
    have hdPsub : ‖fderiv ℝ P₀ x - fderiv ℝ P₀' x‖ ≤ D₁ * c1Norm U (fun y ↦ L y - L' y) :=
      norm_fderiv_zeroModeProjection_sub_le_c1Norm hL hL' hbL hbL' hγ hx
    calc ‖projectionCurvatureCLM P₀ x - projectionCurvatureCLM P₀' x‖
        ≤ 2 * (‖fderiv ℝ P₀ x‖ ^ 2 + ‖fderiv ℝ P₀' x‖ ^ 2) * ‖P₀ x - P₀' x‖ +
            2 * (‖fderiv ℝ P₀ x‖ + ‖fderiv ℝ P₀' x‖) * ‖fderiv ℝ P₀ x - fderiv ℝ P₀' x‖ :=
          norm_projectionCurvature_sub_le (norm_starProjection_le_one _)
            (norm_starProjection_le_one _)
      _ ≤ 2 * (B₁ ^ 2 + B₁' ^ 2) * ((2 / γ) * c1Norm U (fun y ↦ L y - L' y)) +
            2 * (B₁ + B₁') * (D₁ * c1Norm U (fun y ↦ L y - L' y)) := by gcongr
      _ ≤ C₂ * c1Norm U (fun y ↦ L y - L' y) := by simp only [C₂]; linarith

/-- Uniform `C^0` stability of the intrinsic projection curvature with respect to the `C^2`
perturbation norm. -/
theorem c0Norm_projectionCurvature_sub_le {L L' : E → H →L[ℂ] H} {U : Set E} {γ : ℝ} {m : ℕ}
    (hL : IsRegularRegion L U 2 γ m) (hL' : IsRegularRegion L' U 2 γ m)
    (hbL : HasBoundedC2Norm U L) (hbL' : HasBoundedC2Norm U L') :
    ∃ C₂ : ℝ, 0 < C₂ ∧
      c0Norm U (fun x ↦
          projectionCurvatureCLM (fun y ↦ (LinearMap.ker (L y).toLinearMap).starProjection) x -
          projectionCurvatureCLM (fun y ↦ (LinearMap.ker (L' y).toLinearMap).starProjection) x) ≤
        C₂ * c2Norm U (fun x ↦ L x - L' x) := by
  rcases c0Norm_projectionCurvature_sub_le_c1Norm hL hL' hbL hbL' with ⟨C₂, hC₂, hle⟩
  exact ⟨C₂, hC₂, hle.trans (mul_le_mul_of_nonneg_left (c1Norm_le_c2Norm U _) hC₂.le)⟩

end CurvatureStability

/-! ## Quantitative Stability Theorem and Non-Flat Regular-Region Witness -/

section MainTheoremAndWitness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H]

/-- Quantitative stability of the zero-mode projection, its derivative, and the intrinsic
projection curvature on a regular region with a uniform spectral gap. -/
theorem quantitative_stability_on_regular_region
    {L L' : E → H →L[ℂ] H} {U : Set E} {γ : ℝ} {m : ℕ}
    (hL : IsRegularRegion L U 2 γ m) (hL' : IsRegularRegion L' U 2 γ m)
    (hbL : HasBoundedC2Norm U L) (hbL' : HasBoundedC2Norm U L') :
    let P₀ : E → H →L[ℂ] H := fun x ↦ (LinearMap.ker (L x).toLinearMap).starProjection
    let P₀' : E → H →L[ℂ] H := fun x ↦ (LinearMap.ker (L' x).toLinearMap).starProjection
    ∃ C₀ C₁ C₂ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧
      c0Norm U (fun x ↦ P₀ x - P₀' x) ≤ C₀ * c0Norm U (fun x ↦ L x - L' x) ∧
      c0Norm U (fun x ↦ fderiv ℝ P₀ x - fderiv ℝ P₀' x) ≤ C₁ * c1Norm U (fun x ↦ L x - L' x) ∧
      c0Norm U (fun x ↦ projectionCurvatureCLM P₀ x - projectionCurvatureCLM P₀' x) ≤
        C₂ * c2Norm U (fun x ↦ L x - L' x) := by
  rcases c0Norm_zeroModeProjection_sub_le hL hL' hbL hbL' with ⟨C₀, hC₀, h0⟩
  rcases c0Norm_fderiv_zeroModeProjection_sub_le hL hL' hbL hbL' with ⟨C₁, hC₁, h1⟩
  rcases c0Norm_projectionCurvature_sub_le hL hL' hbL hbL' with ⟨C₂, hC₂, h2⟩
  exact ⟨C₀, C₁, C₂, hC₀, hC₁, hC₂, h0, h1, h2⟩

private abbrev H3 := EuclideanSpace ℂ (Fin 3)

private noncomputable def e₀ : H3 := EuclideanSpace.single 0 1
private noncomputable def e₁ : H3 := EuclideanSpace.single 1 1

private lemma inner_e₀_e₀ : inner ℂ e₀ e₀ = 1 := by simp [e₀]
private lemma inner_e₁_e₁ : inner ℂ e₁ e₁ = 1 := by simp [e₁]
private lemma inner_e₀_e₁ : inner ℂ e₀ e₁ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left]
private lemma inner_e₁_e₀ : inner ℂ e₁ e₀ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left]

private noncomputable def blochVec (p : ℝ × ℝ) : H3 :=
  ((Real.cos p.1 : ℝ) : ℂ) • e₀ +
    (Complex.exp (Complex.I * (p.2 : ℂ)) * ((Real.sin p.1 : ℝ) : ℂ)) • e₁

private noncomputable def dualR : H3 →L[ℝ] (H3 →L[ℂ] ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ InnerProductSpace.toDual ℂ H3 v
      map_add' := fun v w ↦ map_add (InnerProductSpace.toDual ℂ H3) v w
      map_smul' := fun r v ↦ by
        ext w
        simp only [RingHom.id_apply, smul_apply, InnerProductSpace.toDual_apply_apply,
          ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, smul_eq_mul] }
    1 (fun v ↦ by simp)

private noncomputable def smulR : (H3 →L[ℂ] ℂ) →L[ℝ] H3 →L[ℝ] (H3 →L[ℂ] H3) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun f v ↦ f.smulRight v)
      (fun f₁ f₂ v ↦ by ext w; simp [add_smul])
      (fun c f v ↦ by ext w; simp [mul_smul, Complex.real_smul])
      (fun f v₁ v₂ ↦ by ext w; simp [smul_add])
      (fun c f v ↦ by
        refine ContinuousLinearMap.ext fun w ↦ ?_
        simp only [ContinuousLinearMap.smulRight_apply, smul_apply]
        exact smul_comm (f w) c v))
    1 (fun f v ↦ by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun w ↦ ?_)
      simp only [LinearMap.mk₂_apply, ContinuousLinearMap.smulRight_apply, norm_smul]
      calc ‖f w‖ * ‖v‖ ≤ (‖f‖ * ‖w‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (f.le_opNorm w) (norm_nonneg v)
        _ = ‖f‖ * ‖v‖ * ‖w‖ := by ring)

private noncomputable def rankOneProjOp (v : H3) : H3 →L[ℂ] H3 := smulR (dualR v) v

private lemma rankOneProjOp_apply (v w : H3) : rankOneProjOp v w = inner ℂ v w • v := by
  simp [rankOneProjOp, smulR, dualR, InnerProductSpace.toDual_apply_apply]

private lemma inner_blochVec_self (p : ℝ × ℝ) : inner ℂ (blochVec p) (blochVec p) = 1 := by
  have hexp : (starRingEnd ℂ) (Complex.exp (Complex.I * (p.2 : ℂ))) *
      Complex.exp (Complex.I * (p.2 : ℂ)) = 1 := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]; simp
  simp only [blochVec, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_e₀_e₀, inner_e₁_e₁, inner_e₀_e₁, inner_e₁_e₀, mul_zero, mul_one, add_zero, zero_add,
    map_mul, Complex.conj_ofReal]
  calc (Real.cos p.1 : ℂ) * (Real.cos p.1 : ℂ) +
        Complex.exp (Complex.I * (p.2 : ℂ)) * (Real.sin p.1 : ℂ) *
          ((starRingEnd ℂ) (Complex.exp (Complex.I * (p.2 : ℂ))) * (Real.sin p.1 : ℂ))
      = (Real.cos p.1 : ℂ) ^ 2 +
          ((starRingEnd ℂ) (Complex.exp (Complex.I * (p.2 : ℂ))) *
            Complex.exp (Complex.I * (p.2 : ℂ))) * (Real.sin p.1 : ℂ) ^ 2 := by ring
    _ = (Real.cos p.1 : ℂ) ^ 2 + (Real.sin p.1 : ℂ) ^ 2 := by rw [hexp, one_mul]
    _ = 1 := by exact_mod_cast Real.cos_sq_add_sin_sq p.1

private lemma blochVec_ne_zero (p : ℝ × ℝ) : blochVec p ≠ 0 := fun h ↦ by
  have h1 := inner_blochVec_self p; rw [h, inner_zero_left] at h1; exact zero_ne_one h1

private lemma rankOneProjOp_eq_starProjection (p : ℝ × ℝ) :
    rankOneProjOp (blochVec p) = (ℂ ∙ blochVec p).starProjection := by
  have hmem : ∀ w, rankOneProjOp (blochVec p) w ∈ ℂ ∙ blochVec p := fun w ↦ by
    rw [rankOneProjOp_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  have horth : ∀ w, w - rankOneProjOp (blochVec p) w ∈ (ℂ ∙ blochVec p)ᗮ := fun w ↦ by
    rw [Submodule.mem_orthogonal]
    rintro _ hy
    rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
    rw [inner_smul_left, inner_sub_right, rankOneProjOp_apply, inner_smul_right,
      inner_blochVec_self p, mul_one, sub_self, mul_zero]
  ext w
  have hdecomp : w = rankOneProjOp (blochVec p) w + (w - rankOneProjOp (blochVec p) w) := by abel
  conv_rhs => rw [hdecomp, map_add]
  rw [Submodule.starProjection_eq_self_iff.mpr (hmem w),
    ((ℂ ∙ blochVec p).starProjection_apply_eq_zero_iff).mpr (horth w), add_zero]

private lemma ker_one_sub_rankOneProjOp (p : ℝ × ℝ) :
    LinearMap.ker ((1 : H3 →L[ℂ] H3) - rankOneProjOp (blochVec p)).toLinearMap =
      ℂ ∙ blochVec p := by
  ext w; rw [LinearMap.mem_ker]
  change w - rankOneProjOp (blochVec p) w = 0 ↔ w ∈ ℂ ∙ blochVec p
  rw [sub_eq_zero, rankOneProjOp_eq_starProjection p, eq_comm, Submodule.starProjection_eq_self_iff]

private lemma starProjection_ker_one_sub_rankOneProjOp (p : ℝ × ℝ) :
    (LinearMap.ker ((1 : H3 →L[ℂ] H3) - rankOneProjOp (blochVec p)).toLinearMap).starProjection =
      rankOneProjOp (blochVec p) := by
  set K := LinearMap.ker ((1 : H3 →L[ℂ] H3) - rankOneProjOp (blochVec p)).toLinearMap
  have hK : K = ℂ ∙ blochVec p := ker_one_sub_rankOneProjOp p
  ext w
  have hmem : rankOneProjOp (blochVec p) w ∈ K := by
    rw [hK, rankOneProjOp_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  have horth : w - rankOneProjOp (blochVec p) w ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal]; intro y hy
    rw [hK] at hy; rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
    rw [inner_smul_left, inner_sub_right, rankOneProjOp_apply, inner_smul_right,
      inner_blochVec_self p, mul_one, sub_self, mul_zero]
  have hdecomp : w = rankOneProjOp (blochVec p) w + (w - rankOneProjOp (blochVec p) w) := by abel
  conv_lhs => rw [hdecomp, map_add]
  rw [Submodule.starProjection_eq_self_iff.mpr hmem,
    (K.starProjection_apply_eq_zero_iff).mpr horth, add_zero]

private lemma hasSpectralGap_one_sub_rankOneProjOp (p : ℝ × ℝ) :
    HasSpectralGap ((1 : H3 →L[ℂ] H3) - rankOneProjOp (blochVec p)) 1 := by
  set P := rankOneProjOp (blochVec p)
  set A := (1 : H3 →L[ℂ] H3) - P
  have hA_sa : IsSelfAdjoint A := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (fun x y ↦ by
      change inner ℂ (A x) y = inner ℂ x (A y)
      simp only [A, P, sub_apply, one_apply_eq_self, rankOneProjOp_apply, inner_sub_left,
        inner_sub_right, inner_smul_left, inner_smul_right, inner_conj_symm]
      ring)
  have hA_idem : ∀ w, A (A w) = A w := fun w ↦ by
    simp only [A, P, sub_apply, one_apply_eq_self, map_sub, rankOneProjOp_apply,
      inner_smul_right, inner_blochVec_self p, mul_one, sub_self, sub_zero]
  rw [hasSpectralGap_iff]
  refine ⟨zero_lt_one, hA_sa, fun z hz ↦ ?_⟩
  by_cases hz0 : z = 0
  · exact Or.inl hz0
  · by_cases hz1 : z = 1
    · exact Or.inr ⟨1, le_rfl, by simpa using hz1.symm⟩
    · exfalso
      have hne : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
      set B := z⁻¹ • (1 : H3 →L[ℂ] H3) + (z * (z - 1))⁻¹ • A
      have hcoef : (z * (z * (z - 1))⁻¹ - z⁻¹ - (z * (z - 1))⁻¹ : ℂ) = 0 := by
        field_simp [hz0, hne]; ring
      have hmulL : (z • (1 : H3 →L[ℂ] H3) - A) * B = 1 := by
        refine ContinuousLinearMap.ext fun w ↦ ?_
        simp only [mul_apply_eq_comp, B, sub_apply, add_apply, smul_apply,
          one_apply_eq_self, map_add, map_smul, hA_idem]
        calc z⁻¹ • (z • w - A w) + (z * (z - 1))⁻¹ • (z • A w - A w)
            = (z⁻¹ * z) • w + (z * (z * (z - 1))⁻¹ - z⁻¹ - (z * (z - 1))⁻¹) • A w := by module
          _ = w := by rw [inv_mul_cancel₀ hz0, hcoef, one_smul, zero_smul, add_zero]
      have hmulR : B * (z • (1 : H3 →L[ℂ] H3) - A) = 1 := by
        refine ContinuousLinearMap.ext fun w ↦ ?_
        simp only [mul_apply_eq_comp, B, sub_apply, add_apply, smul_apply,
          one_apply_eq_self, map_sub, map_smul, hA_idem]
        calc z • (z⁻¹ • w + (z * (z - 1))⁻¹ • A w) - (z⁻¹ • A w + (z * (z - 1))⁻¹ • A w)
            = (z * z⁻¹) • w + (z * (z * (z - 1))⁻¹ - z⁻¹ - (z * (z - 1))⁻¹) • A w := by module
          _ = w := by rw [mul_inv_cancel₀ hz0, hcoef, one_smul, zero_smul, add_zero]
      exact (spectrum.mem_iff.mp hz) (by
        rw [Algebra.algebraMap_eq_smul_one]
        exact ⟨⟨z • 1 - A, B, hmulL, hmulR⟩, rfl⟩)

private lemma contDiff_blochVec : ContDiff ℝ 2 blochVec := by
  have h0 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ ((Real.cos p.1 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp contDiff_fst)
  have h1 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦
      Complex.exp (Complex.I * (p.2 : ℂ)) * ((Real.sin p.1 : ℝ) : ℂ)) :=
    ((Complex.contDiff_exp (𝕜 := ℝ)).comp
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd))).mul
      (Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp contDiff_fst))
  exact (h0.smul contDiff_const).add (h1.smul contDiff_const)

private lemma contDiff_rankOneProjOp_blochVec :
    ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ rankOneProjOp (blochVec p)) :=
  smulR.isBoundedBilinearMap.contDiff.comp
    ((dualR.contDiff.comp contDiff_blochVec).prodMk contDiff_blochVec)

private lemma hasBoundedC2Norm_ball_of_contDiff {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {f : (ℝ × ℝ) → G} (hf : ContDiff ℝ 2 f) (c : ℝ × ℝ) (r : ℝ) :
    HasBoundedC2Norm (Metric.ball c r) f := by
  have hcomp : IsCompact (Metric.closedBall c r) := isCompact_closedBall c r
  have hsub : Metric.ball c r ⊆ Metric.closedBall c r := Metric.ball_subset_closedBall
  exact ⟨(hcomp.bddAbove_image hf.continuous.norm.continuousOn).mono (Set.image_mono hsub),
    (hcomp.bddAbove_image (hf.continuous_fderiv (by decide)).norm.continuousOn).mono
      (Set.image_mono hsub),
    (hcomp.bddAbove_image (hf.continuous_iteratedFDeriv le_rfl).norm.continuousOn).mono
      (Set.image_mono hsub)⟩

private lemma hasFDerivAt_blochVec_pi_div_four :
    HasFDerivAt blochVec
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
          (((-(Real.sqrt 2 / 2) : ℝ) : ℂ) • e₀ + ((Real.sqrt 2 / 2 : ℝ) : ℂ) • e₁) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          ((Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) • e₁))
      (Real.pi / 4, 0) := by
  have hcos : HasFDerivAt (fun p : ℝ × ℝ ↦ ((Real.cos p.1 : ℝ) : ℂ))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (((-(Real.sqrt 2 / 2) : ℝ) : ℂ)))
      (Real.pi / 4, 0) := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp (Real.pi / 4, 0)
      ((Real.hasDerivAt_cos (Real.pi / 4)).hasFDerivAt.comp (Real.pi / 4, 0)
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt)
    refine h.congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
    simp [Real.sin_pi_div_four, Complex.real_smul]
  have hsin : HasFDerivAt (fun p : ℝ × ℝ ↦ ((Real.sin p.1 : ℝ) : ℂ))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((Real.sqrt 2 / 2 : ℝ) : ℂ))
      (Real.pi / 4, 0) := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp (Real.pi / 4, 0)
      ((Real.hasDerivAt_sin (Real.pi / 4)).hasFDerivAt.comp (Real.pi / 4, 0)
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt)
    refine h.congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
    simp [Real.cos_pi_div_four, Complex.real_smul]
  have hexp : HasFDerivAt (fun p : ℝ × ℝ ↦ Complex.exp (Complex.I * (p.2 : ℂ)))
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight Complex.I) (Real.pi / 4, 0) := by
    have hlin : HasFDerivAt (fun p : ℝ × ℝ ↦ Complex.I * (p.2 : ℂ))
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight Complex.I) (Real.pi / 4, 0) := by
      have h := ((ContinuousLinearMap.mul ℝ ℂ Complex.I).comp Complex.ofRealCLM).hasFDerivAt.comp
        (Real.pi / 4, 0) (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
      refine h.congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
      simp [Complex.real_smul, mul_comm]
    have h := ((Complex.hasDerivAt_exp (Complex.I * (0 : ℂ))).hasFDerivAt.restrictScalars ℝ).comp
      (Real.pi / 4, 0) hlin
    refine h.congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
    simp [Complex.real_smul]
  have hterm1 : HasFDerivAt (fun p : ℝ × ℝ ↦
        Complex.exp (Complex.I * (p.2 : ℂ)) * ((Real.sin p.1 : ℝ) : ℂ))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((Real.sqrt 2 / 2 : ℝ) : ℂ) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ)))
      (Real.pi / 4, 0) := by
    refine (hexp.mul hsin).congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
    simp [Real.sin_pi_div_four, Complex.real_smul]; ring
  refine ((hcos.smul_const e₀).add (hterm1.smul_const e₁)).congr_fderiv
    (ContinuousLinearMap.ext fun p ↦ ?_)
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', Complex.real_smul]
  module

private lemma bloch_projectionCurvature_ne_zero :
    projectionCurvature (fun p ↦ rankOneProjOp (blochVec p))
      (Real.pi / 4, 0) (1, 0) (0, 1) ≠ 0 := by
  let s : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ)
  let u₀ : H3 := blochVec (Real.pi / 4, 0)
  let u₁ : H3 := (-s) • e₀ + s • e₁
  let u₂ : H3 := (Complex.I * s) • e₁
  have hu := hasFDerivAt_blochVec_pi_div_four
  have hP_fd := (smulR.isBoundedBilinearMap.hasFDerivAt (dualR u₀, u₀)).comp (Real.pi / 4, 0)
    ((dualR.hasFDerivAt.comp (Real.pi / 4, 0) hu).prodMk hu)
  have hfderiv_P : ∀ v w,
      fderiv ℝ (fun p ↦ rankOneProjOp (blochVec p)) (Real.pi / 4, 0) v w =
        inner ℂ (fderiv ℝ blochVec (Real.pi / 4, 0) v) w • u₀ +
        inner ℂ u₀ w • fderiv ℝ blochVec (Real.pi / 4, 0) v := fun v w ↦ by
    have hP_eq : (fun p ↦ rankOneProjOp (blochVec p)) =
        (fun p : (H3 →L[ℂ] ℂ) × H3 ↦ smulR p.1 p.2) ∘
          fun x ↦ ((dualR ∘ blochVec) x, blochVec x) := rfl
    rw [hP_eq, hP_fd.fderiv, ← hu.fderiv]
    simp [smulR, dualR, IsBoundedBilinearMap.deriv, InnerProductSpace.toDual_apply_apply, add_comm]
  have hdu1 : fderiv ℝ blochVec (Real.pi / 4, 0) (1, 0) = u₁ := by rw [hu.fderiv]; simp [u₁, s]
  have hdu2 : fderiv ℝ blochVec (Real.pi / 4, 0) (0, 1) = u₂ := by rw [hu.fderiv]; simp [u₂, s]
  have hu0_eq : u₀ = s • e₀ + s • e₁ := by
    simp [u₀, blochVec, s, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hs_conj : (starRingEnd ℂ) s = s := Complex.conj_ofReal _
  have hsq : s * s = 1 / 2 := by
    simp only [s]; norm_cast; rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hin00 : inner ℂ u₀ u₀ = 1 := inner_blochVec_self _
  have hin10 : inner ℂ u₁ u₀ = 0 := by
    rw [hu0_eq]; simp only [u₁, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      inner_e₀_e₀, inner_e₁_e₁, inner_e₀_e₁, inner_e₁_e₀, map_neg, hs_conj]; ring
  have hin01 : inner ℂ u₀ u₁ = 0 := by
    rw [hu0_eq]; simp only [u₁, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      inner_e₀_e₀, inner_e₁_e₁, inner_e₀_e₁, inner_e₁_e₀, hs_conj]; ring
  have hin20 : inner ℂ u₂ u₀ = -Complex.I / 2 := by
    rw [hu0_eq]; simp only [u₂, inner_add_right, inner_smul_left, inner_smul_right,
      inner_e₁_e₀, inner_e₁_e₁, mul_zero, mul_one, zero_add, map_mul, Complex.conj_I, hs_conj]
    calc s * (-Complex.I * s) = -Complex.I * (s * s) := by ring
      _ = -Complex.I / 2 := by rw [hsq]; ring
  have hin02 : inner ℂ u₀ u₂ = Complex.I / 2 := by
    rw [hu0_eq]; simp only [u₂, inner_add_left, inner_smul_left, inner_smul_right,
      inner_e₀_e₁, inner_e₁_e₁, mul_zero, mul_one, zero_add, hs_conj]
    calc Complex.I * s * s = Complex.I * (s * s) := by ring
      _ = Complex.I / 2 := by rw [hsq]; ring
  have hin12 : inner ℂ u₁ u₂ = Complex.I / 2 := by
    simp only [u₁, u₂, inner_add_left, inner_smul_left, inner_smul_right,
      inner_e₀_e₁, inner_e₁_e₁, mul_zero, mul_one, zero_add, hs_conj]
    calc Complex.I * s * s = Complex.I * (s * s) := by ring
      _ = Complex.I / 2 := by rw [hsq]; ring
  have hin21 : inner ℂ u₂ u₁ = -Complex.I / 2 := by
    simp only [u₁, u₂, inner_add_right, inner_smul_left, inner_smul_right,
      inner_e₁_e₀, inner_e₁_e₁, mul_zero, mul_one, zero_add, map_mul, Complex.conj_I, hs_conj]
    calc s * (-Complex.I * s) = -Complex.I * (s * s) := by ring
      _ = -Complex.I / 2 := by rw [hsq]; ring
  have hPu0 : rankOneProjOp (blochVec (Real.pi / 4, 0)) u₀ = u₀ := by
    rw [rankOneProjOp_apply, hin00, one_smul]
  have hdP1_u0 : fderiv ℝ (fun p ↦ rankOneProjOp (blochVec p)) (Real.pi / 4, 0) (1, 0) u₀ = u₁ := by
    rw [hfderiv_P, hdu1, hin10, hin00, zero_smul, one_smul, zero_add]
  have hdP2_u0 : fderiv ℝ (fun p ↦ rankOneProjOp (blochVec p)) (Real.pi / 4, 0) (0, 1) u₀ =
      (-Complex.I / 2) • u₀ + u₂ := by rw [hfderiv_P, hdu2, hin20, hin00, one_smul]
  have hdP1_u2 : fderiv ℝ (fun p ↦ rankOneProjOp (blochVec p)) (Real.pi / 4, 0) (1, 0) u₂ =
      (Complex.I / 2) • u₀ + (Complex.I / 2) • u₁ := by rw [hfderiv_P, hdu1, hin12, hin02]
  have hdP2_u1 : fderiv ℝ (fun p ↦ rankOneProjOp (blochVec p)) (Real.pi / 4, 0) (0, 1) u₁ =
      (-Complex.I / 2) • u₀ := by rw [hfderiv_P, hdu2, hin21, hin01, zero_smul, add_zero]
  have hval :
      projectionCurvature (fun p ↦ rankOneProjOp (blochVec p)) (Real.pi / 4, 0) (1, 0) (0, 1) u₀ =
        Complex.I • u₀ := by
    rw [projectionCurvature_def]
    simp only [ContinuousLinearMap.comp_apply, sub_apply, hPu0, hdP2_u0, hdP1_u0, map_add,
      map_smul, hdP1_u2, hdP2_u1]
    have hcomb : (-Complex.I / 2) • u₁ + ((Complex.I / 2) • u₀ + (Complex.I / 2) • u₁) -
        (-Complex.I / 2) • u₀ = Complex.I • u₀ := by module
    rw [hcomb, map_smul, hPu0]
  intro hzero
  have h0 : Complex.I • u₀ = 0 := by rw [← hval, hzero, zero_apply]
  rcases smul_eq_zero.mp h0 with hI | hu0_zero
  · exact Complex.I_ne_zero hI
  · exact blochVec_ne_zero (Real.pi / 4, 0) hu0_zero

/-- Non-degenerate, non-flat Bloch-sphere witness jointly satisfying all hypotheses of
`quantitative_stability_on_regular_region` with `L ≠ L'` and nonzero projection curvature. -/
theorem exists_nonflat_regular_region_stability_witness :
    ∃ (L L' : (ℝ × ℝ) → EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3))
      (U : Set (ℝ × ℝ)) (γ : ℝ) (m : ℕ),
      U.Nonempty ∧
      IsRegularRegion L U 2 γ m ∧
      IsRegularRegion L' U 2 γ m ∧
      HasBoundedC2Norm U L ∧
      HasBoundedC2Norm U L' ∧
      L ≠ L' ∧
      projectionCurvature
        (fun x ↦ (LinearMap.ker (L x).toLinearMap).starProjection)
        (Real.pi / 4, 0) (1, 0) (0, 1) ≠ 0 := by
  let L : (ℝ × ℝ) → H3 →L[ℂ] H3 := fun p ↦ 1 - rankOneProjOp (blochVec p)
  let L' : (ℝ × ℝ) → H3 →L[ℂ] H3 :=
    fun p ↦ 1 - rankOneProjOp (blochVec (p.1 + Real.pi / 2, p.2))
  let U : Set (ℝ × ℝ) := Metric.ball (Real.pi / 4, 0) (1 / 4)
  have hshift : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ (p.1 + Real.pi / 2, p.2)) :=
    (contDiff_fst.add contDiff_const).prodMk contDiff_snd
  have hcdL : ContDiff ℝ 2 L := contDiff_const.sub contDiff_rankOneProjOp_blochVec
  have hcdL' : ContDiff ℝ 2 L' := contDiff_const.sub (contDiff_rankOneProjOp_blochVec.comp hshift)
  have hregL : IsRegularRegion L U 2 1 1 := by
    rw [isRegularRegion_iff]
    refine ⟨Metric.isOpen_ball, hcdL.contDiffOn,
      fun p _ ↦ hasSpectralGap_one_sub_rankOneProjOp p, fun p _ ↦ ?_⟩
    rw [ker_one_sub_rankOneProjOp p, finrank_span_singleton (blochVec_ne_zero p)]
  have hregL' : IsRegularRegion L' U 2 1 1 := by
    rw [isRegularRegion_iff]
    refine ⟨Metric.isOpen_ball, hcdL'.contDiffOn,
      fun p _ ↦ hasSpectralGap_one_sub_rankOneProjOp (p.1 + Real.pi / 2, p.2), fun p _ ↦ ?_⟩
    rw [ker_one_sub_rankOneProjOp (p.1 + Real.pi / 2, p.2),
      finrank_span_singleton (blochVec_ne_zero _)]
  have hne : L ≠ L' := by
    intro heq
    have h0 := congrArg (fun F ↦ F (0, 0) (blochVec (0, 0))) heq
    have hL0 : L (0, 0) (blochVec (0, 0)) = 0 := by
      have : blochVec (0, 0) ∈ LinearMap.ker (L (0, 0)).toLinearMap := by
        rw [ker_one_sub_rankOneProjOp]; exact Submodule.subset_span (Set.mem_singleton _)
      exact LinearMap.mem_ker.mp this
    rw [hL0] at h0
    have hmem : blochVec (0, 0) ∈ ℂ ∙ blochVec (Real.pi / 2, 0) := by
      rw [← ker_one_sub_rankOneProjOp (Real.pi / 2, 0), LinearMap.mem_ker]
      simpa [L'] using h0.symm
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    have hc0 := congrArg (fun v : H3 ↦ inner ℂ e₀ v) hc
    simp only [blochVec, inner_smul_right, inner_add_right, inner_e₀_e₀, inner_e₀_e₁,
      Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two,
      Complex.ofReal_zero, Complex.ofReal_one, mul_zero, mul_one, add_zero] at hc0
    exact zero_ne_one hc0
  have hcurv : projectionCurvature
      (fun x ↦ (LinearMap.ker (L x).toLinearMap).starProjection)
      (Real.pi / 4, 0) (1, 0) (0, 1) ≠ 0 := by
    have hPeq : (fun x ↦ (LinearMap.ker (L x).toLinearMap).starProjection) =
        (fun x ↦ rankOneProjOp (blochVec x)) := funext starProjection_ker_one_sub_rankOneProjOp
    rw [hPeq]
    exact bloch_projectionCurvature_ne_zero
  exact ⟨L, L', U, 1, 1, ⟨(Real.pi / 4, 0), Metric.mem_ball_self (by norm_num)⟩,
    hregL, hregL', hasBoundedC2Norm_ball_of_contDiff hcdL _ _,
    hasBoundedC2Norm_ball_of_contDiff hcdL' _ _, hne, hcurv⟩

end MainTheoremAndWitness

end

end Papers.arxiv_2605_28326
