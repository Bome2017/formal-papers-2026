module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingbo Dou, Yunyun Hu, and Keqing Peng,
   "Classification of solutions to the Liouville equation with a nonlinear Robin boundary
   condition on the unit disk", arXiv:2609.12847, https://arxiv.org/abs/2609.12847. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12847.Basic
public import Papers.arxiv_2609_12847.HardyMajorization
public import Papers.arxiv_2609_12847.OuterFactor

import Mathlib.Analysis.Complex.AbsMax

/-!
# Boundary Projective Identities, Outer Factorization, and the Exact Hardy Equation

This module develops the Euler differential operator $D = z\,\frac{d}{dz}$ and projective
quadratic differential $\Phi = z^2 q$ for smooth boundary-holomorphic spinor solutions
$Y \in A^\infty(\mathbb{D}; \mathbb{C}^2)$ of the normalized Wronskian and nonlinear Robin
boundary system on the closed unit disk, proves the boundary projective identities on
$\mathbb{S}^1$, identifies $\Phi = (\lambda - 1)\,D h$ with the Euler derivative of the scalar
outer logarithm $h$ of $|Y|^2$, defines the smooth column inner factor $X = Y / g$, derives the
exact Hardy equation $D(D - 1)(g X) = (\lambda - 1)\,X\,D g$ and Wronskian identity
$\det(X', X) = g^{-2}$, and specializes the Hardy spectral majorization and moment identities to
$(Y, g, X)$.

## Main declarations

- **Euler operator and projective differential**:
  `Papers.arxiv_2609_12847.eulerDeriv`, `Papers.arxiv_2609_12847.IsAInfty.eulerDeriv`,
  `Papers.arxiv_2609_12847.eulerDeriv_eq_smul_deriv_of_mem_ball`,
  `Papers.arxiv_2609_12847.holoDerivWithin_two_eq_wronskianDet_smul`,
  `Papers.arxiv_2609_12847.eulerPhi`, `Papers.arxiv_2609_12847.isAInfty_eulerPhi`,
  `Papers.arxiv_2609_12847.eulerDeriv_sub_one_eq_eulerPhi_smul`,
  `Papers.arxiv_2609_12847.deriv_eulerPhi_zero`,
  `Papers.arxiv_2609_12847.taylorCoeff_zero_eulerPhi`,
  `Papers.arxiv_2609_12847.taylorCoeff_one_eulerPhi`,
  `Papers.arxiv_2609_12847.taylorCoeff_two_eulerPhi`.
- **Boundary projective identities on $\mathbb{S}^1$**:
  `Papers.arxiv_2609_12847.contDiff_vecNormSq_circle`,
  `Papers.arxiv_2609_12847.vecNormSq_pos_of_mem_closedBall`,
  `Papers.arxiv_2609_12847.hermInner_eulerDeriv_on_circle`,
  `Papers.arxiv_2609_12847.gram_eulerDeriv_on_circle`,
  `Papers.arxiv_2609_12847.eulerPhi_mul_F_on_circle`,
  `Papers.arxiv_2609_12847.im_eulerPhi_on_circle`.
- **Outer factor identification**:
  `Papers.arxiv_2609_12847.spinorOuterLog`, `Papers.arxiv_2609_12847.spinorOuterFactor`,
  `Papers.arxiv_2609_12847.isAInfty_spinorOuterLog`,
  `Papers.arxiv_2609_12847.isAInfty_spinorOuterFactor`,
  `Papers.arxiv_2609_12847.spinorOuterFactor_ne_zero`,
  `Papers.arxiv_2609_12847.spinorOuterFactor_zero_re_pos`,
  `Papers.arxiv_2609_12847.spinorOuterFactor_zero_im`,
  `Papers.arxiv_2609_12847.norm_sq_spinorOuterFactor_on_sphere`,
  `Papers.arxiv_2609_12847.eulerPhi_eq_mul_eulerDeriv_spinorOuterLog`,
  `Papers.arxiv_2609_12847.taylorCoeff_one_spinorOuterLog_eq_zero`,
  `Papers.arxiv_2609_12847.taylorCoeff_one_spinorOuterFactor_eq_zero`.
- **Inner factor, exact Hardy equation, and moment bridge**:
  `Papers.arxiv_2609_12847.spinorInnerFactor`,
  `Papers.arxiv_2609_12847.isAInfty_spinorInnerFactor`,
  `Papers.arxiv_2609_12847.spinorOuterFactor_smul_spinorInnerFactor`,
  `Papers.arxiv_2609_12847.vecNormSq_spinorInnerFactor_on_sphere`,
  `Papers.arxiv_2609_12847.exact_hardy_eq`,
  `Papers.arxiv_2609_12847.exact_hardy_eq_component`,
  `Papers.arxiv_2609_12847.wronskianDet_holoDerivWithin_spinorInnerFactor`,
  `Papers.arxiv_2609_12847.wronskianDet_spinorInnerFactor`,
  `Papers.arxiv_2609_12847.spinor_first_moment_identity`,
  `Papers.arxiv_2609_12847.spinor_second_moment_identity`,
  `Papers.arxiv_2609_12847.spinor_spectral_majorization_partial`,
  `Papers.arxiv_2609_12847.spinor_spectral_majorization_weighted`,
  `Papers.arxiv_2609_12847.spinor_spectral_majorization_eq_partial`,
  `Papers.arxiv_2609_12847.tsum_sum_norm_taylorCoeff_spinorInnerFactor_sq`.

## Source correspondence

- `arXiv:2609.12847`, Subsection 2.2 ("The outer factor and Hardy equation"):
  - Equations `\eqref{Phi-def}`, `\eqref{Euler-Y}`, and `\eqref{Phi-origin}`:
    `Papers.arxiv_2609_12847.eulerDeriv`, `Papers.arxiv_2609_12847.eulerPhi`,
    `Papers.arxiv_2609_12847.eulerDeriv_sub_one_eq_eulerPhi_smul`,
    `Papers.arxiv_2609_12847.deriv_eulerPhi_zero`.
  - Lemma 2.5 (`\label{boundary-projective}`, `\eqref{Gram-DY}`, `\eqref{Phi-boundary-full}`,
    `\eqref{Im-phi-rep}`):
    `Papers.arxiv_2609_12847.hermInner_eulerDeriv_on_circle`,
    `Papers.arxiv_2609_12847.gram_eulerDeriv_on_circle`,
    `Papers.arxiv_2609_12847.eulerPhi_mul_F_on_circle`,
    `Papers.arxiv_2609_12847.im_eulerPhi_on_circle`.
  - Proposition 2.7 (`\label{projective-outer}`, `\eqref{Phi-aDh}`, `\eqref{h1-b1-zero}`):
    `Papers.arxiv_2609_12847.eulerPhi_eq_mul_eulerDeriv_spinorOuterLog`,
    `Papers.arxiv_2609_12847.taylorCoeff_one_spinorOuterLog_eq_zero`,
    `Papers.arxiv_2609_12847.taylorCoeff_one_spinorOuterFactor_eq_zero`.
  - Equations `\eqref{eq-X-def}`, `\eqref{X-inner}`, and Proposition 2.8
    (`\label{prop-exact-Hardy}`, `\eqref{exact-Hardy}`, `\eqref{Wronskian-X}`):
    `Papers.arxiv_2609_12847.spinorInnerFactor`,
    `Papers.arxiv_2609_12847.vecNormSq_spinorInnerFactor_on_sphere`,
    `Papers.arxiv_2609_12847.exact_hardy_eq`,
    `Papers.arxiv_2609_12847.exact_hardy_eq_component`,
    `Papers.arxiv_2609_12847.wronskianDet_holoDerivWithin_spinorInnerFactor`,
    `Papers.arxiv_2609_12847.wronskianDet_spinorInnerFactor`.
  - Specializations of Lemma 2.9 and Proposition 2.10:
    `Papers.arxiv_2609_12847.spinor_first_moment_identity`,
    `Papers.arxiv_2609_12847.spinor_second_moment_identity`,
    `Papers.arxiv_2609_12847.spinor_spectral_majorization_partial`,
    `Papers.arxiv_2609_12847.spinor_spectral_majorization_weighted`,
    `Papers.arxiv_2609_12847.spinor_spectral_majorization_eq_partial`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology
open scoped ContDiff Real

namespace Papers.arxiv_2609_12847

/-! ### 1. Euler differential operator `D` and projective differential `Φ = z² q` -/

private lemma exp_I_mul_mem_sphere (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) ∈ Metric.sphere (0 : ℂ) 1 := by
  simp [mul_comm Complex.I]

private lemma exp_I_mul_mem_closedBall (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) ∈ Metric.closedBall (0 : ℂ) 1 :=
  Metric.sphere_subset_closedBall (exp_I_mul_mem_sphere θ)

private lemma eqOn_closedBall_of_eqOn_ball {E : Type*} [TopologicalSpace E] [T2Space E]
    {f g : ℂ → E} (hf : ContinuousOn f (Metric.closedBall (0 : ℂ) 1))
    (hg : ContinuousOn g (Metric.closedBall (0 : ℂ) 1))
    (h : Set.EqOn f g (Metric.ball (0 : ℂ) 1)) :
    Set.EqOn f g (Metric.closedBall (0 : ℂ) 1) := by
  have hsub : Metric.closedBall (0 : ℂ) 1 ⊆ closure (Metric.ball (0 : ℂ) 1) := by
    rw [closure_ball (0 : ℂ) one_ne_zero]
  exact h.of_subset_closure hf hg Metric.ball_subset_closedBall hsub

section EulerOperator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The Euler differential operator `D f (z) = z • holoDerivWithin f z` extending `z f'(z)`
smoothly up to the boundary of the closed unit disk for functions in `A^∞(\mathbb{D}; E)`. -/
def eulerDeriv (f : ℂ → E) (z : ℂ) : E :=
  z • holoDerivWithin f z

theorem eulerDeriv_def (f : ℂ → E) (z : ℂ) :
    eulerDeriv f z = z • holoDerivWithin f z := by
  rfl

@[simp]
theorem eulerDeriv_zero (f : ℂ → E) : eulerDeriv f 0 = 0 := by
  simp [eulerDeriv_def]

/-- On the open unit disk `ball 0 1`, `eulerDeriv f z` coincides with `z • deriv f z` whenever `f`
is holomorphic on `ball 0 1`. -/
theorem eulerDeriv_eq_smul_deriv_of_mem_ball {f : ℂ → E}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    eulerDeriv f z = z • deriv f z := by
  rw [eulerDeriv_def, holoDerivWithin_eq_deriv_of_mem_ball hf hz]

/-- The Euler differential operator `eulerDeriv` preserves `A^∞(\mathbb{D}; E)`. -/
theorem IsAInfty.eulerDeriv {f : ℂ → E} (hf : IsAInfty f) :
    IsAInfty (Papers.arxiv_2609_12847.eulerDeriv f) := by
  exact isAInfty_id.smul hf.holoDerivWithin

/-- On the closed unit disk, the radial derivative of `f ∈ A^∞(\mathbb{D}; E)` coincides with its
Euler derivative `D f`. -/
theorem IsAInfty.radialDeriv_eq_eulerDeriv {f : ℂ → E} (hf : IsAInfty f) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    radialDeriv f z = Papers.arxiv_2609_12847.eulerDeriv f z := by
  exact hf.radialDeriv_eq_of_mem_closedBall hz

/-- Angular differentiation along `θ ↦ e^{iθ}` of `f ∈ A^∞(\mathbb{D}; E)` satisfies
`\dot{f} = i D f`. -/
theorem IsAInfty.hasDerivAt_circle_eulerDeriv {f : ℂ → E} (hf : IsAInfty f) (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ f (Complex.exp (Complex.I * (t : ℂ))))
      (Complex.I • Papers.arxiv_2609_12847.eulerDeriv f
        (Complex.exp (Complex.I * (θ : ℂ)))) θ := by
  simpa only [eulerDeriv_def, mul_smul] using hf.hasDerivAt_circle θ

/-- On the open unit disk, `holoDerivWithin (holoDerivWithin f) z` equals `iteratedDeriv 2 f z`
for `f ∈ A^∞(\mathbb{D}; E)`. -/
theorem holoDerivWithin_two_eq_iteratedDeriv {f : ℂ → E} (hf : IsAInfty f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    holoDerivWithin (holoDerivWithin f) z = iteratedDeriv 2 f z := by
  rw [holoDerivWithin_eq_deriv_of_mem_ball hf.holoDerivWithin.differentiableOn hz,
    show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
  exact holoDerivWithin_eq_deriv_of_mem_ball hf.differentiableOn hw

/-- Leibniz rule for `holoDerivWithin` on `closedBall 0 1` under scalar multiplication in
`A^∞(\mathbb{D})`. -/
private lemma holoDerivWithin_smul_of_isAInfty {c : ℂ → ℂ} {f : ℂ → E}
    (hc : IsAInfty c) (hf : IsAInfty f) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    holoDerivWithin (fun w ↦ c w • f w) z =
      holoDerivWithin c z • f z + c z • holoDerivWithin f z := by
  have hcont_lhs : ContinuousOn (holoDerivWithin (fun w ↦ c w • f w))
      (Metric.closedBall (0 : ℂ) 1) :=
    (hc.smul hf).holoDerivWithin.continuousOn
  have hcont_rhs : ContinuousOn (fun w ↦ holoDerivWithin c w • f w + c w • holoDerivWithin f w)
      (Metric.closedBall (0 : ℂ) 1) :=
    (hc.holoDerivWithin.continuousOn.smul hf.continuousOn).add
      (hc.continuousOn.smul hf.holoDerivWithin.continuousOn)
  refine eqOn_closedBall_of_eqOn_ball hcont_lhs hcont_rhs (fun w hw ↦ ?_) hz
  dsimp only
  have hdc : DifferentiableAt ℂ c w :=
    hc.differentiableOn.differentiableAt (Metric.isOpen_ball.mem_nhds hw)
  have hdf : DifferentiableAt ℂ f w :=
    hf.differentiableOn.differentiableAt (Metric.isOpen_ball.mem_nhds hw)
  rw [holoDerivWithin_eq_deriv_of_mem_ball (hc.smul hf).differentiableOn hw,
    holoDerivWithin_eq_deriv_of_mem_ball hc.differentiableOn hw,
    holoDerivWithin_eq_deriv_of_mem_ball hf.differentiableOn hw]
  exact ((hdc.hasDerivAt.smul hdf.hasDerivAt).deriv).trans (add_comm _ _)

/-- Operator identity `D(D - 1) f = z^2 • f''` on the closed unit disk for
`f ∈ A^∞(\mathbb{D}; E)`. -/
theorem eulerDeriv_eulerDeriv_sub_eulerDeriv {f : ℂ → E} (hf : IsAInfty f)
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    eulerDeriv (eulerDeriv f) z - eulerDeriv f z =
      z ^ 2 • holoDerivWithin (holoDerivWithin f) z := by
  have hcont_lhs : ContinuousOn (fun w ↦ eulerDeriv (eulerDeriv f) w - eulerDeriv f w)
      (Metric.closedBall (0 : ℂ) 1) :=
    (hf.eulerDeriv.eulerDeriv.sub hf.eulerDeriv).continuousOn
  have hcont_rhs : ContinuousOn (fun w ↦ w ^ 2 • holoDerivWithin (holoDerivWithin f) w)
      (Metric.closedBall (0 : ℂ) 1) :=
    ((isAInfty_id.pow 2).smul hf.holoDerivWithin.holoDerivWithin).continuousOn
  refine eqOn_closedBall_of_eqOn_ball hcont_lhs hcont_rhs (fun w hw ↦ ?_) hz
  have h1 : holoDerivWithin (fun ζ : ℂ ↦ ζ) w = 1 := by
    have hid : DifferentiableOn ℂ (fun ζ : ℂ ↦ ζ) (Metric.ball (0 : ℂ) 1) := differentiableOn_id
    rw [holoDerivWithin_eq_deriv_of_mem_ball hid hw, deriv_id'']
  change w • holoDerivWithin (fun ζ ↦ ζ • holoDerivWithin f ζ) w - w • holoDerivWithin f w = _
  rw [holoDerivWithin_smul_of_isAInfty isAInfty_id hf.holoDerivWithin
    (Metric.ball_subset_closedBall hw), h1, one_smul, smul_add, smul_smul, ← sq,
    add_sub_cancel_left]

end EulerOperator

/-! ### Component projections and Wronskian consequences for spinors in `A^∞(\mathbb{D}; ℂ²)` -/

/-- Each coordinate `z ↦ Y z j` of a spinor `Y ∈ A^∞(\mathbb{D}; ℂ²)` belongs to
`A^∞(\mathbb{D}; ℂ)`. -/
theorem IsAInfty.eval {Y : ℂ → Fin 2 → ℂ} (hY : IsAInfty Y) (j : Fin 2) :
    IsAInfty (fun z ↦ Y z j) := by
  rw [isAInfty_iff]
  refine ⟨fun z hz ↦ ?_, ?_⟩
  · exact (ContinuousLinearMap.proj (R := ℂ) j).differentiableAt.comp_differentiableWithinAt z
      (hY.differentiableOn z hz)
  · exact (ContinuousLinearMap.proj (R := ℝ) j).contDiff.comp_contDiffOn hY.contDiffOn

/-- Componentwise evaluation of the complex derivative of a `ℂ²`-valued holomorphic map on the
open unit disk. -/
theorem deriv_apply_eq_deriv_comp {Y : ℂ → Fin 2 → ℂ}
    (hY : DifferentiableOn ℂ Y (Metric.ball (0 : ℂ) 1)) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (j : Fin 2) :
    deriv Y z j = deriv (fun w ↦ Y w j) z := by
  have hd : DifferentiableAt ℂ Y z := hY.differentiableAt (Metric.isOpen_ball.mem_nhds hz)
  have hcomp := (ContinuousLinearMap.proj (R := ℂ) j).hasFDerivAt.comp_hasDerivAt z hd.hasDerivAt
  exact hcomp.deriv.symm

/-- Componentwise evaluation of `holoDerivWithin` for a `ℂ²`-valued `A^∞` spinor on the closed
unit disk. -/
theorem holoDerivWithin_apply_eq {Y : ℂ → Fin 2 → ℂ} (hY : IsAInfty Y)
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) (j : Fin 2) :
    holoDerivWithin Y z j = holoDerivWithin (fun w ↦ Y w j) z := by
  have hcont_lhs : ContinuousOn (fun w ↦ holoDerivWithin Y w j) (Metric.closedBall (0 : ℂ) 1) :=
    (hY.holoDerivWithin.eval j).continuousOn
  have hcont_rhs : ContinuousOn (holoDerivWithin (fun w ↦ Y w j)) (Metric.closedBall (0 : ℂ) 1) :=
    (hY.eval j).holoDerivWithin.continuousOn
  refine eqOn_closedBall_of_eqOn_ball hcont_lhs hcont_rhs (fun w hw ↦ ?_) hz
  dsimp only
  rw [holoDerivWithin_eq_deriv_of_mem_ball hY.differentiableOn hw,
    holoDerivWithin_eq_deriv_of_mem_ball (hY.eval j).differentiableOn hw]
  exact deriv_apply_eq_deriv_comp hY.differentiableOn hw j

/-- The Wronskian determinant of two `A^∞` spinor maps lies in `A^∞(𝔻)`. -/
theorem isAInfty_wronskianDet {f g : ℂ → Fin 2 → ℂ} (hf : IsAInfty f) (hg : IsAInfty g) :
    IsAInfty (fun z ↦ wronskianDet (f z) (g z)) := by
  simpa only [wronskianDet_def] using
    ((hf.eval 0).mul (hg.eval 1)).sub ((hf.eval 1).mul (hg.eval 0))

private lemma wronskianDet_smul_left (c : ℂ) (ξ η : Fin 2 → ℂ) :
    wronskianDet (c • ξ) η = c * wronskianDet ξ η := by
  simp only [wronskianDet_def, Pi.smul_apply, smul_eq_mul]; ring

private lemma wronskianDet_smul_right (c : ℂ) (ξ η : Fin 2 → ℂ) :
    wronskianDet ξ (c • η) = c * wronskianDet ξ η := by
  simp only [wronskianDet_def, Pi.smul_apply, smul_eq_mul]; ring

private lemma wronskianDet_add_left (ξ₁ ξ₂ η : Fin 2 → ℂ) :
    wronskianDet (ξ₁ + ξ₂) η = wronskianDet ξ₁ η + wronskianDet ξ₂ η := by
  simp only [wronskianDet_def, Pi.add_apply]; ring

private lemma wronskianDet_cramer (u v w : Fin 2 → ℂ) :
    wronskianDet u v • w = wronskianDet w v • u + wronskianDet u w • v := by
  ext j
  fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, wronskianDet_def, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] <;> ring

private lemma hermInner_smul_left (c : ℂ) (ξ η : Fin 2 → ℂ) :
    hermInner (c • ξ) η = c * hermInner ξ η := by
  simp only [hermInner_def, Pi.smul_apply, smul_eq_mul]; ring

private lemma hermInner_smul_right (c : ℂ) (ξ η : Fin 2 → ℂ) :
    hermInner ξ (c • η) = star c * hermInner ξ η := by
  simp only [hermInner_def, Pi.smul_apply, smul_eq_mul, star_mul]; ring

private lemma hermInner_add_left (ξ₁ ξ₂ η : Fin 2 → ℂ) :
    hermInner (ξ₁ + ξ₂) η = hermInner ξ₁ η + hermInner ξ₂ η := by
  simp only [hermInner_def, Pi.add_apply]; ring

private lemma vecNormSq_smul (c : ℂ) (ξ : Fin 2 → ℂ) :
    vecNormSq (c • ξ) = ‖c‖ ^ 2 * vecNormSq ξ := by
  simp only [vecNormSq_def, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]; ring

/-- Extension of the interior Wronskian normalization `det(Y', Y) = 1` to the entire closed unit
disk `closedBall 0 1` using `holoDerivWithin`. -/
theorem wronskianDet_holoDerivWithin_eq_one {Y : ℂ → Fin 2 → ℂ} (hY : IsAInfty Y)
    (hW : ∀ z ∈ Metric.ball (0 : ℂ) 1, wronskianDet (deriv Y z) (Y z) = 1)
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    wronskianDet (holoDerivWithin Y z) (Y z) = 1 := by
  refine eqOn_closedBall_of_eqOn_ball (isAInfty_wronskianDet hY.holoDerivWithin hY).continuousOn
    continuousOn_const (fun w hw ↦ ?_) hz
  dsimp only
  rw [holoDerivWithin_eq_deriv_of_mem_ball hY.differentiableOn hw]
  exact hW w hw

/-- Smoothness of `z ↦ |Y(z)|²` on the closed unit disk for `Y ∈ A^∞(\mathbb{D}; ℂ²)`. -/
theorem contDiffOn_vecNormSq_of_isAInfty {Y : ℂ → Fin 2 → ℂ} (hY : IsAInfty Y) :
    ContDiffOn ℝ ∞ (fun z ↦ vecNormSq (Y z)) (Metric.closedBall (0 : ℂ) 1) := by
  have hcomp : ∀ j : Fin 2, ContDiffOn ℝ ∞ (fun z ↦ ‖Y z j‖ ^ 2) (Metric.closedBall (0 : ℂ) 1) := by
    intro j
    have hcd := (hY.eval j).contDiffOn
    have hre : ContDiffOn ℝ ∞ (fun z ↦ (Y z j).re) (Metric.closedBall (0 : ℂ) 1) :=
      Complex.reCLM.contDiff.comp_contDiffOn hcd
    have him : ContDiffOn ℝ ∞ (fun z ↦ (Y z j).im) (Metric.closedBall (0 : ℂ) 1) :=
      Complex.imCLM.contDiff.comp_contDiffOn hcd
    refine ((hre.mul hre).add (him.mul him)).congr fun z _ ↦ ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
  simpa only [vecNormSq_def] using (hcomp 0).add (hcomp 1)

/-- Smoothness of the boundary trace `θ ↦ |Y(e^{iθ})|²` on `ℝ` for `Y ∈ A^∞(\mathbb{D}; ℂ²)`. -/
theorem contDiff_vecNormSq_circle {Y : ℂ → Fin 2 → ℂ} (hY : IsAInfty Y) :
    ContDiff ℝ ∞ (fun θ : ℝ ↦ vecNormSq (Y (Complex.exp (Complex.I * (θ : ℂ))))) := by
  have hγ : ContDiff ℝ ∞ (fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ))) :=
    Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  exact (contDiffOn_vecNormSq_of_isAInfty hY).comp_contDiff hγ exp_I_mul_mem_closedBall

/-- Nonvanishing of `|Y(z)|²` on the entire closed unit disk for a Wronskian-normalized spinor
`Y ∈ A^∞(\mathbb{D}; ℂ²)`. -/
theorem vecNormSq_pos_of_mem_closedBall {Y : ℂ → Fin 2 → ℂ} (hY : IsAInfty Y)
    (hW : ∀ z ∈ Metric.ball (0 : ℂ) 1, wronskianDet (deriv Y z) (Y z) = 1)
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    0 < vecNormSq (Y z) := by
  rw [vecNormSq_pos_iff]
  intro h0
  have h1 := wronskianDet_holoDerivWithin_eq_one hY hW hz
  rw [h0, wronskianDet_def] at h1
  simp at h1

private lemma vecNormSq_pos_on_sphere {Y : ℂ → Fin 2 → ℂ} (hY : IsAInfty Y)
    (hW : ∀ z ∈ Metric.ball (0 : ℂ) 1, wronskianDet (deriv Y z) (Y z) = 1) :
    ∀ z ∈ Metric.sphere (0 : ℂ) 1, 0 < vecNormSq (Y z) :=
  fun _ hz ↦ vecNormSq_pos_of_mem_closedBall hY hW (Metric.sphere_subset_closedBall hz)

/-- Second-order projective linear relation `Y'' = det(Y', Y'') • Y` on the closed unit disk for
any Wronskian-normalized spinor `Y ∈ A^∞(\mathbb{D}; ℂ²)`. -/
theorem holoDerivWithin_two_eq_wronskianDet_smul {Y : ℂ → Fin 2 → ℂ} (hY : IsAInfty Y)
    (hW : ∀ z ∈ Metric.ball (0 : ℂ) 1, wronskianDet (deriv Y z) (Y z) = 1)
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    holoDerivWithin (holoDerivWithin Y) z =
      wronskianDet (holoDerivWithin Y z) (holoDerivWithin (holoDerivWithin Y) z) • Y z := by
  have hW_d2_zero : ∀ w ∈ Metric.closedBall (0 : ℂ) 1,
      wronskianDet (holoDerivWithin (holoDerivWithin Y) w) (Y w) = 0 := by
    refine eqOn_closedBall_of_eqOn_ball
      (isAInfty_wronskianDet hY.holoDerivWithin.holoDerivWithin hY).continuousOn
      continuousOn_const fun w hw ↦ ?_
    have hnhds : Metric.ball (0 : ℂ) 1 ∈ 𝓝 w := Metric.isOpen_ball.mem_nhds hw
    have hcomp_deriv : ∀ {f : ℂ → Fin 2 → ℂ} (hf : IsAInfty f) (j : Fin 2),
        HasDerivAt (fun ζ ↦ f ζ j) (holoDerivWithin f w j) w := fun hf j ↦ by
      rw [holoDerivWithin_apply_eq hf (Metric.ball_subset_closedBall hw) j,
        holoDerivWithin_eq_deriv_of_mem_ball (hf.eval j).differentiableOn hw]
      exact ((hf.eval j).differentiableOn.differentiableAt hnhds).hasDerivAt
    have hdet_deriv : HasDerivAt (fun ζ ↦ wronskianDet (holoDerivWithin Y ζ) (Y ζ))
        (wronskianDet (holoDerivWithin (holoDerivWithin Y) w) (Y w)) w := by
      have hsub := ((hcomp_deriv hY.holoDerivWithin 0).fun_mul (hcomp_deriv hY 1)).fun_sub
        ((hcomp_deriv hY.holoDerivWithin 1).fun_mul (hcomp_deriv hY 0))
      convert hsub using 1
      · funext ζ; rw [wronskianDet_def]
      · simp only [wronskianDet_def]; ring
    have hev : (fun ζ ↦ wronskianDet (holoDerivWithin Y ζ) (Y ζ)) =ᶠ[𝓝 w] fun _ ↦ (1 : ℂ) := by
      filter_upwards [hnhds] with ζ hζ
      exact wronskianDet_holoDerivWithin_eq_one hY hW (Metric.ball_subset_closedBall hζ)
    exact hdet_deriv.unique ((hasDerivAt_const w (1 : ℂ)).congr_of_eventuallyEq hev)
  have hcramer := wronskianDet_cramer (holoDerivWithin Y z) (Y z)
    (holoDerivWithin (holoDerivWithin Y) z)
  rw [wronskianDet_holoDerivWithin_eq_one hY hW hz, one_smul, hW_d2_zero z hz, zero_smul,
    zero_add] at hcramer
  exact hcramer

/-- Projective quadratic differential `Φ(z) = z² q(z) = z² det(Y'(z), Y''(z))` associated with a
spinor `Y : ℂ → Fin 2 → ℂ`. -/
def eulerPhi (Y : ℂ → Fin 2 → ℂ) (z : ℂ) : ℂ :=
  z ^ 2 * wronskianDet (holoDerivWithin Y z) (holoDerivWithin (holoDerivWithin Y) z)

theorem eulerPhi_def (Y : ℂ → Fin 2 → ℂ) (z : ℂ) :
    eulerPhi Y z =
      z ^ 2 * wronskianDet (holoDerivWithin Y z) (holoDerivWithin (holoDerivWithin Y) z) := by
  rfl

@[simp]
theorem eulerPhi_zero (Y : ℂ → Fin 2 → ℂ) : eulerPhi Y 0 = 0 := by
  simp [eulerPhi_def]

/-- The projective quadratic differential `eulerPhi Y` belongs to `A^∞(\mathbb{D}; ℂ)` whenever
`Y ∈ A^∞(\mathbb{D}; ℂ²)`. -/
theorem isAInfty_eulerPhi {Y : ℂ → Fin 2 → ℂ} (hY : IsAInfty Y) :
    IsAInfty (eulerPhi Y) := by
  exact (isAInfty_id.pow 2).mul
    (isAInfty_wronskianDet hY.holoDerivWithin hY.holoDerivWithin.holoDerivWithin)

/-- Euler projective differential equation `D(D - 1) Y = Φ Y` on the closed unit disk for any
Wronskian-normalized spinor `Y ∈ A^∞(\mathbb{D}; ℂ²)`. -/
theorem eulerDeriv_sub_one_eq_eulerPhi_smul {Y : ℂ → Fin 2 → ℂ} (hY : IsAInfty Y)
    (hW : ∀ z ∈ Metric.ball (0 : ℂ) 1, wronskianDet (deriv Y z) (Y z) = 1)
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    eulerDeriv (eulerDeriv Y) z - eulerDeriv Y z = eulerPhi Y z • Y z := by
  rw [eulerDeriv_eulerDeriv_sub_eulerDeriv hY hz,
    holoDerivWithin_two_eq_wronskianDet_smul hY hW hz, smul_smul, ← eulerPhi_def]

/-- Vanishing of the first derivative of `Φ = z² q` at the origin: `Φ'(0) = 0`. -/
theorem deriv_eulerPhi_zero {Y : ℂ → Fin 2 → ℂ} (hY : IsAInfty Y) :
    deriv (eulerPhi Y) 0 = 0 := by
  let q : ℂ → ℂ := fun z ↦
    wronskianDet (holoDerivWithin Y z) (holoDerivWithin (holoDerivWithin Y) z)
  have hq : IsAInfty q :=
    isAInfty_wronskianDet hY.holoDerivWithin hY.holoDerivWithin.holoDerivWithin
  have hq0 : DifferentiableAt ℂ q 0 :=
    hq.differentiableOn.differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
  have hsq : HasDerivAt (fun z : ℂ ↦ z ^ 2) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℂ))
  have hprod : HasDerivAt (eulerPhi Y) (0 * q 0 + (0 : ℂ) ^ 2 * deriv q 0) 0 :=
    hsq.fun_mul hq0.hasDerivAt
  simpa using hprod.deriv

/-- The zeroth Taylor coefficient of `eulerPhi Y` at the origin vanishes. -/
theorem taylorCoeff_zero_eulerPhi (Y : ℂ → Fin 2 → ℂ) : taylorCoeff (eulerPhi Y) 0 = 0 := by
  rw [taylorCoeff_zero, eulerPhi_zero]

/-- The first Taylor coefficient of `eulerPhi Y` at the origin vanishes for
`Y ∈ A^∞(\mathbb{D}; ℂ²)`. -/
theorem taylorCoeff_one_eulerPhi {Y : ℂ → Fin 2 → ℂ} (hY : IsAInfty Y) :
    taylorCoeff (eulerPhi Y) 1 = 0 := by
  rw [taylorCoeff_one, deriv_eulerPhi_zero hY]

/-- The second Taylor coefficient of `Φ = z² q` at the origin equals the projective coefficient
`q(0) = det(Y'(0), Y''(0))`. -/
theorem taylorCoeff_two_eulerPhi {Y : ℂ → Fin 2 → ℂ} (hY : IsAInfty Y) :
    taylorCoeff (eulerPhi Y) 2 =
      wronskianDet (holoDerivWithin Y 0) (holoDerivWithin (holoDerivWithin Y) 0) := by
  let q : ℂ → ℂ := fun z ↦
    wronskianDet (holoDerivWithin Y z) (holoDerivWithin (holoDerivWithin Y) z)
  have hq : IsAInfty q :=
    isAInfty_wronskianDet hY.holoDerivWithin hY.holoDerivWithin.holoDerivWithin
  have hsq_coeff : ∀ k : ℕ, taylorCoeff (fun z : ℂ ↦ z ^ 2) k = if k = 2 then 1 else 0 := by
    intro k
    rw [taylorCoeff_def, iteratedDeriv_fun_pow_zero]
    split_ifs with hk
    · subst hk; norm_num
    · simp
  have hsq_diff : DifferentiableOn ℂ (fun z : ℂ ↦ z ^ 2) (Metric.ball (0 : ℂ) 1) :=
    differentiableOn_id.pow 2
  change taylorCoeff (fun z ↦ z ^ 2 * q z) 2 = q 0
  rw [taylorCoeff_mul hsq_diff hq.differentiableOn 2]
  simp_rw [hsq_coeff]
  simp

/-! ### 2. Boundary projective identities on the unit circle -/

private lemma hasDerivWithinAt_hermInner {u v : ℝ → Fin 2 → ℂ} {u' v' : Fin 2 → ℂ}
    {s : Set ℝ} {t : ℝ}
    (hu : HasDerivWithinAt u u' s t) (hv : HasDerivWithinAt v v' s t) :
    HasDerivWithinAt (fun r ↦ hermInner (u r) (v r))
      (hermInner u' (v t) + hermInner (u t) v') s t := by
  have hcomp : ∀ j : Fin 2, HasDerivWithinAt (fun r ↦ u r j * star (v r j))
      (u' j * star (v t j) + u t j * star (v' j)) s t := fun j ↦ by
    have huj : HasDerivWithinAt (fun r ↦ u r j) (u' j) s t := by
      simpa only [Function.comp_def, ContinuousLinearMap.proj_apply] using
        (ContinuousLinearMap.proj (R := ℝ) j).hasFDerivAt.comp_hasDerivWithinAt t hu
    have hvj : HasDerivWithinAt (fun r ↦ v r j) (v' j) s t := by
      simpa only [Function.comp_def, ContinuousLinearMap.proj_apply] using
        (ContinuousLinearMap.proj (R := ℝ) j).hasFDerivAt.comp_hasDerivWithinAt t hv
    have hvj_star : HasDerivWithinAt (fun r ↦ star (v r j)) (star (v' j)) s t := by
      simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
        Complex.star_def] using Complex.conjCLE.hasFDerivAt.comp_hasDerivWithinAt t hvj
    exact huj.fun_mul hvj_star
  have hsum := (hcomp 0).fun_add (hcomp 1)
  convert hsum using 1
  · funext r; rw [hermInner_def]
  · simp only [hermInner_def]; ring

private lemma hasDerivAt_hermInner {u v : ℝ → Fin 2 → ℂ} {u' v' : Fin 2 → ℂ} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ hermInner (u s) (v s)) (hermInner u' (v t) + hermInner (u t) v') t :=
  hasDerivWithinAt_univ.mp (hasDerivWithinAt_hermInner hu.hasDerivWithinAt hv.hasDerivWithinAt)

private lemma hasDerivWithinAt_vecNormSq {u : ℝ → Fin 2 → ℂ} {u' : Fin 2 → ℂ}
    {s : Set ℝ} {t : ℝ} (hu : HasDerivWithinAt u u' s t) :
    HasDerivWithinAt (fun r ↦ vecNormSq (u r)) (2 * (hermInner u' (u t)).re) s t := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t (hasDerivWithinAt_hermInner hu hu)
  have hfun : (fun r ↦ (hermInner (u r) (u r)).re) = fun r ↦ vecNormSq (u r) := by
    funext r; rw [hermInner_self, Complex.ofReal_re]
  have hval : (hermInner u' (u t) + hermInner (u t) u').re = 2 * (hermInner u' (u t)).re := by
    rw [Complex.add_re, ← hermInner_conj_symm u' (u t), Complex.star_def, Complex.conj_re]; ring
  simpa only [Function.comp_def, Complex.reCLM_apply, hfun, hval] using h

private lemma hasDerivAt_vecNormSq {u : ℝ → Fin 2 → ℂ} {u' : Fin 2 → ℂ} {t : ℝ}
    (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s ↦ vecNormSq (u s)) (2 * (hermInner u' (u t)).re) t :=
  hasDerivWithinAt_univ.mp (hasDerivWithinAt_vecNormSq hu.hasDerivWithinAt)

private lemma radialDeriv_vecNormSq_eq_two_re_hermInner {Y : ℂ → Fin 2 → ℂ} (hY : IsAInfty Y)
    {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    radialDeriv (fun w ↦ vecNormSq (Y w)) z = 2 * (hermInner (eulerDeriv Y z) (Y z)).re := by
  have hrayY : HasDerivWithinAt (fun r : ℝ ↦ Y ((r : ℂ) * z)) (eulerDeriv Y z) (Set.Iic 1) 1 := by
    rw [← hY.radialDeriv_eq_eulerDeriv (Metric.sphere_subset_closedBall hz)]
    exact hasDerivWithinAt_radial_of_contDiffOn (hY.contDiffOn.of_le (by simp)) hz
  have hrayF₁ : HasDerivWithinAt (fun r : ℝ ↦ vecNormSq (Y ((r : ℂ) * z)))
      (radialDeriv (fun w ↦ vecNormSq (Y w)) z) (Set.Iic 1) 1 :=
    hasDerivWithinAt_radial_of_contDiffOn
      ((contDiffOn_vecNormSq_of_isAInfty hY).of_le (by simp)) hz
  have hrayF₂ : HasDerivWithinAt (fun r : ℝ ↦ vecNormSq (Y ((r : ℂ) * z)))
      (2 * (hermInner (eulerDeriv Y z) (Y z)).re) (Set.Iic 1) 1 := by
    simpa only [Complex.ofReal_one, one_mul] using hasDerivWithinAt_vecNormSq hrayY
  have hu : UniqueDiffWithinAt ℝ (Set.Iic (1 : ℝ)) 1 := uniqueDiffWithinAt_Iic (1 : ℝ)
  exact (hrayF₁.derivWithin hu).symm.trans (hrayF₂.derivWithin hu)

private lemma deriv_vecNormSq_circle_eq_neg_two_im_hermInner {Y : ℂ → Fin 2 → ℂ} (hY : IsAInfty Y)
    (θ : ℝ) :
    deriv (fun t : ℝ ↦ vecNormSq (Y (Complex.exp (Complex.I * (t : ℂ))))) θ =
      -2 * (hermInner (eulerDeriv Y (Complex.exp (Complex.I * (θ : ℂ))))
        (Y (Complex.exp (Complex.I * (θ : ℂ))))).im := by
  have hd := hasDerivAt_vecNormSq (hY.hasDerivAt_circle_eulerDeriv θ)
  rw [hd.deriv, hermInner_smul_left, Complex.mul_re]
  simp only [Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]
  ring

/-- Boundary pairing identity on the unit circle:
`⟨D Y, Y⟩ = (λ |Y|² - 2 - i ∂_θ(|Y|²)) / 2`. -/
theorem hermInner_eulerDeriv_on_circle {Y : ℂ → Fin 2 → ℂ} {lam : ℝ}
    (hY : IsAInfty Y)
    (hbdry : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      radialDeriv (fun w ↦ vecNormSq (Y w)) z = lam * vecNormSq (Y z) - 2)
    (θ : ℝ) :
    hermInner (eulerDeriv Y (Complex.exp (Complex.I * (θ : ℂ))))
        (Y (Complex.exp (Complex.I * (θ : ℂ)))) =
      (((lam * vecNormSq (Y (Complex.exp (Complex.I * (θ : ℂ)))) - 2 : ℝ) : ℂ) -
        Complex.I *
          ((deriv (fun t : ℝ ↦ vecNormSq (Y (Complex.exp (Complex.I * (t : ℂ))))) θ : ℝ) : ℂ)) /
        2 := by
  set z : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hre : 2 * (hermInner (eulerDeriv Y z) (Y z)).re = lam * vecNormSq (Y z) - 2 := by
    rw [← radialDeriv_vecNormSq_eq_two_re_hermInner hY (exp_I_mul_mem_sphere θ)]
    exact hbdry z (exp_I_mul_mem_sphere θ)
  have him : deriv (fun t : ℝ ↦ vecNormSq (Y (Complex.exp (Complex.I * (t : ℂ))))) θ =
      -2 * (hermInner (eulerDeriv Y z) (Y z)).im :=
    deriv_vecNormSq_circle_eq_neg_two_im_hermInner hY θ
  apply Complex.ext
  · simp only [Complex.div_ofNat_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_self, sub_zero]
    linarith
  · simp only [Complex.div_ofNat_im, Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_sub]
    linarith

/-- Boundary Gram identity on the unit circle: `|Y|² |D Y|² - |⟨D Y, Y⟩|² = 1`. -/
theorem gram_eulerDeriv_on_circle {Y : ℂ → Fin 2 → ℂ} (hY : IsAInfty Y)
    (hW : ∀ z ∈ Metric.ball (0 : ℂ) 1, wronskianDet (deriv Y z) (Y z) = 1) (θ : ℝ) :
    vecNormSq (Y (Complex.exp (Complex.I * (θ : ℂ)))) *
        vecNormSq (eulerDeriv Y (Complex.exp (Complex.I * (θ : ℂ)))) -
      ‖hermInner (eulerDeriv Y (Complex.exp (Complex.I * (θ : ℂ))))
          (Y (Complex.exp (Complex.I * (θ : ℂ))))‖ ^ 2 = 1 := by
  set z : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hz_sp : z ∈ Metric.sphere (0 : ℂ) 1 := exp_I_mul_mem_sphere θ
  have hgram := gram_identity (eulerDeriv Y z) (Y z)
  rw [mul_comm (vecNormSq (eulerDeriv Y z))] at hgram
  rw [hgram, eulerDeriv_def, wronskianDet_smul_left,
    wronskianDet_holoDerivWithin_eq_one hY hW (Metric.sphere_subset_closedBall hz_sp), mul_one,
    mem_sphere_zero_iff_norm.mp hz_sp, one_pow]

/-- Full boundary projective identity on the unit circle expressing `Φ |Y|²` in terms of `|D Y|²`,
`|Y|²`, and its first two angular derivatives. -/
theorem eulerPhi_mul_F_on_circle {Y : ℂ → Fin 2 → ℂ} {lam : ℝ}
    (hY : IsAInfty Y)
    (hW : ∀ z ∈ Metric.ball (0 : ℂ) 1, wronskianDet (deriv Y z) (Y z) = 1)
    (hbdry : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      radialDeriv (fun w ↦ vecNormSq (Y w)) z = lam * vecNormSq (Y z) - 2)
    (θ : ℝ) :
    eulerPhi Y (Complex.exp (Complex.I * (θ : ℂ))) *
        (vecNormSq (Y (Complex.exp (Complex.I * (θ : ℂ)))) : ℂ) =
      (vecNormSq (eulerDeriv Y (Complex.exp (Complex.I * (θ : ℂ)))) : ℂ) -
        ((deriv (deriv (fun t : ℝ ↦ vecNormSq (Y (Complex.exp (Complex.I * (t : ℂ)))))) θ +
          lam * vecNormSq (Y (Complex.exp (Complex.I * (θ : ℂ)))) - 2 : ℝ) : ℂ) / 2 +
        Complex.I * (((1 - lam) / 2 *
          deriv (fun t : ℝ ↦ vecNormSq (Y (Complex.exp (Complex.I * (t : ℂ))))) θ : ℝ) : ℂ) := by
  let Fθ : ℝ → ℝ := fun t ↦ vecNormSq (Y (Complex.exp (Complex.I * (t : ℂ))))
  let c : ℝ → ℂ := fun t ↦
    hermInner (eulerDeriv Y (Complex.exp (Complex.I * (t : ℂ))))
      (Y (Complex.exp (Complex.I * (t : ℂ))))
  set z : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hc_eq : ∀ t : ℝ, c t =
      (((lam * Fθ t - 2 : ℝ) : ℂ) - Complex.I * ((deriv Fθ t : ℝ) : ℂ)) / 2 :=
    fun t ↦ hermInner_eulerDeriv_on_circle hY hbdry t
  have hFθ_smooth : ContDiff ℝ ∞ Fθ := contDiff_vecNormSq_circle hY
  have hdFθ : HasDerivAt Fθ (deriv Fθ θ) θ :=
    (hFθ_smooth.differentiable (by simp) θ).hasDerivAt
  have hFθ_d1 : ContDiff ℝ 1 (deriv Fθ) :=
    (contDiff_succ_iff_deriv.mp (hFθ_smooth.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞))).2.2
  have hddFθ : HasDerivAt (deriv Fθ) (deriv (deriv Fθ) θ) θ :=
    (hFθ_d1.differentiable one_ne_zero θ).hasDerivAt
  have hdc_formula : HasDerivAt c
      ((((lam * deriv Fθ θ : ℝ) : ℂ) - Complex.I * ((deriv (deriv Fθ) θ : ℝ) : ℂ)) / 2) θ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ ((lam * Fθ t - 2 : ℝ) : ℂ))
        ((lam * deriv Fθ θ : ℝ) : ℂ) θ := by
      have hr : HasDerivAt (fun t : ℝ ↦ lam * Fθ t - 2) (lam * deriv Fθ θ) θ := by
        simpa using (hdFθ.const_mul lam).sub_const (2 : ℝ)
      exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ hr
    have h2 : HasDerivAt (fun t : ℝ ↦ Complex.I * ((deriv Fθ t : ℝ) : ℂ))
        (Complex.I * ((deriv (deriv Fθ) θ : ℝ) : ℂ)) θ :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ hddFθ).const_mul Complex.I
    have hdiv := (h1.fun_sub h2).div_const (2 : ℂ)
    exact hdiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ hc_eq t)
  have hdc_euler : HasDerivAt c
      (Complex.I * (eulerPhi Y z * (Fθ θ : ℂ)) + Complex.I * c θ -
        Complex.I * (vecNormSq (eulerDeriv Y z) : ℂ)) θ := by
    have hraw := hasDerivAt_hermInner (hY.eulerDeriv.hasDerivAt_circle_eulerDeriv θ)
      (hY.hasDerivAt_circle_eulerDeriv θ)
    have hDD : eulerDeriv (eulerDeriv Y) z = eulerDeriv Y z + eulerPhi Y z • Y z := by
      have h := eulerDeriv_sub_one_eq_eulerPhi_smul hY hW (exp_I_mul_mem_closedBall θ)
      exact eq_add_of_sub_eq' h
    convert hraw using 1
    rw [hermInner_smul_left, hermInner_smul_right, hDD, hermInner_add_left,
      hermInner_smul_left, hermInner_self, hermInner_self, Complex.star_def, Complex.conj_I]
    ring
  have huniq := hdc_euler.unique hdc_formula
  have hcθ : c θ = (((lam * Fθ θ - 2 : ℝ) : ℂ) - Complex.I * ((deriv Fθ θ : ℝ) : ℂ)) / 2 := hc_eq θ
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hmulI := congrArg (fun w : ℂ ↦ (-Complex.I) * w) huniq
  push_cast at hmulI hcθ ⊢
  linear_combination hmulI - hcθ + (eulerPhi Y z * (Fθ θ : ℂ) + c θ -
    (vecNormSq (eulerDeriv Y z) : ℂ) +
    (((deriv (deriv Fθ) θ : ℝ) : ℂ) / 2)) * hI2

/-- Boundary imaginary-part identity on the unit circle:
`Im Φ(e^{iθ}) = -((λ - 1) ∂_θ(|Y(e^{iθ})|²)) / (2 |Y(e^{iθ})|²)`. -/
theorem im_eulerPhi_on_circle {Y : ℂ → Fin 2 → ℂ} {lam : ℝ}
    (hY : IsAInfty Y)
    (hW : ∀ z ∈ Metric.ball (0 : ℂ) 1, wronskianDet (deriv Y z) (Y z) = 1)
    (hbdry : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      radialDeriv (fun w ↦ vecNormSq (Y w)) z = lam * vecNormSq (Y z) - 2)
    (θ : ℝ) :
    (eulerPhi Y (Complex.exp (Complex.I * (θ : ℂ)))).im =
      -((lam - 1) *
          deriv (fun t : ℝ ↦ vecNormSq (Y (Complex.exp (Complex.I * (t : ℂ))))) θ) /
        (2 * vecNormSq (Y (Complex.exp (Complex.I * (θ : ℂ))))) := by
  have hfull := congrArg Complex.im (eulerPhi_mul_F_on_circle hY hW hbdry θ)
  have hFpos : 0 < vecNormSq (Y (Complex.exp (Complex.I * (θ : ℂ)))) :=
    vecNormSq_pos_of_mem_closedBall hY hW (exp_I_mul_mem_closedBall θ)
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    Complex.add_im, Complex.sub_im, Complex.div_ofNat_im, zero_div, sub_self, zero_add,
    Complex.I_re, Complex.I_im, one_mul] at hfull
  rw [eq_div_iff (by positivity : (2 : ℝ) * vecNormSq (Y (Complex.exp (Complex.I * (θ : ℂ)))) ≠ 0)]
  linarith

/-! ### 3. Outer factor identification -/

/-- Scalar outer logarithm `h = outerLog (|Y|²)` associated with a spinor `Y : ℂ → Fin 2 → ℂ`. -/
def spinorOuterLog (Y : ℂ → Fin 2 → ℂ) : ℂ → ℂ :=
  outerLog (fun z ↦ vecNormSq (Y z))

theorem spinorOuterLog_def (Y : ℂ → Fin 2 → ℂ) (z : ℂ) :
    spinorOuterLog Y z = outerLog (fun w ↦ vecNormSq (Y w)) z := by
  rfl

/-- Scalar outer factor `g = exp(h) = outerFactor (|Y|²)` associated with a spinor
`Y : ℂ → Fin 2 → ℂ`. -/
def spinorOuterFactor (Y : ℂ → Fin 2 → ℂ) : ℂ → ℂ :=
  outerFactor (fun z ↦ vecNormSq (Y z))

theorem spinorOuterFactor_def (Y : ℂ → Fin 2 → ℂ) (z : ℂ) :
    spinorOuterFactor Y z = outerFactor (fun w ↦ vecNormSq (Y w)) z := by
  rfl

/-- Exponential relation `spinorOuterFactor Y z = exp (spinorOuterLog Y z)`. -/
theorem spinorOuterFactor_eq_cexp_spinorOuterLog (Y : ℂ → Fin 2 → ℂ) (z : ℂ) :
    spinorOuterFactor Y z = Complex.exp (spinorOuterLog Y z) := by
  exact outerFactor_def (fun w ↦ vecNormSq (Y w)) z

/-- Regularity `spinorOuterLog Y ∈ A^∞(\mathbb{D}; ℂ)` for a Wronskian-normalized spinor
`Y ∈ A^∞(\mathbb{D}; ℂ²)`. -/
theorem isAInfty_spinorOuterLog {Y : ℂ → Fin 2 → ℂ} (hY : IsAInfty Y)
    (hW : ∀ z ∈ Metric.ball (0 : ℂ) 1, wronskianDet (deriv Y z) (Y z) = 1) :
    IsAInfty (spinorOuterLog Y) := by
  rw [isAInfty_iff]
  exact ⟨differentiableOn_outerLog (contDiff_vecNormSq_circle hY) (vecNormSq_pos_on_sphere hY hW),
    contDiffOn_outerLog (contDiff_vecNormSq_circle hY) (vecNormSq_pos_on_sphere hY hW)⟩

/-- Regularity `spinorOuterFactor Y ∈ A^∞(\mathbb{D}; ℂ)` for a Wronskian-normalized spinor
`Y ∈ A^∞(\mathbb{D}; ℂ²)`. -/
theorem isAInfty_spinorOuterFactor {Y : ℂ → Fin 2 → ℂ} (hY : IsAInfty Y)
    (hW : ∀ z ∈ Metric.ball (0 : ℂ) 1, wronskianDet (deriv Y z) (Y z) = 1) :
    IsAInfty (spinorOuterFactor Y) := by
  rw [isAInfty_iff]
  exact ⟨differentiableOn_outerFactor (contDiff_vecNormSq_circle hY)
      (vecNormSq_pos_on_sphere hY hW),
    contDiffOn_outerFactor (contDiff_vecNormSq_circle hY) (vecNormSq_pos_on_sphere hY hW)⟩

/-- Nonvanishing of `spinorOuterFactor Y` on the closed unit disk. -/
theorem spinorOuterFactor_ne_zero (Y : ℂ → Fin 2 → ℂ) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) 1, spinorOuterFactor Y z ≠ 0 := by
  exact outerFactor_ne_zero (fun w ↦ vecNormSq (Y w))

/-- Strict positivity of the real part of `spinorOuterFactor Y` at the origin. -/
theorem spinorOuterFactor_zero_re_pos (Y : ℂ → Fin 2 → ℂ) :
    0 < (spinorOuterFactor Y 0).re := by
  exact outerFactor_zero_re_pos (fun w ↦ vecNormSq (Y w))

/-- Vanishing of the imaginary part of `spinorOuterFactor Y` at the origin. -/
@[simp]
theorem spinorOuterFactor_zero_im (Y : ℂ → Fin 2 → ℂ) :
    (spinorOuterFactor Y 0).im = 0 := by
  exact outerFactor_zero_im (fun w ↦ vecNormSq (Y w))

/-- Boundary modulus identity `‖g(z)‖² = |Y(z)|²` on the unit circle. -/
theorem norm_sq_spinorOuterFactor_on_sphere {Y : ℂ → Fin 2 → ℂ} (hY : IsAInfty Y)
    (hW : ∀ z ∈ Metric.ball (0 : ℂ) 1, wronskianDet (deriv Y z) (Y z) = 1)
    {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    ‖spinorOuterFactor Y z‖ ^ 2 = vecNormSq (Y z) := by
  exact norm_sq_outerFactor_on_sphere (contDiff_vecNormSq_circle hY)
    (vecNormSq_pos_on_sphere hY hW) hz

/-- Logarithmic Euler derivative relation `D g = (D h) g` on the closed unit disk. -/
theorem eulerDeriv_spinorOuterFactor {Y : ℂ → Fin 2 → ℂ} (hY : IsAInfty Y)
    (hW : ∀ z ∈ Metric.ball (0 : ℂ) 1, wronskianDet (deriv Y z) (Y z) = 1)
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    eulerDeriv (spinorOuterFactor Y) z =
      eulerDeriv (spinorOuterLog Y) z * spinorOuterFactor Y z := by
  have hg := isAInfty_spinorOuterFactor hY hW
  have hh := isAInfty_spinorOuterLog hY hW
  refine eqOn_closedBall_of_eqOn_ball hg.eulerDeriv.continuousOn
    (hh.eulerDeriv.mul hg).continuousOn (fun w hw ↦ ?_) hz
  dsimp only
  rw [eulerDeriv_eq_smul_deriv_of_mem_ball hg.differentiableOn hw,
    eulerDeriv_eq_smul_deriv_of_mem_ball hh.differentiableOn hw, smul_eq_mul, smul_eq_mul,
    spinorOuterFactor_def]
  change w * deriv (outerFactor (fun ζ ↦ vecNormSq (Y ζ))) w =
    w * deriv (outerLog (fun ζ ↦ vecNormSq (Y ζ))) w * outerFactor (fun ζ ↦ vecNormSq (Y ζ)) w
  rw [deriv_outerFactor_eq (contDiff_vecNormSq_circle hY) (vecNormSq_pos_on_sphere hY hW) hw]
  ring

/-- A function holomorphic on the open unit disk and continuous on the closed unit disk that
vanishes at `0` and has zero imaginary part on the unit circle vanishes identically on the closed
unit disk. -/
private lemma eq_zero_of_diffContOnCl_of_im_sphere_zero {w : ℂ → ℂ}
    (hw : DiffContOnCl ℂ w (Metric.ball (0 : ℂ) 1)) (hw0 : w 0 = 0)
    (him : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, (w ζ).im = 0) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) 1, w z = 0 := by
  have hcl : closure (Metric.ball (0 : ℂ) 1) = Metric.closedBall (0 : ℂ) 1 :=
    closure_ball (0 : ℂ) one_ne_zero
  have hfr : frontier (Metric.ball (0 : ℂ) 1) = Metric.sphere (0 : ℂ) 1 :=
    frontier_ball (0 : ℂ) one_ne_zero
  have hbound : ∀ (c : ℂ), (∀ ζ ∈ Metric.sphere (0 : ℂ) 1, (c * w ζ).re = 0) →
      ∀ z ∈ Metric.closedBall (0 : ℂ) 1, (c * w z).re ≤ 0 := fun c hc z hz ↦ by
    have hdc : DiffContOnCl ℂ (fun ζ ↦ Complex.exp (c * w ζ)) (Metric.ball (0 : ℂ) 1) :=
      ⟨Complex.differentiable_exp.comp_differentiableOn (hw.1.const_mul c),
        Complex.continuous_exp.comp_continuousOn (hw.2.const_mul c)⟩
    have hle : ‖Complex.exp (c * w z)‖ ≤ 1 :=
      Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdc
        (fun ζ hζ ↦ by rw [hfr] at hζ; simp [Complex.norm_exp, hc ζ hζ]) (hcl.symm ▸ hz)
    exact Real.exp_le_exp.mp (by simpa [Complex.norm_exp] using hle)
  have him_zero : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, (w z).im = 0 := fun z hz ↦ by
    have h1 := hbound Complex.I (fun ζ hζ ↦ by simp [him ζ hζ]) z hz
    have h2 := hbound (-Complex.I) (fun ζ hζ ↦ by simp [him ζ hζ]) z hz
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im] at h1 h2
    linarith
  have hfderiv_zero : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      fderivWithin ℂ w (Metric.ball (0 : ℂ) 1) z = 0 := fun z hz ↦ by
    have hdw : HasDerivAt w (deriv w z) z :=
      (hw.1.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
    have hdir : ∀ v : ℂ, (v * deriv w z).im = 0 := fun v ↦ by
      have hpath : HasDerivAt (fun t : ℝ ↦ z + v * (t : ℂ)) v (0 : ℝ) := by
        simpa [mul_one] using
          ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul v).const_add z
      have hdw' : HasFDerivAt w
          ((ContinuousLinearMap.toSpanSingleton ℂ (deriv w z)).restrictScalars ℝ)
          (z + v * ((0 : ℝ) : ℂ)) := by
        simpa only [Complex.ofReal_zero, mul_zero, add_zero] using
          hdw.hasFDerivAt.restrictScalars ℝ
      have hcomp : HasDerivAt (fun t : ℝ ↦ (w (z + v * (t : ℂ))).im)
          (v * deriv w z).im (0 : ℝ) := by
        simpa [Function.comp_def] using
          Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hdw'.comp_hasDerivAt (0 : ℝ) hpath)
      have hev : (fun t : ℝ ↦ (w (z + v * (t : ℂ))).im) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) := by
        have hcont : ContinuousAt (fun t : ℝ ↦ z + v * (t : ℂ)) 0 := by fun_prop
        have hmem : (fun t : ℝ ↦ z + v * (t : ℂ)) ⁻¹' Metric.ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℝ) :=
          hcont.preimage_mem_nhds (by simpa using Metric.isOpen_ball.mem_nhds hz)
        filter_upwards [hmem] with t ht
        exact him_zero _ (Metric.ball_subset_closedBall ht)
      exact hcomp.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev)
    have hdz : deriv w z = 0 :=
      Complex.ext (by simpa using hdir Complex.I) (by simpa using hdir 1)
    rw [fderivWithin_of_isOpen Metric.isOpen_ball hz, hdw.hasFDerivAt.fderiv, hdz]
    ext
    simp
  have hball : Set.EqOn w (fun _ ↦ (0 : ℂ)) (Metric.ball (0 : ℂ) 1) := fun z hz ↦ by
    have hconst := (convex_ball (0 : ℂ) 1).is_const_of_fderivWithin_eq_zero hw.1 hfderiv_zero
      hz (Metric.mem_ball_self zero_lt_one)
    exact hconst.trans hw0
  exact fun z hz ↦ eqOn_closedBall_of_eqOn_ball (hcl ▸ hw.2) continuousOn_const hball hz

/-- Identification of the projective quadratic differential with the Euler derivative of the
scalar outer logarithm on the closed unit disk: `Φ(z) = (λ - 1) D h(z)`. -/
theorem eulerPhi_eq_mul_eulerDeriv_spinorOuterLog {Y : ℂ → Fin 2 → ℂ} {lam : ℝ}
    (hY : IsAInfty Y)
    (hW : ∀ z ∈ Metric.ball (0 : ℂ) 1, wronskianDet (deriv Y z) (Y z) = 1)
    (hbdry : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      radialDeriv (fun w ↦ vecNormSq (Y w)) z = lam * vecNormSq (Y z) - 2)
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    eulerPhi Y z = ((lam - 1 : ℝ) : ℂ) * eulerDeriv (spinorOuterLog Y) z := by
  let w : ℂ → ℂ := fun ζ ↦
    eulerPhi Y ζ - ((lam - 1 : ℝ) : ℂ) * eulerDeriv (spinorOuterLog Y) ζ
  have hw_ainf : IsAInfty w :=
    (isAInfty_eulerPhi hY).sub
      ((isAInfty_spinorOuterLog hY hW).eulerDeriv.const_smul ((lam - 1 : ℝ) : ℂ))
  have hw_dc : DiffContOnCl ℂ w (Metric.ball (0 : ℂ) 1) :=
    ⟨hw_ainf.differentiableOn, by rw [closure_ball (0 : ℂ) one_ne_zero]; exact hw_ainf.continuousOn⟩
  have hw0 : w 0 = 0 := by simp [w]
  have hw_im : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, (w ζ).im = 0 := by
    intro ζ hζ
    have hznorm : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
    have hζ_exp : Complex.exp (Complex.I * (Complex.arg ζ : ℂ)) = ζ := by
      have harg := Complex.norm_mul_exp_arg_mul_I ζ
      rw [hznorm, Complex.ofReal_one, one_mul, mul_comm] at harg
      exact harg
    rw [← hζ_exp]
    have hphi := im_eulerPhi_on_circle hY hW hbdry (Complex.arg ζ)
    have hDh := im_eulerDeriv_outerLog_on_sphere (contDiff_vecNormSq_circle hY)
      (vecNormSq_pos_on_sphere hY hW) (Complex.arg ζ)
    have hfun_log : spinorOuterLog Y = outerLog (fun x ↦ vecNormSq (Y x)) :=
      funext (spinorOuterLog_def Y)
    have hDh' : (eulerDeriv (spinorOuterLog Y) (Complex.exp (Complex.I * (Complex.arg ζ : ℂ)))).im =
        -(1 / 2) *
          deriv (fun t : ℝ ↦ vecNormSq (Y (Complex.exp (Complex.I * (t : ℂ))))) (Complex.arg ζ) /
          vecNormSq (Y (Complex.exp (Complex.I * (Complex.arg ζ : ℂ)))) := by
      simpa only [eulerDeriv_def, holoDerivWithin_def, hfun_log, smul_eq_mul] using hDh
    simp only [w, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, hphi, hDh']
    ring
  have hzero := eq_zero_of_diffContOnCl_of_im_sphere_zero hw_dc hw0 hw_im z hz
  exact sub_eq_zero.mp hzero

/-- Vanishing of the linear Taylor coefficient `h₁ = h'(0) = 0` of the outer logarithm whenever
`λ ≠ 1`. -/
theorem taylorCoeff_one_spinorOuterLog_eq_zero {Y : ℂ → Fin 2 → ℂ} {lam : ℝ}
    (hY : IsAInfty Y)
    (hW : ∀ z ∈ Metric.ball (0 : ℂ) 1, wronskianDet (deriv Y z) (Y z) = 1)
    (hbdry : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      radialDeriv (fun w ↦ vecNormSq (Y w)) z = lam * vecNormSq (Y z) - 2)
    (hlam : lam ≠ 1) :
    taylorCoeff (spinorOuterLog Y) 1 = 0 := by
  have hh := isAInfty_spinorOuterLog hY hW
  have hev : eulerPhi Y =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ ((lam - 1 : ℝ) : ℂ) * (z * deriv (spinorOuterLog Y) z) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)] with z hz
    rw [eulerPhi_eq_mul_eulerDeriv_spinorOuterLog hY hW hbdry (Metric.ball_subset_closedBall hz),
      eulerDeriv_eq_smul_deriv_of_mem_ball hh.differentiableOn hz, smul_eq_mul]
  have hd_h' : DifferentiableAt ℂ (deriv (spinorOuterLog Y)) 0 :=
    (hh.differentiableOn.deriv Metric.isOpen_ball).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
  have hd_zDh : HasDerivAt (fun z ↦ z * deriv (spinorOuterLog Y) z)
      (deriv (spinorOuterLog Y) 0) 0 := by
    simpa using (hasDerivAt_id' (0 : ℂ)).fun_mul hd_h'.hasDerivAt
  have hd_rhs : HasDerivAt (eulerPhi Y)
      (((lam - 1 : ℝ) : ℂ) * deriv (spinorOuterLog Y) 0) 0 :=
    (hd_zDh.const_mul ((lam - 1 : ℝ) : ℂ)).congr_of_eventuallyEq hev
  have hzero : ((lam - 1 : ℝ) : ℂ) * deriv (spinorOuterLog Y) 0 = 0 := by
    rw [← hd_rhs.deriv, deriv_eulerPhi_zero hY]
  have ha_ne : ((lam - 1 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hlam)
  rw [taylorCoeff_one]
  exact (mul_eq_zero.mp hzero).resolve_left ha_ne

/-- Vanishing of the linear Taylor coefficient `b₁ = g'(0) = 0` of the outer factor whenever
`λ ≠ 1`. -/
theorem taylorCoeff_one_spinorOuterFactor_eq_zero {Y : ℂ → Fin 2 → ℂ} {lam : ℝ}
    (hY : IsAInfty Y)
    (hW : ∀ z ∈ Metric.ball (0 : ℂ) 1, wronskianDet (deriv Y z) (Y z) = 1)
    (hbdry : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      radialDeriv (fun w ↦ vecNormSq (Y w)) z = lam * vecNormSq (Y z) - 2)
    (hlam : lam ≠ 1) :
    taylorCoeff (spinorOuterFactor Y) 1 = 0 := by
  have hh1 : deriv (spinorOuterLog Y) 0 = 0 := by
    simpa only [taylorCoeff_one] using taylorCoeff_one_spinorOuterLog_eq_zero hY hW hbdry hlam
  rw [taylorCoeff_one]
  change deriv (outerFactor (fun w ↦ vecNormSq (Y w))) 0 = 0
  rw [deriv_outerFactor_eq (contDiff_vecNormSq_circle hY) (vecNormSq_pos_on_sphere hY hW)
    (Metric.mem_ball_self zero_lt_one)]
  change spinorOuterFactor Y 0 * deriv (spinorOuterLog Y) 0 = 0
  rw [hh1, mul_zero]

/-! ### 4. Inner factor `X = Y / g`, exact Hardy equation, and moment bridge -/

/-- The column inner factor `X = g⁻¹ • Y` associated with a spinor `Y : ℂ → Fin 2 → ℂ`. -/
def spinorInnerFactor (Y : ℂ → Fin 2 → ℂ) (z : ℂ) : Fin 2 → ℂ :=
  (spinorOuterFactor Y z)⁻¹ • Y z

theorem spinorInnerFactor_def (Y : ℂ → Fin 2 → ℂ) (z : ℂ) :
    spinorInnerFactor Y z = (spinorOuterFactor Y z)⁻¹ • Y z := by
  rfl

@[simp]
theorem spinorInnerFactor_apply (Y : ℂ → Fin 2 → ℂ) (z : ℂ) (j : Fin 2) :
    spinorInnerFactor Y z j = (spinorOuterFactor Y z)⁻¹ * Y z j := by
  rfl

/-- Regularity `spinorInnerFactor Y ∈ A^∞(\mathbb{D}; ℂ²)` for a Wronskian-normalized spinor
`Y ∈ A^∞(\mathbb{D}; ℂ²)`. -/
theorem isAInfty_spinorInnerFactor {Y : ℂ → Fin 2 → ℂ} (hY : IsAInfty Y)
    (hW : ∀ z ∈ Metric.ball (0 : ℂ) 1, wronskianDet (deriv Y z) (Y z) = 1) :
    IsAInfty (spinorInnerFactor Y) := by
  exact ((isAInfty_spinorOuterFactor hY hW).inv (spinorOuterFactor_ne_zero Y)).smul hY

/-- Factorization `g(z) • X(z) = Y(z)` everywhere on `ℂ`. -/
theorem spinorOuterFactor_smul_spinorInnerFactor (Y : ℂ → Fin 2 → ℂ) (z : ℂ) :
    spinorOuterFactor Y z • spinorInnerFactor Y z = Y z := by
  have hne : spinorOuterFactor Y z ≠ 0 := by
    rw [spinorOuterFactor_eq_cexp_spinorOuterLog]
    exact Complex.exp_ne_zero _
  rw [spinorInnerFactor_def, smul_smul, mul_inv_cancel₀ hne, one_smul]

/-- Coordinatewise factorization `g(z) * X_j(z) = Y_j(z)` everywhere on `ℂ`. -/
theorem spinorOuterFactor_mul_spinorInnerFactor_apply (Y : ℂ → Fin 2 → ℂ) (z : ℂ) (j : Fin 2) :
    spinorOuterFactor Y z * spinorInnerFactor Y z j = Y z j := by
  simpa only [Pi.smul_apply, smul_eq_mul] using
    congrFun (spinorOuterFactor_smul_spinorInnerFactor Y z) j

/-- Unit-sphere boundary normalization `|X(z)|² = 1` on `sphere 0 1`. -/
theorem vecNormSq_spinorInnerFactor_on_sphere {Y : ℂ → Fin 2 → ℂ} (hY : IsAInfty Y)
    (hW : ∀ z ∈ Metric.ball (0 : ℂ) 1, wronskianDet (deriv Y z) (Y z) = 1)
    {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    vecNormSq (spinorInnerFactor Y z) = 1 := by
  have hpos : 0 < vecNormSq (Y z) :=
    vecNormSq_pos_of_mem_closedBall hY hW (Metric.sphere_subset_closedBall hz)
  rw [spinorInnerFactor_def, vecNormSq_smul, norm_inv, inv_pow,
    norm_sq_spinorOuterFactor_on_sphere hY hW hz, inv_mul_cancel₀ hpos.ne']

/-- Unit-sphere sum normalization `∑ j : Fin 2, ‖X_j(z)‖² = 1` on `sphere 0 1`. -/
theorem sum_norm_sq_spinorInnerFactor_on_sphere {Y : ℂ → Fin 2 → ℂ} (hY : IsAInfty Y)
    (hW : ∀ z ∈ Metric.ball (0 : ℂ) 1, wronskianDet (deriv Y z) (Y z) = 1)
    {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    ∑ j : Fin 2, ‖spinorInnerFactor Y z j‖ ^ 2 = 1 := by
  rw [Fin.sum_univ_two, ← vecNormSq_def]
  exact vecNormSq_spinorInnerFactor_on_sphere hY hW hz

/-- **Exact Hardy equation** (vector form on `closedBall 0 1`):
`D(D - 1) Y = ((λ - 1) D g) • X`. -/
theorem exact_hardy_eq {Y : ℂ → Fin 2 → ℂ} {lam : ℝ}
    (hY : IsAInfty Y)
    (hW : ∀ z ∈ Metric.ball (0 : ℂ) 1, wronskianDet (deriv Y z) (Y z) = 1)
    (hbdry : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      radialDeriv (fun w ↦ vecNormSq (Y w)) z = lam * vecNormSq (Y z) - 2)
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    eulerDeriv (eulerDeriv Y) z - eulerDeriv Y z =
      (((lam - 1 : ℝ) : ℂ) * eulerDeriv (spinorOuterFactor Y) z) • spinorInnerFactor Y z := by
  rw [eulerDeriv_sub_one_eq_eulerPhi_smul hY hW hz,
    eulerPhi_eq_mul_eulerDeriv_spinorOuterLog hY hW hbdry hz,
    ← spinorOuterFactor_smul_spinorInnerFactor Y z, smul_smul, mul_assoc,
    ← eulerDeriv_spinorOuterFactor hY hW hz]

/-- **Exact Hardy equation** (component form on `ball 0 1`):
`z² (g X_j)''(z) = (λ - 1) z g'(z) X_j(z)` for each `j : Fin 2`. -/
theorem exact_hardy_eq_component {Y : ℂ → Fin 2 → ℂ} {lam : ℝ}
    (hY : IsAInfty Y)
    (hW : ∀ z ∈ Metric.ball (0 : ℂ) 1, wronskianDet (deriv Y z) (Y z) = 1)
    (hbdry : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      radialDeriv (fun w ↦ vecNormSq (Y w)) z = lam * vecNormSq (Y z) - 2)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (j : Fin 2) :
    z ^ 2 * iteratedDeriv 2 (fun w ↦ spinorOuterFactor Y w * spinorInnerFactor Y w j) z =
      ((lam - 1 : ℝ) : ℂ) * z * deriv (spinorOuterFactor Y) z * spinorInnerFactor Y z j := by
  have hfun : (fun w ↦ spinorOuterFactor Y w * spinorInnerFactor Y w j) = fun w ↦ Y w j :=
    funext fun w ↦ spinorOuterFactor_mul_spinorInnerFactor_apply Y w j
  have hcomp := congrFun (exact_hardy_eq hY hW hbdry (Metric.ball_subset_closedBall hz)) j
  have hlhs : (eulerDeriv (eulerDeriv Y) z - eulerDeriv Y z) j =
      z ^ 2 * iteratedDeriv 2 (fun w ↦ Y w j) z := by
    rw [eulerDeriv_eulerDeriv_sub_eulerDeriv hY (Metric.ball_subset_closedBall hz),
      Pi.smul_apply, smul_eq_mul,
      holoDerivWithin_apply_eq hY.holoDerivWithin (Metric.ball_subset_closedBall hz) j,
      ← holoDerivWithin_two_eq_iteratedDeriv (hY.eval j) hz]
    congr 1
    refine eqOn_closedBall_of_eqOn_ball (hY.holoDerivWithin.eval j).holoDerivWithin.continuousOn
      (hY.eval j).holoDerivWithin.holoDerivWithin.continuousOn (fun w hw ↦ ?_)
      (Metric.ball_subset_closedBall hz)
    rw [holoDerivWithin_eq_deriv_of_mem_ball (hY.holoDerivWithin.eval j).differentiableOn hw,
      holoDerivWithin_eq_deriv_of_mem_ball (hY.eval j).holoDerivWithin.differentiableOn hw]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hw] with ζ hζ
    exact holoDerivWithin_apply_eq hY (Metric.ball_subset_closedBall hζ) j
  rw [hfun, ← hlhs, hcomp, Pi.smul_apply, smul_eq_mul,
    eulerDeriv_eq_smul_deriv_of_mem_ball (isAInfty_spinorOuterFactor hY hW).differentiableOn hz,
    smul_eq_mul]
  ring

/-- Wronskian identity `det(X', X) = (g²)⁻¹` on the closed unit disk using `holoDerivWithin`. -/
theorem wronskianDet_holoDerivWithin_spinorInnerFactor {Y : ℂ → Fin 2 → ℂ} (hY : IsAInfty Y)
    (hW : ∀ z ∈ Metric.ball (0 : ℂ) 1, wronskianDet (deriv Y z) (Y z) = 1)
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    wronskianDet (holoDerivWithin (spinorInnerFactor Y) z) (spinorInnerFactor Y z) =
      (spinorOuterFactor Y z ^ 2)⁻¹ := by
  let gInv : ℂ → ℂ := fun w ↦ (spinorOuterFactor Y w)⁻¹
  have hgInv : IsAInfty gInv :=
    (isAInfty_spinorOuterFactor hY hW).inv (spinorOuterFactor_ne_zero Y)
  have hdX : holoDerivWithin (spinorInnerFactor Y) z =
      holoDerivWithin gInv z • Y z + gInv z • holoDerivWithin Y z :=
    holoDerivWithin_smul_of_isAInfty hgInv hY hz
  rw [hdX, spinorInnerFactor_def, wronskianDet_add_left, wronskianDet_smul_left,
    wronskianDet_smul_right, wronskianDet_self, mul_zero, mul_zero, zero_add,
    wronskianDet_smul_left, wronskianDet_smul_right, wronskianDet_holoDerivWithin_eq_one hY hW hz,
    mul_one]
  simp only [gInv, sq, mul_inv]

/-- Wronskian identity `det(X', X) = (g²)⁻¹` on the open unit disk using `deriv`. -/
theorem wronskianDet_spinorInnerFactor {Y : ℂ → Fin 2 → ℂ} (hY : IsAInfty Y)
    (hW : ∀ z ∈ Metric.ball (0 : ℂ) 1, wronskianDet (deriv Y z) (Y z) = 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    wronskianDet (deriv (spinorInnerFactor Y) z) (spinorInnerFactor Y z) =
      (spinorOuterFactor Y z ^ 2)⁻¹ := by
  rw [← holoDerivWithin_eq_deriv_of_mem_ball (isAInfty_spinorInnerFactor hY hW).differentiableOn hz]
  exact wronskianDet_holoDerivWithin_spinorInnerFactor hY hW (Metric.ball_subset_closedBall hz)

/-! ### Direct Hardy moment and spectral majorization bridges for `(Y, g, X)` -/

/-- Parseval identity for the Taylor coefficients of the column inner factor `X = Y / g`:
`∑' n, ∑ j : Fin 2, ‖X_{n,j}‖² = 1`. -/
theorem tsum_sum_norm_taylorCoeff_spinorInnerFactor_sq {Y : ℂ → Fin 2 → ℂ} (hY : IsAInfty Y)
    (hW : ∀ z ∈ Metric.ball (0 : ℂ) 1, wronskianDet (deriv Y z) (Y z) = 1) :
    ∑' n : ℕ, ∑ j : Fin 2, ‖taylorCoeff (fun w ↦ spinorInnerFactor Y w j) n‖ ^ 2 = 1 :=
  tsum_sum_norm_taylorCoeff_sq_eq_one
    (fun j ↦ ((isAInfty_spinorInnerFactor hY hW).eval j).differentiableOn)
    (fun j ↦ ((isAInfty_spinorInnerFactor hY hW).eval j).continuousOn)
    (fun _ hz ↦ sum_norm_sq_spinorInnerFactor_on_sphere hY hW hz)

private lemma spinorOuterFactor_mul_spinorInnerFactor_fun (Y : ℂ → Fin 2 → ℂ) (j : Fin 2) :
    (fun w ↦ spinorOuterFactor Y w * spinorInnerFactor Y w j) = fun w ↦ Y w j :=
  funext fun w ↦ spinorOuterFactor_mul_spinorInnerFactor_apply Y w j

/-- Cauchy-product formula expressing the Taylor coefficients of `Y = g X` from those of
`g = spinorOuterFactor Y` and `X = spinorInnerFactor Y`. -/
theorem taylorCoeff_eq_sum_spinorFactor {Y : ℂ → Fin 2 → ℂ} (hY : IsAInfty Y)
    (hW : ∀ z ∈ Metric.ball (0 : ℂ) 1, wronskianDet (deriv Y z) (Y z) = 1)
    (j : Fin 2) (n : ℕ) :
    taylorCoeff (fun w ↦ Y w j) n =
      ∑ k ∈ Finset.range (n + 1),
        taylorCoeff (spinorOuterFactor Y) k *
          taylorCoeff (fun w ↦ spinorInnerFactor Y w j) (n - k) := by
  rw [← spinorOuterFactor_mul_spinorInnerFactor_fun Y j]
  exact taylorCoeff_mul (isAInfty_spinorOuterFactor hY hW).differentiableOn
    ((isAInfty_spinorInnerFactor hY hW).eval j).differentiableOn n

/-- **First Hardy moment identity** specialized to a spinor `Y` and its scalar outer factor
`g = spinorOuterFactor Y`. -/
theorem spinor_first_moment_identity {Y : ℂ → Fin 2 → ℂ} {lam : ℝ}
    (hY : IsAInfty Y)
    (hW : ∀ z ∈ Metric.ball (0 : ℂ) 1, wronskianDet (deriv Y z) (Y z) = 1)
    (hbdry : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      radialDeriv (fun w ↦ vecNormSq (Y w)) z = lam * vecNormSq (Y z) - 2) :
    ∑' n : ℕ, (n : ℝ) * ((n : ℝ) - 1) *
        (∑ j : Fin 2, ‖taylorCoeff (fun w ↦ Y w j) n‖ ^ 2) =
      (lam - 1) * ∑' n : ℕ, (n : ℝ) * ‖taylorCoeff (spinorOuterFactor Y) n‖ ^ 2 := by
  simpa only [spinorOuterFactor_mul_spinorInnerFactor_fun] using
    first_moment_identity
      (isAInfty_spinorOuterFactor hY hW).differentiableOn
      (isAInfty_spinorOuterFactor hY hW).contDiffOn
      (fun j ↦ ((isAInfty_spinorInnerFactor hY hW).eval j).differentiableOn)
      (fun j ↦ ((isAInfty_spinorInnerFactor hY hW).eval j).contDiffOn)
      (fun _ hz ↦ sum_norm_sq_spinorInnerFactor_on_sphere hY hW hz)
      (fun _ hz j ↦ exact_hardy_eq_component hY hW hbdry hz j)

/-- **Second Hardy moment identity** specialized to a spinor `Y` and its scalar outer factor
`g = spinorOuterFactor Y`. -/
theorem spinor_second_moment_identity {Y : ℂ → Fin 2 → ℂ} {lam : ℝ}
    (hY : IsAInfty Y)
    (hW : ∀ z ∈ Metric.ball (0 : ℂ) 1, wronskianDet (deriv Y z) (Y z) = 1)
    (hbdry : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      radialDeriv (fun w ↦ vecNormSq (Y w)) z = lam * vecNormSq (Y z) - 2) :
    ∑' n : ℕ, (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 *
        (∑ j : Fin 2, ‖taylorCoeff (fun w ↦ Y w j) n‖ ^ 2) =
      (lam - 1) ^ 2 * ∑' n : ℕ, (n : ℝ) ^ 2 * ‖taylorCoeff (spinorOuterFactor Y) n‖ ^ 2 := by
  simpa only [spinorOuterFactor_mul_spinorInnerFactor_fun] using
    second_moment_identity
      (isAInfty_spinorOuterFactor hY hW).differentiableOn
      (isAInfty_spinorOuterFactor hY hW).contDiffOn
      (fun j ↦ ((isAInfty_spinorInnerFactor hY hW).eval j).differentiableOn)
      (fun j ↦ ((isAInfty_spinorInnerFactor hY hW).eval j).contDiffOn)
      (fun _ hz ↦ sum_norm_sq_spinorInnerFactor_on_sphere hY hW hz)
      (fun _ hz j ↦ exact_hardy_eq_component hY hW hbdry hz j)

/-- Partial-sum Hardy spectral majorization for a spinor `Y` and its scalar outer factor
`g = spinorOuterFactor Y`. -/
theorem spinor_spectral_majorization_partial {Y : ℂ → Fin 2 → ℂ} (hY : IsAInfty Y)
    (hW : ∀ z ∈ Metric.ball (0 : ℂ) 1, wronskianDet (deriv Y z) (Y z) = 1) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), (∑ j : Fin 2, ‖taylorCoeff (fun w ↦ Y w j) n‖ ^ 2) ≤
      ∑ n ∈ Finset.range (N + 1), ‖taylorCoeff (spinorOuterFactor Y) n‖ ^ 2 := by
  simpa only [spinorOuterFactor_mul_spinorInnerFactor_fun] using
    spectral_majorization_partial_disk
      (isAInfty_spinorOuterFactor hY hW).differentiableOn
      (isAInfty_spinorOuterFactor hY hW).continuousOn
      (fun j ↦ ((isAInfty_spinorInnerFactor hY hW).eval j).differentiableOn)
      (fun j ↦ ((isAInfty_spinorInnerFactor hY hW).eval j).continuousOn)
      (fun _ hz ↦ sum_norm_sq_spinorInnerFactor_on_sphere hY hW hz) N

/-- Monotone-weighted Hardy spectral majorization for a spinor `Y` and its scalar outer factor
`g = spinorOuterFactor Y`. -/
theorem spinor_spectral_majorization_weighted {Y : ℂ → Fin 2 → ℂ} (hY : IsAInfty Y)
    (hW : ∀ z ∈ Metric.ball (0 : ℂ) 1, wronskianDet (deriv Y z) (Y z) = 1)
    {w : ℕ → ℝ} (hw_nonneg : ∀ n, 0 ≤ w n) (hw_mono : Monotone w)
    (hA_sum : Summable (fun n : ℕ ↦ w n * ∑ j : Fin 2, ‖taylorCoeff (fun z ↦ Y z j) n‖ ^ 2))
    (hb_sum : Summable (fun n : ℕ ↦ w n * ‖taylorCoeff (spinorOuterFactor Y) n‖ ^ 2)) :
    ∑' n : ℕ, w n * ‖taylorCoeff (spinorOuterFactor Y) n‖ ^ 2 ≤
      ∑' n : ℕ, w n * (∑ j : Fin 2, ‖taylorCoeff (fun z ↦ Y z j) n‖ ^ 2) := by
  simpa only [spinorOuterFactor_mul_spinorInnerFactor_fun] using
    spectral_majorization_weighted_disk
      (isAInfty_spinorOuterFactor hY hW).differentiableOn
      (isAInfty_spinorOuterFactor hY hW).continuousOn
      (fun j ↦ ((isAInfty_spinorInnerFactor hY hW).eval j).differentiableOn)
      (fun j ↦ ((isAInfty_spinorInnerFactor hY hW).eval j).continuousOn)
      (fun _ hz ↦ sum_norm_sq_spinorInnerFactor_on_sphere hY hW hz)
      hw_nonneg hw_mono
      (by simpa only [spinorOuterFactor_mul_spinorInnerFactor_fun] using hA_sum) hb_sum

/-- Equality case of monotone-weighted Hardy spectral majorization for a spinor `Y` and its scalar
outer factor `g = spinorOuterFactor Y`. -/
theorem spinor_spectral_majorization_eq_partial {Y : ℂ → Fin 2 → ℂ} (hY : IsAInfty Y)
    (hW : ∀ z ∈ Metric.ball (0 : ℂ) 1, wronskianDet (deriv Y z) (Y z) = 1)
    {w : ℕ → ℝ} (hw_nonneg : ∀ n, 0 ≤ w n) (hw_mono : Monotone w)
    (hA_sum : Summable (fun n : ℕ ↦ w n * ∑ j : Fin 2, ‖taylorCoeff (fun z ↦ Y z j) n‖ ^ 2))
    (hb_sum : Summable (fun n : ℕ ↦ w n * ‖taylorCoeff (spinorOuterFactor Y) n‖ ^ 2))
    (heq : ∑' n : ℕ, w n * (∑ j : Fin 2, ‖taylorCoeff (fun z ↦ Y z j) n‖ ^ 2) =
      ∑' n : ℕ, w n * ‖taylorCoeff (spinorOuterFactor Y) n‖ ^ 2)
    {N : ℕ} (hwN : w N < w (N + 1)) :
    ∑ n ∈ Finset.range (N + 1), (∑ j : Fin 2, ‖taylorCoeff (fun z ↦ Y z j) n‖ ^ 2) =
      ∑ n ∈ Finset.range (N + 1), ‖taylorCoeff (spinorOuterFactor Y) n‖ ^ 2 := by
  simpa only [spinorOuterFactor_mul_spinorInnerFactor_fun] using
    spectral_majorization_eq_partial_disk
      (isAInfty_spinorOuterFactor hY hW).differentiableOn
      (isAInfty_spinorOuterFactor hY hW).continuousOn
      (fun j ↦ ((isAInfty_spinorInnerFactor hY hW).eval j).differentiableOn)
      (fun j ↦ ((isAInfty_spinorInnerFactor hY hW).eval j).continuousOn)
      (fun _ hz ↦ sum_norm_sq_spinorInnerFactor_on_sphere hY hW hz)
      hw_nonneg hw_mono
      (by simpa only [spinorOuterFactor_mul_spinorInnerFactor_fun] using hA_sum) hb_sum
      (by simpa only [spinorOuterFactor_mul_spinorInnerFactor_fun] using heq) hwN

end Papers.arxiv_2609_12847

end

end
