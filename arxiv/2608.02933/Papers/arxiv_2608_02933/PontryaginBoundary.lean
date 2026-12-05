module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiguang Yu, Louis Shuo Wang, "From Flows to
   Maps: Sampling Laws for Attractor Intensity and Bounded-Noise Escape", arXiv:2608.02933,
   https://arxiv.org/abs/2608.02933. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Papers.arxiv_2608_02933.Anisotropic
public import Papers.arxiv_2608_02933.BoundaryDynamics
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Continuous Boundary ODE, Small-Step Limit, Pontryagin Extremals, and Fiberwise Consistency

Continuous-time boundary dynamics, small-step consistency, Pontryagin Hamiltonian structure, and
nonautonomous fiberwise boundary discretization for `arXiv:2608.02933` (*From Flows to Maps:
Sampling Laws for Attractor Intensity and Bounded-Noise Escape*, `arXiv:2608.02933v1`,
Sections 5.4–5.5):
unit-sphere tangency and norm-one conservation of the continuous boundary ODE, uniform $O(h^2)$
truncation consistency of the sampled boundary map $\beta_{h, r}$, Euclidean and anisotropic
Pontryagin Hamiltonians, normalized costate reduction, the support-function subdifferential
identity $\partial h_C(p) = \{c \in C : \langle p, c \rangle = h_C(p)\}$, and nonautonomous
skew-product boundary consistency.

## Main declarations

* `Papers.«arxiv-2608.02933».continuousBoundaryField`,
  `Papers.«arxiv-2608.02933».inner_continuousBoundaryField_snd_eq_zero`,
  `Papers.«arxiv-2608.02933».norm_snd_eq_one_of_hasDerivWithinAt_continuousBoundaryField`
* `Papers.«arxiv-2608.02933».norm_discreteBoundaryMap_sub_step_le`,
  `Papers.«arxiv-2608.02933».exists_norm_discreteBoundaryMap_forwardFlow_sub_le`,
  `Papers.«arxiv-2608.02933».isBigO_discreteBoundaryMap_forwardFlow_sub`
* `Papers.«arxiv-2608.02933».pontryaginHamiltonian`,
  `Papers.«arxiv-2608.02933».sSup_inner_closedBall_eq_pontryaginHamiltonian`,
  `Papers.«arxiv-2608.02933».eq_pontryaginMaximizer_iff`,
  `Papers.«arxiv-2608.02933».hasDerivAt_normalized_pontryagin_costate`
* `Papers.«arxiv-2608.02933».anisotropicHamiltonian`,
  `Papers.«arxiv-2608.02933».sSup_inner_smul_eq_anisotropicHamiltonian`,
  `Papers.«arxiv-2608.02933».subdifferential_supportFun_eq`,
  `Papers.«arxiv-2608.02933».subdifferential_supportFun_eq_convexHull`,
  `Papers.«arxiv-2608.02933».mem_and_inner_eq_supportFun_of_hasGradientAt`,
  `Papers.«arxiv-2608.02933».existsUnique_maximizer_of_strictConvex_hasGradientAt`
* `Papers.«arxiv-2608.02933».naPontryaginHamiltonian`,
  `Papers.«arxiv-2608.02933».naBoundaryField`,
  `Papers.«arxiv-2608.02933».naTransportedNormal`,
  `Papers.«arxiv-2608.02933».naDiscreteBoundaryMap`,
  `Papers.«arxiv-2608.02933».exists_norm_naDiscreteBoundaryMap_sub_le`

## Source correspondence

* `1arxiv.tex` (`arXiv:2608.02933v1`):
  `\label{eq:boundary-map-consistency}`, `\label{thm:boundary-limit}`,
  `\label{eq:continuous-boundary-x}`, `\label{eq:continuous-boundary-n}`,
  `\label{subsec:nonautonomous-and-unbounded}`.

## Formalization notes

None.
-/

public section
noncomputable section

open Asymptotics Filter Function MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2608_02933

/-! ## 1. Continuous Boundary System, Unit-Sphere Tangency, and Norm-1 Conservation -/

section ContinuousBoundaryODE
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The **continuous-time boundary vector field** on $E \times E$:
$(\dot{x}, \dot{n}) = (f(x) + r n,\; -(I - n n^\top) Df(x)^\top n)$. -/
def continuousBoundaryField (f : E → E) (r : ℝ) (p : E × E) : E × E :=
  (f p.1 + r • p.2,
    -(ContinuousLinearMap.adjoint (fderiv ℝ f p.1) p.2 -
      ⟪p.2, ContinuousLinearMap.adjoint (fderiv ℝ f p.1) p.2⟫_ℝ • p.2))
theorem continuousBoundaryField_def (f : E → E) (r : ℝ) (p : E × E) :
    continuousBoundaryField f r p = (f p.1 + r • p.2,
      -(ContinuousLinearMap.adjoint (fderiv ℝ f p.1) p.2 -
        ⟪p.2, ContinuousLinearMap.adjoint (fderiv ℝ f p.1) p.2⟫_ℝ • p.2)) := by rfl

@[simp, grind =] theorem continuousBoundaryField_fst (f : E → E) (r : ℝ) (p : E × E) :
    (continuousBoundaryField f r p).1 = f p.1 + r • p.2 := by rfl

@[simp, grind =] theorem continuousBoundaryField_snd (f : E → E) (r : ℝ) (p : E × E) :
    (continuousBoundaryField f r p).2 =
      -(ContinuousLinearMap.adjoint (fderiv ℝ f p.1) p.2 -
        ⟪p.2, ContinuousLinearMap.adjoint (fderiv ℝ f p.1) p.2⟫_ℝ • p.2) := by rfl

/-- **Unit-sphere tangency** of the normal component:
$\langle n, -(I - n n^\top) Df(x)^\top n \rangle = 0$ whenever $\|n\| = 1$. -/
theorem inner_continuousBoundaryField_snd_eq_zero (f : E → E) (r : ℝ) {p : E × E}
    (hp : ‖p.2‖ = 1) : ⟪p.2, (continuousBoundaryField f r p).2⟫_ℝ = 0 := by
  have hnn : ⟪p.2, p.2⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
  rw [continuousBoundaryField_snd, inner_neg_right, inner_sub_right, real_inner_smul_right, hnn,
    mul_one, sub_self, neg_zero]

/-- **Unit-sphere tangency** formulated for $p_2 \in \mathbb{S}(0, 1)$. -/
theorem inner_continuousBoundaryField_snd_of_mem_sphere (f : E → E) (r : ℝ) {p : E × E}
    (hp : p.2 ∈ sphere (0 : E) 1) : ⟪p.2, (continuousBoundaryField f r p).2⟫_ℝ = 0 :=
  inner_continuousBoundaryField_snd_eq_zero f r (mem_sphere_zero_iff_norm.mp hp)

/-- **Norm-one invariance along solutions** of the continuous boundary ODE on `[0, T]` for
$C^1$ vector fields `f`: if `‖(γ 0).2‖ = 1`, then `‖(γ t).2‖ = 1` for all `t ∈ Icc 0 T`. -/
theorem norm_snd_eq_one_of_hasDerivWithinAt_continuousBoundaryField {f : E → E}
    (hf : ContDiff ℝ 1 f) {r T : ℝ} (hT : 0 ≤ T) {γ : ℝ → E × E}
    (hderiv : ∀ t ∈ Icc 0 T, HasDerivWithinAt γ (continuousBoundaryField f r (γ t)) (Icc 0 T) t)
    (h0 : ‖(γ 0).2‖ = 1) {t : ℝ} (ht : t ∈ Icc 0 T) : ‖(γ t).2‖ = 1 := by
  rcases hT.eq_or_lt with rfl | hT_pos
  · rwa [show t = 0 from le_antisymm ht.2 ht.1]
  have hγ_cont : ContinuousOn γ (Icc 0 T) := fun s hs ↦ (hderiv s hs).continuousWithinAt
  let α : ℝ → ℝ := fun s ↦ ⟪(γ s).2, ContinuousLinearMap.adjoint (fderiv ℝ f (γ s).1) (γ s).2⟫_ℝ
  have hα_eq : ∀ s, α s = ⟪fderiv ℝ f (γ s).1 (γ s).2, (γ s).2⟫_ℝ := fun s ↦ by
    dsimp only [α]; rw [ContinuousLinearMap.adjoint_inner_right]
  have hα_cont : ContinuousOn α (Icc 0 T) := by
    rw [show α = fun s ↦ ⟪fderiv ℝ f (γ s).1 (γ s).2, (γ s).2⟫_ℝ from funext hα_eq]
    have hdf : ContinuousOn (fun s ↦ fderiv ℝ f (γ s).1 (γ s).2) (Icc 0 T) :=
      ((hf.continuous_fderiv one_ne_zero).comp_continuousOn
        (continuous_fst.comp_continuousOn hγ_cont)).clm_apply
        (continuous_snd.comp_continuousOn hγ_cont)
    exact hdf.inner (continuous_snd.comp_continuousOn hγ_cont)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hα_cont
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hT⟩)
  let φ : ℝ → ℝ := fun s ↦ ⟪(γ s).2, (γ s).2⟫_ℝ - 1
  let κ : ℝ := 4 * M + 1
  let ψ : ℝ → ℝ := fun s ↦ φ s ^ 2 * Real.exp (-(κ * s))
  have hφ_cont : ContinuousOn φ (Icc 0 T) :=
    ((continuous_snd.comp_continuousOn hγ_cont).inner
      (continuous_snd.comp_continuousOn hγ_cont)).sub continuousOn_const
  have hψ_cont : ContinuousOn ψ (Icc 0 T) :=
    (hφ_cont.pow 2).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn
  have hψ_deriv : ∀ s ∈ Ioo 0 T,
      HasDerivAt ψ (φ s ^ 2 * Real.exp (-(κ * s)) * (4 * α s - κ)) s := fun s hs ↦ by
    have hn_d : HasDerivAt (fun τ ↦ (γ τ).2) ((continuousBoundaryField f r (γ s)).2) s :=
      ((hderiv s ⟨hs.1.le, hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2)).snd
    have hφ_d : HasDerivAt φ (2 * α s * φ s) s := by
      refine ((HasDerivAt.inner ℝ hn_d hn_d).sub_const 1).congr_deriv ?_
      rw [continuousBoundaryField_snd, inner_neg_right, inner_sub_right, real_inner_smul_right,
        inner_neg_left, inner_sub_left, real_inner_smul_left]
      dsimp only [α, φ]
      rw [real_inner_comm (ContinuousLinearMap.adjoint (fderiv ℝ f (γ s).1) (γ s).2) (γ s).2]
      ring
    have hexp_d : HasDerivAt (fun τ ↦ Real.exp (-(κ * τ))) (-κ * Real.exp (-(κ * s))) s := by
      simpa [mul_comm] using (((hasDerivAt_id s).const_mul κ).neg).exp
    have hpow_d : HasDerivAt (fun τ ↦ φ τ ^ 2) (2 * φ s * (2 * α s * φ s)) s :=
      (hφ_d.pow 2).congr_deriv (by push_cast; ring)
    exact (hpow_d.mul hexp_d).congr_deriv (by ring)
  have hanti : AntitoneOn ψ (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hψ_cont ?_ ?_
    · rw [interior_Icc]
      exact fun s hs ↦ (hψ_deriv s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [(hψ_deriv s hs).deriv]
      have hα_le : α s ≤ M :=
        (le_abs_self _).trans (Real.norm_eq_abs _ ▸ hM s ⟨hs.1.le, hs.2.le⟩)
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (by dsimp only [κ]; linarith)
  have hψ0 : ψ 0 = 0 := by
    dsimp only [ψ, φ]; rw [real_inner_self_eq_norm_sq, h0, one_pow, sub_self]; ring
  have hψ_le : ψ t ≤ 0 := hψ0 ▸ hanti ⟨le_rfl, hT⟩ ht ht.1
  have hψ_nn : 0 ≤ ψ t := mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hφ_sq : φ t ^ 2 = 0 :=
    (mul_eq_zero.mp (le_antisymm hψ_le hψ_nn)).resolve_right (Real.exp_pos _).ne'
  have hnorm_sq : ‖(γ t).2‖ ^ 2 = 1 := by
    have hφ0 : φ t = 0 := sq_eq_zero_iff.mp hφ_sq
    dsimp only [φ] at hφ0; rw [real_inner_self_eq_norm_sq] at hφ0; linarith
  nlinarith [norm_nonneg (γ t).2]

/-- Unit-sphere invariance formulated via membership in `sphere (0 : E) 1`. -/
theorem snd_mem_sphere_of_hasDerivWithinAt_continuousBoundaryField {f : E → E}
    (hf : ContDiff ℝ 1 f) {r T : ℝ} (hT : 0 ≤ T) {γ : ℝ → E × E}
    (hderiv : ∀ t ∈ Icc 0 T, HasDerivWithinAt γ (continuousBoundaryField f r (γ t)) (Icc 0 T) t)
    (h0 : (γ 0).2 ∈ sphere (0 : E) 1) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (γ t).2 ∈ sphere (0 : E) 1 :=
  mem_sphere_zero_iff_norm.mpr <| norm_snd_eq_one_of_hasDerivWithinAt_continuousBoundaryField hf hT
    hderiv (mem_sphere_zero_iff_norm.mp h0) ht

end ContinuousBoundaryODE

/-! ## 2. Quantitative One-Step Truncation and Small-Step Limit -/

section SmallStepLimit

private lemma norm_inverse_sub_one_add_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {u : E →L[ℝ] E} (hu : ‖u‖ ≤ 1 / 2) :
    ‖(1 - u).inverse - (1 + u)‖ ≤ 2 * ‖u‖ ^ 2 := by
  obtain ⟨U, hU⟩ := isUnit_one_sub_of_norm_lt_one (by linarith : ‖u‖ < 1)
  have hinv : (1 - u).inverse = ↑U⁻¹ := by
    refine ContinuousLinearMap.inverse_eq ?_ ?_
    · rw [← hU]; exact U.mul_inv
    · rw [← hU]; exact U.inv_mul
  have hmul : (↑U⁻¹ : E →L[ℝ] E) * (1 - u) = 1 := by rw [← hU]; exact U.inv_mul
  have h1 : (↑U⁻¹ : E →L[ℝ] E) = 1 + ↑U⁻¹ * u := by
    calc (↑U⁻¹ : E →L[ℝ] E) = ↑U⁻¹ * (1 - u) + ↑U⁻¹ * u := by rw [mul_sub, mul_one, sub_add_cancel]
      _ = 1 + ↑U⁻¹ * u := by rw [hmul]
  have hUinv_le : ‖(↑U⁻¹ : E →L[ℝ] E)‖ ≤ 2 := by
    have hle : ‖(↑U⁻¹ : E →L[ℝ] E)‖ ≤ 1 + ‖(↑U⁻¹ : E →L[ℝ] E)‖ * (1 / 2) := by
      calc ‖(↑U⁻¹ : E →L[ℝ] E)‖ = ‖(1 : E →L[ℝ] E) + ↑U⁻¹ * u‖ := congrArg norm h1
        _ ≤ ‖(1 : E →L[ℝ] E)‖ + ‖(↑U⁻¹ : E →L[ℝ] E) * u‖ := norm_add_le _ _
        _ ≤ 1 + ‖(↑U⁻¹ : E →L[ℝ] E)‖ * ‖u‖ :=
            add_le_add ContinuousLinearMap.norm_id_le (norm_mul_le _ _)
        _ ≤ 1 + ‖(↑U⁻¹ : E →L[ℝ] E)‖ * (1 / 2) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hu (norm_nonneg _))
    linarith
  have hsub1 : (↑U⁻¹ : E →L[ℝ] E) - 1 = ↑U⁻¹ * u := sub_eq_iff_eq_add'.mpr h1
  have h2 : (↑U⁻¹ : E →L[ℝ] E) - (1 + u) = ↑U⁻¹ * (u * u) := by
    calc (↑U⁻¹ : E →L[ℝ] E) - (1 + u) = (↑U⁻¹ - 1) - u := by abel
      _ = (↑U⁻¹ * u) - 1 * u := by rw [hsub1, one_mul]
      _ = (↑U⁻¹ - 1) * u := (sub_mul _ _ _).symm
      _ = (↑U⁻¹ * u) * u := by rw [hsub1]
      _ = ↑U⁻¹ * (u * u) := mul_assoc _ _ _
  rw [hinv, h2]
  calc ‖(↑U⁻¹ : E →L[ℝ] E) * (u * u)‖ ≤ ‖(↑U⁻¹ : E →L[ℝ] E)‖ * ‖u * u‖ := norm_mul_le _ _
    _ ≤ 2 * (‖u‖ * ‖u‖) := mul_le_mul hUinv_le (norm_mul_le _ _) (norm_nonneg _) zero_le_two
    _ = 2 * ‖u‖ ^ 2 := by ring

/-- **Quantitative one-step local truncation bound** for `discreteBoundaryMap`: whenever a time-`h`
map `F` satisfies `‖F x - (x + h • v₀)‖ ≤ C₁ * h ^ 2` and
`‖fderiv ℝ F x - (.id ℝ E + h • A₀)‖ ≤ C₂ * h ^ 2` with `‖A₀‖ ≤ M` at a unit normal `‖n‖ = 1`,
`discreteBoundaryMap F h r (x, n)` approximates the explicit Euler step of the boundary field to
order $O(h^2)$. -/
theorem norm_discreteBoundaryMap_sub_step_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {F : E → E} {x n v₀ : E} {A₀ : E →L[ℝ] E}
    {h r C₁ C₂ M : ℝ} (hn : ‖n‖ = 1) (hh : 0 < h) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hM : 0 ≤ M)
    (hF : ‖F x - (x + h • v₀)‖ ≤ C₁ * h ^ 2)
    (hDF : ‖fderiv ℝ F x - (.id ℝ E + h • A₀)‖ ≤ C₂ * h ^ 2) (hA₀ : ‖A₀‖ ≤ M)
    (hh_small : h ≤ 1 ∧ (M + 1) * h ≤ 1 / 8 ∧ (2 * (M + 1) ^ 2 + C₂ + M) * h ≤ 1 / 4) :
    let B := ContinuousLinearMap.adjoint A₀
    let step : E × E := (v₀ + r • n, -(B n - ⟪n, B n⟫_ℝ • n))
    ‖discreteBoundaryMap F h r (x, n) - ((x, n) + h • step)‖ ≤
      (C₁ + (|r| + 1) * (10 * (2 * (M + 1) ^ 2 + C₂) + 4 * (M + 2 * (M + 1) ^ 2 + C₂) ^ 2 +
        8 * M ^ 2 + 2 * M)) * h ^ 2 := by
  intro B step
  have _ := hC₁
  rcases hh_small with ⟨hh1, hhM, hhC⟩
  have hC₂h : C₂ * h ≤ 1 := by nlinarith [sq_nonneg (M + 1)]
  let D := fderiv ℝ F x
  let E_D := D - (1 + h • A₀)
  have hED : ‖E_D‖ ≤ C₂ * h ^ 2 := hDF
  let u : E →L[ℝ] E := 1 - D
  have hu_eq : u = -(h • A₀ + E_D) := by dsimp only [u, E_D]; abel
  have hu_le : ‖u‖ ≤ (M + 1) * h := by
    rw [hu_eq, norm_neg]
    calc ‖h • A₀ + E_D‖ ≤ ‖h • A₀‖ + ‖E_D‖ := norm_add_le _ _
      _ ≤ h * M + C₂ * h ^ 2 :=
          add_le_add (by rw [norm_smul, Real.norm_of_nonneg hh.le]; gcongr) hED
      _ = (M + C₂ * h) * h := by ring
      _ ≤ (M + 1) * h := mul_le_mul_of_nonneg_right (by linarith) hh.le
  let C₃ : ℝ := 2 * (M + 1) ^ 2 + C₂
  have hC₃_nn : 0 ≤ C₃ := by positivity
  have hDinv : ‖D.inverse - (1 - h • A₀)‖ ≤ C₃ * h ^ 2 := by
    have hsub : D.inverse - (1 - h • A₀) = ((1 - u).inverse - (1 + u)) - E_D := by
      have h1u : 1 - u = D := sub_sub_cancel 1 D
      have h1pu : 1 + u = (1 - h • A₀) - E_D := by dsimp only [u, E_D]; abel
      rw [h1u, h1pu]; abel
    rw [hsub]
    calc ‖((1 - u).inverse - (1 + u)) - E_D‖
        ≤ ‖(1 - u).inverse - (1 + u)‖ + ‖E_D‖ := norm_sub_le _ _
      _ ≤ 2 * ‖u‖ ^ 2 + C₂ * h ^ 2 := add_le_add
          (norm_inverse_sub_one_add_le (by linarith : ‖u‖ ≤ 1 / 2)) hED
      _ ≤ 2 * ((M + 1) * h) ^ 2 + C₂ * h ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) hu_le 2) zero_le_two) le_rfl
      _ = C₃ * h ^ 2 := by dsimp only [C₃]; ring
  let A_inv := ContinuousLinearMap.adjoint D.inverse
  have hB_norm : ‖B‖ ≤ M := (ContinuousLinearMap.adjoint.norm_map A₀).trans_le hA₀
  have hAinv : ‖A_inv - (1 - h • B)‖ ≤ C₃ * h ^ 2 := by
    have hmap : A_inv - (1 - h • B) = ContinuousLinearMap.adjoint (D.inverse - (1 - h • A₀)) := by
      have hid : ContinuousLinearMap.adjoint (1 : E →L[ℝ] E) = 1 :=
        ContinuousLinearMap.adjoint_id
      simp only [A_inv, B, map_sub, map_smul, hid]
    rw [hmap, ContinuousLinearMap.adjoint.norm_map]; exact hDinv
  let w : E := A_inv n
  let e₁ : E := (A_inv - (1 - h • B)) n
  have he₁ : ‖e₁‖ ≤ C₃ * h ^ 2 := by
    calc ‖e₁‖ ≤ ‖A_inv - (1 - h • B)‖ * ‖n‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖A_inv - (1 - h • B)‖ := by rw [hn, mul_one]
      _ ≤ C₃ * h ^ 2 := hAinv
  have hw_eq : w = n - h • B n + e₁ := by
    dsimp only [w, e₁]; simp only [sub_apply, one_apply_eq_self, smul_apply]; abel
  have hBn : ‖B n‖ ≤ M := by
    calc ‖B n‖ ≤ ‖B‖ * ‖n‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ M * 1 := by rw [hn]; gcongr
      _ = M := mul_one M
  let d : E := -(h • B n) + e₁
  have hd_le : ‖d‖ ≤ (M + C₃) * h := by
    calc ‖d‖ ≤ ‖-(h • B n)‖ + ‖e₁‖ := norm_add_le _ _
      _ ≤ h * M + C₃ * h ^ 2 := add_le_add
          (by rw [norm_neg, norm_smul, Real.norm_of_nonneg hh.le]; gcongr) he₁
      _ = (M + C₃ * h) * h := by ring
      _ ≤ (M + C₃) * h := mul_le_mul_of_nonneg_right
          (add_le_add le_rfl (mul_le_of_le_one_right hC₃_nn hh1)) hh.le
  have hd_quarter : ‖d‖ ≤ 1 / 4 := by
    calc ‖d‖ ≤ (M + C₃) * h := hd_le
      _ = (C₃ + M) * h := by ring
      _ ≤ 1 / 4 := hhC
  have hw_norm_ge : 1 / 2 ≤ ‖w‖ := by
    have h1 : ‖n‖ - ‖d‖ ≤ ‖n + d‖ := by
      have h0 := norm_sub_norm_le n (-d)
      rwa [norm_neg, sub_neg_eq_add] at h0
    have hw_nd : w = n + d := by dsimp only [d]; rw [hw_eq]; abel
    rw [hw_nd]; rw [hn] at h1; linarith
  let α : ℝ := ⟪n, B n⟫_ℝ
  have hα_abs : |α| ≤ M := (abs_real_inner_le_norm n (B n)).trans (by rw [hn, one_mul]; exact hBn)
  have h1hα_ge : 3 / 4 ≤ 1 - h * α := by
    have : h * α ≤ h * M := by
      calc h * α ≤ h * |α| := mul_le_mul_of_nonneg_left (le_abs_self α) hh.le
        _ ≤ h * M := mul_le_mul_of_nonneg_left hα_abs hh.le
    have hhM' : h * M ≤ 1 / 8 := by nlinarith
    linarith
  let C₄ : ℝ := 2 * C₃ + (M + C₃) ^ 2 + M ^ 2
  let e₂ : ℝ := ‖w‖ - (1 - h * α)
  have he₂ : |e₂| ≤ C₄ * h ^ 2 := by
    have hw_nd : w = n + d := by dsimp only [d]; rw [hw_eq]; abel
    have hsq : ‖w‖ ^ 2 - (1 - h * α) ^ 2 = 2 * ⟪n, e₁⟫_ℝ + ‖d‖ ^ 2 - h ^ 2 * α ^ 2 := by
      have hexp : ‖w‖ ^ 2 = ‖n‖ ^ 2 + 2 * ⟪n, d⟫_ℝ + ‖d‖ ^ 2 := by
        rw [hw_nd, norm_add_sq_real]
      have hnd : ⟪n, d⟫_ℝ = -h * α + ⟪n, e₁⟫_ℝ := by
        dsimp only [d, α]; rw [inner_add_right, inner_neg_right, real_inner_smul_right]; ring
      rw [hexp, hn, hnd]; ring
    have hprod : e₂ * (‖w‖ + (1 - h * α)) = ‖w‖ ^ 2 - (1 - h * α) ^ 2 := by dsimp only [e₂]; ring
    have hsum_ge : 1 ≤ ‖w‖ + (1 - h * α) := by linarith
    have habs_le : |e₂| ≤ |‖w‖ ^ 2 - (1 - h * α) ^ 2| := by
      calc |e₂| ≤ |e₂| * |‖w‖ + (1 - h * α)| :=
            le_mul_of_one_le_right (abs_nonneg _) (by rwa [abs_of_nonneg (by linarith)])
        _ = |e₂ * (‖w‖ + (1 - h * α))| := (abs_mul _ _).symm
        _ = |‖w‖ ^ 2 - (1 - h * α) ^ 2| := by rw [hprod]
    rw [hsq] at habs_le
    have hine₁ : |⟪n, e₁⟫_ℝ| ≤ C₃ * h ^ 2 :=
      (abs_real_inner_le_norm n e₁).trans (by rw [hn, one_mul]; exact he₁)
    have hd_sq : ‖d‖ ^ 2 ≤ (M + C₃) ^ 2 * h ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hd_le 2).trans_eq (by ring)
    have hα_sq : h ^ 2 * α ^ 2 ≤ M ^ 2 * h ^ 2 := by
      have : α ^ 2 ≤ M ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hM])
      nlinarith
    have htri : |2 * ⟪n, e₁⟫_ℝ + ‖d‖ ^ 2 - h ^ 2 * α ^ 2| ≤
        2 * |⟪n, e₁⟫_ℝ| + ‖d‖ ^ 2 + h ^ 2 * α ^ 2 := by
      calc |2 * ⟪n, e₁⟫_ℝ + ‖d‖ ^ 2 - h ^ 2 * α ^ 2|
          ≤ |2 * ⟪n, e₁⟫_ℝ + ‖d‖ ^ 2| + |h ^ 2 * α ^ 2| := abs_sub _ _
        _ ≤ |2 * ⟪n, e₁⟫_ℝ| + |‖d‖ ^ 2| + |h ^ 2 * α ^ 2| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ = 2 * |⟪n, e₁⟫_ℝ| + ‖d‖ ^ 2 + h ^ 2 * α ^ 2 := by
            rw [abs_mul, abs_of_nonneg zero_le_two, abs_of_nonneg (sq_nonneg ‖d‖),
              abs_of_nonneg (mul_nonneg (sq_nonneg h) (sq_nonneg α))]
    exact habs_le.trans (htri.trans (by dsimp only [C₄]; linarith))
  let b_perp : E := B n - α • n
  have hb_perp : ‖b_perp‖ ≤ 2 * M := by
    calc ‖b_perp‖ ≤ ‖B n‖ + ‖α • n‖ := norm_sub_le _ _
      _ = ‖B n‖ + |α| * ‖n‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ M + M * 1 := add_le_add hBn (by rw [hn]; gcongr)
      _ = 2 * M := by ring
  let n_lin : E := n - h • b_perp
  have hn_lin : ‖n_lin‖ ≤ 2 := by
    calc ‖n_lin‖ ≤ ‖n‖ + ‖h • b_perp‖ := norm_sub_le _ _
      _ ≤ 1 + h * (2 * M) := by
          rw [hn, norm_smul, Real.norm_of_nonneg hh.le]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hb_perp hh.le)
      _ ≤ 2 := by nlinarith
  let η : E := transportedNormal F x n
  have hη_def : η = ‖w‖⁻¹ • w := by dsimp only [η, w, A_inv, D]; rw [transportedNormal_def]
  have hw_pos : 0 < ‖w‖ := by linarith
  have hη_diff_eq : η - n_lin = ‖w‖⁻¹ • (e₁ - (h ^ 2 * α) • b_perp - e₂ • n_lin) := by
    rw [hη_def, ← inv_smul_smul₀ hw_pos.ne' n_lin, ← smul_sub]
    congr 1
    have hw_e₂ : ‖w‖ = (1 - h * α) + e₂ := by dsimp only [e₂]; ring
    rw [inv_smul_smul₀ hw_pos.ne' n_lin, hw_e₂, hw_eq]
    dsimp only [n_lin, b_perp]
    module
  let C_η : ℝ := 2 * (C₃ + 2 * M ^ 2 + 2 * C₄)
  have hη_lin : ‖η - n_lin‖ ≤ C_η * h ^ 2 := by
    have hinv_le : ‖w‖⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hw_pos zero_lt_two]; exact one_div (2 : ℝ) ▸ hw_norm_ge
    rw [hη_diff_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le)]
    have hinner_norm : ‖e₁ - (h ^ 2 * α) • b_perp - e₂ • n_lin‖ ≤
        (C₃ + 2 * M ^ 2 + 2 * C₄) * h ^ 2 := by
      have hterm2 : ‖(h ^ 2 * α) • b_perp‖ ≤ 2 * M ^ 2 * h ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg h)]
        calc h ^ 2 * |α| * ‖b_perp‖ ≤ h ^ 2 * M * (2 * M) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hα_abs (sq_nonneg h)) hb_perp (norm_nonneg _)
                (by positivity)
          _ = 2 * M ^ 2 * h ^ 2 := by ring
      have hterm3 : ‖e₂ • n_lin‖ ≤ 2 * C₄ * h ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |e₂| * ‖n_lin‖ ≤ (C₄ * h ^ 2) * 2 :=
              mul_le_mul he₂ hn_lin (norm_nonneg _) (le_trans (abs_nonneg _) he₂)
          _ = 2 * C₄ * h ^ 2 := by ring
      calc ‖e₁ - (h ^ 2 * α) • b_perp - e₂ • n_lin‖
          ≤ ‖e₁ - (h ^ 2 * α) • b_perp‖ + ‖e₂ • n_lin‖ := norm_sub_le _ _
        _ ≤ ‖e₁‖ + ‖(h ^ 2 * α) • b_perp‖ + ‖e₂ • n_lin‖ :=
            add_le_add (norm_sub_le _ _) le_rfl
        _ ≤ C₃ * h ^ 2 + 2 * M ^ 2 * h ^ 2 + 2 * C₄ * h ^ 2 :=
            add_le_add (add_le_add he₁ hterm2) hterm3
        _ = (C₃ + 2 * M ^ 2 + 2 * C₄) * h ^ 2 := by ring
    calc ‖w‖⁻¹ * ‖e₁ - (h ^ 2 * α) • b_perp - e₂ • n_lin‖
        ≤ 2 * ((C₃ + 2 * M ^ 2 + 2 * C₄) * h ^ 2) :=
          mul_le_mul hinv_le hinner_norm (norm_nonneg _) zero_le_two
      _ = C_η * h ^ 2 := by dsimp only [C_η]; ring
  have hη_sub_n : ‖η - n‖ ≤ (C_η + 2 * M) * h := by
    have heq : η - n = (η - n_lin) - h • b_perp := by dsimp only [n_lin]; abel
    rw [heq]
    calc ‖(η - n_lin) - h • b_perp‖ ≤ ‖η - n_lin‖ + ‖h • b_perp‖ := norm_sub_le _ _
      _ ≤ C_η * h ^ 2 + h * (2 * M) := add_le_add hη_lin <| by
          rw [norm_smul, Real.norm_of_nonneg hh.le]
          exact mul_le_mul_of_nonneg_left hb_perp hh.le
      _ = (C_η * h + 2 * M) * h := by ring
      _ ≤ (C_η + 2 * M) * h := by
          have hCη_nn : 0 ≤ C_η := by dsimp only [C_η, C₄]; positivity
          exact mul_le_mul_of_nonneg_right
            (add_le_add (mul_le_of_le_one_right hCη_nn hh1) le_rfl) hh.le
  have hfst : ‖(discreteBoundaryMap F h r (x, n)).1 - (x + h • step.1)‖ ≤
      (C₁ + |r| * (C_η + 2 * M)) * h ^ 2 := by
    have heq : (discreteBoundaryMap F h r (x, n)).1 - (x + h • step.1) =
        (F x - (x + h • v₀)) + (h * r) • (η - n) := by
      rw [discreteBoundaryMap_fst]; dsimp only [step, η]; module
    rw [heq]
    calc ‖(F x - (x + h • v₀)) + (h * r) • (η - n)‖
        ≤ ‖F x - (x + h • v₀)‖ + ‖(h * r) • (η - n)‖ := norm_add_le _ _
      _ ≤ C₁ * h ^ 2 + (h * |r|) * ((C_η + 2 * M) * h) := by
          refine add_le_add hF ?_
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hh.le]
          exact mul_le_mul_of_nonneg_left hη_sub_n (mul_nonneg hh.le (abs_nonneg r))
      _ = (C₁ + |r| * (C_η + 2 * M)) * h ^ 2 := by ring
  have hsnd : ‖(discreteBoundaryMap F h r (x, n)).2 - (n + h • step.2)‖ ≤ C_η * h ^ 2 := by
    have heq : (discreteBoundaryMap F h r (x, n)).2 - (n + h • step.2) = η - n_lin := by
      rw [discreteBoundaryMap_snd]; dsimp only [step, η, n_lin, b_perp, α]; module
    rw [heq]; exact hη_lin
  have hprod_norm : ‖discreteBoundaryMap F h r (x, n) - ((x, n) + h • step)‖ ≤
      ‖(discreteBoundaryMap F h r (x, n)).1 - (x + h • step.1)‖ +
        ‖(discreteBoundaryMap F h r (x, n)).2 - (n + h • step.2)‖ := by
    rw [Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have hC_eq : C₁ + |r| * (C_η + 2 * M) + C_η ≤
      C₁ + (|r| + 1) * (10 * (2 * (M + 1) ^ 2 + C₂) + 4 * (M + 2 * (M + 1) ^ 2 + C₂) ^ 2 +
        8 * M ^ 2 + 2 * M) := by
    have hCη_eq : C_η + 2 * M = 10 * (2 * (M + 1) ^ 2 + C₂) +
        4 * (M + 2 * (M + 1) ^ 2 + C₂) ^ 2 + 8 * M ^ 2 + 2 * M := by
      dsimp only [C_η, C₄, C₃]; ring
    rw [← hCη_eq]; linarith
  calc ‖discreteBoundaryMap F h r (x, n) - ((x, n) + h • step)‖
      ≤ (C₁ + |r| * (C_η + 2 * M)) * h ^ 2 + C_η * h ^ 2 :=
        hprod_norm.trans (add_le_add hfst hsnd)
    _ = (C₁ + |r| * (C_η + 2 * M) + C_η) * h ^ 2 := by ring
    _ ≤ (C₁ + (|r| + 1) * (10 * (2 * (M + 1) ^ 2 + C₂) + 4 * (M + 2 * (M + 1) ^ 2 + C₂) ^ 2 +
          8 * M ^ 2 + 2 * M)) * h ^ 2 :=
        mul_le_mul_of_nonneg_right hC_eq (sq_nonneg h)

private lemma norm_sub_le_mul_of_hasDerivAt_Ioo {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {g : ℝ → G} {s K : ℝ} (hs : 0 < s) (hcont : ContinuousOn g (Icc 0 s))
    (hderiv : ∀ τ ∈ Ioo 0 s, ∃ g' : G, HasDerivAt g g' τ ∧ ‖g'‖ ≤ K) :
    ‖g s - g 0‖ ≤ K * s := by
  have hlim : ∀ ε ∈ Ioo 0 s, ‖g s - g ε‖ ≤ K * (s - ε) := fun ε hε ↦ by
    let g' : ℝ → G := fun τ ↦ if hτ : τ ∈ Ioo 0 s then (hderiv τ hτ).choose else 0
    exact norm_image_sub_le_of_norm_deriv_right_le_segment (f' := g')
      (hcont.mono (Icc_subset_Icc_left hε.1.le))
      (fun τ hτ ↦ by
        have hτ_ioo : τ ∈ Ioo 0 s := ⟨hε.1.trans_le hτ.1, hτ.2⟩
        simp only [g', hτ_ioo, ↓reduceDIte]
        exact (hderiv τ hτ_ioo).choose_spec.1.hasDerivWithinAt)
      (fun τ hτ ↦ by
        have hτ_ioo : τ ∈ Ioo 0 s := ⟨hε.1.trans_le hτ.1, hτ.2⟩
        simp only [g', hτ_ioo, ↓reduceDIte]
        exact (hderiv τ hτ_ioo).choose_spec.2) s ⟨hε.2.le, le_rfl⟩
  have hne : (𝓝[Ioo 0 s] 0).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hs.ne]; exact ⟨le_rfl, hs.le⟩
  have ht1 : Tendsto (fun ε ↦ ‖g s - g ε‖) (𝓝[Ioo 0 s] 0) (𝓝 ‖g s - g 0‖) :=
    ((continuousWithinAt_const.sub
      ((hcont 0 ⟨le_rfl, hs.le⟩).mono Ioo_subset_Icc_self)).norm).tendsto
  have ht2 : Tendsto (fun ε : ℝ ↦ K * (s - ε)) (𝓝[Ioo 0 s] 0) (𝓝 (K * (s - 0))) :=
    ((tendsto_const_nhds.sub tendsto_id).const_mul K).mono_left nhdsWithin_le_nhds
  rw [sub_zero] at ht2
  exact le_of_tendsto_of_tendsto ht1 ht2
    (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall hlim))

private lemma norm_le_mul_sq_of_hasDerivAt_Ioo {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {g : ℝ → G} {h K : ℝ} (hh : 0 < h) (hK : 0 ≤ K) (hg0 : g 0 = 0)
    (hcont : ContinuousOn g (Icc 0 h))
    (hderiv : ∀ s ∈ Ioo 0 h, ∃ g' : G, HasDerivAt g g' s ∧ ‖g'‖ ≤ K * s) :
    ‖g h‖ ≤ K * h ^ 2 := by
  have hlim : ∀ ε ∈ Ioo 0 h, ‖g h‖ ≤ ‖g ε‖ + K * (h ^ 2 - ε ^ 2) := fun ε hε ↦ by
    let g' : ℝ → G := fun s ↦ if hs : s ∈ Ioo 0 h then (hderiv s hs).choose else 0
    have hg'_d : ∀ s ∈ Ico ε h, HasDerivWithinAt g (g' s) (Ici s) s := fun s hs ↦ by
      have hs_ioo : s ∈ Ioo 0 h := ⟨hε.1.trans_le hs.1, hs.2⟩
      simp only [g', hs_ioo, ↓reduceDIte]
      exact (hderiv s hs_ioo).choose_spec.1.hasDerivWithinAt
    let B : ℝ → ℝ := fun s ↦ ‖g ε‖ + K * (s ^ 2 - ε ^ 2)
    have hB_d : ∀ s, HasDerivAt B (2 * K * s) s := fun s ↦ by
      simpa [B, mul_assoc, mul_left_comm, mul_comm] using
        (((hasDerivAt_pow 2 s).sub_const (ε ^ 2)).const_mul K).const_add ‖g ε‖
    have hbd : ∀ s ∈ Ico ε h, ‖g' s‖ ≤ 2 * K * s := fun s hs ↦ by
      have hs_ioo : s ∈ Ioo 0 h := ⟨hε.1.trans_le hs.1, hs.2⟩
      simp only [g', hs_ioo, ↓reduceDIte]
      exact (hderiv s hs_ioo).choose_spec.2.trans (by nlinarith [hs_ioo.1])
    exact image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (hcont.mono (Icc_subset_Icc_left hε.1.le)) hg'_d (by simp [B]) hB_d hbd
      ⟨hε.2.le, le_rfl⟩
  have hne : (𝓝[Ioo 0 h] 0).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hh.ne]
    exact ⟨le_rfl, hh.le⟩
  have htend_g : Tendsto (fun ε ↦ ‖g ε‖) (𝓝[Ioo 0 h] 0) (𝓝 0) := by
    have hc0 : ContinuousWithinAt g (Ioo 0 h) 0 :=
      (hcont 0 ⟨le_rfl, hh.le⟩).mono Ioo_subset_Icc_self
    simpa [hg0] using hc0.norm.tendsto
  have ht_sq : Tendsto (fun ε : ℝ ↦ K * (h ^ 2 - ε ^ 2)) (𝓝[Ioo 0 h] 0)
      (𝓝 (K * (h ^ 2 - 0 ^ 2))) :=
    ((tendsto_const_nhds.sub (tendsto_id.pow 2)).const_mul K).mono_left nhdsWithin_le_nhds
  have htend_rhs :
      Tendsto (fun ε ↦ ‖g ε‖ + K * (h ^ 2 - ε ^ 2)) (𝓝[Ioo 0 h] 0) (𝓝 (K * h ^ 2)) := by
    simpa using htend_g.add ht_sq
  exact ge_of_tendsto htend_rhs (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall hlim))

private lemma hasDerivAt_fderiv_flow_of_contDiffAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ψ : ℝ × E → E} {g : ℝ → E → E} {W : Set (ℝ × E)} (hW : IsOpen W)
    (hΨ_c2 : ∀ p ∈ W, ContDiffAt ℝ 2 Ψ p)
    (hΨ_ode : ∀ p ∈ W, HasDerivAt (fun t ↦ Ψ (t, p.2)) (g p.1 (Ψ p)) p.1)
    {t : ℝ} {x : E} (htx : (t, x) ∈ W) (hg_diff : DifferentiableAt ℝ (g t) (Ψ (t, x))) :
    HasDerivAt (fun s ↦ fderiv ℝ (fun y ↦ Ψ (s, y)) x)
      ((fderiv ℝ (g t) (Ψ (t, x))).comp (fderiv ℝ (fun y ↦ Ψ (t, y)) x)) t := by
  let inr : E →L[ℝ] ℝ × E := ContinuousLinearMap.inr ℝ ℝ E
  let inl1 : ℝ × E := (1, 0)
  have hJ_eq : ∀ᶠ s in 𝓝 t, fderiv ℝ (fun y ↦ Ψ (s, y)) x = (fderiv ℝ Ψ (s, x)).comp inr := by
    have hmem : (fun s ↦ (s, x)) ⁻¹' W ∈ 𝓝 t :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hW.mem_nhds htx)
    filter_upwards [hmem] with s hs
    have hdΨ : DifferentiableAt ℝ Ψ (s, x) := (hΨ_c2 (s, x) hs).differentiableAt (by norm_num)
    exact (hdΨ.hasFDerivAt.comp x (hasFDerivAt_prodMk_right s x)).fderiv
  have hd_fderivΨ : DifferentiableAt ℝ (fderiv ℝ Ψ) (t, x) :=
    ((hΨ_c2 (t, x) htx).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let D₂ : ℝ × E →L[ℝ] (ℝ × E →L[ℝ] E) := fderiv ℝ (fderiv ℝ Ψ) (t, x)
  have hcomp_d : HasDerivAt (fun s ↦ (fderiv ℝ Ψ (s, x)).comp inr) ((D₂ inl1).comp inr) t := by
    have hcurve : HasDerivAt (fun s ↦ fderiv ℝ Ψ (s, x)) (D₂ inl1) t :=
      hd_fderivΨ.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
    let post : (ℝ × E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
      (ContinuousLinearMap.compL ℝ E (ℝ × E) E).flip inr
    exact post.hasFDerivAt.comp_hasDerivAt t hcurve
  have hJ_d : HasDerivAt (fun s ↦ fderiv ℝ (fun y ↦ Ψ (s, y)) x) ((D₂ inl1).comp inr) t :=
    hcomp_d.congr_of_eventuallyEq hJ_eq
  refine hJ_d.congr_deriv ?_
  ext v
  have hsymm : D₂ inl1 (0, v) = D₂ (0, v) inl1 :=
    ((hΨ_c2 (t, x) htx).isSymmSndFDerivAt (by simp)).eq inl1 (0, v)
  change D₂ inl1 (0, v) = fderiv ℝ (g t) (Ψ (t, x)) (fderiv ℝ (fun y ↦ Ψ (t, y)) x v)
  rw [hsymm]
  have hdir1 : HasFDerivAt (fun y ↦ (fderiv ℝ Ψ (t, y)) inl1)
      ((ContinuousLinearMap.apply ℝ E inl1).comp (D₂.comp inr)) x := by
    have h1 : HasFDerivAt (fun y ↦ fderiv ℝ Ψ (t, y)) (D₂.comp inr) x :=
      hd_fderivΨ.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
    exact (ContinuousLinearMap.apply ℝ E inl1).hasFDerivAt.comp x h1
  have h_ode_eq : (fun y ↦ (fderiv ℝ Ψ (t, y)) inl1) =ᶠ[𝓝 x] fun y ↦ g t (Ψ (t, y)) := by
    have hmem : (fun y ↦ (t, y)) ⁻¹' W ∈ 𝓝 x :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hW.mem_nhds htx)
    filter_upwards [hmem] with y hy
    have hdΨ : DifferentiableAt ℝ Ψ (t, y) := (hΨ_c2 (t, y) hy).differentiableAt (by norm_num)
    have hd_t : HasDerivAt (fun s ↦ Ψ (s, y)) ((fderiv ℝ Ψ (t, y)) inl1) t :=
      hdΨ.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))
    exact hd_t.unique (hΨ_ode (t, y) hy)
  have hdΨ_x : DifferentiableAt ℝ (fun y ↦ Ψ (t, y)) x :=
    ((hΨ_c2 (t, x) htx).differentiableAt (by norm_num)).comp x
      (differentiableAt_const t |>.prodMk differentiableAt_id)
  have hdir2 : HasFDerivAt (fun y ↦ g t (Ψ (t, y)))
      ((fderiv ℝ (g t) (Ψ (t, x))).comp (fderiv ℝ (fun y ↦ Ψ (t, y)) x)) x :=
    hg_diff.hasFDerivAt.comp x hdΨ_x.hasFDerivAt
  have heq_clm := (hdir1.congr_of_eventuallyEq h_ode_eq.symm).unique hdir2
  exact DFunLike.congr_fun heq_clm v

/-- **Small-step limit of the boundary map** on a finite-dimensional real inner product space:
for any forward-complete $C^2$ vector field `f` and any compact subset
$K \subseteq E \times \mathbb{S}(0, 1)$, the local truncation error between
$\beta_{h, r}$ (for `forwardFlow f h`) and the explicit Euler step of `continuousBoundaryField f r`
is uniformly $O(h^2)$ for `h ∈ (0, δ)`. -/
theorem exists_norm_discreteBoundaryMap_forwardFlow_sub_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → E} (hf_c2 : ContDiff ℝ 2 f)
    (hf_comp : IsForwardComplete f) (r : ℝ) {K : Set (E × E)} (hK : IsCompact K)
    (hK_sphere : ∀ p ∈ K, p.2 ∈ sphere (0 : E) 1) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ h ∈ Ioo 0 δ, ∀ p ∈ K,
      ‖discreteBoundaryMap (forwardFlow f h) h r p -
        (p + h • continuousBoundaryField f r p)‖ ≤ C * h ^ 2 := by
  have hlip_loc : LocallyLipschitz f := (hf_c2.of_le (by norm_num)).locallyLipschitz
  let K₁ : Set E := Prod.fst '' K
  have hK₁ : IsCompact K₁ := hK.image continuous_fst
  let K_th : Set E := cthickening 1 K₁
  have hK_th : IsCompact K_th := hK₁.cthickening
  let Q : Set E := (fun q : ℝ × E ↦ forwardFlow f q.1 q.2) '' (Icc (0 : ℝ) 1 ×ˢ K_th)
  have hQ_comp : IsCompact Q := (isCompact_Icc.prod hK_th).image_of_continuousOn
    ((continuousOn_forwardFlow hlip_loc hf_comp).mono
      (prod_mono Icc_subset_Ici_self (subset_univ _)))
  obtain ⟨R₀, hQ_sub⟩ := hQ_comp.isBounded.subset_closedBall (0 : E)
  let R : ℝ := max R₀ 1 + 1
  have hR_pos : 0 < R := by positivity
  let b : ContDiffBump (0 : E) := ⟨R, R + 1, hR_pos, lt_add_one R⟩
  let f_tilde : E → E := fun y ↦ b y • f y
  have hf_tilde_c2 : ContDiff ℝ 2 f_tilde := (b.contDiff (n := 2)).smul hf_c2
  have hdf_tilde_c1 : ContDiff ℝ 1 (fderiv ℝ f_tilde) := hf_tilde_c2.fderiv_right (by norm_num)
  obtain ⟨K_lip, hK_lip⟩ := (isCompact_closedBall (0 : E) (R + 1)).exists_bound_of_continuousOn
    hdf_tilde_c1.continuous.continuousOn
  let L : ℝ≥0 := ⟨max K_lip 0, le_max_right _ _⟩
  have hf_tilde_lip : LipschitzWith L f_tilde := by
    refine lipschitzWith_of_nnNorm_fderiv_le (hf_tilde_c2.differentiable (by norm_num)) fun y ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    by_cases hy : y ∈ closedBall (0 : E) (R + 1)
    · exact (hK_lip y hy).trans (le_max_left _ _)
    · have hzero : f_tilde =ᶠ[𝓝 y] 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hy] with z hz
        have hdist : R + 1 ≤ dist z 0 := le_of_not_ge (by simpa [mem_closedBall] using hz)
        dsimp only [f_tilde]
        rw [b.zero_of_le_dist hdist, zero_smul, Pi.zero_apply]
      rw [hzero.fderiv_eq, fderiv_zero, Pi.zero_apply, norm_zero]
      exact le_max_right _ _
  have hQ_in_ball : Q ⊆ closedBall (0 : E) R :=
    hQ_sub.trans (closedBall_subset_closedBall (by dsimp only [R]; linarith [le_max_left R₀ 1]))
  have hb_eq_on_Q : ∀ z ∈ Q, f_tilde z = f z := fun z hz ↦ by
    dsimp only [f_tilde]; rw [b.one_of_mem_closedBall (hQ_in_ball hz), one_smul]
  let U₀ : Set E := thickening 1 K₁
  have hU₀_open : IsOpen U₀ := isOpen_thickening
  have hK₁_U₀ : K₁ ⊆ U₀ := self_subset_thickening zero_lt_one K₁
  have hU₀_th : U₀ ⊆ K_th := thickening_subset_cthickening 1 K₁
  let Φ : ℝ → E → E := TauCeti.flowOfLipschitz f_tilde hf_tilde_lip
  have hflow_eq : ∀ h ∈ Icc (0 : ℝ) 1, ∀ y ∈ U₀, forwardFlow f h y = Φ h y := fun h hh y hy ↦ by
    have hsol : ODE.IsLocalForwardODESol f univ y h (fun s ↦ Φ s y) := by
      refine ⟨hh.1, Flow.map_zero_apply _ y, fun _ _ ↦ trivial, fun s hs ↦ ?_⟩
      have hmemQ : forwardFlow f s y ∈ Q := ⟨(s, y), ⟨⟨hs.1, hs.2.trans hh.2⟩, hU₀_th hy⟩, rfl⟩
      have hsol_g := (isGlobalForwardODESol_forwardFlow hf_comp y).restrict_Icc hh.1
      have hsol_tilde : ODE.IsLocalForwardODESol f_tilde univ y h (fun s ↦ forwardFlow f s y) :=
        ⟨hh.1, forwardFlow_zero f y, fun _ _ ↦ trivial, fun τ hτ ↦
          (hb_eq_on_Q _ ⟨(τ, y), ⟨⟨hτ.1, hτ.2.trans hh.2⟩, hU₀_th hy⟩, rfl⟩).symm ▸
            hsol_g.hasDerivWithinAt hτ⟩
      have heq_τ := eq_forwardFlow_of_isLocalForwardODESol hf_tilde_lip.locallyLipschitz
        (isForwardComplete_of_lipschitzWith hf_tilde_lip) hsol_tilde hs
      rw [forwardFlow_eq_flowOfLipschitz hf_tilde_lip hs.1 y] at heq_τ
      have hd :=
        (TauCeti.hasDerivAt_flowOfLipschitz hf_tilde_lip y s).hasDerivWithinAt (s := Icc 0 h)
      have hbd_eq : f_tilde ((TauCeti.flowOfLipschitz f_tilde hf_tilde_lip).toFun s y) =
          f ((TauCeti.flowOfLipschitz f_tilde hf_tilde_lip).toFun s y) := by
        rw [← heq_τ]; exact hb_eq_on_Q _ hmemQ
      exact hbd_eq ▸ hd
    exact (eq_forwardFlow_of_isLocalForwardODESol hlip_loc hf_comp hsol ⟨hh.1, le_rfl⟩).symm
  have hf_eq_on_U₀ : ∀ y ∈ U₀, f_tilde y = f y := fun y hy ↦
    hb_eq_on_Q y ⟨(0, y), ⟨⟨le_rfl, zero_le_one⟩, hU₀_th hy⟩, forwardFlow_zero f y⟩
  have hdf_eq_on_U₀ : ∀ x ∈ K₁, fderiv ℝ f_tilde x = fderiv ℝ f x := fun x hx ↦
    Filter.EventuallyEq.fderiv_eq
      (Filter.eventuallyEq_of_mem (hU₀_open.mem_nhds (hK₁_U₀ hx)) hf_eq_on_U₀)
  have hdf_flow_eq : ∀ h ∈ Icc (0 : ℝ) 1, ∀ x ∈ K₁,
      fderiv ℝ (forwardFlow f h) x = fderiv ℝ (Φ h) x := fun h hh x hx ↦
    Filter.EventuallyEq.fderiv_eq
      (Filter.eventuallyEq_of_mem (hU₀_open.mem_nhds (hK₁_U₀ hx)) (hflow_eq h hh))
  let Ψ : ℝ × E → E := Function.uncurry Φ
  have hΨ_c2 : ContDiff ℝ 2 Ψ :=
    TauCeti.contDiff_flowOfLipschitz 1 f_tilde hf_tilde_lip hf_tilde_c2
  let S_img : Set E := Ψ '' (Icc (0 : ℝ) 1 ×ˢ K₁)
  have hS_comp : IsCompact S_img := (isCompact_Icc.prod hK₁).image hΨ_c2.continuous
  obtain ⟨R_S, hS_sub⟩ := hS_comp.isBounded.subset_closedBall (0 : E)
  obtain ⟨K_Df, hK_Df⟩ := (isCompact_closedBall (0 : E) R_S).exists_bound_of_continuousOn
    (hdf_tilde_c1.continuous_fderiv one_ne_zero).continuousOn
  let L_Df' : ℝ≥0 := ⟨max K_Df 0, le_max_right _ _⟩
  have hL_Df' : LipschitzOnWith L_Df' (fderiv ℝ f_tilde) S_img :=
    ((convex_closedBall (0 : E) R_S).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun z _ ↦ hdf_tilde_c1.differentiable one_ne_zero z)
      (fun z hz ↦ NNReal.coe_le_coe.mp <|
        (coe_nnNorm _).trans_le ((hK_Df z hz).trans (le_max_left _ _)))).mono hS_sub
  obtain ⟨M₀, hM₀⟩ := hS_comp.exists_bound_of_continuousOn hf_tilde_c2.continuous.continuousOn
  obtain ⟨M₁, hM₁⟩ := hS_comp.exists_bound_of_continuousOn hdf_tilde_c1.continuous.continuousOn
  let M : ℝ := max M₁ 0
  let M_f : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hMf_nn : 0 ≤ M_f := le_max_right _ _
  let C₁ : ℝ := (L : ℝ) * M_f
  let M_J : ℝ := Real.exp (L * 1)
  let C₂ : ℝ := (L_Df' : ℝ) * M_f * M_J + M * (M * M_J)
  have hC₁_nn : 0 ≤ C₁ := by positivity
  have hC₂_nn : 0 ≤ C₂ := by positivity
  have hstate_bd : ∀ h ∈ Ioo (0 : ℝ) 1, ∀ x ∈ K₁,
      ‖Φ h x - (x + h • f_tilde x)‖ ≤ C₁ * h ^ 2 := fun h hh x hx ↦ by
    let g : ℝ → E := fun s ↦ Φ s x - (x + s • f_tilde x)
    have hg0 : g 0 = 0 := by simp [g, Φ]
    have hg_cont : ContinuousOn g (Icc 0 h) :=
      ((hΨ_c2.continuous.comp (continuous_id.prodMk continuous_const)).sub
        (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
    have hg_d : ∀ s ∈ Ioo 0 h, ∃ g' : E, HasDerivAt g g' s ∧ ‖g'‖ ≤ C₁ * s := fun s hs ↦ by
      refine ⟨f_tilde (Φ s x) - f_tilde x, ?_, ?_⟩
      · have hd1 := TauCeti.hasDerivAt_flowOfLipschitz hf_tilde_lip x s
        have hd2 : HasDerivAt (fun τ ↦ x + τ • f_tilde x) (f_tilde x) s := by
          simpa using ((hasDerivAt_id s).smul_const (f_tilde x)).const_add x
        exact hd1.sub hd2
      · have hdist_s : ‖Φ s x - x‖ ≤ M_f * s := by
          have hd_ode : ∀ τ ∈ Icc 0 s, HasDerivWithinAt (fun u ↦ Φ u x) (f_tilde (Φ τ x))
              (Icc 0 s) τ := fun τ _ ↦
            (TauCeti.hasDerivAt_flowOfLipschitz hf_tilde_lip x τ).hasDerivWithinAt
          have hbd_f : ∀ τ ∈ Ico 0 s, ‖f_tilde (Φ τ x)‖ ≤ M_f := fun τ hτ ↦
            (hM₀ (Φ τ x) ⟨(τ, x), ⟨⟨hτ.1, hτ.2.le.trans (hs.2.le.trans hh.2.le)⟩, hx⟩, rfl⟩).trans
              (le_max_left _ _)
          simpa [Φ] using norm_image_sub_le_of_norm_deriv_le_segment' hd_ode hbd_f s
            ⟨hs.1.le, le_rfl⟩
        calc ‖f_tilde (Φ s x) - f_tilde x‖ ≤ (L : ℝ) * ‖Φ s x - x‖ := by
              simpa [dist_eq_norm] using hf_tilde_lip.dist_le_mul (Φ s x) x
          _ ≤ (L : ℝ) * (M_f * s) := mul_le_mul_of_nonneg_left hdist_s L.coe_nonneg
          _ = C₁ * s := by dsimp only [C₁]; ring
    exact norm_le_mul_sq_of_hasDerivAt_Ioo hh.1 hC₁_nn hg0 hg_cont hg_d
  have hfderiv_bd : ∀ h ∈ Ioo (0 : ℝ) 1, ∀ x ∈ K₁,
      ‖fderiv ℝ (Φ h) x - (.id ℝ E + h • fderiv ℝ f_tilde x)‖ ≤ C₂ * h ^ 2 := fun h hh x hx ↦ by
    let J : ℝ → E →L[ℝ] E := fun s ↦ fderiv ℝ (Φ s) x
    let g : ℝ → E →L[ℝ] E := fun s ↦ J s - (.id ℝ E + s • fderiv ℝ f_tilde x)
    have hJ0 : J 0 = .id ℝ E := by
      have hid : Φ 0 = id := funext fun y ↦ Flow.map_zero_apply _ y
      dsimp only [J]; rw [hid, fderiv_id]
    have hg0 : g 0 = 0 := by simp [g, hJ0]
    have hJ_cont : Continuous (fun s ↦ J s) := by
      have heq : ∀ s, J s = (fderiv ℝ Ψ (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ E) := fun s ↦
        (((hΨ_c2.differentiable (by norm_num)) (s, x)).hasFDerivAt.comp x
          (hasFDerivAt_prodMk_right s x)).fderiv
      simp_rw [heq]
      exact (((ContinuousLinearMap.compL ℝ E (ℝ × E) E).flip
        (ContinuousLinearMap.inr ℝ ℝ E)).continuous).comp
        ((hΨ_c2.continuous_fderiv (by norm_num)).comp (continuous_id.prodMk continuous_const))
    have hg_cont : ContinuousOn g (Icc 0 h) :=
      (hJ_cont.sub (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
    have hJ_d_all : ∀ s, HasDerivAt J ((fderiv ℝ f_tilde (Φ s x)).comp (J s)) s := fun s ↦
      hasDerivAt_fderiv_flow_of_contDiffAt (Ψ := Ψ) (g := fun _ ↦ f_tilde) isOpen_univ
        (fun p _ ↦ hΨ_c2.contDiffAt)
        (fun p _ ↦ TauCeti.hasDerivAt_flowOfLipschitz hf_tilde_lip p.2 p.1) (mem_univ (s, x))
        ((hf_tilde_c2.differentiable (by norm_num)) (Φ s x))
    have hJ_norm : ∀ s ∈ Icc (0 : ℝ) 1, ‖J s‖ ≤ M_J := fun s hs ↦
      (TauCeti.norm_fderiv_flowOfLipschitz_le hf_tilde_lip x s).trans
        (Real.exp_le_exp.mpr <| by
          rw [abs_of_nonneg hs.1]; exact mul_le_mul_of_nonneg_left hs.2 L.coe_nonneg)
    have hJ_lip : ∀ s ∈ Ioo 0 h, ‖J s - .id ℝ E‖ ≤ (M * M_J) * s := fun s hs ↦ by
      have hd_J : ∀ τ ∈ Icc 0 s, HasDerivWithinAt J ((fderiv ℝ f_tilde (Φ τ x)).comp (J τ))
          (Icc 0 s) τ := fun τ _ ↦ (hJ_d_all τ).hasDerivWithinAt
      have hbd_J : ∀ τ ∈ Ico 0 s, ‖(fderiv ℝ f_tilde (Φ τ x)).comp (J τ)‖ ≤ M * M_J :=
        fun τ hτ ↦ by
          have hτ1 : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1, hτ.2.le.trans (hs.2.le.trans hh.2.le)⟩
          have hdf_le : ‖fderiv ℝ f_tilde (Φ τ x)‖ ≤ M :=
            (hM₁ _ ⟨(τ, x), ⟨hτ1, hx⟩, rfl⟩).trans (le_max_left _ _)
          exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul hdf_le (hJ_norm τ hτ1) (norm_nonneg _) hM_nn)
      simpa [hJ0] using norm_image_sub_le_of_norm_deriv_le_segment' hd_J hbd_J s ⟨hs.1.le, le_rfl⟩
    have hg_d : ∀ s ∈ Ioo 0 h, ∃ g' : E →L[ℝ] E, HasDerivAt g g' s ∧ ‖g'‖ ≤ C₂ * s :=
      fun s hs ↦ by
        refine ⟨(fderiv ℝ f_tilde (Φ s x)).comp (J s) - fderiv ℝ f_tilde x, ?_, ?_⟩
        · have hd2 : HasDerivAt (fun τ ↦ (.id ℝ E : E →L[ℝ] E) + τ • fderiv ℝ f_tilde x)
              (fderiv ℝ f_tilde x) s := by
            simpa using ((hasDerivAt_id s).smul_const (fderiv ℝ f_tilde x)).const_add (.id ℝ E)
          exact (hJ_d_all s).sub hd2
        · have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le.trans hh.2.le⟩
          have hdist_s : ‖Φ s x - x‖ ≤ M_f * s := by
            have hd_ode : ∀ τ ∈ Icc 0 s, HasDerivWithinAt (fun u ↦ Φ u x) (f_tilde (Φ τ x))
                (Icc 0 s) τ := fun τ _ ↦
              (TauCeti.hasDerivAt_flowOfLipschitz hf_tilde_lip x τ).hasDerivWithinAt
            have hbd_f : ∀ τ ∈ Ico 0 s, ‖f_tilde (Φ τ x)‖ ≤ M_f := fun τ hτ ↦
              (hM₀ (Φ τ x) ⟨(τ, x), ⟨⟨hτ.1, hτ.2.le.trans hs1.2⟩, hx⟩, rfl⟩).trans
                (le_max_left _ _)
            simpa [Φ] using norm_image_sub_le_of_norm_deriv_le_segment' hd_ode hbd_f s
              ⟨hs.1.le, le_rfl⟩
          have hdf_diff : ‖fderiv ℝ f_tilde (Φ s x) - fderiv ℝ f_tilde x‖ ≤
              (L_Df' : ℝ) * (M_f * s) := by
            have hmem1 : Φ s x ∈ S_img := ⟨(s, x), ⟨hs1, hx⟩, rfl⟩
            have hmem0 : x ∈ S_img :=
              ⟨(0, x), ⟨⟨le_rfl, zero_le_one⟩, hx⟩, Flow.map_zero_apply _ x⟩
            calc ‖fderiv ℝ f_tilde (Φ s x) - fderiv ℝ f_tilde x‖
                ≤ (L_Df' : ℝ) * ‖Φ s x - x‖ := by
                  simpa [dist_eq_norm] using hL_Df'.dist_le_mul (Φ s x) hmem1 x hmem0
              _ ≤ (L_Df' : ℝ) * (M_f * s) := mul_le_mul_of_nonneg_left hdist_s L_Df'.coe_nonneg
          have hsplit : (fderiv ℝ f_tilde (Φ s x)).comp (J s) - fderiv ℝ f_tilde x =
              (fderiv ℝ f_tilde (Φ s x) - fderiv ℝ f_tilde x).comp (J s) +
                (fderiv ℝ f_tilde x).comp (J s - .id ℝ E) := by
            ext v; simp [ContinuousLinearMap.comp_apply]
          have hdf0_le : ‖fderiv ℝ f_tilde x‖ ≤ M :=
            (hM₁ x ⟨(0, x), ⟨⟨le_rfl, zero_le_one⟩, hx⟩, Flow.map_zero_apply _ x⟩).trans
              (le_max_left _ _)
          have hterm1 : ‖(fderiv ℝ f_tilde (Φ s x) - fderiv ℝ f_tilde x).comp (J s)‖ ≤
              ((L_Df' : ℝ) * (M_f * s)) * M_J :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul hdf_diff (hJ_norm s hs1) (norm_nonneg _)
                (mul_nonneg L_Df'.coe_nonneg (mul_nonneg hMf_nn hs.1.le)))
          have hterm2 : ‖(fderiv ℝ f_tilde x).comp (J s - .id ℝ E)‖ ≤ M * ((M * M_J) * s) :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul hdf0_le (hJ_lip s hs) (norm_nonneg _) hM_nn)
          have hsum_eq : ((L_Df' : ℝ) * (M_f * s)) * M_J + M * ((M * M_J) * s) = C₂ * s := by
            dsimp only [C₂]; ring
          exact (congrArg norm hsplit).trans_le
            ((norm_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq hsum_eq))
    exact norm_le_mul_sq_of_hasDerivAt_Ioo hh.1 hC₂_nn hg0 hg_cont hg_d
  let K_denom : ℝ := max (8 * (M + 1)) (4 * (2 * (M + 1) ^ 2 + C₂ + M) + 1)
  have hKd_pos : 0 < K_denom := by positivity
  let δ : ℝ := min 1 (1 / K_denom)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos zero_lt_one hKd_pos)
  let C_out : ℝ := C₁ + (|r| + 1) * (10 * (2 * (M + 1) ^ 2 + C₂) +
    4 * (M + 2 * (M + 1) ^ 2 + C₂) ^ 2 + 8 * M ^ 2 + 2 * M)
  refine ⟨δ, hδ_pos, C_out, by positivity, fun h hh ⟨x, n⟩ hp ↦ ?_⟩
  have hh1 : h < 1 := hh.2.trans_le (min_le_left _ _)
  have hhK : h * K_denom ≤ 1 := by
    have hlt : h < 1 / K_denom := hh.2.trans_le (min_le_right _ _)
    exact ((lt_div_iff₀ hKd_pos).mp hlt).le
  have hh_small : h ≤ 1 ∧ (M + 1) * h ≤ 1 / 8 ∧ (2 * (M + 1) ^ 2 + C₂ + M) * h ≤ 1 / 4 := by
    refine ⟨hh1.le, ?_, ?_⟩
    · have h1 : h * (8 * (M + 1)) ≤ 1 :=
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hh.1.le).trans hhK
      linarith [show h * (8 * (M + 1)) = 8 * ((M + 1) * h) by ring]
    · have h1 : h * (4 * (2 * (M + 1) ^ 2 + C₂ + M) + 1) ≤ 1 :=
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hh.1.le).trans hhK
      linarith [hh.1, show h * (4 * (2 * (M + 1) ^ 2 + C₂ + M) + 1) =
        4 * ((2 * (M + 1) ^ 2 + C₂ + M) * h) + h by ring]
  have hxK₁ : x ∈ K₁ := ⟨(x, n), hp, rfl⟩
  have hn_norm : ‖n‖ = 1 := mem_sphere_zero_iff_norm.mp (hK_sphere (x, n) hp)
  have hF_x : ‖forwardFlow f h x - (x + h • f x)‖ ≤ C₁ * h ^ 2 := by
    rw [hflow_eq h ⟨hh.1.le, hh1.le⟩ x (hK₁_U₀ hxK₁), ← hf_eq_on_U₀ x (hK₁_U₀ hxK₁)]
    exact hstate_bd h ⟨hh.1, hh1⟩ x hxK₁
  have hDF_x : ‖fderiv ℝ (forwardFlow f h) x - (.id ℝ E + h • fderiv ℝ f x)‖ ≤ C₂ * h ^ 2 := by
    rw [hdf_flow_eq h ⟨hh.1.le, hh1.le⟩ x hxK₁, ← hdf_eq_on_U₀ x hxK₁]
    exact hfderiv_bd h ⟨hh.1, hh1⟩ x hxK₁
  have hDf_norm : ‖fderiv ℝ f x‖ ≤ M := by
    rw [← hdf_eq_on_U₀ x hxK₁]
    exact (hM₁ x ⟨(0, x), ⟨⟨le_rfl, zero_le_one⟩, hxK₁⟩, Flow.map_zero_apply _ x⟩).trans
      (le_max_left _ _)
  exact norm_discreteBoundaryMap_sub_step_le hn_norm hh.1 hC₁_nn hC₂_nn hM_nn hF_x hDF_x hDf_norm
    hh_small

/-- Pointwise asymptotic `=O[𝓝[>] 0]` formulation of
`exists_norm_discreteBoundaryMap_forwardFlow_sub_le`. -/
theorem isBigO_discreteBoundaryMap_forwardFlow_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → E} (hf_c2 : ContDiff ℝ 2 f)
    (hf_comp : IsForwardComplete f) (r : ℝ) {p : E × E} (hp : p.2 ∈ sphere (0 : E) 1) :
    (fun h ↦ discreteBoundaryMap (forwardFlow f h) h r p -
      (p + h • continuousBoundaryField f r p)) =O[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ 2) := by
  obtain ⟨δ, hδ, C, _, hbd⟩ := exists_norm_discreteBoundaryMap_forwardFlow_sub_le hf_c2 hf_comp r
    (isCompact_singleton (x := p)) (fun q hq ↦ (mem_singleton_iff.mp hq) ▸ hp)
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with h hh
  simpa [Real.norm_of_nonneg (sq_nonneg h)] using hbd h hh p (mem_singleton p)

end SmallStepLimit

/-! ## 3. Pontryagin Hamiltonians and Support-Function Subdifferential -/

section PontryaginAndSubdifferential
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **Euclidean Pontryagin Hamiltonian** $H_r(x, p) := \langle p, f(x) \rangle + r \|p\|$. -/
def pontryaginHamiltonian (f : E → E) (r : ℝ) (x p : E) : ℝ :=
  ⟪p, f x⟫_ℝ + r * ‖p‖
theorem pontryaginHamiltonian_def (f : E → E) (r : ℝ) (x p : E) :
    pontryaginHamiltonian f r x p = ⟪p, f x⟫_ℝ + r * ‖p‖ := by rfl

/-- Maximization identity $\sup_{\|u\| \le r} \langle p, f(x) + u \rangle = H_r(x, p)$ (`0 ≤ r`). -/
theorem sSup_inner_closedBall_eq_pontryaginHamiltonian (f : E → E) {r : ℝ} (hr : 0 ≤ r)
    (x p : E) :
    sSup ((fun u ↦ ⟪p, f x + u⟫_ℝ) '' closedBall (0 : E) r) = pontryaginHamiltonian f r x p := by
  rcases eq_or_ne p 0 with rfl | hp
  · have hne : (closedBall (0 : E) r).Nonempty := ⟨0, mem_closedBall_self hr⟩
    simp only [pontryaginHamiltonian, inner_zero_left, norm_zero, mul_zero, add_zero]
    rw [hne.image_const, csSup_singleton]
  · refine IsGreatest.csSup_eq ⟨⟨(r / ‖p‖) • p, ?_, ?_⟩, fun _ ⟨u, hu, hval⟩ ↦ hval ▸ ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (div_nonneg hr (norm_nonneg p)),
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hp)]
    · dsimp only [pontryaginHamiltonian]
      rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [norm_ne_zero_iff.mpr hp]
    · dsimp only
      rw [inner_add_right, pontryaginHamiltonian]
      have hpu : ⟪p, u⟫_ℝ ≤ r * ‖p‖ :=
        (real_inner_le_norm p u).trans (by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp hu)
            (norm_nonneg p))
      linarith

/-- **Unique Euclidean Pontryagin maximizer**: for `0 < r` and `p ≠ 0`, $u^* = (r / \|p\|) p$ is the
unique disturbance in $\overline{B_r(0)}$ attaining $H_r(x, p)$. -/
theorem eq_pontryaginMaximizer_iff (f : E → E) {r : ℝ} (hr : 0 < r) (x : E) {p u : E}
    (hp : p ≠ 0) :
    (u ∈ closedBall (0 : E) r ∧ ⟪p, f x + u⟫_ℝ = pontryaginHamiltonian f r x p) ↔
      u = (r / ‖p‖) • p := by
  have hp_norm : 0 < ‖p‖ := norm_pos_iff.mpr hp
  refine ⟨fun ⟨hu, heq⟩ ↦ ?_, fun hu_eq ↦ ?_⟩
  · rw [inner_add_right, pontryaginHamiltonian] at heq
    have hpu : ⟪p, u⟫_ℝ = r * ‖p‖ := by linarith
    have hu_norm : ‖u‖ ^ 2 ≤ r ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg u) (mem_closedBall_zero_iff.mp hu) 2
    have hstar_norm : ‖(r / ‖p‖) • p‖ ^ 2 = r ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hp_norm.le),
        div_mul_cancel₀ _ hp_norm.ne']
    have hdiff_sq : ‖u - (r / ‖p‖) • p‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, hstar_norm, real_inner_smul_right, real_inner_comm p u, hpu]
      have : 2 * (r / ‖p‖ * (r * ‖p‖)) = 2 * r ^ 2 := by field_simp [hp_norm.ne']
      linarith
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith [norm_nonneg (u - (r / ‖p‖) • p)]))
  · subst hu_eq
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hp_norm.le),
        div_mul_cancel₀ _ hp_norm.ne']
    · rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        pontryaginHamiltonian]
      field_simp [hp_norm.ne']

/-- **Normalized Pontryagin costate reduction**: if $(x(s), p(s))$ solves the Euclidean Pontryagin
state-costate system $\dot{x} = f(x) + (r / \|p\|) p$, $\dot{p} = -Df(x)^\top p$ with $p(t) \ne 0$,
then $(x(s), p(s) / \|p(s)\|)$ satisfies the continuous boundary system at `t`. -/
theorem hasDerivAt_normalized_pontryagin_costate [CompleteSpace E] (f : E → E) (r : ℝ)
    {x p : ℝ → E} {t : ℝ} (hpt : p t ≠ 0)
    (hx : HasDerivAt x (f (x t) + (r / ‖p t‖) • p t) t)
    (hp : HasDerivAt p (-(ContinuousLinearMap.adjoint (fderiv ℝ f (x t)) (p t))) t) :
    HasDerivAt (fun s ↦ (x s, ‖p s‖⁻¹ • p s))
      (continuousBoundaryField f r (x t, ‖p t‖⁻¹ • p t)) t := by
  have hp_pos : 0 < ‖p t‖ := norm_pos_iff.mpr hpt
  let B := ContinuousLinearMap.adjoint (fderiv ℝ f (x t))
  have hx' : HasDerivAt x ((continuousBoundaryField f r (x t, ‖p t‖⁻¹ • p t)).1) t := by
    refine hx.congr_deriv ?_
    rw [continuousBoundaryField_fst, smul_smul, div_eq_mul_inv]
  have hnorm_d : HasDerivAt (fun s ↦ ‖p s‖) (⟪p t, -(B (p t))⟫_ℝ / ‖p t‖) t := by
    have heq : (fun s ↦ ‖p s‖) = fun s ↦ Real.sqrt ⟪p s, p s⟫_ℝ :=
      funext fun s ↦ norm_eq_sqrt_real_inner (p s)
    rw [heq]
    have hpp_pos : 0 < ⟪p t, p t⟫_ℝ := real_inner_self_pos.mpr hpt
    have hpp_d : HasDerivAt (fun s ↦ ⟪p s, p s⟫_ℝ) (2 * ⟪p t, -(B (p t))⟫_ℝ) t :=
      (HasDerivAt.inner ℝ hp hp).congr_deriv (by rw [real_inner_comm _ (p t)]; ring)
    refine ((Real.hasDerivAt_sqrt hpp_pos.ne').comp t hpp_d).congr_deriv ?_
    rw [← norm_eq_sqrt_real_inner (p t)]
    field_simp [hp_pos.ne']
  have hinv_d : HasDerivAt (fun s ↦ ‖p s‖⁻¹) (-(⟪p t, -(B (p t))⟫_ℝ / ‖p t‖) / ‖p t‖ ^ 2) t :=
    hnorm_d.inv hp_pos.ne'
  have hn_d : HasDerivAt (fun s ↦ ‖p s‖⁻¹ • p s)
      ((continuousBoundaryField f r (x t, ‖p t‖⁻¹ • p t)).2) t := by
    refine (hinv_d.smul hp).congr_deriv ?_
    rw [continuousBoundaryField_snd]
    change _ = -(B (‖p t‖⁻¹ • p t) - ⟪‖p t‖⁻¹ • p t, B (‖p t‖⁻¹ • p t)⟫_ℝ • (‖p t‖⁻¹ • p t))
    rw [map_smul, real_inner_smul_left, real_inner_smul_right, inner_neg_right, smul_neg,
      smul_smul]
    have hscalar : -( -⟪p t, B (p t)⟫_ℝ / ‖p t‖) / ‖p t‖ ^ 2 =
        ‖p t‖⁻¹ * (‖p t‖⁻¹ * ⟪p t, B (p t)⟫_ℝ) * ‖p t‖⁻¹ := by
      field_simp [hp_pos.ne']
    rw [hscalar]; module
  exact hx'.prodMk hn_d

/-- The **anisotropic Pontryagin Hamiltonian** $H_{r, C}(x, p) := \langle p, f(x) \rangle +
r h_C(p)$. -/
def anisotropicHamiltonian (f : E → E) (C : Set E) (r : ℝ) (x p : E) : ℝ :=
  ⟪p, f x⟫_ℝ + r * supportFun C p
theorem anisotropicHamiltonian_def (f : E → E) (C : Set E) (r : ℝ) (x p : E) :
    anisotropicHamiltonian f C r x p = ⟪p, f x⟫_ℝ + r * supportFun C p := by rfl

@[simp, grind =] theorem anisotropicHamiltonian_closedBall_one (f : E → E) (r : ℝ) (x p : E) :
    anisotropicHamiltonian f (closedBall (0 : E) 1) r x p = pontryaginHamiltonian f r x p := by
  simp [anisotropicHamiltonian, pontryaginHamiltonian]

/-- Maximization identity $\sup_{u \in r C} \langle p, f(x) + u \rangle = H_{r, C}(x, p)$ for
compact nonempty `C` and `0 ≤ r`. -/
theorem sSup_inner_smul_eq_anisotropicHamiltonian (f : E → E) {C : Set E} (hC_comp : IsCompact C)
    (hC_ne : C.Nonempty) {r : ℝ} (hr : 0 ≤ r) (x p : E) :
    sSup ((fun u ↦ ⟪p, f x + u⟫_ℝ) '' (r • C)) = anisotropicHamiltonian f C r x p := by
  obtain ⟨c₀, hc₀, hc₀_eq⟩ := exists_mem_inner_eq_supportFun hC_comp hC_ne p
  refine IsGreatest.csSup_eq ⟨⟨r • c₀, ⟨c₀, hc₀, rfl⟩, ?_⟩, fun _ ⟨u, hu, hval⟩ ↦ hval ▸ ?_⟩
  · dsimp only [anisotropicHamiltonian]
    rw [inner_add_right, real_inner_smul_right, hc₀_eq]
  · dsimp only
    rw [inner_add_right, anisotropicHamiltonian]
    linarith [inner_le_mul_supportFun_of_mem_smul hC_comp hr hu p]

/-- For convex `C`, the maximizer face $\{c \in C : \langle p, c \rangle = h_C(p)\}$ is convex. -/
theorem convex_maximizers_supportFun {C : Set E} (hC : Convex ℝ C) (p : E) :
    Convex ℝ { c ∈ C | ⟪p, c⟫_ℝ = supportFun C p } := by
  rintro c₁ ⟨hc₁, heq₁⟩ c₂ ⟨hc₂, heq₂⟩ a b ha hb hab
  refine ⟨hC hc₁ hc₂ ha hb hab, ?_⟩
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, heq₁, heq₂, ← add_mul, hab,
    one_mul]

/-- **Subdifferential of the support function**: for a compact convex nonempty set `C` in a real
Hilbert space, $\partial h_C(p) = \{c \in C : \langle p, c \rangle = h_C(p)\}$. -/
theorem subdifferential_supportFun_eq [CompleteSpace E] {C : Set E} (hC_comp : IsCompact C)
    (hC_conv : Convex ℝ C) (hC_ne : C.Nonempty) (p : E) :
    TauCeti.subdifferential (innerₗ E) (fun q ↦ (supportFun C q : EReal)) p =
      { c ∈ C | ⟪p, c⟫_ℝ = supportFun C p } := by
  ext g
  rw [TauCeti.mem_subdifferential_coe_iff]
  simp only [innerₗ_apply_apply, Set.mem_ofPred_eq]
  refine ⟨fun hsub ↦ ?_, fun ⟨hgC, hpg⟩ q ↦ ?_⟩
  · have hge : supportFun C p ≤ ⟪p, g⟫_ℝ := by
      have h0 := hsub 0
      rw [zero_sub, inner_neg_left, supportFun_zero_right] at h0
      linarith
    have hle : ⟪p, g⟫_ℝ ≤ supportFun C p := by
      have h2 := hsub ((2 : ℝ) • p)
      rw [show (2 : ℝ) • p - p = p by module, supportFun_smul_right C zero_le_two p] at h2
      linarith
    have hpg : ⟪p, g⟫_ℝ = supportFun C p := le_antisymm hle hge
    have hall : ∀ d : E, ⟪d, g⟫_ℝ ≤ supportFun C d := fun d ↦ by
      have hd := (hsub (p + d)).trans (supportFun_add_le hC_comp hC_ne p d)
      rw [add_sub_cancel_left] at hd
      linarith
    have hgC : g ∈ C := by
      by_contra hg_not
      obtain ⟨φ, u, hφg, hφC⟩ :=
        geometric_hahn_banach_point_closed hC_conv hC_comp.isClosed hg_not
      let d : E := (InnerProductSpace.toDual ℝ E).symm (-φ)
      have hφ_eq : ∀ z : E, ⟪d, z⟫_ℝ = -(φ z) := fun z ↦
        InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := E) (x := z) (y := -φ)
      obtain ⟨c₀, hc₀, hc₀_eq⟩ := exists_mem_inner_eq_supportFun hC_comp hC_ne d
      have hlt1 : supportFun C d < -u := by
        rw [← hc₀_eq, hφ_eq c₀]; exact neg_lt_neg (hφC c₀ hc₀)
      have hlt2 : -u < ⟪d, g⟫_ℝ := by rw [hφ_eq g]; exact neg_lt_neg hφg
      linarith [hall d]
    exact ⟨hgC, hpg⟩
  · rw [← hpg, inner_sub_left, add_sub_cancel]
    exact inner_le_supportFun hC_comp hgC q

/-- **Convex-hull form of the support-function subdifferential**:
$\partial h_C(p) = \mathrm{conv}\{c \in C : \langle p, c \rangle = h_C(p)\}$. -/
theorem subdifferential_supportFun_eq_convexHull [CompleteSpace E] {C : Set E}
    (hC_comp : IsCompact C) (hC_conv : Convex ℝ C) (hC_ne : C.Nonempty) (p : E) :
    TauCeti.subdifferential (innerₗ E) (fun q ↦ (supportFun C q : EReal)) p =
      convexHull ℝ { c ∈ C | ⟪p, c⟫_ℝ = supportFun C p } := by
  rw [subdifferential_supportFun_eq hC_comp hC_conv hC_ne p,
    (convex_maximizers_supportFun hC_conv p).convexHull_eq]

/-- **Smooth support-function maximizer**: if `HasGradientAt (supportFun C) g p` for a compact
convex nonempty set `C`, then `g ∈ C` and `⟪p, g⟫_ℝ = supportFun C p`. -/
theorem mem_and_inner_eq_supportFun_of_hasGradientAt [CompleteSpace E] {C : Set E}
    (hC_comp : IsCompact C) (hC_conv : Convex ℝ C) (hC_ne : C.Nonempty) {p g : E}
    (hgrad : HasGradientAt (supportFun C) g p) :
    g ∈ C ∧ ⟪p, g⟫_ℝ = supportFun C p := by
  change g ∈ { c ∈ C | ⟪p, c⟫_ℝ = supportFun C p }
  rw [← subdifferential_supportFun_eq hC_comp hC_conv hC_ne p,
    TauCeti.mem_subdifferential_coe_iff]
  intro q
  rw [innerₗ_apply_apply]
  have hd : HasDerivAt (fun t : ℝ ↦ supportFun C (p + t • (q - p))) ⟪g, q - p⟫_ℝ 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ p + t • (q - p)) (q - p) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (q - p)).const_add p
    have hfg :
        HasFDerivAt (supportFun C) (InnerProductSpace.toDual ℝ E g) (p + (0 : ℝ) • (q - p)) := by
      simpa using hgrad.hasFDerivAt
    exact (hfg.comp_hasDerivAt (0 : ℝ) hline).congr_deriv
      (InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (E := E))
  have hle_t : ∀ t ∈ Ioo (0 : ℝ) 1,
      (supportFun C (p + t • (q - p)) - supportFun C p) / t ≤ supportFun C q - supportFun C p :=
    fun t ht ↦ by
      have hconv_ineq : supportFun C (p + t • (q - p)) ≤
          (1 - t) * supportFun C p + t * supportFun C q := by
        have hpq : p + t • (q - p) = (1 - t) • p + t • q := by module
        rw [hpq]
        exact (supportFun_add_le hC_comp hC_ne _ _).trans
          (by rw [supportFun_smul_right C (sub_nonneg.mpr ht.2.le),
            supportFun_smul_right C ht.1.le])
      rw [div_le_iff₀ ht.1]; linarith
  have hne : (𝓝[Ioo (0 : ℝ) 1] 0).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]
    exact ⟨le_rfl, zero_le_one⟩
  have htend : Tendsto (fun t : ℝ ↦ (supportFun C (p + t • (q - p)) - supportFun C p) / t)
      (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 ⟪g, q - p⟫_ℝ) := by
    have hsl : Tendsto (slope (supportFun C ∘ fun t : ℝ ↦ p + t • (q - p)) 0)
        (𝓝[≠] 0) (𝓝 ⟪g, q - p⟫_ℝ) := hasDerivAt_iff_tendsto_slope.mp hd
    refine (hsl.mono_left
      (nhdsWithin_mono 0 fun t (ht : t ∈ Ioo (0 : ℝ) 1) ↦ ht.1.ne')).congr fun t ↦ ?_
    simp [slope, Function.comp_apply, div_eq_inv_mul]
  have hineq := le_of_tendsto htend
    (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall hle_t))
  rw [real_inner_comm] at hineq; linarith

/-- **Strict-convexity uniqueness of the support-function maximizer** for `p ≠ 0`. -/
theorem eq_of_strictConvex_inner_eq_supportFun {C : Set E} (hC_comp : IsCompact C)
    (hC_strict : StrictConvex ℝ C) {p c₁ c₂ : E} (hp : p ≠ 0)
    (hc₁ : c₁ ∈ C) (heq₁ : ⟪p, c₁⟫_ℝ = supportFun C p)
    (hc₂ : c₂ ∈ C) (heq₂ : ⟪p, c₂⟫_ℝ = supportFun C p) : c₁ = c₂ := by
  by_contra hne
  let m : E := (1 / 2 : ℝ) • c₁ + (1 / 2 : ℝ) • c₂
  have hm_int : m ∈ interior C :=
    hC_strict hc₁ hc₂ hne (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hm_int)
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
  let w : E := m + (ε / (2 * ‖p‖)) • p
  have hw_mem : w ∈ C := hball <| by
    rw [mem_ball, dist_eq_norm, show w - m = (ε / (2 * ‖p‖)) • p by dsimp only [w]; abel,
      norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
      mul_div_mul_right ε 2 hp_pos.ne']
    exact half_lt_self hε
  have hpm : ⟪p, m⟫_ℝ = supportFun C p := by
    dsimp only [m]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, heq₁, heq₂]; ring
  have hpw : ⟪p, w⟫_ℝ = supportFun C p + ε / 2 * ‖p‖ := by
    dsimp only [w]
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hpm]
    congr 1; field_simp [hp_pos.ne']
  have hle := inner_le_supportFun hC_comp hw_mem p
  linarith [mul_pos (half_pos hε) hp_pos]

/-- **Unique anisotropic Pontryagin maximizer** $u^* = r \nabla h_C(p)$ on $r C$ when `C` is a
strictly convex disturbance body and `HasGradientAt (supportFun C) g p` (`0 < r`, `p ≠ 0`). -/
theorem existsUnique_maximizer_of_strictConvex_hasGradientAt [CompleteSpace E] (f : E → E)
    {C : Set E} (hC : IsDisturbanceBody C) (hC_strict : StrictConvex ℝ C) {r : ℝ} (hr : 0 < r)
    (x : E) {p g : E} (hp : p ≠ 0) (hgrad : HasGradientAt (supportFun C) g p) :
    ∃! u, u ∈ r • C ∧ ⟪p, f x + u⟫_ℝ = anisotropicHamiltonian f C r x p ∧ u = r • g := by
  obtain ⟨hgC, hpg⟩ :=
    mem_and_inner_eq_supportFun_of_hasGradientAt hC.isCompact hC.convex hC.nonempty hgrad
  refine ⟨r • g, ⟨⟨g, hgC, rfl⟩, ?_, rfl⟩, fun u ⟨⟨c, hcC, huc⟩, heq, _⟩ ↦ ?_⟩
  · rw [inner_add_right, real_inner_smul_right, hpg, anisotropicHamiltonian]
  · subst huc
    rw [inner_add_right, real_inner_smul_right, anisotropicHamiltonian] at heq
    have hpc : ⟪p, c⟫_ℝ = supportFun C p :=
      mul_left_cancel₀ hr.ne' (by linarith)
    rw [eq_of_strictConvex_inner_eq_supportFun hC.isCompact hC_strict hp hcC hpc hgC hpg]

end PontryaginAndSubdifferential

/-! ## 4. Nonautonomous Skew-Product Boundary System and Fiberwise Consistency -/

section NonautonomousBoundary
variable {Ω E : Type*} [TopologicalSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **fiberwise nonautonomous Pontryagin Hamiltonian**
$H_r^\omega(t, x, p) := \langle p, f(\theta_t \omega, x) \rangle + r \|p\|$. -/
def naPontryaginHamiltonian (θ : Flow ℝ Ω) (f : Ω → E → E) (r : ℝ) (ω : Ω) (t : ℝ)
    (x p : E) : ℝ :=
  pontryaginHamiltonian (f (θ t ω)) r x p
theorem naPontryaginHamiltonian_def (θ : Flow ℝ Ω) (f : Ω → E → E) (r : ℝ) (ω : Ω) (t : ℝ)
    (x p : E) : naPontryaginHamiltonian θ f r ω t x p = ⟪p, f (θ t ω) x⟫_ℝ + r * ‖p‖ := by rfl

/-- Fiberwise maximization identity $\sup_{\|u\| \le r} \langle p, f(\theta_t \omega, x) + u \rangle
= H_r^\omega(t, x, p)$ (`0 ≤ r`). -/
theorem sSup_inner_closedBall_eq_naPontryaginHamiltonian (θ : Flow ℝ Ω) (f : Ω → E → E) {r : ℝ}
    (hr : 0 ≤ r) (ω : Ω) (t : ℝ) (x p : E) :
    sSup ((fun u ↦ ⟪p, f (θ t ω) x + u⟫_ℝ) '' closedBall (0 : E) r) =
      naPontryaginHamiltonian θ f r ω t x p :=
  sSup_inner_closedBall_eq_pontryaginHamiltonian (f (θ t ω)) hr x p

section CompleteFiber
variable [CompleteSpace E]

/-- The **fiberwise nonautonomous continuous boundary field**
$(\dot{x}, \dot{n}) =
(f(\theta_t \omega, x) + r n,\; -(I - n n^\top) D_x f(\theta_t \omega, x)^\top n)$. -/
def naBoundaryField (θ : Flow ℝ Ω) (f : Ω → E → E) (r : ℝ) (ω : Ω) (t : ℝ) (p : E × E) : E × E :=
  continuousBoundaryField (f (θ t ω)) r p
theorem naBoundaryField_def (θ : Flow ℝ Ω) (f : Ω → E → E) (r : ℝ) (ω : Ω) (t : ℝ) (p : E × E) :
    naBoundaryField θ f r ω t p = continuousBoundaryField (f (θ t ω)) r p := by rfl

@[simp, grind =] theorem naBoundaryField_zero (θ : Flow ℝ Ω) (f : Ω → E → E) (r : ℝ) (ω : Ω)
    (p : E × E) : naBoundaryField θ f r ω 0 p = continuousBoundaryField (f ω) r p := by
  rw [naBoundaryField_def, Flow.map_zero_apply]

@[simp, grind =] theorem naBoundaryField_fst (θ : Flow ℝ Ω) (f : Ω → E → E) (r : ℝ) (ω : Ω)
    (t : ℝ) (p : E × E) : (naBoundaryField θ f r ω t p).1 = f (θ t ω) p.1 + r • p.2 := by rfl

@[simp, grind =] theorem naBoundaryField_snd (θ : Flow ℝ Ω) (f : Ω → E → E) (r : ℝ) (ω : Ω)
    (t : ℝ) (p : E × E) :
    (naBoundaryField θ f r ω t p).2 =
      -(ContinuousLinearMap.adjoint (fderiv ℝ (f (θ t ω)) p.1) p.2 -
        ⟪p.2, ContinuousLinearMap.adjoint (fderiv ℝ (f (θ t ω)) p.1) p.2⟫_ℝ • p.2) := by rfl

/-- Unit-sphere tangency of the fiberwise nonautonomous normal component. -/
theorem inner_naBoundaryField_snd_eq_zero (θ : Flow ℝ Ω) (f : Ω → E → E) (r : ℝ) (ω : Ω)
    (t : ℝ) {p : E × E} (hp : ‖p.2‖ = 1) : ⟪p.2, (naBoundaryField θ f r ω t p).2⟫_ℝ = 0 :=
  inner_continuousBoundaryField_snd_eq_zero (f (θ t ω)) r hp

/-- The **nonautonomous transported normal**
$\eta_h^\omega(x, n) := D_x \varphi(h, \omega, x)^{-\top} n /
\|D_x \varphi(h, \omega, x)^{-\top} n\|$. -/
def naTransportedNormal (θ : Flow ℝ Ω) (f : Ω → E → E) (hcont : Continuous (Function.uncurry f))
    {L : ℝ≥0} (hL : ∀ ω, LipschitzWith L (f ω)) (h : ℝ) (ω : Ω) (x n : E) : E :=
  transportedNormal (naFlow θ f hcont hL h ω) x n
theorem naTransportedNormal_def (θ : Flow ℝ Ω) (f : Ω → E → E)
    (hcont : Continuous (Function.uncurry f)) {L : ℝ≥0} (hL : ∀ ω, LipschitzWith L (f ω))
    (h : ℝ) (ω : Ω) (x n : E) :
    naTransportedNormal θ f hcont hL h ω x n =
      transportedNormal (naFlow θ f hcont hL h ω) x n := by rfl

/-- The **sampled nonautonomous skew-product boundary map**
$\mathcal{B}_{h, r}(\omega, x, n) := (\theta_h \omega,\; \varphi(h, \omega, x) +
h r \eta_h^\omega(x, n),\; \eta_h^\omega(x, n))$. -/
def naDiscreteBoundaryMap (θ : Flow ℝ Ω) (f : Ω → E → E) (hcont : Continuous (Function.uncurry f))
    {L : ℝ≥0} (hL : ∀ ω, LipschitzWith L (f ω)) (h r : ℝ) (q : Ω × E × E) : Ω × E × E :=
  (θ h q.1, discreteBoundaryMap (naFlow θ f hcont hL h q.1) h r q.2)
theorem naDiscreteBoundaryMap_def (θ : Flow ℝ Ω) (f : Ω → E → E)
    (hcont : Continuous (Function.uncurry f)) {L : ℝ≥0} (hL : ∀ ω, LipschitzWith L (f ω))
    (h r : ℝ) (q : Ω × E × E) :
    naDiscreteBoundaryMap θ f hcont hL h r q =
      (θ h q.1, discreteBoundaryMap (naFlow θ f hcont hL h q.1) h r q.2) := by rfl

@[simp, grind =] theorem naDiscreteBoundaryMap_fst (θ : Flow ℝ Ω) (f : Ω → E → E)
    (hcont : Continuous (Function.uncurry f)) {L : ℝ≥0} (hL : ∀ ω, LipschitzWith L (f ω))
    (h r : ℝ) (q : Ω × E × E) :
    (naDiscreteBoundaryMap θ f hcont hL h r q).1 = θ h q.1 := by rfl

@[simp, grind =] theorem naDiscreteBoundaryMap_snd (θ : Flow ℝ Ω) (f : Ω → E → E)
    (hcont : Continuous (Function.uncurry f)) {L : ℝ≥0} (hL : ∀ ω, LipschitzWith L (f ω))
    (h r : ℝ) (q : Ω × E × E) :
    (naDiscreteBoundaryMap θ f hcont hL h r q).2 =
      discreteBoundaryMap (naFlow θ f hcont hL h q.1) h r q.2 := by rfl

/-- **Uniform fiberwise $O(h^2)$ consistency** of `naDiscreteBoundaryMap` with `naBoundaryField`
on any subset $K \subseteq \Omega \times U \times \mathbb{S}(0, 1)$ where the cocycle flow is
$C^2$ on $[0, \delta_0] \times U$ and `f`, $D_x f$ satisfy uniform boundedness and Lipschitz
regularity along `[0, δ₀] × U`. -/
theorem exists_norm_naDiscreteBoundaryMap_sub_le (θ : Flow ℝ Ω) (f : Ω → E → E)
    (hcont : Continuous (Function.uncurry f)) {L : ℝ≥0} (hL : ∀ ω, LipschitzWith L (f ω))
    (r : ℝ) {K : Set (Ω × E × E)} {U V : Set E} {δ₀ M₀ M₁ L_t L_Df : ℝ}
    (hδ₀ : 0 < δ₀) (hU : IsOpen U) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hLt : 0 ≤ L_t)
    (hLDf : 0 ≤ L_Df)
    (hK_U : ∀ q ∈ K, q.2.1 ∈ U ∧ q.2.2 ∈ sphere (0 : E) 1)
    (htube : ∀ q ∈ K, ∀ t ∈ Icc 0 δ₀, naFlow θ f hcont hL t q.1 q.2.1 ∈ V)
    (hf_bd : ∀ q ∈ K, ∀ t ∈ Icc 0 δ₀, ∀ y ∈ V, ‖f (θ t q.1) y‖ ≤ M₀)
    (hf_lip_t : ∀ q ∈ K, ∀ t ∈ Icc 0 δ₀, ‖f (θ t q.1) q.2.1 - f q.1 q.2.1‖ ≤ L_t * t)
    (hf_diff : ∀ q ∈ K, ∀ t ∈ Icc 0 δ₀, ∀ y ∈ V, DifferentiableAt ℝ (f (θ t q.1)) y ∧
      ‖fderiv ℝ (f (θ t q.1)) y‖ ≤ M₁)
    (hDf_lip : ∀ q ∈ K, ∀ t ∈ Icc 0 δ₀, ∀ y ∈ V,
      ‖fderiv ℝ (f (θ t q.1)) y - fderiv ℝ (f q.1) q.2.1‖ ≤ L_Df * (t + ‖y - q.2.1‖))
    (hflow_c2 : ∀ q ∈ K, ContDiffOn ℝ 2
      (fun p : ℝ × E ↦ naFlow θ f hcont hL p.1 q.1 p.2) (Icc 0 δ₀ ×ˢ U)) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ h ∈ Ioo 0 δ, ∀ q ∈ K,
      ‖(naDiscreteBoundaryMap θ f hcont hL h r q).2 -
        (q.2 + h • naBoundaryField θ f r q.1 0 q.2)‖ ≤ C * h ^ 2 := by
  let M_J : ℝ := Real.exp (L * δ₀)
  let C₁ : ℝ := (L : ℝ) * M₀ + L_t
  let C₂ : ℝ := L_Df * (1 + M₀) * M_J + M₁ * (M₁ * M_J)
  have hC₁_nn : 0 ≤ C₁ := by positivity
  have hC₂_nn : 0 ≤ C₂ := by positivity
  let K_denom : ℝ := max (8 * (M₁ + 1)) (4 * (2 * (M₁ + 1) ^ 2 + C₂ + M₁) + 1)
  have hKd_pos : 0 < K_denom := by positivity
  let δ : ℝ := min (min δ₀ 1) (1 / K_denom)
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₀ zero_lt_one) (div_pos zero_lt_one hKd_pos)
  let C_out : ℝ := C₁ + (|r| + 1) * (10 * (2 * (M₁ + 1) ^ 2 + C₂) +
    4 * (M₁ + 2 * (M₁ + 1) ^ 2 + C₂) ^ 2 + 8 * M₁ ^ 2 + 2 * M₁)
  refine ⟨δ, hδ_pos, C_out, by positivity, fun h hh ⟨ω, x, n⟩ hq ↦ ?_⟩
  have hhδ₀ : h < δ₀ := hh.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hh1 : h < 1 := hh.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hhK : h * K_denom ≤ 1 :=
    ((lt_div_iff₀ hKd_pos).mp (hh.2.trans_le (min_le_right _ _))).le
  have hh_small : h ≤ 1 ∧ (M₁ + 1) * h ≤ 1 / 8 ∧
      (2 * (M₁ + 1) ^ 2 + C₂ + M₁) * h ≤ 1 / 4 := by
    refine ⟨hh1.le, ?_, ?_⟩
    · have h1 : h * (8 * (M₁ + 1)) ≤ 1 :=
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hh.1.le).trans hhK
      linarith [show h * (8 * (M₁ + 1)) = 8 * ((M₁ + 1) * h) by ring]
    · have h1 : h * (4 * (2 * (M₁ + 1) ^ 2 + C₂ + M₁) + 1) ≤ 1 :=
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hh.1.le).trans hhK
      linarith [hh.1, show h * (4 * (2 * (M₁ + 1) ^ 2 + C₂ + M₁) + 1) =
        4 * ((2 * (M₁ + 1) ^ 2 + C₂ + M₁) * h) + h by ring]
  obtain ⟨hxU, hn_sph⟩ := hK_U (ω, x, n) hq
  have hn_norm : ‖n‖ = 1 := mem_sphere_zero_iff_norm.mp hn_sph
  let Φ : ℝ → E → E := fun t y ↦ naFlow θ f hcont hL t ω y
  have hdist_state : ∀ s ∈ Icc 0 δ₀, ‖Φ s x - x‖ ≤ M₀ * s := fun s hs ↦ by
    have heq := naFlow_eq_add_intervalIntegral θ f hcont hL hs.1 ω x
    have hsub : Φ s x - x = ∫ τ in 0..s, f (θ τ ω) (Φ τ x) := by
      dsimp only [Φ]; rw [heq, add_sub_cancel_left]
    rw [hsub]
    calc ‖∫ τ in 0..s, f (θ τ ω) (Φ τ x)‖
        ≤ M₀ * |s - 0| := intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ by
          rw [uIoc_of_le hs.1] at hτ
          exact hf_bd (ω, x, n) hq τ ⟨hτ.1.le, hτ.2.trans hs.2⟩ _
            (htube (ω, x, n) hq τ ⟨hτ.1.le, hτ.2.trans hs.2⟩)
      _ = M₀ * s := by rw [sub_zero, abs_of_nonneg hs.1]
  have hF_x : ‖Φ h x - (x + h • f ω x)‖ ≤ C₁ * h ^ 2 := by
    have heq := naFlow_eq_add_intervalIntegral θ f hcont hL hh.1.le ω x
    have hcont_f : ContinuousOn (fun τ ↦ f (θ τ ω) (Φ τ x)) (Icc 0 h) :=
      hcont.comp_continuousOn ((θ.continuous continuous_id continuous_const).continuousOn.prodMk
        (isNAControlledTrajectoryOn_zero_naFlow θ f hcont hL hh.1.le ω x).continuousOn)
    have hint : IntervalIntegrable (fun τ ↦ f (θ τ ω) (Φ τ x)) volume 0 h :=
      ContinuousOn.intervalIntegrable (uIcc_of_le hh.1.le ▸ hcont_f)
    have hsub : Φ h x - (x + h • f ω x) = ∫ τ in 0..h, (f (θ τ ω) (Φ τ x) - f ω x) := by
      rw [intervalIntegral.integral_sub hint intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero]
      dsimp only [Φ]; rw [heq]; abel
    rw [hsub]
    calc ‖∫ τ in 0..h, (f (θ τ ω) (Φ τ x) - f ω x)‖
        ≤ (C₁ * h) * |h - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ by
            rw [uIoc_of_le hh.1.le] at hτ
            have hτδ : τ ∈ Icc 0 δ₀ := ⟨hτ.1.le, hτ.2.trans hhδ₀.le⟩
            calc ‖f (θ τ ω) (Φ τ x) - f ω x‖
                ≤ ‖f (θ τ ω) (Φ τ x) - f (θ τ ω) x‖ + ‖f (θ τ ω) x - f ω x‖ :=
                  norm_sub_le_norm_sub_add_norm_sub _ _ _
              _ ≤ (L : ℝ) * ‖Φ τ x - x‖ + L_t * τ := add_le_add
                  (by simpa [dist_eq_norm] using (hL (θ τ ω)).dist_le_mul (Φ τ x) x)
                  (hf_lip_t (ω, x, n) hq τ hτδ)
              _ ≤ (L : ℝ) * (M₀ * τ) + L_t * τ :=
                  add_le_add (mul_le_mul_of_nonneg_left (hdist_state τ hτδ) L.coe_nonneg) le_rfl
              _ = C₁ * τ := by dsimp only [C₁]; ring
              _ ≤ C₁ * h := mul_le_mul_of_nonneg_left hτ.2 hC₁_nn
      _ = C₁ * h ^ 2 := by rw [sub_zero, abs_of_nonneg hh.1.le]; ring
  let Ψ : ℝ × E → E := fun p ↦ Φ p.1 p.2
  have hΨ_on : ContDiffOn ℝ 2 Ψ (Icc 0 δ₀ ×ˢ U) := hflow_c2 (ω, x, n) hq
  have hS_uniq : UniqueDiffOn ℝ (Icc 0 δ₀ ×ˢ U) := (uniqueDiffOn_Icc hδ₀).prod hU.uniqueDiffOn
  let J : ℝ → E →L[ℝ] E := fun s ↦ fderiv ℝ (Φ s) x
  have hJ_eq_within : ∀ s ∈ Icc 0 δ₀,
      J s = (fderivWithin ℝ Ψ (Icc 0 δ₀ ×ˢ U) (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ E) :=
    fun s hs ↦ by
      have hd_w : HasFDerivWithinAt Ψ (fderivWithin ℝ Ψ (Icc 0 δ₀ ×ˢ U) (s, x))
          (Icc 0 δ₀ ×ˢ U) (s, x) :=
        (hΨ_on.differentiableOn (by norm_num) (s, x) ⟨hs, hxU⟩).hasFDerivWithinAt
      have hmaps : MapsTo (fun y ↦ (s, y)) U (Icc 0 δ₀ ×ˢ U) := fun y hy ↦ ⟨hs, hy⟩
      have hcomp := hd_w.comp x (hasFDerivAt_prodMk_right s x).hasFDerivWithinAt hmaps
      exact (hcomp.hasFDerivAt (hU.mem_nhds hxU)).fderiv
  have hJ_cont : ContinuousOn J (Icc 0 δ₀) := by
    have hcont_fw : ContinuousOn (fun s ↦ fderivWithin ℝ Ψ (Icc 0 δ₀ ×ˢ U) (s, x)) (Icc 0 δ₀) :=
      (hΨ_on.continuousOn_fderivWithin hS_uniq (by norm_num)).comp
        (continuous_id.prodMk continuous_const).continuousOn fun s hs ↦ ⟨hs, hxU⟩
    exact ((((ContinuousLinearMap.compL ℝ E (ℝ × E) E).flip
      (ContinuousLinearMap.inr ℝ ℝ E)).continuous).comp_continuousOn hcont_fw).congr
      fun s hs ↦ hJ_eq_within s hs
  have hJ0 : J 0 = .id ℝ E := by
    have hid : Φ 0 = id := funext fun y ↦ naFlow_zero θ f hcont hL ω y
    dsimp only [J]; rw [hid, fderiv_id]
  have hW_open : IsOpen (Ioo 0 δ₀ ×ˢ U) := isOpen_Ioo.prod hU
  have hΨ_c2_W : ∀ p ∈ Ioo 0 δ₀ ×ˢ U, ContDiffAt ℝ 2 Ψ p := fun p hp ↦
    (hΨ_on.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)).contDiffAt (hW_open.mem_nhds hp)
  have hΨ_ode_W : ∀ p ∈ Ioo 0 δ₀ ×ˢ U, HasDerivAt (fun t ↦ Ψ (t, p.2))
      (f (θ p.1 ω) (Ψ p)) p.1 := fun p hp ↦ by
    let g_int : ℝ → E := fun τ ↦ f (θ τ ω) (Φ τ p.2)
    have hcont_int : ContinuousOn g_int (Icc 0 δ₀) :=
      hcont.comp_continuousOn ((θ.continuous continuous_id continuous_const).continuousOn.prodMk
        (isNAControlledTrajectoryOn_zero_naFlow θ f hcont hL hδ₀.le ω p.2).continuousOn)
    have hcont_ioo : ContinuousOn g_int (Ioo 0 δ₀) := hcont_int.mono Ioo_subset_Icc_self
    have hint_p1 : IntervalIntegrable g_int volume 0 p.1 :=
      ContinuousOn.intervalIntegrable
        (hcont_int.mono (uIcc_of_le hp.1.1.le ▸ Icc_subset_Icc_right hp.1.2.le))
    have hd_int : HasDerivAt (fun t ↦ p.2 + ∫ τ in 0..t, g_int τ) (g_int p.1) p.1 := by
      simpa using (intervalIntegral.integral_hasDerivAt_right hint_p1
        (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hcont_ioo p.1 hp.1)
        (hcont_ioo.continuousAt (isOpen_Ioo.mem_nhds hp.1))).const_add p.2
    have heq_int : (fun t ↦ Ψ (t, p.2)) =ᶠ[𝓝 p.1] fun t ↦ p.2 + ∫ τ in 0..t, g_int τ := by
      filter_upwards [Ioo_mem_nhds hp.1.1 hp.1.2] with t ht
      exact naFlow_eq_add_intervalIntegral θ f hcont hL ht.1.le ω p.2
    exact hd_int.congr_of_eventuallyEq heq_int
  have hJ_d : ∀ s ∈ Ioo 0 δ₀, HasDerivAt J ((fderiv ℝ (f (θ s ω)) (Φ s x)).comp (J s)) s :=
    fun s hs ↦ hasDerivAt_fderiv_flow_of_contDiffAt (Ψ := Ψ) (g := fun t y ↦ f (θ t ω) y)
      hW_open hΨ_c2_W hΨ_ode_W ⟨hs, hxU⟩
      (hf_diff (ω, x, n) hq s ⟨hs.1.le, hs.2.le⟩ (Φ s x)
        (htube (ω, x, n) hq s ⟨hs.1.le, hs.2.le⟩)).1
  have hΦ_lip : ∀ s ∈ Icc 0 δ₀, LipschitzWith (Real.exp (L * s)).toNNReal (Φ s) := fun s hs ↦ by
    refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le, dist_eq_norm, dist_eq_norm, mul_comm]
    have hγ₁ := isNAControlledTrajectoryOn_zero_naFlow θ f hcont hL hs.1 ω y₁
    have hγ₂ := isNAControlledTrajectoryOn_zero_naFlow θ f hcont hL hs.1 ω y₂
    have hcara : ODE.IsCaratheodoryLipschitzOn (fun τ z ↦ f (θ τ ω) z) 0 s (fun _ ↦ (L : ℝ)) := by
      simpa only [add_zero] using
        isCaratheodoryLipschitzOn_na_add_control θ hcont hL ω hs.1 integrableOn_zero
    have hf₂_c : ContinuousOn (fun τ ↦ f (θ τ ω) (Φ τ y₂)) (Icc 0 s) := hcont.comp_continuousOn
      ((θ.continuous continuous_id continuous_const).continuousOn.prodMk hγ₂.continuousOn)
    have hpert := ODE.norm_sub_le_of_eq_add_intervalIntegral hcara hγ₁.continuousOn
      hγ₂.continuousOn hf₂_c.integrableOn_Icc
      (fun r hr ↦ by rw [hγ₁.apply_zero]; simpa using hγ₁.eq_add_intervalIntegral hr)
      (fun r hr ↦ by rw [hγ₂.apply_zero]; simpa using hγ₂.eq_add_intervalIntegral hr)
      s ⟨hs.1, le_rfl⟩
    simpa [Φ, sub_self, norm_zero, intervalIntegral.integral_zero, intervalIntegral.integral_const,
      smul_eq_mul, mul_comm] using hpert
  have hJ_norm : ∀ s ∈ Icc 0 δ₀, ‖J s‖ ≤ M_J := fun s hs ↦ by
    have hbd := norm_fderiv_le_of_lipschitz ℝ (hΦ_lip s hs) (x₀ := x)
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le] at hbd
    exact hbd.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 L.coe_nonneg))
  have hdf0_le : ‖fderiv ℝ (f ω) x‖ ≤ M₁ := by
    have h0V : x ∈ V := by
      simpa [Φ] using htube (ω, x, n) hq 0 ⟨le_rfl, hδ₀.le⟩
    simpa [Flow.map_zero_apply] using (hf_diff (ω, x, n) hq 0 ⟨le_rfl, hδ₀.le⟩ x h0V).2
  have hJ_lip : ∀ s ∈ Ioo 0 h, ‖J s - .id ℝ E‖ ≤ (M₁ * M_J) * s := fun s hs ↦ by
    have hs_sub : Icc 0 s ⊆ Icc 0 δ₀ := Icc_subset_Icc_right (hs.2.le.trans hhδ₀.le)
    rw [← hJ0]
    refine norm_sub_le_mul_of_hasDerivAt_Ioo hs.1 (hJ_cont.mono hs_sub) fun τ hτ ↦ ?_
    have hτ_ioo : τ ∈ Ioo 0 δ₀ := ⟨hτ.1, hτ.2.trans (hs.2.trans hhδ₀)⟩
    have hτ_icc : τ ∈ Icc 0 δ₀ := ⟨hτ_ioo.1.le, hτ_ioo.2.le⟩
    refine ⟨(fderiv ℝ (f (θ τ ω)) (Φ τ x)).comp (J τ), hJ_d τ hτ_ioo, ?_⟩
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hf_diff (ω, x, n) hq τ hτ_icc (Φ τ x) (htube (ω, x, n) hq τ hτ_icc)).2
        (hJ_norm τ hτ_icc) (norm_nonneg _) hM₁)
  have hDF_x : ‖fderiv ℝ (Φ h) x - (.id ℝ E + h • fderiv ℝ (f ω) x)‖ ≤ C₂ * h ^ 2 := by
    let g_J : ℝ → E →L[ℝ] E := fun s ↦ J s - (.id ℝ E + s • fderiv ℝ (f ω) x)
    have hg0 : g_J 0 = 0 := by simp [g_J, hJ0]
    have hg_cont : ContinuousOn g_J (Icc 0 h) :=
      (hJ_cont.mono (Icc_subset_Icc_right hhδ₀.le)).sub
        (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
    have hg_d : ∀ s ∈ Ioo 0 h, ∃ g' : E →L[ℝ] E, HasDerivAt g_J g' s ∧ ‖g'‖ ≤ C₂ * s :=
      fun s hs ↦ by
        have hs_ioo : s ∈ Ioo 0 δ₀ := ⟨hs.1, hs.2.trans hhδ₀⟩
        have hs_icc : s ∈ Icc 0 δ₀ := ⟨hs_ioo.1.le, hs_ioo.2.le⟩
        refine ⟨(fderiv ℝ (f (θ s ω)) (Φ s x)).comp (J s) - fderiv ℝ (f ω) x, ?_, ?_⟩
        · have hd2 : HasDerivAt (fun τ ↦ (.id ℝ E : E →L[ℝ] E) + τ • fderiv ℝ (f ω) x)
              (fderiv ℝ (f ω) x) s := by
            simpa using ((hasDerivAt_id s).smul_const (fderiv ℝ (f ω) x)).const_add (.id ℝ E)
          exact (hJ_d s hs_ioo).sub hd2
        · have hdf_diff : ‖fderiv ℝ (f (θ s ω)) (Φ s x) - fderiv ℝ (f ω) x‖ ≤
              L_Df * ((1 + M₀) * s) := by
            calc ‖fderiv ℝ (f (θ s ω)) (Φ s x) - fderiv ℝ (f ω) x‖
                ≤ L_Df * (s + ‖Φ s x - x‖) :=
                  hDf_lip (ω, x, n) hq s hs_icc (Φ s x) (htube (ω, x, n) hq s hs_icc)
              _ ≤ L_Df * (s + M₀ * s) :=
                  mul_le_mul_of_nonneg_left (add_le_add le_rfl (hdist_state s hs_icc)) hLDf
              _ = L_Df * ((1 + M₀) * s) := by ring
          have hsplit : (fderiv ℝ (f (θ s ω)) (Φ s x)).comp (J s) - fderiv ℝ (f ω) x =
              (fderiv ℝ (f (θ s ω)) (Φ s x) - fderiv ℝ (f ω) x).comp (J s) +
                (fderiv ℝ (f ω) x).comp (J s - .id ℝ E) := by
            ext v; simp [ContinuousLinearMap.comp_apply]
          have hterm1 : ‖(fderiv ℝ (f (θ s ω)) (Φ s x) - fderiv ℝ (f ω) x).comp (J s)‖ ≤
              (L_Df * ((1 + M₀) * s)) * M_J :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul hdf_diff (hJ_norm s hs_icc) (norm_nonneg _)
                (mul_nonneg hLDf (mul_nonneg (by positivity) hs.1.le)))
          have hterm2 : ‖(fderiv ℝ (f ω) x).comp (J s - .id ℝ E)‖ ≤ M₁ * ((M₁ * M_J) * s) :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul hdf0_le (hJ_lip s hs) (norm_nonneg _) hM₁)
          have hsum_eq : (L_Df * ((1 + M₀) * s)) * M_J + M₁ * ((M₁ * M_J) * s) = C₂ * s := by
            dsimp only [C₂]; ring
          exact (congrArg norm hsplit).trans_le
            ((norm_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq hsum_eq))
    exact norm_le_mul_sq_of_hasDerivAt_Ioo hh.1 hC₂_nn hg0 hg_cont hg_d
  rw [naDiscreteBoundaryMap_snd, naBoundaryField_zero]
  exact norm_discreteBoundaryMap_sub_step_le hn_norm hh.1 hC₁_nn hC₂_nn hM₁ hF_x hDF_x hdf0_le
    hh_small

end CompleteFiber
end NonautonomousBoundary

end Papers.arxiv_2608_02933
