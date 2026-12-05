module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renato de Paula, Helena Mouriño, Tiago Dias
   Domingues, "Parametric ROC Analysis and Optimal Cutoff Selection under Scale Mixtures of
   Skew-Normal Distributions: A Decision-Theoretic Framework with Asymptotic Inference",
   arXiv:2605.07829 (v1), https://arxiv.org/abs/2605.07829v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Papers.arxiv_2605_07829.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem

/-!
# Local Regularity of the Optimal Cutoff, Block Variance Expansion, and Stochastic Order

Formalizes the implicit-function local regularity theorem for the optimal classification cutoff
(Theorem 5.5), the two-group block gradient and Fisher-information variance expansion for the
estimating equation, and the stochastic order calculus $O_p(a_n)$ and $o_p(a_n)$ (Remark 5.11)
used in the asymptotic delta-method proof.

## Main declarations

* `Papers.arxiv_2605_07829.gradTheta`, `Papers.arxiv_2605_07829.inner_gradTheta_left`,
  `Papers.arxiv_2605_07829.hasFDerivAt_gradTheta`,
  `Papers.arxiv_2605_07829.continuousOn_deriv_c_of_contDiffOn`,
  `Papers.arxiv_2605_07829.continuousOn_gradTheta_of_contDiffOn`: Euclidean parameter gradient
  $\nabla_\theta \varphi(c, \theta)$ and joint continuity of partial derivatives on $C^1$ open
  domains.
* `Papers.arxiv_2605_07829.exists_local_regular_cutoff_branch`: Theorem 5.5 establishing a
  measurable locally $C^1$ cutoff branch $c^*(\theta)$ via the implicit function theorem on a
  connected open parameter ball, with exact uniqueness among continuous solutions, pointwise root
  uniqueness on an isolating interval, nonvanishing threshold slope, and explicit gradient formula
  $\nabla_\theta c^*(\theta) = -(\partial_c \varphi)^{-1} \nabla_\theta \varphi$.
* `Papers.arxiv_2605_07829.jointEstimatingFunction`,
  `Papers.arxiv_2605_07829.deriv_jointEstimatingFunction_c`,
  `Papers.arxiv_2605_07829.gradTheta_jointEstimatingFunction`,
  `Papers.arxiv_2605_07829.asymptoticCutoffVariance_separateGroupCovMatrix`: block decomposition
  of $\partial_c \varphi$, $\nabla_\theta \varphi$, and $V_{\mathrm{sep}}$ across independent
  groups.
* `Papers.arxiv_2605_07829.IsBigOP`, `Papers.arxiv_2605_07829.IsLittleOP`,
  `Papers.arxiv_2605_07829.IsLittleOP.isBigOP`,
  `Papers.arxiv_2605_07829.isBigOP_of_tendstoInDistribution_smul`,
  `Papers.arxiv_2605_07829.IsBigOP.mul_isLittleOP`: varying-space stochastic order predicates
  $O_p(a_n)$ and $o_p(a_n)$ and their tightness and product rules (Remark 5.11).

## Source correspondence

Anchored to `main.tex` (`arXiv:2605.07829v1`):
* `\label{thm:regularity}` and `\label{eq:gradient-cstar}`: `gradTheta`,
  `exists_local_regular_cutoff_branch`.
* `\label{rem:stochastic-order}`: `IsBigOP`, `IsLittleOP`, `IsLittleOP.isBigOP`,
  `isBigOP_of_tendstoInDistribution_smul`, `IsBigOP.smul_isLittleOP`, `IsBigOP.mul_isLittleOP`.
* `\label{prop:separate-mle}`:
  `jointEstimatingFunction`, `deriv_jointEstimatingFunction_c`,
  `gradTheta_jointEstimatingFunction`, `asymptoticCutoffVariance_separateGroupCovMatrix`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_07829

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Euclidean Parameter Gradient and Partial Derivative Regularity -/

private lemma deriv_c_eq_fderiv_uncurry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → E → ℝ} {p : ℝ × E} (hp : DifferentiableAt ℝ (Function.uncurry φ) p) :
    deriv (fun c ↦ φ c p.2) p.1 = fderiv ℝ (Function.uncurry φ) p (1, 0) := by
  rcases p with ⟨c, θ⟩
  have hinl : HasFDerivAt (fun x : ℝ ↦ (x, θ)) (ContinuousLinearMap.inl ℝ ℝ E) c :=
    (ContinuousLinearMap.id ℝ ℝ).hasFDerivAt.prodMk (hasFDerivAt_const (𝕜 := ℝ) θ c)
  exact (hp.hasFDerivAt.comp c hinl).hasDerivAt.deriv

private lemma fderiv_theta_eq_fderiv_uncurry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → E → ℝ} {p : ℝ × E} (hp : DifferentiableAt ℝ (Function.uncurry φ) p) :
    fderiv ℝ (fun t ↦ φ p.1 t) p.2 =
      (fderiv ℝ (Function.uncurry φ) p).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
  rcases p with ⟨c, θ⟩
  have hinr : HasFDerivAt (fun t : E ↦ (c, t)) (ContinuousLinearMap.inr ℝ ℝ E) θ :=
    (hasFDerivAt_const (𝕜 := ℝ) c θ).prodMk (ContinuousLinearMap.id ℝ E).hasFDerivAt
  exact (hp.hasFDerivAt.comp θ hinr).fderiv

section GradTheta

variable {ι : Type*} [Fintype ι]

/-- Euclidean parameter gradient $\nabla_\theta \varphi(c, \theta) \in \mathbb{R}^p$, dual to the
partial Fréchet derivative `fderiv ℝ (fun t ↦ φ c t) θ` with respect to the Euclidean inner
product on `EuclideanSpace ℝ ι`. -/
def gradTheta (φ : ℝ → EuclideanSpace ℝ ι → ℝ) (c : ℝ) (θ : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm (fderiv ℝ (fun t ↦ φ c t) θ)

/-- Unfolding formula for `gradTheta`. -/
theorem gradTheta_def (φ : ℝ → EuclideanSpace ℝ ι → ℝ) (c : ℝ) (θ : EuclideanSpace ℝ ι) :
    gradTheta φ c θ =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm (fderiv ℝ (fun t ↦ φ c t) θ) := by
  rfl

@[simp, grind =]
theorem inner_gradTheta_left (φ : ℝ → EuclideanSpace ℝ ι → ℝ) (c : ℝ)
    (θ v : EuclideanSpace ℝ ι) :
    ⟪gradTheta φ c θ, v⟫ = fderiv ℝ (fun t ↦ φ c t) θ v := by
  rw [gradTheta_def, InnerProductSpace.toDual_symm_apply]

@[simp, grind =]
theorem inner_gradTheta_right (φ : ℝ → EuclideanSpace ℝ ι → ℝ) (c : ℝ)
    (v θ : EuclideanSpace ℝ ι) :
    ⟪v, gradTheta φ c θ⟫ = fderiv ℝ (fun t ↦ φ c t) θ v := by
  rw [real_inner_comm, inner_gradTheta_left]

@[simp]
theorem innerSL_gradTheta (φ : ℝ → EuclideanSpace ℝ ι → ℝ) (c : ℝ) (θ : EuclideanSpace ℝ ι) :
    innerSL ℝ (gradTheta φ c θ) = fderiv ℝ (fun t ↦ φ c t) θ := by
  ext v; exact inner_gradTheta_left φ c θ v

/-- When `t ↦ φ c t` is differentiable at `θ`, its Fréchet derivative is represented by inner
product against `gradTheta φ c θ`. -/
theorem hasFDerivAt_gradTheta {φ : ℝ → EuclideanSpace ℝ ι → ℝ} {c : ℝ}
    {θ : EuclideanSpace ℝ ι} (h : DifferentiableAt ℝ (fun t ↦ φ c t) θ) :
    HasFDerivAt (fun t ↦ φ c t) (innerSL ℝ (gradTheta φ c θ)) θ := by
  rw [innerSL_gradTheta]; exact h.hasFDerivAt

/-- Uniqueness characterization of `gradTheta` from `HasFDerivAt` with `innerSL ℝ g`. -/
theorem gradTheta_eq_of_hasFDerivAt {φ : ℝ → EuclideanSpace ℝ ι → ℝ} {c : ℝ}
    {θ g : EuclideanSpace ℝ ι} (h : HasFDerivAt (fun t ↦ φ c t) (innerSL ℝ g) θ) :
    gradTheta φ c θ = g :=
  ext_inner_right ℝ fun v ↦ by rw [inner_gradTheta_left, h.fderiv]; rfl

/-- On an open set `V` where `(c, θ) ↦ φ c θ` is $C^1$, the threshold partial derivative
`(c, θ) ↦ deriv (fun x ↦ φ x θ) c` is continuous on `V`. -/
theorem continuousOn_deriv_c_of_contDiffOn {φ : ℝ → EuclideanSpace ℝ ι → ℝ}
    {V : Set (ℝ × EuclideanSpace ℝ ι)} (hV : IsOpen V)
    (hφ : ContDiffOn ℝ 1 (Function.uncurry φ) V) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ ι ↦ deriv (fun c ↦ φ c p.2) p.1) V := by
  have heval : ContinuousOn (fun p ↦ fderiv ℝ (Function.uncurry φ) p (1, 0)) V :=
    (ContinuousLinearMap.apply ℝ ℝ (1, (0 : EuclideanSpace ℝ ι))).continuous.comp_continuousOn
      (hφ.continuousOn_fderiv_of_isOpen hV le_rfl)
  exact heval.congr fun p hp ↦
    deriv_c_eq_fderiv_uncurry ((hφ.contDiffAt (hV.mem_nhds hp)).differentiableAt one_ne_zero)

/-- On an open set `V` where `(c, θ) ↦ φ c θ` is $C^1$, the Euclidean parameter gradient
`(c, θ) ↦ gradTheta φ c θ` is continuous on `V`. -/
theorem continuousOn_gradTheta_of_contDiffOn {φ : ℝ → EuclideanSpace ℝ ι → ℝ}
    {V : Set (ℝ × EuclideanSpace ℝ ι)} (hV : IsOpen V)
    (hφ : ContDiffOn ℝ 1 (Function.uncurry φ) V) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ ι ↦ gradTheta φ p.1 p.2) V := by
  let toGrad : (ℝ × EuclideanSpace ℝ ι →L[ℝ] ℝ) → EuclideanSpace ℝ ι := fun L ↦
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm
      (L.comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ ι)))
  have htoGrad : Continuous toGrad :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.continuous.comp
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ ι) (ℝ × EuclideanSpace ℝ ι) ℝ).flip
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ ι))).continuous
  refine (htoGrad.comp_continuousOn (hφ.continuousOn_fderiv_of_isOpen hV le_rfl)).congr
    fun p hp ↦ ?_
  have hdiff := (hφ.contDiffAt (hV.mem_nhds hp)).differentiableAt one_ne_zero
  simp only [Function.comp_def, toGrad, gradTheta_def, fderiv_theta_eq_fderiv_uncurry hdiff]

end GradTheta

/-! ### 2. Local Regularity of the Optimal Cutoff (Theorem 5.5) -/

section LocalRegularity

private lemma isInvertible_real_clm_of_apply_one_ne_zero {A : ℝ →L[ℝ] ℝ} (hA : A 1 ≠ 0) :
    A.IsInvertible := by
  refine ContinuousLinearMap.IsInvertible.of_inverse
    (g := (A 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ) ?_ ?_ <;>
    (ext; simp [smul_apply, smul_eq_mul, inv_mul_cancel₀ hA])

/-- **Theorem 5.5 (Local regularity of the optimal cutoff)**: if `c₀ ∈ (a, b)` and `θStar ∈ Θ`
satisfy `φ c₀ θStar = 0`, `(c, θ) ↦ φ c θ` is $C^1$ on an open neighborhood `V` of `(c₀, θStar)`,
and `deriv (fun c ↦ φ c θStar) c₀ ≠ 0`, then there exist a connected open neighborhood `U ⊆ Θ` of
`θStar`, an open isolating interval `W₀ ⊆ (a, b)` containing `c₀`, and a Borel-measurable function
`cStar : EuclideanSpace ℝ ι → ℝ` taking values in `(a, b)` everywhere (and in `W₀` on `U`) that is
$C^1$ on `U`, solves `φ (cStar θ) θ = 0` on `U` with `cStar θStar = c₀`, is uniquely determined on
`U` among all continuous solutions, isolates roots in `W₀`, has nonvanishing threshold slope on
`U`, and satisfies the implicit gradient formula
$\nabla_\theta c^*(\theta) = -(\partial_c \varphi(c^*(\theta), \theta))^{-1}
\nabla_\theta \varphi(c^*(\theta), \theta)$. -/
theorem exists_local_regular_cutoff_branch {ι : Type*} [Fintype ι]
    {a b c₀ : ℝ} {Θ : Set (EuclideanSpace ℝ ι)} {θStar : EuclideanSpace ℝ ι}
    {V : Set (ℝ × EuclideanSpace ℝ ι)} {φ : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hc₀ : c₀ ∈ Ioo a b) (hΘ : IsOpen Θ) (hθStar : θStar ∈ Θ)
    (hV : IsOpen V) (hmemV : (c₀, θStar) ∈ V)
    (hφ_zero : φ c₀ θStar = 0)
    (hφ_smooth : ContDiffOn ℝ 1 (Function.uncurry φ) V)
    (hφ_slope : deriv (fun c ↦ φ c θStar) c₀ ≠ 0) :
    ∃ (U : Set (EuclideanSpace ℝ ι)) (W₀ : Set ℝ) (cStar : EuclideanSpace ℝ ι → ℝ),
      IsOpen U ∧ U ⊆ Θ ∧ θStar ∈ U ∧
      IsOpen W₀ ∧ W₀ ⊆ Ioo a b ∧ c₀ ∈ W₀ ∧
      Measurable cStar ∧ ContDiffOn ℝ 1 cStar U ∧
      (∀ θ, cStar θ ∈ Ioo a b) ∧ (∀ θ ∈ U, cStar θ ∈ W₀) ∧
      (∀ θ ∈ U, φ (cStar θ) θ = 0) ∧ cStar θStar = c₀ ∧
      (∀ g : EuclideanSpace ℝ ι → ℝ, ContinuousOn g U → MapsTo g U (Ioo a b) →
        (∀ θ ∈ U, φ (g θ) θ = 0) → g θStar = c₀ → EqOn g cStar U) ∧
      (∀ θ ∈ U, ∀ c ∈ W₀, φ c θ = 0 ↔ c = cStar θ) ∧
      (∀ θ ∈ U, deriv (fun c ↦ φ c θ) (cStar θ) ≠ 0) ∧
      (∀ θ ∈ U, HasFDerivAt cStar
        (innerSL ℝ (-(deriv (fun c ↦ φ c θ) (cStar θ))⁻¹ • gradTheta φ (cStar θ) θ)) θ) ∧
      (∀ θ ∈ U, gradTheta (fun _ t ↦ cStar t) 0 θ =
        -(deriv (fun c ↦ φ c θ) (cStar θ))⁻¹ • gradTheta φ (cStar θ) θ) := by
  let F : EuclideanSpace ℝ ι × ℝ → ℝ := fun q ↦ φ q.2 q.1
  let S : Set (EuclideanSpace ℝ ι × ℝ) := Prod.swap ⁻¹' V
  have hS_open : IsOpen S := hV.preimage continuous_swap
  let u₀ : EuclideanSpace ℝ ι × ℝ := (θStar, c₀)
  have hu₀ : u₀ ∈ S := hmemV
  have hF_smooth : ContDiffOn ℝ 1 F S :=
    hφ_smooth.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun _ hq ↦ hq
  have hFu₀ : ContDiffAt ℝ 1 F u₀ := hF_smooth.contDiffAt (hS_open.mem_nhds hu₀)
  have hn : (1 : WithTop ℕ∞) ≠ 0 := one_ne_zero
  have hi : (fderiv ℝ F u₀ ∘L ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ ι) ℝ).IsInvertible := by
    apply isInvertible_real_clm_of_apply_one_ne_zero
    have hinr : HasFDerivAt (fun c : ℝ ↦ (θStar, c))
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ ι) ℝ) c₀ :=
      (hasFDerivAt_const (𝕜 := ℝ) θStar c₀).prodMk ((ContinuousLinearMap.id ℝ ℝ).hasFDerivAt)
    have hcomp := (hFu₀.differentiableAt hn).hasFDerivAt.comp c₀ hinr
    exact hcomp.hasDerivAt.deriv ▸ hφ_slope
  let cTilde : EuclideanSpace ℝ ι → ℝ := hFu₀.implicitFunction hn hi
  obtain ⟨U₁, hU₁_open, hθU₁, hcTilde_smooth⟩ :=
    hF_smooth.exists_isOpen_contDiffOn_implicitFunction hS_open hu₀ hn hi
  have hcTilde_self : cTilde θStar = c₀ := hFu₀.implicitFunction_apply_self hn hi
  have hev_iff : ∀ᶠ q in 𝓝 u₀, F q = F u₀ ↔ cTilde q.1 = q.2 :=
    hFu₀.eventually_apply_eq_iff_implicitFunction hn hi
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hev_iff
  obtain ⟨p₁, hp₁, p₂, hp₂, hp_iff⟩ := hev_iff
  obtain ⟨ε₁, hε₁_pos, hε₁_sub⟩ := Metric.mem_nhds_iff.mp hp₂
  let ε₀ : ℝ := min (ε₁ / 2) (min ((c₀ - a) / 2) ((b - c₀) / 2))
  have hε₀_pos : 0 < ε₀ :=
    lt_min (half_pos hε₁_pos) (lt_min (half_pos (sub_pos.mpr hc₀.1)) (half_pos (sub_pos.mpr hc₀.2)))
  let W₀ : Set ℝ := Ioo (c₀ - ε₀) (c₀ + ε₀)
  have hW₀_open : IsOpen W₀ := isOpen_Ioo
  have hc₀_W₀ : c₀ ∈ W₀ := ⟨by linarith, by linarith⟩
  have hW₀_Ioo : W₀ ⊆ Ioo a b := by
    rintro c ⟨hc_lo, hc_hi⟩
    have hle₁ : ε₀ ≤ (c₀ - a) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hle₂ : ε₀ ≤ (b - c₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith [hc₀.1], by linarith [hc₀.2]⟩
  have hW₀_p₂ : W₀ ⊆ {c | p₂ c} := fun c hc ↦ hε₁_sub <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hle : ε₀ ≤ ε₁ / 2 := min_le_left _ _
    exact ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have hcTilde_contAt : ContinuousAt cTilde θStar :=
    (hcTilde_smooth.contDiffAt (hU₁_open.mem_nhds hθU₁)).continuousAt
  have hpair_contAt : ContinuousAt (fun θ ↦ (cTilde θ, θ)) θStar :=
    hcTilde_contAt.prodMk continuousAt_id
  have hslope_contAt : ContinuousAt (fun θ ↦ deriv (fun c ↦ φ c θ) (cTilde θ)) θStar :=
    ((continuousOn_deriv_c_of_contDiffOn hV hφ_smooth).continuousAt
      (hV.mem_nhds (by simpa only [hcTilde_self] using hmemV))).comp hpair_contAt
  have hev_ball : ∀ᶠ θ in 𝓝 θStar,
      θ ∈ Θ ∧ θ ∈ U₁ ∧ p₁ θ ∧ cTilde θ ∈ W₀ ∧ (cTilde θ, θ) ∈ V ∧
        deriv (fun c ↦ φ c θ) (cTilde θ) ≠ 0 :=
    Filter.Eventually.and (hΘ.mem_nhds hθStar) <|
      Filter.Eventually.and (hU₁_open.mem_nhds hθU₁) <| hp₁.and <|
      (hcTilde_contAt.eventually
        (hW₀_open.mem_nhds (by simpa only [hcTilde_self] using hc₀_W₀))).and <|
      (hpair_contAt.eventually
        (hV.mem_nhds (by simpa only [hcTilde_self] using hmemV))).and <|
      hslope_contAt.eventually_ne (by simpa only [hcTilde_self] using hφ_slope)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev_ball
  let U : Set (EuclideanSpace ℝ ι) := Metric.ball θStar δ
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hθU : θStar ∈ U := Metric.mem_ball_self hδ_pos
  classical
  let cStar : EuclideanSpace ℝ ι → ℝ := U.piecewise cTilde (fun _ ↦ c₀)
  have hcStar_eqOn : EqOn cStar cTilde U := Set.piecewise_eqOn U cTilde (fun _ ↦ c₀)
  have hcStar_smooth : ContDiffOn ℝ 1 cStar U :=
    (hcTilde_smooth.mono fun θ hθ ↦ (hδ hθ).2.1).congr hcStar_eqOn
  have hcStar_meas : Measurable cStar :=
    (hcTilde_smooth.mono fun θ hθ ↦ (hδ hθ).2.1).continuousOn.measurable_piecewise
      continuousOn_const hU_open.measurableSet
  have hcStar_W₀ : ∀ θ ∈ U, cStar θ ∈ W₀ := fun θ hθ ↦ hcStar_eqOn hθ ▸ (hδ hθ).2.2.2.1
  have hcStar_Ioo : ∀ θ, cStar θ ∈ Ioo a b := fun θ ↦ by
    by_cases hθ : θ ∈ U
    · exact hW₀_Ioo (hcStar_W₀ θ hθ)
    · simp only [cStar, Set.piecewise_eq_of_notMem _ _ _ hθ, hc₀]
  have hroot_iff : ∀ θ ∈ U, ∀ c ∈ W₀, φ c θ = 0 ↔ c = cStar θ := by
    intro θ hθ c hc
    have hiff := hp_iff (hδ hθ).2.2.1 (hW₀_p₂ hc)
    simp only [F, u₀, hφ_zero] at hiff
    exact hcStar_eqOn hθ ▸ hiff.trans eq_comm
  have hcStar_zero : ∀ θ ∈ U, φ (cStar θ) θ = 0 := fun θ hθ ↦
    (hroot_iff θ hθ (cStar θ) (hcStar_W₀ θ hθ)).mpr rfl
  have hcStar_self : cStar θStar = c₀ := (hcStar_eqOn hθU).trans hcTilde_self
  have hcStar_slope : ∀ θ ∈ U, deriv (fun c ↦ φ c θ) (cStar θ) ≠ 0 := fun θ hθ ↦
    hcStar_eqOn hθ ▸ (hδ hθ).2.2.2.2.2
  have hcStar_unique : ∀ g : EuclideanSpace ℝ ι → ℝ, ContinuousOn g U → MapsTo g U (Ioo a b) →
      (∀ θ ∈ U, φ (g θ) θ = 0) → g θStar = c₀ → EqOn g cStar U := by
    intro g hg_cont _hg_maps hg_zero hg_self
    let uSet : Set (EuclideanSpace ℝ ι) := {θ ∈ U | g θ = cStar θ}
    let vSet : Set (EuclideanSpace ℝ ι) := {θ ∈ U | g θ ≠ cStar θ}
    have huSet_eq : uSet = U ∩ g ⁻¹' W₀ := by
      ext θ
      simp only [uSet, mem_ofPred_eq, mem_inter_iff, mem_preimage]
      exact ⟨fun ⟨hθ, heq⟩ ↦ ⟨hθ, heq.symm ▸ hcStar_W₀ θ hθ⟩,
        fun ⟨hθ, hgW⟩ ↦ ⟨hθ, (hroot_iff θ hθ (g θ) hgW).mp (hg_zero θ hθ)⟩⟩
    have hu_open : IsOpen uSet := huSet_eq ▸ hg_cont.isOpen_inter_preimage hU_open hW₀_open
    have hvSet_eq : vSet = U ∩ (fun θ ↦ g θ - cStar θ) ⁻¹' ({0} : Set ℝ)ᶜ := by
      ext θ
      simp only [vSet, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_compl_iff,
        mem_singleton_iff, sub_ne_zero]
    have hv_open : IsOpen vSet :=
      hvSet_eq ▸ (hg_cont.sub hcStar_smooth.continuousOn).isOpen_inter_preimage
        hU_open isOpen_compl_singleton
    intro θ hθ
    by_contra hne
    have hcov : U ⊆ uSet ∪ vSet := fun t ht ↦
      if h : g t = cStar t then Or.inl ⟨ht, h⟩ else Or.inr ⟨ht, h⟩
    obtain ⟨z, _, ⟨_, hz_eq⟩, ⟨_, hz_ne⟩⟩ :=
      (convex_ball θStar δ).isPreconnected uSet vSet hu_open hv_open hcov
        ⟨θStar, hθU, hθU, hg_self.trans hcStar_self.symm⟩ ⟨θ, hθ, hθ, hne⟩
    exact hz_ne hz_eq
  have hcStar_fderiv : ∀ θ ∈ U, HasFDerivAt cStar
      (innerSL ℝ (-(deriv (fun c ↦ φ c θ) (cStar θ))⁻¹ • gradTheta φ (cStar θ) θ)) θ := by
    intro θ hθ
    have hcStar_diff : DifferentiableAt ℝ cStar θ :=
      (hcStar_smooth.contDiffAt (hU_open.mem_nhds hθ)).differentiableAt one_ne_zero
    have hmemV_θ : (cStar θ, θ) ∈ V := hcStar_eqOn hθ ▸ (hδ hθ).2.2.2.2.1
    have hφ_diff : DifferentiableAt ℝ (Function.uncurry φ) (cStar θ, θ) :=
      (hφ_smooth.contDiffAt (hV.mem_nhds hmemV_θ)).differentiableAt one_ne_zero
    let L := fderiv ℝ (Function.uncurry φ) (cStar θ, θ)
    have hchain : HasFDerivAt (fun t ↦ φ (cStar t) t)
        (L.comp ((fderiv ℝ cStar θ).prod (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)))) θ :=
      HasFDerivAt.comp (f := fun t ↦ (cStar t, t)) θ hφ_diff.hasFDerivAt
        (hcStar_diff.hasFDerivAt.prodMk
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)).hasFDerivAt)
    have hzero_fderiv : HasFDerivAt (fun t ↦ φ (cStar t) t) 0 θ :=
      (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) θ).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hU_open.mem_nhds hθ) fun t ht ↦ hcStar_zero t ht)
    have hL_zero := hchain.unique hzero_fderiv
    have hslope_eq : deriv (fun c ↦ φ c θ) (cStar θ) = L (1, 0) :=
      deriv_c_eq_fderiv_uncurry hφ_diff
    have hgrad_eq : ∀ v : EuclideanSpace ℝ ι, ⟪gradTheta φ (cStar θ) θ, v⟫ = L (0, v) := fun v ↦ by
      rw [inner_gradTheta_left, fderiv_theta_eq_fderiv_uncurry hφ_diff]; rfl
    have hfderiv_eq : fderiv ℝ cStar θ =
        innerSL ℝ (-(deriv (fun c ↦ φ c θ) (cStar θ))⁻¹ • gradTheta φ (cStar θ) θ) := by
      ext v
      have hv0 : L (fderiv ℝ cStar θ v, v) = 0 := by
        simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.id_apply, zero_apply] using DFunLike.congr_fun hL_zero v
      have hsplit : (fderiv ℝ cStar θ v, v) =
          fderiv ℝ cStar θ v • ((1 : ℝ), (0 : EuclideanSpace ℝ ι)) + (0, v) := by ext <;> simp
      rw [hsplit, map_add, map_smul, smul_eq_mul, ← hslope_eq, ← hgrad_eq v] at hv0
      have hsl := hcStar_slope θ hθ
      simp only [innerSL_apply_apply, inner_smul_left, RCLike.conj_to_real]
      apply mul_right_cancel₀ hsl
      have hv1 : fderiv ℝ cStar θ v * deriv (fun c ↦ φ c θ) (cStar θ) =
          -⟪gradTheta φ (cStar θ) θ, v⟫ := by linarith
      rw [hv1]
      field_simp [hsl]
    exact hfderiv_eq ▸ hcStar_diff.hasFDerivAt
  refine ⟨U, W₀, cStar, hU_open, fun θ hθ ↦ (hδ hθ).1, hθU, hW₀_open, hW₀_Ioo, hc₀_W₀,
    hcStar_meas, hcStar_smooth, hcStar_Ioo, hcStar_W₀, hcStar_zero, hcStar_self, hcStar_unique,
    hroot_iff, hcStar_slope, hcStar_fderiv,
    fun θ hθ ↦ gradTheta_eq_of_hasFDerivAt (hcStar_fderiv θ hθ)⟩

end LocalRegularity

/-! ### 3. Joint Estimating Function and Block Variance Decomposition -/

section BlockVariance

variable {ι₀ ι₁ : Type*} [Fintype ι₀] [Fintype ι₁]

/-- Joint parametric estimating function
$\varphi(c, \theta) = \lambda_1 \pi_1 f_1(c; \theta_1) - \lambda_0 \pi_0 f_0(c; \theta_0)$
defined on `ℝ` and the concatenated parameter space `EuclideanSpace ℝ (ι₀ ⊕ ι₁)`. -/
def jointEstimatingFunction (lam₀ lam₁ π₀ π₁ : ℝ)
    (f₀ : ℝ → EuclideanSpace ℝ ι₀ → ℝ) (f₁ : ℝ → EuclideanSpace ℝ ι₁ → ℝ)
    (c : ℝ) (θ : EuclideanSpace ℝ (ι₀ ⊕ ι₁)) : ℝ :=
  estimatingFunction lam₀ lam₁ π₀ π₁
    (fun x ↦ f₀ x (projGroup0 θ)) (fun x ↦ f₁ x (projGroup1 θ)) c

/-- Unfolding formula for `jointEstimatingFunction`. -/
theorem jointEstimatingFunction_def (lam₀ lam₁ π₀ π₁ : ℝ)
    (f₀ : ℝ → EuclideanSpace ℝ ι₀ → ℝ) (f₁ : ℝ → EuclideanSpace ℝ ι₁ → ℝ)
    (c : ℝ) (θ : EuclideanSpace ℝ (ι₀ ⊕ ι₁)) :
    jointEstimatingFunction lam₀ lam₁ π₀ π₁ f₀ f₁ c θ =
      estimatingFunction lam₀ lam₁ π₀ π₁
        (fun x ↦ f₀ x (projGroup0 θ)) (fun x ↦ f₁ x (projGroup1 θ)) c := by
  rfl

@[simp, grind =]
theorem jointEstimatingFunction_apply (lam₀ lam₁ π₀ π₁ : ℝ)
    (f₀ : ℝ → EuclideanSpace ℝ ι₀ → ℝ) (f₁ : ℝ → EuclideanSpace ℝ ι₁ → ℝ)
    (c : ℝ) (θ : EuclideanSpace ℝ (ι₀ ⊕ ι₁)) :
    jointEstimatingFunction lam₀ lam₁ π₀ π₁ f₀ f₁ c θ =
      lam₁ * π₁ * f₁ c (projGroup1 θ) - lam₀ * π₀ * f₀ c (projGroup0 θ) := by
  rw [jointEstimatingFunction_def, estimatingFunction_apply]

/-- Threshold partial derivative of `jointEstimatingFunction`:
$\partial_c \varphi(c, \theta) = \lambda_1 \pi_1 \partial_c f_1(c; \theta_1) -
\lambda_0 \pi_0 \partial_c f_0(c; \theta_0)$. -/
theorem deriv_jointEstimatingFunction_c (lam₀ lam₁ π₀ π₁ : ℝ)
    {f₀ : ℝ → EuclideanSpace ℝ ι₀ → ℝ} {f₁ : ℝ → EuclideanSpace ℝ ι₁ → ℝ}
    {c : ℝ} {θ : EuclideanSpace ℝ (ι₀ ⊕ ι₁)}
    (h₀ : DifferentiableAt ℝ (fun x ↦ f₀ x (projGroup0 θ)) c)
    (h₁ : DifferentiableAt ℝ (fun x ↦ f₁ x (projGroup1 θ)) c) :
    deriv (fun x ↦ jointEstimatingFunction lam₀ lam₁ π₀ π₁ f₀ f₁ x θ) c =
      lam₁ * π₁ * deriv (fun x ↦ f₁ x (projGroup1 θ)) c -
        lam₀ * π₀ * deriv (fun x ↦ f₀ x (projGroup0 θ)) c := by
  have hfun : (fun x ↦ jointEstimatingFunction lam₀ lam₁ π₀ π₁ f₀ f₁ x θ) =
      ((fun x ↦ lam₁ * π₁ * f₁ x (projGroup1 θ)) -
        fun x ↦ lam₀ * π₀ * f₀ x (projGroup0 θ)) := by
    ext x; exact jointEstimatingFunction_apply lam₀ lam₁ π₀ π₁ f₀ f₁ x θ
  rw [hfun]
  exact ((h₁.hasDerivAt.const_mul (lam₁ * π₁)).sub (h₀.hasDerivAt.const_mul (lam₀ * π₀))).deriv

/-- Block Euclidean parameter gradient of `jointEstimatingFunction`:
$\nabla_\theta \varphi(c, \theta) =
(-\lambda_0 \pi_0 \nabla_{\theta_0} f_0(c; \theta_0)^\top,\,
\lambda_1 \pi_1 \nabla_{\theta_1} f_1(c; \theta_1)^\top)^\top$. -/
theorem gradTheta_jointEstimatingFunction (lam₀ lam₁ π₀ π₁ : ℝ)
    {f₀ : ℝ → EuclideanSpace ℝ ι₀ → ℝ} {f₁ : ℝ → EuclideanSpace ℝ ι₁ → ℝ}
    {c : ℝ} {θ : EuclideanSpace ℝ (ι₀ ⊕ ι₁)}
    (h₀ : DifferentiableAt ℝ (f₀ c) (projGroup0 θ))
    (h₁ : DifferentiableAt ℝ (f₁ c) (projGroup1 θ)) :
    gradTheta (jointEstimatingFunction lam₀ lam₁ π₀ π₁ f₀ f₁) c θ =
      joinParams (-(lam₀ * π₀) • gradTheta f₀ c (projGroup0 θ))
        ((lam₁ * π₁) • gradTheta f₁ c (projGroup1 θ)) := by
  apply gradTheta_eq_of_hasFDerivAt
  have hd₀ := (hasFDerivAt_gradTheta h₀).comp θ projGroup0.hasFDerivAt
  have hd₁ := (hasFDerivAt_gradTheta h₁).comp θ projGroup1.hasFDerivAt
  have hd := (hd₁.const_mul (lam₁ * π₁)).sub (hd₀.const_mul (lam₀ * π₀))
  have hfun : jointEstimatingFunction lam₀ lam₁ π₀ π₁ f₀ f₁ c =
      ((fun t ↦ lam₁ * π₁ * f₁ c (projGroup1 t)) -
        fun t ↦ lam₀ * π₀ * f₀ c (projGroup0 t)) := by
    ext t; exact jointEstimatingFunction_apply lam₀ lam₁ π₀ π₁ f₀ f₁ c t
  rw [hfun]
  refine hd.congr_fderiv ?_
  ext v
  conv_rhs => rw [innerSL_apply_apply, ← joinParams_proj v, inner_joinParams]
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, smul_eq_mul, inner_smul_left, RCLike.conj_to_real]
  ring

/-- Quadratic form of `separateGroupCovMatrix` on a concatenated vector `joinParams u₀ u₁` splits
additively across the two independent group blocks. -/
theorem dotProduct_separateGroupCovMatrix_joinParams [DecidableEq ι₀] [DecidableEq ι₁]
    (η₀ η₁ : ℝ) (I₀ : Matrix ι₀ ι₀ ℝ) (I₁ : Matrix ι₁ ι₁ ℝ)
    (u₀ : EuclideanSpace ℝ ι₀) (u₁ : EuclideanSpace ℝ ι₁) :
    (joinParams u₀ u₁).ofLp ⬝ᵥ
        (separateGroupCovMatrix η₀ η₁ I₀ I₁).mulVec (joinParams u₀ u₁).ofLp =
      u₀.ofLp ⬝ᵥ (η₀⁻¹ • I₀⁻¹).mulVec u₀.ofLp +
        u₁.ofLp ⬝ᵥ (η₁⁻¹ • I₁⁻¹).mulVec u₁.ofLp := by
  rw [joinParams_def, separateGroupCovMatrix_def]
  simp only [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add,
    Sum.elim_comp_inl, Sum.elim_comp_inr]
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

/-- Algebraic expansion of `asymptoticCutoffVariance` for `separateGroupCovMatrix` on block
gradient vectors. -/
theorem asymptoticCutoffVariance_separateGroupCovMatrix_joinParams
    [DecidableEq ι₀] [DecidableEq ι₁]
    (lam₀ lam₁ π₀ π₁ η₀ η₁ : ℝ) (I₀ : Matrix ι₀ ι₀ ℝ) (I₁ : Matrix ι₁ ι₁ ℝ)
    (g₀ : EuclideanSpace ℝ ι₀) (g₁ : EuclideanSpace ℝ ι₁) (slopePhi : ℝ) :
    asymptoticCutoffVariance
        (joinParams (-(lam₀ * π₀) • g₀) ((lam₁ * π₁) • g₁))
        (separateGroupCovMatrix η₀ η₁ I₀ I₁) slopePhi =
      (lam₀ ^ 2 * π₀ ^ 2 * (g₀.ofLp ⬝ᵥ (η₀⁻¹ • I₀⁻¹).mulVec g₀.ofLp)) / slopePhi ^ 2 +
        (lam₁ ^ 2 * π₁ ^ 2 * (g₁.ofLp ⬝ᵥ (η₁⁻¹ • I₁⁻¹).mulVec g₁.ofLp)) / slopePhi ^ 2 := by
  rw [asymptoticCutoffVariance_apply, dotProduct_separateGroupCovMatrix_joinParams, add_div]
  simp only [ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- **Separate-group asymptotic cutoff variance expansion** (`\eqref{eq:v-sep}` =
`\eqref{eq:v-sep-expanded}`): under independent separate-group fits with covariance
`separateGroupCovMatrix η₀ η₁ I₀ I₁`, the delta-method variance of `jointEstimatingFunction`
splits into the sum of the group-`0` and group-`1` inverse-Fisher quadratic contributions. -/
theorem asymptoticCutoffVariance_separateGroupCovMatrix [DecidableEq ι₀] [DecidableEq ι₁]
    (lam₀ lam₁ π₀ π₁ η₀ η₁ : ℝ) (I₀ : Matrix ι₀ ι₀ ℝ) (I₁ : Matrix ι₁ ι₁ ℝ)
    {f₀ : ℝ → EuclideanSpace ℝ ι₀ → ℝ} {f₁ : ℝ → EuclideanSpace ℝ ι₁ → ℝ}
    {c : ℝ} {θ : EuclideanSpace ℝ (ι₀ ⊕ ι₁)}
    (h₀_c : DifferentiableAt ℝ (fun x ↦ f₀ x (projGroup0 θ)) c)
    (h₁_c : DifferentiableAt ℝ (fun x ↦ f₁ x (projGroup1 θ)) c)
    (h₀_θ : DifferentiableAt ℝ (f₀ c) (projGroup0 θ))
    (h₁_θ : DifferentiableAt ℝ (f₁ c) (projGroup1 θ)) :
    asymptoticCutoffVariance
        (gradTheta (jointEstimatingFunction lam₀ lam₁ π₀ π₁ f₀ f₁) c θ)
        (separateGroupCovMatrix η₀ η₁ I₀ I₁)
        (deriv (fun x ↦ jointEstimatingFunction lam₀ lam₁ π₀ π₁ f₀ f₁ x θ) c) =
      (lam₀ ^ 2 * π₀ ^ 2 *
          ((gradTheta f₀ c (projGroup0 θ)).ofLp ⬝ᵥ
            (η₀⁻¹ • I₀⁻¹).mulVec (gradTheta f₀ c (projGroup0 θ)).ofLp)) /
        (lam₁ * π₁ * deriv (fun x ↦ f₁ x (projGroup1 θ)) c -
          lam₀ * π₀ * deriv (fun x ↦ f₀ x (projGroup0 θ)) c) ^ 2 +
      (lam₁ ^ 2 * π₁ ^ 2 *
          ((gradTheta f₁ c (projGroup1 θ)).ofLp ⬝ᵥ
            (η₁⁻¹ • I₁⁻¹).mulVec (gradTheta f₁ c (projGroup1 θ)).ofLp)) /
        (lam₁ * π₁ * deriv (fun x ↦ f₁ x (projGroup1 θ)) c -
          lam₀ * π₀ * deriv (fun x ↦ f₀ x (projGroup0 θ)) c) ^ 2 := by
  rw [gradTheta_jointEstimatingFunction lam₀ lam₁ π₀ π₁ h₀_θ h₁_θ,
    deriv_jointEstimatingFunction_c lam₀ lam₁ π₀ π₁ h₀_c h₁_c,
    asymptoticCutoffVariance_separateGroupCovMatrix_joinParams]

end BlockVariance

/-! ### 4. Stochastic Order Notation $O_p(a_n)$ and $o_p(a_n)$ (Remark 5.11) -/

section StochasticOrder

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- Stochastic boundedness $X_n = O_p(a_n)$ across a sequence of probability spaces `(Ω n, P n)`:
for every `ε > 0`, there exist `M > 0` and `N : ℕ` such that for all `n ≥ N`,
`(P n).real {ω | M < ‖X n ω‖ / a n} < ε`. -/
def IsBigOP {E : Type*} [SeminormedAddCommGroup E]
    (P : (n : ℕ) → Measure (Ω n)) (X : (n : ℕ) → Ω n → E) (a : ℕ → ℝ) : Prop :=
  ∀ ε > 0, ∃ M > 0, ∃ N : ℕ, ∀ n ≥ N, (P n).real {ω | M < ‖X n ω‖ / a n} < ε

/-- Unfolding formula for `IsBigOP`. -/
theorem isBigOP_def {E : Type*} [SeminormedAddCommGroup E]
    (P : (n : ℕ) → Measure (Ω n)) (X : (n : ℕ) → Ω n → E) (a : ℕ → ℝ) :
    IsBigOP P X a =
      (∀ ε > 0, ∃ M > 0, ∃ N : ℕ, ∀ n ≥ N, (P n).real {ω | M < ‖X n ω‖ / a n} < ε) := by rfl

/-- Logical equivalence for `IsBigOP`. -/
theorem isBigOP_iff {E : Type*} [SeminormedAddCommGroup E]
    {P : (n : ℕ) → Measure (Ω n)} {X : (n : ℕ) → Ω n → E} {a : ℕ → ℝ} :
    IsBigOP P X a ↔
      ∀ ε > 0, ∃ M > 0, ∃ N : ℕ, ∀ n ≥ N, (P n).real {ω | M < ‖X n ω‖ / a n} < ε := by rfl

/-- Convergence to zero in probability at rate $a_n$, written $X_n = o_p(a_n)$:
for every `δ > 0`, `(P n).real {ω | δ ≤ ‖X n ω‖ / a n} → 0` as `n → ∞`. -/
def IsLittleOP {E : Type*} [SeminormedAddCommGroup E]
    (P : (n : ℕ) → Measure (Ω n)) (X : (n : ℕ) → Ω n → E) (a : ℕ → ℝ) : Prop :=
  ∀ δ > 0, Tendsto (fun n ↦ (P n).real {ω | δ ≤ ‖X n ω‖ / a n}) atTop (𝓝 0)

/-- Unfolding formula for `IsLittleOP`. -/
theorem isLittleOP_def {E : Type*} [SeminormedAddCommGroup E]
    (P : (n : ℕ) → Measure (Ω n)) (X : (n : ℕ) → Ω n → E) (a : ℕ → ℝ) :
    IsLittleOP P X a =
      (∀ δ > 0, Tendsto (fun n ↦ (P n).real {ω | δ ≤ ‖X n ω‖ / a n}) atTop (𝓝 0)) := by rfl

/-- Logical equivalence for `IsLittleOP`. -/
theorem isLittleOP_iff {E : Type*} [SeminormedAddCommGroup E]
    {P : (n : ℕ) → Measure (Ω n)} {X : (n : ℕ) → Ω n → E} {a : ℕ → ℝ} :
    IsLittleOP P X a ↔
      ∀ δ > 0, Tendsto (fun n ↦ (P n).real {ω | δ ≤ ‖X n ω‖ / a n}) atTop (𝓝 0) := by rfl

@[simp]
theorem isBigOP_norm_iff {E : Type*} [SeminormedAddCommGroup E]
    {P : (n : ℕ) → Measure (Ω n)} {X : (n : ℕ) → Ω n → E} {a : ℕ → ℝ} :
    IsBigOP P (fun n ω ↦ ‖X n ω‖) a ↔ IsBigOP P X a := by
  simp only [isBigOP_iff, norm_norm]

@[simp]
theorem isLittleOP_norm_iff {E : Type*} [SeminormedAddCommGroup E]
    {P : (n : ℕ) → Measure (Ω n)} {X : (n : ℕ) → Ω n → E} {a : ℕ → ℝ} :
    IsLittleOP P (fun n ω ↦ ‖X n ω‖) a ↔ IsLittleOP P X a := by
  simp only [isLittleOP_iff, norm_norm]

/-- **Remark 5.11**: $X_n = o_p(a_n)$ implies $X_n = O_p(a_n)$. -/
theorem IsLittleOP.isBigOP {E : Type*} [SeminormedAddCommGroup E]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : (n : ℕ) → Ω n → E} {a : ℕ → ℝ} (h : IsLittleOP P X a) :
    IsBigOP P X a := by
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((h 1 zero_lt_one).eventually (gt_mem_nhds hε))
  refine ⟨1, zero_lt_one, N, fun n hn ↦ ?_⟩
  have hsub : {ω : Ω n | 1 < ‖X n ω‖ / a n} ⊆ {ω : Ω n | 1 ≤ ‖X n ω‖ / a n} :=
    fun _ (hlt : 1 < ‖X n _‖ / a n) ↦ le_of_lt hlt
  exact (measureReal_mono hsub).trans_lt (hN n hn)

/-- If `r n • X n` converges in distribution along `atTop` on a normed Borel space `E` and
`0 < r n` eventually, then `X n = O_p((r n)⁻¹)`. -/
theorem isBigOP_of_tendstoInDistribution_smul
    {E Ω' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω'] {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : (n : ℕ) → Ω n → E} {Z : Ω' → E} {r : ℕ → ℝ}
    (hr : ∀ᶠ n in atTop, 0 < r n)
    (hXZ : TendstoInDistribution (fun n ω ↦ r n • X n ω) atTop Z P P') :
    IsBigOP P X (fun n ↦ (r n)⁻¹) := by
  intro ε hε
  let μZ : ProbabilityMeasure E := ⟨P'.map Z, inferInstance⟩
  let C : ℕ → Set E := fun M ↦ {x : E | ((M : ℝ) + 1) ≤ ‖x‖}
  have hC_closed (M : ℕ) : IsClosed (C M) := isClosed_le continuous_const continuous_norm
  have hC_anti : Antitone C := fun i j hij x hx ↦ by
    change ((i : ℝ) + 1) ≤ ‖x‖
    have hjx : ((j : ℝ) + 1) ≤ ‖x‖ := hx
    have hij' : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
    linarith
  have hC_inter : (⋂ M : ℕ, C M) = ∅ := by
    ext x
    simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall, C, mem_ofPred_eq, not_le]
    obtain ⟨M, hM⟩ := exists_nat_gt ‖x‖
    exact ⟨M, by linarith⟩
  have htend : Tendsto (fun M : ℕ ↦ (μZ : Measure E) (C M)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hC_inter, measure_empty] using
      tendsto_measure_iInter_atTop (fun M ↦ (hC_closed M).nullMeasurableSet) hC_anti
        ⟨0, measure_ne_top (μZ : Measure E) _⟩
  have hε2 : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.mpr (half_pos hε)
  obtain ⟨M, hM⟩ := (htend.eventually (gt_mem_nhds hε2)).exists
  let R : ℝ := (M : ℝ) + 1
  have hlimsup :
      (atTop.limsup fun n ↦ ((⟨(P n).map (fun ω ↦ r n • X n ω), inferInstance⟩ :
        ProbabilityMeasure E) : Measure E) (C M)) ≤ (μZ : Measure E) (C M) :=
    ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hXZ.tendsto (hC_closed M)
  have hlt : (atTop.limsup fun n ↦ ((P n).map (fun ω ↦ r n • X n ω)) (C M)) <
      ENNReal.ofReal ε :=
    hlimsup.trans_lt (hM.trans ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε)))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hr.and (eventually_lt_of_limsup_lt hlt))
  refine ⟨R, by positivity, N, fun n hn ↦ ?_⟩
  obtain ⟨hrn, hmn⟩ := hN n hn
  have hmap : ((P n).map (fun ω ↦ r n • X n ω)) (C M) =
      (P n) {ω | R ≤ ‖r n • X n ω‖} :=
    Measure.map_apply_of_aemeasurable (hXZ.forall_aemeasurable n) (hC_closed M).measurableSet
  rw [hmap] at hmn
  have hsub : {ω : Ω n | R < ‖X n ω‖ / (r n)⁻¹} ⊆ {ω : Ω n | R ≤ ‖r n • X n ω‖} := by
    intro ω hω
    simp only [mem_ofPred_eq, div_inv_eq_mul] at hω ⊢
    rw [norm_smul, Real.norm_of_nonneg hrn.le, mul_comm]
    exact hω.le
  exact (measureReal_mono hsub).trans_lt (ENNReal.toReal_lt_of_lt_ofReal hmn)

/-- Scalar-vector stochastic order product rule $O_p(a_n) \cdot o_p(b_n) = o_p(a_n b_n)$. -/
theorem IsBigOP.smul_isLittleOP {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : (n : ℕ) → Ω n → ℝ} {Y : (n : ℕ) → Ω n → E} {a b : ℕ → ℝ}
    (hX : IsBigOP P X a) (hY : IsLittleOP P Y b) (hb : ∀ᶠ n in atTop, 0 ≤ b n) :
    IsLittleOP P (fun n ω ↦ X n ω • Y n ω) (fun n ↦ a n * b n) := by
  intro δ hδ
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M, hM, N₁, hN₁⟩ := hX (ε / 2) (half_pos hε)
  have hevY := (hY (δ / M) (div_pos hδ hM)).eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [eventually_ge_atTop N₁, hevY, hb] with n hn₁ hnY hbn
  have hsub : {ω : Ω n | δ ≤ ‖X n ω • Y n ω‖ / (a n * b n)} ⊆
      {ω : Ω n | M < ‖X n ω‖ / a n} ∪ {ω : Ω n | δ / M ≤ ‖Y n ω‖ / b n} := by
    intro ω hω
    simp only [mem_ofPred_eq, mem_union] at hω ⊢
    by_cases hA : M < ‖X n ω‖ / a n
    · exact Or.inl hA
    · right
      have hA_le : ‖X n ω‖ / a n ≤ M := not_lt.mp hA
      have hprod : ‖X n ω • Y n ω‖ / (a n * b n) =
          (‖X n ω‖ / a n) * (‖Y n ω‖ / b n) := by
        rw [norm_smul, div_mul_div_comm]
      have hY_nn : 0 ≤ ‖Y n ω‖ / b n := div_nonneg (norm_nonneg _) hbn
      exact (div_le_iff₀' hM).mpr (hω.trans (hprod ▸ mul_le_mul_of_nonneg_right hA_le hY_nn))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  calc
    (P n).real {ω | δ ≤ ‖X n ω • Y n ω‖ / (a n * b n)}
        ≤ (P n).real ({ω | M < ‖X n ω‖ / a n} ∪ {ω : Ω n | δ / M ≤ ‖Y n ω‖ / b n}) :=
      measureReal_mono hsub
    _ ≤ (P n).real {ω | M < ‖X n ω‖ / a n} + (P n).real {ω | δ / M ≤ ‖Y n ω‖ / b n} :=
      measureReal_union_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hN₁ n hn₁) hnY
    _ = ε := add_halves ε

/-- Real stochastic order product rule $O_p(a_n) \cdot o_p(b_n) = o_p(a_n b_n)$ (Remark 5.11 and
Theorem 5.12). -/
theorem IsBigOP.mul_isLittleOP
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X Y : (n : ℕ) → Ω n → ℝ} {a b : ℕ → ℝ}
    (hX : IsBigOP P X a) (hY : IsLittleOP P Y b) (hb : ∀ᶠ n in atTop, 0 ≤ b n) :
    IsLittleOP P (fun n ω ↦ X n ω * Y n ω) (fun n ↦ a n * b n) :=
  hX.smul_isLittleOP hY hb

/-- Specialization $O_p(a_n) \cdot o_p(1) = o_p(a_n)$ used in the Taylor remainder step of
Theorem 5.12. -/
theorem IsBigOP.mul_isLittleOP_one
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X Y : (n : ℕ) → Ω n → ℝ} {a : ℕ → ℝ}
    (hX : IsBigOP P X a) (hY : IsLittleOP P Y (fun _ ↦ 1)) :
    IsLittleOP P (fun n ω ↦ X n ω * Y n ω) a := by
  simpa only [mul_one] using hX.mul_isLittleOP hY (Eventually.of_forall fun _ ↦ zero_le_one)

end StochasticOrder

end Papers.arxiv_2605_07829
