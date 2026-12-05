module

/- Source paper attribution (adapted work):
   Title: The Winding Number at the Critical Hölder Exponent 1/3:
     Failure of Universal Fourier Summation
   Authors: Rupert L. Frank, Paata Ivanisvili
   Source: arXiv:2607.25862 (July 28, 2026), https://arxiv.org/abs/2607.25862
   Copyright © 2026 Rupert L. Frank, Paata Ivanisvili.
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/ and
     https://creativecommons.org/licenses/by/4.0/legalcode).
   Adaptation & disclaimer: Adapted into Lean 4 as an AI-generated formalization,
     provided without warranties (see Section 5 of CC BY 4.0) and without
     endorsement by the original authors. -/

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.MetricSpace.HolderNorm
public import TauCeti.Analysis.Holder.Normed
public import TauCeti.Topology.Circle.Degree
public import TauCeti.Topology.MetricSpace.Holder

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Circle Degree and Critical Hölder Spaces on $\mathbb{T} = \mathbb{R}/(2\pi\mathbb{Z})$

This module sets up the canonical circle domain $\mathbb{T} = \mathrm{AddCircle}(2\pi)$, the
target unit circle $\mathbb{S}^1 = \mathrm{Circle}$, the topological winding number
$\deg f \in \mathbb{Z}$ for continuous maps $f : \mathbb{T} \to \mathbb{S}^1$, and the real
Banach spaces $C^{0,\alpha}(\mathbb{T}; \mathbb{R})$ realized via `TauCeti.HolderSpace` with
$\|u\|_{C^{0,\alpha}} = \|u\|_{L^\infty} + [u]_{C^{0,\alpha}}$, together with translation
invariance, smooth periodic phase composition, and the $C^{0,1/3} \hookrightarrow W^{1/p,p}$
($p > 3$) seminorm comparison.

## Main declarations

* `Papers.arxiv_2607_25862.Torus`: $\mathbb{T} = \mathrm{AddCircle}(2\pi)$.
* `Papers.arxiv_2607_25862.circleDeg`: topological degree $\deg f \in \mathbb{Z}$ of a
  continuous circle map $f : C(\mathbb{T}, \mathbb{S}^1)$.
* `Papers.arxiv_2607_25862.circleDeg_eq_of_lift`,
  `Papers.arxiv_2607_25862.circleDeg_exp_real`,
  `Papers.arxiv_2607_25862.circleDeg_inv`,
  `Papers.arxiv_2607_25862.circleDeg_mul`,
  `Papers.arxiv_2607_25862.circleDeg_fourier_mul`: characterization of degree via lifts and
  homomorphism properties under conjugation, pointwise products, and Fourier characters.
* `Papers.arxiv_2607_25862.holderSeminorm`,
  `Papers.arxiv_2607_25862.HolderSpace`: $\alpha$-Hölder seminorm $[u]_{C^{0,\alpha}}$ and
  the Banach space $C^{0,\alpha}(\mathbb{T}; \mathbb{R}) = \mathrm{TauCeti.HolderSpace}$.
* `Papers.arxiv_2607_25862.holderTranslate`,
  `Papers.arxiv_2607_25862.holderCompPeriodic`: translation isometry and composition
  bounds for smooth $2\pi$-periodic phases.
* `Papers.arxiv_2607_25862.memHolder_of_memHolder_third`,
  `Papers.arxiv_2607_25862.sobolev_kernel_le_of_memHolder_third`,
  `Papers.arxiv_2607_25862.sobolev_double_integral_le_of_memHolder_third`: embeddings
  $C^{0,1/3} \hookrightarrow C^{0,\alpha}$ ($0 < \alpha \le 1/3$) and
  $C^{0,1/3} \hookrightarrow W^{1/p,p}$ ($p > 3$).

## Source correspondence

* `Brezis_5.6_V4.tex` (`arXiv:2607.25862`, July 28, 2026):
  * Section 1 (Introduction): topological degree $\deg f$ via $2\pi$-periodic lifts
    $\varphi(x + 2\pi) = \varphi(x) + 2\pi d$, Hölder norms $\|u\|_{C^{0,\alpha}}$ and
    $[u]_{C^{0,\alpha}}$, and Remark 1.2(b) inclusions $C^{0,1/3} \subset C^{0,\alpha}$ and
    $C^{0,1/3} \subset W^{1/p,p}$ ($p > 3$).
  * Section 3.3: $C^{0,1/3}$ estimate for
    $\eta_{\ell,\tau}(x) = \theta_\ell(u(x) + \tau)$.
  * Section 4.2: real Banach space $X = C^{0,1/3}(\mathbb{T}; \mathbb{R})$.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real unitInterval

namespace Papers.arxiv_2607_25862

/-- The one-dimensional torus $\mathbb{T} = \mathbb{R} / (2\pi\mathbb{Z})$. -/
abbrev Torus := AddCircle (2 * Real.pi)

scoped instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- Lift a continuous $2\pi$-periodic real function $\theta : \mathbb{R} \to \mathbb{R}$ to
$C(\mathbb{T}, \mathbb{R})$. -/
def liftPeriodic (θ : ℝ → ℝ) (hper : Function.Periodic θ (2 * Real.pi))
    (hcont : Continuous θ) : C(Torus, ℝ) where
  toFun := hper.lift
  continuous_toFun :=
    continuous_coinduced_dom.mpr ((congrArg Continuous (funext hper.lift_coe)).mpr hcont)

@[simp]
theorem liftPeriodic_coe (θ : ℝ → ℝ) (hper : Function.Periodic θ (2 * Real.pi))
    (hcont : Continuous θ) (x : ℝ) :
    liftPeriodic θ hper hcont (x : Torus) = θ x :=
  hper.lift_coe x

/-! ### 1. Topological Degree of Continuous Circle Maps -/

/-- The closed loop in `Circle` obtained by traversing `f : C(Torus, Circle)` once around
`[0, 1]` via `t ↦ f ((2 * π * t : ℝ) : Torus)`. -/
def circleLoopOfMap (f : C(Torus, Circle)) : Path (f 0) (f 0) where
  toFun t := f ((2 * Real.pi * (t : ℝ) : ℝ) : Torus)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by
    have h2pi : ((2 * Real.pi : ℝ) : Torus) = 0 := by
      simp [AddCircle.coe_period]
    simp [h2pi]

/-- Topological winding number (degree) $\deg f \in \mathbb{Z}$ of a continuous circle map
$f : \mathbb{T} \to \mathbb{S}^1$. -/
def circleDeg (f : C(Torus, Circle)) : ℤ :=
  Circle.degree (circleLoopOfMap f)

/-- Unfolding equation for `circleDeg`. -/
theorem circleDeg_def (f : C(Torus, Circle)) :
    circleDeg f = Circle.degree (circleLoopOfMap f) := rfl

/-- If $f((x : \mathbb{T})) = e^{i\varphi(x)}$ for a continuous real lift $\varphi : \mathbb{R}
\to \mathbb{R}$ satisfying $\varphi(x + 2\pi) = \varphi(x) + 2\pi d$, then $\deg f = d$. -/
theorem circleDeg_eq_of_lift (f : C(Torus, Circle)) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hlift : ∀ x : ℝ, f (x : Torus) = Circle.exp (φ x))
    {d : ℤ} (hper : ∀ x : ℝ, φ (x + 2 * Real.pi) = φ x + d * (2 * Real.pi)) :
    circleDeg f = d := by
  refine Circle.degree_eq_of_sub_eq (circleLoopOfMap f)
    (θ := fun t : I ↦ φ (2 * Real.pi * (t : ℝ))) (by fun_prop)
    (fun t ↦ (hlift _).symm) ?_
  have h1 := hper 0
  simp only [zero_add, Icc.coe_one, mul_one, Icc.coe_zero, mul_zero] at h1 ⊢
  linarith

/-- Any map of the form $f(x) = e^{i\eta(x)}$ with continuous periodic phase $\eta : \mathbb{T} \to
\mathbb{R}$ has degree zero. -/
theorem circleDeg_exp_real (η : C(Torus, ℝ)) :
    circleDeg ⟨fun x ↦ Circle.exp (η x), by fun_prop⟩ = 0 := by
  refine circleDeg_eq_of_lift _ (φ := fun x : ℝ ↦ η (x : Torus))
    (by fun_prop) (fun _ ↦ rfl) (d := 0) fun x ↦ ?_
  have hper : ((x + 2 * Real.pi : ℝ) : Torus) = (x : Torus) :=
    AddCircle.coe_add_period (2 * Real.pi) x
  simp [hper]

/-- Pointwise complex conjugation (inversion on `Circle`) negates the topological degree. -/
theorem circleDeg_inv (f : C(Torus, Circle)) :
    circleDeg ⟨fun x ↦ (f x)⁻¹, by fun_prop⟩ = -circleDeg f := by
  rw [circleDeg_def, circleDeg_def, ← Circle.degree_inv (circleLoopOfMap f)]
  exact Circle.degree_congr _ _ fun _ ↦ rfl

/-- Pointwise multiplication on `Circle` adds topological degrees:
$\deg(f g) = \deg f + \deg g$. -/
theorem circleDeg_mul (f g : C(Torus, Circle)) :
    circleDeg ⟨fun x ↦ f x * g x, by fun_prop⟩ = circleDeg f + circleDeg g := by
  rw [circleDeg_def, circleDeg_def, circleDeg_def,
    ← Circle.degree_mul (circleLoopOfMap f) (circleLoopOfMap g)]
  exact Circle.degree_congr _ _ fun _ ↦ rfl

/-- The Fourier character $x \mapsto e^{inx}$ on $\mathbb{T}$ has degree $n \in \mathbb{Z}$. -/
theorem circleDeg_toCircle_zsmul (n : ℤ) :
    circleDeg ⟨fun x : Torus ↦ AddCircle.toCircle (n • x),
      AddCircle.continuous_toCircle.comp (continuous_zsmul n)⟩ = n := by
  refine circleDeg_eq_of_lift _ (φ := fun x : ℝ ↦ (n : ℝ) * x) (by fun_prop) (fun x ↦ ?_)
    (d := n) fun x ↦ by ring
  change AddCircle.toCircle (n • (x : Torus)) = Circle.exp ((n : ℝ) * x)
  rw [← AddCircle.coe_zsmul, zsmul_eq_mul, AddCircle.toCircle_apply_mk]
  congr 1
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  field_simp

/-- Multiplying a continuous circle map $g$ by the Fourier character $e^{inx}$ shifts its degree
by $n$: $\deg(e^{inx} g) = n + \deg g$. -/
theorem circleDeg_fourier_mul (n : ℤ) (g : C(Torus, Circle)) :
    circleDeg ⟨fun x : Torus ↦ AddCircle.toCircle (n • x) * g x,
      (AddCircle.continuous_toCircle.comp (continuous_zsmul n)).mul g.continuous⟩ =
      n + circleDeg g := by
  let χ : C(Torus, Circle) :=
    ⟨fun x : Torus ↦ AddCircle.toCircle (n • x),
      AddCircle.continuous_toCircle.comp (continuous_zsmul n)⟩
  change circleDeg ⟨fun x ↦ χ x * g x, by fun_prop⟩ = n + circleDeg g
  rw [circleDeg_mul χ g, circleDeg_toCircle_zsmul n]

/-! ### 2. Hölder Seminorms and the Real Banach Space $C^{0,\alpha}(\mathbb{T}; \mathbb{R})$ -/

/-- The $\alpha$-Hölder seminorm $[u]_{C^{0,\alpha}} = \sup_{x \neq y}
\frac{\mathrm{dist}(u(x), u(y))}{\mathrm{dist}(x, y)^\alpha}$ as a non-negative real number. -/
def holderSeminorm {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (α : ℝ≥0) (u : X → Y) : ℝ :=
  (nnHolderNorm α u : ℝ)

/-- Unfolding equation for `holderSeminorm`. -/
theorem holderSeminorm_def {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (α : ℝ≥0) (u : X → Y) :
    holderSeminorm α u = (nnHolderNorm α u : ℝ) := rfl

theorem holderSeminorm_nonneg {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (α : ℝ≥0) (u : X → Y) :
    0 ≤ holderSeminorm α u :=
  NNReal.coe_nonneg _

theorem dist_le_holderSeminorm_mul {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {α : ℝ≥0} {u : X → Y} (hu : MemHolder α u) (x y : X) :
    dist (u x) (u y) ≤ holderSeminorm α u * dist x y ^ (α : ℝ) := by
  have h := hu.holderWith x y
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (NNReal.coe_nonneg _)
      (Real.rpow_nonneg dist_nonneg _))] at h
  exact h

theorem holderSeminorm_le_of_dist {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {α : ℝ≥0} {u : X → Y} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x y : X, dist (u x) (u y) ≤ C * dist x y ^ (α : ℝ)) :
    holderSeminorm α u ≤ C := by
  let C' : ℝ≥0 := ⟨C, hC⟩
  have hw : HolderWith C' α u := fun x y ↦ by
    rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C'.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal (h x y)
  rw [holderSeminorm_def]
  exact NNReal.coe_le_coe.mpr
    (ENNReal.coe_le_coe.mp (coe_nnHolderNorm_le_eHolderNorm.trans hw.eHolderNorm_le))

/-- The real Banach space $C^{0,\alpha}(\mathbb{T}; \mathbb{R})$ of $\alpha$-Hölder continuous
real-valued functions on $\mathbb{T}$, realized via `TauCeti.HolderSpace` with norm
$\|u\|_{C^{0,\alpha}} = \|u\|_{L^\infty} + [u]_{C^{0,\alpha}}$. -/
abbrev HolderSpace (α : ℝ≥0) := TauCeti.HolderSpace α Torus ℝ

theorem holderSpace_norm_def {α : ℝ≥0} (u : HolderSpace α) :
    ‖u‖ = ‖u.toBoundedContinuousFunction‖ + holderSeminorm α u := by
  rw [TauCeti.HolderSpace.norm_def, holderSeminorm_def,
    TauCeti.HolderSpace.coe_toBoundedContinuousFunction]

theorem norm_toBCF_le_holderSpace {α : ℝ≥0} (u : HolderSpace α) :
    ‖u.toBoundedContinuousFunction‖ ≤ ‖u‖ :=
  TauCeti.HolderSpace.norm_toBoundedContinuousFunction_le u

theorem holderSeminorm_le_norm {α : ℝ≥0} (u : HolderSpace α) :
    holderSeminorm α u ≤ ‖u‖ := by
  rw [holderSeminorm_def, ← TauCeti.HolderSpace.coe_toBoundedContinuousFunction u]
  exact TauCeti.HolderSpace.nnHolderNorm_le u

/-- Continuous map `C(Torus, ℝ)` underlying `u : HolderSpace α`. -/
def holderToCMap {α : ℝ≥0} (u : HolderSpace α) : C(Torus, ℝ) :=
  ⟨u, u.continuous⟩

@[simp]
theorem holderToCMap_apply {α : ℝ≥0} (u : HolderSpace α) (x : Torus) :
    holderToCMap u x = u x := rfl

/-- Right translation $x \mapsto u(x + \omega)$ on `HolderSpace α`, via
`TauCeti.HolderSpace.compLipschitzL`. -/
def holderTranslate {α : ℝ≥0} (u : HolderSpace α) (ω : Torus) : HolderSpace α :=
  TauCeti.HolderSpace.compLipschitzL (fun x : Torus ↦ x + ω)
    (isometry_add_right ω).lipschitzWith u

@[simp]
theorem holderTranslate_apply {α : ℝ≥0} (u : HolderSpace α) (ω x : Torus) :
    holderTranslate u ω x = u (x + ω) := by
  dsimp only [holderTranslate]
  rw [TauCeti.HolderSpace.compLipschitzL_apply]

/-- Translation preserves the $C^{0,\alpha}(\mathbb{T}; \mathbb{R})$ norm. -/
theorem norm_holderTranslate {α : ℝ≥0} (u : HolderSpace α) (ω : Torus) :
    ‖holderTranslate u ω‖ = ‖u‖ := by
  refine le_antisymm ?_ ?_
  · have h1 := TauCeti.HolderSpace.norm_compLipschitzL_le_one
      (α := α) (Y := ℝ) (isometry_add_right ω).lipschitzWith
    exact (ContinuousLinearMap.le_opNorm _ u).trans (mul_le_of_le_one_left (norm_nonneg u) h1)
  · have hback : holderTranslate (holderTranslate u ω) (-ω) = u := by
      ext x
      simp
    have h1 := TauCeti.HolderSpace.norm_compLipschitzL_le_one
      (α := α) (Y := ℝ) (isometry_add_right (-ω)).lipschitzWith
    have h2 := (ContinuousLinearMap.le_opNorm _ (holderTranslate u ω)).trans
      (mul_le_of_le_one_left (norm_nonneg _) h1)
    change ‖holderTranslate (holderTranslate u ω) (-ω)‖ ≤ ‖holderTranslate u ω‖ at h2
    rwa [hback] at h2

/-- Composition of a $2\pi$-periodic $C^1$ real phase $\theta : \mathbb{R} \to \mathbb{R}$ with
$u(x) + \tau$ ($u \in C^{0,\alpha}(\mathbb{T}; \mathbb{R})$) lies in
$C^{0,\alpha}(\mathbb{T}; \mathbb{R})$. -/
def holderCompPeriodic {α : ℝ≥0} {θ : ℝ → ℝ} (hθ_diff : Differentiable ℝ θ)
    {M₁ : ℝ} (hM₁ : 0 ≤ M₁) (hθ'_bound : ∀ s : ℝ, |deriv θ s| ≤ M₁)
    (u : HolderSpace α) (τ : ℝ) : HolderSpace α :=
  TauCeti.HolderSpace.ofBoundedContinuousFunction
    (BoundedContinuousFunction.mkOfCompact
      ⟨fun x ↦ θ (u x + τ), hθ_diff.continuous.comp (u.continuous.add continuous_const)⟩)
    (by
      let M₁' : ℝ≥0 := ⟨M₁, hM₁⟩
      have hlip : LipschitzWith M₁' θ :=
        lipschitzWith_of_nnNorm_deriv_le hθ_diff fun s ↦ by exact_mod_cast hθ'_bound s
      refine ⟨M₁' * nnHolderNorm α u,
        holderOnWith_univ.mp (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_)⟩
      have hu : MemHolder α (u : Torus → ℝ) := by
        simpa [TauCeti.HolderSpace.coe_toBoundedContinuousFunction] using u.memHolder
      simp only [BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk]
      calc dist (θ (u x + τ)) (θ (u y + τ))
          ≤ (M₁' : ℝ) * dist (u x + τ) (u y + τ) := hlip.dist_le_mul _ _
        _ = (M₁' : ℝ) * dist (u x) (u y) := by simp [Real.dist_eq]
        _ ≤ (M₁' : ℝ) * (holderSeminorm α u * dist x y ^ (α : ℝ)) := by
            gcongr
            exact dist_le_holderSeminorm_mul hu x y
        _ = ((M₁' * nnHolderNorm α u : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
            rw [NNReal.coe_mul, holderSeminorm_def]
            ring)

@[simp]
theorem holderCompPeriodic_apply {α : ℝ≥0} {θ : ℝ → ℝ} (hθ_diff : Differentiable ℝ θ)
    {M₁ : ℝ} (hM₁ : 0 ≤ M₁) (hθ'_bound : ∀ s : ℝ, |deriv θ s| ≤ M₁)
    (u : HolderSpace α) (τ : ℝ) (x : Torus) :
    holderCompPeriodic hθ_diff hM₁ hθ'_bound u τ x = θ (u x + τ) := by
  dsimp only [holderCompPeriodic]
  rw [TauCeti.HolderSpace.ofBoundedContinuousFunction_apply,
    BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk]

theorem norm_holderCompPeriodic_le {α : ℝ≥0} {θ : ℝ → ℝ} (hθ_diff : Differentiable ℝ θ)
    {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hθ_bound : ∀ s : ℝ, |θ s| ≤ M₀) (hθ'_bound : ∀ s : ℝ, |deriv θ s| ≤ M₁)
    (u : HolderSpace α) (τ : ℝ) :
    ‖holderCompPeriodic hθ_diff hM₁ hθ'_bound u τ‖ ≤
      M₀ + M₁ * holderSeminorm α u := by
  let M₁' : ℝ≥0 := ⟨M₁, hM₁⟩
  let K : ℝ≥0 := M₁' * nnHolderNorm α u
  have hM₁_coe : (M₁' : ℝ) = M₁ := rfl
  have hlip : LipschitzWith M₁' θ :=
    lipschitzWith_of_nnNorm_deriv_le hθ_diff fun s ↦ by exact_mod_cast hθ'_bound s
  have hu : MemHolder α (u : Torus → ℝ) := by
    simpa [TauCeti.HolderSpace.coe_toBoundedContinuousFunction] using u.memHolder
  have hK : HolderWith K α (holderCompPeriodic hθ_diff hM₁ hθ'_bound u τ) := by
    refine holderOnWith_univ.mp (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_)
    simp_rw [holderCompPeriodic_apply]
    calc dist (θ (u x + τ)) (θ (u y + τ))
        ≤ M₁ * dist (u x + τ) (u y + τ) := hlip.dist_le_mul _ _
      _ = M₁ * dist (u x) (u y) := by simp [Real.dist_eq]
      _ ≤ M₁ * (holderSeminorm α u * dist x y ^ (α : ℝ)) := by
          gcongr
          exact dist_le_holderSeminorm_mul hu x y
      _ = (K : ℝ) * dist x y ^ (α : ℝ) := by
          dsimp only [K]
          rw [NNReal.coe_mul, hM₁_coe, holderSeminorm_def]
          ring
  have hle := TauCeti.HolderSpace.norm_le_of_norm_le_of_holderWith
    (f := holderCompPeriodic hθ_diff hM₁ hθ'_bound u τ)
    hM₀ (fun x ↦ by simpa [Real.norm_eq_abs] using hθ_bound (u x + τ)) hK
  calc ‖holderCompPeriodic hθ_diff hM₁ hθ'_bound u τ‖
      ≤ M₀ + (K : ℝ) := hle
    _ = M₀ + M₁ * holderSeminorm α u := by
        dsimp only [K]
        rw [NNReal.coe_mul, hM₁_coe, holderSeminorm_def]

/-! ### 3. Circle-Valued Hölder Maps and Remark 1.2(b) Regularity Embeddings -/

/-- If $\eta \in C^{0,\alpha}(\mathbb{T}; \mathbb{R})$, then $x \mapsto e^{i\eta(x)} \in
C^{0,\alpha}(\mathbb{T}; \mathbb{S}^1)$ with $[e^{i\eta}]_{C^{0,\alpha}} \le
[\eta]_{C^{0,\alpha}}$. -/
theorem memHolder_circleExp {α : ℝ≥0} (η : HolderSpace α) :
    MemHolder α (fun x : Torus ↦ Circle.exp (η x)) := by
  have hη : MemHolder α (η : Torus → ℝ) := by
    simpa [TauCeti.HolderSpace.coe_toBoundedContinuousFunction] using η.memHolder
  refine ⟨nnHolderNorm α (η : Torus → ℝ),
    holderOnWith_univ.mp (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_)⟩
  have hexp_lip : LipschitzWith 1 Circle.exp := by
    refine lipschitzWith_iff_dist_le_mul.mpr fun a b ↦ ?_
    rw [NNReal.coe_one, one_mul]
    change dist (Circle.exp a : ℂ) (Circle.exp b : ℂ) ≤ dist a b
    rw [dist_eq_norm, Circle.coe_exp, Circle.coe_exp, ← dist_eq_norm]
    have hdiff (t : ℝ) : HasDerivAt (fun s : ℝ ↦ Complex.exp ((s : ℂ) * Complex.I))
        (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) t := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).cexp
    have hlip : LipschitzWith 1 (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I)) :=
      lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (hdiff t).differentiableAt) fun t ↦ by
        rw [(hdiff t).deriv, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, norm_mul,
          Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one]
    simpa [Real.dist_eq] using hlip.dist_le_mul a b
  calc dist (Circle.exp (η x)) (Circle.exp (η y))
      ≤ dist (η x) (η y) := by simpa using hexp_lip.dist_le_mul (η x) (η y)
    _ ≤ holderSeminorm α (η : Torus → ℝ) * dist x y ^ (α : ℝ) := dist_le_holderSeminorm_mul hη x y

/-- Diameter bound on $\mathbb{T} = \mathrm{AddCircle}(2\pi)$: $\mathrm{dist}(x, y) \le \pi$ for
all $x, y \in \mathbb{T}$. -/
theorem dist_torus_le_pi (x y : Torus) : dist x y ≤ Real.pi := by
  rw [dist_eq_norm]
  obtain ⟨z, hz⟩ := QuotientAddGroup.mk'_surjective _ (x - y)
  rw [← hz]
  change ‖(z : Torus)‖ ≤ Real.pi
  rw [AddCircle.norm_eq' (2 * Real.pi)]
  · have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
    have hround := abs_sub_round ((2 * Real.pi)⁻¹ * z)
    nlinarith
  · exact Real.two_pi_pos

/-- Remark 1.2(b), first inclusion: on $\mathbb{T}$, every $1/3$-Hölder map $f : \mathbb{T} \to
\mathbb{S}^1$ is $\alpha$-Hölder for every $0 < \alpha \le 1/3$. -/
theorem memHolder_of_memHolder_third {f : Torus → Circle} (hf : MemHolder (1 / 3 : ℝ≥0) f)
    {α : ℝ≥0} (hα : α ≤ 1 / 3) :
    MemHolder α f := by
  have hdiam : ∀ x y : Torus, dist (f x) (f y) ≤ 2 := fun x y ↦ by
    change dist (f x : ℂ) (f y : ℂ) ≤ 2
    rw [dist_eq_norm]
    calc ‖(f x : ℂ) - (f y : ℂ)‖ ≤ ‖(f x : ℂ)‖ + ‖(f y : ℂ)‖ := norm_sub_le _ _
      _ = 1 + 1 := by simp
      _ = 2 := by norm_num
  have hle := HolderOnWith.of_le_of_dist_le (s := Set.univ) (K := nnHolderNorm (1 / 3) f)
    (D := 2) (δ := 1) (β := 1 / 3) (γ := α)
    (fun x _ y _ _ ↦ dist_le_holderSeminorm_mul hf x y)
    (fun x _ y _ ↦ hdiam x y) hα zero_lt_one
  exact (holderOnWith_univ.mp hle).memHolder

/-- Remark 1.2(b), pointwise Sobolev kernel bound: for $f \in C^{0,1/3}(\mathbb{T}; \mathbb{S}^1)$
and $x \neq y$,
$\frac{|f(x) - f(y)|^p}{\mathrm{dist}(x, y)^2} \le
[f]_{C^{0,1/3}}^p \mathrm{dist}(x, y)^{p/3 - 2}$. -/
theorem sobolev_kernel_le_of_memHolder_third {f : Torus → Circle}
    (hf : MemHolder (1 / 3 : ℝ≥0) f) {p : ℝ} (hp : 0 < p) {x y : Torus} (hxy : x ≠ y) :
    ‖(f x : ℂ) - (f y : ℂ)‖ ^ p / dist x y ^ (2 : ℝ) ≤
      holderSeminorm (1 / 3 : ℝ≥0) f ^ p * dist x y ^ (p / 3 - 2) := by
  have hd : 0 < dist x y := dist_pos.mpr hxy
  have h1 : ‖(f x : ℂ) - (f y : ℂ)‖ ≤
      holderSeminorm (1 / 3 : ℝ≥0) f * dist x y ^ ((1 / 3 : ℝ≥0) : ℝ) := by
    have h := dist_le_holderSeminorm_mul hf x y
    change dist (f x : ℂ) (f y : ℂ) ≤ _ at h
    rwa [dist_eq_norm] at h
  have hpow : ‖(f x : ℂ) - (f y : ℂ)‖ ^ p ≤
      (holderSeminorm (1 / 3 : ℝ≥0) f * dist x y ^ ((1 / 3 : ℝ≥0) : ℝ)) ^ p :=
    Real.rpow_le_rpow (norm_nonneg _) h1 hp.le
  rw [Real.mul_rpow (holderSeminorm_nonneg _ _) (Real.rpow_nonneg hd.le _),
    ← Real.rpow_mul hd.le] at hpow
  have hexp : ((1 / 3 : ℝ≥0) : ℝ) * p = p / 3 := by push_cast; ring
  rw [hexp] at hpow
  calc ‖(f x : ℂ) - (f y : ℂ)‖ ^ p / dist x y ^ (2 : ℝ)
      ≤ (holderSeminorm (1 / 3 : ℝ≥0) f ^ p * dist x y ^ (p / 3)) / dist x y ^ (2 : ℝ) := by
        gcongr
    _ = holderSeminorm (1 / 3 : ℝ≥0) f ^ p * (dist x y ^ (p / 3) / dist x y ^ (2 : ℝ)) := by
        ring
    _ = holderSeminorm (1 / 3 : ℝ≥0) f ^ p * dist x y ^ (p / 3 - 2) := by
        rw [← Real.rpow_sub hd]

/-- Finiteness (interval integrability) of the Sobolev constant
$\frac{1}{2\pi} \int_{-\pi}^{\pi} |h|^{p/3 - 2}\,dh < \infty$ for $p > 3$ (Remark 1.2(b)). -/
theorem intervalIntegrable_abs_rpow_of_three_lt {p : ℝ} (hp : 3 < p) :
    IntervalIntegrable (fun h : ℝ ↦ |h| ^ (p / 3 - 2)) volume (-Real.pi) Real.pi := by
  have hrad : -1 < p / 3 - 2 := by linarith
  have hpos : IntervalIntegrable (fun h : ℝ ↦ |h| ^ (p / 3 - 2)) volume 0 Real.pi := by
    refine (intervalIntegral.intervalIntegrable_rpow' hrad (a := 0) (b := Real.pi)).congr ?_
    intro h hh
    rw [Set.uIoc_of_le Real.pi_pos.le] at hh
    dsimp only
    rw [abs_of_pos hh.1]
  have hneg : IntervalIntegrable (fun h : ℝ ↦ |h| ^ (p / 3 - 2)) volume (-Real.pi) 0 := by
    have h0 : IntervalIntegrable (fun h : ℝ ↦ (-h) ^ (p / 3 - 2)) volume (-Real.pi) 0 := by
      have hr : IntervalIntegrable (fun h : ℝ ↦ h ^ (p / 3 - 2)) volume 0 Real.pi :=
        intervalIntegral.intervalIntegrable_rpow' hrad
      simpa using ((IntervalIntegrable.iff_comp_neg (a := 0) (b := Real.pi)
        (f := fun h : ℝ ↦ h ^ (p / 3 - 2)) (by simp)).mp hr).symm
    refine h0.congr ?_
    intro h hh
    rw [Set.uIoc_of_le (neg_nonpos.mpr Real.pi_pos.le)] at hh
    dsimp only
    rw [abs_of_nonpos hh.2]
  exact hneg.trans hpos

private lemma integrable_norm_rpow_torus {p : ℝ} (hp : 3 < p) :
    Integrable (fun h : Torus ↦ ‖h‖ ^ (p / 3 - 2)) AddCircle.haarAddCircle := by
  have hi := intervalIntegrable_abs_rpow_of_three_lt hp
  have hon : IntegrableOn (fun h : ℝ ↦ |h| ^ (p / 3 - 2)) (Set.Ioc (-Real.pi) Real.pi) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])).mp hi
  have hon_tor :
      IntegrableOn (fun h : ℝ ↦ ‖(h : Torus)‖ ^ (p / 3 - 2))
        (Set.Ioc (-Real.pi) Real.pi) volume := by
    refine hon.congr_fun (fun h hh ↦ ?_) measurableSet_Ioc
    have habs : |h| ≤ |2 * Real.pi| / 2 := by
      rw [abs_of_pos Real.two_pi_pos, show 2 * Real.pi / 2 = Real.pi by ring]
      exact abs_le.mpr ⟨hh.1.le, hh.2⟩
    have hnorm := (AddCircle.norm_coe_eq_abs_iff (p := 2 * Real.pi) Real.two_pi_pos.ne').mpr habs
    change |h| ^ (p / 3 - 2) = ‖(h : Torus)‖ ^ (p / 3 - 2)
    rw [hnorm]
  have hmp : MeasurePreserving (QuotientAddGroup.mk : ℝ → Torus)
      (volume.restrict (Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi))) volume :=
    AddCircle.measurePreserving_mk (2 * Real.pi) (-Real.pi)
  rw [show (-Real.pi + 2 * Real.pi : ℝ) = Real.pi by ring] at hmp
  have hmeas : AEStronglyMeasurable (fun h : Torus ↦ ‖h‖ ^ (p / 3 - 2)) volume :=
    (continuous_norm.measurable.pow_const _).aestronglyMeasurable
  have hint_vol : Integrable (fun h : Torus ↦ ‖h‖ ^ (p / 3 - 2)) volume :=
    (hmp.integrable_comp hmeas).mp hon_tor
  rw [AddCircle.volume_eq_smul_haarAddCircle] at hint_vol
  exact (integrable_smul_measure
    (by simp [Real.pi_pos]) ENNReal.ofReal_ne_top).mp hint_vol

private lemma integral_norm_rpow_torus_eq {p : ℝ} :
    ∫ h : Torus, ‖h‖ ^ (p / 3 - 2) ∂AddCircle.haarAddCircle =
      (2 * Real.pi)⁻¹ * ∫ h : ℝ in (-Real.pi)..Real.pi, |h| ^ (p / 3 - 2) := by
  rw [AddCircle.integral_haarAddCircle, smul_eq_mul]
  congr 1
  rw [← AddCircle.intervalIntegral_preimage (2 * Real.pi) (-Real.pi)
    (fun h : Torus ↦ ‖h‖ ^ (p / 3 - 2))]
  rw [show (-Real.pi + 2 * Real.pi : ℝ) = Real.pi by ring]
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun h hh ↦ ?_)
  rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hh
  have habs : |h| ≤ |2 * Real.pi| / 2 := by
    rw [abs_of_pos Real.two_pi_pos, show 2 * Real.pi / 2 = Real.pi by ring]
    exact abs_le.mpr ⟨hh.1.le, hh.2⟩
  rw [(AddCircle.norm_coe_eq_abs_iff (p := 2 * Real.pi) Real.two_pi_pos.ne').mpr habs]

/-- Remark 1.2(b), Sobolev $W^{1/p,p}$ inclusion ($p > 3$): for every $f \in
C^{0,1/3}(\mathbb{T}; \mathbb{S}^1)$ and $p > 3$, the Gagliardo $W^{1/p,p}$ kernel is
integrable on $\mathbb{T} \times \mathbb{T}$ with
$\iint_{\mathbb{T} \times \mathbb{T}} \frac{|f(x) - f(y)|^p}{\mathrm{dist}(x, y)^2}\,
\frac{dx}{2\pi}\,\frac{dy}{2\pi} \le C_p [f]_{C^{0,1/3}}^p$, where
$C_p = \frac{1}{2\pi} \int_{-\pi}^{\pi} |h|^{p/3 - 2}\,dh < \infty$ (normalized Haar measure). -/
theorem sobolev_double_integral_le_of_memHolder_third {f : Torus → Circle}
    (hf : MemHolder (1 / 3 : ℝ≥0) f) {p : ℝ} (hp : 3 < p) :
    Integrable
      (fun q : Torus × Torus ↦ ‖(f q.1 : ℂ) - (f q.2 : ℂ)‖ ^ p / dist q.1 q.2 ^ (2 : ℝ))
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) ∧
    (∫ x : Torus, ∫ y : Torus,
      ‖(f x : ℂ) - (f y : ℂ)‖ ^ p / dist x y ^ (2 : ℝ)
      ∂AddCircle.haarAddCircle ∂AddCircle.haarAddCircle) ≤
      ((2 * Real.pi)⁻¹ * ∫ h : ℝ in (-Real.pi)..Real.pi, |h| ^ (p / 3 - 2)) *
        holderSeminorm (1 / 3 : ℝ≥0) f ^ p := by
  have hp0 : 0 < p := by linarith
  let μ := (AddCircle.haarAddCircle : Measure Torus)
  let Φ : Torus × Torus ≃ᵐ Torus × Torus :=
    { toFun := fun q ↦ (q.1, q.2 - q.1)
      invFun := fun q ↦ (q.1, q.2 + q.1)
      left_inv := fun ⟨x, y⟩ ↦ by simp
      right_inv := fun ⟨x, y⟩ ↦ by simp
      measurable_toFun := (continuous_fst.prodMk (continuous_snd.sub continuous_fst)).measurable
      measurable_invFun := (continuous_fst.prodMk (continuous_snd.add continuous_fst)).measurable }
  have hΦ_mp : MeasurePreserving Φ (μ.prod μ) (μ.prod μ) := by
    refine ⟨Φ.measurable, ?_⟩
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    rw [Measure.map_apply Φ.measurable (hs.prod ht),
      Measure.prod_apply (measurableSet_preimage Φ.measurable (hs.prod ht))]
    have hinner (x : Torus) :
        μ (Prod.mk x ⁻¹' (Φ ⁻¹' (s ×ˢ t))) = s.indicator (fun _ ↦ μ t) x := by
      by_cases hx : x ∈ s
      · rw [Set.indicator_of_mem hx]
        have hpre : Prod.mk x ⁻¹' (Φ ⁻¹' (s ×ˢ t)) = (fun y : Torus ↦ y - x) ⁻¹' t := by
          ext y
          simp [Φ, hx]
        rw [hpre]
        exact (measurePreserving_sub_right μ x).measure_preimage ht.nullMeasurableSet
      · rw [Set.indicator_of_notMem hx]
        have hpre : Prod.mk x ⁻¹' (Φ ⁻¹' (s ×ˢ t)) = ∅ := by
          ext y
          simp [Φ, hx]
        rw [hpre, measure_empty]
    simp_rw [hinner]
    rw [lintegral_indicator hs, setLIntegral_const, mul_comm]
  have htor_int := integrable_norm_rpow_torus hp
  have hrad_meas : Measurable (fun h : Torus ↦ ‖h‖ ^ (p / 3 - 2)) :=
    continuous_norm.measurable.pow_const _
  have hprod_snd : Integrable (fun q : Torus × Torus ↦ ‖q.2‖ ^ (p / 3 - 2)) (μ.prod μ) := by
    refine (integrable_prod_iff (hrad_meas.comp measurable_snd).aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun _ ↦ htor_int, ?_⟩
    simp
  have hprod_sub : Integrable (fun q : Torus × Torus ↦ ‖q.1 - q.2‖ ^ (p / 3 - 2)) (μ.prod μ) := by
    have hae : AEStronglyMeasurable (fun q : Torus × Torus ↦ ‖q.2‖ ^ (p / 3 - 2)) (μ.prod μ) :=
      (hrad_meas.comp measurable_snd).aestronglyMeasurable
    have hcomp := (hΦ_mp.integrable_comp hae).mpr hprod_snd
    simpa [Φ, Function.comp_def, norm_sub_rev] using hcomp
  have hK_int : Integrable
      (fun q : Torus × Torus ↦ holderSeminorm (1 / 3 : ℝ≥0) f ^ p * ‖q.1 - q.2‖ ^ (p / 3 - 2))
      (μ.prod μ) :=
    hprod_sub.const_mul _
  have hf_cont : Continuous f := by
    obtain ⟨Cf, hCf⟩ := hf
    exact hCf.continuous (by norm_num)
  let G : Torus × Torus → ℝ := fun q ↦
    ‖(f q.1 : ℂ) - (f q.2 : ℂ)‖ ^ p / dist q.1 q.2 ^ (2 : ℝ)
  have hG_meas : AEStronglyMeasurable G (μ.prod μ) := by
    have hm1 : Measurable (fun q : Torus × Torus ↦ ‖(f q.1 : ℂ) - (f q.2 : ℂ)‖ ^ p) :=
      ((hf_cont.comp continuous_fst).subtype_val.sub
        (hf_cont.comp continuous_snd).subtype_val).norm.measurable.pow_const p
    have hm2 : Measurable (fun q : Torus × Torus ↦ dist q.1 q.2 ^ (2 : ℝ)) :=
      (continuous_fst.dist continuous_snd).measurable.pow_const 2
    exact (hm1.div hm2).aestronglyMeasurable
  have hG_bound (q : Torus × Torus) :
      0 ≤ G q ∧ G q ≤ holderSeminorm (1 / 3 : ℝ≥0) f ^ p * ‖q.1 - q.2‖ ^ (p / 3 - 2) := by
    refine ⟨div_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg dist_nonneg _), ?_⟩
    by_cases hxy : q.1 = q.2
    · have h0 : G q = 0 := by
        dsimp [G]
        rw [hxy, sub_self, norm_zero, Real.zero_rpow hp0.ne', zero_div]
      rw [h0]
      exact mul_nonneg (Real.rpow_nonneg (holderSeminorm_nonneg _ _) _)
        (Real.rpow_nonneg (norm_nonneg _) _)
    · simpa [G, dist_eq_norm] using sobolev_kernel_le_of_memHolder_third hf hp0 hxy
  have hG_int : Integrable G (μ.prod μ) :=
    hK_int.mono' hG_meas (ae_of_all _ fun q ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hG_bound q).1]
      exact (hG_bound q).2)
  refine ⟨hG_int, ?_⟩
  rw [← integral_prod G hG_int]
  calc (∫ q : Torus × Torus, G q ∂(μ.prod μ))
      ≤ ∫ q : Torus × Torus,
          holderSeminorm (1 / 3 : ℝ≥0) f ^ p * ‖q.1 - q.2‖ ^ (p / 3 - 2) ∂(μ.prod μ) :=
        integral_mono hG_int hK_int fun q ↦ (hG_bound q).2
    _ = holderSeminorm (1 / 3 : ℝ≥0) f ^ p *
          ∫ q : Torus × Torus, ‖q.1 - q.2‖ ^ (p / 3 - 2) ∂(μ.prod μ) :=
        integral_const_mul _ _
    _ = holderSeminorm (1 / 3 : ℝ≥0) f ^ p *
          ∫ q : Torus × Torus, ‖(Φ q).2‖ ^ (p / 3 - 2) ∂(μ.prod μ) := by
        congr 1
        refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
        simp [Φ, norm_sub_rev]
    _ = holderSeminorm (1 / 3 : ℝ≥0) f ^ p *
          ∫ q : Torus × Torus, ‖q.2‖ ^ (p / 3 - 2) ∂(μ.prod μ) := by
        congr 1
        exact hΦ_mp.integral_comp' (fun q : Torus × Torus ↦ ‖q.2‖ ^ (p / 3 - 2))
    _ = holderSeminorm (1 / 3 : ℝ≥0) f ^ p *
          ∫ y : Torus, ‖y‖ ^ (p / 3 - 2) ∂μ := by
        congr 1
        rw [integral_prod _ hprod_snd]
        simp [μ]
    _ = ((2 * Real.pi)⁻¹ * ∫ h : ℝ in (-Real.pi)..Real.pi, |h| ^ (p / 3 - 2)) *
          holderSeminorm (1 / 3 : ℝ≥0) f ^ p := by
        rw [integral_norm_rpow_torus_eq, mul_comm]

end Papers.arxiv_2607_25862
