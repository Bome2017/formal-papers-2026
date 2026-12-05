module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiale Linghu, Yangshuai Wang, "Liquid
   Random Feature Methods for Time-Dependent Partial Differential Equations", arXiv:2606.15571
   (v1), https://arxiv.org/abs/2606.15571v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_15571/README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.ContinuousMap.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Shared Liquid Primitive, Patch Geometry, and Trial Spaces (`arXiv:2606.15571v1`)

This module defines the shared mathematical carriers and trial-space constructions for Liquid
Random Feature Methods (L-RFM) from Jiale Linghu and Yangshuai Wang, *Liquid Random Feature
Methods for Time-Dependent Partial Differential Equations* (`arXiv:2606.15571v1`), formalized
under standard Lean axioms:

- `LiquidParam`: the frozen liquid feature parameter tuple
  $\theta = (\tau, A, \mathbf{w}, b, \mathbf{w}^0, b^0)$ equipped with its canonical Euclidean
  product metric and second-countable topology.
- `PatchGeom`: diagonal patch scaling $D_k = \mathrm{diag}(r_{k,1}, \dots, r_{k,d})$ and local
  affine coordinate $\mathbf{z}_k(\mathbf{x}) = D_k^{-1}(\mathbf{x} - \mathbf{x}_k^c)$, together
  with its nonsingular affine equivalence `PatchGeom.localAffineEquiv`.
- `eta0` and `etaDeriv`: the removable-limit Duhamel kernel
  $\eta_0(\alpha, t) = (1 - e^{-\alpha t})/\alpha$ ($\eta_0(0, t) = t$), its integral
  representation $\int_0^t e^{-\alpha s}\,ds$, higher $\alpha$-derivatives
  $\eta_m(\alpha, t) = \partial_\alpha^m \eta_0(\alpha, t) = \int_0^t (-s)^m e^{-\alpha s}\,ds$,
  joint continuity, and Taylor removable limits $\eta_0(0, t) = t$, $\eta_1(0, t) = -t^2/2$,
  $\eta_2(0, t) = t^3/3$.
- `ridgeG`, `ridgeH0`, `liquidRate`, `steadyResponse`, `expFactor`, and `liquidFeature`: the
  shared closed-form liquid primitive $\phi_\theta(\mathbf{x}, t)$, its separable parameter slice
  `separableSlice`, and its reduction on $\mathbf{w} = \mathbf{0}, b = 0$ to the ridge-exponential
  product $\tanh((\mathbf{w}^0)^\top \zeta(\mathbf{x}) + b^0) e^{-t/\tau}$.
- `localReadout`, `globalReadout`, `complexReadout`, `spaceTimeCylinder`, `globalTrialSpace`,
  `localTrialSpace`, and `AdmissibleLRFMSetting`: local, global, and complex-block L-RFM readout
  ansatzes, the deterministic trial spaces $\mathcal{A}_{\mathrm{glob}}, \mathcal{A}_{\mathrm{loc}}
  \subseteq C(Q, \mathbb{R})$ on $Q = \overline{\Omega} \times [0, T]$, and the admissible patch
  geometry / parameter-closure setting.

## Main declarations

- `Papers.arxiv_2606_15571.LiquidParam`
- `Papers.arxiv_2606_15571.PatchGeom`
- `Papers.arxiv_2606_15571.eta0`, `Papers.arxiv_2606_15571.etaDeriv`
- `Papers.arxiv_2606_15571.liquidFeature`, `Papers.arxiv_2606_15571.separableSlice`
- `Papers.arxiv_2606_15571.globalTrialSpace`, `Papers.arxiv_2606_15571.localTrialSpace`
- `Papers.arxiv_2606_15571.AdmissibleLRFMSetting`

## Source correspondence

- `sections/03_method.tex`: `LiquidParam`, `PatchGeom`, `ridgeG`, `ridgeH0`, `liquidRate`,
  `steadyResponse`, `expFactor`, `eta0`, `etaDeriv`, `liquidFeature`, `localReadout`,
  `globalReadout`, `complexReadout`.
- `sections/04_theory.tex`: `spaceTimeCylinder`, `separableSlice`,
  `ridgeG_eq_zero_of_slice`, `steadyResponse_eq_zero_of_slice`, `expFactor_eq_of_slice`,
  `liquidFeature_eq_of_slice`, `globalTrialSpace`, `localTrialSpace`, `AdmissibleLRFMSetting`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_15571

open scoped BigOperators RealInnerProductSpace

/-! ### 1. Frozen Liquid Feature Parameters and Product Metric -/

/-- Sampled frozen parameter tuple $\theta = (\tau, A, \mathbf{w}, b, \mathbf{w}^0, b^0)$ for a
liquid random feature in spatial dimension `d`. -/
@[ext]
structure LiquidParam (d : ℕ) where
  /-- Relaxation time scale $\tau$. -/
  tau : ℝ
  /-- Steady-forcing amplitude $A$. -/
  amp : ℝ
  /-- Spatial weight vector $\mathbf{w} \in \mathbb{R}^d$ for the rate profile $g_\theta$. -/
  w : EuclideanSpace ℝ (Fin d)
  /-- Scalar bias $b \in \mathbb{R}$ for the rate profile $g_\theta$. -/
  b : ℝ
  /-- Spatial weight vector $\mathbf{w}^0 \in \mathbb{R}^d$ for the initial profile $h^0_\theta$. -/
  w0 : EuclideanSpace ℝ (Fin d)
  /-- Scalar bias $b^0 \in \mathbb{R}$ for the initial profile $h^0_\theta$. -/
  b0 : ℝ

/-- Underlying product tuple of `LiquidParam d` used to induce the Euclidean product metric. -/
def LiquidParam.toTuple {d : ℕ} (θ : LiquidParam d) :
    ℝ × ℝ × EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) × ℝ :=
  (θ.tau, θ.amp, θ.w, θ.b, θ.w0, θ.b0)
lemma LiquidParam.toTuple_def {d : ℕ} (θ : LiquidParam d) :
    θ.toTuple = (θ.tau, θ.amp, θ.w, θ.b, θ.w0, θ.b0) := rfl

/-- Reconstruction of a `LiquidParam d` from its coordinate tuple. -/
def LiquidParam.ofTuple {d : ℕ}
    (p : ℝ × ℝ × EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) × ℝ) : LiquidParam d :=
  ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩
lemma LiquidParam.ofTuple_def {d : ℕ}
    (p : ℝ × ℝ × EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    LiquidParam.ofTuple p = ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩ := rfl
@[simp, grind =] lemma LiquidParam.ofTuple_toTuple {d : ℕ} (θ : LiquidParam d) :
    LiquidParam.ofTuple θ.toTuple = θ := rfl
@[simp, grind =] lemma LiquidParam.toTuple_ofTuple {d : ℕ}
    (p : ℝ × ℝ × EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    (LiquidParam.ofTuple p).toTuple = p := rfl

/-- `LiquidParam.toTuple` is injective. -/
theorem LiquidParam.toTuple_injective (d : ℕ) :
    Function.Injective (LiquidParam.toTuple (d := d)) :=
  fun _ _ h ↦ by simpa using congrArg LiquidParam.ofTuple h

/-- Canonical product metric space structure on `LiquidParam d`. -/
noncomputable instance instMetricSpaceLiquidParam (d : ℕ) : MetricSpace (LiquidParam d) :=
  MetricSpace.induced LiquidParam.toTuple (LiquidParam.toTuple_injective d) inferInstance

/-- Homeomorphism between `LiquidParam d` and its underlying product space. -/
def LiquidParam.homeomorphTuple (d : ℕ) :
    LiquidParam d ≃ₜ (ℝ × ℝ × EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) × ℝ) where
  toFun := LiquidParam.toTuple
  invFun := LiquidParam.ofTuple
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := Isometry.continuous (f := LiquidParam.toTuple (d := d)) fun _ _ ↦ rfl
  continuous_invFun := ((Isometry.isUniformInducing
    (f := LiquidParam.toTuple (d := d)) fun _ _ ↦ rfl).isInducing).continuous_iff.mpr continuous_id

/-- Continuity of the coordinate projection `LiquidParam.tau`. -/
theorem LiquidParam.continuous_tau {d : ℕ} : Continuous (LiquidParam.tau (d := d)) :=
  show Continuous (fun θ ↦ (LiquidParam.homeomorphTuple d θ).1) from
    continuous_fst.comp (LiquidParam.homeomorphTuple d).continuous
/-- Continuity of the coordinate projection `LiquidParam.amp`. -/
theorem LiquidParam.continuous_amp {d : ℕ} : Continuous (LiquidParam.amp (d := d)) :=
  show Continuous (fun θ ↦ (LiquidParam.homeomorphTuple d θ).2.1) from
    continuous_fst.comp (continuous_snd.comp (LiquidParam.homeomorphTuple d).continuous)
/-- Continuity of the coordinate projection `LiquidParam.w`. -/
theorem LiquidParam.continuous_w {d : ℕ} : Continuous (LiquidParam.w (d := d)) :=
  show Continuous (fun θ ↦ (LiquidParam.homeomorphTuple d θ).2.2.1) from
    continuous_fst.comp (continuous_snd.comp
      (continuous_snd.comp (LiquidParam.homeomorphTuple d).continuous))
/-- Continuity of the coordinate projection `LiquidParam.b`. -/
theorem LiquidParam.continuous_b {d : ℕ} : Continuous (LiquidParam.b (d := d)) :=
  show Continuous (fun θ ↦ (LiquidParam.homeomorphTuple d θ).2.2.2.1) from
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp (LiquidParam.homeomorphTuple d).continuous)))
/-- Continuity of the coordinate projection `LiquidParam.w0`. -/
theorem LiquidParam.continuous_w0 {d : ℕ} : Continuous (LiquidParam.w0 (d := d)) :=
  show Continuous (fun θ ↦ (LiquidParam.homeomorphTuple d θ).2.2.2.2.1) from
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp (continuous_snd.comp (LiquidParam.homeomorphTuple d).continuous))))
/-- Continuity of the coordinate projection `LiquidParam.b0`. -/
theorem LiquidParam.continuous_b0 {d : ℕ} : Continuous (LiquidParam.b0 (d := d)) :=
  show Continuous (fun θ ↦ (LiquidParam.homeomorphTuple d θ).2.2.2.2.2) from
    continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp (continuous_snd.comp (LiquidParam.homeomorphTuple d).continuous))))

/-- Continuity of constructing a `LiquidParam d` from six continuous components. -/
theorem LiquidParam.continuous_mk {X : Type*} [TopologicalSpace X] {d : ℕ}
    {fτ fA fb fb0 : X → ℝ} {fw fw0 : X → EuclideanSpace ℝ (Fin d)}
    (hτ : Continuous fτ) (hA : Continuous fA) (hw : Continuous fw) (hb : Continuous fb)
    (hw0 : Continuous fw0) (hb0 : Continuous fb0) :
    Continuous (fun x ↦ LiquidParam.mk (fτ x) (fA x) (fw x) (fb x) (fw0 x) (fb0 x)) :=
  show Continuous (fun x ↦ (LiquidParam.homeomorphTuple d).symm
      (fτ x, fA x, fw x, fb x, fw0 x, fb0 x)) from
    (LiquidParam.homeomorphTuple d).symm.continuous.comp
      (hτ.prodMk (hA.prodMk (hw.prodMk (hb.prodMk (hw0.prodMk hb0)))))

/-! ### 2. Tensor-Product Patch Geometry and Local Affine Coordinates -/

/-- Spatial patch geometry with center $\mathbf{x}_k^c \in \mathbb{R}^d$ and diagonal scaling radii
$D_k = \mathrm{diag}(r_{k,1}, \dots, r_{k,d})$. -/
@[ext]
structure PatchGeom (d : ℕ) where
  /-- Patch center $\mathbf{x}_k^c$. -/
  center : EuclideanSpace ℝ (Fin d)
  /-- Diagonal scaling entries $r_{k,j}$ for $j \in \{0, \dots, d-1\}$. -/
  scale : Fin d → ℝ

/-- Nonsingularity of the diagonal scaling matrix $D_k$: every diagonal entry is nonzero. -/
def PatchGeom.IsNonsingular {d : ℕ} (P : PatchGeom d) : Prop := ∀ j : Fin d, P.scale j ≠ 0
lemma PatchGeom.isNonsingular_def {d : ℕ} (P : PatchGeom d) :
    P.IsNonsingular ↔ ∀ j : Fin d, P.scale j ≠ 0 := Iff.rfl
@[simp, grind =] lemma PatchGeom.isNonsingular_iff {d : ℕ} {P : PatchGeom d} :
    P.IsNonsingular ↔ ∀ j : Fin d, P.scale j ≠ 0 := Iff.rfl

/-- Strict positivity of every diagonal scaling radius $r_{k,j} > 0$. -/
def PatchGeom.HasPosScale {d : ℕ} (P : PatchGeom d) : Prop := ∀ j : Fin d, 0 < P.scale j
lemma PatchGeom.hasPosScale_def {d : ℕ} (P : PatchGeom d) :
    P.HasPosScale ↔ ∀ j : Fin d, 0 < P.scale j := Iff.rfl
@[simp, grind =] lemma PatchGeom.hasPosScale_iff {d : ℕ} {P : PatchGeom d} :
    P.HasPosScale ↔ ∀ j : Fin d, 0 < P.scale j := Iff.rfl

/-- Positive patch radii imply nonsingularity of the diagonal scaling. -/
theorem PatchGeom.HasPosScale.isNonsingular {d : ℕ} {P : PatchGeom d} (hP : P.HasPosScale) :
    P.IsNonsingular := fun j ↦ (hP j).ne'

/-- Local patch coordinate $\mathbf{z}_k(\mathbf{x}) = D_k^{-1}(\mathbf{x} - \mathbf{x}_k^c)$
with components $z_{k,j}(\mathbf{x}) = (x_j - x_{k,j}^c) / r_{k,j}$. -/
noncomputable def PatchGeom.localCoord {d : ℕ} (P : PatchGeom d)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j ↦ (x.ofLp j - P.center.ofLp j) / P.scale j
lemma PatchGeom.localCoord_def {d : ℕ} (P : PatchGeom d) (x : EuclideanSpace ℝ (Fin d)) :
    P.localCoord x = WithLp.toLp 2 fun j ↦ (x.ofLp j - P.center.ofLp j) / P.scale j := rfl
@[simp, grind =] lemma PatchGeom.localCoord_ofLp {d : ℕ} (P : PatchGeom d)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (P.localCoord x).ofLp j = (x.ofLp j - P.center.ofLp j) / P.scale j := rfl

/-- Inverse local patch coordinate map $\mathbf{z} \mapsto D_k \mathbf{z} + \mathbf{x}_k^c$. -/
noncomputable def PatchGeom.invLocalCoord {d : ℕ} (P : PatchGeom d)
    (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j ↦ P.scale j * z.ofLp j + P.center.ofLp j
lemma PatchGeom.invLocalCoord_def {d : ℕ} (P : PatchGeom d) (z : EuclideanSpace ℝ (Fin d)) :
    P.invLocalCoord z = WithLp.toLp 2 fun j ↦ P.scale j * z.ofLp j + P.center.ofLp j := rfl
@[simp, grind =] lemma PatchGeom.invLocalCoord_ofLp {d : ℕ} (P : PatchGeom d)
    (z : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (P.invLocalCoord z).ofLp j = P.scale j * z.ofLp j + P.center.ofLp j := rfl

/-- Left inverse identity `P.invLocalCoord (P.localCoord x) = x` when `P` is nonsingular. -/
theorem PatchGeom.invLocalCoord_localCoord {d : ℕ} {P : PatchGeom d} (hP : P.IsNonsingular)
    (x : EuclideanSpace ℝ (Fin d)) : P.invLocalCoord (P.localCoord x) = x := by
  ext j; simp [mul_div_cancel₀ _ (hP j), sub_add_cancel]

/-- Right inverse identity `P.localCoord (P.invLocalCoord z) = z` when `P` is nonsingular. -/
theorem PatchGeom.localCoord_invLocalCoord {d : ℕ} {P : PatchGeom d} (hP : P.IsNonsingular)
    (z : EuclideanSpace ℝ (Fin d)) : P.localCoord (P.invLocalCoord z) = z := by
  ext j; simp [add_sub_cancel_right, mul_div_cancel_left₀ _ (hP j)]

/-- `PatchGeom.localCoord` is continuous for every `P : PatchGeom d`. -/
theorem PatchGeom.continuous_localCoord {d : ℕ} (P : PatchGeom d) : Continuous P.localCoord := by
  rw [funext P.localCoord_def]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
  exact (((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).sub continuous_const).div_const _

/-- `PatchGeom.invLocalCoord` is continuous for every `P : PatchGeom d`. -/
theorem PatchGeom.continuous_invLocalCoord {d : ℕ} (P : PatchGeom d) :
    Continuous P.invLocalCoord := by
  rw [funext P.invLocalCoord_def]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
  exact (continuous_const.mul ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _))).add
    continuous_const

/-- Nonsingular local patch coordinate packaged as an invertible real affine equivalence
`EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)`. -/
noncomputable def PatchGeom.localAffineEquiv {d : ℕ} {P : PatchGeom d} (hP : P.IsNonsingular) :
    EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun := P.localCoord
  invFun := P.invLocalCoord
  left_inv := P.invLocalCoord_localCoord hP
  right_inv := P.localCoord_invLocalCoord hP
  linear :=
    { toFun := fun v ↦ WithLp.toLp 2 fun j ↦ v.ofLp j / P.scale j
      map_add' := fun u v ↦ by ext j; simp [add_div]
      map_smul' := fun c v ↦ by ext j; simp [mul_div_assoc]
      invFun := fun v ↦ WithLp.toLp 2 fun j ↦ P.scale j * v.ofLp j
      left_inv := fun v ↦ by ext j; simp [mul_div_cancel₀ _ (hP j)]
      right_inv := fun v ↦ by ext j; simp [mul_div_cancel_left₀ _ (hP j)] }
  map_vadd' p v := by
    ext j
    change ((v +ᵥ p).ofLp j - P.center.ofLp j) / P.scale j =
      v.ofLp j / P.scale j + (p.ofLp j - P.center.ofLp j) / P.scale j
    simp only [vadd_eq_add, PiLp.add_apply]; ring

@[simp, grind =] lemma PatchGeom.localAffineEquiv_apply {d : ℕ} {P : PatchGeom d}
    (hP : P.IsNonsingular) (x : EuclideanSpace ℝ (Fin d)) :
    P.localAffineEquiv hP x = P.localCoord x := rfl

@[simp, grind =] lemma PatchGeom.localAffineEquiv_symm_apply {d : ℕ} {P : PatchGeom d}
    (hP : P.IsNonsingular) (z : EuclideanSpace ℝ (Fin d)) :
    (P.localAffineEquiv hP).symm z = P.invLocalCoord z := rfl

/-! ### 3. Removable-Limit Duhamel Kernel $\eta_0$ and Higher Rate Derivatives $\eta_m$ -/

/-- Removable-limit Duhamel kernel $\eta_0(\alpha, t) = (1 - e^{-\alpha t}) / \alpha$ for
$\alpha \neq 0$ and $\eta_0(0, t) = t$. -/
noncomputable def eta0 (α t : ℝ) : ℝ := if α = 0 then t else (1 - Real.exp (-α * t)) / α
lemma eta0_def (α t : ℝ) : eta0 α t = if α = 0 then t else (1 - Real.exp (-α * t)) / α := rfl
@[simp, grind =] theorem eta0_zero_left (t : ℝ) : eta0 0 t = t := by simp [eta0_def]
@[simp, grind =] theorem eta0_zero_right (α : ℝ) : eta0 α 0 = 0 := by
  by_cases hα : α = 0 <;> simp [eta0_def, hα]

/-- Explicit quotient formula for `eta0 α t` away from `α = 0`. -/
theorem eta0_of_ne_zero {α : ℝ} (hα : α ≠ 0) (t : ℝ) :
    eta0 α t = (1 - Real.exp (-α * t)) / α := by simp [eta0_def, hα]

/-- Exact algebraic clearing identity $\alpha \eta_0(\alpha, t) = 1 - e^{-\alpha t}$ valid for all
$\alpha, t \in \mathbb{R}$, including the removable point $\alpha = 0$. -/
@[simp, grind =] theorem mul_eta0 (α t : ℝ) : α * eta0 α t = 1 - Real.exp (-α * t) := by
  by_cases hα : α = 0
  · subst hα; simp
  · rw [eta0_of_ne_zero hα, mul_div_cancel₀ _ hα]

/-- Integral representation $\eta_0(\alpha, t) = \int_0^t e^{-\alpha s}\,ds$ valid for all
$\alpha, t \in \mathbb{R}$. -/
theorem eta0_eq_integral (α t : ℝ) :
    eta0 α t = ∫ s in (0 : ℝ)..t, Real.exp (-α * s) := by
  by_cases hα : α = 0
  · subst hα; simp
  · have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun u ↦ -Real.exp (-α * u) / α) (Real.exp (-α * s)) s := fun s _ ↦ by
      have h1 : HasDerivAt (fun u ↦ -α * u) (-α) s := by
        simpa using (hasDerivAt_id s).const_mul (-α)
      convert (h1.exp.neg.div_const α) using 1; field_simp [hα]
    have hint : IntervalIntegrable (fun s ↦ Real.exp (-α * s)) MeasureTheory.volume 0 t :=
      (Continuous.comp Real.continuous_exp (continuous_const.mul continuous_id)).intervalIntegrable
        0 t
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, eta0_of_ne_zero hα]
    simp only [mul_zero, Real.exp_zero]; ring

/-- Higher-order $\alpha$-derivative $\eta_m(\alpha, t) = \partial_\alpha^m \eta_0(\alpha, t)$
for $m \in \mathbb{N}$. -/
noncomputable def etaDeriv (m : ℕ) (α t : ℝ) : ℝ := iteratedDeriv m (fun a ↦ eta0 a t) α
lemma etaDeriv_def (m : ℕ) (α t : ℝ) : etaDeriv m α t = iteratedDeriv m (fun a ↦ eta0 a t) α := rfl
@[simp, grind =] theorem etaDeriv_zero (α t : ℝ) : etaDeriv 0 α t = eta0 α t := by
  simp [etaDeriv_def]

private lemma hasDerivAt_integral_neg_pow_exp (m : ℕ) (α₀ t : ℝ) :
    HasDerivAt (fun α ↦ ∫ s in (0 : ℝ)..t, (-s) ^ m * Real.exp (-α * s))
      (∫ s in (0 : ℝ)..t, (-s) ^ (m + 1) * Real.exp (-α₀ * s)) α₀ := by
  let F : ℝ → ℝ → ℝ := fun α s ↦ (-s) ^ m * Real.exp (-α * s)
  let F' : ℝ → ℝ → ℝ := fun α s ↦ (-s) ^ (m + 1) * Real.exp (-α * s)
  let B : ℝ → ℝ := fun s ↦ |s| ^ (m + 1) * Real.exp ((|α₀| + 1) * |s|)
  have hB_cont : Continuous B := (continuous_abs.pow (m + 1)).mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_abs))
  have hderiv_pt : ∀ s : ℝ, ∀ α : ℝ, HasDerivAt (fun a ↦ F a s) (F' α s) α := fun s α ↦ by
    have hlin : HasDerivAt (fun a ↦ -a * s) (-s) α := by
      simpa [neg_mul] using ((hasDerivAt_id α).neg.mul_const s)
    convert (hlin.exp.const_mul ((-s) ^ m)) using 1; simp only [F', pow_succ]; ring
  have hbound : ∀ s : ℝ, ∀ α ∈ Metric.ball α₀ 1, ‖F' α s‖ ≤ B s := fun s α hα ↦ by
    have hα_abs : |α| ≤ |α₀| + 1 := by
      have hd : |α - α₀| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hα
      linarith [abs_sub_abs_le_abs_sub α α₀]
    simp only [F', B, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg (abs_nonneg s) _)
    calc
      -α * s ≤ |-α * s| := le_abs_self _
      _ = |α| * |s| := by rw [abs_mul, abs_neg]
      _ ≤ (|α₀| + 1) * |s| := mul_le_mul_of_nonneg_right hα_abs (abs_nonneg s)
  have hIoc (a b : ℝ) :
      HasDerivAt (fun α ↦ ∫ s in Set.Ioc a b, F α s) (∫ s in Set.Ioc a b, F' α₀ s) α₀ := by
    let μ := MeasureTheory.volume.restrict (Set.Ioc a b)
    have : MeasureTheory.IsFiniteMeasure μ := ⟨by
      rw [MeasureTheory.Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    have hc (k : ℕ) : Continuous (fun s : ℝ ↦ (-s) ^ k * Real.exp (-α₀ * s)) :=
      (continuous_neg.pow k).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (F' := F')
      (bound := B) (Metric.ball_mem_nhds α₀ zero_lt_one)
      (Filter.Eventually.of_forall fun α ↦
        ((continuous_neg.pow m).mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable)
      (hc m).integrableOn_Ioc (hc (m + 1)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun s α hα ↦ hbound s α hα)
      hB_cont.integrableOn_Ioc
      (Filter.Eventually.of_forall fun s α _ ↦ hderiv_pt s α)).2
  rcases le_total 0 t with ht | ht
  · simp only [intervalIntegral.integral_of_le ht]; exact hIoc 0 t
  · simp only [intervalIntegral.integral_of_ge ht]; exact (hIoc t 0).fun_neg

/-- Exact integral formula $\eta_m(\alpha, t) = \int_0^t (-s)^m e^{-\alpha s}\,ds$ for all
$m \in \mathbb{N}$ and $\alpha, t \in \mathbb{R}$. -/
theorem etaDeriv_eq_integral (m : ℕ) (α t : ℝ) :
    etaDeriv m α t = ∫ s in (0 : ℝ)..t, (-s) ^ m * Real.exp (-α * s) := by
  rw [etaDeriv_def]
  induction m generalizing α with
  | zero => simpa using eta0_eq_integral α t
  | succ m ih =>
    rw [iteratedDeriv_succ, funext fun a ↦ ih a]
    exact (hasDerivAt_integral_neg_pow_exp m α t).deriv

/-- Stepwise derivative rule $\partial_\alpha \eta_m(\alpha, t) = \eta_{m+1}(\alpha, t)$. -/
theorem hasDerivAt_etaDeriv_alpha (m : ℕ) (α t : ℝ) :
    HasDerivAt (fun a ↦ etaDeriv m a t) (etaDeriv (m + 1) α t) α := by
  rw [funext fun a ↦ etaDeriv_eq_integral m a t, etaDeriv_eq_integral (m + 1) α t]
  exact hasDerivAt_integral_neg_pow_exp m α t

/-- Rate derivative of `eta0` is `etaDeriv 1`. -/
theorem hasDerivAt_eta0_alpha (α t : ℝ) :
    HasDerivAt (fun a ↦ eta0 a t) (etaDeriv 1 α t) α := by
  simpa using hasDerivAt_etaDeriv_alpha 0 α t

/-- Time derivative $\partial_t \eta_0(\alpha, t) = e^{-\alpha t}$ for all
$\alpha, t \in \mathbb{R}$. -/
theorem hasDerivAt_eta0_time (α t : ℝ) :
    HasDerivAt (fun τ ↦ eta0 α τ) (Real.exp (-α * t)) t := by
  rw [funext fun τ ↦ eta0_eq_integral α τ]
  have hcont : Continuous (fun s : ℝ ↦ Real.exp (-α * s)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
    (hcont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds t)) hcont.continuousAt

/-- Rescaled unit-interval representation
$\eta_m(\alpha, t) = (-1)^m t^{m+1} \int_0^1 u^m e^{-\alpha t u}\,du$. -/
theorem etaDeriv_eq_unit_integral (m : ℕ) (α t : ℝ) :
    etaDeriv m α t =
      (-1 : ℝ) ^ m * t ^ (m + 1) * ∫ u in (0 : ℝ)..1, u ^ m * Real.exp (-(α * t) * u) := by
  rw [etaDeriv_eq_integral]
  by_cases ht : t = 0
  · subst ht; simp
  · have hchg := intervalIntegral.integral_comp_mul_right
      (fun s : ℝ ↦ (-s) ^ m * Real.exp (-α * s)) (a := (0 : ℝ)) (b := 1) ht
    simp only [zero_mul, one_mul, smul_eq_mul] at hchg
    have hmul : ∫ s in (0 : ℝ)..t, (-s) ^ m * Real.exp (-α * s) =
        t * ∫ x in (0 : ℝ)..1, (-(x * t)) ^ m * Real.exp (-α * (x * t)) := by
      rw [hchg, mul_inv_cancel_left₀ ht]
    rw [hmul]
    calc
      t * ∫ x in (0 : ℝ)..1, (-(x * t)) ^ m * Real.exp (-α * (x * t))
        = t * ∫ x in (0 : ℝ)..1,
            ((-1 : ℝ) ^ m * t ^ m) * (x ^ m * Real.exp (-(α * t) * x)) := by
          congr 1; refine intervalIntegral.integral_congr fun x _ ↦ ?_
          rw [show -(x * t) = (-1 : ℝ) * t * x by ring, mul_pow, mul_pow]; ring_nf
      _ = (-1 : ℝ) ^ m * t ^ (m + 1) *
            ∫ u in (0 : ℝ)..1, u ^ m * Real.exp (-(α * t) * u) := by
          rw [intervalIntegral.integral_const_mul]; ring

/-- Closed-form Taylor removable limit
$\eta_m(0, t) = (-1)^m t^{m+1} / (m + 1)$ at $\alpha = 0$. -/
theorem etaDeriv_zero_alpha (m : ℕ) (t : ℝ) :
    etaDeriv m 0 t = (-1 : ℝ) ^ m * t ^ (m + 1) / ((m : ℝ) + 1) := by
  rw [etaDeriv_eq_unit_integral]
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one, integral_pow, one_pow,
    zero_pow (Nat.succ_ne_zero m), sub_zero]
  ring

/-- Removable-limit value $\eta_1(0, t) = -t^2 / 2$. -/
@[simp, grind =]
theorem etaDeriv_one_zero_alpha (t : ℝ) : etaDeriv 1 0 t = -t ^ 2 / 2 := by
  rw [etaDeriv_zero_alpha]; norm_num

/-- Removable-limit value $\eta_2(0, t) = t^3 / 3$. -/
@[simp, grind =]
theorem etaDeriv_two_zero_alpha (t : ℝ) : etaDeriv 2 0 t = t ^ 3 / 3 := by
  rw [etaDeriv_zero_alpha]; norm_num

/-- Joint continuity of $(\alpha, t) \mapsto \eta_m(\alpha, t)$ on
$\mathbb{R} \times \mathbb{R}$. -/
theorem continuous_etaDeriv (m : ℕ) : Continuous (fun p : ℝ × ℝ ↦ etaDeriv m p.1 p.2) := by
  have hunit : Continuous (fun z : ℝ ↦ ∫ u in (0 : ℝ)..1, u ^ m * Real.exp (-z * u)) := by
    simp only [intervalIntegral.integral_of_le zero_le_one]
    let μ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)
    have : MeasureTheory.IsFiniteMeasure μ := ⟨by
      rw [MeasureTheory.Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    rw [continuous_iff_continuousAt]; intro z₀
    refine MeasureTheory.continuousAt_of_dominated
      (bound := fun _ ↦ Real.exp (|z₀| + 1)) ?_ ?_ (MeasureTheory.integrable_const _) ?_
    · exact Filter.Eventually.of_forall fun z ↦
        ((continuous_id.pow m).mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds z₀ zero_lt_one] with z hz
      have hz_abs : |z| ≤ |z₀| + 1 := by
        have hd : |z - z₀| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hz
        linarith [abs_sub_abs_le_abs_sub z z₀]
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u hu
      simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hu.1.le,
        abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-z * u) ≤ Real.exp (|z₀| + 1) := Real.exp_le_exp.mpr <|
        (le_abs_self _).trans <| by
          rw [abs_mul, abs_neg, abs_of_nonneg hu.1.le]
          exact (mul_le_mul hz_abs hu.2 hu.1.le (by positivity)).trans_eq (mul_one _)
      exact (mul_le_mul (pow_le_one₀ hu.1.le hu.2) hexp (Real.exp_pos _).le
        zero_le_one).trans_eq (one_mul _)
    · exact Filter.Eventually.of_forall fun u ↦
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_neg.mul continuous_const))).continuousAt
  rw [funext fun p : ℝ × ℝ ↦ etaDeriv_eq_unit_integral m p.1 p.2]
  exact (continuous_const.mul (continuous_snd.pow (m + 1))).mul
    (hunit.comp (continuous_fst.mul continuous_snd))

/-- Joint continuity of $(\alpha, t) \mapsto \eta_0(\alpha, t)$ on
$\mathbb{R} \times \mathbb{R}$. -/
theorem continuous_eta0 : Continuous (fun p : ℝ × ℝ ↦ eta0 p.1 p.2) := by
  simpa using continuous_etaDeriv 0

/-! ### 4. Shared Closed-Form Liquid Primitive and Separable Subfamily -/

/-- Spatial ridge profile $g_\theta(\mathbf{x}) = \tanh(\mathbf{w}^\top \zeta(\mathbf{x}) + b)$. -/
noncomputable def ridgeG {d : ℕ} (θ : LiquidParam d)
    (ζ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := Real.tanh (⟪θ.w, ζ x⟫ + θ.b)
lemma ridgeG_def {d : ℕ} (θ : LiquidParam d)
    (ζ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ridgeG θ ζ x = Real.tanh (⟪θ.w, ζ x⟫ + θ.b) := rfl

/-- Initial trace ridge profile
$h^0_\theta(\mathbf{x}) = \tanh((\mathbf{w}^0)^\top \zeta(\mathbf{x}) + b^0)$. -/
noncomputable def ridgeH0 {d : ℕ} (θ : LiquidParam d)
    (ζ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := Real.tanh (⟪θ.w0, ζ x⟫ + θ.b0)
lemma ridgeH0_def {d : ℕ} (θ : LiquidParam d)
    (ζ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ridgeH0 θ ζ x = Real.tanh (⟪θ.w0, ζ x⟫ + θ.b0) := rfl

/-- Spatially varying relaxation rate
$\alpha_\theta(\mathbf{x}) = \tau^{-1} + g_\theta(\mathbf{x})$. -/
noncomputable def liquidRate {d : ℕ} (θ : LiquidParam d)
    (ζ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := θ.tau⁻¹ + ridgeG θ ζ x
lemma liquidRate_def {d : ℕ} (θ : LiquidParam d)
    (ζ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : liquidRate θ ζ x = θ.tau⁻¹ + ridgeG θ ζ x := rfl

/-- Local steady-state response
$s_\theta(\mathbf{x}) = g_\theta(\mathbf{x}) A / \alpha_\theta(\mathbf{x})$. -/
noncomputable def steadyResponse {d : ℕ} (θ : LiquidParam d)
    (ζ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := ridgeG θ ζ x * θ.amp / liquidRate θ ζ x
lemma steadyResponse_def {d : ℕ} (θ : LiquidParam d)
    (ζ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    steadyResponse θ ζ x = ridgeG θ ζ x * θ.amp / liquidRate θ ζ x := rfl

/-- Exponential relaxation factor $E_\theta(\mathbf{x}, t) = \exp(-\alpha_\theta(\mathbf{x}) t)$. -/
noncomputable def expFactor {d : ℕ} (θ : LiquidParam d)
    (ζ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ := Real.exp (-liquidRate θ ζ x * t)
lemma expFactor_def {d : ℕ} (θ : LiquidParam d)
    (ζ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    expFactor θ ζ x t = Real.exp (-liquidRate θ ζ x * t) := rfl

/-- Closed-form Duhamel evaluation of the frozen liquid feature primitive:
$\phi_\theta(\mathbf{x}, t) = h^0_\theta(\mathbf{x}) e^{-\alpha_\theta(\mathbf{x}) t} +
g_\theta(\mathbf{x}) A \eta_0(\alpha_\theta(\mathbf{x}), t)$. -/
noncomputable def liquidFeature {d : ℕ} (θ : LiquidParam d)
    (ζ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  ridgeH0 θ ζ x * expFactor θ ζ x t + ridgeG θ ζ x * θ.amp * eta0 (liquidRate θ ζ x) t
lemma liquidFeature_def {d : ℕ} (θ : LiquidParam d)
    (ζ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    liquidFeature θ ζ x t =
      ridgeH0 θ ζ x * expFactor θ ζ x t + ridgeG θ ζ x * θ.amp * eta0 (liquidRate θ ζ x) t := rfl

private lemma continuous_tanh_real : Continuous Real.tanh := by
  rw [funext Real.tanh_eq]
  exact (Real.continuous_exp.sub (Real.continuous_exp.comp continuous_neg)).div
    (Real.continuous_exp.add (Real.continuous_exp.comp continuous_neg)) fun x ↦ by positivity

/-- Space-time continuity of `liquidFeature θ ζ` whenever the coordinate chart `ζ` is
continuous. -/
theorem continuous_liquidFeature {d : ℕ} (θ : LiquidParam d)
    {ζ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hζ : Continuous ζ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ liquidFeature θ ζ p.1 p.2) := by
  have hg : Continuous (ridgeG θ ζ) :=
    continuous_tanh_real.comp ((continuous_const.inner hζ).add continuous_const)
  have hh0 : Continuous (ridgeH0 θ ζ) :=
    continuous_tanh_real.comp ((continuous_const.inner hζ).add continuous_const)
  have hα : Continuous (liquidRate θ ζ) := continuous_const.add hg
  have hE : Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ expFactor θ ζ p.1 p.2) :=
    Real.continuous_exp.comp ((hα.comp continuous_fst).neg.mul continuous_snd)
  have heta : Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ eta0 (liquidRate θ ζ p.1) p.2) :=
    continuous_eta0.comp ((hα.comp continuous_fst).prodMk continuous_snd)
  exact ((hh0.comp continuous_fst).mul hE).add
    (((hg.comp continuous_fst).mul continuous_const).mul heta)

/-- Admissible separable parameter slice
$\{(\tau, A_0, \mathbf{0}, 0, \mathbf{w}^0, b^0) : \tau \in [\tau_{\min}, \tau_{\max}],
(\mathbf{w}^0, b^0) \in \mathbb{R}^d \times \mathbb{R}\}$. -/
def separableSlice (d : ℕ) (tauMin tauMax amp0 : ℝ) : Set (LiquidParam d) :=
  {θ : LiquidParam d | θ.tau ∈ Set.Icc tauMin tauMax ∧ θ.amp = amp0 ∧ θ.w = 0 ∧ θ.b = 0}
lemma separableSlice_def (d : ℕ) (tauMin tauMax amp0 : ℝ) :
    separableSlice d tauMin tauMax amp0 =
      {θ : LiquidParam d | θ.tau ∈ Set.Icc tauMin tauMax ∧ θ.amp = amp0 ∧ θ.w = 0 ∧ θ.b = 0} :=
  rfl
@[simp, grind =] lemma mem_separableSlice_iff {d : ℕ} {tauMin tauMax amp0 : ℝ}
    {θ : LiquidParam d} :
    θ ∈ separableSlice d tauMin tauMax amp0 ↔
      θ.tau ∈ Set.Icc tauMin tauMax ∧ θ.amp = amp0 ∧ θ.w = 0 ∧ θ.b = 0 := Iff.rfl

/-- Constructor placing $(\tau, A_0, \mathbf{0}, 0, \mathbf{w}^0, b^0)$ into `LiquidParam d`. -/
def mkSliceParam {d : ℕ} (tau amp0 : ℝ) (w0 : EuclideanSpace ℝ (Fin d)) (b0 : ℝ) :
    LiquidParam d := ⟨tau, amp0, 0, 0, w0, b0⟩
lemma mkSliceParam_def {d : ℕ} (tau amp0 : ℝ) (w0 : EuclideanSpace ℝ (Fin d)) (b0 : ℝ) :
    mkSliceParam tau amp0 w0 b0 = ⟨tau, amp0, 0, 0, w0, b0⟩ := rfl
@[simp, grind =] lemma mkSliceParam_tau {d : ℕ} (tau amp0 : ℝ) (w0 : EuclideanSpace ℝ (Fin d))
    (b0 : ℝ) : (mkSliceParam tau amp0 w0 b0).tau = tau := rfl
@[simp, grind =] lemma mkSliceParam_amp {d : ℕ} (tau amp0 : ℝ) (w0 : EuclideanSpace ℝ (Fin d))
    (b0 : ℝ) : (mkSliceParam tau amp0 w0 b0).amp = amp0 := rfl
@[simp, grind =] lemma mkSliceParam_w {d : ℕ} (tau amp0 : ℝ) (w0 : EuclideanSpace ℝ (Fin d))
    (b0 : ℝ) : (mkSliceParam tau amp0 w0 b0).w = 0 := rfl
@[simp, grind =] lemma mkSliceParam_b {d : ℕ} (tau amp0 : ℝ) (w0 : EuclideanSpace ℝ (Fin d))
    (b0 : ℝ) : (mkSliceParam tau amp0 w0 b0).b = 0 := rfl
@[simp, grind =] lemma mkSliceParam_w0 {d : ℕ} (tau amp0 : ℝ) (w0 : EuclideanSpace ℝ (Fin d))
    (b0 : ℝ) : (mkSliceParam tau amp0 w0 b0).w0 = w0 := rfl
@[simp, grind =] lemma mkSliceParam_b0 {d : ℕ} (tau amp0 : ℝ) (w0 : EuclideanSpace ℝ (Fin d))
    (b0 : ℝ) : (mkSliceParam tau amp0 w0 b0).b0 = b0 := rfl

/-- `mkSliceParam tau amp0 w0 b0` belongs to `separableSlice` whenever `tau ∈ [tauMin, tauMax]`. -/
theorem mkSliceParam_mem_separableSlice {d : ℕ} {tau tauMin tauMax amp0 : ℝ}
    (htau : tau ∈ Set.Icc tauMin tauMax) (w0 : EuclideanSpace ℝ (Fin d)) (b0 : ℝ) :
    mkSliceParam tau amp0 w0 b0 ∈ separableSlice d tauMin tauMax amp0 := ⟨htau, rfl, rfl, rfl⟩

/-- On the parameter slice $\mathbf{w} = \mathbf{0}, b = 0$, $g_\theta$ vanishes identically. -/
theorem ridgeG_eq_zero_of_slice {d : ℕ} {θ : LiquidParam d} (hw : θ.w = 0) (hb : θ.b = 0)
    (ζ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    ridgeG θ ζ x = 0 := by simp [ridgeG_def, hw, hb]

/-- On the parameter slice $\mathbf{w} = \mathbf{0}, b = 0$, $s_\theta$ vanishes identically. -/
theorem steadyResponse_eq_zero_of_slice {d : ℕ} {θ : LiquidParam d} (hw : θ.w = 0) (hb : θ.b = 0)
    (ζ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    steadyResponse θ ζ x = 0 := by simp [steadyResponse_def, ridgeG_eq_zero_of_slice hw hb]

/-- On the parameter slice $\mathbf{w} = \mathbf{0}, b = 0$, the exponential factor reduces to
$E_\theta(\mathbf{x}, t) = e^{-t / \tau}$. -/
theorem expFactor_eq_of_slice {d : ℕ} {θ : LiquidParam d} (hw : θ.w = 0) (hb : θ.b = 0)
    (ζ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d))
    (t : ℝ) : expFactor θ ζ x t = Real.exp (-t / θ.tau) := by
  rw [expFactor_def, liquidRate_def, ridgeG_eq_zero_of_slice hw hb, add_zero]; congr 1; ring

/-- On the parameter slice $\mathbf{w} = \mathbf{0}, b = 0$, the closed-form liquid feature
reduces to $\tanh((\mathbf{w}^0)^\top \zeta(\mathbf{x}) + b^0) e^{-t / \tau}$, independent of
$A$. -/
theorem liquidFeature_eq_of_slice {d : ℕ} {θ : LiquidParam d} (hw : θ.w = 0) (hb : θ.b = 0)
    (ζ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d))
    (t : ℝ) :
    liquidFeature θ ζ x t = Real.tanh (⟪θ.w0, ζ x⟫ + θ.b0) * Real.exp (-t / θ.tau) := by
  rw [liquidFeature_def, ridgeH0_def, expFactor_eq_of_slice hw hb,
    ridgeG_eq_zero_of_slice hw hb, zero_mul, zero_mul, add_zero]

/-! ### 5. Local/Global Readout Ansatzes and Deterministic Trial Spaces on $Q$ -/

/-- Localized L-RFM trial function $\Phi^{\mathrm{loc}}_{i,k}(\mathbf{x}, t) =
\psi_k(\mathbf{x}) \phi_{\theta_{i,k}, k}(\mathbf{x}, t)$. -/
noncomputable def localTrialFun {d : ℕ} (ψk : EuclideanSpace ℝ (Fin d) → ℝ) (Pk : PatchGeom d)
    (θ : LiquidParam d) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  ψk x * liquidFeature θ Pk.localCoord x t
lemma localTrialFun_def {d : ℕ} (ψk : EuclideanSpace ℝ (Fin d) → ℝ) (Pk : PatchGeom d)
    (θ : LiquidParam d) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    localTrialFun ψk Pk θ x t = ψk x * liquidFeature θ Pk.localCoord x t := rfl

/-- L-RFM-Local linear readout
$u_{\mathrm{L\text{-}RFM\text{-}Local}}(\mathbf{x}, t) =
\sum_{k=1}^K \psi_k(\mathbf{x}) \sum_{i=1}^M c_{i,k} \phi_{\theta_{i,k}, k}(\mathbf{x}, t)$. -/
noncomputable def localReadout {d K M : ℕ} (ψ : Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Fin K → PatchGeom d) (θ : Fin M → Fin K → LiquidParam d) (c : Fin M → Fin K → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  ∑ k : Fin K, ψ k x * ∑ i : Fin M, c i k * liquidFeature (θ i k) (P k).localCoord x t
lemma localReadout_def {d K M : ℕ} (ψ : Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Fin K → PatchGeom d) (θ : Fin M → Fin K → LiquidParam d) (c : Fin M → Fin K → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    localReadout ψ P θ c x t =
      ∑ k : Fin K, ψ k x * ∑ i : Fin M, c i k * liquidFeature (θ i k) (P k).localCoord x t := rfl

/-- L-RFM-Global linear readout
$u_{\mathrm{L\text{-}RFM\text{-}Global}}(\mathbf{x}, t) =
\sum_{i=1}^P c_i \phi_{\theta_i}(\mathbf{x}, t)$. -/
noncomputable def globalReadout {d P : ℕ}
    (zGlob : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ : Fin P → LiquidParam d) (c : Fin P → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  ∑ i : Fin P, c i * liquidFeature (θ i) zGlob x t
lemma globalReadout_def {d P : ℕ} (zGlob : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ : Fin P → LiquidParam d) (c : Fin P → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    globalReadout zGlob θ c x t = ∑ i : Fin P, c i * liquidFeature (θ i) zGlob x t := rfl

/-- Real-block complex readout $u(\mathbf{x}, t) = \sum_q c_q^R \Phi_q(\mathbf{x}, t) +
\mathrm{i} \sum_q c_q^I \Phi_q(\mathbf{x}, t)$ for complex-valued evolutionary PDEs. -/
def complexReadout {α : Type*} {P : ℕ} (Φ : Fin P → α → ℝ) (cR cI : Fin P → ℝ) (p : α) : ℂ :=
  ((∑ q : Fin P, cR q * Φ q p : ℝ) : ℂ) + Complex.I * ((∑ q : Fin P, cI q * Φ q p : ℝ) : ℂ)
lemma complexReadout_def {α : Type*} {P : ℕ} (Φ : Fin P → α → ℝ) (cR cI : Fin P → ℝ) (p : α) :
    complexReadout Φ cR cI p = ((∑ q : Fin P, cR q * Φ q p : ℝ) : ℂ) +
      Complex.I * ((∑ q : Fin P, cI q * Φ q p : ℝ) : ℂ) := rfl

/-- Closed space-time cylinder $Q = \overline{\Omega} \times [0, T]$. -/
def spaceTimeCylinder {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ) :
    Set (EuclideanSpace ℝ (Fin d) × ℝ) := closure Ω ×ˢ Set.Icc 0 T
lemma spaceTimeCylinder_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ) :
    spaceTimeCylinder Ω T = closure Ω ×ˢ Set.Icc 0 T := rfl
@[simp, grind =] lemma mem_spaceTimeCylinder_iff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {T : ℝ} {p : EuclideanSpace ℝ (Fin d) × ℝ} :
    p ∈ spaceTimeCylinder Ω T ↔ p.1 ∈ closure Ω ∧ p.2 ∈ Set.Icc 0 T := Set.mem_prod

/-- Global liquid feature restricted to $Q = \overline{\Omega} \times [0, T]$ in
$C(Q, \mathbb{R})$. -/
noncomputable def globalFeatureOnCylinder {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    {zGlob : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hz : Continuous zGlob)
    (θ : LiquidParam d) : C(spaceTimeCylinder Ω T, ℝ) :=
  ⟨fun q ↦ liquidFeature θ zGlob q.1.1 q.1.2,
    (continuous_liquidFeature θ hz).comp continuous_subtype_val⟩
@[simp, grind =] lemma globalFeatureOnCylinder_apply {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (T : ℝ) {zGlob : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hz : Continuous zGlob)
    (θ : LiquidParam d) (q : spaceTimeCylinder Ω T) :
    globalFeatureOnCylinder Ω T hz θ q = liquidFeature θ zGlob q.1.1 q.1.2 := rfl

/-- PoU-localized liquid feature $\psi_k(\mathbf{x}) \phi_{\theta, k}(\mathbf{x}, t)$ in
$C(Q, \mathbb{R})$. -/
noncomputable def localFeatureOnCylinder {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (ψk : C(closure Ω, ℝ)) (Pk : PatchGeom d) (θ : LiquidParam d) :
    C(spaceTimeCylinder Ω T, ℝ) :=
  ⟨fun q ↦ ψk ⟨q.1.1, q.2.1⟩ * liquidFeature θ Pk.localCoord q.1.1 q.1.2,
    (ψk.continuous.comp (continuous_fst.comp continuous_subtype_val |>.subtype_mk
      fun q ↦ q.2.1)).mul
      ((continuous_liquidFeature θ Pk.continuous_localCoord).comp continuous_subtype_val)⟩
@[simp, grind =] lemma localFeatureOnCylinder_apply {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (T : ℝ) (ψk : C(closure Ω, ℝ)) (Pk : PatchGeom d) (θ : LiquidParam d)
    (q : spaceTimeCylinder Ω T) :
    localFeatureOnCylinder Ω T ψk Pk θ q =
      ψk ⟨q.1.1, q.2.1⟩ * liquidFeature θ Pk.localCoord q.1.1 q.1.2 := rfl

/-- Deterministic global L-RFM trial space
$\mathcal{A}_{\mathrm{glob}} = \bigcup_{P \ge 1} \bigl\{\sum_{i=1}^P c_i \phi_{\theta_i} :
c_i \in \mathbb{R},\ \theta_i \in \Theta_{\mathrm{glob}}\bigr\} \subseteq C(Q, \mathbb{R})$. -/
def globalTrialSpace {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    {zGlob : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hz : Continuous zGlob)
    (Θglob : Set (LiquidParam d)) : Set C(spaceTimeCylinder Ω T, ℝ) :=
  ⋃ (P : ℕ) (_ : 1 ≤ P),
    {u | ∃ (c : Fin P → ℝ) (θ : Fin P → LiquidParam d),
      (∀ i, θ i ∈ Θglob) ∧ u = ∑ i : Fin P, c i • globalFeatureOnCylinder Ω T hz (θ i)}

lemma globalTrialSpace_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    {zGlob : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hz : Continuous zGlob)
    (Θglob : Set (LiquidParam d)) :
    globalTrialSpace Ω T hz Θglob = ⋃ (P : ℕ) (_ : 1 ≤ P),
      {u | ∃ (c : Fin P → ℝ) (θ : Fin P → LiquidParam d),
        (∀ i, θ i ∈ Θglob) ∧ u = ∑ i : Fin P, c i • globalFeatureOnCylinder Ω T hz (θ i)} := rfl

/-- Deterministic PoU-localized L-RFM trial space
$\mathcal{A}_{\mathrm{loc}} = \bigcup_{M \ge 1} \bigl\{\sum_{k=1}^K \sum_{i=1}^M c_{i,k} \psi_k
\phi_{\theta_{i,k}, k} : c_{i,k} \in \mathbb{R},\ \theta_{i,k} \in \Theta_k\bigr\} \subseteq
C(Q, \mathbb{R})$. -/
def localTrialSpace {d K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (ψ : Fin K → C(closure Ω, ℝ)) (P : Fin K → PatchGeom d)
    (Θ : Fin K → Set (LiquidParam d)) : Set C(spaceTimeCylinder Ω T, ℝ) :=
  ⋃ (M : ℕ) (_ : 1 ≤ M),
    {u | ∃ (c : Fin M → Fin K → ℝ) (θ : Fin M → Fin K → LiquidParam d),
      (∀ i k, θ i k ∈ Θ k) ∧
      u = ∑ k : Fin K, ∑ i : Fin M, c i k • localFeatureOnCylinder Ω T (ψ k) (P k) (θ i k)}

lemma localTrialSpace_def {d K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (ψ : Fin K → C(closure Ω, ℝ)) (P : Fin K → PatchGeom d)
    (Θ : Fin K → Set (LiquidParam d)) :
    localTrialSpace Ω T ψ P Θ = ⋃ (M : ℕ) (_ : 1 ≤ M),
      {u | ∃ (c : Fin M → Fin K → ℝ) (θ : Fin M → Fin K → LiquidParam d),
        (∀ i k, θ i k ∈ Θ k) ∧
        u = ∑ k : Fin K, ∑ i : Fin M,
          c i k • localFeatureOnCylinder Ω T (ψ k) (P k) (θ i k)} := rfl

/-- Admissible partition-of-unity patch geometry and deterministic parameter-closure setting for
local and global L-RFM trial spaces on $\Omega \subseteq \mathbb{R}^d$. -/
@[ext]
structure AdmissibleLRFMSetting (d K : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) where
  /-- Continuous partition-of-unity functions $\{\psi_k\}_{k=1}^K \subset C(\overline{\Omega})$. -/
  pou : Fin K → C(closure Ω, ℝ)
  /-- Nonnegativity $\psi_k \ge 0$ on $\overline{\Omega}$. -/
  pou_nonneg : ∀ k x, 0 ≤ pou k x
  /-- Partition-of-unity normalization $\sum_{k=1}^K \psi_k(\mathbf{x}) = 1$ on
  $\overline{\Omega}$. -/
  pou_sum_one : ∀ x, ∑ k : Fin K, pou k x = 1
  /-- Compactness of each patch topological support $X_k = \mathrm{supp}\,\psi_k$. -/
  isCompact_tsupport : ∀ k, IsCompact (tsupport (pou k))
  /-- Patch center and diagonal scaling radii for each patch $k$. -/
  patch : Fin K → PatchGeom d
  /-- Nonsingularity of each diagonal patch scaling $D_k$. -/
  patch_nonsingular : ∀ k, (patch k).IsNonsingular
  /-- Global invertible affine coordinate normalization on $\mathbb{R}^d$. -/
  zGlob : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)
  /-- Positive lower bound $\tau_{\min}$ of the separable relaxation-time slice. -/
  tauMin : ℝ
  /-- Finite upper bound $\tau_{\max}$ of the separable relaxation-time slice. -/
  tauMax : ℝ
  /-- Fixed forcing amplitude $A_0$ on the separable parameter slice. -/
  amp0 : ℝ
  /-- Strict positivity $0 < \tau_{\min}$. -/
  tauMin_pos : 0 < tauMin
  /-- Non-degenerate interval condition $\tau_{\min} < \tau_{\max}$. -/
  tauMin_lt_tauMax : tauMin < tauMax
  /-- Local admissible parameter sets $\Theta_k$ for $k \in \{0, \dots, K-1\}$. -/
  thetaLoc : Fin K → Set (LiquidParam d)
  /-- Global admissible parameter set $\Theta_{\mathrm{glob}}$. -/
  thetaGlob : Set (LiquidParam d)
  /-- Closure of each local parameter set $\Theta_k$ contains the separable slice. -/
  slice_subset_closure_loc : ∀ k, separableSlice d tauMin tauMax amp0 ⊆ closure (thetaLoc k)
  /-- Closure of $\Theta_{\mathrm{glob}}$ contains the separable slice. -/
  slice_subset_closure_glob : separableSlice d tauMin tauMax amp0 ⊆ closure thetaGlob

end Papers.arxiv_2606_15571
