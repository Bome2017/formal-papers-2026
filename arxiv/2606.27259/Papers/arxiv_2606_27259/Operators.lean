module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenqi Jiang, Miranda Holmes-Cerfon, "A
   modified Euler-Maruyama method to simulate a one-dimensional sticky diffusion",
   arXiv:2606.27259v1, https://arxiv.org/abs/2606.27259. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Sticky Diffusion Operators, SDE Formulation, Backward PDE, and Hestenes Extension

Core Section 2 definitions and differential identities (`arXiv:2606.27259v1`) for
one-dimensional sticky diffusions on `[0, ∞)` under standard Lean axioms:

1. **Differential operators and boundary conditions**: `diffCoeff`, `generatorOf`, `generator`,
   `stickyBCOf`, `stickyBC`, `flux`, `formalAdjoint`, and the pointwise Lagrange-Green identities
   `mul_generator_eq_mul_formalAdjoint_add_deriv` and
   `mul_generatorOf_eq_mul_formalAdjoint_add_derivWithin`.
2. **Sticky diffusion SDE (`IsStickyDiffusion`)**: canonical `Prop` structure wrapping
   `ProbabilityTheory.IsItoProcess` on nonnegative paths with local time `L` obeying
   `κ dL_t = (σ(X_t)^2 / 2) 1_{0}(X_t) dt`.
3. **Backward PDE (`IsBackwardPDESolution`) and Hestenes three-point `C²` extension**: bounded
   classical solutions on `[0, T] × [0, ∞)` and `C²(ℝ)` extension `hestenesExt`.

## Source correspondence

* `main.tex`, Sections 2.1–2.3 (`\eqref{eq:SDE}`,
  `\eqref{eq:L}`, `\eqref{eq:BC}`, `\eqref{eq:back}`, `\eqref{eq:Lstar}`, `\eqref{eq:LLstar}`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2606_27259

/-! ### 1. Differential Operators, Sticky Boundary Condition, and Lagrange-Green Identity -/

section DifferentialOperators

/-- Diffusion coefficient `a(x) = (1 / 2) * (σ x) ^ 2`. -/
def diffCoeff (σ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (σ x) ^ 2

/-- Definitional unfolding for `diffCoeff`. -/
theorem diffCoeff_def (σ : ℝ → ℝ) :
    diffCoeff σ = fun x ↦ (1 / 2 : ℝ) * (σ x) ^ 2 := rfl

/-- Pointwise evaluation of `diffCoeff`. -/
@[simp, grind =]
theorem diffCoeff_apply (σ : ℝ → ℝ) (x : ℝ) :
    diffCoeff σ x = (1 / 2 : ℝ) * (σ x) ^ 2 := rfl

/-- Second-order generator `ℒ f(x) = b(x) ∂_x f(x) + a(x) ∂_{xx} f(x)` on `[0, ∞)` using
`derivWithin` on `Set.Ici 0`. -/
def generatorOf (b a f : ℝ → ℝ) (x : ℝ) : ℝ :=
  b x * derivWithin f (Set.Ici 0) x +
    a x * derivWithin (fun y ↦ derivWithin f (Set.Ici 0) y) (Set.Ici 0) x

/-- Definitional unfolding for `generatorOf`. -/
theorem generatorOf_def (b a f : ℝ → ℝ) :
    generatorOf b a f = fun x ↦ b x * derivWithin f (Set.Ici 0) x +
      a x * derivWithin (fun y ↦ derivWithin f (Set.Ici 0) y) (Set.Ici 0) x := rfl

/-- Pointwise evaluation of `generatorOf`. -/
@[simp, grind =]
theorem generatorOf_apply (b a f : ℝ → ℝ) (x : ℝ) :
    generatorOf b a f x = b x * derivWithin f (Set.Ici 0) x +
      a x * derivWithin (fun y ↦ derivWithin f (Set.Ici 0) y) (Set.Ici 0) x := rfl

/-- Generator `ℒ f(x) = b(x) ∂_x f(x) + (1 / 2) σ(x)^2 ∂_{xx} f(x)` on `[0, ∞)`. -/
def generator (b σ f : ℝ → ℝ) (x : ℝ) : ℝ :=
  generatorOf b (diffCoeff σ) f x

/-- Definitional unfolding for `generator`. -/
theorem generator_def (b σ f : ℝ → ℝ) :
    generator b σ f = fun x ↦ b x * derivWithin f (Set.Ici 0) x +
      (1 / 2 : ℝ) * (σ x) ^ 2 *
        derivWithin (fun y ↦ derivWithin f (Set.Ici 0) y) (Set.Ici 0) x := rfl

/-- Pointwise evaluation of `generator`. -/
@[simp, grind =]
theorem generator_apply (b σ f : ℝ → ℝ) (x : ℝ) :
    generator b σ f x = b x * derivWithin f (Set.Ici 0) x +
      (1 / 2 : ℝ) * (σ x) ^ 2 *
        derivWithin (fun y ↦ derivWithin f (Set.Ici 0) y) (Set.Ici 0) x := rfl

/-- On `(0, ∞)`, `generatorOf` coincides with the standard two-sided `deriv` formula. -/
theorem generatorOf_eq_deriv_of_pos (b a f : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    generatorOf b a f x = b x * deriv f x + a x * deriv (deriv f) x := by
  have hnhds : Set.Ici (0 : ℝ) ∈ 𝓝 x :=
    Filter.mem_of_superset (Ioi_mem_nhds hx) Set.Ioi_subset_Ici_self
  have h1 : derivWithin f (Set.Ici 0) x = deriv f x :=
    derivWithin_of_mem_nhds hnhds
  have hev : derivWithin f (Set.Ici 0) =ᶠ[𝓝 x] deriv f :=
    Filter.mem_of_superset (Ioi_mem_nhds hx) fun y hy ↦
      derivWithin_of_mem_nhds (Filter.mem_of_superset (Ioi_mem_nhds hy) Set.Ioi_subset_Ici_self)
  have h2 : derivWithin (fun y ↦ derivWithin f (Set.Ici 0) y) (Set.Ici 0) x =
      deriv (deriv f) x := by
    rw [derivWithin_of_mem_nhds hnhds]
    exact hev.deriv_eq
  rw [generatorOf_apply, h1, h2]

/-- On `[0, ∞)` for globally `C²` functions, `generatorOf` coincides with the two-sided
`deriv` formula. -/
theorem generatorOf_eq_deriv_of_contDiff (b a : ℝ → ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {x : ℝ} (hx : x ∈ Set.Ici (0 : ℝ)) :
    generatorOf b a f x = b x * deriv f x + a x * deriv (deriv f) x := by
  have hu : UniqueDiffOn ℝ (Set.Ici (0 : ℝ)) := uniqueDiffOn_Ici (0 : ℝ)
  have h1 : ∀ y ∈ Set.Ici (0 : ℝ), derivWithin f (Set.Ici 0) y = deriv f y := fun y hy ↦
    (hf.differentiable (by norm_num) y).hasDerivAt.hasDerivWithinAt.derivWithin (hu y hy)
  have h2 : derivWithin (fun y ↦ derivWithin f (Set.Ici 0) y) (Set.Ici 0) x =
      deriv (deriv f) x := by
    rw [derivWithin_congr h1 (h1 x hx)]
    have hf1 : ContDiff ℝ 1 (deriv f) := hf.deriv'
    exact ((hf1.differentiable (by norm_num) x).hasDerivAt.hasDerivWithinAt).derivWithin
      (hu x hx)
  rw [generatorOf_apply, h1 x hx, h2]

/-- On `[0, ∞)` for globally `C²` functions, `generator` coincides with the two-sided
`deriv` formula. -/
theorem generator_eq_deriv_of_contDiff (b σ : ℝ → ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {x : ℝ} (hx : x ∈ Set.Ici (0 : ℝ)) :
    generator b σ f x = b x * deriv f x + (1 / 2 : ℝ) * (σ x) ^ 2 * deriv (deriv f) x :=
  generatorOf_eq_deriv_of_contDiff b (diffCoeff σ) hf hx

/-- Sticky boundary condition `a(0) ∂_x f(0) = κ ℒ f(0)` for general `a`. -/
def stickyBCOf (b a : ℝ → ℝ) (κ : ℝ) (f : ℝ → ℝ) : Prop :=
  a 0 * derivWithin f (Set.Ici 0) 0 = κ * generatorOf b a f 0

/-- Definitional `↔` characterization of `stickyBCOf`. -/
@[simp, grind =]
theorem stickyBCOf_iff (b a : ℝ → ℝ) (κ : ℝ) (f : ℝ → ℝ) :
    stickyBCOf b a κ f ↔ a 0 * derivWithin f (Set.Ici 0) 0 = κ * generatorOf b a f 0 :=
  Iff.rfl

/-- Sticky boundary condition `(1 / 2) σ(0)^2 ∂_x f(0) = κ ℒ f(0)` at `x = 0`. -/
def stickyBC (b σ : ℝ → ℝ) (κ : ℝ) (f : ℝ → ℝ) : Prop :=
  (1 / 2 : ℝ) * (σ 0) ^ 2 * derivWithin f (Set.Ici 0) 0 =
    κ * (b 0 * derivWithin f (Set.Ici 0) 0 +
      (1 / 2 : ℝ) * (σ 0) ^ 2 *
        derivWithin (fun y ↦ derivWithin f (Set.Ici 0) y) (Set.Ici 0) 0)

/-- Definitional `↔` characterization of `stickyBC`. -/
@[simp, grind =]
theorem stickyBC_iff (b σ : ℝ → ℝ) (κ : ℝ) (f : ℝ → ℝ) :
    stickyBC b σ κ f ↔ (1 / 2 : ℝ) * (σ 0) ^ 2 * derivWithin f (Set.Ici 0) 0 =
      κ * (b 0 * derivWithin f (Set.Ici 0) 0 +
        (1 / 2 : ℝ) * (σ 0) ^ 2 *
          derivWithin (fun y ↦ derivWithin f (Set.Ici 0) y) (Set.Ici 0) 0) :=
  Iff.rfl

/-- Relation between `stickyBC` and `stickyBCOf`. -/
theorem stickyBC_iff_stickyBCOf (b σ : ℝ → ℝ) (κ : ℝ) (f : ℝ → ℝ) :
    stickyBC b σ κ f ↔ stickyBCOf b (diffCoeff σ) κ f :=
  Iff.rfl

/-- Characterization of `stickyBC` in terms of `diffCoeff` and `generator`. -/
theorem stickyBC_iff_generator (b σ : ℝ → ℝ) (κ : ℝ) (f : ℝ → ℝ) :
    stickyBC b σ κ f ↔ diffCoeff σ 0 * derivWithin f (Set.Ici 0) 0 = κ * generator b σ f 0 :=
  Iff.rfl

/-- Probability flux `j(x) = b(x) p(x) - ∂_x (a(x) p(x))` on `[0, ∞)`. -/
def flux (b a p : ℝ → ℝ) (x : ℝ) : ℝ :=
  b x * p x - derivWithin (fun y ↦ a y * p y) (Set.Ici 0) x

/-- Definitional unfolding for `flux`. -/
theorem flux_def (b a p : ℝ → ℝ) :
    flux b a p = fun x ↦ b x * p x - derivWithin (fun y ↦ a y * p y) (Set.Ici 0) x := rfl

/-- Pointwise evaluation of `flux`. -/
@[simp, grind =]
theorem flux_apply (b a p : ℝ → ℝ) (x : ℝ) :
    flux b a p x = b x * p x - derivWithin (fun y ↦ a y * p y) (Set.Ici 0) x := rfl

/-- Formal adjoint `ℒ^* p(x) = ∂_x (-b(x) p(x) + ∂_x (a(x) p(x)))` on `[0, ∞)`. -/
def formalAdjoint (b a p : ℝ → ℝ) (x : ℝ) : ℝ :=
  derivWithin (fun y ↦ -b y * p y + derivWithin (fun z ↦ a z * p z) (Set.Ici 0) y)
    (Set.Ici 0) x

/-- Definitional unfolding for `formalAdjoint`. -/
theorem formalAdjoint_def (b a p : ℝ → ℝ) :
    formalAdjoint b a p = fun x ↦
      derivWithin (fun y ↦ -b y * p y + derivWithin (fun z ↦ a z * p z) (Set.Ici 0) y)
        (Set.Ici 0) x := rfl

/-- Pointwise evaluation of `formalAdjoint`. -/
@[simp, grind =]
theorem formalAdjoint_apply (b a p : ℝ → ℝ) (x : ℝ) :
    formalAdjoint b a p x =
      derivWithin (fun y ↦ -b y * p y + derivWithin (fun z ↦ a z * p z) (Set.Ici 0) y)
        (Set.Ici 0) x := rfl

/-- `formalAdjoint` equals `-∂_x (flux b a p)`. -/
theorem formalAdjoint_eq_neg_derivWithin_flux (b a p : ℝ → ℝ) (x : ℝ) :
    formalAdjoint b a p x = -derivWithin (flux b a p) (Set.Ici 0) x := by
  have hfn : (fun y ↦ -b y * p y + derivWithin (fun z ↦ a z * p z) (Set.Ici 0) y) =
      -flux b a p := by
    ext y; simp [flux_apply]; ring
  rw [formalAdjoint_apply, hfn, derivWithin.neg]

/-- Pointwise Lagrange-Green identity:
`p (b f' + a f'') = f (-b p + (a p)')' + (f (p b - (p a)') + p a f')'`
for `C²` `f, p, a` and `C¹` `b`. -/
theorem mul_generator_eq_mul_formalAdjoint_add_deriv {f p a b : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hp : ContDiff ℝ 2 p) (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 1 b)
    (x : ℝ) :
    p x * (b x * deriv f x + a x * deriv (deriv f) x) =
      f x * deriv (fun y ↦ -b y * p y + deriv (fun z ↦ a z * p z) y) x +
        deriv (fun y ↦
          f y * (p y * b y - deriv (fun z ↦ p z * a z) y) + p y * a y * deriv f y) x := by
  have hf1 : DifferentiableAt ℝ f x := hf.differentiable (by norm_num) x
  have hf2 : DifferentiableAt ℝ (deriv f) x :=
    ((hf.deriv' : ContDiff ℝ 1 (deriv f)).differentiable (by norm_num)) x
  have hp1 : Differentiable ℝ p := hp.differentiable (by norm_num)
  have ha1 : Differentiable ℝ a := ha.differentiable (by norm_num)
  have hb1 : Differentiable ℝ b := hb.differentiable (by norm_num)
  have hap_cd : ContDiff ℝ 2 (fun z ↦ a z * p z) := ha.mul hp
  have hpa_cd : ContDiff ℝ 2 (fun z ↦ p z * a z) := hp.mul ha
  have hap1 : DifferentiableAt ℝ (deriv (fun z ↦ a z * p z)) x :=
    ((hap_cd.deriv' : ContDiff ℝ 1 _).differentiable (by norm_num)) x
  have hpa1 : DifferentiableAt ℝ (deriv (fun z ↦ p z * a z)) x :=
    ((hpa_cd.deriv' : ContDiff ℝ 1 _).differentiable (by norm_num)) x
  have hap_eq : (fun z ↦ a z * p z) = fun z ↦ p z * a z := funext fun z ↦ mul_comm _ _
  have hbp1 : DifferentiableAt ℝ (fun y ↦ -b y * p y) x :=
    (hb1 x).neg.mul (hp1 x)
  have hpb1 : DifferentiableAt ℝ (fun y ↦ p y * b y) x :=
    (hp1 x).mul (hb1 x)
  have hj1 : DifferentiableAt ℝ (fun y ↦ p y * b y - deriv (fun z ↦ p z * a z) y) x :=
    hpb1.sub hpa1
  have hLstar : deriv (fun y ↦ -b y * p y + deriv (fun z ↦ a z * p z) y) x =
      deriv (fun y ↦ -b y * p y) x + deriv (deriv (fun z ↦ a z * p z)) x :=
    (hbp1.hasDerivAt.add hap1.hasDerivAt).deriv
  have hB1 : deriv (fun y ↦ f y * (p y * b y - deriv (fun z ↦ p z * a z) y) +
        p y * a y * deriv f y) x =
      (deriv f x * (p x * b x - deriv (fun z ↦ p z * a z) x) +
        f x * deriv (fun y ↦ p y * b y - deriv (fun z ↦ p z * a z) y) x) +
      ((deriv p x * a x + p x * deriv a x) * deriv f x + p x * a x * deriv (deriv f) x) :=
    ((hf1.hasDerivAt.mul hj1.hasDerivAt).add
      (((hp1 x).hasDerivAt.mul (ha1 x).hasDerivAt).mul hf2.hasDerivAt)).deriv
  have hpa_deriv : deriv (fun z ↦ p z * a z) x = deriv p x * a x + p x * deriv a x :=
    ((hp1 x).hasDerivAt.mul (ha1 x).hasDerivAt).deriv
  have hJ : deriv (fun y ↦ p y * b y - deriv (fun z ↦ p z * a z) y) x =
      deriv (fun y ↦ p y * b y) x - deriv (deriv (fun z ↦ p z * a z)) x :=
    (hpb1.hasDerivAt.sub hpa1.hasDerivAt).deriv
  have hbp_neg : deriv (fun y ↦ -b y * p y) x = -deriv (fun y ↦ p y * b y) x := by
    rw [show (fun y ↦ -b y * p y) = fun y ↦ -(p y * b y) by ext y; ring]
    exact deriv.neg
  rw [hLstar, hB1, hJ, hbp_neg, ← hpa_deriv, ← hap_eq]
  ring

/-- Pointwise Lagrange-Green identity on `[0, ∞)` using `derivWithin` on `Set.Ici 0` for
`ContDiffOn` functions on `Set.Ici 0`. -/
theorem mul_generatorOf_eq_mul_formalAdjoint_add_derivWithin {f p a b : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Ici 0)) (hp : ContDiffOn ℝ 2 p (Set.Ici 0))
    (ha : ContDiffOn ℝ 2 a (Set.Ici 0)) (hb : ContDiffOn ℝ 1 b (Set.Ici 0))
    {x : ℝ} (hx : x ∈ Set.Ici (0 : ℝ)) :
    p x * generatorOf b a f x = f x * formalAdjoint b a p x +
      derivWithin (fun y ↦ f y * flux b a p y + p y * a y * derivWithin f (Set.Ici 0) y)
        (Set.Ici 0) x := by
  have hu : UniqueDiffOn ℝ (Set.Ici (0 : ℝ)) := uniqueDiffOn_Ici (0 : ℝ)
  have hux : UniqueDiffWithinAt ℝ (Set.Ici (0 : ℝ)) x := hu x hx
  have hf1 : DifferentiableWithinAt ℝ f (Set.Ici 0) x :=
    (hf.differentiableOn (by norm_num)) x hx
  have hf2 : DifferentiableWithinAt ℝ (derivWithin f (Set.Ici 0)) (Set.Ici 0) x :=
    ((hf.derivWithin (m := 1) hu (by norm_num)).differentiableOn (by norm_num)) x hx
  have hp1 : DifferentiableWithinAt ℝ p (Set.Ici 0) x :=
    (hp.differentiableOn (by norm_num)) x hx
  have ha1 : DifferentiableWithinAt ℝ a (Set.Ici 0) x :=
    (ha.differentiableOn (by norm_num)) x hx
  have hb1 : DifferentiableWithinAt ℝ b (Set.Ici 0) x :=
    (hb.differentiableOn (by norm_num)) x hx
  have hap_cd : ContDiffOn ℝ 2 (fun z ↦ a z * p z) (Set.Ici 0) := ha.mul hp
  have hap1 : DifferentiableWithinAt ℝ (derivWithin (fun z ↦ a z * p z) (Set.Ici 0))
      (Set.Ici 0) x :=
    ((hap_cd.derivWithin (m := 1) hu (by norm_num)).differentiableOn (by norm_num)) x hx
  have hj1 : DifferentiableWithinAt ℝ (flux b a p) (Set.Ici 0) x :=
    (hb1.mul hp1).sub hap1
  have hB1 : derivWithin (fun y ↦ f y * flux b a p y + p y * a y * derivWithin f (Set.Ici 0) y)
      (Set.Ici 0) x =
      (derivWithin f (Set.Ici 0) x * flux b a p x +
        f x * derivWithin (flux b a p) (Set.Ici 0) x) +
      ((derivWithin p (Set.Ici 0) x * a x + p x * derivWithin a (Set.Ici 0) x) *
        derivWithin f (Set.Ici 0) x +
        p x * a x * derivWithin (fun y ↦ derivWithin f (Set.Ici 0) y) (Set.Ici 0) x) :=
    ((hf1.hasDerivWithinAt.mul hj1.hasDerivWithinAt).add
      (((hp1.hasDerivWithinAt.mul ha1.hasDerivWithinAt).mul
        hf2.hasDerivWithinAt))).derivWithin hux
  have hpa_deriv : derivWithin (fun y ↦ a y * p y) (Set.Ici 0) x =
      derivWithin a (Set.Ici 0) x * p x + a x * derivWithin p (Set.Ici 0) x :=
    (ha1.hasDerivWithinAt.mul hp1.hasDerivWithinAt).derivWithin hux
  rw [generatorOf_apply, formalAdjoint_eq_neg_derivWithin_flux, hB1, flux_apply, hpa_deriv]
  ring

end DifferentialOperators

/-! ### 2. Sticky Diffusion Process Definition and SDE Identity -/

section StickyDiffusionDef

/-- **One-dimensional sticky diffusion**: `X` is a nonnegative `ℱ`-Itô process driven by
`(ℱ, W, P)` with sticky parameter `κ > 0` and nondecreasing continuous local time `L` satisfying
`κ dL_t = (σ(X_t)^2 / 2) 1_{0}(X_t) dt` and
`dX_t = b(X_t) 1_{(0,∞)}(X_t) dt + σ(X_t) 1_{(0,∞)}(X_t) dW_t + dL_t`. -/
structure IsStickyDiffusion {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (b σ : ℝ → ℝ) (κ : ℝ) (X L : ℝ≥0 → Ω → ℝ) : Prop where
  pos_κ : 0 < κ
  ae_nonneg_X : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ X t ω
  isStronglyPredictable_L : IsStronglyPredictable ℱ L
  ae_continuous_L : ∀ᵐ ω ∂P, Continuous (fun t ↦ L t ω)
  ae_monotone_L : ∀ᵐ ω ∂P, Monotone (fun t ↦ L t ω)
  ae_zero_L : ∀ᵐ ω ∂P, L 0 ω = 0
  eq_localTime_indist : L ≡ᵐ[P] fun t ω ↦
    ∫ s in Set.Ioc 0 t, (if X s ω = 0 then (σ (X s ω) ^ 2 / 2) / κ else 0) ∂nnvolume
  isItoProcess : IsItoProcess ℱ W P X
    (fun s ω ↦ (if 0 < X s ω then b (X s ω) else 0) +
      (if X s ω = 0 then (σ (X s ω) ^ 2 / 2) / κ else 0))
    (fun s ω ↦ if 0 < X s ω then σ (X s ω) else 0)

/-- Definitional `↔` characterization of `IsStickyDiffusion`. -/
@[simp, grind =]
theorem isStickyDiffusion_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {b σ : ℝ → ℝ} {κ : ℝ} {X L : ℝ≥0 → Ω → ℝ} :
    IsStickyDiffusion ℱ W P b σ κ X L ↔
      0 < κ ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ X t ω) ∧
      IsStronglyPredictable ℱ L ∧
      (∀ᵐ ω ∂P, Continuous (fun t ↦ L t ω)) ∧
      (∀ᵐ ω ∂P, Monotone (fun t ↦ L t ω)) ∧
      (∀ᵐ ω ∂P, L 0 ω = 0) ∧
      (L ≡ᵐ[P] fun t ω ↦
        ∫ s in Set.Ioc 0 t, (if X s ω = 0 then (σ (X s ω) ^ 2 / 2) / κ else 0) ∂nnvolume) ∧
      IsItoProcess ℱ W P X
        (fun s ω ↦ (if 0 < X s ω then b (X s ω) else 0) +
          (if X s ω = 0 then (σ (X s ω) ^ 2 / 2) / κ else 0))
        (fun s ω ↦ if 0 < X s ω then σ (X s ω) else 0) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

/-- Pathwise integrability of the local-time integrand `(σ(X_s)^2 / 2) / κ * 1_{0}(X_s)`. -/
theorem IsStickyDiffusion.ae_integrableOn_localTime_integrand {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {b σ : ℝ → ℝ} {κ : ℝ} {X L : ℝ≥0 → Ω → ℝ}
    (h : IsStickyDiffusion ℱ W P b σ κ X L) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn
      (fun s ↦ if X s ω = 0 then (σ (X s ω) ^ 2 / 2) / κ else 0) (Set.Ioc 0 T) nnvolume := by
  filter_upwards [h.isItoProcess.ae_continuous_X] with ω hcX T
  have hclosed : IsClosed {s : ℝ≥0 | X s ω = 0} := isClosed_singleton.preimage hcX
  have heq : (fun s : ℝ≥0 ↦ if X s ω = 0 then (σ (X s ω) ^ 2 / 2) / κ else 0) =
      {s : ℝ≥0 | X s ω = 0}.indicator (fun _ ↦ (σ 0 ^ 2 / 2) / κ) := by
    ext s; by_cases hs : X s ω = 0 <;> simp [hs]
  rw [heq]
  exact (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)).indicator
    hclosed.measurableSet

/-- Pathwise integrability of the interior drift `b(X_s) 1_{(0,∞)}(X_s)`. -/
theorem IsStickyDiffusion.ae_integrableOn_interior_drift {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {b σ : ℝ → ℝ} {κ : ℝ} {X L : ℝ≥0 → Ω → ℝ}
    (h : IsStickyDiffusion ℱ W P b σ κ X L) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn
      (fun s ↦ if 0 < X s ω then b (X s ω) else 0) (Set.Ioc 0 T) nnvolume := by
  filter_upwards [h.isItoProcess.ae_integrableOn_drift,
    h.ae_integrableOn_localTime_integrand] with ω hdrift hloc T
  have hsub : (fun s ↦ if 0 < X s ω then b (X s ω) else 0) =
      (fun s ↦ (if 0 < X s ω then b (X s ω) else 0) +
        (if X s ω = 0 then (σ (X s ω) ^ 2 / 2) / κ else 0)) -
      (fun s ↦ if X s ω = 0 then (σ (X s ω) ^ 2 / 2) / κ else 0) := by
    ext s; simp only [Pi.sub_apply]; ring
  rw [hsub]
  exact (hdrift T).sub (hloc T)

/-- Integral SDE representation of a sticky diffusion separating the interior drift, Brownian
stochastic integral, and local time `L`. -/
theorem IsStickyDiffusion.eq_indist {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {b σ : ℝ → ℝ} {κ : ℝ} {X L : ℝ≥0 → Ω → ℝ}
    (h : IsStickyDiffusion ℱ W P b σ κ X L) :
    X ≡ᵐ[P] fun t ω ↦ X 0 ω +
      (∫ s in Set.Ioc 0 t, (if 0 < X s ω then b (X s ω) else 0) ∂nnvolume) +
      h.isItoProcess.isFilteredPreBrownian.localItoIntegral
        (fun s ω ↦ if 0 < X s ω then σ (X s ω) else 0) t ω + L t ω := by
  filter_upwards [h.isItoProcess.eq_indist, h.eq_localTime_indist,
    h.ae_integrableOn_interior_drift, h.ae_integrableOn_localTime_integrand]
    with ω hito hL hint hloc t
  have hadd := integral_add (hint t) (hloc t)
  rw [hito t, hL t, hadd]
  ring

/-- Integrated local-time occupation law `κ L_t = ∫_0^t (σ(X_s)^2 / 2) 1_{0}(X_s) ds`. -/
theorem IsStickyDiffusion.localTime_eq_const_mul_occupation {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {b σ : ℝ → ℝ} {κ : ℝ} {X L : ℝ≥0 → Ω → ℝ}
    (h : IsStickyDiffusion ℱ W P b σ κ X L) :
    (fun t ω ↦ κ * L t ω) ≡ᵐ[P] fun t ω ↦
      ∫ s in Set.Ioc 0 t, (if X s ω = 0 then σ (X s ω) ^ 2 / 2 else 0) ∂nnvolume := by
  have hκ0 : κ ≠ 0 := h.pos_κ.ne'
  filter_upwards [h.eq_localTime_indist] with ω hL t
  rw [hL t, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
  by_cases hs : X s ω = 0
  · simp [hs, mul_div_cancel₀ _ hκ0]
  · simp [hs]

end StickyDiffusionDef

/-! ### 3. Backward Equation Solution and Hestenes Three-Point C² Extension -/

section BackwardPDE

/-- Classical bounded solution `u` on `[0, T] × [0, ∞)` to the backward Kolmogorov equation with
generator `ℒ`, sticky boundary condition at `x = 0`, terminal datum `φ`, and bounded `σ ∂_x u`. -/
structure IsBackwardPDESolution (b σ : ℝ → ℝ) (κ T : ℝ) (φ : ℝ → ℝ)
    (u u_t u_x u_xx : ℝ → ℝ → ℝ) : Prop where
  pos_T : 0 < T
  continuousOn_u : ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.Ici 0)
  continuousOn_u_t : ContinuousOn (Function.uncurry u_t) (Set.Icc 0 T ×ˢ Set.Ici 0)
  continuousOn_u_x : ContinuousOn (Function.uncurry u_x) (Set.Icc 0 T ×ˢ Set.Ici 0)
  continuousOn_u_xx : ContinuousOn (Function.uncurry u_xx) (Set.Icc 0 T ×ˢ Set.Ici 0)
  bdd_u : ∃ C : ℝ, ∀ s ∈ Set.Icc 0 T, ∀ x ∈ Set.Ici 0, |u s x| ≤ C
  bdd_u_t : ∃ C : ℝ, ∀ s ∈ Set.Icc 0 T, ∀ x ∈ Set.Ici 0, |u_t s x| ≤ C
  bdd_u_x : ∃ C : ℝ, ∀ s ∈ Set.Icc 0 T, ∀ x ∈ Set.Ici 0, |u_x s x| ≤ C
  bdd_u_xx : ∃ C : ℝ, ∀ s ∈ Set.Icc 0 T, ∀ x ∈ Set.Ici 0, |u_xx s x| ≤ C
  hasDerivWithinAt_t : ∀ s ∈ Set.Icc 0 T, ∀ x ∈ Set.Ici 0,
    HasDerivWithinAt (fun r ↦ u r x) (u_t s x) (Set.Icc 0 T) s
  hasDerivWithinAt_x : ∀ s ∈ Set.Icc 0 T, ∀ x ∈ Set.Ici 0,
    HasDerivWithinAt (u s) (u_x s x) (Set.Ici 0) x
  hasDerivWithinAt_xx : ∀ s ∈ Set.Icc 0 T, ∀ x ∈ Set.Ici 0,
    HasDerivWithinAt (u_x s) (u_xx s x) (Set.Ici 0) x
  pde : ∀ s ∈ Set.Icc 0 T, ∀ x ∈ Set.Ici 0,
    u_t s x + b x * u_x s x + (1 / 2 : ℝ) * (σ x) ^ 2 * u_xx s x = 0
  sticky_bc : ∀ s ∈ Set.Icc 0 T,
    (1 / 2 : ℝ) * (σ 0) ^ 2 * u_x s 0 =
      κ * (b 0 * u_x s 0 + (1 / 2 : ℝ) * (σ 0) ^ 2 * u_xx s 0)
  terminal : ∀ x ∈ Set.Ici 0, u T x = φ x
  bdd_sigma_mul_u_x : ∃ C : ℝ, ∀ s ∈ Set.Icc 0 T, ∀ x ∈ Set.Ici 0, |σ x * u_x s x| ≤ C

/-- Definitional `↔` characterization of `IsBackwardPDESolution`. -/
@[simp, grind =]
theorem isBackwardPDESolution_iff {b σ : ℝ → ℝ} {κ T : ℝ} {φ : ℝ → ℝ}
    {u u_t u_x u_xx : ℝ → ℝ → ℝ} :
    IsBackwardPDESolution b σ κ T φ u u_t u_x u_xx ↔
      0 < T ∧
      ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.Ici 0) ∧
      ContinuousOn (Function.uncurry u_t) (Set.Icc 0 T ×ˢ Set.Ici 0) ∧
      ContinuousOn (Function.uncurry u_x) (Set.Icc 0 T ×ˢ Set.Ici 0) ∧
      ContinuousOn (Function.uncurry u_xx) (Set.Icc 0 T ×ˢ Set.Ici 0) ∧
      (∃ C : ℝ, ∀ s ∈ Set.Icc 0 T, ∀ x ∈ Set.Ici 0, |u s x| ≤ C) ∧
      (∃ C : ℝ, ∀ s ∈ Set.Icc 0 T, ∀ x ∈ Set.Ici 0, |u_t s x| ≤ C) ∧
      (∃ C : ℝ, ∀ s ∈ Set.Icc 0 T, ∀ x ∈ Set.Ici 0, |u_x s x| ≤ C) ∧
      (∃ C : ℝ, ∀ s ∈ Set.Icc 0 T, ∀ x ∈ Set.Ici 0, |u_xx s x| ≤ C) ∧
      (∀ s ∈ Set.Icc 0 T, ∀ x ∈ Set.Ici 0,
        HasDerivWithinAt (fun r ↦ u r x) (u_t s x) (Set.Icc 0 T) s) ∧
      (∀ s ∈ Set.Icc 0 T, ∀ x ∈ Set.Ici 0, HasDerivWithinAt (u s) (u_x s x) (Set.Ici 0) x) ∧
      (∀ s ∈ Set.Icc 0 T, ∀ x ∈ Set.Ici 0, HasDerivWithinAt (u_x s) (u_xx s x) (Set.Ici 0) x) ∧
      (∀ s ∈ Set.Icc 0 T, ∀ x ∈ Set.Ici 0,
        u_t s x + b x * u_x s x + (1 / 2 : ℝ) * (σ x) ^ 2 * u_xx s x = 0) ∧
      (∀ s ∈ Set.Icc 0 T,
        (1 / 2 : ℝ) * (σ 0) ^ 2 * u_x s 0 =
          κ * (b 0 * u_x s 0 + (1 / 2 : ℝ) * (σ 0) ^ 2 * u_xx s 0)) ∧
      (∀ x ∈ Set.Ici 0, u T x = φ x) ∧
      (∃ C : ℝ, ∀ s ∈ Set.Icc 0 T, ∀ x ∈ Set.Ici 0, |σ x * u_x s x| ≤ C) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11, h.12, h.13, h.14, h.15,
      h.16⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ ↦
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩⟩

/-- Boundedness of the terminal datum `φ` on `[0, ∞)` deduced from `IsBackwardPDESolution`. -/
theorem IsBackwardPDESolution.bdd_terminal {b σ : ℝ → ℝ} {κ T : ℝ} {φ : ℝ → ℝ}
    {u u_t u_x u_xx : ℝ → ℝ → ℝ} (h : IsBackwardPDESolution b σ κ T φ u u_t u_x u_xx) :
    ∃ C : ℝ, ∀ x ∈ Set.Ici 0, |φ x| ≤ C := by
  obtain ⟨C, hC⟩ := h.bdd_u
  exact ⟨C, fun x hx ↦ h.terminal x hx ▸ hC T ⟨h.pos_T.le, le_rfl⟩ x hx⟩

/-- Spatial slice `u s` satisfies `stickyBC` for every `s ∈ [0, T]`. -/
theorem IsBackwardPDESolution.stickyBC_eval {b σ : ℝ → ℝ} {κ T : ℝ} {φ : ℝ → ℝ}
    {u u_t u_x u_xx : ℝ → ℝ → ℝ} (h : IsBackwardPDESolution b σ κ T φ u u_t u_x u_xx)
    {s : ℝ} (hs : s ∈ Set.Icc 0 T) : stickyBC b σ κ (u s) := by
  have hu : UniqueDiffOn ℝ (Set.Ici (0 : ℝ)) := uniqueDiffOn_Ici (0 : ℝ)
  have h1 : ∀ y ∈ Set.Ici (0 : ℝ), derivWithin (u s) (Set.Ici 0) y = u_x s y := fun y hy ↦
    (h.hasDerivWithinAt_x s hs y hy).derivWithin (hu y hy)
  have h2 : derivWithin (fun y ↦ derivWithin (u s) (Set.Ici 0) y) (Set.Ici 0) 0 = u_xx s 0 := by
    rw [derivWithin_congr h1 (h1 0 self_mem_Ici)]
    exact (h.hasDerivWithinAt_xx s hs 0 self_mem_Ici).derivWithin (hu 0 self_mem_Ici)
  rw [stickyBC_iff, h1 0 self_mem_Ici, h2]
  exact h.sticky_bc s hs

/-- PDE expressed via `generator` on `[0, T] × [0, ∞)`. -/
theorem IsBackwardPDESolution.pde_generator {b σ : ℝ → ℝ} {κ T : ℝ} {φ : ℝ → ℝ}
    {u u_t u_x u_xx : ℝ → ℝ → ℝ} (h : IsBackwardPDESolution b σ κ T φ u u_t u_x u_xx)
    {s : ℝ} (hs : s ∈ Set.Icc 0 T) {x : ℝ} (hx : x ∈ Set.Ici (0 : ℝ)) :
    u_t s x + generator b σ (u s) x = 0 := by
  have hu : UniqueDiffOn ℝ (Set.Ici (0 : ℝ)) := uniqueDiffOn_Ici (0 : ℝ)
  have h1 : ∀ y ∈ Set.Ici (0 : ℝ), derivWithin (u s) (Set.Ici 0) y = u_x s y := fun y hy ↦
    (h.hasDerivWithinAt_x s hs y hy).derivWithin (hu y hy)
  have h2 : derivWithin (fun y ↦ derivWithin (u s) (Set.Ici 0) y) (Set.Ici 0) x = u_xx s x := by
    rw [derivWithin_congr h1 (h1 x hx)]
    exact (h.hasDerivWithinAt_xx s hs x hx).derivWithin (hu x hx)
  rw [generator_apply, h1 x hx, h2, ← add_assoc]
  exact h.pde s hs x hx

/-- Three-point Hestenes extension from `[0, ∞)` to `ℝ`, preserving `C²` regularity:
`g(x)` for `0 ≤ x` and `6 g(-x) - 8 g(-2x) + 3 g(-3x)` for `x < 0`. -/
def hestenesExt (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 ≤ x then g x else 6 * g (-x) - 8 * g (-2 * x) + 3 * g (-3 * x)

private lemma hasDerivWithinAt_Iic_linear_comp {g g' : ℝ → ℝ}
    (hg : HasDerivWithinAt g (g' 0) (Set.Ici 0) 0) (k : ℝ) (hk : 0 ≤ k) :
    HasDerivWithinAt (fun y : ℝ ↦ g (-k * y)) (-k * g' 0) (Set.Iic 0) 0 := by
  have hmap : Set.MapsTo (fun y : ℝ ↦ -k * y) (Set.Iic 0) (Set.Ici 0) := fun y hy ↦ by
    change 0 ≤ -k * y; nlinarith [show y ≤ 0 from hy]
  have hlin : HasDerivWithinAt (fun y : ℝ ↦ -k * y) (-k) (Set.Iic 0) 0 := by
    simpa using ((hasDerivWithinAt_id (0 : ℝ) (Set.Iic 0)).const_mul (-k))
  have hg' : HasDerivWithinAt g (g' 0) (Set.Ici 0) (-k * 0) := by
    simpa only [mul_zero] using hg
  have hcomp := HasDerivWithinAt.comp (0 : ℝ) hg' hlin hmap
  simpa only [Function.comp_def, mul_comm] using hcomp

private lemma hasDerivAt_piecewise_hestenes {c₁ c₂ c₃ : ℝ} {f f' g g' : ℝ → ℝ}
    (hf_deriv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt f (f' x) (Set.Ici 0) x)
    (hf_eq : ∀ x, f x = if 0 ≤ x then g x else
      c₁ * g (-x) + c₂ * g (-2 * x) + c₃ * g (-3 * x))
    (hf'_eq : ∀ x, f' x = if 0 ≤ x then g' x else
      (-c₁) * g' (-x) + (-2 * c₂) * g' (-2 * x) + (-3 * c₃) * g' (-3 * x))
    (hg_deriv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt g (g' x) (Set.Ici 0) x)
    (hsum0 : c₁ + c₂ + c₃ = 1) (hsum1 : (-c₁) + (-2 * c₂) + (-3 * c₃) = 1) (x : ℝ) :
    HasDerivAt f (f' x) x := by
  rcases lt_trichotomy x 0 with hx_lt | rfl | hx_gt
  · have hIio : Set.Iio (0 : ℝ) ∈ 𝓝 x := Iio_mem_nhds hx_lt
    have hev : f =ᶠ[𝓝 x] fun y ↦ c₁ * g (-y) + c₂ * g (-2 * y) + c₃ * g (-3 * y) :=
      Filter.mem_of_superset hIio fun y hy ↦ by
        change f y = c₁ * g (-y) + c₂ * g (-2 * y) + c₃ * g (-3 * y)
        rw [hf_eq y, ite_eq_right (not_le.mpr hy)]
    have hdx (k : ℝ) (hk : 0 < k) :
        HasDerivAt (fun y : ℝ ↦ g (-k * y)) (-k * g' (-k * x)) x := by
      have hpos : 0 < -k * x := mul_pos hk (neg_pos.mpr hx_lt) |> fun h ↦ by linarith
      have hdg : HasDerivAt g (g' (-k * x)) (-k * x) :=
        (hg_deriv (-k * x) hpos.le).hasDerivAt
          (Filter.mem_of_superset (Ioi_mem_nhds hpos) Set.Ioi_subset_Ici_self)
      have hlin : HasDerivAt (fun y : ℝ ↦ -k * y) (-k) x := by
        simpa using ((hasDerivAt_id x).const_mul (-k))
      have hcomp := hdg.comp x hlin
      simpa only [Function.comp_def, mul_comm] using hcomp
    have hd1 := (hdx 1 zero_lt_one).const_mul c₁
    have hd2 := (hdx 2 (by norm_num)).const_mul c₂
    have hd3 := (hdx 3 (by norm_num)).const_mul c₃
    have hcomb := ((hd1.add hd2).add hd3).congr_of_eventuallyEq
      (hev.trans (.of_forall fun y ↦ by simp))
    refine hcomb.congr_deriv ?_
    rw [hf'_eq x, ite_eq_right (not_le.mpr hx_lt)]
    simp only [neg_mul, one_mul]; ring
  · have hIci : HasDerivWithinAt f (f' 0) (Set.Ici 0) 0 := hf_deriv 0 self_mem_Ici
    have hIic : HasDerivWithinAt f (f' 0) (Set.Iic 0) 0 := by
      have hev_ic : Set.EqOn f (fun y ↦ c₁ * g (-y) + c₂ * g (-2 * y) + c₃ * g (-3 * y))
          (Set.Iic 0) := fun y hy ↦ by
        rcases eq_or_lt_of_le (show y ≤ 0 from hy) with rfl | hlt
        · rw [hf_eq 0, ite_eq_left le_rfl]; simp only [neg_zero, mul_zero]
          linear_combination -(g 0) * hsum0
        · rw [hf_eq y, ite_eq_right (not_le.mpr hlt)]
      have hd1 := (hasDerivWithinAt_Iic_linear_comp (hg_deriv 0 self_mem_Ici) 1
        zero_le_one).const_mul c₁
      have hd2 := (hasDerivWithinAt_Iic_linear_comp (hg_deriv 0 self_mem_Ici) 2
        (by norm_num)).const_mul c₂
      have hd3 := (hasDerivWithinAt_Iic_linear_comp (hg_deriv 0 self_mem_Ici) 3
        (by norm_num)).const_mul c₃
      have hd1' : HasDerivWithinAt (fun y : ℝ ↦ c₁ * g (-y)) (c₁ * (-1 * g' 0)) (Set.Iic 0) 0 := by
        simpa only [neg_mul, one_mul] using hd1
      have hd2' : HasDerivWithinAt (fun y : ℝ ↦ c₂ * g (-2 * y))
          (c₂ * (-2 * g' 0)) (Set.Iic 0) 0 := hd2
      have hd3' : HasDerivWithinAt (fun y : ℝ ↦ c₃ * g (-3 * y))
          (c₃ * (-3 * g' 0)) (Set.Iic 0) 0 := hd3
      have hcomb := ((hd1'.add hd2').add hd3').congr hev_ic (hev_ic self_mem_Iic)
      refine hcomb.congr_deriv ?_
      rw [hf'_eq 0, ite_eq_left le_rfl]
      linear_combination (g' 0) * hsum1
    have hunion := hIic.union hIci
    rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
  · exact (hf_deriv x hx_gt.le).hasDerivAt
      (Filter.mem_of_superset (Ioi_mem_nhds hx_gt) Set.Ioi_subset_Ici_self)

/-- Hestenes three-point extension `hestenesExt g` is `C²` on all of `ℝ` whenever `g` has
continuous derivatives up to order `2` on `[0, ∞)`, and agrees with `g, g', g''` on `[0, ∞)`. -/
theorem contDiff_hestenesExt {g g' g'' : ℝ → ℝ}
    (hg1 : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt g (g' x) (Set.Ici 0) x)
    (hg2 : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt g' (g'' x) (Set.Ici 0) x)
    (hg'' : ContinuousOn g'' (Set.Ici 0)) :
    ContDiff ℝ 2 (hestenesExt g) ∧
    (∀ x ∈ Set.Ici (0 : ℝ), hestenesExt g x = g x ∧
      deriv (hestenesExt g) x = g' x ∧ deriv (deriv (hestenesExt g)) x = g'' x) := by
  let G := hestenesExt g
  let G' : ℝ → ℝ := fun x ↦
    if 0 ≤ x then g' x else (-6) * g' (-x) + 16 * g' (-2 * x) + (-9) * g' (-3 * x)
  let G'' : ℝ → ℝ := fun x ↦
    if 0 ≤ x then g'' x else 6 * g'' (-x) + (-32) * g'' (-2 * x) + 27 * g'' (-3 * x)
  have hG_def (x : ℝ) : G x = if 0 ≤ x then g x else
      6 * g (-x) + (-8) * g (-2 * x) + 3 * g (-3 * x) := by
    dsimp [G, hestenesExt]; split_ifs <;> ring
  have hG'_def (x : ℝ) : G' x = if 0 ≤ x then g' x else
      (-6) * g' (-x) + (-2 * (-8)) * g' (-2 * x) + (-3 * 3) * g' (-3 * x) := by
    dsimp [G']; split_ifs <;> ring
  have hG''_def (x : ℝ) : G'' x = if 0 ≤ x then g'' x else
      (-(-6)) * g'' (-x) + (-2 * (-2 * (-8))) * g'' (-2 * x) +
        (-3 * (-3 * 3)) * g'' (-3 * x) := by
    dsimp [G'']; split_ifs <;> ring
  have hG_Ici (x : ℝ) (hx : x ∈ Set.Ici (0 : ℝ)) : HasDerivWithinAt G (G' x) (Set.Ici 0) x :=
    ((hg1 x hx).congr (fun y hy ↦ by dsimp [G, hestenesExt]; rw [ite_eq_left (show 0 ≤ y from hy)])
      (by dsimp [G, hestenesExt]; rw [ite_eq_left (show 0 ≤ x from hx)])).congr_deriv
      (by dsimp [G']; rw [ite_eq_left (show 0 ≤ x from hx)])
  have hG'_Ici (x : ℝ) (hx : x ∈ Set.Ici (0 : ℝ)) : HasDerivWithinAt G' (G'' x) (Set.Ici 0) x :=
    ((hg2 x hx).congr (fun y hy ↦ by dsimp [G']; rw [ite_eq_left (show 0 ≤ y from hy)])
      (by dsimp [G']; rw [ite_eq_left (show 0 ≤ x from hx)])).congr_deriv
      (by dsimp [G'']; rw [ite_eq_left (show 0 ≤ x from hx)])
  have hdG (x : ℝ) : HasDerivAt G (G' x) x :=
    hasDerivAt_piecewise_hestenes hG_Ici hG_def hG'_def hg1 (by norm_num) (by norm_num) x
  have hdG' (x : ℝ) : HasDerivAt G' (G'' x) x :=
    hasDerivAt_piecewise_hestenes hG'_Ici hG'_def hG''_def hg2 (by norm_num) (by norm_num) x
  have hG''_cont : Continuous G'' := by
    have hIci : ContinuousOn G'' (Set.Ici 0) :=
      hg''.congr fun x hx ↦ by dsimp [G'']; rw [ite_eq_left (show 0 ≤ x from hx)]
    have hIic : ContinuousOn G'' (Set.Iic 0) := by
      have hc1 : ContinuousOn (fun x : ℝ ↦ g'' (-x)) (Set.Iic 0) :=
        hg''.comp continuous_neg.continuousOn fun x hx ↦ neg_nonneg.mpr hx
      have hc2 : ContinuousOn (fun x : ℝ ↦ g'' (-2 * x)) (Set.Iic 0) :=
        hg''.comp (continuousOn_const.mul continuousOn_id)
          fun x hx ↦ mul_nonneg_of_nonpos_of_nonpos (by norm_num) hx
      have hc3 : ContinuousOn (fun x : ℝ ↦ g'' (-3 * x)) (Set.Iic 0) :=
        hg''.comp (continuousOn_const.mul continuousOn_id)
          fun x hx ↦ mul_nonneg_of_nonpos_of_nonpos (by norm_num) hx
      refine (((hc1.const_mul 6).add (hc2.const_mul (-32))).add (hc3.const_mul 27)).congr
        fun x hx ↦ ?_
      rcases eq_or_lt_of_le (show x ≤ 0 from hx) with rfl | hlt
      · dsimp [G'']; rw [ite_eq_left le_rfl]; simp only [neg_zero, mul_zero]; ring
      · dsimp [G'']; rw [ite_eq_right (not_le.mpr hlt)]
    rw [← continuousOn_univ, ← Set.Iic_union_Ici]
    exact hIic.union_of_isClosed hIci isClosed_Iic isClosed_Ici
  have hderivG : deriv G = G' := funext fun x ↦ (hdG x).deriv
  have hderivG' : deriv G' = G'' := funext fun x ↦ (hdG' x).deriv
  have hG'_cd : ContDiff ℝ 1 G' := contDiff_one_iff_deriv.mpr
    ⟨fun x ↦ (hdG' x).differentiableAt, hderivG' ▸ hG''_cont⟩
  have hG_cd : ContDiff ℝ 2 G :=
    (contDiff_succ_iff_deriv (n := (1 : ℕ∞))).mpr
      ⟨fun x ↦ (hdG x).differentiableAt, fun h ↦ by simp at h, hderivG ▸ hG'_cd⟩
  refine ⟨hG_cd, fun x hx ↦ ⟨by dsimp [G, hestenesExt]; rw [ite_eq_left (show 0 ≤ x from hx)],
    by rw [hderivG]; dsimp [G']; rw [ite_eq_left (show 0 ≤ x from hx)],
    by rw [hderivG, hderivG']; dsimp [G'']; rw [ite_eq_left (show 0 ≤ x from hx)]⟩⟩

end BackwardPDE

end Papers.arxiv_2606_27259

end
end
