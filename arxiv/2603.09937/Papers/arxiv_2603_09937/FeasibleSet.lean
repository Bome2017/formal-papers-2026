module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Hay, Nir Sharon, "Anchor-Based Function
   Extrapolation with Proven Bounds and Projection Guarantees", arXiv:2603.09937 (v1),
   https://arxiv.org/abs/2603.09937v1. Original paper copyright (c) 2026 Guy Hay, Nir Sharon,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Domain Error Measures, Anchor Functions, and Minimal Feasible Sets

Formalizes Section 2.1 and Section 3.1 of Guy Hay and Nir Sharon, *Anchor-Based Function
Extrapolation with Proven Bounds and Projection Guarantees* (`arXiv:2603.09937v1`):

1. **Noisy in-domain observation model** (`noisySample`, `IsNoisySampleModel`) and **normed /
   measure-domain error functionals** (`sqError`, `rootError`, `domainInner`, `domainSqNorm`,
   `domainNorm`, `domainSqError`, `domainRootError`), together with bridges to Mathlib's canonical
   Hilbert space `Lp ℝ 2 (μ.restrict D)`, almost-everywhere disjoint union additivity
   $E_{\Omega \cup \Xi}(f, g) = E_\Omega(f, g) + E_\Xi(f, g)$, and general union subadditivity
   `domainSqError_union_le` ($E_{\Omega \cup \Xi}(f, g) \le E_\Omega(f, g) + E_\Xi(f, g)$).
2. **Anchor functions and feasible sets** (`IsAnchor`, `IsAnchorFamily`, `anchorFeasibleSet`,
   `minimalFeasibleSet`), proving closedness, convexity, monotonicity under adding anchors, target
   containment $f \in \mathcal{S}$, the diameter-type error bound
   $\|f - g\|_\Xi \le 2 \min_i \delta_i$, and exact attainment of $2\delta$ for a single anchor in
   any nontrivial real normed space.

## Main declarations

* `Papers.arxiv_2603_09937.noisySample`, `Papers.arxiv_2603_09937.IsNoisySampleModel`: noisy
  observation model $y_i = f(x_i) + \varepsilon_i$ with i.i.d. noise on $\Omega$.
* `Papers.arxiv_2603_09937.sqError`, `Papers.arxiv_2603_09937.rootError`,
  `Papers.arxiv_2603_09937.domainInner`, `Papers.arxiv_2603_09937.domainSqNorm`,
  `Papers.arxiv_2603_09937.domainNorm`, `Papers.arxiv_2603_09937.domainSqError`,
  `Papers.arxiv_2603_09937.domainRootError`,
  `Papers.arxiv_2603_09937.domainSqError_union_le`: squared and root domain errors in normed
  spaces and on concrete $L^2(D, \mu)$ function domains, with `Lp ℝ 2` bridges, `AEDisjoint` union
  additivity, and general union subadditivity.
* `Papers.arxiv_2603_09937.IsAnchor`, `Papers.arxiv_2603_09937.IsAnchorFamily`,
  `Papers.arxiv_2603_09937.anchorFeasibleSet`, `Papers.arxiv_2603_09937.minimalFeasibleSet`:
  certified anchor tolerances, single-anchor feasible balls, and multi-anchor minimal feasible
  intersections.
* `Papers.arxiv_2603_09937.target_mem_minimalFeasibleSet`,
  `Papers.arxiv_2603_09937.norm_sub_le_two_mul_inf_of_mem_minimalFeasibleSet`,
  `Papers.arxiv_2603_09937.IsAnchorFamily.target_mem_minimalFeasibleSet`,
  `Papers.arxiv_2603_09937.IsAnchorFamily.norm_sub_le_two_mul_inf`,
  `Papers.arxiv_2603_09937.exists_norm_sub_eq_two_mul_radius`: target containment,
  $2 \min_i \delta_i$ error bound across $\mathcal{S}$, and single-anchor tightness.

## Source correspondence

* `arXiv_main.tex`:
  - `\label{def_extra_function_problem}`, `\label{eqn:noisy_samples}`:
    `Papers.arxiv_2603_09937.noisySample`, `Papers.arxiv_2603_09937.IsNoisySampleModel`.
  - `\label{eq_ie_mse_objective_2}`: `Papers.arxiv_2603_09937.sqError`,
    `Papers.arxiv_2603_09937.rootError`, `Papers.arxiv_2603_09937.domainInner`,
    `Papers.arxiv_2603_09937.domainSqNorm`, `Papers.arxiv_2603_09937.domainNorm`,
    `Papers.arxiv_2603_09937.domainSqError`, `Papers.arxiv_2603_09937.domainRootError`.
  - `\label{def_anchor_functions}`, `\label{eq:delta-certificate}`:
    `Papers.arxiv_2603_09937.IsAnchor`, `Papers.arxiv_2603_09937.IsAnchorFamily`,
    `Papers.arxiv_2603_09937.anchorFeasibleSet_mono`,
    `Papers.arxiv_2603_09937.minimalFeasibleSet_mono`.
  - `\label{definition:feasible_space}`: `Papers.arxiv_2603_09937.anchorFeasibleSet`.
  - `\label{definition:full_feasible_space}`: `Papers.arxiv_2603_09937.minimalFeasibleSet`.
  - `\label{lemma:ext_bound}` / `\label{lemma:search_space_size_upper_bound}`:
    `Papers.arxiv_2603_09937.target_mem_minimalFeasibleSet`,
    `Papers.arxiv_2603_09937.norm_sub_le_two_mul_inf_of_mem_minimalFeasibleSet`,
    `Papers.arxiv_2603_09937.IsAnchorFamily.target_mem_minimalFeasibleSet`,
    `Papers.arxiv_2603_09937.IsAnchorFamily.norm_sub_le_two_mul_inf`,
    `Papers.arxiv_2603_09937.exists_norm_sub_eq_two_mul_radius`.

## Formalization Notes

None in this section.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_09937

open MeasureTheory Metric ProbabilityTheory Set
open scoped InnerProductSpace

/-! ### 1. Noisy Observation Model and Normed-Space Error Functionals -/

section NoisyObservations

/-- Noisy sample observation $y_i(\omega) = f(x_i) + \varepsilon_i(\omega)$ at sample location
`x i` with additive noise `ε i`. -/
def noisySample {X Ω₀ ι : Type*} (f : X → ℝ) (x : ι → X) (ε : ι → Ω₀ → ℝ) (i : ι) (ω : Ω₀) : ℝ :=
  f (x i) + ε i ω

/-- Definitional expansion of `Papers.arxiv_2603_09937.noisySample`. -/
theorem noisySample_def {X Ω₀ ι : Type*} (f : X → ℝ) (x : ι → X) (ε : ι → Ω₀ → ℝ) :
    noisySample f x ε = fun i ω ↦ f (x i) + ε i ω := by rfl

@[simp, grind =]
theorem noisySample_apply {X Ω₀ ι : Type*} (f : X → ℝ) (x : ι → X) (ε : ι → Ω₀ → ℝ)
    (i : ι) (ω : Ω₀) :
    noisySample f x ε i ω = f (x i) + ε i ω := by rfl

/-- Predicate recording in-domain noisy sampling hypotheses: sample points `x i` lie in `Ω` and
the additive noise variables `ε i` are mutually independent and identically distributed under
`P`. -/
def IsNoisySampleModel {X Ω₀ ι : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀) (Ω : Set X)
    (x : ι → X) (ε : ι → Ω₀ → ℝ) : Prop :=
  (∀ i, x i ∈ Ω) ∧ iIndepFun ε P ∧ Pairwise fun i j ↦ IdentDistrib (ε i) (ε j) P P

/-- Definitional expansion of `Papers.arxiv_2603_09937.IsNoisySampleModel`. -/
theorem isNoisySampleModel_def {X Ω₀ ι : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀) (Ω : Set X)
    (x : ι → X) (ε : ι → Ω₀ → ℝ) :
    IsNoisySampleModel P Ω x ε ↔
      (∀ i, x i ∈ Ω) ∧ iIndepFun ε P ∧ Pairwise fun i j ↦ IdentDistrib (ε i) (ε j) P P :=
  Iff.rfl

@[simp, grind =]
theorem isNoisySampleModel_iff {X Ω₀ ι : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} {Ω : Set X}
    {x : ι → X} {ε : ι → Ω₀ → ℝ} :
    IsNoisySampleModel P Ω x ε ↔
      (∀ i, x i ∈ Ω) ∧ iIndepFun ε P ∧ Pairwise fun i j ↦ IdentDistrib (ε i) (ε j) P P :=
  Iff.rfl

end NoisyObservations

section NormedErrors

variable {F : Type*} [SeminormedAddCommGroup F]

/-- Squared error $E(f, g) = \|f - g\|^2$ in a seminormed space. -/
def sqError (f g : F) : ℝ := ‖f - g‖ ^ 2

/-- Definitional expansion of `Papers.arxiv_2603_09937.sqError`. -/
theorem sqError_def (f g : F) : sqError f g = ‖f - g‖ ^ 2 := by rfl

/-- Unsquared (root) error $\mathcal{E}(f, g) = \|f - g\|$ in a seminormed space. -/
def rootError (f g : F) : ℝ := ‖f - g‖

/-- Definitional expansion of `Papers.arxiv_2603_09937.rootError`. -/
theorem rootError_def (f g : F) : rootError f g = ‖f - g‖ := by rfl

@[simp, grind =]
theorem sqError_self (f : F) : sqError f f = 0 := by simp [sqError_def]

@[simp, grind =]
theorem rootError_self (f : F) : rootError f f = 0 := by simp [rootError_def]

/-- Symmetry of `sqError`. -/
theorem sqError_comm (f g : F) : sqError f g = sqError g f := by
  rw [sqError_def, sqError_def, norm_sub_rev]

/-- Symmetry of `rootError`. -/
theorem rootError_comm (f g : F) : rootError f g = rootError g f := by
  rw [rootError_def, rootError_def, norm_sub_rev]

/-- Nonnegativity of `sqError`. -/
theorem sqError_nonneg (f g : F) : 0 ≤ sqError f g := sq_nonneg _

/-- Nonnegativity of `rootError`. -/
theorem rootError_nonneg (f g : F) : 0 ≤ rootError f g := norm_nonneg _

@[simp, grind =]
theorem sqrt_sqError (f g : F) : Real.sqrt (sqError f g) = rootError f g :=
  Real.sqrt_sq (norm_nonneg _)

@[simp, grind =]
theorem sq_rootError (f g : F) : rootError f g ^ 2 = sqError f g := by rfl

/-- Triangle inequality for `rootError`. -/
theorem rootError_triangle (f g h : F) : rootError f h ≤ rootError f g + rootError g h := by
  simpa only [rootError_def, ← dist_eq_norm] using dist_triangle f g h

end NormedErrors

section NormedErrorsDefinite

variable {F : Type*} [NormedAddCommGroup F]

@[simp, grind =]
theorem rootError_eq_zero_iff {f g : F} : rootError f g = 0 ↔ f = g := by
  rw [rootError_def, norm_eq_zero, sub_eq_zero]

@[simp, grind =]
theorem sqError_eq_zero_iff {f g : F} : sqError f g = 0 ↔ f = g := by
  rw [← sq_rootError, sq_eq_zero_iff, rootError_eq_zero_iff]

end NormedErrorsDefinite

/-! ### 2. Concrete $L^2(D, \mu)$ Domain Inner Products, Norms, and Errors -/

section DomainL2

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) (D : Set X)

/-- The $L^2(D, \mu)$ inner product $\langle u, v \rangle_D = \int_{x \in D} u(x) v(x)\,d\mu(x)$ of
two real-valued functions on a domain `D : Set X`. -/
def domainInner (u v : X → ℝ) : ℝ := ∫ x in D, u x * v x ∂μ

/-- Definitional expansion of `Papers.arxiv_2603_09937.domainInner`. -/
theorem domainInner_def (u v : X → ℝ) : domainInner μ D u v = ∫ x in D, u x * v x ∂μ := by rfl

/-- Symmetry of `domainInner`. -/
theorem domainInner_comm (u v : X → ℝ) : domainInner μ D u v = domainInner μ D v u := by
  simp only [domainInner_def, mul_comm]

/-- Squared $L^2(D, \mu)$ seminorm $\|u\|_D^2 = \int_{x \in D} u(x)^2\,d\mu(x)$. -/
def domainSqNorm (u : X → ℝ) : ℝ := ∫ x in D, u x ^ 2 ∂μ

/-- Definitional expansion of `Papers.arxiv_2603_09937.domainSqNorm`. -/
theorem domainSqNorm_def (u : X → ℝ) : domainSqNorm μ D u = ∫ x in D, u x ^ 2 ∂μ := by rfl

/-- `domainSqNorm μ D u` coincides with `domainInner μ D u u`. -/
theorem domainSqNorm_eq_domainInner_self (u : X → ℝ) :
    domainSqNorm μ D u = domainInner μ D u u := by
  simp only [domainSqNorm_def, domainInner_def, sq]

/-- Nonnegativity of `domainSqNorm`. -/
theorem domainSqNorm_nonneg (u : X → ℝ) : 0 ≤ domainSqNorm μ D u :=
  integral_nonneg fun _ ↦ sq_nonneg _

@[simp, grind =]
theorem domainSqNorm_zero : domainSqNorm μ D 0 = 0 := by simp [domainSqNorm_def]

/-- The $L^2(D, \mu)$ seminorm $\|u\|_D = \sqrt{\int_{x \in D} u(x)^2\,d\mu(x)}$. -/
def domainNorm (u : X → ℝ) : ℝ := Real.sqrt (domainSqNorm μ D u)

/-- Definitional expansion of `Papers.arxiv_2603_09937.domainNorm`. -/
theorem domainNorm_def (u : X → ℝ) : domainNorm μ D u = Real.sqrt (domainSqNorm μ D u) := by rfl

/-- Nonnegativity of `domainNorm`. -/
theorem domainNorm_nonneg (u : X → ℝ) : 0 ≤ domainNorm μ D u := Real.sqrt_nonneg _

@[simp, grind =]
theorem sq_domainNorm (u : X → ℝ) : domainNorm μ D u ^ 2 = domainSqNorm μ D u :=
  Real.sq_sqrt (domainSqNorm_nonneg μ D u)

@[simp, grind =]
theorem domainNorm_zero : domainNorm μ D 0 = 0 := by simp [domainNorm_def]

/-- Squared domain error $E_D(f, g) = \int_{x \in D} (f(x) - g(x))^2\,d\mu(x)$. -/
def domainSqError (f g : X → ℝ) : ℝ := ∫ x in D, (f x - g x) ^ 2 ∂μ

/-- Definitional expansion of `Papers.arxiv_2603_09937.domainSqError`. -/
theorem domainSqError_def (f g : X → ℝ) :
    domainSqError μ D f g = ∫ x in D, (f x - g x) ^ 2 ∂μ := by rfl

/-- `domainSqError μ D f g` equals `domainSqNorm μ D (f - g)`. -/
theorem domainSqError_eq_domainSqNorm_sub (f g : X → ℝ) :
    domainSqError μ D f g = domainSqNorm μ D (f - g) := by rfl

/-- Nonnegativity of `domainSqError`. -/
theorem domainSqError_nonneg (f g : X → ℝ) : 0 ≤ domainSqError μ D f g :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Symmetry of `domainSqError`. -/
theorem domainSqError_comm (f g : X → ℝ) : domainSqError μ D f g = domainSqError μ D g f := by
  rw [domainSqError_def, domainSqError_def]
  congr 1
  ext x
  ring

@[simp, grind =]
theorem domainSqError_self (f : X → ℝ) : domainSqError μ D f f = 0 := by
  simp [domainSqError_def]

/-- Root domain error $\mathcal{E}_D(f, g) = \|f - g\|_D = \sqrt{E_D(f, g)}$. -/
def domainRootError (f g : X → ℝ) : ℝ := domainNorm μ D (f - g)

/-- Definitional expansion of `Papers.arxiv_2603_09937.domainRootError`. -/
theorem domainRootError_def (f g : X → ℝ) :
    domainRootError μ D f g = domainNorm μ D (f - g) := by rfl

@[simp, grind =]
theorem sqrt_domainSqError (f g : X → ℝ) :
    Real.sqrt (domainSqError μ D f g) = domainRootError μ D f g := by rfl

@[simp, grind =]
theorem sq_domainRootError (f g : X → ℝ) :
    domainRootError μ D f g ^ 2 = domainSqError μ D f g :=
  sq_domainNorm μ D (f - g)

/-- Nonnegativity of `domainRootError`. -/
theorem domainRootError_nonneg (f g : X → ℝ) : 0 ≤ domainRootError μ D f g :=
  domainNorm_nonneg μ D (f - g)

/-- Symmetry of `domainRootError`. -/
theorem domainRootError_comm (f g : X → ℝ) :
    domainRootError μ D f g = domainRootError μ D g f := by
  rw [← sqrt_domainSqError, ← sqrt_domainSqError, domainSqError_comm]

@[simp, grind =]
theorem domainRootError_self (f : X → ℝ) : domainRootError μ D f f = 0 := by
  rw [← sqrt_domainSqError, domainSqError_self, Real.sqrt_zero]

/-- Bridge from `domainInner` to the inner product of `Lp ℝ 2 (μ.restrict D)`. -/
theorem domainInner_eq_lp_inner {u v : X → ℝ}
    (hu : MemLp u 2 (μ.restrict D)) (hv : MemLp v 2 (μ.restrict D)) :
    domainInner μ D u v = ⟪hu.toLp u, hv.toLp v⟫_ℝ := by
  rw [domainInner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hux hvx
  simp [hux, hvx, mul_comm]

/-- Bridge from `domainSqNorm` to the squared norm in `Lp ℝ 2 (μ.restrict D)`. -/
theorem domainSqNorm_eq_lp_norm_sq {u : X → ℝ} (hu : MemLp u 2 (μ.restrict D)) :
    domainSqNorm μ D u = ‖hu.toLp u‖ ^ 2 := by
  rw [domainSqNorm_eq_domainInner_self, domainInner_eq_lp_inner μ D hu hu,
    real_inner_self_eq_norm_sq]

/-- Bridge from `domainNorm` to the norm in `Lp ℝ 2 (μ.restrict D)`. -/
theorem domainNorm_eq_lp_norm {u : X → ℝ} (hu : MemLp u 2 (μ.restrict D)) :
    domainNorm μ D u = ‖hu.toLp u‖ := by
  rw [domainNorm_def, domainSqNorm_eq_lp_norm_sq μ D hu, Real.sqrt_sq (norm_nonneg _)]

/-- Bridge from `domainRootError` to `rootError` in `Lp ℝ 2 (μ.restrict D)`. -/
theorem domainRootError_eq_lp_rootError {f g : X → ℝ}
    (hf : MemLp f 2 (μ.restrict D)) (hg : MemLp g 2 (μ.restrict D)) :
    domainRootError μ D f g = rootError (hf.toLp f) (hg.toLp g) := by
  rw [domainRootError_def, domainNorm_eq_lp_norm μ D (hf.sub hg), rootError_def,
    MemLp.toLp_sub hf hg]

/-- Cauchy--Schwarz inequality for `domainInner` and `domainNorm`. -/
theorem abs_domainInner_le_mul_domainNorm {u v : X → ℝ}
    (hu : MemLp u 2 (μ.restrict D)) (hv : MemLp v 2 (μ.restrict D)) :
    |domainInner μ D u v| ≤ domainNorm μ D u * domainNorm μ D v := by
  rw [domainInner_eq_lp_inner μ D hu hv, domainNorm_eq_lp_norm μ D hu,
    domainNorm_eq_lp_norm μ D hv]
  exact abs_real_inner_le_norm _ _

/-- Triangle inequality for `domainRootError` on square-integrable functions. -/
theorem domainRootError_triangle {f g h : X → ℝ}
    (hf : MemLp f 2 (μ.restrict D)) (hg : MemLp g 2 (μ.restrict D))
    (hh : MemLp h 2 (μ.restrict D)) :
    domainRootError μ D f h ≤ domainRootError μ D f g + domainRootError μ D g h := by
  rw [domainRootError_eq_lp_rootError μ D hf hh, domainRootError_eq_lp_rootError μ D hf hg,
    domainRootError_eq_lp_rootError μ D hg hh]
  exact rootError_triangle _ _ _

/-- Additivity of squared domain error $E_{\Omega \cup \Xi}(f, g) = E_\Omega(f, g) + E_\Xi(f, g)$
across almost-everywhere disjoint domains $\Omega$ and $\Xi$. -/
theorem domainSqError_union_of_aeDisjoint {Ω Ξ : Set X}
    (hΞ : NullMeasurableSet Ξ μ) (hdisj : AEDisjoint μ Ω Ξ)
    {f g : X → ℝ} (hfg : MemLp (f - g) 2 (μ.restrict (Ω ∪ Ξ))) :
    domainSqError μ (Ω ∪ Ξ) f g = domainSqError μ Ω f g + domainSqError μ Ξ f g := by
  have hint : IntegrableOn (fun x ↦ (f x - g x) ^ 2) (Ω ∪ Ξ) μ := hfg.integrable_sq
  exact setIntegral_union₀ hdisj hΞ hint.left_of_union hint.right_of_union

/-- Subadditivity of squared domain error
$E_{\Omega \cup \Xi}(f, g) \le E_\Omega(f, g) + E_\Xi(f, g)$ for arbitrary (possibly overlapping,
not necessarily measurable) domains $\Omega$ and $\Xi$. -/
theorem domainSqError_union_le {Ω Ξ : Set X} {f g : X → ℝ}
    (hfg : MemLp (f - g) 2 (μ.restrict (Ω ∪ Ξ))) :
    domainSqError μ (Ω ∪ Ξ) f g ≤ domainSqError μ Ω f g + domainSqError μ Ξ f g := by
  have hint : IntegrableOn (fun x ↦ (f x - g x) ^ 2) (Ω ∪ Ξ) μ := hfg.integrable_sq
  have hintΩ : IntegrableOn (fun x ↦ (f x - g x) ^ 2) Ω μ := hint.mono_set subset_union_left
  have hintΞ : IntegrableOn (fun x ↦ (f x - g x) ^ 2) Ξ μ := hint.mono_set subset_union_right
  calc
    domainSqError μ (Ω ∪ Ξ) f g
        = ∫ x, (f x - g x) ^ 2 ∂(μ.restrict (Ω ∪ Ξ)) := rfl
    _ ≤ ∫ x, (f x - g x) ^ 2 ∂(μ.restrict Ω + μ.restrict Ξ) :=
        integral_mono_measure (Measure.restrict_union_le Ω Ξ)
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Integrable.add_measure hintΩ hintΞ)
    _ = domainSqError μ Ω f g + domainSqError μ Ξ f g :=
        integral_add_measure hintΩ hintΞ

end DomainL2

/-! ### 3. Anchor Functions, Feasible Sets, and Search-Space Error Bounds (Section 3.1) -/

section FeasibleSets

variable {F : Type*} [SeminormedAddCommGroup F]

/-- `IsAnchor f a δ` states that `a` is a certified `δ`-anchor function for target `f` with
positive tolerance `δ > 0` and `‖f - a‖ ≤ δ`. -/
def IsAnchor (f a : F) (δ : ℝ) : Prop := 0 < δ ∧ ‖f - a‖ ≤ δ

/-- Definitional expansion of `Papers.arxiv_2603_09937.IsAnchor`. -/
theorem isAnchor_def (f a : F) (δ : ℝ) : IsAnchor f a δ ↔ 0 < δ ∧ ‖f - a‖ ≤ δ := Iff.rfl

@[simp, grind =]
theorem isAnchor_iff {f a : F} {δ : ℝ} : IsAnchor f a δ ↔ 0 < δ ∧ ‖f - a‖ ≤ δ := Iff.rfl

/-- `IsAnchorFamily f a δ` states that `(a i)_{i : ι}` is a family of certified `(δ i)`-anchors
for target `f`. -/
def IsAnchorFamily {ι : Type*} (f : F) (a : ι → F) (δ : ι → ℝ) : Prop :=
  ∀ i, IsAnchor f (a i) (δ i)

/-- Definitional expansion of `Papers.arxiv_2603_09937.IsAnchorFamily`. -/
theorem isAnchorFamily_def {ι : Type*} (f : F) (a : ι → F) (δ : ι → ℝ) :
    IsAnchorFamily f a δ ↔ ∀ i, IsAnchor f (a i) (δ i) := Iff.rfl

@[simp, grind =]
theorem isAnchorFamily_iff {ι : Type*} {f : F} {a : ι → F} {δ : ι → ℝ} :
    IsAnchorFamily f a δ ↔ ∀ i, 0 < δ i ∧ ‖f - a i‖ ≤ δ i := Iff.rfl

/-- Single-anchor feasible set
$\mathcal{S}(a, \delta) = \{g \in \mathcal{F} : \|g - a\|_\Xi \le \delta\}$. -/
def anchorFeasibleSet (a : F) (δ : ℝ) : Set F := {g : F | ‖g - a‖ ≤ δ}

/-- Definitional expansion of `Papers.arxiv_2603_09937.anchorFeasibleSet`. -/
theorem anchorFeasibleSet_def (a : F) (δ : ℝ) :
    anchorFeasibleSet a δ = {g : F | ‖g - a‖ ≤ δ} := by rfl

@[simp, grind =]
theorem mem_anchorFeasibleSet_iff {a g : F} {δ : ℝ} :
    g ∈ anchorFeasibleSet a δ ↔ ‖g - a‖ ≤ δ := Iff.rfl

/-- `anchorFeasibleSet a δ` coincides with the metric closed ball `Metric.closedBall a δ`. -/
theorem anchorFeasibleSet_eq_closedBall (a : F) (δ : ℝ) :
    anchorFeasibleSet a δ = closedBall a δ := by
  ext g
  simp [anchorFeasibleSet_def, mem_closedBall, dist_eq_norm]

/-- Every single-anchor feasible set is norm-closed. -/
theorem isClosed_anchorFeasibleSet (a : F) (δ : ℝ) : IsClosed (anchorFeasibleSet a δ) := by
  rw [anchorFeasibleSet_eq_closedBall]
  exact isClosed_closedBall

/-- Every single-anchor feasible set in a real seminormed vector space is convex. -/
theorem convex_anchorFeasibleSet [NormedSpace ℝ F] (a : F) (δ : ℝ) :
    Convex ℝ (anchorFeasibleSet a δ) := by
  rw [anchorFeasibleSet_eq_closedBall]
  exact convex_closedBall a δ

/-- For `0 ≤ δ`, the anchor `a` itself lies in `anchorFeasibleSet a δ`. -/
theorem self_mem_anchorFeasibleSet (a : F) {δ : ℝ} (hδ : 0 ≤ δ) :
    a ∈ anchorFeasibleSet a δ := by
  simpa using hδ

/-- Multi-anchor minimal feasible set $\mathcal{S} = \bigcap_i \mathcal{S}(a_i, \delta_i)$. -/
def minimalFeasibleSet {ι : Type*} (a : ι → F) (δ : ι → ℝ) : Set F :=
  ⋂ i, anchorFeasibleSet (a i) (δ i)

/-- Definitional expansion of `Papers.arxiv_2603_09937.minimalFeasibleSet`. -/
theorem minimalFeasibleSet_def {ι : Type*} (a : ι → F) (δ : ι → ℝ) :
    minimalFeasibleSet a δ = ⋂ i, anchorFeasibleSet (a i) (δ i) := by rfl

@[simp, grind =]
theorem mem_minimalFeasibleSet_iff {ι : Type*} {a : ι → F} {δ : ι → ℝ} {g : F} :
    g ∈ minimalFeasibleSet a δ ↔ ∀ i, ‖g - a i‖ ≤ δ i := by
  simp [minimalFeasibleSet_def]

/-- The minimal feasible set of a single anchor coincides with `anchorFeasibleSet`. -/
@[simp]
theorem minimalFeasibleSet_unique {ι : Type*} [Unique ι] (a : ι → F) (δ : ι → ℝ) :
    minimalFeasibleSet a δ = anchorFeasibleSet (a default) (δ default) := by
  ext g
  simp [Unique.forall_iff]

/-- Every multi-anchor minimal feasible set is norm-closed. -/
theorem isClosed_minimalFeasibleSet {ι : Type*} (a : ι → F) (δ : ι → ℝ) :
    IsClosed (minimalFeasibleSet a δ) :=
  isClosed_iInter fun i ↦ isClosed_anchorFeasibleSet (a i) (δ i)

/-- Every multi-anchor minimal feasible set in a real seminormed vector space is convex. -/
theorem convex_minimalFeasibleSet [NormedSpace ℝ F] {ι : Type*} (a : ι → F) (δ : ι → ℝ) :
    Convex ℝ (minimalFeasibleSet a δ) :=
  convex_iInter fun i ↦ convex_anchorFeasibleSet (a i) (δ i)

/-- Increasing a certified anchor tolerance enlarges the single-anchor feasible set. -/
theorem anchorFeasibleSet_mono (a : F) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    anchorFeasibleSet a δ₁ ⊆ anchorFeasibleSet a δ₂ := fun _ hg ↦
  mem_anchorFeasibleSet_iff.mpr ((mem_anchorFeasibleSet_iff.mp hg).trans hδ)

/-- Pointwise larger anchor tolerances enlarge the multi-anchor minimal feasible set. -/
theorem minimalFeasibleSet_mono {ι : Type*} (a : ι → F) {δ₁ δ₂ : ι → ℝ} (hδ : ∀ i, δ₁ i ≤ δ₂ i) :
    minimalFeasibleSet a δ₁ ⊆ minimalFeasibleSet a δ₂ := fun _ hg ↦
  mem_minimalFeasibleSet_iff.mpr fun i ↦ ((mem_minimalFeasibleSet_iff.mp hg) i).trans (hδ i)

/-- Enlarging the anchor collection along any map `e : κ → ι` can only shrink (never enlarge) the
minimal feasible set. -/
theorem minimalFeasibleSet_anti_reindex {ι κ : Type*} (e : κ → ι) (a : ι → F) (δ : ι → ℝ) :
    minimalFeasibleSet a δ ⊆ minimalFeasibleSet (a ∘ e) (δ ∘ e) := fun _ hg ↦
  mem_minimalFeasibleSet_iff.mpr fun k ↦ (mem_minimalFeasibleSet_iff.mp hg) (e k)

/-- Target containment in the minimal feasible set: if every anchor satisfies the tolerance bound
`‖f - a i‖ ≤ δ i`, then `f ∈ minimalFeasibleSet a δ`. -/
theorem target_mem_minimalFeasibleSet {ι : Type*} {f : F} {a : ι → F} {δ : ι → ℝ}
    (hf : ∀ i, ‖f - a i‖ ≤ δ i) :
    f ∈ minimalFeasibleSet a δ :=
  mem_minimalFeasibleSet_iff.mpr hf

/-- Target containment in `minimalFeasibleSet` specialized to `IsAnchorFamily`. -/
theorem IsAnchorFamily.target_mem_minimalFeasibleSet {ι : Type*} {f : F} {a : ι → F} {δ : ι → ℝ}
    (hf : IsAnchorFamily f a δ) :
    f ∈ minimalFeasibleSet a δ :=
  Papers.arxiv_2603_09937.target_mem_minimalFeasibleSet fun i ↦ (hf i).2

/-- Diameter-type search-space error bound: for any nonempty finite anchor family satisfying
`∀ i, ‖f - a i‖ ≤ δ i` and any `g ∈ minimalFeasibleSet a δ`, `‖f - g‖ ≤ 2 * min_i (δ i)`. -/
theorem norm_sub_le_two_mul_inf_of_mem_minimalFeasibleSet {ι : Type*} [Fintype ι] [Nonempty ι]
    {f g : F} {a : ι → F} {δ : ι → ℝ} (hf : ∀ i, ‖f - a i‖ ≤ δ i)
    (hg : g ∈ minimalFeasibleSet a δ) :
    ‖f - g‖ ≤ 2 * Finset.univ.inf' Finset.univ_nonempty δ := by
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty δ
  have hg₀ : ‖g - a i₀‖ ≤ δ i₀ := (mem_minimalFeasibleSet_iff.mp hg) i₀
  have hf₀ : ‖f - a i₀‖ ≤ δ i₀ := hf i₀
  calc ‖f - g‖
      = ‖(f - a i₀) + (a i₀ - g)‖ := by abel_nf
    _ ≤ ‖f - a i₀‖ + ‖a i₀ - g‖ := norm_add_le _ _
    _ = ‖f - a i₀‖ + ‖g - a i₀‖ := by rw [norm_sub_rev (a i₀) g]
    _ ≤ δ i₀ + δ i₀ := add_le_add hf₀ hg₀
    _ = 2 * Finset.univ.inf' Finset.univ_nonempty δ := by rw [hi₀]; ring

/-- Diameter-type search-space error bound specialized to `IsAnchorFamily`. -/
theorem IsAnchorFamily.norm_sub_le_two_mul_inf {ι : Type*} [Fintype ι] [Nonempty ι]
    {f g : F} {a : ι → F} {δ : ι → ℝ} (hf : IsAnchorFamily f a δ)
    (hg : g ∈ minimalFeasibleSet a δ) :
    ‖f - g‖ ≤ 2 * Finset.univ.inf' Finset.univ_nonempty δ :=
  norm_sub_le_two_mul_inf_of_mem_minimalFeasibleSet (fun i ↦ (hf i).2) hg

/-- Single-anchor tightness of the $2\delta$ feasible-set diameter bound: in any nontrivial real
normed space, for every anchor `a` and radius `δ ≥ 0`, there exist `f` and `g` in
`anchorFeasibleSet a δ` achieving exact equality `‖f - g‖ = 2 * δ`. -/
theorem exists_norm_sub_eq_two_mul_radius {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] (a : E) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ f g : E, f ∈ anchorFeasibleSet a δ ∧ g ∈ anchorFeasibleSet a δ ∧ ‖f - g‖ = 2 * δ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  let u : E := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn]
  refine ⟨a + δ • u, a - δ • u, ?_, ?_, ?_⟩
  · rw [mem_anchorFeasibleSet_iff, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ, hu,
      mul_one]
  · rw [mem_anchorFeasibleSet_iff, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hδ, hu, mul_one]
  · have hdiff : (a + δ • u) - (a - δ • u) = (2 * δ) • u := by
      rw [two_mul, add_smul]
      abel
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity), hu, mul_one]

end FeasibleSets

end Papers.arxiv_2603_09937
