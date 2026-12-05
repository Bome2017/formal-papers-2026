module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei ShuAng, "A Proof for Generalized
   Egalitarianism", arXiv:2610.40312 (v1), https://arxiv.org/abs/2610.40312v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Core Domains, Mixtures, and Smooth Directions for Lorenz-Curve Ordering

This module formalizes the foundational carrier spaces, functionals, mixture operations,
smooth perturbation spaces, and preference axioms for Lorenz curves on the unit interval
$[0, 1]$ equipped with the uniform norm on $C([0, 1])$.

## Main declarations

* `Papers.arxiv_2610_40312.extendIcc`: extension of $f \in C([0, 1])$ to $\mathbb{R}$ via
  projection onto $[0, 1]$.
* `Papers.arxiv_2610_40312.ofContinuousOn`: construction of an element of $C([0, 1])$ from a
  function continuous on $[0, 1]$.
* `Papers.arxiv_2610_40312.LorenzDomain`: the Lorenz curve domain $\mathcal{L} \subset C([0, 1])$
  consisting of continuous, monotone, convex curves $L$ with $L(0) = 0$ and $L(1) = 1$.
* `Papers.arxiv_2610_40312.StrictLorenzDomain`: the strictly increasing Lorenz domain
  $\mathcal{L}^\uparrow \subset \mathcal{L}$.
* `Papers.arxiv_2610_40312.InverseLorenzDomain`: the inverse chart $Y \subset C([0, 1])$ of
  strictly increasing concave curves $F$ with $F(0) = 0$ and $F(1) = 1$.
* `Papers.arxiv_2610_40312.equalityCurve`: the equality curve $E(x) = x$.
* `Papers.arxiv_2610_40312.lorenzArea` and `Papers.arxiv_2610_40312.giniIndex`: the area
  functional $A(L) = \int_0^1 L(x)\,dx$ and Gini index $J(L) = 1 - 2A(L)$.
* `Papers.arxiv_2610_40312.primalMixture`: the primal mixture $\lambda L + (1 - \lambda)M$.
* `Papers.arxiv_2610_40312.SmoothIcc` and `Papers.arxiv_2610_40312.SmoothDirection`: the
  smooth function space $C^\infty([0, 1])$ and the endpoint-vanishing direction space
  $V = \{h \in C^\infty([0, 1]) : h(0) = h(1) = 0\}$.
* `Papers.arxiv_2610_40312.derivIcc`, `Papers.arxiv_2610_40312.iteratedDerivIcc`, and
  `Papers.arxiv_2610_40312.smoothDeriv`: derivatives on $[0, 1]$ with one-sided endpoint
  derivatives.
* `Papers.arxiv_2610_40312.IsReferenceGap`, `Papers.arxiv_2610_40312.defaultReferenceGap`,
  `Papers.arxiv_2610_40312.refCurvMin`, `Papers.arxiv_2610_40312.refCurvMax`, and
  `Papers.arxiv_2610_40312.refScaleConst`: reference gap functions $q \in V$ with $q'' < 0$ and
  $\|q'\|_\infty = 1$, concrete witness $q_0(x) = x(1-x)$, and curvature/scale constants
  $a_q, b_q, C_q$.
* `Papers.arxiv_2610_40312.IndiffRel`, `Papers.arxiv_2610_40312.StrictRel`,
  `Papers.arxiv_2610_40312.RepresentsOn`, `Papers.arxiv_2610_40312.IsAffineOn`, and the primal
  preference axioms (`IsCompletePreorderOnLorenz`, `SatisfiesPrimalIndependence`,
  `SatisfiesUniformContinuity`, `SatisfiesWeakLorenzDominance`, `SatisfiesNontriviality`).

## Source correspondence

* Definition 1 (`\label{def:lorenz-domain}`, lines 185–200): `LorenzDomain`, `StrictLorenzDomain`,
  `equalityCurve`, `lorenzArea`, `giniIndex`.
* Definition 2 (`\label{def:mixtures}`, lines 202–220): `InverseLorenzDomain`, `primalMixture`.
* Preference definitions and Axioms 1–5 (`\label{ax:weak-order}` through
  `\label{ax:nontriviality}`, lines 222–264): `IndiffRel`, `StrictRel`, `RepresentsOn`,
  `IsAffineOn`, `IsCompletePreorderOnLorenz`, `SatisfiesPrimalIndependence`,
  `SatisfiesUniformContinuity`, `SatisfiesWeakLorenzDominance`, `SatisfiesNontriviality`.
* Subsection 3.2 (`\label{subsec:smooth-directions}`, lines 1084–1133): `SmoothIcc`,
  `SmoothDirection`, `derivIcc`, `iteratedDerivIcc`, `smoothDeriv`, `IsReferenceGap`,
  `defaultReferenceGap`, `refCurvMin`, `refCurvMax`, `refScaleConst`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_40312

open scoped unitInterval Topology ContDiff

/-! ### 1. Extension of continuous functions on $[0, 1]$ to $\mathbb{R}$ -/

/-- Extension of a continuous function $f \in C([0, 1])$ to $\mathbb{R}$ by clamping arguments to
$[0, 1]$ via `Set.projIcc`. -/
noncomputable def extendIcc (f : C(unitInterval, ℝ)) (x : ℝ) : ℝ :=
  f (Set.projIcc 0 1 zero_le_one x)

theorem extendIcc_def (f : C(unitInterval, ℝ)) (x : ℝ) :
    extendIcc f x = f (Set.projIcc 0 1 zero_le_one x) :=
  rfl

@[simp, grind =]
theorem extendIcc_coe (f : C(unitInterval, ℝ)) (x : unitInterval) :
    extendIcc f x = f x := by
  simp [extendIcc]

theorem extendIcc_of_mem (f : C(unitInterval, ℝ)) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    extendIcc f x = f ⟨x, hx⟩ := by
  simp [extendIcc, Set.projIcc_of_mem zero_le_one hx]

theorem extendIcc_of_le_zero (f : C(unitInterval, ℝ)) {x : ℝ} (hx : x ≤ 0) :
    extendIcc f x = f 0 := by
  rw [extendIcc, Set.projIcc_of_le_left zero_le_one hx]
  rfl

theorem extendIcc_of_one_le (f : C(unitInterval, ℝ)) {x : ℝ} (hx : 1 ≤ x) :
    extendIcc f x = f 1 := by
  rw [extendIcc, Set.projIcc_of_right_le zero_le_one hx]
  rfl

@[continuity, fun_prop]
theorem continuous_extendIcc (f : C(unitInterval, ℝ)) : Continuous (extendIcc f) :=
  f.continuous.comp continuous_projIcc

theorem continuousOn_extendIcc (f : C(unitInterval, ℝ)) (s : Set ℝ) :
    ContinuousOn (extendIcc f) s :=
  (continuous_extendIcc f).continuousOn

@[simp]
theorem extendIcc_zero (x : ℝ) : extendIcc 0 x = 0 :=
  rfl

@[simp]
theorem extendIcc_one (x : ℝ) : extendIcc 1 x = 1 :=
  rfl

@[simp]
theorem extendIcc_add (f g : C(unitInterval, ℝ)) (x : ℝ) :
    extendIcc (f + g) x = extendIcc f x + extendIcc g x :=
  rfl

@[simp]
theorem extendIcc_sub (f g : C(unitInterval, ℝ)) (x : ℝ) :
    extendIcc (f - g) x = extendIcc f x - extendIcc g x :=
  rfl

@[simp]
theorem extendIcc_neg (f : C(unitInterval, ℝ)) (x : ℝ) :
    extendIcc (-f) x = -extendIcc f x :=
  rfl

@[simp]
theorem extendIcc_smul (c : ℝ) (f : C(unitInterval, ℝ)) (x : ℝ) :
    extendIcc (c • f) x = c * extendIcc f x :=
  rfl

@[simp]
theorem extendIcc_mul (f g : C(unitInterval, ℝ)) (x : ℝ) :
    extendIcc (f * g) x = extendIcc f x * extendIcc g x :=
  rfl

theorem abs_extendIcc_le_norm (f : C(unitInterval, ℝ)) (x : ℝ) :
    |extendIcc f x| ≤ ‖f‖ :=
  ContinuousMap.norm_coe_le_norm f (Set.projIcc 0 1 zero_le_one x)

theorem ext_extendIcc {f g : C(unitInterval, ℝ)}
    (h : Set.EqOn (extendIcc f) (extendIcc g) (Set.Icc 0 1)) : f = g := by
  ext x
  simpa using h x.2

/-- Restriction of a function $g : \mathbb{R} \to \mathbb{R}$ continuous on $[0, 1]$ to an element
of $C([0, 1])$. -/
def ofContinuousOn (g : ℝ → ℝ) (hg : ContinuousOn g (Set.Icc 0 1)) : C(unitInterval, ℝ) :=
  ⟨(Set.Icc 0 1).domRestrict g, continuousOn_iff_continuous_domRestrict.mp hg⟩

theorem ofContinuousOn_def (g : ℝ → ℝ) (hg : ContinuousOn g (Set.Icc 0 1)) :
    ofContinuousOn g hg =
      ⟨(Set.Icc 0 1).domRestrict g, continuousOn_iff_continuous_domRestrict.mp hg⟩ :=
  rfl

@[simp, grind =]
theorem ofContinuousOn_apply (g : ℝ → ℝ) (hg : ContinuousOn g (Set.Icc 0 1))
    (x : unitInterval) : ofContinuousOn g hg x = g x :=
  rfl

theorem extendIcc_ofContinuousOn_eq_on (g : ℝ → ℝ) (hg : ContinuousOn g (Set.Icc 0 1))
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) : extendIcc (ofContinuousOn g hg) x = g x := by
  rw [extendIcc_of_mem _ hx, ofContinuousOn_apply]

theorem eqOn_extendIcc_ofContinuousOn (g : ℝ → ℝ) (hg : ContinuousOn g (Set.Icc 0 1)) :
    Set.EqOn (extendIcc (ofContinuousOn g hg)) g (Set.Icc 0 1) :=
  fun _ hx ↦ extendIcc_ofContinuousOn_eq_on g hg hx

/-! ### 2. Lorenz domains, equality curve, area functional, and Gini index -/

/-- The Lorenz domain $\mathcal{L} \subset C([0, 1])$ consisting of continuous, monotone, convex
functions $L$ on $[0, 1]$ satisfying $L(0) = 0$ and $L(1) = 1$. -/
def LorenzDomain : Set C(unitInterval, ℝ) :=
  {L : C(unitInterval, ℝ) |
    L 0 = 0 ∧ L 1 = 1 ∧ Monotone L ∧ ConvexOn ℝ (Set.Icc 0 1) (extendIcc L)}

theorem lorenzDomain_def :
    LorenzDomain =
      {L : C(unitInterval, ℝ) |
        L 0 = 0 ∧ L 1 = 1 ∧ Monotone L ∧ ConvexOn ℝ (Set.Icc 0 1) (extendIcc L)} :=
  rfl

@[simp, grind =]
theorem mem_lorenzDomain_iff (L : C(unitInterval, ℝ)) :
    L ∈ LorenzDomain ↔
      L 0 = 0 ∧ L 1 = 1 ∧ Monotone L ∧ ConvexOn ℝ (Set.Icc 0 1) (extendIcc L) :=
  Iff.rfl

/-- Equivalence of `LorenzDomain` membership with the explicit inequality formulation
on $[0, 1]$. -/
theorem mem_lorenzDomain_iff_convex_comb (L : C(unitInterval, ℝ)) :
    L ∈ LorenzDomain ↔
      L 0 = 0 ∧ L 1 = 1 ∧ (∀ x y : unitInterval, x ≤ y → L x ≤ L y) ∧
        (∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → ∀ l : ℝ, l ∈ Set.Icc 0 1 →
          extendIcc L (l * x + (1 - l) * y) ≤ l * extendIcc L x + (1 - l) * extendIcc L y) := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro hconv x y hx hy l hl
    simpa [smul_eq_mul] using hconv.2 hx hy hl.1 (sub_nonneg.mpr hl.2) (add_sub_cancel l 1)
  · intro h
    refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hb_eq : b = 1 - a := by linarith
    have ha_le : a ≤ 1 := by linarith
    rw [hb_eq]
    simpa [smul_eq_mul] using h x y hx hy a ⟨ha, ha_le⟩

theorem nonneg_of_mem_lorenzDomain {L : C(unitInterval, ℝ)} (hL : L ∈ LorenzDomain)
    (x : unitInterval) : 0 ≤ L x := by
  rw [← hL.1]
  exact hL.2.2.1 (unitInterval.nonneg x)

theorem le_one_of_mem_lorenzDomain {L : C(unitInterval, ℝ)} (hL : L ∈ LorenzDomain)
    (x : unitInterval) : L x ≤ 1 := by
  rw [← hL.2.1]
  exact hL.2.2.1 (unitInterval.le_one x)

theorem mem_Icc_of_mem_lorenzDomain {L : C(unitInterval, ℝ)} (hL : L ∈ LorenzDomain)
    (x : unitInterval) : L x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨nonneg_of_mem_lorenzDomain hL x, le_one_of_mem_lorenzDomain hL x⟩

theorem le_coe_of_mem_lorenzDomain {L : C(unitInterval, ℝ)} (hL : L ∈ LorenzDomain)
    (x : unitInterval) : L x ≤ (x : ℝ) := by
  have hconv := (mem_lorenzDomain_iff_convex_comb L).mp hL |>.2.2.2
  have h := hconv 1 0 ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ (x : ℝ) x.2
  have hmul : (x : ℝ) * 1 + (1 - (x : ℝ)) * 0 = (x : ℝ) := by ring
  rw [hmul, extendIcc_coe, extendIcc_of_one_le _ le_rfl, extendIcc_of_le_zero _ le_rfl,
    hL.1, hL.2.1] at h
  linarith

/-- The strictly increasing Lorenz domain $\mathcal{L}^\uparrow \subset \mathcal{L}$. -/
def StrictLorenzDomain : Set C(unitInterval, ℝ) :=
  {L : C(unitInterval, ℝ) | L ∈ LorenzDomain ∧ StrictMono L}

theorem strictLorenzDomain_def :
    StrictLorenzDomain = {L : C(unitInterval, ℝ) | L ∈ LorenzDomain ∧ StrictMono L} :=
  rfl

@[simp, grind =]
theorem mem_strictLorenzDomain_iff (L : C(unitInterval, ℝ)) :
    L ∈ StrictLorenzDomain ↔ L ∈ LorenzDomain ∧ StrictMono L :=
  Iff.rfl

theorem strictLorenzDomain_subset_lorenzDomain : StrictLorenzDomain ⊆ LorenzDomain :=
  fun _ h ↦ h.1

/-- The equality curve $E(x) = x$ on $[0, 1]$. -/
def equalityCurve : C(unitInterval, ℝ) :=
  ⟨fun x : unitInterval ↦ (x : ℝ), continuous_subtype_val⟩

theorem equalityCurve_def :
    equalityCurve = ⟨fun x : unitInterval ↦ (x : ℝ), continuous_subtype_val⟩ :=
  rfl

@[simp, grind =]
theorem equalityCurve_apply (x : unitInterval) : equalityCurve x = (x : ℝ) :=
  rfl

theorem extendIcc_equalityCurve_of_mem {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    extendIcc equalityCurve x = x := by
  rw [extendIcc_of_mem _ hx, equalityCurve_apply]

theorem equalityCurve_mem_lorenzDomain : equalityCurve ∈ LorenzDomain := by
  refine ⟨rfl, rfl, fun _ _ hxy ↦ hxy, convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy : a • x + b • y ∈ Set.Icc (0 : ℝ) 1 := (convex_Icc 0 1) hx hy ha hb hab
  rw [extendIcc_equalityCurve_of_mem hxy, extendIcc_equalityCurve_of_mem hx,
    extendIcc_equalityCurve_of_mem hy]

theorem equalityCurve_mem_strictLorenzDomain : equalityCurve ∈ StrictLorenzDomain :=
  ⟨equalityCurve_mem_lorenzDomain, fun _ _ hxy ↦ hxy⟩

/-- The Lorenz area functional $A(f) := \int_0^1 f(x)\,dx$. -/
noncomputable def lorenzArea (f : C(unitInterval, ℝ)) : ℝ :=
  ∫ x in (0 : ℝ)..1, extendIcc f x

theorem lorenzArea_def (f : C(unitInterval, ℝ)) :
    lorenzArea f = ∫ x in (0 : ℝ)..1, extendIcc f x :=
  rfl

theorem intervalIntegrable_extendIcc (f : C(unitInterval, ℝ)) (a b : ℝ) :
    IntervalIntegrable (extendIcc f) MeasureTheory.volume a b :=
  (continuous_extendIcc f).intervalIntegrable a b

@[simp]
theorem lorenzArea_zero : lorenzArea 0 = 0 := by
  simp [lorenzArea]

theorem lorenzArea_add (f g : C(unitInterval, ℝ)) :
    lorenzArea (f + g) = lorenzArea f + lorenzArea g :=
  intervalIntegral.integral_add (intervalIntegrable_extendIcc f 0 1)
    (intervalIntegrable_extendIcc g 0 1)

theorem lorenzArea_sub (f g : C(unitInterval, ℝ)) :
    lorenzArea (f - g) = lorenzArea f - lorenzArea g :=
  intervalIntegral.integral_sub (intervalIntegrable_extendIcc f 0 1)
    (intervalIntegrable_extendIcc g 0 1)

theorem lorenzArea_neg (f : C(unitInterval, ℝ)) :
    lorenzArea (-f) = -lorenzArea f :=
  intervalIntegral.integral_neg

theorem lorenzArea_smul (c : ℝ) (f : C(unitInterval, ℝ)) :
    lorenzArea (c • f) = c * lorenzArea f :=
  intervalIntegral.integral_const_mul c (extendIcc f)

theorem lorenzArea_equalityCurve : lorenzArea equalityCurve = 1 / 2 := by
  rw [lorenzArea]
  have hcongr : Set.EqOn (extendIcc equalityCurve) (fun x ↦ x) (Set.uIcc (0 : ℝ) 1) := by
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    exact extendIcc_equalityCurve_of_mem hx
  rw [intervalIntegral.integral_congr hcongr, integral_id]
  norm_num

theorem abs_lorenzArea_le (f : C(unitInterval, ℝ)) : |lorenzArea f| ≤ ‖f‖ := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := ‖f‖) (f := extendIcc f) fun x _ ↦ by
      rw [Real.norm_eq_abs]
      exact abs_extendIcc_le_norm f x
  simpa [lorenzArea, Real.norm_eq_abs] using h

theorem abs_lorenzArea_sub_le (f g : C(unitInterval, ℝ)) :
    |lorenzArea f - lorenzArea g| ≤ ‖f - g‖ := by
  rw [← lorenzArea_sub]
  exact abs_lorenzArea_le (f - g)

@[continuity, fun_prop]
theorem continuous_lorenzArea : Continuous lorenzArea := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun f g ↦ ?_).continuous
  simpa [Real.dist_eq, dist_eq_norm] using abs_lorenzArea_sub_le f g

/-- The Gini index $J(f) := 1 - 2A(f)$. -/
noncomputable def giniIndex (f : C(unitInterval, ℝ)) : ℝ :=
  1 - 2 * lorenzArea f

theorem giniIndex_def (f : C(unitInterval, ℝ)) :
    giniIndex f = 1 - 2 * lorenzArea f :=
  rfl

@[simp]
theorem giniIndex_equalityCurve : giniIndex equalityCurve = 0 := by
  rw [giniIndex, lorenzArea_equalityCurve]
  norm_num

theorem giniIndex_le_giniIndex_iff (L₁ L₂ : C(unitInterval, ℝ)) :
    giniIndex L₁ ≤ giniIndex L₂ ↔ lorenzArea L₂ ≤ lorenzArea L₁ := by
  simp only [giniIndex]
  constructor <;> intro h <;> linarith

/-! ### 3. Inverse chart $Y$ and primal mixtures -/

/-- The inverse chart $Y \subset C([0, 1])$ consisting of continuous, strictly increasing,
concave functions $F$ on $[0, 1]$ satisfying $F(0) = 0$ and $F(1) = 1$. -/
def InverseLorenzDomain : Set C(unitInterval, ℝ) :=
  {F : C(unitInterval, ℝ) |
    F 0 = 0 ∧ F 1 = 1 ∧ StrictMono F ∧ ConcaveOn ℝ (Set.Icc 0 1) (extendIcc F)}

theorem inverseLorenzDomain_def :
    InverseLorenzDomain =
      {F : C(unitInterval, ℝ) |
        F 0 = 0 ∧ F 1 = 1 ∧ StrictMono F ∧ ConcaveOn ℝ (Set.Icc 0 1) (extendIcc F)} :=
  rfl

@[simp, grind =]
theorem mem_inverseLorenzDomain_iff (F : C(unitInterval, ℝ)) :
    F ∈ InverseLorenzDomain ↔
      F 0 = 0 ∧ F 1 = 1 ∧ StrictMono F ∧ ConcaveOn ℝ (Set.Icc 0 1) (extendIcc F) :=
  Iff.rfl

theorem equalityCurve_mem_inverseLorenzDomain : equalityCurve ∈ InverseLorenzDomain := by
  refine ⟨rfl, rfl, fun _ _ hxy ↦ hxy, convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy : a • x + b • y ∈ Set.Icc (0 : ℝ) 1 := (convex_Icc 0 1) hx hy ha hb hab
  rw [extendIcc_equalityCurve_of_mem hxy, extendIcc_equalityCurve_of_mem hx,
    extendIcc_equalityCurve_of_mem hy]

/-- The primal mixture $\lambda L + (1 - \lambda)M$ of two curves in $C([0, 1])$. -/
def primalMixture (l : ℝ) (L M : C(unitInterval, ℝ)) : C(unitInterval, ℝ) :=
  l • L + (1 - l) • M

theorem primalMixture_def (l : ℝ) (L M : C(unitInterval, ℝ)) :
    primalMixture l L M = l • L + (1 - l) • M :=
  rfl

@[simp, grind =]
theorem primalMixture_apply (l : ℝ) (L M : C(unitInterval, ℝ)) (x : unitInterval) :
    primalMixture l L M x = l * L x + (1 - l) * M x :=
  rfl

@[simp]
theorem extendIcc_primalMixture (l : ℝ) (L M : C(unitInterval, ℝ)) (x : ℝ) :
    extendIcc (primalMixture l L M) x = l * extendIcc L x + (1 - l) * extendIcc M x :=
  rfl

@[simp]
theorem primalMixture_zero (L M : C(unitInterval, ℝ)) : primalMixture 0 L M = M := by
  ext x
  simp [primalMixture]

@[simp]
theorem primalMixture_one (L M : C(unitInterval, ℝ)) : primalMixture 1 L M = L := by
  ext x
  simp [primalMixture]

@[simp]
theorem primalMixture_self (l : ℝ) (L : C(unitInterval, ℝ)) : primalMixture l L L = L := by
  ext x
  simp [primalMixture]

theorem lorenzArea_primalMixture (l : ℝ) (L M : C(unitInterval, ℝ)) :
    lorenzArea (primalMixture l L M) = l * lorenzArea L + (1 - l) * lorenzArea M := by
  rw [primalMixture_def, lorenzArea_add, lorenzArea_smul, lorenzArea_smul]

theorem primalMixture_mem_lorenzDomain {l : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1)
    {L M : C(unitInterval, ℝ)} (hL : L ∈ LorenzDomain) (hM : M ∈ LorenzDomain) :
    primalMixture l L M ∈ LorenzDomain := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [hL.1, hM.1]
  · simp [hL.2.1, hM.2.1]
  · intro x y hxy
    dsimp [primalMixture]
    exact add_le_add (mul_le_mul_of_nonneg_left (hL.2.2.1 hxy) hl.1)
      (mul_le_mul_of_nonneg_left (hM.2.2.1 hxy) (sub_nonneg.mpr hl.2))
  · exact (hL.2.2.2.smul hl.1).add (hM.2.2.2.smul (sub_nonneg.mpr hl.2))

theorem primalMixture_mem_strictLorenzDomain {l : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1)
    {L M : C(unitInterval, ℝ)} (hL : L ∈ StrictLorenzDomain) (hM : M ∈ StrictLorenzDomain) :
    primalMixture l L M ∈ StrictLorenzDomain := by
  refine ⟨primalMixture_mem_lorenzDomain hl hL.1 hM.1, fun x y hxy ↦ ?_⟩
  dsimp [primalMixture]
  rcases eq_or_lt_of_le hl.1 with rfl | hl_pos
  · simp [hM.2 hxy]
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hL.2 hxy) hl_pos)
      (mul_le_mul_of_nonneg_left (hM.2.monotone (le_of_lt hxy)) (sub_nonneg.mpr hl.2))

theorem primalMixture_mem_inverseLorenzDomain {l : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1)
    {F G : C(unitInterval, ℝ)} (hF : F ∈ InverseLorenzDomain) (hG : G ∈ InverseLorenzDomain) :
    primalMixture l F G ∈ InverseLorenzDomain := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [hF.1, hG.1]
  · simp [hF.2.1, hG.2.1]
  · intro x y hxy
    dsimp [primalMixture]
    rcases eq_or_lt_of_le hl.1 with rfl | hl_pos
    · simp [hG.2.2.1 hxy]
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hF.2.2.1 hxy) hl_pos)
        (mul_le_mul_of_nonneg_left (hG.2.2.1.monotone (le_of_lt hxy)) (sub_nonneg.mpr hl.2))
  · exact (hF.2.2.2.smul hl.1).add (hG.2.2.2.smul (sub_nonneg.mpr hl.2))

/-! ### 4. Smooth function space $C^\infty([0, 1])$, direction space $V$, and reference gaps -/

/-- The space $C^\infty([0, 1]) \subset C([0, 1])$ of smooth functions on $[0, 1]$ with one-sided
endpoint derivatives of all orders. -/
def SmoothIcc : Set C(unitInterval, ℝ) :=
  {f : C(unitInterval, ℝ) | ContDiffOn ℝ ∞ (extendIcc f) (Set.Icc 0 1)}

theorem smoothIcc_def :
    SmoothIcc = {f : C(unitInterval, ℝ) | ContDiffOn ℝ ∞ (extendIcc f) (Set.Icc 0 1)} :=
  rfl

@[simp, grind =]
theorem mem_smoothIcc_iff (f : C(unitInterval, ℝ)) :
    f ∈ SmoothIcc ↔ ContDiffOn ℝ ∞ (extendIcc f) (Set.Icc 0 1) :=
  Iff.rfl

theorem zero_mem_smoothIcc : (0 : C(unitInterval, ℝ)) ∈ SmoothIcc :=
  contDiffOn_const

theorem one_mem_smoothIcc : (1 : C(unitInterval, ℝ)) ∈ SmoothIcc :=
  contDiffOn_const

theorem add_mem_smoothIcc {f g : C(unitInterval, ℝ)} (hf : f ∈ SmoothIcc) (hg : g ∈ SmoothIcc) :
    f + g ∈ SmoothIcc :=
  hf.add hg

theorem sub_mem_smoothIcc {f g : C(unitInterval, ℝ)} (hf : f ∈ SmoothIcc) (hg : g ∈ SmoothIcc) :
    f - g ∈ SmoothIcc :=
  hf.sub hg

theorem neg_mem_smoothIcc {f : C(unitInterval, ℝ)} (hf : f ∈ SmoothIcc) :
    -f ∈ SmoothIcc :=
  hf.neg

theorem smul_mem_smoothIcc (c : ℝ) {f : C(unitInterval, ℝ)} (hf : f ∈ SmoothIcc) :
    c • f ∈ SmoothIcc :=
  hf.const_smul c

theorem mul_mem_smoothIcc {f g : C(unitInterval, ℝ)} (hf : f ∈ SmoothIcc) (hg : g ∈ SmoothIcc) :
    f * g ∈ SmoothIcc :=
  hf.mul hg

theorem equalityCurve_mem_smoothIcc : equalityCurve ∈ SmoothIcc :=
  contDiffOn_id.congr fun _ hx ↦ extendIcc_equalityCurve_of_mem hx

/-- The smooth direction submodule $V := \{h \in C^\infty([0, 1]) : h(0) = h(1) = 0\}$. -/
def SmoothDirection : Submodule ℝ C(unitInterval, ℝ) where
  carrier := {h : C(unitInterval, ℝ) | h ∈ SmoothIcc ∧ h 0 = 0 ∧ h 1 = 0}
  zero_mem' := ⟨zero_mem_smoothIcc, rfl, rfl⟩
  add_mem' {a b} ha hb :=
    ⟨add_mem_smoothIcc ha.1 hb.1, by simp [ha.2.1, hb.2.1], by simp [ha.2.2, hb.2.2]⟩
  smul_mem' c {a} ha :=
    ⟨smul_mem_smoothIcc c ha.1, by simp [ha.2.1], by simp [ha.2.2]⟩

@[simp, grind =]
theorem mem_smoothDirection_iff (h : C(unitInterval, ℝ)) :
    h ∈ SmoothDirection ↔ h ∈ SmoothIcc ∧ h 0 = 0 ∧ h 1 = 0 :=
  Iff.rfl

theorem sub_equalityCurve_mem_smoothDirection {L : C(unitInterval, ℝ)}
    (hL : L ∈ LorenzDomain) (hSmooth : L ∈ SmoothIcc) :
    L - equalityCurve ∈ SmoothDirection :=
  ⟨sub_mem_smoothIcc hSmooth equalityCurve_mem_smoothIcc,
    by simp [hL.1], by simp [hL.2.1]⟩

theorem equalityCurve_sub_mem_smoothDirection {L : C(unitInterval, ℝ)}
    (hL : L ∈ LorenzDomain) (hSmooth : L ∈ SmoothIcc) :
    equalityCurve - L ∈ SmoothDirection := by
  simpa using SmoothDirection.neg_mem (sub_equalityCurve_mem_smoothDirection hL hSmooth)

theorem inverse_sub_equalityCurve_mem_smoothDirection {F : C(unitInterval, ℝ)}
    (hF : F ∈ InverseLorenzDomain) (hSmooth : F ∈ SmoothIcc) :
    F - equalityCurve ∈ SmoothDirection :=
  ⟨sub_mem_smoothIcc hSmooth equalityCurve_mem_smoothIcc,
    by simp [hF.1], by simp [hF.2.1]⟩

theorem mul_mem_smoothDirection {h f : C(unitInterval, ℝ)}
    (hh : h ∈ SmoothDirection) (hf : f ∈ SmoothIcc) :
    h * f ∈ SmoothDirection :=
  ⟨mul_mem_smoothIcc hh.1 hf, by simp [hh.2.1], by simp [hh.2.2]⟩

theorem mul_mem_smoothDirection_left {f h : C(unitInterval, ℝ)}
    (hf : f ∈ SmoothIcc) (hh : h ∈ SmoothDirection) :
    f * h ∈ SmoothDirection :=
  ⟨mul_mem_smoothIcc hf hh.1, by simp [hh.2.1], by simp [hh.2.2]⟩

theorem uniqueDiffOn_Icc_zero_one : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) :=
  uniqueDiffOn_Icc zero_lt_one

/-- First derivative of $f \in C([0, 1])$ within $[0, 1]$ (giving one-sided derivatives at
$0, 1$). -/
noncomputable def derivIcc (f : C(unitInterval, ℝ)) (x : ℝ) : ℝ :=
  derivWithin (extendIcc f) (Set.Icc 0 1) x

theorem derivIcc_def (f : C(unitInterval, ℝ)) (x : ℝ) :
    derivIcc f x = derivWithin (extendIcc f) (Set.Icc 0 1) x :=
  rfl

/-- Iterated derivative of order $j$ of $f \in C([0, 1])$ within $[0, 1]$. -/
noncomputable def iteratedDerivIcc (j : ℕ) (f : C(unitInterval, ℝ)) (x : ℝ) : ℝ :=
  iteratedDerivWithin j (extendIcc f) (Set.Icc 0 1) x

theorem iteratedDerivIcc_def (j : ℕ) (f : C(unitInterval, ℝ)) (x : ℝ) :
    iteratedDerivIcc j f x = iteratedDerivWithin j (extendIcc f) (Set.Icc 0 1) x :=
  rfl

@[simp]
theorem iteratedDerivIcc_zero (f : C(unitInterval, ℝ)) (x : ℝ) :
    iteratedDerivIcc 0 f x = extendIcc f x :=
  congr_fun iteratedDerivWithin_zero x

@[simp]
theorem iteratedDerivIcc_one (f : C(unitInterval, ℝ)) (x : ℝ) :
    iteratedDerivIcc 1 f x = derivIcc f x :=
  congr_fun iteratedDerivWithin_one x

theorem contDiffOn_derivIcc {f : C(unitInterval, ℝ)} (hf : f ∈ SmoothIcc) :
    ContDiffOn ℝ ∞ (derivIcc f) (Set.Icc 0 1) :=
  hf.derivWithin uniqueDiffOn_Icc_zero_one (by simp)

theorem continuousOn_derivIcc {f : C(unitInterval, ℝ)} (hf : f ∈ SmoothIcc) :
    ContinuousOn (derivIcc f) (Set.Icc 0 1) :=
  (contDiffOn_derivIcc hf).continuousOn

theorem continuousOn_iteratedDerivIcc (j : ℕ) {f : C(unitInterval, ℝ)} (hf : f ∈ SmoothIcc) :
    ContinuousOn (iteratedDerivIcc j f) (Set.Icc 0 1) :=
  ContDiffOn.continuousOn_iteratedDerivWithin hf (by exact WithTop.coe_le_coe.mpr le_top)
    uniqueDiffOn_Icc_zero_one

/-- The derivative of a smooth function $f \in C^\infty([0, 1])$ as an element of $C([0, 1])$
(returning $0$ outside $C^\infty([0, 1])$). -/
noncomputable def smoothDeriv (f : C(unitInterval, ℝ)) : C(unitInterval, ℝ) :=
  @dite _ (f ∈ SmoothIcc) (Classical.propDecidable _)
    (fun hf ↦ ofContinuousOn (derivIcc f) (continuousOn_derivIcc hf))
    (fun _ ↦ 0)

theorem smoothDeriv_of_mem_smoothIcc {f : C(unitInterval, ℝ)} (hf : f ∈ SmoothIcc) :
    smoothDeriv f = ofContinuousOn (derivIcc f) (continuousOn_derivIcc hf) := by
  dsimp [smoothDeriv]
  split_ifs
  rfl

@[simp]
theorem smoothDeriv_apply_of_mem_smoothIcc {f : C(unitInterval, ℝ)} (hf : f ∈ SmoothIcc)
    (x : unitInterval) : smoothDeriv f x = derivIcc f x := by
  rw [smoothDeriv_of_mem_smoothIcc hf, ofContinuousOn_apply]

theorem extendIcc_smoothDeriv_of_mem_smoothIcc {f : C(unitInterval, ℝ)} (hf : f ∈ SmoothIcc)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    extendIcc (smoothDeriv f) x = derivIcc f x := by
  rw [smoothDeriv_of_mem_smoothIcc hf, extendIcc_ofContinuousOn_eq_on _ _ hx]

theorem smoothDeriv_mem_smoothIcc (f : C(unitInterval, ℝ)) :
    smoothDeriv f ∈ SmoothIcc := by
  dsimp [smoothDeriv]
  split_ifs with hf
  · rw [mem_smoothIcc_iff]
    exact (contDiffOn_derivIcc hf).congr fun x hx ↦
      extendIcc_ofContinuousOn_eq_on (derivIcc f) (continuousOn_derivIcc hf) hx
  · exact zero_mem_smoothIcc

/-- A reference gap function $q \in V$ satisfying $q''(x) < 0$ for all $x \in [0, 1]$ and
$\|q'\|_\infty = 1$ (Subsection 3.2). -/
structure IsReferenceGap (q : C(unitInterval, ℝ)) : Prop where
  mem_smoothDirection : q ∈ SmoothDirection
  second_deriv_neg : ∀ x ∈ Set.Icc (0 : ℝ) 1, iteratedDerivIcc 2 q x < 0
  norm_deriv_eq_one : ‖smoothDeriv q‖ = 1

/-- The canonical quadratic reference gap $q_0(x) = x(1 - x)$ on $[0, 1]$. -/
def defaultReferenceGap : C(unitInterval, ℝ) :=
  ofContinuousOn (fun x : ℝ ↦ x * (1 - x)) (by fun_prop)

@[simp, grind =]
theorem defaultReferenceGap_apply (x : unitInterval) :
    defaultReferenceGap x = (x : ℝ) * (1 - (x : ℝ)) :=
  rfl

theorem extendIcc_defaultReferenceGap_of_mem {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    extendIcc defaultReferenceGap x = x * (1 - x) :=
  extendIcc_ofContinuousOn_eq_on _ _ hx

theorem defaultReferenceGap_mem_smoothIcc : defaultReferenceGap ∈ SmoothIcc := by
  have hpoly : ContDiffOn ℝ ∞ (fun x : ℝ ↦ x * (1 - x)) (Set.Icc 0 1) :=
    contDiffOn_id.mul (contDiffOn_const.sub contDiffOn_id)
  exact hpoly.congr fun x hx ↦ extendIcc_defaultReferenceGap_of_mem hx

theorem defaultReferenceGap_mem_smoothDirection : defaultReferenceGap ∈ SmoothDirection :=
  ⟨defaultReferenceGap_mem_smoothIcc, by simp, by simp⟩

private theorem hasDerivAt_quadGap (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ y * (1 - y)) (1 - 2 * x) x := by
  have h := (hasDerivAt_id' x).fun_mul ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x))
  have heq : 1 * (1 - x) + x * (0 - 1) = 1 - 2 * x := by ring
  rwa [heq] at h

theorem derivIcc_defaultReferenceGap {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    derivIcc defaultReferenceGap x = 1 - 2 * x := by
  rw [derivIcc, derivWithin_congr
    (fun y hy ↦ extendIcc_defaultReferenceGap_of_mem hy)
    (extendIcc_defaultReferenceGap_of_mem hx)]
  exact (hasDerivAt_quadGap x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one x hx)

theorem iteratedDerivIcc_two_defaultReferenceGap {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    iteratedDerivIcc 2 defaultReferenceGap x = -2 := by
  rw [iteratedDerivIcc, iteratedDerivWithin_succ, iteratedDerivWithin_one]
  change derivWithin (derivIcc defaultReferenceGap) (Set.Icc 0 1) x = -2
  rw [derivWithin_congr (fun y hy ↦ derivIcc_defaultReferenceGap hy)
    (derivIcc_defaultReferenceGap hx)]
  have hderiv : HasDerivAt (fun y : ℝ ↦ 1 - 2 * y) (-2) x := by
    have h := (hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_id' x).const_mul 2)
    have heq : (0 : ℝ) - 2 * 1 = -2 := by ring
    rwa [heq] at h
  exact hderiv.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one x hx)

theorem isReferenceGap_defaultReferenceGap : IsReferenceGap defaultReferenceGap where
  mem_smoothDirection := defaultReferenceGap_mem_smoothDirection
  second_deriv_neg _ hx := by
    rw [iteratedDerivIcc_two_defaultReferenceGap hx]
    norm_num
  norm_deriv_eq_one := by
    apply le_antisymm
    · refine (ContinuousMap.norm_le _ zero_le_one).mpr fun x ↦ ?_
      rw [Real.norm_eq_abs,
        smoothDeriv_apply_of_mem_smoothIcc defaultReferenceGap_mem_smoothIcc,
        derivIcc_defaultReferenceGap x.2, abs_le]
      have hx0 : 0 ≤ (x : ℝ) := x.2.1
      have hx1 : (x : ℝ) ≤ 1 := x.2.2
      constructor <;> linarith
    · have h0 := ContinuousMap.norm_coe_le_norm (smoothDeriv defaultReferenceGap) 0
      rw [smoothDeriv_apply_of_mem_smoothIcc defaultReferenceGap_mem_smoothIcc,
        derivIcc_defaultReferenceGap (0 : unitInterval).2] at h0
      simpa using h0

/-- The minimum curvature constant $a_q := \inf_{x \in [0, 1]} (-q''(x))$ of a reference gap $q$. -/
noncomputable def refCurvMin (q : C(unitInterval, ℝ)) : ℝ :=
  sInf ((fun x ↦ -iteratedDerivIcc 2 q x) '' Set.Icc 0 1)

theorem refCurvMin_def (q : C(unitInterval, ℝ)) :
    refCurvMin q = sInf ((fun x ↦ -iteratedDerivIcc 2 q x) '' Set.Icc 0 1) :=
  rfl

/-- The maximum curvature constant $b_q := \sup_{x \in [0, 1]} (-q''(x))$ of a reference gap $q$. -/
noncomputable def refCurvMax (q : C(unitInterval, ℝ)) : ℝ :=
  sSup ((fun x ↦ -iteratedDerivIcc 2 q x) '' Set.Icc 0 1)

theorem refCurvMax_def (q : C(unitInterval, ℝ)) :
    refCurvMax q = sSup ((fun x ↦ -iteratedDerivIcc 2 q x) '' Set.Icc 0 1) :=
  rfl

/-- The midpoint scale constant $C_q := \frac{1}{2q(1/2)}$ of a reference gap $q$. -/
noncomputable def refScaleConst (q : C(unitInterval, ℝ)) : ℝ :=
  1 / (2 * q ⟨1 / 2, by norm_num⟩)

theorem refScaleConst_def (q : C(unitInterval, ℝ)) :
    refScaleConst q = 1 / (2 * q ⟨1 / 2, by norm_num⟩) :=
  rfl

/-! ### 5. Preference relation basics and primal axioms (Axioms 1–5) -/

/-- The indifference relation $L \sim M$ induced by a preference relation $\succsim$. -/
def IndiffRel (r : C(unitInterval, ℝ) → C(unitInterval, ℝ) → Prop)
    (L M : C(unitInterval, ℝ)) : Prop :=
  r L M ∧ r M L

@[simp, grind =]
theorem indiffRel_iff (r : C(unitInterval, ℝ) → C(unitInterval, ℝ) → Prop)
    (L M : C(unitInterval, ℝ)) :
    IndiffRel r L M ↔ r L M ∧ r M L :=
  Iff.rfl

/-- The strict preference relation $L \succ M$ induced by a preference relation $\succsim$. -/
def StrictRel (r : C(unitInterval, ℝ) → C(unitInterval, ℝ) → Prop)
    (L M : C(unitInterval, ℝ)) : Prop :=
  r L M ∧ ¬r M L

@[simp, grind =]
theorem strictRel_iff (r : C(unitInterval, ℝ) → C(unitInterval, ℝ) → Prop)
    (L M : C(unitInterval, ℝ)) :
    StrictRel r L M ↔ r L M ∧ ¬r M L :=
  Iff.rfl

/-- A real-valued function $V$ represents $\succsim$ on a domain $S \subset C([0, 1])$ when
$L \succsim M \iff V(L) \ge V(M)$ for all $L, M \in S$. -/
def RepresentsOn (S : Set C(unitInterval, ℝ))
    (r : C(unitInterval, ℝ) → C(unitInterval, ℝ) → Prop)
    (V : C(unitInterval, ℝ) → ℝ) : Prop :=
  ∀ ⦃L M : C(unitInterval, ℝ)⦄, L ∈ S → M ∈ S → (r L M ↔ V M ≤ V L)

theorem representsOn_def (S : Set C(unitInterval, ℝ))
    (r : C(unitInterval, ℝ) → C(unitInterval, ℝ) → Prop)
    (V : C(unitInterval, ℝ) → ℝ) :
    RepresentsOn S r V ↔
      ∀ ⦃L M : C(unitInterval, ℝ)⦄, L ∈ S → M ∈ S → (r L M ↔ V M ≤ V L) :=
  Iff.rfl

/-- A function $V : C([0, 1]) \to \mathbb{R}$ is affine on a convex domain $X \subset C([0, 1])$ if
$V(\lambda x + (1 - \lambda)y) = \lambda V(x) + (1 - \lambda)V(y)$ for all $x, y \in X$ and
$\lambda \in [0, 1]$. -/
def IsAffineOn (X : Set C(unitInterval, ℝ)) (V : C(unitInterval, ℝ) → ℝ) : Prop :=
  ∀ ⦃x y : C(unitInterval, ℝ)⦄, x ∈ X → y ∈ X →
    ∀ ⦃l : ℝ⦄, l ∈ Set.Icc (0 : ℝ) 1 →
      V (primalMixture l x y) = l * V x + (1 - l) * V y

theorem isAffineOn_def (X : Set C(unitInterval, ℝ)) (V : C(unitInterval, ℝ) → ℝ) :
    IsAffineOn X V ↔
      ∀ ⦃x y : C(unitInterval, ℝ)⦄, x ∈ X → y ∈ X →
        ∀ ⦃l : ℝ⦄, l ∈ Set.Icc (0 : ℝ) 1 →
          V (primalMixture l x y) = l * V x + (1 - l) * V y :=
  Iff.rfl

theorem isAffineOn_lorenzArea (X : Set C(unitInterval, ℝ)) : IsAffineOn X lorenzArea :=
  fun _ _ _ _ _ _ ↦ lorenzArea_primalMixture _ _ _

/-- Complete preorder axiom on $\mathcal{L}$: completeness and transitivity on `LorenzDomain`. -/
def IsCompletePreorderOnLorenz (r : C(unitInterval, ℝ) → C(unitInterval, ℝ) → Prop) : Prop :=
  (∀ ⦃L M : C(unitInterval, ℝ)⦄, L ∈ LorenzDomain → M ∈ LorenzDomain → r L M ∨ r M L) ∧
    (∀ ⦃L M N : C(unitInterval, ℝ)⦄,
      L ∈ LorenzDomain → M ∈ LorenzDomain → N ∈ LorenzDomain → r L M → r M N → r L N)

/-- Primal mixture independence on $\mathcal{L}$: for all $L, M, N \in \mathcal{L}$ and
$\lambda \in (0, 1)$, $L \succsim M \iff \lambda L + (1 - \lambda)N \succsim
\lambda M + (1 - \lambda)N$. -/
def SatisfiesPrimalIndependence (r : C(unitInterval, ℝ) → C(unitInterval, ℝ) → Prop) : Prop :=
  ∀ ⦃L M N : C(unitInterval, ℝ)⦄,
    L ∈ LorenzDomain → M ∈ LorenzDomain → N ∈ LorenzDomain →
      ∀ ⦃l : ℝ⦄, l ∈ Set.Ioo (0 : ℝ) 1 →
        (r L M ↔ r (primalMixture l L N) (primalMixture l M N))

/-- Continuity in the uniform topology on $\mathcal{L}$: the graph of $\succsim$ is closed in
$\mathcal{L} \times \mathcal{L}$ equipped with the relative uniform topology. -/
def SatisfiesUniformContinuity (r : C(unitInterval, ℝ) → C(unitInterval, ℝ) → Prop) : Prop :=
  IsClosed {p : LorenzDomain × LorenzDomain | r p.1.1 p.2.1}

/-- Weak Lorenz dominance on $\mathcal{L}$: if $L(x) \ge M(x)$ for all $x \in [0, 1]$, then
$L \succsim M$. -/
def SatisfiesWeakLorenzDominance (r : C(unitInterval, ℝ) → C(unitInterval, ℝ) → Prop) : Prop :=
  ∀ ⦃L M : C(unitInterval, ℝ)⦄,
    L ∈ LorenzDomain → M ∈ LorenzDomain → (∀ x : unitInterval, M x ≤ L x) → r L M

/-- Nontriviality on $\mathcal{L}$ and $\mathcal{L}^\uparrow$: there exist strictly ranked pairs
in both $\mathcal{L}$ and $\mathcal{L}^\uparrow$. -/
def SatisfiesNontriviality (r : C(unitInterval, ℝ) → C(unitInterval, ℝ) → Prop) : Prop :=
  (∃ L ∈ LorenzDomain, ∃ M ∈ LorenzDomain, StrictRel r L M) ∧
    (∃ L ∈ StrictLorenzDomain, ∃ M ∈ StrictLorenzDomain, StrictRel r L M)

end Papers.arxiv_2610_40312
