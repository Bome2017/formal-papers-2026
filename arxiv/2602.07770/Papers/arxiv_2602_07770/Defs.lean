module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Kunisch, Donato Vásquez-Varas,
   "Structure Preserving Approximation of Semiconcave Functions", arXiv:2602.07770 (v2),
   https://arxiv.org/abs/2602.07770. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.SemiConcave
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Core Definitions for Structure-Preserving Approximation of Semiconcave Functions

Foundational definitions and basic API for the formalization of
*Structure Preserving Approximation of Semiconcave Functions* (`arXiv:2602.07770v2`) in Lean with
standard Lean axioms:

1. **Domains and semiconcavity conventions**: `IsPaperDomain` (nonempty bounded open convex
   domains in Euclidean space, with compact closure, unique differentiability on the closure, and
   finite Lebesgue measure) and `IsSemiConcaveUnitOn` (unit-quadratic concavity convention
   `v x - C * ‖x‖ ^ 2`, bridged to `TauCeti.IsSemiConcaveOn (2 * C)` with explicit separation
   witnesses at `d = 1`).
2. **Positive-part regularizations**: `IsPositivePartReg`, `IsPositivePartApprox`,
   `IsPositivePartUpperBound`, `HasLeftZeroGradLimit`, and the essential second-derivative bound
   `hessianBound`, together with monotonicity of the first derivative, global convexity, and the
   exact `hessianBound`-Lipschitz derivative estimate.
3. **Exact and regularized finite minima and parameterized settings**: recursive minimum operators
   `exactMinSeq`/`exactMin`, regularized minimum operators `smoothMinSeq`/`smoothMin`, function
   envelopes `minEnvelope`/`smoothMinEnvelope`, parameterized `C²` settings `ParamSetting` with
   `paramMin`/`paramApprox`, and an explicit nontrivial instantiation `affineSetting` on affine
   functions.
4. **Active sets, probabilistic gradient weights, Log-Sum-Exp, and nonsmooth differentials**:
   `activeIndices`, `maxActiveIndex`, `probWeight`, `limitProbWeight`, `gradientActiveSet`,
   `limitGradientActiveSet`, `marginActiveSet`, `logSumExpMin`, `upperDiff`, and
   `reachableGradient`.

## Main declarations

* `Papers.«arxiv-2602.07770».IsPaperDomain`
* `Papers.«arxiv-2602.07770».IsSemiConcaveUnitOn`,
  `Papers.«arxiv-2602.07770».isSemiConcaveUnitOn_iff_isSemiConcaveOn`,
  `Papers.«arxiv-2602.07770».isSemiConcaveOn_two_norm_sq`,
  `Papers.«arxiv-2602.07770».not_isSemiConcaveUnitOn_one_sub_half_sq`
* `Papers.«arxiv-2602.07770».IsPositivePartReg`, `Papers.«arxiv-2602.07770».IsPositivePartApprox`,
  `Papers.«arxiv-2602.07770».IsPositivePartUpperBound`,
  `Papers.«arxiv-2602.07770».HasLeftZeroGradLimit`, `Papers.«arxiv-2602.07770».hessianBound`
* `Papers.«arxiv-2602.07770».exactMinSeq`, `Papers.«arxiv-2602.07770».smoothMinSeq`,
  `Papers.«arxiv-2602.07770».extendFin`, `Papers.«arxiv-2602.07770».exactMin`,
  `Papers.«arxiv-2602.07770».smoothMin`, `Papers.«arxiv-2602.07770».minEnvelope`,
  `Papers.«arxiv-2602.07770».smoothMinEnvelope`
* `Papers.«arxiv-2602.07770».ParamSetting`, `Papers.«arxiv-2602.07770».paramMin`,
  `Papers.«arxiv-2602.07770».paramApprox`, `Papers.«arxiv-2602.07770».affineSetting`
* `Papers.«arxiv-2602.07770».activeIndices`, `Papers.«arxiv-2602.07770».maxActiveIndex`,
  `Papers.«arxiv-2602.07770».probWeight`, `Papers.«arxiv-2602.07770».limitProbWeight`,
  `Papers.«arxiv-2602.07770».gradientActiveSet`, `Papers.«arxiv-2602.07770».limitGradientActiveSet`,
  `Papers.«arxiv-2602.07770».marginActiveSet`, `Papers.«arxiv-2602.07770».logSumExpMin`,
  `Papers.«arxiv-2602.07770».upperDiff`, `Papers.«arxiv-2602.07770».reachableGradient`

## Source correspondence

Corresponds to the standing hypotheses and foundational definitions in Sections 2, 3, and 4 of
`main.tex` (`arXiv:2602.07770v2`):

* Section 2 (`sec:parametrization`): standing bounded open convex domain `Ω` (`278–285`,
  `IsPaperDomain`), Definition 2.1 (`281–283`, `IsSemiConcaveUnitOn` vs. half-quadratic
  semiconcavity at `240, 303`), upper differential `D^+ v` (`302–306`, `upperDiff`), exact minimum
  `ψ_n` and `1`-Lipschitz bound (`378–391`, `exactMinSeq`, `exactMin`), positive-part
  regularization hypotheses `(2.12a)`–`(2.12f)` (`397–405`, `IsPositivePartReg`,
  `IsPositivePartApprox`, `hessianBound`), regularized minimum `ψ_{n,ε}` (`431–433`, label `432`,
  `smoothMinSeq`, `smoothMin`), envelopes `v_n, v_{n,ε}` (`524–527`, `minEnvelope`,
  `smoothMinEnvelope`), and parameterized setting `(Θ, ξ)` with `(2.26)` (`577–583`, label `581`,
  `ParamSetting`, `paramMin`, `paramApprox`, `affineSetting`).
* Section 3 (`sec:ProbInt`): probability weights `(3.1)` and `(3.7)`–`(3.8)` (`606–645`,
  `probWeight` at `608–611`, `IsPositivePartUpperBound` at `643`, `HasLeftZeroGradLimit` at `645`),
  active sets `I_n(a)` and `\hat{i}_n(a)` (`662–665`, `activeIndices`, `maxActiveIndex`), Remark 3.1
  reachable gradients `D^* v_n` (`734–759`, `reachableGradient` at `738–742`), limit weights
  (`810`, `limitProbWeight`), gradient active sets `Ω^i, Ω^{i,ε}` (`812–818`,
  `limitGradientActiveSet`, `gradientActiveSet`), and Log-Sum-Exp `logSumExpMin` (`868–870`).
* Section 4 (`sec:approximation`): active indices `I_n(x)` (`1181`) and margin-separated active set
  `Ω_δ` (`1182–1183`, `1219`, and `1341–1377`, `marginActiveSet`, `isClosed_marginActiveSet`,
  `measurableSet_marginActiveSet`).

## Formalization notes

* Semiconcavity convention (`main.tex:240, 281–283, 303` of `arXiv:2602.07770v2`): Definition 2.1
  (`281–283`) defines `C`-semiconcavity via concavity of `x ↦ v x - C * ‖x‖ ^ 2`
  (`IsSemiConcaveUnitOn`), whereas Section 1 (`240`) and `(2.2)` (`303`) use
  `v x - (C / 2) * ‖x‖ ^ 2` (`TauCeti.IsSemiConcaveOn`); `isSemiConcaveUnitOn_iff_isSemiConcaveOn`
  and the `d = 1` separation witness `not_isSemiConcaveUnitOn_one_sub_half_sq` record the
  factor-of-2 correspondence.
* `IsPaperDomain` makes `Ω.Nonempty` explicit (tacitly assumed in `main.tex:278–285`), and
  `main.tex:609` (`(3.1)`) prints `\partial_{a_i} ψ_{n,ε}(a)` where `\partial_{a_j} ψ_{n,ε}(a)`
  is intended (`probWeight`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_07770

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

/-! ### Domains -/

section Domains

/-- A domain in `ℝ^d` is admissible for the approximation theory when it is open, bounded,
convex, and nonempty. -/
def IsPaperDomain {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Convex ℝ Ω ∧ Ω.Nonempty

/-- Definitional unfolding of `IsPaperDomain`. -/
theorem isPaperDomain_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    IsPaperDomain Ω ↔ IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Convex ℝ Ω ∧ Ω.Nonempty := Iff.rfl

@[simp, grind =]
theorem isPaperDomain_iff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} :
    IsPaperDomain Ω ↔ IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Convex ℝ Ω ∧ Ω.Nonempty := Iff.rfl

theorem IsPaperDomain.isOpen {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsPaperDomain Ω) : IsOpen Ω := hΩ.1

theorem IsPaperDomain.isBounded {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsPaperDomain Ω) : Bornology.IsBounded Ω := hΩ.2.1

theorem IsPaperDomain.convex {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsPaperDomain Ω) : Convex ℝ Ω := hΩ.2.2.1

theorem IsPaperDomain.nonempty {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsPaperDomain Ω) : Ω.Nonempty := hΩ.2.2.2

theorem IsPaperDomain.uniqueDiffOn {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsPaperDomain Ω) : UniqueDiffOn ℝ Ω := hΩ.isOpen.uniqueDiffOn

theorem IsPaperDomain.convex_closure {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsPaperDomain Ω) : Convex ℝ (closure Ω) := hΩ.convex.closure

theorem IsPaperDomain.closure_nonempty {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsPaperDomain Ω) : (closure Ω).Nonempty := hΩ.nonempty.closure

/-- The closure of an admissible domain is compact. -/
theorem IsPaperDomain.isCompact_closure {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsPaperDomain Ω) : IsCompact (closure Ω) :=
  hΩ.isBounded.isCompact_closure

/-- The closure of an admissible domain is a set of unique differentiability. -/
theorem IsPaperDomain.uniqueDiffOn_closure {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsPaperDomain Ω) : UniqueDiffOn ℝ (closure Ω) := fun _ hx ↦
  uniqueDiffWithinAt_convex hΩ.convex_closure
    (hΩ.nonempty.mono (interior_maximal subset_closure hΩ.isOpen))
    (by rwa [closure_closure])

/-- The closure of an admissible domain has finite Lebesgue measure. -/
theorem IsPaperDomain.measure_closure_lt_top {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsPaperDomain Ω) : volume (closure Ω) < ⊤ :=
  hΩ.isCompact_closure.measure_lt_top

/-- An admissible domain has finite Lebesgue measure. -/
theorem IsPaperDomain.measure_lt_top {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsPaperDomain Ω) : volume Ω < ⊤ :=
  (measure_mono subset_closure).trans_lt hΩ.measure_closure_lt_top

theorem IsPaperDomain.isFiniteMeasure_closure {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsPaperDomain Ω) : IsFiniteMeasure (volume.restrict (closure Ω)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.measure_closure_lt_top⟩

theorem IsPaperDomain.isFiniteMeasure {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsPaperDomain Ω) : IsFiniteMeasure (volume.restrict Ω) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.measure_lt_top⟩

/-- The open unit ball in `ℝ^d` is an admissible domain. -/
theorem isPaperDomain_ball (d : ℕ) :
    IsPaperDomain (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  ⟨Metric.isOpen_ball, Metric.isBounded_ball, convex_ball 0 1,
    ⟨0, Metric.mem_ball_self zero_lt_one⟩⟩

end Domains

/-! ### Semiconcavity conventions -/

section SemiConcaveUnit

/-- Unit-quadratic semiconcavity: `v` is `C`-semiconcave on `Ω` if `x ↦ v x - C * ‖x‖ ^ 2`
is concave on `Ω`. On open convex sets this agrees with `TauCeti.IsSemiConcaveOn (2 * C)`. -/
def IsSemiConcaveUnitOn {d : ℕ} (C : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ConcaveOn ℝ Ω (fun x ↦ v x - C * ‖x‖ ^ 2)

/-- Definitional unfolding of `IsSemiConcaveUnitOn`. -/
theorem isSemiConcaveUnitOn_def {d : ℕ} (C : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsSemiConcaveUnitOn C Ω v ↔ ConcaveOn ℝ Ω (fun x ↦ v x - C * ‖x‖ ^ 2) := Iff.rfl

@[simp, grind =]
theorem isSemiConcaveUnitOn_iff {d : ℕ} {C : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {v : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsSemiConcaveUnitOn C Ω v ↔ ConcaveOn ℝ Ω (fun x ↦ v x - C * ‖x‖ ^ 2) := Iff.rfl

/-- Equivalent convexity formulation for `IsSemiConcaveUnitOn`. -/
theorem isSemiConcaveUnitOn_iff_convexOn {d : ℕ} {C : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {v : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsSemiConcaveUnitOn C Ω v ↔ ConvexOn ℝ Ω (fun x ↦ C * ‖x‖ ^ 2 - v x) := by
  rw [isSemiConcaveUnitOn_iff, ← neg_convexOn_iff]
  refine iff_of_eq (congrArg (ConvexOn ℝ Ω) (funext fun x ↦ ?_))
  simp only [Pi.neg_apply]; ring

/-- On an open convex set `Ω`, unit-quadratic `C`-semiconcavity is equivalent to
`TauCeti.IsSemiConcaveOn (2 * C) Ω v`. -/
theorem isSemiConcaveUnitOn_iff_isSemiConcaveOn {d : ℕ} {C : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) :
    IsSemiConcaveUnitOn C Ω v ↔ TauCeti.IsSemiConcaveOn (2 * C) Ω v := by
  rw [isSemiConcaveUnitOn_iff_convexOn, TauCeti.isSemiConcaveOn_iff_convexOn hΩo hΩc]
  refine iff_of_eq (congrArg (ConvexOn ℝ Ω) (funext fun x ↦ ?_))
  ring

/-- Unit-quadratic semiconcavity implies `TauCeti.IsSemiConcaveOn (2 * C)` on open convex sets,
and is monotone in the semiconcavity constant when `‖·‖^2` convexity applies. -/
theorem IsSemiConcaveUnitOn.mono {d : ℕ} {C C' : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hv : IsSemiConcaveUnitOn C Ω v) (hC : C ≤ C') :
    IsSemiConcaveUnitOn C' Ω v := by
  rw [isSemiConcaveUnitOn_iff_isSemiConcaveOn hΩo hΩc] at hv ⊢
  exact hv.mono (by linarith)

theorem IsSemiConcaveUnitOn.subset {d : ℕ} {C : ℝ}
    {Ω Ω' : Set (EuclideanSpace ℝ (Fin d))} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : IsSemiConcaveUnitOn C Ω v) (hΩ' : Convex ℝ Ω') (hsub : Ω' ⊆ Ω) :
    IsSemiConcaveUnitOn C Ω' v :=
  ConcaveOn.subset hv hsub hΩ'

/-- Positive `d = 1` witness: `x ↦ ‖x‖ ^ 2 / 2` is `1`-semiconcave in the half-quadratic
convention. -/
theorem isSemiConcaveOn_one_half_norm_sq :
    TauCeti.IsSemiConcaveOn 1 (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))
      (fun x ↦ ‖x‖ ^ 2 / 2) := by
  have h := (TauCeti.isSemiConcaveOn_norm_sq (Set.univ :
    Set (EuclideanSpace ℝ (Fin 1)))).smul (c := (1 / 2 : ℝ)) (by norm_num)
  simpa [div_eq_mul_inv, mul_comm] using h

/-- Positive `d = 1` witness: `x ↦ ‖x‖ ^ 2 / 2` is `(1 / 2)`-semiconcave in the unit-quadratic
convention. -/
theorem isSemiConcaveUnitOn_half_half_norm_sq :
    IsSemiConcaveUnitOn (1 / 2) (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))
      (fun x ↦ ‖x‖ ^ 2 / 2) := by
  rw [isSemiConcaveUnitOn_iff_isSemiConcaveOn isOpen_univ convex_univ,
    show 2 * (1 / 2 : ℝ) = 1 by norm_num]
  exact isSemiConcaveOn_one_half_norm_sq

/-- Positive `d = 1` witness: `x ↦ ‖x‖ ^ 2` is `2`-semiconcave in the half-quadratic
convention. -/
theorem isSemiConcaveOn_two_norm_sq :
    TauCeti.IsSemiConcaveOn 2 (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) (fun x ↦ ‖x‖ ^ 2) :=
  TauCeti.isSemiConcaveOn_norm_sq Set.univ

/-- Positive `d = 1` witness: `x ↦ ‖x‖ ^ 2` is `1`-semiconcave in the unit-quadratic
convention. -/
theorem isSemiConcaveUnitOn_one_norm_sq :
    IsSemiConcaveUnitOn 1 (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) (fun x ↦ ‖x‖ ^ 2) := by
  rw [isSemiConcaveUnitOn_iff_isSemiConcaveOn isOpen_univ convex_univ,
    show (2 * 1 : ℝ) = 2 by norm_num]
  exact isSemiConcaveOn_two_norm_sq

/-- Separation witness at `d = 1`: `x ↦ ‖x‖ ^ 2` is not `1`-semiconcave in the half-quadratic
convention. -/
theorem not_isSemiConcaveOn_one_norm_sq :
    ¬ TauCeti.IsSemiConcaveOn 1 (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) (fun x ↦ ‖x‖ ^ 2) := by
  intro h
  rw [TauCeti.isSemiConcaveOn_iff_convexOn isOpen_univ convex_univ] at h
  set e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  have hmid := h.2 (Set.mem_univ e) (Set.mem_univ (-e))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hzero : (1 / 2 : ℝ) • e + (1 / 2 : ℝ) • (-e) = 0 := by module
  rw [hzero] at hmid
  simp only [norm_zero, norm_neg, he, one_pow, mul_one, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, sub_zero, smul_eq_mul] at hmid
  linarith

/-- Separation witness at `d = 1`: `x ↦ ‖x‖ ^ 2` is not `(1 / 2)`-semiconcave in the
unit-quadratic convention. -/
theorem not_isSemiConcaveUnitOn_one_sub_half_sq :
    ¬ IsSemiConcaveUnitOn (1 / 2) (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))
      (fun x ↦ ‖x‖ ^ 2) := by
  rw [isSemiConcaveUnitOn_iff_isSemiConcaveOn isOpen_univ convex_univ,
    show 2 * (1 / 2 : ℝ) = 1 by norm_num]
  exact not_isSemiConcaveOn_one_norm_sq

end SemiConcaveUnit

/-! ### Positive-part regularizations -/

section PositivePart

/-- Admissible single-parameter `C^{1,1}(ℝ)` regularization of the positive-part function
`x ↦ max x 0` at accuracy `ε`. -/
def IsPositivePartReg (ε : ℝ) (g : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 g ∧
  (∃ M : ℝ≥0, LipschitzWith M (deriv g)) ∧
  (∀ x : ℝ, 0 ≤ g x) ∧
  (∀ x : ℝ, deriv g x ∈ Set.Icc 0 1) ∧
  (∀ᵐ x ∂volume, 0 ≤ deriv (deriv g) x) ∧
  (∀ x : ℝ, |max x 0 - g x| ≤ ε)

/-- Definitional unfolding of `IsPositivePartReg`. -/
theorem isPositivePartReg_def (ε : ℝ) (g : ℝ → ℝ) :
    IsPositivePartReg ε g ↔
      ContDiff ℝ 1 g ∧
      (∃ M : ℝ≥0, LipschitzWith M (deriv g)) ∧
      (∀ x : ℝ, 0 ≤ g x) ∧
      (∀ x : ℝ, deriv g x ∈ Set.Icc 0 1) ∧
      (∀ᵐ x ∂volume, 0 ≤ deriv (deriv g) x) ∧
      (∀ x : ℝ, |max x 0 - g x| ≤ ε) := Iff.rfl

@[simp, grind =]
theorem isPositivePartReg_iff {ε : ℝ} {g : ℝ → ℝ} :
    IsPositivePartReg ε g ↔
      ContDiff ℝ 1 g ∧
      (∃ M : ℝ≥0, LipschitzWith M (deriv g)) ∧
      (∀ x : ℝ, 0 ≤ g x) ∧
      (∀ x : ℝ, deriv g x ∈ Set.Icc 0 1) ∧
      (∀ᵐ x ∂volume, 0 ≤ deriv (deriv g) x) ∧
      (∀ x : ℝ, |max x 0 - g x| ≤ ε) := Iff.rfl

theorem IsPositivePartReg.contDiff {ε : ℝ} {g : ℝ → ℝ} (h : IsPositivePartReg ε g) :
    ContDiff ℝ 1 g := h.1

theorem IsPositivePartReg.differentiable {ε : ℝ} {g : ℝ → ℝ} (h : IsPositivePartReg ε g) :
    Differentiable ℝ g := h.1.differentiable (by simp)

theorem IsPositivePartReg.exists_lipschitzWith_deriv {ε : ℝ} {g : ℝ → ℝ}
    (h : IsPositivePartReg ε g) : ∃ M : ℝ≥0, LipschitzWith M (deriv g) := h.2.1

theorem IsPositivePartReg.nonneg {ε : ℝ} {g : ℝ → ℝ} (h : IsPositivePartReg ε g) (x : ℝ) :
    0 ≤ g x := h.2.2.1 x

theorem IsPositivePartReg.deriv_mem_Icc {ε : ℝ} {g : ℝ → ℝ} (h : IsPositivePartReg ε g)
    (x : ℝ) : deriv g x ∈ Set.Icc 0 1 := h.2.2.2.1 x

theorem IsPositivePartReg.deriv_nonneg {ε : ℝ} {g : ℝ → ℝ} (h : IsPositivePartReg ε g)
    (x : ℝ) : 0 ≤ deriv g x := (h.deriv_mem_Icc x).1

theorem IsPositivePartReg.deriv_le_one {ε : ℝ} {g : ℝ → ℝ} (h : IsPositivePartReg ε g)
    (x : ℝ) : deriv g x ≤ 1 := (h.deriv_mem_Icc x).2

theorem IsPositivePartReg.ae_deriv_deriv_nonneg {ε : ℝ} {g : ℝ → ℝ}
    (h : IsPositivePartReg ε g) : ∀ᵐ x ∂volume, 0 ≤ deriv (deriv g) x := h.2.2.2.2.1

theorem IsPositivePartReg.abs_posPart_sub_le {ε : ℝ} {g : ℝ → ℝ}
    (h : IsPositivePartReg ε g) (x : ℝ) : |max x 0 - g x| ≤ ε := h.2.2.2.2.2 x

/-- Family of regularizations of the positive-part function satisfying the per-`ε` hypotheses
together with locally uniform convergence of derivatives on `ℝ \ {0}` as `ε → 0⁺`. -/
def IsPositivePartApprox (g : ℝ → ℝ → ℝ) : Prop :=
  (∀ ε > 0, IsPositivePartReg ε (g ε)) ∧
  ∀ K : Set ℝ, IsCompact K → K ⊆ ({0} : Set ℝ)ᶜ →
    TendstoUniformlyOn (fun ε ↦ deriv (g ε)) (Set.indicator (Set.Ici 0) 1) (𝓝[>] 0) K

/-- Definitional unfolding of `IsPositivePartApprox`. -/
theorem isPositivePartApprox_def (g : ℝ → ℝ → ℝ) :
    IsPositivePartApprox g ↔
      (∀ ε > 0, IsPositivePartReg ε (g ε)) ∧
      ∀ K : Set ℝ, IsCompact K → K ⊆ ({0} : Set ℝ)ᶜ →
        TendstoUniformlyOn (fun ε ↦ deriv (g ε)) (Set.indicator (Set.Ici 0) 1) (𝓝[>] 0) K :=
  Iff.rfl

@[simp, grind =]
theorem isPositivePartApprox_iff {g : ℝ → ℝ → ℝ} :
    IsPositivePartApprox g ↔
      (∀ ε > 0, IsPositivePartReg ε (g ε)) ∧
      ∀ K : Set ℝ, IsCompact K → K ⊆ ({0} : Set ℝ)ᶜ →
        TendstoUniformlyOn (fun ε ↦ deriv (g ε)) (Set.indicator (Set.Ici 0) 1) (𝓝[>] 0) K :=
  Iff.rfl

theorem IsPositivePartApprox.reg {g : ℝ → ℝ → ℝ} (hg : IsPositivePartApprox g)
    {ε : ℝ} (hε : 0 < ε) : IsPositivePartReg ε (g ε) := hg.1 ε hε

theorem IsPositivePartApprox.tendstoUniformlyOn_deriv {g : ℝ → ℝ → ℝ}
    (hg : IsPositivePartApprox g) {K : Set ℝ} (hK : IsCompact K) (hK0 : K ⊆ ({0} : Set ℝ)ᶜ) :
    TendstoUniformlyOn (fun ε ↦ deriv (g ε)) (Set.indicator (Set.Ici 0) 1) (𝓝[>] 0) K :=
  hg.2 K hK hK0

/-- Upper-bound assumption `g(r) ≤ r_+` ensuring one-sided control of the regularized minimum. -/
def IsPositivePartUpperBound (g : ℝ → ℝ) : Prop :=
  ∀ r : ℝ, g r ≤ max r 0

/-- Definitional unfolding of `IsPositivePartUpperBound`. -/
theorem isPositivePartUpperBound_def (g : ℝ → ℝ) :
    IsPositivePartUpperBound g ↔ ∀ r : ℝ, g r ≤ max r 0 := Iff.rfl

@[simp, grind =]
theorem isPositivePartUpperBound_iff {g : ℝ → ℝ} :
    IsPositivePartUpperBound g ↔ ∀ r : ℝ, g r ≤ max r 0 := Iff.rfl

/-- Uniform left-sided zero limit of derivatives on `[-s₀, 0]` for some `s₀ > 0`. -/
def HasLeftZeroGradLimit (g : ℝ → ℝ → ℝ) : Prop :=
  ∃ s₀ > 0, TendstoUniformlyOn (fun ε ↦ deriv (g ε)) (fun _ ↦ 0) (𝓝[>] 0) (Set.Icc (-s₀) 0)

/-- Definitional unfolding of `HasLeftZeroGradLimit`. -/
theorem hasLeftZeroGradLimit_def (g : ℝ → ℝ → ℝ) :
    HasLeftZeroGradLimit g ↔
      ∃ s₀ > 0,
        TendstoUniformlyOn (fun ε ↦ deriv (g ε)) (fun _ ↦ 0) (𝓝[>] 0) (Set.Icc (-s₀) 0) :=
  Iff.rfl

@[simp, grind =]
theorem hasLeftZeroGradLimit_iff {g : ℝ → ℝ → ℝ} :
    HasLeftZeroGradLimit g ↔
      ∃ s₀ > 0,
        TendstoUniformlyOn (fun ε ↦ deriv (g ε)) (fun _ ↦ 0) (𝓝[>] 0) (Set.Icc (-s₀) 0) :=
  Iff.rfl

/-- Essential supremum of `g''` in `L^∞(ℝ)`. -/
def hessianBound (g : ℝ → ℝ) : ℝ :=
  (eLpNorm (deriv (deriv g)) ⊤ volume).toReal

/-- Definitional unfolding of `hessianBound`. -/
theorem hessianBound_def (g : ℝ → ℝ) :
    hessianBound g = (eLpNorm (deriv (deriv g)) ⊤ volume).toReal := rfl

theorem hessianBound_nonneg (g : ℝ → ℝ) : 0 ≤ hessianBound g :=
  ENNReal.toReal_nonneg

/-- From `IsPositivePartReg`, the Lipschitz condition on `deriv g` and `g'' ≥ 0` a.e. imply
that `deriv g` is globally monotone. -/
theorem IsPositivePartReg.monotone_deriv {ε : ℝ} {g : ℝ → ℝ}
    (h : IsPositivePartReg ε g) : Monotone (deriv g) := by
  obtain ⟨M, hM⟩ := h.exists_lipschitzWith_deriv
  intro a b hab
  have hAC : AbsolutelyContinuousOnInterval (deriv g) a b :=
    (hM.lipschitzOnWith : LipschitzOnWith M (deriv g) (uIcc a b)).absolutelyContinuousOnInterval
  have hint := hAC.integral_deriv_eq_sub
  have hnonneg : 0 ≤ ∫ x in a..b, deriv (deriv g) x :=
    intervalIntegral.integral_nonneg_of_ae hab h.ae_deriv_deriv_nonneg
  linarith

/-- Every `IsPositivePartReg` regularization is globally convex on `ℝ`. -/
theorem IsPositivePartReg.convexOn_univ {ε : ℝ} {g : ℝ → ℝ}
    (h : IsPositivePartReg ε g) : ConvexOn ℝ Set.univ g :=
  h.monotone_deriv.convexOn_univ_of_deriv h.differentiable

/-- Every `IsPositivePartReg` regularization is monotone on `ℝ`. -/
theorem IsPositivePartReg.monotone {ε : ℝ} {g : ℝ → ℝ}
    (h : IsPositivePartReg ε g) : Monotone g :=
  monotone_of_deriv_nonneg h.differentiable h.deriv_nonneg

/-- For `IsPositivePartReg`, the second derivative lies in `L^∞(ℝ)`. -/
theorem IsPositivePartReg.eLpNorm_deriv_deriv_lt_top {ε : ℝ} {g : ℝ → ℝ}
    (h : IsPositivePartReg ε g) : eLpNorm (deriv (deriv g)) ⊤ volume < ⊤ := by
  obtain ⟨M, hM⟩ := h.exists_lipschitzWith_deriv
  rw [eLpNorm_exponent_top (aestronglyMeasurable_deriv (deriv g) volume)]
  exact eLpNormEssSup_lt_top_of_ae_bound (C := (M : ℝ))
    (Eventually.of_forall fun x ↦ norm_deriv_le_of_lipschitz hM)

/-- Almost everywhere on `ℝ`, `‖deriv (deriv g) x‖ ≤ hessianBound g`. -/
theorem IsPositivePartReg.ae_norm_deriv_deriv_le_hessianBound {ε : ℝ} {g : ℝ → ℝ}
    (h : IsPositivePartReg ε g) :
    ∀ᵐ x ∂volume, ‖deriv (deriv g) x‖ ≤ hessianBound g := by
  have hmeas : AEStronglyMeasurable (deriv (deriv g)) volume :=
    aestronglyMeasurable_deriv (deriv g) volume
  have htop : eLpNorm (deriv (deriv g)) ⊤ volume ≠ ⊤ := h.eLpNorm_deriv_deriv_lt_top.ne
  have hae : ∀ᵐ y ∂volume, ‖deriv (deriv g) y‖ₑ ≤ eLpNormEssSup (deriv (deriv g)) volume :=
    ae_le_eLpNormEssSup
  rw [eLpNorm_exponent_top hmeas] at htop
  filter_upwards [hae] with x hx
  have hx' : ‖deriv (deriv g) x‖ₑ ≤ ENNReal.ofReal (hessianBound g) := by
    rw [hessianBound_def, eLpNorm_exponent_top hmeas, ENNReal.ofReal_toReal htop]
    exact hx
  exact (ENNReal.ofReal_le_ofReal_iff (hessianBound_nonneg g)).1
    (by rwa [ofReal_norm])

/-- For `IsPositivePartReg`, `deriv g` is globally `hessianBound g`-Lipschitz. -/
theorem IsPositivePartReg.lipschitzWith_deriv_hessianBound {ε : ℝ} {g : ℝ → ℝ}
    (h : IsPositivePartReg ε g) :
    LipschitzWith (hessianBound g).toNNReal (deriv g) := by
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  wlog hab : a ≤ b
  · rw [dist_comm, dist_comm a b]
    exact this h b a (le_of_not_ge hab)
  rw [Real.coe_toNNReal _ (hessianBound_nonneg g)]
  obtain ⟨M, hM⟩ := h.exists_lipschitzWith_deriv
  have hAC : AbsolutelyContinuousOnInterval (deriv g) a b :=
    (hM.lipschitzOnWith : LipschitzOnWith M (deriv g) (uIcc a b)).absolutelyContinuousOnInterval
  have hint : ∫ x in a..b, deriv (deriv g) x = deriv g b - deriv g a := hAC.integral_deriv_eq_sub
  have hint_le : 0 ≤ ∫ x in a..b, deriv (deriv g) x :=
    intervalIntegral.integral_nonneg_of_ae hab h.ae_deriv_deriv_nonneg
  have hle_const : ∫ x in a..b, deriv (deriv g) x ≤ ∫ _ in a..b, hessianBound g := by
    refine intervalIntegral.integral_mono_ae_restrict hab
      hAC.intervalIntegrable_deriv intervalIntegrable_const ?_
    filter_upwards [ae_restrict_of_ae h.ae_norm_deriv_deriv_le_hessianBound] with x hx
    exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hx)
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (h.monotone_deriv hab)), ← hint]
  calc ∫ x in a..b, deriv (deriv g) x
      ≤ ∫ _ in a..b, hessianBound g := hle_const
    _ = hessianBound g * (b - a) := by simp [mul_comm]
    _ = hessianBound g * dist a b := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hab)]

end PositivePart

/-! ### Exact and regularized minimum operators -/

section MinOperators

/-- Recursive exact minimum on sequences `ℕ → ℝ` (`0` at length `0`, `a 0` at length `1`, and
`min (a (n + 1)) (exactMinSeq (n + 1) a)` at length `n + 2`). -/
def exactMinSeq : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => 0
  | 1, a => a 0
  | n + 2, a => min (a (n + 1)) (exactMinSeq (n + 1) a)

@[simp]
theorem exactMinSeq_zero (a : ℕ → ℝ) : exactMinSeq 0 a = 0 := rfl

@[simp]
theorem exactMinSeq_one (a : ℕ → ℝ) : exactMinSeq 1 a = a 0 := rfl

theorem exactMinSeq_succ {n : ℕ} (hn : 0 < n) (a : ℕ → ℝ) :
    exactMinSeq (n + 1) a = min (a n) (exactMinSeq n a) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rfl

theorem exactMinSeq_congr {n : ℕ} {a b : ℕ → ℝ} (hab : ∀ i < n, a i = b i) :
    exactMinSeq n a = exactMinSeq n b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact hab 0 zero_lt_one
    · rw [exactMinSeq_succ hn, exactMinSeq_succ hn, hab n (Nat.lt_succ_self n),
        ih fun i hi ↦ hab i (Nat.lt_succ_of_lt hi)]

/-- For `0 < n`, `exactMinSeq n a` equals the finset infimum of `a` over `Finset.range n`. -/
theorem exactMinSeq_eq_inf' {n : ℕ} (hn : 0 < n) (a : ℕ → ℝ) :
    exactMinSeq n a =
      (Finset.range n).inf' (Finset.nonempty_range_iff.2 hn.ne') a := by
  induction n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · simp
    · rw [exactMinSeq_succ hn', ih hn']
      have hins := Finset.inf'_insert (Finset.nonempty_range_iff.2 hn'.ne') a (b := n)
      convert hins.symm using 1
      simp [Finset.range_add_one]

/-- Positive-part recursion for `exactMinSeq`: for `n ≥ 1`,
`exactMinSeq (n + 1) a = a n - max (a n - exactMinSeq n a) 0`. -/
theorem exactMinSeq_eq_sub_posPart {n : ℕ} (hn : 0 < n) (a : ℕ → ℝ) :
    exactMinSeq (n + 1) a = a n - max (a n - exactMinSeq n a) 0 := by
  rw [exactMinSeq_succ hn]
  rcases le_total (a n) (exactMinSeq n a) with h | h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.2 h), sub_zero]
  · rw [min_eq_right h, max_eq_left (sub_nonneg.2 h)]; ring

/-- Recursive smooth minimum on sequences `ℕ → ℝ` obtained by replacing `(·)_+` by `g`. -/
def smoothMinSeq (g : ℝ → ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => 0
  | 1, a => a 0
  | n + 2, a => a (n + 1) - g (a (n + 1) - smoothMinSeq g (n + 1) a)

@[simp]
theorem smoothMinSeq_zero (g : ℝ → ℝ) (a : ℕ → ℝ) : smoothMinSeq g 0 a = 0 := rfl

@[simp]
theorem smoothMinSeq_one (g : ℝ → ℝ) (a : ℕ → ℝ) : smoothMinSeq g 1 a = a 0 := rfl

theorem smoothMinSeq_succ (g : ℝ → ℝ) {n : ℕ} (hn : 0 < n) (a : ℕ → ℝ) :
    smoothMinSeq g (n + 1) a = a n - g (a n - smoothMinSeq g n a) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rfl

theorem smoothMinSeq_congr (g : ℝ → ℝ) {n : ℕ} {a b : ℕ → ℝ} (hab : ∀ i < n, a i = b i) :
    smoothMinSeq g n a = smoothMinSeq g n b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact hab 0 zero_lt_one
    · rw [smoothMinSeq_succ g hn, smoothMinSeq_succ g hn, hab n (Nat.lt_succ_self n),
        ih fun i hi ↦ hab i (Nat.lt_succ_of_lt hi)]

/-- Zero-extension of a vector `a : EuclideanSpace ℝ (Fin n)` to `ℕ → ℝ`. -/
def extendFin {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (i : ℕ) : ℝ :=
  if h : i < n then a.ofLp ⟨i, h⟩ else 0

theorem extendFin_def {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (i : ℕ) :
    extendFin a i = if h : i < n then a.ofLp ⟨i, h⟩ else 0 := rfl

@[simp]
theorem extendFin_lt {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) {i : ℕ} (hi : i < n) :
    extendFin a i = a.ofLp ⟨i, hi⟩ := by
  rw [extendFin_def]; split_ifs; rfl

theorem extendFin_fin {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    extendFin a i = a.ofLp i :=
  extendFin_lt a i.isLt

@[simp]
theorem extendFin_ge {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) {i : ℕ} (hi : n ≤ i) :
    extendFin a i = 0 := by
  rw [extendFin_def]
  split_ifs with h
  · exact absurd h (not_lt.2 hi)
  · rfl

/-- Exact minimum of the coordinates of `a : EuclideanSpace ℝ (Fin n)`. -/
def exactMin (n : ℕ) (a : EuclideanSpace ℝ (Fin n)) : ℝ :=
  exactMinSeq n (extendFin a)

theorem exactMin_def (n : ℕ) (a : EuclideanSpace ℝ (Fin n)) :
    exactMin n a = exactMinSeq n (extendFin a) := rfl

@[simp]
theorem exactMin_zero (a : EuclideanSpace ℝ (Fin 0)) : exactMin 0 a = 0 := rfl

@[simp]
theorem exactMin_one (a : EuclideanSpace ℝ (Fin 1)) : exactMin 1 a = a.ofLp 0 := by
  simp [exactMin_def, extendFin_lt]

/-- For `0 < n`, `exactMin n a` is the finset minimum over `Fin n`. -/
theorem exactMin_eq_inf' {n : ℕ} (hn : 0 < n) (a : EuclideanSpace ℝ (Fin n)) :
    exactMin n a =
      Finset.univ.inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩) (fun i : Fin n ↦ a.ofLp i) := by
  rw [exactMin_def, exactMinSeq_eq_inf' hn]
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' _ _ fun i _ ↦ ?_
    calc (Finset.range n).inf' _ (extendFin a)
        ≤ extendFin a i.1 := Finset.inf'_le _ (Finset.mem_range.2 i.isLt)
      _ = a.ofLp i := extendFin_fin a i
  · refine Finset.le_inf' _ _ fun k hk ↦ ?_
    have hk' : k < n := Finset.mem_range.1 hk
    calc Finset.univ.inf' _ (fun i : Fin n ↦ a.ofLp i)
        ≤ a.ofLp ⟨k, hk'⟩ := Finset.inf'_le _ (Finset.mem_univ _)
      _ = extendFin a k := (extendFin_lt a hk').symm

theorem exactMin_le_ofLp {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    exactMin n a ≤ a.ofLp i := by
  rw [exactMin_eq_inf' i.pos]
  exact Finset.inf'_le _ (Finset.mem_univ i)

theorem le_exactMin {n : ℕ} (hn : 0 < n) {a : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hr : ∀ i : Fin n, r ≤ a.ofLp i) : r ≤ exactMin n a := by
  rw [exactMin_eq_inf' hn]
  exact Finset.le_inf' _ _ fun i _ ↦ hr i

private lemma abs_min_sub_min_le {x₁ y₁ x₂ y₂ C : ℝ}
    (hx : |x₁ - x₂| ≤ C) (hy : |y₁ - y₂| ≤ C) :
    |min x₁ y₁ - min x₂ y₂| ≤ C := by
  rw [abs_le] at hx hy ⊢
  constructor
  · have h : min x₂ y₂ - C ≤ min x₁ y₁ := le_min
      (by linarith [min_le_left x₂ y₂]) (by linarith [min_le_right x₂ y₂])
    linarith
  · have h : min x₁ y₁ ≤ min x₂ y₂ + C := by
      rcases le_total x₂ y₂ with hle | hle
      · rw [min_eq_left hle]; linarith [min_le_left x₁ y₁]
      · rw [min_eq_right hle]; linarith [min_le_right x₁ y₁]
    linarith

/-- Coordinatewise 1-Lipschitz bound for `exactMin`. -/
theorem abs_exactMin_sub_le_of_forall {n : ℕ} {a b : EuclideanSpace ℝ (Fin n)} {C : ℝ}
    (hC : 0 ≤ C) (hab : ∀ i : Fin n, |a.ofLp i - b.ofLp i| ≤ C) :
    |exactMin n a - exactMin n b| ≤ C := by
  suffices h : ∀ m ≤ n, |exactMinSeq m (extendFin a) - exactMinSeq m (extendFin b)| ≤ C from
    h n le_rfl
  intro m hm
  induction m with
  | zero => simpa using hC
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · have h0 := hab ⟨0, hm⟩
      simpa [exactMinSeq, extendFin_lt _ hm] using h0
    · rw [exactMinSeq_succ hmpos, exactMinSeq_succ hmpos]
      refine abs_min_sub_min_le ?_ (ih (Nat.le_of_succ_le hm))
      have hlt : m < n := hm
      simpa [extendFin_lt _ hlt] using hab ⟨m, hlt⟩

/-- `exactMin n` is 1-Lipschitz with respect to the supremum norm on `Fin n → ℝ`. -/
theorem abs_exactMin_sub_le_sup {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) :
    |exactMin n a - exactMin n b| ≤ ‖a.ofLp - b.ofLp‖ :=
  abs_exactMin_sub_le_of_forall (norm_nonneg _) fun i ↦ by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (a.ofLp - b.ofLp) i

/-- `exactMin n` is 1-Lipschitz on `Fin n → ℝ` equipped with the supremum norm. -/
theorem lipschitzWith_exactMin_ofLp (n : ℕ) :
    LipschitzWith 1 (fun x : Fin n → ℝ ↦ exactMin n (WithLp.toLp 2 x)) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [Real.dist_eq, dist_eq_norm] using
      abs_exactMin_sub_le_sup (WithLp.toLp 2 x) (WithLp.toLp 2 y)

/-- `exactMin n` is 1-Lipschitz with respect to the Euclidean norm on `EuclideanSpace ℝ (Fin n)`. -/
theorem lipschitzWith_exactMin (n : ℕ) : LipschitzWith 1 (exactMin n) :=
  LipschitzWith.of_dist_le_mul fun a b ↦ by
    have hsup : ‖a.ofLp - b.ofLp‖ ≤ ‖a - b‖ := by
      refine pi_norm_le_iff_of_nonneg (norm_nonneg _) |>.2 fun i ↦ ?_
      simpa using PiLp.norm_apply_le (a - b) i
    simpa [Real.dist_eq, dist_eq_norm] using (abs_exactMin_sub_le_sup a b).trans hsup

/-- Regularized minimum of `n` real coordinates with smoothing function `g : ℝ → ℝ`. -/
def smoothMin (g : ℝ → ℝ) (n : ℕ) (a : EuclideanSpace ℝ (Fin n)) : ℝ :=
  smoothMinSeq g n (extendFin a)

theorem smoothMin_def (g : ℝ → ℝ) (n : ℕ) (a : EuclideanSpace ℝ (Fin n)) :
    smoothMin g n a = smoothMinSeq g n (extendFin a) := rfl

@[simp]
theorem smoothMin_zero (g : ℝ → ℝ) (a : EuclideanSpace ℝ (Fin 0)) : smoothMin g 0 a = 0 := rfl

@[simp]
theorem smoothMin_one (g : ℝ → ℝ) (a : EuclideanSpace ℝ (Fin 1)) :
    smoothMin g 1 a = a.ofLp 0 := by
  simp [smoothMin_def, extendFin_lt]

/-- Pointwise minimum envelope of a finite family of real-valued functions. -/
def minEnvelope {d n : ℕ} (φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  exactMin n (WithLp.toLp 2 fun i ↦ φ i x)

theorem minEnvelope_def {d n : ℕ} (φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    minEnvelope φ x = exactMin n (WithLp.toLp 2 fun i ↦ φ i x) := rfl

theorem minEnvelope_eq_inf' {d n : ℕ} (hn : 0 < n)
    (φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    minEnvelope φ x =
      Finset.univ.inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩) (fun i ↦ φ i x) := by
  simp [minEnvelope_def, exactMin_eq_inf' hn]

theorem minEnvelope_le {d n : ℕ} (φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin n) : minEnvelope φ x ≤ φ i x :=
  exactMin_le_ofLp (WithLp.toLp 2 fun k ↦ φ k x) i

theorem le_minEnvelope {d n : ℕ} (hn : 0 < n)
    {φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hr : ∀ i : Fin n, r ≤ φ i x) : r ≤ minEnvelope φ x :=
  le_exactMin hn hr

/-- Smooth regularized minimum envelope of a finite family of real-valued functions. -/
def smoothMinEnvelope (g : ℝ → ℝ) {d n : ℕ} (φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  smoothMin g n (WithLp.toLp 2 fun i ↦ φ i x)

theorem smoothMinEnvelope_def (g : ℝ → ℝ) {d n : ℕ}
    (φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    smoothMinEnvelope g φ x = smoothMin g n (WithLp.toLp 2 fun i ↦ φ i x) := rfl

end MinOperators

/-! ### Parameterized settings -/

section ParamSettings

/-- Finite-dimensional `C²(closure Ω)` parameterization setting `(Θ, ξ)`. -/
structure ParamSetting (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) where
  /-- Finite-dimensional parameter Banach space. -/
  Θ : Type
  /-- Normed abelian group structure on `Θ`. -/
  [normedAddCommGroup : NormedAddCommGroup Θ]
  /-- Real normed space structure on `Θ`. -/
  [normedSpace : NormedSpace ℝ Θ]
  /-- Finite-dimensionality of the parameter space `Θ`. -/
  [finiteDimensional : FiniteDimensional ℝ Θ]
  /-- Parameter-to-function map. -/
  ξ : Θ → EuclideanSpace ℝ (Fin d) → ℝ
  /-- Each parameterized function is `C²` on `closure Ω`. -/
  contDiffOn_two : ∀ θ : Θ, ContDiffOn ℝ 2 (ξ θ) (closure Ω)
  /-- Continuity of `ξ : Θ → C²(closure Ω)` via locally uniform Taylor-jet continuity. -/
  continuous_c2 :
    ∃ J : Θ → EuclideanSpace ℝ (Fin d) →
        FormalMultilinearSeries ℝ (EuclideanSpace ℝ (Fin d)) ℝ,
      (∀ θ : Θ, HasFTaylorSeriesUpToOn 2 (ξ θ) (J θ) (closure Ω)) ∧
      ∀ θ₀ : Θ, ∀ k ≤ 2, ∀ K ⊆ closure Ω, IsCompact K →
        TendstoUniformlyOn (fun θ x ↦ J θ x k) (fun x ↦ J θ₀ x k) (𝓝 θ₀) K

scoped[Papers.arxiv_2602_07770] attribute [instance] ParamSetting.normedAddCommGroup
  ParamSetting.normedSpace ParamSetting.finiteDimensional

open scoped Papers.arxiv_2602_07770 in
/-- On an admissible domain, `ParamSetting.continuous_c2` yields uniform convergence on
`closure Ω` of `iteratedFDerivWithin ℝ k (S.ξ θ) (closure Ω)` for every `k ≤ 2`. -/
theorem ParamSetting.tendstoUniformlyOn_iteratedFDerivWithin {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (S : ParamSetting d Ω) (hΩ : IsPaperDomain Ω)
    {k : ℕ} (hk : k ≤ 2) (θ₀ : S.Θ) :
    TendstoUniformlyOn
      (fun θ x ↦ iteratedFDerivWithin ℝ k (S.ξ θ) (closure Ω) x)
      (iteratedFDerivWithin ℝ k (S.ξ θ₀) (closure Ω)) (𝓝 θ₀) (closure Ω) := by
  obtain ⟨J, hJ, hcont⟩ := S.continuous_c2
  have huni := hΩ.uniqueDiffOn_closure
  have heq : ∀ θ : S.Θ, Set.EqOn (fun x ↦ J θ x k)
      (iteratedFDerivWithin ℝ k (S.ξ θ) (closure Ω)) (closure Ω) := fun θ x hx ↦
    (hJ θ).eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast hk) huni hx
  have ht := hcont θ₀ k hk (closure Ω) Subset.rfl hΩ.isCompact_closure
  exact (ht.congr (Eventually.of_forall heq)).congr_right (heq θ₀)

open scoped Papers.arxiv_2602_07770 in
/-- Uniform convergence on `closure Ω` of `S.ξ θ` as `θ → θ₀` on an admissible domain. -/
theorem ParamSetting.tendstoUniformlyOn_closure {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (S : ParamSetting d Ω) (hΩ : IsPaperDomain Ω)
    (θ₀ : S.Θ) :
    TendstoUniformlyOn S.ξ (S.ξ θ₀) (𝓝 θ₀) (closure Ω) := by
  have h0 := S.tendstoUniformlyOn_iteratedFDerivWithin hΩ (k := 0) (Nat.zero_le 2) θ₀
  have hcomp := (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin d)) ℝ
    ).toContinuousLinearEquiv.toContinuousLinearMap.uniformContinuous.comp_tendstoUniformlyOn h0
  refine (hcomp.congr (Eventually.of_forall fun θ x _ ↦ ?_)).congr_right fun x _ ↦ ?_
  · simp [iteratedFDerivWithin_zero_eq_comp]
  · simp [iteratedFDerivWithin_zero_eq_comp]

/-- Exact minimum envelope parameterized by `θ : Fin n → S.Θ`. -/
def paramMin {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (S : ParamSetting d Ω) (n : ℕ) (θ : Fin n → S.Θ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  minEnvelope (fun i ↦ S.ξ (θ i))

theorem paramMin_def {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (S : ParamSetting d Ω) (n : ℕ) (θ : Fin n → S.Θ) (x : EuclideanSpace ℝ (Fin d)) :
    paramMin S n θ x = minEnvelope (fun i ↦ S.ξ (θ i)) x := rfl

/-- Smooth regularized minimum envelope parameterized by `θ : Fin n → S.Θ`. -/
def paramApprox {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (S : ParamSetting d Ω) (g : ℝ → ℝ) (n : ℕ) (θ : Fin n → S.Θ) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  smoothMinEnvelope g (fun i ↦ S.ξ (θ i))

theorem paramApprox_def {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (S : ParamSetting d Ω) (g : ℝ → ℝ) (n : ℕ) (θ : Fin n → S.Θ)
    (x : EuclideanSpace ℝ (Fin d)) :
    paramApprox S g n θ x = smoothMinEnvelope g (fun i ↦ S.ξ (θ i)) x := rfl

private lemma affine_contDiff (d : ℕ) (θ : ℝ × EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin d) ↦ θ.1 + ⟪θ.2, x⟫_ℝ) :=
  contDiff_const.add (innerSL ℝ θ.2).contDiff

private lemma affine_fderiv (d : ℕ) (θ : ℝ × EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ θ.1 + ⟪θ.2, y⟫_ℝ) x = innerSL ℝ θ.2 :=
  ((innerSL ℝ θ.2).hasFDerivAt.const_add θ.1).fderiv

private lemma affine_iteratedFDeriv_two (d : ℕ) (θ : ℝ × EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ θ.1 + ⟪θ.2, y⟫_ℝ) x = 0 := by
  have h1 : iteratedFDeriv ℝ 1 (fun y : EuclideanSpace ℝ (Fin d) ↦ θ.1 + ⟪θ.2, y⟫_ℝ) =
      fun _ ↦ (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).symm
        (innerSL ℝ θ.2) := by
    ext y v
    rw [iteratedFDeriv_one_apply, affine_fderiv]
    simp
  rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, h1]
  simp

/-- Canonical nontrivial `ParamSetting` given by affine functions `x ↦ c + ⟪w, x⟫` parameterized by
`(c, w) : ℝ × EuclideanSpace ℝ (Fin d)`. -/
def affineSetting (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) : ParamSetting d Ω where
  Θ := ℝ × EuclideanSpace ℝ (Fin d)
  ξ := fun θ x ↦ θ.1 + ⟪θ.2, x⟫_ℝ
  contDiffOn_two := by intro θ; exact (affine_contDiff d θ).contDiffOn
  continuous_c2 := by
    let ξ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun θ x ↦ θ.1 + ⟪θ.2, x⟫_ℝ
    let J : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
        FormalMultilinearSeries ℝ (EuclideanSpace ℝ (Fin d)) ℝ :=
      fun θ x k ↦ iteratedFDeriv ℝ k (ξ θ) x
    refine ⟨J, fun θ ↦ ?_, fun θ₀ k hk K _ hK ↦ ?_⟩
    · have hp := ((affine_contDiff d θ).contDiffOn (s := Set.univ)).ftaylorSeriesWithin
        uniqueDiffOn_univ
      have heq : ftaylorSeriesWithin ℝ (ξ θ) Set.univ = J θ := by
        funext x k
        rw [ftaylorSeriesWithin_univ]
        rfl
      rw [← heq]
      exact hp.mono (Set.subset_univ (closure Ω))
    · obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk_cases with rfl | rfl | rfl
      · have hR' : ∀ x ∈ K, ‖x‖ ≤ R := fun x hx ↦ by
          simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
        refine Metric.eventually_nhds_iff.2 ⟨ε / (max R 0 + 1), by positivity, fun θ hθ x hx ↦ ?_⟩
        dsimp only [J]
        rw [dist_eq_norm, iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp]
        simp only [Function.comp_apply]
        have hnorm :
            ‖(continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).symm (ξ θ₀ x) -
              (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).symm (ξ θ x)‖ =
              |ξ θ₀ x - ξ θ x| := by
          rw [← map_sub, LinearIsometryEquiv.norm_map, Real.norm_eq_abs]
        rw [hnorm]
        have hdiff : ξ θ₀ x - ξ θ x = (θ₀.1 - θ.1) + ⟪θ₀.2 - θ.2, x⟫_ℝ := by
          simp [ξ, inner_sub_left]; ring
        have hle1 : |θ₀.1 - θ.1| ≤ dist θ θ₀ := by
          rw [dist_comm, Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
        have hle2 : ‖θ₀.2 - θ.2‖ ≤ dist θ θ₀ := by
          rw [dist_comm, Prod.dist_eq, dist_eq_norm]; exact le_max_right _ _
        have hRx : ‖x‖ ≤ max R 0 := (hR' x hx).trans (le_max_left R 0)
        calc |ξ θ₀ x - ξ θ x|
            ≤ |θ₀.1 - θ.1| + |⟪θ₀.2 - θ.2, x⟫_ℝ| := by rw [hdiff]; exact abs_add_le _ _
          _ ≤ dist θ θ₀ + ‖θ₀.2 - θ.2‖ * ‖x‖ := by
              gcongr; exact abs_real_inner_le_norm _ _
          _ ≤ dist θ θ₀ + dist θ θ₀ * max R 0 := by
              gcongr
          _ = dist θ θ₀ * (max R 0 + 1) := by ring
          _ < (ε / (max R 0 + 1)) * (max R 0 + 1) := by gcongr
          _ = ε := div_mul_cancel₀ _ (by positivity)
      · refine Metric.eventually_nhds_iff.2 ⟨ε, hε, fun θ hθ x _ ↦ ?_⟩
        rw [dist_eq_norm]
        have hsub :
            J θ₀ x 1 - J θ x 1 =
              (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).symm
                (innerSL ℝ (θ₀.2 - θ.2)) := by
          ext v
          simp only [J, ξ, sub_apply, iteratedFDeriv_one_apply,
            affine_fderiv, continuousMultilinearCurryFin1_symm_apply, innerSL_apply_apply,
            inner_sub_left]
        rw [hsub, LinearIsometryEquiv.norm_map]
        calc ‖innerSL ℝ (θ₀.2 - θ.2)‖
            ≤ ‖θ₀.2 - θ.2‖ := by
              refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
              simp only [innerSL_apply_apply, Real.norm_eq_abs]
              exact abs_real_inner_le_norm (θ₀.2 - θ.2) y
          _ ≤ dist θ θ₀ := by rw [dist_comm, Prod.dist_eq, dist_eq_norm]; exact le_max_right _ _
          _ < ε := hθ
      · refine Filter.Eventually.of_forall fun θ x _ ↦ ?_
        have hzero : J θ₀ x 2 = 0 ∧ J θ x 2 = 0 :=
          ⟨affine_iteratedFDeriv_two d θ₀ x, affine_iteratedFDeriv_two d θ x⟩
        simpa [hzero.1, hzero.2] using hε

theorem affineSetting_apply (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (θ : ℝ × EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    (affineSetting d Ω).ξ θ x = θ.1 + ⟪θ.2, x⟫_ℝ := rfl

end ParamSettings

/-! ### Active sets, gradient weights, Log-Sum-Exp, and nonsmooth differentials -/

section ActiveSetsAndDifferentials

/-- The finite set of indices attaining `exactMin n a`. -/
def activeIndices {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ exactMin n a = a.ofLp i

theorem activeIndices_def {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) :
    activeIndices a = Finset.univ.filter fun i ↦ exactMin n a = a.ofLp i := rfl

@[simp, grind =]
theorem mem_activeIndices_iff {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    i ∈ activeIndices a ↔ exactMin n a = a.ofLp i := by
  simp [activeIndices_def]

theorem activeIndices_nonempty {n : ℕ} (hn : 0 < n) (a : EuclideanSpace ℝ (Fin n)) :
    (activeIndices a).Nonempty := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' hne fun j : Fin n ↦ a.ofLp j
  exact ⟨i, (mem_activeIndices_iff a i).2 (by rw [exactMin_eq_inf' hn, hi])⟩

/-- The largest index in `activeIndices a` for `0 < n`. -/
def maxActiveIndex {n : ℕ} (hn : 0 < n) (a : EuclideanSpace ℝ (Fin n)) : Fin n :=
  (activeIndices a).max' (activeIndices_nonempty hn a)

theorem maxActiveIndex_def {n : ℕ} (hn : 0 < n) (a : EuclideanSpace ℝ (Fin n)) :
    maxActiveIndex hn a = (activeIndices a).max' (activeIndices_nonempty hn a) := rfl

theorem maxActiveIndex_mem {n : ℕ} (hn : 0 < n) (a : EuclideanSpace ℝ (Fin n)) :
    maxActiveIndex hn a ∈ activeIndices a :=
  Finset.max'_mem _ _

theorem exactMin_eq_maxActiveIndex {n : ℕ} (hn : 0 < n) (a : EuclideanSpace ℝ (Fin n)) :
    exactMin n a = a.ofLp (maxActiveIndex hn a) :=
  (mem_activeIndices_iff a (maxActiveIndex hn a)).1 (maxActiveIndex_mem hn a)

theorem le_maxActiveIndex {n : ℕ} (hn : 0 < n) {a : EuclideanSpace ℝ (Fin n)} {i : Fin n}
    (hi : i ∈ activeIndices a) : i ≤ maxActiveIndex hn a :=
  Finset.le_max' _ i hi

/-- The `j`-th partial derivative of `smoothMin g n` at `a`, acting as a probabilistic weight. -/
def probWeight (g : ℝ → ℝ) (n : ℕ) (j : Fin n) (a : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderiv ℝ (smoothMin g n) a (EuclideanSpace.single j 1)

theorem probWeight_def (g : ℝ → ℝ) (n : ℕ) (j : Fin n) (a : EuclideanSpace ℝ (Fin n)) :
    probWeight g n j a = fderiv ℝ (smoothMin g n) a (EuclideanSpace.single j 1) := rfl

@[simp]
theorem probWeight_one (g : ℝ → ℝ) (a : EuclideanSpace ℝ (Fin 1)) :
    probWeight g 1 0 a = 1 := by
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (0 : Fin 1)).comp
      (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).toContinuousLinearMap
  have hL : (L : EuclideanSpace ℝ (Fin 1) → ℝ) = smoothMin g 1 := by
    ext b; simp [L, smoothMin_one g b]
  rw [probWeight_def, ← hL, L.fderiv]
  simp [L]

/-- Limit probability weight as `ε → 0⁺`. -/
def limitProbWeight (g : ℝ → ℝ → ℝ) (n : ℕ) (j : Fin n) (a : EuclideanSpace ℝ (Fin n)) : ℝ :=
  limUnder (𝓝[>] 0) (fun ε ↦ probWeight (g ε) n j a)

theorem limitProbWeight_def (g : ℝ → ℝ → ℝ) (n : ℕ) (j : Fin n)
    (a : EuclideanSpace ℝ (Fin n)) :
    limitProbWeight g n j a = limUnder (𝓝[>] 0) (fun ε ↦ probWeight (g ε) n j a) := rfl

/-- Regularized gradient active set `Ω^{i,ε}` where `φ_i` attains the maximal probability
weight among `j : Fin n`. -/
def gradientActiveSet {d n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (g : ℝ → ℝ)
    (φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin n) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ closure Ω |
    ∀ j : Fin n, probWeight g n j (WithLp.toLp 2 fun k ↦ φ k x) ≤
      probWeight g n i (WithLp.toLp 2 fun k ↦ φ k x)}

theorem gradientActiveSet_def {d n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (g : ℝ → ℝ)
    (φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin n) :
    gradientActiveSet Ω g φ i =
      {x ∈ closure Ω |
        ∀ j : Fin n, probWeight g n j (WithLp.toLp 2 fun k ↦ φ k x) ≤
          probWeight g n i (WithLp.toLp 2 fun k ↦ φ k x)} := rfl

@[simp, grind =]
theorem mem_gradientActiveSet_iff {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {g : ℝ → ℝ}
    {φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {i : Fin n} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ gradientActiveSet Ω g φ i ↔
      x ∈ closure Ω ∧
        ∀ j : Fin n, probWeight g n j (WithLp.toLp 2 fun k ↦ φ k x) ≤
          probWeight g n i (WithLp.toLp 2 fun k ↦ φ k x) := Iff.rfl

theorem mem_gradientActiveSet_iff_eq_sup' {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {g : ℝ → ℝ} {φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {i : Fin n}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ gradientActiveSet Ω g φ i ↔
      x ∈ closure Ω ∧
        probWeight g n i (WithLp.toLp 2 fun k ↦ φ k x) =
          Finset.univ.sup' ⟨i, Finset.mem_univ i⟩
            (fun j ↦ probWeight g n j (WithLp.toLp 2 fun k ↦ φ k x)) := by
  rw [mem_gradientActiveSet_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ le_antisymm ?_ ?_, fun h j ↦ ?_⟩
  · exact Finset.le_sup' (fun j ↦ probWeight g n j (WithLp.toLp 2 fun k ↦ φ k x))
      (Finset.mem_univ i)
  · exact Finset.sup'_le _ _ fun j _ ↦ h j
  · rw [h]
    exact Finset.le_sup' (fun j ↦ probWeight g n j (WithLp.toLp 2 fun k ↦ φ k x))
      (Finset.mem_univ j)

/-- Limiting gradient active set `Ω^i` where `i` is the largest active index attaining the
pointwise minimum. -/
def limitGradientActiveSet {d n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin n) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ closure Ω | i = maxActiveIndex i.pos (WithLp.toLp 2 fun k ↦ φ k x)}

theorem limitGradientActiveSet_def {d n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin n) :
    limitGradientActiveSet Ω φ i =
      {x ∈ closure Ω | i = maxActiveIndex i.pos (WithLp.toLp 2 fun k ↦ φ k x)} := rfl

@[simp, grind =]
theorem mem_limitGradientActiveSet_iff {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {i : Fin n} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ limitGradientActiveSet Ω φ i ↔
      x ∈ closure Ω ∧ i = maxActiveIndex i.pos (WithLp.toLp 2 fun k ↦ φ k x) := Iff.rfl

theorem iUnion_limitGradientActiveSet {d n : ℕ} (hn : 0 < n)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) :
    (⋃ i : Fin n, limitGradientActiveSet Ω φ i) = closure Ω := by
  ext x
  simp only [Set.mem_iUnion, mem_limitGradientActiveSet_iff]
  refine ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ?_⟩
  exact ⟨maxActiveIndex hn (WithLp.toLp 2 fun k ↦ φ k x), hx, rfl⟩

theorem pairwise_disjoint_limitGradientActiveSet {d n : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) :
    Pairwise fun i j ↦ Disjoint (limitGradientActiveSet Ω φ i) (limitGradientActiveSet Ω φ j) :=
  fun _ _ hij ↦ Set.disjoint_left.2 fun _ hxi hxj ↦ hij (hxi.2.trans hxj.2.symm)

/-- When `probWeight (g ε) n j (Φ x)` converges to the indicator of `maxActiveIndex`,
`limitGradientActiveSet Ω φ i` coincides with the argmax set of `limitProbWeight g`. -/
theorem limitGradientActiveSet_eq_argmax_limitProbWeight {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {g : ℝ → ℝ → ℝ}
    {φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {i : Fin n} {x : EuclideanSpace ℝ (Fin d)}
    (htend : ∀ j : Fin n, Tendsto (fun ε ↦ probWeight (g ε) n j (WithLp.toLp 2 fun k ↦ φ k x))
      (𝓝[>] 0) (𝓝 (if j = maxActiveIndex i.pos (WithLp.toLp 2 fun k ↦ φ k x) then 1 else 0))) :
    x ∈ limitGradientActiveSet Ω φ i ↔
      x ∈ closure Ω ∧
        ∀ j : Fin n, limitProbWeight g n j (WithLp.toLp 2 fun k ↦ φ k x) ≤
          limitProbWeight g n i (WithLp.toLp 2 fun k ↦ φ k x) := by
  have hlim : ∀ j : Fin n, limitProbWeight g n j (WithLp.toLp 2 fun k ↦ φ k x) =
      if j = maxActiveIndex i.pos (WithLp.toLp 2 fun k ↦ φ k x) then 1 else 0 := fun j ↦
    (htend j).limUnder_eq
  rw [mem_limitGradientActiveSet_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hi j
    rw [hlim j, hlim i]
    have hi_eq : (if i = maxActiveIndex i.pos (WithLp.toLp 2 fun k ↦ φ k x)
        then (1 : ℝ) else 0) = 1 := by simp [hi]
    rw [hi_eq]
    split_ifs <;> norm_num
  · intro h
    have hi0 := h (maxActiveIndex i.pos (WithLp.toLp 2 fun k ↦ φ k x))
    rw [hlim, hlim] at hi0
    simp only [ite_true] at hi0
    by_contra hne
    rw [ite_eq_right_iff.2 fun heq ↦ absurd heq hne] at hi0
    linarith

/-- Margin-separated active set `Ω_δ` consisting of points in `closure Ω` where every inactive
index is at least `δ` above the pointwise minimum. -/
def marginActiveSet {d n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ closure Ω | ∀ j : Fin n, minEnvelope φ x ≠ φ j x → minEnvelope φ x ≤ φ j x - δ}

theorem marginActiveSet_def {d n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ) :
    marginActiveSet Ω φ δ =
      {x ∈ closure Ω | ∀ j : Fin n, minEnvelope φ x ≠ φ j x → minEnvelope φ x ≤ φ j x - δ} :=
  rfl

@[simp, grind =]
theorem mem_marginActiveSet_iff {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ marginActiveSet Ω φ δ ↔
      x ∈ closure Ω ∧ ∀ j : Fin n, minEnvelope φ x ≠ φ j x → minEnvelope φ x ≤ φ j x - δ :=
  Iff.rfl

theorem mem_marginActiveSet_iff_not_mem_activeIndices {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {δ : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ marginActiveSet Ω φ δ ↔
      x ∈ closure Ω ∧
        ∀ j : Fin n, j ∉ activeIndices (WithLp.toLp 2 fun k ↦ φ k x) →
          minEnvelope φ x ≤ φ j x - δ := by
  simp [marginActiveSet_def, activeIndices_def, minEnvelope_def]

theorem marginActiveSet_mono {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    marginActiveSet Ω φ δ₂ ⊆ marginActiveSet Ω φ δ₁ := fun _ hx ↦
  ⟨hx.1, fun j hj ↦ (hx.2 j hj).trans (by linarith)⟩

/-- On `closure Ω`, `marginActiveSet` is closed when all `φ j` are continuous on `closure Ω`. -/
theorem isClosed_marginActiveSet {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ∀ j : Fin n, ContinuousOn (φ j) (closure Ω)) (δ : ℝ) :
    IsClosed (marginActiveSet Ω φ δ) := by
  by_cases hδ : δ ≤ 0
  · have heq : marginActiveSet Ω φ δ = closure Ω := by
      ext x
      simp only [mem_marginActiveSet_iff, and_iff_left_iff_imp]
      intro _ j _
      linarith [minEnvelope_le φ x j]
    rw [heq]
    exact isClosed_closure
  have hδpos : 0 < δ := lt_of_not_ge hδ
  have hmin : ContinuousOn (minEnvelope φ) (closure Ω) := by
    have hvec : ContinuousOn (fun x ↦ fun i : Fin n ↦ φ i x) (closure Ω) :=
      continuousOn_pi.2 hφ
    exact (lipschitzWith_exactMin_ofLp n).continuous.comp_continuousOn hvec
  have heq : marginActiveSet Ω φ δ =
      closure Ω ∩ ⋂ j : Fin n,
        ({x ∈ closure Ω | φ j x - minEnvelope φ x = 0} ∪
          {x ∈ closure Ω | δ ≤ φ j x - minEnvelope φ x}) := by
    ext x
    simp only [mem_marginActiveSet_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_union,
      Set.mem_ofPred_eq]
    refine ⟨fun ⟨hx, h⟩ ↦ ⟨hx, fun j ↦ ?_⟩, fun ⟨hx, h⟩ ↦ ⟨hx, fun j hj ↦ ?_⟩⟩
    · by_cases hact : minEnvelope φ x = φ j x
      · exact Or.inl ⟨hx, sub_eq_zero.2 hact.symm⟩
      · exact Or.inr ⟨hx, by linarith [h j hact]⟩
    · rcases h j with ⟨_, h0⟩ | ⟨_, hle⟩
      · exact absurd (sub_eq_zero.1 h0).symm hj
      · linarith
  rw [heq]
  refine isClosed_closure.inter (isClosed_iInter fun j ↦ IsClosed.union ?_ ?_)
  · exact ((hφ j).sub hmin).preimage_isClosed_of_isClosed isClosed_closure isClosed_singleton
  · exact ((hφ j).sub hmin).preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici

theorem measurableSet_marginActiveSet {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ∀ j : Fin n, ContinuousOn (φ j) (closure Ω)) (δ : ℝ) :
    MeasurableSet (marginActiveSet Ω φ δ) :=
  (isClosed_marginActiveSet hφ δ).measurableSet

/-- Log-Sum-Exp smooth approximation of the minimum of `n` real coordinates. -/
def logSumExpMin (ε : ℝ) (n : ℕ) (a : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -ε * Real.log ((1 / (n : ℝ)) * ∑ i : Fin n, Real.exp (-a.ofLp i / ε))

theorem logSumExpMin_def (ε : ℝ) (n : ℕ) (a : EuclideanSpace ℝ (Fin n)) :
    logSumExpMin ε n a = -ε * Real.log ((1 / (n : ℝ)) * ∑ i : Fin n, Real.exp (-a.ofLp i / ε)) :=
  rfl

/-- `exactMin n a ≤ logSumExpMin ε n a` for `0 < n` and `0 < ε`. -/
theorem exactMin_le_logSumExpMin {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 0 < n)
    (a : EuclideanSpace ℝ (Fin n)) : exactMin n a ≤ logSumExpMin ε n a := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hsum_pos : 0 < ∑ i : Fin n, Real.exp (-a.ofLp i / ε) :=
    Finset.sum_pos (fun i _ ↦ Real.exp_pos _) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have havg : (1 / (n : ℝ)) * ∑ i : Fin n, Real.exp (-a.ofLp i / ε) ≤
      Real.exp (-exactMin n a / ε) := by
    calc (1 / (n : ℝ)) * ∑ i : Fin n, Real.exp (-a.ofLp i / ε)
        ≤ (1 / (n : ℝ)) * ∑ _i : Fin n, Real.exp (-exactMin n a / ε) := by
          gcongr with i
          exact exactMin_le_ofLp a i
      _ = Real.exp (-exactMin n a / ε) := by
          simp [Finset.sum_const, nsmul_eq_mul, hn_pos.ne']
  have hlog := Real.log_le_log (mul_pos (one_div_pos.2 hn_pos) hsum_pos) havg
  rw [Real.log_exp] at hlog
  rw [logSumExpMin_def]
  have hmul := mul_le_mul_of_nonpos_left hlog (neg_nonpos.2 hε.le)
  calc exactMin n a = -ε * (-exactMin n a / ε) := by field_simp [hε.ne']
    _ ≤ -ε * Real.log ((1 / (n : ℝ)) * ∑ i : Fin n, Real.exp (-a.ofLp i / ε)) := hmul

/-- `logSumExpMin ε n a ≤ exactMin n a + ε * Real.log n` for `0 < n` and `0 < ε`. -/
theorem logSumExpMin_le_exactMin_add {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 0 < n)
    (a : EuclideanSpace ℝ (Fin n)) :
    logSumExpMin ε n a ≤ exactMin n a + ε * Real.log n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set i0 := maxActiveIndex hn a
  have hi0 : exactMin n a = a.ofLp i0 := exactMin_eq_maxActiveIndex hn a
  have hle_sum : Real.exp (-exactMin n a / ε) ≤ ∑ i : Fin n, Real.exp (-a.ofLp i / ε) := by
    rw [hi0]
    exact Finset.single_le_sum (f := fun i : Fin n ↦ Real.exp (-a.ofLp i / ε))
      (fun i _ ↦ (Real.exp_pos (-a.ofLp i / ε)).le) (Finset.mem_univ i0)
  have havg_ge : (1 / (n : ℝ)) * Real.exp (-exactMin n a / ε) ≤
      (1 / (n : ℝ)) * ∑ i : Fin n, Real.exp (-a.ofLp i / ε) := by gcongr
  have hpos_lhs : 0 < (1 / (n : ℝ)) * Real.exp (-exactMin n a / ε) :=
    mul_pos (one_div_pos.2 hn_pos) (Real.exp_pos _)
  have hlog := Real.log_le_log hpos_lhs havg_ge
  rw [Real.log_mul (one_div_pos.2 hn_pos).ne' (Real.exp_pos _).ne',
    show Real.log (1 / (n : ℝ)) = -Real.log n by rw [one_div, Real.log_inv],
    Real.log_exp] at hlog
  rw [logSumExpMin_def]
  have hmul := mul_le_mul_of_nonpos_left hlog (neg_nonpos.2 hε.le)
  calc -ε * Real.log ((1 / (n : ℝ)) * ∑ i : Fin n, Real.exp (-a.ofLp i / ε))
      ≤ -ε * (-Real.log n + -exactMin n a / ε) := hmul
    _ = exactMin n a + ε * Real.log n := by field_simp [hε.ne']; ring

/-- First-order superdifferential (upper differential) `D^+ v(y)` of `v` at `y`. -/
def upperDiff {d : ℕ} (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {p | ∀ η > 0, ∀ᶠ x in 𝓝[≠] y, v x - v y - ⟪p, x - y⟫_ℝ ≤ η * ‖x - y‖}

theorem upperDiff_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    upperDiff v y =
      {p | ∀ η > 0, ∀ᶠ x in 𝓝[≠] y, v x - v y - ⟪p, x - y⟫_ℝ ≤ η * ‖x - y‖} := rfl

@[simp, grind =]
theorem mem_upperDiff_iff {d : ℕ} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    {y p : EuclideanSpace ℝ (Fin d)} :
    p ∈ upperDiff v y ↔
      ∀ η > 0, ∀ᶠ x in 𝓝[≠] y, v x - v y - ⟪p, x - y⟫_ℝ ≤ η * ‖x - y‖ := Iff.rfl

/-- Exact `EReal`-valued `Filter.limsup` characterization of `upperDiff v y`. -/
theorem mem_upperDiff_iff_limsup_ereal {d : ℕ} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    {y p : EuclideanSpace ℝ (Fin d)} :
    p ∈ upperDiff v y ↔
      Filter.limsup
        (fun x ↦ (((v x - v y - ⟪p, x - y⟫_ℝ) / ‖x - y‖ : ℝ) : EReal)) (𝓝[≠] y) ≤ 0 := by
  rw [mem_upperDiff_iff, Filter.limsup_le_iff']
  constructor
  · intro h z hz
    induction z using EReal.rec with
    | bot => exact absurd hz (not_lt_of_ge bot_le)
    | coe z =>
      have hz' : (0 : ℝ) < z := by exact_mod_cast hz
      filter_upwards [h z hz', self_mem_nhdsWithin] with x hx hxy
      have hnorm : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
      exact EReal.coe_le_coe_iff.2 ((div_le_iff₀ hnorm).2 hx)
    | top => exact Eventually.of_forall fun _ ↦ le_top
  · intro h η hη
    filter_upwards [h (η : EReal) (by exact_mod_cast hη), self_mem_nhdsWithin] with x hx hxy
    have hnorm : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
    exact (div_le_iff₀ hnorm).1 (EReal.coe_le_coe_iff.1 hx)

/-- Real-valued `Filter.limsup` characterization of `upperDiff v y` under boundedness of the
difference quotient along `𝓝[≠] y`. -/
theorem mem_upperDiff_iff_limsup_real {d : ℕ} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    {y p : EuclideanSpace ℝ (Fin d)}
    (h1 : (𝓝[≠] y).IsCoboundedUnder (· ≤ ·)
      (fun x ↦ (v x - v y - ⟪p, x - y⟫_ℝ) / ‖x - y‖))
    (h2 : (𝓝[≠] y).IsBoundedUnder (· ≤ ·)
      (fun x ↦ (v x - v y - ⟪p, x - y⟫_ℝ) / ‖x - y‖)) :
    p ∈ upperDiff v y ↔
      Filter.limsup
        (fun x ↦ (v x - v y - ⟪p, x - y⟫_ℝ) / ‖x - y‖) (𝓝[≠] y) ≤ 0 := by
  rw [mem_upperDiff_iff, Filter.limsup_le_iff' h1 h2]
  constructor
  · intro h η hη
    filter_upwards [h η hη, self_mem_nhdsWithin] with x hx hxy
    have hnorm : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
    exact (div_le_iff₀ hnorm).2 hx
  · intro h η hη
    filter_upwards [h η hη, self_mem_nhdsWithin] with x hx hxy
    have hnorm : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
    exact (div_le_iff₀ hnorm).1 hx

/-- Any local upper paraboloid slope lies in `upperDiff v y`. -/
theorem mem_upperDiff_of_paraboloid {d : ℕ} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    {y p : EuclideanSpace ℝ (Fin d)} {K : ℝ}
    (hpar : ∀ᶠ x in 𝓝 y, v x ≤ v y + ⟪p, x - y⟫_ℝ + (K / 2) * ‖x - y‖ ^ 2) :
    p ∈ upperDiff v y := by
  intro η hη
  set M : ℝ := max (K / 2) 1
  have hM : 0 < M := by positivity
  have hball : ∀ᶠ x in 𝓝 y, ‖x - y‖ < η / M := by
    have : Metric.ball y (η / M) ∈ 𝓝 y := Metric.ball_mem_nhds y (by positivity)
    filter_upwards [this] with x hx
    simpa [Metric.mem_ball, dist_eq_norm] using hx
  filter_upwards [nhdsWithin_le_nhds hpar, nhdsWithin_le_nhds hball] with x hx hbx
  have hKM : K / 2 ≤ M := le_max_left _ _
  calc v x - v y - ⟪p, x - y⟫_ℝ
      ≤ (K / 2) * ‖x - y‖ ^ 2 := by linarith
    _ ≤ M * ‖x - y‖ ^ 2 := by gcongr
    _ = (M * ‖x - y‖) * ‖x - y‖ := by ring
    _ ≤ η * ‖x - y‖ := by
        gcongr
        exact (le_div_iff₀' hM).1 hbx.le

/-- If `v` has gradient `p` at `y`, then `p ∈ upperDiff v y`. -/
theorem hasGradientAt_mem_upperDiff {d : ℕ} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    {y p : EuclideanSpace ℝ (Fin d)} (hv : HasGradientAt v p y) :
    p ∈ upperDiff v y := by
  intro η hη
  have hbound := (hasGradientAt_iff_isLittleO.1 hv).bound hη
  filter_upwards [nhdsWithin_le_nhds hbound] with x hx
  rw [Real.norm_eq_abs] at hx
  exact (le_abs_self _).trans hx

/-- The reachable (limiting) gradient set `D^* v(x)` relative to `Ω`: limits of `∇ v (xs k)`
along sequences `xs k ∈ Ω` of differentiability points of `v` converging to `x`. -/
def reachableGradient {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {p | ∃ xs : ℕ → EuclideanSpace ℝ (Fin d),
    (∀ k, xs k ∈ Ω ∧ DifferentiableAt ℝ v (xs k)) ∧
    Tendsto xs atTop (𝓝 x) ∧ Tendsto (fun k ↦ ∇ v (xs k)) atTop (𝓝 p)}

theorem reachableGradient_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    reachableGradient Ω v x =
      {p | ∃ xs : ℕ → EuclideanSpace ℝ (Fin d),
        (∀ k, xs k ∈ Ω ∧ DifferentiableAt ℝ v (xs k)) ∧
        Tendsto xs atTop (𝓝 x) ∧ Tendsto (fun k ↦ ∇ v (xs k)) atTop (𝓝 p)} := rfl

@[simp, grind =]
theorem mem_reachableGradient_iff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {v : EuclideanSpace ℝ (Fin d) → ℝ} {x p : EuclideanSpace ℝ (Fin d)} :
    p ∈ reachableGradient Ω v x ↔
      ∃ xs : ℕ → EuclideanSpace ℝ (Fin d),
        (∀ k, xs k ∈ Ω ∧ DifferentiableAt ℝ v (xs k)) ∧
        Tendsto xs atTop (𝓝 x) ∧ Tendsto (fun k ↦ ∇ v (xs k)) atTop (𝓝 p) := Iff.rfl

/-- At a point `x ∈ Ω` where `v` is differentiable, `∇ v x ∈ reachableGradient Ω v x`. -/
theorem gradient_mem_reachableGradient {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {v : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Ω) (hv : DifferentiableAt ℝ v x) :
    ∇ v x ∈ reachableGradient Ω v x :=
  ⟨fun _ ↦ x, fun _ ↦ ⟨hx, hv⟩, tendsto_const_nhds, tendsto_const_nhds⟩

/-- The reachable gradient set `reachableGradient Ω v x` is closed. -/
theorem isClosed_reachableGradient {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    IsClosed (reachableGradient Ω v x) := by
  refine isSeqClosed_iff_isClosed.1 fun ps p hps hlim ↦ ?_
  have hmem : ∀ m : ℕ, ∃ y ∈ Ω, DifferentiableAt ℝ v y ∧
      dist y x < 1 / ((m : ℝ) + 1) ∧ dist (∇ v y) (ps m) < 1 / ((m : ℝ) + 1) := fun m ↦ by
    obtain ⟨xs, hxs, hxs_x, hxs_p⟩ := (mem_reachableGradient_iff).1 (hps m)
    have h1 : ∀ᶠ k in atTop, dist (xs k) x < 1 / ((m : ℝ) + 1) :=
      hxs_x.eventually (Metric.ball_mem_nhds x (by positivity))
    have h2 : ∀ᶠ k in atTop, dist (∇ v (xs k)) (ps m) < 1 / ((m : ℝ) + 1) :=
      hxs_p.eventually (Metric.ball_mem_nhds (ps m) (by positivity))
    obtain ⟨k, hk1, hk2⟩ := (h1.and h2).exists
    exact ⟨xs k, (hxs k).1, (hxs k).2, hk1, hk2⟩
  choose ys hys_mem hys_diff hys_x hys_p using hmem
  refine ⟨ys, fun m ↦ ⟨hys_mem m, hys_diff m⟩, ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun m hm ↦ (hys_x m).trans_le ?_⟩
    exact (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.succ_le_succ hm)).trans hN.le
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hlim (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun m hm ↦ ?_⟩
    have h1 : dist (∇ v (ys m)) (ps m) < ε / 2 := by
      refine (hys_p m).trans_le ((one_div_le_one_div_of_le (by positivity) ?_).trans hN₁.le)
      exact_mod_cast Nat.succ_le_succ ((le_max_left N₁ N₂).trans hm)
    have h2 : dist (ps m) p < ε / 2 := hN₂ m ((le_max_right N₁ N₂).trans hm)
    calc dist (∇ v (ys m)) p
        ≤ dist (∇ v (ys m)) (ps m) + dist (ps m) p := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε

end ActiveSetsAndDifferentials

end Papers.arxiv_2602_07770
