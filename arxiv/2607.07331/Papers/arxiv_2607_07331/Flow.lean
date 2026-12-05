module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pietro Lorenzetti, George Weiss, "The
   strong stability of the Perron-Frobenius semigroup and almost global attractivity",
   arXiv:2607.07331 (arXiv:2607.07331v1), https://arxiv.org/abs/2607.07331, DOI:
   https://doi.org/10.1016/j.sysconle.2025.106029. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.MaximalFlow
public import PaperLib.Analysis.Semigroups.PerronFrobenius
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Measure-Theoretic Preliminaries and Maximal Solution Flows on $\mathbb{R}^n$

This module formalizes the measure-theoretic preliminaries and maximal local
solution flows of Pietro Lorenzetti and George Weiss, *"The strong stability
of the Perron-Frobenius semigroup and almost global attractivity"* (`arXiv:2607.07331v1`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_07331.l1Norm`, `Papers.arxiv_2607_07331.radon_nikodym_lp1`,
  `Papers.arxiv_2607_07331.radon_nikodym_infinite_measure_counterexample`
- `Papers.arxiv_2607_07331.flowInterval`, `Papers.arxiv_2607_07331.flow`,
  `Papers.arxiv_2607_07331.flowDomainSlice`, `Papers.arxiv_2607_07331.flowPreimageSet`,
  `Papers.arxiv_2607_07331.IsForwardComplete`
- `Papers.arxiv_2607_07331.flowPreimageSet_eq_image_inter`,
  `Papers.arxiv_2607_07331.flowPreimageSet_add_eq_of_mul_nonneg`,
  `Papers.arxiv_2607_07331.flowPreimageSet_opposite_sign_counterexample`,
  `Papers.arxiv_2607_07331.measure_flowPreimageSet_eq_zero`

## Source correspondence

- `art165.tex` (`arXiv:2607.07331v1`):
  - `\label{eq:L_1}` (L371–385): `l1Norm`, `memLp_one_iff_l1Norm_lt_top`,
    `lp1_norm_eq_integral_abs`, `lp1_eq_iff_measure_ne_eq_zero`.
  - `\label{def:abs_cont}` (L386–391): `absolutelyContinuous_iff_forall_measure_zero`.
  - `\label{thm:Radon}` (L397–403): `radon_nikodym_lp1`,
    `radon_nikodym_infinite_measure_counterexample`.
  - `\label{eq:ODE}` (L418–440): `flowInterval`, `flow`, `flowDomainSlice`, `flowPreimageSet`,
    `IsForwardComplete`, `isForwardComplete_of_bounded_fderiv`.
  - `\label{rmk:back_flow}`, `\label{eq:back_flow}` (L456–463):
    `flowPreimageSet_singleton_eq_empty_of_neg_notMem`, `flowPreimageSet_eq_image_inter`.
  - `\label{lmm:sem_flow}`, `\label{eq:sem_flow}` (L475–480): `flowPreimageSet_comp_subset`,
    `flowPreimageSet_add_eq_of_mul_nonneg`, `flowPreimageSet_add_eq_of_isComplete`,
    `flowPreimageSet_opposite_sign_counterexample`.
  - `\label{lmm:flow_ns}` (L499–503): `measure_flowPreimageSet_eq_zero`.

## Formalization Notes

See `README.md#formalization-notes` for two statement discrepancies in `arXiv:2607.07331v1`:
1. `\label{thm:Radon}` omits finiteness of $\nu$ when asserting $f_\nu \in L^1(X, \mathcal{A}, m)$
   (repaired in `radon_nikodym_lp1`; counterexample in
   `radon_nikodym_infinite_measure_counterexample`).
2. `\label{lmm:sem_flow}` states $\phi_{t+\tau}^{-1}(A) = \phi_\tau^{-1}(\phi_t^{-1}(A))$ for all
   $t, \tau \in \mathbb{R}$, which requires $t \tau \ge 0$ or completeness when finite-time escape
   occurs (repaired in `flowPreimageSet_add_eq_of_mul_nonneg`; counterexample in
   `flowPreimageSet_opposite_sign_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2607_07331

open Filter Function Manifold MeasureTheory Metric Set TauCeti ODE
open scoped ContDiff Manifold Topology ENNReal NNReal

/-! ### 1. Preliminaries on Measure Theory -/

section MeasurePreliminaries

variable {X : Type*} [MeasurableSpace X]

/-- Extended $L^1$ seminorm $\int_X |f(x)|\,m(\mathrm{d}x) \in [0, \infty]$ of a real-valued
function on a measure space $(X, m)$. -/
def l1Norm (m : Measure X) (f : X → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal |f x| ∂m

/-- Unapplied unfolding equation for `l1Norm`. -/
theorem l1Norm_def (m : Measure X) :
    l1Norm m = fun f : X → ℝ ↦ ∫⁻ x, ENNReal.ofReal |f x| ∂m := by
  rfl

@[simp, grind =]
theorem l1Norm_apply (m : Measure X) (f : X → ℝ) :
    l1Norm m f = ∫⁻ x, ENNReal.ofReal |f x| ∂m := by
  rfl

/-- Characterization of $\mathscr{L}^1(X, m)$ (`MemLp f 1 m`) via a.e. strong measurability and
finiteness of `l1Norm m f`. -/
theorem memLp_one_iff_l1Norm_lt_top (m : Measure X) (f : X → ℝ) :
    MemLp f 1 m ↔ AEStronglyMeasurable f m ∧ l1Norm m f < ⊤ := by
  rw [memLp_one_iff_integrable, Integrable, HasFiniteIntegral, l1Norm_apply]
  refine and_congr_right' (iff_of_eq (congrArg (· < ⊤) (lintegral_congr fun x ↦ ?_)))
  rw [Real.eNorm_eq_ofReal_abs]

/-- The norm on the Banach space $L^1(X, m)$ (`Lp ℝ 1 m`) equals $\int_X |f(x)|\,m(\mathrm{d}x)$. -/
theorem lp1_norm_eq_integral_abs (m : Measure X) (f : Lp ℝ 1 m) :
    ‖f‖ = ∫ x, |f x| ∂m := by
  have hfi : Integrable (⇑f) m := memLp_one_iff_integrable.mp (Lp.memLp f)
  have hof : ENNReal.ofReal (∫ x, |f x| ∂m) = ∫⁻ x, ‖f x‖ₑ ∂m := by
    simp_rw [← Real.norm_eq_abs]
    rw [ofReal_integral_eq_lintegral_ofReal hfi.norm (Filter.Eventually.of_forall fun _ ↦
      norm_nonneg _)]
    simp only [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs]
  rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f), ← hof,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]

/-- Two elements of $L^1(X, m)$ coincide if and only if they differ on a set of $m$-measure zero. -/
theorem lp1_eq_iff_measure_ne_eq_zero (m : Measure X) (f g : Lp ℝ 1 m) :
    f = g ↔ m {x : X | f x ≠ g x} = 0 := by
  rw [Lp.ext_iff, EventuallyEq, ae_iff]

/-- Characterization of absolute continuity $\nu \ll m$: for every measurable set $A$,
$m(A) = 0 \implies \nu(A) = 0$. -/
theorem absolutelyContinuous_iff_forall_measure_zero (ν m : Measure X) :
    ν ≪ m ↔ ∀ A : Set X, MeasurableSet A → m A = 0 → ν A = 0 :=
  ⟨fun h _ _ hm ↦ h hm, fun h ↦ Measure.AbsolutelyContinuous.mk h⟩

/-- Finite-measure $L^1$ Radon–Nikodym theorem: on a $\sigma$-finite measure space $(X, m)$, every
finite measure $\nu \ll m$ admits a unique nonnegative density $f_\nu \in L^1(X, m)$ such that
$\nu(A) = \int_A f_\nu\,\mathrm{d}m$ for all measurable sets $A$. -/
theorem radon_nikodym_lp1 (m ν : Measure X) [SigmaFinite m] [IsFiniteMeasure ν] (hνm : ν ≪ m) :
    ∃! f : Lp ℝ 1 m, 0 ≤ f ∧ ∀ A : Set X, MeasurableSet A → ν.real A = ∫ x in A, f x ∂m :=
  MeasureTheory.exists_unique_Lp_radonNikodym m ν hνm

/-- Genuine-carrier counterexample showing that finiteness of $\nu$ is indispensable for the
$L^1(X, m)$ conclusion of the Radon–Nikodym theorem: on $(\mathbb{R}, \mathrm{volume})$, taking
$\nu = \mathrm{volume}$ gives $\nu \ll \mathrm{volume}$ on a $\sigma$-finite space, yet no
$f \in L^1(\mathbb{R}, \mathrm{volume})$ represents $\nu$ even on finite-measure Borel sets. -/
theorem radon_nikodym_infinite_measure_counterexample :
    ∃ ν : Measure ℝ, ν ≪ (volume : Measure ℝ) ∧
      ¬ ∃ f : Lp ℝ 1 (volume : Measure ℝ),
        ∀ A : Set ℝ, MeasurableSet A → volume A < (⊤ : ℝ≥0∞) →
          (ν A).toReal = ∫ x in A, f x ∂volume :=
  MeasureTheory.exists_absolutelyContinuous_not_memLp_rnDeriv_volume_real

end MeasurePreliminaries

/-! ### 2. Maximal Solution Map (Flow) of an Autonomous $C^1$ System on $\mathbb{R}^n$ -/

section FlowSystem

variable {n : ℕ}

/-- Maximal open existence interval $I_{x_0} \subseteq \mathbb{R}$ around $0$ for the autonomous
differential equation $\dot{x} = f(x)$ starting at $x_0 \in \mathbb{R}^n$. -/
def flowInterval (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) : Set ℝ :=
  {t : ℝ | (t, x₀) ∈ flowDomain (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) f}

/-- Unfolding equation for `flowInterval`. -/
theorem flowInterval_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    flowInterval f x₀ =
      {t : ℝ | (t, x₀) ∈ flowDomain (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) f} := by
  rfl

@[simp, grind =]
theorem mem_flowInterval {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {t : ℝ} :
    t ∈ flowInterval f x₀ ↔
      (t, x₀) ∈ flowDomain (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) f := by
  rfl

/-- Maximal flow (solution map) $\phi_t(x_0)$ of $\dot{x} = f(x)$ on $\mathbb{R}^n$. -/
def flow (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  flowOf (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) f t x₀

/-- Unapplied unfolding equation for `flow`. -/
theorem flow_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    flow f = flowOf (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) f := by
  rfl

/-- Pointwise evaluation equation for `flow`. -/
theorem flow_apply (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    flow f t x₀ = flowOf (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) f t x₀ := by
  rfl

/-- Time-$t$ domain slice $D_t = \{x_0 \in \mathbb{R}^n \mid t \in I_{x_0}\}$. -/
def flowDomainSlice (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  ODE.flowSlice (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) f t

/-- Unfolding equation for `flowDomainSlice`. -/
theorem flowDomainSlice_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    flowDomainSlice f t = ODE.flowSlice (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) f t := by
  rfl

@[simp, grind =]
theorem mem_flowDomainSlice {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} :
    x₀ ∈ flowDomainSlice f t ↔ t ∈ flowInterval f x₀ := by
  rfl

/-- Domain-guarded preimage $\phi_t^{-1}(A) = \{x \in \mathbb{R}^n \mid t \in I_x \land
\phi_t(x) \in A\}$. -/
def flowPreimageSet (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (A : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  ODE.flowPreimage (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) f t A

/-- Unfolding equation for `flowPreimageSet`. -/
theorem flowPreimageSet_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    flowPreimageSet f t A = ODE.flowPreimage (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) f t A := by
  rfl

@[simp, grind =]
theorem mem_flowPreimageSet {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    {A : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ flowPreimageSet f t A ↔ t ∈ flowInterval f x ∧ flow f t x ∈ A := by
  rfl

/-- Forward completeness of $\dot{x} = f(x)$: for every $x_0 \in \mathbb{R}^n$, the maximal
existence interval $I_{x_0}$ is unbounded above (equivalently $[0, \infty) \subseteq I_{x_0}$). -/
def IsForwardComplete (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ x₀ : EuclideanSpace ℝ (Fin n), ∀ t : ℝ, 0 ≤ t → t ∈ flowInterval f x₀

/-- Unfolding equation for `IsForwardComplete`. -/
theorem isForwardComplete_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsForwardComplete f =
      (∀ x₀ : EuclideanSpace ℝ (Fin n), ∀ t : ℝ, 0 ≤ t → t ∈ flowInterval f x₀) := by
  rfl

@[simp, grind =]
theorem isForwardComplete_iff {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsForwardComplete f ↔
      ∀ x₀ : EuclideanSpace ℝ (Fin n), ∀ t : ℝ, 0 ≤ t → t ∈ flowInterval f x₀ := by
  rfl

@[simp]
theorem flow_zero (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    flow f 0 x₀ = x₀ :=
  flowOf_zero (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) f x₀

/-- Every maximal existence interval $I_{x_0}$ is open in $\mathbb{R}$. -/
theorem isOpen_flowInterval (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsOpen (flowInterval f x₀) := by
  have heq : flowInterval f x₀ =
      maximalIntegralCurveInterval (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) f x₀ := by
    ext t
    exact mem_flowDomain
  rw [heq]
  exact isOpen_maximalIntegralCurveInterval

/-- Every maximal existence interval $I_{x_0}$ is order-connected. -/
theorem ordConnected_flowInterval (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    OrdConnected (flowInterval f x₀) := by
  have heq : flowInterval f x₀ =
      maximalIntegralCurveInterval (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) f x₀ := by
    ext t
    exact mem_flowDomain
  rw [heq]
  exact ordConnected_maximalIntegralCurveInterval

/-- For $f \in C^1(\mathbb{R}^n; \mathbb{R}^n)$, $0 \in I_{x_0}$ for every initial state $x_0$. -/
theorem zero_mem_flowInterval {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 1 f) (x₀ : EuclideanSpace ℝ (Fin n)) :
    (0 : ℝ) ∈ flowInterval f x₀ :=
  mem_flowDomain_zero (contMDiff_vectorSpace_iff_contDiff.mpr hf) x₀

/-- Along $I_{x_0}$, $t \mapsto \phi_t(x_0)$ solves $\dot{x}(t) = f(x(t))$. -/
theorem hasDerivAt_flow {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 1 f) {x₀ : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (ht : t ∈ flowInterval f x₀) :
    HasDerivAt (fun s : ℝ ↦ flow f s x₀) (f (flow f t x₀)) t :=
  ODE.hasDerivAt_flowOf hf ht

/-- For $f \in C^1(\mathbb{R}^n; \mathbb{R}^n)$, every domain slice $D_t$ is open and
$\phi_t \in C^1(D_t; \mathbb{R}^n)$. -/
theorem isOpen_and_contDiffOn_flowDomainSlice
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 1 f) (t : ℝ) :
    IsOpen (flowDomainSlice f t) ∧ ContDiffOn ℝ 1 (flow f t) (flowDomainSlice f t) :=
  ⟨ODE.isOpen_flowSlice (contMDiff_vectorSpace_iff_contDiff.mpr hf) t,
    ODE.contDiffOn_flowSlice le_rfl hf t⟩

@[simp]
theorem flowDomainSlice_zero {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 1 f) :
    flowDomainSlice f 0 = univ :=
  ODE.flowSlice_zero (contMDiff_vectorSpace_iff_contDiff.mpr hf)

/-- Local group law of the flow: whenever $s \in I_{x_0}$ and $s + t \in I_{x_0}$, we have
$t \in I_{\phi_s(x_0)}$ and $\phi_t(\phi_s(x_0)) = \phi_{s+t}(x_0)$. -/
theorem flow_add_of_mem {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 1 f) {s t : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hs : s ∈ flowInterval f x₀) (hst : s + t ∈ flowInterval f x₀) :
    t ∈ flowInterval f (flow f s x₀) ∧ flow f t (flow f s x₀) = flow f (s + t) x₀ :=
  ODE.flowOf_add_of_mem (contMDiff_vectorSpace_iff_contDiff.mpr hf) hs hst

/-- Composition form of the local group law: whenever $s \in I_{x_0}$ and $t \in I_{\phi_s(x_0)}$,
we have $s + t \in I_{x_0}$ and $\phi_t(\phi_s(x_0)) = \phi_{s+t}(x_0)$. -/
theorem flow_add_of_mem_step {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 1 f) {s t : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hs : s ∈ flowInterval f x₀) (ht : t ∈ flowInterval f (flow f s x₀)) :
    s + t ∈ flowInterval f x₀ ∧ flow f t (flow f s x₀) = flow f (s + t) x₀ :=
  flowOf_add (contMDiff_vectorSpace_iff_contDiff.mpr hf) hs ht

/-- Forward completeness is equivalent to $\sup I_{x_0} = \infty$ (non-boundedness above of
$I_{x_0}$) for every $x_0 \in \mathbb{R}^n$. -/
theorem isForwardComplete_iff_forall_not_bddAbove
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 1 f) :
    IsForwardComplete f ↔ ∀ x₀ : EuclideanSpace ℝ (Fin n), ¬ BddAbove (flowInterval f x₀) := by
  rw [isForwardComplete_iff]
  refine forall_congr' fun x₀ ↦ ?_
  rw [flowInterval_def, ODE.bddAbove_flowInterval_iff_not_Ici_subset hf x₀, not_not]
  rfl

/-- Sufficient condition for forward completeness: if $\frac{\partial f}{\partial x}$ is uniformly
bounded on $\mathbb{R}^n$, then $\dot{x} = f(x)$ is forward complete (in fact complete on all of
$\mathbb{R}$). -/
theorem isForwardComplete_of_bounded_fderiv
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 1 f)
    (hb : ∃ C : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ f x‖ ≤ C) :
    IsForwardComplete f := by
  have hc := ODE.isCompleteVectorField_of_bounded_fderiv hf hb
  exact fun x₀ t _ ↦ hc.mem_flowDomain t x₀

@[simp]
theorem flowPreimageSet_empty (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    flowPreimageSet f t ∅ = ∅ :=
  ODE.flowPreimage_empty f t

@[simp]
theorem flowPreimageSet_univ (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    flowPreimageSet f t univ = flowDomainSlice f t :=
  ODE.flowPreimage_univ f t

@[simp]
theorem flowPreimageSet_zero {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 1 f) (A : Set (EuclideanSpace ℝ (Fin n))) :
    flowPreimageSet f 0 A = A :=
  ODE.flowPreimage_zero (contMDiff_vectorSpace_iff_contDiff.mpr hf) A

theorem flowPreimageSet_mono (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (t : ℝ)
    {A B : Set (EuclideanSpace ℝ (Fin n))} (hAB : A ⊆ B) :
    flowPreimageSet f t A ⊆ flowPreimageSet f t B :=
  ODE.flowPreimage_mono f t hAB

/-- Backward-flow emptiness: if $-t \notin I_{x_0}$, then $\phi_t^{-1}(\{x_0\}) = \emptyset$. -/
theorem flowPreimageSet_singleton_eq_empty_of_neg_notMem
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 1 f)
    {t : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} (ht : -t ∉ flowInterval f x₀) :
    flowPreimageSet f t {x₀} = ∅ := by
  rw [flowPreimageSet_def,
    ODE.flowPreimage_eq_image_inter (contMDiff_vectorSpace_iff_contDiff.mpr hf) t {x₀}]
  have hinter : ({x₀} : Set (EuclideanSpace ℝ (Fin n))) ∩
      ODE.flowSlice (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) f (-t) = ∅ := by
    ext y
    simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
    rintro rfl
    exact ht
  rw [hinter, image_empty]

/-- Backward-flow representation of guarded preimages: for every $A \subseteq \mathbb{R}^n$ and
$t \in \mathbb{R}$, $\phi_t^{-1}(A) = \phi_{-t}(A \cap D_{-t})$. -/
theorem flowPreimageSet_eq_image_inter
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 1 f) (t : ℝ)
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    flowPreimageSet f t A = flow f (-t) '' (A ∩ flowDomainSlice f (-t)) :=
  ODE.flowPreimage_eq_image_inter (contMDiff_vectorSpace_iff_contDiff.mpr hf) t A

/-- Unconditional inclusion $\phi_\tau^{-1}(\phi_t^{-1}(A)) \subseteq \phi_{t+\tau}^{-1}(A)$ for
all $t, \tau \in \mathbb{R}$ and $A \subseteq \mathbb{R}^n$. -/
theorem flowPreimageSet_comp_subset
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 1 f)
    (t τ : ℝ) (A : Set (EuclideanSpace ℝ (Fin n))) :
    flowPreimageSet f τ (flowPreimageSet f t A) ⊆ flowPreimageSet f (t + τ) A :=
  ODE.flowPreimage_comp_subset (contMDiff_vectorSpace_iff_contDiff.mpr hf) t τ A

/-- Same-sign preimage semigroup law: whenever $t \tau \ge 0$ (in particular when $t, \tau \ge 0$
or $t, \tau \le 0$), $\phi_{t+\tau}^{-1}(A) = \phi_\tau^{-1}(\phi_t^{-1}(A))$. -/
theorem flowPreimageSet_add_eq_of_mul_nonneg
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 1 f)
    {t τ : ℝ} (htτ : 0 ≤ t * τ) (A : Set (EuclideanSpace ℝ (Fin n))) :
    flowPreimageSet f (t + τ) A = flowPreimageSet f τ (flowPreimageSet f t A) :=
  ODE.flowPreimage_add_eq_of_mul_nonneg (contMDiff_vectorSpace_iff_contDiff.mpr hf) htτ A

/-- Full-line preimage group law when $f$ is complete on $\mathbb{R}$:
$\phi_{t+\tau}^{-1}(A) = \phi_\tau^{-1}(\phi_t^{-1}(A))$ for all $t, \tau \in \mathbb{R}$. -/
theorem flowPreimageSet_add_eq_of_isComplete
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 1 f)
    (hc : IsCompleteVectorField (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) f) (t τ : ℝ)
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    flowPreimageSet f (t + τ) A = flowPreimageSet f τ (flowPreimageSet f t A) :=
  ODE.flowPreimage_add_eq_of_isCompleteVectorField
    (contMDiff_vectorSpace_iff_contDiff.mpr hf) hc t τ A

/-- Genuine-carrier counterexample on $\mathbb{R}^1$ (`EuclideanSpace ℝ (Fin 1)`) showing that
$\phi_{t+\tau}^{-1}(A) = \phi_\tau^{-1}(\phi_t^{-1}(A))$ can fail for opposite-sign times in the
presence of finite-time blowup: for $\dot{x} = x^2 \in C^1(\mathbb{R}^1; \mathbb{R}^1)$,
$t = -2$, $\tau = 2$, and $A = \{e_0\}$, we have $\phi_{t+\tau}^{-1}(A) = \{e_0\} \neq \emptyset =
\phi_\tau^{-1}(\phi_t^{-1}(A))$. -/
theorem flowPreimageSet_opposite_sign_counterexample :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (A : Set (EuclideanSpace ℝ (Fin 1))) (t τ : ℝ),
      ContDiff ℝ 1 f ∧
        flowPreimageSet f (t + τ) A ≠ flowPreimageSet f τ (flowPreimageSet f t A) := by
  let e : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans
      (EuclideanSpace.equiv (Fin 1) ℝ).symm
  let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ e ((e.symm x) ^ 2)
  have hf : ContDiff ℝ 1 f :=
    e.contDiff.comp (e.symm.contDiff.pow 2)
  have hf_m : CMDiff 1 (fun y ↦ (⟨y, f y⟩ : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace ℝ (Fin 1)))) :=
    contMDiff_vectorSpace_iff_contDiff.mpr hf
  let x₁ : EuclideanSpace ℝ (Fin 1) := e 1
  refine ⟨f, {x₁}, -2, 2, hf, ?_⟩
  have hcurve : IsMIntegralCurveOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)))
      (fun s : ℝ ↦ e (1 / (1 - s))) f (Ioo (-1) 1) := by
    refine (TauCeti.isMIntegralCurveOn_iff_isIntegralCurveOn
      (v := (f : (x : EuclideanSpace ℝ (Fin 1)) →
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) x))).mpr fun s hs ↦ ?_
    have hne : 1 - s ≠ 0 := by linarith [hs.2]
    have h1 : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) s := by
      simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)
    have hderiv : HasDerivAt (fun r : ℝ ↦ 1 / (1 - r)) ((1 / (1 - s)) ^ 2) s := by
      simp only [one_div]
      exact (h1.fun_inv hne).congr_deriv (by rw [neg_neg, one_div, inv_pow])
    have hcomp : HasDerivAt (fun r : ℝ ↦ e (1 / (1 - r))) (f (e (1 / (1 - s)))) s := by
      have hc := e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hderiv
      simpa only [Function.comp_def, f, ContinuousLinearEquiv.coe_coe, e.symm_apply_apply] using hc
    exact hcomp.hasDerivWithinAt
  have hnot1 : (1 : ℝ) ∉ flowInterval f x₁ := by
    intro hmem
    have hcont : ContinuousAt (fun s ↦ e.symm (flow f s x₁)) 1 :=
      e.symm.continuous.continuousAt.comp
        (mdifferentiableAt_flowOf hf_m hmem).continuousAt
    have heq : (fun s ↦ e.symm (flow f s x₁)) =ᶠ[𝓝[<] 1] fun s ↦ 1 / (1 - s) := by
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with s hs
      have h0val : e (1 / (1 - (0 : ℝ))) = x₁ := by simp [x₁]
      have hcurve_eq := hcurve.eqOn_maximalIntegralCurve hf_m (by norm_num) h0val hs
      have hflow_eq : flow f s x₁ =
          maximalIntegralCurve (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))) f x₁ s :=
        flowOf_apply (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))) f s x₁
      rw [hflow_eq, hcurve_eq, e.symm_apply_apply]
    have hlim : Tendsto (fun s : ℝ ↦ 1 / (1 - s)) (𝓝[<] 1)
        (𝓝 (e.symm (flow f 1 x₁))) :=
      (hcont.mono_left nhdsWithin_le_nhds).congr' heq
    have hsub1 : Tendsto (fun s : ℝ ↦ 1 - s) (𝓝[<] (1 : ℝ)) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((continuous_const.sub continuous_id').tendsto' 1 0 (sub_self 1)).mono_left
          nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun s hs ↦ sub_pos.mpr hs)
    have hdiv : Tendsto (fun s : ℝ ↦ 1 / (1 - s)) (𝓝[<] (1 : ℝ)) atTop := by
      simpa only [Function.comp_def, one_div] using tendsto_inv_nhdsGT_zero.comp hsub1
    exact absurd hdiv (hlim.not_tendsto (disjoint_nhds_atTop _))
  have hnot2 : -(-2 : ℝ) ∉ flowInterval f x₁ := by
    rw [neg_neg]
    exact fun h2 ↦ hnot1
      (ODE.flowSlice_subset_of_nonneg zero_le_one (by norm_num : (1 : ℝ) ≤ 2) h2)
  rw [neg_add_cancel, flowPreimageSet_zero hf,
    flowPreimageSet_singleton_eq_empty_of_neg_notMem hf hnot2, flowPreimageSet_empty]
  exact singleton_ne_empty x₁

/-- Nonsingularity of the maximal flow: for $f \in C^1(\mathbb{R}^n; \mathbb{R}^n)$ and every set
$N \subseteq \mathbb{R}^n$ of Lebesgue measure zero, $\mu(\phi_t^{-1}(N)) = 0$ for all
$t \in \mathbb{R}$. -/
theorem measure_flowPreimageSet_eq_zero
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 1 f) (t : ℝ)
    {N : Set (EuclideanSpace ℝ (Fin n))}
    (hN : (volume : Measure (EuclideanSpace ℝ (Fin n))) N = 0) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))) (flowPreimageSet f t N) = 0 :=
  ODE.measure_flowPreimage_eq_zero volume hf t hN

end FlowSystem

end Papers.arxiv_2607_07331
