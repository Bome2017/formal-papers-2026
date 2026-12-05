module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Rezounenko, "On the
   non-uniqueness of continuous solutions to differential equations with a discrete
   state-dependent delay", arXiv:2604.10265, https://arxiv.org/abs/2604.10265. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Discrete State-Dependent Delay Differential Equations: Definitions and Regularity

Foundational definitions, calculus regularity, Volterra integral equivalence, delay-monotonicity
color classes, and extended $(t, s, x)$ graph geometry for autonomous differential equations with a
discrete state-dependent delay
$$\dot{x}(t) = F\bigl(x(t),\, x(t - g(x(t)))\bigr), \qquad x(\theta) = \varphi(\theta)
  \quad (\theta \in [-h, 0]).$$

## Main declarations

All declarations reside in `Papers.arxiv_2604_10265`:

* Delayed argument:
  * `sddDelayedArg`, `sddDelayedArg_def`, `sddDelayedArg_apply`,
    `sddDelayedArg_zero`, `sddDelayedArg_const`, `continuousOn_sddDelayedArg`,
    `mapsTo_sddDelayedArg_Icc`.
* Autonomous state-dependent delay Cauchy problems:
  * Finite horizon $[-h, T]$: `IsSDDSolOn`, `isSDDSolOn_def`, `isSDDSolOn_iff`,
    `IsSDDSolOn.eqOn_history`, `IsSDDSolOn.continuousOn`,
    `IsSDDSolOn.mapsTo_domain`, `IsSDDSolOn.mapsTo_delayedArg`,
    `IsSDDSolOn.hasDerivWithinAt_Ici`, `IsSDDSolOn.apply_zero`,
    `IsSDDSolOn.delayedArg_zero`, `IsSDDSolOn.delayedArg_zero_mem_Icc`,
    `IsSDDSolOn.of_mapsTo_Icc`, `IsSDDSolOn.mono`, `IsSDDSolOn.congr`.
  * Infinite forward horizon $[-h, +\infty)$: `IsSDDSolIci`, `isSDDSolIci_def`,
    `isSDDSolIci_iff`, `IsSDDSolIci.eqOn_history`, `IsSDDSolIci.continuousOn`,
    `IsSDDSolIci.mapsTo_domain`, `IsSDDSolIci.mapsTo_delayedArg`,
    `IsSDDSolIci.hasDerivWithinAt_Ici`, `IsSDDSolIci.isSDDSolOn`.
  * Simplified autonomous equation $\dot{x}(t) = f(x(t - g(x(t))))$: `IsSimpleSDDSolOn`,
    `isSimpleSDDSolOn_def`, `isSimpleSDDSolOn_iff`, `IsSimpleSDDSolIci`,
    `isSimpleSDDSolIci_def`, `isSimpleSDDSolIci_iff`.
* Regularity and equivalent formulations:
  * `IsSDDSolOn.continuousOn_rhs`, `IsSDDSolOn.hasDerivWithinAt_Icc`,
    `isSDDSolOn_iff_hasDerivWithinAt_Icc`, `IsSDDSolOn.hasDerivAt_Ioo`,
    `IsSDDSolOn.contDiffOn_Ioo`, `IsSDDSolOn.contDiffOn_delayedArg_Ioo`,
    `IsSDDSolOn.exists_lipschitzOnWith`, `isSDDSolOn_iff_integral`.
* Delay-argument color classification:
  * `IsYellowDelayOn`, `IsBlueDelayOn`, `IsRedDelayOn`, unfolding and monotonicity
    lemmas, `IsRedDelayOn.eq_of_mem`, `IsRedDelayOn.eq_neg_apply_zero`, mutual
    exclusivity on nontrivial intervals (`IsYellowDelayOn.not_isBlueDelayOn`,
    `IsYellowDelayOn.not_isRedDelayOn`, `IsBlueDelayOn.not_isRedDelayOn`),
    `isYellowDelayOn_const_delay`, `isYellowDelayOn_zero_delay`.
* Extended $(t, s, x)$ graphs and invariant surfaces:
  * `sddExtendedGraph`, `sddExtendedGraph_def`, `sddExtendedGraph_apply`,
    `neg_add_sddDelayedArg_add`, `sddExtendedGraph_mem_surface`,
    `IsSDDSolOn.sddExtendedGraph_mem_surface`,
    `IsSimpleSDDSolOn.sddExtendedGraph_mem_surface`,
    `neg_add_sddDelayedArg_add_of_affineOn`, `sddExtendedGraph_mem_plane_of_affineOn`.

## Source correspondence

- Source preprint: `20260330_Rezounenko_SDD-nonuniq_5-preprint.tex`
  (`arXiv:2604.10265v1`).
- Section 1 (`\label{sdd-winst-E}`, and the
  $C^1$ regularity discussion on line 204): `IsSDDSolOn`, `IsSDDSolIci`,
  `IsSimpleSDDSolOn`, `IsSimpleSDDSolIci`, `IsSDDSolOn.contDiffOn_Ioo`,
  `IsSDDSolOn.contDiffOn_delayedArg_Ioo`, `isSDDSolOn_iff_integral`.
- Section 2.3: `sddDelayedArg`, `continuousOn_sddDelayedArg`,
  `mapsTo_sddDelayedArg_Icc`.
- Section 2.4 (`\label{colors-const-delay}`, lines 478–500): `IsYellowDelayOn`,
  `IsBlueDelayOn`, `IsRedDelayOn`, `isYellowDelayOn_const_delay`,
  `isYellowDelayOn_zero_delay`.
- Section 2.6 (`\label{AR-2026-sdd-graph}`, lines 632–657): `sddExtendedGraph`,
  `sddExtendedGraph_mem_surface`, `IsSimpleSDDSolOn.sddExtendedGraph_mem_surface`,
  `sddExtendedGraph_mem_plane_of_affineOn`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ContDiff NNReal Topology

namespace Papers.arxiv_2604_10265

section DelayedArg

/-- The state-dependent delayed time argument $s(t) = t - g(x(t))$ associated with delay
functional $g \colon E \to \mathbb{R}$ and trajectory $x \colon \mathbb{R} \to E$. -/
def sddDelayedArg {E : Type*} (g : E → ℝ) (x : ℝ → E) (t : ℝ) : ℝ :=
  t - g (x t)

/-- Function-level definitional unfolding of `sddDelayedArg`. -/
lemma sddDelayedArg_def {E : Type*} (g : E → ℝ) (x : ℝ → E) :
    sddDelayedArg g x = fun t ↦ t - g (x t) := rfl

/-- Pointwise evaluation of the delayed argument: $s(t) = t - g(x(t))$. -/
@[simp, grind =]
lemma sddDelayedArg_apply {E : Type*} (g : E → ℝ) (x : ℝ → E) (t : ℝ) :
    sddDelayedArg g x t = t - g (x t) := rfl

/-- For the identically zero delay functional $g = 0$, the delayed argument is the identity map. -/
@[simp, grind =]
lemma sddDelayedArg_zero {E : Type*} (x : ℝ → E) :
    sddDelayedArg (0 : E → ℝ) x = id := by
  ext t
  simp

/-- For a constant delay functional $g(\cdot) = r$, the delayed argument is $t \mapsto t - r$. -/
@[simp, grind =]
lemma sddDelayedArg_const {E : Type*} (r : ℝ) (x : ℝ → E) :
    sddDelayedArg (Function.const E r) x = fun t ↦ t - r := rfl

/-- If $x$ is continuous on $I$ with values in $D$ and $g$ is continuous on $D$, then the delayed
argument $t \mapsto t - g(x(t))$ is continuous on $I$. -/
theorem continuousOn_sddDelayedArg {E : Type*} [TopologicalSpace E] {g : E → ℝ} {x : ℝ → E}
    {I : Set ℝ} {D : Set E} (hx : ContinuousOn x I) (hg : ContinuousOn g D)
    (hmaps : MapsTo x I D) : ContinuousOn (sddDelayedArg g x) I :=
  continuousOn_id.sub (hg.comp hx hmaps)

/-- If $x$ maps $[0, T]$ into $D$ and $g$ maps $D$ into $[0, h]$, then the delayed argument
$t \mapsto t - g(x(t))$ maps $[0, T]$ into $[-h, T]$. -/
theorem mapsTo_sddDelayedArg_Icc {E : Type*} {g : E → ℝ} {x : ℝ → E} {D : Set E} {h T : ℝ}
    (hx : MapsTo x (Icc 0 T) D) (hg : MapsTo g D (Icc 0 h)) :
    MapsTo (sddDelayedArg g x) (Icc 0 T) (Icc (-h) T) := fun _ ht ↦ by
  have hgt := hg (hx ht)
  simp only [mem_Icc, sddDelayedArg_apply] at ht hgt ⊢
  exact ⟨by linarith [ht.1, hgt.2], by linarith [ht.2, hgt.1]⟩

end DelayedArg

section CauchyProblem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve $x \colon \mathbb{R} \to E$ is a continuous solution on $[-h, T]$ of the autonomous
state-dependent delay Cauchy problem $\dot{x}(t) = F(x(t), x(t - g(x(t))))$ with initial history
$\varphi$ on $[-h, 0]$ and state domain $D \subseteq E$ if $x = \varphi$ on $[-h, 0]$, $x$ is
continuous on $[-h, T]$ with values in $D$, the delayed argument maps $[0, T]$ into $[-h, T]$, and
$x$ has right-hand derivative $F(x(t), x(t - g(x(t))))$ for every $t \in [0, T)$. -/
def IsSDDSolOn (D : Set E) (F : E → E → E) (g : E → ℝ) (h : ℝ) (φ : ℝ → E)
    (T : ℝ) (x : ℝ → E) : Prop :=
  EqOn x φ (Icc (-h) 0) ∧
    ContinuousOn x (Icc (-h) T) ∧
    MapsTo x (Icc (-h) T) D ∧
    MapsTo (sddDelayedArg g x) (Icc 0 T) (Icc (-h) T) ∧
    ∀ t ∈ Ico 0 T, HasDerivWithinAt x (F (x t) (x (sddDelayedArg g x t))) (Ici t) t

/-- Definitional unfolding of `IsSDDSolOn`. -/
lemma isSDDSolOn_def (D : Set E) (F : E → E → E) (g : E → ℝ) (h : ℝ) (φ : ℝ → E)
    (T : ℝ) (x : ℝ → E) :
    IsSDDSolOn D F g h φ T x =
      (EqOn x φ (Icc (-h) 0) ∧
        ContinuousOn x (Icc (-h) T) ∧
        MapsTo x (Icc (-h) T) D ∧
        MapsTo (sddDelayedArg g x) (Icc 0 T) (Icc (-h) T) ∧
        ∀ t ∈ Ico 0 T, HasDerivWithinAt x (F (x t) (x (sddDelayedArg g x t))) (Ici t) t) := rfl

/-- Logical characterization of `IsSDDSolOn`. -/
@[grind =]
lemma isSDDSolOn_iff (D : Set E) (F : E → E → E) (g : E → ℝ) (h : ℝ) (φ : ℝ → E)
    (T : ℝ) (x : ℝ → E) :
    IsSDDSolOn D F g h φ T x ↔
      EqOn x φ (Icc (-h) 0) ∧
        ContinuousOn x (Icc (-h) T) ∧
        MapsTo x (Icc (-h) T) D ∧
        MapsTo (sddDelayedArg g x) (Icc 0 T) (Icc (-h) T) ∧
        ∀ t ∈ Ico 0 T, HasDerivWithinAt x (F (x t) (x (sddDelayedArg g x t))) (Ici t) t :=
  Iff.rfl

/-- Agreement of an SDD solution with the initial history $\varphi$ on $[-h, 0]$. -/
lemma IsSDDSolOn.eqOn_history {D : Set E} {F : E → E → E} {g : E → ℝ} {h : ℝ} {φ : ℝ → E}
    {T : ℝ} {x : ℝ → E} (hx : IsSDDSolOn D F g h φ T x) :
    EqOn x φ (Icc (-h) 0) := hx.1

/-- Continuity of an SDD solution on $[-h, T]$. -/
lemma IsSDDSolOn.continuousOn {D : Set E} {F : E → E → E} {g : E → ℝ} {h : ℝ} {φ : ℝ → E}
    {T : ℝ} {x : ℝ → E} (hx : IsSDDSolOn D F g h φ T x) :
    ContinuousOn x (Icc (-h) T) := hx.2.1

/-- Domain invariance of an SDD solution on $[-h, T]$. -/
lemma IsSDDSolOn.mapsTo_domain {D : Set E} {F : E → E → E} {g : E → ℝ} {h : ℝ} {φ : ℝ → E}
    {T : ℝ} {x : ℝ → E} (hx : IsSDDSolOn D F g h φ T x) :
    MapsTo x (Icc (-h) T) D := hx.2.2.1

/-- The delayed argument of an SDD solution maps $[0, T]$ into $[-h, T]$. -/
lemma IsSDDSolOn.mapsTo_delayedArg {D : Set E} {F : E → E → E} {g : E → ℝ} {h : ℝ} {φ : ℝ → E}
    {T : ℝ} {x : ℝ → E} (hx : IsSDDSolOn D F g h φ T x) :
    MapsTo (sddDelayedArg g x) (Icc 0 T) (Icc (-h) T) := hx.2.2.2.1

/-- Right-hand derivative condition of an SDD solution on $[0, T)$. -/
lemma IsSDDSolOn.hasDerivWithinAt_Ici {D : Set E} {F : E → E → E} {g : E → ℝ} {h : ℝ}
    {φ : ℝ → E} {T : ℝ} {x : ℝ → E} (hx : IsSDDSolOn D F g h φ T x) :
    ∀ t ∈ Ico 0 T, HasDerivWithinAt x (F (x t) (x (sddDelayedArg g x t))) (Ici t) t :=
  hx.2.2.2.2

/-- At $t = 0$, an SDD solution with $h \ge 0$ satisfies $x(0) = \varphi(0)$. -/
lemma IsSDDSolOn.apply_zero {D : Set E} {F : E → E → E} {g : E → ℝ} {h : ℝ} {φ : ℝ → E}
    {T : ℝ} {x : ℝ → E} (hx : IsSDDSolOn D F g h φ T x) (hh : 0 ≤ h) :
    x 0 = φ 0 :=
  hx.eqOn_history ⟨neg_nonpos.mpr hh, le_rfl⟩

/-- At $t = 0$, the delayed argument of an SDD solution with $h \ge 0$ equals $-g(\varphi(0))$. -/
lemma IsSDDSolOn.delayedArg_zero {D : Set E} {F : E → E → E} {g : E → ℝ} {h : ℝ} {φ : ℝ → E}
    {T : ℝ} {x : ℝ → E} (hx : IsSDDSolOn D F g h φ T x) (hh : 0 ≤ h) :
    sddDelayedArg g x 0 = -g (φ 0) := by
  simp [hx.apply_zero hh]

/-- At $t = 0$, the delayed argument of an SDD solution with $T \ge 0$ lies in $[-h, T]$. -/
lemma IsSDDSolOn.delayedArg_zero_mem_Icc {D : Set E} {F : E → E → E} {g : E → ℝ} {h : ℝ}
    {φ : ℝ → E} {T : ℝ} {x : ℝ → E} (hx : IsSDDSolOn D F g h φ T x) (hT : 0 ≤ T) :
    sddDelayedArg g x 0 ∈ Icc (-h) T :=
  hx.mapsTo_delayedArg ⟨le_rfl, hT⟩

/-- Constructor for `IsSDDSolOn` when the delay functional $g$ maps $D$ into $[0, h]$ with
$h \ge 0$, automatically discharging `MapsTo (sddDelayedArg g x) (Icc 0 T) (Icc (-h) T)`. -/
theorem IsSDDSolOn.of_mapsTo_Icc {D : Set E} {F : E → E → E} {g : E → ℝ} {h : ℝ} {φ : ℝ → E}
    {T : ℝ} {x : ℝ → E} (hh : 0 ≤ h) (hg : MapsTo g D (Icc 0 h))
    (heq : EqOn x φ (Icc (-h) 0)) (hcont : ContinuousOn x (Icc (-h) T))
    (hdom : MapsTo x (Icc (-h) T) D)
    (hderiv : ∀ t ∈ Ico 0 T, HasDerivWithinAt x (F (x t) (x (sddDelayedArg g x t))) (Ici t) t) :
    IsSDDSolOn D F g h φ T x :=
  ⟨heq, hcont, hdom,
    mapsTo_sddDelayedArg_Icc (hdom.mono (Icc_subset_Icc_left (neg_nonpos.mpr hh)) Subset.rfl) hg,
    hderiv⟩

/-- Restriction of an SDD solution from $[-h, T_2]$ to $[-h, T_1]$ when $T_1 \le T_2$ and the delay
$g(x(t))$ is nonnegative on $[0, T_1]$. -/
theorem IsSDDSolOn.mono {D : Set E} {F : E → E → E} {g : E → ℝ} {h : ℝ} {φ : ℝ → E}
    {T₁ T₂ : ℝ} {x : ℝ → E} (hx : IsSDDSolOn D F g h φ T₂ x) (hT : T₁ ≤ T₂)
    (hg : ∀ t ∈ Icc 0 T₁, 0 ≤ g (x t)) :
    IsSDDSolOn D F g h φ T₁ x := by
  refine ⟨hx.eqOn_history, hx.continuousOn.mono (Icc_subset_Icc_right hT),
    hx.mapsTo_domain.mono (Icc_subset_Icc_right hT) Subset.rfl, fun t ht ↦ ?_,
    fun t ht ↦ hx.hasDerivWithinAt_Ici t ⟨ht.1, ht.2.trans_le hT⟩⟩
  refine ⟨(hx.mapsTo_delayedArg ⟨ht.1, ht.2.trans hT⟩).1, ?_⟩
  have hgt := hg t ht
  simp only [sddDelayedArg_apply]
  linarith [ht.2]

/-- Congruence of `IsSDDSolOn` under pointwise equality on $[-h, T]$ when $h \ge 0$ and
$T \ge 0$. -/
theorem IsSDDSolOn.congr {D : Set E} {F : E → E → E} {g : E → ℝ} {h : ℝ} {φ : ℝ → E}
    {T : ℝ} {x y : ℝ → E} (hx : IsSDDSolOn D F g h φ T x) (hh : 0 ≤ h) (hT : 0 ≤ T)
    (heq : EqOn x y (Icc (-h) T)) :
    IsSDDSolOn D F g h φ T y := by
  have hh0 : -h ≤ 0 := neg_nonpos.mpr hh
  have hdel_eq : EqOn (sddDelayedArg g x) (sddDelayedArg g y) (Icc 0 T) := fun t ht ↦ by
    simp only [sddDelayedArg_apply, heq ⟨hh0.trans ht.1, ht.2⟩]
  refine ⟨(heq.symm.mono (Icc_subset_Icc_right hT)).trans hx.eqOn_history,
    hx.continuousOn.congr heq.symm, hx.mapsTo_domain.congr heq,
    hx.mapsTo_delayedArg.congr hdel_eq, fun t ht ↦ ?_⟩
  have ht_mem : t ∈ Icc (-h) T := ⟨hh0.trans ht.1, ht.2.le⟩
  have ht0 : t ∈ Icc 0 T := ⟨ht.1, ht.2.le⟩
  have hs_mem : sddDelayedArg g x t ∈ Icc (-h) T := hx.mapsTo_delayedArg ht0
  have hrhs : F (x t) (x (sddDelayedArg g x t)) = F (y t) (y (sddDelayedArg g y t)) := by
    rw [heq ht_mem, ← hdel_eq ht0, heq hs_mem]
  rw [← hrhs]
  exact (hx.hasDerivWithinAt_Ici t ht).congr_of_eventuallyEq
    (eventuallyEq_of_mem (Icc_mem_nhdsGE_of_mem ⟨hh0.trans ht.1, ht.2⟩) heq.symm)
    (heq ht_mem).symm

/-- A curve $x \colon \mathbb{R} \to E$ is a global forward continuous solution on $[-h, +\infty)$
of the autonomous state-dependent delay Cauchy problem $\dot{x}(t) = F(x(t), x(t - g(x(t))))$ with
initial history $\varphi$ on $[-h, 0]$ and state domain $D \subseteq E$. -/
def IsSDDSolIci (D : Set E) (F : E → E → E) (g : E → ℝ) (h : ℝ) (φ : ℝ → E)
    (x : ℝ → E) : Prop :=
  EqOn x φ (Icc (-h) 0) ∧
    ContinuousOn x (Ici (-h)) ∧
    MapsTo x (Ici (-h)) D ∧
    MapsTo (sddDelayedArg g x) (Ici 0) (Ici (-h)) ∧
    ∀ t ∈ Ici 0, HasDerivWithinAt x (F (x t) (x (sddDelayedArg g x t))) (Ici t) t

/-- Definitional unfolding of `IsSDDSolIci`. -/
lemma isSDDSolIci_def (D : Set E) (F : E → E → E) (g : E → ℝ) (h : ℝ) (φ : ℝ → E)
    (x : ℝ → E) :
    IsSDDSolIci D F g h φ x =
      (EqOn x φ (Icc (-h) 0) ∧
        ContinuousOn x (Ici (-h)) ∧
        MapsTo x (Ici (-h)) D ∧
        MapsTo (sddDelayedArg g x) (Ici 0) (Ici (-h)) ∧
        ∀ t ∈ Ici 0, HasDerivWithinAt x (F (x t) (x (sddDelayedArg g x t))) (Ici t) t) := rfl

/-- Logical characterization of `IsSDDSolIci`. -/
@[grind =]
lemma isSDDSolIci_iff (D : Set E) (F : E → E → E) (g : E → ℝ) (h : ℝ) (φ : ℝ → E)
    (x : ℝ → E) :
    IsSDDSolIci D F g h φ x ↔
      EqOn x φ (Icc (-h) 0) ∧
        ContinuousOn x (Ici (-h)) ∧
        MapsTo x (Ici (-h)) D ∧
        MapsTo (sddDelayedArg g x) (Ici 0) (Ici (-h)) ∧
        ∀ t ∈ Ici 0, HasDerivWithinAt x (F (x t) (x (sddDelayedArg g x t))) (Ici t) t :=
  Iff.rfl

/-- Agreement of a global forward SDD solution with the initial history $\varphi$ on $[-h, 0]$. -/
lemma IsSDDSolIci.eqOn_history {D : Set E} {F : E → E → E} {g : E → ℝ} {h : ℝ} {φ x : ℝ → E}
    (hx : IsSDDSolIci D F g h φ x) :
    EqOn x φ (Icc (-h) 0) := hx.1

/-- Continuity of a global forward SDD solution on $[-h, +\infty)$. -/
lemma IsSDDSolIci.continuousOn {D : Set E} {F : E → E → E} {g : E → ℝ} {h : ℝ} {φ x : ℝ → E}
    (hx : IsSDDSolIci D F g h φ x) :
    ContinuousOn x (Ici (-h)) := hx.2.1

/-- Domain invariance of a global forward SDD solution on $[-h, +\infty)$. -/
lemma IsSDDSolIci.mapsTo_domain {D : Set E} {F : E → E → E} {g : E → ℝ} {h : ℝ} {φ x : ℝ → E}
    (hx : IsSDDSolIci D F g h φ x) :
    MapsTo x (Ici (-h)) D := hx.2.2.1

/-- Delayed-argument invariance of a global forward SDD solution on $[0, +\infty)$. -/
lemma IsSDDSolIci.mapsTo_delayedArg {D : Set E} {F : E → E → E} {g : E → ℝ} {h : ℝ}
    {φ x : ℝ → E} (hx : IsSDDSolIci D F g h φ x) :
    MapsTo (sddDelayedArg g x) (Ici 0) (Ici (-h)) := hx.2.2.2.1

/-- Right-hand derivative condition of a global forward SDD solution on $[0, +\infty)$. -/
lemma IsSDDSolIci.hasDerivWithinAt_Ici {D : Set E} {F : E → E → E} {g : E → ℝ} {h : ℝ}
    {φ x : ℝ → E} (hx : IsSDDSolIci D F g h φ x) :
    ∀ t ∈ Ici 0, HasDerivWithinAt x (F (x t) (x (sddDelayedArg g x t))) (Ici t) t :=
  hx.2.2.2.2

/-- Any global forward SDD solution on $[-h, +\infty)$ with $h \ge 0$ and nonnegative delay on $D$
restricts to a finite-horizon solution on $[-h, T]$ for every $T \in \mathbb{R}$. -/
theorem IsSDDSolIci.isSDDSolOn {D : Set E} {F : E → E → E} {g : E → ℝ} {h : ℝ} {φ x : ℝ → E}
    (hx : IsSDDSolIci D F g h φ x) (hh : 0 ≤ h) (hg : ∀ z ∈ D, 0 ≤ g z) (T : ℝ) :
    IsSDDSolOn D F g h φ T x := by
  refine ⟨hx.eqOn_history, hx.continuousOn.mono Icc_subset_Ici_self,
    hx.mapsTo_domain.mono Icc_subset_Ici_self Subset.rfl, fun t ht ↦ ?_,
    fun t ht ↦ hx.hasDerivWithinAt_Ici t ht.1⟩
  refine ⟨hx.mapsTo_delayedArg ht.1, ?_⟩
  have hxt : x t ∈ D := hx.mapsTo_domain ((neg_nonpos.mpr hh).trans ht.1)
  have hgt : 0 ≤ g (x t) := hg (x t) hxt
  simp only [sddDelayedArg_apply]
  linarith [ht.2]

/-- A curve $x \colon \mathbb{R} \to E$ is a continuous solution on $[-h, T]$ of the simplified
autonomous state-dependent delay Cauchy problem $\dot{x}(t) = f(x(t - g(x(t))))$ with initial
history $\varphi$ on $[-h, 0]$ and state domain $D \subseteq E$. -/
def IsSimpleSDDSolOn (D : Set E) (f : E → E) (g : E → ℝ) (h : ℝ) (φ : ℝ → E)
    (T : ℝ) (x : ℝ → E) : Prop :=
  IsSDDSolOn D (fun _ y ↦ f y) g h φ T x

/-- Definitional unfolding of `IsSimpleSDDSolOn`. -/
lemma isSimpleSDDSolOn_def (D : Set E) (f : E → E) (g : E → ℝ) (h : ℝ) (φ : ℝ → E)
    (T : ℝ) (x : ℝ → E) :
    IsSimpleSDDSolOn D f g h φ T x = IsSDDSolOn D (fun _ y ↦ f y) g h φ T x := rfl

/-- Characterization of `IsSimpleSDDSolOn` in terms of `IsSDDSolOn`. -/
@[simp, grind =]
lemma isSimpleSDDSolOn_iff (D : Set E) (f : E → E) (g : E → ℝ) (h : ℝ) (φ : ℝ → E)
    (T : ℝ) (x : ℝ → E) :
    IsSimpleSDDSolOn D f g h φ T x ↔ IsSDDSolOn D (fun _ y ↦ f y) g h φ T x := Iff.rfl

/-- A curve $x \colon \mathbb{R} \to E$ is a global forward continuous solution on $[-h, +\infty)$
of the simplified autonomous state-dependent delay Cauchy problem
$\dot{x}(t) = f(x(t - g(x(t))))$ with initial history $\varphi$ on $[-h, 0]$ and state domain
$D \subseteq E$. -/
def IsSimpleSDDSolIci (D : Set E) (f : E → E) (g : E → ℝ) (h : ℝ) (φ : ℝ → E)
    (x : ℝ → E) : Prop :=
  IsSDDSolIci D (fun _ y ↦ f y) g h φ x

/-- Definitional unfolding of `IsSimpleSDDSolIci`. -/
lemma isSimpleSDDSolIci_def (D : Set E) (f : E → E) (g : E → ℝ) (h : ℝ) (φ : ℝ → E)
    (x : ℝ → E) :
    IsSimpleSDDSolIci D f g h φ x = IsSDDSolIci D (fun _ y ↦ f y) g h φ x := rfl

/-- Characterization of `IsSimpleSDDSolIci` in terms of `IsSDDSolIci`. -/
@[simp, grind =]
lemma isSimpleSDDSolIci_iff (D : Set E) (f : E → E) (g : E → ℝ) (h : ℝ) (φ : ℝ → E)
    (x : ℝ → E) :
    IsSimpleSDDSolIci D f g h φ x ↔ IsSDDSolIci D (fun _ y ↦ f y) g h φ x := Iff.rfl

end CauchyProblem

section Regularity

private lemma continuousOn_sddRHS {E : Type*} [TopologicalSpace E] {D : Set E}
    {F : E → E → E} {g : E → ℝ} {h T : ℝ} {x : ℝ → E}
    (hh : 0 ≤ h) (hx : ContinuousOn x (Icc (-h) T)) (hdom : MapsTo x (Icc (-h) T) D)
    (hdel : MapsTo (sddDelayedArg g x) (Icc 0 T) (Icc (-h) T))
    (hF : ContinuousOn (Function.uncurry F) (D ×ˢ D)) (hg : ContinuousOn g D) :
    ContinuousOn (fun t ↦ F (x t) (x (sddDelayedArg g x t))) (Icc 0 T) := by
  have hsub : Icc 0 T ⊆ Icc (-h) T := Icc_subset_Icc_left (neg_nonpos.mpr hh)
  have hx0 : ContinuousOn x (Icc 0 T) := hx.mono hsub
  have hdom0 : MapsTo x (Icc 0 T) D := hdom.mono hsub Subset.rfl
  have hs_cont : ContinuousOn (sddDelayedArg g x) (Icc 0 T) :=
    continuousOn_sddDelayedArg hx0 hg hdom0
  have hxs_cont : ContinuousOn (fun t ↦ x (sddDelayedArg g x t)) (Icc 0 T) :=
    hx.comp hs_cont hdel
  have hxs_dom : MapsTo (fun t ↦ x (sddDelayedArg g x t)) (Icc 0 T) D :=
    hdom.comp hdel
  exact hF.comp (hx0.prodMk hxs_cont) (hdom0.prodMk hxs_dom)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If $F$ is continuous on $D \times D$ and $g$ is continuous on $D$, then for any SDD solution
$x$ on $[-h, T]$ with $h \ge 0$, the composite right-hand side
$t \mapsto F(x(t), x(t - g(x(t))))$ is continuous on $[0, T]$. -/
theorem IsSDDSolOn.continuousOn_rhs {D : Set E} {F : E → E → E} {g : E → ℝ} {h : ℝ}
    {φ : ℝ → E} {T : ℝ} {x : ℝ → E} (hx : IsSDDSolOn D F g h φ T x) (hh : 0 ≤ h)
    (hF : ContinuousOn (Function.uncurry F) (D ×ˢ D)) (hg : ContinuousOn g D) :
    ContinuousOn (fun t ↦ F (x t) (x (sddDelayedArg g x t))) (Icc 0 T) :=
  continuousOn_sddRHS hh hx.continuousOn hx.mapsTo_domain hx.mapsTo_delayedArg hF hg

/-- A continuous curve on $[a, b]$ whose right-hand derivative on $[a, b)$ agrees with a
continuous vector-valued function $v$ on $[a, b]$ has two-sided derivative $v(t)$ within $[a, b]$
at every point $t \in [a, b]$. -/
private lemma hasDerivWithinAt_Icc_of_hasDeriv_right {a b : ℝ} {f v : ℝ → E}
    (hf : ContinuousOn f (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hright : ∀ t ∈ Ico a b, HasDerivWithinAt f (v t) (Ici t) t) :
    ∀ t₀ ∈ Icc a b, HasDerivWithinAt f (v t₀) (Icc a b) t₀ := by
  intro t₀ ht₀
  have hunion : Icc a b = Icc a t₀ ∪ Icc t₀ b := (Icc_union_Icc_eq_Icc ht₀.1 ht₀.2).symm
  rw [hunion]
  refine HasDerivWithinAt.union ?_ ?_
  · rcases eq_or_lt_of_le ht₀.1 with rfl | hat₀
    · rw [Icc_self, ← hasDerivWithinAt_sdiff_singleton, sdiff_self, hasDerivWithinAt_iff_isLittleO]
      simp
    · rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro c hc
      obtain ⟨δ, hδ, hvδ⟩ := Metric.continuousWithinAt_iff.mp (hv t₀ ht₀) c hc
      filter_upwards [mem_nhdsWithin_iff.mpr ⟨δ, hδ, fun y hy ↦ hy⟩] with y ⟨hy_dist, hy_mem⟩
      have hsub : Icc y t₀ ⊆ Icc a b := Icc_subset_Icc hy_mem.1 ht₀.2
      let w : ℝ → E := fun u ↦ f u - u • v t₀
      have hw_cont : ContinuousOn w (Icc y t₀) :=
        (hf.mono hsub).sub (continuousOn_id.smul continuousOn_const)
      have hw_deriv : ∀ u ∈ Ico y t₀, HasDerivWithinAt w (v u - v t₀) (Ici u) u := by
        intro u hu
        have hu_ab : u ∈ Ico a b := ⟨hy_mem.1.trans hu.1, hu.2.trans_le ht₀.2⟩
        simpa [w, one_smul] using
          (hright u hu_ab).fun_sub ((hasDerivWithinAt_id u (Ici u)).smul_const (v t₀))
      have hw_bound : ∀ u ∈ Ico y t₀, ‖v u - v t₀‖ ≤ c := by
        intro u hu
        have hu_ab : u ∈ Icc a b := ⟨hy_mem.1.trans hu.1, hu.2.le.trans ht₀.2⟩
        have hdist_u : dist u t₀ < δ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hu.2), neg_sub]
          rw [mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hy_mem.2), neg_sub] at hy_dist
          linarith [hu.1]
        rw [← dist_eq_norm]
        exact (hvδ hu_ab hdist_u).le
      have hmvt := norm_image_sub_le_of_norm_deriv_right_le_segment hw_cont hw_deriv hw_bound
        t₀ ⟨hy_mem.2, le_rfl⟩
      have heq_norm : ‖f y - f t₀ - (y - t₀) • v t₀‖ = ‖w t₀ - w y‖ := by
        rw [← norm_neg]
        congr 1
        simp only [w, sub_smul]
        abel
      have heq_t : t₀ - y = ‖y - t₀‖ := by
        rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hy_mem.2), neg_sub]
      rw [heq_norm, ← heq_t]
      exact hmvt
  · rcases eq_or_lt_of_le ht₀.2 with rfl | ht₀b
    · rw [Icc_self, ← hasDerivWithinAt_sdiff_singleton, sdiff_self, hasDerivWithinAt_iff_isLittleO]
      simp
    · exact (hright t₀ ⟨ht₀.1, ht₀b⟩).mono Icc_subset_Ici_self

/-- When $h \ge 0$, $F$ is continuous on $D \times D$, and $g$ is continuous on $D$, any SDD
solution $x$ on $[-h, T]$ has derivative $F(x(t), x(t - g(x(t))))$ within $[0, T]$ at every
$t \in [0, T]$. -/
theorem IsSDDSolOn.hasDerivWithinAt_Icc {D : Set E} {F : E → E → E} {g : E → ℝ} {h : ℝ}
    {φ : ℝ → E} {T : ℝ} {x : ℝ → E} (hx : IsSDDSolOn D F g h φ T x) (hh : 0 ≤ h)
    (hF : ContinuousOn (Function.uncurry F) (D ×ˢ D)) (hg : ContinuousOn g D) :
    ∀ t ∈ Icc 0 T, HasDerivWithinAt x (F (x t) (x (sddDelayedArg g x t))) (Icc 0 T) t :=
  hasDerivWithinAt_Icc_of_hasDeriv_right
    (hx.continuousOn.mono (Icc_subset_Icc_left (neg_nonpos.mpr hh)))
    (hx.continuousOn_rhs hh hF hg) hx.hasDerivWithinAt_Ici

/-- When $h \ge 0$, $F$ is continuous on $D \times D$, and $g$ is continuous on $D$, the
right-hand derivative formulation `IsSDDSolOn` is equivalent to having derivative
$F(x(t), x(t - g(x(t))))$ within $[0, T]$ at every $t \in [0, T]$. -/
theorem isSDDSolOn_iff_hasDerivWithinAt_Icc {D : Set E} {F : E → E → E} {g : E → ℝ} {h : ℝ}
    {φ : ℝ → E} {T : ℝ} {x : ℝ → E} (hh : 0 ≤ h)
    (hF : ContinuousOn (Function.uncurry F) (D ×ˢ D)) (hg : ContinuousOn g D) :
    IsSDDSolOn D F g h φ T x ↔
      EqOn x φ (Icc (-h) 0) ∧
        ContinuousOn x (Icc (-h) T) ∧
        MapsTo x (Icc (-h) T) D ∧
        MapsTo (sddDelayedArg g x) (Icc 0 T) (Icc (-h) T) ∧
        ∀ t ∈ Icc 0 T, HasDerivWithinAt x (F (x t) (x (sddDelayedArg g x t))) (Icc 0 T) t := by
  refine ⟨fun hx ↦ ⟨hx.eqOn_history, hx.continuousOn, hx.mapsTo_domain, hx.mapsTo_delayedArg,
    hx.hasDerivWithinAt_Icc hh hF hg⟩, fun ⟨heq, hcont, hdom, hdel, hderiv⟩ ↦
    ⟨heq, hcont, hdom, hdel, fun t ht ↦ ?_⟩⟩
  exact (hderiv t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)

/-- When $h \ge 0$, $F$ is continuous on $D \times D$, and $g$ is continuous on $D$, any SDD
solution $x$ on $[-h, T]$ has two-sided derivative $F(x(t), x(t - g(x(t))))$ at every interior
point $t \in (0, T)$. -/
theorem IsSDDSolOn.hasDerivAt_Ioo {D : Set E} {F : E → E → E} {g : E → ℝ} {h : ℝ} {φ : ℝ → E}
    {T : ℝ} {x : ℝ → E} (hx : IsSDDSolOn D F g h φ T x) (hh : 0 ≤ h)
    (hF : ContinuousOn (Function.uncurry F) (D ×ˢ D)) (hg : ContinuousOn g D) :
    ∀ t ∈ Ioo 0 T, HasDerivAt x (F (x t) (x (sddDelayedArg g x t))) t := fun t ht ↦
  (hx.hasDerivWithinAt_Icc hh hF hg t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- When $h \ge 0$, $F$ is continuous on $D \times D$, and $g$ is continuous on $D$, any SDD
solution $x$ on $[-h, T]$ is continuously differentiable ($C^1$) on $(0, T)$. -/
theorem IsSDDSolOn.contDiffOn_Ioo {D : Set E} {F : E → E → E} {g : E → ℝ} {h : ℝ} {φ : ℝ → E}
    {T : ℝ} {x : ℝ → E} (hx : IsSDDSolOn D F g h φ T x) (hh : 0 ≤ h)
    (hF : ContinuousOn (Function.uncurry F) (D ×ˢ D)) (hg : ContinuousOn g D) :
    ContDiffOn ℝ 1 x (Ioo 0 T) := by
  rw [contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn]
  refine ⟨fun t ht ↦ (hx.hasDerivAt_Ioo hh hF hg t ht).differentiableAt.differentiableWithinAt,
    ?_⟩
  refine ((hx.continuousOn_rhs hh hF hg).mono Ioo_subset_Icc_self).congr fun t ht ↦ ?_
  exact (hx.hasDerivAt_Ioo hh hF hg t ht).hasDerivWithinAt.derivWithin
    (isOpen_Ioo.uniqueDiffWithinAt ht)

/-- When $h \ge 0$, $F$ is continuous on $D \times D$, and $g$ is $C^1$ on $D$, the delayed
argument $s(t) = t - g(x(t))$ of any SDD solution $x$ on $[-h, T]$ is $C^1$ on $(0, T)$. -/
theorem IsSDDSolOn.contDiffOn_delayedArg_Ioo {D : Set E} {F : E → E → E} {g : E → ℝ} {h : ℝ}
    {φ : ℝ → E} {T : ℝ} {x : ℝ → E} (hx : IsSDDSolOn D F g h φ T x) (hh : 0 ≤ h)
    (hF : ContinuousOn (Function.uncurry F) (D ×ˢ D)) (hg : ContDiffOn ℝ 1 g D) :
    ContDiffOn ℝ 1 (sddDelayedArg g x) (Ioo 0 T) := by
  have hx_c1 : ContDiffOn ℝ 1 x (Ioo 0 T) := hx.contDiffOn_Ioo hh hF hg.continuousOn
  have hmaps : MapsTo x (Ioo 0 T) D :=
    hx.mapsTo_domain.mono
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left (neg_nonpos.mpr hh))) Subset.rfl
  rw [sddDelayedArg_def]
  exact (contDiffOn_id : ContDiffOn ℝ 1 (fun t : ℝ ↦ t) (Ioo 0 T)).sub (hg.comp hx_c1 hmaps)

/-- When $h \ge 0$, $F$ is continuous on $D \times D$, and $g$ is continuous on $D$, any SDD
solution $x$ on $[-h, T]$ is Lipschitz on $[0, T]$. -/
theorem IsSDDSolOn.exists_lipschitzOnWith {D : Set E} {F : E → E → E} {g : E → ℝ} {h : ℝ}
    {φ : ℝ → E} {T : ℝ} {x : ℝ → E} (hx : IsSDDSolOn D F g h φ T x) (hh : 0 ≤ h)
    (hF : ContinuousOn (Function.uncurry F) (D ×ˢ D)) (hg : ContinuousOn g D) :
    ∃ K : ℝ≥0, LipschitzOnWith K x (Icc 0 T) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hx.continuousOn_rhs hh hF hg)
  refine ⟨Real.toNNReal C, (convex_Icc 0 T).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (fun t ht ↦ hx.hasDerivWithinAt_Icc hh hF hg t ht) fun t ht ↦ ?_⟩
  exact NNReal.le_toNNReal_of_coe_le (hC t ht)

private lemma hasDerivWithinAt_integral_of_continuousOn_Icc [CompleteSpace E] {v : ℝ → E}
    {a b : ℝ} (hv : ContinuousOn v (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun u ↦ ∫ τ in a..u, v τ) (v t) (Icc a b) t := by
  have hint : IntervalIntegrable v volume a t :=
    (hv.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
  have : Fact (t ∈ Icc a b) := ⟨ht⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right hint
    (hv.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hv t ht)

/-- On a complete normed space, when $h \ge 0$, $F$ is continuous on $D \times D$, and $g$ is
continuous on $D$, a curve $x$ is an SDD solution on $[-h, T]$ if and only if it satisfies the
history, continuity, and domain conditions together with the Volterra integral equation
$x(t) = \varphi(0) + \int_0^t F(x(\tau), x(\tau - g(x(\tau))))\,\mathrm{d}\tau$ for all
$t \in [0, T]$. -/
theorem isSDDSolOn_iff_integral [CompleteSpace E] {D : Set E} {F : E → E → E} {g : E → ℝ}
    {h : ℝ} {φ : ℝ → E} {T : ℝ} {x : ℝ → E} (hh : 0 ≤ h)
    (hF : ContinuousOn (Function.uncurry F) (D ×ˢ D)) (hg : ContinuousOn g D) :
    IsSDDSolOn D F g h φ T x ↔
      EqOn x φ (Icc (-h) 0) ∧
        ContinuousOn x (Icc (-h) T) ∧
        MapsTo x (Icc (-h) T) D ∧
        MapsTo (sddDelayedArg g x) (Icc 0 T) (Icc (-h) T) ∧
        ∀ t ∈ Icc 0 T, x t = φ 0 + ∫ τ in 0..t, F (x τ) (x (sddDelayedArg g x τ)) := by
  refine ⟨fun hx ↦ ⟨hx.eqOn_history, hx.continuousOn, hx.mapsTo_domain, hx.mapsTo_delayedArg,
    fun t ht ↦ ?_⟩, fun ⟨heq, hcont, hdom, hdel, hint⟩ ↦ ⟨heq, hcont, hdom, hdel, fun t ht ↦ ?_⟩⟩
  · have hrhs := hx.continuousOn_rhs hh hF hg
    have hx_cont : ContinuousOn x (Icc 0 t) :=
      hx.continuousOn.mono (Icc_subset_Icc (neg_nonpos.mpr hh) ht.2)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 hx_cont
      (fun τ hτ ↦ (hx.hasDerivWithinAt_Ici τ ⟨hτ.1.le, hτ.2.trans_le ht.2⟩).mono
        Ioi_subset_Ici_self)
      (hrhs.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
    rw [hftc, hx.apply_zero hh]
    abel
  · have hrhs := continuousOn_sddRHS hh hcont hdom hdel hF hg
    have ht_mem : t ∈ Icc 0 T := ⟨ht.1, ht.2.le⟩
    have hd : HasDerivWithinAt (fun u ↦ φ 0 + ∫ τ in 0..u, F (x τ) (x (sddDelayedArg g x τ)))
        (F (x t) (x (sddDelayedArg g x t))) (Icc 0 T) t :=
      (hasDerivWithinAt_integral_of_continuousOn_Icc hrhs ht_mem).const_add (φ 0)
    exact (hd.congr (fun u hu ↦ hint u hu) (hint t ht_mem)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)

end Regularity

section Colors

/-- A trajectory $x$ is **yellow** on $I \subseteq \mathbb{R}$ with respect to $g$ if its delayed
argument $s(t) = t - g(x(t))$ is strictly increasing on $I$. -/
def IsYellowDelayOn {E : Type*} (g : E → ℝ) (x : ℝ → E) (I : Set ℝ) : Prop :=
  StrictMonoOn (sddDelayedArg g x) I

/-- Definitional unfolding of `IsYellowDelayOn`. -/
lemma isYellowDelayOn_def {E : Type*} (g : E → ℝ) (x : ℝ → E) (I : Set ℝ) :
    IsYellowDelayOn g x I = StrictMonoOn (sddDelayedArg g x) I := rfl

/-- Logical characterization of `IsYellowDelayOn`. -/
@[grind =]
lemma isYellowDelayOn_iff {E : Type*} (g : E → ℝ) (x : ℝ → E) (I : Set ℝ) :
    IsYellowDelayOn g x I ↔ StrictMonoOn (sddDelayedArg g x) I := Iff.rfl

/-- Subset monotonicity for yellow delay behavior. -/
theorem IsYellowDelayOn.mono {E : Type*} {g : E → ℝ} {x : ℝ → E} {I J : Set ℝ}
    (h : IsYellowDelayOn g x J) (hIJ : I ⊆ J) : IsYellowDelayOn g x I :=
  StrictMonoOn.mono h hIJ

/-- A trajectory $x$ is **blue** on $I \subseteq \mathbb{R}$ with respect to $g$ if its delayed
argument $s(t) = t - g(x(t))$ is strictly decreasing on $I$. -/
def IsBlueDelayOn {E : Type*} (g : E → ℝ) (x : ℝ → E) (I : Set ℝ) : Prop :=
  StrictAntiOn (sddDelayedArg g x) I

/-- Definitional unfolding of `IsBlueDelayOn`. -/
lemma isBlueDelayOn_def {E : Type*} (g : E → ℝ) (x : ℝ → E) (I : Set ℝ) :
    IsBlueDelayOn g x I = StrictAntiOn (sddDelayedArg g x) I := rfl

/-- Logical characterization of `IsBlueDelayOn`. -/
@[grind =]
lemma isBlueDelayOn_iff {E : Type*} (g : E → ℝ) (x : ℝ → E) (I : Set ℝ) :
    IsBlueDelayOn g x I ↔ StrictAntiOn (sddDelayedArg g x) I := Iff.rfl

/-- Subset monotonicity for blue delay behavior. -/
theorem IsBlueDelayOn.mono {E : Type*} {g : E → ℝ} {x : ℝ → E} {I J : Set ℝ}
    (h : IsBlueDelayOn g x J) (hIJ : I ⊆ J) : IsBlueDelayOn g x I :=
  StrictAntiOn.mono h hIJ

/-- A trajectory $x$ is **red** on $I \subseteq \mathbb{R}$ with respect to $g$ if its delayed
argument $s(t) = t - g(x(t))$ is constant on $I$. -/
def IsRedDelayOn {E : Type*} (g : E → ℝ) (x : ℝ → E) (I : Set ℝ) : Prop :=
  ∃ s₀ : ℝ, ∀ t ∈ I, sddDelayedArg g x t = s₀

/-- Definitional unfolding of `IsRedDelayOn`. -/
lemma isRedDelayOn_def {E : Type*} (g : E → ℝ) (x : ℝ → E) (I : Set ℝ) :
    IsRedDelayOn g x I = ∃ s₀ : ℝ, ∀ t ∈ I, sddDelayedArg g x t = s₀ := rfl

/-- Logical characterization of `IsRedDelayOn`. -/
@[grind =]
lemma isRedDelayOn_iff {E : Type*} (g : E → ℝ) (x : ℝ → E) (I : Set ℝ) :
    IsRedDelayOn g x I ↔ ∃ s₀ : ℝ, ∀ t ∈ I, sddDelayedArg g x t = s₀ := Iff.rfl

/-- Subset monotonicity for red delay behavior. -/
theorem IsRedDelayOn.mono {E : Type*} {g : E → ℝ} {x : ℝ → E} {I J : Set ℝ}
    (h : IsRedDelayOn g x J) (hIJ : I ⊆ J) : IsRedDelayOn g x I :=
  let ⟨s₀, hs₀⟩ := h
  ⟨s₀, fun t ht ↦ hs₀ t (hIJ ht)⟩

/-- Any two points of $I$ share the same delayed argument along a red trajectory on $I$. -/
theorem IsRedDelayOn.eq_of_mem {E : Type*} {g : E → ℝ} {x : ℝ → E} {I : Set ℝ}
    (h : IsRedDelayOn g x I) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    sddDelayedArg g x t₁ = sddDelayedArg g x t₂ := by
  obtain ⟨s₀, hs₀⟩ := h
  rw [hs₀ t₁ ht₁, hs₀ t₂ ht₂]

/-- Along a red trajectory on $I$ with $0 \in I$, the delayed argument equals $-g(x(0))$ at every
point of $I$. -/
theorem IsRedDelayOn.eq_neg_apply_zero {E : Type*} {g : E → ℝ} {x : ℝ → E} {I : Set ℝ}
    (h : IsRedDelayOn g x I) (h0 : 0 ∈ I) {t : ℝ} (ht : t ∈ I) :
    sddDelayedArg g x t = -g (x 0) := by
  simpa using h.eq_of_mem ht h0

private lemma exists_lt_of_nontrivial {I : Set ℝ} (hI : I.Nontrivial) :
    ∃ a ∈ I, ∃ b ∈ I, a < b := by
  obtain ⟨t₁, ht₁, t₂, ht₂, hne⟩ := hI
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact ⟨t₁, ht₁, t₂, ht₂, hlt⟩
  · exact ⟨t₂, ht₂, t₁, ht₁, hlt⟩

/-- On a nontrivial set $I$, a trajectory cannot be simultaneously yellow and blue. -/
theorem IsYellowDelayOn.not_isBlueDelayOn {E : Type*} {g : E → ℝ} {x : ℝ → E} {I : Set ℝ}
    (hy : IsYellowDelayOn g x I) (hI : I.Nontrivial) : ¬ IsBlueDelayOn g x I := by
  intro hb
  obtain ⟨a, ha, b, hb', hlt⟩ := exists_lt_of_nontrivial hI
  exact lt_asymm (hy ha hb' hlt) (hb ha hb' hlt)

/-- On a nontrivial set $I$, a trajectory cannot be simultaneously yellow and red. -/
theorem IsYellowDelayOn.not_isRedDelayOn {E : Type*} {g : E → ℝ} {x : ℝ → E} {I : Set ℝ}
    (hy : IsYellowDelayOn g x I) (hI : I.Nontrivial) : ¬ IsRedDelayOn g x I := by
  intro hr
  obtain ⟨a, ha, b, hb', hlt⟩ := exists_lt_of_nontrivial hI
  exact (hy ha hb' hlt).ne (hr.eq_of_mem ha hb')

/-- On a nontrivial set $I$, a trajectory cannot be simultaneously blue and red. -/
theorem IsBlueDelayOn.not_isRedDelayOn {E : Type*} {g : E → ℝ} {x : ℝ → E} {I : Set ℝ}
    (hb : IsBlueDelayOn g x I) (hI : I.Nontrivial) : ¬ IsRedDelayOn g x I := by
  intro hr
  obtain ⟨a, ha, b, hb', hlt⟩ := exists_lt_of_nontrivial hI
  exact (hb ha hb' hlt).ne' (hr.eq_of_mem ha hb')

/-- For any constant delay $g(\cdot) = r$, every trajectory has strictly increasing delayed
argument $s(t) = t - r$ and is therefore yellow on every set $I \subseteq \mathbb{R}$. -/
theorem isYellowDelayOn_const_delay {E : Type*} (r : ℝ) (x : ℝ → E) (I : Set ℝ) :
    IsYellowDelayOn (fun _ ↦ r) x I :=
  fun _ _ _ _ hlt ↦ sub_lt_sub_right hlt r

/-- Without delay ($g = 0$), every trajectory has delayed argument $s(t) = t$ and is yellow on
every set $I \subseteq \mathbb{R}$. -/
theorem isYellowDelayOn_zero_delay {E : Type*} (x : ℝ → E) (I : Set ℝ) :
    IsYellowDelayOn 0 x I :=
  isYellowDelayOn_const_delay 0 x I

end Colors

section ExtendedGraph

/-- The extended graph $t \mapsto (t, s(t), x(t))$ of a trajectory $x \colon \mathbb{R} \to E$ in
time-delay-state coordinates $\mathbb{R} \times \mathbb{R} \times E$, where
$s(t) = t - g(x(t))$. -/
def sddExtendedGraph {E : Type*} (g : E → ℝ) (x : ℝ → E) (t : ℝ) : ℝ × ℝ × E :=
  (t, sddDelayedArg g x t, x t)

/-- Function-level definitional unfolding of `sddExtendedGraph`. -/
lemma sddExtendedGraph_def {E : Type*} (g : E → ℝ) (x : ℝ → E) :
    sddExtendedGraph g x = fun t ↦ (t, sddDelayedArg g x t, x t) := rfl

/-- Pointwise evaluation of the extended graph: $(t, t - g(x(t)), x(t))$. -/
@[simp, grind =]
lemma sddExtendedGraph_apply {E : Type*} (g : E → ℝ) (x : ℝ → E) (t : ℝ) :
    sddExtendedGraph g x t = (t, sddDelayedArg g x t, x t) := rfl

/-- Algebraic surface identity $-t + s(t) + g(x(t)) = 0$ satisfied by the delayed argument
$s(t) = t - g(x(t))$. -/
theorem neg_add_sddDelayedArg_add {E : Type*} (g : E → ℝ) (x : ℝ → E) (t : ℝ) :
    -t + sddDelayedArg g x t + g (x t) = 0 := by
  simp only [sddDelayedArg_apply]
  ring

/-- At every time $t \in \mathbb{R}$, the extended graph point $(t, s(t), x(t))$ belongs to the
surface $\{(t, s, z) \in \mathbb{R} \times \mathbb{R} \times E \mid -t + s + g(z) = 0\}$. -/
theorem sddExtendedGraph_mem_surface {E : Type*} (g : E → ℝ) (x : ℝ → E) (t : ℝ) :
    sddExtendedGraph g x t ∈ {p : ℝ × ℝ × E | -p.1 + p.2.1 + g p.2.2 = 0} :=
  neg_add_sddDelayedArg_add g x t

/-- For any solution $x$ of $\dot{x}(t) = F(x(t), x(t - g(x(t))))$ on $[-h, T]$ and any
$t \in [0, T]$, the extended graph point $(t, s(t), x(t))$ satisfies $s(t) \in [-h, T]$ and lies
on the surface $-t + s + g(z) = 0$. -/
theorem IsSDDSolOn.sddExtendedGraph_mem_surface {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {D : Set E} {F : E → E → E} {g : E → ℝ} {h : ℝ} {φ : ℝ → E} {T : ℝ}
    {x : ℝ → E} (hx : IsSDDSolOn D F g h φ T x) {t : ℝ} (ht : t ∈ Icc 0 T) :
    sddExtendedGraph g x t ∈
      {p : ℝ × ℝ × E | p.2.1 ∈ Icc (-h) T ∧ -p.1 + p.2.1 + g p.2.2 = 0} :=
  ⟨hx.mapsTo_delayedArg ht, Papers.arxiv_2604_10265.sddExtendedGraph_mem_surface g x t⟩

/-- For any solution $x$ of the simplified SDD Cauchy problem $\dot{x}(t) = f(x(t - g(x(t))))$ on
$[-h, T]$ and any $t \in [0, T]$, the extended graph point $(t, s(t), x(t))$ satisfies
$s(t) \in [-h, T]$ and lies on the surface $-t + s + g(z) = 0$. -/
theorem IsSimpleSDDSolOn.sddExtendedGraph_mem_surface {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {D : Set E} {f : E → E} {g : E → ℝ} {h : ℝ} {φ : ℝ → E} {T : ℝ}
    {x : ℝ → E} (hx : IsSimpleSDDSolOn D f g h φ T x) {t : ℝ} (ht : t ∈ Icc 0 T) :
    sddExtendedGraph g x t ∈
      {p : ℝ × ℝ × E | p.2.1 ∈ Icc (-h) T ∧ -p.1 + p.2.1 + g p.2.2 = 0} :=
  IsSDDSolOn.sddExtendedGraph_mem_surface hx ht

/-- When a scalar delay functional $g$ agrees with an affine function $z \mapsto a z + b$ on $S$
and $x$ maps $I$ into $S$, the delayed argument satisfies $-t + s(t) + a x(t) + b = 0$ for all
$t \in I$. -/
theorem neg_add_sddDelayedArg_add_of_affineOn {g x : ℝ → ℝ} {S I : Set ℝ} {a b : ℝ}
    (hmaps : MapsTo x I S) (hg : ∀ z ∈ S, g z = a * z + b) {t : ℝ} (ht : t ∈ I) :
    -t + sddDelayedArg g x t + a * x t + b = 0 := by
  simp only [sddDelayedArg_apply, hg (x t) (hmaps ht)]
  ring

/-- When a scalar delay functional $g$ agrees with an affine function $z \mapsto a z + b$ on $S$
and $x$ maps $I$ into $S$, the extended graph $t \mapsto (t, s(t), x(t))$ lies in the plane
$\{(t, s, z) \in \mathbb{R}^3 \mid -t + s + a z + b = 0\}$ for all $t \in I$. -/
theorem sddExtendedGraph_mem_plane_of_affineOn {g x : ℝ → ℝ} {S I : Set ℝ} {a b : ℝ}
    (hmaps : MapsTo x I S) (hg : ∀ z ∈ S, g z = a * z + b) :
    ∀ t ∈ I, sddExtendedGraph g x t ∈ {p : ℝ × ℝ × ℝ | -p.1 + p.2.1 + a * p.2.2 + b = 0} :=
  fun _ ht ↦ neg_add_sddDelayedArg_add_of_affineOn hmaps hg ht

end ExtendedGraph

end Papers.arxiv_2604_10265
