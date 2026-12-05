module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zavier Li, "Optimization Geometrodynamics:
   Variational Reduction and Interaction Curvature", arXiv:2607.06723,
   https://arxiv.org/abs/2607.06723. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Metric.Hadamard
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Semicontinuity.Basic

import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# Variational Reduction of Hidden Geometry and Canonical Minimizer Sections

This module formalizes Section 3 and Appendix A.1–A.2 of *Optimization Geometrodynamics:
Variational Reduction and Interaction Curvature* (`arXiv:2607.06723`), developing the infimal
pushforward calculus along arbitrary observation maps and the existence, uniqueness, and
equivariance of canonical minimizer sections over proper Hadamard spaces.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2607_06723.infPushforward`: the infimal pushforward
  $(\pi_! E)(y) = \inf \{ E(x) \mid \pi(x) = y \}$ into $[-\infty, +\infty]$.
- `Papers.arxiv_2607_06723.effectiveDomain`: the effective domain
  $\{ y \in Y \mid (\pi_! E)(y) \ne \top \}$ of finite-energy visible realizations.
- `Papers.arxiv_2607_06723.infPushforward_comp`,
  `Papers.arxiv_2607_06723.iInf_add_comp_eq_iInf_infPushforward_add`,
  `Papers.arxiv_2607_06723.infPushforward_add_comp`,
  `Papers.arxiv_2607_06723.indicatorEReal`,
  `Papers.arxiv_2607_06723.infPushforward_add_indicator`: exact compositional reduction,
  visible objective coupling, visible potential shift, and constraint restriction laws.
- `Papers.arxiv_2607_06723.IsStronglyGeodesicallyConvexOn`,
  `Papers.arxiv_2607_06723.ConvexFiberRegularity`: $\mu$-strong geodesic convexity along
  minimizing segments and convex-fiber regularity on proper $\mathrm{CAT}(0)$ spaces.
- `Papers.arxiv_2607_06723.existsUnique_canonicalLift`,
  `Papers.arxiv_2607_06723.canonicalLift`,
  `Papers.arxiv_2607_06723.canonicalLift_smul`: existence, uniqueness, energy attainment, and
  group-action equivariance of the canonical minimizer section $s_E$.
- `Papers.arxiv_2607_06723.witnessConvexFiberRegularity`,
  `Papers.arxiv_2607_06723.canonicalLift_witness`: non-vacuity witness on
  $\mathbb{R}^2 \to \mathbb{R}$.

## Source correspondence

In `sections/03_variational_reduction.tex` and
`appendix/a_reduction_response.tex`:
- :
  `infPushforward`, `infPushforward_def`, `effectiveDomain`, `effectiveDomain_def`,
  `mem_effectiveDomain_iff`, `infPushforward_le`, `infPushforward_le_of_eq`, `le_infPushforward`,
  `infPushforward_ne_bot`, `infPushforward_nonneg`, `infPushforward_ne_bot_of_nonneg`.
- :
  `infPushforward_comp`, `iInf_add_comp_eq_iInf_infPushforward_add`,
  `iInf_add_comp_eq_iInf_infPushforward_add_of_bddBelow`, `infPushforward_add_comp`,
  `infPushforward_add_comp_of_bddBelow`, `indicatorEReal`, `indicatorEReal_def`,
  `indicatorEReal_of_mem`, `indicatorEReal_of_notMem`, `indicatorEReal_ne_bot`,
  `infPushforward_add_indicator`.
- : `IsStronglyGeodesicallyConvexOn`,
  `isStronglyGeodesicallyConvexOn_def`, `isStronglyGeodesicallyConvexOn_iff`,
  `ConvexFiberRegularity`.
- :
  `existsUnique_canonicalLift`, `canonicalLift`, `canonicalLift_def`,
  `canonicalLift_mem_fiber`, `apply_canonicalLift`, `energy_canonicalLift`,
  `energy_canonicalLift_le`, `eq_canonicalLift_of_mem_fiber_of_energy_eq`,
  `eq_canonicalLift_of_mem_fiber_of_le`, `infPushforward_smul`, `canonicalLift_smul`.
-/

public section

namespace Papers.arxiv_2607_06723

open Filter Set
open scoped Topology

/-! ### Infimal pushforward and effective domain -/

section InfPushforward

variable {X Y : Type*}

/-- The infimal pushforward $(\pi_! E)(y) = \inf \{ E(x) \mid \pi(x) = y \}$ of an extended-real
energy $E : X \to [-\infty, +\infty]$ along an observation map $\pi : X \to Y$. -/
noncomputable def infPushforward (π : X → Y) (E : X → EReal) (y : Y) : EReal :=
  sInf { z | ∃ x, π x = y ∧ E x = z }

/-- Definitional equality for `infPushforward`. -/
theorem infPushforward_def (π : X → Y) (E : X → EReal) (y : Y) :
    infPushforward π E y = sInf { z | ∃ x, π x = y ∧ E x = z } :=
  (rfl)

/-- The effective domain $\{ y \in Y \mid (\pi_! E)(y) \ne \top \}$ of the infimal pushforward. -/
def effectiveDomain (π : X → Y) (E : X → EReal) : Set Y :=
  { y | infPushforward π E y ≠ ⊤ }

/-- Definitional equality for `effectiveDomain`. -/
theorem effectiveDomain_def (π : X → Y) (E : X → EReal) :
    effectiveDomain π E = { y | infPushforward π E y ≠ ⊤ } :=
  (rfl)

/-- Membership in `effectiveDomain π E` means `infPushforward π E y ≠ ⊤`. -/
@[simp, grind =]
theorem mem_effectiveDomain_iff {π : X → Y} {E : X → EReal} {y : Y} :
    y ∈ effectiveDomain π E ↔ infPushforward π E y ≠ ⊤ :=
  Iff.rfl

/-- Evaluating the infimal pushforward at $\pi(x)$ is bounded above by $E(x)$. -/
theorem infPushforward_le (π : X → Y) (E : X → EReal) (x : X) :
    infPushforward π E (π x) ≤ E x :=
  sInf_le ⟨x, rfl, rfl⟩

/-- Every point $x$ in the fiber $\pi^{-1}(\{y\})$ bounds $(\pi_! E)(y)$ from above. -/
theorem infPushforward_le_of_eq (E : X → EReal) {π : X → Y} {x : X} {y : Y} (h : π x = y) :
    infPushforward π E y ≤ E x :=
  h ▸ infPushforward_le π E x

/-- Any uniform lower bound on $E$ over the fiber $\pi^{-1}(\{y\})$ bounds $(\pi_! E)(y)$ from
below. -/
theorem le_infPushforward {π : X → Y} {E : X → EReal} {y : Y} {c : EReal}
    (h : ∀ x, π x = y → c ≤ E x) : c ≤ infPushforward π E y :=
  le_sInf fun _ ⟨x, hx, hxz⟩ ↦ hxz ▸ h x hx

/-- If $E$ admits a finite real lower bound on the fiber over $y$, then $(\pi_! E)(y) \ne \bot$. -/
theorem infPushforward_ne_bot (π : X → Y) {E : X → EReal} {y : Y}
    (hE : ∃ c : ℝ, ∀ x, π x = y → (c : EReal) ≤ E x) :
    infPushforward π E y ≠ ⊥ := by
  obtain ⟨c, hc⟩ := hE
  exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot c) (le_infPushforward hc)

/-- If $E$ is nonnegative everywhere, then $(\pi_! E)(y) \ge 0$. -/
theorem infPushforward_nonneg (π : X → Y) {E : X → EReal} (hE : ∀ x, 0 ≤ E x) (y : Y) :
    0 ≤ infPushforward π E y :=
  le_infPushforward fun x _ ↦ hE x

/-- If $E$ is nonnegative everywhere, then $(\pi_! E)(y) \ne \bot$. -/
theorem infPushforward_ne_bot_of_nonneg (π : X → Y) {E : X → EReal} (hE : ∀ x, 0 ≤ E x) (y : Y) :
    infPushforward π E y ≠ ⊥ :=
  infPushforward_ne_bot π ⟨0, fun x _ ↦ by simpa using hE x⟩

end InfPushforward

/-! ### Exact algebraic reduction and composition -/

section AlgebraicReduction

/-- Functoriality of infimal pushforward under map composition:
$(\rho \circ \pi)_! E = \rho_! (\pi_! E)$. -/
theorem infPushforward_comp {X Y Z : Type*} (π : X → Y) (ρ : Y → Z) (E : X → EReal) :
    infPushforward (ρ ∘ π) E = infPushforward ρ (infPushforward π E) := by
  ext z
  refine le_antisymm ?_ ?_
  · refine le_infPushforward fun y hy ↦ ?_
    refine le_infPushforward fun x hx ↦ ?_
    exact infPushforward_le_of_eq E (by simp [hx, hy])
  · refine le_infPushforward fun x hx ↦ ?_
    exact (infPushforward_le_of_eq (infPushforward π E) hx).trans (infPushforward_le π E x)

private lemma iInf_fiber_add_const_eq {X Y : Type*} (π : X → Y) {E : X → EReal} {y : Y}
    (hE : infPushforward π E y ≠ ⊥) {c : EReal} (hc : c ≠ ⊥) :
    sInf { z | ∃ x, π x = y ∧ E x + c = z } = infPushforward π E y + c := by
  induction c using EReal.rec with
  | bot => exact (hc rfl).elim
  | top =>
    rw [EReal.add_top_of_ne_bot hE]
    refine le_antisymm le_top (le_sInf fun z ⟨x, hx, hxz⟩ ↦ ?_)
    have hx_ne : E x ≠ ⊥ := ne_bot_of_le_ne_bot hE (infPushforward_le_of_eq E hx)
    rw [← hxz, EReal.add_top_of_ne_bot hx_ne]
  | coe r =>
    refine le_antisymm ?_ ?_
    · have hsub :
          sInf { z | ∃ x, π x = y ∧ E x + (r : EReal) = z } + ((-r : ℝ) : EReal) ≤
            infPushforward π E y := by
        refine le_infPushforward (π := π) (E := E) (y := y)
          (c := sInf { z | ∃ x, π x = y ∧ E x + (r : EReal) = z } + ((-r : ℝ) : EReal))
          fun x hx ↦ ?_
        have hle : sInf { z | ∃ x', π x' = y ∧ E x' + (r : EReal) = z } ≤ E x + (r : EReal) :=
          sInf_le ⟨x, hx, rfl⟩
        calc sInf { z | ∃ x', π x' = y ∧ E x' + (r : EReal) = z } + ((-r : ℝ) : EReal)
            ≤ (E x + (r : EReal)) + ((-r : ℝ) : EReal) := add_le_add_left hle _
          _ = E x := by
              rw [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero]
      calc sInf { z | ∃ x, π x = y ∧ E x + (r : EReal) = z }
          = (sInf { z | ∃ x, π x = y ∧ E x + (r : EReal) = z } + ((-r : ℝ) : EReal)) +
              (r : EReal) := by
            rw [add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero]
        _ ≤ infPushforward π E y + (r : EReal) :=
            add_le_add_left hsub _
    · refine le_sInf (s := { z | ∃ x, π x = y ∧ E x + (r : EReal) = z }) fun z ⟨x, hx, hxz⟩ ↦ ?_
      rw [← hxz]
      exact add_le_add_left (infPushforward_le_of_eq E hx) (r : EReal)

/-- Exact objective reduction: minimizing $E(x) + \ell(\pi(x))$ over $X$ equals minimizing
$(\pi_! E)(y) + \ell(y)$ over $Y$ whenever no fiber infimum or visible loss takes $-\infty$. -/
theorem iInf_add_comp_eq_iInf_infPushforward_add {X Y : Type*} (π : X → Y) {E : X → EReal}
    (hE : ∀ y, infPushforward π E y ≠ ⊥) {ℓ : Y → EReal} (hℓ : ∀ y, ℓ y ≠ ⊥) :
    (⨅ x : X, E x + ℓ (π x)) = ⨅ y : Y, infPushforward π E y + ℓ y := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun y ↦ ?_
    rw [← iInf_fiber_add_const_eq π (hE y) (hℓ y)]
    refine le_sInf ?_
    rintro _ ⟨x, rfl, rfl⟩
    exact iInf_le (fun x' ↦ E x' + ℓ (π x')) x
  · refine le_iInf fun x ↦ ?_
    exact (iInf_le (fun y ↦ infPushforward π E y + ℓ y) (π x)).trans
      (add_le_add_left (infPushforward_le π E x) (ℓ (π x)))

/-- Exact objective reduction when $E$ is globally bounded below by a finite real constant. -/
theorem iInf_add_comp_eq_iInf_infPushforward_add_of_bddBelow {X Y : Type*} (π : X → Y)
    {E : X → EReal} (hE : ∃ c : ℝ, ∀ x, (c : EReal) ≤ E x) {ℓ : Y → EReal}
    (hℓ : ∀ y, ℓ y ≠ ⊥) :
    (⨅ x : X, E x + ℓ (π x)) = ⨅ y : Y, infPushforward π E y + ℓ y := by
  obtain ⟨c, hc⟩ := hE
  exact iInf_add_comp_eq_iInf_infPushforward_add π
    (fun y ↦ infPushforward_ne_bot π ⟨c, fun x _ ↦ hc x⟩) hℓ

/-- Visible potential shift law: $\pi_!(E + \varphi \circ \pi) = \pi_! E + \varphi$. -/
theorem infPushforward_add_comp {X Y : Type*} (π : X → Y) {E : X → EReal}
    (hE : ∀ y, infPushforward π E y ≠ ⊥) {φ : Y → EReal} (hφ : ∀ y, φ y ≠ ⊥) :
    infPushforward π (fun x ↦ E x + φ (π x)) = fun y ↦ infPushforward π E y + φ y := by
  funext y
  have hset : { z | ∃ x, π x = y ∧ E x + φ (π x) = z } =
      { z | ∃ x, π x = y ∧ E x + φ y = z } := by
    ext z
    constructor
    · rintro ⟨x, rfl, rfl⟩
      exact ⟨x, rfl, rfl⟩
    · rintro ⟨x, rfl, rfl⟩
      exact ⟨x, rfl, rfl⟩
  rw [infPushforward_def, hset, iInf_fiber_add_const_eq π (hE y) (hφ y)]

/-- Visible potential shift law when $E$ is globally bounded below by a finite real constant. -/
theorem infPushforward_add_comp_of_bddBelow {X Y : Type*} (π : X → Y) {E : X → EReal}
    (hE : ∃ c : ℝ, ∀ x, (c : EReal) ≤ E x) {φ : Y → EReal} (hφ : ∀ y, φ y ≠ ⊥) :
    infPushforward π (fun x ↦ E x + φ (π x)) = fun y ↦ infPushforward π E y + φ y := by
  obtain ⟨c, hc⟩ := hE
  exact infPushforward_add_comp π (fun y ↦ infPushforward_ne_bot π ⟨c, fun x _ ↦ hc x⟩) hφ

/-- The extended-real convex-analysis indicator $\mathrm{ind}_C : X \to [-\infty, +\infty]$, equal
to $0$ on $C$ and $\top$ outside $C$. -/
noncomputable def indicatorEReal {X : Type*} (C : Set X) (x : X) : EReal := by
  classical
  exact if x ∈ C then 0 else ⊤

/-- Definitional equality for `indicatorEReal`. -/
theorem indicatorEReal_def {X : Type*} (C : Set X) (x : X) :
    indicatorEReal C x = @ite _ (x ∈ C) (Classical.propDecidable _) 0 ⊤ :=
  (rfl)

/-- On $C$, `indicatorEReal C` takes the value $0$. -/
@[simp, grind =]
theorem indicatorEReal_of_mem {X : Type*} {C : Set X} {x : X} (hx : x ∈ C) :
    indicatorEReal C x = 0 := by
  classical
  simp [indicatorEReal, hx]

/-- Outside $C$, `indicatorEReal C` takes the value $\top$. -/
@[simp, grind =]
theorem indicatorEReal_of_notMem {X : Type*} {C : Set X} {x : X} (hx : x ∉ C) :
    indicatorEReal C x = ⊤ := by
  classical
  simp [indicatorEReal, hx]

/-- `indicatorEReal C` never takes the value $-\infty$. -/
theorem indicatorEReal_ne_bot {X : Type*} (C : Set X) (x : X) :
    indicatorEReal C x ≠ ⊥ := by
  by_cases hx : x ∈ C <;> simp [hx]

/-- Constraint restriction law: pushing forward $E + \mathrm{ind}_C$ restricts the fiber infimum
to $x \in C$. -/
theorem infPushforward_add_indicator {X Y : Type*} (π : X → Y) {E : X → EReal}
    (hE : ∀ x, E x ≠ ⊥) (C : Set X) (y : Y) :
    infPushforward π (fun x ↦ E x + indicatorEReal C x) y =
      sInf { z | ∃ x, (π x = y ∧ x ∈ C) ∧ E x = z } := by
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro _ ⟨x, ⟨hx, hxC⟩, rfl⟩
    calc infPushforward π (fun x' ↦ E x' + indicatorEReal C x') y
        ≤ E x + indicatorEReal C x := infPushforward_le_of_eq _ hx
      _ = E x := by simp [hxC]
  · refine le_infPushforward fun x hx ↦ ?_
    by_cases hxC : x ∈ C
    · rw [indicatorEReal_of_mem hxC, add_zero]
      exact sInf_le ⟨x, ⟨hx, hxC⟩, rfl⟩
    · rw [indicatorEReal_of_notMem hxC, EReal.add_top_of_ne_bot (hE x)]
      exact le_top

end AlgebraicReduction

/-! ### Convex-fiber regularity and canonical minimizer sections -/

section CanonicalLift

/-- An extended-real function $E : X \to [-\infty, +\infty]$ is $\mu$-strongly geodesically convex
on $C \subseteq X$ if along every constant-speed minimizing geodesic segment
$\gamma : [0, 1] \to X$ with endpoints and image in $C$ where
$E(\gamma(0)), E(\gamma(1)) \notin \{-\infty, +\infty\}$,
$$E(\gamma(t)) \le (1 - t) E(\gamma(0)) + t E(\gamma(1)) -
  \frac{\mu}{2} t (1 - t) d(\gamma(0), \gamma(1))^2$$
for all $t \in [0, 1]$. -/
@[expose]
def IsStronglyGeodesicallyConvexOn {X : Type*} [PseudoMetricSpace X] (C : Set X) (μ : ℝ)
    (E : X → EReal) : Prop :=
  ∀ ⦃γ : ℝ → X⦄ ⦃x₀ x₁ : X⦄, TauCeti.IsGeodesicSegment γ x₀ x₁ → x₀ ∈ C → x₁ ∈ C →
    (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ C) → E x₀ ≠ ⊤ → E x₁ ≠ ⊤ → E x₀ ≠ ⊥ → E x₁ ≠ ⊥ →
    ∀ t ∈ Icc (0 : ℝ) 1,
      E (γ t) ≤ (((1 - t) * (E x₀).toReal + t * (E x₁).toReal -
        (μ / 2) * t * (1 - t) * dist x₀ x₁ ^ 2 : ℝ) : EReal)

/-- Definitional equality for `IsStronglyGeodesicallyConvexOn`. -/
theorem isStronglyGeodesicallyConvexOn_def {X : Type*} [PseudoMetricSpace X] (C : Set X)
    (μ : ℝ) (E : X → EReal) :
    IsStronglyGeodesicallyConvexOn C μ E =
      (∀ ⦃γ : ℝ → X⦄ ⦃x₀ x₁ : X⦄, TauCeti.IsGeodesicSegment γ x₀ x₁ → x₀ ∈ C → x₁ ∈ C →
        (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ C) → E x₀ ≠ ⊤ → E x₁ ≠ ⊤ → E x₀ ≠ ⊥ → E x₁ ≠ ⊥ →
        ∀ t ∈ Icc (0 : ℝ) 1,
          E (γ t) ≤ (((1 - t) * (E x₀).toReal + t * (E x₁).toReal -
            (μ / 2) * t * (1 - t) * dist x₀ x₁ ^ 2 : ℝ) : EReal)) :=
  (rfl)

/-- Characterization of $\mu$-strong geodesic convexity on $C \subseteq X$. -/
@[grind =]
theorem isStronglyGeodesicallyConvexOn_iff {X : Type*} [PseudoMetricSpace X] {C : Set X}
    {μ : ℝ} {E : X → EReal} :
    IsStronglyGeodesicallyConvexOn C μ E ↔
      ∀ ⦃γ : ℝ → X⦄ ⦃x₀ x₁ : X⦄, TauCeti.IsGeodesicSegment γ x₀ x₁ → x₀ ∈ C → x₁ ∈ C →
        (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ C) → E x₀ ≠ ⊤ → E x₁ ≠ ⊤ → E x₀ ≠ ⊥ → E x₁ ≠ ⊥ →
        ∀ t ∈ Icc (0 : ℝ) 1,
          E (γ t) ≤ (((1 - t) * (E x₀).toReal + t * (E x₁).toReal -
            (μ / 2) * t * (1 - t) * dist x₀ x₁ ^ 2 : ℝ) : EReal) :=
  Iff.rfl

/-- Convex-fiber regularity of an extended-real energy $E : X \to [-\infty, +\infty]$ along an
observation map $\pi : X \to Y$ on a proper $\mathrm{CAT}(0)$ metric space $X$: every fiber is
closed and geodesically convex, $E$ never takes $-\infty$ and is lower semicontinuous, and on
every fiber $E$ has bounded sublevel sets and is $\mu$-strongly geodesically convex for a common
$\mu > 0$. -/
structure ConvexFiberRegularity {X Y : Type*} [MetricSpace X] [ProperSpace X]
    [TauCeti.IsCATZeroSpace X] (π : X → Y) (E : X → EReal) (μ : ℝ) : Prop where
  /-- Strict positivity of the strong convexity modulus $\mu > 0$. -/
  mu_pos : 0 < μ
  /-- The energy never takes the value $-\infty$. -/
  ne_bot : ∀ x, E x ≠ ⊥
  /-- Every fiber $\pi^{-1}(\{y\})$ is closed. -/
  isClosed_fiber : ∀ y, IsClosed (π ⁻¹' {y})
  /-- Every fiber $\pi^{-1}(\{y\})$ is geodesically convex. -/
  isGeodesicallyConvex_fiber : ∀ y, Metric.IsGeodesicallyConvex (π ⁻¹' {y})
  /-- The energy $E$ is lower semicontinuous. -/
  lowerSemicontinuous : LowerSemicontinuous E
  /-- Coercivity along fibers: every sublevel set $\{ x \in \pi^{-1}(\{y\}) \mid E(x) \le c \}$
  is bounded. -/
  fiber_coercive : ∀ y (c : ℝ), Bornology.IsBounded { x ∈ π ⁻¹' {y} | E x ≤ (c : EReal) }
  /-- Uniform $\mu$-strong geodesic convexity along every fiber. -/
  fiber_strongly_convex : ∀ y, IsStronglyGeodesicallyConvexOn (π ⁻¹' {y}) μ E

section ProperCATZero

variable {X Y : Type*} [MetricSpace X] [ProperSpace X] [TauCeti.IsCATZeroSpace X]
  {π : X → Y} {E : X → EReal} {μ : ℝ}

/-- Under `ConvexFiberRegularity`, every $y$ in the effective domain of $\pi_! E$ admits a
unique minimizer in the fiber $\pi^{-1}(\{y\})$, attaining $(\pi_! E)(y)$. -/
theorem existsUnique_canonicalLift (hreg : ConvexFiberRegularity π E μ) (y : Y)
    (hy : infPushforward π E y ≠ ⊤) :
    ∃! x : X, x ∈ π ⁻¹' {y} ∧ E x = infPushforward π E y := by
  have hlt : infPushforward π E y < ⊤ := lt_top_iff_ne_top.2 hy
  obtain ⟨_, ⟨x₀, hx₀_fib, rfl⟩, hx₀_lt⟩ := (sInf_lt_iff).1 hlt
  have hx₀_ne_top : E x₀ ≠ ⊤ := hx₀_lt.ne
  set c₀ : ℝ := (E x₀).toReal + 1
  have hx₀_le_c₀ : E x₀ ≤ (c₀ : EReal) := by
    rw [← EReal.coe_toReal hx₀_ne_top (hreg.ne_bot x₀), EReal.coe_le_coe_iff]
    linarith
  set K : Set X := { x ∈ π ⁻¹' {y} | E x ≤ (c₀ : EReal) }
  have hK_ne : K.Nonempty := ⟨x₀, hx₀_fib, hx₀_le_c₀⟩
  have hK_closed : IsClosed K :=
    (hreg.isClosed_fiber y).inter (hreg.lowerSemicontinuous.isClosed_preimage (c₀ : EReal))
  have hK_compact : IsCompact K :=
    Metric.isCompact_of_isClosed_isBounded hK_closed (hreg.fiber_coercive y c₀)
  obtain ⟨x_star, hx_star_K, hx_star_min⟩ :=
    LowerSemicontinuousOn.exists_isMinOn hK_ne hK_compact
      (hreg.lowerSemicontinuous.lowerSemicontinuousOn K)
  have hx_star_fib : x_star ∈ π ⁻¹' {y} := hx_star_K.1
  have hx_star_eq : E x_star = infPushforward π E y := by
    refine le_antisymm ?_ (infPushforward_le_of_eq E hx_star_fib)
    refine le_infPushforward fun x hx ↦ ?_
    by_cases hxc : E x ≤ (c₀ : EReal)
    · exact hx_star_min ⟨hx, hxc⟩
    · push Not at hxc
      exact hx_star_K.2.trans hxc.le
  refine ⟨x_star, ⟨hx_star_fib, hx_star_eq⟩, ?_⟩
  rintro x₁ ⟨hx₁_fib, hx₁_eq⟩
  have hinf_ne_bot : infPushforward π E y ≠ ⊥ := hx_star_eq ▸ hreg.ne_bot x_star
  set v : ℝ := (infPushforward π E y).toReal
  have hv_coe : (v : EReal) = infPushforward π E y := EReal.coe_toReal hy hinf_ne_bot
  have hx_star_toReal : (E x_star).toReal = v := by rw [hx_star_eq]
  have hx₁_toReal : (E x₁).toReal = v := by rw [hx₁_eq]
  have hx_star_ne_top : E x_star ≠ ⊤ := hx_star_eq ▸ hy
  have hx₁_ne_top : E x₁ ≠ ⊤ := hx₁_eq ▸ hy
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x_star x₁
  have hγ_fib : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ π ⁻¹' {y} := fun t ht ↦
    Metric.isGeodesicallyConvex_iff.1 (hreg.isGeodesicallyConvex_fiber y) hγ
      hx_star_fib hx₁_fib t ht
  have hhalf_mem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hsc := hreg.fiber_strongly_convex y hγ hx_star_fib hx₁_fib hγ_fib
    hx_star_ne_top hx₁_ne_top (hreg.ne_bot x_star) (hreg.ne_bot x₁) (1 / 2) hhalf_mem
  rw [hx_star_toReal, hx₁_toReal] at hsc
  have hmid_le : (v : EReal) ≤ E (γ (1 / 2)) := by
    rw [hv_coe]
    exact infPushforward_le_of_eq E (hγ_fib (1 / 2) hhalf_mem)
  have hquad : (v : EReal) ≤
      (((1 - 1 / 2) * v + (1 / 2) * v - (μ / 2) * (1 / 2) * (1 - 1 / 2) *
        dist x_star x₁ ^ 2 : ℝ) : EReal) :=
    hmid_le.trans hsc
  rw [EReal.coe_le_coe_iff] at hquad
  have hμ8 : 0 < μ / 8 := by linarith [hreg.mu_pos]
  have hdist_sq : dist x_star x₁ ^ 2 ≤ 0 := by
    have hmul : (μ / 8) * dist x_star x₁ ^ 2 ≤ 0 := by linarith
    nlinarith [sq_nonneg (dist x_star x₁)]
  have hdist_zero : dist x_star x₁ = 0 := by
    nlinarith [dist_nonneg (x := x_star) (y := x₁)]
  exact (dist_eq_zero.1 hdist_zero).symm

/-- The canonical minimizer section $s_E(y) = \arg\min_{\pi(x)=y} E(x)$ selecting the unique
minimizer in the fiber over $y$ whenever $(\pi_! E)(y) \ne \top$. -/
noncomputable def canonicalLift (hreg : ConvexFiberRegularity π E μ) (y : Y)
    (hy : infPushforward π E y ≠ ⊤) : X :=
  (existsUnique_canonicalLift hreg y hy).choose

/-- Definitional equality for `canonicalLift`. -/
theorem canonicalLift_def (hreg : ConvexFiberRegularity π E μ) (y : Y)
    (hy : infPushforward π E y ≠ ⊤) :
    canonicalLift hreg y hy = (existsUnique_canonicalLift hreg y hy).choose :=
  (rfl)

/-- The canonical lift $s_E(y)$ lies in the fiber $\pi^{-1}(\{y\})$. -/
theorem canonicalLift_mem_fiber (hreg : ConvexFiberRegularity π E μ) (y : Y)
    (hy : infPushforward π E y ≠ ⊤) :
    canonicalLift hreg y hy ∈ π ⁻¹' {y} :=
  (existsUnique_canonicalLift hreg y hy).choose_spec.1.1

/-- Applying the observation map $\pi$ to the canonical lift $s_E(y)$ recovers $y$. -/
theorem apply_canonicalLift (hreg : ConvexFiberRegularity π E μ) (y : Y)
    (hy : infPushforward π E y ≠ ⊤) :
    π (canonicalLift hreg y hy) = y :=
  canonicalLift_mem_fiber hreg y hy

/-- The energy at the canonical lift $s_E(y)$ equals the infimal pushforward $(\pi_! E)(y)$. -/
theorem energy_canonicalLift (hreg : ConvexFiberRegularity π E μ) (y : Y)
    (hy : infPushforward π E y ≠ ⊤) :
    E (canonicalLift hreg y hy) = infPushforward π E y :=
  (existsUnique_canonicalLift hreg y hy).choose_spec.1.2

/-- The canonical lift $s_E(y)$ minimizes $E$ over the entire fiber $\pi^{-1}(\{y\})$. -/
theorem energy_canonicalLift_le (hreg : ConvexFiberRegularity π E μ) {y : Y}
    (hy : infPushforward π E y ≠ ⊤) {x : X} (hx : π x = y) :
    E (canonicalLift hreg y hy) ≤ E x := by
  rw [energy_canonicalLift hreg]
  exact infPushforward_le_of_eq E hx

/-- Any point in $\pi^{-1}(\{y\})$ attaining $(\pi_! E)(y)$ equals `canonicalLift hreg y hy`. -/
theorem eq_canonicalLift_of_mem_fiber_of_energy_eq (hreg : ConvexFiberRegularity π E μ) {y : Y}
    (hy : infPushforward π E y ≠ ⊤) {x : X} (hx : x ∈ π ⁻¹' {y})
    (hE : E x = infPushforward π E y) :
    x = canonicalLift hreg y hy :=
  (existsUnique_canonicalLift hreg y hy).choose_spec.2 x ⟨hx, hE⟩

/-- Any fiber minimizer in $\pi^{-1}(\{y\})$ equals `canonicalLift hreg y hy`. -/
theorem eq_canonicalLift_of_mem_fiber_of_le (hreg : ConvexFiberRegularity π E μ) {y : Y}
    (hy : infPushforward π E y ≠ ⊤) {x : X} (hx : x ∈ π ⁻¹' {y})
    (hmin : ∀ x' ∈ π ⁻¹' {y}, E x ≤ E x') :
    x = canonicalLift hreg y hy := by
  refine eq_canonicalLift_of_mem_fiber_of_energy_eq hreg hy hx ?_
  exact le_antisymm (le_infPushforward fun x' hx' ↦ hmin x' hx') (infPushforward_le_of_eq E hx)

end ProperCATZero

section Equivariance

/-- Invariance of the infimal pushforward under an equivariant group action leaving $E$
invariant: $(\pi_! E)(g \cdot y) = (\pi_! E)(y)$. -/
theorem infPushforward_smul {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]
    {π : X → Y} {E : X → EReal} (hE_inv : ∀ (g : G) (x : X), E (g • x) = E x)
    (hπ_eq : ∀ (g : G) (x : X), π (g • x) = g • π x) (g : G) (y : Y) :
    infPushforward π E (g • y) = infPushforward π E y := by
  refine le_antisymm ?_ ?_
  · refine le_infPushforward fun x hx ↦ ?_
    calc infPushforward π E (g • y)
        ≤ E (g • x) := infPushforward_le_of_eq E (by rw [hπ_eq, hx])
      _ = E x := hE_inv g x
  · refine le_infPushforward fun x hx ↦ ?_
    calc infPushforward π E y
        ≤ E (g⁻¹ • x) :=
          infPushforward_le_of_eq E (by rw [hπ_eq, hx, inv_smul_smul])
      _ = E x := hE_inv g⁻¹ x

/-- Group equivariance of the canonical minimizer section: if $G$ acts on $X$ (for example, by
isometries) and acts on $Y$ with $E(g \cdot x) = E(x)$ and $\pi(g \cdot x) = g \cdot \pi(x)$, then
$s_E(g \cdot y) = g \cdot s_E(y)$. -/
theorem canonicalLift_smul {G X Y : Type*} [Group G] [MetricSpace X] [ProperSpace X]
    [TauCeti.IsCATZeroSpace X] [MulAction G X] [MulAction G Y]
    {π : X → Y} {E : X → EReal} {μ : ℝ} (hreg : ConvexFiberRegularity π E μ)
    (hE_inv : ∀ (g : G) (x : X), E (g • x) = E x)
    (hπ_eq : ∀ (g : G) (x : X), π (g • x) = g • π x)
    (g : G) (y : Y) (hy : infPushforward π E y ≠ ⊤)
    (hy' : infPushforward π E (g • y) ≠ ⊤ :=
      (infPushforward_smul hE_inv hπ_eq g y).symm ▸ hy) :
    canonicalLift hreg (g • y) hy' = g • canonicalLift hreg y hy := by
  refine (eq_canonicalLift_of_mem_fiber_of_energy_eq hreg hy' ?_ ?_).symm
  · change π (g • canonicalLift hreg y hy) = g • y
    rw [hπ_eq, apply_canonicalLift hreg]
  · rw [hE_inv, energy_canonicalLift hreg, infPushforward_smul hE_inv hπ_eq]

end Equivariance

end CanonicalLift

/-! ### Non-vacuity witness on $\mathbb{R}^2 \to \mathbb{R}$ -/

section NonVacuityWitness

/-- Coordinate projection $\pi(x_0, x_1) = x_0$ on $\mathbb{R}^2$. -/
def witnessProj (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x 0

/-- Coercive $1$-strongly convex quadratic energy $E(x_0, x_1) = \frac{1}{2}(x_0^2 + x_1^2)$ on
$\mathbb{R}^2$. -/
noncomputable def witnessEnergy (x : EuclideanSpace ℝ (Fin 2)) : EReal :=
  (((1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) : ℝ) : EReal)

private lemma witnessProj_continuous : Continuous witnessProj :=
  PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0

private lemma witnessEnergy_toReal (x : EuclideanSpace ℝ (Fin 2)) :
    (witnessEnergy x).toReal = (1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) :=
  rfl

private lemma witness_dist_sq (x₀ x₁ : EuclideanSpace ℝ (Fin 2)) :
    dist x₀ x₁ ^ 2 = (x₀ 0 - x₁ 0) ^ 2 + (x₀ 1 - x₁ 1) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- `ConvexFiberRegularity` is jointly satisfied with modulus $\mu = 1$ by the coordinate
projection $\pi(x_0, x_1) = x_0$ and quadratic energy $E(x_0, x_1) = \frac{1}{2}(x_0^2 + x_1^2)$
on $\mathbb{R}^2$. -/
theorem witnessConvexFiberRegularity :
    ConvexFiberRegularity witnessProj witnessEnergy 1 where
  mu_pos := zero_lt_one
  ne_bot x := EReal.coe_ne_bot _
  isClosed_fiber y := isClosed_singleton.preimage witnessProj_continuous
  isGeodesicallyConvex_fiber y := by
    rw [Metric.isGeodesicallyConvex_iff]
    intro γ x₀ x₁ hγ hx₀ hx₁ t ht
    rw [hγ.eq_lineMap ht, AffineMap.lineMap_apply_module']
    change t * (x₁ 0 - x₀ 0) + x₀ 0 = y
    change x₀ 0 = y at hx₀
    change x₁ 0 = y at hx₁
    rw [hx₀, hx₁]
    ring
  lowerSemicontinuous := by
    have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
      PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
    have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
      PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
    have hreal : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
        (1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) := by
      fun_prop
    exact (continuous_coe_real_ereal.comp hreal).lowerSemicontinuous
  fiber_coercive y c := by
    refine Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2)))
      (r := Real.sqrt (2 * max c 0) + 1) |>.subset ?_
    rintro x ⟨_, hxc⟩
    rw [witnessEnergy, EReal.coe_le_coe_iff] at hxc
    have hnorm_sq : ‖x‖ ^ 2 ≤ 2 * max c 0 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      have hmax : c ≤ max c 0 := le_max_left c 0
      linarith
    have hnorm_le : ‖x‖ ≤ Real.sqrt (2 * max c 0) :=
      Real.le_sqrt_of_sq_le hnorm_sq
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith
  fiber_strongly_convex y := by
    intro γ x₀ x₁ hγ _ _ _ _ _ _ _ t ht
    rw [hγ.eq_lineMap ht, AffineMap.lineMap_apply_module', witnessEnergy,
      witnessEnergy_toReal, witnessEnergy_toReal, witness_dist_sq, EReal.coe_le_coe_iff]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    have hid :
        (1 / 2 : ℝ) * ((t * (x₁ 0 - x₀ 0) + x₀ 0) ^ 2 + (t * (x₁ 1 - x₀ 1) + x₀ 1) ^ 2) =
          (1 - t) * ((1 / 2 : ℝ) * (x₀ 0 ^ 2 + x₀ 1 ^ 2)) +
            t * ((1 / 2 : ℝ) * (x₁ 0 ^ 2 + x₁ 1 ^ 2)) -
              (1 / 2 : ℝ) * t * (1 - t) * ((x₀ 0 - x₁ 0) ^ 2 + (x₀ 1 - x₁ 1) ^ 2) := by
      ring
    linarith

/-- The infimal pushforward of the quadratic witness energy along coordinate projection is
$(\pi_! E)(y) = \frac{1}{2} y^2$. -/
theorem infPushforward_witness (y : ℝ) :
    infPushforward witnessProj witnessEnergy y = (((1 / 2 : ℝ) * y ^ 2 : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![y, 0]
    have hx : witnessProj x = y := rfl
    calc infPushforward witnessProj witnessEnergy y
        ≤ witnessEnergy x := infPushforward_le_of_eq witnessEnergy hx
      _ = (((1 / 2 : ℝ) * y ^ 2 : ℝ) : EReal) := by
          simp [witnessEnergy, x]
  · refine le_infPushforward fun x hx ↦ ?_
    change x 0 = y at hx
    rw [witnessEnergy, EReal.coe_le_coe_iff, hx]
    nlinarith [sq_nonneg (x 1)]

/-- The canonical minimizer section of the quadratic witness selects $s_E(y) = (y, 0)$. -/
theorem canonicalLift_witness (y : ℝ) (hy : infPushforward witnessProj witnessEnergy y ≠ ⊤) :
    canonicalLift witnessConvexFiberRegularity y hy = WithLp.toLp 2 ![y, 0] := by
  refine (eq_canonicalLift_of_mem_fiber_of_energy_eq witnessConvexFiberRegularity hy rfl ?_).symm
  rw [infPushforward_witness]
  simp [witnessEnergy]

end NonVacuityWitness

end Papers.arxiv_2607_06723
