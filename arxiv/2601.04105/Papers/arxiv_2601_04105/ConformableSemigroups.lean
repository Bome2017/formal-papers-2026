module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Khoulane, Aziz El Ghazouani,
   M'hamed El Omari, "Time Reparametrization and Chaotic Dynamics in Conformable
   $C_0$-Semigroups", arXiv:2601.04105, https://arxiv.org/abs/2601.04105. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalCalculus.Conformable
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.Analysis.Semigroups.Generator.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative

/-!
# Conformable Calculus, Nonlinear Time Clock, and $C_0$-$\alpha$-Semigroups

Formalizes the foundational conformable operators, the canonical conformable clock
$\psi(t) = t^\alpha / \alpha$, and conformable $C_0$-$\alpha$-semigroups with their
$\alpha$-generators from Sections 2 and 4.1–4.2 of Khoulane, El Ghazouani, and El Omari
(`arXiv:2601.04105`).

## Main declarations

* `conformableMeasure`, `conformableIntegral`, `hasConformableDerivAt_of_contDiffOn`,
  `conformableDeriv_eq_of_contDiffOn`:
  weighted conformable measure $d\mu_\alpha(\xi) = \xi^{\alpha - 1}\,d\xi$, conformable
  integral $\mathcal{I}_\alpha$, and $C^1((0, \infty))$ representation of $\mathcal{D}_t^\alpha$.
* `conformableClock`, `conformableClockInv`, `conformableClock_bijOn`,
  `canonical_factorization`, `canonical_factorization_existsUnique`,
  `conformableDifferentiableAt_iff_differentiableAt_comp_clockInv`,
  `conformableDeriv_eq_deriv_comp_clockInv`, `hasConformableDerivAt_iff_hasDerivAt_comp_clockInv`:
  the canonical conformable time map $\psi(t) = t^\alpha / \alpha$, its inverse
  $\psi^{-1}(s) = (\alpha s)^{1/\alpha}$, unique canonical factorization $f = g \circ \psi$,
  and equivalence between $\alpha$-conformable differentiability of $f$ and classical
  differentiability of $g = f \circ \psi^{-1}$.
* `ConformableSemigroup`, `ConformableC0Semigroup`, `expHalfSemigroup`, `shiftHalfSemigroup`,
  `alphaGeneratorDomain`, `alphaGenerator`, `alphaGenerator_one_eq_generator`:
  conformable $\alpha$-semigroups, strongly continuous $C_0$-$\alpha$-semigroups, the
  $\tfrac{1}{2}$-semigroup examples $\exp(2 t^{1/2} B)$ and $(S(t)f)(x) = f(x + 2 t^{1/2})$,
  the infinitesimal $\alpha$-generator $\mathcal{A}$, and the $\alpha = 1$ classical recovery.

## Source correspondence

* `Confshyon.tex` (`arXiv:2601.04105`):
  * Section 2.1 (L255–295): `conformableMeasure`, `conformableIntegral`,
    `hasConformableDerivAt_of_contDiffOn`, `conformableDeriv_eq_of_contDiffOn`.
  * Section 2.2 (L308–383): `ConformableSemigroup`, `expHalfSemigroup`, `shiftHalfSemigroup`,
    `ConformableC0Semigroup`, `alphaGeneratorDomain`, `alphaGenerator`,
    `alphaGenerator_one_eq_generator`.
  * Section 4.1 (Theorem 4, L514–528): `conformableClock`,
    `conformableClockInv`, `conformableClock_bijOn`, `canonical_factorization`,
    `canonical_factorization_existsUnique`.
  * Section 4.2 (Theorem 5, L561–582):
    `conformableDifferentiableAt_iff_differentiableAt_comp_clockInv`,
    `conformableDeriv_eq_deriv_comp_clockInv`, `hasConformableDerivAt_iff_hasDerivAt_comp_clockInv`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2601_04105

/-! ### 1. Conformable Integral, Weighted Measure, and Smooth Derivative Representation -/

section ConformableCalculus

/-- The weighted conformable measure $d\mu_\alpha(\xi) = \xi^{\alpha - 1}\,d\xi$ on an interval
or measurable subset $I \subseteq \mathbb{R}$. -/
def conformableMeasure (α : ℝ) (I : Set ℝ) : Measure ℝ :=
  (volume.restrict I).withDensity (fun ξ : ℝ ↦ ENNReal.ofReal (ξ ^ (α - 1)))

/-- Definitional unfolding for `conformableMeasure`. -/
theorem conformableMeasure_def (α : ℝ) (I : Set ℝ) :
    conformableMeasure α I =
      (volume.restrict I).withDensity (fun ξ : ℝ ↦ ENNReal.ofReal (ξ ^ (α - 1))) := rfl

/-- The conformable integral of order $\alpha$ on $(a, t]$:
$(\mathcal{I}_\alpha g)(t) = \int_a^t g(\xi)\,\xi^{\alpha - 1}\,d\xi$. -/
def conformableIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ) (g : ℝ → E) (a t : ℝ) : E :=
  ∫ ξ in Set.Ioc a t, ξ ^ (α - 1) • g ξ

/-- Definitional unfolding for `conformableIntegral`. -/
theorem conformableIntegral_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ) (g : ℝ → E) (a t : ℝ) :
    conformableIntegral α g a t = ∫ ξ in Set.Ioc a t, ξ ^ (α - 1) • g ξ := rfl

/-- On $a \le t$, `conformableIntegral` equals the Bochner interval integral on `a..t`. -/
theorem conformableIntegral_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (α : ℝ) (g : ℝ → E) {a t : ℝ} (hat : a ≤ t) :
    conformableIntegral α g a t = ∫ ξ in a..t, ξ ^ (α - 1) • g ξ := by
  rw [conformableIntegral_def, intervalIntegral.integral_of_le hat]

/-- Scalar complex-valued form of `conformableIntegral`. -/
theorem conformableIntegral_complex_apply (α : ℝ) (g : ℝ → ℂ) (a t : ℝ) :
    conformableIntegral α g a t = ∫ ξ in Set.Ioc a t, g ξ * (ξ ^ (α - 1) : ℝ) := by
  rw [conformableIntegral_def]
  refine setIntegral_congr_fun measurableSet_Ioc fun ξ _ ↦ ?_
  rw [Complex.real_smul, mul_comm]

/-- For $v \in C^1((0, \infty))$ and $t > 0$, $v$ has order-$\alpha$ conformable derivative
$t^{1 - \alpha} \cdot v'(t)$ at $t$. -/
theorem hasConformableDerivAt_of_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α t : ℝ} (ht : 0 < t) {v : ℝ → E} (hv : ContDiffOn ℝ 1 v (Set.Ioi (0 : ℝ))) :
    HasConformableDerivAt α v (t ^ (1 - α) • deriv v t) t := by
  have hdiff : DifferentiableAt ℝ v t :=
    (hv.differentiableOn one_ne_zero).differentiableAt (Ioi_mem_nhds ht)
  exact hdiff.hasDerivAt.hasConformableDerivAt α ht

/-- For $v \in C^1((0, \infty))$ and $t > 0$, the order-$\alpha$ conformable derivative equals
$t^{1 - \alpha} \cdot v'(t)$. -/
theorem conformableDeriv_eq_of_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α t : ℝ} (ht : 0 < t) {v : ℝ → E} (hv : ContDiffOn ℝ 1 v (Set.Ioi (0 : ℝ))) :
    conformableDeriv α v t = t ^ (1 - α) • deriv v t :=
  (hasConformableDerivAt_of_contDiffOn ht hv).conformableDeriv

/-- Scalar real-valued form of `conformableDeriv_eq_of_contDiffOn`. -/
theorem conformableDeriv_real_eq_of_contDiffOn {α t : ℝ} (ht : 0 < t) {v : ℝ → ℝ}
    (hv : ContDiffOn ℝ 1 v (Set.Ioi (0 : ℝ))) :
    conformableDeriv α v t = t ^ (1 - α) * deriv v t := by
  simpa [smul_eq_mul] using conformableDeriv_eq_of_contDiffOn (α := α) ht hv

/-- Complex-valued scalar form of `conformableDeriv_eq_of_contDiffOn`. -/
theorem conformableDeriv_complex_eq_of_contDiffOn {α t : ℝ} (ht : 0 < t) {v : ℝ → ℂ}
    (hv : ContDiffOn ℝ 1 v (Set.Ioi (0 : ℝ))) :
    conformableDeriv α v t = (t ^ (1 - α) : ℝ) * deriv v t := by
  rw [conformableDeriv_eq_of_contDiffOn ht hv, Complex.real_smul]

end ConformableCalculus

/-! ### 2. Conformable Time Clock and Reparametrization Calculus -/

section ConformableClock

/-- The canonical conformable time map $\psi(t) = t^\alpha / \alpha$. -/
def conformableClock (α t : ℝ) : ℝ :=
  t ^ α / α

/-- Definitional unfolding for `conformableClock`. -/
theorem conformableClock_def (α t : ℝ) :
    conformableClock α t = t ^ α / α := rfl

/-- Pointwise evaluation for `conformableClock`. -/
@[grind =]
theorem conformableClock_apply (α t : ℝ) :
    conformableClock α t = t ^ α / α := rfl

/-- The inverse conformable time map $\psi^{-1}(s) = (\alpha s)^{1/\alpha}$. -/
def conformableClockInv (α s : ℝ) : ℝ :=
  (α * s) ^ (1 / α)

/-- Definitional unfolding for `conformableClockInv`. -/
theorem conformableClockInv_def (α s : ℝ) :
    conformableClockInv α s = (α * s) ^ (1 / α) := rfl

/-- Pointwise evaluation for `conformableClockInv`. -/
@[grind =]
theorem conformableClockInv_apply (α s : ℝ) :
    conformableClockInv α s = (α * s) ^ (1 / α) := rfl

/-- At $t = 0$ with $\alpha > 0$, $\psi(0) = 0$. -/
@[simp]
theorem conformableClock_zero {α : ℝ} (hα : 0 < α) :
    conformableClock α 0 = 0 := by
  simp [conformableClock_apply, Real.zero_rpow hα.ne']

/-- At $s = 0$ with $\alpha > 0$, $\psi^{-1}(0) = 0$. -/
@[simp]
theorem conformableClockInv_zero {α : ℝ} (hα : 0 < α) :
    conformableClockInv α 0 = 0 := by
  simp [conformableClockInv_apply, Real.zero_rpow (inv_ne_zero hα.ne')]

/-- For $\alpha = 1$, $\psi(t) = t$. -/
@[simp]
theorem conformableClock_one (t : ℝ) :
    conformableClock 1 t = t := by
  simp [conformableClock_apply]

/-- For $\alpha = 1$, $\psi^{-1}(s) = s$. -/
@[simp]
theorem conformableClockInv_one (s : ℝ) :
    conformableClockInv 1 s = s := by
  simp [conformableClockInv_apply]

/-- Nonnegativity of $\psi(t)$ for $\alpha > 0$ and $t \ge 0$. -/
theorem conformableClock_nonneg {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) :
    0 ≤ conformableClock α t :=
  div_nonneg (Real.rpow_nonneg ht α) hα.le

/-- Positivity of $\psi(t)$ for $\alpha > 0$ and $t > 0$. -/
theorem conformableClock_pos {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    0 < conformableClock α t :=
  div_pos (Real.rpow_pos_of_pos ht α) hα

/-- Nonnegativity of $\psi^{-1}(s)$ for $\alpha > 0$ and $s \ge 0$. -/
theorem conformableClockInv_nonneg {α s : ℝ} (hα : 0 < α) (hs : 0 ≤ s) :
    0 ≤ conformableClockInv α s :=
  Real.rpow_nonneg (mul_nonneg hα.le hs) _

/-- Positivity of $\psi^{-1}(s)$ for $\alpha > 0$ and $s > 0$. -/
theorem conformableClockInv_pos {α s : ℝ} (hα : 0 < α) (hs : 0 < s) :
    0 < conformableClockInv α s :=
  Real.rpow_pos_of_pos (mul_pos hα hs) _

/-- Left inverse identity $\psi^{-1}(\psi(t)) = t$ for $\alpha > 0$ and $t \ge 0$. -/
@[simp]
theorem conformableClockInv_conformableClock {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) :
    conformableClockInv α (conformableClock α t) = t := by
  simp only [conformableClockInv_apply, conformableClock_apply]
  rw [mul_div_cancel₀ _ hα.ne', ← Real.rpow_mul ht, mul_one_div_cancel hα.ne', Real.rpow_one]

/-- Right inverse identity $\psi(\psi^{-1}(s)) = s$ for $\alpha > 0$ and $s \ge 0$. -/
@[simp]
theorem conformableClock_conformableClockInv {α s : ℝ} (hα : 0 < α) (hs : 0 ≤ s) :
    conformableClock α (conformableClockInv α s) = s := by
  simp only [conformableClock_apply, conformableClockInv_apply]
  have hmul : 0 ≤ α * s := mul_nonneg hα.le hs
  rw [← Real.rpow_mul hmul, one_div_mul_cancel hα.ne', Real.rpow_one, mul_div_cancel_left₀ _ hα.ne']

/-- $\psi$ is strictly increasing on $[0, \infty)$ for $\alpha > 0$. -/
theorem conformableClock_strictMonoOn {α : ℝ} (hα : 0 < α) :
    StrictMonoOn (conformableClock α) (Set.Ici (0 : ℝ)) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  exact div_lt_div_of_pos_right (Real.rpow_lt_rpow ht₁ hlt hα) hα

/-- $\psi$ is continuous on $[0, \infty)$ for $\alpha > 0$. -/
theorem conformableClock_continuousOn {α : ℝ} (hα : 0 < α) :
    ContinuousOn (conformableClock α) (Set.Ici (0 : ℝ)) := by
  intro t ht
  exact ((Real.continuousAt_rpow_const t α (Or.inr hα.le)).div_const α).continuousWithinAt

/-- $\psi^{-1}$ is continuous on $[0, \infty)$ for $\alpha > 0$. -/
theorem conformableClockInv_continuousOn {α : ℝ} (hα : 0 < α) :
    ContinuousOn (conformableClockInv α) (Set.Ici (0 : ℝ)) := by
  intro s hs
  have h1 : ContinuousAt (fun u : ℝ ↦ (α * u) ^ (1 / α)) s :=
    (Real.continuousAt_rpow_const (α * s) (1 / α) (Or.inr (one_div_pos.mpr hα).le)).comp
      (continuousAt_const.mul continuousAt_id)
  exact h1.continuousWithinAt

/-- $\psi$ is a bijection from $[0, \infty)$ onto $[0, \infty)$ for $\alpha > 0$. -/
theorem conformableClock_bijOn {α : ℝ} (hα : 0 < α) :
    Set.BijOn (conformableClock α) (Set.Ici (0 : ℝ)) (Set.Ici (0 : ℝ)) := by
  refine ⟨fun t ht ↦ conformableClock_nonneg hα ht, ?_, ?_⟩
  · intro t₁ ht₁ t₂ ht₂ heq
    have h1 := congrArg (conformableClockInv α) heq
    rwa [conformableClockInv_conformableClock hα ht₁,
      conformableClockInv_conformableClock hα ht₂] at h1
  · intro s hs
    exact ⟨conformableClockInv α s, conformableClockInv_nonneg hα hs,
      conformableClock_conformableClockInv hα hs⟩

/-- Derivative of the conformable clock $\psi(t) = t^\alpha / \alpha$ at $t > 0$ is
$t^{\alpha - 1}$. -/
theorem hasDerivAt_conformableClock {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    HasDerivAt (conformableClock α) (t ^ (α - 1)) t := by
  have hd : HasDerivAt (fun u : ℝ ↦ u ^ α / α) ((α * t ^ (α - 1)) / α) t :=
    (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).div_const α
  rwa [mul_div_cancel_left₀ _ hα.ne'] at hd

/-- Derivative of the inverse conformable clock $\psi^{-1}(s) = (\alpha s)^{1/\alpha}$ at $s > 0$
is $(\alpha s)^{1/\alpha - 1}$. -/
theorem hasDerivAt_conformableClockInv {α s : ℝ} (hα : 0 < α) (hs : 0 < s) :
    HasDerivAt (conformableClockInv α) ((α * s) ^ (1 / α - 1)) s := by
  have hpos : (α * s) ≠ 0 := (mul_pos hα hs).ne'
  have h1 : HasDerivAt (fun u : ℝ ↦ (α * u) ^ (1 / α))
      ((1 / α) * (α * s) ^ (1 / α - 1) * (α * 1)) s :=
    HasDerivAt.comp s (Real.hasDerivAt_rpow_const (Or.inl hpos))
      ((hasDerivAt_id s).const_mul α)
  have hsimp : (1 / α) * (α * s) ^ (1 / α - 1) * (α * 1) = (α * s) ^ (1 / α - 1) := by
    field_simp [hα.ne']
  rwa [hsimp] at h1

/-- **Canonical factorization through the conformable clock** (`thm:canonical-factorization`):
for any $\alpha > 0$ and any $f : \mathbb{R} \to Y$, $g(s) = f((\alpha s)^{1/\alpha})$ is the
unique function on $[0, \infty)$ satisfying $f(t) = g(t^\alpha / \alpha)$ for all $t \ge 0$. -/
theorem canonical_factorization {Y : Type*} {α : ℝ} (hα : 0 < α) (f : ℝ → Y) :
    (∀ t : ℝ, 0 ≤ t → f t = (fun s : ℝ ↦ f (conformableClockInv α s)) (conformableClock α t)) ∧
      ∀ g : ℝ → Y, (∀ t : ℝ, 0 ≤ t → f t = g (conformableClock α t)) →
        ∀ s : ℝ, 0 ≤ s → g s = f (conformableClockInv α s) := by
  refine ⟨fun t ht ↦ ?_, fun g hg s hs ↦ ?_⟩
  · dsimp only
    rw [conformableClockInv_conformableClock hα ht]
  · calc
      g s = g (conformableClock α (conformableClockInv α s)) := by
        rw [conformableClock_conformableClockInv hα hs]
      _ = f (conformableClockInv α s) :=
        (hg (conformableClockInv α s) (conformableClockInv_nonneg hα hs)).symm

/-- **Canonical factorization through the conformable clock** (`thm:canonical-factorization`,
`ExistsUnique` form on $[0, \infty)$): for any $\alpha > 0$ and any $f : [0, \infty) \to Y$,
there exists a unique function $g : [0, \infty) \to Y$ such that $f(t) = g(t^\alpha / \alpha)$
for all $t \ge 0$. -/
theorem canonical_factorization_existsUnique {Y : Type*} {α : ℝ} (hα : 0 < α)
    (f : Set.Ici (0 : ℝ) → Y) :
    ∃! g : Set.Ici (0 : ℝ) → Y,
      ∀ t : Set.Ici (0 : ℝ),
        f t = g ⟨conformableClock α (t : ℝ), conformableClock_nonneg hα t.2⟩ := by
  refine ⟨fun s : Set.Ici (0 : ℝ) ↦
    f ⟨conformableClockInv α (s : ℝ), conformableClockInv_nonneg hα s.2⟩, ?_, ?_⟩
  · intro t
    congr 1
    ext
    exact (conformableClockInv_conformableClock hα t.2).symm
  · intro g hg
    ext s
    have h := hg ⟨conformableClockInv α (s : ℝ), conformableClockInv_nonneg hα s.2⟩
    simp only [conformableClock_conformableClockInv hα s.2, Subtype.coe_eta] at h
    exact h.symm

/-- **Conformable differentiability via time change** (`thm:diff-timechange`, equivalence):
for $\alpha > 0$, $t > 0$, and $g(s) = f((\alpha s)^{1/\alpha})$, $f$ is $\alpha$-conformably
differentiable at $t$ if and only if $g$ is classically differentiable at $s = t^\alpha / \alpha$.
-/
theorem conformableDifferentiableAt_iff_differentiableAt_comp_clockInv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (f : ℝ → E) :
    ConformableDifferentiableAt α f t ↔
      DifferentiableAt ℝ (fun s : ℝ ↦ f (conformableClockInv α s)) (conformableClock α t) := by
  set g : ℝ → E := fun s ↦ f (conformableClockInv α s)
  set s₀ : ℝ := conformableClock α t
  have hs₀ : 0 < s₀ := conformableClock_pos hα ht
  rw [conformableDifferentiableAt_iff_differentiableAt ht]
  constructor
  · intro hf
    have hg_eq : g = f ∘ conformableClockInv α := rfl
    rw [hg_eq]
    refine DifferentiableAt.comp s₀ ?_ (hasDerivAt_conformableClockInv hα hs₀).differentiableAt
    rwa [conformableClockInv_conformableClock hα ht.le]
  · intro hg
    have hf_ev : f =ᶠ[𝓝 t] g ∘ conformableClock α := by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      dsimp only [Function.comp_apply, g]
      rw [conformableClockInv_conformableClock hα hu.le]
    rw [hf_ev.differentiableAt_iff]
    exact DifferentiableAt.comp t hg (hasDerivAt_conformableClock hα ht).differentiableAt

/-- **Conformable derivative via time change** (`thm:diff-timechange`, derivative identity):
for $\alpha > 0$, $t > 0$, and $g(s) = f((\alpha s)^{1/\alpha})$,
$\mathcal{D}_t^\alpha f(t) = g'(t^\alpha / \alpha)$. -/
theorem conformableDeriv_eq_deriv_comp_clockInv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (f : ℝ → E) :
    conformableDeriv α f t =
      deriv (fun s : ℝ ↦ f (conformableClockInv α s)) (conformableClock α t) := by
  set g : ℝ → E := fun s ↦ f (conformableClockInv α s)
  set s₀ : ℝ := conformableClock α t
  by_cases hg : DifferentiableAt ℝ g s₀
  · have hf_ev : f =ᶠ[𝓝 t] g ∘ conformableClock α := by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      dsimp only [Function.comp_apply, g]
      rw [conformableClockInv_conformableClock hα hu.le]
    have hd_comp : HasDerivAt (g ∘ conformableClock α)
        (t ^ (α - 1) • deriv g s₀) t :=
      HasDerivAt.scomp t hg.hasDerivAt (hasDerivAt_conformableClock hα ht)
    have hd_f : HasDerivAt f (t ^ (α - 1) • deriv g s₀) t :=
      hd_comp.congr_of_eventuallyEq hf_ev
    have hcd := (hd_f.hasConformableDerivAt α ht).conformableDeriv
    rwa [smul_smul, ← Real.rpow_add ht, sub_add_sub_cancel', sub_self,
      Real.rpow_zero, one_smul] at hcd
  · have hnc : ¬ ConformableDifferentiableAt α f t := fun hc ↦
      hg ((conformableDifferentiableAt_iff_differentiableAt_comp_clockInv hα ht f).mp hc)
    rw [conformableDeriv_zero_of_not_conformableDifferentiableAt hnc,
      deriv_zero_of_not_differentiableAt hg]

/-- **Conformable derivative via time change** (`thm:diff-timechange`, `HasConformableDerivAt` /
`HasDerivAt` equivalence): for $\alpha > 0$, $t > 0$, and $g(s) = f((\alpha s)^{1/\alpha})$,
`HasConformableDerivAt α f d t` holds if and only if `HasDerivAt g d (t^\alpha / \alpha)`. -/
theorem hasConformableDerivAt_iff_hasDerivAt_comp_clockInv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (f : ℝ → E) (d : E) :
    HasConformableDerivAt α f d t ↔
      HasDerivAt (fun s : ℝ ↦ f (conformableClockInv α s)) d (conformableClock α t) := by
  constructor
  · intro hf
    have hdiff : DifferentiableAt ℝ (fun s : ℝ ↦ f (conformableClockInv α s))
        (conformableClock α t) :=
      (conformableDifferentiableAt_iff_differentiableAt_comp_clockInv hα ht f).mp
        hf.conformableDifferentiableAt
    have hd : deriv (fun s : ℝ ↦ f (conformableClockInv α s)) (conformableClock α t) = d := by
      rw [← conformableDeriv_eq_deriv_comp_clockInv hα ht f]
      exact hf.conformableDeriv
    simpa [hd] using hdiff.hasDerivAt
  · intro hg
    have hcd : ConformableDifferentiableAt α f t :=
      (conformableDifferentiableAt_iff_differentiableAt_comp_clockInv hα ht f).mpr
        hg.differentiableAt
    have hd : conformableDeriv α f t = d := by
      rw [conformableDeriv_eq_deriv_comp_clockInv hα ht f]
      exact hg.deriv
    simpa [hd] using hcd.hasConformableDerivAt

end ConformableClock

/-! ### 3. Conformable $\alpha$-Semigroups, $C_0$-$\alpha$-Semigroups, and Examples -/

section ConformableSemigroupDefs

/-- The nonnegative real power $r^{1/\alpha}$ in $\mathbb{R}_{\ge 0}$. -/
def conformablePow (α : ℝ) (r : ℝ≥0) : ℝ≥0 :=
  ⟨(r : ℝ) ^ (1 / α), Real.rpow_nonneg r.2 _⟩

/-- Coercion to `ℝ` of `conformablePow`. -/
@[simp]
theorem coe_conformablePow (α : ℝ) (r : ℝ≥0) :
    ((conformablePow α r : ℝ≥0) : ℝ) = (r : ℝ) ^ (1 / α) := rfl

/-- At $\alpha = 1$, `conformablePow 1 r = r`. -/
@[simp]
theorem conformablePow_one (r : ℝ≥0) :
    conformablePow 1 r = r := by
  ext
  simp

/-- At $r = 0$ with $\alpha > 0$, `conformablePow α 0 = 0`. -/
@[simp]
theorem conformablePow_zero {α : ℝ} (hα : 0 < α) :
    conformablePow α 0 = 0 := by
  ext
  simp [Real.zero_rpow (inv_ne_zero hα.ne')]

/-- The conformable time addition $(r + q)^{1/\alpha}$ in $\mathbb{R}_{\ge 0}$. -/
def conformableAdd (α : ℝ) (r q : ℝ≥0) : ℝ≥0 :=
  conformablePow α (r + q)

/-- Definitional unfolding for `conformableAdd`. -/
theorem conformableAdd_def (α : ℝ) (r q : ℝ≥0) :
    conformableAdd α r q = conformablePow α (r + q) := rfl

/-- Coercion to `ℝ` of `conformableAdd`. -/
@[simp]
theorem coe_conformableAdd (α : ℝ) (r q : ℝ≥0) :
    ((conformableAdd α r q : ℝ≥0) : ℝ) = ((r : ℝ) + (q : ℝ)) ^ (1 / α) := rfl

/-- At $\alpha = 1$, `conformableAdd 1 r q = r + q`. -/
@[simp]
theorem conformableAdd_one (r q : ℝ≥0) :
    conformableAdd 1 r q = r + q := by
  ext
  simp

/-- A conformable $\alpha$-semigroup of bounded $\mathbb{K}$-linear operators on a normed space
$X$: $S(0) = \mathrm{Id}$ and $S((r + q)^{1/\alpha}) = S(r^{1/\alpha})\,S(q^{1/\alpha})$ for all
$r, q \ge 0$. -/
structure ConformableSemigroup (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    (α : ℝ) (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X] where
  /-- The operator $S(t) \in \mathcal{L}(X)$ at conformable time $t \ge 0$. -/
  toFun : ℝ≥0 → X →L[𝕜] X
  /-- Identity at $t = 0$: $S(0) = \mathrm{Id}$. -/
  map_zero' : toFun 0 = ContinuousLinearMap.id 𝕜 X
  /-- Conformable semigroup law: $S((r + q)^{1/\alpha}) = S(r^{1/\alpha}) \circ S(q^{1/\alpha})$. -/
  map_conformable_add' : ∀ r q : ℝ≥0,
    toFun (conformableAdd α r q) =
      (toFun (conformablePow α r)).comp (toFun (conformablePow α q))

namespace ConformableSemigroup

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {α : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

instance instFunLike : FunLike (ConformableSemigroup 𝕜 α X) ℝ≥0 (X →L[𝕜] X) where
  coe := toFun
  coe_injective := by
    rintro ⟨⟩ ⟨⟩ h
    congr

@[ext]
theorem ext {S T : ConformableSemigroup 𝕜 α X} (h : ∀ t, S t = T t) : S = T :=
  DFunLike.ext _ _ h

/-- $S(0) = \mathrm{Id}$. -/
@[simp]
theorem map_zero (S : ConformableSemigroup 𝕜 α X) :
    S 0 = ContinuousLinearMap.id 𝕜 X :=
  S.map_zero'

/-- Pointwise form of `ConformableSemigroup.map_zero`. -/
theorem map_zero_apply (S : ConformableSemigroup 𝕜 α X) (x : X) :
    S 0 x = x := by
  rw [S.map_zero]
  rfl

/-- Conformable semigroup composition law:
$S((r + q)^{1/\alpha}) = S(r^{1/\alpha}) \circ S(q^{1/\alpha})$. -/
theorem map_conformable_add (S : ConformableSemigroup 𝕜 α X) (r q : ℝ≥0) :
    S (conformableAdd α r q) = (S (conformablePow α r)).comp (S (conformablePow α q)) :=
  S.map_conformable_add' r q

/-- Pointwise form of `ConformableSemigroup.map_conformable_add`. -/
theorem map_conformable_add_apply (S : ConformableSemigroup 𝕜 α X) (r q : ℝ≥0) (x : X) :
    S (conformableAdd α r q) x = S (conformablePow α r) (S (conformablePow α q) x) := by
  rw [S.map_conformable_add]
  rfl

/-- At $\alpha = 1$, a conformable $1$-semigroup satisfies the classical semigroup law
$S(r + q) = S(r) \circ S(q)$. -/
theorem map_add_of_one (S : ConformableSemigroup 𝕜 1 X) (r q : ℝ≥0) :
    S (r + q) = (S r).comp (S q) := by
  simpa using S.map_conformable_add r q

end ConformableSemigroup

/-- A strongly continuous conformable $\alpha$-semigroup ($C_0$-$\alpha$-semigroup) on $X$:
an $\alpha$-semigroup satisfying $\lim_{t \to 0^+} S(t) x = x$ for every $x \in X$. -/
structure ConformableC0Semigroup (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    (α : ℝ) (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    extends ConformableSemigroup 𝕜 α X where
  /-- Strong continuity at $t = 0$: $\lim_{t \to 0^+} S(t)x = x$. -/
  continuousAt_zero' : ∀ x : X, ContinuousAt (fun t : ℝ≥0 ↦ toFun t x) 0

namespace ConformableC0Semigroup

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {α : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

instance instFunLike : FunLike (ConformableC0Semigroup 𝕜 α X) ℝ≥0 (X →L[𝕜] X) where
  coe S := S.toConformableSemigroup
  coe_injective := by
    intro S T h
    cases S with
    | mk S hS =>
      cases T with
      | mk T hT =>
        have hST : S = T := DFunLike.ext S T (fun t ↦ congrFun h t)
        cases hST
        congr

@[ext]
theorem ext {S T : ConformableC0Semigroup 𝕜 α X} (h : ∀ t, S t = T t) : S = T :=
  DFunLike.ext _ _ h

/-- Coercion to `ConformableSemigroup`. -/
@[simp]
theorem toConformableSemigroup_apply (S : ConformableC0Semigroup 𝕜 α X) (t : ℝ≥0) :
    S.toConformableSemigroup t = S t := rfl

/-- Strong continuity at $0$ for a $C_0$-$\alpha$-semigroup. -/
theorem continuousAt_zero (S : ConformableC0Semigroup 𝕜 α X) (x : X) :
    ContinuousAt (fun t : ℝ≥0 ↦ S t x) 0 :=
  S.continuousAt_zero' x

/-- Tendsto form of `ConformableC0Semigroup.continuousAt_zero`. -/
theorem continuousAt_zero_tendsto (S : ConformableC0Semigroup 𝕜 α X) (x : X) :
    Filter.Tendsto (fun t : ℝ≥0 ↦ S t x) (nhds 0) (nhds x) := by
  have h := (S.continuousAt_zero x).tendsto
  rw [← S.toConformableSemigroup_apply, S.toConformableSemigroup.map_zero] at h
  simpa using h

/-- For $\alpha = 1$ over $\mathbb{R}$, a `ConformableC0Semigroup ℝ 1 X` yields a
`TauCeti.Semigroups.StronglyContinuousSemigroup X`. -/
def toStronglyContinuousSemigroup {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : ConformableC0Semigroup ℝ 1 Y) :
    TauCeti.Semigroups.StronglyContinuousSemigroup Y where
  toFun := S
  map_zero' := S.map_zero
  map_add' := S.map_add_of_one
  continuousAt_zero' := S.continuousAt_zero

/-- For $\alpha = 1$ over $\mathbb{R}$, a `TauCeti.Semigroups.StronglyContinuousSemigroup X` yields
a `ConformableC0Semigroup ℝ 1 X`. -/
def ofStronglyContinuousSemigroup {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup Y) :
    ConformableC0Semigroup ℝ 1 Y where
  toFun := S
  map_zero' := S.map_zero
  map_conformable_add' r q := by simp [S.map_add]
  continuousAt_zero' := S.continuousAt_zero

end ConformableC0Semigroup

end ConformableSemigroupDefs

/-! ### 4. Concrete $\tfrac{1}{2}$-Semigroup Examples (Section 2.2) -/

section Examples

private lemma one_div_one_div_two : (1 : ℝ) / (1 / 2 : ℝ) = 2 := by norm_num

/-- **Example 1** (`Confshyon.tex:326-345`): for any bounded operator $B \in \mathcal{L}(X)$ on a
Banach space $X$, $S(t) = \exp(2 t^{1/2} B)$ defines a $C_0$-$\tfrac{1}{2}$-semigroup. -/
def expHalfSemigroup {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (B : X →L[𝕜] X) : ConformableC0Semigroup 𝕜 (1 / 2) X where
  toFun t := NormedSpace.exp ((algebraMap ℝ 𝕜 (2 * Real.sqrt (t : ℝ))) • B)
  map_zero' := by
    simp [NormedSpace.exp_zero, ContinuousLinearMap.one_def]
  map_conformable_add' r q := by
    simp only [coe_conformableAdd, coe_conformablePow, one_div_one_div_two, Real.rpow_two,
      Real.sqrt_sq (NNReal.coe_nonneg r), Real.sqrt_sq (NNReal.coe_nonneg q),
      Real.sqrt_sq (add_nonneg (NNReal.coe_nonneg r) (NNReal.coe_nonneg q))]
    have harg : (algebraMap ℝ 𝕜 (2 * ((r : ℝ) + (q : ℝ)))) =
        algebraMap ℝ 𝕜 (2 * (r : ℝ)) + algebraMap ℝ 𝕜 (2 * (q : ℝ)) := by
      rw [← map_add]
      congr 1
      ring
    let +nondep : NormedAlgebra ℚ (X →L[𝕜] X) := .restrictScalars ℚ 𝕜 _
    have hcomm : Commute ((algebraMap ℝ 𝕜 (2 * (r : ℝ))) • B)
        ((algebraMap ℝ 𝕜 (2 * (q : ℝ))) • B) :=
      (Commute.refl B).smul_left _ |>.smul_right _
    rw [harg, ← ContinuousLinearMap.mul_def, ← NormedSpace.exp_add_of_commute hcomm, add_smul]
  continuousAt_zero' x := by
    let +nondep : NormedAlgebra ℚ (X →L[𝕜] X) := .restrictScalars ℚ 𝕜 _
    have hcont : Continuous
        (fun t : ℝ≥0 ↦ NormedSpace.exp ((algebraMap ℝ 𝕜 (2 * Real.sqrt (t : ℝ))) • B) x) := by
      fun_prop
    simpa [NormedSpace.exp_zero] using hcont.continuousAt

/-- Evaluation formula for `expHalfSemigroup`. -/
@[simp]
theorem expHalfSemigroup_apply {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (B : X →L[𝕜] X) (t : ℝ≥0) :
    expHalfSemigroup B t = NormedSpace.exp ((algebraMap ℝ 𝕜 (2 * Real.sqrt (t : ℝ))) • B) := rfl

/-- **Example 2** (`Confshyon.tex:350-356`): on $X = C_b([0, \infty), \mathbb{R})$ endowed with the
supremum norm, $(S(t)f)(x) = f(x + 2 t^{1/2})$ defines a $\tfrac{1}{2}$-semigroup of bounded
linear operators. -/
def shiftHalfSemigroup :
    ConformableSemigroup ℝ (1 / 2) (BoundedContinuousFunction (Set.Ici (0 : ℝ)) ℝ) where
  toFun t := LinearMap.mkContinuous
    { toFun := fun f ↦
        { toFun := fun x ↦ f ⟨(x : ℝ) + 2 * Real.sqrt (t : ℝ),
            Set.mem_Ici.mpr (add_nonneg x.2 (by positivity))⟩
          continuous_toFun :=
            f.continuous.comp (Continuous.subtype_mk
              (continuous_subtype_val.add continuous_const) _)
          map_bounded' :=
            ⟨f.map_bounded'.choose, fun _ _ ↦ f.map_bounded'.choose_spec _ _⟩ }
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun f ↦ by
      rw [one_mul, BoundedContinuousFunction.norm_le (norm_nonneg f)]
      intro x
      exact f.norm_coe_le_norm ⟨(x : ℝ) + 2 * Real.sqrt (t : ℝ),
        Set.mem_Ici.mpr (add_nonneg x.2 (by positivity))⟩
  map_zero' := by
    ext f x
    simp
  map_conformable_add' r q := by
    ext f x
    simp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
      BoundedContinuousFunction.coe_mk, ContinuousLinearMap.comp_apply,
      coe_conformableAdd, coe_conformablePow, one_div_one_div_two, Real.rpow_two,
      Real.sqrt_sq (NNReal.coe_nonneg r), Real.sqrt_sq (NNReal.coe_nonneg q),
      Real.sqrt_sq (add_nonneg (NNReal.coe_nonneg r) (NNReal.coe_nonneg q))]
    congr 1
    ext
    dsimp only
    ring

/-- Pointwise evaluation formula for `shiftHalfSemigroup`. -/
@[simp]
theorem shiftHalfSemigroup_apply (t : ℝ≥0)
    (f : BoundedContinuousFunction (Set.Ici (0 : ℝ)) ℝ) (x : Set.Ici (0 : ℝ)) :
    shiftHalfSemigroup t f x = f ⟨(x : ℝ) + 2 * Real.sqrt (t : ℝ),
      Set.mem_Ici.mpr (add_nonneg x.2 (by positivity))⟩ := rfl

end Examples

/-! ### 5. Infinitesimal $\alpha$-Generator of a Conformable Semigroup -/

section AlphaGenerator

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  {α : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The conformable generator difference quotient $(t^\alpha / \alpha)^{-1} \cdot (S(t)x - x)$
at conformable time $t \in \mathbb{R}_{\ge 0}$. -/
def alphaGeneratorQuot (S : ConformableSemigroup 𝕜 α X) (x : X) (t : ℝ≥0) : X :=
  (algebraMap ℝ 𝕜 (conformableClock α (t : ℝ)))⁻¹ • (S t x - x)

/-- Definitional unfolding for `alphaGeneratorQuot`. -/
theorem alphaGeneratorQuot_def (S : ConformableSemigroup 𝕜 α X) (x : X) (t : ℝ≥0) :
    alphaGeneratorQuot S x t =
      (algebraMap ℝ 𝕜 (conformableClock α (t : ℝ)))⁻¹ • (S t x - x) := rfl

private theorem alphaGeneratorQuot_tendsto_add (S : ConformableSemigroup 𝕜 α X) {x y Ax Ay : X}
    (hx : Filter.Tendsto (alphaGeneratorQuot S x) (nhdsWithin 0 (Set.Ioi 0)) (nhds Ax))
    (hy : Filter.Tendsto (alphaGeneratorQuot S y) (nhdsWithin 0 (Set.Ioi 0)) (nhds Ay)) :
    Filter.Tendsto (alphaGeneratorQuot S (x + y)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (Ax + Ay)) := by
  have heq : alphaGeneratorQuot S (x + y) =
      fun t ↦ alphaGeneratorQuot S x t + alphaGeneratorQuot S y t := by
    ext t
    simp only [alphaGeneratorQuot_def, map_add, add_sub_add_comm, smul_add]
  rw [heq]
  exact hx.add hy

private theorem alphaGeneratorQuot_tendsto_smul (S : ConformableSemigroup 𝕜 α X) (c : 𝕜)
    {x Ax : X}
    (hx : Filter.Tendsto (alphaGeneratorQuot S x) (nhdsWithin 0 (Set.Ioi 0)) (nhds Ax)) :
    Filter.Tendsto (alphaGeneratorQuot S (c • x)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (c • Ax)) := by
  have heq : alphaGeneratorQuot S (c • x) = fun t ↦ c • alphaGeneratorQuot S x t := by
    ext t
    simp only [alphaGeneratorQuot_def, map_smul, ← smul_sub, smul_comm c]
  rw [heq]
  exact hx.const_smul c

/-- The domain $D(\mathcal{A})$ of the $\alpha$-generator of a conformable $\alpha$-semigroup,
as a $\mathbb{K}$-submodule of $X$. -/
def alphaGeneratorDomain (S : ConformableSemigroup 𝕜 α X) : Submodule 𝕜 X where
  carrier := {x : X | ∃ Ax : X,
    Filter.Tendsto (alphaGeneratorQuot S x) (nhdsWithin 0 (Set.Ioi 0)) (nhds Ax)}
  add_mem' := by
    rintro x y ⟨Ax, hAx⟩ ⟨Ay, hAy⟩
    exact ⟨Ax + Ay, alphaGeneratorQuot_tendsto_add S hAx hAy⟩
  zero_mem' := by
    refine ⟨0, ?_⟩
    have h0 : alphaGeneratorQuot S 0 = fun _ ↦ (0 : X) := by
      ext t
      simp [alphaGeneratorQuot_def]
    rw [h0]
    exact tendsto_const_nhds
  smul_mem' := by
    rintro c x ⟨Ax, hAx⟩
    exact ⟨c • Ax, alphaGeneratorQuot_tendsto_smul S c hAx⟩

/-- The infinitesimal $\alpha$-generator $\mathcal{A} : D(\mathcal{A}) \to X$ modeled as a
partially defined $\mathbb{K}$-linear operator `X →ₗ.[𝕜] X`. -/
def alphaGenerator (S : ConformableSemigroup 𝕜 α X) : X →ₗ.[𝕜] X where
  domain := alphaGeneratorDomain S
  toFun :=
    { toFun := fun x ↦ Classical.choose x.property
      map_add' := fun x y ↦ by
        have h := alphaGeneratorQuot_tendsto_add S (Classical.choose_spec x.property)
          (Classical.choose_spec y.property)
        rw [← Submodule.coe_add] at h
        exact tendsto_nhds_unique (Classical.choose_spec (x + y).property) h
      map_smul' := fun c x ↦ by
        have h := alphaGeneratorQuot_tendsto_smul S c (Classical.choose_spec x.property)
        rw [← Submodule.coe_smul] at h
        exact tendsto_nhds_unique (Classical.choose_spec (c • x).property) h }

/-- The domain of `alphaGenerator S` equals `alphaGeneratorDomain S`. -/
@[simp]
theorem alphaGenerator_domain (S : ConformableSemigroup 𝕜 α X) :
    (alphaGenerator S).domain = alphaGeneratorDomain S := rfl

/-- Membership in `alphaGeneratorDomain S` is equivalent to convergence of the conformable
difference quotient as $t \to 0^+$. -/
theorem mem_alphaGeneratorDomain_iff_tendsto (S : ConformableSemigroup 𝕜 α X) (x : X) :
    x ∈ alphaGeneratorDomain S ↔
      ∃ y : X, Filter.Tendsto (alphaGeneratorQuot S x) (nhdsWithin 0 (Set.Ioi 0)) (nhds y) :=
  Iff.rfl

/-- Characteristic limit property of `alphaGenerator S` on its domain. -/
theorem alphaGenerator_tendsto (S : ConformableSemigroup 𝕜 α X) (x : (alphaGenerator S).domain) :
    Filter.Tendsto (alphaGeneratorQuot S (x : X))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (alphaGenerator S x)) :=
  Classical.choose_spec x.property

/-- Uniqueness characterization of `alphaGenerator S x` from the limit of `alphaGeneratorQuot`. -/
theorem alphaGenerator_eq_of_tendsto (S : ConformableSemigroup 𝕜 α X)
    {x : X} (hx : x ∈ (alphaGenerator S).domain) {y : X}
    (h : Filter.Tendsto (alphaGeneratorQuot S x) (nhdsWithin 0 (Set.Ioi 0)) (nhds y)) :
    alphaGenerator S ⟨x, hx⟩ = y :=
  tendsto_nhds_unique (alphaGenerator_tendsto S ⟨x, hx⟩) h

/-- **Remark (Limiting case $\alpha = 1$, `Confshyon.tex:380-383`)**: for $\alpha = 1$ over
$\mathbb{R}$, the $1$-generator of a $C_0$-$1$-semigroup coincides with the classical generator
`TauCeti.Semigroups.StronglyContinuousSemigroup.generator`. -/
theorem alphaGenerator_one_eq_generator {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup Y) :
    alphaGenerator (ConformableC0Semigroup.ofStronglyContinuousSemigroup S).toConformableSemigroup =
      S.generator := by
  set S₁ := (ConformableC0Semigroup.ofStronglyContinuousSemigroup S).toConformableSemigroup
  have hquot : ∀ y z : Y,
      Filter.Tendsto (alphaGeneratorQuot S₁ y) (nhdsWithin (0 : ℝ≥0) (Set.Ioi 0)) (nhds z) ↔
        Filter.Tendsto (fun t : ℝ ↦ (1 / t) • (S.realOperator t y - y))
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds z) := by
    intro y z
    rw [Metric.tendsto_nhdsWithin_nhds, Metric.tendsto_nhdsWithin_nhds]
    constructor
    · intro h ε hε
      obtain ⟨δ, hδ, hδ_spec⟩ := h ε hε
      refine ⟨δ, hδ, fun t ht htd ↦ ?_⟩
      have ht0 : 0 < t := ht
      have hpos : (0 : ℝ≥0) < t.toNNReal := Real.toNNReal_pos.mpr ht0
      have hdist : dist t.toNNReal 0 < δ := by
        rw [NNReal.dist_eq, NNReal.coe_zero, Real.coe_toNNReal t ht0.le]
        exact htd
      have hsub := hδ_spec hpos hdist
      have heq : alphaGeneratorQuot S₁ y t.toNNReal = (1 / t) • (S.realOperator t y - y) := by
        rw [alphaGeneratorQuot_def, conformableClock_one, Real.coe_toNNReal t ht0.le,
          Algebra.algebraMap_self, RingHom.id_apply, one_div, S.realOperator_def]
        rfl
      rwa [heq] at hsub
    · intro h ε hε
      obtain ⟨δ, hδ, hδ_spec⟩ := h ε hε
      refine ⟨δ, hδ, fun t ht htd ↦ ?_⟩
      have hsub := hδ_spec (x := (t : ℝ)) ht htd
      have heq : alphaGeneratorQuot S₁ y t = (1 / (t : ℝ)) • (S.realOperator (t : ℝ) y - y) := by
        rw [alphaGeneratorQuot_def, conformableClock_one,
          Algebra.algebraMap_self, RingHom.id_apply, one_div, S.realOperator_coe]
        rfl
      rwa [heq]
  have hdom : (alphaGenerator S₁).domain = S.generator.domain := by
    ext y
    rw [alphaGenerator_domain, mem_alphaGeneratorDomain_iff_tendsto, S.generator_domain,
      S.mem_domain_iff_tendsto]
    exact exists_congr (fun z ↦ hquot y z)
  refine LinearPMap.ext hdom ?_
  intro y hy₁ hy₂
  have ht₁ := (hquot y _).mp (alphaGenerator_tendsto S₁ ⟨y, hy₁⟩)
  exact (S.generator_eq_of_tendsto (by rwa [← S.generator_domain]) ht₁).symm

end AlphaGenerator

end Papers.arxiv_2601_04105
