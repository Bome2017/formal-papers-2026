module

/- Source paper attribution (adapted work):
   Adapted from: D. Gaumont, D. Kamburova, and J. P. Revalski, "Generic variational principles
   for supinf problems with constraints", arXiv:2609.28289 (v1),
   https://arxiv.org/abs/2609.28289v1. Copyright (c) 2026 D. Gaumont, D. Kamburova, and
   J. P. Revalski, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legal code: https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties per CC BY 4.0 Section 5. Modifications: AI-generated Lean 4 formalization adapted
   from the preprint; no endorsement by the original authors or licensors is implied.
-/

public import PaperLib.MeasureTheory.Constructions.MeasurableSelection
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import Mathlib.Topology.Separation.CompletelyRegular

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Constrained Sup-Inf Problems, Separable Perturbations, and Berge's Theorem

This module develops the foundational framework for constrained two-level sup-inf optimization
problems with extended real-valued objectives on topological spaces,

$$\sup_{x \in X} \inf_{y \in K(x)} f(x, y),$$

together with bounded continuous perturbations, solution mappings, uniform Lipschitz value bounds,
the non-negative separable perturbation attainment lemma on completely regular spaces, and Berge's
continuity theorem for extended real-valued infimal value functions.

## Main declarations

- **Problem `(P)`, effective domain, and Stackelberg constraints**:
  `Papers.arxiv_2609_28289.infValue`,
  `Papers.arxiv_2609_28289.supInfValue`, `Papers.arxiv_2609_28289.IsSupInfSolution`,
  `Papers.arxiv_2609_28289.effDom`, `Papers.arxiv_2609_28289.IsProperEReal`,
  `Papers.arxiv_2609_28289.stackelbergConstraint`.
- **Standing regularity hypotheses**: `Papers.arxiv_2609_28289.IsProperBoundedAboveInf` and its
  consequences (`nonempty_domain`, `fiber_nonempty`, `infValue_lt_top`, `bot_lt_supInfValue`,
  `supInfValue_lt_top`, `isProperEReal_obj`),
  `Papers.arxiv_2609_28289.lowerSemicontinuous_snd_of_continuous`,
  `Papers.arxiv_2609_28289.isOpen_effDom_of_continuous`.
- **Perturbations and solution mappings**: `Papers.arxiv_2609_28289.perturbFun`,
  `Papers.arxiv_2609_28289.separablePerturb`, `Papers.arxiv_2609_28289.perturbSeparable`,
  `Papers.arxiv_2609_28289.separableSolMap`, `Papers.arxiv_2609_28289.generalSolMap`,
  `Papers.arxiv_2609_28289.norm_separablePerturb_le`,
  `Papers.arxiv_2609_28289.separableSolMap_add`,
  `Papers.arxiv_2609_28289.generalSolMap_add`,
  `Papers.arxiv_2609_28289.separableSolMap_eq_generalSolMap`.
- **Perturbation invariance and uniform bounds**: `Papers.arxiv_2609_28289.effDom_perturbFun`,
  `Papers.arxiv_2609_28289.effDom_infValue_perturbFun`,
  `Papers.arxiv_2609_28289.IsProperBoundedAboveInf.perturbFun`,
  `Papers.arxiv_2609_28289.infValue_sub_norm_le_infValue_perturbFun`,
  `Papers.arxiv_2609_28289.infValue_perturbFun_le_infValue_add_norm`,
  `Papers.arxiv_2609_28289.supInfValue_sub_norm_le_supInfValue_perturbFun`,
  `Papers.arxiv_2609_28289.supInfValue_perturbFun_le_supInfValue_add_norm`,
  `Papers.arxiv_2609_28289.continuous_supInfValue_perturbFun`.
- **Perturbation attainment and Berge's theorem**:
  `Papers.arxiv_2609_28289.exists_approx_supInf_points`,
  `Papers.arxiv_2609_28289.exists_bcf_Icc_zero_one_of_isOpen`,
  `Papers.arxiv_2609_28289.upperSemicontinuous_infValue`,
  `Papers.arxiv_2609_28289.lowerSemicontinuous_infValue`,
  `Papers.arxiv_2609_28289.exists_nonneg_perturb_isSupInfSolution`,
  `Papers.arxiv_2609_28289.berge_infValue_proper_continuous`.

## Source correspondence

Source file: `Generic_Supinf.tex` (`arXiv:2609.28289v1`).

- Section 1 problem `(P)`, value $v_f$, effective domain, Stackelberg constraints, and hypotheses
  `(A1)`–`(A3)`: `infValue`, `supInfValue`, `IsSupInfSolution`, `effDom`, `IsProperEReal`,
  `stackelbergConstraint`, `IsProperBoundedAboveInf` and its structural consequences.
- Perturbation attainment lemma and approximate existence note:
  `exists_approx_supInf_points`, `exists_nonneg_perturb_isSupInfSolution` (established without
  requiring closed fibers of $K$, and with $\varepsilon > 0$, $\delta > 0$ deduced directly from
  the strict optimality gaps).
- Section 2 solution mappings $S_f$ and $\tilde{S}_f$, continuity condition `(A2')`, and norm bound
  `(*)`: `perturbFun`, `separablePerturb`, `perturbSeparable`, `separableSolMap`, `generalSolMap`,
  `norm_separablePerturb_le`, `lowerSemicontinuous_snd_of_continuous`,
  `isOpen_effDom_of_continuous`.
- Berge's continuity theorem: `upperSemicontinuous_infValue`,
  `lowerSemicontinuous_infValue`, `continuous_infValue`, `berge_infValue_proper_continuous`.
- Perturbation invariance remark: `continuous_perturbFun`,
  `upperSemicontinuous_perturbFun`, `lowerSemicontinuous_snd_perturbFun`, `effDom_perturbFun`,
  `effDom_infValue_perturbFun`, `IsProperBoundedAboveInf.perturbFun`, and separable corollaries.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped BoundedContinuousFunction

namespace Papers.arxiv_2609_28289

/-! ### Private `EReal` Arithmetic and Order Isomorphism Helpers -/

section PrivateERealHelpers

private lemma ereal_add_coe_add_coe (z : EReal) (a b : ℝ) :
    z + (a : EReal) + (b : EReal) = z + ((a + b : ℝ) : EReal) := by
  induction z with
  | bot => simp
  | coe r => simp only [← EReal.coe_add, add_assoc]
  | top => simp

private lemma ereal_add_coe_sub_coe (z : EReal) (a : ℝ) : z + (a : EReal) - (a : EReal) = z := by
  rw [sub_eq_add_neg, ← EReal.coe_neg, ereal_add_coe_add_coe, add_neg_cancel, EReal.coe_zero,
    add_zero]

private lemma ereal_sub_coe_add_coe (z : EReal) (a : ℝ) : z - (a : EReal) + (a : EReal) = z := by
  rw [sub_eq_add_neg, ← EReal.coe_neg, ereal_add_coe_add_coe, neg_add_cancel, EReal.coe_zero,
    add_zero]

private lemma ereal_bot_lt_add_coe_iff {z : EReal} {a : ℝ} : ⊥ < z + (a : EReal) ↔ ⊥ < z := by
  induction z <;> simp [← EReal.coe_add]

private lemma ereal_add_coe_lt_top_iff {z : EReal} {a : ℝ} : z + (a : EReal) < ⊤ ↔ z < ⊤ := by
  induction z <;> simp [← EReal.coe_add]

private noncomputable def erealAddCoeOrderIso (r : ℝ) : EReal ≃o EReal where
  toFun z := z + (r : EReal)
  invFun z := z - (r : EReal)
  left_inv z := ereal_add_coe_sub_coe z r
  right_inv z := ereal_sub_coe_add_coe z r
  map_rel_iff' {z₁ z₂} := by induction z₁ <;> induction z₂ <;> simp [← EReal.coe_add]

private lemma sInf_image_add_coe {Y : Type*} (φ : Y → EReal) (A : Set Y) (r : ℝ) :
    sInf ((fun y ↦ φ y + (r : EReal)) '' A) = sInf (φ '' A) + (r : EReal) := by
  change sInf ((fun y ↦ erealAddCoeOrderIso r (φ y)) '' A) = erealAddCoeOrderIso r (sInf (φ '' A))
  rw [← Set.image_image, sInf_image, (erealAddCoeOrderIso r).map_sInf]

private lemma iSup_add_coe_right {X : Type*} (w : X → EReal) (r : ℝ) :
    (⨆ x : X, (w x + (r : EReal))) = (⨆ x : X, w x) + (r : EReal) :=
  ((erealAddCoeOrderIso r).map_iSup w).symm

end PrivateERealHelpers

/-! ### Problem `(P)`, Value, Solutions, Effective Domain, and Stackelberg Constraints -/

section ProblemDefinitions

variable {X Y : Type*}

/-- Fiberwise infimal value function $w(x) = \inf_{y \in K(x)} f(x, y)$ of an extended real-valued
objective $f : X \times Y \to [-\infty, +\infty]$ over $K : X \to \mathcal{P}(Y)$. -/
noncomputable def infValue (f : X × Y → EReal) (K : X → Set Y) (x : X) : EReal :=
  sInf ((fun y ↦ f (x, y)) '' K x)

lemma infValue_def (f : X × Y → EReal) (K : X → Set Y) :
    infValue f K = fun x ↦ sInf ((fun y ↦ f (x, y)) '' K x) := rfl

@[simp, grind =] lemma infValue_apply (f : X × Y → EReal) (K : X → Set Y) (x : X) :
    infValue f K x = sInf ((fun y ↦ f (x, y)) '' K x) := rfl

/-- For any feasible point $y \in K(x)$, $\inf_{y' \in K(x)} f(x, y') \le f(x, y)$. -/
lemma infValue_le_of_mem {f : X × Y → EReal} {K : X → Set Y} {x : X} {y : Y} (hy : y ∈ K x) :
    infValue f K x ≤ f (x, y) := sInf_le ⟨y, hy, rfl⟩

/-- Characterization $c \le \inf_{y \in K(x)} f(x, y) \iff \forall y \in K(x),\ c \le f(x, y)$. -/
lemma le_infValue_iff {f : X × Y → EReal} {K : X → Set Y} {x : X} {c : EReal} :
    c ≤ infValue f K x ↔ ∀ y ∈ K x, c ≤ f (x, y) := by simp [infValue]

/-- Strict upper bound characterization $\inf_{y \in K(x)} f(x, y) < c$ via $y \in K(x)$. -/
lemma infValue_lt_iff {f : X × Y → EReal} {K : X → Set Y} {x : X} {c : EReal} :
    infValue f K x < c ↔ ∃ y ∈ K x, f (x, y) < c := by simp [infValue, sInf_lt_iff]

/-- Pointwise monotonicity of `infValue` in the objective on the feasible fiber $K(x)$. -/
lemma infValue_mono_fun {f₁ f₂ : X × Y → EReal} {K : X → Set Y} {x : X}
    (h : ∀ y ∈ K x, f₁ (x, y) ≤ f₂ (x, y)) : infValue f₁ K x ≤ infValue f₂ K x :=
  le_infValue_iff.mpr fun y hy ↦ (infValue_le_of_mem hy).trans (h y hy)

/-- The optimal value $v_f = \sup_{x \in X} \inf_{y \in K(x)} f(x, y)$ of the constrained sup-inf
optimization problem. -/
noncomputable def supInfValue (f : X × Y → EReal) (K : X → Set Y) : EReal :=
  ⨆ x : X, infValue f K x

lemma supInfValue_def (f : X × Y → EReal) (K : X → Set Y) :
    supInfValue f K = ⨆ x : X, infValue f K x := rfl

/-- For every $x \in X$, `infValue f K x ≤ supInfValue f K`. -/
lemma infValue_le_supInfValue (f : X × Y → EReal) (K : X → Set Y) (x : X) :
    infValue f K x ≤ supInfValue f K := le_iSup (infValue f K) x

/-- Upper bound characterization $\sup_{x \in X} \inf_{y \in K(x)} f(x, y) \le c$. -/
lemma supInfValue_le_iff {f : X × Y → EReal} {K : X → Set Y} {c : EReal} :
    supInfValue f K ≤ c ↔ ∀ x : X, infValue f K x ≤ c := iSup_le_iff

/-- Strict lower bound characterization $c < \sup_{x \in X} \inf_{y \in K(x)} f(x, y)$. -/
lemma lt_supInfValue_iff {f : X × Y → EReal} {K : X → Set Y} {c : EReal} :
    c < supInfValue f K ↔ ∃ x : X, c < infValue f K x := lt_iSup_iff

/-- Pointwise monotonicity of `supInfValue` in the objective along feasible fibers. -/
lemma supInfValue_mono_fun {f₁ f₂ : X × Y → EReal} {K : X → Set Y}
    (h : ∀ x : X, ∀ y ∈ K x, f₁ (x, y) ≤ f₂ (x, y)) : supInfValue f₁ K ≤ supInfValue f₂ K :=
  supInfValue_le_iff.mpr fun x ↦ (infValue_mono_fun (h x)).trans (infValue_le_supInfValue f₂ K x)

/-- A pair $p = (x_0, y_0) \in X \times Y$ solves the constrained sup-inf problem if
$y_0 \in K(x_0)$ and $f(x_0, y_0) = \inf_{y \in K(x_0)} f(x_0, y) = \sup_{x \in X}
\inf_{y \in K(x)} f(x, y)$. -/
def IsSupInfSolution (f : X × Y → EReal) (K : X → Set Y) (p : X × Y) : Prop :=
  p.2 ∈ K p.1 ∧ f p = infValue f K p.1 ∧ infValue f K p.1 = supInfValue f K

lemma isSupInfSolution_def (f : X × Y → EReal) (K : X → Set Y) (p : X × Y) :
    IsSupInfSolution f K p =
      (p.2 ∈ K p.1 ∧ f p = infValue f K p.1 ∧ infValue f K p.1 = supInfValue f K) := rfl

@[simp, grind =] lemma isSupInfSolution_iff {f : X × Y → EReal} {K : X → Set Y} {p : X × Y} :
    IsSupInfSolution f K p ↔
      p.2 ∈ K p.1 ∧ f p = infValue f K p.1 ∧ infValue f K p.1 = supInfValue f K := Iff.rfl

/-- Every sup-inf solution $p = (x_0, y_0)$ satisfies $y_0 \in K(x_0)$. -/
lemma IsSupInfSolution.mem {f : X × Y → EReal} {K : X → Set Y} {p : X × Y}
    (hp : IsSupInfSolution f K p) : p.2 ∈ K p.1 := hp.1

/-- Every sup-inf solution $p$ attains `infValue f K p.1`. -/
lemma IsSupInfSolution.apply_eq_infValue {f : X × Y → EReal} {K : X → Set Y} {p : X × Y}
    (hp : IsSupInfSolution f K p) : f p = infValue f K p.1 := hp.2.1

/-- At any sup-inf solution $p$, `infValue f K p.1 = supInfValue f K`. -/
lemma IsSupInfSolution.infValue_eq_supInfValue {f : X × Y → EReal} {K : X → Set Y} {p : X × Y}
    (hp : IsSupInfSolution f K p) : infValue f K p.1 = supInfValue f K := hp.2.2

/-- At any sup-inf solution $p$, `f p = supInfValue f K`. -/
lemma IsSupInfSolution.apply_eq_supInfValue {f : X × Y → EReal} {K : X → Set Y} {p : X × Y}
    (hp : IsSupInfSolution f K p) : f p = supInfValue f K := hp.2.1.trans hp.2.2

/-- Sufficient optimality criterion for $(x_0, y_0)$ to solve the constrained sup-inf problem. -/
lemma isSupInfSolution_of_le_of_ge {f : X × Y → EReal} {K : X → Set Y} {x₀ : X} {y₀ : Y}
    (hy₀ : y₀ ∈ K x₀) (hmin : ∀ y ∈ K x₀, f (x₀, y₀) ≤ f (x₀, y))
    (hmax : ∀ x : X, infValue f K x ≤ infValue f K x₀) :
    IsSupInfSolution f K (x₀, y₀) :=
  ⟨hy₀, le_antisymm (le_infValue_iff.mpr hmin) (infValue_le_of_mem hy₀),
    le_antisymm (infValue_le_supInfValue f K x₀) (supInfValue_le_iff.mpr hmax)⟩

/-- Given a follower cost function $g : X \times Y \to \mathbb{R}$, the Stackelberg constraint
correspondence assigns to each $x \in X$ the follower minimizer set
$\{y' \in Y \mid g(x, y') = \inf_{y \in Y} g(x, y)\}$. -/
def stackelbergConstraint (g : X × Y → ℝ) (x : X) : Set Y :=
  {y' : Y | (g (x, y') : EReal) = ⨅ y : Y, (g (x, y) : EReal)}

lemma stackelbergConstraint_def (g : X × Y → ℝ) (x : X) :
    stackelbergConstraint g x = {y' : Y | (g (x, y') : EReal) = ⨅ y : Y, (g (x, y) : EReal)} := rfl

@[simp, grind =] lemma mem_stackelbergConstraint_iff {g : X × Y → ℝ} {x : X} {y' : Y} :
    y' ∈ stackelbergConstraint g x ↔ (g (x, y') : EReal) = ⨅ y : Y, (g (x, y) : EReal) := Iff.rfl

/-- Characterization $y' \in \mathrm{stackelbergConstraint}\,g\,x \iff \forall y,\ g(x, y') \le
g(x, y)$. -/
lemma mem_stackelbergConstraint_iff_forall_le {g : X × Y → ℝ} {x : X} {y' : Y} :
    y' ∈ stackelbergConstraint g x ↔ ∀ y : Y, g (x, y') ≤ g (x, y) := by
  rw [mem_stackelbergConstraint_iff]
  refine ⟨fun h y ↦ EReal.coe_le_coe_iff.mp (h ▸ iInf_le (fun z : Y ↦ (g (x, z) : EReal)) y),
    fun h ↦ le_antisymm (le_iInf fun y ↦ EReal.coe_le_coe_iff.mpr (h y))
      (iInf_le (fun z : Y ↦ (g (x, z) : EReal)) y')⟩

/-- On a nonempty compact follower space $Y$, every lower semicontinuous follower slice yields a
nonempty Stackelberg constraint fiber. -/
lemma stackelbergConstraint_nonempty_of_compact [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y]
    {g : X × Y → ℝ} {x : X} (hg : LowerSemicontinuous fun y ↦ g (x, y)) :
    (stackelbergConstraint g x).Nonempty := by
  obtain ⟨y₀, -, hy₀⟩ := (hg.lowerSemicontinuousOn Set.univ).exists_isMinOn
    Set.univ_nonempty isCompact_univ
  exact ⟨y₀, mem_stackelbergConstraint_iff_forall_le.mpr fun y ↦ isMinOn_iff.mp hy₀ y (mem_univ y)⟩

end ProblemDefinitions

section EffectiveDomain

variable {Z : Type*}

/-- The effective domain $\mathrm{dom}(\varphi) = \{z \in Z \mid -\infty < \varphi(z) < +\infty\}$
of an extended real-valued function $\varphi : Z \to [-\infty, +\infty]$. -/
def effDom (φ : Z → EReal) : Set Z := {z : Z | ⊥ < φ z ∧ φ z < ⊤}

lemma effDom_def (φ : Z → EReal) : effDom φ = {z : Z | ⊥ < φ z ∧ φ z < ⊤} := rfl

@[simp, grind =] lemma mem_effDom_iff {φ : Z → EReal} {z : Z} :
    z ∈ effDom φ ↔ ⊥ < φ z ∧ φ z < ⊤ := Iff.rfl

/-- Membership in `effDom φ` is equivalent to $\varphi(z) \neq \bot$ and $\varphi(z) \neq \top$. -/
lemma mem_effDom_iff_ne {φ : Z → EReal} {z : Z} : z ∈ effDom φ ↔ φ z ≠ ⊥ ∧ φ z ≠ ⊤ := by
  simp [bot_lt_iff_ne_bot, lt_top_iff_ne_top]

/-- At any $z \in \mathrm{dom}(\varphi)$, $\varphi(z)$ equals $((\varphi(z)).\mathrm{toReal} :
\mathrm{EReal})$. -/
lemma coe_toReal_of_mem_effDom {φ : Z → EReal} {z : Z} (hz : z ∈ effDom φ) :
    ((φ z).toReal : EReal) = φ z := EReal.coe_toReal hz.2.ne hz.1.ne'

/-- Representation of `effDom φ` as $\varphi^{-1}((\bot, \top))$. -/
lemma effDom_eq_preimage_Ioo (φ : Z → EReal) : effDom φ = φ ⁻¹' Set.Ioo ⊥ ⊤ := rfl

/-- An extended real-valued function $\varphi : Z \to [-\infty, +\infty]$ is *proper* if
$\mathrm{dom}(\varphi)$ is nonempty. -/
def IsProperEReal (φ : Z → EReal) : Prop := (effDom φ).Nonempty

lemma isProperEReal_def (φ : Z → EReal) : IsProperEReal φ = (effDom φ).Nonempty := rfl

@[simp, grind =] lemma isProperEReal_iff {φ : Z → EReal} :
    IsProperEReal φ ↔ (effDom φ).Nonempty := Iff.rfl

/-- If $\varphi : Z \to [-\infty, +\infty]$ is continuous, then $\mathrm{dom}(\varphi)$ is open. -/
theorem isOpen_effDom_of_continuous [TopologicalSpace Z] {φ : Z → EReal} (hφ : Continuous φ) :
    IsOpen (effDom φ) := isOpen_Ioo.preimage hφ

end EffectiveDomain

/-! ### Standing Bounded-Above Properness Hypothesis and Continuity Consequences -/

section StandingAssumptions

variable {X Y : Type*} {f : X × Y → EReal} {K : X → Set Y}

/-- Standing bounded-above properness condition for a constrained sup-inf problem: the infimal
value function $w(x) = \inf_{y \in K(x)} f(x, y)$ is uniformly bounded above on $X$ by a finite
real constant and is proper. -/
def IsProperBoundedAboveInf (f : X × Y → EReal) (K : X → Set Y) : Prop :=
  (∃ M : ℝ, ∀ x : X, infValue f K x ≤ (M : EReal)) ∧ IsProperEReal (infValue f K)

lemma isProperBoundedAboveInf_def (f : X × Y → EReal) (K : X → Set Y) :
    IsProperBoundedAboveInf f K =
      ((∃ M : ℝ, ∀ x : X, infValue f K x ≤ (M : EReal)) ∧ IsProperEReal (infValue f K)) := rfl

@[simp, grind =] lemma isProperBoundedAboveInf_iff :
    IsProperBoundedAboveInf f K ↔
      (∃ M : ℝ, ∀ x : X, infValue f K x ≤ (M : EReal)) ∧ IsProperEReal (infValue f K) := Iff.rfl

/-- Under `IsProperBoundedAboveInf f K`, `infValue f K` is proper. -/
lemma IsProperBoundedAboveInf.isProperEReal_infValue (hf : IsProperBoundedAboveInf f K) :
    IsProperEReal (infValue f K) := hf.2

/-- Under `IsProperBoundedAboveInf f K`, the leader strategy space $X$ is nonempty. -/
theorem IsProperBoundedAboveInf.nonempty_domain (hf : IsProperBoundedAboveInf f K) : Nonempty X :=
  let ⟨x₀, _⟩ := hf.2; ⟨x₀⟩

/-- Under `IsProperBoundedAboveInf f K`, every constraint fiber $K(x)$ is nonempty. -/
theorem IsProperBoundedAboveInf.fiber_nonempty (hf : IsProperBoundedAboveInf f K) (x : X) :
    (K x).Nonempty := by
  by_contra hK; rw [Set.not_nonempty_iff_eq_empty] at hK
  obtain ⟨M, hM⟩ := hf.1
  have htop : infValue f K x = ⊤ := by simp [hK]
  exact (EReal.coe_lt_top M).not_ge (htop ▸ hM x)

/-- Under `IsProperBoundedAboveInf f K`, `SetValuedMap.dom K = Set.univ`. -/
lemma IsProperBoundedAboveInf.dom_eq_univ (hf : IsProperBoundedAboveInf f K) :
    SetValuedMap.dom K = Set.univ := SetValuedMap.dom_eq_univ_of_nonempty hf.fiber_nonempty

/-- Under `IsProperBoundedAboveInf f K`, `infValue f K x < ⊤` for every $x \in X$. -/
theorem IsProperBoundedAboveInf.infValue_lt_top (hf : IsProperBoundedAboveInf f K) (x : X) :
    infValue f K x < ⊤ :=
  let ⟨M, hM⟩ := hf.1; (hM x).trans_lt (EReal.coe_lt_top M)

/-- Under `IsProperBoundedAboveInf f K`, `⊥ < supInfValue f K`. -/
theorem IsProperBoundedAboveInf.bot_lt_supInfValue (hf : IsProperBoundedAboveInf f K) :
    ⊥ < supInfValue f K :=
  let ⟨x₀, hx₀, _⟩ := hf.2; hx₀.trans_le (infValue_le_supInfValue f K x₀)

/-- Under `IsProperBoundedAboveInf f K`, `supInfValue f K < ⊤`. -/
theorem IsProperBoundedAboveInf.supInfValue_lt_top (hf : IsProperBoundedAboveInf f K) :
    supInfValue f K < ⊤ :=
  let ⟨M, hM⟩ := hf.1; (supInfValue_le_iff.mpr hM).trans_lt (EReal.coe_lt_top M)

/-- Under `IsProperBoundedAboveInf f K`, `supInfValue f K` equals the coercion of its real value. -/
lemma IsProperBoundedAboveInf.coe_toReal_supInfValue (hf : IsProperBoundedAboveInf f K) :
    ((supInfValue f K).toReal : EReal) = supInfValue f K :=
  EReal.coe_toReal hf.supInfValue_lt_top.ne hf.bot_lt_supInfValue.ne'

/-- For every $x \in \mathrm{dom}(\mathrm{infValue}\,f\,K)$, some $y \in K(x)$ satisfies
$(x, y) \in \mathrm{dom}(f)$. -/
lemma exists_mem_effDom_of_mem_effDom_infValue {x : X} (hx : x ∈ effDom (infValue f K)) :
    ∃ y ∈ K x, (x, y) ∈ effDom f := by
  obtain ⟨y, hyK, hy_top⟩ := infValue_lt_iff.mp hx.2
  exact ⟨y, hyK, hx.1.trans_le (infValue_le_of_mem hyK), hy_top⟩

/-- Under `IsProperBoundedAboveInf f K`, the objective $f$ is itself proper. -/
theorem IsProperBoundedAboveInf.isProperEReal_obj (hf : IsProperBoundedAboveInf f K) :
    IsProperEReal f := by
  obtain ⟨x₀, hx₀⟩ := hf.2
  obtain ⟨y₀, -, hy₀⟩ := exists_mem_effDom_of_mem_effDom_infValue hx₀
  exact ⟨(x₀, y₀), hy₀⟩

/-- Under `IsProperBoundedAboveInf f K`, any sup-inf solution $p$ belongs to `effDom f`. -/
lemma IsSupInfSolution.mem_effDom {p : X × Y} (hf : IsProperBoundedAboveInf f K)
    (hp : IsSupInfSolution f K p) : p ∈ effDom f := by
  rw [mem_effDom_iff, hp.apply_eq_supInfValue]; exact ⟨hf.bot_lt_supInfValue, hf.supInfValue_lt_top⟩

/-- Under `IsProperBoundedAboveInf f K`, the first coordinate of any sup-inf solution belongs to
`effDom (infValue f K)`. -/
lemma IsSupInfSolution.fst_mem_effDom_infValue {p : X × Y} (hf : IsProperBoundedAboveInf f K)
    (hp : IsSupInfSolution f K p) : p.1 ∈ effDom (infValue f K) := by
  rw [mem_effDom_iff, hp.infValue_eq_supInfValue]
  exact ⟨hf.bot_lt_supInfValue, hf.supInfValue_lt_top⟩

/-- Under `IsProperBoundedAboveInf f K`, `supInfValue f K` equals the supremum of `infValue f K`
restricted to its effective domain. -/
lemma IsProperBoundedAboveInf.supInfValue_eq_sSup_effDom (hf : IsProperBoundedAboveInf f K) :
    supInfValue f K = sSup (infValue f K '' effDom (infValue f K)) := by
  refine le_antisymm (supInfValue_le_iff.mpr fun x ↦ ?_) ?_
  · rcases eq_bot_or_bot_lt (infValue f K x) with hx | hx
    · exact hx.symm ▸ bot_le
    · exact le_sSup ⟨x, ⟨hx, hf.infValue_lt_top x⟩, rfl⟩
  · refine sSup_le ?_; rintro _ ⟨x, -, rfl⟩; exact infValue_le_supInfValue f K x

/-- If $f : X \times Y \to [-\infty, +\infty]$ is continuous, then every slice $y \mapsto f(x, y)$
is lower semicontinuous on $Y$. -/
theorem lowerSemicontinuous_snd_of_continuous [TopologicalSpace X] [TopologicalSpace Y]
    (hf : Continuous f) (x : X) : LowerSemicontinuous fun y ↦ f (x, y) :=
  (hf.comp (continuous_const.prodMk continuous_id)).lowerSemicontinuous

end StandingAssumptions

/-! ### Bounded Continuous Perturbations and Solution Mappings -/

section PerturbationsAndSolutionMaps

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Perturbation $(f + u)(x, y) = f(x, y) + u(x, y)$ of $f : X \times Y \to [-\infty, +\infty]$
by a bounded continuous function $u \in C_b(X \times Y, \mathbb{R})$. -/
noncomputable def perturbFun (f : X × Y → EReal) (u : (X × Y) →ᵇ ℝ) : X × Y → EReal :=
  fun p ↦ f p + (u p : EReal)

lemma perturbFun_def (f : X × Y → EReal) (u : (X × Y) →ᵇ ℝ) :
    perturbFun f u = fun p ↦ f p + (u p : EReal) := rfl

@[simp, grind =] lemma perturbFun_apply (f : X × Y → EReal) (u : (X × Y) →ᵇ ℝ) (p : X × Y) :
    perturbFun f u p = f p + (u p : EReal) := rfl

@[simp] lemma perturbFun_zero (f : X × Y → EReal) : perturbFun f 0 = f := by
  ext p; simp [perturbFun]

/-- Additive associativity `perturbFun f (u₁ + u₂) = perturbFun (perturbFun f u₁) u₂`. -/
lemma perturbFun_add (f : X × Y → EReal) (u₁ u₂ : (X × Y) →ᵇ ℝ) :
    perturbFun f (u₁ + u₂) = perturbFun (perturbFun f u₁) u₂ := by
  ext p; simp [perturbFun, ereal_add_coe_add_coe]

/-- Additively separable perturbation $(x, y) \mapsto g(x) + h(y)$ in
$C_b(X \times Y, \mathbb{R})$ associated with $g \in C_b(X, \mathbb{R})$ and
$h \in C_b(Y, \mathbb{R})$. -/
noncomputable def separablePerturb (g : X →ᵇ ℝ) (h : Y →ᵇ ℝ) : (X × Y) →ᵇ ℝ :=
  g.compContinuous ⟨Prod.fst, continuous_fst⟩ + h.compContinuous ⟨Prod.snd, continuous_snd⟩

lemma separablePerturb_def (g : X →ᵇ ℝ) (h : Y →ᵇ ℝ) :
    separablePerturb g h =
      g.compContinuous ⟨Prod.fst, continuous_fst⟩ +
        h.compContinuous ⟨Prod.snd, continuous_snd⟩ := rfl

@[simp, grind =] lemma separablePerturb_apply (g : X →ᵇ ℝ) (h : Y →ᵇ ℝ) (p : X × Y) :
    separablePerturb g h p = g p.1 + h p.2 := rfl

@[simp] lemma separablePerturb_zero : separablePerturb (0 : X →ᵇ ℝ) (0 : Y →ᵇ ℝ) = 0 := by
  ext p; simp

/-- Componentwise additivity of `separablePerturb`. -/
lemma separablePerturb_add (g₁ g₂ : X →ᵇ ℝ) (h₁ h₂ : Y →ᵇ ℝ) :
    separablePerturb (g₁ + g₂) (h₁ + h₂) = separablePerturb g₁ h₁ + separablePerturb g₂ h₂ := by
  ext p; simp [add_add_add_comm]

/-- Componentwise negation of `separablePerturb`. -/
lemma separablePerturb_neg (g : X →ᵇ ℝ) (h : Y →ᵇ ℝ) :
    separablePerturb (-g) (-h) = -separablePerturb g h := by ext p; simp [neg_add_rev, add_comm]

/-- Componentwise subtraction of `separablePerturb`. -/
lemma separablePerturb_sub (g₁ g₂ : X →ᵇ ℝ) (h₁ h₂ : Y →ᵇ ℝ) :
    separablePerturb (g₁ - g₂) (h₁ - h₂) = separablePerturb g₁ h₁ - separablePerturb g₂ h₂ := by
  ext p; simp; ring

/-- Uniform norm bound $\|g \oplus h\|_{X \times Y, \infty} \le \|g\|_{X, \infty} +
\|h\|_{Y, \infty}$ for additively separable bounded continuous perturbations. -/
theorem norm_separablePerturb_le (g : X →ᵇ ℝ) (h : Y →ᵇ ℝ) :
    ‖separablePerturb g h‖ ≤ ‖g‖ + ‖h‖ :=
  (norm_add_le _ _).trans (add_le_add (g.norm_compContinuous_le _) (h.norm_compContinuous_le _))

/-- Continuity of $(g, h) \mapsto \mathrm{separablePerturb}\,g\,h$. -/
lemma continuous_separablePerturb :
    Continuous fun gh : (X →ᵇ ℝ) × (Y →ᵇ ℝ) ↦ separablePerturb gh.1 gh.2 :=
  ((BoundedContinuousFunction.continuous_compContinuous ⟨Prod.fst, continuous_fst⟩).comp
    continuous_fst).add
    ((BoundedContinuousFunction.continuous_compContinuous ⟨Prod.snd, continuous_snd⟩).comp
      continuous_snd)

/-- Additively separable perturbation $(x, y) \mapsto f(x, y) + g(x) + h(y)$ of $f$ by
$g \in C_b(X, \mathbb{R})$ and $h \in C_b(Y, \mathbb{R})$. -/
noncomputable def perturbSeparable (f : X × Y → EReal) (g : X →ᵇ ℝ) (h : Y →ᵇ ℝ) :
    X × Y → EReal := fun p ↦ f p + (g p.1 : EReal) + (h p.2 : EReal)

lemma perturbSeparable_def (f : X × Y → EReal) (g : X →ᵇ ℝ) (h : Y →ᵇ ℝ) :
    perturbSeparable f g h = fun p ↦ f p + (g p.1 : EReal) + (h p.2 : EReal) := rfl

@[simp, grind =] lemma perturbSeparable_apply (f : X × Y → EReal) (g : X →ᵇ ℝ) (h : Y →ᵇ ℝ)
    (p : X × Y) : perturbSeparable f g h p = f p + (g p.1 : EReal) + (h p.2 : EReal) := rfl

/-- `perturbSeparable f g h` coincides with `perturbFun f (separablePerturb g h)`. -/
theorem perturbSeparable_eq_perturbFun (f : X × Y → EReal) (g : X →ᵇ ℝ) (h : Y →ᵇ ℝ) :
    perturbSeparable f g h = perturbFun f (separablePerturb g h) := by
  ext p; simp [perturbSeparable, perturbFun, ereal_add_coe_add_coe]

@[simp] lemma perturbSeparable_zero (f : X × Y → EReal) : perturbSeparable f 0 0 = f := by
  rw [perturbSeparable_eq_perturbFun, separablePerturb_zero, perturbFun_zero]

/-- Iterated separable perturbation law for $(g_1 + g_2, h_1 + h_2)$. -/
lemma perturbSeparable_add (f : X × Y → EReal) (g₁ g₂ : X →ᵇ ℝ) (h₁ h₂ : Y →ᵇ ℝ) :
    perturbSeparable f (g₁ + g₂) (h₁ + h₂) =
      perturbSeparable (perturbSeparable f g₁ h₁) g₂ h₂ := by
  rw [perturbSeparable_eq_perturbFun, separablePerturb_add, perturbFun_add,
    ← perturbSeparable_eq_perturbFun, ← perturbSeparable_eq_perturbFun]

/-- Factoring the first-variable perturbation $g(x)$ out of the fiberwise infimum. -/
lemma infValue_perturbSeparable_eq_add (f : X × Y → EReal) (K : X → Set Y) (g : X →ᵇ ℝ)
    (h : Y →ᵇ ℝ) (x : X) :
    infValue (perturbSeparable f g h) K x =
      infValue (perturbSeparable f 0 h) K x + (g x : EReal) := by
  have hfun : (fun y ↦ perturbSeparable f g h (x, y)) =
      fun y ↦ perturbSeparable f 0 h (x, y) + (g x : EReal) := by
    ext y
    simp only [perturbSeparable_apply, FunLike.coe_zero, Pi.zero_apply, EReal.coe_zero, add_zero,
      ereal_add_coe_add_coe, add_comm (g x) (h y)]
  rw [infValue_apply, hfun, sInf_image_add_coe, ← infValue_apply]

/-- Factoring a pure leader perturbation $g \in C_b(X, \mathbb{R})$ out of `infValue`. -/
lemma infValue_perturbSeparable_zero_right (f : X × Y → EReal) (K : X → Set Y) (g : X →ᵇ ℝ)
    (x : X) : infValue (perturbSeparable f g 0) K x = infValue f K x + (g x : EReal) := by
  rw [infValue_perturbSeparable_eq_add, perturbSeparable_zero]

/-- The separable-perturbation solution mapping
$S_f : C_b(X, \mathbb{R}) \times C_b(Y, \mathbb{R}) \rightrightarrows X \times Y$. -/
def separableSolMap (f : X × Y → EReal) (K : X → Set Y) (gh : (X →ᵇ ℝ) × (Y →ᵇ ℝ)) :
    Set (X × Y) := {p : X × Y | IsSupInfSolution (perturbSeparable f gh.1 gh.2) K p}

lemma separableSolMap_def (f : X × Y → EReal) (K : X → Set Y) (gh : (X →ᵇ ℝ) × (Y →ᵇ ℝ)) :
    separableSolMap f K gh =
      {p : X × Y | IsSupInfSolution (perturbSeparable f gh.1 gh.2) K p} := rfl

@[simp, grind =] lemma mem_separableSolMap_iff {f : X × Y → EReal} {K : X → Set Y}
    {gh : (X →ᵇ ℝ) × (Y →ᵇ ℝ)} {p : X × Y} :
    p ∈ separableSolMap f K gh ↔ IsSupInfSolution (perturbSeparable f gh.1 gh.2) K p := Iff.rfl

/-- Translation equivariance $S_f(g_1 + g_2, h_1 + h_2) = S_{f + g_1 + h_1}(g_2, h_2)$. -/
theorem separableSolMap_add (f : X × Y → EReal) (K : X → Set Y) (g₁ g₂ : X →ᵇ ℝ)
    (h₁ h₂ : Y →ᵇ ℝ) :
    separableSolMap f K (g₁ + g₂, h₁ + h₂) =
      separableSolMap (perturbSeparable f g₁ h₁) K (g₂, h₂) := by
  ext p; simp [perturbSeparable_add]

@[simp] lemma separableSolMap_zero (f : X × Y → EReal) (K : X → Set Y) :
    separableSolMap f K (0, 0) = {p : X × Y | IsSupInfSolution f K p} := by ext p; simp

/-- Every value of `separableSolMap f K` is contained in `SetValuedMap.graph K`. -/
lemma separableSolMap_subset_graph (f : X × Y → EReal) (K : X → Set Y)
    (gh : (X →ᵇ ℝ) × (Y →ᵇ ℝ)) : separableSolMap f K gh ⊆ SetValuedMap.graph K := fun _ hp ↦ hp.1

/-- Membership characterization for `SetValuedMap.dom (separableSolMap f K)`. -/
lemma mem_dom_separableSolMap_iff {f : X × Y → EReal} {K : X → Set Y}
    {gh : (X →ᵇ ℝ) × (Y →ᵇ ℝ)} :
    gh ∈ SetValuedMap.dom (separableSolMap f K) ↔
      ∃ p : X × Y, IsSupInfSolution (perturbSeparable f gh.1 gh.2) K p := Iff.rfl

/-- The general-perturbation solution mapping
$\tilde{S}_f : C_b(X \times Y, \mathbb{R}) \rightrightarrows X \times Y$. -/
def generalSolMap (f : X × Y → EReal) (K : X → Set Y) (u : (X × Y) →ᵇ ℝ) : Set (X × Y) :=
  {p : X × Y | IsSupInfSolution (perturbFun f u) K p}

lemma generalSolMap_def (f : X × Y → EReal) (K : X → Set Y) (u : (X × Y) →ᵇ ℝ) :
    generalSolMap f K u = {p : X × Y | IsSupInfSolution (perturbFun f u) K p} := rfl

@[simp, grind =] lemma mem_generalSolMap_iff {f : X × Y → EReal} {K : X → Set Y}
    {u : (X × Y) →ᵇ ℝ} {p : X × Y} :
    p ∈ generalSolMap f K u ↔ IsSupInfSolution (perturbFun f u) K p := Iff.rfl

/-- Translation equivariance $\tilde{S}_f(u_1 + u_2) = \tilde{S}_{f + u_1}(u_2)$. -/
theorem generalSolMap_add (f : X × Y → EReal) (K : X → Set Y) (u₁ u₂ : (X × Y) →ᵇ ℝ) :
    generalSolMap f K (u₁ + u₂) = generalSolMap (perturbFun f u₁) K u₂ := by
  ext p; simp [perturbFun_add]

@[simp] lemma generalSolMap_zero (f : X × Y → EReal) (K : X → Set Y) :
    generalSolMap f K 0 = {p : X × Y | IsSupInfSolution f K p} := by ext p; simp

/-- Compatibility $S_f(g, h) = \tilde{S}_f(g \oplus h)$ between `separableSolMap` and
`generalSolMap`. -/
theorem separableSolMap_eq_generalSolMap (f : X × Y → EReal) (K : X → Set Y) (g : X →ᵇ ℝ)
    (h : Y →ᵇ ℝ) : separableSolMap f K (g, h) = generalSolMap f K (separablePerturb g h) := by
  ext p; simp [perturbSeparable_eq_perturbFun]

/-- Every value of `generalSolMap f K` is contained in `SetValuedMap.graph K`. -/
lemma generalSolMap_subset_graph (f : X × Y → EReal) (K : X → Set Y) (u : (X × Y) →ᵇ ℝ) :
    generalSolMap f K u ⊆ SetValuedMap.graph K := fun _ hp ↦ hp.1

/-- Membership characterization for `SetValuedMap.dom (generalSolMap f K)`. -/
lemma mem_dom_generalSolMap_iff {f : X × Y → EReal} {K : X → Set Y} {u : (X × Y) →ᵇ ℝ} :
    u ∈ SetValuedMap.dom (generalSolMap f K) ↔
      ∃ p : X × Y, IsSupInfSolution (perturbFun f u) K p := Iff.rfl

end PerturbationsAndSolutionMaps

/-! ### Perturbation Invariance and Uniform Value Bounds -/

section PerturbationInvarianceAndBounds

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Adding $u \in C_b(X \times Y, \mathbb{R})$ preserves continuity of $f$. -/
theorem continuous_perturbFun {f : X × Y → EReal} (hf : Continuous f) (u : (X × Y) →ᵇ ℝ) :
    Continuous (perturbFun f u) :=
  continuous_iff_continuousAt.mpr fun p ↦
    (EReal.continuousAt_add (.inr (EReal.coe_ne_bot (u p)))
      (.inr (EReal.coe_ne_top (u p)))).comp
      (hf.continuousAt.prodMk_nhds (continuous_coe_real_ereal.comp u.continuous).continuousAt)

/-- Adding $u \in C_b(X \times Y, \mathbb{R})$ preserves upper semicontinuity of $f$. -/
theorem upperSemicontinuous_perturbFun {f : X × Y → EReal} (hf : UpperSemicontinuous f)
    (u : (X × Y) →ᵇ ℝ) : UpperSemicontinuous (perturbFun f u) :=
  hf.add' (continuous_coe_real_ereal.comp u.continuous).upperSemicontinuous fun p ↦
    EReal.continuousAt_add (.inr (EReal.coe_ne_bot (u p))) (.inr (EReal.coe_ne_top (u p)))

/-- Adding $u \in C_b(X \times Y, \mathbb{R})$ preserves slicewise lower semicontinuity of
$y \mapsto f(x, y)$. -/
theorem lowerSemicontinuous_snd_perturbFun {f : X × Y → EReal}
    (hf : ∀ x : X, LowerSemicontinuous fun y ↦ f (x, y)) (u : (X × Y) →ᵇ ℝ) (x : X) :
    LowerSemicontinuous fun y ↦ perturbFun f u (x, y) :=
  (hf x).add' (continuous_coe_real_ereal.comp
    (u.continuous.comp (continuous_const.prodMk continuous_id))).lowerSemicontinuous fun y ↦
      EReal.continuousAt_add (.inr (EReal.coe_ne_bot (u (x, y))))
        (.inr (EReal.coe_ne_top (u (x, y))))

/-- Effective-domain invariance $\mathrm{dom}(f + u) = \mathrm{dom}(f)$. -/
theorem effDom_perturbFun (f : X × Y → EReal) (u : (X × Y) →ᵇ ℝ) :
    effDom (perturbFun f u) = effDom f := by
  ext p; simp [effDom, perturbFun, ereal_add_coe_lt_top_iff]

/-- Uniform lower bound
$\inf_{y \in K(x)} f(x, y) - \|u\|_\infty \le \inf_{y \in K(x)} (f + u)(x, y)$. -/
theorem infValue_sub_norm_le_infValue_perturbFun (f : X × Y → EReal) (K : X → Set Y)
    (u : (X × Y) →ᵇ ℝ) (x : X) :
    infValue f K x - (‖u‖ : EReal) ≤ infValue (perturbFun f u) K x := by
  rw [infValue_apply f K x, sub_eq_add_neg, ← EReal.coe_neg, ← sInf_image_add_coe]
  refine le_infValue_iff.mpr fun y hy ↦ ?_
  have hmem : f (x, y) + ((-‖u‖ : ℝ) : EReal) ∈
      (fun z ↦ f (x, z) + ((-‖u‖ : ℝ) : EReal)) '' K x := ⟨y, hy, rfl⟩
  exact (sInf_le hmem).trans
    (add_le_add_right (EReal.coe_le_coe_iff.mpr (u.neg_norm_le_apply (x, y))) (f (x, y)))

/-- Uniform upper bound
$\inf_{y \in K(x)} (f + u)(x, y) \le \inf_{y \in K(x)} f(x, y) + \|u\|_\infty$. -/
theorem infValue_perturbFun_le_infValue_add_norm (f : X × Y → EReal) (K : X → Set Y)
    (u : (X × Y) →ᵇ ℝ) (x : X) :
    infValue (perturbFun f u) K x ≤ infValue f K x + (‖u‖ : EReal) := by
  rw [infValue_apply f K x, ← sInf_image_add_coe]
  refine le_sInf ?_; rintro _ ⟨y, hy, rfl⟩
  exact (infValue_le_of_mem hy).trans
    (add_le_add_right (EReal.coe_le_coe_iff.mpr (u.apply_le_norm (x, y))) (f (x, y)))

/-- Two-perturbation uniform bound on `infValue` in terms of `dist u₁ u₂`. -/
lemma infValue_perturbFun_le_add_dist (f : X × Y → EReal) (K : X → Set Y)
    (u₁ u₂ : (X × Y) →ᵇ ℝ) (x : X) :
    infValue (perturbFun f u₁) K x ≤ infValue (perturbFun f u₂) K x + (dist u₁ u₂ : EReal) := by
  simpa only [← perturbFun_add, add_sub_cancel, ← dist_eq_norm] using
    infValue_perturbFun_le_infValue_add_norm (perturbFun f u₂) K (u₁ - u₂) x

/-- Uniform lower Lipschitz bound $v_f - \|u\|_\infty \le v_{f + u}$ on `supInfValue`. -/
theorem supInfValue_sub_norm_le_supInfValue_perturbFun (f : X × Y → EReal) (K : X → Set Y)
    (u : (X × Y) →ᵇ ℝ) : supInfValue f K - (‖u‖ : EReal) ≤ supInfValue (perturbFun f u) K := by
  rw [supInfValue_def, sub_eq_add_neg, ← EReal.coe_neg, ← iSup_add_coe_right]
  refine iSup_le fun x ↦ ?_
  rw [EReal.coe_neg, ← sub_eq_add_neg]
  exact (infValue_sub_norm_le_infValue_perturbFun f K u x).trans
    (infValue_le_supInfValue (perturbFun f u) K x)

/-- Uniform upper Lipschitz bound $v_{f + u} \le v_f + \|u\|_\infty$ on `supInfValue`. -/
theorem supInfValue_perturbFun_le_supInfValue_add_norm (f : X × Y → EReal) (K : X → Set Y)
    (u : (X × Y) →ᵇ ℝ) : supInfValue (perturbFun f u) K ≤ supInfValue f K + (‖u‖ : EReal) := by
  rw [supInfValue_def (perturbFun f u), supInfValue_def f, ← iSup_add_coe_right]
  exact iSup_le fun x ↦ (infValue_perturbFun_le_infValue_add_norm f K u x).trans
    (le_iSup (fun z : X ↦ infValue f K z + (‖u‖ : EReal)) x)

/-- Two-perturbation uniform bound $v_{f + u_1} \le v_{f + u_2} + \mathrm{dist}(u_1, u_2)$. -/
lemma supInfValue_perturbFun_le_add_dist (f : X × Y → EReal) (K : X → Set Y)
    (u₁ u₂ : (X × Y) →ᵇ ℝ) :
    supInfValue (perturbFun f u₁) K ≤ supInfValue (perturbFun f u₂) K + (dist u₁ u₂ : EReal) := by
  simpa only [← perturbFun_add, add_sub_cancel, ← dist_eq_norm] using
    supInfValue_perturbFun_le_supInfValue_add_norm (perturbFun f u₂) K (u₁ - u₂)

/-- Effective-domain invariance for `infValue` under bounded continuous perturbations. -/
theorem effDom_infValue_perturbFun (f : X × Y → EReal) (K : X → Set Y) (u : (X × Y) →ᵇ ℝ) :
    effDom (infValue (perturbFun f u) K) = effDom (infValue f K) := by
  have hsub (g : X × Y → EReal) (v : (X × Y) →ᵇ ℝ) :
      effDom (infValue g K) ⊆ effDom (infValue (perturbFun g v) K) := fun x hx ↦ by
    refine ⟨?_, (infValue_perturbFun_le_infValue_add_norm g K v x).trans_lt
      (ereal_add_coe_lt_top_iff.mpr hx.2)⟩
    have hbot : ⊥ < infValue g K x - (‖v‖ : EReal) := by
      rw [sub_eq_add_neg, ← EReal.coe_neg, ereal_bot_lt_add_coe_iff]; exact hx.1
    exact hbot.trans_le (infValue_sub_norm_le_infValue_perturbFun g K v x)
  refine Subset.antisymm ?_ (hsub f u)
  have hinv : perturbFun (perturbFun f u) (-u) = f := by
    rw [← perturbFun_add, add_neg_cancel, perturbFun_zero]
  simpa only [hinv] using hsub (perturbFun f u) (-u)

/-- `IsProperBoundedAboveInf` is preserved under perturbation by any
$u \in C_b(X \times Y, \mathbb{R})$. -/
theorem IsProperBoundedAboveInf.perturbFun {f : X × Y → EReal} {K : X → Set Y}
    (hf : IsProperBoundedAboveInf f K) (u : (X × Y) →ᵇ ℝ) :
    IsProperBoundedAboveInf (perturbFun f u) K := by
  obtain ⟨⟨M, hM⟩, hprop⟩ := hf
  refine ⟨⟨M + ‖u‖, fun x ↦ ?_⟩, ?_⟩
  · rw [EReal.coe_add]
    exact (infValue_perturbFun_le_infValue_add_norm f K u x).trans
      (add_le_add_left (hM x) (‖u‖ : EReal))
  · rwa [IsProperEReal, effDom_infValue_perturbFun]

/-- Under `IsProperBoundedAboveInf f K`, $u \mapsto (v_{f + u}).\mathrm{toReal}$ is
$1$-Lipschitz. -/
theorem lipschitzWith_toReal_supInfValue_perturbFun {f : X × Y → EReal} {K : X → Set Y}
    (hf : IsProperBoundedAboveInf f K) :
    LipschitzWith 1 fun u : (X × Y) →ᵇ ℝ ↦ (supInfValue (perturbFun f u) K).toReal := by
  refine LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_le_iff]
  have hle (a b : (X × Y) →ᵇ ℝ) :
      (supInfValue (perturbFun f a) K).toReal -
        (supInfValue (perturbFun f b) K).toReal ≤ dist a b := by
    have hbound := supInfValue_perturbFun_le_add_dist f K a b
    rw [← (hf.perturbFun a).coe_toReal_supInfValue, ← (hf.perturbFun b).coe_toReal_supInfValue,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hbound
    linarith
  exact ⟨hle u₁ u₂, by simpa only [dist_comm] using hle u₂ u₁⟩

/-- Under `IsProperBoundedAboveInf f K`, the optimal value map
$u \mapsto \mathrm{supInfValue}\,(\mathrm{perturbFun}\,f\,u)\,K$ is continuous. -/
theorem continuous_supInfValue_perturbFun {f : X × Y → EReal} {K : X → Set Y}
    (hf : IsProperBoundedAboveInf f K) :
    Continuous fun u : (X × Y) →ᵇ ℝ ↦ supInfValue (perturbFun f u) K := by
  have heq : (fun u : (X × Y) →ᵇ ℝ ↦ supInfValue (perturbFun f u) K) =
      fun u ↦ ((supInfValue (perturbFun f u) K).toReal : EReal) :=
    funext fun u ↦ ((hf.perturbFun u).coe_toReal_supInfValue).symm
  rw [heq]
  exact continuous_coe_real_ereal.comp (lipschitzWith_toReal_supInfValue_perturbFun hf).continuous

/-- Separable-perturbation continuity invariance. -/
theorem continuous_perturbSeparable {f : X × Y → EReal} (hf : Continuous f) (g : X →ᵇ ℝ)
    (h : Y →ᵇ ℝ) : Continuous (perturbSeparable f g h) := by
  rw [perturbSeparable_eq_perturbFun]; exact continuous_perturbFun hf (separablePerturb g h)

/-- Separable-perturbation upper semicontinuity invariance. -/
theorem upperSemicontinuous_perturbSeparable {f : X × Y → EReal} (hf : UpperSemicontinuous f)
    (g : X →ᵇ ℝ) (h : Y →ᵇ ℝ) : UpperSemicontinuous (perturbSeparable f g h) := by
  rw [perturbSeparable_eq_perturbFun]
  exact upperSemicontinuous_perturbFun hf (separablePerturb g h)

/-- Separable-perturbation slicewise lower semicontinuity invariance. -/
theorem lowerSemicontinuous_snd_perturbSeparable {f : X × Y → EReal}
    (hf : ∀ x : X, LowerSemicontinuous fun y ↦ f (x, y)) (g : X →ᵇ ℝ) (h : Y →ᵇ ℝ) (x : X) :
    LowerSemicontinuous fun y ↦ perturbSeparable f g h (x, y) := by
  have heq : (fun y ↦ perturbSeparable f g h (x, y)) =
      fun y ↦ perturbFun f (separablePerturb g h) (x, y) :=
    congr_fun (congr_arg (fun F x y ↦ F (x, y)) (perturbSeparable_eq_perturbFun f g h)) x
  rw [heq]; exact lowerSemicontinuous_snd_perturbFun hf (separablePerturb g h) x

/-- Effective-domain invariance $\mathrm{dom}(f + g + h) = \mathrm{dom}(f)$. -/
theorem effDom_perturbSeparable (f : X × Y → EReal) (g : X →ᵇ ℝ) (h : Y →ᵇ ℝ) :
    effDom (perturbSeparable f g h) = effDom f := by
  rw [perturbSeparable_eq_perturbFun, effDom_perturbFun]

/-- Effective-domain invariance for `infValue` under separable perturbations. -/
theorem effDom_infValue_perturbSeparable (f : X × Y → EReal) (K : X → Set Y) (g : X →ᵇ ℝ)
    (h : Y →ᵇ ℝ) : effDom (infValue (perturbSeparable f g h) K) = effDom (infValue f K) := by
  rw [perturbSeparable_eq_perturbFun, effDom_infValue_perturbFun]

/-- `IsProperBoundedAboveInf` is preserved under separable perturbations. -/
theorem IsProperBoundedAboveInf.perturbSeparable {f : X × Y → EReal} {K : X → Set Y}
    (hf : IsProperBoundedAboveInf f K) (g : X →ᵇ ℝ) (h : Y →ᵇ ℝ) :
    IsProperBoundedAboveInf (perturbSeparable f g h) K := by
  rw [perturbSeparable_eq_perturbFun]; exact hf.perturbFun (separablePerturb g h)

/-- Uniform upper bound on `infValue` under separable perturbations $(g, h)$. -/
lemma infValue_perturbSeparable_le_infValue_add (f : X × Y → EReal) (K : X → Set Y)
    (g : X →ᵇ ℝ) (h : Y →ᵇ ℝ) (x : X) :
    infValue (perturbSeparable f g h) K x ≤ infValue f K x + ((‖g‖ + ‖h‖ : ℝ) : EReal) := by
  rw [perturbSeparable_eq_perturbFun]
  exact (infValue_perturbFun_le_infValue_add_norm f K (separablePerturb g h) x).trans
    (add_le_add_right (EReal.coe_le_coe_iff.mpr (norm_separablePerturb_le g h)) (infValue f K x))

/-- Uniform lower bound on `infValue` under separable perturbations $(g, h)$. -/
lemma infValue_sub_le_infValue_perturbSeparable (f : X × Y → EReal) (K : X → Set Y)
    (g : X →ᵇ ℝ) (h : Y →ᵇ ℝ) (x : X) :
    infValue f K x - ((‖g‖ + ‖h‖ : ℝ) : EReal) ≤ infValue (perturbSeparable f g h) K x := by
  rw [perturbSeparable_eq_perturbFun]
  refine le_trans ?_ (infValue_sub_norm_le_infValue_perturbFun f K (separablePerturb g h) x)
  rw [sub_eq_add_neg, sub_eq_add_neg, ← EReal.coe_neg, ← EReal.coe_neg]
  exact add_le_add_right (EReal.coe_le_coe_iff.mpr (neg_le_neg (norm_separablePerturb_le g h))) _

/-- Uniform upper bound on `supInfValue` under separable perturbations $(g, h)$. -/
lemma supInfValue_perturbSeparable_le_supInfValue_add (f : X × Y → EReal) (K : X → Set Y)
    (g : X →ᵇ ℝ) (h : Y →ᵇ ℝ) :
    supInfValue (perturbSeparable f g h) K ≤ supInfValue f K + ((‖g‖ + ‖h‖ : ℝ) : EReal) := by
  rw [perturbSeparable_eq_perturbFun]
  exact (supInfValue_perturbFun_le_supInfValue_add_norm f K (separablePerturb g h)).trans
    (add_le_add_right (EReal.coe_le_coe_iff.mpr (norm_separablePerturb_le g h)) (supInfValue f K))

/-- Uniform lower bound on `supInfValue` under separable perturbations $(g, h)$. -/
lemma supInfValue_sub_le_supInfValue_perturbSeparable (f : X × Y → EReal) (K : X → Set Y)
    (g : X →ᵇ ℝ) (h : Y →ᵇ ℝ) :
    supInfValue f K - ((‖g‖ + ‖h‖ : ℝ) : EReal) ≤ supInfValue (perturbSeparable f g h) K := by
  rw [perturbSeparable_eq_perturbFun]
  refine le_trans ?_ (supInfValue_sub_norm_le_supInfValue_perturbFun f K (separablePerturb g h))
  rw [sub_eq_add_neg, sub_eq_add_neg, ← EReal.coe_neg, ← EReal.coe_neg]
  exact add_le_add_right (EReal.coe_le_coe_iff.mpr (neg_le_neg (norm_separablePerturb_le g h))) _

end PerturbationInvarianceAndBounds

/-! ### Semicontinuity of `infValue`, Berge's Theorem, and Perturbation Attainment -/

section SemicontinuityAndBerge

/-- If $f : X \times Y \to [-\infty, +\infty]$ is upper semicontinuous and
$K : X \rightrightarrows Y$ is lower hemicontinuous, then `infValue f K` is upper semicontinuous
on $X$. -/
theorem upperSemicontinuous_infValue {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X × Y → EReal} {K : X → Set Y} (hf : UpperSemicontinuous f) (hK : LowerHemicontinuous K) :
    UpperSemicontinuous (infValue f K) := by
  intro x₁ c hc
  obtain ⟨y₁, hy₁K, hy₁c⟩ := infValue_lt_iff.mp hc
  obtain ⟨U, V, hU, hV, hx₁U, hy₁V, hUV⟩ := isOpen_prod_iff.mp (hf.isOpen_preimage c) x₁ y₁ hy₁c
  have hmeet : ∀ᶠ x in 𝓝 x₁, (K x ∩ V).Nonempty :=
    lowerHemicontinuousAt_iff.mp (hK x₁) V hV ⟨y₁, hy₁K, hy₁V⟩
  filter_upwards [hU.mem_nhds hx₁U, hmeet] with x hxU ⟨y, hyK, hyV⟩
  exact (infValue_le_of_mem hyK).trans_lt (hUV (Set.mk_mem_prod hxU hyV))

/-- If $f : X \times Y \to [-\infty, +\infty]$ is lower semicontinuous and
$K : X \rightrightarrows Y$ is upper hemicontinuous with compact fibers, then `infValue f K` is
lower semicontinuous on $X$. -/
theorem lowerSemicontinuous_infValue {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X × Y → EReal} {K : X → Set Y} (hf : LowerSemicontinuous f)
    (hK_usc : UpperHemicontinuous K) (hK_comp : ∀ x : X, IsCompact (K x)) :
    LowerSemicontinuous (infValue f K) := by
  intro x₀ c hc
  obtain ⟨c', hcc', hc'⟩ := exists_between hc
  have hopen : IsOpen (f ⁻¹' Set.Ioi c') := hf.isOpen_preimage c'
  have hprod : ∀ y : K x₀, ∃ UV : Set X × Set Y,
      IsOpen UV.1 ∧ IsOpen UV.2 ∧ x₀ ∈ UV.1 ∧ (y : Y) ∈ UV.2 ∧
        UV.1 ×ˢ UV.2 ⊆ f ⁻¹' Set.Ioi c' := fun ⟨y, hy⟩ ↦ by
    obtain ⟨U, V, hU, hV, hx₀U, hyV, hUV⟩ :=
      isOpen_prod_iff.mp hopen x₀ y (hc'.trans_le (infValue_le_of_mem hy))
    exact ⟨(U, V), hU, hV, hx₀U, hyV, hUV⟩
  choose UV hU_open hV_open hx₀U hyV hUV using hprod
  have hcov : K x₀ ⊆ ⋃ i : K x₀, (UV i).2 := fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hyV ⟨y, hy⟩⟩
  obtain ⟨s, hs_cov⟩ :=
    (hK_comp x₀).elim_finite_subcover (fun i : K x₀ ↦ (UV i).2) (fun i ↦ hV_open i) hcov
  let U₁ : Set X := ⋂ i ∈ s, (UV i).1
  let V₁ : Set Y := ⋃ i ∈ s, (UV i).2
  have hU₁_open : IsOpen U₁ := isOpen_biInter_finset fun i _ ↦ hU_open i
  have hx₀U₁ : x₀ ∈ U₁ := Set.mem_iInter₂.mpr fun i _ ↦ hx₀U i
  have hV₁_open : IsOpen V₁ := isOpen_biUnion fun i _ ↦ hV_open i
  filter_upwards [hU₁_open.mem_nhds hx₀U₁, hK_usc.forall_isOpen x₀ V₁ hV₁_open hs_cov]
    with x hxU₁ hxK
  refine hcc'.trans_le (le_infValue_iff.mpr fun y hyK ↦ ?_)
  obtain ⟨i, his, hyi⟩ := Set.mem_iUnion₂.mp (hxK hyK)
  exact (hUV i (Set.mk_mem_prod (Set.mem_iInter₂.mp hxU₁ i his) hyi)).le

/-- If $f : X \times Y \to [-\infty, +\infty]$ is continuous and $K : X \rightrightarrows Y$ is
both lower and upper hemicontinuous with compact fibers, then `infValue f K` is continuous. -/
theorem continuous_infValue {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X × Y → EReal} {K : X → Set Y} (hf : Continuous f) (hK_lsc : LowerHemicontinuous K)
    (hK_usc : UpperHemicontinuous K) (hK_comp : ∀ x : X, IsCompact (K x)) :
    Continuous (infValue f K) :=
  continuous_iff_lower_upperSemicontinuous.mpr
    ⟨lowerSemicontinuous_infValue hf.lowerSemicontinuous hK_usc hK_comp,
      upperSemicontinuous_infValue hf.upperSemicontinuous hK_lsc⟩

/-- **Berge's continuity theorem for extended real-valued infimal value functions**: if $f$ and $K$
satisfy `IsProperBoundedAboveInf f K`, $f : X \times Y \to [-\infty, +\infty]$ is continuous, and
$K : X \rightrightarrows Y$ is both lower and upper hemicontinuous with compact fibers, then
$x \mapsto \inf_{y \in K(x)} f(x, y)$ is proper, strictly below $+\infty$ everywhere on $X$, and
continuous on $X$. -/
theorem berge_infValue_proper_continuous {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X × Y → EReal} {K : X → Set Y} (hfA1 : IsProperBoundedAboveInf f K)
    (hf : Continuous f) (hK_lsc : LowerHemicontinuous K) (hK_usc : UpperHemicontinuous K)
    (hK_comp : ∀ x : X, IsCompact (K x)) :
    IsProperEReal (infValue f K) ∧ (∀ x : X, infValue f K x < ⊤) ∧ Continuous (infValue f K) :=
  ⟨hfA1.isProperEReal_infValue, hfA1.infValue_lt_top,
    continuous_infValue hf hK_lsc hK_usc hK_comp⟩

/-- Under `IsProperBoundedAboveInf f K`, for any $\varepsilon > 0$ and $\delta > 0$, there exist
$x_0 \in X$ and $y_0 \in K(x_0)$ with $v_f - \varepsilon < w(x_0)$ and
$f(x_0, y_0) < w(x_0) + \delta$. -/
theorem exists_approx_supInf_points {X Y : Type*} {f : X × Y → EReal} {K : X → Set Y}
    (hfA1 : IsProperBoundedAboveInf f K) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ x₀ : X, ∃ y₀ ∈ K x₀,
      supInfValue f K - (ε : EReal) < infValue f K x₀ ∧
        f (x₀, y₀) < infValue f K x₀ + (δ : EReal) := by
  let v : ℝ := (supInfValue f K).toReal
  have hv : (v : EReal) = supInfValue f K := hfA1.coe_toReal_supInfValue
  have hv_lt : supInfValue f K - (ε : EReal) < supInfValue f K := by
    rw [← hv, ← EReal.coe_sub, EReal.coe_lt_coe_iff]; linarith
  obtain ⟨x₀, hx₀⟩ := lt_supInfValue_iff.mp hv_lt
  have hx₀_bot : ⊥ < infValue f K x₀ :=
    (by rw [← hv, ← EReal.coe_sub]; exact EReal.bot_lt_coe (v - ε) :
      ⊥ < supInfValue f K - (ε : EReal)).trans hx₀
  let w₀ : ℝ := (infValue f K x₀).toReal
  have hw₀ : (w₀ : EReal) = infValue f K x₀ :=
    EReal.coe_toReal (hfA1.infValue_lt_top x₀).ne hx₀_bot.ne'
  have hw₀_lt : infValue f K x₀ < infValue f K x₀ + (δ : EReal) := by
    rw [← hw₀, ← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith
  obtain ⟨y₀, hy₀K, hy₀⟩ := infValue_lt_iff.mp hw₀_lt
  exact ⟨x₀, y₀, hy₀K, hx₀, hy₀⟩

/-- On a completely regular space $Z$, for every open neighborhood $U$ of $z_0 \in Z$, there exists
$\psi \in C_b(Z, \mathbb{R})$ taking values in $[0, 1]$ with $\psi(z_0) = 0$, $\|\psi\|_\infty \le
1$, and $\psi(z) = 1$ for all $z \notin U$. -/
theorem exists_bcf_Icc_zero_one_of_isOpen {Z : Type*} [TopologicalSpace Z]
    [CompletelyRegularSpace Z] {z₀ : Z} {U : Set Z} (hU : IsOpen U) (hz₀ : z₀ ∈ U) :
    ∃ ψ : Z →ᵇ ℝ, (∀ z : Z, 0 ≤ ψ z) ∧ (∀ z : Z, ψ z ≤ 1) ∧ ‖ψ‖ ≤ 1 ∧
      ψ z₀ = 0 ∧ ∀ z : Z, z ∉ U → ψ z = 1 := by
  obtain ⟨q, hq_cont, hq0, hq1⟩ := CompletelyRegularSpace.completely_regular_isOpen z₀ U hU hz₀
  have hg_cont : Continuous fun z : Z ↦ (q z : ℝ) := continuous_subtype_val.comp hq_cont
  have hg_norm : ∀ z : Z, ‖(q z : ℝ)‖ ≤ 1 := fun z ↦ by
    rw [Real.norm_of_nonneg (unitInterval.nonneg (q z))]; exact unitInterval.le_one (q z)
  let ψ : Z →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z : Z ↦ (q z : ℝ)) hg_cont 1 hg_norm
  refine ⟨ψ, fun z ↦ unitInterval.nonneg (q z), fun z ↦ unitInterval.le_one (q z),
    BoundedContinuousFunction.norm_ofNormedAddCommGroup_le hg_cont zero_le_one hg_norm, ?_, ?_⟩
  · change (q z₀ : ℝ) = 0; rw [hq0]; rfl
  · intro z hz; change (q z : ℝ) = 1; rw [hq1 hz]; rfl

private lemma exists_nonneg_bcf_min_attained {Z : Type*} [TopologicalSpace Z]
    [CompletelyRegularSpace Z] {φ : Z → EReal} {S : Set Z} {z₀ : Z} (hz₀ : z₀ ∈ S)
    {w₀ φ₀ η : ℝ} (hw₀ : (w₀ : EReal) = sInf (φ '' S)) (hφ₀ : (φ₀ : EReal) = φ z₀)
    (hφ_lsc : LowerSemicontinuous φ) (hη_gap : φ₀ - w₀ < η) :
    ∃ h : Z →ᵇ ℝ, (∀ z : Z, 0 ≤ h z) ∧ h z₀ = 0 ∧ ‖h‖ ≤ η ∧
      ∀ z ∈ S, (φ₀ : EReal) ≤ φ z + (h z : EReal) := by
  classical
  have hw₀_le : w₀ ≤ φ₀ :=
    EReal.coe_le_coe_iff.mp (by rw [hw₀, hφ₀]; exact sInf_le ⟨z₀, hz₀, rfl⟩)
  let a : ℝ := φ₀ - w₀
  have ha : 0 ≤ a := sub_nonneg.mpr hw₀_le
  let γ : ℝ := η - a
  have hγ : 0 < γ := sub_pos.mpr hη_gap
  have haγ : a + γ = η := add_sub_cancel a η
  have hη : 0 ≤ η := haγ ▸ add_nonneg ha hγ.le
  let V : ℕ → Set Z := fun n ↦ φ ⁻¹' Set.Ioi (((φ₀ - γ / 2 ^ (n + 1) : ℝ) : EReal))
  have hz₀V (n : ℕ) : z₀ ∈ V n := by
    change ((φ₀ - γ / 2 ^ (n + 1) : ℝ) : EReal) < φ z₀
    rw [← hφ₀, EReal.coe_lt_coe_iff]
    have hpos : 0 < γ / 2 ^ (n + 1) := div_pos hγ (by positivity)
    linarith
  choose ψ hψ_nonneg hψ_le_one hψ_norm hψ_z₀ hψ_out using
    fun n : ℕ ↦ exists_bcf_Icc_zero_one_of_isOpen (hφ_lsc.isOpen_preimage _) (hz₀V n)
  let c : ℕ → ℝ := fun k ↦ γ / 2 ^ (k + 1)
  have hc_pos (k : ℕ) : 0 < c k := div_pos hγ (by positivity)
  have hc_hasSum : HasSum c γ :=
    (hasSum_geometric_two' γ).congr fun k ↦ by simp only [c, div_div, ← pow_succ']
  let term : ℕ → (Z →ᵇ ℝ) := fun k ↦ c k • ψ (k + 1)
  have hterm_sum : Summable term := Summable.of_norm_bounded hc_hasSum.summable fun k ↦ by
    rw [norm_smul, Real.norm_of_nonneg (hc_pos k).le]
    exact mul_le_of_le_one_right (hc_pos k).le (hψ_norm (k + 1))
  let tail : Z →ᵇ ℝ := ∑' k : ℕ, term k
  have htail_apply (z : Z) : tail z = ∑' k : ℕ, c k * ψ (k + 1) z :=
    ((hterm_sum.hasSum.map (BoundedContinuousFunction.evalCLM ℝ z).toAddMonoidHom
      (BoundedContinuousFunction.evalCLM ℝ z).continuous).tsum_eq).symm
  have hpoint_sum (z : Z) : Summable (fun k : ℕ ↦ c k * ψ (k + 1) z) :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hc_pos k).le (hψ_nonneg (k + 1) z))
      (fun k ↦ mul_le_of_le_one_right (hc_pos k).le (hψ_le_one (k + 1) z)) hc_hasSum.summable
  have htail_nonneg (z : Z) : 0 ≤ tail z :=
    htail_apply z ▸ tsum_nonneg fun k ↦ mul_nonneg (hc_pos k).le (hψ_nonneg (k + 1) z)
  have htail_le (z : Z) : tail z ≤ γ := by
    rw [htail_apply z, ← hc_hasSum.tsum_eq]
    exact Summable.tsum_le_tsum
      (fun k ↦ mul_le_of_le_one_right (hc_pos k).le (hψ_le_one (k + 1) z))
      (hpoint_sum z) hc_hasSum.summable
  let h : Z →ᵇ ℝ := a • ψ 0 + tail
  have hh_nonneg (z : Z) : 0 ≤ h z :=
    add_nonneg (mul_nonneg ha (hψ_nonneg 0 z)) (htail_nonneg z)
  have hh_le_η (z : Z) : h z ≤ η := by
    calc
      h z = a * ψ 0 z + tail z := rfl
      _ ≤ a * 1 + γ := add_le_add (mul_le_mul_of_nonneg_left (hψ_le_one 0 z) ha) (htail_le z)
      _ = η := by rw [mul_one, haγ]
  have hh_z₀ : h z₀ = 0 := by
    change a * ψ 0 z₀ + tail z₀ = 0
    rw [hψ_z₀ 0, mul_zero, zero_add, htail_apply z₀]; simp [hψ_z₀]
  have hh_norm : ‖h‖ ≤ η := (BoundedContinuousFunction.norm_le hη).mpr fun z ↦ by
    rw [Real.norm_of_nonneg (hh_nonneg z)]; exact hh_le_η z
  refine ⟨h, hh_nonneg, hh_z₀, hh_norm, fun z hzS ↦ ?_⟩
  by_cases hz0 : z ∈ V 0
  · by_cases hall : ∀ k : ℕ, z ∈ V (k + 1)
    · have hφ_ge : (φ₀ : EReal) ≤ φ z := by
        induction hφz : φ z with
        | bot =>
          have hlt : ((φ₀ - γ / 2 ^ (0 + 1) : ℝ) : EReal) < φ z := hz0
          rw [hφz] at hlt; exact absurd hlt not_lt_bot
        | top => exact le_top
        | coe r =>
          rw [EReal.coe_le_coe_iff]
          by_contra! hr
          obtain ⟨k, hk⟩ :=
            (hc_hasSum.summable.tendsto_atTop_zero.eventually (gt_mem_nhds (sub_pos.mpr hr))).exists
          have hvk : φ₀ - c (k + 1) < r := by
            have hm : ((φ₀ - c (k + 1) : ℝ) : EReal) < φ z := hall k
            rw [hφz] at hm; exact EReal.coe_lt_coe_iff.mp hm
          have hck_le : c (k + 1) ≤ c k := div_le_div_of_nonneg_left hγ.le (by positivity)
            (pow_le_pow_right₀ (by norm_num) (Nat.le_succ (k + 1)))
          linarith
      exact hφ_ge.trans (le_add_of_nonneg_right (EReal.coe_nonneg.mpr (hh_nonneg z)))
    · push Not at hall
      let k₀ : ℕ := Nat.find hall
      have hk₀_out : z ∉ V (k₀ + 1) := Nat.find_spec hall
      have hk₀_in : z ∈ V k₀ := by
        rcases Nat.eq_zero_or_pos k₀ with hk₀_zero | hk₀_pos
        · simpa [hk₀_zero] using hz0
        · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk₀_pos.ne'
          have hlt : m < k₀ := by omega
          have hnot : ¬ z ∉ V (m + 1) := Nat.find_min hall hlt
          rw [hm]; exact not_not.mp hnot
      have hhz_ge : c k₀ ≤ h z := by
        have hterm_ge : c k₀ ≤ tail z := by
          rw [htail_apply z]
          calc
            c k₀ = c k₀ * ψ (k₀ + 1) z := by rw [hψ_out (k₀ + 1) z hk₀_out, mul_one]
            _ ≤ ∑' k : ℕ, c k * ψ (k + 1) z :=
              (hpoint_sum z).le_tsum k₀ fun k _ ↦ mul_nonneg (hc_pos k).le (hψ_nonneg (k + 1) z)
        exact hterm_ge.trans (le_add_of_nonneg_left (mul_nonneg ha (hψ_nonneg 0 z)))
      calc
        (φ₀ : EReal) = ((φ₀ - c k₀ : ℝ) : EReal) + (c k₀ : EReal) := by
          rw [← EReal.coe_add, sub_add_cancel]
        _ ≤ φ z + (h z : EReal) := add_le_add (le_of_lt hk₀_in) (EReal.coe_le_coe_iff.mpr hhz_ge)
  · have hhz_ge : a ≤ h z := by
      calc
        a = a * ψ 0 z + 0 := by rw [hψ_out 0 z hz0, mul_one, add_zero]
        _ ≤ a * ψ 0 z + tail z := add_le_add_right (htail_nonneg z) (a * ψ 0 z)
    calc
      (φ₀ : EReal) = (w₀ : EReal) + (a : EReal) := by rw [← EReal.coe_add]; simp [a]
      _ ≤ φ z + (h z : EReal) :=
        add_le_add (hw₀ ▸ sInf_le ⟨z, hzS, rfl⟩) (EReal.coe_le_coe_iff.mpr hhz_ge)

/-- **Non-negative separable perturbation attainment lemma**: let $X$ and $Y$ be completely regular
topological spaces, let $f : X \times Y \to [-\infty, +\infty]$ and $K : X \rightrightarrows Y$
satisfy `IsProperBoundedAboveInf f K`, `UpperSemicontinuous f`, and slicewise lower semicontinuity
of $f(x, \cdot)$, and assume $K$ is lower hemicontinuous. Given $\varepsilon, \delta \in
\mathbb{R}$, $x_0 \in X$ with $v_f - \varepsilon < w(x_0)$, and $y_0 \in K(x_0)$ with
$f(x_0, y_0) < w(x_0) + \delta$ (which automatically imply $\varepsilon > 0$ and $\delta > 0$),
there exist non-negative bounded continuous functions $g_0 \in C_b(X, \mathbb{R})$ and
$h_0 \in C_b(Y, \mathbb{R})$ such that $g_0(x_0) = h_0(y_0) = 0$, $\|g_0\|_\infty \le \varepsilon$,
$\|h_0\|_\infty \le \delta$, and $(x_0, y_0)$ solves the perturbed sup-inf problem for
$f - g_0 + h_0$. -/
theorem exists_nonneg_perturb_isSupInfSolution {X Y : Type*} [TopologicalSpace X]
    [CompletelyRegularSpace X] [TopologicalSpace Y] [CompletelyRegularSpace Y]
    {f : X × Y → EReal} {K : X → Set Y} (hfA1 : IsProperBoundedAboveInf f K)
    (hfA2 : UpperSemicontinuous f) (hfA3 : ∀ x : X, LowerSemicontinuous fun y ↦ f (x, y))
    (hK_lsc : LowerHemicontinuous K) {ε δ : ℝ}
    {x₀ : X} (hx₀ : supInfValue f K - (ε : EReal) < infValue f K x₀)
    {y₀ : Y} (hy₀K : y₀ ∈ K x₀) (hy₀ : f (x₀, y₀) < infValue f K x₀ + (δ : EReal)) :
    ∃ (g₀ : X →ᵇ ℝ) (h₀ : Y →ᵇ ℝ),
      (∀ x : X, 0 ≤ g₀ x) ∧ (∀ y : Y, 0 ≤ h₀ y) ∧
        g₀ x₀ = 0 ∧ h₀ y₀ = 0 ∧ ‖g₀‖ ≤ ε ∧ ‖h₀‖ ≤ δ ∧
          IsSupInfSolution (perturbSeparable f (-g₀) h₀) K (x₀, y₀) := by
  let v : ℝ := (supInfValue f K).toReal
  have hv : (v : EReal) = supInfValue f K := hfA1.coe_toReal_supInfValue
  have hx₀_bot : ⊥ < infValue f K x₀ :=
    (by rw [← hv, ← EReal.coe_sub]; exact EReal.bot_lt_coe (v - ε) :
      ⊥ < supInfValue f K - (ε : EReal)).trans hx₀
  let w₀ : ℝ := (infValue f K x₀).toReal
  have hw₀ : (w₀ : EReal) = infValue f K x₀ :=
    EReal.coe_toReal (hfA1.infValue_lt_top x₀).ne hx₀_bot.ne'
  have hvw₀_lt : v - w₀ < ε := by
    have hlt : ((v - ε : ℝ) : EReal) < (w₀ : EReal) := by rwa [EReal.coe_sub, hv, hw₀]
    linarith [EReal.coe_lt_coe_iff.mp hlt]
  have hf₀_bot : ⊥ < f (x₀, y₀) := hx₀_bot.trans_le (infValue_le_of_mem hy₀K)
  have hf₀_top : f (x₀, y₀) < ⊤ :=
    hy₀.trans (by rw [← hw₀, ← EReal.coe_add]; exact EReal.coe_lt_top (w₀ + δ))
  let f₀ : ℝ := (f (x₀, y₀)).toReal
  have hf₀ : (f₀ : EReal) = f (x₀, y₀) := EReal.coe_toReal hf₀_top.ne hf₀_bot.ne'
  have hf₀_lt : f₀ - w₀ < δ := by
    have hlt : (f₀ : EReal) < ((w₀ + δ : ℝ) : EReal) := by rwa [EReal.coe_add, hf₀, hw₀]
    linarith [EReal.coe_lt_coe_iff.mp hlt]
  let ηX : ℝ := ε - (v - w₀)
  have hηX : 0 < ηX := sub_pos.mpr hvw₀_lt
  let a : ℝ := f₀ - w₀
  let δ' : ℝ := a + min (δ - a) (ηX / 2)
  have hδ'_gt : f₀ - w₀ < δ' := by
    have hmin_pos : 0 < min (δ - a) (ηX / 2) := lt_min (sub_pos.mpr hf₀_lt) (half_pos hηX)
    linarith
  have hδ'_le : δ' ≤ δ := by linarith [min_le_left (δ - a) (ηX / 2)]
  have hδ'_sub : δ' - a ≤ ηX / 2 := by linarith [min_le_right (δ - a) (ηX / 2)]
  obtain ⟨h₀, hh₀_nonneg, hh₀_y₀, hh₀_norm_δ', hh₀_min⟩ :=
    exists_nonneg_bcf_min_attained hy₀K hw₀ hf₀ (hfA3 x₀) hδ'_gt
  let f₁ : X × Y → EReal := perturbSeparable f 0 h₀
  let w₁ : X → EReal := infValue f₁ K
  have hf₁_y₀ : f₁ (x₀, y₀) = (f₀ : EReal) := by simp [f₁, hh₀_y₀, ← hf₀]
  have hw₁_x₀ : w₁ x₀ = (f₀ : EReal) := le_antisymm (hf₁_y₀ ▸ infValue_le_of_mem hy₀K)
    (le_infValue_iff.mpr fun y hyK ↦ by simpa [f₁] using hh₀_min y hyK)
  have hw₁_upper (x : X) : w₁ x ≤ ((v + δ' : ℝ) : EReal) := by
    calc
      w₁ x ≤ infValue f K x + ((‖(0 : X →ᵇ ℝ)‖ + ‖h₀‖ : ℝ) : EReal) :=
        infValue_perturbSeparable_le_infValue_add f K 0 h₀ x
      _ ≤ supInfValue f K + (δ' : EReal) := add_le_add (infValue_le_supInfValue f K x)
        (by rw [norm_zero, zero_add, EReal.coe_le_coe_iff]; exact hh₀_norm_δ')
      _ = ((v + δ' : ℝ) : EReal) := by rw [← hv, ← EReal.coe_add]
  have hv₁_le : supInfValue f₁ K ≤ ((v + δ' : ℝ) : EReal) := supInfValue_le_iff.mpr hw₁_upper
  have hv₁_bot : ⊥ < supInfValue f₁ K :=
    (EReal.bot_lt_coe f₀).trans_le (hw₁_x₀ ▸ infValue_le_supInfValue f₁ K x₀)
  have hv₁_top : supInfValue f₁ K < ⊤ := hv₁_le.trans_lt (EReal.coe_lt_top (v + δ'))
  let v₁ : ℝ := (supInfValue f₁ K).toReal
  have hv₁ : (v₁ : EReal) = supInfValue f₁ K := EReal.coe_toReal hv₁_top.ne hv₁_bot.ne'
  have hv₁_le_real : v₁ ≤ v + δ' := EReal.coe_le_coe_iff.mp (hv₁.symm ▸ hv₁_le)
  have hv₁_gap : (-f₀) - (-v₁) < ε := by
    have ha_def : f₀ = w₀ + a := by ring
    linarith
  have hw₁_usc : UpperSemicontinuous w₁ :=
    upperSemicontinuous_infValue (upperSemicontinuous_perturbSeparable hfA2 0 h₀) hK_lsc
  have hneg_w₁_lsc : LowerSemicontinuous (fun x : X ↦ -w₁ x) := by
    rw [lowerSemicontinuous_iff_isOpen_preimage]; intro c
    have hpre : (fun x : X ↦ -w₁ x) ⁻¹' Set.Ioi c = w₁ ⁻¹' Set.Iio (-c) := by
      ext x
      change c < EReal.negOrderIso (w₁ x) ↔ w₁ x < EReal.negOrderIso.symm c
      exact EReal.negOrderIso.lt_symm_apply
    rw [hpre]; exact hw₁_usc.isOpen_preimage (-c)
  have hneg_v₁_sInf : ((-v₁ : ℝ) : EReal) = sInf ((fun x : X ↦ -w₁ x) '' Set.univ) := by
    rw [Set.image_univ, sInf_range]
    refine le_antisymm (le_iInf fun x ↦ ?_) ?_
    · rw [EReal.coe_neg, EReal.neg_le_neg_iff, hv₁]; exact infValue_le_supInfValue f₁ K x
    · rw [← EReal.neg_le_neg_iff, EReal.coe_neg, neg_neg, hv₁]
      refine supInfValue_le_iff.mpr fun x ↦ ?_
      simpa only [neg_neg] using EReal.neg_le_neg_iff.mpr (iInf_le (fun z : X ↦ -w₁ z) x)
  have hneg_f₀ : ((-f₀ : ℝ) : EReal) = -w₁ x₀ := by rw [hw₁_x₀, EReal.coe_neg]
  obtain ⟨g₀, hg₀_nonneg, hg₀_x₀, hg₀_norm, hg₀_min⟩ :=
    exists_nonneg_bcf_min_attained (Set.mem_univ x₀) hneg_v₁_sInf hneg_f₀ hneg_w₁_lsc hv₁_gap
  refine ⟨g₀, h₀, hg₀_nonneg, hh₀_nonneg, hg₀_x₀, hh₀_y₀, hg₀_norm, hh₀_norm_δ'.trans hδ'_le, ?_⟩
  refine isSupInfSolution_of_le_of_ge hy₀K (fun y hyK ↦ ?_) (fun x ↦ ?_)
  · simp only [perturbSeparable_apply, FunLike.coe_neg, Pi.neg_apply, hg₀_x₀, hh₀_y₀,
      neg_zero, EReal.coe_zero, add_zero]
    exact hf₀ ▸ hh₀_min y hyK
  · rw [infValue_perturbSeparable_eq_add f K (-g₀) h₀ x,
      infValue_perturbSeparable_eq_add f K (-g₀) h₀ x₀]
    have hx₀_eval : (-g₀) x₀ = 0 := by simp [hg₀_x₀]
    rw [hx₀_eval, EReal.coe_zero, add_zero]
    change w₁ x + (((-g₀) x : ℝ) : EReal) ≤ w₁ x₀
    rw [hw₁_x₀]
    have hgx := hg₀_min x (Set.mem_univ x)
    induction hw₁x : w₁ x with
    | bot => simp
    | top => rw [hw₁x] at hgx; simp at hgx
    | coe r =>
      rw [hw₁x, ← EReal.coe_neg, ← EReal.coe_add, EReal.coe_le_coe_iff] at hgx
      have hneg_apply : (-g₀) x = -g₀ x := rfl
      rw [hneg_apply, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith

end SemicontinuityAndBerge

end Papers.arxiv_2609_28289
