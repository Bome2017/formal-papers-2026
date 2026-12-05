module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eigil Fjeldgren Rischel, "Convex Duality
   Made Difficult", arXiv:2603.09429 (v1), https://arxiv.org/abs/2603.09429, DOI:
   https://doi.org/10.4204/EPTCS.442.1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Papers.arxiv_2603_09429.EMinmaxMonoidal

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weak Duality, Strong Duality, and Projection Beck–Chevalley

This module formalizes Sections 5.1–5.2 (Propositions `efr-001W`, `efr-001X`, `efr-0029` and
Definition `efr-002F`) of Eigil Fjeldgren Rischel, *Convex Duality Made Difficult*
(`arXiv:2603.09429v1`), under standard Lean axioms. Solvable pairs (`efr-002T`, `efr-002V`,
`efr-002W`) live in `Papers.«arxiv-2603.09429».SolvablePairs`.

## Main declarations

* `Papers.«arxiv-2603.09429».MinmaxProblem.primalOptVal`,
  `Papers.«arxiv-2603.09429».MinmaxProblem.dualOptVal`, and
  `Papers.«arxiv-2603.09429».MinmaxProblem.weak_duality`: Primal and dual optimal values and weak
  duality $\sup_y \inf_x L(x, y) \le \inf_x \sup_y L(x, y)$.
* `Papers.«arxiv-2603.09429».MinmaxProblem.HasStrongDuality`: Strong duality $(L^+)^- = (L^-)^+$.
* `Papers.«arxiv-2603.09429».MinmaxProblem.IsNashEquilibrium`,
  `Papers.«arxiv-2603.09429».MinmaxProblem.exists_isNashEquilibrium_iff_state`,
  `Papers.«arxiv-2603.09429».MinmaxProblem.stateEquivNashEquilibrium`,
  `Papers.«arxiv-2603.09429».MinmaxProblem.IsNashEquilibrium.hasStrongDuality`, and
  `Papers.«arxiv-2603.09429».MinmaxProblem.hasStrongDuality_of_state`: Nash equilibria and the
  implication from a state $I \to L \otimes L^*$ to strong duality via
  $I = (I^+)^- \to (L^+)^- \otimes ((L^-)^+)^*$.
* `Papers.«arxiv-2603.09429».projectionSquare_isPullback`,
  `Papers.«arxiv-2603.09429».MinmaxProblem.projBeckChevalleyComparison`,
  `Papers.«arxiv-2603.09429».MinmaxProblem.HasProjectionBeckChevalley`, and
  `Papers.«arxiv-2603.09429».MinmaxProblem.hasStrongDuality_iff_hasProjectionBeckChevalley`: The
  projection pullback square $(X, *) \leftarrow (X, Y) \to (*, Y)$ over $(*, *)$ and the local
  Beck–Chevalley isomorphism condition $\pi_{X,!} \pi_Y^* L \xrightarrow{\sim} \pi_Y^* \pi_{X,!} L$.

## Source correspondence

* Proposition `efr-001W` (`convex.tex`, line 169): `MinmaxProblem.weak_duality`.
* Definition `efr-002F` (`convex.tex`, line 176): `MinmaxProblem.HasStrongDuality`.
* Proposition `efr-001X` (`convex.tex`, line 180):
  `MinmaxProblem.IsNashEquilibrium.hasStrongDuality`, `MinmaxProblem.hasStrongDuality_of_state`,
  `MinmaxProblem.stateEquivNashEquilibrium`, `MinmaxProblem.stateToOptTensorDual`.
* Proposition `efr-0029` (`convex.tex`, line 190): `projectionSquare_isPullback`,
  `MinmaxProblem.HasProjectionBeckChevalley`,
  `MinmaxProblem.hasStrongDuality_iff_hasProjectionBeckChevalley`.

## Formalization notes

None in this module; see `Papers/arxiv-2603.09429/README.md` (`## Formalization Notes`).
-/

@[expose] public section

open Convexity Filter Topology

namespace Papers.arxiv_2603_09429

open scoped Papers.arxiv_2603_09429

section WeakAndStrongDuality

variable {X Y : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]

/-- Primal optimal value $(L^+)^- = \inf_{x \in X} \sup_{y \in Y} L(x, y) \in
$\overline{\mathbb{R}}$. -/
noncomputable def MinmaxProblem.primalOptVal (L : MinmaxProblem X Y) : EReal :=
  ⨅ x : X, L.primalVal x

/-- Dual optimal value $(L^-)^+ = \sup_{y \in Y} \inf_{x \in X} L(x, y) \in
$\overline{\mathbb{R}}$. -/
noncomputable def MinmaxProblem.dualOptVal (L : MinmaxProblem X Y) : EReal :=
  ⨆ y : Y, L.dualVal y

/-- **Weak duality** (Proposition `efr-001W`):
$\sup_{y \in Y} \inf_{x \in X} L(x, y) \le \inf_{x \in X} \sup_{y \in Y} L(x, y)$. -/
theorem MinmaxProblem.weak_duality (L : MinmaxProblem X Y) :
    L.dualOptVal ≤ L.primalOptVal := by
  refine iSup_le fun y ↦ le_iInf fun x ↦ ?_
  exact (iInf_le (fun x' : X ↦ (L.payoff (x', y) : EReal)) x).trans
    (le_iSup (fun y' : Y ↦ (L.payoff (x, y') : EReal)) y)

/-- A minmax problem $L$ satisfies *strong duality* if $(L^+)^- = (L^-)^+$
(Definition `efr-002F`). -/
def MinmaxProblem.HasStrongDuality (L : MinmaxProblem X Y) : Prop :=
  L.primalOptVal = L.dualOptVal

lemma MinmaxProblem.primalOptVal_def (L : MinmaxProblem X Y) :
    L.primalOptVal = ⨅ x : X, L.primalVal x := rfl

lemma MinmaxProblem.dualOptVal_def (L : MinmaxProblem X Y) :
    L.dualOptVal = ⨆ y : Y, L.dualVal y := rfl

lemma MinmaxProblem.hasStrongDuality_def (L : MinmaxProblem X Y) :
    L.HasStrongDuality ↔ L.primalOptVal = L.dualOptVal := Iff.rfl

lemma MinmaxProblem.hasStrongDuality_iff_le (L : MinmaxProblem X Y) :
    L.HasStrongDuality ↔ L.primalOptVal ≤ L.dualOptVal :=
  ⟨fun h ↦ h.le, fun h ↦ le_antisymm h L.weak_duality⟩

lemma MinmaxProblem.flipDual_primalOptVal (L : MinmaxProblem X Y) :
    L.flipDual.primalOptVal = -L.dualOptVal := by
  dsimp [MinmaxProblem.primalOptVal, MinmaxProblem.dualOptVal]
  refine le_antisymm ?_ ?_
  · refine EReal.neg_le_neg_iff.mp ?_
    rw [neg_neg]
    refine iSup_le fun y ↦ ?_
    have h := iInf_le (fun z : Y ↦ L.flipDual.primalVal z) y
    rw [L.flipDual_primalVal] at h
    exact EReal.neg_le_neg_iff.mp (by simpa using h)
  · refine le_iInf fun y ↦ ?_
    rw [L.flipDual_primalVal]
    exact EReal.neg_le_neg_iff.mpr (le_iSup (fun z : Y ↦ L.dualVal z) y)

lemma MinmaxProblem.flipDual_dualOptVal (L : MinmaxProblem X Y) :
    L.flipDual.dualOptVal = -L.primalOptVal := by
  have h := L.flipDual.flipDual_primalOptVal
  rw [L.flipDual_flipDual] at h
  have hneg := congr_arg Neg.neg h
  simpa using hneg.symm

/-- Dualizing a minmax problem preserves strong duality. -/
theorem MinmaxProblem.hasStrongDuality_flipDual_iff (L : MinmaxProblem X Y) :
    L.flipDual.HasStrongDuality ↔ L.HasStrongDuality := by
  unfold MinmaxProblem.HasStrongDuality
  rw [L.flipDual_primalOptVal, L.flipDual_dualOptVal, neg_inj, eq_comm]

/-- Shifting a minmax problem by an additive constant $c \in \mathbb{R}$. -/
@[simps]
def MinmaxProblem.addConst (L : MinmaxProblem X Y) (c : ℝ) : MinmaxProblem X Y where
  payoff p := L.payoff p + c
  convex_left y := (L.convex_left y).add (IsConvexFn.const c)
  concave_right x := (L.concave_right x).add (IsConcaveFn.const c)

lemma MinmaxProblem.addConst_primalVal (L : MinmaxProblem X Y) (c : ℝ) (x : X) :
    (L.addConst c).primalVal x = L.primalVal x + (c : EReal) := by
  rw [MinmaxProblem.primalVal_def, MinmaxProblem.primalVal_def]
  dsimp [MinmaxProblem.addConst]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun y ↦ ?_
    exact add_le_add_left (le_iSup (fun y' : Y ↦ (L.payoff (x, y') : EReal)) y) (c : EReal)
  · rcases eq_or_ne (⨆ y : Y, (L.payoff (x, y) : EReal)) ⊥ with hbot | hnbot
    · simp [hbot]
    rcases eq_or_ne (⨆ y : Y, (L.payoff (x, y) : EReal)) ⊤ with htop | hntop
    · rw [htop, EReal.top_add_coe]
      by_contra hne
      obtain ⟨r, hr, _⟩ := EReal.lt_iff_exists_real_btwn.mp (lt_of_not_ge hne)
      have hgt : ((r - c : ℝ) : EReal) < ⨆ y : Y, (L.payoff (x, y) : EReal) := by
        rw [htop]
        exact EReal.coe_lt_top _
      obtain ⟨y₀, hy₀⟩ := lt_iSup_iff.mp hgt
      have hy₀' : r - c < L.payoff (x, y₀) := by exact_mod_cast hy₀
      have hle_sup : ((L.payoff (x, y₀) + c : ℝ) : EReal) ≤
          ⨆ y : Y, ((L.payoff (x, y) + c : ℝ) : EReal) :=
        le_iSup (fun y : Y ↦ ((L.payoff (x, y) + c : ℝ) : EReal)) y₀
      have hlt_r : ((L.payoff (x, y₀) + c : ℝ) : EReal) < (r : EReal) := lt_of_le_of_lt hle_sup hr
      have hlt_r' : L.payoff (x, y₀) + c < r := by exact_mod_cast hlt_r
      linarith
    lift (⨆ y : Y, (L.payoff (x, y) : EReal)) to ℝ using ⟨hntop, hnbot⟩ with s hs
    by_contra hlt_not
    push Not at hlt_not
    obtain ⟨r, hr1, hr2⟩ := EReal.lt_iff_exists_real_btwn.mp hlt_not
    have hr2' : r < s + c := by exact_mod_cast hr2
    have hgt : ((r - c : ℝ) : EReal) < ⨆ y : Y, (L.payoff (x, y) : EReal) := by
      rw [← hs]
      exact_mod_cast (by linarith : r - c < s)
    obtain ⟨y₀, hy₀⟩ := lt_iSup_iff.mp hgt
    have hy₀' : r - c < L.payoff (x, y₀) := by exact_mod_cast hy₀
    have hle_sup : ((L.payoff (x, y₀) + c : ℝ) : EReal) ≤
        ⨆ y : Y, ((L.payoff (x, y) + c : ℝ) : EReal) :=
      le_iSup (fun y : Y ↦ ((L.payoff (x, y) + c : ℝ) : EReal)) y₀
    have hlt_r : ((L.payoff (x, y₀) + c : ℝ) : EReal) < (r : EReal) :=
      lt_of_le_of_lt hle_sup hr1
    have hlt_r' : L.payoff (x, y₀) + c < r := by exact_mod_cast hlt_r
    linarith

lemma MinmaxProblem.addConst_dualVal (L : MinmaxProblem X Y) (c : ℝ) (y : Y) :
    (L.addConst c).dualVal y = L.dualVal y + (c : EReal) := by
  have heq : (L.addConst c).flipDual = L.flipDual.addConst (-c) := by
    ext ⟨x, y'⟩
    simp [MinmaxProblem.flipDual_payoff, MinmaxProblem.addConst]
    ring
  rw [(L.addConst c).dualVal_eq_neg_flipDual_primalVal y, heq,
    L.flipDual.addConst_primalVal (-c) y, L.flipDual_primalVal y]
  rcases eq_or_ne (L.dualVal y) ⊥ with hbot | hnbot
  · simp [hbot]
  rcases eq_or_ne (L.dualVal y) ⊤ with htop | hntop
  · simp [htop]
  lift L.dualVal y to ℝ using ⟨hntop, hnbot⟩ with s
  norm_cast
  ring

lemma MinmaxProblem.addConst_primalOptVal (L : MinmaxProblem X Y) (c : ℝ) :
    (L.addConst c).primalOptVal = L.primalOptVal + (c : EReal) := by
  dsimp [MinmaxProblem.primalOptVal]
  refine le_antisymm ?_ ?_
  · rcases eq_or_ne (⨅ x : X, L.primalVal x) ⊥ with hbot | hnbot
    · simp only [hbot, EReal.bot_add]
      by_contra hne
      obtain ⟨r, _, hr2⟩ := EReal.lt_iff_exists_real_btwn.mp (lt_of_not_ge hne)
      have hlt : (⨅ x : X, L.primalVal x) < ((r - c : ℝ) : EReal) := by
        rw [hbot]
        exact EReal.bot_lt_coe _
      obtain ⟨x₀, hx₀⟩ := iInf_lt_iff.mp hlt
      have hle_x₀ : (L.addConst c).primalVal x₀ ≤ ((r - c : ℝ) : EReal) + (c : EReal) := by
        rw [L.addConst_primalVal c x₀]
        exact add_le_add_left hx₀.le (c : EReal)
      have hle_inf : (⨅ x : X, (L.addConst c).primalVal x) ≤ (r : EReal) := by
        refine (iInf_le (fun x : X ↦ (L.addConst c).primalVal x) x₀).trans (hle_x₀.trans ?_)
        norm_cast
        linarith
      exact not_lt_of_ge hle_inf hr2
    rcases eq_or_ne (⨅ x : X, L.primalVal x) ⊤ with htop | hntop
    · rw [htop, EReal.top_add_coe]
      exact le_top
    lift (⨅ x : X, L.primalVal x) to ℝ using ⟨hntop, hnbot⟩ with s hs
    by_contra hlt_not
    push Not at hlt_not
    obtain ⟨r, hr1, hr2⟩ := EReal.lt_iff_exists_real_btwn.mp hlt_not
    have hr1' : s + c < r := by exact_mod_cast hr1
    have hlt : (⨅ x : X, L.primalVal x) < ((r - c : ℝ) : EReal) := by
      rw [← hs]
      exact_mod_cast (by linarith : s < r - c)
    obtain ⟨x₀, hx₀⟩ := iInf_lt_iff.mp hlt
    have hle_x₀ : (L.addConst c).primalVal x₀ ≤ ((r - c : ℝ) : EReal) + (c : EReal) := by
      rw [L.addConst_primalVal c x₀]
      exact add_le_add_left hx₀.le (c : EReal)
    have hle_inf : (⨅ x : X, (L.addConst c).primalVal x) ≤ (r : EReal) := by
      refine (iInf_le (fun x : X ↦ (L.addConst c).primalVal x) x₀).trans (hle_x₀.trans ?_)
      norm_cast
      linarith
    exact not_lt_of_ge hle_inf hr2
  · refine le_iInf fun x ↦ ?_
    rw [L.addConst_primalVal c x]
    exact add_le_add_left (iInf_le (fun x' : X ↦ L.primalVal x') x) (c : EReal)

lemma MinmaxProblem.addConst_dualOptVal (L : MinmaxProblem X Y) (c : ℝ) :
    (L.addConst c).dualOptVal = L.dualOptVal + (c : EReal) := by
  have heq : L.addConst c = (L.flipDual.addConst (-c)).flipDual := by
    ext ⟨x, y⟩
    simp [MinmaxProblem.flipDual_payoff, MinmaxProblem.addConst]
    ring
  rw [heq, (L.flipDual.addConst (-c)).flipDual_dualOptVal,
    L.flipDual.addConst_primalOptVal (-c), L.flipDual_primalOptVal]
  rcases eq_or_ne L.dualOptVal ⊥ with hbot | hnbot
  · simp [hbot]
  rcases eq_or_ne L.dualOptVal ⊤ with htop | hntop
  · simp [htop]
  lift L.dualOptVal to ℝ using ⟨hntop, hnbot⟩ with s
  norm_cast
  ring

theorem MinmaxProblem.hasStrongDuality_addConst_iff (L : MinmaxProblem X Y) (c : ℝ) :
    (L.addConst c).HasStrongDuality ↔ L.HasStrongDuality := by
  unfold MinmaxProblem.HasStrongDuality
  rw [L.addConst_primalOptVal c, L.addConst_dualOptVal c]
  constructor
  · intro h
    rcases eq_or_ne L.primalOptVal ⊥ with hp_bot | hp_nbot
    · rw [hp_bot, EReal.bot_add (c : EReal)] at h
      rcases eq_or_ne L.dualOptVal ⊥ with hd_bot | hd_nbot
      · rw [hp_bot, hd_bot]
      rcases eq_or_ne L.dualOptVal ⊤ with hd_top | hd_ntop
      · rw [hd_top, EReal.top_add_coe] at h
        simp at h
      lift L.dualOptVal to ℝ using ⟨hd_ntop, hd_nbot⟩ with d hd
      norm_cast at h
    rcases eq_or_ne L.primalOptVal ⊤ with hp_top | hp_ntop
    · rw [hp_top, EReal.top_add_coe] at h
      rcases eq_or_ne L.dualOptVal ⊤ with hd_top | hd_ntop
      · rw [hp_top, hd_top]
      rcases eq_or_ne L.dualOptVal ⊥ with hd_bot | hd_nbot
      · rw [hd_bot, EReal.bot_add (c : EReal)] at h
        simp at h
      lift L.dualOptVal to ℝ using ⟨hd_ntop, hd_nbot⟩ with d hd
      exact absurd h (EReal.coe_ne_top _).symm
    rcases eq_or_ne L.dualOptVal ⊥ with hd_bot | hd_nbot
    · rw [hd_bot, EReal.bot_add (c : EReal)] at h
      lift L.primalOptVal to ℝ using ⟨hp_ntop, hp_nbot⟩ with p hp
      norm_cast at h
    rcases eq_or_ne L.dualOptVal ⊤ with hd_top | hd_ntop
    · rw [hd_top, EReal.top_add_coe] at h
      lift L.primalOptVal to ℝ using ⟨hp_ntop, hp_nbot⟩ with p hp
      exact absurd h (EReal.coe_ne_top _)
    lift L.primalOptVal to ℝ using ⟨hp_ntop, hp_nbot⟩ with p hp
    lift L.dualOptVal to ℝ using ⟨hd_ntop, hd_nbot⟩ with d hd
    norm_cast at h ⊢
    linarith
  · intro h
    rw [h]

/-- A *Nash equilibrium* (saddle point) of $(X, Y, L)$ is a pair $(x^*, y^*) \in X \times Y$ such
that $L(x^*, y) \le L(x, y^*)$ for all $x \in X, y \in Y$, equivalently a state
$I \to L \otimes L^*$ (Section 4 & Proposition `efr-001X`). -/
def MinmaxProblem.IsNashEquilibrium (L : MinmaxProblem X Y) (xStar : X) (yStar : Y) : Prop :=
  ∀ (x : X) (y : Y), L.payoff (xStar, y) ≤ L.payoff (x, yStar)

/-- Existence of a Nash equilibrium is equivalent to a state $I \to L \otimes L^*$
(Proposition `efr-001X`). -/
theorem MinmaxProblem.exists_isNashEquilibrium_iff_state (L : MinmaxProblem X Y) :
    (∃ (xStar : X) (yStar : Y), L.IsNashEquilibrium xStar yStar) ↔
      Nonempty (MinmaxHom MinmaxProblem.unitProblem (L.tensorProd L.flipDual)) :=
  (nonempty_hom_unit_tensor_flipDual_iff L).symm

/-- Explicit equivalence between states $I \to L \otimes L^*$ and Nash equilibria of $L$
(Section 4 & Proposition `efr-001X`). -/
noncomputable def MinmaxProblem.stateEquivNashEquilibrium (L : MinmaxProblem X Y) :
    MinmaxHom MinmaxProblem.unitProblem (L.tensorProd L.flipDual) ≃
      {p : X × Y // L.IsNashEquilibrium p.1 p.2} :=
  unitHomTensorFlipDualEquiv L

/-- Existence of a Nash equilibrium (state $I \to L \otimes L^*$) implies strong duality
(Proposition `efr-001X`). -/
theorem MinmaxProblem.IsNashEquilibrium.hasStrongDuality {L : MinmaxProblem X Y}
    {xStar : X} {yStar : Y} (h : L.IsNashEquilibrium xStar yStar) :
    L.HasStrongDuality := by
  refine L.hasStrongDuality_iff_le.mpr ?_
  have h1 : L.primalOptVal ≤ L.primalVal xStar :=
    iInf_le (fun x : X ↦ L.primalVal x) xStar
  have h2 : L.primalVal xStar ≤ (L.payoff (xStar, yStar) : EReal) :=
    iSup_le fun y ↦ EReal.coe_le_coe_iff.mpr (h xStar y)
  have h3 : (L.payoff (xStar, yStar) : EReal) ≤ L.dualVal yStar :=
    le_iInf fun x ↦ EReal.coe_le_coe_iff.mpr (h x yStar)
  have h4 : L.dualVal yStar ≤ L.dualOptVal :=
    le_iSup (fun y : Y ↦ L.dualVal y) yStar
  exact h1.trans (h2.trans (h3.trans h4))

section

universe w₁ w₂

/-- The tensor product $(L^+)^- \otimes ((L^-)^+)^*$ in $\overline{\mathsf{Minmax}}$ over
$(* \times *, * \times *)$, with payoff $(L^+)^- + (-(L^-)^+)$. -/
noncomputable def MinmaxProblem.primalOptTensorDualOpt (L : MinmaxProblem X Y) :
    EMinmaxObj.{w₁, w₂} where
  primal := PUnit.{w₁ + 1} × PUnit.{w₁ + 1}
  dual := PUnit.{w₂ + 1} × PUnit.{w₂ + 1}
  instPrimal := inferInstance
  instDual := inferInstance
  problem :=
    { payoff := fun _ ↦ L.primalOptVal + (-L.dualOptVal)
      convex_left := fun _ ↦ isEConvexFn_const _
      concave_right := fun _ ↦ isEConvexFn_const (-(L.primalOptVal + (-L.dualOptVal))) }

/-- A state $\phi : I \to L \otimes L^*$ induces the morphism
$((\phi)^+)^- : I = (I^+)^- \to ((L \otimes L^*)^+)^- \cong
(L^+)^- \otimes ((L^-)^+)^*$ in $\overline{\mathsf{Minmax}}$ (Proposition `efr-001X`). -/
noncomputable def MinmaxProblem.stateToOptTensorDual {L : MinmaxProblem X Y}
    (φ : MinmaxHom MinmaxProblem.unitProblem (L.tensorProd L.flipDual)) :
    minmaxToEMinmax.obj MinmaxObj.unit.{w₁, w₂} ⟶ L.primalOptTensorDualOpt.{w₁, w₂} where
  fwd := (ConvexSpace.AffineMap.const (R := ℝ) (X := PUnit.{w₁ + 1}) (PUnit.unit, PUnit.unit) :
    ConvexSpace.AffineMap ℝ PUnit.{w₁ + 1} (PUnit.{w₁ + 1} × PUnit.{w₁ + 1}))
  bwd := (ConvexSpace.AffineMap.const (R := ℝ) (X := PUnit.{w₂ + 1} × PUnit.{w₂ + 1}) PUnit.unit :
    ConvexSpace.AffineMap ℝ (PUnit.{w₂ + 1} × PUnit.{w₂ + 1}) PUnit.{w₂ + 1})
  payoff_le _ _ := by
    change L.primalOptVal + (-L.dualOptVal) ≤ (0 : EReal)
    obtain ⟨xStar, yStar, h⟩ := L.exists_isNashEquilibrium_iff_state.mpr ⟨φ⟩
    have h1 : L.primalOptVal ≤ (L.payoff (xStar, yStar) : EReal) :=
      (iInf_le (fun x : X ↦ L.primalVal x) xStar).trans
        (iSup_le fun y ↦ EReal.coe_le_coe_iff.mpr (h xStar y))
    have h2 : (L.payoff (xStar, yStar) : EReal) ≤ L.dualOptVal :=
      (le_iInf fun x ↦ EReal.coe_le_coe_iff.mpr (h x yStar)).trans
        (le_iSup (fun y : Y ↦ L.dualVal y) yStar)
    have hle : L.primalOptVal ≤ L.dualOptVal := h1.trans h2
    have hp_ntop : L.primalOptVal ≠ ⊤ := ne_of_lt (lt_of_le_of_lt h1 (EReal.coe_lt_top _))
    have hd_nbot : L.dualOptVal ≠ ⊥ := ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) h2)
    rcases eq_or_ne L.primalOptVal ⊥ with hp_bot | hp_nbot
    · rw [hp_bot, EReal.bot_add]; exact bot_le
    rcases eq_or_ne L.dualOptVal ⊤ with hd_top | hd_ntop
    · rw [hd_top, EReal.neg_top, EReal.add_bot]; exact bot_le
    lift L.primalOptVal to ℝ using ⟨hp_ntop, hp_nbot⟩ with p hp
    lift L.dualOptVal to ℝ using ⟨hd_ntop, hd_nbot⟩ with d hd
    have hpd : p ≤ d := EReal.coe_le_coe_iff.mp hle
    exact_mod_cast (by linarith : p + -d ≤ 0)

/-- Any morphism $I \to (L^+)^- \otimes ((L^-)^+)^*$ in $\overline{\mathsf{Minmax}}$
implies $(L^+)^- \le (L^-)^+$ (Proposition `efr-001X`). -/
theorem MinmaxProblem.primalOptVal_le_dualOptVal_of_hom_optTensorDual
    (L : MinmaxProblem X Y)
    (ψ : minmaxToEMinmax.obj MinmaxObj.unit.{w₁, w₂} ⟶ L.primalOptTensorDualOpt.{w₁, w₂}) :
    L.primalOptVal ≤ L.dualOptVal := by
  have hle : L.primalOptVal + (-L.dualOptVal) ≤ (0 : EReal) :=
    ψ.payoff_le (PUnit.unit : PUnit.{w₁ + 1})
      ((PUnit.unit, PUnit.unit) : PUnit.{w₂ + 1} × PUnit.{w₂ + 1})
  rcases eq_or_ne L.primalOptVal ⊥ with hp_bot | hp_nbot
  · rw [hp_bot]; exact bot_le
  rcases eq_or_ne L.dualOptVal ⊤ with hd_top | hd_ntop
  · rw [hd_top]; exact le_top
  have hneg_nbot : -L.dualOptVal ≠ ⊥ := fun hbot ↦ hd_ntop (EReal.neg_eq_bot_iff.mp hbot)
  have hp_ntop : L.primalOptVal ≠ ⊤ := by
    intro htop
    rw [htop, EReal.top_add_of_ne_bot hneg_nbot] at hle
    exact absurd hle (not_le_of_gt (EReal.coe_lt_top 0))
  have hd_nbot : L.dualOptVal ≠ ⊥ := by
    intro hbot
    rw [hbot, EReal.neg_bot, EReal.add_top_of_ne_bot hp_nbot] at hle
    exact absurd hle (not_le_of_gt (EReal.coe_lt_top 0))
  lift L.primalOptVal to ℝ using ⟨hp_ntop, hp_nbot⟩ with p hp
  lift L.dualOptVal to ℝ using ⟨hd_ntop, hd_nbot⟩ with d hd
  have hpd : p + -d ≤ 0 := by exact_mod_cast hle
  exact_mod_cast (by linarith : p ≤ d)

/-- Existence of a state $\phi : I \to L \otimes L^*$ implies strong duality
(Proposition `efr-001X`). -/
theorem MinmaxProblem.hasStrongDuality_of_state (L : MinmaxProblem X Y)
    (h : Nonempty (MinmaxHom MinmaxProblem.unitProblem (L.tensorProd L.flipDual))) :
    L.HasStrongDuality := by
  obtain ⟨φ⟩ := h
  exact L.hasStrongDuality_iff_le.mpr
    (L.primalOptVal_le_dualOptVal_of_hom_optTensorDual
      (L.stateToOptTensorDual.{0, 0} φ))

end

end WeakAndStrongDuality

section ProjectionBeckChevalley

open CategoryTheory

universe u v

/-- Embed a real-valued minmax problem $(X, Y, L)$ into an extended-real minmax problem
$(X, Y, L : X \times Y \to \overline{\mathbb{R}})$. -/
@[simps]
def MinmaxProblem.toEMinmax {X : Type u} {Y : Type v} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    (L : MinmaxProblem X Y) : EMinmaxProblem X Y where
  payoff p := (L.payoff p : EReal)
  convex_left y := (L.convex_left y).toEConvexFn
  concave_right x := (L.concave_right x).toEConcaveFn

/-- CoCartesian pushforward of an extended-real minmax problem along $\pi_X : X \to *$,
agreeing definitionally with `EMinmaxProblem.pushForwards` whenever $L$ avoids $\bot$. -/
noncomputable def EMinmaxProblem.pushForwardsPoint {X : Type u} {A : Type v}
    [ConvexSpace ℝ X] [ConvexSpace ℝ A] (L : EMinmaxProblem X A) :
    EMinmaxProblem PUnit.{u + 1} A where
  payoff p := ⨅ x : {x : X //
    ConvexSpace.AffineMap.const (R := ℝ) (X := X) PUnit.unit x = p.1}, L.payoff (x.1, p.2)
  convex_left a :=
    isEConvexFn_const (Z := PUnit.{u + 1}) (⨅ x : {x : X //
      ConvexSpace.AffineMap.const (R := ℝ) (X := X) PUnit.unit x = PUnit.unit},
      L.payoff (x.1, a))
  concave_right w := isEConcaveFn_iInf_uncond fun
    (x : {x : X // ConvexSpace.AffineMap.const (R := ℝ) (X := X) PUnit.unit x = w}) ↦
    L.concave_right x.1

@[simp]
lemma EMinmaxProblem.pushForwardsPoint_payoff {X : Type u} {A : Type v}
    [ConvexSpace ℝ X] [ConvexSpace ℝ A] (L : EMinmaxProblem X A) (p : PUnit.{u + 1} × A) :
    L.pushForwardsPoint.payoff p = ⨅ x : {x : X //
      ConvexSpace.AffineMap.const (R := ℝ) (X := X) PUnit.unit x = p.1},
      L.payoff (x.1, p.2) := rfl

/-- Canonical coCartesian forwards lift morphism $(\pi_X, \mathrm{id}_A) : L \to \pi_{X,!} L$. -/
@[simps]
noncomputable def EMinmaxProblem.pushForwardsPointHom {X : Type u} {A : Type v}
    [ConvexSpace ℝ X] [ConvexSpace ℝ A] (L : EMinmaxProblem X A) :
    EMinmaxHom L L.pushForwardsPoint.{u, v} where
  fwd := ConvexSpace.AffineMap.const (R := ℝ) (X := X) PUnit.unit
  bwd := ConvexSpace.AffineMap.id A
  payoff_le x a :=
    iInf_le (fun x' : {x' : X //
      ConvexSpace.AffineMap.const (R := ℝ) (X := X) PUnit.unit x' =
        ConvexSpace.AffineMap.const (R := ℝ) (X := X) PUnit.unit x} ↦
      L.payoff (x'.1, a)) ⟨x, rfl⟩

/-- Unconditional coCartesian universal property of `EMinmaxProblem.pushForwardsPointHom`. -/
theorem EMinmaxProblem.isCoCartesian_pushForwardsPoint {X : Type u} {A : Type v}
    [ConvexSpace ℝ X] [ConvexSpace ℝ A] (L : EMinmaxProblem X A) :
    ∀ {Z B : Type*} [ConvexSpace ℝ Z] [ConvexSpace ℝ B]
      {K : EMinmaxProblem Z B} (ψ : EMinmaxHom L K)
      (h : ConvexSpace.AffineMap ℝ PUnit.{u + 1} Z) (g : ConvexSpace.AffineMap ℝ B A),
      h.comp (ConvexSpace.AffineMap.const (R := ℝ) (X := X) PUnit.unit) = ψ.fwd →
      g = ψ.bwd → ∃! ψ' : EMinmaxHom L.pushForwardsPoint.{u, v} K, ψ'.fwd = h ∧ ψ'.bwd = g := by
  intro Z B _ _ K ψ h g hfwd hbwd
  refine ⟨⟨h, g, fun w b ↦ le_iInf fun ⟨x, hx⟩ ↦ ?_⟩, ⟨rfl, rfl⟩,
    fun ψ'' ⟨hf'', hb''⟩ ↦ EMinmaxHom.ext hf'' hb''⟩
  have h1 := DFunLike.congr_fun hfwd x
  simp only [ConvexSpace.AffineMap.comp_apply, Function.comp_apply] at h1
  have hx' : ConvexSpace.AffineMap.const (R := ℝ) (X := X) PUnit.unit x = w := hx
  change K.payoff (h w, b) ≤ L.payoff (x, g b)
  rw [← hx', h1, hbwd]
  exact ψ.payoff_le x b

/-- Cartesian pullback of an extended-real minmax problem along $\pi_A : A \to *$,
agreeing definitionally with `EMinmaxProblem.pullBackwards` whenever $L$ avoids $\top$. -/
noncomputable def EMinmaxProblem.pullBackwardsPoint {X : Type u} {A : Type v}
    [ConvexSpace ℝ X] [ConvexSpace ℝ A] (L : EMinmaxProblem X A) :
    EMinmaxProblem X PUnit.{v + 1} where
  payoff p := ⨆ a : {a : A //
    ConvexSpace.AffineMap.const (R := ℝ) (X := A) PUnit.unit a = p.2}, L.payoff (p.1, a.1)
  convex_left w := isEConvexFn_iSup_uncond fun
    (a : {a : A // ConvexSpace.AffineMap.const (R := ℝ) (X := A) PUnit.unit a = w}) ↦
    L.convex_left a.1
  concave_right x := by
    change IsEConvexFn _
    exact isEConvexFn_const (Z := PUnit.{v + 1}) (-⨆ a : {a : A //
      ConvexSpace.AffineMap.const (R := ℝ) (X := A) PUnit.unit a = PUnit.unit},
      L.payoff (x, a.1))

@[simp]
lemma EMinmaxProblem.pullBackwardsPoint_payoff {X : Type u} {A : Type v}
    [ConvexSpace ℝ X] [ConvexSpace ℝ A] (L : EMinmaxProblem X A) (p : X × PUnit.{v + 1}) :
    L.pullBackwardsPoint.payoff p = ⨆ a : {a : A //
      ConvexSpace.AffineMap.const (R := ℝ) (X := A) PUnit.unit a = p.2},
      L.payoff (p.1, a.1) := rfl

/-- Canonical Cartesian backwards lift morphism $(\mathrm{id}_X, \pi_A) : \pi_A^* L \to L$. -/
@[simps]
noncomputable def EMinmaxProblem.pullBackwardsPointHom {X : Type u} {A : Type v}
    [ConvexSpace ℝ X] [ConvexSpace ℝ A] (L : EMinmaxProblem X A) :
    EMinmaxHom L.pullBackwardsPoint.{u, v} L where
  fwd := ConvexSpace.AffineMap.id X
  bwd := ConvexSpace.AffineMap.const (R := ℝ) (X := A) PUnit.unit
  payoff_le x a :=
    le_iSup (fun a' : {a' : A //
      ConvexSpace.AffineMap.const (R := ℝ) (X := A) PUnit.unit a' =
        ConvexSpace.AffineMap.const (R := ℝ) (X := A) PUnit.unit a} ↦
      L.payoff (x, a'.1)) ⟨a, rfl⟩

/-- Unconditional Cartesian universal property of `EMinmaxProblem.pullBackwardsPointHom`. -/
theorem EMinmaxProblem.isCartesian_pullBackwardsPoint {X : Type u} {A : Type v}
    [ConvexSpace ℝ X] [ConvexSpace ℝ A] (L : EMinmaxProblem X A) :
    ∀ {Z C : Type*} [ConvexSpace ℝ Z] [ConvexSpace ℝ C]
      {K : EMinmaxProblem Z C} (ψ : EMinmaxHom K L)
      (h : ConvexSpace.AffineMap ℝ Z X) (g : ConvexSpace.AffineMap ℝ PUnit.{v + 1} C),
      h = ψ.fwd →
      g.comp (ConvexSpace.AffineMap.const (R := ℝ) (X := A) PUnit.unit) = ψ.bwd →
      ∃! ψ' : EMinmaxHom K L.pullBackwardsPoint.{u, v}, ψ'.fwd = h ∧ ψ'.bwd = g := by
  intro Z C _ _ K ψ h g hfwd hbwd
  refine ⟨⟨h, g, fun z w ↦ iSup_le fun ⟨a, ha⟩ ↦ ?_⟩, ⟨rfl, rfl⟩,
    fun ψ'' ⟨hf'', hb''⟩ ↦ EMinmaxHom.ext hf'' hb''⟩
  have h1 := DFunLike.congr_fun hbwd a
  simp only [ConvexSpace.AffineMap.comp_apply, Function.comp_apply] at h1
  have ha' : ConvexSpace.AffineMap.const (R := ℝ) (X := A) PUnit.unit a = w := ha
  change L.payoff (h z, a) ≤ K.payoff (z, g w)
  rw [hfwd, ← ha', h1]
  exact ψ.payoff_le z a

/-- The terminal convex space object $*$ in `ConvexSpaceObj.{u}`. -/
def pointConvexSpaceObj : ConvexSpaceObj.{u} := ⟨PUnit.{u + 1}, instConvexSpacePUnit⟩

/-- Top horizontal morphism $(X, *) \xrightarrow{(\pi_X, \mathrm{id}_*)} (*, *)$ of the
projection square. -/
def projSquareTop (X : Type u) [ConvexSpace ℝ X] :
    ((⟨X, ‹ConvexSpace ℝ X›⟩ : ConvexSpaceObj.{u}), Opposite.op pointConvexSpaceObj.{v}) ⟶
      (pointConvexSpaceObj.{u}, Opposite.op pointConvexSpaceObj.{v}) :=
  (ConvexSpace.AffineMap.const (R := ℝ) (X := X) PUnit.unit, 𝟙 _)

/-- Left vertical morphism $(X, *) \xrightarrow{(\mathrm{id}_X, \pi_Y)} (X, Y)$ of the
projection square. -/
def projSquareLeft (X : Type u) (Y : Type v) [ConvexSpace ℝ X] [ConvexSpace ℝ Y] :
    ((⟨X, ‹ConvexSpace ℝ X›⟩ : ConvexSpaceObj.{u}), Opposite.op pointConvexSpaceObj.{v}) ⟶
      ((⟨X, ‹ConvexSpace ℝ X›⟩ : ConvexSpaceObj.{u}),
        Opposite.op (⟨Y, ‹ConvexSpace ℝ Y›⟩ : ConvexSpaceObj.{v})) :=
  (𝟙 _, Opposite.op (ConvexSpace.AffineMap.const (R := ℝ) (X := Y) PUnit.unit))

/-- Right vertical morphism $(*, *) \xrightarrow{(\mathrm{id}_*, \pi_Y)} (*, Y)$ of the
projection square. -/
def projSquareRight (Y : Type v) [ConvexSpace ℝ Y] :
    (pointConvexSpaceObj.{u}, Opposite.op pointConvexSpaceObj.{v}) ⟶
      (pointConvexSpaceObj.{u}, Opposite.op (⟨Y, ‹ConvexSpace ℝ Y›⟩ : ConvexSpaceObj.{v})) :=
  (𝟙 _, Opposite.op (ConvexSpace.AffineMap.const (R := ℝ) (X := Y) PUnit.unit))

/-- Bottom horizontal morphism $(X, Y) \xrightarrow{(\pi_X, \mathrm{id}_Y)} (*, Y)$ of the
projection square. -/
def projSquareBot (X : Type u) (Y : Type v) [ConvexSpace ℝ X] [ConvexSpace ℝ Y] :
    ((⟨X, ‹ConvexSpace ℝ X›⟩ : ConvexSpaceObj.{u}),
      Opposite.op (⟨Y, ‹ConvexSpace ℝ Y›⟩ : ConvexSpaceObj.{v})) ⟶
      (pointConvexSpaceObj.{u}, Opposite.op (⟨Y, ‹ConvexSpace ℝ Y›⟩ : ConvexSpaceObj.{v})) :=
  (ConvexSpace.AffineMap.const (R := ℝ) (X := X) PUnit.unit, 𝟙 _)

/-- The canonical projection square $(X, *) \leftarrow (X, Y) \to (*, Y)$ over $(*, *)$ in
$\mathsf{Set}^\Delta \times \mathsf{Set}^{\Delta, \mathrm{op}}$ is a pullback
(Proposition `efr-0029`). -/
theorem projectionSquare_isPullback (X : Type u) (Y : Type v) [ConvexSpace ℝ X] [ConvexSpace ℝ Y] :
    IsPullback (projSquareTop.{u, v} X) (projSquareLeft X Y) (projSquareRight.{u, v} Y)
      (projSquareBot X Y) where
  w := Prod.ext (ConvexSpaceObj.hom_ext fun _ ↦ rfl)
    (Quiver.Hom.unop_inj (ConvexSpaceObj.hom_ext fun _ ↦ rfl))
  isLimit' := ⟨Limits.PullbackCone.IsLimit.mk
    (f := projSquareRight.{u, v} Y) (g := projSquareBot X Y)
    (fst := projSquareTop.{u, v} X) (snd := projSquareLeft X Y)
    (Prod.ext (ConvexSpaceObj.hom_ext fun _ ↦ rfl)
      (Quiver.Hom.unop_inj (ConvexSpaceObj.hom_ext fun _ ↦ rfl)))
    (fun s ↦ (s.snd.1, s.fst.2))
    (fun _ ↦ Prod.ext (ConvexSpaceObj.hom_ext fun _ ↦ rfl) (Category.comp_id _))
    (fun s ↦ Prod.ext (Category.comp_id _)
      ((congr_arg Prod.snd s.condition).trans (Category.comp_id _)))
    (fun _ m hm1 hm2 ↦ by
      have h1 := congr_arg Prod.fst hm2
      have h2 := congr_arg Prod.snd hm1
      exact Prod.ext ((Category.comp_id m.1).symm.trans h1)
        ((Category.comp_id m.2).symm.trans h2))⟩

/-- The object $\pi_{X,!} \pi_Y^* L$ over $(*, *)$ in $\overline{\mathsf{Minmax}}$. -/
noncomputable def MinmaxProblem.projPushPullObj {X : Type u} {Y : Type v}
    [ConvexSpace ℝ X] [ConvexSpace ℝ Y] (L : MinmaxProblem X Y) : EMinmaxObj.{u, v} :=
  ⟨PUnit.{u + 1}, PUnit.{v + 1}, instConvexSpacePUnit, instConvexSpacePUnit,
    L.toEMinmax.pullBackwardsPoint.{u, v}.pushForwardsPoint.{u, v}⟩

/-- The object $\pi_Y^* \pi_{X,!} L$ over $(*, *)$ in $\overline{\mathsf{Minmax}}$. -/
noncomputable def MinmaxProblem.projPullPushObj {X : Type u} {Y : Type v}
    [ConvexSpace ℝ X] [ConvexSpace ℝ Y] (L : MinmaxProblem X Y) : EMinmaxObj.{u, v} :=
  ⟨PUnit.{u + 1}, PUnit.{v + 1}, instConvexSpacePUnit, instConvexSpacePUnit,
    L.toEMinmax.pushForwardsPoint.{u, v}.pullBackwardsPoint.{u, v}⟩

/-- When $Y$ is nonempty, `L.projPushPullObj.problem` agrees definitionally with
`EMinmaxProblem.pushForwards` of `EMinmaxProblem.pullBackwards` along the projections. -/
lemma MinmaxProblem.projPushPullObj_problem_eq {X : Type u} {Y : Type v}
    [ConvexSpace ℝ X] [ConvexSpace ℝ Y] [Nonempty Y] (L : MinmaxProblem X Y) :
    L.projPushPullObj.problem =
      (L.toEMinmax.pullBackwards (ConvexSpace.AffineMap.const (R := ℝ) (X := Y) PUnit.unit)
        fun x a ↦ EReal.coe_ne_top (L.payoff (x, a))).pushForwards
        (ConvexSpace.AffineMap.const (R := ℝ) (X := X) PUnit.unit) fun x ⟨⟩ ↦
          ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) (le_iSup
            (fun a : {a : Y // ConvexSpace.AffineMap.const (R := ℝ) (X := Y)
              (PUnit.unit : PUnit.{v + 1}) a = PUnit.unit} ↦
              (L.payoff (x, a.1) : EReal)) ⟨Classical.arbitrary Y, rfl⟩)) := rfl

/-- When $X$ is nonempty, `L.projPullPushObj.problem` agrees definitionally with
`EMinmaxProblem.pullBackwards` of `EMinmaxProblem.pushForwards` along the projections. -/
lemma MinmaxProblem.projPullPushObj_problem_eq {X : Type u} {Y : Type v}
    [ConvexSpace ℝ X] [ConvexSpace ℝ Y] [Nonempty X] (L : MinmaxProblem X Y) :
    L.projPullPushObj.problem =
      (L.toEMinmax.pushForwards (ConvexSpace.AffineMap.const (R := ℝ) (X := X) PUnit.unit)
        fun x a ↦ EReal.coe_ne_bot (L.payoff (x, a))).pullBackwards
        (ConvexSpace.AffineMap.const (R := ℝ) (X := Y) PUnit.unit) fun ⟨⟩ y ↦
          ne_of_lt (lt_of_le_of_lt (iInf_le
            (fun a : {a : X // ConvexSpace.AffineMap.const (R := ℝ) (X := X)
              (PUnit.unit : PUnit.{u + 1}) a = PUnit.unit} ↦
              (L.payoff (a.1, y) : EReal)) ⟨Classical.arbitrary X, rfl⟩)
            (EReal.coe_lt_top _)) := rfl

/-- Canonical Beck–Chevalley comparison morphism
$\pi_{X,!} \pi_Y^* L \longrightarrow \pi_Y^* \pi_{X,!} L$ over $(*, *)$ in
$\overline{\mathsf{Minmax}}$, induced by the Cartesian and coCartesian universal properties of
the lifts around the projection pullback square (Proposition `efr-0029`). -/
noncomputable def MinmaxProblem.projBeckChevalleyComparison {X : Type u} {Y : Type v}
    [ConvexSpace ℝ X] [ConvexSpace ℝ Y] (L : MinmaxProblem X Y) :
    L.projPushPullObj ⟶ L.projPullPushObj :=
  let πX : ConvexSpace.AffineMap ℝ X PUnit.{u + 1} :=
    ConvexSpace.AffineMap.const (R := ℝ) (X := X) PUnit.unit
  let πY : ConvexSpace.AffineMap ℝ Y PUnit.{v + 1} :=
    ConvexSpace.AffineMap.const (R := ℝ) (X := Y) PUnit.unit
  let diag : EMinmaxHom L.toEMinmax.pullBackwardsPoint.{u, v}
      L.toEMinmax.pushForwardsPoint.{u, v} :=
    ⟨πX, πY, fun x y ↦ (L.toEMinmax.pushForwardsPointHom.{u, v}.payoff_le x y).trans
      (L.toEMinmax.pullBackwardsPointHom.{u, v}.payoff_le x y)⟩
  let hα := (L.toEMinmax.pushForwardsPoint.{u, v}).isCartesian_pullBackwardsPoint.{u, v} diag
    πX (ConvexSpace.AffineMap.id PUnit.{v + 1}) rfl (ConvexSpace.AffineMap.ext (funext fun _ ↦ rfl))
  let hβ := (L.toEMinmax.pullBackwardsPoint.{u, v}).isCoCartesian_pushForwardsPoint.{u, v}
    (Classical.choose hα.exists) (ConvexSpace.AffineMap.id PUnit.{u + 1})
    (ConvexSpace.AffineMap.id PUnit.{v + 1})
    ((ConvexSpace.AffineMap.ext (funext fun _ ↦ rfl)).trans
      (Classical.choose_spec hα.exists).1.symm)
    (Classical.choose_spec hα.exists).2.symm
  Classical.choose hβ.exists

private def subtypePUnitEquiv (X : Type u) [ConvexSpace ℝ X] :
    {x : X // ConvexSpace.AffineMap.const (R := ℝ) (X := X)
      (PUnit.unit : PUnit.{u + 1}) x = PUnit.unit} ≃ X :=
  ⟨Subtype.val, fun x ↦ ⟨x, rfl⟩, fun _ ↦ Subtype.ext rfl, fun _ ↦ rfl⟩

private lemma MinmaxProblem.projPushPullObj_payoff {X : Type u} {Y : Type v}
    [ConvexSpace ℝ X] [ConvexSpace ℝ Y] (L : MinmaxProblem X Y) :
    L.projPushPullObj.problem.payoff (PUnit.unit, PUnit.unit) = L.primalOptVal :=
  Equiv.iInf_congr (subtypePUnitEquiv.{u} X) fun _ ↦
    Equiv.iSup_congr (subtypePUnitEquiv.{v} Y).symm fun _ ↦ rfl

private lemma MinmaxProblem.projPullPushObj_payoff {X : Type u} {Y : Type v}
    [ConvexSpace ℝ X] [ConvexSpace ℝ Y] (L : MinmaxProblem X Y) :
    L.projPullPushObj.problem.payoff (PUnit.unit, PUnit.unit) = L.dualOptVal :=
  Equiv.iSup_congr (subtypePUnitEquiv.{v} Y) fun _ ↦
    Equiv.iInf_congr (subtypePUnitEquiv.{u} X).symm fun _ ↦ rfl

/-- Local Beck–Chevalley condition for the projection pullback square
$(X, *) \leftarrow (X, Y) \to (*, Y)$ over $(*, *)$ (Proposition `efr-0029`):
the canonical Beck–Chevalley comparison morphism
$\pi_{X,!} \pi_Y^* L \longrightarrow \pi_Y^* \pi_{X,!} L$ over $(*, *)$ is an isomorphism. -/
def MinmaxProblem.HasProjectionBeckChevalley {X : Type u} {Y : Type v}
    [ConvexSpace ℝ X] [ConvexSpace ℝ Y] (L : MinmaxProblem X Y) : Prop :=
  IsIso L.projBeckChevalleyComparison

/-- Strong duality is equivalent to the local Beck–Chevalley condition on the projection square
(Proposition `efr-0029`). -/
theorem MinmaxProblem.hasStrongDuality_iff_hasProjectionBeckChevalley {X : Type u} {Y : Type v}
    [ConvexSpace ℝ X] [ConvexSpace ℝ Y] (L : MinmaxProblem X Y) :
    L.HasStrongDuality ↔ L.HasProjectionBeckChevalley := by
  rw [MinmaxProblem.hasStrongDuality_iff_le]
  refine ⟨fun hle ↦ ⟨⟨⟨ConvexSpace.AffineMap.id _, ConvexSpace.AffineMap.id _,
      fun _ _ ↦ by
        have h : L.projPushPullObj.problem.payoff (PUnit.unit, PUnit.unit) ≤
            L.projPullPushObj.problem.payoff (PUnit.unit, PUnit.unit) := by
          rwa [L.projPushPullObj_payoff, L.projPullPushObj_payoff]
        exact h⟩,
      EMinmaxHom.ext (ConvexSpace.AffineMap.ext (funext fun ⟨⟩ ↦ rfl))
        (ConvexSpace.AffineMap.ext (funext fun ⟨⟩ ↦ rfl)),
      EMinmaxHom.ext (ConvexSpace.AffineMap.ext (funext fun ⟨⟩ ↦ rfl))
        (ConvexSpace.AffineMap.ext (funext fun ⟨⟩ ↦ rfl))⟩⟩,
    fun hiso ↦ ?_⟩
  let _ : IsIso L.projBeckChevalleyComparison := hiso
  have hpay : L.projPushPullObj.problem.payoff (PUnit.unit, PUnit.unit) ≤
      L.projPullPushObj.problem.payoff (PUnit.unit, PUnit.unit) :=
    (inv L.projBeckChevalleyComparison).payoff_le PUnit.unit PUnit.unit
  rwa [L.projPushPullObj_payoff, L.projPullPushObj_payoff] at hpay

end ProjectionBeckChevalley

end Papers.arxiv_2603_09429
