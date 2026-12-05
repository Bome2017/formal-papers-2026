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

public import «Papers».arxiv_2603_09429.StrongDuality
public import TauCeti.Analysis.Convex.Conjugate
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Dual.Lemmas

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convex Conjugate, Zero Constraints, and Strong Duality for $f|_0$

This module formalizes the first part of Section 6 (`\section{The Legendre Transform}`) of
Eigil Fjeldgren Rischel, *Convex Duality Made Difficult* (`arXiv:2603.09429v1`, EPTCS 442, 2026),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Convex conjugate (`Definition efr-001P`)**:
  `Papers.«arxiv-2603.09429».convexConjugate` defined via `TauCeti.fenchelConjugate` with the
  canonical dual pairing `Module.Dual.eval ℝ V`, and its biconjugate
  `Papers.«arxiv-2603.09429».convexBiconjugate`.
* **Conjugate via minmax duality (`Proposition efr-001Q`)**:
  `Papers.«arxiv-2603.09429».convexConjugateProblem` $L(x, \alpha) = f(x) - \alpha(x)$ satisfies
  $(L^*)^+ = -L^- = f^*$.
* **Zero constraints (`Proposition efr-001T`)**:
  `Papers.«arxiv-2603.09429».zeroConstrainedLeft` ($L|_0$) and
  `Papers.«arxiv-2603.09429».zeroConstrainedRight` ($L|^0$), enforcing $x = 0$ and $y = 0$,
  together with $f^* = ((f|_0)^*)^+$.
* **Strong duality for $f|_0$ (`Proposition efr-001U`)**:
  `Papers.«arxiv-2603.09429».exists_dualOpt_zeroConstrainedLeft_of_convex`,
  `Papers.«arxiv-2603.09429».strong_duality_zeroConstrainedLeft_of_convex`, and their
  finite-dimensional counterparts without continuity hypotheses.
-/

@[expose] public section

namespace Papers.arxiv_2603_09429

open scoped Papers.arxiv_2603_09429

open CategoryTheory Convexity

section ConvexConjugate

/-- The **convex conjugate** (Fenchel–Legendre transform) $f^* : V^* \to \overline{\mathbb{R}}$
of a function $f : V \to \mathbb{R}$, instantiated directly via `TauCeti.fenchelConjugate` with
the canonical evaluation pairing `Module.Dual.eval ℝ V` (Definition `efr-001P`). -/
noncomputable abbrev convexConjugate {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : V → ℝ) : Module.Dual ℝ V → EReal :=
  TauCeti.fenchelConjugate (Module.Dual.eval ℝ V) (fun x ↦ (f x : EReal))

lemma convexConjugate_def {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : V → ℝ) (α : Module.Dual ℝ V) :
    convexConjugate f α = ⨆ x : V, ((α x - f x : ℝ) : EReal) := by
  rw [convexConjugate, TauCeti.fenchelConjugate_apply]
  refine iSup_congr fun x ↦ ?_
  rw [Module.Dual.eval_apply, EReal.coe_sub]

/-- The **biconjugate** $(f^*)^* : V \to \overline{\mathbb{R}}$ of $f : V \to \mathbb{R}$,
instantiated via `TauCeti.fenchelConjugate` with the flipped evaluation pairing
`(Module.Dual.eval ℝ V).flip` (Section 6, `convex.tex` line 327). -/
noncomputable abbrev convexBiconjugate {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : V → ℝ) : V → EReal :=
  TauCeti.fenchelConjugate (Module.Dual.eval ℝ V).flip (convexConjugate f)

lemma convexBiconjugate_def {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : V → ℝ) (x : V) :
    convexBiconjugate f x =
      ⨆ α : Module.Dual ℝ V, ⨅ x' : V, ((f x' - α x' + α x : ℝ) : EReal) := by
  rw [convexBiconjugate, TauCeti.fenchelConjugate_apply]
  refine iSup_congr fun α ↦ ?_
  change (α x : EReal) - convexConjugate f α =
    ⨅ x' : V, ((f x' - α x' + α x : ℝ) : EReal)
  rw [convexConjugate_def]
  have hinf_ntop : (⨅ x' : V, ((f x' - α x' + α x : ℝ) : EReal)) ≠ ⊤ := fun htop ↦
    not_lt_of_ge (htop ▸ iInf_le (fun x' : V ↦ ((f x' - α x' + α x : ℝ) : EReal)) (0 : V))
      (EReal.coe_lt_top _)
  rcases eq_or_ne (⨆ x' : V, ((α x' - f x' : ℝ) : EReal)) ⊤ with htop | hntop
  · rw [htop, EReal.sub_top]
    refine (eq_bot_iff.mpr (le_of_not_gt fun hnbot ↦ ?_)).symm
    lift (⨅ x' : V, ((f x' - α x' + α x : ℝ) : EReal)) to ℝ using ⟨hinf_ntop, hnbot.ne'⟩
      with m hm
    obtain ⟨x', hx'⟩ := lt_iSup_iff.mp (htop ▸ EReal.coe_lt_top (α x - (m - 1)))
    have hle : (m : EReal) ≤ ((f x' - α x' + α x : ℝ) : EReal) :=
      hm ▸ iInf_le (fun y : V ↦ ((f y - α y + α x : ℝ) : EReal)) x'
    rw [EReal.coe_lt_coe_iff] at hx'; rw [EReal.coe_le_coe_iff] at hle; linarith
  · have hnbot : (⨆ x' : V, ((α x' - f x' : ℝ) : EReal)) ≠ ⊥ := fun hbot ↦
      not_lt_of_ge (hbot ▸ le_iSup (fun x' : V ↦ ((α x' - f x' : ℝ) : EReal)) (0 : V))
        (EReal.bot_lt_coe _)
    lift (⨆ x' : V, ((α x' - f x' : ℝ) : EReal)) to ℝ using ⟨hntop, hnbot⟩ with s hs
    rw [← EReal.coe_sub]
    refine (le_antisymm (le_of_not_gt fun hgt ↦ ?_) (le_iInf fun x' ↦ by
      have hle : ((α x' - f x' : ℝ) : EReal) ≤ (s : EReal) :=
        hs ▸ le_iSup (fun y : V ↦ ((α y - f y : ℝ) : EReal)) x'
      rw [EReal.coe_le_coe_iff] at hle ⊢; linarith)).symm
    lift (⨅ x' : V, ((f x' - α x' + α x : ℝ) : EReal)) to ℝ
      using ⟨hinf_ntop, (lt_of_le_of_lt bot_le hgt).ne'⟩ with m hm
    rw [EReal.coe_lt_coe_iff] at hgt
    obtain ⟨x', hx'⟩ := lt_iSup_iff.mp
      (hs ▸ EReal.coe_lt_coe_iff.mpr (by linarith : α x - m < s))
    have hle : (m : EReal) ≤ ((f x' - α x' + α x : ℝ) : EReal) :=
      hm ▸ iInf_le (fun y : V ↦ ((f y - α y + α x : ℝ) : EReal)) x'
    rw [EReal.coe_lt_coe_iff] at hx'; rw [EReal.coe_le_coe_iff] at hle; linarith

/-- The biconjugate satisfies $(f^*)^*(x) = \sup_{\alpha \in V^*} (\alpha(x) - f^*(\alpha))$
in $\overline{\mathbb{R}}$. -/
theorem convexBiconjugate_eq_iSup_sub {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : V → ℝ) (x : V) :
    convexBiconjugate f x =
      ⨆ α : Module.Dual ℝ V, ((α x : EReal) - convexConjugate f α) :=
  TauCeti.fenchelConjugate_apply (Module.Dual.eval ℝ V).flip (convexConjugate f) x

/-- **Fenchel–Young biconjugate inequality** (`convex.tex`, line 328):
$(f^*)^*(x) \le f(x)$ holds for *every* function $f : V \to \mathbb{R}$, without convexity. -/
theorem convexBiconjugate_le_self {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : V → ℝ) (x : V) :
    convexBiconjugate f x ≤ (f x : EReal) :=
  TauCeti.fenchelConjugate_flip_fenchelConjugate_le
    (Module.Dual.eval ℝ V) (fun y ↦ (f y : EReal)) x

/-- The minmax problem $(V, V^*, (x, \alpha) \mapsto f(x) - \alpha(x))$ associated to a convex
function $f : V \to \mathbb{R}$ (Proposition `efr-001Q`). -/
noncomputable def convexConjugateProblem {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : V → ℝ) (hf : @IsConvexFn V ConvexSpace.ofModule f) :
    @MinmaxProblem V (Module.Dual ℝ V) ConvexSpace.ofModule ConvexSpace.ofModule :=
  let _ : ConvexSpace ℝ V := ConvexSpace.ofModule
  let _ : ConvexSpace ℝ (Module.Dual ℝ V) := ConvexSpace.ofModule
  { payoff := fun p ↦ f p.1 - p.2 p.1
    convex_left := fun α x₁ x₂ θ h0 h1 ↦ by
      have hconv := hf x₁ x₂ θ h0 h1
      rw [convexCombPair_eq_sum] at hconv ⊢
      simp only [map_add, map_smul, smul_eq_mul]; linarith
    concave_right := fun x ↦ (isConcaveFn_iff _).mpr fun α₁ α₂ θ h0 h1 ↦ by
      rw [convexCombPair_eq_sum]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      linarith }

/-- **Proposition `efr-001Q`**: For $L = (V, V^*, (x, \alpha) \mapsto f(x) - \alpha(x))$,
$(L^*)^+(\alpha) = -L^-(\alpha) = f^*(\alpha)$ for every $\alpha \in V^*$. -/
theorem convexConjugateProblem_flipDual_primalVal {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : V → ℝ) (hf : @IsConvexFn V ConvexSpace.ofModule f) (α : Module.Dual ℝ V) :
    let _ : ConvexSpace ℝ V := ConvexSpace.ofModule
    let _ : ConvexSpace ℝ (Module.Dual ℝ V) := ConvexSpace.ofModule
    (convexConjugateProblem f hf).flipDual.primalVal α =
      -(convexConjugateProblem f hf).dualVal α ∧
    -(convexConjugateProblem f hf).dualVal α = convexConjugate f α := by
  let _ : ConvexSpace ℝ V := ConvexSpace.ofModule
  let _ : ConvexSpace ℝ (Module.Dual ℝ V) := ConvexSpace.ofModule
  set L := convexConjugateProblem f hf
  refine ⟨L.flipDual_primalVal α, ?_⟩
  rw [← L.flipDual_primalVal α, MinmaxProblem.primalVal_def, convexConjugate_def]
  refine iSup_congr fun x ↦ ?_
  rw [MinmaxProblem.flipDual_payoff]
  change ((-(f x - α x) : ℝ) : EReal) = ((α x - f x : ℝ) : EReal)
  congr 1; ring

/-- The convex conjugate $f^* : V^* \to \overline{\mathbb{R}}$ is extended-real convex for any
function $f : V \to \mathbb{R}$. -/
theorem isEConvexFn_convexConjugate {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : V → ℝ) :
    @IsEConvexFn (Module.Dual ℝ V) ConvexSpace.ofModule (convexConjugate f) := by
  let _ : ConvexSpace ℝ (Module.Dual ℝ V) := ConvexSpace.ofModule
  rw [show convexConjugate f = fun α ↦ ⨆ x : V, ((α x - f x : ℝ) : EReal) from
    funext (convexConjugate_def f)]
  refine isEConvexFn_iSup (fun x ↦ IsConvexFn.toEConvexFn fun α₁ α₂ θ h0 h1 ↦ by
    rw [convexCombPair_eq_sum]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    linarith) (fun _ _ ↦ EReal.coe_ne_bot _)

/-- Expressing the biconjugate $(f^*)^*(x)$ via the canonical evaluation map
`Module.Dual.eval ℝ V x : (V^*)^*`. -/
theorem convexBiconjugate_eq_iSup_eval {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : V → ℝ) (x : V) :
    convexBiconjugate f x =
      ⨆ α : Module.Dual ℝ V, ((Module.Dual.eval ℝ V x α : EReal) - convexConjugate f α) :=
  convexBiconjugate_eq_iSup_sub f x

/-- Under the finite-dimensional double-dual identification
`Module.evalEquiv ℝ V : V ≃ₗ[ℝ] (V^*)^*`, the biconjugate $(f^*)^*(x)$ is the conjugate of $f^*$
evaluated at `Module.evalEquiv ℝ V x` (`convex.tex`, line 320). -/
theorem convexBiconjugate_eq_iSup_evalEquiv {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (f : V → ℝ) (x : V) :
    convexBiconjugate f x =
      ⨆ α : Module.Dual ℝ V, ((Module.evalEquiv ℝ V x α : EReal) - convexConjugate f α) :=
  convexBiconjugate_eq_iSup_sub f x

end ConvexConjugate

section ZeroConstraints

/-- Minmax problem $(X, *, f)$ associated to a convex function $f : X \to \mathbb{R}$ via the
inclusion $\mathsf{Conv} \to \mathsf{Minmax}$. -/
def convProblem {X : Type*} [ConvexSpace ℝ X]
    (f : X → ℝ) (hf : IsConvexFn f) : MinmaxProblem X Unit where
  payoff p := f p.1
  convex_left _ := hf
  concave_right _ := (isConcaveFn_iff _).mpr fun _ _ _ _ _ ↦ by dsimp only; linarith

/-- Enforcing the zero constraint $x = 0$ on the left variable of $L = (X, Y, L)$:
$L|_0 = (X, Y \times X^*, (x, (y, \alpha)) \mapsto L(x, y) - \alpha(x))$
(Proposition `efr-001T`). -/
noncomputable def zeroConstrainedLeft {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [ConvexSpace ℝ Y]
    (L : @MinmaxProblem X Y ConvexSpace.ofModule _) :
    @MinmaxProblem X (Y × Module.Dual ℝ X) ConvexSpace.ofModule
      (@Prod.instConvexSpace ℝ _ _ _ Y (Module.Dual ℝ X)
        _ ConvexSpace.ofModule) :=
  let _ : ConvexSpace ℝ X := ConvexSpace.ofModule
  let _ : ConvexSpace ℝ (Module.Dual ℝ X) := ConvexSpace.ofModule
  { payoff := fun p ↦ L.payoff (p.1, p.2.1) - p.2.2 p.1
    convex_left := fun p x₁ x₂ θ h0 h1 ↦ by
      have hconv := L.convex_left p.1 x₁ x₂ θ h0 h1
      rw [convexCombPair_eq_sum] at hconv ⊢
      simp only [map_add, map_smul, smul_eq_mul]; linarith
    concave_right := fun x ↦ (isConcaveFn_iff _).mpr fun q₁ q₂ θ h0 h1 ↦ by
      have hconc := (isConcaveFn_iff _).mp (L.concave_right x) q₁.1 q₂.1 θ h0 h1
      have hfst : (convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1)
          (add_sub_cancel θ 1) q₁ q₂).1 =
          convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1) q₁.1 q₂.1 :=
        (Prod.isAffineMap_fst (X := Y) (Y := Module.Dual ℝ X)).map_convexCombPair
          h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1) q₁ q₂
      have hsnd : (convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1)
          (add_sub_cancel θ 1) q₁ q₂).2 =
          θ • q₁.2 + (1 - θ) • q₂.2 := by
        rw [(Prod.isAffineMap_snd (X := Y) (Y := Module.Dual ℝ X)).map_convexCombPair
          h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1) q₁ q₂, convexCombPair_eq_sum]
      dsimp only
      rw [hfst, hsnd]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      linarith }

/-- At $x = 0$, $(L|_0)^+(0) = L^+(0)$ (Proposition `efr-001T`). -/
theorem zeroConstrainedLeft_primalVal_zero {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [ConvexSpace ℝ Y]
    (L : @MinmaxProblem X Y ConvexSpace.ofModule _) :
    let _ : ConvexSpace ℝ X := ConvexSpace.ofModule
    let _ : ConvexSpace ℝ (Module.Dual ℝ X) := ConvexSpace.ofModule
    (zeroConstrainedLeft L).primalVal 0 = L.primalVal 0 := by
  let _ : ConvexSpace ℝ X := ConvexSpace.ofModule
  let _ : ConvexSpace ℝ (Module.Dual ℝ X) := ConvexSpace.ofModule
  rw [MinmaxProblem.primalVal_def, MinmaxProblem.primalVal_def]
  refine le_antisymm (iSup_le fun p ↦ ?_) (iSup_le fun y ↦ ?_)
  · change ((L.payoff (0, p.1) - p.2 0 : ℝ) : EReal) ≤ _
    rw [map_zero, sub_zero]; exact le_iSup (fun y : Y ↦ (L.payoff (0, y) : EReal)) p.1
  · simpa [zeroConstrainedLeft] using le_iSup
      (fun p : Y × Module.Dual ℝ X ↦ ((zeroConstrainedLeft L).payoff (0, p) : EReal)) (y, 0)

/-- For $x \ne 0$ and nonempty $Y$, $(L|_0)^+(x) = \top$ ($\infty$) (Proposition `efr-001T`). -/
theorem zeroConstrainedLeft_primalVal_ne_zero {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [ConvexSpace ℝ Y] [Nonempty Y]
    (L : @MinmaxProblem X Y ConvexSpace.ofModule _) {x : X} (hx : x ≠ 0) :
    let _ : ConvexSpace ℝ X := ConvexSpace.ofModule
    let _ : ConvexSpace ℝ (Module.Dual ℝ X) := ConvexSpace.ofModule
    (zeroConstrainedLeft L).primalVal x = ⊤ := by
  let _ : ConvexSpace ℝ X := ConvexSpace.ofModule
  let _ : ConvexSpace ℝ (Module.Dual ℝ X) := ConvexSpace.ofModule
  rw [MinmaxProblem.primalVal_def]
  refine eq_top_iff.mpr (le_of_not_gt fun hntop ↦ ?_)
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  have hnbot :
      (⨆ p : Y × Module.Dual ℝ X,
        ((zeroConstrainedLeft L).payoff (x, p) : EReal)) ≠ ⊥ := fun h ↦
    not_lt_of_ge (h ▸ le_iSup
      (fun p : Y × Module.Dual ℝ X ↦ ((zeroConstrainedLeft L).payoff (x, p) : EReal)) (y₀, 0))
      (EReal.bot_lt_coe _)
  lift (⨆ p : Y × Module.Dual ℝ X, ((zeroConstrainedLeft L).payoff (x, p) : EReal)) to ℝ
    using ⟨hntop.ne, hnbot⟩ with s hs
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℝ hx
  let α : Module.Dual ℝ X := (L.payoff (x, y₀) - (s + 1)) • φ
  have hle := le_iSup
    (fun p : Y × Module.Dual ℝ X ↦ ((zeroConstrainedLeft L).payoff (x, p) : EReal)) (y₀, α)
  rw [← hs] at hle
  change ((L.payoff (x, y₀) - α x : ℝ) : EReal) ≤ (s : EReal) at hle
  rw [EReal.coe_le_coe_iff, show α x = L.payoff (x, y₀) - (s + 1) by simp [α, hφ]] at hle
  linarith

/-- Enforcing the zero constraint $y = 0$ on the right variable of $L = (X, Y, L)$:
$L|^0 = (L^*|_0)^* = (X \times Y^*, Y, ((x, \beta), y) \mapsto L(x, y) + \beta(y))$
(Proposition `efr-001T`). -/
noncomputable def zeroConstrainedRight {X Y : Type*} [ConvexSpace ℝ X]
    [AddCommGroup Y] [Module ℝ Y]
    (L : @MinmaxProblem X Y _ ConvexSpace.ofModule) :
    @MinmaxProblem (X × Module.Dual ℝ Y) Y
      (@Prod.instConvexSpace ℝ _ _ _ X (Module.Dual ℝ Y) _ ConvexSpace.ofModule)
      ConvexSpace.ofModule :=
  let _ : ConvexSpace ℝ Y := ConvexSpace.ofModule
  let _ : ConvexSpace ℝ (Module.Dual ℝ Y) := ConvexSpace.ofModule
  { payoff := fun p ↦ L.payoff (p.1.1, p.2) + p.1.2 p.2
    convex_left := fun y p₁ p₂ θ h0 h1 ↦ by
      have hconv := L.convex_left y p₁.1 p₂.1 θ h0 h1
      have hfst : (convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1)
          (add_sub_cancel θ 1) p₁ p₂).1 =
          convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1) p₁.1 p₂.1 :=
        (Prod.isAffineMap_fst (X := X) (Y := Module.Dual ℝ Y)).map_convexCombPair
          h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1) p₁ p₂
      have hsnd : (convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1)
          (add_sub_cancel θ 1) p₁ p₂).2 =
          θ • p₁.2 + (1 - θ) • p₂.2 := by
        rw [(Prod.isAffineMap_snd (X := X) (Y := Module.Dual ℝ Y)).map_convexCombPair
          h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1) p₁ p₂, convexCombPair_eq_sum]
      dsimp only
      rw [hfst, hsnd]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      linarith
    concave_right := fun p ↦ (isConcaveFn_iff _).mpr fun y₁ y₂ θ h0 h1 ↦ by
      have hconc := (isConcaveFn_iff _).mp (L.concave_right p.1) y₁ y₂ θ h0 h1
      rw [convexCombPair_eq_sum] at hconc ⊢
      simp only [map_add, map_smul, smul_eq_mul]; linarith }

/-- Pointwise identity $L|^0 = (L^*|_0)^*$ on payoffs (Proposition `efr-001T`). -/
theorem zeroConstrainedRight_payoff_eq_flipDual {X Y : Type*} [ConvexSpace ℝ X]
    [AddCommGroup Y] [Module ℝ Y]
    (L : @MinmaxProblem X Y _ ConvexSpace.ofModule)
    (x : X) (β : Module.Dual ℝ Y) (y : Y) :
    let _ : ConvexSpace ℝ Y := ConvexSpace.ofModule
    let _ : ConvexSpace ℝ (Module.Dual ℝ Y) := ConvexSpace.ofModule
    (zeroConstrainedRight L).payoff ((x, β), y) =
      (zeroConstrainedLeft L.flipDual).flipDual.payoff ((x, β), y) := by
  let _ : ConvexSpace ℝ Y := ConvexSpace.ofModule
  let _ : ConvexSpace ℝ (Module.Dual ℝ Y) := ConvexSpace.ofModule
  rw [MinmaxProblem.flipDual_payoff]; dsimp only [zeroConstrainedRight, zeroConstrainedLeft]
  rw [MinmaxProblem.flipDual_payoff]; ring

/-- Dual value of $L|^0$ at $y = 0$: $(L|^0)^-(0) = L^-(0)$ (Proposition `efr-001T`). -/
theorem zeroConstrainedRight_dualVal_zero {X Y : Type*} [ConvexSpace ℝ X]
    [AddCommGroup Y] [Module ℝ Y]
    (L : @MinmaxProblem X Y _ ConvexSpace.ofModule) :
    let _ : ConvexSpace ℝ Y := ConvexSpace.ofModule
    let _ : ConvexSpace ℝ (Module.Dual ℝ Y) := ConvexSpace.ofModule
    (zeroConstrainedRight L).dualVal 0 = L.dualVal 0 := by
  let _ : ConvexSpace ℝ Y := ConvexSpace.ofModule
  let _ : ConvexSpace ℝ (Module.Dual ℝ Y) := ConvexSpace.ofModule
  rw [(zeroConstrainedRight L).dualVal_eq_neg_flipDual_primalVal 0,
    L.dualVal_eq_neg_flipDual_primalVal 0,
    show (zeroConstrainedRight L).flipDual.primalVal 0 =
      (zeroConstrainedLeft L.flipDual).primalVal 0
      from (MinmaxProblem.primalVal_def _ _).trans <|
        (iSup_congr fun ⟨x, β⟩ ↦ by
          rw [MinmaxProblem.flipDual_payoff]
          dsimp only
          rw [zeroConstrainedRight_payoff_eq_flipDual, MinmaxProblem.flipDual_payoff]
          dsimp only
          rw [neg_neg]).trans (MinmaxProblem.primalVal_def _ _).symm,
    zeroConstrainedLeft_primalVal_zero L.flipDual]

/-- Dual value of $L|^0$ away from $y = 0$: for $y \ne 0$ and nonempty $X$, $(L|^0)^-(y) = \bot$
(Proposition `efr-001T`). -/
theorem zeroConstrainedRight_dualVal_ne_zero {X Y : Type*} [ConvexSpace ℝ X] [Nonempty X]
    [AddCommGroup Y] [Module ℝ Y]
    (L : @MinmaxProblem X Y _ ConvexSpace.ofModule) {y : Y} (hy : y ≠ 0) :
    let _ : ConvexSpace ℝ Y := ConvexSpace.ofModule
    let _ : ConvexSpace ℝ (Module.Dual ℝ Y) := ConvexSpace.ofModule
    (zeroConstrainedRight L).dualVal y = ⊥ := by
  let _ : ConvexSpace ℝ Y := ConvexSpace.ofModule
  let _ : ConvexSpace ℝ (Module.Dual ℝ Y) := ConvexSpace.ofModule
  rw [(zeroConstrainedRight L).dualVal_eq_neg_flipDual_primalVal y,
    show (zeroConstrainedRight L).flipDual.primalVal y =
      (zeroConstrainedLeft L.flipDual).primalVal y
      from (MinmaxProblem.primalVal_def _ _).trans <|
        (iSup_congr fun ⟨x, β⟩ ↦ by
          rw [MinmaxProblem.flipDual_payoff]
          dsimp only
          rw [zeroConstrainedRight_payoff_eq_flipDual, MinmaxProblem.flipDual_payoff]
          dsimp only
          rw [neg_neg]).trans (MinmaxProblem.primalVal_def _ _).symm,
    zeroConstrainedLeft_primalVal_ne_zero L.flipDual hy]
  simp

/-- **Proposition `efr-001T`**: Viewing $f : X \to \mathbb{R}$ as the minmax problem
$(X, *, f)$, we have $f^*(\alpha) = ((f|_0)^*)^+(*, \alpha)$ for all $\alpha \in X^*$. -/
theorem convexConjugate_eq_zeroConstrainedLeft_flipDual {X : Type*} [AddCommGroup X] [Module ℝ X]
    (f : X → ℝ) (hf : @IsConvexFn X ConvexSpace.ofModule f) (α : Module.Dual ℝ X) :
    let _ : ConvexSpace ℝ X := ConvexSpace.ofModule
    let _ : ConvexSpace ℝ (Module.Dual ℝ X) := ConvexSpace.ofModule
    (zeroConstrainedLeft (convProblem f hf)).flipDual.primalVal ((), α) =
      convexConjugate f α := by
  let _ : ConvexSpace ℝ X := ConvexSpace.ofModule
  let _ : ConvexSpace ℝ (Module.Dual ℝ X) := ConvexSpace.ofModule
  rw [MinmaxProblem.primalVal_def, convexConjugate_def]
  refine iSup_congr fun x ↦ ?_
  rw [MinmaxProblem.flipDual_payoff]
  dsimp only [zeroConstrainedLeft, convProblem]
  congr 1; ring

end ZeroConstraints

section StrongDualityZeroConstraint

private lemma exists_subgradient_at_zero_of_continuous {X : Type*}
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    (f : X → ℝ) (hf_conv : @IsConvexFn X ConvexSpace.ofModule f) (hf_cont : Continuous f) :
    ∃ αStar : Module.Dual ℝ X, ∀ x : X, f 0 ≤ f x - αStar x := by
  let _ : ConvexSpace ℝ X := ConvexSpace.ofModule
  let epi : Set (X × ℝ) := {p : X × ℝ | f p.1 ≤ p.2}
  have hepi_conv : Convex ℝ epi := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    change f (a • p₁.1 + b • p₂.1) ≤ a * p₁.2 + b * p₂.2
    have h1 := hf_conv p₁.1 p₂.1 a ha (by linarith)
    rw [convexCombPair_eq_sum] at h1
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    have hp₁' : f p₁.1 ≤ p₁.2 := hp₁
    have hp₂' : f p₂.1 ≤ p₂.2 := hp₂
    nlinarith
  have hsub : {p : X × ℝ | f p.1 < p.2} ⊆ epi :=
    fun p (hp : f p.1 < p.2) ↦ show f p.1 ≤ p.2 from le_of_lt hp
  have hepi_int : (interior epi).Nonempty := ⟨(0, f 0 + 1), interior_maximal
    hsub (isOpen_lt (hf_cont.comp continuous_fst) continuous_snd)
    (by change f 0 < f 0 + 1; linarith)⟩
  have hnot_int : (0, f 0) ∉ interior epi := fun hmem ↦ by
    have hnhds : epi ∈ nhds (0, f 0) :=
      mem_nhds_iff.mpr ⟨interior epi, interior_subset, isOpen_interior, hmem⟩
    have ht : ContinuousAt (fun t : ℝ ↦ ((0 : X), f 0 - t)) 0 :=
      (continuous_const.prodMk (continuous_const.sub continuous_id)).continuousAt
    have hev : ∀ᶠ t : ℝ in nhds 0, f 0 ≤ f 0 - t := by
      filter_upwards [ht.preimage_mem_nhds (by simpa using hnhds)] with t ht' using ht'
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
    have hhalf := hδ (y := δ / 2)
      (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]; exact half_lt_self hδ_pos)
    linarith
  obtain ⟨φ, hφ_ne, hφ_le⟩ :=
    geometric_hahn_banach_of_nonempty_interior_point hepi_conv hnot_int hepi_int
  let α₀ : Module.Dual ℝ X :=
    { toFun := fun x ↦ φ (x, 0)
      map_add' := fun x₁ x₂ ↦ by
        rw [show (x₁ + x₂, (0 : ℝ)) = (x₁, 0) + (x₂, 0) by simp, map_add]
      map_smul' := fun r x ↦ by
        rw [show (r • x, (0 : ℝ)) = r • (x, 0) by simp, map_smul, RingHom.id_apply] }
  let a : ℝ := φ (0, 1)
  have hφ_decomp : ∀ (x : X) (t : ℝ), φ (x, t) = α₀ x + a * t := fun x t ↦ by
    rw [show (x, t) = (x, 0) + t • (0, (1 : ℝ)) by simp, map_add, map_smul, smul_eq_mul,
      mul_comm]
    rfl
  have ha_nonpos : a ≤ 0 := by
    have h1 := hφ_le (0, f 0 + 1) (show f 0 ≤ f 0 + 1 by linarith)
    rw [hφ_decomp 0 (f 0 + 1), hφ_decomp 0 (f 0)] at h1; linarith
  have ha_ne : a ≠ 0 := fun ha0 ↦ hφ_ne (ContinuousLinearMap.ext fun ⟨x, t⟩ ↦ by
    have h1 := hφ_le (x, f x) (show f x ≤ f x from le_rfl)
    have h2 := hφ_le (-x, f (-x)) (show f (-x) ≤ f (-x) from le_rfl)
    rw [hφ_decomp, hφ_decomp 0 (f 0), ha0, zero_mul, zero_mul, add_zero, add_zero,
      map_zero] at h1 h2
    have h3 : -α₀ x ≤ 0 := by simpa [map_neg] using h2
    have hαx : α₀ x = 0 := le_antisymm h1 (neg_nonpos.mp h3)
    rw [zero_apply, hφ_decomp, ha0, zero_mul, add_zero, hαx])
  have hneg_a_pos : 0 < -a := neg_pos.mpr (lt_of_le_of_ne ha_nonpos ha_ne)
  refine ⟨(-a)⁻¹ • α₀, fun x ↦ ?_⟩
  have h1 := hφ_le (x, f x) (show f x ≤ f x from le_rfl)
  rw [hφ_decomp x (f x), hφ_decomp 0 (f 0), map_zero, zero_add] at h1
  have h2 : (-a) * f 0 ≤ (-a) * f x - α₀ x := by linarith
  have hmul := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hneg_a_pos.le)
  have hinv : (-a)⁻¹ * (-a) = 1 := inv_mul_cancel₀ hneg_a_pos.ne'
  have h3 : f 0 ≤ f x - (-a)⁻¹ * α₀ x := by
    calc f 0 = (-a)⁻¹ * ((-a) * f 0) := by rw [← mul_assoc, hinv, one_mul]
      _ ≤ (-a)⁻¹ * ((-a) * f x - α₀ x) := hmul
      _ = f x - (-a)⁻¹ * α₀ x := by rw [mul_sub, ← mul_assoc, hinv, one_mul]
  simpa using h3

lemma isAffineMap_of_linear {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (f : V →ₗ[ℝ] W) :
    @IsAffineMap ℝ V W _ _ _ ConvexSpace.ofModule ConvexSpace.ofModule f := by
  let _ : ConvexSpace ℝ V := ConvexSpace.ofModule
  let _ : ConvexSpace ℝ W := ConvexSpace.ofModule
  let _ : IsModuleConvexSpace ℝ V := IsModuleConvexSpace.of_module
  let _ : IsModuleConvexSpace ℝ W := IsModuleConvexSpace.of_module
  exact (isVectorAffine_iff_isAffineMap (f : V → W)).mp fun n w x hw ↦ by
    simp [map_sum, map_smul]

private lemma exists_subgradient_at_zero_of_finiteDimensional {X : Type*}
    [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    (f : X → ℝ) (hf_conv : @IsConvexFn X ConvexSpace.ofModule f) :
    ∃ αStar : Module.Dual ℝ X, ∀ x : X, f 0 ≤ f x - αStar x := by
  let _ : ConvexSpace ℝ X := ConvexSpace.ofModule
  let d := Module.finrank ℝ X
  let e : (Fin d → ℝ) ≃ₗ[ℝ] X := (Module.finBasis ℝ X).equivFun.symm
  let g : (Fin d → ℝ) → ℝ := fun y ↦ f (e y)
  have hg_conv : @IsConvexFn (Fin d → ℝ) ConvexSpace.ofModule g := by
    let _ : ConvexSpace ℝ (Fin d → ℝ) := ConvexSpace.ofModule
    exact hf_conv.comp_affine (isAffineMap_of_linear e.toLinearMap)
  have hg_cont : Continuous g := by
    let _ : ConvexSpace ℝ (Fin d → ℝ) := ConvexSpace.ofModule
    let _ : IsModuleConvexSpace ℝ (Fin d → ℝ) := IsModuleConvexSpace.of_module
    exact continuousOn_univ.mp (((isConvexFn_iff_convexOn_univ g).mp hg_conv).continuousOn
      isOpen_univ)
  obtain ⟨βStar, hsupp⟩ := exists_subgradient_at_zero_of_continuous g hg_conv hg_cont
  refine ⟨βStar.comp e.symm.toLinearMap, fun x ↦ ?_⟩
  simpa [g, e] using hsupp (e.symm x)

private lemma dualOpt_and_nash_of_subgradient_zero {X : Type*}
    [AddCommGroup X] [Module ℝ X]
    (f : X → ℝ) (hf_conv : @IsConvexFn X ConvexSpace.ofModule f)
    {αStar : Module.Dual ℝ X} (hsupp : ∀ x : X, f 0 ≤ f x - αStar x) :
    let _ : ConvexSpace ℝ X := ConvexSpace.ofModule
    let _ : ConvexSpace ℝ (Module.Dual ℝ X) := ConvexSpace.ofModule
    (zeroConstrainedLeft (convProblem f hf_conv)).dualVal ((), αStar) = (f 0 : EReal) ∧
      (zeroConstrainedLeft (convProblem f hf_conv)).IsNashEquilibrium 0 ((), αStar) := by
  let _ : ConvexSpace ℝ X := ConvexSpace.ofModule
  let _ : ConvexSpace ℝ (Module.Dual ℝ X) := ConvexSpace.ofModule
  set L0 := zeroConstrainedLeft (convProblem f hf_conv)
  refine ⟨le_antisymm ?_ (le_iInf fun x ↦ EReal.coe_le_coe_iff.mpr (hsupp x)), fun x _ ↦ ?_⟩
  · refine (iInf_le (fun x : X ↦ (L0.payoff (x, ((), αStar)) : EReal)) 0).trans ?_
    dsimp only [L0, zeroConstrainedLeft, convProblem]
    rw [map_zero, sub_zero]
  · dsimp only [L0, zeroConstrainedLeft, convProblem]
    rw [map_zero, sub_zero]
    exact hsupp x

/-- **Proposition `efr-001U` (Saddle-point / Nash equilibrium witness)**: For a continuous convex
function $f : X \to \mathbb{R}$ on a topological real vector space $X$, there exists
$\alpha^* \in X^*$ such that $(0, (*, \alpha^*))$ is a Nash equilibrium of $f|_0$. -/
theorem exists_nashEquilibrium_zeroConstrainedLeft_of_convex {X : Type*}
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    (f : X → ℝ) (hf_conv : @IsConvexFn X ConvexSpace.ofModule f) (hf_cont : Continuous f) :
    let _ : ConvexSpace ℝ X := ConvexSpace.ofModule
    let _ : ConvexSpace ℝ (Module.Dual ℝ X) := ConvexSpace.ofModule
    ∃ αStar : Module.Dual ℝ X,
      (zeroConstrainedLeft (convProblem f hf_conv)).IsNashEquilibrium 0 ((), αStar) :=
  let ⟨αStar, hsupp⟩ := exists_subgradient_at_zero_of_continuous f hf_conv hf_cont
  ⟨αStar, (dualOpt_and_nash_of_subgradient_zero f hf_conv hsupp).2⟩

/-- **Proposition `efr-001U` (Dual optimizer)**: For a continuous convex function
$f : X \to \mathbb{R}$ on a topological real vector space $X$, there exists a dual optimizer
$\alpha^* \in X^*$ attaining $(f|_0)^-(*, \alpha^*) = f(0)$. -/
theorem exists_dualOpt_zeroConstrainedLeft_of_convex {X : Type*}
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    (f : X → ℝ) (hf_conv : @IsConvexFn X ConvexSpace.ofModule f) (hf_cont : Continuous f) :
    let _ : ConvexSpace ℝ X := ConvexSpace.ofModule
    let _ : ConvexSpace ℝ (Module.Dual ℝ X) := ConvexSpace.ofModule
    ∃ αStar : Module.Dual ℝ X,
      (zeroConstrainedLeft (convProblem f hf_conv)).dualVal ((), αStar) = (f 0 : EReal) :=
  let ⟨αStar, hsupp⟩ := exists_subgradient_at_zero_of_continuous f hf_conv hf_cont
  ⟨αStar, (dualOpt_and_nash_of_subgradient_zero f hf_conv hsupp).1⟩

/-- **Proposition `efr-001U`**: Let $f : X \to \mathbb{R}$ be a continuous convex function defined
on a topological real vector space $X$. Then there is strong duality in the minmax problem
$f|_0 = (X, * \times X^*, (x, (*, \alpha)) \mapsto f(x) - \alpha(x))$. -/
theorem strong_duality_zeroConstrainedLeft_of_convex {X : Type*}
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    (f : X → ℝ) (hf_conv : @IsConvexFn X ConvexSpace.ofModule f) (hf_cont : Continuous f) :
    let _ : ConvexSpace ℝ X := ConvexSpace.ofModule
    let _ : ConvexSpace ℝ (Module.Dual ℝ X) := ConvexSpace.ofModule
    (zeroConstrainedLeft (convProblem f hf_conv)).HasStrongDuality := by
  let _ : ConvexSpace ℝ X := ConvexSpace.ofModule
  let _ : ConvexSpace ℝ (Module.Dual ℝ X) := ConvexSpace.ofModule
  obtain ⟨αStar, hne⟩ := exists_nashEquilibrium_zeroConstrainedLeft_of_convex f hf_conv hf_cont
  exact hne.hasStrongDuality

/-- **Proposition `efr-001U` (Finite-dimensional saddle point)**: Every convex function
$f : X \to \mathbb{R}$ on a finite-dimensional real vector space $X$ admits a Nash equilibrium
$(0, (*, \alpha^*))$ for $f|_0$ without needing an explicit topology or continuity assumption. -/
theorem exists_nashEquilibrium_zeroConstrainedLeft_of_finiteDimensional {X : Type*}
    [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    (f : X → ℝ) (hf_conv : @IsConvexFn X ConvexSpace.ofModule f) :
    let _ : ConvexSpace ℝ X := ConvexSpace.ofModule
    let _ : ConvexSpace ℝ (Module.Dual ℝ X) := ConvexSpace.ofModule
    ∃ αStar : Module.Dual ℝ X,
      (zeroConstrainedLeft (convProblem f hf_conv)).IsNashEquilibrium 0 ((), αStar) :=
  let ⟨αStar, hsupp⟩ := exists_subgradient_at_zero_of_finiteDimensional f hf_conv
  ⟨αStar, (dualOpt_and_nash_of_subgradient_zero f hf_conv hsupp).2⟩

/-- **Proposition `efr-001U` (Finite-dimensional dual optimizer)**: Every convex function
$f : X \to \mathbb{R}$ on a finite-dimensional real vector space $X$ admits $\alpha^* \in X^*$
with $(f|_0)^-(*, \alpha^*) = f(0)$. -/
theorem exists_dualOpt_zeroConstrainedLeft_of_finiteDimensional {X : Type*}
    [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    (f : X → ℝ) (hf_conv : @IsConvexFn X ConvexSpace.ofModule f) :
    let _ : ConvexSpace ℝ X := ConvexSpace.ofModule
    let _ : ConvexSpace ℝ (Module.Dual ℝ X) := ConvexSpace.ofModule
    ∃ αStar : Module.Dual ℝ X,
      (zeroConstrainedLeft (convProblem f hf_conv)).dualVal ((), αStar) = (f 0 : EReal) :=
  let ⟨αStar, hsupp⟩ := exists_subgradient_at_zero_of_finiteDimensional f hf_conv
  ⟨αStar, (dualOpt_and_nash_of_subgradient_zero f hf_conv hsupp).1⟩

/-- **Proposition `efr-001U` (Finite-dimensional strong duality)**: Every convex function
$f : X \to \mathbb{R}$ on a finite-dimensional real vector space $X$ satisfies strong duality in
$f|_0$ without an explicit topology or continuity assumption. -/
theorem strong_duality_zeroConstrainedLeft_of_finiteDimensional {X : Type*}
    [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    (f : X → ℝ) (hf_conv : @IsConvexFn X ConvexSpace.ofModule f) :
    let _ : ConvexSpace ℝ X := ConvexSpace.ofModule
    let _ : ConvexSpace ℝ (Module.Dual ℝ X) := ConvexSpace.ofModule
    (zeroConstrainedLeft (convProblem f hf_conv)).HasStrongDuality := by
  let _ : ConvexSpace ℝ X := ConvexSpace.ofModule
  let _ : ConvexSpace ℝ (Module.Dual ℝ X) := ConvexSpace.ofModule
  obtain ⟨αStar, hne⟩ :=
    exists_nashEquilibrium_zeroConstrainedLeft_of_finiteDimensional f hf_conv
  exact hne.hasStrongDuality

end StrongDualityZeroConstraint

end Papers.arxiv_2603_09429
