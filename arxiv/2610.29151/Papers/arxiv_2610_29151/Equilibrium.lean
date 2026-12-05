module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takeshi Nagae, "A Link-Based Algorithm for
   Stochastic User Equilibrium with Bounded Choice and Local Detour Threshold", arXiv:2610.29151,
   https://arxiv.org/abs/2610.29151. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29151.AndersonSUE
public import Papers.arxiv_2610_29151.Defs

/-!
# Path–Link Equilibrium Equivalence, Choice-Set Monotonicity, and Subquiver Bridges

This module formalizes the mathematical equilibrium bridges and structural properties for the
bounded choice model with local detour threshold (BCM-LDT) from Takeshi Nagae, *A Link-Based
Algorithm for Stochastic User Equilibrium with Bounded Choice and Local Detour Threshold*
(`arXiv:2610.29151`):

1. **Path-flow and link-flow SUE equivalence (`\eqref{eq:fp-path}` ↔ `\eqref{eq:fp-link}`)**:
   `IsPathSUE`, `IsLinkSUE`, `inducedPathFlow`, the canonical bijection
   `pathSUEEquivLinkSUE : {h // IsPathSUE ... h} ≃ {x // IsLinkSUE ... x}`, and the
   positive-part projected fixed-point equivalence and Anderson trajectory fixed-point preservation
   (Footnote a and Section 3).
2. **Choice-set monotonicity and cost-based BCM containment (Appendix B.1, B.3)**:
   `choiceSet`, `totalChoiceSetSize`, `costBoundedChoiceSet`, independence of `choiceSet` from
   `θ₁, θ₂ > 0`, monotonicity of inclusion and cardinality in `τ` and `γ`, inclusion inside
   `costBoundedChoiceSet`, and vanishing of `tailShare` above `τ` at path-flow SUE.
3. **Footnote 1 shortest-walk characterization**: coincidence of `shortestPathCompletion` with the
   simple-path infimum under `0 ≤ t`, and proof that every walk realizing `shortestPathCost` under
   strictly positive link costs `0 < t` is necessarily a simple path.
4. **Section 4 OD-restricted subquiver equivalence**: cost-preserving bijection between
   `TauCeti.SimplePath (odSubquiver Q odNodes r s) r s` and interior-OD-free simple paths in `Q`,
   connecting `odSubquiver` to `pathCost` and `shortestPathCost`.
5. **Non-vacuity and separation witnesses**: nontrivial 2-link flow-dependent SUE, 3-node strict
   containment `choiceSet ⊂ costBoundedChoiceSet` and `γ`-monotonicity, zero-cost loop sharpness
   for Footnote 1, and OD-subquiver shortest-path separation on `Fin 3`.

## Main declarations

* Path/link SUE and bijection: `Papers.arxiv_2610_29151.IsPathSUE`,
  `Papers.arxiv_2610_29151.IsLinkSUE`,
  `Papers.arxiv_2610_29151.inducedPathFlow`, `Papers.arxiv_2610_29151.pathSUEEquivLinkSUE`,
  `Papers.arxiv_2610_29151.fixedPt_projectedCostMap_iff_isLinkSUE`,
  `Papers.arxiv_2610_29151.isLinkSUE_iff_fixedPt_projectedCostMap`,
  `Papers.arxiv_2610_29151.IsLinkSUE.relativeResidualNorm_eq_zero_and_safeguardedAndersonStep_eq`,
  `Papers.arxiv_2610_29151.IsBcmSUETrajectory.eq_of_window_hit_isLinkSUE`.
* Choice sets and monotonicity: `Papers.arxiv_2610_29151.choiceSet`,
  `Papers.arxiv_2610_29151.totalChoiceSetSize`, `Papers.arxiv_2610_29151.costBoundedChoiceSet`,
  `Papers.arxiv_2610_29151.choiceSet_eq_choiceSet_of_pos`,
  `Papers.arxiv_2610_29151.choiceSet_mono_tau`,
  `Papers.arxiv_2610_29151.choiceSet_mono_gamma`,
  `Papers.arxiv_2610_29151.choiceSet_card_mono_tau`,
  `Papers.arxiv_2610_29151.choiceSet_card_mono_gamma`,
  `Papers.arxiv_2610_29151.totalChoiceSetSize_mono_tau`,
  `Papers.arxiv_2610_29151.totalChoiceSetSize_mono_gamma`,
  `Papers.arxiv_2610_29151.choiceSet_subset_costBoundedChoiceSet`,
  `Papers.arxiv_2610_29151.IsPathSUE.tailShare_eq_zero_of_ge_tau`.
* Footnote 1 and OD subquiver bridges:
  `Papers.arxiv_2610_29151.simplePathFinset_inf_pathCost_eq_shortestPathCompletion`,
  `Papers.arxiv_2610_29151.isLeast_pathCost_simplePath`,
  `Papers.arxiv_2610_29151.isPath_of_walkCost_le`,
  `Papers.arxiv_2610_29151.isPath_of_walkCost_eq_shortestPathCost`,
  `Papers.arxiv_2610_29151.odSubquiver.simplePathODEquiv`,
  `Papers.arxiv_2610_29151.odSubquiver.isLeast_shortestPathCost_costRestrict`,
  `Papers.arxiv_2610_29151.odSubquiver.shortestPathCost_costRestrict_eq_of_exists_shortestPath`.

## Source correspondence

Compiled statements in `bcmldt.tex` (`arXiv:2610.29151`):
* Section 1: `Papers.arxiv_2610_29151.IsPathSUE`,
  `Papers.arxiv_2610_29151.IsLinkSUE`, `Papers.arxiv_2610_29151.inducedPathFlow`,
  `Papers.arxiv_2610_29151.pathSUEEquivLinkSUE`.
* Section 1 Footnote 1:
  `Papers.arxiv_2610_29151.simplePathFinset_inf_pathCost_eq_shortestPathCompletion`,
  `Papers.arxiv_2610_29151.isLeast_pathCost_simplePath`,
  `Papers.arxiv_2610_29151.isPath_of_walkCost_eq_shortestPathCost`.
* Section 3 & Footnote a:
  `Papers.arxiv_2610_29151.fixedPt_projectedCostMap_iff_isLinkSUE`,
  `Papers.arxiv_2610_29151.IsLinkSUE.relativeResidualNorm_eq_zero_and_safeguardedAndersonStep_eq`,
  `Papers.arxiv_2610_29151.IsBcmSUETrajectory.eq_of_window_hit_isLinkSUE`.
* Section 4 (OD-node path restriction):
  `Papers.arxiv_2610_29151.odSubquiver.simplePathODEquiv`,
  `Papers.arxiv_2610_29151.odSubquiver.isLeast_shortestPathCost_costRestrict`,
  `Papers.arxiv_2610_29151.odSubquiver.shortestPathCost_costRestrict_eq_of_exists_shortestPath`.
* Appendix B.1 (`\label{app:sf}`, Table 2, `S(r)`):
  `Papers.arxiv_2610_29151.costBoundedChoiceSet`,
  `Papers.arxiv_2610_29151.choiceSet_subset_costBoundedChoiceSet`,
  `Papers.arxiv_2610_29151.IsPathSUE.tailShare_eq_zero_of_ge_tau`.
* Appendix B.3: `Papers.arxiv_2610_29151.choiceSet`,
  `Papers.arxiv_2610_29151.totalChoiceSetSize`, `Papers.arxiv_2610_29151.choiceSet_mono_tau`,
  `Papers.arxiv_2610_29151.choiceSet_mono_gamma`,
  `Papers.arxiv_2610_29151.totalChoiceSetSize_mono_tau`,
  `Papers.arxiv_2610_29151.totalChoiceSetSize_mono_gamma`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_29151

universe u v

/-! ### Path-flow and link-flow SUE equivalence (`\eqref{eq:fp-path}` ↔ `\eqref{eq:fp-link}`) -/

section EquilibriumEquivalence

section PathAndLinkSUE

variable {V : Type u} {Q : V → V → Type v} [Finite V] [∀ u v, Finite (Q u v)]

/-- Path-flow BCM-LDT stochastic user equilibrium predicate:
`h = pathUpdate θ₁ θ₂ τ γ r s q costFn h`. -/
def IsPathSUE {ι : Type*} [Fintype ι] (θ₁ θ₂ τ γ : ℝ) (r s : ι → V) (q : ι → ℝ)
    (costFn : TauCeti.Assignment Q ℝ → TauCeti.Assignment Q ℝ)
    (h : ∀ w, TauCeti.SimplePath Q (r w) (s w) → ℝ) : Prop :=
  h = pathUpdate θ₁ θ₂ τ γ r s q costFn h

section MultiOD

variable {ι : Type*} [Fintype ι]

theorem isPathSUE_def (θ₁ θ₂ τ γ : ℝ) (r s : ι → V) (q : ι → ℝ)
    (costFn : TauCeti.Assignment Q ℝ → TauCeti.Assignment Q ℝ)
    (h : ∀ w, TauCeti.SimplePath Q (r w) (s w) → ℝ) :
    IsPathSUE θ₁ θ₂ τ γ r s q costFn h = (h = pathUpdate θ₁ θ₂ τ γ r s q costFn h) := rfl

@[simp, grind =]
theorem isPathSUE_iff {θ₁ θ₂ τ γ : ℝ} {r s : ι → V} {q : ι → ℝ}
    {costFn : TauCeti.Assignment Q ℝ → TauCeti.Assignment Q ℝ}
    {h : ∀ w, TauCeti.SimplePath Q (r w) (s w) → ℝ} :
    IsPathSUE θ₁ θ₂ τ γ r s q costFn h ↔ h = pathUpdate θ₁ θ₂ τ γ r s q costFn h :=
  Iff.rfl

/-- Fixed-point equality for a path-flow SUE solution. -/
theorem IsPathSUE.eq {θ₁ θ₂ τ γ : ℝ} {r s : ι → V} {q : ι → ℝ}
    {costFn : TauCeti.Assignment Q ℝ → TauCeti.Assignment Q ℝ}
    {h : ∀ w, TauCeti.SimplePath Q (r w) (s w) → ℝ}
    (hh : IsPathSUE θ₁ θ₂ τ γ r s q costFn h) :
    h = pathUpdate θ₁ θ₂ τ γ r s q costFn h := hh

/-- Componentwise path-flow formula `h w k = q w * P_k(costFn (Δ h))` at a path-flow SUE. -/
theorem IsPathSUE.apply {θ₁ θ₂ τ γ : ℝ} {r s : ι → V} {q : ι → ℝ}
    {costFn : TauCeti.Assignment Q ℝ → TauCeti.Assignment Q ℝ}
    {h : ∀ w, TauCeti.SimplePath Q (r w) (s w) → ℝ}
    (hh : IsPathSUE θ₁ θ₂ τ γ r s q costFn h)
    (w : ι) (k : TauCeti.SimplePath Q (r w) (s w)) :
    h w k =
      q w * choiceProb θ₁ θ₂ τ γ (costFn (TauCeti.totalArcFlow (TauCeti.pathFlowToArc h))) k := by
  conv_lhs => rw [hh.eq]
  exact pathUpdate_apply θ₁ θ₂ τ γ r s q costFn h w k

/-- Every path-flow SUE under nonnegative demands `∀ w, 0 ≤ q w` is automatically nonnegative. -/
theorem IsPathSUE.nonneg {θ₁ θ₂ τ γ : ℝ} {r s : ι → V} {q : ι → ℝ} (hq : ∀ w, 0 ≤ q w)
    {costFn : TauCeti.Assignment Q ℝ → TauCeti.Assignment Q ℝ}
    {h : ∀ w, TauCeti.SimplePath Q (r w) (s w) → ℝ}
    (hh : IsPathSUE θ₁ θ₂ τ γ r s q costFn h)
    (w : ι) (k : TauCeti.SimplePath Q (r w) (s w)) : 0 ≤ h w k := by
  rw [hh.eq]
  exact pathUpdate_nonneg θ₁ θ₂ τ γ r s hq costFn h w k

/-- Flow conservation at a path-flow SUE: whenever `0 < totalWeight` for OD pair `w`, the
equilibrium path flows for `w` sum to demand `q w`. -/
theorem IsPathSUE.sum_eq {θ₁ θ₂ τ γ : ℝ} {r s : ι → V} {q : ι → ℝ}
    {costFn : TauCeti.Assignment Q ℝ → TauCeti.Assignment Q ℝ}
    {h : ∀ w, TauCeti.SimplePath Q (r w) (s w) → ℝ}
    (hh : IsPathSUE θ₁ θ₂ τ γ r s q costFn h) (w : ι)
    (htot : 0 < totalWeight θ₁ θ₂ τ γ
      (costFn (TauCeti.totalArcFlow (TauCeti.pathFlowToArc h))) (r w) (s w)) :
    ∑ k ∈ TauCeti.simplePathFinset Q (r w) (s w), h w k = q w := by
  conv_lhs =>
    arg 2; ext k
    rw [hh.eq]
  exact sum_pathUpdate_eq θ₁ θ₂ τ γ r s q costFn h w htot

/-- Link-flow BCM-LDT stochastic user equilibrium predicate:
`x = linkUpdate θ₁ θ₂ τ γ r s q costFn x`. -/
def IsLinkSUE (θ₁ θ₂ τ γ : ℝ) (r s : ι → V) (q : ι → ℝ)
    (costFn : TauCeti.Assignment Q ℝ → TauCeti.Assignment Q ℝ)
    (x : TauCeti.Assignment Q ℝ) : Prop :=
  x = linkUpdate θ₁ θ₂ τ γ r s q costFn x

theorem isLinkSUE_def (θ₁ θ₂ τ γ : ℝ) (r s : ι → V) (q : ι → ℝ)
    (costFn : TauCeti.Assignment Q ℝ → TauCeti.Assignment Q ℝ)
    (x : TauCeti.Assignment Q ℝ) :
    IsLinkSUE θ₁ θ₂ τ γ r s q costFn x = (x = linkUpdate θ₁ θ₂ τ γ r s q costFn x) := rfl

@[simp, grind =]
theorem isLinkSUE_iff {θ₁ θ₂ τ γ : ℝ} {r s : ι → V} {q : ι → ℝ}
    {costFn : TauCeti.Assignment Q ℝ → TauCeti.Assignment Q ℝ}
    {x : TauCeti.Assignment Q ℝ} :
    IsLinkSUE θ₁ θ₂ τ γ r s q costFn x ↔ x = linkUpdate θ₁ θ₂ τ γ r s q costFn x :=
  Iff.rfl

/-- Fixed-point equality for a link-flow SUE solution. -/
theorem IsLinkSUE.eq {θ₁ θ₂ τ γ : ℝ} {r s : ι → V} {q : ι → ℝ}
    {costFn : TauCeti.Assignment Q ℝ → TauCeti.Assignment Q ℝ}
    {x : TauCeti.Assignment Q ℝ}
    (hx : IsLinkSUE θ₁ θ₂ τ γ r s q costFn x) :
    x = linkUpdate θ₁ θ₂ τ γ r s q costFn x := hx

/-- Link-loading evaluation at a link-flow SUE. -/
theorem IsLinkSUE.apply {θ₁ θ₂ τ γ : ℝ} {r s : ι → V} {q : ι → ℝ}
    {costFn : TauCeti.Assignment Q ℝ → TauCeti.Assignment Q ℝ}
    {x : TauCeti.Assignment Q ℝ}
    (hx : IsLinkSUE θ₁ θ₂ τ γ r s q costFn x) {u v : V} (a : Q u v) :
    x a = linkLoading θ₁ θ₂ τ γ r s q (costFn x) a := by
  conv_lhs => rw [hx.eq, linkUpdate_apply]

/-- Every link-flow SUE under nonnegative demands `∀ w, 0 ≤ q w` is automatically nonnegative. -/
theorem IsLinkSUE.nonneg {θ₁ θ₂ τ γ : ℝ} {r s : ι → V} {q : ι → ℝ} (hq : ∀ w, 0 ≤ q w)
    {costFn : TauCeti.Assignment Q ℝ → TauCeti.Assignment Q ℝ}
    {x : TauCeti.Assignment Q ℝ}
    (hx : IsLinkSUE θ₁ θ₂ τ γ r s q costFn x) : 0 ≤ x := by
  rw [hx.eq]
  exact linkUpdate_nonneg θ₁ θ₂ τ γ r s hq costFn x

end MultiOD

section InducedPathFlow

variable {ι : Type*}

/-- Path flows reconstructed from a link-flow assignment `x`: `q w * P_k(costFn x)`. -/
noncomputable def inducedPathFlow (θ₁ θ₂ τ γ : ℝ) (r s : ι → V) (q : ι → ℝ)
    (costFn : TauCeti.Assignment Q ℝ → TauCeti.Assignment Q ℝ)
    (x : TauCeti.Assignment Q ℝ) (w : ι) (k : TauCeti.SimplePath Q (r w) (s w)) : ℝ :=
  q w * choiceProb θ₁ θ₂ τ γ (costFn x) k

theorem inducedPathFlow_def (θ₁ θ₂ τ γ : ℝ) (r s : ι → V) (q : ι → ℝ)
    (costFn : TauCeti.Assignment Q ℝ → TauCeti.Assignment Q ℝ)
    (x : TauCeti.Assignment Q ℝ) :
    inducedPathFlow θ₁ θ₂ τ γ r s q costFn x =
      fun w k ↦ q w * choiceProb θ₁ θ₂ τ γ (costFn x) k := rfl

@[simp, grind =]
theorem inducedPathFlow_apply (θ₁ θ₂ τ γ : ℝ) (r s : ι → V) (q : ι → ℝ)
    (costFn : TauCeti.Assignment Q ℝ → TauCeti.Assignment Q ℝ)
    (x : TauCeti.Assignment Q ℝ) (w : ι) (k : TauCeti.SimplePath Q (r w) (s w)) :
    inducedPathFlow θ₁ θ₂ τ γ r s q costFn x w k =
      q w * choiceProb θ₁ θ₂ τ γ (costFn x) k := rfl

/-- Nonnegativity of `inducedPathFlow` under nonnegative demands `∀ w, 0 ≤ q w`. -/
theorem inducedPathFlow_nonneg (θ₁ θ₂ τ γ : ℝ) (r s : ι → V) {q : ι → ℝ} (hq : ∀ w, 0 ≤ q w)
    (costFn : TauCeti.Assignment Q ℝ → TauCeti.Assignment Q ℝ)
    (x : TauCeti.Assignment Q ℝ) (w : ι) (k : TauCeti.SimplePath Q (r w) (s w)) :
    0 ≤ inducedPathFlow θ₁ θ₂ τ γ r s q costFn x w k :=
  mul_nonneg (hq w) (choiceProb_nonneg θ₁ θ₂ τ γ (costFn x) k)

end InducedPathFlow

section MultiODEquivalence

variable {ι : Type*} [Fintype ι]

/-- For any link-flow assignment `x`, projecting `inducedPathFlow ... x` by `Δ` equals
`linkUpdate ... x`. -/
theorem totalArcFlow_pathFlowToArc_inducedPathFlow (θ₁ θ₂ τ γ : ℝ) (r s : ι → V) (q : ι → ℝ)
    (costFn : TauCeti.Assignment Q ℝ → TauCeti.Assignment Q ℝ)
    (x : TauCeti.Assignment Q ℝ) :
    TauCeti.totalArcFlow (TauCeti.pathFlowToArc (inducedPathFlow θ₁ θ₂ τ γ r s q costFn x)) =
      linkUpdate θ₁ θ₂ τ γ r s q costFn x := by
  rw [inducedPathFlow_def, ← linkLoading_eq_totalArcFlow, ← linkUpdate_apply]

/-- Forward equivalence (`\eqref{eq:fp-path}` → `\eqref{eq:fp-link}`): the aggregate arc flow
`Δ h` of any path-flow SUE `h` is a link-flow SUE. -/
theorem IsPathSUE.isLinkSUE_totalArcFlow {θ₁ θ₂ τ γ : ℝ} {r s : ι → V} {q : ι → ℝ}
    {costFn : TauCeti.Assignment Q ℝ → TauCeti.Assignment Q ℝ}
    {h : ∀ w, TauCeti.SimplePath Q (r w) (s w) → ℝ}
    (hh : IsPathSUE θ₁ θ₂ τ γ r s q costFn h) :
    IsLinkSUE θ₁ θ₂ τ γ r s q costFn (TauCeti.totalArcFlow (TauCeti.pathFlowToArc h)) := by
  rw [isLinkSUE_iff, ← linkUpdate_totalArcFlow]
  exact congrArg (fun h' ↦ TauCeti.totalArcFlow (TauCeti.pathFlowToArc h')) hh.eq

/-- Reconstructing path flows from `Δ h` recovers `h` exactly at any path-flow SUE. -/
theorem IsPathSUE.inducedPathFlow_totalArcFlow_eq {θ₁ θ₂ τ γ : ℝ} {r s : ι → V} {q : ι → ℝ}
    {costFn : TauCeti.Assignment Q ℝ → TauCeti.Assignment Q ℝ}
    {h : ∀ w, TauCeti.SimplePath Q (r w) (s w) → ℝ}
    (hh : IsPathSUE θ₁ θ₂ τ γ r s q costFn h) :
    inducedPathFlow θ₁ θ₂ τ γ r s q costFn (TauCeti.totalArcFlow (TauCeti.pathFlowToArc h)) =
      h := by
  funext w k
  rw [inducedPathFlow_apply, ← pathUpdate_apply θ₁ θ₂ τ γ r s q costFn h w k, ← hh.eq]

/-- Backward reconstruction identity: at any link-flow SUE `x`, the path-to-arc projection of
`inducedPathFlow ... x` recovers `x`. -/
theorem IsLinkSUE.totalArcFlow_inducedPathFlow_eq {θ₁ θ₂ τ γ : ℝ} {r s : ι → V} {q : ι → ℝ}
    {costFn : TauCeti.Assignment Q ℝ → TauCeti.Assignment Q ℝ}
    {x : TauCeti.Assignment Q ℝ}
    (hx : IsLinkSUE θ₁ θ₂ τ γ r s q costFn x) :
    TauCeti.totalArcFlow (TauCeti.pathFlowToArc (inducedPathFlow θ₁ θ₂ τ γ r s q costFn x)) =
      x := by
  rw [totalArcFlow_pathFlowToArc_inducedPathFlow, ← hx.eq]

/-- Backward equivalence (`\eqref{eq:fp-link}` → `\eqref{eq:fp-path}`): for any link-flow SUE `x`,
`inducedPathFlow ... x` is a path-flow SUE. -/
theorem IsLinkSUE.isPathSUE_inducedPathFlow {θ₁ θ₂ τ γ : ℝ} {r s : ι → V} {q : ι → ℝ}
    {costFn : TauCeti.Assignment Q ℝ → TauCeti.Assignment Q ℝ}
    {x : TauCeti.Assignment Q ℝ}
    (hx : IsLinkSUE θ₁ θ₂ τ γ r s q costFn x) :
    IsPathSUE θ₁ θ₂ τ γ r s q costFn (inducedPathFlow θ₁ θ₂ τ γ r s q costFn x) := by
  rw [isPathSUE_iff]
  funext w k
  rw [pathUpdate_apply, hx.totalArcFlow_inducedPathFlow_eq, inducedPathFlow_apply]

/-- Injectivity of the link-path incidence projection `h ↦ Δ h` on path-flow SUE solutions. -/
theorem IsPathSUE.totalArcFlow_inj {θ₁ θ₂ τ γ : ℝ} {r s : ι → V} {q : ι → ℝ}
    {costFn : TauCeti.Assignment Q ℝ → TauCeti.Assignment Q ℝ}
    {h₁ h₂ : ∀ w, TauCeti.SimplePath Q (r w) (s w) → ℝ}
    (hh₁ : IsPathSUE θ₁ θ₂ τ γ r s q costFn h₁)
    (hh₂ : IsPathSUE θ₁ θ₂ τ γ r s q costFn h₂)
    (heq : TauCeti.totalArcFlow (TauCeti.pathFlowToArc h₁) =
      TauCeti.totalArcFlow (TauCeti.pathFlowToArc h₂)) :
    h₁ = h₂ := by
  rw [← hh₁.inducedPathFlow_totalArcFlow_eq, ← hh₂.inducedPathFlow_totalArcFlow_eq, heq]

/-- Canonical bijection between path-flow SUE solutions (`\eqref{eq:fp-path}`) and link-flow SUE
solutions (`\eqref{eq:fp-link}`) via `h ↦ Δ h` and `x ↦ inducedPathFlow ... x`. -/
noncomputable def pathSUEEquivLinkSUE (θ₁ θ₂ τ γ : ℝ) (r s : ι → V) (q : ι → ℝ)
    (costFn : TauCeti.Assignment Q ℝ → TauCeti.Assignment Q ℝ) :
    {h // IsPathSUE θ₁ θ₂ τ γ r s q costFn h} ≃
      {x // IsLinkSUE θ₁ θ₂ τ γ r s q costFn x} where
  toFun h := ⟨TauCeti.totalArcFlow (TauCeti.pathFlowToArc h.1), h.2.isLinkSUE_totalArcFlow⟩
  invFun x := ⟨inducedPathFlow θ₁ θ₂ τ γ r s q costFn x.1, x.2.isPathSUE_inducedPathFlow⟩
  left_inv h := Subtype.ext h.2.inducedPathFlow_totalArcFlow_eq
  right_inv x := Subtype.ext x.2.totalArcFlow_inducedPathFlow_eq

@[simp, grind =]
theorem pathSUEEquivLinkSUE_apply (θ₁ θ₂ τ γ : ℝ) (r s : ι → V) (q : ι → ℝ)
    (costFn : TauCeti.Assignment Q ℝ → TauCeti.Assignment Q ℝ)
    (h : {h // IsPathSUE θ₁ θ₂ τ γ r s q costFn h}) :
    (pathSUEEquivLinkSUE θ₁ θ₂ τ γ r s q costFn h).1 =
      TauCeti.totalArcFlow (TauCeti.pathFlowToArc h.1) := rfl

@[simp, grind =]
theorem pathSUEEquivLinkSUE_symm_apply (θ₁ θ₂ τ γ : ℝ) (r s : ι → V) (q : ι → ℝ)
    (costFn : TauCeti.Assignment Q ℝ → TauCeti.Assignment Q ℝ)
    (x : {x // IsLinkSUE θ₁ θ₂ τ γ r s q costFn x}) :
    ((pathSUEEquivLinkSUE θ₁ θ₂ τ γ r s q costFn).symm x).1 =
      inducedPathFlow θ₁ θ₂ τ γ r s q costFn x.1 := rfl

/-- Footnote a fixed-point equivalence: under `∀ w, 0 ≤ q w`, `x` is a fixed point of the
positive-part projected map `projectedCostMap (linkLoading θ₁ θ₂ τ γ r s q) costFn` if and only if
`0 ≤ x` and `IsLinkSUE θ₁ θ₂ τ γ r s q costFn x`. -/
theorem fixedPt_projectedCostMap_iff_isLinkSUE {θ₁ θ₂ τ γ : ℝ} {r s : ι → V} {q : ι → ℝ}
    (hq : ∀ w, 0 ≤ q w) (costFn : TauCeti.Assignment Q ℝ → TauCeti.Assignment Q ℝ)
    (x : TauCeti.Assignment Q ℝ) :
    projectedCostMap (linkLoading θ₁ θ₂ τ γ r s q) costFn x = x ↔
      0 ≤ x ∧ IsLinkSUE θ₁ θ₂ τ γ r s q costFn x := by
  rw [projectedCostMap_def,
    fixedPt_projected_iff (fun y ↦ linkLoading_nonneg θ₁ θ₂ τ γ r s hq (costFn y)) x,
    isLinkSUE_iff, linkUpdate_apply]
  exact and_congr_right fun _ ↦ eq_comm

/-- Under `∀ w, 0 ≤ q w`, `IsLinkSUE θ₁ θ₂ τ γ r s q costFn x` holds if and only if `x` is a fixed
point of `projectedCostMap (linkLoading θ₁ θ₂ τ γ r s q) costFn` (nonnegativity is automatic). -/
theorem isLinkSUE_iff_fixedPt_projectedCostMap {θ₁ θ₂ τ γ : ℝ} {r s : ι → V} {q : ι → ℝ}
    (hq : ∀ w, 0 ≤ q w) (costFn : TauCeti.Assignment Q ℝ → TauCeti.Assignment Q ℝ)
    (x : TauCeti.Assignment Q ℝ) :
    IsLinkSUE θ₁ θ₂ τ γ r s q costFn x ↔
      projectedCostMap (linkLoading θ₁ θ₂ τ γ r s q) costFn x = x := by
  rw [fixedPt_projectedCostMap_iff_isLinkSUE hq]
  exact ⟨fun hx ↦ ⟨hx.nonneg hq, hx⟩, fun h ↦ h.2⟩

/-- Under `∀ w, 0 ≤ q w`, fixed points `x` of `projectedCostMap (linkLoading ...) costFn` are
exactly the projections `Δ h` of path-flow SUE solutions `h`. -/
theorem fixedPt_projectedCostMap_iff_exists_isPathSUE {θ₁ θ₂ τ γ : ℝ} {r s : ι → V} {q : ι → ℝ}
    (hq : ∀ w, 0 ≤ q w) (costFn : TauCeti.Assignment Q ℝ → TauCeti.Assignment Q ℝ)
    (x : TauCeti.Assignment Q ℝ) :
    projectedCostMap (linkLoading θ₁ θ₂ τ γ r s q) costFn x = x ↔
      ∃ h : ∀ w, TauCeti.SimplePath Q (r w) (s w) → ℝ,
        IsPathSUE θ₁ θ₂ τ γ r s q costFn h ∧
          TauCeti.totalArcFlow (TauCeti.pathFlowToArc h) = x := by
  rw [← isLinkSUE_iff_fixedPt_projectedCostMap hq]
  refine ⟨fun hx ↦ ⟨inducedPathFlow θ₁ θ₂ τ γ r s q costFn x,
    hx.isPathSUE_inducedPathFlow, hx.totalArcFlow_inducedPathFlow_eq⟩, ?_⟩
  rintro ⟨h, hh, rfl⟩
  exact hh.isLinkSUE_totalArcFlow

/-- At any link-flow SUE `x` under nonnegative demands, the Anderson residual of
`projectedCostMap (linkLoading θ₁ θ₂ τ γ r s q) costFn` vanishes identically. -/
theorem IsLinkSUE.andersonResidual_projectedCostMap_eq_zero {θ₁ θ₂ τ γ : ℝ} {r s : ι → V}
    {q : ι → ℝ} (hq : ∀ w, 0 ≤ q w)
    {costFn : TauCeti.Assignment Q ℝ → TauCeti.Assignment Q ℝ}
    {x : TauCeti.Assignment Q ℝ} (hx : IsLinkSUE θ₁ θ₂ τ γ r s q costFn x) :
    andersonResidual (projectedCostMap (linkLoading θ₁ θ₂ τ γ r s q) costFn) x = 0 := by
  rw [andersonResidual_apply, (isLinkSUE_iff_fixedPt_projectedCostMap hq costFn x).mp hx,
    sub_self]

end MultiODEquivalence

end PathAndLinkSUE

section ProjectedAndTrajectory

variable {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
variable {ι : Type*} [Fintype ι]

/-- At any link-flow SUE `x` under nonnegative demands, the Euclidean relative residual norm
vanishes and the Footnote b safeguarded Anderson step preserves `x`. -/
theorem IsLinkSUE.relativeResidualNorm_eq_zero_and_safeguardedAndersonStep_eq
    {θ₁ θ₂ τ γ : ℝ} {r s : ι → V} {q : ι → ℝ} (hq : ∀ w, 0 ≤ q w)
    {costFn : TauCeti.Assignment Q ℝ → TauCeti.Assignment Q ℝ}
    {x : TauCeti.Assignment Q ℝ} (hx : IsLinkSUE θ₁ θ₂ τ γ r s q costFn x)
    (d : EuclideanSpace ℝ (LinkIndex Q)) (ω : ℝ) (K : ℕ) :
    let F : EuclideanSpace ℝ (LinkIndex Q) → EuclideanSpace ℝ (LinkIndex Q) :=
      fun v ↦ assignmentEquivEuclidean
        (projectedCostMap (linkLoading θ₁ θ₂ τ γ r s q) costFn (assignmentEquivEuclidean.symm v))
    relativeResidualNorm F (assignmentEquivEuclidean x) = 0 ∧
      safeguardedAndersonStep F (assignmentEquivEuclidean x) d ω K =
        assignmentEquivEuclidean x := by
  intro F
  have hfp : F (assignmentEquivEuclidean x) = assignmentEquivEuclidean x := by
    dsimp only [F]
    rw [LinearEquiv.symm_apply_apply,
      (isLinkSUE_iff_fixedPt_projectedCostMap hq costFn x).mp hx]
  exact ⟨relativeResidualNorm_eq_zero_of_fixedPt hfp,
    safeguardedAndersonStep_eq_of_fixedPt hfp d ω K⟩

/-- If an Algorithm 2 trajectory `IsBcmSUETrajectory (linkLoading ...) costFn m ω y η` has its
history window at step `n` equal to a link-flow SUE `x`, then `y (n + 1) = x`, the Euclidean
`relativeResidualNorm` vanishes at `y (n + 1)`, and `safeguardedAndersonStep` preserves `x`. -/
theorem IsBcmSUETrajectory.eq_of_window_hit_isLinkSUE
    {θ₁ θ₂ τ γ : ℝ} {r s : ι → V} {q : ι → ℝ} (hq : ∀ w, 0 ≤ q w)
    {costFn : TauCeti.Assignment Q ℝ → TauCeti.Assignment Q ℝ}
    {m : ℕ} {ω : ℝ} {y : ℕ → TauCeti.Assignment Q ℝ} {η : ∀ n : ℕ, Fin (min n m) → ℝ}
    (hy : IsBcmSUETrajectory (linkLoading θ₁ θ₂ τ γ r s q) costFn m ω y η)
    {x : TauCeti.Assignment Q ℝ} (hx : IsLinkSUE θ₁ θ₂ τ γ r s q costFn x)
    {n : ℕ} (hwin : ∀ j : Fin (min n m + 1), bcmHistoryWindow y m n j = x)
    (d : EuclideanSpace ℝ (LinkIndex Q)) (K : ℕ) :
    let F : EuclideanSpace ℝ (LinkIndex Q) → EuclideanSpace ℝ (LinkIndex Q) :=
      fun v ↦ assignmentEquivEuclidean
        (projectedCostMap (linkLoading θ₁ θ₂ τ γ r s q) costFn (assignmentEquivEuclidean.symm v))
    y (n + 1) = x ∧
      relativeResidualNorm F (assignmentEquivEuclidean (y (n + 1))) = 0 ∧
      safeguardedAndersonStep F (assignmentEquivEuclidean (y (n + 1))) d ω K =
        assignmentEquivEuclidean x := by
  intro F
  have hfixed : projectedCostMap (linkLoading θ₁ θ₂ τ γ r s q) costFn x = x :=
    (isLinkSUE_iff_fixedPt_projectedCostMap hq costFn x).mp hx
  have hnext : y (n + 1) = x := by
    rw [(hy.2 n).2]
    exact bcmAndersonUpdate_eq_of_fixedPt hfixed hwin (η n) ω
  have hres := hx.relativeResidualNorm_eq_zero_and_safeguardedAndersonStep_eq hq d ω K
  refine ⟨hnext, ?_, ?_⟩
  · simpa [hnext] using hres.1
  · simpa [hnext] using hres.2

/-- At step `n = 0` of `IsBcmSUETrajectory (linkLoading ...) costFn m ω y η`, if `y 0` hits a
link-flow SUE `x`, then `y 1 = x`, `relativeResidualNorm` vanishes, and `safeguardedAndersonStep`
preserves `x`. -/
theorem IsBcmSUETrajectory.eq_of_init_hit_isLinkSUE
    {θ₁ θ₂ τ γ : ℝ} {r s : ι → V} {q : ι → ℝ} (hq : ∀ w, 0 ≤ q w)
    {costFn : TauCeti.Assignment Q ℝ → TauCeti.Assignment Q ℝ}
    {m : ℕ} {ω : ℝ} {y : ℕ → TauCeti.Assignment Q ℝ} {η : ∀ n : ℕ, Fin (min n m) → ℝ}
    (hy : IsBcmSUETrajectory (linkLoading θ₁ θ₂ τ γ r s q) costFn m ω y η)
    {x : TauCeti.Assignment Q ℝ} (hx : IsLinkSUE θ₁ θ₂ τ γ r s q costFn x)
    (h0 : y 0 = x) (d : EuclideanSpace ℝ (LinkIndex Q)) (K : ℕ) :
    let F : EuclideanSpace ℝ (LinkIndex Q) → EuclideanSpace ℝ (LinkIndex Q) :=
      fun v ↦ assignmentEquivEuclidean
        (projectedCostMap (linkLoading θ₁ θ₂ τ γ r s q) costFn (assignmentEquivEuclidean.symm v))
    y 1 = x ∧
      relativeResidualNorm F (assignmentEquivEuclidean (y 1)) = 0 ∧
      safeguardedAndersonStep F (assignmentEquivEuclidean (y 1)) d ω K =
        assignmentEquivEuclidean x := by
  refine hy.eq_of_window_hit_isLinkSUE hq hx (n := 0) (fun j ↦ ?_) d K
  have hj0 : 0 - min 0 m + j.1 = 0 := by have := j.2; omega
  rw [bcmHistoryWindow_apply, hj0, h0]

/-- For depth `m = 0` (MSA/Picard specialization), once `IsBcmSUETrajectory` hits a link-flow SUE
`x` at step `n`, every subsequent iterate `y k` (`n ≤ k`) remains at `x` with zero
`relativeResidualNorm` and fixed `safeguardedAndersonStep`. -/
theorem IsBcmSUETrajectory.eq_of_hit_depth_zero
    {θ₁ θ₂ τ γ : ℝ} {r s : ι → V} {q : ι → ℝ} (hq : ∀ w, 0 ≤ q w)
    {costFn : TauCeti.Assignment Q ℝ → TauCeti.Assignment Q ℝ}
    {ω : ℝ} {y : ℕ → TauCeti.Assignment Q ℝ} {η : ∀ n : ℕ, Fin (min n 0) → ℝ}
    (hy : IsBcmSUETrajectory (linkLoading θ₁ θ₂ τ γ r s q) costFn 0 ω y η)
    {x : TauCeti.Assignment Q ℝ} (hx : IsLinkSUE θ₁ θ₂ τ γ r s q costFn x)
    {n : ℕ} (hn : y n = x) (d : EuclideanSpace ℝ (LinkIndex Q)) (K : ℕ) :
    let F : EuclideanSpace ℝ (LinkIndex Q) → EuclideanSpace ℝ (LinkIndex Q) :=
      fun v ↦ assignmentEquivEuclidean
        (projectedCostMap (linkLoading θ₁ θ₂ τ γ r s q) costFn (assignmentEquivEuclidean.symm v))
    ∀ k, n ≤ k →
      y k = x ∧
        relativeResidualNorm F (assignmentEquivEuclidean (y k)) = 0 ∧
        safeguardedAndersonStep F (assignmentEquivEuclidean (y k)) d ω K =
          assignmentEquivEuclidean x := by
  intro F k hk
  have hyk : y k = x := by
    induction k, hk using Nat.le_induction with
    | base => exact hn
    | succ m hm ih =>
      refine (hy.eq_of_window_hit_isLinkSUE hq hx (n := m) (fun j ↦ ?_) d K).1
      have hjm : m - min m 0 + j.1 = m := by have := j.2; omega
      rw [bcmHistoryWindow_apply, hjm, ih]
  have hres := hx.relativeResidualNorm_eq_zero_and_safeguardedAndersonStep_eq hq d ω K
  refine ⟨hyk, ?_, ?_⟩
  · simpa [hyk] using hres.1
  · simpa [hyk] using hres.2

end ProjectedAndTrajectory

end EquilibriumEquivalence

/-! ### Choice set, cardinality monotonicity, and cost-based BCM containment -/

section ChoiceSetAndMonotonicity

variable {V : Type u} {Q : V → V → Type v} [Finite V] [∀ u v, Finite (Q u v)]

/-- Positive-weight BCM-LDT path choice set `{k ∈ K_w | 0 < π_k}` for OD pair `(r, s)` under
link costs `t`. -/
noncomputable def choiceSet (θ₁ θ₂ τ γ : ℝ) (t : TauCeti.Assignment Q ℝ) (r s : V) :
    Finset (TauCeti.SimplePath Q r s) := by
  classical
  exact (TauCeti.simplePathFinset Q r s).filter fun k ↦ 0 < pathWeight θ₁ θ₂ τ γ t k

theorem choiceSet_def (θ₁ θ₂ τ γ : ℝ) (t : TauCeti.Assignment Q ℝ) (r s : V) :
    choiceSet θ₁ θ₂ τ γ t r s =
      (by classical
        exact (TauCeti.simplePathFinset Q r s).filter fun k ↦ 0 < pathWeight θ₁ θ₂ τ γ t k) :=
  rfl

@[simp, grind =]
theorem mem_choiceSet_iff {θ₁ θ₂ τ γ : ℝ} {t : TauCeti.Assignment Q ℝ} {r s : V}
    {k : TauCeti.SimplePath Q r s} :
    k ∈ choiceSet θ₁ θ₂ τ γ t r s ↔ 0 < pathWeight θ₁ θ₂ τ γ t k := by
  classical
  rw [choiceSet_def, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun hk ↦ ⟨TauCeti.mem_simplePathFinset k, hk⟩⟩

/-- When `0 < θ₁` and `0 < θ₂`, `choiceSet` consists exactly of the simple paths satisfying
`pathCost t k < τ * shortestPathCost t r s` and `localDetouredness t k < γ`. -/
theorem mem_choiceSet_iff_bounds {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (τ γ : ℝ)
    (t : TauCeti.Assignment Q ℝ) {r s : V} (k : TauCeti.SimplePath Q r s) :
    k ∈ choiceSet θ₁ θ₂ τ γ t r s ↔
      pathCost t k < τ * TauCeti.shortestPathCost t r s ∧ localDetouredness t k < γ := by
  rw [mem_choiceSet_iff, pathWeight_pos_iff hθ₁ hθ₂]

/-- The choice set is nonempty if and only if `totalWeight` is strictly positive. -/
theorem choiceSet_nonempty_iff_totalWeight_pos (θ₁ θ₂ τ γ : ℝ) (t : TauCeti.Assignment Q ℝ)
    (r s : V) :
    (choiceSet θ₁ θ₂ τ γ t r s).Nonempty ↔ 0 < totalWeight θ₁ θ₂ τ γ t r s := by
  rw [Finset.Nonempty, totalWeight_pos_iff]
  simp only [mem_choiceSet_iff]

/-- Whenever `0 < totalWeight`, `choiceSet` equals the set of simple paths with strictly positive
choice probability `0 < choiceProb`. -/
theorem mem_choiceSet_iff_choiceProb_pos {θ₁ θ₂ τ γ : ℝ} {t : TauCeti.Assignment Q ℝ} {r s : V}
    (htot : 0 < totalWeight θ₁ θ₂ τ γ t r s) (k : TauCeti.SimplePath Q r s) :
    k ∈ choiceSet θ₁ θ₂ τ γ t r s ↔ 0 < choiceProb θ₁ θ₂ τ γ t k := by
  rw [mem_choiceSet_iff, choiceProb_pos_iff htot]

/-- Independence of `choiceSet` from the scaling parameters `θ₁, θ₂ > 0`. -/
theorem choiceSet_eq_choiceSet_of_pos {θ₁ θ₂ θ₁' θ₂' : ℝ}
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hθ₁' : 0 < θ₁') (hθ₂' : 0 < θ₂')
    (τ γ : ℝ) (t : TauCeti.Assignment Q ℝ) (r s : V) :
    choiceSet θ₁ θ₂ τ γ t r s = choiceSet θ₁' θ₂' τ γ t r s := by
  ext k
  rw [mem_choiceSet_iff_bounds hθ₁ hθ₂, mem_choiceSet_iff_bounds hθ₁' hθ₂']

/-- Inclusion monotonicity of `choiceSet` in the global cost bound `τ` whenever `0 ≤ θ₁` and
`0 ≤ TauCeti.shortestPathCost t r s`. -/
theorem choiceSet_mono_tau {θ₁ : ℝ} (hθ₁ : 0 ≤ θ₁) (θ₂ : ℝ) {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂)
    (γ : ℝ) {t : TauCeti.Assignment Q ℝ} {r s : V}
    (hd : 0 ≤ TauCeti.shortestPathCost t r s) :
    choiceSet θ₁ θ₂ τ₁ γ t r s ⊆ choiceSet θ₁ θ₂ τ₂ γ t r s := by
  intro k hk
  rw [mem_choiceSet_iff] at hk ⊢
  exact hk.trans_le (pathWeight_mono_tau hθ₁ θ₂ hτ γ hd k)

/-- Inclusion monotonicity of `choiceSet` in `τ` under nonnegative link costs `0 ≤ t` and
`0 ≤ θ₁`. -/
theorem choiceSet_mono_tau_of_nonneg {θ₁ : ℝ} (hθ₁ : 0 ≤ θ₁) (θ₂ : ℝ) {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂)
    (γ : ℝ) {t : TauCeti.Assignment Q ℝ} (ht : 0 ≤ t) (r s : V) :
    choiceSet θ₁ θ₂ τ₁ γ t r s ⊆ choiceSet θ₁ θ₂ τ₂ γ t r s :=
  choiceSet_mono_tau hθ₁ θ₂ hτ γ (TauCeti.shortestPathCost_nonneg ht r s)

/-- Inclusion monotonicity of `choiceSet` in the local detour threshold `γ` whenever `0 ≤ θ₂`. -/
theorem choiceSet_mono_gamma (θ₁ : ℝ) {θ₂ : ℝ} (hθ₂ : 0 ≤ θ₂) (τ : ℝ) {γ₁ γ₂ : ℝ}
    (hγ : γ₁ ≤ γ₂) (t : TauCeti.Assignment Q ℝ) (r s : V) :
    choiceSet θ₁ θ₂ τ γ₁ t r s ⊆ choiceSet θ₁ θ₂ τ γ₂ t r s := by
  intro k hk
  rw [mem_choiceSet_iff] at hk ⊢
  exact hk.trans_le (pathWeight_mono_gamma θ₁ hθ₂ τ hγ t k)

/-- Cardinality monotonicity of `choiceSet` in `τ`. -/
theorem choiceSet_card_mono_tau {θ₁ : ℝ} (hθ₁ : 0 ≤ θ₁) (θ₂ : ℝ) {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂)
    (γ : ℝ) {t : TauCeti.Assignment Q ℝ} {r s : V}
    (hd : 0 ≤ TauCeti.shortestPathCost t r s) :
    (choiceSet θ₁ θ₂ τ₁ γ t r s).card ≤ (choiceSet θ₁ θ₂ τ₂ γ t r s).card :=
  Finset.card_le_card (choiceSet_mono_tau hθ₁ θ₂ hτ γ hd)

/-- Cardinality monotonicity of `choiceSet` in `γ`. -/
theorem choiceSet_card_mono_gamma (θ₁ : ℝ) {θ₂ : ℝ} (hθ₂ : 0 ≤ θ₂) (τ : ℝ) {γ₁ γ₂ : ℝ}
    (hγ : γ₁ ≤ γ₂) (t : TauCeti.Assignment Q ℝ) (r s : V) :
    (choiceSet θ₁ θ₂ τ γ₁ t r s).card ≤ (choiceSet θ₁ θ₂ τ γ₂ t r s).card :=
  Finset.card_le_card (choiceSet_mono_gamma θ₁ hθ₂ τ hγ t r s)

/-- Total choice-set size `∑ w, |(choiceSet ... (r w) (s w))|` summed across all OD pairs
(`Section 4`, `Appendix B`). -/
noncomputable def totalChoiceSetSize {ι : Type*} [Fintype ι] (θ₁ θ₂ τ γ : ℝ)
    (t : TauCeti.Assignment Q ℝ) (r s : ι → V) : ℕ :=
  ∑ w, (choiceSet θ₁ θ₂ τ γ t (r w) (s w)).card

theorem totalChoiceSetSize_def {ι : Type*} [Fintype ι] (θ₁ θ₂ τ γ : ℝ)
    (t : TauCeti.Assignment Q ℝ) (r s : ι → V) :
    totalChoiceSetSize θ₁ θ₂ τ γ t r s = ∑ w, (choiceSet θ₁ θ₂ τ γ t (r w) (s w)).card := rfl

/-- Total choice-set size is monotone nondecreasing in `τ` under nonnegative link costs `0 ≤ t`
and `0 ≤ θ₁`. -/
theorem totalChoiceSetSize_mono_tau {ι : Type*} [Fintype ι] {θ₁ : ℝ} (hθ₁ : 0 ≤ θ₁) (θ₂ : ℝ)
    {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) (γ : ℝ) {t : TauCeti.Assignment Q ℝ} (ht : 0 ≤ t)
    (r s : ι → V) :
    totalChoiceSetSize θ₁ θ₂ τ₁ γ t r s ≤ totalChoiceSetSize θ₁ θ₂ τ₂ γ t r s := by
  rw [totalChoiceSetSize_def, totalChoiceSetSize_def]
  exact Finset.sum_le_sum fun w _ ↦
    choiceSet_card_mono_tau hθ₁ θ₂ hτ γ (TauCeti.shortestPathCost_nonneg ht (r w) (s w))

/-- Total choice-set size is monotone nondecreasing in `γ` when `0 ≤ θ₂`. -/
theorem totalChoiceSetSize_mono_gamma {ι : Type*} [Fintype ι] (θ₁ : ℝ) {θ₂ : ℝ} (hθ₂ : 0 ≤ θ₂)
    (τ : ℝ) {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂) (t : TauCeti.Assignment Q ℝ) (r s : ι → V) :
    totalChoiceSetSize θ₁ θ₂ τ γ₁ t r s ≤ totalChoiceSetSize θ₁ θ₂ τ γ₂ t r s := by
  rw [totalChoiceSetSize_def, totalChoiceSetSize_def]
  exact Finset.sum_le_sum fun w _ ↦ choiceSet_card_mono_gamma θ₁ hθ₂ τ hγ t (r w) (s w)

/-- Cost-based BCM choice set `{k ∈ K_w | C_k < τ d_w}` without the local detour threshold
(Appendix B.1, Table 2). -/
noncomputable def costBoundedChoiceSet (τ : ℝ) (t : TauCeti.Assignment Q ℝ) (r s : V) :
    Finset (TauCeti.SimplePath Q r s) := by
  classical
  exact (TauCeti.simplePathFinset Q r s).filter
    fun k ↦ pathCost t k < τ * TauCeti.shortestPathCost t r s

theorem costBoundedChoiceSet_def (τ : ℝ) (t : TauCeti.Assignment Q ℝ) (r s : V) :
    costBoundedChoiceSet τ t r s =
      (by classical
        exact (TauCeti.simplePathFinset Q r s).filter
          fun k ↦ pathCost t k < τ * TauCeti.shortestPathCost t r s) := rfl

@[simp, grind =]
theorem mem_costBoundedChoiceSet_iff {τ : ℝ} {t : TauCeti.Assignment Q ℝ} {r s : V}
    {k : TauCeti.SimplePath Q r s} :
    k ∈ costBoundedChoiceSet τ t r s ↔ pathCost t k < τ * TauCeti.shortestPathCost t r s := by
  classical
  rw [costBoundedChoiceSet_def, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun hk ↦ ⟨TauCeti.mem_simplePathFinset k, hk⟩⟩

/-- Every BCM-LDT choice set is contained in the cost-based BCM choice set when `0 < θ₁, 0 < θ₂`
(Appendix B.1). -/
theorem choiceSet_subset_costBoundedChoiceSet {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (τ γ : ℝ) (t : TauCeti.Assignment Q ℝ) (r s : V) :
    choiceSet θ₁ θ₂ τ γ t r s ⊆ costBoundedChoiceSet τ t r s := by
  intro k hk
  rw [mem_costBoundedChoiceSet_iff]
  exact ((mem_choiceSet_iff_bounds hθ₁ hθ₂ τ γ t k).mp hk).1

/-- BCM-LDT choice-set cardinality is at most the cost-based BCM choice-set cardinality when
`0 < θ₁, 0 < θ₂`. -/
theorem choiceSet_card_le_costBoundedChoiceSet_card {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (τ γ : ℝ) (t : TauCeti.Assignment Q ℝ) (r s : V) :
    (choiceSet θ₁ θ₂ τ γ t r s).card ≤ (costBoundedChoiceSet τ t r s).card :=
  Finset.card_le_card (choiceSet_subset_costBoundedChoiceSet hθ₁ hθ₂ τ γ t r s)

/-- Total BCM-LDT choice-set size across all OD pairs never exceeds the total cost-based BCM
choice-set size when `0 < θ₁, 0 < θ₂` (Appendix B.1 Table 2). -/
theorem totalChoiceSetSize_le_sum_costBoundedChoiceSet {ι : Type*} [Fintype ι] {θ₁ θ₂ : ℝ}
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (τ γ : ℝ) (t : TauCeti.Assignment Q ℝ) (r s : ι → V) :
    totalChoiceSetSize θ₁ θ₂ τ γ t r s ≤ ∑ w, (costBoundedChoiceSet τ t (r w) (s w)).card := by
  rw [totalChoiceSetSize_def]
  exact Finset.sum_le_sum fun w _ ↦
    choiceSet_card_le_costBoundedChoiceSet_card hθ₁ hθ₂ τ γ t (r w) (s w)

/-- Paths in the cost-based BCM choice set excluded by BCM-LDT are precisely those with
`localDetouredness t k ≥ γ`. -/
theorem mem_costBoundedChoiceSet_sdiff_choiceSet_iff {r s : V}
    [DecidableEq (TauCeti.SimplePath Q r s)] {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (τ γ : ℝ) (t : TauCeti.Assignment Q ℝ) (k : TauCeti.SimplePath Q r s) :
    k ∈ costBoundedChoiceSet τ t r s \ choiceSet θ₁ θ₂ τ γ t r s ↔
      pathCost t k < τ * TauCeti.shortestPathCost t r s ∧ γ ≤ localDetouredness t k := by
  rw [Finset.mem_sdiff, mem_costBoundedChoiceSet_iff, mem_choiceSet_iff_bounds hθ₁ hθ₂]
  constructor
  · rintro ⟨hc, hnot⟩
    refine ⟨hc, not_lt.mp fun hlt ↦ hnot ⟨hc, hlt⟩⟩
  · rintro ⟨hc, hge⟩
    exact ⟨hc, fun ⟨_, hlt⟩ ↦ not_lt_of_ge hge hlt⟩

/-- At any path-flow SUE `h` with `0 < θ₁`, `0 < θ₂`, and nonnegative equilibrium link costs
`0 ≤ costFn (Δ h)`, the tail share `S(rho)` vanishes for every `rho ≥ τ` (Appendix B.1). -/
theorem IsPathSUE.tailShare_eq_zero_of_ge_tau {ι : Type*} [Fintype ι] {θ₁ θ₂ τ γ rho : ℝ}
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hrho : τ ≤ rho) {r s : ι → V} (q : ι → ℝ)
    {costFn : TauCeti.Assignment Q ℝ → TauCeti.Assignment Q ℝ}
    {h : ∀ w, TauCeti.SimplePath Q (r w) (s w) → ℝ}
    (hh : IsPathSUE θ₁ θ₂ τ γ r s q costFn h)
    (ht : 0 ≤ costFn (TauCeti.totalArcFlow (TauCeti.pathFlowToArc h))) :
    tailShare r s q (costFn (TauCeti.totalArcFlow (TauCeti.pathFlowToArc h))) h rho = 0 := by
  refine _root_.Papers.arxiv_2610_29151.tailShare_eq_zero_of_ge_tau q ht hrho fun w k hk ↦ ?_
  rw [hh.apply w k, choiceProb_def]
  have hw0 : pathWeight θ₁ θ₂ τ γ
      (costFn (TauCeti.totalArcFlow (TauCeti.pathFlowToArc h))) k = 0 :=
    (pathWeight_eq_zero_iff hθ₁ hθ₂ τ γ _ k).mpr (Or.inl hk)
  rw [hw0, zero_div, mul_zero]

end ChoiceSetAndMonotonicity

/-! ### Footnote 1: simple-path infimum and simplicity of shortest walks -/

section FootnoteOne

variable {V : Type u} {Q : V → V → Type v}

private lemma walkCost_nonneg_local {t : TauCeti.Assignment Q ℝ} (ht : 0 ≤ t) {r s : V}
    (p : TauCeti.ArrowWalk Q r s) : 0 ≤ TauCeti.walkCost t p := by
  induction p with
  | nil => rw [TauCeti.walkCost_nil]
  | cons p e ih => rw [TauCeti.walkCost_cons]; exact add_nonneg ih (ht _ _ e)

private lemma walkCost_pos_of_pos_of_length_pos {t : TauCeti.Assignment Q ℝ}
    (ht : ∀ u v (e : Q u v), 0 < t e) {r s : V} {p : TauCeti.ArrowWalk Q r s}
    (hlen : 0 < p.length) : 0 < TauCeti.walkCost t p := by
  cases p with
  | nil => simp at hlen
  | cons p e =>
    rw [TauCeti.walkCost_cons]
    exact add_pos_of_nonneg_of_pos
      (walkCost_nonneg_local (fun u v e' ↦ (ht u v e').le) p) (ht _ _ e)

private lemma exists_cycle_split_of_not_nodup {u v : V} (p : TauCeti.ArrowWalk Q u v)
    (hnd : ¬ p.vertices.Nodup) :
    ∃ (w : V) (p₁ : TauCeti.ArrowWalk Q u w) (q : TauCeti.ArrowWalk Q w w)
      (p₂ : TauCeti.ArrowWalk Q w v),
      p = (p₁.comp q).comp p₂ ∧ 0 < q.length := by
  let _ : Quiver V := ⟨Q⟩
  rw [List.nodup_iff_injective_get] at hnd
  simp only [Function.Injective, not_forall] at hnd
  rcases hnd with ⟨i₀, j₀, hij_eq, hij_ne⟩
  obtain ⟨i, j, hi, hj, hij, hveq⟩ :
      ∃ (i j : ℕ) (_ : i < p.vertices.length) (_ : j < p.vertices.length),
        i < j ∧ p.vertices[i] = p.vertices[j] :=
    (Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij_ne)).elim
      (fun h ↦ ⟨i₀.1, j₀.1, i₀.2, j₀.2, h, hij_eq⟩)
      (fun h ↦ ⟨j₀.1, i₀.1, j₀.2, i₀.2, h, hij_eq.symm⟩)
  obtain ⟨w, p_j, p₂, hp_split, hp_j_len, hw⟩ :=
    Quiver.Path.exists_eq_comp_and_length_eq_of_lt_length p j hj
  have hi_pj : i < p_j.vertices.length := by
    rw [Quiver.Path.vertices_length, hp_j_len]
    omega
  obtain ⟨w', p₁, q, hpj_split, hp₁_len, hw'⟩ :=
    Quiver.Path.exists_eq_comp_and_length_eq_of_lt_length p_j i hi_pj
  have hi_dl : i < p_j.vertices.dropLast.length := by
    rw [List.length_dropLast, Quiver.Path.vertices_length, hp_j_len]
    exact hij
  have hvi : p.vertices[i] = p_j.vertices[i] := by
    have hcomp_v : p.vertices = p_j.vertices.dropLast ++ p₂.vertices := by
      rw [hp_split]; exact Quiver.Path.vertices_comp p_j p₂
    calc p.vertices[i]
        = (p_j.vertices.dropLast ++ p₂.vertices)[i]'(hcomp_v ▸ hi) := by congr 1
      _ = p_j.vertices[i] := by
          rw [List.getElem_append_left hi_dl, List.getElem_dropLast hi_dl]
  obtain rfl : w' = w := by rw [hw', ← hvi, hveq, ← hw]
  refine ⟨w', p₁, q, p₂, by rw [hp_split, hpj_split], ?_⟩
  have hlen : p_j.length = p₁.length + q.length := by
    rw [hpj_split]; exact Quiver.Path.length_comp p₁ q
  dsimp only [TauCeti.ArrowWalk.length]
  omega

/-- Footnote 1 (`bcmldt.tex`, line 67): under strictly positive link costs `∀ u v e, 0 < t e`, any
walk `p` minimizing `walkCost t` among all directed walks from `i` to `j` is necessarily a simple
path (`p.IsPath`). -/
theorem isPath_of_walkCost_le {t : TauCeti.Assignment Q ℝ} (ht : ∀ u v (e : Q u v), 0 < t e)
    {i j : V} {p : TauCeti.ArrowWalk Q i j}
    (hmin : ∀ q : TauCeti.ArrowWalk Q i j, TauCeti.walkCost t p ≤ TauCeti.walkCost t q) :
    p.IsPath := by
  by_contra hnot
  rw [TauCeti.ArrowWalk.isPath_def] at hnot
  obtain ⟨w, p₁, q, p₂, hp_eq, hq_pos⟩ := exists_cycle_split_of_not_nodup p hnot
  have hq_wt : 0 < TauCeti.walkCost t q := walkCost_pos_of_pos_of_length_pos ht hq_pos
  have hle := hmin (p₁.comp p₂)
  rw [hp_eq, TauCeti.walkCost_comp, TauCeti.walkCost_comp, TauCeti.walkCost_comp] at hle
  linarith

section FiniteFootnoteOne

variable [Finite V] [∀ u v, Finite (Q u v)]

/-- Footnote 1 (`bcmldt.tex`, line 67): under nonnegative link costs `0 ≤ t`, the extended
shortest-path completion `TauCeti.shortestPathCompletion t i j` over all walks equals the infimum of
`pathCost t k` over all simple directed paths `k : TauCeti.SimplePath Q i j` in `WithTop ℝ`. -/
theorem simplePathFinset_inf_pathCost_eq_shortestPathCompletion {t : TauCeti.Assignment Q ℝ}
    (ht : 0 ≤ t) (i j : V) :
    (TauCeti.simplePathFinset Q i j).inf
        (fun k : TauCeti.SimplePath Q i j ↦ ((pathCost t k : ℝ) : WithTop ℝ)) =
      TauCeti.shortestPathCompletion t i j := by
  refine le_antisymm ?_ (Finset.le_inf fun k _ ↦ by
    rw [pathCost_eq]
    exact TauCeti.shortestPathCompletion_le_walkCost ht k.1)
  by_cases hreach : Nonempty (TauCeti.ArrowWalk Q i j)
  · obtain ⟨k, hk⟩ := TauCeti.exists_simplePath_walkCost_eq_shortestPathCompletion ht hreach
    rw [← hk, ← pathCost_eq t k]
    exact Finset.inf_le (TauCeti.mem_simplePathFinset k)
  · have htop : TauCeti.shortestPathCompletion t i j = ⊤ :=
      not_ne_iff.mp fun hne ↦ hreach ((TauCeti.shortestPathCompletion_ne_top_iff ht).mp hne)
    rw [htop]
    exact le_top

/-- Under nonnegative link costs `0 ≤ t`, whenever `j` is reachable from `i`,
`TauCeti.shortestPathCost t i j` is the least `pathCost t k` among simple paths `k`. -/
theorem isLeast_pathCost_simplePath {t : TauCeti.Assignment Q ℝ} (ht : 0 ≤ t) {i j : V}
    (hreach : Nonempty (TauCeti.ArrowWalk Q i j)) :
    IsLeast (Set.range fun k : TauCeti.SimplePath Q i j ↦ pathCost t k)
      (TauCeti.shortestPathCost t i j) := by
  obtain ⟨k₀, hk₀⟩ := TauCeti.exists_simplePath_walkCost_eq_shortestPathCompletion ht hreach
  have hcoe : ((TauCeti.shortestPathCost t i j : ℝ) : WithTop ℝ) =
      TauCeti.shortestPathCompletion t i j :=
    TauCeti.coe_shortestPathCost_of_nonempty ht hreach
  have hk₀_eq : pathCost t k₀ = TauCeti.shortestPathCost t i j := by
    rw [pathCost_eq]
    exact WithTop.coe_injective (hk₀.trans hcoe.symm)
  refine ⟨⟨k₀, hk₀_eq⟩, ?_⟩
  rintro _ ⟨k, rfl⟩
  dsimp only
  rw [pathCost_eq]
  exact TauCeti.shortestPathCost_le_walkCost ht (fun _ _ e ↦ ⟨(TauCeti.ArrowWalk.nil _).cons e⟩)
    (fun _ _ e ↦ TauCeti.shortestPathCost_le_arrow ht e) k.1

/-- Footnote 1 (`bcmldt.tex`, line 67): under strictly positive link costs `∀ u v e, 0 < t e`, every
walk `p` attaining `TauCeti.shortestPathCost t i j` is necessarily a simple path (`p.IsPath`). -/
theorem isPath_of_walkCost_eq_shortestPathCost {t : TauCeti.Assignment Q ℝ}
    (ht : ∀ u v (e : Q u v), 0 < t e) {i j : V} {p : TauCeti.ArrowWalk Q i j}
    (hp : TauCeti.walkCost t p = TauCeti.shortestPathCost t i j) : p.IsPath := by
  have ht0 : 0 ≤ t := fun u v e ↦ (ht u v e).le
  refine isPath_of_walkCost_le ht fun q ↦ ?_
  rw [hp]
  exact TauCeti.shortestPathCost_le_walkCost ht0 (fun _ _ e ↦ ⟨(TauCeti.ArrowWalk.nil _).cons e⟩)
    (fun _ _ e ↦ TauCeti.shortestPathCost_le_arrow ht0 e) q

/-- Extended-real `WithTop ℝ` counterpart: under strictly positive link costs, any walk attaining
`TauCeti.shortestPathCompletion t i j` is a simple path. -/
theorem isPath_of_coe_walkCost_eq_shortestPathCompletion {t : TauCeti.Assignment Q ℝ}
    (ht : ∀ u v (e : Q u v), 0 < t e) {i j : V} {p : TauCeti.ArrowWalk Q i j}
    (hp : ((TauCeti.walkCost t p : ℝ) : WithTop ℝ) = TauCeti.shortestPathCompletion t i j) :
    p.IsPath := by
  have ht0 : 0 ≤ t := fun u v e ↦ (ht u v e).le
  have hcoe := TauCeti.coe_shortestPathCost_of_nonempty ht0 ⟨p⟩
  exact isPath_of_walkCost_eq_shortestPathCost ht (WithTop.coe_injective (hp.trans hcoe.symm))

end FiniteFootnoteOne

end FootnoteOne

/-! ### Section 4 OD-restricted subquiver simple-path equivalence -/

section ODSubquiverBridge

namespace odSubquiver

variable {V : Type u} {Q : V → V → Type v} {odNodes : Set V} {r s : V}

/-- Lifting walks from `odSubquiver Q odNodes r s` to `Q` is injective. -/
theorem walkLift_injective {a b : V} :
    Function.Injective (walkLift (Q := Q) (odNodes := odNodes) (r := r) (s := s)
      (a := a) (b := b)) := by
  intro p₁
  induction p₁ with
  | nil =>
    intro p₂ h
    cases p₂ with
    | nil => rfl
    | cons p₂' e₂ => simp at h
  | @cons w₁ b' p₁ e₁ ih =>
    change TauCeti.ArrowWalk (odSubquiver Q odNodes r s) a w₁ at p₁
    change odSubquiver Q odNodes r s w₁ b' at e₁
    intro p₂ h
    cases p₂ with
    | nil => simp at h
    | @cons w₂ _ p₂ e₂ =>
      change TauCeti.ArrowWalk (odSubquiver Q odNodes r s) a w₂ at p₂
      change odSubquiver Q odNodes r s w₂ b' at e₂
      change (walkLift p₁).cons e₁.hom = (walkLift p₂).cons e₂.hom at h
      have hw : w₁ = w₂ :=
        @Quiver.Path.obj_eq_of_cons_eq_cons V ⟨Q⟩ a w₁ w₂ b'
          (walkLift p₁) (walkLift p₂) e₁.hom e₂.hom h
      subst hw
      have hp : walkLift p₁ = walkLift p₂ := eq_of_heq
        (@Quiver.Path.heq_of_cons_eq_cons V ⟨Q⟩ a w₁ w₁ b'
          (walkLift p₁) (walkLift p₂) e₁.hom e₂.hom h)
      have he : e₁.hom = e₂.hom := eq_of_heq
        (@Quiver.Path.hom_heq_of_cons_eq_cons V ⟨Q⟩ a w₁ w₁ b'
          (walkLift p₁) (walkLift p₂) e₁.hom e₂.hom h)
      rw [ih hp, ext he]

/-- Along any simple path `k : SimplePath Q r s` visiting no `odNodes` at interior vertices, every
traversed arrow satisfies the `odSubquiver` endpoint conditions. -/
theorem mem_arrows_spec_of_isPath {k : TauCeti.SimplePath Q r s}
    (hk : ∀ v ∈ k.1.vertices, v ≠ r → v ≠ s → v ∉ odNodes)
    {u v : V} {e : Q u v} (he : ⟨u, v, e⟩ ∈ k.1.arrows) :
    (u ∈ odNodes → u = r) ∧ (v ∈ odNodes → v = s) := by
  have hu_mem : u ∈ k.1.vertices := TauCeti.ArrowWalk.source_mem_vertices_of_mem_arrows k.1 he
  have hv_tail : v ∈ k.1.vertices.tail := by
    rw [← TauCeti.ArrowWalk.map_target_arrows k.1]
    exact List.mem_map_of_mem (f := fun a : Σ x y, Q x y ↦ a.2.1) he
  have hv_mem : v ∈ k.1.vertices := by
    rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows k.1]
    exact List.mem_cons_of_mem _ (by rwa [TauCeti.ArrowWalk.map_target_arrows k.1])
  have hu_ne : u ≠ s := k.2.source_ne_target_of_mem_arrows he
  have hv_ne : v ≠ r := by
    intro hvr
    subst hvr
    have hnd := (TauCeti.ArrowWalk.isPath_def k.1).mp k.2
    rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows k.1,
      TauCeti.ArrowWalk.map_target_arrows k.1, List.nodup_cons] at hnd
    exact hnd.1 hv_tail
  refine ⟨fun hu_od ↦ ?_, fun hv_od ↦ ?_⟩
  · by_contra hur
    exact hk u hu_mem hur hu_ne hu_od
  · by_contra hvs
    exact hk v hv_mem hv_ne hvs hv_od

/-- Restrict a directed walk in `Q` to `odSubquiver Q odNodes r s` when all traversed arrows
satisfy the `odSubquiver` endpoint conditions. -/
def walkRestrict {a : V} :
    ∀ {b : V} (p : TauCeti.ArrowWalk Q a b),
      (∀ ⦃u v : V⦄ (e : Q u v), ⟨u, v, e⟩ ∈ TauCeti.ArrowWalk.arrows p →
        (u ∈ odNodes → u = r) ∧ (v ∈ odNodes → v = s)) →
      TauCeti.ArrowWalk (odSubquiver Q odNodes r s) a b
  | _, @Quiver.Path.nil _ .(_) _, _ => TauCeti.ArrowWalk.nil a
  | _, @Quiver.Path.cons _ .(_) _ w c p e, h =>
    have hp : ∀ ⦃u v : V⦄ (e' : Q u v), ⟨u, v, e'⟩ ∈ TauCeti.ArrowWalk.arrows p →
        (u ∈ odNodes → u = r) ∧ (v ∈ odNodes → v = s) :=
      fun u v e' he' ↦ h e' (by
        change ⟨u, v, e'⟩ ∈ (TauCeti.ArrowWalk.cons p e).arrows
        rw [TauCeti.ArrowWalk.arrows_cons]
        exact List.mem_append_left _ he')
    have he : (w ∈ odNodes → w = r) ∧ (c ∈ odNodes → c = s) :=
      h e (by
        change ⟨w, c, e⟩ ∈ (TauCeti.ArrowWalk.cons p e).arrows
        rw [TauCeti.ArrowWalk.arrows_cons]
        exact List.mem_append_right _ (List.mem_singleton_self _))
    (walkRestrict p hp).cons (mkHom e he.1 he.2)

/-- Lifting the restricted walk `walkRestrict p hp` back to `Q` recovers `p`. -/
theorem walkLift_walkRestrict {a b : V} (p : TauCeti.ArrowWalk Q a b)
    (hp : ∀ ⦃u v : V⦄ (e : Q u v), ⟨u, v, e⟩ ∈ TauCeti.ArrowWalk.arrows p →
      (u ∈ odNodes → u = r) ∧ (v ∈ odNodes → v = s)) :
    walkLift (odNodes := odNodes) (r := r) (s := s) (walkRestrict p hp) = p := by
  induction p with
  | nil => rfl
  | @cons w b' p e ih =>
    change TauCeti.ArrowWalk Q a w at p
    change Q w b' at e
    dsimp [walkRestrict]
    rw [ih]

/-- Section 4 OD-node restriction bijection (`bcmldt.tex`, line 190): simple paths from `r` to `s`
in `odSubquiver Q odNodes r s` are in canonical bijection with simple paths in `Q` from `r` to `s`
that visit no `odNodes` at interior vertices. -/
def simplePathODEquiv (Q : V → V → Type v) (odNodes : Set V) (r s : V) :
    TauCeti.SimplePath (odSubquiver Q odNodes r s) r s ≃
      {k : TauCeti.SimplePath Q r s // ∀ v ∈ k.1.vertices, v ≠ r → v ≠ s → v ∉ odNodes} where
  toFun k' :=
    ⟨⟨walkLift k'.1, (isPath_walkLift_iff k'.1).mpr k'.2⟩,
      fun v hv hvr hvs ↦ mem_vertices_notMem_odNodes k'.1 (vertices_walkLift k'.1 ▸ hv) hvr hvs⟩
  invFun k :=
    let hp : ∀ ⦃u v : V⦄ (e : Q u v), ⟨u, v, e⟩ ∈ TauCeti.ArrowWalk.arrows k.1.1 →
        (u ∈ odNodes → u = r) ∧ (v ∈ odNodes → v = s) :=
      fun _ _ _ he ↦ mem_arrows_spec_of_isPath k.2 he
    let p' := walkRestrict k.1.1 hp
    have hlift : walkLift p' = k.1.1 := walkLift_walkRestrict k.1.1 hp
    ⟨p', (isPath_walkLift_iff p').mp (hlift ▸ k.1.2)⟩
  left_inv k' := by
    apply Subtype.ext
    apply walkLift_injective
    exact walkLift_walkRestrict _ _
  right_inv k := by
    apply Subtype.ext
    apply Subtype.ext
    exact walkLift_walkRestrict _ _

@[simp, grind =]
theorem simplePathODEquiv_apply_val (Q : V → V → Type v) (odNodes : Set V) (r s : V)
    (k' : TauCeti.SimplePath (odSubquiver Q odNodes r s) r s) :
    (simplePathODEquiv Q odNodes r s k').1.1 = walkLift k'.1 := rfl

@[simp, grind =]
theorem simplePathODEquiv_symm_walkLift (Q : V → V → Type v) (odNodes : Set V) (r s : V)
    (k : {k : TauCeti.SimplePath Q r s // ∀ v ∈ k.1.vertices, v ≠ r → v ≠ s → v ∉ odNodes}) :
    walkLift ((simplePathODEquiv Q odNodes r s).symm k).1 = k.1.1 :=
  walkLift_walkRestrict _ _

/-- `simplePathODEquiv` preserves path costs between `costRestrict odNodes r s t` and `t`. -/
theorem pathCost_costRestrict_eq (t : TauCeti.Assignment Q ℝ)
    (k' : TauCeti.SimplePath (odSubquiver Q odNodes r s) r s) :
    pathCost (costRestrict odNodes r s t) k' =
      pathCost t (simplePathODEquiv Q odNodes r s k').1 := by
  rw [pathCost_eq, pathCost_eq, walkCost_costRestrict, simplePathODEquiv_apply_val]

/-- The inverse of `simplePathODEquiv` preserves path costs from `t` to `costRestrict`. -/
theorem pathCost_simplePathODEquiv_symm (t : TauCeti.Assignment Q ℝ)
    (k : {k : TauCeti.SimplePath Q r s // ∀ v ∈ k.1.vertices, v ≠ r → v ≠ s → v ∉ odNodes}) :
    pathCost (costRestrict odNodes r s t) ((simplePathODEquiv Q odNodes r s).symm k) =
      pathCost t k.1 := by
  rw [pathCost_costRestrict_eq]
  simp only [Equiv.apply_symm_apply]

/-- Under `0 ≤ t`, whenever `s` is reachable from `r` in `odSubquiver Q odNodes r s`,
`shortestPathCost (costRestrict odNodes r s t) r s` is the exact minimum of `pathCost t k` over
all simple paths `k : TauCeti.SimplePath Q r s` visiting no `odNodes` at interior vertices. -/
theorem isLeast_shortestPathCost_costRestrict [Finite V] [∀ u v, Finite (Q u v)]
    {t : TauCeti.Assignment Q ℝ} (ht : 0 ≤ t)
    (hreach : Nonempty (TauCeti.ArrowWalk (odSubquiver Q odNodes r s) r s)) :
    IsLeast
      {c : ℝ | ∃ k : TauCeti.SimplePath Q r s,
        (∀ v ∈ k.1.vertices, v ≠ r → v ≠ s → v ∉ odNodes) ∧ pathCost t k = c}
      (TauCeti.shortestPathCost (costRestrict odNodes r s t) r s) := by
  have htres : 0 ≤ costRestrict odNodes r s t := fun u v e ↦ ht u v e.hom
  obtain ⟨⟨k₀', hk₀'⟩, hleast'⟩ := isLeast_pathCost_simplePath htres hreach
  dsimp only at hk₀'
  let e := simplePathODEquiv Q odNodes r s
  refine ⟨⟨(e k₀').1, (e k₀').2, ?_⟩, ?_⟩
  · rw [← pathCost_costRestrict_eq, hk₀']
  · rintro c ⟨k, hk, rfl⟩
    have hmem : pathCost (costRestrict odNodes r s t) (e.symm ⟨k, hk⟩) ∈
        Set.range fun k' : TauCeti.SimplePath (odSubquiver Q odNodes r s) r s ↦
          pathCost (costRestrict odNodes r s t) k' :=
      ⟨e.symm ⟨k, hk⟩, rfl⟩
    simpa [e] using hleast' hmem

/-- Whenever a shortest simple path from `r` to `s` in `Q` visits no `odNodes` at interior
vertices, the OD-restricted shortest-path cost equals the ambient `shortestPathCost t r s`. -/
theorem shortestPathCost_costRestrict_eq_of_exists_shortestPath [Finite V] [∀ u v, Finite (Q u v)]
    {t : TauCeti.Assignment Q ℝ} (ht : 0 ≤ t) (k : TauCeti.SimplePath Q r s)
    (hmin : pathCost t k = TauCeti.shortestPathCost t r s)
    (hk : ∀ v ∈ k.1.vertices, v ≠ r → v ≠ s → v ∉ odNodes) :
    TauCeti.shortestPathCost (costRestrict odNodes r s t) r s = TauCeti.shortestPathCost t r s := by
  let k' := (simplePathODEquiv Q odNodes r s).symm ⟨k, hk⟩
  have htres : 0 ≤ costRestrict odNodes r s t := fun u v e ↦ ht u v e.hom
  have hle1 : TauCeti.shortestPathCost t r s ≤
      TauCeti.shortestPathCost (costRestrict odNodes r s t) r s :=
    shortestPathCost_le_costRestrict ht ⟨k'.1⟩
  have hle2 : TauCeti.shortestPathCost (costRestrict odNodes r s t) r s ≤
      pathCost (costRestrict odNodes r s t) k' := by
    rw [pathCost_eq]
    exact TauCeti.shortestPathCost_le_walkCost htres
      (fun _ _ e ↦ ⟨(TauCeti.ArrowWalk.nil _).cons e⟩)
      (fun _ _ e ↦ TauCeti.shortestPathCost_le_arrow htres e) k'.1
  have hcost : pathCost (costRestrict odNodes r s t) k' = TauCeti.shortestPathCost t r s := by
    rw [pathCost_simplePathODEquiv_symm, hmin]
  exact le_antisymm (hle2.trans_eq hcost) hle1

/-- When `odNodes ⊆ {r, s}` and `s` is reachable from `r` in `Q`, the OD-restricted shortest-path
cost equals `TauCeti.shortestPathCost t r s`. -/
theorem shortestPathCost_costRestrict_eq_of_subset [Finite V] [∀ u v, Finite (Q u v)]
    {t : TauCeti.Assignment Q ℝ} (ht : 0 ≤ t) (hod : odNodes ⊆ {r, s})
    (hreach : Nonempty (TauCeti.ArrowWalk Q r s)) :
    TauCeti.shortestPathCost (costRestrict odNodes r s t) r s = TauCeti.shortestPathCost t r s := by
  obtain ⟨k, hk⟩ := TauCeti.exists_simplePath_walkCost_eq_shortestPathCompletion ht hreach
  have hcoe := TauCeti.coe_shortestPathCost_of_nonempty ht hreach
  have hmin : pathCost t k = TauCeti.shortestPathCost t r s := by
    rw [pathCost_eq]
    exact WithTop.coe_injective (hk.trans hcoe.symm)
  refine shortestPathCost_costRestrict_eq_of_exists_shortestPath ht k hmin fun v _ hvr hvs hv ↦ ?_
  rcases hod hv with rfl | rfl <;> contradiction

end odSubquiver

end ODSubquiverBridge

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

private def eqTwoLinkCost (x : TauCeti.Assignment TwoLinkHom ℝ) : TauCeti.Assignment TwoLinkHom ℝ :=
  fun _ _ e ↦ 1 + x e

private lemma eqTwoLink_shortestPathCost :
    TauCeti.shortestPathCost (eqTwoLinkCost (fun _ _ _ ↦ (1 : ℝ))) (0 : Fin 2) 1 = 2 := by
  have ht : 0 ≤ eqTwoLinkCost (fun _ _ _ ↦ (1 : ℝ)) := fun u v e ↦ by
    dsimp [eqTwoLinkCost]; norm_num
  have hle : TauCeti.shortestPathCost (eqTwoLinkCost (fun _ _ _ ↦ (1 : ℝ))) 0 1 ≤ 2 := by
    have h1 := TauCeti.shortestPathCost_le_arrow ht twoLink0
    dsimp [eqTwoLinkCost] at h1
    linarith
  have hge : 2 ≤ TauCeti.shortestPathCost (eqTwoLinkCost (fun _ _ _ ↦ (1 : ℝ))) 0 1 := by
    obtain ⟨k, hk⟩ := TauCeti.exists_simplePath_walkCost_eq_shortestPathCompletion ht
      ⟨(TauCeti.ArrowWalk.nil 0).cons twoLink0⟩
    have hcoe := TauCeti.coe_shortestPathCost_of_nonempty ht
      ⟨(TauCeti.ArrowWalk.nil 0).cons twoLink0⟩
    have heq : TauCeti.walkCost (eqTwoLinkCost (fun _ _ _ ↦ (1 : ℝ))) k.1 =
        TauCeti.shortestPathCost (eqTwoLinkCost (fun _ _ _ ↦ (1 : ℝ))) 0 1 :=
      WithTop.coe_injective (hk.trans hcoe.symm)
    rw [← heq]
    rcases k with ⟨p, hp⟩
    cases p with
    | @cons w _ q e =>
      have hw0 : w = 0 := by
        fin_cases w
        · rfl
        · exact False.elim (by cases e)
      subst hw0
      rw [TauCeti.walkCost_cons]
      have hq0 : 0 ≤ TauCeti.walkCost (eqTwoLinkCost (fun _ _ _ ↦ (1 : ℝ))) q :=
        walkCost_nonneg_local ht q
      have he2 : eqTwoLinkCost (fun _ _ _ ↦ (1 : ℝ)) e = 2 := by
        dsimp [eqTwoLinkCost]; norm_num
      linarith
  exact le_antisymm hle hge

private lemma twoLink_simplePath_mem_cases (k : TauCeti.SimplePath TwoLinkHom 0 1) :
    k = TauCeti.SimplePath.single twoLink0 Fin.zero_ne_one ∨
      k = TauCeti.SimplePath.single twoLink1 Fin.zero_ne_one := by
  rcases k with ⟨p, hp⟩
  cases p with
  | @cons w _ q e =>
    have hw0 : w = 0 := by
      fin_cases w
      · rfl
      · exact False.elim (by cases e)
    subst hw0
    have hqnil : (⟨q, hp.of_cons⟩ : TauCeti.SimplePath TwoLinkHom 0 0) =
        TauCeti.SimplePath.nil 0 := TauCeti.SimplePath.eq_nil _
    have hq_val : q = TauCeti.ArrowWalk.nil 0 := congrArg Subtype.val hqnil
    subst hq_val
    have he : e = twoLink0 ∨ e = twoLink1 :=
      match (e : Fin 2) with
      | ⟨0, _⟩ => Or.inl rfl
      | ⟨1, _⟩ => Or.inr rfl
    rcases he with rfl | rfl
    · left; exact Subtype.ext rfl
    · right; exact Subtype.ext rfl

private lemma twoLink_single_ne :
    TauCeti.SimplePath.single twoLink0 Fin.zero_ne_one ≠
      TauCeti.SimplePath.single twoLink1 Fin.zero_ne_one := by
  intro h
  have hval := congrArg Subtype.val h
  change (TauCeti.ArrowWalk.nil (0 : Fin 2)).cons twoLink0 =
      (TauCeti.ArrowWalk.nil (0 : Fin 2)).cons twoLink1 at hval
  have he := eq_of_heq (@Quiver.Path.hom_heq_of_cons_eq_cons (Fin 2) ⟨TwoLinkHom⟩ 0 0 0 1
    (TauCeti.ArrowWalk.nil 0) (TauCeti.ArrowWalk.nil 0) twoLink0 twoLink1 hval)
  exact twoLink0_ne_twoLink1 he

private lemma twoLink_pathCost_single (e : TwoLinkHom 0 1) :
    pathCost (eqTwoLinkCost (fun _ _ _ ↦ (1 : ℝ)))
        (TauCeti.SimplePath.single e Fin.zero_ne_one) = 2 := by
  rw [pathCost_eq, TauCeti.SimplePath.single_val, TauCeti.walkCost_cons, TauCeti.walkCost_nil]
  dsimp [eqTwoLinkCost]
  norm_num

private lemma twoLink_localDetouredness_single (e : TwoLinkHom 0 1) :
    localDetouredness (eqTwoLinkCost (fun _ _ _ ↦ (1 : ℝ)))
        (TauCeti.SimplePath.single e Fin.zero_ne_one) = 0 :=
  localDetouredness_eq_zero_of_eq_shortestPathCost
    (fun _ _ _ ↦ by dsimp [eqTwoLinkCost]; norm_num)
    (TauCeti.SimplePath.single e Fin.zero_ne_one)
    ((twoLink_pathCost_single e).trans eqTwoLink_shortestPathCost.symm)

private lemma twoLink_choiceProb_eq_half (k : TauCeti.SimplePath TwoLinkHom 0 1) :
    choiceProb 1 1 2 1 (eqTwoLinkCost (fun _ _ _ ↦ (1 : ℝ))) k = 1 / 2 := by
  have hwt_single : ∀ e : TwoLinkHom 0 1,
      pathWeight 1 1 2 1 (eqTwoLinkCost (fun _ _ _ ↦ (1 : ℝ)))
        (TauCeti.SimplePath.single e Fin.zero_ne_one) =
        (Real.exp 2 - 1) * (Real.exp 1 - 1) := by
    intro e
    rw [pathWeight_def, twoLink_pathCost_single e, eqTwoLink_shortestPathCost,
      twoLink_localDetouredness_single e]
    have h1 : (0 : ℝ) ≤ Real.exp 2 - 1 :=
      sub_nonneg.mpr (by linarith [Real.add_one_le_exp (2 : ℝ)])
    have h2 : (0 : ℝ) ≤ Real.exp 1 - 1 :=
      sub_nonneg.mpr (by linarith [Real.add_one_le_exp (1 : ℝ)])
    have hmul1 : -1 * (2 - 2 * (2 : ℝ)) = 2 := by ring
    have hmul2 : -1 * ((0 : ℝ) - 1) = 1 := by ring
    rw [hmul1, hmul2, max_eq_left h1, max_eq_left h2]
  have hwt_k : pathWeight 1 1 2 1 (eqTwoLinkCost (fun _ _ _ ↦ (1 : ℝ))) k =
      (Real.exp 2 - 1) * (Real.exp 1 - 1) := by
    rcases twoLink_simplePath_mem_cases k with rfl | rfl
    · exact hwt_single twoLink0
    · exact hwt_single twoLink1
  have htot : totalWeight 1 1 2 1 (eqTwoLinkCost (fun _ _ _ ↦ (1 : ℝ))) 0 1 =
      2 * ((Real.exp 2 - 1) * (Real.exp 1 - 1)) := by
    classical
    have huniv : TauCeti.simplePathFinset TwoLinkHom 0 1 =
        {TauCeti.SimplePath.single twoLink0 Fin.zero_ne_one,
         TauCeti.SimplePath.single twoLink1 Fin.zero_ne_one} := by
      ext k'
      refine ⟨fun _ ↦ ?_, fun _ ↦ TauCeti.mem_simplePathFinset k'⟩
      simpa [Finset.mem_insert, Finset.mem_singleton] using twoLink_simplePath_mem_cases k'
    rw [totalWeight_def, huniv, Finset.sum_pair twoLink_single_ne,
      hwt_single twoLink0, hwt_single twoLink1, two_mul]
  have hpos : (Real.exp 2 - 1) * (Real.exp 1 - 1) ≠ 0 := by
    have h1 : 0 < Real.exp 2 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num))
    have h2 : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num))
    exact (mul_pos h1 h2).ne'
  rw [choiceProb_def, hwt_k, htot]
  conv_lhs =>
    arg 1
    rw [← one_mul ((Real.exp 2 - 1) * (Real.exp 1 - 1))]
  exact mul_div_mul_right 1 2 hpos

/-- Non-vacuity witness for path/link SUE equivalence on `TwoLinkHom`: with flow-dependent link
costs `t(x)_e = 1 + x_e`, demand `q = 2`, and `θ₁ = θ₂ = 1`, `τ = 2`, `γ = 1`, the symmetric path
flow `hStar ≡ 1` and link flow `xStar ≡ 1` satisfy `IsPathSUE`, `IsLinkSUE`, `pathSUEEquivLinkSUE`,
and `projectedCostMap` fixed-point preservation. -/
theorem exists_nontrivial_equilibrium_witness :
    let r : Fin 1 → Fin 2 := fun _ ↦ 0
    let s : Fin 1 → Fin 2 := fun _ ↦ 1
    let q : Fin 1 → ℝ := fun _ ↦ 2
    let costFn : TauCeti.Assignment TwoLinkHom ℝ → TauCeti.Assignment TwoLinkHom ℝ :=
      fun x _ _ e ↦ 1 + x e
    let xStar : TauCeti.Assignment TwoLinkHom ℝ := fun _ _ _ ↦ 1
    let hStar : ∀ w, TauCeti.SimplePath TwoLinkHom (r w) (s w) → ℝ := fun _ _ ↦ 1
    IsPathSUE 1 1 2 1 r s q costFn hStar ∧
      IsLinkSUE 1 1 2 1 r s q costFn xStar ∧
      projectedCostMap (linkLoading 1 1 2 1 r s q) costFn xStar = xStar ∧
      (∃ hh : IsPathSUE 1 1 2 1 r s q costFn hStar,
        (pathSUEEquivLinkSUE 1 1 2 1 r s q costFn ⟨hStar, hh⟩).1 = xStar) := by
  intro r s q costFn xStar hStar
  have hcost : costFn = eqTwoLinkCost := rfl
  rw [hcost]
  have hproj : TauCeti.totalArcFlow (TauCeti.pathFlowToArc hStar) = xStar := by
    classical
    funext u v e
    have hu : u = 0 := by
      fin_cases u
      · rfl
      · fin_cases v <;> exact False.elim (by cases e)
    have hv : v = 1 := by
      subst hu
      fin_cases v
      · exact False.elim (by cases e)
      · rfl
    subst hu; subst hv
    rw [TauCeti.totalArcFlow_apply, Fin.sum_univ_one, TauCeti.pathFlowToArc_apply_eq_sum_filter]
    have hsingle : ∀ k : TauCeti.SimplePath TwoLinkHom 0 1,
        (⟨0, 1, e⟩ : Σ a b, TwoLinkHom a b) ∈ k.1.arrows ↔
          k = TauCeti.SimplePath.single e Fin.zero_ne_one := by
      intro k
      rcases twoLink_simplePath_mem_cases k with rfl | rfl <;>
      · rw [TauCeti.SimplePath.single_val, TauCeti.ArrowWalk.arrows_cons,
          TauCeti.ArrowWalk.arrows_nil, List.nil_append, List.mem_singleton]
        constructor
        · intro hk
          have he := eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp hk).2)).2
          subst he; rfl
        · intro hk
          have hk' := congrArg Subtype.val hk
          simp only [TauCeti.SimplePath.single_val] at hk'
          have he := eq_of_heq (@Quiver.Path.hom_heq_of_cons_eq_cons (Fin 2) ⟨TwoLinkHom⟩ 0 0 0 1
            (TauCeti.ArrowWalk.nil 0) (TauCeti.ArrowWalk.nil 0) _ e hk')
          subst he; rfl
    have hfilt : (TauCeti.simplePathFinset TwoLinkHom (r 0) (s 0)).filter
        (fun k ↦ (⟨0, 1, e⟩ : Σ a b, TwoLinkHom a b) ∈ k.1.arrows) =
        {TauCeti.SimplePath.single e Fin.zero_ne_one} := by
      ext k
      dsimp only [r, s]
      simp [Finset.mem_filter, TauCeti.mem_simplePathFinset, hsingle k]
    rw [Finset.sum_congr (Finset.filter_congr_decidable _ _ _) (fun _ _ ↦ rfl),
      hfilt, Finset.sum_singleton]
  have hh : IsPathSUE 1 1 2 1 r s q eqTwoLinkCost hStar := by
    rw [isPathSUE_iff]
    funext w k
    have hw : w = 0 := Subsingleton.elim w 0
    subst hw
    rw [pathUpdate_apply, hproj, twoLink_choiceProb_eq_half k]
    dsimp [hStar, q]
    norm_num
  have hx : IsLinkSUE 1 1 2 1 r s q eqTwoLinkCost xStar := by
    rw [← hproj]
    exact hh.isLinkSUE_totalArcFlow
  have hfp : projectedCostMap (linkLoading 1 1 2 1 r s q) eqTwoLinkCost xStar = xStar :=
    (isLinkSUE_iff_fixedPt_projectedCostMap (fun _ ↦ by norm_num) eqTwoLinkCost xStar).mp hx
  exact ⟨hh, hx, hfp, ⟨hh, hproj⟩⟩

private def fin3TriHom (u v : Fin 3) : Type :=
  PLift ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 2))

private instance (u v : Fin 3) : Fintype (fin3TriHom u v) := by
  dsimp [fin3TriHom]; infer_instance

private def fin3TriCost : TauCeti.Assignment fin3TriHom ℝ :=
  fun u v _ ↦ if u = 0 ∧ v = 1 then 3 else if u = 1 ∧ v = 2 then 2 else 4

private lemma fin3TriCost_nonneg : 0 ≤ fin3TriCost := by
  intro u v _
  fin_cases u <;> fin_cases v <;> simp [fin3TriCost]

private lemma potential_le_shortestPathCost {V : Type*} {Q : V → V → Type*}
    [Finite V] [∀ u v, Finite (Q u v)] {t : TauCeti.Assignment Q ℝ} (ht : 0 ≤ t)
    {π : V → ℝ}
    (hπ : @Quiver.IsFeasiblePotential V ⟨Q⟩ ℝ _ _ (fun {_ _} e ↦ t e) π)
    {u v : V} (hreach : Nonempty (TauCeti.ArrowWalk Q u v)) :
    π v - π u ≤ TauCeti.shortestPathCost t u v := by
  let _ : Quiver V := ⟨Q⟩
  refine WithTop.coe_le_coe.mp ?_
  rw [TauCeti.coe_shortestPathCost_of_nonempty ht hreach, TauCeti.shortestPathCompletion_def]
  exact (TauCeti.isConservativeWeight_of_nonneg ht).le_shortestPathDist_iff.mpr fun p ↦
    WithTop.coe_le_coe.mpr (hπ.sub_le_addWeight p)

private lemma fin3Tri_shortest02 : TauCeti.shortestPathCost fin3TriCost (0 : Fin 3) 2 = 4 := by
  have e02 : fin3TriHom 0 2 := ⟨Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  have hle : TauCeti.shortestPathCost fin3TriCost 0 2 ≤ 4 := by
    simpa [fin3TriCost] using TauCeti.shortestPathCost_le_arrow fin3TriCost_nonneg e02
  let π : Fin 3 → ℝ := fun i ↦ if i = 0 then 0 else if i = 1 then 3 else 4
  have hπ : @Quiver.IsFeasiblePotential (Fin 3) ⟨fin3TriHom⟩ ℝ _ _
      (fun {_ _} e ↦ fin3TriCost e) π := by
    intro u v e
    rcases e with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp [π, fin3TriCost]; norm_num
  have hge := potential_le_shortestPathCost fin3TriCost_nonneg hπ
    ⟨(TauCeti.ArrowWalk.nil 0).cons e02⟩
  dsimp [π] at hge
  linarith

private lemma fin3Tri_shortest01 : TauCeti.shortestPathCost fin3TriCost (0 : Fin 3) 1 = 3 := by
  have e01 : fin3TriHom 0 1 := ⟨Or.inl ⟨rfl, rfl⟩⟩
  have hle : TauCeti.shortestPathCost fin3TriCost 0 1 ≤ 3 := by
    simpa [fin3TriCost] using TauCeti.shortestPathCost_le_arrow fin3TriCost_nonneg e01
  let π : Fin 3 → ℝ := fun i ↦ if i = 0 then 0 else if i = 1 then 3 else 4
  have hπ : @Quiver.IsFeasiblePotential (Fin 3) ⟨fin3TriHom⟩ ℝ _ _
      (fun {_ _} e ↦ fin3TriCost e) π := by
    intro u v e
    rcases e with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp [π, fin3TriCost]; norm_num
  have hge := potential_le_shortestPathCost fin3TriCost_nonneg hπ
    ⟨(TauCeti.ArrowWalk.nil 0).cons e01⟩
  dsimp [π] at hge
  linarith

private lemma fin3Tri_shortest12 : TauCeti.shortestPathCost fin3TriCost (1 : Fin 3) 2 = 2 := by
  have e12 : fin3TriHom 1 2 := ⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  have hle : TauCeti.shortestPathCost fin3TriCost 1 2 ≤ 2 := by
    simpa [fin3TriCost] using TauCeti.shortestPathCost_le_arrow fin3TriCost_nonneg e12
  let π : Fin 3 → ℝ := fun i ↦ if i = 1 then 0 else 2
  have hπ : @Quiver.IsFeasiblePotential (Fin 3) ⟨fin3TriHom⟩ ℝ _ _
      (fun {_ _} e ↦ fin3TriCost e) π := by
    intro u v e
    rcases e with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp [π, fin3TriCost]; norm_num
  have hge := potential_le_shortestPathCost fin3TriCost_nonneg hπ
    ⟨(TauCeti.ArrowWalk.nil 1).cons e12⟩
  dsimp [π] at hge
  linarith

/-- Strict containment `choiceSet ⊂ costBoundedChoiceSet`, strict `γ`-monotonicity of choice-set
cardinality, and OD-subquiver shortest-path separation on a 3-node network (`Fin 3`). -/
theorem exists_fin3_choiceSet_and_odSubquiver_separation :
    ∃ (Q : Fin 3 → Fin 3 → Type) (_ : ∀ u v, Fintype (Q u v)) (t : TauCeti.Assignment Q ℝ)
      (pDetour pDirect : TauCeti.SimplePath Q 0 2),
      0 ≤ t ∧
      pDetour ∈ costBoundedChoiceSet 1.5 t 0 2 ∧
      pDetour ∉ choiceSet 1 1 1.5 0.2 t 0 2 ∧
      (choiceSet 1 1 1.5 0.2 t 0 2).card < (choiceSet 1 1 1.5 0.3 t 0 2).card ∧
      choiceSet 1 1 1.5 0.2 t 0 2 ⊂ costBoundedChoiceSet 1.5 t 0 2 ∧
      pDirect ∈ choiceSet 1 1 1.5 0.2 t 0 2 ∧
      TauCeti.shortestPathCost t 0 2 =
        TauCeti.shortestPathCost (odSubquiver.costRestrict {1} 0 2 t) 0 2 := by
  let e01 : fin3TriHom 0 1 := ⟨Or.inl ⟨rfl, rfl⟩⟩
  let e12 : fin3TriHom 1 2 := ⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  let e02 : fin3TriHom 0 2 := ⟨Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  let pDetour : TauCeti.SimplePath fin3TriHom 0 2 :=
    ⟨((TauCeti.ArrowWalk.nil 0).cons e01).cons e12, by
      rw [TauCeti.ArrowWalk.isPath_def, TauCeti.ArrowWalk.vertices_cons,
        TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil]
      decide⟩
  let pDirect : TauCeti.SimplePath fin3TriHom 0 2 :=
    TauCeti.SimplePath.single e02 (by decide)
  have hcost_det : pathCost fin3TriCost pDetour = 5 := by
    rw [pathCost_eq, TauCeti.walkCost_cons, TauCeti.walkCost_cons, TauCeti.walkCost_nil]
    simp [fin3TriCost]
    norm_num
  have hcost_dir : pathCost fin3TriCost pDirect = 4 := by
    rw [pathCost_eq, TauCeti.SimplePath.single_val, TauCeti.walkCost_cons, TauCeti.walkCost_nil]
    simp [fin3TriCost]
  have hdet_phi : localDetouredness fin3TriCost pDetour = 1 / 4 := by
    rw [localDetouredness_eq, walkDetouredness_def]
    have dr01 : detourRatio fin3TriCost ((TauCeti.ArrowWalk.nil 0).cons e01) = 0 := by
      rw [detourRatio_def, fin3Tri_shortest01]
      dsimp only
      rw [TauCeti.walkCost_cons, TauCeti.walkCost_nil]
      simp [fin3TriCost]
    have dr12 : detourRatio fin3TriCost ((TauCeti.ArrowWalk.nil 1).cons e12) = 0 := by
      rw [detourRatio_def, fin3Tri_shortest12]
      dsimp only
      rw [TauCeti.walkCost_cons, TauCeti.walkCost_nil]
      simp [fin3TriCost]
    have dr02 :
        detourRatio fin3TriCost (((TauCeti.ArrowWalk.nil 0).cons e01).cons e12) = 1 / 4 := by
      rw [detourRatio_def, fin3Tri_shortest02]
      dsimp only
      rw [TauCeti.walkCost_cons, TauCeti.walkCost_cons, TauCeti.walkCost_nil]
      simp [fin3TriCost]
      norm_num
    change (nonemptySubwalks (((TauCeti.ArrowWalk.nil 0).cons e01).cons e12)).foldl
      (fun acc s ↦ max acc (detourRatio fin3TriCost s.2.2)) 0 = 1 / 4
    rw [nonemptySubwalks_cons, nonemptySubwalks_cons, nonemptySubwalks_nil,
      walkSuffixes_cons, walkSuffixes_nil]
    simp only [List.nil_append, List.map_cons, List.map_nil, List.singleton_append,
      List.foldl_cons, List.foldl_nil, dr01, dr02, dr12]
    norm_num
  have hdir_phi : localDetouredness fin3TriCost pDirect = 0 :=
    localDetouredness_eq_zero_of_eq_shortestPathCost fin3TriCost_nonneg pDirect
      (hcost_dir.trans fin3Tri_shortest02.symm)
  have hmem_cb : pDetour ∈ costBoundedChoiceSet 1.5 fin3TriCost 0 2 := by
    rw [mem_costBoundedChoiceSet_iff, hcost_det, fin3Tri_shortest02]
    norm_num
  have hnot_mem : pDetour ∉ choiceSet 1 1 1.5 0.2 fin3TriCost 0 2 := by
    rw [mem_choiceSet_iff_bounds zero_lt_one zero_lt_one, hdet_phi]
    norm_num
  have hmem_03 : pDetour ∈ choiceSet 1 1 1.5 0.3 fin3TriCost 0 2 := by
    rw [mem_choiceSet_iff_bounds zero_lt_one zero_lt_one, hcost_det, fin3Tri_shortest02, hdet_phi]
    norm_num
  have hdir_02 : pDirect ∈ choiceSet 1 1 1.5 0.2 fin3TriCost 0 2 := by
    rw [mem_choiceSet_iff_bounds zero_lt_one zero_lt_one, hcost_dir, fin3Tri_shortest02, hdir_phi]
    norm_num
  have hcard : (choiceSet 1 1 1.5 0.2 fin3TriCost 0 2).card <
      (choiceSet 1 1 1.5 0.3 fin3TriCost 0 2).card :=
    Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr
        ⟨choiceSet_mono_gamma 1 zero_le_one 1.5 (by norm_num) fin3TriCost 0 2,
          fun heq ↦ hnot_mem (heq ▸ hmem_03)⟩)
  have hssub : choiceSet 1 1 1.5 0.2 fin3TriCost 0 2 ⊂ costBoundedChoiceSet 1.5 fin3TriCost 0 2 :=
    Finset.ssubset_iff_subset_ne.mpr
      ⟨choiceSet_subset_costBoundedChoiceSet zero_lt_one zero_lt_one 1.5 0.2 fin3TriCost 0 2,
        fun heq ↦ hnot_mem (heq ▸ hmem_cb)⟩
  have hod : TauCeti.shortestPathCost fin3TriCost 0 2 =
      TauCeti.shortestPathCost (odSubquiver.costRestrict {1} 0 2 fin3TriCost) 0 2 := by
    symm
    refine odSubquiver.shortestPathCost_costRestrict_eq_of_exists_shortestPath fin3TriCost_nonneg
      pDirect (hcost_dir.trans fin3Tri_shortest02.symm) fun v hv h0 h2 hv1 ↦ ?_
    have hv_eq : v = 1 := hv1
    subst hv_eq
    simp [pDirect, TauCeti.SimplePath.single_val] at hv
  exact ⟨fin3TriHom, inferInstance, fin3TriCost, pDetour, pDirect, fin3TriCost_nonneg,
    hmem_cb, hnot_mem, hcard, hssub, hdir_02, hod⟩

private def zeroLoopHom (u v : Fin 2) : Type :=
  PLift ((u = 0 ∧ v = 0) ∨ (u = 0 ∧ v = 1))

private instance (u v : Fin 2) : Fintype (zeroLoopHom u v) := by
  dsimp [zeroLoopHom]; infer_instance

private def zeroLoopCost : TauCeti.Assignment zeroLoopHom ℝ :=
  fun u v _ ↦ if u = 0 ∧ v = 0 then 0 else 1

/-- Sharpness witness for Footnote 1: when a zero-cost self-loop exists (`0 ≤ t` without
`0 < t`), a non-simple walk traversing the self-loop still achieves `TauCeti.shortestPathCost`. -/
theorem exists_nonSimple_shortestWalk_of_zeroCostLoop :
    ∃ (Q : Fin 2 → Fin 2 → Type) (_ : ∀ u v, Fintype (Q u v)) (t : TauCeti.Assignment Q ℝ)
      (p : TauCeti.ArrowWalk Q 0 1),
      0 ≤ t ∧ ¬ p.IsPath ∧ TauCeti.walkCost t p = TauCeti.shortestPathCost t 0 1 := by
  let e00 : zeroLoopHom 0 0 := ⟨Or.inl ⟨rfl, rfl⟩⟩
  let e01 : zeroLoopHom 0 1 := ⟨Or.inr ⟨rfl, rfl⟩⟩
  let p : TauCeti.ArrowWalk zeroLoopHom 0 1 := ((TauCeti.ArrowWalk.nil 0).cons e00).cons e01
  have ht : 0 ≤ zeroLoopCost := fun u v _ ↦ by
    fin_cases u <;> fin_cases v <;> simp [zeroLoopCost]
  have hnot : ¬ p.IsPath := by
    rw [TauCeti.ArrowWalk.isPath_def, TauCeti.ArrowWalk.vertices_cons,
      TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil]
    decide
  have hle : TauCeti.shortestPathCost zeroLoopCost 0 1 ≤ 1 := by
    simpa [zeroLoopCost] using TauCeti.shortestPathCost_le_arrow ht e01
  let π : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  have hπ : @Quiver.IsFeasiblePotential (Fin 2) ⟨zeroLoopHom⟩ ℝ _ _
      (fun {_ _} e ↦ zeroLoopCost e) π := by
    intro u v e
    rcases e with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp [π, zeroLoopCost]
  have hge := potential_le_shortestPathCost ht hπ ⟨(TauCeti.ArrowWalk.nil 0).cons e01⟩
  dsimp [π] at hge
  have hp_cost : TauCeti.walkCost zeroLoopCost p = 1 := by
    rw [TauCeti.walkCost_cons, TauCeti.walkCost_cons, TauCeti.walkCost_nil]
    simp [zeroLoopCost]
  exact ⟨zeroLoopHom, inferInstance, zeroLoopCost, p, ht, hnot, by linarith⟩

end Witnesses

end Papers.arxiv_2610_29151
