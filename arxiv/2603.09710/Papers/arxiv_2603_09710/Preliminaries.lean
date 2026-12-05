module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kania, Grzegorz Lewicki,
   "($\lambda^+$)-injective Banach spaces", arXiv:2603.09710 (staged 2026-03-10),
   https://arxiv.org/abs/2603.09710. Original paper copyright (c) 2026 Tomasz Kania, Grzegorz
   Lewicki, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachLocalTheory.Injective.Basic

/-!
# Preliminaries: $\lambda$-Injectivity, Projection Constants, and $\ell_\infty$-Sums

This module formalizes Section 2 (`sec:prelim`) of Tomasz Kania and Grzegorz Lewicki,
*($\lambda^+$)-injective Banach spaces* (`arXiv:2603.09710`), connecting bounded projections onto
closed subspaces, relative projection constants $\lambda(E, F)$, the operator-extension diagram for
$\lambda$-injectivity, finite $\ell_\infty$-sums of $1$-injective Banach spaces, and the bridge
from unattained relative projection constants inside $1$-injective ambient spaces to
$(a^+)$-injectivity without $a$-injectivity.

All declarations are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2603_09710.boundedProjections`: the set $\mathcal{P}(F, E)$ of bounded
  $\mathbb{K}$-linear projections (retractions) from `F` onto `E`.
- `Papers.arxiv_2603_09710.relativeProjectionConstant_eq_sInf_boundedProjections`:
  characterization of `E.relativeProjectionConstant` as the infimum of `‖P‖ₑ` over
  `P ∈ boundedProjections 𝕜 E`.
- `Papers.arxiv_2603_09710.isBanachInjective_iff_comp_subtypeL`: equivalence between
  `NormedSpace.IsBanachInjective 𝕜 lam X` and the commutative extension diagram `T̃ ∘ ι = T` with
  `‖T̃‖ ≤ lam * ‖T‖`.
- `Papers.arxiv_2603_09710.isBanachInjective_one_piLp_infty_fin`: finite $\ell_\infty$-sums of
  $1$-injective Banach spaces are complete and $1$-injective.
- `Papers.arxiv_2603_09710.completeSpace_and_isBanachPlusInjective_not_isBanachInjective`,
  `Papers.arxiv_2603_09710.completeSpace_and_isBanachPlusInjective_not_isBanachInjective_ofReal`:
  closed subspaces of $1$-injective Banach spaces whose finite relative projection constant `a` is
  not attained are `(a⁺)`-injective Banach spaces that are not `a`-injective.
- `Papers.arxiv_2603_09710.isBanachInjective_one_piLp_infty_fin_real_two`: concrete positive
  nontrivial witness on `PiLp ∞ (fun _ : Fin 2 ↦ ℝ)`.

## Source correspondence

Corresponds to `main.tex` (`sec:prelim`):
- Lines 212–221 ($\mathcal{P}(F, E)$ and $\lambda(E, F)$): `boundedProjections`,
  `boundedProjections_def`, `mem_boundedProjections_iff`,
  `relativeProjectionConstant_eq_sInf_boundedProjections`.
- `def:injective` & `fig:lambda-injectivity` (lines 223–250): `NormedSpace.IsBanachInjective`,
  `NormedSpace.IsBanachPlusInjective`, `isBanachInjective_iff_comp_subtypeL`.
- `lem:sum-injective` (lines 252–267): `isBanachInjective_one_piLp_infty_fin`.
- `lem:from-proj-to-inj` (lines 269–290):
  `completeSpace_and_isBanachPlusInjective_not_isBanachInjective`,
  `completeSpace_and_isBanachPlusInjective_not_isBanachInjective_ofReal`.

## Formalization Notes

None.
-/

public section

open scoped ENNReal

universe u v

namespace Papers.arxiv_2603_09710

section BoundedProjections

variable (𝕜 : Type u) {F : Type v} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The set `𝒫(F, E)` of continuous `𝕜`-linear retractions (bounded projections) from `F` onto a
submodule `E : Submodule 𝕜 F`. -/
def boundedProjections (E : Submodule 𝕜 F) : Set (F →L[𝕜] E) :=
  {P | ∀ y : E, P y = y}

/-- Defining formula for `boundedProjections`. -/
theorem boundedProjections_def (E : Submodule 𝕜 F) :
    boundedProjections 𝕜 E = {P : F →L[𝕜] E | ∀ y : E, P y = y} :=
  (rfl)

@[simp, grind =]
theorem mem_boundedProjections_iff {E : Submodule 𝕜 F} {P : F →L[𝕜] E} :
    P ∈ boundedProjections 𝕜 E ↔ ∀ y : E, P y = y :=
  Iff.rfl

/-- Characterization of `E.relativeProjectionConstant` as `sInf` of extended operator norms over
`boundedProjections 𝕜 E`. -/
theorem relativeProjectionConstant_eq_sInf_boundedProjections (E : Submodule 𝕜 F) :
    E.relativeProjectionConstant =
      sInf ((fun P : F →L[𝕜] E ↦ ‖P‖ₑ) '' boundedProjections 𝕜 E) := by
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro _ ⟨P, hP, rfl⟩
    exact E.relativeProjectionConstant_le_of_retraction P ((mem_boundedProjections_iff 𝕜).1 hP)
  · rw [E.le_relativeProjectionConstant_iff]
    intro P hP
    exact sInf_le ⟨P, (mem_boundedProjections_iff 𝕜).2 hP, rfl⟩

end BoundedProjections

section InjectivityPreliminaries

/-- Diagrammatic characterization of `NormedSpace.IsBanachInjective`: every bounded operator
`T : E →L[𝕜] X` on a subspace `E ⊆ Z` factors through the inclusion `ι := E.subtypeL` via an
extension `T̃ : Z →L[𝕜] X` with `T̃.comp ι = T` and `‖T̃‖ ≤ lam * ‖T‖`. -/
theorem isBanachInjective_iff_comp_subtypeL {𝕜 : Type u} {lam : ℝ} {X : Type v}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    NormedSpace.IsBanachInjective 𝕜 lam X ↔
      ∀ (Z : Type v) [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] [CompleteSpace Z]
        (E : Submodule 𝕜 Z) (T : E →L[𝕜] X),
        ∃ Ttilde : Z →L[𝕜] X, Ttilde.comp E.subtypeL = T ∧ ‖Ttilde‖ ≤ lam * ‖T‖ := by
  rw [NormedSpace.isBanachInjective_iff]
  refine forall₄_congr fun Z _ _ _ ↦ forall₂_congr fun E T ↦ exists_congr fun Ttilde ↦ ?_
  refine and_congr_left' ?_
  exact ⟨fun h ↦ ContinuousLinearMap.ext fun e ↦ h e, fun h e ↦ DFunLike.congr_fun h e⟩

/-- Finite `ℓ_∞`-sums `PiLp ∞ X` of `1`-injective Banach spaces over `Fin n` are complete and
`1`-injective. -/
theorem isBanachInjective_one_piLp_infty_fin {𝕜 : Type u} [NontriviallyNormedField 𝕜]
    {n : ℕ} (X : Fin n → Type v) [∀ j, NormedAddCommGroup (X j)] [∀ j, NormedSpace 𝕜 (X j)]
    [∀ j, CompleteSpace (X j)] (hX : ∀ j, NormedSpace.IsBanachInjective 𝕜 1 (X j)) :
    CompleteSpace (PiLp ∞ X) ∧ NormedSpace.IsBanachInjective 𝕜 1 (PiLp ∞ X) :=
  ⟨inferInstance, NormedSpace.isBanachInjective_one_piLp_infty hX⟩

/-- Positive nontrivial witness: `PiLp ∞ (fun _ : Fin 2 ↦ ℝ)` is `1`-injective over `ℝ`. -/
theorem isBanachInjective_one_piLp_infty_fin_real_two :
    NormedSpace.IsBanachInjective ℝ 1 (PiLp ∞ (fun _ : Fin 2 ↦ ℝ)) :=
  (isBanachInjective_one_piLp_infty_fin (fun _ : Fin 2 ↦ ℝ)
    fun _ ↦ NormedSpace.isBanachInjective_self ℝ).2

/-- Closed subspaces of a `1`-injective Banach space whose finite relative projection constant `a`
is not attained are `(a⁺)`-injective Banach spaces that are not `a`-injective. -/
theorem completeSpace_and_isBanachPlusInjective_not_isBanachInjective {𝕜 : Type u} {Z : Type v}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] [CompleteSpace Z]
    (hZ : NormedSpace.IsBanachInjective 𝕜 1 Z) {Y : Submodule 𝕜 Z}
    (hY : IsClosed (Y : Set Z)) (hfin : Y.relativeProjectionConstant ≠ ⊤)
    (hnot : ¬ Y.IsRelativeProjConstAttained) :
    CompleteSpace Y ∧
      NormedSpace.IsBanachPlusInjective 𝕜 Y.relativeProjectionConstant.toReal Y ∧
      ¬ NormedSpace.IsBanachInjective 𝕜 Y.relativeProjectionConstant.toReal Y :=
  ⟨hY.completeSpace_coe,
    Y.isBanachPlusInjective_and_not_isBanachInjective_of_not_attained hZ hfin hnot⟩

/-- Real-parameter form of `completeSpace_and_isBanachPlusInjective_not_isBanachInjective` when
`Y.relativeProjectionConstant = ENNReal.ofReal a` (`0 ≤ a`). -/
theorem completeSpace_and_isBanachPlusInjective_not_isBanachInjective_ofReal {𝕜 : Type u}
    {Z : Type v} [NontriviallyNormedField 𝕜] [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    [CompleteSpace Z] (hZ : NormedSpace.IsBanachInjective 𝕜 1 Z) {Y : Submodule 𝕜 Z}
    (hY : IsClosed (Y : Set Z)) {a : ℝ} (ha : 0 ≤ a)
    (hconst : Y.relativeProjectionConstant = ENNReal.ofReal a)
    (hnot : ¬ Y.IsRelativeProjConstAttained) :
    CompleteSpace Y ∧ NormedSpace.IsBanachPlusInjective 𝕜 a Y ∧
      ¬ NormedSpace.IsBanachInjective 𝕜 a Y :=
  ⟨hY.completeSpace_coe,
    Y.isBanachPlusInjective_and_not_isBanachInjective_of_eq_ofReal hZ ha hconst hnot⟩

end InjectivityPreliminaries

end Papers.arxiv_2603_09710
