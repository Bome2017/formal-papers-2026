module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sören von der Gracht, Alexander Lohse,
   "Design of Hierarchical Excitable Networks", arXiv:2603.06157 (v2),
   https://arxiv.org/abs/2603.06157v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Dynamics.OmegaLimit
public import PaperLib.Combinatorics.Digraph.Basic

/-!
# Definitions for Hierarchical Excitable Networks

Core dynamical-systems definitions (integral curves, $\alpha$- and $\omega$-limit sets,
heteroclinic and excitable connections between invariant sets, realizations of directed graphs,
and excitable hierarchical networks), the Ashwin--Postlethwaite simplex vector field, the smooth
bump transition function, and the coupled simplex--simplex vector fields from
*Design of Hierarchical Excitable Networks* (`arXiv:2603.06157v2`).

## Main declarations

* `IsIntegralCurve`, `IsMaximalIntegralCurve`, `trajOmegaLimit`, `trajAlphaLimit`:
  integral curves on open intervals containing `0` and their forward/backward limit sets.
* `IsEquilibrium`, `IsFlowInvariant`, `HasHeteroclinicConn`, `HasExcitableConn`:
  equilibria, flow-invariant sets, heteroclinic connections `[S₁ → S₂]`, and excitable
  connections `[S₁ → S₂]_δ` for amplitude `δ > 0`.
* `IsHeteroclinicRealization`, `IsExcitableRealization`, `IsExcitableHierarchicalRealization`:
  realizations of finite directed graphs and two-level hierarchical collections of digraphs.
* `simplexVF`, `IsSimplexCoeff`:
  the simplex vector field (`\eqref{eq:simplex}`) and its coefficient sign condition
  (`\eqref{eq:simplex_coeff}`).
* `bumpFn`, `subBumpFn`, `HierIdx`, `HierSpace`, `simplexSimplexAdaptedVF`, `simplexSimplexVF`,
  `simplexSimplexHeteroclinicVF`:
  the smooth transition function, direct-sum phase space, and hierarchical vector fields.

## Source correspondence

* `paper1_revision.tex:122-193` (`\eqref{sys1}`, excitable connection Definition):
  `IsIntegralCurve`, `trajOmegaLimit`, `trajAlphaLimit`, `HasHeteroclinicConn`, `HasExcitableConn`,
  `excitableThreshold`.
* `paper1_revision.tex:203-233` (`\label{def:realization_standard}`, `\eqref{eq:simplex}`,
  `\eqref{eq:simplex_coeff}`): `IsExcitableRealization`, `simplexVF`, `IsSimplexCoeff`.
* `paper1_revision.tex:243-286` (`\label{def:realization}`, `\eqref{eq:simplex_simplex}`,
  `\eqref{eq:bump}`): `IsExcitableHierarchicalRealization`, `bumpFn`, `subBumpFn`,
  `simplexSimplexVF`.
* `paper1_revision.tex:375-376` (proper excitable connection): `IsProperExcitableConn`.
* `paper1_revision.tex:388-396` (`\eqref{eq:simplex_simplex_adapted}`): `simplexSimplexAdaptedVF`.
* `paper1_revision.tex:871-876` (heteroclinic-only modification): `simplexSimplexHeteroclinicVF`.
-/

@[expose] public section

namespace Papers.arxiv_2603_06157

open Filter Metric Set Topology

section CurvesAndLimits

/-- An integral curve of an autonomous vector field `f : E → E` on an open interval `J ⊆ ℝ`
containing `0`. -/
def IsIntegralCurve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (J : Set ℝ) (γ : ℝ → E) : Prop :=
  IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧ ∀ t ∈ J, HasDerivAt γ (f (γ t)) t

/-- Definitional unfolding of `IsIntegralCurve`. -/
lemma isIntegralCurve_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (J : Set ℝ) (γ : ℝ → E) :
    IsIntegralCurve f J γ =
      (IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧ ∀ t ∈ J, HasDerivAt γ (f (γ t)) t) :=
  rfl

/-- Characterization of `IsIntegralCurve`. -/
@[simp]
theorem isIntegralCurve_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {J : Set ℝ} {γ : ℝ → E} :
    IsIntegralCurve f J γ ↔
      IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧ ∀ t ∈ J, HasDerivAt γ (f (γ t)) t :=
  .rfl

/-- An integral curve `(J, γ)` of `f` is maximal if every integral curve `(J', γ')` with the
same initial value `γ' 0 = γ 0` satisfies `J' ⊆ J`. -/
def IsMaximalIntegralCurve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (J : Set ℝ) (γ : ℝ → E) : Prop :=
  IsIntegralCurve f J γ ∧
    ∀ J' γ', IsIntegralCurve f J' γ' → γ' 0 = γ 0 → J' ⊆ J

/-- Definitional unfolding of `IsMaximalIntegralCurve`. -/
lemma isMaximalIntegralCurve_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (J : Set ℝ) (γ : ℝ → E) :
    IsMaximalIntegralCurve f J γ =
      (IsIntegralCurve f J γ ∧ ∀ J' γ', IsIntegralCurve f J' γ' → γ' 0 = γ 0 → J' ⊆ J) :=
  rfl

/-- Characterization of `IsMaximalIntegralCurve`. -/
@[simp]
theorem isMaximalIntegralCurve_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {J : Set ℝ} {γ : ℝ → E} :
    IsMaximalIntegralCurve f J γ ↔
      IsIntegralCurve f J γ ∧ ∀ J' γ', IsIntegralCurve f J' γ' → γ' 0 = γ 0 → J' ⊆ J :=
  .rfl

/-- The forward `ω`-limit set of a trajectory `γ` defined on `J ⊆ ℝ`: empty if `γ` is not
defined for all `t ≥ 0`, and otherwise the standard `omegaLimit` at `Filter.atTop`. -/
noncomputable def trajOmegaLimit {E : Type*} [TopologicalSpace E] (J : Set ℝ) (γ : ℝ → E) : Set E :=
  by classical exact if Ici (0 : ℝ) ⊆ J then omegaLimit atTop (fun t (_ : Unit) ↦ γ t) {()} else ∅

/-- Definitional unfolding of `trajOmegaLimit`. -/
lemma trajOmegaLimit_def {E : Type*} [TopologicalSpace E] (J : Set ℝ) (γ : ℝ → E) :
    trajOmegaLimit J γ =
      by classical
         exact if Ici (0 : ℝ) ⊆ J then
           omegaLimit atTop (fun t (_ : Unit) ↦ γ t) {()}
         else ∅ :=
  rfl

/-- When `Ici 0 ⊆ J`, `trajOmegaLimit J γ` equals `omegaLimit atTop`. -/
@[simp]
theorem trajOmegaLimit_of_Ici_subset {E : Type*} [TopologicalSpace E]
    {J : Set ℝ} (hJ : Ici (0 : ℝ) ⊆ J) (γ : ℝ → E) :
    trajOmegaLimit J γ = omegaLimit atTop (fun t (_ : Unit) ↦ γ t) {()} := by
  classical
  simp [trajOmegaLimit, hJ]

/-- The backward `α`-limit set of a trajectory `γ` defined on `J ⊆ ℝ`: empty if `γ` is not
defined for all `t ≤ 0`, and otherwise the standard `omegaLimit` at `Filter.atBot`. -/
noncomputable def trajAlphaLimit {E : Type*} [TopologicalSpace E] (J : Set ℝ) (γ : ℝ → E) :
    Set E :=
  by classical
     exact if Iic (0 : ℝ) ⊆ J then omegaLimit atBot (fun t (_ : Unit) ↦ γ t) {()} else ∅

/-- Definitional unfolding of `trajAlphaLimit`. -/
lemma trajAlphaLimit_def {E : Type*} [TopologicalSpace E] (J : Set ℝ) (γ : ℝ → E) :
    trajAlphaLimit J γ =
      by classical
         exact if Iic (0 : ℝ) ⊆ J then
           omegaLimit atBot (fun t (_ : Unit) ↦ γ t) {()}
         else ∅ :=
  rfl

/-- When `Iic 0 ⊆ J`, `trajAlphaLimit J γ` equals `omegaLimit atBot`. -/
@[simp]
theorem trajAlphaLimit_of_Iic_subset {E : Type*} [TopologicalSpace E]
    {J : Set ℝ} (hJ : Iic (0 : ℝ) ⊆ J) (γ : ℝ → E) :
    trajAlphaLimit J γ = omegaLimit atBot (fun t (_ : Unit) ↦ γ t) {()} := by
  classical
  simp [trajAlphaLimit, hJ]

/-- A point `ξ : E` is an equilibrium of `f` if `f ξ = 0`. -/
def IsEquilibrium {E : Type*} [Zero E] (f : E → E) (ξ : E) : Prop :=
  f ξ = 0

/-- Definitional unfolding of `IsEquilibrium`. -/
lemma isEquilibrium_def {E : Type*} [Zero E] (f : E → E) (ξ : E) :
    IsEquilibrium f ξ = (f ξ = 0) :=
  rfl

/-- Characterization of `IsEquilibrium`. -/
@[simp]
theorem isEquilibrium_iff {E : Type*} [Zero E] {f : E → E} {ξ : E} :
    IsEquilibrium f ξ ↔ f ξ = 0 :=
  .rfl

/-- A set `S : Set E` is dynamically invariant under `f` if every maximal integral curve
starting in `S` remains in `S` for all times in its maximal interval. -/
def IsFlowInvariant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (S : Set E) : Prop :=
  ∀ J γ, IsMaximalIntegralCurve f J γ → γ 0 ∈ S → ∀ t ∈ J, γ t ∈ S

/-- Definitional unfolding of `IsFlowInvariant`. -/
lemma isFlowInvariant_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (S : Set E) :
    IsFlowInvariant f S =
      (∀ J γ, IsMaximalIntegralCurve f J γ → γ 0 ∈ S → ∀ t ∈ J, γ t ∈ S) :=
  rfl

/-- Characterization of `IsFlowInvariant`. -/
@[simp]
theorem isFlowInvariant_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {S : Set E} :
    IsFlowInvariant f S ↔
      ∀ J γ, IsMaximalIntegralCurve f J γ → γ 0 ∈ S → ∀ t ∈ J, γ t ∈ S :=
  .rfl

/-- There is a heteroclinic connection `[S₁ → S₂]` between two invariant sets `S₁, S₂ : Set E`
if there exists a maximal trajectory `γ` with non-empty `α`-limit set contained in `S₁` and
non-empty `ω`-limit set contained in `S₂`. -/
def HasHeteroclinicConn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (S₁ S₂ : Set E) : Prop :=
  ∃ J γ, IsMaximalIntegralCurve f J γ ∧
    (trajAlphaLimit J γ).Nonempty ∧ trajAlphaLimit J γ ⊆ S₁ ∧
    (trajOmegaLimit J γ).Nonempty ∧ trajOmegaLimit J γ ⊆ S₂

/-- Definitional unfolding of `HasHeteroclinicConn`. -/
lemma hasHeteroclinicConn_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (S₁ S₂ : Set E) :
    HasHeteroclinicConn f S₁ S₂ =
      (∃ J γ, IsMaximalIntegralCurve f J γ ∧
        (trajAlphaLimit J γ).Nonempty ∧ trajAlphaLimit J γ ⊆ S₁ ∧
        (trajOmegaLimit J γ).Nonempty ∧ trajOmegaLimit J γ ⊆ S₂) :=
  rfl

/-- Characterization of `HasHeteroclinicConn`. -/
@[simp]
theorem hasHeteroclinicConn_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {S₁ S₂ : Set E} :
    HasHeteroclinicConn f S₁ S₂ ↔
      ∃ J γ, IsMaximalIntegralCurve f J γ ∧
        (trajAlphaLimit J γ).Nonempty ∧ trajAlphaLimit J γ ⊆ S₁ ∧
        (trajOmegaLimit J γ).Nonempty ∧ trajOmegaLimit J γ ⊆ S₂ :=
  .rfl

/-- There is an excitable connection `[S₁ → S₂]_δ` for amplitude `δ > 0` between `S₁` and `S₂`
if there exists a maximal trajectory starting in the open `δ`-neighborhood `Metric.thickening δ S₁`
whose `ω`-limit set is non-empty and contained in `S₂`. -/
def HasExcitableConn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (δ : ℝ) (S₁ S₂ : Set E) : Prop :=
  ∃ J γ, IsMaximalIntegralCurve f J γ ∧
    γ 0 ∈ Metric.thickening δ S₁ ∧
    (trajOmegaLimit J γ).Nonempty ∧ trajOmegaLimit J γ ⊆ S₂

/-- Definitional unfolding of `HasExcitableConn`. -/
lemma hasExcitableConn_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (δ : ℝ) (S₁ S₂ : Set E) :
    HasExcitableConn f δ S₁ S₂ =
      (∃ J γ, IsMaximalIntegralCurve f J γ ∧
        γ 0 ∈ Metric.thickening δ S₁ ∧
        (trajOmegaLimit J γ).Nonempty ∧ trajOmegaLimit J γ ⊆ S₂) :=
  rfl

/-- Characterization of `HasExcitableConn`. -/
@[simp]
theorem hasExcitableConn_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {δ : ℝ} {S₁ S₂ : Set E} :
    HasExcitableConn f δ S₁ S₂ ↔
      ∃ J γ, IsMaximalIntegralCurve f J γ ∧
        γ 0 ∈ Metric.thickening δ S₁ ∧
        (trajOmegaLimit J γ).Nonempty ∧ trajOmegaLimit J γ ⊆ S₂ :=
  .rfl

/-- Excitable connection threshold `δ_th(S₁, S₂) := inf {δ > 0 | [S₁ → S₂]_δ}`
(`paper1_revision.tex:180-181`, Section 3.4). -/
noncomputable def excitableThreshold {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (S₁ S₂ : Set E) : ℝ :=
  sInf {δ : ℝ | 0 < δ ∧ HasExcitableConn f δ S₁ S₂}

/-- Definitional unfolding of `excitableThreshold`. -/
lemma excitableThreshold_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (S₁ S₂ : Set E) :
    excitableThreshold f S₁ S₂ = sInf {δ : ℝ | 0 < δ ∧ HasExcitableConn f δ S₁ S₂} :=
  rfl

/-- An excitable connection `[S₁ → S₂]_δ` (`δ > 0`) is *proper*
(`paper1_revision.tex:376`, Section 3.4) if it has nonzero threshold, i.e., there exists
`δ' ∈ (0, δ)` such that `¬ [S₁ → S₂]_{δ'}`. -/
def IsProperExcitableConn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (δ : ℝ) (S₁ S₂ : Set E) : Prop :=
  0 < δ ∧ HasExcitableConn f δ S₁ S₂ ∧ ∃ δ' ∈ Set.Ioo (0 : ℝ) δ, ¬ HasExcitableConn f δ' S₁ S₂

/-- Definitional unfolding of `IsProperExcitableConn`. -/
lemma isProperExcitableConn_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (δ : ℝ) (S₁ S₂ : Set E) :
    IsProperExcitableConn f δ S₁ S₂ =
      (0 < δ ∧ HasExcitableConn f δ S₁ S₂ ∧
        ∃ δ' ∈ Set.Ioo (0 : ℝ) δ, ¬ HasExcitableConn f δ' S₁ S₂) :=
  rfl

/-- Characterization of `IsProperExcitableConn`. -/
@[simp]
theorem isProperExcitableConn_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {δ : ℝ} {S₁ S₂ : Set E} :
    IsProperExcitableConn f δ S₁ S₂ ↔
      0 < δ ∧ HasExcitableConn f δ S₁ S₂ ∧
        ∃ δ' ∈ Set.Ioo (0 : ℝ) δ, ¬ HasExcitableConn f δ' S₁ S₂ :=
  .rfl

/-- A vector field `f : E → E` realizes a directed graph `G : Digraph V` as a heteroclinic
network on a family of pairwise disjoint non-empty invariant sets `S : V → Set E` if for all
distinct `i ≠ k`, `[S i → S k]` holds if and only if `G.Adj i k`. -/
def IsHeteroclinicRealization {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Type*} (f : E → E) (G : Digraph V) (S : V → Set E) : Prop :=
  (∀ i, (S i).Nonempty ∧ IsFlowInvariant f (S i)) ∧
    Pairwise (fun i k ↦ Disjoint (S i) (S k)) ∧
    ∀ i k, i ≠ k → (HasHeteroclinicConn f (S i) (S k) ↔ G.Adj i k)

/-- Definitional unfolding of `IsHeteroclinicRealization`. -/
lemma isHeteroclinicRealization_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Type*} (f : E → E) (G : Digraph V) (S : V → Set E) :
    IsHeteroclinicRealization f G S =
      ((∀ i, (S i).Nonempty ∧ IsFlowInvariant f (S i)) ∧
        Pairwise (fun i k ↦ Disjoint (S i) (S k)) ∧
        ∀ i k, i ≠ k → (HasHeteroclinicConn f (S i) (S k) ↔ G.Adj i k)) :=
  rfl

/-- Characterization of `IsHeteroclinicRealization`. -/
@[simp]
theorem isHeteroclinicRealization_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Type*} {f : E → E} {G : Digraph V} {S : V → Set E} :
    IsHeteroclinicRealization f G S ↔
      (∀ i, (S i).Nonempty ∧ IsFlowInvariant f (S i)) ∧
        Pairwise (fun i k ↦ Disjoint (S i) (S k)) ∧
        ∀ i k, i ≠ k → (HasHeteroclinicConn f (S i) (S k) ↔ G.Adj i k) :=
  .rfl

/-- A vector field `f : E → E` realizes a directed graph `G : Digraph V` as an excitable
network for amplitude `δ > 0` on pairwise disjoint non-empty invariant sets `S : V → Set E` if for
all distinct `i ≠ k`, `[S i → S k]_δ` holds if and only if `G.Adj i k`. -/
def IsExcitableRealization {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Type*} (f : E → E) (δ : ℝ) (G : Digraph V) (S : V → Set E) : Prop :=
  (∀ i, (S i).Nonempty ∧ IsFlowInvariant f (S i)) ∧
    Pairwise (fun i k ↦ Disjoint (S i) (S k)) ∧
    ∀ i k, i ≠ k → (HasExcitableConn f δ (S i) (S k) ↔ G.Adj i k)

/-- Definitional unfolding of `IsExcitableRealization`. -/
lemma isExcitableRealization_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Type*} (f : E → E) (δ : ℝ) (G : Digraph V) (S : V → Set E) :
    IsExcitableRealization f δ G S =
      ((∀ i, (S i).Nonempty ∧ IsFlowInvariant f (S i)) ∧
        Pairwise (fun i k ↦ Disjoint (S i) (S k)) ∧
        ∀ i k, i ≠ k → (HasExcitableConn f δ (S i) (S k) ↔ G.Adj i k)) :=
  rfl

/-- Characterization of `IsExcitableRealization`. -/
@[simp]
theorem isExcitableRealization_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Type*} {f : E → E} {δ : ℝ} {G : Digraph V} {S : V → Set E} :
    IsExcitableRealization f δ G S ↔
      (∀ i, (S i).Nonempty ∧ IsFlowInvariant f (S i)) ∧
        Pairwise (fun i k ↦ Disjoint (S i) (S k)) ∧
        ∀ i k, i ≠ k → (HasExcitableConn f δ (S i) (S k) ↔ G.Adj i k) :=
  .rfl

/-- A vector field `f : E → E` realizes a two-level hierarchical collection of digraphs
`G : ∀ j : Fin N, Digraph (Fin (n j))` and `Γ : Digraph (Fin N)` as an excitable hierarchical
network for amplitude `δ > 0` if each `G j` is realized as an excitable network on `S j` (whose
invariant union `Nset j` is flow-invariant) and `Γ` is realized as an excitable network on
`Nset` for amplitude `δ`. -/
def IsExcitableHierarchicalRealization {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {n : Fin N → ℕ} (f : E → E) (δ : ℝ)
    (G : ∀ j : Fin N, Digraph (Fin (n j))) (Γ : Digraph (Fin N))
    (S : ∀ j : Fin N, Fin (n j) → Set E) (Nset : Fin N → Set E) : Prop :=
  (∀ j, IsExcitableRealization f δ (G j) (S j) ∧ (⋃ i, S j i) ⊆ Nset j) ∧
    IsExcitableRealization f δ Γ Nset

/-- Definitional unfolding of `IsExcitableHierarchicalRealization`. -/
lemma isExcitableHierarchicalRealization_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {n : Fin N → ℕ} (f : E → E) (δ : ℝ)
    (G : ∀ j : Fin N, Digraph (Fin (n j))) (Γ : Digraph (Fin N))
    (S : ∀ j : Fin N, Fin (n j) → Set E) (Nset : Fin N → Set E) :
    IsExcitableHierarchicalRealization f δ G Γ S Nset =
      ((∀ j, IsExcitableRealization f δ (G j) (S j) ∧ (⋃ i, S j i) ⊆ Nset j) ∧
        IsExcitableRealization f δ Γ Nset) :=
  rfl

/-- Characterization of `IsExcitableHierarchicalRealization`. -/
@[simp]
theorem isExcitableHierarchicalRealization_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {n : Fin N → ℕ} {f : E → E} {δ : ℝ}
    {G : ∀ j : Fin N, Digraph (Fin (n j))} {Γ : Digraph (Fin N)}
    {S : ∀ j : Fin N, Fin (n j) → Set E} {Nset : Fin N → Set E} :
    IsExcitableHierarchicalRealization f δ G Γ S Nset ↔
      (∀ j, IsExcitableRealization f δ (G j) (S j) ∧ (⋃ i, S j i) ⊆ Nset j) ∧
        IsExcitableRealization f δ Γ Nset :=
  .rfl

end CurvesAndLimits

section SimplexAndBump

/-- The `i`-th standard unit basis vector in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def basisVec {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single i 1

/-- Definitional unfolding of `basisVec`. -/
lemma basisVec_def {n : ℕ} (i : Fin n) :
    basisVec i = EuclideanSpace.single i (1 : ℝ) :=
  rfl

/-- Coordinate evaluation of `basisVec`. -/
@[simp]
theorem basisVec_apply {n : ℕ} (i k : Fin n) :
    basisVec i k = if k = i then 1 else 0 := by
  simp [basisVec]

/-- The Ashwin--Postlethwaite simplex vector field on `EuclideanSpace ℝ (Fin n)` with interaction
matrix `a : Matrix (Fin n) (Fin n) ℝ` (`\eqref{eq:simplex}`, `paper1_revision.tex:223`):
`x_i' = x_i * (1 - ‖x‖^2 + ∑ k, a k i * x_k^2)`. -/
noncomputable def simplexVF {n : ℕ} (a : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ x i * (1 - ‖x‖ ^ 2 + ∑ k : Fin n, a k i * (x k) ^ 2)

/-- Definitional unfolding of `simplexVF`. -/
lemma simplexVF_def {n : ℕ} (a : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    simplexVF a x =
      WithLp.toLp 2 fun i ↦ x i * (1 - ‖x‖ ^ 2 + ∑ k : Fin n, a k i * (x k) ^ 2) :=
  rfl

/-- Coordinate evaluation of `simplexVF`. -/
@[simp]
theorem simplexVF_apply {n : ℕ} (a : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    simplexVF a x i = x i * (1 - ‖x‖ ^ 2 + ∑ k : Fin n, a k i * (x k) ^ 2) :=
  rfl

/-- Adjacency sign condition from `\eqref{eq:simplex_coeff}` (`paper1_revision.tex:228`):
`a k i > 0` when `G.Adj k i`, `a k i < 0` when `k ≠ i` and `¬ G.Adj k i`, and `a i i = 0`.
Under `simplexVF`, this directly realizes `G`. -/
def IsSimplexCoeff {n : ℕ} (G : Digraph (Fin n)) (a : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i, a i i = 0) ∧
    (∀ k i, k ≠ i → G.Adj k i → 0 < a k i) ∧
    (∀ k i, k ≠ i → ¬ G.Adj k i → a k i < 0)

/-- Definitional unfolding of `IsSimplexCoeff`. -/
lemma isSimplexCoeff_def {n : ℕ} (G : Digraph (Fin n)) (a : Matrix (Fin n) (Fin n) ℝ) :
    IsSimplexCoeff G a =
      ((∀ i, a i i = 0) ∧
        (∀ k i, k ≠ i → G.Adj k i → 0 < a k i) ∧
        (∀ k i, k ≠ i → ¬ G.Adj k i → a k i < 0)) :=
  rfl

/-- Characterization of `IsSimplexCoeff`. -/
@[simp]
theorem isSimplexCoeff_iff {n : ℕ} {G : Digraph (Fin n)} {a : Matrix (Fin n) (Fin n) ℝ} :
    IsSimplexCoeff G a ↔
      (∀ i, a i i = 0) ∧
        (∀ k i, k ≠ i → G.Adj k i → 0 < a k i) ∧
        (∀ k i, k ≠ i → ¬ G.Adj k i → a k i < 0) :=
  .rfl

/-- The smooth transition (bump) function `b_ε : ℝ → ℝ` (`\eqref{eq:bump}`): equal to `1` for
`z ≤ 0`, `0` for `z ≥ ε`, and `1 - exp(-ε/z) / (exp(-ε/z) + exp(-ε/(ε - z)))` for `0 < z < ε`. -/
noncomputable def bumpFn (ε z : ℝ) : ℝ :=
  if z ≤ 0 then 1
  else if z < ε then
    1 - Real.exp (-ε / z) / (Real.exp (-ε / z) + Real.exp (-ε / (ε - z)))
  else 0

/-- Definitional unfolding of `bumpFn`. -/
lemma bumpFn_def (ε z : ℝ) :
    bumpFn ε z =
      if z ≤ 0 then 1
      else if z < ε then
        1 - Real.exp (-ε / z) / (Real.exp (-ε / z) + Real.exp (-ε / (ε - z)))
      else 0 :=
  rfl

/-- The superstructure-localized transition function `b^j_ε(X) = b_ε(‖X - Ξ^j‖^2)`. -/
noncomputable def subBumpFn {N : ℕ} (ε : ℝ) (j : Fin N) (X : EuclideanSpace ℝ (Fin N)) : ℝ :=
  bumpFn ε (‖X - basisVec j‖ ^ 2)

/-- Definitional unfolding of `subBumpFn`. -/
lemma subBumpFn_def {N : ℕ} (ε : ℝ) (j : Fin N) (X : EuclideanSpace ℝ (Fin N)) :
    subBumpFn ε j X = bumpFn ε (‖X - basisVec j‖ ^ 2) :=
  rfl

/-- Index type `Fin N ⊕ Σ j : Fin N, Fin (n j)` for the hierarchical phase space
`𝕏 = 𝕏_s ⊕ 𝕏¹ ⊕ ⋯ ⊕ 𝕏^N`. -/
abbrev HierIdx (N : ℕ) (n : Fin N → ℕ) : Type :=
  Fin N ⊕ Σ j : Fin N, Fin (n j)

/-- Direct-sum Euclidean phase space `EuclideanSpace ℝ (HierIdx N n)` for the coupled
simplex--simplex system. -/
abbrev HierSpace (N : ℕ) (n : Fin N → ℕ) : Type :=
  EuclideanSpace ℝ (HierIdx N n)

/-- Projection onto the superstructure coordinates `X ∈ EuclideanSpace ℝ (Fin N)`. -/
noncomputable def superProj {N : ℕ} {n : Fin N → ℕ}
    (x : HierSpace N n) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun j ↦ x (Sum.inl j)

/-- Definitional unfolding of `superProj`. -/
lemma superProj_def {N : ℕ} {n : Fin N → ℕ} (x : HierSpace N n) :
    superProj x = WithLp.toLp 2 fun j ↦ x (Sum.inl j) :=
  rfl

/-- Coordinate evaluation of `superProj`. -/
@[simp]
theorem superProj_apply {N : ℕ} {n : Fin N → ℕ} (x : HierSpace N n) (j : Fin N) :
    superProj x j = x (Sum.inl j) :=
  rfl

/-- Projection onto the `j`-th substructure coordinates `x^j ∈ EuclideanSpace ℝ (Fin (n j))`. -/
noncomputable def subProj {N : ℕ} {n : Fin N → ℕ}
    (x : HierSpace N n) (j : Fin N) : EuclideanSpace ℝ (Fin (n j)) :=
  WithLp.toLp 2 fun i ↦ x (Sum.inr ⟨j, i⟩)

/-- Definitional unfolding of `subProj`. -/
lemma subProj_def {N : ℕ} {n : Fin N → ℕ} (x : HierSpace N n) (j : Fin N) :
    subProj x j = WithLp.toLp 2 fun i ↦ x (Sum.inr ⟨j, i⟩) :=
  rfl

/-- Coordinate evaluation of `subProj`. -/
@[simp]
theorem subProj_apply {N : ℕ} {n : Fin N → ℕ} (x : HierSpace N n) (j : Fin N) (i : Fin (n j)) :
    subProj x j i = x (Sum.inr ⟨j, i⟩) :=
  rfl

/-- Canonical embedding of the `j`-th affine slice `Ξ^j` (`X = basisVec j`, `x^l = 0` for
`l ≠ j`) into `HierSpace N n`. -/
noncomputable def sliceEmbed {N : ℕ} {n : Fin N → ℕ} (j : Fin N)
    (y : EuclideanSpace ℝ (Fin (n j))) : HierSpace N n :=
  WithLp.toLp 2 fun idx ↦
    match idx with
    | Sum.inl l => if l = j then 1 else 0
    | Sum.inr ⟨l, i⟩ => if h : l = j then y (h ▸ i) else 0

/-- Definitional unfolding of `sliceEmbed`. -/
lemma sliceEmbed_def {N : ℕ} {n : Fin N → ℕ} (j : Fin N)
    (y : EuclideanSpace ℝ (Fin (n j))) :
    sliceEmbed j y =
      WithLp.toLp 2 fun idx ↦
        match idx with
        | Sum.inl l => if l = j then 1 else 0
        | Sum.inr ⟨l, i⟩ => if h : l = j then y (h ▸ i) else 0 :=
  rfl

/-- Superstructure coordinate of `sliceEmbed j y`. -/
@[simp]
theorem sliceEmbed_inl {N : ℕ} {n : Fin N → ℕ} (j l : Fin N)
    (y : EuclideanSpace ℝ (Fin (n j))) :
    sliceEmbed j y (Sum.inl l) = if l = j then 1 else 0 :=
  rfl

/-- Same-substructure coordinate of `sliceEmbed j y`. -/
@[simp]
theorem sliceEmbed_inr_self {N : ℕ} {n : Fin N → ℕ} (j : Fin N)
    (y : EuclideanSpace ℝ (Fin (n j))) (i : Fin (n j)) :
    sliceEmbed j y (Sum.inr ⟨j, i⟩) = y i := by
  simp [sliceEmbed]

/-- Different-substructure coordinate of `sliceEmbed j y`. -/
@[simp]
theorem sliceEmbed_inr_of_ne {N : ℕ} {n : Fin N → ℕ} {j l : Fin N} (hl : l ≠ j)
    (y : EuclideanSpace ℝ (Fin (n j))) (i : Fin (n l)) :
    sliceEmbed j y (Sum.inr ⟨l, i⟩) = 0 := by
  simp [sliceEmbed, hl]

/-- The affine subspace `Ξ^j ⊂ HierSpace N n` where `X = X^j` and `x^l = 0` for `l ≠ j`. -/
noncomputable def affineSlice (N : ℕ) (n : Fin N → ℕ) (j : Fin N) : Set (HierSpace N n) :=
  range (sliceEmbed (N := N) (n := n) j)

/-- Definitional unfolding of `affineSlice`. -/
lemma affineSlice_def (N : ℕ) (n : Fin N → ℕ) (j : Fin N) :
    affineSlice N n j = range (sliceEmbed (N := N) (n := n) j) :=
  rfl

/-- The time-scale adapted coupled simplex--simplex vector field
(`\eqref{eq:simplex_simplex_adapted}`) on `HierSpace N n` with parameters `Φ, Ψ, Ω, ε : ℝ`,
superstructure matrix `a`, and substructure matrices `α`. -/
noncomputable def simplexSimplexAdaptedVF {N : ℕ} {n : Fin N → ℕ}
    (a : Matrix (Fin N) (Fin N) ℝ) (α : ∀ j : Fin N, Matrix (Fin (n j)) (Fin (n j)) ℝ)
    (ε Φ Ψ Ω : ℝ) (x : HierSpace N n) : HierSpace N n :=
  WithLp.toLp 2 fun idx ↦
    match idx with
    | Sum.inl j => Φ * simplexVF a (superProj x) j
    | Sum.inr ⟨j, i⟩ =>
        let b := subBumpFn ε j (superProj x)
        Ψ * simplexVF (α j) (subProj x j) i * b - Ω * (1 - b) * x (Sum.inr ⟨j, i⟩)

/-- Definitional unfolding of `simplexSimplexAdaptedVF`. -/
lemma simplexSimplexAdaptedVF_def {N : ℕ} {n : Fin N → ℕ}
    (a : Matrix (Fin N) (Fin N) ℝ) (α : ∀ j : Fin N, Matrix (Fin (n j)) (Fin (n j)) ℝ)
    (ε Φ Ψ Ω : ℝ) (x : HierSpace N n) :
    simplexSimplexAdaptedVF a α ε Φ Ψ Ω x =
      WithLp.toLp 2 fun idx ↦
        match idx with
        | Sum.inl j => Φ * simplexVF a (superProj x) j
        | Sum.inr ⟨j, i⟩ =>
            let b := subBumpFn ε j (superProj x)
            Ψ * simplexVF (α j) (subProj x j) i * b - Ω * (1 - b) * x (Sum.inr ⟨j, i⟩) :=
  rfl

/-- Superstructure component of `simplexSimplexAdaptedVF`. -/
@[simp]
theorem simplexSimplexAdaptedVF_inl {N : ℕ} {n : Fin N → ℕ}
    (a : Matrix (Fin N) (Fin N) ℝ) (α : ∀ j : Fin N, Matrix (Fin (n j)) (Fin (n j)) ℝ)
    (ε Φ Ψ Ω : ℝ) (x : HierSpace N n) (j : Fin N) :
    simplexSimplexAdaptedVF a α ε Φ Ψ Ω x (Sum.inl j) =
      Φ * simplexVF a (superProj x) j :=
  rfl

/-- Substructure component of `simplexSimplexAdaptedVF`. -/
@[simp]
theorem simplexSimplexAdaptedVF_inr {N : ℕ} {n : Fin N → ℕ}
    (a : Matrix (Fin N) (Fin N) ℝ) (α : ∀ j : Fin N, Matrix (Fin (n j)) (Fin (n j)) ℝ)
    (ε Φ Ψ Ω : ℝ) (x : HierSpace N n) (j : Fin N) (i : Fin (n j)) :
    simplexSimplexAdaptedVF a α ε Φ Ψ Ω x (Sum.inr ⟨j, i⟩) =
      Ψ * simplexVF (α j) (subProj x j) i * subBumpFn ε j (superProj x) -
        Ω * (1 - subBumpFn ε j (superProj x)) * x (Sum.inr ⟨j, i⟩) :=
  rfl

/-- The unadapted coupled simplex--simplex vector field (`\eqref{eq:simplex_simplex}`), obtained
from `simplexSimplexAdaptedVF` by setting `Φ = 1`, `Ψ = 1`, `Ω = 1`. -/
noncomputable def simplexSimplexVF {N : ℕ} {n : Fin N → ℕ}
    (a : Matrix (Fin N) (Fin N) ℝ) (α : ∀ j : Fin N, Matrix (Fin (n j)) (Fin (n j)) ℝ)
    (ε : ℝ) : HierSpace N n → HierSpace N n :=
  simplexSimplexAdaptedVF a α ε 1 1 1

/-- Definitional unfolding of `simplexSimplexVF`. -/
lemma simplexSimplexVF_def {N : ℕ} {n : Fin N → ℕ}
    (a : Matrix (Fin N) (Fin N) ℝ) (α : ∀ j : Fin N, Matrix (Fin (n j)) (Fin (n j)) ℝ)
    (ε : ℝ) :
    simplexSimplexVF a α ε = simplexSimplexAdaptedVF a α ε 1 1 1 :=
  rfl

/-- Pointwise evaluation of `simplexSimplexVF`. -/
@[simp]
theorem simplexSimplexVF_apply {N : ℕ} {n : Fin N → ℕ}
    (a : Matrix (Fin N) (Fin N) ℝ) (α : ∀ j : Fin N, Matrix (Fin (n j)) (Fin (n j)) ℝ)
    (ε : ℝ) (x : HierSpace N n) :
    simplexSimplexVF a α ε x = simplexSimplexAdaptedVF a α ε 1 1 1 x :=
  rfl

/-- The modified coupled vector field from Section 5.2 (`paper1_revision.tex:871-876`),
replacing the linear decay `-(1 - b^j_ε(X))` by `-(1 - b^j_ε(X))(1 - x^j_i)` so that inactive
substructure coordinates remain confined to `[0, 1]` and produce heteroclinic connections. -/
noncomputable def simplexSimplexHeteroclinicVF {N : ℕ} {n : Fin N → ℕ}
    (a : Matrix (Fin N) (Fin N) ℝ) (α : ∀ j : Fin N, Matrix (Fin (n j)) (Fin (n j)) ℝ)
    (ε : ℝ) (x : HierSpace N n) : HierSpace N n :=
  WithLp.toLp 2 fun idx ↦
    match idx with
    | Sum.inl j => simplexVF a (superProj x) j
    | Sum.inr ⟨j, i⟩ =>
        let b := subBumpFn ε j (superProj x)
        let xji := x (Sum.inr ⟨j, i⟩)
        simplexVF (α j) (subProj x j) i * b - (1 - b) * (1 - xji) * xji

/-- Definitional unfolding of `simplexSimplexHeteroclinicVF`. -/
lemma simplexSimplexHeteroclinicVF_def {N : ℕ} {n : Fin N → ℕ}
    (a : Matrix (Fin N) (Fin N) ℝ) (α : ∀ j : Fin N, Matrix (Fin (n j)) (Fin (n j)) ℝ)
    (ε : ℝ) (x : HierSpace N n) :
    simplexSimplexHeteroclinicVF a α ε x =
      WithLp.toLp 2 fun idx ↦
        match idx with
        | Sum.inl j => simplexVF a (superProj x) j
        | Sum.inr ⟨j, i⟩ =>
            let b := subBumpFn ε j (superProj x)
            let xji := x (Sum.inr ⟨j, i⟩)
            simplexVF (α j) (subProj x j) i * b - (1 - b) * (1 - xji) * xji :=
  rfl

/-- Superstructure component of `simplexSimplexHeteroclinicVF`. -/
@[simp]
theorem simplexSimplexHeteroclinicVF_inl {N : ℕ} {n : Fin N → ℕ}
    (a : Matrix (Fin N) (Fin N) ℝ) (α : ∀ j : Fin N, Matrix (Fin (n j)) (Fin (n j)) ℝ)
    (ε : ℝ) (x : HierSpace N n) (j : Fin N) :
    simplexSimplexHeteroclinicVF a α ε x (Sum.inl j) = simplexVF a (superProj x) j :=
  rfl

/-- Substructure component of `simplexSimplexHeteroclinicVF`. -/
@[simp]
theorem simplexSimplexHeteroclinicVF_inr {N : ℕ} {n : Fin N → ℕ}
    (a : Matrix (Fin N) (Fin N) ℝ) (α : ∀ j : Fin N, Matrix (Fin (n j)) (Fin (n j)) ℝ)
    (ε : ℝ) (x : HierSpace N n) (j : Fin N) (i : Fin (n j)) :
    simplexSimplexHeteroclinicVF a α ε x (Sum.inr ⟨j, i⟩) =
      simplexVF (α j) (subProj x j) i * subBumpFn ε j (superProj x) -
        (1 - subBumpFn ε j (superProj x)) * (1 - x (Sum.inr ⟨j, i⟩)) * x (Sum.inr ⟨j, i⟩) :=
  rfl

end SimplexAndBump

end Papers.arxiv_2603_06157
