module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Pasechnyuk-Vilensky,
   "Order-Sensitive Sequential Interventions on Ideal Lattices", arXiv:2604.26472,
   https://arxiv.org/abs/2604.26472. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_26472.StateSpace
public import Papers.arxiv_2604_26472.Diamonds
public import Papers.arxiv_2604_26472.Curvature
public import PaperLib.Order.UpperLower.Covering
public import PaperLib.Combinatorics.Digraph.RootedForest

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cube Consistency and Global Realizability

This module formalizes Section 5 (`\label{sec:integrability}`) and Appendix C
(`\label{app:integrability}`) of Dmitry Pasechnyuk-Vilensky, *Order-Sensitive Sequential
Interventions on Ideal Lattices* (`arXiv:2604.26472`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `DiamondField`, `curvatureField`, `ThreeCube`, `IsCubeConsistent`, `IsSourceCubeConsistent`,
  `discrete_bianchi`: diamond fields $\kappa$, curvature fields $\kappa_g$, three-cubes
  $(I; u, v, w)$ with $u <_\tau v <_\tau w$, repaired cube consistency, and discrete Bianchi.
- `maxElem`, `peelMax`, `treeEdge`, `ReferenceTreeGauge`, `hasseDigraph`, `referenceTree`,
  `referenceTree_le_hasseDigraph`, `referenceTree_isRootedTree`,
  `referenceTree_existsUnique_root`, `referenceTree_root_eq_bot`: $<_\tau$-maximum $m(K)$,
  peeled ideal $K^- := K \setminus \{m(K)\}$, reference-tree edges $K^- \to K$, Hasse digraph,
  and proof that $T_\tau$ is a rooted spanning tree rooted at $\bot$.
- `edgeOrderDeficit`, `zeroGaugeField`, `diamondOrderDeficit`, `zero_gauge_integrability`:
  recursive zero-gauge edge field $g^{(0)}$ on $\delta(I, a)$ and uniqueness of zero-gauge
  realization.
- `treeIntegrationPotential`, `tree_integration`, `gradientShift`, `curvature_gradient_shift`,
  `integrability_with_gauge`, `realizable_iff_isCubeConsistent`: tree integration, gradient
  invariance, unique realizability with reference-tree gauge $\alpha$, and global realizability.
- `bool3LinearExt`, `bool3Cube`, `bool3_integrability_witness`, `bool3_not_realizable_witness`,
  `not_isSourceCubeConsistent_curvatureField_bool3`,
  `exists_isSourceCubeConsistent_not_realizable_bool3`: concrete non-degenerate witnesses and
  erratum counterexamples on `Bool × Bool × Bool`.

## Source correspondence (`nipsreal.tex`)

- Section `\label{sec:integrability}`: `ThreeCube` (`top`, `booleanIntervalOrderIso`, `face₁₂`,
  `face₁₂Top`, `face₁₃`, `face₁₃Top`, `face₂₃`, `face₂₃Top`); `\label{eq:cube-consistency}`
  (`IsCubeConsistent`, `IsSourceCubeConsistent`); `\label{prop:bianchi-main}` (`discrete_bianchi`,
  `not_isSourceCubeConsistent_curvatureField_bool3`); reference-tree scores (`maxElem`, `peelMax`,
  `treeEdge`, `ReferenceTreeGauge`); `\label{thm:integrability-main}` (`integrability_with_gauge`,
  `realizable_iff_isCubeConsistent`).
- Appendix `\label{app:integrability}`: `\label{lem:tree-app}` (`hasseDigraph`, `referenceTree`,
  `referenceTree_le_hasseDigraph`, `referenceTree_isRootedTree`, `referenceTree_existsUnique_root`,
  `referenceTree_root_eq_bot`); `\label{thm:zero-gauge-app}` (`\label{eq:delta-recursion}`,
  `\label{eq:zero-gauge-base}`, `\label{eq:zero-gauge-recursion}`: `edgeOrderDeficit`,
  `zeroGaugeField`, `diamondOrderDeficit`, `zero_gauge_integrability`);
  `\label{lem:tree-potential-app}` / `\label{eq:tree-integration}` (`treeIntegrationPotential`,
  `tree_integration`); `\label{lem:gradient-app}` / `\label{eq:gradient-shift}` (`gradientShift`,
  `curvature_gradient_shift`).

-/

@[expose] public section

namespace Papers.arxiv_2604_26472

/-! ### Diamond Fields, Three-Cubes, Cube Consistency, and Discrete Bianchi -/

section ThreeCubes

/-- A local diamond field assigning a real scalar $\kappa(d)$ to every elementary diamond $d$. -/
abbrev DiamondField {S : Type*} [PartialOrder S] [Fintype S] (τ : LinearExt S) : Type _ :=
  Diamond τ → ℝ

/-- The curvature field $\kappa_g$ induced by an edge field $g$. -/
def curvatureField {S : Type*} [PartialOrder S] [Fintype S] (τ : LinearExt S)
    (g : EdgeField S) : DiamondField τ :=
  fun d ↦ diamondCurvature g d

/-- Definitional unfolding of `curvatureField`. -/
lemma curvatureField_def {S : Type*} [PartialOrder S] [Fintype S] (τ : LinearExt S)
    (g : EdgeField S) : curvatureField τ g = fun d ↦ diamondCurvature g d := rfl

@[simp, grind =]
lemma curvatureField_apply {S : Type*} [PartialOrder S] [Fintype S] (τ : LinearExt S)
    (g : EdgeField S) (d : Diamond τ) : curvatureField τ g d = diamondCurvature g d := rfl

/-- Additivity of `curvatureField` in the edge field `g`. -/
lemma curvatureField_add {S : Type*} [PartialOrder S] [Fintype S] (τ : LinearExt S)
    (g₁ g₂ : EdgeField S) :
    curvatureField τ (g₁ + g₂) = curvatureField τ g₁ + curvatureField τ g₂ := by
  ext d; exact diamondCurvature_add g₁ g₂ d

/-- Subtractivity of `curvatureField` in the edge field `g`. -/
lemma curvatureField_sub {S : Type*} [PartialOrder S] [Fintype S] (τ : LinearExt S)
    (g₁ g₂ : EdgeField S) :
    curvatureField τ (g₁ - g₂) = curvatureField τ g₁ - curvatureField τ g₂ := by
  ext d; exact diamondCurvature_sub g₁ g₂ d

/-- Scalar homogeneity of `curvatureField` in the edge field `g`. -/
lemma curvatureField_smul {S : Type*} [PartialOrder S] [Fintype S] (τ : LinearExt S)
    (c : ℝ) (g : EdgeField S) :
    curvatureField τ (c • g) = c • curvatureField τ g := by
  ext d; exact diamondCurvature_smul c g d

/-- Curvature field of the zero edge field vanishes identically. -/
@[simp]
lemma curvatureField_zero {S : Type*} [PartialOrder S] [Fintype S] (τ : LinearExt S) :
    curvatureField τ (0 : EdgeField S) = 0 := by
  ext d; exact diamondCurvature_zero d

/-- Negating an edge field negates its curvature field. -/
@[simp]
lemma curvatureField_neg {S : Type*} [PartialOrder S] [Fintype S] (τ : LinearExt S)
    (g : EdgeField S) : curvatureField τ (-g) = -curvatureField τ g := by
  ext d; exact diamondCurvature_neg g d

/-- A three-cube $c = (I; u, v, w)$ above a base ideal $I \in J(P)$, consisting of three
admissible additions $u, v, w \in \mathcal{A}(I)$ with $u <_\tau v <_\tau w$. Pairwise
incomparability $u \parallel v \parallel w$ follows from `isAntichain_admissibleAdditions`. -/
@[ext]
structure ThreeCube {S : Type*} [PartialOrder S] [Fintype S] (τ : LinearExt S) where
  /-- Base ideal `I`. -/
  base : LowerSet S
  /-- First corner action `u`, preceding `v` in `τ`. -/
  fst : S
  /-- Second corner action `v`, between `u` and `w` in `τ`. -/
  snd : S
  /-- Third corner action `w`, following `v` in `τ`. -/
  thd : S
  /-- Admissibility witness `u ∈ admissibleAdditions base`. -/
  fst_mem : fst ∈ admissibleAdditions base
  /-- Admissibility witness `v ∈ admissibleAdditions base`. -/
  snd_mem : snd ∈ admissibleAdditions base
  /-- Admissibility witness `w ∈ admissibleAdditions base`. -/
  thd_mem : thd ∈ admissibleAdditions base
  /-- Linear extension ordering `u <_\tau v`. -/
  lt₁₂ : τ.lt fst snd
  /-- Linear extension ordering `v <_\tau w`. -/
  lt₂₃ : τ.lt snd thd

variable {S : Type*} [PartialOrder S] [Fintype S] {τ : LinearExt S}

instance ThreeCube.instFinite (τ : LinearExt S) : Finite (ThreeCube τ) :=
  Finite.of_injective (fun c ↦ (c.base, c.fst, c.snd, c.thd)) fun _ _ h ↦
    ThreeCube.ext (congr_arg Prod.fst h) (congr_arg (fun p ↦ p.2.1) h)
      (congr_arg (fun p ↦ p.2.2.1) h) (congr_arg (fun p ↦ p.2.2.2) h)

noncomputable instance ThreeCube.instFintype (τ : LinearExt S) : Fintype (ThreeCube τ) :=
  Fintype.ofFinite _

omit [Fintype S] in
private lemma insertAdmissible_comm (I : LowerSet S) {a b : S}
    (ha : a ∈ admissibleAdditions I) (hb : b ∈ admissibleAdditions I) (hab : a ≠ b) :
    insertAdmissible (insertAdmissible I a ha) b
        (mem_admissibleAdditions_insertAdmissible ha hb hab) =
      insertAdmissible (insertAdmissible I b hb) a
        (mem_admissibleAdditions_insertAdmissible hb ha hab.symm) := by
  refine SetLike.ext fun x ↦ ?_
  rw [mem_insertAdmissible_iff, mem_insertAdmissible_iff, mem_insertAdmissible_iff,
    mem_insertAdmissible_iff]
  tauto

omit [Fintype S] in
private lemma edge_eq_of_base (g : EdgeField S) {I₁ I₂ : LowerSet S} {a : S}
    (ha₁ : a ∈ admissibleAdditions I₁) (ha₂ : a ∈ admissibleAdditions I₂) (h : I₁ = I₂) :
    g ⟨I₁, a, ha₁⟩ = g ⟨I₂, a, ha₂⟩ :=
  congrArg g (AdmissibleEdge.ext h rfl)

namespace ThreeCube

/-- Strict linear-extension ordering `c.fst <_\tau c.thd`. -/
lemma lt₁₃ (c : ThreeCube τ) : τ.lt c.fst c.thd := lt_trans c.lt₁₂ c.lt₂₃
/-- Distinctness `c.fst ≠ c.snd`. -/
lemma ne₁₂ (c : ThreeCube τ) : c.fst ≠ c.snd := (τ.lt_iff_le_and_ne.mp c.lt₁₂).2
/-- Distinctness `c.snd ≠ c.thd`. -/
lemma ne₂₃ (c : ThreeCube τ) : c.snd ≠ c.thd := (τ.lt_iff_le_and_ne.mp c.lt₂₃).2
/-- Distinctness `c.fst ≠ c.thd`. -/
lemma ne₁₃ (c : ThreeCube τ) : c.fst ≠ c.thd := (τ.lt_iff_le_and_ne.mp c.lt₁₃).2

/-- Incomparability `c.fst ∥ c.snd` in `S`. -/
lemma incomp₁₂ (c : ThreeCube τ) : ¬ c.fst ≤ c.snd ∧ ¬ c.snd ≤ c.fst :=
  ⟨fun h ↦ isAntichain_admissibleAdditions c.base c.fst_mem c.snd_mem c.ne₁₂ h,
   fun h ↦ isAntichain_admissibleAdditions c.base c.snd_mem c.fst_mem c.ne₁₂.symm h⟩
/-- Incomparability `c.fst ∥ c.thd` in `S`. -/
lemma incomp₁₃ (c : ThreeCube τ) : ¬ c.fst ≤ c.thd ∧ ¬ c.thd ≤ c.fst :=
  ⟨fun h ↦ isAntichain_admissibleAdditions c.base c.fst_mem c.thd_mem c.ne₁₃ h,
   fun h ↦ isAntichain_admissibleAdditions c.base c.thd_mem c.fst_mem c.ne₁₃.symm h⟩
/-- Incomparability `c.snd ∥ c.thd` in `S`. -/
lemma incomp₂₃ (c : ThreeCube τ) : ¬ c.snd ≤ c.thd ∧ ¬ c.thd ≤ c.snd :=
  ⟨fun h ↦ isAntichain_admissibleAdditions c.base c.snd_mem c.thd_mem c.ne₂₃ h,
   fun h ↦ isAntichain_admissibleAdditions c.base c.thd_mem c.snd_mem c.ne₂₃.symm h⟩

/-- Admissibility of `c.snd` after inserting `c.fst` into `c.base`. -/
lemma snd_mem_insert₁ (c : ThreeCube τ) :
    c.snd ∈ admissibleAdditions (insertAdmissible c.base c.fst c.fst_mem) :=
  mem_admissibleAdditions_insertAdmissible c.fst_mem c.snd_mem c.ne₁₂
/-- Admissibility of `c.thd` after inserting `c.fst` into `c.base`. -/
lemma thd_mem_insert₁ (c : ThreeCube τ) :
    c.thd ∈ admissibleAdditions (insertAdmissible c.base c.fst c.fst_mem) :=
  mem_admissibleAdditions_insertAdmissible c.fst_mem c.thd_mem c.ne₁₃
/-- Admissibility of `c.fst` after inserting `c.snd` into `c.base`. -/
lemma fst_mem_insert₂ (c : ThreeCube τ) :
    c.fst ∈ admissibleAdditions (insertAdmissible c.base c.snd c.snd_mem) :=
  mem_admissibleAdditions_insertAdmissible c.snd_mem c.fst_mem c.ne₁₂.symm
/-- Admissibility of `c.thd` after inserting `c.snd` into `c.base`. -/
lemma thd_mem_insert₂ (c : ThreeCube τ) :
    c.thd ∈ admissibleAdditions (insertAdmissible c.base c.snd c.snd_mem) :=
  mem_admissibleAdditions_insertAdmissible c.snd_mem c.thd_mem c.ne₂₃
/-- Admissibility of `c.fst` after inserting `c.thd` into `c.base`. -/
lemma fst_mem_insert₃ (c : ThreeCube τ) :
    c.fst ∈ admissibleAdditions (insertAdmissible c.base c.thd c.thd_mem) :=
  mem_admissibleAdditions_insertAdmissible c.thd_mem c.fst_mem c.ne₁₃.symm
/-- Admissibility of `c.snd` after inserting `c.thd` into `c.base`. -/
lemma snd_mem_insert₃ (c : ThreeCube τ) :
    c.snd ∈ admissibleAdditions (insertAdmissible c.base c.thd c.thd_mem) :=
  mem_admissibleAdditions_insertAdmissible c.thd_mem c.snd_mem c.ne₂₃.symm
/-- Admissibility of `c.thd` after inserting `c.fst` and `c.snd` into `c.base`. -/
lemma thd_mem_insert₁₂ (c : ThreeCube τ) :
    c.thd ∈ admissibleAdditions
      (insertAdmissible (insertAdmissible c.base c.fst c.fst_mem) c.snd c.snd_mem_insert₁) :=
  mem_admissibleAdditions_insertAdmissible c.snd_mem_insert₁ c.thd_mem_insert₁ c.ne₂₃

/-- Top ideal `I ∪ {u, v, w}` of a three-cube `c = (I; u, v, w)`. -/
def top (c : ThreeCube τ) : LowerSet S :=
  insertAdmissible
    (insertAdmissible (insertAdmissible c.base c.fst c.fst_mem) c.snd c.snd_mem_insert₁)
    c.thd c.thd_mem_insert₁₂

/-- Definitional unfolding of `ThreeCube.top`. -/
lemma top_def (c : ThreeCube τ) :
    c.top = insertAdmissible
      (insertAdmissible (insertAdmissible c.base c.fst c.fst_mem) c.snd c.snd_mem_insert₁)
      c.thd c.thd_mem_insert₁₂ := rfl

@[simp, grind =]
lemma mem_top_iff (c : ThreeCube τ) (x : S) :
    x ∈ c.top ↔ x = c.thd ∨ x = c.snd ∨ x = c.fst ∨ x ∈ c.base := Iff.rfl

/-- Join expression for `ThreeCube.top`. -/
lemma top_eq_sup (c : ThreeCube τ) :
    c.top = c.base ⊔ LowerSet.Iic c.fst ⊔ LowerSet.Iic c.snd ⊔ LowerSet.Iic c.thd := by
  rw [top_def, insertAdmissible_eq_sup_Iic, insertAdmissible_eq_sup_Iic,
    insertAdmissible_eq_sup_Iic]

/-- Subset containment of `{c.fst, c.snd, c.thd}` in `admissibleAdditions c.base`. -/
lemma triple_subset_admissibleAdditions (c : ThreeCube τ) :
    ({c.fst, c.snd, c.thd} : Set S) ⊆ admissibleAdditions c.base := by
  intro x hx
  rcases hx with rfl | rfl | rfl
  exacts [c.fst_mem, c.snd_mem, c.thd_mem]

/-- Characterization of `ThreeCube.top` via `lowerSetUnion`. -/
lemma top_eq_lowerSetUnion (c : ThreeCube τ) :
    c.top = lowerSetUnion c.base c.triple_subset_admissibleAdditions Set.Subset.rfl := by
  ext x
  simp only [SetLike.mem_coe, mem_top_iff, mem_lowerSetUnion_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  tauto

/-- Canonical Boolean-lattice order isomorphism `[I, I ∪ {u, v, w}] ≃o Set {u, v, w}` for a
three-cube `c = (I; u, v, w)`. -/
def booleanIntervalOrderIso (c : ThreeCube τ) :
    Set.Icc c.base c.top ≃o Set ({c.fst, c.snd, c.thd} : Set S) :=
  (Set.orderIsoOfEq _ _ (by rw [c.top_eq_lowerSetUnion])).trans
    (Papers.arxiv_2604_26472.booleanIntervalOrderIso c.base c.triple_subset_admissibleAdditions)

/-- Strict inclusion `c.base < c.top`. -/
lemma base_lt_top (c : ThreeCube τ) : c.base < c.top :=
  (lt_insertAdmissible c.base c.fst c.fst_mem).trans
    ((lt_insertAdmissible _ c.snd c.snd_mem_insert₁).trans
      (lt_insertAdmissible _ c.thd c.thd_mem_insert₁₂))

/-- Bottom `(u, v)` face `(I; u, v)` of a three-cube `(I; u, v, w)`. -/
def face₁₂ (c : ThreeCube τ) : Diamond τ := ⟨c.base, c.fst, c.snd, c.fst_mem, c.snd_mem, c.lt₁₂⟩
/-- Top `(u, v)` face `(I ∪ {w}; u, v)` of a three-cube `(I; u, v, w)`. -/
def face₁₂Top (c : ThreeCube τ) : Diamond τ :=
  ⟨insertAdmissible c.base c.thd c.thd_mem, c.fst, c.snd, c.fst_mem_insert₃, c.snd_mem_insert₃,
    c.lt₁₂⟩
/-- Bottom `(u, w)` face `(I; u, w)` of a three-cube `(I; u, v, w)`. -/
def face₁₃ (c : ThreeCube τ) : Diamond τ := ⟨c.base, c.fst, c.thd, c.fst_mem, c.thd_mem, c.lt₁₃⟩
/-- Top `(u, w)` face `(I ∪ {v}; u, w)` of a three-cube `(I; u, v, w)`. -/
def face₁₃Top (c : ThreeCube τ) : Diamond τ :=
  ⟨insertAdmissible c.base c.snd c.snd_mem, c.fst, c.thd, c.fst_mem_insert₂, c.thd_mem_insert₂,
    c.lt₁₃⟩
/-- Bottom `(v, w)` face `(I; v, w)` of a three-cube `(I; u, v, w)`. -/
def face₂₃ (c : ThreeCube τ) : Diamond τ := ⟨c.base, c.snd, c.thd, c.snd_mem, c.thd_mem, c.lt₂₃⟩
/-- Top `(v, w)` face `(I ∪ {u}; v, w)` of a three-cube `(I; u, v, w)`. -/
def face₂₃Top (c : ThreeCube τ) : Diamond τ :=
  ⟨insertAdmissible c.base c.fst c.fst_mem, c.snd, c.thd, c.snd_mem_insert₁, c.thd_mem_insert₁,
    c.lt₂₃⟩

@[simp] lemma face₁₂_base (c : ThreeCube τ) : c.face₁₂.base = c.base := rfl
@[simp] lemma face₁₂_fst (c : ThreeCube τ) : c.face₁₂.fst = c.fst := rfl
@[simp] lemma face₁₂_snd (c : ThreeCube τ) : c.face₁₂.snd = c.snd := rfl
@[simp] lemma face₁₂Top_base (c : ThreeCube τ) :
    c.face₁₂Top.base = insertAdmissible c.base c.thd c.thd_mem := rfl
@[simp] lemma face₁₂Top_fst (c : ThreeCube τ) : c.face₁₂Top.fst = c.fst := rfl
@[simp] lemma face₁₂Top_snd (c : ThreeCube τ) : c.face₁₂Top.snd = c.snd := rfl
@[simp] lemma face₁₃_base (c : ThreeCube τ) : c.face₁₃.base = c.base := rfl
@[simp] lemma face₁₃_fst (c : ThreeCube τ) : c.face₁₃.fst = c.fst := rfl
@[simp] lemma face₁₃_snd (c : ThreeCube τ) : c.face₁₃.snd = c.thd := rfl
@[simp] lemma face₁₃Top_base (c : ThreeCube τ) :
    c.face₁₃Top.base = insertAdmissible c.base c.snd c.snd_mem := rfl
@[simp] lemma face₁₃Top_fst (c : ThreeCube τ) : c.face₁₃Top.fst = c.fst := rfl
@[simp] lemma face₁₃Top_snd (c : ThreeCube τ) : c.face₁₃Top.snd = c.thd := rfl
@[simp] lemma face₂₃_base (c : ThreeCube τ) : c.face₂₃.base = c.base := rfl
@[simp] lemma face₂₃_fst (c : ThreeCube τ) : c.face₂₃.fst = c.snd := rfl
@[simp] lemma face₂₃_snd (c : ThreeCube τ) : c.face₂₃.snd = c.thd := rfl
@[simp] lemma face₂₃Top_base (c : ThreeCube τ) :
    c.face₂₃Top.base = insertAdmissible c.base c.fst c.fst_mem := rfl
@[simp] lemma face₂₃Top_fst (c : ThreeCube τ) : c.face₂₃Top.fst = c.snd := rfl
@[simp] lemma face₂₃Top_snd (c : ThreeCube τ) : c.face₂₃Top.snd = c.thd := rfl

end ThreeCube

/-- Cube consistency of a diamond field $\kappa$: on every three-cube $c = (I; u, v, w)$ with
$u <_\tau v <_\tau w$, the alternating boundary face sum vanishes,
$\kappa(I; u, v) - \kappa(I \cup \{w\}; u, v) - \kappa(I; u, w) + \kappa(I \cup \{v\}; u, w) +
\kappa(I; v, w) - \kappa(I \cup \{u\}; v, w) = 0$. -/
def IsCubeConsistent (κ : DiamondField τ) : Prop :=
  ∀ c : ThreeCube τ,
    κ c.face₁₂ - κ c.face₁₂Top - κ c.face₁₃ + κ c.face₁₃Top + κ c.face₂₃ -
      κ c.face₂₃Top = 0

/-- Characterization of `IsCubeConsistent`. -/
lemma isCubeConsistent_iff (κ : DiamondField τ) :
    IsCubeConsistent κ ↔
      ∀ c : ThreeCube τ,
        κ c.face₁₂ - κ c.face₁₂Top - κ c.face₁₃ + κ c.face₁₃Top + κ c.face₂₃ -
          κ c.face₂₃Top = 0 := Iff.rfl

/-- Literal middle-sign variant of cube consistency printed in the source display,
$\kappa(I; u, v) - \kappa(I \cup \{w\}; u, v) + \kappa(I; u, w) - \kappa(I \cup \{v\}; u, w) +
\kappa(I; v, w) - \kappa(I \cup \{u\}; v, w) = 0$, retained alongside `IsCubeConsistent` for
documenting the middle-pair sign discrepancy. -/
def IsSourceCubeConsistent (κ : DiamondField τ) : Prop :=
  ∀ c : ThreeCube τ,
    κ c.face₁₂ - κ c.face₁₂Top + κ c.face₁₃ - κ c.face₁₃Top + κ c.face₂₃ -
      κ c.face₂₃Top = 0

/-- Characterization of `IsSourceCubeConsistent`. -/
lemma isSourceCubeConsistent_iff (κ : DiamondField τ) :
    IsSourceCubeConsistent κ ↔
      ∀ c : ThreeCube τ,
        κ c.face₁₂ - κ c.face₁₂Top + κ c.face₁₃ - κ c.face₁₃Top + κ c.face₂₃ -
          κ c.face₂₃Top = 0 := Iff.rfl

/-- Discrete Bianchi identity: the curvature field `curvatureField τ g` of every edge field `g` is
cube-consistent. -/
theorem discrete_bianchi (τ : LinearExt S) (g : EdgeField S) :
    IsCubeConsistent (curvatureField τ g) := by
  intro c
  simp only [curvatureField_apply, diamondCurvature_def,
    ThreeCube.face₁₂, ThreeCube.face₁₂Top, ThreeCube.face₁₃, ThreeCube.face₁₃Top,
    ThreeCube.face₂₃, ThreeCube.face₂₃Top]
  rw [edge_eq_of_base g _
      (mem_admissibleAdditions_insertAdmissible c.thd_mem_insert₂ c.fst_mem_insert₂ c.ne₁₃.symm)
      (insertAdmissible_comm c.base c.thd_mem c.snd_mem c.ne₂₃.symm),
    edge_eq_of_base g _
      (mem_admissibleAdditions_insertAdmissible c.thd_mem_insert₁ c.snd_mem_insert₁ c.ne₂₃.symm)
      (insertAdmissible_comm c.base c.thd_mem c.fst_mem c.ne₁₃.symm),
    edge_eq_of_base g _ c.thd_mem_insert₁₂
      (insertAdmissible_comm c.base c.snd_mem c.fst_mem c.ne₁₂.symm)]
  ring

end ThreeCubes

/-! ### Reference Tree (`m(K)`, `K^-`, and Rooted Spanning Tree Structure) -/

section ReferenceTree

variable {S : Type*} [PartialOrder S] [Fintype S]

private lemma eq_bot_of_sdiffFinset_card_eq_zero {L : LowerSet S}
    (hL : (sdiffFinset ⊥ L).card = 0) : L = ⊥ := by
  refine SetLike.ext fun x ↦ ?_
  have hemp : sdiffFinset (⊥ : LowerSet S) L = ∅ := Finset.card_eq_zero.mp hL
  have hx : x ∉ sdiffFinset (⊥ : LowerSet S) L := hemp ▸ Finset.notMem_empty x
  rw [mem_sdiffFinset_iff] at hx
  exact ⟨fun hxL ↦ (hx ⟨hxL, LowerSet.notMem_bot⟩).elim, fun hxB ↦ (LowerSet.notMem_bot hxB).elim⟩

/-- Existence of a $<_\tau$-maximum element in any nonempty lower set `K`. -/
lemma exists_maxElem (τ : LinearExt S) (K : LowerSet S) (hK : K ≠ ⊥) :
    ∃ m ∈ K, ∀ x ∈ K, τ.le x m := by
  have hne : (sdiffFinset ⊥ K).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact hK (eq_bot_of_sdiffFinset_card_eq_zero (congrArg Finset.card hemp))
  obtain ⟨m, hm_mem, hm_max⟩ :=
    Finset.exists_max_image (sdiffFinset ⊥ K) (fun x ↦ τ.toEquiv.symm x) hne
  rw [mem_sdiffFinset_iff] at hm_mem
  exact ⟨m, hm_mem.1, fun x hxK ↦
    hm_max x ((mem_sdiffFinset_iff ⊥ K x).mpr ⟨hxK, LowerSet.notMem_bot⟩)⟩

/-- The $<_\tau$-maximum element $m(K)$ of a nonempty lower set $K \neq \bot$. -/
noncomputable def maxElem (τ : LinearExt S) (K : LowerSet S) (hK : K ≠ ⊥) : S :=
  Classical.choose (exists_maxElem τ K hK)

/-- Membership `maxElem τ K hK ∈ K`. -/
lemma maxElem_mem (τ : LinearExt S) (K : LowerSet S) (hK : K ≠ ⊥) : maxElem τ K hK ∈ K :=
  (Classical.choose_spec (exists_maxElem τ K hK)).1

/-- Maximality in `<_\tau`: every element of `K` precedes `maxElem τ K hK` in `τ`. -/
lemma le_maxElem_tau (τ : LinearExt S) (K : LowerSet S) (hK : K ≠ ⊥) {x : S} (hx : x ∈ K) :
    τ.le x (maxElem τ K hK) :=
  (Classical.choose_spec (exists_maxElem τ K hK)).2 x hx

/-- Uniqueness characterization of `maxElem τ K hK` as the $<_\tau$-maximum of `K`. -/
lemma eq_maxElem_of_forall_le (τ : LinearExt S) (K : LowerSet S) (hK : K ≠ ⊥) {m : S}
    (hm : m ∈ K) (hle : ∀ x ∈ K, τ.le x m) : m = maxElem τ K hK :=
  antisymm (le_maxElem_tau τ K hK hm) (hle _ (maxElem_mem τ K hK))

/-- The $<_\tau$-maximum element `maxElem τ K hK` is maximal in `K`. -/
lemma maximal_maxElem (τ : LinearExt S) (K : LowerSet S) (hK : K ≠ ⊥) :
    Maximal (· ∈ K) (maxElem τ K hK) :=
  ⟨maxElem_mem τ K hK, fun _ hy hle ↦
    (antisymm (le_maxElem_tau τ K hK hy) (τ.le_of_le hle)).le⟩

/-- Peeled ideal $K^- := K \setminus \{m(K)\}$ obtained by removing the $<_\tau$-maximum element
from a nonempty ideal $K$. -/
noncomputable def peelMax (τ : LinearExt S) (K : LowerSet S) (hK : K ≠ ⊥) : LowerSet S :=
  LowerSet.eraseMax K (maximal_maxElem τ K hK)

/-- Definitional unfolding of `peelMax`. -/
lemma peelMax_def (τ : LinearExt S) (K : LowerSet S) (hK : K ≠ ⊥) :
    peelMax τ K hK = LowerSet.eraseMax K (maximal_maxElem τ K hK) := rfl

@[simp, grind =]
lemma mem_peelMax_iff (τ : LinearExt S) (K : LowerSet S) (hK : K ≠ ⊥) (x : S) :
    x ∈ peelMax τ K hK ↔ x ∈ K ∧ x ≠ maxElem τ K hK :=
  LowerSet.mem_eraseMax_iff K (maximal_maxElem τ K hK) x

/-- Inclusion `peelMax τ K hK ≤ K`. -/
lemma peelMax_le (τ : LinearExt S) (K : LowerSet S) (hK : K ≠ ⊥) : peelMax τ K hK ≤ K :=
  LowerSet.eraseMax_le K (maximal_maxElem τ K hK)

/-- Strict inclusion `peelMax τ K hK < K`. -/
lemma peelMax_lt (τ : LinearExt S) (K : LowerSet S) (hK : K ≠ ⊥) : peelMax τ K hK < K :=
  LowerSet.eraseMax_lt K (maximal_maxElem τ K hK)

/-- Covering relation `peelMax τ K hK ⋖ K` in `LowerSet S`. -/
lemma peelMax_covBy (τ : LinearExt S) (K : LowerSet S) (hK : K ≠ ⊥) : peelMax τ K hK ⋖ K :=
  LowerSet.eraseMax_covBy K (maximal_maxElem τ K hK)

/-- The $<_\tau$-maximum element `maxElem τ K hK` is an admissible addition above `peelMax τ K hK`.
-/
lemma maxElem_mem_admissibleAdditions_peelMax (τ : LinearExt S) (K : LowerSet S) (hK : K ≠ ⊥) :
    maxElem τ K hK ∈ admissibleAdditions (peelMax τ K hK) :=
  ⟨fun hmem ↦ ((mem_peelMax_iff τ K hK _).mp hmem).2 rfl,
   fun u hu ↦ (mem_peelMax_iff τ K hK u).mpr ⟨K.lower hu.le (maxElem_mem τ K hK), hu.ne⟩⟩

/-- Inserting `maxElem τ K hK` back into `peelMax τ K hK` recovers `K`. -/
@[simp, grind =]
lemma insertAdmissible_peelMax_maxElem (τ : LinearExt S) (K : LowerSet S) (hK : K ≠ ⊥) :
    insertAdmissible (peelMax τ K hK) (maxElem τ K hK)
        (maxElem_mem_admissibleAdditions_peelMax τ K hK) = K := by
  refine SetLike.ext fun x ↦ ?_
  rw [mem_insertAdmissible_iff, mem_peelMax_iff]
  refine ⟨fun h ↦ h.elim (fun hx ↦ hx ▸ maxElem_mem τ K hK) And.left, fun hx ↦ ?_⟩
  by_cases hxm : x = maxElem τ K hK
  · exact Or.inl hxm
  · exact Or.inr ⟨hx, hxm⟩

private lemma sdiffFinset_bot_peelMax (τ : LinearExt S) (K : LowerSet S) (hK : K ≠ ⊥) :
    (sdiffFinset ⊥ (peelMax τ K hK)).card + 1 = (sdiffFinset ⊥ K).card := by
  classical
  have heq : sdiffFinset ⊥ (peelMax τ K hK) = (sdiffFinset ⊥ K).erase (maxElem τ K hK) := by
    ext x
    simp only [mem_sdiffFinset_iff, mem_peelMax_iff, Finset.mem_erase, LowerSet.notMem_bot,
      not_false_eq_true, and_true]
    tauto
  rw [heq]
  exact Finset.card_erase_add_one
    ((mem_sdiffFinset_iff ⊥ K _).mpr ⟨maxElem_mem τ K hK, LowerSet.notMem_bot⟩)

private lemma lowerSet_peel_ind (τ : LinearExt S) {P : LowerSet S → Prop}
    (hbot : P ⊥) (hstep : ∀ (K : LowerSet S) (hK : K ≠ ⊥), P (peelMax τ K hK) → P K) :
    ∀ K : LowerSet S, P K := by
  have haux : ∀ n : ℕ, ∀ K : LowerSet S, (sdiffFinset ⊥ K).card ≤ n → P K := by
    intro n
    induction n with
    | zero =>
      intro K hK
      rw [eq_bot_of_sdiffFinset_card_eq_zero (Nat.eq_zero_of_le_zero hK)]
      exact hbot
    | succ n ih =>
      intro K hK
      by_cases hKbot : K = ⊥
      · exact hKbot ▸ hbot
      · have hcard := sdiffFinset_bot_peelMax τ K hKbot
        exact hstep K hKbot (ih (peelMax τ K hKbot) (by omega))
  exact fun K ↦ haux (sdiffFinset ⊥ K).card K le_rfl

/-- The canonical reference-tree edge `(K^-, m(K))` entering a nonempty ideal `K`. -/
noncomputable def treeEdge (τ : LinearExt S) (K : LowerSet S) (hK : K ≠ ⊥) :
    AdmissibleEdge S :=
  ⟨peelMax τ K hK, maxElem τ K hK, maxElem_mem_admissibleAdditions_peelMax τ K hK⟩

/-- Definitional unfolding of `treeEdge`. -/
lemma treeEdge_def (τ : LinearExt S) (K : LowerSet S) (hK : K ≠ ⊥) :
    treeEdge τ K hK =
      ⟨peelMax τ K hK, maxElem τ K hK, maxElem_mem_admissibleAdditions_peelMax τ K hK⟩ := rfl
@[simp, grind =]
lemma treeEdge_base (τ : LinearExt S) (K : LowerSet S) (hK : K ≠ ⊥) :
    (treeEdge τ K hK).base = peelMax τ K hK := rfl
@[simp, grind =]
lemma treeEdge_act (τ : LinearExt S) (K : LowerSet S) (hK : K ≠ ⊥) :
    (treeEdge τ K hK).act = maxElem τ K hK := rfl
@[simp, grind =]
lemma treeEdge_target (τ : LinearExt S) (K : LowerSet S) (hK : K ≠ ⊥) :
    (treeEdge τ K hK).target = K := insertAdmissible_peelMax_maxElem τ K hK

end ReferenceTree

section HasseAndGauge

/-- A reference-tree score system $\alpha : J(P) \setminus \{\varnothing\} \to \mathbb{R}$. -/
abbrev ReferenceTreeGauge (S : Type*) [PartialOrder S] : Type _ := {K : LowerSet S // K ≠ ⊥} → ℝ

/-- The upward-oriented Hasse digraph of `LowerSet S`, with arcs `K₁ ⋖ K₂`. -/
def hasseDigraph (S : Type*) [PartialOrder S] : Digraph (LowerSet S) where Adj K₁ K₂ := K₁ ⋖ K₂
/-- Definitional unfolding of `hasseDigraph`. -/
lemma hasseDigraph_def (S : Type*) [PartialOrder S] :
    hasseDigraph S = ⟨fun K₁ K₂ ↦ K₁ ⋖ K₂⟩ := rfl
@[simp, grind =]
lemma hasseDigraph_adj (S : Type*) [PartialOrder S] (K₁ K₂ : LowerSet S) :
    (hasseDigraph S).Adj K₁ K₂ ↔ K₁ ⋖ K₂ := Iff.rfl

end HasseAndGauge

section ReferenceTreeCont

variable {S : Type*} [PartialOrder S] [Fintype S]

/-- The directed reference tree $T_\tau$ on `LowerSet S`, with arcs $K^- \to K$ for
$K \neq \bot$. -/
noncomputable def referenceTree (τ : LinearExt S) : Digraph (LowerSet S) where
  Adj K₁ K₂ := ∃ hK₂ : K₂ ≠ ⊥, K₁ = peelMax τ K₂ hK₂
/-- Definitional unfolding of `referenceTree`. -/
lemma referenceTree_def (τ : LinearExt S) :
    referenceTree τ = ⟨fun K₁ K₂ ↦ ∃ hK₂ : K₂ ≠ ⊥, K₁ = peelMax τ K₂ hK₂⟩ := rfl
@[simp, grind =]
lemma referenceTree_adj (τ : LinearExt S) (K₁ K₂ : LowerSet S) :
    (referenceTree τ).Adj K₁ K₂ ↔ ∃ hK₂ : K₂ ≠ ⊥, K₁ = peelMax τ K₂ hK₂ := Iff.rfl

/-- Every arc of `referenceTree τ` is an arc of `hasseDigraph S`. -/
theorem referenceTree_le_hasseDigraph (τ : LinearExt S) : referenceTree τ ≤ hasseDigraph S := by
  rintro K₁ K₂ ⟨hK₂, rfl⟩; exact peelMax_covBy τ K₂ hK₂

/-- The empty ideal `⊥` is a source of `referenceTree τ`. -/
theorem referenceTree_isSource_bot (τ : LinearExt S) : (referenceTree τ).IsSource ⊥ := by
  rintro K ⟨hbot, _⟩; exact hbot rfl

/-- Every ideal `K : LowerSet S` is reachable from `⊥` along directed arcs of `referenceTree τ`. -/
theorem referenceTree_reachable_from_bot (τ : LinearExt S) (K : LowerSet S) :
    Relation.ReflTransGen (referenceTree τ).Adj ⊥ K :=
  lowerSet_peel_ind τ Relation.ReflTransGen.refl (fun _ hL ih ↦ ih.tail ⟨hL, rfl⟩) K

/-- The reference tree $T_\tau$ is a rooted spanning tree (`Digraph.IsRootedTree`) on
`LowerSet S`. -/
theorem referenceTree_isRootedTree (τ : LinearExt S) : (referenceTree τ).IsRootedTree := by
  classical
  have horient : (referenceTree τ).IsOriented := fun K₁ K₂ ⟨hK₂, h₁⟩ ⟨hK₁, h₂⟩ ↦
    lt_asymm (h₁ ▸ peelMax_lt τ K₂ hK₂) (h₂ ▸ peelMax_lt τ K₁ hK₁)
  have hor_sg : (referenceTree τ).IsOrientationOf (referenceTree τ).toSimpleGraphInclusive :=
    Digraph.isOrientationOf_iff.mpr ⟨horient, rfl⟩
  have hreach_of_rtg : ∀ {u v : LowerSet S},
      Relation.ReflTransGen (referenceTree τ).Adj u v →
        (referenceTree τ).toSimpleGraphInclusive.Reachable u v := fun h ↦ by
    induction h with
    | refl => exact SimpleGraph.Reachable.refl _
    | tail _ hadj ih => exact ih.trans (hor_sg.adj_of_adj hadj).reachable
  have hconn : (referenceTree τ).toSimpleGraphInclusive.Connected := ⟨fun u v ↦
    (hreach_of_rtg (referenceTree_reachable_from_bot τ u)).symm.trans
      (hreach_of_rtg (referenceTree_reachable_from_bot τ v))⟩
  have harc : (referenceTree τ).arcCount + 1 = Fintype.card (LowerSet S) := by
    rw [← (referenceTree τ).sum_inDegree_eq_arcCount]
    have hdeg_bot : (referenceTree τ).inDegree ⊥ = 0 :=
      Digraph.isSource_iff_inDegree_eq_zero.mp (referenceTree_isSource_bot τ)
    have hdeg_ne : ∀ K : LowerSet S, K ≠ ⊥ → (referenceTree τ).inDegree K = 1 := fun K hK ↦ by
      have hset : (referenceTree τ).inNeighborSet K = {peelMax τ K hK} := by
        ext L
        simp only [Digraph.mem_inNeighborSet_iff, referenceTree_adj, Set.mem_singleton_iff]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hK, h⟩⟩
      rw [Digraph.inDegree_def, hset, Set.ncard_singleton]
    rw [← Finset.add_sum_erase (Finset.univ : Finset (LowerSet S))
      (fun K ↦ (referenceTree τ).inDegree K) (Finset.mem_univ ⊥), hdeg_bot, zero_add]
    have hsum_eq : ∑ K ∈ (Finset.univ : Finset (LowerSet S)).erase ⊥,
        (referenceTree τ).inDegree K = ((Finset.univ : Finset (LowerSet S)).erase ⊥).card := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_congr rfl fun K hK ↦ hdeg_ne K (Finset.mem_erase.mp hK).1
    rw [hsum_eq, Finset.card_erase_of_mem (Finset.mem_univ ⊥), Finset.card_univ]
    have hpos : 0 < Fintype.card (LowerSet S) := Fintype.card_pos_iff.mpr ⟨⊥⟩
    omega
  have hcard :
      Nat.card (referenceTree τ).toSimpleGraphInclusive.edgeSet + 1 = Nat.card (LowerSet S) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
      ← hor_sg.arcCount_eq_card_edgeFinset]
    exact harc
  refine ⟨⟨horient, SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, hcard⟩⟩, ?_⟩
  intro K L₁ hL₁ L₂ hL₂
  rcases (Digraph.mem_inNeighborSet_iff.mp hL₁) with ⟨_, rfl⟩
  rcases (Digraph.mem_inNeighborSet_iff.mp hL₂) with ⟨_, rfl⟩
  rfl

/-- Unique root existence for `referenceTree τ`: there is a unique source from which every ideal
is reachable in `referenceTree τ`. -/
theorem referenceTree_existsUnique_root (τ : LinearExt S) :
    ∃! r : LowerSet S, (referenceTree τ).IsSource r ∧
      ∀ K : LowerSet S, Relation.ReflTransGen (referenceTree τ).Adj r K :=
  (referenceTree_isRootedTree τ).existsUnique_root

/-- The unique root of `referenceTree τ` is the empty ideal `⊥`. -/
theorem referenceTree_root_eq_bot (τ : LinearExt S) {r : LowerSet S}
    (hsrc : (referenceTree τ).IsSource r)
    (hreach : ∀ K : LowerSet S, Relation.ReflTransGen (referenceTree τ).Adj r K) : r = ⊥ := by
  obtain ⟨r₀, _, huniq⟩ := referenceTree_existsUnique_root τ
  exact (huniq r ⟨hsrc, hreach⟩).trans
    (huniq ⊥ ⟨referenceTree_isSource_bot τ, referenceTree_reachable_from_bot τ⟩).symm

end ReferenceTreeCont

/-! ### Constructive Zero-Gauge Integrability -/

section ZeroGauge

variable {S : Type*} [PartialOrder S] [Fintype S]

omit [Fintype S] in
private lemma ne_bot_of_mem {K : LowerSet S} {x : S} (hx : x ∈ K) : K ≠ ⊥ := by
  intro h; rw [h] at hx; exact LowerSet.notMem_bot hx

private lemma maxElem_insertAdmissible_of_forall_le (τ : LinearExt S) (K : LowerSet S)
    {a : S} (ha : a ∈ admissibleAdditions K) (hle : ∀ x ∈ K, τ.le x a) :
    maxElem τ (insertAdmissible K a ha) (ne_bot_of_mem (Or.inl rfl)) = a := by
  refine (eq_maxElem_of_forall_le τ (insertAdmissible K a ha) _ (Or.inl rfl) fun x hx ↦ ?_).symm
  rcases (mem_insertAdmissible_iff K a ha x).mp hx with rfl | hxK
  · exact le_rfl
  · exact hle x hxK

private lemma peelMax_insertAdmissible_of_forall_le (τ : LinearExt S) (K : LowerSet S)
    {a : S} (ha : a ∈ admissibleAdditions K) (hle : ∀ x ∈ K, τ.le x a) :
    peelMax τ (insertAdmissible K a ha) (ne_bot_of_mem (Or.inl rfl)) = K := by
  have hmax := maxElem_insertAdmissible_of_forall_le τ K ha hle
  refine SetLike.ext fun x ↦ ?_
  rw [mem_peelMax_iff, hmax, mem_insertAdmissible_iff]
  exact ⟨fun ⟨hx, hne⟩ ↦ hx.resolve_left hne, fun hxK ↦ ⟨Or.inr hxK, fun h ↦ ha.1 (h ▸ hxK)⟩⟩

private lemma maxElem_insertAdmissible_of_lt (τ : LinearExt S) {K : LowerSet S} (hK : K ≠ ⊥)
    {a : S} (ha : a ∈ admissibleAdditions K) (hlt : τ.lt a (maxElem τ K hK)) :
    maxElem τ (insertAdmissible K a ha) (ne_bot_of_mem (Or.inl rfl)) = maxElem τ K hK := by
  refine (eq_maxElem_of_forall_le τ (insertAdmissible K a ha) _
    (Or.inr (maxElem_mem τ K hK)) fun x hx ↦ ?_).symm
  rcases (mem_insertAdmissible_iff K a ha x).mp hx with rfl | hxK
  · exact hlt.le
  · exact le_maxElem_tau τ K hK hxK

private lemma mem_admissibleAdditions_peelMax_of_lt (τ : LinearExt S) {K : LowerSet S}
    (hK : K ≠ ⊥) {a : S} (ha : a ∈ admissibleAdditions K) (hlt : τ.lt a (maxElem τ K hK)) :
    a ∈ admissibleAdditions (peelMax τ K hK) := by
  refine ⟨fun hmem ↦ ha.1 (peelMax_le τ K hK hmem), fun u hu ↦ ?_⟩
  refine (mem_peelMax_iff τ K hK u).mpr ⟨ha.2 hu, fun heq ↦ ?_⟩
  rw [heq] at hu
  exact lt_asymm hlt (τ.lt_of_lt hu)

private lemma peelMax_insertAdmissible_of_lt (τ : LinearExt S) {K : LowerSet S} (hK : K ≠ ⊥)
    {a : S} (ha : a ∈ admissibleAdditions K) (hlt : τ.lt a (maxElem τ K hK)) :
    peelMax τ (insertAdmissible K a ha) (ne_bot_of_mem (Or.inl rfl)) =
      insertAdmissible (peelMax τ K hK) a (mem_admissibleAdditions_peelMax_of_lt τ hK ha hlt) := by
  have hmax := maxElem_insertAdmissible_of_lt τ hK ha hlt
  refine SetLike.ext fun x ↦ ?_
  rw [mem_peelMax_iff, hmax, mem_insertAdmissible_iff, mem_insertAdmissible_iff, mem_peelMax_iff]
  exact ⟨fun ⟨hx, hne⟩ ↦ hx.elim Or.inl fun hxK ↦ Or.inr ⟨hxK, hne⟩,
    fun hx ↦ hx.elim (fun h ↦ ⟨Or.inl h, h ▸ (τ.lt_iff_le_and_ne.mp hlt).2⟩)
      fun ⟨hxK, hne⟩ ↦ ⟨Or.inr hxK, hne⟩⟩

/-- The edge order-deficit $\delta(I, a) := |\{b \in I : a <_\tau b\}|$ measuring how many
elements of $I$ strictly follow $a$ in $\tau$. -/
noncomputable def edgeOrderDeficit (τ : LinearExt S) (e : AdmissibleEdge S) : ℕ :=
  (@Finset.filter S (fun b : S ↦ b ∈ e.base ∧ τ.lt e.act b)
    (Classical.decPred _) Finset.univ).card

/-- Definitional unfolding of `edgeOrderDeficit`. -/
lemma edgeOrderDeficit_def (τ : LinearExt S) (e : AdmissibleEdge S) :
    edgeOrderDeficit τ e =
      (@Finset.filter S (fun b : S ↦ b ∈ e.base ∧ τ.lt e.act b)
        (Classical.decPred _) Finset.univ).card := rfl

/-- Positivity characterization of `edgeOrderDeficit`. -/
lemma edgeOrderDeficit_pos_iff (τ : LinearExt S) (e : AdmissibleEdge S) :
    0 < edgeOrderDeficit τ e ↔ ∃ b ∈ e.base, τ.lt e.act b := by
  classical
  rw [edgeOrderDeficit_def]
  convert Finset.card_pos (s := Finset.univ.filter fun b : S ↦ b ∈ e.base ∧ τ.lt e.act b)
  simp [Finset.Nonempty]

/-- Vanishing characterization of `edgeOrderDeficit` in terms of elements of `e.base`. -/
lemma edgeOrderDeficit_eq_zero_iff_forall (τ : LinearExt S) (e : AdmissibleEdge S) :
    edgeOrderDeficit τ e = 0 ↔ ∀ b ∈ e.base, ¬ τ.lt e.act b := by
  rw [← not_iff_not, ← ne_eq, ← Nat.pos_iff_ne_zero, edgeOrderDeficit_pos_iff]
  push Not; rfl

/-- An admissible edge `e` has zero order-deficit if and only if it is the reference-tree edge
entering `e.target`. -/
theorem edgeOrderDeficit_eq_zero_iff (τ : LinearExt S) (e : AdmissibleEdge S) :
    edgeOrderDeficit τ e = 0 ↔ e = treeEdge τ e.target (ne_bot_of_gt e.base_lt_target) := by
  rw [edgeOrderDeficit_eq_zero_iff_forall]
  refine ⟨fun hle ↦ ?_, fun he b hb hlt ↦ ?_⟩
  · have hmax_le : ∀ x ∈ e.target, τ.le x e.act := by
      intro x hx
      rw [AdmissibleEdge.mem_target_iff] at hx
      exact hx.elim (fun h ↦ h ▸ le_rfl) fun hxb ↦ not_lt.mp (hle x hxb)
    have hact : e.act ∈ e.target := (AdmissibleEdge.mem_target_iff e e.act).mpr (Or.inl rfl)
    have hmax : maxElem τ e.target (ne_bot_of_gt e.base_lt_target) = e.act :=
      (eq_maxElem_of_forall_le τ e.target _ hact hmax_le).symm
    have hbase : peelMax τ e.target (ne_bot_of_gt e.base_lt_target) = e.base := by
      refine SetLike.ext fun x ↦ ?_
      rw [mem_peelMax_iff, hmax, AdmissibleEdge.mem_target_iff]
      exact ⟨fun ⟨hx, hne⟩ ↦ hx.resolve_left hne,
        fun hxb ↦ ⟨Or.inr hxb, fun hxa ↦ e.mem_admissible.1 (hxa ▸ hxb)⟩⟩
    exact AdmissibleEdge.ext hbase.symm hmax.symm
  · have hb' : b ∈ peelMax τ e.target (ne_bot_of_gt e.base_lt_target) := by
      have hbase := congrArg AdmissibleEdge.base he
      rw [treeEdge_base] at hbase
      exact hbase ▸ hb
    have hact_eq : e.act = maxElem τ e.target (ne_bot_of_gt e.base_lt_target) :=
      (congrArg AdmissibleEdge.act he).trans (treeEdge_act τ e.target _)
    rw [hact_eq] at hlt
    exact (not_le_of_gt hlt) (le_maxElem_tau τ e.target _ (peelMax_le τ e.target _ hb'))

/-- Every reference-tree edge has order deficit `0`. -/
@[simp]
lemma edgeOrderDeficit_treeEdge (τ : LinearExt S) (K : LowerSet S) (hK : K ≠ ⊥) :
    edgeOrderDeficit τ (treeEdge τ K hK) = 0 := by
  rw [edgeOrderDeficit_eq_zero_iff]
  ext1 <;> simp [treeEdge_base, treeEdge_act, treeEdge_target]

/-- When `0 < edgeOrderDeficit τ e`, `e.base` is nonempty. -/
lemma base_ne_bot_of_edgeOrderDeficit_pos (τ : LinearExt S) (e : AdmissibleEdge S)
    (hpos : 0 < edgeOrderDeficit τ e) : e.base ≠ ⊥ := by
  obtain ⟨_, hb, _⟩ := (edgeOrderDeficit_pos_iff τ e).mp hpos
  exact ne_bot_of_mem hb

/-- When `0 < edgeOrderDeficit τ e`, `e.act <_\tau maxElem τ e.base _`. -/
lemma lt_maxElem_of_edgeOrderDeficit_pos (τ : LinearExt S) (e : AdmissibleEdge S)
    (hpos : 0 < edgeOrderDeficit τ e) :
    τ.lt e.act (maxElem τ e.base (base_ne_bot_of_edgeOrderDeficit_pos τ e hpos)) := by
  obtain ⟨_, hb', hlt'⟩ := (edgeOrderDeficit_pos_iff τ e).mp hpos
  exact lt_of_lt_of_le hlt' (le_maxElem_tau τ e.base _ hb')

/-- When `0 < edgeOrderDeficit τ e`, `e.act` remains admissible after peeling `maxElem τ e.base _`
from `e.base`. -/
lemma act_mem_admissibleAdditions_peelMax (τ : LinearExt S) (e : AdmissibleEdge S)
    (hpos : 0 < edgeOrderDeficit τ e) :
    e.act ∈ admissibleAdditions
      (peelMax τ e.base (base_ne_bot_of_edgeOrderDeficit_pos τ e hpos)) :=
  mem_admissibleAdditions_peelMax_of_lt τ (base_ne_bot_of_edgeOrderDeficit_pos τ e hpos)
    e.mem_admissible (lt_maxElem_of_edgeOrderDeficit_pos τ e hpos)

/-- Peeled admissible edge `(e.base^-, e.act)` when `0 < edgeOrderDeficit τ e`. -/
noncomputable def peelEdge (τ : LinearExt S) (e : AdmissibleEdge S)
    (hpos : 0 < edgeOrderDeficit τ e) : AdmissibleEdge S :=
  ⟨peelMax τ e.base (base_ne_bot_of_edgeOrderDeficit_pos τ e hpos), e.act,
    act_mem_admissibleAdditions_peelMax τ e hpos⟩

/-- Peeling diamond `(e.base^-; e.act, m(e.base))` when `0 < edgeOrderDeficit τ e`. -/
noncomputable def peelDiamond (τ : LinearExt S) (e : AdmissibleEdge S)
    (hpos : 0 < edgeOrderDeficit τ e) : Diamond τ where
  base := peelMax τ e.base (base_ne_bot_of_edgeOrderDeficit_pos τ e hpos)
  fst := e.act
  snd := maxElem τ e.base (base_ne_bot_of_edgeOrderDeficit_pos τ e hpos)
  fst_mem := act_mem_admissibleAdditions_peelMax τ e hpos
  snd_mem := maxElem_mem_admissibleAdditions_peelMax τ e.base _
  lt_tau := lt_maxElem_of_edgeOrderDeficit_pos τ e hpos

/-- Peeling `maxElem τ e.base _` decreases `edgeOrderDeficit` by exactly `1`. -/
lemma edgeOrderDeficit_peelEdge_add_one (τ : LinearExt S) (e : AdmissibleEdge S)
    (hpos : 0 < edgeOrderDeficit τ e) :
    edgeOrderDeficit τ (peelEdge τ e hpos) + 1 = edgeOrderDeficit τ e := by
  classical
  let hne := base_ne_bot_of_edgeOrderDeficit_pos τ e hpos
  let b := maxElem τ e.base hne
  have hb_mem : b ∈ Finset.univ.filter (fun x : S ↦ x ∈ e.base ∧ τ.lt e.act x) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, maxElem_mem τ e.base hne,
      lt_maxElem_of_edgeOrderDeficit_pos τ e hpos⟩
  have hfilt :
      Finset.univ.filter
          (fun x : S ↦ x ∈ (peelEdge τ e hpos).base ∧ τ.lt (peelEdge τ e hpos).act x) =
        (Finset.univ.filter (fun x : S ↦ x ∈ e.base ∧ τ.lt e.act x)).erase b := by
    ext x
    simp only [peelEdge, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      mem_peelMax_iff]
    tauto
  have hcard := Finset.card_erase_add_one hb_mem
  rw [← hfilt] at hcard
  rw [edgeOrderDeficit_def, edgeOrderDeficit_def]
  convert hcard

/-- Strict decrease of `edgeOrderDeficit` under peeling `maxElem τ e.base _`. -/
lemma edgeOrderDeficit_peelEdge_lt (τ : LinearExt S) (e : AdmissibleEdge S)
    (hpos : 0 < edgeOrderDeficit τ e) :
    edgeOrderDeficit τ (peelEdge τ e hpos) < edgeOrderDeficit τ e := by
  have h := edgeOrderDeficit_peelEdge_add_one τ e hpos; omega

/-- Constructive zero-gauge realizing edge field $g^{(0)}$ defined by well-founded recursion on
`edgeOrderDeficit τ e`: $0$ on reference-tree edges, and
$g^{(0)}(I^-, a) + \kappa(I^-; a, m(I))$ otherwise. -/
noncomputable def zeroGaugeField (τ : LinearExt S) (κ : DiamondField τ) : EdgeField S :=
  (measure (edgeOrderDeficit τ)).wf.fix fun e rec ↦
    if hpos : 0 < edgeOrderDeficit τ e then
      rec (peelEdge τ e hpos) (edgeOrderDeficit_peelEdge_lt τ e hpos) + κ (peelDiamond τ e hpos)
    else 0

private lemma zeroGaugeField_fix_eq (τ : LinearExt S) (κ : DiamondField τ) (e : AdmissibleEdge S) :
    zeroGaugeField τ κ e =
      if hpos : 0 < edgeOrderDeficit τ e then
        zeroGaugeField τ κ (peelEdge τ e hpos) + κ (peelDiamond τ e hpos)
      else 0 :=
  (measure (edgeOrderDeficit τ)).wf.fix_eq _ e

/-- Base case of `zeroGaugeField`: edges of order deficit `0` receive value `0`. -/
lemma zeroGaugeField_eq_zero (τ : LinearExt S) (κ : DiamondField τ) {e : AdmissibleEdge S}
    (hzero : edgeOrderDeficit τ e = 0) : zeroGaugeField τ κ e = 0 := by
  rw [zeroGaugeField_fix_eq, dite_eq_right (fun h ↦ (by omega : False).elim)]

/-- Zero-gauge property: `zeroGaugeField τ κ` vanishes on every reference-tree edge. -/
@[simp]
theorem zeroGaugeField_treeEdge (τ : LinearExt S) (κ : DiamondField τ)
    (K : LowerSet S) (hK : K ≠ ⊥) : zeroGaugeField τ κ (treeEdge τ K hK) = 0 :=
  zeroGaugeField_eq_zero τ κ (edgeOrderDeficit_treeEdge τ K hK)

/-- Recursive step of `zeroGaugeField` when `0 < edgeOrderDeficit τ e`. -/
lemma zeroGaugeField_step (τ : LinearExt S) (κ : DiamondField τ) (e : AdmissibleEdge S)
    (hpos : 0 < edgeOrderDeficit τ e) :
    zeroGaugeField τ κ e =
      zeroGaugeField τ κ (peelEdge τ e hpos) + κ (peelDiamond τ e hpos) := by
  rw [zeroGaugeField_fix_eq]; split_ifs; rfl

private lemma zeroGaugeField_eq_of_eq_peel (τ : LinearExt S) (κ : DiamondField τ)
    (e : AdmissibleEdge S) (hpos : 0 < edgeOrderDeficit τ e) {d : Diamond τ}
    (hbase : d.base = peelMax τ e.base (base_ne_bot_of_edgeOrderDeficit_pos τ e hpos))
    (hfst : d.fst = e.act)
    (hsnd : d.snd = maxElem τ e.base (base_ne_bot_of_edgeOrderDeficit_pos τ e hpos)) :
    zeroGaugeField τ κ e = zeroGaugeField τ κ ⟨d.base, d.fst, d.fst_mem⟩ + κ d := by
  have hed : peelEdge τ e hpos = ⟨d.base, d.fst, d.fst_mem⟩ :=
    AdmissibleEdge.ext hbase.symm hfst.symm
  rw [zeroGaugeField_step τ κ e hpos, hed,
    show peelDiamond τ e hpos = d from Diamond.ext hbase.symm hfst.symm hsnd.symm]

/-- The diamond order-deficit $\Delta(I; u, v) := |\{b \in I : v <_\tau b\}|$ measuring how many
elements of `d.base` strictly follow `d.snd` in `τ`. -/
noncomputable def diamondOrderDeficit (τ : LinearExt S) (d : Diamond τ) : ℕ :=
  (@Finset.filter S (fun b : S ↦ b ∈ d.base ∧ τ.lt d.snd b)
    (Classical.decPred _) Finset.univ).card

/-- Definitional unfolding of `diamondOrderDeficit`. -/
lemma diamondOrderDeficit_def (τ : LinearExt S) (d : Diamond τ) :
    diamondOrderDeficit τ d =
      (@Finset.filter S (fun b : S ↦ b ∈ d.base ∧ τ.lt d.snd b)
        (Classical.decPred _) Finset.univ).card := rfl

private lemma diamondOrderDeficit_pos_iff (τ : LinearExt S) (d : Diamond τ) :
    0 < diamondOrderDeficit τ d ↔ ∃ b ∈ d.base, τ.lt d.snd b := by
  classical
  rw [diamondOrderDeficit_def]
  convert Finset.card_pos (s := Finset.univ.filter fun b : S ↦ b ∈ d.base ∧ τ.lt d.snd b)
  simp [Finset.Nonempty]

private lemma diamondOrderDeficit_peel_add_one (τ : LinearExt S) {d : Diamond τ}
    {hne : d.base ≠ ⊥} (hvb : τ.lt d.snd (maxElem τ d.base hne))
    (hd' : Diamond τ) (hbase : hd'.base = peelMax τ d.base hne) (hsnd : hd'.snd = d.snd) :
    diamondOrderDeficit τ hd' + 1 = diamondOrderDeficit τ d := by
  classical
  have hb_filt :
      maxElem τ d.base hne ∈ Finset.univ.filter (fun x : S ↦ x ∈ d.base ∧ τ.lt d.snd x) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, maxElem_mem τ d.base hne, hvb⟩
  have hfilt :
      Finset.univ.filter (fun x : S ↦ x ∈ hd'.base ∧ τ.lt hd'.snd x) =
        (Finset.univ.filter (fun x : S ↦ x ∈ d.base ∧ τ.lt d.snd x)).erase
          (maxElem τ d.base hne) := by
    ext x
    simp only [hbase, hsnd, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      mem_peelMax_iff]
    tauto
  have hcard := Finset.card_erase_add_one hb_filt
  rw [← hfilt] at hcard; rw [diamondOrderDeficit_def, diamondOrderDeficit_def]; convert hcard

private lemma curvature_zeroGaugeField_aux (τ : LinearExt S) {κ : DiamondField τ}
    (hκ : IsCubeConsistent κ) :
    ∀ (n : ℕ) (d : Diamond τ), diamondOrderDeficit τ d = n →
      diamondCurvature (zeroGaugeField τ κ) d = κ d := by
  intro n
  induction n with
  | zero =>
    intro d hΔ
    have hforall : ∀ b ∈ d.base, ¬ τ.lt d.snd b := by
      have hnot : ¬ 0 < diamondOrderDeficit τ d := by omega
      rw [diamondOrderDeficit_pos_iff] at hnot
      push Not at hnot
      exact hnot
    have hv₁ : zeroGaugeField τ κ ⟨d.base, d.snd, d.snd_mem⟩ = 0 :=
      zeroGaugeField_eq_zero τ κ ((edgeOrderDeficit_eq_zero_iff_forall τ _).mpr hforall)
    have hv₂ : zeroGaugeField τ κ
        ⟨insertAdmissible d.base d.fst d.fst_mem, d.snd, d.snd_mem_insert⟩ = 0 := by
      have hfor : ∀ b ∈ insertAdmissible d.base d.fst d.fst_mem, ¬ τ.lt d.snd b := fun b hb ↦ by
        rw [mem_insertAdmissible_iff] at hb
        exact hb.elim (fun h ↦ by rw [h]; exact lt_asymm d.lt_tau) (hforall b)
      exact zeroGaugeField_eq_zero τ κ ((edgeOrderDeficit_eq_zero_iff_forall τ _).mpr hfor)
    let e₄ : AdmissibleEdge S :=
      ⟨insertAdmissible d.base d.snd d.snd_mem, d.fst, d.fst_mem_insert⟩
    have he₄_pos : 0 < edgeOrderDeficit τ e₄ :=
      (edgeOrderDeficit_pos_iff τ e₄).mpr ⟨d.snd, Or.inl rfl, d.lt_tau⟩
    have hle₄ : ∀ x ∈ d.base, τ.le x d.snd := fun x hx ↦ not_lt.mp (hforall x hx)
    have hv₄ : zeroGaugeField τ κ e₄ =
        zeroGaugeField τ κ ⟨d.base, d.fst, d.fst_mem⟩ + κ d :=
      zeroGaugeField_eq_of_eq_peel τ κ e₄ he₄_pos
        (peelMax_insertAdmissible_of_forall_le τ d.base d.snd_mem hle₄).symm rfl
        (maxElem_insertAdmissible_of_forall_le τ d.base d.snd_mem hle₄).symm
    rw [diamondCurvature_def, hv₁, hv₂]
    change 0 + zeroGaugeField τ κ e₄ -
      zeroGaugeField τ κ ⟨d.base, d.fst, d.fst_mem⟩ - 0 = κ d
    rw [hv₄]; ring
  | succ n ih =>
    intro d hΔ
    have hpos_d : 0 < diamondOrderDeficit τ d := by omega
    obtain ⟨b', hb'_mem, hlt_b'⟩ := (diamondOrderDeficit_pos_iff τ d).mp hpos_d
    have hne : d.base ≠ ⊥ := ne_bot_of_mem hb'_mem
    let b := maxElem τ d.base hne
    let K := peelMax τ d.base hne
    have hvb : τ.lt d.snd b := lt_of_lt_of_le hlt_b' (le_maxElem_tau τ d.base hne hb'_mem)
    have hub : τ.lt d.fst b := lt_trans d.lt_tau hvb
    let c : ThreeCube τ :=
      ⟨K, d.fst, d.snd, b,
        mem_admissibleAdditions_peelMax_of_lt τ hne d.fst_mem hub,
        mem_admissibleAdditions_peelMax_of_lt τ hne d.snd_mem hvb,
        maxElem_mem_admissibleAdditions_peelMax τ d.base hne, d.lt_tau, hvb⟩
    have hface₁₂Top : c.face₁₂Top = d :=
      Diamond.ext (insertAdmissible_peelMax_maxElem τ d.base hne) rfl rfl
    have hih : diamondCurvature (zeroGaugeField τ κ) c.face₁₂ = κ c.face₁₂ :=
      ih c.face₁₂ (by have := diamondOrderDeficit_peel_add_one τ hvb c.face₁₂ rfl rfl; omega)
    have hv₁ := zeroGaugeField_eq_of_eq_peel τ κ ⟨d.base, d.snd, d.snd_mem⟩ (d := c.face₂₃)
      ((edgeOrderDeficit_pos_iff τ _).mpr ⟨b, maxElem_mem τ d.base hne, hvb⟩) rfl rfl rfl
    have hv₂ := zeroGaugeField_eq_of_eq_peel τ κ
      ⟨insertAdmissible d.base d.snd d.snd_mem, d.fst, d.fst_mem_insert⟩ (d := c.face₁₃Top)
      ((edgeOrderDeficit_pos_iff τ _).mpr ⟨b, Or.inr (maxElem_mem τ d.base hne), hub⟩)
      (peelMax_insertAdmissible_of_lt τ hne d.snd_mem hvb).symm rfl
      (maxElem_insertAdmissible_of_lt τ hne d.snd_mem hvb).symm
    have hv₃ := zeroGaugeField_eq_of_eq_peel τ κ ⟨d.base, d.fst, d.fst_mem⟩ (d := c.face₁₃)
      ((edgeOrderDeficit_pos_iff τ _).mpr ⟨b, maxElem_mem τ d.base hne, hub⟩) rfl rfl rfl
    have hv₄ := zeroGaugeField_eq_of_eq_peel τ κ
      ⟨insertAdmissible d.base d.fst d.fst_mem, d.snd, d.snd_mem_insert⟩ (d := c.face₂₃Top)
      ((edgeOrderDeficit_pos_iff τ _).mpr ⟨b, Or.inr (maxElem_mem τ d.base hne), hvb⟩)
      (peelMax_insertAdmissible_of_lt τ hne d.fst_mem hub).symm rfl
      (maxElem_insertAdmissible_of_lt τ hne d.fst_mem hub).symm
    have hcurv_eq : diamondCurvature (zeroGaugeField τ κ) d =
        diamondCurvature (zeroGaugeField τ κ) c.face₁₂ +
          κ c.face₂₃ + κ c.face₁₃Top - κ c.face₁₃ - κ c.face₂₃Top := by
      rw [diamondCurvature_def, hv₁, hv₂, hv₃, hv₄, diamondCurvature_def]
      simp only [c, ThreeCube.face₁₂, ThreeCube.face₁₃, ThreeCube.face₂₃,
        ThreeCube.face₁₃Top, ThreeCube.face₂₃Top]
      ring
    have hcc := hκ c
    rw [hface₁₂Top] at hcc
    linarith

private lemma zeroGaugeField_unique (τ : LinearExt S) (g : EdgeField S)
    (hzero : ∀ (K : LowerSet S) (hK : K ≠ ⊥), g (treeEdge τ K hK) = 0)
    (hκ : curvatureField τ g = 0) : g = 0 := by
  have hflat : ∀ d : Diamond τ, diamondCurvature g d = 0 := fun d ↦
    (curvatureField_apply τ g d).symm.trans (congrFun hκ d)
  obtain ⟨φ, hφ⟩ := ((path_independence_tfae τ g).out 2 3).mp hflat
  have hconst : ∀ K : LowerSet S, φ K = φ ⊥ := lowerSet_peel_ind τ rfl fun K hK ih ↦ by
    have hstep := hφ (treeEdge τ K hK)
    rw [hzero K hK, treeEdge_target, treeEdge_base] at hstep
    linarith
  ext e
  rw [hφ e, hconst e.target, hconst e.base, sub_self, Pi.zero_apply]

/-- Zero-gauge integrability: every cube-consistent diamond field `κ` is uniquely realized by an
edge field vanishing on all reference-tree edges. -/
theorem zero_gauge_integrability {τ : LinearExt S} {κ : DiamondField τ} (hκ : IsCubeConsistent κ) :
    ∃! g : EdgeField S,
      (∀ (K : LowerSet S) (hK : K ≠ ⊥), g (treeEdge τ K hK) = 0) ∧
      curvatureField τ g = κ := by
  have hcurv : curvatureField τ (zeroGaugeField τ κ) = κ := by
    ext d; exact curvature_zeroGaugeField_aux τ hκ (diamondOrderDeficit τ d) d rfl
  refine ⟨zeroGaugeField τ κ, ⟨zeroGaugeField_treeEdge τ κ, hcurv⟩, ?_⟩
  rintro g' ⟨hg'_tree, hg'_curv⟩
  have hdiff_zero : ∀ (K : LowerSet S) (hK : K ≠ ⊥),
      (g' - zeroGaugeField τ κ) (treeEdge τ K hK) = 0 := fun K hK ↦ by simp [hg'_tree K hK]
  have hdiff_curv : curvatureField τ (g' - zeroGaugeField τ κ) = 0 := by
    rw [curvatureField_sub, hg'_curv, hcurv, sub_self]
  exact sub_eq_zero.mp (zeroGaugeField_unique τ (g' - zeroGaugeField τ κ) hdiff_zero hdiff_curv)

end ZeroGauge

/-! ### Tree Integration, Gradient Shifts, and General Gauge Integrability -/

section GeneralGauge

variable {S : Type*} [PartialOrder S] [Fintype S]

/-- Strict decrease of `(sdiffFinset ⊥ K).card` under peeling `maxElem τ K hK`. -/
lemma idealCard_peelMax_lt (τ : LinearExt S) (K : LowerSet S) (hK : K ≠ ⊥) :
    (sdiffFinset ⊥ (peelMax τ K hK)).card < (sdiffFinset ⊥ K).card := by
  have h := sdiffFinset_bot_peelMax τ K hK; omega

/-- Potential $\psi : J(P) \to \mathbb{R}$ integrating a reference-tree score system $\alpha$
along $T_\tau$ from $\psi(\bot) = 0$. -/
noncomputable def treeIntegrationPotential (τ : LinearExt S) (α : ReferenceTreeGauge S) :
    LowerSet S → ℝ :=
  (measure (fun K : LowerSet S ↦ (sdiffFinset ⊥ K).card)).wf.fix fun K rec ↦
    let _ : Decidable (K = ⊥) := Classical.propDecidable _
    if hK : K = ⊥ then 0
    else rec (peelMax τ K hK) (idealCard_peelMax_lt τ K hK) + α ⟨K, hK⟩

private lemma treeIntegrationPotential_fix_eq (τ : LinearExt S) (α : ReferenceTreeGauge S)
    (K : LowerSet S) :
    treeIntegrationPotential τ α K =
      let _ : Decidable (K = ⊥) := Classical.propDecidable _
      if hK : K = ⊥ then 0
      else treeIntegrationPotential τ α (peelMax τ K hK) + α ⟨K, hK⟩ :=
  (measure (fun K : LowerSet S ↦ (sdiffFinset ⊥ K).card)).wf.fix_eq _ K

/-- Normalization of `treeIntegrationPotential` at `⊥`. -/
@[simp]
lemma treeIntegrationPotential_bot (τ : LinearExt S) (α : ReferenceTreeGauge S) :
    treeIntegrationPotential τ α ⊥ = 0 := by
  rw [treeIntegrationPotential_fix_eq]
  split_ifs with h
  · rfl
  · exact (h rfl).elim

/-- Step equation for `treeIntegrationPotential` at a nonempty ideal `K`. -/
lemma treeIntegrationPotential_ne_bot (τ : LinearExt S) (α : ReferenceTreeGauge S)
    {K : LowerSet S} (hK : K ≠ ⊥) :
    treeIntegrationPotential τ α K =
      treeIntegrationPotential τ α (peelMax τ K hK) + α ⟨K, hK⟩ := by
  rw [treeIntegrationPotential_fix_eq]
  split_ifs with h
  · exact (hK h).elim
  · rfl

/-- Tree integration: every reference-tree score system `α` integrates uniquely to a potential `ψ`
with `ψ ⊥ = 0` and `ψ K - ψ K^- = α K` for all `K ≠ ⊥`. -/
theorem tree_integration (τ : LinearExt S) (α : ReferenceTreeGauge S) :
    ∃! ψ : LowerSet S → ℝ,
      ψ ⊥ = 0 ∧ ∀ (K : LowerSet S) (hK : K ≠ ⊥), ψ K - ψ (peelMax τ K hK) = α ⟨K, hK⟩ := by
  refine ⟨treeIntegrationPotential τ α, ⟨treeIntegrationPotential_bot τ α, fun K hK ↦ ?_⟩, ?_⟩
  · rw [treeIntegrationPotential_ne_bot τ α hK]; ring
  · rintro ψ' ⟨hbot', hstep'⟩
    ext K
    exact lowerSet_peel_ind τ (P := fun L ↦ ψ' L = treeIntegrationPotential τ α L)
      (hbot'.trans (treeIntegrationPotential_bot τ α).symm)
      (fun L hL ih ↦ by
        have h1 := hstep' L hL; have h2 := treeIntegrationPotential_ne_bot τ α hL; linarith) K

end GeneralGauge

section GradientShift

/-- Discrete gradient shift $(g + d\psi)(I, a) := g(I, a) + \psi(I \cup \{a\}) - \psi(I)$ of an
edge field `g` by a potential `ψ`. -/
def gradientShift {S : Type*} [PartialOrder S] (g : EdgeField S) (ψ : LowerSet S → ℝ) :
    EdgeField S :=
  fun e ↦ g e + ψ e.target - ψ e.base

/-- Definitional unfolding of `gradientShift`. -/
lemma gradientShift_def {S : Type*} [PartialOrder S] (g : EdgeField S) (ψ : LowerSet S → ℝ) :
    gradientShift g ψ = fun e ↦ g e + ψ e.target - ψ e.base := rfl
@[simp, grind =]
lemma gradientShift_apply {S : Type*} [PartialOrder S] (g : EdgeField S) (ψ : LowerSet S → ℝ)
    (e : AdmissibleEdge S) : gradientShift g ψ e = g e + ψ e.target - ψ e.base := rfl
@[simp]
lemma gradientShift_zero {S : Type*} [PartialOrder S] (g : EdgeField S) :
    gradientShift g 0 = g := by ext e; simp

end GradientShift

section GeneralGaugeCont

variable {S : Type*} [PartialOrder S] [Fintype S]

/-- Gradient shifts preserve diamond curvature: `curvatureField τ (gradientShift g ψ)` equals
`curvatureField τ g`. -/
theorem curvature_gradient_shift (τ : LinearExt S) (g : EdgeField S) (ψ : LowerSet S → ℝ) :
    curvatureField τ (gradientShift g ψ) = curvatureField τ g := by
  ext d
  simp only [curvatureField_apply, diamondCurvature_def, gradientShift_apply,
    AdmissibleEdge.target_def]
  rw [d.top_eq_swap, d.top_def]
  ring

/-- Global integrability with reference-tree gauge: given a cube-consistent diamond field `κ` and
any reference-tree score system `α`, there exists a unique edge field `g` restricting to `α` on
`referenceTree τ` and having curvature field `κ`. -/
theorem integrability_with_gauge {τ : LinearExt S} {κ : DiamondField τ} (hκ : IsCubeConsistent κ)
    (α : ReferenceTreeGauge S) :
    ∃! g : EdgeField S,
      (∀ (K : LowerSet S) (hK : K ≠ ⊥), g (treeEdge τ K hK) = α ⟨K, hK⟩) ∧
      curvatureField τ g = κ := by
  obtain ⟨g₀, ⟨hg₀_tree, hg₀_curv⟩, _⟩ := zero_gauge_integrability hκ
  obtain ⟨ψ, ⟨_, hψ_step⟩, _⟩ := tree_integration τ α
  let g : EdgeField S := gradientShift g₀ ψ
  have hg_tree : ∀ (K : LowerSet S) (hK : K ≠ ⊥), g (treeEdge τ K hK) = α ⟨K, hK⟩ := fun K hK ↦ by
    simp only [g, gradientShift_apply, hg₀_tree K hK, treeEdge_target, treeEdge_base, zero_add]
    exact hψ_step K hK
  refine ⟨g, ⟨hg_tree, by rw [curvature_gradient_shift, hg₀_curv]⟩, ?_⟩
  rintro g' ⟨hg'_tree, hg'_curv⟩
  have h0_cc : IsCubeConsistent (0 : DiamondField τ) := by
    rw [← curvatureField_zero τ]; exact discrete_bianchi τ 0
  obtain ⟨_, _, huniq0⟩ := zero_gauge_integrability h0_cc
  have hdiff_zero : ∀ (K : LowerSet S) (hK : K ≠ ⊥), (g' - g) (treeEdge τ K hK) = 0 :=
    fun K hK ↦ by simp [hg'_tree K hK, hg_tree K hK]
  have hdiff_curv : curvatureField τ (g' - g) = 0 := by
    rw [curvatureField_sub, hg'_curv, curvature_gradient_shift, hg₀_curv, sub_self]
  exact sub_eq_zero.mp ((huniq0 (g' - g) ⟨hdiff_zero, hdiff_curv⟩).trans
    (huniq0 0 ⟨fun _ _ ↦ rfl, curvatureField_zero τ⟩).symm)

/-- Global realizability criterion: a diamond field `κ` is induced by an edge field `g` if and
only if `κ` is cube-consistent. -/
theorem realizable_iff_isCubeConsistent {τ : LinearExt S} (κ : DiamondField τ) :
    (∃ g : EdgeField S, curvatureField τ g = κ) ↔ IsCubeConsistent κ := by
  refine ⟨fun ⟨g, hg⟩ ↦ hg ▸ discrete_bianchi τ g, fun hκ ↦ ?_⟩
  obtain ⟨g, ⟨_, hg_curv⟩, _⟩ := integrability_with_gauge hκ (fun _ ↦ 0)
  exact ⟨g, hg_curv⟩

end GeneralGaugeCont

/-! ### Concrete Non-Degenerate Three-Cube Witnesses and Erratum Counterexamples -/

section Witnesses

/-- Explicit linear extension of the eight-element Boolean 3-cube poset `Bool × Bool × Bool`,
ordered by Hamming weight. -/
def bool3LinearExt : LinearExt (Bool × Bool × Bool) where
  toEquiv :=
    { toFun := fun
        | 0 => (false, false, false) | 1 => (true, false, false)
        | 2 => (false, true, false)  | 3 => (false, false, true)
        | 4 => (true, true, false)   | 5 => (true, false, true)
        | 6 => (false, true, true)   | 7 => (true, true, true)
      invFun := fun
        | (false, false, false) => 0 | (true, false, false) => 1
        | (false, true, false) => 2  | (false, false, true) => 3
        | (true, true, false) => 4   | (true, false, true) => 5
        | (false, true, true) => 6   | (true, true, true) => 7
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨a, b, c⟩ ↦ by rcases a <;> rcases b <;> rcases c <;> rfl }
  mono_symm := by decide

private lemma bool3_adm_Iic_bot (a : Bool × Bool × Bool)
    (ha : a = (true, false, false) ∨ a = (false, true, false) ∨ a = (false, false, true)) :
    a ∈ admissibleAdditions (LowerSet.Iic ((false, false, false) : Bool × Bool × Bool)) :=
  ⟨(by decide : ∀ x : Bool × Bool × Bool,
      (x = (true, false, false) ∨ x = (false, true, false) ∨ x = (false, false, true)) →
      ¬ x ≤ (false, false, false)) a ha,
   fun u hu ↦ (by decide : ∀ x u : Bool × Bool × Bool,
      (x = (true, false, false) ∨ x = (false, true, false) ∨ x = (false, false, true)) →
      (u ≤ x ∧ ¬ x ≤ u) → u ≤ (false, false, false)) a u ha (lt_iff_le_not_ge.mp hu)⟩

/-- Concrete three-cube on `Bool × Bool × Bool` at base `LowerSet.Iic (false, false, false)` with
corner actions `(true, false, false)`, `(false, true, false)`, `(false, false, true)`. -/
def bool3Cube : ThreeCube bool3LinearExt where
  base := LowerSet.Iic ((false, false, false) : Bool × Bool × Bool)
  fst := (true, false, false); snd := (false, true, false); thd := (false, false, true)
  fst_mem := by exact bool3_adm_Iic_bot (true, false, false) (Or.inl rfl)
  snd_mem := by exact bool3_adm_Iic_bot (false, true, false) (Or.inr (Or.inl rfl))
  thd_mem := by exact bool3_adm_Iic_bot (false, false, true) (Or.inr (Or.inr rfl))
  lt₁₂ := by decide
  lt₂₃ := by decide

/-- Non-emptiness of `bool3Cube.base`. -/
lemma bool3Cube_base_ne_bot : bool3Cube.base ≠ ⊥ := by
  intro h
  have hmem : ((false, false, false) : Bool × Bool × Bool) ∈ (⊥ : LowerSet (Bool × Bool × Bool)) :=
    h ▸ (le_rfl : ((false, false, false) : Bool × Bool × Bool) ≤ (false, false, false))
  exact LowerSet.notMem_bot hmem

/-- Concrete non-tree admissible edge `(I ∪ {v}, u)` of `bool3Cube.face₁₂`. -/
def bool3NonTreeEdge : AdmissibleEdge (Bool × Bool × Bool) :=
  ⟨insertAdmissible bool3Cube.base bool3Cube.snd bool3Cube.snd_mem,
    bool3Cube.fst, bool3Cube.fst_mem_insert₂⟩

private lemma bool3NonTreeEdge_deficit_pos :
    0 < edgeOrderDeficit bool3LinearExt bool3NonTreeEdge :=
  (edgeOrderDeficit_pos_iff bool3LinearExt bool3NonTreeEdge).mpr
    ⟨bool3Cube.snd, Or.inl rfl, bool3Cube.lt₁₂⟩

/-- Non-flat edge field on `Bool × Bool × Bool` equal to `1` on `bool3NonTreeEdge` and `0`
elsewhere. -/
noncomputable def bool3WitnessEdgeField : EdgeField (Bool × Bool × Bool) :=
  fun e ↦
    let _ : Decidable (e = bool3NonTreeEdge) := Classical.propDecidable _
    if e = bool3NonTreeEdge then 1 else 0

/-- Positive witness on `Bool × Bool × Bool`: `bool3WitnessEdgeField` induces a nonzero
cube-consistent curvature field (`1` on `bool3Cube.face₁₂`), and for the nonzero constant gauge
`α ≡ 2`, `integrability_with_gauge` uniquely recovers the gradient-shifted edge field. -/
theorem bool3_integrability_witness :
    let κ := curvatureField bool3LinearExt bool3WitnessEdgeField
    let α : ReferenceTreeGauge (Bool × Bool × Bool) := fun _ ↦ 2
    let ψ : LowerSet (Bool × Bool × Bool) → ℝ := fun K ↦ 2 * ((sdiffFinset ⊥ K).card : ℝ)
    let g₁ : EdgeField (Bool × Bool × Bool) := gradientShift bool3WitnessEdgeField ψ
    κ bool3Cube.face₁₂ = 1 ∧
    κ bool3Cube.face₁₂ ≠ 0 ∧
    IsCubeConsistent κ ∧
    α ⟨bool3Cube.base, bool3Cube_base_ne_bot⟩ = 2 ∧
    (∀ (K : LowerSet (Bool × Bool × Bool)) (hK : K ≠ ⊥),
      g₁ (treeEdge bool3LinearExt K hK) = α ⟨K, hK⟩) ∧
    curvatureField bool3LinearExt g₁ = κ ∧
    (∀ g' : EdgeField (Bool × Bool × Bool),
      ((∀ (K : LowerSet (Bool × Bool × Bool)) (hK : K ≠ ⊥),
          g' (treeEdge bool3LinearExt K hK) = α ⟨K, hK⟩) ∧
        curvatureField bool3LinearExt g' = κ) → g' = g₁) := by
  classical
  have hcurv_val :
      curvatureField bool3LinearExt bool3WitnessEdgeField bool3Cube.face₁₂ = 1 := by
    simp only [curvatureField_apply, diamondCurvature_def, bool3WitnessEdgeField]
    have h1 : (⟨bool3Cube.face₁₂.base, bool3Cube.face₁₂.snd, bool3Cube.face₁₂.snd_mem⟩ :
        AdmissibleEdge (Bool × Bool × Bool)) ≠ bool3NonTreeEdge :=
      fun h ↦ bool3Cube.ne₁₂ (congrArg AdmissibleEdge.act h).symm
    have h2 : (⟨insertAdmissible bool3Cube.face₁₂.base bool3Cube.face₁₂.snd
          bool3Cube.face₁₂.snd_mem,
        bool3Cube.face₁₂.fst, bool3Cube.face₁₂.fst_mem_insert⟩ :
        AdmissibleEdge (Bool × Bool × Bool)) = bool3NonTreeEdge := rfl
    have h3 : (⟨bool3Cube.face₁₂.base, bool3Cube.face₁₂.fst, bool3Cube.face₁₂.fst_mem⟩ :
        AdmissibleEdge (Bool × Bool × Bool)) ≠ bool3NonTreeEdge := fun h ↦ by
      have hb := congrArg AdmissibleEdge.base h
      change bool3Cube.base = insertAdmissible bool3Cube.base bool3Cube.snd bool3Cube.snd_mem at hb
      exact bool3Cube.snd_mem.1 (hb ▸ Or.inl rfl)
    have h4 : (⟨insertAdmissible bool3Cube.face₁₂.base bool3Cube.face₁₂.fst
          bool3Cube.face₁₂.fst_mem,
        bool3Cube.face₁₂.snd, bool3Cube.face₁₂.snd_mem_insert⟩ :
        AdmissibleEdge (Bool × Bool × Bool)) ≠ bool3NonTreeEdge :=
      fun h ↦ bool3Cube.ne₁₂ (congrArg AdmissibleEdge.act h).symm
    rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h3, ite_eq_right h4]; norm_num
  have hcc : IsCubeConsistent (curvatureField bool3LinearExt bool3WitnessEdgeField) :=
    discrete_bianchi bool3LinearExt bool3WitnessEdgeField
  have hg₀_tree : ∀ (K : LowerSet (Bool × Bool × Bool)) (hK : K ≠ ⊥),
      bool3WitnessEdgeField (treeEdge bool3LinearExt K hK) = 0 := fun K hK ↦ by
    have hne : treeEdge bool3LinearExt K hK ≠ bool3NonTreeEdge := fun heq ↦ by
      have hdef := congrArg (edgeOrderDeficit bool3LinearExt) heq
      rw [edgeOrderDeficit_treeEdge] at hdef
      exact bool3NonTreeEdge_deficit_pos.ne hdef
    exact ite_eq_right hne
  let α : ReferenceTreeGauge (Bool × Bool × Bool) := fun _ ↦ 2
  let ψ : LowerSet (Bool × Bool × Bool) → ℝ := fun K ↦ 2 * ((sdiffFinset ⊥ K).card : ℝ)
  let g₁ : EdgeField (Bool × Bool × Bool) := gradientShift bool3WitnessEdgeField ψ
  have hg₁_tree : ∀ (K : LowerSet (Bool × Bool × Bool)) (hK : K ≠ ⊥),
      g₁ (treeEdge bool3LinearExt K hK) = α ⟨K, hK⟩ := fun K hK ↦ by
    simp only [g₁, gradientShift_apply, hg₀_tree K hK, treeEdge_target, treeEdge_base,
      zero_add, ψ, α]
    have hcast : ((sdiffFinset ⊥ K).card : ℝ) =
        ((sdiffFinset ⊥ (peelMax bool3LinearExt K hK)).card : ℝ) + 1 := by
      exact_mod_cast (sdiffFinset_bot_peelMax bool3LinearExt K hK).symm
    linarith
  have hg₁_curv := curvature_gradient_shift bool3LinearExt bool3WitnessEdgeField ψ
  obtain ⟨g_uniq, _, hg_uniq_all⟩ := integrability_with_gauge hcc α
  have hg₁_eq : g₁ = g_uniq := hg_uniq_all g₁ ⟨hg₁_tree, hg₁_curv⟩
  exact ⟨hcurv_val, by rw [hcurv_val]; norm_num, hcc, rfl, hg₁_tree, hg₁_curv,
    fun g' hg' ↦ (hg_uniq_all g' hg').trans hg₁_eq.symm⟩

/-- Non-realizable diamond field on `Bool × Bool × Bool` equal to `1` on `bool3Cube.face₁₂` and
`0` elsewhere. -/
noncomputable def bool3BadDiamondField : DiamondField bool3LinearExt :=
  fun d ↦
    let _ : Decidable (d = bool3Cube.face₁₂) := Classical.propDecidable _
    if d = bool3Cube.face₁₂ then 1 else 0

private lemma bool3Cube_faces_ne_face₁₂ :
    bool3Cube.face₁₂Top ≠ bool3Cube.face₁₂ ∧ bool3Cube.face₁₃ ≠ bool3Cube.face₁₂ ∧
    bool3Cube.face₁₃Top ≠ bool3Cube.face₁₂ ∧ bool3Cube.face₂₃ ≠ bool3Cube.face₁₂ ∧
    bool3Cube.face₂₃Top ≠ bool3Cube.face₁₂ :=
  ⟨fun h ↦ (lt_insertAdmissible bool3Cube.base bool3Cube.thd bool3Cube.thd_mem).ne'
      (congrArg Diamond.base h),
   fun h ↦ bool3Cube.ne₂₃ (congrArg Diamond.snd h).symm,
   fun h ↦ bool3Cube.ne₂₃ (congrArg Diamond.snd h).symm,
   fun h ↦ bool3Cube.ne₁₂ (congrArg Diamond.fst h).symm,
   fun h ↦ bool3Cube.ne₁₂ (congrArg Diamond.fst h).symm⟩

private lemma bool3Cube_faces_ne_face₁₃ :
    bool3Cube.face₁₂Top ≠ bool3Cube.face₁₃ ∧ bool3Cube.face₁₃Top ≠ bool3Cube.face₁₃ ∧
    bool3Cube.face₂₃ ≠ bool3Cube.face₁₃ ∧ bool3Cube.face₂₃Top ≠ bool3Cube.face₁₃ :=
  ⟨fun h ↦ (lt_insertAdmissible bool3Cube.base bool3Cube.thd bool3Cube.thd_mem).ne'
      (congrArg Diamond.base h),
   fun h ↦ (lt_insertAdmissible bool3Cube.base bool3Cube.snd bool3Cube.snd_mem).ne'
      (congrArg Diamond.base h),
   fun h ↦ bool3Cube.ne₁₂ (congrArg Diamond.fst h).symm,
   fun h ↦ bool3Cube.ne₁₂ (congrArg Diamond.fst h).symm⟩

/-- Negative realizability witness on `Bool × Bool × Bool`: `bool3BadDiamondField` violates
cube consistency and hence cannot be realized by any edge field. -/
theorem bool3_not_realizable_witness :
    ¬ IsCubeConsistent bool3BadDiamondField ∧
    ¬ ∃ g : EdgeField (Bool × Bool × Bool),
      curvatureField bool3LinearExt g = bool3BadDiamondField := by
  classical
  have hnot : ¬ IsCubeConsistent bool3BadDiamondField := fun hcc ↦ by
    have heq := hcc bool3Cube
    rcases bool3Cube_faces_ne_face₁₂ with ⟨h12t, h13, h13t, h23, h23t⟩
    simp only [bool3BadDiamondField, h12t, h13, h13t, h23, h23t, ↓reduceIte] at heq
    norm_num at heq
  exact ⟨hnot, (realizable_iff_isCubeConsistent bool3BadDiamondField).not.mpr hnot⟩

/-- Edge field on `Bool × Bool × Bool` assigning `1` to `(bool3Cube.base, bool3Cube.fst)` and
`0` elsewhere, witnessing failure of the literal middle-sign equation in
`\label{eq:cube-consistency}`. -/
noncomputable def bool3ErratumEdgeField : EdgeField (Bool × Bool × Bool) :=
  fun e ↦
    let _ : Decidable (e.base = bool3Cube.base ∧ e.act = bool3Cube.fst) :=
      Classical.propDecidable _
    if e.base = bool3Cube.base ∧ e.act = bool3Cube.fst then 1 else 0

private lemma bool3ErratumEdgeField_zero_of_ne {e : AdmissibleEdge (Bool × Bool × Bool)}
    (he : e.base ≠ bool3Cube.base ∨ e.act ≠ bool3Cube.fst) :
    bool3ErratumEdgeField e = 0 := by
  classical
  exact ite_eq_right fun ⟨hb, ha⟩ ↦ he.elim (fun h ↦ h hb) (fun h ↦ h ha)

private lemma curvature_bool3Erratum_of_gt {d : Diamond bool3LinearExt}
    (hd : bool3Cube.base < d.base) :
    curvatureField bool3LinearExt bool3ErratumEdgeField d = 0 := by
  rw [curvatureField_apply, diamondCurvature_def,
    bool3ErratumEdgeField_zero_of_ne (e := ⟨d.base, d.snd, d.snd_mem⟩) (Or.inl hd.ne'),
    bool3ErratumEdgeField_zero_of_ne
      (e := ⟨insertAdmissible d.base d.snd d.snd_mem, d.fst, d.fst_mem_insert⟩)
      (Or.inl (hd.trans (lt_insertAdmissible d.base d.snd d.snd_mem)).ne'),
    bool3ErratumEdgeField_zero_of_ne (e := ⟨d.base, d.fst, d.fst_mem⟩) (Or.inl hd.ne'),
    bool3ErratumEdgeField_zero_of_ne
      (e := ⟨insertAdmissible d.base d.fst d.fst_mem, d.snd, d.snd_mem_insert⟩)
      (Or.inl (hd.trans (lt_insertAdmissible d.base d.fst d.fst_mem)).ne')]
  ring

/-- Counterexample to the literal middle-sign discrete Bianchi statement: `curvatureField` of
`bool3ErratumEdgeField` evaluates to `-2 ≠ 0` in `IsSourceCubeConsistent` on `bool3Cube`. -/
theorem not_isSourceCubeConsistent_curvatureField_bool3 :
    ¬ IsSourceCubeConsistent (curvatureField bool3LinearExt bool3ErratumEdgeField) := by
  classical
  intro hsrc
  have heq := hsrc bool3Cube
  have hg1 := lt_insertAdmissible bool3Cube.base bool3Cube.fst bool3Cube.fst_mem
  have hg2 := lt_insertAdmissible bool3Cube.base bool3Cube.snd bool3Cube.snd_mem
  have hg3 := lt_insertAdmissible bool3Cube.base bool3Cube.thd bool3Cube.thd_mem
  have h12 : curvatureField bool3LinearExt bool3ErratumEdgeField bool3Cube.face₁₂ = -1 := by
    simp only [curvatureField_apply, diamondCurvature_def, ThreeCube.face₁₂]
    have h4 : bool3ErratumEdgeField
        ⟨insertAdmissible bool3Cube.base bool3Cube.fst bool3Cube.fst_mem,
          bool3Cube.snd, bool3Cube.face₁₂.snd_mem_insert⟩ = 0 :=
      bool3ErratumEdgeField_zero_of_ne (Or.inl hg1.ne')
    rw [bool3ErratumEdgeField_zero_of_ne (Or.inr bool3Cube.ne₁₂.symm),
      bool3ErratumEdgeField_zero_of_ne (Or.inl hg2.ne'), h4]
    simp only [bool3ErratumEdgeField, and_self, ↓reduceIte]
    norm_num
  have h13 : curvatureField bool3LinearExt bool3ErratumEdgeField bool3Cube.face₁₃ = -1 := by
    simp only [curvatureField_apply, diamondCurvature_def, ThreeCube.face₁₃]
    have h4 : bool3ErratumEdgeField
        ⟨insertAdmissible bool3Cube.base bool3Cube.fst bool3Cube.fst_mem,
          bool3Cube.thd, bool3Cube.face₁₃.snd_mem_insert⟩ = 0 :=
      bool3ErratumEdgeField_zero_of_ne (Or.inl hg1.ne')
    rw [bool3ErratumEdgeField_zero_of_ne (Or.inr bool3Cube.ne₁₃.symm),
      bool3ErratumEdgeField_zero_of_ne (Or.inl hg3.ne'), h4]
    simp only [bool3ErratumEdgeField, and_self, ↓reduceIte]
    norm_num
  have h23 : curvatureField bool3LinearExt bool3ErratumEdgeField bool3Cube.face₂₃ = 0 := by
    rw [curvatureField_apply, diamondCurvature_def,
      bool3ErratumEdgeField_zero_of_ne (Or.inr bool3Cube.ne₁₃.symm),
      bool3ErratumEdgeField_zero_of_ne (Or.inl hg3.ne'),
      bool3ErratumEdgeField_zero_of_ne (Or.inr bool3Cube.ne₁₂.symm),
      bool3ErratumEdgeField_zero_of_ne (Or.inl hg2.ne')]
    norm_num
  rw [h12, curvature_bool3Erratum_of_gt hg3, h13, curvature_bool3Erratum_of_gt hg2,
    h23, curvature_bool3Erratum_of_gt hg1] at heq
  norm_num at heq

/-- Diamond field on `Bool × Bool × Bool` equal to `1` on `bool3Cube.face₁₂`, `-1` on
`bool3Cube.face₁₃`, and `0` elsewhere, witnessing non-realizability under the literal middle-sign
cube-consistency condition. -/
noncomputable def bool3ErratumDiamondField : DiamondField bool3LinearExt :=
  fun d ↦
    let _ : Decidable (d = bool3Cube.face₁₂) := Classical.propDecidable _
    let _ : Decidable (d = bool3Cube.face₁₃) := Classical.propDecidable _
    if d = bool3Cube.face₁₂ then 1 else if d = bool3Cube.face₁₃ then -1 else 0

private lemma bool3_insertAdmissible_ne_base {K : LowerSet (Bool × Bool × Bool)}
    {a : Bool × Bool × Bool} (ha : a ∈ admissibleAdditions K) (c : ThreeCube bool3LinearExt)
    (hbase : c.base = K) : insertAdmissible K a ha ≠ bool3Cube.base := by
  intro heq
  have hbot : ∀ x : Bool × Bool × Bool, x ≤ (false, false, false) → x = (false, false, false) := by
    decide
  have ha_mem : a ∈ bool3Cube.base := heq ▸ (Or.inl rfl : a ∈ insertAdmissible K a ha)
  have ha_eq : a = (false, false, false) := hbot a ha_mem
  have hK_bot : K = ⊥ := SetLike.ext fun x ↦ by
    refine ⟨fun hx ↦ ?_, fun hx ↦ (LowerSet.notMem_bot hx).elim⟩
    have hx_mem : x ∈ bool3Cube.base := heq ▸ (Or.inr hx : x ∈ insertAdmissible K a ha)
    have hx_eq : x = (false, false, false) := hbot x hx_mem
    rw [hx_eq, ← ha_eq] at hx
    exact absurd hx ha.1
  have hadm_bot : ∀ y : Bool × Bool × Bool,
      y ∈ admissibleAdditions (⊥ : LowerSet (Bool × Bool × Bool)) →
        y = (false, false, false) := fun y hy ↦
    (by decide : ∀ y : Bool × Bool × Bool,
      (∀ z : Bool × Bool × Bool, ¬ (z ≤ y ∧ ¬ y ≤ z)) → y = (false, false, false)) y
      fun z hz ↦ LowerSet.notMem_bot (hy.2 (lt_iff_le_not_ge.mpr hz))
  exact c.ne₁₂ ((hadm_bot c.fst (hK_bot ▸ hbase ▸ c.fst_mem)).trans
    (hadm_bot c.snd (hK_bot ▸ hbase ▸ c.snd_mem)).symm)

private lemma eq_bool3Cube_of_base_eq (c : ThreeCube bool3LinearExt)
    (hb : c.base = bool3Cube.base) : c = bool3Cube := by
  have hadm : ∀ x : Bool × Bool × Bool, x ∈ admissibleAdditions bool3Cube.base →
      x = (true, false, false) ∨ x = (false, true, false) ∨ x = (false, false, true) := fun x hx ↦
    (by decide : ∀ x : Bool × Bool × Bool, ¬ x ≤ (false, false, false) →
      (∀ u : Bool × Bool × Bool, (u ≤ x ∧ ¬ x ≤ u) → u ≤ (false, false, false)) →
      x = (true, false, false) ∨ x = (false, true, false) ∨ x = (false, false, true))
      x hx.1 fun u hu ↦ hx.2 (lt_iff_le_not_ge.mpr hu)
  have h1 := hadm c.fst (hb ▸ c.fst_mem); have h2 := hadm c.snd (hb ▸ c.snd_mem)
  have h3 := hadm c.thd (hb ▸ c.thd_mem); have h12 := c.lt₁₂; have h23 := c.lt₂₃
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> rcases h3 with h3 | h3 | h3 <;>
    rw [h1, h2] at h12 <;> try exact absurd h12 (by decide)
  all_goals try (rw [h2, h3] at h23; exact absurd h23 (by decide))
  exact ThreeCube.ext hb h1 h2 h3

/-- Counterexample to realizability under the literal middle-sign cube-consistency condition:
`bool3ErratumDiamondField` satisfies `IsSourceCubeConsistent`, yet fails `IsCubeConsistent` and is
not realized by any edge field. -/
theorem exists_isSourceCubeConsistent_not_realizable_bool3 :
    IsSourceCubeConsistent bool3ErratumDiamondField ∧
    ¬ IsCubeConsistent bool3ErratumDiamondField ∧
    ¬ ∃ g : EdgeField (Bool × Bool × Bool),
      curvatureField bool3LinearExt g = bool3ErratumDiamondField := by
  classical
  rcases bool3Cube_faces_ne_face₁₂ with ⟨h12t, h13, h13t, h23, h23t⟩
  rcases bool3Cube_faces_ne_face₁₃ with ⟨h12t', h13t', h23', h23t'⟩
  have hsrc : IsSourceCubeConsistent bool3ErratumDiamondField := fun c ↦ by
    by_cases hc : c = bool3Cube
    · subst hc
      simp only [bool3ErratumDiamondField, h12t, h12t', h13, h13t, h13t', h23, h23', h23t, h23t',
        ↓reduceIte]
      norm_num
    · have hbase_ne : c.base ≠ bool3Cube.base := fun h ↦ hc (eq_bool3Cube_of_base_eq c h)
      have hzero : ∀ d : Diamond bool3LinearExt, d.base ≠ bool3Cube.base →
          bool3ErratumDiamondField d = 0 := fun d hd ↦ by
        simp only [bool3ErratumDiamondField]
        rw [ite_eq_right (fun h ↦ hd (congrArg Diamond.base h)),
          ite_eq_right (fun h ↦ hd (congrArg Diamond.base h))]
      rw [hzero c.face₁₂ hbase_ne,
        hzero c.face₁₂Top (bool3_insertAdmissible_ne_base c.thd_mem c rfl),
        hzero c.face₁₃ hbase_ne,
        hzero c.face₁₃Top (bool3_insertAdmissible_ne_base c.snd_mem c rfl),
        hzero c.face₂₃ hbase_ne,
        hzero c.face₂₃Top (bool3_insertAdmissible_ne_base c.fst_mem c rfl)]
      norm_num
  have hnot_cc : ¬ IsCubeConsistent bool3ErratumDiamondField := fun hcc ↦ by
    have heq := hcc bool3Cube
    simp only [bool3ErratumDiamondField, h12t, h12t', h13, h13t, h13t', h23, h23', h23t, h23t',
      ↓reduceIte] at heq
    norm_num at heq
  exact ⟨hsrc, hnot_cc, (realizable_iff_isCubeConsistent bool3ErratumDiamondField).not.mpr hnot_cc⟩

end Witnesses

end Papers.arxiv_2604_26472
