module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateus de Oliveira Oliveira, Sam Urmian,
   "TreeWidzard: An Engine for Width-Based Dynamic Programming and Automated Theorem Proving",
   arXiv:2605.09732 (v1), https://arxiv.org/abs/2605.09732. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2605_09732.ATPSymmetryPruning
public import Papers.arxiv_2605_09732.ChromaticCore
public import Papers.arxiv_2605_09732.IndependenceCore

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The `VertexCount` Invariant DP-Core, Unbounded ATP, Premise Pruning, and Counterexamples

This file formalizes the `VertexCount` invariant dynamic programming core, its exact singleton
witness invariant, graph-isomorphism invariance, relabel-equivariance, the unboundedness of its
reachable state space on bounded-pathwidth and bounded-treewidth instruction trees, the recovery
of a finite witness-set and global DP-state domain under vertex-bound premise pruning, the
colorability–independence inequality underlying compositional property specifications, and the
concrete cycle $C_{15}$ and clique $K_4$ counterexamples refuting algebraic degree-to-independence
implications from `arXiv:2605.09732v1`.

## Main declarations

* `Papers.«arxiv-2605.09732».VertexCountWitness`: local witness storing `vertexCount : ℕ`, with
  `isEqual`, strict weak order `isLess`, identity `relabel`, and injective `hashValue`.
* `Papers.«arxiv-2605.09732».vertexCountCore`, `Papers.«arxiv-2605.09732».vertexCountMaxCore`:
  bottom-up `VertexCount` DP-core (`CoreType.min`) and its `CoreType.max` counterpart.
* `Papers.«arxiv-2605.09732».evalWitnesses_vertexCountCore`,
  `Papers.«arxiv-2605.09732».accepts_vertexCountCore`,
  `Papers.«arxiv-2605.09732».evalInv_vertexCountCore`,
  `Papers.«arxiv-2605.09732».evalInv_vertexCountMaxCore_eq_evalInv_vertexCountCore`,
  `Papers.«arxiv-2605.09732».isIsoInvariant_vertexCountCore`,
  `Papers.«arxiv-2605.09732».isRelabelEquivariant_vertexCountCore`: singleton witness invariant,
  exactness, min/max equivalence, isomorphism invariance, and relabel-equivariance.
* `Papers.«arxiv-2605.09732».edgelessIPD`,
  `Papers.«arxiv-2605.09732».infinite_reachable_vertexCountCore_witnessSets_ipd`,
  `Papers.«arxiv-2605.09732».infinite_reachable_vertexCountCore_witnessSets_itd`: explicit
  $n$-vertex edgeless $k$-IPD chains witnessing infinite reachable witness-set spaces.
* `Papers.«arxiv-2605.09732».isDownwardClosedOnITD_evalInv_vertexCountCore_le`,
  `Papers.«arxiv-2605.09732».evalWitnesses_vertexCountCore_mem_bounded_of_isSubterm`,
  `Papers.«arxiv-2605.09732».holdsOnITD_vertexBound20TautologyFormula`: downward-closedness,
  $(N + 1)$-element witness-set bounding under premise pruning, and satisfaction of
  `(INV(z) <= 20) IMPLIES (1 == 1)`.
* `Papers.«arxiv-2605.09732».card_le_mul_indepNum_of_colorable`,
  `Papers.«arxiv-2605.09732».div_sub_one_lt_indepNum_of_colorable`: general $c$-colorability lower
  bound $\alpha(G) > |V(G)| / c - 1$ for $c > 0$.
* `Papers.«arxiv-2605.09732».cycleGraph_15_counterexample`,
  `Papers.«arxiv-2605.09732».completeGraph_fin_4_counterexample`:
  counterexamples $C_{15}$ ($\Delta = 2, \alpha = 7, \mathrm{tw} = \mathrm{pw} = 2$) and $K_4$
  ($\Delta = 3, \alpha = 1, \mathrm{tw} = \mathrm{pw} = 3$) under standard Lean axioms.

## Source correspondence

* Section 3.4.2 (`\label{subsection:PremiseSearch}`) and Appendix B.1–B.2
  (`\label{appendix:unbounded_atp}`): `edgelessIPD`,
  `infinite_reachable_vertexCountCore_witnessSets_ipd`,
  `infinite_reachable_vertexCountCore_witnessSets_itd`,
  `infinite_reachableCanonDPState_vertexCountCore`,
  `isDownwardClosedOnITD_evalInv_vertexCountCore_le`,
  `evalWitnesses_vertexCountCore_mem_bounded_of_isSubterm`,
  `card_image_singleton_vertexCountWitness_range`,
  `finite_premiseBounded_globalDPStates_vertexCountCore`, `vertexBound20TautologyFormula`,
  `holdsOnITD_vertexBound20TautologyFormula`.
* Appendix B.3 (`\label{subsec:vertex_count_core}`): `VertexCountWitness`, `vertexCountCore`,
  `vertexCountMaxCore`, `evalWitnesses_vertexCountCore`, `maxWitnessSetSize_vertexCountCore`,
  `finalWitnesses_vertexCountCore`, `accepts_vertexCountCore`, `evalInv_vertexCountCore`,
  `evalInv_vertexCountMaxCore_eq_evalInv_vertexCountCore`, `isIsoInvariant_vertexCountCore`,
  `isRelabelEquivariant_vertexCountCore`.
* Section 3.1 (`\label{usage:property file}`): `ThreeColorIndepWitness`, `threeColorIndepCores`,
  `threeColorableAndIndepAtLeastTwoFormula`,
  `holdsOnITD_threeColorableAndIndepAtLeastTwoFormula_iff`,
  `holdsOnITD_threeColorableAndIndepAtLeastTwoFormula_diamondIPD`.
* Appendix A.4.2 (lines 129–159): `fourNotThreeCores`, `fourNotThreeColorableFormula`,
  `holdsOnITD_fourNotThreeColorableFormula_iff`, `card_le_mul_indepNum_of_colorable`,
  `div_le_indepNum_of_colorable`, `div_sub_one_lt_indepNum_of_colorable`,
  `five_colorable_indepNum_gt`, `ColorableIndepWitness`, `colorableIndepCores`,
  `colorableIndepBoundExpr`, `wellDefined_colorableIndepBoundExpr`, `colorableIndepBoundFormula`,
  `holdsOnITD_colorableIndepBoundFormula`, `holdsOnITD_fiveColorableIndepBoundFormula`.
* Appendix C (`\label{appendix:additional_counterexamples}`, Figures 5 and 6,
  `\label{fig:c15_counterexample}`, `\label{fig:k4_counterexample}`):
  `maxDegree_cycleGraph_15`, `maxDegree_cycleGraph_15_le`, `indepNum_cycleGraph_15`,
  `two_mul_indepNum_lt_card_cycleGraph_15`, `cycle15PD`, `isPathDecompositionOfWidthLe_cycle15PD`,
  `pathwidth_cycleGraph_15_le`, `treewidth_cycleGraph_15_le`, `treewidth_cycleGraph_15`,
  `pathwidth_cycleGraph_15`, `exists_isValidIPD_cycleGraph_15`, `cycleGraph_15_counterexample`,
  `maxDegree_completeGraph_fin_4`, `indepNum_completeGraph_fin_4`,
  `two_mul_indepNum_lt_card_completeGraph_fin_4`, `treewidth_completeGraph_fin_4`,
  `pathwidth_completeGraph_fin_4`, `exists_isValidIPD_completeGraph_fin_4`,
  `completeGraph_fin_4_counterexample`.
-/

public section

namespace Papers.arxiv_2605_09732

/-! ### 1. Local Witness Structure and `VertexCount` DP-Core -/

/-- Local witness for the `VertexCount` invariant DP-core, tracking the number of vertices observed
in the current subtree of an instructive tree decomposition. -/
structure VertexCountWitness where
  /-- Number of vertices observed in the subgraph evaluated at the current decomposition node. -/
  vertexCount : ℕ := 0
  deriving DecidableEq, Repr

instance instInhabitedVertexCountWitness : Inhabited VertexCountWitness :=
  ⟨{}⟩

@[ext]
theorem VertexCountWitness.ext {l r : VertexCountWitness}
    (h : l.vertexCount = r.vertexCount) : l = r := by
  cases l; cases r; cases h; rfl

/-- Boolean equality test on `VertexCountWitness` comparing `vertexCount`. -/
def VertexCountWitness.isEqual (l r : VertexCountWitness) : Bool :=
  decide (l.vertexCount = r.vertexCount)

theorem VertexCountWitness.isEqual_def (l r : VertexCountWitness) :
    l.isEqual r = decide (l.vertexCount = r.vertexCount) := by rfl

@[simp, grind =]
theorem VertexCountWitness.isEqual_eq_true_iff (l r : VertexCountWitness) :
    l.isEqual r = true ↔ l = r := by
  rw [VertexCountWitness.isEqual_def, decide_eq_true_iff]
  exact ⟨VertexCountWitness.ext, fun h => congrArg VertexCountWitness.vertexCount h⟩

theorem VertexCountWitness.isEqual_refl (w : VertexCountWitness) :
    w.isEqual w = true := by
  simp

theorem VertexCountWitness.isEqual_symm (l r : VertexCountWitness) :
    l.isEqual r = r.isEqual l := by
  rw [Bool.eq_iff_iff, isEqual_eq_true_iff, isEqual_eq_true_iff, eq_comm]

/-- Strict ordering comparator on `VertexCountWitness` comparing `vertexCount`. -/
def VertexCountWitness.isLess (l r : VertexCountWitness) : Bool :=
  decide (l.vertexCount < r.vertexCount)

theorem VertexCountWitness.isLess_def (l r : VertexCountWitness) :
    l.isLess r = decide (l.vertexCount < r.vertexCount) := by rfl

@[simp, grind =]
theorem VertexCountWitness.isLess_eq_true_iff (l r : VertexCountWitness) :
    l.isLess r = true ↔ l.vertexCount < r.vertexCount := by
  rw [VertexCountWitness.isLess_def, decide_eq_true_iff]

@[simp, grind =]
theorem VertexCountWitness.isLess_eq_false_iff (l r : VertexCountWitness) :
    l.isLess r = false ↔ ¬l.vertexCount < r.vertexCount := by
  rw [VertexCountWitness.isLess_def, decide_eq_false_iff_not]

/-- Irreflexivity of `VertexCountWitness.isLess`. -/
theorem VertexCountWitness.isLess_irrefl (w : VertexCountWitness) :
    w.isLess w = false := by
  simp

/-- Transitivity of `VertexCountWitness.isLess`. -/
theorem VertexCountWitness.isLess_trans {a b c : VertexCountWitness}
    (hab : a.isLess b = true) (hbc : b.isLess c = true) :
    a.isLess c = true := by
  rw [isLess_eq_true_iff] at hab hbc ⊢
  exact hab.trans hbc

/-- Asymmetry of `VertexCountWitness.isLess`. -/
theorem VertexCountWitness.isLess_asymm {l r : VertexCountWitness}
    (h : l.isLess r = true) : r.isLess l = false := by
  rw [isLess_eq_true_iff] at h
  rw [isLess_eq_false_iff]
  omega

/-- Trichotomy of `VertexCountWitness.isLess`. -/
theorem VertexCountWitness.isLess_trichotomous (l r : VertexCountWitness) :
    l.isLess r = true ∨ l = r ∨ r.isLess l = true := by
  rcases lt_trichotomy l.vertexCount r.vertexCount with hlt | heq | hgt
  · exact Or.inl ((isLess_eq_true_iff l r).mpr hlt)
  · exact Or.inr (Or.inl (VertexCountWitness.ext heq))
  · exact Or.inr (Or.inr ((isLess_eq_true_iff r l).mpr hgt))

/-- Relabeling action on `VertexCountWitness` under permutations of active bag labels, acting as
the identity since vertex count is independent of bag label assignments. -/
def VertexCountWitness.relabel {k : ℕ} (_ : Equiv.Perm (Fin (k + 1)))
    (w : VertexCountWitness) : VertexCountWitness :=
  w

theorem VertexCountWitness.relabel_def {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) :
    VertexCountWitness.relabel σ = fun w => w := by rfl

@[simp, grind =]
theorem VertexCountWitness.relabel_apply {k : ℕ} (σ : Equiv.Perm (Fin (k + 1)))
    (w : VertexCountWitness) :
    VertexCountWitness.relabel σ w = w := by rfl

/-- Hash value of a `VertexCountWitness`, equal to its stored `vertexCount`. -/
def VertexCountWitness.hashValue (w : VertexCountWitness) : ℕ :=
  w.vertexCount

theorem VertexCountWitness.hashValue_def :
    VertexCountWitness.hashValue = VertexCountWitness.vertexCount := by rfl

@[simp, grind =]
theorem VertexCountWitness.hashValue_apply (w : VertexCountWitness) :
    w.hashValue = w.vertexCount := by rfl

/-- `VertexCountWitness.hashValue` is injective. -/
theorem VertexCountWitness.hashValue_injective :
    Function.Injective VertexCountWitness.hashValue :=
  fun _ _ h => VertexCountWitness.ext h

/-- The `VertexCount` invariant DP-core over $k$-instructive tree decompositions, computing the
total number of vertices $|V(G(\tau))|$ bottom-up with `CoreType.min`. -/
def vertexCountCore (k : ℕ) : DPCore k VertexCountWitness where
  coreName := "VertexCount"
  coreType := .min
  initializeLeaf := {⟨0⟩}
  introV := fun _ _ w => {⟨w.vertexCount + 1⟩}
  introE := fun _ _ _ w => {w}
  forgetV := fun _ _ w => {w}
  join := fun B w₁ w₂ => {⟨w₁.vertexCount + w₂.vertexCount - B.card⟩}
  isFinalWitness := fun _ _ => true
  clean := id
  inv := fun _ w => (w.vertexCount : ℤ)

theorem vertexCountCore_def (k : ℕ) :
    vertexCountCore k =
      { coreName := "VertexCount"
        coreType := .min
        initializeLeaf := {⟨0⟩}
        introV := fun _ _ w => {⟨w.vertexCount + 1⟩}
        introE := fun _ _ _ w => {w}
        forgetV := fun _ _ w => {w}
        join := fun B w₁ w₂ => {⟨w₁.vertexCount + w₂.vertexCount - B.card⟩}
        isFinalWitness := fun _ _ => true
        clean := id
        inv := fun _ w => (w.vertexCount : ℤ) } := by rfl

@[simp, grind =] theorem vertexCountCore_coreName (k : ℕ) :
    (vertexCountCore k).coreName = "VertexCount" := by rfl
@[simp, grind =] theorem vertexCountCore_coreType (k : ℕ) :
    (vertexCountCore k).coreType = .min := by rfl
@[simp, grind =] theorem vertexCountCore_initializeLeaf (k : ℕ) :
    (vertexCountCore k).initializeLeaf = {⟨0⟩} := by rfl
@[simp, grind =] theorem vertexCountCore_introV (k : ℕ) (u : Fin (k + 1))
    (B : Finset (Fin (k + 1))) (w : VertexCountWitness) :
    (vertexCountCore k).introV u B w = {⟨w.vertexCount + 1⟩} := by rfl
@[simp, grind =] theorem vertexCountCore_introE (k : ℕ) (u v : Fin (k + 1))
    (B : Finset (Fin (k + 1))) (w : VertexCountWitness) :
    (vertexCountCore k).introE u v B w = {w} := by rfl
@[simp, grind =] theorem vertexCountCore_forgetV (k : ℕ) (u : Fin (k + 1))
    (B : Finset (Fin (k + 1))) (w : VertexCountWitness) :
    (vertexCountCore k).forgetV u B w = {w} := by rfl
@[simp, grind =] theorem vertexCountCore_join (k : ℕ) (B : Finset (Fin (k + 1)))
    (w₁ w₂ : VertexCountWitness) :
    (vertexCountCore k).join B w₁ w₂ = {⟨w₁.vertexCount + w₂.vertexCount - B.card⟩} := by rfl
@[simp, grind =] theorem vertexCountCore_isFinalWitness (k : ℕ) (B : Finset (Fin (k + 1)))
    (w : VertexCountWitness) :
    (vertexCountCore k).isFinalWitness B w = true := by rfl
@[simp, grind =] theorem vertexCountCore_clean (k : ℕ) (S : Finset VertexCountWitness) :
    (vertexCountCore k).clean S = S := by rfl
@[simp, grind =] theorem vertexCountCore_inv (k : ℕ) (B : Finset (Fin (k + 1)))
    (w : VertexCountWitness) :
    (vertexCountCore k).inv B w = (w.vertexCount : ℤ) := by rfl

/-- Variant of `vertexCountCore` with `coreType := .max`, used to witness that minimization and
maximization modes yield identical numerical invariants because `VertexCount` maintains a singleton
witness set. -/
def vertexCountMaxCore (k : ℕ) : DPCore k VertexCountWitness :=
  { vertexCountCore k with coreType := .max }

theorem vertexCountMaxCore_def (k : ℕ) :
    vertexCountMaxCore k = { vertexCountCore k with coreType := .max } := by rfl

@[simp, grind =] theorem vertexCountMaxCore_coreType (k : ℕ) :
    (vertexCountMaxCore k).coreType = .max := by rfl
@[simp, grind =] theorem vertexCountMaxCore_inv (k : ℕ) (B : Finset (Fin (k + 1)))
    (w : VertexCountWitness) :
    (vertexCountMaxCore k).inv B w = (w.vertexCount : ℤ) := by rfl

/-! ### 2. Exactness, Invariance, Unboundedness, and Premise-Pruned Finiteness -/

/-- **Singleton Witness Invariant for `VertexCount`**: on every valid $k$-instructive tree
decomposition $\tau$, bottom-up evaluation of `vertexCountCore k` produces the exact singleton
witness `{⟨Fintype.card (ITDVert τ)⟩}`. -/
theorem evalWitnesses_vertexCountCore {k : ℕ} {τ : ITDTerm k} (hval : IsValidITD τ) :
    evalWitnesses (vertexCountCore k) τ = {⟨Fintype.card (ITDVert τ)⟩} := by
  induction τ with
  | leaf =>
      rw [evalWitnesses_leaf, card_itdVert_leaf]
      simp
  | introVertex u t ih =>
      rcases (isValidITD_introVertex_iff u t).mp hval with ⟨_, ht⟩
      rw [evalWitnesses_introVertex, ih ht, card_itdVert_introVertex]
      simp
  | forgetVertex u t ih =>
      rcases (isValidITD_forgetVertex_iff u t).mp hval with ⟨_, ht⟩
      rw [evalWitnesses_forgetVertex, ih ht, card_itdVert_forgetVertex]
      simp
  | introEdge u v t ih =>
      rcases (isValidITD_introEdge_iff u v t).mp hval with ⟨_, _, _, ht⟩
      rw [evalWitnesses_introEdge, ih ht, card_itdVert_introEdge]
      simp
  | join t₁ t₂ ih₁ ih₂ =>
      rcases (isValidITD_join_iff t₁ t₂).mp hval with ⟨hbag, ht₁, ht₂⟩
      rw [evalWitnesses_join, ih₁ ht₁, ih₂ ht₂, card_itdVert_join t₁ t₂ hbag]
      simp

/-- Across every subtree of any valid $k$-ITD $\tau$, the witness-set size of `vertexCountCore k`
is identically `1`. -/
theorem maxWitnessSetSize_vertexCountCore {k : ℕ} {τ : ITDTerm k} (hval : IsValidITD τ) :
    maxWitnessSetSize (vertexCountCore k) τ = 1 := by
  induction τ with
  | leaf =>
      rw [maxWitnessSetSize_leaf, evalWitnesses_vertexCountCore isValidITD_leaf]
      simp
  | introVertex u t ih =>
      rcases (isValidITD_introVertex_iff u t).mp hval with ⟨_, ht⟩
      rw [maxWitnessSetSize_introVertex, evalWitnesses_vertexCountCore hval, ih ht]
      simp
  | forgetVertex u t ih =>
      rcases (isValidITD_forgetVertex_iff u t).mp hval with ⟨_, ht⟩
      rw [maxWitnessSetSize_forgetVertex, evalWitnesses_vertexCountCore hval, ih ht]
      simp
  | introEdge u v t ih =>
      rcases (isValidITD_introEdge_iff u v t).mp hval with ⟨_, _, _, ht⟩
      rw [maxWitnessSetSize_introEdge, evalWitnesses_vertexCountCore hval, ih ht]
      simp
  | join t₁ t₂ ih₁ ih₂ =>
      rcases (isValidITD_join_iff t₁ t₂).mp hval with ⟨_, ht₁, ht₂⟩
      rw [maxWitnessSetSize_join, evalWitnesses_vertexCountCore hval, ih₁ ht₁, ih₂ ht₂]
      simp

/-- On every valid $k$-ITD $\tau$, the final witness set of `vertexCountCore k` at the root is the
singleton `{⟨Fintype.card (ITDVert τ)⟩}`. -/
theorem finalWitnesses_vertexCountCore {k : ℕ} {τ : ITDTerm k} (hval : IsValidITD τ) :
    finalWitnesses (vertexCountCore k) τ = {⟨Fintype.card (ITDVert τ)⟩} := by
  rw [finalWitnesses_def, evalWitnesses_vertexCountCore hval]
  simp

/-- `vertexCountCore k` accepts every valid $k$-instructive tree decomposition. -/
theorem accepts_vertexCountCore {k : ℕ} {τ : ITDTerm k} (hval : IsValidITD τ) :
    accepts (vertexCountCore k) τ := by
  rw [accepts_iff, finalWitnesses_vertexCountCore hval]
  exact Finset.singleton_nonempty _

/-- Boolean acceptance of `vertexCountCore k` evaluates to `true` on every valid $k$-ITD. -/
theorem acceptsBool_vertexCountCore {k : ℕ} {τ : ITDTerm k} (hval : IsValidITD τ) :
    acceptsBool (vertexCountCore k) τ = true :=
  (acceptsBool_eq_true_iff (vertexCountCore k) τ).mpr (accepts_vertexCountCore hval)

/-- **Exactness of `VertexCount`**: on every valid $k$-instructive tree decomposition $\tau$,
`evalInv (vertexCountCore k) τ` equals `(Fintype.card (ITDVert τ) : ℤ)`. -/
theorem evalInv_vertexCountCore {k : ℕ} {τ : ITDTerm k} (hval : IsValidITD τ) :
    evalInv (vertexCountCore k) τ = (Fintype.card (ITDVert τ) : ℤ) := by
  rw [evalInv_singleton_of_min (vertexCountCore_coreType k) (finalWitnesses_vertexCountCore hval),
    vertexCountCore_inv]

/-- `vertexCountMaxCore k` produces the exact same bottom-up witness set as `vertexCountCore k` on
every instruction tree. -/
theorem evalWitnesses_vertexCountMaxCore (k : ℕ) (τ : ITDTerm k) :
    evalWitnesses (vertexCountMaxCore k) τ = evalWitnesses (vertexCountCore k) τ := by
  rw [vertexCountMaxCore_def]
  induction τ <;> simp_all

/-- `vertexCountMaxCore k` produces the exact same root final witness set as `vertexCountCore k` on
every instruction tree. -/
theorem finalWitnesses_vertexCountMaxCore (k : ℕ) (τ : ITDTerm k) :
    finalWitnesses (vertexCountMaxCore k) τ = finalWitnesses (vertexCountCore k) τ := by
  rw [finalWitnesses_def, finalWitnesses_def, evalWitnesses_vertexCountMaxCore,
    vertexCountMaxCore_def]

/-- **Min/Max Mode Equivalence for `VertexCount`**: replacing `CoreType.min` with `CoreType.max` in
`vertexCountCore k` leaves `evalInv` unchanged on every valid $k$-ITD because the final witness set
is a singleton. -/
theorem evalInv_vertexCountMaxCore_eq_evalInv_vertexCountCore {k : ℕ} {τ : ITDTerm k}
    (hval : IsValidITD τ) :
    evalInv (vertexCountMaxCore k) τ = evalInv (vertexCountCore k) τ := by
  have hfin : finalWitnesses (vertexCountMaxCore k) τ = {⟨Fintype.card (ITDVert τ)⟩} := by
    rw [finalWitnesses_vertexCountMaxCore, finalWitnesses_vertexCountCore hval]
  rw [evalInv_singleton_of_max (vertexCountMaxCore_coreType k) hfin, vertexCountMaxCore_inv,
    evalInv_vertexCountCore hval]

/-- **Decomposition-Independence of `VertexCount`**: `vertexCountCore k` is isomorphism-invariant
across all valid $k$-ITDs evaluating to isomorphic graphs. -/
theorem isIsoInvariant_vertexCountCore (k : ℕ) :
    IsIsoInvariant (vertexCountCore k) := by
  refine isIsoInvariant_of_accepts_all (fun _ hval => accepts_vertexCountCore hval) ?_
  intro τ₁ τ₂ h₁ h₂ ⟨e⟩
  rw [evalInv_vertexCountCore h₁, evalInv_vertexCountCore h₂]
  exact congrArg Nat.cast (Fintype.card_congr e.toEquiv)

/-- **Relabel-Equivariance of `VertexCount`**: `vertexCountCore k` is equivariant with respect to
label permutations `Equiv.Perm (Fin (k + 1))` and the identity witness relabeling
`VertexCountWitness.relabel`. -/
theorem isRelabelEquivariant_vertexCountCore (k : ℕ) :
    IsRelabelEquivariant (vertexCountCore k) VertexCountWitness.relabel :=
  { initializeLeaf_relabel := fun _ => by simp
    introV_relabel := fun _ _ _ _ => by simp
    forgetV_relabel := fun _ _ _ _ => by simp
    introE_relabel := fun _ _ _ _ _ => by simp
    join_relabel := fun _ _ _ _ => by simp
    clean_relabel := fun _ _ => by simp
    isFinalWitness_relabel := fun _ _ _ => by simp
    inv_relabel := fun _ _ _ => by simp }

/-- Explicit $n$-vertex edgeless $k$-instructive path decomposition obtained by starting from
`leaf` and iterating `forgetVertex 0 (introVertex 0 ·)` $n$ times. -/
def edgelessIPD (k : ℕ) : ℕ → ITDTerm k
  | 0 => .leaf
  | n + 1 => .forgetVertex 0 (.introVertex 0 (edgelessIPD k n))

@[simp, grind =]
theorem edgelessIPD_zero (k : ℕ) : edgelessIPD k 0 = .leaf := by rfl

@[simp, grind =]
theorem edgelessIPD_succ (k n : ℕ) :
    edgelessIPD k (n + 1) = .forgetVertex 0 (.introVertex 0 (edgelessIPD k n)) := by rfl

/-- Every `edgelessIPD k n` has an empty root active-label bag. -/
@[simp, grind =]
theorem activeBag_edgelessIPD (k n : ℕ) :
    activeBag (edgelessIPD k n) = ∅ := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

/-- Every `edgelessIPD k n` is a valid $k$-instructive path decomposition ($\mathrm{IPD}_k$). -/
theorem isValidIPD_edgelessIPD (k n : ℕ) :
    IsValidIPD (edgelessIPD k n) := by
  induction n with
  | zero => exact isValidIPD_leaf
  | succ n ih => simp [ih]

/-- Every `edgelessIPD k n` is a valid $k$-instructive tree decomposition ($\mathrm{ITD}_k$). -/
theorem isValidITD_edgelessIPD (k n : ℕ) :
    IsValidITD (edgelessIPD k n) :=
  (isValidIPD_edgelessIPD k n).isValidITD

/-- `edgelessIPD k n` constructs a graph on exactly $n$ vertices. -/
@[simp]
theorem card_itdVert_edgelessIPD (k n : ℕ) :
    Fintype.card (ITDVert (edgelessIPD k n)) = n := by
  induction n with
  | zero => exact card_itdVert_leaf
  | succ n ih =>
      rw [edgelessIPD_succ, card_itdVert_forgetVertex, card_itdVert_introVertex, ih]

/-- Evaluating `vertexCountCore k` on `edgelessIPD k n` yields the singleton witness `{⟨n⟩}`. -/
@[simp, grind =]
theorem evalWitnesses_vertexCountCore_edgelessIPD (k n : ℕ) :
    evalWitnesses (vertexCountCore k) (edgelessIPD k n) = {⟨n⟩} := by
  rw [evalWitnesses_vertexCountCore (isValidITD_edgelessIPD k n), card_itdVert_edgelessIPD]

/-- Evaluating the numerical invariant of `vertexCountCore k` on `edgelessIPD k n` yields `n`. -/
@[simp, grind =]
theorem evalInv_vertexCountCore_edgelessIPD (k n : ℕ) :
    evalInv (vertexCountCore k) (edgelessIPD k n) = (n : ℤ) := by
  rw [evalInv_vertexCountCore (isValidITD_edgelessIPD k n), card_itdVert_edgelessIPD]

private theorem singleton_vertexCountWitness_injective :
    Function.Injective (fun n : ℕ => ({⟨n⟩} : Finset VertexCountWitness)) := by
  intro m n h
  have hmk : (⟨m⟩ : VertexCountWitness) = ⟨n⟩ := Finset.singleton_injective h
  exact congrArg VertexCountWitness.vertexCount hmk

/-- **Unboundedness of `VertexCount` over $\mathrm{IPD}_k$**: for every width bound
$k \in \mathbb{N}$, the set of witness states of `vertexCountCore k` reachable across valid
$k$-instructive path decompositions is infinite. -/
theorem infinite_reachable_vertexCountCore_witnessSets_ipd (k : ℕ) :
    {s : Finset VertexCountWitness |
      ∃ τ : ITDTerm k, IsValidIPD τ ∧ evalWitnesses (vertexCountCore k) τ = s}.Infinite := by
  refine Set.infinite_of_injective_forall_mem singleton_vertexCountWitness_injective ?_
  intro n
  exact ⟨edgelessIPD k n, isValidIPD_edgelessIPD k n,
    evalWitnesses_vertexCountCore_edgelessIPD k n⟩

/-- **Unboundedness of `VertexCount` over $\mathrm{ITD}_k$**: for every width bound
$k \in \mathbb{N}$, the set of witness states of `vertexCountCore k` reachable across valid
$k$-instructive tree decompositions is infinite. -/
theorem infinite_reachable_vertexCountCore_witnessSets_itd (k : ℕ) :
    {s : Finset VertexCountWitness |
      ∃ τ : ITDTerm k, IsValidITD τ ∧ evalWitnesses (vertexCountCore k) τ = s}.Infinite := by
  refine (infinite_reachable_vertexCountCore_witnessSets_ipd k).mono ?_
  rintro s ⟨τ, hipd, rfl⟩
  exact ⟨τ, hipd.isValidITD, rfl⟩

/-- **Unboundedness of Canonized Global DP States for `VertexCount`**: even under any label-orbit
state canonization `canon`, the set of reachable canonized global DP states for `vertexCountCore k`
is infinite. -/
theorem infinite_reachableCanonDPState_vertexCountCore (k : ℕ)
    (canon : GlobalDPState k (fun _ : Unit => VertexCountWitness) →
      GlobalDPState k (fun _ : Unit => VertexCountWitness))
    (hcanon : ∀ s, ∃ σ : Equiv.Perm (Fin (k + 1)),
      canon s = permGlobalState (fun _ => VertexCountWitness.relabel) σ s) :
    {s : GlobalDPState k (fun _ : Unit => VertexCountWitness) |
      ReachableCanonDPState (fun _ => vertexCountCore k)
        (fun _ => VertexCountWitness.relabel) canon s}.Infinite := by
  let C : Unit → DPCore k VertexCountWitness := fun _ => vertexCountCore k
  let rel : Unit → Equiv.Perm (Fin (k + 1)) → VertexCountWitness → VertexCountWitness :=
    fun _ => VertexCountWitness.relabel
  have hstep : ∀ n : ℕ, ∃ s : GlobalDPState k (fun _ : Unit => VertexCountWitness),
      ReachableCanonDPState C rel canon s ∧ s.bag = ∅ ∧ s.witnesses () = {⟨n⟩} := by
    intro n
    induction n with
    | zero =>
        rcases hcanon (stepLeafState C) with ⟨σ, hσ⟩
        refine ⟨canon (stepLeafState C), ReachableCanonDPState.leaf, ?_, ?_⟩
        · rw [hσ]
          change (∅ : Finset (Fin (k + 1))).map σ.toEmbedding = ∅
          simp
        · rw [hσ]
          change ((C ()).clean (C ()).initializeLeaf).image (rel () σ) = {⟨0⟩}
          simp [C, rel]
    | succ n ih =>
        rcases ih with ⟨s, hs, hbag, hwit⟩
        have h0 : (0 : Fin (k + 1)) ∉ s.bag := by simp [hbag]
        have hs₁ : ReachableCanonDPState C rel canon (canon (stepIntroVState C 0 s)) :=
          ReachableCanonDPState.introV h0 hs
        rcases hcanon (stepIntroVState C 0 s) with ⟨σ₁, hσ₁⟩
        have hbag₁ : (canon (stepIntroVState C 0 s)).bag = {σ₁ 0} := by
          rw [hσ₁]
          change (insert (0 : Fin (k + 1)) s.bag).map σ₁.toEmbedding = {σ₁ 0}
          simp [hbag]
        have hwit₁ : (canon (stepIntroVState C 0 s)).witnesses () = {⟨n + 1⟩} := by
          rw [hσ₁]
          change ((C ()).clean ((s.witnesses ()).biUnion ((C ()).introV 0 s.bag))).image
            (rel () σ₁) = {⟨n + 1⟩}
          simp [hwit, C, rel]
        have hmem₁ : σ₁ 0 ∈ (canon (stepIntroVState C 0 s)).bag := by simp [hbag₁]
        have hs₂ : ReachableCanonDPState C rel canon
            (canon (stepForgetVState C (σ₁ 0) (canon (stepIntroVState C 0 s)))) :=
          ReachableCanonDPState.forgetV hmem₁ hs₁
        rcases hcanon (stepForgetVState C (σ₁ 0) (canon (stepIntroVState C 0 s))) with ⟨σ₂, hσ₂⟩
        refine ⟨canon (stepForgetVState C (σ₁ 0) (canon (stepIntroVState C 0 s))), hs₂, ?_, ?_⟩
        · rw [hσ₂]
          change ((canon (stepIntroVState C 0 s)).bag.erase (σ₁ 0)).map σ₂.toEmbedding = ∅
          simp [hbag₁]
        · rw [hσ₂]
          change ((C ()).clean (((canon (stepIntroVState C 0 s)).witnesses ()).biUnion
            ((C ()).forgetV (σ₁ 0) (canon (stepIntroVState C 0 s)).bag))).image (rel () σ₂) =
              {⟨n + 1⟩}
          simp [hwit₁, C, rel]
  have hsurj : Set.Infinite
      ((fun s : GlobalDPState k (fun _ : Unit => VertexCountWitness) => s.witnesses ()) ''
        {s | ReachableCanonDPState C rel canon s}) := by
    refine Set.infinite_of_injective_forall_mem singleton_vertexCountWitness_injective ?_
    intro n
    rcases hstep n with ⟨s, hs, _, hwit⟩
    exact ⟨s, hs, hwit⟩
  exact hsurj.of_image _

/-- **Downward-Closedness of `VertexCount` Bounds**: for every $N \in \mathbb{N}$, the premise
`evalInv (vertexCountCore k) τ ≤ (N : ℤ)` is downward-closed across subterms of valid $k$-ITDs. -/
theorem isDownwardClosedOnITD_evalInv_vertexCountCore_le (k N : ℕ) :
    IsDownwardClosedOnITD
      (fun τ : ITDTerm k => evalInv (vertexCountCore k) τ ≤ (N : ℤ)) := by
  rw [isDownwardClosedOnITD_def]
  intro sub τ hsub hval hle
  have hsub_val : IsValidITD sub := hsub.isValidITD hval
  rw [evalInv_vertexCountCore hval, Nat.cast_le] at hle
  rw [evalInv_vertexCountCore hsub_val, Nat.cast_le]
  exact isDownwardClosedOnITD_card_itdVert_le N hsub hval hle

/-- **Premise-Pruned Witness-Set Finiteness for `VertexCount`**: whenever a valid $k$-ITD $\tau$
satisfies `evalInv (vertexCountCore k) τ ≤ (N : ℤ)`, every subterm `sub` of `τ` evaluates to one
of the $N + 1$ singleton witness sets `{⟨0⟩}, {⟨1⟩}, …, {⟨N⟩}`. -/
theorem evalWitnesses_vertexCountCore_mem_bounded_of_isSubterm {k N : ℕ}
    {sub τ : ITDTerm k} (hsub : IsSubterm sub τ) (hval : IsValidITD τ)
    (hle : evalInv (vertexCountCore k) τ ≤ (N : ℤ)) :
    evalWitnesses (vertexCountCore k) sub ∈
      (Finset.range (N + 1)).image (fun m => ({⟨m⟩} : Finset VertexCountWitness)) := by
  have hsub_le : evalInv (vertexCountCore k) sub ≤ (N : ℤ) :=
    isDownwardClosedOnITD_evalInv_vertexCountCore_le k N hsub hval hle
  have hsub_val : IsValidITD sub := hsub.isValidITD hval
  rw [evalInv_vertexCountCore hsub_val, Nat.cast_le] at hsub_le
  rw [evalWitnesses_vertexCountCore hsub_val, Finset.mem_image]
  exact ⟨Fintype.card (ITDVert sub), Finset.mem_range.mpr (Nat.lt_succ_of_le hsub_le), rfl⟩

/-- The finite family of premise-bounded `VertexCount` witness states for bound $N$ has exact
cardinality $N + 1$. -/
theorem card_image_singleton_vertexCountWitness_range (N : ℕ) :
    ((Finset.range (N + 1)).image (fun m => ({⟨m⟩} : Finset VertexCountWitness))).card =
      N + 1 := by
  rw [Finset.card_image_of_injective _ singleton_vertexCountWitness_injective, Finset.card_range]

/-- Under a vertex-count bound `evalInv (vertexCountCore k) sub ≤ (N : ℤ)`, the set of global DP
states `stateOfITD (fun _ : Unit => vertexCountCore k) sub` over valid $k$-ITDs `sub` is finite. -/
theorem finite_premiseBounded_globalDPStates_vertexCountCore (k N : ℕ) :
    {s : GlobalDPState k (fun _ : Unit => VertexCountWitness) |
      ∃ sub : ITDTerm k, IsValidITD sub ∧ evalInv (vertexCountCore k) sub ≤ (N : ℤ) ∧
        stateOfITD (fun _ : Unit => vertexCountCore k) sub = s}.Finite := by
  let S : Finset (Finset (Fin (k + 1)) × Finset VertexCountWitness) :=
    Finset.univ ×ˢ
      ((Finset.range (N + 1)).image (fun m => ({⟨m⟩} : Finset VertexCountWitness)))
  let toState : Finset (Fin (k + 1)) × Finset VertexCountWitness →
      GlobalDPState k (fun _ : Unit => VertexCountWitness) :=
    fun p => { bag := p.1, witnesses := fun _ => p.2 }
  refine (S.finite_toSet.image toState).subset ?_
  rintro s ⟨sub, hval, hle, rfl⟩
  refine ⟨(activeBag sub, evalWitnesses (vertexCountCore k) sub), ?_, rfl⟩
  rw [Finset.mem_coe, Finset.mem_product]
  exact ⟨Finset.mem_univ _,
    evalWitnesses_vertexCountCore_mem_bounded_of_isSubterm (IsSubterm.refl sub) hval hle⟩

/-- Concrete premise-pruned property formula `(INV(z) <= 20) IMPLIES (1 == 1)` over a single
variable `z` bound to `VertexCount()`. -/
def vertexBound20TautologyFormula : PropFormula Unit :=
  .implies_ (.cmp .le (.inv ()) (.const 20)) (.cmp .eq (.const 1) (.const 1))

theorem vertexBound20TautologyFormula_def :
    vertexBound20TautologyFormula =
      .implies_ (.cmp .le (.inv ()) (.const 20)) (.cmp .eq (.const 1) (.const 1)) := by rfl

/-- The property formula `(INV(z) <= 20) IMPLIES (1 == 1)` with `z := VertexCount()` holds on
every instruction tree $\tau \in \mathrm{ITD}_k$. -/
theorem holdsOnITD_vertexBound20TautologyFormula (k : ℕ) (τ : ITDTerm k) :
    vertexBound20TautologyFormula.HoldsOnITD (fun _ : Unit => vertexCountCore k) τ := by
  rw [vertexBound20TautologyFormula_def, PropFormula.holdsOnITD_iff]
  simp

/-- `.leaf` is a subterm of every instruction tree `τ : ITDTerm k`. -/
theorem isSubterm_leaf {k : ℕ} (τ : ITDTerm k) : IsSubterm .leaf τ := by
  induction τ with
  | leaf => exact IsSubterm.refl .leaf
  | introVertex _ _ ih => exact Or.inr ih
  | forgetVertex _ _ ih => exact Or.inr ih
  | introEdge _ _ _ ih => exact Or.inr ih
  | join _ _ ih₁ _ => exact Or.inr (Or.inl ih₁)

/-- **Sharpness of Subgraph-Closedness for Premise Pruning**: for the non-downward-closed lower
bound premise $A(\tau) := (\mathrm{INV}(z)(\tau) \ge 1)$ (`|V(τ)| ≥ 1`), $A$ fails
`IsDownwardClosedOnITD`, a valid $k$-ITD counterexample to $A(\tau) \implies \bot$ exists
(`edgelessIPD k 1`), yet every branch contains `.leaf` where $A(\mathsf{Leaf})$ is false — so
naive premise pruning prunes all branches and loses refutational completeness. -/
theorem premise_pruning_incomplete_example (k : ℕ) :
    let A : ITDTerm k → Prop := fun τ => 1 ≤ evalInv (vertexCountCore k) τ
    ¬IsDownwardClosedOnITD A ∧
      (∃ τ : ITDTerm k, IsValidITD τ ∧ A τ ∧ ¬False) ∧
      ¬(∃ τ : ITDTerm k, IsValidITD τ ∧ (∀ sub, IsSubterm sub τ → A sub) ∧ ¬False) := by
  dsimp only
  have hleaf_zero : evalInv (vertexCountCore k) .leaf = 0 := by
    simpa using evalInv_vertexCountCore_edgelessIPD k 0
  have hedgeless_one : evalInv (vertexCountCore k) (edgelessIPD k 1) = 1 := by
    simpa using evalInv_vertexCountCore_edgelessIPD k 1
  refine ⟨?_, ⟨edgelessIPD k 1, isValidITD_edgelessIPD k 1, by omega, not_false⟩, ?_⟩
  · intro hA
    have h0 : 1 ≤ evalInv (vertexCountCore k) .leaf :=
      hA (isSubterm_leaf (edgelessIPD k 1)) (isValidITD_edgelessIPD k 1) (by omega)
    omega
  · rintro ⟨τ, _, hsub, _⟩
    have h0 := hsub .leaf (isSubterm_leaf τ)
    omega

/-! ### 3. General Colorability–Independence Inequality -/

/-- For every finite simple graph $G$ and every $c \in \mathbb{N}$, if $G$ is $c$-colorable then
$|V(G)| \le c \cdot \alpha(G)$. -/
theorem card_le_mul_indepNum_of_colorable {V : Type*} [Finite V] {G : SimpleGraph V} {c : ℕ}
    (hcol : G.Colorable c) :
    Nat.card V ≤ c * G.indepNum := by
  classical
  cases nonempty_fintype V
  rw [Nat.card_eq_fintype_card]
  rcases hcol with ⟨f⟩
  have hpart : Fintype.card V =
      ∑ col : Fin c, (Finset.univ.filter (fun v : V => f v = col)).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (fun v _ => Finset.mem_univ (f v))
  have hclass : ∀ col : Fin c,
      (Finset.univ.filter (fun v : V => f v = col)).card ≤ G.indepNum := by
    intro col
    apply SimpleGraph.IsIndepSet.card_le_indepNum
    intro u hu v hv _ hadj
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    exact f.valid hadj (hu.trans hv.symm)
  calc
    Fintype.card V = ∑ col : Fin c, (Finset.univ.filter (fun v : V => f v = col)).card := hpart
    _ ≤ ∑ _ : Fin c, G.indepNum := Finset.sum_le_sum (fun col _ => hclass col)
    _ = c * G.indepNum := by simp

/-- For every finite simple graph $G$ and positive $c > 0$, if $G$ is $c$-colorable then
$|V(G)| / c \le \alpha(G)$ in $\mathbb{R}$. -/
theorem div_le_indepNum_of_colorable {V : Type*} [Finite V] {G : SimpleGraph V} {c : ℕ}
    (hc : 0 < c) (hcol : G.Colorable c) :
    (Nat.card V : ℝ) / (c : ℝ) ≤ (G.indepNum : ℝ) := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  rw [div_le_iff₀ hc_pos]
  have hnat : (Nat.card V : ℝ) ≤ ((c * G.indepNum : ℕ) : ℝ) :=
    Nat.cast_le.mpr (card_le_mul_indepNum_of_colorable hcol)
  simpa [mul_comm] using hnat

/-- **Colorable–Independence Strict Lower Bound**: for every finite simple graph $G$ and positive
$c > 0$, if $G$ is $c$-colorable then $\alpha(G) > |V(G)| / c - 1$ in $\mathbb{R}$. -/
theorem div_sub_one_lt_indepNum_of_colorable {V : Type*} [Finite V] {G : SimpleGraph V} {c : ℕ}
    (hc : 0 < c) (hcol : G.Colorable c) :
    (G.indepNum : ℝ) > (Nat.card V : ℝ) / (c : ℝ) - 1 := by
  linarith [div_le_indepNum_of_colorable hc hcol]

/-- Specialization of `div_sub_one_lt_indepNum_of_colorable` to $5$-colorable finite graphs:
$\chi(G) \le 5 \implies \alpha(G) > |V(G)| / 5 - 1$. -/
theorem five_colorable_indepNum_gt {V : Type*} [Finite V] {G : SimpleGraph V}
    (hcol : G.Colorable 5) :
    (G.indepNum : ℝ) > (Nat.card V : ℝ) / 5 - 1 := by
  simpa using div_sub_one_lt_indepNum_of_colorable (by decide : 0 < 5) hcol

/-! ### 4. Counterexamples $C_{15}$ and $K_4$ to Degree–Independence Bounds -/

/-- The maximum degree of $C_{15}$ (`SimpleGraph.cycleGraph 15`) is `2`. -/
theorem maxDegree_cycleGraph_15 : (SimpleGraph.cycleGraph 15).maxDegree = 2 := by
  have hreg : (SimpleGraph.cycleGraph 15).IsRegularOfDegree 2 :=
    fun v => SimpleGraph.cycleGraph_degree_three_le (n := 12) (v := v)
  exact hreg.maxDegree_eq

/-- The maximum degree of $C_{15}$ satisfies $\Delta(C_{15}) \le 2$. -/
theorem maxDegree_cycleGraph_15_le : (SimpleGraph.cycleGraph 15).maxDegree ≤ 2 := by
  rw [maxDegree_cycleGraph_15]

/-- The independence number of $C_{15}$ (`SimpleGraph.cycleGraph 15`) is `7`. -/
theorem indepNum_cycleGraph_15 : (SimpleGraph.cycleGraph 15).indepNum = 7 := by
  apply le_antisymm
  · rcases (SimpleGraph.cycleGraph 15).exists_isNIndepSet_indepNum with ⟨t, ht⟩
    have hadj_succ : ∀ i : Fin 15, (SimpleGraph.cycleGraph 15).Adj i (i + 1) := by
      intro i
      rw [SimpleGraph.cycleGraph_adj (n := 13)]
      exact Or.inr (add_sub_cancel_left i 1)
    have hpair : ∀ i : Fin 15,
        (if i ∈ t then 1 else 0) + (if i + 1 ∈ t then 1 else 0) ≤ 1 := by
      intro i
      by_cases hi : i ∈ t <;> by_cases hi1 : i + 1 ∈ t
      · exfalso
        have hne : i ≠ i + 1 := by
          intro h
          have h1 : (0 : Fin 15) = 1 := by
            simpa using congrArg (fun x => x - i) h
          revert h1; decide
        exact ht.1 hi hi1 hne (hadj_succ i)
      · simp [hi, hi1]
      · simp [hi, hi1]
      · simp [hi, hi1]
    have hsum_le :
        (∑ i : Fin 15, ((if i ∈ t then 1 else 0) + (if i + 1 ∈ t then 1 else 0))) ≤
          ∑ _ : Fin 15, 1 :=
      Finset.sum_le_sum (fun i _ => hpair i)
    have hsum1 : (∑ i : Fin 15, (if i ∈ t then 1 else 0)) = t.card := by
      simp
    have hsum2 : (∑ i : Fin 15, (if i + 1 ∈ t then 1 else 0)) = t.card :=
      (Fintype.sum_equiv (Equiv.addRight (1 : Fin 15))
        (fun i => if i + 1 ∈ t then 1 else 0)
        (fun x => if x ∈ t then 1 else 0) (fun _ => rfl)).trans hsum1
    rw [Finset.sum_add_distrib, hsum1, hsum2] at hsum_le
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      at hsum_le
    rw [← ht.2]
    omega
  · let S : Finset (Fin 15) := {0, 2, 4, 6, 8, 10, 12}
    have hS_indep : (SimpleGraph.cycleGraph 15).IsIndepSet (S : Set (Fin 15)) := by
      change ∀ ⦃u : Fin 15⦄, u ∈ S → ∀ ⦃v : Fin 15⦄, v ∈ S → u ≠ v →
        ¬(SimpleGraph.cycleGraph 15).Adj u v
      decide
    have hS_card : S.card = 7 := by decide
    rw [← hS_card]
    exact hS_indep.card_le_indepNum

/-- On $C_{15}$, $2 \alpha(C_{15}) = 14 < 15 = |V(C_{15})|$. -/
theorem two_mul_indepNum_lt_card_cycleGraph_15 :
    2 * (SimpleGraph.cycleGraph 15).indepNum < Fintype.card (Fin 15) := by
  rw [indepNum_cycleGraph_15, Fintype.card_fin]
  decide

/-- Explicit 13-bag path decomposition of $C_{15}$ with bags
$X_i = \{0, i + 1, i + 2\} \subseteq \mathrm{Fin}\,15$ for $0 \le i < 13$, each of size $3$
(width $2$). -/
def cycle15PD (i : Fin 13) : Set (Fin 15) :=
  ({0, ⟨i.val + 1, by omega⟩, ⟨i.val + 2, by omega⟩} : Set (Fin 15))

theorem cycle15PD_def (i : Fin 13) :
    cycle15PD i = ({0, ⟨i.val + 1, by omega⟩, ⟨i.val + 2, by omega⟩} : Set (Fin 15)) := by rfl

@[simp, grind =]
theorem mem_cycle15PD_iff (i : Fin 13) (v : Fin 15) :
    v ∈ cycle15PD i ↔ v.val = 0 ∨ v.val = i.val + 1 ∨ v.val = i.val + 2 := by
  simp only [cycle15PD_def, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff, Fin.val_zero]

private theorem ncard_triple_le_three {α : Type*} (a b c : α) :
    ({a, b, c} : Set α).ncard ≤ 2 + 1 :=
  (Set.ncard_insert_le _ _).trans
    (Nat.add_le_add_right ((Set.ncard_insert_le _ _).trans (by simp)) 1)

private theorem cycleGraph_15_adj_cases :
    ∀ u v : Fin 15, (SimpleGraph.cycleGraph 15).Adj u v →
      (u.val = 0 ∧ v.val = 14) ∨ (u.val = 14 ∧ v.val = 0) ∨
        u.val + 1 = v.val ∨ v.val + 1 = u.val := by
  decide

/-- `cycle15PD` is a valid path decomposition of `SimpleGraph.cycleGraph 15` of width at most
`2`. -/
theorem isPathDecompositionOfWidthLe_cycle15PD :
    (SimpleGraph.cycleGraph 15).IsPathDecompositionOfWidthLe cycle15PD 2 := by
  rw [SimpleGraph.isPathDecompositionOfWidthLe_iff, SimpleGraph.isPathDecomposition_iff]
  refine ⟨⟨by omega, ?_, ?_, ?_⟩, ?_⟩
  · ext v
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, mem_cycle15PD_iff]
    by_cases hv : v.val ≤ 1
    · refine ⟨⟨0, by omega⟩, ?_⟩; dsimp; omega
    · refine ⟨⟨v.val - 2, by omega⟩, ?_⟩; dsimp; omega
  · intro u v hadj
    simp only [mem_cycle15PD_iff]
    rcases cycleGraph_15_adj_cases u v hadj with ⟨hu, hv⟩ | ⟨hu, hv⟩ | huv | hvu
    · refine ⟨⟨12, by omega⟩, ?_, ?_⟩ <;> (dsimp; omega)
    · refine ⟨⟨12, by omega⟩, ?_, ?_⟩ <;> (dsimp; omega)
    · by_cases hu0 : u.val = 0
      · refine ⟨⟨0, by omega⟩, ?_, ?_⟩ <;> (dsimp; omega)
      · refine ⟨⟨u.val - 1, by omega⟩, ?_, ?_⟩ <;> (dsimp; omega)
    · by_cases hv0 : v.val = 0
      · refine ⟨⟨0, by omega⟩, ?_, ?_⟩ <;> (dsimp; omega)
      · refine ⟨⟨v.val - 1, by omega⟩, ?_, ?_⟩ <;> (dsimp; omega)
  · intro i j l hij hjl v ⟨hvi, hvl⟩
    have hij' : i.val ≤ j.val := hij
    have hjl' : j.val ≤ l.val := hjl
    rw [mem_cycle15PD_iff] at hvi hvl ⊢
    omega
  · intro i
    rw [cycle15PD_def]
    exact ⟨Set.toFinite _, ncard_triple_le_three _ _ _⟩

/-- The pathwidth of $C_{15}$ is at most `2`. -/
theorem pathwidth_cycleGraph_15_le : (SimpleGraph.cycleGraph 15).pathwidth ≤ 2 :=
  SimpleGraph.pathwidth_le_iff.mpr ⟨13, cycle15PD, isPathDecompositionOfWidthLe_cycle15PD⟩

/-- The treewidth of $C_{15}$ is at most `2`. -/
theorem treewidth_cycleGraph_15_le : (SimpleGraph.cycleGraph 15).treewidth ≤ 2 :=
  (SimpleGraph.cycleGraph 15).treewidth_le_pathwidth.trans pathwidth_cycleGraph_15_le

/-- The treewidth of $C_{15}$ is exactly `2`. -/
theorem treewidth_cycleGraph_15 : (SimpleGraph.cycleGraph 15).treewidth = 2 := by
  apply le_antisymm treewidth_cycleGraph_15_le
  have hnot_le_one : ¬(SimpleGraph.cycleGraph 15).treewidth ≤ 1 := by
    rw [SimpleGraph.treewidth_le_one_iff_isAcyclic]
    intro hacyc
    exact hacyc (SimpleGraph.cycleGraph.cycle 12) SimpleGraph.cycleGraph.isCycle_cycle
  omega

/-- The pathwidth of $C_{15}$ is exactly `2`. -/
theorem pathwidth_cycleGraph_15 : (SimpleGraph.cycleGraph 15).pathwidth = 2 :=
  le_antisymm pathwidth_cycleGraph_15_le
    (treewidth_cycleGraph_15 ▸ (SimpleGraph.cycleGraph 15).treewidth_le_pathwidth)

/-- Existence of a valid width-$2$ instructive path decomposition $\tau \in \mathrm{IPD}_2$
evaluating to a graph isomorphic to $C_{15}$. -/
theorem exists_isValidIPD_cycleGraph_15 :
    ∃ τ : ITDTerm 2, IsValidIPD τ ∧ Nonempty (itdGraph τ ≃g SimpleGraph.cycleGraph 15) :=
  pathwidth_le_iff_exists_isValidIPD.mp pathwidth_cycleGraph_15_le

/-- **Counterexample $C_{15}$**: the 15-vertex cycle $C_{15}$ has $15$ vertices, treewidth `2`,
pathwidth `2`, maximum degree $\Delta(C_{15}) = 2 \le 2$, and independence number
$\alpha(C_{15}) = 7$, refuting the implication $\Delta(G) \le 2 \implies 2\alpha(G) \ge |V(G)|$ on
graphs of pathwidth at most `2`. -/
theorem cycleGraph_15_counterexample :
    Fintype.card (Fin 15) = 15 ∧
      (SimpleGraph.cycleGraph 15).treewidth = 2 ∧
      (SimpleGraph.cycleGraph 15).pathwidth = 2 ∧
      (SimpleGraph.cycleGraph 15).maxDegree ≤ 2 ∧
      (SimpleGraph.cycleGraph 15).indepNum = 7 ∧
      ¬(2 * (SimpleGraph.cycleGraph 15).indepNum ≥ Fintype.card (Fin 15)) :=
  ⟨Fintype.card_fin 15, treewidth_cycleGraph_15, pathwidth_cycleGraph_15,
    maxDegree_cycleGraph_15_le, indepNum_cycleGraph_15,
    not_le.mpr two_mul_indepNum_lt_card_cycleGraph_15⟩

/-- The maximum degree of $K_4$ (`SimpleGraph.completeGraph (Fin 4)`) is `3`. -/
theorem maxDegree_completeGraph_fin_4 :
    (SimpleGraph.completeGraph (Fin 4)).maxDegree = 3 := by
  simp

/-- The independence number of $K_4$ (`SimpleGraph.completeGraph (Fin 4)`) is `1`. -/
theorem indepNum_completeGraph_fin_4 :
    (SimpleGraph.completeGraph (Fin 4)).indepNum = 1 := by
  apply le_antisymm
  · rcases (SimpleGraph.completeGraph (Fin 4)).exists_isNIndepSet_indepNum with ⟨t, ht⟩
    rw [← ht.2, Finset.card_le_one]
    intro u hu v hv
    by_contra hne
    exact ht.1 hu hv hne hne
  · let S : Finset (Fin 4) := {0}
    have hS_indep : (SimpleGraph.completeGraph (Fin 4)).IsIndepSet (S : Set (Fin 4)) := by
      simp [S]
    have hS_card : S.card = 1 := rfl
    rw [← hS_card]
    exact hS_indep.card_le_indepNum

/-- On $K_4$, $2 \alpha(K_4) = 2 < 4 = |V(K_4)|$. -/
theorem two_mul_indepNum_lt_card_completeGraph_fin_4 :
    2 * (SimpleGraph.completeGraph (Fin 4)).indepNum < Fintype.card (Fin 4) := by
  rw [indepNum_completeGraph_fin_4, Fintype.card_fin]
  decide

/-- The treewidth of $K_4$ (`SimpleGraph.completeGraph (Fin 4)`) is `3`. -/
theorem treewidth_completeGraph_fin_4 :
    (SimpleGraph.completeGraph (Fin 4)).treewidth = 3 :=
  SimpleGraph.treewidth_completeGraph_fin 4

/-- The pathwidth of $K_4$ (`SimpleGraph.completeGraph (Fin 4)`) is `3`. -/
theorem pathwidth_completeGraph_fin_4 :
    (SimpleGraph.completeGraph (Fin 4)).pathwidth = 3 :=
  SimpleGraph.pathwidth_completeGraph_fin 4

/-- Existence of a valid width-$3$ instructive path decomposition $\tau \in \mathrm{IPD}_3$
evaluating to a graph isomorphic to $K_4$. -/
theorem exists_isValidIPD_completeGraph_fin_4 :
    ∃ τ : ITDTerm 3,
      IsValidIPD τ ∧ Nonempty (itdGraph τ ≃g SimpleGraph.completeGraph (Fin 4)) :=
  pathwidth_le_iff_exists_isValidIPD.mp (le_of_eq pathwidth_completeGraph_fin_4)

/-- **Counterexample $K_4$**: the 4-vertex clique $K_4$ has $4$ vertices, treewidth `3`, pathwidth
`3`, maximum degree $\Delta(K_4) = 3$, and independence number $\alpha(K_4) = 1$, refuting the
implication $\Delta(G) = 3 \implies 2\alpha(G) \ge |V(G)|$ on graphs of pathwidth at most `3`. -/
theorem completeGraph_fin_4_counterexample :
    Fintype.card (Fin 4) = 4 ∧
      (SimpleGraph.completeGraph (Fin 4)).treewidth = 3 ∧
      (SimpleGraph.completeGraph (Fin 4)).pathwidth = 3 ∧
      (SimpleGraph.completeGraph (Fin 4)).maxDegree = 3 ∧
      (SimpleGraph.completeGraph (Fin 4)).indepNum = 1 ∧
      ¬(2 * (SimpleGraph.completeGraph (Fin 4)).indepNum ≥ Fintype.card (Fin 4)) :=
  ⟨Fintype.card_fin 4, treewidth_completeGraph_fin_4, pathwidth_completeGraph_fin_4,
    maxDegree_completeGraph_fin_4, indepNum_completeGraph_fin_4,
    not_le.mpr two_mul_indepNum_lt_card_completeGraph_fin_4⟩

/-! ### 5. Multi-Core Compositional Property Specifications -/

/-- Witness-type family for the two-core specification binding `false` to `ChromaticWitness k` and
`true` to `IndependentSetWitness k`. -/
@[expose] def ThreeColorIndepWitness (k : ℕ) : Bool → Type
  | false => ChromaticWitness k
  | true => IndependentSetWitness k

instance instDecidableEqThreeColorIndepWitness (k : ℕ) :
    (b : Bool) → DecidableEq (ThreeColorIndepWitness k b)
  | false => inferInstanceAs (DecidableEq (ChromaticWitness k))
  | true => inferInstanceAs (DecidableEq (IndependentSetWitness k))

/-- Dependent DP-core assignment `false ↦ ChromaticNumber_AtMost(3)`,
`true ↦ IndependenceNumber()`. -/
def threeColorIndepCores (k : ℕ) : (b : Bool) → DPCore k (ThreeColorIndepWitness k b)
  | false => chromaticNumberAtMostCore k 3
  | true => independenceNumberCore k

/-- Compositional property formula `x AND (INV(y) >= 2)` over `Bool`. -/
def threeColorableAndIndepAtLeastTwoFormula : PropFormula Bool :=
  .and_ (.var false) (.cmp .ge (.inv true) (.const 2))

theorem threeColorableAndIndepAtLeastTwoFormula_def :
    threeColorableAndIndepAtLeastTwoFormula =
      .and_ (.var false) (.cmp .ge (.inv true) (.const 2)) := by rfl

/-- On every valid $k$-ITD `τ`, the formula `x AND (INV(y) >= 2)` holds if and only if `itdGraph τ`
is $3$-colorable and has independence number at least `2`. -/
theorem holdsOnITD_threeColorableAndIndepAtLeastTwoFormula_iff {k : ℕ} {τ : ITDTerm k}
    (hτ : IsValidITD τ) :
    threeColorableAndIndepAtLeastTwoFormula.HoldsOnITD (threeColorIndepCores k) τ ↔
      (itdGraph τ).Colorable 3 ∧ 2 ≤ (itdGraph τ).indepNum := by
  rw [threeColorableAndIndepAtLeastTwoFormula_def, PropFormula.holdsOnITD_iff]
  simp only [PropFormula.holds_and_iff, PropFormula.holds_var_iff, PropFormula.holds_cmp_iff,
    CmpOp.eval_ge, NumExpr.eval_inv, NumExpr.eval_const, ge_iff_le]
  change acceptsBool (chromaticNumberAtMostCore k 3) τ = true ∧
      (2 : ℝ) ≤ (evalInv (independenceNumberCore k) τ : ℝ) ↔ _
  rw [acceptsBool_eq_true_iff, accepts_chromaticNumberAtMostCore_iff hτ,
    evalInv_independenceNumberCore_eq_indepNum hτ, Int.cast_natCast]
  exact and_congr_right' ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩

/-- Concrete satisfaction of `x AND (INV(y) >= 2)` on `diamondIPD`. -/
theorem holdsOnITD_threeColorableAndIndepAtLeastTwoFormula_diamondIPD :
    threeColorableAndIndepAtLeastTwoFormula.HoldsOnITD (threeColorIndepCores 2) diamondIPD := by
  rw [holdsOnITD_threeColorableAndIndepAtLeastTwoFormula_iff isValidITD_diamondIPD]
  refine ⟨(accepts_chromaticNumberAtMostCore_iff isValidITD_diamondIPD).mp
      accepts_diamondIPD_three, ?_⟩
  have h := evalInv_independenceNumberCore_diamondIPD
  rw [evalInv_independenceNumberCore_eq_indepNum isValidITD_diamondIPD] at h
  omega

/-- Two-core Boolean assignment `false ↦ ChromaticNumber_AtMost(3)`,
`true ↦ ChromaticNumber_AtMost(4)`. -/
def fourNotThreeCores (k : ℕ) : Bool → DPCore k (ChromaticWitness k)
  | false => chromaticNumberAtMostCore k 3
  | true => chromaticNumberAtMostCore k 4

/-- Boolean property formula `(NOT x) AND y` testing $4$-colorability without $3$-colorability. -/
def fourNotThreeColorableFormula : PropFormula Bool :=
  .and_ (.not_ (.var false)) (.var true)

theorem fourNotThreeColorableFormula_def :
    fourNotThreeColorableFormula = .and_ (.not_ (.var false)) (.var true) := by rfl

/-- On every valid $k$-ITD `τ`, `(NOT x) AND y` holds if and only if `itdGraph τ` is $4$-colorable
and not $3$-colorable. -/
theorem holdsOnITD_fourNotThreeColorableFormula_iff {k : ℕ} {τ : ITDTerm k}
    (hτ : IsValidITD τ) :
    fourNotThreeColorableFormula.HoldsOnITD (fourNotThreeCores k) τ ↔
      ¬(itdGraph τ).Colorable 3 ∧ (itdGraph τ).Colorable 4 := by
  rw [fourNotThreeColorableFormula_def, PropFormula.holdsOnITD_iff]
  simp only [PropFormula.holds_and_iff, PropFormula.holds_not_iff, PropFormula.holds_var_iff]
  change ¬acceptsBool (chromaticNumberAtMostCore k 3) τ = true ∧
      acceptsBool (chromaticNumberAtMostCore k 4) τ = true ↔ _
  rw [acceptsBool_eq_true_iff, acceptsBool_eq_true_iff,
    accepts_chromaticNumberAtMostCore_iff hτ, accepts_chromaticNumberAtMostCore_iff hτ]

/-- Dependent witness-type family combining a Boolean decision core (`ChromaticNumber_AtMost`), a
maximization core (`IndependenceNumber`), and an invariant core (`VertexCount`). -/
@[expose] def ColorableIndepWitness (k : ℕ) : Fin 3 → Type
  | ⟨0, _⟩ => ChromaticWitness k
  | ⟨1, _⟩ => IndependentSetWitness k
  | ⟨2, _⟩ => VertexCountWitness

instance instDecidableEqColorableIndepWitness (k : ℕ) :
    (i : Fin 3) → DecidableEq (ColorableIndepWitness k i)
  | ⟨0, _⟩ => inferInstanceAs (DecidableEq (ChromaticWitness k))
  | ⟨1, _⟩ => inferInstanceAs (DecidableEq (IndependentSetWitness k))
  | ⟨2, _⟩ => inferInstanceAs (DecidableEq VertexCountWitness)

/-- Dependent three-core assignment `0 ↦ ChromaticNumber_AtMost(c)`, `1 ↦ IndependenceNumber()`,
`2 ↦ VertexCount()`. -/
def colorableIndepCores (k c : ℕ) : (i : Fin 3) → DPCore k (ColorableIndepWitness k i)
  | ⟨0, _⟩ => chromaticNumberAtMostCore k c
  | ⟨1, _⟩ => independenceNumberCore k
  | ⟨2, _⟩ => vertexCountCore k

/-- Numerical bound expression `(INV(z) / c) - 1` (`z := 2`) over three DP-core variables. -/
def colorableIndepBoundExpr (c : ℕ) : NumExpr (Fin 3) :=
  .sub (.div (.inv 2) (.const (c : ℝ))) (.const 1)

/-- For every positive color count `0 < c`, `(INV(z) / c) - 1` is domain-valid (`WellDefined`)
under all variable and invariant environments (never dividing by zero). -/
theorem wellDefined_colorableIndepBoundExpr {c : ℕ} (hc : 0 < c)
    (acceptEnv : Fin 3 → Bool) (invEnv : Fin 3 → ℝ) :
    (colorableIndepBoundExpr c).WellDefined acceptEnv invEnv := by
  exact ⟨⟨trivial, trivial, Nat.cast_ne_zero.mpr hc.ne'⟩, trivial⟩

/-- Three-core compositional property formula `x IMPLIES (INV(y) > (((INV(z)/c) - 1)))`. -/
def colorableIndepBoundFormula (c : ℕ) : PropFormula (Fin 3) :=
  .implies_ (.var 0) (.cmp .gt (.inv 1) (colorableIndepBoundExpr c))

theorem colorableIndepBoundFormula_def (c : ℕ) :
    colorableIndepBoundFormula c =
      .implies_ (.var 0) (.cmp .gt (.inv 1) (colorableIndepBoundExpr c)) := by rfl

/-- **Universal Satisfaction of the Three-Core Colorability–Independence Formula**: for every width
$k \in \mathbb{N}$, positive color bound $c > 0$, and valid $k$-ITD $\tau$, the heterogeneous
three-core formula `x IMPLIES (INV(y) > (((INV(z)/c) - 1)))` evaluates to true on $\tau$. -/
theorem holdsOnITD_colorableIndepBoundFormula {k c : ℕ} (hc : 0 < c) {τ : ITDTerm k}
    (hτ : IsValidITD τ) :
    (colorableIndepBoundFormula c).HoldsOnITD (colorableIndepCores k c) τ := by
  rw [colorableIndepBoundFormula_def, PropFormula.holdsOnITD_iff]
  simp only [PropFormula.holds_implies_iff, PropFormula.holds_var_iff, PropFormula.holds_cmp_iff,
    CmpOp.eval_gt, colorableIndepBoundExpr, NumExpr.eval_sub, NumExpr.eval_div, NumExpr.eval_inv,
    NumExpr.eval_const]
  intro hacc
  have hcol : (itdGraph τ).Colorable c := by
    have hacc' : acceptsBool (chromaticNumberAtMostCore k c) τ = true := hacc
    exact (accepts_chromaticNumberAtMostCore_iff hτ).mp ((acceptsBool_eq_true_iff _ _).mp hacc')
  have h1 : (evalInv (colorableIndepCores k c 1) τ : ℝ) = ((itdGraph τ).indepNum : ℝ) := by
    change (evalInv (independenceNumberCore k) τ : ℝ) = _
    rw [evalInv_independenceNumberCore_eq_indepNum hτ, Int.cast_natCast]
  have h2 : (evalInv (colorableIndepCores k c 2) τ : ℝ) = (Nat.card (ITDVert τ) : ℝ) := by
    change (evalInv (vertexCountCore k) τ : ℝ) = _
    rw [evalInv_vertexCountCore hτ, Nat.card_eq_fintype_card, Int.cast_natCast]
  rw [h1, h2]
  exact div_sub_one_lt_indepNum_of_colorable hc hcol

/-- Specialization to $c = 5$: the three-core formula
`x IMPLIES (INV(y) > (((INV(z)/5) - 1)))` holds on every valid $k$-ITD $\tau$. -/
theorem holdsOnITD_fiveColorableIndepBoundFormula {k : ℕ} {τ : ITDTerm k} (hτ : IsValidITD τ) :
    (colorableIndepBoundFormula 5).HoldsOnITD (colorableIndepCores k 5) τ :=
  holdsOnITD_colorableIndepBoundFormula (by decide : 0 < 5) hτ

end Papers.arxiv_2605_09732

end
