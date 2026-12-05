module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Brandhuber, Graham R. Brown,
   Sebastien MacDonald, Paolo Pichini, Gabriele Travaglini, Pablo Vives Matasan, "The classical
   limit of the Magnus expansion", arXiv:2609.40291 (v1), https://arxiv.org/abs/2609.40291.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Extension.LinearExtension
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2609_40291.KinematicsAndLowPoint
public import Papers.arxiv_2609_40291.TreeIncidenceUnimodularity

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Multigraph Orientations, Acyclic Graph Posets, and Linear Extensions

This module formalizes undirected and oriented multigraphs, directed acyclic graph posets, linear
extensions, proper-time region decompositions, and symmetric-group orientation partitions from
Sections 3.3 and 5.0–5.1 of `arXiv:2609.40291v1`, proved under standard Lean axioms:

- `UndirectedMultigraph` (including `edgeCount`, `toSimpleGraph`, `edgeReducedGraph`) and
  `OrientedMultigraph` (`IsPureOrientation`, `IsOrientationOf`, `flipCount`, `IsAcyclic`,
  `isAcyclic_of_simpleGraph_isAcyclic`).
- Oriented worldline energy-conservation identity `wqft_energy_exponent_oriented_eq`.
- Causal partial order `GraphPoset` with its `PartialOrder` instance and 1-to-1 bridge from
  `linearExtensionFinset` to `Equiv.IsLinearExtension` and `Order.linearExtensionCount`.
- Proper-time region indicators `orderedRegion` and `graphRegion`, linear-extension region
  decomposition `graphRegion_eq_sum_orderedRegion`, disjoint symmetric-group partition
  `biUnion_linearExtensionFinset_eq_univ` across `orientationsOf G`, and worked examples on stars
  and chains (`threeStarOut`, `fourStarOut`, `fourStarOneFlip`, `directedChain`).

## Main declarations

- `Papers.«arxiv-2609.40291».UndirectedMultigraph`,
  `Papers.«arxiv-2609.40291».OrientedMultigraph`,
  `Papers.«arxiv-2609.40291».OrientedMultigraph.isAcyclic_of_simpleGraph_isAcyclic`,
  `Papers.«arxiv-2609.40291».wqft_energy_exponent_oriented_eq`.
- `Papers.«arxiv-2609.40291».GraphPoset`,
  `Papers.«arxiv-2609.40291».isGraphLinearExtension`,
  `Papers.«arxiv-2609.40291».linearExtensionFinset`,
  `Papers.«arxiv-2609.40291».isGraphLinearExtension_iff_isLinearExtension`,
  `Papers.«arxiv-2609.40291».card_linearExtensionFinset_eq_linearExtensionCount`,
  `Papers.«arxiv-2609.40291».linearExtensionFinset_nonempty`,
  `Papers.«arxiv-2609.40291».linearExtensionFinset_eq_empty_iff_not_isAcyclic`.
- `Papers.«arxiv-2609.40291».orderedRegion`, `Papers.«arxiv-2609.40291».graphRegion`,
  `Papers.«arxiv-2609.40291».graphRegion_eq_sum_orderedRegion`,
  `Papers.«arxiv-2609.40291».orientationsOf`,
  `Papers.«arxiv-2609.40291».disjoint_linearExtensionFinset`,
  `Papers.«arxiv-2609.40291».biUnion_linearExtensionFinset_eq_univ`,
  `Papers.«arxiv-2609.40291».sum_card_linearExtensionFinset`.
- `Papers.«arxiv-2609.40291».threeStarOut`, `Papers.«arxiv-2609.40291».fourStarOut`,
  `Papers.«arxiv-2609.40291».fourStarOneFlip`, `Papers.«arxiv-2609.40291».directedChain`.

## Source correspondence

- `arXiv:2609.40291v1`, Section `sec:generalcancellationviashuffles` and Section 5
  (`eq:RProperTimeRegion`, `eq:linear-extension-polynomial`, `eq:four-star-linear-extensions`,
  `eq:four-star-one-flip-linear-extensions`, `eq:tree-region-linear-extensions`,
  `eq:ThetaGLinearExtensions`, `eq:linear-extension-blocks-disjoint`,
  `eq:orientation-partition`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_40291

open scoped BigOperators

/-! ### Undirected and oriented multigraphs, acyclicity, and graph posets -/

/-- Loopless undirected multigraph on `n` vertices `Fin n`, specified by symmetric edge
multiplicities `mult i j`. -/
@[ext]
structure UndirectedMultigraph (n : ℕ) where
  /-- Edge multiplicity `a_{ij}` between vertices `i` and `j`. -/
  mult : Fin n → Fin n → ℕ
  /-- Symmetry `a_{ij} = a_{ji}` of undirected edge multiplicities. -/
  symm : ∀ i j, mult i j = mult j i
  /-- Absence of self-loops (`a_{ii} = 0`). -/
  loopless : ∀ i, mult i i = 0

instance instDecidableEqUndirectedMultigraph {n : ℕ} : DecidableEq (UndirectedMultigraph n) :=
  fun G₁ G₂ ↦ decidable_of_iff (G₁.mult = G₂.mult) UndirectedMultigraph.ext_iff.symm

namespace UndirectedMultigraph

/-- Total number of undirected edges `∑_{i < j} a_{ij}` in `G`, counted with multiplicity. -/
def edgeCount {n : ℕ} (G : UndirectedMultigraph n) : ℕ :=
  ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), G.mult i j

/-- Unfolding characterization of `UndirectedMultigraph.edgeCount`. -/
lemma edgeCount_def {n : ℕ} (G : UndirectedMultigraph n) :
    G.edgeCount = ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), G.mult i j := by
  rfl

/-- Underlying support `SimpleGraph (Fin n)` of an undirected multigraph `G`, with `i` and `j`
adjacent iff `0 < G.mult i j`. -/
def toSimpleGraph {n : ℕ} (G : UndirectedMultigraph n) : SimpleGraph (Fin n) where
  Adj i j := 0 < G.mult i j
  symm := ⟨fun _ _ h ↦ by rwa [G.symm]⟩
  loopless := ⟨fun i ↦ by simp [G.loopless]⟩

/-- Unfolding characterization of `UndirectedMultigraph.toSimpleGraph`. -/
lemma toSimpleGraph_def {n : ℕ} (G : UndirectedMultigraph n) :
    G.toSimpleGraph =
      { Adj := fun i j ↦ 0 < G.mult i j
        symm := ⟨fun _ _ h ↦ by rwa [G.symm]⟩
        loopless := ⟨fun i ↦ by simp [G.loopless]⟩ } := by
  rfl

/-- Adjacency in `G.toSimpleGraph` holds iff `0 < G.mult i j`. -/
@[simp]
lemma toSimpleGraph_adj {n : ℕ} (G : UndirectedMultigraph n) (i j : Fin n) :
    G.toSimpleGraph.Adj i j ↔ 0 < G.mult i j := by
  rfl

/-- Parity-reduced simple graph of an undirected multigraph `G`, with `i` and `j` adjacent iff
`Odd (G.mult i j)` (removing pairs of repeated banana edges modulo `2`). -/
def edgeReducedGraph {n : ℕ} (G : UndirectedMultigraph n) : SimpleGraph (Fin n) where
  Adj i j := Odd (G.mult i j)
  symm := ⟨fun _ _ h ↦ by rwa [G.symm]⟩
  loopless := ⟨fun i ↦ by simp [G.loopless]⟩

/-- Unfolding characterization of `UndirectedMultigraph.edgeReducedGraph`. -/
lemma edgeReducedGraph_def {n : ℕ} (G : UndirectedMultigraph n) :
    G.edgeReducedGraph =
      { Adj := fun i j ↦ Odd (G.mult i j)
        symm := ⟨fun _ _ h ↦ by rwa [G.symm]⟩
        loopless := ⟨fun i ↦ by simp [G.loopless]⟩ } := by
  rfl

/-- Adjacency in `G.edgeReducedGraph` holds iff `Odd (G.mult i j)`. -/
@[simp]
lemma edgeReducedGraph_adj {n : ℕ} (G : UndirectedMultigraph n) (i j : Fin n) :
    G.edgeReducedGraph.Adj i j ↔ Odd (G.mult i j) := by
  rfl

end UndirectedMultigraph

/-- Loopless directed multigraph on `n` vertices `Fin n`, specified by directed edge multiplicities
`dirMult i j` from `i` to `j`. -/
@[ext]
structure OrientedMultigraph (n : ℕ) where
  /-- Directed edge multiplicity from `i` to `j`. -/
  dirMult : Fin n → Fin n → ℕ
  /-- Absence of directed self-loops (`dirMult i i = 0`). -/
  loopless : ∀ i, dirMult i i = 0

instance instDecidableEqOrientedMultigraph {n : ℕ} : DecidableEq (OrientedMultigraph n) :=
  fun g₁ g₂ ↦ decidable_of_iff (g₁.dirMult = g₂.dirMult) OrientedMultigraph.ext_iff.symm

namespace OrientedMultigraph

/-- An oriented multigraph `g` is a pure orientation if no unordered pair `{i, j}` carries arrows
in both directions (`dirMult i j = 0 ∨ dirMult j i = 0`). -/
def IsPureOrientation {n : ℕ} (g : OrientedMultigraph n) : Prop :=
  ∀ i j, g.dirMult i j = 0 ∨ g.dirMult j i = 0

/-- Unfolding characterization of `OrientedMultigraph.IsPureOrientation`. -/
lemma isPureOrientation_def {n : ℕ} (g : OrientedMultigraph n) :
    g.IsPureOrientation = ∀ i j, g.dirMult i j = 0 ∨ g.dirMult j i = 0 := by
  rfl

/-- Characterization of `OrientedMultigraph.IsPureOrientation`. -/
@[simp]
lemma isPureOrientation_iff {n : ℕ} (g : OrientedMultigraph n) :
    g.IsPureOrientation ↔ ∀ i j, g.dirMult i j = 0 ∨ g.dirMult j i = 0 := by
  rfl

/-- Underlying undirected multigraph of `g`, summing opposite directed multiplicities
`g.dirMult i j + g.dirMult j i`. -/
def underlying {n : ℕ} (g : OrientedMultigraph n) : UndirectedMultigraph n where
  mult i j := g.dirMult i j + g.dirMult j i
  symm i j := Nat.add_comm _ _
  loopless i := by simp [g.loopless]

/-- Unfolding characterization of `OrientedMultigraph.underlying`. -/
lemma underlying_def {n : ℕ} (g : OrientedMultigraph n) :
    g.underlying =
      { mult := fun i j ↦ g.dirMult i j + g.dirMult j i
        symm := fun _ _ ↦ Nat.add_comm _ _
        loopless := fun i ↦ by simp [g.loopless] } := by
  rfl

/-- Multiplicity of `(i, j)` in `g.underlying` is `g.dirMult i j + g.dirMult j i`. -/
@[simp]
lemma underlying_mult {n : ℕ} (g : OrientedMultigraph n) (i j : Fin n) :
    g.underlying.mult i j = g.dirMult i j + g.dirMult j i := by
  rfl

/-- Directed arc relation `i → j` (`0 < g.dirMult i j`) of an oriented multigraph `g`. -/
def hasArc {n : ℕ} (g : OrientedMultigraph n) (i j : Fin n) : Prop :=
  0 < g.dirMult i j

/-- Unfolding characterization of `OrientedMultigraph.hasArc`. -/
lemma hasArc_def {n : ℕ} (g : OrientedMultigraph n) (i j : Fin n) :
    g.hasArc i j = (0 < g.dirMult i j) := by
  rfl

/-- Characterization of `OrientedMultigraph.hasArc`. -/
@[simp]
lemma hasArc_iff {n : ℕ} (g : OrientedMultigraph n) (i j : Fin n) :
    g.hasArc i j ↔ 0 < g.dirMult i j := by
  rfl

instance instDecidableRelHasArc {n : ℕ} (g : OrientedMultigraph n) : DecidableRel g.hasArc :=
  fun i j ↦ decidable_of_iff (0 < g.dirMult i j) (hasArc_iff g i j).symm

/-- No vertex in a loopless oriented multigraph has a directed self-arc. -/
lemma not_hasArc_self {n : ℕ} (g : OrientedMultigraph n) (i : Fin n) : ¬ g.hasArc i i := by
  simp [hasArc_iff, g.loopless]

/-- `g` is a pure orientation of the undirected multigraph `G` if `g.underlying = G` and all
parallel edges between any pair `{i, j}` share a single causal direction. -/
def IsOrientationOf {n : ℕ} (g : OrientedMultigraph n) (G : UndirectedMultigraph n) : Prop :=
  g.underlying = G ∧ g.IsPureOrientation

/-- Unfolding characterization of `OrientedMultigraph.IsOrientationOf`. -/
lemma isOrientationOf_def {n : ℕ} (g : OrientedMultigraph n) (G : UndirectedMultigraph n) :
    g.IsOrientationOf G = (g.underlying = G ∧ g.IsPureOrientation) := by
  rfl

/-- Characterization of `OrientedMultigraph.IsOrientationOf`. -/
@[simp]
lemma isOrientationOf_iff {n : ℕ} (g : OrientedMultigraph n) (G : UndirectedMultigraph n) :
    g.IsOrientationOf G ↔
      g.underlying = G ∧ ∀ i j, g.dirMult i j = 0 ∨ g.dirMult j i = 0 := by
  rfl

/-- Multiplicity-weighted arrow-flip count `s(g₀, g)` between two orientations `g₀` and `g`,
counting the number of arrows in `g` whose direction opposes `g₀`. -/
def flipCount {n : ℕ} (g₀ g : OrientedMultigraph n) : ℕ :=
  ∑ i : Fin n, ∑ j : Fin n, if 0 < g₀.dirMult i j then g.dirMult j i else 0

/-- Unfolding characterization of `OrientedMultigraph.flipCount`. -/
lemma flipCount_def {n : ℕ} (g₀ g : OrientedMultigraph n) :
    flipCount g₀ g =
      ∑ i : Fin n, ∑ j : Fin n, if 0 < g₀.dirMult i j then g.dirMult j i else 0 := by
  rfl

/-- A pure orientation has zero flips relative to itself. -/
lemma flipCount_self {n : ℕ} {g : OrientedMultigraph n} (hg : g.IsPureOrientation) :
    flipCount g g = 0 := by
  rw [flipCount_def]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  rcases hg i j with h | h <;> simp [h]

/-- Symmetry of `flipCount` between any two pure orientations of the same undirected multigraph. -/
lemma flipCount_comm {n : ℕ} {G : UndirectedMultigraph n} {g₀ g : OrientedMultigraph n}
    (hg₀ : g₀.IsOrientationOf G) (hg : g.IsOrientationOf G) :
    flipCount g₀ g = flipCount g g₀ := by
  rw [flipCount_def, flipCount_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hu₀ : g₀.dirMult i j + g₀.dirMult j i = G.mult i j := by
    rw [← underlying_mult, hg₀.1]
  have hu : g.dirMult i j + g.dirMult j i = G.mult i j := by
    rw [← underlying_mult, hg.1]
  rcases hg₀.2 i j with h0a | h0b <;> rcases hg.2 i j with ha | hb <;>
    split_ifs <;> omega

/-- Directed acyclicity of `g`: no vertex `i` has a nonempty directed walk back to itself. -/
def IsAcyclic {n : ℕ} (g : OrientedMultigraph n) : Prop :=
  ∀ i, ¬ Relation.TransGen g.hasArc i i

/-- Unfolding characterization of `OrientedMultigraph.IsAcyclic`. -/
lemma isAcyclic_def {n : ℕ} (g : OrientedMultigraph n) :
    g.IsAcyclic = ∀ i, ¬ Relation.TransGen g.hasArc i i := by
  rfl

/-- Characterization of `OrientedMultigraph.IsAcyclic`. -/
@[simp]
lemma isAcyclic_iff {n : ℕ} (g : OrientedMultigraph n) :
    g.IsAcyclic ↔ ∀ i, ¬ Relation.TransGen g.hasArc i i := by
  rfl

/-- Boolean check for the existence of a directed walk of `(k + 1)` arcs from `i` to `j` in `g`. -/
def arcWalkSteps {n : ℕ} (g : OrientedMultigraph n) : ℕ → Fin n → Fin n → Bool
  | 0, i, j => decide (g.hasArc i j)
  | k + 1, i, j => decide (∃ m : Fin n, arcWalkSteps g k i m = true ∧ g.hasArc m j)

private lemma transGen_of_arcWalkSteps {n : ℕ} (g : OrientedMultigraph n) :
    ∀ {k : ℕ} {i j : Fin n}, arcWalkSteps g k i j = true → Relation.TransGen g.hasArc i j
  | 0, _, _, h => Relation.TransGen.single (of_decide_eq_true h)
  | _ + 1, _, _, h => by
    obtain ⟨m, hm1, hm2⟩ := of_decide_eq_true h
    exact (transGen_of_arcWalkSteps g hm1).tail hm2

private lemma exists_walkVec_of_transGen {n : ℕ} {g : OrientedMultigraph n} {i j : Fin n}
    (h : Relation.TransGen g.hasArc i j) :
    ∃ (k : ℕ) (v : Fin (k + 2) → Fin n),
      v 0 = i ∧ v (Fin.last (k + 1)) = j ∧
        ∀ t : Fin (k + 1), g.hasArc (v t.castSucc) (v t.succ) := by
  induction h with
  | @single b hij =>
    refine ⟨0, ![i, b], rfl, by simp, fun t ↦ ?_⟩
    fin_cases t
    exact hij
  | @tail b c _ hbc ih =>
    obtain ⟨k, v, hv0, hvl, hstep⟩ := ih
    refine ⟨k + 1, Fin.snoc v c, ?_, ?_, fun t ↦ ?_⟩
    · simpa [Fin.snoc] using hv0
    · simp [Fin.snoc]
    · refine Fin.lastCases ?_ (fun s ↦ ?_) t
      · simp only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, hvl]
        exact hbc
      · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hstep s

private lemma exists_short_walkVec {n : ℕ} (g : OrientedMultigraph n) :
    ∀ (k : ℕ) (v : Fin (k + 2) → Fin n),
      (∀ t : Fin (k + 1), g.hasArc (v t.castSucc) (v t.succ)) →
      ∃ (m : ℕ) (_ : m < n) (w : Fin (m + 2) → Fin n),
        w 0 = v 0 ∧ w (Fin.last (m + 1)) = v (Fin.last (k + 1)) ∧
          ∀ t : Fin (m + 1), g.hasArc (w t.castSucc) (w t.succ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro v hstep
    by_cases hkn : k < n
    · exact ⟨k, hkn, v, rfl, rfl, hstep⟩
    · have hnotinj : ¬ Function.Injective (fun x : Fin (k + 1) ↦ v x.castSucc) := by
        intro hinj
        have hcard := Fintype.card_le_of_injective _ hinj
        simp only [Fintype.card_fin] at hcard
        omega
      simp only [Function.Injective, not_forall] at hnotinj
      obtain ⟨x, y, hxy_eq, hxy_ne⟩ := hnotinj
      wlog hlt : x < y generalizing x y
      · exact this y x hxy_eq.symm (Ne.symm hxy_ne)
          (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hxy_ne))
      have hx_lt := x.isLt
      have hy_lt := y.isLt
      have hxy_vlt : (x : ℕ) < (y : ℕ) := hlt
      let d : ℕ := (y : ℕ) - (x : ℕ)
      have hd_pos : 0 < d := by omega
      let m : ℕ := k - d
      have hm_lt : m < k := by omega
      have hmd : m + d = k := by omega
      let w : Fin (m + 2) → Fin n := fun s ↦
        if (s : ℕ) ≤ (x : ℕ) then v ⟨(s : ℕ), by omega⟩
        else v ⟨(s : ℕ) + d, by omega⟩
      refine ih m hm_lt w (fun t ↦ ?_) |>.imp fun m' hm' ↦ ?_
      · have ht_lt := t.isLt
        dsimp only [w]
        by_cases ht1 : (t : ℕ) < (x : ℕ)
        · have h1 : ((t.castSucc : Fin (m + 2)) : ℕ) ≤ (x : ℕ) := by simp; omega
          have h2 : ((t.succ : Fin (m + 2)) : ℕ) ≤ (x : ℕ) := by simp; omega
          simp only [h1, h2, ite_true]
          exact hstep ⟨(t : ℕ), by omega⟩
        · by_cases ht2 : (t : ℕ) = (x : ℕ)
          · have h1 : ((t.castSucc : Fin (m + 2)) : ℕ) ≤ (x : ℕ) := by simp; omega
            have h2 : ¬ (((t.succ : Fin (m + 2)) : ℕ) ≤ (x : ℕ)) := by simp; omega
            simp only [h1, h2, ite_true, ite_false]
            have hx_eq : (⟨((t.castSucc : Fin (m + 2)) : ℕ), by omega⟩ : Fin (k + 2)) =
                x.castSucc := Fin.ext (by simp [ht2])
            have hy_eq : (⟨((t.succ : Fin (m + 2)) : ℕ) + d, by omega⟩ : Fin (k + 2)) =
                y.succ := Fin.ext (by simp [ht2, d]; omega)
            rw [hx_eq, hxy_eq, hy_eq]
            exact hstep y
          · have h1 : ¬ (((t.castSucc : Fin (m + 2)) : ℕ) ≤ (x : ℕ)) := by simp; omega
            have h2 : ¬ (((t.succ : Fin (m + 2)) : ℕ) ≤ (x : ℕ)) := by simp; omega
            simp only [h1, h2, ite_false]
            convert hstep ⟨(t : ℕ) + d, by omega⟩ using 2 <;> ext <;> simp; omega
      · obtain ⟨hm'n, u, hu0, hul, hustep⟩ := hm'
        refine ⟨hm'n, u, hu0.trans ?_, hul.trans ?_, hustep⟩
        · simp [w]
        · have hnot : ¬ (m + 1 ≤ (x : ℕ)) := by omega
          simp only [w, Fin.val_last, hnot, ite_false]
          congr 1; ext; simp; omega

private lemma arcWalkSteps_of_walkVec {n : ℕ} (g : OrientedMultigraph n) :
    ∀ (m : ℕ) (w : Fin (m + 2) → Fin n),
      (∀ t : Fin (m + 1), g.hasArc (w t.castSucc) (w t.succ)) →
      arcWalkSteps g m (w 0) (w (Fin.last (m + 1))) = true
  | 0, w, hstep => decide_eq_true (hstep 0)
  | m + 1, w, hstep => by
    let w' : Fin (m + 2) → Fin n := fun s ↦ w s.castSucc
    have hw' : arcWalkSteps g m (w' 0) (w' (Fin.last (m + 1))) = true :=
      arcWalkSteps_of_walkVec g m w' fun t ↦ hstep t.castSucc
    exact decide_eq_true ⟨w (Fin.last (m + 1)).castSucc, hw', hstep (Fin.last (m + 1))⟩

/-- Bounded-length characterization of nonempty directed walks `Relation.TransGen g.hasArc i j`. -/
lemma transGen_hasArc_iff_arcWalkSteps {n : ℕ} (g : OrientedMultigraph n) (i j : Fin n) :
    Relation.TransGen g.hasArc i j ↔ ∃ k ∈ Finset.range n, arcWalkSteps g k i j = true := by
  constructor
  · intro h
    obtain ⟨k, v, rfl, rfl, hstep⟩ := exists_walkVec_of_transGen h
    obtain ⟨m, hmn, w, hw0, hwl, hwstep⟩ := exists_short_walkVec g k v hstep
    exact ⟨m, Finset.mem_range.mpr hmn, hw0 ▸ hwl ▸ arcWalkSteps_of_walkVec g m w hwstep⟩
  · rintro ⟨k, _, hk⟩
    exact transGen_of_arcWalkSteps g hk

instance instDecidableRelTransGenHasArc {n : ℕ} (g : OrientedMultigraph n) :
    DecidableRel (Relation.TransGen g.hasArc) :=
  fun i j ↦ decidable_of_iff _ (transGen_hasArc_iff_arcWalkSteps g i j).symm

instance instDecidableRelReflTransGenHasArc {n : ℕ} (g : OrientedMultigraph n) :
    DecidableRel (Relation.ReflTransGen g.hasArc) :=
  fun i j ↦ decidable_of_iff (j = i ∨ Relation.TransGen g.hasArc i j)
    Relation.reflTransGen_iff_eq_or_transGen.symm

instance instDecidableIsAcyclic {n : ℕ} (g : OrientedMultigraph n) : Decidable g.IsAcyclic :=
  decidable_of_iff (∀ i : Fin n, ¬ Relation.TransGen g.hasArc i i) (isAcyclic_iff g).symm

/-- Every pure orientation of an undirected multigraph whose underlying simple graph is acyclic
(in particular, any tree or forest) is automatically a directed acyclic multigraph. -/
theorem isAcyclic_of_simpleGraph_isAcyclic {n : ℕ} {g : OrientedMultigraph n}
    (hpure : g.IsPureOrientation) (hG : g.underlying.toSimpleGraph.IsAcyclic) :
    g.IsAcyclic := by
  have hwalk : ∀ {u w : Fin n}, Relation.TransGen g.hasArc u w →
      ∃ p : g.underlying.toSimpleGraph.Walk u w,
        ¬ p.Nil ∧ List.IsChain (· ≠ ·) p.edges ∧ g.hasArc u (p.getVert 1) := by
    intro u w h
    induction h using Relation.TransGen.head_induction_on with
    | @single a h_aw =>
      have hadj : g.underlying.toSimpleGraph.Adj a w := by
        simp only [UndirectedMultigraph.toSimpleGraph_adj, underlying_mult]
        exact Nat.add_pos_left (hasArc_iff g a w |>.mp h_aw) _
      exact ⟨.cons hadj .nil, SimpleGraph.Walk.not_nil_cons, by simp, h_aw⟩
    | @head a b h_ab _ ih_bw =>
      obtain ⟨p, hp_ne, hchain, hfirst⟩ := ih_bw
      have hadj : g.underlying.toSimpleGraph.Adj a b := by
        simp only [UndirectedMultigraph.toSimpleGraph_adj, underlying_mult]
        exact Nat.add_pos_left (hasArc_iff g a b |>.mp h_ab) _
      refine ⟨.cons hadj p, SimpleGraph.Walk.not_nil_cons, ?_, by simpa using h_ab⟩
      cases p with
      | nil => exact (hp_ne .nil).elim
      | @cons _ c _ hadj_bc q =>
        simp only [SimpleGraph.Walk.edges_cons, List.isChain_cons_cons]
        refine ⟨?_, hchain⟩
        intro heq
        simp only [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_zero] at hfirst
        have hac : a = c := by
          rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact absurd h1 hadj.ne
          · exact h1
        subst hac
        rcases hpure a b with h0 | h0
        · exact absurd h_ab (by simp [hasArc_iff, h0])
        · exact absurd hfirst (by simp [hasArc_iff, h0])
  rw [isAcyclic_iff]
  intro i hcycle
  obtain ⟨p, hp_ne, hchain, _⟩ := hwalk hcycle
  have hpath : p.IsPath := (hG.isPath_iff_isChain p).mpr hchain
  cases p with
  | nil => exact hp_ne .nil
  | cons _ q => exact (List.nodup_cons.mp hpath.support_nodup).1 q.end_mem_support

/-- Any pure orientation `g` of an undirected multigraph `G` with acyclic support graph is
directed acyclic. -/
theorem IsOrientationOf.isAcyclic {n : ℕ} {g : OrientedMultigraph n} {G : UndirectedMultigraph n}
    (hg : g.IsOrientationOf G) (hG : G.toSimpleGraph.IsAcyclic) :
    g.IsAcyclic :=
  isAcyclic_of_simpleGraph_isAcyclic hg.2 (hg.1.symm ▸ hG)

end OrientedMultigraph

/-- **WQFT Energy-Conservation Exponent Identity** (general reference-orientation form): for any
oriented multigraph `g₀` assigning a single directed edge to every pair supporting a nonzero edge
energy `ω i j ≠ 0`, `-2 m ∑_{i, j} dirMult(i, j) (τ_i - τ_j) ω_{ij} = ∑_i τ_i D_i`. -/
theorem wqft_energy_exponent_oriented_eq {n : ℕ} (K : HEFTKinematics n) (v : Fin 4 → ℝ)
    (hpBar : K.pBar = K.m • v) (ω : Fin n → Fin n → ℝ)
    (h_anti : ∀ i j, ω i j = -ω j i)
    (h_cons : ∀ i, ∑ j, ω j i = minkDot (K.q i) v)
    (g₀ : OrientedMultigraph n)
    (hg₀ : ∀ i j, ω i j ≠ 0 → g₀.dirMult i j + g₀.dirMult j i = 1) (τ : Fin n → ℝ) :
    -2 * K.m * (∑ i : Fin n, ∑ j : Fin n, (g₀.dirMult i j : ℝ) * (τ i - τ j) * ω i j) =
      ∑ i : Fin n, τ i * K.kinInvD i := by
  suffices hsum :
      (∑ i : Fin n, ∑ j : Fin n, (g₀.dirMult i j : ℝ) * (τ i - τ j) * ω i j) =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), (τ i - τ j) * ω i j by
    rw [hsum]
    exact wqft_energy_exponent_eq K v hpBar ω h_anti h_cons τ
  have hsplit :
      (∑ i : Fin n, ∑ j : Fin n, (g₀.dirMult i j : ℝ) * (τ i - τ j) * ω i j) =
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
          (g₀.dirMult i j : ℝ) * (τ i - τ j) * ω i j) +
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· < i),
          (g₀.dirMult i j : ℝ) * (τ i - τ j) * ω i j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (i < ·)]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (¬ i < ·)) (fun j ↦ j < i)]
    have h1 : (Finset.univ.filter (¬ i < ·)).filter (fun j ↦ j < i) =
        Finset.univ.filter (fun j ↦ j < i) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨not_lt.mpr h.le, h⟩⟩
    have h2 : ∑ j ∈ (Finset.univ.filter (¬ i < ·)).filter (fun j ↦ ¬ j < i),
        (g₀.dirMult i j : ℝ) * (τ i - τ j) * ω i j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
      have hij : i = j := le_antisymm hj.2 hj.1
      simp [hij, g₀.loopless]
    rw [h1, h2, add_zero]
  have hswap :
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· < i),
        (g₀.dirMult i j : ℝ) * (τ i - τ j) * ω i j) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
        (g₀.dirMult j i : ℝ) * (τ i - τ j) * ω i j := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs
    · rw [h_anti j i]; ring
    · rfl
  rw [hsplit, hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hω : ω i j = 0
  · simp [hω]
  · have hcast : (g₀.dirMult i j : ℝ) + (g₀.dirMult j i : ℝ) = 1 := by
      exact_mod_cast hg₀ i j hω
    calc
      (g₀.dirMult i j : ℝ) * (τ i - τ j) * ω i j + (g₀.dirMult j i : ℝ) * (τ i - τ j) * ω i j
        = ((g₀.dirMult i j : ℝ) + (g₀.dirMult j i : ℝ)) * (τ i - τ j) * ω i j := by ring
      _ = (τ i - τ j) * ω i j := by rw [hcast, one_mul]

/-- Causal partial order type copy on `Fin n` induced by the reflexive-transitive closure of the
directed arcs of an acyclic oriented multigraph `g`. -/
@[ext]
structure GraphPoset {n : ℕ} (g : OrientedMultigraph n) (_hg : g.IsAcyclic) where
  /-- Underlying vertex in `Fin n`. -/
  vertex : Fin n

/-- Canonical bijection `Fin n ≃ GraphPoset g hg` wrapping vertex indices into the causal poset. -/
def toGraphPoset {n : ℕ} (g : OrientedMultigraph n) (hg : g.IsAcyclic) :
    Fin n ≃ GraphPoset g hg where
  toFun := GraphPoset.mk
  invFun := GraphPoset.vertex
  left_inv _ := rfl
  right_inv _ := rfl

/-- Unfolding characterization of `toGraphPoset`. -/
lemma toGraphPoset_def {n : ℕ} (g : OrientedMultigraph n) (hg : g.IsAcyclic) :
    toGraphPoset g hg = ⟨GraphPoset.mk, GraphPoset.vertex, fun _ ↦ rfl, fun _ ↦ rfl⟩ := by
  rfl

@[simp]
lemma toGraphPoset_vertex {n : ℕ} (g : OrientedMultigraph n) (hg : g.IsAcyclic) (i : Fin n) :
    (toGraphPoset g hg i).vertex = i := by
  rfl

@[simp]
lemma toGraphPoset_symm_apply {n : ℕ} (g : OrientedMultigraph n) (hg : g.IsAcyclic)
    (x : GraphPoset g hg) :
    (toGraphPoset g hg).symm x = x.vertex := by
  rfl

instance instDecidableEqGraphPoset {n : ℕ} (g : OrientedMultigraph n) (hg : g.IsAcyclic) :
    DecidableEq (GraphPoset g hg) :=
  (toGraphPoset g hg).symm.decidableEq

instance instFintypeGraphPoset {n : ℕ} (g : OrientedMultigraph n) (hg : g.IsAcyclic) :
    Fintype (GraphPoset g hg) :=
  Fintype.ofEquiv (Fin n) (toGraphPoset g hg)

@[simp]
lemma card_graphPoset {n : ℕ} (g : OrientedMultigraph n) (hg : g.IsAcyclic) :
    Fintype.card (GraphPoset g hg) = n := by
  rw [Fintype.card_congr (toGraphPoset g hg).symm, Fintype.card_fin]

instance instPartialOrderGraphPoset {n : ℕ} (g : OrientedMultigraph n) (hg : g.IsAcyclic) :
    PartialOrder (GraphPoset g hg) where
  le x y := Relation.ReflTransGen g.hasArc x.vertex y.vertex
  lt x y := Relation.TransGen g.hasArc x.vertex y.vertex
  le_refl _ := Relation.ReflTransGen.refl
  le_trans _ _ _ := Relation.ReflTransGen.trans
  le_antisymm x y hxy hyx := by
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hxy with heq | hlt
    · exact GraphPoset.ext heq.symm
    · rcases Relation.reflTransGen_iff_eq_or_transGen.mp hyx with heq | hgt
      · exact GraphPoset.ext heq
      · exact (hg x.vertex (hlt.trans hgt)).elim
  lt_iff_le_not_ge x y := by
    constructor
    · intro hlt
      refine ⟨hlt.to_reflTransGen, fun hyx ↦ ?_⟩
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp hyx with heq | hgt
      · exact hg x.vertex (heq ▸ hlt)
      · exact hg x.vertex (hlt.trans hgt)
    · rintro ⟨hxy, hnot⟩
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp hxy with heq | hlt
      · exact (hnot (heq ▸ Relation.ReflTransGen.refl)).elim
      · exact hlt

@[simp]
lemma graphPoset_le_iff {n : ℕ} {g : OrientedMultigraph n} {hg : g.IsAcyclic}
    (x y : GraphPoset g hg) :
    x ≤ y ↔ Relation.ReflTransGen g.hasArc x.vertex y.vertex := by
  rfl

@[simp]
lemma graphPoset_lt_iff {n : ℕ} {g : OrientedMultigraph n} {hg : g.IsAcyclic}
    (x y : GraphPoset g hg) :
    x < y ↔ Relation.TransGen g.hasArc x.vertex y.vertex := by
  rfl

instance instDecidableLEGraphPoset {n : ℕ} (g : OrientedMultigraph n) (hg : g.IsAcyclic) :
    DecidableLE (GraphPoset g hg) :=
  fun x y ↦ OrientedMultigraph.instDecidableRelReflTransGenHasArc g x.vertex y.vertex

/-! ### Linear extensions of oriented multigraphs -/

/-- A permutation `ρ : Equiv.Perm (Fin n)` (viewed as the word `ρ(0) ⋯ ρ(n-1)`) is a linear
extension of an oriented multigraph `g` if every arc `i → j` in `g` places `i` before `j` in `ρ`
(`ρ⁻¹ i < ρ⁻¹ j`). -/
def isGraphLinearExtension {n : ℕ} (g : OrientedMultigraph n) (ρ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j, g.hasArc i j → ρ⁻¹ i < ρ⁻¹ j

/-- Unfolding characterization of `isGraphLinearExtension`. -/
lemma isGraphLinearExtension_def {n : ℕ} (g : OrientedMultigraph n) (ρ : Equiv.Perm (Fin n)) :
    isGraphLinearExtension g ρ = ∀ i j, g.hasArc i j → ρ⁻¹ i < ρ⁻¹ j := by
  rfl

/-- Characterization of `isGraphLinearExtension`. -/
@[simp]
lemma isGraphLinearExtension_iff {n : ℕ} (g : OrientedMultigraph n) (ρ : Equiv.Perm (Fin n)) :
    isGraphLinearExtension g ρ ↔ ∀ i j, g.hasArc i j → ρ⁻¹ i < ρ⁻¹ j := by
  rfl

instance instDecidablePredIsGraphLinearExtension {n : ℕ} (g : OrientedMultigraph n) :
    DecidablePred (isGraphLinearExtension g) :=
  fun ρ ↦
    decidable_of_iff (∀ i j, g.hasArc i j → ρ⁻¹ i < ρ⁻¹ j) (isGraphLinearExtension_iff g ρ).symm

/-- Finite set `LE(g)` of all permutations `ρ ∈ S_n` that are linear extensions of `g`. -/
def linearExtensionFinset {n : ℕ} (g : OrientedMultigraph n) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (isGraphLinearExtension g)

/-- Unfolding characterization of `linearExtensionFinset`. -/
lemma linearExtensionFinset_def {n : ℕ} (g : OrientedMultigraph n) :
    linearExtensionFinset g = Finset.univ.filter (isGraphLinearExtension g) := by
  rfl

/-- Membership characterization for `linearExtensionFinset`. -/
@[simp]
lemma mem_linearExtensionFinset {n : ℕ} (g : OrientedMultigraph n) (ρ : Equiv.Perm (Fin n)) :
    ρ ∈ linearExtensionFinset g ↔ isGraphLinearExtension g ρ := by
  simp [linearExtensionFinset_def]

private lemma lt_inv_of_transGen {n : ℕ} {g : OrientedMultigraph n} {ρ : Equiv.Perm (Fin n)}
    (hρ : isGraphLinearExtension g ρ) {i j : Fin n} (hij : Relation.TransGen g.hasArc i j) :
    ρ⁻¹ i < ρ⁻¹ j := by
  induction hij with
  | single h => exact hρ _ _ h
  | tail _ h ih => exact lt_trans ih (hρ _ _ h)

/-- One-to-one bridge between `isGraphLinearExtension g ρ` and `Equiv.IsLinearExtension` on
`GraphPoset g hg`. -/
theorem isGraphLinearExtension_iff_isLinearExtension {n : ℕ} {g : OrientedMultigraph n}
    (hg : g.IsAcyclic) (ρ : Equiv.Perm (Fin n)) :
    isGraphLinearExtension g ρ ↔ (ρ.trans (toGraphPoset g hg)).IsLinearExtension := by
  rw [Equiv.isLinearExtension_iff_strictMono_symm]
  constructor
  · intro hρ x y hxy
    simp only [Equiv.symm_trans_apply, toGraphPoset_symm_apply]
    exact lt_inv_of_transGen hρ hxy
  · intro hmono i j hij
    have hlt : toGraphPoset g hg i < toGraphPoset g hg j := Relation.TransGen.single hij
    simpa using hmono hlt

/-- For any acyclic oriented multigraph `g`, `(linearExtensionFinset g).card` equals the poset
linear extension count `Order.linearExtensionCount (GraphPoset g hg)`. -/
theorem card_linearExtensionFinset_eq_linearExtensionCount {n : ℕ} {g : OrientedMultigraph n}
    (hg : g.IsAcyclic) :
    (linearExtensionFinset g).card = Order.linearExtensionCount (GraphPoset g hg) := by
  rw [Order.linearExtensionCount_eq_card (GraphPoset g hg)]
  let hcard := card_graphPoset g hg
  let eFin : Fin (Fintype.card (GraphPoset g hg)) ≃o Fin n := Fin.castOrderIso hcard
  let φ : {ρ : Equiv.Perm (Fin n) // ρ ∈ linearExtensionFinset g} ≃
      {e : Fin (Fintype.card (GraphPoset g hg)) ≃ GraphPoset g hg // e.IsLinearExtension} :=
    { toFun := fun ⟨ρ, hρ⟩ ↦
        ⟨eFin.toEquiv.trans (ρ.trans (toGraphPoset g hg)), by
          have h1 := (isGraphLinearExtension_iff_isLinearExtension hg ρ).mp
            ((mem_linearExtensionFinset g ρ).mp hρ)
          rw [Equiv.isLinearExtension_iff_strictMono_symm] at h1 ⊢
          intro x y hxy
          exact eFin.symm.strictMono (h1 hxy)⟩
      invFun := fun ⟨e, he⟩ ↦
        ⟨eFin.symm.toEquiv.trans (e.trans (toGraphPoset g hg).symm), by
          rw [mem_linearExtensionFinset, isGraphLinearExtension_iff_isLinearExtension hg]
          have he' : (eFin.symm.toEquiv.trans (e.trans (toGraphPoset g hg).symm)).trans
              (toGraphPoset g hg) = eFin.symm.toEquiv.trans e := by
            ext k; simp
          rw [he', Equiv.isLinearExtension_iff_strictMono_symm]
          rw [Equiv.isLinearExtension_iff_strictMono_symm] at he
          intro x y hxy
          exact eFin.strictMono (he hxy)⟩
      left_inv := fun ⟨ρ, _⟩ ↦ by
        ext k; simp
      right_inv := fun ⟨e, _⟩ ↦ by
        ext k; simp }
  rw [← Fintype.card_coe (linearExtensionFinset g)]
  exact Fintype.card_congr φ

/-- Every acyclic oriented multigraph has a strictly positive number of linear extensions. -/
theorem card_linearExtensionFinset_pos {n : ℕ} {g : OrientedMultigraph n} (hg : g.IsAcyclic) :
    0 < (linearExtensionFinset g).card := by
  rw [card_linearExtensionFinset_eq_linearExtensionCount hg]
  exact Order.linearExtensionCount_pos (GraphPoset g hg)

/-- Every acyclic oriented multigraph admits at least one linear extension. -/
theorem linearExtensionFinset_nonempty {n : ℕ} {g : OrientedMultigraph n} (hg : g.IsAcyclic) :
    (linearExtensionFinset g).Nonempty :=
  Finset.card_pos.mp (card_linearExtensionFinset_pos hg)

/-- An oriented multigraph has no linear extensions if and only if it contains a directed cycle. -/
theorem linearExtensionFinset_eq_empty_iff_not_isAcyclic {n : ℕ} (g : OrientedMultigraph n) :
    linearExtensionFinset g = ∅ ↔ ¬ g.IsAcyclic := by
  constructor
  · intro hemp hg
    exact (linearExtensionFinset_nonempty hg).ne_empty hemp
  · intro hnot
    rw [Finset.eq_empty_iff_forall_notMem]
    intro ρ hρ
    apply hnot
    rw [OrientedMultigraph.isAcyclic_iff]
    intro i hcycle
    exact lt_irrefl (ρ⁻¹ i)
      (lt_inv_of_transGen ((mem_linearExtensionFinset g ρ).mp hρ) hcycle)

/-! ### Proper-time regions and linear-extension decomposition -/

/-- Totally ordered proper-time region indicator `R_ρ(τ) = ∏_{j < n - 1} θ(τ_{ρ(j+1)} - τ_{ρ(j)})`
associated with a permutation `ρ ∈ S_n`. -/
noncomputable def orderedRegion {n : ℕ} (ρ : Equiv.Perm (Fin n)) (τ : Fin n → ℝ) : ℝ :=
  ∏ j : Fin (n - 1),
    heaviside (τ (ρ ⟨(j : ℕ) + 1, by omega⟩) - τ (ρ ⟨(j : ℕ), by omega⟩))

/-- Unfolding characterization of `orderedRegion`. -/
lemma orderedRegion_def {n : ℕ} (ρ : Equiv.Perm (Fin n)) (τ : Fin n → ℝ) :
    orderedRegion ρ τ =
      ∏ j : Fin (n - 1),
        heaviside (τ (ρ ⟨(j : ℕ) + 1, by omega⟩) - τ (ρ ⟨(j : ℕ), by omega⟩)) := by
  rfl

/-- Proper-time causal region indicator `Θ_g(τ) = ∏_{i, j} θ(τ_j - τ_i)^{dirMult(i, j)}`
associated with an oriented multigraph `g`. -/
noncomputable def graphRegion {n : ℕ} (g : OrientedMultigraph n) (τ : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, ∏ j : Fin n, heaviside (τ j - τ i) ^ g.dirMult i j

/-- Unfolding characterization of `graphRegion`. -/
lemma graphRegion_def {n : ℕ} (g : OrientedMultigraph n) (τ : Fin n → ℝ) :
    graphRegion g τ = ∏ i : Fin n, ∏ j : Fin n, heaviside (τ j - τ i) ^ g.dirMult i j := by
  rfl

private lemma strictMono_fin_iff_adj {n : ℕ} (f : Fin n → ℝ) :
    StrictMono f ↔ ∀ j : Fin (n - 1), f ⟨(j : ℕ), by omega⟩ < f ⟨(j : ℕ) + 1, by omega⟩ := by
  constructor
  · intro hf j
    exact hf (by rw [Fin.lt_def]; dsimp; omega)
  · intro hadj a b hab
    have hstep : ∀ d : ℕ, ∀ x : ℕ, (hx : x + d + 1 < n) →
        f ⟨x, by omega⟩ < f ⟨x + d + 1, hx⟩ := by
      intro d
      induction d with
      | zero =>
        intro x hx
        exact hadj ⟨x, by omega⟩
      | succ d ih =>
        intro x hx
        exact lt_trans (ih x (by omega)) (hadj ⟨x + d + 1, by omega⟩)
    have hlt : (a : ℕ) < (b : ℕ) := hab
    have heq : (b : ℕ) = (a : ℕ) + ((b : ℕ) - (a : ℕ) - 1) + 1 := by omega
    convert hstep ((b : ℕ) - (a : ℕ) - 1) (a : ℕ) (by omega) using 2
    ext; exact heq

/-- `orderedRegion ρ τ` equals `1` if `StrictMono (τ ∘ ρ)` and `0` otherwise. -/
theorem orderedRegion_eq_ite {n : ℕ} (ρ : Equiv.Perm (Fin n)) (τ : Fin n → ℝ) :
    orderedRegion ρ τ = if StrictMono (τ ∘ ρ) then 1 else 0 := by
  classical
  rw [orderedRegion_def]
  split_ifs with h
  · rw [strictMono_fin_iff_adj] at h
    refine Finset.prod_eq_one fun j _ ↦ ?_
    exact heaviside_of_pos (sub_pos.mpr (h j))
  · rw [strictMono_fin_iff_adj] at h
    push Not at h
    obtain ⟨j, hj⟩ := h
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    exact heaviside_of_nonpos (sub_nonpos.mpr hj)

/-- `graphRegion g τ` equals `1` if `τ` respects every directed arc of `g` (`τ_i < τ_j` whenever
`i → j`) and `0` otherwise. -/
theorem graphRegion_eq_ite {n : ℕ} (g : OrientedMultigraph n) (τ : Fin n → ℝ) :
    graphRegion g τ = if (∀ i j, g.hasArc i j → τ i < τ j) then 1 else 0 := by
  classical
  rw [graphRegion_def]
  split_ifs with h
  · refine Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun j _ ↦ ?_
    by_cases hij : g.dirMult i j = 0
    · simp [hij]
    · have harc : g.hasArc i j := (OrientedMultigraph.hasArc_iff g i j).mpr (Nat.pos_of_ne_zero hij)
      rw [heaviside_of_pos (sub_pos.mpr (h i j harc)), one_pow]
  · push Not at h
    obtain ⟨i, j, harc, hij⟩ := h
    have hpos : 0 < g.dirMult i j := (OrientedMultigraph.hasArc_iff g i j).mp harc
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rw [heaviside_of_nonpos (sub_nonpos.mpr hij), zero_pow (Nat.ne_of_gt hpos)]

/-- **Proper-Time Region Linear-Extension Decomposition**: on pairwise distinct proper times
`τ : Fin n → ℝ`, the graph causal region `Θ_g(τ)` decomposes as the sum of totally ordered regions
`∑_{f ∈ LE(g)} R_f(τ)`. -/
theorem graphRegion_eq_sum_orderedRegion {n : ℕ} (g : OrientedMultigraph n) {τ : Fin n → ℝ}
    (hτ : Pairwise (fun i j ↦ τ i ≠ τ j)) :
    graphRegion g τ = ∑ f ∈ linearExtensionFinset g, orderedRegion f τ := by
  classical
  have hinj : Function.Injective τ := fun i j hij ↦ by
    by_contra hne
    exact hτ hne hij
  let ρ₀ : Equiv.Perm (Fin n) := Tuple.sort τ
  have hmono₀ : StrictMono (τ ∘ ρ₀) :=
    (Tuple.monotone_sort τ).strictMono_of_injective (hinj.comp ρ₀.injective)
  have huniq : ∀ ρ : Equiv.Perm (Fin n), StrictMono (τ ∘ ρ) ↔ ρ = ρ₀ := by
    intro ρ
    refine ⟨fun hmono ↦ ?_, fun h ↦ h ▸ hmono₀⟩
    have hrel : StrictMono (ρ₀⁻¹ * ρ : Equiv.Perm (Fin n)) := by
      intro a b hab
      exact hmono₀.lt_iff_lt.mp (by simpa using hmono hab)
    let iso : Fin n ≃o Fin n :=
      hrel.orderIsoOfSurjective _ (ρ₀⁻¹ * ρ : Equiv.Perm (Fin n)).surjective
    have hiso : iso = OrderIso.refl (Fin n) := Subsingleton.elim _ _
    have hmul : ρ₀⁻¹ * ρ = 1 :=
      Equiv.ext fun k ↦ congr_arg (fun f : Fin n ≃o Fin n ↦ f k) hiso
    exact (inv_mul_eq_one.mp hmul).symm
  have hmem : ρ₀ ∈ linearExtensionFinset g ↔ ∀ i j, g.hasArc i j → τ i < τ j := by
    rw [mem_linearExtensionFinset, isGraphLinearExtension_iff]
    refine forall₂_congr fun i j ↦ imp_congr_right fun _ ↦ ?_
    rw [← hmono₀.lt_iff_lt]
    simp [Function.comp_apply]
  simp_rw [orderedRegion_eq_ite, huniq, graphRegion_eq_ite, ← hmem]
  split_ifs with hρ₀
  · symm
    rw [Finset.sum_eq_single ρ₀]
    · simp
    · intro f _ hf; simp [hf]
    · intro h; exact (h hρ₀).elim
  · symm
    refine Finset.sum_eq_zero fun f hf ↦ ?_
    have hne : f ≠ ρ₀ := fun heq ↦ hρ₀ (heq ▸ hf)
    simp [hne]

/-! ### Pure orientations and disjoint decomposition of `S_n` -/

/-- Upper-triangular support pairs `(i, j)` (`i < j` with `0 < G.mult i j`) of an undirected
multigraph `G`. -/
def upperEdgeFinset {n : ℕ} (G : UndirectedMultigraph n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ p.1 < p.2 ∧ 0 < G.mult p.1 p.2

/-- Unfolding characterization of `upperEdgeFinset`. -/
lemma upperEdgeFinset_def {n : ℕ} (G : UndirectedMultigraph n) :
    upperEdgeFinset G = Finset.univ.filter fun p ↦ p.1 < p.2 ∧ 0 < G.mult p.1 p.2 := by
  rfl

/-- Membership characterization for `upperEdgeFinset`. -/
@[simp]
lemma mem_upperEdgeFinset {n : ℕ} (G : UndirectedMultigraph n) (p : Fin n × Fin n) :
    p ∈ upperEdgeFinset G ↔ p.1 < p.2 ∧ 0 < G.mult p.1 p.2 := by
  simp [upperEdgeFinset_def]

/-- Pure orientation of `G` determined by orienting pairs in `S` from `i` to `j` (`i < j`) and
pairs outside `S` from `j` to `i`. -/
def orientationFromSubset {n : ℕ} (G : UndirectedMultigraph n)
    (S : Finset (Fin n × Fin n)) : OrientedMultigraph n where
  dirMult i j :=
    if i < j then (if (i, j) ∈ S then G.mult i j else 0)
    else if j < i then (if (j, i) ∈ S then 0 else G.mult i j)
    else 0
  loopless i := by simp

/-- Unfolding characterization of `orientationFromSubset`. -/
lemma orientationFromSubset_def {n : ℕ} (G : UndirectedMultigraph n)
    (S : Finset (Fin n × Fin n)) :
    orientationFromSubset G S =
      { dirMult := fun i j ↦
          if i < j then (if (i, j) ∈ S then G.mult i j else 0)
          else if j < i then (if (j, i) ∈ S then 0 else G.mult i j)
          else 0
        loopless := fun i ↦ by simp } := by
  rfl

/-- Directed multiplicity of `orientationFromSubset G S`. -/
@[simp]
lemma orientationFromSubset_dirMult {n : ℕ} (G : UndirectedMultigraph n)
    (S : Finset (Fin n × Fin n)) (i j : Fin n) :
    (orientationFromSubset G S).dirMult i j =
      if i < j then (if (i, j) ∈ S then G.mult i j else 0)
      else if j < i then (if (j, i) ∈ S then 0 else G.mult i j)
      else 0 := by
  rfl

private lemma isOrientationOf_orientationFromSubset {n : ℕ} (G : UndirectedMultigraph n)
    (S : Finset (Fin n × Fin n)) :
    (orientationFromSubset G S).IsOrientationOf G := by
  refine ⟨?_, fun i j ↦ ?_⟩
  · ext i j
    have hsymm := G.symm i j
    simp only [OrientedMultigraph.underlying_mult, orientationFromSubset_dirMult]
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hnot : ¬ j < i := not_lt.mpr hij.le
      simp only [hij, ite_true, hnot, ite_false]
      split_ifs <;> omega
    · simp [G.loopless]
    · have hnot : ¬ i < j := not_lt.mpr hji.le
      simp only [hnot, ite_false, hji, ite_true]
      split_ifs <;> omega
  · simp only [orientationFromSubset_dirMult]
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hnot : ¬ j < i := not_lt.mpr hij.le
      simp only [hij, ite_true, hnot, ite_false]
      split_ifs <;> simp
    · simp
    · have hnot : ¬ i < j := not_lt.mpr hji.le
      simp only [hnot, ite_false, hji, ite_true]
      split_ifs <;> simp

/-- Finite set `A(G)` of all `2^{|supp(G)|}` pure orientations of an undirected multigraph `G`,
constructed explicitly by orienting each upper-triangular edge pair `(i, j)` (`i < j`,
`0 < G.mult i j`). -/
def orientationsOf {n : ℕ} (G : UndirectedMultigraph n) : Finset (OrientedMultigraph n) :=
  (upperEdgeFinset G).powerset.image (orientationFromSubset G)

/-- Unfolding characterization of `orientationsOf`. -/
lemma orientationsOf_def {n : ℕ} (G : UndirectedMultigraph n) :
    orientationsOf G = (upperEdgeFinset G).powerset.image (orientationFromSubset G) := by
  rfl

/-- An oriented multigraph `g` belongs to `orientationsOf G` if and only if
`g.IsOrientationOf G`. -/
@[simp]
theorem mem_orientationsOf_iff {n : ℕ} {G : UndirectedMultigraph n} {g : OrientedMultigraph n} :
    g ∈ orientationsOf G ↔ g.IsOrientationOf G := by
  rw [orientationsOf_def, Finset.mem_image]
  constructor
  · rintro ⟨S, _, rfl⟩
    exact isOrientationOf_orientationFromSubset G S
  · intro hg
    refine ⟨(upperEdgeFinset G).filter (fun p ↦ 0 < g.dirMult p.1 p.2),
      Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
    ext i j
    have hu : g.dirMult i j + g.dirMult j i = G.mult i j := by
      rw [← OrientedMultigraph.underlying_mult, hg.1]
    have hsymm := G.symm j i
    simp only [orientationFromSubset_dirMult, Finset.mem_filter, mem_upperEdgeFinset]
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hnot : ¬ j < i := not_lt.mpr hij.le
      simp only [hij, ite_true, true_and]
      split_ifs <;> rcases hg.2 i j with h0 | h0 <;> omega
    · simp [g.loopless]
    · have hnot : ¬ i < j := not_lt.mpr hji.le
      simp only [hnot, ite_false, hji, ite_true, true_and]
      split_ifs <;> rcases hg.2 j i with h0 | h0 <;> omega

/-- Number of pure orientations of `G` equals `2 ^ |{i < j | 0 < G.mult i j}|`. -/
theorem card_orientationsOf {n : ℕ} (G : UndirectedMultigraph n) :
    (orientationsOf G).card =
      2 ^ (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ 0 < G.mult p.1 p.2).card := by
  rw [orientationsOf_def, Finset.card_image_of_injOn, Finset.card_powerset, upperEdgeFinset_def]
  intro S₁ hS₁ S₂ hS₂ heq
  simp only [Finset.mem_coe, Finset.mem_powerset] at hS₁ hS₂
  ext ⟨i, j⟩
  constructor
  · intro hp
    have hup := hS₁ hp
    rw [mem_upperEdgeFinset] at hup
    dsimp only at hup
    have hval := congr_fun₂ (congr_arg OrientedMultigraph.dirMult heq) i j
    simp only [orientationFromSubset_dirMult, hup.1, ite_true, hp] at hval
    by_contra hnot
    simp only [hnot, ite_false] at hval
    omega
  · intro hp
    have hup := hS₂ hp
    rw [mem_upperEdgeFinset] at hup
    dsimp only at hup
    have hval := congr_fun₂ (congr_arg OrientedMultigraph.dirMult heq) i j
    simp only [orientationFromSubset_dirMult, hup.1, ite_true, hp] at hval
    by_contra hnot
    simp only [hnot, ite_false] at hval
    omega

/-- **Disjointness of Linear-Extension Blocks**: distinct pure orientations `g₁ ≠ g₂` of the same
undirected multigraph `G` have disjoint linear-extension sets. -/
theorem disjoint_linearExtensionFinset {n : ℕ} {G : UndirectedMultigraph n}
    {g₁ g₂ : OrientedMultigraph n} (hg₁ : g₁ ∈ orientationsOf G) (hg₂ : g₂ ∈ orientationsOf G)
    (hne : g₁ ≠ g₂) :
    Disjoint (linearExtensionFinset g₁) (linearExtensionFinset g₂) := by
  rw [mem_orientationsOf_iff] at hg₁ hg₂
  rw [Finset.disjoint_left]
  intro ρ hρ₁ hρ₂
  apply hne
  ext i j
  have hu₁ : g₁.dirMult i j + g₁.dirMult j i = G.mult i j := by
    rw [← OrientedMultigraph.underlying_mult, hg₁.1]
  have hu₂ : g₂.dirMult i j + g₂.dirMult j i = G.mult i j := by
    rw [← OrientedMultigraph.underlying_mult, hg₂.1]
  by_cases hm : G.mult i j = 0
  · omega
  · rcases hg₁.2 i j with h10 | h10 <;> rcases hg₂.2 i j with h20 | h20
    · omega
    · have harc1 : g₁.hasArc j i := by simp [OrientedMultigraph.hasArc_iff]; omega
      have harc2 : g₂.hasArc i j := by simp [OrientedMultigraph.hasArc_iff]; omega
      have hlt1 := (mem_linearExtensionFinset g₁ ρ).mp hρ₁ j i harc1
      have hlt2 := (mem_linearExtensionFinset g₂ ρ).mp hρ₂ i j harc2
      exact (lt_asymm hlt1 hlt2).elim
    · have harc1 : g₁.hasArc i j := by simp [OrientedMultigraph.hasArc_iff]; omega
      have harc2 : g₂.hasArc j i := by simp [OrientedMultigraph.hasArc_iff]; omega
      have hlt1 := (mem_linearExtensionFinset g₁ ρ).mp hρ₁ i j harc1
      have hlt2 := (mem_linearExtensionFinset g₂ ρ).mp hρ₂ j i harc2
      exact (lt_asymm hlt1 hlt2).elim
    · omega

/-- **Symmetric-Group Orientation Partition**: for any undirected multigraph `G` on `n` vertices,
the linear-extension blocks `LE(g)` over all pure orientations `g ∈ orientationsOf G` cover
`Equiv.Perm (Fin n)` (`S_n = ⨆_{g ∈ A(G)} LE(g)`). -/
theorem biUnion_linearExtensionFinset_eq_univ {n : ℕ} (G : UndirectedMultigraph n) :
    (orientationsOf G).biUnion linearExtensionFinset = Finset.univ := by
  ext ρ
  simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true, mem_orientationsOf_iff,
    mem_linearExtensionFinset]
  let gρ : OrientedMultigraph n :=
    { dirMult := fun i j ↦ if ρ⁻¹ i < ρ⁻¹ j then G.mult i j else 0
      loopless := fun i ↦ by simp }
  refine ⟨gρ, ⟨?_, fun i j ↦ ?_⟩, fun i j harc ↦ ?_⟩
  · ext i j
    change (if ρ⁻¹ i < ρ⁻¹ j then G.mult i j else 0) +
      (if ρ⁻¹ j < ρ⁻¹ i then G.mult j i else 0) = G.mult i j
    rcases eq_or_ne i j with rfl | hne
    · simp [G.loopless]
    · rcases lt_or_gt_of_ne (ρ⁻¹.injective.ne hne) with hlt | hgt
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h,
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hlt.le), add_zero]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hgt.le),
          ite_eq_left_iff.mpr fun h ↦ absurd hgt h, zero_add, G.symm j i]
  · change (if ρ⁻¹ i < ρ⁻¹ j then G.mult i j else 0) = 0 ∨
      (if ρ⁻¹ j < ρ⁻¹ i then G.mult j i else 0) = 0
    by_cases h : ρ⁻¹ i < ρ⁻¹ j
    · exact Or.inr (ite_eq_right_iff.mpr fun h' ↦ absurd h' (not_lt.mpr h.le))
    · exact Or.inl (ite_eq_right_iff.mpr fun h' ↦ absurd h' h)
  · rw [OrientedMultigraph.hasArc_iff] at harc
    change 0 < (if ρ⁻¹ i < ρ⁻¹ j then G.mult i j else 0) at harc
    split_ifs at harc with h
    · exact h
    · simp at harc

/-- The linear-extension counts over all pure orientations of `G` sum to `n!`. -/
theorem sum_card_linearExtensionFinset {n : ℕ} (G : UndirectedMultigraph n) :
    ∑ g ∈ orientationsOf G, (linearExtensionFinset g).card = n.factorial := by
  rw [← Finset.card_biUnion (fun g₁ hg₁ g₂ hg₂ hne ↦ disjoint_linearExtensionFinset hg₁ hg₂ hne),
    biUnion_linearExtensionFinset_eq_univ, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-! ### Worked linear-extension examples on stars and chains -/

/-- Three-vertex outgoing star `0 → 1`, `0 → 2`. -/
def threeStarOut : OrientedMultigraph 3 where
  dirMult i j := if i = 0 ∧ (j = 1 ∨ j = 2) then 1 else 0
  loopless i := by fin_cases i <;> decide

lemma threeStarOut_def :
    threeStarOut =
      { dirMult := fun i j ↦ if i = 0 ∧ (j = 1 ∨ j = 2) then 1 else 0
        loopless := fun i ↦ by fin_cases i <;> decide } := by
  rfl

@[simp]
lemma threeStarOut_dirMult (i j : Fin 3) :
    threeStarOut.dirMult i j = if i = 0 ∧ (j = 1 ∨ j = 2) then 1 else 0 := by
  rfl

/-- The three-vertex outgoing star is acyclic. -/
theorem isAcyclic_threeStarOut : threeStarOut.IsAcyclic := by
  by_contra hnot
  have hemp := (linearExtensionFinset_eq_empty_iff_not_isAcyclic threeStarOut).mpr hnot
  have hmem : (1 : Equiv.Perm (Fin 3)) ∈ linearExtensionFinset threeStarOut := by
    rw [mem_linearExtensionFinset, isGraphLinearExtension_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [OrientedMultigraph.hasArc_iff] at hij ⊢
  exact Finset.notMem_empty _ (hemp ▸ hmem)

/-- Linear extensions of the three-vertex outgoing star are `{1, swap 1 2}` (`123` and `132`). -/
theorem linearExtensionFinset_threeStarOut :
    linearExtensionFinset threeStarOut = {1, Equiv.swap 1 2} := by
  ext ρ
  simp only [mem_linearExtensionFinset, isGraphLinearExtension_iff, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · intro hρ
    have h01 : ρ⁻¹ 0 < ρ⁻¹ 1 := hρ 0 1 (by simp [OrientedMultigraph.hasArc_iff])
    have h02 : ρ⁻¹ 0 < ρ⁻¹ 2 := hρ 0 2 (by simp [OrientedMultigraph.hasArc_iff])
    have h12 : (ρ⁻¹ 1 : ℕ) ≠ (ρ⁻¹ 2 : ℕ) := Fin.val_ne_of_ne (ρ⁻¹.injective.ne (by decide))
    have h0 : ρ⁻¹ 0 = 0 := by
      have := (ρ⁻¹ 0).isLt; have := (ρ⁻¹ 1).isLt; have := (ρ⁻¹ 2).isLt
      rw [Fin.lt_def] at h01 h02
      have h0v : (ρ⁻¹ 0 : ℕ) = 0 := by omega
      exact Fin.ext h0v
    have hρ0 : ρ 0 = 0 := by simpa using congr_arg ρ h0.symm
    have hv10 : (ρ 1 : ℕ) ≠ 0 := Fin.val_ne_of_ne fun h ↦
      absurd (ρ.injective (h.trans hρ0.symm)) (by decide)
    have hv20 : (ρ 2 : ℕ) ≠ 0 := Fin.val_ne_of_ne fun h ↦
      absurd (ρ.injective (h.trans hρ0.symm)) (by decide)
    have hv12 : (ρ 1 : ℕ) ≠ (ρ 2 : ℕ) := Fin.val_ne_of_ne (ρ.injective.ne (by decide))
    have hcases : ((ρ 1 : ℕ) = 1 ∧ (ρ 2 : ℕ) = 2) ∨ ((ρ 1 : ℕ) = 2 ∧ (ρ 2 : ℕ) = 1) := by
      have := (ρ 1).isLt; have := (ρ 2).isLt; omega
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      have hρ1 : ρ 1 = 1 := Fin.ext h1
      have hρ2 : ρ 2 = 2 := Fin.ext h2
      refine Equiv.ext fun x ↦ ?_
      fin_cases x <;> simp [hρ0, hρ1, hρ2]
    · right
      have hρ1 : ρ 1 = 2 := Fin.ext h1
      have hρ2 : ρ 2 = 1 := Fin.ext h2
      refine Equiv.ext fun x ↦ ?_
      fin_cases x <;> simp [hρ0, hρ1, hρ2, Equiv.swap_apply_def]
  · rintro (rfl | rfl) i j hij
    · fin_cases i <;> fin_cases j <;> simp [OrientedMultigraph.hasArc_iff] at hij ⊢
    · fin_cases i <;> fin_cases j <;>
        simp [OrientedMultigraph.hasArc_iff, Equiv.swap_apply_def] at hij ⊢

/-- The three-vertex outgoing star has `2` linear extensions. -/
theorem card_linearExtensionFinset_threeStarOut :
    (linearExtensionFinset threeStarOut).card = 2 := by
  rw [linearExtensionFinset_threeStarOut, Finset.card_pair]
  intro h
  have h1 : (1 : Equiv.Perm (Fin 3)) 1 = Equiv.swap 1 2 1 := congr_arg (fun σ ↦ σ 1) h
  simp at h1

/-- Four-vertex outgoing star `0 → 1`, `0 → 2`, `0 → 3`. -/
def fourStarOut : OrientedMultigraph 4 where
  dirMult i j := if i = 0 ∧ j ≠ 0 then 1 else 0
  loopless i := by simp

lemma fourStarOut_def :
    fourStarOut =
      { dirMult := fun i j ↦ if i = 0 ∧ j ≠ 0 then 1 else 0
        loopless := fun i ↦ by simp } := by
  rfl

@[simp]
lemma fourStarOut_dirMult (i j : Fin 4) :
    fourStarOut.dirMult i j = if i = 0 ∧ j ≠ 0 then 1 else 0 := by
  rfl

/-- The four-vertex outgoing star is acyclic. -/
theorem isAcyclic_fourStarOut : fourStarOut.IsAcyclic := by
  by_contra hnot
  have hemp := (linearExtensionFinset_eq_empty_iff_not_isAcyclic fourStarOut).mpr hnot
  have hmem : (1 : Equiv.Perm (Fin 4)) ∈ linearExtensionFinset fourStarOut := by
    rw [mem_linearExtensionFinset, isGraphLinearExtension_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [OrientedMultigraph.hasArc_iff] at hij ⊢
  exact Finset.notMem_empty _ (hemp ▸ hmem)

/-- A permutation `ρ ∈ S_4` is a linear extension of `fourStarOut` iff `ρ 0 = 0` (`1` appears
first in `1234, 1243, 1324, 1342, 1423, 1432`). -/
theorem mem_linearExtensionFinset_fourStarOut (ρ : Equiv.Perm (Fin 4)) :
    ρ ∈ linearExtensionFinset fourStarOut ↔ ρ 0 = 0 := by
  simp only [mem_linearExtensionFinset, isGraphLinearExtension_iff, OrientedMultigraph.hasArc_iff,
    fourStarOut_dirMult]
  constructor
  · intro h
    by_contra h0
    have hlt := h 0 (ρ 0) (by simp [h0])
    simp at hlt
  · intro h0 i j hij
    by_cases hi : i = 0
    · subst hi
      by_cases hj : j = 0
      · simp [hj] at hij
      · have hinv0 : ρ⁻¹ 0 = 0 := by simpa using congr_arg (⇑ρ⁻¹) h0.symm
        have hinvj : ρ⁻¹ j ≠ 0 := fun h ↦ hj (by simpa [h0] using congr_arg ρ h)
        rw [hinv0]
        exact Fin.pos_iff_ne_zero.mpr hinvj
    · simp [hi] at hij

/-- The four-vertex outgoing star has `3! = 6` linear extensions. -/
theorem card_linearExtensionFinset_fourStarOut :
    (linearExtensionFinset fourStarOut).card = 6 := by
  have hp0 : ∀ ρ : Equiv.Perm (Fin 4), (Equiv.Perm.decomposeFin ρ).1 = ρ 0 := fun ρ ↦ by
    conv_rhs =>
      rw [← Equiv.Perm.decomposeFin.symm_apply_apply ρ,
        ← Prod.mk.eta (p := Equiv.Perm.decomposeFin ρ),
        Equiv.Perm.decomposeFin_symm_apply_zero]
  let φ : {ρ : Equiv.Perm (Fin 4) // ρ ∈ linearExtensionFinset fourStarOut} ≃
      Equiv.Perm (Fin 3) :=
    { toFun := fun ⟨ρ, _⟩ ↦ (Equiv.Perm.decomposeFin ρ).2
      invFun := fun σ ↦
        ⟨Equiv.Perm.decomposeFin.symm (0, σ),
          (mem_linearExtensionFinset_fourStarOut _).mpr
            (Equiv.Perm.decomposeFin_symm_apply_zero 0 σ)⟩
      left_inv := fun ⟨ρ, hρ⟩ ↦ by
        apply Subtype.ext
        have h0 : (Equiv.Perm.decomposeFin ρ).1 = 0 :=
          (hp0 ρ).trans ((mem_linearExtensionFinset_fourStarOut ρ).mp hρ)
        calc
          Equiv.Perm.decomposeFin.symm (0, (Equiv.Perm.decomposeFin ρ).2)
            = Equiv.Perm.decomposeFin.symm
                ((Equiv.Perm.decomposeFin ρ).1, (Equiv.Perm.decomposeFin ρ).2) := by rw [h0]
          _ = ρ := by simp
      right_inv := fun σ ↦ by simp }
  rw [← Fintype.card_coe (linearExtensionFinset fourStarOut), Fintype.card_congr φ,
    Fintype.card_perm, Fintype.card_fin]
  rfl

/-- Four-vertex star with one reversed edge: `1 → 0`, `0 → 2`, `0 → 3`. -/
def fourStarOneFlip : OrientedMultigraph 4 where
  dirMult i j := if (i = 1 ∧ j = 0) ∨ (i = 0 ∧ (j = 2 ∨ j = 3)) then 1 else 0
  loopless i := by fin_cases i <;> decide

lemma fourStarOneFlip_def :
    fourStarOneFlip =
      { dirMult := fun i j ↦ if (i = 1 ∧ j = 0) ∨ (i = 0 ∧ (j = 2 ∨ j = 3)) then 1 else 0
        loopless := fun i ↦ by fin_cases i <;> decide } := by
  rfl

@[simp]
lemma fourStarOneFlip_dirMult (i j : Fin 4) :
    fourStarOneFlip.dirMult i j =
      if (i = 1 ∧ j = 0) ∨ (i = 0 ∧ (j = 2 ∨ j = 3)) then 1 else 0 := by
  rfl

/-- The one-flip four-vertex star is acyclic. -/
theorem isAcyclic_fourStarOneFlip : fourStarOneFlip.IsAcyclic := by
  by_contra hnot
  have hemp := (linearExtensionFinset_eq_empty_iff_not_isAcyclic fourStarOneFlip).mpr hnot
  have hmem : (Equiv.swap 0 1 : Equiv.Perm (Fin 4)) ∈ linearExtensionFinset fourStarOneFlip := by
    rw [mem_linearExtensionFinset, isGraphLinearExtension_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [OrientedMultigraph.hasArc_iff, Equiv.swap_apply_def] at hij ⊢
  exact Finset.notMem_empty _ (hemp ▸ hmem)

/-- Linear extensions of `fourStarOneFlip` are `{swap 0 1, swap 0 1 * swap 2 3}`
(`2134` and `2143`). -/
theorem linearExtensionFinset_fourStarOneFlip :
    linearExtensionFinset fourStarOneFlip =
      {Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 2 3} := by
  ext ρ
  simp only [mem_linearExtensionFinset, isGraphLinearExtension_iff, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · intro hρ
    have h10 : ρ⁻¹ 1 < ρ⁻¹ 0 := hρ 1 0 (by simp [OrientedMultigraph.hasArc_iff])
    have h02 : ρ⁻¹ 0 < ρ⁻¹ 2 := hρ 0 2 (by simp [OrientedMultigraph.hasArc_iff])
    have h03 : ρ⁻¹ 0 < ρ⁻¹ 3 := hρ 0 3 (by simp [OrientedMultigraph.hasArc_iff])
    have h23 : (ρ⁻¹ 2 : ℕ) ≠ (ρ⁻¹ 3 : ℕ) := Fin.val_ne_of_ne (ρ⁻¹.injective.ne (by decide))
    have hinv01 : ρ⁻¹ 0 = 1 ∧ ρ⁻¹ 1 = 0 := by
      have := (ρ⁻¹ 0).isLt; have := (ρ⁻¹ 1).isLt; have := (ρ⁻¹ 2).isLt; have := (ρ⁻¹ 3).isLt
      rw [Fin.lt_def] at h10 h02 h03
      have h0v : (ρ⁻¹ 0 : ℕ) = 1 := by omega
      have h1v : (ρ⁻¹ 1 : ℕ) = 0 := by omega
      exact ⟨Fin.ext h0v, Fin.ext h1v⟩
    have hρ1 : ρ 1 = 0 := by simpa using congr_arg ρ hinv01.1.symm
    have hρ0 : ρ 0 = 1 := by simpa using congr_arg ρ hinv01.2.symm
    have hv2_ne0 : (ρ 2 : ℕ) ≠ 0 := Fin.val_ne_of_ne fun h ↦
      absurd (ρ.injective (h.trans hρ1.symm)) (by decide)
    have hv2_ne1 : (ρ 2 : ℕ) ≠ 1 := Fin.val_ne_of_ne fun h ↦
      absurd (ρ.injective (h.trans hρ0.symm)) (by decide)
    have hv3_ne0 : (ρ 3 : ℕ) ≠ 0 := Fin.val_ne_of_ne fun h ↦
      absurd (ρ.injective (h.trans hρ1.symm)) (by decide)
    have hv3_ne1 : (ρ 3 : ℕ) ≠ 1 := Fin.val_ne_of_ne fun h ↦
      absurd (ρ.injective (h.trans hρ0.symm)) (by decide)
    have hv23 : (ρ 2 : ℕ) ≠ (ρ 3 : ℕ) := Fin.val_ne_of_ne (ρ.injective.ne (by decide))
    have hcases : ((ρ 2 : ℕ) = 2 ∧ (ρ 3 : ℕ) = 3) ∨ ((ρ 2 : ℕ) = 3 ∧ (ρ 3 : ℕ) = 2) := by
      have := (ρ 2).isLt; have := (ρ 3).isLt; omega
    rcases hcases with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · left
      have hρ2 : ρ 2 = 2 := Fin.ext h2
      have hρ3 : ρ 3 = 3 := Fin.ext h3
      refine Equiv.ext fun x ↦ ?_
      fin_cases x <;> simp [hρ0, hρ1, hρ2, hρ3, Equiv.swap_apply_def]
    · right
      have hρ2 : ρ 2 = 3 := Fin.ext h2
      have hρ3 : ρ 3 = 2 := Fin.ext h3
      refine Equiv.ext fun x ↦ ?_
      fin_cases x <;> simp [hρ0, hρ1, hρ2, hρ3, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  · rintro (rfl | rfl) i j hij
    · fin_cases i <;> fin_cases j <;>
        simp [OrientedMultigraph.hasArc_iff, Equiv.swap_apply_def] at hij ⊢
    · fin_cases i <;> fin_cases j <;>
        simp [OrientedMultigraph.hasArc_iff, Equiv.Perm.mul_apply, Equiv.swap_apply_def] at hij ⊢

/-- The one-flip four-vertex star has `2` linear extensions. -/
theorem card_linearExtensionFinset_fourStarOneFlip :
    (linearExtensionFinset fourStarOneFlip).card = 2 := by
  rw [linearExtensionFinset_fourStarOneFlip, Finset.card_pair]
  intro h
  have h2 : (Equiv.swap 0 1 : Equiv.Perm (Fin 4)) 2 =
      (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 2 :=
    congr_arg (fun σ ↦ σ 2) h
  simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def] at h2

/-- Totally directed `(n + 1)`-vertex chain `0 → 1 → ⋯ → n`. -/
def directedChain (n : ℕ) : OrientedMultigraph (n + 1) where
  dirMult i j := if (i : ℕ) + 1 = (j : ℕ) then 1 else 0
  loopless i := by simp

lemma directedChain_def (n : ℕ) :
    directedChain n =
      { dirMult := fun i j ↦ if (i : ℕ) + 1 = (j : ℕ) then 1 else 0
        loopless := fun i ↦ by simp } := by
  rfl

@[simp]
lemma directedChain_dirMult (n : ℕ) (i j : Fin (n + 1)) :
    (directedChain n).dirMult i j = if (i : ℕ) + 1 = (j : ℕ) then 1 else 0 := by
  rfl

/-- Every directed walk in `directedChain n` strictly increases vertex indices. -/
private lemma lt_of_transGen_directedChain {n : ℕ} {i j : Fin (n + 1)}
    (h : Relation.TransGen (directedChain n).hasArc i j) :
    i < j := by
  induction h with
  | @single b hab =>
    simp only [OrientedMultigraph.hasArc_iff, directedChain_dirMult] at hab
    by_contra hnot
    rw [Fin.lt_def] at hnot
    have hne : (i : ℕ) + 1 ≠ (b : ℕ) := by omega
    simp [hne] at hab
  | @tail b c _ hbc ih =>
    simp only [OrientedMultigraph.hasArc_iff, directedChain_dirMult] at hbc
    have hlt : b < c := by
      by_contra hnot
      rw [Fin.lt_def] at hnot
      have hne : (b : ℕ) + 1 ≠ (c : ℕ) := by omega
      simp [hne] at hbc
    exact lt_trans ih hlt

/-- The totally directed `(n + 1)`-vertex chain is acyclic. -/
theorem isAcyclic_directedChain (n : ℕ) : (directedChain n).IsAcyclic := by
  rw [OrientedMultigraph.isAcyclic_iff]
  intro i h
  exact lt_irrefl i (lt_of_transGen_directedChain h)

/-- The totally directed `(n + 1)`-vertex chain has the identity permutation as its unique linear
extension (`LE(chain) = {1}`). -/
@[simp]
theorem linearExtensionFinset_directedChain (n : ℕ) :
    linearExtensionFinset (directedChain n) = {1} := by
  ext ρ
  simp only [mem_linearExtensionFinset, isGraphLinearExtension_iff, Finset.mem_singleton]
  constructor
  · intro hρ
    have hstrict : StrictMono (ρ⁻¹ : Equiv.Perm (Fin (n + 1))) := by
      have hadj : ∀ k : Fin n, ρ⁻¹ k.castSucc < ρ⁻¹ k.succ := fun k ↦ by
        apply hρ k.castSucc k.succ
        simp [OrientedMultigraph.hasArc_iff]
      intro a b hab
      have hstep : ∀ d : ℕ, ∀ x : ℕ, (hx : x + d + 1 < n + 1) →
          ρ⁻¹ ⟨x, by omega⟩ < ρ⁻¹ ⟨x + d + 1, hx⟩ := by
        intro d
        induction d with
        | zero => intro x hx; exact hadj ⟨x, by omega⟩
        | succ d ih => intro x hx; exact lt_trans (ih x (by omega)) (hadj ⟨x + d + 1, by omega⟩)
      have hlt : (a : ℕ) < (b : ℕ) := hab
      have heq : (b : ℕ) = (a : ℕ) + ((b : ℕ) - (a : ℕ) - 1) + 1 := by omega
      convert hstep ((b : ℕ) - (a : ℕ) - 1) (a : ℕ) (by omega) using 2
      ext; exact heq
    let iso : Fin (n + 1) ≃o Fin (n + 1) :=
      hstrict.orderIsoOfSurjective _ (ρ⁻¹ : Equiv.Perm (Fin (n + 1))).surjective
    have hiso : iso = OrderIso.refl (Fin (n + 1)) := Subsingleton.elim _ _
    have hinv : ρ⁻¹ = 1 :=
      Equiv.ext fun k ↦ congr_arg (fun f : Fin (n + 1) ≃o Fin (n + 1) ↦ f k) hiso
    exact inv_eq_one.mp hinv
  · rintro rfl i j hij
    simp only [OrientedMultigraph.hasArc_iff, directedChain_dirMult] at hij
    simp only [inv_one, Equiv.Perm.coe_one, id_eq]
    by_contra hnot
    rw [Fin.lt_def] at hnot
    have hne : (i : ℕ) + 1 ≠ (j : ℕ) := by omega
    simp [hne] at hij

/-- The totally directed `(n + 1)`-vertex chain has linear-extension count `1`. -/
theorem card_linearExtensionFinset_directedChain (n : ℕ) :
    (linearExtensionFinset (directedChain n)).card = 1 := by
  simp [linearExtensionFinset_directedChain]

end Papers.arxiv_2609_40291
