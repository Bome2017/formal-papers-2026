module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziad Ismaili Alaoui, "Independent Set
   Reconfiguration via Dilworth Decompositions", arXiv:2607.10629 (v2),
   https://arxiv.org/abs/2607.10629v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.SolutionDiscovery
public import PaperLib.Combinatorics.SimpleGraph.ThresholdDimension.BenzakenDeWerra
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.CompleteLattice.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Preliminaries: Threshold Signed Graphs, Dilworth Decompositions, and Token Reconfiguration

This module formalizes the foundational graph-theoretic definitions, structural properties, concrete
benchmarks, and reconfiguration framework from Sections 1 and 2 (and the $d$-chain decomposition
framework for Section 3) of Ziad Ismaili Alaoui, *Independent Set Reconfiguration via Dilworth
Decompositions* (`arXiv:2607.10629v2`), reusing canonical `PaperLib` carriers and theorems:

1. **Open and closed neighborhoods and neighborhood domination**:
   Open neighborhoods $\Gamma(v)$, closed neighborhoods $\Gamma[v] = \Gamma(v) \cup \{v\}$, the
   neighborhood-domination preorder `Dominates` (abbreviating `SimpleGraph.VicinalLe`), strict
   domination $u \prec v \iff \Gamma(u) \subset \Gamma[v]$, reflexivity and transitivity, and
   preservation of independence under leftward token replacement.
2. **Threshold signed graphs**:
   Real weight representations $(a, S, T)$ (`IsThresholdSignedRep` / `IsThresholdSignedGraph`,
   abbreviating `SimpleGraph.IsThresholdSignedRep` / `SimpleGraph.IsThresholdSignedGraph`) with
   positive and negative weight monotonicity under neighborhood domination.
3. **Dilworth-$k$ graphs, Dilworth number $\mathcal{D}(G)$, and Dilworth decompositions**:
   Neighborhood-inclusion chains (`IsNeighborhoodChain`, abbreviating `SimpleGraph.IsVicinalChain`),
   set-level total-domination chains, `IsDilworthKGraph`, `IsDilworth2Graph`, `dilworthNumber`,
   fixed two-chain decompositions (`Dilworth2Decomposition`), general $d$-chain decompositions
   (`DilworthDecomposition`), the standard-axiom two-chain partition theorem, and Theorem 4
   (Benzaken–Hammer–de Werra 1985, Theorem 1) recalled via
   `PaperLib.SimpleGraph.isThresholdSignedGraph_iff_isDilworth2Graph`.
4. **Concrete 12-vertex threshold signed graph benchmark**:
   Figure 1 (`figIntroGraph`) with $S = 4.5$, $T = 5$, explicit two-chain Dilworth decomposition
   (`figIntroDecomposition`), induced $P_4$ embedding (`figIntroPath4Embedding`), and proof that
   `figIntroGraph` is not a threshold graph (`not_isThresholdGraph_figIntroGraph`).
5. **$k$-token reconfiguration framework**:
   Size-$k$ independent configurations (`IsIndepConfig`), single-step moves (`TokenJumpingStep` and
   `SlidingTokenStep`) bridged to `SimpleGraph.TokenJumpStep`, `SimpleGraph.TokenSlideStep`, and
   `SimpleGraph.TokenStep`, reachability, reconfiguration graphs, components, and movable tokens.

## Source correspondence

- `intro.tex:3-7` — problem statement for Token Jumping and Sliding Token reconfiguration.
- `fig-intro.tex:1-73` — Figure 1 12-vertex threshold signed graph with Dilworth-2 decomposition
  and non-cograph / non-threshold (induced $P_4$) observation.
- `prelims.tex:1-3` — open and closed neighborhoods $\Gamma(v), \Gamma[v]$ and independent sets.
- `prelims.tex:5-10` — Definition 1 (threshold signed graphs with $|a(v)| < \min(S, T)$).
- `prelims.tex:12` — neighborhood domination $u \preceq v$ and $u \prec v$.
- `prelims.tex:14-20` — Definition 2 (Dilworth-$k$ graphs and Dilworth number $\mathcal{D}(G)$).
- `prelims.tex:22-26` — Theorem 4 (`isThresholdSignedGraph_iff_isDilworth2Graph`) and the sign
  partition $V(G) = \{v : a(v) < 0\} \sqcup \{v : a(v) \ge 0\}$ into two chains $A \sqcup B$.
- `prelims.tex:33-44` — Definition 3 ($k$-token reconfiguration graph $\mathcal{R}_k(G)$,
  reachability $I \leftrightsquigarrow J$, reconfiguration component $\mathcal{C}(I)$, and movable
  tokens).
- `tj.tex:92-104` — general $d$-chain Dilworth decomposition (`DilworthDecomposition`) for
  parameterized Token Jumping.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_10629

variable {V : Type*}

/-! ### 1. Open and Closed Neighborhoods and Neighborhood Domination -/

/-- The open neighborhood $\Gamma(v) = \{u \in V \mid uv \in E(G)\}$ of a vertex `v` in `G`. -/
def openNeighborhood (G : SimpleGraph V) (v : V) : Set V := G.neighborSet v
theorem openNeighborhood_def (G : SimpleGraph V) (v : V) :
    openNeighborhood G v = G.neighborSet v := rfl
@[simp, grind =] theorem mem_openNeighborhood {G : SimpleGraph V} {v w : V} :
    w ∈ openNeighborhood G v ↔ G.Adj v w := Iff.rfl

/-- The finite open neighborhood $\Gamma(v)$ of a vertex `v` in a finite simple graph `G`. -/
def openNeighborhoodFinset [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    Finset V := G.neighborFinset v
theorem openNeighborhoodFinset_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    openNeighborhoodFinset G v = G.neighborFinset v := rfl
@[simp, grind =] theorem mem_openNeighborhoodFinset [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v w : V} : w ∈ openNeighborhoodFinset G v ↔ G.Adj v w :=
  G.mem_neighborFinset v w
@[simp] theorem coe_openNeighborhoodFinset [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : (openNeighborhoodFinset G v : Set V) = openNeighborhood G v := G.coe_neighborFinset v

/-- The closed neighborhood $\Gamma[v] = \Gamma(v) \cup \{v\}$ of a vertex `v` in `G`. -/
def closedNeighborhood (G : SimpleGraph V) (v : V) : Set V := insert v (G.neighborSet v)
theorem closedNeighborhood_def (G : SimpleGraph V) (v : V) :
    closedNeighborhood G v = insert v (G.neighborSet v) := rfl
@[simp, grind =] theorem mem_closedNeighborhood {G : SimpleGraph V} {v w : V} :
    w ∈ closedNeighborhood G v ↔ w = v ∨ G.Adj v w := Iff.rfl
theorem self_mem_closedNeighborhood (G : SimpleGraph V) (v : V) :
    v ∈ closedNeighborhood G v := Or.inl rfl
theorem openNeighborhood_subset_closedNeighborhood (G : SimpleGraph V) (v : V) :
    openNeighborhood G v ⊆ closedNeighborhood G v := Set.subset_insert v (G.neighborSet v)

/-- The finite closed neighborhood $\Gamma[v] = \Gamma(v) \cup \{v\}$ of a vertex `v` in `G`. -/
def closedNeighborhoodFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : Finset V := insert v (G.neighborFinset v)
theorem closedNeighborhoodFinset_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    closedNeighborhoodFinset G v = insert v (G.neighborFinset v) := rfl
@[simp, grind =] theorem mem_closedNeighborhoodFinset [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v w : V} :
    w ∈ closedNeighborhoodFinset G v ↔ w = v ∨ G.Adj v w := by simp [closedNeighborhoodFinset]
@[simp] theorem coe_closedNeighborhoodFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    (closedNeighborhoodFinset G v : Set V) = closedNeighborhood G v := by ext w; simp

/-- Neighborhood domination $u \preceq v$, defined by $\Gamma(u) \subseteq \Gamma[v]$. -/
abbrev Dominates {V : Type*} := @SimpleGraph.VicinalLe V
theorem dominates_def (G : SimpleGraph V) (u v : V) :
    Dominates G u v = (G.neighborSet u ⊆ insert v (G.neighborSet v)) :=
  SimpleGraph.vicinalLe_def G u v
theorem dominates_iff {G : SimpleGraph V} {u v : V} :
    Dominates G u v ↔ ∀ w : V, G.Adj u w → w = v ∨ G.Adj v w :=
  SimpleGraph.vicinalLe_iff
theorem dominates_iff_openNeighborhood_subset_closedNeighborhood {G : SimpleGraph V} {u v : V} :
    Dominates G u v ↔ openNeighborhood G u ⊆ closedNeighborhood G v :=
  SimpleGraph.vicinalLe_def G u v ▸ Iff.rfl
theorem dominates_iff_finset [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} : Dominates G u v ↔ openNeighborhoodFinset G u ⊆ closedNeighborhoodFinset G v := by
  rw [← Finset.coe_subset, coe_openNeighborhoodFinset, coe_closedNeighborhoodFinset,
    dominates_iff_openNeighborhood_subset_closedNeighborhood]
/-- Decidable neighborhood domination on finite decidable graphs via closed-neighborhood subset
inclusion. -/
scoped instance instDecidableRelDominates [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : DecidableRel (Dominates G) :=
  fun _ _ ↦ decidable_of_iff _ dominates_iff_finset.symm

/-- Strict neighborhood domination $u \prec v$, defined by $\Gamma(u) \subset \Gamma[v]$. -/
def StrictlyDominates (G : SimpleGraph V) (u v : V) : Prop :=
  G.neighborSet u ⊂ insert v (G.neighborSet v)
theorem strictlyDominates_def (G : SimpleGraph V) (u v : V) :
    StrictlyDominates G u v = (G.neighborSet u ⊂ insert v (G.neighborSet v)) := rfl
@[simp, grind =] theorem strictlyDominates_iff {G : SimpleGraph V} {u v : V} :
    StrictlyDominates G u v ↔
      Dominates G u v ∧ ¬ insert v (G.neighborSet v) ⊆ G.neighborSet u := by
  rw [strictlyDominates_def, Set.ssubset_def, dominates_def]
theorem StrictlyDominates.dominates {G : SimpleGraph V} {u v : V}
    (h : StrictlyDominates G u v) : Dominates G u v := by
  rw [dominates_def]; exact h.1
theorem dominates_refl (G : SimpleGraph V) (v : V) : Dominates G v v :=
  SimpleGraph.VicinalLe.refl G v

/-- Neighborhood domination $\Gamma(u) \subseteq \Gamma[v]$ is transitive on any simple graph. -/
theorem Dominates.trans {G : SimpleGraph V} {u v w : V}
    (huv : Dominates G u v) (hvw : Dominates G v w) : Dominates G u w :=
  SimpleGraph.VicinalLe.trans huv hvw

/-- Moving an occupied token from `v ∈ I` to a vertex `u` with $u \preceq v$ preserves independence
on sets. -/
theorem IsIndepSet.sdiff_singleton_union_singleton_of_dominates {G : SimpleGraph V} {I : Set V}
    (hI : G.IsIndepSet I) {u v : V} (hv : v ∈ I) (hdom : Dominates G u v) :
    G.IsIndepSet ((I \ {v}) ∪ {u}) := by
  rw [dominates_iff] at hdom
  intro x hx y hy hxy hadj
  rcases hx with ⟨hxI, hxv⟩ | rfl
  · rcases hy with ⟨hyI, _⟩ | rfl
    · exact hI hxI hyI hxy hadj
    · exact (hdom x hadj.symm).elim hxv (hI hv hxI (Ne.symm hxv))
  · rcases hy with ⟨hyI, hyv⟩ | rfl
    · exact (hdom y hadj).elim hyv (hI hv hyI (Ne.symm hyv))
    · exact hxy rfl

/-- Moving an occupied token from `v ∈ I` to a vertex `u` with $u \preceq v$ preserves independence
on finite configurations. -/
theorem IsIndepSet.insert_erase_of_dominates [DecidableEq V] {G : SimpleGraph V} {I : Finset V}
    (hI : G.IsIndepSet (I : Set V)) {u v : V} (hv : v ∈ I) (hdom : Dominates G u v) :
    G.IsIndepSet ((insert u (I.erase v) : Finset V) : Set V) := by
  have hset : ((insert u (I.erase v) : Finset V) : Set V) = ((I : Set V) \ {v}) ∪ {u} := by
    ext x; simp
  rw [hset]; exact IsIndepSet.sdiff_singleton_union_singleton_of_dominates hI hv hdom

/-! ### 2. Threshold Signed Graphs -/

/-- A threshold signed representation $(a, S, T)$ of a simple graph `G`, where $S > 0$, $T > 0$,
$|a(v)| < \min(S, T)$ for all $v \in V$, and distinct vertices $u, v$ are adjacent iff
$|a(u) + a(v)| \ge S$ or $|a(u) - a(v)| \ge T$. -/
abbrev IsThresholdSignedRep {V : Type*} := @SimpleGraph.IsThresholdSignedRep V
theorem isThresholdSignedRep_def (G : SimpleGraph V) (a : V → ℝ) (S T : ℝ) :
    IsThresholdSignedRep G a S T =
      (0 < S ∧ 0 < T ∧ (∀ v : V, |a v| < min S T) ∧
        ∀ u v : V, u ≠ v → (G.Adj u v ↔ S ≤ |a u + a v| ∨ T ≤ |a u - a v|)) :=
  SimpleGraph.isThresholdSignedRep_def G a S T
theorem isThresholdSignedRep_iff {G : SimpleGraph V} {a : V → ℝ} {S T : ℝ} :
    IsThresholdSignedRep G a S T ↔
      0 < S ∧ 0 < T ∧ (∀ v : V, |a v| < min S T) ∧
        ∀ u v : V, u ≠ v → (G.Adj u v ↔ S ≤ |a u + a v| ∨ T ≤ |a u - a v|) :=
  SimpleGraph.isThresholdSignedRep_iff

/-- A simple graph `G` is a threshold signed graph if it admits a threshold signed representation
$(a, S, T)$. -/
abbrev IsThresholdSignedGraph {V : Type*} := @SimpleGraph.IsThresholdSignedGraph V
theorem isThresholdSignedGraph_def (G : SimpleGraph V) :
    IsThresholdSignedGraph G = ∃ (a : V → ℝ) (S T : ℝ), IsThresholdSignedRep G a S T :=
  SimpleGraph.isThresholdSignedGraph_def G
theorem isThresholdSignedGraph_iff {G : SimpleGraph V} :
    IsThresholdSignedGraph G ↔ ∃ (a : V → ℝ) (S T : ℝ), IsThresholdSignedRep G a S T :=
  SimpleGraph.isThresholdSignedGraph_iff

/-- In a threshold signed representation, non-negative weights are monotone with respect to
neighborhood domination: $0 \le a(u) \le a(v) \implies u \preceq v$. -/
theorem IsThresholdSignedRep.dominates_of_nonneg_le {G : SimpleGraph V} {a : V → ℝ}
    {S T : ℝ} (hrep : IsThresholdSignedRep G a S T) {u v : V}
    (hu : 0 ≤ a u) (huv : a u ≤ a v) : Dominates G u v :=
  SimpleGraph.IsThresholdSignedRep.vicinalLe_of_nonneg_le hrep hu huv

/-- In a threshold signed representation, negative weights ordered by increasing magnitude are
monotone with respect to neighborhood domination: $a(v) \le a(u) < 0 \implies u \preceq v$. -/
theorem IsThresholdSignedRep.dominates_of_neg_ge {G : SimpleGraph V} {a : V → ℝ}
    {S T : ℝ} (hrep : IsThresholdSignedRep G a S T) {u v : V}
    (hu : a u < 0) (huv : a v ≤ a u) : Dominates G u v :=
  SimpleGraph.IsThresholdSignedRep.vicinalLe_of_neg_ge hrep hu huv

/-! ### 3. Dilworth-$k$ Graphs, Dilworth Number, and Dilworth Decompositions -/

/-- A list of vertices $L = (v_1, \ldots, v_t)$ is a neighborhood-inclusion chain in `G` if its
vertices are distinct and ordered left-to-right by neighborhood domination. -/
abbrev IsNeighborhoodChain {V : Type*} := @SimpleGraph.IsVicinalChain V
theorem isNeighborhoodChain_def (G : SimpleGraph V) (L : List V) :
    IsNeighborhoodChain G L = (L.Nodup ∧ L.Pairwise (Dominates G)) :=
  SimpleGraph.isVicinalChain_def G L
theorem isNeighborhoodChain_iff {G : SimpleGraph V} {L : List V} :
    IsNeighborhoodChain G L ↔ L.Nodup ∧ L.Pairwise (Dominates G) :=
  SimpleGraph.isVicinalChain_iff
theorem IsNeighborhoodChain.nodup {G : SimpleGraph V} {L : List V}
    (h : IsNeighborhoodChain G L) : L.Nodup := SimpleGraph.IsVicinalChain.nodup h
theorem IsNeighborhoodChain.pairwise {G : SimpleGraph V} {L : List V}
    (h : IsNeighborhoodChain G L) : L.Pairwise (Dominates G) :=
  SimpleGraph.IsVicinalChain.pairwise h
theorem isNeighborhoodChain_nil (G : SimpleGraph V) : IsNeighborhoodChain G [] :=
  SimpleGraph.isVicinalChain_nil G
theorem isNeighborhoodChain_singleton (G : SimpleGraph V) (v : V) :
    IsNeighborhoodChain G [v] := SimpleGraph.isVicinalChain_singleton G v

/-- In a neighborhood-inclusion chain $L$, any earlier vertex is dominated by any later vertex: $i
\le j \implies L[i] \preceq L[j]$. -/
theorem IsNeighborhoodChain.dominates_of_le {G : SimpleGraph V} {L : List V}
    (hL : IsNeighborhoodChain G L) {i j : ℕ} (hi : i < L.length) (hj : j < L.length)
    (hij : i ≤ j) : Dominates G L[i] L[j] :=
  SimpleGraph.IsVicinalChain.vicinalLe_of_le hL (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) hij

/-- A finite vertex set `C` is a neighborhood-inclusion chain set if any two vertices in `C` are
comparable under neighborhood domination. -/
def IsNeighborhoodChainSet (G : SimpleGraph V) (C : Finset V) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, Dominates G u v ∨ Dominates G v u
theorem isNeighborhoodChainSet_def (G : SimpleGraph V) (C : Finset V) :
    IsNeighborhoodChainSet G C = ∀ u ∈ C, ∀ v ∈ C, Dominates G u v ∨ Dominates G v u := rfl
@[simp, grind =] theorem isNeighborhoodChainSet_iff {G : SimpleGraph V} {C : Finset V} :
    IsNeighborhoodChainSet G C ↔ ∀ u ∈ C, ∀ v ∈ C, Dominates G u v ∨ Dominates G v u := Iff.rfl

private theorem exists_perm_pairwise_cons {G : SimpleGraph V} {L : List V} {a : V}
    (hL : L.Pairwise (Dominates G)) (ha : ∀ x ∈ L, Dominates G a x ∨ Dominates G x a) :
    ∃ L' : List V, L'.Perm (a :: L) ∧ L'.Pairwise (Dominates G) := by
  induction L with
  | nil => exact ⟨[a], List.Perm.refl [a], List.pairwise_singleton (Dominates G) a⟩
  | cons b M ih =>
    rw [List.pairwise_cons] at hL
    rcases ha b List.mem_cons_self with hab | hba
    · refine ⟨a :: b :: M, List.Perm.refl _,
        List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr hL⟩⟩
      intro x hx; rcases List.mem_cons.mp hx with rfl | hxM
      · exact hab
      · exact SimpleGraph.VicinalLe.trans hab (hL.1 x hxM)
    · rcases ih hL.2 (fun x hx ↦ ha x (List.mem_cons_of_mem b hx)) with ⟨M', hperm, hpair⟩
      refine ⟨b :: M', (hperm.cons b).trans (List.Perm.swap a b M),
        List.pairwise_cons.mpr ⟨?_, hpair⟩⟩
      intro x hx; rcases List.mem_cons.mp (hperm.subset hx) with rfl | hxM
      · exact hba
      · exact hL.1 x hxM

/-- A finite vertex set `C` is pairwise comparable under neighborhood domination if and only if its
elements can be arranged into a duplicate-free neighborhood-inclusion chain list `L`. -/
theorem isNeighborhoodChainSet_iff_exists_list [DecidableEq V] {G : SimpleGraph V} {C : Finset V} :
    IsNeighborhoodChainSet G C ↔
      ∃ L : List V, L.toFinset = C ∧ IsNeighborhoodChain G L := by
  constructor
  · induction C using Finset.induction_on with
    | empty => intro _; exact ⟨[], List.toFinset_nil, isNeighborhoodChain_nil G⟩
    | @insert a s has ih =>
      intro hCs
      have hs : IsNeighborhoodChainSet G s :=
        fun u hu v hv ↦ hCs u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hv)
      rcases ih hs with ⟨L, hLset, hLchain⟩
      obtain ⟨hLnodup, hLpair⟩ := isNeighborhoodChain_iff.mp hLchain
      have haL : ∀ x ∈ L, Dominates G a x ∨ Dominates G x a := fun x hx ↦
        hCs a (Finset.mem_insert_self a s) x
          (Finset.mem_insert_of_mem (hLset ▸ List.mem_toFinset.mpr hx))
      rcases exists_perm_pairwise_cons hLpair haL with ⟨L', hperm, hpair'⟩
      refine ⟨L', ?_, isNeighborhoodChain_iff.mpr
        ⟨hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨?_, hLnodup⟩), hpair'⟩⟩
      · ext x; simp only [List.mem_toFinset, hperm.mem_iff, List.mem_cons, Finset.mem_insert]
        rw [← List.mem_toFinset, hLset]
      · rw [← List.mem_toFinset, hLset]; exact has
  · rintro ⟨L, rfl, hL⟩ u hu v hv
    rw [List.mem_toFinset] at hu hv
    have hi := List.idxOf_lt_length_of_mem hu
    have hj := List.idxOf_lt_length_of_mem hv
    rcases le_total (L.idxOf u) (L.idxOf v) with hij | hji
    · left; have hdom := hL.vicinalLe_of_le (i := ⟨L.idxOf u, hi⟩) (j := ⟨L.idxOf v, hj⟩) hij
      simp only [Fin.getElem_fin] at hdom
      rwa [List.getElem_idxOf hi, List.getElem_idxOf hj] at hdom
    · right; have hdom := hL.vicinalLe_of_le (i := ⟨L.idxOf v, hj⟩) (j := ⟨L.idxOf u, hi⟩) hji
      simp only [Fin.getElem_fin] at hdom
      rwa [List.getElem_idxOf hj, List.getElem_idxOf hi] at hdom

/-- A simple graph `G` is a Dilworth-$k$ graph if its vertex set can be partitioned into at most $k$
neighborhood-inclusion chains. -/
abbrev IsDilworthKGraph {V : Type*} := @SimpleGraph.IsDilworthKGraph V
theorem isDilworthKGraph_def [DecidableEq V] (G : SimpleGraph V) (k : ℕ) :
    IsDilworthKGraph G k =
      ∃ (chains : List (List V)), chains.length ≤ k ∧ (∀ L ∈ chains, IsNeighborhoodChain G L) ∧
          (chains.map List.toFinset).Pairwise Disjoint ∧ ∀ v : V, ∃ L ∈ chains, v ∈ L :=
  propext SimpleGraph.isDilworthKGraph_iff_toFinset
theorem isDilworthKGraph_iff [DecidableEq V] {G : SimpleGraph V}
    {k : ℕ} : IsDilworthKGraph G k ↔
      ∃ (chains : List (List V)), chains.length ≤ k ∧ (∀ L ∈ chains, IsNeighborhoodChain G L) ∧
          (chains.map List.toFinset).Pairwise Disjoint ∧ ∀ v : V, ∃ L ∈ chains, v ∈ L :=
  SimpleGraph.isDilworthKGraph_iff_toFinset
theorem IsDilworthKGraph.mono {G : SimpleGraph V} {k m : ℕ}
    (h : IsDilworthKGraph G k) (hkm : k ≤ m) : IsDilworthKGraph G m :=
  SimpleGraph.IsDilworthKGraph.mono hkm h

/-- Every finite graph `G` on `V` is a Dilworth-$|V|$ graph via singleton chains. -/
theorem isDilworthKGraph_card_univ [Fintype V] (G : SimpleGraph V) :
    IsDilworthKGraph G (Fintype.card V) :=
  SimpleGraph.isDilworthKGraph_card_univ G

/-- A simple graph `G` is a Dilworth-2 graph if its vertex set can be partitioned into at most two
neighborhood-inclusion chains. -/
abbrev IsDilworth2Graph {V : Type*} := @SimpleGraph.IsDilworth2Graph V
theorem isDilworth2Graph_def (G : SimpleGraph V) :
    IsDilworth2Graph G = IsDilworthKGraph G 2 :=
  SimpleGraph.isDilworth2Graph_def G
theorem isDilworth2Graph_iff {G : SimpleGraph V} :
    IsDilworth2Graph G ↔ IsDilworthKGraph G 2 :=
  SimpleGraph.isDilworth2Graph_iff

/-- The Dilworth number $\mathcal{D}(G)$ of a simple graph `G`, defined as the minimum $k$
such that `G` is a Dilworth-$k$ graph. -/
noncomputable abbrev dilworthNumber {V : Type*} := @SimpleGraph.dilworthNumber V
theorem dilworthNumber_def (G : SimpleGraph V) :
    dilworthNumber G = sInf {k : ℕ | IsDilworthKGraph G k} :=
  SimpleGraph.dilworthNumber_def G
theorem isDilworthKGraph_dilworthNumber [Finite V] (G : SimpleGraph V) :
    IsDilworthKGraph G (dilworthNumber G) :=
  SimpleGraph.isDilworthKGraph_dilworthNumber G
theorem dilworthNumber_le_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    dilworthNumber G ≤ k ↔ IsDilworthKGraph G k :=
  SimpleGraph.dilworthNumber_le_iff
theorem dilworthNumber_le_card_univ [Fintype V] (G : SimpleGraph V) :
    dilworthNumber G ≤ Fintype.card V :=
  SimpleGraph.dilworthNumber_le_card_univ G

/-- A fixed partition $V(G) = A \sqcup B$ of a finite simple graph `G` into two disjoint
neighborhood-inclusion chains $A = (a_1, \ldots, a_{|A|})$ and $B = (b_1, \ldots, b_{|B|})$. -/
structure Dilworth2Decomposition [Fintype V] [DecidableEq V] (G : SimpleGraph V) where
  /-- The first neighborhood-inclusion chain $A = (a_1, \ldots, a_{|A|})$. -/
  chainA : List V
  /-- The second neighborhood-inclusion chain $B = (b_1, \ldots, b_{|B|})$. -/
  chainB : List V
  /-- `chainA` has no duplicate vertices. -/
  nodupA : chainA.Nodup
  /-- `chainB` has no duplicate vertices. -/
  nodupB : chainB.Nodup
  /-- Vertices in `chainA` are ordered left-to-right by neighborhood domination. -/
  pairwiseA : chainA.Pairwise (Dominates G)
  /-- Vertices in `chainB` are ordered left-to-right by neighborhood domination. -/
  pairwiseB : chainB.Pairwise (Dominates G)
  /-- The vertex sets of `chainA` and `chainB` are disjoint. -/
  disjointAB : Disjoint chainA.toFinset chainB.toFinset
  /-- Every vertex of `G` belongs to `chainA` or `chainB`. -/
  coverAB : chainA.toFinset ∪ chainB.toFinset = Finset.univ

namespace Dilworth2Decomposition

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} (D : Dilworth2Decomposition G)
theorem isNeighborhoodChain_chainA : IsNeighborhoodChain G D.chainA :=
  isNeighborhoodChain_iff.mpr ⟨D.nodupA, D.pairwiseA⟩
theorem isNeighborhoodChain_chainB : IsNeighborhoodChain G D.chainB :=
  isNeighborhoodChain_iff.mpr ⟨D.nodupB, D.pairwiseB⟩

/-- The finite vertex set $A$ of the first chain `D.chainA`. -/
def setA : Finset V := D.chainA.toFinset
/-- The finite vertex set $B$ of the second chain `D.chainB`. -/
def setB : Finset V := D.chainB.toFinset
theorem setA_def : D.setA = D.chainA.toFinset := rfl
theorem setB_def : D.setB = D.chainB.toFinset := rfl
@[simp, grind =] theorem mem_setA {v : V} : v ∈ D.setA ↔ v ∈ D.chainA := List.mem_toFinset
@[simp, grind =] theorem mem_setB {v : V} : v ∈ D.setB ↔ v ∈ D.chainB := List.mem_toFinset
@[simp] theorem setA_union_setB : D.setA ∪ D.setB = Finset.univ := D.coverAB
theorem disjoint_setA_setB : Disjoint D.setA D.setB := D.disjointAB
theorem mem_setA_or_mem_setB (v : V) : v ∈ D.setA ∨ v ∈ D.setB :=
  Finset.mem_union.mp (D.setA_union_setB.symm ▸ Finset.mem_univ v)
theorem not_mem_setB_of_mem_setA {v : V} (hv : v ∈ D.setA) : v ∉ D.setB :=
  Finset.disjoint_left.mp D.disjointAB hv
theorem not_mem_setA_of_mem_setB {v : V} (hv : v ∈ D.setB) : v ∉ D.setA :=
  Finset.disjoint_right.mp D.disjointAB hv
theorem mem_setA_iff_not_mem_setB {v : V} : v ∈ D.setA ↔ v ∉ D.setB :=
  ⟨D.not_mem_setB_of_mem_setA, fun h ↦ (D.mem_setA_or_mem_setB v).resolve_right h⟩
theorem mem_setB_iff_not_mem_setA {v : V} : v ∈ D.setB ↔ v ∉ D.setA :=
  ⟨D.not_mem_setA_of_mem_setB, fun h ↦ (D.mem_setA_or_mem_setB v).resolve_left h⟩
@[simp] theorem card_setA : D.setA.card = D.chainA.length := List.toFinset_card_of_nodup D.nodupA
@[simp] theorem card_setB : D.setB.card = D.chainB.length := List.toFinset_card_of_nodup D.nodupB
theorem card_setA_add_card_setB : D.chainA.length + D.chainB.length = Fintype.card V := by
  rw [← D.card_setA, ← D.card_setB, ← Finset.card_union_of_disjoint D.disjoint_setA_setB,
    D.setA_union_setB, Finset.card_univ]

/-- The 0-based position of vertex `v` in `D.chainA`. -/
def indexA (v : V) : ℕ := D.chainA.idxOf v
/-- The 0-based position of vertex `v` in `D.chainB`. -/
def indexB (v : V) : ℕ := D.chainB.idxOf v
theorem indexA_def (v : V) : D.indexA v = D.chainA.idxOf v := rfl
theorem indexB_def (v : V) : D.indexB v = D.chainB.idxOf v := rfl
theorem indexA_lt_length {v : V} (hv : v ∈ D.setA) : D.indexA v < D.chainA.length :=
  List.idxOf_lt_length_of_mem (D.mem_setA.mp hv)
theorem indexB_lt_length {v : V} (hv : v ∈ D.setB) : D.indexB v < D.chainB.length :=
  List.idxOf_lt_length_of_mem (D.mem_setB.mp hv)
@[simp] theorem getElem_indexA {v : V} (hv : v ∈ D.setA) :
    D.chainA[D.indexA v]'(D.indexA_lt_length hv) = v := List.getElem_idxOf (D.indexA_lt_length hv)
@[simp] theorem getElem_indexB {v : V} (hv : v ∈ D.setB) :
    D.chainB[D.indexB v]'(D.indexB_lt_length hv) = v := List.getElem_idxOf (D.indexB_lt_length hv)
@[simp] theorem indexA_getElem {i : ℕ} (hi : i < D.chainA.length) : D.indexA D.chainA[i] = i :=
  D.nodupA.idxOf_getElem i hi
@[simp] theorem indexB_getElem {i : ℕ} (hi : i < D.chainB.length) : D.indexB D.chainB[i] = i :=
  D.nodupB.idxOf_getElem i hi
theorem indexA_inj {u v : V} (hu : u ∈ D.setA) (hv : v ∈ D.setA) :
    D.indexA u = D.indexA v ↔ u = v := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  rw [← D.getElem_indexA hu, ← D.getElem_indexA hv]; simp [h]
theorem indexB_inj {u v : V} (hu : u ∈ D.setB) (hv : v ∈ D.setB) :
    D.indexB u = D.indexB v ↔ u = v := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  rw [← D.getElem_indexB hu, ← D.getElem_indexB hv]; simp [h]
theorem dominates_of_indexA_le {u v : V} (hu : u ∈ D.setA) (hv : v ∈ D.setA)
    (h : D.indexA u ≤ D.indexA v) : Dominates G u v := by
  have hdom := (D.isNeighborhoodChain_chainA).vicinalLe_of_le
    (i := ⟨D.indexA u, D.indexA_lt_length hu⟩) (j := ⟨D.indexA v, D.indexA_lt_length hv⟩) h
  simp only [Fin.getElem_fin] at hdom
  rwa [D.getElem_indexA hu, D.getElem_indexA hv] at hdom
theorem dominates_of_indexB_le {u v : V} (hu : u ∈ D.setB) (hv : v ∈ D.setB)
    (h : D.indexB u ≤ D.indexB v) : Dominates G u v := by
  have hdom := (D.isNeighborhoodChain_chainB).vicinalLe_of_le
    (i := ⟨D.indexB u, D.indexB_lt_length hu⟩) (j := ⟨D.indexB v, D.indexB_lt_length hv⟩) h
  simp only [Fin.getElem_fin] at hdom
  rwa [D.getElem_indexB hu, D.getElem_indexB hv] at hdom

/-- Left-to-right non-strict order on chain $A$ via chain indices. -/
def leA (u v : V) : Prop := D.indexA u ≤ D.indexA v
/-- Left-to-right strict order on chain $A$ via chain indices. -/
def ltA (u v : V) : Prop := D.indexA u < D.indexA v
/-- Left-to-right non-strict order on chain $B$ via chain indices. -/
def leB (u v : V) : Prop := D.indexB u ≤ D.indexB v
/-- Left-to-right strict order on chain $B$ via chain indices. -/
def ltB (u v : V) : Prop := D.indexB u < D.indexB v
@[simp, grind =] theorem leA_iff {u v : V} : D.leA u v ↔ D.indexA u ≤ D.indexA v := Iff.rfl
@[simp, grind =] theorem ltA_iff {u v : V} : D.ltA u v ↔ D.indexA u < D.indexA v := Iff.rfl
@[simp, grind =] theorem leB_iff {u v : V} : D.leB u v ↔ D.indexB u ≤ D.indexB v := Iff.rfl
@[simp, grind =] theorem ltB_iff {u v : V} : D.ltB u v ↔ D.indexB u < D.indexB v := Iff.rfl
theorem dominates_of_leA {u v : V} (hu : u ∈ D.setA) (hv : v ∈ D.setA) (h : D.leA u v) :
    Dominates G u v := D.dominates_of_indexA_le hu hv h
theorem dominates_of_leB {u v : V} (hu : u ∈ D.setB) (hv : v ∈ D.setB) (h : D.leB u v) :
    Dominates G u v := D.dominates_of_indexB_le hu hv h

/-- The subset $I \cap A$ of tokens of configuration `I` placed on chain $A$. -/
def tokensA (I : Finset V) : Finset V := I ∩ D.setA
/-- The subset $I \cap B$ of tokens of configuration `I` placed on chain $B$. -/
def tokensB (I : Finset V) : Finset V := I ∩ D.setB
/-- The number of tokens $\nabla_I(A) = |I \cap A|$ placed on chain $A$. -/
def countA (I : Finset V) : ℕ := (I ∩ D.setA).card
/-- The number of tokens $\nabla_I(B) = |I \cap B|$ placed on chain $B$. -/
def countB (I : Finset V) : ℕ := (I ∩ D.setB).card
theorem tokensA_def (I : Finset V) : D.tokensA I = I ∩ D.setA := rfl
theorem tokensB_def (I : Finset V) : D.tokensB I = I ∩ D.setB := rfl
theorem countA_def (I : Finset V) : D.countA I = (I ∩ D.setA).card := rfl
theorem countB_def (I : Finset V) : D.countB I = (I ∩ D.setB).card := rfl
@[simp] theorem tokensA_union_tokensB (I : Finset V) : D.tokensA I ∪ D.tokensB I = I := by
  simp [tokensA, tokensB, ← Finset.inter_union_distrib_left]
theorem disjoint_tokensA_tokensB (I : Finset V) : Disjoint (D.tokensA I) (D.tokensB I) :=
  D.disjointAB.mono Finset.inter_subset_right Finset.inter_subset_right
@[simp] theorem countA_add_countB (I : Finset V) : D.countA I + D.countB I = I.card := by
  change (D.tokensA I).card + (D.tokensB I).card = I.card
  rw [← Finset.card_union_of_disjoint (D.disjoint_tokensA_tokensB I), D.tokensA_union_tokensB]

end Dilworth2Decomposition

/-- A finite simple graph `G` admits a `Dilworth2Decomposition` if and only if it is a Dilworth-2
graph. -/
theorem nonempty_dilworth2Decomposition_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V} :
    Nonempty (Dilworth2Decomposition G) ↔ IsDilworthKGraph G 2 := by
  rw [isDilworthKGraph_iff]
  constructor
  · rintro ⟨D⟩
    refine ⟨[D.chainA, D.chainB], by simp, ?_, by simp [D.disjointAB], ?_⟩
    · intro L hL; rcases List.mem_cons.mp hL with rfl | hL
      · exact D.isNeighborhoodChain_chainA
      · rcases List.mem_singleton.mp hL with rfl; exact D.isNeighborhoodChain_chainB
    · intro v; rcases D.mem_setA_or_mem_setB v with hvA | hvB
      · exact ⟨D.chainA, by simp, D.mem_setA.mp hvA⟩
      · exact ⟨D.chainB, by simp, D.mem_setB.mp hvB⟩
  · rintro ⟨chains, hlen, hchains, hdisj, hcov⟩
    match chains with
    | [] =>
      refine ⟨⟨[], [], List.nodup_nil, List.nodup_nil, List.Pairwise.nil, List.Pairwise.nil,
        by simp, ?_⟩⟩
      ext v; rcases hcov v with ⟨L, hL, _⟩; cases hL
    | [A] =>
      have hA := hchains A List.mem_cons_self
      refine ⟨⟨A, [], hA.nodup, List.nodup_nil, hA.pairwise, List.Pairwise.nil, by simp, ?_⟩⟩
      ext v; simp only [List.toFinset_nil, Finset.union_empty, List.mem_toFinset, Finset.mem_univ,
        iff_true]
      rcases hcov v with ⟨L, hL, hv⟩; rcases List.mem_singleton.mp hL with rfl; exact hv
    | [A, B] =>
      have hA := hchains A List.mem_cons_self
      have hB := hchains B (List.mem_cons_of_mem A (List.mem_singleton_self B))
      refine ⟨⟨A, B, hA.nodup, hB.nodup, hA.pairwise, hB.pairwise, by simpa using hdisj, ?_⟩⟩
      ext v; simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_univ, iff_true]
      rcases hcov v with ⟨L, hL, hv⟩; rcases List.mem_cons.mp hL with rfl | hL
      · exact Or.inl hv
      · rcases List.mem_singleton.mp hL with rfl; exact Or.inr hv
    | _ :: _ :: _ :: _ => simp only [List.length_cons] at hlen; omega

/-- Every threshold signed representation $(a, S, T)$ induces a valid two-chain Dilworth
decomposition partitioning $V(G)$ into $\{v : a(v) < 0\}$ and $\{v : a(v) \ge 0\}$. -/
theorem IsThresholdSignedRep.exists_dilworth2Decomposition [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {a : V → ℝ} {S T : ℝ} (hrep : IsThresholdSignedRep G a S T) :
    ∃ D : Dilworth2Decomposition G,
      D.setA = Finset.univ.filter (fun v ↦ a v < 0) ∧
      D.setB = Finset.univ.filter (fun v ↦ 0 ≤ a v) := by
  let sA : Finset V := Finset.univ.filter (fun v ↦ a v < 0)
  let sB : Finset V := Finset.univ.filter (fun v ↦ 0 ≤ a v)
  have hchainA : IsNeighborhoodChainSet G sA := fun u hu v hv ↦
    (le_total (a v) (a u)).imp
      (IsThresholdSignedRep.dominates_of_neg_ge hrep (Finset.mem_filter.mp hu).2)
      (IsThresholdSignedRep.dominates_of_neg_ge hrep (Finset.mem_filter.mp hv).2)
  have hchainB : IsNeighborhoodChainSet G sB := fun u hu v hv ↦
    (le_total (a u) (a v)).imp
      (IsThresholdSignedRep.dominates_of_nonneg_le hrep (Finset.mem_filter.mp hu).2)
      (IsThresholdSignedRep.dominates_of_nonneg_le hrep (Finset.mem_filter.mp hv).2)
  rcases isNeighborhoodChainSet_iff_exists_list.mp hchainA with ⟨LA, hLA_set, hLA_chain⟩
  rcases isNeighborhoodChainSet_iff_exists_list.mp hchainB with ⟨LB, hLB_set, hLB_chain⟩
  obtain ⟨hLA_nodup, hLA_pair⟩ := isNeighborhoodChain_iff.mp hLA_chain
  obtain ⟨hLB_nodup, hLB_pair⟩ := isNeighborhoodChain_iff.mp hLB_chain
  have hdisj : Disjoint LA.toFinset LB.toFinset := by
    rw [hLA_set, hLB_set, Finset.disjoint_filter]; intro v _ hlt hle; linarith
  have hcov : LA.toFinset ∪ LB.toFinset = Finset.univ := by
    rw [hLA_set, hLB_set]; ext v
    simp only [sA, sB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact lt_or_ge (a v) 0
  exact ⟨⟨LA, LB, hLA_nodup, hLB_nodup, hLA_pair, hLB_pair, hdisj, hcov⟩, hLA_set, hLB_set⟩

/-- Every threshold signed graph is a Dilworth-2 graph (proved strictly under standard Lean
axioms via `SimpleGraph.IsThresholdSignedGraph.isDilworth2Graph`). -/
theorem IsThresholdSignedGraph.isDilworth2Graph [Finite V] {G : SimpleGraph V}
    (h : IsThresholdSignedGraph G) : IsDilworth2Graph G :=
  SimpleGraph.IsThresholdSignedGraph.isDilworth2Graph h

/-- **Theorem 4** (`prelims.tex:22-24`, Benzaken–Hammer–de Werra 1985, Theorem 1): a finite
simple graph is a threshold signed graph if and only if it is a Dilworth-2 graph. -/
theorem isThresholdSignedGraph_iff_isDilworth2Graph [Finite V] {G : SimpleGraph V} :
    IsThresholdSignedGraph G ↔ IsDilworth2Graph G :=
  PaperLib.SimpleGraph.isThresholdSignedGraph_iff_isDilworth2Graph

/-- A fixed partition $V(G) = X_1 \sqcup \cdots \sqcup X_d$ of a finite simple graph `G` into `d`
disjoint neighborhood-inclusion chains $X_i = (x_{i,1}, \ldots, x_{i,|X_i|})$. -/
structure DilworthDecomposition [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ) where
  /-- The indexed family of `d` neighborhood-inclusion chains $X_1, \ldots, X_d$. -/
  chains : Fin d → List V
  /-- Each chain `chains i` has no duplicate vertices. -/
  nodup : ∀ i : Fin d, (chains i).Nodup
  /-- Vertices in each chain `chains i` are ordered left-to-right by neighborhood domination. -/
  pairwise : ∀ i : Fin d, (chains i).Pairwise (Dominates G)
  /-- Distinct chains have disjoint vertex sets. -/
  disjoint : Pairwise (fun i j : Fin d ↦ Disjoint (chains i).toFinset (chains j).toFinset)
  /-- Every vertex of `G` belongs to at least one chain. -/
  cover : ∀ v : V, ∃ i : Fin d, v ∈ chains i

namespace DilworthDecomposition

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {d : ℕ} (D : DilworthDecomposition G d)

/-- The `i`-th list `D.chains i` is a neighborhood-inclusion chain in `G`. -/
theorem isNeighborhoodChain (i : Fin d) : IsNeighborhoodChain G (D.chains i) :=
  isNeighborhoodChain_iff.mpr ⟨D.nodup i, D.pairwise i⟩

/-- The finite vertex set $X_i$ of the `i`-th chain `D.chains i`. -/
def chainSet (i : Fin d) : Finset V := (D.chains i).toFinset
theorem chainSet_def (i : Fin d) : D.chainSet i = (D.chains i).toFinset := rfl
@[simp, grind =] theorem mem_chainSet {i : Fin d} {v : V} :
    v ∈ D.chainSet i ↔ v ∈ D.chains i := List.mem_toFinset
theorem disjoint_chainSet :
    Pairwise (fun i j : Fin d ↦ Disjoint (D.chainSet i) (D.chainSet j)) := D.disjoint
@[simp] theorem card_chainSet (i : Fin d) : (D.chainSet i).card = (D.chains i).length :=
  List.toFinset_card_of_nodup (D.nodup i)
@[simp] theorem biUnion_chainSet : Finset.univ.biUnion D.chainSet = Finset.univ := by
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_chainSet, iff_true]
  exact D.cover v

/-- Every vertex `v` belongs to a unique chain set `D.chainSet i`. -/
theorem exists_unique_mem_chainSet (v : V) : ∃! i : Fin d, v ∈ D.chainSet i := by
  rcases D.cover v with ⟨i, hi⟩
  refine ⟨i, D.mem_chainSet.mpr hi, fun j hj ↦ ?_⟩
  by_contra hji
  exact Finset.disjoint_left.mp (D.disjoint_chainSet hji) hj (D.mem_chainSet.mpr hi)

/-- The chain lengths sum to $|V(G)|$. -/
theorem sum_length_chains : ∑ i : Fin d, (D.chains i).length = Fintype.card V := by
  calc
    ∑ i : Fin d, (D.chains i).length = ∑ i : Fin d, (D.chainSet i).card := by
      simp [D.card_chainSet]
    _ = (Finset.univ.biUnion D.chainSet).card :=
      (Finset.card_biUnion fun i _ j _ hij ↦ D.disjoint_chainSet hij).symm
    _ = Fintype.card V := by rw [D.biUnion_chainSet, Finset.card_univ]

/-- Each chain has length at most $|V(G)|$. -/
theorem length_chain_le_card_univ (i : Fin d) : (D.chains i).length ≤ Fintype.card V := by
  rw [← D.card_chainSet, ← Finset.card_univ]
  exact Finset.card_le_univ _

/-- The 0-based position of vertex `v` in `D.chains i`. -/
def indexOf (i : Fin d) (v : V) : ℕ := (D.chains i).idxOf v
theorem indexOf_def (i : Fin d) (v : V) : D.indexOf i v = (D.chains i).idxOf v := rfl
theorem indexOf_lt_length {i : Fin d} {v : V} (hv : v ∈ D.chainSet i) :
    D.indexOf i v < (D.chains i).length :=
  List.idxOf_lt_length_of_mem (D.mem_chainSet.mp hv)
@[simp] theorem getElem_indexOf {i : Fin d} {v : V} (hv : v ∈ D.chainSet i) :
    (D.chains i)[D.indexOf i v]'(D.indexOf_lt_length hv) = v :=
  List.getElem_idxOf (D.indexOf_lt_length hv)
@[simp] theorem indexOf_getElem {i : Fin d} {j : ℕ} (hj : j < (D.chains i).length) :
    D.indexOf i (D.chains i)[j] = j :=
  (D.nodup i).idxOf_getElem j hj
theorem indexOf_inj {i : Fin d} {u v : V} (hu : u ∈ D.chainSet i) (hv : v ∈ D.chainSet i) :
    D.indexOf i u = D.indexOf i v ↔ u = v := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  rw [← D.getElem_indexOf hu, ← D.getElem_indexOf hv]; simp [h]
theorem dominates_of_indexOf_le {i : Fin d} {u v : V} (hu : u ∈ D.chainSet i)
    (hv : v ∈ D.chainSet i) (h : D.indexOf i u ≤ D.indexOf i v) : Dominates G u v := by
  have hdom := (D.isNeighborhoodChain i).vicinalLe_of_le
    (i := ⟨D.indexOf i u, D.indexOf_lt_length hu⟩) (j := ⟨D.indexOf i v, D.indexOf_lt_length hv⟩) h
  simp only [Fin.getElem_fin] at hdom
  rwa [D.getElem_indexOf hu, D.getElem_indexOf hv] at hdom

/-- The subset $I \cap X_i$ of tokens of configuration `I` placed on chain $X_i$. -/
def tokensOn (I : Finset V) (i : Fin d) : Finset V := I ∩ D.chainSet i
/-- The number of tokens $\nabla_I(X_i) = |I \cap X_i|$ placed on chain $X_i$. -/
def countOn (I : Finset V) (i : Fin d) : ℕ := (I ∩ D.chainSet i).card
theorem tokensOn_def (I : Finset V) (i : Fin d) : D.tokensOn I i = I ∩ D.chainSet i := rfl
theorem countOn_def (I : Finset V) (i : Fin d) : D.countOn I i = (I ∩ D.chainSet i).card := rfl
@[simp, grind =] theorem mem_tokensOn {I : Finset V} {i : Fin d} {v : V} :
    v ∈ D.tokensOn I i ↔ v ∈ I ∧ v ∈ D.chainSet i := Finset.mem_inter
theorem disjoint_tokensOn (I : Finset V) :
    Pairwise (fun i j : Fin d ↦ Disjoint (D.tokensOn I i) (D.tokensOn I j)) :=
  fun _ _ hij ↦ (D.disjoint_chainSet hij).mono Finset.inter_subset_right Finset.inter_subset_right
@[simp] theorem biUnion_tokensOn (I : Finset V) : Finset.univ.biUnion (D.tokensOn I) = I := by
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_tokensOn]
  constructor
  · rintro ⟨_, hv, _⟩; exact hv
  · intro hv; rcases D.cover v with ⟨i, hi⟩; exact ⟨i, hv, D.mem_chainSet.mpr hi⟩
theorem countOn_le_length (I : Finset V) (i : Fin d) : D.countOn I i ≤ (D.chains i).length := by
  rw [countOn, ← D.card_chainSet]
  exact Finset.card_le_card Finset.inter_subset_right
theorem countOn_le_card (I : Finset V) (i : Fin d) : D.countOn I i ≤ I.card :=
  Finset.card_le_card Finset.inter_subset_left
@[simp] theorem sum_countOn (I : Finset V) : ∑ i : Fin d, D.countOn I i = I.card := by
  have hcard : ∀ i : Fin d, D.countOn I i = (D.tokensOn I i).card := fun _ ↦ rfl
  simp_rw [hcard]
  rw [← Finset.card_biUnion (fun i _ j _ hij ↦ D.disjoint_tokensOn I hij), D.biUnion_tokensOn]

end DilworthDecomposition

/-- A finite simple graph `G` admits a `DilworthDecomposition G d` if and only if it is a
Dilworth-$d$ graph. -/
theorem nonempty_dilworthDecomposition_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {d : ℕ} : Nonempty (DilworthDecomposition G d) ↔ IsDilworthKGraph G d := by
  rw [isDilworthKGraph_iff]
  constructor
  · rintro ⟨D⟩
    refine ⟨List.ofFn D.chains, by simp, ?_, ?_, ?_⟩
    · intro L hL
      rcases List.mem_ofFn.mp hL with ⟨i, rfl⟩
      exact D.isNeighborhoodChain i
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.length_map, List.length_ofFn] at hi hj
      simp only [List.getElem_map, List.getElem_ofFn]
      exact D.disjoint (Fin.ne_of_lt (Fin.mk_lt_mk.mpr hij))
    · intro v
      rcases D.cover v with ⟨i, hi⟩
      exact ⟨D.chains i, List.mem_ofFn.mpr ⟨i, rfl⟩, hi⟩
  · rintro ⟨chains, hlen, hchains, hdisj, hcov⟩
    let chains' : List (List V) := chains ++ List.replicate (d - chains.length) []
    have hlen' : chains'.length = d := by
      simp only [chains', List.length_append, List.length_replicate]; omega
    let f : Fin d → List V := fun i ↦ chains'[i.val]'(by rw [hlen']; exact i.isLt)
    have hf_chain : ∀ i : Fin d, IsNeighborhoodChain G (f i) := by
      intro i
      have hmem : f i ∈ chains' := List.getElem_mem _
      rcases List.mem_append.mp hmem with hi | hi
      · exact hchains (f i) hi
      · rw [List.eq_of_mem_replicate hi]
        exact isNeighborhoodChain_nil G
    refine ⟨⟨f, fun i ↦ (hf_chain i).nodup, fun i ↦ (hf_chain i).pairwise, ?_, ?_⟩⟩
    · intro i j hij
      by_cases hi : i.val < chains.length
      · by_cases hj : j.val < chains.length
        · have hfi : f i = chains[i.val] := List.getElem_append_left hi
          have hfj : f j = chains[j.val] := List.getElem_append_left hj
          rw [hfi, hfj]
          have hpair := List.pairwise_iff_getElem.mp (List.pairwise_map.mp hdisj)
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
          · exact hpair i.val j.val hi hj hlt
          · exact (hpair j.val i.val hj hi hlt).symm
        · have hfj : f j = [] := by
            have hjge : chains.length ≤ j.val := Nat.le_of_not_lt hj
            have h1 : f j =
                (List.replicate (d - chains.length) [])[j.val - chains.length]'(by
                  simp; omega) :=
              List.getElem_append_right hjge
            rw [h1, List.getElem_replicate]
          rw [hfj, List.toFinset_nil]
          exact Finset.disjoint_empty_right _
      · have hfi : f i = [] := by
          have hige : chains.length ≤ i.val := Nat.le_of_not_lt hi
          have h1 : f i =
              (List.replicate (d - chains.length) [])[i.val - chains.length]'(by
                simp; omega) :=
            List.getElem_append_right hige
          rw [h1, List.getElem_replicate]
        rw [hfi, List.toFinset_nil]
        exact Finset.disjoint_empty_left _
    · intro v
      rcases hcov v with ⟨L, hL, hv⟩
      rcases List.mem_iff_getElem.mp hL with ⟨idx, hidx, rfl⟩
      refine ⟨⟨idx, Nat.lt_of_lt_of_le hidx hlen⟩, ?_⟩
      have hfi : f ⟨idx, Nat.lt_of_lt_of_le hidx hlen⟩ = chains[idx] :=
        List.getElem_append_left hidx
      rwa [hfi]

/-! ### 4. Concrete 12-Vertex Benchmark from Figure 1 -/

/-- Rational form of the 12 Figure 1 vertex weights, used to witness computability of adjacency on
`figIntroGraph`. -/
def figIntroWeightsQ : Fin 12 → ℚ :=
  ![4 / 5, 8 / 5, 21 / 10, 27 / 10, 16 / 5, 4, -3 / 5, -6 / 5, -9 / 5, -12 / 5, -16 / 5, -4]

/-- The 12 vertex weights from Figure 1: positive chain $(0.8, 1.6, 2.1, 2.7, 3.2, 4.0)$ on indices
`0..5` and negative chain $(-0.6, -1.2, -1.8, -2.4, -3.2, -4.0)$ on indices `6..11`. -/
noncomputable def figIntroWeights : Fin 12 → ℝ :=
  ![4 / 5, 8 / 5, 21 / 10, 27 / 10, 16 / 5, 4, -3 / 5, -6 / 5, -9 / 5, -12 / 5, -16 / 5, -4]

private theorem figIntroWeights_eq_cast (v : Fin 12) :
    figIntroWeights v = (figIntroWeightsQ v : ℝ) := by
  fin_cases v <;> simp [figIntroWeights, figIntroWeightsQ]

/-- The 12-vertex threshold signed graph from Figure 1 with thresholds $S = 4.5$ and $T = 5$. -/
def figIntroGraph : SimpleGraph (Fin 12) where
  Adj u v := u ≠ v ∧
    (|figIntroWeights u + figIntroWeights v| ≥ 9 / 2 ∨ |figIntroWeights u - figIntroWeights v| ≥ 5)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp (by rw [add_comm]; exact id)
    (by rw [abs_sub_comm]; exact id)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency in `figIntroGraph` is equivalent to the corresponding rational threshold inequality
on `figIntroWeightsQ`. -/
theorem figIntroGraph_adj_iff_rat (u v : Fin 12) :
    figIntroGraph.Adj u v ↔ u ≠ v ∧
      (|figIntroWeightsQ u + figIntroWeightsQ v| ≥ (9 / 2 : ℚ) ∨
        |figIntroWeightsQ u - figIntroWeightsQ v| ≥ (5 : ℚ)) := by
  change (u ≠ v ∧ (|figIntroWeights u + figIntroWeights v| ≥ (9 / 2 : ℝ) ∨
      |figIntroWeights u - figIntroWeights v| ≥ (5 : ℝ))) ↔ _
  rw [figIntroWeights_eq_cast u, figIntroWeights_eq_cast v]
  have h92 : ((9 / 2 : ℚ) : ℝ) = (9 / 2 : ℝ) := by norm_num
  have h5 : ((5 : ℚ) : ℝ) = (5 : ℝ) := by norm_num
  have h1 : (|(figIntroWeightsQ u : ℝ) + (figIntroWeightsQ v : ℝ)| ≥ (9 / 2 : ℝ)) ↔
      (|figIntroWeightsQ u + figIntroWeightsQ v| ≥ (9 / 2 : ℚ)) := by
    rw [← Rat.cast_add, ← Rat.cast_abs, ← h92]; exact Rat.cast_le
  have h2 : (|(figIntroWeightsQ u : ℝ) - (figIntroWeightsQ v : ℝ)| ≥ (5 : ℝ)) ↔
      (|figIntroWeightsQ u - figIntroWeightsQ v| ≥ (5 : ℚ)) := by
    rw [← Rat.cast_sub, ← Rat.cast_abs, ← h5]; exact Rat.cast_le
  rw [h1, h2]

instance instDecidableRelFigIntroGraphAdj : DecidableRel figIntroGraph.Adj :=
  fun u v ↦ decidable_of_iff _ (figIntroGraph_adj_iff_rat u v).symm

/-- The 12-vertex graph `figIntroGraph` has threshold signed representation `figIntroWeights` with
$S = 9/2$, $T = 5$, and $|a(v)| \le 4 < \min(9/2, 5) = 9/2$. -/
theorem isThresholdSignedRep_figIntroGraph :
    IsThresholdSignedRep figIntroGraph figIntroWeights (9 / 2) 5 := by
  refine SimpleGraph.isThresholdSignedRep_iff.mpr
    ⟨by norm_num, by norm_num, ?_, fun _ _ huv ↦ ⟨fun hadj ↦ hadj.2, fun hor ↦ ⟨huv, hor⟩⟩⟩
  intro v; fin_cases v <;> simp [figIntroWeights] <;> norm_num

/-- The 12-vertex graph `figIntroGraph` is a threshold signed graph. -/
theorem isThresholdSignedGraph_figIntroGraph : IsThresholdSignedGraph figIntroGraph :=
  SimpleGraph.IsThresholdSignedRep.isThresholdSignedGraph isThresholdSignedRep_figIntroGraph

/-- The explicit two-chain Dilworth decomposition of `figIntroGraph` with top chain `[0, 1, 2, 3, 4,
5]` and bottom chain `[6, 7, 8, 9, 10, 11]`. -/
def figIntroDecomposition : Dilworth2Decomposition figIntroGraph where
  chainA := [0, 1, 2, 3, 4, 5]
  chainB := [6, 7, 8, 9, 10, 11]
  nodupA := by decide
  nodupB := by decide
  pairwiseA := by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
    repeat' apply And.intro
    all_goals
      apply SimpleGraph.IsThresholdSignedRep.vicinalLe_of_nonneg_le
        isThresholdSignedRep_figIntroGraph <;> simp [figIntroWeights] <;> norm_num
  pairwiseB := by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
    repeat' apply And.intro
    all_goals
      apply SimpleGraph.IsThresholdSignedRep.vicinalLe_of_neg_ge
        isThresholdSignedRep_figIntroGraph <;> simp [figIntroWeights] <;> norm_num
  disjointAB := by decide
  coverAB := by decide

/-- Four vertices $(v_0, v_1, v_2, v_3)$ form an induced path $P_4$ in `G` if they are pairwise
distinct and the only edges among them are $v_0 v_1$, $v_1 v_2$, and $v_2 v_3$. -/
def IsInducedP4 (G : SimpleGraph V) (v₀ v₁ v₂ v₃ : V) : Prop :=
  [v₀, v₁, v₂, v₃].Nodup ∧ G.Adj v₀ v₁ ∧ G.Adj v₁ v₂ ∧ G.Adj v₂ v₃ ∧
    ¬ G.Adj v₀ v₂ ∧ ¬ G.Adj v₀ v₃ ∧ ¬ G.Adj v₁ v₃

/-- The 12-vertex Dilworth-2 graph `figIntroGraph` contains an induced $P_4$ on vertices $(0, 5, 11,
6)$ (corresponding to weights $0.8, 4, -4, -0.6$), witnessing that a Dilworth-2 graph need not be a
cograph. -/
theorem isInducedP4_figIntroGraph : IsInducedP4 figIntroGraph 0 5 11 6 := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [figIntroGraph, figIntroWeights] <;> norm_num

/-- Explicit induced `P₄` embedding (`0 ↦ 0, 1 ↦ 5, 2 ↦ 11, 3 ↦ 6`) into `figIntroGraph`
(`fig-intro.tex:72`). -/
def figIntroPath4Embedding : SimpleGraph.pathGraph 4 ↪g figIntroGraph :=
  let f : Fin 4 → Fin 12 := fun | 0 => 0 | 1 => 5 | 2 => 11 | 3 => 6
  have hp4 := isInducedP4_figIntroGraph
  { toFun := f
    inj' := by decide
    map_rel_iff' := by
      intro i j
      rcases hp4 with ⟨_, h01, h12, h23, hn02, hn03, hn13⟩
      fin_cases i <;> fin_cases j <;>
        first
        | exact iff_of_false (figIntroGraph.loopless.irrefl _) (by decide)
        | exact iff_of_true h01 (by decide)
        | exact iff_of_true h01.symm (by decide)
        | exact iff_of_true h12 (by decide)
        | exact iff_of_true h12.symm (by decide)
        | exact iff_of_true h23 (by decide)
        | exact iff_of_true h23.symm (by decide)
        | exact iff_of_false hn02 (by decide)
        | exact iff_of_false (fun h ↦ hn02 h.symm) (by decide)
        | exact iff_of_false hn03 (by decide)
        | exact iff_of_false (fun h ↦ hn03 h.symm) (by decide)
        | exact iff_of_false hn13 (by decide)
        | exact iff_of_false (fun h ↦ hn13 h.symm) (by decide) }

/-- The 12-vertex Figure 1 graph `figIntroGraph` is not a threshold graph (`fig-intro.tex:72`). -/
theorem not_isThresholdGraph_figIntroGraph : ¬ figIntroGraph.IsThresholdGraph :=
  fun h ↦ h.isEmpty_pathGraph_four_embedding.false figIntroPath4Embedding

/-! ### 5. $k$-Token Reconfiguration Framework -/

/-- A $k$-token configuration on `G` is an independent set $I \subseteq V(G)$ of cardinality $k$. -/
def IsIndepConfig (G : SimpleGraph V) (k : ℕ) (I : Finset V) : Prop :=
  G.IsIndepSet (I : Set V) ∧ I.card = k
theorem isIndepConfig_def (G : SimpleGraph V) (k : ℕ) (I : Finset V) :
    IsIndepConfig G k I = (G.IsIndepSet (I : Set V) ∧ I.card = k) := rfl
@[simp, grind =] theorem isIndepConfig_iff {G : SimpleGraph V} {k : ℕ} {I : Finset V} :
    IsIndepConfig G k I ↔ G.IsIndepSet (I : Set V) ∧ I.card = k := Iff.rfl
theorem IsIndepConfig.isIndepSet {G : SimpleGraph V} {k : ℕ} {I : Finset V}
    (h : IsIndepConfig G k I) : G.IsIndepSet (I : Set V) := h.1
theorem IsIndepConfig.card_eq {G : SimpleGraph V} {k : ℕ} {I : Finset V}
    (h : IsIndepConfig G k I) : I.card = k := h.2

/-- A single Token Jumping reconfiguration step from `I` to `J` moves one token from an occupied
vertex $u \in I$ to an unoccupied vertex $v \notin I$ such that both `I` and $J = (I \setminus
\{u\}) \cup \{v\}$ are independent sets of `G`. -/
def TokenJumpingStep [DecidableEq V] (G : SimpleGraph V) (I J : Finset V) : Prop :=
  G.IsIndepSet (I : Set V) ∧ G.IsIndepSet (J : Set V) ∧ ∃ u ∈ I, ∃ v ∉ I, J = insert v (I.erase u)
theorem tokenJumpingStep_def [DecidableEq V] (G : SimpleGraph V) (I J : Finset V) :
    TokenJumpingStep G I J = (G.IsIndepSet (I : Set V) ∧ G.IsIndepSet (J : Set V) ∧
      ∃ u ∈ I, ∃ v ∉ I, J = insert v (I.erase u)) := rfl
@[simp, grind =] theorem tokenJumpingStep_iff [DecidableEq V] {G : SimpleGraph V} {I J : Finset V} :
    TokenJumpingStep G I J ↔ G.IsIndepSet (I : Set V) ∧ G.IsIndepSet (J : Set V) ∧
      ∃ u ∈ I, ∃ v ∉ I, J = insert v (I.erase u) := Iff.rfl
theorem TokenJumpingStep.isIndepSet_left [DecidableEq V] {G : SimpleGraph V} {I J : Finset V}
    (h : TokenJumpingStep G I J) : G.IsIndepSet (I : Set V) := h.1
theorem TokenJumpingStep.isIndepSet_right [DecidableEq V] {G : SimpleGraph V} {I J : Finset V}
    (h : TokenJumpingStep G I J) : G.IsIndepSet (J : Set V) := h.2.1
theorem TokenJumpingStep.card_eq [DecidableEq V] {G : SimpleGraph V} {I J : Finset V}
    (h : TokenJumpingStep G I J) : I.card = J.card := by
  rcases h with ⟨_, _, u, hu, v, hv, rfl⟩
  have hve : v ∉ I.erase u := fun hmem ↦ hv (Finset.mem_of_mem_erase hmem)
  rw [Finset.card_insert_of_notMem hve, Finset.card_erase_add_one hu]
theorem TokenJumpingStep.ne [DecidableEq V] {G : SimpleGraph V} {I J : Finset V}
    (h : TokenJumpingStep G I J) : I ≠ J := by
  rcases h with ⟨_, _, _, _, v, hv, rfl⟩
  exact fun hIJ ↦ hv (hIJ.symm ▸ Finset.mem_insert_self v _)
@[symm] theorem TokenJumpingStep.symm [DecidableEq V] {G : SimpleGraph V} {I J : Finset V}
    (h : TokenJumpingStep G I J) : TokenJumpingStep G J I := by
  rcases h with ⟨hI, hJ, u, hu, v, hv, rfl⟩
  have hvu : v ≠ u := fun h ↦ hv (h ▸ hu)
  have hve : v ∉ I.erase u := fun hmem ↦ hv (Finset.mem_of_mem_erase hmem)
  refine ⟨hJ, hI, v, Finset.mem_insert_self v (I.erase u), u, by simp [hvu.symm], ?_⟩
  rw [Finset.erase_insert hve, Finset.insert_erase hu]

theorem TokenJumpingStep.symmDiff_eq_of_insert_erase [DecidableEq V] {I : Finset V} {u v : V}
    (hu : u ∈ I) (hv : v ∉ I) : symmDiff I (insert v (I.erase u)) = {u, v} := by
  have hvu : v ≠ u := fun h ↦ hv (h ▸ hu)
  ext x; simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
  constructor
  · rintro (⟨hxI, hxJ⟩ | ⟨rfl | ⟨_, hxI⟩, hxI'⟩)
    · push Not at hxJ; by_cases hxu : x = u
      · exact Or.inl hxu
      · exact (hxJ.2 hxu hxI).elim
    · exact Or.inr rfl
    · exact (hxI' hxI).elim
  · rintro (rfl | rfl)
    · exact Or.inl ⟨hu, by simp [hvu.symm]⟩
    · exact Or.inr ⟨Or.inl rfl, hv⟩
theorem TokenJumpingStep.card_symmDiff [DecidableEq V] {G : SimpleGraph V} {I J : Finset V}
    (h : TokenJumpingStep G I J) : (symmDiff I J).card = 2 := by
  rcases h with ⟨_, _, u, hu, v, hv, rfl⟩
  have huv : u ≠ v := fun h ↦ hv (h ▸ hu)
  rw [TokenJumpingStep.symmDiff_eq_of_insert_erase hu hv, Finset.card_pair huv]

/-- A single Sliding Token reconfiguration step from `I` to `J` moves one token from an occupied
vertex $u \in I$ along an edge $uv \in E(G)$ to an unoccupied neighbor $v \notin I$ such that both
`I` and $J = (I \setminus \{u\}) \cup \{v\}$ are independent sets of `G`. -/
def SlidingTokenStep [DecidableEq V] (G : SimpleGraph V) (I J : Finset V) : Prop :=
  G.IsIndepSet (I : Set V) ∧ G.IsIndepSet (J : Set V) ∧
    ∃ u ∈ I, ∃ v ∉ I, G.Adj u v ∧ J = insert v (I.erase u)
theorem slidingTokenStep_def [DecidableEq V] (G : SimpleGraph V) (I J : Finset V) :
    SlidingTokenStep G I J = (G.IsIndepSet (I : Set V) ∧ G.IsIndepSet (J : Set V) ∧
      ∃ u ∈ I, ∃ v ∉ I, G.Adj u v ∧ J = insert v (I.erase u)) := rfl
@[simp, grind =] theorem slidingTokenStep_iff [DecidableEq V] {G : SimpleGraph V} {I J : Finset V} :
    SlidingTokenStep G I J ↔ G.IsIndepSet (I : Set V) ∧ G.IsIndepSet (J : Set V) ∧
      ∃ u ∈ I, ∃ v ∉ I, G.Adj u v ∧ J = insert v (I.erase u) := Iff.rfl
theorem SlidingTokenStep.isIndepSet_left [DecidableEq V] {G : SimpleGraph V} {I J : Finset V}
    (h : SlidingTokenStep G I J) : G.IsIndepSet (I : Set V) := h.1
theorem SlidingTokenStep.isIndepSet_right [DecidableEq V] {G : SimpleGraph V} {I J : Finset V}
    (h : SlidingTokenStep G I J) : G.IsIndepSet (J : Set V) := h.2.1
theorem SlidingTokenStep.tokenJumpingStep [DecidableEq V] {G : SimpleGraph V} {I J : Finset V}
    (h : SlidingTokenStep G I J) : TokenJumpingStep G I J := by
  rcases h with ⟨hI, hJ, u, hu, v, hv, _, hJeq⟩; exact ⟨hI, hJ, u, hu, v, hv, hJeq⟩
theorem SlidingTokenStep.card_eq [DecidableEq V] {G : SimpleGraph V} {I J : Finset V}
    (h : SlidingTokenStep G I J) : I.card = J.card := h.tokenJumpingStep.card_eq
theorem SlidingTokenStep.ne [DecidableEq V] {G : SimpleGraph V} {I J : Finset V}
    (h : SlidingTokenStep G I J) : I ≠ J := h.tokenJumpingStep.ne
theorem SlidingTokenStep.card_symmDiff [DecidableEq V] {G : SimpleGraph V} {I J : Finset V}
    (h : SlidingTokenStep G I J) : (symmDiff I J).card = 2 := h.tokenJumpingStep.card_symmDiff
@[symm] theorem SlidingTokenStep.symm [DecidableEq V] {G : SimpleGraph V} {I J : Finset V}
    (h : SlidingTokenStep G I J) : SlidingTokenStep G J I := by
  rcases h with ⟨hI, hJ, u, hu, v, hv, hadj, rfl⟩
  have hvu : v ≠ u := fun h ↦ hv (h ▸ hu)
  have hve : v ∉ I.erase u := fun hmem ↦ hv (Finset.mem_of_mem_erase hmem)
  refine ⟨hJ, hI, v, Finset.mem_insert_self v (I.erase u), u, by simp [hvu.symm], hadj.symm, ?_⟩
  rw [Finset.erase_insert hve, Finset.insert_erase hu]

/-- Characterization of `TokenJumpingStep` in terms of `SimpleGraph.TokenJumpStep`. -/
theorem tokenJumpingStep_iff_isIndepSet_and_tokenJumpStep [DecidableEq V] {G : SimpleGraph V}
    {I J : Finset V} :
    TokenJumpingStep G I J ↔
      G.IsIndepSet (I : Set V) ∧ G.IsIndepSet (J : Set V) ∧ SimpleGraph.TokenJumpStep I J := by
  rw [tokenJumpingStep_iff, SimpleGraph.tokenJumpStep_iff]

/-- Characterization of `TokenJumpingStep` in terms of `SimpleGraph.TokenStep G .jumping`. -/
theorem tokenJumpingStep_iff_isIndepSet_and_tokenStep [DecidableEq V] {G : SimpleGraph V}
    {I J : Finset V} :
    TokenJumpingStep G I J ↔
      G.IsIndepSet (I : Set V) ∧ G.IsIndepSet (J : Set V) ∧
        SimpleGraph.TokenStep G .jumping I J := by
  rw [tokenJumpingStep_iff_isIndepSet_and_tokenJumpStep, SimpleGraph.tokenStep_jumping]

/-- Characterization of `SlidingTokenStep` in terms of `SimpleGraph.TokenSlideStep`. -/
theorem slidingTokenStep_iff_isIndepSet_and_tokenSlideStep [DecidableEq V] {G : SimpleGraph V}
    {I J : Finset V} :
    SlidingTokenStep G I J ↔
      G.IsIndepSet (I : Set V) ∧ G.IsIndepSet (J : Set V) ∧
        SimpleGraph.TokenSlideStep G I J := by
  rw [slidingTokenStep_iff, SimpleGraph.tokenSlideStep_iff]

/-- Characterization of `SlidingTokenStep` in terms of `SimpleGraph.TokenStep G .sliding`. -/
theorem slidingTokenStep_iff_isIndepSet_and_tokenStep [DecidableEq V] {G : SimpleGraph V}
    {I J : Finset V} :
    SlidingTokenStep G I J ↔
      G.IsIndepSet (I : Set V) ∧ G.IsIndepSet (J : Set V) ∧
        SimpleGraph.TokenStep G .sliding I J := by
  rw [slidingTokenStep_iff_isIndepSet_and_tokenSlideStep, SimpleGraph.tokenStep_sliding]

private theorem exists_insert_erase_of_card_eq_of_card_symmDiff_eq_two [DecidableEq V]
    {I J : Finset V} (hcard : I.card = J.card) (hsym : (symmDiff I J).card = 2) :
    ∃ u ∈ I, ∃ v ∉ I, J = insert v (I.erase u) ∧ symmDiff I J = {u, v} := by
  have hdisj : Disjoint (I \ J) (J \ I) := Finset.disjoint_left.mpr fun x hx hy ↦
    (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1
  have hsum : (I \ J).card + (J \ I).card = 2 := by
    rw [← Finset.card_union_of_disjoint hdisj]; exact hsym
  have hcard_eq : (I \ J).card = (J \ I).card := by
    have h1 := Finset.card_sdiff_add_card_inter I J
    have h2 := Finset.card_sdiff_add_card_inter J I
    rw [Finset.inter_comm] at h2; omega
  have hIJ1 : (I \ J).card = 1 := by omega
  have hJI1 : (J \ I).card = 1 := by omega
  rcases Finset.card_eq_one.mp hIJ1 with ⟨u, hu_eq⟩
  rcases Finset.card_eq_one.mp hJI1 with ⟨v, hv_eq⟩
  have hu_mem : u ∈ I \ J := hu_eq.symm ▸ Finset.mem_singleton_self u
  have hv_mem : v ∈ J \ I := hv_eq.symm ▸ Finset.mem_singleton_self v
  have huI : u ∈ I := (Finset.mem_sdiff.mp hu_mem).1
  have hvI : v ∉ I := (Finset.mem_sdiff.mp hv_mem).2
  have hJeq : J = insert v (I.erase u) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_erase]
    constructor
    · intro hxJ
      by_cases hxI : x ∈ I
      · right
        refine ⟨?_, hxI⟩
        intro hxu; exact (Finset.mem_sdiff.mp hu_mem).2 (hxu ▸ hxJ)
      · left
        have hxJI : x ∈ J \ I := Finset.mem_sdiff.mpr ⟨hxJ, hxI⟩
        rw [hv_eq] at hxJI; exact Finset.mem_singleton.mp hxJI
    · rintro (rfl | ⟨hxu, hxI⟩)
      · exact (Finset.mem_sdiff.mp hv_mem).1
      · by_contra hxJ
        have hxIJ : x ∈ I \ J := Finset.mem_sdiff.mpr ⟨hxI, hxJ⟩
        rw [hu_eq] at hxIJ; exact hxu (Finset.mem_singleton.mp hxIJ)
  exact ⟨u, huI, v, hvI, hJeq,
    by rw [hJeq, TokenJumpingStep.symmDiff_eq_of_insert_erase huI hvI]⟩

/-- Symmetric-difference characterization of `TokenJumpingStep` matching `intro.tex:6` and
Definition 3 (`prelims.tex:35-37`): for independent sets `I, J` of equal cardinality,
`TokenJumpingStep G I J ↔ (symmDiff I J).card = 2`. -/
theorem tokenJumpingStep_iff_card_symmDiff [DecidableEq V] {G : SimpleGraph V} {I J : Finset V}
    (hI : G.IsIndepSet (I : Set V)) (hJ : G.IsIndepSet (J : Set V)) (hcard : I.card = J.card) :
    TokenJumpingStep G I J ↔ (symmDiff I J).card = 2 := by
  refine ⟨fun h ↦ h.card_symmDiff, fun hsym ↦ ?_⟩
  rcases exists_insert_erase_of_card_eq_of_card_symmDiff_eq_two hcard hsym with
    ⟨u, huI, v, hvI, hJeq, _⟩
  exact ⟨hI, hJ, u, huI, v, hvI, hJeq⟩

/-- Symmetric-difference characterization of `SlidingTokenStep` matching `intro.tex:6` and
Definition 3 (`prelims.tex:35-37`): for independent sets `I, J` of equal cardinality,
`SlidingTokenStep G I J ↔ ∃ u v, G.Adj u v ∧ symmDiff I J = {u, v}`. -/
theorem slidingTokenStep_iff_symmDiff_eq_pair [DecidableEq V] {G : SimpleGraph V} {I J : Finset V}
    (hI : G.IsIndepSet (I : Set V)) (hJ : G.IsIndepSet (J : Set V)) (hcard : I.card = J.card) :
    SlidingTokenStep G I J ↔ ∃ u v : V, G.Adj u v ∧ symmDiff I J = {u, v} := by
  constructor
  · rintro ⟨_, _, u, hu, v, hv, hadj, rfl⟩
    exact ⟨u, v, hadj, TokenJumpingStep.symmDiff_eq_of_insert_erase hu hv⟩
  · rintro ⟨a, b, hadj, hsym⟩
    have hcard2 : (symmDiff I J).card = 2 := by
      rw [hsym, Finset.card_pair (G.ne_of_adj hadj)]
    rcases exists_insert_erase_of_card_eq_of_card_symmDiff_eq_two hcard hcard2 with
      ⟨u, huI, v, hvI, hJeq, huv_sym⟩
    have hpair : ({u, v} : Finset V) = {a, b} := huv_sym.symm.trans hsym
    have huv_ne : u ≠ v := fun h ↦ hvI (h ▸ huI)
    have hu_in : u ∈ ({a, b} : Finset V) := hpair ▸ Finset.mem_insert_self u {v}
    have hv_in : v ∈ ({a, b} : Finset V) :=
      hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in hv_in
    have hadj_uv : G.Adj u v := by
      rcases hu_in with rfl | rfl <;> rcases hv_in with rfl | rfl
      · exact (huv_ne rfl).elim
      · exact hadj
      · exact hadj.symm
      · exact (huv_ne rfl).elim
    exact ⟨hI, hJ, u, huI, v, hvI, hadj_uv, hJeq⟩

/-- Token Jumping reachability $I \leftrightsquigarrow J$: `I` is an independent set of `G` and `J`
is reachable from `I` by a finite sequence of `TokenJumpingStep` moves. -/
def TokenJumpingReachable [DecidableEq V] (G : SimpleGraph V) (I J : Finset V) : Prop :=
  G.IsIndepSet (I : Set V) ∧ Relation.ReflTransGen (TokenJumpingStep G) I J
theorem tokenJumpingReachable_def [DecidableEq V] (G : SimpleGraph V) (I J : Finset V) :
    TokenJumpingReachable G I J =
      (G.IsIndepSet (I : Set V) ∧ Relation.ReflTransGen (TokenJumpingStep G) I J) := rfl
@[simp, grind =] theorem tokenJumpingReachable_iff [DecidableEq V] {G : SimpleGraph V}
    {I J : Finset V} : TokenJumpingReachable G I J ↔
      G.IsIndepSet (I : Set V) ∧ Relation.ReflTransGen (TokenJumpingStep G) I J := Iff.rfl
theorem TokenJumpingReachable.refl [DecidableEq V] {G : SimpleGraph V} {I : Finset V}
    (hI : G.IsIndepSet (I : Set V)) : TokenJumpingReachable G I I :=
  ⟨hI, Relation.ReflTransGen.refl⟩
theorem TokenJumpingStep.tokenJumpingReachable [DecidableEq V] {G : SimpleGraph V} {I J : Finset V}
    (h : TokenJumpingStep G I J) : TokenJumpingReachable G I J :=
  ⟨h.isIndepSet_left, Relation.ReflTransGen.single h⟩
theorem TokenJumpingReachable.isIndepSet_left [DecidableEq V] {G : SimpleGraph V} {I J : Finset V}
    (h : TokenJumpingReachable G I J) : G.IsIndepSet (I : Set V) := h.1
theorem TokenJumpingReachable.isIndepSet_right [DecidableEq V] {G : SimpleGraph V} {I J : Finset V}
    (h : TokenJumpingReachable G I J) : G.IsIndepSet (J : Set V) := by
  rcases h with ⟨hI, hrel⟩; induction hrel with
  | refl => exact hI | tail _ hstep _ => exact hstep.isIndepSet_right
theorem TokenJumpingReachable.card_eq [DecidableEq V] {G : SimpleGraph V} {I J : Finset V}
    (h : TokenJumpingReachable G I J) : I.card = J.card := by
  rcases h with ⟨_, hrel⟩; induction hrel with
  | refl => rfl | tail _ hstep ih => exact ih.trans hstep.card_eq
theorem TokenJumpingReachable.trans [DecidableEq V] {G : SimpleGraph V} {I J K : Finset V}
    (hIJ : TokenJumpingReachable G I J) (hJK : TokenJumpingReachable G J K) :
    TokenJumpingReachable G I K := ⟨hIJ.1, hIJ.2.trans hJK.2⟩
@[symm] theorem TokenJumpingReachable.symm [DecidableEq V] {G : SimpleGraph V} {I J : Finset V}
    (h : TokenJumpingReachable G I J) : TokenJumpingReachable G J I := by
  refine ⟨h.isIndepSet_right, ?_⟩; rcases h with ⟨_, hrel⟩; induction hrel with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact (Relation.ReflTransGen.single hstep.symm).trans ih

/-- Sliding Token reachability $I \leftrightsquigarrow J$: `I` is an independent set of `G` and `J`
is reachable from `I` by a finite sequence of `SlidingTokenStep` moves. -/
def SlidingTokenReachable [DecidableEq V] (G : SimpleGraph V) (I J : Finset V) : Prop :=
  G.IsIndepSet (I : Set V) ∧ Relation.ReflTransGen (SlidingTokenStep G) I J
theorem slidingTokenReachable_def [DecidableEq V] (G : SimpleGraph V) (I J : Finset V) :
    SlidingTokenReachable G I J =
      (G.IsIndepSet (I : Set V) ∧ Relation.ReflTransGen (SlidingTokenStep G) I J) := rfl
@[simp, grind =] theorem slidingTokenReachable_iff [DecidableEq V] {G : SimpleGraph V}
    {I J : Finset V} : SlidingTokenReachable G I J ↔
      G.IsIndepSet (I : Set V) ∧ Relation.ReflTransGen (SlidingTokenStep G) I J := Iff.rfl
theorem SlidingTokenReachable.refl [DecidableEq V] {G : SimpleGraph V} {I : Finset V}
    (hI : G.IsIndepSet (I : Set V)) : SlidingTokenReachable G I I :=
  ⟨hI, Relation.ReflTransGen.refl⟩
theorem SlidingTokenStep.slidingTokenReachable [DecidableEq V] {G : SimpleGraph V} {I J : Finset V}
    (h : SlidingTokenStep G I J) : SlidingTokenReachable G I J :=
  ⟨h.isIndepSet_left, Relation.ReflTransGen.single h⟩
theorem SlidingTokenReachable.isIndepSet_left [DecidableEq V] {G : SimpleGraph V} {I J : Finset V}
    (h : SlidingTokenReachable G I J) : G.IsIndepSet (I : Set V) := h.1
theorem SlidingTokenReachable.isIndepSet_right [DecidableEq V] {G : SimpleGraph V} {I J : Finset V}
    (h : SlidingTokenReachable G I J) : G.IsIndepSet (J : Set V) := by
  rcases h with ⟨hI, hrel⟩; induction hrel with
  | refl => exact hI | tail _ hstep _ => exact hstep.isIndepSet_right
theorem SlidingTokenReachable.tokenJumpingReachable [DecidableEq V] {G : SimpleGraph V}
    {I J : Finset V} (h : SlidingTokenReachable G I J) : TokenJumpingReachable G I J := by
  refine ⟨h.1, ?_⟩; rcases h with ⟨_, hrel⟩; induction hrel with
  | refl => exact .refl | tail _ hstep ih => exact ih.tail hstep.tokenJumpingStep
theorem SlidingTokenReachable.card_eq [DecidableEq V] {G : SimpleGraph V} {I J : Finset V}
    (h : SlidingTokenReachable G I J) : I.card = J.card := h.tokenJumpingReachable.card_eq
theorem SlidingTokenReachable.trans [DecidableEq V] {G : SimpleGraph V} {I J K : Finset V}
    (hIJ : SlidingTokenReachable G I J) (hJK : SlidingTokenReachable G J K) :
    SlidingTokenReachable G I K := ⟨hIJ.1, hIJ.2.trans hJK.2⟩
@[symm] theorem SlidingTokenReachable.symm [DecidableEq V] {G : SimpleGraph V} {I J : Finset V}
    (h : SlidingTokenReachable G I J) : SlidingTokenReachable G J I := by
  refine ⟨h.isIndepSet_right, ?_⟩; rcases h with ⟨_, hrel⟩; induction hrel with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact (Relation.ReflTransGen.single hstep.symm).trans ih

/-- The $k$-token reconfiguration graph $\mathcal{R}_k^{\mathrm{TJ}}(G)$ under Token Jumping, whose
vertices are size-$k$ independent configurations of `G` and whose edges are `TokenJumpingStep`
moves. -/
def tokenJumpingReconfigGraph [DecidableEq V] (G : SimpleGraph V) (k : ℕ) :
    SimpleGraph {I : Finset V // IsIndepConfig G k I} where
  Adj X Y := TokenJumpingStep G X.1 Y.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.ne rfl⟩
@[simp, grind =] theorem tokenJumpingReconfigGraph_adj [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    {X Y : {I : Finset V // IsIndepConfig G k I}} :
    (tokenJumpingReconfigGraph G k).Adj X Y ↔ TokenJumpingStep G X.1 Y.1 := Iff.rfl
@[simp, grind =] theorem tokenJumpingReconfigGraph_reachable_iff [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} {X Y : {I : Finset V // IsIndepConfig G k I}} :
    (tokenJumpingReconfigGraph G k).Reachable X Y ↔ TokenJumpingReachable G X.1 Y.1 := by
  rw [SimpleGraph.reachable_iff_reflTransGen]; constructor
  · intro hrel; refine ⟨X.2.isIndepSet, ?_⟩; induction hrel with
    | refl => exact Relation.ReflTransGen.refl | tail _ hstep ih => exact ih.tail hstep
  · rintro ⟨_, hrel⟩
    have hgen : ∀ (I J : Finset V), Relation.ReflTransGen (TokenJumpingStep G) I J →
        ∀ (hI : IsIndepConfig G k I) (hJ : IsIndepConfig G k J),
          Relation.ReflTransGen (tokenJumpingReconfigGraph G k).Adj ⟨I, hI⟩ ⟨J, hJ⟩ := by
      intro I J hIJ; induction hIJ with
      | refl => intro _ _; exact Relation.ReflTransGen.refl
      | @tail B C hAB hBC ih =>
        intro hI _
        have hcard : B.card = k :=
          (TokenJumpingReachable.card_eq ⟨hI.isIndepSet, hAB⟩).symm.trans hI.card_eq
        exact (ih hI ⟨hBC.isIndepSet_left, hcard⟩).tail hBC
    exact hgen X.1 Y.1 hrel X.2 Y.2

/-- The $k$-token reconfiguration graph $\mathcal{R}_k^{\mathrm{ST}}(G)$ under Sliding Token, whose
vertices are size-$k$ independent configurations of `G` and whose edges are `SlidingTokenStep`
moves. -/
def slidingTokenReconfigGraph [DecidableEq V] (G : SimpleGraph V) (k : ℕ) :
    SimpleGraph {I : Finset V // IsIndepConfig G k I} where
  Adj X Y := SlidingTokenStep G X.1 Y.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.ne rfl⟩
@[simp, grind =] theorem slidingTokenReconfigGraph_adj [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    {X Y : {I : Finset V // IsIndepConfig G k I}} :
    (slidingTokenReconfigGraph G k).Adj X Y ↔ SlidingTokenStep G X.1 Y.1 := Iff.rfl
@[simp, grind =] theorem slidingTokenReconfigGraph_reachable_iff [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} {X Y : {I : Finset V // IsIndepConfig G k I}} :
    (slidingTokenReconfigGraph G k).Reachable X Y ↔ SlidingTokenReachable G X.1 Y.1 := by
  rw [SimpleGraph.reachable_iff_reflTransGen]; constructor
  · intro hrel; refine ⟨X.2.isIndepSet, ?_⟩; induction hrel with
    | refl => exact Relation.ReflTransGen.refl | tail _ hstep ih => exact ih.tail hstep
  · rintro ⟨_, hrel⟩
    have hgen : ∀ (I J : Finset V), Relation.ReflTransGen (SlidingTokenStep G) I J →
        ∀ (hI : IsIndepConfig G k I) (hJ : IsIndepConfig G k J),
          Relation.ReflTransGen (slidingTokenReconfigGraph G k).Adj ⟨I, hI⟩ ⟨J, hJ⟩ := by
      intro I J hIJ; induction hIJ with
      | refl => intro _ _; exact Relation.ReflTransGen.refl
      | @tail B C hAB hBC ih =>
        intro hI _
        have hcard : B.card = k :=
          (SlidingTokenReachable.card_eq ⟨hI.isIndepSet, hAB⟩).symm.trans hI.card_eq
        exact (ih hI ⟨hBC.isIndepSet_left, hcard⟩).tail hBC
    exact hgen X.1 Y.1 hrel X.2 Y.2

/-- The Token Jumping reconfiguration component
$\mathcal{C}(I) = \{J \mid I \leftrightsquigarrow J\}$ of a configuration `I`. -/
def tokenJumpingComponent [DecidableEq V] (G : SimpleGraph V) (I : Finset V) : Set (Finset V) :=
  {J : Finset V | TokenJumpingReachable G I J}
theorem tokenJumpingComponent_def [DecidableEq V] (G : SimpleGraph V) (I : Finset V) :
    tokenJumpingComponent G I = {J : Finset V | TokenJumpingReachable G I J} := rfl
@[simp, grind =] theorem mem_tokenJumpingComponent [DecidableEq V] {G : SimpleGraph V}
    {I J : Finset V} : J ∈ tokenJumpingComponent G I ↔ TokenJumpingReachable G I J := Iff.rfl
theorem self_mem_tokenJumpingComponent [DecidableEq V] {G : SimpleGraph V} {I : Finset V}
    (hI : G.IsIndepSet (I : Set V)) : I ∈ tokenJumpingComponent G I := TokenJumpingReachable.refl hI
theorem tokenJumpingComponent_eq_iff [DecidableEq V] {G : SimpleGraph V} {I J : Finset V}
    (hI : G.IsIndepSet (I : Set V)) :
    tokenJumpingComponent G I = tokenJumpingComponent G J ↔ TokenJumpingReachable G I J := by
  constructor
  · intro heq; exact (heq ▸ self_mem_tokenJumpingComponent hI).symm
  · intro hIJ; ext K; simp only [mem_tokenJumpingComponent]
    exact ⟨fun hIK ↦ hIJ.symm.trans hIK, fun hJK ↦ hIJ.trans hJK⟩

/-- The finite Token Jumping reconfiguration component $\mathcal{C}(I)$ on a finite vertex type. -/
noncomputable def tokenJumpingComponentFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (I : Finset V) : Finset (Finset V) :=
  have := Classical.decPred (TokenJumpingReachable G I)
  Finset.univ.filter (TokenJumpingReachable G I)
@[simp, grind =] theorem mem_tokenJumpingComponentFinset [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {I J : Finset V} :
    J ∈ tokenJumpingComponentFinset G I ↔ TokenJumpingReachable G I J := by
  simp [tokenJumpingComponentFinset]
theorem tokenJumpingComponentFinset_nonempty [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) : (tokenJumpingComponentFinset G I).Nonempty :=
  ⟨I, mem_tokenJumpingComponentFinset.mpr (TokenJumpingReachable.refl hI)⟩

/-- The Sliding Token reconfiguration component
$\mathcal{C}(I) = \{J \mid I \leftrightsquigarrow J\}$ of a configuration `I`. -/
def slidingTokenComponent [DecidableEq V] (G : SimpleGraph V) (I : Finset V) : Set (Finset V) :=
  {J : Finset V | SlidingTokenReachable G I J}
theorem slidingTokenComponent_def [DecidableEq V] (G : SimpleGraph V) (I : Finset V) :
    slidingTokenComponent G I = {J : Finset V | SlidingTokenReachable G I J} := rfl
@[simp, grind =] theorem mem_slidingTokenComponent [DecidableEq V] {G : SimpleGraph V}
    {I J : Finset V} : J ∈ slidingTokenComponent G I ↔ SlidingTokenReachable G I J := Iff.rfl
theorem self_mem_slidingTokenComponent [DecidableEq V] {G : SimpleGraph V} {I : Finset V}
    (hI : G.IsIndepSet (I : Set V)) : I ∈ slidingTokenComponent G I := SlidingTokenReachable.refl hI
theorem slidingTokenComponent_eq_iff [DecidableEq V] {G : SimpleGraph V} {I J : Finset V}
    (hI : G.IsIndepSet (I : Set V)) :
    slidingTokenComponent G I = slidingTokenComponent G J ↔ SlidingTokenReachable G I J := by
  constructor
  · intro heq; exact (heq ▸ self_mem_slidingTokenComponent hI).symm
  · intro hIJ; ext K; simp only [mem_slidingTokenComponent]
    exact ⟨fun hIK ↦ hIJ.symm.trans hIK, fun hJK ↦ hIJ.trans hJK⟩

/-- The finite Sliding Token reconfiguration component $\mathcal{C}(I)$ on a finite vertex type. -/
noncomputable def slidingTokenComponentFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (I : Finset V) : Finset (Finset V) :=
  have := Classical.decPred (SlidingTokenReachable G I)
  Finset.univ.filter (SlidingTokenReachable G I)
@[simp, grind =] theorem mem_slidingTokenComponentFinset [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {I J : Finset V} :
    J ∈ slidingTokenComponentFinset G I ↔ SlidingTokenReachable G I J := by
  simp [slidingTokenComponentFinset]
theorem slidingTokenComponentFinset_nonempty [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) : (slidingTokenComponentFinset G I).Nonempty :=
  ⟨I, mem_slidingTokenComponentFinset.mpr (SlidingTokenReachable.refl hI)⟩

/-- A token at vertex `v ∈ I` is movable in `I` under Token Jumping if there exists a valid one-step
move `TokenJumpingStep G I J` such that `v ∉ J`. -/
def IsMovableTJ [DecidableEq V] (G : SimpleGraph V) (I : Finset V) (v : V) : Prop :=
  v ∈ I ∧ ∃ J : Finset V, TokenJumpingStep G I J ∧ v ∉ J
theorem isMovableTJ_def [DecidableEq V] (G : SimpleGraph V) (I : Finset V) (v : V) :
    IsMovableTJ G I v = (v ∈ I ∧ ∃ J : Finset V, TokenJumpingStep G I J ∧ v ∉ J) := rfl
@[simp, grind =] theorem isMovableTJ_iff [DecidableEq V] {G : SimpleGraph V} {I : Finset V}
    {v : V} : IsMovableTJ G I v ↔ G.IsIndepSet (I : Set V) ∧ v ∈ I ∧
      ∃ u ∉ I, G.IsIndepSet ((insert u (I.erase v) : Finset V) : Set V) := by
  constructor
  · rintro ⟨hv, J, ⟨hI, hJ, w, _, u, hu, rfl⟩, hvJ⟩
    have hvw : v = w := by
      by_contra hne; exact hvJ (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hv⟩))
    subst hvw; exact ⟨hI, hv, u, hu, hJ⟩
  · rintro ⟨hI, hv, u, hu, hJ⟩
    have huv : v ≠ u := fun h ↦ hu (h ▸ hv)
    exact ⟨hv, insert u (I.erase v), ⟨hI, hJ, v, hv, u, hu, rfl⟩, by simp [huv]⟩

/-- A token at vertex `v ∈ I` is movable in `I` under Sliding Token if there exists a valid one-step
move `SlidingTokenStep G I J` such that `v ∉ J`. -/
def IsMovableST [DecidableEq V] (G : SimpleGraph V) (I : Finset V) (v : V) : Prop :=
  v ∈ I ∧ ∃ J : Finset V, SlidingTokenStep G I J ∧ v ∉ J
theorem isMovableST_def [DecidableEq V] (G : SimpleGraph V) (I : Finset V) (v : V) :
    IsMovableST G I v = (v ∈ I ∧ ∃ J : Finset V, SlidingTokenStep G I J ∧ v ∉ J) := rfl
@[simp, grind =] theorem isMovableST_iff [DecidableEq V] {G : SimpleGraph V} {I : Finset V}
    {v : V} : IsMovableST G I v ↔ G.IsIndepSet (I : Set V) ∧ v ∈ I ∧
      ∃ u ∉ I, G.Adj v u ∧ G.IsIndepSet ((insert u (I.erase v) : Finset V) : Set V) := by
  constructor
  · rintro ⟨hv, J, ⟨hI, hJ, w, _, u, hu, hadj, rfl⟩, hvJ⟩
    have hvw : v = w := by
      by_contra hne; exact hvJ (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hv⟩))
    subst hvw; exact ⟨hI, hv, u, hu, hadj, hJ⟩
  · rintro ⟨hI, hv, u, hu, hadj, hJ⟩
    have huv : v ≠ u := fun h ↦ hu (h ▸ hv)
    exact ⟨hv, insert u (I.erase v), ⟨hI, hJ, v, hv, u, hu, hadj, rfl⟩, by simp [huv]⟩
theorem IsMovableST.isMovableTJ [DecidableEq V] {G : SimpleGraph V} {I : Finset V} {v : V}
    (h : IsMovableST G I v) : IsMovableTJ G I v := by
  rcases h with ⟨hv, J, hstep, hvJ⟩; exact ⟨hv, J, hstep.tokenJumpingStep, hvJ⟩

end Papers.arxiv_2607_10629

end
