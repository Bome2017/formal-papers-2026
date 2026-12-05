module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivor van der Hoog, John Iacono, Eva
   Rotenberg, Daniel Rutschmann, "Near-Optimal Working-Set Heaps and Dijkstra on Pointer
   Machines", arXiv:2604.24134, https://arxiv.org/abs/2604.24134. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Dijkstra.ListInstance
public import Mathlib.Basic.Finite.Prod
public import Papers.arxiv_2604_24134.TreeEntropy
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith

/-!
# Instance-Optimal SSSP Lower Bound and Discovery-Tree Realizability

Provides the graph-theoretic and information-theoretic half of Corollary 4 (`cor:dijkstra`,
`main.tex:263-269`) of arXiv:2604.24134 on top of `Cslib.Algorithms.Dijkstra.ListInstance`
(`CslibFrontier`) and `TreeEntropy`:

1. Directed graph topologies `DiGraphTop`, positive integer edge-weightings `PosWeight G`,
   and the canonical weighting functor `G.withWeights w : ListInstance`.
2. Reachability equivalence `dist_ne_top_iff_reachable`: finite shortest-path distance holds
   precisely on `reachableFinset G`.
3. Comparison-based SSSP algorithm model `DecisionTree G` with worst-case running time
   `U(T, G)` over all positive edge-weightings and universal instance optimum `univOpt G = 𝒰(G)`,
   together with the decision-tree lower bound
   `G.n + Nat.log 2 (Fintype.card (RealizableOrder G)) ≤ univOpt G`.
4. Realizability of every linear extension of any rooted discovery tree `DiscoveryTree G` by a
   positive integer edge-weighting (`card_linearExt_le_realizable`).

## Main definitions

* `Papers.arxiv_2604_24134.DiGraphTop`: directed graph topology on `Fin n` with source `s`.
* `Papers.arxiv_2604_24134.PosWeight`: positive integer edge-weighting of `G`.
* `Papers.arxiv_2604_24134.IsDistanceOrder`: vertex permutation sorted by shortest-path distance.
* `Papers.arxiv_2604_24134.DecisionTree`, `Papers.arxiv_2604_24134.univOpt`: comparison-based
  SSSP algorithm model and universal instance-optimal lower bound `𝒰(G)`.
* `Papers.arxiv_2604_24134.RealizableOrder`, `Papers.arxiv_2604_24134.DiscoveryTree`.

## Main results

* `Papers.arxiv_2604_24134.dist_ne_top_iff_reachable`: finite distance iff reachable from `s`.
* `Papers.arxiv_2604_24134.n_add_log_realizable_le_univOpt`:
  `G.n + Nat.log 2 (Fintype.card (RealizableOrder G)) ≤ univOpt G`.
* `Papers.arxiv_2604_24134.card_linearExt_le_realizable`:
  `Fintype.card (LinearExt T.forest Finset.univ) ≤ Fintype.card (RealizableOrder G)`.
-/

public section

namespace Papers.arxiv_2604_24134

open Cslib.Algorithms.Dijkstra TreeEntropy

/-! ### Section 1: Directed graph topologies, positive weightings, and reachability -/

/-- A fixed unweighted directed graph topology on `Fin n` given by adjacency lists, together with
a designated source vertex `source`. -/
structure DiGraphTop where
  /-- Number of vertices `n`. -/
  n : ℕ
  /-- Outgoing neighbor lists. -/
  adj : Fin n → List (Fin n)
  /-- Source vertex `s`. -/
  source : Fin n

/-- Number of directed edges `m = ∑_u |adj u|`. -/
@[expose] def DiGraphTop.m (G : DiGraphTop) : ℕ :=
  ∑ u : Fin G.n, (G.adj u).length

/-- A positive integer edge-weighting of the fixed directed graph topology `G`. -/
structure PosWeight (G : DiGraphTop) where
  /-- Weight of the `i`-th outgoing edge from `u`. -/
  val : (u : Fin G.n) → Fin (G.adj u).length → ℕ
  /-- Every edge weight is strictly positive. -/
  pos : ∀ u i, 0 < val u i

/-- Canonical all-ones positive edge-weighting of `G`. -/
def posWeightOne (G : DiGraphTop) : PosWeight G where
  val _ _ := 1
  pos _ _ := Nat.one_pos

/-- Equip topology `G` with positive edge weights `w` to obtain a canonical
`Cslib.Algorithms.Dijkstra.ListInstance`. -/
@[expose] def DiGraphTop.withWeights (G : DiGraphTop) (w : PosWeight G) : ListInstance where
  n := G.n
  adj u := (List.finRange (G.adj u).length).map fun i => ((G.adj u)[i], w.val u i)
  source := G.source

/-- Weighting a graph preserves its edge count `m`. -/
theorem DiGraphTop.withWeights_m (G : DiGraphTop) (w : PosWeight G) :
    (G.withWeights w).m = G.m := by
  simp only [ListInstance.m, DiGraphTop.withWeights, DiGraphTop.m, List.length_map,
    List.length_finRange]
  rfl

/-- Adjacency-list length is preserved by `withWeights`. -/
theorem DiGraphTop.withWeights_adj_length (G : DiGraphTop) (w : PosWeight G) (u : Fin G.n) :
    ((G.withWeights w).adj u).length = (G.adj u).length := by
  simp [DiGraphTop.withWeights]

/-- Membership characterization for edges in `(G.withWeights w).adj u`. -/
theorem mem_withWeights_adj_iff {G : DiGraphTop} {w : PosWeight G}
    {u v : Fin G.n} {c : ℕ} :
    (v, c) ∈ (G.withWeights w).adj u ↔
      ∃ i : Fin (G.adj u).length, (G.adj u)[i] = v ∧ w.val u i = c := by
  change (v, c) ∈ (List.finRange (G.adj u).length).map (fun i => ((G.adj u)[i], w.val u i)) ↔ _
  simp only [List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq]

/-- Directed reachability from `G.source` to `v` in topology `G`. -/
@[expose] def Reachable (G : DiGraphTop) (v : Fin G.n) : Prop :=
  Relation.ReflTransGen (fun a b => b ∈ G.adj a) G.source v

/-- Finset of vertices reachable from `G.source` in `G`. -/
noncomputable def reachableFinset (G : DiGraphTop) : Finset (Fin G.n) := by
  classical
  exact Finset.univ.filter (Reachable G)

/-- Membership in `reachableFinset G` characterizes directed reachability from `G.source`. -/
theorem mem_reachableFinset_iff {G : DiGraphTop} {v : Fin G.n} :
    v ∈ reachableFinset G ↔ Reachable G v := by
  classical
  simp [reachableFinset]

/-- The source vertex is always reachable. -/
theorem mem_reachableFinset_source (G : DiGraphTop) : G.source ∈ reachableFinset G := by
  classical
  simp only [reachableFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Relation.ReflTransGen.refl

/-- Every directed graph has at least one reachable vertex (the source). -/
theorem card_reachableFinset_pos (G : DiGraphTop) : 0 < (reachableFinset G).card :=
  Finset.card_pos.mpr ⟨G.source, mem_reachableFinset_source G⟩

/-- For any positive edge-weighting `w`, a vertex has finite shortest-path distance from `s`
if and only if it is reachable from `s` in `G`. -/
theorem dist_ne_top_iff_reachable (G : DiGraphTop) (w : PosWeight G) (v : Fin G.n) :
    (G.withWeights w).dist G.source v ≠ ⊤ ↔ Reachable G v := by
  constructor
  · intro hne
    change (⨅ p : Quiver.Path (V := (G.withWeights w).toInstance.Vertex) G.source v,
      p.addWeight (G.withWeights w).toInstance.arrowWeight) ≠ ⊤ at hne
    have hnonempty :
        Nonempty (Quiver.Path (V := (G.withWeights w).toInstance.Vertex) G.source v) := by
      by_contra h
      rw [not_nonempty_iff] at h
      exact hne (iInf_of_empty _)
    obtain ⟨p⟩ := hnonempty
    clear hne
    induction p with
    | nil => exact Relation.ReflTransGen.refl
    | @cons a b p e ih =>
      have hlight : (G.withWeights w).lightest a b = some e.1 := e.2
      have hmem := ((G.withWeights w).lightest_eq_some_iff.mp hlight).1
      obtain ⟨i, hi, _⟩ := mem_withWeights_adj_iff.mp hmem
      exact Relation.ReflTransGen.tail ih (hi ▸ List.getElem_mem i.isLt)
  · intro hreach
    induction hreach with
    | refl =>
      have h0 : (G.withWeights w).dist G.source G.source = 0 :=
        Instance.dist_self (G.withWeights w).toInstance G.source
      rw [h0]
      simp
    | @tail a b _ hab ih =>
      obtain ⟨i, hi⟩ := List.mem_iff_getElem.mp hab
      have hmem : (b, w.val a ⟨i, hi.1⟩) ∈ (G.withWeights w).adj a :=
        mem_withWeights_adj_iff.mpr ⟨⟨i, hi.1⟩, hi.2, rfl⟩
      cases hlight : (G.withWeights w).lightest a b with
      | none =>
        exact absurd hmem ((G.withWeights w).lightest_eq_none_iff.mp hlight (w.val a ⟨i, hi.1⟩))
      | some c =>
        have hle : (G.withWeights w).dist G.source b ≤ (G.withWeights w).dist G.source a + c :=
          Instance.dist_le_edge (G.withWeights w).toInstance hlight
        intro htop
        rw [htop] at hle
        have hlt : (G.withWeights w).dist G.source a + c < ⊤ :=
          ENat.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr ih, ENat.natCast_lt_top c⟩
        exact not_lt_of_ge hle hlt

/-! ### Section 2: Distance orderings and comparison-tree universal lower bound `𝒰(G)` -/

/-- A permutation `ord : Fin G.n ≃ Fin G.n` sorts all vertices of `G` in non-decreasing order of
their shortest-path distance from `G.source` under weighting `w`. -/
@[expose] def IsDistanceOrder (G : DiGraphTop) (w : PosWeight G) (ord : Fin G.n ≃ Fin G.n) : Prop :=
  ∀ i j : Fin G.n, i ≤ j →
    (G.withWeights w).dist G.source (ord i) ≤ (G.withWeights w).dist G.source (ord j)

/-- A comparison-based SSSP algorithm for a fixed graph topology `G`: a finite binary decision tree
querying predicates on the edge weighting `w` and outputting a vertex permutation `ord`. -/
inductive DecisionTree (G : DiGraphTop) where
  | leaf (ord : Fin G.n ≃ Fin G.n) : DecisionTree G
  | branch (test : PosWeight G → Bool) (tTrue tFalse : DecisionTree G) : DecisionTree G

/-- Output permutation computed by `T` on weighting `w`. -/
def DecisionTree.eval {G : DiGraphTop} : DecisionTree G → PosWeight G → (Fin G.n ≃ Fin G.n)
  | .leaf ord, _ => ord
  | .branch test tTrue tFalse, w => if test w then tTrue.eval w else tFalse.eval w

/-- Number of binary decision steps executed by `T` on weighting `w`. -/
def DecisionTree.querySteps {G : DiGraphTop} : DecisionTree G → PosWeight G → ℕ
  | .leaf _, _ => 0
  | .branch test tTrue tFalse, w =>
      1 + if test w then tTrue.querySteps w else tFalse.querySteps w

/-- Worst-case height (depth bound) of `T`. -/
def DecisionTree.height {G : DiGraphTop} : DecisionTree G → ℕ
  | .leaf _ => 0
  | .branch _ tTrue tFalse => 1 + max tTrue.height tFalse.height

private theorem DecisionTree.querySteps_le_height {G : DiGraphTop} (T : DecisionTree G)
    (w : PosWeight G) : T.querySteps w ≤ T.height := by
  induction T with
  | leaf _ => simp [querySteps, height]
  | branch test tT tF ihT ihF =>
    simp only [querySteps, height]
    split_ifs
    · exact Nat.add_le_add_left (le_trans ihT (le_max_left _ _)) 1
    · exact Nat.add_le_add_left (le_trans ihF (le_max_right _ _)) 1

/-- Running time of `T` on weighting `w`: `n` steps to output the sorted vertex permutation plus
the number of binary queries executed on `w`. -/
def DecisionTree.runTime {G : DiGraphTop} (T : DecisionTree G) (w : PosWeight G) : ℕ :=
  G.n + T.querySteps w

/-- Validity of `T`: for every positive edge-weighting `w`, `T.eval w` sorts all vertices by
their exact distance from `G.source`. -/
def DecisionTree.Valid {G : DiGraphTop} (T : DecisionTree G) : Prop :=
  ∀ w : PosWeight G, IsDistanceOrder G w (T.eval w)

/-- Worst-case running time `U(T, G) = max_w T.runTime w` over all positive edge-weightings. -/
noncomputable def DecisionTree.worstCaseTime {G : DiGraphTop} (T : DecisionTree G) : ℕ :=
  sSup { t : ℕ | ∃ w : PosWeight G, T.runTime w = t }

/-- For any weighting `w`, `T.runTime w ≤ T.worstCaseTime`. -/
theorem DecisionTree.runTime_le_worstCaseTime {G : DiGraphTop} (T : DecisionTree G)
    (w : PosWeight G) : T.runTime w ≤ T.worstCaseTime := by
  refine le_csSup ?_ ⟨w, rfl⟩
  refine ⟨G.n + T.height, ?_⟩
  rintro t ⟨w', rfl⟩
  exact Nat.add_le_add_left (T.querySteps_le_height w') G.n

/-- Universal optimal lower bound `𝒰(G) = min_{T valid} U(T, G)` over all valid comparison-based
SSSP algorithms on topology `G`. -/
noncomputable def univOpt (G : DiGraphTop) : ℕ :=
  sInf { u : ℕ | ∃ T : DecisionTree G, T.Valid ∧ T.worstCaseTime = u }

private theorem exists_distanceOrder (G : DiGraphTop) (w : PosWeight G) :
    ∃ ord : Fin G.n ≃ Fin G.n, IsDistanceOrder G w ord := by
  let f : Fin G.n → ℕ∞ := fun v => (G.withWeights w).dist G.source v
  exact ⟨Tuple.sort f, fun i j hij => Tuple.monotone_sort f hij⟩

private theorem exists_valid_decisionTree (G : DiGraphTop) :
    ∃ T : DecisionTree G, T.Valid := by
  classical
  have aux : ∀ (l : List (Fin G.n ≃ Fin G.n)), l ≠ [] →
      ∃ T : DecisionTree G, ∀ w : PosWeight G,
        (∃ ord ∈ l, IsDistanceOrder G w ord) → IsDistanceOrder G w (T.eval w) := by
    intro l
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons ord rest ih =>
      intro _
      cases rest with
      | nil =>
        refine ⟨.leaf ord, fun w ⟨o, ho, hvalid⟩ => ?_⟩
        simp only [List.mem_singleton] at ho
        subst ho; exact hvalid
      | cons ord₂ rest' =>
        obtain ⟨Trest, hTrest⟩ := ih (List.cons_ne_nil _ _)
        refine ⟨.branch (fun w => decide (IsDistanceOrder G w ord)) (.leaf ord) Trest, ?_⟩
        intro w ⟨o, ho, hvalid⟩
        simp only [DecisionTree.eval]
        by_cases hord : IsDistanceOrder G w ord
        · simp only [decide_eq_true_eq.mpr hord, ↓reduceIte]; exact hord
        · simp only [decide_eq_false hord, Bool.false_eq_true, ↓reduceIte]
          apply hTrest w
          rcases List.mem_cons.mp ho with rfl | hmem
          · exact absurd hvalid hord
          · exact ⟨o, hmem, hvalid⟩
  let allPerms : List (Fin G.n ≃ Fin G.n) := (Finset.univ : Finset (Equiv.Perm (Fin G.n))).toList
  have hne : allPerms ≠ [] := by
    intro h
    have hm : Equiv.refl (Fin G.n) ∈ allPerms := by simp [allPerms]
    rw [h] at hm; simp at hm
  obtain ⟨T, hT⟩ := aux allPerms hne
  refine ⟨T, fun w => hT w ?_⟩
  obtain ⟨ord, hord⟩ := exists_distanceOrder G w
  exact ⟨ord, by simp [allPerms], hord⟩

/-- Reachable vertex distance orderings realizable strictly by some positive edge-weighting `w`. -/
@[expose] def RealizableOrder (G : DiGraphTop) : Type :=
  { π : { v : Fin G.n // v ∈ reachableFinset G } ≃ Fin (reachableFinset G).card //
      ∃ w : PosWeight G,
        ∀ u v : { x : Fin G.n // x ∈ reachableFinset G },
          (π u).val < (π v).val →
            (G.withWeights w).dist G.source u.1 < (G.withWeights w).dist G.source v.1 }

/-- `RealizableOrder G` is finite for every graph topology `G`. -/
noncomputable instance instFintypeRealizableOrder (G : DiGraphTop) :
    Fintype (RealizableOrder G) :=
  @Fintype.ofFinite _ (@Finite.of_injective _ _ Equiv.finite_right
    (fun e : RealizableOrder G => e.1) fun _ _ h => Subtype.ext h)

private theorem strictMono_fin_eq_id {k : ℕ} {f : Fin k → Fin k} (hf : StrictMono f) :
    ∀ i : Fin k, f i = i := by
  have hge : ∀ (m : ℕ) (hm : m < k), m ≤ (f ⟨m, hm⟩).val := by
    intro m
    induction m with
    | zero => intro _; exact Nat.zero_le _
    | succ m ih =>
      intro hm
      have h1 := ih (Nat.lt_of_succ_lt hm)
      have h2 : (f ⟨m, Nat.lt_of_succ_lt hm⟩).val < (f ⟨m + 1, hm⟩).val :=
        hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
      omega
  have hle : ∀ (d : ℕ) (m : ℕ) (hm : m < k), k - 1 - m = d → (f ⟨m, hm⟩).val ≤ m := by
    intro d
    induction d with
    | zero =>
      intro m hm hd
      have := (f ⟨m, hm⟩).isLt
      omega
    | succ d ih =>
      intro m hm hd
      have hm1 : m + 1 < k := by omega
      have hnext := ih (m + 1) hm1 (by omega)
      have hlt : (f ⟨m, hm⟩).val < (f ⟨m + 1, hm1⟩).val :=
        hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
      omega
  intro ⟨m, hm⟩
  exact Fin.ext (le_antisymm (hle (k - 1 - m) m hm rfl) (hge m hm))

private theorem card_eval_le_two_pow {G : DiGraphTop} (T : DecisionTree G) :
    ∀ (D : Set (PosWeight G)) (d : ℕ),
      (∀ w ∈ D, T.querySteps w ≤ d) →
      (@Finset.filter (Equiv.Perm (Fin G.n))
        (fun ord : Equiv.Perm (Fin G.n) => ∃ w ∈ D, T.eval w = ord)
        (Classical.decPred _) Finset.univ).card ≤ 2 ^ d := by
  classical
  induction T with
  | leaf ord =>
    intro D d _
    have hsub :
        (Finset.univ.filter fun o : Equiv.Perm (Fin G.n) =>
          ∃ w ∈ D, (DecisionTree.leaf ord).eval w = o) ⊆ {ord} := by
      intro o ho
      rw [Finset.mem_filter] at ho
      obtain ⟨_, _, _, hwo⟩ := ho
      exact Finset.mem_singleton.mpr hwo.symm
    calc (Finset.univ.filter _).card ≤ ({ord} : Finset _).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton ord
      _ ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
  | branch test tT tF ihT ihF =>
    intro D d hd
    by_cases hD : ∃ w₀, w₀ ∈ D
    · obtain ⟨w₀, hw₀⟩ := hD
      have hpos : 1 ≤ d := by
        have hstep := hd w₀ hw₀
        simp only [DecisionTree.querySteps] at hstep
        omega
      rcases d with _ | d'
      · omega
      set DT : Set (PosWeight G) := { w ∈ D | test w = true }
      set DF : Set (PosWeight G) := { w ∈ D | test w = false }
      have hDT : ∀ w ∈ DT, tT.querySteps w ≤ d' := by
        intro w ⟨hwD, hwt⟩
        have hstep := hd w hwD
        simp only [DecisionTree.querySteps, hwt, ↓reduceIte] at hstep
        omega
      have hDF : ∀ w ∈ DF, tF.querySteps w ≤ d' := by
        intro w ⟨hwD, hwf⟩
        have hstep := hd w hwD
        simp only [DecisionTree.querySteps, hwf, Bool.false_eq_true, ↓reduceIte] at hstep
        omega
      have hsub :
          (Finset.univ.filter fun o : Equiv.Perm (Fin G.n) =>
              ∃ w ∈ D, (DecisionTree.branch test tT tF).eval w = o) ⊆
          (Finset.univ.filter fun o : Equiv.Perm (Fin G.n) => ∃ w ∈ DT, tT.eval w = o) ∪
          (Finset.univ.filter fun o : Equiv.Perm (Fin G.n) => ∃ w ∈ DF, tF.eval w = o) := by
        intro o ho
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho
        obtain ⟨w, hwD, hwo⟩ := ho
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        cases htw : test w with
        | true =>
          left
          simp only [DecisionTree.eval, htw, ↓reduceIte] at hwo
          exact ⟨w, ⟨hwD, htw⟩, hwo⟩
        | false =>
          right
          simp only [DecisionTree.eval, htw, Bool.false_eq_true, ↓reduceIte] at hwo
          exact ⟨w, ⟨hwD, htw⟩, hwo⟩
      calc (Finset.univ.filter _).card
          ≤ ((Finset.univ.filter fun o : Equiv.Perm (Fin G.n) => ∃ w ∈ DT, tT.eval w = o) ∪
              (Finset.univ.filter fun o : Equiv.Perm (Fin G.n) => ∃ w ∈ DF, tF.eval w = o)).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.univ.filter fun o : Equiv.Perm (Fin G.n) => ∃ w ∈ DT, tT.eval w = o).card +
              (Finset.univ.filter fun o : Equiv.Perm (Fin G.n) =>
                ∃ w ∈ DF, tF.eval w = o).card :=
            Finset.card_union_le _ _
        _ ≤ 2 ^ d' + 2 ^ d' := Nat.add_le_add (ihT DT d' hDT) (ihF DF d' hDF)
        _ = 2 ^ (d' + 1) := by rw [pow_succ, mul_two]
    · have hemp :
          (Finset.univ.filter fun o : Equiv.Perm (Fin G.n) =>
            ∃ w ∈ D, (DecisionTree.branch test tT tF).eval w = o) = ∅ := by
        ext o
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨w, hwD, _⟩
        exact hD ⟨w, hwD⟩
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le _

private theorem realizableOrder_determined_by_ord {G : DiGraphTop} {w : PosWeight G}
    {ord : Fin G.n ≃ Fin G.n} (hord : IsDistanceOrder G w ord)
    {π : { v : Fin G.n // v ∈ reachableFinset G } ≃ Fin (reachableFinset G).card}
    (hreal : ∀ u v : { x : Fin G.n // x ∈ reachableFinset G },
      (π u).val < (π v).val →
        (G.withWeights w).dist G.source u.1 < (G.withWeights w).dist G.source v.1) :
    ∀ u : { v : Fin G.n // v ∈ reachableFinset G }, (ord.symm u.1).val = (π u).val := by
  classical
  let R := reachableFinset G
  let k := R.card
  have hlt_unreach : ∀ u ∈ R, ∀ z ∉ R, (ord.symm u).val < (ord.symm z).val := by
    intro u hu z hz
    by_contra hge
    have hle : ord.symm z ≤ ord.symm u := Fin.le_def.mpr (by omega)
    have hdist := hord (ord.symm z) (ord.symm u) hle
    simp only [Equiv.apply_symm_apply] at hdist
    have hu_fin : (G.withWeights w).dist G.source u ≠ ⊤ :=
      (dist_ne_top_iff_reachable G w u).mpr (by simpa [R, reachableFinset] using hu)
    have hz_top : (G.withWeights w).dist G.source z = ⊤ := by
      by_contra hne
      apply hz
      simp only [R, reachableFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (dist_ne_top_iff_reachable G w z).mp hne
    rw [hz_top] at hdist
    exact hu_fin (top_unique hdist)
  have hlt_k : ∀ u ∈ R, (ord.symm u).val < k := by
    intro u hu
    by_contra hge
    have hex_unreach : ∃ i : Fin G.n, i.val < k ∧ ord i ∉ R := by
      by_contra hall
      push Not at hall
      set S_lt := (Finset.univ : Finset (Fin G.n)).filter fun i : Fin G.n => i.val < k
      have hk_le : k ≤ G.n := by
        simpa [Fintype.card_fin] using Finset.card_le_univ R
      have hS_card : S_lt.card = k := by
        let emb : Fin k → Fin G.n := fun j => ⟨j.val, lt_of_lt_of_le j.isLt hk_le⟩
        have hemb_inj : Function.Injective emb := fun a b h =>
          Fin.ext (by simpa [emb] using congrArg Fin.val h)
        have hbij : S_lt = Finset.univ.image emb := by
          ext i
          simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb]
          constructor
          · intro hi; exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
          · rintro ⟨j, rfl⟩; exact j.isLt
        rw [hbij, Finset.card_image_of_injective Finset.univ hemb_inj,
          Finset.card_univ, Fintype.card_fin]
      have himg_sub : S_lt.image ord ⊆ R := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        exact hall i (Finset.mem_filter.mp hi).2
      have himg_card : (S_lt.image ord).card = R.card := by
        rw [Finset.card_image_of_injective _ ord.injective, hS_card]
      have himg_eq : S_lt.image ord = R :=
        Finset.eq_of_subset_of_card_le himg_sub (le_of_eq himg_card.symm)
      have hu_img : u ∈ S_lt.image ord := himg_eq ▸ hu
      obtain ⟨i, hi, hiu⟩ := Finset.mem_image.mp hu_img
      have hieq : ord.symm u = i := by rw [← hiu, Equiv.symm_apply_apply]
      have hilt : i.val < k := (Finset.mem_filter.mp hi).2
      omega
    obtain ⟨i, hi_lt, hi_unreach⟩ := hex_unreach
    have hlt := hlt_unreach u hu (ord i) hi_unreach
    rw [Equiv.symm_apply_apply] at hlt
    omega
  let f : Fin k → Fin k := fun i =>
    ⟨(ord.symm (π.symm i).1).val, hlt_k (π.symm i).1 (π.symm i).2⟩
  have hf_strict : StrictMono f := by
    intro i j hij
    change (ord.symm (π.symm i).1).val < (ord.symm (π.symm j).1).val
    have hdist_lt : (G.withWeights w).dist G.source (π.symm i).1 <
        (G.withWeights w).dist G.source (π.symm j).1 := by
      apply hreal (π.symm i) (π.symm j)
      simpa only [Equiv.apply_symm_apply] using Fin.lt_def.mp hij
    by_contra hge
    have hle : ord.symm (π.symm j).1 ≤ ord.symm (π.symm i).1 := Fin.le_def.mpr (by omega)
    have hdist_le := hord _ _ hle
    simp only [Equiv.apply_symm_apply] at hdist_le
    exact not_lt_of_ge hdist_le hdist_lt
  intro u
  have hid := strictMono_fin_eq_id hf_strict (π u)
  have hval := congrArg Fin.val hid
  simpa [f] using hval

/-- **Universal comparison-tree lower bound**: for any fixed graph topology `G`,
`G.n + Nat.log 2 |RealizableOrder G| ≤ univOpt G`. -/
theorem n_add_log_realizable_le_univOpt (G : DiGraphTop) :
    G.n + Nat.log 2 (Fintype.card (RealizableOrder G)) ≤ univOpt G := by
  classical
  have hne : { u : ℕ | ∃ T : DecisionTree G, T.Valid ∧ T.worstCaseTime = u }.Nonempty := by
    obtain ⟨T, hT⟩ := exists_valid_decisionTree G
    exact ⟨T.worstCaseTime, T, hT, rfl⟩
  refine le_csInf hne ?_
  rintro u ⟨T, hTvalid, rfl⟩
  have hn_le : G.n ≤ T.worstCaseTime :=
    le_trans (Nat.le_add_right G.n _) (T.runTime_le_worstCaseTime (posWeightOne G))
  set d := T.worstCaseTime - G.n
  have hq_le : ∀ w ∈ (Set.univ : Set (PosWeight G)), T.querySteps w ≤ d := by
    intro w _
    have hrun := T.runTime_le_worstCaseTime w
    simp only [DecisionTree.runTime] at hrun
    omega
  set outSet := Finset.univ.filter fun ord : Equiv.Perm (Fin G.n) =>
    ∃ w ∈ (Set.univ : Set (PosWeight G)), T.eval w = ord
  have hout_card : outSet.card ≤ 2 ^ d := by
    convert card_eval_le_two_pow T Set.univ d hq_le
  let map : RealizableOrder G → { ord : Equiv.Perm (Fin G.n) // ord ∈ outSet } := fun r =>
    let w := Classical.choose r.2
    ⟨T.eval w, by
      simp only [outSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨w, trivial, rfl⟩⟩
  have hmap_inj : Function.Injective map := by
    intro r₁ r₂ heq
    have hord_eq : T.eval (Classical.choose r₁.2) = T.eval (Classical.choose r₂.2) :=
      congrArg Subtype.val heq
    apply Subtype.ext
    ext u
    have h1 := realizableOrder_determined_by_ord (hTvalid (Classical.choose r₁.2))
      (Classical.choose_spec r₁.2) u
    have h2 := realizableOrder_determined_by_ord (hTvalid (Classical.choose r₂.2))
      (Classical.choose_spec r₂.2) u
    rw [hord_eq] at h1
    exact h1.symm.trans h2
  have hcard_le : Fintype.card (RealizableOrder G) ≤ 2 ^ d := by
    calc Fintype.card (RealizableOrder G)
        ≤ Fintype.card { ord : Equiv.Perm (Fin G.n) // ord ∈ outSet } :=
          Fintype.card_le_of_injective map hmap_inj
      _ = outSet.card := Fintype.card_coe outSet
      _ ≤ 2 ^ d := hout_card
  have hlog_le : Nat.log 2 (Fintype.card (RealizableOrder G)) ≤ d := by
    calc Nat.log 2 (Fintype.card (RealizableOrder G))
        ≤ Nat.log 2 (2 ^ d) := Nat.log_mono_right hcard_le
      _ = d := Nat.log_pow (by norm_num) d
  omega

/-! ### Section 3: Discovery trees and realizability of all their linear extensions -/

/-- A discovery tree rooted at `G.source` spanning `reachableFinset G` in topological order. -/
structure DiscoveryTree (G : DiGraphTop) where
  /-- Bijection indexing reachable vertices in discovery/pop order, with `0 ↦ G.source`. -/
  popOrder : Fin (reachableFinset G).card ≃ { v : Fin G.n // v ∈ reachableFinset G }
  /-- Root vertex at index `0` is `G.source`. -/
  root_eq : popOrder ⟨0, card_reachableFinset_pos G⟩ = ⟨G.source, mem_reachableFinset_source G⟩
  /-- Forest parent map on `Fin k`. -/
  forest : ForestParent (reachableFinset G).card
  /-- Root `0` has no parent. -/
  parent_root : forest.parent ⟨0, card_reachableFinset_pos G⟩ = none
  /-- Every non-root vertex has a parent. -/
  parent_nonroot : ∀ i : Fin (reachableFinset G).card,
    i ≠ ⟨0, card_reachableFinset_pos G⟩ → (forest.parent i).isSome
  /-- Every tree edge `(p(i), i)` is a directed edge of `G`. -/
  edge_mem : ∀ i u, forest.parent i = some u → (popOrder i).1 ∈ G.adj (popOrder u).1

/-- Every linear extension of a discovery tree `T` of `G` is strictly realized as the distance
ordering of `G` under a positive integer edge-weighting; hence
`|LinearExt T.forest Finset.univ| ≤ |RealizableOrder G|`. -/
theorem card_linearExt_le_realizable {G : DiGraphTop} (T : DiscoveryTree G) :
    Fintype.card (LinearExt T.forest Finset.univ) ≤ Fintype.card (RealizableOrder G) := by
  classical
  let R := reachableFinset G
  let k := R.card
  have hk : 0 < k := card_reachableFinset_pos G
  let map : LinearExt T.forest Finset.univ → RealizableOrder G := fun ⟨π, hπ⟩ => by
    let πFin : Fin k ≃ Fin k :=
      (Equiv.subtypeUnivEquiv fun _ : Fin k => Finset.mem_univ _).symm.trans
        (π.trans (finCongr (by simp [k, R])))
    have hπFin_lt : ∀ i u : Fin k, T.forest.parent i = some u → (πFin u).val < (πFin i).val := by
      intro i u hiu
      simp only [πFin, Equiv.trans_apply, Equiv.subtypeUnivEquiv_symm_apply, finCongr_apply,
        Fin.val_cast]
      exact hπ ⟨u, Finset.mem_univ u⟩ ⟨i, Finset.mem_univ i⟩ hiu
    have hπ0 : (πFin ⟨0, hk⟩).val = 0 := by
      by_contra hne
      set j := πFin.symm ⟨0, hk⟩
      have hj_ne : j ≠ ⟨0, hk⟩ := by
        intro hEq
        apply hne
        have : πFin j = ⟨0, hk⟩ := Equiv.apply_symm_apply πFin ⟨0, hk⟩
        rw [hEq] at this
        exact congrArg Fin.val this
      cases hpj : T.forest.parent j with
      | none => have := T.parent_nonroot j hj_ne; simp [hpj] at this
      | some u =>
        have hlt := hπFin_lt j u hpj
        have hj0 : (πFin j).val = 0 := by simp [j]
        omega
    let edgeWt (a b : Fin G.n) : ℕ :=
      if ha : a ∈ R then
        if hb : b ∈ R then
          let i := T.popOrder.symm ⟨b, hb⟩
          let j := T.popOrder.symm ⟨a, ha⟩
          if T.forest.parent i = some j then (πFin i).val - (πFin j).val else k + 1
        else k + 1
      else k + 1
    have hedgeWt_pos : ∀ a b, 0 < edgeWt a b := by
      intro a b
      simp only [edgeWt]
      split_ifs with ha hb hp
      · have hlt := hπFin_lt _ _ hp; omega
      · omega
      · omega
      · omega
    let w : PosWeight G :=
      ⟨fun a idx => edgeWt a (G.adj a)[idx], fun a idx => hedgeWt_pos a _⟩
    have hdist_le : ∀ i : Fin k,
        (G.withWeights w).dist G.source (T.popOrder i).1 ≤ ((πFin i).val : ℕ∞) := by
      intro i
      obtain ⟨m, hm⟩ : ∃ m, i.val = m := ⟨i.val, rfl⟩
      induction m using Nat.strong_induction_on generalizing i with
      | ind m ih =>
        subst hm
        by_cases hi0 : i = ⟨0, hk⟩
        · subst hi0
          rw [T.root_eq, hπ0]
          exact (Instance.dist_self (G.withWeights w).toInstance G.source).le
        · cases hpi : T.forest.parent i with
          | none => have := T.parent_nonroot i hi0; simp [hpi] at this
          | some u =>
            have hiu_lt := T.forest.parent_lt i u hpi
            have ihu := ih u.val hiu_lt u rfl
            have hedge := T.edge_mem i u hpi
            obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hedge
            have hwt_eq : w.val (T.popOrder u).1 ⟨idx, hidx_lt⟩ = (πFin i).val - (πFin u).val := by
              change edgeWt (T.popOrder u).1 (G.adj (T.popOrder u).1)[idx] = _
              rw [hidx_eq]
              simp only [edgeWt, R, (T.popOrder u).2, (T.popOrder i).2, ↓reduceDIte,
                Subtype.coe_eta, Equiv.symm_apply_apply, hpi, ↓reduceIte]
            have hmem : ((T.popOrder i).1, (πFin i).val - (πFin u).val) ∈
                (G.withWeights w).adj (T.popOrder u).1 :=
              mem_withWeights_adj_iff.mpr ⟨⟨idx, hidx_lt⟩, hidx_eq, hwt_eq⟩
            cases hlight : (G.withWeights w).lightest (T.popOrder u).1 (T.popOrder i).1 with
            | none =>
              exact absurd hmem ((G.withWeights w).lightest_eq_none_iff.mp hlight _)
            | some c =>
              have hc_le : c ≤ (πFin i).val - (πFin u).val :=
                ((G.withWeights w).lightest_eq_some_iff.mp hlight).2 _ hmem
              have hstep := Instance.dist_le_edge (G.withWeights w).toInstance hlight
              have hlt_pi := hπFin_lt i u hpi
              calc (G.withWeights w).dist G.source (T.popOrder i).1
                  ≤ (G.withWeights w).dist G.source (T.popOrder u).1 + c := hstep
                _ ≤ ((πFin u).val : ℕ∞) + (((πFin i).val - (πFin u).val : ℕ) : ℕ∞) := by
                    gcongr
                _ = ((πFin i).val : ℕ∞) := by
                    exact_mod_cast Nat.add_sub_of_le (le_of_lt hlt_pi)
    let toFin : (G.withWeights w).toInstance.Vertex → Fin G.n := id
    let srcV : (G.withWeights w).toInstance.Vertex := G.source
    have hpath_ge : ∀ (b : (G.withWeights w).toInstance.Vertex)
        (q : Quiver.Path (V := (G.withWeights w).toInstance.Vertex) srcV b)
        (hb : toFin b ∈ R),
        ((πFin (T.popOrder.symm ⟨toFin b, hb⟩)).val : ℕ∞) ≤
          q.addWeight (G.withWeights w).toInstance.arrowWeight := by
      intro b q
      induction q with
      | nil =>
        intro hb
        have hidx0 : T.popOrder.symm ⟨G.source, hb⟩ = ⟨0, hk⟩ := by
          apply T.popOrder.injective
          rw [Equiv.apply_symm_apply, T.root_eq]
        change ((πFin (T.popOrder.symm ⟨G.source, hb⟩)).val : ℕ∞) ≤ _
        rw [hidx0, hπ0]
        simp
      | @cons a b q e ih =>
        intro hb
        rw [Quiver.Path.addWeight_cons (V := (G.withWeights w).toInstance.Vertex)]
        have ha_reach : Reachable G (toFin a) := by
          have ha_fin : (G.withWeights w).dist G.source (toFin a) ≠ ⊤ := by
            intro htop
            have hle : (G.withWeights w).dist G.source (toFin a) ≤
                q.addWeight (G.withWeights w).toInstance.arrowWeight := iInf_le _ q
            rw [htop] at hle
            have hpath_fin : q.addWeight (G.withWeights w).toInstance.arrowWeight < ⊤ := by
              clear hle htop ih e
              induction q with
              | nil => simp [Quiver.Path.addWeight_nil]
              | cons _ e' ih' =>
                rw [Quiver.Path.addWeight_cons]
                exact ENat.add_lt_top.mpr ⟨ih', ENat.natCast_lt_top _⟩
            exact not_lt_of_ge hle hpath_fin
          exact (dist_ne_top_iff_reachable G w (toFin a)).mp ha_fin
        have haR : toFin a ∈ R := by simp [R, reachableFinset, ha_reach]
        have iha := ih haR
        have hmem_e : (toFin b, e.1) ∈ (G.withWeights w).adj (toFin a) :=
          ((G.withWeights w).lightest_eq_some_iff.mp e.2).1
        obtain ⟨idx, hidx_eq, hwt_eq⟩ := mem_withWeights_adj_iff.mp hmem_e
        have he_val : e.1 = edgeWt (toFin a) (toFin b) := by rw [← hwt_eq, ← hidx_eq]
        change ((πFin (T.popOrder.symm ⟨toFin b, hb⟩)).val : ℕ∞) ≤
          q.addWeight (G.withWeights w).toInstance.arrowWeight + (e.1 : ℕ∞)
        rw [he_val]
        simp only [edgeWt, haR, hb, ↓reduceDIte]
        by_cases hp :
            T.forest.parent (T.popOrder.symm ⟨toFin b, hb⟩) =
              some (T.popOrder.symm ⟨toFin a, haR⟩)
        · simp only [hp, ↓reduceIte]
          have hlt := hπFin_lt _ _ hp
          have hsum : ((πFin (T.popOrder.symm ⟨toFin a, haR⟩)).val : ℕ∞) +
              (((πFin (T.popOrder.symm ⟨toFin b, hb⟩)).val -
                (πFin (T.popOrder.symm ⟨toFin a, haR⟩)).val : ℕ) : ℕ∞) =
              ((πFin (T.popOrder.symm ⟨toFin b, hb⟩)).val : ℕ∞) := by
            exact_mod_cast Nat.add_sub_of_le (le_of_lt hlt)
          rw [← hsum]
          exact add_le_add iha le_rfl
        · simp only [hp, ↓reduceIte]
          have hlt_k : (πFin (T.popOrder.symm ⟨toFin b, hb⟩)).val ≤ k + 1 :=
            le_trans (le_of_lt (πFin _).isLt) (Nat.le_succ k)
          have hcoe :
              ((πFin (T.popOrder.symm ⟨toFin b, hb⟩)).val : ℕ∞) ≤ ((k + 1 : ℕ) : ℕ∞) := by
            exact_mod_cast hlt_k
          exact le_trans hcoe le_add_self
    have hdist_eq : ∀ i : Fin k,
        (G.withWeights w).dist G.source (T.popOrder i).1 = ((πFin i).val : ℕ∞) := by
      intro i
      apply le_antisymm (hdist_le i)
      apply le_iInf
      intro q
      have h := hpath_ge (T.popOrder i).1 q (T.popOrder i).2
      dsimp only [toFin, id] at h
      simpa only [Subtype.coe_eta, Equiv.symm_apply_apply] using h
    refine ⟨T.popOrder.symm.trans πFin, w, fun u v huv => ?_⟩
    have hu := hdist_eq (T.popOrder.symm u)
    have hv := hdist_eq (T.popOrder.symm v)
    simp only [Equiv.apply_symm_apply] at hu hv
    rw [hu, hv]
    exact_mod_cast huv
  have hmap_inj : Function.Injective map := by
    intro ⟨π₁, h₁⟩ ⟨π₂, h₂⟩ heq
    apply Subtype.ext
    ext ⟨i, hi⟩
    have hval := congrArg (fun r : RealizableOrder G => (r.1 (T.popOrder i)).val) heq
    simp only [map, Equiv.trans_apply, Equiv.symm_apply_apply,
      Equiv.subtypeUnivEquiv_symm_apply, finCongr_apply, Fin.val_cast] at hval
    exact hval
  exact Fintype.card_le_of_injective map hmap_inj

end Papers.arxiv_2604_24134
