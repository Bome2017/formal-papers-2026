module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Nurisso, Pierrick Leroy, Giovanni
   Petri, Francesco Vaccarino, "Topology and Geometry of the Learning Space of ReLU Networks:
   Connectivity and Singularities", arXiv:2602.00693 (v1), https://arxiv.org/abs/2602.00693.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_00693.Defs
public import Papers.arxiv_2602_00693.NonEmptiness
public import Papers.arxiv_2602_00693.FlowReduction
public import Papers.arxiv_2602_00693.Connectedness

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Source Discrepancy Witnesses for Section 3.2 and Lemma 1 Case 3

Formal counterexamples verifying the mathematical discrepancies in `arXiv:2602.00693v1` on
genuine `FeedForwardDAG` and `invariantSet` carriers under standard Lean axioms:

1. **Printed sum typo (`main.tex:410–411`)**: `expBalance` has entries `(θe^2 - 6, 1, 3)` whose sum
   over `{2, 3, 4}` is `θe^2 - 2`, differing from the printed `θe^2 - 4` at every `θe : ℝ`.
2. **Upper balance threshold at in-bottleneck `2` (`main.tex:412–415`)**: `2 ∈ inBottlenecks expDAG`
   forces `θe^2 ≤ 6`; e.g., at `θe = 3`, `√2 < 3` yet `invariantSet expDAG (expBalance 3)` is
   disconnected.
3. **Extra edge `(1, 3)` with weight `√3` in `fig2.pdf` d.1**: adding `(1, 3)` with weight `√3`
   (`expFig2Digraph` / `expFig2DAG`) changes the balance at node `3` to `c_3 = 4` (giving total
   balance `θe^2 + 1 > 0`), so the invariant set remains connected even at `θe = 1`.
4. **Lemma 1 proof Case 3 edge-pair witness (`main.tex:828–914`)**: `bottleneckPairDAG` exhibits
   edge `(2, 3)` with `2 ∈ outBottlenecks`, `3 ∈ inBottlenecks`, and
   `inBottlenecks ∩ outBottlenecks = ∅`, showing the printed single-vertex condition
   `v ∈ V_B^- ∩ V_B^+` omits `(u, w) ∈ V_B^+ × V_B^-`, whereas `pureAncestors` of `2` and
   `pureDescendants` of `3` are disjoint.

## Main declarations

- `Papers.arxiv_2602_00693.sum_expBalance_ne_sq_sub_four`
- `Papers.arxiv_2602_00693.not_isConnected_invariantSet_expDAG_three`
- `Papers.arxiv_2602_00693.expFig2Digraph`, `Papers.arxiv_2602_00693.expFig2DAG`
- `Papers.arxiv_2602_00693.expFig2InitWeights`, `Papers.arxiv_2602_00693.expFig2Balance`
- `Papers.arxiv_2602_00693.expFig2InitWeights_mem_invariantSet`
- `Papers.arxiv_2602_00693.isConnected_invariantSet_expFig2DAG_iff`,
  `Papers.arxiv_2602_00693.isConnected_invariantSet_expFig2DAG_one`
- `Papers.arxiv_2602_00693.bottleneckPairDigraph`, `Papers.arxiv_2602_00693.bottleneckPairDAG`
- `Papers.arxiv_2602_00693.bottleneckPair_uncovered_by_single_vertex_case3`
- `Papers.arxiv_2602_00693.disjoint_pureAncestors_pureDescendants_bottleneckPairDAG`
- `Papers.arxiv_2602_00693.isConnected_invariantSet_bottleneckPairDAG_iff`,
  `Papers.arxiv_2602_00693.mem_columnCone_deleteCol_bottleneckPairEdge23`

## Source correspondence

- `main.tex` (`arXiv:2602.00693v1`, L407–415 and L828–914) and
  `Figures/fig2.pdf` (panel `d.1`).

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2602_00693

open Finset Matrix Relation Set

section ExpErrataWitnesses

/-- The sum `(θe^2 - 6) + 1 + 3` of the balance entries in `main.tex:410` is `θe^2 - 2`, which
differs from the printed expression `θe^2 - 4` in `main.tex:411` for every `θe : ℝ`. -/
theorem sum_expBalance_ne_sq_sub_four (θe : ℝ) :
    (∑ u : Hidden expDAG, expBalance θe u) ≠ θe ^ 2 - 4 := by
  rw [sum_expBalance_univ]
  linarith

/-- At `θe = 3` (which satisfies `√2 < 3`), `invariantSet expDAG (expBalance 3)` is nonempty yet
disconnected because `2 ∈ inBottlenecks expDAG` requires `c_2 = θe^2 - 6 ≤ 0`. -/
theorem not_isConnected_invariantSet_expDAG_three :
    (invariantSet expDAG (expBalance 3)).Nonempty ∧
      ¬ IsConnected (invariantSet expDAG (expBalance 3)) := by
  refine ⟨⟨expInitWeights 3, expInitWeights_mem_invariantSet 3⟩, ?_⟩
  rw [isConnected_invariantSet_expDAG_iff]
  norm_num

/-- Seven-edge digraph literally depicted in `Figures/fig2.pdf` panel `d.1` (including the arrow
`(1, 3)` between input `1` and hidden neuron `3`). -/
def expFig2Digraph : Digraph (Fin 6) where
  Adj u v := expDigraph.Adj u v ∨ (u = 1 ∧ v = 3)

@[simp] theorem expFig2Digraph_adj (u v : Fin 6) :
    expFig2Digraph.Adj u v ↔ expDigraph.Adj u v ∨ (u = 1 ∧ v = 3) := by rfl

private lemma transGen_expFig2Digraph_lt {u v : Fin 6} (h : TransGen expFig2Digraph.Adj u v) :
    u.val < v.val := by
  induction h with
  | single huv =>
    rw [expFig2Digraph_adj, expDigraph_adj] at huv
    rcases huv with (h | h | h | h | h | h) | h <;> omega
  | tail _ hyz ih =>
    rw [expFig2Digraph_adj, expDigraph_adj] at hyz
    rcases hyz with (h | h | h | h | h | h) | h <;> omega

/-- Feed-forward DAG for the literal 7-edge diagram in `Figures/fig2.pdf` panel `d.1`. -/
def expFig2DAG : FeedForwardDAG (Fin 6) where
  graph := expFig2Digraph
  inputs := {0, 1}
  outputs := {5}
  acyclic := fun v hv ↦ lt_irrefl v.val (transGen_expFig2Digraph_lt hv)
  disjoint_inputs_outputs := Set.disjoint_left.mpr fun v _ _ ↦ by fin_cases v <;> simp_all
  isSource_of_mem_inputs := fun v _ u hu ↦ by
    rw [expFig2Digraph_adj, expDigraph_adj] at hu
    fin_cases v <;> fin_cases u <;> simp_all
  isSink_of_mem_outputs := fun v _ w hw ↦ by
    rw [expFig2Digraph_adj, expDigraph_adj] at hw
    fin_cases v <;> fin_cases w <;> simp_all
  exists_in_of_mem_hidden := fun v _ _ ↦ by fin_cases v <;> simp_all
  exists_out_of_mem_hidden := fun v _ _ ↦ by fin_cases v <;> simp_all

@[simp] theorem expFig2DAG_graph : expFig2DAG.graph = expFig2Digraph := by rfl
@[simp] theorem expFig2DAG_inputs : expFig2DAG.inputs = ({0, 1} : Set (Fin 6)) := by rfl
@[simp] theorem expFig2DAG_outputs : expFig2DAG.outputs = ({5} : Set (Fin 6)) := by rfl

/-- Hidden neurons of `expFig2DAG`. -/
def expFig2Hidden2 : Hidden expFig2DAG := ⟨2, by simp, by simp⟩
/-- Hidden neuron `3` of `expFig2DAG`. -/
def expFig2Hidden3 : Hidden expFig2DAG := ⟨3, by simp, by simp⟩
/-- Hidden neuron `4` of `expFig2DAG`. -/
def expFig2Hidden4 : Hidden expFig2DAG := ⟨4, by simp, by simp⟩

@[simp] theorem expFig2Hidden2_val : expFig2Hidden2.val = 2 := by rfl
@[simp] theorem expFig2Hidden3_val : expFig2Hidden3.val = 3 := by rfl
@[simp] theorem expFig2Hidden4_val : expFig2Hidden4.val = 4 := by rfl

private lemma expFig2Hidden_cases (v : Hidden expFig2DAG) :
    v = expFig2Hidden2 ∨ v = expFig2Hidden3 ∨ v = expFig2Hidden4 := by
  rcases v with ⟨⟨k, hk⟩, h1, h2⟩
  change (⟨k, hk⟩ : Fin 6) ∉ ({0, 1} : Set (Fin 6)) at h1
  change (⟨k, hk⟩ : Fin 6) ∉ ({5} : Set (Fin 6)) at h2
  interval_cases k
  · exact (h1 (Or.inl rfl)).elim
  · exact (h1 (Or.inr rfl)).elim
  · left; rfl
  · right; left; rfl
  · right; right; rfl
  · exact (h2 rfl).elim

/-- The seven directed edges of `expFig2DAG`, including `expFig2Edge13` (`(1, 3)`). -/
def expFig2Edge03 : Edge expFig2DAG := ⟨0, 3, by simp⟩
/-- Edge `(1, 2)` of `expFig2DAG`. -/
def expFig2Edge12 : Edge expFig2DAG := ⟨1, 2, by simp⟩
/-- Extra edge `(1, 3)` drawn in `Figures/fig2.pdf` panel `d.1`. -/
def expFig2Edge13 : Edge expFig2DAG := ⟨1, 3, by simp⟩
/-- Edge `(2, 3)` of `expFig2DAG`. -/
def expFig2Edge23 : Edge expFig2DAG := ⟨2, 3, by simp⟩
/-- Edge `(2, 4)` of `expFig2DAG`. -/
def expFig2Edge24 : Edge expFig2DAG := ⟨2, 4, by simp⟩
/-- Edge `(3, 4)` of `expFig2DAG`. -/
def expFig2Edge34 : Edge expFig2DAG := ⟨3, 4, by simp⟩
/-- Edge `(4, 5)` of `expFig2DAG`. -/
def expFig2Edge45 : Edge expFig2DAG := ⟨4, 5, by simp⟩

@[simp] theorem expFig2Edge03_src : expFig2Edge03.src = 0 := by rfl
@[simp] theorem expFig2Edge03_dst : expFig2Edge03.dst = 3 := by rfl
@[simp] theorem expFig2Edge12_src : expFig2Edge12.src = 1 := by rfl
@[simp] theorem expFig2Edge12_dst : expFig2Edge12.dst = 2 := by rfl
@[simp] theorem expFig2Edge13_src : expFig2Edge13.src = 1 := by rfl
@[simp] theorem expFig2Edge13_dst : expFig2Edge13.dst = 3 := by rfl
@[simp] theorem expFig2Edge23_src : expFig2Edge23.src = 2 := by rfl
@[simp] theorem expFig2Edge23_dst : expFig2Edge23.dst = 3 := by rfl
@[simp] theorem expFig2Edge24_src : expFig2Edge24.src = 2 := by rfl
@[simp] theorem expFig2Edge24_dst : expFig2Edge24.dst = 4 := by rfl
@[simp] theorem expFig2Edge34_src : expFig2Edge34.src = 3 := by rfl
@[simp] theorem expFig2Edge34_dst : expFig2Edge34.dst = 4 := by rfl
@[simp] theorem expFig2Edge45_src : expFig2Edge45.src = 4 := by rfl
@[simp] theorem expFig2Edge45_dst : expFig2Edge45.dst = 5 := by rfl

private lemma expFig2Edge_cases (e : Edge expFig2DAG) :
    e = expFig2Edge03 ∨ e = expFig2Edge12 ∨ e = expFig2Edge13 ∨ e = expFig2Edge23 ∨
      e = expFig2Edge24 ∨ e = expFig2Edge34 ∨ e = expFig2Edge45 := by
  rcases e with ⟨s, d, h⟩; change expFig2Digraph.Adj s d at h
  fin_cases s <;> fin_cases d <;>
    simp [expFig2Edge03, expFig2Edge12, expFig2Edge13, expFig2Edge23,
      expFig2Edge24, expFig2Edge34, expFig2Edge45] at h ⊢

private def expFig2EdgeEquiv : Fin 7 ≃ Edge expFig2DAG where
  toFun | 0 => expFig2Edge03 | 1 => expFig2Edge12 | 2 => expFig2Edge13
        | 3 => expFig2Edge23 | 4 => expFig2Edge24 | 5 => expFig2Edge34 | 6 => expFig2Edge45
  invFun e := if e.src = 0 then 0 else if e.src = 1 ∧ e.dst = 2 then 1
    else if e.src = 1 then 2 else if e.src = 2 ∧ e.dst = 3 then 3
    else if e.src = 2 then 4 else if e.src = 3 then 5 else 6
  left_inv i := by fin_cases i <;> decide
  right_inv e := by
    rcases expFig2Edge_cases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private lemma sum_expFig2Edge (g : Edge expFig2DAG → ℝ) : (∑ e : Edge expFig2DAG, g e) =
    g expFig2Edge03 + g expFig2Edge12 + g expFig2Edge13 + g expFig2Edge23 +
      g expFig2Edge24 + g expFig2Edge34 + g expFig2Edge45 := by
  rw [← Equiv.sum_comp expFig2EdgeEquiv g, Fin.sum_univ_seven]; simp [expFig2EdgeEquiv]

private def expFig2HiddenEquiv : Fin 3 ≃ Hidden expFig2DAG where
  toFun | 0 => expFig2Hidden2 | 1 => expFig2Hidden3 | 2 => expFig2Hidden4
  invFun v := if v.val = 2 then 0 else if v.val = 3 then 1 else 2
  left_inv i := by fin_cases i <;> decide
  right_inv v := by rcases expFig2Hidden_cases v with rfl | rfl | rfl <;> rfl

private lemma sum_expFig2Hidden (g : Hidden expFig2DAG → ℝ) :
    (∑ v : Hidden expFig2DAG, g v) = g expFig2Hidden2 + g expFig2Hidden3 + g expFig2Hidden4 := by
  rw [← Equiv.sum_comp expFig2HiddenEquiv g, Fin.sum_univ_three]; simp [expFig2HiddenEquiv]

/-- Weights literally displayed on the 7-edge diagram of `Figures/fig2.pdf` panel `d.1`
(`1` on `(0,3)`, `θe` on `(1,2)`, `√3` on `(1,3), (2,3), (2,4), (3,4), (4,5)`). -/
noncomputable def expFig2InitWeights (θe : ℝ) : Edge expFig2DAG → ℝ := fun e ↦
  if e.src = 0 then 1 else if e.src = 1 ∧ e.dst = 2 then θe else Real.sqrt 3

@[simp] theorem expFig2InitWeights_03 (θe : ℝ) :
    expFig2InitWeights θe expFig2Edge03 = 1 := by rfl
@[simp] theorem expFig2InitWeights_12 (θe : ℝ) :
    expFig2InitWeights θe expFig2Edge12 = θe := by rfl
@[simp] theorem expFig2InitWeights_13 (θe : ℝ) :
    expFig2InitWeights θe expFig2Edge13 = Real.sqrt 3 := by rfl
@[simp] theorem expFig2InitWeights_23 (θe : ℝ) :
    expFig2InitWeights θe expFig2Edge23 = Real.sqrt 3 := by rfl
@[simp] theorem expFig2InitWeights_24 (θe : ℝ) :
    expFig2InitWeights θe expFig2Edge24 = Real.sqrt 3 := by rfl
@[simp] theorem expFig2InitWeights_34 (θe : ℝ) :
    expFig2InitWeights θe expFig2Edge34 = Real.sqrt 3 := by rfl
@[simp] theorem expFig2InitWeights_45 (θe : ℝ) :
    expFig2InitWeights θe expFig2Edge45 = Real.sqrt 3 := by rfl

/-- Exact balance vector `(θe^2 - 6, 4, 3)` induced by the 7-edge weights `expFig2InitWeights`. -/
def expFig2Balance (θe : ℝ) : Hidden expFig2DAG → ℝ := fun v ↦
  if v.val = 2 then θe ^ 2 - 6 else if v.val = 3 then 4 else 3

@[simp] theorem expFig2Balance_2 (θe : ℝ) : expFig2Balance θe expFig2Hidden2 = θe ^ 2 - 6 := by
  rfl
@[simp] theorem expFig2Balance_3 (θe : ℝ) : expFig2Balance θe expFig2Hidden3 = 4 := by rfl
@[simp] theorem expFig2Balance_4 (θe : ℝ) : expFig2Balance θe expFig2Hidden4 = 3 := by rfl

/-- In the literal 7-edge diagram `expFig2DAG`, `expFig2InitWeights θe` produces
`c = (θe^2 - 6, 4, 3)` (so `c_3 = 4` rather than `c_3 = 1`). -/
theorem expFig2InitWeights_mem_invariantSet (θe : ℝ) :
    expFig2InitWeights θe ∈ invariantSet expFig2DAG (expFig2Balance θe) := by
  rw [mem_invariantSet_iff_neuronInner]
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  intro v; rcases expFig2Hidden_cases v with rfl | rfl | rfl
  · rw [neuronInner_def, sum_expFig2Edge]; simp [fullIncidenceMatrix_apply, hsq]; ring
  · rw [neuronInner_def, sum_expFig2Edge]; simp [fullIncidenceMatrix_apply, hsq]; norm_num
  · rw [neuronInner_def, sum_expFig2Edge]; simp [fullIncidenceMatrix_apply, hsq]

private lemma inBottlenecks_expFig2DAG : inBottlenecks expFig2DAG = {expFig2Hidden2} := by
  ext v; rw [mem_inBottlenecks_iff, Set.mem_singleton_iff, Digraph.inDegree_def]
  rcases expFig2Hidden_cases v with rfl | rfl | rfl
  · have hin : expFig2DAG.graph.inNeighborSet expFig2Hidden2.val = {1} := by
      ext u; fin_cases u <;> simp [Digraph.mem_inNeighborSet_iff]
    rw [hin, Set.ncard_singleton]; exact iff_of_true rfl rfl
  · have hin : expFig2DAG.graph.inNeighborSet expFig2Hidden3.val = {0, 1, 2} := by
      ext u; fin_cases u <;> simp [Digraph.mem_inNeighborSet_iff]
    rw [hin]
    have hcard : ({0, 1, 2} : Set (Fin 6)).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by decide)]
    rw [hcard]; simp [Hidden.ext_iff]
  · have hin : expFig2DAG.graph.inNeighborSet expFig2Hidden4.val = {2, 3} := by
      ext u; fin_cases u <;> simp [Digraph.mem_inNeighborSet_iff]
    rw [hin, Set.ncard_pair (by decide)]; simp [Hidden.ext_iff]

private lemma outBottlenecks_expFig2DAG :
    outBottlenecks expFig2DAG = {expFig2Hidden3, expFig2Hidden4} := by
  ext v; rw [mem_outBottlenecks_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    Digraph.outDegree_def]
  rcases expFig2Hidden_cases v with rfl | rfl | rfl
  · have hout : expFig2DAG.graph.outNeighborSet expFig2Hidden2.val = {3, 4} := by
      ext w; fin_cases w <;> simp [Digraph.mem_outNeighborSet_iff]
    rw [hout, Set.ncard_pair (by decide)]; simp [Hidden.ext_iff]
  · have hout : expFig2DAG.graph.outNeighborSet expFig2Hidden3.val = {4} := by
      ext w; fin_cases w <;> simp [Digraph.mem_outNeighborSet_iff]
    rw [hout, Set.ncard_singleton]; exact iff_of_true rfl (Or.inl rfl)
  · have hout : expFig2DAG.graph.outNeighborSet expFig2Hidden4.val = {5} := by
      ext w; fin_cases w <;> simp [Digraph.mem_outNeighborSet_iff]
    rw [hout, Set.ncard_singleton]; exact iff_of_true rfl (Or.inr rfl)

private lemma pureDescendants_expFig2Hidden2 :
    pureDescendants expFig2DAG expFig2Hidden2 = {expFig2Hidden2} := by
  ext v; rw [Set.mem_singleton_iff]; constructor
  · intro hv; obtain ⟨_, hwalk⟩ := (mem_pureDescendants_iff).mp hv
    rcases expFig2Hidden_cases v with rfl | rfl | rfl
    · rfl
    · have hmem := hwalk 0 (by simp) ((TauCeti.ArrowWalk.nil 0).cons ⟨by simp⟩ :
        TauCeti.ArrowWalk expFig2DAG.graph.AdjHom 0 expFig2Hidden3.val)
      simp only [TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil,
        List.concat_eq_append, List.mem_append, List.mem_singleton] at hmem
      exact absurd hmem (by decide)
    · have hmem := hwalk 0 (by simp)
        ((((TauCeti.ArrowWalk.nil 0).cons ⟨by simp⟩ :
          TauCeti.ArrowWalk expFig2DAG.graph.AdjHom 0 (3 : Fin 6))).cons ⟨by simp⟩ :
          TauCeti.ArrowWalk expFig2DAG.graph.AdjHom 0 expFig2Hidden4.val)
      simp only [TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil,
        List.concat_eq_append, List.mem_append, List.mem_singleton] at hmem
      exact absurd hmem (by decide)
  · rintro rfl; exact self_mem_pureDescendants expFig2DAG expFig2Hidden2

private lemma pureAncestors_expFig2Hidden3 :
    pureAncestors expFig2DAG expFig2Hidden3 = {expFig2Hidden3} := by
  ext v; rw [Set.mem_singleton_iff]; constructor
  · intro hv; obtain ⟨hreach, hwalk⟩ := (mem_pureAncestors_iff).mp hv
    rcases expFig2Hidden_cases v with rfl | rfl | rfl
    · have hmem := hwalk 5 (by simp)
        ((((TauCeti.ArrowWalk.nil expFig2Hidden2.val).cons ⟨by simp⟩ :
          TauCeti.ArrowWalk expFig2DAG.graph.AdjHom expFig2Hidden2.val (4 : Fin 6))).cons
            ⟨by simp⟩ : TauCeti.ArrowWalk expFig2DAG.graph.AdjHom expFig2Hidden2.val 5)
      simp only [TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil,
        List.concat_eq_append, List.mem_append, List.mem_singleton] at hmem
      exact absurd hmem (by decide)
    · rfl
    · rcases reflTransGen_iff_eq_or_transGen.mp hreach with h | h
      · simp at h
      · have hlt := transGen_expFig2Digraph_lt h; simp at hlt
  · rintro rfl; exact self_mem_pureAncestors expFig2DAG expFig2Hidden3

private lemma expFig2Hidden4_mem_walk_to_5 {a : Fin 6} (ha : a ≠ 5)
    (p : TauCeti.ArrowWalk expFig2DAG.graph.AdjHom a 5) :
    expFig2Hidden4.val ∈ TauCeti.ArrowWalk.vertices p := by
  cases p with
  | nil => exact (ha rfl).elim
  | @cons y _ q arr =>
    have hy4 : y = 4 := by have h := arr.down; fin_cases y <;> simp at h ⊢
    subst hy4; rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
    exact Or.inl (mem_walkVertices_end expFig2DAG.graph q)

private lemma pureAncestors_expFig2Hidden4 :
    pureAncestors expFig2DAG expFig2Hidden4 = {expFig2Hidden2, expFig2Hidden3, expFig2Hidden4} := by
  ext v; rw [Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff]; constructor
  · intro _; exact expFig2Hidden_cases v
  · intro h; refine (mem_pureAncestors_iff).mpr ⟨?_, fun t ht p ↦ ?_⟩
    · rcases h with rfl | rfl | rfl
      · exact ReflTransGen.single (by simp)
      · exact ReflTransGen.single (by simp)
      · exact ReflTransGen.refl
    · change t ∈ ({5} : Set (Fin 6)) at ht; rw [Set.mem_singleton_iff] at ht; subst ht
      exact expFig2Hidden4_mem_walk_to_5 (by rcases h with rfl | rfl | rfl <;> decide) p

private lemma isForwardStable_expFig2Hidden4_iff (T : Set (Hidden expFig2DAG)) :
    IsForwardStable expFig2DAG expFig2Hidden4 T ↔
      T = ∅ ∨ T = {expFig2Hidden4} ∨ T = {expFig2Hidden3, expFig2Hidden4} ∨
        T = {expFig2Hidden2, expFig2Hidden3, expFig2Hidden4} := by
  rw [isForwardStable_def, pureAncestors_expFig2Hidden4]; constructor
  · rintro ⟨_, hfwd⟩
    by_cases h2 : expFig2Hidden2 ∈ T
    · obtain ⟨w3, hw3, hv3⟩ := hfwd _ h2 (by simp [Hidden.ext_iff]) 3 (by simp)
      obtain ⟨w4, hw4, hv4⟩ := hfwd _ h2 (by simp [Hidden.ext_iff]) 4 (by simp)
      have h3 : expFig2Hidden3 ∈ T := (Hidden.ext hv3 : w3 = expFig2Hidden3) ▸ hw3
      have h4 : expFig2Hidden4 ∈ T := (Hidden.ext hv4 : w4 = expFig2Hidden4) ▸ hw4
      right; right; right; ext x; rcases expFig2Hidden_cases x with rfl | rfl | rfl <;> simp [*]
    · by_cases h3 : expFig2Hidden3 ∈ T
      · obtain ⟨w4, hw4, hv4⟩ := hfwd _ h3 (by simp [Hidden.ext_iff]) 4 (by simp)
        have h4 : expFig2Hidden4 ∈ T := (Hidden.ext hv4 : w4 = expFig2Hidden4) ▸ hw4
        right; right; left; ext x
        rcases expFig2Hidden_cases x with rfl | rfl | rfl <;> simp [*, Hidden.ext_iff]
      · by_cases h4 : expFig2Hidden4 ∈ T
        · right; left; ext x
          rcases expFig2Hidden_cases x with rfl | rfl | rfl <;> simp [*, Hidden.ext_iff]
        · left; ext x; rcases expFig2Hidden_cases x with rfl | rfl | rfl <;> simp [*]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨Set.empty_subset _, fun _ hu ↦ hu.elim⟩
    · exact ⟨by simp, fun _ hu hne ↦ (hne hu).elim⟩
    · refine ⟨by simp, fun u hu hne w hadj ↦ ?_⟩
      rcases hu with rfl | rfl
      · rw [expFig2DAG_graph, expFig2Digraph_adj, expDigraph_adj] at hadj
        fin_cases w <;> simp at hadj; exact ⟨_, .inr rfl, rfl⟩
      · exact (hne rfl).elim
    · refine ⟨Subset.rfl, fun u _ hne w hadj ↦ ?_⟩
      rcases expFig2Hidden_cases u with rfl | rfl | rfl
      · rw [expFig2DAG_graph, expFig2Digraph_adj, expDigraph_adj] at hadj
        fin_cases w <;> simp at hadj
        · exact ⟨_, .inr (.inl rfl), rfl⟩
        · exact ⟨_, .inr (.inr rfl), rfl⟩
      · rw [expFig2DAG_graph, expFig2Digraph_adj, expDigraph_adj] at hadj
        fin_cases w <;> simp at hadj; exact ⟨_, .inr (.inr rfl), rfl⟩
      · exact (hne rfl).elim

/-- On the literal 7-edge diagram `expFig2DAG`, total balance over `{2, 3, 4}` is `θe^2 + 1 > 0`,
so `invariantSet expFig2DAG (expFig2Balance θe)` is connected iff `θe^2 ≤ 6` (in particular, it
is still connected at `θe = 1`, unlike the 6-edge model in `main.tex:410–415`). -/
theorem isConnected_invariantSet_expFig2DAG_iff (θe : ℝ) :
    IsConnected (invariantSet expFig2DAG (expFig2Balance θe)) ↔ θe ^ 2 ≤ 6 := by
  rw [isConnected_invariantSet_iff_finset, outBottlenecks_expFig2DAG, inBottlenecks_expFig2DAG]
  have huniv : ({expFig2Hidden2, expFig2Hidden3, expFig2Hidden4} :
      Finset (Hidden expFig2DAG)) = Finset.univ := by
    ext v; simp [expFig2Hidden_cases v]
  have h34 : expFig2Hidden3 ≠ expFig2Hidden4 := by simp [Hidden.ext_iff]
  have hsum : (∑ u : Hidden expFig2DAG, expFig2Balance θe u) = θe ^ 2 + 1 := by
    rw [sum_expFig2Hidden, expFig2Balance_2, expFig2Balance_3, expFig2Balance_4]; ring
  constructor
  · rintro ⟨_, hin⟩
    have h2 := hin expFig2Hidden2 rfl {expFig2Hidden2} ((isBackwardStable_def _ _ _).mpr
      ⟨by rw [Finset.coe_singleton, pureDescendants_expFig2Hidden2],
        fun _ hx hne ↦ (hne (by simpa using hx)).elim⟩)
    rw [Finset.sum_singleton, expFig2Balance_2] at h2; linarith
  · intro hhi; refine ⟨fun v hv T hT ↦ ?_, fun v hv T hT ↦ ?_⟩
    · rcases hv with rfl | rfl
      · have hsub : T ⊆ {expFig2Hidden3} := fun x hx ↦ by
          have hx' := ((isForwardStable_def _ _ _).mp hT).1 hx
          rw [pureAncestors_expFig2Hidden3] at hx'; simpa using hx'
        rcases Finset.subset_singleton_iff.mp hsub with rfl | rfl <;> simp
      · rcases (isForwardStable_expFig2Hidden4_iff (T : Set _)).mp hT with h | h | h | h
        · rw [Finset.coe_eq_empty.mp h, Finset.sum_empty]
        · rw [Finset.coe_eq_singleton.mp h, Finset.sum_singleton, expFig2Balance_4]; norm_num
        · have hpair : T = {expFig2Hidden3, expFig2Hidden4} :=
            Finset.coe_injective (by simpa using h)
          rw [hpair, Finset.sum_pair h34, expFig2Balance_3, expFig2Balance_4]; norm_num
        · have hall : T = {expFig2Hidden2, expFig2Hidden3, expFig2Hidden4} :=
            Finset.coe_injective (by simpa using h)
          rw [hall, huniv, hsum]; positivity
    · rw [Set.mem_singleton_iff] at hv; subst hv
      have hsub : T ⊆ {expFig2Hidden2} := fun x hx ↦ by
        have hx' := ((isBackwardStable_def _ _ _).mp hT).1 hx
        rw [pureDescendants_expFig2Hidden2] at hx'; simpa using hx'
      rcases Finset.subset_singleton_iff.mp hsub with rfl | rfl <;> simp [hhi]

/-- Specifically, at `θe = 1`, the literal 7-edge diagram `expFig2DAG` from `Figures/fig2.pdf`
panel `d.1` has a connected invariant set. -/
theorem isConnected_invariantSet_expFig2DAG_one :
    IsConnected (invariantSet expFig2DAG (expFig2Balance 1)) := by
  rw [isConnected_invariantSet_expFig2DAG_iff]; norm_num

end ExpErrataWitnesses

section BottleneckPairWitness

/-- Four-layer digraph `0, 1 → 2 → 3 → 4, 5` exhibiting an edge `(2, 3)` from an out-bottleneck
`2 ∈ V_B^+ \ V_B^-` to a distinct in-bottleneck `3 ∈ V_B^- \ V_B^+` with `V_B^- ∩ V_B^+ = ∅`. -/
def bottleneckPairDigraph : Digraph (Fin 6) where
  Adj u v := (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨
    (u = 3 ∧ v = 4) ∨ (u = 3 ∧ v = 5)

@[simp] theorem bottleneckPairDigraph_adj (u v : Fin 6) :
    bottleneckPairDigraph.Adj u v ↔
      (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨
        (u = 3 ∧ v = 4) ∨ (u = 3 ∧ v = 5) := by
  rfl

private lemma transGen_bottleneckPairDigraph_lt {u v : Fin 6}
    (h : TransGen bottleneckPairDigraph.Adj u v) : u.val < v.val := by
  induction h with
  | single huv =>
    rw [bottleneckPairDigraph_adj] at huv
    rcases huv with h | h | h | h | h <;> omega
  | tail _ hyz ih =>
    rw [bottleneckPairDigraph_adj] at hyz
    rcases hyz with h | h | h | h | h <;> omega

private lemma reflTransGen_bottleneckPairDigraph_le {u v : Fin 6}
    (h : ReflTransGen bottleneckPairDigraph.Adj u v) : u.val ≤ v.val := by
  induction h with
  | refl => exact le_rfl
  | tail _ hyz ih =>
    rw [bottleneckPairDigraph_adj] at hyz
    rcases hyz with h | h | h | h | h <;> omega

/-- Four-layer feed-forward DAG `0, 1 → 2 → 3 → 4, 5` with inputs `{0, 1}` and outputs
`{4, 5}`. -/
def bottleneckPairDAG : FeedForwardDAG (Fin 6) where
  graph := bottleneckPairDigraph
  inputs := {0, 1}
  outputs := {4, 5}
  acyclic := fun v hv ↦ lt_irrefl v.val (transGen_bottleneckPairDigraph_lt hv)
  disjoint_inputs_outputs := Set.disjoint_left.mpr fun v _ _ ↦ by fin_cases v <;> simp_all
  isSource_of_mem_inputs := fun v _ u hu ↦ by
    rw [bottleneckPairDigraph_adj] at hu
    fin_cases v <;> fin_cases u <;> simp_all
  isSink_of_mem_outputs := fun v _ w hw ↦ by
    rw [bottleneckPairDigraph_adj] at hw
    fin_cases v <;> fin_cases w <;> simp_all
  exists_in_of_mem_hidden := fun v _ _ ↦ by fin_cases v <;> simp_all
  exists_out_of_mem_hidden := fun v _ _ ↦ by fin_cases v <;> simp_all

@[simp] theorem bottleneckPairDAG_graph : bottleneckPairDAG.graph = bottleneckPairDigraph := by
  rfl

@[simp] theorem bottleneckPairDAG_inputs : bottleneckPairDAG.inputs = ({0, 1} : Set (Fin 6)) := by
  rfl

@[simp] theorem bottleneckPairDAG_outputs :
    bottleneckPairDAG.outputs = ({4, 5} : Set (Fin 6)) := by
  rfl

/-- Hidden neuron `2` of `bottleneckPairDAG` (out-bottleneck, not in-bottleneck). -/
def bottleneckPairHidden2 : Hidden bottleneckPairDAG := ⟨2, by simp, by simp⟩

/-- Hidden neuron `3` of `bottleneckPairDAG` (in-bottleneck, not out-bottleneck). -/
def bottleneckPairHidden3 : Hidden bottleneckPairDAG := ⟨3, by simp, by simp⟩

/-- Edge `(2, 3)` connecting out-bottleneck `2` to distinct in-bottleneck `3`. -/
def bottleneckPairEdge23 : Edge bottleneckPairDAG := ⟨2, 3, by simp⟩

@[simp] theorem bottleneckPairHidden2_val : bottleneckPairHidden2.val = 2 := by rfl
@[simp] theorem bottleneckPairHidden3_val : bottleneckPairHidden3.val = 3 := by rfl
@[simp] theorem bottleneckPairEdge23_src : bottleneckPairEdge23.src = 2 := by rfl
@[simp] theorem bottleneckPairEdge23_dst : bottleneckPairEdge23.dst = 3 := by rfl

private lemma bottleneckPairHidden_cases (v : Hidden bottleneckPairDAG) :
    v = bottleneckPairHidden2 ∨ v = bottleneckPairHidden3 := by
  rcases v with ⟨⟨k, hk⟩, h1, h2⟩
  change (⟨k, hk⟩ : Fin 6) ∉ ({0, 1} : Set (Fin 6)) at h1
  change (⟨k, hk⟩ : Fin 6) ∉ ({4, 5} : Set (Fin 6)) at h2
  interval_cases k
  · exact (h1 (Or.inl rfl)).elim
  · exact (h1 (Or.inr rfl)).elim
  · left; rfl
  · right; rfl
  · exact (h2 (Or.inl rfl)).elim
  · exact (h2 (Or.inr rfl)).elim

private lemma inBottlenecks_bottleneckPairDAG :
    inBottlenecks bottleneckPairDAG = {bottleneckPairHidden3} := by
  ext v; rw [mem_inBottlenecks_iff, Set.mem_singleton_iff, Digraph.inDegree_def]
  rcases bottleneckPairHidden_cases v with rfl | rfl
  · have hin : bottleneckPairDAG.graph.inNeighborSet bottleneckPairHidden2.val = {0, 1} := by
      ext u; fin_cases u <;> simp [Digraph.mem_inNeighborSet_iff]
    rw [hin, Set.ncard_pair (by decide)]; simp [Hidden.ext_iff]
  · have hin : bottleneckPairDAG.graph.inNeighborSet bottleneckPairHidden3.val = {2} := by
      ext u; fin_cases u <;> simp [Digraph.mem_inNeighborSet_iff]
    rw [hin, Set.ncard_singleton]; exact iff_of_true rfl rfl

private lemma outBottlenecks_bottleneckPairDAG :
    outBottlenecks bottleneckPairDAG = {bottleneckPairHidden2} := by
  ext v; rw [mem_outBottlenecks_iff, Set.mem_singleton_iff, Digraph.outDegree_def]
  rcases bottleneckPairHidden_cases v with rfl | rfl
  · have hout : bottleneckPairDAG.graph.outNeighborSet bottleneckPairHidden2.val = {3} := by
      ext w; fin_cases w <;> simp [Digraph.mem_outNeighborSet_iff]
    rw [hout, Set.ncard_singleton]; exact iff_of_true rfl rfl
  · have hout : bottleneckPairDAG.graph.outNeighborSet bottleneckPairHidden3.val = {4, 5} := by
      ext w; fin_cases w <;> simp [Digraph.mem_outNeighborSet_iff]
    rw [hout, Set.ncard_pair (by decide)]; simp [Hidden.ext_iff]

private lemma pureAncestors_bottleneckPairHidden2 :
    pureAncestors bottleneckPairDAG bottleneckPairHidden2 = {bottleneckPairHidden2} := by
  ext v; constructor
  · intro hv
    rcases bottleneckPairHidden_cases v with rfl | rfl
    · exact rfl
    · have hle := reflTransGen_bottleneckPairDigraph_le (mem_pureAncestors_iff.mp hv).1
      simp at hle
  · rintro rfl; exact self_mem_pureAncestors bottleneckPairDAG bottleneckPairHidden2

private lemma pureDescendants_bottleneckPairHidden3 :
    pureDescendants bottleneckPairDAG bottleneckPairHidden3 = {bottleneckPairHidden3} := by
  ext v; constructor
  · intro hv
    rcases bottleneckPairHidden_cases v with rfl | rfl
    · have hle := reflTransGen_bottleneckPairDigraph_le (mem_pureDescendants_iff.mp hv).1
      simp at hle
    · exact rfl
  · rintro rfl; exact self_mem_pureDescendants bottleneckPairDAG bottleneckPairHidden3

/-- Disproof of the literal Case 3 vertex-intersection description in Lemma 1 (`main.tex:914`):
in `bottleneckPairDAG`, edge `(2, 3)` joins `2 ∈ outBottlenecks` to `3 ∈ inBottlenecks` (not
covered by Case 1 or Case 2), yet `2 ∉ inBottlenecks`, `3 ∉ outBottlenecks`, and
`inBottlenecks ∩ outBottlenecks = ∅`. -/
theorem bottleneckPair_uncovered_by_single_vertex_case3 :
    bottleneckPairEdge23.src = bottleneckPairHidden2.val ∧
    bottleneckPairEdge23.dst = bottleneckPairHidden3.val ∧
    bottleneckPairHidden2 ∈ outBottlenecks bottleneckPairDAG ∧
    bottleneckPairHidden3 ∈ inBottlenecks bottleneckPairDAG ∧
    bottleneckPairHidden2 ∉ inBottlenecks bottleneckPairDAG ∧
    bottleneckPairHidden3 ∉ outBottlenecks bottleneckPairDAG ∧
    inBottlenecks bottleneckPairDAG ∩ outBottlenecks bottleneckPairDAG = ∅ := by
  rw [inBottlenecks_bottleneckPairDAG, outBottlenecks_bottleneckPairDAG]
  have hne : bottleneckPairHidden2 ≠ bottleneckPairHidden3 := by simp [Hidden.ext_iff]
  refine ⟨rfl, rfl, rfl, rfl, fun h ↦ hne h, fun h ↦ hne h.symm, ?_⟩
  ext v; simp [hne]

/-- Sharp Case 3 disjointness on `bottleneckPairDAG` (`disjoint_pureAncestors_pureDescendants`):
`\overline{\mathrm{Anc}}(2)` and `\overline{\mathrm{Desc}}(3)` are disjoint across edge
`(2, 3)`. -/
theorem disjoint_pureAncestors_pureDescendants_bottleneckPairDAG :
    Disjoint (pureAncestors bottleneckPairDAG bottleneckPairHidden2)
      (pureDescendants bottleneckPairDAG bottleneckPairHidden3) :=
  disjoint_pureAncestors_pureDescendants bottleneckPairDAG bottleneckPairEdge23
    bottleneckPairHidden2 bottleneckPairHidden3 rfl rfl

/-- Exact connectedness threshold on `bottleneckPairDAG`: `invariantSet bottleneckPairDAG c` is
connected iff `0 ≤ c 2` and `c 3 ≤ 0`. -/
theorem isConnected_invariantSet_bottleneckPairDAG_iff
    (c : Hidden bottleneckPairDAG → ℝ) :
    IsConnected (invariantSet bottleneckPairDAG c) ↔
      0 ≤ c bottleneckPairHidden2 ∧ c bottleneckPairHidden3 ≤ 0 := by
  rw [isConnected_invariantSet_iff_finset, outBottlenecks_bottleneckPairDAG,
    inBottlenecks_bottleneckPairDAG]
  constructor
  · rintro ⟨hout, hin⟩
    have h2 := hout bottleneckPairHidden2 rfl {bottleneckPairHidden2}
      ((isForwardStable_def _ _ _).mpr
        ⟨by rw [Finset.coe_singleton, pureAncestors_bottleneckPairHidden2],
          fun _ hx hne ↦ (hne (by simpa using hx)).elim⟩)
    have h3 := hin bottleneckPairHidden3 rfl {bottleneckPairHidden3}
      ((isBackwardStable_def _ _ _).mpr
        ⟨by rw [Finset.coe_singleton, pureDescendants_bottleneckPairHidden3],
          fun _ hx hne ↦ (hne (by simpa using hx)).elim⟩)
    rw [Finset.sum_singleton] at h2 h3; exact ⟨h2, h3⟩
  · rintro ⟨h2, h3⟩
    refine ⟨fun v hv T hT ↦ ?_, fun v hv T hT ↦ ?_⟩
    · rw [Set.mem_singleton_iff] at hv; subst hv
      have hsub : T ⊆ {bottleneckPairHidden2} := fun x hx ↦ by
        have hx' := ((isForwardStable_def _ _ _).mp hT).1 hx
        rw [pureAncestors_bottleneckPairHidden2] at hx'; simpa using hx'
      rcases Finset.subset_singleton_iff.mp hsub with rfl | rfl <;> simp [h2]
    · rw [Set.mem_singleton_iff] at hv; subst hv
      have hsub : T ⊆ {bottleneckPairHidden3} := fun x hx ↦ by
        have hx' := ((isBackwardStable_def _ _ _).mp hT).1 hx
        rw [pureDescendants_bottleneckPairHidden3] at hx'; simpa using hx'
      rcases Finset.subset_singleton_iff.mp hsub with rfl | rfl <;> simp [h3]

/-- Consequently, when `0 ≤ c 2` and `c 3 ≤ 0`, `c` lies in the column cone after deleting edge
`(2, 3)` connecting `outBottlenecks` to `inBottlenecks`. -/
theorem mem_columnCone_deleteCol_bottleneckPairEdge23
    (c : Hidden bottleneckPairDAG → ℝ)
    (h2 : 0 ≤ c bottleneckPairHidden2) (h3 : c bottleneckPairHidden3 ≤ 0) :
    c ∈ Matrix.columnCone
      (Matrix.deleteCol (reducedIncidenceMatrix bottleneckPairDAG) bottleneckPairEdge23) :=
  (isConnected_invariantSet_iff_forall_mem_columnCone_deleteCol bottleneckPairDAG c).mp
    ((isConnected_invariantSet_bottleneckPairDAG_iff c).mpr ⟨h2, h3⟩) bottleneckPairEdge23

end BottleneckPairWitness

end Papers.arxiv_2602_00693
