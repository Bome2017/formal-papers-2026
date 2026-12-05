module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Prabha, B. Sandhiya, Paul Manuel, "The
   Edge Geodesic Transversal Problem", arXiv:2610.36821, https://arxiv.org/abs/2610.36821.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2610_36821/README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.GeodesicTransversal
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Perm

/-!
# Hypercube Coordinate Cuts, Parity Geodesic Packings, and Explicit Low-Dimensional Constructions

This module formalizes the coordinate-cut decomposition and maximal-geodesic packing constructions
on the $r$-dimensional binary hypercube `SimpleGraph.hypercubeGraph r` (`Fin r → Bool`, where
`false` represents `0` and `true` represents `1`) under standard Lean axioms:

1. **Coordinate-zero subcube decomposition and unique cut intersection**:
   subcube embeddings `subcubeEmbed r b`, induced half-cube isomorphisms `subcubeInduceIso r b` and
   connectivity (`connected_induce_coordZero_false`, `connected_induce_coordZero_true`,
   `connected_induce_compl_coordZero_false`), the coordinate-zero cut `hypercubeCoordZeroCut r` of
   cardinality `2 ^ r`, unique cut-edge intersection for every maximal geodesic
   (`existsUnique_mem_hypercubeCoordZeroCut_of_isMaximalGeodesic`,
   `card_inter_hypercubeCoordZeroCut_of_isMaximalGeodesic`), and the $Q_3$ cut `fig1Q3Cut_eq`.
2. **Universal even-parity maximal geodesic packing for all $r \ge 1$**:
   bitstring parity `hypercubeParity`, `evenParityFinset r` of size `2 ^ (r - 1)`, and the family
   `evenParityHypercubePacking r` of `2 ^ (r - 1)` pairwise edge-disjoint maximal geodesics
   partitioning `(SimpleGraph.hypercubeGraph r).edgeFinset`.
3. **Explicit $Q_3$ and $Q_4$ packings and inductive doubling**:
   `fig2RedWalk`, `fig2BlueWalk`, `fig2GreenWalk`, `fig2MagentaWalk`, and `fig2Q3Packing`
   partitioning $E(Q_3)$ with distinct endpoints; `liftMaxGeodesicZero`, `liftMaxGeodesicOne`, and
   `doubleHypercubePacking` preserving edge disjointness under endpoint distinctness; `fig3RedWalk`
   and `fig3BlueWalk` (`fig3RedWalk_eq`, `fig3BlueWalk_eq`); and the $Q_2 \to Q_3$ shared-endpoint
   counterexample `not_edges_disjoint_lift_of_shared_endpoints`.
4. **Vertex geodesic transversal number of $Q_3$**:
   `geodesicTransversalNum_hypercubeGraph_three_eq_three` ($\mathrm{gt}(Q_3) = 3 \ne 2^{3-1}$).

## Main declarations

* `Papers.arxiv_2610_36821.subcubeEmbed`, `Papers.arxiv_2610_36821.subcubeInduceIso`,
  `Papers.arxiv_2610_36821.connected_induce_coordZero_false`,
  `Papers.arxiv_2610_36821.connected_induce_coordZero_true`,
  `Papers.arxiv_2610_36821.hypercubeCoordZeroCut`,
  `Papers.arxiv_2610_36821.card_hypercubeCoordZeroCut`,
  `Papers.arxiv_2610_36821.mem_hypercubeCoordZeroCut_iff`,
  `Papers.arxiv_2610_36821.existsUnique_mem_hypercubeCoordZeroCut_of_isMaximalGeodesic`,
  `Papers.arxiv_2610_36821.card_inter_hypercubeCoordZeroCut_of_isMaximalGeodesic`,
  `Papers.arxiv_2610_36821.fig1Q3Cut_eq`.
* `Papers.arxiv_2610_36821.hypercubeParity`, `Papers.arxiv_2610_36821.evenParityFinset`,
  `Papers.arxiv_2610_36821.card_evenParityFinset`,
  `Papers.arxiv_2610_36821.evenParityHypercubePacking`,
  `Papers.arxiv_2610_36821.card_evenParityHypercubePacking`,
  `Papers.arxiv_2610_36821.isMaximalGeodesic_of_mem_evenParityHypercubePacking`,
  `Papers.arxiv_2610_36821.pairwise_edges_disjoint_evenParityHypercubePacking`,
  `Papers.arxiv_2610_36821.biUnion_edges_evenParityHypercubePacking_eq_edgeFinset`.
* `Papers.arxiv_2610_36821.fig2RedWalk`, `Papers.arxiv_2610_36821.fig2BlueWalk`,
  `Papers.arxiv_2610_36821.fig2GreenWalk`, `Papers.arxiv_2610_36821.fig2MagentaWalk`,
  `Papers.arxiv_2610_36821.fig2Q3Packing`, `Papers.arxiv_2610_36821.card_fig2Q3Packing`,
  `Papers.arxiv_2610_36821.isMaximalGeodesic_of_mem_fig2Q3Packing`,
  `Papers.arxiv_2610_36821.pairwise_edges_disjoint_fig2Q3Packing`,
  `Papers.arxiv_2610_36821.liftMaxGeodesicZero`, `Papers.arxiv_2610_36821.liftMaxGeodesicOne`,
  `Papers.arxiv_2610_36821.isMaximalGeodesic_liftMaxGeodesicZero`,
  `Papers.arxiv_2610_36821.isMaximalGeodesic_liftMaxGeodesicOne`,
  `Papers.arxiv_2610_36821.doubleHypercubePacking`,
  `Papers.arxiv_2610_36821.fig3RedWalk_eq`, `Papers.arxiv_2610_36821.fig3BlueWalk_eq`,
  `Papers.arxiv_2610_36821.not_edges_disjoint_lift_of_shared_endpoints`.
* `Papers.arxiv_2610_36821.geodesicTransversalNum_hypercubeGraph_three_le_three`,
  `Papers.arxiv_2610_36821.geodesicTransversalNum_hypercubeGraph_three_eq_three`,
  `Papers.arxiv_2610_36821.geodesicTransversalNum_hypercubeGraph_three_ne_four`.

## Source correspondence

* `main.tex` (`arXiv:2610.36821v1`, Section 4):
  * Corollary 1 (`\label{hyperresult}`, lines 157–163, 290–291), Figure 1 (`\label{edgecutQ2Q3}`,
    lines 164–228), Figure 2 (`\label{disjointmaxgeodesics}`, lines 230–288), and Figure 3
    (`\label{q4}`, lines 294–428).

## Formalization Notes

* In `arXiv:2610.36821v1`, Corollary 1 (`\label{hyperresult}`, line 158) writes $gt(Q_r) = 2^{r-1}$
  in place of $gt_e(Q_r) = 2^{r-1}$; on $Q_3$, the vertex parameter satisfies
  $\mathrm{gt}(Q_3) = 3 \ne 4$ (`geodesicTransversalNum_hypercubeGraph_three_eq_three`).
* In line 290 of `arXiv:2610.36821v1`, doubling a pairwise edge-disjoint family $\{P_j\}$ via $P_j'$
  and $P_j''$ requires pairwise distinct endpoints so that the coordinate-zero cut edges are
  distinct (`not_edges_disjoint_lift_of_shared_endpoints` exhibits a $Q_2 \to Q_3$ collision when
  endpoints coincide); `evenParityHypercubePacking` establishes the $2^{r-1}$ edge-disjoint maximal
  geodesic decomposition unconditionally for all $r \ge 1$.
-/

@[expose] public section

namespace Papers.arxiv_2610_36821

/-! ### 1. Coordinate-0 Subcube Decomposition and Figure 1 -/

section SubcubeAndCut

private lemma cons_inj {r : ℕ} (b : Bool) :
    Function.Injective (@Fin.cons r (fun _ ↦ Bool) b) := fun x y h ↦
  funext fun i ↦ by simpa using congrFun h i.succ

private lemma cons_adj_iff {r : ℕ} (b : Bool) (x y : Fin r → Bool) :
    (SimpleGraph.hypercubeGraph (r + 1)).Adj
      (@Fin.cons r (fun _ ↦ Bool) b x) (@Fin.cons r (fun _ ↦ Bool) b y) ↔
    (SimpleGraph.hypercubeGraph r).Adj x y := by
  simp only [SimpleGraph.hypercubeGraph_adj]
  constructor
  · rintro ⟨i, hne, heq⟩
    cases i using Fin.cases with
    | zero => exact (hne rfl).elim
    | succ j =>
      exact ⟨j, hne, fun k hk ↦ heq k.succ ((Fin.succ_injective r).ne hk)⟩
  · rintro ⟨j, hne, heq⟩
    refine ⟨j.succ, hne, fun i hi ↦ ?_⟩
    cases i using Fin.cases with
    | zero => rfl
    | succ k => exact heq k fun h ↦ hi (congrArg Fin.succ h)

/-- Embedding of `SimpleGraph.hypercubeGraph r` into `SimpleGraph.hypercubeGraph (r + 1)` as the
coordinate-zero fiber `x ↦ Fin.cons b x`. -/
def subcubeEmbed (r : ℕ) (b : Bool) :
    SimpleGraph.hypercubeGraph r ↪g SimpleGraph.hypercubeGraph (r + 1) where
  toFun x := @Fin.cons r (fun _ ↦ Bool) b x
  inj' := by exact cons_inj b
  map_rel_iff' := by intro x y; exact cons_adj_iff b x y

@[simp, grind =] theorem subcubeEmbed_apply (r : ℕ) (b : Bool) (x : Fin r → Bool) :
    subcubeEmbed r b x = @Fin.cons r (fun _ ↦ Bool) b x := rfl

/-- Graph isomorphism between `SimpleGraph.hypercubeGraph r` and the induced subgraph of
`SimpleGraph.hypercubeGraph (r + 1)` on `{v | v 0 = b}`. -/
def subcubeInduceIso (r : ℕ) (b : Bool) :
    SimpleGraph.hypercubeGraph r ≃g
      (SimpleGraph.hypercubeGraph (r + 1)).induce {v : Fin (r + 1) → Bool | v 0 = b} where
  toEquiv :=
    { toFun := fun x ↦ ⟨@Fin.cons r (fun _ ↦ Bool) b x, rfl⟩
      invFun := fun v ↦ Fin.tail v.1
      left_inv := by intro x; exact @Fin.tail_cons r (fun _ ↦ Bool) b x
      right_inv := by
        rintro ⟨v, hv⟩
        refine Subtype.ext ?_
        change @Fin.cons r (fun _ ↦ Bool) b (Fin.tail v) = v
        have hv' : v 0 = b := hv
        rw [← hv']
        exact Fin.cons_self_tail v }
  map_rel_iff' := by intro x y; exact cons_adj_iff b x y

@[simp, grind =] theorem subcubeInduceIso_apply_coe (r : ℕ) (b : Bool) (x : Fin r → Bool) :
    ((subcubeInduceIso r b x : {v : Fin (r + 1) → Bool | v 0 = b}) : Fin (r + 1) → Bool) =
      @Fin.cons r (fun _ ↦ Bool) b x := rfl

@[simp, grind =] theorem subcubeInduceIso_symm_apply (r : ℕ) (b : Bool)
    (v : {v : Fin (r + 1) → Bool | v 0 = b}) :
    (subcubeInduceIso r b).symm v = Fin.tail v.1 := rfl

private lemma connected_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : G.Connected) : H.Connected := by
  obtain ⟨x₀⟩ := hG.nonempty
  have _ : Nonempty W := ⟨e x₀⟩
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨w⟩ := hG (e.symm u) (e.symm v)
  exact ⟨(w.map e.toHom).copy (e.apply_symm_apply u) (e.apply_symm_apply v)⟩

/-- The induced subgraph of `SimpleGraph.hypercubeGraph (r + 1)` on `{v | v 0 = false}` ($Q_r^0$)
is connected. -/
theorem connected_induce_coordZero_false (r : ℕ) :
    ((SimpleGraph.hypercubeGraph (r + 1)).induce
      {v : Fin (r + 1) → Bool | v 0 = false}).Connected :=
  connected_of_iso (subcubeInduceIso r false) (SimpleGraph.connected_hypercubeGraph r)

/-- The induced subgraph of `SimpleGraph.hypercubeGraph (r + 1)` on `{v | v 0 = true}` ($Q_r^1$)
is connected. -/
theorem connected_induce_coordZero_true (r : ℕ) :
    ((SimpleGraph.hypercubeGraph (r + 1)).induce
      {v : Fin (r + 1) → Bool | v 0 = true}).Connected :=
  connected_of_iso (subcubeInduceIso r true) (SimpleGraph.connected_hypercubeGraph r)

/-- The complement of `{v : Fin (r + 1) → Bool | v 0 = false}` equals `{v | v 0 = true}`. -/
theorem compl_coordZero_false_eq (r : ℕ) :
    ({v : Fin (r + 1) → Bool | v 0 = false}ᶜ : Set (Fin (r + 1) → Bool)) =
      {v : Fin (r + 1) → Bool | v 0 = true} := by
  ext v; simp

/-- The induced subgraph of `SimpleGraph.hypercubeGraph (r + 1)` on `{v | v 0 = false}ᶜ` is
connected. -/
theorem connected_induce_compl_coordZero_false (r : ℕ) :
    ((SimpleGraph.hypercubeGraph (r + 1)).induce
      ({v : Fin (r + 1) → Bool | v 0 = false}ᶜ)).Connected := by
  rw [compl_coordZero_false_eq]
  exact connected_induce_coordZero_true r

/-- Corresponding vertices `0x` and `1x` across the two half-cubes $Q_r^0$ and $Q_r^1$ are adjacent
in `SimpleGraph.hypercubeGraph (r + 1)`. -/
theorem adj_cons_false_true {r : ℕ} (x : Fin r → Bool) :
    (SimpleGraph.hypercubeGraph (r + 1)).Adj
      (@Fin.cons r (fun _ ↦ Bool) false x) (@Fin.cons r (fun _ ↦ Bool) true x) := by
  rw [SimpleGraph.hypercubeGraph_adj]
  refine ⟨0, Bool.false_ne_true, fun j hj ↦ ?_⟩
  cases j using Fin.cases with
  | zero => exact (hj rfl).elim
  | succ _ => rfl

/-- Corresponding vertices `1x` and `0x` are adjacent in `SimpleGraph.hypercubeGraph (r + 1)`. -/
theorem adj_cons_true_false {r : ℕ} (x : Fin r → Bool) :
    (SimpleGraph.hypercubeGraph (r + 1)).Adj
      (@Fin.cons r (fun _ ↦ Bool) true x) (@Fin.cons r (fun _ ↦ Bool) false x) :=
  (adj_cons_false_true x).symm

/-- The coordinate-zero edge cut of `SimpleGraph.hypercubeGraph (r + 1)`, consisting of all `2 ^ r`
edges `s(Fin.cons false x, Fin.cons true x)` joining $Q_r^0$ and $Q_r^1$. -/
def hypercubeCoordZeroCut (r : ℕ) : Finset (Sym2 (Fin (r + 1) → Bool)) :=
  Finset.univ.map
    ⟨fun x : Fin r → Bool ↦
        s(@Fin.cons r (fun _ ↦ Bool) false x, @Fin.cons r (fun _ ↦ Bool) true x),
      by
        intro x y h
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact cons_inj false h1
        · exact (Bool.false_ne_true (congrFun h1 0)).elim⟩

/-- The coordinate-zero cut `hypercubeCoordZeroCut r` has cardinality `2 ^ r`. -/
@[simp] theorem card_hypercubeCoordZeroCut (r : ℕ) :
    (hypercubeCoordZeroCut r).card = 2 ^ r := by
  simp [hypercubeCoordZeroCut, Fintype.card_pi]

/-- Membership characterization of `hypercubeCoordZeroCut r`. -/
@[simp, grind =] theorem mem_hypercubeCoordZeroCut_iff {r : ℕ}
    {e : Sym2 (Fin (r + 1) → Bool)} :
    e ∈ hypercubeCoordZeroCut r ↔
      ∃ x : Fin r → Bool,
        e = s(@Fin.cons r (fun _ ↦ Bool) false x, @Fin.cons r (fun _ ↦ Bool) true x) := by
  rw [hypercubeCoordZeroCut, Finset.mem_map]
  exact ⟨fun ⟨x, _, hx⟩ ↦ ⟨x, hx.symm⟩, fun ⟨x, hx⟩ ↦ ⟨x, Finset.mem_univ x, hx.symm⟩⟩

/-- Every edge in `hypercubeCoordZeroCut r` belongs to
`(SimpleGraph.hypercubeGraph (r + 1)).edgeFinset`. -/
theorem hypercubeCoordZeroCut_subset_edgeFinset (r : ℕ) :
    hypercubeCoordZeroCut r ⊆ (SimpleGraph.hypercubeGraph (r + 1)).edgeFinset := by
  intro e he
  obtain ⟨x, rfl⟩ := mem_hypercubeCoordZeroCut_iff.mp he
  exact SimpleGraph.mem_edgeFinset.mpr (adj_cons_false_true x)

/-- `e ∈ hypercubeCoordZeroCut r` holds iff `e` is an edge of `SimpleGraph.hypercubeGraph (r + 1)`
with coordinate-zero values `false` and `true` at its two endpoints. -/
theorem mem_hypercubeCoordZeroCut_iff_adj_coordZero {r : ℕ}
    {e : Sym2 (Fin (r + 1) → Bool)} :
    e ∈ hypercubeCoordZeroCut r ↔
      ∃ u v : Fin (r + 1) → Bool,
        (SimpleGraph.hypercubeGraph (r + 1)).Adj u v ∧
          u 0 = false ∧ v 0 = true ∧ e = s(u, v) := by
  rw [mem_hypercubeCoordZeroCut_iff]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, _, adj_cons_false_true x, rfl, rfl, rfl⟩
  · rintro ⟨u, v, hadj, hu0, hv0, rfl⟩
    obtain ⟨i, _, heq⟩ := SimpleGraph.hypercubeGraph_adj.mp hadj
    have hi0 : i = 0 := by
      by_contra hi
      exact Bool.false_ne_true (hu0.symm.trans ((heq 0 (Ne.symm hi)).trans hv0))
    subst hi0
    have htail : Fin.tail u = Fin.tail v := funext fun j ↦ heq j.succ (Fin.succ_ne_zero j)
    have hu : u = @Fin.cons r (fun _ ↦ Bool) false (Fin.tail u) := by
      rw [← hu0]; exact (Fin.cons_self_tail u).symm
    have hv : v = @Fin.cons r (fun _ ↦ Bool) true (Fin.tail u) := by
      rw [htail, ← hv0]; exact (Fin.cons_self_tail v).symm
    exact ⟨Fin.tail u, by rw [← hu, ← hv]⟩

/-- As a set, `hypercubeCoordZeroCut r` is the inter-half-cube edge cut between
`X₀ = {v | v 0 = false}` and `X₀ᶜ`. -/
theorem coe_hypercubeCoordZeroCut_eq_cutSet (r : ℕ) :
    (hypercubeCoordZeroCut r : Set (Sym2 (Fin (r + 1) → Bool))) =
      {e ∈ (SimpleGraph.hypercubeGraph (r + 1)).edgeSet |
        ∃ u ∈ ({v : Fin (r + 1) → Bool | v 0 = false} : Set (Fin (r + 1) → Bool)),
          ∃ v ∈ ({v : Fin (r + 1) → Bool | v 0 = false}ᶜ : Set (Fin (r + 1) → Bool)),
            e = s(u, v)} := by
  ext e
  rw [Finset.mem_coe, mem_hypercubeCoordZeroCut_iff_adj_coordZero]
  constructor
  · rintro ⟨u, v, hadj, hu0, hv0, rfl⟩
    exact ⟨by simpa [SimpleGraph.mem_edgeSet] using hadj, u, hu0, v, by simp [hv0], rfl⟩
  · rintro ⟨hedge, u, hu0, v, hv0, rfl⟩
    exact ⟨u, v, by simpa [SimpleGraph.mem_edgeSet] using hedge, hu0, by simpa using hv0, rfl⟩

private lemma step_mem_hypercubeCoordZeroCut_iff {r : ℕ} {a b : Fin (r + 1) → Bool}
    (hadj : (SimpleGraph.hypercubeGraph (r + 1)).Adj a b) :
    s(a, b) ∈ hypercubeCoordZeroCut r ↔ a 0 ≠ b 0 := by
  rw [mem_hypercubeCoordZeroCut_iff_adj_coordZero]
  constructor
  · rintro ⟨u, v, -, hu0, hv0, heq⟩
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hu0, hv0]
  · intro hne0
    cases ha0 : a 0 <;> cases hb0 : b 0
    · exact (hne0 (ha0.trans hb0.symm)).elim
    · exact ⟨a, b, hadj, ha0, hb0, rfl⟩
    · exact ⟨b, a, hadj.symm, hb0, ha0, Sym2.eq_swap⟩
    · exact (hne0 (ha0.trans hb0.symm)).elim

private lemma coordZero_eq_of_forall_notMem_cut {r : ℕ} {a b : Fin (r + 1) → Bool}
    (w : (SimpleGraph.hypercubeGraph (r + 1)).Walk a b)
    (hw : ∀ e ∈ w.edges, e ∉ hypercubeCoordZeroCut r) :
    a 0 = b 0 := by
  induction w with
  | nil => rfl
  | cons hadj w' ih =>
    have hnot := hw _ List.mem_cons_self
    have h0 := not_ne_iff.mp ((step_mem_hypercubeCoordZeroCut_iff hadj).not.mp hnot)
    exact h0.trans (ih fun e he ↦ hw e (List.mem_cons_of_mem _ he))

private lemma hammingDist_tail_le_countP_not_cut {r : ℕ} {a b : Fin (r + 1) → Bool}
    (w : (SimpleGraph.hypercubeGraph (r + 1)).Walk a b) :
    hammingDist (Fin.tail a) (Fin.tail b) ≤
      w.edges.countP (fun e ↦ !(decide (e ∈ hypercubeCoordZeroCut r))) := by
  induction w with
  | nil => simp
  | @cons a z b hadj w' ih =>
    rw [SimpleGraph.Walk.edges_cons, List.countP_cons]
    by_cases hmem : s(a, z) ∈ hypercubeCoordZeroCut r
    · have hne0 := (step_mem_hypercubeCoordZeroCut_iff hadj).mp hmem
      obtain ⟨i, _, heq⟩ := SimpleGraph.hypercubeGraph_adj.mp hadj
      have hi0 : i = 0 := by
        by_contra hi
        exact hne0 (heq 0 (Ne.symm hi))
      subst hi0
      have htail : Fin.tail a = Fin.tail z := funext fun j ↦ heq j.succ (Fin.succ_ne_zero j)
      simpa [hmem, htail] using ih
    · have heq0 := not_ne_iff.mp ((step_mem_hypercubeCoordZeroCut_iff hadj).not.mp hmem)
      obtain ⟨i, hne, heq⟩ := SimpleGraph.hypercubeGraph_adj.mp hadj
      cases i using Fin.cases with
      | zero => exact (hne heq0).elim
      | succ j =>
        have hadj_tail : (SimpleGraph.hypercubeGraph r).Adj (Fin.tail a) (Fin.tail z) :=
          SimpleGraph.hypercubeGraph_adj.mpr
            ⟨j, hne, fun k hk ↦ heq k.succ ((Fin.succ_injective r).ne hk)⟩
        have hd1 := SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one.mp hadj_tail
        have htri := hammingDist_triangle (Fin.tail a) (Fin.tail z) (Fin.tail b)
        simp only [hmem, decide_false, Bool.not_false, ↓reduceIte]
        omega

private lemma countP_add_countP_not {α : Type*} (q : α → Bool) (l : List α) :
    l.countP q + l.countP (fun a ↦ !(q a)) = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases hqa : q a <;> simp only [List.countP_cons, hqa, Bool.false_eq_true, Bool.not_false,
      Bool.not_true, ↓reduceIte, List.length_cons] <;> omega

private lemma existsUnique_of_countP_eq_one {α : Type*} {q : α → Bool} {l : List α}
    (h : l.countP q = 1) : ∃! a, a ∈ l ∧ q a = true := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    cases hqb : q b
    · have h' : l.countP q = 1 := by simpa [List.countP_cons, hqb] using h
      obtain ⟨a, ⟨hal, hqa⟩, huniq⟩ := ih h'
      refine ⟨a, ⟨List.mem_cons_of_mem b hal, hqa⟩, fun c ⟨hcl, hqc⟩ ↦ ?_⟩
      rcases List.mem_cons.mp hcl with rfl | hcl'
      · exact Bool.noConfusion (hqb.symm.trans hqc)
      · exact huniq c ⟨hcl', hqc⟩
    · have h1 : l.countP q + 1 = 1 := by simpa [List.countP_cons, hqb] using h
      have h0 : l.countP q = 0 := by omega
      rw [List.countP_eq_zero] at h0
      refine ⟨b, ⟨List.mem_cons_self, hqb⟩, fun c ⟨hcl, hqc⟩ ↦ ?_⟩
      rcases List.mem_cons.mp hcl with rfl | hcl'
      · rfl
      · exact absurd hqc (h0 c hcl')

/-- Every maximal geodesic `p` in `SimpleGraph.hypercubeGraph (r + 1)` traverses a unique edge in
the coordinate-zero cut `hypercubeCoordZeroCut r`. -/
theorem existsUnique_mem_hypercubeCoordZeroCut_of_isMaximalGeodesic {r : ℕ}
    {u v : Fin (r + 1) → Bool} {p : (SimpleGraph.hypercubeGraph (r + 1)).Walk u v}
    (hp : p.IsMaximalGeodesic) :
    ∃! e, e ∈ p.edges ∧ e ∈ hypercubeCoordZeroCut r := by
  obtain ⟨_, rfl⟩ := (SimpleGraph.isMaximalGeodesic_hypercubeGraph_iff p).mp hp
  have hlen : p.length = r + 1 := SimpleGraph.length_eq_of_isMaximalGeodesic_hypercubeGraph hp
  have hpos : 0 < p.edges.countP (fun e ↦ decide (e ∈ hypercubeCoordZeroCut r)) := by
    rw [List.countP_pos_iff]
    by_contra hnone
    push Not at hnone
    have h0 := coordZero_eq_of_forall_notMem_cut p fun e he hm ↦ hnone e he (decide_eq_true hm)
    exact Bool.not_ne_self (u 0) h0.symm
  have htail_dist : hammingDist (Fin.tail u) (Fin.tail fun i ↦ !(u i)) = r := by
    simp [hammingDist, Fin.tail]
  have hnot_le := hammingDist_tail_le_countP_not_cut p
  rw [htail_dist] at hnot_le
  have hsum := countP_add_countP_not (fun e ↦ decide (e ∈ hypercubeCoordZeroCut r)) p.edges
  rw [SimpleGraph.Walk.length_edges, hlen] at hsum
  have hcnt : p.edges.countP (fun e ↦ decide (e ∈ hypercubeCoordZeroCut r)) = 1 := by omega
  obtain ⟨e, ⟨hep, hec⟩, huniq⟩ := existsUnique_of_countP_eq_one hcnt
  exact ⟨e, ⟨hep, of_decide_eq_true hec⟩, fun e' ⟨he'p, he'c⟩ ↦
    huniq e' ⟨he'p, decide_eq_true he'c⟩⟩

/-- For every maximal geodesic `p` in `SimpleGraph.hypercubeGraph (r + 1)`,
`(p.edges.toFinset ∩ hypercubeCoordZeroCut r).card = 1`. -/
theorem card_inter_hypercubeCoordZeroCut_of_isMaximalGeodesic {r : ℕ}
    {u v : Fin (r + 1) → Bool} {p : (SimpleGraph.hypercubeGraph (r + 1)).Walk u v}
    (hp : p.IsMaximalGeodesic) :
    (p.edges.toFinset ∩ hypercubeCoordZeroCut r).card = 1 := by
  obtain ⟨e, ⟨hep, hec⟩, huniq⟩ :=
    existsUnique_mem_hypercubeCoordZeroCut_of_isMaximalGeodesic hp
  rw [Finset.card_eq_one]
  refine ⟨e, Finset.ext fun e' ↦ ?_⟩
  simp only [Finset.mem_inter, List.mem_toFinset, Finset.mem_singleton]
  exact ⟨huniq e', fun h ↦ h ▸ ⟨hep, hec⟩⟩

private lemma cons_vec2_eq (b a c : Bool) :
    @Fin.cons 2 (fun _ ↦ Bool) b ![a, c] = ![b, a, c] := by
  funext i; fin_cases i <;> rfl

/-- Explicit four-edge evaluation of `hypercubeCoordZeroCut 2` on $Q_3$
(`010 -- 110`, `011 -- 111`, `000 -- 100`, `001 -- 101`). -/
theorem fig1Q3Cut_eq :
    hypercubeCoordZeroCut 2 =
      {s(![false, true, false], ![true, true, false]),
       s(![false, true, true], ![true, true, true]),
       s(![false, false, false], ![true, false, false]),
       s(![false, false, true], ![true, false, true])} := by
  ext e
  rw [mem_hypercubeCoordZeroCut_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨x, rfl⟩
    have hx : x = ![x 0, x 1] := by funext i; fin_cases i <;> rfl
    rw [hx, cons_vec2_eq, cons_vec2_eq]
    cases x 0 <;> cases x 1 <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨![true, false], by rw [cons_vec2_eq, cons_vec2_eq]⟩
    · exact ⟨![true, true], by rw [cons_vec2_eq, cons_vec2_eq]⟩
    · exact ⟨![false, false], by rw [cons_vec2_eq, cons_vec2_eq]⟩
    · exact ⟨![false, true], by rw [cons_vec2_eq, cons_vec2_eq]⟩

/-- The coordinate-zero cut `hypercubeCoordZeroCut 2` of $Q_3$ has cardinality `4`. -/
theorem card_hypercubeCoordZeroCut_two : (hypercubeCoordZeroCut 2).card = 4 := by simp

end SubcubeAndCut

/-! ### 2. Universal Even-Parity Maximal Geodesic Packing for All `r ≥ 1` -/

section ParityPacking

/-- Boolean parity of the Hamming weight of `x : Fin r → Bool` (`false` when the number of `true`
coordinates is even, `true` when odd). -/
def hypercubeParity {r : ℕ} (x : Fin r → Bool) : Bool :=
  decide ((Finset.univ.filter fun i : Fin r ↦ x i = true).card % 2 = 1)

/-- Definitional expansion of `hypercubeParity`. -/
theorem hypercubeParity_def {r : ℕ} (x : Fin r → Bool) :
    hypercubeParity x =
      decide ((Finset.univ.filter fun i : Fin r ↦ x i = true).card % 2 = 1) := rfl

/-- Negating a single coordinate flips `hypercubeParity`. -/
@[simp] theorem hypercubeParity_update_not {r : ℕ} (x : Fin r → Bool) (i : Fin r) :
    hypercubeParity (Function.update x i (!(x i))) = !(hypercubeParity x) := by
  cases hxi : x i
  · simp only [hypercubeParity, Bool.not_false]
    have hins : (Finset.univ.filter fun j : Fin r ↦ Function.update x i true j = true) =
        insert i (Finset.univ.filter fun j : Fin r ↦ x j = true) := by
      ext j; by_cases hji : j = i <;> simp_all
    have hnotmem : i ∉ Finset.univ.filter fun j : Fin r ↦ x j = true := by simp [hxi]
    rw [hins, Finset.card_insert_of_notMem hnotmem]
    set c := (Finset.univ.filter fun j : Fin r ↦ x j = true).card
    by_cases hc : c % 2 = 1
    · have hc0 : (c + 1) % 2 ≠ 1 := by omega
      simp [hc, hc0]
    · have hc1 : (c + 1) % 2 = 1 := by omega
      simp [hc, hc1]
  · simp only [hypercubeParity, Bool.not_true]
    have herase : (Finset.univ.filter fun j : Fin r ↦ Function.update x i false j = true) =
        (Finset.univ.filter fun j : Fin r ↦ x j = true).erase i := by
      ext j; by_cases hji : j = i <;> simp_all
    have himem : i ∈ Finset.univ.filter fun j : Fin r ↦ x j = true := by simp [hxi]
    have hcard := Finset.card_erase_add_one himem
    rw [herase, ← hcard]
    set c := ((Finset.univ.filter fun j : Fin r ↦ x j = true).erase i).card
    by_cases hc : c % 2 = 1
    · have hc0 : (c + 1) % 2 ≠ 1 := by omega
      simp [hc, hc0]
    · have hc1 : (c + 1) % 2 = 1 := by omega
      simp [hc, hc1]

private lemma eq_of_agree_off_of_hypercubeParity_eq {r : ℕ} {x y : Fin r → Bool} (i : Fin r)
    (hagree : ∀ j, j ≠ i → x j = y j) (hpar : hypercubeParity x = hypercubeParity y) :
    x = y := by
  by_cases hxi : x i = y i
  · funext j
    by_cases hj : j = i
    · exact hj ▸ hxi
    · exact hagree j hj
  · have hy : y = Function.update x i (!(x i)) := by
      funext j
      by_cases hj : j = i
      · subst hj; cases hx : x j <;> cases hyj : y j <;> simp_all
      · simp [hj, (hagree j hj).symm]
    rw [hy, hypercubeParity_update_not] at hpar
    exact (Bool.not_ne_self (hypercubeParity x) hpar.symm).elim

/-- The finite set of all even-parity vertices in `Fin r → Bool`. -/
def evenParityFinset (r : ℕ) : Finset (Fin r → Bool) :=
  Finset.univ.filter fun x ↦ hypercubeParity x = false

/-- Definitional expansion of `evenParityFinset`. -/
theorem evenParityFinset_def (r : ℕ) :
    evenParityFinset r = Finset.univ.filter fun x ↦ hypercubeParity x = false := rfl

@[simp, grind =] theorem mem_evenParityFinset_iff {r : ℕ} {x : Fin r → Bool} :
    x ∈ evenParityFinset r ↔ hypercubeParity x = false := by
  simp [evenParityFinset]

/-- For `1 ≤ r`, `(evenParityFinset r).card = 2 ^ (r - 1)`. -/
theorem card_evenParityFinset {r : ℕ} (hr : 1 ≤ r) :
    (evenParityFinset r).card = 2 ^ (r - 1) := by
  let i₀ : Fin r := ⟨0, hr⟩
  let f : (Fin r → Bool) → (Fin r → Bool) := fun x ↦ Function.update x i₀ (!(x i₀))
  have hinv : Function.Involutive f := fun x ↦ by
    funext j; by_cases hj : j = i₀ <;> simp [f, hj]
  have himg : (evenParityFinset r).image f =
      Finset.univ.filter (fun x : Fin r → Bool ↦ ¬ (hypercubeParity x = false)) := by
    ext y
    simp only [Finset.mem_image, mem_evenParityFinset_iff, Finset.mem_filter, Finset.mem_univ,
      true_and]
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨f y, ?_, hinv y⟩⟩
    · rw [← hxy]; simp [f, hx]
    · have hy_true : hypercubeParity y = true := by
        cases hpy : hypercubeParity y <;> simp_all
      simp [f, hy_true]
  have hsum := Finset.card_filter_add_card_filter_not
    (p := fun x : Fin r → Bool ↦ hypercubeParity x = false) (s := Finset.univ)
  rw [← evenParityFinset_def, ← himg, Finset.card_image_of_injective _ hinv.injective,
    Finset.card_univ, Fintype.card_pi] at hsum
  simp only [Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hsum
  have hpow : 2 ^ r = 2 * 2 ^ (r - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, (Nat.sub_add_cancel hr).symm⟩
    simp [pow_succ']
  omega

/-- Canonical family of maximal geodesics in `SimpleGraph.hypercubeGraph r` indexed by
`x ∈ evenParityFinset r`, each flipping coordinates `0, 1, ..., r - 1` in order. -/
def evenParityHypercubePacking (r : ℕ) :
    Finset (Σ u v : Fin r → Bool, (SimpleGraph.hypercubeGraph r).Walk u v) :=
  (evenParityFinset r).map
    ⟨fun x ↦ ⟨x, fun i ↦ !(x i), SimpleGraph.hypercubePermWalk x (Equiv.refl (Fin r))⟩,
     by intro _ _ h; exact congrArg Sigma.fst h⟩

/-- For `1 ≤ r`, `(evenParityHypercubePacking r).card = 2 ^ (r - 1)`. -/
theorem card_evenParityHypercubePacking {r : ℕ} (hr : 1 ≤ r) :
    (evenParityHypercubePacking r).card = 2 ^ (r - 1) := by
  rw [evenParityHypercubePacking, Finset.card_map, card_evenParityFinset hr]

/-- Every walk in `evenParityHypercubePacking r` is a maximal geodesic in
`SimpleGraph.hypercubeGraph r`. -/
theorem isMaximalGeodesic_of_mem_evenParityHypercubePacking {r : ℕ}
    {p : Σ u v : Fin r → Bool, (SimpleGraph.hypercubeGraph r).Walk u v}
    (hp : p ∈ evenParityHypercubePacking r) :
    p.2.2.IsMaximalGeodesic := by
  obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp hp
  exact SimpleGraph.isMaximalGeodesic_hypercubePermWalk x (Equiv.refl (Fin r))

private lemma mem_edges_iff_exists_getVert {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (e : Sym2 V) :
    e ∈ w.edges ↔ ∃ i : ℕ, ∃ _ : i < w.length, e = s(w.getVert i, w.getVert (i + 1)) := by
  induction w with
  | nil => simp
  | cons _ w' ih =>
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨0, Nat.succ_pos _, by simp [SimpleGraph.Walk.getVert_cons_succ]⟩
      · exact ⟨i + 1, Nat.succ_lt_succ hi, by simp [SimpleGraph.Walk.getVert_cons_succ]⟩
    · rintro ⟨_ | j, hi, rfl⟩
      · exact Or.inl (by simp [SimpleGraph.Walk.getVert_cons_succ])
      · exact Or.inr ⟨j, Nat.lt_of_succ_lt_succ hi, by simp [SimpleGraph.Walk.getVert_cons_succ]⟩

private lemma mem_edges_hypercubePermWalk_refl_iff {r : ℕ} (x : Fin r → Bool)
    (e : Sym2 (Fin r → Bool)) :
    e ∈ (SimpleGraph.hypercubePermWalk x (Equiv.refl (Fin r))).edges ↔
      ∃ k : Fin r,
        e = s(SimpleGraph.hypercubeFlipSeq x (Equiv.refl (Fin r)) k.castSucc,
              SimpleGraph.hypercubeFlipSeq x (Equiv.refl (Fin r)) k.succ) := by
  rw [mem_edges_iff_exists_getVert, SimpleGraph.length_hypercubePermWalk]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨⟨i, hi⟩, ?_⟩
    rw [SimpleGraph.getVert_hypercubePermWalk x (Equiv.refl (Fin r)) (Nat.le_of_lt hi),
      SimpleGraph.getVert_hypercubePermWalk x (Equiv.refl (Fin r)) (Nat.succ_le_of_lt hi)]
    rfl
  · rintro ⟨k, rfl⟩
    refine ⟨k.val, k.isLt, ?_⟩
    rw [SimpleGraph.getVert_hypercubePermWalk x (Equiv.refl (Fin r)) (Nat.le_of_lt k.isLt),
      SimpleGraph.getVert_hypercubePermWalk x (Equiv.refl (Fin r)) (Nat.succ_le_of_lt k.isLt)]
    rfl

private lemma step_flip_diff_iff {r : ℕ} (x : Fin r → Bool) (k j : Fin r) :
    SimpleGraph.hypercubeFlipSeq x (Equiv.refl (Fin r)) k.castSucc j ≠
      SimpleGraph.hypercubeFlipSeq x (Equiv.refl (Fin r)) k.succ j ↔ j = k := by
  rw [SimpleGraph.hypercubeFlipSeq_succ]
  by_cases hj : j = k
  · subst hj
    have hcur : SimpleGraph.hypercubeFlipSeq x (Equiv.refl (Fin r)) j.castSucc j = x j := by
      simp [SimpleGraph.hypercubeFlipSeq_def]
    rw [Equiv.refl_apply, Function.update_self, hcur]
    exact ⟨fun _ ↦ rfl, fun _ ↦ (Bool.not_ne_self (x j)).symm⟩
  · simp [hj]

/-- Distinct walks in `evenParityHypercubePacking r` are pairwise edge-disjoint. -/
theorem pairwise_edges_disjoint_evenParityHypercubePacking (r : ℕ) :
    ∀ p ∈ evenParityHypercubePacking r, ∀ q ∈ evenParityHypercubePacking r,
      p ≠ q → ∀ e, e ∈ p.2.2.edges → e ∉ q.2.2.edges := by
  intro p hp q hq hpq e hep heq
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hp
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hq
  rw [mem_evenParityFinset_iff] at hx hy
  obtain ⟨kx, hkx⟩ := (mem_edges_hypercubePermWalk_refl_iff x e).mp hep
  obtain ⟨ky, hky⟩ := (mem_edges_hypercubePermWalk_refl_iff y e).mp heq
  have hsym := hkx.symm.trans hky
  have hk_eq : kx = ky := by
    rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine (step_flip_diff_iff y ky kx).mp ?_
      rw [← h1, ← h2]
      exact (step_flip_diff_iff x kx kx).mpr rfl
    · refine (step_flip_diff_iff y ky kx).mp ?_
      rw [← h2, ← h1]
      exact ((step_flip_diff_iff x kx kx).mpr rfl).symm
  subst hk_eq
  have hagree : ∀ j, j ≠ kx → x j = y j := by
    intro j hj
    have hsame_y :
        SimpleGraph.hypercubeFlipSeq y (Equiv.refl (Fin r)) kx.succ j =
          SimpleGraph.hypercubeFlipSeq y (Equiv.refl (Fin r)) kx.castSucc j := by
      rw [SimpleGraph.hypercubeFlipSeq_succ]; simp [hj]
    have hval_eq :
        SimpleGraph.hypercubeFlipSeq x (Equiv.refl (Fin r)) kx.castSucc j =
          SimpleGraph.hypercubeFlipSeq y (Equiv.refl (Fin r)) kx.castSucc j := by
      rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact congrFun h1 j
      · exact (congrFun h1 j).trans hsame_y
    simp only [SimpleGraph.hypercubeFlipSeq_def, Equiv.refl_symm, Equiv.refl_apply,
      Fin.val_castSucc] at hval_eq
    by_cases hlt : j.val < kx.val
    · simp only [hlt, ↓reduceIte] at hval_eq
      exact Bool.not_inj hval_eq
    · simpa [hlt] using hval_eq
  have hxy : x = y := eq_of_agree_off_of_hypercubeParity_eq kx hagree (hx.trans hy.symm)
  subst hxy
  exact hpq rfl

/-- For `1 ≤ r`, the edge sets of `evenParityHypercubePacking r` partition
`(SimpleGraph.hypercubeGraph r).edgeFinset`. -/
theorem biUnion_edges_evenParityHypercubePacking_eq_edgeFinset {r : ℕ} (hr : 1 ≤ r) :
    (evenParityHypercubePacking r).biUnion (fun p ↦ p.2.2.edges.toFinset) =
      (SimpleGraph.hypercubeGraph r).edgeFinset := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro e he
    obtain ⟨p, -, hep⟩ := Finset.mem_biUnion.mp he
    exact SimpleGraph.mem_edgeFinset.mpr (p.2.2.edges_subset_edgeSet (List.mem_toFinset.mp hep))
  · have hdisj : (evenParityHypercubePacking r : Set _).PairwiseDisjoint
        (fun p : Σ u v : Fin r → Bool, (SimpleGraph.hypercubeGraph r).Walk u v ↦
          p.2.2.edges.toFinset) :=
      fun p hp q hq hpq ↦ Finset.disjoint_left.mpr fun e hep heq ↦
        pairwise_edges_disjoint_evenParityHypercubePacking r p hp q hq hpq e
          (List.mem_toFinset.mp hep) (List.mem_toFinset.mp heq)
    have hcard_each : ∀ p ∈ evenParityHypercubePacking r, p.2.2.edges.toFinset.card = r := by
      intro p hp
      have hmax := isMaximalGeodesic_of_mem_evenParityHypercubePacking hp
      rw [List.toFinset_card_of_nodup hmax.isPath.edges_nodup, SimpleGraph.Walk.length_edges,
        SimpleGraph.length_eq_of_isMaximalGeodesic_hypercubeGraph hmax]
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard_each, Finset.sum_const, smul_eq_mul,
      card_evenParityHypercubePacking hr, SimpleGraph.card_edgeFinset_hypercubeGraph, mul_comm]

end ParityPacking

/-! ### 3. Figures 2 and 3 and the Inductive Doubling Step -/

section FiguresTwoAndThree

/-- The red antipodal maximal geodesic `000 → 010 → 011 → 111` in $Q_3$. -/
def fig2RedWalk :
    (SimpleGraph.hypercubeGraph 3).Walk ![false, false, false] ![true, true, true] :=
  SimpleGraph.Walk.cons (v := ![false, true, false])
    (by exact SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one.mpr (by decide))
    (SimpleGraph.Walk.cons (v := ![false, true, true])
      (by exact SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one.mpr (by decide))
      (SimpleGraph.Walk.cons
        (by exact SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one.mpr (by decide)) .nil))

/-- The blue antipodal maximal geodesic `100 → 000 → 001 → 011` in $Q_3$. -/
def fig2BlueWalk :
    (SimpleGraph.hypercubeGraph 3).Walk ![true, false, false] ![false, true, true] :=
  SimpleGraph.Walk.cons (v := ![false, false, false])
    (by exact SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one.mpr (by decide))
    (SimpleGraph.Walk.cons (v := ![false, false, true])
      (by exact SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one.mpr (by decide))
      (SimpleGraph.Walk.cons
        (by exact SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one.mpr (by decide)) .nil))

/-- The green antipodal maximal geodesic `010 → 110 → 111 → 101` in $Q_3$. -/
def fig2GreenWalk :
    (SimpleGraph.hypercubeGraph 3).Walk ![false, true, false] ![true, false, true] :=
  SimpleGraph.Walk.cons (v := ![true, true, false])
    (by exact SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one.mpr (by decide))
    (SimpleGraph.Walk.cons (v := ![true, true, true])
      (by exact SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one.mpr (by decide))
      (SimpleGraph.Walk.cons
        (by exact SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one.mpr (by decide)) .nil))

/-- The magenta antipodal maximal geodesic `001 → 101 → 100 → 110` in $Q_3$. -/
def fig2MagentaWalk :
    (SimpleGraph.hypercubeGraph 3).Walk ![false, false, true] ![true, true, false] :=
  SimpleGraph.Walk.cons (v := ![true, false, true])
    (by exact SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one.mpr (by decide))
    (SimpleGraph.Walk.cons (v := ![true, false, false])
      (by exact SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one.mpr (by decide))
      (SimpleGraph.Walk.cons
        (by exact SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one.mpr (by decide)) .nil))

private lemma antipode_vec3 (a b c : Bool) :
    ![!a, !b, !c] = fun i : Fin 3 ↦ !(![a, b, c] i) := by
  funext i; fin_cases i <;> rfl

/-- `fig2RedWalk` is a maximal geodesic in $Q_3$. -/
theorem isMaximalGeodesic_fig2RedWalk : fig2RedWalk.IsMaximalGeodesic := by
  rw [SimpleGraph.isMaximalGeodesic_hypercubeGraph_iff]
  refine ⟨?_, antipode_vec3 false false false⟩
  rw [SimpleGraph.Walk.isGeodesic_iff, SimpleGraph.dist_hypercubeGraph]
  exact (rfl : fig2RedWalk.length = 3).trans (by decide)

/-- `fig2BlueWalk` is a maximal geodesic in $Q_3$. -/
theorem isMaximalGeodesic_fig2BlueWalk : fig2BlueWalk.IsMaximalGeodesic := by
  rw [SimpleGraph.isMaximalGeodesic_hypercubeGraph_iff]
  refine ⟨?_, antipode_vec3 true false false⟩
  rw [SimpleGraph.Walk.isGeodesic_iff, SimpleGraph.dist_hypercubeGraph]
  exact (rfl : fig2BlueWalk.length = 3).trans (by decide)

/-- `fig2GreenWalk` is a maximal geodesic in $Q_3$. -/
theorem isMaximalGeodesic_fig2GreenWalk : fig2GreenWalk.IsMaximalGeodesic := by
  rw [SimpleGraph.isMaximalGeodesic_hypercubeGraph_iff]
  refine ⟨?_, antipode_vec3 false true false⟩
  rw [SimpleGraph.Walk.isGeodesic_iff, SimpleGraph.dist_hypercubeGraph]
  exact (rfl : fig2GreenWalk.length = 3).trans (by decide)

/-- `fig2MagentaWalk` is a maximal geodesic in $Q_3$. -/
theorem isMaximalGeodesic_fig2MagentaWalk : fig2MagentaWalk.IsMaximalGeodesic := by
  rw [SimpleGraph.isMaximalGeodesic_hypercubeGraph_iff]
  refine ⟨?_, antipode_vec3 false false true⟩
  rw [SimpleGraph.Walk.isGeodesic_iff, SimpleGraph.dist_hypercubeGraph]
  exact (rfl : fig2MagentaWalk.length = 3).trans (by decide)

/-- The four-element family of antipodal maximal geodesics in $Q_3$ (`fig2RedWalk`, `fig2BlueWalk`,
`fig2GreenWalk`, `fig2MagentaWalk`). -/
def fig2Q3Packing :
    Finset (Σ u v : Fin 3 → Bool, (SimpleGraph.hypercubeGraph 3).Walk u v) :=
  {⟨![false, false, false], ![true, true, true], fig2RedWalk⟩,
   ⟨![true, false, false], ![false, true, true], fig2BlueWalk⟩,
   ⟨![false, true, false], ![true, false, true], fig2GreenWalk⟩,
   ⟨![false, false, true], ![true, true, false], fig2MagentaWalk⟩}

/-- `fig2Q3Packing` has cardinality `4`. -/
theorem card_fig2Q3Packing : fig2Q3Packing.card = 4 := by
  have h1 : (⟨![false, false, false], ![true, true, true], fig2RedWalk⟩ :
      Σ u v : Fin 3 → Bool, (SimpleGraph.hypercubeGraph 3).Walk u v) ∉
      ({⟨![true, false, false], ![false, true, true], fig2BlueWalk⟩,
        ⟨![false, true, false], ![true, false, true], fig2GreenWalk⟩,
        ⟨![false, false, true], ![true, true, false], fig2MagentaWalk⟩} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h)
    · exact Bool.false_ne_true (congrFun (congrArg Sigma.fst h) 0)
    · exact Bool.false_ne_true (congrFun (congrArg Sigma.fst h) 1)
    · exact Bool.false_ne_true (congrFun (congrArg Sigma.fst h) 2)
  have h2 : (⟨![true, false, false], ![false, true, true], fig2BlueWalk⟩ :
      Σ u v : Fin 3 → Bool, (SimpleGraph.hypercubeGraph 3).Walk u v) ∉
      ({⟨![false, true, false], ![true, false, true], fig2GreenWalk⟩,
        ⟨![false, false, true], ![true, true, false], fig2MagentaWalk⟩} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h) <;> exact Bool.false_ne_true (congrFun (congrArg Sigma.fst h) 0).symm
  have h3 : (⟨![false, true, false], ![true, false, true], fig2GreenWalk⟩ :
      Σ u v : Fin 3 → Bool, (SimpleGraph.hypercubeGraph 3).Walk u v) ≠
      ⟨![false, false, true], ![true, true, false], fig2MagentaWalk⟩ := fun h ↦
    Bool.false_ne_true (congrFun (congrArg Sigma.fst h) 1).symm
  simp [fig2Q3Packing, h1, h2, h3]

/-- Every walk in `fig2Q3Packing` is a maximal geodesic in $Q_3$. -/
theorem isMaximalGeodesic_of_mem_fig2Q3Packing
    {p : Σ u v : Fin 3 → Bool, (SimpleGraph.hypercubeGraph 3).Walk u v}
    (hp : p ∈ fig2Q3Packing) :
    p.2.2.IsMaximalGeodesic := by
  simp only [fig2Q3Packing, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact isMaximalGeodesic_fig2RedWalk
  · exact isMaximalGeodesic_fig2BlueWalk
  · exact isMaximalGeodesic_fig2GreenWalk
  · exact isMaximalGeodesic_fig2MagentaWalk

private lemma list_edges_disjoint {α : Type*} {l₁ l₂ : List (Sym2 α)}
    (h : (l₁ ++ l₂).Nodup) : ∀ e, e ∈ l₁ → e ∉ l₂ :=
  fun _ he₁ he₂ ↦ (List.nodup_append.mp h).2.2 _ he₁ _ he₂ rfl

/-- Distinct walks in `fig2Q3Packing` are pairwise edge-disjoint. -/
theorem pairwise_edges_disjoint_fig2Q3Packing :
    ∀ p ∈ fig2Q3Packing, ∀ q ∈ fig2Q3Packing,
      p ≠ q → ∀ e, e ∈ p.2.2.edges → e ∉ q.2.2.edges := by
  have hall : (fig2RedWalk.edges ++ fig2BlueWalk.edges ++
      fig2GreenWalk.edges ++ fig2MagentaWalk.edges).Nodup := by
    change ([s(![false, false, false], ![false, true, false]),
        s(![false, true, false], ![false, true, true]),
        s(![false, true, true], ![true, true, true])] ++
      [s(![true, false, false], ![false, false, false]),
        s(![false, false, false], ![false, false, true]),
        s(![false, false, true], ![false, true, true])] ++
      [s(![false, true, false], ![true, true, false]),
        s(![true, true, false], ![true, true, true]),
        s(![true, true, true], ![true, false, true])] ++
      [s(![false, false, true], ![true, false, true]),
        s(![true, false, true], ![true, false, false]),
        s(![true, false, false], ![true, true, false])]).Nodup
    decide
  obtain ⟨⟨⟨_, _, hRB⟩, _, hRBG⟩, _, hRBGM⟩ :=
    (List.nodup_append.mp hall).imp_left fun h ↦
      (List.nodup_append.mp h).imp_left List.nodup_append.mp
  intro p hp q hq hpq e hep heq
  simp only [fig2Q3Packing, Finset.mem_insert, Finset.mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
  · exact hpq rfl
  · exact hRB _ hep _ heq rfl
  · exact hRBG _ (List.mem_append_left _ hep) _ heq rfl
  · exact hRBGM _ (List.mem_append_left _ (List.mem_append_left _ hep)) _ heq rfl
  · exact hRB _ heq _ hep rfl
  · exact hpq rfl
  · exact hRBG _ (List.mem_append_right _ hep) _ heq rfl
  · exact hRBGM _ (List.mem_append_left _ (List.mem_append_right _ hep)) _ heq rfl
  · exact hRBG _ (List.mem_append_left _ heq) _ hep rfl
  · exact hRBG _ (List.mem_append_right _ heq) _ hep rfl
  · exact hpq rfl
  · exact hRBGM _ (List.mem_append_right _ hep) _ heq rfl
  · exact hRBGM _ (List.mem_append_left _ (List.mem_append_left _ heq)) _ hep rfl
  · exact hRBGM _ (List.mem_append_left _ (List.mem_append_right _ heq)) _ hep rfl
  · exact hRBGM _ (List.mem_append_right _ heq) _ hep rfl
  · exact hpq rfl

/-- The four maximal geodesics in `fig2Q3Packing` partition all twelve edges of $Q_3$. -/
theorem biUnion_edges_fig2Q3Packing_eq_edgeFinset :
    fig2Q3Packing.biUnion (fun p ↦ p.2.2.edges.toFinset) =
      (SimpleGraph.hypercubeGraph 3).edgeFinset := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro e he
    obtain ⟨p, -, hep⟩ := Finset.mem_biUnion.mp he
    exact SimpleGraph.mem_edgeFinset.mpr (p.2.2.edges_subset_edgeSet (List.mem_toFinset.mp hep))
  · have hdisj : (fig2Q3Packing : Set _).PairwiseDisjoint
        (fun p : Σ u v : Fin 3 → Bool, (SimpleGraph.hypercubeGraph 3).Walk u v ↦
          p.2.2.edges.toFinset) :=
      fun p hp q hq hpq ↦ Finset.disjoint_left.mpr fun e hep heq ↦
        pairwise_edges_disjoint_fig2Q3Packing p hp q hq hpq e
          (List.mem_toFinset.mp hep) (List.mem_toFinset.mp heq)
    have hcard_each : ∀ p ∈ fig2Q3Packing, p.2.2.edges.toFinset.card = 3 := by
      intro p hp
      have hmax := isMaximalGeodesic_of_mem_fig2Q3Packing hp
      rw [List.toFinset_card_of_nodup hmax.isPath.edges_nodup, SimpleGraph.Walk.length_edges,
        SimpleGraph.length_eq_of_isMaximalGeodesic_hypercubeGraph hmax]
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard_each, Finset.sum_const, smul_eq_mul,
      card_fig2Q3Packing, SimpleGraph.card_edgeFinset_hypercubeGraph]
    decide

/-- Coordinate-zero graph homomorphism
`SimpleGraph.hypercubeGraph k →g SimpleGraph.hypercubeGraph (k + 1)` sending `x` to
`Fin.cons b x`. -/
abbrev subcubeHom (k : ℕ) (b : Bool) :
    SimpleGraph.hypercubeGraph k →g SimpleGraph.hypercubeGraph (k + 1) where
  toFun x := @Fin.cons k (fun _ ↦ Bool) b x
  map_rel' h := by exact (cons_adj_iff b _ _).mpr h

/-- Lift a walk `p : x → y` in $Q_k$ into $Q_k^0 \subseteq Q_{k+1}$ (`Fin.cons false ·`) and
append the coordinate-zero cut edge `(0 y) — (1 y)` (`P' : (0 x) ... (0 y)(1 y)`). -/
def liftMaxGeodesicZero {k : ℕ} {x y : Fin k → Bool}
    (p : (SimpleGraph.hypercubeGraph k).Walk x y) :
    (SimpleGraph.hypercubeGraph (k + 1)).Walk
      (@Fin.cons k (fun _ ↦ Bool) false x) (@Fin.cons k (fun _ ↦ Bool) true y) :=
  (p.map (subcubeHom k false)).concat (adj_cons_false_true y)

/-- Definitional expansion of `liftMaxGeodesicZero`. -/
theorem liftMaxGeodesicZero_def {k : ℕ} {x y : Fin k → Bool}
    (p : (SimpleGraph.hypercubeGraph k).Walk x y) :
    liftMaxGeodesicZero p = (p.map (subcubeHom k false)).concat (adj_cons_false_true y) := rfl

/-- Lift `p.reverse : y → x` in $Q_k$ into $Q_k^1 \subseteq Q_{k+1}$ (`Fin.cons true ·`) and
append the coordinate-zero cut edge `(1 x) — (0 x)` (`P'' : (1 y) ... (1 x)(0 x)`). -/
def liftMaxGeodesicOne {k : ℕ} {x y : Fin k → Bool}
    (p : (SimpleGraph.hypercubeGraph k).Walk x y) :
    (SimpleGraph.hypercubeGraph (k + 1)).Walk
      (@Fin.cons k (fun _ ↦ Bool) true y) (@Fin.cons k (fun _ ↦ Bool) false x) :=
  (p.reverse.map (subcubeHom k true)).concat (adj_cons_true_false x)

/-- Definitional expansion of `liftMaxGeodesicOne`. -/
theorem liftMaxGeodesicOne_def {k : ℕ} {x y : Fin k → Bool}
    (p : (SimpleGraph.hypercubeGraph k).Walk x y) :
    liftMaxGeodesicOne p =
      (p.reverse.map (subcubeHom k true)).concat (adj_cons_true_false x) := rfl

/-- Whenever `p` is a maximal geodesic in $Q_k$, `liftMaxGeodesicZero p` is a maximal geodesic in
$Q_{k+1}$. -/
theorem isMaximalGeodesic_liftMaxGeodesicZero {k : ℕ} {x y : Fin k → Bool}
    {p : (SimpleGraph.hypercubeGraph k).Walk x y} (hp : p.IsMaximalGeodesic) :
    (liftMaxGeodesicZero p).IsMaximalGeodesic := by
  obtain ⟨_, rfl⟩ := (SimpleGraph.isMaximalGeodesic_hypercubeGraph_iff p).mp hp
  have hlen : p.length = k := SimpleGraph.length_eq_of_isMaximalGeodesic_hypercubeGraph hp
  rw [SimpleGraph.isMaximalGeodesic_hypercubeGraph_iff]
  have hant : @Fin.cons k (fun _ ↦ Bool) true (fun i ↦ !(x i)) =
      fun j ↦ !(@Fin.cons k (fun _ ↦ Bool) false x j) := by
    funext j; cases j using Fin.cases <;> simp
  refine ⟨?_, hant⟩
  have hl : (liftMaxGeodesicZero p).length = k + 1 := by
    rw [liftMaxGeodesicZero, SimpleGraph.Walk.length_concat, SimpleGraph.Walk.length_map, hlen]
  rw [SimpleGraph.Walk.isGeodesic_iff, hl, SimpleGraph.dist_hypercubeGraph, hant]
  simp [hammingDist]

/-- Whenever `p` is a maximal geodesic in $Q_k$, `liftMaxGeodesicOne p` is a maximal geodesic in
$Q_{k+1}$. -/
theorem isMaximalGeodesic_liftMaxGeodesicOne {k : ℕ} {x y : Fin k → Bool}
    {p : (SimpleGraph.hypercubeGraph k).Walk x y} (hp : p.IsMaximalGeodesic) :
    (liftMaxGeodesicOne p).IsMaximalGeodesic := by
  obtain ⟨_, rfl⟩ := (SimpleGraph.isMaximalGeodesic_hypercubeGraph_iff p).mp hp
  have hlen : p.length = k := SimpleGraph.length_eq_of_isMaximalGeodesic_hypercubeGraph hp
  rw [SimpleGraph.isMaximalGeodesic_hypercubeGraph_iff]
  have hant : @Fin.cons k (fun _ ↦ Bool) false x =
      fun j ↦ !(@Fin.cons k (fun _ ↦ Bool) true (fun i ↦ !(x i)) j) := by
    funext j; cases j using Fin.cases <;> simp
  refine ⟨?_, hant⟩
  have hl : (liftMaxGeodesicOne p).length = k + 1 := by
    rw [liftMaxGeodesicOne, SimpleGraph.Walk.length_concat, SimpleGraph.Walk.length_map,
      SimpleGraph.Walk.length_reverse, hlen]
  rw [SimpleGraph.Walk.isGeodesic_iff, hl, SimpleGraph.dist_hypercubeGraph, hant]
  simp [hammingDist]

private lemma liftZeroSigma_inj (k : ℕ) :
    Function.Injective
      (fun p : Σ u v : Fin k → Bool, (SimpleGraph.hypercubeGraph k).Walk u v ↦
        (⟨@Fin.cons k (fun _ ↦ Bool) false p.1, @Fin.cons k (fun _ ↦ Bool) true p.2.1,
          liftMaxGeodesicZero p.2.2⟩ :
          Σ u v : Fin (k + 1) → Bool, (SimpleGraph.hypercubeGraph (k + 1)).Walk u v)) := by
  rintro ⟨u₁, v₁, p₁⟩ ⟨u₂, v₂, p₂⟩ h
  have hu : u₁ = u₂ := cons_inj false (congrArg Sigma.fst h); subst hu
  have h2 := eq_of_heq (Sigma.ext_iff.mp h).2
  have hv : v₁ = v₂ := cons_inj true (congrArg Sigma.fst h2); subst hv
  have hp : liftMaxGeodesicZero p₁ = liftMaxGeodesicZero p₂ := eq_of_heq (Sigma.ext_iff.mp h2).2
  have hsup := congrArg SimpleGraph.Walk.support hp
  rw [liftMaxGeodesicZero, liftMaxGeodesicZero, SimpleGraph.Walk.support_concat,
    SimpleGraph.Walk.support_concat, SimpleGraph.Walk.support_map,
    SimpleGraph.Walk.support_map] at hsup
  have hpsup := List.map_injective_iff.mpr (cons_inj false) (List.append_inj_left' hsup rfl)
  exact congrArg (fun w ↦ (⟨u₁, v₁, w⟩ : Σ u v, _)) (SimpleGraph.Walk.ext_support hpsup)

private lemma liftOneSigma_inj (k : ℕ) :
    Function.Injective
      (fun p : Σ u v : Fin k → Bool, (SimpleGraph.hypercubeGraph k).Walk u v ↦
        (⟨@Fin.cons k (fun _ ↦ Bool) true p.2.1, @Fin.cons k (fun _ ↦ Bool) false p.1,
          liftMaxGeodesicOne p.2.2⟩ :
          Σ u v : Fin (k + 1) → Bool, (SimpleGraph.hypercubeGraph (k + 1)).Walk u v)) := by
  rintro ⟨u₁, v₁, p₁⟩ ⟨u₂, v₂, p₂⟩ h
  have hv : v₁ = v₂ := cons_inj true (congrArg Sigma.fst h); subst hv
  have h2 := eq_of_heq (Sigma.ext_iff.mp h).2
  have hu : u₁ = u₂ := cons_inj false (congrArg Sigma.fst h2); subst hu
  have hp : liftMaxGeodesicOne p₁ = liftMaxGeodesicOne p₂ := eq_of_heq (Sigma.ext_iff.mp h2).2
  have hsup := congrArg SimpleGraph.Walk.support hp
  rw [liftMaxGeodesicOne, liftMaxGeodesicOne, SimpleGraph.Walk.support_concat,
    SimpleGraph.Walk.support_concat, SimpleGraph.Walk.support_map,
    SimpleGraph.Walk.support_map] at hsup
  have hrev := SimpleGraph.Walk.ext_support
    (List.map_injective_iff.mpr (cons_inj true) (List.append_inj_left' hsup rfl))
  have hp_eq : p₁ = p₂ := by rw [← p₁.reverse_reverse, ← p₂.reverse_reverse, hrev]
  exact congrArg (fun w ↦ (⟨u₁, v₁, w⟩ : Σ u v, _)) hp_eq

/-- Double a family `ℱ` of walks in $Q_k$ into $Q_{k+1}$ via `liftMaxGeodesicZero` and
`liftMaxGeodesicOne`. -/
def doubleHypercubePacking {k : ℕ}
    (ℱ : Finset (Σ u v : Fin k → Bool, (SimpleGraph.hypercubeGraph k).Walk u v)) :
    Finset (Σ u v : Fin (k + 1) → Bool, (SimpleGraph.hypercubeGraph (k + 1)).Walk u v) :=
  ℱ.map ⟨fun p ↦ ⟨@Fin.cons k (fun _ ↦ Bool) false p.1,
      @Fin.cons k (fun _ ↦ Bool) true p.2.1, liftMaxGeodesicZero p.2.2⟩,
    by exact liftZeroSigma_inj k⟩ ∪
  ℱ.map ⟨fun p ↦ ⟨@Fin.cons k (fun _ ↦ Bool) true p.2.1,
      @Fin.cons k (fun _ ↦ Bool) false p.1, liftMaxGeodesicOne p.2.2⟩,
    by exact liftOneSigma_inj k⟩

/-- `doubleHypercubePacking ℱ` has cardinality `2 * ℱ.card`. -/
theorem card_doubleHypercubePacking {k : ℕ}
    (ℱ : Finset (Σ u v : Fin k → Bool, (SimpleGraph.hypercubeGraph k).Walk u v)) :
    (doubleHypercubePacking ℱ).card = 2 * ℱ.card := by
  rw [doubleHypercubePacking, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map,
    two_mul]
  refine Finset.disjoint_left.mpr fun w hw0 hw1 ↦ ?_
  obtain ⟨p, -, rfl⟩ := Finset.mem_map.mp hw0
  obtain ⟨q, -, hq⟩ := Finset.mem_map.mp hw1
  exact Bool.false_ne_true (congrFun (congrArg Sigma.fst hq) 0).symm

/-- If every walk in `ℱ` is a maximal geodesic in $Q_k$, then every walk in
`doubleHypercubePacking ℱ` is a maximal geodesic in $Q_{k+1}$. -/
theorem isMaximalGeodesic_of_mem_doubleHypercubePacking {k : ℕ}
    {ℱ : Finset (Σ u v : Fin k → Bool, (SimpleGraph.hypercubeGraph k).Walk u v)}
    (hmax : ∀ p ∈ ℱ, p.2.2.IsMaximalGeodesic)
    {w : Σ u v : Fin (k + 1) → Bool, (SimpleGraph.hypercubeGraph (k + 1)).Walk u v}
    (hw : w ∈ doubleHypercubePacking ℱ) :
    w.2.2.IsMaximalGeodesic := by
  rcases Finset.mem_union.mp hw with hw0 | hw1
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hw0
    exact isMaximalGeodesic_liftMaxGeodesicZero (hmax p hp)
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hw1
    exact isMaximalGeodesic_liftMaxGeodesicOne (hmax p hp)

private lemma sym2_map_cons_inj {k : ℕ} {b : Bool} {e₁ e₂ : Sym2 (Fin k → Bool)}
    (h : Sym2.map (@Fin.cons k (fun _ ↦ Bool) b) e₁ =
      Sym2.map (@Fin.cons k (fun _ ↦ Bool) b) e₂) :
    e₁ = e₂ :=
  Sym2.map.injective (cons_inj b) h

private lemma sym2_map_cons_ne_cut {k : ℕ} {b : Bool} (e : Sym2 (Fin k → Bool))
    (z : Fin k → Bool) :
    Sym2.map (@Fin.cons k (fun _ ↦ Bool) b) e ≠
      s(@Fin.cons k (fun _ ↦ Bool) false z, @Fin.cons k (fun _ ↦ Bool) true z) := by
  induction e using Sym2.ind with
  | _ u v =>
    intro h
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases b
    · exact Bool.false_ne_true (congrFun h2 0)
    · exact Bool.false_ne_true (congrFun h1 0).symm
    · exact Bool.false_ne_true (congrFun h1 0)
    · exact Bool.false_ne_true (congrFun h2 0).symm

private lemma sym2_map_cons_false_ne_true {k : ℕ} (e₁ e₂ : Sym2 (Fin k → Bool)) :
    Sym2.map (@Fin.cons k (fun _ ↦ Bool) false) e₁ ≠
      Sym2.map (@Fin.cons k (fun _ ↦ Bool) true) e₂ := by
  induction e₁ using Sym2.ind with
  | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with
    | _ u₂ v₂ =>
      intro h
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        exact Bool.false_ne_true (congrFun h1 0)

private lemma cut_edge_inj {k : ℕ} {x y : Fin k → Bool}
    (h : (s(@Fin.cons k (fun _ ↦ Bool) false x, @Fin.cons k (fun _ ↦ Bool) true x) :
        Sym2 (Fin (k + 1) → Bool)) =
      s(@Fin.cons k (fun _ ↦ Bool) false y, @Fin.cons k (fun _ ↦ Bool) true y)) :
    x = y := by
  rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact cons_inj false h1
  · exact (Bool.false_ne_true (congrFun h1 0)).elim

private lemma mem_edges_liftZero_iff {k : ℕ} {x y : Fin k → Bool}
    (p : (SimpleGraph.hypercubeGraph k).Walk x y) (e : Sym2 (Fin (k + 1) → Bool)) :
    e ∈ (liftMaxGeodesicZero p).edges ↔
      (∃ e₀ ∈ p.edges, e = Sym2.map (@Fin.cons k (fun _ ↦ Bool) false) e₀) ∨
        e = s(@Fin.cons k (fun _ ↦ Bool) false y, @Fin.cons k (fun _ ↦ Bool) true y) := by
  rw [liftMaxGeodesicZero, SimpleGraph.Walk.edges_concat, SimpleGraph.Walk.edges_map,
    List.concat_eq_append, List.mem_append, List.mem_singleton, List.mem_map]
  exact ⟨fun h ↦ h.elim (fun ⟨e₀, he₀, he⟩ ↦ Or.inl ⟨e₀, he₀, he.symm⟩) Or.inr,
    fun h ↦ h.elim (fun ⟨e₀, he₀, he⟩ ↦ Or.inl ⟨e₀, he₀, he.symm⟩) Or.inr⟩

private lemma mem_edges_liftOne_iff {k : ℕ} {x y : Fin k → Bool}
    (p : (SimpleGraph.hypercubeGraph k).Walk x y) (e : Sym2 (Fin (k + 1) → Bool)) :
    e ∈ (liftMaxGeodesicOne p).edges ↔
      (∃ e₀ ∈ p.edges, e = Sym2.map (@Fin.cons k (fun _ ↦ Bool) true) e₀) ∨
        e = s(@Fin.cons k (fun _ ↦ Bool) false x, @Fin.cons k (fun _ ↦ Bool) true x) := by
  rw [liftMaxGeodesicOne, SimpleGraph.Walk.edges_concat, SimpleGraph.Walk.edges_map,
    SimpleGraph.Walk.edges_reverse, List.concat_eq_append, List.mem_append, List.mem_singleton,
    List.mem_map]
  constructor
  · rintro (⟨e₀, he₀, he⟩ | he)
    · exact Or.inl ⟨e₀, List.mem_reverse.mp he₀, he.symm⟩
    · exact Or.inr (he.trans Sym2.eq_swap)
  · rintro (⟨e₀, he₀, he⟩ | he)
    · exact Or.inl ⟨e₀, List.mem_reverse.mpr he₀, he.symm⟩
    · exact Or.inr (he.trans Sym2.eq_swap)

/-- Whenever `1 ≤ k` and `ℱ` is a family of pairwise edge-disjoint maximal geodesics in $Q_k$
with pairwise distinct endpoints, `doubleHypercubePacking ℱ` is pairwise edge-disjoint in
$Q_{k+1}$. -/
theorem pairwise_edges_disjoint_doubleHypercubePacking {k : ℕ} (hk : 1 ≤ k)
    {ℱ : Finset (Σ u v : Fin k → Bool, (SimpleGraph.hypercubeGraph k).Walk u v)}
    (hmax : ∀ p ∈ ℱ, p.2.2.IsMaximalGeodesic)
    (hedges : ∀ p ∈ ℱ, ∀ q ∈ ℱ, p ≠ q → ∀ e, e ∈ p.2.2.edges → e ∉ q.2.2.edges)
    (hend : ∀ p ∈ ℱ, ∀ q ∈ ℱ, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2.1) :
    ∀ w₁ ∈ doubleHypercubePacking ℱ, ∀ w₂ ∈ doubleHypercubePacking ℱ,
      w₁ ≠ w₂ → ∀ e, e ∈ w₁.2.2.edges → e ∉ w₂.2.2.edges := by
  have hne_self : ∀ p ∈ ℱ, p.1 ≠ p.2.1 := fun p hp heq ↦ by
    obtain ⟨-, hy⟩ := (SimpleGraph.isMaximalGeodesic_hypercubeGraph_iff p.2.2).mp (hmax p hp)
    exact Bool.not_ne_self (p.1 ⟨0, hk⟩) (congrFun (heq.trans hy) ⟨0, hk⟩).symm
  have hv_inj : ∀ p ∈ ℱ, ∀ q ∈ ℱ, p ≠ q → p.2.1 ≠ q.2.1 := fun p hp q hq hpq hv ↦ by
    obtain ⟨-, hyp⟩ := (SimpleGraph.isMaximalGeodesic_hypercubeGraph_iff p.2.2).mp (hmax p hp)
    obtain ⟨-, hyq⟩ := (SimpleGraph.isMaximalGeodesic_hypercubeGraph_iff q.2.2).mp (hmax q hq)
    exact (hend p hp q hq hpq).1 (funext fun i ↦
      Bool.not_inj (congrFun (hyp.symm.trans (hv.trans hyq)) i))
  intro w₁ hw₁ w₂ hw₂ hwne e₀ he₁ he₂
  rcases Finset.mem_union.mp hw₁ with hw₁0 | hw₁1 <;>
    rcases Finset.mem_union.mp hw₂ with hw₂0 | hw₂1
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hw₁0
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hw₂0
    have hpq : p ≠ q := fun h ↦ hwne (congrArg _ h)
    rcases (mem_edges_liftZero_iff p.2.2 e₀).mp he₁ with ⟨e₁, he₁p, rfl⟩ | rfl <;>
      rcases (mem_edges_liftZero_iff q.2.2 _).mp he₂ with ⟨e₂, he₂q, heq⟩ | heq
    · exact hedges p hp q hq hpq e₁ he₁p (sym2_map_cons_inj heq ▸ he₂q)
    · exact sym2_map_cons_ne_cut e₁ q.2.1 heq
    · exact sym2_map_cons_ne_cut e₂ p.2.1 heq.symm
    · exact hv_inj p hp q hq hpq (cut_edge_inj heq)
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hw₁0
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hw₂1
    rcases (mem_edges_liftZero_iff p.2.2 e₀).mp he₁ with ⟨e₁, _, rfl⟩ | rfl <;>
      rcases (mem_edges_liftOne_iff q.2.2 _).mp he₂ with ⟨e₂, _, heq⟩ | heq
    · exact sym2_map_cons_false_ne_true e₁ e₂ heq
    · exact sym2_map_cons_ne_cut e₁ q.1 heq
    · exact sym2_map_cons_ne_cut e₂ p.2.1 heq.symm
    · by_cases hpq : q = p
      · subst hpq; exact hne_self q hq (cut_edge_inj heq).symm
      · exact (hend q hq p hp hpq).2 (cut_edge_inj heq).symm
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hw₁1
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hw₂0
    rcases (mem_edges_liftOne_iff p.2.2 e₀).mp he₁ with ⟨e₁, _, rfl⟩ | rfl <;>
      rcases (mem_edges_liftZero_iff q.2.2 _).mp he₂ with ⟨e₂, _, heq⟩ | heq
    · exact sym2_map_cons_false_ne_true e₂ e₁ heq.symm
    · exact sym2_map_cons_ne_cut e₁ q.2.1 heq
    · exact sym2_map_cons_ne_cut e₂ p.1 heq.symm
    · by_cases hpq : p = q
      · subst hpq; exact hne_self p hp (cut_edge_inj heq)
      · exact (hend p hp q hq hpq).2 (cut_edge_inj heq)
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hw₁1
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hw₂1
    have hpq : p ≠ q := fun h ↦ hwne (congrArg _ h)
    rcases (mem_edges_liftOne_iff p.2.2 e₀).mp he₁ with ⟨e₁, he₁p, rfl⟩ | rfl <;>
      rcases (mem_edges_liftOne_iff q.2.2 _).mp he₂ with ⟨e₂, he₂q, heq⟩ | heq
    · exact hedges p hp q hq hpq e₁ he₁p (sym2_map_cons_inj heq ▸ he₂q)
    · exact sym2_map_cons_ne_cut e₁ q.1 heq
    · exact sym2_map_cons_ne_cut e₂ p.1 heq.symm
    · exact (hend p hp q hq hpq).1 (cut_edge_inj heq)

/-- The explicit red maximal geodesic `0000 → 0010 → 0011 → 0111 → 1111` in $Q_4$. -/
def fig3RedWalk :
    (SimpleGraph.hypercubeGraph 4).Walk ![false, false, false, false] ![true, true, true, true] :=
  SimpleGraph.Walk.cons (v := ![false, false, true, false])
    (by exact SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one.mpr (by decide))
    (SimpleGraph.Walk.cons (v := ![false, false, true, true])
      (by exact SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one.mpr (by decide))
      (SimpleGraph.Walk.cons (v := ![false, true, true, true])
        (by exact SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one.mpr (by decide))
        (SimpleGraph.Walk.cons
          (by exact SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one.mpr (by decide)) .nil)))

/-- The explicit blue maximal geodesic `1111 → 1011 → 1010 → 1000 → 0000` in $Q_4$. -/
def fig3BlueWalk :
    (SimpleGraph.hypercubeGraph 4).Walk ![true, true, true, true] ![false, false, false, false] :=
  SimpleGraph.Walk.cons (v := ![true, false, true, true])
    (by exact SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one.mpr (by decide))
    (SimpleGraph.Walk.cons (v := ![true, false, true, false])
      (by exact SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one.mpr (by decide))
      (SimpleGraph.Walk.cons (v := ![true, false, false, false])
        (by exact SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one.mpr (by decide))
        (SimpleGraph.Walk.cons
          (by exact SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one.mpr (by decide)) .nil)))

private lemma cons_vec3_eq (b a c d : Bool) :
    @Fin.cons 3 (fun _ ↦ Bool) b ![a, c, d] = ![b, a, c, d] := by
  funext i; fin_cases i <;> rfl

/-- Applying `liftMaxGeodesicZero` to `fig2RedWalk` yields `fig3RedWalk`. -/
theorem fig3RedWalk_eq :
    (liftMaxGeodesicZero fig2RedWalk).copy
        (by exact cons_vec3_eq false false false false)
        (by exact cons_vec3_eq true true true true) =
      fig3RedWalk := by
  apply SimpleGraph.Walk.ext_support
  rw [SimpleGraph.Walk.support_copy, liftMaxGeodesicZero, SimpleGraph.Walk.support_concat,
    SimpleGraph.Walk.support_map]
  change (List.map (@Fin.cons 3 (fun _ ↦ Bool) false)
      [ ![false, false, false], ![false, true, false], ![false, true, true],
        ![true, true, true] ]).concat
      (@Fin.cons 3 (fun _ ↦ Bool) true ![true, true, true]) =
    [ ![false, false, false, false], ![false, false, true, false], ![false, false, true, true],
      ![false, true, true, true], ![true, true, true, true] ]
  simp only [List.map_cons, List.map_nil, List.concat_eq_append, List.cons_append,
    List.nil_append, cons_vec3_eq]

/-- Applying `liftMaxGeodesicOne` to `fig2RedWalk` yields `fig3BlueWalk`. -/
theorem fig3BlueWalk_eq :
    (liftMaxGeodesicOne fig2RedWalk).copy
        (by exact cons_vec3_eq true true true true)
        (by exact cons_vec3_eq false false false false) =
      fig3BlueWalk := by
  apply SimpleGraph.Walk.ext_support
  rw [SimpleGraph.Walk.support_copy, liftMaxGeodesicOne, SimpleGraph.Walk.support_concat,
    SimpleGraph.Walk.support_map, SimpleGraph.Walk.support_reverse]
  change (List.map (@Fin.cons 3 (fun _ ↦ Bool) true)
      [ ![false, false, false], ![false, true, false], ![false, true, true],
        ![true, true, true] ].reverse).concat
      (@Fin.cons 3 (fun _ ↦ Bool) false ![false, false, false]) =
    [ ![true, true, true, true], ![true, false, true, true], ![true, false, true, false],
      ![true, false, false, false], ![false, false, false, false] ]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, List.concat_eq_append, cons_vec3_eq]

/-- `fig3RedWalk` and `fig3BlueWalk` are edge-disjoint maximal geodesics in $Q_4$. -/
theorem edges_disjoint_fig3RedWalk_fig3BlueWalk :
    fig3RedWalk.IsMaximalGeodesic ∧
      fig3BlueWalk.IsMaximalGeodesic ∧
      ∀ e, e ∈ fig3RedWalk.edges → e ∉ fig3BlueWalk.edges := by
  have hR : fig3RedWalk.IsMaximalGeodesic := by
    rw [SimpleGraph.isMaximalGeodesic_hypercubeGraph_iff]
    refine ⟨?_, by funext i; fin_cases i <;> rfl⟩
    rw [SimpleGraph.Walk.isGeodesic_iff, SimpleGraph.dist_hypercubeGraph]
    exact (rfl : fig3RedWalk.length = 4).trans (by decide)
  have hB : fig3BlueWalk.IsMaximalGeodesic := by
    rw [SimpleGraph.isMaximalGeodesic_hypercubeGraph_iff]
    refine ⟨?_, by funext i; fin_cases i <;> rfl⟩
    rw [SimpleGraph.Walk.isGeodesic_iff, SimpleGraph.dist_hypercubeGraph]
    exact (rfl : fig3BlueWalk.length = 4).trans (by decide)
  refine ⟨hR, hB, list_edges_disjoint
    (l₁ := [s(![false, false, false, false], ![false, false, true, false]),
      s(![false, false, true, false], ![false, false, true, true]),
      s(![false, false, true, true], ![false, true, true, true]),
      s(![false, true, true, true], ![true, true, true, true])])
    (l₂ := [s(![true, true, true, true], ![true, false, true, true]),
      s(![true, false, true, true], ![true, false, true, false]),
      s(![true, false, true, false], ![true, false, false, false]),
      s(![true, false, false, false], ![false, false, false, false])]) (by decide)⟩

/-- First antipodal maximal geodesic `00 → 01 → 11` in $Q_2$. -/
def q2MaxGeodesicZero :
    (SimpleGraph.hypercubeGraph 2).Walk ![false, false] ![true, true] :=
  SimpleGraph.Walk.cons
    (v := ![false, true])
    (by exact SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one.mpr (by decide))
    (SimpleGraph.Walk.cons
      (by exact SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one.mpr (by decide))
      SimpleGraph.Walk.nil)

/-- Second antipodal maximal geodesic `11 → 10 → 00` in $Q_2$, sharing endpoints with
`q2MaxGeodesicZero`. -/
def q2MaxGeodesicOne :
    (SimpleGraph.hypercubeGraph 2).Walk ![true, true] ![false, false] :=
  SimpleGraph.Walk.cons
    (v := ![true, false])
    (by exact SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one.mpr (by decide))
    (SimpleGraph.Walk.cons
      (by exact SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one.mpr (by decide))
      SimpleGraph.Walk.nil)

/-- Concrete $Q_2 \to Q_3$ witness showing that endpoint distinctness cannot be omitted when
doubling edge-disjoint maximal geodesics via `liftMaxGeodesicZero` and `liftMaxGeodesicOne`:
`q2MaxGeodesicZero` and `q2MaxGeodesicOne` are edge-disjoint maximal geodesics in $Q_2$, yet
`liftMaxGeodesicOne q2MaxGeodesicZero` and `liftMaxGeodesicZero q2MaxGeodesicOne` share the
coordinate-zero cut edge `s(000, 100)` in $Q_3$. -/
theorem not_edges_disjoint_lift_of_shared_endpoints :
    q2MaxGeodesicZero.IsMaximalGeodesic ∧
      q2MaxGeodesicOne.IsMaximalGeodesic ∧
      (∀ e, e ∈ q2MaxGeodesicZero.edges → e ∉ q2MaxGeodesicOne.edges) ∧
      ∃ e, e ∈ (liftMaxGeodesicOne q2MaxGeodesicZero).edges ∧
        e ∈ (liftMaxGeodesicZero q2MaxGeodesicOne).edges := by
  have h0 : q2MaxGeodesicZero.IsMaximalGeodesic := by
    rw [SimpleGraph.isMaximalGeodesic_hypercubeGraph_iff]
    refine ⟨?_, by funext i; fin_cases i <;> rfl⟩
    rw [SimpleGraph.Walk.isGeodesic_iff, SimpleGraph.dist_hypercubeGraph]
    exact (rfl : q2MaxGeodesicZero.length = 2).trans (by decide)
  have h1 : q2MaxGeodesicOne.IsMaximalGeodesic := by
    rw [SimpleGraph.isMaximalGeodesic_hypercubeGraph_iff]
    refine ⟨?_, by funext i; fin_cases i <;> rfl⟩
    rw [SimpleGraph.Walk.isGeodesic_iff, SimpleGraph.dist_hypercubeGraph]
    exact (rfl : q2MaxGeodesicOne.length = 2).trans (by decide)
  have hdisj : ∀ e, e ∈ q2MaxGeodesicZero.edges → e ∉ q2MaxGeodesicOne.edges :=
    list_edges_disjoint
      (l₁ := [s(![false, false], ![false, true]), s(![false, true], ![true, true])])
      (l₂ := [s(![true, true], ![true, false]), s(![true, false], ![false, false])])
      (by decide)
  refine ⟨h0, h1, hdisj,
    s(@Fin.cons 2 (fun _ ↦ Bool) false ![false, false],
      @Fin.cons 2 (fun _ ↦ Bool) true ![false, false]),
    (mem_edges_liftOne_iff q2MaxGeodesicZero _).mpr (Or.inr rfl),
    (mem_edges_liftZero_iff q2MaxGeodesicOne _).mpr (Or.inr rfl)⟩

end FiguresTwoAndThree

/-! ### 4. Vertex Geodesic Transversal Number of `Q_3` -/

section VertexTransversalQ3

private lemma hypercubeParity_adj_not {r : ℕ} {x y : Fin r → Bool}
    (hadj : (SimpleGraph.hypercubeGraph r).Adj x y) :
    hypercubeParity y = !(hypercubeParity x) := by
  obtain ⟨i, rfl⟩ := SimpleGraph.hypercubeGraph_adj_iff_exists_update_not.mp hadj
  exact hypercubeParity_update_not x i

/-- The vertex geodesic transversal number of $Q_3$ is at most `3`, witnessed by the three nonzero
even-parity vertices `(evenParityFinset 3).erase (fun _ ↦ false)`. -/
theorem geodesicTransversalNum_hypercubeGraph_three_le_three :
    (SimpleGraph.hypercubeGraph 3).geodesicTransversalNum ≤ 3 := by
  let z0 : Fin 3 → Bool := fun _ ↦ false
  let S : Finset (Fin 3 → Bool) := (evenParityFinset 3).erase z0
  have hz0 : z0 ∈ evenParityFinset 3 := by
    rw [mem_evenParityFinset_iff, hypercubeParity]; decide
  have hScard : S.card = 3 := by
    rw [Finset.card_erase_of_mem hz0, card_evenParityFinset (by decide : 1 ≤ 3)]
    rfl
  have hS : (SimpleGraph.hypercubeGraph 3).IsGeodesicTransversal (S : Set (Fin 3 → Bool)) := by
    rw [SimpleGraph.isGeodesicTransversal_def]
    intro u v p hp
    have hlen : p.length = 3 := SimpleGraph.length_eq_of_isMaximalGeodesic_hypercubeGraph hp
    have hnodup : p.support.Nodup := hp.isPath.support_nodup
    cases p with
    | nil => simp at hlen
    | @cons _ w₁ _ h1 p₁ =>
      cases p₁ with
      | nil => simp at hlen
      | @cons _ w₂ _ h2 p₂ =>
        cases p₂ with
        | nil => simp at hlen
        | @cons _ _ _ h3 p₃ =>
          cases p₃ with
          | cons _ _ => simp at hlen
          | nil =>
            simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
              List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnodup
            have hp1 := hypercubeParity_adj_not h1
            have hp2 := hypercubeParity_adj_not h2
            have hp3 := hypercubeParity_adj_not h3
            cases hpu : hypercubeParity u
            · have hpw2 : hypercubeParity w₂ = false := by simp [hp2, hp1, hpu]
              have huw2 : u ≠ w₂ := fun h ↦ hnodup.1 (Or.inr (Or.inl h))
              by_cases huz : u = z0
              · exact ⟨w₂, by simp, Finset.mem_coe.mpr (Finset.mem_erase.mpr
                  ⟨fun hw ↦ huw2 (huz.trans hw.symm), mem_evenParityFinset_iff.mpr hpw2⟩)⟩
              · exact ⟨u, by simp, Finset.mem_coe.mpr (Finset.mem_erase.mpr
                  ⟨huz, mem_evenParityFinset_iff.mpr hpu⟩)⟩
            · have hpw1 : hypercubeParity w₁ = false := by simp [hp1, hpu]
              have hpw3 : hypercubeParity v = false := by simp [hp3, hp2, hp1, hpu]
              have hw1v : w₁ ≠ v := fun h ↦ hnodup.2.1 (Or.inr h)
              by_cases hw1z : w₁ = z0
              · exact ⟨v, by simp, Finset.mem_coe.mpr (Finset.mem_erase.mpr
                  ⟨fun hw ↦ hw1v (hw1z.trans hw.symm), mem_evenParityFinset_iff.mpr hpw3⟩)⟩
              · exact ⟨w₁, by simp, Finset.mem_coe.mpr (Finset.mem_erase.mpr
                  ⟨hw1z, mem_evenParityFinset_iff.mpr hpw1⟩)⟩
  exact (SimpleGraph.geodesicTransversalNum_le_of_isGeodesicTransversal hS).trans_eq hScard

private lemma hypercubeFlipSeq_involutive {n : ℕ} (x : Fin n → Bool) (π : Equiv.Perm (Fin n))
    (s : Fin (n + 1)) :
    SimpleGraph.hypercubeFlipSeq (SimpleGraph.hypercubeFlipSeq x π s) π s = x := by
  funext j; simp only [SimpleGraph.hypercubeFlipSeq_def]; split_ifs <;> simp

private lemma mem_support_hypercubePermWalk_of_flipSeq_eq {n : ℕ} (x : Fin n → Bool)
    (π : Equiv.Perm (Fin n)) (s : Fin (n + 1)) :
    SimpleGraph.hypercubeFlipSeq x π s ∈ (SimpleGraph.hypercubePermWalk x π).support := by
  rw [← SimpleGraph.getVert_hypercubePermWalk x π (Nat.le_of_lt_succ s.isLt)]
  exact SimpleGraph.Walk.getVert_mem_support _ s.val

private lemma exists_perm_both_mem_support_q3 {a b : Fin 3 → Bool} (hab : a ≠ b) :
    ∃ π : Equiv.Perm (Fin 3),
      a ∈ (SimpleGraph.hypercubePermWalk a π).support ∧
        b ∈ (SimpleGraph.hypercubePermWalk a π).support := by
  have ha_mem : ∀ π : Equiv.Perm (Fin 3), a ∈ (SimpleGraph.hypercubePermWalk a π).support :=
    fun _ ↦ SimpleGraph.Walk.start_mem_support _
  have hd_le : hammingDist a b ≤ 3 := by simpa using hammingDist_le_card_fintype (x := a) (y := b)
  have hd_pos : 0 < hammingDist a b := hammingDist_pos.mpr hab
  interval_cases hd : hammingDist a b
  · obtain ⟨i, hne, heq⟩ := SimpleGraph.hypercubeGraph_adj.mp
      (SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one.mpr hd)
    refine ⟨Equiv.swap 0 i, ha_mem _, ?_⟩
    have hb : SimpleGraph.hypercubeFlipSeq a (Equiv.swap 0 i) 1 = b := by
      funext j; rw [SimpleGraph.hypercubeFlipSeq_def, Equiv.symm_swap]
      by_cases hji : j = i
      · subst hji
        simp only [Equiv.swap_apply_right, Fin.val_zero, Fin.val_one, Nat.zero_lt_one, ↓reduceIte]
        cases hxj : a j <;> cases hyj : b j <;> simp_all
      · have hne0 : Equiv.swap (0 : Fin 3) i j ≠ 0 := fun h0 ↦
          hji ((by simpa using congrArg (Equiv.swap (0 : Fin 3) i) h0 :
            j = Equiv.swap (0 : Fin 3) i 0).trans (Equiv.swap_apply_left 0 i))
        have hv0 : (Equiv.swap (0 : Fin 3) i j).val ≠ 0 := fun hv ↦ hne0 (Fin.ext hv)
        have hnotlt : ¬ (Equiv.swap (0 : Fin 3) i j).val < (1 : Fin 4).val := by
          change ¬ (Equiv.swap (0 : Fin 3) i j).val < 1; omega
        split_ifs with hlt
        · exact (hnotlt hlt).elim
        · exact heq j hji
    rw [← hb]; exact mem_support_hypercubePermWalk_of_flipSeq_eq a (Equiv.swap 0 i) 1
  · have hd_not : hammingDist (fun k ↦ !(a k)) b = 1 := by
      have hsum := SimpleGraph.hammingDist_add_hammingDist_not a b
      rw [Fintype.card_fin] at hsum; omega
    obtain ⟨i, hne, heq⟩ := SimpleGraph.hypercubeGraph_adj.mp
      (SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one.mpr hd_not)
    refine ⟨Equiv.swap 2 i, ha_mem _, ?_⟩
    have hb : SimpleGraph.hypercubeFlipSeq a (Equiv.swap 2 i) 2 = b := by
      funext j; rw [SimpleGraph.hypercubeFlipSeq_def, Equiv.symm_swap]
      by_cases hji : j = i
      · subst hji
        have hnotlt : ¬ (Equiv.swap (2 : Fin 3) j j).val < (2 : Fin 4).val := by simp
        split_ifs with hlt
        · exact (hnotlt hlt).elim
        · cases hxj : a j <;> cases hyj : b j <;> simp_all
      · have hne2 : Equiv.swap (2 : Fin 3) i j ≠ 2 := fun h2 ↦
          hji ((by simpa using congrArg (Equiv.swap (2 : Fin 3) i) h2 :
            j = Equiv.swap (2 : Fin 3) i 2).trans (Equiv.swap_apply_left 2 i))
        have hv2 : (Equiv.swap (2 : Fin 3) i j).val ≠ 2 := fun hv ↦ hne2 (Fin.ext hv)
        have hjlt := (Equiv.swap (2 : Fin 3) i j).isLt
        have hlt2 : (Equiv.swap (2 : Fin 3) i j).val < (2 : Fin 4).val := by
          change (Equiv.swap (2 : Fin 3) i j).val < 2; omega
        split_ifs with hlt
        · exact heq j hji
        · exact (hlt hlt2).elim
    rw [← hb]; exact mem_support_hypercubePermWalk_of_flipSeq_eq a (Equiv.swap 2 i) 2
  · have hd_not : hammingDist (fun k ↦ !(a k)) b = 0 := by
      have hsum := SimpleGraph.hammingDist_add_hammingDist_not a b
      rw [Fintype.card_fin] at hsum; omega
    refine ⟨Equiv.refl (Fin 3), ha_mem _, ?_⟩
    rw [(hammingDist_eq_zero.mp hd_not).symm]; exact SimpleGraph.Walk.end_mem_support _

/-- The vertex geodesic transversal number of $Q_3$ (`SimpleGraph.hypercubeGraph 3`) equals `3`. -/
theorem geodesicTransversalNum_hypercubeGraph_three_eq_three :
    (SimpleGraph.hypercubeGraph 3).geodesicTransversalNum = 3 := by
  refine le_antisymm geodesicTransversalNum_hypercubeGraph_three_le_three ?_
  obtain ⟨S, hScard, hS⟩ :=
    (SimpleGraph.hypercubeGraph 3).exists_finset_card_eq_geodesicTransversalNum
  rw [← hScard]
  by_contra! hlt
  let U : Finset ((Fin 3 → Bool) × Equiv.Perm (Fin 3)) := Finset.univ
  have hUcard : U.card = 48 := by
    simp only [U, Finset.card_univ, Fintype.card_prod, Fintype.card_pi, Fintype.card_bool,
      Finset.prod_const, Fintype.card_fin, Fintype.card_perm]
    decide
  let hits : (Fin 3 → Bool) → Finset ((Fin 3 → Bool) × Equiv.Perm (Fin 3)) :=
    fun w ↦ U.filter fun xp ↦ w ∈ (SimpleGraph.hypercubePermWalk xp.1 xp.2).support
  have hhits_le : ∀ w : Fin 3 → Bool, (hits w).card ≤ 24 := by
    intro w
    let cover : Finset ((Fin 3 → Bool) × Equiv.Perm (Fin 3)) :=
      (Finset.univ : Finset (Equiv.Perm (Fin 3))).biUnion fun π ↦
        (Finset.univ : Finset (Fin 4)).image fun s ↦ (SimpleGraph.hypercubeFlipSeq w π s, π)
    have hsub : hits w ⊆ cover := by
      intro ⟨x, π⟩ hxp
      have hmem : w ∈ (SimpleGraph.hypercubePermWalk x π).support := (Finset.mem_filter.mp hxp).2
      obtain ⟨i, hget, hi⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hmem
      rw [SimpleGraph.length_hypercubePermWalk] at hi
      rw [SimpleGraph.getVert_hypercubePermWalk x π hi] at hget
      let s : Fin 4 := ⟨i, Nat.lt_succ_of_le hi⟩
      have hx : x = SimpleGraph.hypercubeFlipSeq w π s := by
        rw [← hget, hypercubeFlipSeq_involutive]
      exact Finset.mem_biUnion.mpr
        ⟨π, Finset.mem_univ π, Finset.mem_image.mpr ⟨s, Finset.mem_univ s, by rw [← hx]⟩⟩
    calc
      (hits w).card ≤ cover.card := Finset.card_le_card hsub
      _ ≤ ∑ _π ∈ (Finset.univ : Finset (Equiv.Perm (Fin 3))), 4 :=
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦
          Finset.card_image_le.trans (by simp))
      _ = 24 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, smul_eq_mul]
        decide
  have hU_sub : U ⊆ S.biUnion hits := by
    intro ⟨x, π⟩ _
    obtain ⟨w, hwp, hwS⟩ :=
      hS (SimpleGraph.hypercubePermWalk x π) (SimpleGraph.isMaximalGeodesic_hypercubePermWalk x π)
    exact Finset.mem_biUnion.mpr ⟨w, hwS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwp⟩⟩
  have h48_le : 48 ≤ (S.biUnion hits).card := hUcard ▸ Finset.card_le_card hU_sub
  interval_cases hSc : S.card
  · rw [Finset.card_eq_zero.mp hSc] at h48_le
    simp at h48_le
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hSc
    have hbi : ({a} : Finset (Fin 3 → Bool)).biUnion hits = hits a := by ext xp; simp
    rw [hbi] at h48_le
    have hle := hhits_le a
    omega
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hSc
    have hbi : ({a, b} : Finset (Fin 3 → Bool)).biUnion hits = hits a ∪ hits b := by ext xp; simp
    rw [hbi] at h48_le
    obtain ⟨π, ha_mem, hb_mem⟩ := exists_perm_both_mem_support_q3 hab
    have hinter_pos : 0 < (hits a ∩ hits b).card :=
      Finset.card_pos.mpr ⟨(a, π), Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_mem⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_mem⟩⟩⟩
    have hunion := Finset.card_union_add_card_inter (hits a) (hits b)
    have ha_le := hhits_le a
    have hb_le := hhits_le b
    omega

/-- On the three-dimensional hypercube $Q_3$, the vertex geodesic transversal number does not equal
`2 ^ (3 - 1) = 4`. -/
theorem geodesicTransversalNum_hypercubeGraph_three_ne_four :
    (SimpleGraph.hypercubeGraph 3).geodesicTransversalNum ≠ 2 ^ (3 - 1) := by
  rw [geodesicTransversalNum_hypercubeGraph_three_eq_three]
  decide

end VertexTransversalQ3

end Papers.arxiv_2610_36821
