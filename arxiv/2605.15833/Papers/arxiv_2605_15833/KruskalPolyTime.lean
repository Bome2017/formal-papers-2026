module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Lahtin, Viktor Zamaraev, "Exploration
   of $k$-edge-deficient temporal graphs in linear time", arXiv:2605.15833 (v1),
   https://arxiv.org/abs/2605.15833v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.SpanningTree
public import Papers.arxiv_2605_15833.GraphEncoding

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Computation of a $2k$-Edge-Deficient Spanning Tree

This module formalizes Section 3.2 of Ivan Lahtin and Viktor Zamaraev, *"Exploration of
$k$-edge-deficient temporal graphs in linear time"* (`arXiv:2605.15833v1`), proved under standard
Lean axioms:

## Main declarations

* `missingSnapshotWeight`, `sum_ncard_edgeSet_sdiff_eq_sum_missingSnapshotWeight`,
  `isTwoMulDeficientOnPrefix_of_minWeightSpanningTree`, and
  `exists_spanningTree_prefix_two_mul_deficient`: double-counting identity and minimum-weight
  spanning tree bound showing that at least `q` of the first `2q` snapshots are $2k$-edge-deficient.
* `bitMatrixAdjBool`, `reachMatrixBits`, `reachBool`, and `computableInPolyTime_reachMatrixBits`:
  polynomial-time adjacency and all-pairs reachability on decoded bit-matrix graphs.
* `computeGoodTreeBits`, `computeGoodTree`, `computableInPolyTime_computeGoodTree`, and
  `computeGoodTree_spec`: polynomial-time Bucket-Kruskal computation of a $2k$-edge-deficient
  spanning tree on `Turing.FinTM2`.

## Source correspondence

* `main.tex`, Section 3.2 (`\label{subsec:efficient-finding-tree}`,
  lines 597–632): `\label{lem:find-good-tree}` (`exists_spanningTree_prefix_two_mul_deficient`,
  `isTwoMulDeficientOnPrefix_of_minWeightSpanningTree`, `computableInPolyTime_computeGoodTree`, and
  `computeGoodTree_spec`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_15833

open SimpleGraph Computability Turing

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} : ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} : ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

/-! ### Combinatorial Minimum-Missing-Weight Spanning Tree Bound -/

section CombinatorialMST

variable {V : Type*}

/-- Number of snapshots among the first `m` snapshots of `G` in which edge `e` is missing. -/
noncomputable def missingSnapshotWeight (G : TemporalGraph V) (m : ℕ) (hm : m ≤ G.lifetime)
    (e : Sym2 V) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin m ↦
    e ∉ (G.snapshot ⟨i.1, lt_of_lt_of_le i.2 hm⟩).edgeSet).card

theorem missingSnapshotWeight_le (G : TemporalGraph V) (m : ℕ) (hm : m ≤ G.lifetime)
    (e : Sym2 V) : missingSnapshotWeight G m hm e ≤ m := by
  classical dsimp [missingSnapshotWeight]; exact (Finset.card_le_univ _).trans (by simp)

/-- Double-counting identity equating total edge deficiency across the first `m` snapshots to the
sum of `missingSnapshotWeight G m hm` over `S.edgeFinset`. -/
theorem sum_ncard_edgeSet_sdiff_eq_sum_missingSnapshotWeight (G : TemporalGraph V)
    (m : ℕ) (hm : m ≤ G.lifetime) (S : SimpleGraph V) [Fintype S.edgeSet] :
    ∑ i : Fin m, (S.edgeSet \ (G.snapshot ⟨i.1, lt_of_lt_of_le i.2 hm⟩).edgeSet).ncard =
      ∑ e ∈ S.edgeFinset, missingSnapshotWeight G m hm e := by
  classical
  have hterm : ∀ i : Fin m,
      (S.edgeSet \ (G.snapshot ⟨i.1, lt_of_lt_of_le i.2 hm⟩).edgeSet).ncard =
        ∑ e ∈ S.edgeFinset,
          if e ∉ (G.snapshot ⟨i.1, lt_of_lt_of_le i.2 hm⟩).edgeSet then 1 else 0 := fun i ↦ by
    have hset : S.edgeSet \ (G.snapshot ⟨i.1, lt_of_lt_of_le i.2 hm⟩).edgeSet =
        ((S.edgeFinset.filter fun e ↦
          e ∉ (G.snapshot ⟨i.1, lt_of_lt_of_le i.2 hm⟩).edgeSet) : Set (Sym2 V)) := by ext; simp
    rw [hset, Set.ncard_coe_finset, Finset.card_filter]
  simp_rw [hterm]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  dsimp [missingSnapshotWeight]; rw [Finset.card_filter]

private lemma fromEdgeSet_le_of_subset_edgeSet {H : SimpleGraph V} {s : Set (Sym2 V)}
    (hs : s ⊆ H.edgeSet) : fromEdgeSet s ≤ H := by
  intro u v hadj; rw [fromEdgeSet_adj] at hadj; exact H.mem_edgeSet.mp (hs hadj.1)

private lemma edgeSet_fromEdgeSet_of_subset_edgeSet {H : SimpleGraph V} {s : Set (Sym2 V)}
    (hs : s ⊆ H.edgeSet) : (fromEdgeSet s).edgeSet = s := by
  rw [edgeSet_fromEdgeSet, sdiff_eq_left]
  exact Set.disjoint_left.mpr fun e he hdiag ↦ H.not_isDiag_of_mem_edgeSet (hs he) hdiag

/-- Every minimum-weight spanning tree `T` of `G.underlyingGraph` with respect to
`missingSnapshotWeight G (2 * q) hq` has at least `q` snapshots among the first `2 * q` that are
`2 * k`-edge-deficient with respect to `T`. -/
theorem isTwoMulDeficientOnPrefix_of_minWeightSpanningTree [Finite V]
    {k q : ℕ} {G : TemporalGraph V} (hG : G.IsKEdgeDeficient k)
    (hq : 2 * q ≤ G.lifetime) (T : G.underlyingGraph.SpanningTree)
    [Fintype T.toSimpleGraph.edgeSet]
    (hmin : ∀ F' : Finset (Sym2 V), G.underlyingGraph.IsSpanningTree (F' : Set (Sym2 V)) →
      ∑ e ∈ T.toSimpleGraph.edgeFinset, missingSnapshotWeight G (2 * q) hq e ≤
        ∑ e ∈ F', missingSnapshotWeight G (2 * q) hq e) :
    q ≤ (G.prefixGraph (2 * q) hq).kDeficientSnapshotCount (2 * k) T.toSimpleGraph := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [TemporalGraph.isKEdgeDeficient_iff] at hG; rcases hG with ⟨T₀, hT₀⟩
  let _ : Fintype T₀.toSimpleGraph.edgeSet := Fintype.ofFinite _
  have hF₀ : G.underlyingGraph.IsSpanningTree (T₀.toSimpleGraph.edgeFinset : Set (Sym2 V)) := by
    rw [isSpanningTree_iff, coe_edgeFinset, fromEdgeSet_edgeSet]
    exact ⟨edgeSet_mono T₀.le, T₀.isTree⟩
  have hsum_le : ∑ i : Fin (2 * q),
      (T.toSimpleGraph.edgeSet \ (G.snapshot ⟨i.1, lt_of_lt_of_le i.2 hq⟩).edgeSet).ncard ≤
        (2 * q) * k := by
    calc ∑ i : Fin (2 * q),
          (T.toSimpleGraph.edgeSet \ (G.snapshot ⟨i.1, lt_of_lt_of_le i.2 hq⟩).edgeSet).ncard
      _ = ∑ e ∈ T.toSimpleGraph.edgeFinset, missingSnapshotWeight G (2 * q) hq e :=
          sum_ncard_edgeSet_sdiff_eq_sum_missingSnapshotWeight G (2 * q) hq T.toSimpleGraph
      _ ≤ ∑ e ∈ T₀.toSimpleGraph.edgeFinset, missingSnapshotWeight G (2 * q) hq e :=
          hmin T₀.toSimpleGraph.edgeFinset hF₀
      _ = ∑ i : Fin (2 * q),
          (T₀.toSimpleGraph.edgeSet \ (G.snapshot ⟨i.1, lt_of_lt_of_le i.2 hq⟩).edgeSet).ncard :=
          (sum_ncard_edgeSet_sdiff_eq_sum_missingSnapshotWeight G (2 * q) hq T₀.toSimpleGraph).symm
      _ ≤ ∑ _i : Fin (2 * q), k := Finset.sum_le_sum fun i _ ↦
          (isKEdgeDeficientSnapshot_iff _ _ _).mp (hT₀ ⟨i.1, lt_of_lt_of_le i.2 hq⟩)
      _ = (2 * q) * k := by simp
  let good := (G.prefixGraph (2 * q) hq).kDeficientSnapshotSet (2 * k) T.toSimpleGraph
  let bad : Finset (Fin (G.prefixGraph (2 * q) hq).lifetime) := Finset.univ \ good
  have hbad_sum : bad.card * (2 * k + 1) ≤ (2 * q) * k := by
    calc bad.card * (2 * k + 1)
      _ = ∑ _i ∈ bad, (2 * k + 1) := by simp
      _ ≤ ∑ i ∈ bad,
            (T.toSimpleGraph.edgeSet \
              (G.snapshot ⟨i.1, lt_of_lt_of_le i.2 hq⟩).edgeSet).ncard := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hnot : i ∉ good := (Finset.mem_sdiff.mp hi).2
          dsimp only [good] at hnot
          rw [TemporalGraph.mem_kDeficientSnapshotSet_iff, isKEdgeDeficientSnapshot_iff] at hnot
          have hsnap : (G.prefixGraph (2 * q) hq).snapshot i =
              G.snapshot ⟨i.1, lt_of_lt_of_le i.2 hq⟩ := G.prefixGraph_snapshot (2 * q) hq i
          rw [hsnap] at hnot; omega
      _ ≤ ∑ i : Fin (G.prefixGraph (2 * q) hq).lifetime,
            (T.toSimpleGraph.edgeSet \ (G.snapshot ⟨i.1, lt_of_lt_of_le i.2 hq⟩).edgeSet).ncard :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ ≤ (2 * q) * k := hsum_le
  have hbad_le : bad.card ≤ q := by
    by_contra! hgt; have := Nat.mul_le_mul_right (2 * k + 1) hgt; nlinarith
  have hpart : bad.card + good.card = 2 * q := by
    simpa [bad] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ good)
  rw [TemporalGraph.kDeficientSnapshotCount_def]; change q ≤ good.card; omega

/-- Every finite `k`-edge-deficient temporal graph `G` with `2 * q ≤ G.lifetime` admits a spanning
tree `T` of `G.underlyingGraph` with respect to which at least `q` of the first `2 * q` snapshots
are `2 * k`-edge-deficient. -/
theorem exists_spanningTree_prefix_two_mul_deficient [Finite V]
    {k q : ℕ} {G : TemporalGraph V} (hG : G.IsKEdgeDeficient k) (hq : 2 * q ≤ G.lifetime) :
    ∃ T : G.underlyingGraph.SpanningTree,
      q ≤ (G.prefixGraph (2 * q) hq).kDeficientSnapshotCount (2 * k) T.toSimpleGraph := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hG' := hG; rw [TemporalGraph.isKEdgeDeficient_iff] at hG'; rcases hG' with ⟨T₀, _⟩
  have hconn : G.underlyingGraph.Connected := T₀.isTree.connected.mono T₀.le
  let _ : Fintype G.underlyingGraph.edgeSet := Fintype.ofFinite _
  let cZ : Sym2 V → ℤ := fun e ↦ (missingSnapshotWeight G (2 * q) hq e : ℤ)
  obtain ⟨τ, hτ⟩ := exists_equiv_monotone (fun e : ↥G.underlyingGraph.edgeFinset ↦ cZ e.1)
  have hcτ : Monotone (fun i ↦ cZ (τ i)) := hτ
  obtain ⟨hST, -, -, hopt⟩ := hconn.kruskal_minimum_spanning_tree hcτ
  rw [isSpanningTree_iff] at hST
  let F := G.underlyingGraph.kruskalFinset τ
  let T : G.underlyingGraph.SpanningTree :=
    ⟨fromEdgeSet (F : Set (Sym2 V)), fromEdgeSet_le_of_subset_edgeSet hST.1, hST.2⟩
  let _ : Fintype T.toSimpleGraph.edgeSet := Fintype.ofFinite _
  have hedgeT : T.toSimpleGraph.edgeFinset = F := by
    ext e; simp only [mem_edgeFinset, T]; rw [edgeSet_fromEdgeSet_of_subset_edgeSet hST.1]; rfl
  refine ⟨T, isTwoMulDeficientOnPrefix_of_minWeightSpanningTree hG hq T fun F' hF' ↦ ?_⟩
  rw [hedgeT]; dsimp [F, cZ] at hopt ⊢; exact_mod_cast hopt F' hF'

end CombinatorialMST

/-! ### Polynomial-Time Reachability and Bucket-Kruskal Algorithm -/

/-- Total Boolean adjacency test on `decodeBitMatrixGraph n adjBits` for raw indices `u, v : ℕ`. -/
def bitMatrixAdjBool (n : ℕ) (adjBits : List Bool) (u v : ℕ) : Bool :=
  decide (u < n) && decide (v < n) && decide (u ≠ v) &&
    (adjBits.getD (u * n + v) false || adjBits.getD (v * n + u) false)

@[simp] theorem bitMatrixAdjBool_fin_eq_true_iff {n : ℕ} (adjBits : List Bool) (u v : Fin n) :
    bitMatrixAdjBool n adjBits u.1 v.1 = true ↔ (decodeBitMatrixGraph n adjBits).Adj u v := by
  simp [bitMatrixAdjBool, decodeBitMatrixGraph_adj, u.2, v.2, Fin.ext_iff]

private lemma computableInPolyTime_bitMatrixAdjBool_of {α αΓ : Type}
    {ea : α → List αΓ} {fn : α → ℕ} {fadj : α → List Bool} {fu fv : α → ℕ}
    (hn : ComputableInPolyTime ea unaryUnit fn)
    (hadj : ComputableInPolyTime ea (id : List Bool → List Bool) fadj)
    (hu : ComputableInPolyTime ea unaryUnit fu) (hv : ComputableInPolyTime ea unaryUnit fv) :
    ComputableInPolyTime ea encodeBool
      (fun x ↦ bitMatrixAdjBool (fn x) (fadj x) (fu x) (fv x)) := by
  have hun := (hu.prodMk hn).comp computableInPolyTime_lt_unary
  have hvn := (hv.prodMk hn).comp computableInPolyTime_lt_unary
  have hne := ((hu.prodMk hv).comp computableInPolyTime_eq_unary).not
  have huv := (((hu.prodMk hn).comp computableInPolyTime_mul_unary).prodMk hv).comp
    computableInPolyTime_add_unary
  have hvu := (((hv.prodMk hn).comp computableInPolyTime_mul_unary).prodMk hu).comp
    computableInPolyTime_add_unary
  refine (((hun.and hvn).and hne).and
    (((hadj.prodMk huv).comp computableInPolyTime_list_getD).or
      ((hadj.prodMk hvu).comp computableInPolyTime_list_getD))).of_eq fun x ↦ ?_
  dsimp only [Function.comp_apply, bitMatrixAdjBool]; by_cases h : fu x = fv x <;> simp [h]

private def reachInit (p : ℕ × List Bool) : List Bool :=
  (List.range (p.1 * p.1)).map fun pos ↦ decide (pos / p.1 = pos % p.1)

private def reachStep (q : ((ℕ × List Bool) × ℕ) × List Bool) : List Bool :=
  let n := q.1.1.1; let adjBits := q.1.1.2; let curr := q.2
  (List.range (n * n)).map fun pos ↦
    curr.getD pos false || (List.range n).any fun w ↦
      bitMatrixAdjBool n adjBits (pos / n) w && curr.getD (w * n + pos % n) false

/-- All-pairs reachability bit matrix of `decodeBitMatrixGraph n adjBits`. -/
def reachMatrixBits (n : ℕ) (adjBits : List Bool) : List Bool :=
  iterUnary reachStep reachInit (n, adjBits) n

private lemma length_iterUnary_reachStep (n : ℕ) (adjBits : List Bool) (k : ℕ) :
    (iterUnary reachStep reachInit (n, adjBits) k).length = n * n := by
  cases k <;> simp [reachInit, reachStep]

@[simp] theorem length_reachMatrixBits (n : ℕ) (adjBits : List Bool) :
    (reachMatrixBits n adjBits).length = n * n := length_iterUnary_reachStep n adjBits n

private lemma getD_iterUnary_reachStep_iff {n : ℕ} (adjBits : List Bool) (k : ℕ) (u v : Fin n) :
    (iterUnary reachStep reachInit (n, adjBits) k).getD (u.1 * n + v.1) false = true ↔
      ∃ p : (decodeBitMatrixGraph n adjBits).Walk u v, p.length ≤ k := by
  induction k generalizing u v with
  | zero =>
    obtain ⟨huv_lt, hdiv, hmod⟩ := fin_pair_idx_props u v
    rw [iterUnary_zero, List.getD_eq_getElem _ _ (by simp [reachInit, huv_lt])]
    simp only [reachInit, List.getElem_map, List.getElem_range, hdiv, hmod, decide_eq_true_eq,
      ← Fin.ext_iff]
    exact ⟨fun h ↦ h ▸ ⟨Walk.nil, le_rfl⟩, fun ⟨p, hp⟩ ↦ by
      cases p with | nil => rfl | cons _ _ => simp at hp⟩
  | succ k ih =>
    obtain ⟨huv_lt, hdiv, hmod⟩ := fin_pair_idx_props u v
    rw [iterUnary_succ, List.getD_eq_getElem _ _ (by simp [reachStep, huv_lt])]
    simp only [reachStep, List.getElem_map, List.getElem_range, hdiv, hmod, Bool.or_eq_true,
      List.any_eq_true, List.mem_range, Bool.and_eq_true]
    constructor
    · rintro (h0 | ⟨w, hw, hadj, hrest⟩)
      · obtain ⟨p, hp⟩ := (ih u v).mp h0; exact ⟨p, hp.trans (Nat.le_succ k)⟩
      · obtain ⟨q, hq⟩ := (ih ⟨w, hw⟩ v).mp hrest
        exact ⟨Walk.cons ((bitMatrixAdjBool_fin_eq_true_iff adjBits u ⟨w, hw⟩).mp hadj) q,
          Nat.succ_le_succ hq⟩
    · rintro ⟨p, hp⟩; cases p with
      | nil => exact Or.inl ((ih u u).mpr ⟨Walk.nil, Nat.zero_le k⟩)
      | @cons _ w _ hadj q =>
        exact Or.inr ⟨w.1, w.2, (bitMatrixAdjBool_fin_eq_true_iff adjBits u w).mpr hadj,
          (ih w v).mpr ⟨q, by simpa using hp⟩⟩

/-- Entry `(u, v)` of `reachMatrixBits n adjBits` is `true` iff `v` is reachable from `u`. -/
theorem getD_reachMatrixBits_eq_true_iff {n : ℕ} (adjBits : List Bool) (u v : Fin n) :
    (reachMatrixBits n adjBits).getD (u.1 * n + v.1) false = true ↔
      (decodeBitMatrixGraph n adjBits).Reachable u v := by
  change (iterUnary reachStep reachInit (n, adjBits) n).getD (u.1 * n + v.1) false = true ↔ _
  rw [getD_iterUnary_reachStep_iff]; refine ⟨fun ⟨p, _⟩ ↦ p.reachable, fun ⟨w⟩ ↦ ⟨w.toPath.1, ?_⟩⟩
  have hcard := w.toPath.2.support_nodup.length_le_card
  rw [Walk.length_support, Fintype.card_fin] at hcard; omega

/-- Parameterized polynomial-time combinator for `reachMatrixBits`. -/
theorem computableInPolyTime_reachMatrixBits_of {α αΓ : Type} {ea : α → List αΓ}
    {fn : α → ℕ} {fadj : α → List Bool} (hn : ComputableInPolyTime ea unaryUnit fn)
    (hadj : ComputableInPolyTime ea (id : List Bool → List Bool) fadj) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ reachMatrixBits (fn x) (fadj x)) := by
  let enc0 := encodeProdList unaryUnit (id : List Bool → List Bool)
  have hnn0 : ComputableInPolyTime enc0 unaryUnit (fun p : ℕ × List Bool ↦ p.1 * p.1) :=
    (pfst.prodMk pfst).comp computableInPolyTime_mul_unary
  have hinit : ComputableInPolyTime enc0 (id : List Bool → List Bool) reachInit :=
    hnn0.build_bool_list ((((psnd.prodMk (pfst.comp pfst)).comp
      computableInPolyTime_div_unary).prodMk
      ((psnd.prodMk (pfst.comp pfst)).comp computableInPolyTime_mod_unary)).comp
      computableInPolyTime_eq_unary)
  let encS := encodeProdList (encodeProdList enc0 unaryUnit) (id : List Bool → List Bool)
  have hnS : ComputableInPolyTime encS unaryUnit (fun q ↦ q.1.1.1) := (pfst.comp pfst).comp pfst
  have hadjS : ComputableInPolyTime encS (id : List Bool → List Bool) (fun q ↦ q.1.1.2) :=
    (pfst.comp pfst).comp psnd
  have hnnS := (hnS.prodMk hnS).comp computableInPolyTime_mul_unary
  let pfstP := computableInPolyTime_fst encS unaryUnit
  have hnP := pfstP.comp hnS; have hadjP := pfstP.comp hadjS
  have hcurrP := pfstP.comp (computableInPolyTime_snd (encodeProdList enc0 unaryUnit)
    (id : List Bool → List Bool))
  have huP := (psnd.prodMk hnP).comp computableInPolyTime_div_unary
  have hvP := (psnd.prodMk hnP).comp computableInPolyTime_mod_unary
  have hex : ComputableInPolyTime (encodeProdList encS unaryUnit) encodeBool
      (fun r ↦ (List.range r.1.1.1.1).any fun w ↦
        bitMatrixAdjBool r.1.1.1.1 r.1.1.1.2 (r.2 / r.1.1.1.1) w &&
          r.1.2.getD (w * r.1.1.1.1 + r.2 % r.1.1.1.1) false) := by
    refine hnP.exists_lt (P := fun z ↦
      bitMatrixAdjBool z.1.1.1.1.1 z.1.1.1.1.2 (z.1.2 / z.1.1.1.1.1) z.2 &&
        z.1.1.2.getD (z.2 * z.1.1.1.1.1 + z.1.2 % z.1.1.1.1.1) false) ?_
    have hadjW := computableInPolyTime_bitMatrixAdjBool_of
      (pfst.comp hnP) (pfst.comp hadjP) (pfst.comp huP) psnd
    have hwIdx := (((psnd.prodMk (pfst.comp hnP)).comp computableInPolyTime_mul_unary).prodMk
      (pfst.comp hvP)).comp computableInPolyTime_add_unary
    exact hadjW.and (((pfst.comp hcurrP).prodMk hwIdx).comp computableInPolyTime_list_getD)
  have hstep : ComputableInPolyTime encS (id : List Bool → List Bool) reachStep :=
    hnnS.build_bool_list (((hcurrP.prodMk psnd).comp computableInPolyTime_list_getD).or hex)
  have hbase : ComputableInPolyTime enc0 (id : List Bool → List Bool)
      (fun p ↦ reachMatrixBits p.1 p.2) :=
    pfst.iterate_unary hinit hstep (Polynomial.X * Polynomial.X) fun ⟨n, _⟩ _ _ ↦ by
      rw [length_iterUnary_reachStep]
      simp only [Polynomial.eval_mul, Polynomial.eval_X, length_encodeProdList, length_unaryUnit,
        id_eq]
      exact Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  exact (hn.prodMk hadj).comp hbase

/-- Tuple polynomial-time computability of `reachMatrixBits`. -/
theorem computableInPolyTime_reachMatrixBits :
    ComputableInPolyTime (encodeProdList unaryUnit (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ reachMatrixBits p.1 p.2) :=
  computableInPolyTime_reachMatrixBits_of pfst psnd

/-- Total Boolean reachability query on `decodeBitMatrixGraph n adjBits` for `u, v : ℕ`. -/
def reachBool (n : ℕ) (adjBits : List Bool) (u v : ℕ) : Bool :=
  decide (u < n) && decide (v < n) && (reachMatrixBits n adjBits).getD (u * n + v) false

@[simp] theorem reachBool_fin_eq_true_iff {n : ℕ} (adjBits : List Bool) (u v : Fin n) :
    reachBool n adjBits u.1 v.1 = true ↔ (decodeBitMatrixGraph n adjBits).Reachable u v := by
  unfold reachBool
  simp only [u.2, v.2, decide_true, Bool.true_and, getD_reachMatrixBits_eq_true_iff]

private lemma computableInPolyTime_reachBool_of {α αΓ : Type} {ea : α → List αΓ}
    {fn : α → ℕ} {fadj : α → List Bool} {fu fv : α → ℕ}
    (hn : ComputableInPolyTime ea unaryUnit fn)
    (hadj : ComputableInPolyTime ea (id : List Bool → List Bool) fadj)
    (hu : ComputableInPolyTime ea unaryUnit fu) (hv : ComputableInPolyTime ea unaryUnit fv) :
    ComputableInPolyTime ea encodeBool (fun x ↦ reachBool (fn x) (fadj x) (fu x) (fv x)) := by
  have hun := (hu.prodMk hn).comp computableInPolyTime_lt_unary
  have hvn := (hv.prodMk hn).comp computableInPolyTime_lt_unary
  have hrm := computableInPolyTime_reachMatrixBits_of hn hadj
  have hidx := (((hu.prodMk hn).comp computableInPolyTime_mul_unary).prodMk hv).comp
    computableInPolyTime_add_unary
  exact (hun.and hvn).and ((hrm.prodMk hidx).comp computableInPolyTime_list_getD)

private noncomputable def underlyingAdjBool (I : FinTemporalGraph) (u v : ℕ) : Bool :=
  (List.range I.2.lifetime).any (fun t ↦ temporalAdjBool I t u v)

private lemma underlyingAdjBool_fin_eq_true_iff (I : FinTemporalGraph) (u v : Fin I.1) :
    underlyingAdjBool I u.1 v.1 = true ↔ I.2.underlyingGraph.Adj u v := by
  simp only [underlyingAdjBool, List.any_eq_true, List.mem_range, temporalAdjBool_eq_true_iff,
    TemporalGraph.underlyingGraph_adj]
  exact ⟨fun ⟨t, _, ht, _, _, h⟩ ↦ ⟨⟨t, ht⟩, h⟩, fun ⟨t, h⟩ ↦ ⟨t.1, t.2, t.2, u.2, v.2, h⟩⟩

private noncomputable def missingPrefixCount (I : FinTemporalGraph) (m u v : ℕ) : ℕ :=
  ((List.range m).filter (fun t ↦ !(temporalAdjBool I t u v))).length

private lemma length_filter_range_eq_sum (m : ℕ) (p : ℕ → Bool) :
    ((List.range m).filter p).length = ∑ t ∈ Finset.range m, if p t = true then 1 else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.filter_append, List.length_append, Finset.sum_range_succ, ih]
    cases hm : p m <;> simp [hm]

private lemma missingPrefixCount_eq_missingSnapshotWeight (I : FinTemporalGraph) (m : ℕ)
    (hm : m ≤ I.2.lifetime) (u v : Fin I.1) :
    missingPrefixCount I m u.1 v.1 = missingSnapshotWeight I.2 m hm s(u, v) := by
  classical
  dsimp [missingPrefixCount, missingSnapshotWeight]
  rw [length_filter_range_eq_sum, ← Fin.sum_univ_eq_sum_range, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have ht : temporalAdjBool I i.1 u.1 v.1 = true ↔
      s(u, v) ∈ (I.2.snapshot ⟨i.1, lt_of_lt_of_le i.2 hm⟩).edgeSet := by
    rw [mem_edgeSet, temporalAdjBool_eq_true_iff]
    exact ⟨fun ⟨_, _, _, h⟩ ↦ h, fun h ↦ ⟨lt_of_lt_of_le i.2 hm, u.2, v.2, h⟩⟩
  by_cases h : s(u, v) ∈ (I.2.snapshot ⟨i.1, lt_of_lt_of_le i.2 hm⟩).edgeSet
  · simp [h, ht.mpr h]
  · have hf : temporalAdjBool I i.1 u.1 v.1 = false := by
      rw [Bool.eq_false_iff, ne_eq, ht]; exact h
    simp [h, hf]

private def clampPrefix (I : FinTemporalGraph) (q : ℕ) : ℕ :=
  if decide (2 * q ≤ I.2.lifetime) then 2 * q else I.2.lifetime

private def kruskalBounds (p : FinTemporalGraph × ℕ) : ℕ :=
  (clampPrefix p.1 p.2 + 1) * (p.1.1 * p.1.1)

private def kruskalInit (p : FinTemporalGraph × ℕ) : List Bool :=
  List.replicate (p.1.1 * p.1.1) false

private noncomputable def kruskalStep (st : ((FinTemporalGraph × ℕ) × ℕ) × List Bool) :
    List Bool :=
  let I := st.1.1.1; let q := st.1.1.2; let stepIdx := st.1.2; let curr := st.2
  let n := I.1; let q' := clampPrefix I q; let nn := n * n
  let wt := stepIdx / nn; let rem := stepIdx % nn; let u := rem / n; let v := rem % n
  let cond := decide (u < v) && decide (v < n) && underlyingAdjBool I u v &&
    decide (missingPrefixCount I q' u v = wt) && !(reachBool n curr u v)
  if cond then (curr.set (u * n + v) true).set (v * n + u) true else curr

/-- Bucket-Kruskal spanning tree adjacency bit matrix on `(I, q)`. -/
noncomputable def computeGoodTreeBits (I : FinTemporalGraph) (q : ℕ) : List Bool :=
  iterUnary kruskalStep kruskalInit (I, q) (kruskalBounds (I, q))

/-- Bundled static graph computed by Bucket-Kruskal on `(I, q)`. -/
noncomputable def computeGoodTree (p : FinTemporalGraph × ℕ) : FinStaticGraph :=
  ⟨p.1.1, decodeBitMatrixGraph p.1.1 (computeGoodTreeBits p.1 p.2)⟩

theorem computeGoodTree_def (p : FinTemporalGraph × ℕ) :
    computeGoodTree p = ⟨p.1.1, decodeBitMatrixGraph p.1.1 (computeGoodTreeBits p.1 p.2)⟩ := by rfl

private lemma length_iterUnary_kruskalStep (I : FinTemporalGraph) (q s : ℕ) :
    (iterUnary kruskalStep kruskalInit (I, q) s).length = I.1 * I.1 := by
  induction s with
  | zero => simp [kruskalInit]
  | succ s ih => rw [iterUnary_succ]; dsimp only [kruskalStep]; split_ifs <;> simp [ih]

private lemma getD_set_fin_pair {n : ℕ} {L : List Bool} (hL : L.length = n * n)
    (u v a b : Fin n) :
    ((L.set (u.1 * n + v.1) true).set (v.1 * n + u.1) true).getD (a.1 * n + b.1) false =
      if (a = v ∧ b = u) ∨ (a = u ∧ b = v) then true else L.getD (a.1 * n + b.1) false := by
  have hab := (fin_pair_idx_props a b).1
  rw [List.getD_eq_getElem _ _ (by simp [hL, hab]),
    List.getD_eq_getElem _ _ (by omega : a.1 * n + b.1 < L.length), List.getElem_set]
  by_cases h1 : v.1 * n + u.1 = a.1 * n + b.1
  · rcases (fin_pair_idx_inj v u a b).mp h1 with ⟨rfl, rfl⟩; simp
  · have hn1 : ¬ (a = v ∧ b = u) := fun ⟨ha, hb⟩ ↦ h1 (by rw [ha, hb])
    simp only [h1, ↓reduceIte, List.getElem_set]
    by_cases h2 : u.1 * n + v.1 = a.1 * n + b.1
    · rcases (fin_pair_idx_inj u v a b).mp h2 with ⟨rfl, rfl⟩; simp
    · have hn2 : ¬ (a = u ∧ b = v) := fun ⟨ha, hb⟩ ↦ h2 (by rw [ha, hb])
      simp [hn1, hn2, h2]

private lemma irrefl_symm_iterUnary_kruskalStep (I : FinTemporalGraph) (q s : ℕ) :
    (∀ u : Fin I.1,
      (iterUnary kruskalStep kruskalInit (I, q) s).getD (u.1 * I.1 + u.1) false = false) ∧
    (∀ u v : Fin I.1,
      (iterUnary kruskalStep kruskalInit (I, q) s).getD (u.1 * I.1 + v.1) false =
        (iterUnary kruskalStep kruskalInit (I, q) s).getD (v.1 * I.1 + u.1) false) := by
  induction s with
  | zero =>
    simp only [iterUnary_zero, kruskalInit]
    exact ⟨fun _ ↦ getD_replicate_false _ _,
      fun _ _ ↦ by rw [getD_replicate_false, getD_replicate_false]⟩
  | succ s ih =>
    have hlen := length_iterUnary_kruskalStep I q s
    rw [iterUnary_succ]; dsimp only [kruskalStep]
    split_ifs with hcond
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨⟨⟨huv, hvn⟩, _⟩, _⟩, _⟩
      let uf : Fin I.1 := ⟨(s % (I.1 * I.1)) / I.1, by omega⟩
      let vf : Fin I.1 := ⟨(s % (I.1 * I.1)) % I.1, hvn⟩
      have hne : uf ≠ vf := fun h ↦ by have := congrArg Fin.val h; dsimp [uf, vf] at this; omega
      refine ⟨fun w ↦ ?_, fun x y ↦ ?_⟩
      · rw [getD_set_fin_pair hlen uf vf w w]
        have hn : ¬ ((w = vf ∧ w = uf) ∨ (w = uf ∧ w = vf)) := by
          rintro (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> [exact hne h.symm; exact hne h]
        simp only [hn, ↓reduceIte]; exact ih.1 w
      · rw [getD_set_fin_pair hlen uf vf x y, getD_set_fin_pair hlen uf vf y x, ih.2 x y]
        have hiff : ((x = vf ∧ y = uf) ∨ (x = uf ∧ y = vf)) ↔
            ((y = vf ∧ x = uf) ∨ (y = uf ∧ x = vf)) := by tauto
        by_cases h1 : (x = vf ∧ y = uf) ∨ (x = uf ∧ y = vf)
        · simp only [h1, hiff.mp h1, ↓reduceIte]
        · simp only [h1, mt hiff.mpr h1, ↓reduceIte]
    · exact ih

/-- `computeGoodTreeBits` is computable in polynomial time on `FinTemporalGraph × ℕ`. -/
theorem computableInPolyTime_computeGoodTreeBits :
    ComputableInPolyTime (encodeProdList encodeFinTemporalGraph unaryUnit)
      (id : List Bool → List Bool) (fun p ↦ computeGoodTreeBits p.1 p.2) := by
  let enc0 := encodeProdList encodeFinTemporalGraph unaryUnit
  have hn0 : ComputableInPolyTime enc0 unaryUnit (fun p : FinTemporalGraph × ℕ ↦ p.1.1) :=
    ((computableInPolyTime_fst encodeFinTemporalGraph unaryUnit).comp
      computableInPolyTime_numVerts).of_eq fun p ↦ numVerts_def p.1
  have hL0 : ComputableInPolyTime enc0 unaryUnit (fun p : FinTemporalGraph × ℕ ↦ p.1.2.lifetime) :=
    ((computableInPolyTime_fst encodeFinTemporalGraph unaryUnit).comp
      computableInPolyTime_lifetime).of_eq fun p ↦ lifetime_def p.1
  have h2q0 := ((computableInPolyTime_const enc0 unaryUnit 2).prodMk psnd).comp
    computableInPolyTime_mul_unary
  have hclamp0 : ComputableInPolyTime enc0 unaryUnit (fun p ↦ clampPrefix p.1 p.2) :=
    ComputableInPolyTime.ite ((h2q0.prodMk hL0).comp computableInPolyTime_le_unary) h2q0 hL0
  have hnn0 := (hn0.prodMk hn0).comp computableInPolyTime_mul_unary
  have hbound : ComputableInPolyTime enc0 unaryUnit kruskalBounds :=
    ((hclamp0.comp computableInPolyTime_succ_unary).prodMk hnn0).comp computableInPolyTime_mul_unary
  have hinit : ComputableInPolyTime enc0 (id : List Bool → List Bool) kruskalInit :=
    (hnn0.prodMk (computableInPolyTime_const enc0 encodeBool false)).comp
      computableInPolyTime_list_replicate
  let encS := encodeProdList (encodeProdList enc0 unaryUnit) (id : List Bool → List Bool)
  have hp0S : ComputableInPolyTime encS enc0 (fun s ↦ s.1.1) :=
    (pfst : ComputableInPolyTime encS (encodeProdList enc0 unaryUnit) Prod.fst).comp pfst
  have hIS : ComputableInPolyTime encS encodeFinTemporalGraph (fun s ↦ s.1.1.1) := hp0S.comp pfst
  have hnS := hp0S.comp hn0; have hLS := hp0S.comp hL0
  have hclampS := hp0S.comp hclamp0; have hnnS := hp0S.comp hnn0
  have hstepIdx : ComputableInPolyTime encS unaryUnit (fun s ↦ s.1.2) := pfst.comp psnd
  have hcurrS : ComputableInPolyTime encS (id : List Bool → List Bool) (fun s ↦ s.2) := psnd
  have hwt := (hstepIdx.prodMk hnnS).comp computableInPolyTime_div_unary
  have hrem := (hstepIdx.prodMk hnnS).comp computableInPolyTime_mod_unary
  have huS := (hrem.prodMk hnS).comp computableInPolyTime_div_unary
  have hvS := (hrem.prodMk hnS).comp computableInPolyTime_mod_unary
  have pfstZ := computableInPolyTime_fst encS unaryUnit
  have psndZ := computableInPolyTime_snd encS unaryUnit
  have htempZ := computableInPolyTime_temporalAdjBool_of
    (pfstZ.comp hIS) psndZ (pfstZ.comp huS) (pfstZ.comp hvS)
  have hunder : ComputableInPolyTime encS encodeBool (fun s ↦ underlyingAdjBool s.1.1.1
      ((s.1.2 % (s.1.1.1.1 * s.1.1.1.1)) / s.1.1.1.1)
      ((s.1.2 % (s.1.1.1.1 * s.1.1.1.1)) % s.1.1.1.1)) :=
    (hLS.exists_lt htempZ).of_eq fun _ ↦ rfl
  have hmiss : ComputableInPolyTime encS unaryUnit (fun s ↦ missingPrefixCount s.1.1.1
      (clampPrefix s.1.1.1 s.1.1.2) ((s.1.2 % (s.1.1.1.1 * s.1.1.1.1)) / s.1.1.1.1)
      ((s.1.2 % (s.1.1.1.1 * s.1.1.1.1)) % s.1.1.1.1)) :=
    (hclampS.count_lt htempZ.not).of_eq fun _ ↦ rfl
  have hcond := (((((huS.prodMk hvS).comp computableInPolyTime_lt_unary).and
    ((hvS.prodMk hnS).comp computableInPolyTime_lt_unary)).and hunder).and
    ((hmiss.prodMk hwt).comp computableInPolyTime_eq_unary)).and
    (computableInPolyTime_reachBool_of hnS hcurrS huS hvS).not
  have huvIdx := (((huS.prodMk hnS).comp computableInPolyTime_mul_unary).prodMk hvS).comp
    computableInPolyTime_add_unary
  have hvuIdx := (((hvS.prodMk hnS).comp computableInPolyTime_mul_unary).prodMk huS).comp
    computableInPolyTime_add_unary
  have htrue := computableInPolyTime_const encS encodeBool true
  have hset2 := (((((hcurrS.prodMk huvIdx).prodMk htrue).comp
    computableInPolyTime_list_set).prodMk hvuIdx).prodMk htrue).comp computableInPolyTime_list_set
  refine hbound.iterate_unary hinit (ComputableInPolyTime.ite hcond hset2 hcurrS)
      (Polynomial.X * Polynomial.X) fun ⟨I, q⟩ _ _ ↦ ?_
  rw [length_iterUnary_kruskalStep]
  have hn_le : I.1 ≤ (enc0 (I, q)).length := by simp [enc0, encodeFinTemporalGraph_def]
  simp only [Polynomial.eval_mul, Polynomial.eval_X]; exact Nat.mul_le_mul hn_le hn_le

/-- Computing `computeGoodTree` on `(I, q)` is computable in polynomial time on `Turing.FinTM2`. -/
theorem computableInPolyTime_computeGoodTree :
    ComputableInPolyTime (encodeProdList encodeFinTemporalGraph unaryUnit) encodeFinStaticGraph
      computeGoodTree := by
  let enc0 := encodeProdList encodeFinTemporalGraph unaryUnit
  have hn0 : ComputableInPolyTime enc0 unaryUnit (fun p : FinTemporalGraph × ℕ ↦ p.1.1) :=
    ((computableInPolyTime_fst encodeFinTemporalGraph unaryUnit).comp
      computableInPolyTime_numVerts).of_eq fun p ↦ numVerts_def p.1
  rcases computableInPolyTime_iff.mp (hn0.prodMk computableInPolyTime_computeGoodTreeBits) with ⟨M⟩
  have hout : ∀ p : FinTemporalGraph × ℕ,
      TM2OutputsInTime M.tm (List.map M.inputAlphabet.invFun (enc0 p))
        (some (List.map M.outputAlphabet.invFun (encodeFinStaticGraph (computeGoodTree p))))
        (M.time.eval (enc0 p).length) := fun ⟨I, q⟩ ↦ by
    obtain ⟨hirr, hsym⟩ := irrefl_symm_iterUnary_kruskalStep I q (kruskalBounds (I, q))
    have henc := encodeFinStaticGraph_decodeBitMatrixGraph I.1 (computeGoodTreeBits I q)
      (length_iterUnary_kruskalStep I q (kruskalBounds (I, q))) hirr hsym
    dsimp [computeGoodTree]; rw [henc]; exact M.outputsFun (I, q)
  exact computableInPolyTime_iff.mpr ⟨{ M with outputsFun := hout }⟩

private noncomputable def kruskalEdgeKey {n : ℕ} (G : TemporalGraph (Fin n)) (m : ℕ)
    (hm : m ≤ G.lifetime) : Sym2 (Fin n) → ℕ :=
  Sym2.lift ⟨fun u v ↦ missingSnapshotWeight G m hm s(u, v) * (n * n) +
      (min u.1 v.1) * n + (max u.1 v.1),
    fun u v ↦ by simp [Sym2.eq_swap, min_comm, max_comm]⟩

private lemma kruskalEdgeKey_mk_of_lt {n : ℕ} (G : TemporalGraph (Fin n)) (m : ℕ)
    (hm : m ≤ G.lifetime) {u v : Fin n} (huv : u.1 < v.1) :
    kruskalEdgeKey G m hm s(u, v) =
      missingSnapshotWeight G m hm s(u, v) * (n * n) + u.1 * n + v.1 := by
  change missingSnapshotWeight G m hm s(u, v) * (n * n) + (min u.1 v.1) * n + (max u.1 v.1) = _
  rw [min_eq_left (Nat.le_of_lt huv), max_eq_right (Nat.le_of_lt huv)]

private lemma exists_lt_rep_of_mem_edgeSet {n : ℕ} {H : SimpleGraph (Fin n)} {e : Sym2 (Fin n)}
    (he : e ∈ H.edgeSet) : ∃ u v : Fin n, u.1 < v.1 ∧ H.Adj u v ∧ e = s(u, v) := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hadj : H.Adj x y := H.mem_edgeSet.mp he
    rcases lt_or_gt_of_ne (fun h : x.1 = y.1 ↦ hadj.ne (Fin.ext h)) with hlt | hgt
    · exact ⟨x, y, hlt, hadj, rfl⟩
    · exact ⟨y, x, hgt, hadj.symm, Sym2.eq_swap⟩

private lemma kruskalEdgeKey_props {n : ℕ} (G : TemporalGraph (Fin n)) (m : ℕ)
    (hm : m ≤ G.lifetime) {e : Sym2 (Fin n)} (he : e ∈ G.underlyingGraph.edgeSet) :
    kruskalEdgeKey G m hm e < (m + 1) * (n * n) ∧
      kruskalEdgeKey G m hm e / (n * n) = missingSnapshotWeight G m hm e := by
  obtain ⟨u, v, huv, _, rfl⟩ := exists_lt_rep_of_mem_edgeSet he
  have hpair := (fin_pair_idx_props u v).1; have hw := missingSnapshotWeight_le G m hm s(u, v)
  rw [kruskalEdgeKey_mk_of_lt G m hm huv, Nat.add_assoc]
  exact ⟨calc missingSnapshotWeight G m hm s(u, v) * (n * n) + (u.1 * n + v.1)
      _ < (missingSnapshotWeight G m hm s(u, v) + 1) * (n * n) := by rw [Nat.add_one_mul]; omega
      _ ≤ (m + 1) * (n * n) := Nat.mul_le_mul_right _ (Nat.succ_le_succ hw),
    by rw [Nat.mul_comm _ (n * n), Nat.mul_add_div (by omega : 0 < n * n),
        Nat.div_eq_of_lt hpair, Nat.add_zero]⟩

private lemma kruskalEdgeKey_injOn {n : ℕ} (G : TemporalGraph (Fin n)) (m : ℕ)
    (hm : m ≤ G.lifetime) : Set.InjOn (kruskalEdgeKey G m hm) G.underlyingGraph.edgeSet := by
  intro e₁ he₁ e₂ he₂ heq
  obtain ⟨u₁, v₁, huv₁, _, rfl⟩ := exists_lt_rep_of_mem_edgeSet he₁
  obtain ⟨u₂, v₂, huv₂, _, rfl⟩ := exists_lt_rep_of_mem_edgeSet he₂
  rw [kruskalEdgeKey_mk_of_lt G m hm huv₁, kruskalEdgeKey_mk_of_lt G m hm huv₂,
    Nat.add_assoc, Nat.add_assoc] at heq
  have hrem := congrArg (· % (n * n)) heq
  rw [Nat.mul_comm _ (n * n), Nat.mul_add_mod, Nat.mod_eq_of_lt (fin_pair_idx_props u₁ v₁).1,
    Nat.mul_comm _ (n * n), Nat.mul_add_mod, Nat.mod_eq_of_lt (fin_pair_idx_props u₂ v₂).1] at hrem
  rcases (fin_pair_idx_inj u₁ v₁ u₂ v₂).mp hrem with ⟨rfl, rfl⟩; rfl

private lemma decodeBitMatrixGraph_set_symm {n : ℕ} {curr : List Bool} (hlen : curr.length = n * n)
    (u v : Fin n) (huv : u ≠ v) {S : Set (Sym2 (Fin n))}
    (hcurr : decodeBitMatrixGraph n curr = fromEdgeSet S) :
    decodeBitMatrixGraph n ((curr.set (u.1 * n + v.1) true).set (v.1 * n + u.1) true) =
      fromEdgeSet (insert s(u, v) S) := by
  ext x y
  have hadj_curr : (decodeBitMatrixGraph n curr).Adj x y ↔ s(x, y) ∈ S ∧ x ≠ y := by
    rw [hcurr, fromEdgeSet_adj]
  rw [decodeBitMatrixGraph_adj] at hadj_curr
  rw [decodeBitMatrixGraph_adj, getD_set_fin_pair hlen u v x y, getD_set_fin_pair hlen u v y x,
    fromEdgeSet_adj, Set.mem_insert_iff]
  have hsym2 : s(x, y) = s(u, v) ↔ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
    rw [Sym2.eq, Sym2.rel_iff']; simp
  by_cases h1 : (x = v ∧ y = u) ∨ (x = u ∧ y = v)
  · have hxy : s(x, y) = s(u, v) := hsym2.mpr h1.symm
    have hne : x ≠ y := by rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact huv.symm; exact huv]
    simp [h1, hxy, hne]
  · have h2 : ¬ ((y = v ∧ x = u) ∨ (y = u ∧ x = v)) := fun h ↦ h1 (by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact Or.inr ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩])
    have hnot_eq : s(x, y) ≠ s(u, v) := fun heq ↦ h1 (hsym2.mp heq).symm
    simp only [h1, h2, ↓reduceIte]
    exact ⟨fun h ↦ ⟨Or.inr (hadj_curr.mp h).1, h.1⟩,
      fun ⟨hm, hne⟩ ↦ hadj_curr.mpr ⟨hm.resolve_left hnot_eq, hne⟩⟩

/-- Specification of `computeGoodTree`: for every `k`-edge-deficient temporal graph `G` on `Fin n`
and `q : ℕ` with `2 * q ≤ G.lifetime`, `computeGoodTree (⟨n, G⟩, q)` returns a spanning tree `T`
of `G.underlyingGraph` such that at least `q` of the first `2 * q` snapshots of `G` are
`2 * k`-edge-deficient with respect to `T`. -/
theorem computeGoodTree_spec {n k q : ℕ} {G : TemporalGraph (Fin n)}
    (hG : G.IsKEdgeDeficient k) (hq : 2 * q ≤ G.lifetime) :
    let T := decodeBitMatrixGraph n (computeGoodTreeBits ⟨n, G⟩ q)
    computeGoodTree (⟨n, G⟩, q) = ⟨n, T⟩ ∧ T ≤ G.underlyingGraph ∧ T.IsTree ∧
      q ≤ (G.prefixGraph (2 * q) hq).kDeficientSnapshotCount (2 * k) T := by
  classical
  dsimp only; have hG' := hG; rw [TemporalGraph.isKEdgeDeficient_iff] at hG'
  rcases hG' with ⟨T₀, _⟩
  have hne : Nonempty (Fin n) := T₀.nonempty
  have hn_pos : 0 < n := (Classical.arbitrary (Fin n)).pos
  have hnn : 0 < n * n := Nat.mul_pos hn_pos hn_pos
  have hconn : G.underlyingGraph.Connected := T₀.isTree.connected.mono T₀.le
  let U := G.underlyingGraph
  let _ : Fintype U.edgeSet := Fintype.ofFinite _
  let key := kruskalEdgeKey G (2 * q) hq
  let m := Fintype.card ↥U.edgeFinset
  obtain ⟨τ, hτ_mono⟩ := exists_equiv_monotone (fun e : ↥U.edgeFinset ↦ key e.1)
  have hτ_strict : StrictMono (fun i : Fin m ↦ key (τ i).1) :=
    hτ_mono.strictMono_of_injective fun i j hij ↦ τ.injective <| Subtype.ext <|
      kruskalEdgeKey_injOn G (2 * q) hq (mem_edgeFinset.mp (τ i).2) (mem_edgeFinset.mp (τ j).2) hij
  let cZ : Sym2 (Fin n) → ℤ := fun e ↦ (missingSnapshotWeight G (2 * q) hq e : ℤ)
  have hcτ : Monotone (fun i : Fin m ↦ cZ (τ i).1) := fun i j hij ↦ by
    have hd := Nat.div_le_div_right (c := n * n) (hτ_mono hij)
    dsimp only [Function.comp_apply, key] at hd
    rw [(kruskalEdgeKey_props G (2 * q) hq (mem_edgeFinset.mp (τ i).2)).2,
      (kruskalEdgeKey_props G (2 * q) hq (mem_edgeFinset.mp (τ j).2)).2] at hd
    dsimp only [cZ]; exact_mod_cast hd
  let idxAt : ℕ → Fin (m + 1) := fun s ↦
    ⟨(Finset.univ.filter fun i : Fin m ↦ key (τ i).1 < s).card,
      Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (by simp))⟩
  have hclamp : clampPrefix ⟨n, G⟩ q = 2 * q := by simp [clampPrefix, hq]
  have hloop : ∀ s ≤ (2 * q + 1) * (n * n),
      decodeBitMatrixGraph n (iterUnary kruskalStep kruskalInit (⟨n, G⟩, q) s) =
        fromEdgeSet (U.kruskalChain τ (idxAt s) : Set (Sym2 (Fin n))) := by
    intro s hs
    induction s with
    | zero =>
      have hidx0 : idxAt 0 = 0 := by ext; simp [idxAt]
      rw [hidx0, kruskalChain_zero]; ext x y; simp [iterUnary_zero, kruskalInit]
    | succ s ih =>
      have ihs := ih (Nat.le_of_lt hs)
      have hlen_curr := length_iterUnary_kruskalStep ⟨n, G⟩ q s
      rw [iterUnary_succ]; dsimp only [kruskalStep]; rw [hclamp]
      let wt := s / (n * n); let rem := s % (n * n)
      have hrem_lt : rem < n * n := Nat.mod_lt s hnn
      let u : Fin n := ⟨rem / n, (Nat.div_lt_iff_lt_mul hn_pos).mpr hrem_lt⟩
      let v : Fin n := ⟨rem % n, Nat.mod_lt rem hn_pos⟩
      have hs_decomp : wt * (n * n) + (u.1 * n + v.1) = s := by
        have h1 : u.1 * n + v.1 = rem := by
          dsimp [u, v]; rw [Nat.mul_comm (rem / n) n]; exact Nat.div_add_mod rem n
        rw [h1]; dsimp [wt, rem]; rw [Nat.mul_comm (s / (n * n)) (n * n)]
        exact Nat.div_add_mod s (n * n)
      by_cases hex : ∃ i : Fin m, key (τ i).1 = s
      · rcases hex with ⟨i, hi_key⟩
        have hfb : (Finset.univ.filter fun j : Fin m ↦ key (τ j).1 < s) = Finset.Iio i := by
          ext j; simp [← hi_key, hτ_strict.lt_iff_lt]
        have hfa : (Finset.univ.filter fun j : Fin m ↦ key (τ j).1 < s + 1) = Finset.Iic i := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
          rw [Nat.lt_succ_iff, ← hi_key]
          exact ⟨fun h ↦ by by_contra! hg; exact absurd (hτ_strict hg) (not_lt_of_ge h),
            fun h ↦ hτ_mono h⟩
        have hidx_b : idxAt s = i.castSucc := by ext; simp [idxAt, hfb, Fin.card_Iio]
        have hidx_a : idxAt (s + 1) = i.succ := by ext; dsimp [idxAt]; rw [hfa, Fin.card_Iic]
        rw [hidx_b] at ihs; rw [hidx_a]
        obtain ⟨u', v', huv', hadj', hτi_eq⟩ :=
          exists_lt_rep_of_mem_edgeSet (mem_edgeFinset.mp (τ i).2)
        have hkey_eq : missingSnapshotWeight G (2 * q) hq s(u', v') * (n * n) +
            (u'.1 * n + v'.1) = wt * (n * n) + (u.1 * n + v.1) := by
          dsimp only [key] at hi_key
          rw [← Nat.add_assoc, ← kruskalEdgeKey_mk_of_lt G (2 * q) hq huv', ← hτi_eq, hi_key,
            hs_decomp]
        have hwt_eq : missingSnapshotWeight G (2 * q) hq s(u', v') = wt := by
          have hd := congrArg (· / (n * n)) hkey_eq
          rwa [Nat.mul_comm _ (n * n), Nat.mul_add_div hnn,
            Nat.div_eq_of_lt (fin_pair_idx_props u' v').1, Nat.add_zero, Nat.mul_comm _ (n * n),
            Nat.mul_add_div hnn, Nat.div_eq_of_lt (fin_pair_idx_props u v).1, Nat.add_zero] at hd
        have hpair_eq : u'.1 * n + v'.1 = u.1 * n + v.1 := by
          rw [hwt_eq] at hkey_eq; exact Nat.add_left_cancel hkey_eq
        rcases (fin_pair_idx_inj u' v' u v).mp hpair_eq with ⟨hu_eq, hv_eq⟩
        have hu_val : u.1 = u'.1 := (congrArg Fin.val hu_eq).symm
        have hv_val : v.1 = v'.1 := (congrArg Fin.val hv_eq).symm
        have hpart1 : (decide (u.1 < v.1) && decide (v.1 < n) && underlyingAdjBool ⟨n, G⟩ u.1 v.1 &&
            decide (missingPrefixCount ⟨n, G⟩ (2 * q) u.1 v.1 = wt)) = true := by
          rw [hu_val, hv_val]; simp [huv', v'.2,
            (underlyingAdjBool_fin_eq_true_iff ⟨n, G⟩ u' v').mpr hadj',
            missingPrefixCount_eq_missingSnapshotWeight ⟨n, G⟩ (2 * q) hq u' v', hwt_eq]
        change decodeBitMatrixGraph n (if (decide (u.1 < v.1) && decide (v.1 < n) &&
            underlyingAdjBool ⟨n, G⟩ u.1 v.1 &&
            decide (missingPrefixCount ⟨n, G⟩ (2 * q) u.1 v.1 = wt) &&
            !(reachBool n (iterUnary kruskalStep kruskalInit (⟨n, G⟩, q) s) u.1 v.1)) then
            (((iterUnary kruskalStep kruskalInit (⟨n, G⟩, q) s).set (u.1 * n + v.1) true).set
              (v.1 * n + u.1) true) else iterUnary kruskalStep kruskalInit (⟨n, G⟩, q) s) = _
        rw [hpart1, Bool.true_and, hu_val, hv_val]
        by_cases hreach : (fromEdgeSet (U.kruskalChain τ i.castSucc : Set _)).Reachable u' v'
        · have hrb : reachBool n (iterUnary kruskalStep kruskalInit (⟨n, G⟩, q) s) u'.1 v'.1 =
              true := by rw [reachBool_fin_eq_true_iff, ihs]; exact hreach
          rw [hrb]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [ihs, U.kruskalChain_succ_of_reachable hτi_eq hreach]
        · have hrb : reachBool n (iterUnary kruskalStep kruskalInit (⟨n, G⟩, q) s) u'.1 v'.1 =
              false := by
            rw [Bool.eq_false_iff, ne_eq, reachBool_fin_eq_true_iff, ihs]; exact hreach
          rw [hrb]; simp only [Bool.not_false, ↓reduceIte]
          rw [decodeBitMatrixGraph_set_symm hlen_curr u' v' hadj'.ne ihs,
            U.kruskalChain_succ_of_not_reachable hτi_eq hreach, Finset.coe_insert, hτi_eq]
      · push Not at hex
        have hidx_eq : idxAt (s + 1) = idxAt s := by
          ext; dsimp [idxAt]; congr 1; ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h ↦ lt_of_le_of_ne (Nat.lt_succ_iff.mp h) (hex j),
            fun h ↦ lt_trans h (Nat.lt_succ_self s)⟩
        have hcf : (decide (u.1 < v.1) && decide (v.1 < n) && underlyingAdjBool ⟨n, G⟩ u.1 v.1 &&
            decide (missingPrefixCount ⟨n, G⟩ (2 * q) u.1 v.1 = wt) &&
            !(reachBool n (iterUnary kruskalStep kruskalInit (⟨n, G⟩, q) s) u.1 v.1)) = false := by
          rw [Bool.eq_false_iff]; intro ht; simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
          rcases ht with ⟨⟨⟨⟨huv_lt, _⟩, hadj_b⟩, hmiss_eq⟩, _⟩
          have hadj_U := (underlyingAdjBool_fin_eq_true_iff ⟨n, G⟩ u v).mp hadj_b
          rw [missingPrefixCount_eq_missingSnapshotWeight ⟨n, G⟩ (2 * q) hq u v] at hmiss_eq
          let e : ↥U.edgeFinset := ⟨s(u, v), mem_edgeFinset.mpr (U.mem_edgeSet.mpr hadj_U)⟩
          refine hex (τ.symm e) ?_; rw [Equiv.apply_symm_apply]
          change kruskalEdgeKey G (2 * q) hq s(u, v) = s
          rw [kruskalEdgeKey_mk_of_lt G (2 * q) hq huv_lt, hmiss_eq, Nat.add_assoc, hs_decomp]
        change decodeBitMatrixGraph n (if (decide (u.1 < v.1) && decide (v.1 < n) &&
            underlyingAdjBool ⟨n, G⟩ u.1 v.1 &&
            decide (missingPrefixCount ⟨n, G⟩ (2 * q) u.1 v.1 = wt) &&
            !(reachBool n (iterUnary kruskalStep kruskalInit (⟨n, G⟩, q) s) u.1 v.1)) then _
            else _) = _
        rw [hcf, hidx_eq]; simpa using ihs
  have hfinal_idx : idxAt ((2 * q + 1) * (n * n)) = Fin.last m := by
    ext; dsimp [idxAt]; rw [Finset.filter_true_of_mem fun i _ ↦
      (kruskalEdgeKey_props G (2 * q) hq (mem_edgeFinset.mp (τ i).2)).1,
      Finset.card_univ, Fintype.card_fin]
  have hT_eq : decodeBitMatrixGraph n (computeGoodTreeBits ⟨n, G⟩ q) =
      fromEdgeSet (U.kruskalFinset τ : Set (Sym2 (Fin n))) := by
    change decodeBitMatrixGraph n (iterUnary kruskalStep kruskalInit (⟨n, G⟩, q)
      ((clampPrefix ⟨n, G⟩ q + 1) * (n * n))) = _
    rw [hclamp, hloop ((2 * q + 1) * (n * n)) le_rfl, hfinal_idx, ← kruskalFinset_def]
  obtain ⟨hST, -, -, hopt⟩ := hconn.kruskal_minimum_spanning_tree hcτ
  rw [isSpanningTree_iff] at hST
  have hT_le : decodeBitMatrixGraph n (computeGoodTreeBits ⟨n, G⟩ q) ≤ U :=
    hT_eq ▸ fromEdgeSet_le_of_subset_edgeSet hST.1
  have hT_tree : (decodeBitMatrixGraph n (computeGoodTreeBits ⟨n, G⟩ q)).IsTree := hT_eq ▸ hST.2
  let Tspan : U.SpanningTree :=
    ⟨decodeBitMatrixGraph n (computeGoodTreeBits ⟨n, G⟩ q), hT_le, hT_tree⟩
  let _ : Fintype Tspan.toSimpleGraph.edgeSet := Fintype.ofFinite _
  have hedgeT : Tspan.toSimpleGraph.edgeFinset = U.kruskalFinset τ := by
    ext e; simp only [mem_edgeFinset, Tspan, hT_eq]
    rw [edgeSet_fromEdgeSet_of_subset_edgeSet hST.1]; rfl
  refine ⟨rfl, hT_le, hT_tree,
    isTwoMulDeficientOnPrefix_of_minWeightSpanningTree hG hq Tspan fun F' hF' ↦ ?_⟩
  rw [hedgeT]; dsimp [U, cZ] at hopt ⊢; exact_mod_cast hopt F' hF'

end Papers.arxiv_2605_15833
