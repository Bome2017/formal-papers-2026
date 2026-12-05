module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leon Kullmann, Phuoc Lucky Trinh, Leon
   Kellerhals, Mitja Krebs, André Nichterlein, Stefan Schmid, "Designing Caterpillars for
   Graphs: Approximation and Hardness", arXiv:2608.24510, https://arxiv.org/abs/2608.24510.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24510.ThreePartition
public import Papers.arxiv_2608_24510.TiCHardnessGraphs
public import Papers.arxiv_2608_24510.TiCHardnessBackward
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3: NP-Hardness of Tree in Caterpillar (`TiC`, `TiCLegged`, `TiCFixedHost`)

This module completes **Theorem `thm:Tree-into-Caterpillar`** (`main.tex:1064-1071`) together with
Remark 1 (`main.tex:1733-1740`, degree-bound variant `TiC`) and Remark 2 (`main.tex:1742-1745`,
fixed-host variant `TiCFixedHost`). Combining the strong (unary) NP-hardness of 3-Partition
(`threePartition_unary_npHard`), the concrete stride-encoded graphs in `TiCHardnessGraphs.lean`,
and the forward/backward directions (`TiCHardnessSetup.lean`, `TiCHardnessHost.lean`,
`TiCHardnessBackward.lean`), we prove unconditional NP-hardness of all three variants under
standard Lean axioms.

## Main definitions

* `Papers.arxiv_2608_24510.toTiCLegged`, `Papers.arxiv_2608_24510.toTiC`,
  `Papers.arxiv_2608_24510.toTiCFixedHost`: polynomial-time reductions from unary 3-Partition.

## Main results

* `Papers.arxiv_2608_24510.ticLegged_npHard` (**Theorem `thm:Tree-into-Caterpillar`**):
  `TiCLegged` is NP-hard under `encGiC`.
* `Papers.arxiv_2608_24510.tic_npHard` (**Theorem `thm:Tree-into-Caterpillar`**, Remark 1):
  `TiC` is NP-hard under `encGiC`.
* `Papers.arxiv_2608_24510.ticFixedHost_npHard` (Remark 2): `TiCFixedHost` is NP-hard under
  `encTiCFixedHost`.
-/

public section

namespace Papers.arxiv_2608_24510

open SimpleGraph Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Auxiliary isomorphism and trivial YES/NO helpers -/

private theorem graphCost_congr_iso {V W : Type*} [Fintype V] [Fintype W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} {C₁ : SimpleGraph V} {C₂ : SimpleGraph W}
    (eG : G₁ ≃g G₂) (eC : C₁ ≃g C₂) (he : ∀ v, eG v = eC v) :
    graphCost G₁ C₁ = graphCost G₂ C₂ := by
  classical
  have h2a := two_mul_graphCost G₁ C₁
  have h2b := two_mul_graphCost G₂ C₂
  have hsum : (∑ u : V, ∑ v : V, if G₁.Adj u v then C₁.dist u v else 0) =
      ∑ u : W, ∑ v : W, if G₂.Adj u v then C₂.dist u v else 0 := by
    symm
    rw [← Equiv.sum_comp eG.toEquiv]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Equiv.sum_comp eG.toEquiv]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hadj : G₂.Adj (eG.toEquiv u) (eG.toEquiv v) ↔ G₁.Adj u v := eG.map_rel_iff
    have hdist : C₂.dist (eG.toEquiv u) (eG.toEquiv v) = C₁.dist u v := by
      change C₂.dist (eG u) (eG v) = C₁.dist u v
      rw [he u, he v]; exact eC.dist_eq u v
    simp only [hadj]
    split_ifs
    · exact hdist
    · rfl
  omega

private def fixedYesGraph : Graph := ⟨[0], []⟩
private def fixedNoGraph : Graph := ⟨[0, 1], [(0, 1)]⟩

private def fixedYesLayout : CaterpillarLayout {w // w ∈ fixedYesGraph.vertices} where
  spine := [⟨0, by simp [fixedYesGraph]⟩]
  segIdx _ := ⟨0, by simp⟩
  spine_ne_nil := by simp
  spine_nodup := by simp
  segIdx_spine _ := Fin.ext (by simp)

private theorem fixedYesLayout_toSimpleGraph :
    fixedYesLayout.toSimpleGraph = fixedYesGraph.induced := by
  ext u v
  have h1 : ∀ a b : {w // w ∈ fixedYesGraph.vertices}, a = b := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
    simp only [fixedYesGraph, List.mem_cons, List.not_mem_nil, or_false] at ha hb
    exact Subtype.ext (ha.trans hb.symm)
  have huv : u = v := h1 u v
  subst huv
  simp [SimpleGraph.irrefl]

private theorem fixedYesGraph_isTree : fixedYesGraph.induced.IsTree := by
  rw [← fixedYesLayout_toSimpleGraph]
  exact fixedYesLayout.toSimpleGraph_isTree

private theorem fixedYesGraph_isLegged : IsLeggedCaterpillar 2 fixedYesGraph.induced := by
  classical
  rw [← fixedYesLayout_toSimpleGraph]
  refine fixedYesLayout.toSimpleGraph_isLeggedCaterpillar_of_hasMaxLegs ?_
    (Or.inl (by simp [fixedYesLayout]))
  rw [CaterpillarLayout.hasMaxLegs_iff]
  intro i
  have h0 : (fixedYesLayout.legs i).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro v hv
    have hvne := (fixedYesLayout.mem_legs i v).mp hv |>.2
    have h1 : ∀ a b : {w // w ∈ fixedYesGraph.vertices}, a = b := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
      simp only [fixedYesGraph, List.mem_cons, List.not_mem_nil, or_false] at ha hb
      exact Subtype.ext (ha.trans hb.symm)
    exact hvne (h1 _ _)
  omega

private theorem fixedYesGraph_cost : graphCost fixedYesGraph.induced fixedYesGraph.induced = 0 := by
  classical
  rw [graphCost_eq_sum_edgeFinset]
  refine Finset.sum_eq_zero fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
    exfalso
    have hu := u.2; have hv := v.2
    simp only [fixedYesGraph, List.mem_cons, List.not_mem_nil, or_false] at hu hv
    exact fixedYesGraph.induced.ne_of_adj he (Subtype.ext (hu.trans hv.symm))

private theorem fixedYesTiC_mem_TiCLegged : (⟨fixedYesGraph, 2, 0⟩ : GiCInstance) ∈ TiCLegged := by
  rw [mem_TiCLegged]
  exact ⟨fixedYesGraph_isTree, fixedYesGraph.induced, fixedYesGraph_isLegged,
    le_of_eq fixedYesGraph_cost⟩

private theorem fixedYesTiC_mem_TiC : (⟨fixedYesGraph, 2, 0⟩ : GiCInstance) ∈ TiC := by
  classical
  rw [mem_TiC]
  refine ⟨fixedYesGraph_isTree, le_rfl, fixedYesGraph.induced, ?_, le_of_eq fixedYesGraph_cost⟩
  rw [isDegreeCaterpillar_iff]
  refine ⟨(isLeggedCaterpillar_iff.mp fixedYesGraph_isLegged).1, fun v ↦ ?_⟩
  have hcard : Fintype.card {w // w ∈ fixedYesGraph.vertices} = 1 := by
    have : Unique {w // w ∈ fixedYesGraph.vertices} :=
      { default := ⟨0, by simp [fixedYesGraph]⟩
        uniq := fun ⟨a, ha⟩ ↦ by
          simp only [fixedYesGraph, List.mem_cons, List.not_mem_nil, or_false] at ha
          exact Subtype.ext ha }
    exact Fintype.card_unique
  have := fixedYesGraph.induced.degree_lt_card_verts v
  omega

private theorem fixedYesTiCFixedHost_mem :
    (⟨fixedYesGraph, fixedYesGraph, 0⟩ : TiCFixedHostInstance) ∈ TiCFixedHost := by
  rw [mem_TiCFixedHost]
  refine ⟨fixedYesGraph_isTree, (isLeggedCaterpillar_iff.mp fixedYesGraph_isLegged).1,
    Equiv.refl _, ?_⟩
  have hcomap : fixedYesGraph.induced.comap (Equiv.refl _) = fixedYesGraph.induced := rfl
  rw [hcomap]
  exact le_of_eq fixedYesGraph_cost

private theorem fixedNoGraph_cost_pos {C : SimpleGraph {w // w ∈ fixedNoGraph.vertices}}
    (hC : C.Connected) : 1 ≤ graphCost fixedNoGraph.induced C := by
  classical
  have h01 : fixedNoGraph.induced.Adj
      ⟨0, by simp [fixedNoGraph]⟩ ⟨1, by simp [fixedNoGraph]⟩ := by
    rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
    exact ⟨by dsimp only; omega, Or.inl (by simp [fixedNoGraph])⟩
  have hcard : 1 ≤ fixedNoGraph.induced.edgeFinset.card :=
    Finset.card_pos.mpr ⟨s(⟨0, by simp [fixedNoGraph]⟩, ⟨1, by simp [fixedNoGraph]⟩),
      by rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact h01⟩
  exact hcard.trans (card_edgeFinset_le_graphCost hC)

private theorem fixedNoTiC_notMem_TiCLegged :
    (⟨fixedNoGraph, 2, 0⟩ : GiCInstance) ∉ TiCLegged := by
  rw [mem_TiCLegged]
  rintro ⟨_, C, hC, hcost⟩
  have htree := (isCaterpillar_iff.mp (isLeggedCaterpillar_iff.mp hC).1).1
  have := fixedNoGraph_cost_pos htree.1
  dsimp only at hcost
  omega

private theorem fixedNoTiC_notMem_TiC :
    (⟨fixedNoGraph, 2, 0⟩ : GiCInstance) ∉ TiC := by
  classical
  rw [mem_TiC]
  rintro ⟨_, _, C, hC, hcost⟩
  have htree := (isCaterpillar_iff.mp (isDegreeCaterpillar_iff.mp hC).1).1
  have := fixedNoGraph_cost_pos htree.1
  dsimp only at hcost
  omega

private theorem fixedNoTiCFixedHost_notMem :
    (⟨fixedNoGraph, fixedNoGraph, 0⟩ : TiCFixedHostInstance) ∉ TiCFixedHost := by
  rw [mem_TiCFixedHost]
  rintro ⟨_, hhost, π, hcost⟩
  have hC : (fixedNoGraph.induced.comap π).Connected := by
    let e : fixedNoGraph.induced.comap π ≃g fixedNoGraph.induced :=
      { toEquiv := π, map_rel_iff' := Iff.rfl }
    exact (e.isTree_iff.mpr (isCaterpillar_iff.mp hhost).1).1
  have := fixedNoGraph_cost_pos hC
  dsimp only at hcost
  omega

/-! ### Executable reductions from unary 3-Partition to `TiCLegged`, `TiC`, and `TiCFixedHost` -/

/-- Decidable validity check for a nonempty 3-Partition instance. -/
def isValid3P (x : ThreePartitionInstance) : Bool :=
  (x.items.length % 3 == 0) &&
  (x.items.all fun a ↦ decide (x.bound < 4 * a) && decide (2 * a < x.bound)) &&
  (x.items.sum == (x.items.length / 3) * x.bound)

/-- Polynomial-time reduction from unary 3-Partition to `TiCLegged` (`main.tex:1073-1104`). -/
def toTiCLegged (x : ThreePartitionInstance) : GiCInstance :=
  if x.items.isEmpty then ⟨fixedYesGraph, 2, 0⟩
  else if isValid3P x then
    let n := x.items.length / 3
    let M := ticScale n
    let B' := M * x.bound
    let aList' := x.items.map (M * ·)
    ⟨ticTreeGraph n B' aList', ticDelta n B', ticTargetW n B'⟩
  else ⟨fixedNoGraph, 2, 0⟩

/-- Polynomial-time reduction from unary 3-Partition to `TiC` (Remark 1, `main.tex:1733-1740`). -/
def toTiC (x : ThreePartitionInstance) : GiCInstance :=
  if x.items.isEmpty then ⟨fixedYesGraph, 2, 0⟩
  else if isValid3P x then
    let n := x.items.length / 3
    let M := ticScale n
    let B' := M * x.bound
    let aList' := x.items.map (M * ·)
    ⟨ticTreeGraph n B' aList', ticDelta n B' + 2, ticTargetW n B'⟩
  else ⟨fixedNoGraph, 2, 0⟩

/-- Polynomial-time reduction from unary 3-Partition to `TiCFixedHost`
(Remark 2, `main.tex:1742-1745`). -/
def toTiCFixedHost (x : ThreePartitionInstance) : TiCFixedHostInstance :=
  if x.items.isEmpty then ⟨fixedYesGraph, fixedYesGraph, 0⟩
  else if isValid3P x then
    let n := x.items.length / 3
    let M := ticScale n
    let B' := M * x.bound
    let aList' := x.items.map (M * ·)
    ⟨ticTreeGraph n B' aList', ticHostGraph n B', ticTargetW n B'⟩
  else ⟨fixedNoGraph, fixedNoGraph, 0⟩

/-! ### Correctness of `toTiCLegged`, `toTiC`, and `toTiCFixedHost` -/

private theorem mem_ThreePartition_of_nil {x : ThreePartitionInstance} (h : x.items = []) :
    x ∈ ThreePartition := by
  rw [mem_ThreePartition]
  exact ⟨0, by simp [h], fun a ha ↦ by simp [h] at ha,
    fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩

private theorem isValid3P_of_mem {x : ThreePartitionInstance} (hx : x ∈ ThreePartition) :
    isValid3P x = true := by
  rw [mem_ThreePartition] at hx
  rcases hx with ⟨n, hlen, hbnd, f, _, hf_sum⟩
  unfold isValid3P
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq]
  refine ⟨⟨by omega, fun a ha ↦ hbnd a ha⟩, ?_⟩
  have hsum_all : x.items.sum =
      ∑ i : Fin (3 * n), x.items[i.val]'(by rw [hlen]; exact i.isLt) := by
    have h1 := List.sum_ofFn (f := fun i : Fin x.items.length ↦ x.items[i.val]'i.isLt)
    have hof : List.ofFn (fun i : Fin x.items.length ↦ x.items[i.val]'i.isLt) = x.items :=
      List.ofFn_getElem (xs := x.items)
    rw [hof] at h1
    rw [h1]
    exact Fintype.sum_equiv (finCongr hlen) _ _ (fun _ ↦ rfl)
  rw [hsum_all]
  have hpart : (∑ i : Fin (3 * n), x.items[i.val]'(by rw [hlen]; exact i.isLt)) =
      ∑ j : Fin n, ∑ i ∈ Finset.univ.filter fun i : Fin (3 * n) ↦ f i = j,
        x.items[i.val]'(by rw [hlen]; exact i.isLt) := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext i; simp
    · intro j₁ _ j₂ _ hne; change Disjoint _ _
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)
  rw [hpart, Finset.sum_congr rfl fun j _ ↦ hf_sum j]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hn_eq : x.items.length / 3 = n := by omega
  rw [hn_eq]

private theorem mem_ThreePartition_iff_scaled {x : ThreePartitionInstance}
    (hne : x.items ≠ []) (hval : isValid3P x = true) :
    let n := x.items.length / 3
    let M := ticScale n
    let B' := M * x.bound
    let aList' := x.items.map (M * ·)
    have hlen' : aList'.length = 3 * n := by
      unfold isValid3P at hval
      simp only [Bool.and_eq_true, beq_iff_eq] at hval
      simp [aList']; omega
    let a' : Fin (3 * n) → ℕ := fun i ↦ aList'[i.val]'(by rw [hlen']; exact i.isLt)
    1 ≤ n ∧
    (∑ i : Fin (3 * n), a' i = n * B') ∧
    (∀ i : Fin (3 * n),
      3 * n + 1 ≤ B' ∧ ticLambda n + 3 * n + 5 ≤ a' i ∧
      B' + 4 * ticLambda n + 4 ≤ 4 * a' i ∧ 1 ≤ a' i ∧ B' < 4 * a' i ∧ 2 * a' i < B') ∧
    (x ∈ ThreePartition ↔
      ∃ f : Fin (3 * n) → Fin n,
        (∀ j : Fin n, (Finset.univ.filter fun i : Fin (3 * n) ↦ f i = j).card = 3) ∧
        (∀ j : Fin n, (∑ i ∈ Finset.univ.filter fun i : Fin (3 * n) ↦ f i = j, a' i) = B')) := by
  intro n M B' aList' hlen' a'
  unfold isValid3P at hval
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hval
  obtain ⟨⟨hmod, hall⟩, hsum_list⟩ := hval
  have hlen : x.items.length = 3 * n := by omega
  have hn_pos : 1 ≤ n := by
    have := List.length_pos_of_ne_nil hne; omega
  let a : Fin (3 * n) → ℕ := fun i ↦ x.items[i.val]'(by rw [hlen]; exact i.isLt)
  have ha'_eq : ∀ i : Fin (3 * n), a' i = M * a i := fun i ↦ by
    simp [a', aList', a]
  have hbnd_a : ∀ i : Fin (3 * n), x.bound < 4 * a i ∧ 2 * a i < x.bound := fun i ↦
    hall _ (List.getElem_mem _)
  have hass := (ticScaled_assumptions hbnd_a).1
  have hsum_a : ∑ i : Fin (3 * n), a i = n * x.bound := by
    have h1 := List.sum_ofFn (f := fun i : Fin x.items.length ↦ x.items[i.val]'i.isLt)
    have hof : List.ofFn (fun i : Fin x.items.length ↦ x.items[i.val]'i.isLt) = x.items :=
      List.ofFn_getElem (xs := x.items)
    rw [hof] at h1
    rw [← hsum_list, h1]
    exact (Fintype.sum_equiv (finCongr hlen) _ _ (fun _ ↦ rfl)).symm
  have hsum_a' : ∑ i : Fin (3 * n), a' i = n * B' := by
    calc ∑ i : Fin (3 * n), a' i = ∑ i : Fin (3 * n), M * a i :=
          Finset.sum_congr rfl fun i _ ↦ ha'_eq i
      _ = M * ∑ i : Fin (3 * n), a i := (Finset.mul_sum _ _ _).symm
      _ = M * (n * x.bound) := by rw [hsum_a]
      _ = n * B' := by dsimp only [B']; ring
  have hM_pos : 0 < M := by have := (ticScale_pos_even n).1; omega
  refine ⟨hn_pos, hsum_a', fun i ↦ by rw [ha'_eq i]; exact hass i, ?_⟩
  rw [mem_ThreePartition]
  constructor
  · rintro ⟨n₁, hlen₁, _, f, hcard, hsumf⟩
    have hn_eq : n₁ = n := by omega
    subst hn_eq
    refine ⟨f, hcard, fun j ↦ ?_⟩
    calc ∑ i ∈ Finset.univ.filter fun i : Fin (3 * n) ↦ f i = j, a' i
        = ∑ i ∈ Finset.univ.filter fun i : Fin (3 * n) ↦ f i = j, M * a i :=
            Finset.sum_congr rfl fun i _ ↦ ha'_eq i
      _ = M * ∑ i ∈ Finset.univ.filter fun i : Fin (3 * n) ↦ f i = j, a i :=
            (Finset.mul_sum _ _ _).symm
      _ = B' := by rw [hsumf j]
  · rintro ⟨f, hcard, hsumf⟩
    refine ⟨n, hlen, hall, f, hcard, fun j ↦ ?_⟩
    have hmul : M * ∑ i ∈ Finset.univ.filter fun i : Fin (3 * n) ↦ f i = j, a i = M * x.bound := by
      rw [Finset.mul_sum]
      calc ∑ i ∈ Finset.univ.filter fun i : Fin (3 * n) ↦ f i = j, M * a i
          = ∑ i ∈ Finset.univ.filter fun i : Fin (3 * n) ↦ f i = j, a' i :=
              Finset.sum_congr rfl fun i _ ↦ (ha'_eq i).symm
        _ = M * x.bound := hsumf j
    exact Nat.eq_of_mul_eq_mul_left hM_pos hmul

private theorem tic_scaled_dispatch {α : Type*} {S : Set α}
    {x : ThreePartitionInstance} {yYes yNo yMain : α}
    (hYes : yYes ∈ S) (hNo : yNo ∉ S)
    (hMain : ∀ (hlen' : (x.items.map (ticScale (x.items.length / 3) * ·)).length =
        3 * (x.items.length / 3)) (hn : 1 ≤ x.items.length / 3),
      let n := x.items.length / 3
      let B' := ticScale n * x.bound
      let aList' := x.items.map (ticScale n * ·)
      let a' : Fin (3 * n) → ℕ := fun i ↦ aList'[i.val]'(by rw [hlen']; exact i.isLt)
      (∑ i : Fin (3 * n), a' i = n * B') →
      (∀ i : Fin (3 * n),
        3 * n + 1 ≤ B' ∧ ticLambda n + 3 * n + 5 ≤ a' i ∧
        B' + 4 * ticLambda n + 4 ≤ 4 * a' i ∧ 1 ≤ a' i ∧ B' < 4 * a' i ∧ 2 * a' i < B') →
      3 * n + 2 ≤ ticK2 n B' + B' →
      (ticTree hn a' B' ≃g (ticTreeGraph n B' aList').induced) →
      (yMain ∈ S ↔
        ∃ f : Fin (3 * n) → Fin n,
          (∀ j : Fin n, (Finset.univ.filter fun i : Fin (3 * n) ↦ f i = j).card = 3) ∧
          (∀ j : Fin n,
            (∑ i ∈ Finset.univ.filter fun i : Fin (3 * n) ↦ f i = j, a' i) = B'))) :
    (if x.items.isEmpty then yYes else if isValid3P x then yMain else yNo) ∈ S ↔
      x ∈ ThreePartition := by
  by_cases hemp : x.items.isEmpty = true
  · simp only [hemp, ↓reduceIte]
    exact ⟨fun _ ↦ mem_ThreePartition_of_nil (List.isEmpty_iff.mp hemp), fun _ ↦ hYes⟩
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    have hne : x.items ≠ [] := fun h ↦ hemp (by simp [h])
    by_cases hval : isValid3P x = true
    · simp only [hval, ↓reduceIte]
      have hlen' : (x.items.map (ticScale (x.items.length / 3) * ·)).length =
          3 * (x.items.length / 3) := by
        unfold isValid3P at hval; simp only [Bool.and_eq_true, beq_iff_eq] at hval
        simp; omega
      obtain ⟨hn, hsum', hass', h3p_iff⟩ := mem_ThreePartition_iff_scaled hne hval
      have ha_lt : ∀ i : Fin (3 * (x.items.length / 3)),
          (x.items.map (ticScale (x.items.length / 3) * ·))[i.val]'(by rw [hlen']; exact i.isLt) <
            ticScale (x.items.length / 3) * x.bound := fun i ↦ by
        have h1 : 2 * (x.items.map (ticScale (x.items.length / 3) * ·))[i.val]'(by
            rw [hlen']; exact i.isLt) < ticScale (x.items.length / 3) * x.bound :=
          (hass' i).2.2.2.2.2
        omega
      have hB3' : 3 * (x.items.length / 3) + 2 ≤
          ticK2 (x.items.length / 3) (ticScale (x.items.length / 3) * x.bound) +
            ticScale (x.items.length / 3) * x.bound := by
        have h1 := (hass' ⟨0, by omega⟩).1
        have h2 := ticK2_eq (x.items.length / 3) (ticScale (x.items.length / 3) * x.bound); omega
      obtain ⟨eT⟩ := ticTree_iso_ticTreeGraph hn hlen' ha_lt
      rw [h3p_iff]
      exact hMain hlen' hn hsum' hass' hB3' eT
    · simp only [hval, Bool.false_eq_true, ↓reduceIte]
      exact ⟨fun h ↦ absurd h hNo, fun hx ↦ absurd (isValid3P_of_mem hx) hval⟩

private theorem tic_transfer_iso {V W : Type*} (eT : V ≃ W) (C : SimpleGraph V) :
    ∃ (C' : SimpleGraph W) (eC : C ≃g C'), ∀ v, eT v = eC v :=
  ⟨C.comap eT.symm,
    { toEquiv := eT
      map_rel_iff' := fun {u v} ↦ by
        change C.Adj (eT.symm (eT u)) (eT.symm (eT v)) ↔ C.Adj u v
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] },
    fun _ ↦ rfl⟩

/-- Correctness equivalence of `toTiCLegged`. -/
theorem toTiCLegged_mem_iff (x : ThreePartitionInstance) :
    toTiCLegged x ∈ TiCLegged ↔ x ∈ ThreePartition := by
  unfold toTiCLegged
  refine tic_scaled_dispatch fixedYesTiC_mem_TiCLegged fixedNoTiC_notMem_TiCLegged
    fun hlen' hn hsum' hass' hB3' eT ↦ ?_
  dsimp only
  rw [mem_TiCLegged]
  dsimp only
  constructor
  · rintro ⟨_, C', hC'_leg, hC'_cost⟩
    let C := C'.comap eT.toEquiv
    let eC : C ≃g C' := { toEquiv := eT.toEquiv, map_rel_iff' := Iff.rfl }
    have hC_leg : IsLeggedCaterpillar _ C := (isLeggedCaterpillar_iso eC).mpr hC'_leg
    have hC_cost := hC'_cost
    rw [← graphCost_congr_iso eT eC (fun _ ↦ rfl)] at hC_cost
    exact tic_backward_legged_core hn (hass' ⟨0, by omega⟩).1 hsum'
      (fun i ↦ (hass' i).2.1) (fun i ↦ (hass' i).2.2.1) hC_leg hC_cost
  · rintro ⟨f, hf_card, hf_sum⟩
    obtain ⟨_, hL_leg, _, hL_cost⟩ := tic_forward_core hn
      (fun i ↦ (hass' i).2.2.2.1) hB3' f hf_card hf_sum
    obtain ⟨C', eC, he⟩ := tic_transfer_iso eT.toEquiv _
    refine ⟨eT.isTree_iff.mp (ticTree_isTree hn _ _), C',
      (isLeggedCaterpillar_iso eC).mp hL_leg, ?_⟩
    rw [← graphCost_congr_iso eT eC he]; exact le_of_eq hL_cost

/-- Correctness equivalence of `toTiC` (Remark 1). -/
theorem toTiC_mem_iff (x : ThreePartitionInstance) :
    toTiC x ∈ TiC ↔ x ∈ ThreePartition := by
  unfold toTiC
  refine tic_scaled_dispatch fixedYesTiC_mem_TiC fixedNoTiC_notMem_TiC
    fun hlen' hn hsum' hass' hB3' eT ↦ ?_
  dsimp only
  rw [mem_TiC]
  dsimp only
  constructor
  · rintro ⟨_, _, C', hC'_deg, hC'_cost⟩
    let C := C'.comap eT.toEquiv
    let eC : C ≃g C' := { toEquiv := eT.toEquiv, map_rel_iff' := Iff.rfl }
    have hC_deg : IsDegreeCaterpillar _ C := (isDegreeCaterpillar_iso eC).mpr hC'_deg
    have hC_cost := hC'_cost
    rw [← graphCost_congr_iso eT eC (fun _ ↦ rfl)] at hC_cost
    exact tic_backward_degree_core hn (hass' ⟨0, by omega⟩).1 hsum'
      (fun i ↦ (hass' i).2.1) (fun i ↦ (hass' i).2.2.1) hC_deg hC_cost
  · rintro ⟨f, hf_card, hf_sum⟩
    obtain ⟨_, _, hL_deg, hL_cost⟩ := tic_forward_core hn
      (fun i ↦ (hass' i).2.2.2.1) hB3' f hf_card hf_sum
    obtain ⟨C', eC, he⟩ := tic_transfer_iso eT.toEquiv _
    refine ⟨eT.isTree_iff.mp (ticTree_isTree hn _ _), by omega, C',
      (isDegreeCaterpillar_iso eC).mp hL_deg, ?_⟩
    rw [← graphCost_congr_iso eT eC he]; exact le_of_eq hL_cost

/-- Correctness equivalence of `toTiCFixedHost` (Remark 2). -/
theorem toTiCFixedHost_mem_iff (x : ThreePartitionInstance) :
    toTiCFixedHost x ∈ TiCFixedHost ↔ x ∈ ThreePartition := by
  unfold toTiCFixedHost
  refine tic_scaled_dispatch fixedYesTiCFixedHost_mem fixedNoTiCFixedHost_notMem
    fun hlen' hn hsum' hass' hB3' eT ↦ ?_
  dsimp only
  obtain ⟨eH⟩ := ticFixedHost_iso_ticHostGraph hn (ticScale (x.items.length / 3) * x.bound)
  have hH_leg := ticFixedHostLayout_isLeggedCaterpillar hn hB3'
  rw [mem_TiCFixedHost]
  dsimp only
  constructor
  · rintro ⟨_, _, π, hcost⟩
    let C' := (ticHostGraph _ _).induced.comap π
    let C := C'.comap eT.toEquiv
    let eC1 : C ≃g C' := { toEquiv := eT.toEquiv, map_rel_iff' := Iff.rfl }
    let eC2 : C' ≃g (ticHostGraph _ _).induced := { toEquiv := π, map_rel_iff' := Iff.rfl }
    have hC_leg : IsLeggedCaterpillar _ C :=
      (isLeggedCaterpillar_iso ((eC1.trans eC2).trans eH.symm)).mpr hH_leg
    have hC_cost := hcost
    rw [← graphCost_congr_iso eT eC1 (fun _ ↦ rfl)] at hC_cost
    exact tic_backward_legged_core hn (hass' ⟨0, by omega⟩).1 hsum'
      (fun i ↦ (hass' i).2.1) (fun i ↦ (hass' i).2.2.1) hC_leg hC_cost
  · rintro ⟨f, hf_card, hf_sum⟩
    obtain ⟨_, _, _, hL_cost⟩ := tic_forward_core hn
      (fun i ↦ (hass' i).2.2.2.1) hB3' f hf_card hf_sum
    obtain ⟨eLH⟩ := ticIntendedLayout_iso_fixedHost hn (fun i ↦ (hass' i).2.2.2.1) f hf_sum
    let eFull := eLH.trans eH
    let π := eT.toEquiv.symm.trans eFull.toEquiv
    let eC : (ticIntendedLayout hn _ _ f).toSimpleGraph ≃g
        (ticHostGraph _ _).induced.comap π :=
      { toEquiv := eT.toEquiv
        map_rel_iff' := fun {u v} ↦ by
          change (ticHostGraph _ _).induced.Adj (eFull (eT.toEquiv.symm (eT.toEquiv u)))
            (eFull (eT.toEquiv.symm (eT.toEquiv v))) ↔ _
          rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
          exact eFull.map_rel_iff }
    refine ⟨eT.isTree_iff.mp (ticTree_isTree hn _ _),
      (isCaterpillar_iso eH).mp (isLeggedCaterpillar_iff.mp hH_leg).1, π, ?_⟩
    rw [← graphCost_congr_iso eT eC (fun _ ↦ rfl)]
    exact le_of_eq hL_cost

/-! ### Polynomial-time computability of the reductions -/

private theorem poly_sigma_u {α : Type} {enc : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) :
    ComputableInPolyTime (fun x ↦ sigma (f x)) enc encUnary := by
  have hfun : (fun x ↦ sigma (f x)) = fun x ↦ ((f x - 1) / 2) * ((f x - 2) / 2) := by
    funext x; exact sigma_eq (f x)
  rw [hfun]
  exact unary_mul' (unary_div' (unary_sub' hf (const 1)) (const 2))
    (unary_div' (unary_sub' hf (const 2)) (const 2))

private theorem poly_ticParams_u {α : Type} {enc : α ↪ List Bool} {fn fB : α → ℕ}
    (hn : ComputableInPolyTime fn enc encUnary) (hB : ComputableInPolyTime fB enc encUnary) :
    ComputableInPolyTime (fun x ↦ ticLambda (fn x)) enc encUnary ∧
    ComputableInPolyTime (fun x ↦ ticK0 (fn x) (fB x)) enc encUnary ∧
    ComputableInPolyTime (fun x ↦ ticK1 (fn x) (fB x)) enc encUnary ∧
    ComputableInPolyTime (fun x ↦ ticK2 (fn x) (fB x)) enc encUnary ∧
    ComputableInPolyTime (fun x ↦ ticDelta (fn x) (fB x)) enc encUnary ∧
    ComputableInPolyTime (fun x ↦ ticStride (fn x) (fB x)) enc encUnary ∧
    ComputableInPolyTime (fun x ↦ ticTargetW (fn x) (fB x)) enc encUnary := by
  have hlam : ComputableInPolyTime (fun x ↦ ticLambda (fn x)) enc encUnary := by
    have hfun : (fun x ↦ ticLambda (fn x)) = fun x ↦ 3 * (sigma (fn x) + fn x - 1) := by
      funext x; exact ticLambda_eq (fn x)
    rw [hfun]
    exact unary_mul' (const 3) (unary_sub' (unary_add' (poly_sigma_u hn) hn) (const 1))
  have hk0 : ComputableInPolyTime (fun x ↦ ticK0 (fn x) (fB x)) enc encUnary := by
    have hfun : (fun x ↦ ticK0 (fn x) (fB x)) = fun x ↦ fn x * fB x := by
      funext x; exact ticK0_eq _ _
    rw [hfun]; exact unary_mul' hn hB
  have h3n := unary_mul' (const 3) hn
  have hk0m := unary_sub' hk0 h3n
  have hk1 : ComputableInPolyTime (fun x ↦ ticK1 (fn x) (fB x)) enc encUnary := by
    have hfun : (fun x ↦ ticK1 (fn x) (fB x)) =
        fun x ↦ 2 * ((ticK0 (fn x) (fB x) - 3 * fn x) + ticLambda (fn x) + 1) + 1 := by
      funext x; exact ticK1_eq _ _
    rw [hfun]
    exact unary_add' (unary_mul' (const 2) (unary_add' (unary_add' hk0m hlam) (const 1))) (const 1)
  have hsig_nk1 := poly_sigma_u (unary_add' hn hk1)
  have hk2 : ComputableInPolyTime (fun x ↦ ticK2 (fn x) (fB x)) enc encUnary := by
    have hfun : (fun x ↦ ticK2 (fn x) (fB x)) =
        fun x ↦ (ticK0 (fn x) (fB x) - 3 * fn x) + sigma (fn x + ticK1 (fn x) (fB x)) +
          ticLambda (fn x) + fB x + 1 := by
      funext x; exact ticK2_eq _ _
    rw [hfun]
    exact unary_add' (unary_add' (unary_add' (unary_add' hk0m hsig_nk1) hlam) hB) (const 1)
  have hD : ComputableInPolyTime (fun x ↦ ticDelta (fn x) (fB x)) enc encUnary := by
    have hfun : (fun x ↦ ticDelta (fn x) (fB x)) = fun x ↦ ticK2 (fn x) (fB x) + fB x := by
      funext x; exact ticDelta_eq _ _
    rw [hfun]; exact unary_add' hk2 hB
  have hS : ComputableInPolyTime (fun x ↦ ticStride (fn x) (fB x)) enc encUnary := by
    have hfun : (fun x ↦ ticStride (fn x) (fB x)) = fun x ↦ ticK2 (fn x) (fB x) + fB x + 1 := by
      funext x; exact ticStride_eq _ _
    rw [hfun]; exact unary_add' (unary_add' hk2 hB) (const 1)
  have hV : ComputableInPolyTime (fun x ↦ ticNumVerts (fn x) (fB x)) enc encUnary := by
    have hfun : (fun x ↦ ticNumVerts (fn x) (fB x)) = fun x ↦
        ticK0 (fn x) (fB x) + fn x * (ticK2 (fn x) (fB x) + 1) +
        ticK1 (fn x) (fB x) * (ticK2 (fn x) (fB x) + fB x - 3 * fn x) := by
      funext x; exact ticNumVerts_eq _ _
    rw [hfun]
    exact unary_add'
      (unary_add' hk0 (unary_mul' hn (unary_add' hk2 (const 1))))
      (unary_mul' hk1 (unary_sub' (unary_add' hk2 hB) h3n))
  have hE : ComputableInPolyTime (fun x ↦ ticNumEdges (fn x) (fB x)) enc encUnary := by
    have hfun : (fun x ↦ ticNumEdges (fn x) (fB x)) = fun x ↦ ticNumVerts (fn x) (fB x) - 1 := by
      funext x; exact ticNumEdges_eq _ _
    rw [hfun]; exact unary_sub' hV (const 1)
  have hW : ComputableInPolyTime (fun x ↦ ticTargetW (fn x) (fB x)) enc encUnary := by
    have hfun : (fun x ↦ ticTargetW (fn x) (fB x)) = fun x ↦
        ticNumEdges (fn x) (fB x) + sigma (fn x + ticK1 (fn x) (fB x)) +
        ticLambda (fn x) + (ticK0 (fn x) (fB x) - 3 * fn x) := by
      funext x; exact ticTargetW_eq _ _
    rw [hfun]
    exact unary_add' (unary_add' (unary_add' hE hsig_nk1) hlam) hk0m
  exact ⟨hlam, hk0, hk1, hk2, hD, hS, hW⟩

private theorem poly_isValid3P :
    ComputableInPolyTime isValid3P encUnaryThreePartition encBool := by
  have hitems : ComputableInPolyTime (fun x : ThreePartitionInstance ↦ x.items)
      encUnaryThreePartition (encList encUnary) := encUnaryThreePartition_items_polyTime id'
  have hbound : ComputableInPolyTime (fun x : ThreePartitionInstance ↦ x.bound)
      encUnaryThreePartition encUnary := encUnaryThreePartition_bound_polyTime id'
  have hlen : ComputableInPolyTime (fun x : ThreePartitionInstance ↦ x.items.length)
      encUnaryThreePartition encUnary := (length_list encUnary).comp hitems
  have hmod : ComputableInPolyTime (fun x : ThreePartitionInstance ↦ x.items.length % 3 == 0)
      encUnaryThreePartition encBool := unary_beq (unary_mod' hlen (const 3)) (const 0)
  have hall : ComputableInPolyTime
      (fun x : ThreePartitionInstance ↦
        x.items.all fun a ↦ decide (x.bound < 4 * a) && decide (2 * a < x.bound))
      encUnaryThreePartition encBool := by
    let encP := encPair encUnary encUnary
    have hpB : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.1) encP encNat :=
      unary_to_binary.comp (fst encUnary encUnary)
    have hpa : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.2) encP encNat :=
      unary_to_binary.comp (snd encUnary encUnary)
    have h4a : ComputableInPolyTime (fun p : ℕ × ℕ ↦ 4 * p.2) encP encNat :=
      binary_mul.comp ((const 4).prod hpa)
    have h2a : ComputableInPolyTime (fun p : ℕ × ℕ ↦ 2 * p.2) encP encNat :=
      binary_mul.comp ((const 2).prod hpa)
    have hpred : ComputableInPolyTime
        (fun p : ℕ × ℕ ↦ decide (p.1 < 4 * p.2) && decide (2 * p.2 < p.1)) encP encBool :=
      bool_and.comp ((binary_lt' hpB h4a).prod (binary_lt' h2a hpB))
    exact allWith hpred hbound hitems
  have hitemsB : ComputableInPolyTime (fun x : ThreePartitionInstance ↦ x.items)
      encUnaryThreePartition (encList encNat) := by
    have hfun : (fun x : ThreePartitionInstance ↦ x.items) =
        fun x ↦ x.items.map id := by funext x; simp
    rw [hfun]
    exact mapWith (unary_to_binary.comp (snd encUnary encUnary)) (const 0) hitems
  have hsumB : ComputableInPolyTime (fun x : ThreePartitionInstance ↦ x.items.sum)
      encUnaryThreePartition encNat := binary_sum.comp hitemsB
  have hrhsB : ComputableInPolyTime
      (fun x : ThreePartitionInstance ↦ (x.items.length / 3) * x.bound)
      encUnaryThreePartition encNat :=
    unary_to_binary.comp (unary_mul' (unary_div' hlen (const 3)) hbound)
  have hsumEq : ComputableInPolyTime
      (fun x : ThreePartitionInstance ↦ x.items.sum == (x.items.length / 3) * x.bound)
      encUnaryThreePartition encBool := ComputableInPolyTime.beq hsumB hrhsB
  unfold isValid3P
  exact bool_and.comp ((bool_and.comp (hmod.prod hall)).prod hsumEq)

private theorem poly_ticBase_u :
    ComputableInPolyTime (fun x : ThreePartitionInstance ↦ x.items.length / 3)
      encUnaryThreePartition encUnary ∧
    ComputableInPolyTime (fun x : ThreePartitionInstance ↦ ticScale (x.items.length / 3))
      encUnaryThreePartition encUnary ∧
    ComputableInPolyTime
      (fun x : ThreePartitionInstance ↦ ticScale (x.items.length / 3) * x.bound)
      encUnaryThreePartition encUnary := by
  have hitems := encUnaryThreePartition_items_polyTime id'
  have hbound := encUnaryThreePartition_bound_polyTime id'
  have hn : ComputableInPolyTime (fun x : ThreePartitionInstance ↦ x.items.length / 3)
      encUnaryThreePartition encUnary :=
    unary_div' ((length_list encUnary).comp hitems) (const 3)
  have hlam0 := (poly_ticParams_u hn hbound).1
  have hM : ComputableInPolyTime (fun x : ThreePartitionInstance ↦ ticScale (x.items.length / 3))
      encUnaryThreePartition encUnary := by
    have hfun : (fun x : ThreePartitionInstance ↦ ticScale (x.items.length / 3)) =
        fun x ↦ 4 * (ticLambda (x.items.length / 3) + 3 * (x.items.length / 3) + 5) := by
      funext x; exact ticScale_eq _
    rw [hfun]
    exact unary_mul' (const 4)
      (unary_add' (unary_add' hlam0 (unary_mul' (const 3) hn)) (const 5))
  exact ⟨hn, hM, unary_mul' hM hbound⟩

private theorem poly_ticTreeGraph_main :
    ComputableInPolyTime
      (fun x : ThreePartitionInstance ↦
        let n := x.items.length / 3
        let M := ticScale n
        let B' := M * x.bound
        let aList' := x.items.map (M * ·)
        ticTreeGraph n B' aList')
      encUnaryThreePartition encGraph := by
  have hitems := encUnaryThreePartition_items_polyTime id'
  obtain ⟨hn, hM, hB'⟩ := poly_ticBase_u
  have haList' : ComputableInPolyTime
      (fun x : ThreePartitionInstance ↦ x.items.map (ticScale (x.items.length / 3) * ·))
      encUnaryThreePartition (encList encUnary) :=
    mapWith (unary_mul' (fst encUnary encUnary) (snd encUnary encUnary)) hM hitems
  obtain ⟨_, _, hk1, hk2, _, hS, _⟩ := poly_ticParams_u hn hB'
  have hk2s := unary_sub' (unary_sub' (unary_add' hk2 hB') (unary_mul' (const 3) hn)) (const 1)
  have hvBeta : ComputableInPolyTime
      (fun x : ThreePartitionInstance ↦ (List.range (x.items.length / 3)).map (6 * ·))
      encUnaryThreePartition (encList encNat) :=
    mapWith (unary_to_binary.comp (unary_mul' (const 6) (snd encUnary encUnary)))
      (const 0) (unary_range' hn)
  have hvBetaStar : ComputableInPolyTime
      (fun x : ThreePartitionInstance ↦
        (List.range (ticK1 (x.items.length / 3) (ticScale (x.items.length / 3) * x.bound))).map
          fun k ↦ 1 + 6 * k)
      encUnaryThreePartition (encList encNat) :=
    mapWith
      (unary_to_binary.comp (unary_add' (const 1) (unary_mul' (const 6) (snd encUnary encUnary))))
      (const 0) (unary_range' hk1)
  have hvAlpha : ComputableInPolyTime
      (fun x : ThreePartitionInstance ↦
        (List.range (3 * (x.items.length / 3))).map fun i ↦ 2 + 6 * i)
      encUnaryThreePartition (encList encNat) :=
    mapWith
      (unary_to_binary.comp (unary_add' (const 2) (unary_mul' (const 6) (snd encUnary encUnary))))
      (const 0) (unary_range' (unary_mul' (const 3) hn))
  -- Generic stride-block builders for `List.flatMap` vertices and edges
  have hflatVert : ∀ (c : ℕ) {fOuter fInner : ThreePartitionInstance → ℕ},
      ComputableInPolyTime fOuter encUnaryThreePartition encUnary →
      ComputableInPolyTime fInner encUnaryThreePartition encUnary →
      ComputableInPolyTime
        (fun x : ThreePartitionInstance ↦
          let S := ticStride (x.items.length / 3) (ticScale (x.items.length / 3) * x.bound)
          (List.range (fOuter x)).flatMap fun j ↦
            (List.range (fInner x)).map fun r ↦ c + 6 * (j * S + r))
        encUnaryThreePartition (encList encNat) := by
    intro c fOuter fInner hOut hIn
    let encCtx := encPair encUnary encUnary
    let encQ := encPair encCtx encUnary
    let encR := encPair (encPair encUnary encUnary) encUnary
    have hqS : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ q.1.1) encQ encUnary :=
      (fst encUnary encUnary).comp (fst encCtx encUnary)
    have hqIn : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ q.1.2) encQ encUnary :=
      (snd encUnary encUnary).comp (fst encCtx encUnary)
    have hqj : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ q.2) encQ encUnary :=
      snd encCtx encUnary
    have hrj : ComputableInPolyTime (fun t : (ℕ × ℕ) × ℕ ↦ t.1.1) encR encUnary :=
      (fst encUnary encUnary).comp (fst (encPair encUnary encUnary) encUnary)
    have hrS : ComputableInPolyTime (fun t : (ℕ × ℕ) × ℕ ↦ t.1.2) encR encUnary :=
      (snd encUnary encUnary).comp (fst (encPair encUnary encUnary) encUnary)
    have hrr : ComputableInPolyTime (fun t : (ℕ × ℕ) × ℕ ↦ t.2) encR encUnary :=
      snd (encPair encUnary encUnary) encUnary
    have hstep : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × ℕ ↦ (List.range q.1.2).map fun r ↦ c + 6 * (q.2 * q.1.1 + r))
        encQ (encList encNat) :=
      mapWith
        (unary_to_binary.comp
          (unary_add' (const c) (unary_mul' (const 6) (unary_add' (unary_mul' hrj hrS) hrr))))
        (hqj.prod hqS) (unary_range' hqIn)
    exact flatMapWith hstep (hS.prod hIn) (unary_range' hOut)
  have hvBetaLeaf := hflatVert 3 hn hk2
  have hvBetaStarLeaf := hflatVert 4 hk1 hk2s
  have hvAlphaLeaf : ComputableInPolyTime
      (fun x : ThreePartitionInstance ↦
        let S := ticStride (x.items.length / 3) (ticScale (x.items.length / 3) * x.bound)
        (x.items.map (ticScale (x.items.length / 3) * ·)).zipIdx.flatMap fun p ↦
          (List.range (p.1 - 1)).map fun r ↦ 5 + 6 * (p.2 * S + r))
      encUnaryThreePartition (encList encNat) := by
    let encQ := encPair encUnary (encPair encUnary encUnary)
    let encR := encPair (encPair encUnary encUnary) encUnary
    have hqS : ComputableInPolyTime (fun q : ℕ × (ℕ × ℕ) ↦ q.1) encQ encUnary :=
      fst encUnary (encPair encUnary encUnary)
    have hqp1 : ComputableInPolyTime (fun q : ℕ × (ℕ × ℕ) ↦ q.2.1) encQ encUnary :=
      (fst encUnary encUnary).comp (snd encUnary (encPair encUnary encUnary))
    have hqp2 : ComputableInPolyTime (fun q : ℕ × (ℕ × ℕ) ↦ q.2.2) encQ encUnary :=
      (snd encUnary encUnary).comp (snd encUnary (encPair encUnary encUnary))
    have hrp : ComputableInPolyTime (fun t : (ℕ × ℕ) × ℕ ↦ t.1.1) encR encUnary :=
      (fst encUnary encUnary).comp (fst (encPair encUnary encUnary) encUnary)
    have hrS : ComputableInPolyTime (fun t : (ℕ × ℕ) × ℕ ↦ t.1.2) encR encUnary :=
      (snd encUnary encUnary).comp (fst (encPair encUnary encUnary) encUnary)
    have hrr : ComputableInPolyTime (fun t : (ℕ × ℕ) × ℕ ↦ t.2) encR encUnary :=
      snd (encPair encUnary encUnary) encUnary
    have hstep : ComputableInPolyTime
        (fun q : ℕ × (ℕ × ℕ) ↦ (List.range (q.2.1 - 1)).map fun r ↦ 5 + 6 * (q.2.2 * q.1 + r))
        encQ (encList encNat) :=
      mapWith
        (unary_to_binary.comp
          (unary_add' (const 5) (unary_mul' (const 6) (unary_add' (unary_mul' hrp hrS) hrr))))
        (hqp2.prod hqS) (unary_range' (unary_sub' hqp1 (const 1)))
    exact flatMapWith hstep hS ((zipIdx encUnary).comp haList')
  have hAppV : ∀ {f g : ThreePartitionInstance → List ℕ},
      ComputableInPolyTime f encUnaryThreePartition (encList encNat) →
      ComputableInPolyTime g encUnaryThreePartition (encList encNat) →
      ComputableInPolyTime (fun x ↦ f x ++ g x) encUnaryThreePartition (encList encNat) :=
    fun hf hg ↦ (listAppend encNat).comp (hf.prod hg)
  have hVerts := hAppV (hAppV (hAppV (hAppV (hAppV hvBeta hvBetaStar) hvAlpha) hvBetaLeaf)
    hvBetaStarLeaf) hvAlphaLeaf
  -- Edges
  have heBeta : ComputableInPolyTime
      (fun x : ThreePartitionInstance ↦
        (List.range (x.items.length / 3 - 1)).map fun j ↦ (0, 6 * (j + 1)))
      encUnaryThreePartition (encList (encPair encNat encNat)) :=
    mapWith
      ((const (0 : ℕ)).prod
        (unary_to_binary.comp
          (unary_mul' (const 6) (unary_add' (snd encUnary encUnary) (const 1)))))
      (const 0) (unary_range' (unary_sub' hn (const 1)))
  have heBetaStar : ComputableInPolyTime
      (fun x : ThreePartitionInstance ↦
        (List.range (ticK1 (x.items.length / 3) (ticScale (x.items.length / 3) * x.bound))).map
          fun k ↦ (0, 1 + 6 * k))
      encUnaryThreePartition (encList (encPair encNat encNat)) :=
    mapWith
      ((const (0 : ℕ)).prod
        (unary_to_binary.comp
          (unary_add' (const 1) (unary_mul' (const 6) (snd encUnary encUnary)))))
      (const 0) (unary_range' hk1)
  have heAlpha : ComputableInPolyTime
      (fun x : ThreePartitionInstance ↦
        (List.range (3 * (x.items.length / 3))).map fun i ↦ (0, 2 + 6 * i))
      encUnaryThreePartition (encList (encPair encNat encNat)) :=
    mapWith
      ((const (0 : ℕ)).prod
        (unary_to_binary.comp
          (unary_add' (const 2) (unary_mul' (const 6) (snd encUnary encUnary)))))
      (const 0) (unary_range' (unary_mul' (const 3) hn))
  have hflatEdge : ∀ (c1 c2 : ℕ) {fOuter fInner : ThreePartitionInstance → ℕ},
      ComputableInPolyTime fOuter encUnaryThreePartition encUnary →
      ComputableInPolyTime fInner encUnaryThreePartition encUnary →
      ComputableInPolyTime
        (fun x : ThreePartitionInstance ↦
          let S := ticStride (x.items.length / 3) (ticScale (x.items.length / 3) * x.bound)
          (List.range (fOuter x)).flatMap fun j ↦
            (List.range (fInner x)).map fun r ↦ (c1 + 6 * j, c2 + 6 * (j * S + r)))
        encUnaryThreePartition (encList (encPair encNat encNat)) := by
    intro c1 c2 fOuter fInner hOut hIn
    let encCtx := encPair encUnary encUnary
    let encQ := encPair encCtx encUnary
    let encR := encPair (encPair encUnary encUnary) encUnary
    have hqS : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ q.1.1) encQ encUnary :=
      (fst encUnary encUnary).comp (fst encCtx encUnary)
    have hqIn : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ q.1.2) encQ encUnary :=
      (snd encUnary encUnary).comp (fst encCtx encUnary)
    have hqj : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ q.2) encQ encUnary :=
      snd encCtx encUnary
    have hrj : ComputableInPolyTime (fun t : (ℕ × ℕ) × ℕ ↦ t.1.1) encR encUnary :=
      (fst encUnary encUnary).comp (fst (encPair encUnary encUnary) encUnary)
    have hrS : ComputableInPolyTime (fun t : (ℕ × ℕ) × ℕ ↦ t.1.2) encR encUnary :=
      (snd encUnary encUnary).comp (fst (encPair encUnary encUnary) encUnary)
    have hrr : ComputableInPolyTime (fun t : (ℕ × ℕ) × ℕ ↦ t.2) encR encUnary :=
      snd (encPair encUnary encUnary) encUnary
    have hstep : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × ℕ ↦
          (List.range q.1.2).map fun r ↦ (c1 + 6 * q.2, c2 + 6 * (q.2 * q.1.1 + r)))
        encQ (encList (encPair encNat encNat)) :=
      mapWith
        ((unary_to_binary.comp (unary_add' (const c1) (unary_mul' (const 6) hrj))).prod
          (unary_to_binary.comp
            (unary_add' (const c2) (unary_mul' (const 6) (unary_add' (unary_mul' hrj hrS) hrr)))))
        (hqj.prod hqS) (unary_range' hqIn)
    exact flatMapWith hstep (hS.prod hIn) (unary_range' hOut)
  have heBetaLeaf : ComputableInPolyTime
      (fun x : ThreePartitionInstance ↦
        let S := ticStride (x.items.length / 3) (ticScale (x.items.length / 3) * x.bound)
        (List.range (x.items.length / 3)).flatMap fun j ↦
          (List.range (ticK2 (x.items.length / 3) (ticScale (x.items.length / 3) * x.bound))).map
            fun r ↦ (6 * j, 3 + 6 * (j * S + r)))
      encUnaryThreePartition (encList (encPair encNat encNat)) := by
    simpa only [zero_add] using hflatEdge 0 3 hn hk2
  have heBetaStarLeaf := hflatEdge 1 4 hk1 hk2s
  have heAlphaLeaf : ComputableInPolyTime
      (fun x : ThreePartitionInstance ↦
        let S := ticStride (x.items.length / 3) (ticScale (x.items.length / 3) * x.bound)
        (x.items.map (ticScale (x.items.length / 3) * ·)).zipIdx.flatMap fun p ↦
          (List.range (p.1 - 1)).map fun r ↦ (2 + 6 * p.2, 5 + 6 * (p.2 * S + r)))
      encUnaryThreePartition (encList (encPair encNat encNat)) := by
    let encQ := encPair encUnary (encPair encUnary encUnary)
    let encR := encPair (encPair encUnary encUnary) encUnary
    have hqS : ComputableInPolyTime (fun q : ℕ × (ℕ × ℕ) ↦ q.1) encQ encUnary :=
      fst encUnary (encPair encUnary encUnary)
    have hqp1 : ComputableInPolyTime (fun q : ℕ × (ℕ × ℕ) ↦ q.2.1) encQ encUnary :=
      (fst encUnary encUnary).comp (snd encUnary (encPair encUnary encUnary))
    have hqp2 : ComputableInPolyTime (fun q : ℕ × (ℕ × ℕ) ↦ q.2.2) encQ encUnary :=
      (snd encUnary encUnary).comp (snd encUnary (encPair encUnary encUnary))
    have hrp : ComputableInPolyTime (fun t : (ℕ × ℕ) × ℕ ↦ t.1.1) encR encUnary :=
      (fst encUnary encUnary).comp (fst (encPair encUnary encUnary) encUnary)
    have hrS : ComputableInPolyTime (fun t : (ℕ × ℕ) × ℕ ↦ t.1.2) encR encUnary :=
      (snd encUnary encUnary).comp (fst (encPair encUnary encUnary) encUnary)
    have hrr : ComputableInPolyTime (fun t : (ℕ × ℕ) × ℕ ↦ t.2) encR encUnary :=
      snd (encPair encUnary encUnary) encUnary
    have hstep : ComputableInPolyTime
        (fun q : ℕ × (ℕ × ℕ) ↦
          (List.range (q.2.1 - 1)).map fun r ↦ (2 + 6 * q.2.2, 5 + 6 * (q.2.2 * q.1 + r)))
        encQ (encList (encPair encNat encNat)) :=
      mapWith
        ((unary_to_binary.comp (unary_add' (const 2) (unary_mul' (const 6) hrp))).prod
          (unary_to_binary.comp
            (unary_add' (const 5) (unary_mul' (const 6) (unary_add' (unary_mul' hrp hrS) hrr)))))
        (hqp2.prod hqS) (unary_range' (unary_sub' hqp1 (const 1)))
    exact flatMapWith hstep hS ((zipIdx encUnary).comp haList')
  have hAppE : ∀ {f g : ThreePartitionInstance → List (ℕ × ℕ)},
      ComputableInPolyTime f encUnaryThreePartition (encList (encPair encNat encNat)) →
      ComputableInPolyTime g encUnaryThreePartition (encList (encPair encNat encNat)) →
      ComputableInPolyTime (fun x ↦ f x ++ g x)
        encUnaryThreePartition (encList (encPair encNat encNat)) :=
    fun hf hg ↦ (listAppend (encPair encNat encNat)).comp (hf.prod hg)
  have hEdges := hAppE (hAppE (hAppE (hAppE (hAppE heBeta heBetaStar) heAlpha) heBetaLeaf)
    heBetaStarLeaf) heAlphaLeaf
  exact encGraph_mk_polyTime hVerts hEdges

private theorem poly_ticHost_legVerts_inner :
    ComputableInPolyTime
      (fun t : (ℕ × ℕ) × ℕ ↦ 1 + 2 * (t.1.1 * t.1.2 + t.2))
      (encPair (encPair encUnary encUnary) encUnary) encNat := by
  have hrp : ComputableInPolyTime (fun t : (ℕ × ℕ) × ℕ ↦ t.1.1)
      (encPair (encPair encUnary encUnary) encUnary) encUnary :=
    (fst encUnary encUnary).comp (fst (encPair encUnary encUnary) encUnary)
  have hrS : ComputableInPolyTime (fun t : (ℕ × ℕ) × ℕ ↦ t.1.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary :=
    (snd encUnary encUnary).comp (fst (encPair encUnary encUnary) encUnary)
  have hrr : ComputableInPolyTime (fun t : (ℕ × ℕ) × ℕ ↦ t.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary :=
    snd (encPair encUnary encUnary) encUnary
  exact unary_to_binary.comp
    (unary_add' (const 1) (unary_mul' (const 2) (unary_add' (unary_mul' hrp hrS) hrr)))

private theorem poly_ticHost_legEdges_inner :
    ComputableInPolyTime
      (fun t : (ℕ × ℕ) × ℕ ↦ (2 * t.1.1, 1 + 2 * (t.1.1 * t.1.2 + t.2)))
      (encPair (encPair encUnary encUnary) encUnary) (encPair encNat encNat) := by
  have hrp : ComputableInPolyTime (fun t : (ℕ × ℕ) × ℕ ↦ t.1.1)
      (encPair (encPair encUnary encUnary) encUnary) encUnary :=
    (fst encUnary encUnary).comp (fst (encPair encUnary encUnary) encUnary)
  exact (unary_to_binary.comp (unary_mul' (const 2) hrp)).prod poly_ticHost_legVerts_inner

private theorem poly_ticHost_legEdges_step :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦
        (List.range q.1.2).map fun r ↦
          (2 * (q.1.1.1 + q.2), 1 + 2 * ((q.1.1.1 + q.2) * q.1.1.2 + r)))
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary)
      (encList (encPair encNat encNat)) := by
  have hqB : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ q.1.1.1)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary :=
    (fst encUnary encUnary).comp
      ((fst (encPair encUnary encUnary) encUnary).comp
        (fst (encPair (encPair encUnary encUnary) encUnary) encUnary))
  have hqS : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ q.1.1.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary :=
    (snd encUnary encUnary).comp
      ((fst (encPair encUnary encUnary) encUnary).comp
        (fst (encPair (encPair encUnary encUnary) encUnary) encUnary))
  have hqIn : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ q.1.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary :=
    (snd (encPair encUnary encUnary) encUnary).comp
      (fst (encPair (encPair encUnary encUnary) encUnary) encUnary)
  have hqq : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ q.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary :=
    snd (encPair (encPair encUnary encUnary) encUnary) encUnary
  exact mapWith poly_ticHost_legEdges_inner ((unary_add' hqB hqq).prod hqS) (unary_range' hqIn)

private theorem poly_ticHost_legEdges {fBase fS fOuter fInner : ThreePartitionInstance → ℕ}
    (hBase : ComputableInPolyTime fBase encUnaryThreePartition encUnary)
    (hS : ComputableInPolyTime fS encUnaryThreePartition encUnary)
    (hOut : ComputableInPolyTime fOuter encUnaryThreePartition encUnary)
    (hIn : ComputableInPolyTime fInner encUnaryThreePartition encUnary) :
    ComputableInPolyTime
      (fun x : ThreePartitionInstance ↦
        (List.range (fOuter x)).flatMap fun q ↦
          (List.range (fInner x)).map fun r ↦
            (2 * (fBase x + q), 1 + 2 * ((fBase x + q) * fS x + r)))
      encUnaryThreePartition (encList (encPair encNat encNat)) :=
  flatMapWith poly_ticHost_legEdges_step ((hBase.prod hS).prod hIn) (unary_range' hOut)

private theorem poly_ticHost_legVerts {fBase fS fOuter fInner : ThreePartitionInstance → ℕ}
    (hBase : ComputableInPolyTime fBase encUnaryThreePartition encUnary)
    (hS : ComputableInPolyTime fS encUnaryThreePartition encUnary)
    (hOut : ComputableInPolyTime fOuter encUnaryThreePartition encUnary)
    (hIn : ComputableInPolyTime fInner encUnaryThreePartition encUnary) :
    ComputableInPolyTime
      (fun x : ThreePartitionInstance ↦
        (List.range (fOuter x)).flatMap fun q ↦
          (List.range (fInner x)).map fun r ↦ 1 + 2 * ((fBase x + q) * fS x + r))
      encUnaryThreePartition (encList encNat) := by
  have h := mapWith ((snd encNat encNat).comp (snd encUnary (encPair encNat encNat)))
    (const 0) (poly_ticHost_legEdges hBase hS hOut hIn)
  convert h using 1
  funext x
  simp [List.map_flatMap, List.map_map, Function.comp_def]

private theorem poly_ticHostGraph_verts :
    ComputableInPolyTime
      (fun x : ThreePartitionInstance ↦
        let n := x.items.length / 3
        let B' := ticScale n * x.bound
        (ticHostGraph n B').vertices)
      encUnaryThreePartition (encList encNat) := by
  obtain ⟨hn, _, hB'⟩ := poly_ticBase_u
  obtain ⟨_, _, hk1, hk2, hD, hS, _⟩ := poly_ticParams_u hn hB'
  have hhalf := unary_div' hk1 (const 2)
  have hk2s := unary_sub' (unary_sub' (unary_add' hk2 hB') (unary_mul' (const 3) hn)) (const 1)
  have hvSpine : ComputableInPolyTime
      (fun x : ThreePartitionInstance ↦
        (List.range (x.items.length / 3 +
          ticK1 (x.items.length / 3) (ticScale (x.items.length / 3) * x.bound))).map (2 * ·))
      encUnaryThreePartition (encList encNat) :=
    mapWith (unary_to_binary.comp (unary_mul' (const 2) (snd encUnary encUnary)))
      (const 0) (unary_range' (unary_add' hn hk1))
  have hvLeft : ComputableInPolyTime
      (fun x : ThreePartitionInstance ↦
        let n := x.items.length / 3
        let B' := ticScale n * x.bound
        (List.range (ticK1 n B' / 2)).flatMap fun p ↦
          (List.range (ticK2 n B' + B' - 3 * n - 1)).map fun r ↦ 1 + 2 * (p * ticStride n B' + r))
      encUnaryThreePartition (encList encNat) := by
    have h := poly_ticHost_legVerts (const 0) hS hhalf hk2s
    convert h using 1; funext x; simp only [zero_add]
  have hvMid := poly_ticHost_legVerts hhalf hS hn hD
  have hvRight := poly_ticHost_legVerts (unary_add' hhalf hn) hS (unary_sub' hk1 hhalf) hk2s
  have hAppV : ∀ {f g : ThreePartitionInstance → List ℕ},
      ComputableInPolyTime f encUnaryThreePartition (encList encNat) →
      ComputableInPolyTime g encUnaryThreePartition (encList encNat) →
      ComputableInPolyTime (fun x ↦ f x ++ g x) encUnaryThreePartition (encList encNat) :=
    fun hf hg ↦ (listAppend encNat).comp (hf.prod hg)
  exact hAppV (hAppV (hAppV hvSpine hvLeft) hvMid) hvRight

private theorem poly_ticHostGraph_edges :
    ComputableInPolyTime
      (fun x : ThreePartitionInstance ↦
        let n := x.items.length / 3
        let B' := ticScale n * x.bound
        (ticHostGraph n B').edges)
      encUnaryThreePartition (encList (encPair encNat encNat)) := by
  obtain ⟨hn, _, hB'⟩ := poly_ticBase_u
  obtain ⟨_, _, hk1, hk2, hD, hS, _⟩ := poly_ticParams_u hn hB'
  have hhalf := unary_div' hk1 (const 2)
  have hk2s := unary_sub' (unary_sub' (unary_add' hk2 hB') (unary_mul' (const 3) hn)) (const 1)
  have heSpine : ComputableInPolyTime
      (fun x : ThreePartitionInstance ↦
        (List.range (x.items.length / 3 +
          ticK1 (x.items.length / 3) (ticScale (x.items.length / 3) * x.bound) - 1)).map
            fun p ↦ (2 * p, 2 * (p + 1)))
      encUnaryThreePartition (encList (encPair encNat encNat)) :=
    mapWith
      ((unary_to_binary.comp (unary_mul' (const 2) (snd encUnary encUnary))).prod
        (unary_to_binary.comp
          (unary_mul' (const 2) (unary_add' (snd encUnary encUnary) (const 1)))))
      (const 0) (unary_range' (unary_sub' (unary_add' hn hk1) (const 1)))
  have heLeft : ComputableInPolyTime
      (fun x : ThreePartitionInstance ↦
        let n := x.items.length / 3
        let B' := ticScale n * x.bound
        (List.range (ticK1 n B' / 2)).flatMap fun p ↦
          (List.range (ticK2 n B' + B' - 3 * n - 1)).map fun r ↦
            (2 * p, 1 + 2 * (p * ticStride n B' + r)))
      encUnaryThreePartition (encList (encPair encNat encNat)) := by
    have h := poly_ticHost_legEdges (const 0) hS hhalf hk2s
    convert h using 1; funext x; simp only [zero_add]
  have heMid := poly_ticHost_legEdges hhalf hS hn hD
  have heRight := poly_ticHost_legEdges (unary_add' hhalf hn) hS (unary_sub' hk1 hhalf) hk2s
  have hAppE : ∀ {f g : ThreePartitionInstance → List (ℕ × ℕ)},
      ComputableInPolyTime f encUnaryThreePartition (encList (encPair encNat encNat)) →
      ComputableInPolyTime g encUnaryThreePartition (encList (encPair encNat encNat)) →
      ComputableInPolyTime (fun x ↦ f x ++ g x)
        encUnaryThreePartition (encList (encPair encNat encNat)) :=
    fun hf hg ↦ (listAppend (encPair encNat encNat)).comp (hf.prod hg)
  exact hAppE (hAppE (hAppE heSpine heLeft) heMid) heRight

private theorem poly_ticHostGraph_main :
    ComputableInPolyTime
      (fun x : ThreePartitionInstance ↦
        let n := x.items.length / 3
        let B' := ticScale n * x.bound
        ticHostGraph n B')
      encUnaryThreePartition encGraph :=
  encGraph_mk_polyTime poly_ticHostGraph_verts poly_ticHostGraph_edges

/-- Polynomial-time computability of `toTiCLegged`. -/
theorem computableInPolyTime_toTiCLegged :
    ComputableInPolyTime toTiCLegged encUnaryThreePartition encGiC := by
  have hitems := encUnaryThreePartition_items_polyTime id'
  obtain ⟨hn, _, hB'⟩ := poly_ticBase_u
  obtain ⟨_, _, _, _, hD, _, hW⟩ := poly_ticParams_u hn hB'
  have hmain := encGiC_mk_polyTime poly_ticTreeGraph_main
    (unary_to_binary.comp hD) (unary_to_binary.comp hW)
  have hemp : ComputableInPolyTime (fun x : ThreePartitionInstance ↦ x.items.isEmpty)
      encUnaryThreePartition encBool := (listIsEmpty' encUnary).comp hitems
  unfold toTiCLegged
  exact ite' hemp (const (⟨fixedYesGraph, 2, 0⟩ : GiCInstance))
    (ite' poly_isValid3P hmain (const (⟨fixedNoGraph, 2, 0⟩ : GiCInstance)))

/-- Polynomial-time computability of `toTiC`. -/
theorem computableInPolyTime_toTiC :
    ComputableInPolyTime toTiC encUnaryThreePartition encGiC := by
  have hitems := encUnaryThreePartition_items_polyTime id'
  obtain ⟨hn, _, hB'⟩ := poly_ticBase_u
  obtain ⟨_, _, _, _, hD, _, hW⟩ := poly_ticParams_u hn hB'
  have hmain := encGiC_mk_polyTime poly_ticTreeGraph_main
    (unary_to_binary.comp (unary_add' hD (const 2))) (unary_to_binary.comp hW)
  have hemp : ComputableInPolyTime (fun x : ThreePartitionInstance ↦ x.items.isEmpty)
      encUnaryThreePartition encBool := (listIsEmpty' encUnary).comp hitems
  unfold toTiC
  exact ite' hemp (const (⟨fixedYesGraph, 2, 0⟩ : GiCInstance))
    (ite' poly_isValid3P hmain (const (⟨fixedNoGraph, 2, 0⟩ : GiCInstance)))

/-- Polynomial-time computability of `toTiCFixedHost`. -/
theorem computableInPolyTime_toTiCFixedHost :
    ComputableInPolyTime toTiCFixedHost encUnaryThreePartition encTiCFixedHost := by
  have hitems := encUnaryThreePartition_items_polyTime id'
  obtain ⟨hn, _, hB'⟩ := poly_ticBase_u
  obtain ⟨_, _, _, _, _, _, hW⟩ := poly_ticParams_u hn hB'
  have hmain := encTiCFixedHost_mk_polyTime poly_ticTreeGraph_main poly_ticHostGraph_main
    (unary_to_binary.comp hW)
  have hemp : ComputableInPolyTime (fun x : ThreePartitionInstance ↦ x.items.isEmpty)
      encUnaryThreePartition encBool := (listIsEmpty' encUnary).comp hitems
  unfold toTiCFixedHost
  exact ite' hemp (const (⟨fixedYesGraph, fixedYesGraph, 0⟩ : TiCFixedHostInstance))
    (ite' poly_isValid3P hmain (const (⟨fixedNoGraph, fixedNoGraph, 0⟩ : TiCFixedHostInstance)))

/-! ### Main Theorem (`thm:Tree-into-Caterpillar` + Remarks 1 and 2) -/

/-- **Theorem `thm:Tree-into-Caterpillar`** (`main.tex:1064-1071`, `Δ`-legged variant):
`TiCLegged` is NP-hard under `encGiC`, proved unconditionally under standard Lean axioms via a
polynomial-time reduction from unary 3-Partition. -/
theorem ticLegged_npHard : NPHard encGiC TiCLegged :=
  threePartition_unary_npHard.trans
    ⟨toTiCLegged, computableInPolyTime_toTiCLegged, fun x ↦ (toTiCLegged_mem_iff x).symm⟩

/-- **Theorem `thm:Tree-into-Caterpillar`** (`main.tex:1064-1071` and Remark 1,
`main.tex:1733-1740`, degree-bound variant): `TiC` is NP-hard under `encGiC`, proved
unconditionally under standard Lean axioms via a polynomial-time reduction from unary
3-Partition. -/
theorem tic_npHard : NPHard encGiC TiC :=
  threePartition_unary_npHard.trans
    ⟨toTiC, computableInPolyTime_toTiC, fun x ↦ (toTiC_mem_iff x).symm⟩

/-- **Remark 2** (`main.tex:1742-1745`, fixed-host variant): `TiCFixedHost` is NP-hard under
`encTiCFixedHost`, proved unconditionally under standard Lean axioms via a polynomial-time
reduction from unary 3-Partition. -/
theorem ticFixedHost_npHard : NPHard encTiCFixedHost TiCFixedHost :=
  threePartition_unary_npHard.trans
    ⟨toTiCFixedHost, computableInPolyTime_toTiCFixedHost,
      fun x ↦ (toTiCFixedHost_mem_iff x).symm⟩

end Papers.arxiv_2608_24510
