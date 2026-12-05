module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kohler, Adam Krzyżak, Vincent
   Molinero Römer, "Learning of deep neural network regression estimates using gradient descent
   with pruning", arXiv:2608.25743 (v1), https://arxiv.org/abs/2608.25743. Original paper
   copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25743.TargetTree

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Random Tree Probing Reader (`probeTree`) and Uniform Approximation Bounds

This module defines the sparse-subtree parameter cost (`activeParamCost`, `sparseTreeCost`), the
sequential trace-local random tree-probing reader `probeTree` on `NodeData` (skipping recursion on
zero-weight target children), proves its trace-locality, measurability, layer and cardinality
invariants, and derives the single-tree matching probability lower bounds
(`measureReal_pi_probeTree_ge`, `measureReal_pi_probeTree_root_ge_active`,
`measureReal_pi_probeTree_root_ge`) and deterministic evaluation closeness
(`probeTree_true_implies_eval_close`) used in Lemma 2 and Lemma 16
of Kohler, Krzyżak, and Molinero Römer (`arXiv:2608.25743v1`).

## Source correspondence (`neurogradprun6.tex`, `arXiv:2608.25743v1`)

- Section 5.1 (Proof of Lemma , Steps 2–3, lines 1724–1830): single-tree random
  matching without replacement and layerwise error propagation.
- Section 5.8 (Proof of Lemma , lines 4730–4790): manifold-scaled single-tree
  matching probability.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2608_25743

/-! ### Section 3b: Sparse-Subtree Active Parameter Cost -/

section ActiveParamCost

/-- Active scalar parameter cost of probing a `TargetTree`, skipping zero-weight children. -/
noncomputable def activeParamCost {d r : ℕ} : {l : ℕ} → TargetTree d r l → ℕ
  | 0, .leaf _ _ => d + 1
  | _ + 1, .node children wt _ =>
    (r + 1) + ∑ c : Fin r,
      @ite ℕ (wt c = 0) (Classical.propDecidable _) 0 (activeParamCost (children c))

@[simp]
lemma activeParamCost_leaf {d r : ℕ} (wt : Fin d → ℝ) (bt : ℝ) :
    activeParamCost (TargetTree.leaf (r := r) wt bt) = d + 1 := rfl

@[simp]
lemma activeParamCost_node {d r l : ℕ} (children : Fin r → TargetTree d r l)
    (wt : Fin r → ℝ) (bt : ℝ) :
    activeParamCost (TargetTree.node children wt bt) =
      (r + 1) + ∑ c : Fin r,
        @ite ℕ (wt c = 0) (Classical.propDecidable _) 0 (activeParamCost (children c)) := rfl

/-- The active parameter cost never exceeds the full dense tree parameter cost. -/
theorem activeParamCost_le_treeParamCost {d r : ℕ} :
    ∀ {l : ℕ} (t : TargetTree d r l), activeParamCost t ≤ treeParamCost d r l
  | 0, .leaf _ _ => le_rfl
  | l' + 1, .node children wt _ => by
    rw [activeParamCost_node, treeParamCost_succ]
    refine Nat.add_le_add_left ?_ (r + 1)
    calc ∑ c : Fin r,
          @ite ℕ (wt c = 0) (Classical.propDecidable _) 0 (activeParamCost (children c))
        ≤ ∑ _ : Fin r, treeParamCost d r l' := by
          refine Finset.sum_le_sum fun c _ ↦ ?_
          split_ifs
          · exact Nat.zero_le _
          · exact activeParamCost_le_treeParamCost (children c)
      _ = r * treeParamCost d r l' := by simp

/-- Parameter cost upper bound for a depth-`l` tree whose layer-1 nodes have at most `b₀` nonzero
fan-in weights. -/
def sparseTreeCost (d r b₀ : ℕ) : ℕ → ℕ
  | 0 => d + 1
  | 1 => (r + 1) + b₀ * (d + 1)
  | l + 2 => (r + 1) + r * sparseTreeCost d r b₀ (l + 1)

@[simp]
lemma sparseTreeCost_zero (d r b₀ : ℕ) : sparseTreeCost d r b₀ 0 = d + 1 := rfl

@[simp]
lemma sparseTreeCost_one (d r b₀ : ℕ) :
    sparseTreeCost d r b₀ 1 = (r + 1) + b₀ * (d + 1) := rfl

@[simp]
lemma sparseTreeCost_add_two (d r b₀ l : ℕ) :
    sparseTreeCost d r b₀ (l + 2) = (r + 1) + r * sparseTreeCost d r b₀ (l + 1) := rfl

private lemma activeParamCost_unrollWeightVec_succ {d L r : ℕ} (w : WeightVec d L r)
    (l' : ℕ) (hl : l' + 1 < L) (i : Fin r) :
    activeParamCost (unrollWeightVec w (l' + 1) hl i) =
      (r + 1) + ∑ c : Fin r,
        @ite ℕ (w (.hiddenW ⟨l', by omega⟩ i c) = 0) (Classical.propDecidable _) 0
          (activeParamCost (unrollWeightVec w l' (by omega) c)) := rfl

/-- When every neuron in the first hidden layer has at most `b₀` nonzero incoming weights, the
active parameter cost of its unrolled tree is bounded by `sparseTreeCost d r b₀ l`. -/
theorem activeParamCost_unrollWeightVec_le {d L r b₀ : ℕ} (hL : 2 ≤ L) (w : WeightVec d L r)
    (hsp : ∀ i : Fin r, ∃ S : Finset (Fin r), S.card ≤ b₀ ∧
      ∀ k : Fin r, k ∉ S → w (.hiddenW ⟨0, by omega⟩ i k) = 0) :
    ∀ (l : ℕ) (hl : l < L) (i : Fin r),
      activeParamCost (unrollWeightVec w l hl i) ≤ sparseTreeCost d r b₀ l
  | 0, _, _ => le_rfl
  | 1, hl, i => by
    obtain ⟨S, hScard, hSzero⟩ := hsp i
    rw [activeParamCost_unrollWeightVec_succ, sparseTreeCost_one]
    refine Nat.add_le_add_left ?_ (r + 1)
    have hzero : ∀ c ∈ (Finset.univ : Finset (Fin r)), c ∉ S →
        @ite ℕ (w (.hiddenW ⟨0, by omega⟩ i c) = 0) (Classical.propDecidable _) 0
          (activeParamCost (unrollWeightVec w 0 (by omega) c)) = 0 := fun c _ hcS ↦ by
      simp [hSzero c hcS]
    calc ∑ c : Fin r,
          @ite ℕ (w (.hiddenW ⟨0, by omega⟩ i c) = 0) (Classical.propDecidable _) 0
            (activeParamCost (unrollWeightVec w 0 (by omega) c))
        = ∑ c ∈ S,
            @ite ℕ (w (.hiddenW ⟨0, by omega⟩ i c) = 0) (Classical.propDecidable _) 0
              (activeParamCost (unrollWeightVec w 0 (by omega) c)) :=
          (Finset.sum_subset (Finset.subset_univ S) hzero).symm
      _ ≤ ∑ _ ∈ S, (d + 1) := by
          refine Finset.sum_le_sum fun c _ ↦ ?_
          split_ifs
          · exact Nat.zero_le _
          · exact le_rfl
      _ = S.card * (d + 1) := by simp
      _ ≤ b₀ * (d + 1) := Nat.mul_le_mul_right (d + 1) hScard
  | l' + 2, hl, i => by
    rw [activeParamCost_unrollWeightVec_succ, sparseTreeCost_add_two]
    refine Nat.add_le_add_left ?_ (r + 1)
    calc ∑ c : Fin r,
          @ite ℕ (w (.hiddenW ⟨l' + 1, by omega⟩ i c) = 0) (Classical.propDecidable _) 0
            (activeParamCost (unrollWeightVec w (l' + 1) (by omega) c))
        ≤ ∑ _ : Fin r, sparseTreeCost d r b₀ (l' + 1) := by
          refine Finset.sum_le_sum fun c _ ↦ ?_
          split_ifs
          · exact Nat.zero_le _
          · exact activeParamCost_unrollWeightVec_le hL w hsp (l' + 1) (by omega) c
      _ = r * sparseTreeCost d r b₀ (l' + 1) := by simp

private lemma sparseTreeCost_budget_aux {d M r : ℕ} (hd : 2 ≤ d) (hdM : d ≤ M)
    (hr : 4 * M ^ 2 + 1 ≤ r) :
    ∀ k : ℕ, (2 * d + 1) * sparseTreeCost d r (8 * M) (k + 1) + 4 * d ≤
      4 * (k + 2) * r ^ (k + 1) * (d + 1)
  | 0 => by
    rw [sparseTreeCost_one, pow_one]
    have hM2 : 2 ≤ M := le_trans hd hdM
    have h17 : 17 ≤ r := by nlinarith
    have h8M : 8 * M ≤ 4 * M ^ 2 := by nlinarith
    have hterm1 : (2 * d + 1) * (8 * M) ≤ 5 * r := by nlinarith
    have hterm2 : (2 * d + 1) * (8 * M) * (d + 1) ≤ 5 * r * (d + 1) :=
      Nat.mul_le_mul_right (d + 1) hterm1
    have hterm3 : (2 * d + 1) * (r + 1) + 4 * d ≤ 3 * r * (d + 1) := by nlinarith
    calc (2 * d + 1) * (r + 1 + 8 * M * (d + 1)) + 4 * d
        = ((2 * d + 1) * (r + 1) + 4 * d) + (2 * d + 1) * (8 * M) * (d + 1) := by ring
      _ ≤ 3 * r * (d + 1) + 5 * r * (d + 1) := Nat.add_le_add hterm3 hterm2
      _ = 4 * (0 + 2) * r * (d + 1) := by ring
  | k + 1 => by
    have ih := sparseTreeCost_budget_aux hd hdM hr k
    have hr1 : 1 ≤ r := by omega
    have hpow : r ≤ r ^ (k + 2) := by
      calc r = r ^ 1 := (pow_one r).symm
        _ ≤ r ^ (k + 2) := Nat.pow_le_pow_right hr1 (by omega)
    have hnode : (2 * d + 1) * (r + 1) ≤ 4 * r ^ (k + 2) * (d + 1) := by
      have h1 : (2 * d + 1) * (r + 1) ≤ 4 * r * (d + 1) := by nlinarith
      have h2 : 4 * r * (d + 1) ≤ 4 * r ^ (k + 2) * (d + 1) := by
        calc 4 * r * (d + 1) = 4 * (d + 1) * r := by ring
          _ ≤ 4 * (d + 1) * r ^ (k + 2) := Nat.mul_le_mul_left _ hpow
          _ = 4 * r ^ (k + 2) * (d + 1) := by ring
      exact h1.trans h2
    have h4d : 4 * d ≤ r * (4 * d) := by nlinarith
    have hrec : r * ((2 * d + 1) * sparseTreeCost d r (8 * M) (k + 1) + 4 * d) ≤
        4 * (k + 2) * r ^ (k + 2) * (d + 1) := by
      calc r * ((2 * d + 1) * sparseTreeCost d r (8 * M) (k + 1) + 4 * d)
          ≤ r * (4 * (k + 2) * r ^ (k + 1) * (d + 1)) := Nat.mul_le_mul_left r ih
        _ = 4 * (k + 2) * r ^ (k + 2) * (d + 1) := by rw [pow_succ]; ring
    rw [sparseTreeCost_add_two]
    calc (2 * d + 1) * (r + 1 + r * sparseTreeCost d r (8 * M) (k + 1)) + 4 * d
        = (2 * d + 1) * (r + 1) + r * ((2 * d + 1) * sparseTreeCost d r (8 * M) (k + 1)) +
            4 * d := by ring
      _ ≤ (2 * d + 1) * (r + 1) +
            r * ((2 * d + 1) * sparseTreeCost d r (8 * M) (k + 1) + 4 * d) := by
          have : r * ((2 * d + 1) * sparseTreeCost d r (8 * M) (k + 1) + 4 * d) =
              r * ((2 * d + 1) * sparseTreeCost d r (8 * M) (k + 1)) + r * (4 * d) := by ring
          omega
      _ ≤ 4 * r ^ (k + 2) * (d + 1) + 4 * (k + 2) * r ^ (k + 2) * (d + 1) :=
          Nat.add_le_add hnode hrec
      _ = 4 * (k + 1 + 2) * r ^ (k + 2) * (d + 1) := by ring

/-- Budget bound comparing `(2 * d + 1) * sparseTreeCost d r (8 * M) (L - 1) + 4 * d` against
`4 * L * r ^ (L - 1) * (d + 1)`. -/
theorem sparseTreeCost_budget_le {d M L r : ℕ} (hd : 2 ≤ d) (hdM : d ≤ M)
    (hL : 2 ≤ L) (hr : 4 * M ^ 2 + 1 ≤ r) :
    (2 * d + 1) * sparseTreeCost d r (8 * M) (L - 1) + 4 * d ≤
      4 * L * r ^ (L - 1) * (d + 1) := by
  have haux := sparseTreeCost_budget_aux hd hdM hr (L - 2)
  have h1 : L - 2 + 1 = L - 1 := by omega
  have h2 : L - 2 + 2 = L := by omega
  rw [h1, h2] at haux
  exact haux

end ActiveParamCost

/-! ### Section 4: Tree Probing Reader (`probeTree`) and Exact Bounds -/

section ProbeTree

/-- Neuron indices at layer `l` already appearing in the visited coordinate set `U`. -/
def usedAtLayer {L r_n : ℕ} (U : Finset (Fin L × Fin r_n)) (l : ℕ) : Finset (Fin r_n) :=
  (U.filter fun p ↦ p.1.val = l).image Prod.snd

lemma mem_usedAtLayer_iff {L r_n : ℕ} {U : Finset (Fin L × Fin r_n)} {l : ℕ} {j : Fin r_n} :
    j ∈ usedAtLayer U l ↔ ∃ p ∈ U, p.1.val = l ∧ p.2 = j := by
  simp only [usedAtLayer, Finset.mem_image, Finset.mem_filter]
  exact ⟨fun ⟨p, ⟨hpU, hpl⟩, hpj⟩ ↦ ⟨p, hpU, hpl, hpj⟩,
    fun ⟨p, hpU, hpl, hpj⟩ ↦ ⟨p, ⟨hpU, hpl⟩, hpj⟩⟩

lemma card_usedAtLayer_le {L r_n : ℕ} (U : Finset (Fin L × Fin r_n)) (l : ℕ) :
    (usedAtLayer U l).card ≤ U.card :=
  Finset.card_image_le.trans (Finset.card_filter_le U _)

/-- Boolean reflection of an arbitrary proposition using classical decidability. -/
noncomputable def propBool (P : Prop) : Bool :=
  @ite Bool P (Classical.propDecidable P) true false

lemma propBool_eq_true_iff {P : Prop} : propBool P = true ↔ P := by
  dsimp [propBool]
  split_ifs with h <;> simp [h]

/-- Leaf predicate checking whether layer-0 weights/bias lie within `eps` of `(wt, bt)`. -/
noncomputable def probeLeafGood {d r_n : ℕ} (wt : Fin d → ℝ) (bt eps : ℝ) :
    NodeData d r_n 0 → Bool := fun node ↦
  let wb := uncastNodeDataZero rfl node
  propBool ((∀ j : Fin d, |wb.1 j - wt j| ≤ eps) ∧ |wb.2 - bt| ≤ eps)

/-- Internal node predicate checking that active mask `S` has size `r`, is disjoint from
`usedAtLayer U l'`, and active weights/bias lie within `eps` of `(wt, bt)`. -/
noncomputable def probeNodeGood {d L r_n r : ℕ} (l' : ℕ) (wt : Fin r → ℝ) (bt eps : ℝ) :
    Finset (Fin L × Fin r_n) → NodeData d r_n (l' + 1) → Bool := fun U node ↦
  let swb := uncastNodeDataSucc rfl node
  propBool (∃ hS : swb.1.card = r,
    Disjoint swb.1 (usedAtLayer U l') ∧
    |swb.2.2 - bt| ≤ eps ∧
    ∀ c : Fin r, |swb.2.1 (swb.1.orderEmbOfFin hS c) - wt c| ≤ eps)

private lemma measurable_bool_of_set {α : Type*} [MeasurableSpace α] {f : α → Bool}
    (hf : MeasurableSet {a | f a = true}) : Measurable f := by
  intro s _
  rcases Set.eq_empty_or_nonempty s with rfl | _
  · simp
  · by_cases ht : true ∈ s <;> by_cases hfa : false ∈ s
    · have hs : s = Set.univ := by ext b; cases b <;> simp [ht, hfa]
      rw [hs, Set.preimage_univ]
      exact MeasurableSet.univ
    · have hs : s = {true} := by ext b; cases b <;> simp [ht, hfa]
      have hpre : f ⁻¹' {true} = {a | f a = true} := rfl
      rw [hs, hpre]
      exact hf
    · have hs : s = {false} := by ext b; cases b <;> simp [ht, hfa]
      have hpre : f ⁻¹' {false} = ({a | f a = true})ᶜ := by ext a; cases f a <;> simp
      rw [hs, hpre]
      exact hf.compl
    · have hs : s = ∅ := by ext b; cases b <;> simp [ht, hfa]
      simp [hs]

private lemma measurable_probeLeafGood {d r_n : ℕ} (wt : Fin d → ℝ) (bt eps : ℝ) :
    Measurable (probeLeafGood (r_n := r_n) wt bt eps) := by
  refine measurable_bool_of_set ?_
  have hset : {node : NodeData d r_n 0 | probeLeafGood wt bt eps node = true} =
      (⋂ j : Fin d, {node : NodeData d r_n 0 | |(uncastNodeDataZero rfl node).1 j - wt j| ≤ eps}) ∩
      {node : NodeData d r_n 0 | |(uncastNodeDataZero rfl node).2 - bt| ≤ eps} := by
    ext node
    simp only [probeLeafGood, propBool_eq_true_iff, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_iInter]
  rw [hset]
  have hm_id : Measurable (uncastNodeDataZero (d := d) (r_n := r_n) rfl) := measurable_id
  refine (MeasurableSet.iInter fun j ↦ ?_).inter ?_
  · have hm_j : Measurable (fun node : NodeData d r_n 0 ↦
        |(uncastNodeDataZero rfl node).1 j - wt j|) :=
      continuous_abs.measurable.comp
        (((measurable_pi_apply j).comp (measurable_fst.comp hm_id)).sub measurable_const)
    exact measurableSet_le hm_j measurable_const
  · have hm_b : Measurable (fun node : NodeData d r_n 0 ↦
        |(uncastNodeDataZero rfl node).2 - bt|) :=
      continuous_abs.measurable.comp ((measurable_snd.comp hm_id).sub measurable_const)
    exact measurableSet_le hm_b measurable_const

private lemma measurable_probeNodeGood {d L r_n r : ℕ} (l' : ℕ) (wt : Fin r → ℝ) (bt eps : ℝ)
    (U : Finset (Fin L × Fin r_n)) :
    Measurable (probeNodeGood (d := d) l' wt bt eps U) := by
  refine measurable_bool_of_set ?_
  let cand : Finset (Finset (Fin r_n)) :=
    Finset.univ.filter fun S : Finset (Fin r_n) ↦ S.card = r ∧ Disjoint S (usedAtLayer U l')
  have hset : {node : NodeData d r_n (l' + 1) | probeNodeGood l' wt bt eps U node = true} =
      ⋃ S ∈ cand,
        ({node : NodeData d r_n (l' + 1) | (uncastNodeDataSucc rfl node).1 = S} ∩
          {node : NodeData d r_n (l' + 1) | |(uncastNodeDataSucc rfl node).2.2 - bt| ≤ eps} ∩
          ⋂ c : Fin r, {node : NodeData d r_n (l' + 1) |
            if hS : S.card = r then
              |(uncastNodeDataSucc rfl node).2.1 (S.orderEmbOfFin hS c) - wt c| ≤ eps
            else False}) := by
    ext node
    simp only [probeNodeGood, propBool_eq_true_iff, Set.mem_ofPred_eq, Set.mem_iUnion,
      exists_prop, Set.mem_inter_iff, Set.mem_iInter, cand, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨hS, hdisj, hb, hw⟩
      refine ⟨(uncastNodeDataSucc rfl node).1, ⟨hS, hdisj⟩, ⟨rfl, hb⟩, fun c ↦ ?_⟩
      simp only [hS, ↓reduceDIte]
      exact hw c
    · rintro ⟨S, ⟨hS, hdisj⟩, ⟨hEq, hb⟩, hw⟩
      rw [hEq]
      refine ⟨hS, hdisj, hb, fun c ↦ ?_⟩
      simpa only [hS, ↓reduceDIte] using hw c
  rw [hset]
  have hm_id : Measurable (uncastNodeDataSucc (d := d) (r_n := r_n) (l' := l') rfl) :=
    measurable_id
  refine MeasurableSet.iUnion fun S ↦ MeasurableSet.iUnion fun _ ↦ ?_
  have hm1 : MeasurableSet {node : NodeData d r_n (l' + 1) |
      (uncastNodeDataSucc rfl node).1 = S} :=
    (measurable_fst.comp hm_id) (MeasurableSet.singleton S)
  have hm2 : MeasurableSet {node : NodeData d r_n (l' + 1) |
      |(uncastNodeDataSucc rfl node).2.2 - bt| ≤ eps} :=
    measurableSet_le
      (continuous_abs.measurable.comp
        ((measurable_snd.comp (measurable_snd.comp hm_id)).sub measurable_const))
      measurable_const
  refine (hm1.inter hm2).inter (MeasurableSet.iInter fun c ↦ ?_)
  by_cases hS : S.card = r
  · simp only [hS, ↓reduceDIte]
    have hm_c : Measurable (fun node : NodeData d r_n (l' + 1) ↦
        |(uncastNodeDataSucc rfl node).2.1 (S.orderEmbOfFin hS c) - wt c|) :=
      continuous_abs.measurable.comp
        (((measurable_pi_apply (S.orderEmbOfFin hS c)).comp
          (measurable_fst.comp (measurable_snd.comp hm_id))).sub measurable_const)
    exact measurableSet_le hm_c measurable_const
  · simp [hS]

/-- Trace-local sequential reader probing `NodeData` at root `(⟨l, hl⟩, i)` to match a target
tree `t : TargetTree d r l` within coordinatewise tolerance `eps`, avoiding visited coordinates
`U` and skipping recursion on zero-weight target children. -/
noncomputable def probeTree {d L r_n r : ℕ} :
    (l : ℕ) → l < L → TargetTree d r l → Fin r_n → ℝ →
      Finset (Fin L × Fin r_n) →
      ((p : Fin L × Fin r_n) → NodeData d r_n p.1.val) →
      Bool × Finset (Fin L × Fin r_n)
  | 0, hl, .leaf wt bt, i, eps =>
    traceBranch (⟨0, hl⟩, i) (probeLeafGood wt bt eps) (fun _ ↦ ()) (fun _ U' _ ↦ (true, U'))
  | l' + 1, hl, .node children wt bt, i, eps =>
    let R_next : Finset (Fin r_n) → Finset (Fin L × Fin r_n) →
        ((p : Fin L × Fin r_n) → NodeData d r_n p.1.val) → Bool × Finset (Fin L × Fin r_n) :=
      fun S U' z ↦
        if hS : S.card = r then
          traceSeq r (fun c ↦
            @ite _ (wt c = 0) (Classical.propDecidable _) (fun V _ ↦ (true, V))
              (probeTree l' (by omega) (children c) (S.orderEmbOfFin hS c) eps)) U' z
        else (false, U')
    traceBranchU (⟨l' + 1, hl⟩, i) (probeNodeGood l' wt bt eps)
      (fun node ↦ (uncastNodeDataSucc rfl node).1) R_next

private noncomputable def probeTreeNext {d L r_n r : ℕ} (l' : ℕ) (hl : l' + 1 < L)
    (children : Fin r → TargetTree d r l') (wt : Fin r → ℝ) (eps : ℝ) :
    Finset (Fin r_n) → Finset (Fin L × Fin r_n) →
      ((p : Fin L × Fin r_n) → NodeData d r_n p.1.val) → Bool × Finset (Fin L × Fin r_n) :=
  fun S U' z ↦
    if hS : S.card = r then
      traceSeq r (fun c ↦
        @ite _ (wt c = 0) (Classical.propDecidable _) (fun V _ ↦ (true, V))
          (probeTree l' (by omega) (children c) (S.orderEmbOfFin hS c) eps)) U' z
    else (false, U')

private lemma probeTreeNext_eq_traceSeq {d L r_n r : ℕ} (l' : ℕ) (hl : l' + 1 < L)
    (children : Fin r → TargetTree d r l') (wt : Fin r → ℝ) (eps : ℝ)
    {S : Finset (Fin r_n)} (hS : S.card = r) :
    probeTreeNext l' hl children wt eps S =
      traceSeq r (fun c ↦
        @ite _ (wt c = 0) (Classical.propDecidable _) (fun V _ ↦ (true, V))
          (probeTree l' (by omega) (children c) (S.orderEmbOfFin hS c) eps)) := by
  funext U' z
  simp only [probeTreeNext, hS, ↓reduceDIte]

private lemma probeTree_succ_eq_traceBranchU {d L r_n r : ℕ} (l' : ℕ) (hl : l' + 1 < L)
    (children : Fin r → TargetTree d r l') (wt : Fin r → ℝ) (bt : ℝ) (i : Fin r_n)
    (eps : ℝ) :
    probeTree (d := d) (L := L) (l' + 1) hl (.node children wt bt) i eps =
      traceBranchU (β := fun p : Fin L × Fin r_n ↦ NodeData d r_n p.1.val)
        (⟨l' + 1, hl⟩, i) (probeNodeGood l' wt bt eps)
        (fun node ↦ (uncastNodeDataSucc rfl node).1)
        (probeTreeNext l' hl children wt eps) := by
  funext U z
  rw [probeTree]
  rfl

private lemma isPiTraceLocal_probeTreeNext {d L r_n r : ℕ} (l' : ℕ) (hl : l' + 1 < L)
    (children : Fin r → TargetTree d r l') (wt : Fin r → ℝ) (eps : ℝ)
    (hrec : ∀ c i', IsPiTraceLocal
      (probeTree (d := d) (L := L) (r_n := r_n) l' (by omega) (children c) i' eps))
    (S : Finset (Fin r_n)) :
    IsPiTraceLocal (probeTreeNext l' hl children wt eps S) := by
  by_cases hS : S.card = r
  · rw [probeTreeNext_eq_traceSeq l' hl children wt eps hS]
    refine isPiTraceLocal_traceSeq r _ fun c ↦ ?_
    by_cases hwt : wt c = 0
    · simp only [hwt, ↓reduceIte]
      exact fun _ _ ↦ ⟨Subset.rfl, fun _ _ ↦ rfl⟩
    · simp only [hwt, ↓reduceIte]
      exact hrec c (S.orderEmbOfFin hS c)
  · intro U' z
    simp [probeTreeNext, hS]

private lemma measurable_probeTreeNext {d L r_n r : ℕ} (l' : ℕ) (hl : l' + 1 < L)
    (children : Fin r → TargetTree d r l') (wt : Fin r → ℝ) (eps : ℝ)
    (hrec : ∀ c i' V, Measurable
      (probeTree (d := d) (L := L) (r_n := r_n) l' (by omega) (children c) i' eps V))
    (S : Finset (Fin r_n)) (U' : Finset (Fin L × Fin r_n)) :
    Measurable (probeTreeNext l' hl children wt eps S U') := by
  by_cases hS : S.card = r
  · rw [probeTreeNext_eq_traceSeq l' hl children wt eps hS]
    refine measurable_traceSeq r _ (fun c V ↦ ?_) U'
    by_cases hwt : wt c = 0
    · simp only [hwt, ↓reduceIte]
      exact measurable_const
    · simp only [hwt, ↓reduceIte]
      exact hrec c (S.orderEmbOfFin hS c) V
  · have hEq : probeTreeNext l' hl children wt eps S U' = fun _ ↦ (false, U') := by
      funext z; simp only [probeTreeNext, hS, ↓reduceDIte]
    rw [hEq]; exact measurable_const

/-- `probeTree` is trace-local for every layer, target tree, root index, and tolerance. -/
theorem isPiTraceLocal_probeTree {d L r_n r : ℕ} :
    ∀ (l : ℕ) (hl : l < L) (t : TargetTree d r l) (i : Fin r_n) (eps : ℝ),
      IsPiTraceLocal (probeTree (d := d) (L := L) l hl t i eps)
  | 0, hl, .leaf wt bt, i, eps => by
    have hEq : probeTree (d := d) (L := L) (r := r) 0 hl (.leaf wt bt) i eps =
        traceBranch (β := fun p : Fin L × Fin r_n ↦ NodeData d r_n p.1.val)
          (⟨0, hl⟩, i) (probeLeafGood wt bt eps) (fun _ ↦ ()) (fun _ U' _ ↦ (true, U')) := by
      funext U z; rw [probeTree]
    rw [hEq]
    exact isPiTraceLocal_traceBranch (β := fun p : Fin L × Fin r_n ↦ NodeData d r_n p.1.val)
      (⟨0, hl⟩, i) (probeLeafGood wt bt eps) (fun _ ↦ ())
      (fun _ _ _ ↦ ⟨Subset.rfl, fun _ _ ↦ rfl⟩)
  | l' + 1, hl, .node children wt bt, i, eps => by
    rw [probeTree_succ_eq_traceBranchU]
    refine isPiTraceLocal_traceBranchU (β := fun p : Fin L × Fin r_n ↦ NodeData d r_n p.1.val)
      (⟨l' + 1, hl⟩, i) (probeNodeGood l' wt bt eps)
      (fun node ↦ (uncastNodeDataSucc rfl node).1) ?_
    exact isPiTraceLocal_probeTreeNext l' hl children wt eps
      (fun c i' ↦ isPiTraceLocal_probeTree l' (by omega) (children c) i' eps)

/-- `probeTree` is measurable for every visited set `U`. -/
theorem measurable_probeTree {d L r_n r : ℕ} :
    ∀ (l : ℕ) (hl : l < L) (t : TargetTree d r l) (i : Fin r_n) (eps : ℝ)
      (U : Finset (Fin L × Fin r_n)),
      Measurable (probeTree (d := d) (L := L) l hl t i eps U)
  | 0, hl, .leaf wt bt, i, eps, U => by
    have hEq : probeTree (d := d) (L := L) (r := r) 0 hl (.leaf wt bt) i eps U =
        traceBranch (β := fun p : Fin L × Fin r_n ↦ NodeData d r_n p.1.val)
          (⟨0, hl⟩, i) (probeLeafGood wt bt eps) (fun _ ↦ ()) (fun _ U' _ ↦ (true, U')) U := by
      funext z; rw [probeTree]
    rw [hEq]
    exact measurable_traceBranch (β := fun p : Fin L × Fin r_n ↦ NodeData d r_n p.1.val)
      (⟨0, hl⟩, i) (probeLeafGood wt bt eps) (fun _ ↦ ())
      (measurable_probeLeafGood wt bt eps) measurable_const (fun _ _ ↦ measurable_const) U
  | l' + 1, hl, .node children wt bt, i, eps, U => by
    rw [probeTree_succ_eq_traceBranchU]
    have hm_tag : Measurable (fun node : NodeData d r_n (l' + 1) ↦
        (uncastNodeDataSucc rfl node).1) :=
      measurable_fst.comp (measurable_id :
        Measurable (uncastNodeDataSucc (d := d) (r_n := r_n) (l' := l') rfl))
    refine measurable_traceBranchU (β := fun p : Fin L × Fin r_n ↦ NodeData d r_n p.1.val)
      (⟨l' + 1, hl⟩, i) (probeNodeGood l' wt bt eps)
      (fun node ↦ (uncastNodeDataSucc rfl node).1)
      (fun V ↦ measurable_probeNodeGood l' wt bt eps V) hm_tag ?_ U
    exact measurable_probeTreeNext l' hl children wt eps
      (fun c i' V ↦ measurable_probeTree l' (by omega) (children c) i' eps V)

private lemma traceBranch_eq_ite {ι γ : Type*} [DecidableEq ι] {β : ι → Type*}
    (p : ι) (good : β p → Bool) (tag : β p → γ)
    (R_next : γ → Finset ι → (∀ i, β i) → Bool × Finset ι)
    (U : Finset ι) (z : ∀ i, β i) :
    traceBranch p good tag R_next U z =
      if p ∈ U then (false, U)
      else let U₁ := insert p U
        if good (z p) then R_next (tag (z p)) U₁ z else (false, U₁) := rfl

private lemma traceSeq_trace_layer {ι : Type*} [DecidableEq ι] {β : ι → Type*}
    (f : ι → ℕ) (k : ℕ) :
    ∀ (m : ℕ) (R : Fin m → Finset ι → (∀ i, β i) → Bool × Finset ι),
      (∀ c U z, ∀ q ∈ (R c U z).2 \ U, f q ≤ k) →
      ∀ U z, ∀ q ∈ (traceSeq m R U z).2 \ U, f q ≤ k
  | 0, R, _, U, z, q, hq => by
    have h0 : (traceSeq 0 R U z).2 = U := rfl
    rw [h0, Finset.sdiff_self] at hq
    exact False.elim ((Finset.notMem_empty q) hq)
  | m + 1, R, hR, U, z, q, hq => by
    have hstep : (traceSeq (m + 1) R U z).2 =
        (let res := R 0 U z
          if res.1 then traceSeq m (fun c ↦ R c.succ) res.2 z else (false, res.2)).2 := rfl
    rw [hstep] at hq
    dsimp only at hq
    split_ifs at hq with h1
    · by_cases hq1 : q ∈ (R 0 U z).2
      · exact hR 0 U z q (Finset.mem_sdiff.mpr ⟨hq1, (Finset.mem_sdiff.mp hq).2⟩)
      · exact traceSeq_trace_layer f k m (fun c ↦ R c.succ) (fun c ↦ hR c.succ) (R 0 U z).2 z q
          (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hq).1, hq1⟩)
    · exact hR 0 U z q hq

/-- Cardinality of visited coordinates added by `probeTree` is at most `treeProbeCard r l`. -/
theorem card_probeTree_le {d L r_n r : ℕ} :
    ∀ (l : ℕ) (hl : l < L) (t : TargetTree d r l) (i : Fin r_n) (eps : ℝ)
      (U : Finset (Fin L × Fin r_n)) (z : (p : Fin L × Fin r_n) → NodeData d r_n p.1.val),
      (probeTree (d := d) (L := L) l hl t i eps U z).2.card ≤ U.card + treeProbeCard r l
  | 0, hl, .leaf wt bt, i, eps, U, z => by
    rw [probeTree, traceBranch_eq_ite, treeProbeCard_zero]
    dsimp only
    by_cases hpU : (⟨0, hl⟩, i) ∈ U
    · simp [hpU]
    · simp only [hpU, ↓reduceIte]
      by_cases hgd : probeLeafGood wt bt eps (z (⟨0, hl⟩, i)) = true
      · simp only [hgd, ↓reduceIte]
        exact (Finset.card_insert_le _ _).trans (by omega)
      · simp only [hgd, Bool.false_eq_true, ↓reduceIte]
        exact (Finset.card_insert_le _ _).trans (by omega)
  | l' + 1, hl, .node children wt bt, i, eps, U, z => by
    rw [probeTree, traceBranchU_def, traceBranch_eq_ite, treeProbeCard_succ]
    dsimp only
    by_cases hpU : (⟨l' + 1, hl⟩, i) ∈ U
    · simp [hpU]
    · simp only [hpU, ↓reduceIte]
      by_cases hgd : probeNodeGood (d := d) l' wt bt eps U (z (⟨l' + 1, hl⟩, i)) = true
      · simp only [hgd, ↓reduceIte]
        by_cases hS : (uncastNodeDataSucc rfl (z (⟨l' + 1, hl⟩, i))).1.card = r
        · simp only [hS, ↓reduceDIte]
          have hseq := card_traceSeq_le r
            (fun c ↦ @ite _ (wt c = 0) (Classical.propDecidable _) (fun V _ ↦ (true, V))
              (probeTree l' (by omega) (children c)
                ((uncastNodeDataSucc rfl (z (⟨l' + 1, hl⟩, i))).1.orderEmbOfFin hS c) eps))
            (fun _ ↦ treeProbeCard r l')
            (fun c V w ↦ by
              by_cases hwt : wt c = 0
              · simp only [hwt, ↓reduceIte]; exact Nat.le_add_right _ _
              · simp only [hwt, ↓reduceIte]
                exact card_probeTree_le l' (by omega) (children c) _ eps V w)
            (insert (⟨l' + 1, hl⟩, i) U) z
          have hsum : ∑ _ : Fin r, treeProbeCard r l' = r * treeProbeCard r l' := by simp
          have hins : (insert (⟨l' + 1, hl⟩, i) U).card ≤ U.card + 1 := Finset.card_insert_le _ _
          omega
        · simp only [hS, ↓reduceDIte]
          have hins : (insert (⟨l' + 1, hl⟩, i) U).card ≤ U.card + 1 := Finset.card_insert_le _ _
          omega
      · simp only [hgd, Bool.false_eq_true, ↓reduceIte]
        have hins : (insert (⟨l' + 1, hl⟩, i) U).card ≤ U.card + 1 := Finset.card_insert_le _ _
        omega

/-- Every newly visited coordinate added by `probeTree` lies at layer `≤ l`, and any newly
visited coordinate at layer `l` is the root `i`. -/
theorem probeTree_trace_layer {d L r_n r : ℕ} :
    ∀ (l : ℕ) (hl : l < L) (t : TargetTree d r l) (i : Fin r_n) (eps : ℝ)
      (U : Finset (Fin L × Fin r_n)) (z : (p : Fin L × Fin r_n) → NodeData d r_n p.1.val),
      ∀ q ∈ (probeTree (d := d) (L := L) l hl t i eps U z).2 \ U,
        q.1.val ≤ l ∧ (q.1.val = l → q.2 = i)
  | 0, hl, .leaf wt bt, i, eps, U, z, q, hq => by
    rw [probeTree, traceBranch_eq_ite] at hq
    dsimp only at hq
    by_cases hpU : (⟨0, hl⟩, i) ∈ U
    · simp [hpU] at hq
    · simp only [hpU, ↓reduceIte] at hq
      by_cases hgd : probeLeafGood wt bt eps (z (⟨0, hl⟩, i)) = true
      · simp only [hgd, ↓reduceIte] at hq
        have hqeq : q = (⟨0, hl⟩, i) := by
          rcases Finset.mem_insert.mp (Finset.mem_sdiff.mp hq).1 with rfl | hqU
          · rfl
          · exact False.elim ((Finset.mem_sdiff.mp hq).2 hqU)
        subst hqeq; exact ⟨le_rfl, fun _ ↦ rfl⟩
      · simp only [hgd, Bool.false_eq_true, ↓reduceIte] at hq
        have hqeq : q = (⟨0, hl⟩, i) := by
          rcases Finset.mem_insert.mp (Finset.mem_sdiff.mp hq).1 with rfl | hqU
          · rfl
          · exact False.elim ((Finset.mem_sdiff.mp hq).2 hqU)
        subst hqeq; exact ⟨le_rfl, fun _ ↦ rfl⟩
  | l' + 1, hl, .node children wt bt, i, eps, U, z, q, hq => by
    rw [probeTree, traceBranchU_def, traceBranch_eq_ite] at hq
    dsimp only at hq
    by_cases hpU : (⟨l' + 1, hl⟩, i) ∈ U
    · simp [hpU] at hq
    · simp only [hpU, ↓reduceIte] at hq
      by_cases hgd : probeNodeGood (d := d) l' wt bt eps U (z (⟨l' + 1, hl⟩, i)) = true
      · simp only [hgd, ↓reduceIte] at hq
        by_cases hS : (uncastNodeDataSucc rfl (z (⟨l' + 1, hl⟩, i))).1.card = r
        · simp only [hS, ↓reduceDIte] at hq
          by_cases hqins : q ∈ insert (⟨l' + 1, hl⟩, i) U
          · rcases Finset.mem_insert.mp hqins with rfl | hqU
            · exact ⟨le_rfl, fun _ ↦ rfl⟩
            · exact False.elim ((Finset.mem_sdiff.mp hq).2 hqU)
          · let Rsub : Fin r → Finset (Fin L × Fin r_n) →
                ((p : Fin L × Fin r_n) → NodeData d r_n p.1.val) →
                Bool × Finset (Fin L × Fin r_n) :=
              fun c ↦ @ite _ (wt c = 0) (Classical.propDecidable _) (fun V _ ↦ (true, V))
                (probeTree l' (by omega) (children c)
                  ((uncastNodeDataSucc rfl (z (⟨l' + 1, hl⟩, i))).1.orderEmbOfFin hS c) eps)
            have hq_sub : q ∈ (traceSeq r Rsub (insert (⟨l' + 1, hl⟩, i) U) z).2 \
                insert (⟨l' + 1, hl⟩, i) U :=
              Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hq).1, hqins⟩
            have hlay := traceSeq_trace_layer (fun p : Fin L × Fin r_n ↦ p.1.val) l' r Rsub
              (fun c V w q' hq' ↦ by
                by_cases hwt : wt c = 0
                · simp only [Rsub, hwt, ↓reduceIte, Finset.sdiff_self, Finset.notMem_empty] at hq'
                · simp only [Rsub, hwt, ↓reduceIte] at hq'
                  exact (probeTree_trace_layer l' (by omega) (children c) _ eps V w q' hq').1)
              (insert (⟨l' + 1, hl⟩, i) U) z q hq_sub
            exact ⟨by omega, fun heq ↦ False.elim (by omega)⟩
        · simp only [hS, ↓reduceDIte] at hq
          rcases Finset.mem_insert.mp (Finset.mem_sdiff.mp hq).1 with rfl | hqU
          · exact ⟨le_rfl, fun _ ↦ rfl⟩
          · exact False.elim ((Finset.mem_sdiff.mp hq).2 hqU)
      · simp only [hgd, Bool.false_eq_true, ↓reduceIte] at hq
        rcases Finset.mem_insert.mp (Finset.mem_sdiff.mp hq).1 with rfl | hqU
        · exact ⟨le_rfl, fun _ ↦ rfl⟩
        · exact False.elim ((Finset.mem_sdiff.mp hq).2 hqU)

private lemma uncast_cast_zero {d r_n : ℕ} (wb : (Fin d → ℝ) × ℝ) :
    uncastNodeDataZero (d := d) (r_n := r_n) rfl (castNodeDataZero rfl wb) = wb := rfl

private lemma nodeDataLaw_zero_meas_ge {d r_n r : ℕ} {A B eps : ℝ}
    (hA : 0 < A) (heps0 : 0 ≤ eps) (hepsA : eps ≤ A)
    (wt : Fin d → ℝ) (bt : ℝ) (hwt : ∀ j, |wt j| ≤ A) (hbt : |bt| ≤ A) :
    (eps / (4 * A)) ^ (d + 1) ≤
      (nodeDataLaw d r_n r 0 A B).real
        {v | probeLeafGood wt bt eps v = true ∧ () = ()} := by
  have := isProbabilityMeasure_uniformIccMeasure hA
  have hlaw : nodeDataLaw d r_n r 0 A B = Measure.map (castNodeDataZero rfl)
      ((Measure.pi fun _ : Fin d ↦ uniformIccMeasure A).prod (uniformIccMeasure A)) := rfl
  let W : Set (Fin d → ℝ) := Set.univ.pi fun j ↦ {y : ℝ | |y - wt j| ≤ eps}
  let Bias : Set ℝ := {y : ℝ | |y - bt| ≤ eps}
  have hmW : MeasurableSet W := MeasurableSet.univ_pi fun j ↦
    measurableSet_le (continuous_abs.measurable.comp (measurable_id.sub measurable_const))
      measurable_const
  have hmBias : MeasurableSet Bias :=
    measurableSet_le (continuous_abs.measurable.comp (measurable_id.sub measurable_const))
      measurable_const
  have hpre : (castNodeDataZero (d := d) (r_n := r_n) rfl) ⁻¹'
      {v | probeLeafGood wt bt eps v = true ∧ () = ()} = W ×ˢ Bias := by
    ext ⟨w, b⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_pi, Set.mem_univ,
      forall_true_left, W, Bias, probeLeafGood, uncast_cast_zero, propBool_eq_true_iff, and_true]
  have hm_tgt :
      MeasurableSet {v : NodeData d r_n 0 | probeLeafGood wt bt eps v = true ∧ () = ()} := by
    have hset : {v : NodeData d r_n 0 | probeLeafGood wt bt eps v = true ∧ () = ()} =
        {v | probeLeafGood wt bt eps v = true} := by ext v; simp
    rw [hset]
    exact (measurable_probeLeafGood wt bt eps) (MeasurableSet.singleton true)
  have hm_cast : Measurable (castNodeDataZero (d := d) (r_n := r_n) rfl) := measurable_id
  have hmeas_val : (nodeDataLaw d r_n r 0 A B).real
        {v | probeLeafGood wt bt eps v = true ∧ () = ()} =
      (∏ j : Fin d, (uniformIccMeasure A).real {y : ℝ | |y - wt j| ≤ eps}) *
        (uniformIccMeasure A).real Bias := by
    rw [hlaw, Measure.real_def, Measure.map_apply hm_cast hm_tgt, hpre, Measure.prod_prod,
      ENNReal.toReal_mul, Measure.pi_pi, ENNReal.toReal_prod]
    rfl
  rw [hmeas_val]
  have hfrac : eps / (4 * A) ≤ eps / (2 * A) := by
    have h1 : eps / (4 * A) = (1 / 2) * (eps / (2 * A)) := by ring
    have h2 : 0 ≤ eps / (2 * A) := by positivity
    linarith
  have hj_ge : ∀ j : Fin d,
      eps / (4 * A) ≤ (uniformIccMeasure A).real {y : ℝ | |y - wt j| ≤ eps} := fun j ↦
    hfrac.trans (uniformIccMeasure_ball_ge hA heps0 hepsA (hwt j))
  have hb_ge : eps / (4 * A) ≤ (uniformIccMeasure A).real Bias :=
    hfrac.trans (uniformIccMeasure_ball_ge hA heps0 hepsA hbt)
  have hprod_ge : (eps / (4 * A)) ^ d ≤
      ∏ j : Fin d, (uniformIccMeasure A).real {y : ℝ | |y - wt j| ≤ eps} := by
    calc (eps / (4 * A)) ^ d = ∏ _ : Fin d, eps / (4 * A) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ j : Fin d, (uniformIccMeasure A).real {y : ℝ | |y - wt j| ≤ eps} :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ hj_ge j
  rw [pow_succ]
  exact mul_le_mul hprod_ge hb_ge (by positivity) (by positivity)

private lemma uncast_cast_succ {d r_n l' : ℕ}
    (x : Finset (Fin r_n) × (Fin r_n → ℝ) × ℝ) :
    uncastNodeDataSucc (d := d) (r_n := r_n) (l' := l') rfl (castNodeDataSucc rfl x) = x := rfl

private lemma nodeDataLaw_succ_single_eq {d L r_n r : ℕ} {A B eps : ℝ}
    (hr : r ≤ r_n) (hB : 0 < B) (l' : ℕ) (wt : Fin r → ℝ) (bt : ℝ)
    (U : Finset (Fin L × Fin r_n)) (S : Finset (Fin r_n))
    (hS : S.card = r) (hdisj : Disjoint S (usedAtLayer U l')) :
    (nodeDataLaw d r_n r (l' + 1) A B).real
        {v | probeNodeGood (d := d) l' wt bt eps U v = true ∧ (uncastNodeDataSucc rfl v).1 = S} =
      (uniformSubsetMeasure r_n r).real {S} *
        ((∏ c : Fin r, (uniformIccMeasure B).real {y : ℝ | |y - wt c| ≤ eps}) *
          (uniformIccMeasure B).real {y : ℝ | |y - bt| ≤ eps}) := by
  classical
  have := isProbabilityMeasure_uniformIccMeasure hB
  have := isProbabilityMeasure_uniformSubsetMeasure hr
  have hlaw : nodeDataLaw d r_n r (l' + 1) A B = Measure.map (castNodeDataSucc rfl)
      ((uniformSubsetMeasure r_n r).prod
        ((Measure.pi fun _ : Fin r_n ↦ uniformIccMeasure B).prod (uniformIccMeasure B))) := rfl
  let emb := S.orderEmbOfFin hS
  let T : Finset (Fin r_n) := Finset.univ.image emb
  let sPi : Fin r_n → Set ℝ := fun k ↦
    if hk : ∃ c : Fin r, emb c = k then {y : ℝ | |y - wt (Classical.choose hk)| ≤ eps}
    else Set.univ
  let W : Set (Fin r_n → ℝ) := Set.univ.pi sPi
  let Bias : Set ℝ := {y : ℝ | |y - bt| ≤ eps}
  have hW_iff : ∀ whid : Fin r_n → ℝ, whid ∈ W ↔ ∀ c : Fin r, |whid (emb c) - wt c| ≤ eps := by
    intro whid
    simp only [W, Set.mem_pi, Set.mem_univ, forall_true_left, sPi]
    constructor
    · intro h c
      have hex : ∃ c' : Fin r, emb c' = emb c := ⟨c, rfl⟩
      have hc_eq : Classical.choose hex = c := emb.injective (Classical.choose_spec hex)
      have hmem := h (emb c)
      simp only [hex, ↓reduceDIte, hc_eq, Set.mem_ofPred_eq] at hmem
      exact hmem
    · intro h k
      by_cases hex : ∃ c : Fin r, emb c = k
      · simp only [hex, ↓reduceDIte, Set.mem_ofPred_eq]
        have hk_eq : whid k = whid (emb (Classical.choose hex)) :=
          congrArg whid (Classical.choose_spec hex).symm
        rw [hk_eq]
        exact h (Classical.choose hex)
      · simp only [hex, ↓reduceDIte, Set.mem_univ]
  have hpre : (castNodeDataSucc (d := d) (r_n := r_n) (l' := l') rfl) ⁻¹'
      {v | probeNodeGood (d := d) l' wt bt eps U v = true ∧ (uncastNodeDataSucc rfl v).1 = S} =
      ({S} : Set (Finset (Fin r_n))) ×ˢ (W ×ˢ Bias) := by
    ext ⟨S', whid, bhid⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff,
      probeNodeGood, uncast_cast_succ, propBool_eq_true_iff, hW_iff, Bias]
    constructor
    · rintro ⟨⟨hS', hdisj', hb, hw⟩, rfl⟩
      exact ⟨rfl, fun c ↦ hw c, hb⟩
    · rintro ⟨rfl, hw, hb⟩
      exact ⟨⟨hS, hdisj, hb, hw⟩, rfl⟩
  have hm_tgt : MeasurableSet
      {v : NodeData d r_n (l' + 1) |
        probeNodeGood (d := d) l' wt bt eps U v = true ∧ (uncastNodeDataSucc rfl v).1 = S} :=
    ((measurable_probeNodeGood l' wt bt eps U) (MeasurableSet.singleton true)).inter
      ((measurable_fst.comp (measurable_id :
        Measurable (uncastNodeDataSucc (d := d) (r_n := r_n) (l' := l') rfl)))
        (MeasurableSet.singleton S))
  have hm_cast : Measurable (castNodeDataSucc (d := d) (r_n := r_n) (l' := l') rfl) :=
    measurable_id
  rw [hlaw, Measure.real_def, Measure.map_apply hm_cast hm_tgt, hpre, Measure.prod_prod,
    Measure.prod_prod, ENNReal.toReal_mul, ENNReal.toReal_mul, Measure.pi_pi, ENNReal.toReal_prod]
  have hprod_eq : ∏ k : Fin r_n, (uniformIccMeasure B).real (sPi k) =
      ∏ c : Fin r, (uniformIccMeasure B).real {y : ℝ | |y - wt c| ≤ eps} := by
    have hnot : ∀ k ∉ T, (uniformIccMeasure B).real (sPi k) = 1 := fun k hk ↦ by
      have hnex : ¬ ∃ c : Fin r, emb c = k := fun ⟨c, hc⟩ ↦
        hk (Finset.mem_image.mpr ⟨c, Finset.mem_univ c, hc⟩)
      simp [sPi, hnex, probReal_univ]
    rw [← Finset.prod_subset (Finset.subset_univ T) fun k _ hk ↦ hnot k hk]
    rw [Finset.prod_image (fun a _ b _ hab ↦ emb.injective hab)]
    refine Finset.prod_congr rfl fun c _ ↦ ?_
    have hex : ∃ c' : Fin r, emb c' = emb c := ⟨c, rfl⟩
    have hc_eq : Classical.choose hex = c := emb.injective (Classical.choose_spec hex)
    simp only [sPi, hex, ↓reduceDIte, hc_eq]
  simp only [Measure.real_def] at hprod_eq
  rw [hprod_eq]
  rfl

private lemma nodeDataLaw_succ_sum_ge {d L r_n r : ℕ} {A B eps : ℝ}
    (hr1 : 1 ≤ r) (hr : r ≤ r_n) (hB : 0 < B) (hBA : B ≤ A)
    (heps0 : 0 ≤ eps) (hepsB : eps ≤ B)
    (l' : ℕ) (wt : Fin r → ℝ) (bt : ℝ) (hwt : ∀ c, |wt c| ≤ B) (hbt : |bt| ≤ B)
    (U : Finset (Fin L × Fin r_n))
    (hused : (usedAtLayer U l').card = 0 ∨ 4 * r * (usedAtLayer U l').card ≤ r_n) :
    (eps / (4 * A)) ^ (r + 1) ≤
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin r_n) ↦
          S.card = r ∧ Disjoint S (usedAtLayer U l')),
        (nodeDataLaw d r_n r (l' + 1) A B).real
          {v | probeNodeGood (d := d) l' wt bt eps U v = true ∧
            (uncastNodeDataSucc rfl v).1 = S} := by
  have hA : 0 < A := lt_of_lt_of_le hB hBA
  have := isProbabilityMeasure_uniformSubsetMeasure hr
  let G : Finset (Finset (Fin r_n)) :=
    Finset.univ.filter fun S : Finset (Fin r_n) ↦ S.card = r ∧ Disjoint S (usedAtLayer U l')
  have hwt_ball : ∀ c : Fin r,
      eps / (2 * A) ≤ (uniformIccMeasure B).real {y : ℝ | |y - wt c| ≤ eps} := fun c ↦ by
    have hdiv : eps / (2 * A) ≤ eps / (2 * B) :=
      div_le_div_of_nonneg_left heps0 (by positivity) (by linarith)
    exact hdiv.trans (uniformIccMeasure_ball_ge hB heps0 hepsB (hwt c))
  have hbt_ball : eps / (2 * A) ≤ (uniformIccMeasure B).real {y : ℝ | |y - bt| ≤ eps} := by
    have hdiv : eps / (2 * A) ≤ eps / (2 * B) :=
      div_le_div_of_nonneg_left heps0 (by positivity) (by linarith)
    exact hdiv.trans (uniformIccMeasure_ball_ge hB heps0 hepsB hbt)
  have hball_prod : (eps / (2 * A)) ^ (r + 1) ≤
      (∏ c : Fin r, (uniformIccMeasure B).real {y : ℝ | |y - wt c| ≤ eps}) *
        (uniformIccMeasure B).real {y : ℝ | |y - bt| ≤ eps} := by
    have hp : (eps / (2 * A)) ^ r ≤
        ∏ c : Fin r, (uniformIccMeasure B).real {y : ℝ | |y - wt c| ≤ eps} := by
      calc (eps / (2 * A)) ^ r = ∏ _ : Fin r, eps / (2 * A) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun c _ ↦ hwt_ball c
    rw [pow_succ]
    exact mul_le_mul hp hbt_ball (by positivity) (by positivity)
  have hterm : ∀ S ∈ G, (uniformSubsetMeasure r_n r).real {S} * (eps / (2 * A)) ^ (r + 1) ≤
      (nodeDataLaw d r_n r (l' + 1) A B).real
        {v | probeNodeGood (d := d) l' wt bt eps U v = true ∧
          (uncastNodeDataSucc rfl v).1 = S} := by
    intro S hS
    obtain ⟨hSc, hSd⟩ := (Finset.mem_filter.mp hS).2
    rw [nodeDataLaw_succ_single_eq hr hB l' wt bt U S hSc hSd]
    exact mul_le_mul_of_nonneg_left hball_prod measureReal_nonneg
  have hG_sum : ∑ S ∈ G, (uniformSubsetMeasure r_n r).real ({S} : Set (Finset (Fin r_n))) =
      (uniformSubsetMeasure r_n r).real {S : Finset (Fin r_n) |
        S.card = r ∧ Disjoint S (usedAtLayer U l')} := by
    have hset : {S : Finset (Fin r_n) | S.card = r ∧ Disjoint S (usedAtLayer U l')} =
        ⋃ S ∈ G, ({S} : Set (Finset (Fin r_n))) := by
      ext S; simp [G]
    have hdisj : Set.PairwiseDisjoint (G : Set (Finset (Fin r_n)))
        (fun S ↦ ({S} : Set (Finset (Fin r_n)))) := by
      intro S₁ _ S₂ _ hne; rw [Function.onFun, Set.disjoint_singleton]; exact hne
    rw [hset, measureReal_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.singleton _)]
  have hdisj_ge : (1 / 2 : ℝ) ≤
      ∑ S ∈ G, (uniformSubsetMeasure r_n r).real ({S} : Set (Finset (Fin r_n))) := by
    rw [hG_sum]
    exact uniformSubsetMeasure_disjoint_ge hr1 hr (usedAtLayer U l') hused
  have hpow2 : (1 / 2 : ℝ) ^ (r + 1) ≤ (1 / 2 : ℝ) := by
    have h1 := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
      (by omega : 1 ≤ r + 1)
    simpa using h1
  calc (eps / (4 * A)) ^ (r + 1)
      = (1 / 2 : ℝ) ^ (r + 1) * (eps / (2 * A)) ^ (r + 1) := by rw [← mul_pow]; ring_nf
    _ ≤ (1 / 2 : ℝ) * (eps / (2 * A)) ^ (r + 1) :=
        mul_le_mul_of_nonneg_right hpow2 (by positivity)
    _ ≤ (∑ S ∈ G, (uniformSubsetMeasure r_n r).real {S}) * (eps / (2 * A)) ^ (r + 1) :=
        mul_le_mul_of_nonneg_right hdisj_ge (by positivity)
    _ = ∑ S ∈ G, (uniformSubsetMeasure r_n r).real {S} * (eps / (2 * A)) ^ (r + 1) :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ S ∈ G, (nodeDataLaw d r_n r (l' + 1) A B).real
          {v | probeNodeGood (d := d) l' wt bt eps U v = true ∧
            (uncastNodeDataSucc rfl v).1 = S} :=
        Finset.sum_le_sum hterm

/-- Single-tree probing probability lower bound under the product measure `nodeDataLaw`,
controlled by the sparse active parameter cost `activeParamCost t`. -/
theorem measureReal_pi_probeTree_ge {d L r_n r : ℕ} {A B eps : ℝ}
    (hr1 : 1 ≤ r) (hr : r ≤ r_n) (hA : 0 < A) (hB : 0 < B) (hBA : B ≤ A)
    (heps0 : 0 ≤ eps) (hepsB : eps ≤ B) :
    ∀ (l : ℕ) (hl : l < L) (t : TargetTree d r l) (i : Fin r_n)
      (U : Finset (Fin L × Fin r_n)) (U_max : ℕ),
      t.InRange A B →
      4 * r * U_max ≤ r_n →
      (⟨l, hl⟩, i) ∉ U →
      U.card + treeProbeCard r l ≤ U_max →
      (eps / (4 * A)) ^ (activeParamCost t) ≤
        (Measure.pi fun p : Fin L × Fin r_n ↦ nodeDataLaw d r_n r p.1.val A B).real
          {z | (probeTree l hl t i eps U z).1 = true}
  | 0, hl, .leaf wt bt, i, U, U_max, ht, hUmax, hpU, hcard => by
    have := fun p : Fin L × Fin r_n ↦
      isProbabilityMeasure_nodeDataLaw (d := d) (r_n := r_n) (r := r) (l := p.1.val) hr hA hB
    rw [TargetTree.inRange_leaf] at ht
    have hepsA : eps ≤ A := hepsB.trans hBA
    have hq1 := nodeDataLaw_zero_meas_ge (r_n := r_n) (r := r) (B := B) hA heps0 hepsA wt bt
      ht.1 ht.2
    have hq2 : ∀ g ∈ ({()} : Finset Unit), (1 : ℝ) ≤
        (Measure.pi fun p : Fin L × Fin r_n ↦ nodeDataLaw d r_n r p.1.val A B).real
          {z | ((fun _ U' _ ↦ (true, U')) g (insert (⟨0, hl⟩, i) U) z).1 = true} := fun _ _ ↦ by
      simp [probReal_univ]
    have hres := measureReal_pi_traceBranch_ge
      (fun p : Fin L × Fin r_n ↦ nodeDataLaw d r_n r p.1.val A B)
      (⟨0, hl⟩, i) (probeLeafGood wt bt eps) (fun _ ↦ ())
      (fun _ _ _ ↦ ⟨Subset.rfl, fun _ _ ↦ rfl⟩)
      (measurable_probeLeafGood wt bt eps) measurable_const (fun _ _ ↦ measurable_const)
      hpU ({()} : Finset Unit) (by simpa using hq1) hq2 zero_le_one
    rw [activeParamCost_leaf]
    simpa only [probeTree, mul_one] using hres
  | l' + 1, hl, .node children wt bt, i, U, U_max, ht, hUmax, hpU, hcard => by
    have := fun p : Fin L × Fin r_n ↦
      isProbabilityMeasure_nodeDataLaw (d := d) (r_n := r_n) (r := r) (l := p.1.val) hr hA hB
    rw [TargetTree.inRange_node] at ht
    let ν := fun p : Fin L × Fin r_n ↦ nodeDataLaw d r_n r p.1.val A B
    let G : Finset (Finset (Fin r_n)) :=
      Finset.univ.filter fun S : Finset (Fin r_n) ↦ S.card = r ∧ Disjoint S (usedAtLayer U l')
    have hused_bd : 4 * r * (usedAtLayer U l').card ≤ r_n := by
      have hc1 : (usedAtLayer U l').card ≤ U.card := card_usedAtLayer_le U l'
      have hc2 : U.card ≤ U_max := le_trans (Nat.le_add_right _ _) hcard
      calc 4 * r * (usedAtLayer U l').card ≤ 4 * r * U_max :=
            Nat.mul_le_mul_left (4 * r) (hc1.trans hc2)
        _ ≤ r_n := hUmax
    have hq1 := nodeDataLaw_succ_sum_ge (d := d) hr1 hr hB hBA heps0 hepsB l' wt bt
      ht.2.1 ht.2.2 U (Or.inr hused_bd)
    have hq2 : ∀ S ∈ G,
        (eps / (4 * A)) ^ (∑ c : Fin r,
          @ite ℕ (wt c = 0) (Classical.propDecidable _) 0 (activeParamCost (children c))) ≤
        (Measure.pi ν).real
          {z | (probeTreeNext l' hl children wt eps S
            (insert (⟨l' + 1, hl⟩, i) U) z).1 = true} := by
      intro S hSmem
      obtain ⟨hS, hdisj⟩ := (Finset.mem_filter.mp hSmem).2
      rw [probeTreeNext_eq_traceSeq l' hl children wt eps hS]
      let Rsub : Fin r → Finset (Fin L × Fin r_n) →
          ((p : Fin L × Fin r_n) → NodeData d r_n p.1.val) → Bool × Finset (Fin L × Fin r_n) :=
        fun c ↦ @ite _ (wt c = 0) (Classical.propDecidable _) (fun V _ ↦ (true, V))
          (probeTree l' (by omega) (children c) (S.orderEmbOfFin hS c) eps)
      let Inv : ℕ → Finset (Fin L × Fin r_n) → Prop := fun k V ↦
        ∀ j : Fin r, k ≤ j.val → (⟨l', by omega⟩, S.orderEmbOfFin hS j) ∉ V
      have hinv0 : Inv 0 (insert (⟨l' + 1, hl⟩, i) U) := fun j _ hmem ↦ by
        rcases Finset.mem_insert.mp hmem with heq | hmemU
        · have : l' = l' + 1 := congrArg Fin.val (congrArg Prod.fst heq)
          omega
        · have hmem_used : S.orderEmbOfFin hS j ∈ usedAtLayer U l' :=
            mem_usedAtLayer_iff.mpr ⟨_, hmemU, rfl, rfl⟩
          exact Finset.disjoint_left.mp hdisj (Finset.orderEmbOfFin_mem S hS j) hmem_used
      have hstep : ∀ (c : Fin r) V z, Inv c.val V → Inv (c.val + 1) (Rsub c V z).2 := by
        intro c V z hInvV j hj hmem
        by_cases hwt : wt c = 0
        · simp only [Rsub, hwt, ↓reduceIte] at hmem
          exact hInvV j (by omega) hmem
        · simp only [Rsub, hwt, ↓reduceIte] at hmem
          have hnotV : (⟨l', by omega⟩, S.orderEmbOfFin hS j) ∉ V := hInvV j (by omega)
          have hlayer := probeTree_trace_layer l' (by omega) (children c)
            (S.orderEmbOfFin hS c) eps V z _ (Finset.mem_sdiff.mpr ⟨hmem, hnotV⟩)
          have hemb := hlayer.2 rfl
          have hjeq := (S.orderEmbOfFin hS).injective hemb
          omega
      have hsubDec : Classical.decEq (Fin L × Fin r_n) =
          (inferInstance : DecidableEq (Fin L × Fin r_n)) := Subsingleton.elim _ _
      have hloc : let _ := Classical.decEq (Fin L × Fin r_n)
          ∀ c : Fin r, IsPiTraceLocal (Rsub c) :=
        fun c ↦ by
          rw [hsubDec]
          by_cases hwt : wt c = 0
          · simp only [Rsub, hwt, ↓reduceIte]
            exact fun _ _ ↦ ⟨Subset.rfl, fun _ _ ↦ rfl⟩
          · simp only [Rsub, hwt, ↓reduceIte]
            exact isPiTraceLocal_probeTree l' (by omega) (children c) (S.orderEmbOfFin hS c) eps
      have hmeas : ∀ (c : Fin r) V, Measurable (Rsub c V) := fun c V ↦ by
        by_cases hwt : wt c = 0
        · simp only [Rsub, hwt, ↓reduceIte]; exact measurable_const
        · simp only [Rsub, hwt, ↓reduceIte]
          exact measurable_probeTree l' (by omega) (children c) (S.orderEmbOfFin hS c) eps V
      have hcard_c : ∀ (c : Fin r) V z, (Rsub c V z).2.card ≤ V.card + treeProbeCard r l' :=
        fun c V z ↦ by
          by_cases hwt : wt c = 0
          · simp only [Rsub, hwt, ↓reduceIte]; exact Nat.le_add_right _ _
          · simp only [Rsub, hwt, ↓reduceIte]
            exact card_probeTree_le l' (by omega) (children c) _ eps V z
      have hp_nn : ∀ c : Fin r,
          0 ≤ (eps / (4 * A)) ^
            (@ite ℕ (wt c = 0) (Classical.propDecidable _) 0 (activeParamCost (children c))) :=
        fun _ ↦ by positivity
      have hp_bd : ∀ (c : Fin r) V, Inv c.val V → insert (⟨l' + 1, hl⟩, i) U ⊆ V →
          V.card ≤ (insert (⟨l' + 1, hl⟩, i) U).card +
            ∑ j : Fin c.val, treeProbeCard r l' →
          (eps / (4 * A)) ^
              (@ite ℕ (wt c = 0) (Classical.propDecidable _) 0 (activeParamCost (children c))) ≤
            (Measure.pi ν).real {z | (Rsub c V z).1 = true} := fun c V hInvV _ hVcard ↦ by
        by_cases hwt : wt c = 0
        · simp [Rsub, hwt, probReal_univ]
        · simp only [Rsub, hwt, ↓reduceIte]
          have hsum_c : ∑ _ : Fin c.val, treeProbeCard r l' = c.val * treeProbeCard r l' := by simp
          have hins_card : (insert (⟨l' + 1, hl⟩, i) U).card ≤ U.card + 1 :=
            Finset.card_insert_le _ _
          have hc_lt : c.val + 1 ≤ r := c.isLt
          have hmul : (c.val + 1) * treeProbeCard r l' ≤ r * treeProbeCard r l' :=
            Nat.mul_le_mul_right _ hc_lt
          have hV_le : V.card + treeProbeCard r l' ≤ U_max := by
            calc V.card + treeProbeCard r l'
                ≤ U.card + 1 + c.val * treeProbeCard r l' + treeProbeCard r l' := by omega
              _ = U.card + 1 + (c.val + 1) * treeProbeCard r l' := by ring
              _ ≤ U.card + (1 + r * treeProbeCard r l') := by omega
              _ = U.card + treeProbeCard r (l' + 1) := by rw [treeProbeCard_succ]
              _ ≤ U_max := hcard
          exact measureReal_pi_probeTree_ge hr1 hr hA hB hBA heps0 hepsB l' (by omega)
            (children c) (S.orderEmbOfFin hS c) V U_max (ht.1 c) hUmax (hInvV c le_rfl) hV_le
      have hseq := measureReal_pi_traceSeq_ge_inv ν r Rsub (fun _ ↦ treeProbeCard r l')
        (fun c ↦ (eps / (4 * A)) ^
          (@ite ℕ (wt c = 0) (Classical.propDecidable _) 0 (activeParamCost (children c))))
        Inv hloc hmeas hcard_c hp_nn hstep (insert (⟨l' + 1, hl⟩, i) U)
        (insert (⟨l' + 1, hl⟩, i) U).card hinv0 hp_bd le_rfl
      rw [Finset.prod_pow_eq_pow_sum] at hseq
      exact hseq
    have hm_tag : Measurable (fun node : NodeData d r_n (l' + 1) ↦
        (uncastNodeDataSucc rfl node).1) :=
      measurable_fst.comp (measurable_id :
        Measurable (uncastNodeDataSucc (d := d) (r_n := r_n) (l' := l') rfl))
    have hbr := measureReal_pi_traceBranchU_ge ν (⟨l' + 1, hl⟩, i) (probeNodeGood l' wt bt eps)
      (fun node ↦ (uncastNodeDataSucc rfl node).1)
      (isPiTraceLocal_probeTreeNext l' hl children wt eps
        (fun c i' ↦ isPiTraceLocal_probeTree l' (by omega) (children c) i' eps))
      (fun V ↦ measurable_probeNodeGood l' wt bt eps V) hm_tag
      (measurable_probeTreeNext l' hl children wt eps
        (fun c i' V ↦ measurable_probeTree l' (by omega) (children c) i' eps V))
      hpU G hq1 hq2 (by positivity)
    have hpow_eq : (eps / (4 * A)) ^ (r + 1) *
        (eps / (4 * A)) ^ (∑ c : Fin r,
          @ite ℕ (wt c = 0) (Classical.propDecidable _) 0 (activeParamCost (children c))) =
        (eps / (4 * A)) ^ (activeParamCost (.node children wt bt)) := by
      rw [← pow_add, activeParamCost_node]
    rw [probeTree_succ_eq_traceBranchU, ← hpow_eq]
    exact hbr

/-- Root-layer (`l = L - 1`) single-tree probing probability lower bound for any exponent upper
bound `P ≥ activeParamCost t`. -/
theorem measureReal_pi_probeTree_root_ge_active {d L r_n r : ℕ} {A B eps : ℝ}
    (hL : 1 ≤ L) (hr1 : 1 ≤ r) (hr : r ≤ r_n)
    (hA : 0 < A) (hB : 0 < B) (hBA : B ≤ A) (heps0 : 0 ≤ eps) (hepsB : eps ≤ B)
    (t : TargetTree d r (L - 1)) (i : Fin r_n)
    (U : Finset (Fin L × Fin r_n)) (U_max : ℕ)
    (ht : t.InRange A B) (hUmax : 4 * r * U_max ≤ r_n)
    (hpU : (⟨L - 1, by omega⟩, i) ∉ U) (hcard : U.card + L * r ^ (L - 1) ≤ U_max)
    (P : ℕ) (hP : activeParamCost t ≤ P) :
    (eps / (4 * A)) ^ P ≤
      (Measure.pi fun p : Fin L × Fin r_n ↦ nodeDataLaw d r_n r p.1.val A B).real
        {z | (probeTree (L - 1) (by omega) t i eps U z).1 = true} := by
  have hprobe_card : U.card + treeProbeCard r (L - 1) ≤ U_max :=
    le_trans (Nat.add_le_add_left ((treeProbeCard_le hr1 (L - 1)).trans_eq
      (by rw [Nat.sub_add_cancel hL])) _) hcard
  have hge := measureReal_pi_probeTree_ge hr1 hr hA hB hBA heps0 hepsB (L - 1) (by omega) t i U
    U_max ht hUmax hpU hprobe_card
  have hbase_nonneg : 0 ≤ eps / (4 * A) := by positivity
  have hbase_le_one : eps / (4 * A) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  exact (pow_le_pow_of_le_one hbase_nonneg hbase_le_one hP).trans hge

/-- Root-layer (`l = L - 1`) single-tree probing probability lower bound with explicit exponent
`L * r ^ (L - 1) * (d + 1)`. -/
theorem measureReal_pi_probeTree_root_ge {d L r_n r : ℕ} {A B eps : ℝ}
    (hd : 1 ≤ d) (hL : 1 ≤ L) (hr1 : 1 ≤ r) (hr : r ≤ r_n)
    (hA : 0 < A) (hB : 0 < B) (hBA : B ≤ A) (heps0 : 0 ≤ eps) (hepsB : eps ≤ B)
    (t : TargetTree d r (L - 1)) (i : Fin r_n)
    (U : Finset (Fin L × Fin r_n)) (U_max : ℕ)
    (ht : t.InRange A B) (hUmax : 4 * r * U_max ≤ r_n)
    (hpU : (⟨L - 1, by omega⟩, i) ∉ U) (hcard : U.card + L * r ^ (L - 1) ≤ U_max) :
    (eps / (4 * A)) ^ (L * r ^ (L - 1) * (d + 1)) ≤
      (Measure.pi fun p : Fin L × Fin r_n ↦ nodeDataLaw d r_n r p.1.val A B).real
        {z | (probeTree (L - 1) (by omega) t i eps U z).1 = true} :=
  measureReal_pi_probeTree_root_ge_active hL hr1 hr hA hB hBA heps0 hepsB t i U U_max
    ht hUmax hpU hcard (L * r ^ (L - 1) * (d + 1))
    ((activeParamCost_le_treeParamCost t).trans
      ((treeParamCost_le hd hr1 (L - 1)).trans_eq (by rw [Nat.sub_add_cancel hL])))

private lemma abs_sigmoid_sub_le (a b : ℝ) : |Real.sigmoid a - Real.sigmoid b| ≤ |a - b| := by
  have hL : LipschitzWith 1 Real.sigmoid := lipschitzWith_of_nnNorm_deriv_le
      (fun x ↦ (Real.hasDerivAt_sigmoid x).differentiableAt) fun z ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_one,
      Real.deriv_sigmoid_apply,
      abs_of_pos (mul_pos (Real.sigmoid_pos z) (sub_pos.mpr (Real.sigmoid_lt_one z)))]
    nlinarith [sq_nonneg (Real.sigmoid z - 1 / 2)]
  simpa [Real.dist_eq, NNReal.coe_one, one_mul] using hL.dist_le_mul a b

private lemma nodeDataOf_zero_uncast {d L r_n : ℕ} (w0 : WeightVec d L r_n)
    (mask : PruneMask L r_n) (hl : 0 < L) (i : Fin r_n) :
    uncastNodeDataZero rfl (nodeDataOf w0 mask (⟨0, hl⟩, i)) =
      (fun j ↦ w0 (.inputW i j), w0 (.inputB i)) := rfl

private lemma nodeDataOf_succ_uncast {d L r_n : ℕ} (w0 : WeightVec d L r_n)
    (mask : PruneMask L r_n) {l' : ℕ} (hl : l' + 1 < L) (i : Fin r_n) :
    uncastNodeDataSucc rfl (nodeDataOf w0 mask (⟨l' + 1, hl⟩, i)) =
      (mask ⟨l', by omega⟩ i,
        fun k ↦ w0 (.hiddenW ⟨l', by omega⟩ i k), w0 (.hiddenB ⟨l', by omega⟩ i)) := rfl

private lemma traceSeq_fst_eq_true_exists {ι : Type*} {β : ι → Type*} :
    ∀ (m : ℕ) (R : Fin m → Finset ι → (∀ i, β i) → Bool × Finset ι)
      (U : Finset ι) (z : ∀ i, β i),
      (traceSeq m R U z).1 = true → ∀ c : Fin m, ∃ V : Finset ι, (R c V z).1 = true
  | 0, _, _, _, _, c => Fin.elim0 c
  | m + 1, R, U, z, htrue, c => by
    have hstep : (traceSeq (m + 1) R U z).1 =
        (let res := R 0 U z; if res.1 then traceSeq m (fun c ↦ R c.succ) res.2 z
          else (false, res.2)).1 := rfl
    rw [hstep] at htrue
    dsimp only at htrue
    cases h0 : (R 0 U z).1 with
    | false => simp [h0] at htrue
    | true =>
      simp only [h0, ↓reduceIte] at htrue
      cases c using Fin.cases with
      | zero => exact ⟨U, h0⟩
      | succ c' =>
        exact traceSeq_fst_eq_true_exists m (fun c ↦ R c.succ) (R 0 U z).2 z htrue c'

private lemma evalLayerNet_pruneProj_zero {d L r_n : ℕ} (mask : PruneMask L r_n)
    (w0 : WeightVec d L r_n) (i : Fin r_n) (x : EuclideanSpace ℝ (Fin d)) :
    evalLayerNet (pruneProj mask w0) 0 i x =
      Real.sigmoid ((∑ j : Fin d, w0 (.inputW i j) * x j) + w0 (.inputB i)) := by
  rw [evalLayerNet_zero]
  simp only [pruneProj_apply, isActiveIdx_inputW, isActiveIdx_inputB, ↓reduceIte]

private lemma evalLayerNet_pruneProj_succ {d L r_n : ℕ} (mask : PruneMask L r_n)
    (w0 : WeightVec d L r_n) {l : ℕ} (hl : l < L - 1) (i : Fin r_n)
    (x : EuclideanSpace ℝ (Fin d)) :
    evalLayerNet (pruneProj mask w0) (l + 1) i x =
      Real.sigmoid ((∑ k ∈ mask ⟨l, hl⟩ i,
        w0 (.hiddenW ⟨l, hl⟩ i k) * evalLayerNet (pruneProj mask w0) l k x) +
          w0 (.hiddenB ⟨l, hl⟩ i)) := by
  rw [evalLayerNet_succ _ hl]
  simp only [pruneProj_apply, isActiveIdx_hiddenW, isActiveIdx_hiddenB, ↓reduceIte,
    decide_eq_true_eq]
  congr 2
  simp_rw [ite_mul, zero_mul, ← Finset.sum_filter]
  refine Finset.sum_congr (by ext k; simp) fun k _ ↦ rfl

/-- When `probeTree` succeeds on `(w0, mask)`, the pruned network activation
`evalLayerNet (pruneProj mask w0)` uniformly approximates `t.eval` on `closedCube d α`. -/
theorem probeTree_true_implies_eval_close {d L r_n r : ℕ} {α B eps : ℝ}
    (hα : 1 ≤ α) (hB : 1 ≤ B) (heps : 0 ≤ eps)
    (w0 : WeightVec d L r_n) (mask : PruneMask L r_n)
    (hw0 : ∀ (l' : Fin (L - 1)) (a k : Fin r_n), |w0 (.hiddenW l' a k)| ≤ B) :
    ∀ (l : ℕ) (hl : l < L) (t : TargetTree d r l) (i : Fin r_n)
      (U : Finset (Fin L × Fin r_n)),
      (probeTree l hl t i eps U (fun p ↦ nodeDataOf w0 mask p)).1 = true →
      ∀ x ∈ closedCube d α,
        |evalLayerNet (pruneProj mask w0) l i x - t.eval x| ≤
          (d + 1 : ℝ) * α * (2 * (r : ℝ) + 1) ^ l * B ^ l * eps
  | 0, hl, .leaf wt bt, i, U, htrue, x, hx => by
    rw [probeTree, traceBranch_eq_ite] at htrue
    dsimp only at htrue
    by_cases hpU : (⟨0, hl⟩, i) ∈ U
    · simp [hpU] at htrue
    · simp only [hpU, ↓reduceIte] at htrue
      by_cases hgd : probeLeafGood wt bt eps (nodeDataOf w0 mask (⟨0, hl⟩, i)) = true
      · have hgd' : (∀ j : Fin d, |w0 (.inputW i j) - wt j| ≤ eps) ∧
            |w0 (.inputB i) - bt| ≤ eps := by
          simpa only [probeLeafGood, propBool_eq_true_iff, nodeDataOf_zero_uncast] using hgd
        rw [evalLayerNet_pruneProj_zero, TargetTree.eval_leaf, pow_zero, pow_zero, mul_one, mul_one]
        refine (abs_sigmoid_sub_le _ _).trans ?_
        have hx' := mem_closedCube_iff_abs_le.mp hx
        have hrew : (∑ j : Fin d, w0 (.inputW i j) * x j) + w0 (.inputB i) -
            ((∑ j : Fin d, wt j * x j) + bt) =
            (∑ j : Fin d, (w0 (.inputW i j) - wt j) * x j) + (w0 (.inputB i) - bt) := by
          simp_rw [sub_mul, Finset.sum_sub_distrib]; ring
        rw [hrew]
        have hsum : |∑ j : Fin d, (w0 (.inputW i j) - wt j) * x j| ≤ (d : ℝ) * α * eps := by
          calc |∑ j : Fin d, (w0 (.inputW i j) - wt j) * x j|
              ≤ ∑ j : Fin d, |(w0 (.inputW i j) - wt j) * x j| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _ : Fin d, eps * α := Finset.sum_le_sum fun j _ ↦ by
                rw [abs_mul]
                exact mul_le_mul (hgd'.1 j) (hx' j) (abs_nonneg _) heps
            _ = (d : ℝ) * α * eps := by simp; ring
        have hb : |w0 (.inputB i) - bt| ≤ α * eps :=
          hgd'.2.trans (le_mul_of_one_le_left heps hα)
        exact (abs_add_le _ _).trans (by linarith)
      · simp [hgd] at htrue
  | l' + 1, hl, .node children wt bt, i, U, htrue, x, hx => by
    rw [probeTree, traceBranchU_def, traceBranch_eq_ite] at htrue
    dsimp only at htrue
    by_cases hpU : (⟨l' + 1, hl⟩, i) ∈ U
    · simp [hpU] at htrue
    · simp only [hpU, ↓reduceIte] at htrue
      by_cases hgd : probeNodeGood l' wt bt eps U (nodeDataOf w0 mask (⟨l' + 1, hl⟩, i)) = true
      · simp only [hgd, ↓reduceIte] at htrue
        have hgd' : ∃ hS : (mask ⟨l', by omega⟩ i).card = r,
            Disjoint (mask ⟨l', by omega⟩ i) (usedAtLayer U l') ∧
            |w0 (.hiddenB ⟨l', by omega⟩ i) - bt| ≤ eps ∧
            ∀ c : Fin r,
              |w0 (.hiddenW ⟨l', by omega⟩ i ((mask ⟨l', by omega⟩ i).orderEmbOfFin hS c)) -
                wt c| ≤ eps := by
          simpa only [probeNodeGood, propBool_eq_true_iff, nodeDataOf_succ_uncast] using hgd
        obtain ⟨hS, _, hbt, hwt⟩ := hgd'
        have hlt : l' < L - 1 := by omega
        let S := mask ⟨l', hlt⟩ i
        have hS' : S.card = r := hS
        let emb := S.orderEmbOfFin hS'
        rw [nodeDataOf_succ_uncast] at htrue
        simp only [hS, ↓reduceDIte] at htrue
        have hsub_true := traceSeq_fst_eq_true_exists r _ _ _ htrue
        have hsum_emb : ∑ k ∈ S, w0 (.hiddenW ⟨l', hlt⟩ i k) *
              evalLayerNet (pruneProj mask w0) l' k x =
            ∑ c : Fin r, w0 (.hiddenW ⟨l', hlt⟩ i (emb c)) *
              evalLayerNet (pruneProj mask w0) l' (emb c) x := by
          have himg : Finset.image emb Finset.univ = S := Finset.image_orderEmbOfFin_univ S hS'
          rw [← himg, Finset.sum_image (fun a _ b _ hab ↦ emb.injective hab)]
        rw [evalLayerNet_pruneProj_succ mask w0 hlt, TargetTree.eval_node, hsum_emb]
        refine (abs_sigmoid_sub_le _ _).trans ?_
        have hrew : (∑ c : Fin r, w0 (.hiddenW ⟨l', hlt⟩ i (emb c)) *
                evalLayerNet (pruneProj mask w0) l' (emb c) x) + w0 (.hiddenB ⟨l', hlt⟩ i) -
              ((∑ c : Fin r, wt c * (children c).eval x) + bt) =
            (∑ c : Fin r,
              ((w0 (.hiddenW ⟨l', hlt⟩ i (emb c)) - wt c) * (children c).eval x +
                w0 (.hiddenW ⟨l', hlt⟩ i (emb c)) *
                  (evalLayerNet (pruneProj mask w0) l' (emb c) x - (children c).eval x))) +
              (w0 (.hiddenB ⟨l', hlt⟩ i) - bt) := by
          rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl fun c _ ↦ by ring
        rw [hrew]
        have hterm : ∀ c : Fin r,
            |(w0 (.hiddenW ⟨l', hlt⟩ i (emb c)) - wt c) * (children c).eval x +
              w0 (.hiddenW ⟨l', hlt⟩ i (emb c)) *
                (evalLayerNet (pruneProj mask w0) l' (emb c) x - (children c).eval x)| ≤
              eps + B * ((d + 1 : ℝ) * α * (2 * (r : ℝ) + 1) ^ l' * B ^ l' * eps) := fun c ↦ by
          by_cases hwc : wt c = 0
          · have hrew_zero : (w0 (.hiddenW ⟨l', hlt⟩ i (emb c)) - wt c) * (children c).eval x +
                w0 (.hiddenW ⟨l', hlt⟩ i (emb c)) *
                  (evalLayerNet (pruneProj mask w0) l' (emb c) x - (children c).eval x) =
                w0 (.hiddenW ⟨l', hlt⟩ i (emb c)) *
                  evalLayerNet (pruneProj mask w0) l' (emb c) x := by
              rw [hwc]; ring
            rw [hrew_zero, abs_mul]
            have hw0_le : |w0 (.hiddenW ⟨l', hlt⟩ i (emb c))| ≤ eps := by
              simpa [hwc] using hwt c
            have heval_le : |evalLayerNet (pruneProj mask w0) l' (emb c) x| ≤ 1 := by
              rw [← TargetTree.eval_unrollWeightVec (pruneProj mask w0) l' (by omega) (emb c) x]
              exact (unrollWeightVec (pruneProj mask w0) l' (by omega) (emb c)).abs_eval_le_one x
            have hle_eps : |w0 (.hiddenW ⟨l', hlt⟩ i (emb c))| *
                |evalLayerNet (pruneProj mask w0) l' (emb c) x| ≤ eps :=
              (mul_le_mul hw0_le heval_le (abs_nonneg _) heps).trans_eq (mul_one eps)
            have hα0 : 0 ≤ α := by linarith
            have hB0 : 0 ≤ B := by linarith
            have htail_nn : 0 ≤ B * ((d + 1 : ℝ) * α * (2 * (r : ℝ) + 1) ^ l' * B ^ l' * eps) := by
              positivity
            linarith
          · obtain ⟨V, hVc⟩ := hsub_true c
            simp only [hwc, ↓reduceIte] at hVc
            have hchild_c := probeTree_true_implies_eval_close hα hB heps w0 mask hw0 l' (by omega)
              (children c) (emb c) V hVc x hx
            have hterm1 : |(w0 (.hiddenW ⟨l', hlt⟩ i (emb c)) - wt c) * (children c).eval x| ≤
                eps := by
              rw [abs_mul]
              exact (mul_le_mul (hwt c) ((children c).abs_eval_le_one x) (abs_nonneg _)
                heps).trans_eq (mul_one eps)
            have hterm2 : |w0 (.hiddenW ⟨l', hlt⟩ i (emb c)) *
                  (evalLayerNet (pruneProj mask w0) l' (emb c) x - (children c).eval x)| ≤
                B * ((d + 1 : ℝ) * α * (2 * (r : ℝ) + 1) ^ l' * B ^ l' * eps) := by
              rw [abs_mul]
              exact mul_le_mul (hw0 ⟨l', hlt⟩ i (emb c)) hchild_c (abs_nonneg _) (by linarith)
            exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
        have hsum_le : |∑ c : Fin r,
              ((w0 (.hiddenW ⟨l', hlt⟩ i (emb c)) - wt c) * (children c).eval x +
                w0 (.hiddenW ⟨l', hlt⟩ i (emb c)) *
                  (evalLayerNet (pruneProj mask w0) l' (emb c) x - (children c).eval x))| ≤
            (r : ℝ) * eps + (r : ℝ) * ((d + 1 : ℝ) * α * (2 * (r : ℝ) + 1) ^ l' *
              B ^ (l' + 1) * eps) := by
          calc |∑ c : Fin r, _|
              ≤ ∑ c : Fin r, |(w0 (.hiddenW ⟨l', hlt⟩ i (emb c)) - wt c) * (children c).eval x +
                  w0 (.hiddenW ⟨l', hlt⟩ i (emb c)) *
                    (evalLayerNet (pruneProj mask w0) l' (emb c) x - (children c).eval x)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _ : Fin r, (eps + B * ((d + 1 : ℝ) * α * (2 * (r : ℝ) + 1) ^ l' *
                  B ^ l' * eps)) := Finset.sum_le_sum fun c _ ↦ hterm c
            _ = (r : ℝ) * eps + (r : ℝ) * ((d + 1 : ℝ) * α * (2 * (r : ℝ) + 1) ^ l' *
                  B ^ (l' + 1) * eps) := by
                rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, pow_succ]; ring
        have hscale_one : 1 ≤ (d + 1 : ℝ) * α * (2 * (r : ℝ) + 1) ^ l' * B ^ (l' + 1) := by
          have h1 : (1 : ℝ) ≤ (d + 1 : ℝ) := by linarith [show (0 : ℝ) ≤ d from Nat.cast_nonneg d]
          have h2 : (1 : ℝ) ≤ (2 * (r : ℝ) + 1) ^ l' :=
            one_le_pow₀ (by linarith [show (0 : ℝ) ≤ r from Nat.cast_nonneg r])
          have h3 : (1 : ℝ) ≤ B ^ (l' + 1) := one_le_pow₀ hB
          calc (1 : ℝ) = 1 * 1 * 1 * 1 := by norm_num
            _ ≤ (d + 1 : ℝ) * α * (2 * (r : ℝ) + 1) ^ l' * B ^ (l' + 1) :=
                mul_le_mul (mul_le_mul (mul_le_mul h1 hα zero_le_one (by linarith)) h2
                  zero_le_one (by positivity)) h3 zero_le_one (by positivity)
        have hbias_sum : ((r : ℝ) + 1) * eps ≤
            ((r : ℝ) + 1) * ((d + 1 : ℝ) * α * (2 * (r : ℝ) + 1) ^ l' * B ^ (l' + 1) * eps) := by
          have h1 : eps ≤ (d + 1 : ℝ) * α * (2 * (r : ℝ) + 1) ^ l' * B ^ (l' + 1) * eps := by
            simpa using mul_le_mul_of_nonneg_right hscale_one heps
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
        calc _ ≤ (r : ℝ) * eps + (r : ℝ) * ((d + 1 : ℝ) * α * (2 * (r : ℝ) + 1) ^ l' *
                B ^ (l' + 1) * eps) + eps := (abs_add_le _ _).trans (add_le_add hsum_le hbt)
          _ = ((r : ℝ) + 1) * eps + (r : ℝ) * ((d + 1 : ℝ) * α * (2 * (r : ℝ) + 1) ^ l' *
                B ^ (l' + 1) * eps) := by ring
          _ ≤ ((r : ℝ) + 1) * ((d + 1 : ℝ) * α * (2 * (r : ℝ) + 1) ^ l' * B ^ (l' + 1) * eps) +
                (r : ℝ) * ((d + 1 : ℝ) * α * (2 * (r : ℝ) + 1) ^ l' * B ^ (l' + 1) * eps) :=
              add_le_add hbias_sum le_rfl
          _ = (d + 1 : ℝ) * α * (2 * (r : ℝ) + 1) ^ (l' + 1) * B ^ (l' + 1) * eps := by
              rw [pow_succ]; ring
      · simp [hgd] at htrue

end ProbeTree

end Papers.arxiv_2608_25743
