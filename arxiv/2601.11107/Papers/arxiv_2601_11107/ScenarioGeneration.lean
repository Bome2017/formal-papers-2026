module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xiaoyue Liu, Walid Klibi, Benoit Montreuil,
"Modular and Mobile Capacity Planning for Hyperconnected Supply Chain Networks",
arXiv:2601.11107 (v1), https://arxiv.org/abs/2601.11107. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2601_11107.ScenarioTree
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

/-!
# Canonical Scenario-Tree Constructors and Uncertainty Generation Formulas

This module formalizes the canonical deterministic and uniform-branching scenario-tree instances
together with the stochastic demand and supply-disruption generation formulas under standard Lean
axioms for *Modular and Mobile Capacity Planning for Hyperconnected Supply Chain Networks*
(`arXiv:2601.11107v1`).

## Main declarations

- **Canonical scenario-tree constructors**:
  - `Papers.arxiv_2601_11107.deterministicChain`: deterministic `T`-stage chain with one node per
    stage and unit probabilities.
  - `Papers.arxiv_2601_11107.uniformBranchingTree`: `T`-stage uniform `b`-ary scenario tree with
    transition probability `1 / b`, stage cardinality `b ^ t.val`
    (`card_stageNodes_uniformBranchingTree`), leaf cardinality `b ^ (T - 1)`
    (`card_leafNodes_uniformBranchingTree`), and benchmark leaf counts `16`, `1024`, `65536`, and
    `4194304` for `b = 4` and `T = 3, 6, 9, 12`.
- **Uncertainty generation formulas**:
  - `Papers.arxiv_2601_11107.realizedDemand` and `stageDemandVar`: multiplicative demand
    realization and quadratic horizon-accumulating variance `((t - 1 : ℕ) : ℝ) ^ 2 * σ ^ 2`.
  - `Papers.arxiv_2601_11107.nominalFacilityRate`, `effectiveProductionRate`, and
    `disruptionInterval`: nominal module production rate, multiplicative disruption scaling, and
    four-regime disruption severity interval map on `ℕ` with unit-interval bounds, antitonicity,
    and strict severity drops across regimes `0, 1, 2, 3`.

## Source correspondence

- **Appendix D.7, Section 5.2, &
  Appendix F.2**: `uniformBranchingTree`,
  `card_stageNodes_uniformBranchingTree`, `card_leafNodes_uniformBranchingTree`,
  `card_leafNodes_uniformBranchingTree_three_four`, `card_leafNodes_uniformBranchingTree_six_four`,
  `card_leafNodes_uniformBranchingTree_nine_four`, and
  `card_leafNodes_uniformBranchingTree_twelve_four`.
- **Appendix E**: `realizedDemand`, `stageDemandVar`,
  `stageDemandVar_mono_stage`, `stageDemandVar_mono_sigma`, `nominalFacilityRate`,
  `effectiveProductionRate`, `disruptionInterval`, `disruptionInterval_antitone`, and
  `disruptionInterval_strictAnti_regimes`.
- **Appendix G**: `deterministicChain`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2601_11107

@[expose] public section

section CanonicalTrees

/-- Deterministic `T`-stage scenario chain with a single node at each stage `t : Fin T`, root `0`,
and probability `1` at every node. -/
def deterministicChain (T : ℕ) [NeZero T] : ScenarioTree T (Fin T) where
  stage t := t
  root := 0
  parent t := if t.val = 0 then 0 else ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩
  prob _ := 1
  transProb t ν := if ν.val = t.val + 1 then 1 else 0
  stage_root := rfl
  stage_eq_zero_iff _ := Iff.rfl
  parent_root := by simp
  stage_parent t ht := by
    have hval : t.val ≠ 0 := Fin.val_ne_of_ne ht
    simp only [hval, ↓reduceIte]
    omega
  children_nonempty t ht := by
    refine ⟨⟨t.val + 1, ht⟩, ?_, ?_⟩
    · intro h0
      have := congrArg Fin.val h0
      simp at this
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
  prob_root := rfl
  transProb_nonneg _ _ := by
    split_ifs <;> norm_num
  transProb_eq_zero_of_not_child t ν hnot := by
    split_ifs with hsucc
    · exfalso
      apply hnot
      refine ⟨?_, ?_⟩
      · intro h0
        rw [h0, Fin.val_zero] at hsucc
        omega
      · ext
        simp [hsucc]
    · rfl
  sum_transProb_children t ht := by
    let ν₀ : Fin T := ⟨t.val + 1, ht⟩
    have hcongr : ∀ ν : Fin T, (if ν.val = t.val + 1 then (1 : ℝ) else 0) =
        if ν = ν₀ then 1 else 0 := by
      intro ν
      by_cases h : ν = ν₀
      · subst h
        simp [ν₀]
      · have hval : ν.val ≠ t.val + 1 := by
          intro hv
          apply h
          ext
          exact hv
        simp [h, hval]
    simp [hcongr]
  prob_eq_mul_transProb ν hν := by
    have hnz : ν.val ≠ 0 := Fin.val_ne_of_ne hν
    have hsucc : ν.val = (ν.val - 1) + 1 := by omega
    simp [hnz, ← hsucc]

@[simp, grind =]
theorem stage_deterministicChain {T : ℕ} [NeZero T] (t : Fin T) :
    (deterministicChain T).stage t = t :=
  rfl

@[simp, grind =]
theorem root_deterministicChain (T : ℕ) [NeZero T] :
    (deterministicChain T).root = 0 :=
  rfl

@[simp, grind =]
theorem prob_deterministicChain {T : ℕ} [NeZero T] (t : Fin T) :
    (deterministicChain T).prob t = 1 :=
  rfl

/-- For every non-root stage `t ≠ 0`, the parent of `t` in `deterministicChain T` has value
`t.val - 1`. -/
theorem parent_deterministicChain_of_ne_zero {T : ℕ} [NeZero T] {t : Fin T} (ht : t ≠ 0) :
    (deterministicChain T).parent t =
      ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ := by
  have hval : t.val ≠ 0 := Fin.val_ne_of_ne ht
  change (if t.val = 0 then (0 : Fin T) else ⟨t.val - 1, _⟩) = _
  simp only [hval, ↓reduceIte]

/-- Each stage of `deterministicChain T` has cardinality `1`. -/
theorem card_stageNodes_deterministicChain {T : ℕ} [NeZero T] (t : Fin T) :
    ((deterministicChain T).stageNodes t).card = 1 := by
  have heq : (deterministicChain T).stageNodes t = {t} := by
    ext s
    simp
  rw [heq, Finset.card_singleton]

/-- `deterministicChain T` has exactly `1` leaf scenario. -/
theorem card_leafNodes_deterministicChain (T : ℕ) [NeZero T] :
    (deterministicChain T).leafNodes.card = 1 := by
  rw [ScenarioTree.leafNodes_eq_stageNodes_last]
  exact card_stageNodes_deterministicChain _

/-- Root node of the uniform `b`-branching `T`-stage tree, carrying the unique empty history on
`Fin (0 : Fin T).val`. -/
private abbrev uniformRoot (T b : ℕ) [NeZero T] : Σ t : Fin T, Fin t.val → Fin b :=
  ⟨0, fun i ↦ (Nat.not_lt_zero i.val (by simpa using i.isLt)).elim⟩

/-- Parent map on `Σ t : Fin T, Fin t.val → Fin b`, restricting a non-root history
`Fin t.val → Fin b` to its stage-`(t - 1)` prefix. -/
private abbrev uniformParent (T b : ℕ) [NeZero T]
    (x : Σ t : Fin T, Fin t.val → Fin b) : Σ t : Fin T, Fin t.val → Fin b :=
  if x.1 = 0 then x
  else
    ⟨⟨x.1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) x.1.isLt⟩,
      fun i ↦ x.2 ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩⟩

/-- Child constructor appending branch choice `c : Fin b` to a non-leaf node `x`. -/
private def uniformChild {T b : ℕ}
    (x : Σ t : Fin T, Fin t.val → Fin b) (ht : x.1.val + 1 < T) (c : Fin b) :
    Σ t : Fin T, Fin t.val → Fin b :=
  ⟨⟨x.1.val + 1, ht⟩, fun i ↦ if hi : i.val < x.1.val then x.2 ⟨i.val, hi⟩ else c⟩

private lemma uniform_eq_root_of_fst_eq_zero {T b : ℕ} [NeZero T]
    {x : Σ t : Fin T, Fin t.val → Fin b} (hx : x.1 = 0) :
    x = uniformRoot T b := by
  rcases x with ⟨t, f⟩
  dsimp only at hx
  subst hx
  unfold uniformRoot
  congr 1
  funext i
  exact (Nat.not_lt_zero i.val (by simpa using i.isLt)).elim

private lemma uniformChild_ne_root {T b : ℕ} [NeZero T]
    (x : Σ t : Fin T, Fin t.val → Fin b) (ht : x.1.val + 1 < T) (c : Fin b) :
    uniformChild x ht c ≠ uniformRoot T b := by
  intro h
  have h1 := congrArg (fun z ↦ z.1.val) h
  simp [uniformChild] at h1

private lemma uniformParent_uniformChild {T b : ℕ} [NeZero T]
    (x : Σ t : Fin T, Fin t.val → Fin b) (ht : x.1.val + 1 < T) (c : Fin b) :
    uniformParent T b (uniformChild x ht c) = x := by
  rcases x with ⟨t, f⟩
  have hnz : (⟨t.val + 1, ht⟩ : Fin T) ≠ 0 := by
    intro h0
    have := congrArg Fin.val h0
    simp at this
  unfold uniformParent uniformChild
  simp only [hnz, ↓reduceIte]
  ext
  · rfl
  · refine heq_of_eq ?_
    funext j
    simp

private lemma uniformChild_injective {T b : ℕ}
    (x : Σ t : Fin T, Fin t.val → Fin b) (ht : x.1.val + 1 < T) :
    Function.Injective (uniformChild x ht) := by
  intro c₁ c₂ heq
  have hfn : (fun i : Fin (x.1.val + 1) ↦
      if hi : i.val < x.1.val then x.2 ⟨i.val, hi⟩ else c₁) =
      (fun i : Fin (x.1.val + 1) ↦
      if hi : i.val < x.1.val then x.2 ⟨i.val, hi⟩ else c₂) :=
    eq_of_heq (Sigma.mk.inj heq).2
  have hval := congr_fun hfn ⟨x.1.val, Nat.lt_succ_self _⟩
  simpa using hval

private lemma exists_uniformChild_of_parent {T b : ℕ} [NeZero T]
    {x ν : Σ t : Fin T, Fin t.val → Fin b} (ht : x.1.val + 1 < T)
    (hν_ne : ν ≠ uniformRoot T b) (hpar : uniformParent T b ν = x) :
    ∃ c : Fin b, uniformChild x ht c = ν := by
  have hν1_ne : ν.1 ≠ 0 := fun h0 ↦ hν_ne (uniform_eq_root_of_fst_eq_zero h0)
  have hν1_pos : 0 < ν.1.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hν1_ne)
  unfold uniformParent at hpar
  simp only [hν1_ne, ↓reduceIte] at hpar
  rcases ν with ⟨s, g⟩
  rcases x with ⟨t, f⟩
  dsimp only at ht hν1_pos hpar
  have hs_sub : s.val - 1 = t.val := by
    have := congrArg (fun z ↦ z.1.val) hpar
    simpa using this
  have hs_val : s.val = t.val + 1 := by omega
  have hs_eq : (⟨t.val + 1, ht⟩ : Fin T) = s := by
    ext
    exact hs_val.symm
  subst hs_eq
  refine ⟨g ⟨t.val, Nat.lt_succ_self _⟩, ?_⟩
  have hf_eq : (fun i : Fin t.val ↦
      g ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le (t.val + 1) 1)⟩) = f :=
    eq_of_heq (Sigma.mk.inj hpar).2
  unfold uniformChild
  dsimp only
  congr 1
  funext i
  split_ifs with hi
  · rw [← hf_eq]
  · congr 1
    ext
    dsimp only
    have hi_lt : i.val < t.val + 1 := i.isLt
    omega

/-- Canonical `T`-stage scenario tree with uniform branching factor `b` per stage and uniform
conditional transition probability `1 / (b : ℝ)` to each of the `b` children of every non-leaf
node. -/
noncomputable def uniformBranchingTree (T b : ℕ) [NeZero T] [NeZero b] :
    ScenarioTree T (Σ t : Fin T, Fin t.val → Fin b) where
  stage x := x.1
  root := ⟨0, fun i ↦ (Nat.not_lt_zero i.val (by simpa using i.isLt)).elim⟩
  parent x :=
    if x.1 = 0 then x
    else
      ⟨⟨x.1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) x.1.isLt⟩,
        fun i ↦ x.2 ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩⟩
  prob x := (1 / (b : ℝ)) ^ x.1.val
  transProb x ν :=
    @ite ℝ
      (ν ≠ ⟨0, fun i ↦ (Nat.not_lt_zero i.val (by simpa using i.isLt)).elim⟩ ∧
        (if ν.1 = 0 then ν
         else
           ⟨⟨ν.1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) ν.1.isLt⟩,
             fun i ↦ ν.2 ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩⟩) = x)
      (Classical.propDecidable _) (1 / (b : ℝ)) 0
  stage_root := rfl
  stage_eq_zero_iff x := by
    constructor
    · exact uniform_eq_root_of_fst_eq_zero
    · rintro rfl
      rfl
  parent_root := by
    simp
  stage_parent x hx := by
    have hx0 : x.1 ≠ 0 := fun h0 ↦ hx (uniform_eq_root_of_fst_eq_zero h0)
    have hpos : 0 < x.1.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hx0)
    simp only [hx0, ↓reduceIte]
    omega
  children_nonempty x ht := by
    exact ⟨uniformChild x ht 0, uniformChild_ne_root x ht 0, uniformParent_uniformChild x ht 0⟩
  prob_root := by
    simp
  transProb_nonneg _ _ := by
    split_ifs <;> positivity
  transProb_eq_zero_of_not_child x ν hnot := by
    simp only [hnot, ↓reduceIte]
  sum_transProb_children x ht := by
    classical
    let emb : Fin b ↪ (Σ t : Fin T, Fin t.val → Fin b) :=
      ⟨uniformChild x ht, uniformChild_injective x ht⟩
    have hfilter :
        Finset.univ.filter (fun ν ↦ ν ≠ uniformRoot T b ∧ uniformParent T b ν = x) =
          Finset.univ.map emb := by
      ext ν
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
      constructor
      · rintro ⟨hne, hpar⟩
        obtain ⟨c, hc⟩ := exists_uniformChild_of_parent ht hne hpar
        exact ⟨c, hc⟩
      · rintro ⟨c, rfl⟩
        exact ⟨uniformChild_ne_root x ht c, uniformParent_uniformChild x ht c⟩
    have hb : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne b)
    calc
      (∑ ν : Σ t : Fin T, Fin t.val → Fin b,
          @ite ℝ (ν ≠ uniformRoot T b ∧ uniformParent T b ν = x) (Classical.propDecidable _)
            (1 / (b : ℝ)) 0)
          = ∑ ν : Σ t : Fin T, Fin t.val → Fin b,
              if ν ≠ uniformRoot T b ∧ uniformParent T b ν = x then (1 / (b : ℝ)) else 0 := by
            refine Finset.sum_congr rfl fun ν _ ↦ ?_
            congr
      _ = ∑ ν ∈ Finset.univ.filter (fun ν ↦ ν ≠ uniformRoot T b ∧ uniformParent T b ν = x),
            (1 / (b : ℝ)) := by
          rw [Finset.sum_filter]
      _ = ∑ ν ∈ Finset.univ.map emb, (1 / (b : ℝ)) := by rw [hfilter]
      _ = ∑ _c : Fin b, (1 / (b : ℝ)) := by rw [Finset.sum_map]
      _ = (b : ℝ) * (1 / (b : ℝ)) := by simp
      _ = 1 := mul_one_div_cancel hb
  prob_eq_mul_transProb ν hν := by
    have hν0 : ν.1 ≠ 0 := fun h0 ↦ hν (uniform_eq_root_of_fst_eq_zero h0)
    have hpos : 0 < ν.1.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hν0)
    simp only [hν0, ne_eq, hν, not_false_eq_true, eq_self, and_true, ↓reduceIte]
    rw [← pow_succ]
    congr 1
    omega

@[simp, grind =]
theorem stage_uniformBranchingTree {T b : ℕ} [NeZero T] [NeZero b]
    (x : Σ t : Fin T, Fin t.val → Fin b) :
    (uniformBranchingTree T b).stage x = x.1 :=
  rfl

@[simp, grind =]
theorem prob_uniformBranchingTree {T b : ℕ} [NeZero T] [NeZero b]
    (x : Σ t : Fin T, Fin t.val → Fin b) :
    (uniformBranchingTree T b).prob x = (1 / (b : ℝ)) ^ x.1.val :=
  rfl

/-- Every node in `uniformBranchingTree T b` has strictly positive unconditional probability. -/
theorem prob_pos_uniformBranchingTree {T b : ℕ} [NeZero T] [NeZero b]
    (x : Σ t : Fin T, Fin t.val → Fin b) :
    0 < (uniformBranchingTree T b).prob x := by
  rw [prob_uniformBranchingTree]
  have hb : (0 : ℝ) < b := Nat.cast_pos.2 (NeZero.pos b)
  positivity

/-- Every child transition in `uniformBranchingTree T b` has conditional probability `1 / b`. -/
theorem transProb_uniformBranchingTree_of_mem_children {T b : ℕ} [NeZero T] [NeZero b]
    {x ν : Σ t : Fin T, Fin t.val → Fin b}
    (hν : ν ∈ (uniformBranchingTree T b).children x) :
    (uniformBranchingTree T b).transProb x ν = 1 / (b : ℝ) := by
  rw [ScenarioTree.mem_children_iff] at hν
  dsimp only [uniformBranchingTree] at hν ⊢
  simp only [ne_eq, hν.1, hν.2, not_false_eq_true, and_self, ↓reduceIte]

/-- Every non-leaf node in `uniformBranchingTree T b` has exactly `b` children. -/
theorem card_children_uniformBranchingTree {T b : ℕ} [NeZero T] [NeZero b]
    (x : Σ t : Fin T, Fin t.val → Fin b) (ht : x.1.val + 1 < T) :
    ((uniformBranchingTree T b).children x).card = b := by
  let emb : Fin b ↪ (Σ t : Fin T, Fin t.val → Fin b) :=
    ⟨uniformChild x ht, uniformChild_injective x ht⟩
  have heq : (uniformBranchingTree T b).children x = Finset.univ.map emb := by
    ext ν
    simp only [ScenarioTree.mem_children_iff, Finset.mem_map, Finset.mem_univ, true_and, emb]
    constructor
    · rintro ⟨hne, hpar⟩
      exact exists_uniformChild_of_parent ht hne hpar
    · rintro ⟨c, rfl⟩
      exact ⟨uniformChild_ne_root x ht c, uniformParent_uniformChild x ht c⟩
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Stage `t` of `uniformBranchingTree T b` contains exactly `b ^ t.val` nodes. -/
theorem card_stageNodes_uniformBranchingTree (T b : ℕ) [NeZero T] [NeZero b] (t : Fin T) :
    ((uniformBranchingTree T b).stageNodes t).card = b ^ t.val := by
  let emb : (Fin t.val → Fin b) ↪ (Σ s : Fin T, Fin s.val → Fin b) :=
    ⟨fun f ↦ ⟨t, f⟩, fun f₁ f₂ h ↦ eq_of_heq (Sigma.mk.inj h).2⟩
  have heq : (uniformBranchingTree T b).stageNodes t = Finset.univ.map emb := by
    ext ⟨s, f⟩
    simp only [ScenarioTree.mem_stageNodes_iff, stage_uniformBranchingTree, Finset.mem_map,
      Finset.mem_univ, true_and, emb]
    constructor
    · rintro rfl
      exact ⟨f, rfl⟩
    · rintro ⟨g, hg⟩
      exact (Sigma.mk.inj hg).1.symm
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- The uniform `b`-ary `T`-stage scenario tree has `b ^ (T - 1)` leaf scenarios. -/
theorem card_leafNodes_uniformBranchingTree (T b : ℕ) [NeZero T] [NeZero b] :
    (uniformBranchingTree T b).leafNodes.card = b ^ (T - 1) := by
  rw [ScenarioTree.leafNodes_eq_stageNodes_last, card_stageNodes_uniformBranchingTree]

/-- Benchmark scenario count for `T = 3` periods and branching factor `b = 4`: `16` scenarios. -/
theorem card_leafNodes_uniformBranchingTree_three_four :
    (uniformBranchingTree 3 4).leafNodes.card = 16 := by
  rw [card_leafNodes_uniformBranchingTree]
  norm_num

/-- Benchmark scenario count for `T = 6` periods and branching factor `b = 4`: `1024` scenarios. -/
theorem card_leafNodes_uniformBranchingTree_six_four :
    (uniformBranchingTree 6 4).leafNodes.card = 1024 := by
  rw [card_leafNodes_uniformBranchingTree]
  norm_num

/-- Benchmark scenario count for `T = 9` periods and branching factor `b = 4`: `65536` scenarios. -/
theorem card_leafNodes_uniformBranchingTree_nine_four :
    (uniformBranchingTree 9 4).leafNodes.card = 65536 := by
  rw [card_leafNodes_uniformBranchingTree]
  norm_num

/-- Benchmark scenario count for `T = 12` periods and branching factor `b = 4`:
`4194304` scenarios. -/
theorem card_leafNodes_uniformBranchingTree_twelve_four :
    (uniformBranchingTree 12 4).leafNodes.card = 4194304 := by
  rw [card_leafNodes_uniformBranchingTree]
  norm_num

end CanonicalTrees

section UncertaintyGeneration

/-- Stochastic demand realization `D_{it} * ξ_t` obtained by scaling nominal demand `nominal` by
multiplicative shock `ξ`. -/
def realizedDemand (nominal ξ : ℝ) : ℝ :=
  nominal * ξ

theorem realizedDemand_def : realizedDemand = fun nominal ξ ↦ nominal * ξ :=
  rfl

@[simp, grind =]
theorem realizedDemand_apply (nominal ξ : ℝ) : realizedDemand nominal ξ = nominal * ξ :=
  rfl

/-- Nonnegativity of realized demand under nonnegative nominal forecast and nonnegative shock. -/
theorem realizedDemand_nonneg {nominal ξ : ℝ} (hn : 0 ≤ nominal) (hξ : 0 ≤ ξ) :
    0 ≤ realizedDemand nominal ξ :=
  mul_nonneg hn hξ

/-- Stage-`t` demand-shock variance `((t - 1 : ℕ) : ℝ) ^ 2 * σ ^ 2` for `1`-indexed period `t` and
base standard deviation parameter `σ`. -/
def stageDemandVar (t : ℕ) (σ : ℝ) : ℝ :=
  ((t - 1 : ℕ) : ℝ) ^ 2 * σ ^ 2

theorem stageDemandVar_def :
    stageDemandVar = fun (t : ℕ) (σ : ℝ) ↦ ((t - 1 : ℕ) : ℝ) ^ 2 * σ ^ 2 :=
  rfl

@[simp, grind =]
theorem stageDemandVar_apply (t : ℕ) (σ : ℝ) :
    stageDemandVar t σ = ((t - 1 : ℕ) : ℝ) ^ 2 * σ ^ 2 :=
  rfl

/-- Stage-`1` demand variance vanishes (initial-stage demand is deterministic). -/
theorem stageDemandVar_one (σ : ℝ) : stageDemandVar 1 σ = 0 := by
  simp

/-- Demand variance vanishes when the volatility parameter `σ` is `0`. -/
theorem stageDemandVar_zero_right (t : ℕ) : stageDemandVar t 0 = 0 := by
  simp

/-- Stage-`t` demand variance is always nonnegative. -/
theorem stageDemandVar_nonneg (t : ℕ) (σ : ℝ) : 0 ≤ stageDemandVar t σ := by
  rw [stageDemandVar_apply]
  positivity

/-- For `1 ≤ t`, `stageDemandVar t σ` coincides with `((t : ℝ) - 1) ^ 2 * σ ^ 2`. -/
theorem stageDemandVar_eq_sub_sq {t : ℕ} (ht : 1 ≤ t) (σ : ℝ) :
    stageDemandVar t σ = ((t : ℝ) - 1) ^ 2 * σ ^ 2 := by
  rw [stageDemandVar_apply, Nat.cast_sub ht, Nat.cast_one]

/-- Stage-`t` demand variance is nondecreasing in the stage index `t`. -/
theorem stageDemandVar_mono_stage {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (σ : ℝ) :
    stageDemandVar t₁ σ ≤ stageDemandVar t₂ σ := by
  rw [stageDemandVar_apply, stageDemandVar_apply]
  have hsub : (t₁ - 1 : ℕ) ≤ t₂ - 1 := Nat.sub_le_sub_right ht 1
  have hcast : ((t₁ - 1 : ℕ) : ℝ) ≤ ((t₂ - 1 : ℕ) : ℝ) := Nat.cast_le.2 hsub
  have hsq : ((t₁ - 1 : ℕ) : ℝ) ^ 2 ≤ ((t₂ - 1 : ℕ) : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hcast 2
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg σ)

/-- For `1 ≤ t₁ < t₂` and nonzero volatility `σ ≠ 0`, `stageDemandVar` strictly increases with the
planning stage. -/
theorem stageDemandVar_strictMono_stage {t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (hlt : t₁ < t₂)
    {σ : ℝ} (hσ : σ ≠ 0) :
    stageDemandVar t₁ σ < stageDemandVar t₂ σ := by
  rw [stageDemandVar_apply, stageDemandVar_apply]
  have hsub : t₁ - 1 < t₂ - 1 := by omega
  have hcast : ((t₁ - 1 : ℕ) : ℝ) < ((t₂ - 1 : ℕ) : ℝ) := Nat.cast_lt.2 hsub
  have hsq : ((t₁ - 1 : ℕ) : ℝ) ^ 2 < ((t₂ - 1 : ℕ) : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hcast (Nat.cast_nonneg _) (by decide)
  exact mul_lt_mul_of_pos_right hsq (sq_pos_of_ne_zero hσ)

/-- Stage-`t` demand variance is nondecreasing in `0 ≤ σ₁ ≤ σ₂`. -/
theorem stageDemandVar_mono_sigma (t : ℕ) {σ₁ σ₂ : ℝ} (hσ₁ : 0 ≤ σ₁) (hσ : σ₁ ≤ σ₂) :
    stageDemandVar t σ₁ ≤ stageDemandVar t σ₂ := by
  rw [stageDemandVar_apply, stageDemandVar_apply]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hσ₁ hσ 2) (sq_nonneg _)

/-- Nominal facility production rate `(units : ℝ) * unitRate` assigned to a facility operating
`units` production modules each with nominal per-unit throughput `unitRate`. -/
def nominalFacilityRate (units : ℕ) (unitRate : ℝ) : ℝ :=
  (units : ℝ) * unitRate

theorem nominalFacilityRate_def (units : ℕ) (unitRate : ℝ) :
    nominalFacilityRate units unitRate = (units : ℝ) * unitRate :=
  rfl

@[simp, grind =]
theorem nominalFacilityRate_apply (units : ℕ) (unitRate : ℝ) :
    nominalFacilityRate units unitRate = (units : ℝ) * unitRate :=
  rfl

/-- Nominal facility production rate is nonnegative whenever `0 ≤ unitRate`. -/
theorem nominalFacilityRate_nonneg (units : ℕ) {unitRate : ℝ} (hr : 0 ≤ unitRate) :
    0 ≤ nominalFacilityRate units unitRate :=
  mul_nonneg (Nat.cast_nonneg units) hr

/-- Realized effective production rate `P_{jt} * δ_{jt}` obtained by scaling nominal production rate
`nominal` by capacity-availability fraction `δ`. -/
def effectiveProductionRate (nominal δ : ℝ) : ℝ :=
  nominal * δ

theorem effectiveProductionRate_def : effectiveProductionRate = fun nominal δ ↦ nominal * δ :=
  rfl

@[simp, grind =]
theorem effectiveProductionRate_apply (nominal δ : ℝ) :
    effectiveProductionRate nominal δ = nominal * δ :=
  rfl

/-- Effective production rate is nonnegative and bounded above by `nominal` when `0 ≤ nominal` and
`δ ∈ [0, 1]`. -/
theorem effectiveProductionRate_bounds {nominal δ : ℝ}
    (hn : 0 ≤ nominal) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    0 ≤ effectiveProductionRate nominal δ ∧ effectiveProductionRate nominal δ ≤ nominal :=
  ⟨mul_nonneg hn hδ₀, mul_le_of_le_one_right hn hδ₁⟩

/-- Four-regime production-rate availability interval `(a, b)` induced by disruption count `x : ℕ`:
`(1, 1)` for `x = 0` (no disruption), `(4/5, 99/100)` for `x = 1` (small disruption),
`(3/5, 79/100)` for `x = 2` (medium disruption), and `(0, 59/100)` for `x ≥ 3` (large
disruption). -/
noncomputable def disruptionInterval : ℕ → ℝ × ℝ
  | 0 => (1, 1)
  | 1 => (4 / 5, 99 / 100)
  | 2 => (3 / 5, 79 / 100)
  | _ + 3 => (0, 59 / 100)

theorem disruptionInterval_def (x : ℕ) :
    disruptionInterval x =
      match x with
      | 0 => (1, 1)
      | 1 => (4 / 5, 99 / 100)
      | 2 => (3 / 5, 79 / 100)
      | _ + 3 => (0, 59 / 100) :=
  rfl

@[simp, grind =]
theorem disruptionInterval_zero : disruptionInterval 0 = (1, 1) :=
  rfl

@[simp, grind =]
theorem disruptionInterval_one : disruptionInterval 1 = (4 / 5, 99 / 100) :=
  rfl

@[simp, grind =]
theorem disruptionInterval_two : disruptionInterval 2 = (3 / 5, 79 / 100) :=
  rfl

@[simp, grind =]
theorem disruptionInterval_add_three (k : ℕ) : disruptionInterval (k + 3) = (0, 59 / 100) :=
  rfl

/-- For any disruption count `x ≥ 3`, `disruptionInterval x = (0, 59 / 100)`. -/
theorem disruptionInterval_of_three_le {x : ℕ} (hx : 3 ≤ x) :
    disruptionInterval x = (0, 59 / 100) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hx
  rfl

/-- The lower endpoint of `disruptionInterval x` is always nonnegative. -/
theorem disruptionInterval_fst_nonneg (x : ℕ) : 0 ≤ (disruptionInterval x).1 := by
  match x with
  | 0 | 1 | 2 | _ + 3 => norm_num [disruptionInterval]

/-- `disruptionInterval x` is always a valid non-degenerate or singleton interval `a ≤ b`. -/
theorem disruptionInterval_fst_le_snd (x : ℕ) :
    (disruptionInterval x).1 ≤ (disruptionInterval x).2 := by
  match x with
  | 0 | 1 | 2 | _ + 3 => norm_num [disruptionInterval]

/-- The upper endpoint of `disruptionInterval x` never exceeds `1`. -/
theorem disruptionInterval_snd_le_one (x : ℕ) : (disruptionInterval x).2 ≤ 1 := by
  match x with
  | 0 | 1 | 2 | _ + 3 => norm_num [disruptionInterval]

/-- Both endpoints of `disruptionInterval x` decrease (non-strictly) as the disruption count `x`
increases. -/
theorem disruptionInterval_antitone {x₁ x₂ : ℕ} (hx : x₁ ≤ x₂) :
    (disruptionInterval x₂).1 ≤ (disruptionInterval x₁).1 ∧
      (disruptionInterval x₂).2 ≤ (disruptionInterval x₁).2 := by
  match x₁, x₂ with
  | 0, 0 | 0, 1 | 0, 2 | 0, _ + 3
  | 1, 1 | 1, 2 | 1, _ + 3
  | 2, 2 | 2, _ + 3
  | _ + 3, _ + 3 => norm_num [disruptionInterval]
  | 1, 0 | 2, 0 | 2, 1 | _ + 3, 0 | _ + 3, 1 | _ + 3, 2 => omega

/-- Across regimes `0, 1, 2` and `≥ 3`, increasing the disruption count from `x₁ < 3` to any
`x₂ > x₁` strictly separates the entire interval:
`(disruptionInterval x₂).2 < (disruptionInterval x₁).1`. -/
theorem disruptionInterval_strict_sep {x₁ x₂ : ℕ} (hlt : x₁ < x₂) (hx₁ : x₁ < 3) :
    (disruptionInterval x₂).2 < (disruptionInterval x₁).1 := by
  match x₁, x₂ with
  | 0, 1 | 0, 2 | 0, _ + 3
  | 1, 2 | 1, _ + 3
  | 2, _ + 3 => norm_num [disruptionInterval]
  | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | _ + 3, _ => omega

/-- Strict severity drops in both lower and upper endpoints across disruption regimes
`0, 1, 2, 3`. -/
theorem disruptionInterval_strictAnti_regimes {x₁ x₂ : ℕ} (hlt : x₁ < x₂) (hx₁ : x₁ < 3) :
    (disruptionInterval x₂).1 < (disruptionInterval x₁).1 ∧
      (disruptionInterval x₂).2 < (disruptionInterval x₁).2 := by
  have hsep := disruptionInterval_strict_sep hlt hx₁
  exact ⟨lt_of_le_of_lt (disruptionInterval_fst_le_snd x₂) hsep,
    lt_of_lt_of_le hsep (disruptionInterval_fst_le_snd x₁)⟩

end UncertaintyGeneration

end

end Papers.arxiv_2601_11107
