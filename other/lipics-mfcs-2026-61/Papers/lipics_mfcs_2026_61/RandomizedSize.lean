module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourav Chakraborty and Anna Gal, "Nearly
   Tight Bounds on the Block Number of Boolean Functions in Terms of Sensitivity",
   lipics-mfcs-2026-61, DOI: https://doi.org/10.4230/LIPIcs.MFCS.2026.61. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2026_61.BrickBound
public import Papers.lipics_mfcs_2026_61.Characterizations
public import Papers.lipics_mfcs_2026_61.CoverAndTreeSize
public import CslibFrontier.Computability.QueryComplexity.Randomized
import CslibFrontier.Computability.DecisionTree.Composition
import CslibFrontier.Computability.QueryComplexity.RelevantCoordinates
import CslibFrontier.Computability.RandomizedCost
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Event
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomized decision tree size and Theorems 24–25

This file formalizes Definition 27, Equation (9), and Theorems 24 and 25 of
`lipics-mfcs-2026-61`, bounding the cover number, DNF/CNF size, and deterministic decision tree
size in terms of sensitivity and randomized decision tree size.

## Main definitions

- `expectedLeafCount`: expected leaf count `E_{T ~ μ}[leafCount T]` of a randomized decision tree.
- `randTreeSize`: randomized decision tree size `RSize_ε(f)` (Definition 27).

## Main results

- `one_le_randTreeSize`, `four_thirds_le_randTreeSize_of_not_const`: baseline lower bounds on
  `RSize_ε(f)`.
- `coverNumber_le_of_randTreeSize`: Equation (9)
  (`Cov(f) ≤ (n + 1) * (12 * RSize_{1/3}(f)) ^ (70 * (Nat.clog 2 (2 * Nbs(f) + 2) + 1))`).
- `log_coverNumber_le`: Theorem 24
  (`log₂(Cov(f)) = O(s(f) * log₂(s(f)) * log₂(RSize_{1/3}(f)))`).
- `log_dnfSize_le`, `log_cnfSize_le`: DNF and CNF size corollaries of Theorem 24.
- `log_detTreeSize_le`: Theorem 25
  (`log₂(DSize(f)) = O(s(f)^2 * (log₂ s(f))^2 * (log₂ RSize_{1/3}(f))^2 * log₂(n + 1))`).
-/

public section

namespace Papers.lipics_mfcs_2026_61

open Finset Cslib Cslib.BitString Cslib.DecisionTree Cslib.QueryComplexity Convexity

variable {n : ℕ}

/-! ## Randomized decision tree size (Definition 27) -/

/-- Expected number of leaves `E_{T ~ μ}[size(T)]` of a randomized decision tree `μ`
(Definition 27). -/
noncomputable def expectedLeafCount (μ : RandomizedDecisionTree (Fin n) Bool) : ℝ :=
  μ.weights.sum fun t w => w * (t.leafCount : ℝ)

/-- Unfolding lemma for `expectedLeafCount`. -/
theorem expectedLeafCount_eq (μ : RandomizedDecisionTree (Fin n) Bool) :
    expectedLeafCount μ = μ.weights.sum fun t w => w * (t.leafCount : ℝ) := by
  rfl

/-- Every randomized decision tree has expected leaf count at least `1`. -/
theorem one_le_expectedLeafCount (μ : RandomizedDecisionTree (Fin n) Bool) :
    1 ≤ expectedLeafCount μ := by
  unfold expectedLeafCount
  calc (1 : ℝ) = μ.weights.sum fun _ w => w * 1 := by
        rw [← Finsupp.sum_mul, μ.total, one_mul]
    _ ≤ μ.weights.sum fun t w => w * (t.leafCount : ℝ) :=
        Finset.sum_le_sum fun t _ =>
          mul_le_mul_of_nonneg_left (by exact_mod_cast t.leafCount_pos) (μ.weights_nonneg t)

/-- **Definition 27**: The randomized decision tree size `RSize_ε(f)` is the infimum of
`E_{T ~ μ}[size(T)]` over all finitely supported distributions `μ` computing `f` with error at
most `ε`. -/
noncomputable def randTreeSize (ε : ℝ) (f : BooleanFunction n) : ℝ :=
  sInf {r : ℝ | ∃ μ : RandomizedDecisionTree (Fin n) Bool,
    μ.Computes ε f ∧ expectedLeafCount μ = r}

/-- A deterministic tree computing `f` defines a point-mass randomized tree with error `≤ ε`
whenever `0 ≤ ε`. -/
theorem single_computes_of_computes {t : DecisionTree (Fin n) Bool} {f : BooleanFunction n}
    (ht : t.Computes f) {ε : ℝ} (hε : 0 ≤ ε) :
    RandomizedDecisionTree.Computes (StdSimplex.single t) ε f := by
  intro x
  rw [RandomizedDecisionTree.errorProb,
    StdSimplex.errorProb_single_of_pos (Acc := fun s : DecisionTree (Fin n) Bool => s.eval x = f x)
      (ht x)]
  exact hε

/-- Expected leaf count of a deterministic point-mass tree is its leaf count. -/
theorem expectedLeafCount_single (t : DecisionTree (Fin n) Bool) :
    expectedLeafCount (StdSimplex.single t) = (t.leafCount : ℝ) := by
  simp [expectedLeafCount]

/-- Upper-bound rule for `randTreeSize`. -/
theorem randTreeSize_le_expectedLeafCount {ε : ℝ} {f : BooleanFunction n}
    {μ : RandomizedDecisionTree (Fin n) Bool} (hμ : μ.Computes ε f) :
    randTreeSize ε f ≤ expectedLeafCount μ := by
  refine csInf_le ⟨1, ?_⟩ ⟨μ, hμ, rfl⟩
  rintro r ⟨ν, _, rfl⟩
  exact one_le_expectedLeafCount ν

/-- Lower-bound rule for `randTreeSize`. -/
theorem le_randTreeSize {ε : ℝ} (hε : 0 ≤ ε) {f : BooleanFunction n} {r : ℝ}
    (h : ∀ μ : RandomizedDecisionTree (Fin n) Bool, μ.Computes ε f → r ≤ expectedLeafCount μ) :
    r ≤ randTreeSize ε f := by
  obtain ⟨t, ht⟩ := exists_decisionTree_computes f
  refine le_csInf ⟨(t.leafCount : ℝ), StdSimplex.single t, single_computes_of_computes ht hε,
    expectedLeafCount_single t⟩ ?_
  rintro _ ⟨μ, hμ, rfl⟩
  exact h μ hμ

/-- `1 ≤ RSize_ε(f)` whenever `0 ≤ ε`. -/
theorem one_le_randTreeSize {ε : ℝ} (hε : 0 ≤ ε) (f : BooleanFunction n) :
    1 ≤ randTreeSize ε f := by
  obtain ⟨t, ht⟩ := exists_decisionTree_computes f
  refine le_csInf ⟨(t.leafCount : ℝ), StdSimplex.single t, single_computes_of_computes ht hε,
    expectedLeafCount_single t⟩ ?_
  rintro r ⟨μ, _, rfl⟩
  exact one_le_expectedLeafCount μ

/-- `RSize_ε(f) ≤ DSize(f)` whenever `0 ≤ ε`. -/
theorem randTreeSize_le_detTreeSize {ε : ℝ} (hε : 0 ≤ ε) (f : BooleanFunction n) :
    randTreeSize ε f ≤ (detTreeSize f : ℝ) := by
  obtain ⟨t, ht, hc⟩ := exists_decisionTree_leafCount_eq f
  rw [← hc, ← expectedLeafCount_single t]
  exact randTreeSize_le_expectedLeafCount (single_computes_of_computes ht hε)

/-- Any randomized decision tree computing a non-constant Boolean function with error `≤ 1/3` has
expected leaf count at least `4/3`. -/
theorem four_thirds_le_expectedLeafCount_of_not_const {f : BooleanFunction n}
    (hnc : ∃ x y : BitString n, f x ≠ f y)
    {μ : RandomizedDecisionTree (Fin n) Bool} (hμ : μ.Computes (1 / 3) f) :
    (4 / 3 : ℝ) ≤ expectedLeafCount μ := by
  classical
  obtain ⟨x, y, hxy⟩ := hnc
  have hx := hμ x
  have hy := hμ y
  rw [RandomizedDecisionTree.errorProb_eq_sum] at hx hy
  -- Every tree with `leafCount = 1` is a leaf, so it errs on at least one of `x` or `y`.
  have hleaf_err : ∀ t : DecisionTree (Fin n) Bool, t.leafCount = 1 →
      (1 : ℝ) ≤ (if t.eval x = f x then 0 else 1) + (if t.eval y = f y then 0 else 1) := by
    intro t ht
    cases t with
    | leaf b =>
      cases b <;> cases hfx : f x <;> cases hfy : f y <;> simp_all
    | node _ l r =>
      have hl := l.leafCount_pos
      have hr := r.leafCount_pos
      simp only [leafCount] at ht
      omega
  have hsum1 : μ.weights.sum (fun t w => w * if t.leafCount = 1 then (1 : ℝ) else 0) ≤ 2 / 3 := by
    calc μ.weights.sum (fun t w => w * if t.leafCount = 1 then (1 : ℝ) else 0)
        ≤ μ.weights.sum (fun t w =>
            w * ((if t.eval x = f x then 0 else 1) + (if t.eval y = f y then 0 else 1))) := by
          refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (μ.weights_nonneg t)
          by_cases h : t.leafCount = 1
          · rw [ite_eq_left h]; exact hleaf_err t h
          · rw [ite_eq_right h]
            exact add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
      _ = (μ.weights.sum fun t w => w * if t.eval x = f x then 0 else 1) +
          (μ.weights.sum fun t w => w * if t.eval y = f y then 0 else 1) := by
          simp only [Finsupp.sum, mul_add, Finset.sum_add_distrib]
      _ ≤ 1 / 3 + 1 / 3 := add_le_add hx hy
      _ = 2 / 3 := by norm_num
  -- Since `leafCount t ≥ 2 - [leafCount t = 1]`, taking expectations yields `≥ 2 - 2/3 = 4/3`.
  have hpt : ∀ t : DecisionTree (Fin n) Bool,
      2 - (if t.leafCount = 1 then (1 : ℝ) else 0) ≤ (t.leafCount : ℝ) := by
    intro t
    have hpos := t.leafCount_pos
    split_ifs with h
    · rw [h]; norm_num
    · have : 2 ≤ t.leafCount := by omega
      have : (2 : ℝ) ≤ (t.leafCount : ℝ) := by exact_mod_cast this
      linarith
  have h2 : (2 : ℝ) - μ.weights.sum (fun t w => w * if t.leafCount = 1 then (1 : ℝ) else 0) ≤
      expectedLeafCount μ := by
    unfold expectedLeafCount
    have htot : μ.weights.sum (fun _ w => w * (2 : ℝ)) = 2 := by
      rw [← Finsupp.sum_mul, μ.total, one_mul]
    calc (2 : ℝ) - μ.weights.sum (fun t w => w * if t.leafCount = 1 then (1 : ℝ) else 0)
        = μ.weights.sum (fun _ w => w * (2 : ℝ)) -
            μ.weights.sum (fun t w => w * if t.leafCount = 1 then (1 : ℝ) else 0) := by
          rw [htot]
      _ = μ.weights.sum (fun t w => w * (2 - if t.leafCount = 1 then (1 : ℝ) else 0)) := by
          simp only [Finsupp.sum, mul_sub, Finset.sum_sub_distrib]
      _ ≤ μ.weights.sum (fun t w => w * (t.leafCount : ℝ)) :=
          Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hpt t) (μ.weights_nonneg t)
  linarith

/-- For every non-constant Boolean function `f`, `4 / 3 ≤ RSize_{1/3}(f)`. -/
theorem four_thirds_le_randTreeSize_of_not_const {f : BooleanFunction n}
    (hnc : ∃ x y : BitString n, f x ≠ f y) :
    (4 / 3 : ℝ) ≤ randTreeSize (1 / 3) f := by
  obtain ⟨t, ht⟩ := exists_decisionTree_computes f
  refine le_csInf ⟨(t.leafCount : ℝ), StdSimplex.single t,
    single_computes_of_computes ht (by norm_num : (0 : ℝ) ≤ 1 / 3),
    expectedLeafCount_single t⟩ ?_
  rintro r ⟨μ, hμ, rfl⟩
  exact four_thirds_le_expectedLeafCount_of_not_const hnc hμ

/-! ## Bridge from `StdSimplex` to `PMF` and amplification helpers -/

/-- Convert any finitely supported distribution `μ : StdSimplex ℝ α` into a `PMF α`. -/
private noncomputable def stdSimplexToPMF {α : Type*} (μ : StdSimplex ℝ α) : PMF α :=
  ⟨fun a => ENNReal.ofReal (μ.weights a), by
    have hsum : ∑' a, ENNReal.ofReal (μ.weights a) = 1 := by
      rw [tsum_eq_sum (s := μ.weights.support) fun a ha => by
        rw [Finsupp.notMem_support_iff.mp ha, ENNReal.ofReal_zero]]
      rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => μ.weights_nonneg a]
      have htot : ∑ a ∈ μ.weights.support, μ.weights a = 1 := μ.total
      rw [htot, ENNReal.ofReal_one]
    exact hsum ▸ CompleteLattice.summable.hasSum⟩

private theorem stdSimplexToPMF_apply {α : Type*} (μ : StdSimplex ℝ α) (a : α) :
    stdSimplexToPMF μ a = ENNReal.ofReal (μ.weights a) := rfl

private theorem mem_support_stdSimplexToPMF {α : Type*} (μ : StdSimplex ℝ α) (a : α) :
    a ∈ (stdSimplexToPMF μ).support ↔ a ∈ μ.weights.support := by
  rw [PMF.mem_support_iff, stdSimplexToPMF_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le,
    Finsupp.mem_support_iff]
  have hnn := μ.weights_nonneg a
  constructor
  · intro h; linarith
  · intro h; exact lt_of_le_of_ne hnn (Ne.symm h)

private theorem errorProb_stdSimplexToPMF {α : Type*} (Acc : α → Prop) (μ : StdSimplex ℝ α) :
    ((stdSimplexToPMF μ).toOuterMeasure {a | ¬ Acc a}).toReal = μ.errorProb Acc := by
  classical
  rw [PMF.toOuterMeasure_apply, StdSimplex.errorProb_eq_sum]
  have htsum : ∑' a, ({a | ¬ Acc a} : Set α).indicator (stdSimplexToPMF μ) a =
      ∑ a ∈ μ.weights.support, ENNReal.ofReal (μ.weights a * if Acc a then 0 else 1) := by
    rw [tsum_eq_sum (s := μ.weights.support) fun a ha => ?_]
    · refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : Acc a
      · simp [Set.indicator, h]
      · simp [Set.indicator, h, stdSimplexToPMF_apply]
    · by_cases h : ¬ Acc a
      · simp [Set.indicator, h, stdSimplexToPMF_apply, Finsupp.notMem_support_iff.mp ha]
      · simp [Set.indicator, h]
  rw [htsum, ← ENNReal.ofReal_sum_of_nonneg fun a _ =>
    mul_nonneg (μ.weights_nonneg a) (by split_ifs <;> norm_num)]
  rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun a _ =>
    mul_nonneg (μ.weights_nonneg a) (by split_ifs <;> norm_num))]
  rfl

private theorem leafCount_map {ι β γ : Type*} (t : DecisionTree ι β) (g : β → γ) :
    (t.map g).leafCount = t.leafCount := by
  induction t with
  | leaf _ => rfl
  | node _ _ _ ihl ihr => simp [DecisionTree.map, leafCount, ihl, ihr]

private theorem leafCount_bind_le {ι β γ : Type*} (t : DecisionTree ι β)
    (k : β → DecisionTree ι γ) {M : ℕ} (hk : ∀ b, (k b).leafCount ≤ M) :
    (t.bind k).leafCount ≤ t.leafCount * M := by
  induction t with
  | leaf b => simpa [leafCount] using hk b
  | node _ l r ihl ihr =>
    simp only [node_bind, leafCount, add_mul]
    exact Nat.add_le_add ihl ihr

private theorem leafCount_seqFin_le {ι β : Type*} :
    ∀ {k M : ℕ} (ts : Fin k → DecisionTree ι β),
      (∀ i, (ts i).leafCount ≤ M) → (DecisionTree.seqFin ts).leafCount ≤ M ^ k
  | 0, _, _, _ => by simp [DecisionTree.seqFin, leafCount]
  | k + 1, M, ts, hts => by
    simp only [DecisionTree.seqFin, pow_succ']
    refine (leafCount_bind_le (ts 0) _ fun b => ?_).trans
      (Nat.mul_le_mul_right _ (hts 0))
    refine (leafCount_bind_le (M := 1) (DecisionTree.seqFin fun j => ts j.succ) _ fun _ =>
      by simp [leafCount]).trans ?_
    simpa [mul_one] using leafCount_seqFin_le (fun j => ts j.succ) (fun j => hts j.succ)

/-- If a decision tree `t` evaluates `f` correctly at `x` and at `flipBlock B x` for every
minimal sensitive block `B` of `f` at `x`, then `t.queries x` is a certificate for `f` at `x`,
so the leaf subcube of `t` reached by `x` is monochromatic for `f`. -/
private theorem exists_monoLeaf_of_eval_eq_on_minimalSensitiveBlocks {f : BooleanFunction n}
    {x : BitString n} {t : DecisionTree (Fin n) Bool}
    (hx : t.eval x = f x)
    (hB : ∀ B ∈ minimalSensitiveBlocks f x, t.eval (flipBlock B x) = f (flipBlock B x)) :
    ∃ p ∈ treeLeafSubcubes t, p.1.Agrees x ∧ IsMonoSubcube f (f x) p.1 := by
  obtain ⟨_, hcomp⟩ := treeLeafSubcubesAux_spec t BitString.PartialAssignment.empty
  obtain ⟨p, hp, hpa, _, hpq⟩ := hcomp x (BitString.PartialAssignment.agrees_empty x)
  refine ⟨p, (treeLeafSubcubes_eq t).symm ▸ hp, hpa, isMonoSubcube_iff.mpr fun y hy => ?_⟩
  by_contra hne
  let D : Block n := Finset.univ.filter fun i : Fin n => y i ≠ x i
  have hflip : flipBlock D x = y := by
    funext i
    by_cases h : y i = x i
    · have hnot : i ∉ D := by simp [D, h]
      rw [flipBlock_apply_of_notMem hnot, h]
    · have hmem : i ∈ D := by simp [D, h]
      rw [flipBlock_apply_of_mem hmem]
      cases hx' : x i <;> cases hy' : y i <;> simp_all
  have hDsens : IsSensitiveBlock f x D := by
    rw [isSensitiveBlock_iff, hflip]
    exact hne
  obtain ⟨B, hBD, hBmin⟩ := exists_minimalSensitiveBlock_subset hDsens
  have hBeval := hB B (mem_minimalSensitiveBlocks.mpr hBmin)
  have hq : ∀ i ∈ t.queries x, flipBlock B x i = x i := fun i hi => by
    have hnotB : i ∉ B := fun hiB => by
      have hiD : i ∈ D := hBD hiB
      have hne_i : y i ≠ x i := (Finset.mem_filter.mp hiD).2
      exact hne_i (hpq y hy i hi)
    exact flipBlock_apply_of_notMem hnotB
  have hteq : t.eval (flipBlock B x) = t.eval x :=
    DecisionTree.eval_eq_of_forall_mem_queries t hq
  exact hBmin.1 (hBeval.symm.trans (hteq.trans hx))

/-- `(35 / 36 : ℝ) ^ 35 ≤ 1 / 2`, proved by Bernoulli's inequality on `(1 + 1 / 35) ^ 35 ≥ 2`. -/
private theorem thirtyfive_div_thirtysix_pow_le_half : ((35 : ℝ) / 36) ^ 35 ≤ 1 / 2 := by
  have hbern : (2 : ℝ) ≤ (36 / 35 : ℝ) ^ 35 := by
    have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / 35 by norm_num) 35
    have h1 : (1 : ℝ) + (35 : ℕ) * (1 / 35 : ℝ) = 2 := by norm_num
    have h2 : (1 : ℝ) + 1 / 35 = 36 / 35 := by norm_num
    linarith [h1 ▸ h2 ▸ h]
  have hpos : (0 : ℝ) < (36 / 35 : ℝ) ^ 35 := by positivity
  have hinv : ((35 : ℝ) / 36) ^ 35 = ((36 / 35 : ℝ) ^ 35)⁻¹ := by
    rw [← inv_pow]; norm_num
  rw [hinv]
  exact (inv_le_comm₀ hpos (by norm_num)).mpr (by linarith)

/-- Finite union bound for `PMF.toOuterMeasure`. -/
private theorem pmf_toOuterMeasure_biUnion_finset_le {α ι : Type*} (p : PMF α) (s : Finset ι)
    (E : ι → Set α) :
    p.toOuterMeasure (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, p.toOuterMeasure (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hunion : (⋃ i ∈ insert a s, E i) = E a ∪ (⋃ i ∈ s, E i) := by
      ext x; simp
    rw [hunion]
    exact (MeasureTheory.measure_union_le _ _).trans (add_le_add le_rfl ih)

/-- For `k` independent draws from `p`, the event that all `k` draws lie in `E` has probability
`(p.toOuterMeasure E) ^ k`. -/
private theorem pmf_iid_toOuterMeasure_all {α : Type*} (p : PMF α) (E : Set α) :
    ∀ k : ℕ, (Probability.PMF.iid p k).toOuterMeasure {v : Fin k → α | ∀ j, v j ∈ E} =
      (p.toOuterMeasure E) ^ k
  | 0 => by
    have huniv : ({v : Fin 0 → α | ∀ j, v j ∈ E} : Set (Fin 0 → α)) = Set.univ := by
      ext v; simp
    rw [huniv, pow_zero, Probability.PMF.iid, PMF.toOuterMeasure_pure_apply,
      ite_eq_left (Set.mem_univ _)]
  | k + 1 => by
    classical
    rw [pow_succ']
    have hiid : Probability.PMF.iid p (k + 1) =
        p.bind fun a => (Probability.PMF.iid p k).map (Fin.cons (α := fun _ => α) a) := rfl
    rw [hiid, PMF.toOuterMeasure_bind_apply]
    have hinner : ∀ a : α,
        ((Probability.PMF.iid p k).map (Fin.cons (α := fun _ => α) a)).toOuterMeasure
          {v : Fin (k + 1) → α | ∀ j, v j ∈ E} =
        if a ∈ E then (p.toOuterMeasure E) ^ k else 0 := by
      intro a
      rw [PMF.toOuterMeasure_map_apply]
      by_cases ha : a ∈ E
      · rw [ite_eq_left ha]
        have hpre : (Fin.cons (α := fun _ => α) a) ⁻¹' {v : Fin (k + 1) → α | ∀ j, v j ∈ E} =
            {w : Fin k → α | ∀ j, w j ∈ E} := by
          ext w
          simp only [Set.mem_preimage, Set.mem_ofPred_eq]
          constructor
          · intro h j; exact h j.succ
          · intro h j; refine Fin.cases ?_ (fun j' => h j') j; exact ha
        rw [hpre, pmf_iid_toOuterMeasure_all p E k]
      · rw [ite_eq_right ha]
        have hemp :
            (Fin.cons (α := fun _ => α) a) ⁻¹' {v : Fin (k + 1) → α | ∀ j, v j ∈ E} = ∅ := by
          ext w
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro h; exact ha (h 0)
        rw [hemp]; simp
    simp_rw [hinner]
    rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun a => ?_
    by_cases ha : a ∈ E <;> simp [Set.indicator, ha]

/-! ## Equation (9): Cover number from randomized tree size and block number -/

/-- **Equation (9) (per-distribution form)**: If `μ` computes `f` with error `≤ 1/3`, then
`Cov(f) ≤ (n + 1) * (12 * E[size(μ)]) ^ (70 * (Nat.clog 2 (2 * Nbs(f) + 2) + 1))`. -/
theorem coverNumber_le_of_expectedLeafCount {f : BooleanFunction n}
    {μ : RandomizedDecisionTree (Fin n) Bool} (hμ : μ.Computes (1 / 3) f) :
    (coverNumber f : ℝ) ≤
      ((n : ℝ) + 1) *
        (12 * expectedLeafCount μ) ^ (70 * (Nat.clog 2 (2 * blockNumber f + 2) + 1)) := by
  classical
  set R := expectedLeafCount μ
  have hR1 : 1 ≤ R := one_le_expectedLeafCount μ
  set M : ℕ := Nat.floor (12 * R)
  have hM_le : (M : ℝ) ≤ 12 * R := Nat.floor_le (by linarith)
  have h12R_lt : 12 * R < (M : ℝ) + 1 := Nat.lt_floor_add_one (12 * R)
  have hM_pos : 1 ≤ M := by
    have : (12 : ℝ) ≤ 12 * R := by linarith
    have : 12 ≤ M := Nat.le_floor this
    omega
  -- Step 1: Truncate `μ` at leafCount `M` via Markov's inequality (error ≤ 1/3 + 1/12 = 5/12).
  let trunc : DecisionTree (Fin n) Bool → DecisionTree (Fin n) Bool :=
    fun t => if t.leafCount ≤ M then t else .leaf false
  set μ' : RandomizedDecisionTree (Fin n) Bool := StdSimplex.map trunc μ
  have hμ'_leaf : ∀ t ∈ μ'.weights.support, t.leafCount ≤ M := by
    intro t ht
    rw [StdSimplex.weights_map] at ht
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ht)
    dsimp only [trunc]
    split_ifs with hle
    · exact hle
    · simp [leafCount]; omega
  have hmarkov :
      μ.weights.sum (fun t w => w * if t.leafCount ≤ M then (0 : ℝ) else 1) ≤ 1 / 12 := by
    have hmul : (12 * R) *
        μ.weights.sum (fun t w => w * if t.leafCount ≤ M then (0 : ℝ) else 1) ≤ R := by
      rw [Finsupp.mul_sum]
      calc μ.weights.sum (fun t w => (12 * R) * (w * if t.leafCount ≤ M then (0 : ℝ) else 1))
          ≤ μ.weights.sum (fun t w => w * (t.leafCount : ℝ)) := by
            refine Finset.sum_le_sum fun t _ => ?_
            dsimp only
            split_ifs with hle
            · simp only [mul_zero]
              exact mul_nonneg (μ.weights_nonneg t) (Nat.cast_nonneg _)
            · have hgt : M + 1 ≤ t.leafCount := by omega
              have hgt' : 12 * R ≤ (t.leafCount : ℝ) :=
                h12R_lt.le.trans (by exact_mod_cast hgt)
              calc (12 * R) * (μ.weights t * 1) = μ.weights t * (12 * R) := by ring
                _ ≤ μ.weights t * (t.leafCount : ℝ) :=
                    mul_le_mul_of_nonneg_left hgt' (μ.weights_nonneg t)
        _ = R := rfl
    nlinarith
  have hμ'_comp : μ'.Computes (5 / 12) f := by
    intro x
    rw [RandomizedDecisionTree.errorProb_eq_sum]
    have hmap_sum : μ'.weights.sum (fun t w => w * if t.eval x = f x then (0 : ℝ) else 1) =
        μ.weights.sum (fun t w => w * if (trunc t).eval x = f x then (0 : ℝ) else 1) := by
      rw [StdSimplex.weights_map,
        Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _]
    rw [hmap_sum]
    have hpt : ∀ t : DecisionTree (Fin n) Bool,
        (if (trunc t).eval x = f x then (0 : ℝ) else 1) ≤
          (if t.eval x = f x then 0 else 1) + (if t.leafCount ≤ M then 0 else 1) := by
      intro t
      unfold trunc
      split_ifs <;> linarith
    have hx := hμ x
    rw [RandomizedDecisionTree.errorProb_eq_sum] at hx
    calc μ.weights.sum (fun t w => w * if (trunc t).eval x = f x then (0 : ℝ) else 1)
        ≤ μ.weights.sum (fun t w =>
            w * ((if t.eval x = f x then (0 : ℝ) else 1) + (if t.leafCount ≤ M then 0 else 1))) :=
          Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hpt t) (μ.weights_nonneg t)
      _ = (μ.weights.sum fun t w => w * if t.eval x = f x then 0 else 1) +
          (μ.weights.sum fun t w => w * if t.leafCount ≤ M then 0 else 1) := by
          simp only [Finsupp.sum, mul_add, Finset.sum_add_distrib]
      _ ≤ 1 / 3 + 1 / 12 := add_le_add hx hmarkov
      _ = 5 / 12 := by norm_num
  -- Step 2: Convert `μ'` to `PMF` and amplify by `2 * r` majority draws.
  set p : PMF (DecisionTree (Fin n) Bool) := stdSimplexToPMF μ'
  set C := DecisionTree.randomizedCost (Fin n) Bool
  have hp_solves : C.Solves p (5 / 12) (fun x b => f x = b) Set.univ := by
    intro x _
    rw [RandomizedCost.errorProb, Probability.PMF.errorProb]
    have heq : {t : DecisionTree (Fin n) Bool | ¬ f x = t.eval x} =
        {t : DecisionTree (Fin n) Bool | ¬ t.eval x = f x} := by
      ext t; simp [eq_comm]
    change (p.toOuterMeasure {t | ¬ f x = t.eval x}).toReal ≤ 5 / 12
    rw [heq, errorProb_stdSimplexToPMF]
    exact hμ'_comp x
  let runAll : ∀ {k : ℕ}, (Fin k → DecisionTree (Fin n) Bool) →
      ((Fin k → Bool) → Bool) → DecisionTree (Fin n) Bool :=
    fun ts g => (DecisionTree.seqFin ts).map g
  have hrunAll_eval : ∀ {k : ℕ} (ts : Fin k → DecisionTree (Fin n) Bool)
      (g : (Fin k → Bool) → Bool) (x : BitString n),
      C.eval (runAll ts g) x = g fun i => C.eval (ts i) x := fun ts g x => by
    simp [C, DecisionTree.randomizedCost, runAll]
  set c : ℕ := Nat.clog 2 (2 * blockNumber f + 2) + 1
  set r : ℕ := 35 * c
  set p_amp : PMF (DecisionTree (Fin n) Bool) := C.amplify runAll p r
  have hp_amp_solves := hp_solves.amplify hrunAll_eval (by norm_num : (5 / 12 : ℝ) ≤ 1 / 2) r
  have hbase : (4 * (5 / 12 : ℝ) * (1 - 5 / 12)) ^ r ≤ (1 / 2 : ℝ) ^ c := by
    have h35 : 4 * (5 / 12 : ℝ) * (1 - 5 / 12) = 35 / 36 := by norm_num
    rw [h35, show r = 35 * c from rfl, pow_mul]
    exact pow_le_pow_left₀ (by positivity) thirtyfive_div_thirtysix_pow_le_half c
  have hp_amp_err : ∀ x : BitString n,
      (p_amp.toOuterMeasure {t | t.eval x ≠ f x}).toReal ≤ (1 / 2 : ℝ) ^ c := by
    intro x
    have h1 := hp_amp_solves x (Set.mem_univ x)
    rw [RandomizedCost.errorProb, Probability.PMF.errorProb] at h1
    have heq : {t : DecisionTree (Fin n) Bool | t.eval x ≠ f x} =
        {t : DecisionTree (Fin n) Bool | ¬ f x = t.eval x} := by
      ext t; simp [eq_comm]
    rw [heq]
    exact h1.trans hbase
  have hp_amp_leaf : ∀ t ∈ p_amp.support, t.leafCount ≤ M ^ (2 * r) := by
    intro t ht
    obtain ⟨ts, hts, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
    rw [leafCount_map]
    refine leafCount_seqFin_le ts fun i => ?_
    have hi : ts i ∈ p.support := (Probability.PMF.mem_support_iid_iff _ _).mp hts i
    exact hμ'_leaf (ts i) ((mem_support_stdSimplexToPMF μ' _).mp hi)
  -- Step 3: For each `x`, `t ~ p_amp` fails to give a mono leaf covering `x` with prob `< 1/2`.
  let Bad (x : BitString n) : Set (DecisionTree (Fin n) Bool) :=
    {t | ¬ ∃ p ∈ treeLeafSubcubes t, p.1.Agrees x ∧ IsMonoSubcube f (f x) p.1}
  have hBad_lt_half : ∀ x : BitString n, p_amp.toOuterMeasure (Bad x) < (1 / 2 : ENNReal) := by
    intro x
    set S_x : Finset (BitString n) := insert x ((minimalSensitiveBlocks f x).image (flipBlock · x))
    have hBad_sub : Bad x ⊆ ⋃ y ∈ S_x, {t : DecisionTree (Fin n) Bool | t.eval y ≠ f y} := by
      intro t ht
      rw [Set.mem_iUnion₂]
      by_contra hall
      push Not at hall
      apply ht
      refine exists_monoLeaf_of_eval_eq_on_minimalSensitiveBlocks ?_ ?_
      · have h := hall x (Finset.mem_insert_self x _)
        simpa using h
      · intro B hB
        have h := hall (flipBlock B x) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hB))
        simpa using h
    have hcard_Sx : S_x.card ≤ blockNumber f + 1 := by
      calc S_x.card ≤ 1 + ((minimalSensitiveBlocks f x).image (flipBlock · x)).card :=
            Finset.card_insert_le _ _ |>.trans (by omega)
        _ ≤ 1 + (minimalSensitiveBlocks f x).card := Nat.add_le_add_left Finset.card_image_le 1
        _ = 1 + blockNumberAt f x := by rw [blockNumberAt_eq_card]
        _ ≤ 1 + blockNumber f := Nat.add_le_add_left (blockNumberAt_le_blockNumber f x) 1
        _ = blockNumber f + 1 := by omega
    have hreal_le : (p_amp.toOuterMeasure (Bad x)).toReal ≤
        ((blockNumber f : ℝ) + 1) * (1 / 2 : ℝ) ^ c := by
      have h1 : p_amp.toOuterMeasure (Bad x) ≤
          ∑ y ∈ S_x, p_amp.toOuterMeasure {t | t.eval y ≠ f y} :=
        (MeasureTheory.measure_mono hBad_sub).trans (pmf_toOuterMeasure_biUnion_finset_le _ _ _)
      have h2 : (p_amp.toOuterMeasure (Bad x)).toReal ≤
          ∑ y ∈ S_x, (p_amp.toOuterMeasure {t | t.eval y ≠ f y}).toReal := by
        rw [← ENNReal.toReal_sum fun y _ => Probability.PMF.toOuterMeasure_ne_top _ _]
        exact ENNReal.toReal_mono
          (ENNReal.sum_ne_top.mpr fun y _ => Probability.PMF.toOuterMeasure_ne_top _ _) h1
      calc (p_amp.toOuterMeasure (Bad x)).toReal
          ≤ ∑ _y ∈ S_x, (1 / 2 : ℝ) ^ c := h2.trans (Finset.sum_le_sum fun y _ => hp_amp_err y)
        _ = (S_x.card : ℝ) * (1 / 2 : ℝ) ^ c := by simp
        _ ≤ ((blockNumber f : ℝ) + 1) * (1 / 2 : ℝ) ^ c :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_Sx) (by positivity)
    have hstrict : ((blockNumber f : ℝ) + 1) * (1 / 2 : ℝ) ^ c < 1 / 2 := by
      have hpow : 2 * blockNumber f + 2 ≤ 2 ^ (Nat.clog 2 (2 * blockNumber f + 2)) :=
        Nat.le_pow_clog (by omega) _
      have hpow_r : (2 * (blockNumber f : ℝ) + 2) ≤
          (2 : ℝ) ^ (Nat.clog 2 (2 * blockNumber f + 2)) := by
        exact_mod_cast hpow
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (Nat.clog 2 (2 * blockNumber f + 2)) := by positivity
      have hpow_c : (1 / 2 : ℝ) ^ c =
          (1 / 2 : ℝ) * ((2 : ℝ) ^ (Nat.clog 2 (2 * blockNumber f + 2)))⁻¹ := by
        simp only [c, pow_succ, one_div, inv_pow, mul_comm]
      rw [hpow_c]
      have hlt1 :
          ((blockNumber f : ℝ) + 1) * ((2 : ℝ) ^ (Nat.clog 2 (2 * blockNumber f + 2)))⁻¹ < 1 := by
        rw [mul_inv_lt_iff₀ h2pos, one_mul]
        linarith
      nlinarith
    have hlt_real : (p_amp.toOuterMeasure (Bad x)).toReal < ((1 / 2 : ENNReal)).toReal := by
      have hhalf : ((1 / 2 : ENNReal)).toReal = (1 / 2 : ℝ) := by norm_num
      rw [hhalf]
      exact hreal_le.trans_lt hstrict
    exact (ENNReal.toReal_lt_toReal (Probability.PMF.toOuterMeasure_ne_top _ _) (by norm_num)).mp
      hlt_real
  -- Step 4: Probabilistic method over `n + 1` independent draws from `p_amp`.
  set q : PMF (Fin (n + 1) → DecisionTree (Fin n) Bool) := Probability.PMF.iid p_amp (n + 1)
  have hfail_lt_one :
      q.toOuterMeasure (⋃ x ∈ (Finset.univ : Finset (BitString n)),
        {ts : Fin (n + 1) → DecisionTree (Fin n) Bool | ∀ j, ts j ∈ Bad x}) < 1 := by
    calc q.toOuterMeasure (⋃ x ∈ (Finset.univ : Finset (BitString n)),
            {ts : Fin (n + 1) → DecisionTree (Fin n) Bool | ∀ j, ts j ∈ Bad x})
        ≤ ∑ x ∈ (Finset.univ : Finset (BitString n)),
            q.toOuterMeasure {ts | ∀ j, ts j ∈ Bad x} :=
          pmf_toOuterMeasure_biUnion_finset_le _ _ _
      _ = ∑ x ∈ (Finset.univ : Finset (BitString n)), (p_amp.toOuterMeasure (Bad x)) ^ (n + 1) :=
          Finset.sum_congr rfl fun x _ => pmf_iid_toOuterMeasure_all p_amp (Bad x) (n + 1)
      _ ≤ ∑ _x ∈ (Finset.univ : Finset (BitString n)), ((1 / 2 : ENNReal)) ^ (n + 1) :=
          Finset.sum_le_sum fun x _ => pow_le_pow_left' (hBad_lt_half x).le (n + 1)
      _ = (2 ^ n : ENNReal) * ((1 / 2 : ENNReal)) ^ (n + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin]
          norm_cast
      _ = (1 / 2 : ENNReal) := by
          rw [pow_succ, ← mul_assoc, one_div, ← mul_pow,
            ENNReal.mul_inv_cancel (by norm_num) (by simp), one_pow, one_mul]
      _ < 1 := by norm_num
  -- Therefore some `ts ∈ q.support` covers every `x : BitString n` with a monochromatic subcube.
  have hex_ts : ∃ ts ∈ q.support,
      ∀ x : BitString n, ∃ j : Fin (n + 1), ∃ p ∈ treeLeafSubcubes (ts j),
        p.1.Agrees x ∧ IsMonoSubcube f (f x) p.1 := by
    by_contra hno
    push Not at hno
    have hcov_supp : q.support ⊆ ⋃ x ∈ (Finset.univ : Finset (BitString n)),
        {ts : Fin (n + 1) → DecisionTree (Fin n) Bool | ∀ j, ts j ∈ Bad x} := by
      intro ts hts
      obtain ⟨x, hx⟩ := hno ts hts
      exact Set.mem_iUnion₂.mpr ⟨x, Finset.mem_univ x,
        fun j ⟨p, hp, hpa, hpm⟩ => hx j p hp hpa hpm⟩
    have h1 : (1 : ENNReal) ≤ q.toOuterMeasure
        (⋃ x ∈ (Finset.univ : Finset (BitString n)),
          {ts : Fin (n + 1) → DecisionTree (Fin n) Bool | ∀ j, ts j ∈ Bad x}) := by
      calc (1 : ENNReal) = q.toOuterMeasure q.support := by
            rw [PMF.toOuterMeasure_apply, ← q.tsum_coe]
            refine tsum_congr fun ts => ?_
            by_cases h : ts ∈ q.support
            · simp [Set.indicator, h]
            · rw [PMF.mem_support_iff, not_not] at h
              simp [Set.indicator, h]
        _ ≤ _ := MeasureTheory.measure_mono hcov_supp
    exact not_lt_of_ge h1 hfail_lt_one
  obtain ⟨ts, hts_supp, hts_cov⟩ := hex_ts
  -- Collect all monochromatic leaf subcubes across `ts 0, ..., ts n`.
  let monoList (t : DecisionTree (Fin n) Bool) : List (BitString.PartialAssignment (Fin n)) :=
    ((treeLeafSubcubes t).map Prod.fst).filter fun ρ =>
      decide (IsMonoSubcube f false ρ ∨ IsMonoSubcube f true ρ)
  let C_cov : Finset (BitString.PartialAssignment (Fin n)) :=
    (Finset.univ : Finset (Fin (n + 1))).biUnion fun j => (monoList (ts j)).toFinset
  have hC_mono : ∀ ρ ∈ C_cov, IsMonoSubcube f false ρ ∨ IsMonoSubcube f true ρ := by
    intro ρ hρ
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hρ
    exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hj)).2
  have hC_cov : ∀ x : BitString n, ∃ ρ ∈ C_cov, ρ.Agrees x := by
    intro x
    obtain ⟨j, p, hp, hpa, hpmono⟩ := hts_cov x
    refine ⟨p.1, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, List.mem_toFinset.mpr ?_⟩, hpa⟩
    refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨p, hp, rfl⟩, decide_eq_true ?_⟩
    cases hfx : f x
    · left; rwa [hfx] at hpmono
    · right; rwa [hfx] at hpmono
  have hcov_nat : coverNumber f ≤ (n + 1) * M ^ (2 * r) := by
    rw [coverNumber_eq_sInf_total]
    calc sInf _ ≤ C_cov.card := Nat.sInf_le
          (s := {k : ℕ | ∃ C : Finset (BitString.PartialAssignment (Fin n)),
            (∀ ρ ∈ C, IsMonoSubcube f false ρ ∨ IsMonoSubcube f true ρ) ∧
            (∀ x : BitString n, ∃ ρ ∈ C, ρ.Agrees x) ∧ C.card = k})
          ⟨C_cov, hC_mono, hC_cov, rfl⟩
      _ ≤ ∑ j : Fin (n + 1), (monoList (ts j)).toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ j : Fin (n + 1), M ^ (2 * r) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hj_supp : ts j ∈ p_amp.support :=
            (Probability.PMF.mem_support_iid_iff _ _).mp hts_supp j
          calc (monoList (ts j)).toFinset.card
              ≤ (monoList (ts j)).length := List.toFinset_card_le _
            _ ≤ ((treeLeafSubcubes (ts j)).map Prod.fst).length := List.length_filter_le _ _
            _ = (treeLeafSubcubes (ts j)).length := List.length_map _
            _ ≤ (ts j).leafCount := treeLeafSubcubes_length_le _
            _ ≤ M ^ (2 * r) := hp_amp_leaf (ts j) hj_supp
      _ = (n + 1) * M ^ (2 * r) := by simp
  have hexp_eq : 2 * r = 70 * (Nat.clog 2 (2 * blockNumber f + 2) + 1) := by
    dsimp only [r, c]; ring
  rw [← hexp_eq]
  calc (coverNumber f : ℝ)
      ≤ ((n + 1) * M ^ (2 * r) : ℕ) := by exact_mod_cast hcov_nat
    _ = ((n : ℝ) + 1) * (M : ℝ) ^ (2 * r) := by push_cast; ring
    _ ≤ ((n : ℝ) + 1) * (12 * R) ^ (2 * r) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg M) hM_le _) (by positivity)

/-- **Equation (9)**:
`Cov(f) ≤ (n + 1) * (12 * RSize_{1/3}(f)) ^ (70 * (Nat.clog 2 (2 * Nbs(f) + 2) + 1))`. -/
theorem coverNumber_le_of_randTreeSize (f : BooleanFunction n) :
    (coverNumber f : ℝ) ≤
      ((n : ℝ) + 1) *
        (12 * randTreeSize (1 / 3) f) ^ (70 * (Nat.clog 2 (2 * blockNumber f + 2) + 1)) := by
  set E : ℕ := 70 * (Nat.clog 2 (2 * blockNumber f + 2) + 1)
  have hEpos : 0 < E := by dsimp only [E]; positivity
  by_contra hlt
  push Not at hlt
  set R := randTreeSize (1 / 3) f
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num) (one_le_randTreeSize (by norm_num) f)
  have hcont : Continuous fun x : ℝ => ((n : ℝ) + 1) * (12 * x) ^ E := by fun_prop
  have hev : ∀ᶠ x in nhds R, ((n : ℝ) + 1) * (12 * x) ^ E < (coverNumber f : ℝ) :=
    hcont.continuousAt.eventually (gt_mem_nhds hlt)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδpos, hδ⟩ := hev
  obtain ⟨t₀, ht₀⟩ := exists_decisionTree_computes f
  have hne : {r : ℝ | ∃ μ : RandomizedDecisionTree (Fin n) Bool,
      μ.Computes (1 / 3) f ∧ expectedLeafCount μ = r}.Nonempty :=
    ⟨(t₀.leafCount : ℝ), StdSimplex.single t₀,
      single_computes_of_computes ht₀ (by norm_num : (0 : ℝ) ≤ 1 / 3),
      expectedLeafCount_single t₀⟩
  obtain ⟨r, ⟨μ, hμ, rfl⟩, hr_lt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right R hδpos)
  have hR_le : R ≤ expectedLeafCount μ := randTreeSize_le_expectedLeafCount hμ
  have hdist : dist (expectedLeafCount μ) R < δ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hR_le)]
    linarith
  have hlt' := hδ hdist
  have hle' := coverNumber_le_of_expectedLeafCount hμ
  linarith

/-! ## Relevant-coordinate reduction and Theorems 24–25 -/

/-- The set of relevant coordinates of `f`: those sensitive on at least one input. -/
private def relevantCoords (f : BooleanFunction n) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => ∃ x : BitString n, IsSensitiveCoord f x i

/-- Changing inputs only outside `relevantCoords f` preserves the value of `f`. -/
private theorem eq_of_eq_on_relevantCoords {f : BooleanFunction n} {x y : BitString n}
    (h : ∀ i ∈ relevantCoords f, x i = y i) : f x = f y := by
  classical
  induction hd : (Finset.univ.filter fun i : Fin n => x i ≠ y i).card generalizing x with
  | zero =>
    have hxy : x = y := by
      funext i
      by_contra hne
      have : i ∈ Finset.univ.filter fun j : Fin n => x j ≠ y j :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      have hpos : 0 < (Finset.univ.filter fun j : Fin n => x j ≠ y j).card :=
        Finset.card_pos.mpr ⟨i, this⟩
      omega
    rw [hxy]
  | succ k ih =>
    have hne : (Finset.univ.filter fun i : Fin n => x i ≠ y i).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨i, hi⟩ := hne
    have hxy_i : x i ≠ y i := (Finset.mem_filter.mp hi).2
    have hnot_rel : i ∉ relevantCoords f := fun hrel => hxy_i (h i hrel)
    have hnot_sens : ¬ IsSensitiveCoord f x i := fun hs =>
      hnot_rel (Finset.mem_filter.mpr ⟨Finset.mem_univ i, x, hs⟩)
    have hfx : f (Function.update x i (!x i)) = f x := not_ne_iff.mp hnot_sens
    have hxy_upd : (!(x i)) = y i := by cases hx' : x i <;> cases hy' : y i <;> simp_all
    have hfilt_upd : (Finset.univ.filter fun j : Fin n => Function.update x i (!x i) j ≠ y j) =
        (Finset.univ.filter fun j : Fin n => x j ≠ y j).erase i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hji : j = i
      · subst hji; simp [hxy_upd]
      · simp [hji]
    have hcard_upd :
        (Finset.univ.filter fun j : Fin n => Function.update x i (!x i) j ≠ y j).card = k := by
      rw [hfilt_upd, Finset.card_erase_of_mem hi, hd]; omega
    have hrel_upd : ∀ j ∈ relevantCoords f, Function.update x i (!x i) j = y j := fun j hj => by
      have hji : j ≠ i := fun heq => hnot_rel (heq ▸ hj)
      rw [Function.update_of_ne hji]
      exact h j hj
    rw [← hfx]
    exact ih hrel_upd hcard_upd

/-- Prune a decision tree on `Fin n` to `Fin m` along `e : Fin m ≃ R`, substituting `false`
outside `R`. -/
private def pruneTree {R : Finset (Fin n)} {m : ℕ} (e : Fin m ≃ R) :
    DecisionTree (Fin n) Bool → DecisionTree (Fin m) Bool
  | .leaf b => .leaf b
  | .node i l r =>
    if h : i ∈ R then
      .node (e.symm ⟨i, h⟩) (pruneTree e l) (pruneTree e r)
    else
      pruneTree e l

private theorem leafCount_pruneTree_le {R : Finset (Fin n)} {m : ℕ} (e : Fin m ≃ R)
    (t : DecisionTree (Fin n) Bool) : (pruneTree e t).leafCount ≤ t.leafCount := by
  induction t with
  | leaf _ => exact le_rfl
  | node i l r ihl ihr =>
    unfold pruneTree
    split_ifs
    · exact Nat.add_le_add ihl ihr
    · exact ihl.trans (Nat.le_add_right _ _)

private theorem eval_pruneTree {R : Finset (Fin n)} {m : ℕ} (e : Fin m ≃ R)
    (t : DecisionTree (Fin n) Bool) (y : BitString m) :
    (pruneTree e t).eval y =
      t.eval (fun i => if h : i ∈ R then y (e.symm ⟨i, h⟩) else false) := by
  induction t with
  | leaf _ => rfl
  | node i l r ihl ihr =>
    unfold pruneTree
    split_ifs with h
    · simp only [eval_node, h, ↓reduceDIte]
      cases y (e.symm ⟨i, h⟩) <;> simp [ihl, ihr]
    · simp only [eval_node, h, ↓reduceDIte, Bool.cond_false]
      exact ihl

/-- Restricting `f` to its relevant coordinates yields a function `f̃` on `m ≤ s(f) * 4 ^ s(f)`
variables with `Cov(f) ≤ Cov(f̃)`, `s(f̃) ≤ s(f)`, and `RSize_{1/3}(f̃) ≤ RSize_{1/3}(f)`. -/
private theorem exists_relevant_reduction (f : BooleanFunction n) :
    ∃ (m : ℕ) (f' : BooleanFunction m),
      m ≤ sensitivity f * 4 ^ sensitivity f ∧
      sensitivity f' ≤ sensitivity f ∧
      coverNumber f ≤ coverNumber f' ∧
      randTreeSize (1 / 3) f' ≤ randTreeSize (1 / 3) f := by
  classical
  set R := relevantCoords f
  set m := R.card
  let e : Fin m ≃ R := (Fintype.equivFinOfCardEq (Fintype.card_coe R)).symm
  let embed : BitString m → BitString n := fun y i =>
    if h : i ∈ R then y (e.symm ⟨i, h⟩) else false
  let proj : BitString n → BitString m := fun x j => x (e j).1
  let f' : BooleanFunction m := fun y => f (embed y)
  have hf_eq : ∀ x : BitString n, f x = f' (proj x) := fun x => by
    refine eq_of_eq_on_relevantCoords fun i hi => ?_
    have hiR : i ∈ R := hi
    dsimp only [embed, proj]
    rw [dite_eq_left hiR, Equiv.apply_symm_apply]
  refine ⟨m, f', ?_, ?_, ?_, ?_⟩
  · exact card_relevant_le_sensitivity_mul_four_pow f
  · -- `s(f') ≤ s(f)`
    refine Finset.sup_le fun y _ => ?_
    have hinj : Set.InjOn (fun j : Fin m => (e j).1) (sensitiveCoords f' y : Set (Fin m)) :=
      fun j₁ _ j₂ _ h => e.injective (Subtype.ext h)
    have hsub : (sensitiveCoords f' y).image (fun j : Fin m => (e j).1) ⊆
        sensitiveCoords f (embed y) := by
      intro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      rw [mem_sensitiveCoords, isSensitiveCoord_iff]
      have hsens' := mem_sensitiveCoords.mp hj
      have hupd : embed (Function.update y j (!y j)) =
          Function.update (embed y) (e j).1 (!(embed y (e j).1)) := by
        funext k
        by_cases hk : k = (e j).1
        · subst hk
          have hmem : (e j).1 ∈ R := (e j).2
          simp only [embed, hmem, ↓reduceDIte, Function.update_self]
          have hsym : e.symm ⟨(e j).1, hmem⟩ = j := by simp
          rw [hsym, Function.update_self]
        · rw [Function.update_of_ne hk]
          by_cases hmem : k ∈ R
          · simp only [embed, hmem, ↓reduceDIte]
            have hne : e.symm ⟨k, hmem⟩ ≠ j := fun heq => hk (by
              have := congrArg (fun z => (e z).1) heq
              simpa using this)
            rw [Function.update_of_ne hne]
          · simp [embed, hmem]
      rw [← hupd]
      exact hsens'
    calc sensitivityAt f' y
        = ((sensitiveCoords f' y).image (fun j : Fin m => (e j).1)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (sensitiveCoords f (embed y)).card := Finset.card_le_card hsub
      _ ≤ sensitivity f := sensitivityAt_le_sensitivity f (embed y)
  · -- `Cov(f) ≤ Cov(f')`
    have hfor : ∀ b : Bool, coverNumberFor f b ≤ coverNumberFor f' b := fun b => by
      obtain ⟨C', hC', hc'⟩ := exists_isMonoCover_card_eq f' b
      let liftPA : BitString.PartialAssignment (Fin m) → BitString.PartialAssignment (Fin n) :=
        fun ρ i => if h : i ∈ R then ρ (e.symm ⟨i, h⟩) else none
      have hAgrees_lift : ∀ (ρ : BitString.PartialAssignment (Fin m)) (x : BitString n),
          (liftPA ρ).Agrees x ↔ ρ.Agrees (proj x) := fun ρ x => by
        constructor
        · intro h j c hj
          have hmem : (e j).1 ∈ R := (e j).2
          exact h (e j).1 c (by simp [liftPA, hmem, hj])
        · intro h i c hi
          by_cases hmem : i ∈ R
          · simp only [liftPA, hmem, ↓reduceDIte] at hi
            have := h (e.symm ⟨i, hmem⟩) c hi
            simpa [proj] using this
          · simp [liftPA, hmem] at hi
      have hcov : IsMonoCover f b (C'.image liftPA) := by
        rw [isMonoCover_iff] at hC' ⊢
        refine ⟨?_, ?_⟩
        · intro σ hσ
          rw [isMonoSubcube_iff]
          intro x hx
          obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hσ
          rw [hf_eq x]
          exact (isMonoSubcube_iff.mp (hC'.1 ρ hρ)) (proj x) ((hAgrees_lift ρ x).mp hx)
        · intro x hfx
          rw [hf_eq x] at hfx
          obtain ⟨ρ, hρ, hρx⟩ := hC'.2 (proj x) hfx
          exact ⟨liftPA ρ, Finset.mem_image_of_mem liftPA hρ, (hAgrees_lift ρ x).mpr hρx⟩
      calc coverNumberFor f b ≤ (C'.image liftPA).card := coverNumberFor_le hcov
        _ ≤ C'.card := Finset.card_image_le
        _ = coverNumberFor f' b := hc'
    rw [coverNumber_eq_add, coverNumber_eq_add]
    exact Nat.add_le_add (hfor false) (hfor true)
  · -- `RSize_{1/3}(f') ≤ RSize_{1/3}(f)`
    obtain ⟨t₀, ht₀⟩ := exists_decisionTree_computes f
    refine le_csInf ⟨(t₀.leafCount : ℝ), StdSimplex.single t₀,
      single_computes_of_computes ht₀ (by norm_num : (0 : ℝ) ≤ 1 / 3),
      expectedLeafCount_single t₀⟩ ?_
    rintro r ⟨μ, hμ, rfl⟩
    let μ' : RandomizedDecisionTree (Fin m) Bool := StdSimplex.map (pruneTree e) μ
    have hμ'_comp : μ'.Computes (1 / 3) f' := by
      intro y
      rw [RandomizedDecisionTree.errorProb_eq_sum, StdSimplex.weights_map,
        Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _]
      have hx := hμ (embed y)
      rw [RandomizedDecisionTree.errorProb_eq_sum] at hx
      refine le_trans ?_ hx
      refine Finset.sum_le_sum fun t _ => ?_
      dsimp only
      rw [eval_pruneTree e t y]
    have hexp_le : expectedLeafCount μ' ≤ expectedLeafCount μ := by
      unfold expectedLeafCount
      rw [StdSimplex.weights_map,
        Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _]
      refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (μ.weights_nonneg t)
      exact_mod_cast leafCount_pruneTree_le e t
    exact (randTreeSize_le_expectedLeafCount hμ'_comp).trans hexp_le

/-- `Nat.clog 2 k ≤ Real.logb 2 k + 1` for `1 ≤ k`. -/
private theorem clog_two_le_logb_add_one {k : ℕ} (hk : 1 ≤ k) :
    (Nat.clog 2 k : ℝ) ≤ Real.logb 2 (k : ℝ) + 1 := by
  by_cases hk1 : k = 1
  · subst hk1; simp
  · have hlt : 2 ^ (Nat.clog 2 k - 1) < k :=
      Nat.pow_pred_clog_lt_self 2 (by omega : 1 < k)
    have hlt_r : (2 : ℝ) ^ (Nat.clog 2 k - 1) < (k : ℝ) := by exact_mod_cast hlt
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (Nat.clog 2 k - 1) := by positivity
    have hlog : Real.logb 2 ((2 : ℝ) ^ (Nat.clog 2 k - 1)) ≤ Real.logb 2 (k : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) hpos hlt_r.le
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
    have hclog_pos : 1 ≤ Nat.clog 2 k := Nat.clog_pos (by omega) (by omega)
    have hsub : ((Nat.clog 2 k - 1 : ℕ) : ℝ) = (Nat.clog 2 k : ℝ) - 1 := by
      rw [Nat.cast_sub hclog_pos, Nat.cast_one]
    linarith

/-- `2 / 5 ≤ Real.logb 2 (4 / 3)` (since `4 = 2^2 ≤ (4 / 3)^5 = 1024 / 243`). -/
private theorem two_fifths_le_logb_four_thirds : (2 / 5 : ℝ) ≤ Real.logb 2 (4 / 3) := by
  have hpow : (4 : ℝ) ≤ (4 / 3 : ℝ) ^ 5 := by norm_num
  have hlog : Real.logb 2 (4 : ℝ) ≤ Real.logb 2 ((4 / 3 : ℝ) ^ 5) :=
    Real.logb_le_logb_of_le (by norm_num) (by norm_num) hpow
  have h4 : Real.logb 2 (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    norm_num
  rw [h4, Real.logb_pow] at hlog
  linarith

/-- **Theorem 24**: For every Boolean function `f : {0, 1}^n → {0, 1}`,
`log₂(Cov(f)) = O(s(f) * log₂(s(f)) * log₂(RSize_{1/3}(f)))`, with explicit constant `2500`:
`log₂(Cov(f)) ≤ 2500 * s(f) * log₂(6 * s(f) + 2) * log₂(RSize_{1/3}(f))`. -/
theorem log_coverNumber_le (f : BooleanFunction n) :
    Real.logb 2 (coverNumber f) ≤
      2500 * (sensitivity f : ℝ) * Real.logb 2 (6 * (sensitivity f : ℝ) + 2) *
        Real.logb 2 (randTreeSize (1 / 3) f) := by
  by_cases hconst : ∀ x y : BitString n, f x = f y
  · -- Constant function: `Cov(f) = 1`, so `log₂(Cov(f)) = 0 ≤ RHS`.
    have hcov1 : coverNumber f ≤ 1 := by
      rw [coverNumber_eq_sInf_total]
      let ρ₀ : BitString.PartialAssignment (Fin n) := BitString.PartialAssignment.empty
      refine (Nat.sInf_le (s := {k : ℕ | ∃ C : Finset (BitString.PartialAssignment (Fin n)),
        (∀ ρ ∈ C, IsMonoSubcube f false ρ ∨ IsMonoSubcube f true ρ) ∧
        (∀ x : BitString n, ∃ ρ ∈ C, ρ.Agrees x) ∧ C.card = k})
        ⟨{ρ₀}, ?_, fun x => ⟨ρ₀, Finset.mem_singleton_self _,
          BitString.PartialAssignment.agrees_empty x⟩, Finset.card_singleton _⟩)
      intro ρ hρ
      rw [Finset.mem_singleton.mp hρ]
      let x₀ : BitString n := fun _ => false
      cases h0 : f x₀
      · left; exact isMonoSubcube_iff.mpr fun x _ => by rw [hconst x x₀, h0]
      · right; exact isMonoSubcube_iff.mpr fun x _ => by rw [hconst x x₀, h0]
    have hcov_eq : coverNumber f = 1 := le_antisymm hcov1 (one_le_coverNumber f)
    rw [hcov_eq, Nat.cast_one, Real.logb_one]
    have h1 : 0 ≤ Real.logb 2 (6 * (sensitivity f : ℝ) + 2) :=
      Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (sensitivity f)])
    have h2 : 0 ≤ Real.logb 2 (randTreeSize (1 / 3) f) :=
      Real.logb_nonneg (by norm_num) (one_le_randTreeSize (by norm_num) f)
    positivity
  · push Not at hconst
    obtain ⟨x₀, y₀, hxy₀⟩ := hconst
    -- Non-constant function: `1 ≤ s(f)` and `4/3 ≤ RSize_{1/3}(f)`.
    have hs_pos : 1 ≤ sensitivity f := by
      by_contra h0
      have hs0 : sensitivity f = 0 := by omega
      have hrel_emp : relevantCoords f = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi
        obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hi).2
        have hpos : 0 < sensitivityAt f x :=
          Finset.card_pos.mpr ⟨i, mem_sensitiveCoords.mpr hx⟩
        have hle := sensitivityAt_le_sensitivity f x
        omega
      exact hxy₀ (eq_of_eq_on_relevantCoords fun i hi => by
        rw [hrel_emp] at hi; exact absurd hi (Finset.notMem_empty i))
    have hR_ge : (4 / 3 : ℝ) ≤ randTreeSize (1 / 3) f :=
      four_thirds_le_randTreeSize_of_not_const ⟨x₀, y₀, hxy₀⟩
    have hlogR_ge : (2 / 5 : ℝ) ≤ Real.logb 2 (randTreeSize (1 / 3) f) :=
      two_fifths_le_logb_four_thirds.trans
        (Real.logb_le_logb_of_le (by norm_num) (by norm_num) hR_ge)
    have hlogS_ge : (3 : ℝ) ≤ Real.logb 2 (6 * (sensitivity f : ℝ) + 2) := by
      have h8 : (8 : ℝ) ≤ 6 * (sensitivity f : ℝ) + 2 := by
        have : (1 : ℝ) ≤ (sensitivity f : ℝ) := by exact_mod_cast hs_pos
        linarith
      have hlog8 : Real.logb 2 (8 : ℝ) = 3 := by
        rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num)]
        norm_num
      rw [← hlog8]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) h8
    obtain ⟨m, f', hm_le, hs'_le, hcov_le, hR'_le⟩ := exists_relevant_reduction f
    have h9 := coverNumber_le_of_randTreeSize f'
    set E := 70 * (Nat.clog 2 (2 * blockNumber f' + 2) + 1)
    have hcov_r : (coverNumber f : ℝ) ≤ ((m : ℝ) + 1) * (12 * randTreeSize (1 / 3) f) ^ E := by
      calc (coverNumber f : ℝ) ≤ (coverNumber f' : ℝ) := by exact_mod_cast hcov_le
        _ ≤ ((m : ℝ) + 1) * (12 * randTreeSize (1 / 3) f') ^ E := h9
        _ ≤ ((m : ℝ) + 1) * (12 * randTreeSize (1 / 3) f) ^ E := by
            refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ (by linarith) E) (by positivity)
            have := one_le_randTreeSize (by norm_num : (0 : ℝ) ≤ 1 / 3) f'
            linarith
    have hcov_pos : (0 : ℝ) < (coverNumber f : ℝ) := by exact_mod_cast one_le_coverNumber f
    have hlog_split : Real.logb 2 (coverNumber f) ≤
        Real.logb 2 ((m : ℝ) + 1) + (E : ℝ) * Real.logb 2 (12 * randTreeSize (1 / 3) f) := by
      have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hcov_pos hcov_r
      rw [Real.logb_mul (by positivity) (by
            have : (0 : ℝ) < 12 * randTreeSize (1 / 3) f := by linarith
            exact (pow_pos this E).ne'),
          Real.logb_pow] at h1
      exact h1
    -- Bound `log₂(m + 1) ≤ 3 * s + 1 ≤ 4 * s`
    have hlog_m : Real.logb 2 ((m : ℝ) + 1) ≤ 4 * (sensitivity f : ℝ) := by
      have hm_pow : m + 1 ≤ 2 ^ (3 * sensitivity f + 1) := by
        calc m + 1 ≤ sensitivity f * 4 ^ sensitivity f + 1 := Nat.add_le_add_right hm_le 1
          _ ≤ 2 ^ sensitivity f * 4 ^ sensitivity f + 2 ^ (3 * sensitivity f) := by
              refine Nat.add_le_add (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)
                (Nat.one_le_pow _ _ (by omega))
          _ = 2 ^ (3 * sensitivity f) + 2 ^ (3 * sensitivity f) := by
              rw [show 4 = 2 ^ 2 from rfl, ← pow_mul, ← pow_add,
                show sensitivity f + 2 * sensitivity f = 3 * sensitivity f by omega]
          _ = 2 ^ (3 * sensitivity f + 1) := by rw [pow_succ, mul_two]
      have hm_r : (m : ℝ) + 1 ≤ (2 : ℝ) ^ (3 * sensitivity f + 1) := by exact_mod_cast hm_pow
      have h1 : Real.logb 2 ((m : ℝ) + 1) ≤ (3 * sensitivity f + 1 : ℕ) := by
        calc Real.logb 2 ((m : ℝ) + 1)
            ≤ Real.logb 2 ((2 : ℝ) ^ (3 * sensitivity f + 1)) :=
              Real.logb_le_logb_of_le (by norm_num) (by positivity) hm_r
          _ = ((3 * sensitivity f + 1 : ℕ) : ℝ) * Real.logb 2 2 := Real.logb_pow _ _ _
          _ = (3 * sensitivity f + 1 : ℕ) := by rw [Real.logb_self_eq_one (by norm_num), mul_one]
      have hs_r : (1 : ℝ) ≤ (sensitivity f : ℝ) := by exact_mod_cast hs_pos
      push_cast at h1
      linarith
    -- Bound `log₂(12 * R) ≤ 11 * log₂(R)`
    have hlog_12R : Real.logb 2 (12 * randTreeSize (1 / 3) f) ≤
        11 * Real.logb 2 (randTreeSize (1 / 3) f) := by
      rw [Real.logb_mul (by norm_num) (by linarith)]
      have h12 : Real.logb 2 (12 : ℝ) ≤ 4 := by
        calc Real.logb 2 (12 : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) :=
              Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
          _ = 4 := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
      linarith
    -- Bound `E ≤ 210 * s * log₂(6 * s + 2)` via Theorem 5 (`blockNumber f' ≤ (6 * s) ^ s`)
    have hE_le :
        (E : ℝ) ≤ 210 * (sensitivity f : ℝ) * Real.logb 2 (6 * (sensitivity f : ℝ) + 2) := by
      have hNbs : blockNumber f' ≤ (6 * sensitivity f) ^ sensitivity f := by
        calc blockNumber f' ≤ (6 * sensitivity f') ^ sensitivity f' := blockNumber_le f'
          _ ≤ (6 * sensitivity f) ^ sensitivity f' :=
              Nat.pow_le_pow_left (Nat.mul_le_mul_left 6 hs'_le) _
          _ ≤ (6 * sensitivity f) ^ sensitivity f :=
              Nat.pow_le_pow_right (by omega) hs'_le
      have h2Nbs : 2 * blockNumber f' + 2 ≤ (6 * sensitivity f + 2) ^ (sensitivity f + 1) := by
        have h1 : (6 * sensitivity f) ^ sensitivity f ≤ (6 * sensitivity f + 2) ^ sensitivity f :=
          Nat.pow_le_pow_left (by omega) _
        have h2 : 1 ≤ (6 * sensitivity f + 2) ^ sensitivity f := Nat.one_le_pow _ _ (by omega)
        calc 2 * blockNumber f' + 2
            ≤ 2 * (6 * sensitivity f + 2) ^ sensitivity f +
                2 * (6 * sensitivity f + 2) ^ sensitivity f := by omega
          _ = 4 * (6 * sensitivity f + 2) ^ sensitivity f := by ring
          _ ≤ (6 * sensitivity f + 2) * (6 * sensitivity f + 2) ^ sensitivity f :=
              Nat.mul_le_mul_right _ (by omega)
          _ = (6 * sensitivity f + 2) ^ (sensitivity f + 1) := by rw [pow_succ']
      have hclog_le : (Nat.clog 2 (2 * blockNumber f' + 2) : ℝ) ≤
          ((sensitivity f : ℝ) + 1) * Real.logb 2 (6 * (sensitivity f : ℝ) + 2) + 1 := by
        have h1 := clog_two_le_logb_add_one (show 1 ≤ 2 * blockNumber f' + 2 by omega)
        push_cast at h1
        have h2 : Real.logb 2 (2 * (blockNumber f' : ℝ) + 2) ≤
            Real.logb 2 ((6 * (sensitivity f : ℝ) + 2) ^ (sensitivity f + 1)) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast h2Nbs)
        rw [Real.logb_pow] at h2
        push_cast at h2
        linarith
      have hs_r : (1 : ℝ) ≤ (sensitivity f : ℝ) := by exact_mod_cast hs_pos
      have hE_cast : (E : ℝ) = 70 * ((Nat.clog 2 (2 * blockNumber f' + 2) : ℝ) + 1) := by
        dsimp only [E]; push_cast; ring
      rw [hE_cast]
      nlinarith
    have hlog_m' : Real.logb 2 ((m : ℝ) + 1) ≤
        10 * (sensitivity f : ℝ) * Real.logb 2 (6 * (sensitivity f : ℝ) + 2) *
          Real.logb 2 (randTreeSize (1 / 3) f) := by
      have hs_nn : (0 : ℝ) ≤ (sensitivity f : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hprod_le : (E : ℝ) * Real.logb 2 (12 * randTreeSize (1 / 3) f) ≤
        2310 * (sensitivity f : ℝ) * Real.logb 2 (6 * (sensitivity f : ℝ) + 2) *
          Real.logb 2 (randTreeSize (1 / 3) f) := by
      have hE_nn : (0 : ℝ) ≤ (E : ℝ) := Nat.cast_nonneg _
      have hlogR_nn : 0 ≤ Real.logb 2 (randTreeSize (1 / 3) f) := by linarith
      calc (E : ℝ) * Real.logb 2 (12 * randTreeSize (1 / 3) f)
          ≤ (210 * (sensitivity f : ℝ) * Real.logb 2 (6 * (sensitivity f : ℝ) + 2)) *
              (11 * Real.logb 2 (randTreeSize (1 / 3) f)) :=
            mul_le_mul hE_le hlog_12R (Real.logb_nonneg (by norm_num) (by linarith))
              (by positivity)
        _ = 2310 * (sensitivity f : ℝ) * Real.logb 2 (6 * (sensitivity f : ℝ) + 2) *
              Real.logb 2 (randTreeSize (1 / 3) f) := by ring
    have hs_nn : (0 : ℝ) ≤ (sensitivity f : ℝ) := Nat.cast_nonneg _
    have hterm_nn : 0 ≤ (sensitivity f : ℝ) * Real.logb 2 (6 * (sensitivity f : ℝ) + 2) *
        Real.logb 2 (randTreeSize (1 / 3) f) := by
      have : 0 ≤ Real.logb 2 (randTreeSize (1 / 3) f) := by linarith
      positivity
    linarith

/-- **Theorem 24 (DNF size corollary)**:
`log₂(DNFSize(f)) ≤ 2500 * s(f) * log₂(6 * s(f) + 2) * log₂(RSize_{1/3}(f))`. -/
theorem log_dnfSize_le (f : BooleanFunction n) :
    Real.logb 2 (dnfSize f) ≤
      2500 * (sensitivity f : ℝ) * Real.logb 2 (6 * (sensitivity f : ℝ) + 2) *
        Real.logb 2 (randTreeSize (1 / 3) f) := by
  by_cases h0 : dnfSize f = 0
  · rw [h0, Nat.cast_zero, Real.logb_zero]
    have h1 : 0 ≤ Real.logb 2 (6 * (sensitivity f : ℝ) + 2) :=
      Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (sensitivity f)])
    have h2 : 0 ≤ Real.logb 2 (randTreeSize (1 / 3) f) :=
      Real.logb_nonneg (by norm_num) (one_le_randTreeSize (by norm_num) f)
    positivity
  · have hpos : (0 : ℝ) < (dnfSize f : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
    exact (Real.logb_le_logb_of_le (by norm_num) hpos
      (by exact_mod_cast dnfSize_le_coverNumber f)).trans (log_coverNumber_le f)

/-- **Theorem 24 (CNF size corollary)**:
`log₂(CNFSize(f)) ≤ 2500 * s(f) * log₂(6 * s(f) + 2) * log₂(RSize_{1/3}(f))`. -/
theorem log_cnfSize_le (f : BooleanFunction n) :
    Real.logb 2 (cnfSize f) ≤
      2500 * (sensitivity f : ℝ) * Real.logb 2 (6 * (sensitivity f : ℝ) + 2) *
        Real.logb 2 (randTreeSize (1 / 3) f) := by
  by_cases h0 : cnfSize f = 0
  · rw [h0, Nat.cast_zero, Real.logb_zero]
    have h1 : 0 ≤ Real.logb 2 (6 * (sensitivity f : ℝ) + 2) :=
      Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (sensitivity f)])
    have h2 : 0 ≤ Real.logb 2 (randTreeSize (1 / 3) f) :=
      Real.logb_nonneg (by norm_num) (one_le_randTreeSize (by norm_num) f)
    positivity
  · have hpos : (0 : ℝ) < (cnfSize f : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
    exact (Real.logb_le_logb_of_le (by norm_num) hpos
      (by exact_mod_cast cnfSize_le_coverNumber f)).trans (log_coverNumber_le f)

/-- **Theorem 25**: For every Boolean function `f : {0, 1}^n → {0, 1}`,
`log₂(DSize(f)) = O(s(f)^2 * (log₂ s(f))^2 * (log₂ RSize_{1/3}(f))^2 * log₂(n + 1))`, with
explicit constant `13000000`. -/
theorem log_detTreeSize_le (f : BooleanFunction n) :
    Real.logb 2 (detTreeSize f) ≤
      13000000 * (sensitivity f : ℝ) ^ 2 *
        (Real.logb 2 (6 * (sensitivity f : ℝ) + 2)) ^ 2 *
        (Real.logb 2 (randTreeSize (1 / 3) f)) ^ 2 *
        Real.logb 2 ((n : ℝ) + 1) := by
  by_cases hconst : ∀ x y : BitString n, f x = f y
  · have hdt1 : detTreeSize f ≤ 1 := by
      let x₀ : BitString n := fun _ => false
      refine (detTreeSize_le (t := .leaf (f x₀)) fun x => ?_).trans (by simp [leafCount])
      exact (hconst x x₀).symm
    have hdt_eq : detTreeSize f = 1 := le_antisymm hdt1 (one_le_detTreeSize f)
    rw [hdt_eq, Nat.cast_one, Real.logb_one]
    have hlogn : 0 ≤ Real.logb 2 ((n : ℝ) + 1) :=
      Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    positivity
  · push Not at hconst
    obtain ⟨x₀, y₀, hxy₀⟩ := hconst
    have hs_pos : 1 ≤ sensitivity f := by
      by_contra h0
      have hs0 : sensitivity f = 0 := by omega
      have hrel_emp : relevantCoords f = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi
        obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hi).2
        have hpos : 0 < sensitivityAt f x :=
          Finset.card_pos.mpr ⟨i, mem_sensitiveCoords.mpr hx⟩
        have hle := sensitivityAt_le_sensitivity f x
        omega
      exact hxy₀ (eq_of_eq_on_relevantCoords fun i hi => by
        rw [hrel_emp] at hi; exact absurd hi (Finset.notMem_empty i))
    have hR_ge : (4 / 3 : ℝ) ≤ randTreeSize (1 / 3) f :=
      four_thirds_le_randTreeSize_of_not_const ⟨x₀, y₀, hxy₀⟩
    have hlogR_ge : (2 / 5 : ℝ) ≤ Real.logb 2 (randTreeSize (1 / 3) f) :=
      two_fifths_le_logb_four_thirds.trans
        (Real.logb_le_logb_of_le (by norm_num) (by norm_num) hR_ge)
    have hlogS_ge : (3 : ℝ) ≤ Real.logb 2 (6 * (sensitivity f : ℝ) + 2) := by
      have h8 : (8 : ℝ) ≤ 6 * (sensitivity f : ℝ) + 2 := by
        have : (1 : ℝ) ≤ (sensitivity f : ℝ) := by exact_mod_cast hs_pos
        linarith
      have hlog8 : Real.logb 2 (8 : ℝ) = 3 := by
        rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num)]
        norm_num
      rw [← hlog8]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) h8
    set B : ℝ := (sensitivity f : ℝ) * Real.logb 2 (6 * (sensitivity f : ℝ) + 2) *
      Real.logb 2 (randTreeSize (1 / 3) f)
    have hB_ge : (1 : ℝ) ≤ B := by
      have hs_r : (1 : ℝ) ≤ (sensitivity f : ℝ) := by exact_mod_cast hs_pos
      have h12 : (3 : ℝ) ≤ (sensitivity f : ℝ) * Real.logb 2 (6 * (sensitivity f : ℝ) + 2) := by
        nlinarith
      dsimp only [B]
      nlinarith
    have h24 : Real.logb 2 (coverNumber f) ≤ 2500 * B := by
      simpa only [B, mul_assoc] using log_coverNumber_le f
    have hL : (Nat.clog 2 (coverNumber f) : ℝ) ≤ 2501 * B := by
      have h1 := clog_two_le_logb_add_one (one_le_coverNumber f)
      linarith
    have h22 := log_detTreeSize_le_of_coverNumber f
    have hlogn : 0 ≤ Real.logb 2 ((n : ℝ) + 1) :=
      Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hL_nn : (0 : ℝ) ≤ (Nat.clog 2 (coverNumber f) : ℝ) := Nat.cast_nonneg _
    have hquad : 2 * (Nat.clog 2 (coverNumber f) : ℝ) *
        ((Nat.clog 2 (coverNumber f) : ℝ) + 1) ≤ 13000000 * B ^ 2 := by
      have hL1 : (Nat.clog 2 (coverNumber f) : ℝ) + 1 ≤ 2502 * B := by linarith
      nlinarith
    calc Real.logb 2 (detTreeSize f)
        ≤ 2 * (Nat.clog 2 (coverNumber f) : ℝ) * ((Nat.clog 2 (coverNumber f) : ℝ) + 1) *
            Real.logb 2 ((n : ℝ) + 1) := h22
      _ ≤ (13000000 * B ^ 2) * Real.logb 2 ((n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right hquad hlogn
      _ = 13000000 * (sensitivity f : ℝ) ^ 2 *
            (Real.logb 2 (6 * (sensitivity f : ℝ) + 2)) ^ 2 *
            (Real.logb 2 (randTreeSize (1 / 3) f)) ^ 2 *
            Real.logb 2 ((n : ℝ) + 1) := by
          dsimp only [B]; ring

end Papers.lipics_mfcs_2026_61
