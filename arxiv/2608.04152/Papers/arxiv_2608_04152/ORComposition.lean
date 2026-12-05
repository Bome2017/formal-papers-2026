module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daiki Suruga, "Zero-error expectation
   equals amortized query complexity", arXiv:2608.04152, https://arxiv.org/abs/2608.04152.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04152.ORMinimax
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# One-Sided Amortization for OR Compositions: Upper Bounds and Main Theorem
(`arXiv:2608.04152`, Section 7.3–7.4, Theorem 2)

Formalization of the subsampling expected-cost upper bound (`prop:or-expected-upper-bound`),
continuity from below (`lem:or-continuity`), worst-case upper bound
(`prop:or-worst-case-upper-bound`), and Theorem 2 (`thm:or-composition`) from Section 7
(`OR_composition.tex`) of Daiki Suruga, *Zero-error expectation equals amortized query complexity*
(`arXiv:2608.04152`).

## Main definitions

* `inspectBlocks`, `evalOrBlocks`, `subsampleAlg`: the random subsampling algorithm inspecting
  `s = ⌈n^(2/3)⌉` blocks exactly and running independent single-copy algorithms on the rest.

## Main results

* `choose_sub_div_choose_le_exp`: miss probability `C(n - k, s) / C(n, s) ≤ exp(-s * k / n)`.
* `limsup_expOneSidedComplexity_orComp_div_le` (Proposition `prop:or-expected-upper-bound`).
* `tendsto_zeroInputComplexity_nhdsLT` (Lemma `lem:or-continuity`).
* `limsup_worstOneSidedComplexity_orComp_div_le` (Proposition `prop:or-worst-case-upper-bound`).
* `tendsto_expOneSidedComplexity_orComp_div`, `tendsto_worstOneSidedComplexity_orComp_div`,
  `thm_or_composition` (Theorem `thm:or-composition`).
-/

public section

namespace Papers.arxiv_2608_04152

open Cslib Convexity Filter Topology Finset
open scoped BigOperators

/-! ### Subsampling construction and expected-cost upper bound (`OR_composition.tex:228-324`) -/

section SubsamplingAndExpectedUpper

variable {ι : Type*}

/-- Inspect blocks in `L` sequentially using `tExact`, halting with `true` as soon as a one-input
block is found, and otherwise running `cont`. -/
def inspectBlocks {n : ℕ} (tExact : DecisionTree ι Bool)
    (cont : DecisionTree (Fin n × ι) Bool) : List (Fin n) → DecisionTree (Fin n × ι) Bool
  | [] => cont
  | i :: rest =>
    (tExact.mapQueries (Prod.mk i)).bind fun b ↦
      if b then .leaf true else inspectBlocks tExact cont rest

/-- Run trees `T i` on every block `i ∈ L` and return the logical OR of their outputs. -/
def evalOrBlocks {n : ℕ} (T : Fin n → DecisionTree ι Bool) :
    List (Fin n) → DecisionTree (Fin n × ι) Bool
  | [] => .leaf false
  | i :: rest =>
    ((T i).mapQueries (Prod.mk i)).bind fun b ↦ (evalOrBlocks T rest).map fun r ↦ b || r

private theorem list_sum_map_toList {α : Type*} (s : Finset α) (g : α → ℕ) :
    (s.toList.map g).sum = ∑ i ∈ s, g i := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

private theorem eval_evalOrBlocks_eq_false_iff {n : ℕ} (T : Fin n → DecisionTree ι Bool)
    (L : List (Fin n)) (y : Fin n × ι → Bool) :
    (evalOrBlocks T L).eval y = false ↔ ∀ i ∈ L, (T i).eval (block y i) = false := by
  induction L with
  | nil => simp [evalOrBlocks]
  | cons i rest ih =>
    simp only [evalOrBlocks, DecisionTree.eval_bind, DecisionTree.eval_map,
      DecisionTree.eval_mapQueries, Bool.or_eq_false_iff, List.mem_cons, forall_eq_or_imp, ih]
    rfl

private theorem cost_evalOrBlocks {n : ℕ} (T : Fin n → DecisionTree ι Bool)
    (L : List (Fin n)) (y : Fin n × ι → Bool) :
    (evalOrBlocks T L).cost y = (L.map fun i ↦ (T i).cost (block y i)).sum := by
  induction L with
  | nil => simp [evalOrBlocks]
  | cons i rest ih =>
    have hbind : (evalOrBlocks T (i :: rest)).cost y =
        ((T i).mapQueries (Prod.mk i)).cost y +
          ((evalOrBlocks T rest).map fun r ↦ ((T i).mapQueries (Prod.mk i)).eval y || r).cost y :=
      DecisionTree.weightedCost_bind _ _ _ _
    have h1 : ((T i).mapQueries (Prod.mk i)).cost y = (T i).cost (block y i) :=
      DecisionTree.cost_mapQueries (Prod.mk i) (T i) y
    have h2 : ((evalOrBlocks T rest).map fun r ↦
        ((T i).mapQueries (Prod.mk i)).eval y || r).cost y = (evalOrBlocks T rest).cost y :=
      cost_map _ (evalOrBlocks T rest) y
    rw [hbind, h1, h2, ih, List.map_cons, List.sum_cons]

private theorem eval_inspectBlocks_of_exists {n : ℕ} (tExact : DecisionTree ι Bool)
    (cont : DecisionTree (Fin n × ι) Bool) (L : List (Fin n)) (y : Fin n × ι → Bool)
    (h : ∃ i ∈ L, tExact.eval (block y i) = true) :
    (inspectBlocks tExact cont L).eval y = true := by
  induction L with
  | nil => simp at h
  | cons i rest ih =>
    simp only [inspectBlocks, DecisionTree.eval_bind, DecisionTree.eval_mapQueries]
    rcases h with ⟨j, hj, hj1⟩
    cases hi : tExact.eval (block y i)
    · have hi' : tExact.eval (y ∘ Prod.mk i) = false := hi
      rw [hi']
      simp only [Bool.false_eq_true, ite_false]
      rcases List.mem_cons.mp hj with rfl | hmem
      · simp [hi] at hj1
      · exact ih ⟨j, hmem, hj1⟩
    · have hi' : tExact.eval (y ∘ Prod.mk i) = true := hi
      rw [hi']
      simp

private theorem eval_inspectBlocks_of_forall {n : ℕ} (tExact : DecisionTree ι Bool)
    (cont : DecisionTree (Fin n × ι) Bool) (L : List (Fin n)) (y : Fin n × ι → Bool)
    (h : ∀ i ∈ L, tExact.eval (block y i) = false) :
    (inspectBlocks tExact cont L).eval y = cont.eval y := by
  induction L with
  | nil => rfl
  | cons i rest ih =>
    simp only [inspectBlocks, DecisionTree.eval_bind, DecisionTree.eval_mapQueries]
    have hi : tExact.eval (y ∘ Prod.mk i) = false := h i (List.mem_cons_self ..)
    rw [hi]
    simp only [Bool.false_eq_true, ite_false]
    exact ih fun j hj ↦ h j (List.mem_cons_of_mem i hj)

private theorem cost_inspectBlocks_le_of_exists {n m : ℕ} {tExact : DecisionTree ι Bool}
    (hm : tExact.depth ≤ m) (cont : DecisionTree (Fin n × ι) Bool) (L : List (Fin n))
    (y : Fin n × ι → Bool) (h : ∃ i ∈ L, tExact.eval (block y i) = true) :
    (inspectBlocks tExact cont L).cost y ≤ L.length * m := by
  induction L with
  | nil => simp at h
  | cons i rest ih =>
    have hbind : (inspectBlocks tExact cont (i :: rest)).cost y =
        (tExact.mapQueries (Prod.mk i)).cost y +
          (if tExact.eval (block y i) = true then DecisionTree.leaf true
            else inspectBlocks tExact cont rest).cost y := by
      have h0 := DecisionTree.weightedCost_bind (tExact.mapQueries (Prod.mk i))
        (fun b ↦ if b then .leaf true else inspectBlocks tExact cont rest) (fun _ ↦ 1) y
      have hblk : y ∘ Prod.mk i = block y i := rfl
      simpa [inspectBlocks, DecisionTree.cost, DecisionTree.eval_mapQueries, hblk] using h0
    have h1 : (tExact.mapQueries (Prod.mk i)).cost y ≤ m := by
      rw [DecisionTree.cost_mapQueries]
      exact (tExact.cost_le_depth (block y i)).trans hm
    rw [hbind, List.length_cons, Nat.succ_mul]
    rcases h with ⟨j, hj, hj1⟩
    cases hi : tExact.eval (block y i)
    · simp only [Bool.false_eq_true, ite_false]
      rcases List.mem_cons.mp hj with rfl | hmem
      · simp [hi] at hj1
      · have h2 := ih ⟨j, hmem, hj1⟩
        omega
    · simp only [ite_true, DecisionTree.cost_leaf, add_zero]
      omega

private theorem cost_inspectBlocks_le_of_forall {n m : ℕ} {tExact : DecisionTree ι Bool}
    (hm : tExact.depth ≤ m) (cont : DecisionTree (Fin n × ι) Bool) (L : List (Fin n))
    (y : Fin n × ι → Bool) (h : ∀ i ∈ L, tExact.eval (block y i) = false) :
    (inspectBlocks tExact cont L).cost y ≤ L.length * m + cont.cost y := by
  induction L with
  | nil => simp [inspectBlocks]
  | cons i rest ih =>
    have hbind : (inspectBlocks tExact cont (i :: rest)).cost y =
        (tExact.mapQueries (Prod.mk i)).cost y +
          (if tExact.eval (block y i) = true then DecisionTree.leaf true
            else inspectBlocks tExact cont rest).cost y := by
      have h0 := DecisionTree.weightedCost_bind (tExact.mapQueries (Prod.mk i))
        (fun b ↦ if b then .leaf true else inspectBlocks tExact cont rest) (fun _ ↦ 1) y
      have hblk : y ∘ Prod.mk i = block y i := rfl
      simpa [inspectBlocks, DecisionTree.cost, DecisionTree.eval_mapQueries, hblk] using h0
    have h1 : (tExact.mapQueries (Prod.mk i)).cost y ≤ m := by
      rw [DecisionTree.cost_mapQueries]
      exact (tExact.cost_le_depth (block y i)).trans hm
    have hi : tExact.eval (block y i) = false := h i (List.mem_cons_self ..)
    rw [hbind, hi]
    simp only [Bool.false_eq_true, ite_false, List.length_cons, Nat.succ_mul]
    have h2 := ih fun j hj ↦ h j (List.mem_cons_of_mem i hj)
    omega

/-- Elementary miss-probability inequality `C(n - k, s) / C(n, s) ≤ exp(-s * k / n)` for
`n ≥ 1`, `k ≤ n`, `s ≤ n`. -/
theorem choose_sub_div_choose_le_exp {n k s : ℕ} (hn : 0 < n) (hk : k ≤ n) (hs : s ≤ n) :
    ((n - k).choose s : ℝ) / (n.choose s : ℝ) ≤ Real.exp (-(s : ℝ) * (k : ℝ) / (n : ℝ)) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hs_le : s ≤ n := Nat.le_of_succ_le hs
    by_cases hgt : n - k < s + 1
    · rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, zero_div]
      exact (Real.exp_pos _).le
    · push Not at hgt
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hns_pos : (0 : ℝ) < (n - s : ℕ) := Nat.cast_pos.mpr (by omega)
      have hch_pos : (0 : ℝ) < (n.choose s : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos hs_le)
      have hch1_pos : (0 : ℝ) < (n.choose (s + 1) : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos hs)
      have hstep_num : ((n - k).choose (s + 1) : ℝ) * ((s + 1 : ℕ) : ℝ) =
          ((n - k).choose s : ℝ) * ((n - k - s : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_succ_right_eq (n - k) s
      have hstep_den : (n.choose (s + 1) : ℝ) * ((s + 1 : ℕ) : ℝ) =
          (n.choose s : ℝ) * ((n - s : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_succ_right_eq n s
      have hratio : ((n - k).choose (s + 1) : ℝ) / (n.choose (s + 1) : ℝ) =
          (((n - k).choose s : ℝ) / (n.choose s : ℝ)) *
            (((n - k - s : ℕ) : ℝ) / ((n - s : ℕ) : ℝ)) := by
        have hs1 : ((s + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero s)
        field_simp [hch_pos.ne', hch1_pos.ne', hns_pos.ne']
        nlinarith [hstep_num, hstep_den]
      have hfac_le : ((n - k - s : ℕ) : ℝ) / ((n - s : ℕ) : ℝ) ≤ Real.exp (-(k : ℝ) / (n : ℝ)) := by
        have hcast1 : ((n - k - s : ℕ) : ℝ) = ((n - s : ℕ) : ℝ) - (k : ℝ) := by
          have h1 : n - k - s + k = n - s := by omega
          have h2 : (((n - k - s + k : ℕ) : ℝ)) = ((n - s : ℕ) : ℝ) := by exact_mod_cast h1
          push_cast at h2
          linarith
        have hns_le : ((n - s : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n s
        have hfrac : (k : ℝ) / (n : ℝ) ≤ (k : ℝ) / ((n - s : ℕ) : ℝ) := by
          rcases Nat.eq_zero_or_pos k with rfl | hkpos
          · simp
          · exact div_le_div_of_nonneg_left (Nat.cast_nonneg k) hns_pos hns_le
        have h1 : ((n - k - s : ℕ) : ℝ) / ((n - s : ℕ) : ℝ) =
            1 - (k : ℝ) / ((n - s : ℕ) : ℝ) := by
          rw [hcast1, sub_div, div_self hns_pos.ne']
        have h2 : 1 - (k : ℝ) / ((n - s : ℕ) : ℝ) ≤ 1 - (k : ℝ) / (n : ℝ) := by linarith
        have h3 : 1 - (k : ℝ) / (n : ℝ) ≤ Real.exp (-(k : ℝ) / (n : ℝ)) := by
          have hne : -(k : ℝ) / (n : ℝ) + 1 = 1 - (k : ℝ) / (n : ℝ) := by ring
          linarith [Real.add_one_le_exp (-(k : ℝ) / (n : ℝ)), hne]
        linarith
      rw [hratio]
      have hih := ih hs_le
      have hexp_eq : Real.exp (-(s : ℝ) * (k : ℝ) / (n : ℝ)) * Real.exp (-(k : ℝ) / (n : ℝ)) =
          Real.exp (-((s + 1 : ℕ) : ℝ) * (k : ℝ) / (n : ℝ)) := by
        rw [← Real.exp_add]
        congr 1
        push_cast
        ring
      calc (((n - k).choose s : ℝ) / (n.choose s : ℝ)) *
              (((n - k - s : ℕ) : ℝ) / ((n - s : ℕ) : ℝ))
          ≤ Real.exp (-(s : ℝ) * (k : ℝ) / (n : ℝ)) * Real.exp (-(k : ℝ) / (n : ℝ)) :=
            mul_le_mul hih hfac_le (by positivity) (Real.exp_pos _).le
        _ = Real.exp (-((s + 1 : ℕ) : ℝ) * (k : ℝ) / (n : ℝ)) := hexp_eq

/-- Elementary inequality `u * exp(-u) ≤ 1` for every real `u`. -/
private theorem mul_exp_neg_le_one (u : ℝ) : u * Real.exp (-u) ≤ 1 := by
  have h1 : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-u)).le
  rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2

/-- The subsampling algorithm for `OR_n ∘ f` with sample size `s ≤ n`
(`OR_composition.tex:257-266`). -/
noncomputable def subsampleAlg {n : ℕ} (tExact : DecisionTree ι Bool)
    (A : RandomizedDecisionTree ι Bool) {s : ℕ} (hs : s ≤ n) :
    RandomizedDecisionTree (Fin n × ι) Bool :=
  have hne : (Finset.powersetCard s (Finset.univ : Finset (Fin n))).Nonempty := by
    rw [Finset.powersetCard_nonempty]
    simpa using hs
  (simplexProd (uniformFinset (Finset.powersetCard s (Finset.univ : Finset (Fin n))) hne)
    (iidSimplex n A)).map fun p ↦
      inspectBlocks tExact (evalOrBlocks p.2 p.1ᶜ.toList) p.1.toList

/-- `subsampleAlg` has zero false-positive error and false-negative error at most `ε`. -/
private theorem validOneSided_subsampleAlg {f : (ι → Bool) → Bool} {X : Set (ι → Bool)}
    {tExact : DecisionTree ι Bool} (htExact : ∀ x : ι → Bool, tExact.eval x = f x)
    {A : RandomizedDecisionTree ι Bool} {ε : ℝ} (hA : ValidOneSided A f X ε)
    {n s : ℕ} (hs : s ≤ n) :
    ValidOneSided (subsampleAlg tExact A hs) (orComp f n) (powDomain X n) ε := by
  classical
  have hne : (Finset.powersetCard s (Finset.univ : Finset (Fin n))).Nonempty := by
    rw [Finset.powersetCard_nonempty]; simpa using hs
  let U := uniformFinset (Finset.powersetCard s (Finset.univ : Finset (Fin n))) hne
  constructor
  · intro y hy
    rw [falsePosProb_eq_zero_iff]
    intro t ht
    obtain ⟨⟨J, T⟩, hp, rfl⟩ := StdSimplex.exists_of_mem_support_map ht
    have hT := (mem_support_simplexProd_iff.mp hp).2
    have hall0 : ∀ i : Fin n, f (block y i) = false :=
      (orComp_eq_false_iff f n y).mp hy.2
    rw [eval_inspectBlocks_of_forall _ _ _ _ (fun i _ ↦ by rw [htExact, hall0 i])]
    rw [eval_evalOrBlocks_eq_false_iff]
    intro i _
    exact (falsePosProb_eq_zero_iff A (block y i)).mp
      (hA.1 (block y i) ⟨hy.1 i, hall0 i⟩) (T i) ((mem_support_iidSimplex_iff.mp hT) i)
  · intro y hy
    have hex1 : ∃ i₁ : Fin n, f (block y i₁) = true :=
      (orComp_eq_true_iff f n y).mp hy.2
    obtain ⟨i₁, hi₁⟩ := hex1
    rw [falseNegProb_eq_sum]
    dsimp only [subsampleAlg]
    rw [sum_weights_map, sum_weights_simplexProd]
    calc (U.weights.sum fun J w ↦ w * ((iidSimplex n A).weights.sum fun T v ↦
            v * if (inspectBlocks tExact (evalOrBlocks T Jᶜ.toList) J.toList).eval y = false
              then (1 : ℝ) else 0))
        ≤ U.weights.sum fun J w ↦ w * ε := by
          refine Finset.sum_le_sum fun J _ ↦ mul_le_mul_of_nonneg_left ?_ (U.weights_nonneg J)
          by_cases hiJ : i₁ ∈ J
          · have hzero : ((iidSimplex n A).weights.sum fun T v ↦
                v * if (inspectBlocks tExact (evalOrBlocks T Jᶜ.toList) J.toList).eval y = false
                  then (1 : ℝ) else 0) = 0 := by
              refine Finset.sum_eq_zero fun T _ ↦ ?_
              have htrue : (inspectBlocks tExact (evalOrBlocks T Jᶜ.toList) J.toList).eval y =
                  true := eval_inspectBlocks_of_exists _ _ _ _
                ⟨i₁, Finset.mem_toList.mpr hiJ, by rw [htExact, hi₁]⟩
              simp [htrue]
            rw [hzero]
            exact (falseNegProb_nonneg A (block y i₁)).trans (hA.2 (block y i₁) ⟨hy.1 i₁, hi₁⟩)
          · calc ((iidSimplex n A).weights.sum fun T v ↦
                    v * if (inspectBlocks tExact (evalOrBlocks T Jᶜ.toList) J.toList).eval y = false
                      then (1 : ℝ) else 0)
                ≤ (iidSimplex n A).weights.sum fun T v ↦
                    v * if (T i₁).eval (block y i₁) = false then (1 : ℝ) else 0 := by
                  refine Finset.sum_le_sum fun T _ ↦
                    mul_le_mul_of_nonneg_left ?_ ((iidSimplex n A).weights_nonneg T)
                  by_cases hhit : ∃ j ∈ J.toList, tExact.eval (block y j) = true
                  · rw [eval_inspectBlocks_of_exists _ _ _ _ hhit]
                    simp only [Bool.true_eq_false, ite_false]
                    split_ifs <;> norm_num
                  · push Not at hhit
                    have hall : ∀ j ∈ J.toList, tExact.eval (block y j) = false := fun j hj ↦
                      Bool.eq_false_iff.mpr (hhit j hj)
                    rw [eval_inspectBlocks_of_forall _ _ _ _ hall]
                    by_cases hres : (evalOrBlocks T Jᶜ.toList).eval y = false
                    · have hi1_false : (T i₁).eval (block y i₁) = false :=
                        (eval_evalOrBlocks_eq_false_iff T Jᶜ.toList y).mp hres i₁
                          (Finset.mem_toList.mpr (Finset.mem_compl.mpr hiJ))
                      simp [hres, hi1_false]
                    · rw [ite_eq_right hres]
                      split_ifs <;> norm_num
              _ = falseNegProb A (block y i₁) := by
                  rw [sum_weights_iidSimplex_eval A i₁
                    (fun t ↦ if t.eval (block y i₁) = false then (1 : ℝ) else 0),
                    falseNegProb_eq_sum]
              _ ≤ ε := hA.2 (block y i₁) ⟨hy.1 i₁, hi₁⟩
      _ = ε := by rw [← Finsupp.sum_mul, U.total, one_mul]

/-- Uniform expected-cost upper bound for `subsampleAlg` (`OR_composition.tex:279-321`). -/
private theorem expectedCost_subsampleAlg_le [Fintype ι] {f : (ι → Bool) → Bool}
    {X : Set (ι → Bool)} {tExact : DecisionTree ι Bool}
    (htExact : ∀ x : ι → Bool, tExact.eval x = f x) (htDepth : tExact.depth ≤ Fintype.card ι)
    {A : RandomizedDecisionTree ι Bool}
    (hADepth : ∀ t ∈ A.weights.support, t.depth ≤ Fintype.card ι)
    {c₀ : ℝ} (hc₀_nonneg : 0 ≤ c₀) (hAcost : ∀ x ∈ zeroInputs f X, A.expectedCost x ≤ c₀)
    {n s : ℕ} (hn : 0 < n) (hs0 : 0 < s) (hs : s ≤ n) {y : Fin n × ι → Bool}
    (hy : y ∈ powDomain X n) :
    (subsampleAlg tExact A hs).expectedCost y ≤
      n * c₀ + (Fintype.card ι : ℝ) * ((s : ℝ) + (n : ℝ) / (s : ℝ)) := by
  classical
  let m : ℕ := Fintype.card ι
  have hne : (Finset.powersetCard s (Finset.univ : Finset (Fin n))).Nonempty := by
    rw [Finset.powersetCard_nonempty]; simpa using hs
  let Pset := Finset.powersetCard s (Finset.univ : Finset (Fin n))
  let S₁ : Finset (Fin n) := Finset.univ.filter fun i ↦ f (block y i) = true
  let k : ℕ := S₁.card
  have hk_le : k ≤ n := by
    have := Finset.card_le_univ S₁
    simpa [k] using this
  let missSet : Finset (Finset (Fin n)) := Pset.filter fun J ↦ Disjoint J S₁
  have hmiss_eq : missSet = Finset.powersetCard s S₁ᶜ := by
    ext J
    simp [missSet, Pset, Finset.mem_powersetCard, Finset.subset_compl_iff_disjoint_right, and_comm]
  have hmiss_card : missSet.card = (n - k).choose s := by
    rw [hmiss_eq, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin]
  have hP_card : Pset.card = n.choose s := by
    simp [Pset, Finset.card_powersetCard]
  have hP_card_pos : (0 : ℝ) < Pset.card := Nat.cast_pos.mpr hne.card_pos
  have hA_le_m : ∀ x : ι → Bool, A.expectedCost x ≤ (m : ℝ) := fun x ↦ by
    rw [RandomizedDecisionTree.expectedCost_eq_sum]
    calc (A.weights.sum fun t w ↦ w * (t.cost x : ℝ))
        ≤ A.weights.sum fun t w ↦ w * (m : ℝ) :=
          Finset.sum_le_sum fun t ht ↦
            mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ((t.cost_le_depth x).trans (hADepth t ht)))
              (A.weights_nonneg t)
      _ = (m : ℝ) := by rw [← Finsupp.sum_mul, A.total, one_mul]
  -- Bound the inner expected cost for each sampled subset `J ∈ Pset`.
  have hJ_bound : ∀ J ∈ Pset,
      ((iidSimplex n A).weights.sum fun T v ↦
        v * ((inspectBlocks tExact (evalOrBlocks T Jᶜ.toList) J.toList).cost y : ℝ)) ≤
      (s : ℝ) * (m : ℝ) + if Disjoint J S₁ then ((n : ℝ) * c₀ + (k : ℝ) * (m : ℝ)) else 0 := by
    intro J hJ
    have hJlen : J.toList.length = s := by
      rw [Finset.length_toList, (Finset.mem_powersetCard.mp hJ).2]
    by_cases hdisj : Disjoint J S₁
    · simp only [hdisj, ite_true]
      have hall_false : ∀ i ∈ J.toList, tExact.eval (block y i) = false := by
        intro i hi
        rw [htExact]
        have hiJ : i ∈ J := Finset.mem_toList.mp hi
        have hnotS₁ : i ∉ S₁ := Finset.disjoint_left.mp hdisj hiJ
        simp only [S₁, Finset.mem_filter, mem_univ, true_and] at hnotS₁
        exact Bool.eq_false_iff.mpr hnotS₁
      have hstep : ∀ T : Fin n → DecisionTree ι Bool,
          ((inspectBlocks tExact (evalOrBlocks T Jᶜ.toList) J.toList).cost y : ℝ) ≤
            (s : ℝ) * (m : ℝ) +
              ∑ i : Fin n, if i ∈ Jᶜ then ((T i).cost (block y i) : ℝ) else 0 := by
        intro T
        have h1 := cost_inspectBlocks_le_of_forall htDepth (evalOrBlocks T Jᶜ.toList) J.toList y
          hall_false
        rw [hJlen, cost_evalOrBlocks] at h1
        have hNat : (Jᶜ.toList.map fun i ↦ (T i).cost (block y i)).sum =
            ∑ i ∈ Jᶜ, (T i).cost (block y i) := list_sum_map_toList Jᶜ _
        rw [hNat] at h1
        have hsum_list : ((∑ i ∈ Jᶜ, (T i).cost (block y i) : ℕ) : ℝ) =
            ∑ i : Fin n, if i ∈ Jᶜ then ((T i).cost (block y i) : ℝ) else 0 := by
          rw [Nat.cast_sum, Finset.sum_ite_mem, Finset.univ_inter]
        have h1R : ((inspectBlocks tExact (evalOrBlocks T Jᶜ.toList) J.toList).cost y : ℝ) ≤
            (s : ℝ) * (m : ℝ) + ((∑ i ∈ Jᶜ, (T i).cost (block y i) : ℕ) : ℝ) := by
          exact_mod_cast h1
        linarith [hsum_list]
      calc ((iidSimplex n A).weights.sum fun T v ↦
              v * ((inspectBlocks tExact (evalOrBlocks T Jᶜ.toList) J.toList).cost y : ℝ))
          ≤ (iidSimplex n A).weights.sum fun T v ↦
              v * ((s : ℝ) * (m : ℝ) +
                ∑ i : Fin n, if i ∈ Jᶜ then ((T i).cost (block y i) : ℝ) else 0) :=
            Finset.sum_le_sum fun T _ ↦
              mul_le_mul_of_nonneg_left (hstep T) ((iidSimplex n A).weights_nonneg T)
        _ = (s : ℝ) * (m : ℝ) +
              ∑ i : Fin n, A.weights.sum fun t w ↦
                w * if i ∈ Jᶜ then (t.cost (block y i) : ℝ) else 0 := by
            simp only [mul_add, Finsupp.sum, Finset.sum_add_distrib]
            have hconst : ∑ T ∈ (iidSimplex n A).weights.support,
                (iidSimplex n A).weights T * ((s : ℝ) * (m : ℝ)) = (s : ℝ) * (m : ℝ) := by
              rw [← Finset.sum_mul, show ∑ T ∈ (iidSimplex n A).weights.support,
                (iidSimplex n A).weights T = 1 from (iidSimplex n A).total, one_mul]
            rw [hconst]
            congr 1
            exact sum_weights_iidSimplex_sum A
              (fun i t ↦ if i ∈ Jᶜ then (t.cost (block y i) : ℝ) else 0)
        _ ≤ (s : ℝ) * (m : ℝ) + ((n : ℝ) * c₀ + (k : ℝ) * (m : ℝ)) := by
            refine add_le_add le_rfl ?_
            have hcoord : ∀ i : Fin n,
                (A.weights.sum fun t w ↦ w * if i ∈ Jᶜ then (t.cost (block y i) : ℝ) else 0) ≤
                  (if i ∈ S₁ then (m : ℝ) else c₀) := by
              intro i
              by_cases hiJc : i ∈ Jᶜ
              · simp only [hiJc, ite_true]
                rw [← RandomizedDecisionTree.expectedCost_eq_sum]
                by_cases hiS₁ : i ∈ S₁
                · simp only [hiS₁, ite_true]
                  exact hA_le_m (block y i)
                · simp only [hiS₁, ite_false]
                  have hf0 : f (block y i) = false := by
                    simp only [S₁, Finset.mem_filter, mem_univ, true_and] at hiS₁
                    exact Bool.eq_false_iff.mpr hiS₁
                  exact hAcost (block y i) ⟨hy i, hf0⟩
              · simp only [hiJc, ite_false, mul_zero]
                have hzero : (A.weights.sum fun _ _ ↦ (0 : ℝ)) = 0 := by simp [Finsupp.sum]
                rw [hzero]
                split_ifs
                · positivity
                · exact hc₀_nonneg
            calc ∑ i : Fin n, (A.weights.sum fun t w ↦
                    w * if i ∈ Jᶜ then (t.cost (block y i) : ℝ) else 0)
                ≤ ∑ i : Fin n, if i ∈ S₁ then (m : ℝ) else c₀ :=
                  Finset.sum_le_sum fun i _ ↦ hcoord i
              _ ≤ ∑ i : Fin n, (c₀ + if i ∈ S₁ then (m : ℝ) else 0) :=
                  Finset.sum_le_sum fun i _ ↦ by
                    split_ifs <;> linarith [hc₀_nonneg, Nat.cast_nonneg (α := ℝ) m]
              _ = (n : ℝ) * c₀ + (k : ℝ) * (m : ℝ) := by
                  simp [Finset.sum_add_distrib, k]
    · simp only [hdisj, ite_false, add_zero]
      rw [Finset.not_disjoint_iff] at hdisj
      obtain ⟨i₁, hi₁J, hi₁S₁⟩ := hdisj
      have hi₁true : tExact.eval (block y i₁) = true := by
        rw [htExact]
        exact (Finset.mem_filter.mp hi₁S₁).2
      calc ((iidSimplex n A).weights.sum fun T v ↦
              v * ((inspectBlocks tExact (evalOrBlocks T Jᶜ.toList) J.toList).cost y : ℝ))
          ≤ (iidSimplex n A).weights.sum fun T v ↦ v * ((s : ℝ) * (m : ℝ)) :=
            Finset.sum_le_sum fun T _ ↦ mul_le_mul_of_nonneg_left (by
              have h1 := cost_inspectBlocks_le_of_exists htDepth
                (evalOrBlocks T Jᶜ.toList) J.toList y ⟨i₁, Finset.mem_toList.mpr hi₁J, hi₁true⟩
              rw [hJlen] at h1
              exact_mod_cast h1) ((iidSimplex n A).weights_nonneg T)
        _ = (s : ℝ) * (m : ℝ) := by
            rw [← Finsupp.sum_mul, (iidSimplex n A).total, one_mul]
  -- Average over `J ∈ Pset` uniformly.
  rw [RandomizedDecisionTree.expectedCost_eq_sum]
  dsimp only [subsampleAlg]
  rw [sum_weights_map, sum_weights_simplexProd, sum_weights_uniformFinset]
  have havg : (∑ J ∈ Pset,
      ((iidSimplex n A).weights.sum fun T v ↦
        v * ((inspectBlocks tExact (evalOrBlocks T Jᶜ.toList) J.toList).cost y : ℝ))) /
        (Pset.card : ℝ) ≤
      (s : ℝ) * (m : ℝ) +
        ((missSet.card : ℝ) / (Pset.card : ℝ)) * ((n : ℝ) * c₀ + (k : ℝ) * (m : ℝ)) := by
    have hsum_le : ∑ J ∈ Pset,
        ((iidSimplex n A).weights.sum fun T v ↦
          v * ((inspectBlocks tExact (evalOrBlocks T Jᶜ.toList) J.toList).cost y : ℝ)) ≤
        ∑ J ∈ Pset, ((s : ℝ) * (m : ℝ) +
          if Disjoint J S₁ then ((n : ℝ) * c₀ + (k : ℝ) * (m : ℝ)) else 0) :=
      Finset.sum_le_sum hJ_bound
    have hrhs : ∑ J ∈ Pset, ((s : ℝ) * (m : ℝ) +
        if Disjoint J S₁ then ((n : ℝ) * c₀ + (k : ℝ) * (m : ℝ)) else 0) =
        (Pset.card : ℝ) * ((s : ℝ) * (m : ℝ)) +
          (missSet.card : ℝ) * ((n : ℝ) * c₀ + (k : ℝ) * (m : ℝ)) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite,
        Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hdiv := div_le_div_of_nonneg_right (hsum_le.trans_eq hrhs) hP_card_pos.le
    rw [add_div, mul_div_cancel_left₀ _ hP_card_pos.ne', mul_div_right_comm] at hdiv
    exact hdiv
  have hp_le_one : (missSet.card : ℝ) / (Pset.card : ℝ) ≤ 1 := by
    rw [div_le_one hP_card_pos]
    exact Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
  have hp_le_exp : (missSet.card : ℝ) / (Pset.card : ℝ) ≤
      Real.exp (-(s : ℝ) * (k : ℝ) / (n : ℝ)) := by
    rw [hmiss_card, hP_card]
    exact choose_sub_div_choose_le_exp hn hk_le hs
  have hk_exp_le : (k : ℝ) * Real.exp (-(s : ℝ) * (k : ℝ) / (n : ℝ)) ≤ (n : ℝ) / (s : ℝ) := by
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs0
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    let u : ℝ := (s : ℝ) * (k : ℝ) / (n : ℝ)
    have h1 := mul_exp_neg_le_one u
    have hneg : -(s : ℝ) * (k : ℝ) / (n : ℝ) = -u := by dsimp only [u]; ring
    rw [hneg]
    have h2 : (s : ℝ) / (n : ℝ) * ((k : ℝ) * Real.exp (-u)) ≤ 1 := by
      have : (s : ℝ) / (n : ℝ) * ((k : ℝ) * Real.exp (-u)) = u * Real.exp (-u) := by
        dsimp only [u]; ring
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (div_nonneg hn_pos.le hs_pos.le)
    have hcancel : (n : ℝ) / (s : ℝ) * ((s : ℝ) / (n : ℝ)) = 1 := by
      field_simp [hs_pos.ne', hn_pos.ne']
    calc (k : ℝ) * Real.exp (-u)
        = (n : ℝ) / (s : ℝ) * ((s : ℝ) / (n : ℝ) * ((k : ℝ) * Real.exp (-u))) := by
          rw [← mul_assoc, hcancel, one_mul]
      _ ≤ (n : ℝ) / (s : ℝ) * 1 := h3
      _ = (n : ℝ) / (s : ℝ) := mul_one _
  have hterm1 : ((missSet.card : ℝ) / (Pset.card : ℝ)) * ((n : ℝ) * c₀) ≤ (n : ℝ) * c₀ := by
    have : 0 ≤ (n : ℝ) * c₀ := by positivity
    nlinarith
  have hterm2 : ((missSet.card : ℝ) / (Pset.card : ℝ)) * ((k : ℝ) * (m : ℝ)) ≤
      (m : ℝ) * ((n : ℝ) / (s : ℝ)) := by
    have h1 : ((missSet.card : ℝ) / (Pset.card : ℝ)) * (k : ℝ) ≤ (n : ℝ) / (s : ℝ) :=
      (mul_le_mul_of_nonneg_right hp_le_exp (Nat.cast_nonneg k)).trans (by linarith)
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    calc ((missSet.card : ℝ) / (Pset.card : ℝ)) * ((k : ℝ) * (m : ℝ))
        = (m : ℝ) * (((missSet.card : ℝ) / (Pset.card : ℝ)) * (k : ℝ)) := by ring
      _ ≤ (m : ℝ) * ((n : ℝ) / (s : ℝ)) := mul_le_mul_of_nonneg_left h1 hm_nonneg
  calc (∑ J ∈ Pset,
          ((iidSimplex n A).weights.sum fun T v ↦
            v * ((inspectBlocks tExact (evalOrBlocks T Jᶜ.toList) J.toList).cost y : ℝ))) /
          (Pset.card : ℝ)
      ≤ (s : ℝ) * (m : ℝ) +
          ((missSet.card : ℝ) / (Pset.card : ℝ)) * ((n : ℝ) * c₀ + (k : ℝ) * (m : ℝ)) := havg
    _ = (s : ℝ) * (m : ℝ) + ((missSet.card : ℝ) / (Pset.card : ℝ)) * ((n : ℝ) * c₀) +
          ((missSet.card : ℝ) / (Pset.card : ℝ)) * ((k : ℝ) * (m : ℝ)) := by ring
    _ ≤ (s : ℝ) * (m : ℝ) + (n : ℝ) * c₀ + (m : ℝ) * ((n : ℝ) / (s : ℝ)) := by linarith
    _ = (n : ℝ) * c₀ + (m : ℝ) * ((s : ℝ) + (n : ℝ) / (s : ℝ)) := by ring

/-- Helper: `n ↦ (n : ℝ) ^ (-(1/3))` tends to `0`. -/
private theorem tendsto_nat_rpow_neg_third :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ ((1 : ℝ) / 3))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop)

/-- Helper: for `n ≥ 1`, `s_n := ⌈n^(2/3)⌉` satisfies `1 ≤ s_n ≤ n` and
`n^(2/3) ≤ s_n ≤ n^(2/3) + 1`. -/
private theorem subsampling_size_props (n : ℕ) (hn : 0 < n) :
    let s : ℕ := Nat.ceil ((n : ℝ) ^ ((2 : ℝ) / 3))
    0 < s ∧ s ≤ n ∧ (n : ℝ) ^ ((2 : ℝ) / 3) ≤ s ∧
      (s : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) + 1 := by
  intro s
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hrpos : 0 < (n : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos (by linarith) _
  have hrle : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (n : ℝ) := by
    calc (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      _ = (n : ℝ) := Real.rpow_one _
  refine ⟨Nat.ceil_pos.mpr hrpos, Nat.ceil_le.mpr hrle, Nat.le_ceil _,
    (Nat.ceil_lt_add_one hrpos.le).le⟩

/-- **Proposition (`prop:or-expected-upper-bound`, `OR_composition.tex:235-245`):**
for every Boolean partial function `f` with nonempty `X₀` and every `ε ∈ [0, 1]`,
`limsup_{n → ∞} R̄_{FP=0, FN≤ε}(OR_n ∘ f) / n ≤ c_ε(f)`. -/
theorem limsup_expOneSidedComplexity_orComp_div_le [Finite ι] {f : (ι → Bool) → Bool}
    {X : Set (ι → Bool)} (hX0 : (zeroInputs f X).Nonempty) {ε : ℝ} (hε : 0 ≤ ε) :
    limsup (fun n : ℕ ↦ expOneSidedComplexity (orComp f n) (powDomain X n) ε / n) atTop ≤
      zeroInputComplexity f X ε := by
  have := Fintype.ofFinite ι
  have hX : X.Nonempty := ⟨hX0.choose, hX0.choose_spec.1⟩
  obtain ⟨A, _, hA_val, _, hA_depth, hA_cost, _⟩ := exists_oneSided_saddlePoint hX0 hε
  obtain ⟨tExact, htExact, htDepth⟩ := exists_det_exact_bool f
  let m : ℝ := Fintype.card ι
  let r : ℕ → ℝ := fun n ↦
    if n = 0 then 0 else
      m * (((n : ℝ) ^ ((2 : ℝ) / 3) + 1) + (n : ℝ) / ((n : ℝ) ^ ((2 : ℝ) / 3)))
  have hr : r =o[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
    rw [Asymptotics.isLittleO_iff_tendsto' (by
      filter_upwards [eventually_gt_atTop 0] with n hn h0
      exact absurd (Nat.cast_eq_zero.mp h0) hn.ne')]
    have hdiv : ∀ᶠ n : ℕ in atTop,
        r n / (n : ℝ) = m * (((n : ℝ) ^ ((1 : ℝ) / 3))⁻¹ + (n : ℝ)⁻¹ +
          (((n : ℝ) ^ ((1 : ℝ) / 3))⁻¹) ^ 2) := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      set x : ℝ := (n : ℝ) ^ ((1 : ℝ) / 3)
      have hx_pos : 0 < x := Real.rpow_pos_of_pos hn_pos _
      have hx2 : (n : ℝ) ^ ((2 : ℝ) / 3) = x ^ 2 := by
        dsimp only [x]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
        norm_num
      have hx3 : (n : ℝ) = x ^ 3 := by
        dsimp only [x]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
        norm_num
      dsimp only [r]
      rw [ite_eq_right hn.ne', mul_div_assoc]
      congr 1
      rw [hx2, hx3]
      field_simp [hx_pos.ne']
    refine Tendsto.congr' (hdiv.mono fun _ h ↦ h.symm) ?_
    have h1 := tendsto_nat_rpow_neg_third
    have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h3 : Tendsto (fun n : ℕ ↦ (((n : ℝ) ^ ((1 : ℝ) / 3))⁻¹) ^ 2) atTop (𝓝 0) := by
      simpa using h1.pow 2
    simpa only [add_zero, mul_zero] using ((h1.add h2).add h3).const_mul m
  have hu_ge : IsBoundedUnder (· ≥ ·) atTop
      (fun n : ℕ ↦ expOneSidedComplexity (orComp f n) (powDomain X n) ε / n) := by
    refine ⟨0, eventually_map.mpr (Eventually.of_forall fun n ↦ ?_)⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact div_nonneg (expOneSidedComplexity_nonneg (powDomain_nonempty hX n) hε)
        (Nat.cast_nonneg n)
  refine limsup_le_of_add_isLittleO hr ?_ hu_ge
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨hs0, hs_le, hs_ge_rpow, hs_le_rpow⟩ := subsampling_size_props n hn
  let s : ℕ := Nat.ceil ((n : ℝ) ^ ((2 : ℝ) / 3))
  have hB_val := validOneSided_subsampleAlg htExact hA_val hs_le
  have hc₀_nonneg := zeroInputComplexity_nonneg hX0 hε
  have hB_cost : ∀ y ∈ powDomain X n, (subsampleAlg tExact A hs_le).expectedCost y ≤
      (n : ℝ) * zeroInputComplexity f X ε + r n := by
    intro y hy
    have h1 := expectedCost_subsampleAlg_le htExact htDepth hA_depth hc₀_nonneg hA_cost
      hn hs0 hs_le hy
    have hrpow_pos : 0 < (n : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hn_pos _
    have hdiv_le : (n : ℝ) / (s : ℝ) ≤ (n : ℝ) / ((n : ℝ) ^ ((2 : ℝ) / 3)) :=
      div_le_div_of_nonneg_left hn_pos.le hrpow_pos hs_ge_rpow
    have hm_nonneg : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    dsimp only [r]
    rw [ite_eq_right hn.ne']
    calc (subsampleAlg tExact A hs_le).expectedCost y
        ≤ (n : ℝ) * zeroInputComplexity f X ε + m * ((s : ℝ) + (n : ℝ) / (s : ℝ)) := h1
      _ ≤ (n : ℝ) * zeroInputComplexity f X ε +
            m * (((n : ℝ) ^ ((2 : ℝ) / 3) + 1) + (n : ℝ) / ((n : ℝ) ^ ((2 : ℝ) / 3))) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hs_le_rpow hdiv_le) hm_nonneg)
  have hle := expOneSidedComplexity_le (powDomain_nonempty hX n) hB_val hB_cost
  rw [div_le_iff₀ hn_pos, add_mul, div_mul_cancel₀ _ hn_pos.ne']
  linarith

end SubsamplingAndExpectedUpper

/-! ### Lemma `lem:or-continuity` and worst-case upper bound (`OR_composition.tex:329-504`) -/

section ContinuityAndWorstUpper

variable {ι : Type*} [Finite ι]

/-- **Lemma (`lem:or-continuity`, `OR_composition.tex:336-343`):**
`c_{ε'}(f) → c_ε(f)` as `ε' ↑ ε` for every `ε ∈ (0, 1]`. -/
theorem tendsto_zeroInputComplexity_nhdsLT {f : (ι → Bool) → Bool} {X : Set (ι → Bool)}
    (hX0 : (zeroInputs f X).Nonempty) {ε : ℝ} (hε0 : 0 < ε) :
    Tendsto (fun ε' : ℝ ↦ zeroInputComplexity f X ε') (𝓝[<] ε)
      (𝓝 (zeroInputComplexity f X ε)) := by
  have := Fintype.ofFinite ι
  obtain ⟨A, _, hA_val, _, _, hA_cost, _⟩ := exists_oneSided_saddlePoint hX0 hε0.le
  obtain ⟨tExact, htExact, htDepth⟩ := exists_det_exact_bool f
  let m : ℝ := Fintype.card ι
  let upper : ℝ → ℝ := fun ε' ↦ (ε' / ε) * zeroInputComplexity f X ε + (1 - ε' / ε) * m
  have hupper_tendsto : Tendsto upper (𝓝[<] ε) (𝓝 (zeroInputComplexity f X ε)) := by
    have hcont : Continuous upper := by fun_prop
    have hval : upper ε = zeroInputComplexity f X ε := by
      simp [upper, div_self hε0.ne']
    rw [← hval]
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tendsto ?_ ?_
  · have hev : ∀ᶠ ε' : ℝ in 𝓝[<] ε, 0 < ε' ∧ ε' < ε :=
      (eventually_nhdsWithin_of_forall fun _ h ↦ h).and
        (eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds hε0)) |> fun h ↦
          h.mono fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩
    exact hev.mono fun ε' ⟨h0, hlt⟩ ↦ zeroInputComplexity_anti hX0 h0.le hlt.le
  · have hev : ∀ᶠ ε' : ℝ in 𝓝[<] ε, 0 < ε' ∧ ε' < ε :=
      (eventually_nhdsWithin_of_forall fun _ h ↦ h).and
        (eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds hε0)) |> fun h ↦
          h.mono fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩
    refine hev.mono fun ε' ⟨h0, hlt⟩ ↦ ?_
    let lam : ℝ := ε' / ε
    have hlam0 : 0 ≤ lam := div_nonneg h0.le hε0.le
    have hlam1 : lam ≤ 1 := (div_le_one hε0).mpr hlt.le
    let B : RandomizedDecisionTree ι Bool :=
      simplexMix A (StdSimplex.single tExact) hlam0 hlam1
    have hB_val : ValidOneSided B f X ε' := by
      have ht_val := validOneSided_single_exact (X := X) (fun x _ ↦ htExact x) le_rfl
      constructor
      · intro x hx
        rw [falsePosProb_simplexMix, hA_val.1 x hx, ht_val.1 x hx]
        ring
      · intro x hx
        have ht_fn : falseNegProb (StdSimplex.single tExact) x = 0 :=
          le_antisymm (ht_val.2 x hx) (falseNegProb_nonneg _ _)
        rw [falseNegProb_simplexMix, ht_fn, mul_zero, add_zero]
        calc lam * falseNegProb A x ≤ lam * ε := mul_le_mul_of_nonneg_left (hA_val.2 x hx) hlam0
          _ = ε' := div_mul_cancel₀ ε' hε0.ne'
    refine zeroInputComplexity_le hX0 hB_val fun x hx ↦ ?_
    rw [RandomizedDecisionTree.expectedCost_eq_sum, sum_weights_simplexMix,
      ← RandomizedDecisionTree.expectedCost_eq_sum, ← RandomizedDecisionTree.expectedCost_eq_sum,
      RandomizedDecisionTree.expectedCost_single]
    have ht_le : (tExact.cost x : ℝ) ≤ m := Nat.cast_le.mpr ((tExact.cost_le_depth x).trans htDepth)
    exact add_le_add (mul_le_mul_of_nonneg_left (hA_cost x hx) hlam0)
      (mul_le_mul_of_nonneg_left ht_le (sub_nonneg.mpr hlam1))

/-- Local variance bound helper for `[0, C]`-valued scores. -/
private theorem simplex_var_le_sq_or {α : Type*} (p : StdSimplex ℝ α) (g : α → ℝ) {C : ℝ}
    (h0 : ∀ a ∈ p.weights.support, 0 ≤ g a) (hC : ∀ a ∈ p.weights.support, g a ≤ C) :
    let m := p.weights.sum fun a w ↦ w * g a
    (p.weights.sum fun a w ↦ w * (g a - m) ^ 2) ≤ C ^ 2 := by
  intro m
  have hvar_eq : (p.weights.sum fun a w ↦ w * (g a - m) ^ 2) =
      (p.weights.sum fun a w ↦ w * (g a) ^ 2) - m ^ 2 := by
    have h1 : ∀ a : α, p.weights a * (g a - m) ^ 2 =
        p.weights a * (g a) ^ 2 - 2 * m * (p.weights a * g a) + p.weights a * m ^ 2 := fun a ↦ by
      ring
    simp only [Finsupp.sum, h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    have htot : ∑ a ∈ p.weights.support, p.weights a = 1 := p.total
    rw [htot, one_mul]
    change (∑ a ∈ p.weights.support, p.weights a * (g a) ^ 2) - 2 * m * m + m ^ 2 =
      (∑ a ∈ p.weights.support, p.weights a * (g a) ^ 2) - m ^ 2
    ring
  rw [hvar_eq]
  have h2 : (p.weights.sum fun a w ↦ w * (g a) ^ 2) ≤ C ^ 2 := by
    calc (p.weights.sum fun a w ↦ w * (g a) ^ 2)
        ≤ p.weights.sum fun a w ↦ w * C ^ 2 :=
          Finset.sum_le_sum fun a ha ↦
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h0 a ha) (hC a ha) 2) (p.weights_nonneg a)
      _ = C ^ 2 := by rw [← Finsupp.sum_mul, p.total, one_mul]
  linarith [sq_nonneg m]

/-- **Proposition (`prop:or-worst-case-upper-bound`, `OR_composition.tex:371-381`):**
for every Boolean partial function `f` with nonempty `X₀` and every `ε ∈ (0, 1]`,
`limsup_{n → ∞} R_{FP=0, FN≤ε}(OR_n ∘ f) / n ≤ c_ε(f)`. -/
theorem limsup_worstOneSidedComplexity_orComp_div_le {f : (ι → Bool) → Bool}
    {X : Set (ι → Bool)} (hX0 : (zeroInputs f X).Nonempty) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    limsup (fun n : ℕ ↦ (worstOneSidedComplexity (orComp f n) (powDomain X n) ε : ℝ) / n) atTop ≤
      zeroInputComplexity f X ε := by
  classical
  have := Fintype.ofFinite ι
  have hu_ge : IsBoundedUnder (· ≥ ·) atTop
      (fun n : ℕ ↦ (worstOneSidedComplexity (orComp f n) (powDomain X n) ε : ℝ) / n) :=
    ⟨0, eventually_map.mpr (Eventually.of_forall fun n ↦ by positivity)⟩
  -- Case `ε = 1`: constant `false` leaf gives complexity 0.
  rcases eq_or_lt_of_le hε1 with rfl | hε_lt
  · have hzero : ∀ n : ℕ, worstOneSidedComplexity (orComp f n) (powDomain X n) 1 = 0 := fun n ↦ by
      refine Nat.eq_zero_of_le_zero ?_
      refine worstOneSidedComplexity_le (A := StdSimplex.single (.leaf false)) ?_ fun t ht y _ ↦ ?_
      · constructor
        · intro y _
          rw [falsePosProb_eq_zero_iff]
          intro t ht
          rw [support_weights_single, Finset.mem_singleton] at ht
          subst ht; rfl
        · intro y _
          rw [falseNegProb_eq_sum, StdSimplex.weights_single, Finsupp.sum_single_index (zero_mul _)]
          simp
      · rw [support_weights_single, Finset.mem_singleton] at ht
        subst ht; simp
    have hlim : Tendsto
        (fun n : ℕ ↦ (worstOneSidedComplexity (orComp f n) (powDomain X n) 1 : ℝ) / n)
        atTop (𝓝 0) := by
      simp only [hzero, Nat.cast_zero, zero_div]
      exact tendsto_const_nhds
    rw [hlim.limsup_eq]
    exact zeroInputComplexity_nonneg hX0 zero_le_one
  -- For `0 < ε < 1`: show `limsup ≤ c_{ε'}(f)` for every `ε' ∈ (0, ε)`, then take `ε' ↑ ε`.
  suffices hstep : ∀ ε' : ℝ, 0 < ε' → ε' < ε →
      limsup (fun n : ℕ ↦ (worstOneSidedComplexity (orComp f n) (powDomain X n) ε : ℝ) / n) atTop ≤
        zeroInputComplexity f X ε' by
    have hcont := tendsto_zeroInputComplexity_nhdsLT hX0 hε0
    have hev : ∀ᶠ ε' : ℝ in 𝓝[<] ε,
        limsup (fun n : ℕ ↦ (worstOneSidedComplexity (orComp f n) (powDomain X n) ε : ℝ) / n)
          atTop ≤ zeroInputComplexity f X ε' := by
      have h1 : ∀ᶠ ε' : ℝ in 𝓝[<] ε, 0 < ε' ∧ ε' < ε :=
        (eventually_nhdsWithin_of_forall fun _ h ↦ h).and
          (eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds hε0)) |> fun h ↦
            h.mono fun _ ⟨ha, hb⟩ ↦ ⟨hb, ha⟩
      exact h1.mono fun ε' ⟨h0, hlt⟩ ↦ hstep ε' h0 hlt
    exact ge_of_tendsto hcont hev
  intro ε' hε'0 hε'_lt
  obtain ⟨A, _, hA_val, _, hA_depth, hA_cost, _⟩ := exists_oneSided_saddlePoint hX0 hε'0.le
  obtain ⟨tExact, htExact, htDepth⟩ := exists_det_exact_bool f
  let m : ℕ := Fintype.card ι
  let mR : ℝ := m
  let c' : ℝ := zeroInputComplexity f X ε'
  have hc'_nonneg : 0 ≤ c' := zeroInputComplexity_nonneg hX0 hε'0.le
  let gap : ℝ := ε - ε'
  have hgap : 0 < gap := sub_pos.mpr hε'_lt
  -- Tail probability upper bound `max(exp(-n^(1/3)), m^2 / n^(1/3)) → 0`.
  have htail_zero : Tendsto (fun n : ℕ ↦
      max (Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 3)))) (mR ^ 2 * ((n : ℝ) ^ ((1 : ℝ) / 3))⁻¹))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 3)))) atTop (𝓝 0) := by
      have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 3)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
      exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hpow)
    have h2 : Tendsto (fun n : ℕ ↦ mR ^ 2 * ((n : ℝ) ^ ((1 : ℝ) / 3))⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_nat_rpow_neg_third.const_mul (mR ^ 2)
    simpa only [max_self] using h1.max h2
  have hev_tail : ∀ᶠ n : ℕ in atTop,
      max (Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 3)))) (mR ^ 2 * ((n : ℝ) ^ ((1 : ℝ) / 3))⁻¹) ≤ gap :=
    (htail_zero.eventually (gt_mem_nhds hgap)).mono fun _ h ↦ h.le
  -- Sublinear overhead `r n = (2 m + 1) * (n^(2/3) + 1) + 1 = o(n)`.
  let r : ℕ → ℝ := fun n ↦ (2 * mR + 1) * ((n : ℝ) ^ ((2 : ℝ) / 3) + 1) + 1
  have hr : r =o[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
    rw [Asymptotics.isLittleO_iff_tendsto' (by
      filter_upwards [eventually_gt_atTop 0] with n hn h0
      exact absurd (Nat.cast_eq_zero.mp h0) hn.ne')]
    have hdiv : ∀ᶠ n : ℕ in atTop,
        r n / (n : ℝ) = (2 * mR + 1) * (((n : ℝ) ^ ((1 : ℝ) / 3))⁻¹ + (n : ℝ)⁻¹) + (n : ℝ)⁻¹ := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      set x : ℝ := (n : ℝ) ^ ((1 : ℝ) / 3)
      have hx_pos : 0 < x := Real.rpow_pos_of_pos hn_pos _
      have hx2 : (n : ℝ) ^ ((2 : ℝ) / 3) = x ^ 2 := by
        dsimp only [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      have hx3 : (n : ℝ) = x ^ 3 := by
        dsimp only [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      dsimp only [r]
      rw [hx2, hx3]
      field_simp [hx_pos.ne']
    refine Tendsto.congr' (hdiv.mono fun _ h ↦ h.symm) ?_
    have h1 := tendsto_nat_rpow_neg_third
    have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa only [add_zero, mul_zero] using ((h1.add h2).const_mul (2 * mR + 1)).add h2
  refine limsup_le_of_add_isLittleO hr ?_ hu_ge
  filter_upwards [eventually_gt_atTop 0, hev_tail] with n hn htail
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨_, hs_le, hs_ge_rpow, hs_le_rpow⟩ := subsampling_size_props n hn
  let s : ℕ := Nat.ceil ((n : ℝ) ^ ((2 : ℝ) / 3))
  let K : ℕ := s
  let Ln : ℕ := Nat.ceil ((n : ℝ) * c' + mR * s + mR * K + (n : ℝ) ^ ((2 : ℝ) / 3))
  let Bsub := subsampleAlg tExact A hs_le
  let Btrunc : RandomizedDecisionTree (Fin n × ι) Bool := Bsub.map (truncate Ln false)
  have hBsub_val := validOneSided_subsampleAlg htExact hA_val hs_le
  -- Check `ValidOneSided Btrunc (orComp f n) (powDomain X n) ε`.
  have hBtrunc_val : ValidOneSided Btrunc (orComp f n) (powDomain X n) ε := by
    constructor
    · intro y hy
      rw [falsePosProb_eq_zero_iff]
      intro t ht
      obtain ⟨u, hu, rfl⟩ := StdSimplex.exists_of_mem_support_map ht
      by_cases hcost : u.cost y ≤ Ln
      · rw [eval_truncate_of_cost_le hcost]
        exact (falsePosProb_eq_zero_iff Bsub y).mp (hBsub_val.1 y hy) u hu
      · exact eval_truncate_of_cost_gt (not_le.mp hcost)
    · intro y hy
      -- `falseNegProb Btrunc y ≤ falseNegProb Bsub y + Pr[cost > Ln]`.
      have hsplit : falseNegProb Btrunc y ≤ falseNegProb Bsub y +
          Bsub.weights.sum fun u w ↦ w * if Ln < u.cost y then (1 : ℝ) else 0 := by
        rw [falseNegProb_eq_sum]
        dsimp only [Btrunc]
        rw [sum_weights_map, falseNegProb_eq_sum, Finsupp.sum, Finsupp.sum, Finsupp.sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun u _ ↦ ?_
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (Bsub.weights_nonneg u)
        by_cases hgt : Ln < u.cost y
        · simp only [hgt, ite_true]
          split_ifs <;> norm_num
        · simp only [hgt, ite_false, add_zero, eval_truncate_of_cost_le (not_lt.mp hgt)]
          exact le_rfl
      -- Bound `Pr_{u ~ Bsub}[Ln < u.cost y] ≤ gap`.
      have htrunc_le : (Bsub.weights.sum fun u w ↦ w * if Ln < u.cost y then (1 : ℝ) else 0) ≤
          gap := by
        have hne : (Finset.powersetCard s (Finset.univ : Finset (Fin n))).Nonempty := by
          rw [Finset.powersetCard_nonempty, Finset.card_univ, Fintype.card_fin]
          exact hs_le
        let Pset := Finset.powersetCard s (Finset.univ : Finset (Fin n))
        let S₁ : Finset (Fin n) := Finset.univ.filter fun i ↦ f (block y i) = true
        let k : ℕ := S₁.card
        have hk_le : k ≤ n := by
          have := Finset.card_le_univ S₁; simpa [k] using this
        let missSet : Finset (Finset (Fin n)) := Pset.filter fun J ↦ Disjoint J S₁
        have hmiss_eq : missSet = Finset.powersetCard s S₁ᶜ := by
          ext J
          simp [missSet, Pset, Finset.mem_powersetCard, Finset.subset_compl_iff_disjoint_right,
            and_comm]
        have hmiss_card : missSet.card = (n - k).choose s := by
          rw [hmiss_eq, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin]
        have hP_card : Pset.card = n.choose s := by simp [Pset, Finset.card_powersetCard]
        have hP_card_pos : (0 : ℝ) < Pset.card := Nat.cast_pos.mpr hne.card_pos
        dsimp only [Bsub, subsampleAlg]
        rw [sum_weights_map, sum_weights_simplexProd, sum_weights_uniformFinset]
        have hhit_zero : ∀ J ∈ Pset, ¬ Disjoint J S₁ →
            ((iidSimplex n A).weights.sum fun T v ↦
              v * if Ln < (inspectBlocks tExact (evalOrBlocks T Jᶜ.toList) J.toList).cost y
                then (1 : ℝ) else 0) = 0 := by
          intro J hJ hnd
          rw [Finset.not_disjoint_iff] at hnd
          obtain ⟨i₁, hi₁J, hi₁S₁⟩ := hnd
          have hi₁true : tExact.eval (block y i₁) = true := by
            rw [htExact]; exact (Finset.mem_filter.mp hi₁S₁).2
          have hJlen : J.toList.length = s := by
            rw [Finset.length_toList, (Finset.mem_powersetCard.mp hJ).2]
          refine Finset.sum_eq_zero fun T _ ↦ ?_
          have hcost_le :
              (inspectBlocks tExact (evalOrBlocks T Jᶜ.toList) J.toList).cost y ≤ Ln := by
            have h1 := cost_inspectBlocks_le_of_exists htDepth (evalOrBlocks T Jᶜ.toList)
              J.toList y ⟨i₁, Finset.mem_toList.mpr hi₁J, hi₁true⟩
            rw [hJlen] at h1
            have hsm_le : (s * m : ℝ) ≤ Ln := by
              have hceil := Nat.le_ceil
                ((n : ℝ) * c' + mR * s + mR * K + (n : ℝ) ^ ((2 : ℝ) / 3))
              have : (0 : ℝ) ≤ (n : ℝ) * c' + mR * K + (n : ℝ) ^ ((2 : ℝ) / 3) := by positivity
              dsimp only [Ln, mR] at hceil ⊢
              linarith
            have h1R : ((inspectBlocks tExact (evalOrBlocks T Jᶜ.toList) J.toList).cost y : ℝ) ≤
                (Ln : ℝ) := by
              have h1' : ((inspectBlocks tExact (evalOrBlocks T Jᶜ.toList) J.toList).cost y : ℝ) ≤
                  (s * m : ℝ) := by exact_mod_cast h1
              linarith
            exact_mod_cast h1R
          simp [not_lt.mpr hcost_le]
        by_cases hkK : K < k
        · -- Case `k > K`: truncation occurs only when `J` misses `S₁`, with prob `≤ exp(-n^(1/3))`.
          have hle_miss : (∑ J ∈ Pset,
              ((iidSimplex n A).weights.sum fun T v ↦
                v * if Ln < (inspectBlocks tExact (evalOrBlocks T Jᶜ.toList) J.toList).cost y
                  then (1 : ℝ) else 0)) / (Pset.card : ℝ) ≤
              (missSet.card : ℝ) / (Pset.card : ℝ) := by
            have hsum : ∑ J ∈ Pset, ((iidSimplex n A).weights.sum fun T v ↦
                v * if Ln < (inspectBlocks tExact (evalOrBlocks T Jᶜ.toList) J.toList).cost y
                  then (1 : ℝ) else 0) ≤ (missSet.card : ℝ) := by
              calc ∑ J ∈ Pset, ((iidSimplex n A).weights.sum fun T v ↦
                      v * if Ln < (inspectBlocks tExact (evalOrBlocks T Jᶜ.toList) J.toList).cost y
                        then (1 : ℝ) else 0)
                  ≤ ∑ J ∈ Pset, if Disjoint J S₁ then (1 : ℝ) else 0 := by
                    refine Finset.sum_le_sum fun J hJ ↦ ?_
                    by_cases hd : Disjoint J S₁
                    · simp only [hd, ite_true]
                      calc ((iidSimplex n A).weights.sum fun T v ↦
                              v * if Ln < (inspectBlocks tExact (evalOrBlocks T Jᶜ.toList)
                                J.toList).cost y then (1 : ℝ) else 0)
                          ≤ (iidSimplex n A).weights.sum fun T v ↦ v * 1 :=
                            Finset.sum_le_sum fun T _ ↦
                              mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num)
                                ((iidSimplex n A).weights_nonneg T)
                        _ = 1 := by rw [← Finsupp.sum_mul, (iidSimplex n A).total, one_mul]
                    · simp only [hd, ite_false]
                      exact (hhit_zero J hJ hd).le
                _ = (missSet.card : ℝ) := by
                    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
                      nsmul_eq_mul, mul_one]
            exact div_le_div_of_nonneg_right hsum hP_card_pos.le
          have hexp_le : (missSet.card : ℝ) / (Pset.card : ℝ) ≤
              Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 3))) := by
            rw [hmiss_card, hP_card]
            refine (choose_sub_div_choose_le_exp hn hk_le hs_le).trans ?_
            apply Real.exp_le_exp.mpr
            have hsk : (n : ℝ) ^ ((4 : ℝ) / 3) ≤ (s : ℝ) * (k : ℝ) := by
              have hk_ge : (s : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hkK.le
              have hr2 : ((n : ℝ) ^ ((2 : ℝ) / 3)) * ((n : ℝ) ^ ((2 : ℝ) / 3)) =
                  (n : ℝ) ^ ((4 : ℝ) / 3) := by
                rw [← Real.rpow_add hn_pos]; norm_num
              have hprod : ((n : ℝ) ^ ((2 : ℝ) / 3)) * ((n : ℝ) ^ ((2 : ℝ) / 3)) ≤
                  (s : ℝ) * (k : ℝ) :=
                mul_le_mul hs_ge_rpow (hs_ge_rpow.trans hk_ge)
                  (Real.rpow_pos_of_pos hn_pos _).le (Nat.cast_nonneg s)
              linarith
            have hdiv_ge : (n : ℝ) ^ ((1 : ℝ) / 3) ≤ (s : ℝ) * (k : ℝ) / (n : ℝ) := by
              rw [le_div_iff₀ hn_pos]
              have hmul : (n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) = (n : ℝ) ^ ((4 : ℝ) / 3) := by
                calc (n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ)
                    = (n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
                  _ = (n : ℝ) ^ ((4 : ℝ) / 3) := by rw [← Real.rpow_add hn_pos]; norm_num
              linarith
            have hneg : -(s : ℝ) * (k : ℝ) / (n : ℝ) = -((s : ℝ) * (k : ℝ) / (n : ℝ)) := by ring
            dsimp only [s] at hneg hdiv_ge
            linarith
          exact (hle_miss.trans hexp_le).trans ((le_max_left _ _).trans htail)
        · -- Case `k ≤ K`: apply Chebyshev conditional on each missing `J`.
          push Not at hkK
          have hJ_cheb : ∀ J ∈ Pset,
              ((iidSimplex n A).weights.sum fun T v ↦
                v * if Ln < (inspectBlocks tExact (evalOrBlocks T Jᶜ.toList) J.toList).cost y
                  then (1 : ℝ) else 0) ≤ mR ^ 2 * ((n : ℝ) ^ ((1 : ℝ) / 3))⁻¹ := by
            intro J hJ
            by_cases hdisj : Disjoint J S₁
            · have hJlen : J.toList.length = s := by
                rw [Finset.length_toList, (Finset.mem_powersetCard.mp hJ).2]
              have hall_false : ∀ i ∈ J.toList, tExact.eval (block y i) = false := by
                intro i hi
                rw [htExact]
                have hnotS₁ : i ∉ S₁ := Finset.disjoint_left.mp hdisj (Finset.mem_toList.mp hi)
                simp only [S₁, Finset.mem_filter, mem_univ, true_and] at hnotS₁
                exact Bool.eq_false_iff.mpr hnotS₁
              let Xf : Fin n → DecisionTree ι Bool → ℝ :=
                fun i t ↦ if i ∈ Jᶜ then (t.cost (block y i) : ℝ) else 0
              have hsum_mean : ∑ i : Fin n, (A.weights.sum fun t w ↦ w * Xf i t) ≤
                  (n : ℝ) * c' + mR * K := by
                have hcoord : ∀ i : Fin n, (A.weights.sum fun t w ↦ w * Xf i t) ≤
                    (if i ∈ S₁ then mR else c') := by
                  intro i
                  by_cases hiJc : i ∈ Jᶜ
                  · simp only [Xf, hiJc, ite_true]
                    rw [← RandomizedDecisionTree.expectedCost_eq_sum]
                    by_cases hiS₁ : i ∈ S₁
                    · simp only [hiS₁, ite_true]
                      rw [RandomizedDecisionTree.expectedCost_eq_sum]
                      calc (A.weights.sum fun t w ↦ w * (t.cost (block y i) : ℝ))
                          ≤ A.weights.sum fun t w ↦ w * mR :=
                            Finset.sum_le_sum fun t ht ↦
                              mul_le_mul_of_nonneg_left
                                (Nat.cast_le.mpr ((t.cost_le_depth _).trans (hA_depth t ht)))
                                (A.weights_nonneg t)
                        _ = mR := by rw [← Finsupp.sum_mul, A.total, one_mul]
                    · simp only [hiS₁, ite_false]
                      have hf0 : f (block y i) = false := by
                        simp only [S₁, Finset.mem_filter, mem_univ, true_and] at hiS₁
                        exact Bool.eq_false_iff.mpr hiS₁
                      exact hA_cost (block y i) ⟨hy.1 i, hf0⟩
                  · simp only [Xf, hiJc, ite_false, mul_zero]
                    have hzero : (A.weights.sum fun _ _ ↦ (0 : ℝ)) = 0 := by simp [Finsupp.sum]
                    rw [hzero]
                    split_ifs
                    · positivity
                    · exact hc'_nonneg
                calc ∑ i : Fin n, (A.weights.sum fun t w ↦ w * Xf i t)
                    ≤ ∑ i : Fin n, if i ∈ S₁ then mR else c' :=
                      Finset.sum_le_sum fun i _ ↦ hcoord i
                  _ ≤ ∑ i : Fin n, (c' + if i ∈ S₁ then mR else 0) :=
                      Finset.sum_le_sum fun i _ ↦ by
                        split_ifs <;> linarith [hc'_nonneg, Nat.cast_nonneg (α := ℝ) m]
                  _ = (n : ℝ) * c' + (k : ℝ) * mR := by simp [Finset.sum_add_distrib, k]
                  _ ≤ (n : ℝ) * c' + mR * K := by
                      have hkK' : (k : ℝ) ≤ K := Nat.cast_le.mpr hkK
                      nlinarith [Nat.cast_nonneg (α := ℝ) m]
              let thresh : ℝ := (n : ℝ) ^ ((2 : ℝ) / 3)
              have hthresh_pos : 0 < thresh := Real.rpow_pos_of_pos hn_pos _
              have hmono : ((iidSimplex n A).weights.sum fun T v ↦
                  v * if Ln < (inspectBlocks tExact (evalOrBlocks T Jᶜ.toList) J.toList).cost y
                    then (1 : ℝ) else 0) ≤
                  (iidSimplex n A).weights.sum fun T v ↦
                    v * if (∑ i : Fin n, (A.weights.sum fun t w ↦ w * Xf i t)) + thresh ≤
                        ∑ i : Fin n, Xf i (T i) then (1 : ℝ) else 0 := by
                refine Finset.sum_le_sum fun T _ ↦
                  mul_le_mul_of_nonneg_left ?_ ((iidSimplex n A).weights_nonneg T)
                by_cases hgt :
                    Ln < (inspectBlocks tExact (evalOrBlocks T Jᶜ.toList) J.toList).cost y
                · have h1 := cost_inspectBlocks_le_of_forall htDepth
                    (evalOrBlocks T Jᶜ.toList) J.toList y hall_false
                  rw [hJlen, cost_evalOrBlocks] at h1
                  have hNat : (Jᶜ.toList.map fun i ↦ (T i).cost (block y i)).sum =
                      ∑ i ∈ Jᶜ, (T i).cost (block y i) := list_sum_map_toList Jᶜ _
                  rw [hNat] at h1
                  have hsum_list : ((∑ i ∈ Jᶜ, (T i).cost (block y i) : ℕ) : ℝ) =
                      ∑ i : Fin n, Xf i (T i) := by
                    rw [Nat.cast_sum]
                    dsimp only [Xf]
                    rw [Finset.sum_ite_mem, Finset.univ_inter]
                  have h1R :
                      ((inspectBlocks tExact (evalOrBlocks T Jᶜ.toList) J.toList).cost y : ℝ) ≤
                        mR * (s : ℝ) + ∑ i : Fin n, Xf i (T i) := by
                    have h1' :
                        ((inspectBlocks tExact (evalOrBlocks T Jᶜ.toList) J.toList).cost y : ℝ) ≤
                          (s : ℝ) * (m : ℝ) + ((∑ i ∈ Jᶜ, (T i).cost (block y i) : ℕ) : ℝ) := by
                      exact_mod_cast h1
                    dsimp only [mR]
                    linarith [hsum_list]
                  have hgtR : (Ln : ℝ) <
                      ((inspectBlocks tExact (evalOrBlocks T Jᶜ.toList) J.toList).cost y : ℝ) :=
                    Nat.cast_lt.mpr hgt
                  have hceil : (n : ℝ) * c' + mR * s + mR * K + thresh ≤ (Ln : ℝ) :=
                    Nat.le_ceil _
                  have hge : (∑ i : Fin n, (A.weights.sum fun t w ↦ w * Xf i t)) + thresh ≤
                      ∑ i : Fin n, Xf i (T i) := by linarith
                  simp [hgt, hge]
                · simp only [hgt, ite_false]
                  split_ifs <;> norm_num
              have hcheb := iidSimplex_chebyshev A Xf hthresh_pos
              have hvar_bound : ∑ i : Fin n, (A.weights.sum fun t w ↦
                  w * (Xf i t - (A.weights.sum fun u v ↦ v * Xf i u)) ^ 2) ≤ (n : ℝ) * mR ^ 2 := by
                calc ∑ i : Fin n, (A.weights.sum fun t w ↦
                        w * (Xf i t - (A.weights.sum fun u v ↦ v * Xf i u)) ^ 2)
                    ≤ ∑ _i : Fin n, mR ^ 2 :=
                      Finset.sum_le_sum fun i _ ↦ simplex_var_le_sq_or A (Xf i)
                        (fun t _ ↦ by dsimp only [Xf]; split_ifs <;> positivity)
                        (fun t ht ↦ by
                          dsimp only [Xf]
                          split_ifs
                          · exact Nat.cast_le.mpr ((t.cost_le_depth _).trans (hA_depth t ht))
                          · positivity)
                  _ = (n : ℝ) * mR ^ 2 := by simp
              have hdiv_eq : ((n : ℝ) * mR ^ 2) / thresh ^ 2 =
                  mR ^ 2 * ((n : ℝ) ^ ((1 : ℝ) / 3))⁻¹ := by
                set x : ℝ := (n : ℝ) ^ ((1 : ℝ) / 3)
                have hx_pos : 0 < x := Real.rpow_pos_of_pos hn_pos _
                have hx2 : thresh = x ^ 2 := by
                  dsimp only [thresh, x]
                  rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
                have hx3 : (n : ℝ) = x ^ 3 := by
                  dsimp only [x]
                  rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
                rw [hx2, hx3]
                field_simp [hx_pos.ne']
              calc ((iidSimplex n A).weights.sum fun T v ↦
                      v * if Ln < (inspectBlocks tExact (evalOrBlocks T Jᶜ.toList)
                        J.toList).cost y then (1 : ℝ) else 0)
                  ≤ _ := hmono
                _ ≤ _ := hcheb
                _ ≤ ((n : ℝ) * mR ^ 2) / thresh ^ 2 :=
                    div_le_div_of_nonneg_right hvar_bound (sq_nonneg thresh)
                _ = mR ^ 2 * ((n : ℝ) ^ ((1 : ℝ) / 3))⁻¹ := hdiv_eq
            · rw [hhit_zero J hJ hdisj]
              positivity
          calc (∑ J ∈ Pset,
                  ((iidSimplex n A).weights.sum fun T v ↦
                    v * if Ln < (inspectBlocks tExact (evalOrBlocks T Jᶜ.toList) J.toList).cost y
                      then (1 : ℝ) else 0)) / (Pset.card : ℝ)
              ≤ (∑ _J ∈ Pset, (mR ^ 2 * ((n : ℝ) ^ ((1 : ℝ) / 3))⁻¹)) / (Pset.card : ℝ) :=
                div_le_div_of_nonneg_right (Finset.sum_le_sum hJ_cheb) hP_card_pos.le
            _ = mR ^ 2 * ((n : ℝ) ^ ((1 : ℝ) / 3))⁻¹ := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hP_card_pos.ne']
            _ ≤ gap := (le_max_right _ _).trans htail
      have hsub_le := hBsub_val.2 y hy
      linarith
  have hworst_le : worstOneSidedComplexity (orComp f n) (powDomain X n) ε ≤ Ln := by
    refine worstOneSidedComplexity_le hBtrunc_val fun t ht y _ ↦ ?_
    obtain ⟨u, _, rfl⟩ := StdSimplex.exists_of_mem_support_map ht
    exact ((truncate Ln false u).cost_le_depth y).trans (depth_truncate_le Ln false u)
  have hLn_le : (Ln : ℝ) ≤ (n : ℝ) * c' + r n := by
    have harg : 0 ≤ (n : ℝ) * c' + mR * s + mR * K + (n : ℝ) ^ ((2 : ℝ) / 3) := by positivity
    have hceil_lt := Nat.ceil_lt_add_one harg
    have hms : mR * (s : ℝ) ≤ mR * ((n : ℝ) ^ ((2 : ℝ) / 3) + 1) :=
      mul_le_mul_of_nonneg_left hs_le_rpow (Nat.cast_nonneg m)
    dsimp only [Ln, K, r] at hceil_lt ⊢
    linarith
  have hcast_le : (worstOneSidedComplexity (orComp f n) (powDomain X n) ε : ℝ) ≤
      (n : ℝ) * c' + r n := (Nat.cast_le.mpr hworst_le).trans hLn_le
  rw [div_le_iff₀ hn_pos, add_mul, div_mul_cancel₀ _ hn_pos.ne']
  linarith

/-- **Theorem 2, expected-cost part (`thm:or-composition`, `OR_composition.tex:65-74`):**
for every Boolean partial function `f` with nonempty `X₀` and every `ε ∈ [0, 1]`,
`lim_{n → ∞} R̄_{FP=0, FN≤ε}(OR_n ∘ f) / n = c_ε(f)`. -/
theorem tendsto_expOneSidedComplexity_orComp_div {f : (ι → Bool) → Bool} {X : Set (ι → Bool)}
    (hX0 : (zeroInputs f X).Nonempty) {ε : ℝ} (hε0 : 0 ≤ ε) :
    Tendsto (fun n : ℕ ↦ expOneSidedComplexity (orComp f n) (powDomain X n) ε / n) atTop
      (𝓝 (zeroInputComplexity f X ε)) := by
  have := Fintype.ofFinite ι
  have hX : X.Nonempty := ⟨hX0.choose, hX0.choose_spec.1⟩
  have hmem : ∀ n : ℕ, 0 ≤ expOneSidedComplexity (orComp f n) (powDomain X n) ε / n ∧
      expOneSidedComplexity (orComp f n) (powDomain X n) ε / n ≤ Fintype.card ι := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      refine ⟨div_nonneg (expOneSidedComplexity_nonneg (powDomain_nonempty hX n) hε0) hnR.le, ?_⟩
      rw [div_le_iff₀ hnR]
      have hle := expOneSidedComplexity_le_card (f := orComp f n) (powDomain_nonempty hX n) hε0
      simpa [Fintype.card_prod, Nat.cast_mul, mul_comm] using hle
  obtain ⟨hu_le, hu_ge⟩ := isBoundedUnder_of_mem_Icc hmem
  have hlow : zeroInputComplexity f X ε ≤
      liminf (fun n : ℕ ↦ expOneSidedComplexity (orComp f n) (powDomain X n) ε / n) atTop := by
    refine le_liminf_of_tendsto_le tendsto_const_nhds ?_ hu_le
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [le_div_iff₀ hnR, mul_comm]
    exact mul_zeroInputComplexity_le_expOneSided hX0 hε0 hn
  have hup := limsup_expOneSidedComplexity_orComp_div_le hX0 hε0
  exact tendsto_of_le_liminf_of_limsup_le hlow hup hu_le hu_ge

/-- **Theorem 2, worst-case part (`thm:or-composition`, `OR_composition.tex:75-83`):**
for every Boolean partial function `f` with nonempty `X₀` and every `ε ∈ (0, 1]`,
`lim_{n → ∞} R_{FP=0, FN≤ε}(OR_n ∘ f) / n = c_ε(f)`. -/
theorem tendsto_worstOneSidedComplexity_orComp_div {f : (ι → Bool) → Bool} {X : Set (ι → Bool)}
    (hX0 : (zeroInputs f X).Nonempty) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    Tendsto (fun n : ℕ ↦ (worstOneSidedComplexity (orComp f n) (powDomain X n) ε : ℝ) / n) atTop
      (𝓝 (zeroInputComplexity f X ε)) := by
  have := Fintype.ofFinite ι
  have hmem : ∀ n : ℕ,
      0 ≤ (worstOneSidedComplexity (orComp f n) (powDomain X n) ε : ℝ) / n ∧
      (worstOneSidedComplexity (orComp f n) (powDomain X n) ε : ℝ) / n ≤
        Fintype.card ι := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hnR]
      have hle : (worstOneSidedComplexity (orComp f n) (powDomain X n) ε : ℝ) ≤
          (Fintype.card (Fin n × ι) : ℝ) :=
        Nat.cast_le.mpr (worstOneSidedComplexity_le_card hε0.le)
      simpa [Fintype.card_prod, Nat.cast_mul, mul_comm] using hle
  obtain ⟨hu_le, hu_ge⟩ := isBoundedUnder_of_mem_Icc hmem
  have hlow : zeroInputComplexity f X ε ≤
      liminf (fun n : ℕ ↦ (worstOneSidedComplexity (orComp f n) (powDomain X n) ε : ℝ) / n)
        atTop := by
    refine le_liminf_of_tendsto_le tendsto_const_nhds ?_ hu_le
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [le_div_iff₀ hnR, mul_comm]
    exact mul_zeroInputComplexity_le_worstOneSided hX0 hε0.le hn
  have hup := limsup_worstOneSidedComplexity_orComp_div_le hX0 hε0 hε1
  exact tendsto_of_le_liminf_of_limsup_le hlow hup hu_le hu_ge

/-- **Main Theorem 2 (`thm:or-composition`, `OR_composition.tex:65-83`,
`Introduction.tex:143-166`):** complete one-sided amortization characterization for `OR_n ∘ f`. -/
theorem thm_or_composition {f : (ι → Bool) → Bool} {X : Set (ι → Bool)}
    (hX0 : (zeroInputs f X).Nonempty) :
    (∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
      Tendsto (fun n : ℕ ↦ expOneSidedComplexity (orComp f n) (powDomain X n) ε / n) atTop
        (𝓝 (zeroInputComplexity f X ε))) ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      Tendsto (fun n : ℕ ↦ (worstOneSidedComplexity (orComp f n) (powDomain X n) ε : ℝ) / n) atTop
        (𝓝 (zeroInputComplexity f X ε))) :=
  ⟨fun _ h0 _ ↦ tendsto_expOneSidedComplexity_orComp_div hX0 h0,
   fun _ h0 h1 ↦ tendsto_worstOneSidedComplexity_orComp_div hX0 h0 h1⟩

end ContinuityAndWorstUpper

end Papers.arxiv_2608_04152
