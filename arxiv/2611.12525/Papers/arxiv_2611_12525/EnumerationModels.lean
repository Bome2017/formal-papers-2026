module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vanessa Dan and Alexis Metz-Donnadieu,
   "Probabilistic counting of labelled trees with prescribed vertical edge profile",
   arXiv:2611.12525 (v1), https://arxiv.org/abs/2611.12525v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2611_12525.EnumerationSetup
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# BGW Enumeration Models: $\mathcal{A}$-ary and Poisson(1) Cayley Models

This module constructs Models 1 and 2 used in Section 5 of `arXiv:2611.12525v1` to prove the
vertical edge profile enumeration formulas for $\mathcal{S}$-embedded $\mathcal{A}$-ary trees and
$\mathcal{S}$-embedded Cayley trees under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Out-degree factorial product (`treeDegFact`)**: $\prod_{v \in V(t)} c_t(v)!$ and its
   positivity/finiteness properties.
2. **Model 1 (`aaryXi A hA0`, `unifStepEta S hS`)**: subcritical $\mathcal{A}$-ary offspring
   distribution $\xi(k) = c_{\mathcal{A}}^{-1} 2^{-k} \mathbf{1}_{k \in \mathcal{A}}$ and
   uniform step increments in $\mathcal{S}$, including `pmfConvPower_aaryXi`,
   `pmfConvPower_etaStar_unifStep`, and `bgwLaw_aary_eq`.
3. **Model 2 (`poissonOneXi`, `unifStepEta S hS`)**: critical Poisson(1) offspring distribution
   $\xi(k) = e^{-1}/k!$ and uniform step increments in $\mathcal{S}$, including
   `pmfConvPower_poissonOneXi` and `bgwLaw_poissonOne_eq`.
-/

public section

namespace Papers.arxiv_2611_12525

open Finset
open scoped BigOperators ENNReal

/-! ### 1. Product of out-degree factorials (`treeDegFact`) -/

mutual
  /-- Product of vertex out-degree factorials $\prod_{v \in V(t)} c_t(v)!$ on
  `t : OrderedTree ℤ`. -/
  def treeDegFact : OrderedTree ℤ → ℕ
    | .node _ cs => cs.length.factorial * treeDegFactList cs

  /-- Helper multiplying `treeDegFact` across a list of child subtrees. -/
  def treeDegFactList : List (OrderedTree ℤ) → ℕ
    | [] => 1
    | c :: cs => treeDegFact c * treeDegFactList cs
end

private theorem treeDegFactList_eq_prod (cs : List (OrderedTree ℤ)) :
    treeDegFactList cs = (cs.map treeDegFact).prod := by
  induction cs with
  | nil => simp [treeDegFactList]
  | cons c cs ih => simp [treeDegFactList, ih]

/-- Node unfolding equation for `treeDegFact`. -/
@[simp]
theorem treeDegFact_node (l : ℤ) (cs : List (OrderedTree ℤ)) :
    treeDegFact (.node l cs) = cs.length.factorial * (cs.map treeDegFact).prod := by
  rw [treeDegFact, treeDegFactList_eq_prod]

/-- Every ordered tree has positive out-degree factorial product `1 ≤ treeDegFact t`. -/
theorem one_le_treeDegFact (t : OrderedTree ℤ) : 1 ≤ treeDegFact t := by
  induction t using OrderedTree.ind with
  | node _ cs ih =>
    rw [treeDegFact_node]
    refine Nat.mul_pos (Nat.factorial_pos _) ?_
    induction cs with
    | nil => simp
    | cons c cs ihcs =>
      simp only [List.map_cons, List.prod_cons]
      exact Nat.mul_pos (ih c List.mem_cons_self)
        (ihcs fun d hd ↦ ih d (List.mem_cons_of_mem c hd))

/-- The cast of `treeDegFact t` to `ℝ≥0∞` is nonzero. -/
theorem treeDegFact_ne_zero (t : OrderedTree ℤ) : (treeDegFact t : ℝ≥0∞) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.ne_of_gt (one_le_treeDegFact t))

/-- The cast of `treeDegFact t` to `ℝ≥0∞` is finite. -/
theorem treeDegFact_ne_top (t : OrderedTree ℤ) : (treeDegFact t : ℝ≥0∞) ≠ ⊤ :=
  ENNReal.natCast_ne_top (treeDegFact t)

private theorem sum_child_numVertices_sub_one (l : ℤ) (cs : List (OrderedTree ℤ)) :
    cs.length + ∑ i : Fin cs.length, (numVertices cs[i] - 1) =
      numVertices (.node l cs) - 1 := by
  rw [numVertices_node]
  have hsum : ∑ i : Fin cs.length, numVertices cs[i] = (cs.map numVertices).sum := by
    clear l
    induction cs with
    | nil => simp
    | cons c cs ih => simp [Fin.sum_univ_succ]
  have hadd : ∑ i : Fin cs.length, (numVertices cs[i] - 1) + cs.length =
      ∑ i : Fin cs.length, numVertices cs[i] := by
    calc ∑ i : Fin cs.length, (numVertices cs[i] - 1) + cs.length
        = ∑ i : Fin cs.length, (numVertices cs[i] - 1) + ∑ _ : Fin cs.length, 1 := by simp
      _ = ∑ i : Fin cs.length, ((numVertices cs[i] - 1) + 1) :=
          Finset.sum_add_distrib.symm
      _ = ∑ i : Fin cs.length, numVertices cs[i] := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hpos := one_le_numVertices cs[i]
          omega
  omega

private theorem sum_child_numVertices_eq (l : ℤ) (cs : List (OrderedTree ℤ)) :
    1 + ∑ i : Fin cs.length, numVertices cs[i] = numVertices (.node l cs) := by
  rw [numVertices_node]
  congr 1
  clear l
  induction cs with
  | nil => simp
  | cons c cs ih => simp [Fin.sum_univ_succ]

private theorem prod_getElem_treeDegFact_nat (cs : List (OrderedTree ℤ)) :
    (∏ i : Fin cs.length, treeDegFact cs[i]) = (cs.map treeDegFact).prod := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.length_cons]
    rw [Fin.prod_univ_succ]
    change treeDegFact c * (∏ i : Fin cs.length, treeDegFact cs[i]) = _
    rw [ih, List.map_cons, List.prod_cons]

private theorem prod_getElem_treeDegFact (cs : List (OrderedTree ℤ)) :
    (∏ i : Fin cs.length, (treeDegFact cs[i] : ℝ≥0∞)) =
      ((cs.map treeDegFact).prod : ℝ≥0∞) := by
  rw [← Nat.cast_prod, prod_getElem_treeDegFact_nat]

private theorem prod_inv_treeDegFact (cs : List (OrderedTree ℤ)) :
    (∏ i : Fin cs.length, (treeDegFact cs[i] : ℝ≥0∞)⁻¹) =
      (∏ i : Fin cs.length, (treeDegFact cs[i] : ℝ≥0∞))⁻¹ := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.length_cons]
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    change (treeDegFact c : ℝ≥0∞)⁻¹ *
        (∏ i : Fin cs.length, (treeDegFact cs[i] : ℝ≥0∞)⁻¹) =
      ((treeDegFact c : ℝ≥0∞) *
        (∏ i : Fin cs.length, (treeDegFact cs[i] : ℝ≥0∞)))⁻¹
    rw [ih, ENNReal.mul_inv (Or.inl (treeDegFact_ne_zero c)) (Or.inl (treeDegFact_ne_top c)),
      mul_comm]

/-! ### 2. General convolution power formula -/

private theorem pmfConvPower_apply_eq_tsum {α : Type*} [AddCommMonoid α]
    (p : PMF α) (n : ℕ) (y : α) :
    pmfConvPower p n y =
      ∑' f : Fin n → α,
        {f : Fin n → α | (∑ i : Fin n, f i) = y}.indicator
          (fun f ↦ ∏ i : Fin n, p (f i)) f := by
  classical
  simp_rw [Set.indicator_apply, Set.mem_ofPred_eq]
  induction n generalizing y with
  | zero =>
    rw [pmfConvPower_zero, PMF.pure_apply,
      tsum_eq_single Fin.elim0 fun f hf ↦ absurd (Subsingleton.elim f Fin.elim0) hf]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.prod_empty]
    by_cases hy : y = 0 <;> simp [hy, eq_comm]
  | succ n ih =>
    rw [pmfConvPower_succ, PMF.bind_apply]
    simp_rw [ih, PMF.map_apply]
    have h1 :
        (∑' s : α,
            (∑' f : Fin n → α,
                if (∑ i : Fin n, f i) = s then ∏ i : Fin n, p (f i) else 0) *
              ∑' x : α, if y = s + x then p x else 0) =
          ∑' f : Fin n → α, ∑' s : α,
            (if (∑ i : Fin n, f i) = s then ∏ i : Fin n, p (f i) else 0) *
              ∑' x : α, if y = s + x then p x else 0 := by
      simp_rw [← ENNReal.tsum_mul_right]
      exact tsum_comm
    rw [h1]
    have h2 :
        (∑' f : Fin n → α, ∑' s : α,
            (if (∑ i : Fin n, f i) = s then ∏ i : Fin n, p (f i) else 0) *
              ∑' x : α, if y = s + x then p x else 0) =
          ∑' f : Fin n → α, ∑' x : α,
            if x + ∑ i : Fin n, f i = y then p x * ∏ i : Fin n, p (f i) else 0 := by
      refine tsum_congr fun f ↦ ?_
      rw [tsum_eq_single (∑ i : Fin n, f i)]
      · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn), ← ENNReal.tsum_mul_left]
        refine tsum_congr fun x ↦ ?_
        rw [add_comm (∑ i : Fin n, f i) x, eq_comm (a := y)]
        by_cases hx : x + ∑ i : Fin n, f i = y <;> simp [hx, mul_comm]
      · intro s hs
        simp [Ne.symm hs]
    rw [h2]
    let e : (α × (Fin n → α)) ≃ (Fin (n + 1) → α) :=
      { toFun := fun q ↦ Fin.cons q.1 q.2
        invFun := fun g ↦ (g 0, Fin.tail g)
        left_inv := fun q ↦ Prod.ext rfl (funext fun _ ↦ rfl)
        right_inv := fun g ↦ funext (Fin.cases rfl fun _ ↦ rfl) }
    rw [← e.tsum_eq, tsum_prod', tsum_comm]
    refine tsum_congr fun f ↦ tsum_congr fun x ↦ ?_
    simp [e, Fin.sum_univ_succ, Fin.prod_univ_succ]

/-! ### 3. Model 1: $\mathcal{A}$-ary offspring distribution and uniform steps -/

/-- Normalization constant $c_{\mathcal{A}} = \sum_{k \in \mathcal{A}} 2^{-k}$ in `ℝ≥0∞`. -/
noncomputable def aaryNorm (A : Set ℕ) : ℝ≥0∞ :=
  ∑' k : ℕ, A.indicator (fun k ↦ (2 : ℝ≥0∞)⁻¹ ^ k) k

/-- Definitional unfolding of `aaryNorm`. -/
theorem aaryNorm_def (A : Set ℕ) :
    aaryNorm A = ∑' k : ℕ, A.indicator (fun k ↦ (2 : ℝ≥0∞)⁻¹ ^ k) k := by
  rw [aaryNorm]

/-- When `0 ∈ A`, the normalization constant `aaryNorm A` is at least `1`. -/
theorem one_le_aaryNorm (A : Set ℕ) (hA0 : 0 ∈ A) : 1 ≤ aaryNorm A := by
  rw [aaryNorm_def]
  calc (1 : ℝ≥0∞) = A.indicator (fun k ↦ (2 : ℝ≥0∞)⁻¹ ^ k) 0 := by
        simp [Set.indicator_of_mem hA0]
    _ ≤ ∑' k : ℕ, A.indicator (fun k ↦ (2 : ℝ≥0∞)⁻¹ ^ k) k :=
        le_tsum (A.indicator fun k ↦ (2 : ℝ≥0∞)⁻¹ ^ k) 0

/-- For any `A : Set ℕ`, `aaryNorm A ≤ 2`. -/
theorem aaryNorm_le_two (A : Set ℕ) : aaryNorm A ≤ 2 := by
  rw [aaryNorm_def]
  calc ∑' k : ℕ, A.indicator (fun k ↦ (2 : ℝ≥0∞)⁻¹ ^ k) k
      ≤ ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ k :=
        tsum_le_tsum fun k ↦ Set.indicator_apply_le fun _ ↦ le_rfl
    _ = 2 := ENNReal.tsum_geometric_two

/-- When `0 ∈ A`, `aaryNorm A ≠ 0`. -/
theorem aaryNorm_ne_zero (A : Set ℕ) (hA0 : 0 ∈ A) : aaryNorm A ≠ 0 := by
  have h1 := one_le_aaryNorm A hA0
  intro h0
  rw [h0] at h1
  exact absurd h1 (by norm_num)

/-- For any `A : Set ℕ`, `aaryNorm A ≠ ⊤`. -/
theorem aaryNorm_ne_top (A : Set ℕ) : aaryNorm A ≠ ⊤ :=
  ne_top_of_le_ne_top (by norm_num) (aaryNorm_le_two A)

private theorem tsum_aaryXi_aux (A : Set ℕ) (hA0 : 0 ∈ A) :
    (∑' k : ℕ,
        A.indicator (fun k ↦ (aaryNorm A)⁻¹ * (2 : ℝ≥0∞)⁻¹ ^ k) k) = 1 := by
  classical
  have hmul :
      (fun k : ℕ ↦ A.indicator (fun k ↦ (aaryNorm A)⁻¹ * (2 : ℝ≥0∞)⁻¹ ^ k) k) =
        fun k : ℕ ↦
          (aaryNorm A)⁻¹ * A.indicator (fun k ↦ (2 : ℝ≥0∞)⁻¹ ^ k) k := by
    funext k
    by_cases hk : k ∈ A <;> simp [hk]
  rw [hmul, ENNReal.tsum_mul_left, ← aaryNorm_def]
  exact ENNReal.inv_mul_cancel (aaryNorm_ne_zero A hA0) (aaryNorm_ne_top A)

/-- The $\mathcal{A}$-ary offspring distribution $\xi(k) = c_{\mathcal{A}}^{-1} 2^{-k}
\mathbf{1}_{k \in \mathcal{A}}$ for `A : Set ℕ` with `0 ∈ A`. -/
noncomputable def aaryXi (A : Set ℕ) (hA0 : 0 ∈ A) : PMF ℕ :=
  ⟨A.indicator (fun k ↦ (aaryNorm A)⁻¹ * (2 : ℝ≥0∞)⁻¹ ^ k),
    (tsum_aaryXi_aux A hA0) ▸ CompleteLattice.summable.hasSum⟩

/-- Evaluation formula for `aaryXi`. -/
@[simp]
theorem aaryXi_apply (A : Set ℕ) (hA0 : 0 ∈ A) (k : ℕ) :
    aaryXi A hA0 k = A.indicator (fun k ↦ (aaryNorm A)⁻¹ * (2 : ℝ≥0∞)⁻¹ ^ k) k := by
  rw [aaryXi]
  rfl

/-- `aaryXi A hA0 1 < 1` whenever `0 ∈ A`. -/
theorem aaryXi_one_lt_one (A : Set ℕ) (hA0 : 0 ∈ A) : aaryXi A hA0 1 < 1 := by
  classical
  rw [aaryXi_apply]
  by_cases h1 : 1 ∈ A
  · rw [Set.indicator_of_mem h1]
    have hinv : (aaryNorm A)⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr (one_le_aaryNorm A hA0)
    calc (aaryNorm A)⁻¹ * (2 : ℝ≥0∞)⁻¹ ^ 1
        = (aaryNorm A)⁻¹ * (2 : ℝ≥0∞)⁻¹ := by simp
      _ ≤ 1 * (2 : ℝ≥0∞)⁻¹ := by gcongr
      _ = (2 : ℝ≥0∞)⁻¹ := one_mul _
      _ < 1 := by norm_num
  · rw [Set.indicator_of_notMem h1]; norm_num

private theorem tsum_nat_mul_inv_two_pow :
    ∑' k : ℕ, (k : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ k = 2 := by
  have hcast : ∀ k : ℕ, (k : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ k =
      ∑' j : ℕ, if j < k then (2 : ℝ≥0∞)⁻¹ ^ k else 0 := by
    intro k
    have hfin : (∑' j : ℕ, if j < k then (2 : ℝ≥0∞)⁻¹ ^ k else 0) =
        ∑ j ∈ Finset.range k, (2 : ℝ≥0∞)⁻¹ ^ k := by
      rw [tsum_eq_sum (s := Finset.range k)]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj; simp [hj]
      · intro j hj
        rw [Finset.mem_range, not_lt] at hj; simp [not_lt.mpr hj]
    rw [hfin, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp_rw [hcast]
  rw [tsum_comm]
  have hinner : ∀ j : ℕ,
      (∑' k : ℕ, if j < k then (2 : ℝ≥0∞)⁻¹ ^ k else 0) =
        (2 : ℝ≥0∞)⁻¹ ^ j := by
    intro j
    have hsplit := Summable.sum_add_tsum_nat_add' (k := j + 1)
      (f := fun k ↦ if j < k then (2 : ℝ≥0∞)⁻¹ ^ k else 0) CompleteLattice.summable
    have hzero : (∑ k ∈ Finset.range (j + 1),
        if j < k then (2 : ℝ≥0∞)⁻¹ ^ k else 0) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [Finset.mem_range] at hk; simp [not_lt.mpr (Nat.le_of_lt_succ hk)]
    rw [hzero, zero_add] at hsplit
    rw [← hsplit]
    have hshift :
        (∑' k : ℕ, if j < k + (j + 1) then (2 : ℝ≥0∞)⁻¹ ^ (k + (j + 1)) else 0) =
          (2 : ℝ≥0∞)⁻¹ ^ (j + 1) * ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ k := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      have hlt : j < k + (j + 1) := by omega
      simp [hlt, pow_add, mul_comm]
    rw [hshift, ENNReal.tsum_geometric_two, pow_succ, mul_assoc,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
  simp_rw [hinner]
  exact ENNReal.tsum_geometric_two

/-- `aaryXi A hA0` is critical or subcritical (`∑' k, k * aaryXi A hA0 k ≤ 1`). -/
theorem aaryXi_mean_le_one (A : Set ℕ) (hA0 : 0 ∈ A) :
    ∑' k : ℕ, (k : ℝ≥0∞) * aaryXi A hA0 k ≤ 1 := by
  classical
  have hmul :
      (∑' k : ℕ, (k : ℝ≥0∞) * aaryXi A hA0 k) =
        (aaryNorm A)⁻¹ *
          ∑' k : ℕ, if k ∈ A then (k : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ k else 0 := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [aaryXi_apply]
    by_cases hk : k ∈ A
    · simp [hk]; ring
    · simp [hk]
  rw [hmul]
  have hnum_split :
      (∑' k : ℕ, if k ∈ A then (k : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ k else 0) =
        ∑' m : ℕ,
          if m + 1 ∈ A then ((m : ℝ≥0∞) + 1) * (2 : ℝ≥0∞)⁻¹ ^ (m + 1) else 0 := by
    rw [tsum_eq_zero_add' CompleteLattice.summable]
    simp only [Nat.cast_zero, zero_mul, ite_self, zero_add, Nat.cast_add, Nat.cast_one]
  have hle_norm :
      (∑' k : ℕ, if k ∈ A then (k : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ k else 0) ≤
        aaryNorm A := by
    rw [hnum_split]
    calc (∑' m : ℕ,
            if m + 1 ∈ A then ((m : ℝ≥0∞) + 1) * (2 : ℝ≥0∞)⁻¹ ^ (m + 1) else 0)
        ≤ ∑' m : ℕ, ((if m + 1 ∈ A then (2 : ℝ≥0∞)⁻¹ ^ (m + 1) else 0) +
            (m : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (m + 1)) := by
          refine tsum_le_tsum fun m ↦ ?_
          split_ifs with hm
          · rw [add_mul, one_mul, add_comm]
          · simp
      _ = (∑' m : ℕ, if m + 1 ∈ A then (2 : ℝ≥0∞)⁻¹ ^ (m + 1) else 0) +
            ∑' m : ℕ, (m : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (m + 1) := tsum_add
      _ = (∑' m : ℕ, if m + 1 ∈ A then (2 : ℝ≥0∞)⁻¹ ^ (m + 1) else 0) +
            (2 : ℝ≥0∞)⁻¹ * ∑' m : ℕ, (m : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ m := by
          congr 1
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun m ↦ ?_; rw [pow_succ']; ring
      _ = (∑' m : ℕ, if m + 1 ∈ A then (2 : ℝ≥0∞)⁻¹ ^ (m + 1) else 0) + 1 := by
          rw [tsum_nat_mul_inv_two_pow, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
      _ = (if (0 : ℕ) ∈ A then (2 : ℝ≥0∞)⁻¹ ^ 0 else 0) +
            ∑' m : ℕ, if m + 1 ∈ A then (2 : ℝ≥0∞)⁻¹ ^ (m + 1) else 0 := by
          simp [hA0, add_comm]
      _ = aaryNorm A := by
          conv_rhs =>
            rw [aaryNorm_def, tsum_eq_zero_add' CompleteLattice.summable]
            simp only [Set.indicator_apply]
  calc (aaryNorm A)⁻¹ *
          ∑' k : ℕ, (if k ∈ A then (k : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ k else 0)
      ≤ (aaryNorm A)⁻¹ * aaryNorm A := by gcongr
    _ = 1 := ENNReal.inv_mul_cancel (aaryNorm_ne_zero A hA0) (aaryNorm_ne_top A)

/-- Explicit `n`-fold convolution power formula for `aaryXi A hA0`. -/
theorem pmfConvPower_aaryXi (A : Set ℕ) (hA0 : 0 ∈ A) (n k : ℕ) :
    pmfConvPower (aaryXi A hA0) n k =
      (aaryNorm A)⁻¹ ^ n * (2 : ℝ≥0∞)⁻¹ ^ k * (countOrderedSum A n k : ℝ≥0∞) := by
  classical
  rw [pmfConvPower_apply_eq_tsum]
  simp_rw [Set.indicator_apply, Set.mem_ofPred_eq]
  let T := {f : Fin n → ℕ // (∀ i, f i ∈ A) ∧ ∑ i, f i = k}
  let S₀ : Finset (Fin n → ℕ) :=
    (Finset.univ : Finset (Fin n → Fin (k + 1))).map
      ⟨fun f i ↦ (f i).1, fun _ _ h ↦ funext fun i ↦ Fin.ext (congrFun h i)⟩
  let S : Finset (Fin n → ℕ) := S₀.filter fun f ↦ (∀ i, f i ∈ A) ∧ ∑ i, f i = k
  have hS_iff :
      ∀ f : Fin n → ℕ, f ∈ S ↔ (∀ i, f i ∈ A) ∧ ∑ i, f i = k := fun f ↦ by
    simp only [S, S₀, Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, hf⟩; exact hf
    · rintro ⟨hmem, hsum⟩
      refine ⟨⟨fun i ↦ ⟨f i, Nat.lt_succ_of_le ?_⟩, funext fun _ ↦ rfl⟩, hmem, hsum⟩
      have hle : f i ≤ ∑ j : Fin n, f j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega
  have hcard : S.card = countOrderedSum A n k := by
    rw [countOrderedSum_def]
    let e : S ≃ T :=
      { toFun := fun ⟨f, hf⟩ ↦ ⟨f, (hS_iff f).mp hf⟩
        invFun := fun ⟨f, hf⟩ ↦ ⟨f, (hS_iff f).mpr hf⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr e
  rw [tsum_eq_sum (s := S)]
  · calc (∑ f ∈ S, _)
        = ∑ _f ∈ S, ((aaryNorm A)⁻¹ ^ n * (2 : ℝ≥0∞)⁻¹ ^ k) := by
          refine Finset.sum_congr rfl fun f hf ↦ ?_
          obtain ⟨hmem, hsum⟩ := (hS_iff f).mp hf
          split_ifs
          have hfi :
              ∀ i : Fin n, aaryXi A hA0 (f i) = (aaryNorm A)⁻¹ * (2 : ℝ≥0∞)⁻¹ ^ f i :=
            fun i ↦ by simp [aaryXi_apply, Set.indicator_of_mem (hmem i)]
          simp_rw [hfi]
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
            Finset.prod_pow_eq_pow_sum, hsum]
      _ = (S.card : ℝ≥0∞) * ((aaryNorm A)⁻¹ ^ n * (2 : ℝ≥0∞)⁻¹ ^ k) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = _ := by rw [hcard, mul_comm]
  · intro f hf
    split_ifs with hsum
    · have hnot : ¬∀ i : Fin n, f i ∈ A := fun hmem ↦ hf ((hS_iff f).mpr ⟨hmem, hsum⟩)
      obtain ⟨i₀, hi₀⟩ := not_forall.mp hnot
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by
        rw [aaryXi_apply, Set.indicator_of_notMem hi₀])
    · rfl

private theorem unifStepEta_sum_eq (S : Finset Step) (hS : S.Nonempty) (k : ℕ) :
    ∑ w ∈ Fintype.piFinset (fun _ : Fin k ↦ S),
        (if ∀ i : Fin k, w i ∈ S then (S.card : ℝ≥0∞)⁻¹ ^ k else 0) = 1 := by
  have hcard : (Fintype.piFinset fun _ : Fin k ↦ S).card = S.card ^ k := by
    simp [Fintype.card_piFinset]
  calc ∑ w ∈ Fintype.piFinset (fun _ : Fin k ↦ S),
          (if ∀ i : Fin k, w i ∈ S then (S.card : ℝ≥0∞)⁻¹ ^ k else 0)
      = ∑ _w ∈ Fintype.piFinset (fun _ : Fin k ↦ S), (S.card : ℝ≥0∞)⁻¹ ^ k := by
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        rw [ite_eq_left_iff.mpr fun hn ↦ absurd (Fintype.mem_piFinset.mp hw) hn]
    _ = ((Fintype.piFinset fun _ : Fin k ↦ S).card : ℝ≥0∞) *
          (S.card : ℝ≥0∞)⁻¹ ^ k := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (S.card : ℝ≥0∞) ^ k * (S.card : ℝ≥0∞)⁻¹ ^ k := by rw [hcard, Nat.cast_pow]
    _ = ((S.card : ℝ≥0∞) * (S.card : ℝ≥0∞)⁻¹) ^ k := (mul_pow _ _ k).symm
    _ = 1 ^ k := by
        rw [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hS.card_pos.ne')
          (ENNReal.natCast_ne_top _)]
    _ = 1 := one_pow k

/-- Uniform step-increment distribution on words `Fin k → Step` with entries in `S`. -/
noncomputable def unifStepEta (S : Finset Step) (hS : S.Nonempty) (k : ℕ) :
    PMF (Fin k → Step) :=
  PMF.ofFinset
    (fun w ↦ if ∀ i : Fin k, w i ∈ S then (S.card : ℝ≥0∞)⁻¹ ^ k else 0)
    (Fintype.piFinset fun _ : Fin k ↦ S)
    (unifStepEta_sum_eq S hS k)
    (fun w hw ↦ by
      rw [Fintype.mem_piFinset] at hw
      exact ite_eq_right_iff.mpr fun hp ↦ absurd hp hw)

/-- Evaluation formula for `unifStepEta`. -/
@[simp]
theorem unifStepEta_apply (S : Finset Step) (hS : S.Nonempty) (k : ℕ) (w : Fin k → Step) :
    unifStepEta S hS k w =
      if ∀ i : Fin k, w i ∈ S then (S.card : ℝ≥0∞)⁻¹ ^ k else 0 :=
  PMF.ofFinset_apply _ _ w

private def stepCounts {k : ℕ} (w : Fin k → Step) : ℕ × ℕ × ℕ :=
  ((Finset.univ.filter fun i : Fin k ↦ w i = stepNegOne).card,
   (Finset.univ.filter fun i : Fin k ↦ w i = stepZero).card,
   (Finset.univ.filter fun i : Fin k ↦ w i = stepPosOne).card)

private theorem step_cases (s : Step) : s = stepNegOne ∨ s = stepZero ∨ s = stepPosOne := by
  rcases s with ⟨v, hv⟩
  rcases hv with rfl | rfl | rfl
  · exact Or.inl (Subtype.ext (by simp))
  · exact Or.inr (Or.inl (Subtype.ext (by simp)))
  · exact Or.inr (Or.inr (Subtype.ext (by simp)))

private theorem step_ne_neg_zero : stepNegOne ≠ stepZero := fun h ↦ by
  have := congrArg Subtype.val h; simp at this

private theorem step_ne_neg_pos : stepNegOne ≠ stepPosOne := fun h ↦ by
  have := congrArg Subtype.val h; simp at this

private theorem step_ne_zero_pos : stepZero ≠ stepPosOne := fun h ↦ by
  have := congrArg Subtype.val h; simp at this

private theorem stepCounts_sum {k : ℕ} (w : Fin k → Step) :
    (stepCounts w).1 + (stepCounts w).2.1 + (stepCounts w).2.2 = k := by
  let A₁ := Finset.univ.filter fun i : Fin k ↦ w i = stepNegOne
  let A₂ := Finset.univ.filter fun i : Fin k ↦ w i = stepZero
  let A₃ := Finset.univ.filter fun i : Fin k ↦ w i = stepPosOne
  have h12 : Disjoint A₁ A₂ := Finset.disjoint_filter.mpr fun i _ h1 h2 ↦
    step_ne_neg_zero (h1.symm.trans h2)
  have h13 : Disjoint A₁ A₃ := Finset.disjoint_filter.mpr fun i _ h1 h3 ↦
    step_ne_neg_pos (h1.symm.trans h3)
  have h23 : Disjoint A₂ A₃ := Finset.disjoint_filter.mpr fun i _ h2 h3 ↦
    step_ne_zero_pos (h2.symm.trans h3)
  have hunion : A₁ ∪ A₂ ∪ A₃ = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      A₁, A₂, A₃]
    rcases step_cases (w i) with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hcard : (A₁ ∪ A₂ ∪ A₃).card = A₁.card + A₂.card + A₃.card := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h13, h23⟩),
      Finset.card_union_of_disjoint h12]
  rw [hunion, Finset.card_fin] at hcard
  exact hcard.symm

private theorem stepCounts_comp_cast {m n : ℕ} (h : m = n) (w : Fin n → Step) :
    stepCounts (fun i : Fin m ↦ w (Fin.cast h i)) = stepCounts w := by
  subst h; rfl

private theorem stepCounts_mem_steps_iff {k : ℕ} {S : Finset Step} {w : Fin k → Step} :
    (∀ i : Fin k, w i ∈ S) ↔
      (0 < (stepCounts w).1 → stepNegOne ∈ S) ∧
        (0 < (stepCounts w).2.1 → stepZero ∈ S) ∧
        (0 < (stepCounts w).2.2 → stepPosOne ∈ S) := by
  constructor
  · intro hw
    rw [stepCounts]
    refine ⟨?_, ?_, ?_⟩ <;> intro hpos <;>
      (dsimp only at hpos; obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos;
        exact (Finset.mem_filter.mp hi).2 ▸ hw i)
  · rintro ⟨h1, h2, h3⟩ i
    rw [stepCounts] at h1 h2 h3
    rcases step_cases (w i) with h | h | h
    · rw [h]
      exact h1 (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩⟩)
    · rw [h]
      exact h2 (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩⟩)
    · rw [h]
      exact h3 (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩⟩)

private def trinom (a b c : ℕ) : ℕ :=
  (a + b + c).choose a * (b + c).choose b

private def stepWordFromSets {n : ℕ} (A₁ A₂ : Finset (Fin n)) (i : Fin n) : Step :=
  if i ∈ A₁ then stepNegOne else if i ∈ A₂ then stepZero else stepPosOne

private theorem stepWordFromSets_filters {n : ℕ} {A₁ A₂ : Finset (Fin n)}
    (hdisj : Disjoint A₁ A₂) :
    (Finset.univ.filter fun i ↦ stepWordFromSets A₁ A₂ i = stepNegOne) = A₁ ∧
      (Finset.univ.filter fun i ↦ stepWordFromSets A₁ A₂ i = stepZero) = A₂ ∧
      (Finset.univ.filter fun i ↦ stepWordFromSets A₁ A₂ i = stepPosOne) =
        (Finset.univ \ A₁) \ A₂ := by
  refine ⟨?_, ?_, ?_⟩
  · ext i
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, stepWordFromSets]
    split_ifs with hi1 hi2
    · exact iff_of_true rfl hi1
    · exact iff_of_false step_ne_neg_zero.symm (fun h ↦ hi1 h)
    · exact iff_of_false step_ne_neg_pos.symm (fun h ↦ hi1 h)
  · ext i
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, stepWordFromSets]
    split_ifs with hi1 hi2
    · exact iff_of_false step_ne_neg_zero (fun h ↦ Finset.disjoint_left.mp hdisj hi1 h)
    · exact iff_of_true rfl hi2
    · exact iff_of_false step_ne_zero_pos.symm (fun h ↦ hi2 h)
  · ext i
    rw [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_sdiff]
    simp only [Finset.mem_univ, true_and, stepWordFromSets]
    split_ifs with hi1 hi2
    · exact iff_of_false step_ne_neg_pos (fun h ↦ h.1 hi1)
    · exact iff_of_false step_ne_zero_pos (fun h ↦ h.2 hi2)
    · exact iff_of_true rfl ⟨hi1, hi2⟩

private theorem trinom_eq_card (a b c : ℕ) :
    Fintype.card {w : Fin (a + b + c) → Step // stepCounts w = (a, b, c)} = trinom a b c := by
  let U : Finset (Fin (a + b + c)) := Finset.univ
  let T := Σ A₁ : U.powersetCard a,
    {A₂ : Finset (Fin (a + b + c)) // A₂ ∈ (U \ A₁.1).powersetCard b}
  let toT : {w : Fin (a + b + c) → Step // stepCounts w = (a, b, c)} → T := fun ⟨w, hw⟩ ↦
    have h1 : (Finset.univ.filter fun i : Fin (a + b + c) ↦ w i = stepNegOne).card = a := by
      simpa [stepCounts] using congrArg Prod.fst hw
    have h2 : (Finset.univ.filter fun i : Fin (a + b + c) ↦ w i = stepZero).card = b := by
      simpa [stepCounts] using congrArg (fun p ↦ p.2.1) hw
    ⟨⟨Finset.univ.filter fun i ↦ w i = stepNegOne,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h1⟩⟩,
      ⟨Finset.univ.filter fun i ↦ w i = stepZero,
        Finset.mem_powersetCard.mpr ⟨fun i hi ↦ by
          rw [Finset.mem_sdiff, Finset.mem_filter]
          rw [Finset.mem_filter] at hi
          exact ⟨Finset.mem_univ i,
            fun hn ↦ step_ne_neg_zero (hn.2.symm.trans hi.2)⟩, h2⟩⟩⟩
  let ofT : T → {w : Fin (a + b + c) → Step // stepCounts w = (a, b, c)} :=
    fun ⟨⟨A₁, hA₁⟩, ⟨A₂, hA₂⟩⟩ ↦
      have hA₁_card : A₁.card = a := (Finset.mem_powersetCard.mp hA₁).2
      have hA₂_sub : A₂ ⊆ U \ A₁ := (Finset.mem_powersetCard.mp hA₂).1
      have hA₂_card : A₂.card = b := (Finset.mem_powersetCard.mp hA₂).2
      have hdisj : Disjoint A₁ A₂ := Finset.disjoint_left.mpr fun i hi1 hi2 ↦
        (Finset.mem_sdiff.mp (hA₂_sub hi2)).2 hi1
      have hf := stepWordFromSets_filters hdisj
      have hc3 : ((Finset.univ \ A₁) \ A₂).card = c := by
        rw [Finset.card_sdiff_of_subset hA₂_sub,
          Finset.card_sdiff_of_subset (Finset.subset_univ _)]
        simp only [Finset.card_fin]; omega
      ⟨stepWordFromSets A₁ A₂, by
        simp only [stepCounts, hf.1, hf.2.1, hf.2.2, hA₁_card, hA₂_card, hc3]⟩
  let e : {w : Fin (a + b + c) → Step // stepCounts w = (a, b, c)} ≃ T :=
    { toFun := toT
      invFun := ofT
      left_inv := fun ⟨w, _⟩ ↦ Subtype.ext (funext fun i ↦ by
        simp only [ofT, toT, stepWordFromSets, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases step_cases (w i) with h | h | h
        · simp [h]
        · simp [h, step_ne_neg_zero.symm]
        · simp [h, step_ne_neg_pos.symm, step_ne_zero_pos.symm])
      right_inv := fun ⟨⟨A₁, hA₁⟩, ⟨A₂, hA₂⟩⟩ ↦ by
        have hA₂_sub : A₂ ⊆ U \ A₁ := (Finset.mem_powersetCard.mp hA₂).1
        have hdisj : Disjoint A₁ A₂ := Finset.disjoint_left.mpr fun i hi1 hi2 ↦
          (Finset.mem_sdiff.mp (hA₂_sub hi2)).2 hi1
        have hf := stepWordFromSets_filters hdisj
        have hfst : (toT (ofT ⟨⟨A₁, hA₁⟩, ⟨A₂, hA₂⟩⟩)).1 = ⟨A₁, hA₁⟩ :=
          Subtype.ext hf.1
        refine Sigma.ext hfst ?_
        exact (Subtype.heq_iff_coe_eq (fun A₂' ↦ by rw [hfst])).mpr hf.2.1 }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  have hinner : ∀ A₁ : U.powersetCard a,
      Fintype.card {A₂ : Finset (Fin (a + b + c)) // A₂ ∈ (U \ A₁.1).powersetCard b} =
        (b + c).choose b := fun ⟨A₁, hA₁⟩ ↦ by
    rw [Fintype.card_coe, Finset.card_powersetCard,
      Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    have hA₁c : A₁.card = a := (Finset.mem_powersetCard.mp hA₁).2
    have hUc : U.card = a + b + c := Finset.card_fin _
    rw [hUc, hA₁c]; congr 1; omega
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_coe, Finset.card_powersetCard]
  have hUc : U.card = a + b + c := Finset.card_fin _
  rw [hUc, smul_eq_mul, trinom]

private theorem trinom_cast_eq_div (a b c : ℕ) :
    (trinom a b c : ℝ≥0∞) =
      (((a + b + c).factorial : ℝ≥0∞) / (a.factorial * b.factorial * c.factorial)) := by
  have hnat :
      trinom a b c * (a.factorial * b.factorial * c.factorial) = (a + b + c).factorial := by
    rw [trinom]
    have h1 : (b + c).choose b * (b.factorial * c.factorial) = (b + c).factorial := by
      rw [← mul_assoc]
      simpa using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right b c)
    have h2 : (a + b + c).choose a * (a.factorial * (b + c).factorial) = (a + b + c).factorial := by
      rw [← mul_assoc, add_assoc]
      simpa using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a (b + c))
    calc (a + b + c).choose a * (b + c).choose b * (a.factorial * b.factorial * c.factorial)
        = (a + b + c).choose a *
            (a.factorial * ((b + c).choose b * (b.factorial * c.factorial))) := by ring
      _ = (a + b + c).choose a * (a.factorial * (b + c).factorial) := by rw [h1]
      _ = (a + b + c).factorial := h2
  have hcast :
      ((a.factorial * b.factorial * c.factorial : ℕ) : ℝ≥0∞) * (trinom a b c : ℝ≥0∞) =
        ((a + b + c).factorial : ℝ≥0∞) := by
    rw [mul_comm]; exact_mod_cast hnat
  have hdiv := (ENNReal.eq_div_iff (Nat.cast_ne_zero.mpr (by positivity))
    (ENNReal.natCast_ne_top _)).mpr hcast
  simpa [Nat.cast_mul] using hdiv

private theorem etaStarPMF_unifStep_apply (ξ : PMF ℕ) (S : Finset Step) (hS : S.Nonempty)
    (a b c : ℕ) :
    etaStarPMF ξ (unifStepEta S hS) (a, b, c) =
      if (0 < a → stepNegOne ∈ S) ∧
          (0 < b → stepZero ∈ S) ∧ (0 < c → stepPosOne ∈ S) then
        ξ (a + b + c) * (S.card : ℝ≥0∞)⁻¹ ^ (a + b + c) * (trinom a b c : ℝ≥0∞)
      else 0 := by
  rw [etaStarPMF_apply]
  have hinner : ∀ k : ℕ,
      (∑' w : Fin k → Step, if stepCounts w = (a, b, c) then unifStepEta S hS k w else 0) =
        if k = a + b + c then
          if (0 < a → stepNegOne ∈ S) ∧
              (0 < b → stepZero ∈ S) ∧ (0 < c → stepPosOne ∈ S) then
            (S.card : ℝ≥0∞)⁻¹ ^ (a + b + c) * (trinom a b c : ℝ≥0∞)
          else 0
        else 0 := fun k ↦ by
    by_cases hk : k = a + b + c
    · subst hk; simp only [↓reduceIte]
      by_cases hcond :
          (0 < a → stepNegOne ∈ S) ∧
            (0 < b → stepZero ∈ S) ∧ (0 < c → stepPosOne ∈ S)
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hcond hn]
        have hterm : ∀ w : Fin (a + b + c) → Step,
            (if stepCounts w = (a, b, c) then unifStepEta S hS (a + b + c) w else 0) =
              if stepCounts w = (a, b, c) then (S.card : ℝ≥0∞)⁻¹ ^ (a + b + c) else 0 := by
          intro w
          by_cases hw : stepCounts w = (a, b, c)
          · have hw_mem : ∀ i : Fin (a + b + c), w i ∈ S := by
              rw [stepCounts_mem_steps_iff, hw]; exact hcond
            simp [hw, unifStepEta_apply, hw_mem]
          · simp [hw]
        simp_rw [hterm, tsum_fintype]
        have hfilter :
            (Finset.univ.filter fun w : Fin (a + b + c) → Step ↦
                stepCounts w = (a, b, c)).card =
              trinom a b c := by
          rw [← Fintype.card_subtype]; exact trinom_eq_card a b c
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hfilter, mul_comm]
      · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hcond]
        refine tsum_eq_zero_iff.mpr fun w ↦ ?_
        by_cases hw : stepCounts w = (a, b, c)
        · have hnot : ¬∀ i : Fin (a + b + c), w i ∈ S := by
            rw [stepCounts_mem_steps_iff, hw]; exact hcond
          simp [hw, unifStepEta_apply, hnot]
        · simp [hw]
    · simp only [hk, ↓reduceIte]
      refine tsum_eq_zero_iff.mpr fun w ↦ ?_
      have hne : stepCounts w ≠ (a, b, c) := fun heq ↦ hk (by
        have hs := stepCounts_sum w; rw [heq] at hs; exact hs.symm)
      simp [hne]
  have hcong :
      (∑' k : ℕ, ξ k * ∑' w : Fin k → Step,
          if ((Finset.univ.filter fun i : Fin k ↦ w i = stepNegOne).card,
              (Finset.univ.filter fun i : Fin k ↦ w i = stepZero).card,
              (Finset.univ.filter fun i : Fin k ↦ w i = stepPosOne).card) = (a, b, c)
          then unifStepEta S hS k w else 0) =
        ∑' k : ℕ, ξ k *
          (if k = a + b + c then
            if (0 < a → stepNegOne ∈ S) ∧
                (0 < b → stepZero ∈ S) ∧ (0 < c → stepPosOne ∈ S) then
              (S.card : ℝ≥0∞)⁻¹ ^ (a + b + c) * (trinom a b c : ℝ≥0∞)
            else 0
          else 0) :=
    tsum_congr fun k ↦ congrArg (ξ k * ·) (hinner k)
  rw [hcong, tsum_eq_single (a + b + c)]
  · simp only [↓reduceIte]; split_ifs <;> simp [mul_assoc]
  · intro k hk; simp [hk]

private theorem stepCounts_split {m k : ℕ} (w : Fin (m + k) → Step) :
    let w₁ : Fin m → Step := fun i ↦ w (finSumFinEquiv (Sum.inl i))
    let w₂ : Fin k → Step := fun j ↦ w (finSumFinEquiv (Sum.inr j))
    stepCounts w = stepCounts w₁ + stepCounts w₂ := by
  dsimp only [stepCounts]
  have hfilt : ∀ s : Step,
      (Finset.univ.filter fun x : Fin (m + k) ↦ w x = s).card =
        (Finset.univ.filter fun i : Fin m ↦ w (finSumFinEquiv (Sum.inl i)) = s).card +
          (Finset.univ.filter fun j : Fin k ↦ w (finSumFinEquiv (Sum.inr j)) = s).card := by
    intro s
    simp only [Finset.card_filter]
    rw [← Fintype.sum_equiv finSumFinEquiv
      (fun z ↦ if w (finSumFinEquiv z) = s then 1 else 0)
      (fun x ↦ if w x = s then 1 else 0) (fun _ ↦ rfl), Fintype.sum_sum_type]
  rw [Prod.mk_add_mk, Prod.mk_add_mk]
  exact Prod.ext (hfilt stepNegOne) (Prod.ext (hfilt stepZero) (hfilt stepPosOne))

private theorem sum_trinom_split (a b c m k : ℕ) (hmk : m + k = a + b + c) :
    (∑ s ∈ (Finset.Iic a ×ˢ Finset.Iic b ×ˢ Finset.Iic c).filter
        (fun s ↦ s.1 + s.2.1 + s.2.2 = m),
      trinom s.1 s.2.1 s.2.2 * trinom (a - s.1) (b - s.2.1) (c - s.2.2)) =
      trinom a b c := by
  let S_dom := (Finset.Iic a ×ˢ Finset.Iic b ×ˢ Finset.Iic c).filter
    (fun s ↦ s.1 + s.2.1 + s.2.2 = m)
  let W := {w : Fin (m + k) → Step // stepCounts w = (a, b, c)}
  let P := {p : (Fin m → Step) × (Fin k → Step) //
    stepCounts p.1 + stepCounts p.2 = (a, b, c)}
  let eWP : W ≃ P :=
    { toFun := fun ⟨w, hw⟩ ↦
        ⟨(fun i ↦ w (finSumFinEquiv (Sum.inl i)), fun j ↦ w (finSumFinEquiv (Sum.inr j))),
          (stepCounts_split w).symm.trans hw⟩
      invFun := fun ⟨⟨w₁, w₂⟩, hp⟩ ↦
        ⟨fun x ↦ match finSumFinEquiv.symm x with
          | Sum.inl i => w₁ i
          | Sum.inr j => w₂ j, by
          have hs := stepCounts_split (fun x ↦ match finSumFinEquiv.symm x with
            | Sum.inl i => w₁ i
            | Sum.inr j => w₂ j)
          have hw1 : (fun i ↦ match finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i)) with
              | Sum.inl i => w₁ i | Sum.inr j => w₂ j) = w₁ := funext fun _ ↦ by simp
          have hw2 : (fun j ↦ match finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j)) with
              | Sum.inl i => w₁ i | Sum.inr j => w₂ j) = w₂ := funext fun _ ↦ by simp
          rw [hw1, hw2] at hs
          exact hs.trans hp⟩
      left_inv := fun ⟨w, _⟩ ↦ Subtype.ext (funext fun x ↦ by
        rcases h : finSumFinEquiv.symm x with i | j <;>
          [simp only [h]; simp only [h]] <;>
          exact (congrArg w (finSumFinEquiv.symm_apply_eq.mp h)).symm)
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦
        Subtype.ext (Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp)) }
  have hW_card : Fintype.card W = trinom a b c := by
    let e' : W ≃ {w : Fin (a + b + c) → Step // stepCounts w = (a, b, c)} :=
      { toFun := fun ⟨w, hw⟩ ↦ ⟨fun x ↦ w (Fin.cast hmk.symm x),
          (stepCounts_comp_cast hmk.symm w).trans hw⟩
        invFun := fun ⟨w, hw⟩ ↦ ⟨fun x ↦ w (Fin.cast hmk x),
          (stepCounts_comp_cast hmk w).trans hw⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (funext fun _ ↦ by simp)
        right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (funext fun _ ↦ by simp) }
    rw [Fintype.card_congr e']; exact trinom_eq_card a b c
  have hfiber : (Finset.univ : Finset P).card =
      ∑ s ∈ S_dom, ((Finset.univ : Finset P).filter fun p ↦ stepCounts p.1.1 = s).card := by
    refine Finset.card_eq_sum_card_fiberwise fun p _ ↦ ?_
    have hadd := p.2
    have h1 : (stepCounts p.1.1).1 ≤ a := by
      have := congrArg Prod.fst hadd; dsimp at this; omega
    have h2 : (stepCounts p.1.1).2.1 ≤ b := by
      have := congrArg (fun q ↦ q.2.1) hadd; dsimp at this; omega
    have h3 : (stepCounts p.1.1).2.2 ≤ c := by
      have := congrArg (fun q ↦ q.2.2) hadd; dsimp at this; omega
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_Iic.mpr h1,
        Finset.mem_product.mpr ⟨Finset.mem_Iic.mpr h2, Finset.mem_Iic.mpr h3⟩⟩,
        stepCounts_sum p.1.1⟩
  have hfiber_card : ∀ s ∈ S_dom,
      ((Finset.univ : Finset P).filter fun p ↦ stepCounts p.1.1 = s).card =
        trinom s.1 s.2.1 s.2.2 * trinom (a - s.1) (b - s.2.1) (c - s.2.2) := by
    rintro ⟨s1, s2, s3⟩ hs
    simp only [S_dom, Finset.mem_filter, Finset.mem_product, Finset.mem_Iic] at hs
    rcases hs with ⟨⟨hs1, hs2, hs3⟩, hsm⟩
    have hsk : (a - s1) + (b - s2) + (c - s3) = k := by omega
    let F := {p : P // stepCounts p.1.1 = (s1, s2, s3)}
    let G := {w₁ : Fin (s1 + s2 + s3) → Step // stepCounts w₁ = (s1, s2, s3)} ×
      {w₂ : Fin ((a - s1) + (b - s2) + (c - s3)) → Step //
        stepCounts w₂ = (a - s1, b - s2, c - s3)}
    let eFG : F ≃ G :=
      { toFun := fun ⟨⟨⟨w₁, w₂⟩, hp⟩, h1⟩ ↦
          ⟨⟨fun i ↦ w₁ (Fin.cast hsm i), (stepCounts_comp_cast hsm w₁).trans h1⟩,
            ⟨fun j ↦ w₂ (Fin.cast hsk j), by
              have h2 : stepCounts w₂ = (a - s1, b - s2, c - s3) := by
                have e1 := congrArg Prod.fst hp
                have e2 := congrArg (fun q ↦ q.2.1) hp
                have e3 := congrArg (fun q ↦ q.2.2) hp
                rw [show stepCounts w₁ = (s1, s2, s3) from h1] at e1 e2 e3
                dsimp at e1 e2 e3
                exact Prod.ext (by omega) (Prod.ext (by dsimp; omega) (by dsimp; omega))
              exact (stepCounts_comp_cast hsk w₂).trans h2⟩⟩
        invFun := fun ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩ ↦
          let w₁' : Fin m → Step := fun i ↦ w₁ (Fin.cast hsm.symm i)
          let w₂' : Fin k → Step := fun j ↦ w₂ (Fin.cast hsk.symm j)
          have hw1' : stepCounts w₁' = (s1, s2, s3) :=
            (stepCounts_comp_cast hsm.symm w₁).trans hw₁
          have hw2' : stepCounts w₂' = (a - s1, b - s2, c - s3) :=
            (stepCounts_comp_cast hsk.symm w₂).trans hw₂
          ⟨⟨(w₁', w₂'), by
            rw [hw1', hw2', Prod.mk_add_mk, Prod.mk_add_mk]
            simp only [Prod.mk.injEq]
            exact ⟨by omega, by omega, by omega⟩⟩, hw1'⟩
        left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦
          Subtype.ext (Subtype.ext (Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp)))
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦
          Prod.ext (Subtype.ext (funext fun _ ↦ by simp))
            (Subtype.ext (funext fun _ ↦ by simp)) }
    rw [← Fintype.card_coe]
    have hfc := Fintype.card_congr eFG
    rw [Fintype.card_prod, trinom_eq_card, trinom_eq_card] at hfc
    simpa using hfc
  calc (∑ s ∈ S_dom, trinom s.1 s.2.1 s.2.2 * trinom (a - s.1) (b - s.2.1) (c - s.2.2))
      = ∑ s ∈ S_dom, ((Finset.univ : Finset P).filter fun p ↦ stepCounts p.1.1 = s).card :=
        (Finset.sum_congr rfl hfiber_card).symm
    _ = (Finset.univ : Finset P).card := hfiber.symm
    _ = Fintype.card P := Finset.card_univ
    _ = Fintype.card W := (Fintype.card_congr eWP).symm
    _ = trinom a b c := hW_card

private theorem pmfConvPower_etaStar_unifStep_trinom (ξ : PMF ℕ) (S : Finset Step)
    (hS : S.Nonempty) (n yNeg yZero yPos : ℕ) :
    pmfConvPower (etaStarPMF ξ (unifStepEta S hS)) n (yNeg, yZero, yPos) =
      if (0 < yNeg → stepNegOne ∈ S) ∧
          (0 < yZero → stepZero ∈ S) ∧ (0 < yPos → stepPosOne ∈ S)
      then pmfConvPower ξ n (yNeg + yZero + yPos) *
        ((S.card : ℝ≥0∞)⁻¹ ^ (yNeg + yZero + yPos)) * (trinom yNeg yZero yPos : ℝ≥0∞)
      else 0 := by
  induction n generalizing yNeg yZero yPos with
  | zero =>
    simp only [pmfConvPower_zero, PMF.pure_apply, Prod.zero_eq_mk, Prod.mk.injEq]
    by_cases h0 : yNeg = 0 ∧ yZero = 0 ∧ yPos = 0
    · rcases h0 with ⟨rfl, rfl, rfl⟩; simp [trinom]
    · have hsum0 : yNeg + yZero + yPos ≠ 0 := by omega
      simp only [h0, ↓reduceIte, hsum0, zero_mul]
      split_ifs <;> rfl
  | succ n ih =>
    rw [pmfConvPower_succ, PMF.bind_apply]
    let R := Finset.Iic yNeg ×ˢ Finset.Iic yZero ×ˢ Finset.Iic yPos
    have hfin :
        (∑' s : ℕ × ℕ × ℕ,
            pmfConvPower (etaStarPMF ξ (unifStepEta S hS)) n s *
              (etaStarPMF ξ (unifStepEta S hS)).map (fun x ↦ s + x) (yNeg, yZero, yPos)) =
          ∑ s ∈ R,
            pmfConvPower (etaStarPMF ξ (unifStepEta S hS)) n s *
              etaStarPMF ξ (unifStepEta S hS) (yNeg - s.1, yZero - s.2.1, yPos - s.2.2) := by
      rw [tsum_eq_sum (s := R)]
      · refine Finset.sum_congr rfl fun ⟨s1, s2, s3⟩ hs ↦ ?_
        simp only [R, Finset.mem_product, Finset.mem_Iic] at hs
        rw [PMF.map_apply]
        congr 1
        rw [tsum_eq_single (yNeg - s1, yZero - s2, yPos - s3)]
        · have heq : (yNeg, yZero, yPos) = (s1, s2, s3) + (yNeg - s1, yZero - s2, yPos - s3) := by
            simp only [Prod.mk_add_mk, Prod.mk.injEq]
            exact ⟨by omega, by omega, by omega⟩
          simp [heq]
        · intro ⟨x1, x2, x3⟩ hx
          have hne : (yNeg, yZero, yPos) ≠ (s1, s2, s3) + (x1, x2, x3) := fun heq ↦ hx (by
            simp only [Prod.mk_add_mk, Prod.mk.injEq] at heq
            simp only [Prod.mk.injEq]
            exact ⟨by omega, by omega, by omega⟩)
          split_ifs with hp
          · exact absurd hp hne
          · rfl
      · rintro ⟨s1, s2, s3⟩ hs
        simp only [R, Finset.mem_product, Finset.mem_Iic, not_and] at hs
        rw [PMF.map_apply, tsum_eq_zero_iff.mpr (fun ⟨x1, x2, x3⟩ ↦ by
          split_ifs with hp
          · simp only [Prod.mk_add_mk, Prod.mk.injEq] at hp
            exact absurd (by omega) (hs (by omega) (by omega))
          · rfl), mul_zero]
    rw [hfin]
    by_cases hcond :
        (0 < yNeg → stepNegOne ∈ S) ∧
          (0 < yZero → stepZero ∈ S) ∧ (0 < yPos → stepPosOne ∈ S)
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hcond hn]
      have hterm : ∀ s ∈ R,
          pmfConvPower (etaStarPMF ξ (unifStepEta S hS)) n s *
              etaStarPMF ξ (unifStepEta S hS) (yNeg - s.1, yZero - s.2.1, yPos - s.2.2) =
            (pmfConvPower ξ n (s.1 + s.2.1 + s.2.2) *
                ξ ((yNeg - s.1) + (yZero - s.2.1) + (yPos - s.2.2))) *
              ((S.card : ℝ≥0∞)⁻¹ ^ (yNeg + yZero + yPos)) *
              ((trinom s.1 s.2.1 s.2.2 *
                trinom (yNeg - s.1) (yZero - s.2.1) (yPos - s.2.2) : ℕ) : ℝ≥0∞) := by
        intro s hs
        simp only [R, Finset.mem_product, Finset.mem_Iic] at hs
        have hc1 : (0 < s.1 → stepNegOne ∈ S) ∧ (0 < s.2.1 → stepZero ∈ S) ∧
            (0 < s.2.2 → stepPosOne ∈ S) :=
          ⟨fun h ↦ hcond.1 (lt_of_lt_of_le h hs.1),
           fun h ↦ hcond.2.1 (lt_of_lt_of_le h hs.2.1),
           fun h ↦ hcond.2.2 (lt_of_lt_of_le h hs.2.2)⟩
        have hc2 :
            (0 < yNeg - s.1 → stepNegOne ∈ S) ∧
              (0 < yZero - s.2.1 → stepZero ∈ S) ∧
              (0 < yPos - s.2.2 → stepPosOne ∈ S) :=
          ⟨fun h ↦ hcond.1 (by omega),
           fun h ↦ hcond.2.1 (by omega),
           fun h ↦ hcond.2.2 (by omega)⟩
        rw [ih s.1 s.2.1 s.2.2, etaStarPMF_unifStep_apply,
          ite_eq_left_iff.mpr fun hn ↦ absurd hc1 hn,
          ite_eq_left_iff.mpr fun hn ↦ absurd hc2 hn]
        have hpow : (S.card : ℝ≥0∞)⁻¹ ^ (s.1 + s.2.1 + s.2.2) *
            (S.card : ℝ≥0∞)⁻¹ ^ ((yNeg - s.1) + (yZero - s.2.1) + (yPos - s.2.2)) =
            (S.card : ℝ≥0∞)⁻¹ ^ (yNeg + yZero + yPos) := by
          rw [← pow_add]; congr 1; omega
        rw [Nat.cast_mul]
        calc (pmfConvPower ξ n (s.1 + s.2.1 + s.2.2) *
                (S.card : ℝ≥0∞)⁻¹ ^ (s.1 + s.2.1 + s.2.2) *
                (trinom s.1 s.2.1 s.2.2 : ℝ≥0∞)) *
              (ξ (yNeg - s.1 + (yZero - s.2.1) + (yPos - s.2.2)) *
                (S.card : ℝ≥0∞)⁻¹ ^ (yNeg - s.1 + (yZero - s.2.1) + (yPos - s.2.2)) *
                (trinom (yNeg - s.1) (yZero - s.2.1) (yPos - s.2.2) : ℝ≥0∞))
            = (pmfConvPower ξ n (s.1 + s.2.1 + s.2.2) *
                ξ ((yNeg - s.1) + (yZero - s.2.1) + (yPos - s.2.2))) *
              ((S.card : ℝ≥0∞)⁻¹ ^ (s.1 + s.2.1 + s.2.2) *
                (S.card : ℝ≥0∞)⁻¹ ^ ((yNeg - s.1) + (yZero - s.2.1) + (yPos - s.2.2))) *
              ((trinom s.1 s.2.1 s.2.2 : ℝ≥0∞) *
                (trinom (yNeg - s.1) (yZero - s.2.1) (yPos - s.2.2) : ℝ≥0∞)) := by ring
          _ = _ := by rw [hpow]
      rw [Finset.sum_congr rfl hterm]
      let K := yNeg + yZero + yPos
      rw [← Finset.sum_fiberwise_of_maps_to (fun s hs ↦ by
        simp only [R, Finset.mem_product, Finset.mem_Iic] at hs
        exact Finset.mem_range.mpr (by omega))
        (g := fun (s : ℕ × ℕ × ℕ) ↦ s.1 + s.2.1 + s.2.2)
        (t := Finset.range (K + 1))]
      have hgroup : ∀ m ∈ Finset.range (K + 1),
          (∑ s ∈ R.filter (fun s ↦ s.1 + s.2.1 + s.2.2 = m),
              (pmfConvPower ξ n (s.1 + s.2.1 + s.2.2) *
                  ξ ((yNeg - s.1) + (yZero - s.2.1) + (yPos - s.2.2))) *
                ((S.card : ℝ≥0∞)⁻¹ ^ K) *
                ((trinom s.1 s.2.1 s.2.2 *
                  trinom (yNeg - s.1) (yZero - s.2.1) (yPos - s.2.2) : ℕ) : ℝ≥0∞)) =
            (pmfConvPower ξ n m * ξ (K - m)) *
              ((S.card : ℝ≥0∞)⁻¹ ^ K) * (trinom yNeg yZero yPos : ℝ≥0∞) := by
        intro m hm
        have hm_le : m ≤ K := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
        have hconst : ∀ s ∈ R.filter (fun s ↦ s.1 + s.2.1 + s.2.2 = m),
            (pmfConvPower ξ n (s.1 + s.2.1 + s.2.2) *
                ξ ((yNeg - s.1) + (yZero - s.2.1) + (yPos - s.2.2))) *
              ((S.card : ℝ≥0∞)⁻¹ ^ K) *
              ((trinom s.1 s.2.1 s.2.2 *
                trinom (yNeg - s.1) (yZero - s.2.1) (yPos - s.2.2) : ℕ) : ℝ≥0∞) =
              ((pmfConvPower ξ n m * ξ (K - m)) * ((S.card : ℝ≥0∞)⁻¹ ^ K)) *
                ((trinom s.1 s.2.1 s.2.2 *
                  trinom (yNeg - s.1) (yZero - s.2.1) (yPos - s.2.2) : ℕ) : ℝ≥0∞) := by
          intro s hs
          simp only [Finset.mem_filter, R, Finset.mem_product, Finset.mem_Iic] at hs
          have hrem : (yNeg - s.1) + (yZero - s.2.1) + (yPos - s.2.2) = K - m := by omega
          rw [hs.2, hrem]
        rw [Finset.sum_congr rfl hconst, ← Finset.mul_sum, ← Nat.cast_sum,
          sum_trinom_split yNeg yZero yPos m (K - m) (by omega), mul_assoc]
      rw [Finset.sum_congr rfl hgroup]
      simp_rw [← Finset.sum_mul]
      congr 1; congr 1
      dsimp only [K]
      rw [pmfConvPower_succ, PMF.bind_apply, tsum_eq_sum (s := Finset.range (K + 1))]
      · refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm_le : m ≤ K := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
        rw [PMF.map_apply]
        congr 1
        rw [tsum_eq_single (K - m)]
        · simp [Nat.add_sub_of_le hm_le, K]
        · intro x hx
          have hne : yNeg + yZero + yPos ≠ m + x := fun heq ↦ hx (by omega)
          split_ifs with hp
          · exact absurd hp hne
          · rfl
      · intro m hm
        rw [Finset.mem_range, not_lt] at hm
        rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun x ↦ by
          have hne : yNeg + yZero + yPos ≠ m + x := fun heq ↦ by omega
          split_ifs with hp
          · exact absurd hp hne
          · rfl, mul_zero]
    · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hcond]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      simp only [R, Finset.mem_product, Finset.mem_Iic] at hs
      by_cases hc1 : (0 < s.1 → stepNegOne ∈ S) ∧ (0 < s.2.1 → stepZero ∈ S) ∧
          (0 < s.2.2 → stepPosOne ∈ S)
      · have hc2 :
            ¬((0 < yNeg - s.1 → stepNegOne ∈ S) ∧
                (0 < yZero - s.2.1 → stepZero ∈ S) ∧
                (0 < yPos - s.2.2 → stepPosOne ∈ S)) := fun hc2 ↦ hcond ⟨
          fun h ↦ if h1 : 0 < s.1 then hc1.1 h1 else hc2.1 (by omega),
          fun h ↦ if h2 : 0 < s.2.1 then hc1.2.1 h2 else hc2.2.1 (by omega),
          fun h ↦ if h3 : 0 < s.2.2 then hc1.2.2 h3 else hc2.2.2 (by omega)⟩
        rw [etaStarPMF_unifStep_apply, ite_eq_right_iff.mpr fun hp ↦ absurd hp hc2, mul_zero]
      · rw [ih s.1 s.2.1 s.2.2, ite_eq_right_iff.mpr fun hp ↦ absurd hp hc1, zero_mul]

/-- Explicit `n`-fold convolution power formula for `etaStarPMF ξ (unifStepEta S hS)`. -/
theorem pmfConvPower_etaStar_unifStep (ξ : PMF ℕ) (S : Finset Step) (hS : S.Nonempty)
    (n yNeg yZero yPos : ℕ) :
    pmfConvPower (etaStarPMF ξ (unifStepEta S hS)) n (yNeg, yZero, yPos) =
      if (0 < yNeg → stepNegOne ∈ S) ∧
          (0 < yZero → stepZero ∈ S) ∧ (0 < yPos → stepPosOne ∈ S)
      then pmfConvPower ξ n (yNeg + yZero + yPos) *
        ((S.card : ℝ≥0∞)⁻¹ ^ (yNeg + yZero + yPos)) *
        (((yNeg + yZero + yPos).factorial : ℝ≥0∞) /
          (yNeg.factorial * yZero.factorial * yPos.factorial))
      else 0 := by
  rw [pmfConvPower_etaStar_unifStep_trinom, trinom_cast_eq_div]

private theorem treeWeight_aary_eq (A : Set ℕ) (hA0 : 0 ∈ A) (S : Finset Step) (hS : S.Nonempty)
    {u : OrderedTree ℤ} (hu : IsWellIncrement u) :
    treeWeight (aaryXi A hA0) (unifStepEta S hS) u =
      {v : OrderedTree ℤ | HasStepIncrements (S : Set Step) v ∧ AllOutDegIn A v}.indicator
        (fun v ↦
          (S.card : ℝ≥0∞)⁻¹ ^ (numVertices v - 1) * (aaryNorm A)⁻¹ ^ numVertices v *
            (2 : ℝ≥0∞)⁻¹ ^ (numVertices v - 1)) u := by
  classical
  induction u using OrderedTree.ind with
  | node l cs ih =>
    rw [isWellIncrement_node_iff] at hu
    have hstep : ∀ i : Fin cs.length,
        (cs[i]).label - l = -1 ∨ (cs[i]).label - l = 0 ∨ (cs[i]).label - l = 1 :=
      fun i ↦ (hu cs[i] (List.getElem_mem _)).1
    rw [treeWeight_node (aaryXi A hA0) (unifStepEta S hS) l cs hstep, aaryXi_apply,
      Set.indicator_apply, unifStepEta_apply]
    have hcond_iff :
        (HasStepIncrements (S : Set Step) (.node l cs) ∧ AllOutDegIn A (.node l cs)) ↔
          (∀ i : Fin cs.length, (⟨(cs[i]).label - l, hstep i⟩ : Step) ∈ S) ∧
            cs.length ∈ A ∧
            ∀ i : Fin cs.length,
              HasStepIncrements (S : Set Step) cs[i] ∧ AllOutDegIn A cs[i] := by
      rw [hasStepIncrements_node_iff, allOutDegIn_node_iff]
      constructor
      · rintro ⟨hs, ha, hcs⟩
        refine ⟨fun i ↦ ?_, ha, fun i ↦ ⟨(hs cs[i] (List.getElem_mem _)).2,
          hcs cs[i] (List.getElem_mem _)⟩⟩
        obtain ⟨_, hmem⟩ := (hs cs[i] (List.getElem_mem _)).1
        exact hmem
      · rintro ⟨hw, ha, hcs⟩
        refine ⟨fun c hc ↦ ?_, ha, fun c hc ↦ ?_⟩
        · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
          exact ⟨⟨hstep ⟨i, hi⟩, hw ⟨i, hi⟩⟩, (hcs ⟨i, hi⟩).1⟩
        · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
          exact (hcs ⟨i, hi⟩).2
    by_cases hcond : HasStepIncrements (S : Set Step) (.node l cs) ∧ AllOutDegIn A (.node l cs)
    · rw [Set.indicator_of_mem hcond]
      obtain ⟨hw, ha, hcs⟩ := hcond_iff.mp hcond
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd ha hn,
        ite_eq_left_iff.mpr fun hn ↦ absurd hw hn]
      have hprod :
          (∏ i : Fin cs.length, treeWeight (aaryXi A hA0) (unifStepEta S hS) cs[i]) =
            ∏ i : Fin cs.length,
              ((S.card : ℝ≥0∞)⁻¹ ^ (numVertices cs[i] - 1) *
                (aaryNorm A)⁻¹ ^ numVertices cs[i] *
                (2 : ℝ≥0∞)⁻¹ ^ (numVertices cs[i] - 1)) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [ih cs[i] (List.getElem_mem _) (hu cs[i] (List.getElem_mem _)).2,
          Set.indicator_of_mem (hcs i)]
      rw [hprod, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
      have he1 := sum_child_numVertices_sub_one l cs
      have he2 := sum_child_numVertices_eq l cs
      have ha_pow :
          (aaryNorm A)⁻¹ * (aaryNorm A)⁻¹ ^ (∑ i : Fin cs.length, numVertices cs[i]) =
            (aaryNorm A)⁻¹ ^ (1 + ∑ i : Fin cs.length, numVertices cs[i]) := by
        rw [add_comm 1, pow_succ']
      calc ((aaryNorm A)⁻¹ * (2 : ℝ≥0∞)⁻¹ ^ cs.length) *
              (S.card : ℝ≥0∞)⁻¹ ^ cs.length *
            ((S.card : ℝ≥0∞)⁻¹ ^ (∑ i : Fin cs.length, (numVertices cs[i] - 1)) *
              (aaryNorm A)⁻¹ ^ (∑ i : Fin cs.length, numVertices cs[i]) *
              (2 : ℝ≥0∞)⁻¹ ^ (∑ i : Fin cs.length, (numVertices cs[i] - 1)))
          = ((S.card : ℝ≥0∞)⁻¹ ^ cs.length *
                (S.card : ℝ≥0∞)⁻¹ ^ (∑ i : Fin cs.length, (numVertices cs[i] - 1))) *
              ((aaryNorm A)⁻¹ * (aaryNorm A)⁻¹ ^ (∑ i : Fin cs.length, numVertices cs[i])) *
              ((2 : ℝ≥0∞)⁻¹ ^ cs.length *
                (2 : ℝ≥0∞)⁻¹ ^ (∑ i : Fin cs.length, (numVertices cs[i] - 1))) := by ring
        _ = (S.card : ℝ≥0∞)⁻¹ ^
                (cs.length + ∑ i : Fin cs.length, (numVertices cs[i] - 1)) *
              (aaryNorm A)⁻¹ ^ (1 + ∑ i : Fin cs.length, numVertices cs[i]) *
              (2 : ℝ≥0∞)⁻¹ ^
                (cs.length + ∑ i : Fin cs.length, (numVertices cs[i] - 1)) := by
            rw [← pow_add, ← pow_add, ha_pow]
        _ = _ := by rw [he1, he2]
    · rw [Set.indicator_of_notMem hcond]
      have hnot : ¬((∀ i : Fin cs.length, (⟨(cs[i]).label - l, hstep i⟩ : Step) ∈ S) ∧
          cs.length ∈ A ∧
          ∀ i : Fin cs.length, HasStepIncrements (S : Set Step) cs[i] ∧ AllOutDegIn A cs[i]) :=
        fun h ↦ hcond (hcond_iff.mpr h)
      by_cases hw : ∀ i : Fin cs.length, (⟨(cs[i]).label - l, hstep i⟩ : Step) ∈ S
      · by_cases ha : cs.length ∈ A
        · have hsub : ∃ i : Fin cs.length,
              ¬(HasStepIncrements (S : Set Step) cs[i] ∧ AllOutDegIn A cs[i]) := by
            by_contra hall; push Not at hall; exact hnot ⟨hw, ha, hall⟩
          obtain ⟨i₀, hi₀⟩ := hsub
          have hzi : treeWeight (aaryXi A hA0) (unifStepEta S hS) cs[i₀] = 0 := by
            rw [ih cs[i₀] (List.getElem_mem _) (hu cs[i₀] (List.getElem_mem _)).2,
              Set.indicator_of_notMem hi₀]
          rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hzi, mul_zero]
        · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp ha, zero_mul, zero_mul]
      · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hw, mul_zero, zero_mul]

/-- Weight of a well-labelled tree `t : WellLabelledTree 0` with edge profile `x` under Model 1
`(aaryXi A hA0, unifStepEta S hS)` on the support `HasStepIncrements S t ∧ AllOutDegIn A t`. -/
theorem bgwLaw_aary_eq_of (A : Set ℕ) (hA0 : 0 ∈ A) (S : Finset Step) (hS : S.Nonempty)
    {x : ℤ → ℤ → ℕ} {t : WellLabelledTree 0} (hx : HasEdgeProfile x t.1)
    (hs : HasStepIncrements (S : Set Step) t.1) (ha : AllOutDegIn A t.1) :
    (bgwLaw (aaryXi A hA0) (unifStepEta S hS)
        (aaryXi_one_lt_one A hA0) (aaryXi_mean_le_one A hA0) 0) t =
      (S.card : ℝ≥0∞)⁻¹ ^ (∑' p : ℤ × ℤ, x p.1 p.2) *
        (aaryNorm A)⁻¹ ^ ((∑' p : ℤ × ℤ, x p.1 p.2) + 1) *
        (2 : ℝ≥0∞)⁻¹ ^ (∑' p : ℤ × ℤ, x p.1 p.2) := by
  have hwt : IsWellIncrement t.1 := ((isWellLabelled_iff 0 t.1).mp t.2).2
  have hnv : numVertices t.1 = (∑' p : ℤ × ℤ, x p.1 p.2) + 1 :=
    numVertices_eq_of_hasEdgeProfile hx
  have hmem :
      t.1 ∈ {v : OrderedTree ℤ | HasStepIncrements (S : Set Step) v ∧ AllOutDegIn A v} :=
    ⟨hs, ha⟩
  rw [bgwLaw_apply, treeWeight_aary_eq A hA0 S hS hwt, Set.indicator_of_mem hmem, hnv]
  simp only [Nat.add_sub_cancel]

/-- Zero weight outside the support under Model 1 `(aaryXi A hA0, unifStepEta S hS)`. -/
theorem bgwLaw_aary_eq_zero (A : Set ℕ) (hA0 : 0 ∈ A) (S : Finset Step) (hS : S.Nonempty)
    {t : WellLabelledTree 0}
    (hnot : ¬(HasStepIncrements (S : Set Step) t.1 ∧ AllOutDegIn A t.1)) :
    (bgwLaw (aaryXi A hA0) (unifStepEta S hS)
        (aaryXi_one_lt_one A hA0) (aaryXi_mean_le_one A hA0) 0) t = 0 := by
  have hwt : IsWellIncrement t.1 := ((isWellLabelled_iff 0 t.1).mp t.2).2
  rw [bgwLaw_apply, treeWeight_aary_eq A hA0 S hS hwt, Set.indicator_of_notMem hnot]

/-- Weight of a well-labelled tree `t : WellLabelledTree 0` with edge profile `x` under Model 1
`(aaryXi A hA0, unifStepEta S hS)`. -/
theorem bgwLaw_aary_eq (A : Set ℕ) (hA0 : 0 ∈ A) (S : Finset Step) (hS : S.Nonempty)
    {x : ℤ → ℤ → ℕ} {t : WellLabelledTree 0}
    [Decidable (HasStepIncrements (S : Set Step) t.1 ∧ AllOutDegIn A t.1)]
    (hx : HasEdgeProfile x t.1) :
    (bgwLaw (aaryXi A hA0) (unifStepEta S hS)
        (aaryXi_one_lt_one A hA0) (aaryXi_mean_le_one A hA0) 0) t =
      if HasStepIncrements (S : Set Step) t.1 ∧ AllOutDegIn A t.1 then
        (S.card : ℝ≥0∞)⁻¹ ^ (∑' p : ℤ × ℤ, x p.1 p.2) *
          (aaryNorm A)⁻¹ ^ ((∑' p : ℤ × ℤ, x p.1 p.2) + 1) *
          (2 : ℝ≥0∞)⁻¹ ^ (∑' p : ℤ × ℤ, x p.1 p.2)
      else 0 := by
  by_cases hcond : HasStepIncrements (S : Set Step) t.1 ∧ AllOutDegIn A t.1
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hcond hn,
      bgwLaw_aary_eq_of A hA0 S hS hx hcond.1 hcond.2]
  · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hcond,
      bgwLaw_aary_eq_zero A hA0 S hS hcond]

/-! ### 4. Model 2: Poisson(1) offspring distribution and uniform steps -/

private theorem tsum_poissonOneXi_aux :
    (∑' k : ℕ, ENNReal.ofReal (Real.exp (-1) / (k.factorial : ℝ))) = 1 := by
  have hhas : HasSum (fun k : ℕ ↦ Real.exp (-1) / (k.factorial : ℝ)) 1 := by
    simpa [mul_div_assoc] using ProbabilityTheory.hasSum_one_poissonMeasure 1
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hhas.summable, hhas.tsum_eq,
    ENNReal.ofReal_one]

/-- The critical Poisson(1) offspring distribution $\xi(k) = e^{-1} / k!$. -/
noncomputable def poissonOneXi : PMF ℕ :=
  ⟨fun k ↦ ENNReal.ofReal (Real.exp (-1) / (k.factorial : ℝ)),
    tsum_poissonOneXi_aux ▸ CompleteLattice.summable.hasSum⟩

/-- Evaluation formula for `poissonOneXi`. -/
@[simp]
theorem poissonOneXi_apply (k : ℕ) :
    poissonOneXi k = ENNReal.ofReal (Real.exp (-1) / (k.factorial : ℝ)) := by
  rw [poissonOneXi]; rfl

/-- `poissonOneXi 1 < 1`. -/
theorem poissonOneXi_one_lt_one : poissonOneXi 1 < 1 := by
  rw [poissonOneXi_apply, Nat.factorial_one, Nat.cast_one, div_one, ← ENNReal.ofReal_one,
    ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
  exact Real.exp_lt_one_iff.mpr (by norm_num)

/-- The mean of `poissonOneXi` is `1`. -/
theorem poissonOneXi_mean_eq_one :
    ∑' k : ℕ, (k : ℝ≥0∞) * poissonOneXi k = 1 := by
  rw [tsum_eq_zero_add' CompleteLattice.summable]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  have hshift : ∀ m : ℕ,
      ((m + 1 : ℕ) : ℝ≥0∞) * poissonOneXi (m + 1) = poissonOneXi m := fun m ↦ by
    rw [poissonOneXi_apply, poissonOneXi_apply, ← ENNReal.ofReal_natCast (m + 1),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hm0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    field_simp [hm0]
  simp_rw [hshift]
  exact poissonOneXi.tsum_coe

/-- `poissonOneXi` is critical (`∑' k, k * poissonOneXi k ≤ 1`). -/
theorem poissonOneXi_mean_le_one :
    ∑' k : ℕ, (k : ℝ≥0∞) * poissonOneXi k ≤ 1 :=
  poissonOneXi_mean_eq_one.le

/-- Explicit `n`-fold convolution power formula for `poissonOneXi`. -/
theorem pmfConvPower_poissonOneXi (n k : ℕ) :
    pmfConvPower poissonOneXi n k =
      ENNReal.ofReal (Real.exp (-(n : ℝ)) * (n : ℝ) ^ k / (k.factorial : ℝ)) := by
  induction n generalizing k with
  | zero =>
    simp only [pmfConvPower_zero, PMF.pure_apply, Nat.cast_zero, neg_zero, Real.exp_zero, one_mul]
    by_cases hk : k = 0
    · subst hk; simp
    · simp [hk, zero_pow hk]
  | succ n ih =>
    rw [pmfConvPower_succ, PMF.bind_apply]
    have hsplit :
        (∑' s : ℕ, pmfConvPower poissonOneXi n s * (poissonOneXi.map fun x ↦ s + x) k) =
          ∑ s ∈ Finset.range (k + 1), pmfConvPower poissonOneXi n s * poissonOneXi (k - s) := by
      rw [tsum_eq_sum (s := Finset.range (k + 1))]
      · refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hsk : s ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hs)
        rw [PMF.map_apply]
        congr 1
        rw [tsum_eq_single (k - s)]
        · simp [Nat.add_sub_of_le hsk]
        · intro x hx
          have hne : k ≠ s + x := fun heq ↦ hx (by omega)
          simp [hne]
      · intro s hs
        rw [Finset.mem_range, not_lt] at hs
        rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun a ↦ by
          have hne : k ≠ s + a := fun heq ↦ by omega
          simp [hne], mul_zero]
    rw [hsplit]
    have hcast :
        (∑ s ∈ Finset.range (k + 1),
            pmfConvPower poissonOneXi n s * poissonOneXi (k - s)) =
          ENNReal.ofReal (∑ s ∈ Finset.range (k + 1),
            (Real.exp (-(n : ℝ)) * (n : ℝ) ^ s / (s.factorial : ℝ)) *
              (Real.exp (-1) / ((k - s).factorial : ℝ))) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [ih s, poissonOneXi_apply, ENNReal.ofReal_mul (by positivity)]
    rw [hcast]
    congr 1
    have hexp : Real.exp (-(n : ℝ)) * Real.exp (-1) = Real.exp (-((n + 1 : ℕ) : ℝ)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have hterm : ∀ s ∈ Finset.range (k + 1),
        (Real.exp (-(n : ℝ)) * (n : ℝ) ^ s / (s.factorial : ℝ)) *
            (Real.exp (-1) / ((k - s).factorial : ℝ)) =
          (Real.exp (-((n + 1 : ℕ) : ℝ)) / (k.factorial : ℝ)) *
            ((n : ℝ) ^ s * (1 : ℝ) ^ (k - s) * (k.choose s : ℝ)) := fun s hs ↦ by
      have hsk : s ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hs)
      have hbin : ((k.choose s : ℝ) * (s.factorial : ℝ) * ((k - s).factorial : ℝ)) =
          (k.factorial : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hsk
      have hs_ne : (s.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
      have hks_ne : ((k - s).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - s))
      rw [one_pow, mul_one, ← hexp]
      calc (Real.exp (-(n : ℝ)) * (n : ℝ) ^ s / (s.factorial : ℝ)) *
              (Real.exp (-1) / ((k - s).factorial : ℝ))
          = (Real.exp (-(n : ℝ)) * Real.exp (-1)) * (n : ℝ) ^ s /
              ((s.factorial : ℝ) * ((k - s).factorial : ℝ)) := by ring
        _ = (Real.exp (-(n : ℝ)) * Real.exp (-1)) * (n : ℝ) ^ s * (k.choose s : ℝ) /
              ((k.choose s : ℝ) * (s.factorial : ℝ) * ((k - s).factorial : ℝ)) := by
            have hch : (k.choose s : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hsk))
            field_simp [hs_ne, hks_ne, hch]
        _ = (Real.exp (-(n : ℝ)) * Real.exp (-1) / (k.factorial : ℝ)) *
              ((n : ℝ) ^ s * (k.choose s : ℝ)) := by
            rw [hbin]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← add_pow]
    push_cast; ring

private theorem treeWeight_poissonOne_eq (S : Finset Step) (hS : S.Nonempty)
    {u : OrderedTree ℤ} (hu : IsWellIncrement u) :
    treeWeight poissonOneXi (unifStepEta S hS) u =
      {v : OrderedTree ℤ | HasStepIncrements (S : Set Step) v}.indicator
        (fun v ↦ (S.card : ℝ≥0∞)⁻¹ ^ (numVertices v - 1) *
          ENNReal.ofReal (Real.exp (-(numVertices v : ℝ))) *
          (treeDegFact v : ℝ≥0∞)⁻¹) u := by
  classical
  induction u using OrderedTree.ind with
  | node l cs ih =>
    rw [isWellIncrement_node_iff] at hu
    have hstep : ∀ i : Fin cs.length,
        (cs[i]).label - l = -1 ∨ (cs[i]).label - l = 0 ∨ (cs[i]).label - l = 1 :=
      fun i ↦ (hu cs[i] (List.getElem_mem _)).1
    rw [treeWeight_node poissonOneXi (unifStepEta S hS) l cs hstep, poissonOneXi_apply,
      unifStepEta_apply]
    have hcond_iff :
        HasStepIncrements (S : Set Step) (.node l cs) ↔
          (∀ i : Fin cs.length, (⟨(cs[i]).label - l, hstep i⟩ : Step) ∈ S) ∧
            ∀ i : Fin cs.length, HasStepIncrements (S : Set Step) cs[i] := by
      rw [hasStepIncrements_node_iff]
      constructor
      · intro hs
        refine ⟨fun i ↦ ?_, fun i ↦ (hs cs[i] (List.getElem_mem _)).2⟩
        obtain ⟨_, hmem⟩ := (hs cs[i] (List.getElem_mem _)).1
        exact hmem
      · rintro ⟨hw, hcs⟩ c hc
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
        exact ⟨⟨hstep ⟨i, hi⟩, hw ⟨i, hi⟩⟩, hcs ⟨i, hi⟩⟩
    by_cases hcond : HasStepIncrements (S : Set Step) (.node l cs)
    · rw [Set.indicator_of_mem hcond]
      obtain ⟨hw, hcs⟩ := hcond_iff.mp hcond
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd hw hn]
      have hprod :
          (∏ i : Fin cs.length, treeWeight poissonOneXi (unifStepEta S hS) cs[i]) =
            ∏ i : Fin cs.length,
              ((S.card : ℝ≥0∞)⁻¹ ^ (numVertices cs[i] - 1) *
                ENNReal.ofReal (Real.exp (-(numVertices cs[i] : ℝ))) *
                (treeDegFact cs[i] : ℝ≥0∞)⁻¹) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [ih cs[i] (List.getElem_mem _) (hu cs[i] (List.getElem_mem _)).2,
          Set.indicator_of_mem (hcs i)]
      have hpoi :
          ENNReal.ofReal (Real.exp (-1) / (cs.length.factorial : ℝ)) =
            ENNReal.ofReal (Real.exp (-1)) * (cs.length.factorial : ℝ≥0∞)⁻¹ := by
        rw [div_eq_mul_inv, ENNReal.ofReal_mul (Real.exp_pos (-1)).le,
          ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)),
          ENNReal.ofReal_natCast]
      have hexp_prod :
          ENNReal.ofReal (Real.exp (-1)) *
              (∏ i : Fin cs.length, ENNReal.ofReal (Real.exp (-(numVertices cs[i] : ℝ)))) =
            ENNReal.ofReal (Real.exp (-(numVertices (.node l cs) : ℝ))) := by
        rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le),
          ← ENNReal.ofReal_mul (Real.exp_pos (-1)).le, ← Real.exp_sum, ← Real.exp_add]
        congr 2
        have he2 := sum_child_numVertices_eq l cs
        have he2r : (1 : ℝ) + ∑ i : Fin cs.length, (numVertices cs[i] : ℝ) =
            (numVertices (.node l cs) : ℝ) := by
          exact_mod_cast he2
        rw [← he2r, Finset.sum_neg_distrib]; ring
      have hfact_prod :
          (cs.length.factorial : ℝ≥0∞)⁻¹ *
              (∏ i : Fin cs.length, (treeDegFact cs[i] : ℝ≥0∞)⁻¹) =
            (treeDegFact (.node l cs) : ℝ≥0∞)⁻¹ := by
        rw [prod_inv_treeDegFact, prod_getElem_treeDegFact, mul_comm,
          ← ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _))
            (Or.inr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))),
          mul_comm, ← Nat.cast_mul, ← treeDegFact_node l cs]
      rw [hprod, hpoi, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum]
      calc (ENNReal.ofReal (Real.exp (-1)) * (cs.length.factorial : ℝ≥0∞)⁻¹) *
              (S.card : ℝ≥0∞)⁻¹ ^ cs.length *
              ((S.card : ℝ≥0∞)⁻¹ ^ (∑ i : Fin cs.length, (numVertices cs[i] - 1)) *
                (∏ i : Fin cs.length, ENNReal.ofReal (Real.exp (-(numVertices cs[i] : ℝ)))) *
                (∏ i : Fin cs.length, (treeDegFact cs[i] : ℝ≥0∞)⁻¹))
          = ((S.card : ℝ≥0∞)⁻¹ ^ cs.length *
                (S.card : ℝ≥0∞)⁻¹ ^ (∑ i : Fin cs.length, (numVertices cs[i] - 1))) *
              (ENNReal.ofReal (Real.exp (-1)) *
                (∏ i : Fin cs.length, ENNReal.ofReal (Real.exp (-(numVertices cs[i] : ℝ))))) *
              ((cs.length.factorial : ℝ≥0∞)⁻¹ *
                (∏ i : Fin cs.length, (treeDegFact cs[i] : ℝ≥0∞)⁻¹)) := by ring
        _ = (S.card : ℝ≥0∞)⁻¹ ^ (numVertices (.node l cs) - 1) *
              ENNReal.ofReal (Real.exp (-(numVertices (.node l cs) : ℝ))) *
              (treeDegFact (.node l cs) : ℝ≥0∞)⁻¹ := by
            rw [← pow_add, sum_child_numVertices_sub_one l cs, hexp_prod, hfact_prod]
    · rw [Set.indicator_of_notMem hcond]
      have hnot : ¬((∀ i : Fin cs.length, (⟨(cs[i]).label - l, hstep i⟩ : Step) ∈ S) ∧
          ∀ i : Fin cs.length, HasStepIncrements (S : Set Step) cs[i]) :=
        fun h ↦ hcond (hcond_iff.mpr h)
      by_cases hw : ∀ i : Fin cs.length, (⟨(cs[i]).label - l, hstep i⟩ : Step) ∈ S
      · obtain ⟨i₀, hi₀⟩ :
            ∃ i : Fin cs.length, ¬HasStepIncrements (S : Set Step) cs[i] := by
          by_contra hall; push Not at hall; exact hnot ⟨hw, hall⟩
        have hzi : treeWeight poissonOneXi (unifStepEta S hS) cs[i₀] = 0 := by
          rw [ih cs[i₀] (List.getElem_mem _) (hu cs[i₀] (List.getElem_mem _)).2,
            Set.indicator_of_notMem hi₀]
        rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hzi, mul_zero]
      · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hw, mul_zero, zero_mul]

/-- Weight of a well-labelled tree `t : WellLabelledTree 0` with edge profile `x` under Model 2
`(poissonOneXi, unifStepEta S hS)` on the support `HasStepIncrements S t`. -/
theorem bgwLaw_poissonOne_eq_of (S : Finset Step) (hS : S.Nonempty)
    {x : ℤ → ℤ → ℕ} {t : WellLabelledTree 0} (hx : HasEdgeProfile x t.1)
    (hs : HasStepIncrements (S : Set Step) t.1) :
    (bgwLaw poissonOneXi (unifStepEta S hS)
        poissonOneXi_one_lt_one poissonOneXi_mean_le_one 0) t =
      (S.card : ℝ≥0∞)⁻¹ ^ (∑' p : ℤ × ℤ, x p.1 p.2) *
        ENNReal.ofReal (Real.exp (-(((∑' p : ℤ × ℤ, x p.1 p.2) + 1 : ℕ) : ℝ))) *
        (treeDegFact t.1 : ℝ≥0∞)⁻¹ := by
  have hwt : IsWellIncrement t.1 := ((isWellLabelled_iff 0 t.1).mp t.2).2
  have hnv : numVertices t.1 = (∑' p : ℤ × ℤ, x p.1 p.2) + 1 :=
    numVertices_eq_of_hasEdgeProfile hx
  rw [bgwLaw_apply, treeWeight_poissonOne_eq S hS hwt, Set.indicator_of_mem hs, hnv]
  simp only [Nat.add_sub_cancel]

/-- Zero weight outside the support under Model 2 `(poissonOneXi, unifStepEta S hS)`. -/
theorem bgwLaw_poissonOne_eq_zero (S : Finset Step) (hS : S.Nonempty)
    {t : WellLabelledTree 0} (hnot : ¬HasStepIncrements (S : Set Step) t.1) :
    (bgwLaw poissonOneXi (unifStepEta S hS)
        poissonOneXi_one_lt_one poissonOneXi_mean_le_one 0) t = 0 := by
  have hwt : IsWellIncrement t.1 := ((isWellLabelled_iff 0 t.1).mp t.2).2
  rw [bgwLaw_apply, treeWeight_poissonOne_eq S hS hwt, Set.indicator_of_notMem hnot]

/-- Weight of a well-labelled tree `t : WellLabelledTree 0` with edge profile `x` under Model 2
`(poissonOneXi, unifStepEta S hS)`. -/
theorem bgwLaw_poissonOne_eq (S : Finset Step) (hS : S.Nonempty)
    {x : ℤ → ℤ → ℕ} {t : WellLabelledTree 0}
    [Decidable (HasStepIncrements (S : Set Step) t.1)] (hx : HasEdgeProfile x t.1) :
    (bgwLaw poissonOneXi (unifStepEta S hS)
        poissonOneXi_one_lt_one poissonOneXi_mean_le_one 0) t =
      if HasStepIncrements (S : Set Step) t.1 then
        (S.card : ℝ≥0∞)⁻¹ ^ (∑' p : ℤ × ℤ, x p.1 p.2) *
          ENNReal.ofReal (Real.exp (-(((∑' p : ℤ × ℤ, x p.1 p.2) + 1 : ℕ) : ℝ))) *
          (treeDegFact t.1 : ℝ≥0∞)⁻¹
      else 0 := by
  by_cases hs : HasStepIncrements (S : Set Step) t.1
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hs hn, bgwLaw_poissonOne_eq_of S hS hx hs]
  · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hs, bgwLaw_poissonOne_eq_zero S hS hs]

end Papers.arxiv_2611_12525
