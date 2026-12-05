module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaspars Balodis, "An Optimal Separation
   Between Certificate Complexity and Approximate Degree", arXiv:2608.30351,
   https://arxiv.org/abs/2608.30351. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_30351.ApproxDegree
public import Papers.arxiv_2608_30351.BaseFunction
public import Papers.arxiv_2608_30351.Sparsity
public import Papers.arxiv_2608_30351.Totalization
import CslibFrontier.Foundations.Data.BitString.Sign.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Low-degree certificate verifiers and the base-function theorem

Formalization of Section 4 (`sec:certifier`) and Theorem 3.1 (`thm:base`) of `arXiv:2608.30351`.

## Main results

* **Proposition 4.2 (`prop:Wdeg`)**: `residualDeficiency_mem_lowDegree` — the residual deficiency
  count `W(A, x)` has multilinear degree at most `(ℓ + 2) * ((ℓ + 1) * ℓ) + 2 = O(log³ n)`.
* **Proposition 4.3 (`prop:Wbound`)**: `residualDeficiency_le_paramL` — `W(A, x) ∈ {0, …, L}` on
  every Boolean input `(x, A)` (even when `A` is unsorted or malformed).
* **Proposition 4.4 (`prop:zerotest`)**: `approxDegree_witnessPred_false_le` — a single zero-test
  applied to the total deficiency `T(j, A, x)` gives `adeg(φ₀) ≤ (√(2(n + L)) + 1) · O(log³ n)`.
* **Lemma 4.1 (`lem:certifier`)**: `approxDegree_witnessPred_true_le` and
  `witnessPred_approxDegree_le` — both `φ₀` and `φ₁` have `1/3`-approximate degree `Õ(√n)`.
* **Theorem 3.1 (`thm:base`)**: `base_function_theorem` — complete base-function package for
  every power of two `n = 2^ℓ` with `ℓ ≥ 5`.
-/

public section

open scoped NNReal

namespace Papers.arxiv_2608_30351

open Cslib Cslib.BitString Cslib.QueryComplexity Finset

/-! ### Coordinate projections inside `BitString (2 * n^2 + descLen ℓ)` -/

/-- Matrix bit coordinate `(i, j, b)` inside the packed `(x, y)` bit string. -/
private noncomputable def matCoord (ℓ : ℕ) (i j : Fin (paramN ℓ)) (b : Bool) :
    Fin (2 * (paramN ℓ) ^ 2 + descLen ℓ) :=
  Fin.castAdd (descLen ℓ) (matrixIndexEquiv (paramN ℓ) (i, j, b))

/-- Kill-column bit coordinate `b : Fin ℓ` inside the packed `(x, y)` bit string. -/
private noncomputable def killColCoord (ℓ : ℕ) (b : Fin ℓ) :
    Fin (2 * (paramN ℓ) ^ 2 + descLen ℓ) :=
  Fin.natAdd (2 * (paramN ℓ) ^ 2) (descSplitEquiv ℓ (Fin.castAdd (paramM ℓ * ℓ) b))

/-- Row-list bit coordinate `p : Fin (M * ℓ)` inside the packed `(x, y)` bit string. -/
private noncomputable def rowListCoord (ℓ : ℕ) (p : Fin (paramM ℓ * ℓ)) :
    Fin (2 * (paramN ℓ) ^ 2 + descLen ℓ) :=
  Fin.natAdd (2 * (paramN ℓ) ^ 2) (descSplitEquiv ℓ (Fin.natAdd ℓ p))

/-- Decoding the row list from `sndBits w` agrees with decoding the `rowListCoord ℓ` projection. -/
private theorem decodeZeroDesc_snd_eq (ℓ : ℕ)
    (w : BitString (2 * (paramN ℓ) ^ 2 + descLen ℓ)) :
    (decodeZeroDesc ℓ (sndBits w)).2 =
      decodeRowList (paramM ℓ) ℓ (fun p ↦ w (rowListCoord ℓ p)) := by
  rw [decodeZeroDesc_snd]
  congr 1

/-- Decoding the kill column from `sndBits w` agrees with decoding the `killColCoord ℓ`
projection. -/
private theorem decodeZeroDesc_fst_eq (ℓ : ℕ)
    (w : BitString (2 * (paramN ℓ) ^ 2 + descLen ℓ)) :
    (decodeZeroDesc ℓ (sndBits w)).1 =
      BitString.equivFin ℓ (fun b ↦ w (killColCoord ℓ b)) := by
  rw [decodeZeroDesc_fst]
  congr 1

/-! ### Propositions 4.2 (`prop:Wdeg`) and 4.3 (`prop:Wbound`) -/

/-- Exact degree bound for `W(A, x)` and `T(j, A, x)`: `(ℓ + 2) * ((ℓ + 1) * ℓ) + 2`. -/
def countDegBound (ℓ : ℕ) : ℕ :=
  (ℓ + 2) * ((ℓ + 1) * ℓ) + 2

/-- Common approximate-degree bound for `φ₀` and `φ₁`:
`(⌊√(2(n + L))⌋ + 1) * ((ℓ + 2) * ((ℓ + 1) * ℓ) + 2)`. -/
def certifierDegBound (ℓ : ℕ) : ℕ :=
  (Nat.sqrt (2 * (paramN ℓ + paramL ℓ)) + 1) * countDegBound ℓ

/-- Explicit real upper bound `(certifierDegBound ℓ : ℝ) ≤ 9 * √n * ℓ⁴` for `ℓ ≥ 5`. -/
theorem certifierDegBound_le_real {ℓ : ℕ} (hℓ : 5 ≤ ℓ) :
    (certifierDegBound ℓ : ℝ) ≤ 9 * Real.sqrt (paramN ℓ : ℝ) * (ℓ : ℝ) ^ 4 := by
  unfold certifierDegBound countDegBound
  set n := paramN ℓ
  have hn_pos : 1 ≤ n := Nat.one_le_two_pow
  have hsqrt_le : (Nat.sqrt (2 * (n + paramL ℓ)) : ℝ) ≤ 2 * (ℓ : ℝ) * Real.sqrt (n : ℝ) := by
    have hsqN : Nat.sqrt (2 * (n + paramL ℓ)) ^ 2 ≤ 2 * (n + paramL ℓ) := Nat.sqrt_le' _
    have hL : paramL ℓ = ℓ * n := rfl
    have hboundN : 2 * (n + paramL ℓ) ≤ 4 * ℓ ^ 2 * n := by
      rw [hL]
      nlinarith
    have hsqR : (Nat.sqrt (2 * (n + paramL ℓ)) : ℝ) ^ 2 ≤
        (2 * (ℓ : ℝ) * Real.sqrt (n : ℝ)) ^ 2 := by
      have h1 : (Nat.sqrt (2 * (n + paramL ℓ)) : ℝ) ^ 2 ≤ (4 * ℓ ^ 2 * n : ℝ) := by
        exact_mod_cast hsqN.trans hboundN
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      linarith
    exact le_of_sq_le_sq hsqR (by positivity)
  have h1le : (1 : ℝ) ≤ (ℓ : ℝ) * Real.sqrt (n : ℝ) := by
    have hℓR : (1 : ℝ) ≤ ℓ := by exact_mod_cast (show 1 ≤ ℓ by omega)
    have hsqn : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hn_pos)
    nlinarith
  have hpolyN : (ℓ + 2) * ((ℓ + 1) * ℓ) + 2 ≤ 3 * ℓ ^ 3 := by
    have hcub : (ℓ + 2) * ((ℓ + 1) * ℓ) + 2 = ℓ ^ 3 + 3 * ℓ ^ 2 + 2 * ℓ + 2 := by ring
    have h5sq : 5 * ℓ ^ 2 ≤ ℓ ^ 3 := by
      calc 5 * ℓ ^ 2 ≤ ℓ * ℓ ^ 2 := Nat.mul_le_mul_right _ hℓ
        _ = ℓ ^ 3 := by ring
    nlinarith
  have hpolyR : (((ℓ + 2) * ((ℓ + 1) * ℓ) + 2 : ℕ) : ℝ) ≤ 3 * (ℓ : ℝ) ^ 3 := by
    exact_mod_cast hpolyN
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  calc ((Nat.sqrt (2 * (n + paramL ℓ)) : ℝ) + 1) *
        (((ℓ + 2) * ((ℓ + 1) * ℓ) + 2 : ℕ) : ℝ)
      ≤ (3 * (ℓ : ℝ) * Real.sqrt (n : ℝ)) * (3 * (ℓ : ℝ) ^ 3) :=
        mul_le_mul (by linarith) hpolyR (by positivity) (by positivity)
    _ = 9 * Real.sqrt (n : ℝ) * (ℓ : ℝ) ^ 4 := by ring

/-- **Proposition 4.2 (`prop:Wdeg`)**: On the Boolean cube, `W(A, x)` belongs to
`lowDegree ℝ _ ((ℓ + 2) * ((ℓ + 1) * ℓ) + 2) = O(log³ n)`. -/
theorem residualDeficiency_mem_lowDegree (ℓ : ℕ)
    (r : Fin ℓ → Fin (paramN ℓ) → Fin (paramN ℓ) → Fin (paramN ℓ)) :
    (fun w : BitString (2 * (paramN ℓ) ^ 2 + descLen ℓ) ↦
      (residualDeficiency ℓ r (decodeZeroDesc ℓ (sndBits w)).2 (fstBits w) : ℝ)) ∈
      lowDegree ℝ (Fin (2 * (paramN ℓ) ^ 2 + descLen ℓ)) (countDegBound ℓ) := by
  -- Step 1: Each `mem_A(i)` has degree `≤ (ℓ + 1) * ℓ`.
  have hmem_deg : ∀ i : Fin (paramN ℓ),
      (fun w : BitString (2 * (paramN ℓ) ^ 2 + descLen ℓ) ↦
        bitVal ℝ (memList ℓ (decodeZeroDesc ℓ (sndBits w)).2 i)) ∈
        lowDegree ℝ (Fin (2 * (paramN ℓ) ^ 2 + descLen ℓ)) ((ℓ + 1) * ℓ) := by
    intro i
    have heq : (fun w : BitString (2 * (paramN ℓ) ^ 2 + descLen ℓ) ↦
        bitVal ℝ (memList ℓ (decodeZeroDesc ℓ (sndBits w)).2 i)) =
        fun w ↦ bitVal ℝ (memList ℓ (decodeRowList (paramM ℓ) ℓ fun p ↦ w (rowListCoord ℓ p)) i) :=
      funext fun w ↦ by rw [decodeZeroDesc_snd_eq]
    rw [heq]
    exact lowDegree_comp_reindex (rowListCoord ℓ) (memList_mem_lowDegree (paramM ℓ) ℓ i)
  -- Step 2: Each residual indicator `E_A(u, v)` has degree `≤ (ℓ + 2) * ((ℓ + 1) * ℓ)`.
  have hE_deg : ∀ u v : Fin (paramN ℓ),
      (fun w : BitString (2 * (paramN ℓ) ^ 2 + descLen ℓ) ↦
        bitVal ℝ (residualIndicator ℓ r (decodeZeroDesc ℓ (sndBits w)).2 u v)) ∈
        lowDegree ℝ (Fin (2 * (paramN ℓ) ^ 2 + descLen ℓ)) ((ℓ + 2) * ((ℓ + 1) * ℓ)) := by
    intro u v
    have hprod : (fun w : BitString (2 * (paramN ℓ) ^ 2 + descLen ℓ) ↦
        bitVal ℝ (residualIndicator ℓ r (decodeZeroDesc ℓ (sndBits w)).2 u v)) =
        (fun w ↦ bitVal ℝ (memList ℓ (decodeZeroDesc ℓ (sndBits w)).2 u)) *
        ((fun w ↦ bitVal ℝ (memList ℓ (decodeZeroDesc ℓ (sndBits w)).2 v)) *
          ∏ k : Fin ℓ,
            fun w ↦ bitVal ℝ (memList ℓ (decodeZeroDesc ℓ (sndBits w)).2 (r k u v))) := by
      funext w
      simp only [residualIndicator_eq, Pi.mul_apply, Finset.prod_apply]
      have hall : bitVal ℝ (decide (∀ k : Fin ℓ,
          memList ℓ (decodeZeroDesc ℓ (sndBits w)).2 (r k u v) = true)) =
          ∏ k : Fin ℓ, bitVal ℝ (memList ℓ (decodeZeroDesc ℓ (sndBits w)).2 (r k u v)) := by
        by_cases h : ∀ k : Fin ℓ, memList ℓ (decodeZeroDesc ℓ (sndBits w)).2 (r k u v) = true
        · rw [decide_eq_true h, bitVal_true]
          symm
          exact Finset.prod_eq_one fun k _ ↦ by simp [h k]
        · rw [decide_eq_false h, bitVal_false]
          push Not at h
          obtain ⟨k₀, hk₀⟩ := h
          have hk0f : memList ℓ (decodeZeroDesc ℓ (sndBits w)).2 (r k₀ u v) = false :=
            Bool.eq_false_iff.2 hk₀
          symm
          exact Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [hk0f])
      have hand : ∀ a b c : Bool,
          bitVal ℝ (a && b && c) = bitVal ℝ a * (bitVal ℝ b * bitVal ℝ c) := by
        intro a b c
        cases a <;> cases b <;> cases c <;> simp
      rw [hand, hall]
    rw [hprod]
    have h1 := prod_mem_lowDegree (Finset.univ : Finset (Fin ℓ)) (a := (ℓ + 1) * ℓ)
      (fun k _ ↦ hmem_deg (r k u v))
    have h2 := mul_mem_lowDegree (hmem_deg v) h1
    have h3 := mul_mem_lowDegree (hmem_deg u) h2
    have hdeg_eq : (ℓ + 1) * ℓ + ((ℓ + 1) * ℓ + #(Finset.univ : Finset (Fin ℓ)) * ((ℓ + 1) * ℓ)) =
        (ℓ + 2) * ((ℓ + 1) * ℓ) := by
      simp only [Finset.card_univ, Fintype.card_fin]
      ring
    rwa [hdeg_eq] at h3
  -- Step 3: Each `1 - Z_{u, v}` has degree `≤ 2`.
  have hZ_deg : ∀ u v : Fin (paramN ℓ),
      (fun w : BitString (2 * (paramN ℓ) ^ 2 + descLen ℓ) ↦
        1 - bitVal ℝ (nonMatchingWitness (paramN ℓ) (fstBits w) u v)) ∈
        lowDegree ℝ (Fin (2 * (paramN ℓ) ^ 2 + descLen ℓ)) 2 := by
    intro u v
    have hbool : ∀ a b : Bool,
        1 - bitVal ℝ (!a && !b) = 1 - (1 - bitVal ℝ a) * (1 - bitVal ℝ b) := by
      intro a b
      cases a <;> cases b <;> norm_num
    have heq : (fun w : BitString (2 * (paramN ℓ) ^ 2 + descLen ℓ) ↦
        1 - bitVal ℝ (nonMatchingWitness (paramN ℓ) (fstBits w) u v)) =
        1 - (1 - fun w : BitString (2 * (paramN ℓ) ^ 2 + descLen ℓ) ↦
              bitVal ℝ (w (matCoord ℓ u v false))) *
            (1 - fun w : BitString (2 * (paramN ℓ) ^ 2 + descLen ℓ) ↦
              bitVal ℝ (w (matCoord ℓ v v true))) := by
      funext w
      simpa only [nonMatchingWitness_eq, matrixBit_apply, matCoord, fstBits_apply, Pi.sub_apply,
        Pi.one_apply, Pi.mul_apply] using hbool (w (matCoord ℓ u v false)) (w (matCoord ℓ v v true))
    rw [heq]
    have hb1 : (fun w : BitString (2 * (paramN ℓ) ^ 2 + descLen ℓ) ↦
        bitVal ℝ (w (matCoord ℓ u v false))) ∈
        lowDegree ℝ (Fin (2 * (paramN ℓ) ^ 2 + descLen ℓ)) 1 :=
      bitVal_mem_lowDegree (matCoord ℓ u v false)
    have hb2 : (fun w : BitString (2 * (paramN ℓ) ^ 2 + descLen ℓ) ↦
        bitVal ℝ (w (matCoord ℓ v v true))) ∈
        lowDegree ℝ (Fin (2 * (paramN ℓ) ^ 2 + descLen ℓ)) 1 :=
      bitVal_mem_lowDegree (matCoord ℓ v v true)
    have h12 := mul_mem_lowDegree (one_sub_mem_lowDegree hb1) (one_sub_mem_lowDegree hb2)
    exact one_sub_mem_lowDegree h12
  -- Step 4: Sum over distinct pairs `u ≠ v`.
  have hW_eq : (fun w : BitString (2 * (paramN ℓ) ^ 2 + descLen ℓ) ↦
      (residualDeficiency ℓ r (decodeZeroDesc ℓ (sndBits w)).2 (fstBits w) : ℝ)) =
      ∑ p ∈ (Finset.univ : Finset (Fin (paramN ℓ) × Fin (paramN ℓ))).filter (fun p ↦ p.1 ≠ p.2),
        ((fun w ↦ bitVal ℝ (residualIndicator ℓ r (decodeZeroDesc ℓ (sndBits w)).2 p.1 p.2)) *
         (fun w ↦ 1 - bitVal ℝ (nonMatchingWitness (paramN ℓ) (fstBits w) p.1 p.2))) := by
    funext w
    simp only [residualDeficiency_eq_card, Finset.sum_apply, Pi.mul_apply, Finset.card_filter,
      Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hne : p.1 ≠ p.2
    · cases residualIndicator ℓ r (decodeZeroDesc ℓ (sndBits w)).2 p.1 p.2 <;>
        cases nonMatchingWitness (paramN ℓ) (fstBits w) p.1 p.2 <;> simp [hne]
    · simp [hne]
  rw [hW_eq]
  exact sum_mem_lowDegree _ fun p _ ↦ mul_mem_lowDegree (hE_deg p.1 p.2) (hZ_deg p.1 p.2)

/-- **Proposition 4.3 (`prop:Wbound`)**: For *every* Boolean input `x` and *every* row list `A`
(sorted or malformed), `W(A, x) ≤ L`. -/
theorem residualDeficiency_le_paramL {ℓ : ℕ}
    {r : Fin ℓ → Fin (paramN ℓ) → Fin (paramN ℓ) → Fin (paramN ℓ)}
    (hr : IsSparseAssoc ℓ r)
    (A : Fin (paramM ℓ) → Fin (paramN ℓ)) (x : BitString (2 * (paramN ℓ) ^ 2)) :
    residualDeficiency ℓ r A x ≤ paramL ℓ := by
  rw [residualDeficiency_eq_card]
  refine (Finset.card_le_card ?_).trans (card_survivingPairs_le_paramL hr A)
  intro p hp
  obtain ⟨_, hne, hE, _⟩ := Finset.mem_filter.1 hp
  exact Finset.mem_filter.2 ⟨Finset.mem_univ p, hne, hE⟩

/-! ### Proposition 4.4 (`prop:zerotest`): The `0`-verifier -/

/-- Local kill-column `(0, 0)` check at fixed row `i`: `x_{i, j} = (0, 0)`. -/
private noncomputable def killZeroCheck (ℓ : ℕ) (i : Fin (paramN ℓ))
    (w : BitString (2 * (paramN ℓ) ^ 2 + descLen ℓ)) : Bool :=
  !(matrixBit (paramN ℓ) (fstBits w) i (decodeZeroDesc ℓ (sndBits w)).1 false) &&
  !(matrixBit (paramN ℓ) (fstBits w) i (decodeZeroDesc ℓ (sndBits w)).1 true)

/-- Decision tree of depth `≤ ℓ + 2` computing `killZeroCheck ℓ i`. -/
private noncomputable def killZeroTree (ℓ : ℕ) (i : Fin (paramN ℓ)) :
    DecisionTree (Fin (2 * (paramN ℓ) ^ 2 + descLen ℓ)) Bool :=
  DecisionTree.graft
    ((List.finRange ℓ).map (killColCoord ℓ))
    (fun a ↦
      let j : Fin (paramN ℓ) := BitString.equivFin ℓ (fun b ↦ a (killColCoord ℓ b))
      DecisionTree.node (matCoord ℓ i j false)
        (DecisionTree.node (matCoord ℓ i j true)
          (DecisionTree.leaf true) (DecisionTree.leaf false))
        (DecisionTree.leaf false))
    (fun _ ↦ false)

private theorem killZeroTree_depth_le (ℓ : ℕ) (i : Fin (paramN ℓ)) :
    (killZeroTree ℓ i).depth ≤ ℓ + 2 := by
  have h := DecisionTree.depth_graft_le
    ((List.finRange ℓ).map (killColCoord ℓ))
    (fun a ↦
      let j : Fin (paramN ℓ) := BitString.equivFin ℓ (fun b ↦ a (killColCoord ℓ b))
      DecisionTree.node (matCoord ℓ i j false)
        (DecisionTree.node (matCoord ℓ i j true)
          (DecisionTree.leaf true) (DecisionTree.leaf false))
        (DecisionTree.leaf false))
    (fun _ ↦ false) (d := 2) (fun _ ↦ by simp)
  simpa [killZeroTree] using h

private theorem killZeroTree_computes (ℓ : ℕ) (i : Fin (paramN ℓ)) :
    (killZeroTree ℓ i).Computes (killZeroCheck ℓ i) := by
  intro w
  unfold killZeroTree
  rw [DecisionTree.eval_graft]
  have hj : BitString.equivFin ℓ (fun b ↦
      (if killColCoord ℓ b ∈ (List.finRange ℓ).map (killColCoord ℓ) then w (killColCoord ℓ b)
        else false)) = (decodeZeroDesc ℓ (sndBits w)).1 := by
    rw [decodeZeroDesc_fst_eq]
    congr 1
    funext b
    have hmem : killColCoord ℓ b ∈ (List.finRange ℓ).map (killColCoord ℓ) :=
      List.mem_map.2 ⟨b, List.mem_finRange b, rfl⟩
    simp [hmem]
  dsimp only
  rw [hj]
  simp only [DecisionTree.eval_node, DecisionTree.eval_leaf, killZeroCheck, matrixBit_apply,
    matCoord, fstBits_apply]
  cases w (Fin.castAdd (descLen ℓ) (matrixIndexEquiv (paramN ℓ)
      (i, (decodeZeroDesc ℓ (sndBits w)).1, false))) <;>
    cases w (Fin.castAdd (descLen ℓ) (matrixIndexEquiv (paramN ℓ)
      (i, (decodeZeroDesc ℓ (sndBits w)).1, true))) <;> rfl

/-- **Proposition 4.4 (`prop:zerotest`)**: The `0`-verifier `φ₀` has `1/3`-approximate degree at
most `certifierDegBound ℓ = O(√(n + L) · log³ n) = Õ(√n)`. -/
theorem approxDegree_witnessPred_false_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {r : Fin ℓ → Fin (paramN ℓ) → Fin (paramN ℓ) → Fin (paramN ℓ)}
    (hr : IsSparseAssoc ℓ r) :
    approxDegree (1 / 3) (packWitnessPred (witnessPred ℓ r false)) ≤ certifierDegBound ℓ := by
  let N := 2 * (paramN ℓ) ^ 2 + descLen ℓ
  -- Local check `κ_i = mem_A(i) ∨ killZeroCheck ℓ i`.
  let κ (i : Fin (paramN ℓ)) (w : BitString N) : Bool :=
    memList ℓ (decodeZeroDesc ℓ (sndBits w)).2 i || killZeroCheck ℓ i w
  have hκ_deg : ∀ i : Fin (paramN ℓ),
      (fun w : BitString N ↦ 1 - bitVal ℝ (κ i w)) ∈ lowDegree ℝ (Fin N) (countDegBound ℓ) := by
    intro i
    have hprod : (fun w : BitString N ↦ 1 - bitVal ℝ (κ i w)) =
        (1 - fun w ↦ bitVal ℝ (memList ℓ (decodeZeroDesc ℓ (sndBits w)).2 i)) *
        (1 - fun w ↦ bitVal ℝ (killZeroCheck ℓ i w)) := by
      funext w
      simp only [κ, Pi.sub_apply, Pi.one_apply, Pi.mul_apply]
      cases memList ℓ (decodeZeroDesc ℓ (sndBits w)).2 i <;>
        cases killZeroCheck ℓ i w <;> norm_num
    rw [hprod]
    have h1 : (fun w : BitString N ↦ bitVal ℝ (memList ℓ (decodeZeroDesc ℓ (sndBits w)).2 i)) ∈
        lowDegree ℝ (Fin N) ((ℓ + 1) * ℓ) := by
      have heq : (fun w : BitString N ↦
          bitVal ℝ (memList ℓ (decodeZeroDesc ℓ (sndBits w)).2 i)) =
          fun w ↦ bitVal ℝ
            (memList ℓ (decodeRowList (paramM ℓ) ℓ fun p ↦ w (rowListCoord ℓ p)) i) :=
        funext fun w ↦ by rw [decodeZeroDesc_snd_eq]
      rw [heq]
      exact lowDegree_comp_reindex (rowListCoord ℓ) (memList_mem_lowDegree (paramM ℓ) ℓ i)
    have h2 : (fun w : BitString N ↦ bitVal ℝ (killZeroCheck ℓ i w)) ∈
        lowDegree ℝ (Fin N) (ℓ + 2) := by
      have heq : (fun w : BitString N ↦ bitVal ℝ (killZeroCheck ℓ i w)) =
          fun w ↦ bitVal ℝ ((killZeroTree ℓ i).eval w) :=
        funext fun w ↦ congrArg (bitVal ℝ) (killZeroTree_computes ℓ i w).symm
      rw [heq]
      exact lowDegree_mono (killZeroTree_depth_le ℓ i)
        (DecisionTree.comp_eval_mem_lowDegree (bitVal ℝ) (killZeroTree ℓ i))
    have hdeg_le : (ℓ + 1) * ℓ + (ℓ + 2) ≤ countDegBound ℓ := by
      unfold countDegBound
      have h1 : ℓ + 2 ≤ (ℓ + 1) * ((ℓ + 1) * ℓ) + 2 := by
        have hle : ℓ ≤ (ℓ + 1) * ℓ := Nat.le_mul_of_pos_left ℓ (by omega)
        have hle2 : (ℓ + 1) * ℓ ≤ (ℓ + 1) * ((ℓ + 1) * ℓ) :=
          Nat.le_mul_of_pos_left _ (by omega)
        omega
      have hexp : (ℓ + 2) * ((ℓ + 1) * ℓ) + 2 = (ℓ + 1) * ℓ + ((ℓ + 1) * ((ℓ + 1) * ℓ) + 2) := by
        ring
      omega
    exact lowDegree_mono hdeg_le
      (mul_mem_lowDegree (one_sub_mem_lowDegree h1) (one_sub_mem_lowDegree h2))
  -- Total deficiency `T(j, A, x) = ∑_i (1 - κ_i) + W(A, x)`.
  let T : BitString N → ℝ := fun w ↦
    (∑ i : Fin (paramN ℓ), (1 - bitVal ℝ (κ i w))) +
      (residualDeficiency ℓ r (decodeZeroDesc ℓ (sndBits w)).2 (fstBits w) : ℝ)
  have hT_deg : T ∈ lowDegree ℝ (Fin N) (countDegBound ℓ) := by
    have hTeq : T = (∑ i : Fin (paramN ℓ), fun w ↦ 1 - bitVal ℝ (κ i w)) +
        fun w ↦ (residualDeficiency ℓ r (decodeZeroDesc ℓ (sndBits w)).2 (fstBits w) : ℝ) := by
      funext w
      simp [T, Finset.sum_apply]
    rw [hTeq]
    exact Submodule.add_mem _ (sum_mem_lowDegree _ fun i _ ↦ hκ_deg i)
      (residualDeficiency_mem_lowDegree ℓ r)
  have hT_range : ∀ w : BitString N, ∃ k : ℕ, k ≤ paramN ℓ + paramL ℓ ∧ T w = (k : ℝ) := by
    intro w
    let k1 : ℕ := #(Finset.univ.filter fun i : Fin (paramN ℓ) ↦ κ i w = false)
    let k2 : ℕ := residualDeficiency ℓ r (decodeZeroDesc ℓ (sndBits w)).2 (fstBits w)
    refine ⟨k1 + k2, Nat.add_le_add
      ((Finset.card_le_univ _).trans_eq (Fintype.card_fin (paramN ℓ)))
      (residualDeficiency_le_paramL hr _ _), ?_⟩
    dsimp only [T]
    rw [Nat.cast_add]
    congr 1
    simp only [k1, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases κ i w <;> simp
  have hpred : packWitnessPred (witnessPred ℓ r false) = fun w ↦ decide (T w = 0) := by
    funext w
    rw [Bool.eq_iff_iff, decide_eq_true_iff, packWitnessPred_apply, witnessPred_false,
      isValidZeroDesc_eq_true_iff, killColCond_iff]
    have hsum_nonneg : 0 ≤ ∑ i : Fin (paramN ℓ), (1 - bitVal ℝ (κ i w)) :=
      Finset.sum_nonneg fun i _ ↦ by cases κ i w <;> simp
    have hW_nonneg : (0 : ℝ) ≤
        (residualDeficiency ℓ r (decodeZeroDesc ℓ (sndBits w)).2 (fstBits w) : ℝ) :=
      Nat.cast_nonneg _
    have hT0 : T w = 0 ↔
        (∑ i : Fin (paramN ℓ), (1 - bitVal ℝ (κ i w))) = 0 ∧
        residualDeficiency ℓ r (decodeZeroDesc ℓ (sndBits w)).2 (fstBits w) = 0 := by
      constructor
      · intro h
        have h1 : (∑ i : Fin (paramN ℓ), (1 - bitVal ℝ (κ i w))) = 0 := by linarith
        have h2 :
            (residualDeficiency ℓ r (decodeZeroDesc ℓ (sndBits w)).2 (fstBits w) : ℝ) = 0 := by
          linarith
        exact ⟨h1, Nat.cast_eq_zero.1 h2⟩
      · rintro ⟨h1, h2⟩
        dsimp only [T]
        rw [h1, h2]
        norm_num
    rw [hT0]
    refine and_congr ?_ Iff.rfl
    constructor
    · intro hK
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hκi : κ i w = true := by
        rcases hK i with hm | h00
        · simp [κ, hm]
        · rw [matrixEntry_eq] at h00
          have h0 : matrixBit (paramN ℓ) (fstBits w) i
              (decodeZeroDesc ℓ (sndBits w)).1 false = false := (Prod.mk.inj h00).1
          have h1 : matrixBit (paramN ℓ) (fstBits w) i
              (decodeZeroDesc ℓ (sndBits w)).1 true = false := (Prod.mk.inj h00).2
          simp [κ, killZeroCheck, h0, h1]
      simp [hκi]
    · intro hsum i
      have hi0 : 1 - bitVal ℝ (κ i w) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by cases κ j w <;> simp).1 hsum i
          (Finset.mem_univ i)
      have hκi : κ i w = true := by
        cases hval : κ i w
        · simp [hval] at hi0
        · rfl
      simp only [κ, Bool.or_eq_true] at hκi
      rcases hκi with hm | hz
      · exact Or.inl hm
      · right
        simp only [killZeroCheck, Bool.and_eq_true, Bool.not_eq_true'] at hz
        rw [matrixEntry_eq]
        exact Prod.ext hz.1 hz.2
  rw [hpred]
  exact approxDegree_eq_zero_of_lowDegree_count hT_deg hT_range

/-! ### Lemma 4.1 (`lem:certifier`): The `1`-verifier -/

/-- Second row-name coordinate inside the packed `(x, y)` bit string (entry `0` of `A`). -/
private noncomputable def oneDescSndCoord {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (b : Fin ℓ) :
    Fin (2 * (paramN ℓ) ^ 2 + descLen ℓ) :=
  rowListCoord ℓ (finProdFinEquiv (⟨0, one_le_paramM hℓ⟩, b))

/-- Query all `2 ℓ` bits encoding `(i₁, i₂) = decodeOneDesc ℓ (sndBits w)` and continue with
`k (i₁, i₂)`. -/
private noncomputable def queryOneDescTree {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (k : Fin (paramN ℓ) × Fin (paramN ℓ) →
      DecisionTree (Fin (2 * (paramN ℓ) ^ 2 + descLen ℓ)) Bool) :
    DecisionTree (Fin (2 * (paramN ℓ) ^ 2 + descLen ℓ)) Bool :=
  DecisionTree.graft
    ((List.finRange ℓ).map (killColCoord ℓ) ++ (List.finRange ℓ).map (oneDescSndCoord hℓ))
    (fun a ↦
      k (BitString.equivFin ℓ (fun b ↦ a (killColCoord ℓ b)),
         BitString.equivFin ℓ (fun b ↦ a (oneDescSndCoord hℓ b))))
    (fun _ ↦ false)

private theorem queryOneDescTree_depth_le {ℓ d : ℕ} (hℓ : 1 ≤ ℓ)
    (k : Fin (paramN ℓ) × Fin (paramN ℓ) →
      DecisionTree (Fin (2 * (paramN ℓ) ^ 2 + descLen ℓ)) Bool)
    (hk : ∀ p, (k p).depth ≤ d) :
    (queryOneDescTree hℓ k).depth ≤ 2 * ℓ + d := by
  have h := DecisionTree.depth_graft_le
    ((List.finRange ℓ).map (killColCoord ℓ) ++ (List.finRange ℓ).map (oneDescSndCoord hℓ))
    (fun a ↦
      k (BitString.equivFin ℓ (fun b ↦ a (killColCoord ℓ b)),
         BitString.equivFin ℓ (fun b ↦ a (oneDescSndCoord hℓ b))))
    (fun _ ↦ false) (d := d) (fun _ ↦ hk _)
  have hlen : ((List.finRange ℓ).map (killColCoord ℓ) ++
      (List.finRange ℓ).map (oneDescSndCoord hℓ)).length = 2 * ℓ := by
    simp
    ring
  simpa [queryOneDescTree, hlen] using h

private theorem queryOneDescTree_eval {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (k : Fin (paramN ℓ) × Fin (paramN ℓ) →
      DecisionTree (Fin (2 * (paramN ℓ) ^ 2 + descLen ℓ)) Bool)
    (w : BitString (2 * (paramN ℓ) ^ 2 + descLen ℓ)) :
    (queryOneDescTree hℓ k).eval w = (k (decodeOneDesc ℓ (sndBits w))).eval w := by
  unfold queryOneDescTree
  rw [DecisionTree.eval_graft]
  congr 2
  refine Prod.ext ?_ ?_
  · rw [decodeOneDesc_fst, decodeZeroDesc_fst_eq]
    dsimp only
    congr 1
    funext b
    have hmem : killColCoord ℓ b ∈
        (List.finRange ℓ).map (killColCoord ℓ) ++ (List.finRange ℓ).map (oneDescSndCoord hℓ) :=
      List.mem_append_left _ (List.mem_map.2 ⟨b, List.mem_finRange b, rfl⟩)
    simp [hmem]
  · rw [decodeOneDesc_snd hℓ, decodeZeroDesc_snd_eq, decodeRowList_apply]
    dsimp only
    congr 1
    funext b
    simp [oneDescSndCoord]

/-- Decision tree of depth `≤ 4` checking `entriesMatch (entry x i₁ j) (entry x i₂ j)`. -/
private noncomputable def matchAtColTree (ℓ : ℕ) (i₁ i₂ j : Fin (paramN ℓ)) :
    DecisionTree (Fin (2 * (paramN ℓ) ^ 2 + descLen ℓ)) Bool :=
  DecisionTree.node (matCoord ℓ i₁ j false)
    (DecisionTree.node (matCoord ℓ i₁ j true)
      (DecisionTree.leaf false)
      (DecisionTree.node (matCoord ℓ i₂ j true)
        (DecisionTree.leaf false) (DecisionTree.leaf true)))
    (DecisionTree.node (matCoord ℓ i₂ j false)
      (DecisionTree.node (matCoord ℓ i₁ j true)
        (DecisionTree.leaf false)
        (DecisionTree.node (matCoord ℓ i₂ j true)
          (DecisionTree.leaf false) (DecisionTree.leaf true)))
      (DecisionTree.leaf true))

private theorem matchAtColTree_depth_le (ℓ : ℕ) (i₁ i₂ j : Fin (paramN ℓ)) :
    (matchAtColTree ℓ i₁ i₂ j).depth ≤ 4 := by
  simp [matchAtColTree]

private theorem matchAtColTree_eval (ℓ : ℕ) (i₁ i₂ j : Fin (paramN ℓ))
    (w : BitString (2 * (paramN ℓ) ^ 2 + descLen ℓ)) :
    (matchAtColTree ℓ i₁ i₂ j).eval w =
      entriesMatch (matrixEntry (paramN ℓ) (fstBits w) i₁ j)
        (matrixEntry (paramN ℓ) (fstBits w) i₂ j) := by
  simp only [matchAtColTree, DecisionTree.eval_node, DecisionTree.eval_leaf, entriesMatch_eq,
    matrixEntry_eq, matrixBit_apply, matCoord, fstBits_apply]
  cases w (Fin.castAdd (descLen ℓ) (matrixIndexEquiv (paramN ℓ) (i₁, j, false))) <;>
    cases w (Fin.castAdd (descLen ℓ) (matrixIndexEquiv (paramN ℓ) (i₁, j, true))) <;>
    cases w (Fin.castAdd (descLen ℓ) (matrixIndexEquiv (paramN ℓ) (i₂, j, false))) <;>
    cases w (Fin.castAdd (descLen ℓ) (matrixIndexEquiv (paramN ℓ) (i₂, j, true))) <;> rfl

/-- Decision tree of depth `≤ 2` checking `matrixEntry x u j ≠ (false, false)`. -/
private noncomputable def nonZeroEntryTree (ℓ : ℕ) (u j : Fin (paramN ℓ)) :
    DecisionTree (Fin (2 * (paramN ℓ) ^ 2 + descLen ℓ)) Bool :=
  DecisionTree.node (matCoord ℓ u j false)
    (DecisionTree.node (matCoord ℓ u j true)
      (DecisionTree.leaf false) (DecisionTree.leaf true))
    (DecisionTree.leaf true)

private theorem nonZeroEntryTree_depth_le (ℓ : ℕ) (u j : Fin (paramN ℓ)) :
    (nonZeroEntryTree ℓ u j).depth ≤ 2 := by
  simp [nonZeroEntryTree]

private theorem nonZeroEntryTree_eval (ℓ : ℕ) (u j : Fin (paramN ℓ))
    (w : BitString (2 * (paramN ℓ) ^ 2 + descLen ℓ)) :
    (nonZeroEntryTree ℓ u j).eval w =
      decide (matrixEntry (paramN ℓ) (fstBits w) u j ≠ (false, false)) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [nonZeroEntryTree, DecisionTree.eval_node, DecisionTree.eval_leaf, matrixEntry_eq,
    matrixBit_apply, matCoord, fstBits_apply]
  by_cases h1 : w (Fin.castAdd (descLen ℓ) (matrixIndexEquiv (paramN ℓ) (u, j, false))) = true <;>
    by_cases h2 : w (Fin.castAdd (descLen ℓ) (matrixIndexEquiv (paramN ℓ) (u, j, true))) = true <;>
    simp [h1, h2]

/-- **Lemma 4.1 (`lem:certifier`)**, `1`-verifier:
`adeg(φ₁) ≤ (⌊√(2(1 + n + L))⌋ + 1) * (2ℓ + 4) = O(√(n log n) · log n) = Õ(√n)`. -/
theorem approxDegree_witnessPred_true_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (r : Fin ℓ → Fin (paramN ℓ) → Fin (paramN ℓ) → Fin (paramN ℓ)) :
    approxDegree (1 / 3) (packWitnessPred (witnessPred ℓ r true)) ≤
      (Nat.sqrt (2 * (1 + paramN ℓ + paramL ℓ)) + 1) * (2 * ℓ + 4) := by
  let N := 2 * (paramN ℓ) ^ 2 + descLen ℓ
  let unitFin1 : Unit ≃ Fin 1 :=
    ⟨fun _ ↦ 0, fun _ ↦ (), fun _ ↦ rfl, fun x ↦ Fin.ext (Nat.lt_one_iff.1 x.2).symm⟩
  let idxEquiv : (Unit ⊕ Fin (paramN ℓ) ⊕ (Fin ℓ × Fin (paramN ℓ))) ≃
      Fin (1 + paramN ℓ + paramL ℓ) :=
    (Equiv.sumCongr unitFin1
      (Equiv.sumCongr (Equiv.refl (Fin (paramN ℓ))) finProdFinEquiv)).trans
      ((Equiv.sumAssoc _ _ _).symm.trans
        ((Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv))
  let checkTree (idx : Fin (1 + paramN ℓ + paramL ℓ)) : DecisionTree (Fin N) Bool :=
    match idxEquiv.symm idx with
    | Sum.inl () =>
        queryOneDescTree hℓ fun p ↦ DecisionTree.leaf (decide (p.1 ≠ p.2))
    | Sum.inr (Sum.inl j) =>
        queryOneDescTree hℓ fun p ↦ matchAtColTree ℓ p.1 p.2 j
    | Sum.inr (Sum.inr (k, j)) =>
        queryOneDescTree hℓ fun p ↦ nonZeroEntryTree ℓ (r k p.1 p.2) j
  let checks : Fin (1 + paramN ℓ + paramL ℓ) → BooleanFunction N :=
    fun idx w ↦ (checkTree idx).eval w
  have hcheck_deg : ∀ idx, (fun w ↦ bitVal ℝ (checks idx w)) ∈ lowDegree ℝ (Fin N) (2 * ℓ + 4) := by
    intro idx
    have hdepth : (checkTree idx).depth ≤ 2 * ℓ + 4 := by
      dsimp only [checkTree]
      cases idxEquiv.symm idx with
      | inl u =>
        exact (queryOneDescTree_depth_le hℓ _ (d := 0) fun _ ↦ le_rfl).trans (by omega)
      | inr s =>
        cases s with
        | inl j =>
          exact queryOneDescTree_depth_le hℓ _ (d := 4) fun p ↦ matchAtColTree_depth_le ℓ p.1 p.2 j
        | inr kj =>
          exact (queryOneDescTree_depth_le hℓ _ (d := 2) fun p ↦
            nonZeroEntryTree_depth_le ℓ (r kj.1 p.1 p.2) kj.2).trans (by omega)
    exact lowDegree_mono hdepth (DecisionTree.comp_eval_mem_lowDegree (bitVal ℝ) (checkTree idx))
  have hpred : packWitnessPred (witnessPred ℓ r true) =
      fun w ↦ decide (∀ idx : Fin (1 + paramN ℓ + paramL ℓ), checks idx w = true) := by
    funext w
    rw [Bool.eq_iff_iff, decide_eq_true_iff, packWitnessPred_apply, witnessPred_true,
      isCleanMatchingPair_eq_true_iff]
    constructor
    · rintro ⟨hne, hmatch, hassoc⟩ idx
      dsimp only [checks, checkTree]
      cases idxEquiv.symm idx with
      | inl u =>
        rw [queryOneDescTree_eval]
        simp [hne]
      | inr s =>
        cases s with
        | inl j =>
          rw [queryOneDescTree_eval, matchAtColTree_eval]
          exact hmatch j
        | inr kj =>
          rw [queryOneDescTree_eval, nonZeroEntryTree_eval, decide_eq_true_eq]
          exact (isBadRow_eq_false_iff.1 (hassoc kj.1)) kj.2
    · intro hall
      refine ⟨?_, ?_, ?_⟩
      · have h := hall (idxEquiv (Sum.inl ()))
        dsimp only [checks, checkTree] at h
        rw [Equiv.symm_apply_apply, queryOneDescTree_eval] at h
        exact of_decide_eq_true h
      · intro j
        have h := hall (idxEquiv (Sum.inr (Sum.inl j)))
        dsimp only [checks, checkTree] at h
        rw [Equiv.symm_apply_apply, queryOneDescTree_eval, matchAtColTree_eval] at h
        exact h
      · intro k
        refine isBadRow_eq_false_iff.2 fun j ↦ ?_
        have h := hall (idxEquiv (Sum.inr (Sum.inr (k, j))))
        dsimp only [checks, checkTree] at h
        rw [Equiv.symm_apply_apply, queryOneDescTree_eval, nonZeroEntryTree_eval,
          decide_eq_true_eq] at h
        exact h
  rw [hpred]
  exact approxDegree_and_exact hcheck_deg

/-- **Lemma 4.1 (`lem:certifier`)**: For `ℓ ≥ 5` and sparse `r`, both witness predicates `φ₀` and
`φ₁` have `1/3`-approximate degree at most `certifierDegBound ℓ = Õ(√n)`. -/
theorem witnessPred_approxDegree_le {ℓ : ℕ} (hℓ : 5 ≤ ℓ)
    {r : Fin ℓ → Fin (paramN ℓ) → Fin (paramN ℓ) → Fin (paramN ℓ)}
    (hr : IsSparseAssoc ℓ r) (b : Bool) :
    approxDegree (1 / 3) (packWitnessPred (witnessPred ℓ r b)) ≤ certifierDegBound ℓ := by
  cases b
  · exact approxDegree_witnessPred_false_le (by omega) hr
  · refine (approxDegree_witnessPred_true_le (by omega) r).trans ?_
    unfold certifierDegBound countDegBound
    set A := paramN ℓ + paramL ℓ
    have hsqrt : Nat.sqrt (2 * (1 + A)) ≤ Nat.sqrt (2 * A) + 1 := by
      by_contra hgt
      push Not at hgt
      have hge : (Nat.sqrt (2 * A) + 2) ^ 2 ≤ Nat.sqrt (2 * (1 + A)) ^ 2 :=
        Nat.pow_le_pow_left hgt 2
      have hle : Nat.sqrt (2 * (1 + A)) ^ 2 ≤ 2 * (1 + A) := by
        simpa [sq] using Nat.sqrt_le (2 * (1 + A))
      have h1 : 2 * A < (Nat.sqrt (2 * A) + 1) ^ 2 := by
        simpa [sq] using Nat.lt_succ_sqrt (2 * A)
      have hsq : (Nat.sqrt (2 * A) + 2) ^ 2 =
          (Nat.sqrt (2 * A) + 1) ^ 2 + 2 * (Nat.sqrt (2 * A) + 1) + 1 := by ring
      omega
    have hpoly : 2 * (2 * ℓ + 4) ≤ (ℓ + 2) * ((ℓ + 1) * ℓ) + 2 := by
      have h1 : 5 * ℓ ≤ (ℓ + 1) * ℓ := by nlinarith
      nlinarith
    have h1 : Nat.sqrt (2 * (1 + paramN ℓ + paramL ℓ)) + 1 ≤ 2 * (Nat.sqrt (2 * A) + 1) := by
      have heq : 1 + paramN ℓ + paramL ℓ = 1 + A := by omega
      rw [heq]
      omega
    calc (Nat.sqrt (2 * (1 + paramN ℓ + paramL ℓ)) + 1) * (2 * ℓ + 4)
        ≤ (2 * (Nat.sqrt (2 * A) + 1)) * (2 * ℓ + 4) := Nat.mul_le_mul_right _ h1
      _ = (Nat.sqrt (2 * A) + 1) * (2 * (2 * ℓ + 4)) := by ring
      _ ≤ (Nat.sqrt (2 * A) + 1) * ((ℓ + 2) * ((ℓ + 1) * ℓ) + 2) :=
          Nat.mul_le_mul_left _ hpoly

/-! ### Theorem 3.1 (`thm:base`): Base function theorem -/

/-- **Theorem 3.1 (`thm:base`)**: For every power of two `n = 2^ℓ` with `ℓ ≥ 5`, there exist a
partial function `f : {0, 1}^{2n²} → {0, 1, *}`, a `*`-input `z`, total witness predicates
`φ₀, φ₁` of common descriptor length `ℓ' = (1 + M) ℓ = Θ(n log n)`, and persistent coordinate
maps `I₀, I₁` of width `≤ 2n(ℓ + 2) = O(n log n)` satisfying all four properties of
Theorem 3.1. -/
theorem base_function_theorem (ℓ : ℕ) (hℓ : 5 ≤ ℓ) :
    ∃ (f : PartialBooleanFunction (2 * (paramN ℓ) ^ 2))
      (z : BitString (2 * (paramN ℓ) ^ 2))
      (φ : Bool → BitString (2 * (paramN ℓ) ^ 2) → BitString (descLen ℓ) → Bool)
      (I : Bool → BitString (descLen ℓ) → Finset (Fin (2 * (paramN ℓ) ^ 2))),
      f z = none ∧
      paramN ℓ ≤ partialCertificateComplexity f ∧
      partialCertificateComplexity f ≤ 2 * paramN ℓ * (ℓ + 2) ∧
      paramN ℓ * (paramN ℓ - 1) / 2 ≤ coCertificateComplexityAt f true z ∧
      paramN ℓ * paramM ℓ ≤ coCertificateComplexityAt f false z ∧
      (∀ x b, f x = some b ↔ ∃ y, φ b x y = true) ∧
      (∀ b y, #(I b y) ≤ 2 * paramN ℓ * (ℓ + 2)) ∧
      (∀ b x x' y, φ b x y = true → (∀ idx ∈ I b y, x' idx = x idx) → φ b x' y = true) ∧
      (∀ b, approxDegree (1 / 3) (packWitnessPred (φ b)) ≤ certifierDegBound ℓ) := by
  obtain ⟨r, hr⟩ := exists_surviving_pairs_maps (paramN ℓ) ℓ hℓ
  have hr' : IsSparseAssoc ℓ r := isSparseAssoc_iff.2 fun S hS ↦ hr S hS
  obtain ⟨hClo, hChi⟩ := basePartialFn_certificateComplexity_bounds (by omega) hr'
  exact ⟨basePartialFn ℓ r, diagonalInput (paramN ℓ), witnessPred ℓ r, persistentCoords ℓ r,
    diagonalInput_mem_star (by omega),
    hClo, hChi,
    diagonalInput_coCertOne_ge (by omega),
    diagonalInput_coCertZero_ge (by omega),
    basePartialFn_eq_some_iff (by omega),
    card_persistentCoords_le hr',
    witnessPred_persistent,
    witnessPred_approxDegree_le hℓ hr'⟩

end Papers.arxiv_2608_30351
