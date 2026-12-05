module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobin A. Driscoll, Yuxing Zhou, "Stable
   evaluation of derivatives for barycentric and continued fraction representations of rational
   functions", arXiv:2601.10667 (v2), https://arxiv.org/abs/2601.10667, DOI:
   https://doi.org/10.1007/s40687-026-00655-6. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.Finset.Interval
public import Papers.arxiv_2601_10667.BarycentricExpansion

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Higher-Order Barycentric Derivatives and Algorithm 1

Formalization of Section 2 higher-order derivatives and Algorithm 1 from Tobin A. Driscoll and
Yuxing Zhou, *Stable evaluation of derivatives for barycentric and continued fraction
representations of rational functions* (`arXiv:2601.10667v2`,
`main.tex`, compiled lines 133--175), covering nearest-node
selection and separation, the Leibniz quotient recurrence for `iteratedDeriv`, the shifted
numerator and denominator higher-derivative recurrences, the closed form for excluded-node pole
derivatives, the executable Algorithm 1 evaluator and its exact agreement with `iteratedDeriv`,
and a concrete 3-node witness.

## Main declarations

* **Nearest-node selection and nonvanishing**:
  `Papers.arxiv_2601_10667.closestNodeIdx`,
  `Papers.arxiv_2601_10667.norm_sub_closestNodeIdx_le`,
  `Papers.arxiv_2601_10667.closestNodeIdx_self`,
  `Papers.arxiv_2601_10667.ne_node_of_ne_closestNodeIdx`,
  `Papers.arxiv_2601_10667.baryShiftedDen_closest_ne_zero_of_forall_ne`,
  `Papers.arxiv_2601_10667.baryShiftedDen_closest_ne_zero_support`,
  `Papers.arxiv_2601_10667.baryShiftedDen_closest_ne_zero`.
* **Algorithm 1 computational evaluators**:
  `Papers.arxiv_2601_10667.baryPoleInvTerm`, `Papers.arxiv_2601_10667.baryAlgExclNum`,
  `Papers.arxiv_2601_10667.baryAlgExclDen`, `Papers.arxiv_2601_10667.baryAlgShiftedNum`,
  `Papers.arxiv_2601_10667.baryAlgShiftedDen`, `Papers.arxiv_2601_10667.baryDerivRec`,
  `Papers.arxiv_2601_10667.baryDerivAlg`, `Papers.arxiv_2601_10667.baryDerivAlgVec`.
* **Leibniz quotient recurrence, shifted derivatives, and Algorithm 1 correctness**:
  `Papers.arxiv_2601_10667.iteratedDeriv_eq_of_mul_eventuallyEq`,
  `Papers.arxiv_2601_10667.iteratedDeriv_baryEval_eq_leibniz`,
  `Papers.arxiv_2601_10667.iteratedDeriv_baryShiftedNum_eq`,
  `Papers.arxiv_2601_10667.iteratedDeriv_baryShiftedDen_eq`,
  `Papers.arxiv_2601_10667.iteratedDeriv_baryShiftedNum_self`,
  `Papers.arxiv_2601_10667.iteratedDeriv_baryShiftedDen_self`,
  `Papers.arxiv_2601_10667.iteratedDeriv_baryShiftedNum_eq_baryNum`,
  `Papers.arxiv_2601_10667.iteratedDeriv_baryShiftedDen_eq_baryDen`,
  `Papers.arxiv_2601_10667.iteratedDeriv_const_div_sub`,
  `Papers.arxiv_2601_10667.iteratedDeriv_const_div_sub_eq_factorial`,
  `Papers.arxiv_2601_10667.baryAlgExclNum_eq_iteratedDeriv`,
  `Papers.arxiv_2601_10667.baryAlgExclDen_eq_iteratedDeriv`,
  `Papers.arxiv_2601_10667.baryAlgShiftedNum_eq_iteratedDeriv`,
  `Papers.arxiv_2601_10667.baryAlgShiftedDen_eq_iteratedDeriv`,
  `Papers.arxiv_2601_10667.baryDerivRec_eq_iteratedDeriv`,
  `Papers.arxiv_2601_10667.baryDerivAlg_eq_iteratedDeriv`,
  `Papers.arxiv_2601_10667.baryDerivAlgVec_eq_iteratedDeriv`,
  `Papers.arxiv_2601_10667.baryDerivAlg_eq_iteratedDeriv_of_forall_ne`,
  `Papers.arxiv_2601_10667.baryDerivAlg_eq_iteratedDeriv_support`.
* **Algorithm 1 three-node witness**:
  `Papers.arxiv_2601_10667.bary_higher_deriv_three_node_witness`.

## Source correspondence

In `main.tex` (, compiled lines 133--175):

*  (lines 133--137):
  `Papers.arxiv_2601_10667.iteratedDeriv_eq_of_mul_eventuallyEq`,
  `Papers.arxiv_2601_10667.iteratedDeriv_baryEval_eq_leibniz`.
*  (lines 138--142):
  `Papers.arxiv_2601_10667.iteratedDeriv_baryShiftedNum_eq`,
  `Papers.arxiv_2601_10667.iteratedDeriv_baryShiftedDen_eq`,
  `Papers.arxiv_2601_10667.iteratedDeriv_baryShiftedNum_self`,
  `Papers.arxiv_2601_10667.iteratedDeriv_baryShiftedDen_self`,
  `Papers.arxiv_2601_10667.iteratedDeriv_baryShiftedNum_eq_baryNum`,
  `Papers.arxiv_2601_10667.iteratedDeriv_baryShiftedDen_eq_baryDen`.
*  (lines 145--175; v2 lines 164--165 fixed the v1 `w_k` initialization
  typo to `w_j f_j` and `w_j`):
  `Papers.arxiv_2601_10667.closestNodeIdx`,
  `Papers.arxiv_2601_10667.ne_node_of_ne_closestNodeIdx`,
  `Papers.arxiv_2601_10667.baryShiftedDen_closest_ne_zero`,
  `Papers.arxiv_2601_10667.baryPoleInvTerm`, `Papers.arxiv_2601_10667.baryAlgExclNum`,
  `Papers.arxiv_2601_10667.baryAlgExclDen`, `Papers.arxiv_2601_10667.baryAlgShiftedNum`,
  `Papers.arxiv_2601_10667.baryAlgShiftedDen`, `Papers.arxiv_2601_10667.baryDerivRec`,
  `Papers.arxiv_2601_10667.baryDerivAlg`, `Papers.arxiv_2601_10667.baryDerivAlgVec`,
  `Papers.arxiv_2601_10667.baryDerivAlg_eq_iteratedDeriv`,
  `Papers.arxiv_2601_10667.baryDerivAlgVec_eq_iteratedDeriv`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2601_10667

open Filter Set Topology

/-! ### Nearest-Node Index Selection and Separation -/

section ClosestNode

variable {𝕜 : Type*} [NormedField 𝕜]

/-- Index `j : Fin (m + 1)` minimizing `‖ζ - z k‖` over all nodes `z k`. -/
noncomputable def closestNodeIdx {m : ℕ} (z : Fin (m + 1) → 𝕜) (ζ : 𝕜) : Fin (m + 1) :=
  (Finset.univ.exists_min_image (fun k ↦ ‖ζ - z k‖) Finset.univ_nonempty).choose

/-- Definitional formula for `Papers.arxiv_2601_10667.closestNodeIdx`. -/
theorem closestNodeIdx_def {m : ℕ} (z : Fin (m + 1) → 𝕜) (ζ : 𝕜) :
    closestNodeIdx z ζ =
      (Finset.univ.exists_min_image (fun k ↦ ‖ζ - z k‖) Finset.univ_nonempty).choose := by rfl

@[simp] theorem closestNodeIdx_fin_one (z : Fin 1 → 𝕜) (ζ : 𝕜) :
    closestNodeIdx z ζ = 0 := Fin.eq_zero _

/-- Minimality property of `Papers.arxiv_2601_10667.closestNodeIdx`:
`‖ζ - z (closestNodeIdx z ζ)‖` is at most `‖ζ - z k‖` for every node index `k`. -/
theorem norm_sub_closestNodeIdx_le {m : ℕ} (z : Fin (m + 1) → 𝕜) (ζ : 𝕜) (k : Fin (m + 1)) :
    ‖ζ - z (closestNodeIdx z ζ)‖ ≤ ‖ζ - z k‖ :=
  (Finset.univ.exists_min_image (fun k ↦ ‖ζ - z k‖) Finset.univ_nonempty).choose_spec.2
    k (Finset.mem_univ k)

/-- At a node `z i`, `closestNodeIdx` returns `i` whenever `z` is injective. -/
@[simp] theorem closestNodeIdx_self {m : ℕ} {z : Fin (m + 1) → 𝕜} (hz : Function.Injective z)
    (i : Fin (m + 1)) : closestNodeIdx z (z i) = i := by
  have hle := norm_sub_closestNodeIdx_le z (z i) i
  rw [sub_self, norm_zero] at hle
  have h0 : z i - z (closestNodeIdx z (z i)) = 0 :=
    norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  exact hz (sub_eq_zero.mp h0).symm

/-- Separation lemma: when `z` is injective, `ζ` cannot equal `z k` for any index `k` different
from `closestNodeIdx z ζ`, even if `ζ` coincides with a node. -/
theorem ne_node_of_ne_closestNodeIdx {m : ℕ} {z : Fin (m + 1) → 𝕜} (hz : Function.Injective z)
    (ζ : 𝕜) : ∀ k ≠ closestNodeIdx z ζ, ζ ≠ z k := by
  intro k hk hζ; subst hζ; exact hk (closestNodeIdx_self hz k).symm

/-- Off-node nonvanishing of `baryShiftedDen` at the nearest-node index `closestNodeIdx z ζ` when
`baryDen z w ζ ≠ 0`. -/
theorem baryShiftedDen_closest_ne_zero_of_forall_ne {m : ℕ} (z w : Fin (m + 1) → 𝕜) {ζ : 𝕜}
    (hζ : ∀ k, ζ ≠ z k) (hden : baryDen z w ζ ≠ 0) :
    baryShiftedDen z w (closestNodeIdx z ζ) ζ ≠ 0 := by
  rw [baryShiftedDen_eq_sub_mul z w (closestNodeIdx z ζ) (hζ (closestNodeIdx z ζ))]
  exact mul_ne_zero (sub_ne_zero.mpr (hζ (closestNodeIdx z ζ))) hden

/-- Nodal nonvanishing of `baryShiftedDen` at the nearest-node index when `ζ = z i`, `z` is
injective, and `w i ≠ 0`. -/
theorem baryShiftedDen_closest_ne_zero_support {m : ℕ} {z : Fin (m + 1) → 𝕜}
    (hz : Function.Injective z) (w : Fin (m + 1) → 𝕜) {i : Fin (m + 1)} (hw : w i ≠ 0) :
    baryShiftedDen z w (closestNodeIdx z (z i)) (z i) ≠ 0 := by
  rw [closestNodeIdx_self hz i, baryShiftedDen_self]; exact hw

/-- Unified nonvanishing of `baryShiftedDen z w (closestNodeIdx z ζ) ζ`, covering both off-node
points with `baryDen z w ζ ≠ 0` and nodes `ζ = z i` with `w i ≠ 0`. -/
theorem baryShiftedDen_closest_ne_zero {m : ℕ} {z : Fin (m + 1) → 𝕜}
    (hz : Function.Injective z) (w : Fin (m + 1) → 𝕜) {ζ : 𝕜}
    (h : ((∀ k, ζ ≠ z k) ∧ baryDen z w ζ ≠ 0) ∨ (∃ i, ζ = z i ∧ w i ≠ 0)) :
    baryShiftedDen z w (closestNodeIdx z ζ) ζ ≠ 0 := by
  rcases h with ⟨hζ, hden⟩ | ⟨i, rfl, hw⟩
  · exact baryShiftedDen_closest_ne_zero_of_forall_ne z w hζ hden
  · exact baryShiftedDen_closest_ne_zero_support hz w hw

end ClosestNode

/-! ### Computational Algorithm 1 Evaluators -/

section AlgorithmDefs

variable {𝕜 : Type*} [Field 𝕜]

/-- Reciprocal-power derivative term `d^m / dζ^m (1 / (ζ - z_k))` as a function of
`δ = ζ - z_k`, computed by the recurrence `term 0 = 1 / δ` and
`term (m + 1) = -(m + 1) * term m / δ`. -/
def baryPoleInvTerm (δ : 𝕜) : ℕ → 𝕜
  | 0 => 1 / δ
  | m + 1 => -((m + 1 : ℕ) : 𝕜) * baryPoleInvTerm δ m / δ

/-- Definitional formula for `Papers.arxiv_2601_10667.baryPoleInvTerm`. -/
theorem baryPoleInvTerm_def (δ : 𝕜) (m : ℕ) :
    baryPoleInvTerm δ m =
      match m with
      | 0 => 1 / δ
      | m' + 1 => -((m' + 1 : ℕ) : 𝕜) * baryPoleInvTerm δ m' / δ := by
  cases m <;> rfl

@[simp] theorem baryPoleInvTerm_zero (δ : 𝕜) : baryPoleInvTerm δ 0 = 1 / δ := by rfl

@[simp] theorem baryPoleInvTerm_succ (δ : 𝕜) (m : ℕ) :
    baryPoleInvTerm δ (m + 1) = -((m + 1 : ℕ) : 𝕜) * baryPoleInvTerm δ m / δ := by rfl

/-- Totalized vanishing of `Papers.arxiv_2601_10667.baryPoleInvTerm` at `δ = 0` for every order
`m`. -/
theorem baryPoleInvTerm_zero_arg (m : ℕ) : baryPoleInvTerm (0 : 𝕜) m = 0 := by
  cases m <;> simp

/-- Closed-form expression `(-1)^m * m! / δ^(m + 1)` for
`Papers.arxiv_2601_10667.baryPoleInvTerm`. -/
theorem baryPoleInvTerm_eq_factorial_div (δ : 𝕜) (m : ℕ) :
    baryPoleInvTerm δ m = (-1) ^ m * (m.factorial : 𝕜) / δ ^ (m + 1) := by
  by_cases hδ : δ = 0
  · subst hδ; cases m <;> simp [baryPoleInvTerm_zero_arg]
  · induction m with
    | zero => simp
    | succ m ih =>
      rw [baryPoleInvTerm_succ, ih, Nat.factorial_succ, Nat.cast_mul, pow_succ, pow_succ]
      field_simp [hδ]; ring

/-- Recurrence-based accumulation of the `m`-th derivative of the excluded-node numerator
`N_j^(m)` at `ζ`. -/
def baryAlgExclNum {n : ℕ} (z f w : Fin (n + 1) → 𝕜) (j : Fin (n + 1)) (ζ : 𝕜)
    (m : ℕ) : 𝕜 :=
  ∑ k ∈ Finset.univ.erase j, f k * (w k * baryPoleInvTerm (ζ - z k) m)

/-- Definitional formula for `Papers.arxiv_2601_10667.baryAlgExclNum`. -/
theorem baryAlgExclNum_def {n : ℕ} (z f w : Fin (n + 1) → 𝕜) (j : Fin (n + 1)) (ζ : 𝕜)
    (m : ℕ) :
    baryAlgExclNum z f w j ζ m =
      ∑ k ∈ Finset.univ.erase j, f k * (w k * baryPoleInvTerm (ζ - z k) m) := by rfl

@[simp] theorem baryAlgExclNum_zero {n : ℕ} (z f w : Fin (n + 1) → 𝕜) (j : Fin (n + 1))
    (ζ : 𝕜) : baryAlgExclNum z f w j ζ 0 = baryExclNum z f w j ζ := by
  rw [baryAlgExclNum_def, baryExclNum_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [baryPoleInvTerm_zero]; ring

@[simp] theorem baryAlgExclNum_fin_one (z f w : Fin 1 → 𝕜) (j : Fin 1) (ζ : 𝕜) (m : ℕ) :
    baryAlgExclNum z f w j ζ m = 0 := by
  have hj : j = 0 := Fin.eq_zero j; subst hj; simp [baryAlgExclNum_def]

@[simp] theorem baryAlgExclNum_zero_weights {n : ℕ} (z f : Fin (n + 1) → 𝕜) (j : Fin (n + 1))
    (ζ : 𝕜) (m : ℕ) : baryAlgExclNum z f 0 j ζ m = 0 := by simp [baryAlgExclNum_def]

@[simp] theorem baryAlgExclNum_zero_values {n : ℕ} (z w : Fin (n + 1) → 𝕜) (j : Fin (n + 1))
    (ζ : 𝕜) (m : ℕ) : baryAlgExclNum z 0 w j ζ m = 0 := by simp [baryAlgExclNum_def]

/-- Recurrence-based accumulation of the `m`-th derivative of the excluded-node denominator
`D_j^(m)` at `ζ`. -/
def baryAlgExclDen {n : ℕ} (z w : Fin (n + 1) → 𝕜) (j : Fin (n + 1)) (ζ : 𝕜) (m : ℕ) : 𝕜 :=
  ∑ k ∈ Finset.univ.erase j, w k * baryPoleInvTerm (ζ - z k) m

/-- Definitional formula for `Papers.arxiv_2601_10667.baryAlgExclDen`. -/
theorem baryAlgExclDen_def {n : ℕ} (z w : Fin (n + 1) → 𝕜) (j : Fin (n + 1)) (ζ : 𝕜)
    (m : ℕ) : baryAlgExclDen z w j ζ m =
      ∑ k ∈ Finset.univ.erase j, w k * baryPoleInvTerm (ζ - z k) m := by rfl

@[simp] theorem baryAlgExclDen_zero {n : ℕ} (z w : Fin (n + 1) → 𝕜) (j : Fin (n + 1))
    (ζ : 𝕜) : baryAlgExclDen z w j ζ 0 = baryExclDen z w j ζ := by
  rw [baryAlgExclDen_def, baryExclDen_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [baryPoleInvTerm_zero]; ring

@[simp] theorem baryAlgExclDen_fin_one (z w : Fin 1 → 𝕜) (j : Fin 1) (ζ : 𝕜) (m : ℕ) :
    baryAlgExclDen z w j ζ m = 0 := by
  have hj : j = 0 := Fin.eq_zero j; subst hj; simp [baryAlgExclDen_def]

@[simp] theorem baryAlgExclDen_zero_weights {n : ℕ} (z : Fin (n + 1) → 𝕜) (j : Fin (n + 1))
    (ζ : 𝕜) (m : ℕ) : baryAlgExclDen z 0 j ζ m = 0 := by simp [baryAlgExclDen_def]

/-- Shifted numerator derivative `Ñ_j^(m)` computed from excluded-node sums using pivot index `j`:
`w j * f j + (ζ - z j) * N_j^(0)` at `m = 0` and
`(m + 1) * N_j^(m) + (ζ - z j) * N_j^(m + 1)` at order `m + 1`. -/
def baryAlgShiftedNum {n : ℕ} (z f w : Fin (n + 1) → 𝕜) (j : Fin (n + 1)) (ζ : 𝕜) : ℕ → 𝕜
  | 0 => w j * f j + (ζ - z j) * baryAlgExclNum z f w j ζ 0
  | m + 1 =>
    ((m + 1 : ℕ) : 𝕜) * baryAlgExclNum z f w j ζ m +
      (ζ - z j) * baryAlgExclNum z f w j ζ (m + 1)

/-- Definitional formula for `Papers.arxiv_2601_10667.baryAlgShiftedNum`. -/
theorem baryAlgShiftedNum_def {n : ℕ} (z f w : Fin (n + 1) → 𝕜) (j : Fin (n + 1)) (ζ : 𝕜)
    (m : ℕ) :
    baryAlgShiftedNum z f w j ζ m =
      match m with
      | 0 => w j * f j + (ζ - z j) * baryAlgExclNum z f w j ζ 0
      | m' + 1 =>
        ((m' + 1 : ℕ) : 𝕜) * baryAlgExclNum z f w j ζ m' +
          (ζ - z j) * baryAlgExclNum z f w j ζ (m' + 1) := by cases m <;> rfl

@[simp] theorem baryAlgShiftedNum_zero {n : ℕ} (z f w : Fin (n + 1) → 𝕜) (j : Fin (n + 1))
    (ζ : 𝕜) : baryAlgShiftedNum z f w j ζ 0 = baryShiftedNum z f w j ζ := by
  rw [baryAlgShiftedNum_def, baryShiftedNum_def, baryAlgExclNum_zero]

@[simp] theorem baryAlgShiftedNum_succ {n : ℕ} (z f w : Fin (n + 1) → 𝕜) (j : Fin (n + 1))
    (ζ : 𝕜) (m : ℕ) :
    baryAlgShiftedNum z f w j ζ (m + 1) =
      ((m + 1 : ℕ) : 𝕜) * baryAlgExclNum z f w j ζ m +
        (ζ - z j) * baryAlgExclNum z f w j ζ (m + 1) := by rfl

@[simp] theorem baryAlgShiftedNum_zero_weights {n : ℕ} (z f : Fin (n + 1) → 𝕜)
    (j : Fin (n + 1)) (ζ : 𝕜) (m : ℕ) :
    baryAlgShiftedNum z f 0 j ζ m = 0 := by cases m <;> simp

@[simp] theorem baryAlgShiftedNum_zero_values {n : ℕ} (z w : Fin (n + 1) → 𝕜)
    (j : Fin (n + 1)) (ζ : 𝕜) (m : ℕ) :
    baryAlgShiftedNum z 0 w j ζ m = 0 := by cases m <;> simp

/-- Nodal evaluation of `Papers.arxiv_2601_10667.baryAlgShiftedNum` at `ζ = z j` and order
`m + 1`. -/
theorem baryAlgShiftedNum_self_succ {n : ℕ} (z f w : Fin (n + 1) → 𝕜)
    (j : Fin (n + 1)) (m : ℕ) :
    baryAlgShiftedNum z f w j (z j) (m + 1) =
      ((m + 1 : ℕ) : 𝕜) * baryAlgExclNum z f w j (z j) m := by simp

/-- Shifted denominator derivative `D̃_j^(m)` computed from excluded-node sums using pivot index
`j`: `w j + (ζ - z j) * D_j^(0)` at `m = 0` and
`(m + 1) * D_j^(m) + (ζ - z j) * D_j^(m + 1)` at order `m + 1`. -/
def baryAlgShiftedDen {n : ℕ} (z w : Fin (n + 1) → 𝕜) (j : Fin (n + 1)) (ζ : 𝕜) : ℕ → 𝕜
  | 0 => w j + (ζ - z j) * baryAlgExclDen z w j ζ 0
  | m + 1 =>
    ((m + 1 : ℕ) : 𝕜) * baryAlgExclDen z w j ζ m +
      (ζ - z j) * baryAlgExclDen z w j ζ (m + 1)

/-- Definitional formula for `Papers.arxiv_2601_10667.baryAlgShiftedDen`. -/
theorem baryAlgShiftedDen_def {n : ℕ} (z w : Fin (n + 1) → 𝕜) (j : Fin (n + 1)) (ζ : 𝕜)
    (m : ℕ) :
    baryAlgShiftedDen z w j ζ m =
      match m with
      | 0 => w j + (ζ - z j) * baryAlgExclDen z w j ζ 0
      | m' + 1 =>
        ((m' + 1 : ℕ) : 𝕜) * baryAlgExclDen z w j ζ m' +
          (ζ - z j) * baryAlgExclDen z w j ζ (m' + 1) := by cases m <;> rfl

@[simp] theorem baryAlgShiftedDen_zero {n : ℕ} (z w : Fin (n + 1) → 𝕜) (j : Fin (n + 1))
    (ζ : 𝕜) : baryAlgShiftedDen z w j ζ 0 = baryShiftedDen z w j ζ := by
  rw [baryAlgShiftedDen_def, baryShiftedDen_def, baryAlgExclDen_zero]

@[simp] theorem baryAlgShiftedDen_succ {n : ℕ} (z w : Fin (n + 1) → 𝕜) (j : Fin (n + 1))
    (ζ : 𝕜) (m : ℕ) :
    baryAlgShiftedDen z w j ζ (m + 1) =
      ((m + 1 : ℕ) : 𝕜) * baryAlgExclDen z w j ζ m +
        (ζ - z j) * baryAlgExclDen z w j ζ (m + 1) := by rfl

@[simp] theorem baryAlgShiftedDen_zero_weights {n : ℕ} (z : Fin (n + 1) → 𝕜) (j : Fin (n + 1))
    (ζ : 𝕜) (m : ℕ) : baryAlgShiftedDen z 0 j ζ m = 0 := by cases m <;> simp

/-- Nodal evaluation of `Papers.arxiv_2601_10667.baryAlgShiftedDen` at `ζ = z j` and order
`m + 1`. -/
theorem baryAlgShiftedDen_self_succ {n : ℕ} (z w : Fin (n + 1) → 𝕜) (j : Fin (n + 1))
    (m : ℕ) :
    baryAlgShiftedDen z w j (z j) (m + 1) =
      ((m + 1 : ℕ) : 𝕜) * baryAlgExclDen z w j (z j) m := by simp

/-- Leibniz quotient recurrence for barycentric higher derivatives relative to a fixed pivot
node index `j`. -/
def baryDerivRec {n : ℕ} (z f w : Fin (n + 1) → 𝕜) (j : Fin (n + 1)) (ζ : 𝕜) (m : ℕ) : 𝕜 :=
  match m with
  | 0 => baryAlgShiftedNum z f w j ζ 0 / baryAlgShiftedDen z w j ζ 0
  | m' + 1 =>
    (baryAlgShiftedNum z f w j ζ (m' + 1) -
      ∑ k ∈ (Finset.Icc 1 (m' + 1)).attach,
        (((m' + 1).choose k.1 : ℕ) : 𝕜) *
          baryDerivRec z f w j ζ (m' + 1 - k.1) * baryAlgShiftedDen z w j ζ k.1) /
      baryAlgShiftedDen z w j ζ 0
termination_by m
decreasing_by have hk := (Finset.mem_Icc.mp k.2).1; omega

/-- Definitional formula for `Papers.arxiv_2601_10667.baryDerivRec`. -/
theorem baryDerivRec_def {n : ℕ} (z f w : Fin (n + 1) → 𝕜) (j : Fin (n + 1)) (ζ : 𝕜)
    (m : ℕ) : baryDerivRec z f w j ζ m =
      match m with
      | 0 => baryAlgShiftedNum z f w j ζ 0 / baryAlgShiftedDen z w j ζ 0
      | m' + 1 =>
        (baryAlgShiftedNum z f w j ζ (m' + 1) -
          ∑ k ∈ (Finset.Icc 1 (m' + 1)).attach,
            (((m' + 1).choose k.1 : ℕ) : 𝕜) *
              baryDerivRec z f w j ζ (m' + 1 - k.1) * baryAlgShiftedDen z w j ζ k.1) /
          baryAlgShiftedDen z w j ζ 0 := by cases m <;> rw [baryDerivRec]

@[simp] theorem baryDerivRec_zero {n : ℕ} (z f w : Fin (n + 1) → 𝕜) (j : Fin (n + 1))
    (ζ : 𝕜) : baryDerivRec z f w j ζ 0 =
      baryAlgShiftedNum z f w j ζ 0 / baryAlgShiftedDen z w j ζ 0 := by rw [baryDerivRec_def]

/-- Recurrence step of `Papers.arxiv_2601_10667.baryDerivRec` at order `m + 1`. -/
theorem baryDerivRec_succ {n : ℕ} (z f w : Fin (n + 1) → 𝕜) (j : Fin (n + 1)) (ζ : 𝕜)
    (m : ℕ) : baryDerivRec z f w j ζ (m + 1) =
      (baryAlgShiftedNum z f w j ζ (m + 1) -
        ∑ k ∈ Finset.Icc 1 (m + 1),
          (((m + 1).choose k : ℕ) : 𝕜) *
            baryDerivRec z f w j ζ (m + 1 - k) * baryAlgShiftedDen z w j ζ k) /
        baryAlgShiftedDen z w j ζ 0 := by
  rw [baryDerivRec_def]; dsimp only; congr 2
  exact Finset.sum_attach (Finset.Icc 1 (m + 1)) fun k ↦
    (((m + 1).choose k : ℕ) : 𝕜) *
      baryDerivRec z f w j ζ (m + 1 - k) * baryAlgShiftedDen z w j ζ k

@[simp] theorem baryDerivRec_zero_weights {n : ℕ} (z f : Fin (n + 1) → 𝕜) (j : Fin (n + 1))
    (ζ : 𝕜) (m : ℕ) : baryDerivRec z f 0 j ζ m = 0 := by
  cases m with | zero => simp | succ m => rw [baryDerivRec_succ]; simp

@[simp] theorem baryDerivRec_zero_values {n : ℕ} (z w : Fin (n + 1) → 𝕜) (j : Fin (n + 1))
    (ζ : 𝕜) (m : ℕ) : baryDerivRec z 0 w j ζ m = 0 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [baryDerivRec_succ, baryAlgShiftedNum_zero_values, zero_sub, neg_div, neg_eq_zero]
      have hsum : ∑ k ∈ Finset.Icc 1 (m + 1),
          (((m + 1).choose k : ℕ) : 𝕜) *
            baryDerivRec z 0 w j ζ (m + 1 - k) * baryAlgShiftedDen z w j ζ k = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        rw [ih (m + 1 - k) (by omega), mul_zero, zero_mul]
      rw [hsum, zero_div]

end AlgorithmDefs

section AlgorithmNormedDefs

variable {𝕜 : Type*} [NormedField 𝕜]

/-- Stable nearest-node evaluation of the `m`-th derivative of a barycentric rational function
at `ζ`, pivoting around the closest node `j = closestNodeIdx z ζ`. -/
noncomputable def baryDerivAlg {n : ℕ} (z f w : Fin (n + 1) → 𝕜) (ζ : 𝕜) (m : ℕ) : 𝕜 :=
  baryDerivRec z f w (closestNodeIdx z ζ) ζ m

/-- Definitional formula for `Papers.arxiv_2601_10667.baryDerivAlg`. -/
theorem baryDerivAlg_def {n : ℕ} (z f w : Fin (n + 1) → 𝕜) (ζ : 𝕜) (m : ℕ) :
    baryDerivAlg z f w ζ m = baryDerivRec z f w (closestNodeIdx z ζ) ζ m := by rfl

@[simp] theorem baryDerivAlg_zero {n : ℕ} (z f w : Fin (n + 1) → 𝕜) (ζ : 𝕜) :
    baryDerivAlg z f w ζ 0 =
      baryAlgShiftedNum z f w (closestNodeIdx z ζ) ζ 0 /
        baryAlgShiftedDen z w (closestNodeIdx z ζ) ζ 0 := by
  rw [baryDerivAlg_def, baryDerivRec_zero]

/-- Recurrence step of `Papers.arxiv_2601_10667.baryDerivAlg` at order `m + 1`. -/
theorem baryDerivAlg_succ {n : ℕ} (z f w : Fin (n + 1) → 𝕜) (ζ : 𝕜) (m : ℕ) :
    baryDerivAlg z f w ζ (m + 1) =
      (baryAlgShiftedNum z f w (closestNodeIdx z ζ) ζ (m + 1) -
        ∑ k ∈ Finset.Icc 1 (m + 1),
          (((m + 1).choose k : ℕ) : 𝕜) *
            baryDerivAlg z f w ζ (m + 1 - k) *
            baryAlgShiftedDen z w (closestNodeIdx z ζ) ζ k) /
        baryAlgShiftedDen z w (closestNodeIdx z ζ) ζ 0 := by
  simp only [baryDerivAlg_def, baryDerivRec_succ]

@[simp] theorem baryDerivAlg_zero_weights {n : ℕ} (z f : Fin (n + 1) → 𝕜) (ζ : 𝕜) (m : ℕ) :
    baryDerivAlg z f 0 ζ m = 0 := by rw [baryDerivAlg_def, baryDerivRec_zero_weights]

@[simp] theorem baryDerivAlg_zero_values {n : ℕ} (z w : Fin (n + 1) → 𝕜) (ζ : 𝕜) (m : ℕ) :
    baryDerivAlg z 0 w ζ m = 0 := by rw [baryDerivAlg_def, baryDerivRec_zero_values]

/-- Vector of barycentric derivatives `(r^(0), ..., r^(μ))` at `ζ` evaluated via
`Papers.arxiv_2601_10667.baryDerivAlg`. -/
noncomputable def baryDerivAlgVec {n : ℕ} (z f w : Fin (n + 1) → 𝕜) (ζ : 𝕜) (μ : ℕ) :
    Fin (μ + 1) → 𝕜 := fun m ↦ baryDerivAlg z f w ζ m.1

/-- Definitional formula for `Papers.arxiv_2601_10667.baryDerivAlgVec`. -/
theorem baryDerivAlgVec_def {n : ℕ} (z f w : Fin (n + 1) → 𝕜) (ζ : 𝕜) (μ : ℕ) :
    baryDerivAlgVec z f w ζ μ = fun m ↦ baryDerivAlg z f w ζ m.1 := by rfl

@[simp] theorem baryDerivAlgVec_apply {n : ℕ} (z f w : Fin (n + 1) → 𝕜) (ζ : 𝕜) (μ : ℕ)
    (m : Fin (μ + 1)) : baryDerivAlgVec z f w ζ μ m = baryDerivAlg z f w ζ m.1 := by rfl

@[simp] theorem baryDerivAlgVec_zero_weights {n : ℕ} (z f : Fin (n + 1) → 𝕜) (ζ : 𝕜) (μ : ℕ) :
    baryDerivAlgVec z f 0 ζ μ = 0 := by ext m; simp

@[simp] theorem baryDerivAlgVec_zero_values {n : ℕ} (z w : Fin (n + 1) → 𝕜) (ζ : 𝕜) (μ : ℕ) :
    baryDerivAlgVec z 0 w ζ μ = 0 := by ext m; simp

end AlgorithmNormedDefs

/-! ### Leibniz Quotient Recurrence, Shifted Derivatives, and Algorithm 1 Correctness -/

section AnalyticHigherDeriv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- General Leibniz quotient recurrence: if `(r * D) =ᶠ[𝓝 ζ] N` with
`r` and `D` `C^n` at `ζ`, `D ζ ≠ 0`, and `1 ≤ n`, then
`r^(n)(ζ) = (N^(n)(ζ) - ∑ k ∈ Icc 1 n, choose n k * r^(n - k)(ζ) * D^(k)(ζ)) / D(ζ)`. -/
theorem iteratedDeriv_eq_of_mul_eventuallyEq {r D N : 𝕜 → 𝕜} {ζ : 𝕜} {n : ℕ}
    (hprod : (fun x ↦ r x * D x) =ᶠ[𝓝 ζ] N) (hr : ContDiffAt 𝕜 n r ζ)
    (hD : ContDiffAt 𝕜 n D ζ) (hD0 : D ζ ≠ 0) (hn : 1 ≤ n) :
    iteratedDeriv n r ζ =
      (iteratedDeriv n N ζ -
        ∑ k ∈ Finset.Icc 1 n,
          (n.choose k : 𝕜) * iteratedDeriv (n - k) r ζ * iteratedDeriv k D ζ) /
        D ζ := by
  cases n with
  | zero => exact absurd hn (by decide)
  | succ m =>
    have hmul_eq : (fun x ↦ D x * r x) =ᶠ[𝓝 ζ] N :=
      hprod.mono fun x hx ↦ by dsimp only at hx ⊢; rw [mul_comm, hx]
    have hder : iteratedDeriv (m + 1) N ζ =
        ∑ k ∈ Finset.range (m + 1 + 1),
          ((m + 1).choose k : 𝕜) * iteratedDeriv k D ζ * iteratedDeriv (m + 1 - k) r ζ :=
      (hmul_eq.iteratedDeriv_eq (m + 1)).symm.trans (iteratedDeriv_fun_mul hD hr)
    rw [Finset.sum_range_succ'] at hder
    have hIcc : Finset.Icc 1 (m + 1) = Finset.Ico 1 (m + 1 + 1) := rfl
    have hsum_eq :
        ∑ k ∈ Finset.range (m + 1),
          ((m + 1).choose (k + 1) : 𝕜) * iteratedDeriv (k + 1) D ζ *
            iteratedDeriv (m + 1 - (k + 1)) r ζ =
          ∑ k ∈ Finset.Icc 1 (m + 1),
            ((m + 1).choose k : 𝕜) * iteratedDeriv (m + 1 - k) r ζ * iteratedDeriv k D ζ := by
      rw [hIcc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [add_comm 1 k]; ring
    rw [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero, Nat.sub_zero,
      hsum_eq] at hder
    have hsolve : D ζ * iteratedDeriv (m + 1) r ζ =
        iteratedDeriv (m + 1) N ζ -
          ∑ k ∈ Finset.Icc 1 (m + 1),
            ((m + 1).choose k : 𝕜) * iteratedDeriv (m + 1 - k) r ζ * iteratedDeriv k D ζ := by
      linear_combination -hder
    exact (eq_div_iff hD0).mpr (by rw [mul_comm]; exact hsolve)

/-- Leibniz quotient recurrence specialized to `baryEval z f w`, valid
whenever `z` is injective, `∀ k ≠ j, ζ ≠ z k`, and `baryShiftedDen z w j ζ ≠ 0` (covering both
off-node points and the node `z j`). -/
theorem iteratedDeriv_baryEval_eq_leibniz {m : ℕ} {z f w : Fin (m + 1) → 𝕜}
    (hz : Function.Injective z) {j : Fin (m + 1)} {ζ : 𝕜} (hζ : ∀ k ≠ j, ζ ≠ z k)
    (hden : baryShiftedDen z w j ζ ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    iteratedDeriv n (baryEval z f w) ζ =
      (iteratedDeriv n (baryShiftedNum z f w j) ζ -
        ∑ k ∈ Finset.Icc 1 n,
          (n.choose k : 𝕜) * iteratedDeriv (n - k) (baryEval z f w) ζ *
            iteratedDeriv k (baryShiftedDen z w j) ζ) /
        baryShiftedDen z w j ζ := by
  have hr : ContDiffAt 𝕜 n (baryEval z f w) ζ := contDiffAt_baryEval hz hζ hden n
  have hD : ContDiffAt 𝕜 n (baryShiftedDen z w j) ζ := contDiffAt_baryShiftedDen z w j hζ n
  have hprod :
      (fun x ↦ baryEval z f w x * baryShiftedDen z w j x) =ᶠ[𝓝 ζ] baryShiftedNum z f w j := by
    have hcont : ∀ᶠ x in 𝓝 ζ, baryShiftedDen z w j x ≠ 0 :=
      (contDiffAt_baryShiftedDen z w j hζ 0).continuousAt.eventually_ne hden
    filter_upwards [baryEval_eventuallyEq_baryShifted_div hz hζ hden, hcont] with x hx hxden
    rw [hx, div_mul_cancel₀ _ hxden]
  exact iteratedDeriv_eq_of_mul_eventuallyEq hprod hr hD hden hn

private lemma iteratedDeriv_sub_const (a ζ : 𝕜) (i : ℕ) :
    iteratedDeriv i (fun x : 𝕜 ↦ x - a) ζ =
      if i = 0 then ζ - a else if i = 1 then 1 else 0 := by
  cases i with
  | zero => simp
  | succ i =>
    have hfun : (fun x : 𝕜 ↦ x - a) = fun x ↦ (-a) + x := by ext x; ring
    rw [hfun, iteratedDeriv_const_add (Nat.succ_pos i), iteratedDeriv_fun_id]; simp

private lemma iteratedDeriv_const_add_sub_mul (c a : 𝕜) {g : 𝕜 → 𝕜} {ζ : 𝕜} {m : ℕ}
    (hg : ContDiffAt 𝕜 m g ζ) (hm : 1 ≤ m) :
    iteratedDeriv m (fun x ↦ c + (x - a) * g x) ζ =
      (ζ - a) * iteratedDeriv m g ζ + (m : 𝕜) * iteratedDeriv (m - 1) g ζ := by
  cases m with
  | zero => exact absurd hm (by decide)
  | succ k =>
    rw [iteratedDeriv_const_add (Nat.succ_pos k)]
    have hlin : ContDiffAt 𝕜 (k + 1) (fun x : 𝕜 ↦ x - a) ζ :=
      (contDiffAt_id (𝕜 := 𝕜)).sub contDiffAt_const
    rw [Nat.succ_eq_add_one, iteratedDeriv_fun_mul hlin hg, Finset.sum_range_succ',
      Finset.sum_range_succ']
    have hzero : ∑ x ∈ Finset.range k, ((k + 1).choose (x + 2) : 𝕜) *
        iteratedDeriv (x + 2) (fun x : 𝕜 ↦ x - a) ζ *
          iteratedDeriv (k + 1 - (x + 2)) g ζ = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_; rw [iteratedDeriv_sub_const]; simp
    rw [hzero, zero_add, iteratedDeriv_sub_const, iteratedDeriv_sub_const]
    simp [Nat.choose_zero_right, Nat.choose_one_right]; ring

/-- Higher-order derivative formula for `baryShiftedNum`: for `1 ≤ m`
and `∀ k ≠ j, ζ ≠ z k`,
`iteratedDeriv m (baryShiftedNum z f w j) ζ = (ζ - z j) * N_j^{(m)}(ζ) + m * N_j^{(m-1)}(ζ)`. -/
theorem iteratedDeriv_baryShiftedNum_eq {n : ℕ} (z f w : Fin (n + 1) → 𝕜) (j : Fin (n + 1))
    {ζ : 𝕜} (hζ : ∀ k ≠ j, ζ ≠ z k) {m : ℕ} (hm : 1 ≤ m) :
    iteratedDeriv m (baryShiftedNum z f w j) ζ =
      (ζ - z j) * iteratedDeriv m (baryExclNum z f w j) ζ +
        (m : 𝕜) * iteratedDeriv (m - 1) (baryExclNum z f w j) ζ := by
  rw [show baryShiftedNum z f w j = fun x ↦ w j * f j + (x - z j) * baryExclNum z f w j x from
    funext (baryShiftedNum_def z f w j)]
  exact iteratedDeriv_const_add_sub_mul (w j * f j) (z j)
    (contDiffAt_baryExclNum z f w j hζ m) hm

/-- Higher-order derivative formula for `baryShiftedDen`: for `1 ≤ m`
and `∀ k ≠ j, ζ ≠ z k`,
`iteratedDeriv m (baryShiftedDen z w j) ζ = (ζ - z j) * D_j^{(m)}(ζ) + m * D_j^{(m-1)}(ζ)`. -/
theorem iteratedDeriv_baryShiftedDen_eq {n : ℕ} (z w : Fin (n + 1) → 𝕜) (j : Fin (n + 1))
    {ζ : 𝕜} (hζ : ∀ k ≠ j, ζ ≠ z k) {m : ℕ} (hm : 1 ≤ m) :
    iteratedDeriv m (baryShiftedDen z w j) ζ =
      (ζ - z j) * iteratedDeriv m (baryExclDen z w j) ζ +
        (m : 𝕜) * iteratedDeriv (m - 1) (baryExclDen z w j) ζ := by
  rw [show baryShiftedDen z w j = fun x ↦ w j + (x - z j) * baryExclDen z w j x from
    funext (baryShiftedDen_def z w j)]
  exact iteratedDeriv_const_add_sub_mul (w j) (z j) (contDiffAt_baryExclDen z w j hζ m) hm

/-- Nodal specialization of `iteratedDeriv_baryShiftedNum_eq` at `ζ = z j` for `1 ≤ m`. -/
theorem iteratedDeriv_baryShiftedNum_self {n : ℕ} {z f w : Fin (n + 1) → 𝕜}
    (hz : Function.Injective z) (j : Fin (n + 1)) {m : ℕ} (hm : 1 ≤ m) :
    iteratedDeriv m (baryShiftedNum z f w j) (z j) =
      (m : 𝕜) * iteratedDeriv (m - 1) (baryExclNum z f w j) (z j) := by
  rw [iteratedDeriv_baryShiftedNum_eq z f w j (fun k hk ↦ (hz.ne hk).symm) hm, sub_self,
    zero_mul, zero_add]

/-- Nodal specialization of `iteratedDeriv_baryShiftedDen_eq` at `ζ = z j` for `1 ≤ m`. -/
theorem iteratedDeriv_baryShiftedDen_self {n : ℕ} {z w : Fin (n + 1) → 𝕜}
    (hz : Function.Injective z) (j : Fin (n + 1)) {m : ℕ} (hm : 1 ≤ m) :
    iteratedDeriv m (baryShiftedDen z w j) (z j) =
      (m : 𝕜) * iteratedDeriv (m - 1) (baryExclDen z w j) (z j) := by
  rw [iteratedDeriv_baryShiftedDen_eq z w j (fun k hk ↦ (hz.ne hk).symm) hm, sub_self,
    zero_mul, zero_add]

private lemma contDiffAt_barySum_all {n : ℕ} (z g : Fin (n + 1) → 𝕜) {ζ : 𝕜}
    (hζ : ∀ k, ζ ≠ z k) (m : ℕ) : ContDiffAt 𝕜 m (fun x ↦ ∑ k, g k / (x - z k)) ζ :=
  ContDiffAt.sum fun k _ ↦
    contDiffAt_const.div ((contDiffAt_id (𝕜 := 𝕜)).sub contDiffAt_const) (sub_ne_zero.mpr (hζ k))

/-- Off-node `baryNum` form of : for `∀ k, ζ ≠ z k` and `1 ≤ m`,
`iteratedDeriv m (baryShiftedNum z f w j) ζ = (ζ - z j) * N^(m)(ζ) + m * N^(m-1)(ζ)`. -/
theorem iteratedDeriv_baryShiftedNum_eq_baryNum {n : ℕ} (z f w : Fin (n + 1) → 𝕜)
    (j : Fin (n + 1)) {ζ : 𝕜} (hζ : ∀ k, ζ ≠ z k) {m : ℕ} (hm : 1 ≤ m) :
    iteratedDeriv m (baryShiftedNum z f w j) ζ =
      (ζ - z j) * iteratedDeriv m (baryNum z f w) ζ +
        (m : 𝕜) * iteratedDeriv (m - 1) (baryNum z f w) ζ := by
  have hev : baryShiftedNum z f w j =ᶠ[𝓝 ζ] fun x ↦ 0 + (x - z j) * baryNum z f w x := by
    filter_upwards [isOpen_ne.mem_nhds (hζ j)] with x hx
    rw [zero_add, baryShiftedNum_eq_sub_mul z f w j hx]
  have hN : ContDiffAt 𝕜 m (baryNum z f w) ζ := by
    simpa only [show baryNum z f w = _ from funext (baryNum_def z f w)] using
      contDiffAt_barySum_all z (fun k ↦ w k * f k) hζ m
  rw [hev.iteratedDeriv_eq m]; exact iteratedDeriv_const_add_sub_mul 0 (z j) hN hm

/-- Off-node `baryDen` form of : for `∀ k, ζ ≠ z k` and `1 ≤ m`,
`iteratedDeriv m (baryShiftedDen z w j) ζ = (ζ - z j) * D^(m)(ζ) + m * D^(m-1)(ζ)`. -/
theorem iteratedDeriv_baryShiftedDen_eq_baryDen {n : ℕ} (z w : Fin (n + 1) → 𝕜)
    (j : Fin (n + 1)) {ζ : 𝕜} (hζ : ∀ k, ζ ≠ z k) {m : ℕ} (hm : 1 ≤ m) :
    iteratedDeriv m (baryShiftedDen z w j) ζ =
      (ζ - z j) * iteratedDeriv m (baryDen z w) ζ +
        (m : 𝕜) * iteratedDeriv (m - 1) (baryDen z w) ζ := by
  have hev : baryShiftedDen z w j =ᶠ[𝓝 ζ] fun x ↦ 0 + (x - z j) * baryDen z w x := by
    filter_upwards [isOpen_ne.mem_nhds (hζ j)] with x hx
    rw [zero_add, baryShiftedDen_eq_sub_mul z w j hx]
  have hD : ContDiffAt 𝕜 m (baryDen z w) ζ := by
    simpa only [show baryDen z w = _ from funext (baryDen_def z w)] using
      contDiffAt_barySum_all z w hζ m
  rw [hev.iteratedDeriv_eq m]; exact iteratedDeriv_const_add_sub_mul 0 (z j) hD hm

/-- Exact recurrence form for the `m`-th iterated derivative of `x ↦ c / (x - a)` at `ζ ≠ a` in
terms of `Papers.arxiv_2601_10667.baryPoleInvTerm`. -/
theorem iteratedDeriv_const_div_sub (c a : 𝕜) {ζ : 𝕜} (hζ : ζ ≠ a) (m : ℕ) :
    iteratedDeriv m (fun x ↦ c / (x - a)) ζ = c * baryPoleInvTerm (ζ - a) m := by
  induction m generalizing ζ with
  | zero => simp [div_eq_mul_inv]
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv m (fun x ↦ c / (x - a)) =ᶠ[𝓝 ζ]
        fun x ↦ c * ((-1) ^ m * (m.factorial : 𝕜) / (x - a) ^ (m + 1)) := by
      filter_upwards [isOpen_ne.mem_nhds hζ] with x hx
      rw [ih hx, baryPoleInvTerm_eq_factorial_div]
    rw [hev.deriv_eq]
    have hsub : HasDerivAt (fun x : 𝕜 ↦ x - a) 1 ζ := by
      simpa only [id_eq, sub_zero] using (hasDerivAt_id ζ).sub_const a
    have hne : ζ - a ≠ 0 := sub_ne_zero.mpr hζ
    have hinv : HasDerivAt (fun x : 𝕜 ↦ ((x - a) ^ (m + 1))⁻¹)
        (-(((m + 1 : ℕ) : 𝕜) * (ζ - a) ^ m * 1) / ((ζ - a) ^ (m + 1)) ^ 2) ζ :=
      (hsub.pow (m + 1)).inv (pow_ne_zero (m + 1) hne)
    have hmul : HasDerivAt
        (fun x : 𝕜 ↦ c * ((-1) ^ m * (m.factorial : 𝕜) / (x - a) ^ (m + 1)))
        ((c * ((-1) ^ m * (m.factorial : 𝕜))) *
          (-(((m + 1 : ℕ) : 𝕜) * (ζ - a) ^ m * 1) / ((ζ - a) ^ (m + 1)) ^ 2)) ζ := by
      simpa only [div_eq_mul_inv, mul_assoc] using
        hinv.const_mul (c * ((-1) ^ m * (m.factorial : 𝕜)))
    rw [hmul.deriv, baryPoleInvTerm_succ, baryPoleInvTerm_eq_factorial_div]; field_simp [hne]; ring

/-- Closed-form factorial expression `c * ((-1)^m * m! / (ζ - a)^(m + 1))` for the `m`-th
iterated derivative of `x ↦ c / (x - a)` at `ζ ≠ a`. -/
theorem iteratedDeriv_const_div_sub_eq_factorial (c a : 𝕜) {ζ : 𝕜} (hζ : ζ ≠ a) (m : ℕ) :
    iteratedDeriv m (fun x ↦ c / (x - a)) ζ =
      c * ((-1) ^ m * (m.factorial : 𝕜) / (ζ - a) ^ (m + 1)) := by
  rw [iteratedDeriv_const_div_sub c a hζ m, baryPoleInvTerm_eq_factorial_div]

/-- Algorithm 1's excluded-node numerator accumulation `baryAlgExclNum` equals
`iteratedDeriv m (baryExclNum z f w j) ζ` whenever `∀ k ≠ j, ζ ≠ z k`. -/
theorem baryAlgExclNum_eq_iteratedDeriv {n : ℕ} (z f w : Fin (n + 1) → 𝕜) (j : Fin (n + 1))
    {ζ : 𝕜} (hζ : ∀ k ≠ j, ζ ≠ z k) (m : ℕ) :
    baryAlgExclNum z f w j ζ m = iteratedDeriv m (baryExclNum z f w j) ζ := by
  rw [show baryExclNum z f w j = fun x ↦ ∑ k ∈ Finset.univ.erase j, w k * f k / (x - z k) from
    funext (baryExclNum_def z f w j), iteratedDeriv_fun_sum]
  · rw [baryAlgExclNum_def]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [iteratedDeriv_const_div_sub (w k * f k) (z k) (hζ k (Finset.ne_of_mem_erase hk)) m]; ring
  · intro k hk; exact contDiffAt_const.div ((contDiffAt_id (𝕜 := 𝕜)).sub contDiffAt_const)
      (sub_ne_zero.mpr (hζ k (Finset.ne_of_mem_erase hk)))

/-- Algorithm 1's excluded-node denominator accumulation `baryAlgExclDen` equals
`iteratedDeriv m (baryExclDen z w j) ζ` whenever `∀ k ≠ j, ζ ≠ z k`. -/
theorem baryAlgExclDen_eq_iteratedDeriv {n : ℕ} (z w : Fin (n + 1) → 𝕜) (j : Fin (n + 1))
    {ζ : 𝕜} (hζ : ∀ k ≠ j, ζ ≠ z k) (m : ℕ) :
    baryAlgExclDen z w j ζ m = iteratedDeriv m (baryExclDen z w j) ζ := by
  rw [show baryExclDen z w j = fun x ↦ ∑ k ∈ Finset.univ.erase j, w k / (x - z k) from
    funext (baryExclDen_def z w j), iteratedDeriv_fun_sum]
  · rw [baryAlgExclDen_def]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [iteratedDeriv_const_div_sub (w k) (z k) (hζ k (Finset.ne_of_mem_erase hk)) m]
  · intro k hk; exact contDiffAt_const.div ((contDiffAt_id (𝕜 := 𝕜)).sub contDiffAt_const)
      (sub_ne_zero.mpr (hζ k (Finset.ne_of_mem_erase hk)))

/-- Algorithm 1's shifted numerator derivative `baryAlgShiftedNum` equals
`iteratedDeriv m (baryShiftedNum z f w j) ζ` whenever `∀ k ≠ j, ζ ≠ z k`. -/
theorem baryAlgShiftedNum_eq_iteratedDeriv {n : ℕ} (z f w : Fin (n + 1) → 𝕜) (j : Fin (n + 1))
    {ζ : 𝕜} (hζ : ∀ k ≠ j, ζ ≠ z k) (m : ℕ) :
    baryAlgShiftedNum z f w j ζ m = iteratedDeriv m (baryShiftedNum z f w j) ζ := by
  cases m with
  | zero => rw [baryAlgShiftedNum_zero, iteratedDeriv_zero]
  | succ m =>
    rw [baryAlgShiftedNum_succ, iteratedDeriv_baryShiftedNum_eq z f w j hζ (Nat.succ_pos m),
      baryAlgExclNum_eq_iteratedDeriv z f w j hζ m,
      baryAlgExclNum_eq_iteratedDeriv z f w j hζ (m + 1)]
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]; ring

/-- Algorithm 1's shifted denominator derivative `baryAlgShiftedDen` equals
`iteratedDeriv m (baryShiftedDen z w j) ζ` whenever `∀ k ≠ j, ζ ≠ z k`. -/
theorem baryAlgShiftedDen_eq_iteratedDeriv {n : ℕ} (z w : Fin (n + 1) → 𝕜) (j : Fin (n + 1))
    {ζ : 𝕜} (hζ : ∀ k ≠ j, ζ ≠ z k) (m : ℕ) :
    baryAlgShiftedDen z w j ζ m = iteratedDeriv m (baryShiftedDen z w j) ζ := by
  cases m with
  | zero => rw [baryAlgShiftedDen_zero, iteratedDeriv_zero]
  | succ m =>
    rw [baryAlgShiftedDen_succ, iteratedDeriv_baryShiftedDen_eq z w j hζ (Nat.succ_pos m),
      baryAlgExclDen_eq_iteratedDeriv z w j hζ m,
      baryAlgExclDen_eq_iteratedDeriv z w j hζ (m + 1)]
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]; ring

/-- Correctness of the fixed-pivot recurrence `baryDerivRec` against
`iteratedDeriv m (baryEval z f w) ζ` whenever `z` is injective, `∀ k ≠ j, ζ ≠ z k`, and
`baryShiftedDen z w j ζ ≠ 0`. -/
theorem baryDerivRec_eq_iteratedDeriv {n : ℕ} {z f w : Fin (n + 1) → 𝕜}
    (hz : Function.Injective z) {j : Fin (n + 1)} {ζ : 𝕜} (hζ : ∀ k ≠ j, ζ ≠ z k)
    (hden : baryShiftedDen z w j ζ ≠ 0) (m : ℕ) :
    baryDerivRec z f w j ζ m = iteratedDeriv m (baryEval z f w) ζ := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero =>
      rw [baryDerivRec_zero, baryAlgShiftedNum_zero, baryAlgShiftedDen_zero,
        iteratedDeriv_zero, baryEval_eq_baryShifted_div hz hζ hden]
    | succ m =>
      rw [baryDerivRec_succ, iteratedDeriv_baryEval_eq_leibniz hz hζ hden (Nat.succ_pos m),
        baryAlgShiftedNum_eq_iteratedDeriv z f w j hζ (m + 1), baryAlgShiftedDen_zero]
      congr 2; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [ih (m + 1 - k) (by omega), baryAlgShiftedDen_eq_iteratedDeriv z w j hζ k]

/-- Correctness of Algorithm 1 (`baryDerivAlg`) against
`iteratedDeriv m (baryEval z f w) ζ` whenever `z` is injective and
`baryShiftedDen z w (closestNodeIdx z ζ) ζ ≠ 0` (covering both off-node and nodal evaluation). -/
theorem baryDerivAlg_eq_iteratedDeriv {n : ℕ} {z f w : Fin (n + 1) → 𝕜}
    (hz : Function.Injective z) {ζ : 𝕜}
    (hden : baryShiftedDen z w (closestNodeIdx z ζ) ζ ≠ 0) (m : ℕ) :
    baryDerivAlg z f w ζ m = iteratedDeriv m (baryEval z f w) ζ := by
  rw [baryDerivAlg_def]
  exact baryDerivRec_eq_iteratedDeriv hz (ne_node_of_ne_closestNodeIdx hz ζ) hden m

/-- Vector correctness of Algorithm 1 (`baryDerivAlgVec`): every entry `m : Fin (μ + 1)`
equals `iteratedDeriv m.1 (baryEval z f w) ζ`. -/
theorem baryDerivAlgVec_eq_iteratedDeriv {n : ℕ} {z f w : Fin (n + 1) → 𝕜}
    (hz : Function.Injective z) {ζ : 𝕜}
    (hden : baryShiftedDen z w (closestNodeIdx z ζ) ζ ≠ 0) (μ : ℕ) (m : Fin (μ + 1)) :
    baryDerivAlgVec z f w ζ μ m = iteratedDeriv m.1 (baryEval z f w) ζ := by
  rw [baryDerivAlgVec_apply]; exact baryDerivAlg_eq_iteratedDeriv hz hden m.1

/-- Off-node corollary: when `z` is injective, `∀ k, ζ ≠ z k`, and `baryDen z w ζ ≠ 0`,
Algorithm 1 computes `iteratedDeriv m (baryEval z f w) ζ` for every `m : ℕ`. -/
theorem baryDerivAlg_eq_iteratedDeriv_of_forall_ne {n : ℕ} {z f w : Fin (n + 1) → 𝕜}
    (hz : Function.Injective z) {ζ : 𝕜} (hζ : ∀ k, ζ ≠ z k) (hden : baryDen z w ζ ≠ 0)
    (m : ℕ) :
    baryDerivAlg z f w ζ m = iteratedDeriv m (baryEval z f w) ζ :=
  baryDerivAlg_eq_iteratedDeriv hz (baryShiftedDen_closest_ne_zero_of_forall_ne z w hζ hden) m

/-- Nodal corollary: at any node `z i` with nonzero weight `w i ≠ 0` (for injective `z`),
Algorithm 1 computes `iteratedDeriv m (baryEval z f w) (z i)` for every `m : ℕ`. -/
theorem baryDerivAlg_eq_iteratedDeriv_support {n : ℕ} {z f w : Fin (n + 1) → 𝕜}
    (hz : Function.Injective z) {i : Fin (n + 1)} (hw : w i ≠ 0) (m : ℕ) :
    baryDerivAlg z f w (z i) m = iteratedDeriv m (baryEval z f w) (z i) :=
  baryDerivAlg_eq_iteratedDeriv hz (baryShiftedDen_closest_ne_zero_support hz w hw) m

end AnalyticHigherDeriv

/-! ### Algorithm 1 Three-Node Witness -/

section Witnesses

/-- Non-degenerate 3-node complex witness (`z = ![-1, 0, 1]`, `f = ![0, 1, 3]`,
`w = ![1, 2, 3]`) verifying exact agreement between `baryDerivAlgVec` / `baryDerivAlg` and
`iteratedDeriv m (baryEval z f w)` for `m = 0, 1, 2` at both the off-node point `ζ = 2` and the
node `z 1 = 0`, together with explicit rational values `30/13, -7/26, 54/169` and
`1, -7/2, -12`. -/
theorem bary_higher_deriv_three_node_witness :
    let z : Fin 3 → ℂ := ![-1, 0, 1]
    let f : Fin 3 → ℂ := ![0, 1, 3]
    let w : Fin 3 → ℂ := ![1, 2, 3]
    let ζ : ℂ := 2
    Function.Injective z ∧
      f 0 ≠ f 1 ∧ f 1 ≠ f 2 ∧ (∀ k, w k ≠ 0) ∧
      (∀ k, ζ ≠ z k) ∧ baryDen z w ζ ≠ 0 ∧
      closestNodeIdx z ζ = 2 ∧
      closestNodeIdx z (z 1) = 1 ∧
      (∀ m : Fin 3, baryDerivAlgVec z f w ζ 2 m = iteratedDeriv m.1 (baryEval z f w) ζ) ∧
      (∀ m : Fin 3,
        baryDerivAlgVec z f w (z 1) 2 m = iteratedDeriv m.1 (baryEval z f w) (z 1)) ∧
      baryDerivAlg z f w ζ 0 = 30 / 13 ∧
      baryDerivAlg z f w ζ 1 = -7 / 26 ∧
      baryDerivAlg z f w ζ 2 = 54 / 169 ∧
      iteratedDeriv 0 (baryEval z f w) ζ = 30 / 13 ∧
      iteratedDeriv 1 (baryEval z f w) ζ = -7 / 26 ∧
      iteratedDeriv 2 (baryEval z f w) ζ = 54 / 169 ∧
      baryDerivAlg z f w (z 1) 0 = 1 ∧
      baryDerivAlg z f w (z 1) 1 = -7 / 2 ∧
      baryDerivAlg z f w (z 1) 2 = -12 ∧
      iteratedDeriv 0 (baryEval z f w) (z 1) = 1 ∧
      iteratedDeriv 1 (baryEval z f w) (z 1) = -7 / 2 ∧
      iteratedDeriv 2 (baryEval z f w) (z 1) = -12 := by
  intro z f w ζ
  have hz : Function.Injective z := by
    intro a b hab; fin_cases a <;> fin_cases b
    all_goals simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, z] at hab
    all_goals first | rfl | norm_num at hab
  have hf01 : f 0 ≠ f 1 := by simp [f]
  have hf12 : f 1 ≠ f 2 := by simp [f]
  have hw : ∀ k, w k ≠ 0 := by intro k; fin_cases k <;> simp [w]
  have hζ : ∀ k, ζ ≠ z k := by intro k; fin_cases k <;> norm_num [z, ζ]
  have hden : baryDen z w ζ ≠ 0 := by rw [baryDen_def, Fin.sum_univ_three]; norm_num [z, w, ζ]
  have hc_off : closestNodeIdx z ζ = 2 := by
    have hle := norm_sub_closestNodeIdx_le z ζ 2
    have hcases : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2 := fun c ↦ by fin_cases c <;> simp
    rcases hcases (closestNodeIdx z ζ) with h0 | h1 | h2
    · rw [h0] at hle; simp only [z, ζ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_two,
        sub_neg_eq_add] at hle; norm_num at hle
    · rw [h1] at hle; simp only [z, ζ, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_two]
        at hle; norm_num at hle
    · exact h2
  have hc_node : closestNodeIdx z (z 1) = 1 := closestNodeIdx_self hz 1
  have hvec_off : ∀ m : Fin 3,
      baryDerivAlgVec z f w ζ 2 m = iteratedDeriv m.1 (baryEval z f w) ζ :=
    fun m ↦ baryDerivAlgVec_eq_iteratedDeriv hz
      (baryShiftedDen_closest_ne_zero_of_forall_ne z w hζ hden) 2 m
  have hvec_node : ∀ m : Fin 3,
      baryDerivAlgVec z f w (z 1) 2 m = iteratedDeriv m.1 (baryEval z f w) (z 1) :=
    fun m ↦ baryDerivAlgVec_eq_iteratedDeriv hz
      (baryShiftedDen_closest_ne_zero_support hz w (hw 1)) 2 m
  have herase2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
  have herase1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
  have hIcc1 : Finset.Icc 1 1 = {1} := by decide
  have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
  have halg_off0 : baryDerivAlg z f w ζ 0 = 30 / 13 := by
    rw [baryDerivAlg_zero, hc_off, baryAlgShiftedNum_zero, baryAlgShiftedDen_zero,
      baryShiftedNum_def, baryShiftedDen_def, baryExclNum_def, baryExclDen_def, herase2,
      Finset.sum_pair (by decide), Finset.sum_pair (by decide)]; norm_num [z, f, w, ζ]
  have halg_off1 : baryDerivAlg z f w ζ 1 = -7 / 26 := by
    rw [baryDerivAlg_succ (m := 0), hc_off, hIcc1,
      Finset.sum_singleton, Nat.choose_self, Nat.sub_self, halg_off0]
    simp only [Nat.cast_one, one_mul, baryAlgShiftedNum_succ, baryAlgShiftedDen_succ,
      baryAlgShiftedDen_zero, baryShiftedDen_def, baryExclDen_def, baryAlgExclNum_def,
      baryAlgExclDen_def, baryPoleInvTerm_zero, baryPoleInvTerm_succ, herase2,
      Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]; norm_num [z, f, w, ζ]
  have halg_off2 : baryDerivAlg z f w ζ 2 = 54 / 169 := by
    rw [baryDerivAlg_succ (m := 1), hc_off, hIcc2,
      Finset.sum_pair (by decide), halg_off1, halg_off0]
    simp only [Nat.reduceAdd, Nat.choose_one_right, Nat.choose_self, baryAlgShiftedNum_succ,
      baryAlgShiftedDen_succ, baryAlgShiftedDen_zero, baryShiftedDen_def, baryExclDen_def,
      baryAlgExclNum_def, baryAlgExclDen_def, baryPoleInvTerm_zero, baryPoleInvTerm_succ,
      herase2, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]; norm_num [z, f, w, ζ]
  have halg_node0 : baryDerivAlg z f w (z 1) 0 = 1 := by
    rw [baryDerivAlg_zero, hc_node, baryAlgShiftedNum_zero, baryAlgShiftedDen_zero,
      baryShiftedNum_self, baryShiftedDen_self]; norm_num [f, w]
  have halg_node1 : baryDerivAlg z f w (z 1) 1 = -7 / 2 := by
    rw [baryDerivAlg_succ (m := 0), hc_node, hIcc1,
      Finset.sum_singleton, Nat.choose_self, Nat.sub_self, halg_node0]
    simp only [Nat.cast_one, one_mul, baryAlgShiftedNum_self_succ, baryAlgShiftedDen_self_succ,
      baryAlgShiftedDen_zero, baryShiftedDen_self, baryAlgExclNum_def, baryAlgExclDen_def,
      baryPoleInvTerm_zero, herase1, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)]
    norm_num [z, f, w]
  have halg_node2 : baryDerivAlg z f w (z 1) 2 = -12 := by
    rw [baryDerivAlg_succ (m := 1), hc_node, hIcc2,
      Finset.sum_pair (by decide), halg_node1, halg_node0]
    simp only [Nat.reduceAdd, Nat.choose_one_right, Nat.choose_self, baryAlgShiftedNum_self_succ,
      baryAlgShiftedDen_self_succ, baryAlgShiftedDen_zero, baryShiftedDen_self,
      baryAlgExclNum_def, baryAlgExclDen_def, baryPoleInvTerm_zero, baryPoleInvTerm_succ,
      herase1, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)]; norm_num [z, f, w]
  exact ⟨hz, hf01, hf12, hw, hζ, hden, hc_off, hc_node, hvec_off, hvec_node,
    halg_off0, halg_off1, halg_off2,
    (baryDerivAlg_eq_iteratedDeriv_of_forall_ne hz hζ hden 0).symm.trans halg_off0,
    (baryDerivAlg_eq_iteratedDeriv_of_forall_ne hz hζ hden 1).symm.trans halg_off1,
    (baryDerivAlg_eq_iteratedDeriv_of_forall_ne hz hζ hden 2).symm.trans halg_off2,
    halg_node0, halg_node1, halg_node2,
    (baryDerivAlg_eq_iteratedDeriv_support hz (hw 1) 0).symm.trans halg_node0,
    (baryDerivAlg_eq_iteratedDeriv_support hz (hw 1) 1).symm.trans halg_node1,
    (baryDerivAlg_eq_iteratedDeriv_support hz (hw 1) 2).symm.trans halg_node2⟩

end Witnesses

end Papers.arxiv_2601_10667
