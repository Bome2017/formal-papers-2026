module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Korsky, "Positive Lower Density for
   Hofstadter's $ab-1$ Problem", arXiv:2608.07910v1, https://arxiv.org/abs/2608.07910v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.Unichain
public import Papers.arxiv_2608_07910.IntervalCoding

import PaperLib.LinearAlgebra.Matrix.NonnegCyclic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Transition Matrices, Irreducibility, Path Telescoping, and Branching Pullbacks

This module formalizes the allowed step relation `IsAllowedStep`, the rational and real
transition matrices $P_\alpha \in \mathbb{Q}^{19 \times 19}$ and $\mathbb{R}^{19 \times 19}$ for
the four multiplier assignments, stochasticity, irreducibility and unichain structure via $K_{19}$,
the telescoping path-weight identity (`\label{eq:telescope}`), and nonemptiness, containment, and
branching disjointness of pullback intervals.

## Main declarations

* `Papers.«arxiv-2608.07910».IsAllowedStep`,
  `Papers.«arxiv-2608.07910».isAllowedStep_iff_stateInterval_subset`: allowed transitions
  $K_j \subseteq T_{a_i^{(\alpha)}}(K_i)$.
* `Papers.«arxiv-2608.07910».transMatrixRat`, `Papers.«arxiv-2608.07910».transMatrix`,
  `Papers.«arxiv-2608.07910».isStochasticMatrix_transMatrix`: transition matrices $P_\alpha$ in
  $\mathbb{Q}$ and $\mathbb{R}$ and row-stochasticity.
* `Papers.«arxiv-2608.07910».hasAccess_transMatrix_from_last`,
  `Papers.«arxiv-2608.07910».hasAccess_transMatrix_to_last`,
  `Papers.«arxiv-2608.07910».isIrreducible_transMatrix`,
  `Papers.«arxiv-2608.07910».isUnichain_transMatrix`: reachability to and from $K_{19}$,
  irreducibility, and unichain property for each $P_\alpha$.
* `Papers.«arxiv-2608.07910».pathMultipliers`,
  `Papers.«arxiv-2608.07910».prod_transMatrix_of_isAllowedStep`,
  `Papers.«arxiv-2608.07910».prod_transMatrix_return_of_isAllowedStep`: recorded step multipliers,
  the telescoping path-weight identity (`\label{eq:telescope}`), and reciprocal-slope return law.
* `Papers.«arxiv-2608.07910».pullback_stateInterval_subset`,
  `Papers.«arxiv-2608.07910».pullback_stateInterval_nonempty`,
  `Papers.«arxiv-2608.07910».disjoint_preimage_affineComp_of_branch`: pullback interval
  containment, nonemptiness, and branching disjointness under shared prefixes.

## Source correspondence

* Section 2 (A Finite Interval Coding): transition matrices $P_\alpha = (p_{i j}^{(\alpha)})$,
  stochasticity, irreducibility via $K_{19}$, and path telescoping `\label{eq:telescope}`.
* Section 4 (Return Paths and Renewal): pullback intervals $J_\gamma = G_\gamma^{-1}(K_{i_r})
  \subseteq K_{i_0}$, nonemptiness, and branching disjointness for inverse images of distinct
  intervals.
-/

@[expose] public section

open scoped BigOperators Matrix
open Finset Function ProbabilityTheory Set

namespace Papers.arxiv_2608_07910

/-! ### 1. Allowed transitions and transition matrices $P_\alpha$ -/

/-- Allowed transition predicate $K_j \subseteq T_{a_i^{(\alpha)}}(K_i)$, equivalently
$j \in [\mathrm{imageLo}(\alpha, i), \mathrm{imageHi}(\alpha, i)]$. -/
def IsAllowedStep (α : Fin 4) (i j : Fin 19) : Prop :=
  j ∈ Finset.Icc (imageLo α i) (imageHi α i)

/-- Definitional equality for `IsAllowedStep`. -/
theorem isAllowedStep_def (α : Fin 4) (i j : Fin 19) :
    IsAllowedStep α i j = (j ∈ Finset.Icc (imageLo α i) (imageHi α i)) :=
  rfl

/-- Unfolding equivalence for `IsAllowedStep`. -/
@[simp, grind =]
theorem isAllowedStep_iff {α : Fin 4} {i j : Fin 19} :
    IsAllowedStep α i j ↔ j ∈ Finset.Icc (imageLo α i) (imageHi α i) :=
  Iff.rfl

/-- Decidability of `IsAllowedStep`. -/
instance instDecidableIsAllowedStep (α : Fin 4) (i j : Fin 19) : Decidable (IsAllowedStep α i j) :=
  inferInstanceAs (Decidable (j ∈ Finset.Icc (imageLo α i) (imageHi α i)))

/-- Equivalence between `IsAllowedStep α i j` and interval inclusion
$K_j \subseteq T_{a_i^{(\alpha)}}(K_i)$. -/
theorem isAllowedStep_iff_stateInterval_subset (α : Fin 4) (i j : Fin 19) :
    IsAllowedStep α i j ↔ stateInterval j ⊆ affineStep (multiplier α i) '' stateInterval i :=
  (stateInterval_subset_image_iff α i j).symm

/-- Rational transition matrix $P_\alpha \in \mathbb{Q}^{19 \times 19}$ with entries
$p_{i j}^{(\alpha)} = |K_j| / (a_i^{(\alpha)} |K_i|)$ for allowed steps and $0$ otherwise. -/
def transMatrixRat (α : Fin 4) : Matrix (Fin 19) (Fin 19) ℚ :=
  Matrix.of fun i j ↦
    if j ∈ Finset.Icc (imageLo α i) (imageHi α i) then
      intervalLen j / ((multiplier α i : ℚ) * intervalLen i)
    else 0

/-- Definitional equality for `transMatrixRat`. -/
theorem transMatrixRat_def (α : Fin 4) :
    transMatrixRat α = Matrix.of fun i j ↦
      if j ∈ Finset.Icc (imageLo α i) (imageHi α i) then
        intervalLen j / ((multiplier α i : ℚ) * intervalLen i)
      else 0 :=
  rfl

/-- Entrywise evaluation of `transMatrixRat`. -/
@[simp, grind =]
theorem transMatrixRat_apply (α : Fin 4) (i j : Fin 19) :
    transMatrixRat α i j =
      if j ∈ Finset.Icc (imageLo α i) (imageHi α i) then
        intervalLen j / ((multiplier α i : ℚ) * intervalLen i)
      else 0 :=
  rfl

/-- Real transition matrix $P_\alpha \in \mathbb{R}^{19 \times 19}$ coerced entrywise from
`transMatrixRat α`. -/
noncomputable def transMatrix (α : Fin 4) : Matrix (Fin 19) (Fin 19) ℝ :=
  Matrix.of fun i j ↦ (transMatrixRat α i j : ℝ)

/-- Definitional equality for `transMatrix`. -/
theorem transMatrix_def (α : Fin 4) :
    transMatrix α = Matrix.of fun i j ↦ (transMatrixRat α i j : ℝ) :=
  rfl

/-- Entrywise evaluation of `transMatrix`. -/
@[simp, grind =]
theorem transMatrix_apply (α : Fin 4) (i j : Fin 19) :
    transMatrix α i j = (transMatrixRat α i j : ℝ) :=
  rfl

/-- Every entry of `transMatrixRat α` is nonnegative. -/
theorem transMatrixRat_nonneg (α : Fin 4) (i j : Fin 19) : 0 ≤ transMatrixRat α i j := by
  rw [transMatrixRat_apply]
  split_ifs
  · exact div_nonneg (intervalLen_pos j).le
      (mul_nonneg (Nat.cast_nonneg _) (intervalLen_pos i).le)
  · exact le_rfl

/-- Every entry of `transMatrix α` is nonnegative. -/
theorem transMatrix_nonneg (α : Fin 4) (i j : Fin 19) : 0 ≤ transMatrix α i j := by
  rw [transMatrix_apply]
  exact Rat.cast_nonneg.mpr (transMatrixRat_nonneg α i j)

/-- Formula for `transMatrix α i j` on an allowed transition. -/
theorem transMatrix_eq_of_isAllowedStep {α : Fin 4} {i j : Fin 19} (h : IsAllowedStep α i j) :
    transMatrix α i j = intervalLenReal j / ((multiplier α i : ℝ) * intervalLenReal i) := by
  rw [isAllowedStep_iff] at h
  rw [transMatrix_apply, transMatrixRat_apply]
  simp only [h, ↓reduceIte]
  simp [intervalLenReal_def]

/-- Formula for `transMatrix α i j` when `j ∈ Finset.Icc (imageLo α i) (imageHi α i)`. -/
theorem transMatrix_eq_of_mem_Icc {α : Fin 4} {i j : Fin 19}
    (h : j ∈ Finset.Icc (imageLo α i) (imageHi α i)) :
    transMatrix α i j = intervalLenReal j / ((multiplier α i : ℝ) * intervalLenReal i) :=
  transMatrix_eq_of_isAllowedStep h

/-- An entry of `transMatrixRat α` is strictly positive if and only if the step is allowed. -/
theorem transMatrixRat_pos_iff (α : Fin 4) (i j : Fin 19) :
    0 < transMatrixRat α i j ↔ IsAllowedStep α i j := by
  rw [transMatrixRat_apply, isAllowedStep_iff]
  split_ifs with h
  · simp only [h, iff_true]
    exact div_pos (intervalLen_pos j)
      (mul_pos (Nat.cast_pos.mpr (multiplier_pos α i)) (intervalLen_pos i))
  · simp [h]

/-- An entry of `transMatrix α` is strictly positive if and only if the step is allowed. -/
theorem transMatrix_pos_iff (α : Fin 4) (i j : Fin 19) :
    0 < transMatrix α i j ↔ IsAllowedStep α i j := by
  rw [transMatrix_apply, Rat.cast_pos, transMatrixRat_pos_iff]

/-- Every row of `transMatrixRat α` sums to $1$ in `ℚ`. -/
theorem sum_transMatrixRat_row (α : Fin 4) (i : Fin 19) :
    ∑ j : Fin 19, transMatrixRat α i j = 1 := by
  simp only [transMatrixRat_apply]
  rw [← Finset.sum_filter]
  have hfilter :
      Finset.univ.filter (fun j ↦ j ∈ Finset.Icc (imageLo α i) (imageHi α i)) =
        Finset.Icc (imageLo α i) (imageHi α i) := by
    ext j
    simp
  rw [hfilter, ← Finset.sum_div, sum_Icc_intervalLen (imageLo_le_imageHi α i)]
  have hlo := multiplier_mul_endpoint_castSucc_sub_one α i
  have hhi := multiplier_mul_endpoint_succ_sub_one α i
  have hnum :
      endpoint (imageHi α i).succ - endpoint (imageLo α i).castSucc =
        (multiplier α i : ℚ) * intervalLen i := by
    rw [intervalLen_def]
    linarith
  have hden : (multiplier α i : ℚ) * intervalLen i ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (multiplier_pos α i).ne') (intervalLen_pos i).ne'
  rw [hnum, div_self hden]

/-- Every row of `transMatrix α` sums to $1$ in `ℝ`. -/
theorem sum_transMatrix_row (α : Fin 4) (i : Fin 19) :
    ∑ j : Fin 19, transMatrix α i j = 1 := by
  simp_rw [transMatrix_apply, ← Rat.cast_sum, sum_transMatrixRat_row, Rat.cast_one]

/-- Each transition matrix `transMatrix α` is row-stochastic. -/
theorem isStochasticMatrix_transMatrix (α : Fin 4) : IsStochasticMatrix (transMatrix α) :=
  ⟨transMatrix_nonneg α, sum_transMatrix_row α⟩

/-! ### 2. Irreducibility and unichain structure via $K_{19}$ -/

private def isAllowedStepBool (α : Fin 4) (i j : Fin 19) : Bool :=
  decide ((imageLo α i).val ≤ j.val ∧ j.val ≤ (imageHi α i).val)

private theorem isAllowedStepBool_eq_true_iff (α : Fin 4) (i j : Fin 19) :
    isAllowedStepBool α i j = true ↔ IsAllowedStep α i j := by
  rw [isAllowedStepBool, isAllowedStep_iff, decide_eq_true_eq, Finset.mem_Icc,
    Fin.le_iff_val_le_val, Fin.le_iff_val_le_val]

private def validChain (α : Fin 4) : List (Fin 19) → Fin 19 → Fin 19 → Bool
  | [], i, j => isAllowedStepBool α i j
  | k :: ks, i, j => isAllowedStepBool α i k && validChain α ks k j

private theorem hasAccess_of_validChain {α : Fin 4} :
    ∀ {ks : List (Fin 19)} {i j : Fin 19},
      validChain α ks i j = true → Matrix.HasAccess (transMatrix α) i j
  | [], i, j, h => by
    have hij : IsAllowedStep α i j := (isAllowedStepBool_eq_true_iff α i j).mp h
    exact Matrix.hasAccess_of_pos ((transMatrix_pos_iff α i j).mpr hij)
  | k :: ks, i, j, h => by
    rw [validChain, Bool.and_eq_true] at h
    have hik_step : IsAllowedStep α i k := (isAllowedStepBool_eq_true_iff α i k).mp h.1
    have hik : Matrix.HasAccess (transMatrix α) i k :=
      Matrix.hasAccess_of_pos ((transMatrix_pos_iff α i k).mpr hik_step)
    exact hik.trans (transMatrix_nonneg α) (hasAccess_of_validChain h.2)

private def fromLastIntermediates (i : Fin 19) : List (Fin 19) :=
  match i.val with
  | 0 | 1 | 2 | 3 => [15, 9, 4]
  | 4 => [15, 9]
  | 5 | 6 => [15, 10]
  | 7 | 8 => [16, 11]
  | 9 | 10 => [15]
  | 11 | 12 => [16]
  | 13 | 14 => [17]
  | _ => []

private def toLastIntermediates (α : Fin 4) (i : Fin 19) : List (Fin 19) :=
  if α = 1 ∧ i = 1 then [3]
  else if α = 2 ∧ i = 7 then [2, 8, 3]
  else if α = 3 ∧ i = 12 then [2, 8, 3]
  else if α = 3 ∧ i = 13 then [3]
  else
    match i.val with
    | 0 | 6 | 12 | 17 => [14, 8, 3]
    | 2 | 11 | 14 => [8, 3]
    | 4 | 8 => [3]
    | 5 | 16 => [11, 8, 3]
    | 9 => [4, 3]
    | 10 => [6, 14, 8, 3]
    | 15 => [9, 4, 3]
    | _ => []

/-- State $K_{19}$ (`⟨18, _⟩`) reaches every state under every assignment $\alpha$. -/
theorem hasAccess_transMatrix_from_last (α : Fin 4) (i : Fin 19) :
    Matrix.HasAccess (transMatrix α) ⟨18, by omega⟩ i := by
  have hvalid : ∀ β : Fin 4, ∀ j : Fin 19,
      validChain β (fromLastIntermediates j) ⟨18, by omega⟩ j = true := by
    decide
  exact hasAccess_of_validChain (hvalid α i)

/-- Every state reaches $K_{19}$ (`⟨18, _⟩`) under every assignment $\alpha$. -/
theorem hasAccess_transMatrix_to_last (α : Fin 4) (i : Fin 19) :
    Matrix.HasAccess (transMatrix α) i ⟨18, by omega⟩ := by
  have hvalid : ∀ β : Fin 4, ∀ j : Fin 19,
      validChain β (toLastIntermediates β j) j ⟨18, by omega⟩ = true := by
    decide
  exact hasAccess_of_validChain (hvalid α i)

/-- Each transition matrix $P_\alpha$ is irreducible (`Matrix.IsIrreducible`). -/
theorem isIrreducible_transMatrix (α : Fin 4) : (transMatrix α).IsIrreducible := by
  rw [Matrix.isIrreducible_iff_forall_hasAccess (transMatrix_nonneg α)]
  intro i j
  exact (hasAccess_transMatrix_to_last α i).trans (transMatrix_nonneg α)
    (hasAccess_transMatrix_from_last α j)

/-- Each transition matrix $P_\alpha$ is a unichain (`Matrix.IsUnichain`). -/
theorem isUnichain_transMatrix (α : Fin 4) : (transMatrix α).IsUnichain :=
  (isIrreducible_transMatrix α).isUnichain (isStochasticMatrix_transMatrix α)

/-! ### 3. Recorded multipliers, path telescoping, and branching pullbacks -/

/-- List of multipliers `[a₀, ..., aᵣ₋₁]` recorded along a path of `r` steps with states
`states : Fin (r + 1) → Fin 19` and assignments `alphas : Fin r → Fin 4`. -/
def pathMultipliers {r : ℕ} (states : Fin (r + 1) → Fin 19) (alphas : Fin r → Fin 4) : List ℕ :=
  List.ofFn fun t : Fin r ↦ multiplier (alphas t) (states t.castSucc)

/-- Definitional equality for `pathMultipliers`. -/
theorem pathMultipliers_def {r : ℕ} (states : Fin (r + 1) → Fin 19) (alphas : Fin r → Fin 4) :
    pathMultipliers states alphas =
      List.ofFn fun t : Fin r ↦ multiplier (alphas t) (states t.castSucc) :=
  rfl

/-- Length of `pathMultipliers states alphas` equals `r`. -/
@[simp, grind =]
theorem pathMultipliers_length {r : ℕ} (states : Fin (r + 1) → Fin 19) (alphas : Fin r → Fin 4) :
    (pathMultipliers states alphas).length = r := by
  simp [pathMultipliers_def]

/-- Zero-step evaluation of `pathMultipliers`. -/
@[simp, grind =]
theorem pathMultipliers_zero (states : Fin 1 → Fin 19) (alphas : Fin 0 → Fin 4) :
    pathMultipliers states alphas = [] := by
  simp [pathMultipliers_def]

/-- Step-one unrolling of `pathMultipliers` on `r + 1` steps. -/
theorem pathMultipliers_succ {r : ℕ} (states : Fin (r + 2) → Fin 19)
    (alphas : Fin (r + 1) → Fin 4) :
    pathMultipliers states alphas =
      multiplier (alphas 0) (states 0) ::
        pathMultipliers (fun k ↦ states k.succ) (fun t ↦ alphas t.succ) := by
  simp only [pathMultipliers_def, List.ofFn_succ, Fin.castSucc_zero, Fin.succ_castSucc]

/-- Product of `pathMultipliers` cast to `ℝ` equals the `Fin r` product of step multipliers. -/
theorem coe_real_pathMultipliers_prod {r : ℕ} (states : Fin (r + 1) → Fin 19)
    (alphas : Fin r → Fin 4) :
    ((pathMultipliers states alphas).prod : ℝ) =
      ∏ t : Fin r, (multiplier (alphas t) (states t.castSucc) : ℝ) := by
  rw [pathMultipliers_def, List.prod_ofFn, Nat.cast_prod]

/-- Every multiplier in `pathMultipliers states alphas` is an allowed multiplier in
`{2, 3, 5, 9, 14}`. -/
theorem forall_isAllowedMultiplier_pathMultipliers {r : ℕ} (states : Fin (r + 1) → Fin 19)
    (alphas : Fin r → Fin 4) :
    ∀ a ∈ pathMultipliers states alphas, isAllowedMultiplier a := by
  intro a ha
  rw [pathMultipliers_def, List.mem_ofFn] at ha
  obtain ⟨t, rfl⟩ := ha
  exact isAllowedMultiplier_multiplier (alphas t) (states t.castSucc)

/-- **Telescoping path-weight identity.** For any allowed `r`-step path `(i₀, ..., iᵣ)` with
stepwise assignments `alphas : Fin r → Fin 4`, the product of transition probabilities equals
$(|K_{i_r}| / |K_{i_0}|) \cdot (a_0 \cdots a_{r - 1})^{-1}$. -/
theorem prod_transMatrix_of_isAllowedStep {r : ℕ} (states : Fin (r + 1) → Fin 19)
    (alphas : Fin r → Fin 4)
    (hpath : ∀ t : Fin r, IsAllowedStep (alphas t) (states t.castSucc) (states t.succ)) :
    ∏ t : Fin r, transMatrix (alphas t) (states t.castSucc) (states t.succ) =
      (intervalLenReal (states (Fin.last r)) / intervalLenReal (states 0)) *
        (∏ t : Fin r, (multiplier (alphas t) (states t.castSucc) : ℝ))⁻¹ := by
  induction r with
  | zero =>
    have h0 : intervalLenReal (states 0) ≠ 0 := (intervalLenReal_pos (states 0)).ne'
    simp [Fin.last_zero, div_self h0]
  | succ r ih =>
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    let states' : Fin (r + 1) → Fin 19 := fun k ↦ states k.castSucc
    let alphas' : Fin r → Fin 4 := fun t ↦ alphas t.castSucc
    have hpath' : ∀ t : Fin r, IsAllowedStep (alphas' t) (states' t.castSucc) (states' t.succ) :=
      fun t ↦ by
        change IsAllowedStep (alphas t.castSucc) (states t.castSucc.castSucc)
          (states t.succ.castSucc)
        rw [← Fin.succ_castSucc]
        exact hpath t.castSucc
    have hprev :
        ∏ t : Fin r,
            transMatrix (alphas t.castSucc) (states t.castSucc.castSucc)
              (states t.castSucc.succ) =
          (intervalLenReal (states (Fin.last r).castSucc) / intervalLenReal (states 0)) *
            (∏ t : Fin r, (multiplier (alphas t.castSucc) (states t.castSucc.castSucc) : ℝ))⁻¹ :=
      by simpa [states', alphas'] using ih states' alphas' hpath'
    have hlast :
        transMatrix (alphas (Fin.last r)) (states (Fin.last r).castSucc)
            (states (Fin.last r).succ) =
          intervalLenReal (states (Fin.last (r + 1))) /
            ((multiplier (alphas (Fin.last r)) (states (Fin.last r).castSucc) : ℝ) *
              intervalLenReal (states (Fin.last r).castSucc)) := by
      rw [transMatrix_eq_of_isAllowedStep (hpath (Fin.last r)), Fin.succ_last]
    have hmid_ne : intervalLenReal (states (Fin.last r).castSucc) ≠ 0 :=
      (intervalLenReal_pos _).ne'
    have h0_ne : intervalLenReal (states 0) ≠ 0 := (intervalLenReal_pos _).ne'
    have hmul_ne : (multiplier (alphas (Fin.last r)) (states (Fin.last r).castSucc) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (multiplier_pos _ _).ne'
    rw [hprev, hlast, mul_inv]
    field_simp [hmid_ne, h0_ne, hmul_ne]

/-- **Return-path reciprocal-slope identity.** When an allowed path returns to its initial interval
`states (Fin.last r) = states 0`, the product of transition probabilities equals the reciprocal of
the accumulated slope. -/
theorem prod_transMatrix_return_of_isAllowedStep {r : ℕ} (states : Fin (r + 1) → Fin 19)
    (alphas : Fin r → Fin 4)
    (hpath : ∀ t : Fin r, IsAllowedStep (alphas t) (states t.castSucc) (states t.succ))
    (hret : states (Fin.last r) = states 0) :
    ∏ t : Fin r, transMatrix (alphas t) (states t.castSucc) (states t.succ) =
      (∏ t : Fin r, (multiplier (alphas t) (states t.castSucc) : ℝ))⁻¹ := by
  rw [prod_transMatrix_of_isAllowedStep states alphas hpath, hret,
    div_self (intervalLenReal_pos (states 0)).ne', one_mul]

/-- Return-path reciprocal-slope identity expressed via `(pathMultipliers states alphas).prod`. -/
theorem prod_transMatrix_return_eq_inv_pathMultipliers_prod {r : ℕ}
    (states : Fin (r + 1) → Fin 19) (alphas : Fin r → Fin 4)
    (hpath : ∀ t : Fin r, IsAllowedStep (alphas t) (states t.castSucc) (states t.succ))
    (hret : states (Fin.last r) = states 0) :
    ∏ t : Fin r, transMatrix (alphas t) (states t.castSucc) (states t.succ) =
      ((pathMultipliers states alphas).prod : ℝ)⁻¹ := by
  rw [prod_transMatrix_return_of_isAllowedStep states alphas hpath hret,
    coe_real_pathMultipliers_prod]

/-- For any allowed path `(states, alphas)`, the pullback interval
$J_\gamma = G_\gamma^{-1}(K_{i_r})$ is contained in the initial interval $K_{i_0}$. -/
theorem pullback_stateInterval_subset {r : ℕ} (states : Fin (r + 1) → Fin 19)
    (alphas : Fin r → Fin 4)
    (hpath : ∀ t : Fin r, IsAllowedStep (alphas t) (states t.castSucc) (states t.succ)) :
    affineComp (pathMultipliers states alphas) ⁻¹' stateInterval (states (Fin.last r)) ⊆
      stateInterval (states 0) := by
  induction r with
  | zero => simp [Fin.last_zero]
  | succ r ih =>
    rw [pathMultipliers_succ, preimage_affineComp_cons (multiplier_pos (alphas 0) (states 0))]
    let states' : Fin (r + 1) → Fin 19 := fun k ↦ states k.succ
    let alphas' : Fin r → Fin 4 := fun t ↦ alphas t.succ
    have hpath' : ∀ t : Fin r, IsAllowedStep (alphas' t) (states' t.castSucc) (states' t.succ) :=
      fun t ↦ by
        change IsAllowedStep (alphas t.succ) (states t.castSucc.succ) (states t.succ.succ)
        rw [Fin.succ_castSucc]
        exact hpath t.succ
    have hlast : states (Fin.last (r + 1)) = states' (Fin.last r) := by
      simp [states', Fin.succ_last]
    rw [hlast]
    have h0 :
        states 1 ∈ Finset.Icc (imageLo (alphas 0) (states 0)) (imageHi (alphas 0) (states 0)) :=
      isAllowedStep_iff.mp (hpath 0)
    exact (Set.image_mono (ih states' alphas' hpath')).trans (invStep_image_stateInterval_subset h0)

/-- For any allowed path `(states, alphas)`, the pullback interval
$J_\gamma = G_\gamma^{-1}(K_{i_r})$ is nonempty. -/
theorem pullback_stateInterval_nonempty {r : ℕ} (states : Fin (r + 1) → Fin 19)
    (alphas : Fin r → Fin 4)
    (hpath : ∀ t : Fin r, IsAllowedStep (alphas t) (states t.castSucc) (states t.succ)) :
    (affineComp (pathMultipliers states alphas) ⁻¹'
      stateInterval (states (Fin.last r))).Nonempty := by
  induction r with
  | zero => simpa [Fin.last_zero] using stateInterval_nonempty (states 0)
  | succ r ih =>
    rw [pathMultipliers_succ, preimage_affineComp_cons (multiplier_pos (alphas 0) (states 0))]
    let states' : Fin (r + 1) → Fin 19 := fun k ↦ states k.succ
    let alphas' : Fin r → Fin 4 := fun t ↦ alphas t.succ
    have hpath' : ∀ t : Fin r, IsAllowedStep (alphas' t) (states' t.castSucc) (states' t.succ) :=
      fun t ↦ by
        change IsAllowedStep (alphas t.succ) (states t.castSucc.succ) (states t.succ.succ)
        rw [Fin.succ_castSucc]
        exact hpath t.succ
    have hlast : states (Fin.last (r + 1)) = states' (Fin.last r) := by
      simp [states', Fin.succ_last]
    rw [hlast]
    exact (ih states' alphas' hpath').image _

/-- **Branching disjointness of pullback sets.** When two multiplier compositions share an initial
prefix `pref` and next multiplier `a > 0`, while their remaining suffix pullbacks `s₁ ⊆ K_j` and
`s₂ ⊆ K_{j'}` lie in distinct state intervals `j ≠ j'`, their pullbacks under `pref ++ a :: tail₁`
and `pref ++ a :: tail₂` are disjoint. -/
theorem disjoint_preimage_affineComp_of_branch {pref tail₁ tail₂ : List ℕ} {a : ℕ} (ha : 0 < a)
    {j j' : Fin 19} (hne : j ≠ j') {u₁ u₂ : Set ℝ}
    (hu₁ : affineComp tail₁ ⁻¹' u₁ ⊆ stateInterval j)
    (hu₂ : affineComp tail₂ ⁻¹' u₂ ⊆ stateInterval j') :
    Disjoint (affineComp (pref ++ a :: tail₁) ⁻¹' u₁)
      (affineComp (pref ++ a :: tail₂) ⁻¹' u₂) := by
  rw [preimage_affineComp_append, preimage_affineComp_append, preimage_affineComp_cons ha,
    preimage_affineComp_cons ha]
  exact ((disjoint_invStep_stateInterval ha hne).preimage (affineComp pref)).mono
    (Set.preimage_mono (Set.image_mono hu₁)) (Set.preimage_mono (Set.image_mono hu₂))

end Papers.arxiv_2608_07910
