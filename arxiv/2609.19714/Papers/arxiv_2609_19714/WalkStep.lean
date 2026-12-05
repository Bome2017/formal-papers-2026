module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dylan J. Altschuler, "Improved Algorithms
   for Beck--Fiala with Bounded Sets", arXiv:2609.19714 (v1), https://arxiv.org/abs/2609.19714.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Discrepancy.SdpCovariance
public import Papers.arxiv_2609_19714.WalkDefs
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Partial-Rounding Random Walk Step Distribution and Batch Update

This module constructs the single-step covariance distribution and state transition of Algorithm 1
(`alg:partial`) in Section 3.2 of Dylan J. Altschuler's paper *"Improved Algorithms for Beck--Fiala
with Bounded Sets"*:

1. **Covariance step (`walkCovPMF`)**: instantiates `Discrepancy.exists_pmf_covariance_tenth`
   on the active coordinates `st.alive` with forbidden subspace `W` spanned by `x_S`, large rows
   `(a_i)_S`, and terminal gradients `u_i`, verifying `dim W ≤ |S|/10` and `∑ m_l / α_l ≤ |S|/10`,
   together with unit-norm, orthogonality, zero-mean, coordinate-covariance, and row-covariance
   inequalities.
2. **Algorithm 1 transition (`walkForLoop`, `walkBatchUpdate`, `walkStepPMF`, `iterWalkPMF`)**:
   models the sequential `for`-loop over threshold crossings `𝒬` in increasing row order, proves
   exact equivalence with the batch level/column-freezing update (`walkForLoop_eq_batch`), and
   defines the single-step and `t`-step distributions `walkStepPMF` and `iterWalkPMF`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2609_19714

/-! ### Finite-Support `PMF` Expectation Helpers -/

section PMFFiniteSupport

/-- When `μ.support ⊆ s`, a `tsum` weighted by `(μ a).toReal` reduces to a finite sum over `s`.
-/
theorem tsum_eq_sum_of_support_subset {α : Type*} (μ : PMF α) {s : Finset α}
    (hs : μ.support ⊆ (s : Set α)) (g : α → ℝ) :
    ∑' a : α, (μ a).toReal * g a = ∑ a ∈ s, (μ a).toReal * g a := by
  refine tsum_eq_sum fun a ha ↦ ?_
  have hnot : a ∉ μ.support := fun hm ↦ ha (Finset.mem_coe.mp (hs hm))
  rw [PMF.mem_support_iff, not_not] at hnot
  simp [hnot]

/-- Change of variables for `PMF.map` when the underlying `PMF` has finite support. -/
theorem tsum_map_of_support_finite {α β : Type*} (μ : PMF α) (hfin : μ.support.Finite)
    (f : α → β) (g : β → ℝ) :
    ∑' b : β, ((μ.map f) b).toReal * g b = ∑' a : α, (μ a).toReal * g (f a) := by
  classical
  let s : Finset α := hfin.toFinset
  have hs : μ.support ⊆ (s : Set α) := fun a ha ↦ by
    simpa [s] using ha
  have hs_map : (μ.map f).support ⊆ ((s.image f : Finset β) : Set β) := by
    intro b hb
    rw [PMF.mem_support_map_iff] at hb
    rcases hb with ⟨a, ha, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem f (hs ha))
  rw [tsum_eq_sum_of_support_subset (μ.map f) hs_map,
    tsum_eq_sum_of_support_subset μ hs]
  have hpoint : ∀ b : β, ((μ.map f) b).toReal =
      ∑ a ∈ s, if b = f a then (μ a).toReal else 0 := by
    intro b
    rw [PMF.map_apply]
    have hts : (∑' a : α, if b = f a then μ a else 0) =
        ∑ a ∈ s, if b = f a then μ a else 0 := by
      refine tsum_eq_sum fun a ha ↦ ?_
      have hnot : a ∉ μ.support := fun hm ↦ ha (Finset.mem_coe.mp (hs hm))
      rw [PMF.mem_support_iff, not_not] at hnot
      simp [hnot]
    rw [hts, ENNReal.toReal_sum (fun a _ ↦ by
      split_ifs
      · exact PMF.apply_ne_top μ a
      · exact ENNReal.zero_ne_top)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs <;> simp
  simp_rw [hpoint, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hif : ∀ b : β, (if b = f a then (μ a).toReal else 0) * g b =
      if b = f a then (μ a).toReal * g (f a) else 0 := fun b ↦ by
    split_ifs with h
    · rw [h]
    · simp
  simp_rw [hif]
  rw [Finset.sum_ite_eq']
  simp [Finset.mem_image_of_mem f ha]

end PMFFiniteSupport

/-! ### Active-Coordinate Extension and Covariance Sampling `PMF` -/

section WalkCovarianceStep

/-- Extend a vector `v : { j : Fin n // j ∈ S } → ℝ` by zero outside `S`. -/
def extendAlive {n : ℕ} (S : Finset (Fin n)) (v : { j : Fin n // j ∈ S } → ℝ) (j : Fin n) : ℝ :=
  if hj : j ∈ S then v ⟨j, hj⟩ else 0

/-- Definitional formula for `extendAlive`. -/
theorem extendAlive_def {n : ℕ} (S : Finset (Fin n)) (v : { j : Fin n // j ∈ S } → ℝ) :
    extendAlive S v = fun j ↦ if hj : j ∈ S then v ⟨j, hj⟩ else 0 := by rfl

/-- Entry evaluation for `extendAlive`. -/
@[simp]
theorem extendAlive_apply {n : ℕ} (S : Finset (Fin n)) (v : { j : Fin n // j ∈ S } → ℝ)
    (j : Fin n) :
    extendAlive S v j = if hj : j ∈ S then v ⟨j, hj⟩ else 0 := by rfl

/-- Coordinates outside `S` are zero under `extendAlive S v`. -/
theorem extendAlive_eq_zero_of_notMem {n : ℕ} {S : Finset (Fin n)}
    (v : { j : Fin n // j ∈ S } → ℝ) {j : Fin n} (hj : j ∉ S) :
    extendAlive S v j = 0 := by simp [hj]

/-- Inner product with `extendAlive S v` reduces to the restricted dot product on `S`. -/
theorem dotProduct_extendAlive {n : ℕ} (S : Finset (Fin n)) (a : Fin n → ℝ)
    (v : { j : Fin n // j ∈ S } → ℝ) :
    a ⬝ᵥ extendAlive S v = (fun j : { j : Fin n // j ∈ S } ↦ a j.1) ⬝ᵥ v := by
  classical
  simp only [dotProduct]
  rw [← Finset.sum_sdiff (Finset.subset_univ S)]
  have hzero : ∑ j ∈ Finset.univ \ S, a j * extendAlive S v j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by simp [extendAlive_apply, (Finset.mem_sdiff.mp hj).2]
  rw [hzero, zero_add, ← Finset.sum_coe_sort S]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [extendAlive_apply, j.2]

/-- Squared norm of `extendAlive S v` equals `v ⬝ᵥ v`. -/
theorem dotProduct_self_extendAlive {n : ℕ} (S : Finset (Fin n))
    (v : { j : Fin n // j ∈ S } → ℝ) :
    extendAlive S v ⬝ᵥ extendAlive S v = v ⬝ᵥ v := by
  rw [dotProduct_extendAlive]
  simp only [dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [extendAlive_apply, j.2]

/-- Preconditions ensuring that Algorithm 1 can invoke the tenth-space SDP covariance lemma
at state `st`. -/
def WalkCovPrecond {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b : ℝ) (st : WalkState m n) : Prop :=
  0 < d ∧ 0 < b ∧ b ≤ d ∧
  (∀ j : Fin n, absColSum A j ≤ d) ∧
  100 < st.alive.card ∧
  (∀ j ∈ st.alive, ∀ l : ℕ, 1 ≤ l → l ≤ walkL d b + 1 →
    ∑ i ∈ Finset.univ.filter (fun i ↦ l ≤ st.level i), |signedRows A i j| ≤ walkK d l)

/-- Definitional formula for `WalkCovPrecond`. -/
theorem walkCovPrecond_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b : ℝ) (st : WalkState m n) :
    WalkCovPrecond A d b st = (
      0 < d ∧ 0 < b ∧ b ≤ d ∧
      (∀ j : Fin n, absColSum A j ≤ d) ∧
      100 < st.alive.card ∧
      (∀ j ∈ st.alive, ∀ l : ℕ, 1 ≤ l → l ≤ walkL d b + 1 →
        ∑ i ∈ Finset.univ.filter (fun i ↦ l ≤ st.level i), |signedRows A i j| ≤ walkK d l)) := by
  rfl

private theorem sum_rowSize_filter_level_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b : ℝ} {st : WalkState m n}
    (hd_col : ∀ j : Fin n, absColSum A j ≤ d)
    (hbudget : ∀ j ∈ st.alive, ∀ l : ℕ, 1 ≤ l → l ≤ walkL d b + 1 →
      ∑ i ∈ Finset.univ.filter (fun i ↦ l ≤ st.level i), |signedRows A i j| ≤ walkK d l)
    {l : ℕ} (hl : l ≤ walkL d b + 1) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) ↦ l ≤ st.level i), rowSize A st.alive i ≤
      (st.alive.card : ℝ) * walkK d l := by
  rw [sum_rowSize_eq_sum_col]
  calc ∑ j ∈ st.alive, ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) ↦ l ≤ st.level i),
          |signedRows A i j|
      ≤ ∑ _j ∈ st.alive, walkK d l := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rcases Nat.eq_zero_or_pos l with rfl | hl1
        · rw [walkK_zero]
          calc ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) ↦ 0 ≤ st.level i),
                  |signedRows A i j|
              ≤ ∑ i : Fin (2 * m), |signedRows A i j| :=
                Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _
            _ ≤ 2 * d := sum_abs_signedRows_le hd_col j
        · exact hbudget j hj l hl1 hl
    _ = (st.alive.card : ℝ) * walkK d l := by simp

/-- Generators of the forbidden subspace `W` in Algorithm 1: `x_S`, large rows `(a_i)_S`, and
terminal row gradients `(u_i)_S`. -/
noncomputable def walkForbiddenSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b : ℝ) (st : WalkState m n) :
    Set (EuclideanSpace ℝ { j : Fin n // j ∈ st.alive }) :=
  let ι := { j : Fin n // j ∈ st.alive }
  let xVec : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun j : ι ↦ st.x j.1)
  let sH : Set (EuclideanSpace ℝ ι) :=
    (fun i ↦ WithLp.toLp 2 (fun j : ι ↦ signedRows A i j.1)) ''
      (largeRows A d b st : Set (Fin (2 * m)))
  let sT : Set (EuclideanSpace ℝ ι) :=
    (fun i ↦ WithLp.toLp 2 (fun j : ι ↦ rowGrad A d b st i j.1)) ''
      (terminalRows A d b st : Set (Fin (2 * m)))
  insert xVec (sH ∪ sT)

/-- Forbidden subspace `W ⊆ ℝ^S` spanned by `x_S`, large rows, and terminal gradients. -/
noncomputable def walkForbiddenSubspace {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b : ℝ) (st : WalkState m n) :
    Submodule ℝ (EuclideanSpace ℝ { j : Fin n // j ∈ st.alive }) :=
  Submodule.span ℝ (walkForbiddenSet A d b st)

private lemma walkForbiddenSet_finite {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b : ℝ) (st : WalkState m n) :
    (walkForbiddenSet A d b st).Finite :=
  (((largeRows A d b st).finite_toSet.image _).union
    ((terminalRows A d b st).finite_toSet.image _)).insert _

private lemma ncard_walkForbiddenSet_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b : ℝ) (st : WalkState m n) :
    (walkForbiddenSet A d b st).ncard ≤
      1 + (largeRows A d b st).card + (terminalRows A d b st).card := by
  let ι := { j : Fin n // j ∈ st.alive }
  let xVec : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun j : ι ↦ st.x j.1)
  let fH : Fin (2 * m) → EuclideanSpace ℝ ι :=
    fun i ↦ WithLp.toLp 2 (fun j : ι ↦ signedRows A i j.1)
  let fT : Fin (2 * m) → EuclideanSpace ℝ ι :=
    fun i ↦ WithLp.toLp 2 (fun j : ι ↦ rowGrad A d b st i j.1)
  have h1 : (insert xVec (fH '' (largeRows A d b st : Set _) ∪
      fT '' (terminalRows A d b st : Set _))).ncard ≤
      (fH '' (largeRows A d b st : Set _) ∪
        fT '' (terminalRows A d b st : Set _)).ncard + 1 :=
    Set.ncard_insert_le _ _
  have h2 : (fH '' (largeRows A d b st : Set _) ∪
      fT '' (terminalRows A d b st : Set _)).ncard ≤
      (fH '' (largeRows A d b st : Set _)).ncard +
        (fT '' (terminalRows A d b st : Set _)).ncard :=
    Set.ncard_union_le _ _
  have h3 : (fH '' (largeRows A d b st : Set _)).ncard ≤ (largeRows A d b st).card := by
    simpa [Set.ncard_coe_finset] using
      Set.ncard_image_le (f := fH) (largeRows A d b st).finite_toSet
  have h4 : (fT '' (terminalRows A d b st : Set _)).ncard ≤ (terminalRows A d b st).card := by
    simpa [Set.ncard_coe_finset] using
      Set.ncard_image_le (f := fT) (terminalRows A d b st).finite_toSet
  dsimp only [walkForbiddenSet]
  calc (insert _ _ : Set (EuclideanSpace ℝ ι)).ncard
      ≤ _ + 1 := h1
    _ ≤ ((fH '' (largeRows A d b st : Set _)).ncard +
          (fT '' (terminalRows A d b st : Set _)).ncard) + 1 := Nat.succ_le_succ h2
    _ ≤ ((largeRows A d b st).card + (terminalRows A d b st).card) + 1 :=
        Nat.succ_le_succ (Nat.add_le_add h3 h4)
    _ = 1 + (largeRows A d b st).card + (terminalRows A d b st).card := by ring

private lemma sum_inv_two_pow_le_two (N : ℕ) :
    ∑ l ∈ Finset.range N, (2 : ℝ)⁻¹ ^ l ≤ 2 := by
  rw [geom_sum_eq (by norm_num : (2 : ℝ)⁻¹ ≠ 1)]
  have hpow : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ N := by positivity
  norm_num; linarith

/-- Existence of the tenth-space SDP covariance `PMF` at state `st` under `WalkCovPrecond`. -/
theorem walkCovPrecond_exists_pmf {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b : ℝ) (st : WalkState m n) (hpre : WalkCovPrecond A d b st) :
    let ι := { j : Fin n // j ∈ st.alive }
    let W := walkForbiddenSubspace A d b st
    let γ := Fin (walkL d b + 1)
    let κ : γ → Type := fun l ↦ { i : Fin (2 * m) // i ∈ mediumRows A d b st l.1 }
    let E : ∀ l : γ, Matrix (κ l) ι ℝ :=
      fun _ ↦ Matrix.of fun i j ↦ rowGrad A d b st i.1 j.1
    let α : γ → ℝ := fun l ↦ walkAlpha d b l.1
    ∃ μ : PMF (ι → ℝ),
      μ.support.Finite ∧
      (∃ s : Finset (ι → ℝ),
        s.card ≤ 2 * Fintype.card ι ∧ μ.support ⊆ (s : Set (ι → ℝ))) ∧
      (∀ v ∈ μ.support, v ⬝ᵥ v = 1) ∧
      (∀ v ∈ μ.support, WithLp.toLp 2 v ∈ Wᗮ) ∧
      (∀ a : ι → ℝ, ∑' v, (μ v).toReal * (a ⬝ᵥ v) = 0) ∧
      (∀ a : ι → ℝ,
        ∑' v, (μ v).toReal * (a ⬝ᵥ v) ^ 2 ≤
          6 * ∑ j : ι, (a j) ^ 2 * ∑' v, (μ v).toReal * (v j) ^ 2) ∧
      (∀ l : γ, ∀ c : κ l → ℝ,
        ∑' v, (μ v).toReal * (∑ i : κ l, c i * (E l i ⬝ᵥ v)) ^ 2 ≤
          α l * ∑ i : κ l, (c i) ^ 2 * ∑' v, (μ v).toReal * (E l i ⬝ᵥ v) ^ 2) := by
  classical
  rcases hpre with ⟨hd, hb, hbd, hd_col, halive, hbudget⟩
  let ι := { j : Fin n // j ∈ st.alive }
  let W := walkForbiddenSubspace A d b st
  let γ := Fin (walkL d b + 1)
  let κ : γ → Type := fun l ↦ { i : Fin (2 * m) // i ∈ mediumRows A d b st l.1 }
  let E : ∀ l : γ, Matrix (κ l) ι ℝ :=
    fun _ ↦ Matrix.of fun i j ↦ rowGrad A d b st i.1 j.1
  let α : γ → ℝ := fun l ↦ walkAlpha d b l.1
  have hcard : Fintype.card ι = st.alive.card := Fintype.card_coe st.alive
  have hh : 1 ≤ Fintype.card ι := by omega
  let h : ℝ := (Fintype.card ι : ℝ)
  have hh_ge : (101 : ℝ) ≤ h := by
    dsimp [h]
    rw [hcard]
    exact_mod_cast halive
  have hh_pos : 0 < h := by linarith
  have hL_fiber : (largeRows A d b st).card =
      ∑ l ∈ Finset.range (walkL d b + 1),
        ((largeRows A d b st).filter fun i ↦ st.level i = l).card := by
    refine Finset.card_eq_sum_card_fiberwise fun i hi ↦ ?_
    rw [Finset.mem_coe, Finset.mem_range]
    exact Nat.lt_succ_of_le ((mem_largeRows_iff A d b st i).mp hi).1
  have hL_each : ∀ l ∈ Finset.range (walkL d b + 1),
      (((largeRows A d b st).filter fun i ↦ st.level i = l).card : ℝ) ≤
        h / (100 * (2 : ℝ) ^ l) := by
    intro l hl
    rw [Finset.mem_range] at hl
    let flt := (largeRows A d b st).filter fun i ↦ st.level i = l
    have hsub : flt ⊆ Finset.univ.filter fun i : Fin (2 * m) ↦ l ≤ st.level i := by
      intro i hi
      simp only [flt, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      omega
    have hH_pos : 0 < walkH d l := walkH_pos hd l
    have hsum_low : (flt.card : ℝ) * walkH d l ≤ ∑ i ∈ flt, rowSize A st.alive i := by
      calc (flt.card : ℝ) * walkH d l = ∑ _i ∈ flt, walkH d l := by simp
        _ ≤ ∑ i ∈ flt, rowSize A st.alive i := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          simp only [flt, Finset.mem_filter, mem_largeRows_iff] at hi
          exact (hi.2.symm ▸ hi.1.2).le
    have hsum_up : ∑ i ∈ flt, rowSize A st.alive i ≤ h * walkK d l := by
      calc ∑ i ∈ flt, rowSize A st.alive i
          ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) ↦ l ≤ st.level i),
              rowSize A st.alive i :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ rowSize_nonneg A _ _
        _ ≤ (st.alive.card : ℝ) * walkK d l :=
            sum_rowSize_filter_level_le hd_col hbudget
              ((Nat.le_of_lt_succ hl).trans (Nat.le_succ _))
        _ = h * walkK d l := by simp [h, hcard]
    have hmul : (flt.card : ℝ) * walkH d l ≤ h * walkK d l := hsum_low.trans hsum_up
    rw [le_div_iff₀ (by positivity)]
    calc (flt.card : ℝ) * (100 * (2 : ℝ) ^ l)
        = (flt.card : ℝ) * (walkH d l / walkK d l) := by
          rw [walkH_def, mul_div_cancel_right₀ _ (walkK_pos hd l).ne']
      _ = ((flt.card : ℝ) * walkH d l) / walkK d l := by ring
      _ ≤ (h * walkK d l) / walkK d l := div_le_div_of_nonneg_right hmul (walkK_pos hd l).le
      _ = h := mul_div_cancel_right₀ _ (walkK_pos hd l).ne'
  have hL_card : ((largeRows A d b st).card : ℝ) ≤ h / 50 := by
    rw [hL_fiber, Nat.cast_sum]
    calc ∑ l ∈ Finset.range (walkL d b + 1),
            (((largeRows A d b st).filter fun i ↦ st.level i = l).card : ℝ)
        ≤ ∑ l ∈ Finset.range (walkL d b + 1), h / (100 * (2 : ℝ) ^ l) :=
          Finset.sum_le_sum hL_each
      _ = (h / 100) * ∑ l ∈ Finset.range (walkL d b + 1), (2 : ℝ)⁻¹ ^ l := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by
            rw [inv_pow]; ring
      _ ≤ (h / 100) * 2 := mul_le_mul_of_nonneg_left (sum_inv_two_pow_le_two _) (by positivity)
      _ = h / 50 := by ring
  have hT_card : ((terminalRows A d b st).card : ℝ) ≤ h / 100 := by
    have hsub : terminalRows A d b st ⊆
        Finset.univ.filter fun i : Fin (2 * m) ↦ walkL d b + 1 ≤ st.level i := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, mem_terminalRows_iff, true_and] at hi ⊢
      omega
    have hsum_low : ((terminalRows A d b st).card : ℝ) * b ≤
        ∑ i ∈ terminalRows A d b st, rowSize A st.alive i := by
      calc ((terminalRows A d b st).card : ℝ) * b = ∑ _i ∈ terminalRows A d b st, b := by simp
        _ ≤ ∑ i ∈ terminalRows A d b st, rowSize A st.alive i := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          exact ((mem_terminalRows_iff A d b st i).mp hi).2.le
    have hsum_up : ∑ i ∈ terminalRows A d b st, rowSize A st.alive i ≤
        h * walkK d (walkL d b + 1) := by
      calc ∑ i ∈ terminalRows A d b st, rowSize A st.alive i
          ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) ↦ walkL d b + 1 ≤ st.level i),
              rowSize A st.alive i :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ rowSize_nonneg A _ _
        _ ≤ (st.alive.card : ℝ) * walkK d (walkL d b + 1) :=
            sum_rowSize_filter_level_le hd_col hbudget le_rfl
        _ = h * walkK d (walkL d b + 1) := by simp [h, hcard]
    have hk_le : walkK d (walkL d b + 1) ≤ b / 100 := walkK_walkL_succ_le hd hb
    have hmul : ((terminalRows A d b st).card : ℝ) * b ≤ (h / 100) * b := by
      calc ((terminalRows A d b st).card : ℝ) * b ≤ h * walkK d (walkL d b + 1) :=
            hsum_low.trans hsum_up
        _ ≤ h * (b / 100) := mul_le_mul_of_nonneg_left hk_le hh_pos.le
        _ = (h / 100) * b := by ring
    exact le_of_mul_le_mul_right hmul hb
  have hW_finrank : (Module.finrank ℝ W : ℝ) ≤ h / 10 := by
    have hfin : Module.finrank ℝ W ≤ (walkForbiddenSet A d b st).ncard :=
      finrank_span_le_ncard (walkForbiddenSet A d b st) (walkForbiddenSet_finite A d b st)
    have hreal : (Module.finrank ℝ W : ℝ) ≤
        1 + ((largeRows A d b st).card : ℝ) + ((terminalRows A d b st).card : ℝ) := by
      exact_mod_cast hfin.trans (ncard_walkForbiddenSet_le A d b st)
    linarith
  have hM_card : ∀ l : γ, ((Fintype.card (κ l) : ℝ)) ≤ h * (walkK d l.1 / b) := by
    intro l
    have hcard_l : Fintype.card (κ l) = (mediumRows A d b st l.1).card :=
      Fintype.card_coe (mediumRows A d b st l.1)
    rw [hcard_l]
    have hsub : mediumRows A d b st l.1 ⊆
        Finset.univ.filter fun i : Fin (2 * m) ↦ l.1 ≤ st.level i := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, mem_mediumRows_iff, true_and] at hi ⊢
      omega
    have hsum_low : ((mediumRows A d b st l.1).card : ℝ) * b ≤
        ∑ i ∈ mediumRows A d b st l.1, rowSize A st.alive i := by
      calc ((mediumRows A d b st l.1).card : ℝ) * b = ∑ _i ∈ mediumRows A d b st l.1, b := by simp
        _ ≤ ∑ i ∈ mediumRows A d b st l.1, rowSize A st.alive i := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          exact ((mem_mediumRows_iff A d b st l.1 i).mp hi).2.2.1.le
    have hsum_up : ∑ i ∈ mediumRows A d b st l.1, rowSize A st.alive i ≤ h * walkK d l.1 := by
      calc ∑ i ∈ mediumRows A d b st l.1, rowSize A st.alive i
          ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) ↦ l.1 ≤ st.level i),
              rowSize A st.alive i :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ rowSize_nonneg A _ _
        _ ≤ (st.alive.card : ℝ) * walkK d l.1 :=
            sum_rowSize_filter_level_le hd_col hbudget (Nat.le_succ_of_le (Nat.le_of_lt_succ l.2))
        _ = h * walkK d l.1 := by simp [h, hcard]
    have hmul : ((mediumRows A d b st l.1).card : ℝ) * b ≤ (h * (walkK d l.1 / b)) * b := by
      calc ((mediumRows A d b st l.1).card : ℝ) * b ≤ h * walkK d l.1 := hsum_low.trans hsum_up
        _ = (h * (walkK d l.1 / b)) * b := by field_simp [hb.ne']
    exact le_of_mul_le_mul_right hmul hb
  have hsum_alpha : ∑ l : γ, (Fintype.card (κ l) : ℝ) / α l ≤ h / 10 := by
    calc ∑ l : γ, (Fintype.card (κ l) : ℝ) / α l
        ≤ ∑ l : γ, (h * (walkK d l.1 / b)) / walkAlpha d b l.1 :=
          Finset.sum_le_sum fun l _ ↦
            div_le_div_of_nonneg_right (hM_card l) (walkAlpha_pos d b l.1).le
      _ ≤ ∑ l : γ, h / (40 * (2 : ℝ) ^ l.1) := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          have hdiv := walkK_div_b_div_walkAlpha_le hd.le hb l.1
          calc (h * (walkK d l.1 / b)) / walkAlpha d b l.1
              = h * ((walkK d l.1 / b) / walkAlpha d b l.1) := by ring
            _ ≤ h * (1 / (40 * (2 : ℝ) ^ l.1)) :=
              mul_le_mul_of_nonneg_left hdiv hh_pos.le
            _ = h / (40 * (2 : ℝ) ^ l.1) := by ring
      _ = (h / 40) * ∑ l : γ, (2 : ℝ)⁻¹ ^ l.1 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [inv_pow]; ring
      _ = (h / 40) * ∑ l ∈ Finset.range (walkL d b + 1), (2 : ℝ)⁻¹ ^ l := by
          congr 1; exact Fin.sum_univ_eq_sum_range (fun l ↦ (2 : ℝ)⁻¹ ^ l) _
      _ ≤ (h / 40) * 2 := mul_le_mul_of_nonneg_left (sum_inv_two_pow_le_two _) (by positivity)
      _ = h / 20 := by ring
      _ ≤ h / 10 := by linarith
  exact Discrepancy.exists_pmf_covariance_tenth hh W E α hW_finrank
    (fun l ↦ walkAlpha_pos d b l.1) hsum_alpha

/-- Single-step direction `PMF (Fin n → ℝ)` constructed from
`Discrepancy.exists_pmf_covariance_tenth` when `WalkCovPrecond A d b st` holds, and `PMF.pure 0`
otherwise. -/
noncomputable def walkCovPMF {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b : ℝ) (st : WalkState m n) : PMF (Fin n → ℝ) := by
  classical
  exact if hpre : WalkCovPrecond A d b st then
    (Classical.choose (walkCovPrecond_exists_pmf A d b st hpre)).map (extendAlive st.alive)
  else PMF.pure 0

/-- Definitional formula for `walkCovPMF`. -/
theorem walkCovPMF_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b : ℝ) (st : WalkState m n) [Decidable (WalkCovPrecond A d b st)] :
    walkCovPMF A d b st =
      if hpre : WalkCovPrecond A d b st then
        (Classical.choose
          (walkCovPrecond_exists_pmf A d b st hpre)).map (extendAlive st.alive)
      else PMF.pure 0 := by
  dsimp [walkCovPMF]; congr!

/-- `walkCovPMF` always has finite support. -/
theorem walkCovPMF_support_finite {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b : ℝ) (st : WalkState m n) :
    (walkCovPMF A d b st).support.Finite := by
  classical
  rw [walkCovPMF_def]
  split_ifs with hpre
  · rw [PMF.support_map]
    exact (Classical.choose_spec (walkCovPrecond_exists_pmf A d b st hpre)).1.image _
  · rw [PMF.support_pure]
    exact Set.finite_singleton 0

/-- Every direction in `(walkCovPMF A d b st).support` vanishes outside `st.alive`. -/
theorem walkCovPMF_notMem_alive {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b : ℝ) (st : WalkState m n) :
    ∀ v ∈ (walkCovPMF A d b st).support, ∀ j ∉ st.alive, v j = 0 := by
  classical
  intro v hv j hj
  rw [walkCovPMF_def] at hv
  split_ifs at hv with hpre
  · rw [PMF.mem_support_map_iff] at hv
    rcases hv with ⟨v₀, _, rfl⟩
    exact extendAlive_eq_zero_of_notMem v₀ hj
  · rw [PMF.mem_support_pure_iff] at hv
    simp [hv]

/-- Every direction in `(walkCovPMF A d b st).support` under `WalkCovPrecond` has unit $\ell_2$
norm (`v ⬝ᵥ v = 1`). -/
theorem walkCovPMF_unit_norm {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b : ℝ} {st : WalkState m n} (hpre : WalkCovPrecond A d b st) :
    ∀ v ∈ (walkCovPMF A d b st).support, v ⬝ᵥ v = 1 := by
  classical
  intro v hv
  rw [walkCovPMF_def, dite_eq_left hpre, PMF.mem_support_map_iff] at hv
  rcases hv with ⟨v₀, hv₀, rfl⟩
  have hspec := Classical.choose_spec (walkCovPrecond_exists_pmf A d b st hpre)
  rw [dotProduct_self_extendAlive]
  exact hspec.2.2.1 v₀ hv₀

/-- Every coordinate of `v ∈ (walkCovPMF A d b st).support` under `WalkCovPrecond` satisfies
`|v j| ≤ 1`. -/
theorem walkCovPMF_abs_le_one {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b : ℝ} {st : WalkState m n} (hpre : WalkCovPrecond A d b st) :
    ∀ v ∈ (walkCovPMF A d b st).support, ∀ j : Fin n, |v j| ≤ 1 := by
  intro v hv j
  have hunit := walkCovPMF_unit_norm hpre v hv
  have hsq : (v j) ^ 2 ≤ 1 := by
    calc (v j) ^ 2 = v j * v j := sq (v j)
      _ ≤ ∑ j' : Fin n, v j' * v j' :=
          Finset.single_le_sum (fun j' _ ↦ mul_self_nonneg (v j')) (Finset.mem_univ j)
      _ = v ⬝ᵥ v := rfl
      _ = 1 := hunit
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private lemma dotProduct_eq_inner_of_support {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b : ℝ} {st : WalkState m n} (hpre : WalkCovPrecond A d b st)
    (a : Fin n → ℝ) (ha_mem : WithLp.toLp 2 (fun j : { j : Fin n // j ∈ st.alive } ↦ a j.1) ∈
      walkForbiddenSubspace A d b st)
    {v : Fin n → ℝ} (hv : v ∈ (walkCovPMF A d b st).support) :
    a ⬝ᵥ v = 0 := by
  classical
  rw [walkCovPMF_def, dite_eq_left hpre, PMF.mem_support_map_iff] at hv
  rcases hv with ⟨v₀, hv₀, rfl⟩
  have hspec := Classical.choose_spec (walkCovPrecond_exists_pmf A d b st hpre)
  have horth := (Submodule.mem_orthogonal _ _).mp (hspec.2.2.2.1 v₀ hv₀) _ ha_mem
  rw [dotProduct_extendAlive]
  simp only [dotProduct]
  simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial] at horth
  simpa only [Finset.sum_coe_sort, mul_comm] using horth

/-- Every sampled direction is orthogonal to `st.x`: `st.x ⬝ᵥ v = 0`. -/
theorem walkCovPMF_orth_x {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b : ℝ} {st : WalkState m n} (hpre : WalkCovPrecond A d b st) :
    ∀ v ∈ (walkCovPMF A d b st).support, st.x ⬝ᵥ v = 0 := by
  intro v hv
  refine dotProduct_eq_inner_of_support hpre st.x ?_ hv
  refine Submodule.subset_span ?_
  dsimp [walkForbiddenSet]
  exact Set.mem_insert _ _

/-- Every sampled direction keeps all large row sums invariant: `signedRows A i ⬝ᵥ v = 0`. -/
theorem walkCovPMF_orth_largeRows {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b : ℝ} {st : WalkState m n} (hpre : WalkCovPrecond A d b st) :
    ∀ v ∈ (walkCovPMF A d b st).support, ∀ i ∈ largeRows A d b st, signedRows A i ⬝ᵥ v = 0 := by
  intro v hv i hi
  refine dotProduct_eq_inner_of_support hpre (signedRows A i) ?_ hv
  refine Submodule.subset_span ?_
  dsimp [walkForbiddenSet]
  exact Set.mem_insert_of_mem _ (Or.inl ⟨i, hi, rfl⟩)

/-- Every sampled direction makes terminal row gradients vanish: `rowGrad A d b st i ⬝ᵥ v = 0`. -/
theorem walkCovPMF_orth_terminalRows {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b : ℝ} {st : WalkState m n} (hpre : WalkCovPrecond A d b st) :
    ∀ v ∈ (walkCovPMF A d b st).support,
      ∀ i ∈ terminalRows A d b st, rowGrad A d b st i ⬝ᵥ v = 0 := by
  intro v hv i hi
  refine dotProduct_eq_inner_of_support hpre (rowGrad A d b st i) ?_ hv
  refine Submodule.subset_span ?_
  dsimp [walkForbiddenSet]
  exact Set.mem_insert_of_mem _ (Or.inr ⟨i, hi, rfl⟩)

/-- Every linear functional `v ↦ a ⬝ᵥ v` has zero expectation under `walkCovPMF`. -/
theorem walkCovPMF_mean_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b : ℝ) (st : WalkState m n) (a : Fin n → ℝ) :
    ∑' v : Fin n → ℝ, (walkCovPMF A d b st v).toReal * (a ⬝ᵥ v) = 0 := by
  classical
  rw [walkCovPMF_def]
  split_ifs with hpre
  · let μ := Classical.choose (walkCovPrecond_exists_pmf A d b st hpre)
    have hspec := Classical.choose_spec (walkCovPrecond_exists_pmf A d b st hpre)
    change ∑' v : Fin n → ℝ, ((μ.map (extendAlive st.alive)) v).toReal * (a ⬝ᵥ v) = 0
    rw [tsum_map_of_support_finite μ hspec.1]
    simp_rw [dotProduct_extendAlive]
    exact hspec.2.2.2.2.1 (fun j ↦ a j.1)
  · simp only [PMF.pure_apply]
    rw [tsum_eq_single (0 : Fin n → ℝ) (fun v hv ↦ by simp [hv])]
    simp

/-- Coordinate covariance inequality for `walkCovPMF`:
`∑' v, (p v).toReal * (a ⬝ᵥ v) ^ 2` is at most
`6 * ∑ j ∈ st.alive, (a j) ^ 2 * ∑' v, (p v).toReal * (v j) ^ 2`. -/
theorem walkCovPMF_coord_cov_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b : ℝ} {st : WalkState m n} (hpre : WalkCovPrecond A d b st) (a : Fin n → ℝ) :
    ∑' v : Fin n → ℝ, (walkCovPMF A d b st v).toReal * (a ⬝ᵥ v) ^ 2 ≤
      6 * ∑ j ∈ st.alive, (a j) ^ 2 *
        ∑' v : Fin n → ℝ, (walkCovPMF A d b st v).toReal * (v j) ^ 2 := by
  classical
  rw [walkCovPMF_def, dite_eq_left hpre]
  have hspec := Classical.choose_spec (walkCovPrecond_exists_pmf A d b st hpre)
  rw [tsum_map_of_support_finite _ hspec.1]
  simp_rw [dotProduct_extendAlive]
  have hcoord := hspec.2.2.2.2.2.1 (fun j ↦ a j.1)
  refine hcoord.trans_eq ?_
  congr 1
  rw [← Finset.sum_coe_sort st.alive]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [tsum_map_of_support_finite _ hspec.1]
  simp [extendAlive_apply, j.2]

/-- Row-group covariance inequality (`eq:row-covariance`) for `walkCovPMF` at medium level `l`. -/
theorem walkCovPMF_row_cov_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b : ℝ} {st : WalkState m n} (hpre : WalkCovPrecond A d b st)
    {l : ℕ} (hl : l ≤ walkL d b) (c : Fin (2 * m) → ℝ) :
    ∑' v : Fin n → ℝ, (walkCovPMF A d b st v).toReal *
        (∑ i ∈ mediumRows A d b st l, c i * (rowGrad A d b st i ⬝ᵥ v)) ^ 2 ≤
      walkAlpha d b l * ∑ i ∈ mediumRows A d b st l, (c i) ^ 2 *
        ∑' v : Fin n → ℝ, (walkCovPMF A d b st v).toReal * (rowGrad A d b st i ⬝ᵥ v) ^ 2 := by
  classical
  rw [walkCovPMF_def, dite_eq_left hpre]
  have hspec := Classical.choose_spec (walkCovPrecond_exists_pmf A d b st hpre)
  rw [tsum_map_of_support_finite _ hspec.1]
  have hrow := hspec.2.2.2.2.2.2 ⟨l, Nat.lt_succ_of_le hl⟩ (fun i ↦ c i.1)
  have hlhs : ∀ v₀ : { j : Fin n // j ∈ st.alive } → ℝ,
      ∑ i ∈ mediumRows A d b st l, c i * (rowGrad A d b st i ⬝ᵥ extendAlive st.alive v₀) =
      ∑ i : { i : Fin (2 * m) // i ∈ mediumRows A d b st l },
        c i.1 * ((fun j : { j : Fin n // j ∈ st.alive } ↦ rowGrad A d b st i.1 j.1) ⬝ᵥ v₀) := by
    intro v₀
    rw [← Finset.sum_coe_sort (mediumRows A d b st l)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dotProduct_extendAlive]
  simp_rw [hlhs]
  refine hrow.trans_eq ?_
  congr 1
  rw [← Finset.sum_coe_sort (mediumRows A d b st l)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rw [tsum_map_of_support_finite _ hspec.1]
  simp_rw [dotProduct_extendAlive]
  rfl

end WalkCovarianceStep

/-! ### Algorithm 1 Step Update, `for`-Loop Equivalence, and Iteration -/

section AlgorithmOneUpdate

/-- Rows recorded in `𝒬` during a step of Algorithm 1: medium rows `i ∈ M_l` whose updated
potential `Y_i(x + ε v)` reaches or exceeds `2 * b_l`. -/
noncomputable def crossingRows {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b eps : ℝ) (st : WalkState m n) (v : Fin n → ℝ) : Finset (Fin (2 * m)) := by
  classical
  exact Finset.univ.filter fun i ↦
    ∃ l : ℕ, i ∈ mediumRows A d b st l ∧
      2 * walkB b l ≤ rowPotential A d b { st with x := st.x + eps • v } i

/-- Definitional formula for `crossingRows`. -/
theorem crossingRows_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b eps : ℝ) (st : WalkState m n) (v : Fin n → ℝ)
    [DecidablePred fun i : Fin (2 * m) ↦
      ∃ l : ℕ, i ∈ mediumRows A d b st l ∧
        2 * walkB b l ≤ rowPotential A d b { st with x := st.x + eps • v } i] :
    crossingRows A d b eps st v = Finset.univ.filter fun i ↦
      ∃ l : ℕ, i ∈ mediumRows A d b st l ∧
        2 * walkB b l ≤ rowPotential A d b { st with x := st.x + eps • v } i := by
  dsimp [crossingRows]; congr!

/-- Membership characterization for `crossingRows`. -/
@[simp]
theorem mem_crossingRows_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b eps : ℝ) (st : WalkState m n) (v : Fin n → ℝ) (i : Fin (2 * m)) :
    i ∈ crossingRows A d b eps st v ↔
      i ∈ mediumRows A d b st (st.level i) ∧
        2 * walkB b (st.level i) ≤ rowPotential A d b { st with x := st.x + eps • v } i := by
  classical
  rw [crossingRows_def, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨l, hiM, hpot⟩
    have hl : st.level i = l := ((mem_mediumRows_iff A d b st l i).mp hiM).1
    exact hl ▸ ⟨hiM, hpot⟩
  · intro h; exact ⟨st.level i, h.1, h.2⟩

/-- Columns in `S` violating the column budget at some level `1 ≤ l ≤ walkL d b + 1` under
updated level assignment `lvl`. -/
noncomputable def violatingCols {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b : ℝ) (lvl : Fin (2 * m) → ℕ) (S : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact S.filter fun j ↦
    ∃ l : ℕ, 1 ≤ l ∧ l ≤ walkL d b + 1 ∧
      walkK d l < ∑ i ∈ Finset.univ.filter (fun i ↦ l ≤ lvl i), |signedRows A i j|

/-- Definitional formula for `violatingCols`. -/
theorem violatingCols_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b : ℝ) (lvl : Fin (2 * m) → ℕ) (S : Finset (Fin n))
    [DecidablePred fun j : Fin n ↦
      ∃ l : ℕ, 1 ≤ l ∧ l ≤ walkL d b + 1 ∧
        walkK d l < ∑ i ∈ Finset.univ.filter (fun i ↦ l ≤ lvl i), |signedRows A i j|] :
    violatingCols A d b lvl S = S.filter fun j ↦
      ∃ l : ℕ, 1 ≤ l ∧ l ≤ walkL d b + 1 ∧
        walkK d l < ∑ i ∈ Finset.univ.filter (fun i ↦ l ≤ lvl i), |signedRows A i j| := by
  dsimp [violatingCols]; congr!

/-- Membership characterization for `violatingCols`. -/
@[simp]
theorem mem_violatingCols_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b : ℝ) (lvl : Fin (2 * m) → ℕ) (S : Finset (Fin n)) (j : Fin n) :
    j ∈ violatingCols A d b lvl S ↔
      j ∈ S ∧ ∃ l : ℕ, 1 ≤ l ∧ l ≤ walkL d b + 1 ∧
        walkK d l < ∑ i ∈ Finset.univ.filter (fun i ↦ l ≤ lvl i), |signedRows A i j| := by
  classical
  rw [violatingCols_def, Finset.mem_filter]

/-- Monotonicity of `violatingCols` when row levels increase (`lvl₁ ≤ lvl₂`). -/
theorem violatingCols_mono_level {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b : ℝ) {lvl₁ lvl₂ : Fin (2 * m) → ℕ} (hlvl : ∀ i, lvl₁ i ≤ lvl₂ i)
    (S : Finset (Fin n)) :
    violatingCols A d b lvl₁ S ⊆ violatingCols A d b lvl₂ S := by
  classical
  intro j hj
  rw [mem_violatingCols_iff] at hj ⊢
  rcases hj with ⟨hjS, l, hl1, hlL, hlt⟩
  refine ⟨hjS, l, hl1, hlL, hlt.trans_le ?_⟩
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) (fun _ _ _ ↦ abs_nonneg _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hi.trans (hlvl i)

/-- One iteration of the sequential `for`-loop in Algorithm 1: raise level of row `i` by `1` and
move any column in `S` violating the column budget into `B`. -/
noncomputable def walkForStep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (d b : ℝ)
    (acc : (Fin (2 * m) → ℕ) × Finset (Fin n) × Finset (Fin n))
    (i : Fin (2 * m)) :
    (Fin (2 * m) → ℕ) × Finset (Fin n) × Finset (Fin n) :=
  let lvl' := Function.update acc.1 i (acc.1 i + 1)
  let viol := violatingCols A d b lvl' acc.2.1
  (lvl', acc.2.1 \ viol, acc.2.2 ∪ viol)

/-- Sequential `for`-loop over `𝒬` in fixed increasing row order, matching lines 8–11 of
Algorithm 1. -/
noncomputable def walkForLoop {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b eps : ℝ) (st : WalkState m n) (v : Fin n → ℝ) :
    (Fin (2 * m) → ℕ) × Finset (Fin n) × Finset (Fin n) :=
  ((crossingRows A d b eps st v).sort (· ≤ ·)).foldl (walkForStep A d b)
    (st.level, st.alive, st.frozenB)

private lemma foldl_walkForStep_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (d b : ℝ)
    (lvl₀ : Fin (2 * m) → ℕ) (S₀ B₀ : Finset (Fin n)) :
    ∀ (rem : List (Fin (2 * m))) (done : Finset (Fin (2 * m))),
      rem.Nodup →
      (∀ i ∈ rem, i ∉ done) →
      ∀ (lvl : Fin (2 * m) → ℕ),
        (∀ i, lvl i = if i ∈ done then lvl₀ i + 1 else lvl₀ i) →
        rem.foldl (walkForStep A d b)
          (lvl, S₀ \ violatingCols A d b lvl S₀, B₀ ∪ violatingCols A d b lvl S₀) =
          (fun i ↦ if i ∈ done ∪ rem.toFinset then lvl₀ i + 1 else lvl₀ i,
            S₀ \ violatingCols A d b
              (fun i ↦ if i ∈ done ∪ rem.toFinset then lvl₀ i + 1 else lvl₀ i) S₀,
            B₀ ∪ violatingCols A d b
              (fun i ↦ if i ∈ done ∪ rem.toFinset then lvl₀ i + 1 else lvl₀ i) S₀)
  | [], done, _, _, lvl, hlvl => by
    simp only [List.foldl_nil, List.toFinset_nil, Finset.union_empty]
    have hfun : lvl = fun i ↦ if i ∈ done then lvl₀ i + 1 else lvl₀ i := funext hlvl
    subst hfun; rfl
  | i :: rest, done, hnodup, hdisj, lvl, hlvl => by
    classical
    simp only [List.nodup_cons] at hnodup
    have hi_not_done : i ∉ done := hdisj i List.mem_cons_self
    have hrest_disj : ∀ r ∈ rest, r ∉ insert i done := by
      intro r hr hmem
      rcases Finset.mem_insert.mp hmem with rfl | hdone
      · exact hnodup.1 hr
      · exact hdisj r (List.mem_cons_of_mem i hr) hdone
    let lvl₁ : Fin (2 * m) → ℕ := fun r ↦ if r ∈ insert i done then lvl₀ r + 1 else lvl₀ r
    have hupd : Function.update lvl i (lvl i + 1) = lvl₁ := by
      ext r
      rcases eq_or_ne r i with rfl | hri
      · simp [lvl₁, hlvl r, hi_not_done]
      · simp [lvl₁, hlvl r, hri]
    have hle : ∀ r, lvl r ≤ lvl₁ r := by
      intro r
      dsimp [lvl₁]; rw [hlvl r]
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (Finset.mem_insert_of_mem h1) h2
      · exact Nat.le_succ _
      · exact le_rfl
    let viol := violatingCols A d b lvl S₀
    let viol₁ := violatingCols A d b lvl₁ S₀
    have hsub : viol ⊆ viol₁ := violatingCols_mono_level A d b hle S₀
    have hviol_eq : violatingCols A d b lvl₁ (S₀ \ viol) = viol₁ \ viol := by
      ext j
      simp only [mem_violatingCols_iff, Finset.mem_sdiff, viol₁, viol]
      tauto
    have hS_eq : (S₀ \ viol) \ violatingCols A d b lvl₁ (S₀ \ viol) = S₀ \ viol₁ := by
      rw [hviol_eq]
      ext j
      simp only [Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨hjS, hjv⟩, hnv⟩
        refine ⟨hjS, fun hj1 ↦ hnv ⟨hj1, hjv⟩⟩
      · rintro ⟨hjS, hnj1⟩
        exact ⟨⟨hjS, fun hj ↦ hnj1 (hsub hj)⟩, fun h ↦ hnj1 h.1⟩
    have hB_eq : (B₀ ∪ viol) ∪ violatingCols A d b lvl₁ (S₀ \ viol) = B₀ ∪ viol₁ := by
      rw [hviol_eq]
      ext j
      simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro ((hjB | hjv) | ⟨hj1, _⟩)
        · exact Or.inl hjB
        · exact Or.inr (hsub hjv)
        · exact Or.inr hj1
      · rintro (hjB | hj1)
        · exact Or.inl (Or.inl hjB)
        · by_cases hjv : j ∈ viol
          · exact Or.inl (Or.inr hjv)
          · exact Or.inr ⟨hj1, hjv⟩
    rw [List.foldl_cons]
    have hstep : walkForStep A d b (lvl, S₀ \ viol, B₀ ∪ viol) i =
        (lvl₁, S₀ \ viol₁, B₀ ∪ viol₁) := by
      dsimp [walkForStep]
      rw [hupd, hS_eq, hB_eq]
    change (rest.foldl (walkForStep A d b) (walkForStep A d b (lvl, S₀ \ viol, B₀ ∪ viol) i)) = _
    rw [hstep]
    have hrec := foldl_walkForStep_eq A d b lvl₀ S₀ B₀ rest (insert i done) hnodup.2 hrest_disj
      lvl₁ (fun _ ↦ rfl)
    have hunion : insert i done ∪ rest.toFinset = done ∪ (i :: rest).toFinset := by
      ext r; simp
    simpa only [hunion] using hrec

/-- Batch update of Algorithm 1: applies `x' = st.x + eps • v`, increments `crossingRows`, moves
budget-violating columns from `st.alive` to `frozenB`, removes near-boundary columns
`1 - eps ≤ |x' j|`, and records `recSum` for rows newly entering `mediumRows`. -/
noncomputable def walkBatchUpdate {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b eps : ℝ) (st : WalkState m n) (v : Fin n → ℝ) : WalkState m n := by
  classical
  let x' := st.x + eps • v
  let Q := crossingRows A d b eps st v
  let lvl' : Fin (2 * m) → ℕ := fun i ↦ if i ∈ Q then st.level i + 1 else st.level i
  let viol := violatingCols A d b lvl' st.alive
  let B' := st.frozenB ∪ viol
  let S' := (st.alive \ viol).filter fun j ↦ |x' j| < 1 - eps
  let st_pre : WalkState m n :=
    { x := x', alive := S', frozenB := B', level := lvl', recSum := st.recSum }
  let recSum' : Fin (2 * m) → ℝ := fun i ↦
    if ∃ l : ℕ, i ∈ mediumRows A d b st_pre l ∧ i ∉ mediumRows A d b st l then
      ∑ j : Fin n, signedRows A i j * x' j
    else st.recSum i
  exact { st_pre with recSum := recSum' }

/-- Definitional formula for `walkBatchUpdate`. -/
theorem walkBatchUpdate_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b eps : ℝ) (st : WalkState m n) (v : Fin n → ℝ) :
    let x' := st.x + eps • v
    let Q := crossingRows A d b eps st v
    let lvl' : Fin (2 * m) → ℕ := fun i ↦ if i ∈ Q then st.level i + 1 else st.level i
    let viol := violatingCols A d b lvl' st.alive
    let B' := st.frozenB ∪ viol
    let S' := @Finset.filter (Fin n) (fun j ↦ |x' j| < 1 - eps) (Classical.decPred _)
      (st.alive \ viol)
    let st_pre : WalkState m n :=
      { x := x', alive := S', frozenB := B', level := lvl', recSum := st.recSum }
    let recSum' : Fin (2 * m) → ℝ := fun i ↦
      @ite ℝ (∃ l : ℕ, i ∈ mediumRows A d b st_pre l ∧ i ∉ mediumRows A d b st l)
        (Classical.propDecidable _) (∑ j : Fin n, signedRows A i j * x' j) (st.recSum i)
    walkBatchUpdate A d b eps st v = { st_pre with recSum := recSum' } := by
  rfl

/-- Updated vector `x` under `walkBatchUpdate`. -/
@[simp]
theorem walkBatchUpdate_x {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b eps : ℝ) (st : WalkState m n) (v : Fin n → ℝ) :
    (walkBatchUpdate A d b eps st v).x = st.x + eps • v := by rfl

/-- Updated row level under `walkBatchUpdate`. -/
@[simp]
theorem walkBatchUpdate_level {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b eps : ℝ) (st : WalkState m n) (v : Fin n → ℝ) (i : Fin (2 * m)) :
    (walkBatchUpdate A d b eps st v).level i =
      if i ∈ crossingRows A d b eps st v then st.level i + 1 else st.level i := by
  rw [walkBatchUpdate_def]

/-- Row levels never decrease under `walkBatchUpdate`. -/
theorem walkBatchUpdate_level_ge {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b eps : ℝ) (st : WalkState m n) (v : Fin n → ℝ) (i : Fin (2 * m)) :
    st.level i ≤ (walkBatchUpdate A d b eps st v).level i := by
  rw [walkBatchUpdate_level]; split_ifs <;> omega

/-- Membership in `(walkBatchUpdate A d b eps st v).frozenB`. -/
@[simp]
theorem mem_walkBatchUpdate_frozenB_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b eps : ℝ) (st : WalkState m n) (v : Fin n → ℝ) (j : Fin n) :
    j ∈ (walkBatchUpdate A d b eps st v).frozenB ↔
      j ∈ st.frozenB ∨
        j ∈ violatingCols A d b (walkBatchUpdate A d b eps st v).level st.alive := by
  rw [walkBatchUpdate_def]; simp [Finset.mem_union]

/-- `st.frozenB` is preserved as a subset under `walkBatchUpdate`. -/
theorem subset_walkBatchUpdate_frozenB {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b eps : ℝ) (st : WalkState m n) (v : Fin n → ℝ) :
    st.frozenB ⊆ (walkBatchUpdate A d b eps st v).frozenB := fun _ hj ↦
  (mem_walkBatchUpdate_frozenB_iff A d b eps st v _).mpr (Or.inl hj)

/-- Membership in `(walkBatchUpdate A d b eps st v).alive`. -/
@[simp]
theorem mem_walkBatchUpdate_alive_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b eps : ℝ) (st : WalkState m n) (v : Fin n → ℝ) (j : Fin n) :
    j ∈ (walkBatchUpdate A d b eps st v).alive ↔
      j ∈ st.alive ∧
        j ∉ violatingCols A d b (walkBatchUpdate A d b eps st v).level st.alive ∧
        |(st.x + eps • v) j| < 1 - eps := by
  classical
  rw [walkBatchUpdate_def]
  simp [Finset.mem_filter, Finset.mem_sdiff]
  tauto

/-- `(walkBatchUpdate A d b eps st v).alive` is a subset of `st.alive`. -/
theorem walkBatchUpdate_alive_subset {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b eps : ℝ) (st : WalkState m n) (v : Fin n → ℝ) :
    (walkBatchUpdate A d b eps st v).alive ⊆ st.alive := fun _ hj ↦
  ((mem_walkBatchUpdate_alive_iff A d b eps st v _).mp hj).1

/-- Updated recorded sum `recSum` under `walkBatchUpdate`. -/
theorem walkBatchUpdate_recSum {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b eps : ℝ) (st : WalkState m n) (v : Fin n → ℝ) (i : Fin (2 * m)) :
    (walkBatchUpdate A d b eps st v).recSum i =
      @ite ℝ (∃ l : ℕ, i ∈ mediumRows A d b (walkBatchUpdate A d b eps st v) l ∧
          i ∉ mediumRows A d b st l)
        (Classical.propDecidable _)
        (∑ j : Fin n, signedRows A i j * (st.x + eps • v) j)
        (st.recSum i) := by
  classical
  have hmed_iff : ∀ l,
      i ∈ mediumRows A d b
        { x := st.x + eps • v,
          alive := @Finset.filter (Fin n) (fun j ↦ |(st.x + eps • v) j| < 1 - eps)
            (Classical.decPred _) (st.alive \ violatingCols A d b
              (fun i ↦ if i ∈ crossingRows A d b eps st v then st.level i + 1 else st.level i)
              st.alive),
          frozenB := st.frozenB ∪ violatingCols A d b
            (fun i ↦ if i ∈ crossingRows A d b eps st v then st.level i + 1 else st.level i)
            st.alive,
          level := fun i ↦ if i ∈ crossingRows A d b eps st v then st.level i + 1 else st.level i,
          recSum := st.recSum } l ↔
      i ∈ mediumRows A d b (walkBatchUpdate A d b eps st v) l := fun l ↦ by
    simp only [mem_mediumRows_iff]
    rfl
  conv_lhs => rw [walkBatchUpdate_def]
  dsimp only
  by_cases h1 : ∃ l : ℕ, i ∈ mediumRows A d b
      { x := st.x + eps • v,
        alive := @Finset.filter (Fin n) (fun j ↦ |(st.x + eps • v) j| < 1 - eps)
          (Classical.decPred _) (st.alive \ violatingCols A d b
            (fun i ↦ if i ∈ crossingRows A d b eps st v then st.level i + 1 else st.level i)
            st.alive),
        frozenB := st.frozenB ∪ violatingCols A d b
          (fun i ↦ if i ∈ crossingRows A d b eps st v then st.level i + 1 else st.level i)
          st.alive,
        level := fun i ↦ if i ∈ crossingRows A d b eps st v then st.level i + 1 else st.level i,
        recSum := st.recSum } l ∧ i ∉ mediumRows A d b st l
  · have h2 : ∃ l : ℕ, i ∈ mediumRows A d b (walkBatchUpdate A d b eps st v) l ∧
        i ∉ mediumRows A d b st l :=
      let ⟨l, hl1, hl2⟩ := h1; ⟨l, (hmed_iff l).mp hl1, hl2⟩
    simp only [h1, h2, ↓reduceIte]
  · have h2 : ¬ ∃ l : ℕ, i ∈ mediumRows A d b (walkBatchUpdate A d b eps st v) l ∧
        i ∉ mediumRows A d b st l :=
      fun ⟨l, hl1, hl2⟩ ↦ h1 ⟨l, (hmed_iff l).mpr hl1, hl2⟩
    simp only [h1, h2, ↓reduceIte]

/-- Equivalence between the sequential `for`-loop (`walkForLoop`) over `𝒬` in increasing row order
and the batch level/column-freezing update in `walkBatchUpdate`, provided `st.alive` initially
satisfies the column budget. -/
theorem walkForLoop_eq_batch {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b eps : ℝ} {st : WalkState m n} (v : Fin n → ℝ)
    (hcol : ∀ j ∈ st.alive, ∀ l : ℕ, 1 ≤ l → l ≤ walkL d b + 1 →
      ∑ i ∈ Finset.univ.filter (fun i ↦ l ≤ st.level i), |signedRows A i j| ≤ walkK d l) :
    walkForLoop A d b eps st v =
      (fun i ↦ if i ∈ crossingRows A d b eps st v then st.level i + 1 else st.level i,
        st.alive \ violatingCols A d b
          (fun i ↦ if i ∈ crossingRows A d b eps st v then st.level i + 1 else st.level i)
          st.alive,
        st.frozenB ∪ violatingCols A d b
          (fun i ↦ if i ∈ crossingRows A d b eps st v then st.level i + 1 else st.level i)
          st.alive) := by
  classical
  let Q := crossingRows A d b eps st v
  have hviol0 : violatingCols A d b st.level st.alive = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro j hj
    rw [mem_violatingCols_iff] at hj
    rcases hj with ⟨hjS, l, hl1, hlL, hlt⟩
    exact absurd hlt (not_lt_of_ge (hcol j hjS l hl1 hlL))
  have hrec := foldl_walkForStep_eq A d b st.level st.alive st.frozenB (Q.sort (· ≤ ·)) ∅
    (Finset.sort_nodup Q (· ≤ ·)) (fun _ _ ↦ Finset.notMem_empty _) st.level
    (fun i ↦ by simp)
  rw [hviol0, Finset.sdiff_empty, Finset.union_empty] at hrec
  have htoFinset : (Q.sort (· ≤ ·)).toFinset = Q := by ext i; simp
  rw [Finset.empty_union, htoFinset] at hrec
  exact hrec

/-- Single-step `PMF (WalkState m n)` of Algorithm 1 (`alg:partial`): runs one covariance step and
`walkBatchUpdate` while `100 < st.alive.card`, and stays at `st` once `st.alive.card ≤ 100`. -/
noncomputable def walkStepPMF {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b eps : ℝ) (st : WalkState m n) : PMF (WalkState m n) :=
  if 100 < st.alive.card then (walkCovPMF A d b st).map (walkBatchUpdate A d b eps st)
  else PMF.pure st

/-- Definitional formula for `walkStepPMF`. -/
theorem walkStepPMF_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b eps : ℝ) (st : WalkState m n) :
    walkStepPMF A d b eps st =
      if 100 < st.alive.card then (walkCovPMF A d b st).map (walkBatchUpdate A d b eps st)
      else PMF.pure st := by rfl

/-- `walkStepPMF` always has finite support. -/
theorem walkStepPMF_support_finite {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b eps : ℝ) (st : WalkState m n) :
    (walkStepPMF A d b eps st).support.Finite := by
  rw [walkStepPMF_def]
  split_ifs
  · rw [PMF.support_map]
    exact (walkCovPMF_support_finite A d b st).image _
  · rw [PMF.support_pure]
    exact Set.finite_singleton st

/-- $t$-step distribution of Algorithm 1 initialized at `initWalkState A z eps`. -/
noncomputable def iterWalkPMF {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b eps : ℝ) (z : Fin n → ℝ) : ℕ → PMF (WalkState m n)
  | 0 => PMF.pure (initWalkState A z eps)
  | t + 1 => (iterWalkPMF A d b eps z t).bind (walkStepPMF A d b eps)

/-- Base case of `iterWalkPMF` at `t = 0`. -/
@[simp]
theorem iterWalkPMF_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b eps : ℝ) (z : Fin n → ℝ) :
    iterWalkPMF A d b eps z 0 = PMF.pure (initWalkState A z eps) := by rfl

/-- Recursive step of `iterWalkPMF` at `t + 1`. -/
@[simp]
theorem iterWalkPMF_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b eps : ℝ) (z : Fin n → ℝ) (t : ℕ) :
    iterWalkPMF A d b eps z (t + 1) =
      (iterWalkPMF A d b eps z t).bind (walkStepPMF A d b eps) := by rfl

/-- `iterWalkPMF` always has finite support for every `t : ℕ`. -/
theorem iterWalkPMF_support_finite {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b eps : ℝ) (z : Fin n → ℝ) (t : ℕ) :
    (iterWalkPMF A d b eps z t).support.Finite := by
  induction t with
  | zero => rw [iterWalkPMF_zero, PMF.support_pure]; exact Set.finite_singleton _
  | succ t ih =>
    rw [iterWalkPMF_succ, PMF.support_bind]
    exact Set.Finite.biUnion ih fun st _ ↦ walkStepPMF_support_finite A d b eps st

end AlgorithmOneUpdate

end Papers.arxiv_2609_19714

