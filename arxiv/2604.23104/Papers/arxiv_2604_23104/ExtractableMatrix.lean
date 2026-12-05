module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Linghao Zhang, Ioana Dumitriu, and Jiawang Nie,
"Rank One Completion for Higher Order Tensors", arXiv:2604.23104 (v1),
https://arxiv.org/abs/2604.23104. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2604_23104.PartiallyObservedMatrix

import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rank-One Extractable Matrices: Characterizations, Connectedness, and Sharpness

This module establishes the main structural theorems and sharpness counterexamples for rank-one
extractability, rank-one completability, and bipartite graph connectedness of partially observed
real matrices `(A, Ω)` inside `namespace Papers.arxiv_2604_23104`.

## Main declarations

* `Papers.arxiv_2604_23104.hasUniqueMatrixRankOneCompletion_iff_connected`,
  `Papers.arxiv_2604_23104.exists_rankOneCompletion_of_entirelyNonzero_sol`,
  `Papers.arxiv_2604_23104.isMatrixRankOneCompletable_iff_exists_entirelyNonzero_sol`,
  `Papers.arxiv_2604_23104.isEntirelyNonzero_of_mem_extractableSolSubspace_of_connected`,
  `Papers.arxiv_2604_23104.isRankOneExtractable_of_connected_of_completable`.
* `Papers.arxiv_2604_23104.isRankOneExtractable_iff_completable_of_connected`,
  `Papers.arxiv_2604_23104.isRankOneExtractable_iff_hasUniqueMatrixRankOneCompletion`,
  `Papers.arxiv_2604_23104.isRankOneExtractable_iff_connected`,
  `Papers.arxiv_2604_23104.tfae_extractable_unique_connected`.
* `Papers.arxiv_2604_23104.isRankOneExtractable_iff_transpose_of_completable`,
  `Papers.arxiv_2604_23104.isRankOneExtractable_iff_transpose_of_connected`.
* `Papers.arxiv_2604_23104.isRankOneExtractable_example22`,
  `Papers.arxiv_2604_23104.isRankOneExtractable_and_not_completable_example`,
  `Papers.arxiv_2604_23104.isRankOneExtractable_and_completable_and_not_unique_example`,
  `Papers.arxiv_2604_23104.connected_and_finrank_eq_zero_and_not_extractable_example`,
  `Papers.arxiv_2604_23104.isRankOneExtractable_and_not_transpose_example`.

## Source correspondence

Formalizes the main theorems and concrete benchmarks of Section 2 of
`arXiv:2604.23104v1`:
* Example 2.2 (lines 545–554): `isRankOneExtractable_example22`.
* Theorem 2.3: `hasUniqueMatrixRankOneCompletion_iff_connected` (i),
  `exists_rankOneCompletion_of_entirelyNonzero_sol` (ii),
  `isMatrixRankOneCompletable_iff_exists_entirelyNonzero_sol` (iii),
  `isEntirelyNonzero_of_mem_extractableSolSubspace_of_connected` and
  `isRankOneExtractable_of_connected_of_completable` (iv).
* Remarks (lines 729–764): `isRankOneExtractable_and_not_completable_example`,
  `isRankOneExtractable_and_completable_and_not_unique_example`,
  `connected_and_finrank_eq_zero_and_not_extractable_example`.
* Theorem 2.5:
  `isRankOneExtractable_iff_completable_of_connected` (i),
  `isRankOneExtractable_iff_hasUniqueMatrixRankOneCompletion`,
  `isRankOneExtractable_iff_connected`, and `tfae_extractable_unique_connected` (ii).
* Example 2.6 (lines 845–859) and Proposition 2.7:
  `isRankOneExtractable_and_not_transpose_example`,
  `isRankOneExtractable_iff_transpose_of_completable` (i),
  `isRankOneExtractable_iff_transpose_of_connected` (ii).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_23104

open Matrix

/-! ### 1. Main Characterization, Connectedness, and Transpose Theorems -/

section MainTheorems

variable {R_idx C_idx : Type*}

private lemma exists_entirelyNonzero_completion_of_completable {A : Matrix R_idx C_idx ℝ}
    {Ω : Finset (R_idx × C_idx)} (hA : ∀ p ∈ Ω, A p.1 p.2 ≠ 0)
    (hcomp : IsMatrixRankOneCompletable A Ω) :
    ∃ (a : R_idx → ℝ) (b : C_idx → ℝ),
      IsEntirelyNonzero a ∧ IsEntirelyNonzero b ∧ IsMatrixRankOneCompletion A Ω a b := by
  classical
  obtain ⟨a₀, b₀, hab₀⟩ := isMatrixRankOneCompletable_iff.mp hcomp
  rw [isMatrixRankOneCompletion_iff] at hab₀
  refine ⟨fun i ↦ if ∃ j, (i, j) ∈ Ω then a₀ i else 1,
    fun j ↦ if ∃ i, (i, j) ∈ Ω then b₀ j else 1,
    isEntirelyNonzero_iff.mpr fun i ↦ ?_, isEntirelyNonzero_iff.mpr fun j ↦ ?_,
    isMatrixRankOneCompletion_iff.mpr fun ⟨i, j⟩ hij ↦ ?_⟩
  · dsimp; split_ifs with hi
    · obtain ⟨j, hij⟩ := hi; exact left_ne_zero_of_mul (hab₀ (i, j) hij ▸ hA (i, j) hij)
    · exact one_ne_zero
  · dsimp; split_ifs with hj
    · obtain ⟨i, hij⟩ := hj; exact right_ne_zero_of_mul (hab₀ (i, j) hij ▸ hA (i, j) hij)
    · exact one_ne_zero
  · simp only [show ∃ j', (i, j') ∈ Ω from ⟨j, hij⟩, show ∃ i', (i', j) ∈ Ω from ⟨i, hij⟩,
      ↓reduceIte]
    exact hab₀ (i, j) hij

/-- Assume `R_idx` and `C_idx` are nonempty, `A` has nonzero observed entries on `Ω`, and `(A, Ω)`
is rank-one completable. Then `(A, Ω)` has a unique rank-one completion if and only if the
bipartite observation graph `obsBipartiteGraph Ω` is connected. -/
theorem hasUniqueMatrixRankOneCompletion_iff_connected [Nonempty R_idx] [Nonempty C_idx]
    {A : Matrix R_idx C_idx ℝ} {Ω : Finset (R_idx × C_idx)}
    (hA : ∀ p ∈ Ω, A p.1 p.2 ≠ 0) (hcomp : IsMatrixRankOneCompletable A Ω) :
    HasUniqueMatrixRankOneCompletion A Ω ↔ (obsBipartiteGraph Ω).Connected := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty R_idx›; obtain ⟨j₀⟩ := ‹Nonempty C_idx›
  constructor
  · intro huniq
    obtain ⟨a, b, ha_nz, hb_nz, hab⟩ := exists_entirelyNonzero_completion_of_completable hA hcomp
    rw [isEntirelyNonzero_iff] at ha_nz hb_nz
    have hab' := isMatrixRankOneCompletion_iff.mp hab
    have huniq2 := (hasUniqueMatrixRankOneCompletion_iff.mp huniq).2
    by_contra hnot_conn
    by_cases hisoL : ∃ i : R_idx, ∀ j : C_idx, (i, j) ∉ Ω
    · obtain ⟨i₁, hi₁⟩ := hisoL
      let u₁ : R_idx → ℝ := Function.update a i₁ 0
      have hu : IsMatrixRankOneCompletion A Ω u₁ b :=
        isMatrixRankOneCompletion_iff.mpr fun ⟨i, j⟩ hij ↦ by
          have hu₁i : u₁ i = a i := Function.update_of_ne (fun h : i = i₁ ↦ hi₁ j (h ▸ hij)) 0 a
          simpa [hu₁i] using hab' (i, j) hij
      obtain ⟨⟨α₁, hα₁, hscale⟩, _⟩ := huniq2 u₁ a b b hu hab
      have h0 : (0 : ℝ) = α₁ * a i₁ := by simpa [u₁] using congrFun hscale i₁
      exact hα₁ ((mul_eq_zero.mp h0.symm).resolve_right (ha_nz i₁))
    · by_cases hisoR : ∃ j : C_idx, ∀ i : R_idx, (i, j) ∉ Ω
      · obtain ⟨j₁, hj₁⟩ := hisoR
        let u₂ : C_idx → ℝ := Function.update b j₁ 0
        have hu : IsMatrixRankOneCompletion A Ω a u₂ :=
          isMatrixRankOneCompletion_iff.mpr fun ⟨i, j⟩ hij ↦ by
            have hu₂j : u₂ j = b j := Function.update_of_ne (fun h : j = j₁ ↦ hj₁ i (h ▸ hij)) 0 b
            simpa [hu₂j] using hab' (i, j) hij
        obtain ⟨_, ⟨α₂, hα₂, hscale⟩⟩ := huniq2 a a u₂ b hu hab
        have h0 : (0 : ℝ) = α₂ * b j₁ := by simpa [u₂] using congrFun hscale j₁
        exact hα₂ ((mul_eq_zero.mp h0.symm).resolve_right (hb_nz j₁))
      · push Not at hisoL hisoR
        have hnot_all : ¬ ∀ u₀ w₀ : R_idx ⊕ C_idx, (obsBipartiteGraph Ω).Reachable u₀ w₀ :=
          fun hall ↦ hnot_conn ⟨hall⟩
        push Not at hnot_all
        obtain ⟨u₀, w₀, hunreach⟩ := hnot_all
        let u₁ : R_idx → ℝ :=
          fun i ↦ if (obsBipartiteGraph Ω).Reachable u₀ (Sum.inl i) then 2 * a i else a i
        let u₂ : C_idx → ℝ :=
          fun j ↦ if (obsBipartiteGraph Ω).Reachable u₀ (Sum.inr j) then 2⁻¹ * b j else b j
        have hu : IsMatrixRankOneCompletion A Ω u₁ u₂ :=
          isMatrixRankOneCompletion_iff.mpr fun ⟨i, j⟩ hij ↦ by
            have hadj := (obsBipartiteGraph_adj_inl_inr Ω i j).mpr hij
            have hiff : (obsBipartiteGraph Ω).Reachable u₀ (Sum.inl i) ↔
                (obsBipartiteGraph Ω).Reachable u₀ (Sum.inr j) :=
              ⟨fun h ↦ h.trans hadj.reachable, fun h ↦ h.trans hadj.symm.reachable⟩
            by_cases hr : (obsBipartiteGraph Ω).Reachable u₀ (Sum.inl i)
            · simp only [u₁, u₂, hr, hiff.mp hr, ↓reduceIte, hab' (i, j) hij]; ring
            · have hr' : ¬ (obsBipartiteGraph Ω).Reachable u₀ (Sum.inr j) := fun h ↦ hr (hiff.mpr h)
              simp only [u₁, u₂, hr, hr', ↓reduceIte]; exact hab' (i, j) hij
        have hex_in : ∃ i₁ : R_idx, (obsBipartiteGraph Ω).Reachable u₀ (Sum.inl i₁) := by
          rcases u₀ with i₁ | j₁
          · exact ⟨i₁, .rfl⟩
          · obtain ⟨i₁, hij₁⟩ := hisoR j₁
            exact ⟨i₁, ((obsBipartiteGraph_adj_inr_inl Ω j₁ i₁).mpr hij₁).reachable⟩
        have hex_out : ∃ i₂ : R_idx, ¬ (obsBipartiteGraph Ω).Reachable u₀ (Sum.inl i₂) := by
          rcases w₀ with i₂ | j₂
          · exact ⟨i₂, hunreach⟩
          · obtain ⟨i₂, hij₂⟩ := hisoR j₂
            exact ⟨i₂, fun hr ↦
              hunreach (hr.trans ((obsBipartiteGraph_adj_inl_inr Ω i₂ j₂).mpr hij₂).reachable)⟩
        obtain ⟨i₁, hi₁⟩ := hex_in; obtain ⟨i₂, hi₂⟩ := hex_out
        obtain ⟨⟨α₁, _, hscale⟩, _⟩ := huniq2 u₁ a u₂ b hu hab
        have h2 : 2 * a i₁ = α₁ * a i₁ := by simpa [u₁, hi₁] using congrFun hscale i₁
        have h1 : 1 * a i₂ = α₁ * a i₂ := by simpa [u₁, hi₂] using congrFun hscale i₂
        linarith [(mul_right_cancel₀ (ha_nz i₁) h2).symm, (mul_right_cancel₀ (ha_nz i₂) h1).symm]
  · intro hconn
    refine hasUniqueMatrixRankOneCompletion_iff.mpr ⟨hcomp, fun u₁ v₁ u₂ v₂ hu hv ↦ ?_⟩
    rw [isMatrixRankOneCompletion_iff] at hu hv
    have hrow : ∀ i : R_idx, ∃ j : C_idx, (i, j) ∈ Ω := fun i ↦ by
      obtain ⟨w, hw⟩ := (hconn (Sum.inl i) (Sum.inr j₀)).nonempty_neighborSet_left Sum.inl_ne_inr
      rcases w with i' | j
      · exact False.elim (not_obsBipartiteGraph_adj_inl_inl Ω i i' hw)
      · exact ⟨j, (obsBipartiteGraph_adj_inl_inr Ω i j).mp hw⟩
    have hcol : ∀ j : C_idx, ∃ i : R_idx, (i, j) ∈ Ω := fun j ↦ by
      obtain ⟨w, hw⟩ := (hconn (Sum.inr j) (Sum.inl i₀)).nonempty_neighborSet_left Sum.inr_ne_inl
      rcases w with i | j'
      · exact ⟨i, (obsBipartiteGraph_adj_inr_inl Ω j i).mp hw⟩
      · exact False.elim (not_obsBipartiteGraph_adj_inr_inr Ω j j' hw)
    have hu₁_nz : ∀ i, u₁ i ≠ 0 := fun i ↦ by
      obtain ⟨j, hij⟩ := hrow i; exact left_ne_zero_of_mul (hu (i, j) hij ▸ hA (i, j) hij)
    have hv₁_nz : ∀ i, v₁ i ≠ 0 := fun i ↦ by
      obtain ⟨j, hij⟩ := hrow i; exact left_ne_zero_of_mul (hv (i, j) hij ▸ hA (i, j) hij)
    have hu₂_nz : ∀ j, u₂ j ≠ 0 := fun j ↦ by
      obtain ⟨i, hij⟩ := hcol j; exact right_ne_zero_of_mul (hu (i, j) hij ▸ hA (i, j) hij)
    let ratio : R_idx ⊕ C_idx → ℝ
      | Sum.inl i => u₁ i / v₁ i
      | Sum.inr j => v₂ j / u₂ j
    have hratio_adj : ∀ {x y : R_idx ⊕ C_idx},
        (obsBipartiteGraph Ω).Adj x y → ratio x = ratio y := by
      intro x y hadj
      rcases x with i | j <;> rcases y with i' | j'
      · exact False.elim (not_obsBipartiteGraph_adj_inl_inl Ω i i' hadj)
      · have hij := (obsBipartiteGraph_adj_inl_inr Ω i j').mp hadj
        dsimp [ratio]; rw [div_eq_div_iff (hv₁_nz i) (hu₂_nz j'), mul_comm (v₂ j')]
        exact (hu (i, j') hij).symm.trans (hv (i, j') hij)
      · have hij := (obsBipartiteGraph_adj_inr_inl Ω j i').mp hadj
        dsimp [ratio]; rw [div_eq_div_iff (hu₂_nz j) (hv₁_nz i'), mul_comm (v₂ j)]
        exact ((hu (i', j) hij).symm.trans (hv (i', j) hij)).symm
      · exact False.elim (not_obsBipartiteGraph_adj_inr_inr Ω j j' hadj)
    have hratio_walk : ∀ {x y : R_idx ⊕ C_idx} (p : (obsBipartiteGraph Ω).Walk x y),
        ratio x = ratio y := fun p ↦ by
      induction p with | nil => rfl | cons ha _ ih => exact (hratio_adj ha).trans ih
    have hratio_eq : ∀ x y : R_idx ⊕ C_idx, ratio x = ratio y :=
      fun x y ↦ (hconn x y).elim hratio_walk
    let α₁ : ℝ := ratio (Sum.inl i₀)
    have hα₁ : α₁ ≠ 0 := div_ne_zero (hu₁_nz i₀) (hv₁_nz i₀)
    refine ⟨⟨α₁, hα₁, funext fun i ↦ ?_⟩, ⟨α₁⁻¹, inv_ne_zero hα₁, funext fun j ↦ ?_⟩⟩
    · have hi : u₁ i / v₁ i = α₁ := hratio_eq (Sum.inl i) (Sum.inl i₀)
      simp only [Pi.smul_apply, smul_eq_mul, ← hi, div_mul_cancel₀ _ (hv₁_nz i)]
    · have hmul : v₂ j = α₁ * u₂ j :=
        (div_eq_iff (hu₂_nz j)).mp (hratio_eq (Sum.inr j) (Sum.inl i₀))
      simp only [Pi.smul_apply, smul_eq_mul, hmul, inv_mul_cancel_left₀ hα₁]

/-- Given an entirely nonzero solution `xHat ∈ extractableSolSubspace A Ω` for a matrix `A` with
nonzero observed entries on `Ω`, there exist entirely nonzero vectors `a : R_idx → ℝ` extending
`xHat` and `b : C_idx → ℝ` forming a rank-one completion of `(A, Ω)`. -/
theorem exists_rankOneCompletion_of_entirelyNonzero_sol [DecidableEq R_idx] [LinearOrder R_idx]
    {A : Matrix R_idx C_idx ℝ} {Ω : Finset (R_idx × C_idx)}
    (hA : ∀ p ∈ Ω, A p.1 p.2 ≠ 0) {xHat : obsRows Ω → ℝ}
    (hxHat : xHat ∈ extractableSolSubspace A Ω) (hnz : IsEntirelyNonzero xHat) :
    ∃ (a : R_idx → ℝ) (b : C_idx → ℝ),
      (∀ i : obsRows Ω, a i.1 = xHat i) ∧
        IsEntirelyNonzero a ∧ IsEntirelyNonzero b ∧ IsMatrixRankOneCompletion A Ω a b := by
  classical
  rw [isEntirelyNonzero_iff] at hnz
  let a : R_idx → ℝ := fun i ↦ if hi : i ∈ obsRows Ω then xHat ⟨i, hi⟩ else 1
  let b : C_idx → ℝ := fun j ↦
    if hj : ∃ i : R_idx, (i, j) ∈ Ω then
      let i := Classical.choose hj
      A i j / xHat ⟨i, mem_obsRows.mpr ⟨j, Classical.choose_spec hj⟩⟩
    else 1
  refine ⟨a, b, fun ⟨i, hi⟩ ↦ dite_eq_left hi,
    isEntirelyNonzero_iff.mpr fun i ↦ ?_, isEntirelyNonzero_iff.mpr fun j ↦ ?_,
    isMatrixRankOneCompletion_iff.mpr fun ⟨i, j⟩ hij ↦ ?_⟩
  · dsimp [a]; split_ifs with hi
    · exact hnz ⟨i, hi⟩
    · exact one_ne_zero
  · dsimp [b]; split_ifs with hj
    · exact div_ne_zero (hA _ (Classical.choose_spec hj)) (hnz _)
    · exact one_ne_zero
  · have hi : i ∈ obsRows Ω := mem_obsRows.mpr ⟨j, hij⟩
    have hj : ∃ i' : R_idx, (i', j) ∈ Ω := ⟨i, hij⟩
    let i₀ := Classical.choose hj
    have hi₀Ω : (i₀, j) ∈ Ω := Classical.choose_spec hj
    have hi₀ : i₀ ∈ obsRows Ω := mem_obsRows.mpr ⟨j, hi₀Ω⟩
    have hminor : A i j * xHat ⟨i₀, hi₀⟩ = A i₀ j * xHat ⟨i, hi⟩ :=
      (mem_extractableSolSubspace_iff_forall.mp hxHat) ⟨i, hi⟩ ⟨i₀, hi₀⟩ j hij hi₀Ω
    rw [show a i = xHat ⟨i, hi⟩ from dite_eq_left hi,
      show b j = A i₀ j / xHat ⟨i₀, hi₀⟩ from dite_eq_left hj]
    calc
      A i j = (A i j * xHat ⟨i₀, hi₀⟩) / xHat ⟨i₀, hi₀⟩ :=
        (mul_div_cancel_right₀ _ (hnz ⟨i₀, hi₀⟩)).symm
      _ = xHat ⟨i, hi⟩ * (A i₀ j / xHat ⟨i₀, hi₀⟩) := by rw [hminor]; ring

/-- When `A` has nonzero observed entries on `Ω`, `(A, Ω)` is rank-one completable iff the `2 × 2`
minor linear system admits an entirely nonzero solution `xHat ∈ extractableSolSubspace A Ω`. -/
theorem isMatrixRankOneCompletable_iff_exists_entirelyNonzero_sol
    [DecidableEq R_idx] [LinearOrder R_idx]
    {A : Matrix R_idx C_idx ℝ} {Ω : Finset (R_idx × C_idx)} (hA : ∀ p ∈ Ω, A p.1 p.2 ≠ 0) :
    IsMatrixRankOneCompletable A Ω ↔
      ∃ xHat ∈ extractableSolSubspace A Ω, IsEntirelyNonzero xHat := by
  constructor
  · intro hcomp
    obtain ⟨a, b, hab⟩ := isMatrixRankOneCompletable_iff.mp hcomp
    rw [isMatrixRankOneCompletion_iff] at hab
    refine ⟨fun i ↦ a i.1, mem_extractableSolSubspace_iff_forall.mpr fun i i' j hi hi' ↦ ?_,
      isEntirelyNonzero_iff.mpr fun ⟨i, hi⟩ ↦ ?_⟩
    · rw [hab (i.1, j) hi, hab (i'.1, j) hi']; ring
    · obtain ⟨j, hij⟩ := mem_obsRows.mp hi
      exact left_ne_zero_of_mul (hab (i, j) hij ▸ hA (i, j) hij)
  · rintro ⟨xHat, hxHat, hnz⟩
    obtain ⟨a, b, _, _, _, hab⟩ := exists_rankOneCompletion_of_entirelyNonzero_sol hA hxHat hnz
    exact isMatrixRankOneCompletable_iff.mpr ⟨a, b, hab⟩

/-- If `A` has nonzero observed entries on `Ω` and `obsBipartiteGraph Ω` is connected, then every
nontrivial solution `x ∈ extractableSolSubspace A Ω` (`x ≠ 0`) is entirely nonzero. -/
theorem isEntirelyNonzero_of_mem_extractableSolSubspace_of_connected
    [DecidableEq R_idx] [LinearOrder R_idx]
    {A : Matrix R_idx C_idx ℝ} {Ω : Finset (R_idx × C_idx)}
    (hA : ∀ p ∈ Ω, A p.1 p.2 ≠ 0) (hconn : (obsBipartiteGraph Ω).Connected)
    {x : obsRows Ω → ℝ} (hx : x ∈ extractableSolSubspace A Ω) (hne : x ≠ 0) :
    IsEntirelyNonzero x := by
  rw [isEntirelyNonzero_iff]
  have hex : ∃ i₀ : obsRows Ω, x i₀ ≠ 0 := by by_contra! hall; exact hne (funext hall)
  obtain ⟨i₀, hi₀_nz⟩ := hex
  let P : R_idx ⊕ C_idx → Prop
    | Sum.inl i => ∀ hi : i ∈ obsRows Ω, x ⟨i, hi⟩ ≠ 0
    | Sum.inr j => ∀ i : obsRows Ω, (i.1, j) ∈ Ω → x i ≠ 0
  have hP_adj : ∀ {u v : R_idx ⊕ C_idx}, (obsBipartiteGraph Ω).Adj u v → P u → P v := by
    intro u v hadj hPu
    rcases u with i | j <;> rcases v with i' | j'
    · exact False.elim (not_obsBipartiteGraph_adj_inl_inl Ω i i' hadj)
    · have hij' := (obsBipartiteGraph_adj_inl_inr Ω i j').mp hadj
      have hi : i ∈ obsRows Ω := mem_obsRows.mpr ⟨j', hij'⟩
      intro k hk
      have hminor := (mem_extractableSolSubspace_iff_forall.mp hx) ⟨i, hi⟩ k j' hij' hk
      exact right_ne_zero_of_mul (hminor.symm ▸ mul_ne_zero (hA (k.1, j') hk) (hPu hi))
    · exact fun hi' ↦ hPu ⟨i', hi'⟩ ((obsBipartiteGraph_adj_inr_inl Ω j i').mp hadj)
    · exact False.elim (not_obsBipartiteGraph_adj_inr_inr Ω j j' hadj)
  have hP_walk : ∀ {u v : R_idx ⊕ C_idx} (p : (obsBipartiteGraph Ω).Walk u v), P u → P v := by
    intro u v p
    induction p with | nil => exact id | cons ha _ ih => exact fun hPu ↦ ih (hP_adj ha hPu)
  have hPi₀ : P (Sum.inl i₀.1) := fun _ ↦ hi₀_nz
  exact fun i ↦ (hconn (Sum.inl i₀.1) (Sum.inl i.1)).elim (fun p ↦ hP_walk p hPi₀ i.2)

/-- If `R_idx` and `C_idx` are nonempty, `A` has nonzero observed entries on `Ω`,
`obsBipartiteGraph Ω` is connected, and `(A, Ω)` is rank-one completable, then `(A, Ω)` is
rank-one extractable. -/
theorem isRankOneExtractable_of_connected_of_completable
    [Nonempty R_idx] [DecidableEq R_idx] [LinearOrder R_idx] [Nonempty C_idx]
    {A : Matrix R_idx C_idx ℝ} {Ω : Finset (R_idx × C_idx)}
    (hA : ∀ p ∈ Ω, A p.1 p.2 ≠ 0) (hconn : (obsBipartiteGraph Ω).Connected)
    (hcomp : IsMatrixRankOneCompletable A Ω) : IsRankOneExtractable A Ω := by
  obtain ⟨i₀⟩ := ‹Nonempty R_idx›; obtain ⟨j₀⟩ := ‹Nonempty C_idx›
  obtain ⟨xHat, hxHat, hnz⟩ :=
    (isMatrixRankOneCompletable_iff_exists_entirelyNonzero_sol hA).mp hcomp
  have hi₀_obs : i₀ ∈ obsRows Ω := by
    obtain ⟨w, hw⟩ := (hconn (Sum.inl i₀) (Sum.inr j₀)).nonempty_neighborSet_left Sum.inl_ne_inr
    rcases w with i' | j
    · exact False.elim (not_obsBipartiteGraph_adj_inl_inl Ω i₀ i' hw)
    · exact mem_obsRows.mpr ⟨j, (obsBipartiteGraph_adj_inl_inr Ω i₀ j).mp hw⟩
  have hxHat_ne : xHat ≠ 0 :=
    fun h0 ↦ isEntirelyNonzero_iff.mp hnz ⟨i₀, hi₀_obs⟩ (congrFun h0 ⟨i₀, hi₀_obs⟩)
  have huniq := (hasUniqueMatrixRankOneCompletion_iff_connected hA hcomp).mpr hconn
  rw [isRankOneExtractable_iff_exists_nonzero_span]
  refine ⟨xHat, hxHat, hxHat_ne, fun w hw ↦ ?_⟩
  by_cases hw0 : w = 0
  · exact ⟨0, by simp [hw0]⟩
  · have hwnz := isEntirelyNonzero_of_mem_extractableSolSubspace_of_connected hA hconn hw hw0
    obtain ⟨aHat, bHat, haHat_ext, _, _, haHatbHat⟩ :=
      exists_rankOneCompletion_of_entirelyNonzero_sol hA hxHat hnz
    obtain ⟨aTil, bTil, haTil_ext, _, _, haTilbTil⟩ :=
      exists_rankOneCompletion_of_entirelyNonzero_sol hA hw hwnz
    obtain ⟨⟨τ, _, hτ⟩, _⟩ :=
      (hasUniqueMatrixRankOneCompletion_iff.mp huniq).2 aTil aHat bTil bHat haTilbTil haHatbHat
    refine ⟨τ, funext fun i ↦ ?_⟩
    have hτi : aTil i.1 = τ * aHat i.1 := by simpa using congrFun hτ i.1
    rw [Pi.smul_apply, smul_eq_mul, ← haHat_ext i, ← hτi, haTil_ext i]

/-- Under connectedness of `obsBipartiteGraph Ω` and nonzero observed entries, `(A, Ω)` is rank-one
extractable if and only if `(A, Ω)` is rank-one completable. -/
theorem isRankOneExtractable_iff_completable_of_connected
    [Nonempty R_idx] [DecidableEq R_idx] [LinearOrder R_idx] [Nonempty C_idx]
    {A : Matrix R_idx C_idx ℝ} {Ω : Finset (R_idx × C_idx)}
    (hA : ∀ p ∈ Ω, A p.1 p.2 ≠ 0) (hconn : (obsBipartiteGraph Ω).Connected) :
    IsRankOneExtractable A Ω ↔ IsMatrixRankOneCompletable A Ω := by
  refine ⟨fun hext ↦ ?_, isRankOneExtractable_of_connected_of_completable hA hconn⟩
  obtain ⟨xHat, hxHat, hxHat_ne⟩ := hext.exists_ne_zero
  exact (isMatrixRankOneCompletable_iff_exists_entirelyNonzero_sol hA).mpr
    ⟨xHat, hxHat,
      isEntirelyNonzero_of_mem_extractableSolSubspace_of_connected hA hconn hxHat hxHat_ne⟩

/-- Under row-fullness, column-fullness, nonzero observed entries, and rank-one completability,
`(A, Ω)` is rank-one extractable if and only if it has a unique rank-one completion. -/
theorem isRankOneExtractable_iff_hasUniqueMatrixRankOneCompletion
    [Nonempty R_idx] [Fintype R_idx] [DecidableEq R_idx] [LinearOrder R_idx]
    [Nonempty C_idx] [Fintype C_idx] [DecidableEq C_idx]
    {A : Matrix R_idx C_idx ℝ} {Ω : Finset (R_idx × C_idx)}
    (hA : ∀ p ∈ Ω, A p.1 p.2 ≠ 0) (hrow : IsRowFull Ω) (hcol : IsColFull Ω)
    (hcomp : IsMatrixRankOneCompletable A Ω) :
    IsRankOneExtractable A Ω ↔ HasUniqueMatrixRankOneCompletion A Ω := by
  constructor
  · intro hext
    refine hasUniqueMatrixRankOneCompletion_iff.mpr ⟨hcomp, fun u₁ v₁ u₂ v₂ hu hv ↦ ?_⟩
    rw [isMatrixRankOneCompletion_iff] at hu hv
    obtain ⟨i₀⟩ := ‹Nonempty R_idx›
    have hrow_all : ∀ i : R_idx, i ∈ obsRows Ω :=
      fun i ↦ mem_obsRows.mpr (isRowFull_iff.mp hrow i)
    let uHat₁ : obsRows Ω → ℝ := fun i ↦ u₁ i.1
    let vHat₁ : obsRows Ω → ℝ := fun i ↦ v₁ i.1
    have huHat₁_mem : uHat₁ ∈ extractableSolSubspace A Ω :=
      mem_extractableSolSubspace_iff_forall.mpr fun i i' j hi hi' ↦ by
        rw [hu (i.1, j) hi, hu (i'.1, j) hi']; ring
    have hvHat₁_mem : vHat₁ ∈ extractableSolSubspace A Ω :=
      mem_extractableSolSubspace_iff_forall.mpr fun i i' j hi hi' ↦ by
        rw [hv (i.1, j) hi, hv (i'.1, j) hi']; ring
    have hv₁_nz : ∀ i : R_idx, v₁ i ≠ 0 := fun i ↦ by
      obtain ⟨j, hij⟩ := isRowFull_iff.mp hrow i
      exact left_ne_zero_of_mul (hv (i, j) hij ▸ hA (i, j) hij)
    have hu₁_nz : ∀ i : R_idx, u₁ i ≠ 0 := fun i ↦ by
      obtain ⟨j, hij⟩ := isRowFull_iff.mp hrow i
      exact left_ne_zero_of_mul (hu (i, j) hij ▸ hA (i, j) hij)
    have hvHat₁_ne : vHat₁ ≠ 0 := fun h0 ↦ hv₁_nz i₀ (congrFun h0 ⟨i₀, hrow_all i₀⟩)
    obtain ⟨α₁, hα₁_eq⟩ := hext.exists_smul_eq hvHat₁_mem hvHat₁_ne huHat₁_mem
    have hα₁_nz : α₁ ≠ 0 := fun h0 ↦ by
      have hi₀ := congrFun hα₁_eq ⟨i₀, hrow_all i₀⟩
      simp only [h0, zero_smul, Pi.zero_apply] at hi₀; exact hu₁_nz i₀ hi₀
    have hu₁_scale : u₁ = α₁ • v₁ := funext fun i ↦ congrFun hα₁_eq ⟨i, hrow_all i⟩
    refine ⟨⟨α₁, hα₁_nz, hu₁_scale⟩, ⟨α₁⁻¹, inv_ne_zero hα₁_nz, funext fun j ↦ ?_⟩⟩
    obtain ⟨i, hij⟩ := isColFull_iff.mp hcol j
    have heq : α₁ * v₁ i * u₂ j = v₁ i * v₂ j := by
      have h1 := hu (i, j) hij
      rw [hu₁_scale, Pi.smul_apply, smul_eq_mul] at h1
      exact h1.symm.trans (hv (i, j) hij)
    have heq' : α₁ * u₂ j = v₂ j := mul_left_cancel₀ (hv₁_nz i) (by linarith)
    simp only [Pi.smul_apply, smul_eq_mul, ← heq', inv_mul_cancel_left₀ hα₁_nz]
  · exact fun huniq ↦ isRankOneExtractable_of_connected_of_completable hA
      ((hasUniqueMatrixRankOneCompletion_iff_connected hA hcomp).mp huniq) hcomp

/-- Under row-fullness, column-fullness, nonzero observed entries, and rank-one completability,
`(A, Ω)` is rank-one extractable if and only if `obsBipartiteGraph Ω` is connected. -/
theorem isRankOneExtractable_iff_connected
    [Nonempty R_idx] [Fintype R_idx] [DecidableEq R_idx] [LinearOrder R_idx]
    [Nonempty C_idx] [Fintype C_idx] [DecidableEq C_idx]
    {A : Matrix R_idx C_idx ℝ} {Ω : Finset (R_idx × C_idx)}
    (hA : ∀ p ∈ Ω, A p.1 p.2 ≠ 0) (hrow : IsRowFull Ω) (hcol : IsColFull Ω)
    (hcomp : IsMatrixRankOneCompletable A Ω) :
    IsRankOneExtractable A Ω ↔ (obsBipartiteGraph Ω).Connected :=
  (isRankOneExtractable_iff_hasUniqueMatrixRankOneCompletion hA hrow hcol hcomp).trans
    (hasUniqueMatrixRankOneCompletion_iff_connected hA hcomp)

/-- Under row-fullness, column-fullness, nonzero observed entries, and rank-one completability,
`IsRankOneExtractable A Ω`, `HasUniqueMatrixRankOneCompletion A Ω`, and
`(obsBipartiteGraph Ω).Connected` are pairwise equivalent. -/
theorem tfae_extractable_unique_connected
    [Nonempty R_idx] [Fintype R_idx] [DecidableEq R_idx] [LinearOrder R_idx]
    [Nonempty C_idx] [Fintype C_idx] [DecidableEq C_idx]
    {A : Matrix R_idx C_idx ℝ} {Ω : Finset (R_idx × C_idx)}
    (hA : ∀ p ∈ Ω, A p.1 p.2 ≠ 0) (hrow : IsRowFull Ω) (hcol : IsColFull Ω)
    (hcomp : IsMatrixRankOneCompletable A Ω) :
    List.TFAE [IsRankOneExtractable A Ω,
      HasUniqueMatrixRankOneCompletion A Ω, (obsBipartiteGraph Ω).Connected] := by
  refine List.tfae_of_forall (b := (obsBipartiteGraph Ω).Connected) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact isRankOneExtractable_iff_connected hA hrow hcol hcomp
  · exact hasUniqueMatrixRankOneCompletion_iff_connected hA hcomp
  · exact Iff.rfl

/-- If `A` has nonzero observed entries on `Ω` and `(A, Ω)` is rank-one completable, then `(A, Ω)`
is rank-one extractable if and only if `(Aᵀ, transposeObs Ω)` is rank-one extractable. -/
theorem isRankOneExtractable_iff_transpose_of_completable
    [DecidableEq R_idx] [LinearOrder R_idx] [DecidableEq C_idx] [LinearOrder C_idx]
    {A : Matrix R_idx C_idx ℝ} {Ω : Finset (R_idx × C_idx)}
    (hA : ∀ p ∈ Ω, A p.1 p.2 ≠ 0) (hcomp : IsMatrixRankOneCompletable A Ω) :
    IsRankOneExtractable A Ω ↔ IsRankOneExtractable Aᵀ (transposeObs Ω) := by
  by_cases hΩ : Ω.Nonempty
  · obtain ⟨p₀, hp₀⟩ := hΩ
    have : Nonempty (obsRows Ω) := ⟨⟨p₀.1, mem_obsRows.mpr ⟨p₀.2, hp₀⟩⟩⟩
    have : Nonempty (obsCols Ω) := ⟨⟨p₀.2, mem_obsCols.mpr ⟨p₀.1, hp₀⟩⟩⟩
    let A_sub : Matrix (obsRows Ω) (obsCols Ω) ℝ := A.submatrix Subtype.val Subtype.val
    let Ω_sub : Finset (obsRows Ω × obsCols Ω) := Finset.univ.filter fun p ↦ (p.1.1, p.2.1) ∈ Ω
    have hrow_sub : IsRowFull Ω_sub := isRowFull_iff.mpr fun ⟨i, hi⟩ ↦ by
      obtain ⟨j, hij⟩ := mem_obsRows.mp hi
      exact ⟨⟨j, mem_obsCols.mpr ⟨i, hij⟩⟩, by simp [Ω_sub, hij]⟩
    have hcol_sub : IsColFull Ω_sub := isColFull_iff.mpr fun ⟨j, hj⟩ ↦ by
      obtain ⟨i, hij⟩ := mem_obsCols.mp hj
      exact ⟨⟨i, mem_obsRows.mpr ⟨j, hij⟩⟩, by simp [Ω_sub, hij]⟩
    have hA_sub : ∀ p ∈ Ω_sub, A_sub p.1 p.2 ≠ 0 := fun p hp ↦
      hA (p.1.1, p.2.1) (Finset.mem_filter.mp hp).2
    have hcomp_sub : IsMatrixRankOneCompletable A_sub Ω_sub := by
      obtain ⟨a, b, hab⟩ := isMatrixRankOneCompletable_iff.mp hcomp
      rw [isMatrixRankOneCompletion_iff] at hab
      exact isMatrixRankOneCompletable_iff.mpr ⟨fun i ↦ a i.1, fun j ↦ b j.1,
        isMatrixRankOneCompletion_iff.mpr fun p hp ↦
          hab (p.1.1, p.2.1) (Finset.mem_filter.mp hp).2⟩
    let eR : obsRows Ω ≃ obsRows Ω_sub :=
      ⟨fun i ↦ ⟨i, (isRowFull_def Ω_sub).mp hrow_sub ▸ Finset.mem_univ i⟩, Subtype.val,
        fun _ ↦ rfl, fun _ ↦ Subtype.ext rfl⟩
    let eC : obsCols Ω ≃ obsCols Ω_sub :=
      ⟨fun j ↦ ⟨j, (isColFull_def Ω_sub).mp hcol_sub ▸ Finset.mem_univ j⟩, Subtype.val,
        fun _ ↦ rfl, fun _ ↦ Subtype.ext rfl⟩
    have hfin₁ : Module.finrank ℝ (extractableSolSubspace A Ω) =
        Module.finrank ℝ (extractableSolSubspace A_sub Ω_sub) :=
      finrank_extractableSolSubspace_eq_of_obsEquiv eR eC
        (fun i j ↦ by simp [Ω_sub, eR, eC]) (fun _ _ _ ↦ rfl)
    let eRt : obsRows (transposeObs Ω) ≃ obsRows (transposeObs Ω_sub) :=
      ⟨fun j ↦ ⟨⟨j.1, obsRows_transposeObs Ω ▸ j.2⟩, by
          rw [obsRows_transposeObs, (isColFull_def Ω_sub).mp hcol_sub]; exact Finset.mem_univ _⟩,
        fun j ↦ ⟨j.1.1, by rw [obsRows_transposeObs]; exact j.1.2⟩,
        fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext (Subtype.ext rfl)⟩
    let eCt : obsCols (transposeObs Ω) ≃ obsCols (transposeObs Ω_sub) :=
      ⟨fun i ↦ ⟨⟨i.1, obsCols_transposeObs Ω ▸ i.2⟩, by
          rw [obsCols_transposeObs, (isRowFull_def Ω_sub).mp hrow_sub]; exact Finset.mem_univ _⟩,
        fun i ↦ ⟨i.1.1, by rw [obsCols_transposeObs]; exact i.1.2⟩,
        fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext (Subtype.ext rfl)⟩
    have hfin₂ : Module.finrank ℝ (extractableSolSubspace Aᵀ (transposeObs Ω)) =
        Module.finrank ℝ (extractableSolSubspace A_subᵀ (transposeObs Ω_sub)) :=
      finrank_extractableSolSubspace_eq_of_obsEquiv eRt eCt
        (fun j i ↦ by simp [Ω_sub, eRt, eCt]) (fun _ _ _ ↦ rfl)
    have hA_sub_t : ∀ p ∈ transposeObs Ω_sub, A_subᵀ p.1 p.2 ≠ 0 :=
      fun ⟨j, i⟩ hp ↦ hA_sub (i, j) (mem_transposeObs.mp hp)
    have heq₁ : IsRankOneExtractable A Ω ↔ IsRankOneExtractable A_sub Ω_sub := by
      rw [isRankOneExtractable_iff, isRankOneExtractable_iff, hfin₁]
    have heq₂ : IsRankOneExtractable Aᵀ (transposeObs Ω) ↔
        IsRankOneExtractable A_subᵀ (transposeObs Ω_sub) := by
      rw [isRankOneExtractable_iff, isRankOneExtractable_iff, hfin₂]
    rw [heq₁, heq₂, isRankOneExtractable_iff_connected hA_sub hrow_sub hcol_sub hcomp_sub,
      isRankOneExtractable_iff_connected hA_sub_t (isRowFull_transposeObs_iff.mpr hcol_sub)
        (isColFull_transposeObs_iff.mpr hrow_sub)
        ((isMatrixRankOneCompletable_transpose A_sub Ω_sub).mpr hcomp_sub),
      obsBipartiteGraph_transposeObs_connected_iff]
  · rw [Finset.not_nonempty_iff_eq_empty] at hΩ; subst hΩ
    have : IsEmpty (obsRows (∅ : Finset (R_idx × C_idx))) := ⟨fun ⟨_, h⟩ ↦ by simp at h⟩
    have : IsEmpty (obsRows (transposeObs (∅ : Finset (R_idx × C_idx)))) :=
      ⟨fun ⟨_, h⟩ ↦ by simp at h⟩
    have hf₁ : Module.finrank ℝ (extractableSolSubspace A ∅) = 0 :=
      Module.finrank_zero_of_subsingleton
    have hf₂ : Module.finrank ℝ
        (extractableSolSubspace Aᵀ (transposeObs (∅ : Finset (R_idx × C_idx)))) = 0 :=
      Module.finrank_zero_of_subsingleton
    rw [isRankOneExtractable_iff, isRankOneExtractable_iff, hf₁, hf₂]

/-- If `R_idx` and `C_idx` are nonempty, `A` has nonzero observed entries on `Ω`, and
`obsBipartiteGraph Ω` is connected, then `(A, Ω)` is rank-one extractable if and only if
`(Aᵀ, transposeObs Ω)` is rank-one extractable. -/
theorem isRankOneExtractable_iff_transpose_of_connected
    [Nonempty R_idx] [DecidableEq R_idx] [LinearOrder R_idx]
    [Nonempty C_idx] [DecidableEq C_idx] [LinearOrder C_idx]
    {A : Matrix R_idx C_idx ℝ} {Ω : Finset (R_idx × C_idx)}
    (hA : ∀ p ∈ Ω, A p.1 p.2 ≠ 0) (hconn : (obsBipartiteGraph Ω).Connected) :
    IsRankOneExtractable A Ω ↔ IsRankOneExtractable Aᵀ (transposeObs Ω) := by
  have hA_t : ∀ p ∈ transposeObs Ω, Aᵀ p.1 p.2 ≠ 0 :=
    fun ⟨j, i⟩ hp ↦ hA (i, j) (mem_transposeObs.mp hp)
  rw [isRankOneExtractable_iff_completable_of_connected hA hconn,
    isRankOneExtractable_iff_completable_of_connected hA_t
      ((obsBipartiteGraph_transposeObs_connected_iff Ω).mpr hconn),
    isMatrixRankOneCompletable_transpose]

end MainTheorems

/-! ### 2. Concrete Benchmarks and Sharpness Counterexamples -/

section Examples

private lemma finrank_submodule_eq_one_of_coord {ι : Type*} (S : Submodule ℝ (ι → ℝ))
    (v : ι → ℝ) (i₀ : ι) (hv₀ : v i₀ = 1) (hvS : v ∈ S) (hS : ∀ x ∈ S, x = x i₀ • v) :
    Module.finrank ℝ S = 1 := by
  let e : ℝ ≃ₗ[ℝ] S :=
    { toFun := fun c ↦ ⟨c • v, S.smul_mem c hvS⟩, invFun := fun x ↦ x.1 i₀
      left_inv := fun c ↦ by simp [hv₀], right_inv := fun x ↦ Subtype.ext (hS x.1 x.2).symm
      map_add' := fun c₁ c₂ ↦ Subtype.ext (add_smul c₁ c₂ v)
      map_smul' := fun r c ↦ Subtype.ext (mul_smul r c v) }
  exact e.finrank_eq.symm.trans (Module.finrank_self ℝ)

/-- Benchmark `3 × 3` matrix with observed entries `A 0 0 = 2`, `A 0 1 = -4`, `A 0 2 = 6`,
`A 1 0 = 3`, `A 1 1 = -6`, `A 2 0 = -1`. -/
def example22Matrix : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun
  | 0, 0 => 2 | 0, 1 => -4 | 0, 2 => 6 | 1, 0 => 3 | 1, 1 => -6 | 2, 0 => -1 | _, _ => 0

/-- Observation set `{(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0)}` for `example22Matrix`. -/
def example22Obs : Finset (Fin 3 × Fin 3) := {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0)}

/-- The `3 × 3` partially observed matrix `(example22Matrix, example22Obs)` has observed row and
column sets equal to `Finset.univ` and is rank-one extractable. -/
theorem isRankOneExtractable_example22 :
    obsRows example22Obs = Finset.univ ∧ obsCols example22Obs = Finset.univ ∧
      IsRankOneExtractable example22Matrix example22Obs := by
  refine ⟨by rw [obsRows_def, example22Obs]; decide, by rw [obsCols_def, example22Obs]; decide,
    isRankOneExtractable_of_connected_of_completable ?_ ?_ ?_⟩
  · intro p hp; fin_cases hp <;> norm_num [example22Matrix]
  · rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨Sum.inl 0, fun w ↦ ?_⟩
    have h00 : (obsBipartiteGraph example22Obs).Adj (Sum.inl 0) (Sum.inr 0) :=
      (obsBipartiteGraph_adj_inl_inr _ 0 0).mpr (by rw [example22Obs]; decide)
    rcases w with i | j
    · fin_cases i
      · exact .rfl
      · exact h00.reachable.trans
          ((obsBipartiteGraph_adj_inr_inl _ 0 1).mpr (by rw [example22Obs]; decide)).reachable
      · exact h00.reachable.trans
          ((obsBipartiteGraph_adj_inr_inl _ 0 2).mpr (by rw [example22Obs]; decide)).reachable
    · fin_cases j <;>
        exact ((obsBipartiteGraph_adj_inl_inr _ 0 _).mpr (by rw [example22Obs]; decide)).reachable
  · refine isMatrixRankOneCompletable_iff.mpr
      ⟨![2, 3, -1], ![1, -2, 3], isMatrixRankOneCompletion_iff.mpr fun p hp ↦ ?_⟩
    fin_cases hp <;> norm_num [example22Matrix]

/-- Counterexample `2 × 2` matrix (`A 0 0 = 1`, `A 1 0 = 0`, `A 1 1 = 1`) showing that rank-one
extractability does not imply rank-one completability when observed entries may vanish. -/
def extractableNotCompletableMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => 1 | 1, 0 => 0 | 1, 1 => 1 | _, _ => 0

/-- Observation set `{(0, 0), (1, 0), (1, 1)}` for `extractableNotCompletableMatrix`. -/
def extractableNotCompletableObs : Finset (Fin 2 × Fin 2) := {(0, 0), (1, 0), (1, 1)}

/-- `(extractableNotCompletableMatrix, extractableNotCompletableObs)` is rank-one extractable, yet
is not rank-one completable. -/
theorem isRankOneExtractable_and_not_completable_example :
    IsRankOneExtractable extractableNotCompletableMatrix extractableNotCompletableObs ∧
      ¬ IsMatrixRankOneCompletable
        extractableNotCompletableMatrix extractableNotCompletableObs := by
  constructor
  · rw [isRankOneExtractable_iff]
    have h0 : (0 : Fin 2) ∈ obsRows extractableNotCompletableObs :=
      mem_obsRows.mpr ⟨0, by decide⟩
    have h1 : (1 : Fin 2) ∈ obsRows extractableNotCompletableObs :=
      mem_obsRows.mpr ⟨0, by decide⟩
    refine finrank_submodule_eq_one_of_coord _ (fun i ↦ if i.1 = 0 then 1 else 0) ⟨0, h0⟩ (by simp)
      (mem_extractableSolSubspace_iff.mpr fun ⟨i, _⟩ ⟨i', _⟩ j hi hi' hlt ↦ by
        fin_cases i <;> fin_cases i' <;> fin_cases j <;>
          simp_all [extractableNotCompletableMatrix, extractableNotCompletableObs]) fun x hx ↦ ?_
    have hminor := (mem_extractableSolSubspace_iff.mp hx) ⟨0, h0⟩ ⟨1, h1⟩ 0
      (by dsimp; decide) (by dsimp; decide) (by dsimp; decide)
    have hx1 : x ⟨1, h1⟩ = 0 := by simpa [extractableNotCompletableMatrix] using hminor
    ext ⟨i, hi⟩; fin_cases i <;> simp [hx1]
  · intro hcomp
    obtain ⟨a, b, hab⟩ := isMatrixRankOneCompletable_iff.mp hcomp
    rw [isMatrixRankOneCompletion_iff] at hab
    have h00 : (1 : ℝ) = a 0 * b 0 := hab (0, 0) (by decide)
    have h10 : (0 : ℝ) = a 1 * b 0 := hab (1, 0) (by decide)
    have h11 : (1 : ℝ) = a 1 * b 1 := hab (1, 1) (by decide)
    have ha1 : a 1 = 0 :=
      (mul_eq_zero.mp h10.symm).resolve_right (right_ne_zero_of_mul (h00 ▸ one_ne_zero))
    rw [ha1, zero_mul] at h11; exact one_ne_zero h11

/-- Counterexample `2 × 2` matrix (`A 0 0 = 1`, `A 1 0 = 2`) showing that rank-one extractability
and rank-one completability do not imply uniqueness or graph connectedness when `Ω` is not
column-full. -/
def extractableNotUniqueMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => 1 | 1, 0 => 2 | _, _ => 0

/-- Observation set `{(0, 0), (1, 0)}` for `extractableNotUniqueMatrix`. -/
def extractableNotUniqueObs : Finset (Fin 2 × Fin 2) := {(0, 0), (1, 0)}

/-- `(extractableNotUniqueMatrix, extractableNotUniqueObs)` is rank-one extractable and rank-one
completable, yet lacks a unique rank-one completion and has a disconnected observation graph. -/
theorem isRankOneExtractable_and_completable_and_not_unique_example :
    IsRankOneExtractable extractableNotUniqueMatrix extractableNotUniqueObs ∧
      IsMatrixRankOneCompletable extractableNotUniqueMatrix extractableNotUniqueObs ∧
      ¬ HasUniqueMatrixRankOneCompletion extractableNotUniqueMatrix extractableNotUniqueObs ∧
      ¬ (obsBipartiteGraph extractableNotUniqueObs).Connected := by
  have hA : ∀ p ∈ extractableNotUniqueObs, extractableNotUniqueMatrix p.1 p.2 ≠ 0 := by
    intro p hp; fin_cases hp <;> norm_num [extractableNotUniqueMatrix]
  have hcomp : IsMatrixRankOneCompletable extractableNotUniqueMatrix extractableNotUniqueObs := by
    refine isMatrixRankOneCompletable_iff.mpr
      ⟨![1, 2], ![1, 1], isMatrixRankOneCompletion_iff.mpr fun p hp ↦ ?_⟩
    fin_cases hp <;> norm_num [extractableNotUniqueMatrix]
  have hnot_conn : ¬ (obsBipartiteGraph extractableNotUniqueObs).Connected := fun hconn ↦ by
    have h1 : (1 : Fin 2) ∈ obsCols extractableNotUniqueObs := by
      rw [(isColFull_def extractableNotUniqueObs).mp (isColFull_of_connected hconn)]
      exact Finset.mem_univ 1
    rw [obsCols_def, extractableNotUniqueObs] at h1; revert h1; decide
  refine ⟨?_, hcomp, fun huniq ↦
    hnot_conn ((hasUniqueMatrixRankOneCompletion_iff_connected hA hcomp).mp huniq), hnot_conn⟩
  rw [isRankOneExtractable_iff]
  have h0 : (0 : Fin 2) ∈ obsRows extractableNotUniqueObs := mem_obsRows.mpr ⟨0, by decide⟩
  have h1 : (1 : Fin 2) ∈ obsRows extractableNotUniqueObs := mem_obsRows.mpr ⟨0, by decide⟩
  refine finrank_submodule_eq_one_of_coord _ (fun i ↦ if i.1 = 0 then 1 else 2) ⟨0, h0⟩ (by simp)
    (mem_extractableSolSubspace_iff.mpr fun ⟨i, _⟩ ⟨i', _⟩ j hi hi' hlt ↦ by
      fin_cases i <;> fin_cases i' <;> fin_cases j <;>
        simp_all [extractableNotUniqueMatrix, extractableNotUniqueObs]) fun x hx ↦ ?_
  have hminor := (mem_extractableSolSubspace_iff.mp hx) ⟨0, h0⟩ ⟨1, h1⟩ 0
    (by dsimp; decide) (by dsimp; decide) (by dsimp; decide)
  have hx1 : x ⟨1, h1⟩ = 2 * x ⟨0, h0⟩ := by
    simp only [extractableNotUniqueMatrix, of_apply] at hminor; linarith
  ext ⟨i, hi⟩; fin_cases i
  · simp
  · simpa [mul_comm] using hx1

/-- Counterexample `3 × 3` matrix (`A 0 0 = 1`, `A 0 1 = 1`, `A 1 0 = 2`, `A 1 1 = 3`,
`A 1 2 = 4`, `A 2 1 = 5`) showing that connectedness does not imply rank-one extractability. -/
def connectedNotExtractableMatrix : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun
  | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 2 | 1, 1 => 3 | 1, 2 => 4 | 2, 1 => 5 | _, _ => 0

/-- Observation set `{(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 1)}` for
`connectedNotExtractableMatrix`. -/
def connectedNotExtractableObs : Finset (Fin 3 × Fin 3) :=
  {(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 1)}

/-- `(connectedNotExtractableMatrix, connectedNotExtractableObs)` has a connected bipartite
observation graph, yet its minor solution subspace is `0`-dimensional and not extractable. -/
theorem connected_and_finrank_eq_zero_and_not_extractable_example :
    (obsBipartiteGraph connectedNotExtractableObs).Connected ∧
      Module.finrank ℝ
        (extractableSolSubspace connectedNotExtractableMatrix connectedNotExtractableObs) = 0 ∧
      ¬ IsRankOneExtractable connectedNotExtractableMatrix connectedNotExtractableObs := by
  have hconn : (obsBipartiteGraph connectedNotExtractableObs).Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨Sum.inl 1, fun w ↦ ?_⟩
    have h11 : (obsBipartiteGraph connectedNotExtractableObs).Adj (Sum.inl 1) (Sum.inr 1) :=
      (obsBipartiteGraph_adj_inl_inr _ 1 1).mpr (by decide)
    rcases w with i | j
    · fin_cases i
      · exact h11.reachable.trans ((obsBipartiteGraph_adj_inr_inl _ 1 0).mpr (by decide)).reachable
      · exact .rfl
      · exact h11.reachable.trans ((obsBipartiteGraph_adj_inr_inl _ 1 2).mpr (by decide)).reachable
    · fin_cases j <;> exact ((obsBipartiteGraph_adj_inl_inr _ 1 _).mpr (by decide)).reachable
  have hbot :
      extractableSolSubspace connectedNotExtractableMatrix connectedNotExtractableObs = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro x hx
    have h0 : (0 : Fin 3) ∈ obsRows connectedNotExtractableObs := mem_obsRows.mpr ⟨0, by decide⟩
    have h1 : (1 : Fin 3) ∈ obsRows connectedNotExtractableObs := mem_obsRows.mpr ⟨0, by decide⟩
    have h2 : (2 : Fin 3) ∈ obsRows connectedNotExtractableObs := mem_obsRows.mpr ⟨1, by decide⟩
    have eq1 := (mem_extractableSolSubspace_iff.mp hx) ⟨0, h0⟩ ⟨1, h1⟩ 0
      (by dsimp; decide) (by dsimp; decide) (by dsimp; decide)
    have eq2 := (mem_extractableSolSubspace_iff.mp hx) ⟨0, h0⟩ ⟨1, h1⟩ 1
      (by dsimp; decide) (by dsimp; decide) (by dsimp; decide)
    have eq3 := (mem_extractableSolSubspace_iff.mp hx) ⟨0, h0⟩ ⟨2, h2⟩ 1
      (by dsimp; decide) (by dsimp; decide) (by dsimp; decide)
    simp only [connectedNotExtractableMatrix, of_apply] at eq1 eq2 eq3
    ext ⟨i, _⟩; fin_cases i <;> simp <;> linarith
  have hfin0 : Module.finrank ℝ
      (extractableSolSubspace connectedNotExtractableMatrix connectedNotExtractableObs) = 0 := by
    rw [hbot, finrank_bot]
  exact ⟨hconn, hfin0, by simp [isRankOneExtractable_iff, hfin0]⟩

/-- Counterexample `3 × 3` matrix (`A 0 0 = A 0 1 = 1`, `A 1 0 = A 1 2 = A 2 0 = 0`) showing that
rank-one extractability of `(A, Ω)` does not imply rank-one extractability of
`(Aᵀ, transposeObs Ω)` when observed entries may be zero. -/
def transposeAsymmetryMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun | 0, 0 => 1 | 0, 1 => 1 | _, _ => 0

/-- Observation set `{(0, 0), (0, 1), (1, 0), (1, 2), (2, 0)}` for `transposeAsymmetryMatrix`. -/
def transposeAsymmetryObs : Finset (Fin 3 × Fin 3) := {(0, 0), (0, 1), (1, 0), (1, 2), (2, 0)}

/-- For `(A, Ω) = (transposeAsymmetryMatrix, transposeAsymmetryObs)`, `(A, Ω)` is rank-one
extractable, whereas `extractableSolSubspace Aᵀ (transposeObs Ω)` has dimension `2`, so
`(Aᵀ, transposeObs Ω)` is not rank-one extractable. -/
theorem isRankOneExtractable_and_not_transpose_example :
    IsRankOneExtractable transposeAsymmetryMatrix transposeAsymmetryObs ∧
      Module.finrank ℝ
        (extractableSolSubspace transposeAsymmetryMatrixᵀ
          (transposeObs transposeAsymmetryObs)) = 2 ∧
      ¬ IsRankOneExtractable transposeAsymmetryMatrixᵀ (transposeObs transposeAsymmetryObs) := by
  have hext : IsRankOneExtractable transposeAsymmetryMatrix transposeAsymmetryObs := by
    rw [isRankOneExtractable_iff]
    have h0 : (0 : Fin 3) ∈ obsRows transposeAsymmetryObs := mem_obsRows.mpr ⟨0, by decide⟩
    have h1 : (1 : Fin 3) ∈ obsRows transposeAsymmetryObs := mem_obsRows.mpr ⟨0, by decide⟩
    have h2 : (2 : Fin 3) ∈ obsRows transposeAsymmetryObs := mem_obsRows.mpr ⟨0, by decide⟩
    refine finrank_submodule_eq_one_of_coord _ (fun i ↦ if i.1 = 0 then 1 else 0) ⟨0, h0⟩ (by simp)
      (mem_extractableSolSubspace_iff.mpr fun ⟨i, _⟩ ⟨i', _⟩ j hi hi' hlt ↦ by
        fin_cases i <;> fin_cases i' <;> fin_cases j <;>
          simp_all [transposeAsymmetryMatrix, transposeAsymmetryObs]) fun x hx ↦ ?_
    have eq1 := (mem_extractableSolSubspace_iff.mp hx) ⟨0, h0⟩ ⟨1, h1⟩ 0
      (by dsimp; decide) (by dsimp; decide) (by dsimp; decide)
    have eq2 := (mem_extractableSolSubspace_iff.mp hx) ⟨0, h0⟩ ⟨2, h2⟩ 0
      (by dsimp; decide) (by dsimp; decide) (by dsimp; decide)
    simp only [transposeAsymmetryMatrix, of_apply] at eq1 eq2
    have hx1 : x ⟨1, h1⟩ = 0 := by linarith
    have hx2 : x ⟨2, h2⟩ = 0 := by linarith
    ext ⟨i, hi⟩; fin_cases i <;> simp [hx1, hx2]
  have hfin2 : Module.finrank ℝ
      (extractableSolSubspace transposeAsymmetryMatrixᵀ
        (transposeObs transposeAsymmetryObs)) = 2 := by
    let S := extractableSolSubspace transposeAsymmetryMatrixᵀ (transposeObs transposeAsymmetryObs)
    have h0 : (0 : Fin 3) ∈ obsRows (transposeObs transposeAsymmetryObs) := by
      rw [obsRows_transposeObs]; exact mem_obsCols.mpr ⟨0, by decide⟩
    have h1 : (1 : Fin 3) ∈ obsRows (transposeObs transposeAsymmetryObs) := by
      rw [obsRows_transposeObs]; exact mem_obsCols.mpr ⟨0, by decide⟩
    have h2 : (2 : Fin 3) ∈ obsRows (transposeObs transposeAsymmetryObs) := by
      rw [obsRows_transposeObs]; exact mem_obsCols.mpr ⟨1, by decide⟩
    let mkVec (p : ℝ × ℝ) : obsRows (transposeObs transposeAsymmetryObs) → ℝ :=
      fun j ↦ if j.1 = 2 then p.2 else p.1
    have hmkVec_mem (p : ℝ × ℝ) : mkVec p ∈ S :=
      mem_extractableSolSubspace_iff.mpr fun ⟨j, _⟩ ⟨j', _⟩ i hj hj' hlt ↦ by
        rw [mem_transposeObs] at hj hj'
        fin_cases j <;> fin_cases j' <;> fin_cases i <;>
          simp_all [mkVec, transposeAsymmetryMatrix, transposeAsymmetryObs]
    have hS_char : ∀ y ∈ S, y = mkVec (y ⟨0, h0⟩, y ⟨2, h2⟩) := fun y hy ↦ by
      have eq01 := (mem_extractableSolSubspace_iff.mp hy) ⟨0, h0⟩ ⟨1, h1⟩ 0
        (mem_transposeObs.mpr (by dsimp; decide))
        (mem_transposeObs.mpr (by dsimp; decide)) (by dsimp; decide)
      simp only [transpose_apply, transposeAsymmetryMatrix, of_apply] at eq01
      have hy1 : y ⟨1, h1⟩ = y ⟨0, h0⟩ := by linarith
      ext ⟨j, hj⟩; fin_cases j <;> simp [mkVec, hy1]
    let e : (ℝ × ℝ) ≃ₗ[ℝ] S :=
      { toFun := fun p ↦ ⟨mkVec p, hmkVec_mem p⟩, invFun := fun y ↦ (y.1 ⟨0, h0⟩, y.1 ⟨2, h2⟩)
        left_inv := fun ⟨a, b⟩ ↦ by simp [mkVec]
        right_inv := fun y ↦ Subtype.ext (hS_char y.1 y.2).symm
        map_add' := fun p q ↦ by ext j; dsimp [mkVec]; split_ifs <;> rfl
        map_smul' := fun r p ↦ by ext j; dsimp [mkVec]; split_ifs <;> rfl }
    rw [← e.finrank_eq, Module.finrank_prod, Module.finrank_self]
  exact ⟨hext, hfin2, by simp [isRankOneExtractable_iff, hfin2]⟩

end Examples

end Papers.arxiv_2604_23104
