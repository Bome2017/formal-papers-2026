/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alekos Cecchin, Luca Di Persio, Nicola
   Fraccarolo, "A uniqueness result for finite-state mean field games with non-separable
   Hamiltonian", arXiv:2607.22537, https://arxiv.org/abs/2607.22537. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22537.ControlledCTMC

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Matrix.Normed
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Synchronous Coupling and Exponential Contraction (Lemma 2)

Formalization of the synchronous coupling construction and Lemma 2 (`\label{lem:coupling}`,
exponential contraction in the discrete metric $\rho(x, y) = \mathbf{1}_{x \neq y}$) from
Section 2.4 of Alekos Cecchin, Luca Di Persio, and Nicola
Fraccarolo, *A uniqueness result for finite-state mean field games with non-separable
Hamiltonian* (`arXiv:2607.22537`, `Submission_arXiv.tex`).

## Main declarations

* **Synchronous coupling generator and marginal projections**:
  `Papers.arxiv_2607_22537.syncCouplingOffDiag`,
  `Papers.arxiv_2607_22537.syncCouplingMatrix`,
  `Papers.arxiv_2607_22537.isMarkovGenerator_syncCouplingMatrix`,
  `Papers.arxiv_2607_22537.syncCouplingMatrix_sum_snd`,
  `Papers.arxiv_2607_22537.syncCouplingMatrix_sum_fst`,
  `Papers.arxiv_2607_22537.syncCouplingGenerator`,
  `Papers.arxiv_2607_22537.isLocallyIntegrableGenerator_syncCouplingGenerator`,
  `Papers.arxiv_2607_22537.syncCouplingLaw`,
  `Papers.arxiv_2607_22537.syncCouplingLaw_map_fst`,
  `Papers.arxiv_2607_22537.syncCouplingLaw_map_snd`.
* **Lemma 2**:
  `Papers.arxiv_2607_22537.syncCouplingMatrix_discreteRho_le`,
  `Papers.arxiv_2607_22537.integral_discreteRho_syncCouplingLaw_le`,
  `Papers.arxiv_2607_22537.prob_ne_syncCouplingLaw_le`,
  `Papers.arxiv_2607_22537.exists_synchronous_coupling`.

## Source correspondence

Read against `Submission_arXiv.tex` (`arXiv:2607.22537`):

* `\label{sec:gradient estimate}` (`\label{lem:coupling}`, lines 666–739):
  `syncCouplingMatrix`, `syncCouplingGenerator`, `syncCouplingLaw`, `syncCouplingLaw_map_fst`,
  `syncCouplingLaw_map_snd`, `integral_discreteRho_syncCouplingLaw_le`,
  `prob_ne_syncCouplingLaw_le`, `exists_synchronous_coupling`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped ENNReal Matrix Topology

namespace Papers.arxiv_2607_22537

/-! ### 1. Synchronous coupling generator and marginal projections -/

section SyncCoupling

/-- Off-diagonal transition rates of the synchronous coupling on `S × S` with common
simultaneous-jump rate `κ`. -/
def syncCouplingOffDiag {S : Type*} [DecidableEq S] (κ : ℝ) (α : ℝ → S → S → ℝ)
    (b : S → EuclideanSpace ℝ S → ℝ) (μ : ℝ → EuclideanSpace ℝ S) (s : ℝ)
    (p q : S × S) : ℝ :=
  if p.1 = p.2 then
    if q.1 = q.2 ∧ q.1 ≠ p.1 then α s p.1 q.1 + b p.1 (μ s) else 0
  else
    if q.1 = q.2 then
      if q.1 = p.1 then α s p.2 p.1 + b p.2 (μ s)
      else if q.1 = p.2 then α s p.1 p.2 + b p.1 (μ s)
      else κ
    else if q.2 = p.2 ∧ q.1 ≠ p.1 then α s p.1 q.1 + b p.1 (μ s) - κ
    else if q.1 = p.1 ∧ q.2 ≠ p.2 then α s p.2 q.2 + b p.2 (μ s) - κ
    else 0

private lemma syncCouplingOffDiag_nonneg {S : Type*} [DecidableEq S] {κ : ℝ} (hκ : 0 ≤ κ)
    {α : ℝ → S → S → ℝ} {b : S → EuclideanSpace ℝ S → ℝ} {μ : ℝ → EuclideanSpace ℝ S} {s : ℝ}
    (hge : ∀ x y : S, y ≠ x → κ ≤ α s x y + b x (μ s)) (p q : S × S) :
    0 ≤ syncCouplingOffDiag κ α b μ s p q := by
  dsimp only [syncCouplingOffDiag]
  split_ifs with hp hd hq1 hq2 hq3 hx2 hx1
  · linarith [hge p.1 q.1 hd.2]
  · exact le_rfl
  · linarith [hge p.2 p.1 hp]
  · linarith [hge p.1 p.2 (fun h ↦ hp h.symm)]
  · exact hκ
  · linarith [hge p.1 q.1 hx2.2]
  · linarith [hge p.2 q.2 hx1.2]
  · exact le_rfl

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Synchronous coupling rate matrix on `S × S` with common simultaneous-jump intensity `κ`:
diagonal states `(x, x)` jump synchronously with rate `α s x z + b x (μ s)`, while distinct
states `(x₁, x₂)` (`x₁ ≠ x₂`) jump simultaneously to `(z, z)` at rate `κ` and execute the
residual intensities `(α s xᵢ z + b xᵢ (μ s)) - κ` independently. -/
def syncCouplingMatrix (κ : ℝ) (α : ℝ → S → S → ℝ) (b : S → EuclideanSpace ℝ S → ℝ)
    (μ : ℝ → EuclideanSpace ℝ S) (s : ℝ) : Matrix (S × S) (S × S) ℝ :=
  Matrix.of fun p q ↦
    if p = q then -∑ r ∈ Finset.univ.erase p, syncCouplingOffDiag κ α b μ s p r
    else syncCouplingOffDiag κ α b μ s p q

/-- Definitional unfolding of `syncCouplingMatrix`. -/
theorem syncCouplingMatrix_def (κ : ℝ) (α : ℝ → S → S → ℝ)
    (b : S → EuclideanSpace ℝ S → ℝ) (μ : ℝ → EuclideanSpace ℝ S) (s : ℝ) :
    syncCouplingMatrix κ α b μ s = Matrix.of fun p q ↦
      if p = q then -∑ r ∈ Finset.univ.erase p, syncCouplingOffDiag κ α b μ s p r
      else syncCouplingOffDiag κ α b μ s p q := rfl

@[simp, grind =] theorem syncCouplingMatrix_diag (κ : ℝ) (α : ℝ → S → S → ℝ)
    (b : S → EuclideanSpace ℝ S → ℝ) (μ : ℝ → EuclideanSpace ℝ S) (s : ℝ) (p : S × S) :
    syncCouplingMatrix κ α b μ s p p =
      -∑ r ∈ Finset.univ.erase p, syncCouplingOffDiag κ α b μ s p r := by
  rw [syncCouplingMatrix_def, Matrix.of_apply, ite_eq_left rfl]

@[simp, grind =] theorem syncCouplingMatrix_of_ne (κ : ℝ) (α : ℝ → S → S → ℝ)
    (b : S → EuclideanSpace ℝ S → ℝ) (μ : ℝ → EuclideanSpace ℝ S) (s : ℝ)
    {p q : S × S} (hpq : q ≠ p) :
    syncCouplingMatrix κ α b μ s p q = syncCouplingOffDiag κ α b μ s p q := by
  rw [syncCouplingMatrix_def, Matrix.of_apply, ite_eq_right hpq.symm]

/-- Every row of `syncCouplingMatrix` sums to `0`. -/
theorem syncCouplingMatrix_row_sum (κ : ℝ) (α : ℝ → S → S → ℝ)
    (b : S → EuclideanSpace ℝ S → ℝ) (μ : ℝ → EuclideanSpace ℝ S) (s : ℝ) (p : S × S) :
    ∑ q : S × S, syncCouplingMatrix κ α b μ s p q = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), syncCouplingMatrix_diag,
    Finset.sum_congr rfl fun q hq ↦ syncCouplingMatrix_of_ne κ α b μ s (Finset.ne_of_mem_erase hq),
    neg_add_cancel]

/-- `syncCouplingMatrix` is a Markov generator whenever `0 ≤ κ` and all off-diagonal jump rates
`α s x y + b x (μ s)` (`y ≠ x`) are at least `κ`. -/
theorem isMarkovGenerator_syncCouplingMatrix {κ : ℝ} (hκ : 0 ≤ κ) {α : ℝ → S → S → ℝ}
    {b : S → EuclideanSpace ℝ S → ℝ} {μ : ℝ → EuclideanSpace ℝ S} {s : ℝ}
    (hge : ∀ x y : S, y ≠ x → κ ≤ α s x y + b x (μ s)) :
    (syncCouplingMatrix κ α b μ s).IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
  exact ⟨fun p q hpq ↦
    (syncCouplingMatrix_of_ne κ α b μ s hpq.symm).symm ▸ syncCouplingOffDiag_nonneg hκ hge p q,
    syncCouplingMatrix_row_sum κ α b μ s⟩

private lemma syncCouplingMatrix_sum_snd_of_ne (κ : ℝ) (α : ℝ → S → S → ℝ)
    (b : S → EuclideanSpace ℝ S → ℝ) (μ : ℝ → EuclideanSpace ℝ S) (s : ℝ)
    (x₁ x₂ : S) {y₁ : S} (hy₁ : y₁ ≠ x₁) :
    ∑ y₂ : S, syncCouplingMatrix κ α b μ s (x₁, x₂) (y₁, y₂) =
      controlledMatrix α b μ s x₁ y₁ := by
  have hne (y₂ : S) : (y₁, y₂) ≠ (x₁, x₂) := fun h ↦ hy₁ (congrArg Prod.fst h)
  simp_rw [fun y₂ ↦ syncCouplingMatrix_of_ne κ α b μ s (hne y₂)]
  rw [controlledMatrix_of_ne α b μ s hy₁]
  by_cases hx : x₁ = x₂
  · subst x₁
    rw [Finset.sum_eq_single y₁]
    · dsimp only [syncCouplingOffDiag]; split_ifs <;> simp_all
    · intro y₂ _ hy₂
      dsimp only [syncCouplingOffDiag]; split_ifs <;> simp_all
    · intro h; exact absurd (Finset.mem_univ y₁) h
  · by_cases hyx₂ : y₁ = x₂
    · subst y₁
      rw [Finset.sum_eq_single x₂]
      · dsimp only [syncCouplingOffDiag]; split_ifs <;> simp_all
      · intro y₂ _ hy₂
        dsimp only [syncCouplingOffDiag]; split_ifs <;> simp_all
      · intro h; exact absurd (Finset.mem_univ x₂) h
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y₁),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨Ne.symm hyx₂, Finset.mem_univ x₂⟩)]
      have hrest :
          ∑ y₂ ∈ (Finset.univ.erase y₁).erase x₂,
            syncCouplingOffDiag κ α b μ s (x₁, x₂) (y₁, y₂) = 0 := by
        refine Finset.sum_eq_zero fun y₂ hy₂ ↦ ?_
        have hy₂x₂ : y₂ ≠ x₂ := (Finset.mem_erase.1 hy₂).1
        have hy₂y₁ : y₂ ≠ y₁ := (Finset.mem_erase.1 (Finset.mem_erase.1 hy₂).2).1
        dsimp only [syncCouplingOffDiag]; split_ifs <;> simp_all
      rw [hrest, add_zero]
      have h1 : syncCouplingOffDiag κ α b μ s (x₁, x₂) (y₁, y₁) = κ := by
        dsimp only [syncCouplingOffDiag]; split_ifs <;> simp_all
      have h2 : syncCouplingOffDiag κ α b μ s (x₁, x₂) (y₁, x₂) =
          α s x₁ y₁ + b x₁ (μ s) - κ := by
        dsimp only [syncCouplingOffDiag]; split_ifs <;> simp_all
      rw [h1, h2]; ring

/-- First-coordinate marginal projection of `syncCouplingMatrix` recovers `controlledMatrix`. -/
theorem syncCouplingMatrix_sum_snd (κ : ℝ) (α : ℝ → S → S → ℝ)
    (b : S → EuclideanSpace ℝ S → ℝ) (μ : ℝ → EuclideanSpace ℝ S) (s : ℝ)
    (x₁ x₂ y₁ : S) :
    ∑ y₂ : S, syncCouplingMatrix κ α b μ s (x₁, x₂) (y₁, y₂) =
      controlledMatrix α b μ s x₁ y₁ := by
  by_cases hy₁ : y₁ = x₁
  · subst y₁
    have hrow_sync :
        (∑ y₂ : S, syncCouplingMatrix κ α b μ s (x₁, x₂) (x₁, y₂)) +
          ∑ z ∈ Finset.univ.erase x₁, ∑ y₂ : S, syncCouplingMatrix κ α b μ s (x₁, x₂) (z, y₂) =
        0 := by
      rw [Finset.add_sum_erase Finset.univ
        (fun z ↦ ∑ y₂ : S, syncCouplingMatrix κ α b μ s (x₁, x₂) (z, y₂)) (Finset.mem_univ x₁),
        ← Fintype.sum_prod_type]
      exact syncCouplingMatrix_row_sum κ α b μ s (x₁, x₂)
    have hrow_ctrl :
        controlledMatrix α b μ s x₁ x₁ +
          ∑ z ∈ Finset.univ.erase x₁, controlledMatrix α b μ s x₁ z = 0 := by
      rw [Finset.add_sum_erase Finset.univ (fun z ↦ controlledMatrix α b μ s x₁ z)
        (Finset.mem_univ x₁)]
      exact controlledMatrix_row_sum α b μ s x₁
    have herase :
        ∑ z ∈ Finset.univ.erase x₁, ∑ y₂ : S, syncCouplingMatrix κ α b μ s (x₁, x₂) (z, y₂) =
          ∑ z ∈ Finset.univ.erase x₁, controlledMatrix α b μ s x₁ z :=
      Finset.sum_congr rfl fun z hz ↦
        syncCouplingMatrix_sum_snd_of_ne κ α b μ s x₁ x₂ (Finset.ne_of_mem_erase hz)
    linarith
  · exact syncCouplingMatrix_sum_snd_of_ne κ α b μ s x₁ x₂ hy₁

private lemma syncCouplingMatrix_sum_fst_of_ne (κ : ℝ) (α : ℝ → S → S → ℝ)
    (b : S → EuclideanSpace ℝ S → ℝ) (μ : ℝ → EuclideanSpace ℝ S) (s : ℝ)
    (x₁ x₂ : S) {y₂ : S} (hy₂ : y₂ ≠ x₂) :
    ∑ y₁ : S, syncCouplingMatrix κ α b μ s (x₁, x₂) (y₁, y₂) =
      controlledMatrix α b μ s x₂ y₂ := by
  have hne (y₁ : S) : (y₁, y₂) ≠ (x₁, x₂) := fun h ↦ hy₂ (congrArg Prod.snd h)
  simp_rw [fun y₁ ↦ syncCouplingMatrix_of_ne κ α b μ s (hne y₁)]
  rw [controlledMatrix_of_ne α b μ s hy₂]
  by_cases hx : x₁ = x₂
  · subst x₁
    rw [Finset.sum_eq_single y₂]
    · dsimp only [syncCouplingOffDiag]; split_ifs <;> simp_all
    · intro y₁ _ hy₁
      dsimp only [syncCouplingOffDiag]; split_ifs <;> simp_all
    · intro h; exact absurd (Finset.mem_univ y₂) h
  · by_cases hyx₁ : y₂ = x₁
    · subst y₂
      rw [Finset.sum_eq_single x₁]
      · dsimp only [syncCouplingOffDiag]; split_ifs <;> simp_all
      · intro y₁ _ hy₁
        dsimp only [syncCouplingOffDiag]; split_ifs <;> simp_all
      · intro h; exact absurd (Finset.mem_univ x₁) h
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y₂),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨Ne.symm hyx₁, Finset.mem_univ x₁⟩)]
      have hrest :
          ∑ y₁ ∈ (Finset.univ.erase y₂).erase x₁,
            syncCouplingOffDiag κ α b μ s (x₁, x₂) (y₁, y₂) = 0 := by
        refine Finset.sum_eq_zero fun y₁ hy₁ ↦ ?_
        have hy₁x₁ : y₁ ≠ x₁ := (Finset.mem_erase.1 hy₁).1
        have hy₁y₂ : y₁ ≠ y₂ := (Finset.mem_erase.1 (Finset.mem_erase.1 hy₁).2).1
        dsimp only [syncCouplingOffDiag]; split_ifs <;> simp_all
      rw [hrest, add_zero]
      have h1 : syncCouplingOffDiag κ α b μ s (x₁, x₂) (y₂, y₂) = κ := by
        dsimp only [syncCouplingOffDiag]; split_ifs <;> simp_all
      have h2 : syncCouplingOffDiag κ α b μ s (x₁, x₂) (x₁, y₂) =
          α s x₂ y₂ + b x₂ (μ s) - κ := by
        dsimp only [syncCouplingOffDiag]; split_ifs <;> simp_all
      rw [h1, h2]; ring

/-- Second-coordinate marginal projection of `syncCouplingMatrix` recovers `controlledMatrix`. -/
theorem syncCouplingMatrix_sum_fst (κ : ℝ) (α : ℝ → S → S → ℝ)
    (b : S → EuclideanSpace ℝ S → ℝ) (μ : ℝ → EuclideanSpace ℝ S) (s : ℝ)
    (x₁ x₂ y₂ : S) :
    ∑ y₁ : S, syncCouplingMatrix κ α b μ s (x₁, x₂) (y₁, y₂) =
      controlledMatrix α b μ s x₂ y₂ := by
  by_cases hy₂ : y₂ = x₂
  · subst y₂
    have hrow_sync :
        (∑ y₁ : S, syncCouplingMatrix κ α b μ s (x₁, x₂) (y₁, x₂)) +
          ∑ z ∈ Finset.univ.erase x₂, ∑ y₁ : S, syncCouplingMatrix κ α b μ s (x₁, x₂) (y₁, z) =
        0 := by
      rw [Finset.add_sum_erase Finset.univ
        (fun z ↦ ∑ y₁ : S, syncCouplingMatrix κ α b μ s (x₁, x₂) (y₁, z)) (Finset.mem_univ x₂),
        Finset.sum_comm, ← Fintype.sum_prod_type]
      exact syncCouplingMatrix_row_sum κ α b μ s (x₁, x₂)
    have hrow_ctrl :
        controlledMatrix α b μ s x₂ x₂ +
          ∑ z ∈ Finset.univ.erase x₂, controlledMatrix α b μ s x₂ z = 0 := by
      rw [Finset.add_sum_erase Finset.univ (fun z ↦ controlledMatrix α b μ s x₂ z)
        (Finset.mem_univ x₂)]
      exact controlledMatrix_row_sum α b μ s x₂
    have herase :
        ∑ z ∈ Finset.univ.erase x₂, ∑ y₁ : S, syncCouplingMatrix κ α b μ s (x₁, x₂) (y₁, z) =
          ∑ z ∈ Finset.univ.erase x₂, controlledMatrix α b μ s x₂ z :=
      Finset.sum_congr rfl fun z hz ↦
        syncCouplingMatrix_sum_fst_of_ne κ α b μ s x₁ x₂ (Finset.ne_of_mem_erase hz)
    linarith
  · exact syncCouplingMatrix_sum_fst_of_ne κ α b μ s x₁ x₂ hy₂

/-- Total off-diagonal rate bound for `syncCouplingMatrix`. -/
theorem totalOffDiagRate_syncCouplingMatrix_le {κ : ℝ} (hκ : 0 ≤ κ) {α : ℝ → S → S → ℝ}
    {b : S → EuclideanSpace ℝ S → ℝ} {μ : ℝ → EuclideanSpace ℝ S} {s : ℝ}
    (hge : ∀ x y : S, y ≠ x → κ ≤ α s x y + b x (μ s)) :
    Matrix.totalOffDiagRate (syncCouplingMatrix κ α b μ s) ≤
      2 * (Fintype.card S : ℝ) * Matrix.totalOffDiagRate (controlledMatrix α b μ s) := by
  have hrow_bd (x₁ x₂ : S) :
      ∑ r ∈ Finset.univ.erase (x₁, x₂), syncCouplingMatrix κ α b μ s (x₁, x₂) r ≤
        (∑ y₁ ∈ Finset.univ.erase x₁, controlledMatrix α b μ s x₁ y₁) +
          ∑ y₂ ∈ Finset.univ.erase x₂, controlledMatrix α b μ s x₂ y₂ := by
    have hdiag_eq :
        ∑ r ∈ Finset.univ.erase (x₁, x₂), syncCouplingMatrix κ α b μ s (x₁, x₂) r =
          -syncCouplingMatrix κ α b μ s (x₁, x₂) (x₁, x₂) := by
      rw [syncCouplingMatrix_diag, neg_neg]
      exact Finset.sum_congr rfl fun r hr ↦
        syncCouplingMatrix_of_ne κ α b μ s (Finset.ne_of_mem_erase hr)
    have hproj1 := syncCouplingMatrix_sum_snd κ α b μ s x₁ x₂ x₁
    rw [← Finset.add_sum_erase Finset.univ
      (fun y₂ ↦ syncCouplingMatrix κ α b μ s (x₁, x₂) (x₁, y₂)) (Finset.mem_univ x₂)] at hproj1
    have hctrl_diag :
        controlledMatrix α b μ s x₁ x₁ =
          -∑ y₁ ∈ Finset.univ.erase x₁, controlledMatrix α b μ s x₁ y₁ := by
      rw [eq_neg_iff_add_eq_zero,
        Finset.add_sum_erase Finset.univ (fun y₁ ↦ controlledMatrix α b μ s x₁ y₁)
          (Finset.mem_univ x₁)]
      exact controlledMatrix_row_sum α b μ s x₁
    have hsub_le :
        ∑ y₂ ∈ Finset.univ.erase x₂, syncCouplingMatrix κ α b μ s (x₁, x₂) (x₁, y₂) ≤
          ∑ y₂ ∈ Finset.univ.erase x₂, controlledMatrix α b μ s x₂ y₂ := by
      refine Finset.sum_le_sum fun y₂ hy₂ ↦ ?_
      have hy₂' : y₂ ≠ x₂ := Finset.ne_of_mem_erase hy₂
      have hne : (x₁, y₂) ≠ (x₁, x₂) := fun h ↦ hy₂' (congrArg Prod.snd h)
      rw [syncCouplingMatrix_of_ne κ α b μ s hne, controlledMatrix_of_ne α b μ s hy₂']
      dsimp only [syncCouplingOffDiag]
      split_ifs with hx hdiag hq2 hq3 hx2 hx1
      · exact absurd hdiag.2 (not_not.2 rfl)
      · linarith [hge x₂ y₂ hy₂', hκ]
      · rw [← hq2]
      · exact absurd rfl hq3
      · exact absurd hx2.2 (not_not.2 rfl)
      · linarith
      · exact absurd ⟨rfl, hy₂'⟩ hx1
    linarith
  rw [Matrix.totalOffDiagRate_def, Matrix.totalOffDiagRate_def, Fintype.sum_prod_type]
  calc ∑ x₁ : S, ∑ x₂ : S,
        ∑ r ∈ Finset.univ.erase (x₁, x₂), syncCouplingMatrix κ α b μ s (x₁, x₂) r
      ≤ ∑ x₁ : S, ∑ x₂ : S,
          ((∑ y₁ ∈ Finset.univ.erase x₁, controlledMatrix α b μ s x₁ y₁) +
            ∑ y₂ ∈ Finset.univ.erase x₂, controlledMatrix α b μ s x₂ y₂) :=
        Finset.sum_le_sum fun x₁ _ ↦ Finset.sum_le_sum fun x₂ _ ↦ hrow_bd x₁ x₂
    _ = 2 * (Fintype.card S : ℝ) *
          ∑ x : S, ∑ y ∈ Finset.univ.erase x, controlledMatrix α b μ s x y := by
        simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Finset.mul_sum]
        ring

/-- Synchronous coupling generator on `[0, ∞)`, equal to `syncCouplingMatrix κ α b μ` on `[0, T]`
and `0` outside `[0, T]`. -/
def syncCouplingGenerator (T κ : ℝ) (α : ℝ → S → S → ℝ)
    (b : S → EuclideanSpace ℝ S → ℝ) (μ : ℝ → EuclideanSpace ℝ S) :
    ℝ → Matrix (S × S) (S × S) ℝ :=
  extendGeneratorOnIcc T (syncCouplingMatrix κ α b μ)

/-- Definitional unfolding of `syncCouplingGenerator`. -/
theorem syncCouplingGenerator_def (T κ : ℝ) (α : ℝ → S → S → ℝ)
    (b : S → EuclideanSpace ℝ S → ℝ) (μ : ℝ → EuclideanSpace ℝ S) :
    syncCouplingGenerator T κ α b μ = extendGeneratorOnIcc T (syncCouplingMatrix κ α b μ) := rfl

/-- Evaluation of `syncCouplingGenerator` on `Set.Icc 0 T`. -/
theorem syncCouplingGenerator_of_mem {T : ℝ} (κ : ℝ) (α : ℝ → S → S → ℝ)
    (b : S → EuclideanSpace ℝ S → ℝ) (μ : ℝ → EuclideanSpace ℝ S) {s : ℝ}
    (hs : s ∈ Set.Icc 0 T) :
    syncCouplingGenerator T κ α b μ s = syncCouplingMatrix κ α b μ s :=
  syncCouplingGenerator_def T κ α b μ ▸ extendGeneratorOnIcc_of_mem _ hs

/-- Local integrability of `syncCouplingGenerator` under `IsAdmissibleFeedback` and uniform
lower bound `κ ≤ b x m`. -/
theorem isLocallyIntegrableGenerator_syncCouplingGenerator {T κ : ℝ} (hκ : 0 ≤ κ)
    {α : ℝ → S → S → ℝ} {b : S → EuclideanSpace ℝ S → ℝ} {μ : ℝ → EuclideanSpace ℝ S}
    (hα : IsAdmissibleFeedback T b μ α) (hμ : ∀ s ∈ Set.Icc 0 T, μ s ∈ Convex.probSimplex S)
    (hb_lo : ∀ x : S, ∀ m ∈ Convex.probSimplex S, κ ≤ b x m)
    (hb_meas : ∀ x : S, Measurable (fun s ↦ b x (μ s))) :
    Matrix.IsLocallyIntegrableGenerator (syncCouplingGenerator T κ α b μ) := by
  have hge : ∀ s ∈ Set.Icc 0 T, ∀ x y : S, y ≠ x → κ ≤ α s x y + b x (μ s) := fun s hs x y hy ↦ by
    linarith [hα.nonneg hs hy, hb_lo x (μ s) (hμ s hs)]
  have hQ_meas : Measurable (syncCouplingMatrix κ α b μ) := by
    rw [Matrix.measurable_iff]; intro p q
    have hoff_meas (a c : S × S) : Measurable (fun s ↦ syncCouplingOffDiag κ α b μ s a c) := by
      dsimp only [syncCouplingOffDiag]
      split_ifs with h1 h2 h3 h4 h5 h6 h7
      · exact (hα.measurable_offDiag h2.2).add (hb_meas a.1)
      · exact measurable_const
      · exact (hα.measurable_offDiag h1).add (hb_meas a.2)
      · exact (hα.measurable_offDiag (fun h ↦ h1 h.symm)).add (hb_meas a.1)
      · exact measurable_const
      · exact ((hα.measurable_offDiag h6.2).add (hb_meas a.1)).sub measurable_const
      · exact ((hα.measurable_offDiag h7.2).add (hb_meas a.2)).sub measurable_const
      · exact measurable_const
    by_cases hpq : p = q
    · subst hpq; simp_rw [syncCouplingMatrix_diag]
      exact (Finset.measurable_sum _ fun r _ ↦ hoff_meas p r).neg
    · simp_rw [syncCouplingMatrix_of_ne κ α b μ _ (Ne.symm hpq)]
      exact hoff_meas p q
  have htot_meas : Measurable (fun s ↦ Matrix.totalOffDiagRate (syncCouplingMatrix κ α b μ s)) := by
    simp_rw [Matrix.totalOffDiagRate_def]
    exact Finset.measurable_sum _ fun p _ ↦ Finset.measurable_sum _ fun q _ ↦
      (Matrix.measurable_iff.1 hQ_meas p q)
  refine isLocallyIntegrableGenerator_extendGeneratorOnIcc hQ_meas
    (fun s hs ↦ isMarkovGenerator_syncCouplingMatrix hκ (hge s hs)) ?_
  refine (hα.integrableOn_totalOffDiagRate.const_mul (2 * (Fintype.card S : ℝ))).mono'
    htot_meas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [Real.norm_eq_abs, abs_of_nonneg
    (Matrix.totalOffDiagRate_nonneg (isMarkovGenerator_syncCouplingMatrix hκ (hge s hs)).1)]
  exact totalOffDiagRate_syncCouplingMatrix_le hκ (hge s hs)

end SyncCoupling

/-! ### 2. Lemma 2: Synchronous coupling and exponential contraction -/

section CouplingLemma

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Generator action on the discrete metric `discreteRho`:
`∑ q, syncCouplingMatrix κ α b μ s p q * discreteRho q.1 q.2 ≤ -(κ * d) * discreteRho p.1 p.2`. -/
theorem syncCouplingMatrix_discreteRho_le {κ : ℝ} {α : ℝ → S → S → ℝ}
    {b : S → EuclideanSpace ℝ S → ℝ} {μ : ℝ → EuclideanSpace ℝ S} {s : ℝ}
    (hge : ∀ x y : S, y ≠ x → κ ≤ α s x y + b x (μ s)) (p : S × S) :
    ∑ q : S × S, syncCouplingMatrix κ α b μ s p q * discreteRho q.1 q.2 ≤
      -(κ * (Fintype.card S : ℝ)) * discreteRho p.1 p.2 := by
  by_cases hp : p.1 = p.2
  · rw [discreteRho_def, ite_eq_right (not_not.2 hp), mul_zero]
    refine (Finset.sum_eq_zero fun q _ ↦ ?_).le
    by_cases hq : q.1 = q.2
    · rw [discreteRho_def, ite_eq_right (not_not.2 hq), mul_zero]
    · have hqp : q ≠ p := fun h ↦ hq (by rw [h, hp])
      rw [syncCouplingMatrix_of_ne κ α b μ s hqp]
      dsimp only [syncCouplingOffDiag]; simp [hp, hq]
  · rw [discreteRho_of_ne hp, mul_one]
    have hshift :
        ∑ q : S × S, syncCouplingMatrix κ α b μ s p q * discreteRho q.1 q.2 =
          ∑ q : S × S, syncCouplingMatrix κ α b μ s p q * (discreteRho q.1 q.2 - 1) := by
      have h0 : ∑ q : S × S, syncCouplingMatrix κ α b μ s p q * 1 = 0 := by
        simp_rw [mul_one]; exact syncCouplingMatrix_row_sum κ α b μ s p
      simp_rw [mul_sub, Finset.sum_sub_distrib, h0, sub_zero]
    have hdiag_sum :
        ∑ q : S × S, syncCouplingMatrix κ α b μ s p q * (discreteRho q.1 q.2 - 1) =
          -∑ z : S, syncCouplingMatrix κ α b μ s p (z, z) := by
      rw [Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [Finset.sum_eq_single z]
      · simp [discreteRho_self]
      · intro w _ hwz
        rw [discreteRho_of_ne (Ne.symm hwz), sub_self, mul_zero]
      · intro hz; exact absurd (Finset.mem_univ z) hz
    have hlower :
        κ * (Fintype.card S : ℝ) ≤ ∑ z : S, syncCouplingMatrix κ α b μ s p (z, z) := by
      calc κ * (Fintype.card S : ℝ)
          = ∑ _z : S, κ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ z : S, syncCouplingMatrix κ α b μ s p (z, z) := by
            refine Finset.sum_le_sum fun z _ ↦ ?_
            have hzp : (z, z) ≠ p := fun h ↦ hp (by rw [← h])
            rw [syncCouplingMatrix_of_ne κ α b μ s hzp]
            dsimp only [syncCouplingOffDiag]
            rw [ite_eq_right hp, ite_eq_left rfl]
            split_ifs with hz1 hz2
            · exact hge p.2 p.1 hp
            · exact hge p.1 p.2 (fun h ↦ hp h.symm)
            · exact le_rfl
    linarith

private lemma fst_dirac_prod {X : Type*} [Countable X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (x y : X) :
    (Measure.dirac (x, y)).fst = Measure.dirac x := by
  classical
  refine Measure.ext_of_singleton fun z ↦ ?_
  rw [Measure.fst_apply (measurableSet_singleton z),
    Measure.dirac_apply' _ (measurable_fst (measurableSet_singleton z)),
    Measure.dirac_apply' _ (measurableSet_singleton z)]
  by_cases h : z = x
  · subst h; simp
  · simp [Ne.symm h]

private lemma snd_dirac_prod {X : Type*} [Countable X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (x y : X) :
    (Measure.dirac (x, y)).snd = Measure.dirac y := by
  classical
  refine Measure.ext_of_singleton fun z ↦ ?_
  rw [Measure.snd_apply (measurableSet_singleton z),
    Measure.dirac_apply' _ (measurable_snd (measurableSet_singleton z)),
    Measure.dirac_apply' _ (measurableSet_singleton z)]
  by_cases h : z = y
  · subst h; simp
  · simp [Ne.symm h]

variable [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-- Synchronous coupling path law on `∀ _ : Set.Ici t, S × S` started from `(x, y)` at time `t`.
-/
def syncCouplingLaw (T κ : ℝ) (α : ℝ → S → S → ℝ)
    (b : S → EuclideanSpace ℝ S → ℝ) (μ : ℝ → EuclideanSpace ℝ S)
    (t : ℝ) (x y : S) : Measure (∀ _ : Set.Ici t, S × S) :=
  Matrix.markovPathLaw (syncCouplingGenerator T κ α b μ) t (Measure.dirac (x, y))

/-- Definitional unfolding of `syncCouplingLaw`. -/
theorem syncCouplingLaw_def (T κ : ℝ) (α : ℝ → S → S → ℝ)
    (b : S → EuclideanSpace ℝ S → ℝ) (μ : ℝ → EuclideanSpace ℝ S)
    (t : ℝ) (x y : S) :
    syncCouplingLaw T κ α b μ t x y =
      Matrix.markovPathLaw (syncCouplingGenerator T κ α b μ) t (Measure.dirac (x, y)) := rfl

/-- `syncCouplingLaw` is a probability measure on path space for `0 ≤ t`. -/
theorem isProbabilityMeasure_syncCouplingLaw {T κ : ℝ} (hκ : 0 ≤ κ) {α : ℝ → S → S → ℝ}
    {b : S → EuclideanSpace ℝ S → ℝ} {μ : ℝ → EuclideanSpace ℝ S}
    (hα : IsAdmissibleFeedback T b μ α) (hμ : ∀ s ∈ Set.Icc 0 T, μ s ∈ Convex.probSimplex S)
    (hb_lo : ∀ x : S, ∀ m ∈ Convex.probSimplex S, κ ≤ b x m)
    (hb_meas : ∀ x : S, Measurable (fun s ↦ b x (μ s))) {t : ℝ} (ht : 0 ≤ t) (x y : S) :
    IsProbabilityMeasure (syncCouplingLaw T κ α b μ t x y) :=
  Matrix.isProbabilityMeasure_markovPathLaw
    (isLocallyIntegrableGenerator_syncCouplingGenerator hκ hα hμ hb_lo hb_meas) ht
    (Measure.dirac (x, y))

/-- First-coordinate marginal path law of `syncCouplingLaw` equals
`controlledProcessLaw T α b μ t x`. -/
theorem syncCouplingLaw_map_fst {T κ : ℝ} (hκ : 0 ≤ κ) {α : ℝ → S → S → ℝ}
    {b : S → EuclideanSpace ℝ S → ℝ} {μ : ℝ → EuclideanSpace ℝ S}
    (hα : IsAdmissibleFeedback T b μ α) (hμ : ∀ s ∈ Set.Icc 0 T, μ s ∈ Convex.probSimplex S)
    (hb_lo : ∀ x : S, ∀ m ∈ Convex.probSimplex S, κ ≤ b x m)
    (hb_meas : ∀ x : S, Measurable (fun s ↦ b x (μ s))) {t : ℝ} (ht : 0 ≤ t) (x y : S) :
    (syncCouplingLaw T κ α b μ t x y).map (fun ω s ↦ (ω s).1) =
      controlledProcessLaw T α b μ t x := by
  rw [syncCouplingLaw_def, controlledProcessLaw_def, ← fst_dirac_prod x y]
  exact Matrix.markovPathLaw_map_fst_eq
    (isLocallyIntegrableGenerator_syncCouplingGenerator hκ hα hμ hb_lo hb_meas)
    (isLocallyIntegrableGenerator_controlledGenerator hα hμ
      (fun z m hm ↦ hκ.trans (hb_lo z m hm)) hb_meas)
    ht (Measure.dirac (x, y)) fun s _ x₁ x₂ y₁ ↦ by
      dsimp only [syncCouplingGenerator]
      simp_rw [controlledGenerator_def, extendGeneratorOnIcc_def]
      split_ifs
      · exact syncCouplingMatrix_sum_snd κ α b μ s x₁ x₂ y₁
      · simp

/-- Second-coordinate marginal path law of `syncCouplingLaw` equals
`controlledProcessLaw T α b μ t y`. -/
theorem syncCouplingLaw_map_snd {T κ : ℝ} (hκ : 0 ≤ κ) {α : ℝ → S → S → ℝ}
    {b : S → EuclideanSpace ℝ S → ℝ} {μ : ℝ → EuclideanSpace ℝ S}
    (hα : IsAdmissibleFeedback T b μ α) (hμ : ∀ s ∈ Set.Icc 0 T, μ s ∈ Convex.probSimplex S)
    (hb_lo : ∀ x : S, ∀ m ∈ Convex.probSimplex S, κ ≤ b x m)
    (hb_meas : ∀ x : S, Measurable (fun s ↦ b x (μ s))) {t : ℝ} (ht : 0 ≤ t) (x y : S) :
    (syncCouplingLaw T κ α b μ t x y).map (fun ω s ↦ (ω s).2) =
      controlledProcessLaw T α b μ t y := by
  rw [syncCouplingLaw_def, controlledProcessLaw_def, ← snd_dirac_prod x y]
  exact Matrix.markovPathLaw_map_snd_eq
    (isLocallyIntegrableGenerator_syncCouplingGenerator hκ hα hμ hb_lo hb_meas)
    (isLocallyIntegrableGenerator_controlledGenerator hα hμ
      (fun z m hm ↦ hκ.trans (hb_lo z m hm)) hb_meas)
    ht (Measure.dirac (x, y)) fun s _ x₁ x₂ y₂ ↦ by
      dsimp only [syncCouplingGenerator]
      simp_rw [controlledGenerator_def, extendGeneratorOnIcc_def]
      split_ifs
      · exact syncCouplingMatrix_sum_fst κ α b μ s x₁ x₂ y₂
      · simp

private lemma ac_finset_sum_coupling {ι : Type*} (s : Finset ι) {φ : ι → ℝ → ℝ} {a b : ℝ}
    (hφ : ∀ i ∈ s, AbsolutelyContinuousOnInterval (φ i) a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ ∑ i ∈ s, φ i t) a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
  | insert i s' hi ih =>
    exact ((hφ i (Finset.mem_insert_self i s')).add
      (ih fun j hj ↦ hφ j (Finset.mem_insert_of_mem hj))).congr
      fun t _ ↦ by dsimp only [Pi.add_apply]; rw [Finset.sum_insert hi]

private lemma ac_exp_linear (c t₀ a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun r : ℝ ↦ Real.exp (c * (r - t₀))) a b := by
  have hderiv (r : ℝ) : HasDerivAt (fun u : ℝ ↦ Real.exp (c * (u - t₀)))
      (Real.exp (c * (r - t₀)) * c) r := by
    have h1 : HasDerivAt (fun u : ℝ ↦ c * (u - t₀)) (c * 1) r :=
      ((hasDerivAt_id r).sub_const t₀).const_mul c
    simpa only [mul_one] using h1.exp
  have hcont : Continuous (fun r : ℝ ↦ Real.exp (c * (r - t₀)) * c) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).mul
      continuous_const
  have hcont0 : ContinuousOn (fun r : ℝ ↦ Real.exp (c * (r - t₀))) (Set.uIcc a b) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
  exact hcont0.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
    Set.countable_empty (fun r _ ↦ hderiv r) (hcont.intervalIntegrable a b)

section CouplingContraction

open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace

/-- Exponential contraction of the expected discrete distance `𝔼[ρ(X_s, Y_s)]` under
`syncCouplingLaw` (Lemma 2). -/
theorem integral_discreteRho_syncCouplingLaw_le {T κ : ℝ} (hκ : 0 ≤ κ) {α : ℝ → S → S → ℝ}
    {b : S → EuclideanSpace ℝ S → ℝ} {μ : ℝ → EuclideanSpace ℝ S}
    (hα : IsAdmissibleFeedback T b μ α) (hμ : ∀ s ∈ Set.Icc 0 T, μ s ∈ Convex.probSimplex S)
    (hb_lo : ∀ x : S, ∀ m ∈ Convex.probSimplex S, κ ≤ b x m)
    (hb_meas : ∀ x : S, Measurable (fun s ↦ b x (μ s)))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x y : S) (s : Set.Ici t) (hsT : s.1 ≤ T) :
    ∫ ω, discreteRho (ω s).1 (ω s).2 ∂(syncCouplingLaw T κ α b μ t x y) ≤
      Real.exp (-(κ * (Fintype.card S : ℝ)) * (s.1 - t)) * discreteRho x y := by
  have hQ := isLocallyIntegrableGenerator_syncCouplingGenerator hκ hα hμ hb_lo hb_meas
  let c : ℝ := κ * (Fintype.card S : ℝ)
  let m : ℝ → ℝ := fun r ↦
    ∑ q : S × S, Matrix.markovEvolution (syncCouplingGenerator T κ α b μ) t r (x, y) q *
      discreteRho q.1 q.2
  have hm_eval :
      ∫ ω, discreteRho (ω s).1 (ω s).2 ∂(syncCouplingLaw T κ α b μ t x y) = m s.1 :=
    Matrix.integral_eval_markovPathLaw_dirac hQ ht.1 (x, y) s
      (fun q : S × S ↦ discreteRho q.1 q.2)
  rw [hm_eval]
  let evalPQ (q : S × S) : Matrix (S × S) (S × S) ℝ →L[ℝ] ℝ :=
    { toFun := fun M ↦ M (x, y) q, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      cont := continuous_apply_apply (x, y) q }
  have hm_ac : AbsolutelyContinuousOnInterval m t s.1 :=
    ac_finset_sum_coupling Finset.univ fun q _ ↦
      ((evalPQ q).lipschitzWith.comp_absolutelyContinuousOnInterval
        (Matrix.absolutelyContinuousOnInterval_markovEvolution hQ ht.1 s.2)).mul
        (LipschitzWith.const (discreteRho q.1 q.2)).lipschitzOnWith.absolutelyContinuousOnInterval
  let φ : ℝ → ℝ := fun r ↦ Real.exp (c * (r - t)) * m r
  have hφ_ac : AbsolutelyContinuousOnInterval φ t s.1 :=
    (ac_exp_linear c t t s.1).mul hm_ac
  have hφ_deriv : ∀ᵐ r ∂volume.restrict (Set.Icc t s.1), deriv φ r ≤ 0 := by
    filter_upwards [Matrix.ae_hasDerivAt_markovEvolution hQ ht.1 s.2,
      ae_restrict_mem measurableSet_Icc] with r hdr hr
    have hr0T : r ∈ Set.Icc 0 T := ⟨ht.1.trans hr.1, hr.2.trans hsT⟩
    have hm_deriv : HasDerivAt m
        (∑ q : S × S,
          (Matrix.markovEvolution (syncCouplingGenerator T κ α b μ) t r *
            syncCouplingGenerator T κ α b μ r) (x, y) q * discreteRho q.1 q.2) r :=
      HasDerivAt.fun_sum fun q _ ↦
        ((evalPQ q).hasFDerivAt.comp_hasDerivAt r hdr).mul_const _
    have hexp_deriv : HasDerivAt (fun u : ℝ ↦ Real.exp (c * (u - t)))
        (Real.exp (c * (r - t)) * c) r := by
      have h1 : HasDerivAt (fun u : ℝ ↦ c * (u - t)) (c * 1) r :=
        ((hasDerivAt_id r).sub_const t).const_mul c
      simpa only [mul_one] using h1.exp
    have hφ_d : HasDerivAt φ
        (Real.exp (c * (r - t)) * c * m r +
          Real.exp (c * (r - t)) *
            ∑ q : S × S,
              (Matrix.markovEvolution (syncCouplingGenerator T κ α b μ) t r *
                syncCouplingGenerator T κ α b μ r) (x, y) q * discreteRho q.1 q.2) r :=
      hexp_deriv.fun_mul hm_deriv
    rw [hφ_d.deriv]
    have hswap :
        (∑ q : S × S,
          (Matrix.markovEvolution (syncCouplingGenerator T κ α b μ) t r *
            syncCouplingGenerator T κ α b μ r) (x, y) q * discreteRho q.1 q.2) =
        ∑ p : S × S,
          Matrix.markovEvolution (syncCouplingGenerator T κ α b μ) t r (x, y) p *
            ∑ q : S × S, syncCouplingMatrix κ α b μ r p q * discreteRho q.1 q.2 := by
      simp_rw [Matrix.mul_apply, Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [← Finset.mul_sum]
      refine congrArg _ (Finset.sum_congr rfl fun q _ ↦ ?_)
      rw [syncCouplingGenerator_of_mem κ α b μ hr0T]
    have hstoc := Matrix.isStochasticMatrix_markovEvolution hQ ht.1 hr.1
    have hge_r : ∀ z w : S, w ≠ z → κ ≤ α r z w + b z (μ r) := fun z w hzw ↦ by
      linarith [hα.nonneg hr0T hzw, hb_lo z (μ r) (hμ r hr0T)]
    have hsum_le :
        ∑ p : S × S,
          Matrix.markovEvolution (syncCouplingGenerator T κ α b μ) t r (x, y) p *
            ∑ q : S × S, syncCouplingMatrix κ α b μ r p q * discreteRho q.1 q.2 ≤
        -(c * m r) := by
      calc ∑ p : S × S,
            Matrix.markovEvolution (syncCouplingGenerator T κ α b μ) t r (x, y) p *
              ∑ q : S × S, syncCouplingMatrix κ α b μ r p q * discreteRho q.1 q.2
          ≤ ∑ p : S × S,
              Matrix.markovEvolution (syncCouplingGenerator T κ α b μ) t r (x, y) p *
                (-c * discreteRho p.1 p.2) :=
            Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left
              (syncCouplingMatrix_discreteRho_le hge_r p) (hstoc.nonneg (x, y) p)
        _ = -(c * m r) := by
            dsimp only [m]; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun p _ ↦ ?_; ring
    rw [hswap]
    have hexp_pos := Real.exp_pos (c * (r - t))
    nlinarith
  have hsub : φ s.1 - φ t ≤ 0 := by
    rw [← hφ_ac.integral_deriv_eq_sub, intervalIntegral.integral_of_le s.2]
    exact integral_nonpos_of_ae
      (ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self hφ_deriv)
  have hφt : φ t = discreteRho x y := by
    dsimp only [φ, m]; rw [sub_self, mul_zero, Real.exp_zero, one_mul,
      Matrix.markovEvolution_self, Finset.sum_eq_single (x, y)]
    · simp
    · intro q _ hqp; simp [Matrix.one_apply_ne (Ne.symm hqp)]
    · simp
  have hφs : φ s.1 ≤ discreteRho x y := by linarith
  dsimp only [φ] at hφs
  have hexp_inv : Real.exp (-(c * (s.1 - t))) * Real.exp (c * (s.1 - t)) = 1 := by
    rw [← Real.exp_add]; simp
  calc m s.1
      = Real.exp (-(c * (s.1 - t))) * (Real.exp (c * (s.1 - t)) * m s.1) := by
        rw [← mul_assoc, hexp_inv, one_mul]
    _ ≤ Real.exp (-(c * (s.1 - t))) * discreteRho x y :=
        mul_le_mul_of_nonneg_left hφs (Real.exp_pos _).le
    _ = Real.exp (-(κ * (Fintype.card S : ℝ)) * (s.1 - t)) * discreteRho x y := by
        dsimp only [c]; rw [neg_mul]

/-- Exponential contraction of the non-coupling probability `ℙ(X_s ≠ Y_s)` under
`syncCouplingLaw` (Lemma 2). -/
theorem prob_ne_syncCouplingLaw_le {T κ : ℝ} (hκ : 0 ≤ κ) {α : ℝ → S → S → ℝ}
    {b : S → EuclideanSpace ℝ S → ℝ} {μ : ℝ → EuclideanSpace ℝ S}
    (hα : IsAdmissibleFeedback T b μ α) (hμ : ∀ s ∈ Set.Icc 0 T, μ s ∈ Convex.probSimplex S)
    (hb_lo : ∀ x : S, ∀ m ∈ Convex.probSimplex S, κ ≤ b x m)
    (hb_meas : ∀ x : S, Measurable (fun s ↦ b x (μ s)))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x y : S) (s : Set.Ici t) (hsT : s.1 ≤ T) :
    (syncCouplingLaw T κ α b μ t x y).real {ω | (ω s).1 ≠ (ω s).2} ≤
      Real.exp (-(κ * (Fintype.card S : ℝ)) * (s.1 - t)) * discreteRho x y := by
  have : IsProbabilityMeasure (syncCouplingLaw T κ α b μ t x y) :=
    isProbabilityMeasure_syncCouplingLaw hκ hα hμ hb_lo hb_meas ht.1 x y
  have hm_set : MeasurableSet {ω : ∀ _ : Set.Ici t, S × S | (ω s).1 ≠ (ω s).2} := by
    change MeasurableSet ((fun ω : ∀ _ : Set.Ici t, S × S ↦ ω s) ⁻¹' {p : S × S | p.1 ≠ p.2})
    exact measurable_pi_apply s (MeasurableSet.of_discrete)
  have hind : (fun ω : ∀ _ : Set.Ici t, S × S ↦ discreteRho (ω s).1 (ω s).2) =
      {ω : ∀ _ : Set.Ici t, S × S | (ω s).1 ≠ (ω s).2}.indicator 1 := by
    ext ω
    by_cases h : (ω s).1 ≠ (ω s).2
    · simp [discreteRho_of_ne h, h]
    · simp [discreteRho_def, h]
  rw [← integral_indicator_one hm_set, ← hind]
  exact integral_discreteRho_syncCouplingLaw_le hκ hα hμ hb_lo hb_meas ht x y s hsT

/-- **Lemma 2 (`\label{lem:coupling}`, Synchronous coupling and exponential contraction)**:
for any controlled processes starting at `x` and `y` at time `t ∈ [0, T]` under feedback `α`
and interaction rate `b(z, m) ≥ κ > 0`, there exists a path-space coupling `P` on
`∀ _ : Set.Ici t, S × S` with marginals `controlledProcessLaw T α b μ t x` and
`controlledProcessLaw T α b μ t y` satisfying `ℙ(X_s ≠ Y_s) ≤ exp(-κ d (s - t)) ρ(x, y)` and
`𝔼[ρ(X_s, Y_s)] ≤ exp(-κ d (s - t)) ρ(x, y)` for all `s ∈ [t, T]`. -/
theorem exists_synchronous_coupling {T κ : ℝ} (hκ : 0 < κ) {α : ℝ → S → S → ℝ}
    {b : S → EuclideanSpace ℝ S → ℝ} {μ : ℝ → EuclideanSpace ℝ S}
    (hα : IsAdmissibleFeedback T b μ α) (hμ : ∀ s ∈ Set.Icc 0 T, μ s ∈ Convex.probSimplex S)
    (hb_lo : ∀ x : S, ∀ m ∈ Convex.probSimplex S, κ ≤ b x m)
    (hb_meas : ∀ x : S, Measurable (fun s ↦ b x (μ s)))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x y : S) :
    ∃ P : Measure (∀ _ : Set.Ici t, S × S),
      IsProbabilityMeasure P ∧
      P.map (fun ω r ↦ (ω r).1) = controlledProcessLaw T α b μ t x ∧
      P.map (fun ω r ↦ (ω r).2) = controlledProcessLaw T α b μ t y ∧
      (∀ s : Set.Ici t, s.1 ≤ T →
        P.real {ω | (ω s).1 ≠ (ω s).2} ≤
          Real.exp (-(κ * (Fintype.card S : ℝ)) * (s.1 - t)) * discreteRho x y) ∧
      (∀ s : Set.Ici t, s.1 ≤ T →
        ∫ ω, discreteRho (ω s).1 (ω s).2 ∂P ≤
          Real.exp (-(κ * (Fintype.card S : ℝ)) * (s.1 - t)) * discreteRho x y) :=
  ⟨syncCouplingLaw T κ α b μ t x y,
    isProbabilityMeasure_syncCouplingLaw hκ.le hα hμ hb_lo hb_meas ht.1 x y,
    syncCouplingLaw_map_fst hκ.le hα hμ hb_lo hb_meas ht.1 x y,
    syncCouplingLaw_map_snd hκ.le hα hμ hb_lo hb_meas ht.1 x y,
    fun s hsT ↦ prob_ne_syncCouplingLaw_le hκ.le hα hμ hb_lo hb_meas ht x y s hsT,
    fun s hsT ↦ integral_discreteRho_syncCouplingLaw_le hκ.le hα hμ hb_lo hb_meas ht x y s hsT⟩

end CouplingContraction

end CouplingLemma

end Papers.arxiv_2607_22537
