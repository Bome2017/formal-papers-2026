

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Li, "Conjecture About Arbitrary
   Even-Order Convexity of $w$-Optimization of the Split CIF", arXiv:2606.27260,
   https://arxiv.org/abs/2606.27260. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_27260.SplitCifModel

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convex.Deriv

/-!
# Arbitrary Even-Order Convexity Conjecture for Split CIF

This module formalizes the general $m$-th-order convexity notions for scalar and matrix-valued
functions, their connection to conventional convexity at order $m = 2$, the arbitrary even-order
convexity conjecture (`Papers.arxiv_2606_27260.SplitCif.SplitCifArbitraryEvenOrderConvexity`)
for the Split Covariance Intersection Filter (Split CIF) log-determinant and trace
$w$-optimization objectives, boundary extensions to $[0, 1]$, arbitrary finite-index reindexing
invariance, conditional conventional convexity consequences, and explicit two-dimensional
non-vacuity and sharpness witnesses.

## Main declarations

- **General $m$-th-order convexity and order-two convexity**:
  `Papers.arxiv_2606_27260.SplitCif.HasOrderConvexityOn`,
  `Papers.arxiv_2606_27260.SplitCif.hasOrderConvexityOn_def`,
  `Papers.arxiv_2606_27260.SplitCif.hasOrderConvexityOn_iff`,
  `Papers.arxiv_2606_27260.SplitCif.HasOrderConvexityWithinOn`,
  `Papers.arxiv_2606_27260.SplitCif.hasOrderConvexityWithinOn_def`,
  `Papers.arxiv_2606_27260.SplitCif.hasOrderConvexityWithinOn_iff`,
  `Papers.arxiv_2606_27260.SplitCif.HasMatrixOrderConvexityOn`,
  `Papers.arxiv_2606_27260.SplitCif.hasMatrixOrderConvexityOn_def`,
  `Papers.arxiv_2606_27260.SplitCif.hasMatrixOrderConvexityOn_iff`,
  `Papers.arxiv_2606_27260.SplitCif.HasMatrixOrderConvexityWithinOn`,
  `Papers.arxiv_2606_27260.SplitCif.hasMatrixOrderConvexityWithinOn_def`,
  `Papers.arxiv_2606_27260.SplitCif.hasMatrixOrderConvexityWithinOn_iff`,
  `Papers.arxiv_2606_27260.SplitCif.hasOrderConvexityWithinOn_Icc_iff_Ioo`,
  `Papers.arxiv_2606_27260.SplitCif.hasMatrixOrderConvexityWithinOn_Icc_iff_Ioo`,
  `Papers.arxiv_2606_27260.SplitCif.convexOn_of_hasOrderConvexityOn_two`,
  `Papers.arxiv_2606_27260.SplitCif.convexOn_Icc_of_hasOrderConvexityOn_two`.
- **Arbitrary even-order convexity conjecture and reindexing invariance**:
  `Papers.arxiv_2606_27260.SplitCif.SplitCifLogDetEvenConvexity`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifLogDetEvenConvexity_def`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifLogDetEvenConvexity_iff`,
  `Papers.arxiv_2606_27260.SplitCif.SplitCifTraceEvenConvexity`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifTraceEvenConvexity_def`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifTraceEvenConvexity_iff`,
  `Papers.arxiv_2606_27260.SplitCif.SplitCifArbitraryEvenOrderConvexity`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifArbitraryEvenOrderConvexity_def`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifArbitraryEvenOrderConvexity_iff`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifLogDetEvenConvexity_iff_Icc`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifTraceEvenConvexity_iff_Icc`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifCov_reindex`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifLogDetObj_reindex`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifTraceObj_reindex`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifEvenConvexity_of_arbitraryEvenOrderConvexity`,
  `Papers.arxiv_2606_27260.SplitCif.convexOn_splitCifLogDetObj_of_arbitraryEvenOrderConvexity`,
  `Papers.arxiv_2606_27260.SplitCif.convexOn_splitCifTraceObj_of_arbitraryEvenOrderConvexity`.
- **Concrete two-dimensional non-vacuity and sharpness witnesses**:
  `Papers.arxiv_2606_27260.SplitCif.splitCif_standing_witness_finTwo`,
  `Papers.arxiv_2606_27260.SplitCif.not_logDet_zeroOrder_convexity_finTwo`.

## Source correspondence

- `LI_Hao_CAEOCWO.tex`:
  - `\label{eq:m_order_convexity}`: `Papers.arxiv_2606_27260.SplitCif.HasOrderConvexityOn`,
    `Papers.arxiv_2606_27260.SplitCif.HasOrderConvexityWithinOn`,
    `Papers.arxiv_2606_27260.SplitCif.HasMatrixOrderConvexityOn`,
    `Papers.arxiv_2606_27260.SplitCif.HasMatrixOrderConvexityWithinOn`,
    `Papers.arxiv_2606_27260.SplitCif.hasOrderConvexityWithinOn_Icc_iff_Ioo`,
    `Papers.arxiv_2606_27260.SplitCif.hasMatrixOrderConvexityWithinOn_Icc_iff_Ioo`,
    `Papers.arxiv_2606_27260.SplitCif.convexOn_of_hasOrderConvexityOn_two`,
    `Papers.arxiv_2606_27260.SplitCif.convexOn_Icc_of_hasOrderConvexityOn_two`.
  - `\label{eq:conjecture_AEOC}`:
    `Papers.arxiv_2606_27260.SplitCif.SplitCifLogDetEvenConvexity`,
    `Papers.arxiv_2606_27260.SplitCif.SplitCifTraceEvenConvexity`,
    `Papers.arxiv_2606_27260.SplitCif.SplitCifArbitraryEvenOrderConvexity`,
    `Papers.arxiv_2606_27260.SplitCif.splitCifLogDetEvenConvexity_iff_Icc`,
    `Papers.arxiv_2606_27260.SplitCif.splitCifTraceEvenConvexity_iff_Icc`,
    `Papers.arxiv_2606_27260.SplitCif.splitCifEvenConvexity_of_arbitraryEvenOrderConvexity`,
    `Papers.arxiv_2606_27260.SplitCif.convexOn_splitCifLogDetObj_of_arbitraryEvenOrderConvexity`,
    `Papers.arxiv_2606_27260.SplitCif.convexOn_splitCifTraceObj_of_arbitraryEvenOrderConvexity`,
    `Papers.arxiv_2606_27260.SplitCif.not_logDet_zeroOrder_convexity_finTwo`.
-/

public section

noncomputable section

open scoped Matrix.Norms.Operator ContDiff Topology MatrixOrder

namespace Papers.arxiv_2606_27260.SplitCif

/-! ### General `m`-th-Order Convexity and Connection to Conventional Convexity -/

section OrderConvexity

/-- A scalar function `f : ℝ → ℝ` has `m`-th-order convexity on `s` if `0 ≤ iteratedDeriv m f x`
for every `x ∈ s`. -/
def HasOrderConvexityOn (s : Set ℝ) (m : ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ x ∈ s, 0 ≤ iteratedDeriv m f x

/-- Definitional characterization of `SplitCif.HasOrderConvexityOn`. -/
theorem hasOrderConvexityOn_def (s : Set ℝ) (m : ℕ) (f : ℝ → ℝ) :
    HasOrderConvexityOn s m f = (∀ x ∈ s, 0 ≤ iteratedDeriv m f x) := by rfl

/-- Simp characterization of `SplitCif.HasOrderConvexityOn`. -/
@[simp, grind =]
theorem hasOrderConvexityOn_iff {s : Set ℝ} {m : ℕ} {f : ℝ → ℝ} :
    HasOrderConvexityOn s m f ↔ ∀ x ∈ s, 0 ≤ iteratedDeriv m f x := Iff.rfl

/-- A scalar function `f : ℝ → ℝ` has `m`-th-order convexity within `s` if
`0 ≤ iteratedDerivWithin m f s x` for every `x ∈ s`. -/
def HasOrderConvexityWithinOn (s : Set ℝ) (m : ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ x ∈ s, 0 ≤ iteratedDerivWithin m f s x

/-- Definitional characterization of `SplitCif.HasOrderConvexityWithinOn`. -/
theorem hasOrderConvexityWithinOn_def (s : Set ℝ) (m : ℕ) (f : ℝ → ℝ) :
    HasOrderConvexityWithinOn s m f = (∀ x ∈ s, 0 ≤ iteratedDerivWithin m f s x) := by rfl

/-- Simp characterization of `SplitCif.HasOrderConvexityWithinOn`. -/
@[simp, grind =]
theorem hasOrderConvexityWithinOn_iff {s : Set ℝ} {m : ℕ} {f : ℝ → ℝ} :
    HasOrderConvexityWithinOn s m f ↔ ∀ x ∈ s, 0 ≤ iteratedDerivWithin m f s x := Iff.rfl

/-- A matrix-valued function `F : ℝ → Matrix ι ι ℝ` has `m`-th-order Loewner convexity on `s` if
`(iteratedDeriv m F x).PosSemidef` for every `x ∈ s`. -/
def HasMatrixOrderConvexityOn {ι : Type*} [Fintype ι] (s : Set ℝ) (m : ℕ)
    (F : ℝ → Matrix ι ι ℝ) : Prop :=
  ∀ x ∈ s, (iteratedDeriv m F x).PosSemidef

/-- Definitional characterization of `SplitCif.HasMatrixOrderConvexityOn`. -/
theorem hasMatrixOrderConvexityOn_def {ι : Type*} [Fintype ι] (s : Set ℝ) (m : ℕ)
    (F : ℝ → Matrix ι ι ℝ) :
    HasMatrixOrderConvexityOn s m F = (∀ x ∈ s, (iteratedDeriv m F x).PosSemidef) := by rfl

/-- Simp characterization of `SplitCif.HasMatrixOrderConvexityOn`. -/
@[simp, grind =]
theorem hasMatrixOrderConvexityOn_iff {ι : Type*} [Fintype ι] {s : Set ℝ} {m : ℕ}
    {F : ℝ → Matrix ι ι ℝ} :
    HasMatrixOrderConvexityOn s m F ↔ ∀ x ∈ s, (iteratedDeriv m F x).PosSemidef := Iff.rfl

/-- A matrix-valued function `F : ℝ → Matrix ι ι ℝ` has `m`-th-order Loewner convexity within `s`
if `(iteratedDerivWithin m F s x).PosSemidef` for every `x ∈ s`. -/
def HasMatrixOrderConvexityWithinOn {ι : Type*} [Fintype ι] (s : Set ℝ) (m : ℕ)
    (F : ℝ → Matrix ι ι ℝ) : Prop :=
  ∀ x ∈ s, (iteratedDerivWithin m F s x).PosSemidef

/-- Definitional characterization of `SplitCif.HasMatrixOrderConvexityWithinOn`. -/
theorem hasMatrixOrderConvexityWithinOn_def {ι : Type*} [Fintype ι] (s : Set ℝ) (m : ℕ)
    (F : ℝ → Matrix ι ι ℝ) :
    HasMatrixOrderConvexityWithinOn s m F =
      (∀ x ∈ s, (iteratedDerivWithin m F s x).PosSemidef) := by rfl

/-- Simp characterization of `SplitCif.HasMatrixOrderConvexityWithinOn`. -/
@[simp, grind =]
theorem hasMatrixOrderConvexityWithinOn_iff {ι : Type*} [Fintype ι] {s : Set ℝ} {m : ℕ}
    {F : ℝ → Matrix ι ι ℝ} :
    HasMatrixOrderConvexityWithinOn s m F ↔
      ∀ x ∈ s, (iteratedDerivWithin m F s x).PosSemidef := Iff.rfl

private lemma iteratedDerivWithin_Icc_mem_iff_Ioo {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} (hK : IsClosed K)
    {f g : ℝ → E} {a b : ℝ} (hab : a < b) {m : ℕ}
    (heq : ∀ w ∈ Set.Icc a b, f w = g w)
    (hg : ∀ w ∈ Set.Icc a b, ContDiffAt ℝ m g w) :
    (∀ w ∈ Set.Icc a b, iteratedDerivWithin m f (Set.Icc a b) w ∈ K) ↔
      ∀ w ∈ Set.Ioo a b, iteratedDeriv m f w ∈ K := by
  have hf_on : Set.EqOn f g (Set.Ioo a b) := fun _ hw ↦ heq _ ⟨hw.1.le, hw.2.le⟩
  have heq_Ioo : Set.EqOn (iteratedDeriv m f) (iteratedDeriv m g) (Set.Ioo a b) :=
    hf_on.iteratedDeriv_of_isOpen isOpen_Ioo m
  constructor
  · intro h w hw
    rw [heq_Ioo hw, ← iteratedDerivWithin_Icc_eq_iteratedDeriv_of_ext hab ⟨hw.1.le, hw.2.le⟩
      heq (hg w ⟨hw.1.le, hw.2.le⟩)]
    exact h w ⟨hw.1.le, hw.2.le⟩
  · intro h w hw
    rw [iteratedDerivWithin_Icc_eq_iteratedDeriv_of_ext hab hw heq (hg w hw)]
    have hw_cl : w ∈ closure (Set.Ioo a b) := by
      rwa [closure_Ioo hab.ne]
    have hcont : ContinuousAt (iteratedDeriv m g) w := by
      rw [iteratedDeriv_eq_equiv_comp]
      exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin m) E).symm.continuous.continuousAt.comp
        ((hg w hw).continuousAt_iteratedFDeriv le_rfl)
    have hmem_cl : iteratedDeriv m g w ∈ closure (iteratedDeriv m g '' Set.Ioo a b) :=
      mem_closure_image hcont hw_cl
    refine closure_minimal ?_ hK hmem_cl
    rintro _ ⟨t, ht, rfl⟩
    rw [← heq_Ioo ht]
    exact h t ht

/-- For `a < b`, if `f : ℝ → ℝ` agrees on `[a, b]` with a function `g` that is `C^m` at every
point of `[a, b]`, then `m`-th-order convexity within `[a, b]` is equivalent to `m`-th-order
convexity on `(a, b)`. -/
theorem hasOrderConvexityWithinOn_Icc_iff_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b) {m : ℕ}
    (heq : ∀ w ∈ Set.Icc a b, f w = g w) (hg : ∀ w ∈ Set.Icc a b, ContDiffAt ℝ m g w) :
    HasOrderConvexityWithinOn (Set.Icc a b) m f ↔ HasOrderConvexityOn (Set.Ioo a b) m f := by
  simpa only [hasOrderConvexityWithinOn_iff, hasOrderConvexityOn_iff, Set.mem_Ici] using
    iteratedDerivWithin_Icc_mem_iff_Ioo (K := Set.Ici (0 : ℝ)) isClosed_Ici hab heq hg

/-- For `a < b`, if `F : ℝ → Matrix ι ι ℝ` agrees on `[a, b]` with a function `G` that is `C^m` at
every point of `[a, b]`, then `m`-th-order Loewner convexity within `[a, b]` is equivalent to
`m`-th-order Loewner convexity on `(a, b)`. -/
theorem hasMatrixOrderConvexityWithinOn_Icc_iff_Ioo {ι : Type*} [Fintype ι]
    {F G : ℝ → Matrix ι ι ℝ} {a b : ℝ} (hab : a < b) {m : ℕ}
    (heq : ∀ w ∈ Set.Icc a b, F w = G w) (hG : ∀ w ∈ Set.Icc a b, ContDiffAt ℝ m G w) :
    HasMatrixOrderConvexityWithinOn (Set.Icc a b) m F ↔
      HasMatrixOrderConvexityOn (Set.Ioo a b) m F := by
  simpa only [hasMatrixOrderConvexityWithinOn_iff, hasMatrixOrderConvexityOn_iff,
    Set.mem_ofPred_eq] using
    iteratedDerivWithin_Icc_mem_iff_Ioo (K := {M : Matrix ι ι ℝ | M.PosSemidef})
      isClosed_setOfPred_posSemidef hab heq hG

private lemma differentiableOn_deriv_of_contDiffOn_two_of_isOpen {s : Set ℝ} {f : ℝ → ℝ}
    (hcd : ContDiffOn ℝ 2 f s) (hs : IsOpen s) :
    DifferentiableOn ℝ (deriv f) s := by
  have h1 : DifferentiableOn ℝ (iteratedDerivWithin 1 f s) s :=
    hcd.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num) hs.uniqueDiffOn
  have heq : Set.EqOn (iteratedDerivWithin 1 f s) (deriv f) s := by
    intro x hx
    rw [iteratedDerivWithin_of_isOpen hs hx, iteratedDeriv_one]
  exact h1.congr fun x hx ↦ (heq hx).symm

/-- Second-order convexity of a `C^2` function on an open convex set `s ⊆ ℝ` implies conventional
convexity `ConvexOn ℝ s f`. -/
theorem convexOn_of_hasOrderConvexityOn_two {s : Set ℝ} {f : ℝ → ℝ}
    (hs : Convex ℝ s) (hcd : ContDiffOn ℝ 2 f s) (hopen : IsOpen s)
    (hconv : HasOrderConvexityOn s 2 f) :
    ConvexOn ℝ s f := by
  refine convexOn_of_deriv2_nonneg' hs (hcd.differentiableOn (by norm_num))
    (differentiableOn_deriv_of_contDiffOn_two_of_isOpen hcd hopen) fun x hx ↦ ?_
  rw [← iteratedDeriv_eq_iterate]
  exact (hasOrderConvexityOn_iff.mp hconv) x hx

/-- On a closed interval `[a, b]`, continuity on `[a, b]`, `C^2` regularity on `(a, b)`, and
second-order convexity on `(a, b)` imply conventional convexity `ConvexOn ℝ (Set.Icc a b) f`. -/
theorem convexOn_Icc_of_hasOrderConvexityOn_two {a b : ℝ} {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Icc a b)) (hcd : ContDiffOn ℝ 2 f (Set.Ioo a b))
    (hconv : HasOrderConvexityOn (Set.Ioo a b) 2 f) :
    ConvexOn ℝ (Set.Icc a b) f := by
  refine convexOn_of_deriv2_nonneg (convex_Icc a b) hcont ?_ ?_ ?_
  · rw [interior_Icc]
    exact hcd.differentiableOn (by norm_num)
  · rw [interior_Icc]
    exact differentiableOn_deriv_of_contDiffOn_two_of_isOpen hcd isOpen_Ioo
  · intro x hx
    rw [interior_Icc] at hx
    rw [← iteratedDeriv_eq_iterate]
    exact (hasOrderConvexityOn_iff.mp hconv) x hx

end OrderConvexity

/-! ### Arbitrary Even-Order Convexity Conjecture and Reindexing Invariance -/

section Conjecture

section ConjectureDefs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Arbitrary even-order convexity on `(0, 1)` for the Split CIF log-determinant objective
`splitCifLogDetObj P1d P1i P2d P2i`. -/
def SplitCifLogDetEvenConvexity (P1d P1i P2d P2i : Matrix ι ι ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    HasOrderConvexityOn (Set.Ioo 0 1) (2 * k) (splitCifLogDetObj P1d P1i P2d P2i)

/-- Definitional characterization of `SplitCif.SplitCifLogDetEvenConvexity`. -/
theorem splitCifLogDetEvenConvexity_def (P1d P1i P2d P2i : Matrix ι ι ℝ) :
    SplitCifLogDetEvenConvexity P1d P1i P2d P2i =
      (∀ k : ℕ, 1 ≤ k →
        HasOrderConvexityOn (Set.Ioo 0 1) (2 * k) (splitCifLogDetObj P1d P1i P2d P2i)) := by rfl

/-- Simp characterization of `SplitCif.SplitCifLogDetEvenConvexity`. -/
@[simp, grind =]
theorem splitCifLogDetEvenConvexity_iff {P1d P1i P2d P2i : Matrix ι ι ℝ} :
    SplitCifLogDetEvenConvexity P1d P1i P2d P2i ↔
      ∀ k : ℕ, 1 ≤ k →
        HasOrderConvexityOn (Set.Ioo 0 1) (2 * k) (splitCifLogDetObj P1d P1i P2d P2i) := Iff.rfl

/-- Arbitrary even-order convexity on `(0, 1)` for the Split CIF trace objective
`splitCifTraceObj P1d P1i P2d P2i`. -/
def SplitCifTraceEvenConvexity (P1d P1i P2d P2i : Matrix ι ι ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    HasOrderConvexityOn (Set.Ioo 0 1) (2 * k) (splitCifTraceObj P1d P1i P2d P2i)

/-- Definitional characterization of `SplitCif.SplitCifTraceEvenConvexity`. -/
theorem splitCifTraceEvenConvexity_def (P1d P1i P2d P2i : Matrix ι ι ℝ) :
    SplitCifTraceEvenConvexity P1d P1i P2d P2i =
      (∀ k : ℕ, 1 ≤ k →
        HasOrderConvexityOn (Set.Ioo 0 1) (2 * k) (splitCifTraceObj P1d P1i P2d P2i)) := by rfl

/-- Simp characterization of `SplitCif.SplitCifTraceEvenConvexity`. -/
@[simp, grind =]
theorem splitCifTraceEvenConvexity_iff {P1d P1i P2d P2i : Matrix ι ι ℝ} :
    SplitCifTraceEvenConvexity P1d P1i P2d P2i ↔
      ∀ k : ℕ, 1 ≤ k →
        HasOrderConvexityOn (Set.Ioo 0 1) (2 * k) (splitCifTraceObj P1d P1i P2d P2i) := Iff.rfl

end ConjectureDefs

/-- **Arbitrary Even-Order Convexity Conjecture for Split CIF**: for every dimension `d : ℕ` and
all positive-semidefinite matrices `P1d, P1i, P2d, P2i : Matrix (Fin d) (Fin d) ℝ` with
`P1d + P1i` and `P2d + P2i` positive definite, both `splitCifLogDetObj P1d P1i P2d P2i` and
`splitCifTraceObj P1d P1i P2d P2i` have `(2 * k)`-th-order convexity on `(0, 1)` for every
`k ≥ 1`. -/
def SplitCifArbitraryEvenOrderConvexity : Prop :=
  ∀ (d : ℕ) (P1d P1i P2d P2i : Matrix (Fin d) (Fin d) ℝ),
    P1d.PosSemidef → P1i.PosSemidef → (P1d + P1i).PosDef →
    P2d.PosSemidef → P2i.PosSemidef → (P2d + P2i).PosDef →
    SplitCifLogDetEvenConvexity P1d P1i P2d P2i ∧ SplitCifTraceEvenConvexity P1d P1i P2d P2i

/-- Definitional characterization of `SplitCif.SplitCifArbitraryEvenOrderConvexity`. -/
theorem splitCifArbitraryEvenOrderConvexity_def :
    SplitCifArbitraryEvenOrderConvexity =
      (∀ (d : ℕ) (P1d P1i P2d P2i : Matrix (Fin d) (Fin d) ℝ),
        P1d.PosSemidef → P1i.PosSemidef → (P1d + P1i).PosDef →
        P2d.PosSemidef → P2i.PosSemidef → (P2d + P2i).PosDef →
        SplitCifLogDetEvenConvexity P1d P1i P2d P2i ∧
          SplitCifTraceEvenConvexity P1d P1i P2d P2i) := by rfl

/-- Simp characterization of `SplitCif.SplitCifArbitraryEvenOrderConvexity`. -/
@[simp, grind =]
theorem splitCifArbitraryEvenOrderConvexity_iff :
    SplitCifArbitraryEvenOrderConvexity ↔
      ∀ (d : ℕ) (P1d P1i P2d P2i : Matrix (Fin d) (Fin d) ℝ),
        P1d.PosSemidef → P1i.PosSemidef → (P1d + P1i).PosDef →
        P2d.PosSemidef → P2i.PosSemidef → (P2d + P2i).PosDef →
        SplitCifLogDetEvenConvexity P1d P1i P2d P2i ∧
          SplitCifTraceEvenConvexity P1d P1i P2d P2i := Iff.rfl

section IccEquivalence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Under the standing Split CIF positivity hypotheses, even-order convexity of
`splitCifLogDetObj` on `(0, 1)` is equivalent to even-order convexity within `[0, 1]`. -/
theorem splitCifLogDetEvenConvexity_iff_Icc {P1d P1i P2d P2i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef)
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef) :
    SplitCifLogDetEvenConvexity P1d P1i P2d P2i ↔
      ∀ k : ℕ, 1 ≤ k →
        HasOrderConvexityWithinOn (Set.Icc 0 1) (2 * k) (splitCifLogDetObj P1d P1i P2d P2i) := by
  obtain ⟨δ, hδ, g, hg_cd, hg_eq⟩ :=
    exists_contDiffOn_ext_splitCifLogDetObj hP1d hP1i hP1 hP2d hP2i hP2
  rw [splitCifLogDetEvenConvexity_iff]
  refine forall₂_congr fun k _ ↦ (hasOrderConvexityWithinOn_Icc_iff_Ioo zero_lt_one
    (fun w hw ↦ (hg_eq w hw).symm) fun w hw ↦ ?_).symm
  have hw_oo : w ∈ Set.Ioo (-δ) (1 + δ) :=
    ⟨lt_of_lt_of_le (neg_lt_zero.mpr hδ) hw.1, lt_of_le_of_lt hw.2 (lt_add_of_pos_right 1 hδ)⟩
  exact ((hg_cd.of_le le_top).contDiffAt (isOpen_Ioo.mem_nhds hw_oo))

/-- Under the standing Split CIF positivity hypotheses, even-order convexity of
`splitCifTraceObj` on `(0, 1)` is equivalent to even-order convexity within `[0, 1]`. -/
theorem splitCifTraceEvenConvexity_iff_Icc {P1d P1i P2d P2i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef)
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef) :
    SplitCifTraceEvenConvexity P1d P1i P2d P2i ↔
      ∀ k : ℕ, 1 ≤ k →
        HasOrderConvexityWithinOn (Set.Icc 0 1) (2 * k) (splitCifTraceObj P1d P1i P2d P2i) := by
  obtain ⟨δ, hδ, g, hg_cd, hg_eq⟩ :=
    exists_contDiffOn_ext_splitCifTraceObj hP1d hP1i hP1 hP2d hP2i hP2
  rw [splitCifTraceEvenConvexity_iff]
  refine forall₂_congr fun k _ ↦ (hasOrderConvexityWithinOn_Icc_iff_Ioo zero_lt_one
    (fun w hw ↦ (hg_eq w hw).symm) fun w hw ↦ ?_).symm
  have hw_oo : w ∈ Set.Ioo (-δ) (1 + δ) :=
    ⟨lt_of_lt_of_le (neg_lt_zero.mpr hδ) hw.1, lt_of_le_of_lt hw.2 (lt_add_of_pos_right 1 hδ)⟩
  exact ((hg_cd.of_le le_top).contDiffAt (isOpen_Ioo.mem_nhds hw_oo))

end IccEquivalence

section Reindex

private lemma reindex_inv_smul_add {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (A B : Matrix ι ι ℝ) (t : ℝ) :
    (t • A.reindex e e + B.reindex e e)⁻¹ = (t • A + B)⁻¹.reindex e e := by
  have hlin : t • A.reindex e e + B.reindex e e = (t • A + B).reindex e e := by
    ext i j
    simp [Matrix.reindex_apply]
  rw [hlin, Matrix.inv_reindex]

private lemma splitCifInv1_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) {P1d P1i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef) (w : ℝ) :
    splitCifInv1 (P1d.reindex e e) (P1i.reindex e e) w = (splitCifInv1 P1d P1i w).reindex e e := by
  by_cases hw : w = 0
  · subst hw
    rw [splitCifInv1_zero, splitCifInv1_zero]
    have htend : Filter.Tendsto (fun t : ℝ ↦ (t⁻¹ • P1d + P1i)⁻¹) (𝓝[>] 0)
        (𝓝 (Filter.limUnder (𝓝[>] (0 : ℝ)) (fun t ↦ (t⁻¹ • P1d + P1i)⁻¹))) :=
      tendsto_inv_smul_add_zero_left hP1d hP1i hP1
    have hcont : Continuous (fun M : Matrix ι ι ℝ ↦ M.reindex e e) :=
      continuous_id.matrix_reindex e e
    have htend' : Filter.Tendsto (fun t : ℝ ↦ (t⁻¹ • P1d.reindex e e + P1i.reindex e e)⁻¹)
        (𝓝[>] 0)
        (𝓝 ((Filter.limUnder (𝓝[>] (0 : ℝ)) (fun t ↦ (t⁻¹ • P1d + P1i)⁻¹)).reindex e e)) := by
      refine (hcont.continuousAt.tendsto.comp htend).congr fun t ↦ ?_
      exact (reindex_inv_smul_add e P1d P1i t⁻¹).symm
    exact htend'.limUnder_eq
  · rw [splitCifInv1_of_ne_zero _ _ hw, splitCifInv1_of_ne_zero _ _ hw,
      splitCifCov1_def, splitCifCov1_def]
    exact reindex_inv_smul_add e P1d P1i w⁻¹

private lemma splitCifInv2_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) {P2d P2i : Matrix ι ι ℝ}
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef) (w : ℝ) :
    splitCifInv2 (P2d.reindex e e) (P2i.reindex e e) w = (splitCifInv2 P2d P2i w).reindex e e := by
  rw [splitCifInv2_def, splitCifInv2_def]
  exact splitCifInv1_reindex e hP2d hP2i hP2 (1 - w)

/-- Reindexing invariance of the fused Split CIF covariance `splitCifCov` under any bijection
`e : ι ≃ κ` (across arbitrary index universes) under the standing Split CIF positivity
hypotheses. -/
theorem splitCifCov_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) {P1d P1i P2d P2i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef)
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef) (w : ℝ) :
    splitCifCov (P1d.reindex e e) (P1i.reindex e e) (P2d.reindex e e) (P2i.reindex e e) w =
      (splitCifCov P1d P1i P2d P2i w).reindex e e := by
  rw [splitCifCov_def, splitCifCov_def, splitCifInv1_reindex e hP1d hP1i hP1 w,
    splitCifInv2_reindex e hP2d hP2i hP2 w]
  have hadd : (splitCifInv1 P1d P1i w).reindex e e + (splitCifInv2 P2d P2i w).reindex e e =
      (splitCifInv1 P1d P1i w + splitCifInv2 P2d P2i w).reindex e e := by
    ext i j
    simp [Matrix.reindex_apply]
  rw [hadd, Matrix.inv_reindex]

/-- Reindexing invariance of `splitCifLogDetObj` under any bijection `e : ι ≃ κ` under the
standing Split CIF positivity hypotheses. -/
theorem splitCifLogDetObj_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) {P1d P1i P2d P2i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef)
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef) (w : ℝ) :
    splitCifLogDetObj (P1d.reindex e e) (P1i.reindex e e)
        (P2d.reindex e e) (P2i.reindex e e) w =
      splitCifLogDetObj P1d P1i P2d P2i w := by
  rw [splitCifLogDetObj_def, splitCifLogDetObj_def,
    splitCifCov_reindex e hP1d hP1i hP1 hP2d hP2i hP2 w, Matrix.det_reindex_self]

/-- Reindexing invariance of `splitCifTraceObj` under any bijection `e : ι ≃ κ` under the
standing Split CIF positivity hypotheses. -/
theorem splitCifTraceObj_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) {P1d P1i P2d P2i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef)
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef) (w : ℝ) :
    splitCifTraceObj (P1d.reindex e e) (P1i.reindex e e)
        (P2d.reindex e e) (P2i.reindex e e) w =
      splitCifTraceObj P1d P1i P2d P2i w := by
  rw [splitCifTraceObj_def, splitCifTraceObj_def,
    splitCifCov_reindex e hP1d hP1i hP1 hP2d hP2i hP2 w]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact e.symm.sum_comp fun i ↦ splitCifCov P1d P1i P2d P2i w i i

/-- Transfer of `SplitCifArbitraryEvenOrderConvexity` from `Fin d` to any finite index type
`ι : Type*` (in an arbitrary universe) via `Fintype.equivFin ι`. -/
theorem splitCifEvenConvexity_of_arbitraryEvenOrderConvexity
    (hconj : SplitCifArbitraryEvenOrderConvexity)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {P1d P1i P2d P2i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef)
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef) :
    SplitCifLogDetEvenConvexity P1d P1i P2d P2i ∧ SplitCifTraceEvenConvexity P1d P1i P2d P2i := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have h1d' : (P1d.reindex e e).PosSemidef := hP1d.submatrix e.symm
  have h1i' : (P1i.reindex e e).PosSemidef := hP1i.submatrix e.symm
  have h1' : (P1d.reindex e e + P1i.reindex e e).PosDef := by
    have heq : P1d.reindex e e + P1i.reindex e e = (P1d + P1i).reindex e e := by
      ext i j; simp [Matrix.reindex_apply]
    rw [heq]
    exact hP1.submatrix e.symm.injective
  have h2d' : (P2d.reindex e e).PosSemidef := hP2d.submatrix e.symm
  have h2i' : (P2i.reindex e e).PosSemidef := hP2i.submatrix e.symm
  have h2' : (P2d.reindex e e + P2i.reindex e e).PosDef := by
    have heq : P2d.reindex e e + P2i.reindex e e = (P2d + P2i).reindex e e := by
      ext i j; simp [Matrix.reindex_apply]
    rw [heq]
    exact hP2.submatrix e.symm.injective
  obtain ⟨hlog', htr'⟩ :=
    (splitCifArbitraryEvenOrderConvexity_iff.mp hconj) (Fintype.card ι)
      (P1d.reindex e e) (P1i.reindex e e) (P2d.reindex e e) (P2i.reindex e e)
      h1d' h1i' h1' h2d' h2i' h2'
  have hfun_log :
      splitCifLogDetObj (P1d.reindex e e) (P1i.reindex e e) (P2d.reindex e e) (P2i.reindex e e) =
        splitCifLogDetObj P1d P1i P2d P2i :=
    funext fun w ↦ splitCifLogDetObj_reindex e hP1d hP1i hP1 hP2d hP2i hP2 w
  have hfun_tr :
      splitCifTraceObj (P1d.reindex e e) (P1i.reindex e e) (P2d.reindex e e) (P2i.reindex e e) =
        splitCifTraceObj P1d P1i P2d P2i :=
    funext fun w ↦ splitCifTraceObj_reindex e hP1d hP1i hP1 hP2d hP2i hP2 w
  rw [splitCifLogDetEvenConvexity_iff] at hlog'
  rw [splitCifTraceEvenConvexity_iff] at htr'
  rw [hfun_log] at hlog'
  rw [hfun_tr] at htr'
  exact ⟨splitCifLogDetEvenConvexity_iff.mpr hlog', splitCifTraceEvenConvexity_iff.mpr htr'⟩

/-- Conditional conventional convexity of `splitCifLogDetObj P1d P1i P2d P2i` on `[0, 1]` under
`SplitCifArbitraryEvenOrderConvexity` (specialized at `k = 1`). -/
theorem convexOn_splitCifLogDetObj_of_arbitraryEvenOrderConvexity
    (hconj : SplitCifArbitraryEvenOrderConvexity)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {P1d P1i P2d P2i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef)
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef) :
    ConvexOn ℝ (Set.Icc 0 1) (splitCifLogDetObj P1d P1i P2d P2i) := by
  have hlog :=
    (splitCifEvenConvexity_of_arbitraryEvenOrderConvexity hconj hP1d hP1i hP1 hP2d hP2i hP2).1
  have h2 : HasOrderConvexityOn (Set.Ioo 0 1) 2 (splitCifLogDetObj P1d P1i P2d P2i) :=
    (splitCifLogDetEvenConvexity_iff.mp hlog) 1 le_rfl
  exact convexOn_Icc_of_hasOrderConvexityOn_two
    (splitCifLogDetObj_continuousOn_Icc hP1d hP1i hP1 hP2d hP2i hP2)
    (splitCifLogDetObj_contDiffOn_Ioo hP1d hP1i hP1 hP2d hP2i hP2) h2

/-- Conditional conventional convexity of `splitCifTraceObj P1d P1i P2d P2i` on `[0, 1]` under
`SplitCifArbitraryEvenOrderConvexity` (specialized at `k = 1`). -/
theorem convexOn_splitCifTraceObj_of_arbitraryEvenOrderConvexity
    (hconj : SplitCifArbitraryEvenOrderConvexity)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {P1d P1i P2d P2i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef)
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef) :
    ConvexOn ℝ (Set.Icc 0 1) (splitCifTraceObj P1d P1i P2d P2i) := by
  have htr :=
    (splitCifEvenConvexity_of_arbitraryEvenOrderConvexity hconj hP1d hP1i hP1 hP2d hP2i hP2).2
  have h2 : HasOrderConvexityOn (Set.Ioo 0 1) 2 (splitCifTraceObj P1d P1i P2d P2i) :=
    (splitCifTraceEvenConvexity_iff.mp htr) 1 le_rfl
  exact convexOn_Icc_of_hasOrderConvexityOn_two
    (splitCifTraceObj_continuousOn_Icc hP1d hP1i hP1 hP2d hP2i hP2)
    (splitCifTraceObj_contDiffOn_Ioo hP1d hP1i hP1 hP2d hP2i hP2) h2

end Reindex

end Conjecture

/-! ### Concrete Intended-Domain Non-Vacuity and Sharpness Witnesses (`Fin 2`) -/

section Witnesses

private lemma finTwo_nonzero_sq_pos (x : Fin 2 → ℝ) (hx : x ≠ 0) : 0 < x 0 ^ 2 + x 1 ^ 2 := by
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra hnot
    push Not at hnot
    apply hx
    ext i
    fin_cases i
    · exact hnot.1
    · exact hnot.2
  rcases hne with h0 | h1
  · positivity
  · positivity

private lemma splitCifCov_inv_of_mem_Icc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P1d P1i P2d P2i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef)
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef)
    {w : ℝ} (hw : w ∈ Set.Icc 0 1) :
    (splitCifCov P1d P1i P2d P2i w)⁻¹ = splitCifInv1 P1d P1i w + splitCifInv2 P2d P2i w := by
  rw [splitCifCov_def]
  have hpd := splitCifInv1_add_splitCifInv2_posDef hP1d hP1i hP1 hP2d hP2i hP2 hw
  exact Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hpd.det_pos.ne')

private lemma tendsto_matrix_finTwo_nhdsGT_zero {F : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {L : Matrix (Fin 2) (Fin 2) ℝ}
    (hcont : ∀ i j, ContinuousAt (fun t ↦ F t i j) 0) (h0 : ∀ i j, F 0 i j = L i j) :
    Filter.Tendsto F (𝓝[>] 0) (𝓝 L) := by
  have hF0 : F 0 = L := Matrix.ext h0
  rw [← hF0]
  refine ContinuousAt.tendsto ?_ |>.mono_left nhdsWithin_le_nhds
  change ContinuousAt (fun t i j ↦ F t i j) 0
  rw [continuousAt_pi]
  intro i
  rw [continuousAt_pi]
  exact fun j ↦ hcont i j

/-- Intended-domain `Fin 2` non-vacuity witness: singular rank-1 non-commuting matrices
`P1d, P2d` paired with non-diagonal positive-definite `P1i, P2i` satisfy all six standing Split CIF
positivity hypotheses, yield positive-definite `splitCifCov` throughout `[0, 1]`, and exhibit
non-constant Split CIF behavior (`splitCifCov ... 0 ≠ splitCifCov ... 1`). -/
theorem splitCif_standing_witness_finTwo :
    let P1d : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
    let P1i : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
    let P2d : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![0, 1]]
    let P2i : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, -1], ![-1, 2]]
    P1d.PosSemidef ∧ P1i.PosSemidef ∧ (P1d + P1i).PosDef ∧
    P2d.PosSemidef ∧ P2i.PosSemidef ∧ (P2d + P2i).PosDef ∧
    ¬ P1d.PosDef ∧ ¬ P2d.PosDef ∧
    P1d * P1i ≠ P1i * P1d ∧ P2d * P2i ≠ P2i * P2d ∧
    (∀ w ∈ Set.Icc (0 : ℝ) 1, (splitCifCov P1d P1i P2d P2i w).PosDef) ∧
    splitCifCov P1d P1i P2d P2i 0 ≠ splitCifCov P1d P1i P2d P2i 1 := by
  intro P1d P1i P2d P2i
  have hP1d : P1d.PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [P1d]
    · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, P1d, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [sq_nonneg (x 0)]
  have hP1i_pd : P1i.PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx ↦ ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [P1i]
    · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, P1i, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hsq : 0 < x 0 ^ 2 + x 1 ^ 2 := finTwo_nonzero_sq_pos x hx
      nlinarith [sq_nonneg (x 0 + x 1)]
  have hP1i : P1i.PosSemidef := hP1i_pd.posSemidef
  have hP1 : (P1d + P1i).PosDef := hP1i_pd.posSemidef_add hP1d
  have hP2d : P2d.PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [P2d]
    · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, P2d, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [sq_nonneg (x 1)]
  have hP2i_pd : P2i.PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx ↦ ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [P2i]
    · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, P2i, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hsq : 0 < x 0 ^ 2 + x 1 ^ 2 := finTwo_nonzero_sq_pos x hx
      nlinarith [sq_nonneg (x 0 - x 1)]
  have hP2i : P2i.PosSemidef := hP2i_pd.posSemidef
  have hP2 : (P2d + P2i).PosDef := hP2i_pd.posSemidef_add hP2d
  have hnot_P1d : ¬ P1d.PosDef := by
    intro hpd
    have hdet : P1d.det = 0 := by simp [Matrix.det_fin_two, P1d]
    exact hpd.det_pos.ne' hdet
  have hnot_P2d : ¬ P2d.PosDef := by
    intro hpd
    have hdet : P2d.det = 0 := by simp [Matrix.det_fin_two, P2d]
    exact hpd.det_pos.ne' hdet
  have hnc1 : P1d * P1i ≠ P1i * P1d := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two, P1d, P1i] at h01
  have hnc2 : P2d * P2i ≠ P2i * P2d := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two, P2d, P2i] at h01
  have hcov_pd : ∀ w ∈ Set.Icc (0 : ℝ) 1, (splitCifCov P1d P1i P2d P2i w).PosDef :=
    fun w hw ↦ splitCifCov_posDef hP1d hP1i hP1 hP2d hP2i hP2 hw
  have hne01 : splitCifCov P1d P1i P2d P2i 0 ≠ splitCifCov P1d P1i P2d P2i 1 := by
    let L₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![0, 1 / 2]]
    let L₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 2, 0], ![0, 0]]
    have hInv1_0 : splitCifInv1 P1d P1i 0 = L₁ := by
      let M₁ (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
        Matrix.of ![![2 * t / (2 + 3 * t), -t / (2 + 3 * t)],
          ![-t / (2 + 3 * t), (1 + 2 * t) / (2 + 3 * t)]]
      have hM₁_inv : ∀ t > 0, (t⁻¹ • P1d + P1i)⁻¹ = M₁ t := fun t ht ↦ by
        refine Matrix.inv_eq_right_inv ?_
        have hden : 2 + 3 * t ≠ 0 := by linarith
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, P1d, P1i, M₁] <;>
          field_simp [ht.ne', hden] <;> ring
      have htendM₁ : Filter.Tendsto M₁ (𝓝[>] 0) (𝓝 L₁) := by
        refine tendsto_matrix_finTwo_nhdsGT_zero (fun i j ↦ ?_) (fun i j ↦ ?_)
        · fin_cases i <;> fin_cases j <;>
            exact ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
        · fin_cases i <;> fin_cases j <;> norm_num [M₁, L₁]
      rw [splitCifInv1_zero]
      exact (htendM₁.congr'
        (eventually_nhdsWithin_of_forall fun t ht ↦ (hM₁_inv t ht).symm)).limUnder_eq
    have hInv2_0 : splitCifInv2 P2d P2i 0 = Matrix.of ![![3 / 5, 1 / 5], ![1 / 5, 2 / 5]] := by
      rw [splitCifInv2_of_ne_one _ _ zero_ne_one, splitCifCov2_def]
      refine Matrix.inv_eq_right_inv ?_
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, P2d, P2i] <;> norm_num
    have hInv1_1 : splitCifInv1 P1d P1i 1 = Matrix.of ![![2 / 5, -1 / 5], ![-1 / 5, 3 / 5]] := by
      rw [splitCifInv1_of_ne_zero _ _ one_ne_zero, splitCifCov1_def]
      refine Matrix.inv_eq_right_inv ?_
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, P1d, P1i] <;> norm_num
    have hInv2_1 : splitCifInv2 P2d P2i 1 = L₂ := by
      let M₂ (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
        Matrix.of ![![(1 + 2 * t) / (2 + 3 * t), t / (2 + 3 * t)],
          ![t / (2 + 3 * t), 2 * t / (2 + 3 * t)]]
      have hM₂_inv : ∀ t > 0, (t⁻¹ • P2d + P2i)⁻¹ = M₂ t := fun t ht ↦ by
        refine Matrix.inv_eq_right_inv ?_
        have hden : 2 + 3 * t ≠ 0 := by linarith
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, P2d, P2i, M₂] <;>
          field_simp [ht.ne', hden] <;> ring
      have htendM₂ : Filter.Tendsto M₂ (𝓝[>] 0) (𝓝 L₂) := by
        refine tendsto_matrix_finTwo_nhdsGT_zero (fun i j ↦ ?_) (fun i j ↦ ?_)
        · fin_cases i <;> fin_cases j <;>
            exact ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
        · fin_cases i <;> fin_cases j <;> norm_num [M₂, L₂]
      rw [splitCifInv2_one]
      exact (htendM₂.congr'
        (eventually_nhdsWithin_of_forall fun t ht ↦ (hM₂_inv t ht).symm)).limUnder_eq
    intro heq
    have hinv_eq := congrArg Inv.inv heq
    rw [splitCifCov_inv_of_mem_Icc hP1d hP1i hP1 hP2d hP2i hP2 ⟨le_rfl, zero_le_one⟩,
      splitCifCov_inv_of_mem_Icc hP1d hP1i hP1 hP2d hP2i hP2 ⟨zero_le_one, le_rfl⟩,
      hInv1_0, hInv2_0, hInv1_1, hInv2_1] at hinv_eq
    have h01 := congrFun (congrFun hinv_eq 0) 1
    norm_num [L₁, L₂] at h01
  exact ⟨hP1d, hP1i, hP1, hP2d, hP2i, hP2, hnot_P1d, hnot_P2d, hnc1, hnc2, hcov_pd, hne01⟩

/-- Sharpness witness for the restriction `1 ≤ k` in `SplitCifArbitraryEvenOrderConvexity`: for
the Kalman-filter special case `P1d = P2d = 0` and `P1i = P2i = 1` in `Fin 2` (which satisfies all
standing positivity hypotheses), `k = 0` fails `HasOrderConvexityOn (Set.Ioo 0 1) 0` because
`splitCifLogDetObj 0 1 0 1 (1 / 2) = Real.log ((1 / 2) ^ 2) < 0`. -/
theorem not_logDet_zeroOrder_convexity_finTwo :
    (0 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef ∧
    (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef ∧
    ((0 : Matrix (Fin 2) (Fin 2) ℝ) + 1).PosDef ∧
    ¬ HasOrderConvexityOn (Set.Ioo 0 1) 0
      (splitCifLogDetObj (0 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 1) := by
  refine ⟨Matrix.PosSemidef.zero, Matrix.PosDef.one.posSemidef,
    by simpa only [zero_add] using Matrix.PosDef.one, ?_⟩
  intro h0
  have hmem : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hnonneg : 0 ≤ iteratedDeriv 0
      (splitCifLogDetObj (0 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 1) (1 / 2) :=
    (hasOrderConvexityOn_iff.mp h0) (1 / 2) hmem
  rw [iteratedDeriv_zero, splitCifLogDetObj_def, splitCifCov_def, splitCifInv1_zero_left,
    splitCifInv2_zero_left, inv_one] at hnonneg
  have hinv2 : ((1 : Matrix (Fin 2) (Fin 2) ℝ) + 1)⁻¹ =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.add_mul, Matrix.one_mul, ← add_smul]
    norm_num
  rw [hinv2, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at hnonneg
  have hneg : Real.log ((1 / 2 : ℝ) ^ 2) < 0 :=
    Real.log_neg (by norm_num) (by norm_num)
  exact hneg.not_ge hnonneg

end Witnesses

end Papers.arxiv_2606_27260.SplitCif
