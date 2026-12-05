module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald Woukeng, "Graph Multivector
   Persistence: A Unified Framework for Dynamic Systems", arXiv:2603.00677,
   https://arxiv.org/abs/2603.00677v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00677.MorsePersistence

import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Tactic.LinearCombination

/-!
# Bottleneck Stability of Morse and Conley-Enriched Persistence Diagrams

Formalizes the bottleneck stability theorems for Morse persistence diagrams and Conley-enriched
Morse persistence diagrams under $L^\infty$ perturbations of the input relation matrix, together
with a concrete non-vacuity and sharpness witness on $V = \mathrm{Fin}\,3$
(`main.tex`, `arXiv:2603.00677v1`, lines 2174--2331) using only
standard Lean axioms:

1. **Theorem 2 (`\label{thm:diagram_stability}`, lines 2188--2243)**: for any finite linearly
   ordered vertex set `V` and relation matrices `W, W' : Matrix V V ℝ` with `‖W - W'‖ ≤ ε` (or
   `relMatrixSupDist W W' ≤ ε`),
   - finite-bar bottleneck stability: `diagBottleneckDist_morsePersistenceDiagram_le` and
     `diagBottleneckDist_morseDiagramFamily_le`;
   - windowed bottleneck stability on any `[a, b]` (and `[0, 1]`):
     `diagBottleneckDist_windowedMorseDiagram_le`;
   - full extended bottleneck stability covering finite bars and $\pm\infty$ rays:
     `isExtendedBottleneckMatched_extendedMorsePoint`.
2. **Corollary 1 (`\label{cor:conley_stability}`, lines 2257--2297)**: over any field `K`,
   - label-preserving partial matching `exists_pequiv_morsePersistenceDiagram_conleyBetti_eq`
     with `diagMatchingCost ≤ ε` preserving `x.1 = y.1` and `conleyBetti K` in all degrees `k`;
   - fiberwise stability bounds `diagBottleneckDist_conleyEnrichedFiberDiagram_le`,
     `diagBottleneckDist_windowedConleyEnrichedFiberDiagram_le`, and
     `isExtendedBottleneckMatched_extendedConleyEnrichedFiberDiagram`.
3. **Non-vacuity and sharpness witness on `V = Fin 3`**:
   `finThree_diagramStability_sharpness_witness` constructing `3 × 3` matrices
   `finThreeWitnessW₀` and `finThreeWitnessW₁` with `‖W₀ - W₁‖ = 1 / 4 > 0`, nonempty Morse and
   `(k = 0, β = 1)` Conley-enriched diagrams, and exact equality
   `diagBottleneckDist = ‖W₀ - W₁‖ = 1 / 4`.
-/

public section

namespace Papers.arxiv_2603_00677

open AlgebraicTopology CategoryTheory Relation Set
open scoped Finset Matrix.Norms.Elementwise

/-! ### 1. Bottleneck stability of Morse persistence diagrams -/

section DiagramStability
variable {V : Type*} [Fintype V] [LinearOrder V]

private theorem morseDiagramFamily_diag_or_matched {W W' : Matrix V V ℝ} {ε : ℝ}
    (h : ‖W - W'‖ ≤ ε) (M : Finset (UpperGraphPoset V)) :
    (dist (morseDiagramFamily W M) (diagonalProj (morseDiagramFamily W M)) ≤ ε ∧
      dist (morseDiagramFamily W' M) (diagonalProj (morseDiagramFamily W' M)) ≤ ε) ∨
      (IsFiniteMorseBar W M ∧ IsFiniteMorseBar W' M ∧
        dist (morseDiagramFamily W M) (morseDiagramFamily W' M) ≤ ε) := by
  have hε : 0 ≤ ε := nonneg_of_matrix_sub_norm_le h
  have h' : ‖W' - W‖ ≤ ε := norm_sub_rev W' W ▸ h
  by_cases hbdd₁ : BddBelow (morseActiveSet W M) ∧ BddAbove (morseActiveSet W M)
  · have hbdd₂ : BddBelow (morseActiveSet W' M) ∧ BddAbove (morseActiveSet W' M) :=
      ⟨(bddBelow_morseActiveSet_iff_bddBelow W W' M).mp hbdd₁.1,
        (bddAbove_morseActiveSet_iff_bddAbove W W' M).mp hbdd₁.2⟩
    rw [morseDiagramFamily_of_bdd hbdd₁.1 hbdd₁.2, morseDiagramFamily_of_bdd hbdd₂.1 hbdd₂.2]
    rcases intervalPoint_dist_or_diag_of_sandwich (d₀ := 0)
        (ordConnected_morseActiveSet W M) (ordConnected_morseActiveSet W' M)
        (fun _ ↦ hbdd₁) (fun _ ↦ hbdd₂) hε
        (fun _ ↦ morseActiveSet_sandwich h) (fun _ ↦ morseActiveSet_sandwich h') with
      hdiag | ⟨hne₁, hne₂, hdist⟩
    · exact Or.inl hdiag
    · exact Or.inr ⟨isFiniteMorseBar_iff.mpr ⟨hne₁, hbdd₁.1, hbdd₁.2⟩,
        isFiniteMorseBar_iff.mpr ⟨hne₂, hbdd₂.1, hbdd₂.2⟩, hdist⟩
  · have hnot₁ : ¬ IsFiniteMorseBar W M := fun hb ↦
      let ⟨_, hbL, hbU⟩ := isFiniteMorseBar_iff.mp hb; hbdd₁ ⟨hbL, hbU⟩
    have hnot₂ : ¬ IsFiniteMorseBar W' M := fun hb ↦
      let ⟨_, hbL, hbU⟩ := isFiniteMorseBar_iff.mp hb
      hbdd₁ ⟨(bddBelow_morseActiveSet_iff_bddBelow W' W M).mp hbL,
        (bddAbove_morseActiveSet_iff_bddAbove W' W M).mp hbU⟩
    rw [morseDiagramFamily_of_not_isFiniteMorseBar hnot₁,
      morseDiagramFamily_of_not_isFiniteMorseBar hnot₂,
      diagonalProj_eq_self_of_mem_diagonal rfl, dist_self]
    exact Or.inl ⟨hε, hε⟩

/-- Subset-indexed Morse diagram bottleneck stability: `‖W - W'‖ ≤ ε` implies
`diagBottleneckDist (morseDiagramFamily W) (morseDiagramFamily W') ≤ ε`. -/
theorem diagBottleneckDist_morseDiagramFamily_le {W W' : Matrix V V ℝ} {ε : ℝ}
    (h : ‖W - W'‖ ≤ ε) :
    diagBottleneckDist (morseDiagramFamily W) (morseDiagramFamily W') ≤ ε :=
  diagBottleneckDist_le_of_self_or_diag (nonneg_of_matrix_sub_norm_le h) fun M ↦
    (morseDiagramFamily_diag_or_matched h M).symm.imp (fun hm ↦ hm.2.2) id

/-- **Stability of Morse persistence diagrams**: if `‖W - W'‖ ≤ ε`, then
`diagBottleneckDist (morsePersistenceDiagram W) (morsePersistenceDiagram W') ≤ ε`. -/
theorem diagBottleneckDist_morsePersistenceDiagram_le {W W' : Matrix V V ℝ} {ε : ℝ}
    (h : ‖W - W'‖ ≤ ε) :
    diagBottleneckDist (morsePersistenceDiagram W) (morsePersistenceDiagram W') ≤ ε := by
  rw [diagBottleneckDist_morsePersistenceDiagram_eq]
  exact diagBottleneckDist_morseDiagramFamily_le h

/-- Formulation of `diagBottleneckDist_morsePersistenceDiagram_le` via `relMatrixSupDist`. -/
theorem diagBottleneckDist_morsePersistenceDiagram_le_of_relMatrixSupDist_le
    {W W' : Matrix V V ℝ} {ε : ℝ} (h : relMatrixSupDist W W' ≤ ε) :
    diagBottleneckDist (morsePersistenceDiagram W) (morsePersistenceDiagram W') ≤ ε :=
  diagBottleneckDist_morsePersistenceDiagram_le (relMatrixSupDist_eq_norm W W' ▸ h)

/-- Formulation of `diagBottleneckDist_morseDiagramFamily_le` via `relMatrixSupDist W W' ≤ ε`. -/
theorem diagBottleneckDist_morseDiagramFamily_le_of_relMatrixSupDist_le
    {W W' : Matrix V V ℝ} {ε : ℝ} (h : relMatrixSupDist W W' ≤ ε) :
    diagBottleneckDist (morseDiagramFamily W) (morseDiagramFamily W') ≤ ε :=
  diagBottleneckDist_morseDiagramFamily_le (relMatrixSupDist_eq_norm W W' ▸ h)

/-- Windowed Morse persistence diagram stability on any compact threshold window `[a, b]`. -/
theorem diagBottleneckDist_windowedMorseDiagram_le (a b : ℝ) {W W' : Matrix V V ℝ} {ε : ℝ}
    (h : ‖W - W'‖ ≤ ε) :
    diagBottleneckDist (windowedMorseDiagram a b W) (windowedMorseDiagram a b W') ≤ ε := by
  have h' : ‖W' - W‖ ≤ ε := norm_sub_rev W' W ▸ h
  rw [windowedMorseDiagram_def, windowedMorseDiagram_def]
  exact diagBottleneckDist_intervalPoint_le_of_sandwich
    (ordConnected_windowedMorseActiveSet a b W) (ordConnected_windowedMorseActiveSet a b W')
    (fun M _ ↦ ⟨bddBelow_windowedMorseActiveSet a b W M, bddAbove_windowedMorseActiveSet a b W M⟩)
    (fun M _ ↦ ⟨bddBelow_windowedMorseActiveSet a b W' M,
      bddAbove_windowedMorseActiveSet a b W' M⟩)
    (nonneg_of_matrix_sub_norm_le h)
    (fun _ _ ↦ windowedMorseActiveSet_sandwich a b h)
    (fun _ _ ↦ windowedMorseActiveSet_sandwich a b h')

/-- Windowed Morse persistence diagram stability on `[0, 1]`. -/
theorem diagBottleneckDist_windowedMorseDiagram_unitInterval_le {W W' : Matrix V V ℝ} {ε : ℝ}
    (h : ‖W - W'‖ ≤ ε) :
    diagBottleneckDist (windowedMorseDiagram 0 1 W) (windowedMorseDiagram 0 1 W') ≤ ε :=
  diagBottleneckDist_windowedMorseDiagram_le 0 1 h

/-- Formulation of `diagBottleneckDist_windowedMorseDiagram_le` via `relMatrixSupDist`. -/
theorem diagBottleneckDist_windowedMorseDiagram_le_of_relMatrixSupDist_le (a b : ℝ)
    {W W' : Matrix V V ℝ} {ε : ℝ} (h : relMatrixSupDist W W' ≤ ε) :
    diagBottleneckDist (windowedMorseDiagram a b W) (windowedMorseDiagram a b W') ≤ ε :=
  diagBottleneckDist_windowedMorseDiagram_le a b (relMatrixSupDist_eq_norm W W' ▸ h)

private theorem extendedMorsePoint_pairMatched_or_diagMatched {W W' : Matrix V V ℝ} {ε : ℝ}
    (h : ‖W - W'‖ ≤ ε) (M : Finset (UpperGraphPoset V)) :
    (extendedMorsePoint W M).IsPairMatched (extendedMorsePoint W' M) ε ∨
      ((extendedMorsePoint W M).IsDiagMatched ε ∧ (extendedMorsePoint W' M).IsDiagMatched ε) := by
  have hε : 0 ≤ ε := nonneg_of_matrix_sub_norm_le h
  have h' : ‖W' - W‖ ≤ ε := norm_sub_rev W' W ▸ h
  let S₁ := morseActiveSet W M; let S₂ := morseActiveSet W' M
  have h₁₂ : ∀ mu, mu - ε ∈ S₁ → mu + ε ∈ S₁ → mu ∈ S₂ := fun _ ↦ morseActiveSet_sandwich h
  have h₂₁ : ∀ mu, mu - ε ∈ S₂ → mu + ε ∈ S₂ → mu ∈ S₁ := fun _ ↦ morseActiveSet_sandwich h'
  by_cases hbL₁ : BddBelow S₁
  · have hbL₂ : BddBelow S₂ := (bddBelow_morseActiveSet_iff_bddBelow W W' M).mp hbL₁
    by_cases hbU₁ : BddAbove S₁
    · have hbU₂ : BddAbove S₂ := (bddAbove_morseActiveSet_iff_bddAbove W W' M).mp hbU₁
      rw [extendedMorsePoint_of_bdd hbL₁ hbU₁, extendedMorsePoint_of_bdd hbL₂ hbU₂,
        ExtendedDiagramPoint.ofPair_def, ExtendedDiagramPoint.ofPair_def]
      rcases intervalPoint_dist_or_diag_of_sandwich (d₀ := 0)
          (ordConnected_morseActiveSet W M) (ordConnected_morseActiveSet W' M)
          (fun _ ↦ ⟨hbL₁, hbU₁⟩) (fun _ ↦ ⟨hbL₂, hbU₂⟩) hε h₁₂ h₂₁ with hdiag | ⟨_, _, hd⟩
      · exact Or.inr ⟨(ExtendedDiagramPoint.isDiagMatched_finite _ _ _).mpr hdiag.1,
          (ExtendedDiagramPoint.isDiagMatched_finite _ _ _).mpr hdiag.2⟩
      · exact Or.inl ((ExtendedDiagramPoint.isPairMatched_finite_finite _ _ _ _ _).mpr hd)
    · have hbU₂ : ¬ BddAbove S₂ := fun hu ↦
        hbU₁ ((bddAbove_morseActiveSet_iff_bddAbove W' W M).mp hu)
      have hne₁ : S₁.Nonempty := by
        by_contra he; exact hbU₁ (Set.not_nonempty_iff_eq_empty.mp he ▸ bddAbove_empty)
      have hne₂ : S₂.Nonempty := by
        by_contra he; exact hbU₂ (Set.not_nonempty_iff_eq_empty.mp he ▸ bddAbove_empty)
      rw [extendedMorsePoint_of_not_bddAbove hbL₁ hbU₁,
        extendedMorsePoint_of_not_bddAbove hbL₂ hbU₂]
      exact Or.inl ((ExtendedDiagramPoint.isPairMatched_birthInf_birthInf _ _ _).mpr
        (rayUp_sInf_dist_le_of_sandwich hne₁ hne₂
          (ordConnected_morseActiveSet W M) (ordConnected_morseActiveSet W' M)
          hbL₁ hbL₂ hbU₁ hbU₂ hε h₁₂ h₂₁))
  · have hbL₂ : ¬ BddBelow S₂ := fun hl ↦
      hbL₁ ((bddBelow_morseActiveSet_iff_bddBelow W' W M).mp hl)
    by_cases hbU₁ : BddAbove S₁
    · have hbU₂ : BddAbove S₂ := (bddAbove_morseActiveSet_iff_bddAbove W W' M).mp hbU₁
      have hne₁ : S₁.Nonempty := by
        by_contra he; exact hbL₁ (Set.not_nonempty_iff_eq_empty.mp he ▸ bddBelow_empty)
      have hne₂ : S₂.Nonempty := by
        by_contra he; exact hbL₂ (Set.not_nonempty_iff_eq_empty.mp he ▸ bddBelow_empty)
      rw [extendedMorsePoint_of_not_bddBelow hbL₁ hbU₁,
        extendedMorsePoint_of_not_bddBelow hbL₂ hbU₂]
      exact Or.inl ((ExtendedDiagramPoint.isPairMatched_deathNegInf_deathNegInf _ _ _).mpr
        (rayDown_sSup_dist_le_of_sandwich hne₁ hne₂
          (ordConnected_morseActiveSet W M) (ordConnected_morseActiveSet W' M)
          hbU₁ hbU₂ hbL₁ hbL₂ hε h₁₂ h₂₁))
    · have hbU₂ : ¬ BddAbove S₂ := fun hu ↦
        hbU₁ ((bddAbove_morseActiveSet_iff_bddAbove W' W M).mp hu)
      rw [extendedMorsePoint_of_not_bddBelow_of_not_bddAbove hbL₁ hbU₁,
        extendedMorsePoint_of_not_bddBelow_of_not_bddAbove hbL₂ hbU₂]
      exact Or.inl (by simp [hε])

/-- Full extended Morse persistence diagram stability (covering finite bars and $\pm\infty$ rays
simultaneously). -/
theorem isExtendedBottleneckMatched_extendedMorsePoint {W W' : Matrix V V ℝ} {ε : ℝ}
    (h : ‖W - W'‖ ≤ ε) :
    IsExtendedBottleneckMatched (extendedMorsePoint W) (extendedMorsePoint W') ε :=
  isExtendedBottleneckMatched_of_self_or_diag (nonneg_of_matrix_sub_norm_le h)
    (extendedMorsePoint_pairMatched_or_diagMatched h)

/-- Formulation of `isExtendedBottleneckMatched_extendedMorsePoint` via `relMatrixSupDist`. -/
theorem isExtendedBottleneckMatched_extendedMorsePoint_of_relMatrixSupDist_le
    {W W' : Matrix V V ℝ} {ε : ℝ} (h : relMatrixSupDist W W' ≤ ε) :
    IsExtendedBottleneckMatched (extendedMorsePoint W) (extendedMorsePoint W') ε :=
  isExtendedBottleneckMatched_extendedMorsePoint (relMatrixSupDist_eq_norm W W' ▸ h)

end DiagramStability

/-! ### 2. Conley-enriched stability -/

section ConleyEnrichedStability
variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Subset-preserving partial matching witness on `morsePersistenceDiagram`: when
`‖W - W'‖ ≤ ε`, there exists a partial equivalence `m` with `diagMatchingCost ≤ ε` that matches
identical underlying subsets (`x.1 = y.1`). -/
theorem exists_pequiv_morsePersistenceDiagram_eq_set {W W' : Matrix V V ℝ} {ε : ℝ}
    (h : ‖W - W'‖ ≤ ε) :
    ∃ m : {M : Finset (UpperGraphPoset V) // IsFiniteMorseBar W M} ≃.
        {M : Finset (UpperGraphPoset V) // IsFiniteMorseBar W' M},
      diagMatchingCost (morsePersistenceDiagram W) (morsePersistenceDiagram W') m ≤ ε ∧
        ∀ x y, m x = some y → x.1 = y.1 := by
  classical
  let P : Finset (UpperGraphPoset V) → Prop := fun M ↦
    IsFiniteMorseBar W M ∧ IsFiniteMorseBar W' M ∧
      dist (morseDiagramFamily W M) (morseDiagramFamily W' M) ≤ ε
  let m : {M // IsFiniteMorseBar W M} ≃. {M // IsFiniteMorseBar W' M} :=
    { toFun := fun x ↦ if hp : P x.1 then some ⟨x.1, hp.2.1⟩ else none
      invFun := fun y ↦ if hp : P y.1 then some ⟨y.1, hp.1⟩ else none
      inv := fun x y ↦ by
        split_ifs with hpy hpx hpx' <;>
          simp only [Option.some.injEq, Subtype.ext_iff, iff_false, false_iff]
        · exact eq_comm
        · intro heq; exact hpx (heq ▸ hpy)
        · intro heq; exact hpy (heq ▸ hpx') }
  refine ⟨m, diagMatchingCost_le_of_bounds (nonneg_of_matrix_sub_norm_le h)
    (fun x y hxy ↦ ?_) (fun x hx ↦ ?_) (fun y hy ↦ ?_), fun x y hxy ↦ ?_⟩
  · change (if hp : P x.1 then some ⟨x.1, hp.2.1⟩ else none) = some y at hxy
    split_ifs at hxy with hpx
    simp only [Option.some.injEq, Subtype.ext_iff] at hxy
    rw [morsePersistenceDiagram_apply, morsePersistenceDiagram_apply, ← hxy,
      ← morseDiagramFamily_of_isFiniteMorseBar x.2,
      ← morseDiagramFamily_of_isFiniteMorseBar hpx.2.1]
    exact hpx.2.2
  · have hnpx : ¬ P x.1 := fun hpx ↦ by simp [m, hpx] at hx
    have hdiag := (morseDiagramFamily_diag_or_matched h x.1).resolve_right hnpx
    rw [morsePersistenceDiagram_apply, ← morseDiagramFamily_of_isFiniteMorseBar x.2]
    exact hdiag.1
  · have hnpy : ¬ P y.1 := fun hpy ↦ by simp [m, PEquiv.symm, hpy] at hy
    have hdiag := (morseDiagramFamily_diag_or_matched h y.1).resolve_right hnpy
    rw [morsePersistenceDiagram_apply, ← morseDiagramFamily_of_isFiniteMorseBar y.2]
    exact hdiag.2
  · change (if hp : P x.1 then some ⟨x.1, hp.2.1⟩ else none) = some y at hxy
    split_ifs at hxy with hpx
    exact Option.some.inj hxy ▸ rfl

/-- **Conley-enriched stability (partial-matching form)**: over any field `K`, `‖W - W'‖ ≤ ε`
yields a partial matching `m` of `morsePersistenceDiagram` with cost `≤ ε` preserving
`conleyBetti K` in all degrees `k : ℕ` simultaneously. -/
theorem exists_pequiv_morsePersistenceDiagram_conleyBetti_eq (K : Type*) [Field K]
    {W W' : Matrix V V ℝ} {ε : ℝ} (h : ‖W - W'‖ ≤ ε) :
    ∃ m : {M : Finset (UpperGraphPoset V) // IsFiniteMorseBar W M} ≃.
        {M : Finset (UpperGraphPoset V) // IsFiniteMorseBar W' M},
      diagMatchingCost (morsePersistenceDiagram W) (morsePersistenceDiagram W') m ≤ ε ∧
        ∀ x y, m x = some y → x.1 = y.1 ∧ ∀ k : ℕ,
          conleyBetti K (↑x.1 : Set (UpperGraphPoset V)) k =
            conleyBetti K (↑y.1 : Set (UpperGraphPoset V)) k := by
  obtain ⟨m, hm, heq⟩ := exists_pequiv_morsePersistenceDiagram_eq_set h
  exact ⟨m, hm, fun x y hxy ↦ ⟨heq x y hxy, fun k ↦ by rw [heq x y hxy]⟩⟩

/-- **Conley-enriched fiberwise finite-bar stability**: over any field `K`, `‖W - W'‖ ≤ ε`
implies `diagBottleneckDist ≤ ε` on `conleyEnrichedFiberDiagram K W k β`. -/
theorem diagBottleneckDist_conleyEnrichedFiberDiagram_le (K : Type*) [Field K]
    {W W' : Matrix V V ℝ} {ε : ℝ} (h : ‖W - W'‖ ≤ ε) (k β : ℕ) :
    diagBottleneckDist (conleyEnrichedFiberDiagram K W k β)
      (conleyEnrichedFiberDiagram K W' k β) ≤ ε := by
  classical
  let P : Finset (UpperGraphPoset V) → Prop := fun M ↦
    IsFiniteMorseBar W M ∧ IsFiniteMorseBar W' M ∧
      dist (morseDiagramFamily W M) (morseDiagramFamily W' M) ≤ ε
  let m : ConleyFiniteMorseBar K W k β ≃. ConleyFiniteMorseBar K W' k β :=
    { toFun := fun x ↦ if hp : P x.1 then some ⟨x.1, hp.2.1, x.2.2⟩ else none
      invFun := fun y ↦ if hp : P y.1 then some ⟨y.1, hp.1, y.2.2⟩ else none
      inv := fun x y ↦ by
        split_ifs with hpy hpx hpx' <;>
          simp only [Option.some.injEq, Subtype.ext_iff, iff_false, false_iff]
        · exact eq_comm
        · intro heq; exact hpx (heq ▸ hpy)
        · intro heq; exact hpy (heq ▸ hpx') }
  refine (diagBottleneckDist_le_diagMatchingCost _ _ m).trans
    (diagMatchingCost_le_of_bounds (nonneg_of_matrix_sub_norm_le h)
      (fun x y hxy ↦ ?_) (fun x hx ↦ ?_) (fun y hy ↦ ?_))
  · change (if hp : P x.1 then some ⟨x.1, hp.2.1, x.2.2⟩ else none) = some y at hxy
    split_ifs at hxy with hpx
    simp only [Option.some.injEq, Subtype.ext_iff] at hxy
    rw [conleyEnrichedFiberDiagram_apply, conleyEnrichedFiberDiagram_apply, ← hxy,
      ← morseDiagramFamily_of_isFiniteMorseBar x.2.1,
      ← morseDiagramFamily_of_isFiniteMorseBar hpx.2.1]
    exact hpx.2.2
  · have hnpx : ¬ P x.1 := fun hpx ↦ by simp [m, hpx] at hx
    have hdiag := (morseDiagramFamily_diag_or_matched h x.1).resolve_right hnpx
    rw [conleyEnrichedFiberDiagram_apply, ← morseDiagramFamily_of_isFiniteMorseBar x.2.1]
    exact hdiag.1
  · have hnpy : ¬ P y.1 := fun hpy ↦ by simp [m, PEquiv.symm, hpy] at hy
    have hdiag := (morseDiagramFamily_diag_or_matched h y.1).resolve_right hnpy
    rw [conleyEnrichedFiberDiagram_apply, ← morseDiagramFamily_of_isFiniteMorseBar y.2.1]
    exact hdiag.2

/-- Formulation of `diagBottleneckDist_conleyEnrichedFiberDiagram_le` via `relMatrixSupDist`. -/
theorem diagBottleneckDist_conleyEnrichedFiberDiagram_le_of_relMatrixSupDist_le
    (K : Type*) [Field K] {W W' : Matrix V V ℝ} {ε : ℝ} (h : relMatrixSupDist W W' ≤ ε)
    (k β : ℕ) :
    diagBottleneckDist (conleyEnrichedFiberDiagram K W k β)
      (conleyEnrichedFiberDiagram K W' k β) ≤ ε :=
  diagBottleneckDist_conleyEnrichedFiberDiagram_le K (relMatrixSupDist_eq_norm W W' ▸ h) k β

/-- Fiberwise windowed Conley-enriched stability on any compact threshold window `[a, b]`. -/
theorem diagBottleneckDist_windowedConleyEnrichedFiberDiagram_le (a b : ℝ) (K : Type*) [Field K]
    {W W' : Matrix V V ℝ} {ε : ℝ} (h : ‖W - W'‖ ≤ ε) (k β : ℕ) :
    diagBottleneckDist (windowedConleyEnrichedFiberDiagram a b K W k β)
      (windowedConleyEnrichedFiberDiagram a b K W' k β) ≤ ε := by
  have h' : ‖W' - W‖ ≤ ε := norm_sub_rev W' W ▸ h
  rw [windowedConleyEnrichedFiberDiagram_def, windowedConleyEnrichedFiberDiagram_def]
  simp only [windowedMorseDiagram_apply]
  exact diagBottleneckDist_intervalPoint_le_of_sandwich (ι := ConleyMorseSubset K V k β)
    (fun x ↦ ordConnected_windowedMorseActiveSet a b W x.1)
    (fun x ↦ ordConnected_windowedMorseActiveSet a b W' x.1)
    (fun x _ ↦ ⟨bddBelow_windowedMorseActiveSet a b W x.1,
      bddAbove_windowedMorseActiveSet a b W x.1⟩)
    (fun x _ ↦ ⟨bddBelow_windowedMorseActiveSet a b W' x.1,
      bddAbove_windowedMorseActiveSet a b W' x.1⟩)
    (nonneg_of_matrix_sub_norm_le h)
    (fun _ _ ↦ windowedMorseActiveSet_sandwich a b h)
    (fun _ _ ↦ windowedMorseActiveSet_sandwich a b h')

/-- Fiberwise extended Conley-enriched stability across finite bars and $\pm\infty$ rays. -/
theorem isExtendedBottleneckMatched_extendedConleyEnrichedFiberDiagram (K : Type*) [Field K]
    {W W' : Matrix V V ℝ} {ε : ℝ} (h : ‖W - W'‖ ≤ ε) (k β : ℕ) :
    IsExtendedBottleneckMatched (extendedConleyEnrichedFiberDiagram K W k β)
      (extendedConleyEnrichedFiberDiagram K W' k β) ε := by
  rw [extendedConleyEnrichedFiberDiagram_def, extendedConleyEnrichedFiberDiagram_def]
  exact isExtendedBottleneckMatched_of_self_or_diag (nonneg_of_matrix_sub_norm_le h) fun x ↦
    extendedMorsePoint_pairMatched_or_diagMatched h x.1

end ConleyEnrichedStability

/-! ### 3. Non-vacuity and sharpness witness on `V = Fin 3` -/

section FinThreeSharpnessWitness

/-- Family of `3 × 3` symmetric relation matrices activating only edge `(0, 1)` at threshold `c`
and all remaining off-diagonal entries below `0`. -/
def finThreeWitnessMatrix (c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then c else 0
/-- Base `3 × 3` witness relation matrix $W_0$ with edge weight $1$ on $(0, 1)$ and $(1, 0)$. -/
def finThreeWitnessW₀ : Matrix (Fin 3) (Fin 3) ℝ := finThreeWitnessMatrix 1
/-- Perturbed `3 × 3` witness matrix $W_1$ with weight $3 / 4$ on $(0, 1)$ and $(1, 0)$. -/
noncomputable def finThreeWitnessW₁ : Matrix (Fin 3) (Fin 3) ℝ := finThreeWitnessMatrix (3 / 4)

private def arc₀₁ : UpperArc (Fin 3) := ⟨(0, 1), upperTriangularDigraph_adj_iff.mpr (by decide)⟩
private def arc₀₂ : UpperArc (Fin 3) := ⟨(0, 2), upperTriangularDigraph_adj_iff.mpr (by decide)⟩
private def arc₁₂ : UpperArc (Fin 3) := ⟨(1, 2), upperTriangularDigraph_adj_iff.mpr (by decide)⟩
@[simp] private theorem arc₀₁_val : arc₀₁.1 = (0, 1) := rfl
@[simp] private theorem arc₀₂_val : arc₀₂.1 = (0, 2) := rfl
@[simp] private theorem arc₁₂_val : arc₁₂.1 = (1, 2) := rfl
private theorem arc₀₁_ne_arc₀₂ : arc₀₁ ≠ arc₀₂ := fun h ↦ by cases congrArg Subtype.val h
private theorem arc₀₁_ne_arc₁₂ : arc₀₁ ≠ arc₁₂ := fun h ↦ by cases congrArg Subtype.val h

/-- The closed connected edge-bar `{v₀, v₁, e₀₁}` in `UpperGraphPoset (Fin 3)`. -/
def finThreeEdgeBar : Finset (UpperGraphPoset (Fin 3)) := {.vertex 0, .vertex 1, .edge arc₀₁}

private theorem upperArc_fin_three_cases (e : UpperArc (Fin 3)) :
    e = arc₀₁ ∨ e = arc₀₂ ∨ e = arc₁₂ := by
  rcases e with ⟨⟨i, j⟩, hij⟩
  fin_cases i <;> fin_cases j <;> simp only [upperTriangularDigraph_adj_iff] at hij
  all_goals first | exact absurd hij (by decide) | exact Or.inl rfl |
    exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)

private theorem multivectorOf_finThreeWitness_mid {c lam : ℝ} (h0 : 0 ≤ lam) (hc : lam < c) :
    let 𝒱 := thresholdMultivectorField (finThreeWitnessMatrix c) lam
    multivectorOf 𝒱 (.edge arc₀₂) = {.edge arc₀₂} ∧
      multivectorOf 𝒱 (.edge arc₁₂) = {.edge arc₁₂} ∧
      multivectorOf 𝒱 (.vertex 2) = {.vertex 2} ∧
      multivectorOf 𝒱 (.edge arc₀₁) = finThreeEdgeBar ∧
      multivectorOf 𝒱 (.vertex 0) = finThreeEdgeBar ∧
      multivectorOf 𝒱 (.vertex 1) = finThreeEdgeBar := by
  intro 𝒱
  have he₀₂ : multivectorOf 𝒱 (.edge arc₀₂) = {.edge arc₀₂} :=
    multivectorOf_edge_eq_singleton_iff.mpr ⟨by simp [finThreeWitnessMatrix, h0],
      by simp [finThreeWitnessMatrix, h0]⟩
  have he₁₂ : multivectorOf 𝒱 (.edge arc₁₂) = {.edge arc₁₂} :=
    multivectorOf_edge_eq_singleton_iff.mpr ⟨by simp [finThreeWitnessMatrix, h0],
      by simp [finThreeWitnessMatrix, h0]⟩
  have hv₂ : multivectorOf 𝒱 (.vertex 2) = {.vertex 2} := by
    ext y; rw [mem_multivectorOf_thresholdMultivectorField_iff, Finset.mem_singleton]
    refine ⟨fun ⟨p⟩ ↦ ?_, fun hy ↦ hy ▸ .rfl⟩
    cases p with
    | nil => rfl
    | @cons _ b _ hadj _ =>
      rcases activeMergeGraph_adj_iff.mp hadj with ⟨v, e, hv, rfl, ht⟩ | ⟨_, _, hc', _⟩
      · cases hv
        rcases upperArc_fin_three_cases e with rfl | rfl | rfl <;>
          simp [isActiveVertexEdgeTrigger_iff, finThreeWitnessMatrix] at ht <;> linarith
      · cases hc'
  have hm := both_vertices_and_edge_merged_of_both_gt (W := finThreeWitnessMatrix c) (lam := lam)
    (e := arc₀₁) (by simp [finThreeWitnessMatrix, hc]) (by simp [finThreeWitnessMatrix, hc])
  have he₀₁ : multivectorOf 𝒱 (.edge arc₀₁) = finThreeEdgeBar := by
    ext y; refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
    · have heq := (multivectorOf_eq_iff 𝒱).mpr hy
      rcases y with v | e
      · fin_cases v
        · simp [finThreeEdgeBar]
        · simp [finThreeEdgeBar]
        · have hmem : GraphPoset.edge arc₀₁ ∈ ({.vertex 2} : Finset (UpperGraphPoset (Fin 3))) :=
            hv₂ ▸ heq ▸ mem_multivectorOf_self 𝒱 _
          simp at hmem
      · rcases upperArc_fin_three_cases e with rfl | rfl | rfl
        · simp [finThreeEdgeBar]
        · have hmem : GraphPoset.edge arc₀₁ ∈ ({.edge arc₀₂} : Finset _) :=
            he₀₂ ▸ heq ▸ mem_multivectorOf_self 𝒱 _
          exact (arc₀₁_ne_arc₀₂ (GraphPoset.edge.inj (Finset.mem_singleton.mp hmem))).elim
        · have hmem : GraphPoset.edge arc₀₁ ∈ ({.edge arc₁₂} : Finset _) :=
            he₁₂ ▸ heq ▸ mem_multivectorOf_self 𝒱 _
          exact (arc₀₁_ne_arc₁₂ (GraphPoset.edge.inj (Finset.mem_singleton.mp hmem))).elim
    · simp only [finThreeEdgeBar, Finset.mem_insert, Finset.mem_singleton] at hy
      exact hy.elim (fun h ↦ h ▸ hm.1 ▸ mem_multivectorOf_self 𝒱 _) fun h ↦
        h.elim (fun h ↦ h ▸ hm.2 ▸ mem_multivectorOf_self 𝒱 _)
          (fun h ↦ h ▸ mem_multivectorOf_self 𝒱 _)
  exact ⟨he₀₂, he₁₂, hv₂, he₀₁, hm.1.trans he₀₁, hm.2.trans he₀₁⟩

private theorem thresholdMorsePartition_finThreeWitness_mid {c lam : ℝ} (h0 : 0 ≤ lam)
    (hc : lam < c) :
    thresholdMorsePartition (finThreeWitnessMatrix c) lam =
      (thresholdMultivectorField (finThreeWitnessMatrix c) lam).toFinpartition := by
  rw [thresholdMorsePartition_def]
  obtain ⟨he₀₂, he₁₂, hv₂, he₀₁, hv₀, hv₁⟩ := multivectorOf_finThreeWitness_mid h0 hc
  set 𝒱 := thresholdMultivectorField (finThreeWitnessMatrix c) lam
  let isHigh : Finset (UpperGraphPoset (Fin 3)) → Prop := fun S ↦
    .edge arc₀₂ ∈ S ∨ .edge arc₁₂ ∈ S
  have hAnothigh : ¬ isHigh finThreeEdgeBar := by
    simp [isHigh, finThreeEdgeBar, arc₀₁_ne_arc₀₂.symm, arc₀₁_ne_arc₁₂.symm]
  have hvert_nothigh : ∀ v : Fin 3, ¬ isHigh (multivectorOf 𝒱 (.vertex v)) := fun v ↦ by
    fin_cases v
    · change ¬ isHigh (multivectorOf 𝒱 (.vertex 0)); rw [hv₀]; exact hAnothigh
    · change ¬ isHigh (multivectorOf 𝒱 (.vertex 1)); rw [hv₁]; exact hAnothigh
    · change ¬ isHigh (multivectorOf 𝒱 (.vertex 2)); rw [hv₂]; simp [isHigh]
  have hstep : ∀ {A B : {V // V ∈ 𝒱.parts}}, (mGraph 𝒱).Adj A B → A ≠ B →
      isHigh A.1 ∧ ¬ isHigh B.1 := by
    intro A B hadj hne
    obtain ⟨z, hzB, hzcl⟩ := mGraph_adj_iff.mp hadj
    obtain ⟨w, hwA, hzw⟩ := mem_posetClosure_iff.mp hzcl
    have hzw_ne : z ≠ w := fun heq ↦
      Finset.disjoint_left.mp (𝒱.disjoint A.2 B.2 (Subtype.coe_ne_coe.mpr hne)) hwA (heq ▸ hzB)
    rcases graphPoset_le_iff.mp hzw with rfl | ⟨v, e, rfl, rfl, hve⟩
    · exact (hzw_ne rfl).elim
    · have hAeq : A.1 = multivectorOf 𝒱 (.edge e) := (multivectorOf_eq_of_mem 𝒱 A.2 hwA).symm
      have hBeq : B.1 = multivectorOf 𝒱 (.vertex v) := (multivectorOf_eq_of_mem 𝒱 B.2 hzB).symm
      rcases upperArc_fin_three_cases e with rfl | rfl | rfl
      · exfalso; refine hne (Subtype.ext (hAeq.trans (he₀₁.trans ?_)))
        rcases hve with rfl | rfl
        · exact hv₀.symm.trans hBeq.symm
        · exact hv₁.symm.trans hBeq.symm
      · exact ⟨Or.inl hwA, hBeq ▸ hvert_nothigh v⟩
      · exact ⟨Or.inr hwA, hBeq ▸ hvert_nothigh v⟩
  have hpath : ∀ {A B : {V // V ∈ 𝒱.parts}}, ReflTransGen (mGraph 𝒱).Adj A B → A ≠ B →
      isHigh A.1 ∧ ¬ isHigh B.1 := by
    intro A B hAB; induction hAB with
    | refl => intro hne; exact (hne rfl).elim
    | @tail D E _ hDE ih =>
      intro hAE; by_cases hAD : A = D
      · subst hAD; exact hstep hDE hAE
      · obtain ⟨hA, hnD⟩ := ih hAD
        exact if h : D = E then h ▸ ⟨hA, hnD⟩ else absurd (hstep hDE h).1 hnD
  refine le_antisymm (fun M hM ↦ ?_) (le_morsePartition 𝒱)
  obtain ⟨x, hxM⟩ := (morsePartition 𝒱).nonempty_of_mem_parts hM
  refine ⟨multivectorOf 𝒱 x, multivectorOf_mem_parts 𝒱 x, fun y hyM ↦ ?_⟩
  have hpart : y ∈ (morsePartition 𝒱).part x :=
    ((morsePartition 𝒱).part_eq_of_mem hM hxM).symm ▸ hyM
  obtain ⟨hxy, hyx⟩ := Digraph.toSCC_eq_iff.mp (mem_part_morsePartition_iff.mp hpart)
  have heq : multivectorSubtype 𝒱 x = multivectorSubtype 𝒱 y :=
    Classical.byContradiction fun hne ↦ (hpath hyx (Ne.symm hne)).2 (hpath hxy hne).1
  exact (multivectorSubtype_eq_iff 𝒱).mp heq

private theorem thresholdMultivectorField_finThree_neg {c lam : ℝ} (hc : 0 < c) (h : lam < 0) :
    thresholdMultivectorField (finThreeWitnessMatrix c) lam = ⊤ :=
  wholeSpaceGraphMultivectorField_def (upperTriangularDigraph (Fin 3)) ▸
    thresholdMultivectorField_eq_wholeSpace_of_forall_lt fun i j _ ↦ by
      dsimp [finThreeWitnessMatrix]; split_ifs <;> linarith

private theorem thresholdMultivectorField_finThree_ge {c lam : ℝ} (hc : 0 < c) (h : c ≤ lam) :
    thresholdMultivectorField (finThreeWitnessMatrix c) lam = ⊥ :=
  singletonGraphMultivectorField_def (upperTriangularDigraph (Fin 3)) ▸
    thresholdMultivectorField_eq_singleton_of_forall_le fun i j _ ↦ by
      dsimp [finThreeWitnessMatrix]; split_ifs <;> linarith

private theorem morseActiveSet_finThreeEdgeBar {c : ℝ} (hc : 0 < c) :
    morseActiveSet (finThreeWitnessMatrix c) finThreeEdgeBar = Set.Ico 0 c := by
  ext lam; simp only [mem_morseActiveSet_iff, Set.mem_Ico]
  refine ⟨fun hmem ↦ ⟨not_lt.mp fun hneg ↦ ?_, not_le.mp fun hge ↦ ?_⟩, fun ⟨h0, hlt⟩ ↦ ?_⟩
  · rw [thresholdMorsePartition_def, thresholdMultivectorField_finThree_neg hc hneg,
      morsePartition_top, Finpartition.parts_top Finset.univ_nonempty.ne_empty,
      Finset.mem_singleton] at hmem
    have hv₂ : (GraphPoset.vertex 2 : UpperGraphPoset (Fin 3)) ∈ finThreeEdgeBar :=
      hmem.symm ▸ Finset.mem_univ _
    simp [finThreeEdgeBar] at hv₂
  · rw [thresholdMorsePartition_def, thresholdMultivectorField_finThree_ge hc hge,
      morsePartition_bot, Finpartition.mem_bot_iff] at hmem
    obtain ⟨x, -, hx⟩ := hmem
    have h0 : (GraphPoset.vertex 0 : UpperGraphPoset (Fin 3)) = x :=
      Finset.mem_singleton.mp (hx ▸ by simp [finThreeEdgeBar])
    have h1 : (GraphPoset.vertex 1 : UpperGraphPoset (Fin 3)) = x :=
      Finset.mem_singleton.mp (hx ▸ by simp [finThreeEdgeBar])
    cases h0.trans h1.symm
  · rw [thresholdMorsePartition_finThreeWitness_mid h0 hlt,
      ← (multivectorOf_finThreeWitness_mid h0 hlt).2.2.2.1]
    exact multivectorOf_mem_parts _ _

private theorem isFiniteMorseBar_finThreeWitness_iff {c : ℝ} (hc : 0 < c)
    (M : Finset (UpperGraphPoset (Fin 3))) :
    IsFiniteMorseBar (finThreeWitnessMatrix c) M ↔ M = finThreeEdgeBar := by
  rw [isFiniteMorseBar_iff]
  refine ⟨fun ⟨⟨lam, hlam⟩, hbL, hbU⟩ ↦ ?_, fun hM ↦ ?_⟩
  · have hnot_sing : ∀ x, M ≠ {x} := fun x hx ↦
      (not_bddAbove_morseActiveSet_iff (finThreeWitnessMatrix c) M).mpr ⟨x, hx⟩ hbU
    have hnot_univ : M ≠ Finset.univ := fun hx ↦
      (not_bddBelow_morseActiveSet_iff (finThreeWitnessMatrix c) M).mpr ⟨inferInstance, hx⟩ hbL
    have h0 : 0 ≤ lam := not_lt.mp fun hneg ↦ by
      rw [mem_morseActiveSet_iff, thresholdMorsePartition_def,
        thresholdMultivectorField_finThree_neg hc hneg, morsePartition_top,
        Finpartition.parts_top Finset.univ_nonempty.ne_empty, Finset.mem_singleton] at hlam
      exact hnot_univ hlam
    have hlt : lam < c := not_le.mp fun hge ↦ by
      rw [mem_morseActiveSet_iff, thresholdMorsePartition_def,
        thresholdMultivectorField_finThree_ge hc hge, morsePartition_bot,
        Finpartition.mem_bot_iff] at hlam
      obtain ⟨x, -, hx⟩ := hlam; exact hnot_sing x hx.symm
    rw [mem_morseActiveSet_iff, thresholdMorsePartition_finThreeWitness_mid h0 hlt] at hlam
    obtain ⟨x, hxM⟩ := (thresholdMultivectorField _ _).nonempty_of_mem_parts hlam
    have hMeq := (multivectorOf_eq_of_mem _ hlam hxM).symm
    obtain ⟨he₀₂, he₁₂, hv₂, he₀₁, hv₀, hv₁⟩ := multivectorOf_finThreeWitness_mid h0 hlt
    rcases x with v | e
    · fin_cases v
      · exact hMeq.trans hv₀
      · exact hMeq.trans hv₁
      · exact (hnot_sing _ (hMeq.trans hv₂)).elim
    · rcases upperArc_fin_three_cases e with rfl | rfl | rfl
      · exact hMeq.trans he₀₁
      · exact (hnot_sing _ (hMeq.trans he₀₂)).elim
      · exact (hnot_sing _ (hMeq.trans he₁₂)).elim
  · rw [hM, morseActiveSet_finThreeEdgeBar hc]
    exact ⟨⟨0, ⟨le_rfl, hc⟩⟩, bddBelow_Ico, bddAbove_Ico⟩

/-- Over any field `K`, the connected edge-bar `finThreeEdgeBar` has $\beta_0 = 1$. -/
theorem conleyBetti_finThreeEdgeBar_zero (K : Type*) [Field K] :
    conleyBetti K (↑finThreeEdgeBar : Set (UpperGraphPoset (Fin 3))) 0 = 1 := by
  classical
  let M : Set (UpperGraphPoset (Fin 3)) := ↑finThreeEdgeBar
  let Z := posetClosure M; let Y := posetMouth M
  have hZ : Z = M := by
    ext x; simp only [Z, mem_posetClosure_iff]
    refine ⟨fun ⟨a, ha, hxa⟩ ↦ ?_, fun hx ↦ ⟨x, hx, le_rfl⟩⟩
    simp only [M, finThreeEdgeBar, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha ⊢
    rcases ha with rfl | rfl | rfl
    · exact Or.inl (le_vertex_iff.mp hxa)
    · exact Or.inr (Or.inl (le_vertex_iff.mp hxa))
    · rcases graphPoset_le_iff.mp hxa with rfl | ⟨v, e, rfl, he, hve⟩
      · exact Or.inr (Or.inr rfl)
      · cases he
        exact hve.elim (fun hv ↦ Or.inl (congrArg _ hv))
          (fun hv ↦ Or.inr (Or.inl (congrArg _ hv)))
  have hY : Y = ∅ := by dsimp only [Y]; rw [posetMouth_def]; change Z \ M = ∅; rw [hZ, sdiff_self]
  have hnoY : ∀ {k : ℕ} (f : Fin (k + 1) → UpperGraphPoset (Fin 3)), ¬ ∀ i, f i ∈ Y :=
    fun _ h ↦ notMem_empty _ (hY ▸ h 0)
  let p₀ : PosetRelSimplex Z Y 0 := ⟨fun _ ↦ .vertex 0, fun _ _ h ↦ absurd h (by omega),
    fun _ ↦ hZ.symm ▸ by simp [M, finThreeEdgeBar], hnoY _⟩
  let p₁ : PosetRelSimplex Z Y 0 := ⟨fun _ ↦ .vertex 1, fun _ _ h ↦ absurd h (by omega),
    fun _ ↦ hZ.symm ▸ by simp [M, finThreeEdgeBar], hnoY _⟩
  let pₑ : PosetRelSimplex Z Y 0 := ⟨fun _ ↦ .edge arc₀₁, fun _ _ h ↦ absurd h (by omega),
    fun _ ↦ hZ.symm ▸ by simp [M, finThreeEdgeBar], hnoY _⟩
  have hp_exh : ∀ c : PosetRelSimplex Z Y 0, c = p₀ ∨ c = p₁ ∨ c = pₑ := fun c ↦ by
    have hc0 : c.1 0 ∈ M := hZ ▸ c.2.2.1 0
    simp only [M, finThreeEdgeBar, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hc0
    rcases hc0 with h0 | h1 | he
    · exact Or.inl (Subtype.ext (funext fun i ↦ by fin_cases i; exact h0))
    · exact Or.inr (Or.inl (Subtype.ext (funext fun i ↦ by fin_cases i; exact h1)))
    · exact Or.inr (Or.inr (Subtype.ext (funext fun i ↦ by fin_cases i; exact he)))
  have hp01 : p₀ ≠ p₁ := fun h ↦ by cases congr(($h).1 0)
  have hp0e : p₀ ≠ pₑ := fun h ↦ by cases congr(($h).1 0)
  have hp1e : p₁ ≠ pₑ := fun h ↦ by cases congr(($h).1 0)
  let σ₀ : PosetRelSimplex Z Y 1 := ⟨![.vertex 0, .edge arc₀₁],
    Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
      fin_cases i; exact vertex_lt_edge_iff.mpr (Or.inl rfl),
    fun i ↦ hZ.symm ▸ by fin_cases i <;> simp [M, finThreeEdgeBar], hnoY _⟩
  let σ₁ : PosetRelSimplex Z Y 1 := ⟨![.vertex 1, .edge arc₀₁],
    Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
      fin_cases i; exact vertex_lt_edge_iff.mpr (Or.inr rfl),
    fun i ↦ hZ.symm ▸ by fin_cases i <;> simp [M, finThreeEdgeBar], hnoY _⟩
  let B := posetRelBoundary K Z Y 0
  let aug : (PosetRelSimplex Z Y 0 →₀ K) →ₗ[K] K := Finsupp.linearCombination K fun _ ↦ (1 : K)
  have hd_edge : ∀ (σ : PosetRelSimplex Z Y 1) (p : PosetRelSimplex Z Y 0),
      σ.1 0 = p.1 0 → σ.1 1 = .edge arc₀₁ →
      B (Finsupp.single σ 1) = Finsupp.single pₑ 1 - Finsupp.single p 1 := by
    intro σ p h0 h1
    let s : PosetSimplex Z 1 := ⟨σ.1, σ.2.1, σ.2.2.1⟩
    rw [posetRelBoundary_single, one_smul, Fin.sum_univ_two,
      posetRelProjectSingle_of_not_forall K (c := s.face 0) (hnoY _),
      posetRelProjectSingle_of_not_forall K (c := s.face 1) (hnoY _)]
    have hf0 : (⟨(s.face 0).1, (s.face 0).2.1, (s.face 0).2.2, hnoY _⟩ :
        PosetRelSimplex Z Y 0) = pₑ :=
      Subtype.ext (funext fun i ↦ by fin_cases i; simpa [s, pₑ] using h1)
    have hf1 : (⟨(s.face 1).1, (s.face 1).2.1, (s.face 1).2.2, hnoY _⟩ :
        PosetRelSimplex Z Y 0) = p :=
      Subtype.ext (funext fun i ↦ by fin_cases i; simpa [s] using h0)
    simp [sub_eq_add_neg, hf0, hf1]
  have hd₀ := hd_edge σ₀ p₀ rfl rfl
  have hd₁ := hd_edge σ₁ p₁ rfl rfl
  have hrange_ker : LinearMap.range B = LinearMap.ker aug := by
    apply le_antisymm
    · rw [LinearMap.range_le_ker_iff]
      refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
      change aug (B (Finsupp.single c 1)) = 0
      rw [posetRelBoundary_single, one_smul, Fin.sum_univ_two,
        posetRelProjectSingle_of_not_forall K (hnoY _),
        posetRelProjectSingle_of_not_forall K (hnoY _)]
      simp [aug]
    · intro f hf
      have hf_eq : f = f p₀ • Finsupp.single p₀ 1 + f p₁ • Finsupp.single p₁ 1 +
          f pₑ • Finsupp.single pₑ 1 := by
        ext c; rcases hp_exh c with rfl | rfl | rfl <;>
          simp [hp01, hp01.symm, hp0e, hp0e.symm, hp1e, hp1e.symm]
      have hsum0 : f p₀ + f p₁ + f pₑ = 0 := by
        have haug : aug f = 0 := hf
        conv_lhs at haug => rw [hf_eq]
        simpa [aug] using haug
      have hfe : f pₑ = -f p₀ - f p₁ := by linear_combination hsum0
      refine ⟨(-f p₀) • Finsupp.single σ₀ 1 + (-f p₁) • Finsupp.single σ₁ 1, ?_⟩
      rw [map_add, map_smul, map_smul, hd₀, hd₁]
      ext c; rcases hp_exh c with rfl | rfl | rfl <;>
        simp [hp01, hp01.symm, hp0e, hp0e.symm, hp1e, hp1e.symm, hfe, sub_eq_add_neg]
  have hsurj : Function.Surjective aug := fun r ↦ ⟨Finsupp.single p₀ r, by simp [aug]⟩
  let C := posetRelChainComplex K Z Y
  have hsc_range : LinearMap.range (C.sc' 1 0 0).f.hom = LinearMap.range B := by
    change LinearMap.range (C.d 1 0).hom = LinearMap.range B; rw [posetRelChainComplex_d]; rfl
  let e_hom : (posetRelHomology K Z Y 0 : Type _) ≃ₗ[K]
      ((PosetRelSimplex Z Y 0 →₀ K) ⧸ LinearMap.range B) := by
    rw [posetRelHomology_def]
    exact (C.isoHomologyι₀ ≪≫ C.opcyclesIsoSc' 1 0 0 (by simp) (by simp) ≪≫
      (C.sc' 1 0 0).moduleCatOpcyclesIso).toLinearEquiv ≪≫ₗ
      Submodule.quotEquivOfEq _ _ hsc_range
  let e₀ : (conleyIndex K M 0 : Type _) ≃ₗ[K] K := by
    rw [conleyIndex_def]
    exact e_hom ≪≫ₗ Submodule.quotEquivOfEq _ _ hrange_ker ≪≫ₗ aug.quotKerEquivOfSurjective hsurj
  rw [conleyBetti_def, e₀.finrank_eq, CommSemiring.finrank_self]

private theorem quarter_le_diagBottleneckDist_of_unique {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {f : ι₁ → ℝ × ℝ} {g : ι₂ → ℝ × ℝ} (a : ι₁) (b : ι₂)
    (ha : f a = (1, 0)) (hb : g b = (3 / 4, 0)) (huniq : ∀ y, y = b) :
    1 / 4 ≤ diagBottleneckDist f g := by
  rw [le_diagBottleneckDist_iff]; intro m
  have hL := diagMatchingLeftCost_le_diagMatchingCost f g m a
  rcases hm : m a with _ | y
  · rw [diagMatchingLeftCost_of_eq_none f g _ hm, ha, dist_diagonalProj] at hL
    norm_num at hL; linarith
  · rw [diagMatchingLeftCost_of_eq_some f g _ hm, huniq y, ha, hb, Prod.dist_eq,
      Real.dist_eq, Real.dist_eq] at hL
    norm_num at hL; linarith

/-- **Joint non-vacuity and sharpness witness on `Fin 3`**: `finThreeWitnessW₀` and
`finThreeWitnessW₁` satisfy `‖W₀ - W₁‖ = 1 / 4 > 0`, have nonempty finite-bar Morse diagrams and
nonempty `(k = 0, β = 1)` Conley-enriched diagrams over every field `K`, and achieve exact
bottleneck distance `1 / 4 = ‖W₀ - W₁‖` on both diagrams. -/
theorem finThree_diagramStability_sharpness_witness (K : Type*) [Field K] :
    ‖finThreeWitnessW₀ - finThreeWitnessW₁‖ = 1 / 4 ∧
      0 < ‖finThreeWitnessW₀ - finThreeWitnessW₁‖ ∧
      Nonempty {M // IsFiniteMorseBar finThreeWitnessW₀ M} ∧
      Nonempty {M // IsFiniteMorseBar finThreeWitnessW₁ M} ∧
      Nonempty (ConleyFiniteMorseBar K finThreeWitnessW₀ 0 1) ∧
      Nonempty (ConleyFiniteMorseBar K finThreeWitnessW₁ 0 1) ∧
      diagBottleneckDist (morsePersistenceDiagram finThreeWitnessW₀)
        (morsePersistenceDiagram finThreeWitnessW₁) =
          ‖finThreeWitnessW₀ - finThreeWitnessW₁‖ ∧
      diagBottleneckDist (conleyEnrichedFiberDiagram K finThreeWitnessW₀ 0 1)
        (conleyEnrichedFiberDiagram K finThreeWitnessW₁ 0 1) =
          ‖finThreeWitnessW₀ - finThreeWitnessW₁‖ := by
  have hnorm : ‖finThreeWitnessW₀ - finThreeWitnessW₁‖ = 1 / 4 := by
    apply le_antisymm
    · rw [matrix_sub_norm_le_iff]; refine ⟨by norm_num, fun i j ↦ ?_⟩
      fin_cases i <;> fin_cases j <;>
        norm_num [finThreeWitnessW₀, finThreeWitnessW₁, finThreeWitnessMatrix]
    · have h01 := abs_sub_apply_le_of_matrix_sub_norm_le
        (le_rfl : ‖finThreeWitnessW₀ - finThreeWitnessW₁‖ ≤ _) 0 1
      norm_num [finThreeWitnessW₀, finThreeWitnessW₁, finThreeWitnessMatrix] at h01; exact h01
  have h01 : (0 : ℝ) < 1 := by norm_num
  have h034 : (0 : ℝ) < 3 / 4 := by norm_num
  have hbar₀ := (isFiniteMorseBar_finThreeWitness_iff h01 finThreeEdgeBar).mpr rfl
  have hbar₁ := (isFiniteMorseBar_finThreeWitness_iff h034 finThreeEdgeBar).mpr rfl
  have hbetti := conleyBetti_finThreeEdgeBar_zero K
  let x₀ : {M // IsFiniteMorseBar finThreeWitnessW₀ M} := ⟨finThreeEdgeBar, hbar₀⟩
  let x₁ : {M // IsFiniteMorseBar finThreeWitnessW₁ M} := ⟨finThreeEdgeBar, hbar₁⟩
  let cx₀ : ConleyFiniteMorseBar K finThreeWitnessW₀ 0 1 := ⟨finThreeEdgeBar, hbar₀, hbetti⟩
  let cx₁ : ConleyFiniteMorseBar K finThreeWitnessW₁ 0 1 := ⟨finThreeEdgeBar, hbar₁, hbetti⟩
  have hpt₀ : morsePersistenceDiagram finThreeWitnessW₀ x₀ = (1, 0) := by
    rw [morsePersistenceDiagram_apply]
    change (sSup (morseActiveSet (finThreeWitnessMatrix 1) finThreeEdgeBar),
      sInf (morseActiveSet (finThreeWitnessMatrix 1) finThreeEdgeBar)) = (1, 0)
    rw [morseActiveSet_finThreeEdgeBar h01, csSup_Ico h01, csInf_Ico h01]
  have hpt₁ : morsePersistenceDiagram finThreeWitnessW₁ x₁ = (3 / 4, 0) := by
    rw [morsePersistenceDiagram_apply]
    change (sSup (morseActiveSet (finThreeWitnessMatrix (3 / 4)) finThreeEdgeBar),
      sInf (morseActiveSet (finThreeWitnessMatrix (3 / 4)) finThreeEdgeBar)) = (3 / 4, 0)
    rw [morseActiveSet_finThreeEdgeBar h034, csSup_Ico h034, csInf_Ico h034]
  have hcpt₀ : conleyEnrichedFiberDiagram K finThreeWitnessW₀ 0 1 cx₀ = (1, 0) := by
    rw [conleyEnrichedFiberDiagram_apply, ← morsePersistenceDiagram_apply (x := x₀)]; exact hpt₀
  have hcpt₁ : conleyEnrichedFiberDiagram K finThreeWitnessW₁ 0 1 cx₁ = (3 / 4, 0) := by
    rw [conleyEnrichedFiberDiagram_apply, ← morsePersistenceDiagram_apply (x := x₁)]; exact hpt₁
  have hlow₁ := quarter_le_diagBottleneckDist_of_unique x₀ x₁ hpt₀ hpt₁ fun y ↦
    Subtype.ext ((isFiniteMorseBar_finThreeWitness_iff h034 y.1).mp y.2)
  have hlow₂ := quarter_le_diagBottleneckDist_of_unique cx₀ cx₁ hcpt₀ hcpt₁ fun y ↦
    Subtype.ext ((isFiniteMorseBar_finThreeWitness_iff h034 y.1).mp y.2.1)
  refine ⟨hnorm, by linarith, ⟨x₀⟩, ⟨x₁⟩, ⟨cx₀⟩, ⟨cx₁⟩, ?_, ?_⟩
  · rw [hnorm]; exact le_antisymm (diagBottleneckDist_morsePersistenceDiagram_le hnorm.le) hlow₁
  · rw [hnorm]
    exact le_antisymm (diagBottleneckDist_conleyEnrichedFiberDiagram_le K hnorm.le 0 1) hlow₂

end FinThreeSharpnessWitness

end Papers.arxiv_2603_00677
