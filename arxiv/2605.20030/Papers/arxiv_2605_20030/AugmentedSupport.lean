module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Salil Parth Tripathi, Bertrand Chapron,
Fabrice Collard, Nicolas Courty, and Ronan Fablet, "Take It or Leave It: Intent-Controlled
Partial Optimal Transport", arXiv:2605.20030 (v1), https://arxiv.org/abs/2605.20030.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2605_20030.SlackAndSubcoupling

/-!
# Augmented-Support Balanced Kantorovich Equivalence (Proposition 6)

This module formalizes Section 3.3 (Proposition 6) and
Appendix C.3 (`\label{app:equivalence}`, "Dummy-point / slack equivalence") of `arXiv:2605.20030v1`,
proving the exact feasibility bijection, objective preservation, optimality equivalence, and
optimal-value equality between the IC-POT slack formulation `\eqref{eq:apot-slack}` and balanced
Kantorovich optimal transport on the canonical polytope `Matrix.transportPolytope μ̄ ν̄` over
supports augmented with one dummy source point and one dummy target point.

## Main declarations

- **Augmented Marginals, Cost Matrix, and Plan Maps**:
  - `Papers.arxiv_2605_20030.augmentedSourceMarginal`,
    `Papers.arxiv_2605_20030.augmentedTargetMarginal`,
    `Papers.arxiv_2605_20030.augmentedCostMatrix`,
    `Papers.arxiv_2605_20030.ofAugmentedPlan`,
    `Papers.arxiv_2605_20030.toAugmentedPlan`.
- **Proposition 6: Augmented-Support Equivalence** (`\label{prop:augmented-support}`, Appendix C.3):
  - `Papers.arxiv_2605_20030.mem_transportPolytope_toAugmentedPlan_iff`,
    `Papers.arxiv_2605_20030.isICPOTSlackFeasible_ofAugmentedPlan`,
    `Papers.arxiv_2605_20030.apply_none_none_of_mem_transportPolytope_augmented`,
    `Papers.arxiv_2605_20030.kantorovichObj_augmentedCostMatrix_eq_icpotSlackObj_ofAugmentedPlan`,
    `Papers.arxiv_2605_20030.kantorovichObj_augmentedCostMatrix_toAugmentedPlan`,
    `Papers.arxiv_2605_20030.isBalancedKantorovichOptimal_augmented_iff`,
    `Papers.arxiv_2605_20030.isBalancedKantorovichOptimal_toAugmentedPlan_iff`,
    `Papers.arxiv_2605_20030.balancedKantorovichOptValue_augmented_eq_icpotSlackOptValue`.

## Source correspondence

- `main.tex` (`arXiv:2605.20030v1`):
  - Section 3.3 (lines 198–215), Proposition 6, and
    Appendix C.3 (`\label{app:equivalence}`, lines 603–782).

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2605_20030

section AugmentedSourceMarginal

variable {ι κ : Type*} [Fintype κ]

/-- The augmented source marginal `μ̄ : Option ι → ℝ`, taking value `μ i` on original support points
`some i` and total target mass `∑ j, ν j` (equal to `‖ν‖₁` for `ν ≥ 0`) on the dummy source point
`none`. -/
def augmentedSourceMarginal (μ : ι → ℝ) (ν : κ → ℝ) : Option ι → ℝ
  | some i => μ i
  | none => ∑ j, ν j

theorem augmentedSourceMarginal_def (μ : ι → ℝ) (ν : κ → ℝ) (x : Option ι) :
    augmentedSourceMarginal μ ν x =
      match x with
      | some i => μ i
      | none => ∑ j, ν j := by rfl

@[simp, grind =]
theorem augmentedSourceMarginal_some (μ : ι → ℝ) (ν : κ → ℝ) (i : ι) :
    augmentedSourceMarginal μ ν (some i) = μ i := by rfl

@[simp, grind =]
theorem augmentedSourceMarginal_none (μ : ι → ℝ) (ν : κ → ℝ) :
    augmentedSourceMarginal μ ν none = ∑ j, ν j := by rfl

/-- The total mass of the augmented source marginal is `(∑ i, μ i) + (∑ j, ν j)`. -/
theorem sum_augmentedSourceMarginal [Fintype ι] (μ : ι → ℝ) (ν : κ → ℝ) :
    (∑ x : Option ι, augmentedSourceMarginal μ ν x) = (∑ i, μ i) + (∑ j, ν j) := by
  rw [Fintype.sum_option, augmentedSourceMarginal_none]
  simp only [augmentedSourceMarginal_some]
  ring

end AugmentedSourceMarginal

section AugmentedTargetMarginal

variable {ι κ : Type*} [Fintype ι]

/-- The augmented target marginal `ν̄ : Option κ → ℝ`, taking value `ν j` on original support points
`some j` and total source mass `∑ i, μ i` (equal to `‖μ‖₁` for `μ ≥ 0`) on the dummy target point
`none`. -/
def augmentedTargetMarginal (μ : ι → ℝ) (ν : κ → ℝ) : Option κ → ℝ
  | some j => ν j
  | none => ∑ i, μ i

theorem augmentedTargetMarginal_def (μ : ι → ℝ) (ν : κ → ℝ) (y : Option κ) :
    augmentedTargetMarginal μ ν y =
      match y with
      | some j => ν j
      | none => ∑ i, μ i := by rfl

@[simp, grind =]
theorem augmentedTargetMarginal_some (μ : ι → ℝ) (ν : κ → ℝ) (j : κ) :
    augmentedTargetMarginal μ ν (some j) = ν j := by rfl

@[simp, grind =]
theorem augmentedTargetMarginal_none (μ : ι → ℝ) (ν : κ → ℝ) :
    augmentedTargetMarginal μ ν none = ∑ i, μ i := by rfl

/-- The total mass of the augmented target marginal is `(∑ j, ν j) + (∑ i, μ i)`. -/
theorem sum_augmentedTargetMarginal [Fintype κ] (μ : ι → ℝ) (ν : κ → ℝ) :
    (∑ y : Option κ, augmentedTargetMarginal μ ν y) = (∑ j, ν j) + (∑ i, μ i) := by
  rw [Fintype.sum_option, augmentedTargetMarginal_none]
  simp only [augmentedTargetMarginal_some]
  ring

end AugmentedTargetMarginal

section AugmentedMatrixDefs

variable {ι κ : Type*}

/-- The block augmented cost matrix `C̄ : Matrix (Option ι) (Option κ) ℝ` with `C` on original pairs
`(some i, some j)`, source unmatched cost `c_s i` on `(some i, none)`, target unmatched cost
`c_t j` on `(none, some j)`, and `0` on the dummy-dummy entry `(none, none)`. -/
def augmentedCostMatrix (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ) :
    Matrix (Option ι) (Option κ) ℝ :=
  Matrix.of fun x y ↦
    match x, y with
    | some i, some j => C i j
    | some i, none => c_s i
    | none, some j => c_t j
    | none, none => 0

theorem augmentedCostMatrix_def (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ) :
    augmentedCostMatrix C c_s c_t =
      Matrix.of fun x y ↦
        match x, y with
        | some i, some j => C i j
        | some i, none => c_s i
        | none, some j => c_t j
        | none, none => 0 := by rfl

@[simp, grind =]
theorem augmentedCostMatrix_some_some (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ)
    (i : ι) (j : κ) :
    augmentedCostMatrix C c_s c_t (some i) (some j) = C i j := by rfl

@[simp, grind =]
theorem augmentedCostMatrix_some_none (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ) (i : ι) :
    augmentedCostMatrix C c_s c_t (some i) none = c_s i := by rfl

@[simp, grind =]
theorem augmentedCostMatrix_none_some (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ) (j : κ) :
    augmentedCostMatrix C c_s c_t none (some j) = c_t j := by rfl

@[simp, grind =]
theorem augmentedCostMatrix_none_none (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ) :
    augmentedCostMatrix C c_s c_t none none = 0 := by rfl

/-- Extracts the original transport plan `P` and unmatched slack vectors `(u, v)` from an augmented
plan `Pbar : Matrix (Option ι) (Option κ) ℝ`. -/
def ofAugmentedPlan (Pbar : Matrix (Option ι) (Option κ) ℝ) :
    Matrix ι κ ℝ × (ι → ℝ) × (κ → ℝ) :=
  (Matrix.of (fun i j ↦ Pbar (some i) (some j)),
    (fun i ↦ Pbar (some i) none),
    (fun j ↦ Pbar none (some j)))

theorem ofAugmentedPlan_def (Pbar : Matrix (Option ι) (Option κ) ℝ) :
    ofAugmentedPlan Pbar =
      (Matrix.of (fun i j ↦ Pbar (some i) (some j)),
        (fun i ↦ Pbar (some i) none),
        (fun j ↦ Pbar none (some j))) := by rfl

@[simp, grind =]
theorem ofAugmentedPlan_fst_apply (Pbar : Matrix (Option ι) (Option κ) ℝ) (i : ι) (j : κ) :
    (ofAugmentedPlan Pbar).1 i j = Pbar (some i) (some j) := by rfl

@[simp, grind =]
theorem ofAugmentedPlan_snd_fst_apply (Pbar : Matrix (Option ι) (Option κ) ℝ) (i : ι) :
    (ofAugmentedPlan Pbar).2.1 i = Pbar (some i) none := by rfl

@[simp, grind =]
theorem ofAugmentedPlan_snd_snd_apply (Pbar : Matrix (Option ι) (Option κ) ℝ) (j : κ) :
    (ofAugmentedPlan Pbar).2.2 j = Pbar none (some j) := by rfl

end AugmentedMatrixDefs

section AugmentedEquivalence

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Lifts a triplet `(P, u, v)` on the original supports to the augmented transport plan
`P̄ : Matrix (Option ι) (Option κ) ℝ` with `P` on `(some i, some j)`, `u i` on `(some i, none)`,
`v j` on `(none, some j)`, and total transported mass `e = ∑ i, ∑ j, P i j` on `(none, none)`. -/
def toAugmentedPlan (P : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    Matrix (Option ι) (Option κ) ℝ :=
  Matrix.of fun x y ↦
    match x, y with
    | some i, some j => P i j
    | some i, none => u i
    | none, some j => v j
    | none, none => ∑ i, ∑ j, P i j

theorem toAugmentedPlan_def (P : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    toAugmentedPlan P u v =
      Matrix.of fun x y ↦
        match x, y with
        | some i, some j => P i j
        | some i, none => u i
        | none, some j => v j
        | none, none => ∑ i, ∑ j, P i j := by rfl

@[simp, grind =]
theorem toAugmentedPlan_some_some (P : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) (i : ι) (j : κ) :
    toAugmentedPlan P u v (some i) (some j) = P i j := by rfl

@[simp, grind =]
theorem toAugmentedPlan_some_none (P : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) (i : ι) :
    toAugmentedPlan P u v (some i) none = u i := by rfl

@[simp, grind =]
theorem toAugmentedPlan_none_some (P : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) (j : κ) :
    toAugmentedPlan P u v none (some j) = v j := by rfl

@[simp, grind =]
theorem toAugmentedPlan_none_none (P : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    toAugmentedPlan P u v none none = ∑ i, ∑ j, P i j := by rfl

@[simp, grind =]
theorem ofAugmentedPlan_toAugmentedPlan (P : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    ofAugmentedPlan (toAugmentedPlan P u v) = (P, u, v) := by rfl

/-- **Proposition 6 (Feasibility Lifting, Appendix C.3)**: the
lifted plan `toAugmentedPlan P u v` lies in the canonical balanced transport polytope
`Matrix.transportPolytope (augmentedSourceMarginal μ ν) (augmentedTargetMarginal μ ν)` if and only
if `(P, u, v)` is slack-feasible for `μ` and `ν`. -/
theorem mem_transportPolytope_toAugmentedPlan_iff (μ : ι → ℝ) (ν : κ → ℝ)
    (P : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    toAugmentedPlan P u v ∈
        Matrix.transportPolytope (augmentedSourceMarginal μ ν) (augmentedTargetMarginal μ ν) ↔
      IsICPOTSlackFeasible μ ν P u v := by
  rw [Matrix.mem_transportPolytope, isICPOTSlackFeasible_iff]
  constructor
  · rintro ⟨hnonneg, hmarg⟩
    obtain ⟨hrow, hcol⟩ := (Matrix.hasMarginals_def _ _ _).mp hmarg
    refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun i j ↦ hnonneg (some i) (some j),
      fun i ↦ hnonneg (some i) none, fun j ↦ hnonneg none (some j)⟩
    · have hi := hrow (some i)
      rw [Fintype.sum_option] at hi
      simp only [toAugmentedPlan_some_none, toAugmentedPlan_some_some,
        augmentedSourceMarginal_some] at hi
      linarith
    · have hj := hcol (some j)
      rw [Fintype.sum_option] at hj
      simp only [toAugmentedPlan_none_some, toAugmentedPlan_some_some,
        augmentedTargetMarginal_some] at hj
      linarith
  · rintro ⟨hrow, hcol, hP0, hu0, hv0⟩
    refine ⟨?_, (Matrix.hasMarginals_def _ _ _).mpr ⟨?_, ?_⟩⟩
    · rintro (_ | i) (_ | j)
      · exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hP0 i j
      · exact hv0 j
      · exact hu0 i
      · exact hP0 i j
    · rintro (_ | i)
      · rw [Fintype.sum_option]
        simp only [toAugmentedPlan_none_none, toAugmentedPlan_none_some,
          augmentedSourceMarginal_none]
        have hsum_col : (∑ j, ((∑ i, P i j) + v j)) = ∑ j, ν j :=
          Finset.sum_congr rfl fun j _ ↦ hcol j
        rw [Finset.sum_add_distrib, Finset.sum_comm] at hsum_col
        linarith
      · rw [Fintype.sum_option]
        simp only [toAugmentedPlan_some_none, toAugmentedPlan_some_some,
          augmentedSourceMarginal_some]
        linarith [hrow i]
    · rintro (_ | j)
      · rw [Fintype.sum_option]
        simp only [toAugmentedPlan_none_none, toAugmentedPlan_some_none,
          augmentedTargetMarginal_none]
        have hsum_row : (∑ i, ((∑ j, P i j) + u i)) = ∑ i, μ i :=
          Finset.sum_congr rfl fun i _ ↦ hrow i
        rw [Finset.sum_add_distrib] at hsum_row
        linarith
      · rw [Fintype.sum_option]
        simp only [toAugmentedPlan_none_some, toAugmentedPlan_some_some,
          augmentedTargetMarginal_some]
        linarith [hcol j]

/-- Extracting the original blocks `ofAugmentedPlan Pbar` from any balanced coupling
`Pbar ∈ Matrix.transportPolytope (augmentedSourceMarginal μ ν) (augmentedTargetMarginal μ ν)` yields
a slack-feasible triplet for `μ` and `ν` (Appendix C.3, lines 733–773). -/
theorem isICPOTSlackFeasible_ofAugmentedPlan {μ : ι → ℝ} {ν : κ → ℝ}
    {Pbar : Matrix (Option ι) (Option κ) ℝ}
    (h : Pbar ∈ Matrix.transportPolytope (augmentedSourceMarginal μ ν)
      (augmentedTargetMarginal μ ν)) :
    IsICPOTSlackFeasible μ ν (ofAugmentedPlan Pbar).1 (ofAugmentedPlan Pbar).2.1
      (ofAugmentedPlan Pbar).2.2 := by
  rw [Matrix.mem_transportPolytope] at h
  obtain ⟨hnonneg, hmarg⟩ := h
  obtain ⟨hrow, hcol⟩ := (Matrix.hasMarginals_def _ _ _).mp hmarg
  rw [isICPOTSlackFeasible_iff]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun i j ↦ hnonneg (some i) (some j),
    fun i ↦ hnonneg (some i) none, fun j ↦ hnonneg none (some j)⟩
  · have hi := hrow (some i)
    rw [Fintype.sum_option] at hi
    simp only [ofAugmentedPlan_fst_apply, ofAugmentedPlan_snd_fst_apply,
      augmentedSourceMarginal_some] at hi ⊢
    linarith
  · have hj := hcol (some j)
    rw [Fintype.sum_option] at hj
    simp only [ofAugmentedPlan_fst_apply, ofAugmentedPlan_snd_snd_apply,
      augmentedTargetMarginal_some] at hj ⊢
    linarith

/-- Any balanced coupling `Pbar` on the augmented support automatically has dummy-dummy entry
`Pbar none none = ∑ i, ∑ j, Pbar (some i) (some j)` and is reconstructed by `toAugmentedPlan` from
`ofAugmentedPlan Pbar`. -/
theorem apply_none_none_of_mem_transportPolytope_augmented {μ : ι → ℝ} {ν : κ → ℝ}
    {Pbar : Matrix (Option ι) (Option κ) ℝ}
    (h : Pbar ∈ Matrix.transportPolytope (augmentedSourceMarginal μ ν)
      (augmentedTargetMarginal μ ν)) :
    Pbar none none = (∑ i, ∑ j, Pbar (some i) (some j)) ∧
      toAugmentedPlan (ofAugmentedPlan Pbar).1 (ofAugmentedPlan Pbar).2.1
        (ofAugmentedPlan Pbar).2.2 = Pbar := by
  rw [Matrix.mem_transportPolytope] at h
  obtain ⟨hrow, hcol⟩ := (Matrix.hasMarginals_def _ _ _).mp h.2
  have hnone : Pbar none none = ∑ i, ∑ j, Pbar (some i) (some j) := by
    have hrow_none := hrow none
    rw [Fintype.sum_option, augmentedSourceMarginal_none] at hrow_none
    have hcols : (∑ j, ν j) = (∑ j, Pbar none (some j)) + ∑ j, ∑ i, Pbar (some i) (some j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj := hcol (some j)
      rw [Fintype.sum_option, augmentedTargetMarginal_some] at hj
      exact hj.symm
    rw [Finset.sum_comm] at hcols
    linarith
  refine ⟨hnone, ?_⟩
  ext (_ | i) (_ | j)
  · simpa [toAugmentedPlan_none_none, ofAugmentedPlan_fst_apply] using hnone.symm
  · rfl
  · rfl
  · rfl

/-- The balanced Kantorovich objective of `augmentedCostMatrix C c_s c_t` against any augmented
plan `Pbar` equals the IC-POT slack objective of `ofAugmentedPlan Pbar`. -/
theorem kantorovichObj_augmentedCostMatrix_eq_icpotSlackObj_ofAugmentedPlan
    (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ)
    (Pbar : Matrix (Option ι) (Option κ) ℝ) :
    kantorovichObj (augmentedCostMatrix C c_s c_t) Pbar =
      icpotSlackObj C c_s c_t (ofAugmentedPlan Pbar).1 (ofAugmentedPlan Pbar).2.1
        (ofAugmentedPlan Pbar).2.2 := by
  rw [kantorovichObj_def, Fintype.sum_option, Fintype.sum_option]
  simp only [augmentedCostMatrix_none_none, zero_mul, zero_add,
    augmentedCostMatrix_none_some, Fintype.sum_option, augmentedCostMatrix_some_none,
    augmentedCostMatrix_some_some, Finset.sum_add_distrib, icpotSlackObj_def,
    ofAugmentedPlan_fst_apply, ofAugmentedPlan_snd_fst_apply, ofAugmentedPlan_snd_snd_apply]
  ring

/-- The balanced Kantorovich objective of `augmentedCostMatrix C c_s c_t` against
`toAugmentedPlan P u v` equals `icpotSlackObj C c_s c_t P u v`. -/
theorem kantorovichObj_augmentedCostMatrix_toAugmentedPlan
    (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ)
    (P : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    kantorovichObj (augmentedCostMatrix C c_s c_t) (toAugmentedPlan P u v) =
      icpotSlackObj C c_s c_t P u v := by
  rw [kantorovichObj_augmentedCostMatrix_eq_icpotSlackObj_ofAugmentedPlan,
    ofAugmentedPlan_toAugmentedPlan]

/-- **Proposition 6 (Optimality Equivalence)**: an augmented plan
`Pbar` is optimal for the balanced Kantorovich problem on the augmented support if and only if
`Pbar ∈ Matrix.transportPolytope (augmentedSourceMarginal μ ν) (augmentedTargetMarginal μ ν)` and
`ofAugmentedPlan Pbar` is optimal for the IC-POT slack problem. -/
theorem isBalancedKantorovichOptimal_augmented_iff (C : Matrix ι κ ℝ) (c_s : ι → ℝ)
    (c_t : κ → ℝ) (μ : ι → ℝ) (ν : κ → ℝ) (Pbar : Matrix (Option ι) (Option κ) ℝ) :
    IsBalancedKantorovichOptimal (augmentedCostMatrix C c_s c_t)
      (augmentedSourceMarginal μ ν) (augmentedTargetMarginal μ ν) Pbar ↔
      Pbar ∈ Matrix.transportPolytope (augmentedSourceMarginal μ ν) (augmentedTargetMarginal μ ν) ∧
        IsICPOTSlackOptimal C c_s c_t μ ν (ofAugmentedPlan Pbar).1
          (ofAugmentedPlan Pbar).2.1 (ofAugmentedPlan Pbar).2.2 := by
  rw [isBalancedKantorovichOptimal_iff, isICPOTSlackOptimal_iff]
  constructor
  · rintro ⟨hbal, hmin⟩
    refine ⟨hbal, isICPOTSlackFeasible_ofAugmentedPlan hbal, fun P' u' v' hfeas' ↦ ?_⟩
    have hbal' :
        toAugmentedPlan P' u' v' ∈
          Matrix.transportPolytope (augmentedSourceMarginal μ ν) (augmentedTargetMarginal μ ν) :=
      (mem_transportPolytope_toAugmentedPlan_iff μ ν P' u' v').mpr hfeas'
    have hle := hmin (toAugmentedPlan P' u' v') hbal'
    rwa [kantorovichObj_augmentedCostMatrix_eq_icpotSlackObj_ofAugmentedPlan,
      kantorovichObj_augmentedCostMatrix_toAugmentedPlan] at hle
  · rintro ⟨hbal, _, hmin⟩
    refine ⟨hbal, fun Pbar' hbal' ↦ ?_⟩
    rw [kantorovichObj_augmentedCostMatrix_eq_icpotSlackObj_ofAugmentedPlan C c_s c_t Pbar,
      kantorovichObj_augmentedCostMatrix_eq_icpotSlackObj_ofAugmentedPlan C c_s c_t Pbar']
    exact hmin _ _ _ (isICPOTSlackFeasible_ofAugmentedPlan hbal')

/-- The lifted plan `toAugmentedPlan P u v` is optimal for the balanced Kantorovich problem on the
augmented support if and only if `(P, u, v)` is optimal for the IC-POT slack problem. -/
theorem isBalancedKantorovichOptimal_toAugmentedPlan_iff (C : Matrix ι κ ℝ) (c_s : ι → ℝ)
    (c_t : κ → ℝ) (μ : ι → ℝ) (ν : κ → ℝ) (P : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    IsBalancedKantorovichOptimal (augmentedCostMatrix C c_s c_t)
      (augmentedSourceMarginal μ ν) (augmentedTargetMarginal μ ν) (toAugmentedPlan P u v) ↔
      IsICPOTSlackOptimal C c_s c_t μ ν P u v := by
  rw [isBalancedKantorovichOptimal_augmented_iff, ofAugmentedPlan_toAugmentedPlan,
    mem_transportPolytope_toAugmentedPlan_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨((isICPOTSlackOptimal_iff _ _ _ _ _ _ _ _).mp h).1, h⟩⟩

/-- **Proposition 6 (Optimal Value Equality)**: for nonnegative
marginals `μ` and `ν`, the optimal value of the balanced Kantorovich problem on the augmented
support equals the optimal value of the IC-POT slack formulation. -/
theorem balancedKantorovichOptValue_augmented_eq_icpotSlackOptValue
    (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ) {μ : ι → ℝ} {ν : κ → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ j, 0 ≤ ν j) :
    balancedKantorovichOptValue (augmentedCostMatrix C c_s c_t)
      (augmentedSourceMarginal μ ν) (augmentedTargetMarginal μ ν) =
      icpotSlackOptValue C c_s c_t μ ν := by
  obtain ⟨P, u, v, hopt⟩ := exists_isICPOTSlackOptimal C c_s c_t hμ hν
  have hbal :
      IsBalancedKantorovichOptimal (augmentedCostMatrix C c_s c_t)
        (augmentedSourceMarginal μ ν) (augmentedTargetMarginal μ ν) (toAugmentedPlan P u v) :=
    (isBalancedKantorovichOptimal_toAugmentedPlan_iff C c_s c_t μ ν P u v).mpr hopt
  rw [← hbal.kantorovichObj_eq_optValue, ← hopt.icpotSlackObj_eq_optValue,
    kantorovichObj_augmentedCostMatrix_toAugmentedPlan]

end AugmentedEquivalence

end Papers.arxiv_2605_20030
