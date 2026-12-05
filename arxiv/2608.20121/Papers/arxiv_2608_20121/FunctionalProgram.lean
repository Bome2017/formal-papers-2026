module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renato Loureiro, Torbjørn Cunis,
   "Worst-Case Probability Bounds for Finite-Horizon Safety under Moment Uncertainty",
   arXiv:2608.20121, https://arxiv.org/abs/2608.20121. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_20121.MeasureProgram

import Mathlib.MeasureTheory.Measure.Real
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Functional Program and Weak Duality

This module formalizes (in Lean with standard axioms) the functional dual linear program and weak
duality for the infinite-dimensional measure program of
`sn-article.tex`:
- the functional barrier-certificate program in both global `C^1`
  (`IsFunctionalProgramFeasible`) and open
  neighborhood (`IsFunctionalProgramFeasibleOn`) formulations, together with their exact equivalence
  `functionalProgramFeasible_iff_on` under smooth compact cutoffs;
- weak duality (`measureProgram_le_functionalProgram`, `measureProgramOpt_le_functionalProgramOpt`,
  and unconditionally `measureProgramOptEReal_le_functionalProgramOptEReal`).

## Main declarations

- `Papers.arxiv_2608_20121.IsFunctionalProgramFeasible`,
  `Papers.arxiv_2608_20121.IsFunctionalProgramFeasibleOn`,
  `Papers.arxiv_2608_20121.functionalProgramFeasible_iff_on`,
  `Papers.arxiv_2608_20121.functionalObj`,
  `Papers.arxiv_2608_20121.functionalProgramSet`,
  `Papers.arxiv_2608_20121.functionalProgramOpt`,
  `Papers.arxiv_2608_20121.functionalProgramOptEReal`: the dual functional program and its
  optimal values.
- `Papers.arxiv_2608_20121.measureProgram_le_functionalProgram`,
  `Papers.arxiv_2608_20121.measureProgramOpt_le_functionalProgramOpt`,
  `Papers.arxiv_2608_20121.measureProgramOptEReal_le_functionalProgramOptEReal`: weak duality.

## Source correspondence

- `sn-article.tex`: `\label{sec:functional_program}`, `\label{sec:appendix_A}`.

## Formalization Notes

None in this module.
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_20121

noncomputable section

/-! ### 1. Functional Program -/

/-- Global `C^1` feasibility predicate for the dual functional program. -/
def IsFunctionalProgramFeasible {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ)) (ω : ℝ × StateSpace n → ℝ)
    (γ : (Fin n →₀ ℕ) → ℝ) (ν : ℝ) : Prop :=
  ContDiff ℝ 1 ω ∧ (∀ z ∈ Icc 0 T ×ˢ K, 1 ≤ ω z) ∧ (∀ z ∈ Icc 0 T ×ˢ X, 0 ≤ ω z) ∧
    (∀ z ∈ Icc 0 T ×ˢ X, lieDeriv f ω z.1 z.2 ≤ 0) ∧
    (∀ x ∈ X₀, 0 ≤ -ω (0, x) - ν - ∑ α ∈ A, γ α * spaceMonomial α x)

/-- Defining equality for `IsFunctionalProgramFeasible`. -/
theorem isFunctionalProgramFeasible_def {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ)) (ω : ℝ × StateSpace n → ℝ)
    (γ : (Fin n →₀ ℕ) → ℝ) (ν : ℝ) :
    IsFunctionalProgramFeasible T X X₀ K f A ω γ ν =
      (ContDiff ℝ 1 ω ∧ (∀ z ∈ Icc 0 T ×ˢ K, 1 ≤ ω z) ∧ (∀ z ∈ Icc 0 T ×ˢ X, 0 ≤ ω z) ∧
        (∀ z ∈ Icc 0 T ×ˢ X, lieDeriv f ω z.1 z.2 ≤ 0) ∧
        (∀ x ∈ X₀, 0 ≤ -ω (0, x) - ν - ∑ α ∈ A, γ α * spaceMonomial α x)) := rfl

/-- Characterization of `IsFunctionalProgramFeasible`. -/
@[simp, grind =] theorem isFunctionalProgramFeasible_iff {n : ℕ} (T : ℝ)
    (X X₀ K : Set (StateSpace n)) (f : ℝ → StateSpace n → StateSpace n)
    (A : Finset (Fin n →₀ ℕ)) (ω : ℝ × StateSpace n → ℝ) (γ : (Fin n →₀ ℕ) → ℝ) (ν : ℝ) :
    IsFunctionalProgramFeasible T X X₀ K f A ω γ ν ↔
      ContDiff ℝ 1 ω ∧ (∀ z ∈ Icc 0 T ×ˢ K, 1 ≤ ω z) ∧ (∀ z ∈ Icc 0 T ×ˢ X, 0 ≤ ω z) ∧
        (∀ z ∈ Icc 0 T ×ˢ X, lieDeriv f ω z.1 z.2 ≤ 0) ∧
        (∀ x ∈ X₀, 0 ≤ -ω (0, x) - ν - ∑ α ∈ A, γ α * spaceMonomial α x) := Iff.rfl

/-- Local `C^1` feasibility on an open neighborhood of `[0, T] × X`. -/
def IsFunctionalProgramFeasibleOn {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ)) (ω : ℝ × StateSpace n → ℝ)
    (γ : (Fin n →₀ ℕ) → ℝ) (ν : ℝ) : Prop :=
  (∃ U : Set (ℝ × StateSpace n), IsOpen U ∧ Icc 0 T ×ˢ X ⊆ U ∧ ContDiffOn ℝ 1 ω U) ∧
    (∀ z ∈ Icc 0 T ×ˢ K, 1 ≤ ω z) ∧ (∀ z ∈ Icc 0 T ×ˢ X, 0 ≤ ω z) ∧
    (∀ z ∈ Icc 0 T ×ˢ X, lieDeriv f ω z.1 z.2 ≤ 0) ∧
    (∀ x ∈ X₀, 0 ≤ -ω (0, x) - ν - ∑ α ∈ A, γ α * spaceMonomial α x)

/-- Defining equality for `IsFunctionalProgramFeasibleOn`. -/
theorem isFunctionalProgramFeasibleOn_def {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ)) (ω : ℝ × StateSpace n → ℝ)
    (γ : (Fin n →₀ ℕ) → ℝ) (ν : ℝ) :
    IsFunctionalProgramFeasibleOn T X X₀ K f A ω γ ν =
      ((∃ U : Set (ℝ × StateSpace n), IsOpen U ∧ Icc 0 T ×ˢ X ⊆ U ∧ ContDiffOn ℝ 1 ω U) ∧
        (∀ z ∈ Icc 0 T ×ˢ K, 1 ≤ ω z) ∧ (∀ z ∈ Icc 0 T ×ˢ X, 0 ≤ ω z) ∧
        (∀ z ∈ Icc 0 T ×ˢ X, lieDeriv f ω z.1 z.2 ≤ 0) ∧
        (∀ x ∈ X₀, 0 ≤ -ω (0, x) - ν - ∑ α ∈ A, γ α * spaceMonomial α x)) := rfl

/-- Characterization of `IsFunctionalProgramFeasibleOn`. -/
@[simp, grind =] theorem isFunctionalProgramFeasibleOn_iff {n : ℕ} (T : ℝ)
    (X X₀ K : Set (StateSpace n)) (f : ℝ → StateSpace n → StateSpace n)
    (A : Finset (Fin n →₀ ℕ)) (ω : ℝ × StateSpace n → ℝ) (γ : (Fin n →₀ ℕ) → ℝ) (ν : ℝ) :
    IsFunctionalProgramFeasibleOn T X X₀ K f A ω γ ν ↔
      (∃ U : Set (ℝ × StateSpace n), IsOpen U ∧ Icc 0 T ×ˢ X ⊆ U ∧ ContDiffOn ℝ 1 ω U) ∧
        (∀ z ∈ Icc 0 T ×ˢ K, 1 ≤ ω z) ∧ (∀ z ∈ Icc 0 T ×ˢ X, 0 ≤ ω z) ∧
        (∀ z ∈ Icc 0 T ×ˢ X, lieDeriv f ω z.1 z.2 ≤ 0) ∧
        (∀ x ∈ X₀, 0 ≤ -ω (0, x) - ν - ∑ α ∈ A, γ α * spaceMonomial α x) := Iff.rfl

/-- Every globally `C^1` feasible triple `(ω, γ, ν)` is feasible on an open neighborhood. -/
theorem IsFunctionalProgramFeasible.toOn {n : ℕ} {T : ℝ} {X X₀ K : Set (StateSpace n)}
    {f : ℝ → StateSpace n → StateSpace n} {A : Finset (Fin n →₀ ℕ)}
    {ω : ℝ × StateSpace n → ℝ} {γ : (Fin n →₀ ℕ) → ℝ} {ν : ℝ}
    (h : IsFunctionalProgramFeasible T X X₀ K f A ω γ ν) :
    IsFunctionalProgramFeasibleOn T X X₀ K f A ω γ ν :=
  ⟨⟨Set.univ, isOpen_univ, subset_univ _, h.1.contDiffOn⟩, h.2⟩

/-- Any locally `C^1` feasible test function on an open neighborhood of compact `[0, T] × X`
extends via a smooth cutoff to a globally `C^1` feasible test function with the same `(γ, ν)`. -/
theorem IsFunctionalProgramFeasibleOn.exists_global {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X X₀ K : Set (StateSpace n)} (hX : IsCompact X) (hX₀X : X₀ ⊆ X) (hKX : K ⊆ X)
    {f : ℝ → StateSpace n → StateSpace n} {A : Finset (Fin n →₀ ℕ)}
    {ω : ℝ × StateSpace n → ℝ} {γ : (Fin n →₀ ℕ) → ℝ} {ν : ℝ}
    (h : IsFunctionalProgramFeasibleOn T X X₀ K f A ω γ ν) :
    ∃ ωtilde : ℝ × StateSpace n → ℝ, IsFunctionalProgramFeasible T X X₀ K f A ωtilde γ ν := by
  obtain ⟨⟨U, hU, hKU, hωU⟩, hK, hXge, hlie, hX₀⟩ := h
  obtain ⟨χ, hχ_smooth, _, hχ_one, _, hχ_ts⟩ :=
    (isCompact_Icc.prod hX).exists_contDiff_cutoff hU hKU
  let ωtilde : ℝ × StateSpace n → ℝ := fun z ↦ χ z * ω z
  have hωtilde_cd : ContDiff ℝ 1 ωtilde := by
    simpa [ωtilde, smul_eq_mul] using
      hωU.contDiff_smul_of_tsupport_subset hU (hχ_smooth.of_le (by simp)).contDiffOn hχ_ts
  have hnhds : ∀ z ∈ Icc 0 T ×ˢ X, ωtilde =ᶠ[𝓝 z] ω := fun z hz ↦ by
    filter_upwards [isOpen_interior.mem_nhds (hχ_one hz)] with y hy
    have hy1 : χ y = 1 := interior_subset hy; simp [ωtilde, hy1]
  exact ⟨ωtilde, hωtilde_cd,
    fun z hz ↦ (hnhds z ⟨hz.1, hKX hz.2⟩).eq_of_nhds ▸ hK z hz,
    fun z hz ↦ (hnhds z hz).eq_of_nhds ▸ hXge z hz,
    fun z hz ↦ lieDeriv_congr_nhds f (hnhds z hz) ▸ hlie z hz,
    fun x hx ↦ (hnhds (0, x) ⟨⟨le_rfl, hT⟩, hX₀X hx⟩).eq_of_nhds ▸ hX₀ x hx⟩

/-- Equivalence between global and open-neighborhood `C^1` feasibility for fixed `(γ, ν)`. -/
theorem functionalProgramFeasible_iff_on {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X X₀ K : Set (StateSpace n)} (hX : IsCompact X) (hX₀X : X₀ ⊆ X) (hKX : K ⊆ X)
    {f : ℝ → StateSpace n → StateSpace n} {A : Finset (Fin n →₀ ℕ)}
    {γ : (Fin n →₀ ℕ) → ℝ} {ν : ℝ} :
    (∃ ω, IsFunctionalProgramFeasible T X X₀ K f A ω γ ν) ↔
      (∃ ω, IsFunctionalProgramFeasibleOn T X X₀ K f A ω γ ν) :=
  ⟨fun ⟨ω, hω⟩ ↦ ⟨ω, hω.toOn⟩, fun ⟨_, hω⟩ ↦ hω.exists_global hT hX hX₀X hKX⟩

/-- Objective function `-ν - ∑ α ∈ A, γ α * b α` of the functional program. -/
def functionalObj {n : ℕ} (A : Finset (Fin n →₀ ℕ)) (b γ : (Fin n →₀ ℕ) → ℝ) (ν : ℝ) : ℝ :=
  -ν - ∑ α ∈ A, γ α * b α

/-- Defining equality for `functionalObj`. -/
theorem functionalObj_def {n : ℕ} (A : Finset (Fin n →₀ ℕ)) (b γ : (Fin n →₀ ℕ) → ℝ) (ν : ℝ) :
    functionalObj A b γ ν = -ν - ∑ α ∈ A, γ α * b α := rfl

/-- Evaluation formula for `functionalObj`. -/
@[simp, grind =] theorem functionalObj_apply {n : ℕ} (A : Finset (Fin n →₀ ℕ))
    (b γ : (Fin n →₀ ℕ) → ℝ) (ν : ℝ) : functionalObj A b γ ν = -ν - ∑ α ∈ A, γ α * b α := rfl

/-- The set of achievable objective values in the global functional program. -/
def functionalProgramSet {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    Set ℝ :=
  {c | ∃ ω γ ν, IsFunctionalProgramFeasible T X X₀ K f A ω γ ν ∧ c = functionalObj A b γ ν}

/-- Defining equality for `functionalProgramSet`. -/
theorem functionalProgramSet_def {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    functionalProgramSet T X X₀ K f A b = {c | ∃ ω γ ν,
      IsFunctionalProgramFeasible T X X₀ K f A ω γ ν ∧ c = functionalObj A b γ ν} := rfl

/-- Membership characterization for `functionalProgramSet`. -/
@[simp, grind =] theorem mem_functionalProgramSet_iff {n : ℕ} {T : ℝ} {X X₀ K : Set (StateSpace n)}
    {f : ℝ → StateSpace n → StateSpace n} {A : Finset (Fin n →₀ ℕ)}
    {b : (Fin n →₀ ℕ) → ℝ} {c : ℝ} :
    c ∈ functionalProgramSet T X X₀ K f A b ↔ ∃ ω γ ν,
      IsFunctionalProgramFeasible T X X₀ K f A ω γ ν ∧ c = functionalObj A b γ ν := Iff.rfl

/-- The set of achievable objective values in the open-neighborhood functional program. -/
def functionalProgramOnSet {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    Set ℝ :=
  {c | ∃ ω γ ν, IsFunctionalProgramFeasibleOn T X X₀ K f A ω γ ν ∧ c = functionalObj A b γ ν}

/-- Defining equality for `functionalProgramOnSet`. -/
theorem functionalProgramOnSet_def {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    functionalProgramOnSet T X X₀ K f A b = {c | ∃ ω γ ν,
      IsFunctionalProgramFeasibleOn T X X₀ K f A ω γ ν ∧ c = functionalObj A b γ ν} := rfl

/-- Membership characterization for `functionalProgramOnSet`. -/
@[simp, grind =] theorem mem_functionalProgramOnSet_iff {n : ℕ} {T : ℝ}
    {X X₀ K : Set (StateSpace n)} {f : ℝ → StateSpace n → StateSpace n}
    {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ} {c : ℝ} :
    c ∈ functionalProgramOnSet T X X₀ K f A b ↔ ∃ ω γ ν,
      IsFunctionalProgramFeasibleOn T X X₀ K f A ω γ ν ∧ c = functionalObj A b γ ν := Iff.rfl

/-- Equivalence of `functionalProgramSet` and `functionalProgramOnSet` on compact domains. -/
theorem functionalProgramSet_eq_onSet {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X X₀ K : Set (StateSpace n)} (hX : IsCompact X) (hX₀X : X₀ ⊆ X) (hKX : K ⊆ X)
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    functionalProgramSet T X X₀ K f A b = functionalProgramOnSet T X X₀ K f A b := by
  ext c; constructor
  · rintro ⟨ω, γ, ν, hω, rfl⟩; exact ⟨ω, γ, ν, hω.toOn, rfl⟩
  · rintro ⟨ω, γ, ν, hω, rfl⟩
    obtain ⟨ωtilde, hωtilde⟩ := hω.exists_global hT hX hX₀X hKX; exact ⟨ωtilde, γ, ν, hωtilde, rfl⟩

/-- Real-valued infimum of the dual functional program. -/
def functionalProgramOpt {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) : ℝ :=
  sInf (functionalProgramSet T X X₀ K f A b)

/-- Defining equality for `functionalProgramOpt`. -/
theorem functionalProgramOpt_def {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    functionalProgramOpt T X X₀ K f A b = sInf (functionalProgramSet T X X₀ K f A b) := rfl

/-- `EReal`-valued infimum of the dual functional program (`⊥` when unbounded below). -/
def functionalProgramOptEReal {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    EReal :=
  sInf ((fun c : ℝ ↦ (c : EReal)) '' functionalProgramSet T X X₀ K f A b)

/-- Defining equality for `functionalProgramOptEReal`. -/
theorem functionalProgramOptEReal_def {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    functionalProgramOptEReal T X X₀ K f A b =
      sInf ((fun c : ℝ ↦ (c : EReal)) '' functionalProgramSet T X X₀ K f A b) := rfl

/-- The constant function `1` with `(γ, ν) = (0, -1)` yields objective value `1`. -/
theorem one_mem_functionalProgramSet {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    (1 : ℝ) ∈ functionalProgramSet T X X₀ K f A b :=
  ⟨fun _ ↦ 1, 0, -1, ⟨contDiff_const, fun _ _ ↦ le_rfl, fun _ _ ↦ zero_le_one,
    fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩, by simp⟩

/-- The functional program is always feasible (`1` belongs to its objective set). -/
theorem functionalProgramSet_nonempty {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    (functionalProgramSet T X X₀ K f A b).Nonempty :=
  ⟨1, one_mem_functionalProgramSet T X X₀ K f A b⟩

/-- The real-valued infimum of the functional program is at most `1`. -/
theorem functionalProgramOpt_le_one {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    functionalProgramOpt T X X₀ K f A b ≤ 1 := by
  by_cases hbdd : BddBelow (functionalProgramSet T X X₀ K f A b)
  · exact csInf_le hbdd (one_mem_functionalProgramSet T X X₀ K f A b)
  · rw [functionalProgramOpt_def, Real.sInf_of_not_bddBelow hbdd]; exact zero_le_one

/-- The `EReal`-valued infimum of the functional program is at most `1`. -/
theorem functionalProgramOptEReal_le_one {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    functionalProgramOptEReal T X X₀ K f A b ≤ 1 :=
  sInf_le ⟨1, one_mem_functionalProgramSet T X X₀ K f A b, rfl⟩

/-- The `EReal`-valued infimum of the functional program is strictly below `⊤`. -/
theorem functionalProgramOptEReal_lt_top {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    functionalProgramOptEReal T X X₀ K f A b < ⊤ :=
  (functionalProgramOptEReal_le_one T X X₀ K f A b).trans_lt (EReal.coe_lt_top 1)

/-! ### 2. Weak Duality -/

/-- Weak duality between any feasible tuple `(μ₀, μ, μ_T, μ_a)` of the measure program and any
feasible triple `(ω, γ, ν)` of the functional program. -/
theorem measureProgram_le_functionalProgram {n : ℕ} {T : ℝ} {X X₀ K : Set (StateSpace n)}
    (hX : IsCompact X) (hX₀X : X₀ ⊆ X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ}
    {μ₀ : Measure (StateSpace n)} {μ μ_T : Measure (ℝ × StateSpace n)}
    {μ_a : Measure (StateSpace n)} (hmeas : IsMeasureProgramFeasible T X X₀ K f A b μ₀ μ μ_T μ_a)
    {ω : ℝ × StateSpace n → ℝ} {γ : (Fin n →₀ ℕ) → ℝ} {ν : ℝ}
    (hfunc : IsFunctionalProgramFeasible T X X₀ K f A ω γ ν) :
    μ_a.real Set.univ ≤ functionalObj A b γ ν := by
  have hfin_μ₀ := hmeas.1.1.1; have hfin_μ := hmeas.2.1.1
  have hfin_μT := hmeas.2.2.1.1; have hfin_μa := hmeas.2.2.2.1.1
  let UK : Set (StateSpace n) := {x | ∀ t ∈ Icc 0 T, 1 ≤ ω (t, x)}
  have hUK_closed : IsClosed UK := by
    rw [show UK = ⋂ t ∈ Icc 0 T, (fun x : StateSpace n ↦ ω (t, x)) ⁻¹' Ici 1 from by ext; simp [UK]]
    exact isClosed_biInter fun t _ ↦
      isClosed_Ici.preimage (hfunc.1.continuous.comp (continuous_const.prodMk continuous_id))
  have hUK_meas := hUK_closed.measurableSet
  have hμa_UK : SupportedOn UK μ_a := hmeas.2.2.2.1.mono fun x hx t ht ↦ hfunc.2.1 (t, x) ⟨ht, hx⟩
  have hω_int_T : Integrable ω μ_T :=
    hmeas.2.2.1.integrable_of_continuousOn (isCompact_Icc.prod hX) hfunc.1.continuous.continuousOn
  have hind_meas : MeasurableSet ((Set.univ : Set ℝ) ×ˢ UK) := MeasurableSet.univ.prod hUK_meas
  have h_term : μ_a.real Set.univ ≤ ∫ z, ω z ∂μ_T := calc
    μ_a.real Set.univ = μ_a.real UK := hμa_UK.measureReal_self.symm
    _ ≤ (projX μ_T).real UK := ENNReal.toReal_mono (measure_ne_top (projX μ_T) UK)
        (hmeas.2.2.2.2.2 UK)
    _ = μ_T.real ((Set.univ : Set ℝ) ×ˢ UK) := projX_real_apply μ_T hUK_meas
    _ = ∫ z, ((Set.univ : Set ℝ) ×ˢ UK).indicator (fun _ ↦ (1 : ℝ)) z ∂μ_T := by
        rw [integral_indicator_const _ hind_meas, smul_eq_mul, mul_one]
    _ ≤ ∫ z, ω z ∂μ_T := by
        refine integral_mono_ae ((integrable_indicator_iff hind_meas).mpr integrableOn_const)
          hω_int_T ?_
        filter_upwards [ae_iff.mpr hmeas.2.2.1.2] with z hz
        by_cases hmem : z ∈ (Set.univ : Set ℝ) ×ˢ UK
        · simp only [indicator_of_mem hmem]; exact hmem.2 z.1 hz.1
        · simp only [indicator_of_notMem hmem]; exact hfunc.2.2.1 z hz
  obtain ⟨Uf, hUf_open, hUf_sub, hfUf⟩ := hf
  have hlie_int : Integrable (fun z ↦ lieDeriv f ω z.1 z.2) μ :=
    hmeas.2.1.integrable_of_continuousOn (isCompact_Icc.prod hX)
      ((continuousOn_lieDeriv hUf_open hfunc.1.contDiffOn Subset.rfl hfUf.continuousOn).mono
        hUf_sub)
  have h_occ : ∫ z, lieDeriv f ω z.1 z.2 ∂μ ≤ 0 := by
    calc ∫ z, lieDeriv f ω z.1 z.2 ∂μ
        ≤ ∫ _z, (0 : ℝ) ∂μ := by
          refine integral_mono_ae hlie_int (integrable_const 0) ?_
          filter_upwards [ae_iff.mpr hmeas.2.1.2] with z hz
          exact hfunc.2.2.2.1 z hz
      _ = 0 := by simp
  have hμ₀_X : SupportedOn X μ₀ := hmeas.1.1.mono hX₀X
  have hω0_int : Integrable (fun x ↦ ω (0, x)) μ₀ := hμ₀_X.integrable_of_continuousOn hX
    (hfunc.1.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
  let rhs : StateSpace n → ℝ := fun x ↦ -ν - ∑ α ∈ A, γ α * spaceMonomial α x
  have hrhs_cont : Continuous rhs := continuous_const.sub (continuous_finsetSum _ fun α _ ↦
    continuous_const.mul (continuous_spaceMonomial α))
  have hrhs_eq : ∫ x, rhs x ∂μ₀ = functionalObj A b γ ν := by
    have hterm_int : ∀ α ∈ A, Integrable (fun x ↦ γ α * spaceMonomial α x) μ₀ := fun α _ ↦
      hμ₀_X.integrable_of_continuousOn hX
        (continuous_const.mul (continuous_spaceMonomial α)).continuousOn
    simp only [rhs, integral_sub (integrable_const (-ν)) (integrable_finsetSum A hterm_int),
      integral_const, smul_eq_mul, hmeas.measureReal_init, one_mul,
      integral_finsetSum A hterm_int, integral_const_mul]
    rw [Finset.sum_congr rfl fun α hα ↦ by rw [hmeas.1.2.2 α hα]]; rfl
  have h_init : ∫ x, ω (0, x) ∂μ₀ ≤ functionalObj A b γ ν := by
    rw [← hrhs_eq]
    refine integral_mono_ae hω0_int (hμ₀_X.integrable_of_continuousOn hX hrhs_cont.continuousOn) ?_
    filter_upwards [ae_iff.mpr hmeas.1.1.2] with x hx; linarith [hfunc.2.2.2.2 x hx]
  have hliouv := hmeas.2.2.2.2.1 ω hfunc.1; linarith

/-- Any feasible functional triple `(ω, γ, ν)` upper-bounds `measureProgramSet`. -/
theorem measureProgramSet_bddAbove_of_functional {n : ℕ} {T : ℝ} {X X₀ K : Set (StateSpace n)}
    (hX : IsCompact X) (hX₀X : X₀ ⊆ X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ}
    {ω : ℝ × StateSpace n → ℝ} {γ : (Fin n →₀ ℕ) → ℝ} {ν : ℝ}
    (hfunc : IsFunctionalProgramFeasible T X X₀ K f A ω γ ν) :
    ∀ p ∈ measureProgramSet T X X₀ K f A b, p ≤ functionalObj A b γ ν :=
  fun _ ⟨_, _, _, _, hmeas, hp⟩ ↦ hp ▸ measureProgram_le_functionalProgram hX hX₀X hf hmeas hfunc

/-- When the measure program is feasible, `functionalProgramSet` is bounded below. -/
theorem functionalProgramSet_bddBelow_of_measure {n : ℕ} {T : ℝ} {X X₀ K : Set (StateSpace n)}
    (hX : IsCompact X) (hX₀X : X₀ ⊆ X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ}
    (hne : (measureProgramSet T X X₀ K f A b).Nonempty) :
    BddBelow (functionalProgramSet T X X₀ K f A b) := by
  obtain ⟨p, μ₀, μ, μ_T, μ_a, hmeas, rfl⟩ := hne
  exact ⟨μ_a.real Set.univ, fun _ ⟨_, _, _, hfunc, hceq⟩ ↦
    hceq ▸ measureProgram_le_functionalProgram hX hX₀X hf hmeas hfunc⟩

/-- Weak duality in `ℝ` when the measure program is feasible. -/
theorem measureProgramOpt_le_functionalProgramOpt {n : ℕ} {T : ℝ} {X X₀ K : Set (StateSpace n)}
    (hX : IsCompact X) (hX₀X : X₀ ⊆ X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ}
    (hne : (measureProgramSet T X X₀ K f A b).Nonempty) :
    measureProgramOpt T X X₀ K f A b ≤ functionalProgramOpt T X X₀ K f A b := by
  refine le_csInf (functionalProgramSet_nonempty T X X₀ K f A b) ?_
  rintro c ⟨ω, γ, ν, hfunc, rfl⟩; obtain ⟨p, hp⟩ := hne
  exact Real.sSup_le (measureProgramSet_bddAbove_of_functional hX hX₀X hf hfunc)
    ((measureProgramSet_subset_Icc T X X₀ K f A b hp).1.trans
      (measureProgramSet_bddAbove_of_functional hX hX₀X hf hfunc p hp))

/-- Unconditional weak duality in `EReal` (`P* ≤ D*`). -/
theorem measureProgramOptEReal_le_functionalProgramOptEReal {n : ℕ} {T : ℝ}
    {X X₀ K : Set (StateSpace n)} (hX : IsCompact X) (hX₀X : X₀ ⊆ X)
    {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    measureProgramOptEReal T X X₀ K f A b ≤ functionalProgramOptEReal T X X₀ K f A b := by
  refine sSup_le ?_; rintro _ ⟨p, ⟨μ₀, μ, μ_T, μ_a, hmeas, rfl⟩, rfl⟩
  refine le_sInf ?_; rintro _ ⟨c, ⟨ω, γ, ν, hfunc, rfl⟩, rfl⟩
  exact EReal.coe_le_coe_iff.mpr (measureProgram_le_functionalProgram hX hX₀X hf hmeas hfunc)

/-- When the measure program is feasible, `functionalProgramOptEReal` equals the coercion of
`functionalProgramOpt`. -/
theorem functionalProgramOptEReal_eq_coe {n : ℕ} {T : ℝ} {X X₀ K : Set (StateSpace n)}
    (hX : IsCompact X) (hX₀X : X₀ ⊆ X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ}
    (hne : (measureProgramSet T X X₀ K f A b).Nonempty) :
    functionalProgramOptEReal T X X₀ K f A b = (functionalProgramOpt T X X₀ K f A b : EReal) := by
  have hbdd := functionalProgramSet_bddBelow_of_measure hX hX₀X hf hne
  refine le_antisymm ?_ ?_
  · obtain ⟨m, hm⟩ := hbdd
    have hbot : functionalProgramOptEReal T X X₀ K f A b ≠ ⊥ :=
      ne_bot_of_le_ne_bot (EReal.coe_ne_bot m)
        (le_sInf fun _ ⟨c, hc, hce⟩ ↦ hce ▸ EReal.coe_le_coe_iff.mpr (hm hc))
    have htop : functionalProgramOptEReal T X X₀ K f A b ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top 1) (functionalProgramOptEReal_le_one T X X₀ K f A b)
    rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff]
    refine le_csInf (functionalProgramSet_nonempty T X X₀ K f A b) fun c hc ↦ ?_
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal htop hbot]; exact sInf_le ⟨c, hc, rfl⟩
  · exact le_sInf fun _ ⟨c, hc, hce⟩ ↦ hce ▸ EReal.coe_le_coe_iff.mpr (csInf_le hbdd hc)

end

end Papers.arxiv_2608_20121
