module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samir Adly, "Support profiles of
   full-capacity Pareto spectra of order three", arXiv:2607.23320 (arXiv:2607.23320v1),
   https://arxiv.org/abs/2607.23320. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.NonnegCyclic
public import PaperLib.Optimization.Complementarity.ParetoStability
public import Mathlib.LinearAlgebra.Matrix.Permutation

import Mathlib.Order.Lattice.Nat

/-!
# Supports, Assignments, Invariances, and Capacity Definitions (`arXiv:2607.23320v1`, Sections 1–2)

Core definitions and foundational properties for the order-`n` and order-`3` Pareto eigenvalue
support profile classification of Samir Adly (`arXiv:2607.23320v1`), formalized under standard Lean
axioms on `Matrix (Fin n) (Fin n) ℝ` and `PaperLib.Optimization.Complementarity.ParetoEigenvalue`
/ `ParetoStability`. Indices `1, …, n` of the source paper correspond to `0, …, n - 1 : Fin n`.

## Main declarations

- `Papers.arxiv_2607_23320.paretoCapacity`, `Papers.arxiv_2607_23320.IsFullCapacity`,
  `Papers.arxiv_2607_23320.regularParetoCapacity`.
- `Papers.arxiv_2607_23320.AssignedSupportMap`,
  `Papers.arxiv_2607_23320.nonempty_assignedSupportMap`,
  `Papers.arxiv_2607_23320.assignedCount`, `Papers.arxiv_2607_23320.assignedSizeCount`,
  `Papers.arxiv_2607_23320.sum_Icc_assignedSizeCount`,
  `Papers.arxiv_2607_23320.assignedCount_le_ncard_paretoSupportSpectrum`,
  `Papers.arxiv_2607_23320.detailedAssignedProfile2`,
  `Papers.arxiv_2607_23320.aggregateAssignedProfile2`,
  `Papers.arxiv_2607_23320.detailedAssignedProfile`,
  `Papers.arxiv_2607_23320.aggregateAssignedProfile`,
  `Papers.arxiv_2607_23320.classifiedAggregateProfiles`,
  `Papers.arxiv_2607_23320.classifiedDetailedProfiles`.
- `Papers.arxiv_2607_23320.producesPareto_one_fin_three`,
  `Papers.arxiv_2607_23320.ncard_paretoSupportSpectrum_one_fin_three`,
  `Papers.arxiv_2607_23320.exists_assignedSupportMap_one_fin_three_profiles`.
- `Papers.arxiv_2607_23320.producesPareto_gauge_permMatrix_iff`,
  `Papers.arxiv_2607_23320.regularlyProducesPareto_gauge_permMatrix_iff`,
  `Papers.arxiv_2607_23320.paretoSpectrum_gauge_permMatrix`,
  `Papers.arxiv_2607_23320.regularParetoSpectrum_gauge_permMatrix`,
  `Papers.arxiv_2607_23320.paretoSpectrum_gauge_isPermutationMatrix`,
  `Papers.arxiv_2607_23320.regularParetoSpectrum_gauge_isPermutationMatrix`.
- `Papers.arxiv_2607_23320.IsSpectrallySeparable`,
  `Papers.arxiv_2607_23320.intrinsicDetailedProfile`,
  `Papers.arxiv_2607_23320.detailedAssignedProfile_eq_intrinsicDetailedProfile`.

## Source correspondence

- `support_profiles_ArXiv.tex:128-135`, `1831-1837`: `paretoCapacity`, `IsFullCapacity`,
  `regularParetoCapacity`.
-  (`support_profiles_ArXiv.tex:302-309`): re-exported via canonical shared
  carriers `Matrix.RegularlyProducesPareto`, `Matrix.IsRegularParetoEigenvalue`,
  `Matrix.regularParetoSpectrum`.
-  (`support_profiles_ArXiv.tex:321-337`) and equations
   (`368`),  (`372`):
  `AssignedSupportMap`, `nonempty_assignedSupportMap`, `assignedCount`, `assignedSizeCount`,
  `sum_Icc_assignedSizeCount`, `assignedCount_le_ncard_paretoSupportSpectrum`,
  `detailedAssignedProfile`, `aggregateAssignedProfile`.
-  (`support_profiles_ArXiv.tex:350-358`):
  `producesPareto_one_fin_three`, `ncard_paretoSupportSpectrum_one_fin_three`,
  `exists_assignedSupportMap_one_fin_three_profiles`.
-  (`support_profiles_ArXiv.tex:397-410`):
  `producesPareto_gauge_permMatrix_iff`, `regularlyProducesPareto_gauge_permMatrix_iff`,
  `paretoSpectrum_gauge_permMatrix`, `regularParetoSpectrum_gauge_permMatrix`,
  `paretoSpectrum_gauge_isPermutationMatrix`, `regularParetoSpectrum_gauge_isPermutationMatrix`.
- `support_profiles_ArXiv.tex:1940-1941`, `2048-2050`: `IsSpectrallySeparable`,
  `intrinsicDetailedProfile`, `detailedAssignedProfile_eq_intrinsicDetailedProfile`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_23320

open Matrix

/-! ### 1. Pareto capacity, regular Pareto capacity, and full-capacity matrices -/

/-- Uniform finite bound on the cardinality of the Pareto spectrum of any `n × n` real matrix. -/
theorem ncard_paretoSpectrum_le_sum_card {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    A.paretoSpectrum.ncard ≤ ∑ J : Finset (Fin n), J.card := by
  let f : Finset (Fin n) → Finset ℝ := fun J ↦ (A.finite_paretoSupportSpectrum J).toFinset
  have hsub : A.paretoSpectrum ⊆ ↑(Finset.univ.biUnion f) := by
    intro μ hμ
    obtain ⟨J, hJ⟩ := A.isParetoEigenvalue_iff_exists_producesPareto.mp
      (A.mem_paretoSpectrum_iff.mp hμ)
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨J, Finset.mem_univ J,
      (A.finite_paretoSupportSpectrum J).mem_toFinset.mpr
        (A.mem_paretoSupportSpectrum_iff.mpr hJ)⟩)
  calc
    A.paretoSpectrum.ncard ≤ (↑(Finset.univ.biUnion f) : Set ℝ).ncard :=
      Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (Finset.univ.biUnion f).card := Set.ncard_coe_finset _
    _ ≤ ∑ J : Finset (Fin n), (f J).card := Finset.card_biUnion_le
    _ = ∑ J : Finset (Fin n), (A.paretoSupportSpectrum J).ncard := by
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      rw [← Set.ncard_coe_finset, (A.finite_paretoSupportSpectrum J).coe_toFinset]
    _ ≤ ∑ J : Finset (Fin n), J.card :=
      Finset.sum_le_sum fun J _ ↦ A.ncard_paretoSupportSpectrum_le_card J

/-- The set of Pareto spectrum cardinalities across `Matrix (Fin n) (Fin n) ℝ` is bounded above. -/
theorem bddAbove_range_ncard_paretoSpectrum (n : ℕ) :
    BddAbove (Set.range fun A : Matrix (Fin n) (Fin n) ℝ ↦ A.paretoSpectrum.ncard) :=
  ⟨∑ J : Finset (Fin n), J.card, by
    rintro _ ⟨A, rfl⟩
    exact ncard_paretoSpectrum_le_sum_card A⟩

/-- The **Pareto capacity** `c_n` in order `n`, defined as the maximum cardinality of the Pareto
spectrum over all `n × n` real matrices. -/
def paretoCapacity (n : ℕ) : ℕ :=
  sSup (Set.range fun A : Matrix (Fin n) (Fin n) ℝ ↦ A.paretoSpectrum.ncard)

theorem paretoCapacity_def (n : ℕ) :
    paretoCapacity n =
      sSup (Set.range fun A : Matrix (Fin n) (Fin n) ℝ ↦ A.paretoSpectrum.ncard) := by rfl

/-- Every `n × n` real matrix has at most `paretoCapacity n` distinct Pareto eigenvalues. -/
theorem ncard_paretoSpectrum_le_paretoCapacity {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    A.paretoSpectrum.ncard ≤ paretoCapacity n := by
  rw [paretoCapacity_def]
  exact le_csSup (bddAbove_range_ncard_paretoSpectrum n) ⟨A, rfl⟩

/-- The maximum in `paretoCapacity n` is attained by some `n × n` real matrix. -/
theorem exists_ncard_paretoSpectrum_eq_paretoCapacity (n : ℕ) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, A.paretoSpectrum.ncard = paretoCapacity n := by
  rw [paretoCapacity_def]
  exact Set.mem_range.mp
    (Nat.sSup_mem ⟨(0 : Matrix (Fin n) (Fin n) ℝ).paretoSpectrum.ncard, 0, rfl⟩
      (bddAbove_range_ncard_paretoSpectrum n))

/-- Characterization of `paretoCapacity n = c` by universal upper bound and attainment. -/
theorem paretoCapacity_eq_iff {n c : ℕ} :
    paretoCapacity n = c ↔
      (∀ A : Matrix (Fin n) (Fin n) ℝ, A.paretoSpectrum.ncard ≤ c) ∧
        ∃ A : Matrix (Fin n) (Fin n) ℝ, A.paretoSpectrum.ncard = c := by
  constructor
  · rintro rfl
    exact ⟨ncard_paretoSpectrum_le_paretoCapacity, exists_ncard_paretoSpectrum_eq_paretoCapacity n⟩
  · rintro ⟨hle, A, hA⟩
    exact le_antisymm
      (by
        obtain ⟨B, hB⟩ := exists_ncard_paretoSpectrum_eq_paretoCapacity n
        exact hB ▸ hle B)
      (hA ▸ ncard_paretoSpectrum_le_paretoCapacity A)

@[simp]
theorem paretoCapacity_zero : paretoCapacity 0 = 0 := by
  rw [paretoCapacity_eq_iff]
  exact ⟨fun A ↦ by simp, 0, by simp⟩

/-- An `n × n` real matrix `A` is **full-capacity** if `|Π(A)| = c_n`. -/
def IsFullCapacity {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  A.paretoSpectrum.ncard = paretoCapacity n

theorem isFullCapacity_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    IsFullCapacity A ↔ A.paretoSpectrum.ncard = paretoCapacity n := Iff.rfl

@[simp, grind =]
theorem isFullCapacity_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} :
    IsFullCapacity A ↔ A.paretoSpectrum.ncard = paretoCapacity n := Iff.rfl

/-- The set of regular Pareto spectrum cardinalities across `Matrix (Fin n) (Fin n) ℝ` is bounded
above. -/
theorem bddAbove_range_ncard_regularParetoSpectrum (n : ℕ) :
    BddAbove (Set.range fun A : Matrix (Fin n) (Fin n) ℝ ↦ A.regularParetoSpectrum.ncard) :=
  ⟨∑ J : Finset (Fin n), J.card, by
    rintro _ ⟨A, rfl⟩
    exact (Set.ncard_le_ncard A.regularParetoSpectrum_subset_paretoSpectrum
      A.finite_paretoSpectrum).trans (ncard_paretoSpectrum_le_sum_card A)⟩

/-- The **regular Pareto capacity** `c_n^{\mathrm{reg}}` in order `n`, defined as the maximum
cardinality of the regular Pareto spectrum over all `n × n` real matrices. -/
def regularParetoCapacity (n : ℕ) : ℕ :=
  sSup (Set.range fun A : Matrix (Fin n) (Fin n) ℝ ↦ A.regularParetoSpectrum.ncard)

theorem regularParetoCapacity_def (n : ℕ) :
    regularParetoCapacity n =
      sSup (Set.range fun A : Matrix (Fin n) (Fin n) ℝ ↦ A.regularParetoSpectrum.ncard) := by rfl

/-- Every `n × n` real matrix has at most `regularParetoCapacity n` distinct regular Pareto
eigenvalues. -/
theorem ncard_regularParetoSpectrum_le_regularParetoCapacity {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) :
    A.regularParetoSpectrum.ncard ≤ regularParetoCapacity n := by
  rw [regularParetoCapacity_def]
  exact le_csSup (bddAbove_range_ncard_regularParetoSpectrum n) ⟨A, rfl⟩

/-- The maximum in `regularParetoCapacity n` is attained by some `n × n` real matrix. -/
theorem exists_ncard_regularParetoSpectrum_eq_regularParetoCapacity (n : ℕ) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ,
      A.regularParetoSpectrum.ncard = regularParetoCapacity n := by
  rw [regularParetoCapacity_def]
  exact Set.mem_range.mp
    (Nat.sSup_mem ⟨(0 : Matrix (Fin n) (Fin n) ℝ).regularParetoSpectrum.ncard, 0, rfl⟩
      (bddAbove_range_ncard_regularParetoSpectrum n))

/-- Characterization of `regularParetoCapacity n = c` by universal upper bound and attainment. -/
theorem regularParetoCapacity_eq_iff {n c : ℕ} :
    regularParetoCapacity n = c ↔
      (∀ A : Matrix (Fin n) (Fin n) ℝ, A.regularParetoSpectrum.ncard ≤ c) ∧
        ∃ A : Matrix (Fin n) (Fin n) ℝ, A.regularParetoSpectrum.ncard = c := by
  constructor
  · rintro rfl
    exact ⟨ncard_regularParetoSpectrum_le_regularParetoCapacity,
      exists_ncard_regularParetoSpectrum_eq_regularParetoCapacity n⟩
  · rintro ⟨hle, A, hA⟩
    exact le_antisymm
      (by
        obtain ⟨B, hB⟩ := exists_ncard_regularParetoSpectrum_eq_regularParetoCapacity n
        exact hB ▸ hle B)
      (hA ▸ ncard_regularParetoSpectrum_le_regularParetoCapacity A)

/-- The regular Pareto capacity is bounded above by the Pareto capacity in every order `n`. -/
theorem regularParetoCapacity_le_paretoCapacity (n : ℕ) :
    regularParetoCapacity n ≤ paretoCapacity n := by
  obtain ⟨A, hA⟩ := exists_ncard_regularParetoSpectrum_eq_regularParetoCapacity n
  rw [← hA]
  exact (Set.ncard_le_ncard A.regularParetoSpectrum_subset_paretoSpectrum
    A.finite_paretoSpectrum).trans (ncard_paretoSpectrum_le_paretoCapacity A)

/-! ### 2. Assigned support maps, support multiplicities, and profile sums -/

/-- An **assigned support map** `τ : Π(A) → 𝒮_n` chooses one producing nonempty support `τ(λ)` for
each Pareto eigenvalue `λ ∈ Π(A)`. -/
@[ext]
structure AssignedSupportMap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) where
  /-- Underlying choice of support `τ(μ) ⊆ Fin n` for each `μ ∈ Π(A)`. -/
  toFun : A.paretoSpectrum → Finset (Fin n)
  /-- Each Pareto eigenvalue `μ` is produced by its assigned support `toFun μ`. -/
  producesPareto' : ∀ μ : A.paretoSpectrum, A.ProducesPareto (toFun μ) μ.1

/-- Function coercion on `AssignedSupportMap A`. -/
instance instCoeFunAssignedSupportMap {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} :
    CoeFun (AssignedSupportMap A) (fun _ ↦ A.paretoSpectrum → Finset (Fin n)) where
  coe := AssignedSupportMap.toFun

@[simp]
theorem AssignedSupportMap.mk_apply {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (f : A.paretoSpectrum → Finset (Fin n))
    (hf : ∀ μ : A.paretoSpectrum, A.ProducesPareto (f μ) μ.1) (μ : A.paretoSpectrum) :
    (AssignedSupportMap.mk f hf : A.paretoSpectrum → Finset (Fin n)) μ = f μ := by rfl

/-- Every Pareto eigenvalue `μ` is produced by `τ μ`. -/
theorem AssignedSupportMap.producesPareto {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (τ : AssignedSupportMap A) (μ : A.paretoSpectrum) :
    A.ProducesPareto (τ μ) μ.1 := τ.producesPareto' μ

/-- Every support assigned by `τ` is nonempty (`τ μ ∈ 𝒮_n`). -/
theorem AssignedSupportMap.nonempty_apply {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (τ : AssignedSupportMap A) (μ : A.paretoSpectrum) :
    (τ μ).Nonempty := (τ.producesPareto μ).nonempty

/-- Every `n × n` real matrix admits at least one assigned support map. -/
theorem nonempty_assignedSupportMap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Nonempty (AssignedSupportMap A) :=
  ⟨{ toFun := fun μ ↦
       (A.isParetoEigenvalue_iff_exists_producesPareto.mp
         (A.mem_paretoSpectrum_iff.mp μ.2)).choose
     producesPareto' := fun μ ↦
       (A.isParetoEigenvalue_iff_exists_producesPareto.mp
         (A.mem_paretoSpectrum_iff.mp μ.2)).choose_spec }⟩

/-- The **assigned multiplicity** `m_J(A, τ)` counting Pareto eigenvalues assigned to `J` by `τ`. -/
def assignedCount {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (τ : AssignedSupportMap A)
    (J : Finset (Fin n)) : ℕ :=
  {μ : A.paretoSpectrum | τ μ = J}.ncard

theorem assignedCount_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (τ : AssignedSupportMap A)
    (J : Finset (Fin n)) :
    assignedCount A τ J = {μ : A.paretoSpectrum | τ μ = J}.ncard := by rfl

@[simp]
theorem assignedCount_empty {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (τ : AssignedSupportMap A) :
    assignedCount A τ ∅ = 0 := by
  rw [assignedCount_def, Set.ncard_eq_zero]
  ext μ
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro hempty
  exact Finset.not_nonempty_empty (hempty ▸ τ.nonempty_apply μ)

/-- `assignedCount A τ J > 0` if and only if some Pareto eigenvalue is assigned to `J`. -/
theorem assignedCount_pos_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {τ : AssignedSupportMap A}
    {J : Finset (Fin n)} :
    0 < assignedCount A τ J ↔ ∃ μ : A.paretoSpectrum, τ μ = J := by
  rw [assignedCount_def, Set.ncard_pos (Set.toFinite _)]
  exact Set.nonempty_def

/-- If `assignedCount A τ J > 0`, then `J` produces at least one Pareto eigenvalue of `A`. -/
theorem nonempty_paretoSupportSpectrum_of_assignedCount_pos {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {τ : AssignedSupportMap A} {J : Finset (Fin n)}
    (h : 0 < assignedCount A τ J) :
    (A.paretoSupportSpectrum J).Nonempty := by
  obtain ⟨μ, rfl⟩ := assignedCount_pos_iff.mp h
  exact ⟨μ.1, A.mem_paretoSupportSpectrum_iff.mpr (τ.producesPareto μ)⟩

/-- If `J` produces no Pareto eigenvalue of `A`, then `assignedCount A τ J = 0`. -/
theorem assignedCount_eq_zero_of_paretoSupportSpectrum_eq_empty {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (τ : AssignedSupportMap A) {J : Finset (Fin n)}
    (h : A.paretoSupportSpectrum J = ∅) :
    assignedCount A τ J = 0 := by
  by_contra hne
  obtain ⟨μ, hμ⟩ := nonempty_paretoSupportSpectrum_of_assignedCount_pos (Nat.pos_of_ne_zero hne)
  rw [h] at hμ
  exact Set.notMem_empty μ hμ

/-- Supportwise upper bound `m_J(A, τ) ≤ p_J(A)`. -/
theorem assignedCount_le_ncard_paretoSupportSpectrum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (τ : AssignedSupportMap A) (J : Finset (Fin n)) :
    assignedCount A τ J ≤ (A.paretoSupportSpectrum J).ncard := by
  rw [assignedCount_def]
  have himg : Subtype.val '' {μ : A.paretoSpectrum | τ μ = J} ⊆ A.paretoSupportSpectrum J := by
    rintro _ ⟨μ, rfl, rfl⟩
    exact A.mem_paretoSupportSpectrum_iff.mpr (τ.producesPareto μ)
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  exact Set.ncard_le_ncard himg (A.finite_paretoSupportSpectrum J)

/-- Supportwise cardinality bound `m_J(A, τ) ≤ |J|`. -/
theorem assignedCount_le_card {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (τ : AssignedSupportMap A)
    (J : Finset (Fin n)) :
    assignedCount A τ J ≤ J.card :=
  (assignedCount_le_ncard_paretoSupportSpectrum A τ J).trans
    (A.ncard_paretoSupportSpectrum_le_card J)

/-- The **size-`k` aggregate count** `S_k(A, τ) := ∑_{|J| = k} m_J(A, τ)`. -/
def assignedSizeCount {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (τ : AssignedSupportMap A)
    (k : ℕ) : ℕ :=
  ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) ↦ J.card = k), assignedCount A τ J

theorem assignedSizeCount_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (τ : AssignedSupportMap A)
    (k : ℕ) :
    assignedSizeCount A τ k =
      ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) ↦ J.card = k),
        assignedCount A τ J := by rfl

@[simp]
theorem assignedSizeCount_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (τ : AssignedSupportMap A) :
    assignedSizeCount A τ 0 = 0 := by
  rw [assignedSizeCount_def]
  refine Finset.sum_eq_zero fun J hJ ↦ ?_
  rw [Finset.card_eq_zero.mp (Finset.mem_filter.mp hJ).2, assignedCount_empty]

/-- Summing `assignedCount A τ J` over all `J : Finset (Fin n)` recovers `|Π(A)|`. -/
theorem sum_assignedCount_univ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (τ : AssignedSupportMap A) :
    ∑ J : Finset (Fin n), assignedCount A τ J = A.paretoSpectrum.ncard := by
  classical
  let s : Finset A.paretoSpectrum := (Set.univ : Set A.paretoSpectrum).toFinite.toFinset
  have hcard : ∀ J : Finset (Fin n),
      assignedCount A τ J = (s.filter fun μ : A.paretoSpectrum ↦ τ μ = J).card := by
    intro J
    rw [assignedCount_def, ← Set.ncard_coe_finset]
    congr 1
    ext μ
    simp [s]
  simp_rw [hcard]
  rw [← Finset.card_eq_sum_card_fiberwise (f := fun μ : A.paretoSpectrum ↦ τ μ)
    (s := s) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, Set.ncard_univ,
    Nat.card_coe_set_eq]

/-- Profile sum identity `∑_{k = 1}^n S_k(A, τ) = |Π(A)|`. -/
theorem sum_Icc_assignedSizeCount {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (τ : AssignedSupportMap A) :
    ∑ k ∈ Finset.Icc 1 n, assignedSizeCount A τ k = A.paretoSpectrum.ncard := by
  have h01 : ∑ k ∈ Finset.Icc 0 n, assignedSizeCount A τ k =
      ∑ k ∈ Finset.Icc 1 n, assignedSizeCount A τ k := by
    have hins : Finset.Icc 0 n = insert 0 (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert (by simp), assignedSizeCount_zero, zero_add]
  rw [← h01]
  simp only [assignedSizeCount_def]
  rw [← Finset.sum_biUnion]
  · have huniv : (Finset.Icc 0 n).biUnion
        (fun k ↦ Finset.univ.filter fun J : Finset (Fin n) ↦ J.card = k) = Finset.univ := by
      ext J
      simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨J.card, ⟨Nat.zero_le _, J.card_le_univ.trans_eq
        (Fintype.card_fin n)⟩, rfl⟩⟩
    rw [huniv, sum_assignedCount_univ]
  · intro k₁ _ k₂ _ hne
    refine Finset.disjoint_left.mpr fun J hJ₁ hJ₂ ↦ hne ?_
    exact (Finset.mem_filter.mp hJ₁).2.symm.trans (Finset.mem_filter.mp hJ₂).2

/-- Explicit formula `S_1 = m_{0} + m_{1}` in order `2`. -/
theorem assignedSizeCount_two_one (A : Matrix (Fin 2) (Fin 2) ℝ) (τ : AssignedSupportMap A) :
    assignedSizeCount A τ 1 = assignedCount A τ {0} + assignedCount A τ {1} := by
  have hset : (Finset.univ.filter fun J : Finset (Fin 2) ↦ J.card = 1) = {{0}, {1}} := by decide
  rw [assignedSizeCount_def, hset, Finset.sum_pair (by decide)]

/-- Explicit formula `S_2 = m_univ` in order `2`. -/
theorem assignedSizeCount_two_two (A : Matrix (Fin 2) (Fin 2) ℝ) (τ : AssignedSupportMap A) :
    assignedSizeCount A τ 2 = assignedCount A τ Finset.univ := by
  have hset : (Finset.univ.filter fun J : Finset (Fin 2) ↦ J.card = 2) = {Finset.univ} := by
    decide
  rw [assignedSizeCount_def, hset, Finset.sum_singleton]

/-- Profile sum `S_1 + S_2 = |Π(A)|` in order `2`. -/
theorem sum_assignedSizeCount_two (A : Matrix (Fin 2) (Fin 2) ℝ) (τ : AssignedSupportMap A) :
    assignedSizeCount A τ 1 + assignedSizeCount A τ 2 = A.paretoSpectrum.ncard := by
  have h := sum_Icc_assignedSizeCount A τ
  have hicc : Finset.Icc 1 2 = {1, 2} := by decide
  rwa [hicc, Finset.sum_pair (by decide)] at h

/-- Explicit formula `S_1 = m_{0} + m_{1} + m_{2}` in order `3`. -/
theorem assignedSizeCount_three_one (A : Matrix (Fin 3) (Fin 3) ℝ) (τ : AssignedSupportMap A) :
    assignedSizeCount A τ 1 =
      assignedCount A τ {0} + assignedCount A τ {1} + assignedCount A τ {2} := by
  have hset : (Finset.univ.filter fun J : Finset (Fin 3) ↦ J.card = 1) = {{0}, {1}, {2}} := by
    decide
  rw [assignedSizeCount_def, hset, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    add_assoc]

/-- Explicit formula `S_2 = m_{0, 1} + m_{0, 2} + m_{1, 2}` in order `3`. -/
theorem assignedSizeCount_three_two (A : Matrix (Fin 3) (Fin 3) ℝ) (τ : AssignedSupportMap A) :
    assignedSizeCount A τ 2 =
      assignedCount A τ {0, 1} + assignedCount A τ {0, 2} + assignedCount A τ {1, 2} := by
  have hset : (Finset.univ.filter fun J : Finset (Fin 3) ↦ J.card = 2) =
      {{0, 1}, {0, 2}, {1, 2}} := by decide
  rw [assignedSizeCount_def, hset, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    add_assoc]

/-- Explicit formula `S_3 = m_{0, 1, 2}` in order `3`. -/
theorem assignedSizeCount_three_three (A : Matrix (Fin 3) (Fin 3) ℝ) (τ : AssignedSupportMap A) :
    assignedSizeCount A τ 3 = assignedCount A τ Finset.univ := by
  have hset : (Finset.univ.filter fun J : Finset (Fin 3) ↦ J.card = 3) = {Finset.univ} := by
    decide
  rw [assignedSizeCount_def, hset, Finset.sum_singleton]

/-- Profile sum `S_1 + S_2 + S_3 = |Π(A)|` in order `3`. -/
theorem sum_assignedSizeCount_three (A : Matrix (Fin 3) (Fin 3) ℝ) (τ : AssignedSupportMap A) :
    assignedSizeCount A τ 1 + assignedSizeCount A τ 2 + assignedSizeCount A τ 3 =
      A.paretoSpectrum.ncard := by
  have h := sum_Icc_assignedSizeCount A τ
  have hicc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hicc, Finset.sum_insert (by decide), Finset.sum_pair (by decide), ← add_assoc] at h
  exact h

/-- Detailed assigned profile `(m_{0}, m_{1}; m_{0, 1})` in order `2`. -/
def detailedAssignedProfile2 (A : Matrix (Fin 2) (Fin 2) ℝ) (τ : AssignedSupportMap A) :
    ℕ × ℕ × ℕ :=
  (assignedCount A τ {0}, assignedCount A τ {1}, assignedCount A τ Finset.univ)

theorem detailedAssignedProfile2_def (A : Matrix (Fin 2) (Fin 2) ℝ) (τ : AssignedSupportMap A) :
    detailedAssignedProfile2 A τ =
      (assignedCount A τ {0}, assignedCount A τ {1}, assignedCount A τ Finset.univ) := by rfl

/-- Aggregate assigned profile `(S_1, S_2)` in order `2`. -/
def aggregateAssignedProfile2 (A : Matrix (Fin 2) (Fin 2) ℝ) (τ : AssignedSupportMap A) :
    ℕ × ℕ :=
  (assignedSizeCount A τ 1, assignedSizeCount A τ 2)

theorem aggregateAssignedProfile2_def (A : Matrix (Fin 2) (Fin 2) ℝ) (τ : AssignedSupportMap A) :
    aggregateAssignedProfile2 A τ = (assignedSizeCount A τ 1, assignedSizeCount A τ 2) := by rfl

/-- Detailed assigned profile `(m_1, m_2, m_3; m_{12}, m_{13}, m_{23}; m_{123})` in order `3`
(indexed over `0, 1, 2 : Fin 3`). -/
def detailedAssignedProfile (A : Matrix (Fin 3) (Fin 3) ℝ) (τ : AssignedSupportMap A) :
    ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  (assignedCount A τ {0}, assignedCount A τ {1}, assignedCount A τ {2},
    assignedCount A τ {0, 1}, assignedCount A τ {0, 2}, assignedCount A τ {1, 2},
    assignedCount A τ Finset.univ)

theorem detailedAssignedProfile_def (A : Matrix (Fin 3) (Fin 3) ℝ) (τ : AssignedSupportMap A) :
    detailedAssignedProfile A τ =
      (assignedCount A τ {0}, assignedCount A τ {1}, assignedCount A τ {2},
        assignedCount A τ {0, 1}, assignedCount A τ {0, 2}, assignedCount A τ {1, 2},
        assignedCount A τ Finset.univ) := by rfl

/-- Aggregate assigned profile `(S_1, S_2, S_3)` in order `3`. -/
def aggregateAssignedProfile (A : Matrix (Fin 3) (Fin 3) ℝ) (τ : AssignedSupportMap A) :
    ℕ × ℕ × ℕ :=
  (assignedSizeCount A τ 1, assignedSizeCount A τ 2, assignedSizeCount A τ 3)

theorem aggregateAssignedProfile_def (A : Matrix (Fin 3) (Fin 3) ℝ) (τ : AssignedSupportMap A) :
    aggregateAssignedProfile A τ =
      (assignedSizeCount A τ 1, assignedSizeCount A τ 2, assignedSizeCount A τ 3) := by rfl

/-- The three classified full-capacity aggregate profiles in order `3`:
`(1, 5, 3)`, `(2, 4, 3)`, and `(2, 5, 2)`. -/
def classifiedAggregateProfiles : Set (ℕ × ℕ × ℕ) :=
  {(1, 5, 3), (2, 4, 3), (2, 5, 2)}

theorem classifiedAggregateProfiles_def :
    classifiedAggregateProfiles = {(1, 5, 3), (2, 4, 3), (2, 5, 2)} := by rfl

/-- The three classified full-capacity detailed profiles in order `3` (up to index permutation):
`(1, 0, 0; 1, 2, 2; 3)`, `(1, 1, 0; 1, 2, 1; 3)`, and `(1, 1, 0; 1, 2, 2; 2)`. -/
def classifiedDetailedProfiles : Set (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  {(1, 0, 0, 1, 2, 2, 3), (1, 1, 0, 1, 2, 1, 3), (1, 1, 0, 1, 2, 2, 2)}

theorem classifiedDetailedProfiles_def :
    classifiedDetailedProfiles =
      {(1, 0, 0, 1, 2, 2, 3), (1, 1, 0, 1, 2, 1, 3), (1, 1, 0, 1, 2, 2, 2)} := by rfl

/-! ### 3. Reindexing, permutation matrices, and gauge invariances -/

/-- Membership transfer from `(A.submatrix σ σ).paretoSpectrum` to `A.paretoSpectrum`. -/
theorem mem_paretoSpectrum_of_submatrix {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (σ : Equiv.Perm (Fin n)) {μ : ℝ} (h : μ ∈ (A.submatrix σ σ).paretoSpectrum) :
    μ ∈ A.paretoSpectrum :=
  A.mem_paretoSpectrum_iff.mpr
    ((A.isParetoEigenvalue_submatrix_equiv_iff σ).mp
      ((A.submatrix σ σ).mem_paretoSpectrum_iff.mp h))

private lemma mem_paretoSpectrum_submatrix_of {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (σ : Equiv.Perm (Fin n)) {μ : ℝ} (h : μ ∈ A.paretoSpectrum) :
    μ ∈ (A.submatrix σ σ).paretoSpectrum :=
  (A.submatrix σ σ).mem_paretoSpectrum_iff.mpr
    ((A.isParetoEigenvalue_submatrix_equiv_iff σ).mpr (A.mem_paretoSpectrum_iff.mp h))

/-- Simultaneous reindexing of an assigned support map along a permutation `σ : Perm (Fin n)`. -/
def AssignedSupportMap.reindex {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (σ : Equiv.Perm (Fin n))
    (τ : AssignedSupportMap A) : AssignedSupportMap (A.submatrix σ σ) where
  toFun μ := (τ ⟨μ.1, mem_paretoSpectrum_of_submatrix σ μ.2⟩).map σ.symm.toEmbedding
  producesPareto' μ := by
    rw [producesPareto_submatrix_equiv_iff σ]
    have hmap : ((τ ⟨μ.1, mem_paretoSpectrum_of_submatrix σ μ.2⟩).map
        σ.symm.toEmbedding).map σ.toEmbedding =
        τ ⟨μ.1, mem_paretoSpectrum_of_submatrix σ μ.2⟩ := by
      ext i; simp
    rw [hmap]
    exact τ.producesPareto ⟨μ.1, mem_paretoSpectrum_of_submatrix σ μ.2⟩

@[simp]
theorem AssignedSupportMap.reindex_apply {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (σ : Equiv.Perm (Fin n)) (τ : AssignedSupportMap A) (μ : (A.submatrix σ σ).paretoSpectrum) :
    τ.reindex σ μ =
      (τ ⟨μ.1, mem_paretoSpectrum_of_submatrix σ μ.2⟩).map σ.symm.toEmbedding := by rfl

/-- Reindexing transforms assigned support counts via `m_J(A_σ, τ_σ) = m_{σ(J)}(A, τ)`. -/
theorem assignedCount_reindex {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (σ : Equiv.Perm (Fin n))
    (τ : AssignedSupportMap A) (J : Finset (Fin n)) :
    assignedCount (A.submatrix σ σ) (τ.reindex σ) J =
      assignedCount A τ (J.map σ.toEmbedding) := by
  rw [assignedCount_def, assignedCount_def]
  let e : ↥(A.submatrix σ σ).paretoSpectrum ≃ ↥A.paretoSpectrum :=
    { toFun := fun μ ↦ ⟨μ.1, mem_paretoSpectrum_of_submatrix σ μ.2⟩
      invFun := fun ν ↦ ⟨ν.1, mem_paretoSpectrum_submatrix_of σ ν.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  have himg : e '' {μ : (A.submatrix σ σ).paretoSpectrum | τ.reindex σ μ = J} =
      {ν : A.paretoSpectrum | τ ν = J.map σ.toEmbedding} := by
    ext ν
    constructor
    · rintro ⟨μ, hμ, rfl⟩
      simp only [Set.mem_ofPred_eq, AssignedSupportMap.reindex_apply] at hμ ⊢
      have hcongr := congrArg (Finset.map σ.toEmbedding) hμ
      have hcancel : ((τ (e μ)).map σ.symm.toEmbedding).map σ.toEmbedding = τ (e μ) := by
        ext k; simp
      exact hcancel ▸ hcongr
    · intro hν
      refine ⟨e.symm ν, ?_, e.apply_symm_apply ν⟩
      simp only [Set.mem_ofPred_eq, AssignedSupportMap.reindex_apply] at hν ⊢
      change (τ ν).map σ.symm.toEmbedding = J
      rw [hν]
      ext k; simp
  rw [← himg, Set.ncard_image_of_injective _ e.injective]

/-- Reindexing preserves all size-`k` aggregate counts `S_k`. -/
@[simp]
theorem assignedSizeCount_reindex {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (σ : Equiv.Perm (Fin n))
    (τ : AssignedSupportMap A) (k : ℕ) :
    assignedSizeCount (A.submatrix σ σ) (τ.reindex σ) k = assignedSizeCount A τ k := by
  simp only [assignedSizeCount_def, assignedCount_reindex]
  refine Finset.sum_bij (fun J _ ↦ J.map σ.toEmbedding) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro J hJ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ ⊢
    simpa using hJ
  · intro J₁ _ J₂ _ h
    ext i
    have hi := Finset.ext_iff.mp h (σ i)
    simpa using hi
  · intro K hK
    refine ⟨K.map σ.symm.toEmbedding, ?_, by ext i; simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hK ⊢
    simpa using hK

@[simp]
theorem aggregateAssignedProfile2_reindex {A : Matrix (Fin 2) (Fin 2) ℝ} (σ : Equiv.Perm (Fin 2))
    (τ : AssignedSupportMap A) :
    aggregateAssignedProfile2 (A.submatrix σ σ) (τ.reindex σ) = aggregateAssignedProfile2 A τ := by
  simp [aggregateAssignedProfile2_def]

@[simp]
theorem aggregateAssignedProfile_reindex {A : Matrix (Fin 3) (Fin 3) ℝ} (σ : Equiv.Perm (Fin 3))
    (τ : AssignedSupportMap A) :
    aggregateAssignedProfile (A.submatrix σ σ) (τ.reindex σ) = aggregateAssignedProfile A τ := by
  simp [aggregateAssignedProfile_def]

/-- Explicit effect of index permutation `σ : Perm (Fin 3)` on `detailedAssignedProfile`. -/
theorem detailedAssignedProfile_reindex {A : Matrix (Fin 3) (Fin 3) ℝ} (σ : Equiv.Perm (Fin 3))
    (τ : AssignedSupportMap A) :
    detailedAssignedProfile (A.submatrix σ σ) (τ.reindex σ) =
      (assignedCount A τ {σ 0}, assignedCount A τ {σ 1}, assignedCount A τ {σ 2},
        assignedCount A τ {σ 0, σ 1}, assignedCount A τ {σ 0, σ 2}, assignedCount A τ {σ 1, σ 2},
        assignedCount A τ Finset.univ) := by
  have huniv : (Finset.univ : Finset (Fin 3)).map σ.toEmbedding = Finset.univ := by ext i; simp
  have hp01 : ({0, 1} : Finset (Fin 3)).map σ.toEmbedding = {σ 0, σ 1} := by ext i; simp
  have hp02 : ({0, 2} : Finset (Fin 3)).map σ.toEmbedding = {σ 0, σ 2} := by ext i; simp
  have hp12 : ({1, 2} : Finset (Fin 3)).map σ.toEmbedding = {σ 1, σ 2} := by ext i; simp
  simp [detailedAssignedProfile_def, assignedCount_reindex, hp01, hp02, hp12, huniv]

private lemma transpose_permMatrix_mul_mul_permMatrix {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) :
    (σ.permMatrix ℝ)ᵀ * A * σ.permMatrix ℝ = A.submatrix σ.symm σ.symm := by
  ext i j
  have hcol : ∀ M : Matrix (Fin n) (Fin n) ℝ, M i j = (M *ᵥ Pi.single j 1) i := by
    intro M
    simp
  rw [hcol ((σ.permMatrix ℝ)ᵀ * A * σ.permMatrix ℝ), hcol (A.submatrix σ.symm σ.symm),
    Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.transpose_permMatrix, Matrix.permMatrix_mulVec, Matrix.permMatrix_mulVec]
  simp only [Function.comp_apply, Equiv.Perm.inv_def, Matrix.mulVec, dotProduct,
    Matrix.submatrix_apply]
  rw [← σ.symm.sum_comp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hkj : σ.symm k = j
  · have hk : k = σ j := σ.symm_apply_eq.mp hkj
    simp [hk]
  · simp

/-- Supportwise invariance under `B = α D⁻¹ Pᵀ A P D + β Id_n` for `P = σ.permMatrix ℝ`
(, `support_profiles_ArXiv.tex:397-410`): `J` produces `α μ + β` for `B`
if and only if `σ⁻¹(J)` produces `μ` for `A`. -/
theorem producesPareto_gauge_permMatrix_iff {n : ℕ} (σ : Equiv.Perm (Fin n))
    {A : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) {α : ℝ} (hα : 0 < α)
    (β : ℝ) {J : Finset (Fin n)} {μ : ℝ} :
    (α • (Matrix.diagonal d)⁻¹ * ((σ.permMatrix ℝ)ᵀ * A * σ.permMatrix ℝ) * Matrix.diagonal d +
      β • 1).ProducesPareto J (α * μ + β) ↔
      A.ProducesPareto (J.map σ.symm.toEmbedding) μ := by
  rw [transpose_permMatrix_mul_mul_permMatrix]
  exact producesPareto_smul_inv_diagonal_submatrix_add_iff σ.symm hd hα β

/-- Regular supportwise invariance under `B = α D⁻¹ Pᵀ A P D + β Id_n` for `P = σ.permMatrix ℝ`. -/
theorem regularlyProducesPareto_gauge_permMatrix_iff {n : ℕ} (σ : Equiv.Perm (Fin n))
    {A : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) {α : ℝ} (hα : 0 < α)
    (β : ℝ) {J : Finset (Fin n)} {μ : ℝ} :
    (α • (Matrix.diagonal d)⁻¹ * ((σ.permMatrix ℝ)ᵀ * A * σ.permMatrix ℝ) * Matrix.diagonal d +
      β • 1).RegularlyProducesPareto J (α * μ + β) ↔
      A.RegularlyProducesPareto (J.map σ.symm.toEmbedding) μ := by
  rw [transpose_permMatrix_mul_mul_permMatrix]
  exact regularlyProducesPareto_smul_inv_diagonal_submatrix_add_iff σ.symm hd hα β

/-- Pareto spectrum transformation `Π(B) = α Π(A) + β` for `B = α D⁻¹ Pᵀ A P D + β Id_n` with
`P = σ.permMatrix ℝ`. -/
theorem paretoSpectrum_gauge_permMatrix {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) {α : ℝ} (hα : 0 < α)
    (β : ℝ) :
    (α • (Matrix.diagonal d)⁻¹ * ((σ.permMatrix ℝ)ᵀ * A * σ.permMatrix ℝ) * Matrix.diagonal d +
      β • 1).paretoSpectrum =
      (fun μ ↦ α * μ + β) '' A.paretoSpectrum := by
  rw [transpose_permMatrix_mul_mul_permMatrix]
  exact paretoSpectrum_smul_inv_diagonal_submatrix_add σ.symm A hd hα β

/-- Regular Pareto spectrum transformation `Π^{\mathrm{reg}}(B) = α Π^{\mathrm{reg}}(A) + β` for
`B = α D⁻¹ Pᵀ A P D + β Id_n` with `P = σ.permMatrix ℝ`. -/
theorem regularParetoSpectrum_gauge_permMatrix {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) {α : ℝ} (hα : 0 < α)
    (β : ℝ) :
    (α • (Matrix.diagonal d)⁻¹ * ((σ.permMatrix ℝ)ᵀ * A * σ.permMatrix ℝ) * Matrix.diagonal d +
      β • 1).regularParetoSpectrum =
      (fun μ ↦ α * μ + β) '' A.regularParetoSpectrum := by
  rw [transpose_permMatrix_mul_mul_permMatrix]
  exact regularParetoSpectrum_smul_inv_diagonal_submatrix_add σ.symm A hd hα β

/-- Pareto spectrum transformation `Π(B) = α Π(A) + β` for `B = α D⁻¹ Pᵀ A P D + β Id_n` for any
permutation matrix `P` (`P.IsPermutationMatrix`, ). -/
theorem paretoSpectrum_gauge_isPermutationMatrix {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsPermutationMatrix) (A : Matrix (Fin n) (Fin n) ℝ) {d : Fin n → ℝ}
    (hd : ∀ i, 0 < d i) {α : ℝ} (hα : 0 < α) (β : ℝ) :
    (α • (Matrix.diagonal d)⁻¹ * (Pᵀ * A * P) * Matrix.diagonal d + β • 1).paretoSpectrum =
      (fun μ ↦ α * μ + β) '' A.paretoSpectrum := by
  obtain ⟨σ, rfl⟩ := (Matrix.isPermutationMatrix_def P).mp hP
  exact paretoSpectrum_gauge_permMatrix σ A hd hα β

/-- Regular Pareto spectrum transformation `Π^{\mathrm{reg}}(B) = α Π^{\mathrm{reg}}(A) + β` for
`B = α D⁻¹ Pᵀ A P D + β Id_n` for any permutation matrix `P` (`P.IsPermutationMatrix`,
). -/
theorem regularParetoSpectrum_gauge_isPermutationMatrix {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsPermutationMatrix) (A : Matrix (Fin n) (Fin n) ℝ) {d : Fin n → ℝ}
    (hd : ∀ i, 0 < d i) {α : ℝ} (hα : 0 < α) (β : ℝ) :
    (α • (Matrix.diagonal d)⁻¹ * (Pᵀ * A * P) * Matrix.diagonal d +
      β • 1).regularParetoSpectrum =
      (fun μ ↦ α * μ + β) '' A.regularParetoSpectrum := by
  obtain ⟨σ, rfl⟩ := (Matrix.isPermutationMatrix_def P).mp hP
  exact regularParetoSpectrum_gauge_permMatrix σ A hd hα β

/-! ### 4. Identity-matrix assignment example (Remark 2.3) -/

/-- Every nonempty support `J ⊆ Fin 3` produces `1` for `Id_3`. -/
theorem producesPareto_one_fin_three {J : Finset (Fin 3)} (hJ : J.Nonempty) :
    (1 : Matrix (Fin 3) (Fin 3) ℝ).ProducesPareto J 1 := by
  refine producesPareto_iff.mpr ⟨hJ, fun _ ↦ 1, fun _ ↦ zero_lt_one, ?_, ?_⟩
  · have hsub : (1 : Matrix (Fin 3) (Fin 3) ℝ).submatrix (Subtype.val : J → Fin 3) Subtype.val =
        1 := Matrix.submatrix_one _ Subtype.val_injective
    simp [hsub]
  · intro i
    have h0 : (1 : Matrix (Fin 3) (Fin 3) ℝ).submatrix
        (Subtype.val : ↥(Jᶜ : Finset (Fin 3)) → Fin 3) (Subtype.val : J → Fin 3) = 0 := by
      ext r c
      have hne : r.1 ≠ c.1 := fun h ↦ (Finset.mem_compl.mp r.2) (h ▸ c.2)
      simp [Matrix.one_apply_ne hne]
    simp [h0]

/-- Every nonempty support `J ⊆ Fin 3` has `p_J(Id_3) = 1`, while `Π(Id_3) = {1}`. -/
theorem ncard_paretoSupportSpectrum_one_fin_three {J : Finset (Fin 3)} (hJ : J.Nonempty) :
    ((1 : Matrix (Fin 3) (Fin 3) ℝ).paretoSupportSpectrum J).ncard = 1 := by
  have hsub : (1 : Matrix (Fin 3) (Fin 3) ℝ).paretoSupportSpectrum J = {1} := by
    refine Set.Subset.antisymm (fun μ hμ ↦ ?_) (fun μ hμ ↦ ?_)
    · have hp : μ ∈ (1 : Matrix (Fin 3) (Fin 3) ℝ).paretoSpectrum :=
        mem_paretoSpectrum_iff.mpr
          (isParetoEigenvalue_iff_exists_producesPareto.mpr
            ⟨J, mem_paretoSupportSpectrum_iff.mp hμ⟩)
      simpa using hp
    · rw [Set.mem_singleton_iff.mp hμ]
      exact mem_paretoSupportSpectrum_iff.mpr (producesPareto_one_fin_three hJ)
  rw [hsub, Set.ncard_singleton]

/-- `Id_3` admits assigned support maps with distinct detailed profiles `(1, 0, 0; 0, 0, 0; 0)`
and `(0, 0, 0; 0, 0, 0; 1)`, illustrating dependence of the assigned profile on `τ`. -/
theorem exists_assignedSupportMap_one_fin_three_profiles :
    (∃ τ₁ : AssignedSupportMap (1 : Matrix (Fin 3) (Fin 3) ℝ),
      detailedAssignedProfile 1 τ₁ = (1, 0, 0, 0, 0, 0, 0)) ∧
    (∃ τ₂ : AssignedSupportMap (1 : Matrix (Fin 3) (Fin 3) ℝ),
      detailedAssignedProfile 1 τ₂ = (0, 0, 0, 0, 0, 0, 1)) := by
  have hmem1 : (1 : ℝ) ∈ (1 : Matrix (Fin 3) (Fin 3) ℝ).paretoSpectrum := by simp
  have huniq : ∀ μ : (1 : Matrix (Fin 3) (Fin 3) ℝ).paretoSpectrum, μ = ⟨1, hmem1⟩ := by
    intro ⟨μ, hμ⟩
    ext
    simpa using hμ
  let τOf : ∀ (J₀ : Finset (Fin 3)), (1 : Matrix (Fin 3) (Fin 3) ℝ).ProducesPareto J₀ 1 →
      AssignedSupportMap (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
    fun J₀ hJ₀ ↦ ⟨fun _ ↦ J₀, fun μ ↦ huniq μ ▸ hJ₀⟩
  have hcount : ∀ (J₀ : Finset (Fin 3))
      (hJ₀ : (1 : Matrix (Fin 3) (Fin 3) ℝ).ProducesPareto J₀ 1) (J : Finset (Fin 3)),
      assignedCount (1 : Matrix (Fin 3) (Fin 3) ℝ) (τOf J₀ hJ₀) J =
        if J₀ = J then 1 else 0 := by
    intro J₀ hJ₀ J
    rw [assignedCount_def]
    split_ifs with hJJ
    · subst hJJ
      have heq : {μ : (1 : Matrix (Fin 3) (Fin 3) ℝ).paretoSpectrum |
          (τOf J₀ hJ₀) μ = J₀} = {⟨1, hmem1⟩} := by ext μ; simp [τOf, huniq μ]
      rw [heq, Set.ncard_singleton]
    · rw [Set.ncard_eq_zero]
      ext μ; simp [τOf, hJJ]
  constructor
  · refine ⟨τOf {0} (producesPareto_one_fin_three (Finset.singleton_nonempty 0)), ?_⟩
    rw [detailedAssignedProfile_def]
    simp only [hcount]
    decide
  · refine ⟨τOf Finset.univ (producesPareto_one_fin_three Finset.univ_nonempty), ?_⟩
    rw [detailedAssignedProfile_def]
    simp only [hcount]
    decide

/-! ### 5. Spectral separability, intrinsic profiles, and finite-family assignment builder -/

/-- A matrix `A` is **spectrally separable** (Baillon–Seeger) if every Pareto eigenvalue `μ ∈ Π(A)`
has a unique producing support `J`. -/
def IsSpectrallySeparable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ μ ∈ A.paretoSpectrum, ∃! J : Finset (Fin n), A.ProducesPareto J μ

theorem isSpectrallySeparable_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    IsSpectrallySeparable A ↔
      ∀ μ ∈ A.paretoSpectrum, ∃! J : Finset (Fin n), A.ProducesPareto J μ := Iff.rfl

/-- For a spectrally separable matrix `A`, there is at most one assigned support map. -/
theorem subsingleton_assignedSupportMap_of_isSpectrallySeparable {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hsep : IsSpectrallySeparable A) :
    Subsingleton (AssignedSupportMap A) :=
  ⟨fun τ₁ τ₂ ↦ AssignedSupportMap.ext <| funext fun μ ↦ by
    obtain ⟨J, _, hJ_uniq⟩ := hsep μ.1 μ.2
    exact (hJ_uniq (τ₁ μ) (τ₁.producesPareto μ)).trans
      (hJ_uniq (τ₂ μ) (τ₂.producesPareto μ)).symm⟩

/-- When `A` is spectrally separable, `m_J(A, τ) = p_J(A)` for every assigned support map `τ` and
every support `J`. -/
theorem assignedCount_eq_ncard_paretoSupportSpectrum_of_isSpectrallySeparable {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hsep : IsSpectrallySeparable A) (τ : AssignedSupportMap A)
    (J : Finset (Fin n)) :
    assignedCount A τ J = (A.paretoSupportSpectrum J).ncard := by
  refine le_antisymm (assignedCount_le_ncard_paretoSupportSpectrum A τ J) ?_
  rw [assignedCount_def, ← Set.ncard_image_of_injective _ Subtype.val_injective]
  refine Set.ncard_le_ncard ?_ (Set.Finite.image _ (Set.toFinite _))
  intro μ hμ
  have hprod : A.ProducesPareto J μ := A.mem_paretoSupportSpectrum_iff.mp hμ
  have hmem : μ ∈ A.paretoSpectrum :=
    A.mem_paretoSpectrum_iff.mpr (A.isParetoEigenvalue_iff_exists_producesPareto.mpr ⟨J, hprod⟩)
  obtain ⟨K, _, hK_uniq⟩ := hsep μ hmem
  have hτJ : τ ⟨μ, hmem⟩ = J :=
    (hK_uniq (τ ⟨μ, hmem⟩) (τ.producesPareto ⟨μ, hmem⟩)).trans (hK_uniq J hprod).symm
  exact ⟨⟨μ, hmem⟩, hτJ, rfl⟩

/-- The **intrinsic detailed support profile** of `A : Matrix (Fin 3) (Fin 3) ℝ`, recording the
supportwise Pareto counts `(p_{0}, p_{1}, p_{2}; p_{0, 1}, p_{0, 2}, p_{1, 2}; p_{0, 1, 2})`. On
spectrally separable matrices, every assigned support map has this exact detailed profile. -/
def intrinsicDetailedProfile (A : Matrix (Fin 3) (Fin 3) ℝ) :
    ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  ((A.paretoSupportSpectrum {0}).ncard,
    (A.paretoSupportSpectrum {1}).ncard,
    (A.paretoSupportSpectrum {2}).ncard,
    (A.paretoSupportSpectrum {0, 1}).ncard,
    (A.paretoSupportSpectrum {0, 2}).ncard,
    (A.paretoSupportSpectrum {1, 2}).ncard,
    (A.paretoSupportSpectrum Finset.univ).ncard)

theorem intrinsicDetailedProfile_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    intrinsicDetailedProfile A =
      ((A.paretoSupportSpectrum {0}).ncard,
        (A.paretoSupportSpectrum {1}).ncard,
        (A.paretoSupportSpectrum {2}).ncard,
        (A.paretoSupportSpectrum {0, 1}).ncard,
        (A.paretoSupportSpectrum {0, 2}).ncard,
        (A.paretoSupportSpectrum {1, 2}).ncard,
        (A.paretoSupportSpectrum Finset.univ).ncard) := by rfl

/-- On a spectrally separable `3 × 3` matrix, every assigned support map has detailed profile equal
to `intrinsicDetailedProfile A`. -/
theorem detailedAssignedProfile_eq_intrinsicDetailedProfile {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hsep : IsSpectrallySeparable A) (τ : AssignedSupportMap A) :
    detailedAssignedProfile A τ = intrinsicDetailedProfile A := by
  simp [detailedAssignedProfile_def, intrinsicDetailedProfile_def,
    assignedCount_eq_ncard_paretoSupportSpectrum_of_isSpectrallySeparable hsep τ]

/-- Builder for an `AssignedSupportMap` from an injective family `val : κ → ℝ` of Pareto
eigenvalues exhausting `Π(A)` with prescribed producing supports `supp : κ → Finset (Fin n)`. -/
theorem exists_assignedSupportMap_of_injective_family {n : ℕ} {κ : Type*} [Fintype κ]
    {A : Matrix (Fin n) (Fin n) ℝ} (val : κ → ℝ) (supp : κ → Finset (Fin n))
    (hinj : Function.Injective val)
    (hprod : ∀ i : κ, A.ProducesPareto (supp i) (val i))
    (hexh : A.paretoSpectrum ⊆ Set.range val) :
    A.paretoSpectrum = Set.range val ∧
      A.paretoSpectrum.ncard = Fintype.card κ ∧
      ∃ τ : AssignedSupportMap A, ∀ J : Finset (Fin n),
        assignedCount A τ J = (Finset.univ.filter fun i : κ ↦ supp i = J).card := by
  have hrng_sub : Set.range val ⊆ A.paretoSpectrum := by
    rintro _ ⟨i, rfl⟩
    exact A.mem_paretoSpectrum_iff.mpr
      (A.isParetoEigenvalue_iff_exists_producesPareto.mpr ⟨supp i, hprod i⟩)
  have hspec_eq : A.paretoSpectrum = Set.range val := Set.Subset.antisymm hexh hrng_sub
  have hcard : A.paretoSpectrum.ncard = Fintype.card κ := by
    rw [hspec_eq, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card]
  let idx : A.paretoSpectrum → κ := fun μ ↦ (hexh μ.2).choose
  have hidx_spec : ∀ μ : A.paretoSpectrum, val (idx μ) = μ.1 := fun μ ↦ (hexh μ.2).choose_spec
  let e : κ ≃ A.paretoSpectrum :=
    { toFun := fun i ↦ ⟨val i, hrng_sub ⟨i, rfl⟩⟩
      invFun := idx
      left_inv := fun i ↦ hinj (hidx_spec ⟨val i, hrng_sub ⟨i, rfl⟩⟩)
      right_inv := fun μ ↦ Subtype.ext (hidx_spec μ) }
  let τ : AssignedSupportMap A :=
    { toFun := fun μ ↦ supp (idx μ)
      producesPareto' := fun μ ↦ hidx_spec μ ▸ hprod (idx μ) }
  refine ⟨hspec_eq, hcard, τ, fun J ↦ ?_⟩
  rw [assignedCount_def]
  have himg : e '' (↑(Finset.univ.filter fun i : κ ↦ supp i = J) : Set κ) =
      {μ : A.paretoSpectrum | τ μ = J} := by
    ext μ
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq]
    refine ⟨fun ⟨i, hi, hμ⟩ ↦ ?_, fun hμ ↦ ⟨idx μ, hμ, e.apply_symm_apply μ⟩⟩
    have hτe : τ (e i) = supp i := congrArg supp (hinj (hidx_spec (e i)))
    rwa [← hμ, hτe]
  rw [← himg, Set.ncard_image_of_injective _ e.injective, Set.ncard_coe_finset]

end Papers.arxiv_2607_23320
