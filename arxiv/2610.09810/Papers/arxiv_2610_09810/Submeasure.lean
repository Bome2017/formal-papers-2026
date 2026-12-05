module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacek Gulgowski, Paweł Sawicki,
   "Compactness in Combinatorial Banach Spaces and Beyond", arXiv:2610.09810,
   https://arxiv.org/abs/2610.09810v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jacek Gulgowski and Paweł Sawicki,
"Compactness in Combinatorial Banach Spaces and Beyond", arXiv:2610.09810 (v1),
https://arxiv.org/abs/2610.09810v1. Original paper copyright (c) 2026 Jacek Gulgowski and
Paweł Sawicki, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2610_09810/README.md.
-/

public import Mathlib.MeasureTheory.Measure.Count
public import Papers.arxiv_2610_09810.CombinatorialSpaces

/-!
# Submeasure Sequence Spaces and Combinatorial Submeasures

This module formalizes the submeasure sequence spaces `FIN(ϕ)` and `EXH(ϕ)` and the valid core and
submodular repair of Theorem 5 from Section 2.4 of Jacek Gulgowski and Paweł Sawicki,
*Compactness in Combinatorial Banach Spaces and Beyond* (`arXiv:2610.09810v1`,
`combinatorial_paper.tex`).

## Main declarations

* **Submeasure sequence spaces (§2.4)**: `IsSubmeasure`,
  `IsLSCSubmeasure`, `dominatedMeasures`,
  `IsNonPathological`, `submeasureExtNorm`,
  `MemSubmeasureFin`, and `MemSubmeasureExh`.
* **Combinatorial submeasures & Theorem 5**: `combSubmeasure`,
  `isNonPathological_combSubmeasure`,
  `combExtNorm_le_submeasureExtNorm`,
  `memCombExh_of_memSubmeasureExh`,
  `submeasureExtNorm_combSubmeasure_charSeq`,
  `submeasureExtNorm_combSubmeasure_eq_of_submodular`, and
  `memCombExh_iff_memSubmeasureExh_of_submodular`.

## Source correspondence

* `combinatorial_paper.tex` (`arXiv:2610.09810v1`), Section 2.4
  (lines 228–255, 270–281): submeasure spaces and Theorem 5 (`th:cominatorial:submeasure`).

## Formalization Notes

* Theorem 5 (`th:cominatorial:submeasure`, lines 270–281): `combSubmeasure ℱ` is non-pathological
  l.s.c. and satisfies
  `submeasureExtNorm (combSubmeasure ℱ) (charSeq C) = combExtNorm ℱ (charSeq C)` for all `C ⊆ ℕ`,
  and `submeasureExtNorm (combSubmeasure ℱ) = combExtNorm ℱ` holds globally when `combSubmeasure ℱ`
  is submodular; counterexamples without submodularity are proved in
  `Papers/arxiv_2610_09810/HarmonicSubmeasure.lean`.
-/

public section

open Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2610_09810

/-! ### Section 2: Submeasures and submeasure sequence spaces (§2.4) -/

section Submeasures

/-- A submeasure on `ℕ`: vanishes on `∅`, finite on singletons, monotone, and subadditive. -/
def IsSubmeasure (ϕ : Set ℕ → ℝ≥0∞) : Prop :=
  ϕ ∅ = 0 ∧ (∀ n : ℕ, ϕ {n} ≠ ⊤) ∧ (∀ ⦃C D : Set ℕ⦄, C ⊆ D → ϕ C ≤ ϕ D) ∧
    (∀ C D : Set ℕ, ϕ (C ∪ D) ≤ ϕ C + ϕ D)

theorem isSubmeasure_def (ϕ : Set ℕ → ℝ≥0∞) :
    IsSubmeasure ϕ ↔ ϕ ∅ = 0 ∧ (∀ n : ℕ, ϕ {n} ≠ ⊤) ∧ (∀ ⦃C D : Set ℕ⦄, C ⊆ D → ϕ C ≤ ϕ D) ∧
      (∀ C D : Set ℕ, ϕ (C ∪ D) ≤ ϕ C + ϕ D) := Iff.rfl

/-- Every finite subset of `ℕ` has finite value under a submeasure. -/
theorem IsSubmeasure.ne_top_of_finite {ϕ : Set ℕ → ℝ≥0∞} (hϕ : IsSubmeasure ϕ)
    {F : Set ℕ} (hF : F.Finite) : ϕ F ≠ ⊤ := by
  have hfinset : ∀ S : Finset ℕ, ϕ (S : Set ℕ) ≠ ⊤ := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => rw [Finset.coe_empty, hϕ.1]; exact ENNReal.zero_ne_top
    | @insert a s _ ih =>
      rw [Finset.coe_insert, ← Set.singleton_union]
      exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hϕ.2.1 a, ih⟩) (hϕ.2.2.2 {a} s)
  simpa [hF.coe_toFinset] using hfinset hF.toFinset

/-- Lower semicontinuity of a submeasure on `ℕ`: `ϕ(C) = lim_{n → ∞} ϕ(C ∩ {0, …, n})`. -/
def IsLSCSubmeasure (ϕ : Set ℕ → ℝ≥0∞) : Prop :=
  IsSubmeasure ϕ ∧ ∀ C : Set ℕ, Tendsto (fun n : ℕ ↦ ϕ (C ∩ Set.Iic n)) atTop (𝓝 (ϕ C))

theorem isLSCSubmeasure_def (ϕ : Set ℕ → ℝ≥0∞) :
    IsLSCSubmeasure ϕ ↔
      IsSubmeasure ϕ ∧ ∀ C : Set ℕ, Tendsto (fun n : ℕ ↦ ϕ (C ∩ Set.Iic n)) atTop (𝓝 (ϕ C)) :=
  Iff.rfl

/-- The set of measures on `ℕ` dominated by `ϕ`. -/
def dominatedMeasures (ϕ : Set ℕ → ℝ≥0∞) : Set (MeasureTheory.Measure ℕ) :=
  {μ | ∀ C : Set ℕ, μ C ≤ ϕ C}

@[simp, grind =]
theorem mem_dominatedMeasures_iff {ϕ : Set ℕ → ℝ≥0∞} {μ : MeasureTheory.Measure ℕ} :
    μ ∈ dominatedMeasures ϕ ↔ ∀ C : Set ℕ, μ C ≤ ϕ C := Iff.rfl

/-- Non-pathological lower semicontinuous submeasure: `ϕ(C) = sup_{μ ≤ ϕ} μ(C)` for all `C`. -/
def IsNonPathological (ϕ : Set ℕ → ℝ≥0∞) : Prop :=
  IsLSCSubmeasure ϕ ∧ ∀ C : Set ℕ, ϕ C = ⨆ μ ∈ dominatedMeasures ϕ, μ C

theorem isNonPathological_def (ϕ : Set ℕ → ℝ≥0∞) :
    IsNonPathological ϕ ↔
      IsLSCSubmeasure ϕ ∧ ∀ C : Set ℕ, ϕ C = ⨆ μ ∈ dominatedMeasures ϕ, μ C := Iff.rfl

/-- The extended submeasure norm `ϕ̂(x) = sup_{μ ∈ M_ϕ} ∑' n, μ({n}) |x_n|` on `ℕ → ℝ`. -/
noncomputable def submeasureExtNorm (ϕ : Set ℕ → ℝ≥0∞) (x : ℕ → ℝ) : ℝ≥0∞ :=
  ⨆ μ ∈ dominatedMeasures ϕ, ∑' n : ℕ, μ {n} * ‖x n‖ₑ

theorem submeasureExtNorm_def (ϕ : Set ℕ → ℝ≥0∞) (x : ℕ → ℝ) :
    submeasureExtNorm ϕ x = ⨆ μ ∈ dominatedMeasures ϕ, ∑' n : ℕ, μ {n} * ‖x n‖ₑ := by
  rfl

theorem tsum_le_submeasureExtNorm {ϕ : Set ℕ → ℝ≥0∞} {μ : MeasureTheory.Measure ℕ}
    (hμ : μ ∈ dominatedMeasures ϕ) (x : ℕ → ℝ) :
    (∑' n : ℕ, μ {n} * ‖x n‖ₑ) ≤ submeasureExtNorm ϕ x :=
  le_iSup₂ (f := fun μ _ ↦ ∑' n : ℕ, μ {n} * ‖x n‖ₑ) μ hμ

theorem submeasureExtNorm_le_iff {ϕ : Set ℕ → ℝ≥0∞} {x : ℕ → ℝ} {C : ℝ≥0∞} :
    submeasureExtNorm ϕ x ≤ C ↔ ∀ μ ∈ dominatedMeasures ϕ, (∑' n : ℕ, μ {n} * ‖x n‖ₑ) ≤ C := by
  simp only [submeasureExtNorm, iSup₂_le_iff]

@[simp]
theorem submeasureExtNorm_zero (ϕ : Set ℕ → ℝ≥0∞) : submeasureExtNorm ϕ 0 = 0 := by
  simp [submeasureExtNorm]

@[simp]
theorem submeasureExtNorm_neg (ϕ : Set ℕ → ℝ≥0∞) (x : ℕ → ℝ) :
    submeasureExtNorm ϕ (-x) = submeasureExtNorm ϕ x := by
  simp [submeasureExtNorm]

theorem submeasureExtNorm_smul (ϕ : Set ℕ → ℝ≥0∞) (c : ℝ) (x : ℕ → ℝ) :
    submeasureExtNorm ϕ (c • x) = ‖c‖ₑ * submeasureExtNorm ϕ x := by
  simp only [submeasureExtNorm, Pi.smul_apply, smul_eq_mul, eNorm_mul]
  have hmul (μ : MeasureTheory.Measure ℕ) :
      (∑' n : ℕ, μ {n} * (‖c‖ₑ * ‖x n‖ₑ)) = ‖c‖ₑ * ∑' n : ℕ, μ {n} * ‖x n‖ₑ := by
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun n ↦ mul_left_comm _ _ _
  simp_rw [hmul, ENNReal.mul_iSup]

theorem submeasureExtNorm_add_le (ϕ : Set ℕ → ℝ≥0∞) (x y : ℕ → ℝ) :
    submeasureExtNorm ϕ (x + y) ≤ submeasureExtNorm ϕ x + submeasureExtNorm ϕ y := by
  refine submeasureExtNorm_le_iff.2 fun μ hμ ↦ ?_
  have hpt (n : ℕ) : μ {n} * ‖x n + y n‖ₑ ≤ μ {n} * ‖x n‖ₑ + μ {n} * ‖y n‖ₑ := by
    rw [← mul_add]; exact mul_le_mul_right (eNorm_add_le _ _) _
  calc ∑' n : ℕ, μ {n} * ‖x n + y n‖ₑ
      ≤ ∑' n : ℕ, (μ {n} * ‖x n‖ₑ + μ {n} * ‖y n‖ₑ) := tsum_le_tsum hpt
    _ = (∑' n : ℕ, μ {n} * ‖x n‖ₑ) + ∑' n : ℕ, μ {n} * ‖y n‖ₑ :=
        CompleteLattice.summable.tsum_add CompleteLattice.summable
    _ ≤ submeasureExtNorm ϕ x + submeasureExtNorm ϕ y :=
        add_le_add (tsum_le_submeasureExtNorm hμ x) (tsum_le_submeasureExtNorm hμ y)

theorem submeasureExtNorm_mono_enorm (ϕ : Set ℕ → ℝ≥0∞) {x y : ℕ → ℝ}
    (hxy : ∀ n, ‖x n‖ₑ ≤ ‖y n‖ₑ) : submeasureExtNorm ϕ x ≤ submeasureExtNorm ϕ y :=
  submeasureExtNorm_le_iff.2 fun _ hμ ↦
    (tsum_le_tsum fun n ↦ mul_le_mul_right (hxy n) _).trans (tsum_le_submeasureExtNorm hμ y)

theorem submeasureExtNorm_indicator_le (ϕ : Set ℕ → ℝ≥0∞) (S : Set ℕ) (x : ℕ → ℝ) :
    submeasureExtNorm ϕ (S.indicator x) ≤ submeasureExtNorm ϕ x :=
  submeasureExtNorm_mono_enorm ϕ fun n ↦ by
    classical
    by_cases hn : n ∈ S <;> simp [hn]

/-- Membership in `FIN(ϕ)`: sequences with finite extended submeasure norm. -/
def MemSubmeasureFin (ϕ : Set ℕ → ℝ≥0∞) (x : ℕ → ℝ) : Prop := submeasureExtNorm ϕ x < ⊤

theorem memSubmeasureFin_def (ϕ : Set ℕ → ℝ≥0∞) (x : ℕ → ℝ) :
    MemSubmeasureFin ϕ x ↔ submeasureExtNorm ϕ x < ⊤ := Iff.rfl

/-- Membership in `EXH(ϕ)`: sequences whose tail submeasure norms converge to `0`. -/
def MemSubmeasureExh (ϕ : Set ℕ → ℝ≥0∞) (x : ℕ → ℝ) : Prop :=
  Tendsto (fun n : ℕ ↦ submeasureExtNorm ϕ ((Set.Ici (n + 1)).indicator x)) atTop (𝓝 0)

theorem memSubmeasureExh_def (ϕ : Set ℕ → ℝ≥0∞) (x : ℕ → ℝ) :
    MemSubmeasureExh ϕ x ↔
      Tendsto (fun n : ℕ ↦ submeasureExtNorm ϕ ((Set.Ici (n + 1)).indicator x)) atTop (𝓝 0) :=
  Iff.rfl

private theorem seq_eq_indicator_Iic_add_Ici (N : ℕ) (x : ℕ → ℝ) :
    x = (Set.Iic N).indicator x + (Set.Ici (N + 1)).indicator x := by
  ext k
  classical
  by_cases hk : k ≤ N
  · have hk' : ¬ N + 1 ≤ k := by omega
    simp [Set.indicator_of_mem, Set.indicator_of_notMem, hk, hk']
  · have hk' : N + 1 ≤ k := by omega
    simp [Set.indicator_of_mem, Set.indicator_of_notMem, hk, hk']

/-- For any submeasure `ϕ`, every sequence in `EXH(ϕ)` belongs to `FIN(ϕ)`. -/
theorem MemSubmeasureExh.memSubmeasureFin {ϕ : Set ℕ → ℝ≥0∞} (hϕ : IsSubmeasure ϕ)
    {x : ℕ → ℝ} (hx : MemSubmeasureExh ϕ x) : MemSubmeasureFin ϕ x := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hx (Iio_mem_nhds zero_lt_one))
  have htail : submeasureExtNorm ϕ ((Set.Ici (N + 1)).indicator x) < ⊤ :=
    (hN N le_rfl).trans ENNReal.one_lt_top
  have hpref_lt : submeasureExtNorm ϕ ((Set.Iic N).indicator x) < ⊤ := by
    have hbd : submeasureExtNorm ϕ ((Set.Iic N).indicator x) ≤
        ∑ n ∈ Finset.range (N + 1), ϕ {n} * ‖x n‖ₑ := by
      refine submeasureExtNorm_le_iff.2 fun μ hμ ↦ ?_
      have htsum : (∑' n : ℕ, μ {n} * ‖(Set.Iic N).indicator x n‖ₑ) =
          ∑ n ∈ Finset.range (N + 1), μ {n} * ‖x n‖ₑ := by
        rw [tsum_eq_sum (s := Finset.range (N + 1))]
        · exact Finset.sum_congr rfl fun n hn ↦ by
            rw [Set.indicator_of_mem (Nat.le_of_lt_succ (Finset.mem_range.1 hn))]
        · intro n hn
          have hnot : n ∉ Set.Iic N := fun h ↦ hn (Finset.mem_range.2 (Nat.lt_succ_of_le h))
          rw [Set.indicator_of_notMem hnot, eNorm_zero, mul_zero]
      exact htsum ▸ Finset.sum_le_sum fun n _ ↦ mul_le_mul_left (hμ {n}) _
    exact hbd.trans_lt (ENNReal.sum_lt_top.2 fun n _ ↦
      ENNReal.mul_lt_top (lt_top_iff_ne_top.2 (hϕ.2.1 n)) eNorm_lt_top)
  rw [memSubmeasureFin_def, seq_eq_indicator_Iic_add_Ici N x]
  exact (submeasureExtNorm_add_le ϕ _ _).trans_lt (ENNReal.add_lt_top.2 ⟨hpref_lt, htail⟩)

end Submeasures


/-! ### Section 5: Combinatorial submeasures, submodular repair, and counterexamples (Theorem 5) -/

section Theorem5

/-- The combinatorial submeasure `Φ_ℱ(C) = sup_{F ∈ ℱ} |C ∩ F|` induced by `ℱ`. -/
noncomputable def combSubmeasure (ℱ : CoveringFamily) (C : Set ℕ) : ℝ≥0∞ :=
  ⨆ F : ℱ, (C ∩ F.1).encard

theorem combSubmeasure_def (ℱ : CoveringFamily) (C : Set ℕ) :
    combSubmeasure ℱ C = ⨆ F : ℱ, ((C ∩ F.1).encard : ℝ≥0∞) := by rfl

private noncomputable def restrictingMeasure (F : Set ℕ) : MeasureTheory.Measure ℕ :=
  MeasureTheory.Measure.count.restrict F

private theorem restrictingMeasure_apply (F C : Set ℕ) :
    restrictingMeasure F C = (C ∩ F).encard := by
  rw [restrictingMeasure, MeasureTheory.Measure.restrict_apply .of_discrete,
    MeasureTheory.Measure.count_apply .of_discrete]

private theorem restrictingMeasure_singleton_of_mem {F : Set ℕ} {n : ℕ} (hn : n ∈ F) :
    restrictingMeasure F {n} = 1 := by
  rw [restrictingMeasure_apply]
  have h : ({n} ∩ F : Set ℕ) = {n} := by simp [hn]
  rw [h, Set.encard_singleton, ENat.toENNReal_one]

private theorem restrictingMeasure_singleton_of_notMem {F : Set ℕ} {n : ℕ} (hn : n ∉ F) :
    restrictingMeasure F {n} = 0 := by
  rw [restrictingMeasure_apply]
  have h : ({n} ∩ F : Set ℕ) = ∅ := by simp [hn]
  rw [h, Set.encard_empty, ENat.toENNReal_zero]

/-- For every covering family `ℱ`, `combSubmeasure ℱ` is a non-pathological l.s.c. submeasure. -/
theorem isNonPathological_combSubmeasure (ℱ : CoveringFamily) :
    IsNonPathological (combSubmeasure ℱ) := by
  have hsub : IsSubmeasure (combSubmeasure ℱ) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [combSubmeasure]
    · intro n
      have hle : combSubmeasure ℱ {n} ≤ 1 := iSup_le fun F ↦
        (ENat.toENNReal_mono (Set.encard_le_encard Set.inter_subset_left)).trans_eq (by simp)
      exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
    · intro C D hCD
      refine iSup_le fun F ↦ le_trans ?_ (le_iSup (fun G : ℱ ↦ ((D ∩ G.1).encard : ℝ≥0∞)) F)
      exact ENat.toENNReal_mono (Set.encard_le_encard (Set.inter_subset_inter_left F.1 hCD))
    · intro C D
      refine iSup_le fun F ↦ ?_
      have hle : ((C ∪ D) ∩ F.1).encard ≤ (C ∩ F.1).encard + (D ∩ F.1).encard := by
        rw [Set.union_inter_distrib_right]; exact Set.encard_union_le _ _
      calc (((C ∪ D) ∩ F.1).encard : ℝ≥0∞)
          ≤ ((C ∩ F.1).encard : ℝ≥0∞) + ((D ∩ F.1).encard : ℝ≥0∞) := by
            rw [← ENat.toENNReal_add]; exact ENat.toENNReal_mono hle
        _ ≤ combSubmeasure ℱ C + combSubmeasure ℱ D :=
            add_le_add (le_iSup (fun G : ℱ ↦ ((C ∩ G.1).encard : ℝ≥0∞)) F)
              (le_iSup (fun G : ℱ ↦ ((D ∩ G.1).encard : ℝ≥0∞)) F)
  have hlsc : IsLSCSubmeasure (combSubmeasure ℱ) := by
    refine ⟨hsub, fun C ↦ ?_⟩
    have hmono : Monotone fun n : ℕ ↦ combSubmeasure ℱ (C ∩ Set.Iic n) :=
      fun _ _ hmn ↦ hsub.2.2.1 (Set.inter_subset_inter_right C (Set.Iic_subset_Iic.2 hmn))
    have hsup : ⨆ n : ℕ, combSubmeasure ℱ (C ∩ Set.Iic n) = combSubmeasure ℱ C := by
      refine le_antisymm (iSup_le fun n ↦ hsub.2.2.1 Set.inter_subset_left) (iSup_le fun F ↦ ?_)
      let N : ℕ := (ℱ.finite_of_mem F.2).toFinset.sup id
      have heq : (C ∩ Set.Iic N) ∩ F.1 = C ∩ F.1 := by
        ext k
        exact ⟨fun ⟨⟨hkC, _⟩, hkF⟩ ↦ ⟨hkC, hkF⟩, fun ⟨hkC, hkF⟩ ↦
          ⟨⟨hkC, Finset.le_sup (f := id) ((ℱ.finite_of_mem F.2).mem_toFinset.2 hkF)⟩, hkF⟩⟩
      calc ((C ∩ F.1).encard : ℝ≥0∞)
          = (((C ∩ Set.Iic N) ∩ F.1).encard : ℝ≥0∞) := by rw [heq]
        _ ≤ combSubmeasure ℱ (C ∩ Set.Iic N) :=
            le_iSup (fun G : ℱ ↦ (((C ∩ Set.Iic N) ∩ G.1).encard : ℝ≥0∞)) F
        _ ≤ ⨆ n : ℕ, combSubmeasure ℱ (C ∩ Set.Iic n) :=
            le_iSup (fun n : ℕ ↦ combSubmeasure ℱ (C ∩ Set.Iic n)) N
    exact hsup ▸ tendsto_atTop_iSup hmono
  refine ⟨hlsc, fun C ↦ le_antisymm (iSup_le fun F ↦ ?_) (iSup₂_le fun μ hμ ↦ hμ C)⟩
  have hmem : restrictingMeasure F.1 ∈ dominatedMeasures (combSubmeasure ℱ) := fun D ↦ by
    rw [restrictingMeasure_apply]
    exact le_iSup (fun G : ℱ ↦ ((D ∩ G.1).encard : ℝ≥0∞)) F
  calc ((C ∩ F.1).encard : ℝ≥0∞)
      = restrictingMeasure F.1 C := (restrictingMeasure_apply F.1 C).symm
    _ ≤ ⨆ μ ∈ dominatedMeasures (combSubmeasure ℱ), μ C :=
        le_iSup₂ (f := fun μ _ ↦ μ C) (restrictingMeasure F.1) hmem

/-- Always `‖x‖_ℱ ≤ Φ̂_ℱ(x)`. -/
theorem combExtNorm_le_submeasureExtNorm (ℱ : CoveringFamily) (x : ℕ → ℝ) :
    combExtNorm ℱ x ≤ submeasureExtNorm (combSubmeasure ℱ) x := by
  refine combExtNorm_le_iff.2 fun F ↦ ?_
  have hmem : restrictingMeasure F.1 ∈ dominatedMeasures (combSubmeasure ℱ) := fun D ↦ by
    rw [restrictingMeasure_apply]
    exact le_iSup (fun G : ℱ ↦ ((D ∩ G.1).encard : ℝ≥0∞)) F
  have htsum : (∑ k ∈ (ℱ.finite_of_mem F.2).toFinset, ‖x k‖ₑ) =
      ∑' n : ℕ, restrictingMeasure F.1 {n} * ‖x n‖ₑ := by
    rw [tsum_eq_sum (s := (ℱ.finite_of_mem F.2).toFinset)]
    · exact Finset.sum_congr rfl fun n hn ↦ by
        rw [restrictingMeasure_singleton_of_mem ((ℱ.finite_of_mem F.2).mem_toFinset.1 hn), one_mul]
    · intro n hn
      have hnot : n ∉ F.1 := fun h ↦ hn ((ℱ.finite_of_mem F.2).mem_toFinset.2 h)
      rw [restrictingMeasure_singleton_of_notMem hnot, zero_mul]
  exact htsum ▸ tsum_le_submeasureExtNorm hmem x

/-- Exhaustion in `Φ_ℱ` implies exhaustion in `ℱ`. -/
theorem memCombExh_of_memSubmeasureExh (ℱ : CoveringFamily) {x : ℕ → ℝ}
    (hx : MemSubmeasureExh (combSubmeasure ℱ) x) : MemCombExh ℱ x := by
  rw [memCombExh_def]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hx (fun _ ↦ zero_le) fun n ↦
    combExtNorm_le_submeasureExtNorm ℱ ((Set.Ici (n + 1)).indicator x)

private theorem combExtNorm_charSeq_eq_combSubmeasure (ℱ : CoveringFamily) (C : Set ℕ) :
    combExtNorm ℱ (charSeq C) = combSubmeasure ℱ C := by
  classical
  have hF (F : ℱ) : (∑ k ∈ (ℱ.finite_of_mem F.2).toFinset, ‖charSeq C k‖ₑ) =
      ((C ∩ F.1).encard : ℝ≥0∞) := by
    let s := (ℱ.finite_of_mem F.2).toFinset
    have hcf : (s.filter (· ∈ C) : Set ℕ) = C ∩ F.1 := by
      ext k; simp [s, Set.Finite.mem_toFinset, and_comm]
    calc ∑ k ∈ s, ‖charSeq C k‖ₑ
        = ∑ k ∈ s, (if k ∈ C then (1 : ℝ≥0∞) else 0) :=
          Finset.sum_congr rfl fun k _ ↦ by by_cases hk : k ∈ C <;> simp [hk]
      _ = ((s.filter (· ∈ C)).card : ℝ≥0∞) := by simp
      _ = ((C ∩ F.1).encard : ℝ≥0∞) := by
          rw [← ENat.toENNReal_coe, ← Set.encard_coe_eq_coe_finsetCard, hcf]
  rw [combExtNorm_def, combSubmeasure]
  exact iSup_congr hF

/-- On characteristic sequences `charSeq C`, `submeasureExtNorm (combSubmeasure ℱ)` agrees with
`combExtNorm ℱ`. -/
theorem submeasureExtNorm_combSubmeasure_charSeq (ℱ : CoveringFamily) (C : Set ℕ) :
    submeasureExtNorm (combSubmeasure ℱ) (charSeq C) = combExtNorm ℱ (charSeq C) := by
  refine le_antisymm ?_ (combExtNorm_le_submeasureExtNorm ℱ (charSeq C))
  rw [combExtNorm_charSeq_eq_combSubmeasure]
  refine submeasureExtNorm_le_iff.2 fun μ hμ ↦ ?_
  have htsum : (∑' n : ℕ, μ {n} * ‖charSeq C n‖ₑ) ≤ μ C := by
    rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun N ↦ ?_
    classical
    calc ∑ n ∈ Finset.range N, μ {n} * ‖charSeq C n‖ₑ
        ≤ ∑ n ∈ (Finset.range N).filter (· ∈ C), μ {n} := by
          rw [Finset.sum_filter]
          exact Finset.sum_le_sum fun n _ ↦ by by_cases hn : n ∈ C <;> simp [hn]
      _ = μ (((Finset.range N).filter (· ∈ C) : Finset ℕ) : Set ℕ) :=
          MeasureTheory.sum_measure_singleton
      _ ≤ μ C := MeasureTheory.measure_mono fun n hn ↦ by
          simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range] at hn; exact hn.2
  exact htsum.trans (hμ C)

/-! #### Submodular repair of Theorem 5 -/

private theorem combSubmeasure_finset_eq_card_iff (ℱ : CoveringFamily) (I : Finset ℕ) :
    combSubmeasure ℱ (I : Set ℕ) = I.card ↔ (I : Set ℕ) ∈ hereditaryClosure ℱ := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos I.card with h0 | hpos
    · rw [Finset.card_eq_zero.1 h0, Finset.coe_empty]
      exact empty_mem_of_isHereditary (isHereditary_hereditaryClosure ℱ)
    · by_contra hnot
      have hlt : ∀ F : ℱ, (((I : Set ℕ) ∩ F.1).encard : ℝ≥0∞) ≤ ((I.card - 1 : ℕ) : ℝ≥0∞) :=
        fun F ↦ by
          have hfin : ((I : Set ℕ) ∩ F.1).Finite := I.finite_toSet.subset Set.inter_subset_left
          obtain ⟨m, hm⟩ := hfin.exists_encard_eq_coe
          have hmle : m ≤ I.card := by
            have := Set.encard_le_encard (Set.inter_subset_left : (I : Set ℕ) ∩ F.1 ⊆ I)
            rw [hm, Set.encard_coe_eq_coe_finsetCard] at this
            exact_mod_cast this
          have hmne : m ≠ I.card := fun heq ↦ by
            have hinter : (I : Set ℕ) ∩ F.1 = I :=
              hfin.eq_of_subset_of_encard_le Set.inter_subset_left
                (by rw [hm, heq, Set.encard_coe_eq_coe_finsetCard])
            exact hnot (mem_hereditaryClosure_iff.2 ⟨F.1, F.2, hinter ▸ Set.inter_subset_right⟩)
          rw [hm]; exact_mod_cast (show m ≤ I.card - 1 by omega)
      have hsup : combSubmeasure ℱ (I : Set ℕ) ≤ ((I.card - 1 : ℕ) : ℝ≥0∞) := iSup_le hlt
      rw [h] at hsup
      have hnat : I.card ≤ I.card - 1 := by exact_mod_cast hsup
      omega
  · intro h
    obtain ⟨F, hF, hIF⟩ := mem_hereditaryClosure_iff.1 h
    refine le_antisymm (iSup_le fun G ↦ ?_) ?_
    · exact (ENat.toENNReal_mono (Set.encard_le_encard Set.inter_subset_left)).trans_eq (by simp)
    · calc (I.card : ℝ≥0∞) = ((I : Set ℕ).encard : ℝ≥0∞) := by simp
        _ = (((I : Set ℕ) ∩ F).encard : ℝ≥0∞) := by rw [Set.inter_eq_left.2 hIF]
        _ ≤ combSubmeasure ℱ (I : Set ℕ) :=
            le_iSup (fun G : ℱ ↦ (((I : Set ℕ) ∩ G.1).encard : ℝ≥0∞)) ⟨F, hF⟩

private theorem combSubmeasure_eq_of_maximal_submodular {ℱ : CoveringFamily}
    (hsub : ∀ A B : Set ℕ,
      combSubmeasure ℱ (A ∪ B) + combSubmeasure ℱ (A ∩ B) ≤
        combSubmeasure ℱ A + combSubmeasure ℱ B)
    {C G : Finset ℕ} (hGC : G ⊆ C) (hG : (G : Set ℕ) ∈ hereditaryClosure ℱ)
    (hmax : ∀ e ∈ C \ G, (insert e G : Set ℕ) ∉ hereditaryClosure ℱ) :
    combSubmeasure ℱ (C : Set ℕ) = G.card := by
  have hPhi_fin (S : Finset ℕ) : combSubmeasure ℱ (S : Set ℕ) ≠ ⊤ :=
    (isNonPathological_combSubmeasure ℱ).1.1.ne_top_of_finite S.finite_toSet
  have hGeq : combSubmeasure ℱ (G : Set ℕ) = G.card :=
    (combSubmeasure_finset_eq_card_iff ℱ G).2 hG
  have hstep :
      ∀ e ∈ C \ G, combSubmeasure ℱ (insert e G : Set ℕ) = combSubmeasure ℱ (G : Set ℕ) := by
    intro e he
    have heG : e ∉ G := (Finset.mem_sdiff.1 he).2
    have hge : combSubmeasure ℱ (G : Set ℕ) ≤ combSubmeasure ℱ ((insert e G : Finset ℕ) : Set ℕ) :=
      (isNonPathological_combSubmeasure ℱ).1.1.2.2.1
        (Finset.coe_subset.2 (Finset.subset_insert e G))
    have hle : combSubmeasure ℱ ((insert e G : Finset ℕ) : Set ℕ) ≤ G.card := by
      refine iSup_le fun F ↦ ?_
      have hfin : (((insert e G : Finset ℕ) : Set ℕ) ∩ F.1).Finite :=
        (insert e G).finite_toSet.subset Set.inter_subset_left
      obtain ⟨m, hm⟩ := hfin.exists_encard_eq_coe
      have hmle : m ≤ (insert e G).card := by
        have := Set.encard_le_encard
          (Set.inter_subset_left : ((insert e G : Finset ℕ) : Set ℕ) ∩ F.1 ⊆ _)
        rw [hm, Set.encard_coe_eq_coe_finsetCard] at this
        exact_mod_cast this
      have hmne : m ≠ (insert e G).card := fun heq ↦ by
        have hinter : ((insert e G : Finset ℕ) : Set ℕ) ∩ F.1 = insert e G :=
          hfin.eq_of_subset_of_encard_le Set.inter_subset_left
            (by rw [hm, heq, Set.encard_coe_eq_coe_finsetCard])
        have hmem : (insert e G : Set ℕ) ∈ hereditaryClosure ℱ := by
          rw [← Finset.coe_insert]
          exact mem_hereditaryClosure_iff.2 ⟨F.1, F.2, hinter ▸ Set.inter_subset_right⟩
        exact hmax e he hmem
      rw [Finset.card_insert_of_notMem heG] at hmle hmne
      rw [hm]; exact_mod_cast (show m ≤ G.card by omega)
    rw [Finset.coe_insert] at hge hle
    exact le_antisymm (hle.trans_eq hGeq.symm) hge
  have hind : ∀ S : Finset ℕ, S ⊆ C \ G →
      combSubmeasure ℱ ((G ∪ S : Finset ℕ) : Set ℕ) = combSubmeasure ℱ (G : Set ℕ) := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => simp
    | @insert e S heS ih =>
      have heCG : e ∈ C \ G := hS (Finset.mem_insert_self e S)
      have hSCG : S ⊆ C \ G := (Finset.subset_insert e S).trans hS
      have hSub := hsub ((G ∪ S : Finset ℕ) : Set ℕ) ((insert e G : Finset ℕ) : Set ℕ)
      have hunion : ((G ∪ S : Finset ℕ) : Set ℕ) ∪ ((insert e G : Finset ℕ) : Set ℕ) =
          ((G ∪ insert e S : Finset ℕ) : Set ℕ) := by
        ext k; simp only [Set.mem_union, Finset.mem_coe, Finset.mem_union, Finset.mem_insert]; tauto
      have hinter : ((G ∪ S : Finset ℕ) : Set ℕ) ∩ ((insert e G : Finset ℕ) : Set ℕ) =
          (G : Set ℕ) := by
        ext k; simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_union, Finset.mem_insert]
        exact ⟨by
          rintro ⟨hk1 | hk2, rfl | hk3⟩
          · exact hk1
          · exact hk3
          · exact (heS hk2).elim
          · exact hk3,
          fun hk ↦ ⟨Or.inl hk, Or.inr hk⟩⟩
      rw [hunion, hinter, ih hSCG, Finset.coe_insert, hstep e heCG] at hSub
      exact le_antisymm ((ENNReal.add_le_add_iff_right (hPhi_fin G)).1 hSub)
        ((isNonPathological_combSubmeasure ℱ).1.1.2.2.1
          (Finset.coe_subset.2 Finset.subset_union_left))
  rw [← Finset.union_sdiff_of_subset hGC, hind (C \ G) Finset.Subset.rfl, hGeq]

private theorem exists_hereditary_chain_eq_combSubmeasure {ℱ : CoveringFamily}
    (hsub : ∀ A B : Set ℕ,
      combSubmeasure ℱ (A ∪ B) + combSubmeasure ℱ (A ∩ B) ≤
        combSubmeasure ℱ A + combSubmeasure ℱ B)
    (m : ℕ) (C : Fin m → Finset ℕ) (hC : Monotone C) :
    ∃ G : Finset ℕ, (G : Set ℕ) ∈ hereditaryClosure ℱ ∧
      (m = 0 → G = ∅) ∧ (∀ hm : 0 < m, G ⊆ C ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) ∧
      ∀ i : Fin m, (((C i ∩ G : Finset ℕ).card : ℝ≥0∞) = combSubmeasure ℱ (C i : Set ℕ)) := by
  induction m with
  | zero =>
    exact ⟨∅, by simpa using empty_mem_of_isHereditary (isHereditary_hereditaryClosure ℱ),
      fun _ ↦ rfl, fun h ↦ (Nat.not_lt_zero 0 h).elim, fun i ↦ Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨G₀, hG₀, hG₀zero, hG₀sub, hG₀eq⟩ :=
      ih (fun i ↦ C i.castSucc) (fun _ _ hij ↦ hC (Fin.castSucc_le_castSucc_iff.2 hij))
    have hG₀_in : G₀ ⊆ C (Fin.last m) := by
      cases m with
      | zero => rw [hG₀zero rfl]; exact Finset.empty_subset _
      | succ m' => exact (hG₀sub (Nat.succ_pos m')).trans (hC (Fin.le_last _))
    classical
    let 𝒜 : Finset (Finset ℕ) :=
      (C (Fin.last m)).powerset.filter fun H ↦ G₀ ⊆ H ∧ (H : Set ℕ) ∈ hereditaryClosure ℱ
    have h𝒜ne : 𝒜.Nonempty := ⟨G₀, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hG₀_in,
      Finset.Subset.rfl, hG₀⟩⟩
    obtain ⟨G, hGmem, hGmax⟩ := 𝒜.exists_max_image Finset.card h𝒜ne
    have hGfilt := Finset.mem_filter.1 hGmem
    have hGC : G ⊆ C (Fin.last m) := Finset.mem_powerset.1 hGfilt.1
    have hG₀G : G₀ ⊆ G := hGfilt.2.1
    have hGher : (G : Set ℕ) ∈ hereditaryClosure ℱ := hGfilt.2.2
    refine ⟨G, hGher, fun h ↦ absurd h (Nat.succ_ne_zero m), fun _ ↦ hGC, fun i ↦ ?_⟩
    cases i using Fin.lastCases with
    | last =>
      rw [Finset.inter_eq_right.2 hGC]
      refine (combSubmeasure_eq_of_maximal_submodular hsub hGC hGher fun e he hins ↦ ?_).symm
      have heC : e ∈ C (Fin.last m) := (Finset.mem_sdiff.1 he).1
      have heG : e ∉ G := (Finset.mem_sdiff.1 he).2
      have hcard := hGmax (insert e G) (Finset.mem_filter.2
        ⟨Finset.mem_powerset.2 (Finset.insert_subset_iff.2 ⟨heC, hGC⟩),
          hG₀G.trans (Finset.subset_insert e G), by simpa using hins⟩)
      rw [Finset.card_insert_of_notMem heG] at hcard
      omega
    | cast j =>
      have hj_le : combSubmeasure ℱ (C j.castSucc : Set ℕ) ≤
          ((C j.castSucc ∩ G : Finset ℕ).card : ℝ≥0∞) :=
        hG₀eq j ▸ Nat.cast_le.2 (Finset.card_le_card (Finset.inter_subset_inter_left hG₀G))
      have hj_ge : ((C j.castSucc ∩ G : Finset ℕ).card : ℝ≥0∞) ≤
          combSubmeasure ℱ (C j.castSucc : Set ℕ) := by
        have hher : ((C j.castSucc ∩ G : Finset ℕ) : Set ℕ) ∈ hereditaryClosure ℱ :=
          (isHereditary_def _).1 (isHereditary_hereditaryClosure ℱ) hGher
            (Finset.coe_subset.2 Finset.inter_subset_right)
        rw [← (combSubmeasure_finset_eq_card_iff ℱ (C j.castSucc ∩ G)).2 hher]
        exact (isNonPathological_combSubmeasure ℱ).1.1.2.2.1
          (Finset.coe_subset.2 Finset.inter_subset_left)
      exact le_antisymm hj_ge hj_le

private theorem finset_sum_Ico_sub_f (f : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    ∑ i ∈ Finset.Ico a b, (f i - f (i + 1)) = f a - f b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hak ih =>
    rw [Finset.sum_Ico_succ_top hak, ih]
    ring

private theorem finset_sum_le_combExtNorm_of_submodular {ℱ : CoveringFamily}
    (hsub : ∀ A B : Set ℕ,
      combSubmeasure ℱ (A ∪ B) + combSubmeasure ℱ (A ∩ B) ≤
        combSubmeasure ℱ A + combSubmeasure ℱ B)
    {μ : MeasureTheory.Measure ℕ} (hμ : μ ∈ dominatedMeasures (combSubmeasure ℱ))
    (x : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range N, μ {n} * ‖x n‖ₑ ≤ combExtNorm ℱ x := by
  classical
  let S : Finset ℕ := Finset.range N
  let V : Finset ℝ := (S.image fun n ↦ |x n|).erase 0
  let m : ℕ := V.card
  let a : Fin m ↪o ℝ := V.orderEmbOfFin rfl
  have ha_pos (j : Fin m) : 0 < a j := by
    have hmem : a j ∈ V := V.orderEmbOfFin_mem rfl j
    obtain ⟨n, _, hn⟩ := Finset.mem_image.1 (Finset.mem_of_mem_erase hmem)
    have hne : a j ≠ 0 := Finset.ne_of_mem_erase hmem
    exact lt_of_le_of_ne (hn ▸ abs_nonneg (x n)) hne.symm
  let d : Fin m → ℝ := fun k ↦ a k.rev
  have hd_anti : StrictAnti d := fun k₁ k₂ hk ↦ a.strictMono (Fin.rev_lt_rev.2 hk)
  let C : Fin m → Finset ℕ := fun k ↦ S.filter fun n ↦ d k ≤ |x n|
  have hC_mono : Monotone C := fun k₁ k₂ hk n hn ↦
    Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hn).1, (hd_anti.antitone hk).trans
      (Finset.mem_filter.1 hn).2⟩
  let f : ℕ → ℝ := fun i ↦ if h : i < m then d ⟨i, h⟩ else 0
  let δ : Fin m → ℝ := fun k ↦ f k.1 - f (k.1 + 1)
  have hfk (k : Fin m) : f k.1 = d k := dite_eq_left k.2
  have hfm : f m = 0 := dite_eq_right (lt_irrefl m)
  have hδ_nonneg (k : Fin m) : 0 ≤ δ k := by
    change 0 ≤ f k.1 - f (k.1 + 1)
    rw [hfk k]
    by_cases hk1 : k.1 + 1 < m
    · have hf1 : f (k.1 + 1) = d ⟨k.1 + 1, hk1⟩ := dite_eq_left hk1
      rw [hf1]
      exact sub_nonneg.2 (hd_anti.antitone (Fin.le_def.2 (Nat.le_succ k.1)))
    · have hf1 : f (k.1 + 1) = 0 := dite_eq_right hk1
      rw [hf1, sub_zero]
      exact (ha_pos k.rev).le
  have hlayer (n : ℕ) (hn : n ∈ S) :
      |x n| = ∑ k : Fin m, if n ∈ C k then δ k else 0 := by
    by_cases h0 : |x n| = 0
    · rw [h0]; symm
      refine Finset.sum_eq_zero fun k _ ↦ ite_eq_right (fun hk ↦ ?_)
      have hdk : d k ≤ |x n| := (Finset.mem_filter.1 hk).2
      linarith [ha_pos k.rev]
    · have hmemV : |x n| ∈ V :=
        Finset.mem_erase.2 ⟨h0, Finset.mem_image.2 ⟨n, hn, rfl⟩⟩
      have hrange : |x n| ∈ Set.range a := by rwa [Finset.range_orderEmbOfFin]
      obtain ⟨j, hj⟩ := hrange
      let k₀ : Fin m := j.rev
      have hk₀ : d k₀ = |x n| := by simp [d, k₀, hj]
      have hmem_iff (k : Fin m) : n ∈ C k ↔ k₀ ≤ k := by
        simp only [C, Finset.mem_filter, hn, true_and, ← hk₀]
        exact ⟨fun h ↦ by by_contra hlt; exact (hd_anti (not_le.1 hlt)).not_ge h,
          fun h ↦ hd_anti.antitone h⟩
      calc |x n| = f k₀.1 - f m := by rw [hfk k₀, hfm, sub_zero, hk₀]
        _ = ∑ i ∈ Finset.Ico k₀.1 m, (f i - f (i + 1)) :=
            (finset_sum_Ico_sub_f f k₀.1 m k₀.2.le).symm
        _ = ∑ k : Fin m, if k₀ ≤ k then δ k else 0 := by
            rw [← Finset.sum_filter (p := fun k : Fin m ↦ k₀ ≤ k)]
            refine (Finset.sum_bij (fun k _ ↦ k.1)
              (fun k hk ↦ Finset.mem_Ico.2 ⟨Fin.le_def.1 (Finset.mem_filter.1 hk).2, k.2⟩)
              (fun _ _ _ _ h ↦ Fin.ext h)
              (fun i hi ↦ ⟨⟨i, (Finset.mem_Ico.1 hi).2⟩,
                Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.le_def.2 (Finset.mem_Ico.1 hi).1⟩, rfl⟩)
              fun _ _ ↦ rfl).symm
        _ = ∑ k : Fin m, if n ∈ C k then δ k else 0 :=
            Finset.sum_congr rfl fun k _ ↦ by
              by_cases hc : k₀ ≤ k
              · rw [ite_eq_left hc, ite_eq_left ((hmem_iff k).2 hc)]
              · rw [ite_eq_right hc, ite_eq_right (mt (hmem_iff k).1 hc)]
  let δₑ : Fin m → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (δ k)
  have hlayerₑ (n : ℕ) (hn : n ∈ S) :
      ‖x n‖ₑ = ∑ k : Fin m, if n ∈ C k then δₑ k else 0 := by
    rw [Real.eNorm_eq_ofReal_abs, hlayer n hn,
      ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by split_ifs <;> [exact hδ_nonneg k; exact le_rfl]]
    exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp [δₑ]
  obtain ⟨G, hGher, hGzero, hGsub, hGeq⟩ :=
    exists_hereditary_chain_eq_combSubmeasure hsub m C hC_mono
  have hGS : G ⊆ S := by
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · rw [hGzero hm0]; exact Finset.empty_subset _
    · exact (hGsub hmpos).trans (Finset.filter_subset _ S)
  calc ∑ n ∈ S, μ {n} * ‖x n‖ₑ
      = ∑ n ∈ S, ∑ k : Fin m, (if n ∈ C k then μ {n} * δₑ k else 0) := by
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        rw [hlayerₑ n hn, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
    _ = ∑ k : Fin m, δₑ k * ∑ n ∈ C k, μ {n} := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum, ← Finset.sum_filter]
        have hfilt : S.filter (· ∈ C k) = C k := by
          ext n; simp only [Finset.mem_filter]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨(Finset.mem_filter.1 h).1, h⟩⟩
        rw [hfilt]
        exact Finset.sum_congr rfl fun n _ ↦ mul_comm _ _
    _ = ∑ k : Fin m, δₑ k * μ (C k : Set ℕ) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [MeasureTheory.sum_measure_singleton]
    _ ≤ ∑ k : Fin m, δₑ k * combSubmeasure ℱ (C k : Set ℕ) :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_right (hμ (C k : Set ℕ)) _
    _ = ∑ k : Fin m, δₑ k * ((C k ∩ G : Finset ℕ).card : ℝ≥0∞) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [hGeq k]
    _ = ∑ n ∈ G, ∑ k : Fin m, (if n ∈ C k then δₑ k else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hfilt : G.filter (· ∈ C k) = C k ∩ G := by ext n; simp [and_comm]
        rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ = ∑ n ∈ G, ‖x n‖ₑ := Finset.sum_congr rfl fun n hn ↦ (hlayerₑ n (hGS hn)).symm
    _ ≤ combExtNorm (hereditaryClosure ℱ) x := finset_sum_le_combExtNorm _ hGher x
    _ = combExtNorm ℱ x := combExtNorm_hereditaryClosure ℱ x

/-- If `combSubmeasure ℱ` is submodular, then
`submeasureExtNorm (combSubmeasure ℱ) x = combExtNorm ℱ x` for every `x : ℕ → ℝ`. -/
theorem submeasureExtNorm_combSubmeasure_eq_of_submodular (ℱ : CoveringFamily)
    (hsub : ∀ A B : Set ℕ,
      combSubmeasure ℱ (A ∪ B) + combSubmeasure ℱ (A ∩ B) ≤
        combSubmeasure ℱ A + combSubmeasure ℱ B)
    (x : ℕ → ℝ) :
    submeasureExtNorm (combSubmeasure ℱ) x = combExtNorm ℱ x := by
  refine le_antisymm ?_ (combExtNorm_le_submeasureExtNorm ℱ x)
  refine submeasureExtNorm_le_iff.2 fun μ hμ ↦ ?_
  rw [ENNReal.tsum_eq_iSup_nat]
  exact iSup_le fun N ↦ finset_sum_le_combExtNorm_of_submodular hsub hμ x N

/-- If `combSubmeasure ℱ` is submodular, then `EXH(ℱ) = EXH(Φ_ℱ)`. -/
theorem memCombExh_iff_memSubmeasureExh_of_submodular (ℱ : CoveringFamily)
    (hsub : ∀ A B : Set ℕ,
      combSubmeasure ℱ (A ∪ B) + combSubmeasure ℱ (A ∩ B) ≤
        combSubmeasure ℱ A + combSubmeasure ℱ B)
    (x : ℕ → ℝ) :
    MemCombExh ℱ x ↔ MemSubmeasureExh (combSubmeasure ℱ) x := by
  rw [memCombExh_def, memSubmeasureExh_def]
  simp only [submeasureExtNorm_combSubmeasure_eq_of_submodular ℱ hsub]


end Theorem5

end Papers.arxiv_2610_09810

