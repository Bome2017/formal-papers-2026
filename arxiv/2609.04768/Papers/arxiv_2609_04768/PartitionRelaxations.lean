module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priyavrat Deshpande, Gargi Lather,
   "Spectral properties of the resistance Laplacian with applications to data clustering and
   anomaly detection", arXiv:2609.04768, https://arxiv.org/abs/2609.04768. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2609_04768.LaplacianCoordinates

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Positivity

/-!
# Resistance-Based Graph Partitioning Objectives and Spectral Relaxations

Formalizes the resistance cut, the resistance ratio cut (RRC) and its spectral relaxation over
balanced bipartitions, and the normalized resistance cut (NRC) together with its `𝓣`-orthogonal
generalized Rayleigh-quotient relaxation and symmetric normalized resistance Laplacian
`𝓡^sym = 𝓣^{-1/2} 𝓡 𝓣^{-1/2}`, all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_04768.resistanceCut`, `Papers.arxiv_2609_04768.resistanceRatioCut`,
  `Papers.arxiv_2609_04768.IsBipartition`, `Papers.arxiv_2609_04768.IsBalancedBipartition`,
  `Papers.arxiv_2609_04768.bipartitionIndicator`: resistance cut, RRC, bipartitions, and `±1`
  indicators.
- `Papers.arxiv_2609_04768.dotProduct_resistanceLaplacian_bipartitionIndicator`,
  `Papers.arxiv_2609_04768.sSup_resistanceRatioCut_balanced_eq`,
  `Papers.arxiv_2609_04768.resistanceRatioCut_le_maxEigenvalue`,
  `Papers.arxiv_2609_04768.resistanceRatioCut_continuous_relaxation`: `4 * ResCut(A, B)`
  quadratic form, discrete `±1` equivalence, and continuous Rayleigh–Ritz relaxation on `1⊥`.
- `Papers.arxiv_2609_04768.transmissionVolume`,
  `Papers.arxiv_2609_04768.normalizedResistanceCut`,
  `Papers.arxiv_2609_04768.transmissionOrthogonal`,
  `Papers.arxiv_2609_04768.symNormalizedResistanceLaplacian`: transmission volume `t(C)`,
  `NRC(A, B)`, `𝓣`-orthogonality `1⊥_𝓣`, and `𝓡^sym = 𝓣^{-1/2} 𝓡 𝓣^{-1/2}`.
- `Papers.arxiv_2609_04768.generalizedRayleigh_nrcIndicator_eq`,
  `Papers.arxiv_2609_04768.normalizedResistanceCut_le_maxEigenvalue`,
  `Papers.arxiv_2609_04768.isGreatest_nrc_continuous_relaxation`,
  `Papers.arxiv_2609_04768.maxEigenvalue_symNormalized_is_max_generalizedEigenvalue`,
  `Papers.arxiv_2609_04768.maximizer_nrc_relaxation_iff_generalized_eigenvector`: NRC spectral
  relaxation, generalized eigenvalue characterization of `(𝓡, 𝓣)`, and maximizer equivalence.
- `Papers.arxiv_2609_04768.pathGraph_four_partition_witness`: non-regular `P_4` witness.

## Source correspondence

`29aug.tex` (`arXiv:2609.04768v1`), Section 3.1 (lines 1680–1813:
resistance cut, resistance ratio cut, and `thm:rrc`) and Section 3.2 (lines 1815–1993:
transmission volume, normalized resistance cut, and `thm:nrc`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_04768

open Matrix SimpleGraph
open scoped MatrixOrder

/-! ### 1. Resistance Cut, Resistance Ratio Cut, and Balanced-Bipartition Relaxation -/

section CutDefs

variable {V : Type*} [Fintype V]

/-- The **resistance cut** `ResCut(A, B) = ∑_{i ∈ A} ∑_{j ∈ B} r_{ij}` between vertex subsets
`A` and `B` of `G` with unit edge resistances. -/
noncomputable def resistanceCut (G : SimpleGraph V) (A B : Finset V) : ℝ :=
  ∑ i ∈ A, ∑ j ∈ B, G.effectiveResistance 1 i j
theorem resistanceCut_def (G : SimpleGraph V) (A B : Finset V) :
    resistanceCut G A B = ∑ i ∈ A, ∑ j ∈ B, G.effectiveResistance 1 i j := by rfl

theorem resistanceCut_comm (G : SimpleGraph V) (A B : Finset V) :
    resistanceCut G A B = resistanceCut G B A := by
  rw [resistanceCut_def, resistanceCut_def, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ effectiveResistance_one_symm G j i

theorem resistanceCut_nonneg (G : SimpleGraph V) (A B : Finset V) : 0 ≤ resistanceCut G A B :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ effectiveResistance_one_nonneg G i j

theorem resistanceCut_pos {G : SimpleGraph V} (hG : G.Connected) {A B : Finset V}
    (hA : A.Nonempty) (hB : B.Nonempty) (hAB : Disjoint A B) : 0 < resistanceCut G A B :=
  Finset.sum_pos (fun _ hi ↦ Finset.sum_pos (fun _ hj ↦ effectiveResistance_one_pos_of_ne hG
    fun hij ↦ Finset.disjoint_left.mp hAB hi (hij ▸ hj)) hB) hA

/-- The **resistance ratio cut** `RRC(A, B) = ResCut(A, B) * (|A|⁻¹ + |B|⁻¹)`. -/
noncomputable def resistanceRatioCut (G : SimpleGraph V) (A B : Finset V) : ℝ :=
  resistanceCut G A B * ((A.card : ℝ)⁻¹ + (B.card : ℝ)⁻¹)
theorem resistanceRatioCut_def (G : SimpleGraph V) (A B : Finset V) :
    resistanceRatioCut G A B = resistanceCut G A B * ((A.card : ℝ)⁻¹ + (B.card : ℝ)⁻¹) := by rfl

theorem resistanceRatioCut_comm (G : SimpleGraph V) (A B : Finset V) :
    resistanceRatioCut G A B = resistanceRatioCut G B A := by
  rw [resistanceRatioCut_def, resistanceRatioCut_def, resistanceCut_comm, add_comm]

theorem resistanceRatioCut_nonneg (G : SimpleGraph V) (A B : Finset V) :
    0 ≤ resistanceRatioCut G A B := mul_nonneg (resistanceCut_nonneg G A B) (by positivity)

theorem resistanceRatioCut_pos {G : SimpleGraph V} (hG : G.Connected) {A B : Finset V}
    (hA : A.Nonempty) (hB : B.Nonempty) (hAB : Disjoint A B) : 0 < resistanceRatioCut G A B := by
  have hAc : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA.card_pos
  have hBc : (0 : ℝ) < B.card := Nat.cast_pos.mpr hB.card_pos
  exact mul_pos (resistanceCut_pos hG hA hB hAB) (by positivity)

end CutDefs

section IndicatorDefs
variable {V : Type*} [DecidableEq V]

/-- The `±1` **bipartition indicator** vector assigning `+1` on `A` and `-1` outside `A`. -/
def bipartitionIndicator (A : Finset V) : V → ℝ := fun i ↦ if i ∈ A then 1 else -1
theorem bipartitionIndicator_def (A : Finset V) :
    bipartitionIndicator A = fun i ↦ if i ∈ A then 1 else -1 := by rfl
@[simp, grind =] theorem bipartitionIndicator_of_mem {A : Finset V} {i : V} (hi : i ∈ A) :
    bipartitionIndicator A i = 1 := by simp [bipartitionIndicator, hi]
@[simp, grind =] theorem bipartitionIndicator_of_not_mem {A : Finset V} {i : V} (hi : i ∉ A) :
    bipartitionIndicator A i = -1 := by simp [bipartitionIndicator, hi]
theorem bipartitionIndicator_eq_one_or_neg_one (A : Finset V) (i : V) :
    bipartitionIndicator A i = 1 ∨ bipartitionIndicator A i = -1 := by
  by_cases hi : i ∈ A <;> simp [hi]

end IndicatorDefs

section BipartitionsAndRRC
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Ordered vertex **bipartition** `(A, B)` of `V`: `A` and `B` are disjoint and cover `V`. -/
def IsBipartition (A B : Finset V) : Prop := Disjoint A B ∧ A ∪ B = Finset.univ
@[simp, grind =] theorem isBipartition_iff (A B : Finset V) :
    IsBipartition A B ↔ Disjoint A B ∧ A ∪ B = Finset.univ := by rfl
theorem IsBipartition.symm {A B : Finset V} (h : IsBipartition A B) : IsBipartition B A :=
  ⟨h.1.symm, Finset.union_comm A B ▸ h.2⟩
theorem IsBipartition.card_add_card {A B : Finset V} (h : IsBipartition A B) :
    A.card + B.card = Fintype.card V := by
  rw [← Finset.card_union_of_disjoint h.1, h.2, Finset.card_univ]
private lemma IsBipartition.mem_right_iff_not_mem_left {A B : Finset V} (h : IsBipartition A B)
    {i : V} : i ∈ B ↔ i ∉ A :=
  ⟨fun hiB ↦ Finset.disjoint_right.mp h.1 hiB,
    fun hiA ↦ (Finset.mem_union.mp (h.2.symm ▸ Finset.mem_univ i)).resolve_left hiA⟩

/-- A **balanced bipartition** `(A, B)` of `V` satisfies `V = A ⊔ B` with `2 * |A| = |V|` and
`2 * |B| = |V|`. -/
def IsBalancedBipartition (A B : Finset V) : Prop :=
  IsBipartition A B ∧ 2 * A.card = Fintype.card V ∧ 2 * B.card = Fintype.card V
@[simp, grind =] theorem isBalancedBipartition_iff (A B : Finset V) :
    IsBalancedBipartition A B ↔
      IsBipartition A B ∧ 2 * A.card = Fintype.card V ∧ 2 * B.card = Fintype.card V := by rfl
theorem IsBalancedBipartition.symm {A B : Finset V} (h : IsBalancedBipartition A B) :
    IsBalancedBipartition B A := ⟨h.1.symm, h.2.2, h.2.1⟩

/-- Equivalence between `2 * |A| = |V| ∧ 2 * |B| = |V|` and
`Even |V| ∧ |A| = |V| / 2 ∧ |B| = |V| / 2` for a bipartition `(A, B)`. -/
theorem isBalancedBipartition_iff_even_card_div (A B : Finset V) :
    IsBalancedBipartition A B ↔
      IsBipartition A B ∧ Even (Fintype.card V) ∧
        A.card = Fintype.card V / 2 ∧ B.card = Fintype.card V / 2 := by
  rw [isBalancedBipartition_iff]
  exact and_congr_right fun _ ↦ ⟨fun ⟨hA, hB⟩ ↦ ⟨⟨A.card, by omega⟩, by omega, by omega⟩,
    fun ⟨⟨k, hk⟩, hA, hB⟩ ↦ by omega⟩

theorem exists_balancedBipartition_iff_even :
    (∃ A B : Finset V, IsBalancedBipartition A B) ↔ Even (Fintype.card V) := by
  refine ⟨fun ⟨A, B, hAB⟩ ↦ ((isBalancedBipartition_iff_even_card_div A B).mp hAB).2.1,
    fun ⟨k, hk⟩ ↦ ?_⟩
  obtain ⟨A, -, hAcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
    (n := k) (by rw [Finset.card_univ]; omega)
  exact ⟨A, Aᶜ, ⟨disjoint_compl_right, Finset.union_compl A⟩, by omega,
    by rw [Finset.card_compl]; omega⟩

@[simp, grind =] theorem dotProduct_bipartitionIndicator_self (A : Finset V) :
    bipartitionIndicator A ⬝ᵥ bipartitionIndicator A = Fintype.card V := by
  have hsq : ∀ i : V, bipartitionIndicator A i * bipartitionIndicator A i = 1 := fun i ↦ by
    by_cases hi : i ∈ A <;> simp [hi]
  simp [dotProduct, hsq]

theorem sum_bipartitionIndicator {A B : Finset V} (hAB : IsBipartition A B) :
    ∑ i : V, bipartitionIndicator A i = (A.card : ℝ) - (B.card : ℝ) := by
  rw [← hAB.2, Finset.sum_union hAB.1]
  have hA : ∑ i ∈ A, bipartitionIndicator A i = (A.card : ℝ) := by
    rw [Finset.sum_congr rfl fun i hi ↦ bipartitionIndicator_of_mem hi]; simp
  have hB : ∑ i ∈ B, bipartitionIndicator A i = -(B.card : ℝ) := by
    rw [Finset.sum_congr rfl fun i hi ↦
      bipartitionIndicator_of_not_mem (hAB.mem_right_iff_not_mem_left.mp hi)]; simp
  linarith

/-- For any balanced bipartition `(A, B)`, `bipartitionIndicator A ∈ oneOrthogonal V`. -/
theorem bipartitionIndicator_mem_oneOrthogonal {A B : Finset V}
    (hAB : IsBalancedBipartition A B) : bipartitionIndicator A ∈ oneOrthogonal V := by
  rw [mem_oneOrthogonal_iff, sum_bipartitionIndicator hAB.1]
  have hcard : A.card = B.card := by have := hAB.2.1; have := hAB.2.2; omega
  simp [hcard]

private lemma dotProduct_resistanceLaplacian_of_isBipartition (G : SimpleGraph V)
    {A B : Finset V} (hAB : IsBipartition A B) {x : V → ℝ} {a b : ℝ}
    (hA : ∀ i ∈ A, x i = a) (hB : ∀ j ∈ B, x j = b) :
    x ⬝ᵥ (resistanceLaplacian G *ᵥ x) = resistanceCut G A B * (a - b) ^ 2 := by
  rw [dotProduct_resistanceLaplacian_mulVec, ← hAB.2, Finset.sum_union hAB.1]
  have hAA : ∀ i ∈ A, ∑ j ∈ A, G.effectiveResistance 1 i j * (x i - x j) ^ 2 = 0 :=
    fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ by rw [hA i hi, hA j hj]; ring
  have hAB_s : (∑ i ∈ A, ∑ j ∈ B, G.effectiveResistance 1 i j * (x i - x j) ^ 2) =
      resistanceCut G A B * (a - b) ^ 2 := by
    rw [resistanceCut_def, Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j hj ↦ by rw [hA i hi, hB j hj]
  have hBA_s : (∑ i ∈ B, ∑ j ∈ A, G.effectiveResistance 1 i j * (x i - x j) ^ 2) =
      resistanceCut G A B * (a - b) ^ 2 := by
    rw [resistanceCut_comm, resistanceCut_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j hj ↦ by rw [hB i hi, hA j hj]; ring
  have hBB : ∀ i ∈ B, ∑ j ∈ B, G.effectiveResistance 1 i j * (x i - x j) ^ 2 = 0 :=
    fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ by rw [hB i hi, hB j hj]; ring
  simp_rw [Finset.sum_union hAB.1, Finset.sum_add_distrib]
  rw [Finset.sum_eq_zero hAA, Finset.sum_eq_zero hBB, hAB_s, hBA_s]; ring

/-- **Resistance-cut quadratic form identity**: `x ⬝ᵥ (𝓡 *ᵥ x) = 4 * ResCut(A, B)` for
`x = bipartitionIndicator A` on any bipartition `(A, B)`. -/
theorem dotProduct_resistanceLaplacian_bipartitionIndicator (G : SimpleGraph V)
    {A B : Finset V} (hAB : IsBipartition A B) :
    bipartitionIndicator A ⬝ᵥ (resistanceLaplacian G *ᵥ bipartitionIndicator A) =
      4 * resistanceCut G A B := by
  rw [dotProduct_resistanceLaplacian_of_isBipartition G hAB
    (fun _ hi ↦ bipartitionIndicator_of_mem hi)
    (fun _ hj ↦ bipartitionIndicator_of_not_mem (hAB.mem_right_iff_not_mem_left.mp hj))]; ring

/-- **Resistance ratio cut via the quadratic form**: `RRC(A, B) = |V|⁻¹ * (x ⬝ᵥ (𝓡 *ᵥ x))` for
`x = bipartitionIndicator A` and a balanced bipartition `(A, B)` of nonempty `V`. -/
theorem resistanceRatioCut_eq_inv_card_mul_quadForm [Nonempty V] (G : SimpleGraph V)
    {A B : Finset V} (hAB : IsBalancedBipartition A B) :
    resistanceRatioCut G A B =
      (Fintype.card V : ℝ)⁻¹ *
        (bipartitionIndicator A ⬝ᵥ (resistanceLaplacian G *ᵥ bipartitionIndicator A)) := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hA2 : 2 * (A.card : ℝ) = (Fintype.card V : ℝ) := by exact_mod_cast hAB.2.1
  have hB2 : 2 * (B.card : ℝ) = (Fintype.card V : ℝ) := by exact_mod_cast hAB.2.2
  rw [resistanceRatioCut_def, dotProduct_resistanceLaplacian_bipartitionIndicator G hAB.1,
    show (A.card : ℝ) = (Fintype.card V : ℝ) / 2 by linarith,
    show (B.card : ℝ) = (Fintype.card V : ℝ) / 2 by linarith]
  field_simp [hn]; ring

/-- **Discrete optimization equivalence for balanced `RRC` maximization.** -/
theorem sSup_resistanceRatioCut_balanced_eq [Nonempty V] (G : SimpleGraph V) :
    sSup {r : ℝ | ∃ A B : Finset V, IsBalancedBipartition A B ∧ resistanceRatioCut G A B = r} =
      sSup {r : ℝ | ∃ x : V → ℝ, (∀ i, x i = 1 ∨ x i = -1) ∧ x ∈ oneOrthogonal V ∧
        (Fintype.card V : ℝ)⁻¹ * (x ⬝ᵥ (resistanceLaplacian G *ᵥ x)) = r} :=
  congrArg sSup <| Set.ext fun _ ↦ ⟨fun ⟨A, _, hAB, hr⟩ ↦
    ⟨bipartitionIndicator A, bipartitionIndicator_eq_one_or_neg_one A,
      bipartitionIndicator_mem_oneOrthogonal hAB,
      hr ▸ (resistanceRatioCut_eq_inv_card_mul_quadForm G hAB).symm⟩,
    fun ⟨x, hxpm, hxorth, hr⟩ ↦ by
      let A : Finset V := Finset.univ.filter fun i ↦ x i = 1
      let B : Finset V := Finset.univ.filter fun i ↦ x i = -1
      have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun i hiA hiB ↦ by
        linarith [(Finset.mem_filter.mp hiA).2, (Finset.mem_filter.mp hiB).2]
      have hunion : A ∪ B = Finset.univ := by
        ext i; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]; exact hxpm i
      have hbi : IsBipartition A B := ⟨hdisj, hunion⟩
      have hx_eq : x = bipartitionIndicator A := funext fun i ↦ by
        by_cases hiA : i ∈ A
        · rw [bipartitionIndicator_of_mem hiA]; exact (Finset.mem_filter.mp hiA).2
        · rw [bipartitionIndicator_of_not_mem hiA]
          exact (Finset.mem_filter.mp (hbi.mem_right_iff_not_mem_left.mpr hiA)).2
      have hsum0 : (A.card : ℝ) - (B.card : ℝ) = 0 := by
        rw [← sum_bipartitionIndicator hbi, ← hx_eq]; exact mem_oneOrthogonal_iff.mp hxorth
      have hcard_eq : A.card = B.card := Nat.cast_inj.mp (sub_eq_zero.mp hsum0)
      have hadd := hbi.card_add_card
      have hbal : IsBalancedBipartition A B := ⟨hbi, by omega, by omega⟩
      exact ⟨A, B, hbal, hr ▸ hx_eq ▸ resistanceRatioCut_eq_inv_card_mul_quadForm G hbal⟩⟩

/-- Unit-normalized bipartition indicator `x̂ = (√|V|)⁻¹ • bipartitionIndicator A`. -/
noncomputable def normalizedBipartitionIndicator (A : Finset V) : V → ℝ :=
  (Real.sqrt (Fintype.card V : ℝ))⁻¹ • bipartitionIndicator A
theorem normalizedBipartitionIndicator_def (A : Finset V) :
    normalizedBipartitionIndicator A =
      (Real.sqrt (Fintype.card V : ℝ))⁻¹ • bipartitionIndicator A := by rfl
theorem normalizedBipartitionIndicator_mem_oneOrthogonal {A B : Finset V}
    (hAB : IsBalancedBipartition A B) : normalizedBipartitionIndicator A ∈ oneOrthogonal V :=
  Submodule.smul_mem _ _ (bipartitionIndicator_mem_oneOrthogonal hAB)
@[simp, grind =] theorem dotProduct_normalizedBipartitionIndicator_self [Nonempty V]
    (A : Finset V) :
    normalizedBipartitionIndicator A ⬝ᵥ normalizedBipartitionIndicator A = 1 := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsq : Real.sqrt (Fintype.card V : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  rw [normalizedBipartitionIndicator_def, smul_dotProduct, dotProduct_smul,
    dotProduct_bipartitionIndicator_self, smul_eq_mul, smul_eq_mul]
  field_simp [hsq]; exact (Real.sq_sqrt hn_pos.le).symm

theorem dotProduct_resistanceLaplacian_normalizedBipartitionIndicator [Nonempty V]
    (G : SimpleGraph V) {A B : Finset V} (hAB : IsBalancedBipartition A B) :
    normalizedBipartitionIndicator A ⬝ᵥ
      (resistanceLaplacian G *ᵥ normalizedBipartitionIndicator A) = resistanceRatioCut G A B := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsq : Real.sqrt (Fintype.card V : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  rw [normalizedBipartitionIndicator_def, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, resistanceRatioCut_eq_inv_card_mul_quadForm G hAB]
  field_simp [hsq, hn_pos.ne']; rw [Real.sq_sqrt hn_pos.le]; ring

/-- **Spectral upper bound on the resistance ratio cut**: `RRC(A, B) ≤ λ_max(𝓡)` for every
balanced bipartition `(A, B)` on a nonempty vertex set. -/
theorem resistanceRatioCut_le_maxEigenvalue [Nonempty V] (G : SimpleGraph V)
    {A B : Finset V} (hAB : IsBalancedBipartition A B) :
    resistanceRatioCut G A B ≤ (isSymm_resistanceLaplacian G).maxEigenvalue := by
  rw [← dotProduct_resistanceLaplacian_normalizedBipartitionIndicator G hAB]
  simpa [dotProduct_normalizedBipartitionIndicator_self] using
    (isSymm_resistanceLaplacian G).dotProduct_mulVec_le_maxEigenvalue_mul
      (normalizedBipartitionIndicator A)

theorem sSup_resistanceRatioCut_balanced_le_maxEigenvalue [Nonempty V] (G : SimpleGraph V)
    (hEven : Even (Fintype.card V)) :
    sSup {r : ℝ | ∃ A B : Finset V, IsBalancedBipartition A B ∧ resistanceRatioCut G A B = r} ≤
      (isSymm_resistanceLaplacian G).maxEigenvalue := by
  obtain ⟨A₀, B₀, hAB₀⟩ := exists_balancedBipartition_iff_even.mpr hEven
  refine csSup_le ⟨resistanceRatioCut G A₀ B₀, A₀, B₀, hAB₀, rfl⟩ fun _ ⟨_, _, hAB, hr⟩ ↦
    hr ▸ resistanceRatioCut_le_maxEigenvalue G hAB

/-- **Continuous spectral relaxation of the resistance ratio cut.** -/
theorem resistanceRatioCut_continuous_relaxation [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) :
    (∀ A B : Finset V, IsBalancedBipartition A B →
        resistanceRatioCut G A B ≤ (isSymm_resistanceLaplacian G).maxEigenvalue) ∧
      IsGreatest ((fun x : V → ℝ ↦ x ⬝ᵥ (resistanceLaplacian G *ᵥ x)) ''
        {x : V → ℝ | x ∈ oneOrthogonal V ∧ x ⬝ᵥ x = 1})
        (isSymm_resistanceLaplacian G).maxEigenvalue ∧
      {x : V → ℝ | x ∈ oneOrthogonal V ∧ x ⬝ᵥ x = 1 ∧ ∀ y ∈ oneOrthogonal V, y ⬝ᵥ y = 1 →
        y ⬝ᵥ (resistanceLaplacian G *ᵥ y) ≤ x ⬝ᵥ (resistanceLaplacian G *ᵥ x)} =
      {x : V → ℝ | x ⬝ᵥ x = 1 ∧
        resistanceLaplacian G *ᵥ x = (isSymm_resistanceLaplacian G).maxEigenvalue • x} :=
  ⟨fun _ _ hAB ↦ resistanceRatioCut_le_maxEigenvalue G hAB,
    isGreatest_resistanceLaplacian_oneOrthogonal hG,
    Set.ext fun _ ↦ maximizer_resistanceLaplacian_oneOrthogonal_iff hG⟩

end BipartitionsAndRRC

/-! ### 2. Normalized Resistance Cut and the Generalized Eigenproblem -/

section VolumeDefs
variable {V : Type*} [Fintype V]

/-- The **transmission volume** `t(C) = ∑_{i ∈ C} t_i` of a vertex subset `C` in `G`. -/
noncomputable def transmissionVolume (G : SimpleGraph V) (C : Finset V) : ℝ :=
  ∑ i ∈ C, resistanceTransmission G i
theorem transmissionVolume_def (G : SimpleGraph V) (C : Finset V) :
    transmissionVolume G C = ∑ i ∈ C, resistanceTransmission G i := by rfl
theorem transmissionVolume_nonneg (G : SimpleGraph V) (C : Finset V) :
    0 ≤ transmissionVolume G C :=
  Finset.sum_nonneg fun i _ ↦ resistanceTransmission_nonneg G i
theorem transmissionVolume_pos [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {C : Finset V} (hC : C.Nonempty) : 0 < transmissionVolume G C :=
  Finset.sum_pos (fun i _ ↦ resistanceTransmission_pos hG i) hC

/-- The **normalized resistance cut** `NRC(A, B) = ResCut(A, B) * (t(A)⁻¹ + t(B)⁻¹)`. -/
noncomputable def normalizedResistanceCut (G : SimpleGraph V) (A B : Finset V) : ℝ :=
  resistanceCut G A B * ((transmissionVolume G A)⁻¹ + (transmissionVolume G B)⁻¹)
theorem normalizedResistanceCut_def (G : SimpleGraph V) (A B : Finset V) :
    normalizedResistanceCut G A B =
      resistanceCut G A B * ((transmissionVolume G A)⁻¹ + (transmissionVolume G B)⁻¹) := by rfl
theorem normalizedResistanceCut_comm (G : SimpleGraph V) (A B : Finset V) :
    normalizedResistanceCut G A B = normalizedResistanceCut G B A := by
  rw [normalizedResistanceCut_def, normalizedResistanceCut_def, resistanceCut_comm, add_comm]
theorem normalizedResistanceCut_nonneg (G : SimpleGraph V) (A B : Finset V) :
    0 ≤ normalizedResistanceCut G A B := by
  have htA : 0 ≤ transmissionVolume G A := transmissionVolume_nonneg G A
  have htB : 0 ≤ transmissionVolume G B := transmissionVolume_nonneg G B
  exact mul_nonneg (resistanceCut_nonneg G A B) (by positivity)

/-- The **`𝓣`-orthogonal complement** `1⊥_𝓣 = {x : V → ℝ | ∑ i, t_i * x_i = 0}` of `1`. -/
noncomputable def transmissionOrthogonal (G : SimpleGraph V) : Submodule ℝ (V → ℝ) where
  carrier := {x | ∑ i : V, resistanceTransmission G i * x i = 0}
  add_mem' {x y} hx hy := by
    change ∑ i : V, resistanceTransmission G i * (x i + y i) = 0
    simp_rw [mul_add]; rw [Finset.sum_add_distrib, hx, hy, add_zero]
  zero_mem' := by simp
  smul_mem' c {x} hx := by
    change ∑ i : V, resistanceTransmission G i * (c * x i) = 0
    have h : (∑ i : V, resistanceTransmission G i * (c * x i)) =
        c * ∑ i : V, resistanceTransmission G i * x i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h, hx, mul_zero]
theorem transmissionOrthogonal_def (G : SimpleGraph V) :
    (transmissionOrthogonal G : Set (V → ℝ)) =
      {x | ∑ i : V, resistanceTransmission G i * x i = 0} := by rfl
@[simp, grind =] theorem mem_transmissionOrthogonal_iff {G : SimpleGraph V} {x : V → ℝ} :
    x ∈ transmissionOrthogonal G ↔ ∑ i : V, resistanceTransmission G i * x i = 0 := by rfl

end VolumeDefs

section SymNormalizedAndNRC
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A **nontrivial bipartition** `(A, B)` of `V` is a bipartition with both `A` and `B` nonempty.
-/
def IsNontrivialBipartition (A B : Finset V) : Prop :=
  IsBipartition A B ∧ A.Nonempty ∧ B.Nonempty
@[simp, grind =] theorem isNontrivialBipartition_iff (A B : Finset V) :
    IsNontrivialBipartition A B ↔ IsBipartition A B ∧ A.Nonempty ∧ B.Nonempty := by rfl
theorem IsNontrivialBipartition.symm {A B : Finset V} (h : IsNontrivialBipartition A B) :
    IsNontrivialBipartition B A := ⟨h.1.symm, h.2.2, h.2.1⟩
theorem IsNontrivialBipartition.nontrivial {A B : Finset V} (h : IsNontrivialBipartition A B) :
    Nontrivial V := by
  obtain ⟨a, ha⟩ := h.2.1; obtain ⟨b, hb⟩ := h.2.2
  exact ⟨⟨a, b, fun hab ↦ Finset.disjoint_left.mp h.1.1 ha (hab ▸ hb)⟩⟩
theorem IsBalancedBipartition.isNontrivialBipartition [Nonempty V] {A B : Finset V}
    (h : IsBalancedBipartition A B) : IsNontrivialBipartition A B := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  exact ⟨h.1, Finset.card_pos.mp (by have := h.2.1; omega),
    Finset.card_pos.mp (by have := h.2.2; omega)⟩

theorem normalizedResistanceCut_pos {G : SimpleGraph V} (hG : G.Connected)
    {A B : Finset V} (hAB : IsNontrivialBipartition A B) :
    0 < normalizedResistanceCut G A B := by
  have : Nontrivial V := hAB.nontrivial
  have htA : 0 < transmissionVolume G A := transmissionVolume_pos hG hAB.2.1
  have htB : 0 < transmissionVolume G B := transmissionVolume_pos hG hAB.2.2
  exact mul_pos (resistanceCut_pos hG hAB.2.1 hAB.2.2 hAB.1.1) (by positivity)

theorem mem_transmissionOrthogonal_iff_dotProduct {G : SimpleGraph V} {x : V → ℝ} :
    x ∈ transmissionOrthogonal G ↔
      (1 : V → ℝ) ⬝ᵥ (resistanceTransmissionMatrix G *ᵥ x) = 0 := by
  simp [dotProduct, resistanceTransmissionMatrix_def, Matrix.mulVec_diagonal]

theorem posSemidef_resistanceTransmissionMatrix (G : SimpleGraph V) :
    (resistanceTransmissionMatrix G).PosSemidef := by
  rw [resistanceTransmissionMatrix_def]
  exact Matrix.PosSemidef.diagonal fun i ↦ resistanceTransmission_nonneg G i

/-- On a nontrivial connected graph, `𝓣 = resistanceTransmissionMatrix G` is positive definite. -/
theorem posDef_resistanceTransmissionMatrix [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) : (resistanceTransmissionMatrix G).PosDef := by
  rw [resistanceTransmissionMatrix_def]
  exact Matrix.PosDef.diagonal fun i ↦ resistanceTransmission_pos hG i

/-- Diagonal square root `𝓣^{1/2} = diag(√t_1, …, √t_n)` of `resistanceTransmissionMatrix G`. -/
noncomputable def resistanceTransmissionSqrt (G : SimpleGraph V) : Matrix V V ℝ :=
  Matrix.diagonal fun i ↦ Real.sqrt (resistanceTransmission G i)
theorem resistanceTransmissionSqrt_def (G : SimpleGraph V) :
    resistanceTransmissionSqrt G =
      Matrix.diagonal fun i ↦ Real.sqrt (resistanceTransmission G i) := by rfl

/-- Diagonal inverse square root `𝓣^{-1/2} = diag((√t_1)⁻¹, …, (√t_n)⁻¹)` of `𝓣`. -/
noncomputable def resistanceTransmissionInvSqrt (G : SimpleGraph V) : Matrix V V ℝ :=
  Matrix.diagonal fun i ↦ (Real.sqrt (resistanceTransmission G i))⁻¹
theorem resistanceTransmissionInvSqrt_def (G : SimpleGraph V) :
    resistanceTransmissionInvSqrt G =
      Matrix.diagonal fun i ↦ (Real.sqrt (resistanceTransmission G i))⁻¹ := by rfl

theorem isSymm_resistanceTransmissionSqrt (G : SimpleGraph V) :
    (resistanceTransmissionSqrt G).IsSymm := Matrix.isSymm_diagonal _
theorem isSymm_resistanceTransmissionInvSqrt (G : SimpleGraph V) :
    (resistanceTransmissionInvSqrt G).IsSymm := Matrix.isSymm_diagonal _
theorem posSemidef_resistanceTransmissionSqrt (G : SimpleGraph V) :
    (resistanceTransmissionSqrt G).PosSemidef := by
  rw [resistanceTransmissionSqrt_def]; exact Matrix.PosSemidef.diagonal fun _ ↦ Real.sqrt_nonneg _

@[simp, grind =] theorem resistanceTransmissionSqrt_mul_self (G : SimpleGraph V) :
    resistanceTransmissionSqrt G * resistanceTransmissionSqrt G =
      resistanceTransmissionMatrix G := by
  rw [resistanceTransmissionSqrt_def, Matrix.diagonal_mul_diagonal,
    resistanceTransmissionMatrix_def]
  congr 1; ext i; exact Real.mul_self_sqrt (resistanceTransmission_nonneg G i)

theorem resistanceTransmissionSqrt_eq_cfc_sqrt (G : SimpleGraph V) :
    resistanceTransmissionSqrt G = CFC.sqrt (resistanceTransmissionMatrix G) :=
  (CFC.sqrt_unique (resistanceTransmissionSqrt_mul_self G)
    (posSemidef_resistanceTransmissionSqrt G).nonneg).symm

theorem resistanceTransmissionSqrt_mul_invSqrt [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) :
    resistanceTransmissionSqrt G * resistanceTransmissionInvSqrt G = 1 := by
  rw [resistanceTransmissionSqrt_def, resistanceTransmissionInvSqrt_def,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext i; exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (resistanceTransmission_pos hG i)).ne'

theorem resistanceTransmissionInvSqrt_mul_sqrt [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) :
    resistanceTransmissionInvSqrt G * resistanceTransmissionSqrt G = 1 := by
  rw [resistanceTransmissionInvSqrt_def, resistanceTransmissionSqrt_def,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext i; exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (resistanceTransmission_pos hG i)).ne'

theorem resistanceTransmissionInvSqrt_eq_inv [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) :
    resistanceTransmissionInvSqrt G = (resistanceTransmissionSqrt G)⁻¹ :=
  (Matrix.inv_eq_right_inv (resistanceTransmissionSqrt_mul_invSqrt hG)).symm

private lemma resistanceTransmissionSqrt_mulVec_invSqrt [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) (y : V → ℝ) :
    resistanceTransmissionSqrt G *ᵥ (resistanceTransmissionInvSqrt G *ᵥ y) = y := by
  rw [Matrix.mulVec_mulVec, resistanceTransmissionSqrt_mul_invSqrt hG, Matrix.one_mulVec]
private lemma resistanceTransmissionInvSqrt_mulVec_sqrt [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) (x : V → ℝ) :
    resistanceTransmissionInvSqrt G *ᵥ (resistanceTransmissionSqrt G *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, resistanceTransmissionInvSqrt_mul_sqrt hG, Matrix.one_mulVec]

theorem dotProduct_resistanceTransmissionSqrt_mulVec_self (G : SimpleGraph V) (x : V → ℝ) :
    (resistanceTransmissionSqrt G *ᵥ x) ⬝ᵥ (resistanceTransmissionSqrt G *ᵥ x) =
      x ⬝ᵥ (resistanceTransmissionMatrix G *ᵥ x) := by
  rw [(isSymm_resistanceTransmissionSqrt G).dotProduct_mulVec_comm, Matrix.mulVec_mulVec,
    resistanceTransmissionSqrt_mul_self]

theorem mem_transmissionOrthogonal_iff_dotProduct_sqrt_one {G : SimpleGraph V} {x : V → ℝ} :
    x ∈ transmissionOrthogonal G ↔
      (resistanceTransmissionSqrt G *ᵥ x) ⬝ᵥ
        (resistanceTransmissionSqrt G *ᵥ (1 : V → ℝ)) = 0 := by
  rw [(isSymm_resistanceTransmissionSqrt G).dotProduct_mulVec_comm, Matrix.mulVec_mulVec,
    resistanceTransmissionSqrt_mul_self, ← mem_transmissionOrthogonal_iff_dotProduct]

/-- The **symmetric normalized resistance Laplacian** `𝓡^sym = 𝓣^{-1/2} * 𝓡 * 𝓣^{-1/2}`. -/
noncomputable def symNormalizedResistanceLaplacian (G : SimpleGraph V) : Matrix V V ℝ :=
  resistanceTransmissionInvSqrt G * resistanceLaplacian G * resistanceTransmissionInvSqrt G
theorem symNormalizedResistanceLaplacian_def (G : SimpleGraph V) :
    symNormalizedResistanceLaplacian G =
      resistanceTransmissionInvSqrt G * resistanceLaplacian G *
        resistanceTransmissionInvSqrt G := by rfl
theorem isSymm_symNormalizedResistanceLaplacian (G : SimpleGraph V) :
    (symNormalizedResistanceLaplacian G).IsSymm := by
  rw [Matrix.IsSymm, symNormalizedResistanceLaplacian_def, Matrix.mul_assoc,
    Matrix.transpose_mul, Matrix.transpose_mul, (isSymm_resistanceTransmissionInvSqrt G).eq,
    (isSymm_resistanceLaplacian G).eq, ← Matrix.mul_assoc]
theorem isHermitian_symNormalizedResistanceLaplacian (G : SimpleGraph V) :
    (symNormalizedResistanceLaplacian G).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_symNormalizedResistanceLaplacian G)

theorem dotProduct_symNormalizedResistanceLaplacian_mulVec (G : SimpleGraph V) (y : V → ℝ) :
    y ⬝ᵥ (symNormalizedResistanceLaplacian G *ᵥ y) =
      (resistanceTransmissionInvSqrt G *ᵥ y) ⬝ᵥ
        (resistanceLaplacian G *ᵥ (resistanceTransmissionInvSqrt G *ᵥ y)) := by
  rw [symNormalizedResistanceLaplacian_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec,
    (isSymm_resistanceTransmissionInvSqrt G).dotProduct_mulVec_comm, dotProduct_comm]

theorem posSemidef_symNormalizedResistanceLaplacian (G : SimpleGraph V) :
    (symNormalizedResistanceLaplacian G).PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_symNormalizedResistanceLaplacian G) fun y ↦ by
      rw [star_trivial, dotProduct_symNormalizedResistanceLaplacian_mulVec]
      simpa only [star_trivial] using
        (posSemidef_resistanceLaplacian G).dotProduct_mulVec_nonneg
          (resistanceTransmissionInvSqrt G *ᵥ y)

theorem dotProduct_symNormalizedResistanceLaplacian_sqrt_mulVec [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) (x : V → ℝ) :
    (resistanceTransmissionSqrt G *ᵥ x) ⬝ᵥ
        (symNormalizedResistanceLaplacian G *ᵥ (resistanceTransmissionSqrt G *ᵥ x)) =
      x ⬝ᵥ (resistanceLaplacian G *ᵥ x) := by
  rw [dotProduct_symNormalizedResistanceLaplacian_mulVec,
    resistanceTransmissionInvSqrt_mulVec_sqrt hG]

theorem symNormalizedResistanceLaplacian_mulVec_sqrt_one [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) :
    symNormalizedResistanceLaplacian G *ᵥ (resistanceTransmissionSqrt G *ᵥ (1 : V → ℝ)) = 0 := by
  rw [symNormalizedResistanceLaplacian_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, resistanceTransmissionInvSqrt_mulVec_sqrt hG,
    resistanceLaplacian_mulVec_one, Matrix.mulVec_zero]

/-- On a nontrivial connected graph, `0 < λ_max(𝓡^sym)`. -/
theorem maxEigenvalue_symNormalizedResistanceLaplacian_pos [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) :
    0 < (isSymm_symNormalizedResistanceLaplacian G).maxEigenvalue := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  let x : V → ℝ := Pi.single u 1 - Pi.single v 1
  let y : V → ℝ := resistanceTransmissionSqrt G *ᵥ x
  have hx_ne : x ≠ 0 := fun h0 ↦ by
    have hu : x u = 1 := by simp [x, huv]
    simp [h0] at hu
  have hy_pos : 0 < y ⬝ᵥ y := by
    rw [dotProduct_resistanceTransmissionSqrt_mulVec_self]
    simpa only [star_trivial] using
      (posDef_resistanceTransmissionMatrix hG).dotProduct_mulVec_pos hx_ne
  have hRy_pos : 0 < y ⬝ᵥ (symNormalizedResistanceLaplacian G *ᵥ y) := by
    rw [dotProduct_symNormalizedResistanceLaplacian_sqrt_mulVec hG]
    by_contra hle; push Not at hle
    have hnn : 0 ≤ x ⬝ᵥ (resistanceLaplacian G *ᵥ x) := by
      simpa [star_trivial] using (posSemidef_resistanceLaplacian G).dotProduct_mulVec_nonneg x
    obtain ⟨c, hc⟩ :=
      (dotProduct_resistanceLaplacian_mulVec_eq_zero_iff hG x).mp (le_antisymm hle hnn)
    have hu := hc u; have hv := hc v
    simp only [x, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne huv,
      Pi.single_eq_of_ne huv.symm] at hu hv
    linarith
  have hle := (isSymm_symNormalizedResistanceLaplacian G).dotProduct_mulVec_le_maxEigenvalue_mul y
  exact pos_of_mul_pos_left (lt_of_lt_of_le hRy_pos hle) hy_pos.le

theorem symNormalizedResistanceLaplacian_mulVec_sqrt_iff [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) (μ : ℝ) (x : V → ℝ) :
    symNormalizedResistanceLaplacian G *ᵥ (resistanceTransmissionSqrt G *ᵥ x) =
        μ • (resistanceTransmissionSqrt G *ᵥ x) ↔
      resistanceLaplacian G *ᵥ x = μ • (resistanceTransmissionMatrix G *ᵥ x) := by
  refine ⟨fun heig ↦ ?_, fun heig ↦ ?_⟩
  · have h := congrArg (resistanceTransmissionSqrt G *ᵥ ·) heig
    rwa [symNormalizedResistanceLaplacian_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, resistanceTransmissionInvSqrt_mulVec_sqrt hG,
      resistanceTransmissionSqrt_mulVec_invSqrt hG, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, resistanceTransmissionSqrt_mul_self] at h
  · rw [symNormalizedResistanceLaplacian_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, resistanceTransmissionInvSqrt_mulVec_sqrt hG, heig,
      Matrix.mulVec_smul, ← resistanceTransmissionSqrt_mul_self, ← Matrix.mulVec_mulVec,
      resistanceTransmissionInvSqrt_mulVec_sqrt hG]

theorem mem_transmissionOrthogonal_of_generalized_eigenvector [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {x : V → ℝ}
    (heig : resistanceLaplacian G *ᵥ x =
      (isSymm_symNormalizedResistanceLaplacian G).maxEigenvalue •
        (resistanceTransmissionMatrix G *ᵥ x)) :
    x ∈ transmissionOrthogonal G := by
  have hμ := (maxEigenvalue_symNormalizedResistanceLaplacian_pos hG).ne'
  rw [mem_transmissionOrthogonal_iff_dotProduct]
  have h1 : (1 : V → ℝ) ⬝ᵥ (resistanceLaplacian G *ᵥ x) = 0 := by
    rw [(isSymm_resistanceLaplacian G).dotProduct_mulVec_comm, dotProduct_comm,
      resistanceLaplacian_mulVec_one, zero_dotProduct]
  rw [heig, dotProduct_smul, smul_eq_mul] at h1
  exact (mul_eq_zero.mp h1).resolve_left hμ

/-- The discrete **NRC indicator vector** assigning `t(A)⁻¹` on `A` and `-t(B)⁻¹` outside `A`. -/
noncomputable def nrcIndicator (G : SimpleGraph V) (A B : Finset V) : V → ℝ :=
  fun i ↦ if i ∈ A then (transmissionVolume G A)⁻¹ else -(transmissionVolume G B)⁻¹
theorem nrcIndicator_def (G : SimpleGraph V) (A B : Finset V) :
    nrcIndicator G A B =
      fun i ↦ if i ∈ A then (transmissionVolume G A)⁻¹ else -(transmissionVolume G B)⁻¹ := by rfl
@[simp, grind =] theorem nrcIndicator_of_mem (G : SimpleGraph V) {A B : Finset V} {i : V}
    (hi : i ∈ A) : nrcIndicator G A B i = (transmissionVolume G A)⁻¹ := by simp [nrcIndicator, hi]
@[simp, grind =] theorem nrcIndicator_of_not_mem (G : SimpleGraph V) {A B : Finset V} {i : V}
    (hi : i ∉ A) : nrcIndicator G A B i = -(transmissionVolume G B)⁻¹ := by
  simp [nrcIndicator, hi]

theorem nrcIndicator_ne_zero {G : SimpleGraph V} (hG : G.Connected)
    {A B : Finset V} (hAB : IsNontrivialBipartition A B) :
    nrcIndicator G A B ≠ 0 := by
  have : Nontrivial V := hAB.nontrivial
  obtain ⟨a, ha⟩ := hAB.2.1; intro h0
  exact (inv_ne_zero (transmissionVolume_pos hG hAB.2.1).ne')
    (nrcIndicator_of_mem G ha ▸ congrFun h0 a)

theorem nrcIndicator_mem_transmissionOrthogonal {G : SimpleGraph V} (hG : G.Connected)
    {A B : Finset V} (hAB : IsNontrivialBipartition A B) :
    nrcIndicator G A B ∈ transmissionOrthogonal G := by
  have : Nontrivial V := hAB.nontrivial
  have htA : transmissionVolume G A ≠ 0 := (transmissionVolume_pos hG hAB.2.1).ne'
  have htB : transmissionVolume G B ≠ 0 := (transmissionVolume_pos hG hAB.2.2).ne'
  rw [mem_transmissionOrthogonal_iff, ← hAB.1.2, Finset.sum_union hAB.1.1]
  have hsumA : (∑ i ∈ A, resistanceTransmission G i * nrcIndicator G A B i) = 1 := by
    rw [Finset.sum_congr rfl fun i hi ↦ by rw [nrcIndicator_of_mem G hi], ← Finset.sum_mul,
      ← transmissionVolume_def, mul_inv_cancel₀ htA]
  have hsumB : (∑ j ∈ B, resistanceTransmission G j * nrcIndicator G A B j) = -1 := by
    rw [Finset.sum_congr rfl fun j hj ↦ by
      rw [nrcIndicator_of_not_mem G (hAB.1.mem_right_iff_not_mem_left.mp hj)]]
    simp only [mul_neg, Finset.sum_neg_distrib, ← Finset.sum_mul, ← transmissionVolume_def,
      mul_inv_cancel₀ htB]
  linarith

theorem dotProduct_resistanceLaplacian_nrcIndicator (G : SimpleGraph V)
    {A B : Finset V} (hAB : IsBipartition A B) :
    nrcIndicator G A B ⬝ᵥ (resistanceLaplacian G *ᵥ nrcIndicator G A B) =
      resistanceCut G A B * ((transmissionVolume G A)⁻¹ + (transmissionVolume G B)⁻¹) ^ 2 := by
  rw [dotProduct_resistanceLaplacian_of_isBipartition G hAB
    (fun _ hi ↦ nrcIndicator_of_mem G hi)
    (fun _ hj ↦ nrcIndicator_of_not_mem G (hAB.mem_right_iff_not_mem_left.mp hj))]; ring

theorem dotProduct_resistanceTransmissionMatrix_nrcIndicator {G : SimpleGraph V}
    (hG : G.Connected) {A B : Finset V} (hAB : IsNontrivialBipartition A B) :
    nrcIndicator G A B ⬝ᵥ (resistanceTransmissionMatrix G *ᵥ nrcIndicator G A B) =
      (transmissionVolume G A)⁻¹ + (transmissionVolume G B)⁻¹ := by
  have : Nontrivial V := hAB.nontrivial
  have htA : transmissionVolume G A ≠ 0 := (transmissionVolume_pos hG hAB.2.1).ne'
  have htB : transmissionVolume G B ≠ 0 := (transmissionVolume_pos hG hAB.2.2).ne'
  simp only [dotProduct, resistanceTransmissionMatrix_def, Matrix.mulVec_diagonal]
  rw [← hAB.1.2, Finset.sum_union hAB.1.1]
  have hsumA : (∑ i ∈ A, nrcIndicator G A B i *
      (resistanceTransmission G i * nrcIndicator G A B i)) = (transmissionVolume G A)⁻¹ := by
    have ha : ∀ i ∈ A, nrcIndicator G A B i *
        (resistanceTransmission G i * nrcIndicator G A B i) =
        resistanceTransmission G i * ((transmissionVolume G A)⁻¹ * (transmissionVolume G A)⁻¹) :=
      fun i hi ↦ by rw [nrcIndicator_of_mem G hi]; ring
    rw [Finset.sum_congr rfl ha, ← Finset.sum_mul, ← transmissionVolume_def, ← mul_assoc,
      mul_inv_cancel₀ htA, one_mul]
  have hsumB : (∑ j ∈ B, nrcIndicator G A B j *
      (resistanceTransmission G j * nrcIndicator G A B j)) = (transmissionVolume G B)⁻¹ := by
    have hc : ∀ j ∈ B, nrcIndicator G A B j *
        (resistanceTransmission G j * nrcIndicator G A B j) =
        resistanceTransmission G j * ((transmissionVolume G B)⁻¹ * (transmissionVolume G B)⁻¹) :=
      fun j hj ↦ by rw [nrcIndicator_of_not_mem G (hAB.1.mem_right_iff_not_mem_left.mp hj)]; ring
    rw [Finset.sum_congr rfl hc, ← Finset.sum_mul, ← transmissionVolume_def, ← mul_assoc,
      mul_inv_cancel₀ htB, one_mul]
  rw [hsumA, hsumB]

theorem dotProduct_resistanceTransmissionMatrix_nrcIndicator_pos {G : SimpleGraph V}
    (hG : G.Connected) {A B : Finset V} (hAB : IsNontrivialBipartition A B) :
    0 < nrcIndicator G A B ⬝ᵥ (resistanceTransmissionMatrix G *ᵥ nrcIndicator G A B) := by
  have : Nontrivial V := hAB.nontrivial
  have htA : 0 < transmissionVolume G A := transmissionVolume_pos hG hAB.2.1
  have htB : 0 < transmissionVolume G B := transmissionVolume_pos hG hAB.2.2
  rw [dotProduct_resistanceTransmissionMatrix_nrcIndicator hG hAB]; positivity

/-- **Exact generalized Rayleigh quotient representation of `NRC(A, B)`**:
`(x ⬝ᵥ (𝓡 *ᵥ x)) / (x ⬝ᵥ (𝓣 *ᵥ x)) = NRC(A, B)` for `x = nrcIndicator G A B`. -/
theorem generalizedRayleigh_nrcIndicator_eq {G : SimpleGraph V} (hG : G.Connected)
    {A B : Finset V} (hAB : IsNontrivialBipartition A B) :
    (nrcIndicator G A B ⬝ᵥ (resistanceLaplacian G *ᵥ nrcIndicator G A B)) /
        (nrcIndicator G A B ⬝ᵥ (resistanceTransmissionMatrix G *ᵥ nrcIndicator G A B)) =
      normalizedResistanceCut G A B := by
  have hpos := dotProduct_resistanceTransmissionMatrix_nrcIndicator_pos hG hAB
  rw [dotProduct_resistanceTransmissionMatrix_nrcIndicator hG hAB] at hpos ⊢
  rw [dotProduct_resistanceLaplacian_nrcIndicator G hAB.1, normalizedResistanceCut_def, sq,
    ← mul_assoc, mul_div_cancel_right₀ _ hpos.ne']

/-- **Continuous spectral relaxation of the normalized resistance cut (`IsGreatest` form).** -/
theorem isGreatest_nrc_continuous_relaxation [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) :
    IsGreatest
      ((fun x : V → ℝ ↦
          (x ⬝ᵥ (resistanceLaplacian G *ᵥ x)) /
            (x ⬝ᵥ (resistanceTransmissionMatrix G *ᵥ x))) ''
        {x : V → ℝ | x ≠ 0 ∧ x ∈ transmissionOrthogonal G})
      (isSymm_symNormalizedResistanceLaplacian G).maxEigenvalue := by
  refine ⟨?_, ?_⟩
  · obtain ⟨y, hy1, heig⟩ :=
      (isSymm_symNormalizedResistanceLaplacian G).exists_unit_eigenvector_maxEigenvalue
    let x : V → ℝ := resistanceTransmissionInvSqrt G *ᵥ y
    have hsqrt_x : resistanceTransmissionSqrt G *ᵥ x = y :=
      resistanceTransmissionSqrt_mulVec_invSqrt hG y
    have hy_ne : y ≠ 0 := fun h0 ↦ by simp [h0] at hy1
    have hx_ne : x ≠ 0 := fun h0 ↦ hy_ne (by rw [← hsqrt_x, h0, Matrix.mulVec_zero])
    have heig_gen : resistanceLaplacian G *ᵥ x =
        (isSymm_symNormalizedResistanceLaplacian G).maxEigenvalue •
          (resistanceTransmissionMatrix G *ᵥ x) :=
      (symNormalizedResistanceLaplacian_mulVec_sqrt_iff hG _ x).mp (hsqrt_x ▸ heig)
    have hxT : x ⬝ᵥ (resistanceTransmissionMatrix G *ᵥ x) = 1 := by
      rw [← dotProduct_resistanceTransmissionSqrt_mulVec_self, hsqrt_x, hy1]
    refine ⟨x, ⟨hx_ne, mem_transmissionOrthogonal_of_generalized_eigenvector hG heig_gen⟩, ?_⟩
    dsimp only; rw [heig_gen, dotProduct_smul, smul_eq_mul, hxT, mul_one, div_one]
  · rintro _ ⟨x, ⟨hx_ne, -⟩, rfl⟩
    have hxT_pos : 0 < x ⬝ᵥ (resistanceTransmissionMatrix G *ᵥ x) := by
      simpa only [star_trivial] using
        (posDef_resistanceTransmissionMatrix hG).dotProduct_mulVec_pos hx_ne
    rw [div_le_iff₀ hxT_pos, ← dotProduct_symNormalizedResistanceLaplacian_sqrt_mulVec hG,
      ← dotProduct_resistanceTransmissionSqrt_mulVec_self]
    exact (isSymm_symNormalizedResistanceLaplacian G).dotProduct_mulVec_le_maxEigenvalue_mul _

/-- **Continuous spectral relaxation of the normalized resistance cut (`sSup` form).** -/
theorem maxEigenvalue_symNormalized_eq_sSup_nrc_relaxation [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) :
    (isSymm_symNormalizedResistanceLaplacian G).maxEigenvalue =
      sSup ((fun x : V → ℝ ↦
          (x ⬝ᵥ (resistanceLaplacian G *ᵥ x)) /
            (x ⬝ᵥ (resistanceTransmissionMatrix G *ᵥ x))) ''
        {x : V → ℝ | x ≠ 0 ∧ x ∈ transmissionOrthogonal G}) :=
  (isGreatest_nrc_continuous_relaxation hG).csSup_eq.symm

/-- **Spectral upper bound on the normalized resistance cut**: `NRC(A, B) ≤ λ_max(𝓡^sym)` for
every nontrivial bipartition `(A, B)` of a connected graph. -/
theorem normalizedResistanceCut_le_maxEigenvalue {G : SimpleGraph V} (hG : G.Connected)
    {A B : Finset V} (hAB : IsNontrivialBipartition A B) :
    normalizedResistanceCut G A B ≤
      (isSymm_symNormalizedResistanceLaplacian G).maxEigenvalue := by
  have : Nontrivial V := hAB.nontrivial
  rw [← generalizedRayleigh_nrcIndicator_eq hG hAB]
  exact (isGreatest_nrc_continuous_relaxation hG).2
    ⟨nrcIndicator G A B, ⟨nrcIndicator_ne_zero hG hAB,
      nrcIndicator_mem_transmissionOrthogonal hG hAB⟩, rfl⟩

theorem sSup_normalizedResistanceCut_le_maxEigenvalue [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) :
    sSup {r : ℝ | ∃ A B : Finset V, IsNontrivialBipartition A B ∧
        normalizedResistanceCut G A B = r} ≤
      (isSymm_symNormalizedResistanceLaplacian G).maxEigenvalue := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  have hbi₀ : IsNontrivialBipartition ({u} : Finset V) ({u}ᶜ : Finset V) :=
    ⟨⟨disjoint_compl_right, Finset.union_compl _⟩, Finset.singleton_nonempty u,
      ⟨v, by simp [huv.symm]⟩⟩
  refine csSup_le ⟨normalizedResistanceCut G {u} {u}ᶜ, {u}, {u}ᶜ, hbi₀, rfl⟩ ?_
  rintro _ ⟨A, B, hAB, rfl⟩; exact normalizedResistanceCut_le_maxEigenvalue hG hAB

/-- **Characterization of `λ_max(𝓡^sym)` as the largest generalized eigenvalue `μ_max^(𝓣)` of
`(𝓡, 𝓣)`.** -/
theorem maxEigenvalue_symNormalized_is_max_generalizedEigenvalue [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) :
    (∃ x : V → ℝ, x ≠ 0 ∧ x ∈ transmissionOrthogonal G ∧
        resistanceLaplacian G *ᵥ x =
          (isSymm_symNormalizedResistanceLaplacian G).maxEigenvalue •
            (resistanceTransmissionMatrix G *ᵥ x)) ∧
      (∀ (μ : ℝ) (x : V → ℝ), x ≠ 0 →
        resistanceLaplacian G *ᵥ x = μ • (resistanceTransmissionMatrix G *ᵥ x) →
          μ ≤ (isSymm_symNormalizedResistanceLaplacian G).maxEigenvalue) := by
  refine ⟨?_, fun μ x hx_ne heig ↦ ?_⟩
  · obtain ⟨y, hy1, heig⟩ :=
      (isSymm_symNormalizedResistanceLaplacian G).exists_unit_eigenvector_maxEigenvalue
    let x : V → ℝ := resistanceTransmissionInvSqrt G *ᵥ y
    have hsqrt_x : resistanceTransmissionSqrt G *ᵥ x = y :=
      resistanceTransmissionSqrt_mulVec_invSqrt hG y
    have hy_ne : y ≠ 0 := fun h0 ↦ by simp [h0] at hy1
    have hx_ne : x ≠ 0 := fun h0 ↦ hy_ne (by rw [← hsqrt_x, h0, Matrix.mulVec_zero])
    have heig_gen : resistanceLaplacian G *ᵥ x =
        (isSymm_symNormalizedResistanceLaplacian G).maxEigenvalue •
          (resistanceTransmissionMatrix G *ᵥ x) :=
      (symNormalizedResistanceLaplacian_mulVec_sqrt_iff hG _ x).mp (hsqrt_x ▸ heig)
    exact ⟨x, hx_ne, mem_transmissionOrthogonal_of_generalized_eigenvector hG heig_gen, heig_gen⟩
  · let y : V → ℝ := resistanceTransmissionSqrt G *ᵥ x
    have hy_ne : y ≠ 0 := fun h0 ↦ hx_ne <| by
      rw [← resistanceTransmissionInvSqrt_mulVec_sqrt hG x]
      change resistanceTransmissionInvSqrt G *ᵥ y = 0; rw [h0, Matrix.mulVec_zero]
    exact ((isSymm_symNormalizedResistanceLaplacian G).eigenvalue_mem_Icc_of_mulVec_eq_smul
      hy_ne ((symNormalizedResistanceLaplacian_mulVec_sqrt_iff hG μ x).mpr heig)).2

/-- **Characterization of continuous NRC relaxation maximizers as generalized eigenvectors.** -/
theorem maximizer_nrc_relaxation_iff_generalized_eigenvector [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) (x : V → ℝ) :
    (x ≠ 0 ∧ x ∈ transmissionOrthogonal G ∧
        ∀ y : V → ℝ, y ≠ 0 → y ∈ transmissionOrthogonal G →
          (y ⬝ᵥ (resistanceLaplacian G *ᵥ y)) /
              (y ⬝ᵥ (resistanceTransmissionMatrix G *ᵥ y)) ≤
            (x ⬝ᵥ (resistanceLaplacian G *ᵥ x)) /
              (x ⬝ᵥ (resistanceTransmissionMatrix G *ᵥ x))) ↔
      (x ≠ 0 ∧ resistanceLaplacian G *ᵥ x =
        (isSymm_symNormalizedResistanceLaplacian G).maxEigenvalue •
          (resistanceTransmissionMatrix G *ᵥ x)) := by
  have hgreat := isGreatest_nrc_continuous_relaxation hG
  refine ⟨fun ⟨hx_ne, hx_orth, hmax⟩ ↦ ⟨hx_ne, ?_⟩, fun ⟨hx_ne, heig⟩ ↦ ?_⟩
  · rcases hgreat.1 with ⟨x₀, ⟨hx₀_ne, hx₀_orth⟩, hx₀_eq⟩
    dsimp only at hx₀_eq
    have hquot_eq : (x ⬝ᵥ (resistanceLaplacian G *ᵥ x)) /
          (x ⬝ᵥ (resistanceTransmissionMatrix G *ᵥ x)) =
        (isSymm_symNormalizedResistanceLaplacian G).maxEigenvalue :=
      le_antisymm (hgreat.2 ⟨x, ⟨hx_ne, hx_orth⟩, rfl⟩) (hx₀_eq ▸ hmax x₀ hx₀_ne hx₀_orth)
    have hxT_pos : 0 < x ⬝ᵥ (resistanceTransmissionMatrix G *ᵥ x) := by
      simpa only [star_trivial] using
        (posDef_resistanceTransmissionMatrix hG).dotProduct_mulVec_pos hx_ne
    have hdot : (resistanceTransmissionSqrt G *ᵥ x) ⬝ᵥ
          (symNormalizedResistanceLaplacian G *ᵥ (resistanceTransmissionSqrt G *ᵥ x)) =
        (isSymm_symNormalizedResistanceLaplacian G).maxEigenvalue *
          ((resistanceTransmissionSqrt G *ᵥ x) ⬝ᵥ (resistanceTransmissionSqrt G *ᵥ x)) := by
      rw [dotProduct_symNormalizedResistanceLaplacian_sqrt_mulVec hG,
        dotProduct_resistanceTransmissionSqrt_mulVec_self]
      exact (div_eq_iff hxT_pos.ne').mp hquot_eq
    have heig_sym :=
      (isSymm_symNormalizedResistanceLaplacian G).mulVec_eq_maxEigenvalue_smul_of_dotProduct hdot
    exact (symNormalizedResistanceLaplacian_mulVec_sqrt_iff hG _ x).mp heig_sym
  · refine ⟨hx_ne, mem_transmissionOrthogonal_of_generalized_eigenvector hG heig,
      fun y hy_ne hy_orth ↦ ?_⟩
    have hxT_pos : 0 < x ⬝ᵥ (resistanceTransmissionMatrix G *ᵥ x) := by
      simpa only [star_trivial] using
        (posDef_resistanceTransmissionMatrix hG).dotProduct_mulVec_pos hx_ne
    rw [show (x ⬝ᵥ (resistanceLaplacian G *ᵥ x)) /
          (x ⬝ᵥ (resistanceTransmissionMatrix G *ᵥ x)) =
        (isSymm_symNormalizedResistanceLaplacian G).maxEigenvalue by
      rw [heig, dotProduct_smul, smul_eq_mul, mul_div_cancel_right₀ _ hxT_pos.ne']]
    exact hgreat.2 ⟨y, ⟨hy_ne, hy_orth⟩, rfl⟩

end SymNormalizedAndNRC

/-! ### 3. Concrete Non-Regular Connected Witness on `SimpleGraph.pathGraph 4` -/

section Witness

/-- `SimpleGraph.pathGraph 4` is connected and non-regular (`deg(0) = 1 ≠ 2 = deg(1)`). -/
theorem connected_and_nonregular_pathGraph_four :
    (SimpleGraph.pathGraph 4).Connected ∧
      (SimpleGraph.pathGraph 4).degree 0 ≠ (SimpleGraph.pathGraph 4).degree 1 :=
  ⟨SimpleGraph.connected_pathGraph_add_one 3, by decide⟩

/-- The bipartition `({0, 1}, {2, 3})` of `Fin 4` is both balanced and nontrivial. -/
theorem isBalanced_and_nontrivial_bipartition_pathGraph_four :
    IsBalancedBipartition ({0, 1} : Finset (Fin 4)) ({2, 3} : Finset (Fin 4)) ∧
      IsNontrivialBipartition ({0, 1} : Finset (Fin 4)) ({2, 3} : Finset (Fin 4)) := by
  have hbal : IsBalancedBipartition ({0, 1} : Finset (Fin 4)) ({2, 3} : Finset (Fin 4)) := by
    rw [isBalancedBipartition_iff, isBipartition_iff]; decide
  exact ⟨hbal, hbal.isNontrivialBipartition⟩

/-- **Simultaneous non-vacuity witness on `SimpleGraph.pathGraph 4` (`Fin 4`)**:
for `A = {0, 1}` and `B = {2, 3}`, both `RRC(P_4, A, B)` and `NRC(P_4, A, B)` are strictly
positive and bounded above by `λ_max(𝓡(P_4))` and `λ_max(𝓡^sym(P_4))` respectively. -/
theorem pathGraph_four_partition_witness :
    0 < resistanceRatioCut (SimpleGraph.pathGraph 4) {0, 1} {2, 3} ∧
      resistanceRatioCut (SimpleGraph.pathGraph 4) {0, 1} {2, 3} ≤
        (isSymm_resistanceLaplacian (SimpleGraph.pathGraph 4)).maxEigenvalue ∧
      0 < normalizedResistanceCut (SimpleGraph.pathGraph 4) {0, 1} {2, 3} ∧
      normalizedResistanceCut (SimpleGraph.pathGraph 4) {0, 1} {2, 3} ≤
        (isSymm_symNormalizedResistanceLaplacian (SimpleGraph.pathGraph 4)).maxEigenvalue := by
  have hconn : (SimpleGraph.pathGraph 4).Connected := SimpleGraph.connected_pathGraph_add_one 3
  obtain ⟨hbal, hnt⟩ := isBalanced_and_nontrivial_bipartition_pathGraph_four
  exact ⟨resistanceRatioCut_pos hconn hnt.2.1 hnt.2.2 hnt.1.1,
    resistanceRatioCut_le_maxEigenvalue (SimpleGraph.pathGraph 4) hbal,
    normalizedResistanceCut_pos hconn hnt,
    normalizedResistanceCut_le_maxEigenvalue hconn hnt⟩

end Witness

end Papers.arxiv_2609_04768
