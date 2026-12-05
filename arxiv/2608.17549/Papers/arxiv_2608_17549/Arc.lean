module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kania, Jerzy Kąkol,
   "Pointwise function spaces over compacta are not weak Banach spaces", arXiv:2608.17549,
   https://arxiv.org/abs/2608.17549. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.SpreadingBasis.Basic
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank

import PaperLib.Analysis.NormedSpace.WeakTopology
import PaperLib.Analysis.Normed.SpreadingBasis.MazurSelection
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.UnitInterval

/-!
# Linearly Independent Dual Arc in the Dual Unit Ball

This module formalizes Lemma `lem:arc` from Kania and Kąkol, *Pointwise function spaces over
compacta are not weak Banach spaces* (`arXiv:2608.17549`), under standard Lean axioms.

Given an infinite-dimensional real normed space `E`, Mazur's basic-sequence selection theorem on
the Banach dual `StrongDual ℝ E` supplies a normalized basic sequence `(ν j)_{j ∈ ℕ}`. Setting
`μ t = ∑' j, (1 / 2) ^ (j + 1) * t ^ j • ν j` for `t ∈ [0, 1]` yields a `1`-Lipschitz embedding
into the closed dual unit ball whose image `P = arcSet hE` is homeomorphic to `[0, 1]`, avoids
`0`, is linearly independent over `ℝ` (hence meets every `r`-dimensional subspace of `E*` in at
most `r` points), and has coinciding norm and weak-star subspace topologies. Note that
completeness of `E` is not needed in this module because `StrongDual ℝ E` is always complete.

## Main declarations

* `Papers.arxiv_2608_17549.dualBasicSeq`: Normalized basic sequence in `StrongDual ℝ E`.
* `Papers.arxiv_2608_17549.arcMap`: Explicit `1`-Lipschitz curve `[0, 1] → StrongDual ℝ E`.
* `Papers.arxiv_2608_17549.arcSet`: Image `P = Set.range (arcMap hE)` in the dual unit ball.
* `Papers.arxiv_2608_17549.arcHomeomorph`: Canonical homeomorphism `Set.Icc (0 : ℝ) 1 ≃ₜ P`.
* `Papers.arxiv_2608_17549.finite_and_ncard_inter_arcSet_le`: Finite-dimensional intersection
  cardinality bound `|V ∩ P| ≤ finrank ℝ V`.
* `Papers.arxiv_2608_17549.instTopologicalSpace_arcSet_eq_weakStar`: Coincidence of the norm
  and weak-star subspace topologies on `P`.
* `Papers.arxiv_2608_17549.lem_arc`: Combined existence statement of Lemma `lem:arc`.

## Source correspondence

* `main.tex` (`\label{lem:arc}`, lines 161–206):
  `arcMap`, `arcSet`, `arcHomeomorph`, `finite_and_ncard_inter_arcSet_le`,
  `instTopologicalSpace_arcSet_eq_weakStar`, and `lem_arc`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_17549

open scoped BigOperators Matrix Topology

private lemma hasSum_half_pow_succ :
    HasSum (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + 1)) 1 := by
  have h := hasSum_geometric_two.mul_left ((1 : ℝ) / 2)
  simpa [pow_succ'] using h

private lemma hasSum_mul_half_pow_succ :
    HasSum (fun j : ℕ ↦ (j : ℝ) * (1 / 2 : ℝ) ^ (j + 1)) 1 := by
  have hnorm : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).mul_left ((1 : ℝ) / 2)
  have hval : (1 / 2 : ℝ) * ((1 / 2 : ℝ) / (1 - 1 / 2) ^ 2) = 1 := by norm_num
  rw [hval] at h
  refine h.congr_fun fun j ↦ ?_
  rw [pow_succ']
  ring

private lemma abs_pow_sub_pow_le {t s : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∀ j : ℕ, |t ^ j - s ^ j| ≤ (j : ℝ) * |t - s|
  | 0 => by simp
  | j + 1 => by
    have hts : t ^ (j + 1) - s ^ (j + 1) = (t - s) * t ^ j + s * (t ^ j - s ^ j) := by ring
    have htj_abs : |t ^ j| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg ht0 j)]
      exact pow_le_one₀ ht0 ht1
    have hs_abs : |s| ≤ 1 := by
      rw [abs_of_nonneg hs0]
      exact hs1
    calc |t ^ (j + 1) - s ^ (j + 1)|
        = |(t - s) * t ^ j + s * (t ^ j - s ^ j)| := by rw [hts]
      _ ≤ |(t - s) * t ^ j| + |s * (t ^ j - s ^ j)| := abs_add_le _ _
      _ = |t - s| * |t ^ j| + |s| * |t ^ j - s ^ j| := by rw [abs_mul, abs_mul]
      _ ≤ |t - s| * 1 + 1 * ((j : ℝ) * |t - s|) := by
          gcongr
          exact abs_pow_sub_pow_le ht0 ht1 hs0 hs1 j
      _ = ((j + 1 : ℕ) : ℝ) * |t - s| := by push_cast; ring

section ArcConstruction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Chosen normalized basic sequence in `StrongDual ℝ E` supplied by Mazur's selection theorem
when `E` is infinite-dimensional. -/
noncomputable def dualBasicSeq (hE : ¬ FiniteDimensional ℝ E) : ℕ → StrongDual ℝ E :=
  (PaperLib.NormedSpace.exists_normalized_isBasicSequence
    (NormedSpace.not_finiteDimensional_strongDual_of_not_finiteDimensional hE)).choose

/-- Each term of `dualBasicSeq hE` has dual operator norm `1`. -/
theorem dualBasicSeq_norm (hE : ¬ FiniteDimensional ℝ E) (j : ℕ) :
    ‖dualBasicSeq hE j‖ = 1 :=
  (PaperLib.NormedSpace.exists_normalized_isBasicSequence
    (NormedSpace.not_finiteDimensional_strongDual_of_not_finiteDimensional hE)).choose_spec.1 j

/-- `dualBasicSeq hE` is a basic sequence in `StrongDual ℝ E`. -/
theorem isBasicSequence_dualBasicSeq (hE : ¬ FiniteDimensional ℝ E) :
    PaperLib.NormedSpace.IsBasicSequence (dualBasicSeq hE) :=
  (PaperLib.NormedSpace.exists_normalized_isBasicSequence
    (NormedSpace.not_finiteDimensional_strongDual_of_not_finiteDimensional hE)).choose_spec.2

/-- Explicit norm-continuous parametrization `[0, 1] → StrongDual ℝ E` defined by
`t ↦ ∑' j, (1 / 2) ^ (j + 1) * t ^ j • dualBasicSeq hE j`. -/
noncomputable def arcMap (hE : ¬ FiniteDimensional ℝ E) (t : Set.Icc (0 : ℝ) 1) :
    StrongDual ℝ E :=
  ∑' j : ℕ, ((1 / 2 : ℝ) ^ (j + 1) * (t : ℝ) ^ j) • dualBasicSeq hE j

theorem arcMap_def (hE : ¬ FiniteDimensional ℝ E) (t : Set.Icc (0 : ℝ) 1) :
    arcMap hE t = ∑' j : ℕ, ((1 / 2 : ℝ) ^ (j + 1) * (t : ℝ) ^ j) • dualBasicSeq hE j := by
  rfl

private lemma norm_arcTerm_le (hE : ¬ FiniteDimensional ℝ E) (t : Set.Icc (0 : ℝ) 1) (j : ℕ) :
    ‖((1 / 2 : ℝ) ^ (j + 1) * (t : ℝ) ^ j) • dualBasicSeq hE j‖ ≤ (1 / 2 : ℝ) ^ (j + 1) := by
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have hpow_nonneg : 0 ≤ (1 / 2 : ℝ) ^ (j + 1) * (t : ℝ) ^ j :=
    mul_nonneg (by positivity) (pow_nonneg ht0 j)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hpow_nonneg, dualBasicSeq_norm, mul_one]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ ht0 ht1)

private lemma summable_arcTerm (hE : ¬ FiniteDimensional ℝ E) (t : Set.Icc (0 : ℝ) 1) :
    Summable (fun j : ℕ ↦ ((1 / 2 : ℝ) ^ (j + 1) * (t : ℝ) ^ j) • dualBasicSeq hE j) :=
  Summable.of_norm_bounded hasSum_half_pow_succ.summable (norm_arcTerm_le hE t)

/-- The defining series for `arcMap hE t` converges unconditionally in norm to `arcMap hE t`. -/
theorem hasSum_arcMap (hE : ¬ FiniteDimensional ℝ E) (t : Set.Icc (0 : ℝ) 1) :
    HasSum (fun j : ℕ ↦ ((1 / 2 : ℝ) ^ (j + 1) * (t : ℝ) ^ j) • dualBasicSeq hE j)
      (arcMap hE t) :=
  (summable_arcTerm hE t).hasSum

/-- Every point on `arcMap hE` has dual norm at most `1`. -/
theorem norm_arcMap_le_one (hE : ¬ FiniteDimensional ℝ E) (t : Set.Icc (0 : ℝ) 1) :
    ‖arcMap hE t‖ ≤ 1 := by
  rw [arcMap_def]
  exact tsum_of_norm_bounded hasSum_half_pow_succ (norm_arcTerm_le hE t)

/-- Every point on `arcMap hE` lies in the closed unit ball of `StrongDual ℝ E`. -/
theorem arcMap_mem_closedBall (hE : ¬ FiniteDimensional ℝ E) (t : Set.Icc (0 : ℝ) 1) :
    arcMap hE t ∈ Metric.closedBall (0 : StrongDual ℝ E) 1 := by
  simpa [Metric.mem_closedBall, dist_zero_right] using norm_arcMap_le_one hE t

/-- Explicit `1`-Lipschitz estimate `‖arcMap hE t - arcMap hE s‖ ≤ |t - s|` on `[0, 1]`. -/
theorem norm_arcMap_sub_le (hE : ¬ FiniteDimensional ℝ E) (t s : Set.Icc (0 : ℝ) 1) :
    ‖arcMap hE t - arcMap hE s‖ ≤ |(t : ℝ) - (s : ℝ)| := by
  have hsub : HasSum
      (fun j : ℕ ↦ ((1 / 2 : ℝ) ^ (j + 1) * ((t : ℝ) ^ j - (s : ℝ) ^ j)) • dualBasicSeq hE j)
      (arcMap hE t - arcMap hE s) := by
    refine ((hasSum_arcMap hE t).sub (hasSum_arcMap hE s)).congr_fun fun j ↦ ?_
    rw [← sub_smul]
    congr 1
    ring
  have hdom : HasSum (fun j : ℕ ↦ |(t : ℝ) - (s : ℝ)| * ((j : ℝ) * (1 / 2 : ℝ) ^ (j + 1)))
      |(t : ℝ) - (s : ℝ)| := by
    simpa [mul_one] using hasSum_mul_half_pow_succ.mul_left |(t : ℝ) - (s : ℝ)|
  rw [← hsub.tsum_eq]
  refine tsum_of_norm_bounded hdom fun j ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, dualBasicSeq_norm, mul_one, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) ^ (j + 1))]
  have hpow := abs_pow_sub_pow_le t.2.1 t.2.2 s.2.1 s.2.2 j
  calc (1 / 2 : ℝ) ^ (j + 1) * |(t : ℝ) ^ j - (s : ℝ) ^ j|
      ≤ (1 / 2 : ℝ) ^ (j + 1) * ((j : ℝ) * |(t : ℝ) - (s : ℝ)|) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = |(t : ℝ) - (s : ℝ)| * ((j : ℝ) * (1 / 2 : ℝ) ^ (j + 1)) := by ring

/-- `arcMap hE` is continuous with respect to the norm topology on `StrongDual ℝ E`. -/
theorem continuous_arcMap (hE : ¬ FiniteDimensional ℝ E) : Continuous (arcMap hE) := by
  rw [Metric.continuous_iff]
  intro t ε hε
  refine ⟨ε, hε, fun s hst ↦ ?_⟩
  have hdist : |(s : ℝ) - (t : ℝ)| < ε := by
    simpa [Subtype.dist_eq, Real.dist_eq] using hst
  rw [dist_eq_norm]
  exact (norm_arcMap_sub_le hE s t).trans_lt hdist

/-- The family `arcMap hE : [0, 1] → StrongDual ℝ E` is linearly independent over `ℝ`. -/
theorem linearIndependent_arcMap (hE : ¬ FiniteDimensional ℝ E) :
    LinearIndependent ℝ (arcMap hE) := by
  classical
  refine linearIndependent_iff.mpr fun l hl ↦ ?_
  let q : ℕ := l.support.card
  let e : Fin q ≃ l.support := l.support.equivFin.symm
  let pts : Fin q → ℝ := fun i ↦ ((e i : l.support).1 : ℝ)
  let a : Fin q → ℝ := fun i ↦ l (e i).1
  have hpts_inj : Function.Injective pts := by
    intro i j hij
    apply e.injective
    apply Subtype.ext
    apply Subtype.ext
    exact hij
  have hsum_zero : ∑ i : Fin q, a i • arcMap hE (e i).1 = 0 := by
    have hconv : ∑ i : Fin q, a i • arcMap hE (e i).1 =
        ∑ x ∈ l.support, l x • arcMap hE x := by
      rw [← Finset.sum_attach l.support]
      exact e.sum_comp fun x ↦ l x.1 • arcMap hE x.1
    rw [hconv]
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using hl
  have hseries : HasSum
      (fun j : ℕ ↦ (∑ i : Fin q, a i * (1 / 2 : ℝ) ^ (j + 1) * pts i ^ j) • dualBasicSeq hE j)
      0 := by
    have hsum_i : ∀ i : Fin q, HasSum
        (fun j : ℕ ↦ (a i * (1 / 2 : ℝ) ^ (j + 1) * pts i ^ j) • dualBasicSeq hE j)
        (a i • arcMap hE (e i).1) := by
      intro i
      refine ((hasSum_arcMap hE (e i).1).const_smul (a i)).congr_fun fun j ↦ ?_
      rw [smul_smul]
      congr 1
      ring
    have hfin : HasSum
        (fun j : ℕ ↦ ∑ i ∈ (Finset.univ : Finset (Fin q)),
          (a i * (1 / 2 : ℝ) ^ (j + 1) * pts i ^ j) • dualBasicSeq hE j)
        (∑ i ∈ (Finset.univ : Finset (Fin q)), a i • arcMap hE (e i).1) :=
      hasSum_sum fun i _ ↦ hsum_i i
    rw [hsum_zero] at hfin
    refine hfin.congr_fun fun j ↦ ?_
    rw [Finset.sum_smul]
  have hcoeff := (isBasicSequence_dualBasicSeq hE).eq_zero_of_hasSum hseries
  have hvan : ∀ j : ℕ, ∑ i : Fin q, pts i ^ j * a i = 0 := by
    intro j
    have hj := hcoeff j
    have hfactor : ∑ i : Fin q, a i * (1 / 2 : ℝ) ^ (j + 1) * pts i ^ j =
        (1 / 2 : ℝ) ^ (j + 1) * ∑ i : Fin q, pts i ^ j * a i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hfactor] at hj
    exact (mul_eq_zero.mp hj).resolve_left (by positivity)
  have hmulVec : (Matrix.vandermonde pts)ᵀ *ᵥ a = 0 := by
    ext j
    simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply] using
      hvan j.1
  have hdet : ((Matrix.vandermonde pts)ᵀ).det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hpts_inj
  have ha_zero : a = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hmulVec
  ext t
  by_cases ht : t ∈ l.support
  · have hi : a (e.symm ⟨t, ht⟩) = 0 := congr_fun ha_zero (e.symm ⟨t, ht⟩)
    simpa [a] using hi
  · exact Finsupp.notMem_support_iff.mp ht

/-- `arcMap hE` is injective on `[0, 1]`. -/
theorem injective_arcMap (hE : ¬ FiniteDimensional ℝ E) :
    Function.Injective (arcMap hE) :=
  (linearIndependent_arcMap hE).injective

/-- `arcMap hE` is a topological embedding of `[0, 1]` into `StrongDual ℝ E`. -/
theorem isEmbedding_arcMap (hE : ¬ FiniteDimensional ℝ E) :
    Topology.IsEmbedding (arcMap hE) :=
  ((continuous_arcMap hE).isClosedEmbedding (injective_arcMap hE)).isEmbedding

/-- The linearly independent norm-compact arc `P = Set.range (arcMap hE)` in `StrongDual ℝ E`. -/
noncomputable def arcSet (hE : ¬ FiniteDimensional ℝ E) : Set (StrongDual ℝ E) :=
  Set.range (arcMap hE)

theorem arcSet_def (hE : ¬ FiniteDimensional ℝ E) :
    arcSet hE = Set.range (arcMap hE) := by
  rfl

@[simp]
theorem mem_arcSet_iff {hE : ¬ FiniteDimensional ℝ E} {μ : StrongDual ℝ E} :
    μ ∈ arcSet hE ↔ ∃ t : Set.Icc (0 : ℝ) 1, arcMap hE t = μ := by
  exact Iff.rfl

/-- `arcSet hE` lies inside the closed unit ball of `StrongDual ℝ E`. -/
theorem arcSet_subset_closedBall (hE : ¬ FiniteDimensional ℝ E) :
    arcSet hE ⊆ Metric.closedBall (0 : StrongDual ℝ E) 1 := by
  rintro _ ⟨t, rfl⟩
  exact arcMap_mem_closedBall hE t

/-- `0` does not belong to `arcSet hE`. -/
theorem zero_notMem_arcSet (hE : ¬ FiniteDimensional ℝ E) :
    (0 : StrongDual ℝ E) ∉ arcSet hE := by
  rintro ⟨t, ht⟩
  exact (linearIndependent_arcMap hE).ne_zero t ht

/-- `arcSet hE` is norm-compact in `StrongDual ℝ E`. -/
theorem isCompact_arcSet (hE : ¬ FiniteDimensional ℝ E) : IsCompact (arcSet hE) := by
  exact isCompact_range (continuous_arcMap hE)

/-- `arcSet hE` is nonempty. -/
theorem nonempty_arcSet (hE : ¬ FiniteDimensional ℝ E) : (arcSet hE).Nonempty := by
  exact ⟨arcMap hE ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, rfl⟩

/-- `arcSet hE` is linearly independent over `ℝ`. -/
theorem linearIndepOn_arcSet (hE : ¬ FiniteDimensional ℝ E) :
    LinearIndepOn ℝ id (arcSet hE) := by
  exact (linearIndependent_arcMap hE).linearIndepOn_id

/-- Canonical homeomorphism between `[0, 1]` and `arcSet hE` (with the norm topology). -/
noncomputable def arcHomeomorph (hE : ¬ FiniteDimensional ℝ E) :
    Set.Icc (0 : ℝ) 1 ≃ₜ arcSet hE :=
  (isEmbedding_arcMap hE).toHomeomorph

@[simp]
theorem coe_arcHomeomorph_apply (hE : ¬ FiniteDimensional ℝ E) (t : Set.Icc (0 : ℝ) 1) :
    ((arcHomeomorph hE t : arcSet hE) : StrongDual ℝ E) = arcMap hE t := by
  rfl

/-- Any finite-dimensional subspace `V` of `StrongDual ℝ E` meets any linearly independent set `P`
in a finite set of cardinality at most `Module.finrank ℝ V`. -/
theorem finite_and_ncard_inter_le_finrank_of_linearIndepOn
    {P : Set (StrongDual ℝ E)} (hP : LinearIndepOn ℝ id P)
    (V : Submodule ℝ (StrongDual ℝ E)) [FiniteDimensional ℝ V] :
    ((V : Set (StrongDual ℝ E)) ∩ P).Finite ∧
      ((V : Set (StrongDual ℝ E)) ∩ P).ncard ≤ Module.finrank ℝ V := by
  classical
  let S : Set (StrongDual ℝ E) := (V : Set (StrongDual ℝ E)) ∩ P
  let toV : S → V := fun x ↦ ⟨x.1, x.2.1⟩
  have hli_S : LinearIndependent ℝ ((↑) : S → StrongDual ℝ E) :=
    hP.mono Set.inter_subset_right
  have hli_V : LinearIndependent ℝ toV :=
    LinearIndependent.of_comp V.subtype hli_S
  have hfin_type : Finite S := by
    by_contra hinf
    have : Infinite S := not_finite_iff_infinite.mp hinf
    exact Module.Finite.not_linearIndependent_of_infinite toV hli_V
  have hS_fin : S.Finite := Set.toFinite S
  let _ : Fintype S := Fintype.ofFinite S
  have hcard : Fintype.card S ≤ Module.finrank ℝ V := hli_V.fintype_card_le_finrank
  refine ⟨hS_fin, ?_⟩
  rw [Set.ncard_eq_toFinset_card S hS_fin, Set.Finite.card_toFinset]
  exact hcard

/-- Any finite-dimensional subspace `V ≤ StrongDual ℝ E` intersects `arcSet hE` in at most
`Module.finrank ℝ V` elements. -/
theorem finite_and_ncard_inter_arcSet_le (hE : ¬ FiniteDimensional ℝ E)
    (V : Submodule ℝ (StrongDual ℝ E)) [FiniteDimensional ℝ V] :
    ((V : Set (StrongDual ℝ E)) ∩ arcSet hE).Finite ∧
      ((V : Set (StrongDual ℝ E)) ∩ arcSet hE).ncard ≤ Module.finrank ℝ V := by
  exact finite_and_ncard_inter_le_finrank_of_linearIndepOn (linearIndepOn_arcSet hE) V

/-- The canonical inclusion of `arcSet hE` into `WeakDual ℝ E` is a topological embedding. -/
theorem isEmbedding_toWeakDual_arcSet (hE : ¬ FiniteDimensional ℝ E) :
    Topology.IsEmbedding (fun μ : arcSet hE ↦ StrongDual.toWeakDual μ.1) := by
  have : CompactSpace (arcSet hE) := isCompact_iff_compactSpace.mp (isCompact_arcSet hE)
  have hcont : Continuous (fun μ : arcSet hE ↦ StrongDual.toWeakDual μ.1) :=
    NormedSpace.Dual.toWeakDual_continuous.comp continuous_subtype_val
  have hinj : Function.Injective (fun μ : arcSet hE ↦ StrongDual.toWeakDual μ.1) :=
    StrongDual.toWeakDual.injective.comp Subtype.val_injective
  exact (hcont.isClosedEmbedding hinj).isEmbedding

/-- On `arcSet hE`, the norm subspace topology coincides with the weak-star subspace topology
induced via `StrongDual.toWeakDual : StrongDual ℝ E → WeakDual ℝ E`. -/
theorem instTopologicalSpace_arcSet_eq_weakStar (hE : ¬ FiniteDimensional ℝ E) :
    (inferInstance : TopologicalSpace (arcSet hE)) =
      TopologicalSpace.induced (fun μ : arcSet hE ↦ StrongDual.toWeakDual μ.1) inferInstance := by
  exact (isEmbedding_toWeakDual_arcSet hE).eq_induced

/-- **Linearly independent norm-compact dual arc**: in the dual of an infinite-dimensional real
normed space `E`, there is a norm-continuous map `μ : [0, 1] → StrongDual ℝ E` into the closed
dual unit ball whose image `P = Set.range μ` is homeomorphic to `[0, 1]`, does not contain `0`,
is linearly independent over `ℝ`, intersects every finite-dimensional subspace `V` of `E*` in a
finite set of size at most `finrank ℝ V`, and has coinciding norm and weak-star subspace
topologies. -/
theorem lem_arc (hE : ¬ FiniteDimensional ℝ E) :
    ∃ μ : Set.Icc (0 : ℝ) 1 → StrongDual ℝ E,
      Continuous μ ∧
        Set.range μ ⊆ Metric.closedBall (0 : StrongDual ℝ E) 1 ∧
        Nonempty (Set.range μ ≃ₜ Set.Icc (0 : ℝ) 1) ∧
        (0 : StrongDual ℝ E) ∉ Set.range μ ∧
        LinearIndepOn ℝ id (Set.range μ) ∧
        (∀ (V : Submodule ℝ (StrongDual ℝ E)) [FiniteDimensional ℝ V],
          ((V : Set (StrongDual ℝ E)) ∩ Set.range μ).Finite ∧
            ((V : Set (StrongDual ℝ E)) ∩ Set.range μ).ncard ≤ Module.finrank ℝ V) ∧
        (inferInstance : TopologicalSpace (Set.range μ)) =
          TopologicalSpace.induced
            (fun φ : Set.range μ ↦ StrongDual.toWeakDual φ.1) inferInstance := by
  exact ⟨arcMap hE, continuous_arcMap hE, arcSet_subset_closedBall hE,
    ⟨(arcHomeomorph hE).symm⟩, zero_notMem_arcSet hE, linearIndepOn_arcSet hE,
    fun V _ ↦ finite_and_ncard_inter_arcSet_le hE V,
    instTopologicalSpace_arcSet_eq_weakStar hE⟩

end ArcConstruction

end Papers.arxiv_2608_17549
