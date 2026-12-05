module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shankhadeep Mondal, R. N. Mohapatra,
   Jen-Chih Yao, "The structure of optimal dual frames for probabilistic erasures under
   Hilbert--Schmidt norm", arXiv:2606.14002, https://arxiv.org/abs/2606.14002. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shankhadeep Mondal, R. N. Mohapatra, and Jen-Chih Yao, "The structure of optimal dual frames for
probabilistic erasures under Hilbert--Schmidt norm", arXiv:2606.14002 (v1),
https://arxiv.org/abs/2606.14002. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2606_14002/README.md.
-/

public import Papers.arxiv_2606_14002.Preliminaries

/-!
# Optimal Dual Frames for Single Probabilistic Erasures

Sufficient conditions for probabilistic optimality and uniqueness of the canonical dual frame under
single and general `k`-erasures, tight-frame uniqueness under inversely proportional weights, a
non-tight uniqueness benchmark on `ℝ³`, a linear-dependence criterion refuting canonical-dual
optimality, unitary equivariance of probabilistic optimal duals, and the universal lower bound `1`
on the optimal single-erasure error, following the first half of Section 3 of
Mondal--Mohapatra--Yao (`arXiv:2606.14002v1`).

## Main declarations

* Peak-weight index partition & spans: `Papers.arxiv_2606_14002.maxWeightNorm`,
  `Papers.arxiv_2606_14002.maxWeightSet`, `Papers.arxiv_2606_14002.subMaxWeightSet`,
  `Papers.arxiv_2606_14002.maxWeightSpan`, `Papers.arxiv_2606_14002.subMaxWeightSpan`,
  `Papers.arxiv_2606_14002.probErasureError_one_canonDual`,
  `Papers.arxiv_2606_14002.maxWeightNorm_pos`.
* Canonical-dual optimality & uniqueness:
  `Papers.arxiv_2606_14002.isProbOptDual_one_canonDual_of_disjoint`,
  `Papers.arxiv_2606_14002.optDualSet_one_eq_singleton_canonDual`,
  `Papers.arxiv_2606_14002.probErasureError_one_canonDual_lt_of_ne`,
  `Papers.arxiv_2606_14002.optDualSet_eq_singleton_canonDual`,
  `Papers.arxiv_2606_14002.isProbOptDual_canonDual_of_disjoint`,
  `Papers.arxiv_2606_14002.optDualSet_one_eq_singleton_canonDual_of_isTight`,
  `Papers.arxiv_2606_14002.optDualSet_eq_singleton_canonDual_of_isTight`,
  `Papers.arxiv_2606_14002.isProbOptDual_canonDual_of_isTight`.
* Non-tight `ℝ³` uniqueness example: `Papers.arxiv_2606_14002.exampleThreePointFourFrame`,
  `Papers.arxiv_2606_14002.exampleThreePointFourProbs`,
  `Papers.arxiv_2606_14002.exampleThreePointFourWeights`,
  `Papers.arxiv_2606_14002.isFrame_exampleThreePointFour`,
  `Papers.arxiv_2606_14002.isProbErasureDist_exampleThreePointFour`,
  `Papers.arxiv_2606_14002.canonDual_exampleThreePointFour`,
  `Papers.arxiv_2606_14002.optDualSet_one_exampleThreePointFour`.
* Non-optimality of the canonical dual:
  `Papers.arxiv_2606_14002.exists_dualFrame_probErasureError_one_lt_canonDual`,
  `Papers.arxiv_2606_14002.not_isProbOptDual_one_canonDual`.
* Unitary invariance & optimal single-erasure lower bound:
  `Papers.arxiv_2606_14002.isProbOptDual_map_linearIsometryEquiv_iff`,
  `Papers.arxiv_2606_14002.isProbOptDual_one_map_linearIsometryEquiv_iff`,
  `Papers.arxiv_2606_14002.optDualSet_map_linearIsometryEquiv`,
  `Papers.arxiv_2606_14002.optProbErasureError_map_linearIsometryEquiv`,
  `Papers.arxiv_2606_14002.globalInfProbErasureError_map_linearIsometryEquiv`,
  `Papers.arxiv_2606_14002.one_le_optProbErasureError_one`,
  `Papers.arxiv_2606_14002.one_le_globalInfProbErasureError_one`.

## Source correspondence

Corresponds to Section 3 (lines 328--546) of `arXiv:2606.14002v1`:
* Peak-weight partition and subspaces `M`, `I_1`, `I_2`, `H_1`, `H_2` (lines 332--343):
  `Papers.arxiv_2606_14002.maxWeightNorm`, `Papers.arxiv_2606_14002.maxWeightSet`,
  `Papers.arxiv_2606_14002.subMaxWeightSet`, `Papers.arxiv_2606_14002.maxWeightSpan`,
  `Papers.arxiv_2606_14002.subMaxWeightSpan`.
* `\label{prop4point1}` (first occurrence, lines 345--356):
  `Papers.arxiv_2606_14002.isProbOptDual_one_canonDual_of_disjoint`.
* `\label{prop4point1}` (second occurrence, lines 360--437):
  `Papers.arxiv_2606_14002.optDualSet_one_eq_singleton_canonDual`,
  `Papers.arxiv_2606_14002.probErasureError_one_canonDual_lt_of_ne`,
  `Papers.arxiv_2606_14002.optDualSet_eq_singleton_canonDual`,
  `Papers.arxiv_2606_14002.isProbOptDual_canonDual_of_disjoint`.
* `\label{cor3point2}` (lines 442--445):
  `Papers.arxiv_2606_14002.optDualSet_one_eq_singleton_canonDual_of_isTight`,
  `Papers.arxiv_2606_14002.optDualSet_eq_singleton_canonDual_of_isTight`,
  `Papers.arxiv_2606_14002.isProbOptDual_canonDual_of_isTight`.
* Unlabelled example (lines 448--466): `Papers.arxiv_2606_14002.exampleThreePointFourFrame`,
  `Papers.arxiv_2606_14002.exampleThreePointFourProbs`,
  `Papers.arxiv_2606_14002.exampleThreePointFourWeights`,
  `Papers.arxiv_2606_14002.isFrame_exampleThreePointFour`,
  `Papers.arxiv_2606_14002.isProbErasureDist_exampleThreePointFour`,
  `Papers.arxiv_2606_14002.canonDual_exampleThreePointFour`,
  `Papers.arxiv_2606_14002.optDualSet_one_exampleThreePointFour`.
* `\label{prop:canonical-not-prob-opt}` (lines 476--526):
  `Papers.arxiv_2606_14002.exists_dualFrame_probErasureError_one_lt_canonDual`,
  `Papers.arxiv_2606_14002.not_isProbOptDual_one_canonDual`.
* `\label{thm4point3}` (lines 532--541):
  `Papers.arxiv_2606_14002.isProbOptDual_map_linearIsometryEquiv_iff`,
  `Papers.arxiv_2606_14002.isProbOptDual_one_map_linearIsometryEquiv_iff`,
  `Papers.arxiv_2606_14002.optDualSet_map_linearIsometryEquiv`.
* `\label{remark3point5}` (lines 544--546):
  `Papers.arxiv_2606_14002.one_le_optProbErasureError_one`,
  `Papers.arxiv_2606_14002.one_le_globalInfProbErasureError_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_14002

noncomputable section

open FiniteFrame Module
open scoped InnerProductSpace InnerProduct

/-! ### Peak-Weight Index Partition and Subspace Spans -/

section PeakWeightPartition
variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

section
variable (𝕜)
/-- Peak single-erasure canonical weight `M = sup_i q i * ‖F i‖ * ‖canonDual 𝕜 F i‖`. -/
def maxWeightNorm (F : ι → E) (q : ι → ℝ) : ℝ :=
  sSup (Set.range fun i ↦ q i * ‖F i‖ * ‖canonDual 𝕜 F i‖)

theorem maxWeightNorm_def (F : ι → E) (q : ι → ℝ) :
    maxWeightNorm 𝕜 F q = sSup (Set.range fun i ↦ q i * ‖F i‖ * ‖canonDual 𝕜 F i‖) := rfl

/-- Peak-weight index set `I_1 = {i | q i * ‖F i‖ * ‖canonDual 𝕜 F i‖ = maxWeightNorm 𝕜 F q}`. -/
def maxWeightSet (F : ι → E) (q : ι → ℝ) : Finset ι :=
  Finset.univ.filter fun i ↦ q i * ‖F i‖ * ‖canonDual 𝕜 F i‖ = maxWeightNorm 𝕜 F q

theorem maxWeightSet_def (F : ι → E) (q : ι → ℝ) :
    maxWeightSet 𝕜 F q =
      Finset.univ.filter fun i ↦ q i * ‖F i‖ * ‖canonDual 𝕜 F i‖ = maxWeightNorm 𝕜 F q := rfl

/-- Sub-maximal weight index set `I_2 = univ \ I_1`. -/
def subMaxWeightSet (F : ι → E) (q : ι → ℝ) : Finset ι :=
  Finset.univ.filter fun i ↦ q i * ‖F i‖ * ‖canonDual 𝕜 F i‖ ≠ maxWeightNorm 𝕜 F q

theorem subMaxWeightSet_def (F : ι → E) (q : ι → ℝ) :
    subMaxWeightSet 𝕜 F q =
      Finset.univ.filter fun i ↦ q i * ‖F i‖ * ‖canonDual 𝕜 F i‖ ≠ maxWeightNorm 𝕜 F q := rfl

/-- Subspace `H_1` spanned by `{F i | i ∈ maxWeightSet 𝕜 F q}`. -/
def maxWeightSpan (F : ι → E) (q : ι → ℝ) : Submodule 𝕜 E :=
  Submodule.span 𝕜 (F '' (maxWeightSet 𝕜 F q : Set ι))

theorem maxWeightSpan_def (F : ι → E) (q : ι → ℝ) :
    maxWeightSpan 𝕜 F q = Submodule.span 𝕜 (F '' (maxWeightSet 𝕜 F q : Set ι)) := rfl

/-- Subspace `H_2` spanned by `{F i | i ∈ subMaxWeightSet 𝕜 F q}`. -/
def subMaxWeightSpan (F : ι → E) (q : ι → ℝ) : Submodule 𝕜 E :=
  Submodule.span 𝕜 (F '' (subMaxWeightSet 𝕜 F q : Set ι))

theorem subMaxWeightSpan_def (F : ι → E) (q : ι → ℝ) :
    subMaxWeightSpan 𝕜 F q = Submodule.span 𝕜 (F '' (subMaxWeightSet 𝕜 F q : Set ι)) := rfl
end

/-- On a nonempty finite index type, `maxWeightNorm` equals the finite maximum over `univ`. -/
theorem maxWeightNorm_eq_sup' [Nonempty ι] (F : ι → E) (q : ι → ℝ) :
    maxWeightNorm 𝕜 F q =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ q i * ‖F i‖ * ‖canonDual 𝕜 F i‖ := by
  rw [maxWeightNorm_def, ← Set.image_univ, ← Finset.coe_univ, ← Finset.sup'_eq_csSup_image]

/-- Every index `i` satisfies `q i * ‖F i‖ * ‖canonDual 𝕜 F i‖ ≤ maxWeightNorm 𝕜 F q`. -/
theorem le_maxWeightNorm (F : ι → E) (q : ι → ℝ) (i : ι) :
    q i * ‖F i‖ * ‖canonDual 𝕜 F i‖ ≤ maxWeightNorm 𝕜 F q := by
  have : Nonempty ι := ⟨i⟩
  rw [maxWeightNorm_eq_sup']
  exact Finset.le_sup' (fun j ↦ q j * ‖F j‖ * ‖canonDual 𝕜 F j‖) (Finset.mem_univ i)

@[simp]
theorem maxWeightNorm_of_isEmpty [IsEmpty ι] (F : ι → E) (q : ι → ℝ) :
    maxWeightNorm 𝕜 F q = 0 := by
  rw [maxWeightNorm_def, Set.range_eq_empty, Real.sSup_empty]

/-- Nonnegativity of `maxWeightNorm 𝕜 F q` for nonnegative weights `q`. -/
theorem maxWeightNorm_nonneg (F : ι → E) {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i) :
    0 ≤ maxWeightNorm 𝕜 F q := by
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · simp
  · exact (mul_nonneg (mul_nonneg (hq i₀) (norm_nonneg _)) (norm_nonneg _)).trans
      (le_maxWeightNorm F q i₀)

@[simp, grind =]
theorem mem_maxWeightSet_iff {F : ι → E} {q : ι → ℝ} {i : ι} :
    i ∈ maxWeightSet 𝕜 F q ↔ q i * ‖F i‖ * ‖canonDual 𝕜 F i‖ = maxWeightNorm 𝕜 F q := by
  rw [maxWeightSet_def, Finset.mem_filter]; simp only [Finset.mem_univ, true_and]

/-- On a nonempty finite index type, `maxWeightSet 𝕜 F q` is nonempty. -/
theorem maxWeightSet_nonempty [Nonempty ι] (F : ι → E) (q : ι → ℝ) :
    (maxWeightSet 𝕜 F q).Nonempty := by
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty fun j ↦ q j * ‖F j‖ * ‖canonDual 𝕜 F j‖
  exact ⟨i, mem_maxWeightSet_iff.mpr (by rw [maxWeightNorm_eq_sup', hi])⟩

theorem mem_subMaxWeightSet_iff_ne {F : ι → E} {q : ι → ℝ} {i : ι} :
    i ∈ subMaxWeightSet 𝕜 F q ↔ q i * ‖F i‖ * ‖canonDual 𝕜 F i‖ ≠ maxWeightNorm 𝕜 F q := by
  rw [subMaxWeightSet_def, Finset.mem_filter]; simp only [Finset.mem_univ, true_and]

@[simp, grind =]
theorem mem_subMaxWeightSet_iff {F : ι → E} {q : ι → ℝ} {i : ι} :
    i ∈ subMaxWeightSet 𝕜 F q ↔ i ∉ maxWeightSet 𝕜 F q := by
  rw [mem_subMaxWeightSet_iff_ne, mem_maxWeightSet_iff]

/-- Membership in `subMaxWeightSet` is equivalent to strict inequality `< maxWeightNorm`. -/
theorem mem_subMaxWeightSet_iff_lt {F : ι → E} {q : ι → ℝ} {i : ι} :
    i ∈ subMaxWeightSet 𝕜 F q ↔ q i * ‖F i‖ * ‖canonDual 𝕜 F i‖ < maxWeightNorm 𝕜 F q :=
  mem_subMaxWeightSet_iff_ne.trans
    ⟨fun h ↦ lt_of_le_of_ne (le_maxWeightNorm F q i) h, ne_of_lt⟩

/-- `maxWeightSet 𝕜 F q` and `subMaxWeightSet 𝕜 F q` are disjoint. -/
theorem disjoint_maxWeightSet_subMaxWeightSet (F : ι → E) (q : ι → ℝ) :
    Disjoint (maxWeightSet 𝕜 F q) (subMaxWeightSet 𝕜 F q) :=
  Finset.disjoint_left.mpr fun _ hi hni ↦ (mem_subMaxWeightSet_iff.mp hni) hi

/-- `maxWeightSet 𝕜 F q` and `subMaxWeightSet 𝕜 F q` partition `Finset.univ`. -/
theorem disjUnion_maxWeightSet_subMaxWeightSet (F : ι → E) (q : ι → ℝ) :
    (maxWeightSet 𝕜 F q).disjUnion (subMaxWeightSet 𝕜 F q)
      (disjoint_maxWeightSet_subMaxWeightSet F q) = Finset.univ := by
  ext i; simp [em]

@[simp]
theorem compl_maxWeightSet [DecidableEq ι] (F : ι → E) (q : ι → ℝ) :
    (maxWeightSet 𝕜 F q)ᶜ = subMaxWeightSet 𝕜 F q := by
  ext i; simp

theorem mem_maxWeightSpan_iff {F : ι → E} {q : ι → ℝ} {x : E} :
    x ∈ maxWeightSpan 𝕜 F q ↔ x ∈ Submodule.span 𝕜 (F '' (maxWeightSet 𝕜 F q : Set ι)) := Iff.rfl

/-- Every frame vector `F i` with `i ∈ maxWeightSet 𝕜 F q` lies in `maxWeightSpan 𝕜 F q`. -/
theorem mem_maxWeightSpan_of_mem {F : ι → E} {q : ι → ℝ} {i : ι}
    (hi : i ∈ maxWeightSet 𝕜 F q) : F i ∈ maxWeightSpan 𝕜 F q :=
  Submodule.subset_span ⟨i, hi, rfl⟩

theorem mem_subMaxWeightSpan_iff {F : ι → E} {q : ι → ℝ} {x : E} :
    x ∈ subMaxWeightSpan 𝕜 F q ↔ x ∈ Submodule.span 𝕜 (F '' (subMaxWeightSet 𝕜 F q : Set ι)) :=
  Iff.rfl

/-- Every frame vector `F i` with `i ∈ subMaxWeightSet 𝕜 F q` lies in `subMaxWeightSpan 𝕜 F q`. -/
theorem mem_subMaxWeightSpan_of_mem {F : ι → E} {q : ι → ℝ} {i : ι}
    (hi : i ∈ subMaxWeightSet 𝕜 F q) : F i ∈ subMaxWeightSpan 𝕜 F q :=
  Submodule.subset_span ⟨i, hi, rfl⟩

section FiniteDim
variable [FiniteDimensional 𝕜 E]

/-- For nonnegative weights `q`, the `1`-erasure error of `canonDual 𝕜 F` equals `maxWeightNorm`.
-/
theorem probErasureError_one_canonDual (F : ι → E) {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i) :
    probErasureError 𝕜 F (canonDual 𝕜 F) q 1 = maxWeightNorm 𝕜 F q := by
  rcases isEmpty_or_nonempty ι with _ | _
  · have hempty : {r : ℝ | ∃ Λ : Finset ι, Λ.card = 1 ∧
        r = TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E E
          (probErrorOp 𝕜 F (canonDual 𝕜 F) q Λ)} = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro Λ hΛ _
      obtain ⟨i, _⟩ := Finset.card_pos.mp (hΛ ▸ zero_lt_one)
      exact isEmptyElim i
    rw [probErasureError_def, hempty, maxWeightNorm_def, Set.range_eq_empty, Real.sSup_empty]
  · rw [probErasureError_one_eq_sup' F (canonDual 𝕜 F) hq, maxWeightNorm_eq_sup']

/-- Strict positivity of `maxWeightNorm 𝕜 F q` for a frame in positive dimension with `0 < q i`. -/
theorem maxWeightNorm_pos {F : ι → E} {q : ι → ℝ} (hdim : 0 < finrank 𝕜 E) (hF : IsFrame 𝕜 F)
    (hq : ∀ i, 0 < q i) : 0 < maxWeightNorm 𝕜 F q := by
  have hne : ∑ i, ⟪canonDual 𝕜 F i, F i⟫_𝕜 ≠ 0 := by
    rw [(isDualFrame_canonDual hF).sum_inner_eq_finrank]
    exact Nat.cast_ne_zero.mpr hdim.ne'
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hci : canonDual 𝕜 F i ≠ 0 := fun h0 ↦ hi (by rw [h0, inner_zero_left])
  have hFi : F i ≠ 0 := fun h0 ↦ hi (by rw [h0, inner_zero_right])
  exact (mul_pos (mul_pos (hq i) (norm_pos_iff.mpr hFi)) (norm_pos_iff.mpr hci)).trans_le
    (le_maxWeightNorm F q i)
end FiniteDim

end PeakWeightPartition

/-! ### Optimality and Uniqueness of the Canonical Dual Frame -/

section CanonicalOptimality
variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

private theorem sum_inner_smul_finset_eq_zero_iff_symm (s : Finset ι) {A B : ι → E} :
    (∀ x : E, ∑ i ∈ s, ⟪A i, x⟫_𝕜 • B i = 0) ↔ (∀ x : E, ∑ i ∈ s, ⟪B i, x⟫_𝕜 • A i = 0) := by
  have h := sum_inner_smul_eq_zero_iff_symm (𝕜 := 𝕜)
    (F := fun i : s ↦ A i.1) (u := fun i : s ↦ B i.1)
  refine ⟨fun hA x ↦ ?_, fun hB x ↦ ?_⟩
  · rw [← Finset.sum_coe_sort s (fun j ↦ ⟪B j, x⟫_𝕜 • A j)]
    exact h.mp (fun y ↦ by rw [Finset.sum_coe_sort s (fun j ↦ ⟪A j, y⟫_𝕜 • B j)]; exact hA y) x
  · rw [← Finset.sum_coe_sort s (fun j ↦ ⟪A j, x⟫_𝕜 • B j)]
    exact h.mpr (fun y ↦ by rw [Finset.sum_coe_sort s (fun j ↦ ⟪B j, y⟫_𝕜 • A j)]; exact hB y) x

variable [Fintype ι]

private theorem sum_maxWeight_and_subMaxWeight_eq_zero_of_disjoint {F : ι → E} {q : ι → ℝ}
    (hdisj : maxWeightSpan 𝕜 F q ⊓ subMaxWeightSpan 𝕜 F q = ⊥) {c : ι → 𝕜}
    (hsum : ∑ i, c i • F i = 0) :
    (∑ i ∈ maxWeightSet 𝕜 F q, c i • F i = 0) ∧ (∑ i ∈ subMaxWeightSet 𝕜 F q, c i • F i = 0) := by
  have hsplit : (∑ i ∈ maxWeightSet 𝕜 F q, c i • F i) +
      (∑ i ∈ subMaxWeightSet 𝕜 F q, c i • F i) = 0 := by
    rwa [← Finset.sum_disjUnion (disjoint_maxWeightSet_subMaxWeightSet F q),
      disjUnion_maxWeightSet_subMaxWeightSet]
  have heq : ∑ i ∈ maxWeightSet 𝕜 F q, c i • F i = -∑ i ∈ subMaxWeightSet 𝕜 F q, c i • F i :=
    eq_neg_of_add_eq_zero_left hsplit
  have hmem1 : ∑ i ∈ maxWeightSet 𝕜 F q, c i • F i ∈ maxWeightSpan 𝕜 F q :=
    Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ (mem_maxWeightSpan_of_mem hi)
  have hmem2 : ∑ i ∈ maxWeightSet 𝕜 F q, c i • F i ∈ subMaxWeightSpan 𝕜 F q := by
    rw [heq]
    exact Submodule.neg_mem _
      (Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ (mem_subMaxWeightSpan_of_mem hi))
  have h1 : ∑ i ∈ maxWeightSet 𝕜 F q, c i • F i = 0 :=
    (Submodule.mem_bot 𝕜).mp (hdisj ▸ Submodule.mem_inf.mpr ⟨hmem1, hmem2⟩)
  exact ⟨h1, by simpa [h1] using hsplit⟩

variable [FiniteDimensional 𝕜 E]

private theorem sum_inner_canonDual_eq_zero_of_sum_smul_eq_zero {F u : ι → E} (hF : IsFrame 𝕜 F)
    (s : Finset ι) (hu : ∀ x : E, ∑ i ∈ s, ⟪F i, x⟫_𝕜 • u i = 0) :
    ∑ i ∈ s, ⟪canonDual 𝕜 F i, u i⟫_𝕜 = 0 := by
  set b := stdOrthonormalBasis 𝕜 E
  set T := Ring.inverse (TauCeti.frameOperator 𝕜 F)
  have hexpand : ∀ i, ⟪canonDual 𝕜 F i, u i⟫_𝕜 = ∑ k, ⟪b k, u i⟫_𝕜 * ⟪F i, T (b k)⟫_𝕜 := fun i ↦ by
    rw [canonDual_apply]
    conv_lhs => rw [← b.sum_repr' (u i)]
    rw [inner_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [inner_smul_right, isSymmetric_inverse_frameOperator hF (F i) (b k)]
  simp_rw [hexpand]; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hzero : ⟪b k, ∑ i ∈ s, ⟪F i, T (b k)⟫_𝕜 • u i⟫_𝕜 = 0 := by
    rw [hu (T (b k)), inner_zero_right]
  rw [inner_sum] at hzero
  simpa only [inner_smul_right, mul_comm] using hzero

/-- Sufficient condition for `1`-erasure probabilistic optimality of the canonical dual frame:
if `maxWeightSpan 𝕜 F q ⊓ subMaxWeightSpan 𝕜 F q = ⊥`, then `canonDual 𝕜 F` is `1`-erasure
probabilistic optimal. -/
theorem isProbOptDual_one_canonDual_of_disjoint {F : ι → E} {q : ι → ℝ}
    (hF : IsFrame 𝕜 F) (hq : ∀ i, 0 ≤ q i)
    (hdisj : maxWeightSpan 𝕜 F q ⊓ subMaxWeightSpan 𝕜 F q = ⊥) :
    IsProbOptDual 𝕜 F q 1 (canonDual 𝕜 F) := by
  rw [isProbOptDual_one_iff]
  refine ⟨isDualFrame_canonDual hF, fun G hG ↦ ?_⟩
  by_contra hlt; push Not at hlt
  rw [probErasureError_one_canonDual F hq] at hlt
  have hMpos : 0 < maxWeightNorm 𝕜 F q := (probErasureError_nonneg F G q 1).trans_lt hlt
  have : Nonempty ι := by
    by_contra hempty; rw [not_nonempty_iff] at hempty
    simp at hMpos
  obtain ⟨u, hGu, hu⟩ := (isDualFrame_iff_exists_perturbation hF).mp hG
  have hu_symm := (sum_inner_smul_eq_zero_iff_symm (𝕜 := 𝕜)).mp hu
  have hu1 : ∀ x : E, ∑ i ∈ maxWeightSet 𝕜 F q, ⟪F i, x⟫_𝕜 • u i = 0 :=
    (sum_inner_smul_finset_eq_zero_iff_symm (maxWeightSet 𝕜 F q)).mpr fun x ↦
      (sum_maxWeight_and_subMaxWeight_eq_zero_of_disjoint hdisj (hu_symm x)).1
  have hsum_re : ∑ i ∈ maxWeightSet 𝕜 F q, RCLike.re ⟪canonDual 𝕜 F i, u i⟫_𝕜 = 0 := by
    rw [← map_sum, sum_inner_canonDual_eq_zero_of_sum_smul_eq_zero hF _ hu1, map_zero]
  have hterm_lt : ∀ i ∈ maxWeightSet 𝕜 F q,
      ‖u i‖ ^ 2 + 2 * RCLike.re ⟪canonDual 𝕜 F i, u i⟫_𝕜 < 0 := fun i hi ↦ by
    have hprod_lt : q i * ‖F i‖ * ‖G i‖ < q i * ‖F i‖ * ‖canonDual 𝕜 F i‖ :=
      (le_probErasureError_one F G (hq i)).trans_lt (hlt.trans_eq (mem_maxWeightSet_iff.mp hi).symm)
    have hqF_nonneg : 0 ≤ q i * ‖F i‖ := mul_nonneg (hq i) (norm_nonneg _)
    have hqF_pos : 0 < q i * ‖F i‖ := lt_of_le_of_ne hqF_nonneg fun h0 ↦ by
      rw [← h0, zero_mul, zero_mul] at hprod_lt; exact lt_irrefl 0 hprod_lt
    have hnorm_lt : ‖canonDual 𝕜 F i + u i‖ < ‖canonDual 𝕜 F i‖ := by
      rw [← hGu i]; exact lt_of_mul_lt_mul_left hprod_lt hqF_pos.le
    have hsq_lt : ‖canonDual 𝕜 F i + u i‖ ^ 2 < ‖canonDual 𝕜 F i‖ ^ 2 :=
      pow_lt_pow_left₀ hnorm_lt (norm_nonneg _) two_ne_zero
    rw [@norm_add_sq 𝕜] at hsq_lt; linarith
  have hsum_lt := Finset.sum_lt_sum_of_nonempty (maxWeightSet_nonempty F q) hterm_lt
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_re, mul_zero, add_zero,
    Finset.sum_const_zero] at hsum_lt
  linarith [Finset.sum_nonneg fun i (_ : i ∈ maxWeightSet 𝕜 F q) ↦ sq_nonneg ‖u i‖]

/-- Uniqueness of the canonical dual as the `1`-erasure probabilistic optimal dual frame when
`maxWeightSpan 𝕜 F q ⊓ subMaxWeightSpan 𝕜 F q = ⊥` and `{F i | i ∈ subMaxWeightSet 𝕜 F q}` is
linearly independent. -/
theorem optDualSet_one_eq_singleton_canonDual {F : ι → E} {q : ι → ℝ}
    (hF : IsFrame 𝕜 F) (hq : ∀ i, 0 < q i)
    (hdisj : maxWeightSpan 𝕜 F q ⊓ subMaxWeightSpan 𝕜 F q = ⊥)
    (hli : LinearIndependent 𝕜 (fun i : subMaxWeightSet 𝕜 F q ↦ F i.1)) :
    optDualSet 𝕜 F q 1 = {canonDual 𝕜 F} := by
  refine Set.eq_singleton_iff_unique_mem.mpr
    ⟨isProbOptDual_one_canonDual_of_disjoint hF (fun i ↦ (hq i).le) hdisj, fun G hG ↦ ?_⟩
  rcases Nat.eq_zero_or_pos (finrank 𝕜 E) with hdim0 | hdim
  · have : Subsingleton E := Module.finrank_zero_iff.mp hdim0
    exact funext fun _ ↦ Subsingleton.elim _ _
  · have hMpos : 0 < maxWeightNorm 𝕜 F q := maxWeightNorm_pos hdim hF hq
    rw [← isProbOptDual_iff, isProbOptDual_one_iff] at hG
    obtain ⟨hGdual, hGmin⟩ := hG
    have hle_M : probErasureError 𝕜 F G q 1 ≤ maxWeightNorm 𝕜 F q :=
      (hGmin (canonDual 𝕜 F) (isDualFrame_canonDual hF)).trans_eq
        (probErasureError_one_canonDual F fun i ↦ (hq i).le)
    obtain ⟨u, hGu, hu⟩ := (isDualFrame_iff_exists_perturbation hF).mp hGdual
    have hu_symm := (sum_inner_smul_eq_zero_iff_symm (𝕜 := 𝕜)).mp hu
    have hsplit : ∀ x : E, (∑ i ∈ maxWeightSet 𝕜 F q, ⟪u i, x⟫_𝕜 • F i = 0) ∧
        (∑ i ∈ subMaxWeightSet 𝕜 F q, ⟪u i, x⟫_𝕜 • F i = 0) :=
      fun x ↦ sum_maxWeight_and_subMaxWeight_eq_zero_of_disjoint hdisj (hu_symm x)
    have hu2 : ∀ i ∈ subMaxWeightSet 𝕜 F q, u i = 0 := fun i hi ↦ by
      have hlin := Fintype.linearIndependent_iff.mp hli (fun j ↦ ⟪u j.1, u i⟫_𝕜)
        (by rw [Finset.sum_coe_sort _ (fun j ↦ ⟪u j, u i⟫_𝕜 • F j)]; exact (hsplit (u i)).2)
        ⟨i, hi⟩
      exact inner_self_eq_zero.mp hlin
    have hu1_symm : ∀ x : E, ∑ i ∈ maxWeightSet 𝕜 F q, ⟪F i, x⟫_𝕜 • u i = 0 :=
      (sum_inner_smul_finset_eq_zero_iff_symm (maxWeightSet 𝕜 F q)).mpr fun x ↦ (hsplit x).1
    have hsum_re : ∑ i ∈ maxWeightSet 𝕜 F q, RCLike.re ⟪canonDual 𝕜 F i, u i⟫_𝕜 = 0 := by
      rw [← map_sum, sum_inner_canonDual_eq_zero_of_sum_smul_eq_zero hF _ hu1_symm, map_zero]
    have hterm_le : ∀ i ∈ maxWeightSet 𝕜 F q,
        ‖u i‖ ^ 2 + 2 * RCLike.re ⟪canonDual 𝕜 F i, u i⟫_𝕜 ≤ 0 := fun i hi ↦ by
      have hiM := mem_maxWeightSet_iff.mp hi
      have hprod_le : q i * ‖F i‖ * ‖G i‖ ≤ q i * ‖F i‖ * ‖canonDual 𝕜 F i‖ :=
        (le_probErasureError_one F G (hq i).le).trans (hle_M.trans_eq hiM.symm)
      have hqF_pos : 0 < q i * ‖F i‖ := lt_of_le_of_ne (mul_nonneg (hq i).le (norm_nonneg _))
        fun h0 ↦ by rw [← h0, zero_mul] at hiM; linarith
      have hnorm_le : ‖canonDual 𝕜 F i + u i‖ ≤ ‖canonDual 𝕜 F i‖ := by
        rw [← hGu i]; exact le_of_mul_le_mul_left hprod_le hqF_pos
      have hsq_le : ‖canonDual 𝕜 F i + u i‖ ^ 2 ≤ ‖canonDual 𝕜 F i‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      rw [@norm_add_sq 𝕜] at hsq_le; linarith
    have hsum_le : ∑ i ∈ maxWeightSet 𝕜 F q, ‖u i‖ ^ 2 ≤ 0 := by
      have h := Finset.sum_le_sum hterm_le
      rwa [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_re, mul_zero, add_zero,
        Finset.sum_const_zero] at h
    have hu1 : ∀ i ∈ maxWeightSet 𝕜 F q, u i = 0 := fun i hi ↦ by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg ‖u j‖).mp
        (le_antisymm hsum_le (Finset.sum_nonneg fun j _ ↦ sq_nonneg ‖u j‖)) i hi
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    funext i
    by_cases hi : i ∈ maxWeightSet 𝕜 F q
    · rw [hGu i, hu1 i hi, add_zero]
    · rw [hGu i, hu2 i (mem_subMaxWeightSet_iff.mpr hi), add_zero]

/-- Under the hypotheses of `optDualSet_one_eq_singleton_canonDual`, every non-canonical dual frame
has strictly larger `1`-erasure probabilistic error than `canonDual 𝕜 F`. -/
theorem probErasureError_one_canonDual_lt_of_ne {F G : ι → E} {q : ι → ℝ}
    (hF : IsFrame 𝕜 F) (hq : ∀ i, 0 < q i)
    (hdisj : maxWeightSpan 𝕜 F q ⊓ subMaxWeightSpan 𝕜 F q = ⊥)
    (hli : LinearIndependent 𝕜 (fun i : subMaxWeightSet 𝕜 F q ↦ F i.1))
    (hG : IsDualFrame 𝕜 F G) (hne : G ≠ canonDual 𝕜 F) :
    probErasureError 𝕜 F (canonDual 𝕜 F) q 1 < probErasureError 𝕜 F G q 1 := by
  have hopt := isProbOptDual_one_canonDual_of_disjoint hF (fun i ↦ (hq i).le) hdisj
  have hle := (isProbOptDual_one_iff.mp hopt).2 G hG
  refine lt_of_le_of_ne hle fun heq ↦ hne ?_
  have hGopt : G ∈ optDualSet 𝕜 F q 1 := isProbOptDual_one_iff.mpr
    ⟨hG, fun H hH ↦ heq.symm.trans_le ((isProbOptDual_one_iff.mp hopt).2 H hH)⟩
  rwa [optDualSet_one_eq_singleton_canonDual hF hq hdisj hli, Set.mem_singleton_iff] at hGopt

/-- Under `maxWeightSpan 𝕜 F q ⊓ subMaxWeightSpan 𝕜 F q = ⊥` and linear independence on
`subMaxWeightSet 𝕜 F q`, `canonDual 𝕜 F` is the unique `k`-erasure probabilistic optimal dual
frame for every `k ≥ 1`. -/
theorem optDualSet_eq_singleton_canonDual {F : ι → E} {q : ι → ℝ}
    (hF : IsFrame 𝕜 F) (hq : ∀ i, 0 < q i)
    (hdisj : maxWeightSpan 𝕜 F q ⊓ subMaxWeightSpan 𝕜 F q = ⊥)
    (hli : LinearIndependent 𝕜 (fun i : subMaxWeightSet 𝕜 F q ↦ F i.1))
    {k : ℕ} (hk : 1 ≤ k) :
    optDualSet 𝕜 F q k = {canonDual 𝕜 F} :=
  optDualSet_eq_singleton_of_one (optDualSet_one_eq_singleton_canonDual hF hq hdisj hli) hk

/-- Under `maxWeightSpan 𝕜 F q ⊓ subMaxWeightSpan 𝕜 F q = ⊥` and linear independence on
`subMaxWeightSet 𝕜 F q`, `canonDual 𝕜 F` is `k`-erasure probabilistic optimal for every `k : ℕ`. -/
theorem isProbOptDual_canonDual_of_disjoint {F : ι → E} {q : ι → ℝ}
    (hF : IsFrame 𝕜 F) (hq : ∀ i, 0 < q i)
    (hdisj : maxWeightSpan 𝕜 F q ⊓ subMaxWeightSpan 𝕜 F q = ⊥)
    (hli : LinearIndependent 𝕜 (fun i : subMaxWeightSet 𝕜 F q ↦ F i.1)) (k : ℕ) :
    IsProbOptDual 𝕜 F q k (canonDual 𝕜 F) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact isDualFrame_canonDual hF
  · rw [isProbOptDual_iff, optDualSet_eq_singleton_canonDual hF hq hdisj hli hk]
    exact Set.mem_singleton _

/-- For an `A`-tight frame `F` with `q i * ‖F i‖ ^ 2 = c > 0` for all `i`, `canonDual 𝕜 F` is the
unique `1`-erasure probabilistic optimal dual frame. -/
theorem optDualSet_one_eq_singleton_canonDual_of_isTight {A : ℝ} {F : ι → E} {q : ι → ℝ}
    (hF : IsTight 𝕜 A F) (hc : ∃ c > 0, ∀ i, q i * ‖F i‖ ^ 2 = c) :
    optDualSet 𝕜 F q 1 = {canonDual 𝕜 F} := by
  obtain ⟨c, hcpos, hceq⟩ := hc
  have hq : ∀ i, 0 < q i := fun i ↦ by
    by_contra hle; push Not at hle
    have hnonpos : q i * ‖F i‖ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (sq_nonneg _)
    linarith [hceq i]
  have hconst : ∀ i, q i * ‖F i‖ * ‖canonDual 𝕜 F i‖ = A⁻¹ * c := fun i ↦ by
    rw [canonDual_apply_of_isTight hF i, norm_smul, RCLike.norm_ofReal,
      abs_of_pos (inv_pos.mpr hF.pos), ← hceq i]
    ring
  have hempty : subMaxWeightSet 𝕜 F q = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ ?_
    have : Nonempty ι := ⟨i⟩
    have hM : maxWeightNorm 𝕜 F q = A⁻¹ * c := by
      rw [maxWeightNorm_eq_sup']
      exact le_antisymm (Finset.sup'_le _ _ fun j _ ↦ (hconst j).le)
        ((hconst i).symm.trans_le
          (Finset.le_sup' (fun j ↦ q j * ‖F j‖ * ‖canonDual 𝕜 F j‖) (Finset.mem_univ i)))
    exact mem_subMaxWeightSet_iff_ne.mp hi ((hconst i).trans hM.symm)
  have hdisj : maxWeightSpan 𝕜 F q ⊓ subMaxWeightSpan 𝕜 F q = ⊥ := by
    simp [subMaxWeightSpan_def, hempty]
  have : IsEmpty (subMaxWeightSet 𝕜 F q) :=
    ⟨fun j ↦ Finset.notMem_empty j.1 (hempty ▸ j.2)⟩
  exact optDualSet_one_eq_singleton_canonDual hF.isFrame hq hdisj linearIndependent_empty_type

/-- For an `A`-tight frame `F` with `q i * ‖F i‖ ^ 2 = c > 0` for all `i`, `canonDual 𝕜 F` is the
unique `k`-erasure probabilistic optimal dual frame for every `k ≥ 1`. -/
theorem optDualSet_eq_singleton_canonDual_of_isTight {A : ℝ} {F : ι → E} {q : ι → ℝ}
    (hF : IsTight 𝕜 A F) (hc : ∃ c > 0, ∀ i, q i * ‖F i‖ ^ 2 = c) {k : ℕ} (hk : 1 ≤ k) :
    optDualSet 𝕜 F q k = {canonDual 𝕜 F} :=
  optDualSet_eq_singleton_of_one (optDualSet_one_eq_singleton_canonDual_of_isTight hF hc) hk

/-- For an `A`-tight frame `F` with `q i * ‖F i‖ ^ 2 = c > 0` for all `i`, `canonDual 𝕜 F` is
`k`-erasure probabilistic optimal for every `k : ℕ`. -/
theorem isProbOptDual_canonDual_of_isTight {A : ℝ} {F : ι → E} {q : ι → ℝ}
    (hF : IsTight 𝕜 A F) (hc : ∃ c > 0, ∀ i, q i * ‖F i‖ ^ 2 = c) (k : ℕ) :
    IsProbOptDual 𝕜 F q k (canonDual 𝕜 F) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact isDualFrame_canonDual hF.isFrame
  · rw [isProbOptDual_iff, optDualSet_eq_singleton_canonDual_of_isTight hF hc hk]
    exact Set.mem_singleton _

end CanonicalOptimality

/-! ### Non-Tight Uniqueness Example on `EuclideanSpace ℝ (Fin 3)` -/

section ExampleThreePointFour

/-- The `4`-element non-tight frame `![e_1, e_2, e_3, e_3]` in `EuclideanSpace ℝ (Fin 3)`. -/
def exampleThreePointFourFrame : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
    EuclideanSpace.single 2 1, EuclideanSpace.single 2 1]

theorem exampleThreePointFourFrame_def :
    exampleThreePointFourFrame =
      ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
        EuclideanSpace.single 2 1, EuclideanSpace.single 2 1] := rfl

/-- Erasure probability vector `![0, 0, 1 / 2, 1 / 2]` on `Fin 4`. -/
def exampleThreePointFourProbs : Fin 4 → ℝ := ![0, 0, 1 / 2, 1 / 2]

theorem exampleThreePointFourProbs_def :
    exampleThreePointFourProbs = ![0, 0, 1 / 2, 1 / 2] := rfl

/-- Associated weight sequence `probWeightSeq 3 exampleThreePointFourProbs` on `Fin 4`. -/
def exampleThreePointFourWeights : Fin 4 → ℝ :=
  probWeightSeq 3 exampleThreePointFourProbs

theorem exampleThreePointFourWeights_def :
    exampleThreePointFourWeights = probWeightSeq 3 exampleThreePointFourProbs := rfl

/-- Explicit values `![1, 1, 2, 2]` of `exampleThreePointFourWeights`. -/
theorem exampleThreePointFourWeights_eq :
    exampleThreePointFourWeights = ![1, 1, 2, 2] := by
  ext i
  rw [exampleThreePointFourWeights_def, probWeightSeq_apply, exampleThreePointFourProbs_def,
    Fintype.card_fin]
  fin_cases i <;> norm_num

private theorem sum_norm_inner_sq_exampleThreePointFour (x : EuclideanSpace ℝ (Fin 3)) :
    ∑ i : Fin 4, ‖⟪exampleThreePointFourFrame i, x⟫_ℝ‖ ^ 2 =
      x 0 ^ 2 + x 1 ^ 2 + 2 * x 2 ^ 2 := by
  rw [Fin.sum_univ_four, exampleThreePointFourFrame_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    EuclideanSpace.inner_single_left, conj_trivial, one_mul, Real.norm_eq_abs, sq_abs]
  ring

private theorem norm_sq_finThree (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

/-- `exampleThreePointFourFrame` is a frame on `EuclideanSpace ℝ (Fin 3)` with bounds `(1, 2)`. -/
theorem isFrame_exampleThreePointFour : IsFrame ℝ exampleThreePointFourFrame := by
  refine HasBounds.isFrame (A := 1) (B := 2) ⟨zero_lt_one, by norm_num, fun x ↦ ?_⟩
  rw [sum_norm_inner_sq_exampleThreePointFour, norm_sq_finThree]
  constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

/-- `exampleThreePointFourFrame` is not `A`-tight for any `A : ℝ`. -/
theorem not_isTight_exampleThreePointFour (A : ℝ) :
    ¬ IsTight ℝ A exampleThreePointFourFrame := by
  intro h
  have h0 := h.sum_norm_inner_sq (EuclideanSpace.single 0 1)
  have h2 := h.sum_norm_inner_sq (EuclideanSpace.single 2 1)
  rw [sum_norm_inner_sq_exampleThreePointFour, norm_sq_finThree] at h0 h2
  simp at h0 h2
  linarith

/-- `exampleThreePointFourProbs` is a valid probabilistic erasure distribution. -/
theorem isProbErasureDist_exampleThreePointFour :
    IsProbErasureDist exampleThreePointFourProbs := by
  rw [isProbErasureDist_iff, Fin.sum_univ_four, exampleThreePointFourProbs_def]
  refine ⟨fun i ↦ ?_, by norm_num⟩
  fin_cases i <;> norm_num

/-- `exampleThreePointFourWeights` is a weight number sequence for dimension `3`. -/
theorem isWeightSeq_exampleThreePointFour :
    IsWeightSeq 3 exampleThreePointFourWeights :=
  isProbErasureDist_exampleThreePointFour.isWeightSeq_probWeightSeq (by decide)

/-- Explicit formula `![e_1, e_2, (1 / 2) • e_3, (1 / 2) • e_3]` for the canonical dual of
`exampleThreePointFourFrame`. -/
theorem canonDual_exampleThreePointFour :
    canonDual ℝ exampleThreePointFourFrame =
      ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
        (1 / 2 : ℝ) • EuclideanSpace.single 2 1, (1 / 2 : ℝ) • EuclideanSpace.single 2 1] := by
  have hSF : ∀ j : Fin 3, TauCeti.frameOperator ℝ exampleThreePointFourFrame
      (EuclideanSpace.single j 1) =
        (if j = 2 then (2 : ℝ) else 1) • EuclideanSpace.single j 1 := fun j ↦ by
    ext k
    rw [TauCeti.frameOperator_apply, Fin.sum_univ_four, exampleThreePointFourFrame_def]
    (fin_cases j <;> fin_cases k <;> simp [EuclideanSpace.inner_single_left]); ring
  have hinv_e : ∀ j : Fin 3, Ring.inverse (TauCeti.frameOperator ℝ exampleThreePointFourFrame)
      (EuclideanSpace.single j 1) =
        (if j = 2 then (1 / 2 : ℝ) else 1) • EuclideanSpace.single j 1 := fun j ↦ by
    set S := TauCeti.frameOperator ℝ exampleThreePointFourFrame
    set T := Ring.inverse S
    have hTS : ∀ x, T (S x) = x :=
      LinearMap.congr_fun (inverse_comp_frameOperator isFrame_exampleThreePointFour)
    have hj := hTS (EuclideanSpace.single j 1)
    rw [hSF j, map_smul] at hj
    fin_cases j
    · simpa using hj
    · simpa using hj
    · have hj' : (2 : ℝ) • T (EuclideanSpace.single 2 1) = EuclideanSpace.single 2 1 := by
        simpa using hj
      suffices T (EuclideanSpace.single 2 1) = (1 / 2 : ℝ) • EuclideanSpace.single 2 1 by
        simpa using this
      calc T (EuclideanSpace.single 2 1)
          = (1 / 2 : ℝ) • ((2 : ℝ) • T (EuclideanSpace.single 2 1)) := by
            rw [smul_smul]; norm_num
        _ = (1 / 2 : ℝ) • EuclideanSpace.single 2 1 := by rw [hj']
  funext i
  rw [canonDual_apply]
  fin_cases i
  · simpa [exampleThreePointFourFrame_def] using hinv_e 0
  · simpa [exampleThreePointFourFrame_def] using hinv_e 1
  · simpa [exampleThreePointFourFrame_def] using hinv_e 2
  · simpa [exampleThreePointFourFrame_def] using hinv_e 2

/-- Characterization of all dual frames of `exampleThreePointFourFrame`:
`g_0 = e_0`, `g_1 = e_1`, and `g_3 = e_2 - g_2`. -/
theorem isDualFrame_exampleThreePointFour_iff {G : Fin 4 → EuclideanSpace ℝ (Fin 3)} :
    IsDualFrame ℝ exampleThreePointFourFrame G ↔
      G 0 = EuclideanSpace.single 0 1 ∧
        G 1 = EuclideanSpace.single 1 1 ∧
        G 3 = EuclideanSpace.single 2 1 - G 2 := by
  rw [isDualFrame_iff_synthesis_comp_analysis]
  refine ⟨fun ⟨_, hid⟩ ↦ ?_, fun ⟨h0, h1, h3⟩ ↦ ⟨isFrame_exampleThreePointFour, ?_⟩⟩
  · have hrec : ∀ j : Fin 3,
        ∑ i : Fin 4, ⟪exampleThreePointFourFrame i, EuclideanSpace.single j 1⟫_ℝ • G i =
          EuclideanSpace.single j 1 := fun j ↦ by
      simpa [TauCeti.synthesisMap_apply, TauCeti.analysisMap_apply] using
        LinearMap.congr_fun hid (EuclideanSpace.single j 1)
    have hr0 := hrec 0; have hr1 := hrec 1; have hr2 := hrec 2
    rw [Fin.sum_univ_four, exampleThreePointFourFrame_def] at hr0 hr1 hr2
    exact ⟨by simpa [EuclideanSpace.inner_single_left] using hr0,
      by simpa [EuclideanSpace.inner_single_left] using hr1,
      eq_sub_of_add_eq' (by simpa [EuclideanSpace.inner_single_left] using hr2)⟩
  · refine LinearMap.ext fun x ↦ ?_
    ext k
    simp only [LinearMap.comp_apply, TauCeti.synthesisMap_apply, TauCeti.analysisMap_apply,
      LinearMap.id_apply, Fin.sum_univ_four, exampleThreePointFourFrame_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, EuclideanSpace.inner_single_left, conj_trivial,
      one_mul, h0, h1, h3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    (fin_cases k <;> simp); ring

/-- Direct triangle-inequality and positive-collinearity proof that the canonical dual of
`exampleThreePointFourFrame` is its unique `1`-erasure probabilistic optimal dual frame. -/
theorem optDualSet_one_exampleThreePointFour :
    optDualSet ℝ exampleThreePointFourFrame exampleThreePointFourWeights 1 =
      {canonDual ℝ exampleThreePointFourFrame} := by
  set e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  have hnorm_single : ∀ j : Fin 3, ‖(EuclideanSpace.single j 1 : EuclideanSpace ℝ (Fin 3))‖ = 1 :=
    fun j ↦ by simp
  have hq_pos : ∀ i, 0 < exampleThreePointFourWeights i := isWeightSeq_exampleThreePointFour.pos
  have hcanon_err :
      probErasureError ℝ exampleThreePointFourFrame
        (canonDual ℝ exampleThreePointFourFrame) exampleThreePointFourWeights 1 = 1 := by
    refine le_antisymm
      (probErasureError_one_le _ _ (fun i ↦ (hq_pos i).le) fun i ↦ ?_)
      (one_le_probErasureError_one (by simp)
        (by simpa using isWeightSeq_exampleThreePointFour)
        (isDualFrame_canonDual isFrame_exampleThreePointFour))
    rw [exampleThreePointFourWeights_eq, canonDual_exampleThreePointFour,
      exampleThreePointFourFrame_def]
    fin_cases i <;> simp [norm_smul, hnorm_single]
  have hcanon_opt :
      canonDual ℝ exampleThreePointFourFrame ∈
        optDualSet ℝ exampleThreePointFourFrame exampleThreePointFourWeights 1 :=
    isProbOptDual_one_iff.mpr
      ⟨isDualFrame_canonDual isFrame_exampleThreePointFour, fun H hH ↦
        hcanon_err.trans_le (one_le_probErasureError_one (by simp)
          (by simpa using isWeightSeq_exampleThreePointFour) hH)⟩
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨hcanon_opt, fun G hG ↦ ?_⟩
  rw [← isProbOptDual_iff, isProbOptDual_one_iff] at hG
  obtain ⟨hGdual, hGmin⟩ := hG
  obtain ⟨hG0, hG1, hG3⟩ := isDualFrame_exampleThreePointFour_iff.mp hGdual
  have hGerr_le : probErasureError ℝ exampleThreePointFourFrame G exampleThreePointFourWeights 1 ≤
      1 := (hGmin (canonDual ℝ exampleThreePointFourFrame)
        (isDualFrame_canonDual isFrame_exampleThreePointFour)).trans_eq hcanon_err
  set u := G 2
  have hu_le : ‖u‖ ≤ 1 / 2 := by
    have h2 := (le_probErasureError_one exampleThreePointFourFrame G (hq_pos 2).le).trans hGerr_le
    rw [exampleThreePointFourWeights_eq, exampleThreePointFourFrame_def] at h2
    simp only [Matrix.cons_val, hnorm_single] at h2
    linarith
  have heu_le : ‖e₂ - u‖ ≤ 1 / 2 := by
    have h3 := (le_probErasureError_one exampleThreePointFourFrame G (hq_pos 3).le).trans hGerr_le
    rw [exampleThreePointFourWeights_eq, exampleThreePointFourFrame_def, hG3] at h3
    simp only [Matrix.cons_val, hnorm_single] at h3
    linarith
  have htri : 1 ≤ ‖u‖ + ‖e₂ - u‖ := calc
    (1 : ℝ) = ‖e₂‖ := (hnorm_single 2).symm
    _ = ‖u + (e₂ - u)‖ := by rw [add_sub_cancel]
    _ ≤ ‖u‖ + ‖e₂ - u‖ := norm_add_le u (e₂ - u)
  have hu_norm : ‖u‖ = 1 / 2 := by linarith
  have heu_norm : ‖e₂ - u‖ = 1 / 2 := by linarith
  have hinner_eq : ⟪e₂, u⟫_ℝ = 1 / 2 := by
    have hsub := norm_sub_sq_real e₂ u
    rw [heu_norm, hnorm_single 2, hu_norm] at hsub
    linarith
  have hdiff_sq : ‖u - (1 / 2 : ℝ) • e₂‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm e₂ u, hinner_eq, norm_smul,
      Real.norm_eq_abs, hnorm_single 2, hu_norm]
    norm_num
  have hu_half : u = (1 / 2 : ℝ) • e₂ :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))
  have hG3_half : G 3 = (1 / 2 : ℝ) • e₂ := by
    rw [hG3, hu_half,
      show e₂ - (1 / 2 : ℝ) • e₂ = (1 - 1 / 2 : ℝ) • e₂ by rw [sub_smul, one_smul]]
    norm_num
  funext i
  rw [canonDual_exampleThreePointFour]
  fin_cases i
  · exact hG0
  · exact hG1
  · exact hu_half
  · exact hG3_half

end ExampleThreePointFour

/-! ### Linear-Dependence Criterion Refuting Canonical-Dual Optimality -/

section CanonicalNonOptimality
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

private theorem exists_inner_eq_neg_one_of_linearIndependent {α : Type*} {v : α → E}
    (hli : LinearIndependent 𝕜 v) : ∃ h : E, ∀ a : α, ⟪v a, h⟫_𝕜 = -1 := by
  set W := Submodule.span 𝕜 (Set.range v)
  set b := Module.Basis.span hli
  set φ : W →ₗ[𝕜] 𝕜 := b.constr 𝕜 fun _ : α ↦ (-1 : 𝕜)
  set e := stdOrthonormalBasis 𝕜 W
  set h₀ : W := ∑ k, starRingEnd 𝕜 (φ (e k)) • e k
  refine ⟨(h₀ : E), fun a ↦ ?_⟩
  have hva : v a = (b a : E) := congrArg Subtype.val (Module.Basis.span_apply hli a).symm
  rw [hva, ← Submodule.coe_inner]
  have hφ : φ (b a) = -1 := b.constr_basis 𝕜 (fun _ : α ↦ (-1 : 𝕜)) a
  have hexp : φ (b a) = ∑ k, ⟪e k, b a⟫_𝕜 * φ (e k) := by
    conv_lhs => rw [← e.sum_repr' (b a)]
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul]
  have hconj := congrArg (starRingEnd 𝕜) (hexp.symm.trans hφ)
  simp only [map_neg, map_one, map_sum, map_mul, inner_conj_symm] at hconj
  rw [inner_sum, ← hconj]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [inner_smul_right, mul_comm]

variable {ι : Type*} [Fintype ι]

/-- Explicit perturbation witness: if `{F i | i ∈ maxWeightSet 𝕜 F q}` is linearly independent and
admits a linear dependence `∑ i, c i • F i = 0` with `c i ≠ 0` on `maxWeightSet 𝕜 F q`, then there
exists a dual frame `G` of `F` with strictly smaller `1`-erasure error than `canonDual 𝕜 F`. -/
theorem exists_dualFrame_probErasureError_one_lt_canonDual {F : ι → E} {q : ι → ℝ}
    (hdim : 0 < finrank 𝕜 E) (hF : IsFrame 𝕜 F) (hq : ∀ i, 0 < q i)
    (hli : LinearIndependent 𝕜 (fun i : maxWeightSet 𝕜 F q ↦ F i.1))
    (hc : ∃ c : ι → 𝕜, (∑ i, c i • F i = 0) ∧ ∀ i ∈ maxWeightSet 𝕜 F q, c i ≠ 0) :
    ∃ G : ι → E, IsDualFrame 𝕜 F G ∧
      probErasureError 𝕜 F G q 1 < probErasureError 𝕜 F (canonDual 𝕜 F) q 1 := by
  have : Nonempty ι := by
    by_contra hempty; rw [not_nonempty_iff] at hempty
    have hM := maxWeightNorm_pos hdim hF hq
    simp at hM
  obtain ⟨c, hcsum, hcne⟩ := hc
  set T := Ring.inverse (TauCeti.frameOperator 𝕜 F)
  have hkerT : LinearMap.ker T = ⊥ := LinearMap.ker_eq_bot.mpr fun x y hxy ↦ by
    have hST := LinearMap.congr_fun (frameOperator_comp_inverse hF)
    calc x = TauCeti.frameOperator 𝕜 F (T x) := (hST x).symm
      _ = TauCeti.frameOperator 𝕜 F (T y) := by rw [hxy]
      _ = y := hST y
  have hli_smul : LinearIndependent 𝕜 (fun j : maxWeightSet 𝕜 F q ↦ c j.1 • F j.1) := by
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro g hg j
    have hg' : ∑ k : maxWeightSet 𝕜 F q, (g k * c k.1) • F k.1 = 0 := by
      simpa only [mul_smul] using hg
    exact (mul_eq_zero.mp (hli (fun k ↦ g k * c k.1) hg' j)).resolve_right (hcne j.1 j.2)
  have hli_v : LinearIndependent 𝕜 (fun j : maxWeightSet 𝕜 F q ↦ c j.1 • canonDual 𝕜 F j.1) := by
    have hmap := hli_smul.map' T hkerT
    simpa only [Function.comp_def, map_smul, canonDual_apply] using hmap
  obtain ⟨h, hh⟩ := exists_inner_eq_neg_one_of_linearIndependent hli_v
  set u : ι → E := fun i ↦ starRingEnd 𝕜 (c i) • h
  have hu_orth : ∀ x : E, ∑ i, ⟪F i, x⟫_𝕜 • u i = 0 := fun x ↦ by
    have hterm : ∀ i, ⟪F i, x⟫_𝕜 • u i = ⟪c i • F i, x⟫_𝕜 • h := fun i ↦ by
      rw [inner_smul_left, smul_smul, mul_comm]
    simp_rw [hterm, ← Finset.sum_smul, ← sum_inner, hcsum, inner_zero_left, zero_smul]
  have hre_neg : ∀ i (hi : i ∈ maxWeightSet 𝕜 F q),
      RCLike.re ⟪canonDual 𝕜 F i, u i⟫_𝕜 = -1 := fun i hi ↦ by
    have hinner : ⟪canonDual 𝕜 F i, u i⟫_𝕜 = -1 := by
      rw [inner_smul_right, ← inner_smul_left]
      exact hh ⟨i, hi⟩
    rw [hinner, map_neg, RCLike.one_re]
  set M := maxWeightNorm 𝕜 F q
  set b₁ : ℝ := (1 + ∑ k, ‖u k‖ ^ 2)⁻¹
  have hb₁_pos : 0 < b₁ := inv_pos.mpr (by positivity)
  set b₂ : ℝ := if hI₂ : (subMaxWeightSet 𝕜 F q).Nonempty then
      ((subMaxWeightSet 𝕜 F q).inf' hI₂ fun i ↦ M - q i * ‖F i‖ * ‖canonDual 𝕜 F i‖) /
        (1 + ∑ k, q k * ‖F k‖ * ‖u k‖)
    else 1
  have hb₂_pos : 0 < b₂ := by
    dsimp only [b₂]; split_ifs with hI₂
    · refine div_pos ((Finset.lt_inf'_iff hI₂).mpr fun i hi ↦ sub_pos.mpr
        (mem_subMaxWeightSet_iff_lt.mp hi)) ?_
      exact add_pos_of_pos_of_nonneg zero_lt_one
        (Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (hq k).le (norm_nonneg _))
          (norm_nonneg _))
    · exact zero_lt_one
  set t : ℝ := min b₁ b₂ / 2
  have ht_pos : 0 < t := half_pos (lt_min hb₁_pos hb₂_pos)
  have ht_lt_b₁ : t < b₁ := (half_lt_self (lt_min hb₁_pos hb₂_pos)).trans_le (min_le_left _ _)
  have ht_lt_b₂ : t < b₂ := (half_lt_self (lt_min hb₁_pos hb₂_pos)).trans_le (min_le_right _ _)
  set G : ι → E := fun i ↦ canonDual 𝕜 F i + (t : 𝕜) • u i
  have hGdual : IsDualFrame 𝕜 F G := (isDualFrame_iff_exists_perturbation hF).mpr
    ⟨fun i ↦ (t : 𝕜) • u i, fun _ ↦ rfl, fun x ↦ by
      simp_rw [smul_comm _ (t : 𝕜), ← Finset.smul_sum, hu_orth x, smul_zero]⟩
  refine ⟨G, hGdual, ?_⟩
  rw [probErasureError_one_canonDual F (fun i ↦ (hq i).le),
    probErasureError_one_eq_sup' F G (fun i ↦ (hq i).le), Finset.sup'_lt_iff]
  intro i _
  by_cases hi : i ∈ maxWeightSet 𝕜 F q
  · have hFi_ne : F i ≠ 0 := hli.ne_zero ⟨i, hi⟩
    have hqF_pos : 0 < q i * ‖F i‖ := mul_pos (hq i) (norm_pos_iff.mpr hFi_ne)
    have hui_le : ‖u i‖ ^ 2 ≤ ∑ k, ‖u k‖ ^ 2 :=
      Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖u k‖) (Finset.mem_univ i)
    have ht_ui : t * ‖u i‖ ^ 2 < 1 := by
      have hden : 0 < 1 + ∑ k, ‖u k‖ ^ 2 := by positivity
      have hlt_inv : t < (1 + ∑ k, ‖u k‖ ^ 2)⁻¹ := ht_lt_b₁
      have h1 : t * (1 + ∑ k, ‖u k‖ ^ 2) < 1 :=
        (lt_div_iff₀ hden).mp (by rwa [one_div])
      nlinarith [sq_nonneg ‖u i‖]
    have hsq_lt : ‖G i‖ ^ 2 < ‖canonDual 𝕜 F i‖ ^ 2 := by
      dsimp only [G]
      rw [@norm_add_sq 𝕜, inner_smul_right, RCLike.re_ofReal_mul, hre_neg i hi, norm_smul,
        RCLike.norm_ofReal, abs_of_pos ht_pos, mul_pow]
      nlinarith
    have hnorm_lt : ‖G i‖ < ‖canonDual 𝕜 F i‖ := by
      nlinarith [norm_nonneg (G i), norm_nonneg (canonDual 𝕜 F i)]
    exact (mul_lt_mul_of_pos_left hnorm_lt hqF_pos).trans_eq (mem_maxWeightSet_iff.mp hi)
  · have hi₂ : i ∈ subMaxWeightSet 𝕜 F q := mem_subMaxWeightSet_iff.mpr hi
    have hI₂ : (subMaxWeightSet 𝕜 F q).Nonempty := ⟨i, hi₂⟩
    have hb₂_eq : b₂ =
        ((subMaxWeightSet 𝕜 F q).inf' hI₂ fun j ↦ M - q j * ‖F j‖ * ‖canonDual 𝕜 F j‖) /
          (1 + ∑ k, q k * ‖F k‖ * ‖u k‖) := by simp only [b₂, hI₂, ↓reduceDIte]
    have hden_pos : 0 < 1 + ∑ k, q k * ‖F k‖ * ‖u k‖ :=
      add_pos_of_pos_of_nonneg zero_lt_one
        (Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (hq k).le (norm_nonneg _))
          (norm_nonneg _))
    have hgap : t * (1 + ∑ k, q k * ‖F k‖ * ‖u k‖) <
        M - q i * ‖F i‖ * ‖canonDual 𝕜 F i‖ := by
      have hlt := ht_lt_b₂; rw [hb₂_eq, lt_div_iff₀ hden_pos] at hlt
      exact hlt.trans_le (Finset.inf'_le _ hi₂)
    have hterm_le : q i * ‖F i‖ * ‖u i‖ ≤ ∑ k, q k * ‖F k‖ * ‖u k‖ :=
      Finset.single_le_sum
        (fun k _ ↦ mul_nonneg (mul_nonneg (hq k).le (norm_nonneg _)) (norm_nonneg _))
        (Finset.mem_univ i)
    have hnorm_le : ‖G i‖ ≤ ‖canonDual 𝕜 F i‖ + t * ‖u i‖ :=
      (norm_add_le _ _).trans_eq (by rw [norm_smul, RCLike.norm_ofReal, abs_of_pos ht_pos])
    have hprod_le : q i * ‖F i‖ * ‖G i‖ ≤
        q i * ‖F i‖ * ‖canonDual 𝕜 F i‖ + t * (q i * ‖F i‖ * ‖u i‖) := by
      have := mul_le_mul_of_nonneg_left hnorm_le (mul_nonneg (hq i).le (norm_nonneg (F i)))
      linarith
    nlinarith

/-- If `{F i | i ∈ maxWeightSet 𝕜 F q}` is linearly independent and admits a linear dependence
`∑ i, c i • F i = 0` with `c i ≠ 0` on `maxWeightSet 𝕜 F q`, then `canonDual 𝕜 F` is not a
`1`-erasure probabilistic optimal dual frame of `F`. -/
theorem not_isProbOptDual_one_canonDual {F : ι → E} {q : ι → ℝ}
    (hdim : 0 < finrank 𝕜 E) (hF : IsFrame 𝕜 F) (hq : ∀ i, 0 < q i)
    (hli : LinearIndependent 𝕜 (fun i : maxWeightSet 𝕜 F q ↦ F i.1))
    (hc : ∃ c : ι → 𝕜, (∑ i, c i • F i = 0) ∧ ∀ i ∈ maxWeightSet 𝕜 F q, c i ≠ 0) :
    ¬ IsProbOptDual 𝕜 F q 1 (canonDual 𝕜 F) := by
  intro hopt
  obtain ⟨G, hG, hlt⟩ := exists_dualFrame_probErasureError_one_lt_canonDual hdim hF hq hli hc
  exact lt_irrefl _ (((isProbOptDual_one_iff.mp hopt).2 G hG).trans_lt hlt)

end CanonicalNonOptimality

/-! ### Unitary Equivariance of Optimal Duals and Single-Erasure Optimal Lower Bound -/

section UnitaryInvarianceAndLowerBound
variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [Fintype ι]

/-- Unitary equivariance of `k`-erasure probabilistic optimal dual frames: for any linear isometric
equivalence `U : E ≃ₗᵢ[𝕜] E`, `U ∘ G` is `k`-erasure probabilistic optimal for `U ∘ F` if and only
if `G` is `k`-erasure probabilistic optimal for `F`. -/
theorem isProbOptDual_map_linearIsometryEquiv_iff (U : E ≃ₗᵢ[𝕜] E) {F G : ι → E} {q : ι → ℝ}
    {k : ℕ} :
    IsProbOptDual 𝕜 (U ∘ F) q k (U ∘ G) ↔ IsProbOptDual 𝕜 F q k G := by
  induction k generalizing G with
  | zero =>
    rw [isProbOptDual_zero_iff, isProbOptDual_zero_iff, isDualFrame_map_linearIsometryEquiv_iff]
  | succ k ih =>
    rw [isProbOptDual_succ_iff_le, isProbOptDual_succ_iff_le, ih,
      probErasureError_map_linearIsometryEquiv]
    refine and_congr_right fun _ ↦ ⟨fun h H hH ↦ ?_, fun h H' hH' ↦ ?_⟩
    · simpa only [probErasureError_map_linearIsometryEquiv] using h (U ∘ H) (ih.mpr hH)
    · have hUH : U ∘ (U.symm ∘ H') = H' := funext fun i ↦ U.apply_symm_apply (H' i)
      rw [← hUH] at hH' ⊢
      rw [probErasureError_map_linearIsometryEquiv]
      exact h (U.symm ∘ H') (ih.mp hH')

/-- Unitary equivariance of `1`-erasure probabilistic optimal dual frames. -/
theorem isProbOptDual_one_map_linearIsometryEquiv_iff (U : E ≃ₗᵢ[𝕜] E) {F G : ι → E}
    {q : ι → ℝ} :
    IsProbOptDual 𝕜 (U ∘ F) q 1 (U ∘ G) ↔ IsProbOptDual 𝕜 F q 1 G :=
  isProbOptDual_map_linearIsometryEquiv_iff U

/-- Unitary equivariance of `optDualSet`: `optDualSet 𝕜 (U ∘ F) q k` is the image of
`optDualSet 𝕜 F q k` under post-composition by `U`. -/
theorem optDualSet_map_linearIsometryEquiv (U : E ≃ₗᵢ[𝕜] E) (F : ι → E) (q : ι → ℝ) (k : ℕ) :
    optDualSet 𝕜 (U ∘ F) q k = (fun G ↦ U ∘ G) '' optDualSet 𝕜 F q k := by
  ext H'
  simp only [Set.mem_image, ← isProbOptDual_iff]
  refine ⟨fun h ↦ ⟨U.symm ∘ H', ?_, funext fun i ↦ U.apply_symm_apply (H' i)⟩, ?_⟩
  · have hUH : U ∘ (U.symm ∘ H') = H' := funext fun i ↦ U.apply_symm_apply (H' i)
    exact (isProbOptDual_map_linearIsometryEquiv_iff U).mp (hUH.symm ▸ h)
  · rintro ⟨G, hG, rfl⟩
    exact (isProbOptDual_map_linearIsometryEquiv_iff U).mpr hG

/-- Unitary invariance of the optimal probabilistic `k`-erasure error `optProbErasureError`. -/
theorem optProbErasureError_map_linearIsometryEquiv (U : E ≃ₗᵢ[𝕜] E) (F : ι → E) (q : ι → ℝ)
    (k : ℕ) :
    optProbErasureError 𝕜 (U ∘ F) q k = optProbErasureError 𝕜 F q k := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [optProbErasureError_succ, optProbErasureError_succ, optDualSet_map_linearIsometryEquiv,
      ← Set.image_comp]
    congr 2
    ext G
    exact probErasureError_map_linearIsometryEquiv U F G q (k + 1)

/-- Unitary invariance of `globalInfProbErasureError`. -/
theorem globalInfProbErasureError_map_linearIsometryEquiv (U : E ≃ₗᵢ[𝕜] E) (F : ι → E)
    (q : ι → ℝ) (k : ℕ) :
    globalInfProbErasureError 𝕜 (U ∘ F) q k = globalInfProbErasureError 𝕜 F q k := by
  have hset : dualFrameSet 𝕜 (U ∘ F) = (fun G ↦ U ∘ G) '' dualFrameSet 𝕜 F :=
    optDualSet_map_linearIsometryEquiv U F q 0
  rw [globalInfProbErasureError_def, globalInfProbErasureError_def, hset, ← Set.image_comp]
  congr 2
  ext G
  exact probErasureError_map_linearIsometryEquiv U F G q k

/-- For `k = 1`, `optProbErasureError` coincides definitionally with `globalInfProbErasureError`. -/
theorem optProbErasureError_one_eq_globalInfProbErasureError_one (F : ι → E) (q : ι → ℝ) :
    optProbErasureError 𝕜 F q 1 = globalInfProbErasureError 𝕜 F q 1 := rfl

/-- Universal lower bound `1 ≤ optProbErasureError 𝕜 F q 1` for any frame `F` in positive dimension
with weight number sequence `q`. -/
theorem one_le_optProbErasureError_one {F : ι → E} {q : ι → ℝ}
    (hdim : 0 < finrank 𝕜 E) (hF : IsFrame 𝕜 F) (hq : IsWeightSeq (finrank 𝕜 E) q) :
    1 ≤ optProbErasureError 𝕜 F q 1 :=
  le_optProbErasureError (k := 0) (dualFrameSet_nonempty hF) fun _ hG ↦
    one_le_probErasureError_one hdim hq hG

/-- Universal lower bound `1 ≤ globalInfProbErasureError 𝕜 F q 1` for any frame `F` in positive
dimension with weight number sequence `q`. -/
theorem one_le_globalInfProbErasureError_one {F : ι → E} {q : ι → ℝ}
    (hdim : 0 < finrank 𝕜 E) (hF : IsFrame 𝕜 F) (hq : IsWeightSeq (finrank 𝕜 E) q) :
    1 ≤ globalInfProbErasureError 𝕜 F q 1 :=
  optProbErasureError_one_eq_globalInfProbErasureError_one (𝕜 := 𝕜) F q ▸
    one_le_optProbErasureError_one hdim hF hq

end UnitaryInvarianceAndLowerBound

end

end Papers.arxiv_2606_14002
