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

public import PaperLib.Analysis.Noncompactness.Equinormed
public import Papers.arxiv_2610_09810.CombinatorialSpaces

/-!
# Relative Compactness in Combinatorial Banach Spaces

This module formalizes the seminorm-system relative-compactness theory for `EXH(ℱ)` (`CombExh ℱ`)
from Section 4 and the difference-prefix compactness criterion for `FIN(ℱ)` (`CombFin ℱ`) from
Section 5.2 of Jacek Gulgowski and Paweł Sawicki,
*Compactness in Combinatorial Banach Spaces and Beyond* (`arXiv:2610.09810v1`,
`combinatorial_paper.tex`).

## Main declarations

* **Seminorm axioms & separability (§4)**: `instCountableCombFinSubfamily`,
  `isNormingDirected_combFinSeminorm`, `isNormingDirected_combExhSeminorm`,
  `hasBoundedCauchySubseq_combFinSeminorm`, `hasBoundedCauchySubseq_combExhSeminorm`,
  `instSeparableSpaceCombExh`, `exists_combFinSubfamily_inter_rep`,
  `exists_combFinSubfamily_subset_rep`, and `exists_combFinSubfamily_indicator_combNorm_eq`.
* **Relative compactness in `CombExh ℱ` (§4, Thms. 7–8, Lem. 4)**: `norm_combExhTail_eq_iSup`,
  `isEquinormed_sub_combExh_iff_forall_tail_sum`, `isCompact_closure_combExh_iff_uniform_tail`,
  `isCompact_closure_combExh_iff_isBounded_and_uniform_tail`, and
  `isCompact_closure_combExh_iff_forall_tail_sum`.
* **Difference-prefix compactness in `CombFin ℱ` (§5.2, Thm. 9)**: `norm_combFinPrefix_eq_iSup`,
  `isEquinormed_combFin_iff_prefix`, `isEquinormed_sub_combFin_iff_prefix`,
  `isCompact_closure_combFin_iff_prefix_sub`, and `isCompact_closure_combFin_iff_iSup_sub`.

## Source correspondence

* `combinatorial_paper.tex` (`arXiv:2610.09810v1`):
  - Section 4 (lines 449–558): seminorm axioms (A1)(A2)(A4), separability of `EXH(ℱ)`,
    Theorem 7 (`th:compact:exh`), Lemma 4 (`lem:exh:compact:cond`), and Theorem 8
    (`th:compact:exh:2`).
  - Section 5.2 (lines 622–638): Theorem 9 (`compact:fin:a-a`).

## Formalization Notes

None.
-/

public section

open Filter Topology Set Bornology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2610_09810

/-! ### Finite-subfamily seminorm axioms and separability of `CombExh ℱ` -/

section SeminormSystemAndSeparability

/-- Every covering family has a nonempty underlying subtype of sets. -/
instance instNonemptyElemCoveringFamily (ℱ : CoveringFamily) : Nonempty ℱ :=
  ℱ.nonempty_coe.to_subtype

/-- The index type `CombFinSubfamily ℱ` of finite subfamilies of `ℱ` is countable. -/
instance instCountableCombFinSubfamily (ℱ : CoveringFamily) : Countable (CombFinSubfamily ℱ) :=
  inferInstance

private def combFinSubfamilyUnion {ℱ : CoveringFamily}
    (ℬ₁ ℬ₂ : CombFinSubfamily ℱ) : CombFinSubfamily ℱ :=
  ⟨ℬ₁.1 ∪ ℬ₂.1, fun F hF ↦ (Finset.mem_union.1 hF).elim (ℬ₁.2 F) (ℬ₂.2 F)⟩

/-- Monotonicity of `combFinSeminorm ℱ` with respect to finite-subfamily inclusion. -/
theorem combFinSeminorm_mono (ℱ : CoveringFamily) {ℬ₁ ℬ₂ : CombFinSubfamily ℱ}
    (hsub : ℬ₁.1 ⊆ ℬ₂.1) : combFinSeminorm ℱ ℬ₁ ≤ combFinSeminorm ℱ ℬ₂ := fun x ↦ by
  rw [combFinSeminorm_apply, combFinSeminorm_apply, NNReal.coe_le_coe]
  exact Finset.sup_mono hsub

/-- Monotonicity of `combExhSeminorm ℱ` with respect to finite-subfamily inclusion. -/
theorem combExhSeminorm_mono (ℱ : CoveringFamily) {ℬ₁ ℬ₂ : CombFinSubfamily ℱ}
    (hsub : ℬ₁.1 ⊆ ℬ₂.1) : combExhSeminorm ℱ ℬ₁ ≤ combExhSeminorm ℱ ℬ₂ := fun x ↦ by
  rw [combExhSeminorm_apply, combExhSeminorm_apply, NNReal.coe_le_coe]
  exact Finset.sup_mono hsub

/-- The finite-subfamily seminorms `combFinSeminorm ℱ` form a norming directed family on
`CombFin ℱ`. -/
theorem isNormingDirected_combFinSeminorm (ℱ : CoveringFamily) :
    Seminorm.IsNormingDirected (combFinSeminorm ℱ) := by
  rw [Seminorm.isNormingDirected_def]
  refine ⟨fun x ↦ ?_, fun ℬ₁ ℬ₂ ↦ ⟨combFinSubfamilyUnion ℬ₁ ℬ₂,
    combFinSeminorm_mono ℱ Finset.subset_union_left,
    combFinSeminorm_mono ℱ Finset.subset_union_right⟩⟩
  rw [norm_eq_iSup_combFinSeminorm ℱ x]
  exact isLUB_ciSup ⟨‖x‖, Set.forall_mem_range.2 fun ℬ ↦ combFinSeminorm_le_norm ℱ ℬ x⟩

/-- The finite-subfamily seminorms `combExhSeminorm ℱ` form a norming directed family on
`CombExh ℱ`. -/
theorem isNormingDirected_combExhSeminorm (ℱ : CoveringFamily) :
    Seminorm.IsNormingDirected (combExhSeminorm ℱ) := by
  rw [Seminorm.isNormingDirected_def]
  refine ⟨fun x ↦ ?_, fun ℬ₁ ℬ₂ ↦ ⟨combFinSubfamilyUnion ℬ₁ ℬ₂,
    combExhSeminorm_mono ℱ Finset.subset_union_left,
    combExhSeminorm_mono ℱ Finset.subset_union_right⟩⟩
  rw [norm_eq_iSup_combExhSeminorm ℱ x]
  exact isLUB_ciSup ⟨‖x‖, Set.forall_mem_range.2 fun ℬ ↦ combExhSeminorm_le_norm ℱ ℬ x⟩

private theorem finSubfamily_sup_le_sum_range {ℬ : Finset (Finset ℕ)} (x : ℕ → ℝ) :
    ((ℬ.sup fun F ↦ ∑ k ∈ F, ‖x k‖₊ : ℝ≥0) : ℝ) ≤
      ∑ j : Fin ((ℬ.biUnion id).sup id + 1), |x j.1| := by
  let N : ℕ := (ℬ.biUnion id).sup id + 1
  have hle : (ℬ.sup fun F ↦ ∑ k ∈ F, ‖x k‖₊) ≤ ∑ k ∈ Finset.range N, ‖x k‖₊ :=
    Finset.sup_le fun F hF ↦ Finset.sum_le_sum_of_subset fun k hk ↦
      Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id)
        (Finset.mem_biUnion.2 ⟨F, hF, hk⟩)))
  calc ((ℬ.sup fun F ↦ ∑ k ∈ F, ‖x k‖₊ : ℝ≥0) : ℝ)
      ≤ ((∑ k ∈ Finset.range N, ‖x k‖₊ : ℝ≥0) : ℝ) := NNReal.coe_le_coe.2 hle
    _ = ∑ k ∈ Finset.range N, |x k| := by
        push_cast; exact Finset.sum_congr rfl fun k _ ↦ Real.norm_eq_abs (x k)
    _ = ∑ j : Fin N, |x j.1| := (Fin.sum_univ_eq_sum_range (fun k ↦ |x k|) N).symm

/-- Every bounded sequence in `CombFin ℱ` admits a subsequence that is Cauchy with respect to each
finite-subfamily seminorm `combFinSeminorm ℱ ℬ`. -/
theorem hasBoundedCauchySubseq_combFinSeminorm (ℱ : CoveringFamily) :
    Seminorm.HasBoundedCauchySubseq (combFinSeminorm ℱ) := by
  refine Seminorm.hasBoundedCauchySubseq_of_countable_finset_abs fun ℬ ↦ ?_
  let N : ℕ := (ℬ.1.biUnion id).sup id + 1
  let π : CombFin ℱ →L[ℝ] (Fin N → ℝ) :=
    LinearMap.mkContinuous { toFun x j := x j.1, map_add' _ _ := rfl, map_smul' _ _ := rfl } 1
      fun x ↦ by
        rw [one_mul]
        exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun j ↦ CombFin.coord_norm_le_norm x j.1
  exact ⟨N, π, fun x ↦ combFinSeminorm_apply ℱ ℬ x ▸ finSubfamily_sup_le_sum_range x⟩

/-- Every bounded sequence in `CombExh ℱ` admits a subsequence that is Cauchy with respect to each
finite-subfamily seminorm `combExhSeminorm ℱ ℬ`. -/
theorem hasBoundedCauchySubseq_combExhSeminorm (ℱ : CoveringFamily) :
    Seminorm.HasBoundedCauchySubseq (combExhSeminorm ℱ) := by
  refine Seminorm.hasBoundedCauchySubseq_of_countable_finset_abs fun ℬ ↦ ?_
  let N : ℕ := (ℬ.1.biUnion id).sup id + 1
  let π : CombExh ℱ →L[ℝ] (Fin N → ℝ) :=
    LinearMap.mkContinuous { toFun x j := x j.1, map_add' _ _ := rfl, map_smul' _ _ := rfl } 1
      fun x ↦ by
        rw [one_mul]
        exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun j ↦ CombExh.coord_norm_le_norm x j.1
  exact ⟨N, π, fun x ↦ combExhSeminorm_apply ℱ ℬ x ▸ finSubfamily_sup_le_sum_range x⟩

/-- Every combinatorial Banach space `CombExh ℱ` is separable, with finitely supported rational
sequences forming a countable dense subset. -/
instance instSeparableSpaceCombExh (ℱ : CoveringFamily) :
    TopologicalSpace.SeparableSpace (CombExh ℱ) := by
  let e : ℕ → CombExh ℱ := fun k ↦ l1ToCombExhCLM ℱ (lp.single 1 k (1 : ℝ))
  have he_apply (k m : ℕ) : e k m = if m = k then (1 : ℝ) else 0 := by
    simp [e, l1ToCombExhCLM_apply, lp.single_apply, Pi.single_apply]
  have hprefix_eq (n : ℕ) (x : CombExh ℱ) :
      combExhPrefix ℱ n x = ∑ j : Fin (n + 1), (x j.1) • e j.1 := by
    ext m
    rw [combExhPrefix_apply, CombExh.finset_sum_apply]
    simp_rw [CombExh.smul_apply, he_apply]
    by_cases hm : m ≤ n
    · rw [Set.indicator_of_mem (Set.mem_Iic.2 hm), Finset.sum_eq_single ⟨m, Nat.lt_succ_of_le hm⟩]
      · simp
      · exact fun j _ hjm ↦ by rw [ite_eq_right (fun h ↦ hjm (Fin.ext h.symm)), mul_zero]
      · exact fun hnot ↦ (hnot (Finset.mem_univ _)).elim
    · rw [Set.indicator_of_notMem (Set.mem_Iic.not.2 hm)]
      exact (Finset.sum_eq_zero fun j _ ↦ by rw [ite_eq_right (by omega), mul_zero]).symm
  let D : Set (CombExh ℱ) :=
    ⋃ n : ℕ, Set.range fun q : Fin (n + 1) → ℚ ↦ ∑ j : Fin (n + 1), (q j : ℝ) • e j.1
  refine ⟨⟨D, Set.countable_iUnion fun _ ↦ Set.countable_range _,
    Metric.dense_iff.2 fun x ε hε ↦ ?_⟩⟩
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.1 (tendsto_combExhPrefix ℱ x) (ε / 2) (half_pos hε)
  have hdist_pre : ‖combExhPrefix ℱ n x - x‖ < ε / 2 := by
    simpa only [dist_eq_norm] using hn n le_rfl
  let M : ℝ := ∑ j : Fin (n + 1), (‖e j.1‖ + 1)
  have hM_pos : 0 < M := Finset.sum_pos (fun _ _ ↦ by positivity) Finset.univ_nonempty
  have hrat (j : Fin (n + 1)) : ∃ q : ℚ, |(q : ℝ) - x j.1| < (ε / 2) / M := by
    obtain ⟨q, hball⟩ := Metric.denseRange_iff.1 Rat.denseRange_cast (x j.1)
      ((ε / 2) / M) (div_pos (half_pos hε) hM_pos)
    exact ⟨q, by simpa only [Real.dist_eq, abs_sub_comm] using hball⟩
  choose q hq using hrat
  let y : CombExh ℱ := ∑ j : Fin (n + 1), (q j : ℝ) • e j.1
  refine ⟨y, ?_, Set.mem_iUnion.2 ⟨n, q, rfl⟩⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hy_pre : ‖y - combExhPrefix ℱ n x‖ ≤ ε / 2 := by
    rw [hprefix_eq n x, ← Finset.sum_sub_distrib]
    calc ‖∑ j : Fin (n + 1), ((q j : ℝ) • e j.1 - (x j.1) • e j.1)‖
        ≤ ∑ j : Fin (n + 1), ‖(q j : ℝ) • e j.1 - (x j.1) • e j.1‖ := norm_sum_le _ _
      _ = ∑ j : Fin (n + 1), |(q j : ℝ) - x j.1| * ‖e j.1‖ :=
          Finset.sum_congr rfl fun j _ ↦ by rw [← sub_smul, norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ j : Fin (n + 1), ((ε / 2) / M) * (‖e j.1‖ + 1) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul (hq j).le (by linarith) (norm_nonneg _)
            (div_pos (half_pos hε) hM_pos).le
      _ = ((ε / 2) / M) * M := by rw [← Finset.mul_sum]
      _ = ε / 2 := div_mul_cancel₀ (ε / 2) hM_pos.ne'
  have htri : ‖y - x‖ ≤ ‖y - combExhPrefix ℱ n x‖ + ‖combExhPrefix ℱ n x - x‖ := by
    simpa only [sub_add_sub_cancel] using
      norm_add_le (y - combExhPrefix ℱ n x) (combExhPrefix ℱ n x - x)
  linarith

end SeminormSystemAndSeparability

/-! ### Finite representative subfamilies and projection norm formulas -/

section RepresentativeSubfamilyAndProjections

/-- For every finite set `S : Finset ℕ`, there exists a finite subfamily `ℬ` of `ℱ` containing a
representative `B ∈ ℬ.1` with `(ℱ.finite_of_mem hF).toFinset ∩ S = B ∩ S` for every `F ∈ ℱ`. -/
theorem exists_combFinSubfamily_inter_rep (ℱ : CoveringFamily) (S : Finset ℕ) :
    ∃ ℬ : CombFinSubfamily ℱ,
      ∀ F : Set ℕ, ∀ hF : F ∈ ℱ, ∃ B ∈ ℬ.1, (ℱ.finite_of_mem hF).toFinset ∩ S = B ∩ S := by
  classical
  let P : Finset ℕ → Prop := fun τ ↦ ∃ F : ℱ, (ℱ.finite_of_mem F.2).toFinset ∩ S = τ
  let rep : {τ // τ ∈ S.powerset.filter P} → Finset ℕ := fun τ ↦
    (ℱ.finite_of_mem (Classical.choose (Finset.mem_filter.1 τ.2).2).2).toFinset
  let ℬ₀ : Finset (Finset ℕ) := (S.powerset.filter P).attach.image rep
  have hℬ₀ : ∀ B ∈ ℬ₀, (B : Set ℕ) ∈ ℱ := fun B hB ↦ by
    obtain ⟨τ, -, rfl⟩ := Finset.mem_image.1 hB
    simpa only [rep, Set.Finite.coe_toFinset] using (Classical.choose (Finset.mem_filter.1 τ.2).2).2
  refine ⟨⟨ℬ₀, hℬ₀⟩, fun F hF ↦ ?_⟩
  let τ : Finset ℕ := (ℱ.finite_of_mem hF).toFinset ∩ S
  have hτ_mem : τ ∈ S.powerset.filter P :=
    Finset.mem_filter.2 ⟨Finset.mem_powerset.2 Finset.inter_subset_right, ⟨⟨F, hF⟩, rfl⟩⟩
  exact ⟨rep ⟨τ, hτ_mem⟩, Finset.mem_image_of_mem rep (Finset.mem_attach _ ⟨τ, hτ_mem⟩),
    (Classical.choose_spec (Finset.mem_filter.1 hτ_mem).2).symm⟩

/-- Subset-representation form of `exists_combFinSubfamily_inter_rep`: for every `S : Finset ℕ`,
there is a finite subfamily `ℬ` of `ℱ` such that every subset `τ ⊆ S` contained in some member of
`ℱ` is contained in some member of `ℬ.1`. -/
theorem exists_combFinSubfamily_subset_rep (ℱ : CoveringFamily) (S : Finset ℕ) :
    ∃ ℬ : CombFinSubfamily ℱ,
      ∀ τ : Finset ℕ, τ ⊆ S → (∃ T ∈ ℱ, (τ : Set ℕ) ⊆ T) → ∃ B ∈ ℬ.1, τ ⊆ B := by
  obtain ⟨ℬ, hℬ⟩ := exists_combFinSubfamily_inter_rep ℱ S
  refine ⟨ℬ, fun τ hτS ⟨T, hT, hτT⟩ ↦ ?_⟩
  obtain ⟨B, hB, hBS⟩ := hℬ T hT
  exact ⟨B, hB, fun k hk ↦ (Finset.mem_inter.1
    (hBS ▸ Finset.mem_inter.2 ⟨(ℱ.finite_of_mem hT).mem_toFinset.2 (hτT hk), hτS hk⟩)).1⟩

private theorem sum_abs_le_combNorm {ℱ : CoveringFamily} {x : ℕ → ℝ} (hx : MemCombFin ℱ x)
    (F : ℱ) : ∑ k ∈ (ℱ.finite_of_mem F.2).toFinset, |x k| ≤ combNorm ℱ x := by
  rw [combNorm_def, ← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (memCombFin_def ℱ x |>.1 hx).ne]
  have heq : ENNReal.ofReal (∑ k ∈ (ℱ.finite_of_mem F.2).toFinset, |x k|) =
      ∑ k ∈ (ℱ.finite_of_mem F.2).toFinset, ‖x k‖ₑ := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← Real.norm_eq_abs, ofReal_norm]
  exact heq ▸ sum_le_combExtNorm ℱ F.2 x

/-- For any finite set `S : Finset ℕ`, there exists a finite subfamily `ℬ` of `ℱ` such that for
every `x : ℕ → ℝ`, `combNorm ℱ ((S : Set ℕ).indicator x)` equals the finite-subfamily supremum over
`B ∈ ℬ.1` of `∑_{k ∈ B ∩ S} |x k|` and is bounded by `combFinSeminorm ℱ ℬ ⟨x, hx⟩` when
`hx : MemCombFin ℱ x`. -/
theorem exists_combFinSubfamily_indicator_combNorm_eq (ℱ : CoveringFamily) (S : Finset ℕ) :
    ∃ ℬ : CombFinSubfamily ℱ,
      (∀ x : ℕ → ℝ, combNorm ℱ ((S : Set ℕ).indicator x) =
        ((ℬ.1.sup fun B ↦ ∑ k ∈ B ∩ S, ‖x k‖₊ : ℝ≥0) : ℝ)) ∧
        ∀ (x : ℕ → ℝ) (hx : MemCombFin ℱ x),
          combNorm ℱ ((S : Set ℕ).indicator x) ≤ combFinSeminorm ℱ ℬ ⟨x, hx⟩ := by
  obtain ⟨ℬ, hℬ⟩ := exists_combFinSubfamily_inter_rep ℱ S
  have hext_eq : ∀ x : ℕ → ℝ, combExtNorm ℱ ((S : Set ℕ).indicator x) =
      ((ℬ.1.sup fun B ↦ ∑ k ∈ B ∩ S, ‖x k‖₊ : ℝ≥0) : ℝ≥0∞) := fun x ↦ by
    refine le_antisymm (combExtNorm_le_iff.2 fun F ↦ ?_) ?_
    · obtain ⟨B, hB, hBS⟩ := hℬ F.1 F.2
      let A : Finset ℕ := (ℱ.finite_of_mem F.2).toFinset
      have hind : ∑ k ∈ A, ‖(S : Set ℕ).indicator x k‖ₑ = ∑ k ∈ A ∩ S, ‖x k‖ₑ := by
        have hf : A ∩ S = A.filter (· ∈ S) := by ext k; simp
        rw [hf, Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hkS : k ∈ S
        · rw [Set.indicator_of_mem (Finset.mem_coe.2 hkS), ite_eq_left hkS]
        · rw [Set.indicator_of_notMem (Finset.mem_coe.not.2 hkS), ite_eq_right hkS, eNorm_zero]
      have hcoe : (∑ k ∈ B ∩ S, ‖x k‖ₑ) = ((∑ k ∈ B ∩ S, ‖x k‖₊ : ℝ≥0) : ℝ≥0∞) := by push_cast; rfl
      rw [hind, hBS, hcoe, ENNReal.coe_le_coe]
      exact Finset.le_sup (f := fun G ↦ ∑ k ∈ G ∩ S, ‖x k‖₊) hB
    · rw [ENNReal.coe_le_iff]
      refine fun c hc ↦ Finset.sup_le fun B hB ↦ ?_
      rw [← ENNReal.coe_le_coe, ← hc]
      have hle : ((∑ k ∈ B ∩ S, ‖x k‖₊ : ℝ≥0) : ℝ≥0∞) ≤
          ∑ k ∈ B, ‖(S : Set ℕ).indicator x k‖ₑ := by
        push_cast
        refine (Finset.sum_congr rfl fun k hk ↦ ?_).trans_le
          (Finset.sum_le_sum_of_subset Finset.inter_subset_left)
        rw [Set.indicator_of_mem (Finset.mem_coe.2 (Finset.mem_inter.1 hk).2)]; rfl
      exact hle.trans (finset_sum_le_combExtNorm ℱ (ℬ.2 B hB) _)
  refine ⟨ℬ, fun x ↦ by rw [combNorm_def, hext_eq x, ENNReal.coe_toReal], fun x hx ↦ ?_⟩
  rw [combNorm_def, hext_eq x, ENNReal.coe_toReal, combFinSeminorm_apply, NNReal.coe_le_coe]
  exact Finset.sup_le fun B hB ↦ (Finset.sum_le_sum_of_subset Finset.inter_subset_left).trans
    (Finset.le_sup (f := fun G ↦ ∑ k ∈ G, ‖x k‖₊) hB)

/-- The norm of `z : CombFin ℱ` equals `⨆ F : ℱ, ∑ k ∈ F, |z k|`. -/
theorem norm_combFin_eq_iSup_sum (ℱ : CoveringFamily) (z : CombFin ℱ) :
    ‖z‖ = ⨆ F : ℱ, ∑ k ∈ (ℱ.finite_of_mem F.2).toFinset, |z k| := by
  have hbdd : BddAbove (Set.range fun F : ℱ ↦ ∑ k ∈ (ℱ.finite_of_mem F.2).toFinset, |z k|) :=
    ⟨‖z‖, Set.forall_mem_range.2 fun F ↦ CombFin.norm_def z ▸ sum_abs_le_combNorm z.memCombFin' F⟩
  refine le_antisymm ?_ (ciSup_le fun F ↦ CombFin.norm_def z ▸ sum_abs_le_combNorm z.memCombFin' F)
  obtain ⟨F₀⟩ := instNonemptyElemCoveringFamily ℱ
  have hnonneg : 0 ≤ ⨆ F : ℱ, ∑ k ∈ (ℱ.finite_of_mem F.2).toFinset, |z k| :=
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans (le_ciSup hbdd F₀)
  rw [CombFin.norm_def, combNorm_def, ← ENNReal.ofReal_le_ofReal_iff hnonneg,
    ENNReal.ofReal_toReal (memCombFin_def ℱ z |>.1 z.memCombFin').ne]
  refine combExtNorm_le_iff.2 fun F ↦ ?_
  have heq : (∑ k ∈ (ℱ.finite_of_mem F.2).toFinset, ‖z k‖ₑ) =
      ENNReal.ofReal (∑ k ∈ (ℱ.finite_of_mem F.2).toFinset, |z k|) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← Real.norm_eq_abs, ofReal_norm]
  exact heq ▸ ENNReal.ofReal_le_ofReal (le_ciSup hbdd F)

/-- The norm of `z : CombExh ℱ` equals `⨆ F : ℱ, ∑ k ∈ F, |z k|`. -/
theorem norm_combExh_eq_iSup_sum (ℱ : CoveringFamily) (z : CombExh ℱ) :
    ‖z‖ = ⨆ F : ℱ, ∑ k ∈ (ℱ.finite_of_mem F.2).toFinset, |z k| := by
  simpa only [LinearIsometry.norm_map, combExhToCombFinLI_apply] using
    norm_combFin_eq_iSup_sum ℱ (combExhToCombFinLI ℱ z)

private theorem sum_abs_indicator_eq_filter {S : Finset ℕ} {T : Set ℕ} (p : ℕ → Prop)
    [DecidablePred p] (hT : ∀ k, k ∈ T ↔ p k) (x : ℕ → ℝ) :
    ∑ k ∈ S, |T.indicator x k| = ∑ k ∈ S.filter p, |x k| := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : p k
  · rw [Set.indicator_of_mem ((hT k).2 hk), ite_eq_left hk]
  · rw [Set.indicator_of_notMem ((hT k).not.2 hk), ite_eq_right hk, abs_zero]

/-- Supremum formula for the norm of the initial-segment projection `combFinPrefix ℱ N z`. -/
theorem norm_combFinPrefix_eq_iSup (ℱ : CoveringFamily) (N : ℕ) (z : CombFin ℱ) :
    ‖combFinPrefix ℱ N z‖ =
      ⨆ F : ℱ, ∑ k ∈ (ℱ.finite_of_mem F.2).toFinset.filter (· ≤ N), |z k| := by
  rw [norm_combFin_eq_iSup_sum]
  exact iSup_congr fun F ↦ by
    simpa only [combFinPrefix_apply] using
      sum_abs_indicator_eq_filter (· ≤ N) (fun _ ↦ Set.mem_Iic) z

/-- Supremum formula for the norm of the initial-segment projection `combExhPrefix ℱ N z`. -/
theorem norm_combExhPrefix_eq_iSup (ℱ : CoveringFamily) (N : ℕ) (z : CombExh ℱ) :
    ‖combExhPrefix ℱ N z‖ =
      ⨆ F : ℱ, ∑ k ∈ (ℱ.finite_of_mem F.2).toFinset.filter (· ≤ N), |z k| := by
  rw [norm_combExh_eq_iSup_sum]
  exact iSup_congr fun F ↦ by
    simpa only [combExhPrefix_apply] using
      sum_abs_indicator_eq_filter (· ≤ N) (fun _ ↦ Set.mem_Iic) z

/-- Supremum formula for the norm of the tail projection `combExhTail ℱ n a`. -/
theorem norm_combExhTail_eq_iSup (ℱ : CoveringFamily) (n : ℕ) (a : CombExh ℱ) :
    ‖combExhTail ℱ n a‖ =
      ⨆ F : ℱ, ∑ k ∈ (ℱ.finite_of_mem F.2).toFinset.filter (n + 1 ≤ ·), |a k| := by
  rw [norm_combExh_eq_iSup_sum]
  exact iSup_congr fun F ↦ by
    simpa only [combExhTail_apply] using
      sum_abs_indicator_eq_filter (n + 1 ≤ ·) (fun _ ↦ Set.mem_Ici) a

/-- Every restricted tail sum over `F ∈ ℱ` is bounded by `‖combExhTail ℱ n a‖`. -/
theorem tail_sum_le_norm_combExhTail (ℱ : CoveringFamily) (n : ℕ) (a : CombExh ℱ) (F : ℱ) :
    ∑ k ∈ (ℱ.finite_of_mem F.2).toFinset.filter (n + 1 ≤ ·), |a k| ≤ ‖combExhTail ℱ n a‖ := by
  have hbdd : BddAbove (Set.range fun G : ℱ ↦
      ∑ k ∈ (ℱ.finite_of_mem G.2).toFinset.filter (n + 1 ≤ ·), |a k|) :=
    ⟨‖a‖, Set.forall_mem_range.2 fun G ↦
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
        abs_nonneg _).trans (CombExh.norm_def a ▸ sum_abs_le_combNorm a.memCombExh'.memCombFin G)⟩
  exact norm_combExhTail_eq_iSup ℱ n a ▸ le_ciSup hbdd F

/-- For every `N : ℕ`, there exists a finite subfamily `ℬ` of `ℱ` dominating `‖combFinPrefix ℱ N z‖`
across all `z : CombFin ℱ` and matching it on prefix vectors. -/
theorem exists_combFinSubfamily_norm_combFinPrefix_le (ℱ : CoveringFamily) (N : ℕ) :
    ∃ ℬ : CombFinSubfamily ℱ,
      (∀ z : CombFin ℱ, ‖combFinPrefix ℱ N z‖ ≤ combFinSeminorm ℱ ℬ z) ∧
        ∀ z : CombFin ℱ, combFinSeminorm ℱ ℬ (combFinPrefix ℱ N z) = ‖combFinPrefix ℱ N z‖ := by
  obtain ⟨ℬ, hℬ_eq, -⟩ := exists_combFinSubfamily_indicator_combNorm_eq ℱ (Finset.range (N + 1))
  have hpre_norm : ∀ z : CombFin ℱ, ‖combFinPrefix ℱ N z‖ =
      ((ℬ.1.sup fun B ↦ ∑ k ∈ B ∩ Finset.range (N + 1), ‖z k‖₊ : ℝ≥0) : ℝ) := fun z ↦ by
    have hind : ⇑(combFinPrefix ℱ N z) = ((Finset.range (N + 1) : Set ℕ)).indicator ⇑z := by
      ext k; rw [combFinPrefix_apply]
      by_cases hk : k ≤ N
      · rw [Set.indicator_of_mem (Set.mem_Iic.2 hk),
          Set.indicator_of_mem (Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le hk)))]
      · rw [Set.indicator_of_notMem (Set.mem_Iic.not.2 hk),
          Set.indicator_of_notMem (Finset.mem_coe.not.2 (Finset.mem_range.not.2 (by omega)))]
    rw [CombFin.norm_def, hind, hℬ_eq z]
  refine ⟨ℬ, fun z ↦ ?_, fun z ↦ ?_⟩
  · rw [hpre_norm z, combFinSeminorm_apply, NNReal.coe_le_coe]
    exact Finset.sup_le fun B hB ↦ (Finset.sum_le_sum_of_subset Finset.inter_subset_left).trans
      (Finset.le_sup (f := fun G ↦ ∑ k ∈ G, ‖z k‖₊) hB)
  · refine le_antisymm (combFinSeminorm_le_norm ℱ ℬ (combFinPrefix ℱ N z)) ?_
    rw [hpre_norm z, combFinSeminorm_apply, NNReal.coe_le_coe]
    refine Finset.sup_le fun B hB ↦ (Finset.sum_congr rfl fun k hk ↦ ?_).trans_le
      ((Finset.sum_le_sum_of_subset Finset.inter_subset_left).trans
        (Finset.le_sup (f := fun G ↦ ∑ k ∈ G, ‖combFinPrefix ℱ N z k‖₊) hB))
    have hkN : k ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_inter.1 hk).2)
    rw [combFinPrefix_apply, Set.indicator_of_mem (Set.mem_Iic.2 hkN)]

/-- `CombExh ℱ` counterpart of `exists_combFinSubfamily_norm_combFinPrefix_le`. -/
theorem exists_combFinSubfamily_norm_combExhPrefix_le (ℱ : CoveringFamily) (N : ℕ) :
    ∃ ℬ : CombFinSubfamily ℱ,
      ∀ z : CombExh ℱ, ‖combExhPrefix ℱ N z‖ ≤ combExhSeminorm ℱ ℬ z := by
  obtain ⟨ℬ, hℬ, -⟩ := exists_combFinSubfamily_norm_combFinPrefix_le ℱ N
  refine ⟨ℬ, fun z ↦ ?_⟩
  have heq : ‖combExhPrefix ℱ N z‖ = ‖combFinPrefix ℱ N (combExhToCombFinLI ℱ z)‖ := by
    simp only [norm_combExhPrefix_eq_iSup, norm_combFinPrefix_eq_iSup, combExhToCombFinLI_apply]
  have hsemi : combFinSeminorm ℱ ℬ (combExhToCombFinLI ℱ z) = combExhSeminorm ℱ ℬ z := by
    simp only [combFinSeminorm_apply, combExhSeminorm_apply, combExhToCombFinLI_apply]
  exact heq ▸ hsemi ▸ hℬ (combExhToCombFinLI ℱ z)

end RepresentativeSubfamilyAndProjections

/-! ### Relative compactness in `CombExh ℱ` -/

section ExhCompactness

/-- Uniform smallness of tail norms `‖combExhTail ℱ n a‖` across `A` is equivalent to uniform
smallness of all restricted sums `∑_{k ∈ F ∩ [n + 1, ∞)} |a k|` over `F ∈ ℱ` and `a ∈ A`. -/
theorem forall_norm_combExhTail_lt_iff_forall_tail_sum_lt (ℱ : CoveringFamily)
    (A : Set (CombExh ℱ)) :
    (∀ ε > 0, ∃ n : ℕ, ∀ a ∈ A, ‖combExhTail ℱ n a‖ < ε) ↔
      ∀ ε > 0, ∃ n : ℕ, ∀ F : ℱ, ∀ a ∈ A,
        ∑ k ∈ (ℱ.finite_of_mem F.2).toFinset.filter (n + 1 ≤ ·), |a k| < ε := by
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨n, hn⟩ := h ε hε
    exact ⟨n, fun F a ha ↦ (tail_sum_le_norm_combExhTail ℱ n a F).trans_lt (hn a ha)⟩
  · obtain ⟨n, hn⟩ := h (ε / 2) (half_pos hε)
    refine ⟨n, fun a ha ↦ ?_⟩
    have hle : ‖combExhTail ℱ n a‖ ≤ ε / 2 :=
      norm_combExhTail_eq_iSup ℱ n a ▸ ciSup_le fun F ↦ (hn F a ha).le
    linarith

private theorem combExhTail_norm_antitone (ℱ : CoveringFamily) (a : CombExh ℱ) :
    Antitone (fun n : ℕ ↦ ‖combExhTail ℱ n a‖) := fun m n hmn ↦ by
  dsimp only
  have hnt : combExtNorm ℱ ⇑(combExhTail ℱ m a) ≠ ⊤ := by
    rw [funext (combExhTail_apply ℱ m a)]
    exact ((combExtNorm_indicator_le ℱ _ a).trans_lt
      (memCombFin_def ℱ a |>.1 a.memCombExh'.memCombFin)).ne
  rw [CombExh.norm_def, CombExh.norm_def, combNorm_def, combNorm_def]
  refine ENNReal.toReal_mono hnt (combExtNorm_mono_enorm ℱ fun k ↦ ?_)
  rw [combExhTail_apply, combExhTail_apply]
  by_cases hnk : n + 1 ≤ k
  · rw [Set.indicator_of_mem (Set.mem_Ici.2 hnk),
      Set.indicator_of_mem (Set.mem_Ici.2 (by omega : m + 1 ≤ k))]
  · rw [Set.indicator_of_notMem (Set.mem_Ici.not.2 hnk), eNorm_zero]; exact zero_le

private theorem uniform_tail_of_totallyBounded_combExh {ℱ : CoveringFamily} {A : Set (CombExh ℱ)}
    (hA : TotallyBounded A) :
    ∀ ε > 0, ∃ n : ℕ, ∀ a ∈ A, ‖combExhTail ℱ n a‖ < ε := by
  intro ε hε
  obtain ⟨S, hS_fin, hS_cov⟩ := Metric.totallyBounded_iff.1 hA (ε / 2) (half_pos hε)
  have hS_tail : ∀ s : S, ∃ M : ℕ, ‖combExhTail ℱ M s.1‖ < ε / 2 := fun s ↦ by
    have ht := ((memCombExh_iff_tendsto_combNorm ℱ s.1).1 s.1.memCombExh').2
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 ht (ε / 2) (half_pos hε)
    have h1 := hM M le_rfl
    rw [dist_zero_right, Real.norm_of_nonneg (by rw [combNorm_def]; exact ENNReal.toReal_nonneg)]
      at h1
    exact ⟨M, by rwa [CombExh.norm_def, funext (combExhTail_apply ℱ M s.1)]⟩
  choose M hM using hS_tail
  let _ : Fintype S := hS_fin.fintype
  let n : ℕ := (Finset.univ : Finset S).sup M
  refine ⟨n, fun a ha ↦ ?_⟩
  obtain ⟨s, hsS, has⟩ := Set.mem_iUnion₂.1 (hS_cov ha)
  rw [Metric.mem_ball, dist_eq_norm] at has
  have htail_s : ‖combExhTail ℱ n s‖ < ε / 2 :=
    (combExhTail_norm_antitone ℱ s (Finset.le_sup (Finset.mem_univ (⟨s, hsS⟩ : S)))).trans_lt
      (hM ⟨s, hsS⟩)
  have htail_diff : ‖combExhTail ℱ n (a - s)‖ ≤ ‖a - s‖ := by
    rw [CombExh.norm_def, CombExh.norm_def, combNorm_def, combNorm_def,
      funext (combExhTail_apply ℱ n (a - s))]
    exact ENNReal.toReal_mono
      (memCombFin_def ℱ (a - s) |>.1 (a - s).memCombExh'.memCombFin).ne
      (combExtNorm_indicator_le ℱ _ _)
  have hsplit : combExhTail ℱ n a = combExhTail ℱ n (a - s) + combExhTail ℱ n s := by
    rw [← map_add, sub_add_cancel]
  calc ‖combExhTail ℱ n a‖
      = ‖combExhTail ℱ n (a - s) + combExhTail ℱ n s‖ := congrArg norm hsplit
    _ ≤ ‖combExhTail ℱ n (a - s)‖ + ‖combExhTail ℱ n s‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (htail_diff.trans_lt has) htail_s
    _ = ε := add_halves ε

private theorem isEquinormed_sub_combExh_of_uniform_tail {ℱ : CoveringFamily}
    {A : Set (CombExh ℱ)} (htail : ∀ ε > 0, ∃ n : ℕ, ∀ a ∈ A, ‖combExhTail ℱ n a‖ < ε) :
    Seminorm.IsEquinormed (combExhSeminorm ℱ) (A - A) := by
  rw [Seminorm.isEquinormed_def]
  intro ε hε
  obtain ⟨n, hn⟩ := htail (ε / 2) (half_pos hε)
  obtain ⟨ℬ, hℬ⟩ := exists_combFinSubfamily_norm_combExhPrefix_le ℱ n
  refine ⟨ℬ, ?_⟩
  rintro _ ⟨a, ha, b, hb, rfl⟩
  have hdecomp : a - b = combExhPrefix ℱ n (a - b) + combExhTail ℱ n (a - b) := by
    have h := DFunLike.congr_fun (combExhPrefix_add_combExhTail ℱ n) (a - b)
    simpa only [add_apply, ContinuousLinearMap.id_apply] using h.symm
  have htail_ab : ‖combExhTail ℱ n (a - b)‖ ≤ ε := by
    rw [map_sub]
    calc ‖combExhTail ℱ n a - combExhTail ℱ n b‖
        ≤ ‖combExhTail ℱ n a‖ + ‖combExhTail ℱ n b‖ := norm_sub_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add (hn a ha).le (hn b hb).le
      _ = ε := add_halves ε
  calc ‖a - b‖
      = ‖combExhPrefix ℱ n (a - b) + combExhTail ℱ n (a - b)‖ := congrArg norm hdecomp
    _ ≤ ‖combExhPrefix ℱ n (a - b)‖ + ‖combExhTail ℱ n (a - b)‖ := norm_add_le _ _
    _ ≤ combExhSeminorm ℱ ℬ (a - b) + ε := add_le_add (hℬ (a - b)) htail_ab
    _ = ε + combExhSeminorm ℱ ℬ (a - b) := add_comm _ _

/-- For a bounded subset `A` of `CombExh ℱ` (for an arbitrary covering family `ℱ`, without requiring
hereditariness), `A - A` is equinormed with respect to `combExhSeminorm ℱ` if and only if the
tail sums `∑_{k ∈ F ∩ [n + 1, ∞)} |a k|` vanish uniformly across `F ∈ ℱ` and `a ∈ A`. -/
theorem isEquinormed_sub_combExh_iff_forall_tail_sum {ℱ : CoveringFamily} {A : Set (CombExh ℱ)}
    (hA : Bornology.IsBounded A) :
    Seminorm.IsEquinormed (combExhSeminorm ℱ) (A - A) ↔
      ∀ ε > 0, ∃ n : ℕ, ∀ F : ℱ, ∀ a ∈ A,
        ∑ k ∈ (ℱ.finite_of_mem F.2).toFinset.filter (n + 1 ≤ ·), |a k| < ε := by
  rw [← forall_norm_combExhTail_lt_iff_forall_tail_sum_lt]
  exact ⟨fun hAA ↦ uniform_tail_of_totallyBounded_combExh
    ((Seminorm.totallyBounded_iff_isBounded_and_isEquinormed_sub
      (isNormingDirected_combExhSeminorm ℱ) (hasBoundedCauchySubseq_combExhSeminorm ℱ)).2
      ⟨hA, hAA⟩), isEquinormed_sub_combExh_of_uniform_tail⟩

/-- Full relative-compactness criterion in `CombExh ℱ`: `closure A` is compact if and only if `A`
is bounded and `‖combExhTail ℱ n a‖` converges to `0` uniformly across `a ∈ A`. -/
theorem isCompact_closure_combExh_iff_isBounded_and_uniform_tail (ℱ : CoveringFamily)
    (A : Set (CombExh ℱ)) :
    IsCompact (closure A) ↔
      Bornology.IsBounded A ∧ ∀ ε > 0, ∃ n : ℕ, ∀ a ∈ A, ‖combExhTail ℱ n a‖ < ε := by
  rw [Seminorm.isCompact_closure_iff_isBounded_and_isEquinormed_sub
    (isNormingDirected_combExhSeminorm ℱ) (hasBoundedCauchySubseq_combExhSeminorm ℱ)]
  exact ⟨fun ⟨hA, hAA⟩ ↦ ⟨hA, uniform_tail_of_totallyBounded_combExh
    ((Seminorm.totallyBounded_iff_isBounded_and_isEquinormed_sub
      (isNormingDirected_combExhSeminorm ℱ) (hasBoundedCauchySubseq_combExhSeminorm ℱ)).2
      ⟨hA, hAA⟩)⟩, fun ⟨hA, htail⟩ ↦ ⟨hA, isEquinormed_sub_combExh_of_uniform_tail htail⟩⟩

/-- Relative-compactness criterion for bounded subsets of `CombExh ℱ`: a bounded set `A` has
compact closure if and only if its tail norms `‖combExhTail ℱ n a‖` vanish uniformly on `A`. -/
theorem isCompact_closure_combExh_iff_uniform_tail {ℱ : CoveringFamily} {A : Set (CombExh ℱ)}
    (hA : Bornology.IsBounded A) :
    IsCompact (closure A) ↔ ∀ ε > 0, ∃ n : ℕ, ∀ a ∈ A, ‖combExhTail ℱ n a‖ < ε := by
  rw [isCompact_closure_combExh_iff_isBounded_and_uniform_tail, and_iff_right hA]

/-- Relative-compactness criterion for bounded subsets of `CombExh ℱ` in terms of uniform smallness
of `∑_{k ∈ F ∩ [n + 1, ∞)} |a k|` over all `F ∈ ℱ` and `a ∈ A` (valid for every covering family
`ℱ`, generalizing the hereditary case). -/
theorem isCompact_closure_combExh_iff_forall_tail_sum {ℱ : CoveringFamily} {A : Set (CombExh ℱ)}
    (hA : Bornology.IsBounded A) :
    IsCompact (closure A) ↔
      ∀ ε > 0, ∃ n : ℕ, ∀ F : ℱ, ∀ a ∈ A,
        ∑ k ∈ (ℱ.finite_of_mem F.2).toFinset.filter (n + 1 ≤ ·), |a k| < ε := by
  rw [isCompact_closure_combExh_iff_uniform_tail hA,
    forall_norm_combExhTail_lt_iff_forall_tail_sum_lt]

end ExhCompactness

/-! ### Difference-prefix compactness criterion in `CombFin ℱ` -/

section FinCompactness

/-- A subset `B` of `CombFin ℱ` is equinormed with respect to `combFinSeminorm ℱ` if and only if
initial-segment projections `combFinPrefix ℱ N` capture `‖z‖` uniformly on `B`. -/
theorem isEquinormed_combFin_iff_prefix (ℱ : CoveringFamily) (B : Set (CombFin ℱ)) :
    Seminorm.IsEquinormed (combFinSeminorm ℱ) B ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ z ∈ B, ‖z‖ - ε ≤ ‖combFinPrefix ℱ N z‖ := by
  rw [Seminorm.isEquinormed_def]
  refine ⟨fun hB ε hε ↦ ?_, fun hB ε hε ↦ ?_⟩
  · obtain ⟨ℬ, hℬ⟩ := hB ε hε
    let N : ℕ := (ℬ.1.biUnion id).sup id
    refine ⟨N, fun z hz ↦ ?_⟩
    have hsemi_eq : combFinSeminorm ℱ ℬ z = combFinSeminorm ℱ ℬ (combFinPrefix ℱ N z) := by
      rw [combFinSeminorm_apply, combFinSeminorm_apply, NNReal.coe_inj]
      refine Finset.sup_congr rfl fun F hF ↦ Finset.sum_congr rfl fun k hk ↦ ?_
      have hkN : k ≤ N := Finset.le_sup (f := id) (Finset.mem_biUnion.2 ⟨F, hF, hk⟩)
      rw [combFinPrefix_apply, Set.indicator_of_mem (Set.mem_Iic.2 hkN)]
    linarith [hℬ z hz, hsemi_eq ▸ combFinSeminorm_le_norm ℱ ℬ (combFinPrefix ℱ N z)]
  · obtain ⟨N, hN⟩ := hB ε hε
    obtain ⟨ℬ, hℬ, -⟩ := exists_combFinSubfamily_norm_combFinPrefix_le ℱ N
    exact ⟨ℬ, fun z hz ↦ by linarith [hN z hz, hℬ z]⟩

/-- Equinormedness of `A - A` in `CombFin ℱ` is equivalent to uniform approximation of `‖a - b‖`
by initial-segment prefix norms `‖combFinPrefix ℱ N (a - b)‖` over `a, b ∈ A`. -/
theorem isEquinormed_sub_combFin_iff_prefix (ℱ : CoveringFamily) (A : Set (CombFin ℱ)) :
    Seminorm.IsEquinormed (combFinSeminorm ℱ) (A - A) ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ a ∈ A, ∀ b ∈ A, ‖a - b‖ - ε ≤ ‖combFinPrefix ℱ N (a - b)‖ := by
  rw [isEquinormed_combFin_iff_prefix]
  refine forall₂_congr fun ε _ ↦ exists_congr fun N ↦ ⟨fun h a ha b hb ↦
    h (a - b) (Set.sub_mem_sub ha hb), ?_⟩
  rintro h _ ⟨a, ha, b, hb, rfl⟩
  exact h a ha b hb

/-- Relative-compactness criterion in `CombFin ℱ` via initial-segment projections of differences:
`closure A` is compact if and only if `A` is bounded and `‖combFinPrefix ℱ N (a - b)‖` uniformly
approximates `‖a - b‖` on `A`. -/
theorem isCompact_closure_combFin_iff_prefix_sub (ℱ : CoveringFamily) (A : Set (CombFin ℱ)) :
    IsCompact (closure A) ↔
      Bornology.IsBounded A ∧
        ∀ ε > 0, ∃ N : ℕ, ∀ a ∈ A, ∀ b ∈ A, ‖a - b‖ - ε ≤ ‖combFinPrefix ℱ N (a - b)‖ := by
  rw [Seminorm.isCompact_closure_iff_isBounded_and_isEquinormed_sub
    (isNormingDirected_combFinSeminorm ℱ) (hasBoundedCauchySubseq_combFinSeminorm ℱ),
    isEquinormed_sub_combFin_iff_prefix]

/-- Explicit `⨆ F : ℱ` formulation of `isCompact_closure_combFin_iff_prefix_sub`. -/
theorem isCompact_closure_combFin_iff_iSup_sub (ℱ : CoveringFamily) (A : Set (CombFin ℱ)) :
    IsCompact (closure A) ↔
      Bornology.IsBounded A ∧
        ∀ ε > 0, ∃ N : ℕ, ∀ a ∈ A, ∀ b ∈ A,
          (⨆ F : ℱ, ∑ k ∈ (ℱ.finite_of_mem F.2).toFinset, |a k - b k|) - ε ≤
            ⨆ F : ℱ, ∑ k ∈ (ℱ.finite_of_mem F.2).toFinset.filter (· ≤ N), |a k - b k| := by
  rw [isCompact_closure_combFin_iff_prefix_sub]
  refine and_congr_right' (forall₂_congr fun ε _ ↦ exists_congr fun N ↦
    forall₂_congr fun a _ ↦ forall₂_congr fun b _ ↦ ?_)
  simp_rw [← CombFin.sub_apply a b]
  rw [← norm_combFin_eq_iSup_sum ℱ (a - b), ← norm_combFinPrefix_eq_iSup ℱ N (a - b)]

end FinCompactness


end Papers.arxiv_2610_09810
