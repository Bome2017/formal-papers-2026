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

public import Papers.arxiv_2610_09810.Compactness

/-!
# Equinormed Sets, Directed Covering Families, and Covering by Weight

This module formalizes the first half of Section 6 of Jacek Gulgowski and Paweł Sawicki,
*Compactness in Combinatorial Banach Spaces and Beyond* (`arXiv:2610.09810v1`,
`combinatorial_paper.tex`): equinormed sets vs. relative compactness
when `FIN(ℱ) ≠ EXH(ℱ)`, Example 1 (`headMaxTailSumCover`), directed covering families and reduction
to `ℓ¹`, and covering by weight (`CoversByWeight`, `weightCoverSup`).

## Main declarations

* **Equinormed sets vs. relative compactness (§6, Prop. 1 & Ex. 1)**: `memCombExh_of_support_bdd`,
  `range_combExhToCombFinLI_ne_univ_iff`,
  `exists_equinormed_not_isCompact_closure_of_combFin_ne_combExh`,
  `exists_equinormed_not_isCompact_closure_of_range_ne_univ`, `headMaxTailSumCover`,
  `combExtNorm_headMaxTailSumCover`, `memCombExh_iff_memCombFin_headMaxTailSumCover`, and
  `headMaxTailSumEquinormedSet`.
* **Directed covering families (§6, Thm. 11 & Rem. 10)**: `IsDirectedFamily`,
  `isEquinormed_sub_combFin_of_isDirectedFamily`, `isEquinormed_sub_combExh_of_isDirectedFamily`,
  `isCompact_closure_combFin_iff_isBounded_and_isEquinormed_of_isDirectedFamily`,
  `isCompact_closure_combExh_iff_isBounded_and_isEquinormed_of_isDirectedFamily`,
  `hereditaryClosure_eq_finiteSetCover_of_isDirectedFamily`,
  `eq_finiteSetCover_of_isDirectedFamily_of_isHereditary`, and
  `combExtNorm_eq_tsum_of_isDirectedFamily`.
* **Covering by weight (§6, Def. 6, Rem. 11 & Ex. 2)**: `CoversByWeight`,
  `CoversByWeight.anti_alpha`, `mem_of_coversByWeight_one`, `coversByWeight_zero_of_nonempty`,
  `coversByWeight_powersetCard_sub_one`, `weightCoverSup`, and `coversByWeight_weightCoverSup`.

## Source correspondence

* `combinatorial_paper.tex` (`arXiv:2610.09810v1`), Section 6
  (lines 667–795): Proposition 1 (`prop:fin:exh:equinormed`), Example 1, Theorem 11 (`dirtheorem`),
  Remark 10, Definition 6 (`def:cov:by:weight`), Remark 11, and Example 2.

## Formalization Notes

None.
-/

public section

open Filter Topology Set Bornology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2610_09810

private def combFinSubfamilyUnion {ℱ : CoveringFamily}
    (ℬ₁ ℬ₂ : CombFinSubfamily ℱ) : CombFinSubfamily ℱ :=
  ⟨ℬ₁.1 ∪ ℬ₂.1, fun F hF ↦ (Finset.mem_union.1 hF).elim (ℬ₁.2 F) (ℬ₂.2 F)⟩

private theorem sum_abs_le_combNorm {ℱ : CoveringFamily} {x : ℕ → ℝ} (hx : MemCombFin ℱ x)
    (F : ℱ) : ∑ k ∈ (ℱ.finite_of_mem F.2).toFinset, |x k| ≤ combNorm ℱ x := by
  rw [combNorm_def, ← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (memCombFin_def ℱ x |>.1 hx).ne]
  have heq : ENNReal.ofReal (∑ k ∈ (ℱ.finite_of_mem F.2).toFinset, |x k|) =
      ∑ k ∈ (ℱ.finite_of_mem F.2).toFinset, ‖x k‖ₑ := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← Real.norm_eq_abs, ofReal_norm]
  exact heq ▸ sum_le_combExtNorm ℱ F.2 x


/-! ### Equinormed sets vs. relative compactness and directed covering families -/

section EquinormedDiscussion

/-- Every sequence vanishing above index `N` belongs to `EXH(ℱ)`. -/
theorem memCombExh_of_support_bdd (ℱ : CoveringFamily) {f : ℕ → ℝ} (N : ℕ)
    (hf : ∀ k, N < k → f k = 0) : MemCombExh ℱ f := by
  rw [memCombExh_def]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with m hm
  have hzero : (Set.Ici (m + 1)).indicator f = 0 := funext fun k ↦ by
    by_cases hk : m + 1 ≤ k
    · rw [Set.indicator_of_mem (Set.mem_Ici.2 hk), hf k (by omega), Pi.zero_apply]
    · rw [Set.indicator_of_notMem (Set.mem_Ici.not.2 hk), Pi.zero_apply]
  rw [hzero, combExtNorm_zero]

/-- The isometric inclusion `combExhToCombFinLI ℱ : CombExh ℱ →ₗᵢ[ℝ] CombFin ℱ` fails to be
surjective if and only if there exists a sequence in `FIN(ℱ) \ EXH(ℱ)`. -/
theorem range_combExhToCombFinLI_ne_univ_iff (ℱ : CoveringFamily) :
    Set.range (combExhToCombFinLI ℱ) ≠ Set.univ ↔
      ∃ x : ℕ → ℝ, MemCombFin ℱ x ∧ ¬ MemCombExh ℱ x := by
  rw [Set.ne_univ_iff_exists_notMem]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, hy⟩
    refine ⟨y, y.memCombFin', fun hyExh ↦ hy ⟨⟨y, hyExh⟩, ?_⟩⟩
    ext n; rw [combExhToCombFinLI_apply, CombExh.coe_mk]
  · rintro ⟨x, hxFin, hxExh⟩
    refine ⟨⟨x, hxFin⟩, fun ⟨z, hz⟩ ↦ hxExh ?_⟩
    have hfun : ⇑z = x := funext fun n ↦ by
      simpa only [combExhToCombFinLI_apply, CombFin.coe_mk] using DFunLike.congr_fun hz n
    exact hfun ▸ z.memCombExh'

/-- Whenever `FIN(ℱ) ≠ EXH(ℱ)` (witnessed by `x ∈ FIN(ℱ) \ EXH(ℱ)`), there exists a nonempty
bounded subset `A` of `CombExh ℱ` such that `A` is equinormed, `A - A` is not equinormed, and
`closure A` is not compact. -/
theorem exists_equinormed_not_isCompact_closure_of_combFin_ne_combExh {ℱ : CoveringFamily}
    (h : ∃ x : ℕ → ℝ, MemCombFin ℱ x ∧ ¬ MemCombExh ℱ x) :
    ∃ A : Set (CombExh ℱ),
      A.Nonempty ∧ Bornology.IsBounded A ∧ Seminorm.IsEquinormed (combExhSeminorm ℱ) A ∧
        ¬ Seminorm.IsEquinormed (combExhSeminorm ℱ) (A - A) ∧ ¬ IsCompact (closure A) := by
  obtain ⟨x, hxFin, hxExh⟩ := h
  let xFin : CombFin ℱ := ⟨x, hxFin⟩
  let a : ℕ → CombExh ℱ := fun n ↦ ⟨(Set.Iic n).indicator x, memCombExh_of_support_bdd ℱ n
    fun k hk ↦ Set.indicator_of_notMem (Set.mem_Iic.not.2 (not_le.2 hk)) x⟩
  let A : Set (CombExh ℱ) := Set.range a
  have hnorm_le (n : ℕ) : ‖a n‖ ≤ ‖xFin‖ := by
    rw [CombExh.norm_def, CombFin.norm_def, combNorm_def, combNorm_def]
    exact ENNReal.toReal_mono (memCombFin_def ℱ x |>.1 hxFin).ne (combExtNorm_indicator_le ℱ _ x)
  have hA_bdd : Bornology.IsBounded A :=
    (Metric.isBounded_closedBall (x := (0 : CombExh ℱ)) (r := ‖xFin‖)).subset fun _ ⟨n, h⟩ ↦
      h ▸ Metric.mem_closedBall.2 (dist_zero_right (a n) ▸ hnorm_le n)
  have hA_equi : Seminorm.IsEquinormed (combExhSeminorm ℱ) A := by
    rw [Seminorm.isEquinormed_def]; intro ε hε
    obtain ⟨ℬ₀, hℬ₀⟩ :=
      Seminorm.isEquinormed_singleton (isNormingDirected_combFinSeminorm ℱ) xFin ε hε
    let M : ℕ := (ℬ₀.1.biUnion id).sup id
    obtain ⟨ℬM, hℬM⟩ := exists_combFinSubfamily_norm_combExhPrefix_le ℱ M
    let ℬ : CombFinSubfamily ℱ := combFinSubfamilyUnion ℬ₀ ℬM
    refine ⟨ℬ, fun _ ⟨n, h⟩ ↦ h ▸ ?_⟩
    by_cases hnM : M ≤ n
    · have hsemi_eq : combFinSeminorm ℱ ℬ₀ xFin = combExhSeminorm ℱ ℬ₀ (a n) := by
        rw [combFinSeminorm_apply, combExhSeminorm_apply, NNReal.coe_inj]
        refine Finset.sup_congr rfl fun F hF ↦ Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k ≤ n := (Finset.le_sup (f := id) (Finset.mem_biUnion.2 ⟨F, hF, hk⟩)).trans hnM
        simp only [a, xFin, CombExh.coe_mk, CombFin.coe_mk,
          Set.indicator_of_mem (Set.mem_Iic.2 hkn)]
      linarith [hnorm_le n, hℬ₀ xFin rfl,
        combExhSeminorm_mono ℱ (ℬ₁ := ℬ₀) (ℬ₂ := ℬ) Finset.subset_union_left (a n)]
    · have hpre_eq : combExhPrefix ℱ M (a n) = a n := CombExh.ext fun k ↦ by
        rw [combExhPrefix_apply]
        by_cases hk : k ≤ M
        · rw [Set.indicator_of_mem (Set.mem_Iic.2 hk)]
        · simp only [a, CombExh.coe_mk, Set.indicator_of_notMem (Set.mem_Iic.not.2 hk),
            Set.indicator_of_notMem (Set.mem_Iic.not.2 (by omega : ¬ k ≤ n))]
      have hle_M : ‖a n‖ ≤ combExhSeminorm ℱ ℬM (a n) := by simpa only [hpre_eq] using hℬM (a n)
      linarith [combExhSeminorm_mono ℱ (ℬ₁ := ℬM) (ℬ₂ := ℬ) Finset.subset_union_right (a n)]
  have hnot_comp : ¬ IsCompact (closure A) := fun hcomp ↦ by
    have htail := (isCompact_closure_combExh_iff_forall_tail_sum hA_bdd).1 hcomp
    refine hxExh ((memCombExh_iff_tendsto_combNorm ℱ x).2 ⟨hxFin, Metric.tendsto_atTop.2 ?_⟩)
    intro ε hε; obtain ⟨N, hN⟩ := htail (ε / 2) (half_pos hε); refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_zero_right, Real.norm_of_nonneg (by rw [combNorm_def]; exact ENNReal.toReal_nonneg)]
    have hle_ext : combExtNorm ℱ ((Set.Ici (n + 1)).indicator x) ≤ ENNReal.ofReal (ε / 2) := by
      refine combExtNorm_le_iff.2 fun F ↦ ?_
      let S : Finset ℕ := (ℱ.finite_of_mem F.2).toFinset
      let m : ℕ := S.sup id
      have hsum_eq : (∑ k ∈ S, ‖(Set.Ici (n + 1)).indicator x k‖ₑ) =
          ENNReal.ofReal (∑ k ∈ S.filter (n + 1 ≤ ·), |a m k|) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _, Finset.sum_filter]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkm : k ≤ m := Finset.le_sup (f := id) hk
        by_cases hnk : n + 1 ≤ k
        · rw [Set.indicator_of_mem (Set.mem_Ici.2 hnk), ite_eq_left hnk]
          simp only [a, CombExh.coe_mk, Set.indicator_of_mem (Set.mem_Iic.2 hkm),
            ← Real.norm_eq_abs, ofReal_norm]
        · rw [Set.indicator_of_notMem (Set.mem_Ici.not.2 hnk), ite_eq_right hnk, eNorm_zero]
      rw [hsum_eq]
      exact ENNReal.ofReal_le_ofReal ((Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.monotone_filter_right S fun _ _ ↦ by omega) fun _ _ _ ↦ abs_nonneg _).trans
        (hN F (a m) ⟨m, rfl⟩).le)
    calc combNorm ℱ ((Set.Ici (n + 1)).indicator x)
        ≤ (ENNReal.ofReal (ε / 2)).toReal :=
          combNorm_def ℱ _ ▸ ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_ext
      _ = ε / 2 := ENNReal.toReal_ofReal (half_pos hε).le
      _ < ε := half_lt_self hε
  exact ⟨A, Set.range_nonempty a, hA_bdd, hA_equi, fun hAA ↦ hnot_comp
    ((Seminorm.isCompact_closure_iff_isBounded_and_isEquinormed_sub
      (isNormingDirected_combExhSeminorm ℱ) (hasBoundedCauchySubseq_combExhSeminorm ℱ)).2
      ⟨hA_bdd, hAA⟩), hnot_comp⟩

/-- Range-inequality formulation of `exists_equinormed_not_isCompact_closure_of_combFin_ne_combExh`.
-/
theorem exists_equinormed_not_isCompact_closure_of_range_ne_univ {ℱ : CoveringFamily}
    (h : Set.range (combExhToCombFinLI ℱ) ≠ Set.univ) :
    ∃ A : Set (CombExh ℱ),
      A.Nonempty ∧ Bornology.IsBounded A ∧ Seminorm.IsEquinormed (combExhSeminorm ℱ) A ∧
        ¬ Seminorm.IsEquinormed (combExhSeminorm ℱ) (A - A) ∧ ¬ IsCompact (closure A) :=
  exists_equinormed_not_isCompact_closure_of_combFin_ne_combExh
    ((range_combExhToCombFinLI_ne_univ_iff ℱ).1 h)

/-- Concrete non-vacuity check: `atMostOneCover` satisfies `FIN(ℱ) ≠ EXH(ℱ)` via the constant `1`
sequence. -/
theorem exists_memCombFin_not_memCombExh_atMostOneCover :
    ∃ x : ℕ → ℝ, MemCombFin atMostOneCover x ∧ ¬ MemCombExh atMostOneCover x := by
  refine ⟨fun _ ↦ (1 : ℝ), (memCombFin_def _ _).2
    ((combExtNorm_le_iff.2 fun F ↦ ?_).trans_lt ENNReal.one_lt_top), fun ht ↦ ?_⟩
  · have hto : (atMostOneCover.finite_of_mem F.2).toFinset.card ≤ 1 :=
      Set.ncard_eq_toFinset_card F.1 (mem_atMostOneCover_iff.1 F.2).1 ▸
        (mem_atMostOneCover_iff.1 F.2).2
    simpa using hto
  · obtain ⟨N, hN⟩ := eventually_atTop.1 ((memCombExh_def _ _).1 ht (Iio_mem_nhds zero_lt_one))
    have hle := enorm_apply_le_combExtNorm atMostOneCover
      ((Set.Ici (N + 1)).indicator fun _ ↦ (1 : ℝ)) (N + 1)
    rw [Set.indicator_of_mem (Set.mem_Ici.2 (le_refl (N + 1))), eNorm_one] at hle
    exact not_lt_of_ge hle (hN N le_rfl)

/-! #### Non-precompact equinormed sets when `FIN(ℱ) = EXH(ℱ)` -/

/-- The covering family `{{0}} ∪ {F ⊆ [1, ∞) | F.Finite}`, generating the space with norm
`max |x 0| (∑_{n ≥ 1} |x n|)`. -/
def headMaxTailSumCover : CoveringFamily where
  carrier := {{0}} ∪ {F : Set ℕ | F.Finite ∧ F ⊆ Set.Ici 1}
  finite_mem' := by rintro F (rfl | hF); exacts [Set.finite_singleton 0, hF.1]
  sUnion_eq_univ' := Set.eq_univ_of_forall fun k ↦ by
    rcases eq_or_ne k 0 with rfl | hk
    · exact ⟨{0}, Or.inl rfl, Set.mem_singleton 0⟩
    · exact ⟨{k}, Or.inr ⟨Set.finite_singleton k,
        Set.singleton_subset_iff.2 (Nat.pos_of_ne_zero hk)⟩, Set.mem_singleton k⟩

@[simp]
theorem mem_headMaxTailSumCover_iff {F : Set ℕ} :
    F ∈ headMaxTailSumCover ↔ F = {0} ∨ F.Finite ∧ F ⊆ Set.Ici 1 := Iff.rfl

/-- Extended combinatorial norm formula for `headMaxTailSumCover`:
`combExtNorm headMaxTailSumCover x = max ‖x 0‖ₑ (∑' n, ‖x (n + 1)‖ₑ)`. -/
theorem combExtNorm_headMaxTailSumCover (x : ℕ → ℝ) :
    combExtNorm headMaxTailSumCover x = max ‖x 0‖ₑ (∑' n : ℕ, ‖x (n + 1)‖ₑ) := by
  refine le_antisymm (combExtNorm_le_iff.2 fun F ↦ ?_) (max_le
    (enorm_apply_le_combExtNorm headMaxTailSumCover x 0) ?_)
  · rcases mem_headMaxTailSumCover_iff.1 F.2 with h0 | ⟨_, hsub⟩
    · have hto : (headMaxTailSumCover.finite_of_mem F.2).toFinset = {0} := by ext k; simp [h0]
      rw [hto, Finset.sum_singleton]; exact le_max_left _ _
    · let S : Finset ℕ := (headMaxTailSumCover.finite_of_mem F.2).toFinset
      have h1 : ∀ k ∈ S, 1 ≤ k := fun k hk ↦ hsub ((Set.Finite.mem_toFinset _).1 hk)
      have hinj : Set.InjOn (fun k : ℕ ↦ k - 1) S := fun a ha b hb hab ↦ by
        have ha1 := h1 a ha; have hb1 := h1 b hb; dsimp at hab; omega
      have hsum : (∑ k ∈ S, ‖x k‖ₑ) = ∑ j ∈ S.image (· - 1), ‖x (j + 1)‖ₑ := by
        rw [Finset.sum_image hinj]
        exact Finset.sum_congr rfl fun k hk ↦ by rw [Nat.sub_add_cancel (h1 k hk)]
      exact hsum ▸ (sum_le_tsum (S.image (· - 1))).trans (le_max_right _ _)
  · rw [ENNReal.tsum_eq_iSup_nat]; refine iSup_le fun N ↦ ?_
    let emb : ℕ ↪ ℕ := ⟨(· + 1), add_left_injective 1⟩
    let FN : Finset ℕ := (Finset.range N).map emb
    have hFN : (FN : Set ℕ) ∈ headMaxTailSumCover :=
      mem_headMaxTailSumCover_iff.2 (Or.inr ⟨FN.finite_toSet, fun k hk ↦ by
        obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hk); exact Nat.le_add_left 1 j⟩)
    exact (Finset.sum_map (Finset.range N) emb fun k ↦ ‖x k‖ₑ).symm.trans_le
      (finset_sum_le_combExtNorm headMaxTailSumCover hFN x)

private theorem summable_abs_succ_of_memCombFin_headMaxTailSumCover {x : ℕ → ℝ}
    (hx : MemCombFin headMaxTailSumCover x) : Summable (fun n : ℕ ↦ |x (n + 1)|) := by
  have hlt : max ‖x 0‖ₑ (∑' n : ℕ, ‖x (n + 1)‖ₑ) < ⊤ :=
    combExtNorm_headMaxTailSumCover x ▸ memCombFin_def headMaxTailSumCover x |>.1 hx
  simpa only [coe_nnNorm, Real.norm_eq_abs] using NNReal.summable_coe.2
    (ENNReal.tsum_coe_ne_top_iff_summable.1 (((le_max_right _ _).trans_lt hlt).ne))

/-- Real norm formula on `FIN(headMaxTailSumCover)`:
`combNorm headMaxTailSumCover x = max |x 0| (∑' n, |x (n + 1)|)`. -/
theorem combNorm_headMaxTailSumCover {x : ℕ → ℝ} (hx : MemCombFin headMaxTailSumCover x) :
    combNorm headMaxTailSumCover x = max |x 0| (∑' n : ℕ, |x (n + 1)|) := by
  have htsum_eq : (∑' n : ℕ, ‖x (n + 1)‖ₑ) = ENNReal.ofReal (∑' n : ℕ, |x (n + 1)|) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _)
      (summable_abs_succ_of_memCombFin_headMaxTailSumCover hx)]
    exact tsum_congr fun n ↦ by rw [← Real.norm_eq_abs, ofReal_norm]
  rw [combNorm_def, combExtNorm_headMaxTailSumCover, htsum_eq,
    ← ofReal_norm (x 0), Real.norm_eq_abs, ← ENNReal.ofReal_max,
    ENNReal.toReal_ofReal (le_max_of_le_left (abs_nonneg _))]

/-- For `headMaxTailSumCover`, the spaces `EXH` and `FIN` coincide (`EXH(ℱ) = FIN(ℱ)`). -/
theorem memCombExh_iff_memCombFin_headMaxTailSumCover (x : ℕ → ℝ) :
    MemCombExh headMaxTailSumCover x ↔ MemCombFin headMaxTailSumCover x := by
  refine ⟨MemCombExh.memCombFin, fun hx ↦ ?_⟩
  have hsum := summable_abs_succ_of_memCombFin_headMaxTailSumCover hx
  rw [memCombExh_def]
  have hc : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (∑' k : ℕ, |x ((k + m) + 1)|)) atTop (𝓝 0) := by
    have h := (ENNReal.continuous_ofReal.tendsto 0).comp
      (tendsto_sum_nat_add fun n ↦ |x (n + 1)|)
    rw [ENNReal.ofReal_zero] at h; exact h.congr fun _ ↦ rfl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc
    (fun _ ↦ zero_le) fun m ↦ ?_
  rw [combExtNorm_headMaxTailSumCover, Set.indicator_of_notMem (by simp : 0 ∉ Set.Ici (m + 1)),
    eNorm_zero, max_eq_right zero_le, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _)
      (hsum.comp_injective (add_left_injective m)), ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N ↦ ?_
  let emb : ℕ ↪ ℕ := ⟨fun k ↦ k + m, add_left_injective m⟩
  have hsub : (Finset.range N).filter (m ≤ ·) ⊆ (Finset.range N).map emb := fun i hi ↦ by
    obtain ⟨hiN, him⟩ := Finset.mem_filter.1 hi
    exact Finset.mem_map.2 ⟨i - m, Finset.mem_range.2 (by rw [Finset.mem_range] at hiN; omega),
      by dsimp [emb]; omega⟩
  calc ∑ i ∈ Finset.range N, ‖(Set.Ici (m + 1)).indicator x (i + 1)‖ₑ
      = ∑ i ∈ (Finset.range N).filter (m ≤ ·), ‖x (i + 1)‖ₑ := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : m ≤ i
        · rw [Set.indicator_of_mem (Set.mem_Ici.2 (by omega)), ite_eq_left hi]
        · rw [Set.indicator_of_notMem (Set.mem_Ici.not.2 (by omega)), ite_eq_right hi, eNorm_zero]
    _ ≤ ∑ k ∈ Finset.range N, ‖x ((k + m) + 1)‖ₑ :=
        (Finset.sum_le_sum_of_subset hsub).trans_eq
          (Finset.sum_map (Finset.range N) emb fun j ↦ ‖x (j + 1)‖ₑ)
    _ = ∑ k ∈ Finset.range N, ENNReal.ofReal |x ((k + m) + 1)| :=
        Finset.sum_congr rfl fun k _ ↦ by rw [← Real.norm_eq_abs, ofReal_norm]
    _ ≤ ∑' k : ℕ, ENNReal.ofReal |x ((k + m) + 1)| := sum_le_tsum (Finset.range N)

/-- Surjectivity of `combExhToCombFinLI headMaxTailSumCover`. -/
theorem range_combExhToCombFinLI_headMaxTailSumCover :
    Set.range (combExhToCombFinLI headMaxTailSumCover) = Set.univ := by
  by_contra hne
  obtain ⟨x, hxFin, hxExh⟩ := (range_combExhToCombFinLI_ne_univ_iff headMaxTailSumCover).1 hne
  exact hxExh ((memCombExh_iff_memCombFin_headMaxTailSumCover x).2 hxFin)

/-- The `n`-th witness sequence `𝟙_{{0, n + 1}} = e_0 + e_{n + 1}` in
`CombExh headMaxTailSumCover`. -/
noncomputable def headMaxTailSumSeq (n : ℕ) : CombExh headMaxTailSumCover :=
  ⟨charSeq ({0, n + 1} : Set ℕ), memCombExh_of_support_bdd headMaxTailSumCover (n + 1) fun k hk ↦
    charSeq_apply_notMem (by simp; omega)⟩

@[simp]
theorem headMaxTailSumSeq_apply (n k : ℕ) :
    headMaxTailSumSeq n k = charSeq ({0, n + 1} : Set ℕ) k := by rfl

/-- Every witness sequence `headMaxTailSumSeq n` has norm `1`. -/
@[simp]
theorem norm_headMaxTailSumSeq (n : ℕ) : ‖headMaxTailSumSeq n‖ = 1 := by
  have hext : combExtNorm headMaxTailSumCover (headMaxTailSumSeq n) = 1 := by
    rw [combExtNorm_headMaxTailSumCover, headMaxTailSumSeq_apply,
      charSeq_apply_mem (Set.mem_insert 0 _), eNorm_one]
    have htail : (fun k : ℕ ↦ ‖headMaxTailSumSeq n (k + 1)‖ₑ) = Pi.single n 1 := funext fun k ↦ by
      rw [headMaxTailSumSeq_apply]
      by_cases hkn : k = n
      · subst hkn; rw [charSeq_apply_mem (Set.mem_insert_of_mem 0 (Set.mem_singleton _)),
          Pi.single_eq_same, eNorm_one]
      · rw [charSeq_apply_notMem (by simp [hkn]), Pi.single_eq_of_ne hkn, eNorm_zero]
    rw [htail, tsum_pi_single, max_self]
  rw [CombExh.norm_def, combNorm_def, hext, ENNReal.toReal_one]

/-- Distinct witness sequences in `CombExh headMaxTailSumCover` lie at distance `2`. -/
theorem norm_headMaxTailSumSeq_sub {m n : ℕ} (hmn : m ≠ n) :
    ‖headMaxTailSumSeq m - headMaxTailSumSeq n‖ = 2 := by
  let z : CombExh headMaxTailSumCover := headMaxTailSumSeq m - headMaxTailSumSeq n
  have hzm : z (m + 1) = 1 := by
    rw [CombExh.sub_apply, headMaxTailSumSeq_apply, headMaxTailSumSeq_apply,
      charSeq_apply_mem (Set.mem_insert_of_mem 0 (Set.mem_singleton _)),
      charSeq_apply_notMem (by simp [hmn]), sub_zero]
  have hzn : z (n + 1) = -1 := by
    rw [CombExh.sub_apply, headMaxTailSumSeq_apply, headMaxTailSumSeq_apply,
      charSeq_apply_notMem (by simp [hmn.symm]),
      charSeq_apply_mem (Set.mem_insert_of_mem 0 (Set.mem_singleton _)), zero_sub]
  have hext : combExtNorm headMaxTailSumCover z = 2 := by
    rw [combExtNorm_headMaxTailSumCover, show z 0 = 0 by simp [z, CombExh.sub_apply],
      eNorm_zero, max_eq_right zero_le]
    have hsum_eq : (∑' k : ℕ, ‖z (k + 1)‖ₑ) = ∑ k ∈ ({m, n} : Finset ℕ), ‖z (k + 1)‖ₑ :=
      tsum_eq_sum fun k hk ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        rw [show z (k + 1) = 0 by
          rw [CombExh.sub_apply, headMaxTailSumSeq_apply, headMaxTailSumSeq_apply,
            charSeq_apply_notMem (by simp [hk.1]), charSeq_apply_notMem (by simp [hk.2]), sub_zero],
          eNorm_zero]
    rw [hsum_eq, Finset.sum_pair hmn, hzm, hzn, eNorm_one, eNorm_neg, eNorm_one]; norm_num
  change ‖z‖ = 2; rw [CombExh.norm_def, combNorm_def, hext]; norm_num

/-- The set `{e_0 + e_{n + 1} | n : ℕ}` in `CombExh headMaxTailSumCover`, showing that even when
`FIN(ℱ) = EXH(ℱ)` an equinormed bounded set need not have equinormed difference set or compact
closure. -/
noncomputable def headMaxTailSumEquinormedSet : Set (CombExh headMaxTailSumCover) :=
  Set.range headMaxTailSumSeq

theorem headMaxTailSumEquinormedSet_def :
    headMaxTailSumEquinormedSet = Set.range headMaxTailSumSeq := by rfl

@[simp]
theorem mem_headMaxTailSumEquinormedSet_iff {x : CombExh headMaxTailSumCover} :
    x ∈ headMaxTailSumEquinormedSet ↔ ∃ n : ℕ, headMaxTailSumSeq n = x := Iff.rfl

/-- `headMaxTailSumEquinormedSet` is nonempty. -/
theorem nonempty_headMaxTailSumEquinormedSet : headMaxTailSumEquinormedSet.Nonempty :=
  Set.range_nonempty headMaxTailSumSeq

/-- `headMaxTailSumEquinormedSet` is bounded in `CombExh headMaxTailSumCover`. -/
theorem isBounded_headMaxTailSumEquinormedSet :
    Bornology.IsBounded headMaxTailSumEquinormedSet :=
  (Metric.isBounded_closedBall (x := (0 : CombExh headMaxTailSumCover)) (r := 1)).subset
    fun _ ⟨n, h⟩ ↦ h ▸ by rw [Metric.mem_closedBall, dist_zero_right, norm_headMaxTailSumSeq]

/-- `headMaxTailSumEquinormedSet` is equinormed with respect to
`combExhSeminorm headMaxTailSumCover`, witnessed by the singleton subfamily `{{0}}`. -/
theorem isEquinormed_headMaxTailSumEquinormedSet :
    Seminorm.IsEquinormed (combExhSeminorm headMaxTailSumCover) headMaxTailSumEquinormedSet := by
  rw [Seminorm.isEquinormed_def]; intro ε hε
  let ℬ : CombFinSubfamily headMaxTailSumCover :=
    ⟨{{0}}, fun F hF ↦ Finset.mem_singleton.1 hF ▸
      mem_headMaxTailSumCover_iff.2 (Or.inl (by simp))⟩
  refine ⟨ℬ, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hsemi : combExhSeminorm headMaxTailSumCover ℬ (headMaxTailSumSeq n) = 1 := by
    rw [combExhSeminorm_apply]
    change ((({{0}} : Finset (Finset ℕ)).sup fun F ↦
      ∑ k ∈ F, ‖headMaxTailSumSeq n k‖₊ : ℝ≥0) : ℝ) = 1
    rw [Finset.sup_singleton, Finset.sum_singleton, headMaxTailSumSeq_apply,
      charSeq_apply_mem (Set.mem_insert 0 _), nnNorm_one, NNReal.coe_one]
  linarith [norm_headMaxTailSumSeq n]

/-- `headMaxTailSumEquinormedSet - headMaxTailSumEquinormedSet` is not equinormed with respect to
`combExhSeminorm headMaxTailSumCover`. -/
theorem not_isEquinormed_sub_headMaxTailSumEquinormedSet :
    ¬ Seminorm.IsEquinormed (combExhSeminorm headMaxTailSumCover)
      (headMaxTailSumEquinormedSet - headMaxTailSumEquinormedSet) := by
  rw [Seminorm.isEquinormed_def]; intro h
  obtain ⟨ℬ, hℬ⟩ := h 1 zero_lt_one
  let N : ℕ := (ℬ.1.biUnion id).sup id
  let z : CombExh headMaxTailSumCover := headMaxTailSumSeq N - headMaxTailSumSeq (N + 1)
  have hsemi : combExhSeminorm headMaxTailSumCover ℬ z = 0 := by
    rw [combExhSeminorm_apply, NNReal.coe_eq_zero, ← bot_eq_zero, Finset.sup_eq_bot_iff]
    intro F hF; rw [bot_eq_zero]; refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkN : k ≤ N := Finset.le_sup (f := id) (Finset.mem_biUnion.2 ⟨F, hF, hk⟩)
    have hzk : z k = 0 := by
      rcases eq_or_ne k 0 with rfl | hk0
      · simp [z, CombExh.sub_apply]
      · rw [CombExh.sub_apply, headMaxTailSumSeq_apply, headMaxTailSumSeq_apply,
          charSeq_apply_notMem (by simp [hk0]; omega),
          charSeq_apply_notMem (by simp [hk0]; omega), sub_zero]
    rw [hzk, nnNorm_zero]
  linarith [hℬ z (Set.sub_mem_sub ⟨N, rfl⟩ ⟨N + 1, rfl⟩),
    show ‖z‖ = 2 from norm_headMaxTailSumSeq_sub (by omega)]

/-- `closure headMaxTailSumEquinormedSet` is not compact in `CombExh headMaxTailSumCover`. -/
theorem not_isCompact_closure_headMaxTailSumEquinormedSet :
    ¬ IsCompact (closure headMaxTailSumEquinormedSet) := fun hcomp ↦
  not_isEquinormed_sub_headMaxTailSumEquinormedSet
    ((Seminorm.isCompact_closure_iff_isBounded_and_isEquinormed_sub
      (isNormingDirected_combExhSeminorm headMaxTailSumCover)
      (hasBoundedCauchySubseq_combExhSeminorm headMaxTailSumCover)).1 hcomp).2

/-! #### Directed covering families -/

/-- A covering family `ℱ` is directed if the union of any two members of `ℱ` is contained in some
member of `ℱ`. -/
def IsDirectedFamily (ℱ : CoveringFamily) : Prop :=
  ∀ ⦃D : Set ℕ⦄, D ∈ ℱ → ∀ ⦃B : Set ℕ⦄, B ∈ ℱ → ∃ C ∈ ℱ, D ∪ B ⊆ C

theorem isDirectedFamily_def (ℱ : CoveringFamily) :
    IsDirectedFamily ℱ ↔ ∀ ⦃D : Set ℕ⦄, D ∈ ℱ → ∀ ⦃B : Set ℕ⦄, B ∈ ℱ → ∃ C ∈ ℱ, D ∪ B ⊆ C :=
  Iff.rfl

/-- Equinormedness in `CombExh ℱ` coincides with equinormedness of the isometric image in
`CombFin ℱ`. -/
theorem isEquinormed_combExhSeminorm_iff_image (ℱ : CoveringFamily) (A : Set (CombExh ℱ)) :
    Seminorm.IsEquinormed (combExhSeminorm ℱ) A ↔
      Seminorm.IsEquinormed (combFinSeminorm ℱ) (combExhToCombFinLI ℱ '' A) := by
  simp only [Seminorm.isEquinormed_def, Set.forall_mem_image, LinearIsometry.norm_map,
    combExhSeminorm_apply, combFinSeminorm_apply, combExhToCombFinLI_apply]

/-- If `ℱ` is directed, then for any subset `A` of `CombFin ℱ` (not necessarily bounded),
equinormedness of `A` implies equinormedness of `A - A`. -/
theorem isEquinormed_sub_combFin_of_isDirectedFamily {ℱ : CoveringFamily}
    (hD : IsDirectedFamily ℱ) {A : Set (CombFin ℱ)}
    (hA : Seminorm.IsEquinormed (combFinSeminorm ℱ) A) :
    Seminorm.IsEquinormed (combFinSeminorm ℱ) (A - A) := by
  rw [Seminorm.isEquinormed_def] at hA ⊢
  intro ε hε
  obtain ⟨ℬ₀, hℬ₀⟩ := hA (ε / 3) (by positivity)
  obtain ⟨F₀, hF₀⟩ := ℱ.nonempty_coe
  let f₀ : Finset ℕ := (ℱ.finite_of_mem hF₀).toFinset
  let ℬ : CombFinSubfamily ℱ :=
    combFinSubfamilyUnion ℬ₀ ⟨{f₀}, fun G hG ↦ by
      rw [Finset.mem_singleton.1 hG, Set.Finite.coe_toFinset]; exact hF₀⟩
  have hℬ_ne : ℬ.1.Nonempty := ⟨f₀, Finset.mem_union_right _ (Finset.mem_singleton_self f₀)⟩
  have hℬ_equi : ∀ v ∈ A, ‖v‖ ≤ ε / 3 + combFinSeminorm ℱ ℬ v := fun v hv ↦
    (hℬ₀ v hv).trans (add_le_add_right
      (combFinSeminorm_mono ℱ (ℬ₁ := ℬ₀) (ℬ₂ := ℬ) Finset.subset_union_left v) _)
  let U : Finset ℕ := ℬ.1.biUnion id
  obtain ⟨ℬ', hℬ'⟩ := exists_combFinSubfamily_inter_rep ℱ U
  refine ⟨ℬ', ?_⟩
  rintro _ ⟨x, hxA, y, hyA, rfl⟩
  let z : CombFin ℱ := x - y
  have hbdd_z : BddAbove (Set.range fun R : ℱ ↦ ∑ k ∈ (ℱ.finite_of_mem R.2).toFinset, |z k|) :=
    ⟨‖z‖, Set.forall_mem_range.2 fun R ↦ CombFin.norm_def z ▸ sum_abs_le_combNorm z.memCombFin' R⟩
  have hlt_z : ‖z‖ - ε / 3 < ⨆ R : ℱ, ∑ k ∈ (ℱ.finite_of_mem R.2).toFinset, |z k| := by
    rw [← norm_combFin_eq_iSup_sum]; linarith
  obtain ⟨R, hR⟩ := (lt_ciSup_iff hbdd_z).1 hlt_z
  let Rfin : Finset ℕ := (ℱ.finite_of_mem R.2).toFinset
  let W : Finset ℕ := Rfin ∩ U
  let S : Finset ℕ := Rfin \ U
  have hS_bound : ∀ v ∈ A, ∑ k ∈ S, |v k| ≤ ε / 3 := fun v hv ↦ by
    obtain ⟨P, hP_mem, hP_sup⟩ := Finset.exists_mem_eq_sup ℬ.1 hℬ_ne (fun G ↦ ∑ k ∈ G, ‖v k‖₊)
    have hsemi_P : combFinSeminorm ℱ ℬ v = ∑ k ∈ P, |v k| := by
      rw [combFinSeminorm_apply, hP_sup]
      push_cast; exact Finset.sum_congr rfl fun k _ ↦ Real.norm_eq_abs (v k)
    have hdisj : Disjoint P S :=
      Finset.disjoint_left.2 fun k hkP hkS ↦
        (Finset.mem_sdiff.1 hkS).2 (Finset.mem_biUnion.2 ⟨P, hP_mem, hkP⟩)
    obtain ⟨Q, hQ, hPQ⟩ := hD (ℬ.2 P hP_mem) R.2
    have hPS_sub : P ∪ S ⊆ (ℱ.finite_of_mem hQ).toFinset := fun k hk ↦ by
      rw [Set.Finite.mem_toFinset]
      exact (Finset.mem_union.1 hk).elim (fun hkP ↦ hPQ (Or.inl hkP))
        (fun hkS ↦ hPQ (Or.inr ((Set.Finite.mem_toFinset _).1 (Finset.mem_sdiff.1 hkS).1)))
    have hQ_le : ∑ k ∈ P ∪ S, |v k| ≤ ‖v‖ :=
      (Finset.sum_le_sum_of_subset_of_nonneg hPS_sub fun _ _ _ ↦ abs_nonneg _).trans
        (CombFin.norm_def v ▸ sum_abs_le_combNorm v.memCombFin' ⟨Q, hQ⟩)
    rw [Finset.sum_union hdisj, ← hsemi_P] at hQ_le
    linarith [hℬ_equi v hv]
  have hS_z : ∑ k ∈ S, |z k| ≤ 2 * (ε / 3) := by
    calc ∑ k ∈ S, |z k|
        ≤ ∑ k ∈ S, (|x k| + |y k|) := Finset.sum_le_sum fun k _ ↦ abs_sub _ _
      _ = (∑ k ∈ S, |x k|) + ∑ k ∈ S, |y k| := Finset.sum_add_distrib
      _ ≤ ε / 3 + ε / 3 := add_le_add (hS_bound x hxA) (hS_bound y hyA)
      _ = 2 * (ε / 3) := (two_mul _).symm
  obtain ⟨B, hB, hBU⟩ := hℬ' R.1 R.2
  have hW_sub : W ⊆ B := by change Rfin ∩ U ⊆ B; rw [hBU]; exact Finset.inter_subset_left
  have hW_z : ∑ k ∈ W, |z k| ≤ combFinSeminorm ℱ ℬ' z := by
    calc ∑ k ∈ W, |z k|
        ≤ ∑ k ∈ B, |z k| := Finset.sum_le_sum_of_subset_of_nonneg hW_sub fun _ _ _ ↦ abs_nonneg _
      _ = ((∑ k ∈ B, ‖z k‖₊ : ℝ≥0) : ℝ) := by
          push_cast; exact Finset.sum_congr rfl fun k _ ↦ (Real.norm_eq_abs (z k)).symm
      _ ≤ combFinSeminorm ℱ ℬ' z := by
          rw [combFinSeminorm_apply]
          exact NNReal.coe_le_coe.2 (Finset.le_sup (f := fun G ↦ ∑ k ∈ G, ‖z k‖₊) hB)
  have hWS_disj : Disjoint W S :=
    Finset.disjoint_left.2 fun k hkW hkS ↦ (Finset.mem_sdiff.1 hkS).2 (Finset.mem_inter.1 hkW).2
  have hWS_eq : W ∪ S = Rfin := by
    ext k; simp only [W, S, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases hkU : k ∈ U <;> simp [hkU]
  have hR_split : ∑ k ∈ Rfin, |z k| = (∑ k ∈ W, |z k|) + ∑ k ∈ S, |z k| := by
    rw [← hWS_eq, Finset.sum_union hWS_disj]
  change ‖z‖ ≤ ε + combFinSeminorm ℱ ℬ' z
  linarith

/-- If `ℱ` is directed, then for any subset `A` of `CombExh ℱ` (not necessarily bounded),
equinormedness of `A` implies equinormedness of `A - A`. -/
theorem isEquinormed_sub_combExh_of_isDirectedFamily {ℱ : CoveringFamily}
    (hD : IsDirectedFamily ℱ) {A : Set (CombExh ℱ)}
    (hA : Seminorm.IsEquinormed (combExhSeminorm ℱ) A) :
    Seminorm.IsEquinormed (combExhSeminorm ℱ) (A - A) := by
  rw [isEquinormed_combExhSeminorm_iff_image, Set.image_sub]
  exact isEquinormed_sub_combFin_of_isDirectedFamily hD
    ((isEquinormed_combExhSeminorm_iff_image ℱ A).1 hA)

/-- When `ℱ` is directed, relative compactness in `CombFin ℱ` is equivalent to boundedness and
equinormedness of `A` itself (without passing to `A - A`). -/
theorem isCompact_closure_combFin_iff_isBounded_and_isEquinormed_of_isDirectedFamily
    {ℱ : CoveringFamily} (hD : IsDirectedFamily ℱ) (A : Set (CombFin ℱ)) :
    IsCompact (closure A) ↔
      Bornology.IsBounded A ∧ Seminorm.IsEquinormed (combFinSeminorm ℱ) A := by
  refine ⟨fun hcomp ↦ ?_, fun ⟨hA_bdd, hA_equi⟩ ↦ ?_⟩
  · have htb : TotallyBounded A := hcomp.totallyBounded.subset subset_closure
    exact ⟨htb.isBounded,
      Seminorm.isEquinormed_of_totallyBounded (isNormingDirected_combFinSeminorm ℱ) htb⟩
  · exact (Seminorm.isCompact_closure_iff_isBounded_and_isEquinormed_sub
      (isNormingDirected_combFinSeminorm ℱ) (hasBoundedCauchySubseq_combFinSeminorm ℱ)).2
      ⟨hA_bdd, isEquinormed_sub_combFin_of_isDirectedFamily hD hA_equi⟩

/-- When `ℱ` is directed, relative compactness in `CombExh ℱ` is equivalent to boundedness and
equinormedness of `A` itself (without passing to `A - A`). -/
theorem isCompact_closure_combExh_iff_isBounded_and_isEquinormed_of_isDirectedFamily
    {ℱ : CoveringFamily} (hD : IsDirectedFamily ℱ) (A : Set (CombExh ℱ)) :
    IsCompact (closure A) ↔
      Bornology.IsBounded A ∧ Seminorm.IsEquinormed (combExhSeminorm ℱ) A := by
  refine ⟨fun hcomp ↦ ?_, fun ⟨hA_bdd, hA_equi⟩ ↦ ?_⟩
  · have htb : TotallyBounded A := hcomp.totallyBounded.subset subset_closure
    exact ⟨htb.isBounded,
      Seminorm.isEquinormed_of_totallyBounded (isNormingDirected_combExhSeminorm ℱ) htb⟩
  · exact (Seminorm.isCompact_closure_iff_isBounded_and_isEquinormed_sub
      (isNormingDirected_combExhSeminorm ℱ) (hasBoundedCauchySubseq_combExhSeminorm ℱ)).2
      ⟨hA_bdd, isEquinormed_sub_combExh_of_isDirectedFamily hD hA_equi⟩

private theorem exists_superset_of_isDirectedFamily {ℱ : CoveringFamily}
    (hD : IsDirectedFamily ℱ) (s : Finset ℕ) : ∃ C ∈ ℱ, (s : Set ℕ) ⊆ C := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨C, hC⟩ := ℱ.nonempty_coe
    exact Finset.coe_empty ▸ ⟨C, hC, Set.empty_subset C⟩
  | @insert a s _ ih =>
    obtain ⟨Fa, hFa, haF⟩ := ℱ.exists_mem a
    obtain ⟨Cs, hCs, hsC⟩ := ih
    obtain ⟨C, hC, hUC⟩ := hD hFa hCs
    refine ⟨C, hC, ?_⟩
    rw [Finset.coe_insert, Set.insert_eq]
    exact (Set.union_subset_union (Set.singleton_subset_iff.2 haF) hsC).trans hUC

/-- `finiteSetCover` is a directed covering family. -/
theorem isDirectedFamily_finiteSetCover : IsDirectedFamily finiteSetCover :=
  fun _ hD _ hB ↦ ⟨_, mem_finiteSetCover_iff.2
    ((mem_finiteSetCover_iff.1 hD).union (mem_finiteSetCover_iff.1 hB)), Set.Subset.rfl⟩

/-- Every directed covering family has hereditary closure equal to `finiteSetCover` (`ℱ_{< ∞}`). -/
theorem hereditaryClosure_eq_finiteSetCover_of_isDirectedFamily {ℱ : CoveringFamily}
    (hD : IsDirectedFamily ℱ) : hereditaryClosure ℱ = finiteSetCover := by
  refine SetLike.ext fun G ↦ ⟨fun hG ↦ subset_finiteSetCover (hereditaryClosure ℱ) hG, fun hG ↦ ?_⟩
  have hfin : G.Finite := mem_finiteSetCover_iff.1 hG
  obtain ⟨C, hC, hGC⟩ := exists_superset_of_isDirectedFamily hD hfin.toFinset
  exact mem_hereditaryClosure_iff.2 ⟨C, hC, Set.Finite.coe_toFinset hfin ▸ hGC⟩

/-- `finiteSetCover` is the unique covering family that is simultaneously directed and
hereditary. -/
theorem eq_finiteSetCover_of_isDirectedFamily_of_isHereditary {ℱ : CoveringFamily}
    (hD : IsDirectedFamily ℱ) (hH : IsHereditary ℱ) : ℱ = finiteSetCover := by
  rw [← hereditaryClosure_eq_self_of_isHereditary hH,
    hereditaryClosure_eq_finiteSetCover_of_isDirectedFamily hD]

/-- Characterization of `finiteSetCover` as the unique directed hereditary covering family. -/
theorem eq_finiteSetCover_iff_isDirectedFamily_and_isHereditary (ℱ : CoveringFamily) :
    ℱ = finiteSetCover ↔ IsDirectedFamily ℱ ∧ IsHereditary ℱ :=
  ⟨fun h ↦ h ▸ ⟨isDirectedFamily_finiteSetCover, isHereditary_finiteSetCover⟩,
    fun ⟨hD, hH⟩ ↦ eq_finiteSetCover_of_isDirectedFamily_of_isHereditary hD hH⟩

/-- The extended combinatorial norm of `finiteSetCover` is the `ℓ¹` sum `∑' n, ‖x n‖ₑ`. -/
@[simp]
theorem combExtNorm_finiteSetCover (x : ℕ → ℝ) :
    combExtNorm finiteSetCover x = ∑' n : ℕ, ‖x n‖ₑ := by
  refine le_antisymm (combExtNorm_le_tsum finiteSetCover x) ?_
  rw [ENNReal.tsum_eq_iSup_nat]
  exact iSup_le fun N ↦ finset_sum_le_combExtNorm finiteSetCover
    (mem_finiteSetCover_iff.2 (Finset.range N).finite_toSet) x

/-- Every directed covering family induces the `ℓ¹` extended norm `∑' n, ‖x n‖ₑ`. -/
theorem combExtNorm_eq_tsum_of_isDirectedFamily {ℱ : CoveringFamily} (hD : IsDirectedFamily ℱ)
    (x : ℕ → ℝ) : combExtNorm ℱ x = ∑' n : ℕ, ‖x n‖ₑ := by
  rw [← combExtNorm_hereditaryClosure ℱ x,
    hereditaryClosure_eq_finiteSetCover_of_isDirectedFamily hD, combExtNorm_finiteSetCover]

end EquinormedDiscussion


/-! ### Covering by weight (§6, Definition 6, Remark 11, Example 2) -/

section CoveringByWeight

variable {V : Type*}

/-- A family `ℰ : Set (Finset V)` *covers at least `α` of `C : Finset V` by weight* (`ℰ ∈ W_α(C)`)
if every `E ∈ ℰ` is a nonempty subset of `C` and for every `x : V → ℝ`, some `E ∈ ℰ` satisfies
`α * ∑ i ∈ C, |x i| ≤ ∑ i ∈ E, |x i|`. -/
def CoversByWeight (α : ℝ) (C : Finset V) (ℰ : Set (Finset V)) : Prop :=
  (∀ E ∈ ℰ, E ⊆ C ∧ E.Nonempty) ∧
    ∀ x : V → ℝ, ∃ E ∈ ℰ, α * (∑ i ∈ C, |x i|) ≤ ∑ i ∈ E, |x i|

theorem coversByWeight_def (α : ℝ) (C : Finset V) (ℰ : Set (Finset V)) :
    CoversByWeight α C ℰ ↔ (∀ E ∈ ℰ, E ⊆ C ∧ E.Nonempty) ∧
      ∀ x : V → ℝ, ∃ E ∈ ℰ, α * (∑ i ∈ C, |x i|) ≤ ∑ i ∈ E, |x i| := by rfl

@[grind =] theorem coversByWeight_iff {α : ℝ} {C : Finset V} {ℰ : Set (Finset V)} :
    CoversByWeight α C ℰ ↔ (∀ E ∈ ℰ, E ⊆ C ∧ E.Nonempty) ∧
      ∀ x : V → ℝ, ∃ E ∈ ℰ, α * (∑ i ∈ C, |x i|) ≤ ∑ i ∈ E, |x i| := by rfl

/-- Every member of a weight-covering family `ℰ ∈ W_α(C)` is a nonempty subset of `C`. -/
theorem CoversByWeight.subset_and_nonempty {α : ℝ} {C : Finset V} {ℰ : Set (Finset V)}
    (h : CoversByWeight α C ℰ) {E : Finset V} (hE : E ∈ ℰ) : E ⊆ C ∧ E.Nonempty :=
  (coversByWeight_iff.1 h).1 E hE

/-- Every weight-covering family `ℰ ∈ W_α(C)` is nonempty. -/
theorem CoversByWeight.nonempty_family {α : ℝ} {C : Finset V} {ℰ : Set (Finset V)}
    (h : CoversByWeight α C ℰ) : ℰ.Nonempty :=
  let ⟨E, hE, _⟩ := (coversByWeight_iff.1 h).2 (fun _ ↦ 0); ⟨E, hE⟩

/-- Weight covering is antitone in the threshold parameter `α`: `α' ≤ α` implies
`W_α(C) ⊆ W_{α'}(C)`. -/
theorem CoversByWeight.anti_alpha {α α' : ℝ} {C : Finset V} {ℰ : Set (Finset V)}
    (hα : α' ≤ α) (h : CoversByWeight α C ℰ) : CoversByWeight α' C ℰ := by
  rw [coversByWeight_iff] at h ⊢
  refine ⟨h.1, fun x ↦ ?_⟩; obtain ⟨E, hE, hle⟩ := h.2 x
  exact ⟨E, hE, (mul_le_mul_of_nonneg_right hα
    (Finset.sum_nonneg fun i _ ↦ abs_nonneg (x i))).trans hle⟩

/-- If `ℰ` covers fraction `1` of a nonempty finite set `C` by weight, then `C ∈ ℰ`. -/
theorem mem_of_coversByWeight_one {C : Finset V} {ℰ : Set (Finset V)}
    (hC : C.Nonempty) (h : CoversByWeight 1 C ℰ) : C ∈ ℰ := by
  rw [coversByWeight_iff] at h
  obtain ⟨_, _⟩ := hC; obtain ⟨E, hE, hle⟩ := h.2 (fun _ ↦ 1)
  have hcard : C.card ≤ E.card := by simpa [abs_of_nonneg (zero_le_one' ℝ)] using hle
  exact (Finset.eq_of_subset_of_card_le (h.1 E hE).1 hcard) ▸ hE

/-- Any nonempty family `ℰ` of nonempty subsets of `C` covers fraction `0` of `C` by weight. -/
theorem coversByWeight_zero_of_nonempty {C : Finset V} {ℰ : Set (Finset V)}
    (hsub : ∀ E ∈ ℰ, E ⊆ C ∧ E.Nonempty) (hne : ℰ.Nonempty) : CoversByWeight 0 C ℰ :=
  coversByWeight_iff.2 ⟨hsub, fun x ↦ let ⟨E, hE⟩ := hne
    ⟨E, hE, by simpa using Finset.sum_nonneg fun i _ ↦ abs_nonneg (x i)⟩⟩

/-- When `2 ≤ C.card`, the family of `(C.card - 1)`-element subsets of `C` covers fraction
`1 - 1 / C.card` of `C` by weight. -/
theorem coversByWeight_powersetCard_sub_one {C : Finset V} (hC : 2 ≤ C.card) :
    CoversByWeight (1 - 1 / (C.card : ℝ)) C {B : Finset V | B ⊆ C ∧ B.card = C.card - 1} := by
  classical
  refine coversByWeight_iff.2
    ⟨fun B ⟨hBC, _⟩ ↦ ⟨hBC, Finset.card_pos.mp (by omega)⟩, fun x ↦ ?_⟩
  obtain ⟨i₀, hi₀C, hi₀min⟩ := Finset.exists_min_image C (fun i ↦ |x i|)
    (Finset.card_pos.mp (by omega))
  refine ⟨C.erase i₀, ⟨Finset.erase_subset i₀ C, Finset.card_erase_of_mem hi₀C⟩, ?_⟩
  have hCpos : (0 : ℝ) < (C.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmin : (C.card : ℝ) * |x i₀| ≤ ∑ i ∈ C, |x i| := by
    calc (C.card : ℝ) * |x i₀| = ∑ _ ∈ C, |x i₀| := by simp [nsmul_eq_mul]
      _ ≤ ∑ i ∈ C, |x i| := Finset.sum_le_sum fun i hi ↦ hi₀min i hi
  have hi₀ : |x i₀| ≤ (1 / (C.card : ℝ)) * ∑ i ∈ C, |x i| := by
    rw [one_div, inv_mul_eq_div]; exact (le_div_iff₀ hCpos).mpr (by linarith)
  have herase : (∑ i ∈ C.erase i₀, |x i|) + |x i₀| = ∑ i ∈ C, |x i| :=
    Finset.sum_erase_add C (fun i ↦ |x i|) hi₀C
  linarith

/-- The supremum `u(C, ℰ)` of weight-covering fractions `α ∈ [0, 1]` of `C : Finset V` by `ℰ`. -/
noncomputable def weightCoverSup (C : Finset V) (ℰ : Set (Finset V)) : ℝ :=
  sSup {α : ℝ | 0 ≤ α ∧ α ≤ 1 ∧ CoversByWeight α C ℰ}

theorem weightCoverSup_def (C : Finset V) (ℰ : Set (Finset V)) :
    weightCoverSup C ℰ = sSup {α : ℝ | 0 ≤ α ∧ α ≤ 1 ∧ CoversByWeight α C ℰ} := by rfl

/-- `weightCoverSup C ℰ` is nonnegative. -/
theorem weightCoverSup_nonneg (C : Finset V) (ℰ : Set (Finset V)) : 0 ≤ weightCoverSup C ℰ :=
  Real.sSup_nonneg fun _ h ↦ h.1

/-- `weightCoverSup C ℰ` is at most `1`. -/
theorem weightCoverSup_le_one (C : Finset V) (ℰ : Set (Finset V)) : weightCoverSup C ℰ ≤ 1 :=
  Real.sSup_le (fun _ h ↦ h.2.1) zero_le_one

/-- Lower bound for `weightCoverSup C ℰ` from any valid `α ∈ [0, 1]` with `CoversByWeight α C ℰ`. -/
theorem le_weightCoverSup {α : ℝ} {C : Finset V} {ℰ : Set (Finset V)}
    (h0 : 0 ≤ α) (h1 : α ≤ 1) (hcov : CoversByWeight α C ℰ) : α ≤ weightCoverSup C ℰ :=
  le_csSup ⟨1, fun _ h ↦ h.2.1⟩ ⟨h0, h1, hcov⟩

/-- Upper bound criterion for `weightCoverSup C ℰ`. -/
theorem weightCoverSup_le_of_forall {β : ℝ} {C : Finset V} {ℰ : Set (Finset V)} (hβ : 0 ≤ β)
    (h : ∀ α : ℝ, 0 ≤ α → α ≤ 1 → CoversByWeight α C ℰ → α ≤ β) : weightCoverSup C ℰ ≤ β :=
  Real.sSup_le (fun α hα ↦ h α hα.1 hα.2.1 hα.2.2) hβ

/-- Any nonempty family `ℰ` of nonempty subsets of a finite set `C` attains its supremum
weight-covering threshold `weightCoverSup C ℰ`. -/
theorem coversByWeight_weightCoverSup {C : Finset V} {ℰ : Set (Finset V)}
    (hsub : ∀ E ∈ ℰ, E ⊆ C ∧ E.Nonempty) (hne : ℰ.Nonempty) :
    CoversByWeight (weightCoverSup C ℰ) C ℰ := by
  classical
  let S : Set ℝ := {α : ℝ | 0 ≤ α ∧ α ≤ 1 ∧ CoversByWeight α C ℰ}
  have hSne : S.Nonempty := ⟨0, le_rfl, zero_le_one, coversByWeight_zero_of_nonempty hsub hne⟩
  have hℰ_fin : ℰ.Finite := (Finset.finite_toSet C.powerset).subset fun E hE ↦
    Finset.mem_coe.mpr (Finset.mem_powerset.mpr (hsub E hE).1)
  refine coversByWeight_iff.2 ⟨hsub, fun x ↦ ?_⟩
  rcases (weightCoverSup_nonneg C ℰ).eq_or_lt with h0 | hpos
  · rw [← h0]; exact (coversByWeight_iff.1 (coversByWeight_zero_of_nonempty hsub hne)).2 x
  · by_contra! hlt
    let M : ℝ := ∑ i ∈ C, |x i|
    obtain ⟨E₀, hE₀_mem, hE₀_max⟩ := Finset.exists_max_image hℰ_fin.toFinset
      (fun E ↦ ∑ i ∈ E, |x i|) ((Set.Finite.toFinset_nonempty hℰ_fin).mpr hne)
    have hE₀_lt : ∑ i ∈ E₀, |x i| < weightCoverSup C ℰ * M :=
      hlt E₀ ((Set.Finite.mem_toFinset hℰ_fin).mp hE₀_mem)
    have hM_pos : 0 < M := by
      have hmul_pos : 0 < weightCoverSup C ℰ * M :=
        (Finset.sum_nonneg fun i _ ↦ abs_nonneg (x i)).trans_lt hE₀_lt
      rcases (Finset.sum_nonneg fun i _ ↦ abs_nonneg (x i) : 0 ≤ M).eq_or_lt with hM0 | hMpos
      · have hM0' : M = 0 := hM0.symm
        rw [hM0', mul_zero] at hmul_pos
        exact absurd hmul_pos (lt_irrefl 0)
      · exact hMpos
    have hdiv : (∑ i ∈ E₀, |x i|) / M < weightCoverSup C ℰ :=
      (div_lt_iff₀ hM_pos).mpr (by simpa [mul_comm] using hE₀_lt)
    obtain ⟨α, hαS, hαgt⟩ := exists_lt_of_lt_csSup hSne hdiv
    obtain ⟨E, hE, hE_ge⟩ := (coversByWeight_iff.1 hαS.2.2).2 x
    exact (not_lt_of_ge hE_ge) ((hE₀_max E ((Set.Finite.mem_toFinset hℰ_fin).mpr hE)).trans_lt
      ((div_lt_iff₀ hM_pos).mp hαgt))

end CoveringByWeight

end Papers.arxiv_2610_09810
