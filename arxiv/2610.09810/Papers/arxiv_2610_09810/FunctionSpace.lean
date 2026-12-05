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

public import Papers.arxiv_2610_09810.RepresentationSpace

/-!
# Continuous-Function Representation and Oscillation Criteria for `EXH(ℱ)`

This module formalizes the bounded-continuous-function representation `Φ : EXH(ℱ) → BC(K_ℱ)` and
the open-cover and open-partition oscillation relative-compactness criteria of Section 3 of
Jacek Gulgowski and Paweł Sawicki, *Compactness in Combinatorial Banach Spaces and Beyond*
(`arXiv:2610.09810v1`, `combinatorial_paper.tex`).

## Main declarations

* **Continuous-function representation of `CombExh ℱ` (§3, Lem. 3 & Rem. 5)**: `reprEval`,
  `finset_sum_abs_le_combNorm`, `abs_reprEval_le_combNorm`,
  `combNorm_le_of_forall_abs_reprEval_le`, `continuous_reprEval_combExh`, `combExhToBCF`,
  `combExhRangeLIE`, `pairWithZeroAndZeroCover`, `constOne`, and
  `not_continuous_reprEval_pairWithZeroAndZeroCover_constOne`.
* **Oscillation criteria & boundedness/compactness counterexamples (§3, Thm. 6, Rems. 6–7)**:
  `isCompact_closure_combExh_iff_open_cover`, `isCompact_closure_combExh_iff_open_partition`,
  `isBounded_reprEval_of_isBounded_combExh`, `forall_isBounded_reprEval_iff_coord_bounded`,
  `combExhSingle`, `exists_unbounded_combExh_forall_reprEval_isBounded`,
  `exists_disjoint_open_partition_reprSpace_strictSingleton_no_uniform_depth`, and
  `uniform_tail_of_open_cover_of_isCompact_reprSpace`.

## Source correspondence

* `combinatorial_paper.tex` (`arXiv:2610.09810v1`), Section 3
  (lines 328–448): Lemma 3 (`exh:fun:representation`), Remark 5 (`rem:not:continuous`),
  Theorem 6 (`compact:bc`), Remark 6, and Remark 7 (`rem:uniform:limit`).

## Formalization Notes

* Remark 6 (line 423): pointwise boundedness of `{Φ(a)(η) | a ∈ A}` at every `η ∈ reprSpace ℱ` is
  equivalent to coordinatewise boundedness rather than norm boundedness in `CombExh ℱ`
  (`forall_isBounded_reprEval_iff_coord_bounded`,
  `exists_unbounded_combExh_forall_reprEval_isBounded`).
* Remark 7 (`rem:uniform:limit`, lines 427–445): on non-compact `reprSpace ℱ`, a finite open
  partition need not admit a uniform cylinder depth `n_0`
  (`exists_disjoint_open_partition_reprSpace_strictSingleton_no_uniform_depth`); the uniform tail
  deduction holds when `IsCompact (reprSpace ℱ)`
  (`uniform_tail_of_open_cover_of_isCompact_reprSpace`).
-/

public section

open Filter Topology Set Bornology Function
open scoped ENNReal NNReal ZeroAtInfty BoundedContinuousFunction Uniformity SetRel

namespace Papers.arxiv_2610_09810

/-! ### Continuous-function representation and oscillation criteria for `CombExh ℱ` -/

section ExhRepresentation

/-- Pairing evaluation `Φ(a)(ξ) = ∑_{n ∈ supp(ξ)} a_n ξ_n` of a sequence `a : ℕ → ℝ` at
`ξ : reprSpace ℱ`. -/
noncomputable def reprEval (ℱ : CoveringFamily) (a : ℕ → ℝ) (ξ : reprSpace ℱ) : ℝ :=
  ∑ n ∈ (ℱ.finite_of_mem ξ.2.2).toFinset, a n * ξ.1 n

theorem reprEval_def (ℱ : CoveringFamily) (a : ℕ → ℝ) (ξ : reprSpace ℱ) :
    reprEval ℱ a ξ = ∑ n ∈ (ℱ.finite_of_mem ξ.2.2).toFinset, a n * ξ.1 n := by rfl

@[simp] theorem reprEval_zero (ℱ : CoveringFamily) (ξ : reprSpace ℱ) :
    reprEval ℱ 0 ξ = 0 := by simp [reprEval]

/-- Additivity of `reprEval ℱ` in the sequence argument. -/
theorem reprEval_add (ℱ : CoveringFamily) (a b : ℕ → ℝ) (ξ : reprSpace ℱ) :
    reprEval ℱ (a + b) ξ = reprEval ℱ a ξ + reprEval ℱ b ξ := by
  simp only [reprEval, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Subtractivity of `reprEval ℱ` in the sequence argument. -/
theorem reprEval_sub (ℱ : CoveringFamily) (a b : ℕ → ℝ) (ξ : reprSpace ℱ) :
    reprEval ℱ (a - b) ξ = reprEval ℱ a ξ - reprEval ℱ b ξ := by
  simp only [reprEval, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- Scalar homogeneity of `reprEval ℱ` in the sequence argument. -/
theorem reprEval_smul (ℱ : CoveringFamily) (c : ℝ) (a : ℕ → ℝ) (ξ : reprSpace ℱ) :
    reprEval ℱ (c • a) ξ = c * reprEval ℱ a ξ := by
  simp only [reprEval, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Whenever `s` contains `Function.support ξ.1`, `reprEval ℱ a ξ` equals `∑ n ∈ s, a n * ξ.1 n`. -/
theorem reprEval_eq_sum_of_support_subset {ℱ : CoveringFamily} (a : ℕ → ℝ) (ξ : reprSpace ℱ)
    {s : Finset ℕ} (hs : Function.support ξ.1 ⊆ (s : Set ℕ)) :
    reprEval ℱ a ξ = ∑ n ∈ s, a n * ξ.1 n := by
  rw [reprEval_def]
  refine Finset.sum_subset
    (fun n hn ↦ Finset.mem_coe.1 (hs ((ℱ.finite_of_mem ξ.2.2).mem_toFinset.1 hn)))
    fun n _ hn ↦ ?_
  have hz : ξ.1 n = 0 := by by_contra hne; exact hn ((ℱ.finite_of_mem ξ.2.2).mem_toFinset.2 hne)
  rw [hz, mul_zero]

/-- Evaluating `reprEval ℱ a` at `charSeq F` yields `∑ n ∈ F, a n`. -/
theorem reprEval_charSeq {ℱ : CoveringFamily} (a : ℕ → ℝ) {F : Set ℕ} (hF : F ∈ ℱ) :
    reprEval ℱ a ⟨charSeq F, charSeq_mem_reprSpace hF⟩ =
      ∑ n ∈ (ℱ.finite_of_mem hF).toFinset, a n := by
  rw [reprEval_def, show (ℱ.finite_of_mem (charSeq_mem_reprSpace hF).2).toFinset =
      (ℱ.finite_of_mem hF).toFinset from by ext n; simp [support_charSeq]]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  change a n * charSeq F n = a n
  rw [charSeq_apply_mem ((ℱ.finite_of_mem hF).mem_toFinset.1 hn), mul_one]

private theorem ofReal_sum_abs_eq {s : Finset ℕ} (a : ℕ → ℝ) :
    ENNReal.ofReal (∑ n ∈ s, |a n|) = ∑ n ∈ s, ‖a n‖ₑ := by
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [← Real.norm_eq_abs, ofReal_norm]

/-- Finite-set coordinate `ℓ¹` sum bound `∑ n ∈ F, |a n| ≤ combNorm ℱ a` for `F ∈ ℱ`. -/
theorem finset_sum_abs_le_combNorm {ℱ : CoveringFamily} {a : ℕ → ℝ} (ha : MemCombFin ℱ a)
    {F : Set ℕ} (hF : F ∈ ℱ) : ∑ n ∈ (ℱ.finite_of_mem hF).toFinset, |a n| ≤ combNorm ℱ a := by
  rw [combNorm_def, ← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal ((memCombFin_def ℱ a).1 ha).ne, ofReal_sum_abs_eq]
  exact sum_le_combExtNorm ℱ hF a

/-- Pointwise bound `|reprEval ℱ a ξ| ≤ combNorm ℱ a` for any `a` with `MemCombFin ℱ a`. -/
theorem abs_reprEval_le_combNorm {ℱ : CoveringFamily} {a : ℕ → ℝ} (ha : MemCombFin ℱ a)
    (ξ : reprSpace ℱ) : |reprEval ℱ a ξ| ≤ combNorm ℱ a := by
  rw [reprEval_def]
  exact ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦ by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _)
      (abs_apply_le_one_of_mem_reprSpace ξ.2 n))).trans (finset_sum_abs_le_combNorm ha ξ.2.2)

private noncomputable def maskedSignSeq (f : ℕ → ℝ) (F : Set ℕ) (k : ℕ) : ℝ :=
  by classical exact if k ∈ F then f k else 0

private theorem maskedSignSeq_apply (f : ℕ → ℝ) (F : Set ℕ) (k : ℕ) :
    maskedSignSeq f F k = @ite ℝ (k ∈ F) (Classical.propDecidable _) (f k) 0 := rfl

private theorem maskedSignSeq_mem_reprSpace {ℱ : CoveringFamily} (f : ℕ → ℝ) {F : Set ℕ}
    (hF : F ∈ ℱ) (hf : ∀ k, f k = 1 ∨ f k = -1) : maskedSignSeq f F ∈ reprSpace ℱ := by
  classical
  refine mem_reprSpace_iff.2 ⟨mem_tildeK_iff.2 fun k ↦ ?_, ?_⟩
  · rw [maskedSignSeq_apply]; split_ifs
    · rcases hf k with h | h <;> rw [h] <;>
        [exact one_mem_dyadicGrid k; exact neg_one_mem_dyadicGrid k]
    · exact zero_mem_dyadicGrid k
  · have hsupp : Function.support (maskedSignSeq f F) = F := by
      ext k; rw [Function.mem_support, maskedSignSeq_apply]; by_cases hk : k ∈ F
      · simp only [hk, ↓reduceIte, iff_true]; rcases hf k with h | h <;> rw [h] <;> norm_num
      · simp [hk]
    rwa [hsupp]

private theorem maskedSignSeq_support_subset {ℱ : CoveringFamily} (f : ℕ → ℝ) {F : Set ℕ}
    (hF : F ∈ ℱ) :
    Function.support (maskedSignSeq f F) ⊆ ((ℱ.finite_of_mem hF).toFinset : Set ℕ) := by
  classical
  intro k hk; rw [Set.Finite.coe_toFinset]; by_contra hkF
  apply hk; simp [maskedSignSeq_apply, hkF]

/-- Norm upper bound `combNorm ℱ a ≤ C` from uniform `|reprEval ℱ a ξ| ≤ C` on `reprSpace ℱ`. -/
theorem combNorm_le_of_forall_abs_reprEval_le {ℱ : CoveringFamily} {a : ℕ → ℝ}
    (ha : MemCombFin ℱ a) {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ ξ : reprSpace ℱ, |reprEval ℱ a ξ| ≤ C) : combNorm ℱ a ≤ C := by
  rw [combNorm_def, ← ENNReal.ofReal_le_ofReal_iff hC,
    ENNReal.ofReal_toReal ((memCombFin_def ℱ a).1 ha).ne]
  refine combExtNorm_le_iff.2 fun F ↦ ?_; classical
  let f : ℕ → ℝ := fun k ↦ if 0 ≤ a k then 1 else -1
  let η : reprSpace ℱ := ⟨maskedSignSeq f F.1, maskedSignSeq_mem_reprSpace f F.2 fun k ↦ by
    dsimp [f]; split_ifs <;> simp⟩
  have hsum : reprEval ℱ a η = ∑ n ∈ (ℱ.finite_of_mem F.2).toFinset, |a n| := by
    rw [reprEval_eq_sum_of_support_subset a η (maskedSignSeq_support_subset f F.2)]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    change a n * maskedSignSeq f F.1 n = |a n|
    rw [maskedSignSeq_apply, ite_eq_left ((ℱ.finite_of_mem F.2).mem_toFinset.1 hn)]
    dsimp [f]; split_ifs with ha0
    · rw [mul_one, abs_of_nonneg ha0]
    · rw [mul_neg_one, abs_of_neg (not_le.1 ha0)]
  have hval := hle η
  rw [hsum, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at hval
  exact (ofReal_sum_abs_eq a).symm ▸ ENNReal.ofReal_le_ofReal hval

private theorem reprEval_indicator_Iic (ℱ : CoveringFamily) (N : ℕ) (a : ℕ → ℝ)
    (ξ : reprSpace ℱ) :
    reprEval ℱ ((Set.Iic N).indicator a) ξ = ∑ n ∈ Finset.range (N + 1), a n * ξ.1 n := by
  rw [reprEval_def]
  let S : Finset ℕ := (ℱ.finite_of_mem ξ.2.2).toFinset
  have h1 : ∑ n ∈ S, (Set.Iic N).indicator a n * ξ.1 n =
      ∑ n ∈ S.filter (· ≤ N), a n * ξ.1 n := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun n _ ↦ ?_; classical
    by_cases hn : n ≤ N <;> simp [hn]
  rw [h1]
  refine Finset.sum_subset
    (fun n hn ↦ Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_filter.1 hn).2))
    fun n hr hn ↦ ?_
  have hz : ξ.1 n = 0 := by
    by_contra hne; exact hn (Finset.mem_filter.2
      ⟨(ℱ.finite_of_mem ξ.2.2).mem_toFinset.2 hne, Nat.le_of_lt_succ (Finset.mem_range.1 hr)⟩)
  rw [hz, mul_zero]

private theorem continuous_finset_sum_apply {α : Type*} [TopologicalSpace α]
    (s : Finset ℕ) (f : ℕ → α → ℝ) (hf : ∀ n ∈ s, Continuous (f n)) :
    Continuous fun x : α ↦ ∑ n ∈ s, f n x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert n s hn ih =>
    simp_rw [Finset.sum_insert hn]
    exact (hf n (Finset.mem_insert_self n s)).add (ih fun m hm ↦ hf m (Finset.mem_insert_of_mem hm))

/-- For every `a : CombExh ℱ`, the pairing function `reprEval ℱ a` is continuous on `reprSpace ℱ`
with the product topology. -/
theorem continuous_reprEval_combExh (ℱ : CoveringFamily) (a : CombExh ℱ) :
    Continuous (reprEval ℱ a) := by
  have hcont_N (N : ℕ) : Continuous (reprEval ℱ ((Set.Iic N).indicator a)) := by
    rw [show reprEval ℱ ((Set.Iic N).indicator a) =
        fun ξ : reprSpace ℱ ↦ ∑ n ∈ Finset.range (N + 1), a n * ξ.1 n from
      funext (reprEval_indicator_Iic ℱ N a)]
    exact continuous_finset_sum_apply (Finset.range (N + 1)) (fun n (ξ : reprSpace ℱ) ↦ a n * ξ.1 n)
      fun n _ ↦ continuous_const.mul ((continuous_apply n).comp continuous_subtype_val)
  have hunif : TendstoUniformly (fun N : ℕ ↦ reprEval ℱ ((Set.Iic N).indicator a))
      (reprEval ℱ a) atTop := by
    rw [Metric.tendstoUniformly_iff]; intro ε hε
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1
      ((memCombExh_iff_tendsto_combNorm ℱ a).1 a.memCombExh').2 ε hε
    refine Filter.eventually_atTop.2 ⟨M, fun N hN ξ ↦ ?_⟩
    have hN' := hM N hN
    rw [dist_zero_right, Real.norm_of_nonneg (combNorm_def _ _ ▸ ENNReal.toReal_nonneg)] at hN'
    have hsplit : (a : ℕ → ℝ) - (Set.Iic N).indicator a = (Set.Ici (N + 1)).indicator a := by
      ext k; classical
      by_cases hk : k ≤ N <;> simp [hk, show N + 1 ≤ k ↔ ¬ k ≤ N by omega]
    have hmem_tail : MemCombFin ℱ ((Set.Ici (N + 1)).indicator a) :=
      (memCombFin_def _ _).2 <| (combExtNorm_indicator_le ℱ _ a).trans_lt
        ((memCombFin_def _ _).1 a.memCombExh'.memCombFin)
    rw [Real.dist_eq, ← reprEval_sub, hsplit]
    exact (abs_reprEval_le_combNorm hmem_tail ξ).trans_lt hN'
  exact hunif.continuous (Eventually.of_forall hcont_N).frequently

/-- Isometric linear embedding `Φ : CombExh ℱ →ₗᵢ[ℝ] (reprSpace ℱ →ᵇ ℝ)` representing elements of
`EXH(ℱ)` as bounded continuous functions on `reprSpace ℱ`. -/
noncomputable def combExhToBCF (ℱ : CoveringFamily) :
    CombExh ℱ →ₗᵢ[ℝ] (reprSpace ℱ →ᵇ ℝ) where
  toFun a := BoundedContinuousFunction.ofNormedAddCommGroup (reprEval ℱ a)
    (continuous_reprEval_combExh ℱ a) ‖a‖ fun ξ ↦
      (Real.norm_eq_abs _).symm ▸ (CombExh.norm_def a).symm ▸
        abs_reprEval_le_combNorm a.memCombExh'.memCombFin ξ
  map_add' a b := by ext ξ; exact reprEval_add ℱ a b ξ
  map_smul' c a := by ext ξ; exact reprEval_smul ℱ c a ξ
  norm_map' a := by
    let f : reprSpace ℱ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (reprEval ℱ a)
      (continuous_reprEval_combExh ℱ a) ‖a‖ fun ξ ↦
        (Real.norm_eq_abs _).symm ▸ (CombExh.norm_def a).symm ▸
          abs_reprEval_le_combNorm a.memCombExh'.memCombFin ξ
    refine le_antisymm ((BoundedContinuousFunction.norm_le (norm_nonneg a)).2 fun ξ ↦
      (Real.norm_eq_abs _).symm ▸ (CombExh.norm_def a).symm ▸
        abs_reprEval_le_combNorm a.memCombExh'.memCombFin ξ) ?_
    rw [CombExh.norm_def]
    exact combNorm_le_of_forall_abs_reprEval_le a.memCombExh'.memCombFin (norm_nonneg f) fun ξ ↦
      BoundedContinuousFunction.norm_coe_le_norm f ξ

@[simp] theorem combExhToBCF_apply (ℱ : CoveringFamily) (a : CombExh ℱ) (ξ : reprSpace ℱ) :
    combExhToBCF ℱ a ξ = reprEval ℱ a ξ := by rfl

/-- Linear isometric equivalence between `CombExh ℱ` and its image subspace in
`reprSpace ℱ →ᵇ ℝ`. -/
noncomputable def combExhRangeLIE (ℱ : CoveringFamily) :
    CombExh ℱ ≃ₗᵢ[ℝ] LinearMap.range (combExhToBCF ℱ).toLinearMap :=
  (combExhToBCF ℱ).equivRange

@[simp] theorem combExhRangeLIE_apply_coe (ℱ : CoveringFamily) (a : CombExh ℱ) :
    (combExhRangeLIE ℱ a : reprSpace ℱ →ᵇ ℝ) = combExhToBCF ℱ a := by rfl

/-- Covering family `{{0}} ∪ {{0, n + 1} | n ∈ ℕ}` of nonempty sets of cardinality at most `2`,
witnessing discontinuity of `reprEval` on `CombFin`. -/
@[expose] def pairWithZeroAndZeroCover : CoveringFamily where
  carrier := {F : Set ℕ | F = ({0} : Set ℕ) ∨ ∃ n : ℕ, F = ({0, n + 1} : Set ℕ)}
  finite_mem' := by rintro _ (rfl | ⟨n, rfl⟩) <;> simp
  sUnion_eq_univ' := Set.eq_univ_of_forall fun k ↦ by
    rcases k with _ | n
    · exact ⟨{0}, Or.inl rfl, Set.mem_singleton 0⟩
    · exact ⟨{0, n + 1}, Or.inr ⟨n, rfl⟩, Set.mem_insert_of_mem 0 (Set.mem_singleton (n + 1))⟩

@[simp] theorem mem_pairWithZeroAndZeroCover_iff {F : Set ℕ} :
    F ∈ pairWithZeroAndZeroCover ↔
      F = ({0} : Set ℕ) ∨ ∃ n : ℕ, F = ({0, n + 1} : Set ℕ) := Iff.rfl

/-- Every member of `pairWithZeroAndZeroCover` is nonempty and has cardinality at most `2`. -/
theorem nonempty_and_ncard_le_two_of_mem_pairWithZeroAndZeroCover {F : Set ℕ}
    (hF : F ∈ pairWithZeroAndZeroCover) : F.Nonempty ∧ F.ncard ≤ 2 := by
  rcases mem_pairWithZeroAndZeroCover_iff.1 hF with rfl | ⟨n, rfl⟩
  · exact ⟨⟨0, Set.mem_singleton 0⟩, by simp⟩
  · exact ⟨⟨0, Set.mem_insert 0 _⟩, (Set.ncard_pair (by omega)).le⟩

/-- The constant sequence `fun _ ↦ 1` as an element of `CombFin pairWithZeroAndZeroCover`. -/
noncomputable def constOne : CombFin pairWithZeroAndZeroCover where
  toFun _ := 1
  memCombFin' := by
    rw [memCombFin_def]
    refine (combExtNorm_le_iff.2 fun F ↦ ?_).trans_lt (by norm_num : (2 : ℝ≥0∞) < ⊤)
    rcases mem_pairWithZeroAndZeroCover_iff.1 F.2 with h0 | ⟨n, hn⟩
    · rw [show (pairWithZeroAndZeroCover.finite_of_mem F.2).toFinset = {0} from by ext k; simp [h0],
        Finset.sum_singleton]; norm_num
    · rw [show (pairWithZeroAndZeroCover.finite_of_mem F.2).toFinset = {0, n + 1} from by
        ext k; simp [hn], Finset.sum_pair (by omega)]; norm_num

@[simp] theorem constOne_apply (n : ℕ) : constOne n = 1 := by rfl

/-- For `constOne ∈ CombFin pairWithZeroAndZeroCover`, the evaluation functional
`reprEval pairWithZeroAndZeroCover constOne` is not continuous on
`reprSpace pairWithZeroAndZeroCover` with the product topology. -/
theorem not_continuous_reprEval_pairWithZeroAndZeroCover_constOne :
    ¬ Continuous (reprEval pairWithZeroAndZeroCover constOne) := by
  intro hcont
  let Fseq (n : ℕ) : Set ℕ := {0, n + 1}
  have hFseq (n : ℕ) : Fseq n ∈ pairWithZeroAndZeroCover :=
    mem_pairWithZeroAndZeroCover_iff.2 (Or.inr ⟨n, rfl⟩)
  have hF0 : ({0} : Set ℕ) ∈ pairWithZeroAndZeroCover :=
    mem_pairWithZeroAndZeroCover_iff.2 (Or.inl rfl)
  let ξSeq : ℕ → reprSpace pairWithZeroAndZeroCover :=
    fun n ↦ ⟨charSeq (Fseq n), charSeq_mem_reprSpace (hFseq n)⟩
  let ξLim : reprSpace pairWithZeroAndZeroCover := ⟨charSeq {0}, charSeq_mem_reprSpace hF0⟩
  have htend : Tendsto ξSeq atTop (𝓝 ξLim) := tendsto_subtype_rng.2 <|
    tendsto_pi_nhds.2 fun k ↦ tendsto_const_nhds.congr' <| by
      filter_upwards [eventually_gt_atTop k] with n hn
      rcases eq_or_ne k 0 with rfl | hk0
      · simp [ξSeq, ξLim, Fseq]
      · change charSeq {0} k = charSeq (Fseq n) k
        rw [charSeq_apply_notMem (Set.mem_singleton_iff.not.2 hk0),
          charSeq_apply_notMem (by dsimp [Fseq]; simp [hk0]; omega)]
  have hval_n (n : ℕ) : reprEval pairWithZeroAndZeroCover constOne (ξSeq n) = 2 := by
    change reprEval pairWithZeroAndZeroCover constOne ⟨charSeq (Fseq n), _⟩ = 2
    rw [reprEval_charSeq constOne (hFseq n),
      show (pairWithZeroAndZeroCover.finite_of_mem (hFseq n)).toFinset = {0, n + 1} from by
        ext k; simp [Fseq], Finset.sum_pair (by omega), constOne_apply]; norm_num
  have hval_lim : reprEval pairWithZeroAndZeroCover constOne ξLim = 1 := by
    change reprEval pairWithZeroAndZeroCover constOne ⟨charSeq {0}, _⟩ = 1
    rw [reprEval_charSeq constOne hF0,
      show (pairWithZeroAndZeroCover.finite_of_mem hF0).toFinset = {0} from by ext k; simp,
      Finset.sum_singleton, constOne_apply]
  have h21 : (2 : ℝ) = 1 := tendsto_nhds_unique
    (tendsto_const_nhds.congr fun n ↦ (hval_n n).symm)
    (hval_lim ▸ (hcont.tendsto ξLim).comp htend)
  norm_num at h21

private theorem isCompact_closure_iff_of_isometry {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [CompleteSpace E] (f : E → F) (hf : Isometry f) (A : Set E) :
    IsCompact (closure A) ↔ IsCompact (closure (f '' A)) := by
  have hemb := hf.isClosedEmbedding
  rw [hemb.closure_image_eq]; exact hemb.isCompact_iff

private theorem bdd_and_open_osc_image_iff {E F K : Type*} [TopologicalSpace K] (f : E → F)
    (evalF : F → K → ℝ) (evalE : E → K → ℝ) (heval : ∀ a ξ, evalF (f a) ξ = evalE a ξ)
    (A : Set E) :
    ((∀ η : K, Bornology.IsBounded ((fun g : F ↦ evalF g η) '' (f '' A))) ∧
        ∀ ε > 0, ∃ (N : ℕ) (U : Fin N → Set K), (∀ i, IsOpen (U i)) ∧
          (⋃ i, U i) = Set.univ ∧
          ∀ i : Fin N, ∀ ξ ∈ U i, ∀ η ∈ U i, ∀ g ∈ f '' A, |evalF g ξ - evalF g η| < ε) ↔
      (∀ η : K, Bornology.IsBounded ((fun a : E ↦ evalE a η) '' A)) ∧
        ∀ ε > 0, ∃ (N : ℕ) (U : Fin N → Set K), (∀ i, IsOpen (U i)) ∧
          (⋃ i, U i) = Set.univ ∧
          ∀ i : Fin N, ∀ ξ ∈ U i, ∀ η ∈ U i, ∀ a ∈ A, |evalE a ξ - evalE a η| < ε := by
  refine and_congr (forall_congr' fun η ↦ ?_)
    (forall₂_congr fun ε _ ↦ exists_congr fun N ↦ exists_congr fun U ↦
      and_congr_right fun _ ↦ and_congr_right fun _ ↦
        forall_congr' fun i ↦ forall₂_congr fun ξ _ ↦ forall₂_congr fun η _ ↦ ?_)
  · have himg : (fun g : F ↦ evalF g η) '' (f '' A) = (fun a : E ↦ evalE a η) '' A := by
      ext y; simp only [Set.mem_image]
      exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hy⟩ ↦ ⟨a, ha, (heval a η).symm.trans hy⟩,
        fun ⟨a, ha, hy⟩ ↦ ⟨f a, ⟨a, ha, rfl⟩, (heval a η).trans hy⟩⟩
    rw [himg]
  · refine ⟨fun h a ha ↦ ?_, fun h g ⟨a, ha, hfa⟩ ↦ ?_⟩
    · simpa only [heval] using h (f a) ⟨a, ha, rfl⟩
    · subst hfa; simpa only [heval] using h a ha

/-- Open-cover oscillation criterion for relative compactness in `CombExh ℱ` via the isometric
embedding `combExhToBCF ℱ : CombExh ℱ →ₗᵢ[ℝ] (reprSpace ℱ →ᵇ ℝ)`. -/
theorem isCompact_closure_combExh_iff_open_cover {ℱ : CoveringFamily} {A : Set (CombExh ℱ)} :
    IsCompact (closure A) ↔
      (∀ η : reprSpace ℱ, Bornology.IsBounded ((fun a : CombExh ℱ ↦ reprEval ℱ a η) '' A)) ∧
        ∀ ε > 0, ∃ (N : ℕ) (U : Fin N → Set (reprSpace ℱ)), (∀ i, IsOpen (U i)) ∧
          (⋃ i, U i) = Set.univ ∧
          ∀ i : Fin N, ∀ ξ ∈ U i, ∀ η ∈ U i, ∀ a ∈ A, |reprEval ℱ a ξ - reprEval ℱ a η| < ε := by
  rw [isCompact_closure_iff_of_isometry (combExhToBCF ℱ) (combExhToBCF ℱ).isometry A,
    BoundedContinuousFunction.isCompact_closure_iff_open_cover_osc]
  exact bdd_and_open_osc_image_iff (combExhToBCF ℱ) (fun f ξ ↦ f ξ) (fun a ξ ↦ reprEval ℱ a ξ)
    (fun a ξ ↦ combExhToBCF_apply ℱ a ξ) A

private theorem exists_uniform_tail_of_totallyBounded_combExh {ℱ : CoveringFamily}
    {A : Set (CombExh ℱ)} (htb : TotallyBounded A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℕ, ∀ a ∈ A, ‖combExhTail ℱ M a‖ < δ := by
  classical
  obtain ⟨S, hS_fin, hS_cov⟩ := Metric.totallyBounded_iff.1 htb (δ / 2) (half_pos hδ)
  have hS_tail (s : S) : ∃ m : ℕ, ‖combExhTail ℱ m s.1‖ < δ / 2 := by
    obtain ⟨m, hm⟩ := Metric.tendsto_atTop.1
      ((memCombExh_iff_tendsto_combNorm ℱ s.1).1 s.1.memCombExh').2 (δ / 2) (half_pos hδ)
    refine ⟨m, ?_⟩
    have hm' := hm m le_rfl
    rw [dist_zero_right, Real.norm_of_nonneg (combNorm_def _ _ ▸ ENNReal.toReal_nonneg)] at hm'
    rwa [CombExh.norm_def, show ⇑(combExhTail ℱ m s.1) = (Set.Ici (m + 1)).indicator s.1 from
      funext (combExhTail_apply ℱ m s.1)]
  choose m hm using hS_tail; have hS_ft : Fintype S := hS_fin.fintype
  let M : ℕ := (Finset.univ : Finset S).sup m; refine ⟨M, fun a ha ↦ ?_⟩
  obtain ⟨s, hsS, has⟩ := Set.mem_iUnion₂.1 (hS_cov ha); rw [Metric.mem_ball, dist_eq_norm] at has
  have hm_le : m ⟨s, hsS⟩ ≤ M := Finset.le_sup (Finset.mem_univ (⟨s, hsS⟩ : S))
  have hs_tail : ‖combExhTail ℱ M s‖ ≤ ‖combExhTail ℱ (m ⟨s, hsS⟩) s‖ := by
    rw [CombExh.norm_def, CombExh.norm_def, combNorm_def, combNorm_def,
      show ⇑(combExhTail ℱ M s) = (Set.Ici (M + 1)).indicator s from
        funext (combExhTail_apply ℱ M s),
      show ⇑(combExhTail ℱ (m ⟨s, hsS⟩) s) = (Set.Ici (m ⟨s, hsS⟩ + 1)).indicator s from
        funext (combExhTail_apply ℱ (m ⟨s, hsS⟩) s)]
    refine ENNReal.toReal_mono ((combExtNorm_indicator_le ℱ _ s).trans_lt
      ((memCombFin_def ℱ s).1 s.memCombExh'.memCombFin)).ne (combExtNorm_mono_enorm ℱ fun k ↦ ?_)
    by_cases hkM : M + 1 ≤ k
    · rw [Set.indicator_of_mem hkM, Set.indicator_of_mem (show m ⟨s, hsS⟩ + 1 ≤ k by omega)]
    · rw [Set.indicator_of_notMem hkM, eNorm_zero]; exact zero_le
  have hdiff_tail : ‖combExhTail ℱ M (a - s)‖ ≤ ‖a - s‖ := by
    rw [CombExh.norm_def, CombExh.norm_def, combNorm_def, combNorm_def,
      show ⇑(combExhTail ℱ M (a - s)) = (Set.Ici (M + 1)).indicator (a - s) from
        funext (combExhTail_apply ℱ M (a - s))]
    exact ENNReal.toReal_mono ((memCombFin_def ℱ _).1 (a - s).memCombExh'.memCombFin).ne
      (combExtNorm_indicator_le ℱ _ _)
  have htri : ‖combExhTail ℱ M a‖ ≤ ‖combExhTail ℱ M (a - s)‖ + ‖combExhTail ℱ M s‖ :=
    (show combExhTail ℱ M a = combExhTail ℱ M (a - s) + combExhTail ℱ M s by
      rw [← map_add, sub_add_cancel]) ▸ norm_add_le _ _
  linarith [hm ⟨s, hsS⟩]

/-- Finite-open-partition oscillation criterion for relative compactness in `CombExh ℱ`: `closure A`
is compact if and only if `A` is pointwise bounded on `reprSpace ℱ` and for every `ε > 0` there is
a pairwise-disjoint finite open partition of `reprSpace ℱ` on whose pieces every `a ∈ A` has
oscillation `< ε`. -/
theorem isCompact_closure_combExh_iff_open_partition {ℱ : CoveringFamily}
    {A : Set (CombExh ℱ)} :
    IsCompact (closure A) ↔
      (∀ η : reprSpace ℱ, Bornology.IsBounded ((fun a : CombExh ℱ ↦ reprEval ℱ a η) '' A)) ∧
        ∀ ε > 0, ∃ (N : ℕ) (U : Fin N → Set (reprSpace ℱ)),
          (∀ i, IsOpen (U i)) ∧ Pairwise (Disjoint on U) ∧ (⋃ i, U i) = Set.univ ∧
          ∀ i : Fin N, ∀ ξ ∈ U i, ∀ η ∈ U i, ∀ a ∈ A, |reprEval ℱ a ξ - reprEval ℱ a η| < ε := by
  refine ⟨fun hcomp ↦ ⟨(isCompact_closure_combExh_iff_open_cover.1 hcomp).1, fun ε hε ↦ ?_⟩,
    fun ⟨hbdd, hpart⟩ ↦ isCompact_closure_combExh_iff_open_cover.2 ⟨hbdd, fun ε hε ↦ ?_⟩⟩
  · classical
    rcases A.eq_empty_or_nonempty with rfl | _
    · exact ⟨1, fun _ ↦ Set.univ, fun _ ↦ isOpen_univ,
        fun i j hij ↦ (hij (Subsingleton.elim i j)).elim,
        Set.iUnion_const Set.univ, fun _ _ _ _ _ _ ha ↦ ha.elim⟩
    obtain ⟨M, hA_tail⟩ := exists_uniform_tail_of_totallyBounded_combExh
      (hcomp.totallyBounded.subset subset_closure) (half_pos hε)
    let PSet : Set (Fin (M + 1) → ℝ) := Set.univ.pi fun k : Fin (M + 1) ↦ dyadicGrid k.1
    have : Finite PSet := Set.Finite.pi fun k ↦ finite_dyadicGrid k.1
    let e : Fin (Nat.card PSet) ≃ PSet := (Finite.equivFin PSet).symm
    let U : Fin (Nat.card PSet) → Set (reprSpace ℱ) := fun i ↦
      {ξ : reprSpace ℱ | ∀ k : Fin (M + 1), ξ.1 k.1 = (e i).1 k}
    refine ⟨Nat.card PSet, U, fun i ↦ ?_, fun i j hij ↦ ?_, ?_, fun i ξ hξ η hη a ha ↦ ?_⟩
    · rw [show U i = ⋂ k : Fin (M + 1), (fun ξ : reprSpace ℱ ↦ ξ.1 k.1) ⁻¹' {(e i).1 k} by
        ext ξ; simp [U]]
      refine isOpen_iInter_of_finite fun k ↦ ?_
      have hpre : (fun ξ : reprSpace ℱ ↦ ξ.1 k.1) ⁻¹' {(e i).1 k} =
          (fun ξ : reprSpace ℱ ↦ ξ.1 k.1) ⁻¹' (dyadicGrid k.1 \ {(e i).1 k})ᶜ := by
        ext ξ; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff,
          Set.mem_sdiff, not_and, not_not]
        exact ⟨fun h _ ↦ h, fun h ↦ h (mem_tildeK_iff.1 ξ.2.1 k.1)⟩
      exact hpre ▸ ((finite_dyadicGrid k.1).sdiff (t := {(e i).1 k})).isClosed.isOpen_compl.preimage
        ((continuous_apply k.1).comp continuous_subtype_val)
    · rw [Function.onFun, Set.disjoint_left]; exact fun ξ hξi hξj ↦
        hij (e.injective (Subtype.ext (funext fun k ↦ (hξi k).symm.trans (hξj k))))
    · exact Set.eq_univ_of_forall fun ξ ↦
        Set.mem_iUnion.2 ⟨e.symm ⟨fun k ↦ ξ.1 k.1, fun k _ ↦ mem_tildeK_iff.1 ξ.2.1 k.1⟩,
          fun k ↦ by rw [Equiv.apply_symm_apply]⟩
    · have hdecomp : a = combExhPrefix ℱ M a + combExhTail ℱ M a :=
        (DFunLike.congr_fun (combExhPrefix_add_combExhTail ℱ M) a).symm
      have hpref_eq : reprEval ℱ (combExhPrefix ℱ M a) ξ = reprEval ℱ (combExhPrefix ℱ M a) η := by
        rw [show (combExhPrefix ℱ M a : ℕ → ℝ) = (Set.Iic M).indicator a from
            funext (combExhPrefix_apply ℱ M a), reprEval_indicator_Iic, reprEval_indicator_Iic]
        exact Finset.sum_congr rfl fun k hk ↦ by
          rw [hξ ⟨k, Finset.mem_range.1 hk⟩, hη ⟨k, Finset.mem_range.1 hk⟩]
      have hdiff_eq : reprEval ℱ a ξ - reprEval ℱ a η =
          reprEval ℱ (combExhTail ℱ M a) ξ - reprEval ℱ (combExhTail ℱ M a) η := by
        conv_lhs => rw [hdecomp]
        change reprEval ℱ (⇑(combExhPrefix ℱ M a) + ⇑(combExhTail ℱ M a)) ξ -
          reprEval ℱ (⇑(combExhPrefix ℱ M a) + ⇑(combExhTail ℱ M a)) η = _
        rw [reprEval_add, reprEval_add, hpref_eq]; ring
      have h1 : |reprEval ℱ (combExhTail ℱ M a) ξ| ≤ ‖combExhTail ℱ M a‖ :=
        CombExh.norm_def _ ▸ abs_reprEval_le_combNorm (combExhTail ℱ M a).memCombExh'.memCombFin ξ
      have h2 : |reprEval ℱ (combExhTail ℱ M a) η| ≤ ‖combExhTail ℱ M a‖ :=
        CombExh.norm_def _ ▸ abs_reprEval_le_combNorm (combExhTail ℱ M a).memCombExh'.memCombFin η
      rw [hdiff_eq]
      calc |reprEval ℱ (combExhTail ℱ M a) ξ - reprEval ℱ (combExhTail ℱ M a) η|
          ≤ |reprEval ℱ (combExhTail ℱ M a) ξ| + |reprEval ℱ (combExhTail ℱ M a) η| := abs_sub _ _
        _ ≤ ‖combExhTail ℱ M a‖ + ‖combExhTail ℱ M a‖ := add_le_add h1 h2
        _ < ε / 2 + ε / 2 := add_lt_add (hA_tail a ha) (hA_tail a ha)
        _ = ε := add_halves ε
  · obtain ⟨N, U, ho, -, hc, hs⟩ := hpart ε hε; exact ⟨N, U, ho, hc, hs⟩

/-- Every norm-bounded subset `A ⊆ CombExh ℱ` is pointwise bounded under `reprEval ℱ` at every
`η : reprSpace ℱ`. -/
theorem isBounded_reprEval_of_isBounded_combExh {ℱ : CoveringFamily} {A : Set (CombExh ℱ)}
    (hA : Bornology.IsBounded A) (η : reprSpace ℱ) :
    Bornology.IsBounded ((fun a : CombExh ℱ ↦ reprEval ℱ a η) '' A) :=
  (LipschitzWith.mk_one fun a b ↦ by
    rw [Real.dist_eq, dist_eq_norm, ← reprEval_sub ℱ a b η, CombExh.norm_def]
    exact abs_reprEval_le_combNorm (a - b).memCombExh'.memCombFin η).isBounded_image hA

private theorem abs_le_of_mem_closedBall {S : Set (ℕ → ℝ)} {g : (ℕ → ℝ) → ℝ}
    (hb : Bornology.IsBounded (g '' S)) : ∃ R : ℝ≥0, ∀ a ∈ S, |g a| ≤ (R : ℝ) := by
  obtain ⟨C, hC⟩ := hb.subset_closedBall 0
  refine ⟨⟨max C 0, le_max_right C 0⟩, fun a ha ↦ ?_⟩
  have hm := hC ⟨a, ha, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hm
  exact hm.trans (le_max_left C 0)

/-- Exact characterization of pointwise boundedness on `reprSpace ℱ`: a set `S : Set (ℕ → ℝ)` is
pointwise bounded under `reprEval ℱ` at every `η : reprSpace ℱ` if and only if `S` is
coordinatewise bounded at every `n : ℕ`. -/
theorem forall_isBounded_reprEval_iff_coord_bounded {ℱ : CoveringFamily} {S : Set (ℕ → ℝ)} :
    (∀ η : reprSpace ℱ, Bornology.IsBounded ((fun a : ℕ → ℝ ↦ reprEval ℱ a η) '' S)) ↔
      ∀ n : ℕ, Bornology.IsBounded ((fun a : ℕ → ℝ ↦ a n) '' S) := by
  constructor
  · intro h n; obtain ⟨F, hF, hnF⟩ := ℱ.exists_mem n
    let ηPlus : reprSpace ℱ := ⟨charSeq F, charSeq_mem_reprSpace hF⟩
    let ηMinusFn : ℕ → ℝ := fun k ↦ if k = n then -charSeq F k else charSeq F k
    have hηMinus_mem : ηMinusFn ∈ reprSpace ℱ := by
      refine mem_reprSpace_iff.2 ⟨mem_tildeK_iff.2 fun k ↦ ?_, ?_⟩
      · dsimp [ηMinusFn]; split_ifs with hkn
        · subst hkn; rw [charSeq_apply_mem hnF]; exact neg_one_mem_dyadicGrid k
        · exact mem_tildeK_iff.1 (charSeq_mem_tildeK F) k
      · have hsupp : Function.support ηMinusFn = F := by
          ext k; dsimp [ηMinusFn]; by_cases hkn : k = n
          · subst hkn; simp [hnF]
          · by_cases hkF : k ∈ F <;> simp [hkn, hkF]
        rwa [hsupp]
    let ηMinus : reprSpace ℱ := ⟨ηMinusFn, hηMinus_mem⟩
    obtain ⟨R₁, hR₁⟩ := abs_le_of_mem_closedBall (h ηPlus)
    obtain ⟨R₂, hR₂⟩ := abs_le_of_mem_closedBall (h ηMinus)
    refine Metric.isBounded_closedBall (x := (0 : ℝ)) (r := ((R₁ : ℝ) + R₂) / 2) |>.subset ?_
    rintro _ ⟨a, haS, rfl⟩
    have hdiff : reprEval ℱ a ηPlus - reprEval ℱ a ηMinus = 2 * a n := by
      let s : Finset ℕ := (ℱ.finite_of_mem hF).toFinset
      have hsPlus : Function.support ηPlus.1 ⊆ (s : Set ℕ) := by
        change Function.support (charSeq F) ⊆ (s : Set ℕ)
        rw [support_charSeq, Set.Finite.coe_toFinset]
      have hsMinus : Function.support ηMinus.1 ⊆ (s : Set ℕ) := fun k hk ↦ by
        rw [Set.Finite.coe_toFinset]; by_contra hkF; apply hk
        change (if k = n then -charSeq F k else charSeq F k) = 0
        split_ifs <;> simp [charSeq_apply_notMem hkF]
      rw [reprEval_eq_sum_of_support_subset a ηPlus hsPlus,
        reprEval_eq_sum_of_support_subset a ηMinus hsMinus, ← Finset.sum_sub_distrib]
      have hterm (k : ℕ) (_ : k ∈ s) :
          a k * ηPlus.1 k - a k * ηMinus.1 k = if k = n then 2 * a n else 0 := by
        change a k * charSeq F k - a k * (if k = n then -charSeq F k else charSeq F k) = _
        split_ifs with hkn
        · subst hkn; rw [charSeq_apply_mem hnF]; ring
        · ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
        ite_eq_left ((ℱ.finite_of_mem hF).mem_toFinset.2 hnF)]
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    have h2 : 2 * |a n| ≤ (R₁ : ℝ) + R₂ := calc
      2 * |a n| = |reprEval ℱ a ηPlus - reprEval ℱ a ηMinus| := by rw [hdiff, abs_mul, abs_two]
      _ ≤ |reprEval ℱ a ηPlus| + |reprEval ℱ a ηMinus| := abs_sub _ _
      _ ≤ (R₁ : ℝ) + R₂ := add_le_add (hR₁ a haS) (hR₂ a haS)
    linarith
  · intro hcoord η; choose R hR using fun k : ℕ ↦ abs_le_of_mem_closedBall (hcoord k)
    refine Metric.isBounded_closedBall (x := (0 : ℝ))
      (r := ∑ k ∈ (ℱ.finite_of_mem η.2.2).toFinset, (R k : ℝ)) |>.subset ?_
    rintro _ ⟨a, haS, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    change |reprEval ℱ a η| ≤ _; rw [reprEval_def]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun k _ ↦ by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _)
        (abs_apply_le_one_of_mem_reprSpace η.2 k)).trans (hR k a haS)

/-- Scaled `k`-th standard coordinate vector `c • e_k` in `CombExh ℱ`. -/
noncomputable def combExhSingle (ℱ : CoveringFamily) (k : ℕ) (c : ℝ) : CombExh ℱ :=
  ⟨fun n ↦ if n = k then c else 0, by
    rw [memCombExh_def]
    refine (tendsto_const_nhds (x := (0 : ℝ≥0∞))).congr' ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    have hzero : (Set.Ici (n + 1)).indicator (fun m : ℕ ↦ if m = k then c else 0) = 0 := by
      ext m; classical
      by_cases hm : n + 1 ≤ m
      · rw [Set.indicator_of_mem hm, ite_eq_right (by omega), Pi.zero_apply]
      · simp [hm]
    rw [hzero, combExtNorm_zero]⟩

@[simp] theorem combExhSingle_apply (ℱ : CoveringFamily) (k : ℕ) (c : ℝ) (n : ℕ) :
    combExhSingle ℱ k c n = if n = k then c else 0 := by rfl

private theorem exists_unbounded_seq_of_single_witness {E : Type*} [NormedAddCommGroup E]
    (ℱ : CoveringFamily) (emb : E → ℕ → ℝ) (single : ℕ → ℝ → E)
    (hsingle_apply : ∀ k c n, emb (single k c) n = if n = k then c else 0)
    (hcoord_le : ∀ (x : E) (k : ℕ), ‖emb x k‖ ≤ ‖x‖) :
    ∃ A : Set E, A.Nonempty ∧
      (∀ η : reprSpace ℱ, Bornology.IsBounded ((fun a : E ↦ reprEval ℱ (emb a) η) '' A)) ∧
      ¬ Bornology.IsBounded A := by
  let A : Set E := Set.range fun k : ℕ ↦ single k (k + 1 : ℝ)
  refine ⟨A, ⟨single 0 1, 0, by norm_num⟩, ?_, ?_⟩
  · have hS (n : ℕ) : Bornology.IsBounded ((fun a : ℕ → ℝ ↦ a n) '' (emb '' A)) := by
      refine Metric.isBounded_closedBall (x := (0 : ℝ)) (r := n + 1) |>.subset ?_
      rintro _ ⟨_, ⟨_, ⟨k, rfl⟩, rfl⟩, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      change |emb (single k (↑k + 1)) n| ≤ ↑n + 1
      rw [hsingle_apply]; split_ifs with hnk
      · subst hnk; rw [abs_of_pos (by positivity)]
      · rw [abs_zero]; positivity
    have hpt := forall_isBounded_reprEval_iff_coord_bounded (ℱ := ℱ).2 hS
    intro η
    rw [show (fun a : E ↦ reprEval ℱ (emb a) η) '' A =
        (fun a : ℕ → ℝ ↦ reprEval ℱ a η) '' (emb '' A) by rw [← Set.image_comp]; rfl]
    exact hpt η
  · intro hbdd; obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
    let k : ℕ := Nat.ceil (max R 0) + 1
    have hmem : single k (k + 1 : ℝ) ∈ Metric.closedBall (0 : E) R := hR ⟨k, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have hge : (k + 1 : ℝ) ≤ ‖single k (k + 1 : ℝ)‖ := by
      have h1 := hcoord_le (single k (k + 1 : ℝ)) k
      rwa [hsingle_apply, ite_eq_left rfl, Real.norm_of_nonneg (by positivity)] at h1
    have hceil : max R 0 ≤ Nat.ceil (max R 0) := Nat.le_ceil _
    have hRle : R ≤ max R 0 := le_max_left R 0
    have hk_eq : (k : ℝ) = (Nat.ceil (max R 0) : ℝ) + 1 := by dsimp [k]; push_cast; rfl
    linarith

/-- Counterexample showing pointwise boundedness on `reprSpace ℱ` does not imply norm boundedness
in `CombExh ℱ`: for every covering family `ℱ`, `{(k + 1) • e_k | k ∈ ℕ}` is pointwise bounded at
every `η : reprSpace ℱ` yet unbounded in norm. -/
theorem exists_unbounded_combExh_forall_reprEval_isBounded (ℱ : CoveringFamily) :
    ∃ A : Set (CombExh ℱ),
      A.Nonempty ∧
        (∀ η : reprSpace ℱ, Bornology.IsBounded ((fun a : CombExh ℱ ↦ reprEval ℱ a η) '' A)) ∧
        ¬ Bornology.IsBounded A :=
  exists_unbounded_seq_of_single_witness ℱ (fun x : CombExh ℱ ↦ (x : ℕ → ℝ)) (combExhSingle ℱ)
    (combExhSingle_apply ℱ) fun x k ↦ CombExh.coord_norm_le_norm x k

/-- Counterexample showing that on non-compact `reprSpace ℱ`, a finite open partition need not have
a uniform cylinder depth: `reprSpace strictSingletonCover` admits a 2-element pairwise-disjoint
nonempty open partition for which no finite coordinate prefix determines partition membership. -/
theorem exists_disjoint_open_partition_reprSpace_strictSingleton_no_uniform_depth :
    ∃ U : Fin 2 → Set (reprSpace strictSingletonCover),
      (∀ i, IsOpen (U i)) ∧ (∀ i, (U i).Nonempty) ∧
        Pairwise (Disjoint on U) ∧ (⋃ i, U i) = Set.univ ∧
        ∀ n₀ : ℕ, ∃ ξ η : reprSpace strictSingletonCover,
          (∀ k ≤ n₀, ξ.1 k = η.1 k) ∧ ¬ ∃ i : Fin 2, ξ ∈ U i ∧ η ∈ U i := by
  let U₀ : Set (reprSpace strictSingletonCover) :=
    ⋃ k : ℕ, {ξ : reprSpace strictSingletonCover | ξ.1 (2 * k) ≠ 0}
  let U₁ : Set (reprSpace strictSingletonCover) :=
    ⋃ k : ℕ, {ξ : reprSpace strictSingletonCover | ξ.1 (2 * k + 1) ≠ 0}
  let U : Fin 2 → Set (reprSpace strictSingletonCover) := ![U₀, U₁]
  have hdisj : Disjoint U₀ U₁ := Set.disjoint_left.2 fun ξ hξ₀ hξ₁ ↦ by
    obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.1 hξ₀; obtain ⟨k₁, hk₁⟩ := Set.mem_iUnion.1 hξ₁
    obtain ⟨m, hm⟩ := mem_strictSingletonCover_iff.1 ξ.2.2
    have h0 : 2 * k₀ = m := Set.mem_singleton_iff.1 (hm ▸ hk₀)
    have h1 : 2 * k₁ + 1 = m := Set.mem_singleton_iff.1 (hm ▸ hk₁)
    omega
  refine ⟨U, fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_, ?_, fun n₀ ↦ ?_⟩
  · fin_cases i <;> exact isOpen_iUnion fun k ↦
      isOpen_ne.preimage ((continuous_apply _).comp continuous_subtype_val)
  · fin_cases i
    · refine ⟨⟨charSeq {0}, charSeq_mem_reprSpace (mem_strictSingletonCover_iff.2 ⟨0, rfl⟩)⟩,
        Set.mem_iUnion.2 ⟨0, by
          change charSeq {0} 0 ≠ 0; rw [charSeq_apply_mem (Set.mem_singleton 0)]; norm_num⟩⟩
    · refine ⟨⟨charSeq {1}, charSeq_mem_reprSpace (mem_strictSingletonCover_iff.2 ⟨1, rfl⟩)⟩,
        Set.mem_iUnion.2 ⟨0, by
          change charSeq {1} 1 ≠ 0; rw [charSeq_apply_mem (Set.mem_singleton 1)]; norm_num⟩⟩
  · fin_cases i <;> fin_cases j <;>
      [exact (hij rfl).elim; exact hdisj; exact hdisj.symm; exact (hij rfl).elim]
  · refine Set.eq_univ_of_forall fun ξ ↦ ?_
    obtain ⟨m, hm⟩ := mem_strictSingletonCover_iff.1 ξ.2.2
    have hne : ξ.1 m ≠ 0 := by rw [← Function.mem_support, hm]; exact Set.mem_singleton m
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · exact Set.mem_iUnion.2 ⟨0, Set.mem_iUnion.2 ⟨k, hne⟩⟩
    · exact Set.mem_iUnion.2 ⟨1, Set.mem_iUnion.2 ⟨k, hne⟩⟩
  · let ξ : reprSpace strictSingletonCover := ⟨charSeq {2 * (n₀ + 1)},
      charSeq_mem_reprSpace (mem_strictSingletonCover_iff.2 ⟨2 * (n₀ + 1), rfl⟩)⟩
    let η : reprSpace strictSingletonCover := ⟨charSeq {2 * (n₀ + 1) + 1},
      charSeq_mem_reprSpace (mem_strictSingletonCover_iff.2 ⟨2 * (n₀ + 1) + 1, rfl⟩)⟩
    refine ⟨ξ, η, fun k hk ↦ ?_, ?_⟩
    · change charSeq {2 * (n₀ + 1)} k = charSeq {2 * (n₀ + 1) + 1} k
      rw [charSeq_apply_notMem (Set.mem_singleton_iff.not.2 (by omega)),
        charSeq_apply_notMem (Set.mem_singleton_iff.not.2 (by omega))]
    · rintro ⟨i, hξi, hηi⟩
      have hξ₀ : ξ ∈ U₀ := Set.mem_iUnion.2 ⟨n₀ + 1, by
        change charSeq {2 * (n₀ + 1)} (2 * (n₀ + 1)) ≠ 0
        rw [charSeq_apply_mem (Set.mem_singleton _)]; norm_num⟩
      have hη₁ : η ∈ U₁ := Set.mem_iUnion.2 ⟨n₀ + 1, by
        change charSeq {2 * (n₀ + 1) + 1} (2 * (n₀ + 1) + 1) ≠ 0
        rw [charSeq_apply_mem (Set.mem_singleton _)]; norm_num⟩
      fin_cases i <;>
        [exact Set.disjoint_left.1 hdisj hηi hη₁; exact Set.disjoint_left.1 hdisj hξ₀ hξi]

/-- When `reprSpace ℱ` is compact, the open-cover oscillation condition implies uniform vanishing
of the tail norms `‖combExhTail ℱ n₀ a‖ < ε` across `a ∈ A`. -/
theorem uniform_tail_of_open_cover_of_isCompact_reprSpace {ℱ : CoveringFamily}
    (hK : IsCompact (reprSpace ℱ)) {A : Set (CombExh ℱ)}
    (hosc : ∀ ε > 0, ∃ (N : ℕ) (U : Fin N → Set (reprSpace ℱ)), (∀ i, IsOpen (U i)) ∧
      (⋃ i, U i) = Set.univ ∧
      ∀ i : Fin N, ∀ ξ ∈ U i, ∀ η ∈ U i, ∀ a ∈ A, |reprEval ℱ a ξ - reprEval ℱ a η| < ε) :
    ∀ ε > 0, ∃ n₀ : ℕ, ∀ a ∈ A, ‖combExhTail ℱ n₀ a‖ < ε := by
  intro ε hε; obtain ⟨N, U, hUopen, hUcov, hUosc⟩ := hosc ε hε
  choose W hWopen hWpre using fun i : Fin N ↦ isOpen_induced_iff.1 (hUopen i)
  have hKcov : reprSpace ℱ ⊆ ⋃ i : Fin N, W i := fun ξ hξ ↦ by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hUcov ▸ Set.mem_univ (⟨ξ, hξ⟩ : reprSpace ℱ))
    exact Set.mem_iUnion.2 ⟨i, (Set.ext_iff.1 (hWpre i) ⟨ξ, hξ⟩).2 hi⟩
  obtain ⟨V, hVunif, hleb⟩ := lebesgue_number_lemma hK hWopen hKcov
  have hVunif' := hVunif
  rw [Pi.uniformity, Filter.mem_iInf_finite] at hVunif
  obtain ⟨s, hs⟩ := hVunif; rw [Filter.mem_iInf_finset] at hs
  obtain ⟨p, hp_mem, hp_eq⟩ := hs
  have hδ (i : ℕ) (hi : i ∈ s) : ∃ δ : ℝ, 0 < δ ∧
      {q : (ℕ → ℝ) × (ℕ → ℝ) | |q.1 i - q.2 i| < δ} ⊆ p i := by
    obtain ⟨w, hw, hwp⟩ := Filter.mem_comap.1 (hp_mem i hi)
    obtain ⟨δ, hδpos, hδw⟩ := Metric.mem_uniformity_dist.1 hw
    exact ⟨δ, hδpos, fun q hq ↦
      hwp (hδw (by simpa only [Real.dist_eq] using show |q.1 i - q.2 i| < δ from hq))⟩
  let n₀ : ℕ := s.sup id; refine ⟨n₀, fun a ha ↦ ?_⟩
  have hbound : ‖combExhTail ℱ n₀ a‖ ≤ ε / 2 := by
    have hnt : combExtNorm ℱ (combExhTail ℱ n₀ a) ≠ ⊤ :=
      ((memCombFin_def ℱ _).1 (combExhTail ℱ n₀ a).memCombExh'.memCombFin).ne
    rw [CombExh.norm_def, combNorm_def, ← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ENNReal.ofReal_toReal hnt]
    refine combExtNorm_le_iff.2 fun F ↦ ?_
    rw [← ofReal_sum_abs_eq]; refine ENNReal.ofReal_le_ofReal ?_; classical
    let fξ : ℕ → ℝ := fun k ↦ if k ≤ n₀ then 1 else if 0 ≤ a k then 1 else -1
    let fη : ℕ → ℝ := fun k ↦ if k ≤ n₀ then 1 else if 0 ≤ a k then -1 else 1
    let ξFn := maskedSignSeq fξ F.1; let ηFn := maskedSignSeq fη F.1
    have hξ_mem : ξFn ∈ reprSpace ℱ :=
      maskedSignSeq_mem_reprSpace fξ F.2 fun k ↦ by dsimp [fξ]; split_ifs <;> simp
    have hη_mem : ηFn ∈ reprSpace ℱ :=
      maskedSignSeq_mem_reprSpace fη F.2 fun k ↦ by dsimp [fη]; split_ifs <;> simp
    obtain ⟨i, hiW⟩ := hleb ξFn hξ_mem
    have hV_pair : ηFn ∈ SetRel.ball V ξFn := by
      rw [SetRel.mem_ball, hp_eq]; exact Set.mem_iInter₂.2 fun k hk ↦ by
        obtain ⟨δ, hδpos, hδsub⟩ := hδ k hk
        refine hδsub (show |ηFn k - ξFn k| < δ from ?_)
        have hkn₀ : k ≤ n₀ := Finset.le_sup (f := id) hk
        have hkeq : ηFn k = ξFn k := by
          dsimp [ξFn, ηFn, fξ, fη]; simp only [maskedSignSeq_apply]; split_ifs <;> simp
        simpa only [hkeq, sub_self, abs_zero] using hδpos
    have hξU : (⟨ξFn, hξ_mem⟩ : reprSpace ℱ) ∈ U i :=
      (Set.ext_iff.1 (hWpre i) _).1 (hiW (SetRel.mem_ball.2 (refl_mem_uniformity hVunif')))
    have hηU : (⟨ηFn, hη_mem⟩ : reprSpace ℱ) ∈ U i := (Set.ext_iff.1 (hWpre i) _).1 (hiW hV_pair)
    have hdiff_lt := hUosc i ⟨ξFn, hξ_mem⟩ hξU ⟨ηFn, hη_mem⟩ hηU a ha
    let sF : Finset ℕ := (ℱ.finite_of_mem F.2).toFinset
    have hsum_eq : reprEval ℱ a ⟨ξFn, hξ_mem⟩ - reprEval ℱ a ⟨ηFn, hη_mem⟩ =
        2 * ∑ k ∈ sF, |combExhTail ℱ n₀ a k| := by
      rw [reprEval_eq_sum_of_support_subset a ⟨ξFn, hξ_mem⟩ (maskedSignSeq_support_subset fξ F.2),
        reprEval_eq_sum_of_support_subset a ⟨ηFn, hη_mem⟩ (maskedSignSeq_support_subset fη F.2),
        ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkF : k ∈ F.1 := (ℱ.finite_of_mem F.2).mem_toFinset.1 hk
      rw [combExhTail_apply]; by_cases hkn : n₀ + 1 ≤ k
      · have hkn_le : ¬ k ≤ n₀ := by omega
        rw [Set.indicator_of_mem hkn]; dsimp [ξFn, ηFn, fξ, fη]
        rw [maskedSignSeq_apply, maskedSignSeq_apply, ite_eq_left hkF, ite_eq_left hkF,
          ite_eq_right hkn_le, ite_eq_right hkn_le]
        split_ifs with ha0
        · rw [abs_of_nonneg ha0]; ring
        · rw [abs_of_neg (not_le.1 ha0)]; ring
      · have hkn_le : k ≤ n₀ := by omega
        rw [Set.indicator_of_notMem hkn, abs_zero, mul_zero]; dsimp [ξFn, ηFn, fξ, fη]
        rw [maskedSignSeq_apply, maskedSignSeq_apply, ite_eq_left hkF, ite_eq_left hkF,
          ite_eq_left hkn_le, ite_eq_left hkn_le]; ring
    rw [hsum_eq, abs_of_nonneg (mul_nonneg two_pos.le
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))] at hdiff_lt
    linarith
  linarith

end ExhRepresentation


end Papers.arxiv_2610_09810
