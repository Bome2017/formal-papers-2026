module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas S. Bridges, "On Constructive
   Connectedness Properties", arXiv:2606.08455 (v1, June 2026),
   https://arxiv.org/abs/2606.08455. Original paper copyright (c) 2026 Douglas S. Bridges,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import Papers.arxiv_2606_08455.BrouwerianCounterexample

/-!
# Counterexamples and Repaired Statements for Source Discrepancies

This module formalizes concrete counterexamples on genuine real-line and sequence spaces showing
three statement and proof discrepancies in `On_constructive_connectedness_properties.tex`
(`arXiv:2606.08455v1`), together with the corresponding sharp repaired statements:

1. **Lemma  (`ll. 138–143, 178`)**:
   - **(a) "dense in `S`" vs. "dense in `[a, b]`"**: On the located two-point subset
     `S := ({0, 1} : Set ℝ)` with `a = 0`, `b = 1`, `S ∩ [0, 1]` is literally dense in `S`, yet
     `[0, 1]` is not contained in `closure (S ∩ [0, 1])` (`not_Icc_subset_closure_two_points`) and
     there is no `ξ' ∈ S` with `0 < ξ' < 1 / 2` (`not_exists_mem_two_points_between_zero_half`),
     refuting `ll. 178–179`.
   - **(b) Unbounded located sets and total boundedness vs. local total boundedness**: On the
     located C-connected set `S := (Set.univ : Set ℝ)` with `a = 0`, `b = 1`, `x = 1 / 2`, the
     intended Theorem 1 hypothesis `[0, 1] ⊆ closure (S ∩ [0, 1])` holds, yet neither
     `S ⊆ closure (S ∩ [0, 1])` nor `TotallyBounded (S ∩ (-∞, 1 / 2])` nor
     `TotallyBounded (S ∩ [1 / 2, ∞))` holds (`not_univ_subset_closure_univ_inter_Icc`,
     `not_totallyBounded_univ_inter_Iic_half`, `not_totallyBounded_univ_inter_Ici_half`). The sharp
     repaired statements are `isLocallyTotallyBounded_inter_Iic_and_Ici_of_dense_Icc` (and
     `totallyBounded_inter_Iic_and_Ici_of_dense_self` when `S ∩ [a, b]` is dense in `S`).
2. **Theorem  proof step (`l. 322`)**:
   On the located O-connected interval `S := Set.Icc (0 : ℝ) 1` and the located open subspace
   `A := (Subtype.val : ↥S → ℝ) ⁻¹' Set.Iio (1 / 2)` (with `0 ∈ A` and `1 ∈ metricCompl A`),
   there is no `r > 0` such that the ambient interval `(0 - r, 0 + r)` is contained in
   `Subtype.val '' A` (`not_exists_Ioo_subset_image_Icc_Iio`). The sharp repaired statement is
   subspace-relative openness `(x - r, x + r) ∩ S ⊆ Subtype.val '' A`
   (`exists_Ioo_inter_subset_image_of_isOpen_subtype`).
3. **`LLPO` prose formulation (`ll. 371–373`)**:
   The binary sequences `constOneSeq` (`fun _ ↦ 1`) and `singleZeroSeq`
   (`fun n ↦ if n = 0 then 0 else 1`) satisfy `IsBinarySeq` and have at most one term equal to `0`
   (indeed, `singleZeroSeq` has uniquely index `0` equal to `0`), yet both fail `AtMostOneOne`
   (`a m * a n = 0` for `m ≠ n`) and fail the `LLPO` conclusion
   (`(∀ k, a (2 * k) = 0) ∨ (∀ k, a (2 * k + 1) = 0)`). The sharp repaired condition on binary
   sequences is `AtMostOneOne` ("at most one term equal to `1`", `atMostOneOne_iff_unique_one`),
   under which `LLPO` holds classically (`llpo_classical`).

## Main declarations

- `Papers.arxiv_2606_08455.two_points_subset_closure_inter_Icc`,
  `Papers.arxiv_2606_08455.not_Icc_subset_closure_two_points`,
  `Papers.arxiv_2606_08455.not_exists_mem_two_points_between_zero_half`,
  `Papers.arxiv_2606_08455.Icc_zero_one_subset_closure_univ_inter`,
  `Papers.arxiv_2606_08455.not_univ_subset_closure_univ_inter_Icc`,
  `Papers.arxiv_2606_08455.not_totallyBounded_univ_inter_Iic_half`,
  `Papers.arxiv_2606_08455.not_totallyBounded_univ_inter_Ici_half`:
  counterexamples for Lemma .
- `Papers.arxiv_2606_08455.not_exists_Ioo_subset_image_Icc_Iio`,
  `Papers.arxiv_2606_08455.oConnected_Icc_and_open_located_left_half_witness`,
  `Papers.arxiv_2606_08455.exists_Ioo_inter_subset_image_of_isOpen_subtype`:
  counterexample and sharp subspace openness repair for Theorem  (`l. 322`).
- `Papers.arxiv_2606_08455.constOneSeq`, `Papers.arxiv_2606_08455.singleZeroSeq`,
  `Papers.arxiv_2606_08455.atMostOneOne_iff_unique_one`,
  `Papers.arxiv_2606_08455.not_atMostOneOne_constOneSeq`,
  `Papers.arxiv_2606_08455.not_atMostOneOne_singleZeroSeq`,
  `Papers.arxiv_2606_08455.not_llpo_concl_constOneSeq`,
  `Papers.arxiv_2606_08455.not_llpo_concl_singleZeroSeq`,
  `Papers.arxiv_2606_08455.llpo_classical`:
  counterexamples and sharp repair for `LLPO` prose (`ll. 371–373`).

## Source correspondence

- `On_constructive_connectedness_properties.tex`
  (`arXiv:2606.08455v1`), items documented in `README.md#formalization-notes`.

## Formalization Notes

See `README.md#formalization-notes` for full mathematical discussion.
-/

public section

namespace Papers.arxiv_2606_08455

open Bornology Metric Set

/-! ### Erratum 1: Lemma  (`ll. 138–143, 178`) -/

section LemmaTwoCounterexamples

/-- On the located two-point set `S := {0, 1}`, `S ∩ [0, 1]` is literally dense in `S`. -/
theorem two_points_subset_closure_inter_Icc :
    ({0, 1} : Set ℝ) ⊆ closure (({0, 1} : Set ℝ) ∩ Set.Icc 0 1) := by
  intro x hx
  refine subset_closure ⟨hx, ?_⟩
  rcases hx with rfl | rfl <;> norm_num

/-- Counterexample to Lemma  proof (`l. 178`): although `({0, 1} : Set ℝ)` is
located and `{0, 1} ∩ [0, 1]` is dense in `{0, 1}`, `[0, 1]` is not contained in
`closure ({0, 1} ∩ [0, 1])`. -/
theorem not_Icc_subset_closure_two_points :
    ¬ Set.Icc (0 : ℝ) 1 ⊆ closure (({0, 1} : Set ℝ) ∩ Set.Icc 0 1) := by
  intro hsub
  have hcl : (1 / 2 : ℝ) ∈ closure (({0, 1} : Set ℝ) ∩ Set.Icc 0 1) :=
    hsub ⟨by norm_num, by norm_num⟩
  have hmem : (1 / 2 : ℝ) ∈ ({0, 1} : Set ℝ) ∩ Set.Icc 0 1 := by
    have hclosed : IsClosed (({0, 1} : Set ℝ) ∩ Set.Icc 0 1) := by
      have h01 : IsClosed ({0, 1} : Set ℝ) := by
        simpa only [Set.insert_eq] using isClosed_singleton.union isClosed_singleton
      exact h01.inter isClosed_Icc
    exact hclosed.closure_eq ▸ hcl
  rcases hmem.1 with h | h <;> norm_num at h

/-- Counterexample to Lemma  proof step (`ll. 178–179`): on `S = {0, 1}` with
`a = 0`, `b = 1`, `x = 1 / 2 > a`, there is no `ξ' ∈ S` with `0 < ξ' < 1 / 2`. -/
theorem not_exists_mem_two_points_between_zero_half :
    ¬ ∃ ξ' ∈ ({0, 1} : Set ℝ), (0 : ℝ) < ξ' ∧ ξ' < 1 / 2 := by
  rintro ⟨ξ', hmem, hgt, hlt⟩
  rcases hmem with rfl | rfl
  · norm_num at hgt
  · norm_num at hlt

/-- On the located C-connected set `Set.univ : Set ℝ`, `Set.univ ∩ [0, 1]` is dense in `[0, 1]`. -/
theorem Icc_zero_one_subset_closure_univ_inter :
    Set.Icc (0 : ℝ) 1 ⊆ closure ((Set.univ : Set ℝ) ∩ Set.Icc 0 1) := by
  rw [univ_inter]
  exact subset_closure

/-- Counterexample showing why Theorem 1 (`l. 223`) cannot invoke the literal hypothesis of Lemma 2
(`S ∩ [a, b]` dense in `S`): for `S := (Set.univ : Set ℝ)`, `[0, 1] ⊆ closure (S ∩ [0, 1])`
holds, yet `S` is not contained in `closure (S ∩ [0, 1])`. -/
theorem not_univ_subset_closure_univ_inter_Icc :
    ¬ (Set.univ : Set ℝ) ⊆ closure ((Set.univ : Set ℝ) ∩ Set.Icc 0 1) := by
  intro hsub
  have h2 : (2 : ℝ) ∈ closure ((Set.univ : Set ℝ) ∩ Set.Icc 0 1) := hsub (mem_univ 2)
  rw [univ_inter, isClosed_Icc.closure_eq] at h2
  linarith [h2.2]

/-- Counterexample to the literal total-boundedness conclusion of Lemma  under
the intended hypothesis `[0, 1] ⊆ closure (S ∩ [0, 1])`: for `S := (Set.univ : Set ℝ)` and
`x = 1 / 2`, `S ∩ (-∞, 1 / 2]` is not totally bounded (whereas it is locally totally bounded by
`isLocallyTotallyBounded_inter_Iic_of_dense_Icc`). -/
theorem not_totallyBounded_univ_inter_Iic_half :
    ¬ TotallyBounded ((Set.univ : Set ℝ) ∩ Set.Iic (1 / 2)) := by
  intro htb
  have hbdd : Bornology.IsBounded (Set.Iic (1 / 2 : ℝ)) := by
    simpa only [univ_inter] using htb.isBounded
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : ℝ)
  have hpt : min (-1 : ℝ) (-R - 1) ∈ Set.Iic (1 / 2 : ℝ) := by
    simp only [mem_Iic, min_le_iff]
    exact Or.inl (by norm_num)
  have hball := mem_closedBall.mp (hR hpt)
  rw [Real.dist_eq, sub_zero, abs_of_neg (by linarith [min_le_left (-1 : ℝ) (-R - 1)])] at hball
  linarith [min_le_right (-1 : ℝ) (-R - 1)]

/-- Symmetric counterexample for `S ∩ [1 / 2, ∞)` on `S := (Set.univ : Set ℝ)`: `S ∩ [1 / 2, ∞)`
is not totally bounded (whereas it is locally totally bounded by
`isLocallyTotallyBounded_inter_Ici_of_dense_Icc`). -/
theorem not_totallyBounded_univ_inter_Ici_half :
    ¬ TotallyBounded ((Set.univ : Set ℝ) ∩ Set.Ici (1 / 2)) := by
  intro htb
  have hbdd : Bornology.IsBounded (Set.Ici (1 / 2 : ℝ)) := by
    simpa only [univ_inter] using htb.isBounded
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : ℝ)
  have hpt : max (1 : ℝ) (R + 1) ∈ Set.Ici (1 / 2 : ℝ) := by
    simp only [mem_Ici, le_max_iff]
    exact Or.inl (by norm_num)
  have hball := mem_closedBall.mp (hR hpt)
  rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith [le_max_left (1 : ℝ) (R + 1)])] at hball
  linarith [le_max_right (1 : ℝ) (R + 1)]

end LemmaTwoCounterexamples

/-! ### Erratum 2: Theorem  Proof Step (`l. 322`) -/

section TheoremTwoProofCounterexample

/-- Counterexample to the ambient-openness claim `(x - r, x + r) ⊂ A` in Theorem
(`l. 322`): take the located O-connected set `S := Set.Icc (0 : ℝ) 1` and the located open
subspace `A := Subtype.val ⁻¹' Set.Iio (1 / 2)` (with `0 ∈ A` and `1 ∈ metricCompl A`). Then no
`r > 0` satisfies `(0 - r, 0 + r) ⊆ Subtype.val '' A`. -/
theorem not_exists_Ioo_subset_image_Icc_Iio :
    ¬ ∃ r > 0, Set.Ioo ((0 : ℝ) - r) (0 + r) ⊆
      (Subtype.val : ↥(Set.Icc (0 : ℝ) 1) → ℝ) ''
        ((Subtype.val : ↥(Set.Icc (0 : ℝ) 1) → ℝ) ⁻¹' Set.Iio (1 / 2)) := by
  rintro ⟨r, hr, hsub⟩
  have hneg : -(r / 2) ∈ Set.Ioo ((0 : ℝ) - r) (0 + r) := ⟨by linarith, by linarith⟩
  obtain ⟨⟨y, hy_mem⟩, _, hy_eq⟩ := hsub hneg
  have hy_ge : (0 : ℝ) ≤ y := hy_mem.1
  linarith [hy_ge, hy_eq]

/-- Auxiliary verification that `S := Set.Icc (0 : ℝ) 1` and `A := Subtype.val ⁻¹' Set.Iio (1 / 2)`
satisfy every standing and local hypothesis of Theorem  (`ll. 317–321`). -/
theorem oConnected_Icc_and_open_located_left_half_witness :
    let S : Set ℝ := Set.Icc (0 : ℝ) 1
    let A : Set ↥S := (Subtype.val : ↥S → ℝ) ⁻¹' Set.Iio (1 / 2)
    IsLocated S ∧ IsOConnected S ∧ IsLocated A ∧ IsOpen A ∧
      (⟨0, by norm_num, by norm_num⟩ : ↥S) ∈ A ∧
      (⟨1, by norm_num, by norm_num⟩ : ↥S) ∈ metricCompl A := by
  refine ⟨isLocated_Icc (by norm_num), isOConnected_Icc (by norm_num), ?_,
    isOpen_preimage_val isOpen_Iio, by norm_num, ?_⟩
  · exact isLocated_iff_nonempty.mpr ⟨⟨0, by norm_num, by norm_num⟩, by norm_num⟩
  · refine mem_metricCompl_subtype_of_le_dist (by norm_num : (0 : ℝ) < 1 / 2) fun y hy ↦ ?_
    have hy_lt : (y : ℝ) < 1 / 2 := mem_preimage.mp hy
    change 1 / 2 ≤ dist (1 : ℝ) (y : ℝ)
    rw [Real.dist_eq, abs_of_pos (by linarith)]
    linarith

/-- Sharp repaired statement for Theorem  (`l. 322`): subspace openness of `A` in
`S ⊆ ℝ` yields `r > 0` such that `(x - r, x + r) ∩ S ⊆ Subtype.val '' A`. -/
theorem exists_Ioo_inter_subset_image_of_isOpen_subtype {S : Set ℝ} {A : Set ↥S}
    (hAo : IsOpen A) {x : ↥S} (hx : x ∈ A) :
    ∃ r > 0, Set.Ioo ((x : ℝ) - r) ((x : ℝ) + r) ∩ S ⊆
      (Subtype.val : ↥S → ℝ) '' A := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hAo x hx
  refine ⟨r, hr_pos, fun y ⟨hy_Ioo, hyS⟩ ↦ ?_⟩
  have hy_ball : (⟨y, hyS⟩ : ↥S) ∈ Metric.ball x r := by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy_Ioo.1], by linarith [hy_Ioo.2]⟩
  exact ⟨⟨y, hyS⟩, hr_sub hy_ball, rfl⟩

end TheoremTwoProofCounterexample

/-! ### Erratum 3: `LLPO` Prose Formulation (`ll. 371–373`) -/

section LLPOCounterexamples

/-- The constant-`1` binary sequence `n ↦ 1`. -/
def constOneSeq : ℕ → ℕ :=
  fun _ ↦ 1

/-- Equational unfolding of `constOneSeq`. -/
theorem constOneSeq_def : constOneSeq = fun _ : ℕ ↦ 1 := by
  rfl

/-- Pointwise value of `constOneSeq`. -/
@[simp]
theorem constOneSeq_apply (n : ℕ) : constOneSeq n = 1 := by
  rfl

/-- The binary sequence equal to `0` at index `0` and `1` at every positive index. -/
def singleZeroSeq : ℕ → ℕ :=
  fun n ↦ if n = 0 then 0 else 1

/-- Equational unfolding of `singleZeroSeq`. -/
theorem singleZeroSeq_def : singleZeroSeq = fun n : ℕ ↦ if n = 0 then 0 else 1 := by
  rfl

/-- Pointwise value of `singleZeroSeq`. -/
@[simp]
theorem singleZeroSeq_apply (n : ℕ) : singleZeroSeq n = if n = 0 then 0 else 1 := by
  rfl

/-- `constOneSeq` is a binary sequence with at most one term equal to `0`. -/
theorem isBinarySeq_and_atMostOneZero_constOneSeq :
    IsBinarySeq constOneSeq ∧ ∀ m n : ℕ, constOneSeq m = 0 → constOneSeq n = 0 → m = n :=
  ⟨isBinarySeq_iff.mpr fun _ ↦ Or.inr rfl, fun _ _ hm _ ↦ by simp at hm⟩

/-- `singleZeroSeq` is a binary sequence with uniquely index `0` equal to `0` (and in particular at
most one term equal to `0`). -/
theorem isBinarySeq_and_unique_zero_singleZeroSeq :
    IsBinarySeq singleZeroSeq ∧
      singleZeroSeq 0 = 0 ∧ ∀ m n : ℕ, singleZeroSeq m = 0 → singleZeroSeq n = 0 → m = n := by
  refine ⟨isBinarySeq_iff.mpr fun n ↦ by by_cases hn : n = 0 <;> simp [hn], by simp,
    fun m n hm hn ↦ ?_⟩
  simp only [singleZeroSeq_apply] at hm hn
  split_ifs at hm hn; simp_all

/-- Counterexample to the parenthetical identification at `ll. 371–372`: `constOneSeq` has at most
one `0` yet fails `AtMostOneOne` (`a 0 * a 1 ≠ 0`). -/
theorem not_atMostOneOne_constOneSeq : ¬ AtMostOneOne constOneSeq := by
  intro h
  have h01 := atMostOneOne_iff.mp h 0 1 (by decide)
  simp at h01

/-- Counterexample to the parenthetical identification at `ll. 371–372`: `singleZeroSeq` has
at most one `0` (indeed, uniquely `a 0 = 0`) yet fails `AtMostOneOne` (`a 1 * a 2 ≠ 0`). -/
theorem not_atMostOneOne_singleZeroSeq : ¬ AtMostOneOne singleZeroSeq := by
  intro h
  have h12 := atMostOneOne_iff.mp h 1 2 (by decide)
  simp at h12

/-- Counterexample to the literal prose statement of `LLPO` at `ll. 371–373`: `constOneSeq` fails
the `LLPO` conclusion. -/
theorem not_llpo_concl_constOneSeq :
    ¬ ((∀ k : ℕ, constOneSeq (2 * k) = 0) ∨ (∀ k : ℕ, constOneSeq (2 * k + 1) = 0)) := by
  rintro (h | h)
  · simpa using h 0
  · simpa using h 0

/-- Counterexample to the literal prose statement of `LLPO` at `ll. 371–373`: `singleZeroSeq`
has exactly one `0` yet fails the `LLPO` conclusion. -/
theorem not_llpo_concl_singleZeroSeq :
    ¬ ((∀ k : ℕ, singleZeroSeq (2 * k) = 0) ∨ (∀ k : ℕ, singleZeroSeq (2 * k + 1) = 0)) := by
  rintro (h | h)
  · have h2 := h 1
    simp at h2
  · have h1 := h 0
    simp at h1

/-- Sharp characterization justifying the repaired prose ("at most one term equal to `1`"):
for a binary sequence `a`, `AtMostOneOne a` holds if and only if at most one index `n` satisfies
`a n = 1`. -/
theorem atMostOneOne_iff_unique_one {a : ℕ → ℕ} (ha : IsBinarySeq a) :
    AtMostOneOne a ↔ ∀ m n : ℕ, a m = 1 → a n = 1 → m = n := by
  rw [atMostOneOne_iff_unique_nonzero]
  constructor
  · intro h m n hm hn
    exact h m n (by omega) (by omega)
  · intro h m n hm hn
    exact h m n ((isBinarySeq_iff.mp ha m).resolve_left hm)
      ((isBinarySeq_iff.mp ha n).resolve_left hn)

/-- Classical sanity check for the repaired formulation `LLPO`: with at most one term equal to `1`
(`AtMostOneOne a`), `LLPO` holds classically. -/
theorem llpo_classical : LLPO := by
  rw [llpo_iff]
  intro a _ hone
  by_cases heven : ∀ k : ℕ, a (2 * k) = 0
  · exact Or.inl heven
  · push Not at heven
    obtain ⟨k₀, hk₀⟩ := heven
    refine Or.inr fun k ↦ hone.eq_zero_of_ne_of_ne_zero ?_ hk₀
    omega

end LLPOCounterexamples

end Papers.arxiv_2606_08455
