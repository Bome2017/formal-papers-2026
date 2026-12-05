module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy Myers, Stephen J. Curran,
   "C4-face-magic labeling on a 4x4 Klein bottle grid graph", arXiv:2606.06817,
   https://arxiv.org/abs/2606.06817. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Max
public import Mathlib.SetTheory.Cardinal.NatCard
public import Papers.arxiv_2606_06817.Symmetries

import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FinCases

/-!
# Permissible Edge Sums and Horizontally Pairwise Balanced Standard Labelings

This module formalizes under standard Lean axioms the permissible column-0 vertical edge sums
$(a_1, a_2)$ for properly symmetrized $C_4$-face-magic labelings on the $4 \times 4$ Klein bottle
grid graph $\mathcal{K}_{4,4}$, the complete classification of standard $C_4$-face-magic labelings
for $a_1 \in \{9, 13, 15, 16\}$, and the binary-power parameterization of all twelve standard
horizontally pairwise balanced $C_4$-face-magic labelings on $\mathcal{K}_{4,4}$:

1. **Permissible edge sums (`edgeSumA1_mem_permissible`, `permissible_edgeSumA1_and_edgeSumA2`)**:
   proves that every properly symmetrized $C_4$-face-magic labeling on $\mathcal{K}_{4,4}$ has
   $a_1 \in \{9, 13, 15, 16, 17\}$, with $a_2 \in \{10, 11, 13\}$ for $a_1 = 9$,
   $a_2 \in \{14, 15, 21\}$ for $a_1 = 13$, $a_2 \in \{16, 19, 23\}$ for $a_1 = 15$,
   $a_2 \in \{18, 20, 24\}$ for $a_1 = 16$, and $a_2 \in \{18, 19, 21, 25\}$ for $a_1 = 17$.
2. **Classification for $a_1 \in \{9, 13, 15, 16\}$ (`stdHorizA1Eq9_1`..`stdHorizA1Eq16_3`,
   `isStandard_edgeSumA1_eq_nine_iff`, `isStandard_edgeSumA1_eq_thirteen_iff`,
   `isStandard_edgeSumA1_eq_fifteen_iff`, `isStandard_edgeSumA1_eq_sixteen_iff`)**: constructs all
   twelve standard horizontally pairwise balanced $C_4$-face-magic labelings and proves each case
   exhausts the standard $C_4$-face-magic labelings with the corresponding $a_1$ value.
3. **Binary-power scheme and horizontal-balance characterization (`binaryPowers`, `binaryRem`,
   `schemeOneGrid`, `schemeOneLabeling`, `isStandard_horizontallyBalanced_iff_schemeOne`,
   `isStandard_edgeSumA1_ne_seventeen_iff_horizontallyBalanced`, `schemeOneLabeling_eq_iff`,
   `natCard_standard_horizontallyBalanced`)**: proves that standard horizontally pairwise balanced
   $C_4$-face-magic labelings coincide with standard $C_4$-face-magic labelings satisfying
   $a_1 \neq 17$ and are bijectively parameterized by ordered pairs of distinct elements of
   $\{1, 2, 4, 8\}$, yielding exact count $12$.

## Main declarations

* `Papers.arxiv_2606_06817.edgeSumA1_mem_permissible`,
  `edgeSumA2_mem_of_edgeSumA1_eq_nine`, `edgeSumA2_mem_of_edgeSumA1_eq_thirteen`,
  `edgeSumA2_mem_of_edgeSumA1_eq_fifteen`, `edgeSumA2_mem_of_edgeSumA1_eq_sixteen`,
  `edgeSumA2_mem_of_edgeSumA1_eq_seventeen`, `permissible_edgeSumA1_and_edgeSumA2`.
* `Papers.arxiv_2606_06817.stdHorizA1Eq9_1`, `stdHorizA1Eq9_2`, `stdHorizA1Eq9_3`,
  `stdHorizA1Eq13_1`, `stdHorizA1Eq13_2`, `stdHorizA1Eq13_3`,
  `stdHorizA1Eq15_1`, `stdHorizA1Eq15_2`, `stdHorizA1Eq15_3`,
  `stdHorizA1Eq16_1`, `stdHorizA1Eq16_2`, `stdHorizA1Eq16_3`.
* `Papers.arxiv_2606_06817.isStandard_edgeSumA1_eq_nine_iff`,
  `isStandard_edgeSumA1_eq_thirteen_iff`, `isStandard_edgeSumA1_eq_fifteen_iff`,
  `isStandard_edgeSumA1_eq_sixteen_iff`.
* `Papers.arxiv_2606_06817.fig20LiteralGrid1`, `fig22LiteralGrid2`, `fig22LiteralGrid3`,
  `not_isC4FaceMagicK44_fig20LiteralGrid1`, `not_isC4FaceMagicK44_fig22LiteralGrid2`,
  `not_isC4FaceMagicK44_fig22LiteralGrid3`.
* `Papers.arxiv_2606_06817.binaryPowers`, `binaryRem`, `binaryRem_nonempty`, `schemeOneGrid`,
  `schemeOneLabeling`, `isStandard_horizontallyBalanced_iff_schemeOne`,
  `isStandard_edgeSumA1_ne_seventeen_iff_horizontallyBalanced`, `schemeOneLabeling_eq_iff`,
  `natCard_standard_horizontallyBalanced`.

## Source correspondence

* `C_4_face_magic_labelings_on_a_4x4_Klein_bottle_grid_graph.TEX`
  (`arXiv:2606.06817v1`, Section 3, lines 1159–1812 and 2059–2205):
  * Proposition 18: `edgeSumA1_mem_permissible`,
    `edgeSumA2_mem_of_edgeSumA1_eq_nine`, `edgeSumA2_mem_of_edgeSumA1_eq_thirteen`,
    `edgeSumA2_mem_of_edgeSumA1_eq_fifteen`, `edgeSumA2_mem_of_edgeSumA1_eq_sixteen`,
    `edgeSumA2_mem_of_edgeSumA1_eq_seventeen`, `permissible_edgeSumA1_and_edgeSumA2`.
  * Proposition 19 (`\label{propHorizontalPairwiseBalancedCondition_A1=9}`, Figure 16):
    `stdHorizA1Eq9_1`, `stdHorizA1Eq9_2`, `stdHorizA1Eq9_3`, `isStandard_edgeSumA1_eq_nine_iff`.
  * Proposition 20 (`\label{propHorizontalPairwiseBalancedCondition_A1=13}`, Figure 20):
    `stdHorizA1Eq13_1`, `stdHorizA1Eq13_2`, `stdHorizA1Eq13_3`,
    `isStandard_edgeSumA1_eq_thirteen_iff`.
  * Proposition 21 (`\label{propHorizontalPairwiseBalancedCondition_A1=15}`, Figure 21):
    `stdHorizA1Eq15_1`, `stdHorizA1Eq15_2`, `stdHorizA1Eq15_3`,
    `isStandard_edgeSumA1_eq_fifteen_iff`.
  * Proposition 22 (`\label{propHorizontalPairwiseBalancedCondition_A1=1}`, Figure 22):
    `stdHorizA1Eq16_1`, `stdHorizA1Eq16_2`, `stdHorizA1Eq16_3`,
    `isStandard_edgeSumA1_eq_sixteen_iff`.
  * Theorem 24 (`\label{binaryhd_ks}`, Figure 27 `\label{fig:SchemeOne}`): `binaryPowers`,
    `binaryRem`, `binaryRem_nonempty`, `schemeOneGrid`, `schemeOneLabeling`,
    `isStandard_horizontallyBalanced_iff_schemeOne`,
    `isStandard_edgeSumA1_ne_seventeen_iff_horizontallyBalanced`, `schemeOneLabeling_eq_iff`,
    `natCard_standard_horizontallyBalanced`.

## Formalization Notes

* In `arXiv:2606.06817v1`, Proposition 20 / Figure 20 (`\label{fig:StandHorzLabelsA1=13}`,
  lines 1685–1690), the first grid prints `11` at 1-based cell `(4, 3)` (`(3, 2)` in 0-based
  coordinates) in place of `13`. Because `11` also appears at `(1, 4)` (`(0, 3)` in 0-based
  coordinates) and `4 + 11 = 15 ≠ 17`, the literally printed grid is neither injective (hence not
  $C_4$-face-magic for any magic value) nor horizontally pairwise balanced
  (`not_isC4FaceMagicK44_fig20LiteralGrid1`). With `(3, 2) ↦ 13` (`stdHorizA1Eq13_1`, matching
  Figure 27 for $(d_1, d_2) = (4, 1)$), the classification holds
  (`isStandard_edgeSumA1_eq_thirteen_iff`).
* In `arXiv:2606.06817v1`, Proposition 22 / Figure 22 (`\label{fig:StandHorzLabelsA1=16}`,
  lines 1786–1797), the second and third grids print `15` at 1-based cell `(4, 1)` (`(3, 0)` in
  0-based coordinates) in place of `14`. Because `15` also appears at `(1, 2)` (`(0, 1)` in
  0-based coordinates) and `3 + 15 = 18 ≠ 17`, neither literally printed grid is injective (hence
  neither is $C_4$-face-magic for any magic value) or horizontally pairwise balanced
  (`not_isC4FaceMagicK44_fig22LiteralGrid2`, `not_isC4FaceMagicK44_fig22LiteralGrid3`). With
  `(3, 0) ↦ 14` (`stdHorizA1Eq16_2` and `stdHorizA1Eq16_3`, matching Figure 27 for
  $(d_1, d_2) = (1, 4)$ and $(1, 8)$), the classification holds
  (`isStandard_edgeSumA1_eq_sixteen_iff`).
-/

public section

namespace Papers.arxiv_2606_06817

/-! ### 1. Permissible Values of the Column-0 Edge Sums `edgeSumA1` and `edgeSumA2` -/

private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

private lemma exists_vertex_eq {x : Fin 4 × Fin 4 → ℕ} (hx : IsC4FaceMagicK44 x 34)
    {m : ℕ} (hm1 : 1 ≤ m) (hm16 : m ≤ 16) : ∃ v : Fin 4 × Fin 4, x v = m := by
  obtain ⟨⟨hinj, hbdd⟩, -, -⟩ := isC4FaceMagicK44_iff.mp hx
  let toIcc : Fin 4 × Fin 4 → Finset.Icc 1 16 := fun v ↦ ⟨x v, Finset.mem_Icc.mpr (hbdd v)⟩
  have hbij : Function.Bijective toIcc :=
    (Fintype.bijective_iff_injective_and_card toIcc).mpr
      ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), by decide⟩
  obtain ⟨v, hv⟩ := hbij.2 ⟨m, Finset.mem_Icc.mpr ⟨hm1, hm16⟩⟩
  exact ⟨v, congrArg Subtype.val hv⟩

private def vRowPartner : Fin 4 → Fin 4
  | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2

private lemma vRowPartner_ne (j : Fin 4) : vRowPartner j ≠ j := by
  fin_cases j <;> decide

private lemma even_col_vRowPartner_sum {x : Fin 4 × Fin 4 → ℕ} (hx : IsC4FaceMagicK44 x 34)
    {i j : Fin 4} (hi : i = 0 ∨ i = 2) :
    x (i, j) + x (i, vRowPartner j) = edgeSumA1 x := by
  have h00 : x (0, 0) + x (0, 1) = edgeSumA1 x := even_col_edge_sum_eq_edgeSumA1 hx 0 0
  have h01 : x (0, 2) + x (0, 3) = edgeSumA1 x := even_col_edge_sum_eq_edgeSumA1 hx 0 1
  have h10 : x (2, 0) + x (2, 1) = edgeSumA1 x := even_col_edge_sum_eq_edgeSumA1 hx 1 0
  have h11 : x (2, 2) + x (2, 3) = edgeSumA1 x := even_col_edge_sum_eq_edgeSumA1 hx 1 1
  rcases hi with rfl | rfl <;> rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    (dsimp [vRowPartner]; omega)

private lemma odd_col_vRowPartner_sum {x : Fin 4 × Fin 4 → ℕ} (hx : IsC4FaceMagicK44 x 34)
    {i j : Fin 4} (hi : i = 1 ∨ i = 3) :
    x (i, j) + x (i, vRowPartner j) + edgeSumA1 x = 34 := by
  have h00 : x (1, 0) + x (1, 1) + edgeSumA1 x = 34 := odd_col_edge_sum_add_edgeSumA1_eq hx 0 0
  have h01 : x (1, 2) + x (1, 3) + edgeSumA1 x = 34 := odd_col_edge_sum_add_edgeSumA1_eq hx 0 1
  have h10 : x (3, 0) + x (3, 1) + edgeSumA1 x = 34 := odd_col_edge_sum_add_edgeSumA1_eq hx 1 0
  have h11 : x (3, 2) + x (3, 3) + edgeSumA1 x = 34 := odd_col_edge_sum_add_edgeSumA1_eq hx 1 1
  rcases hi with rfl | rfl <;> rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    (dsimp [vRowPartner]; omega)

private def InEven (x : Fin 4 × Fin 4 → ℕ) (m : ℕ) : Prop :=
  ∃ i j : Fin 4, (i = 0 ∨ i = 2) ∧ x (i, j) = m

private def InOdd (x : Fin 4 × Fin 4 → ℕ) (m : ℕ) : Prop :=
  ∃ i j : Fin 4, (i = 1 ∨ i = 3) ∧ x (i, j) = m

private lemma inEven_bounds {x : Fin 4 × Fin 4 → ℕ} (hx : IsC4FaceMagicK44 x 34)
    {m : ℕ} (he : InEven x m) : 1 ≤ m ∧ m ≤ 16 := by
  obtain ⟨i, j, -, rfl⟩ := he; exact (isC4FaceMagicK44_iff.mp hx).1.2 (i, j)

private lemma inOdd_bounds {x : Fin 4 × Fin 4 → ℕ} (hx : IsC4FaceMagicK44 x 34)
    {m : ℕ} (ho : InOdd x m) : 1 ≤ m ∧ m ≤ 16 := by
  obtain ⟨i, j, -, rfl⟩ := ho; exact (isC4FaceMagicK44_iff.mp hx).1.2 (i, j)

private lemma inEven_or_inOdd {x : Fin 4 × Fin 4 → ℕ} (hx : IsC4FaceMagicK44 x 34)
    {m : ℕ} (hm1 : 1 ≤ m) (hm16 : m ≤ 16) : InEven x m ∨ InOdd x m := by
  obtain ⟨⟨i, j⟩, hv⟩ := exists_vertex_eq hx hm1 hm16
  rcases fin4_cases i with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨0, j, Or.inl rfl, hv⟩
  · exact Or.inr ⟨1, j, Or.inl rfl, hv⟩
  · exact Or.inl ⟨2, j, Or.inr rfl, hv⟩
  · exact Or.inr ⟨3, j, Or.inr rfl, hv⟩

private lemma not_inEven_and_inOdd {x : Fin 4 × Fin 4 → ℕ} (hx : IsC4FaceMagicK44 x 34)
    {m : ℕ} (he : InEven x m) (ho : InOdd x m) : False := by
  obtain ⟨⟨hinj, -⟩, -, -⟩ := isC4FaceMagicK44_iff.mp hx
  obtain ⟨i₁, j₁, hi₁, h₁⟩ := he
  obtain ⟨i₂, j₂, hi₂, h₂⟩ := ho
  have hi : i₁ = i₂ := congrArg Prod.fst (hinj (h₁.trans h₂.symm))
  rcases hi₁ with rfl | rfl <;> rcases hi₂ with rfl | rfl <;> exact absurd hi (by decide)

private lemma partner_of_inEven {x : Fin 4 × Fin 4 → ℕ} (hx : IsC4FaceMagicK44 x 34)
    {m : ℕ} (he : InEven x m) :
    ∃ m', 1 ≤ m' ∧ m' ≤ 16 ∧ m' ≠ m ∧ m + m' = edgeSumA1 x ∧ InEven x m' := by
  obtain ⟨⟨hinj, hbdd⟩, -, -⟩ := isC4FaceMagicK44_iff.mp hx
  obtain ⟨i, j, hi, rfl⟩ := he
  refine ⟨x (i, vRowPartner j), (hbdd _).1, (hbdd _).2,
    fun h ↦ vRowPartner_ne j (congrArg Prod.snd (hinj h)),
    even_col_vRowPartner_sum hx hi, ⟨i, vRowPartner j, hi, rfl⟩⟩

private lemma partner_of_inOdd {x : Fin 4 × Fin 4 → ℕ} (hx : IsC4FaceMagicK44 x 34)
    {m : ℕ} (ho : InOdd x m) :
    ∃ m', 1 ≤ m' ∧ m' ≤ 16 ∧ m' ≠ m ∧ m + m' + edgeSumA1 x = 34 ∧ InOdd x m' := by
  obtain ⟨⟨hinj, hbdd⟩, -, -⟩ := isC4FaceMagicK44_iff.mp hx
  obtain ⟨i, j, hi, rfl⟩ := ho
  refine ⟨x (i, vRowPartner j), (hbdd _).1, (hbdd _).2,
    fun h ↦ vRowPartner_ne j (congrArg Prod.snd (hinj h)),
    odd_col_vRowPartner_sum hx hi, ⟨i, vRowPartner j, hi, rfl⟩⟩

private lemma inEven_sub {x : Fin 4 × Fin 4 → ℕ} (hx : IsC4FaceMagicK44 x 34)
    {m : ℕ} (he : InEven x m) : InEven x (edgeSumA1 x - m) := by
  obtain ⟨m', -, -, -, hsum, hm'⟩ := partner_of_inEven hx he
  rwa [(by omega : edgeSumA1 x - m = m')]

private lemma inOdd_sub {x : Fin 4 × Fin 4 → ℕ} (hx : IsC4FaceMagicK44 x 34)
    {m : ℕ} (ho : InOdd x m) : InOdd x (34 - edgeSumA1 x - m) := by
  obtain ⟨m', -, -, -, hsum, hm'⟩ := partner_of_inOdd hx ho
  rwa [(by omega : 34 - edgeSumA1 x - m = m')]

private lemma inEven_of_not_inOdd {x : Fin 4 × Fin 4 → ℕ} (hx : IsC4FaceMagicK44 x 34)
    {m : ℕ} (hm1 : 1 ≤ m) (hm16 : m ≤ 16) (hno : ¬ InOdd x m) : InEven x m :=
  (inEven_or_inOdd hx hm1 hm16).resolve_right hno

private lemma inOdd_of_not_inEven {x : Fin 4 × Fin 4 → ℕ} (hx : IsC4FaceMagicK44 x 34)
    {m : ℕ} (hm1 : 1 ≤ m) (hm16 : m ≤ 16) (hne : ¬ InEven x m) : InOdd x m :=
  (inEven_or_inOdd hx hm1 hm16).resolve_left hne

private def evenVert : Fin 8 → Fin 4 × Fin 4
  | 0 => (0, 0) | 1 => (0, 1) | 2 => (0, 2) | 3 => (0, 3)
  | 4 => (2, 0) | 5 => (2, 1) | 6 => (2, 2) | 7 => (2, 3)

private lemma evenVert_injective : Function.Injective evenVert := by decide

private lemma inEven_evenVert (x : Fin 4 × Fin 4 → ℕ) (k : Fin 8) :
    InEven x (x (evenVert k)) := by
  fin_cases k
  exacts [⟨0, 0, Or.inl rfl, rfl⟩, ⟨0, 1, Or.inl rfl, rfl⟩,
    ⟨0, 2, Or.inl rfl, rfl⟩, ⟨0, 3, Or.inl rfl, rfl⟩,
    ⟨2, 0, Or.inr rfl, rfl⟩, ⟨2, 1, Or.inr rfl, rfl⟩,
    ⟨2, 2, Or.inr rfl, rfl⟩, ⟨2, 3, Or.inr rfl, rfl⟩]

private lemma eight_le_card_of_evenVert_mem {x : Fin 4 × Fin 4 → ℕ} (hx : IsC4FaceMagicK44 x 34)
    {S : Finset ℕ} (hmem : ∀ k : Fin 8, x (evenVert k) ∈ S) : 8 ≤ S.card := by
  obtain ⟨⟨hinj, -⟩, -, -⟩ := isC4FaceMagicK44_iff.mp hx
  have hf : Function.Injective (fun k : Fin 8 ↦ (⟨x (evenVert k), hmem k⟩ : ↥S)) :=
    fun _ _ h ↦ evenVert_injective (hinj (congrArg Subtype.val h))
  simpa using Fintype.card_le_of_injective _ hf

/-- In any properly symmetrized $C_4$-face-magic labeling `x` on $\mathcal{K}_{4,4}$, the column-0
bottom vertical edge sum `edgeSumA1 x` belongs to `{9, 13, 15, 16, 17}`. -/
theorem edgeSumA1_mem_permissible {x : Fin 4 × Fin 4 → ℕ} {val : ℕ}
    (hx : IsC4FaceMagicK44 x val) (hps : IsProperlySymmetrized x) :
    edgeSumA1 x ∈ ({9, 13, 15, 16, 17} : Set ℕ) := by
  have hval := hx.eq_thirtyFour; subst hval
  obtain ⟨⟨-, hbdd⟩, -, -⟩ := isC4FaceMagicK44_iff.mp hx
  have h00 : x (0, 0) = 1 := (isProperlySymmetrized_iff.mp hps).1
  have ha1_le : edgeSumA1 x ≤ 17 := by
    have h01 := (hbdd (0, 1)).2; rw [edgeSumA1_def]; omega
  have ha1_ge : 9 ≤ edgeSumA1 x := by
    by_contra hlt
    have h8 := eight_le_card_of_evenVert_mem hx (S := Finset.Icc 1 7) fun k ↦ by
      obtain ⟨m', hm'1, -, -, hsum, -⟩ := partner_of_inEven hx (inEven_evenVert x k)
      exact Finset.mem_Icc.mpr ⟨(hbdd _).1, by omega⟩
    exact absurd h8 (by decide)
  have hne10 : edgeSumA1 x ≠ 10 := by
    intro h10
    rcases inEven_or_inOdd hx (m := 5) (by decide) (by decide) with he | ho
    · obtain ⟨m', -, -, hne, hsum, -⟩ := partner_of_inEven hx he; omega
    · obtain ⟨m', -, hm'16, -, hsum, -⟩ := partner_of_inOdd hx ho; omega
  have hne11 : edgeSumA1 x ≠ 11 := by
    intro h11
    have he10 : InEven x 10 := by
      have h := inEven_sub hx (m := 1) ⟨0, 0, Or.inl rfl, h00⟩; rwa [h11] at h
    have ho13 : InOdd x 13 := inOdd_of_not_inEven hx (by decide) (by decide) fun he13 ↦ by
      obtain ⟨m', hm'1, -, -, hsum, -⟩ := partner_of_inEven hx he13; omega
    have ho10 : InOdd x 10 := by have h := inOdd_sub hx ho13; rwa [h11] at h
    exact not_inEven_and_inOdd hx he10 ho10
  have hne12 : edgeSumA1 x ≠ 12 := by
    intro h12
    have ho_big : ∀ m, 12 ≤ m → m ≤ 15 → InOdd x (22 - m) := fun m hm12 hm15 ↦ by
      have ho_m : InOdd x m := inOdd_of_not_inEven hx (by omega) (by omega) fun hem ↦ by
        obtain ⟨m', hm'1, -, -, hsum, -⟩ := partner_of_inEven hx hem; omega
      have h := inOdd_sub hx ho_m; rwa [h12] at h
    have ho7 : InOdd x 7 := ho_big 15 (by decide) (by decide)
    have ho8 : InOdd x 8 := ho_big 14 (by decide) (by decide)
    have ho9 : InOdd x 9 := ho_big 13 (by decide) (by decide)
    have ho10 : InOdd x 10 := ho_big 12 (by decide) (by decide)
    have h8 := eight_le_card_of_evenVert_mem hx (S := ({1, 2, 3, 4, 5, 11} : Finset ℕ)) fun k ↦ by
      have hek := inEven_evenVert x k
      obtain ⟨m', hm'1, -, hne, hsum, -⟩ := partner_of_inEven hx hek
      have hk1 : 1 ≤ x (evenVert k) := (hbdd _).1
      have hk11 : x (evenVert k) ≤ 11 := by omega
      have hne6 : x (evenVert k) ≠ 6 := by omega
      have hne7 : x (evenVert k) ≠ 7 := fun h ↦ not_inEven_and_inOdd hx (h ▸ hek) ho7
      have hne8 : x (evenVert k) ≠ 8 := fun h ↦ not_inEven_and_inOdd hx (h ▸ hek) ho8
      have hne9 : x (evenVert k) ≠ 9 := fun h ↦ not_inEven_and_inOdd hx (h ▸ hek) ho9
      have hne10' : x (evenVert k) ≠ 10 := fun h ↦ not_inEven_and_inOdd hx (h ▸ hek) ho10
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    exact absurd h8 (by decide)
  have hne14 : edgeSumA1 x ≠ 14 := by
    intro h14
    have ho16 : InOdd x 16 := inOdd_of_not_inEven hx (by decide) (by decide) fun he16 ↦ by
      obtain ⟨m', hm'1, -, -, hsum, -⟩ := partner_of_inEven hx he16; omega
    have ho4 : InOdd x 4 := by have h := inOdd_sub hx ho16; rwa [h14] at h
    have he10 : InEven x 10 := inEven_of_not_inOdd hx (by decide) (by decide) fun ho10 ↦ by
      obtain ⟨m', -, -, hne, hsum, -⟩ := partner_of_inOdd hx ho10; omega
    have he4 : InEven x 4 := by have h := inEven_sub hx he10; rwa [h14] at h
    exact not_inEven_and_inOdd hx he4 ho4
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

private abbrev evenSet9 : Finset ℕ := {1, 2, 3, 4, 5, 6, 7, 8}
private abbrev oddSet9 : Finset ℕ := {9, 10, 11, 12, 13, 14, 15, 16}
private abbrev evenSet13 : Finset ℕ := {1, 2, 3, 4, 9, 10, 11, 12}
private abbrev oddSet13 : Finset ℕ := {5, 6, 7, 8, 13, 14, 15, 16}
private abbrev evenSet15 : Finset ℕ := {1, 2, 5, 6, 9, 10, 13, 14}
private abbrev oddSet15 : Finset ℕ := {3, 4, 7, 8, 11, 12, 15, 16}
private abbrev evenSet16 : Finset ℕ := {1, 3, 5, 7, 9, 11, 13, 15}
private abbrev oddSet16 : Finset ℕ := {2, 4, 6, 8, 10, 12, 14, 16}

private lemma parity_sets_of_odd_all {x : Fin 4 × Fin 4 → ℕ} (hx : IsC4FaceMagicK44 x 34)
    {evenSet oddSet : Finset ℕ} (hcard : Fintype.card ↥evenSet = 8)
    (he_part : ∀ m, 1 ≤ m → m ≤ 16 → m ∉ oddSet → m ∈ evenSet)
    (ho_part : ∀ m, 1 ≤ m → m ≤ 16 → m ∉ evenSet → m ∈ oddSet)
    (ho_all : ∀ k ∈ oddSet, InOdd x k) :
    (∀ m, InEven x m → m ∈ evenSet) ∧ (∀ m, InOdd x m → m ∈ oddSet) := by
  have he_mem : ∀ m, InEven x m → m ∈ evenSet := fun m he ↦
    he_part m (inEven_bounds hx he).1 (inEven_bounds hx he).2 fun hm ↦
      not_inEven_and_inOdd hx he (ho_all m hm)
  obtain ⟨⟨hinj, -⟩, -, -⟩ := isC4FaceMagicK44_iff.mp hx
  let toEv : Fin 8 → ↥evenSet := fun k ↦ ⟨x (evenVert k), he_mem _ (inEven_evenVert x k)⟩
  have hbij : Function.Bijective toEv :=
    (Fintype.bijective_iff_injective_and_card toEv).mpr
      ⟨fun _ _ h ↦ evenVert_injective (hinj (congrArg Subtype.val h)),
       (Fintype.card_fin 8).trans hcard.symm⟩
  refine ⟨he_mem, fun m ho ↦ ho_part m (inOdd_bounds hx ho).1 (inOdd_bounds hx ho).2 fun hm ↦ ?_⟩
  obtain ⟨k, hk⟩ := hbij.2 ⟨m, hm⟩
  have hval : x (evenVert k) = m := congrArg Subtype.val hk
  rw [← hval] at ho
  exact not_inEven_and_inOdd hx (inEven_evenVert x k) ho

private lemma parity_sets_a1_eq_9 {x : Fin 4 × Fin 4 → ℕ} (hx : IsC4FaceMagicK44 x 34)
    (ha1 : edgeSumA1 x = 9) :
    (∀ m, InEven x m → m ∈ evenSet9) ∧ (∀ m, InOdd x m → m ∈ oddSet9) := by
  refine parity_sets_of_odd_all hx (by decide) (by decide) (by decide) fun k hk ↦ ?_
  have hk_range : 9 ≤ k ∧ k ≤ 16 := by
    simp only [oddSet9, Finset.mem_insert, Finset.mem_singleton] at hk; omega
  exact inOdd_of_not_inEven hx (by omega) hk_range.2 fun hek ↦ by
    obtain ⟨m', hm'1, -, -, hsum, -⟩ := partner_of_inEven hx hek; omega

private lemma parity_sets_a1_eq_13 {x : Fin 4 × Fin 4 → ℕ} (hx : IsC4FaceMagicK44 x 34)
    (ha1 : edgeSumA1 x = 13) :
    (∀ m, InEven x m → m ∈ evenSet13) ∧ (∀ m, InOdd x m → m ∈ oddSet13) := by
  have ho_hi : ∀ k, 13 ≤ k → k ≤ 16 → InOdd x k := fun k hk13 hk16 ↦
    inOdd_of_not_inEven hx (by omega) hk16 fun hek ↦ by
      obtain ⟨m', hm'1, -, -, hsum, -⟩ := partner_of_inEven hx hek; omega
  have ho13 := ho_hi 13 (by decide) (by decide)
  have ho14 := ho_hi 14 (by decide) (by decide)
  have ho15 := ho_hi 15 (by decide) (by decide)
  have ho16 := ho_hi 16 (by decide) (by decide)
  have ho8 : InOdd x 8 := by have h := inOdd_sub hx ho13; rwa [ha1] at h
  have ho7 : InOdd x 7 := by have h := inOdd_sub hx ho14; rwa [ha1] at h
  have ho6 : InOdd x 6 := by have h := inOdd_sub hx ho15; rwa [ha1] at h
  have ho5 : InOdd x 5 := by have h := inOdd_sub hx ho16; rwa [ha1] at h
  refine parity_sets_of_odd_all hx (by decide) (by decide) (by decide) fun k hk ↦ ?_
  simp only [oddSet13, Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [ho5, ho6, ho7, ho8, ho13, ho14, ho15, ho16]

private lemma parity_sets_a1_eq_15 {x : Fin 4 × Fin 4 → ℕ} (hx : IsC4FaceMagicK44 x 34)
    (ha1 : edgeSumA1 x = 15) :
    (∀ m, InEven x m → m ∈ evenSet15) ∧ (∀ m, InOdd x m → m ∈ oddSet15) := by
  have ho16 : InOdd x 16 := inOdd_of_not_inEven hx (by decide) (by decide) fun h ↦ by
    obtain ⟨m', hm'1, -, -, hsum, -⟩ := partner_of_inEven hx h; omega
  have ho15 : InOdd x 15 := inOdd_of_not_inEven hx (by decide) (by decide) fun h ↦ by
    obtain ⟨m', hm'1, -, -, hsum, -⟩ := partner_of_inEven hx h; omega
  have ho3 : InOdd x 3 := by have h := inOdd_sub hx ho16; rwa [ha1] at h
  have ho4 : InOdd x 4 := by have h := inOdd_sub hx ho15; rwa [ha1] at h
  have ho12 : InOdd x 12 := inOdd_of_not_inEven hx (by decide) (by decide) fun h ↦ by
    have h' := inEven_sub hx h; rw [ha1] at h'; exact not_inEven_and_inOdd hx h' ho3
  have ho11 : InOdd x 11 := inOdd_of_not_inEven hx (by decide) (by decide) fun h ↦ by
    have h' := inEven_sub hx h; rw [ha1] at h'; exact not_inEven_and_inOdd hx h' ho4
  have ho7 : InOdd x 7 := by have h := inOdd_sub hx ho12; rwa [ha1] at h
  have ho8 : InOdd x 8 := by have h := inOdd_sub hx ho11; rwa [ha1] at h
  refine parity_sets_of_odd_all hx (by decide) (by decide) (by decide) fun k hk ↦ ?_
  simp only [oddSet15, Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [ho3, ho4, ho7, ho8, ho11, ho12, ho15, ho16]

private lemma parity_sets_a1_eq_16 {x : Fin 4 × Fin 4 → ℕ} (hx : IsC4FaceMagicK44 x 34)
    (ha1 : edgeSumA1 x = 16) :
    (∀ m, InEven x m → m ∈ evenSet16) ∧ (∀ m, InOdd x m → m ∈ oddSet16) := by
  have ho16 : InOdd x 16 := inOdd_of_not_inEven hx (by decide) (by decide) fun h ↦ by
    obtain ⟨m', hm'1, -, -, hsum, -⟩ := partner_of_inEven hx h; omega
  have ho2 : InOdd x 2 := by have h := inOdd_sub hx ho16; rwa [ha1] at h
  have ho14 : InOdd x 14 := inOdd_of_not_inEven hx (by decide) (by decide) fun h ↦ by
    have h' := inEven_sub hx h; rw [ha1] at h'; exact not_inEven_and_inOdd hx h' ho2
  have ho4 : InOdd x 4 := by have h := inOdd_sub hx ho14; rwa [ha1] at h
  have ho8 : InOdd x 8 := inOdd_of_not_inEven hx (by decide) (by decide) fun h ↦ by
    obtain ⟨m', -, -, hne, hsum, -⟩ := partner_of_inEven hx h; omega
  have ho10 : InOdd x 10 := by have h := inOdd_sub hx ho8; rwa [ha1] at h
  have ho6 : InOdd x 6 := inOdd_of_not_inEven hx (by decide) (by decide) fun h ↦ by
    have h' := inEven_sub hx h; rw [ha1] at h'; exact not_inEven_and_inOdd hx h' ho10
  have ho12 : InOdd x 12 := by have h := inOdd_sub hx ho6; rwa [ha1] at h
  refine parity_sets_of_odd_all hx (by decide) (by decide) (by decide) fun k hk ↦ ?_
  simp only [oddSet16, Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [ho2, ho4, ho6, ho8, ho10, ho12, ho14, ho16]

private abbrev validEvenCols (a₁ : ℕ) (evenSet : Finset ℕ) (u v : ℕ) : Prop :=
  u ≤ a₁ ∧ v ≤ a₁ ∧ 1 ≤ u + v ∧ u + v ≤ a₁ + 1 ∧
    (u + v - 1) ∈ evenSet ∧ (a₁ - (u + v - 1)) ∈ evenSet ∧
    [1, a₁ - 1, u, a₁ - u, v, a₁ - v, u + v - 1, a₁ - (u + v - 1)].Nodup

private lemma evenVertsList_nodup :
    ([(0, 0), (0, 1), (0, 2), (0, 3), (2, 0), (2, 1), (2, 2), (2, 3)] :
      List (Fin 4 × Fin 4)).Nodup := by decide

private lemma oddVertsList_nodup :
    ([(1, 0), (1, 1), (1, 2), (1, 3), (3, 0), (3, 1), (3, 2), (3, 3)] :
      List (Fin 4 × Fin 4)).Nodup := by decide

private lemma even_col_vals {a₁ a₂ x01 u x03 v x21 x22 x23 : ℕ} (hu1 : 1 ≤ u)
    (h00 : 1 + x01 = a₁) (h02 : u + x03 = a₁) (h20 : v + x21 = a₁) (h22 : x22 + x23 = a₁)
    (hm0 : x01 + u = a₂) (hm1 : x21 + x22 = a₂) :
    u ≤ a₁ ∧ v ≤ a₁ ∧ 1 ≤ u + v ∧ u + v ≤ a₁ + 1 ∧ a₂ = a₁ - 1 + u ∧
      x01 = a₁ - 1 ∧ x03 = a₁ - u ∧ x21 = a₁ - v ∧
      x22 = u + v - 1 ∧ x23 = a₁ - (u + v - 1) := by
  omega

private lemma validEvenCols_of_properlySymmetrized {x : Fin 4 × Fin 4 → ℕ}
    (hx : IsC4FaceMagicK44 x 34) (hps : IsProperlySymmetrized x) {a₁ : ℕ} {evenSet : Finset ℕ}
    (ha1 : edgeSumA1 x = a₁) (heven : ∀ m, InEven x m → m ∈ evenSet) :
    x (0, 2) ∈ evenSet ∧ x (2, 0) ∈ evenSet ∧ validEvenCols a₁ evenSet (x (0, 2)) (x (2, 0)) := by
  obtain ⟨⟨hinj, hbdd⟩, -, -⟩ := isC4FaceMagicK44_iff.mp hx
  have h00 : x (0, 0) = 1 := (isProperlySymmetrized_iff.mp hps).1
  have hs00 : 1 + x (0, 1) = a₁ := h00 ▸ (even_col_edge_sum_eq_edgeSumA1 hx 0 0).trans ha1
  have hs01 : x (0, 2) + x (0, 3) = a₁ := (even_col_edge_sum_eq_edgeSumA1 hx 0 1).trans ha1
  have hs10 : x (2, 0) + x (2, 1) = a₁ := (even_col_edge_sum_eq_edgeSumA1 hx 1 0).trans ha1
  have hs11 : x (2, 2) + x (2, 3) = a₁ := (even_col_edge_sum_eq_edgeSumA1 hx 1 1).trans ha1
  have hm0 : x (0, 1) + x (0, 2) = edgeSumA2 x := even_col_mid_sum_eq_edgeSumA2 hx 0
  have hm1 : x (2, 1) + x (2, 2) = edgeSumA2 x := even_col_mid_sum_eq_edgeSumA2 hx 1
  obtain ⟨hu_le, hv_le, huv1, huv_le, -, h01_eq, h03_eq, h21_eq, h22_eq, h23_eq⟩ :=
    even_col_vals (hbdd (0, 2)).1 hs00 hs01 hs10 hs11 hm0 hm1
  have hnodup : [x (0, 0), x (0, 1), x (0, 2), x (0, 3),
      x (2, 0), x (2, 1), x (2, 2), x (2, 3)].Nodup :=
    evenVertsList_nodup.map hinj
  rw [h00, h01_eq, h03_eq, h21_eq, h22_eq, h23_eq] at hnodup
  exact ⟨heven _ ⟨0, 2, Or.inl rfl, rfl⟩, heven _ ⟨2, 0, Or.inr rfl, rfl⟩,
    hu_le, hv_le, huv1, huv_le,
    h22_eq ▸ heven _ ⟨2, 2, Or.inr rfl, rfl⟩,
    h23_eq ▸ heven _ ⟨2, 3, Or.inr rfl, rfl⟩, hnodup⟩

private lemma edgeSumA2_mem_of_evenSet (u₁ u₂ u₃ : ℕ) {x : Fin 4 × Fin 4 → ℕ} {val a₁ : ℕ}
    {evenSet : Finset ℕ} (hx : IsC4FaceMagicK44 x val) (hps : IsProperlySymmetrized x)
    (ha1 : edgeSumA1 x = a₁) (heven : IsC4FaceMagicK44 x 34 → ∀ m, InEven x m → m ∈ evenSet)
    (hdec : ∀ u ∈ evenSet, ∀ v ∈ evenSet, validEvenCols a₁ evenSet u v →
      u = u₁ ∨ u = u₂ ∨ u = u₃) :
    edgeSumA2 x ∈ ({a₁ - 1 + u₁, a₁ - 1 + u₂, a₁ - 1 + u₃} : Set ℕ) := by
  have hval := hx.eq_thirtyFour; subst hval
  obtain ⟨hu, hv, hve⟩ := validEvenCols_of_properlySymmetrized hx hps ha1 (heven hx)
  have hu_cases := hdec _ hu _ hv hve
  have h00 : x (0, 0) = 1 := (isProperlySymmetrized_iff.mp hps).1
  rw [edgeSumA1_def] at ha1; rw [edgeSumA2_def]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega

/-- When `edgeSumA1 x = 9` on a properly symmetrized $C_4$-face-magic labeling `x`,
`edgeSumA2 x` belongs to `{10, 11, 13}`. -/
theorem edgeSumA2_mem_of_edgeSumA1_eq_nine {x : Fin 4 × Fin 4 → ℕ} {val : ℕ}
    (hx : IsC4FaceMagicK44 x val) (hps : IsProperlySymmetrized x) (ha1 : edgeSumA1 x = 9) :
    edgeSumA2 x ∈ ({10, 11, 13} : Set ℕ) :=
  edgeSumA2_mem_of_evenSet 2 3 5 hx hps ha1 (fun h ↦ (parity_sets_a1_eq_9 h ha1).1) (by decide)

/-- When `edgeSumA1 x = 13` on a properly symmetrized $C_4$-face-magic labeling `x`,
`edgeSumA2 x` belongs to `{14, 15, 21}`. -/
theorem edgeSumA2_mem_of_edgeSumA1_eq_thirteen {x : Fin 4 × Fin 4 → ℕ} {val : ℕ}
    (hx : IsC4FaceMagicK44 x val) (hps : IsProperlySymmetrized x) (ha1 : edgeSumA1 x = 13) :
    edgeSumA2 x ∈ ({14, 15, 21} : Set ℕ) :=
  edgeSumA2_mem_of_evenSet 2 3 9 hx hps ha1 (fun h ↦ (parity_sets_a1_eq_13 h ha1).1) (by decide)

/-- When `edgeSumA1 x = 15` on a properly symmetrized $C_4$-face-magic labeling `x`,
`edgeSumA2 x` belongs to `{16, 19, 23}`. -/
theorem edgeSumA2_mem_of_edgeSumA1_eq_fifteen {x : Fin 4 × Fin 4 → ℕ} {val : ℕ}
    (hx : IsC4FaceMagicK44 x val) (hps : IsProperlySymmetrized x) (ha1 : edgeSumA1 x = 15) :
    edgeSumA2 x ∈ ({16, 19, 23} : Set ℕ) :=
  edgeSumA2_mem_of_evenSet 2 5 9 hx hps ha1 (fun h ↦ (parity_sets_a1_eq_15 h ha1).1) (by decide)

/-- When `edgeSumA1 x = 16` on a properly symmetrized $C_4$-face-magic labeling `x`,
`edgeSumA2 x` belongs to `{18, 20, 24}`. -/
theorem edgeSumA2_mem_of_edgeSumA1_eq_sixteen {x : Fin 4 × Fin 4 → ℕ} {val : ℕ}
    (hx : IsC4FaceMagicK44 x val) (hps : IsProperlySymmetrized x) (ha1 : edgeSumA1 x = 16) :
    edgeSumA2 x ∈ ({18, 20, 24} : Set ℕ) :=
  edgeSumA2_mem_of_evenSet 3 5 9 hx hps ha1 (fun h ↦ (parity_sets_a1_eq_16 h ha1).1) (by decide)

private def InCol (x : Fin 4 × Fin 4 → ℕ) (i : Fin 4) (m : ℕ) : Prop :=
  ∃ j : Fin 4, x (i, j) = m

private lemma col_vRowPartner_sum17 {x : Fin 4 × Fin 4 → ℕ} (hx : IsC4FaceMagicK44 x 34)
    (ha1 : edgeSumA1 x = 17) (i j : Fin 4) :
    x (i, j) + x (i, vRowPartner j) = 17 := by
  rcases fin4_cases i with rfl | rfl | rfl | rfl
  · exact (even_col_vRowPartner_sum hx (Or.inl rfl)).trans ha1
  · have h := odd_col_vRowPartner_sum hx (i := 1) (j := j) (Or.inl rfl); omega
  · exact (even_col_vRowPartner_sum hx (Or.inr rfl)).trans ha1
  · have h := odd_col_vRowPartner_sum hx (i := 3) (j := j) (Or.inr rfl); omega

private lemma inCol_sub17 {x : Fin 4 × Fin 4 → ℕ} (hx : IsC4FaceMagicK44 x 34)
    (ha1 : edgeSumA1 x = 17) {i : Fin 4} {m : ℕ} (hc : InCol x i m) :
    InCol x i (17 - m) := by
  obtain ⟨j, rfl⟩ := hc
  have hsum := col_vRowPartner_sum17 hx ha1 i j
  exact ⟨vRowPartner j, by omega⟩

private lemma inCol_unique {x : Fin 4 × Fin 4 → ℕ} (hx : IsC4FaceMagicK44 x 34)
    {i₁ i₂ : Fin 4} {m : ℕ} (h₁ : InCol x i₁ m) (h₂ : InCol x i₂ m) : i₁ = i₂ := by
  obtain ⟨j₁, hj₁⟩ := h₁; obtain ⟨j₂, hj₂⟩ := h₂
  exact congrArg Prod.fst ((isC4FaceMagicK44_iff.mp hx).1.1 (hj₁.trans hj₂.symm))

private lemma exists_inCol {x : Fin 4 × Fin 4 → ℕ} (hx : IsC4FaceMagicK44 x 34)
    {m : ℕ} (hm1 : 1 ≤ m) (hm16 : m ≤ 16) : ∃ i : Fin 4, InCol x i m := by
  obtain ⟨⟨i, j⟩, hv⟩ := exists_vertex_eq hx hm1 hm16; exact ⟨i, j, hv⟩

private lemma inCol_a2_partner_aux {x : Fin 4 × Fin 4 → ℕ} (hx : IsC4FaceMagicK44 x 34)
    (ha1 : edgeSumA1 x = 17) {i r₁ r₂ j : Fin 4}
    (hr : (r₁ = 1 ∧ r₂ = 2) ∨ (r₁ = 0 ∧ r₂ = 3))
    (hsum_r : x (i, r₁) + x (i, r₂) = edgeSumA2 x) :
    ∃ n, 1 ≤ n ∧ n ≤ 16 ∧ n ≠ x (i, j) ∧ n ≠ 17 - x (i, j) ∧ InCol x i n ∧
      (x (i, j) + n = edgeSumA2 x ∨ (17 - x (i, j)) + n = edgeSumA2 x) := by
  obtain ⟨⟨hinj, hbdd⟩, -, -⟩ := isC4FaceMagicK44_iff.mp hx
  have h01 := col_vRowPartner_sum17 hx ha1 i 0
  have h23 := col_vRowPartner_sum17 hx ha1 i 2
  dsimp [vRowPartner] at h01 h23
  have hne_row : ∀ a b : Fin 4, a ≠ b → x (i, a) ≠ x (i, b) :=
    fun a b hab heq ↦ hab (congrArg Prod.snd (hinj heq))
  rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases fin4_cases j with rfl | rfl | rfl | rfl
  · exact ⟨x (i, 2), (hbdd _).1, (hbdd _).2, hne_row 2 0 (by decide),
      fun h ↦ hne_row 2 1 (by decide) (h.trans (by omega)), ⟨2, rfl⟩, Or.inr (by omega)⟩
  · exact ⟨x (i, 2), (hbdd _).1, (hbdd _).2, hne_row 2 1 (by decide),
      fun h ↦ hne_row 2 0 (by decide) (h.trans (by omega)), ⟨2, rfl⟩, Or.inl (by omega)⟩
  · exact ⟨x (i, 1), (hbdd _).1, (hbdd _).2, hne_row 1 2 (by decide),
      fun h ↦ hne_row 1 3 (by decide) (h.trans (by omega)), ⟨1, rfl⟩, Or.inl (by omega)⟩
  · exact ⟨x (i, 1), (hbdd _).1, (hbdd _).2, hne_row 1 3 (by decide),
      fun h ↦ hne_row 1 2 (by decide) (h.trans (by omega)), ⟨1, rfl⟩, Or.inr (by omega)⟩
  · exact ⟨x (i, 3), (hbdd _).1, (hbdd _).2, hne_row 3 0 (by decide),
      fun h ↦ hne_row 3 1 (by decide) (h.trans (by omega)), ⟨3, rfl⟩, Or.inl (by omega)⟩
  · exact ⟨x (i, 3), (hbdd _).1, (hbdd _).2, hne_row 3 1 (by decide),
      fun h ↦ hne_row 3 0 (by decide) (h.trans (by omega)), ⟨3, rfl⟩, Or.inr (by omega)⟩
  · exact ⟨x (i, 0), (hbdd _).1, (hbdd _).2, hne_row 0 2 (by decide),
      fun h ↦ hne_row 0 3 (by decide) (h.trans (by omega)), ⟨0, rfl⟩, Or.inr (by omega)⟩
  · exact ⟨x (i, 0), (hbdd _).1, (hbdd _).2, hne_row 0 3 (by decide),
      fun h ↦ hne_row 0 2 (by decide) (h.trans (by omega)), ⟨0, rfl⟩, Or.inl (by omega)⟩

private lemma inCol_a2_partner {x : Fin 4 × Fin 4 → ℕ} (hx : IsC4FaceMagicK44 x 34)
    (ha1 : edgeSumA1 x = 17) {i : Fin 4} {m : ℕ} (hc : InCol x i m) :
    ∃ n, 1 ≤ n ∧ n ≤ 16 ∧ n ≠ m ∧ n ≠ 17 - m ∧ InCol x i n ∧
      (m + n = edgeSumA2 x ∨ (17 - m) + n = edgeSumA2 x) := by
  obtain ⟨j, rfl⟩ := hc
  have ha23 : edgeSumA2 x + edgeSumA3 x = 34 := by have := two_mul_edgeSumA1_eq hx; omega
  rcases fin4_cases i with rfl | rfl | rfl | rfl
  · exact inCol_a2_partner_aux hx ha1 (Or.inl ⟨rfl, rfl⟩) (even_col_mid_sum_eq_edgeSumA2 hx 0)
  · have hw : x (1, 3) + x (1, 0) + edgeSumA3 x = 34 := odd_col_wrap_sum_add_edgeSumA3_eq hx 0
    exact inCol_a2_partner_aux hx ha1 (Or.inr ⟨rfl, rfl⟩) (by omega)
  · exact inCol_a2_partner_aux hx ha1 (Or.inl ⟨rfl, rfl⟩) (even_col_mid_sum_eq_edgeSumA2 hx 1)
  · have hw : x (3, 3) + x (3, 0) + edgeSumA3 x = 34 := odd_col_wrap_sum_add_edgeSumA3_eq hx 1
    exact inCol_a2_partner_aux hx ha1 (Or.inr ⟨rfl, rfl⟩) (by omega)

private lemma not_five_inCol {x : Fin 4 × Fin 4 → ℕ} {i : Fin 4} {m₁ m₂ m₃ m₄ m₅ : ℕ}
    (h12 : m₁ < m₂) (h23 : m₂ < m₃) (h34 : m₃ < m₄) (h45 : m₄ < m₅)
    (c₁ : InCol x i m₁) (c₂ : InCol x i m₂) (c₃ : InCol x i m₃)
    (c₄ : InCol x i m₄) (c₅ : InCol x i m₅) : False := by
  obtain ⟨j₁, hj₁⟩ := c₁; obtain ⟨j₂, hj₂⟩ := c₂; obtain ⟨j₃, hj₃⟩ := c₃
  obtain ⟨j₄, hj₄⟩ := c₄; obtain ⟨j₅, hj₅⟩ := c₅
  have n12 : j₁.1 ≠ j₂.1 := fun h ↦ by rw [Fin.ext h] at hj₁; omega
  have n13 : j₁.1 ≠ j₃.1 := fun h ↦ by rw [Fin.ext h] at hj₁; omega
  have n14 : j₁.1 ≠ j₄.1 := fun h ↦ by rw [Fin.ext h] at hj₁; omega
  have n15 : j₁.1 ≠ j₅.1 := fun h ↦ by rw [Fin.ext h] at hj₁; omega
  have n23 : j₂.1 ≠ j₃.1 := fun h ↦ by rw [Fin.ext h] at hj₂; omega
  have n24 : j₂.1 ≠ j₄.1 := fun h ↦ by rw [Fin.ext h] at hj₂; omega
  have n25 : j₂.1 ≠ j₅.1 := fun h ↦ by rw [Fin.ext h] at hj₂; omega
  have n34 : j₃.1 ≠ j₄.1 := fun h ↦ by rw [Fin.ext h] at hj₃; omega
  have n35 : j₃.1 ≠ j₅.1 := fun h ↦ by rw [Fin.ext h] at hj₃; omega
  have n45 : j₄.1 ≠ j₅.1 := fun h ↦ by rw [Fin.ext h] at hj₄; omega
  omega

/-- When `edgeSumA1 x = 17` on a properly symmetrized $C_4$-face-magic labeling `x`,
`edgeSumA2 x` belongs to `{18, 19, 21, 25}`. -/
theorem edgeSumA2_mem_of_edgeSumA1_eq_seventeen {x : Fin 4 × Fin 4 → ℕ} {val : ℕ}
    (hx : IsC4FaceMagicK44 x val) (hps : IsProperlySymmetrized x) (ha1 : edgeSumA1 x = 17) :
    edgeSumA2 x ∈ ({18, 19, 21, 25} : Set ℕ) := by
  have hval := hx.eq_thirtyFour; subst hval
  obtain ⟨⟨hinj, hbdd⟩, -, -⟩ := isC4FaceMagicK44_iff.mp hx
  have h00 : x (0, 0) = 1 := (isProperlySymmetrized_iff.mp hps).1
  have h01 : x (0, 1) = 16 := by have h := ha1; rw [edgeSumA1_def] at h; omega
  have h02_ne1 : x (0, 2) ≠ 1 := fun h ↦ absurd (hinj (h.trans h00.symm)) (by decide)
  have h02_ge2 : 2 ≤ x (0, 2) := by have := (hbdd (0, 2)).1; omega
  have ha2_ge : 18 ≤ edgeSumA2 x := by rw [edgeSumA2_def]; omega
  have ha2_le : edgeSumA2 x ≤ 25 := by
    obtain ⟨i8, hc8⟩ := exists_inCol hx (m := 8) (by decide) (by decide)
    obtain ⟨n, -, hn16, -, -, -, hsum⟩ := inCol_a2_partner hx ha1 hc8; omega
  have h02_val : x (0, 2) = edgeSumA2 x - 16 := by have := edgeSumA2_def x; omega
  have h03_val : x (0, 3) = 33 - edgeSumA2 x := by
    have h := col_vRowPartner_sum17 hx ha1 0 2; dsimp [vRowPartner] at h; omega
  have hcol0 : ∀ m, InCol x 0 m →
      m = 1 ∨ m = 16 ∨ m = edgeSumA2 x - 16 ∨ m = 33 - edgeSumA2 x := by
    rintro m ⟨j, rfl⟩
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;> omega
  have hne20 : edgeSumA2 x ≠ 20 := by
    intro h20
    obtain ⟨i7, hc7⟩ := exists_inCol hx (m := 7) (by decide) (by decide)
    obtain ⟨n, -, -, -, hn10, hcn, hsum⟩ := inCol_a2_partner hx ha1 hc7
    have hn13 : n = 13 := by omega
    rw [hn13] at hcn
    have hi0 : i7 = 0 := inCol_unique hx hcn ⟨3, by omega⟩
    have := hcol0 7 (hi0 ▸ hc7); omega
  have hne22 : edgeSumA2 x ≠ 22 := by
    intro h22
    obtain ⟨i3, hc3⟩ := exists_inCol hx (m := 3) (by decide) (by decide)
    obtain ⟨n, -, hn16, -, -, hcn, hsum⟩ := inCol_a2_partner hx ha1 hc3
    have hn8 : n = 8 := by omega
    rw [hn8] at hcn
    have hc9 : InCol x i3 9 := inCol_sub17 hx ha1 hcn
    obtain ⟨i4, hc4⟩ := exists_inCol hx (m := 4) (by decide) (by decide)
    obtain ⟨n', -, hn'16, -, -, hcn', hsum'⟩ := inCol_a2_partner hx ha1 hc4
    have hn'9 : n' = 9 := by omega
    rw [hn'9] at hcn'
    have hc4' : InCol x i3 4 := inCol_unique hx hcn' hc9 ▸ hc4
    exact not_five_inCol (by decide) (by decide) (by decide) (by decide)
      hc3 hc4' hcn (inCol_sub17 hx ha1 hc4') (inCol_sub17 hx ha1 hc3)
  have hne23 : edgeSumA2 x ≠ 23 := by
    intro h23
    obtain ⟨i4, hc4⟩ := exists_inCol hx (m := 4) (by decide) (by decide)
    obtain ⟨n, -, hn16, -, -, hcn, hsum⟩ := inCol_a2_partner hx ha1 hc4
    have hn10 : n = 10 := by omega
    rw [hn10] at hcn
    have hi0 : i4 = 0 := inCol_unique hx hcn ⟨3, by omega⟩
    have := hcol0 4 (hi0 ▸ hc4); omega
  have hne24 : edgeSumA2 x ≠ 24 := by
    intro h24
    obtain ⟨i2, hc2⟩ := exists_inCol hx (m := 2) (by decide) (by decide)
    obtain ⟨n, -, hn16, -, -, hcn, hsum⟩ := inCol_a2_partner hx ha1 hc2
    have hn9 : n = 9 := by omega
    rw [hn9] at hcn
    have hi0 : i2 = 0 := inCol_unique hx hcn ⟨3, by omega⟩
    have := hcol0 2 (hi0 ▸ hc2); omega
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-- Combined permissible-value classification for `(edgeSumA1 x, edgeSumA2 x)` on any properly
symmetrized $C_4$-face-magic labeling `x` on $\mathcal{K}_{4,4}$. -/
theorem permissible_edgeSumA1_and_edgeSumA2 {x : Fin 4 × Fin 4 → ℕ} {val : ℕ}
    (hx : IsC4FaceMagicK44 x val) (hps : IsProperlySymmetrized x) :
    edgeSumA1 x ∈ ({9, 13, 15, 16, 17} : Set ℕ) ∧
      (edgeSumA1 x = 9 → edgeSumA2 x ∈ ({10, 11, 13} : Set ℕ)) ∧
      (edgeSumA1 x = 13 → edgeSumA2 x ∈ ({14, 15, 21} : Set ℕ)) ∧
      (edgeSumA1 x = 15 → edgeSumA2 x ∈ ({16, 19, 23} : Set ℕ)) ∧
      (edgeSumA1 x = 16 → edgeSumA2 x ∈ ({18, 20, 24} : Set ℕ)) ∧
      (edgeSumA1 x = 17 → edgeSumA2 x ∈ ({18, 19, 21, 25} : Set ℕ)) :=
  ⟨edgeSumA1_mem_permissible hx hps,
   edgeSumA2_mem_of_edgeSumA1_eq_nine hx hps,
   edgeSumA2_mem_of_edgeSumA1_eq_thirteen hx hps,
   edgeSumA2_mem_of_edgeSumA1_eq_fifteen hx hps,
   edgeSumA2_mem_of_edgeSumA1_eq_sixteen hx hps,
   edgeSumA2_mem_of_edgeSumA1_eq_seventeen hx hps⟩

/-! ### 2. Classification of Standard Labelings with `edgeSumA1 ∈ {9, 13, 15, 16}` -/

private lemma injective_of_forall_eq {g : Fin 4 × Fin 4 → ℕ}
    (h : ∀ u v : Fin 4 × Fin 4, g u = g v → u = v) : Function.Injective g :=
  fun u v huv ↦ h u v huv

private abbrev validStdEvenCols (a₁ : ℕ) (evenSet : Finset ℕ) (u v : ℕ) : Prop :=
  validEvenCols a₁ evenSet u v ∧ v < a₁ - (u + v - 1)

private abbrev validStdOddCols (s₁ s₂ : ℕ) (oddSet : Finset ℕ) (p q : ℕ) : Prop :=
  p ≤ s₁ ∧ p ≤ s₂ ∧ s₂ - p ≤ s₁ ∧ q ≤ s₁ ∧ q ≤ s₂ ∧ s₂ - q ≤ s₁ ∧
    (s₂ - p) ∈ oddSet ∧ (s₂ - q) ∈ oddSet ∧
    s₁ - (s₂ - p) < s₁ - p ∧ s₁ - (s₂ - q) < s₁ - q ∧
    min p (s₂ - p) < min q (s₂ - q) ∧
    [s₁ - p, p, s₂ - p, s₁ - (s₂ - p), s₁ - q, q, s₂ - q, s₁ - (s₂ - q)].Nodup

private def buildGridFromUVPQ (a₁ u v p q : ℕ) : Fin 4 × Fin 4 → ℕ
  | (0, 0) => 1
  | (0, 1) => a₁ - 1
  | (0, 2) => u
  | (0, 3) => a₁ - u
  | (1, 0) => (34 - a₁) - p
  | (1, 1) => p
  | (1, 2) => (34 - (a₁ - 1 + u)) - p
  | (1, 3) => (34 - a₁) - ((34 - (a₁ - 1 + u)) - p)
  | (2, 0) => v
  | (2, 1) => a₁ - v
  | (2, 2) => u + v - 1
  | (2, 3) => a₁ - (u + v - 1)
  | (3, 0) => (34 - a₁) - q
  | (3, 1) => q
  | (3, 2) => (34 - (a₁ - 1 + u)) - q
  | (3, 3) => (34 - a₁) - ((34 - (a₁ - 1 + u)) - q)

private lemma odd_col_vals {a₁ a₂ c0 c1 c2 c3 : ℕ}
    (h01 : c0 + c1 + a₁ = 34) (h23 : c2 + c3 + a₁ = 34) (h12 : c1 + c2 + a₂ = 34) :
    c1 ≤ 34 - a₁ ∧ c1 ≤ 34 - a₂ ∧ (34 - a₂) - c1 ≤ 34 - a₁ ∧
      c0 = (34 - a₁) - c1 ∧ c2 = (34 - a₂) - c1 ∧ c3 = (34 - a₁) - ((34 - a₂) - c1) := by
  omega

private lemma standard_grid_decomposition {x : Fin 4 × Fin 4 → ℕ}
    (hx : IsC4FaceMagicK44 x 34) (hstd : IsStandardLabeling x)
    {a₁ : ℕ} {evenSet oddSet : Finset ℕ}
    (ha1 : edgeSumA1 x = a₁)
    (heven : ∀ m, InEven x m → m ∈ evenSet)
    (hodd : ∀ m, InOdd x m → m ∈ oddSet) :
    x (0, 2) ∈ evenSet ∧ x (2, 0) ∈ evenSet ∧
      validStdEvenCols a₁ evenSet (x (0, 2)) (x (2, 0)) ∧
      x (1, 1) ∈ oddSet ∧ x (3, 1) ∈ oddSet ∧
      validStdOddCols (34 - a₁) (34 - (a₁ - 1 + x (0, 2))) oddSet (x (1, 1)) (x (3, 1)) ∧
      x = buildGridFromUVPQ a₁ (x (0, 2)) (x (2, 0)) (x (1, 1)) (x (3, 1)) := by
  obtain ⟨⟨hinj, hbdd⟩, -, -⟩ := isC4FaceMagicK44_iff.mp hx
  obtain ⟨hps, h10_13, h20_23, h30_33⟩ := isStandardLabeling_iff.mp hstd
  obtain ⟨h00, hmin⟩ := isProperlySymmetrized_iff.mp hps
  obtain ⟨hu, hv, hve⟩ := validEvenCols_of_properlySymmetrized hx hps ha1 heven
  have hs00 : 1 + x (0, 1) = a₁ := h00 ▸ (even_col_edge_sum_eq_edgeSumA1 hx 0 0).trans ha1
  have hs01 : x (0, 2) + x (0, 3) = a₁ := (even_col_edge_sum_eq_edgeSumA1 hx 0 1).trans ha1
  have hs10 : x (2, 0) + x (2, 1) = a₁ := (even_col_edge_sum_eq_edgeSumA1 hx 1 0).trans ha1
  have hs11 : x (2, 2) + x (2, 3) = a₁ := (even_col_edge_sum_eq_edgeSumA1 hx 1 1).trans ha1
  have hm0 : x (0, 1) + x (0, 2) = edgeSumA2 x := even_col_mid_sum_eq_edgeSumA2 hx 0
  have hm1 : x (2, 1) + x (2, 2) = edgeSumA2 x := even_col_mid_sum_eq_edgeSumA2 hx 1
  obtain ⟨-, -, -, -, ha2_eq, h01_eq, h03_eq, h21_eq, h22_eq, h23_eq⟩ :=
    even_col_vals (hbdd (0, 2)).1 hs00 hs01 hs10 hs11 hm0 hm1
  have ho00 : x (1, 0) + x (1, 1) + a₁ = 34 := ha1 ▸ odd_col_edge_sum_add_edgeSumA1_eq hx 0 0
  have ho01 : x (1, 2) + x (1, 3) + a₁ = 34 := ha1 ▸ odd_col_edge_sum_add_edgeSumA1_eq hx 0 1
  have ho10 : x (3, 0) + x (3, 1) + a₁ = 34 := ha1 ▸ odd_col_edge_sum_add_edgeSumA1_eq hx 1 0
  have ho11 : x (3, 2) + x (3, 3) + a₁ = 34 := ha1 ▸ odd_col_edge_sum_add_edgeSumA1_eq hx 1 1
  have hom0 : x (1, 1) + x (1, 2) + (a₁ - 1 + x (0, 2)) = 34 :=
    ha2_eq ▸ odd_col_mid_sum_add_edgeSumA2_eq hx 0
  have hom1 : x (3, 1) + x (3, 2) + (a₁ - 1 + x (0, 2)) = 34 :=
    ha2_eq ▸ odd_col_mid_sum_add_edgeSumA2_eq hx 1
  obtain ⟨hp1, hp2, hp3, h10_eq, h12_eq, h13_eq⟩ := odd_col_vals ho00 ho01 hom0
  obtain ⟨hq1, hq2, hq3, h30_eq, h32_eq, h33_eq⟩ := odd_col_vals ho10 ho11 hom1
  have hnodup_odd : [x (1, 0), x (1, 1), x (1, 2), x (1, 3),
      x (3, 0), x (3, 1), x (3, 2), x (3, 3)].Nodup :=
    oddVertsList_nodup.map hinj
  rw [h10_eq, h12_eq, h13_eq, h30_eq, h32_eq, h33_eq] at hnodup_odd
  refine ⟨hu, hv, ⟨hve, h23_eq ▸ h20_23⟩,
    hodd _ ⟨1, 1, Or.inl rfl, rfl⟩, hodd _ ⟨3, 1, Or.inr rfl, rfl⟩,
    ⟨hp1, hp2, hp3, hq1, hq2, hq3,
     h12_eq ▸ hodd _ ⟨1, 2, Or.inl rfl, rfl⟩,
     h32_eq ▸ hodd _ ⟨3, 2, Or.inr rfl, rfl⟩,
     by rw [← h10_eq, ← h13_eq]; exact h10_13,
     by rw [← h30_eq, ← h33_eq]; exact h30_33,
     by rw [← h12_eq, ← h32_eq]; exact hmin,
     hnodup_odd⟩, ?_⟩
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j
  exacts [h00, h01_eq, rfl, h03_eq, h10_eq, rfl, h12_eq, h13_eq,
    rfl, h21_eq, h22_eq, h23_eq, h30_eq, rfl, h32_eq, h33_eq]

private lemma classify_three_std_thirtyFour_iff
    (u₁ v₁ p₁ q₁ u₂ v₂ p₂ q₂ u₃ v₃ p₃ q₃ : ℕ) {x g₁ g₂ g₃ : Fin 4 × Fin 4 → ℕ}
    {a₁ : ℕ} {evenSet oddSet : Finset ℕ}
    (hpar : IsC4FaceMagicK44 x 34 → edgeSumA1 x = a₁ →
      (∀ m, InEven x m → m ∈ evenSet) ∧ (∀ m, InOdd x m → m ∈ oddSet))
    (hev : ∀ u ∈ evenSet, ∀ v ∈ evenSet, validStdEvenCols a₁ evenSet u v →
      (u = u₁ ∧ v = v₁) ∨ (u = u₂ ∧ v = v₂) ∨ (u = u₃ ∧ v = v₃))
    (hodd₁ : ∀ p ∈ oddSet, ∀ q ∈ oddSet,
      validStdOddCols (34 - a₁) (34 - (a₁ - 1 + u₁)) oddSet p q → p = p₁ ∧ q = q₁)
    (hodd₂ : ∀ p ∈ oddSet, ∀ q ∈ oddSet,
      validStdOddCols (34 - a₁) (34 - (a₁ - 1 + u₂)) oddSet p q → p = p₂ ∧ q = q₂)
    (hodd₃ : ∀ p ∈ oddSet, ∀ q ∈ oddSet,
      validStdOddCols (34 - a₁) (34 - (a₁ - 1 + u₃)) oddSet p q → p = p₃ ∧ q = q₃)
    (hg₁ : ∀ i j : Fin 4, buildGridFromUVPQ a₁ u₁ v₁ p₁ q₁ (i, j) = g₁ (i, j))
    (hg₂ : ∀ i j : Fin 4, buildGridFromUVPQ a₁ u₂ v₂ p₂ q₂ (i, j) = g₂ (i, j))
    (hg₃ : ∀ i j : Fin 4, buildGridFromUVPQ a₁ u₃ v₃ p₃ q₃ (i, j) = g₃ (i, j))
    (hm₁ : IsC4FaceMagicK44 g₁ 34) (hs₁ : IsStandardLabeling g₁) (ha₁ : g₁ (0, 0) + g₁ (0, 1) = a₁)
    (hm₂ : IsC4FaceMagicK44 g₂ 34) (hs₂ : IsStandardLabeling g₂) (ha₂ : g₂ (0, 0) + g₂ (0, 1) = a₁)
    (hm₃ : IsC4FaceMagicK44 g₃ 34) (hs₃ : IsStandardLabeling g₃)
    (ha₃ : g₃ (0, 0) + g₃ (0, 1) = a₁) :
    (IsC4FaceMagicK44 x 34 ∧ IsStandardLabeling x ∧ edgeSumA1 x = a₁) ↔
      x = g₁ ∨ x = g₂ ∨ x = g₃ := by
  constructor
  · rintro ⟨hx, hstd, ha1⟩
    obtain ⟨hu, hv, hve, hp, hq, hvo, hxeq⟩ :=
      standard_grid_decomposition hx hstd ha1 (hpar hx ha1).1 (hpar hx ha1).2
    rcases hev _ hu _ hv hve with ⟨hu', hv'⟩ | ⟨hu', hv'⟩ | ⟨hu', hv'⟩
    · rw [hu'] at hvo; rw [hu', hv'] at hxeq
      obtain ⟨hp', hq'⟩ := hodd₁ _ hp _ hq hvo; rw [hp', hq'] at hxeq
      exact Or.inl (hxeq.trans (funext fun ⟨i, j⟩ ↦ hg₁ i j))
    · rw [hu'] at hvo; rw [hu', hv'] at hxeq
      obtain ⟨hp', hq'⟩ := hodd₂ _ hp _ hq hvo; rw [hp', hq'] at hxeq
      exact Or.inr (Or.inl (hxeq.trans (funext fun ⟨i, j⟩ ↦ hg₂ i j)))
    · rw [hu'] at hvo; rw [hu', hv'] at hxeq
      obtain ⟨hp', hq'⟩ := hodd₃ _ hp _ hq hvo; rw [hp', hq'] at hxeq
      exact Or.inr (Or.inr (hxeq.trans (funext fun ⟨i, j⟩ ↦ hg₃ i j)))
  · rintro (rfl | rfl | rfl)
    · exact ⟨hm₁, hs₁, by rw [edgeSumA1_def]; exact ha₁⟩
    · exact ⟨hm₂, hs₂, by rw [edgeSumA1_def]; exact ha₂⟩
    · exact ⟨hm₃, hs₃, by rw [edgeSumA1_def]; exact ha₃⟩

private lemma classify_three_std_val_iff {x : Fin 4 × Fin 4 → ℕ} {val a₁ : ℕ} {P : Prop}
    (h34 : (IsC4FaceMagicK44 x 34 ∧ IsStandardLabeling x ∧ edgeSumA1 x = a₁) ↔ P) :
    (IsC4FaceMagicK44 x val ∧ IsStandardLabeling x ∧ edgeSumA1 x = a₁) ↔ P ∧ val = 34 := by
  refine ⟨fun ⟨hx, hstd, ha1⟩ ↦ ?_, fun ⟨hp, hval⟩ ↦ ?_⟩
  · have hval := hx.eq_thirtyFour; subst hval; exact ⟨h34.mp ⟨hx, hstd, ha1⟩, rfl⟩
  · subst hval; exact h34.mpr hp

/-- First standard horizontally pairwise balanced $C_4$-face-magic labeling on $\mathcal{K}_{4,4}$
with `edgeSumA1 = 9` (`edgeSumA2 = 10`). -/
@[expose] def stdHorizA1Eq9_1 : Fin 4 × Fin 4 → ℕ
  | (0, 0) => 1  | (0, 1) => 8  | (0, 2) => 2  | (0, 3) => 7
  | (1, 0) => 16 | (1, 1) => 9  | (1, 2) => 15 | (1, 3) => 10
  | (2, 0) => 3  | (2, 1) => 6  | (2, 2) => 4  | (2, 3) => 5
  | (3, 0) => 14 | (3, 1) => 11 | (3, 2) => 13 | (3, 3) => 12

/-- Second standard horizontally pairwise balanced $C_4$-face-magic labeling on $\mathcal{K}_{4,4}$
with `edgeSumA1 = 9` (`edgeSumA2 = 11`). -/
@[expose] def stdHorizA1Eq9_2 : Fin 4 × Fin 4 → ℕ
  | (0, 0) => 1  | (0, 1) => 8  | (0, 2) => 3  | (0, 3) => 6
  | (1, 0) => 16 | (1, 1) => 9  | (1, 2) => 14 | (1, 3) => 11
  | (2, 0) => 2  | (2, 1) => 7  | (2, 2) => 4  | (2, 3) => 5
  | (3, 0) => 15 | (3, 1) => 10 | (3, 2) => 13 | (3, 3) => 12

/-- Third standard horizontally pairwise balanced $C_4$-face-magic labeling on $\mathcal{K}_{4,4}$
with `edgeSumA1 = 9` (`edgeSumA2 = 13`). -/
@[expose] def stdHorizA1Eq9_3 : Fin 4 × Fin 4 → ℕ
  | (0, 0) => 1  | (0, 1) => 8  | (0, 2) => 5  | (0, 3) => 4
  | (1, 0) => 16 | (1, 1) => 9  | (1, 2) => 12 | (1, 3) => 13
  | (2, 0) => 2  | (2, 1) => 7  | (2, 2) => 6  | (2, 3) => 3
  | (3, 0) => 15 | (3, 1) => 10 | (3, 2) => 11 | (3, 3) => 14

/-- `stdHorizA1Eq9_1` is $C_4$-face-magic on $\mathcal{K}_{4,4}$ with magic value `34`. -/
theorem isC4FaceMagicK44_stdHorizA1Eq9_1 : IsC4FaceMagicK44 stdHorizA1Eq9_1 34 :=
  isC4FaceMagicK44_iff.mpr ⟨⟨injective_of_forall_eq (by decide), by decide⟩, by decide, by decide⟩
/-- `stdHorizA1Eq9_1` is a standard labeling. -/
theorem isStandardLabeling_stdHorizA1Eq9_1 : IsStandardLabeling stdHorizA1Eq9_1 := by
  rw [isStandardLabeling_iff, isProperlySymmetrized_iff]; decide
/-- `stdHorizA1Eq9_1` is horizontally pairwise balanced for magic value `34`. -/
theorem isHorizontallyPairwiseBalanced_stdHorizA1Eq9_1 :
    IsHorizontallyPairwiseBalanced stdHorizA1Eq9_1 34 := by
  rw [isHorizontallyPairwiseBalanced_thirtyFour_iff]; decide

/-- `stdHorizA1Eq9_2` is $C_4$-face-magic on $\mathcal{K}_{4,4}$ with magic value `34`. -/
theorem isC4FaceMagicK44_stdHorizA1Eq9_2 : IsC4FaceMagicK44 stdHorizA1Eq9_2 34 :=
  isC4FaceMagicK44_iff.mpr ⟨⟨injective_of_forall_eq (by decide), by decide⟩, by decide, by decide⟩
/-- `stdHorizA1Eq9_2` is a standard labeling. -/
theorem isStandardLabeling_stdHorizA1Eq9_2 : IsStandardLabeling stdHorizA1Eq9_2 := by
  rw [isStandardLabeling_iff, isProperlySymmetrized_iff]; decide
/-- `stdHorizA1Eq9_2` is horizontally pairwise balanced for magic value `34`. -/
theorem isHorizontallyPairwiseBalanced_stdHorizA1Eq9_2 :
    IsHorizontallyPairwiseBalanced stdHorizA1Eq9_2 34 := by
  rw [isHorizontallyPairwiseBalanced_thirtyFour_iff]; decide

/-- `stdHorizA1Eq9_3` is $C_4$-face-magic on $\mathcal{K}_{4,4}$ with magic value `34`. -/
theorem isC4FaceMagicK44_stdHorizA1Eq9_3 : IsC4FaceMagicK44 stdHorizA1Eq9_3 34 :=
  isC4FaceMagicK44_iff.mpr ⟨⟨injective_of_forall_eq (by decide), by decide⟩, by decide, by decide⟩
/-- `stdHorizA1Eq9_3` is a standard labeling. -/
theorem isStandardLabeling_stdHorizA1Eq9_3 : IsStandardLabeling stdHorizA1Eq9_3 := by
  rw [isStandardLabeling_iff, isProperlySymmetrized_iff]; decide
/-- `stdHorizA1Eq9_3` is horizontally pairwise balanced for magic value `34`. -/
theorem isHorizontallyPairwiseBalanced_stdHorizA1Eq9_3 :
    IsHorizontallyPairwiseBalanced stdHorizA1Eq9_3 34 := by
  rw [isHorizontallyPairwiseBalanced_thirtyFour_iff]; decide

/-- Specialized `val = 34` classification of standard $C_4$-face-magic labelings on
$\mathcal{K}_{4,4}$ with `edgeSumA1 x = 9`. -/
theorem isStandard_edgeSumA1_eq_nine_thirtyFour_iff {x : Fin 4 × Fin 4 → ℕ} :
    (IsC4FaceMagicK44 x 34 ∧ IsStandardLabeling x ∧ edgeSumA1 x = 9) ↔
      x = stdHorizA1Eq9_1 ∨ x = stdHorizA1Eq9_2 ∨ x = stdHorizA1Eq9_3 :=
  classify_three_std_thirtyFour_iff 2 3 9 11 3 2 9 10 5 2 9 10 parity_sets_a1_eq_9
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    isC4FaceMagicK44_stdHorizA1Eq9_1 isStandardLabeling_stdHorizA1Eq9_1 rfl
    isC4FaceMagicK44_stdHorizA1Eq9_2 isStandardLabeling_stdHorizA1Eq9_2 rfl
    isC4FaceMagicK44_stdHorizA1Eq9_3 isStandardLabeling_stdHorizA1Eq9_3 rfl

/-- Complete classification of standard $C_4$-face-magic labelings on $\mathcal{K}_{4,4}$ with
`edgeSumA1 x = 9`. -/
theorem isStandard_edgeSumA1_eq_nine_iff {x : Fin 4 × Fin 4 → ℕ} {val : ℕ} :
    (IsC4FaceMagicK44 x val ∧ IsStandardLabeling x ∧ edgeSumA1 x = 9) ↔
      (x = stdHorizA1Eq9_1 ∨ x = stdHorizA1Eq9_2 ∨ x = stdHorizA1Eq9_3) ∧ val = 34 :=
  classify_three_std_val_iff isStandard_edgeSumA1_eq_nine_thirtyFour_iff

/-- First standard horizontally pairwise balanced $C_4$-face-magic labeling on $\mathcal{K}_{4,4}$
with `edgeSumA1 = 13` (`edgeSumA2 = 14`, with `(3, 2) ↦ 13`). -/
@[expose] def stdHorizA1Eq13_1 : Fin 4 × Fin 4 → ℕ
  | (0, 0) => 1  | (0, 1) => 12 | (0, 2) => 2  | (0, 3) => 11
  | (1, 0) => 16 | (1, 1) => 5  | (1, 2) => 15 | (1, 3) => 6
  | (2, 0) => 3  | (2, 1) => 10 | (2, 2) => 4  | (2, 3) => 9
  | (3, 0) => 14 | (3, 1) => 7  | (3, 2) => 13 | (3, 3) => 8

/-- Second standard horizontally pairwise balanced $C_4$-face-magic labeling on $\mathcal{K}_{4,4}$
with `edgeSumA1 = 13` (`edgeSumA2 = 15`). -/
@[expose] def stdHorizA1Eq13_2 : Fin 4 × Fin 4 → ℕ
  | (0, 0) => 1  | (0, 1) => 12 | (0, 2) => 3  | (0, 3) => 10
  | (1, 0) => 16 | (1, 1) => 5  | (1, 2) => 14 | (1, 3) => 7
  | (2, 0) => 2  | (2, 1) => 11 | (2, 2) => 4  | (2, 3) => 9
  | (3, 0) => 15 | (3, 1) => 6  | (3, 2) => 13 | (3, 3) => 8

/-- Third standard horizontally pairwise balanced $C_4$-face-magic labeling on $\mathcal{K}_{4,4}$
with `edgeSumA1 = 13` (`edgeSumA2 = 21`). -/
@[expose] def stdHorizA1Eq13_3 : Fin 4 × Fin 4 → ℕ
  | (0, 0) => 1  | (0, 1) => 12 | (0, 2) => 9  | (0, 3) => 4
  | (1, 0) => 16 | (1, 1) => 5  | (1, 2) => 8  | (1, 3) => 13
  | (2, 0) => 2  | (2, 1) => 11 | (2, 2) => 10 | (2, 3) => 3
  | (3, 0) => 15 | (3, 1) => 6  | (3, 2) => 7  | (3, 3) => 14

/-- `stdHorizA1Eq13_1` is $C_4$-face-magic on $\mathcal{K}_{4,4}$ with magic value `34`. -/
theorem isC4FaceMagicK44_stdHorizA1Eq13_1 : IsC4FaceMagicK44 stdHorizA1Eq13_1 34 :=
  isC4FaceMagicK44_iff.mpr ⟨⟨injective_of_forall_eq (by decide), by decide⟩, by decide, by decide⟩
/-- `stdHorizA1Eq13_1` is a standard labeling. -/
theorem isStandardLabeling_stdHorizA1Eq13_1 : IsStandardLabeling stdHorizA1Eq13_1 := by
  rw [isStandardLabeling_iff, isProperlySymmetrized_iff]; decide
/-- `stdHorizA1Eq13_1` is horizontally pairwise balanced for magic value `34`. -/
theorem isHorizontallyPairwiseBalanced_stdHorizA1Eq13_1 :
    IsHorizontallyPairwiseBalanced stdHorizA1Eq13_1 34 := by
  rw [isHorizontallyPairwiseBalanced_thirtyFour_iff]; decide

/-- `stdHorizA1Eq13_2` is $C_4$-face-magic on $\mathcal{K}_{4,4}$ with magic value `34`. -/
theorem isC4FaceMagicK44_stdHorizA1Eq13_2 : IsC4FaceMagicK44 stdHorizA1Eq13_2 34 :=
  isC4FaceMagicK44_iff.mpr ⟨⟨injective_of_forall_eq (by decide), by decide⟩, by decide, by decide⟩
/-- `stdHorizA1Eq13_2` is a standard labeling. -/
theorem isStandardLabeling_stdHorizA1Eq13_2 : IsStandardLabeling stdHorizA1Eq13_2 := by
  rw [isStandardLabeling_iff, isProperlySymmetrized_iff]; decide
/-- `stdHorizA1Eq13_2` is horizontally pairwise balanced for magic value `34`. -/
theorem isHorizontallyPairwiseBalanced_stdHorizA1Eq13_2 :
    IsHorizontallyPairwiseBalanced stdHorizA1Eq13_2 34 := by
  rw [isHorizontallyPairwiseBalanced_thirtyFour_iff]; decide

/-- `stdHorizA1Eq13_3` is $C_4$-face-magic on $\mathcal{K}_{4,4}$ with magic value `34`. -/
theorem isC4FaceMagicK44_stdHorizA1Eq13_3 : IsC4FaceMagicK44 stdHorizA1Eq13_3 34 :=
  isC4FaceMagicK44_iff.mpr ⟨⟨injective_of_forall_eq (by decide), by decide⟩, by decide, by decide⟩
/-- `stdHorizA1Eq13_3` is a standard labeling. -/
theorem isStandardLabeling_stdHorizA1Eq13_3 : IsStandardLabeling stdHorizA1Eq13_3 := by
  rw [isStandardLabeling_iff, isProperlySymmetrized_iff]; decide
/-- `stdHorizA1Eq13_3` is horizontally pairwise balanced for magic value `34`. -/
theorem isHorizontallyPairwiseBalanced_stdHorizA1Eq13_3 :
    IsHorizontallyPairwiseBalanced stdHorizA1Eq13_3 34 := by
  rw [isHorizontallyPairwiseBalanced_thirtyFour_iff]; decide

/-- Specialized `val = 34` classification of standard $C_4$-face-magic labelings on
$\mathcal{K}_{4,4}$ with `edgeSumA1 x = 13`. -/
theorem isStandard_edgeSumA1_eq_thirteen_thirtyFour_iff {x : Fin 4 × Fin 4 → ℕ} :
    (IsC4FaceMagicK44 x 34 ∧ IsStandardLabeling x ∧ edgeSumA1 x = 13) ↔
      x = stdHorizA1Eq13_1 ∨ x = stdHorizA1Eq13_2 ∨ x = stdHorizA1Eq13_3 :=
  classify_three_std_thirtyFour_iff 2 3 5 7 3 2 5 6 9 2 5 6 parity_sets_a1_eq_13
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    isC4FaceMagicK44_stdHorizA1Eq13_1 isStandardLabeling_stdHorizA1Eq13_1 rfl
    isC4FaceMagicK44_stdHorizA1Eq13_2 isStandardLabeling_stdHorizA1Eq13_2 rfl
    isC4FaceMagicK44_stdHorizA1Eq13_3 isStandardLabeling_stdHorizA1Eq13_3 rfl

/-- Complete classification of standard $C_4$-face-magic labelings on $\mathcal{K}_{4,4}$ with
`edgeSumA1 x = 13`. -/
theorem isStandard_edgeSumA1_eq_thirteen_iff {x : Fin 4 × Fin 4 → ℕ} {val : ℕ} :
    (IsC4FaceMagicK44 x val ∧ IsStandardLabeling x ∧ edgeSumA1 x = 13) ↔
      (x = stdHorizA1Eq13_1 ∨ x = stdHorizA1Eq13_2 ∨ x = stdHorizA1Eq13_3) ∧ val = 34 :=
  classify_three_std_val_iff isStandard_edgeSumA1_eq_thirteen_thirtyFour_iff

/-- First standard horizontally pairwise balanced $C_4$-face-magic labeling on $\mathcal{K}_{4,4}$
with `edgeSumA1 = 15` (`edgeSumA2 = 16`). -/
@[expose] def stdHorizA1Eq15_1 : Fin 4 × Fin 4 → ℕ
  | (0, 0) => 1  | (0, 1) => 14 | (0, 2) => 2  | (0, 3) => 13
  | (1, 0) => 16 | (1, 1) => 3  | (1, 2) => 15 | (1, 3) => 4
  | (2, 0) => 5  | (2, 1) => 10 | (2, 2) => 6  | (2, 3) => 9
  | (3, 0) => 12 | (3, 1) => 7  | (3, 2) => 11 | (3, 3) => 8

/-- Second standard horizontally pairwise balanced $C_4$-face-magic labeling on $\mathcal{K}_{4,4}$
with `edgeSumA1 = 15` (`edgeSumA2 = 19`). -/
@[expose] def stdHorizA1Eq15_2 : Fin 4 × Fin 4 → ℕ
  | (0, 0) => 1  | (0, 1) => 14 | (0, 2) => 5  | (0, 3) => 10
  | (1, 0) => 16 | (1, 1) => 3  | (1, 2) => 12 | (1, 3) => 7
  | (2, 0) => 2  | (2, 1) => 13 | (2, 2) => 6  | (2, 3) => 9
  | (3, 0) => 15 | (3, 1) => 4  | (3, 2) => 11 | (3, 3) => 8

/-- Third standard horizontally pairwise balanced $C_4$-face-magic labeling on $\mathcal{K}_{4,4}$
with `edgeSumA1 = 15` (`edgeSumA2 = 23`). -/
@[expose] def stdHorizA1Eq15_3 : Fin 4 × Fin 4 → ℕ
  | (0, 0) => 1  | (0, 1) => 14 | (0, 2) => 9  | (0, 3) => 6
  | (1, 0) => 16 | (1, 1) => 3  | (1, 2) => 8  | (1, 3) => 11
  | (2, 0) => 2  | (2, 1) => 13 | (2, 2) => 10 | (2, 3) => 5
  | (3, 0) => 15 | (3, 1) => 4  | (3, 2) => 7  | (3, 3) => 12

/-- `stdHorizA1Eq15_1` is $C_4$-face-magic on $\mathcal{K}_{4,4}$ with magic value `34`. -/
theorem isC4FaceMagicK44_stdHorizA1Eq15_1 : IsC4FaceMagicK44 stdHorizA1Eq15_1 34 :=
  isC4FaceMagicK44_iff.mpr ⟨⟨injective_of_forall_eq (by decide), by decide⟩, by decide, by decide⟩
/-- `stdHorizA1Eq15_1` is a standard labeling. -/
theorem isStandardLabeling_stdHorizA1Eq15_1 : IsStandardLabeling stdHorizA1Eq15_1 := by
  rw [isStandardLabeling_iff, isProperlySymmetrized_iff]; decide
/-- `stdHorizA1Eq15_1` is horizontally pairwise balanced for magic value `34`. -/
theorem isHorizontallyPairwiseBalanced_stdHorizA1Eq15_1 :
    IsHorizontallyPairwiseBalanced stdHorizA1Eq15_1 34 := by
  rw [isHorizontallyPairwiseBalanced_thirtyFour_iff]; decide

/-- `stdHorizA1Eq15_2` is $C_4$-face-magic on $\mathcal{K}_{4,4}$ with magic value `34`. -/
theorem isC4FaceMagicK44_stdHorizA1Eq15_2 : IsC4FaceMagicK44 stdHorizA1Eq15_2 34 :=
  isC4FaceMagicK44_iff.mpr ⟨⟨injective_of_forall_eq (by decide), by decide⟩, by decide, by decide⟩
/-- `stdHorizA1Eq15_2` is a standard labeling. -/
theorem isStandardLabeling_stdHorizA1Eq15_2 : IsStandardLabeling stdHorizA1Eq15_2 := by
  rw [isStandardLabeling_iff, isProperlySymmetrized_iff]; decide
/-- `stdHorizA1Eq15_2` is horizontally pairwise balanced for magic value `34`. -/
theorem isHorizontallyPairwiseBalanced_stdHorizA1Eq15_2 :
    IsHorizontallyPairwiseBalanced stdHorizA1Eq15_2 34 := by
  rw [isHorizontallyPairwiseBalanced_thirtyFour_iff]; decide

/-- `stdHorizA1Eq15_3` is $C_4$-face-magic on $\mathcal{K}_{4,4}$ with magic value `34`. -/
theorem isC4FaceMagicK44_stdHorizA1Eq15_3 : IsC4FaceMagicK44 stdHorizA1Eq15_3 34 :=
  isC4FaceMagicK44_iff.mpr ⟨⟨injective_of_forall_eq (by decide), by decide⟩, by decide, by decide⟩
/-- `stdHorizA1Eq15_3` is a standard labeling. -/
theorem isStandardLabeling_stdHorizA1Eq15_3 : IsStandardLabeling stdHorizA1Eq15_3 := by
  rw [isStandardLabeling_iff, isProperlySymmetrized_iff]; decide
/-- `stdHorizA1Eq15_3` is horizontally pairwise balanced for magic value `34`. -/
theorem isHorizontallyPairwiseBalanced_stdHorizA1Eq15_3 :
    IsHorizontallyPairwiseBalanced stdHorizA1Eq15_3 34 := by
  rw [isHorizontallyPairwiseBalanced_thirtyFour_iff]; decide

/-- Specialized `val = 34` classification of standard $C_4$-face-magic labelings on
$\mathcal{K}_{4,4}$ with `edgeSumA1 x = 15`. -/
theorem isStandard_edgeSumA1_eq_fifteen_thirtyFour_iff {x : Fin 4 × Fin 4 → ℕ} :
    (IsC4FaceMagicK44 x 34 ∧ IsStandardLabeling x ∧ edgeSumA1 x = 15) ↔
      x = stdHorizA1Eq15_1 ∨ x = stdHorizA1Eq15_2 ∨ x = stdHorizA1Eq15_3 :=
  classify_three_std_thirtyFour_iff 2 5 3 7 5 2 3 4 9 2 3 4 parity_sets_a1_eq_15
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    isC4FaceMagicK44_stdHorizA1Eq15_1 isStandardLabeling_stdHorizA1Eq15_1 rfl
    isC4FaceMagicK44_stdHorizA1Eq15_2 isStandardLabeling_stdHorizA1Eq15_2 rfl
    isC4FaceMagicK44_stdHorizA1Eq15_3 isStandardLabeling_stdHorizA1Eq15_3 rfl

/-- Complete classification of standard $C_4$-face-magic labelings on $\mathcal{K}_{4,4}$ with
`edgeSumA1 x = 15`. -/
theorem isStandard_edgeSumA1_eq_fifteen_iff {x : Fin 4 × Fin 4 → ℕ} {val : ℕ} :
    (IsC4FaceMagicK44 x val ∧ IsStandardLabeling x ∧ edgeSumA1 x = 15) ↔
      (x = stdHorizA1Eq15_1 ∨ x = stdHorizA1Eq15_2 ∨ x = stdHorizA1Eq15_3) ∧ val = 34 :=
  classify_three_std_val_iff isStandard_edgeSumA1_eq_fifteen_thirtyFour_iff

/-- First standard horizontally pairwise balanced $C_4$-face-magic labeling on $\mathcal{K}_{4,4}$
with `edgeSumA1 = 16` (`edgeSumA2 = 18`). -/
@[expose] def stdHorizA1Eq16_1 : Fin 4 × Fin 4 → ℕ
  | (0, 0) => 1  | (0, 1) => 15 | (0, 2) => 3  | (0, 3) => 13
  | (1, 0) => 16 | (1, 1) => 2  | (1, 2) => 14 | (1, 3) => 4
  | (2, 0) => 5  | (2, 1) => 11 | (2, 2) => 7  | (2, 3) => 9
  | (3, 0) => 12 | (3, 1) => 6  | (3, 2) => 10 | (3, 3) => 8

/-- Second standard horizontally pairwise balanced $C_4$-face-magic labeling on $\mathcal{K}_{4,4}$
with `edgeSumA1 = 16` (`edgeSumA2 = 20`, with `(3, 0) ↦ 14`). -/
@[expose] def stdHorizA1Eq16_2 : Fin 4 × Fin 4 → ℕ
  | (0, 0) => 1  | (0, 1) => 15 | (0, 2) => 5  | (0, 3) => 11
  | (1, 0) => 16 | (1, 1) => 2  | (1, 2) => 12 | (1, 3) => 6
  | (2, 0) => 3  | (2, 1) => 13 | (2, 2) => 7  | (2, 3) => 9
  | (3, 0) => 14 | (3, 1) => 4  | (3, 2) => 10 | (3, 3) => 8

/-- Third standard horizontally pairwise balanced $C_4$-face-magic labeling on $\mathcal{K}_{4,4}$
with `edgeSumA1 = 16` (`edgeSumA2 = 24`, with `(3, 0) ↦ 14`). -/
@[expose] def stdHorizA1Eq16_3 : Fin 4 × Fin 4 → ℕ
  | (0, 0) => 1  | (0, 1) => 15 | (0, 2) => 9  | (0, 3) => 7
  | (1, 0) => 16 | (1, 1) => 2  | (1, 2) => 8  | (1, 3) => 10
  | (2, 0) => 3  | (2, 1) => 13 | (2, 2) => 11 | (2, 3) => 5
  | (3, 0) => 14 | (3, 1) => 4  | (3, 2) => 6  | (3, 3) => 12

/-- `stdHorizA1Eq16_1` is $C_4$-face-magic on $\mathcal{K}_{4,4}$ with magic value `34`. -/
theorem isC4FaceMagicK44_stdHorizA1Eq16_1 : IsC4FaceMagicK44 stdHorizA1Eq16_1 34 :=
  isC4FaceMagicK44_iff.mpr ⟨⟨injective_of_forall_eq (by decide), by decide⟩, by decide, by decide⟩
/-- `stdHorizA1Eq16_1` is a standard labeling. -/
theorem isStandardLabeling_stdHorizA1Eq16_1 : IsStandardLabeling stdHorizA1Eq16_1 := by
  rw [isStandardLabeling_iff, isProperlySymmetrized_iff]; decide
/-- `stdHorizA1Eq16_1` is horizontally pairwise balanced for magic value `34`. -/
theorem isHorizontallyPairwiseBalanced_stdHorizA1Eq16_1 :
    IsHorizontallyPairwiseBalanced stdHorizA1Eq16_1 34 := by
  rw [isHorizontallyPairwiseBalanced_thirtyFour_iff]; decide

/-- `stdHorizA1Eq16_2` is $C_4$-face-magic on $\mathcal{K}_{4,4}$ with magic value `34`. -/
theorem isC4FaceMagicK44_stdHorizA1Eq16_2 : IsC4FaceMagicK44 stdHorizA1Eq16_2 34 :=
  isC4FaceMagicK44_iff.mpr ⟨⟨injective_of_forall_eq (by decide), by decide⟩, by decide, by decide⟩
/-- `stdHorizA1Eq16_2` is a standard labeling. -/
theorem isStandardLabeling_stdHorizA1Eq16_2 : IsStandardLabeling stdHorizA1Eq16_2 := by
  rw [isStandardLabeling_iff, isProperlySymmetrized_iff]; decide
/-- `stdHorizA1Eq16_2` is horizontally pairwise balanced for magic value `34`. -/
theorem isHorizontallyPairwiseBalanced_stdHorizA1Eq16_2 :
    IsHorizontallyPairwiseBalanced stdHorizA1Eq16_2 34 := by
  rw [isHorizontallyPairwiseBalanced_thirtyFour_iff]; decide

/-- `stdHorizA1Eq16_3` is $C_4$-face-magic on $\mathcal{K}_{4,4}$ with magic value `34`. -/
theorem isC4FaceMagicK44_stdHorizA1Eq16_3 : IsC4FaceMagicK44 stdHorizA1Eq16_3 34 :=
  isC4FaceMagicK44_iff.mpr ⟨⟨injective_of_forall_eq (by decide), by decide⟩, by decide, by decide⟩
/-- `stdHorizA1Eq16_3` is a standard labeling. -/
theorem isStandardLabeling_stdHorizA1Eq16_3 : IsStandardLabeling stdHorizA1Eq16_3 := by
  rw [isStandardLabeling_iff, isProperlySymmetrized_iff]; decide
/-- `stdHorizA1Eq16_3` is horizontally pairwise balanced for magic value `34`. -/
theorem isHorizontallyPairwiseBalanced_stdHorizA1Eq16_3 :
    IsHorizontallyPairwiseBalanced stdHorizA1Eq16_3 34 := by
  rw [isHorizontallyPairwiseBalanced_thirtyFour_iff]; decide

/-- Specialized `val = 34` classification of standard $C_4$-face-magic labelings on
$\mathcal{K}_{4,4}$ with `edgeSumA1 x = 16`. -/
theorem isStandard_edgeSumA1_eq_sixteen_thirtyFour_iff {x : Fin 4 × Fin 4 → ℕ} :
    (IsC4FaceMagicK44 x 34 ∧ IsStandardLabeling x ∧ edgeSumA1 x = 16) ↔
      x = stdHorizA1Eq16_1 ∨ x = stdHorizA1Eq16_2 ∨ x = stdHorizA1Eq16_3 :=
  classify_three_std_thirtyFour_iff 3 5 2 6 5 3 2 4 9 3 2 4 parity_sets_a1_eq_16
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    isC4FaceMagicK44_stdHorizA1Eq16_1 isStandardLabeling_stdHorizA1Eq16_1 rfl
    isC4FaceMagicK44_stdHorizA1Eq16_2 isStandardLabeling_stdHorizA1Eq16_2 rfl
    isC4FaceMagicK44_stdHorizA1Eq16_3 isStandardLabeling_stdHorizA1Eq16_3 rfl

/-- Complete classification of standard $C_4$-face-magic labelings on $\mathcal{K}_{4,4}$ with
`edgeSumA1 x = 16`. -/
theorem isStandard_edgeSumA1_eq_sixteen_iff {x : Fin 4 × Fin 4 → ℕ} {val : ℕ} :
    (IsC4FaceMagicK44 x val ∧ IsStandardLabeling x ∧ edgeSumA1 x = 16) ↔
      (x = stdHorizA1Eq16_1 ∨ x = stdHorizA1Eq16_2 ∨ x = stdHorizA1Eq16_3) ∧ val = 34 :=
  classify_three_std_val_iff isStandard_edgeSumA1_eq_sixteen_thirtyFour_iff

/-! ### 3. Counterexamples for Literal Typographical Grids -/

/-- Literal first `edgeSumA1 = 13` grid as printed in the source preprint with `(3, 2) ↦ 11`
duplicating `(0, 3) ↦ 11`. -/
@[expose] def fig20LiteralGrid1 : Fin 4 × Fin 4 → ℕ
  | (0, 0) => 1  | (0, 1) => 12 | (0, 2) => 2  | (0, 3) => 11
  | (1, 0) => 16 | (1, 1) => 5  | (1, 2) => 15 | (1, 3) => 6
  | (2, 0) => 3  | (2, 1) => 10 | (2, 2) => 4  | (2, 3) => 9
  | (3, 0) => 14 | (3, 1) => 7  | (3, 2) => 11 | (3, 3) => 8

/-- Literal second `edgeSumA1 = 16` grid as printed in the source preprint with `(3, 0) ↦ 15`
duplicating `(0, 1) ↦ 15`. -/
@[expose] def fig22LiteralGrid2 : Fin 4 × Fin 4 → ℕ
  | (0, 0) => 1  | (0, 1) => 15 | (0, 2) => 5  | (0, 3) => 11
  | (1, 0) => 16 | (1, 1) => 2  | (1, 2) => 12 | (1, 3) => 6
  | (2, 0) => 3  | (2, 1) => 13 | (2, 2) => 7  | (2, 3) => 9
  | (3, 0) => 15 | (3, 1) => 4  | (3, 2) => 10 | (3, 3) => 8

/-- Literal third `edgeSumA1 = 16` grid as printed in the source preprint with `(3, 0) ↦ 15`
duplicating `(0, 1) ↦ 15`. -/
@[expose] def fig22LiteralGrid3 : Fin 4 × Fin 4 → ℕ
  | (0, 0) => 1  | (0, 1) => 15 | (0, 2) => 9  | (0, 3) => 7
  | (1, 0) => 16 | (1, 1) => 2  | (1, 2) => 8  | (1, 3) => 10
  | (2, 0) => 3  | (2, 1) => 13 | (2, 2) => 11 | (2, 3) => 5
  | (3, 0) => 15 | (3, 1) => 4  | (3, 2) => 6  | (3, 3) => 12

/-- `fig20LiteralGrid1` is neither $C_4$-face-magic for any magic value nor horizontally pairwise
balanced for value `34`. -/
theorem not_isC4FaceMagicK44_fig20LiteralGrid1 :
    (∀ val, ¬ IsC4FaceMagicK44 fig20LiteralGrid1 val) ∧
      ¬ IsHorizontallyPairwiseBalanced fig20LiteralGrid1 34 := by
  refine ⟨fun val hx ↦ ?_, fun hhb ↦ ?_⟩
  · have hinj := (isC4FaceMagicK44_iff.mp hx).1.1
    have heq : fig20LiteralGrid1 (0, 3) = fig20LiteralGrid1 (3, 2) := rfl
    exact absurd (hinj heq) (by decide)
  · have h12 := (isHorizontallyPairwiseBalanced_thirtyFour_iff.mp hhb) 1 2
    revert h12; decide

/-- `fig22LiteralGrid2` is neither $C_4$-face-magic for any magic value nor horizontally pairwise
balanced for value `34`. -/
theorem not_isC4FaceMagicK44_fig22LiteralGrid2 :
    (∀ val, ¬ IsC4FaceMagicK44 fig22LiteralGrid2 val) ∧
      ¬ IsHorizontallyPairwiseBalanced fig22LiteralGrid2 34 := by
  refine ⟨fun val hx ↦ ?_, fun hhb ↦ ?_⟩
  · have hinj := (isC4FaceMagicK44_iff.mp hx).1.1
    have heq : fig22LiteralGrid2 (0, 1) = fig22LiteralGrid2 (3, 0) := rfl
    exact absurd (hinj heq) (by decide)
  · have h10 := (isHorizontallyPairwiseBalanced_thirtyFour_iff.mp hhb) 1 0
    revert h10; decide

/-- `fig22LiteralGrid3` is neither $C_4$-face-magic for any magic value nor horizontally pairwise
balanced for value `34`. -/
theorem not_isC4FaceMagicK44_fig22LiteralGrid3 :
    (∀ val, ¬ IsC4FaceMagicK44 fig22LiteralGrid3 val) ∧
      ¬ IsHorizontallyPairwiseBalanced fig22LiteralGrid3 34 := by
  refine ⟨fun val hx ↦ ?_, fun hhb ↦ ?_⟩
  · have hinj := (isC4FaceMagicK44_iff.mp hx).1.1
    have heq : fig22LiteralGrid3 (0, 1) = fig22LiteralGrid3 (3, 0) := rfl
    exact absurd (hinj heq) (by decide)
  · have h10 := (isHorizontallyPairwiseBalanced_thirtyFour_iff.mp hhb) 1 0
    revert h10; decide

/-! ### 4. Binary-Power Parameterization of Horizontally Balanced Standard Labelings -/

/-- The 4-element finite set `{1, 2, 4, 8}` of binary powers parameterizing standard horizontally
pairwise balanced $C_4$-face-magic labelings on $\mathcal{K}_{4,4}$. -/
@[expose] def binaryPowers : Finset ℕ := {1, 2, 4, 8}

/-- Definitional unfolding of `binaryPowers`. -/
theorem binaryPowers_def : binaryPowers = ({1, 2, 4, 8} : Finset ℕ) := rfl

/-- Complementary binary-power set `{1, 2, 4, 8} \ {d₁, d₂}`. -/
@[expose] def binaryRem (d₁ d₂ : ℕ) : Finset ℕ := binaryPowers \ {d₁, d₂}

/-- Definitional unfolding of `binaryRem`. -/
theorem binaryRem_def (d₁ d₂ : ℕ) : binaryRem d₁ d₂ = binaryPowers \ {d₁, d₂} := rfl

/-- For any `d₁ ∈ binaryPowers` and `d₂ ∈ binaryPowers \ {d₁}`, the remaining set
`binaryRem d₁ d₂` is nonempty. -/
theorem binaryRem_nonempty {d₁ d₂ : ℕ} (hd₁ : d₁ ∈ binaryPowers)
    (hd₂ : d₂ ∈ binaryPowers \ {d₁}) : (binaryRem d₁ d₂).Nonempty := by
  have hdec : ∀ a ∈ binaryPowers, ∀ b ∈ binaryPowers \ {a}, 0 < (binaryRem a b).card := by decide
  exact Finset.card_pos.mp (hdec d₁ hd₁ d₂ hd₂)

/-- Raw grid template on $\mathcal{K}_{4,4}$ expressed in terms of four parameters
`(d₁, d₂, d₃, d₄)`. -/
@[expose] def schemeOneGrid (d₁ d₂ d₃ d₄ : ℕ) : Fin 4 × Fin 4 → ℕ
  | (0, 0) => 1                  | (0, 1) => 1 + d₂ + d₃ + d₄
  | (0, 2) => 1 + d₂             | (0, 3) => 1 + d₃ + d₄
  | (1, 0) => 16                 | (1, 1) => 1 + d₁
  | (1, 2) => 1 + d₁ + d₃ + d₄   | (1, 3) => 1 + d₁ + d₂
  | (2, 0) => 1 + d₃             | (2, 1) => 1 + d₂ + d₄
  | (2, 2) => 1 + d₂ + d₃        | (2, 3) => 1 + d₄
  | (3, 0) => 1 + d₁ + d₂ + d₄   | (3, 1) => 1 + d₁ + d₃
  | (3, 2) => 1 + d₁ + d₄        | (3, 3) => 1 + d₁ + d₂ + d₃

/-- Standard horizontally pairwise balanced $C_4$-face-magic labeling on $\mathcal{K}_{4,4}$
associated to `d₁ ∈ binaryPowers` and `d₂ ∈ binaryPowers \ {d₁}`, with `d₃ = min(binaryRem d₁ d₂)`
and `d₄ = max(binaryRem d₁ d₂)`. -/
@[expose] def schemeOneLabeling (d₁ d₂ : ℕ) (hd₁ : d₁ ∈ binaryPowers)
    (hd₂ : d₂ ∈ binaryPowers \ {d₁}) : Fin 4 × Fin 4 → ℕ :=
  schemeOneGrid d₁ d₂ ((binaryRem d₁ d₂).min' (binaryRem_nonempty hd₁ hd₂))
    ((binaryRem d₁ d₂).max' (binaryRem_nonempty hd₁ hd₂))

/-- Definitional unfolding of `schemeOneLabeling`. -/
theorem schemeOneLabeling_def (d₁ d₂ : ℕ) (hd₁ : d₁ ∈ binaryPowers)
    (hd₂ : d₂ ∈ binaryPowers \ {d₁}) :
    schemeOneLabeling d₁ d₂ hd₁ hd₂ =
      schemeOneGrid d₁ d₂ ((binaryRem d₁ d₂).min' (binaryRem_nonempty hd₁ hd₂))
        ((binaryRem d₁ d₂).max' (binaryRem_nonempty hd₁ hd₂)) := rfl

private lemma schemeOneLabeling_eq_of_min_max {d₁ d₂ d₃ d₄ : ℕ}
    (hd₁ : d₁ ∈ binaryPowers) (hd₂ : d₂ ∈ binaryPowers \ {d₁})
    (hmin : (binaryRem d₁ d₂).min' (binaryRem_nonempty hd₁ hd₂) = d₃)
    (hmax : (binaryRem d₁ d₂).max' (binaryRem_nonempty hd₁ hd₂) = d₄)
    {g : Fin 4 × Fin 4 → ℕ} (hg : ∀ i j : Fin 4, schemeOneGrid d₁ d₂ d₃ d₄ (i, j) = g (i, j)) :
    schemeOneLabeling d₁ d₂ hd₁ hd₂ = g := by
  rw [schemeOneLabeling_def, hmin, hmax]; ext ⟨i, j⟩; exact hg i j

private lemma schemeOne_8_1_eq :
    schemeOneLabeling 8 1 (by decide) (by decide) = stdHorizA1Eq9_1 :=
  schemeOneLabeling_eq_of_min_max _ _ (d₃ := 2) (d₄ := 4) (by decide) (by decide) (by decide)
private lemma schemeOne_8_2_eq :
    schemeOneLabeling 8 2 (by decide) (by decide) = stdHorizA1Eq9_2 :=
  schemeOneLabeling_eq_of_min_max _ _ (d₃ := 1) (d₄ := 4) (by decide) (by decide) (by decide)
private lemma schemeOne_8_4_eq :
    schemeOneLabeling 8 4 (by decide) (by decide) = stdHorizA1Eq9_3 :=
  schemeOneLabeling_eq_of_min_max _ _ (d₃ := 1) (d₄ := 2) (by decide) (by decide) (by decide)
private lemma schemeOne_4_1_eq :
    schemeOneLabeling 4 1 (by decide) (by decide) = stdHorizA1Eq13_1 :=
  schemeOneLabeling_eq_of_min_max _ _ (d₃ := 2) (d₄ := 8) (by decide) (by decide) (by decide)
private lemma schemeOne_4_2_eq :
    schemeOneLabeling 4 2 (by decide) (by decide) = stdHorizA1Eq13_2 :=
  schemeOneLabeling_eq_of_min_max _ _ (d₃ := 1) (d₄ := 8) (by decide) (by decide) (by decide)
private lemma schemeOne_4_8_eq :
    schemeOneLabeling 4 8 (by decide) (by decide) = stdHorizA1Eq13_3 :=
  schemeOneLabeling_eq_of_min_max _ _ (d₃ := 1) (d₄ := 2) (by decide) (by decide) (by decide)
private lemma schemeOne_2_1_eq :
    schemeOneLabeling 2 1 (by decide) (by decide) = stdHorizA1Eq15_1 :=
  schemeOneLabeling_eq_of_min_max _ _ (d₃ := 4) (d₄ := 8) (by decide) (by decide) (by decide)
private lemma schemeOne_2_4_eq :
    schemeOneLabeling 2 4 (by decide) (by decide) = stdHorizA1Eq15_2 :=
  schemeOneLabeling_eq_of_min_max _ _ (d₃ := 1) (d₄ := 8) (by decide) (by decide) (by decide)
private lemma schemeOne_2_8_eq :
    schemeOneLabeling 2 8 (by decide) (by decide) = stdHorizA1Eq15_3 :=
  schemeOneLabeling_eq_of_min_max _ _ (d₃ := 1) (d₄ := 4) (by decide) (by decide) (by decide)
private lemma schemeOne_1_2_eq :
    schemeOneLabeling 1 2 (by decide) (by decide) = stdHorizA1Eq16_1 :=
  schemeOneLabeling_eq_of_min_max _ _ (d₃ := 4) (d₄ := 8) (by decide) (by decide) (by decide)
private lemma schemeOne_1_4_eq :
    schemeOneLabeling 1 4 (by decide) (by decide) = stdHorizA1Eq16_2 :=
  schemeOneLabeling_eq_of_min_max _ _ (d₃ := 2) (d₄ := 8) (by decide) (by decide) (by decide)
private lemma schemeOne_1_8_eq :
    schemeOneLabeling 1 8 (by decide) (by decide) = stdHorizA1Eq16_3 :=
  schemeOneLabeling_eq_of_min_max _ _ (d₃ := 2) (d₄ := 4) (by decide) (by decide) (by decide)

/-- On any standard $C_4$-face-magic labeling `x` on $\mathcal{K}_{4,4}$, `edgeSumA1 x ≠ 17` holds
if and only if `x` is horizontally pairwise balanced. -/
theorem isStandard_edgeSumA1_ne_seventeen_iff_horizontallyBalanced {x : Fin 4 × Fin 4 → ℕ}
    {val : ℕ} (hx : IsC4FaceMagicK44 x val) (hstd : IsStandardLabeling x) :
    edgeSumA1 x ≠ 17 ↔ IsHorizontallyPairwiseBalanced x val := by
  have hval := hx.eq_thirtyFour; subst hval
  have hps : IsProperlySymmetrized x := (isStandardLabeling_iff.mp hstd).1
  constructor
  · intro hne17
    have hperm := edgeSumA1_mem_permissible hx hps
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hperm
    rcases hperm with ha9 | ha13 | ha15 | ha16 | ha17
    · rcases isStandard_edgeSumA1_eq_nine_thirtyFour_iff.mp ⟨hx, hstd, ha9⟩ with rfl | rfl | rfl
      exacts [isHorizontallyPairwiseBalanced_stdHorizA1Eq9_1,
        isHorizontallyPairwiseBalanced_stdHorizA1Eq9_2,
        isHorizontallyPairwiseBalanced_stdHorizA1Eq9_3]
    · rcases isStandard_edgeSumA1_eq_thirteen_thirtyFour_iff.mp ⟨hx, hstd, ha13⟩ with
        rfl | rfl | rfl
      exacts [isHorizontallyPairwiseBalanced_stdHorizA1Eq13_1,
        isHorizontallyPairwiseBalanced_stdHorizA1Eq13_2,
        isHorizontallyPairwiseBalanced_stdHorizA1Eq13_3]
    · rcases isStandard_edgeSumA1_eq_fifteen_thirtyFour_iff.mp ⟨hx, hstd, ha15⟩ with
        rfl | rfl | rfl
      exacts [isHorizontallyPairwiseBalanced_stdHorizA1Eq15_1,
        isHorizontallyPairwiseBalanced_stdHorizA1Eq15_2,
        isHorizontallyPairwiseBalanced_stdHorizA1Eq15_3]
    · rcases isStandard_edgeSumA1_eq_sixteen_thirtyFour_iff.mp ⟨hx, hstd, ha16⟩ with
        rfl | rfl | rfl
      exacts [isHorizontallyPairwiseBalanced_stdHorizA1Eq16_1,
        isHorizontallyPairwiseBalanced_stdHorizA1Eq16_2,
        isHorizontallyPairwiseBalanced_stdHorizA1Eq16_3]
    · exact absurd ha17 hne17
  · intro hhb ha17
    have hinj := (isC4FaceMagicK44_iff.mp hx).1.1
    have h00 : x (0, 0) = 1 := (isProperlySymmetrized_iff.mp hps).1
    have hh00 : x (0, 0) + x (1, 0) = 17 :=
      (isHorizontallyPairwiseBalanced_thirtyFour_iff.mp hhb) 0 0
    rw [edgeSumA1_def] at ha17
    have heq : x (0, 1) = x (1, 0) := by omega
    exact absurd (hinj heq) (by decide)

/-- A labeling `x` on $\mathcal{K}_{4,4}$ is a standard horizontally pairwise balanced
$C_4$-face-magic labeling with magic value `34` if and only if `x = schemeOneLabeling d₁ d₂ hd₁ hd₂`
for some `d₁ ∈ binaryPowers` and `d₂ ∈ binaryPowers \ {d₁}`. -/
theorem isStandard_horizontallyBalanced_iff_schemeOne {x : Fin 4 × Fin 4 → ℕ} :
    (IsC4FaceMagicK44 x 34 ∧ IsStandardLabeling x ∧ IsHorizontallyPairwiseBalanced x 34) ↔
      ∃ (d₁ : ℕ) (hd₁ : d₁ ∈ binaryPowers) (d₂ : ℕ) (hd₂ : d₂ ∈ binaryPowers \ {d₁}),
        x = schemeOneLabeling d₁ d₂ hd₁ hd₂ := by
  constructor
  · rintro ⟨hx, hstd, hhb⟩
    have hps : IsProperlySymmetrized x := (isStandardLabeling_iff.mp hstd).1
    have hne17 : edgeSumA1 x ≠ 17 :=
      (isStandard_edgeSumA1_ne_seventeen_iff_horizontallyBalanced hx hstd).mpr hhb
    have hperm := edgeSumA1_mem_permissible hx hps
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hperm
    rcases hperm with ha9 | ha13 | ha15 | ha16 | ha17
    · rcases isStandard_edgeSumA1_eq_nine_thirtyFour_iff.mp ⟨hx, hstd, ha9⟩ with rfl | rfl | rfl
      · exact ⟨8, by decide, 1, by decide, schemeOne_8_1_eq.symm⟩
      · exact ⟨8, by decide, 2, by decide, schemeOne_8_2_eq.symm⟩
      · exact ⟨8, by decide, 4, by decide, schemeOne_8_4_eq.symm⟩
    · rcases isStandard_edgeSumA1_eq_thirteen_thirtyFour_iff.mp ⟨hx, hstd, ha13⟩ with
        rfl | rfl | rfl
      · exact ⟨4, by decide, 1, by decide, schemeOne_4_1_eq.symm⟩
      · exact ⟨4, by decide, 2, by decide, schemeOne_4_2_eq.symm⟩
      · exact ⟨4, by decide, 8, by decide, schemeOne_4_8_eq.symm⟩
    · rcases isStandard_edgeSumA1_eq_fifteen_thirtyFour_iff.mp ⟨hx, hstd, ha15⟩ with
        rfl | rfl | rfl
      · exact ⟨2, by decide, 1, by decide, schemeOne_2_1_eq.symm⟩
      · exact ⟨2, by decide, 4, by decide, schemeOne_2_4_eq.symm⟩
      · exact ⟨2, by decide, 8, by decide, schemeOne_2_8_eq.symm⟩
    · rcases isStandard_edgeSumA1_eq_sixteen_thirtyFour_iff.mp ⟨hx, hstd, ha16⟩ with
        rfl | rfl | rfl
      · exact ⟨1, by decide, 2, by decide, schemeOne_1_2_eq.symm⟩
      · exact ⟨1, by decide, 4, by decide, schemeOne_1_4_eq.symm⟩
      · exact ⟨1, by decide, 8, by decide, schemeOne_1_8_eq.symm⟩
    · exact absurd ha17 hne17
  · rintro ⟨d₁, hd₁, d₂, hd₂, rfl⟩
    have hcases : ∀ a ∈ binaryPowers, ∀ b ∈ binaryPowers \ {a},
        (a = 8 ∧ b = 1) ∨ (a = 8 ∧ b = 2) ∨ (a = 8 ∧ b = 4) ∨
        (a = 4 ∧ b = 1) ∨ (a = 4 ∧ b = 2) ∨ (a = 4 ∧ b = 8) ∨
        (a = 2 ∧ b = 1) ∨ (a = 2 ∧ b = 4) ∨ (a = 2 ∧ b = 8) ∨
        (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 4) ∨ (a = 1 ∧ b = 8) := by decide
    rcases hcases d₁ hd₁ d₂ hd₂ with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [schemeOne_8_1_eq]; exact ⟨isC4FaceMagicK44_stdHorizA1Eq9_1,
        isStandardLabeling_stdHorizA1Eq9_1, isHorizontallyPairwiseBalanced_stdHorizA1Eq9_1⟩
    · rw [schemeOne_8_2_eq]; exact ⟨isC4FaceMagicK44_stdHorizA1Eq9_2,
        isStandardLabeling_stdHorizA1Eq9_2, isHorizontallyPairwiseBalanced_stdHorizA1Eq9_2⟩
    · rw [schemeOne_8_4_eq]; exact ⟨isC4FaceMagicK44_stdHorizA1Eq9_3,
        isStandardLabeling_stdHorizA1Eq9_3, isHorizontallyPairwiseBalanced_stdHorizA1Eq9_3⟩
    · rw [schemeOne_4_1_eq]; exact ⟨isC4FaceMagicK44_stdHorizA1Eq13_1,
        isStandardLabeling_stdHorizA1Eq13_1, isHorizontallyPairwiseBalanced_stdHorizA1Eq13_1⟩
    · rw [schemeOne_4_2_eq]; exact ⟨isC4FaceMagicK44_stdHorizA1Eq13_2,
        isStandardLabeling_stdHorizA1Eq13_2, isHorizontallyPairwiseBalanced_stdHorizA1Eq13_2⟩
    · rw [schemeOne_4_8_eq]; exact ⟨isC4FaceMagicK44_stdHorizA1Eq13_3,
        isStandardLabeling_stdHorizA1Eq13_3, isHorizontallyPairwiseBalanced_stdHorizA1Eq13_3⟩
    · rw [schemeOne_2_1_eq]; exact ⟨isC4FaceMagicK44_stdHorizA1Eq15_1,
        isStandardLabeling_stdHorizA1Eq15_1, isHorizontallyPairwiseBalanced_stdHorizA1Eq15_1⟩
    · rw [schemeOne_2_4_eq]; exact ⟨isC4FaceMagicK44_stdHorizA1Eq15_2,
        isStandardLabeling_stdHorizA1Eq15_2, isHorizontallyPairwiseBalanced_stdHorizA1Eq15_2⟩
    · rw [schemeOne_2_8_eq]; exact ⟨isC4FaceMagicK44_stdHorizA1Eq15_3,
        isStandardLabeling_stdHorizA1Eq15_3, isHorizontallyPairwiseBalanced_stdHorizA1Eq15_3⟩
    · rw [schemeOne_1_2_eq]; exact ⟨isC4FaceMagicK44_stdHorizA1Eq16_1,
        isStandardLabeling_stdHorizA1Eq16_1, isHorizontallyPairwiseBalanced_stdHorizA1Eq16_1⟩
    · rw [schemeOne_1_4_eq]; exact ⟨isC4FaceMagicK44_stdHorizA1Eq16_2,
        isStandardLabeling_stdHorizA1Eq16_2, isHorizontallyPairwiseBalanced_stdHorizA1Eq16_2⟩
    · rw [schemeOne_1_8_eq]; exact ⟨isC4FaceMagicK44_stdHorizA1Eq16_3,
        isStandardLabeling_stdHorizA1Eq16_3, isHorizontallyPairwiseBalanced_stdHorizA1Eq16_3⟩

/-- Injectivity characterization of `schemeOneLabeling`: two binary-power parameter pairs produce
the same labeling if and only if their ordered pairs `(d₁, d₂)` are equal. -/
theorem schemeOneLabeling_eq_iff {d₁ d₂ d₁' d₂' : ℕ}
    (hd₁ : d₁ ∈ binaryPowers) (hd₂ : d₂ ∈ binaryPowers \ {d₁})
    (hd₁' : d₁' ∈ binaryPowers) (hd₂' : d₂' ∈ binaryPowers \ {d₁'}) :
    schemeOneLabeling d₁ d₂ hd₁ hd₂ = schemeOneLabeling d₁' d₂' hd₁' hd₂' ↔
      d₁ = d₁' ∧ d₂ = d₂' := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by subst h1 h2; rfl⟩
  have h11 : 1 + d₁ = 1 + d₁' := congr_fun h (1, 1)
  have h02 : 1 + d₂ = 1 + d₂' := congr_fun h (0, 2)
  omega

private lemma mem_sdiff_of_mem_offDiag {s : Finset ℕ} {d₁ d₂ : ℕ}
    (hp : (d₁, d₂) ∈ s.offDiag) : d₁ ∈ s ∧ d₂ ∈ s \ {d₁} :=
  ⟨(Finset.mem_offDiag.mp hp).1,
   Finset.mem_sdiff.mpr ⟨(Finset.mem_offDiag.mp hp).2.1,
     Finset.notMem_singleton.mpr (Finset.mem_offDiag.mp hp).2.2.symm⟩⟩

/-- There are exactly `12` standard horizontally pairwise balanced $C_4$-face-magic labelings on
$\mathcal{K}_{4,4}$ with magic value `34`. -/
theorem natCard_standard_horizontallyBalanced :
    Nat.card {x : Fin 4 × Fin 4 → ℕ //
      IsC4FaceMagicK44 x 34 ∧ IsStandardLabeling x ∧ IsHorizontallyPairwiseBalanced x 34} =
      12 := by
  let toStd : ↥binaryPowers.offDiag →
      {x : Fin 4 × Fin 4 → ℕ //
        IsC4FaceMagicK44 x 34 ∧ IsStandardLabeling x ∧ IsHorizontallyPairwiseBalanced x 34} :=
    fun p ↦
      ⟨schemeOneLabeling p.1.1 p.1.2 (mem_sdiff_of_mem_offDiag p.2).1
        (mem_sdiff_of_mem_offDiag p.2).2,
       isStandard_horizontallyBalanced_iff_schemeOne.mpr
        ⟨p.1.1, (mem_sdiff_of_mem_offDiag p.2).1, p.1.2, (mem_sdiff_of_mem_offDiag p.2).2, rfl⟩⟩
  have hinj : Function.Injective toStd := by
    rintro ⟨⟨d₁, d₂⟩, hp⟩ ⟨⟨d₁', d₂'⟩, hp'⟩ h
    have hval : schemeOneLabeling d₁ d₂ (mem_sdiff_of_mem_offDiag hp).1
        (mem_sdiff_of_mem_offDiag hp).2 =
      schemeOneLabeling d₁' d₂' (mem_sdiff_of_mem_offDiag hp').1
        (mem_sdiff_of_mem_offDiag hp').2 := congrArg Subtype.val h
    obtain ⟨h1, h2⟩ :=
      (schemeOneLabeling_eq_iff (mem_sdiff_of_mem_offDiag hp).1 (mem_sdiff_of_mem_offDiag hp).2
        (mem_sdiff_of_mem_offDiag hp').1 (mem_sdiff_of_mem_offDiag hp').2).mp hval
    exact Subtype.ext (Prod.ext h1 h2)
  have hsurj : Function.Surjective toStd := by
    rintro ⟨x, hx⟩
    obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := isStandard_horizontallyBalanced_iff_schemeOne.mp hx
    obtain ⟨hd₂_mem, hd₂_ne⟩ := Finset.mem_sdiff.mp hd₂
    have hp : (d₁, d₂) ∈ binaryPowers.offDiag :=
      Finset.mem_offDiag.mpr ⟨hd₁, hd₂_mem, (Finset.notMem_singleton.mp hd₂_ne).symm⟩
    exact ⟨⟨(d₁, d₂), hp⟩, Subtype.ext rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective toStd ⟨hinj, hsurj⟩),
    Nat.card_eq_fintype_card, Fintype.card_coe]
  decide

end Papers.arxiv_2606_06817
