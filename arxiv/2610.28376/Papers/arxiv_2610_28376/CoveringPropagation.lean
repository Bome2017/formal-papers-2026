module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ville Salo, Ingrid Vukusic, Charlie Wilson,
   "Avoiding abelian squares with three colours in the continuous setting", arXiv:2610.28376,
   https://arxiv.org/abs/2610.28376. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28376.CoveringSteps
public import Papers.arxiv_2610_28376.UnmodifiedIntervals
public import Papers.arxiv_2610_28376.DeltaSeries

/-!
# Uncovering Strategy, Witness Propagation, and Single-Step Square Localization

This module builds the reusable propagation engine connecting Subsections 4.5–4.8 under standard
Lean axioms:

- Uncovering of overlapped type-$\mathrm{a}$ square areas (`rem:uncover`:
  `rem_uncover_left`, `rem_uncover_right`).
- Preservation of a uniform `ValidWit` margin $\delta / 4$ and lower bound
  $\ell_{\min}(g') \ge \delta / 4$ across type-$\mathrm{a}$ and type-$\mathrm{b}$
  modifications (`validWit_step_typeA`, `validWit_step_typeBl`, `validWit_step_typeBr`).
- Boundary containment across admissible pairs (`left_boundary_subset_prev`,
  `right_boundary_subset_next`) and one-step localization of abelian squares
  (`step_contains_abelianSquare_typeA`, `step_contains_abelianSquare_typeBl`,
  `step_contains_abelianSquare_typeBr`).

## Main declarations

- `Papers.«arxiv-2610.28376».IsAdmissibleCovering.exists_typeBl_of_overlaps_typeA_left`,
  `Papers.«arxiv-2610.28376».IsAdmissibleCovering.exists_typeBr_of_overlaps_typeA_right`,
  `Papers.«arxiv-2610.28376».rem_uncover_left`, `Papers.«arxiv-2610.28376».rem_uncover_right`.
- `Papers.«arxiv-2610.28376».validWit_step_typeA`,
  `Papers.«arxiv-2610.28376».validWit_step_typeBl`,
  `Papers.«arxiv-2610.28376».validWit_step_typeBr`.
- `Papers.«arxiv-2610.28376».left_boundary_subset_prev`,
  `Papers.«arxiv-2610.28376».right_boundary_subset_next`.
- `Papers.«arxiv-2610.28376».step_contains_abelianSquare_typeA`,
  `Papers.«arxiv-2610.28376».step_contains_abelianSquare_typeBl`,
  `Papers.«arxiv-2610.28376».step_contains_abelianSquare_typeBr`.

## Source correspondence

- `abelianSquares3colours_2026_10_16.tex` (`arXiv:2610.28376v1`), Subsections 4.5–4.7
  (`rem:uncover`, `lem:well-def`, `thm:constr-0-1-works`).

-/

public section

namespace Papers.arxiv_2610_28376

open Function MeasureTheory Set
open scoped ENNReal

/-! ### List endpoint helpers and uncovering strategy (`rem:uncover`) -/

@[simp]
theorem replaceAt3_getElem_zero {S : List SquareArea} {j : ℕ} (hj1 : 1 ≤ j) (hj : j < S.length)
    (J1 J2 J3 : SquareArea) :
    (replaceAt3 S j J1 J2 J3)[0]'(by rw [replaceAt3_length hj]; omega) =
      S[0]'(by omega) :=
  replaceAt3_getElem_lt hj1 hj J1 J2 J3

theorem replaceAt3_getElem_last {S : List SquareArea} {j : ℕ} (hj : j < S.length)
    (hj_lt : j + 1 < S.length) (J1 J2 J3 : SquareArea) :
    (replaceAt3 S j J1 J2 J3)[(replaceAt3 S j J1 J2 J3).length - 1]'(by
      rw [replaceAt3_length hj]; omega) = S[S.length - 1]'(by omega) := by
  have h1 : (replaceAt3 S j J1 J2 J3).length - 1 = S.length + 1 := by
    rw [replaceAt3_length hj]; omega
  simp only [h1]
  rw [replaceAt3_getElem_ge hj (by omega) (by omega)]
  simp only [show S.length + 1 - 2 = S.length - 1 by omega]

private lemma admissibleOverlap_right_typeA {I₁ I₂ : SquareArea} (ha : AdmissibleOverlap I₁ I₂)
    (hk2 : I₂.kind = .typeA) : IsBlAOverlap I₁ I₂ := by
  rw [admissibleOverlap_def] at ha
  rcases ha with h1 | h2 | h3 | h4
  · exact h1
  · exact absurd (hk2 ▸ h2.isTypeBr_right) SquareAreaKind.not_isTypeBr_typeA
  · exact absurd (hk2 ▸ h3.isTypeBl_right) SquareAreaKind.not_isTypeBl_typeA
  · exact absurd (hk2 ▸ h4.isTypeBr_right) SquareAreaKind.not_isTypeBr_typeA

private lemma admissibleOverlap_left_typeA {I₁ I₂ : SquareArea} (ha : AdmissibleOverlap I₁ I₂)
    (hk1 : I₁.kind = .typeA) : IsABrOverlap I₁ I₂ := by
  rw [admissibleOverlap_def] at ha
  rcases ha with h1 | h2 | h3 | h4
  · exact absurd (hk1 ▸ h1.isTypeBl_left) SquareAreaKind.not_isTypeBl_typeA
  · exact h2
  · exact absurd (hk1 ▸ h3.isTypeBl_left) SquareAreaKind.not_isTypeBl_typeA
  · exact absurd (hk1 ▸ h4.isTypeBr_left) SquareAreaKind.not_isTypeBr_typeA

private lemma admissibleOverlap_right_typeBl {I₁ I₂ : SquareArea} {r : ℝ}
    (ha : AdmissibleOverlap I₁ I₂) (hk2 : I₂.kind = .typeBl r) : IsBlBlOverlap I₁ I₂ := by
  rw [admissibleOverlap_def] at ha
  rcases ha with h1 | h2 | h3 | h4
  · exact absurd (h1.kind_right.symm.trans hk2) (by intro h; cases h)
  · exact absurd (hk2 ▸ h2.isTypeBr_right) (SquareAreaKind.not_isTypeBr_typeBl r)
  · exact h3
  · exact absurd (hk2 ▸ h4.isTypeBr_right) (SquareAreaKind.not_isTypeBr_typeBl r)

private lemma admissibleOverlap_left_typeBl {I₁ I₂ : SquareArea} {r : ℝ}
    (ha : AdmissibleOverlap I₁ I₂) (hk1 : I₁.kind = .typeBl r) :
    IsBlAOverlap I₁ I₂ ∨ IsBlBlOverlap I₁ I₂ := by
  rw [admissibleOverlap_def] at ha
  rcases ha with h1 | h2 | h3 | h4
  · exact Or.inl h1
  · exact absurd (h2.kind_left.symm.trans hk1) (by intro h; cases h)
  · exact Or.inr h3
  · exact absurd (hk1 ▸ h4.isTypeBr_left) (SquareAreaKind.not_isTypeBr_typeBl r)

private lemma admissibleOverlap_right_typeBr {I₁ I₂ : SquareArea} {r : ℝ}
    (ha : AdmissibleOverlap I₁ I₂) (hk2 : I₂.kind = .typeBr r) :
    IsABrOverlap I₁ I₂ ∨ IsBrBrOverlap I₁ I₂ := by
  rw [admissibleOverlap_def] at ha
  rcases ha with h1 | h2 | h3 | h4
  · exact absurd (h1.kind_right.symm.trans hk2) (by intro h; cases h)
  · exact Or.inl h2
  · exact absurd (hk2 ▸ h3.isTypeBl_right) (SquareAreaKind.not_isTypeBl_typeBr r)
  · exact Or.inr h4

private lemma admissibleOverlap_left_typeBr {I₁ I₂ : SquareArea} {r : ℝ}
    (ha : AdmissibleOverlap I₁ I₂) (hk1 : I₁.kind = .typeBr r) : IsBrBrOverlap I₁ I₂ := by
  rw [admissibleOverlap_def] at ha
  rcases ha with h1 | h2 | h3 | h4
  · exact absurd (hk1 ▸ h1.isTypeBl_left) (SquareAreaKind.not_isTypeBl_typeBr r)
  · exact absurd (h2.kind_left.symm.trans hk1) (by intro h; cases h)
  · exact absurd (hk1 ▸ h3.isTypeBl_left) (SquareAreaKind.not_isTypeBl_typeBr r)
  · exact h4

private lemma overlapFree_of_typeA_typeA {I₁ I₂ : SquareArea} (hp : AdmissiblePair I₁ I₂)
    (hk1 : I₁.kind = .typeA) (hk2 : I₂.kind = .typeA) : OverlapFree I₁ I₂ := by
  rw [admissiblePair_def] at hp
  rcases hp with hf | ha
  · exact hf
  · exact absurd (hk1 ▸ (admissibleOverlap_right_typeA ha hk2).isTypeBl_left)
      SquareAreaKind.not_isTypeBl_typeA

/-- If a type-$\mathrm{a}$ square area $I_j$ overlaps with $I_{j-1}$, then $2 \le j$ and
$I_{j-1}$ has type $\mathrm{b}^{\mathrm{left}}$ (`rem:uncover`). -/
theorem IsAdmissibleCovering.exists_typeBl_of_overlaps_typeA_left {g : ℝ → Colour}
    {S : List SquareArea} (hS : IsAdmissibleCovering g S) {j : ℕ} (hj1 : 1 ≤ j)
    (hj : j < S.length) (hk : (S[j]'hj).kind = .typeA)
    (ho : Overlaps (S[j - 1]'(by omega)) (S[j]'hj)) :
    2 ≤ j ∧ ∃ r, (S[j - 1]'(by omega)).kind = .typeBl r := by
  have hadm := (hS.pair (j - 1) (by omega)).admissibleOverlap_of_overlaps
    (by simpa [show j - 1 + 1 = j by omega] using ho)
  have hbla := admissibleOverlap_right_typeA hadm
    (by simpa [show j - 1 + 1 = j by omega] using hk)
  rw [isBlAOverlap_def] at hbla
  rcases hbla with ⟨r, hk1, -⟩
  have hj2 : 2 ≤ j := by
    by_contra hlt
    have hj0 : j - 1 = 0 := by omega
    have hhead := hS.head_kind
    simp only [← hj0] at hhead
    rw [hhead] at hk1
    cases hk1
  exact ⟨hj2, r, hk1⟩

/-- If a type-$\mathrm{a}$ square area $I_j$ overlaps with $I_{j+1}$, then
$j + 2 < S.\mathrm{length}$ and $I_{j+1}$ has type $\mathrm{b}^{\mathrm{right}}$
(`rem:uncover`). -/
theorem IsAdmissibleCovering.exists_typeBr_of_overlaps_typeA_right {g : ℝ → Colour}
    {S : List SquareArea} (hS : IsAdmissibleCovering g S) {j : ℕ} (hj_lt : j + 1 < S.length)
    (hk : (S[j]'(by omega)).kind = .typeA)
    (ho : Overlaps (S[j]'(by omega)) (S[j + 1]'hj_lt)) :
    j + 2 < S.length ∧ ∃ r, (S[j + 1]'hj_lt).kind = .typeBr r := by
  have hadm := (hS.pair j hj_lt).admissibleOverlap_of_overlaps ho
  have habr := admissibleOverlap_left_typeA hadm hk
  rw [isABrOverlap_def] at habr
  rcases habr with ⟨r, _, hk2, -⟩
  have hj2 : j + 2 < S.length := by
    by_contra hlt
    have hlast : j + 1 = S.length - 1 := by omega
    have hlk := hS.last_kind
    simp only [← hlast] at hlk
    rw [hlk] at hk2
    cases hk2
  exact ⟨hj2, r, hk2⟩

/-- **Remark (`rem:uncover`, left uncovering)**: Modifying $I_{j-1}$
(type $\mathrm{b}^{\mathrm{left}}$) leaves $I_j$ (type $\mathrm{a}$) shifted to index $j + 2$
and overlap-free on its left, while preserving any right overlap-freeness with $I_{j+1}$ at index
$j + 3$. -/
theorem rem_uncover_left {g : ℝ → Colour} {S : List SquareArea} {j : ℕ} {r δ : ℝ}
    (hS : IsAdmissibleCovering g S) (hj2 : 2 ≤ j) (hj_lt : j + 1 < S.length)
    (hkj : (S[j]'(by omega)).kind = .typeA)
    (hk_prev : (S[j - 1]'(by omega)).kind = .typeBl r)
    (hδ_pos : 0 < δ) (hδ_lmin : ENNReal.ofReal (3 * δ / 2) < lmin g) :
    let I := S[j - 1]'(by omega)
    let g' := typeBlMod g I.x I.y r I.cX δ
    let S' := replaceAt3 S (j - 1)
      (typeBlNewJa1 I.x I.y r I.cX I.cY I.cZ)
      (typeBlNewJb I.x I.y r I.cX I.cY I.cZ δ)
      (typeBlNewJa2 I.x I.y r I.cX I.cY I.cZ δ)
    IsAdmissibleCovering g' S' ∧
      (S'[j + 2]'(by rw [replaceAt3_length (by omega)]; omega)) = S[j]'(by omega) ∧
      OverlapFree (S'[j + 1]'(by rw [replaceAt3_length (by omega)]; omega))
        (S'[j + 2]'(by rw [replaceAt3_length (by omega)]; omega)) ∧
      (OverlapFree (S[j]'(by omega)) (S[j + 1]'hj_lt) →
        OverlapFree (S'[j + 2]'(by rw [replaceAt3_length (by omega)]; omega))
          (S'[j + 3]'(by rw [replaceAt3_length (by omega)]; omega))) := by
  intro I g' S'
  have hS' : IsAdmissibleCovering g' S' :=
    lem_B_step_admissible_left hS (by omega) (by omega) hk_prev hδ_pos hδ_lmin
  have hidx1 : j - 1 + 2 = j + 1 := by omega
  have hidx2 : j + 2 - 2 = j := by omega
  have hs_j1 : (S'[j + 1]'(by rw [replaceAt3_length (by omega)]; omega)) =
      typeBlNewJa2 I.x I.y r I.cX I.cY I.cZ δ := by
    simp only [S', ← hidx1]
    exact replaceAt3_getElem_add_two (by omega) _ _ _
  have hs_j2 : (S'[j + 2]'(by rw [replaceAt3_length (by omega)]; omega)) = S[j]'(by omega) := by
    simp only [S']
    rw [replaceAt3_getElem_ge (by omega) (by omega) (by omega)]
    simp only [hidx2]
  have hs_j3 : (S'[j + 3]'(by rw [replaceAt3_length (by omega)]; omega)) = S[j + 1]'hj_lt := by
    simp only [S']
    rw [replaceAt3_getElem_ge (by omega) (by omega) (by omega)]
    simp only [show j + 3 - 2 = j + 1 by omega]
  refine ⟨hS', hs_j2, ?_, fun hfree ↦ ?_⟩
  · have hp := hS'.pair (j + 1) (by rw [replaceAt3_length (by omega)]; omega)
    refine overlapFree_of_typeA_typeA hp ?_ ?_
    · rw [hs_j1, typeBlNewJa2_kind]
    · rw [hs_j2, hkj]
  · rwa [hs_j2, hs_j3]

/-- **Remark (`rem:uncover`, right uncovering)**: Modifying $I_{j+1}$
(type $\mathrm{b}^{\mathrm{right}}$) keeps $I_j$ (type $\mathrm{a}$) at index $j$ and
overlap-free on its right, while preserving any left overlap-freeness with $I_{j-1}$ at index
$j - 1$. -/
theorem rem_uncover_right {g : ℝ → Colour} {S : List SquareArea} {j : ℕ} {r δ : ℝ}
    (hS : IsAdmissibleCovering g S) (hj1 : 1 ≤ j) (hj2 : j + 2 < S.length)
    (hkj : (S[j]'(by omega)).kind = .typeA)
    (hk_next : (S[j + 1]'(by omega)).kind = .typeBr r)
    (hδ_pos : 0 < δ) (hδ_lmin : ENNReal.ofReal (3 * δ / 2) < lmin g) :
    let I := S[j + 1]'(by omega)
    let g' := typeBrMod g I.x I.y r I.cX δ
    let S' := replaceAt3 S (j + 1)
      (typeBrNewJa2 I.x I.y r I.cX I.cY I.cZ δ)
      (typeBrNewJb I.x I.y r I.cX I.cY I.cZ δ)
      (typeBrNewJa1 I.x I.y r I.cX I.cY I.cZ)
    IsAdmissibleCovering g' S' ∧
      (S'[j]'(by rw [replaceAt3_length (by omega)]; omega)) = S[j]'(by omega) ∧
      OverlapFree (S'[j]'(by rw [replaceAt3_length (by omega)]; omega))
        (S'[j + 1]'(by rw [replaceAt3_length (by omega)]; omega)) ∧
      (OverlapFree (S[j - 1]'(by omega)) (S[j]'(by omega)) →
        OverlapFree (S'[j - 1]'(by rw [replaceAt3_length (by omega)]; omega))
          (S'[j]'(by rw [replaceAt3_length (by omega)]; omega))) := by
  intro I g' S'
  have hS' : IsAdmissibleCovering g' S' :=
    lem_B_step_admissible_right hS (by omega) hj2 hk_next hδ_pos hδ_lmin
  have hs_prev : (S'[j - 1]'(by rw [replaceAt3_length (by omega)]; omega)) =
      S[j - 1]'(by omega) :=
    replaceAt3_getElem_lt (by omega) (by omega) _ _ _
  have hs_j : (S'[j]'(by rw [replaceAt3_length (by omega)]; omega)) = S[j]'(by omega) :=
    replaceAt3_getElem_lt (by omega) (by omega) _ _ _
  have hs_j1 : (S'[j + 1]'(by rw [replaceAt3_length (by omega)]; omega)) =
      typeBrNewJa2 I.x I.y r I.cX I.cY I.cZ δ :=
    replaceAt3_getElem_eq (by omega) _ _ _
  refine ⟨hS', hs_j, ?_, fun hfree ↦ ?_⟩
  · have hp := hS'.pair j (by rw [replaceAt3_length (by omega)]; omega)
    refine overlapFree_of_typeA_typeA hp ?_ ?_
    · rw [hs_j, hkj]
    · rw [hs_j1, typeBrNewJa2_kind]
  · rwa [hs_prev, hs_j]

/-! ### Uniform $\delta / 4$ witness margin and $\ell_{\min}$ preservation -/

private lemma validWit_of_congr_outside_mod {g g' : ℝ → Colour} {a b ε₀ μ : ℝ} {K : SquareArea}
    (hw : K.ValidWit g ε₀) (hμ_pos : 0 < μ) (hμ_le : μ ≤ ε₀)
    (hcongr : ∀ t, t < a ∨ b ≤ t → g' t = g t) (hdisj : K.y + μ ≤ a ∨ b ≤ K.x - μ) :
    K.ValidWit g' μ := by
  refine (hw.mono hμ_pos hμ_le).congr_Ico fun t ht ↦ hcongr t ?_
  rcases hdisj with hy | hx
  · exact Or.inl (ht.2.trans_le hy)
  · exact Or.inr (hx.trans ht.1)

private lemma validWit_replaceAt3 {g g' : ℝ → Colour} {S : List SquareArea} {j : ℕ} {ε₀ μ : ℝ}
    (hS : IsAdmissibleCovering g S) (hj1 : 1 ≤ j) (hj_lt : j + 1 < S.length)
    (hwit : ∀ K ∈ S, K.ValidWit g ε₀) (hμ_pos : 0 < μ) (hμ_le : μ ≤ ε₀)
    {a b : ℝ} (hcongr : ∀ t, t < a ∨ b ≤ t → g' t = g t)
    (hleft : (S[j - 1]'(by omega)).y + μ ≤ a) (hright : b + μ ≤ (S[j + 1]'hj_lt).x)
    {J1 J2 J3 : SquareArea} (hv1 : J1.ValidWit g' μ) (hv2 : J2.ValidWit g' μ)
    (hv3 : J3.ValidWit g' μ) :
    ∀ K ∈ replaceAt3 S j J1 J2 J3, K.ValidWit g' μ := by
  intro K hK
  rw [mem_replaceAt3_iff (by omega)] at hK
  rcases hK with rfl | rfl | rfl | ⟨k, hk, hne, rfl⟩
  exacts [hv1, hv2, hv3, validWit_of_congr_outside_mod (hwit _ (List.getElem_mem hk)) hμ_pos hμ_le
    hcongr (by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · left; linarith [hS.y_mono (i := k) (k := j - 1) (by omega) (by omega)]
      · right; linarith [hS.x_mono (i := j + 1) (k := k) (by omega) hk])]

/-- After a type-$\mathrm{a}$ step with $0 < \delta$ and
$9\delta/2 \le \varepsilon_0 \le \ell_{\min}(g)$, every square area in $S'$ has witness margin
$\delta / 4$ and $\ell_{\min}(g') = \delta / 4$. -/
theorem validWit_step_typeA {g : ℝ → Colour} {S : List SquareArea} {j : ℕ} {ε₀ δ : ℝ}
    (hS : IsAdmissibleCovering g S) (hj1 : 1 ≤ j) (hj_lt : j + 1 < S.length)
    (hkind : (S[j]'(by omega)).kind = .typeA)
    (hfreeL : OverlapFree (S[j - 1]'(by omega)) (S[j]'(by omega)))
    (hfreeR : OverlapFree (S[j]'(by omega)) (S[j + 1]'hj_lt))
    (hwit : ∀ K ∈ S, K.ValidWit g ε₀) (hlmin : ENNReal.ofReal ε₀ ≤ lmin g)
    (hδ_pos : 0 < δ) (hδ_bound : 9 * δ / 2 ≤ ε₀) :
    let I := S[j]'(by omega)
    let g' := typeAMod g I.x I.y I.cX I.cZ δ
    let S' := replaceAt3 S j
      (typeANewJb1 I.x I.y I.cX I.cY I.cZ δ)
      (typeANewJb2 I.x I.y I.cX I.cY I.cZ δ)
      (typeANewJa I.x I.y I.cX I.cY I.cZ δ)
    (∀ K ∈ S', K.ValidWit g' (δ / 4)) ∧ lmin g' = ENNReal.ofReal (δ / 4) := by
  intro I g' S'
  have hI : I.ValidWit g ε₀ := hwit I (List.getElem_mem (by omega))
  rw [SquareArea.validWit_def, hkind] at hI
  have hlen : ε₀ ≤ I.y - I.x :=
    (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hI.lt.le)).mp (hlmin.trans hI.lmin_le_length)
  have hcongr : ∀ t, t < I.x + (I.y - I.x) / 3 - δ / 2 ∨
      I.x + (I.y - I.x) / 3 + δ / 2 ≤ t → g' t = g t := by
    rintro t (ht | ht); exacts [typeAMod_eq_self_of_lt ht, typeAMod_eq_self_of_le ht]
  have hfreeL' := (overlapFree_def _ _).mp hfreeL
  have hfreeR' := (overlapFree_def _ _).mp hfreeR
  obtain ⟨hv1, hv2, hv3⟩ := typeAMod_newAreas_validWit hI hδ_pos (by linarith) (by linarith)
  refine ⟨validWit_replaceAt3 hS hj1 hj_lt hwit (by linarith) (by linarith) hcongr
    (by linarith [hfreeL'.2.1]) (by linarith [hfreeR'.2.1]) hv1 hv2 hv3,
    lmin_typeAMod hI hδ_pos ((ENNReal.ofReal_le_ofReal (by linarith)).trans hlmin)⟩

private lemma not_typeBl_of_overlapFree {g : ℝ → Colour} {S : List SquareArea}
    (hS : IsAdmissibleCovering g S) {i : ℕ} (hi : i + 1 < S.length)
    (hfree : OverlapFree (S[i]'(by omega)) (S[i + 1]'hi)) :
    ¬ (S[i]'(by omega)).kind.isTypeBl := fun hbl ↦
  let ⟨_, ho⟩ := hS.bl_overlaps (by omega) hbl
  hfree.not_overlaps ho

private lemma not_typeBr_of_overlapFree {g : ℝ → Colour} {S : List SquareArea}
    (hS : IsAdmissibleCovering g S) {i : ℕ} (hi : i + 1 < S.length)
    (hfree : OverlapFree (S[i]'(by omega)) (S[i + 1]'hi)) :
    ¬ (S[i + 1]'hi).kind.isTypeBr := fun hbr ↦
  let ⟨_, ho⟩ := hS.br_overlaps hi hbr
  hfree.not_overlaps ho

private lemma typeBl_prev_bound {g : ℝ → Colour} {S : List SquareArea} {j : ℕ} {r ε₀ : ℝ}
    (hS : IsAdmissibleCovering g S) (hj1 : 1 ≤ j) (hj_lt : j + 1 < S.length)
    (hkind : (S[j]'(by omega)).kind = .typeBl r)
    (hwit : ∀ K ∈ S, K.ValidWit g ε₀) :
    let I := S[j]'(by omega)
    let P := S[j - 1]'(by omega)
    P.y ≤ I.x + r ∧
      (¬ P.kind.isTypeBl → P.y = I.x) ∧
      (∀ r₁, P.kind = .typeBl r₁ → P.y - r₁ = I.x ∧ P.y + ε₀ ≤ I.x + r) := by
  intro I P
  have hI_val : I.ValidWit g ε₀ := hwit I (List.getElem_mem (by omega))
  have hI := hI_val; rw [SquareArea.validWit_def, hkind] at hI
  have hp : AdmissiblePair P I := by
    simpa [show j - 1 + 1 = j by omega] using hS.pair (j - 1) (by omega)
  rw [admissiblePair_def] at hp
  rcases hp with hf | ha
  · refine ⟨by rw [overlapFree_def] at hf; linarith [hf.2.1, hI.r_pos],
      fun _ ↦ ((overlapFree_def _ _).mp hf).2.1.symm, fun r₁ hk1 ↦ ?_⟩
    exfalso
    exact not_typeBl_of_overlapFree hS (i := j - 1) (by omega)
      (by simpa [show j - 1 + 1 = j by omega] using hf)
      (by rw [hk1]; exact SquareAreaKind.isTypeBl_typeBl r₁)
  · have h3 := admissibleOverlap_right_typeBl ha hkind
    have h3' := h3
    rw [isBlBlOverlap_def] at h3
    rcases h3 with ⟨r₁, r₂, hk1, hk2, -, -, -, -, hmid, -⟩
    have hr2 : r₂ = r := SquareAreaKind.typeBl.inj (hk2.symm.trans hkind)
    subst r₂
    have hle := h3'.end_add_eps_le hk1 hkind (hwit P (List.getElem_mem (by omega))) hI_val
    refine ⟨by linarith [hI_val.eps_pos],
      fun hn ↦ absurd (hk1 ▸ SquareAreaKind.isTypeBl_typeBl r₁) hn, fun r₁' hk1' ↦ ?_⟩
    have hr1' : r₁' = r₁ := SquareAreaKind.typeBl.inj (hk1'.symm.trans hk1)
    subst r₁'
    exact ⟨hmid, hle⟩

private lemma typeBl_next_x_eq {g : ℝ → Colour} {S : List SquareArea} {j : ℕ} {r : ℝ}
    (hS : IsAdmissibleCovering g S) (hj_lt : j + 1 < S.length)
    (hkind : (S[j]'(by omega)).kind = .typeBl r) :
    (S[j]'(by omega)).y - r = (S[j + 1]'hj_lt).x ∧
      ¬ (S[j + 1]'hj_lt).kind.isTypeBr := by
  obtain ⟨_, ho⟩ := hS.bl_overlaps (i := j) (by omega)
    (by rw [hkind]; exact SquareAreaKind.isTypeBl_typeBl r)
  have hadm := (hS.pair j hj_lt).admissibleOverlap_of_overlaps ho
  rcases admissibleOverlap_left_typeBl hadm hkind with h1 | h3
  · rw [isBlAOverlap_def] at h1; rcases h1 with ⟨r₁, hk1, hk2, _, _, _, _, hmid, -⟩
    have hr1 : r₁ = r := SquareAreaKind.typeBl.inj (hk1.symm.trans hkind)
    subst r₁
    exact ⟨hmid, by rw [hk2]; exact SquareAreaKind.not_isTypeBr_typeA⟩
  · rw [isBlBlOverlap_def] at h3; rcases h3 with ⟨r₁, r₂, hk1, hk2, _, _, _, _, hmid, -⟩
    have hr1 : r₁ = r := SquareAreaKind.typeBl.inj (hk1.symm.trans hkind)
    subst r₁
    exact ⟨hmid, by rw [hk2]; exact SquareAreaKind.not_isTypeBr_typeBl r₂⟩

/-- After a type-$\mathrm{b}^{\mathrm{left}}$ step with $0 < \delta$ and
$9\delta/2 \le \varepsilon_0 \le \ell_{\min}(g)$, every square area in $S'$ has witness margin
$\delta / 4$ and $\ell_{\min}(g') = \delta$. -/
theorem validWit_step_typeBl {g : ℝ → Colour} {S : List SquareArea} {j : ℕ} {r ε₀ δ : ℝ}
    (hS : IsAdmissibleCovering g S) (hj1 : 1 ≤ j) (hj_lt : j + 1 < S.length)
    (hkind : (S[j]'(by omega)).kind = .typeBl r)
    (hwit : ∀ K ∈ S, K.ValidWit g ε₀) (hlmin : ENNReal.ofReal ε₀ ≤ lmin g)
    (hδ_pos : 0 < δ) (hδ_bound : 9 * δ / 2 ≤ ε₀) :
    let I := S[j]'(by omega)
    let g' := typeBlMod g I.x I.y r I.cX δ
    let S' := replaceAt3 S j
      (typeBlNewJa1 I.x I.y r I.cX I.cY I.cZ)
      (typeBlNewJb I.x I.y r I.cX I.cY I.cZ δ)
      (typeBlNewJa2 I.x I.y r I.cX I.cY I.cZ δ)
    (∀ K ∈ S', K.ValidWit g' (δ / 4)) ∧ lmin g' = ENNReal.ofReal δ := by
  intro I g' S'
  have hI_val : I.ValidWit g ε₀ := hwit I (List.getElem_mem (by omega))
  have hI := hI_val; rw [SquareArea.validWit_def, hkind] at hI
  have hr_ge : ε₀ ≤ r :=
    (ENNReal.ofReal_le_ofReal_iff hI.r_pos.le).mp (hlmin.trans hI.lmin_le_r)
  have hinner : ε₀ ≤ (I.y - r) - (I.x + r) :=
    (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hI.u_lt_v.le)).mp (hlmin.trans hI.lmin_le_inner)
  have hprev_y_le := (typeBl_prev_bound hS hj1 hj_lt hkind hwit).1
  have hnext_x_eq := (typeBl_next_x_eq hS hj_lt hkind).1
  let u := I.x + r; let v := I.y - r; let p := u + (v - u) / 3
  have hcongr : ∀ t, t < p - δ / 2 ∨ p + δ / 2 ≤ t → g' t = g t := by
    rintro t (ht | ht); exacts [typeBlMod_eq_self_of_lt ht, typeBlMod_eq_self_of_le ht]
  obtain ⟨hv1, hv2, hv3⟩ := typeBlMod_newAreas_validWit (μ := δ / 4) hI hδ_pos (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  refine ⟨validWit_replaceAt3 hS hj1 hj_lt hwit (by linarith) (by linarith) hcongr
    (by dsimp only [p, u, v]; linarith) (by dsimp only [p, u, v]; linarith) hv1 hv2 hv3,
    lmin_typeBlMod hI hδ_pos ((ENNReal.ofReal_le_ofReal (by linarith)).trans hlmin)⟩

private lemma typeBr_prev_y_eq {g : ℝ → Colour} {S : List SquareArea} {j : ℕ} {r : ℝ}
    (hS : IsAdmissibleCovering g S) (hj1 : 1 ≤ j) (hj_lt : j + 1 < S.length)
    (hkind : (S[j]'(by omega)).kind = .typeBr r) :
    (S[j - 1]'(by omega)).y = (S[j]'(by omega)).x + r ∧
      ¬ (S[j - 1]'(by omega)).kind.isTypeBl := by
  obtain ⟨_, ho⟩ := hS.br_overlaps (i := j) (by omega)
    (by rw [hkind]; exact SquareAreaKind.isTypeBr_typeBr r)
  have ho' : Overlaps (S[j - 1]'(by omega)) (S[j]'(by omega)) := by
    simpa [show j - 1 + 1 = j by omega] using ho
  have hadm := (hS.pair (j - 1) (by omega)).admissibleOverlap_of_overlaps
    (by simpa [show j - 1 + 1 = j by omega] using ho')
  have hk' : (S[j - 1 + 1]'(by omega)).kind = .typeBr r := by
    simpa [show j - 1 + 1 = j by omega] using hkind
  rcases admissibleOverlap_right_typeBr hadm hk' with h2 | h4
  · rw [isABrOverlap_def] at h2; rcases h2 with ⟨r₂, hk1, hk2, _, _, _, _, _, hmid, -⟩
    have hr2 : r₂ = r := SquareAreaKind.typeBr.inj (hk2.symm.trans hk')
    subst r₂
    exact ⟨by simpa [show j - 1 + 1 = j by omega] using hmid,
      by rw [hk1]; exact SquareAreaKind.not_isTypeBl_typeA⟩
  · rw [isBrBrOverlap_def] at h4; rcases h4 with ⟨r₁, r₂, hk1, hk2, _, _, _, _, _, hmid, -⟩
    have hr2 : r₂ = r := SquareAreaKind.typeBr.inj (hk2.symm.trans hk')
    subst r₂
    exact ⟨by simpa [show j - 1 + 1 = j by omega] using hmid,
      by rw [hk1]; exact SquareAreaKind.not_isTypeBl_typeBr r₁⟩

private lemma typeBr_next_bound {g : ℝ → Colour} {S : List SquareArea} {j : ℕ} {r ε₀ : ℝ}
    (hS : IsAdmissibleCovering g S) (hj_lt : j + 1 < S.length)
    (hkind : (S[j]'(by omega)).kind = .typeBr r)
    (hwit : ∀ K ∈ S, K.ValidWit g ε₀) :
    let I := S[j]'(by omega)
    let N := S[j + 1]'hj_lt
    I.y - r ≤ N.x ∧
      (¬ N.kind.isTypeBr → N.x = I.y) ∧
      (∀ r₂, N.kind = .typeBr r₂ → I.y = N.x + r₂ ∧ I.y - r ≤ N.x - ε₀) := by
  intro I N
  have hI_val : I.ValidWit g ε₀ := hwit I (List.getElem_mem (by omega))
  have hI := hI_val; rw [SquareArea.validWit_def, hkind] at hI
  have hp := hS.pair j hj_lt
  rw [admissiblePair_def] at hp
  rcases hp with hf | ha
  · refine ⟨by rw [overlapFree_def] at hf; linarith [hf.2.1, hI.r_pos],
      fun _ ↦ ((overlapFree_def _ _).mp hf).2.1, fun r₂ hk2 ↦ ?_⟩
    exfalso
    exact not_typeBr_of_overlapFree hS hj_lt hf
      (by rw [hk2]; exact SquareAreaKind.isTypeBr_typeBr r₂)
  · have h4 := admissibleOverlap_left_typeBr ha hkind
    have h4' := h4
    rw [isBrBrOverlap_def] at h4
    rcases h4 with ⟨r₁, r₂, hk1, hk2, -, -, -, -, -, hmid, -⟩
    have hr1 : r₁ = r := SquareAreaKind.typeBr.inj (hk1.symm.trans hkind)
    subst r₁
    have hle := h4'.sub_r_le_sub_eps hk1 hk2 hI_val (hwit N (List.getElem_mem hj_lt))
    refine ⟨by linarith [hI_val.eps_pos],
      fun hn ↦ absurd (hk2 ▸ SquareAreaKind.isTypeBr_typeBr r₂) hn, fun r₂' hk2' ↦ ?_⟩
    have hr2' : r₂' = r₂ := SquareAreaKind.typeBr.inj (hk2'.symm.trans hk2)
    subst r₂'
    exact ⟨hmid, hle⟩

/-- After a type-$\mathrm{b}^{\mathrm{right}}$ step with $0 < \delta$ and
$9\delta/2 \le \varepsilon_0 \le \ell_{\min}(g)$, every square area in $S'$ has witness margin
$\delta / 4$ and $\ell_{\min}(g') = \delta$. -/
theorem validWit_step_typeBr {g : ℝ → Colour} {S : List SquareArea} {j : ℕ} {r ε₀ δ : ℝ}
    (hS : IsAdmissibleCovering g S) (hj1 : 1 ≤ j) (hj_lt : j + 1 < S.length)
    (hkind : (S[j]'(by omega)).kind = .typeBr r)
    (hwit : ∀ K ∈ S, K.ValidWit g ε₀) (hlmin : ENNReal.ofReal ε₀ ≤ lmin g)
    (hδ_pos : 0 < δ) (hδ_bound : 9 * δ / 2 ≤ ε₀) :
    let I := S[j]'(by omega)
    let g' := typeBrMod g I.x I.y r I.cX δ
    let S' := replaceAt3 S j
      (typeBrNewJa2 I.x I.y r I.cX I.cY I.cZ δ)
      (typeBrNewJb I.x I.y r I.cX I.cY I.cZ δ)
      (typeBrNewJa1 I.x I.y r I.cX I.cY I.cZ)
    (∀ K ∈ S', K.ValidWit g' (δ / 4)) ∧ lmin g' = ENNReal.ofReal δ := by
  intro I g' S'
  have hI_val : I.ValidWit g ε₀ := hwit I (List.getElem_mem (by omega))
  have hI := hI_val; rw [SquareArea.validWit_def, hkind] at hI
  have hr_ge : ε₀ ≤ r :=
    (ENNReal.ofReal_le_ofReal_iff hI.r_pos.le).mp (hlmin.trans hI.lmin_le_r)
  have hinner : ε₀ ≤ (I.y - r) - (I.x + r) :=
    (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hI.u_lt_v.le)).mp (hlmin.trans hI.lmin_le_inner)
  have hprev_y_eq := (typeBr_prev_y_eq hS hj1 hj_lt hkind).1
  have hnext_x_ge := (typeBr_next_bound hS hj_lt hkind hwit).1
  let u := I.x + r; let v := I.y - r; let p := u + 2 * (v - u) / 3
  have hcongr : ∀ t, t < p - δ / 2 ∨ p + δ / 2 ≤ t → g' t = g t := by
    rintro t (ht | ht); exacts [typeBrMod_eq_self_of_lt ht, typeBrMod_eq_self_of_le ht]
  obtain ⟨hv1, hv2, hv3⟩ := typeBrMod_newAreas_validWit (μ := δ / 4) hI hδ_pos (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  refine ⟨validWit_replaceAt3 hS hj1 hj_lt hwit (by linarith) (by linarith) hcongr
    (by dsimp only [p, u, v]; linarith) (by dsimp only [p, u, v]; linarith) hv3 hv2 hv1,
    lmin_typeBrMod hI hδ_pos ((ENNReal.ofReal_le_ofReal (by linarith)).trans hlmin)⟩

/-! ### Boundary-containment helpers across admissible pairs -/

private lemma validWit_add_le_y {g : ℝ → Colour} {I : SquareArea} {ε₁ μ : ℝ}
    (hv : I.ValidWit g ε₁) (hlmin : ENNReal.ofReal μ ≤ lmin g) :
    I.x + μ ≤ I.y := by
  cases hk : I.kind with
  | typeA =>
    rw [SquareArea.validWit_def, hk] at hv
    have hlen := (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hv.lt.le)).mp
      (hlmin.trans hv.lmin_le_length)
    linarith
  | typeBl r =>
    rw [SquareArea.validWit_def, hk] at hv
    have hr := (ENNReal.ofReal_le_ofReal_iff hv.r_pos.le).mp (hlmin.trans hv.lmin_le_r)
    linarith [hv.u_lt_v, hv.r_pos]
  | typeBr r =>
    rw [SquareArea.validWit_def, hk] at hv
    have hr := (ENNReal.ofReal_le_ofReal_iff hv.r_pos.le).mp (hlmin.trans hv.lmin_le_r)
    linarith [hv.u_lt_v, hv.r_pos]

private lemma validWit_step_margin_bound {g : ℝ → Colour} {I : SquareArea} {ε₀ ε : ℝ}
    (hv : I.ValidWit g ε₀) (hlmin : ENNReal.ofReal ε₀ ≤ lmin g) (hε_le : ε ≤ ε₀ / 100) :
    match I.kind with
    | .typeA => ε ≤ I.length / 100
    | .typeBl r => ε ≤ min r ((I.y - r) - (I.x + r)) / 100
    | .typeBr r => ε ≤ min r ((I.y - r) - (I.x + r)) / 100 := by
  cases hk : I.kind with
  | typeA =>
    rw [SquareArea.validWit_def, hk] at hv
    have hlen := (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hv.lt.le)).mp
      (hlmin.trans hv.lmin_le_length)
    rw [SquareArea.length_eq]; linarith
  | typeBl r =>
    rw [SquareArea.validWit_def, hk] at hv
    have hr := (ENNReal.ofReal_le_ofReal_iff hv.r_pos.le).mp (hlmin.trans hv.lmin_le_r)
    have hin := (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hv.u_lt_v.le)).mp
      (hlmin.trans hv.lmin_le_inner)
    linarith [le_min hr hin]
  | typeBr r =>
    rw [SquareArea.validWit_def, hk] at hv
    have hr := (ENNReal.ofReal_le_ofReal_iff hv.r_pos.le).mp (hlmin.trans hv.lmin_le_r)
    have hin := (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hv.u_lt_v.le)).mp
      (hlmin.trans hv.lmin_le_inner)
    linarith [le_min hr hin]

private lemma isBlAOverlap_end_add_eps_le {g : ℝ → Colour} {I₁ I₂ : SquareArea} {ε₀ : ℝ}
    (ho : IsBlAOverlap I₁ I₂) (hv1 : I₁.ValidWit g ε₀) (hv2 : I₂.ValidWit g ε₀) :
    I₁.y + ε₀ ≤ I₂.y := by
  rw [isBlAOverlap_def] at ho
  rcases ho with ⟨r₁, hk1, hk2, _, hYc, _, _, _, _, hy_lt⟩
  rw [SquareArea.validWit_def, hk1] at hv1
  rw [SquareArea.validWit_def, hk2] at hv2
  by_contra hlt
  push Not at hlt
  have h1 : g I₂.y = I₁.cY := hv1.eq_Y_right ⟨by linarith [hv1.r_pos], hlt⟩
  have h2 : g I₂.y = I₂.cZ := hv2.eq_Z ⟨le_rfl, by linarith [hv2.eps_pos]⟩
  have hYZ : I₂.cY ≠ I₂.cZ := (isColourPerm_iff.mp hv2.isColourPerm).2.1
  exact hYZ (hYc.symm ▸ h1.symm.trans h2)

/-- Left-boundary containment into $I_{k-1} \pm \varepsilon'$ across any valid pair
`(I_{k-1}, I_k)` for $0 < \varepsilon \le \varepsilon_0$ and $0 \le \varepsilon'$. -/
theorem left_boundary_subset_prev {g : ℝ → Colour} {S : List SquareArea} {k : ℕ} {ε₀ ε ε' : ℝ}
    (hS : IsAdmissibleCovering g S) (hk1 : 1 ≤ k) (hk : k < S.length)
    (hwit : ∀ K ∈ S, K.ValidWit g ε₀) (hlmin : ENNReal.ofReal ε₀ ≤ lmin g)
    (hε_pos : 0 < ε) (hε_le : ε ≤ ε₀) (hε'_nonneg : 0 ≤ ε') :
    let I := S[k]'hk
    let P := S[k - 1]'(by omega)
    match I.kind with
    | .typeA => Icc (I.x - ε) (I.x + ε') ⊆ expandIcc P.set ε'
    | .typeBl _ => Icc (I.x - ε) (I.x + ε') ⊆ expandIcc P.set ε'
    | .typeBr r => Icc (I.x - ε) (I.x + r + ε') ⊆ expandIcc P.set ε' := by
  intro I P
  have hvP : P.ValidWit g ε₀ := hwit P (List.getElem_mem (by omega))
  have hvI : I.ValidWit g ε₀ := hwit I (List.getElem_mem hk)
  have hPx := validWit_add_le_y hvP hlmin
  have hp : AdmissiblePair P I := by
    simpa [show k - 1 + 1 = k by omega] using hS.pair (k - 1) (by omega)
  cases hk_kind : I.kind with
  | typeA =>
    rw [SquareArea.set_eq, expandIcc_Icc hvP.lt.le]
    rw [admissiblePair_def] at hp
    rcases hp with hf | ha
    · rw [overlapFree_def] at hf; exact Icc_subset_Icc (by linarith [hf.2.1]) (by linarith [hf.2.1])
    · have h1 := admissibleOverlap_right_typeA ha hk_kind
      rw [isBlAOverlap_def] at h1; rcases h1 with ⟨r₁, hk1', _, _, _, _, _, hmid, hlt, -⟩
      have hvP' := hvP; rw [SquareArea.validWit_def, hk1'] at hvP'
      have hr := (ENNReal.ofReal_le_ofReal_iff hvP'.r_pos.le).mp (hlmin.trans hvP'.lmin_le_r)
      exact Icc_subset_Icc (by linarith [hvP'.u_lt_v]) (by linarith)
  | typeBl r =>
    rw [SquareArea.set_eq, expandIcc_Icc hvP.lt.le]
    rw [admissiblePair_def] at hp
    rcases hp with hf | ha
    · rw [overlapFree_def] at hf; exact Icc_subset_Icc (by linarith [hf.2.1]) (by linarith [hf.2.1])
    · have h3 := admissibleOverlap_right_typeBl ha hk_kind
      rw [isBlBlOverlap_def] at h3; rcases h3 with ⟨r₁, _, hk1', _, _, _, _, _, hmid, hlt, -⟩
      have hvP' := hvP; rw [SquareArea.validWit_def, hk1'] at hvP'
      have hr := (ENNReal.ofReal_le_ofReal_iff hvP'.r_pos.le).mp (hlmin.trans hvP'.lmin_le_r)
      exact Icc_subset_Icc (by linarith [hvP'.u_lt_v]) (by linarith)
  | typeBr r =>
    rw [SquareArea.set_eq, expandIcc_Icc hvP.lt.le]
    obtain ⟨_, ho⟩ := hS.br_overlaps (i := k) hk
      (by rw [hk_kind]; exact SquareAreaKind.isTypeBr_typeBr r)
    have ho' : Overlaps P I := by simpa [show k - 1 + 1 = k by omega] using ho
    rcases admissibleOverlap_right_typeBr (hp.admissibleOverlap_of_overlaps ho') hk_kind with
      h2 | h4
    · have hle := h2.x_le_sub_eps hk_kind hvP hvI
      rw [isABrOverlap_def] at h2; rcases h2 with ⟨r₂, _, hk2, _, _, _, _, _, hmid, -⟩
      have hr2 : r₂ = r := SquareAreaKind.typeBr.inj (hk2.symm.trans hk_kind)
      subst r₂; exact Icc_subset_Icc (by linarith) (by linarith)
    · have h4' := h4; rw [isBrBrOverlap_def] at h4
      rcases h4 with ⟨r₁, r₂, hk1', hk2, _, _, _, _, _, hmid, -⟩
      have hle := h4'.sub_r_le_sub_eps hk1' hk_kind hvP hvI
      have hvP' := hvP; rw [SquareArea.validWit_def, hk1'] at hvP'
      have hr2 : r₂ = r := SquareAreaKind.typeBr.inj (hk2.symm.trans hk_kind)
      subst r₂; exact Icc_subset_Icc (by linarith [hvP'.u_lt_v, hvP'.r_pos]) (by linarith)

/-- Right-boundary containment into $I_{k+1} \pm \varepsilon'$ across any valid pair
`(I_k, I_{k+1})` for $0 < \varepsilon \le \varepsilon_0$ and $0 \le \varepsilon'$. -/
theorem right_boundary_subset_next {g : ℝ → Colour} {S : List SquareArea} {k : ℕ} {ε₀ ε ε' : ℝ}
    (hS : IsAdmissibleCovering g S) (hk_lt : k + 1 < S.length)
    (hwit : ∀ K ∈ S, K.ValidWit g ε₀) (hlmin : ENNReal.ofReal ε₀ ≤ lmin g)
    (hε_pos : 0 < ε) (hε_le : ε ≤ ε₀) (hε'_nonneg : 0 ≤ ε') :
    let I := S[k]'(by omega)
    let N := S[k + 1]'hk_lt
    match I.kind with
    | .typeA => Icc (I.y - ε') (I.y + ε) ⊆ expandIcc N.set ε'
    | .typeBl r => Icc (I.y - r - ε') (I.y + ε) ⊆ expandIcc N.set ε'
    | .typeBr _ => Icc (I.y - ε') (I.y + ε) ⊆ expandIcc N.set ε' := by
  intro I N
  have hvI : I.ValidWit g ε₀ := hwit I (List.getElem_mem (by omega))
  have hvN : N.ValidWit g ε₀ := hwit N (List.getElem_mem hk_lt)
  have hNy := validWit_add_le_y hvN hlmin
  have hp : AdmissiblePair I N := hS.pair k hk_lt
  cases hk_kind : I.kind with
  | typeA =>
    rw [SquareArea.set_eq, expandIcc_Icc hvN.lt.le]
    rw [admissiblePair_def] at hp
    rcases hp with hf | ha
    · rw [overlapFree_def] at hf; exact Icc_subset_Icc (by linarith [hf.2.1]) (by linarith [hf.2.1])
    · have h2 := admissibleOverlap_left_typeA ha hk_kind
      rw [isABrOverlap_def] at h2; rcases h2 with ⟨r₂, _, hk2, _, _, _, _, hlt, hmid, -⟩
      have hvN' := hvN; rw [SquareArea.validWit_def, hk2] at hvN'
      have hr := (ENNReal.ofReal_le_ofReal_iff hvN'.r_pos.le).mp (hlmin.trans hvN'.lmin_le_r)
      exact Icc_subset_Icc (by linarith) (by linarith [hvN'.u_lt_v])
  | typeBl r =>
    rw [SquareArea.set_eq, expandIcc_Icc hvN.lt.le]
    obtain ⟨_, ho⟩ := hS.bl_overlaps (i := k) (by omega)
      (by rw [hk_kind]; exact SquareAreaKind.isTypeBl_typeBl r)
    rcases admissibleOverlap_left_typeBl (hp.admissibleOverlap_of_overlaps ho) hk_kind with h1 | h3
    · have hle := isBlAOverlap_end_add_eps_le h1 hvI hvN
      rw [isBlAOverlap_def] at h1; rcases h1 with ⟨r₁, hk1, _, _, _, _, _, hmid, -⟩
      have hr1 : r₁ = r := SquareAreaKind.typeBl.inj (hk1.symm.trans hk_kind)
      subst r₁; exact Icc_subset_Icc (by linarith) (by linarith)
    · have h3' := h3; rw [isBlBlOverlap_def] at h3
      rcases h3 with ⟨r₁, r₂, hk1, hk2, _, _, _, _, hmid, -⟩
      have hle := h3'.end_add_eps_le hk_kind hk2 hvI hvN
      have hvN' := hvN; rw [SquareArea.validWit_def, hk2] at hvN'
      have hr1 : r₁ = r := SquareAreaKind.typeBl.inj (hk1.symm.trans hk_kind)
      subst r₁; exact Icc_subset_Icc (by linarith) (by linarith [hvN'.u_lt_v, hvN'.r_pos])
  | typeBr r =>
    rw [SquareArea.set_eq, expandIcc_Icc hvN.lt.le]
    rw [admissiblePair_def] at hp
    rcases hp with hf | ha
    · rw [overlapFree_def] at hf; exact Icc_subset_Icc (by linarith [hf.2.1]) (by linarith [hf.2.1])
    · have h4 := admissibleOverlap_left_typeBr ha hk_kind
      rw [isBrBrOverlap_def] at h4; rcases h4 with ⟨_, r₂, _, hk2, _, _, _, _, _, hmid, -⟩
      have hvN' := hvN; rw [SquareArea.validWit_def, hk2] at hvN'
      have hr := (ENNReal.ofReal_le_ofReal_iff hvN'.r_pos.le).mp (hlmin.trans hvN'.lmin_le_r)
      exact Icc_subset_Icc (by linarith) (by linarith [hvN'.u_lt_v, hvN'.r_pos])

/-! ### Single-step abelian-square containment propagation -/

private lemma step_contains_unmodified_of_ne {g g' h : ℝ → Colour} {S : List SquareArea}
    {j m : ℕ} {J1 J2 J3 : SquareArea} {ε₀ δ ε ε' : ℝ} {U : Set ℝ}
    (hS : IsAdmissibleCovering g S) (hj1 : 1 ≤ j) (hj_lt : j + 1 < S.length)
    (hm1 : 1 ≤ m) (hm_lt : m + 1 < S.length) (hne : m ≠ j)
    (hg' : NullMeasurable g' volume) (hh : NullMeasurable h volume)
    (hwit : ∀ K ∈ S, K.ValidWit g ε₀) (hlmin : ENNReal.ofReal ε₀ ≤ lmin g)
    (hδ_pos : 0 < δ) (hδ_lt : δ < ε) (hε_le : ε ≤ ε₀ / 100)
    (hε'_nonneg : 0 ≤ ε') (hε'_le : ε' ≤ δ / 100)
    {a b : ℝ} (hcongr : ∀ t, t < a ∨ b ≤ t → g' t = g t)
    (hleft : (S[j - 1]'(by omega)).y + ε ≤ a) (hright : b + ε ≤ (S[j + 1]'hj_lt).x)
    (hstep_prev :
      match (S[j - 1]'(by omega)).kind with
      | .typeA => Icc ((S[j - 1]'(by omega)).y - ε') ((S[j - 1]'(by omega)).y + ε) ⊆
          expandIcc J1.set ε'
      | .typeBl r => Icc ((S[j - 1]'(by omega)).y - r - ε') ((S[j - 1]'(by omega)).y + ε) ⊆
          expandIcc J1.set ε'
      | .typeBr _ => Icc ((S[j - 1]'(by omega)).y - ε') ((S[j - 1]'(by omega)).y + ε) ⊆
          expandIcc J1.set ε')
    (hstep_next :
      match (S[j + 1]'hj_lt).kind with
      | .typeA => Icc ((S[j + 1]'hj_lt).x - ε) ((S[j + 1]'hj_lt).x + ε') ⊆ expandIcc J3.set ε'
      | .typeBl _ => Icc ((S[j + 1]'hj_lt).x - ε) ((S[j + 1]'hj_lt).x + ε') ⊆ expandIcc J3.set ε'
      | .typeBr r => Icc ((S[j + 1]'hj_lt).x - ε) ((S[j + 1]'hj_lt).x + r + ε') ⊆
          expandIcc J3.set ε')
    (hdist : distReal h g' ≤ ENNReal.ofReal ε')
    (hU_sub : U ⊆ expandIcc (S[m]'(by omega)).set ε) (hU_sq : IsAbelianSquare h U) :
    ∃ (k' : ℕ) (hk' : k' < (replaceAt3 S j J1 J2 J3).length),
      U ⊆ expandIcc ((replaceAt3 S j J1 J2 J3)[k']'hk').set ε' := by
  let S' := replaceAt3 S j J1 J2 J3
  let M := S[m]'(by omega)
  have hε_pos : 0 < ε := hδ_pos.trans hδ_lt
  have hε'_lt : ε' < ε := (hε'_le.trans (by linarith)).trans_lt hδ_lt
  have hε_le0 : ε ≤ ε₀ := by linarith
  have hM_wit_g : M.ValidWit g ε₀ := hwit M (List.getElem_mem (by omega))
  have hM_wit : M.ValidWit g' ε := by
    refine validWit_of_congr_outside_mod hM_wit_g hε_pos hε_le0 hcongr ?_
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · left; linarith [hS.y_mono (i := m) (k := j - 1) (by omega) (by omega)]
    · right; linarith [hS.x_mono (i := j + 1) (k := m) (by omega) (by omega)]
  have hM_le := validWit_step_margin_bound hM_wit_g hlmin hε_le
  have hnm := lem_no_mod hg' hh hM_wit hM_le hε'_nonneg hε'_lt hdist hU_sub hU_sq
  have hlenS' : (replaceAt3 S j J1 J2 J3).length = S.length + 2 :=
    replaceAt3_length (by omega) J1 J2 J3
  have h_prev :
      match M.kind with
      | .typeA => Icc (M.x - ε) (M.x + ε') ⊆ expandIcc (S[m - 1]'(by omega)).set ε'
      | .typeBl _ => Icc (M.x - ε) (M.x + ε') ⊆ expandIcc (S[m - 1]'(by omega)).set ε'
      | .typeBr r => Icc (M.x - ε) (M.x + r + ε') ⊆ expandIcc (S[m - 1]'(by omega)).set ε' :=
    left_boundary_subset_prev hS hm1 (by omega) hwit hlmin hε_pos hε_le0 hε'_nonneg
  have h_next :
      match M.kind with
      | .typeA => Icc (M.y - ε') (M.y + ε) ⊆ expandIcc (S[m + 1]'hm_lt).set ε'
      | .typeBl r => Icc (M.y - r - ε') (M.y + ε) ⊆ expandIcc (S[m + 1]'hm_lt).set ε'
      | .typeBr _ => Icc (M.y - ε') (M.y + ε) ⊆ expandIcc (S[m + 1]'hm_lt).set ε' :=
    right_boundary_subset_next hS hm_lt hwit hlmin hε_pos hε_le0 hε'_nonneg
  have h_case_J1 : m + 1 = j →
      match M.kind with
      | .typeA => Icc (M.y - ε') (M.y + ε) ⊆ expandIcc J1.set ε'
      | .typeBl r => Icc (M.y - r - ε') (M.y + ε) ⊆ expandIcc J1.set ε'
      | .typeBr _ => Icc (M.y - ε') (M.y + ε) ⊆ expandIcc J1.set ε' := by
    intro hm_eq
    have hMJ : M = S[j - 1]'(by omega) := by dsimp only [M]; congr 1; omega
    rw [hMJ]; exact hstep_prev
  have h_case_J3 : m = j + 1 →
      match M.kind with
      | .typeA => Icc (M.x - ε) (M.x + ε') ⊆ expandIcc J3.set ε'
      | .typeBl _ => Icc (M.x - ε) (M.x + ε') ⊆ expandIcc J3.set ε'
      | .typeBr r => Icc (M.x - ε) (M.x + r + ε') ⊆ expandIcc J3.set ε' := by
    intro hm_eq
    have hMJ : M = S[j + 1]'hj_lt := by dsimp only [M]; congr 1
    rw [hMJ]; exact hstep_next
  obtain ⟨A, C, hU_cases, hA_prev, hC_next, hC_J1, hA_J3⟩ :
      ∃ A C : Set ℝ, (U ⊆ A ∨ U ⊆ expandIcc M.set ε' ∨ U ⊆ C) ∧
        A ⊆ expandIcc (S[m - 1]'(by omega)).set ε' ∧
        C ⊆ expandIcc (S[m + 1]'hm_lt).set ε' ∧
        (m + 1 = j → C ⊆ expandIcc J1.set ε') ∧
        (m = j + 1 → A ⊆ expandIcc J3.set ε') := by
    cases hkM : M.kind <;>
      exact ⟨_, _, by simpa [M, hkM] using hnm, by simpa [hkM] using h_prev,
        by simpa [hkM] using h_next, fun hq ↦ by simpa [hkM] using h_case_J1 hq,
        fun hq ↦ by simpa [hkM] using h_case_J3 hq⟩
  rcases lt_or_gt_of_ne hne with hmj | hjm
  · rcases hU_cases with hL | hC | hR
    · refine ⟨m - 1, by omega, ?_⟩
      have hidx : S'[m - 1]'(by dsimp only [S']; omega) = S[m - 1]'(by omega) :=
        replaceAt3_getElem_lt (by omega) (by omega) _ _ _
      rw [show (replaceAt3 S j J1 J2 J3)[m - 1]'_ = S'[m - 1]'(by dsimp only [S']; omega) from rfl,
        hidx]
      exact hL.trans hA_prev
    · refine ⟨m, by omega, ?_⟩
      have hidx : S'[m]'(by dsimp only [S']; omega) = M :=
        replaceAt3_getElem_lt hmj (by omega) _ _ _
      rwa [show (replaceAt3 S j J1 J2 J3)[m]'_ = S'[m]'(by dsimp only [S']; omega) from rfl, hidx]
    · by_cases hm_eq : m + 1 = j
      · refine ⟨j, by omega, ?_⟩
        have hidx : S'[j]'(by dsimp only [S']; omega) = J1 :=
          replaceAt3_getElem_eq (by omega) _ _ _
        rw [show (replaceAt3 S j J1 J2 J3)[j]'_ = S'[j]'(by dsimp only [S']; omega) from rfl, hidx]
        exact hR.trans (hC_J1 hm_eq)
      · refine ⟨m + 1, by omega, ?_⟩
        have hidx : S'[m + 1]'(by dsimp only [S']; omega) = S[m + 1]'hm_lt :=
          replaceAt3_getElem_lt (by omega) (by omega) _ _ _
        rw [show (replaceAt3 S j J1 J2 J3)[m + 1]'_ = S'[m + 1]'(by dsimp only [S']; omega) from
          rfl, hidx]
        exact hR.trans hC_next
  · rcases hU_cases with hL | hC | hR
    · by_cases hm_eq : m = j + 1
      · refine ⟨j + 2, by omega, ?_⟩
        have hidx : S'[j + 2]'(by dsimp only [S']; omega) = J3 :=
          replaceAt3_getElem_add_two (by omega) _ _ _
        rw [show (replaceAt3 S j J1 J2 J3)[j + 2]'_ = S'[j + 2]'(by dsimp only [S']; omega) from
          rfl, hidx]
        exact hL.trans (hA_J3 hm_eq)
      · refine ⟨m + 1, by omega, ?_⟩
        have hidx : S'[m + 1]'(by dsimp only [S']; omega) = S[m - 1]'(by omega) := by
          simp only [S']; rw [replaceAt3_getElem_ge (by omega) (by omega) (by omega)]
          simp only [show m + 1 - 2 = m - 1 by omega]
        rw [show (replaceAt3 S j J1 J2 J3)[m + 1]'_ = S'[m + 1]'(by dsimp only [S']; omega) from
          rfl, hidx]
        exact hL.trans hA_prev
    · refine ⟨m + 2, by omega, ?_⟩
      have hidx : S'[m + 2]'(by dsimp only [S']; omega) = M := by
        simp only [S', M]; rw [replaceAt3_getElem_ge (by omega) (by omega) (by omega)]
        simp only [show m + 2 - 2 = m by omega]
      rwa [show (replaceAt3 S j J1 J2 J3)[m + 2]'_ = S'[m + 2]'(by dsimp only [S']; omega) from rfl,
        hidx]
    · refine ⟨m + 3, by omega, ?_⟩
      have hidx : S'[m + 3]'(by dsimp only [S']; omega) = S[m + 1]'hm_lt := by
        simp only [S']; rw [replaceAt3_getElem_ge (by omega) (by omega) (by omega)]
        simp only [show m + 3 - 2 = m + 1 by omega]
      rw [show (replaceAt3 S j J1 J2 J3)[m + 3]'_ = S'[m + 3]'(by dsimp only [S']; omega) from rfl,
        hidx]
      exact hR.trans hC_next

private lemma step_contains_of_five_splits {S : List SquareArea} {j : ℕ}
    (hj1 : 1 ≤ j) (hj_lt : j + 1 < S.length) {J1 J2 J3 : SquareArea}
    {ε' : ℝ} {U A C : Set ℝ}
    (hA : A ⊆ expandIcc (S[j - 1]'(by omega)).set ε')
    (hC : C ⊆ expandIcc (S[j + 1]'hj_lt).set ε')
    (h5 : U ⊆ A ∨ U ⊆ expandIcc J1.set ε' ∨ U ⊆ expandIcc J2.set ε' ∨
      U ⊆ expandIcc J3.set ε' ∨ U ⊆ C) :
    ∃ (k' : ℕ) (hk' : k' < (replaceAt3 S j J1 J2 J3).length),
      U ⊆ expandIcc ((replaceAt3 S j J1 J2 J3)[k']'hk').set ε' := by
  have hlen : (replaceAt3 S j J1 J2 J3).length = S.length + 2 :=
    replaceAt3_length (by omega) J1 J2 J3
  rcases h5 with h1 | h2 | h3 | h4 | h5'
  · refine ⟨j - 1, by omega, ?_⟩
    rw [replaceAt3_getElem_lt (by omega) (by omega) _ _ _]; exact h1.trans hA
  · refine ⟨j, by omega, ?_⟩
    rw [replaceAt3_getElem_eq (by omega) _ _ _]; exact h2
  · refine ⟨j + 1, by omega, ?_⟩
    rw [replaceAt3_getElem_succ (by omega) _ _ _]; exact h3
  · refine ⟨j + 2, by omega, ?_⟩
    rw [replaceAt3_getElem_add_two (by omega) _ _ _]; exact h4
  · refine ⟨j + 3, by omega, ?_⟩
    have hidx : (replaceAt3 S j J1 J2 J3)[j + 3]'(by omega) = S[j + 1]'hj_lt := by
      rw [replaceAt3_getElem_ge (by omega) (by omega) (by omega)]
      simp only [show j + 3 - 2 = j + 1 by omega]
    rw [hidx]; exact h5'.trans hC

private lemma step_contains_same_of_splits {g : ℝ → Colour} {S : List SquareArea}
    {j : ℕ} {J1 J2 J3 : SquareArea} {ε₀ ε ε' : ℝ} {U : Set ℝ}
    (hS : IsAdmissibleCovering g S) (hj1 : 1 ≤ j) (hj_lt : j + 1 < S.length)
    (hwit : ∀ K ∈ S, K.ValidWit g ε₀) (hlmin : ENNReal.ofReal ε₀ ≤ lmin g)
    (hε_pos : 0 < ε) (hε_le0 : ε ≤ ε₀) (hε'_nonneg : 0 ≤ ε')
    (h5 :
      (match (S[j]'(by omega)).kind with
       | .typeA => U ⊆ Icc ((S[j]'(by omega)).x - ε) ((S[j]'(by omega)).x + ε')
       | .typeBl _ => U ⊆ Icc ((S[j]'(by omega)).x - ε) ((S[j]'(by omega)).x + ε')
       | .typeBr r => U ⊆ Icc ((S[j]'(by omega)).x - ε) ((S[j]'(by omega)).x + r + ε')) ∨
      U ⊆ expandIcc J1.set ε' ∨ U ⊆ expandIcc J2.set ε' ∨ U ⊆ expandIcc J3.set ε' ∨
      (match (S[j]'(by omega)).kind with
       | .typeA => U ⊆ Icc ((S[j]'(by omega)).y - ε') ((S[j]'(by omega)).y + ε)
       | .typeBl r => U ⊆ Icc ((S[j]'(by omega)).y - r - ε') ((S[j]'(by omega)).y + ε)
       | .typeBr _ => U ⊆ Icc ((S[j]'(by omega)).y - ε') ((S[j]'(by omega)).y + ε))) :
    ∃ (k' : ℕ) (hk' : k' < (replaceAt3 S j J1 J2 J3).length),
      U ⊆ expandIcc ((replaceAt3 S j J1 J2 J3)[k']'hk').set ε' := by
  have hp := left_boundary_subset_prev hS hj1 (by omega) hwit hlmin hε_pos hε_le0 hε'_nonneg
  have hn := right_boundary_subset_next hS hj_lt hwit hlmin hε_pos hε_le0 hε'_nonneg
  cases hk : (S[j]'(by omega)).kind <;> simp only [hk] at hp hn h5 <;>
    exact step_contains_of_five_splits hj1 hj_lt hp hn h5

/-- Clamping lemma for admissible coverings: if $U \subseteq [S_0.y, S_{\mathrm{last}}.x]$ is
contained in $S_k \pm \varepsilon'$ for some $0 \le k < S.\mathrm{length}$ (with $S.\mathrm{length}
\ge 3$ and $0 \le \varepsilon' \le \mu \le \ell_{\min}(g)$), then $U \subseteq S_{k'} \pm
\varepsilon'$ for some interior index $1 \le k'$ with $k' + 1 < S.\mathrm{length}$. -/
theorem IsAdmissibleCovering.exists_interior_of_subset_Icc {g : ℝ → Colour} {S : List SquareArea}
    (hS : IsAdmissibleCovering g S) (hlen : 3 ≤ S.length) {μ ε' : ℝ}
    (hμ_lmin : ENNReal.ofReal μ ≤ lmin g) (hε'_nonneg : 0 ≤ ε') (hε'_le : ε' ≤ μ) {U : Set ℝ}
    (hU_bd : U ⊆ Icc (S[0]'(by omega)).y (S[S.length - 1]'(by omega)).x)
    (hk : ∃ (k : ℕ) (hk : k < S.length), U ⊆ expandIcc (S[k]'hk).set ε') :
    ∃ (k : ℕ), 1 ≤ k ∧ ∃ hk_lt : k + 1 < S.length,
      U ⊆ expandIcc (S[k]'(by omega)).set ε' := by
  obtain ⟨k, hk_lt, hU_k⟩ := hk
  by_cases hk0 : k = 0
  · refine ⟨1, le_rfl, by omega, ?_⟩
    have hv0 := hS.valid_getElem 0 (by omega)
    have hv1 := hS.valid_getElem 1 (by omega)
    obtain ⟨ε₁, hε₁⟩ := (SquareArea.valid_def _ _).mp hv1
    have hp := hS.pair 0 (by omega)
    have hx_le : (S[1]'(by omega)).x ≤ (S[0]'(by omega)).y :=
      ((areNeighbouring_def _ _).mp hp.areNeighbouring).2.1
    have hy_ge : (S[0]'(by omega)).y + μ ≤ (S[1]'(by omega)).y := by
      rw [admissiblePair_def] at hp
      rcases hp with hf | ha
      · rw [overlapFree_def] at hf
        linarith [hf.2.1, validWit_add_le_y hε₁ hμ_lmin]
      · have habr := admissibleOverlap_left_typeA ha hS.head_kind
        rw [isABrOverlap_def] at habr; rcases habr with ⟨r₂, _, hk2, _, _, _, _, _, hmid, _⟩
        rw [SquareArea.validWit_def, hk2] at hε₁
        have hr := (ENNReal.ofReal_le_ofReal_iff hε₁.r_pos.le).mp (hμ_lmin.trans hε₁.lmin_le_r)
        linarith [hε₁.u_lt_v]
    have hU_0 : U ⊆ expandIcc (S[0]'(by omega)).set ε' := by simpa [hk0] using hU_k
    rw [SquareArea.set_eq, expandIcc_Icc hv0.lt.le] at hU_0
    rw [SquareArea.set_eq, expandIcc_Icc hv1.lt.le]
    intro t ht; exact ⟨by linarith [(hU_bd ht).1], by linarith [(hU_0 ht).2]⟩
  · by_cases hklast : k = S.length - 1
    · refine ⟨S.length - 2, by omega, by omega, ?_⟩
      have hvm := hS.valid_getElem (S.length - 2) (by omega)
      have hvl := hS.valid_getElem (S.length - 1) (by omega)
      obtain ⟨εm, hεm⟩ := (SquareArea.valid_def _ _).mp hvm
      have hp : AdmissiblePair (S[S.length - 2]'(by omega)) (S[S.length - 1]'(by omega)) := by
        simpa [show S.length - 2 + 1 = S.length - 1 by omega] using
          hS.pair (S.length - 2) (by omega)
      have hy_ge : (S[S.length - 1]'(by omega)).x ≤ (S[S.length - 2]'(by omega)).y :=
        ((areNeighbouring_def _ _).mp hp.areNeighbouring).2.1
      have hx_le : (S[S.length - 2]'(by omega)).x + μ ≤ (S[S.length - 1]'(by omega)).x := by
        rw [admissiblePair_def] at hp
        rcases hp with hf | ha
        · rw [overlapFree_def] at hf
          linarith [hf.2.1, validWit_add_le_y hεm hμ_lmin]
        · have hbla := admissibleOverlap_right_typeA ha hS.last_kind
          rw [isBlAOverlap_def] at hbla; rcases hbla with ⟨r₁, hk1, _, _, _, _, _, hmid, _⟩
          rw [SquareArea.validWit_def, hk1] at hεm
          have hr := (ENNReal.ofReal_le_ofReal_iff hεm.r_pos.le).mp (hμ_lmin.trans hεm.lmin_le_r)
          linarith [hεm.u_lt_v]
      have hU_last : U ⊆ expandIcc (S[S.length - 1]'(by omega)).set ε' := by
        simpa [hklast] using hU_k
      rw [SquareArea.set_eq, expandIcc_Icc hvl.lt.le] at hU_last
      rw [SquareArea.set_eq, expandIcc_Icc hvm.lt.le]
      intro t ht; exact ⟨by linarith [(hU_last ht).1], by linarith [(hU_bd ht).2]⟩
    · exact ⟨k, by omega, by omega, hU_k⟩

/-- Single-step abelian-square containment propagation after an overlap-free type-$\mathrm{a}$
modification of $S_j$. -/
theorem step_contains_abelianSquare_typeA {g h : ℝ → Colour} {S : List SquareArea}
    {j m : ℕ} {ε₀ δ ε ε' : ℝ} {U : Set ℝ}
    (hS : IsAdmissibleCovering g S) (hj1 : 1 ≤ j) (hj_lt : j + 1 < S.length)
    (hkind : (S[j]'(by omega)).kind = .typeA)
    (hfreeL : OverlapFree (S[j - 1]'(by omega)) (S[j]'(by omega)))
    (hfreeR : OverlapFree (S[j]'(by omega)) (S[j + 1]'hj_lt))
    (hm1 : 1 ≤ m) (hm_lt : m + 1 < S.length)
    (hg : NullMeasurable g volume) (hh : NullMeasurable h volume)
    (hwit : ∀ K ∈ S, K.ValidWit g ε₀) (hlmin : ENNReal.ofReal ε₀ ≤ lmin g)
    (hδ_pos : 0 < δ) (hδ_lt : δ < ε) (hε_le : ε ≤ ε₀ / 100)
    (hε'_nonneg : 0 ≤ ε') (hε'_le : ε' ≤ δ / 100)
    (hdist : distReal h (typeAMod g (S[j]'(by omega)).x (S[j]'(by omega)).y
      (S[j]'(by omega)).cX (S[j]'(by omega)).cZ δ) ≤ ENNReal.ofReal ε')
    (hU_sub : U ⊆ expandIcc (S[m]'(by omega)).set ε) (hU_sq : IsAbelianSquare h U) :
    let I := S[j]'(by omega)
    let S' := replaceAt3 S j
      (typeANewJb1 I.x I.y I.cX I.cY I.cZ δ)
      (typeANewJb2 I.x I.y I.cX I.cY I.cZ δ)
      (typeANewJa I.x I.y I.cX I.cY I.cZ δ)
    ∃ (k' : ℕ) (hk' : k' < S'.length), U ⊆ expandIcc (S'[k']'hk').set ε' := by
  intro I S'
  have hI : IsTypeAWit g I.x I.y ε₀ I.cX I.cY I.cZ := by
    have hv := hwit I (List.getElem_mem (by omega))
    rwa [SquareArea.validWit_def, hkind] at hv
  have hε_pos : 0 < ε := hδ_pos.trans hδ_lt
  have hε_le0 : ε ≤ ε₀ := by linarith [hI.eps_pos]
  have hlen : ε₀ ≤ I.y - I.x :=
    (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hI.lt.le)).mp (hlmin.trans hI.lmin_le_length)
  by_cases hmj : m = j
  · refine step_contains_same_of_splits hS hj1 hj_lt hwit hlmin hε_pos hε_le0 hε'_nonneg ?_
    simpa only [hkind] using lem_A_splits hg hh (hI.mono hε_pos hε_le0) (by linarith)
      hδ_pos hδ_lt hε'_nonneg hε'_le hdist (by simpa [hmj, I] using hU_sub) hU_sq
  · have hP_y : (S[j - 1]'(by omega)).y = I.x := (overlapFree_def _ _).mp hfreeL |>.2.1.symm
    have hN_x : (S[j + 1]'hj_lt).x = I.y := (overlapFree_def _ _).mp hfreeR |>.2.1
    have hcongr : ∀ t, t < I.x + (I.y - I.x) / 3 - δ / 2 ∨
        I.x + (I.y - I.x) / 3 + δ / 2 ≤ t → typeAMod g I.x I.y I.cX I.cZ δ t = g t := by
      rintro t (ht | ht); exacts [typeAMod_eq_self_of_lt ht, typeAMod_eq_self_of_le ht]
    have hstep_prev :
        match (S[j - 1]'(by omega)).kind with
        | .typeA => Icc ((S[j - 1]'(by omega)).y - ε') ((S[j - 1]'(by omega)).y + ε) ⊆
            expandIcc (typeANewJb1 I.x I.y I.cX I.cY I.cZ δ).set ε'
        | .typeBl r => Icc ((S[j - 1]'(by omega)).y - r - ε') ((S[j - 1]'(by omega)).y + ε) ⊆
            expandIcc (typeANewJb1 I.x I.y I.cX I.cY I.cZ δ).set ε'
        | .typeBr _ => Icc ((S[j - 1]'(by omega)).y - ε') ((S[j - 1]'(by omega)).y + ε) ⊆
            expandIcc (typeANewJb1 I.x I.y I.cX I.cY I.cZ δ).set ε' := by
      have hnotBl := not_typeBl_of_overlapFree hS (i := j - 1) (by omega)
        (by simpa [show j - 1 + 1 = j by omega] using hfreeL)
      have hsub : Icc (I.x - ε') (I.x + ε) ⊆
          expandIcc (typeANewJb1 I.x I.y I.cX I.cY I.cZ δ).set ε' := by
        rw [typeANewJb1_set, expandIcc_Icc (by linarith)]
        exact Icc_subset_Icc (by linarith) (by linarith)
      cases hkP : (S[j - 1]'(by omega)).kind with
      | typeA => simpa [hP_y] using hsub
      | typeBl r₁ => exact absurd (hkP ▸ SquareAreaKind.isTypeBl_typeBl r₁) hnotBl
      | typeBr _ => simpa [hP_y] using hsub
    have hstep_next :
        match (S[j + 1]'hj_lt).kind with
        | .typeA => Icc ((S[j + 1]'hj_lt).x - ε) ((S[j + 1]'hj_lt).x + ε') ⊆
            expandIcc (typeANewJa I.x I.y I.cX I.cY I.cZ δ).set ε'
        | .typeBl _ => Icc ((S[j + 1]'hj_lt).x - ε) ((S[j + 1]'hj_lt).x + ε') ⊆
            expandIcc (typeANewJa I.x I.y I.cX I.cY I.cZ δ).set ε'
        | .typeBr r => Icc ((S[j + 1]'hj_lt).x - ε) ((S[j + 1]'hj_lt).x + r + ε') ⊆
            expandIcc (typeANewJa I.x I.y I.cX I.cY I.cZ δ).set ε' := by
      have hnotBr := not_typeBr_of_overlapFree hS hj_lt hfreeR
      have hsub : Icc (I.y - ε) (I.y + ε') ⊆
          expandIcc (typeANewJa I.x I.y I.cX I.cY I.cZ δ).set ε' := by
        rw [typeANewJa_set, expandIcc_Icc (by linarith)]
        exact Icc_subset_Icc (by linarith) (by linarith)
      cases hkN : (S[j + 1]'hj_lt).kind with
      | typeA => simpa [hN_x] using hsub
      | typeBl _ => simpa [hN_x] using hsub
      | typeBr r₂ => exact absurd (hkN ▸ SquareAreaKind.isTypeBr_typeBr r₂) hnotBr
    exact step_contains_unmodified_of_ne hS hj1 hj_lt hm1 hm_lt hmj
      (typeAMod_nullMeasurable hg _ _ _ _ _) hh hwit hlmin hδ_pos hδ_lt hε_le hε'_nonneg hε'_le
      hcongr (by linarith) (by linarith) hstep_prev hstep_next hdist hU_sub hU_sq

/-- Single-step abelian-square containment propagation after a type-$\mathrm{b}^{\mathrm{left}}$
modification of $S_j$. -/
theorem step_contains_abelianSquare_typeBl {g h : ℝ → Colour} {S : List SquareArea}
    {j m : ℕ} {r ε₀ δ ε ε' : ℝ} {U : Set ℝ}
    (hS : IsAdmissibleCovering g S) (hj1 : 1 ≤ j) (hj_lt : j + 1 < S.length)
    (hkind : (S[j]'(by omega)).kind = .typeBl r)
    (hm1 : 1 ≤ m) (hm_lt : m + 1 < S.length)
    (hg : NullMeasurable g volume) (hh : NullMeasurable h volume)
    (hwit : ∀ K ∈ S, K.ValidWit g ε₀) (hlmin : ENNReal.ofReal ε₀ ≤ lmin g)
    (hδ_pos : 0 < δ) (hδ_lt : δ < ε) (hε_le : ε ≤ ε₀ / 100)
    (hε'_nonneg : 0 ≤ ε') (hε'_le : ε' ≤ δ / 100)
    (hdist : distReal h (typeBlMod g (S[j]'(by omega)).x (S[j]'(by omega)).y r
      (S[j]'(by omega)).cX δ) ≤ ENNReal.ofReal ε')
    (hU_sub : U ⊆ expandIcc (S[m]'(by omega)).set ε) (hU_sq : IsAbelianSquare h U) :
    let I := S[j]'(by omega)
    let S' := replaceAt3 S j
      (typeBlNewJa1 I.x I.y r I.cX I.cY I.cZ)
      (typeBlNewJb I.x I.y r I.cX I.cY I.cZ δ)
      (typeBlNewJa2 I.x I.y r I.cX I.cY I.cZ δ)
    ∃ (k' : ℕ) (hk' : k' < S'.length), U ⊆ expandIcc (S'[k']'hk').set ε' := by
  intro I S'
  have hε_pos : 0 < ε := hδ_pos.trans hδ_lt
  have hI : IsTypeBlWit g I.x I.y ε₀ r I.cX I.cY I.cZ := by
    have hv := hwit I (List.getElem_mem (by omega))
    rwa [SquareArea.validWit_def, hkind] at hv
  have hr_ge : ε₀ ≤ r :=
    (ENNReal.ofReal_le_ofReal_iff hI.r_pos.le).mp (hlmin.trans hI.lmin_le_r)
  have hinner : ε₀ ≤ (I.y - r) - (I.x + r) :=
    (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hI.u_lt_v.le)).mp (hlmin.trans hI.lmin_le_inner)
  have hε_le0 : ε ≤ ε₀ := by linarith [hI.eps_pos]
  by_cases hmj : m = j
  · refine step_contains_same_of_splits hS hj1 hj_lt hwit hlmin hε_pos hε_le0 hε'_nonneg ?_
    simpa only [hkind] using lem_Bl_splits hg hh (hI.mono hε_pos hε_le0)
      (by linarith [le_min hr_ge hinner]) hδ_pos hδ_lt hε'_nonneg hε'_le hdist
      (by simpa [hmj, I] using hU_sub) hU_sq
  · obtain ⟨hprev_y_le, hprev_eq, hprev_bl⟩ := typeBl_prev_bound hS hj1 hj_lt hkind hwit
    obtain ⟨hnext_x_eq, hnext_notBr⟩ := typeBl_next_x_eq hS hj_lt hkind
    let u := I.x + r; let v := I.y - r; let p := u + (v - u) / 3
    have hcongr : ∀ t, t < p - δ / 2 ∨ p + δ / 2 ≤ t →
        typeBlMod g I.x I.y r I.cX δ t = g t := by
      rintro t (ht | ht); exacts [typeBlMod_eq_self_of_lt ht, typeBlMod_eq_self_of_le ht]
    have hstep_prev :
        match (S[j - 1]'(by omega)).kind with
        | .typeA => Icc ((S[j - 1]'(by omega)).y - ε') ((S[j - 1]'(by omega)).y + ε) ⊆
            expandIcc (typeBlNewJa1 I.x I.y r I.cX I.cY I.cZ).set ε'
        | .typeBl r₁ => Icc ((S[j - 1]'(by omega)).y - r₁ - ε') ((S[j - 1]'(by omega)).y + ε) ⊆
            expandIcc (typeBlNewJa1 I.x I.y r I.cX I.cY I.cZ).set ε'
        | .typeBr _ => Icc ((S[j - 1]'(by omega)).y - ε') ((S[j - 1]'(by omega)).y + ε) ⊆
            expandIcc (typeBlNewJa1 I.x I.y r I.cX I.cY I.cZ).set ε' := by
      have hJa1 : expandIcc (typeBlNewJa1 I.x I.y r I.cX I.cY I.cZ).set ε' =
          Icc (I.x - ε') (I.x + r + ε') := by
        rw [typeBlNewJa1_set, expandIcc_Icc (by linarith [hI.r_pos])]
      cases hkP : (S[j - 1]'(by omega)).kind with
      | typeA =>
        have hPx := hprev_eq (by rw [hkP]; exact SquareAreaKind.not_isTypeBl_typeA)
        rw [hJa1]; exact Icc_subset_Icc (by linarith) (by linarith)
      | typeBl r₁ =>
        obtain ⟨hmid, hle⟩ := hprev_bl r₁ hkP
        rw [hJa1]; exact Icc_subset_Icc (by linarith) (by linarith)
      | typeBr r₁ =>
        have hPx := hprev_eq (by rw [hkP]; exact SquareAreaKind.not_isTypeBl_typeBr r₁)
        rw [hJa1]; exact Icc_subset_Icc (by linarith) (by linarith)
    have hstep_next :
        match (S[j + 1]'hj_lt).kind with
        | .typeA => Icc ((S[j + 1]'hj_lt).x - ε) ((S[j + 1]'hj_lt).x + ε') ⊆
            expandIcc (typeBlNewJa2 I.x I.y r I.cX I.cY I.cZ δ).set ε'
        | .typeBl _ => Icc ((S[j + 1]'hj_lt).x - ε) ((S[j + 1]'hj_lt).x + ε') ⊆
            expandIcc (typeBlNewJa2 I.x I.y r I.cX I.cY I.cZ δ).set ε'
        | .typeBr r₂ => Icc ((S[j + 1]'hj_lt).x - ε) ((S[j + 1]'hj_lt).x + r₂ + ε') ⊆
            expandIcc (typeBlNewJa2 I.x I.y r I.cX I.cY I.cZ δ).set ε' := by
      have hsub : Icc (v - ε) (v + ε') ⊆
          expandIcc (typeBlNewJa2 I.x I.y r I.cX I.cY I.cZ δ).set ε' := by
        rw [typeBlNewJa2_set, expandIcc_Icc (by linarith [hI.u_lt_v, hδ_lt, hε_le, hinner])]
        exact Icc_subset_Icc (by dsimp only [v]; linarith) (by dsimp only [v]; linarith)
      cases hkN : (S[j + 1]'hj_lt).kind with
      | typeA => simpa [← hnext_x_eq, v] using hsub
      | typeBl _ => simpa [← hnext_x_eq, v] using hsub
      | typeBr r₂ => exact absurd (hkN ▸ SquareAreaKind.isTypeBr_typeBr r₂) hnext_notBr
    exact step_contains_unmodified_of_ne hS hj1 hj_lt hm1 hm_lt hmj
      (typeBlMod_nullMeasurable hg _ _ _ _ _) hh hwit hlmin hδ_pos hδ_lt hε_le hε'_nonneg hε'_le
      hcongr (by dsimp only [p, u, v]; linarith) (by dsimp only [p, u, v]; linarith)
      hstep_prev hstep_next hdist hU_sub hU_sq

/-- Single-step abelian-square containment propagation after a type-$\mathrm{b}^{\mathrm{right}}$
modification of $S_j$. -/
theorem step_contains_abelianSquare_typeBr {g h : ℝ → Colour} {S : List SquareArea}
    {j m : ℕ} {r ε₀ δ ε ε' : ℝ} {U : Set ℝ}
    (hS : IsAdmissibleCovering g S) (hj1 : 1 ≤ j) (hj_lt : j + 1 < S.length)
    (hkind : (S[j]'(by omega)).kind = .typeBr r)
    (hm1 : 1 ≤ m) (hm_lt : m + 1 < S.length)
    (hg : NullMeasurable g volume) (hh : NullMeasurable h volume)
    (hwit : ∀ K ∈ S, K.ValidWit g ε₀) (hlmin : ENNReal.ofReal ε₀ ≤ lmin g)
    (hδ_pos : 0 < δ) (hδ_lt : δ < ε) (hε_le : ε ≤ ε₀ / 100)
    (hε'_nonneg : 0 ≤ ε') (hε'_le : ε' ≤ δ / 100)
    (hdist : distReal h (typeBrMod g (S[j]'(by omega)).x (S[j]'(by omega)).y r
      (S[j]'(by omega)).cX δ) ≤ ENNReal.ofReal ε')
    (hU_sub : U ⊆ expandIcc (S[m]'(by omega)).set ε) (hU_sq : IsAbelianSquare h U) :
    let I := S[j]'(by omega)
    let S' := replaceAt3 S j
      (typeBrNewJa2 I.x I.y r I.cX I.cY I.cZ δ)
      (typeBrNewJb I.x I.y r I.cX I.cY I.cZ δ)
      (typeBrNewJa1 I.x I.y r I.cX I.cY I.cZ)
    ∃ (k' : ℕ) (hk' : k' < S'.length), U ⊆ expandIcc (S'[k']'hk').set ε' := by
  intro I S'
  have hε_le0 : ε ≤ ε₀ := by linarith
  have hI : IsTypeBrWit g I.x I.y ε₀ r I.cX I.cY I.cZ := by
    have hv := hwit I (List.getElem_mem (by omega))
    rwa [SquareArea.validWit_def, hkind] at hv
  have hε_pos : 0 < ε := hδ_pos.trans hδ_lt
  have hr_ge : ε₀ ≤ r :=
    (ENNReal.ofReal_le_ofReal_iff hI.r_pos.le).mp (hlmin.trans hI.lmin_le_r)
  have hinner : ε₀ ≤ (I.y - r) - (I.x + r) :=
    (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hI.u_lt_v.le)).mp (hlmin.trans hI.lmin_le_inner)
  by_cases hmj : m = j
  · refine step_contains_same_of_splits hS hj1 hj_lt hwit hlmin hε_pos hε_le0 hε'_nonneg ?_
    simpa only [hkind] using lem_Br_splits hg hh (hI.mono hε_pos hε_le0)
      (by linarith [le_min hr_ge hinner]) hδ_pos hδ_lt hε'_nonneg hε'_le hdist
      (by simpa [hmj, I] using hU_sub) hU_sq
  · obtain ⟨hprev_y_eq, hprev_notBl⟩ := typeBr_prev_y_eq hS hj1 hj_lt hkind
    obtain ⟨hnext_x_ge, hnext_eq, hnext_br⟩ := typeBr_next_bound hS hj_lt hkind hwit
    let u := I.x + r; let v := I.y - r; let p := u + 2 * (v - u) / 3
    have hcongr : ∀ t, t < p - δ / 2 ∨ p + δ / 2 ≤ t →
        typeBrMod g I.x I.y r I.cX δ t = g t := by
      rintro t (ht | ht); exacts [typeBrMod_eq_self_of_lt ht, typeBrMod_eq_self_of_le ht]
    have hstep_prev :
        match (S[j - 1]'(by omega)).kind with
        | .typeA => Icc ((S[j - 1]'(by omega)).y - ε') ((S[j - 1]'(by omega)).y + ε) ⊆
            expandIcc (typeBrNewJa2 I.x I.y r I.cX I.cY I.cZ δ).set ε'
        | .typeBl r₁ => Icc ((S[j - 1]'(by omega)).y - r₁ - ε') ((S[j - 1]'(by omega)).y + ε) ⊆
            expandIcc (typeBrNewJa2 I.x I.y r I.cX I.cY I.cZ δ).set ε'
        | .typeBr _ => Icc ((S[j - 1]'(by omega)).y - ε') ((S[j - 1]'(by omega)).y + ε) ⊆
            expandIcc (typeBrNewJa2 I.x I.y r I.cX I.cY I.cZ δ).set ε' := by
      have hsub : Icc (u - ε') (u + ε) ⊆
          expandIcc (typeBrNewJa2 I.x I.y r I.cX I.cY I.cZ δ).set ε' := by
        rw [typeBrNewJa2_set, expandIcc_Icc (by linarith [hI.u_lt_v, hδ_lt, hε_le, hinner])]
        exact Icc_subset_Icc (by dsimp only [u]; linarith) (by dsimp only [u]; linarith)
      cases hkP : (S[j - 1]'(by omega)).kind with
      | typeA => simpa [hprev_y_eq, u] using hsub
      | typeBl r₁ => exact absurd (hkP ▸ SquareAreaKind.isTypeBl_typeBl r₁) hprev_notBl
      | typeBr _ => simpa [hprev_y_eq, u] using hsub
    have hstep_next :
        match (S[j + 1]'hj_lt).kind with
        | .typeA => Icc ((S[j + 1]'hj_lt).x - ε) ((S[j + 1]'hj_lt).x + ε') ⊆
            expandIcc (typeBrNewJa1 I.x I.y r I.cX I.cY I.cZ).set ε'
        | .typeBl _ => Icc ((S[j + 1]'hj_lt).x - ε) ((S[j + 1]'hj_lt).x + ε') ⊆
            expandIcc (typeBrNewJa1 I.x I.y r I.cX I.cY I.cZ).set ε'
        | .typeBr r₂ => Icc ((S[j + 1]'hj_lt).x - ε) ((S[j + 1]'hj_lt).x + r₂ + ε') ⊆
            expandIcc (typeBrNewJa1 I.x I.y r I.cX I.cY I.cZ).set ε' := by
      have hJa1 : expandIcc (typeBrNewJa1 I.x I.y r I.cX I.cY I.cZ).set ε' =
          Icc (I.y - r - ε') (I.y + ε') := by
        rw [typeBrNewJa1_set, expandIcc_Icc (by linarith [hI.r_pos])]
      cases hkN : (S[j + 1]'hj_lt).kind with
      | typeA =>
        have hNx := hnext_eq (by rw [hkN]; exact SquareAreaKind.not_isTypeBr_typeA)
        rw [hJa1]; exact Icc_subset_Icc (by linarith) (by linarith)
      | typeBl r₂ =>
        have hNx := hnext_eq (by rw [hkN]; exact SquareAreaKind.not_isTypeBr_typeBl r₂)
        rw [hJa1]; exact Icc_subset_Icc (by linarith) (by linarith)
      | typeBr r₂ =>
        obtain ⟨hmid, hle⟩ := hnext_br r₂ hkN
        rw [hJa1]; exact Icc_subset_Icc (by linarith) (by linarith)
    exact step_contains_unmodified_of_ne hS hj1 hj_lt hm1 hm_lt hmj
      (typeBrMod_nullMeasurable hg _ _ _ _ _) hh hwit hlmin hδ_pos hδ_lt hε_le hε'_nonneg hε'_le
      hcongr (by dsimp only [p, u, v]; linarith) (by dsimp only [p, u, v]; linarith)
      hstep_prev hstep_next hdist hU_sub hU_sq

end Papers.arxiv_2610_28376
