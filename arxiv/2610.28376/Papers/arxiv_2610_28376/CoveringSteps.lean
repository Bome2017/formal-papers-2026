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

public import Papers.arxiv_2610_28376.AdmissibleCoverings

/-!
# Admissible Covering Step Lemmas

This module proves preservation of `IsAdmissibleCovering` under overlap-free
type-$\mathrm{a}$ modifications (`lem:A-step-admissible`) and type-$\mathrm{b}$ modifications
(`lem:B-step-admissible`) from Subsection 4.5 (`sec:overlaps`) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.28376».ofReal_three_halves_lt_iff`: equivalence between
  `ENNReal.ofReal (3 * δ / 2) < L` and `ENNReal.ofReal δ < ENNReal.ofReal (2 / 3) * L`.
- `Papers.«arxiv-2610.28376».IsBlBlOverlap.end_add_eps_le`,
  `Papers.«arxiv-2610.28376».IsBrBrOverlap.sub_r_le_sub_eps`,
  `Papers.«arxiv-2610.28376».IsABrOverlap.x_le_sub_eps`: witness geometry bounds across
  admissible overlaps.
- `Papers.«arxiv-2610.28376».lem_A_step_admissible`: admissibility preservation for an
  overlap-free type-$\mathrm{a}$ modification (`lem:A-step-admissible`).
- `Papers.«arxiv-2610.28376».lem_B_step_admissible_left`,
  `Papers.«arxiv-2610.28376».lem_B_step_admissible_right`: admissibility preservation for
  type-$\mathrm{b}^{\mathrm{left}}$ and type-$\mathrm{b}^{\mathrm{right}}$ modifications
  (`lem:B-step-admissible`).

## Source correspondence

- `abelianSquares3colours_2026_10_16.tex` (`arXiv:2610.28376v1`), Subsection 4.5 (`sec:overlaps`,
  lines 1178–1231, `lem:A-step-admissible`, `lem:B-step-admissible`).

-/

public section

namespace Papers.arxiv_2610_28376

open Function MeasureTheory Set
open scoped ENNReal

/-! ### `lmin` bounds, overlap witness geometry, and colour compatibility -/

/-- Equivalence between `ENNReal.ofReal (3 * δ / 2) < L` and
`ENNReal.ofReal δ < ENNReal.ofReal (2 / 3) * L` for `δ ≥ 0`. -/
theorem ofReal_three_halves_lt_iff {δ : ℝ} (hδ : 0 ≤ δ) (L : ℝ≥0∞) :
    ENNReal.ofReal (3 * δ / 2) < L ↔ ENNReal.ofReal δ < ENNReal.ofReal (2 / 3) * L := by
  have hpos23 : (0 : ℝ≥0∞) < ENNReal.ofReal (2 / 3) := ENNReal.ofReal_pos.mpr (by norm_num)
  have htop23 : ENNReal.ofReal (2 / 3) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmul : ENNReal.ofReal δ = ENNReal.ofReal (3 * δ / 2) * ENNReal.ofReal (2 / 3) := by
    rw [← ENNReal.ofReal_mul (by linarith)]
    congr 1; ring
  constructor <;> intro h
  · rw [hmul, mul_comm (ENNReal.ofReal (2 / 3)) L]
    exact ENNReal.mul_lt_mul_left hpos23.ne' htop23 h
  · rw [hmul, mul_comm (ENNReal.ofReal (2 / 3)) L] at h
    by_contra hle
    push Not at hle
    exact not_le_of_gt h (mul_le_mul_left hle _)

private lemma lt_of_ofReal_lt_lmin_typeA {g : ℝ → Colour} {x y ε L : ℝ} {X Y Z : Colour}
    (hA : IsTypeAWit g x y ε X Y Z) (hL : ENNReal.ofReal L < lmin g) : L < y - x :=
  (ENNReal.ofReal_lt_ofReal_iff (sub_pos.mpr hA.lt)).mp (hL.trans_le hA.lmin_le_length)

private lemma lt_r_of_ofReal_lt_lmin_typeBl {g : ℝ → Colour} {x y ε r L : ℝ} {X Y Z : Colour}
    (hB : IsTypeBlWit g x y ε r X Y Z) (hL : ENNReal.ofReal L < lmin g) : L < r :=
  (ENNReal.ofReal_lt_ofReal_iff hB.r_pos).mp (hL.trans_le hB.lmin_le_r)

private lemma lt_inner_of_ofReal_lt_lmin_typeBl {g : ℝ → Colour} {x y ε r L : ℝ} {X Y Z : Colour}
    (hB : IsTypeBlWit g x y ε r X Y Z) (hL : ENNReal.ofReal L < lmin g) :
    L < (y - r) - (x + r) :=
  (ENNReal.ofReal_lt_ofReal_iff (sub_pos.mpr hB.u_lt_v)).mp (hL.trans_le hB.lmin_le_inner)

private lemma lt_r_of_ofReal_lt_lmin_typeBr {g : ℝ → Colour} {x y ε r L : ℝ} {X Y Z : Colour}
    (hB : IsTypeBrWit g x y ε r X Y Z) (hL : ENNReal.ofReal L < lmin g) : L < r :=
  (ENNReal.ofReal_lt_ofReal_iff hB.r_pos).mp (hL.trans_le hB.lmin_le_r)

private lemma lt_inner_of_ofReal_lt_lmin_typeBr {g : ℝ → Colour} {x y ε r L : ℝ} {X Y Z : Colour}
    (hB : IsTypeBrWit g x y ε r X Y Z) (hL : ENNReal.ofReal L < lmin g) :
    L < (y - r) - (x + r) :=
  (ENNReal.ofReal_lt_ofReal_iff (sub_pos.mpr hB.u_lt_v)).mp (hL.trans_le hB.lmin_le_inner)

/-- In an admissible $\mathrm{b}^{\mathrm{left}}$–$\mathrm{b}^{\mathrm{left}}$ overlap,
$I_1.y + \varepsilon_1 \le I_2.x + r_2$. -/
theorem IsBlBlOverlap.end_add_eps_le {g : ℝ → Colour} {I₁ I₂ : SquareArea} {r₁ r₂ ε₁ ε₂ : ℝ}
    (ho : IsBlBlOverlap I₁ I₂) (hk1 : I₁.kind = .typeBl r₁) (hk2 : I₂.kind = .typeBl r₂)
    (hv1 : I₁.ValidWit g ε₁) (hv2 : I₂.ValidWit g ε₂) :
    I₁.y + ε₁ ≤ I₂.x + r₂ := by
  rw [isBlBlOverlap_def] at ho
  rw [SquareArea.validWit_def, hk1] at hv1
  rw [SquareArea.validWit_def, hk2] at hv2
  rcases ho with ⟨r₁', r₂', hk1', hk2', _, hYc, _, -, hmid, -, -⟩
  have hr1 : r₁' = r₁ := SquareAreaKind.typeBl.inj (hk1'.symm.trans hk1)
  have hr2 : r₂' = r₂ := SquareAreaKind.typeBl.inj (hk2'.symm.trans hk2)
  subst r₁' r₂'
  by_contra hlt
  push Not at hlt
  have hmemY : I₂.x + r₂ ∈ Ico (I₁.y - r₁) (I₁.y + ε₁) := ⟨by linarith [hv2.r_pos], hlt⟩
  have hmemZ : I₂.x + r₂ ∈ Ico (I₂.x + r₂) (I₂.y - r₂) := ⟨le_rfl, hv2.u_lt_v⟩
  have h1 : g (I₂.x + r₂) = I₁.cY := hv1.eq_Y_right hmemY
  have h2 : g (I₂.x + r₂) = I₂.cZ := hv2.eq_Z hmemZ
  have hYZ : I₂.cY ≠ I₂.cZ := (isColourPerm_iff.mp hv2.isColourPerm).2.1
  exact hYZ (hYc.symm ▸ h1.symm.trans h2)

/-- In an admissible $\mathrm{b}^{\mathrm{right}}$–$\mathrm{b}^{\mathrm{right}}$ overlap,
$I_1.y - r_1 \le I_2.x - \varepsilon_2$. -/
theorem IsBrBrOverlap.sub_r_le_sub_eps {g : ℝ → Colour} {I₁ I₂ : SquareArea} {r₁ r₂ ε₁ ε₂ : ℝ}
    (ho : IsBrBrOverlap I₁ I₂) (hk1 : I₁.kind = .typeBr r₁) (hk2 : I₂.kind = .typeBr r₂)
    (hv1 : I₁.ValidWit g ε₁) (hv2 : I₂.ValidWit g ε₂) :
    I₁.y - r₁ ≤ I₂.x - ε₂ := by
  rw [isBrBrOverlap_def] at ho
  rw [SquareArea.validWit_def, hk1] at hv1
  rw [SquareArea.validWit_def, hk2] at hv2
  rcases ho with ⟨r₁', r₂', hk1', hk2', _, hYc, _, -, -, hmid, -⟩
  have hr1 : r₁' = r₁ := SquareAreaKind.typeBr.inj (hk1'.symm.trans hk1)
  have hr2 : r₂' = r₂ := SquareAreaKind.typeBr.inj (hk2'.symm.trans hk2)
  subst r₁' r₂'
  by_contra hlt
  push Not at hlt
  let t := max (I₁.x + r₁) (I₂.x - ε₂)
  have ht_lt : t < I₁.y - r₁ := max_lt hv1.u_lt_v hlt
  have hmemZ : t ∈ Ico (I₁.x + r₁) (I₁.y - r₁) := ⟨le_max_left _ _, ht_lt⟩
  have hmemY : t ∈ Ico (I₂.x - ε₂) (I₂.x + r₂) := ⟨le_max_right _ _, by linarith [hv1.r_pos]⟩
  have h1 : g t = I₁.cZ := hv1.eq_Z hmemZ
  have h2 : g t = I₂.cY := hv2.eq_Y_left hmemY
  have hYZ : I₁.cY ≠ I₁.cZ := (isColourPerm_iff.mp hv1.isColourPerm).2.1
  exact hYZ (hYc.symm ▸ h2.symm.trans h1)

/-- In an admissible $\mathrm{a}$–$\mathrm{b}^{\mathrm{right}}$ overlap,
$I_1.x \le I_2.x - \varepsilon_2$. -/
theorem IsABrOverlap.x_le_sub_eps {g : ℝ → Colour} {I₁ I₂ : SquareArea} {r₂ ε₁ ε₂ : ℝ}
    (ho : IsABrOverlap I₁ I₂) (hk2 : I₂.kind = .typeBr r₂)
    (hv1 : I₁.ValidWit g ε₁) (hv2 : I₂.ValidWit g ε₂) :
    I₁.x ≤ I₂.x - ε₂ := by
  rw [isABrOverlap_def] at ho
  rcases ho with ⟨r₂', hk1', hk2', _, hYc, _, -, -, hmid, -⟩
  rw [SquareArea.validWit_def, hk1'] at hv1
  rw [SquareArea.validWit_def, hk2] at hv2
  have hr2 : r₂' = r₂ := SquareAreaKind.typeBr.inj (hk2'.symm.trans hk2)
  subst r₂'
  by_contra hlt
  push Not at hlt
  let t := max (I₁.x - ε₁) (I₂.x - ε₂)
  have ht_lt : t < I₁.x := max_lt (by linarith [hv1.eps_pos]) hlt
  have h1 : g t = I₁.cX := hv1.eq_X ⟨le_max_left _ _, ht_lt⟩
  have h2 : g t = I₂.cY := hv2.eq_Y_left ⟨le_max_right _ _, by linarith [hv1.lt]⟩
  have hXY : I₁.cX ≠ I₁.cY := (isColourPerm_iff.mp hv1.isColourPerm).1
  exact hXY ((h1.symm.trans h2).trans hYc)

private lemma colour_match_overlapFree_rightA {g : ℝ → Colour} {I₁ I₂ : SquareArea} {ε₁ ε₂ : ℝ}
    (hfree : OverlapFree I₁ I₂) (hv1 : I₁.ValidWit g ε₁) (hv2 : I₂.ValidWit g ε₂)
    (hk2 : I₂.kind = .typeA) :
    (I₁.kind = .typeA → I₁.cX = I₂.cZ ∧ I₁.cY = I₂.cX ∧ I₁.cZ = I₂.cY) ∧
      (∀ r₁, I₁.kind = .typeBr r₁ → I₁.cX = I₂.cY ∧ I₁.cY = I₂.cX ∧ I₁.cZ = I₂.cZ) := by
  rw [overlapFree_def] at hfree
  rw [SquareArea.validWit_def, hk2] at hv2
  have hxy12 : I₁.y = I₂.x := hfree.2.1.symm
  have hperm2 := hv2.isColourPerm
  constructor
  · intro hk1
    rw [SquareArea.validWit_def, hk1] at hv1
    let t := max I₁.x (I₂.x - min ε₁ ε₂ / 2)
    have hmin_pos : 0 < min ε₁ ε₂ := lt_min hv1.eps_pos hv2.eps_pos
    have ht_lt : t < I₂.x := max_lt (by linarith [hv1.lt]) (by linarith)
    have ht_ge1 : I₁.x ≤ t := le_max_left _ _
    have ht_ge2 : I₂.x - ε₂ ≤ t :=
      (by linarith [min_le_right ε₁ ε₂, hmin_pos] : I₂.x - ε₂ ≤ I₂.x - min ε₁ ε₂ / 2).trans
        (le_max_right _ _)
    have hY_X : I₁.cY = I₂.cX :=
      (hv1.eq_Y ⟨ht_ge1, by linarith⟩).symm.trans (hv2.eq_X ⟨ht_ge2, ht_lt⟩)
    have hZ_Y : I₁.cZ = I₂.cY :=
      (hv1.eq_Z ⟨hxy12.le, by linarith [hv1.eps_pos]⟩).symm.trans
        (hv2.eq_Y ⟨le_rfl, hv2.lt⟩)
    exact ⟨hv1.isColourPerm.rot_left.eq_of_eq hperm2 hY_X hZ_Y, hY_X, hZ_Y⟩
  · intro r₁ hk1
    rw [SquareArea.validWit_def, hk1] at hv1
    let t := max (I₁.y - r₁) (I₂.x - min ε₁ ε₂ / 2)
    have hmin_pos : 0 < min ε₁ ε₂ := lt_min hv1.eps_pos hv2.eps_pos
    have ht_lt : t < I₂.x := max_lt (by linarith [hv1.r_pos]) (by linarith)
    have ht_ge1 : I₁.y - r₁ ≤ t := le_max_left _ _
    have ht_ge2 : I₂.x - ε₂ ≤ t :=
      (by linarith [min_le_right ε₁ ε₂, hmin_pos] : I₂.x - ε₂ ≤ I₂.x - min ε₁ ε₂ / 2).trans
        (le_max_right _ _)
    have hY_X : I₁.cY = I₂.cX :=
      (hv1.eq_Y_right ⟨ht_ge1, by linarith⟩).symm.trans (hv2.eq_X ⟨ht_ge2, ht_lt⟩)
    have hX_Y : I₁.cX = I₂.cY :=
      (hv1.eq_X ⟨hxy12.le, by linarith [hv1.eps_pos]⟩).symm.trans
        (hv2.eq_Y ⟨le_rfl, hv2.lt⟩)
    exact ⟨hX_Y, hY_X, hv1.isColourPerm.swap_first.eq_of_eq hperm2 hY_X hX_Y⟩

private lemma valid_of_congr_outside_mod {g g' : ℝ → Colour} {a b : ℝ} {I : SquareArea}
    (hv : I.Valid g) (hcongr : ∀ t, t < a ∨ b ≤ t → g' t = g t)
    (hdisj : I.y < a ∨ b < I.x) : I.Valid g' := by
  rw [SquareArea.valid_def] at hv ⊢
  obtain ⟨ε₀, hε₀⟩ := hv
  rcases hdisj with hy | hx
  · let μ := min ε₀ (a - I.y)
    have hμ : 0 < μ := lt_min hε₀.eps_pos (sub_pos.mpr hy)
    refine ⟨μ, (hε₀.mono hμ (min_le_left _ _)).congr_Ico fun t ht ↦ hcongr t (Or.inl ?_)⟩
    linarith [ht.2, min_le_right ε₀ (a - I.y)]
  · let μ := min ε₀ ((I.x - b) / 2)
    have hμ : 0 < μ := lt_min hε₀.eps_pos (by linarith)
    refine ⟨μ, (hε₀.mono hμ (min_le_left _ _)).congr_Ico fun t ht ↦ hcongr t (Or.inr ?_)⟩
    linarith [ht.1, min_le_right ε₀ ((I.x - b) / 2)]

private lemma IsAdmissibleCovering.not_typeBl_of_overlapFree {g : ℝ → Colour} {S : List SquareArea}
    (hS : IsAdmissibleCovering g S) {i : ℕ} (hi : i + 1 < S.length)
    (hfree : OverlapFree (S[i]'(by omega)) (S[i + 1]'hi)) :
    ¬ (S[i]'(by omega)).kind.isTypeBl := by
  intro hbl
  obtain ⟨_, ho⟩ := hS.bl_overlaps (by omega) hbl
  exact hfree.not_overlaps ho

private lemma IsAdmissibleCovering.not_typeBr_of_overlapFree {g : ℝ → Colour} {S : List SquareArea}
    (hS : IsAdmissibleCovering g S) {i : ℕ} (hi : i + 1 < S.length)
    (hfree : OverlapFree (S[i]'(by omega)) (S[i + 1]'hi)) :
    ¬ (S[i + 1]'hi).kind.isTypeBr := by
  intro hbr
  obtain ⟨_, ho⟩ := hS.br_overlaps hi hbr
  exact hfree.not_overlaps ho

private lemma admissiblePair_of_replaceAt3_outside {S : List SquareArea} {j i : ℕ}
    (hj : j < S.length) {J1 J2 J3 : SquareArea}
    (hp : ∀ k (hk : k + 1 < S.length), AdmissiblePair (S[k]'(by omega)) (S[k + 1]'hk))
    (hi : i + 1 < (replaceAt3 S j J1 J2 J3).length)
    (houtside : i + 1 < j ∨ j + 3 ≤ i) :
    AdmissiblePair ((replaceAt3 S j J1 J2 J3)[i]'(by omega))
      ((replaceAt3 S j J1 J2 J3)[i + 1]'hi) := by
  rw [replaceAt3_length hj] at hi
  rcases houtside with hlt | hge
  · rw [replaceAt3_getElem_lt hlt hj, replaceAt3_getElem_lt (by omega) hj]
    exact hp i (by omega)
  · rw [replaceAt3_getElem_ge hj hge (by omega), replaceAt3_getElem_ge hj (by omega) hi]
    simpa [show i - 2 + 1 = i + 1 - 2 by omega] using hp (i - 2) (by omega)

private lemma replaceAt3_last {S : List SquareArea} {j : ℕ} (hj : j < S.length)
    (hj_lt : j + 1 < S.length) (J1 J2 J3 : SquareArea) :
    (replaceAt3 S j J1 J2 J3)[(replaceAt3 S j J1 J2 J3).length - 1]'(by
      rw [replaceAt3_length hj]; omega) = S[S.length - 1]'(by omega) := by
  have h1 : (replaceAt3 S j J1 J2 J3).length - 1 = S.length + 1 := by
    rw [replaceAt3_length hj]; omega
  simp only [h1]
  rw [replaceAt3_getElem_ge hj (by omega) (by omega)]
  simp only [show S.length + 1 - 2 = S.length - 1 by omega]

private lemma isAdmissibleCovering_replaceAt3 {g g' : ℝ → Colour} {S : List SquareArea} {j : ℕ}
    (hS : IsAdmissibleCovering g S) (hj1 : 1 ≤ j) (hj_lt : j + 1 < S.length)
    {a b : ℝ} (hcongr : ∀ t, t < a ∨ b ≤ t → g' t = g t)
    (hleft : (S[j - 1]'(by omega)).y < a) (hright : b < (S[j + 1]'hj_lt).x)
    {J1 J2 J3 : SquareArea} (hv1 : J1.Valid g') (hv2 : J2.Valid g') (hv3 : J3.Valid g')
    (hp0 : AdmissiblePair (S[j - 1]'(by omega)) J1)
    (hp1 : AdmissiblePair J1 J2) (hp2 : AdmissiblePair J2 J3)
    (hp3 : AdmissiblePair J3 (S[j + 1]'hj_lt))
    (hbl_prev : (S[j - 1]'(by omega)).kind.isTypeBl → Overlaps (S[j - 1]'(by omega)) J1)
    (hbl1 : ¬ J1.kind.isTypeBl) (hbl2 : J2.kind.isTypeBl → Overlaps J2 J3)
    (hbl3 : ¬ J3.kind.isTypeBl)
    (hbr1 : J1.kind.isTypeBr → Overlaps (S[j - 1]'(by omega)) J1)
    (hbr2 : J2.kind.isTypeBr → Overlaps J1 J2) (hbr3 : ¬ J3.kind.isTypeBr)
    (hbr_next : (S[j + 1]'hj_lt).kind.isTypeBr → Overlaps J3 (S[j + 1]'hj_lt)) :
    IsAdmissibleCovering g' (replaceAt3 S j J1 J2 J3) := by
  have hj : j < S.length := by omega
  have hvalid_other : ∀ k (hk : k < S.length), k ≠ j → (S[k]'hk).Valid g' := by
    intro k hk hne
    refine valid_of_congr_outside_mod (hS.valid_getElem k hk) hcongr ?_
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · left; exact (hS.y_mono (i := k) (k := j - 1) (by omega) (by omega)).trans_lt hleft
    · right; exact hright.trans_le (hS.x_mono (i := j + 1) (k := k) (by omega) hk)
  rw [isAdmissibleCovering_def]
  refine ⟨by rw [replaceAt3_length hj]; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K hK
    rw [mem_replaceAt3_iff hj] at hK
    rcases hK with rfl | rfl | rfl | ⟨k, hk, hne, rfl⟩
    exacts [hv1, hv2, hv3, hvalid_other k hk hne]
  · rw [replaceAt3_getElem_lt hj1 hj]; exact hS.head_kind
  · rw [replaceAt3_last hj hj_lt]; exact hS.last_kind
  · intro i hi
    have hi_len := hi; rw [replaceAt3_length hj] at hi_len
    by_cases hi1 : i + 1 < j
    · exact admissiblePair_of_replaceAt3_outside hj hS.pair hi (Or.inl hi1)
    · by_cases hi_eq_prev : i + 1 = j
      · have hi_lt : i < j := by omega
        have hi_idx : i = j - 1 := by omega
        simp only [show i + 1 = j by omega]
        rw [replaceAt3_getElem_lt hi_lt hj, replaceAt3_getElem_eq hj]
        subst hi_idx; exact hp0
      · by_cases hi_j : i = j
        · subst hi_j
          rw [replaceAt3_getElem_eq hj, replaceAt3_getElem_succ hj]; exact hp1
        · by_cases hi_j1 : i = j + 1
          · subst hi_j1
            rw [replaceAt3_getElem_succ hj, replaceAt3_getElem_add_two hj]; exact hp2
          · by_cases hi_j2 : i = j + 2
            · subst hi_j2
              rw [replaceAt3_getElem_add_two hj, replaceAt3_getElem_ge hj (by omega) hi_len]
              simpa [show j + 2 + 1 - 2 = j + 1 by omega] using hp3
            · exact admissiblePair_of_replaceAt3_outside hj hS.pair hi (Or.inr (by omega))
  · intro i hi hbl
    have hi_len := hi; rw [replaceAt3_length hj] at hi_len
    by_cases hij : i < j
    · rw [replaceAt3_getElem_lt hij hj] at hbl
      by_cases hi_prev : i = j - 1
      · subst hi_prev
        refine ⟨by rw [replaceAt3_length hj]; omega, ?_⟩
        simp only [show j - 1 + 1 = j by omega]
        rw [replaceAt3_getElem_lt (by omega) hj, replaceAt3_getElem_eq hj]
        exact hbl_prev hbl
      · obtain ⟨h1, ho⟩ := hS.bl_overlaps (by omega) hbl
        refine ⟨by rw [replaceAt3_length hj]; omega, ?_⟩
        rw [replaceAt3_getElem_lt hij hj, replaceAt3_getElem_lt (by omega) hj]
        exact ho
    · by_cases hi_j : i = j
      · subst hi_j
        rw [replaceAt3_getElem_eq hj] at hbl; exact absurd hbl hbl1
      · by_cases hi_j1 : i = j + 1
        · subst hi_j1
          refine ⟨by rw [replaceAt3_length hj]; omega, ?_⟩
          rw [replaceAt3_getElem_succ hj, replaceAt3_getElem_add_two hj]
          exact hbl2 (by simpa [replaceAt3_getElem_succ hj] using hbl)
        · by_cases hi_j2 : i = j + 2
          · subst hi_j2
            rw [replaceAt3_getElem_add_two hj] at hbl; exact absurd hbl hbl3
          · rw [replaceAt3_getElem_ge hj (by omega) hi_len] at hbl
            obtain ⟨h1, ho⟩ := hS.bl_overlaps (by omega) hbl
            refine ⟨by rw [replaceAt3_length hj]; omega, ?_⟩
            rw [replaceAt3_getElem_ge hj (by omega) hi_len,
              replaceAt3_getElem_ge hj (by omega) (by omega)]
            simpa [show i + 1 - 2 = i - 2 + 1 by omega] using ho
  · intro i hi hbr
    have hi_len := hi; rw [replaceAt3_length hj] at hi_len
    by_cases hij : i < j
    · rw [replaceAt3_getElem_lt hij hj] at hbr
      obtain ⟨h0, ho⟩ := hS.br_overlaps (by omega) hbr
      refine ⟨h0, ?_⟩
      rw [replaceAt3_getElem_lt (by omega) hj, replaceAt3_getElem_lt hij hj]
      exact ho
    · by_cases hi_j : i = j
      · subst hi_j
        refine ⟨by omega, ?_⟩
        rw [replaceAt3_getElem_lt (by omega) hj, replaceAt3_getElem_eq hj]
        exact hbr1 (by simpa [replaceAt3_getElem_eq hj] using hbr)
      · by_cases hi_j1 : i = j + 1
        · subst hi_j1
          refine ⟨by omega, ?_⟩
          simp only [show j + 1 - 1 = j by omega]
          rw [replaceAt3_getElem_eq hj, replaceAt3_getElem_succ hj]
          exact hbr2 (by simpa [replaceAt3_getElem_succ hj] using hbr)
        · by_cases hi_j2 : i = j + 2
          · subst hi_j2
            rw [replaceAt3_getElem_add_two hj] at hbr; exact absurd hbr hbr3
          · by_cases hi_next : i = j + 3
            · subst hi_next
              refine ⟨by omega, ?_⟩
              simp only [show j + 3 - 1 = j + 2 by omega]
              rw [replaceAt3_getElem_add_two hj, replaceAt3_getElem_ge hj (by omega) hi_len]
              simpa [show j + 3 - 2 = j + 1 by omega] using hbr_next (by
                simpa [replaceAt3_getElem_ge hj (by omega) hi_len,
                  show j + 3 - 2 = j + 1 by omega] using hbr)
            · rw [replaceAt3_getElem_ge hj (by omega) hi_len] at hbr
              obtain ⟨h0, ho⟩ := hS.br_overlaps (by omega) hbr
              refine ⟨by omega, ?_⟩
              rw [replaceAt3_getElem_ge hj (by omega) (by omega),
                replaceAt3_getElem_ge hj (by omega) hi_len]
              simpa [show i - 1 - 2 = i - 2 - 1 by omega] using ho

/-! ### Construction step for overlap-free type $\mathrm{a}$ (`lem:A-step-admissible`) -/

/-- **Lemma (`lem:A-step-admissible`)**: Modifying an overlap-free interior type-$\mathrm{a}$
square area $I_j$ of an admissible square covering $S$ by $0 < \delta < 2\,\ell_{\min}(g)/3$
produces an admissible square covering for `typeAMod g I_j.x I_j.y I_j.cX I_j.cZ δ`. -/
theorem lem_A_step_admissible {g : ℝ → Colour} {S : List SquareArea} {j : ℕ} {δ : ℝ}
    (hS : IsAdmissibleCovering g S) (hj1 : 1 ≤ j) (hj_lt : j + 1 < S.length)
    (hkind : (S[j]'(by omega)).kind = .typeA)
    (hfreeL : OverlapFree (S[j - 1]'(by omega)) (S[j]'(by omega)))
    (hfreeR : OverlapFree (S[j]'(by omega)) (S[j + 1]'hj_lt))
    (hδ_pos : 0 < δ) (hδ_lmin : ENNReal.ofReal (3 * δ / 2) < lmin g) :
    let I := S[j]'(by omega)
    let g' := typeAMod g I.x I.y I.cX I.cZ δ
    let S' := replaceAt3 S j
      (typeANewJb1 I.x I.y I.cX I.cY I.cZ δ)
      (typeANewJb2 I.x I.y I.cX I.cY I.cZ δ)
      (typeANewJa I.x I.y I.cX I.cY I.cZ δ)
    IsAdmissibleCovering g' S' := by
  intro I g' S'
  have hj : j < S.length := by omega
  obtain ⟨ε₀, hε₀⟩ := (SquareArea.valid_def _ _).mp (hS.valid_getElem j hj)
  rw [SquareArea.validWit_def, hkind] at hε₀
  have hlen : 3 * δ / 2 < I.y - I.x := lt_of_ofReal_lt_lmin_typeA hε₀ hδ_lmin
  have hδ_two_thirds : δ < 2 * (I.y - I.x) / 3 := by linarith
  let ε₁ := 5 * δ / 4
  have hε₁_pos : 0 < ε₁ := by positivity
  have hε₁_lt : ENNReal.ofReal ε₁ < lmin g :=
    (ENNReal.ofReal_le_ofReal (by dsimp only [ε₁]; linarith)).trans_lt hδ_lmin
  have hA1 : IsTypeAWit g I.x I.y ε₁ I.cX I.cY I.cZ := hε₀.validWit_of_lt_lmin hε₁_pos hε₁_lt
  obtain ⟨hvJb1, hvJb2, hvJa⟩ := typeAMod_newAreas_valid hA1 hδ_pos (by dsimp only [ε₁]; linarith)
    hδ_two_thirds
  let p := I.x + (I.y - I.x) / 3
  have hp : p = I.x + (I.y - I.x) / 3 := rfl
  have hpa : I.x < p - δ / 2 := by dsimp only [p]; linarith
  have hpb : p + δ / 2 < I.y := by dsimp only [p]; linarith
  have hcongr : ∀ t, t < p - δ / 2 ∨ p + δ / 2 ≤ t → g' t = g t := by
    rintro t (ht | ht)
    · exact typeAMod_eq_self_of_lt ht
    · exact typeAMod_eq_self_of_le ht
  have hfreeL' := (overlapFree_def _ _).mp hfreeL
  have hfreeR' := (overlapFree_def _ _).mp hfreeR
  have hprev_notBl : ¬ (S[j - 1]'(by omega)).kind.isTypeBl :=
    hS.not_typeBl_of_overlapFree (i := j - 1) (by omega)
      (by simpa [show j - 1 + 1 = j by omega] using hfreeL)
  have hnext_notBr : ¬ (S[j + 1]'hj_lt).kind.isTypeBr :=
    hS.not_typeBr_of_overlapFree (i := j) hj_lt hfreeR
  obtain ⟨ε_prev, hε_prev⟩ := (SquareArea.valid_def _ _).mp (hS.valid_getElem (j - 1) (by omega))
  have hI_val1 : (S[j]'(by omega)).ValidWit g ε₁ := by
    rw [SquareArea.validWit_def, hkind]; exact hA1
  have hcol_prev := colour_match_overlapFree_rightA hfreeL hε_prev hI_val1 hkind
  have hprev_x_lt : (S[j - 1]'(by omega)).x < I.x - δ / 2 := by
    cases hpk : (S[j - 1]'(by omega)).kind with
    | typeA =>
      rw [SquareArea.validWit_def, hpk] at hε_prev
      have hlen_p := lt_of_ofReal_lt_lmin_typeA hε_prev hδ_lmin
      linarith [hfreeL'.2.1]
    | typeBl r₁ =>
      exfalso; rw [hpk] at hprev_notBl; exact hprev_notBl (SquareAreaKind.isTypeBl_typeBl r₁)
    | typeBr r₁ =>
      rw [SquareArea.validWit_def, hpk] at hε_prev
      have hr1 := lt_r_of_ofReal_lt_lmin_typeBr hε_prev hδ_lmin
      have huv1 := hε_prev.u_lt_v
      linarith [hε_prev.r_pos, hfreeL'.2.1]
  have hpair_prev_Jb1 : AdmissibleOverlap (S[j - 1]'(by omega))
      (typeANewJb1 I.x I.y I.cX I.cY I.cZ δ) := by
    rw [admissibleOverlap_def]
    cases hpk : (S[j - 1]'(by omega)).kind with
    | typeA =>
      obtain ⟨hX, hY, hZ⟩ := hcol_prev.1 hpk
      refine Or.inr (Or.inl ?_)
      rw [isABrOverlap_def]
      refine ⟨δ / 2, hpk, typeANewJb1_kind _ _ _ _ _ _, by simp [I, hX], by simp [I, hY],
        by simp [I, hZ], by simpa [I] using hprev_x_lt,
        by rw [typeANewJb1_x]; linarith [hfreeL'.2.1],
        by rw [typeANewJb1_x]; linarith [hfreeL'.2.1],
        by rw [typeANewJb1_x, typeANewJb1_y]; linarith [hp]⟩
    | typeBl r₁ =>
      exfalso; rw [hpk] at hprev_notBl; exact hprev_notBl (SquareAreaKind.isTypeBl_typeBl r₁)
    | typeBr r₁ =>
      obtain ⟨hX, hY, hZ⟩ := hcol_prev.2 r₁ hpk
      refine Or.inr (Or.inr (Or.inr ?_))
      rw [isBrBrOverlap_def]
      refine ⟨r₁, δ / 2, hpk, typeANewJb1_kind _ _ _ _ _ _, by simp [I, hZ], by simp [I, hY],
        by simp [I, hX], by simpa [I] using hprev_x_lt,
        by rw [typeANewJb1_x]; linarith [hfreeL'.2.1],
        by rw [typeANewJb1_x]; linarith [hfreeL'.2.1],
        by rw [typeANewJb1_x, typeANewJb1_y]; linarith [hp]⟩
  have hpair_Jb1_Jb2 : IsBrBrOverlap (typeANewJb1 I.x I.y I.cX I.cY I.cZ δ)
      (typeANewJb2 I.x I.y I.cX I.cY I.cZ δ) := by
    rw [isBrBrOverlap_def]
    refine ⟨δ / 2, δ / 4, typeANewJb1_kind _ _ _ _ _ _, typeANewJb2_kind _ _ _ _ _ _,
      by simp, by simp, by simp, ?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
  have hpair_Jb2_Ja : OverlapFree (typeANewJb2 I.x I.y I.cX I.cY I.cZ δ)
      (typeANewJa I.x I.y I.cX I.cY I.cZ δ) := by
    rw [overlapFree_def]; refine ⟨?_, ?_, ?_⟩ <;> simp <;> linarith
  have hpair_Ja_next : OverlapFree (typeANewJa I.x I.y I.cX I.cY I.cZ δ)
      (S[j + 1]'hj_lt) := by
    rw [overlapFree_def]
    refine ⟨by simp [I]; linarith [hp, hfreeR'.2.1], by simpa [I] using hfreeR'.2.1,
      by simpa [I] using hfreeR'.2.2⟩
  refine isAdmissibleCovering_replaceAt3 hS hj1 hj_lt hcongr (by linarith [hfreeL'.2.1, hpa])
    (by linarith [hfreeR'.2.1, hpb]) hvJb1 hvJb2 hvJa
    ((admissiblePair_def _ _).mpr (Or.inr hpair_prev_Jb1))
    ((admissiblePair_def _ _).mpr (Or.inr ((admissibleOverlap_def _ _).mpr
      (Or.inr (Or.inr (Or.inr hpair_Jb1_Jb2))))))
    ((admissiblePair_def _ _).mpr (Or.inl hpair_Jb2_Ja))
    ((admissiblePair_def _ _).mpr (Or.inl hpair_Ja_next))
    (fun h ↦ absurd h hprev_notBl)
    (by rw [typeANewJb1_kind]; exact SquareAreaKind.not_isTypeBl_typeBr _)
    (fun h ↦ by rw [typeANewJb2_kind] at h; exact absurd h (SquareAreaKind.not_isTypeBl_typeBr _))
    (by rw [typeANewJa_kind]; exact SquareAreaKind.not_isTypeBl_typeA)
    (fun _ ↦ hpair_prev_Jb1.overlaps)
    (fun _ ↦ hpair_Jb1_Jb2.overlaps)
    (by rw [typeANewJa_kind]; exact SquareAreaKind.not_isTypeBr_typeA)
    (fun h ↦ absurd h hnext_notBr)

/-! ### Construction step for type $\mathrm{b}$ (`lem:B-step-admissible`) -/

/-- **Lemma (`lem:B-step-admissible`, left case)**: Modifying an interior
type-$\mathrm{b}^{\mathrm{left}}$ square area $I_j$ of an admissible square covering $S$ by
$0 < \delta < 2\,\ell_{\min}(g)/3$ produces an admissible square covering for
`typeBlMod g I_j.x I_j.y r I_j.cX δ`. -/
theorem lem_B_step_admissible_left {g : ℝ → Colour} {S : List SquareArea} {j : ℕ} {r δ : ℝ}
    (hS : IsAdmissibleCovering g S) (hj1 : 1 ≤ j) (hj_lt : j + 1 < S.length)
    (hkind : (S[j]'(by omega)).kind = .typeBl r)
    (hδ_pos : 0 < δ) (hδ_lmin : ENNReal.ofReal (3 * δ / 2) < lmin g) :
    let I := S[j]'(by omega)
    let g' := typeBlMod g I.x I.y r I.cX δ
    let S' := replaceAt3 S j
      (typeBlNewJa1 I.x I.y r I.cX I.cY I.cZ)
      (typeBlNewJb I.x I.y r I.cX I.cY I.cZ δ)
      (typeBlNewJa2 I.x I.y r I.cX I.cY I.cZ δ)
    IsAdmissibleCovering g' S' := by
  intro I g' S'
  have hj : j < S.length := by omega
  obtain ⟨ε₀, hε₀⟩ := (SquareArea.valid_def _ _).mp (hS.valid_getElem j hj)
  have hI_val : I.ValidWit g ε₀ := hε₀
  rw [SquareArea.validWit_def, hkind] at hε₀
  have hinner : 3 * δ / 2 < (I.y - r) - (I.x + r) := lt_inner_of_ofReal_lt_lmin_typeBl hε₀ hδ_lmin
  have hδ_lt_two_thirds : δ < 2 * ((I.y - r) - (I.x + r)) / 3 := by linarith
  obtain ⟨hvJa1, hvJb, hvJa2⟩ := typeBlMod_newAreas_valid hε₀ hδ_pos hδ_lt_two_thirds
  let u := I.x + r
  let v := I.y - r
  let p := u + (v - u) / 3
  have hpa : u < p - δ / 2 := by dsimp only [p, u, v]; linarith
  have hpb : p + δ / 2 < v := by dsimp only [p, u, v]; linarith
  have hcongr : ∀ t, t < p - δ / 2 ∨ p + δ / 2 ≤ t → g' t = g t := by
    rintro t (ht | ht)
    · exact typeBlMod_eq_self_of_lt ht
    · exact typeBlMod_eq_self_of_le ht
  have hoR : Overlaps I (S[j + 1]'hj_lt) := by
    obtain ⟨_, ho⟩ := hS.bl_overlaps hj (by rw [hkind]; exact SquareAreaKind.isTypeBl_typeBl r)
    exact ho
  have hoR' := (overlaps_def _ _).mp hoR
  have hadmR := (hS.pair j hj_lt).admissibleOverlap_of_overlaps hoR
  rw [admissibleOverlap_def] at hadmR
  have hnext_x_eq : (S[j + 1]'hj_lt).x = v := by
    rcases hadmR with h1 | h2 | h3 | h4
    · rw [isBlAOverlap_def] at h1
      rcases h1 with ⟨r₁, hk1, -, -, -, -, -, hmid, -⟩
      have hr1 : r₁ = r := SquareAreaKind.typeBl.inj (hk1.symm.trans hkind)
      subst r₁; exact hmid.symm
    · rw [isABrOverlap_def] at h2
      rcases h2 with ⟨_, hk1, -⟩
      exact absurd (hk1.symm.trans hkind) (by intro h; cases h)
    · rw [isBlBlOverlap_def] at h3
      rcases h3 with ⟨r₁, _, hk1, -, -, -, -, -, hmid, -⟩
      have hr1 : r₁ = r := SquareAreaKind.typeBl.inj (hk1.symm.trans hkind)
      subst r₁; exact hmid.symm
    · rw [isBrBrOverlap_def] at h4
      rcases h4 with ⟨_, _, hk1, -⟩
      exact absurd (hk1.symm.trans hkind) (by intro h; cases h)
  have hnext_notBr : ¬ (S[j + 1]'hj_lt).kind.isTypeBr := by
    rcases hadmR with h1 | h2 | h3 | h4
    · rw [isBlAOverlap_def] at h1; rcases h1 with ⟨_, _, hk2, -⟩
      rw [hk2]; exact SquareAreaKind.not_isTypeBr_typeA
    · rw [isABrOverlap_def] at h2; rcases h2 with ⟨_, hk1, -⟩
      exact absurd (hk1.symm.trans hkind) (by intro h; cases h)
    · rw [isBlBlOverlap_def] at h3; rcases h3 with ⟨_, _, _, hk2, -⟩
      rw [hk2]; exact SquareAreaKind.not_isTypeBr_typeBl _
    · rw [isBrBrOverlap_def] at h4; rcases h4 with ⟨_, _, hk1, -⟩
      exact absurd (hk1.symm.trans hkind) (by intro h; cases h)
  have hpairL : AdmissiblePair (S[j - 1]'(by omega)) I := by
    simpa [show j - 1 + 1 = j by omega] using hS.pair (j - 1) (by omega)
  have hprev_y_lt : (S[j - 1]'(by omega)).y < u := by
    rw [admissiblePair_def] at hpairL
    rcases hpairL with hf | ha
    · rw [overlapFree_def] at hf; linarith [hf.2.1, hε₀.r_pos]
    · rw [admissibleOverlap_def] at ha
      rcases ha with h1 | h2 | h3 | h4
      · rw [isBlAOverlap_def] at h1; rcases h1 with ⟨_, _, hk2, -⟩
        exact absurd (hk2.symm.trans hkind) (by intro h; cases h)
      · rw [isABrOverlap_def] at h2; rcases h2 with ⟨_, _, hk2, -⟩
        exact absurd (hk2.symm.trans hkind) (by intro h; cases h)
      · obtain ⟨ε_prev, hε_prev⟩ :=
          (SquareArea.valid_def _ _).mp (hS.valid_getElem (j - 1) (by omega))
        have h3' := h3
        rw [isBlBlOverlap_def] at h3
        rcases h3 with ⟨r₁, r₂, hk1, hk2, -⟩
        have hr2 : r₂ = r := SquareAreaKind.typeBl.inj (hk2.symm.trans hkind)
        subst r₂
        have hle := h3'.end_add_eps_le hk1 hkind hε_prev hI_val
        linarith [hε_prev.eps_pos]
      · rw [isBrBrOverlap_def] at h4; rcases h4 with ⟨_, _, _, hk2, -⟩
        exact absurd (hk2.symm.trans hkind) (by intro h; cases h)
  have hpair_prev_Ja1 : AdmissiblePair (S[j - 1]'(by omega))
      (typeBlNewJa1 I.x I.y r I.cX I.cY I.cZ) := by
    rw [admissiblePair_def] at hpairL ⊢
    rcases hpairL with hf | ha
    · rw [overlapFree_def] at hf
      refine Or.inl ?_; rw [overlapFree_def]
      exact ⟨by simpa using hf.1, by simp [hf.2.1], by simp; linarith [hf.2.1, hε₀.r_pos]⟩
    · rw [admissibleOverlap_def] at ha
      rcases ha with h1 | h2 | h3 | h4
      · rw [isBlAOverlap_def] at h1; rcases h1 with ⟨_, _, hk2, -⟩
        exact absurd (hk2.symm.trans hkind) (by intro h; cases h)
      · rw [isABrOverlap_def] at h2; rcases h2 with ⟨_, _, hk2, -⟩
        exact absurd (hk2.symm.trans hkind) (by intro h; cases h)
      · rw [isBlBlOverlap_def] at h3
        rcases h3 with ⟨r₁, r₂, hk1, hk2, hXc, hYc, hZc, h1, h2, h3, _⟩
        refine Or.inr ((admissibleOverlap_def _ _).mpr (Or.inl ?_))
        rw [isBlAOverlap_def]
        exact ⟨r₁, hk1, typeBlNewJa1_kind _ _ _ _ _ _, by simp [hXc], by simp [hYc], by simp [hZc],
          h1, by simpa using h2, by simpa using h3, by simpa [typeBlNewJa1_y] using hprev_y_lt⟩
      · rw [isBrBrOverlap_def] at h4; rcases h4 with ⟨_, _, _, hk2, -⟩
        exact absurd (hk2.symm.trans hkind) (by intro h; cases h)
  have hpair_Ja1_Jb : OverlapFree (typeBlNewJa1 I.x I.y r I.cX I.cY I.cZ)
      (typeBlNewJb I.x I.y r I.cX I.cY I.cZ δ) := by
    rw [overlapFree_def]; refine ⟨?_, ?_, ?_⟩ <;> simp <;> linarith [hε₀.r_pos, hε₀.u_lt_v]
  have hpair_Jb_Ja2 : IsBlAOverlap (typeBlNewJb I.x I.y r I.cX I.cY I.cZ δ)
      (typeBlNewJa2 I.x I.y r I.cX I.cY I.cZ δ) := by
    rw [isBlAOverlap_def]
    refine ⟨(v - u) / 3 - δ / 2, typeBlNewJb_kind _ _ _ _ _ _ _,
      typeBlNewJa2_kind _ _ _ _ _ _ _, by simp, by simp, by simp, ?_, ?_, ?_, ?_⟩ <;>
      simp [u, v] <;> linarith
  have hpair_Ja2_next : OverlapFree (typeBlNewJa2 I.x I.y r I.cX I.cY I.cZ δ)
      (S[j + 1]'hj_lt) := by
    rw [overlapFree_def]
    refine ⟨?_, ?_, ?_⟩ <;> simp [hnext_x_eq, v]
    · dsimp only [p, u, v] at hpb; linarith
    · linarith [hoR'.2.2]
  refine isAdmissibleCovering_replaceAt3 hS hj1 hj_lt hcongr (by linarith)
    (by linarith [hnext_x_eq, hpb]) hvJa1 hvJb hvJa2 hpair_prev_Ja1
    ((admissiblePair_def _ _).mpr (Or.inl hpair_Ja1_Jb))
    ((admissiblePair_def _ _).mpr (Or.inr ((admissibleOverlap_def _ _).mpr (Or.inl hpair_Jb_Ja2))))
    ((admissiblePair_def _ _).mpr (Or.inl hpair_Ja2_next))
    (fun hbl ↦ by
      obtain ⟨_, ho⟩ := hS.bl_overlaps (by omega) hbl
      have ho' : Overlaps (S[j - 1]'(by omega)) I := by
        simpa [show j - 1 + 1 = j by omega] using ho
      have ho_new : Overlaps (S[j - 1]'(by omega)) (typeBlNewJa1 I.x I.y r I.cX I.cY I.cZ) := by
        rw [overlaps_def] at ho' ⊢
        exact ⟨by simpa using ho'.1, by simpa using ho'.2.1, by simpa [u] using hprev_y_lt⟩
      exact (hpair_prev_Ja1.admissibleOverlap_of_overlaps ho_new).overlaps)
    (by rw [typeBlNewJa1_kind]; exact SquareAreaKind.not_isTypeBl_typeA)
    (fun _ ↦ hpair_Jb_Ja2.overlaps)
    (by rw [typeBlNewJa2_kind]; exact SquareAreaKind.not_isTypeBl_typeA)
    (fun h ↦ by rw [typeBlNewJa1_kind] at h; exact absurd h SquareAreaKind.not_isTypeBr_typeA)
    (fun h ↦ by rw [typeBlNewJb_kind] at h; exact absurd h (SquareAreaKind.not_isTypeBr_typeBl _))
    (by rw [typeBlNewJa2_kind]; exact SquareAreaKind.not_isTypeBr_typeA)
    (fun h ↦ absurd h hnext_notBr)

/-- **Lemma (`lem:B-step-admissible`, right case)**: Modifying an interior
type-$\mathrm{b}^{\mathrm{right}}$ square area $I_j$ of an admissible square covering $S$ by
$0 < \delta < 2\,\ell_{\min}(g)/3$ produces an admissible square covering for
`typeBrMod g I_j.x I_j.y r I_j.cX δ`. -/
theorem lem_B_step_admissible_right {g : ℝ → Colour} {S : List SquareArea} {j : ℕ} {r δ : ℝ}
    (hS : IsAdmissibleCovering g S) (hj1 : 1 ≤ j) (hj_lt : j + 1 < S.length)
    (hkind : (S[j]'(by omega)).kind = .typeBr r)
    (hδ_pos : 0 < δ) (hδ_lmin : ENNReal.ofReal (3 * δ / 2) < lmin g) :
    let I := S[j]'(by omega)
    let g' := typeBrMod g I.x I.y r I.cX δ
    let S' := replaceAt3 S j
      (typeBrNewJa2 I.x I.y r I.cX I.cY I.cZ δ)
      (typeBrNewJb I.x I.y r I.cX I.cY I.cZ δ)
      (typeBrNewJa1 I.x I.y r I.cX I.cY I.cZ)
    IsAdmissibleCovering g' S' := by
  intro I g' S'
  have hj : j < S.length := by omega
  obtain ⟨ε₀, hε₀⟩ := (SquareArea.valid_def _ _).mp (hS.valid_getElem j hj)
  have hI_val : I.ValidWit g ε₀ := hε₀
  rw [SquareArea.validWit_def, hkind] at hε₀
  have hinner : 3 * δ / 2 < (I.y - r) - (I.x + r) := lt_inner_of_ofReal_lt_lmin_typeBr hε₀ hδ_lmin
  have hδ_lt_two_thirds : δ < 2 * ((I.y - r) - (I.x + r)) / 3 := by linarith
  obtain ⟨hvJa1, hvJb, hvJa2⟩ := typeBrMod_newAreas_valid hε₀ hδ_pos hδ_lt_two_thirds
  let u := I.x + r
  let v := I.y - r
  let p := u + 2 * (v - u) / 3
  have hpa : u < p - δ / 2 := by dsimp only [p, u, v]; linarith
  have hpb : p + δ / 2 < v := by dsimp only [p, u, v]; linarith
  have hcongr : ∀ t, t < p - δ / 2 ∨ p + δ / 2 ≤ t → g' t = g t := by
    rintro t (ht | ht)
    · exact typeBrMod_eq_self_of_lt ht
    · exact typeBrMod_eq_self_of_le ht
  have hoL : Overlaps (S[j - 1]'(by omega)) I := by
    obtain ⟨_, ho⟩ := hS.br_overlaps hj (by rw [hkind]; exact SquareAreaKind.isTypeBr_typeBr r)
    exact ho
  have hoL' := (overlaps_def _ _).mp hoL
  have hadmL : AdmissibleOverlap (S[j - 1]'(by omega)) I := by
    have hp := hS.pair (j - 1) (by omega)
    have hp' : AdmissiblePair (S[j - 1]'(by omega)) I := by
      simpa [show j - 1 + 1 = j by omega] using hp
    exact hp'.admissibleOverlap_of_overlaps hoL
  rw [admissibleOverlap_def] at hadmL
  have hprev_y_eq : (S[j - 1]'(by omega)).y = u := by
    rcases hadmL with h1 | h2 | h3 | h4
    · rw [isBlAOverlap_def] at h1; rcases h1 with ⟨_, _, hk2, -⟩
      exact absurd (hk2.symm.trans hkind) (by intro h; cases h)
    · rw [isABrOverlap_def] at h2; rcases h2 with ⟨r₂, _, hk2, -, -, -, -, -, hmid, -⟩
      have hr2 : r₂ = r := SquareAreaKind.typeBr.inj (hk2.symm.trans hkind)
      subst r₂; exact hmid
    · rw [isBlBlOverlap_def] at h3; rcases h3 with ⟨_, _, _, hk2, -⟩
      exact absurd (hk2.symm.trans hkind) (by intro h; cases h)
    · rw [isBrBrOverlap_def] at h4; rcases h4 with ⟨_, r₂, _, hk2, -, -, -, -, -, hmid, -⟩
      have hr2 : r₂ = r := SquareAreaKind.typeBr.inj (hk2.symm.trans hkind)
      subst r₂; exact hmid
  have hprev_notBl : ¬ (S[j - 1]'(by omega)).kind.isTypeBl := by
    rcases hadmL with h1 | h2 | h3 | h4
    · rw [isBlAOverlap_def] at h1; rcases h1 with ⟨_, _, hk2, -⟩
      exact absurd (hk2.symm.trans hkind) (by intro h; cases h)
    · rw [isABrOverlap_def] at h2; rcases h2 with ⟨_, hk1, -⟩
      rw [hk1]; exact SquareAreaKind.not_isTypeBl_typeA
    · rw [isBlBlOverlap_def] at h3; rcases h3 with ⟨_, _, _, hk2, -⟩
      exact absurd (hk2.symm.trans hkind) (by intro h; cases h)
    · rw [isBrBrOverlap_def] at h4; rcases h4 with ⟨_, _, hk1, -⟩
      rw [hk1]; exact SquareAreaKind.not_isTypeBl_typeBr _
  have hnext_x_gt : v < (S[j + 1]'hj_lt).x := by
    have hpairR := hS.pair j hj_lt
    rw [admissiblePair_def] at hpairR
    rcases hpairR with hf | ha
    · rw [overlapFree_def] at hf; linarith [hf.2.1, hε₀.r_pos]
    · rw [admissibleOverlap_def] at ha
      rcases ha with h1 | h2 | h3 | h4
      · rw [isBlAOverlap_def] at h1; rcases h1 with ⟨_, hk1, -⟩
        exact absurd (hk1.symm.trans hkind) (by intro h; cases h)
      · rw [isABrOverlap_def] at h2; rcases h2 with ⟨_, hk1, -⟩
        exact absurd (hk1.symm.trans hkind) (by intro h; cases h)
      · rw [isBlBlOverlap_def] at h3; rcases h3 with ⟨_, _, hk1, -⟩
        exact absurd (hk1.symm.trans hkind) (by intro h; cases h)
      · obtain ⟨ε_next, hε_next⟩ := (SquareArea.valid_def _ _).mp (hS.valid_getElem (j + 1) hj_lt)
        have h4' := h4
        rw [isBrBrOverlap_def] at h4
        rcases h4 with ⟨r₁, r₂, hk1, hk2, -⟩
        have hr1 : r₁ = r := SquareAreaKind.typeBr.inj (hk1.symm.trans hkind)
        subst r₁
        have hle := h4'.sub_r_le_sub_eps hk1 hk2 hI_val hε_next
        linarith [hε_next.eps_pos]
  have hpair_prev_Ja2 : OverlapFree (S[j - 1]'(by omega))
      (typeBrNewJa2 I.x I.y r I.cX I.cY I.cZ δ) := by
    rw [overlapFree_def]
    refine ⟨?_, ?_, ?_⟩ <;> simp [hprev_y_eq, u]
    · linarith [hoL'.1]
    · dsimp only [p, u, v] at hpa; linarith
  have hpair_Ja2_Jb : IsABrOverlap (typeBrNewJa2 I.x I.y r I.cX I.cY I.cZ δ)
      (typeBrNewJb I.x I.y r I.cX I.cY I.cZ δ) := by
    rw [isABrOverlap_def]
    refine ⟨(v - u) / 3 - δ / 2, typeBrNewJa2_kind _ _ _ _ _ _ _,
      typeBrNewJb_kind _ _ _ _ _ _ _, by simp, by simp, by simp, ?_, ?_, ?_, ?_⟩ <;>
      simp [u, v] <;> linarith
  have hpair_Jb_Ja1 : OverlapFree (typeBrNewJb I.x I.y r I.cX I.cY I.cZ δ)
      (typeBrNewJa1 I.x I.y r I.cX I.cY I.cZ) := by
    rw [overlapFree_def]; refine ⟨?_, ?_, ?_⟩ <;> simp <;> linarith [hε₀.r_pos, hε₀.u_lt_v]
  have hpair_Ja1_next : AdmissiblePair (typeBrNewJa1 I.x I.y r I.cX I.cY I.cZ)
      (S[j + 1]'hj_lt) := by
    rw [admissiblePair_def]
    have hpairR := hS.pair j hj_lt
    rw [admissiblePair_def] at hpairR
    rcases hpairR with hf | ha
    · rw [overlapFree_def] at hf
      refine Or.inl ?_; rw [overlapFree_def]
      exact ⟨by simp; linarith [hf.2.1, hε₀.r_pos], by simpa using hf.2.1,
        by simpa using hf.2.2⟩
    · rw [admissibleOverlap_def] at ha
      rcases ha with h1 | h2 | h3 | h4
      · rw [isBlAOverlap_def] at h1; rcases h1 with ⟨_, hk1, -⟩
        exact absurd (hk1.symm.trans hkind) (by intro h; cases h)
      · rw [isABrOverlap_def] at h2; rcases h2 with ⟨_, hk1, -⟩
        exact absurd (hk1.symm.trans hkind) (by intro h; cases h)
      · rw [isBlBlOverlap_def] at h3; rcases h3 with ⟨_, _, hk1, -⟩
        exact absurd (hk1.symm.trans hkind) (by intro h; cases h)
      · rw [isBrBrOverlap_def] at h4
        rcases h4 with ⟨r₁, r₂, hk1, hk2, hXc, hYc, hZc, _, h2, h3, h4⟩
        refine Or.inr ((admissibleOverlap_def _ _).mpr (Or.inr (Or.inl ?_)))
        rw [isABrOverlap_def]
        exact ⟨r₂, typeBrNewJa1_kind _ _ _ _ _ _, hk2, by simpa using hXc, by simpa using hYc,
          by simpa using hZc, by simpa [typeBrNewJa1_x, v] using hnext_x_gt,
          by simpa using h2, by simpa using h3, h4⟩
  refine isAdmissibleCovering_replaceAt3 hS hj1 hj_lt hcongr (by linarith [hprev_y_eq, hpa])
    (hpb.trans hnext_x_gt) hvJa2 hvJb hvJa1
    ((admissiblePair_def _ _).mpr (Or.inl hpair_prev_Ja2))
    ((admissiblePair_def _ _).mpr (Or.inr ((admissibleOverlap_def _ _).mpr
      (Or.inr (Or.inl hpair_Ja2_Jb)))))
    ((admissiblePair_def _ _).mpr (Or.inl hpair_Jb_Ja1))
    hpair_Ja1_next
    (fun h ↦ absurd h hprev_notBl)
    (by rw [typeBrNewJa2_kind]; exact SquareAreaKind.not_isTypeBl_typeA)
    (fun h ↦ by rw [typeBrNewJb_kind] at h; exact absurd h (SquareAreaKind.not_isTypeBl_typeBr _))
    (by rw [typeBrNewJa1_kind]; exact SquareAreaKind.not_isTypeBl_typeA)
    (fun h ↦ by rw [typeBrNewJa2_kind] at h; exact absurd h SquareAreaKind.not_isTypeBr_typeA)
    (fun _ ↦ hpair_Ja2_Jb.overlaps)
    (by rw [typeBrNewJa1_kind]; exact SquareAreaKind.not_isTypeBr_typeA)
    (fun hbr ↦ by
      obtain ⟨_, ho⟩ := hS.br_overlaps hj_lt hbr
      have ho' : Overlaps I (S[j + 1]'hj_lt) := by
        simpa [show j + 1 - 1 = j by omega] using ho
      have ho_new : Overlaps (typeBrNewJa1 I.x I.y r I.cX I.cY I.cZ) (S[j + 1]'hj_lt) := by
        rw [overlaps_def] at ho' ⊢
        exact ⟨by simpa [v] using hnext_x_gt, by simpa using ho'.2.1, by simpa using ho'.2.2⟩
      exact (hpair_Ja1_next.admissibleOverlap_of_overlaps ho_new).overlaps)

end Papers.arxiv_2610_28376
