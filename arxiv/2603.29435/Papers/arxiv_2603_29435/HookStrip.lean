module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Accadia, Danilo Lewański, Sergej
   Monavari, "On the combinatorics of the refined 1-leg DT/PT correspondence", arXiv:2603.29435,
   https://arxiv.org/abs/2603.29435. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_29435.Basic
public import PaperLib.Combinatorics.Young.RimHookRemoval

/-!
# The Hook-to-Strip Bijection

This module constructs the explicit inverse to cell-indexed rim-hook removal and formalizes the
hook-to-strip bijection `S_{d, ℓ} ≃ S'_{d - ℓ, ℓ}` preserving hook hands, hook feet, content sets,
arm lengths, leg lengths, and hook types, together with its specialization to `d = ℓ` and the
explicit running example `(6, 4, 3, 3, 1, 1, 1) ↔ (6, 5, 5, 4, 4, 1, 1)` in Lean with standard
axioms.

## Main declarations

* `addExternalRimHookRowLen`, `addExternalRimHook`: explicit addition of an external rim strip
  bounded by an external cell `c' ∉ ν`, inverting `YoungDiagram.removeRimHook`.
* `contentSet_rimHookCells`, `contentSet_rimHookCells_addExternalRimHook`: the content set of any
  removed rim-hook strip equals the closed integer interval between its foot and hand contents,
  matching the corresponding external hook content set.
* `hookToStripEquivUncond`, `hookToStripEquiv`: the hook-to-strip bijection
  `InternalHookPair d ℓ ≃ ExternalHookPair (d - ℓ) ℓ`, with full preservation of `boxHand`,
  `boxFoot`, `contentSet`, `boxArmLength`, `boxLegLength`, `boxHookType`, `intHookType`, and
  `extHookType`.
* `lShape`, `internalHookPairDiagEquiv`, `internalHookPairDiagEquivNat`: specialization to
  `d = ℓ > 0` identifying `InternalHookPair d d`, `ExternalHookPair 0 d`, and L-shaped partitions
  `(c.2 + 1, 1^{c.1})` while preserving hook content sets.
* `figHookStripSmall`, `figHookStripLarge`, `example_fig_hook_strip`: explicit verification of
  `(6, 5, 5, 4, 4, 1, 1)` (size `26`, cell `(1, 1)`) matching `(6, 4, 3, 3, 1, 1, 1)` (size `19`,
  external cell `(4, 4)`), with hand `(1, 4)`, foot `(4, 1)`, and content set `[-3, 3]`.

## Source correspondence

* §1.3 (`thm:hooks:strips:intro`), §4.1 (`thm:hooks:strips`): `hookToStripEquiv`,
  `hookToStripEquivUncond`, and the hand/foot/content/hook-type invariance theorems.
* §4.1, first example (`d = ℓ`): `lShape`, `externalHookPairZeroEquiv`,
  `internalHookPairDiagEquiv`, `internalHookPairDiagEquivNat`.
* §4.1, second example and `fig:hook:strip`: `figHookStripSmall`, `figHookStripLarge`,
  `example_fig_hook_strip`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_29435

private theorem rowLen_le_of_notMem' {ν : YoungDiagram} {c' : ℕ × ℕ} (hc' : c' ∉ ν) :
    ν.rowLen c'.1 ≤ c'.2 :=
  not_lt.mp (fun h ↦ hc' (YoungDiagram.mem_iff_lt_rowLen.mpr h))

private theorem colLen_le_of_notMem' {ν : YoungDiagram} {c' : ℕ × ℕ} (hc' : c' ∉ ν) :
    ν.colLen c'.2 ≤ c'.1 :=
  not_lt.mp (fun h ↦ hc' (YoungDiagram.mem_iff_lt_colLen.mpr h))

private theorem intHand_eq (μ : YoungDiagram) (c : ℕ × ℕ) :
    intHand μ c = (c.1, μ.rowLen c.1 - 1) := rfl

private theorem intFoot_eq (μ : YoungDiagram) (c : ℕ × ℕ) :
    intFoot μ c = (μ.colLen c.2 - 1, c.2) := rfl

private theorem extArmEnd_eq (μ : YoungDiagram) (c : ℕ × ℕ) :
    extArmEnd μ c = (c.1, μ.rowLen c.1) := rfl

private theorem extLegEnd_eq (μ : YoungDiagram) (c : ℕ × ℕ) :
    extLegEnd μ c = (μ.colLen c.2, c.2) := rfl

private theorem intHookType_eq (μ : YoungDiagram) (x : InternalCell μ) :
    intHookType μ x = (μ.armLength x.1, μ.legLength x.1) := rfl

private theorem extHookType_eq (μ : YoungDiagram) (x : ExternalCell μ) :
    extHookType μ x = (extArmLength μ x.1, extLegLength μ x.1) := rfl

/-! ### Explicit external rim-hook strip addition -/

/-- Candidate `r`-th row length after adding to `ν` the external rim-hook strip determined by the
external cell `c'`: rows above `i = ν.colLen c'.2` and below `c'.1` keep `ν.rowLen r`, row `i`
becomes `c'.2 + 1`, and intermediate rows `i < r ≤ c'.1` become `ν.rowLen (r - 1) + 1`. -/
def addExternalRimHookRowLen (ν : YoungDiagram) (c' : ℕ × ℕ) (r : ℕ) : ℕ :=
  let i := ν.colLen c'.2
  if r < i then ν.rowLen r
  else if r = i then c'.2 + 1
  else if r ≤ c'.1 then ν.rowLen (r - 1) + 1
  else ν.rowLen r

theorem addExternalRimHookRowLen_def (ν : YoungDiagram) (c' : ℕ × ℕ) (r : ℕ) :
    addExternalRimHookRowLen ν c' r =
      let i := ν.colLen c'.2
      if r < i then ν.rowLen r
      else if r = i then c'.2 + 1
      else if r ≤ c'.1 then ν.rowLen (r - 1) + 1
      else ν.rowLen r := rfl

/-- When `c' ∉ ν`, `addExternalRimHookRowLen ν c'` is antitone. -/
theorem addExternalRimHookRowLen_anti {ν : YoungDiagram} {c' : ℕ × ℕ} (hc' : c' ∉ ν) :
    Antitone (addExternalRimHookRowLen ν c') := by
  refine antitone_nat_of_succ_le fun r ↦ ?_
  set i := ν.colLen c'.2
  have hcol : i ≤ c'.1 := colLen_le_of_notMem' hc'
  have hrow : ν.rowLen c'.1 ≤ c'.2 := rowLen_le_of_notMem' hc'
  have h_in : r < i → c'.2 < ν.rowLen r :=
    fun h ↦ YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr h)
  have h_out : ν.rowLen i ≤ c'.2 :=
    not_lt.mp fun h ↦ (lt_irrefl i)
      (YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr h))
  have hanti1 : ν.rowLen (r + 1) ≤ ν.rowLen r := ν.rowLen_anti r (r + 1) (Nat.le_succ r)
  rw [addExternalRimHookRowLen_def, addExternalRimHookRowLen_def]
  dsimp only
  rcases lt_trichotomy (r + 1) i with hlt | heq | hgt
  · have hr : r < i := by omega
    rw [ite_eq_left hlt, ite_eq_left hr]
    exact hanti1
  · have hr : r < i := by omega
    rw [ite_eq_right (by omega : ¬r + 1 < i), ite_eq_left heq, ite_eq_left hr]
    have := h_in hr
    omega
  · rcases le_or_gt (r + 1) c'.1 with hle | hgt'
    · rw [ite_eq_right (by omega : ¬r + 1 < i), ite_eq_right (by omega : r + 1 ≠ i),
        ite_eq_left hle, Nat.add_sub_cancel]
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hgt) with hri | hir
      · rw [← hri, ite_eq_right (lt_irrefl i), ite_eq_left rfl]
        omega
      · rw [ite_eq_right (by omega : ¬r < i), ite_eq_right (by omega : r ≠ i),
          ite_eq_left (by omega : r ≤ c'.1)]
        have := ν.rowLen_anti (r - 1) r (Nat.sub_le r 1)
        omega
    · rw [ite_eq_right (by omega : ¬r + 1 < i), ite_eq_right (by omega : r + 1 ≠ i),
        ite_eq_right (by omega : ¬r + 1 ≤ c'.1)]
      rcases eq_or_lt_of_le hcol with hic | hic
      · rcases eq_or_lt_of_le (by omega : i ≤ r) with hir | hir
        · have hanti' : ν.rowLen (i + 1) ≤ c'.2 :=
            (ν.rowLen_anti i (i + 1) (Nat.le_succ i)).trans h_out
          rw [← hir, ite_eq_right (lt_irrefl i), ite_eq_left rfl]
          omega
        · rw [ite_eq_right (by omega : ¬r < i), ite_eq_right (by omega : r ≠ i),
            ite_eq_right (by omega : ¬r ≤ c'.1)]
          exact hanti1
      · have hr : r = c'.1 ∨ c'.1 < r := by omega
        rcases hr with rfl | hcr
        · rw [ite_eq_right (by omega : ¬c'.1 < i), ite_eq_right (by omega : c'.1 ≠ i),
            ite_eq_left le_rfl]
          have := ν.rowLen_anti (c'.1 - 1) (c'.1 + 1) (by omega)
          omega
        · rw [ite_eq_right (by omega : ¬r < i), ite_eq_right (by omega : r ≠ i),
            ite_eq_right (by omega : ¬r ≤ c'.1)]
          exact hanti1

/-- Restriction of `addExternalRimHookRowLen ν c'` to `Fin (max (ν.colLen 0) (c'.1 + 1))` is
antitone when `c' ∉ ν`. -/
theorem addExternalRimHookRowLen_anti_fin {ν : YoungDiagram} {c' : ℕ × ℕ} (hc' : c' ∉ ν) :
    Antitone (fun r : Fin (max (ν.colLen 0) (c'.1 + 1)) ↦ addExternalRimHookRowLen ν c' r) :=
  fun _ _ h ↦ addExternalRimHookRowLen_anti hc' h

/-- Explicit external rim-hook strip addition: when `c' ∉ ν`, adds to `ν` the unique external rim
strip bounded by `extArmEnd ν c'` and `extLegEnd ν c'`; defaults to `ν` when `c' ∈ ν`. -/
def addExternalRimHook (ν : YoungDiagram) (c' : ℕ × ℕ) : YoungDiagram :=
  if hc' : c' ∉ ν then
    YoungDiagram.ofRowLensFin
      (fun r : Fin (max (ν.colLen 0) (c'.1 + 1)) ↦ addExternalRimHookRowLen ν c' r)
      (addExternalRimHookRowLen_anti_fin hc')
  else ν

theorem addExternalRimHook_def (ν : YoungDiagram) (c' : ℕ × ℕ) :
    addExternalRimHook ν c' =
      if hc' : c' ∉ ν then
        YoungDiagram.ofRowLensFin
          (fun r : Fin (max (ν.colLen 0) (c'.1 + 1)) ↦ addExternalRimHookRowLen ν c' r)
          (addExternalRimHookRowLen_anti_fin hc')
      else ν := rfl

@[simp, grind =]
theorem addExternalRimHook_of_mem {ν : YoungDiagram} {c' : ℕ × ℕ} (hc' : c' ∈ ν) :
    addExternalRimHook ν c' = ν := by
  rw [addExternalRimHook_def, dite_eq_right (not_not.mpr hc')]

@[simp, grind =]
theorem rowLen_addExternalRimHook {ν : YoungDiagram} {c' : ℕ × ℕ} (hc' : c' ∉ ν) (r : ℕ) :
    (addExternalRimHook ν c').rowLen r = addExternalRimHookRowLen ν c' r := by
  rw [addExternalRimHook_def, dite_eq_left hc']
  by_cases hr : r < max (ν.colLen 0) (c'.1 + 1)
  · exact YoungDiagram.rowLen_ofRowLensFin _ _ ⟨r, hr⟩
  · have hr' : max (ν.colLen 0) (c'.1 + 1) ≤ r := Nat.not_lt.mp hr
    have hr_col : ν.colLen 0 ≤ r := (le_max_left _ _).trans hr'
    have hr_c1 : c'.1 + 1 ≤ r := (le_max_right _ _).trans hr'
    have hcol : ν.colLen c'.2 ≤ c'.1 := colLen_le_of_notMem' hc'
    rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ hr', addExternalRimHookRowLen_def]
    dsimp only
    rw [ite_eq_right (by omega : ¬r < ν.colLen c'.2),
      ite_eq_right (by omega : r ≠ ν.colLen c'.2),
      ite_eq_right (by omega : ¬r ≤ c'.1)]
    exact (YoungDiagram.rowLen_eq_zero_of_colLen_le hr_col).symm

private theorem le_addExternalRimHookRowLen {ν : YoungDiagram} {c' : ℕ × ℕ} (hc' : c' ∉ ν)
    (r : ℕ) : ν.rowLen r ≤ addExternalRimHookRowLen ν c' r := by
  have hcol : ν.colLen c'.2 ≤ c'.1 := colLen_le_of_notMem' hc'
  have h_out : ν.rowLen (ν.colLen c'.2) ≤ c'.2 :=
    not_lt.mp fun h ↦ (lt_irrefl (ν.colLen c'.2))
      (YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr h))
  have hanti : ν.rowLen r ≤ ν.rowLen (r - 1) := ν.rowLen_anti (r - 1) r (Nat.sub_le r 1)
  rw [addExternalRimHookRowLen_def]
  dsimp only
  split_ifs with h1 h2 h3
  · exact le_rfl
  · rw [h2]; exact h_out.trans (Nat.le_succ _)
  · omega
  · exact le_rfl

/-- `ν` is always a subdiagram of `addExternalRimHook ν c'`. -/
theorem le_addExternalRimHook (ν : YoungDiagram) (c' : ℕ × ℕ) : ν ≤ addExternalRimHook ν c' := by
  by_cases hc' : c' ∈ ν
  · rw [addExternalRimHook_of_mem hc']
  · exact YoungDiagram.le_of_forall_rowLen_le fun r ↦ by
      rw [rowLen_addExternalRimHook hc']
      exact le_addExternalRimHookRowLen hc' r

/-- The rows strictly lengthened by `addExternalRimHook ν c'` form the interval
`[ν.colLen c'.2, c'.1]`. -/
theorem rowLen_lt_addExternalRimHook_iff {ν : YoungDiagram} {c' : ℕ × ℕ} (hc' : c' ∉ ν)
    (r : ℕ) :
    ν.rowLen r < (addExternalRimHook ν c').rowLen r ↔ ν.colLen c'.2 ≤ r ∧ r ≤ c'.1 := by
  have hcol : ν.colLen c'.2 ≤ c'.1 := colLen_le_of_notMem' hc'
  have h_out : ν.rowLen (ν.colLen c'.2) ≤ c'.2 :=
    not_lt.mp fun h ↦ (lt_irrefl (ν.colLen c'.2))
      (YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr h))
  have hanti : ν.rowLen r ≤ ν.rowLen (r - 1) := ν.rowLen_anti (r - 1) r (Nat.sub_le r 1)
  rw [rowLen_addExternalRimHook hc', addExternalRimHookRowLen_def]
  dsimp only
  split_ifs with h1 h2 h3
  · omega
  · rw [h2]; constructor <;> intro <;> omega
  · omega
  · omega

theorem rowLen_addExternalRimHook_colLen {ν : YoungDiagram} {c' : ℕ × ℕ} (hc' : c' ∉ ν) :
    (addExternalRimHook ν c').rowLen (ν.colLen c'.2) = c'.2 + 1 := by
  rw [rowLen_addExternalRimHook hc', addExternalRimHookRowLen_def]
  simp

theorem colLen_addExternalRimHook_rowLen {ν : YoungDiagram} {c' : ℕ × ℕ} (hc' : c' ∉ ν) :
    (addExternalRimHook ν c').colLen (ν.rowLen c'.1) = c'.1 + 1 := by
  have hcol : ν.colLen c'.2 ≤ c'.1 := colLen_le_of_notMem' hc'
  have hrow : ν.rowLen c'.1 ≤ c'.2 := rowLen_le_of_notMem' hc'
  have hanti : ν.rowLen c'.1 ≤ ν.rowLen (c'.1 - 1) :=
    ν.rowLen_anti (c'.1 - 1) c'.1 (Nat.sub_le _ _)
  have hanti1 : ν.rowLen (c'.1 + 1) ≤ ν.rowLen c'.1 :=
    ν.rowLen_anti c'.1 (c'.1 + 1) (Nat.le_succ _)
  rw [YoungDiagram.colLen, Nat.find_eq_iff]
  refine ⟨?_, fun n hn ↦ ?_⟩
  · rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, not_lt,
      rowLen_addExternalRimHook hc', addExternalRimHookRowLen_def]
    dsimp only
    split_ifs <;> omega
  · rw [not_not, YoungDiagram.mem_cells]
    have hlt : ν.rowLen c'.1 < (addExternalRimHook ν c').rowLen c'.1 :=
      (rowLen_lt_addExternalRimHook_iff hc' c'.1).mpr ⟨hcol, le_rfl⟩
    exact YoungDiagram.mem_iff_lt_rowLen.mpr
      (hlt.trans_le ((addExternalRimHook ν c').rowLen_anti n c'.1 (by omega)))

theorem mem_addExternalRimHook_corner {ν : YoungDiagram} {c' : ℕ × ℕ} (hc' : c' ∉ ν) :
    (ν.colLen c'.2, ν.rowLen c'.1) ∈ addExternalRimHook ν c' := by
  have hrow : ν.rowLen c'.1 ≤ c'.2 := rowLen_le_of_notMem' hc'
  rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_addExternalRimHook_colLen hc']
  omega

/-- Removing the rim hook at `(ν.colLen c'.2, ν.rowLen c'.1)` from `addExternalRimHook ν c'`
recovers `ν`. -/
@[simp, grind =]
theorem removeRimHook_addExternalRimHook {ν : YoungDiagram} {c' : ℕ × ℕ} (hc' : c' ∉ ν) :
    (addExternalRimHook ν c').removeRimHook (ν.colLen c'.2, ν.rowLen c'.1) = ν := by
  have hx := mem_addExternalRimHook_corner hc'
  have hcol := colLen_addExternalRimHook_rowLen hc'
  have hcol' : ν.colLen c'.2 ≤ c'.1 := colLen_le_of_notMem' hc'
  refine YoungDiagram.rowLen_injective (funext fun r ↦ ?_)
  rw [YoungDiagram.rowLen_removeRimHook hx, YoungDiagram.removeRimHookRowLen_def]
  dsimp only
  rw [hcol]
  rcases lt_trichotomy r c'.1 with hrc | rfl | hcr
  · by_cases hr : r < ν.colLen c'.2
    · rw [ite_eq_left hr, rowLen_addExternalRimHook hc', addExternalRimHookRowLen_def]
      dsimp only
      rw [ite_eq_left hr]
    · have hsub : r + 1 - 1 = r := Nat.add_sub_cancel r 1
      rw [ite_eq_right hr, ite_eq_left (by omega : r + 1 < c'.1 + 1),
        rowLen_addExternalRimHook hc', addExternalRimHookRowLen_def]
      dsimp only
      rw [ite_eq_right (by omega : ¬r + 1 < ν.colLen c'.2),
        ite_eq_right (by omega : r + 1 ≠ ν.colLen c'.2),
        ite_eq_left (by omega : r + 1 ≤ c'.1), hsub]
      omega
  · rw [ite_eq_right (by omega : ¬c'.1 < ν.colLen c'.2),
      ite_eq_right (by omega : ¬c'.1 + 1 < c'.1 + 1), ite_eq_left rfl]
  · rw [ite_eq_right (by omega : ¬r < ν.colLen c'.2),
      ite_eq_right (by omega : ¬r + 1 < c'.1 + 1),
      ite_eq_right (by omega : r + 1 ≠ c'.1 + 1),
      rowLen_addExternalRimHook hc', addExternalRimHookRowLen_def]
    dsimp only
    rw [ite_eq_right (by omega : ¬r < ν.colLen c'.2),
      ite_eq_right (by omega : r ≠ ν.colLen c'.2),
      ite_eq_right (by omega : ¬r ≤ c'.1)]

theorem armLength_addExternalRimHook {ν : YoungDiagram} {c' : ℕ × ℕ} (hc' : c' ∉ ν) :
    (addExternalRimHook ν c').armLength (ν.colLen c'.2, ν.rowLen c'.1) = extArmLength ν c' := by
  rw [YoungDiagram.armLength_def, rowLen_addExternalRimHook_colLen hc', extArmLength_eq]
  dsimp only
  omega

theorem legLength_addExternalRimHook {ν : YoungDiagram} {c' : ℕ × ℕ} (hc' : c' ∉ ν) :
    (addExternalRimHook ν c').legLength (ν.colLen c'.2, ν.rowLen c'.1) = extLegLength ν c' := by
  rw [YoungDiagram.legLength_def, colLen_addExternalRimHook_rowLen hc', extLegLength_eq]
  dsimp only
  omega

theorem hookLength_addExternalRimHook {ν : YoungDiagram} {c' : ℕ × ℕ} (hc' : c' ∉ ν) :
    (addExternalRimHook ν c').hookLength (ν.colLen c'.2, ν.rowLen c'.1) = extHookLength ν c' := by
  rw [YoungDiagram.hookLength_def, armLength_addExternalRimHook hc',
    legLength_addExternalRimHook hc', extHookLength_def]

theorem intHand_addExternalRimHook {ν : YoungDiagram} {c' : ℕ × ℕ} (hc' : c' ∉ ν) :
    intHand (addExternalRimHook ν c') (ν.colLen c'.2, ν.rowLen c'.1) = extLegEnd ν c' := by
  rw [intHand_eq, extLegEnd_eq, rowLen_addExternalRimHook_colLen hc']
  ext <;> simp

theorem intFoot_addExternalRimHook {ν : YoungDiagram} {c' : ℕ × ℕ} (hc' : c' ∉ ν) :
    intFoot (addExternalRimHook ν c') (ν.colLen c'.2, ν.rowLen c'.1) = extArmEnd ν c' := by
  rw [intFoot_eq, extArmEnd_eq, colLen_addExternalRimHook_rowLen hc']
  ext <;> simp

theorem card_addExternalRimHook {ν : YoungDiagram} {c' : ℕ × ℕ} (hc' : c' ∉ ν) :
    (addExternalRimHook ν c').card = ν.card + extHookLength ν c' := by
  have hx := mem_addExternalRimHook_corner hc'
  have hcard := YoungDiagram.card_removeRimHook_add_hookLength hx
  rw [removeRimHook_addExternalRimHook hc', hookLength_addExternalRimHook hc'] at hcard
  exact hcard.symm

theorem rimHookCells_addExternalRimHook_disjoint {ν : YoungDiagram} {c' : ℕ × ℕ} (hc' : c' ∉ ν) :
    Disjoint ν.cells
      ((addExternalRimHook ν c').rimHookCells (ν.colLen c'.2, ν.rowLen c'.1)) := by
  rw [Finset.disjoint_left]
  intro d hd1 hd2
  rw [YoungDiagram.mem_rimHookCells, removeRimHook_addExternalRimHook hc'] at hd2
  exact hd2.2.2 ((YoungDiagram.mem_cells _).mp hd1)

theorem cells_addExternalRimHook_eq_union {ν : YoungDiagram} {c' : ℕ × ℕ} (hc' : c' ∉ ν) :
    (addExternalRimHook ν c').cells =
      ν.cells ∪ (addExternalRimHook ν c').rimHookCells (ν.colLen c'.2, ν.rowLen c'.1) := by
  have hx := mem_addExternalRimHook_corner hc'
  ext d
  simp only [Finset.mem_union, YoungDiagram.mem_rimHookCells, removeRimHook_addExternalRimHook hc',
    YoungDiagram.mem_cells]
  refine ⟨fun hd ↦ ?_, fun h ↦
    h.elim (fun hdν ↦ le_addExternalRimHook ν c' hdν) (fun ⟨_, hd, _⟩ ↦ hd)⟩
  by_cases hdν : d ∈ ν
  · exact Or.inl hdν
  · exact Or.inr ⟨hx, hd, hdν⟩

private theorem injOn_cellContent_rimHookCells {μ : YoungDiagram} {x : ℕ × ℕ} (hx : x ∈ μ) :
    Set.InjOn cellContent (μ.rimHookCells x : Set (ℕ × ℕ)) := by
  have hrim := YoungDiagram.isRimHook_removeRimHook hx
  rintro ⟨r₁, k₁⟩ h1 ⟨r₂, k₂⟩ h2 hcontent
  rw [Finset.mem_coe, YoungDiagram.mem_rimHookCells] at h1 h2
  simp only [cellContent_mk] at hcontent
  rcases lt_trichotomy r₁ r₂ with hr | rfl | hr
  · exfalso
    have hk : k₁ + 1 ≤ k₂ := by omega
    have hdiag_mem : (r₁ + 1, k₁ + 1) ∈ μ := μ.up_left_mem (by omega) hk h2.2.1
    have hdiag_ν : (r₁ + 1, k₁ + 1) ∈ μ.removeRimHook x :=
      hrim.mem_succ_succ_of_notMem h1.2.1 h1.2.2 hdiag_mem
    exact h1.2.2 ((μ.removeRimHook x).up_left_mem (Nat.le_succ r₁) (Nat.le_succ k₁) hdiag_ν)
  · exact Prod.ext rfl (by omega)
  · exfalso
    have hk : k₂ + 1 ≤ k₁ := by omega
    have hdiag_mem : (r₂ + 1, k₂ + 1) ∈ μ := μ.up_left_mem (by omega) hk h1.2.1
    have hdiag_ν : (r₂ + 1, k₂ + 1) ∈ μ.removeRimHook x :=
      hrim.mem_succ_succ_of_notMem h2.2.1 h2.2.2 hdiag_mem
    exact h2.2.2 ((μ.removeRimHook x).up_left_mem (Nat.le_succ r₂) (Nat.le_succ k₂) hdiag_ν)

/-- The content set of any cell-indexed rim-hook strip `μ.rimHookCells x` is the closed integer
interval from `cellContent (intFoot μ x)` to `cellContent (intHand μ x)`. -/
theorem contentSet_rimHookCells {μ : YoungDiagram} {x : ℕ × ℕ} (hx : x ∈ μ) :
    contentSet (μ.rimHookCells x) =
      Finset.Icc (cellContent (intFoot μ x)) (cellContent (intHand μ x)) := by
  have hx_row : x.2 < μ.rowLen x.1 := YoungDiagram.mem_iff_lt_rowLen.mp hx
  have hx_col : x.1 < μ.colLen x.2 := YoungDiagram.mem_iff_lt_colLen.mp hx
  have hsub : contentSet (μ.rimHookCells x) ⊆
      Finset.Icc (cellContent (intFoot μ x)) (cellContent (intHand μ x)) := by
    intro z hz
    rw [mem_contentSet] at hz
    obtain ⟨⟨r, k⟩, hmem, rfl⟩ := hz
    rw [YoungDiagram.mem_rimHookCells] at hmem
    obtain ⟨_, hμ, hν⟩ := hmem
    have hk_lt : k < μ.rowLen r := YoungDiagram.mem_iff_lt_rowLen.mp hμ
    have hk_ge : (μ.removeRimHook x).rowLen r ≤ k :=
      not_lt.mp fun h ↦ hν (YoungDiagram.mem_iff_lt_rowLen.mpr h)
    have hr_mem : r ∈ μ.rimHookRows (μ.removeRimHook x) :=
      YoungDiagram.mem_rimHookRows.mpr (lt_of_le_of_lt hk_ge hk_lt)
    rw [YoungDiagram.rimHookRows_removeRimHook hx, Finset.mem_Icc] at hr_mem
    have hrow_anti : μ.rowLen r ≤ μ.rowLen x.1 := μ.rowLen_anti x.1 r hr_mem.1
    have hbot : (μ.removeRimHook x).rowLen (μ.colLen x.2 - 1) = x.2 := by
      rw [YoungDiagram.rowLen_removeRimHook hx, YoungDiagram.removeRimHookRowLen_def]
      split_ifs <;> omega
    have hν_anti :
        (μ.removeRimHook x).rowLen (μ.colLen x.2 - 1) ≤ (μ.removeRimHook x).rowLen r :=
      (μ.removeRimHook x).rowLen_anti r (μ.colLen x.2 - 1) hr_mem.2
    rw [Finset.mem_Icc, intFoot_eq, intHand_eq, cellContent_mk, cellContent_mk, cellContent_mk]
    omega
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [contentSet_def, Finset.card_image_of_injOn (injOn_cellContent_rimHookCells hx),
    YoungDiagram.card_rimHookCells_eq_hookLength hx, Int.card_Icc]
  have hdiff := cellContent_intHand_sub_intFoot hx
  omega

/-- The content set of `μ.rimHookCells x` coincides with that of `internalHook μ x`. -/
theorem contentSet_rimHookCells_eq_internalHook {μ : YoungDiagram} {x : ℕ × ℕ} (hx : x ∈ μ) :
    contentSet (μ.rimHookCells x) = contentSet (internalHook μ x) := by
  rw [contentSet_rimHookCells hx, contentSet_internalHook hx]

/-- The content set of the external rim strip added by `addExternalRimHook ν c'` coincides with
the content set of `externalHook ν c'`. -/
theorem contentSet_rimHookCells_addExternalRimHook {ν : YoungDiagram} {c' : ℕ × ℕ}
    (hc' : c' ∉ ν) :
    contentSet ((addExternalRimHook ν c').rimHookCells (ν.colLen c'.2, ν.rowLen c'.1)) =
      contentSet (externalHook ν c') := by
  rw [contentSet_rimHookCells (mem_addExternalRimHook_corner hc'),
    intFoot_addExternalRimHook hc', intHand_addExternalRimHook hc', contentSet_externalHook hc']

/-! ### Converse: rim-hook removal recovers external hook parameters -/

theorem rowLen_removeRimHook_extremal {μ : YoungDiagram} {i j : ℕ} (hx : (i, j) ∈ μ) :
    (μ.removeRimHook (i, j)).rowLen (μ.colLen j - 1) = j := by
  have hx_col : i < μ.colLen j := YoungDiagram.mem_iff_lt_colLen.mp hx
  rw [YoungDiagram.rowLen_removeRimHook hx, YoungDiagram.removeRimHookRowLen_def]
  dsimp only
  split_ifs <;> omega

theorem notMem_removeRimHook_extremal {μ : YoungDiagram} {i j : ℕ} (hx : (i, j) ∈ μ) :
    (μ.colLen j - 1, μ.rowLen i - 1) ∉ μ.removeRimHook (i, j) := by
  have hx_row : j < μ.rowLen i := YoungDiagram.mem_iff_lt_rowLen.mp hx
  rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_removeRimHook_extremal hx]
  omega

theorem colLen_removeRimHook_extremal {μ : YoungDiagram} {i j : ℕ} (hx : (i, j) ∈ μ) :
    (μ.removeRimHook (i, j)).colLen (μ.rowLen i - 1) = i := by
  have hx_row : j < μ.rowLen i := YoungDiagram.mem_iff_lt_rowLen.mp hx
  have hx_col : i < μ.colLen j := YoungDiagram.mem_iff_lt_colLen.mp hx
  rw [YoungDiagram.colLen, Nat.find_eq_iff]
  refine ⟨?_, fun n hn ↦ ?_⟩
  · rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, not_lt,
      YoungDiagram.rowLen_removeRimHook hx, YoungDiagram.removeRimHookRowLen_def]
    dsimp only
    have hanti : μ.rowLen (i + 1) ≤ μ.rowLen i := μ.rowLen_anti i (i + 1) (Nat.le_succ i)
    split_ifs <;> omega
  · rw [not_not, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
      YoungDiagram.rowLen_removeRimHook hx, YoungDiagram.removeRimHookRowLen_def]
    dsimp only
    rw [ite_eq_left hn]
    have hanti : μ.rowLen i ≤ μ.rowLen n := μ.rowLen_anti n i hn.le
    omega

/-- Adding back the external rim hook at `(μ.colLen j - 1, μ.rowLen i - 1)` to
`μ.removeRimHook (i, j)` recovers `μ`. -/
@[simp, grind =]
theorem addExternalRimHook_removeRimHook {μ : YoungDiagram} {i j : ℕ} (hx : (i, j) ∈ μ) :
    addExternalRimHook (μ.removeRimHook (i, j)) (μ.colLen j - 1, μ.rowLen i - 1) = μ := by
  have hx_row : j < μ.rowLen i := YoungDiagram.mem_iff_lt_rowLen.mp hx
  have hx_col : i < μ.colLen j := YoungDiagram.mem_iff_lt_colLen.mp hx
  have hc' : (μ.colLen j - 1, μ.rowLen i - 1) ∉ μ.removeRimHook (i, j) :=
    notMem_removeRimHook_extremal hx
  have hcol : (μ.removeRimHook (i, j)).colLen (μ.rowLen i - 1) = i :=
    colLen_removeRimHook_extremal hx
  refine YoungDiagram.rowLen_injective (funext fun r ↦ ?_)
  rw [rowLen_addExternalRimHook hc', addExternalRimHookRowLen_def]
  dsimp only
  rw [hcol]
  rcases lt_trichotomy r i with hri | hri | hir
  · rw [ite_eq_left hri, YoungDiagram.rowLen_removeRimHook hx, YoungDiagram.removeRimHookRowLen_def]
    dsimp only
    rw [ite_eq_left hri]
  · rw [hri, ite_eq_right (lt_irrefl i), ite_eq_left rfl]
    omega
  · by_cases hrc : r ≤ μ.colLen j - 1
    · have hr_pos : 0 < μ.rowLen r := by
        have hmem : (r, j) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
        have hjr : j < μ.rowLen r := YoungDiagram.mem_iff_lt_rowLen.mp hmem
        omega
      have hsub : r - 1 + 1 = r := by omega
      rw [ite_eq_right (by omega : ¬r < i), ite_eq_right (by omega : r ≠ i), ite_eq_left hrc,
        YoungDiagram.rowLen_removeRimHook hx, YoungDiagram.removeRimHookRowLen_def]
      dsimp only
      rw [ite_eq_right (by omega : ¬r - 1 < i), ite_eq_left (by omega : r - 1 + 1 < μ.colLen j),
        hsub]
      omega
    · rw [ite_eq_right (by omega : ¬r < i), ite_eq_right (by omega : r ≠ i), ite_eq_right hrc,
        YoungDiagram.rowLen_removeRimHook hx, YoungDiagram.removeRimHookRowLen_def]
      dsimp only
      split_ifs <;> omega

theorem extArmLength_removeRimHook {μ : YoungDiagram} {i j : ℕ} (hx : (i, j) ∈ μ) :
    extArmLength (μ.removeRimHook (i, j)) (μ.colLen j - 1, μ.rowLen i - 1) =
      μ.armLength (i, j) := by
  have hx_row : j < μ.rowLen i := YoungDiagram.mem_iff_lt_rowLen.mp hx
  rw [extArmLength_eq]
  dsimp only
  rw [rowLen_removeRimHook_extremal hx, YoungDiagram.armLength_def]
  dsimp only
  omega

theorem extLegLength_removeRimHook {μ : YoungDiagram} {i j : ℕ} (hx : (i, j) ∈ μ) :
    extLegLength (μ.removeRimHook (i, j)) (μ.colLen j - 1, μ.rowLen i - 1) =
      μ.legLength (i, j) := by
  have hx_col : i < μ.colLen j := YoungDiagram.mem_iff_lt_colLen.mp hx
  rw [extLegLength_eq]
  dsimp only
  rw [colLen_removeRimHook_extremal hx, YoungDiagram.legLength_def]
  dsimp only
  omega

theorem extHookLength_removeRimHook {μ : YoungDiagram} {i j : ℕ} (hx : (i, j) ∈ μ) :
    extHookLength (μ.removeRimHook (i, j)) (μ.colLen j - 1, μ.rowLen i - 1) =
      μ.hookLength (i, j) := by
  rw [extHookLength_def, extArmLength_removeRimHook hx, extLegLength_removeRimHook hx,
    YoungDiagram.hookLength_def]

/-! ### The Hook-to-Strip Bijection (`S_{d, ℓ} ≃ S'_{d - ℓ, ℓ}`) -/

/-- Unconditional hook-to-strip equivalence `InternalHookPair d ℓ ≃ ExternalHookPair (d - ℓ) ℓ`
valid for all `d, ℓ : ℤ` (both sides are empty unless `0 < ℓ ∧ ℓ ≤ d`). -/
def hookToStripEquivUncond (d ℓ : ℤ) : InternalHookPair d ℓ ≃ ExternalHookPair (d - ℓ) ℓ where
  toFun p :=
    let μ := p.1.1
    let i := p.1.2.1
    let j := p.1.2.2
    have hx : (i, j) ∈ μ := p.2.2.1
    ⟨(μ.removeRimHook (i, j), (μ.colLen j - 1, μ.rowLen i - 1)), by
      have hcard : (μ.removeRimHook (i, j)).card + μ.hookLength (i, j) = μ.card :=
        YoungDiagram.card_removeRimHook_add_hookLength hx
      have hp1 : (μ.card : ℤ) = d := p.2.1
      have hp2 : (μ.hookLength (i, j) : ℤ) = ℓ := p.2.2.2
      dsimp only
      omega,
      notMem_removeRimHook_extremal hx,
      by dsimp only; rw [extHookLength_removeRimHook hx]; exact p.2.2.2⟩
  invFun q :=
    let ν := q.1.1
    let c' := q.1.2
    have hc' : c' ∉ ν := q.2.2.1
    ⟨(addExternalRimHook ν c', (ν.colLen c'.2, ν.rowLen c'.1)), by
      have hcard : (addExternalRimHook ν c').card = ν.card + extHookLength ν c' :=
        card_addExternalRimHook hc'
      have hq1 : (ν.card : ℤ) = d - ℓ := q.2.1
      have hq2 : (extHookLength ν c' : ℤ) = ℓ := q.2.2.2
      dsimp only
      omega,
      mem_addExternalRimHook_corner hc',
      by dsimp only; rw [hookLength_addExternalRimHook hc']; exact q.2.2.2⟩
  left_inv p := by
    rcases p with ⟨⟨μ, ⟨i, j⟩⟩, hp⟩
    refine Subtype.ext (Prod.ext (addExternalRimHook_removeRimHook hp.2.1) ?_)
    exact Prod.ext (colLen_removeRimHook_extremal hp.2.1) (rowLen_removeRimHook_extremal hp.2.1)
  right_inv q := by
    rcases q with ⟨⟨ν, ⟨i', j'⟩⟩, hq⟩
    have hrow : ν.rowLen i' ≤ j' := rowLen_le_of_notMem' hq.2.1
    have hcol : ν.colLen j' ≤ i' := colLen_le_of_notMem' hq.2.1
    refine Subtype.ext (Prod.ext (removeRimHook_addExternalRimHook hq.2.1) ?_)
    dsimp only
    rw [colLen_addExternalRimHook_rowLen hq.2.1, rowLen_addExternalRimHook_colLen hq.2.1]
    exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)

/-- **Hook-to-Strip Bijection**: for `d ≥ ℓ > 0`, `S_{d, ℓ} ≃ S'_{d - ℓ, ℓ}` preserving hook
hands, hook feet, content sets, arm lengths, leg lengths, and hook types. -/
def hookToStripEquiv {d ℓ : ℤ} (_hℓ : 0 < ℓ) (_hd : ℓ ≤ d) :
    InternalHookPair d ℓ ≃ ExternalHookPair (d - ℓ) ℓ :=
  hookToStripEquivUncond d ℓ

@[simp, grind =]
theorem hookToStripEquivUncond_apply_diagram (d ℓ : ℤ) (p : InternalHookPair d ℓ) :
    (hookToStripEquivUncond d ℓ p).1.1 = p.1.1.removeRimHook p.1.2 := rfl

@[simp, grind =]
theorem hookToStripEquivUncond_apply_cell (d ℓ : ℤ) (p : InternalHookPair d ℓ) :
    (hookToStripEquivUncond d ℓ p).1.2 =
      (p.1.1.colLen p.1.2.2 - 1, p.1.1.rowLen p.1.2.1 - 1) := rfl

@[simp, grind =]
theorem hookToStripEquivUncond_symm_diagram (d ℓ : ℤ) (q : ExternalHookPair (d - ℓ) ℓ) :
    ((hookToStripEquivUncond d ℓ).symm q).1.1 = addExternalRimHook q.1.1 q.1.2 := rfl

@[simp, grind =]
theorem hookToStripEquivUncond_symm_cell (d ℓ : ℤ) (q : ExternalHookPair (d - ℓ) ℓ) :
    ((hookToStripEquivUncond d ℓ).symm q).1.2 =
      (q.1.1.colLen q.1.2.2, q.1.1.rowLen q.1.2.1) := rfl

@[simp, grind =]
theorem hookToStripEquiv_eq_uncond {d ℓ : ℤ} (hℓ : 0 < ℓ) (hd : ℓ ≤ d) :
    hookToStripEquiv hℓ hd = hookToStripEquivUncond d ℓ := rfl

theorem hookToStripEquivUncond_boxHand (d ℓ : ℤ) (p : InternalHookPair d ℓ) :
    let q := hookToStripEquivUncond d ℓ p
    boxHand q.1.1 q.1.2 = boxHand p.1.1 p.1.2 := by
  intro q
  have hp : p.1.2 ∈ p.1.1 := p.2.2.1
  have hq : q.1.2 ∉ q.1.1 := q.2.2.1
  rw [boxHand_of_notMem hq, boxHand_of_mem hp, extLegEnd_eq, intHand_eq,
    hookToStripEquivUncond_apply_diagram, hookToStripEquivUncond_apply_cell]
  exact Prod.ext (colLen_removeRimHook_extremal hp) rfl

theorem hookToStripEquivUncond_boxFoot (d ℓ : ℤ) (p : InternalHookPair d ℓ) :
    let q := hookToStripEquivUncond d ℓ p
    boxFoot q.1.1 q.1.2 = boxFoot p.1.1 p.1.2 := by
  intro q
  have hp : p.1.2 ∈ p.1.1 := p.2.2.1
  have hq : q.1.2 ∉ q.1.1 := q.2.2.1
  rw [boxFoot_of_notMem hq, boxFoot_of_mem hp, extArmEnd_eq, intFoot_eq,
    hookToStripEquivUncond_apply_diagram, hookToStripEquivUncond_apply_cell]
  exact Prod.ext rfl (rowLen_removeRimHook_extremal hp)

theorem hookToStripEquivUncond_contentSet (d ℓ : ℤ) (p : InternalHookPair d ℓ) :
    let q := hookToStripEquivUncond d ℓ p
    contentSet (boxHook q.1.1 q.1.2) = contentSet (boxHook p.1.1 p.1.2) := by
  intro q
  rw [contentSet_boxHook, contentSet_boxHook,
    hookToStripEquivUncond_boxHand d ℓ p, hookToStripEquivUncond_boxFoot d ℓ p]

theorem hookToStripEquivUncond_boxArmLength (d ℓ : ℤ) (p : InternalHookPair d ℓ) :
    let q := hookToStripEquivUncond d ℓ p
    boxArmLength q.1.1 q.1.2 = boxArmLength p.1.1 p.1.2 := by
  intro q
  have hp : p.1.2 ∈ p.1.1 := p.2.2.1
  have hq : q.1.2 ∉ q.1.1 := q.2.2.1
  rw [boxArmLength_of_notMem hq, boxArmLength_of_mem hp,
    hookToStripEquivUncond_apply_diagram, hookToStripEquivUncond_apply_cell]
  exact extArmLength_removeRimHook hp

theorem hookToStripEquivUncond_boxLegLength (d ℓ : ℤ) (p : InternalHookPair d ℓ) :
    let q := hookToStripEquivUncond d ℓ p
    boxLegLength q.1.1 q.1.2 = boxLegLength p.1.1 p.1.2 := by
  intro q
  have hp : p.1.2 ∈ p.1.1 := p.2.2.1
  have hq : q.1.2 ∉ q.1.1 := q.2.2.1
  rw [boxLegLength_of_notMem hq, boxLegLength_of_mem hp,
    hookToStripEquivUncond_apply_diagram, hookToStripEquivUncond_apply_cell]
  exact extLegLength_removeRimHook hp

theorem hookToStripEquivUncond_boxHookType (d ℓ : ℤ) (p : InternalHookPair d ℓ) :
    let q := hookToStripEquivUncond d ℓ p
    boxHookType q.1.1 q.1.2 = boxHookType p.1.1 p.1.2 := by
  intro q
  have hp : p.1.2 ∈ p.1.1 := p.2.2.1
  have hq : q.1.2 ∉ q.1.1 := q.2.2.1
  have hL : boxHookType q.1.1 q.1.2 = (extArmLength q.1.1 q.1.2, extLegLength q.1.1 q.1.2) :=
    (boxHookType_of_notMem ⟨q.1.2, hq⟩).trans (extHookType_eq q.1.1 ⟨q.1.2, hq⟩)
  have hR : boxHookType p.1.1 p.1.2 = (p.1.1.armLength p.1.2, p.1.1.legLength p.1.2) :=
    (boxHookType_of_mem ⟨p.1.2, hp⟩).trans (intHookType_eq p.1.1 ⟨p.1.2, hp⟩)
  rw [hL, hR, hookToStripEquivUncond_apply_diagram, hookToStripEquivUncond_apply_cell]
  exact Prod.ext (extArmLength_removeRimHook hp) (extLegLength_removeRimHook hp)

theorem hookToStripEquivUncond_hookType (d ℓ : ℤ) (p : InternalHookPair d ℓ) :
    let q := hookToStripEquivUncond d ℓ p
    extHookType q.1.1 ⟨q.1.2, q.2.2.1⟩ = intHookType p.1.1 ⟨p.1.2, p.2.2.1⟩ := by
  intro q
  have hp : p.1.2 ∈ p.1.1 := p.2.2.1
  have hL : extHookType q.1.1 ⟨q.1.2, q.2.2.1⟩ =
      (extArmLength q.1.1 q.1.2, extLegLength q.1.1 q.1.2) := rfl
  have hR : intHookType p.1.1 ⟨p.1.2, p.2.2.1⟩ =
      (p.1.1.armLength p.1.2, p.1.1.legLength p.1.2) := rfl
  rw [hL, hR, hookToStripEquivUncond_apply_diagram, hookToStripEquivUncond_apply_cell]
  exact Prod.ext (extArmLength_removeRimHook hp) (extLegLength_removeRimHook hp)

theorem hookToStripEquiv_boxHand {d ℓ : ℤ} (hℓ : 0 < ℓ) (hd : ℓ ≤ d)
    (p : InternalHookPair d ℓ) :
    let q := hookToStripEquiv hℓ hd p
    boxHand q.1.1 q.1.2 = boxHand p.1.1 p.1.2 :=
  hookToStripEquivUncond_boxHand d ℓ p

theorem hookToStripEquiv_boxFoot {d ℓ : ℤ} (hℓ : 0 < ℓ) (hd : ℓ ≤ d)
    (p : InternalHookPair d ℓ) :
    let q := hookToStripEquiv hℓ hd p
    boxFoot q.1.1 q.1.2 = boxFoot p.1.1 p.1.2 :=
  hookToStripEquivUncond_boxFoot d ℓ p

theorem hookToStripEquiv_contentSet {d ℓ : ℤ} (hℓ : 0 < ℓ) (hd : ℓ ≤ d)
    (p : InternalHookPair d ℓ) :
    let q := hookToStripEquiv hℓ hd p
    contentSet (boxHook q.1.1 q.1.2) = contentSet (boxHook p.1.1 p.1.2) :=
  hookToStripEquivUncond_contentSet d ℓ p

theorem hookToStripEquiv_boxArmLength {d ℓ : ℤ} (hℓ : 0 < ℓ) (hd : ℓ ≤ d)
    (p : InternalHookPair d ℓ) :
    let q := hookToStripEquiv hℓ hd p
    boxArmLength q.1.1 q.1.2 = boxArmLength p.1.1 p.1.2 :=
  hookToStripEquivUncond_boxArmLength d ℓ p

theorem hookToStripEquiv_boxLegLength {d ℓ : ℤ} (hℓ : 0 < ℓ) (hd : ℓ ≤ d)
    (p : InternalHookPair d ℓ) :
    let q := hookToStripEquiv hℓ hd p
    boxLegLength q.1.1 q.1.2 = boxLegLength p.1.1 p.1.2 :=
  hookToStripEquivUncond_boxLegLength d ℓ p

theorem hookToStripEquiv_boxHookType {d ℓ : ℤ} (hℓ : 0 < ℓ) (hd : ℓ ≤ d)
    (p : InternalHookPair d ℓ) :
    let q := hookToStripEquiv hℓ hd p
    boxHookType q.1.1 q.1.2 = boxHookType p.1.1 p.1.2 :=
  hookToStripEquivUncond_boxHookType d ℓ p

theorem hookToStripEquiv_hookType {d ℓ : ℤ} (hℓ : 0 < ℓ) (hd : ℓ ≤ d)
    (p : InternalHookPair d ℓ) :
    let q := hookToStripEquiv hℓ hd p
    extHookType q.1.1 ⟨q.1.2, q.2.2.1⟩ = intHookType p.1.1 ⟨p.1.2, p.2.2.1⟩ :=
  hookToStripEquivUncond_hookType d ℓ p

theorem hookToStripEquiv_symm_boxHand {d ℓ : ℤ} (hℓ : 0 < ℓ) (hd : ℓ ≤ d)
    (q : ExternalHookPair (d - ℓ) ℓ) :
    let p := (hookToStripEquiv hℓ hd).symm q
    boxHand p.1.1 p.1.2 = boxHand q.1.1 q.1.2 := by
  have h := (hookToStripEquiv_boxHand hℓ hd ((hookToStripEquiv hℓ hd).symm q)).symm
  simpa using h

theorem hookToStripEquiv_symm_boxFoot {d ℓ : ℤ} (hℓ : 0 < ℓ) (hd : ℓ ≤ d)
    (q : ExternalHookPair (d - ℓ) ℓ) :
    let p := (hookToStripEquiv hℓ hd).symm q
    boxFoot p.1.1 p.1.2 = boxFoot q.1.1 q.1.2 := by
  have h := (hookToStripEquiv_boxFoot hℓ hd ((hookToStripEquiv hℓ hd).symm q)).symm
  simpa using h

theorem hookToStripEquiv_symm_contentSet {d ℓ : ℤ} (hℓ : 0 < ℓ) (hd : ℓ ≤ d)
    (q : ExternalHookPair (d - ℓ) ℓ) :
    let p := (hookToStripEquiv hℓ hd).symm q
    contentSet (boxHook p.1.1 p.1.2) = contentSet (boxHook q.1.1 q.1.2) := by
  have h := (hookToStripEquiv_contentSet hℓ hd ((hookToStripEquiv hℓ hd).symm q)).symm
  simpa using h

theorem hookToStripEquiv_symm_boxHookType {d ℓ : ℤ} (hℓ : 0 < ℓ) (hd : ℓ ≤ d)
    (q : ExternalHookPair (d - ℓ) ℓ) :
    let p := (hookToStripEquiv hℓ hd).symm q
    boxHookType p.1.1 p.1.2 = boxHookType q.1.1 q.1.2 := by
  have h := (hookToStripEquiv_boxHookType hℓ hd ((hookToStripEquiv hℓ hd).symm q)).symm
  simpa using h

/-! ### Example (`d = ℓ`): L-shaped partitions and external hooks of `⊥` -/

private theorem lShape_fn_anti (a b : ℕ) :
    Antitone (fun r : Fin (b + 1) ↦ if r.1 = 0 then a + 1 else 1) := by
  intro r₁ r₂ h
  dsimp only
  by_cases h1 : r₁.1 = 0 <;> by_cases h2 : r₂.1 = 0
  · simp [h1, h2]
  · simp [h1, h2]
  · exfalso; have : r₁.1 ≤ r₂.1 := h; omega
  · simp [h1, h2]

/-- The L-shaped Young diagram `(a + 1, 1^b)` with top row of length `a + 1` and `b` additional
rows of length `1`. -/
def lShape (a b : ℕ) : YoungDiagram :=
  YoungDiagram.ofRowLensFin
    (fun r : Fin (b + 1) ↦ if r.1 = 0 then a + 1 else 1)
    (by
      intro r₁ r₂ h
      dsimp only
      by_cases h1 : r₁.1 = 0 <;> by_cases h2 : r₂.1 = 0
      · simp [h1, h2]
      · simp [h1, h2]
      · exfalso; have : r₁.1 ≤ r₂.1 := h; omega
      · simp [h1, h2])

@[simp, grind =]
theorem rowLen_lShape (a b r : ℕ) :
    (lShape a b).rowLen r = if r = 0 then a + 1 else if r ≤ b then 1 else 0 := by
  by_cases hr : r < b + 1
  · have hrow := YoungDiagram.rowLen_ofRowLensFin
      (fun r : Fin (b + 1) ↦ if r.1 = 0 then a + 1 else 1)
      (lShape_fn_anti a b) ⟨r, hr⟩
    change (lShape a b).rowLen r = if r = 0 then a + 1 else 1 at hrow
    rw [hrow]
    split_ifs <;> omega
  · have hr' : b + 1 ≤ r := Nat.not_lt.mp hr
    have hzero := YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le
      (fun r : Fin (b + 1) ↦ if r.1 = 0 then a + 1 else 1)
      (lShape_fn_anti a b) hr'
    change (lShape a b).rowLen r = 0 at hzero
    rw [hzero]
    split_ifs <;> omega

@[simp, grind =]
theorem colLen_lShape_zero (a b : ℕ) : (lShape a b).colLen 0 = b + 1 := by
  rw [YoungDiagram.colLen, Nat.find_eq_iff]
  refine ⟨?_, fun n hn ↦ ?_⟩
  · rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, rowLen_lShape,
      ite_eq_right (Nat.succ_ne_zero b), ite_eq_right (Nat.not_succ_le_self b)]
    exact Nat.not_lt_zero 0
  · rw [not_not, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, rowLen_lShape]
    by_cases hn0 : n = 0
    · rw [ite_eq_left hn0]; omega
    · rw [ite_eq_right hn0, ite_eq_left (by omega : n ≤ b)]; omega

@[simp, grind =]
theorem card_lShape (a b : ℕ) : (lShape a b).card = a + b + 1 := by
  rw [YoungDiagram.card_eq_sum_range_rowLen (lShape a b) (by rw [colLen_lShape_zero]),
    Finset.sum_range_succ']
  have hsum : ∑ r ∈ Finset.range b, (lShape a b).rowLen (r + 1) = b := by
    have hcongr : ∑ r ∈ Finset.range b, (lShape a b).rowLen (r + 1) =
        ∑ _r ∈ Finset.range b, 1 := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      rw [rowLen_lShape, ite_eq_right (Nat.succ_ne_zero r), ite_eq_left (by omega : r + 1 ≤ b)]
    rw [hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  rw [hsum, rowLen_lShape, ite_eq_left rfl]
  omega

theorem mem_lShape_zero_zero (a b : ℕ) : (0, 0) ∈ lShape a b := by
  rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_lShape]
  simp

@[simp, grind =]
theorem hookLength_lShape_zero_zero (a b : ℕ) : (lShape a b).hookLength (0, 0) = a + b + 1 := by
  rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def,
    rowLen_lShape, colLen_lShape_zero]
  simp

theorem addExternalRimHook_bot (c : ℕ × ℕ) :
    addExternalRimHook (⊥ : YoungDiagram) c = lShape c.2 c.1 := by
  have hc : c ∉ (⊥ : YoungDiagram) := YoungDiagram.notMem_bot c
  refine YoungDiagram.rowLen_injective (funext fun r ↦ ?_)
  rw [rowLen_addExternalRimHook hc, addExternalRimHookRowLen_def, rowLen_lShape]
  dsimp only
  simp only [YoungDiagram.colLen_bot, YoungDiagram.rowLen_bot]
  split_ifs <;> omega

/-- Equivalence between `ExternalHookPair 0 d` and `{c : ℕ × ℕ // (c.1 : ℤ) + (c.2 : ℤ) + 1 = d}`
for every `d : ℤ`. -/
def externalHookPairZeroEquiv (d : ℤ) :
    ExternalHookPair 0 d ≃ {c : ℕ × ℕ // (c.1 : ℤ) + (c.2 : ℤ) + 1 = d} where
  toFun q := ⟨q.1.2, by
    have hbot : q.1.1 = ⊥ := by
      have hcard : (q.1.1.card : ℤ) = 0 := q.2.1
      have hcard0 : q.1.1.card = 0 := by omega
      ext x
      simp only [YoungDiagram.mem_cells, YoungDiagram.notMem_bot, iff_false]
      intro hx
      have hpos : 0 < q.1.1.card := Finset.card_pos.mpr ⟨x, hx⟩
      omega
    have hhl := q.2.2.2
    rw [hbot, extHookLength_def, extArmLength_eq, extLegLength_eq,
      YoungDiagram.rowLen_bot, YoungDiagram.colLen_bot] at hhl
    omega⟩
  invFun c := ⟨(⊥, c.1), rfl, YoungDiagram.notMem_bot c.1, by
    rw [extHookLength_def, extArmLength_eq, extLegLength_eq,
      YoungDiagram.rowLen_bot, YoungDiagram.colLen_bot]
    have hc := c.2
    dsimp only
    omega⟩
  left_inv q := by
    rcases q with ⟨⟨ν, c'⟩, hq⟩
    have hbot : ν = ⊥ := by
      have hcard : (ν.card : ℤ) = 0 := hq.1
      have hcard0 : ν.card = 0 := by omega
      ext x
      simp only [YoungDiagram.mem_cells, YoungDiagram.notMem_bot, iff_false]
      intro hx
      have hpos : 0 < ν.card := Finset.card_pos.mpr ⟨x, hx⟩
      omega
    exact Subtype.ext (Prod.ext hbot.symm rfl)
  right_inv _ := rfl

/-- Specialization of `hookToStripEquiv` to `d = ℓ > 0`, identifying `InternalHookPair d d` with
pairs `c : ℕ × ℕ` satisfying `(c.1 : ℤ) + (c.2 : ℤ) + 1 = d` (via external hooks of `⊥`). -/
def internalHookPairDiagEquiv {d : ℤ} (hd : 0 < d) :
    InternalHookPair d d ≃ {c : ℕ × ℕ // (c.1 : ℤ) + (c.2 : ℤ) + 1 = d} where
  toFun p := ⟨(hookToStripEquiv hd le_rfl p).1.2, by
    have hq := (hookToStripEquiv hd le_rfl p).2
    have hbot : (hookToStripEquiv hd le_rfl p).1.1 = ⊥ := by
      have hcard : ((hookToStripEquiv hd le_rfl p).1.1.card : ℤ) = d - d := hq.1
      have hcard0 : (hookToStripEquiv hd le_rfl p).1.1.card = 0 := by omega
      ext x
      simp only [YoungDiagram.mem_cells, YoungDiagram.notMem_bot, iff_false]
      intro hx
      have hpos : 0 < (hookToStripEquiv hd le_rfl p).1.1.card := Finset.card_pos.mpr ⟨x, hx⟩
      omega
    have hhl := hq.2.2
    rw [hbot, extHookLength_def, extArmLength_eq, extLegLength_eq,
      YoungDiagram.rowLen_bot, YoungDiagram.colLen_bot] at hhl
    omega⟩
  invFun c := (hookToStripEquiv hd le_rfl).symm ⟨(⊥, c.1), by simp [sub_self],
    YoungDiagram.notMem_bot c.1, by
      rw [extHookLength_def, extArmLength_eq, extLegLength_eq,
        YoungDiagram.rowLen_bot, YoungDiagram.colLen_bot]
      have hc := c.2
      dsimp only
      omega⟩
  left_inv p := by
    set q := hookToStripEquiv hd le_rfl p
    have hbot : q.1.1 = ⊥ := by
      have hcard : (q.1.1.card : ℤ) = d - d := q.2.1
      have hcard0 : q.1.1.card = 0 := by omega
      ext x
      simp only [YoungDiagram.mem_cells, YoungDiagram.notMem_bot, iff_false]
      intro hx
      have hpos : 0 < q.1.1.card := Finset.card_pos.mpr ⟨x, hx⟩
      omega
    have hc_eq : (q.1.2.1 : ℤ) + (q.1.2.2 : ℤ) + 1 = d := by
      have hhl := q.2.2.2
      rw [hbot, extHookLength_def, extArmLength_eq, extLegLength_eq,
        YoungDiagram.rowLen_bot, YoungDiagram.colLen_bot] at hhl
      omega
    have hq_eq : (⟨(⊥, q.1.2), by simp [sub_self], YoungDiagram.notMem_bot q.1.2, by
        rw [extHookLength_def, extArmLength_eq, extLegLength_eq,
          YoungDiagram.rowLen_bot, YoungDiagram.colLen_bot]
        dsimp only
        omega⟩ : ExternalHookPair (d - d) d) = q :=
      Subtype.ext (Prod.ext hbot.symm rfl)
    dsimp only
    rw [hq_eq]
    exact (hookToStripEquiv hd le_rfl).symm_apply_apply p
  right_inv c := by
    have h := (hookToStripEquiv hd le_rfl).apply_symm_apply
      (⟨(⊥, c.1), by simp [sub_self], YoungDiagram.notMem_bot c.1, by
        rw [extHookLength_def, extArmLength_eq, extLegLength_eq,
          YoungDiagram.rowLen_bot, YoungDiagram.colLen_bot]
        have hc := c.2
        dsimp only
        omega⟩ : ExternalHookPair (d - d) d)
    exact Subtype.ext (congrArg (fun x : ExternalHookPair (d - d) d ↦ x.1.2) h)

/-- Natural-number form of the `d = ℓ` bijection between `InternalHookPair d d` and
`{c : ℕ × ℕ // c.1 + c.2 + 1 = d}` for `d > 0`. -/
def internalHookPairDiagEquivNat (d : ℕ) (hd : 0 < d) :
    InternalHookPair (d : ℤ) (d : ℤ) ≃ {c : ℕ × ℕ // c.1 + c.2 + 1 = d} :=
  (internalHookPairDiagEquiv (Int.natCast_pos.mpr hd)).trans
    { toFun := fun c ↦ ⟨c.1, by have := c.2; omega⟩
      invFun := fun c ↦ ⟨c.1, by have := c.2; omega⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

theorem internalHookPairDiagEquiv_symm_diagram {d : ℤ} (hd : 0 < d)
    (c : {c : ℕ × ℕ // (c.1 : ℤ) + (c.2 : ℤ) + 1 = d}) :
    ((internalHookPairDiagEquiv hd).symm c).1.1 = lShape c.1.2 c.1.1 := by
  have h : ((internalHookPairDiagEquiv hd).symm c).1.1 =
      addExternalRimHook (⊥ : YoungDiagram) c.1 :=
    hookToStripEquivUncond_symm_diagram d d _
  rw [h, addExternalRimHook_bot]

theorem internalHookPairDiagEquiv_symm_cell {d : ℤ} (hd : 0 < d)
    (c : {c : ℕ × ℕ // (c.1 : ℤ) + (c.2 : ℤ) + 1 = d}) :
    ((internalHookPairDiagEquiv hd).symm c).1.2 = (0, 0) := by
  have h : ((internalHookPairDiagEquiv hd).symm c).1.2 =
      ((⊥ : YoungDiagram).colLen c.1.2, (⊥ : YoungDiagram).rowLen c.1.1) :=
    hookToStripEquivUncond_symm_cell d d _
  rw [h, YoungDiagram.colLen_bot, YoungDiagram.rowLen_bot]

theorem internalHookPairDiagEquiv_symm_contentSet {d : ℤ} (hd : 0 < d)
    (c : {c : ℕ × ℕ // (c.1 : ℤ) + (c.2 : ℤ) + 1 = d}) :
    contentSet (internalHook (lShape c.1.2 c.1.1) (0, 0)) =
      contentSet (externalHook (⊥ : YoungDiagram) c.1) := by
  let q : ExternalHookPair (d - d) d :=
    ⟨(⊥, c.1), by simp [sub_self], YoungDiagram.notMem_bot c.1, by
      rw [extHookLength_def, extArmLength_eq, extLegLength_eq,
        YoungDiagram.rowLen_bot, YoungDiagram.colLen_bot]
      have hc := c.2
      dsimp only
      omega⟩
  have h := hookToStripEquiv_symm_contentSet hd le_rfl q
  dsimp only at h
  have hp_mem : ((internalHookPairDiagEquiv hd).symm c).1.2 ∈
      ((internalHookPairDiagEquiv hd).symm c).1.1 :=
    ((internalHookPairDiagEquiv hd).symm c).2.2.1
  have hbot_not : c.1 ∉ (⊥ : YoungDiagram) := YoungDiagram.notMem_bot c.1
  have hLHS : (hookToStripEquiv hd le_rfl).symm q = (internalHookPairDiagEquiv hd).symm c := rfl
  have hbot_eq : q.1 = (⊥, c.1) := rfl
  rw [hLHS, boxHook_of_mem hp_mem, internalHookPairDiagEquiv_symm_diagram hd c,
    internalHookPairDiagEquiv_symm_cell hd c] at h
  rw [hbot_eq] at h
  rw [boxHook_of_notMem hbot_not] at h
  exact h

theorem contentSet_internalHook_lShape (a b : ℕ) :
    contentSet (internalHook (lShape a b) (0, 0)) = Finset.Icc (-(b : ℤ)) (a : ℤ) := by
  rw [contentSet_internalHook (mem_lShape_zero_zero a b), intFoot_eq, intHand_eq,
    colLen_lShape_zero, rowLen_lShape]
  simp [cellContent_mk]

/-! ### Concrete Figure `fig:hook:strip` Example -/

/-- The smaller diagram `λ = (6, 4, 3, 3, 1, 1, 1)` of size `19` from `fig:hook:strip`. -/
def figHookStripSmall : YoungDiagram :=
  YoungDiagram.ofRowLens [6, 4, 3, 3, 1, 1, 1] (by decide)

/-- The larger diagram `μ = (6, 5, 5, 4, 4, 1, 1)` of size `26` from `fig:hook:strip`. -/
def figHookStripLarge : YoungDiagram :=
  YoungDiagram.ofRowLens [6, 5, 5, 4, 4, 1, 1] (by decide)

private theorem rowLen_figHookStripSmall (r : ℕ) :
    figHookStripSmall.rowLen r = ([6, 4, 3, 3, 1, 1, 1] : List ℕ).getD r 0 := by
  by_cases hr : r < 7
  · have hlen : r < ([6, 4, 3, 3, 1, 1, 1] : List ℕ).length := by simpa using hr
    rw [List.getD_eq_getElem _ 0 hlen]
    exact YoungDiagram.rowLen_ofRowLens (w := [6, 4, 3, 3, 1, 1, 1]) (hw := by decide) ⟨r, hlen⟩
  · have hnot : (r, 0) ∉ figHookStripSmall := by
      simp [figHookStripSmall, YoungDiagram.mem_ofRowLens]; omega
    have h0 : figHookStripSmall.rowLen r = 0 :=
      Nat.eq_zero_of_le_zero (not_lt.mp fun h ↦ hnot (YoungDiagram.mem_iff_lt_rowLen.mpr h))
    rw [h0, List.getD_eq_default _ _ (by simp; omega)]

private theorem rowLen_figHookStripLarge (r : ℕ) :
    figHookStripLarge.rowLen r = ([6, 5, 5, 4, 4, 1, 1] : List ℕ).getD r 0 := by
  by_cases hr : r < 7
  · have hlen : r < ([6, 5, 5, 4, 4, 1, 1] : List ℕ).length := by simpa using hr
    rw [List.getD_eq_getElem _ 0 hlen]
    exact YoungDiagram.rowLen_ofRowLens (w := [6, 5, 5, 4, 4, 1, 1]) (hw := by decide) ⟨r, hlen⟩
  · have hnot : (r, 0) ∉ figHookStripLarge := by
      simp [figHookStripLarge, YoungDiagram.mem_ofRowLens]; omega
    have h0 : figHookStripLarge.rowLen r = 0 :=
      Nat.eq_zero_of_le_zero (not_lt.mp fun h ↦ hnot (YoungDiagram.mem_iff_lt_rowLen.mpr h))
    rw [h0, List.getD_eq_default _ _ (by simp; omega)]

private theorem colLen_figHookStripSmall_four : figHookStripSmall.colLen 4 = 1 := by
  rw [YoungDiagram.colLen, Nat.find_eq_iff]
  refine ⟨?_, fun n hn ↦ ?_⟩
  · rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, not_lt, rowLen_figHookStripSmall]
    decide
  · rw [not_not, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, rowLen_figHookStripSmall]
    have : n = 0 := by omega
    subst this; decide

private theorem colLen_figHookStripLarge_one : figHookStripLarge.colLen 1 = 5 := by
  rw [YoungDiagram.colLen, Nat.find_eq_iff]
  refine ⟨?_, fun n hn ↦ ?_⟩
  · rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, not_lt, rowLen_figHookStripLarge]
    decide
  · rw [not_not, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, rowLen_figHookStripLarge]
    have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem card_figHookStripSmall : figHookStripSmall.card = 19 := by
  have hnot : (7, 0) ∉ figHookStripSmall := by
    rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_figHookStripSmall]; decide
  have hcol : figHookStripSmall.colLen 0 ≤ 7 :=
    not_lt.mp fun h ↦ hnot (YoungDiagram.mem_iff_lt_colLen.mpr h)
  rw [YoungDiagram.card_eq_sum_range_rowLen figHookStripSmall hcol]
  have hsum : ∑ i ∈ Finset.range 7, figHookStripSmall.rowLen i =
      ∑ i ∈ Finset.range 7, ([6, 4, 3, 3, 1, 1, 1] : List ℕ).getD i 0 :=
    Finset.sum_congr rfl fun i _ ↦ rowLen_figHookStripSmall i
  rw [hsum]; decide

private theorem card_figHookStripLarge : figHookStripLarge.card = 26 := by
  have hnot : (7, 0) ∉ figHookStripLarge := by
    rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_figHookStripLarge]; decide
  have hcol : figHookStripLarge.colLen 0 ≤ 7 :=
    not_lt.mp fun h ↦ hnot (YoungDiagram.mem_iff_lt_colLen.mpr h)
  rw [YoungDiagram.card_eq_sum_range_rowLen figHookStripLarge hcol]
  have hsum : ∑ i ∈ Finset.range 7, figHookStripLarge.rowLen i =
      ∑ i ∈ Finset.range 7, ([6, 5, 5, 4, 4, 1, 1] : List ℕ).getD i 0 :=
    Finset.sum_congr rfl fun i _ ↦ rowLen_figHookStripLarge i
  rw [hsum]; decide

/-- Explicit verification of the concrete `fig:hook:strip` example: `(6, 5, 5, 4, 4, 1, 1)` (size
`26`, internal cell `(1, 1)`, hook length `7`) corresponds under `hookToStripEquiv` to
`(6, 4, 3, 3, 1, 1, 1)` (size `19`, external cell `(4, 4)`, external hook length `7`), with
common hand `(1, 4)`, common foot `(4, 1)`, and content set `Finset.Icc (-3) 3`. -/
theorem example_fig_hook_strip :
    let hmem : (1, 1) ∈ figHookStripLarge := by
      rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_figHookStripLarge]; decide
    let hhl : figHookStripLarge.hookLength (1, 1) = 7 := by
      rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def,
        rowLen_figHookStripLarge, colLen_figHookStripLarge_one]
      decide
    let hnot : (4, 4) ∉ figHookStripSmall := by
      rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_figHookStripSmall]; decide
    let hehl : extHookLength figHookStripSmall (4, 4) = 7 := by
      rw [extHookLength_def, extArmLength_eq, extLegLength_eq,
        rowLen_figHookStripSmall, colLen_figHookStripSmall_four]
      decide
    let p : InternalHookPair 26 7 :=
      ⟨(figHookStripLarge, (1, 1)), by simp [card_figHookStripLarge], hmem, by simp [hhl]⟩
    let q : ExternalHookPair 19 7 :=
      ⟨(figHookStripSmall, (4, 4)), by simp [card_figHookStripSmall], hnot, by simp [hehl]⟩
    hookToStripEquiv (by decide : (0 : ℤ) < 7) (by decide : (7 : ℤ) ≤ 26) p = q ∧
      boxHand figHookStripLarge (1, 1) = (1, 4) ∧
      boxHand figHookStripSmall (4, 4) = (1, 4) ∧
      boxFoot figHookStripLarge (1, 1) = (4, 1) ∧
      boxFoot figHookStripSmall (4, 4) = (4, 1) ∧
      contentSet (boxHook figHookStripLarge (1, 1)) = Finset.Icc (-3) 3 ∧
      contentSet (boxHook figHookStripSmall (4, 4)) = Finset.Icc (-3) 3 ∧
      contentSet (figHookStripLarge.rimHookCells (1, 1)) = Finset.Icc (-3) 3 := by
  intro hmem hhl hnot hehl p q
  have hrem : figHookStripLarge.removeRimHook (1, 1) = figHookStripSmall := by
    refine YoungDiagram.rowLen_injective (funext fun r ↦ ?_)
    rw [YoungDiagram.rowLen_removeRimHook hmem, YoungDiagram.removeRimHookRowLen_def,
      colLen_figHookStripLarge_one, rowLen_figHookStripSmall]
    dsimp only
    rcases (show r < 7 ∨ 7 ≤ r by omega) with hr | hr
    · have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        · simp only [rowLen_figHookStripLarge]; decide
    · split_ifs with h1 h2 h3
      · omega
      · omega
      · omega
      · rw [rowLen_figHookStripLarge, List.getD_eq_default _ _ (by simp; omega),
          List.getD_eq_default _ _ (by simp; omega)]
  have hcell : (figHookStripLarge.colLen 1 - 1, figHookStripLarge.rowLen 1 - 1) = (4, 4) := by
    rw [colLen_figHookStripLarge_one, rowLen_figHookStripLarge]; decide
  have hhandL : boxHand figHookStripLarge (1, 1) = (1, 4) := by
    rw [boxHand_of_mem hmem, intHand_eq, rowLen_figHookStripLarge]; decide
  have hhandS : boxHand figHookStripSmall (4, 4) = (1, 4) := by
    rw [boxHand_of_notMem hnot, extLegEnd_eq, colLen_figHookStripSmall_four]
  have hfootL : boxFoot figHookStripLarge (1, 1) = (4, 1) := by
    rw [boxFoot_of_mem hmem, intFoot_eq, colLen_figHookStripLarge_one]
  have hfootS : boxFoot figHookStripSmall (4, 4) = (4, 1) := by
    rw [boxFoot_of_notMem hnot, extArmEnd_eq, rowLen_figHookStripSmall]; decide
  refine ⟨?_, hhandL, hhandS, hfootL, hfootS, ?_, ?_, ?_⟩
  · apply Subtype.ext
    rw [hookToStripEquiv_eq_uncond]
    exact Prod.ext
      ((hookToStripEquivUncond_apply_diagram 26 7 p).trans hrem)
      ((hookToStripEquivUncond_apply_cell 26 7 p).trans hcell)
  · rw [contentSet_boxHook, hhandL, hfootL, cellContent_mk, cellContent_mk]; decide
  · rw [contentSet_boxHook, hhandS, hfootS, cellContent_mk, cellContent_mk]; decide
  · rw [contentSet_rimHookCells_eq_internalHook hmem, ← boxHook_of_mem hmem,
      contentSet_boxHook, hhandL, hfootL, cellContent_mk, cellContent_mk]; decide

end Papers.arxiv_2603_29435
