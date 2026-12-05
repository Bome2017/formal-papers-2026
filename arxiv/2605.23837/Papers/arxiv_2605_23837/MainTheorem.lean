module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erez Sheiner, "Unique Winning Opening Move
   in Three-Row Chomp", arXiv:2605.23837, https://arxiv.org/abs/2605.23837. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_23837.Recurrence

/-!
# Diagonal Maximality, Row-Start Propagation, and Unique Winning Opening Move

This module completes the proof that every `3 × n` Chomp rectangle (`n > 0`) admits a unique
winning opening move under standard Lean axioms:

1. **Diagonal maximality and injectivity**:
   - For every fixed `q ≥ 0`, the diagonal value `encodedPPos q q` maximizes `encodedPPos q r`
     across `0 ≤ r ≤ q` (`encodedPPos_le_diag`, `encodedPPos_diag_eq_sup'`), satisfies
     `q < encodedPPos q q` (`lt_encodedPPos_diag`), and makes `a ↦ encodedPPos a a` strictly
     injective (`encodedPPos_diag_injective`).
2. **Row-start propagation**:
   - Whenever `encodedPPos p r = p`, the value `p` belongs to `colBlocked q r` for every
     intermediate parameter `r < q < p` (`mem_colBlocked_of_encodedPPos_eq`), established by
     combining constant-branch propagation with the rightmost-hole lower bound and positive mex
     minimality.
3. **Partition of positive integers into diagonal values and row-starts**:
   - Diagonal values `diagValues` (`D = {encodedPPos a a : a ≥ 0}`) and row-starts `rowStarts`
     (`S = {p ≥ 1 : ∃ r < p, encodedPPos p r = p}`) are disjoint
     (`disjoint_diagValues_rowStarts`, `diagValues_inter_rowStarts`) and partition all positive
     integers (`mem_diagValues_or_mem_rowStarts`, `diagValues_union_rowStarts`,
     `mem_diagValues_xor_mem_rowStarts`, `mem_diagValues_iff_notMem_rowStarts`).
4. **Unique winning opening move in three-row Chomp**:
   - Exact characterizations of winning opening moves on three-row positions
     (`isWinningMove_rectPos_iff`) and `3 × n` binary Chomp matrices
     (`isWinningMatrixMove_initial_iff`), sharp dichotomy `existsUnique_diag_or_rowStart`, and the
     headline uniqueness theorems on `ChompPos` (`unique_winning_opening_move`), `3 × n` binary
     matrices (`unique_winning_opening_matrix_move`), and the normal-play impartial game digraph
     (`unique_winning_opening_digraph_move`).
5. **Small-parameter evaluations and benchmarks (`n = 1, 2, 3, 4, 5`)**:
   - Closed forms `encodedPPos_zero_right` and `encodedPPos_one_right_of_two_le`, table values up
     to `n = 5`, and concrete benchmarks (`opening_move_benchmarks`,
     `interval_blocking_benchmark_three_five`) witnessing both opening-move regimes (`diagValues`
     and `rowStarts`), row-start propagation, and non-empty interval blocking.

## Main declarations

- `Papers.arxiv_2605_23837.encodedPPos_le_diag`,
  `Papers.arxiv_2605_23837.encodedPPos_diag_eq_sup'`,
  `Papers.arxiv_2605_23837.lt_encodedPPos_diag`,
  `Papers.arxiv_2605_23837.encodedPPos_diag_injective`
- `Papers.arxiv_2605_23837.mem_colBlocked_of_encodedPPos_eq`
- `Papers.arxiv_2605_23837.diagValues`, `Papers.arxiv_2605_23837.rowStarts`,
  `Papers.arxiv_2605_23837.disjoint_diagValues_rowStarts`,
  `Papers.arxiv_2605_23837.mem_diagValues_or_mem_rowStarts`,
  `Papers.arxiv_2605_23837.diagValues_union_rowStarts`,
  `Papers.arxiv_2605_23837.mem_diagValues_xor_mem_rowStarts`
- `Papers.arxiv_2605_23837.isWinningMove_rectPos_iff`,
  `Papers.arxiv_2605_23837.isWinningMatrixMove_initial_iff`,
  `Papers.arxiv_2605_23837.existsUnique_diag_or_rowStart`,
  `Papers.arxiv_2605_23837.unique_winning_opening_move`,
  `Papers.arxiv_2605_23837.unique_winning_opening_matrix_move`,
  `Papers.arxiv_2605_23837.unique_winning_opening_digraph_move`
- `Papers.arxiv_2605_23837.encodedPPos_zero_right`,
  `Papers.arxiv_2605_23837.encodedPPos_one_right_of_two_le`,
  `Papers.arxiv_2605_23837.interval_blocking_benchmark_three_five`,
  `Papers.arxiv_2605_23837.opening_move_benchmarks`

## Source correspondence

- `chomp_unique_opening_sheiner_revised.tex`, Section 1
  ("Introduction", lines 77–85) and Section 4 ("Separating diagonal values and row-starts",
  lines 390–575):
  - `\label{lem:diagonalmax}`: `encodedPPos_le_diag`, `encodedPPos_diag_eq_sup'`,
    `lt_encodedPPos_diag`, `encodedPPos_diag_injective` (together with lines 566–568).
  - `\label{lem:rowstartpropagation}`: `mem_colBlocked_of_encodedPPos_eq`.
  - Sets `D` and `S` (lines 494–505): `diagValues`, `mem_diagValues`, `pos_of_mem_diagValues`,
    `rowStarts`, `mem_rowStarts`, `mem_rowStarts_iff_exists`, `pos_of_mem_rowStarts`.
  - `\label{prop:disjoint}`: `disjoint_diagValues_rowStarts`, `diagValues_inter_rowStarts`.
  - `\label{prop:partition}`: `mem_diagValues_or_mem_rowStarts`, `diagValues_union_rowStarts`,
    `mem_diagValues_xor_mem_rowStarts`, `mem_diagValues_iff_notMem_rowStarts`.
  - `\label{thm:main}`: `isWinningMove_rectPos_iff`, `isWinningMatrixMove_initial_iff`,
    `existsUnique_diag_or_rowStart`, `unique_winning_opening_move`,
    `unique_winning_opening_matrix_move`, `unique_winning_opening_digraph_move`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_23837

/-! ### 1. Diagonal Maximality and Diagonal Injectivity -/

/-- Any upper bound `m` on `encodedPPos q 0, …, encodedPPos q q` satisfies `q < m`, since those
`q + 1` values are pairwise distinct positive integers. -/
private lemma lt_of_forall_encodedPPos_le {q m : ℕ}
    (hall : ∀ b ≤ q, encodedPPos q b ≤ m) : q < m := by
  let S : Finset ℕ := (Finset.Iic q).image (encodedPPos q)
  have hinj : Set.InjOn (encodedPPos q) (Finset.Iic q : Set ℕ) := by
    intro b₁ hb₁ b₂ hb₂ h
    exact encodedPPos_inj_of_le (Finset.mem_Iic.mp hb₁) (Finset.mem_Iic.mp hb₂) h
  have hsub : S ⊆ Finset.Icc 1 m := by
    intro k hk
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_Icc.mpr ⟨encodedPPos_pos q b, hall b (Finset.mem_Iic.mp hb)⟩
  have hcard : S.card ≤ (Finset.Icc 1 m).card := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Nat.card_Iic, Nat.card_Icc] at hcard
  omega

/-- No diagonal value `encodedPPos t t` with `t < s ≤ q` can equal `encodedPPos q s`, since the
P-position encoded by `encodedPPos q s` would admit a legal row-2 reduction to `[m, t, t]`. -/
private lemma encodedPPos_diag_ne_of_lt {t q s : ℕ} (hts : t < s) (hsq : s ≤ q) :
    encodedPPos t t ≠ encodedPPos q s := by
  intro heq
  let m := encodedPPos q s
  have hsm : s < m := lt_encodedPPos q s
  have htm : t < m := hts.trans hsm
  have hPt : IsPPos ⟨m, t, t, htm.le, le_rfl⟩ :=
    (isPPos_iff_encodedPPos_eq htm.le le_rfl).mpr heq
  rcases encodedPPos_spec hsq with ⟨_, hPs⟩ | ⟨hqm, hPs⟩
  · let u : ChompPos := ⟨m, m, s, le_rfl, hsm.le⟩
    have hred : u.reduceRow2 t htm.le = ⟨m, t, t, htm.le, le_rfl⟩ :=
      reduceRow2_eq_of_le_r u htm.le hts.le
    exact not_isPPos_of_chompMove hPs (chompMove_reduceRow2_of_lt htm.le htm) (hred.symm ▸ hPt)
  · let u : ChompPos := ⟨m, q, s, hqm, hsq⟩
    have hred : u.reduceRow2 t htm.le = ⟨m, t, t, htm.le, le_rfl⟩ :=
      reduceRow2_eq_of_le_r u htm.le hts.le
    exact not_isPPos_of_chompMove hPs
      (chompMove_reduceRow2_of_lt htm.le (hts.trans_le hsq)) (hred.symm ▸ hPt)

/-- **Maximum at the Diagonal for Fixed `q`.** For every `0 ≤ r ≤ q`,
`encodedPPos q r ≤ encodedPPos q q`. -/
theorem encodedPPos_le_diag {q r : ℕ} (hrq : r ≤ q) :
    encodedPPos q r ≤ encodedPPos q q := by
  by_contra hnot
  have hgt : encodedPPos q q < encodedPPos q r := lt_of_not_ge hnot
  obtain ⟨r₀, hr₀_mem, hr₀_max⟩ :=
    Finset.exists_max_image (Finset.Iic q) (encodedPPos q) Finset.nonempty_Iic
  have hr₀_le : r₀ ≤ q := Finset.mem_Iic.mp hr₀_mem
  have hqq_lt : encodedPPos q q < encodedPPos q r₀ :=
    hgt.trans_le (hr₀_max r (Finset.mem_Iic.mpr hrq))
  have hr₀q : r₀ < q := lt_of_le_of_ne hr₀_le fun heq ↦
    hqq_lt.ne (congr_arg (encodedPPos q) heq.symm)
  have hlarge : q < encodedPPos q r₀ :=
    lt_of_forall_encodedPPos_le fun b hb ↦ hr₀_max b (Finset.mem_Iic.mpr hb)
  have hmex : IsMexCell q r₀ := isMexCell_of_lt_encodedPPos hr₀q.le hlarge
  have heq_mex : encodedPPos q r₀ = posMex (blocked q r₀) :=
    hmex.encodedPPos_eq_posMex hr₀q.le
  let I : Finset ℕ := Finset.Ioc r₀ q
  let J : Finset ℕ := Finset.Ioo r₀ q
  have hsub : I.image (encodedPPos q) ⊆ J.image (fun t ↦ encodedPPos t r₀) := by
    intro m hm
    obtain ⟨s, hsI, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨hr₀s, hsq⟩ := Finset.mem_Ioc.mp hsI
    have hs_le_max : encodedPPos q s ≤ encodedPPos q r₀ :=
      hr₀_max s (Finset.mem_Iic.mpr hsq)
    have hs_ne : encodedPPos q s ≠ encodedPPos q r₀ := fun heq ↦
      hr₀s.ne' (encodedPPos_inj_of_le hsq hr₀q.le heq)
    have hs_lt_mex : encodedPPos q s < posMex (blocked q r₀) :=
      heq_mex ▸ lt_of_le_of_ne hs_le_max hs_ne
    have hblk : encodedPPos q s ∈ blocked q r₀ :=
      mem_of_lt_posMex (encodedPPos_pos q s) hs_lt_mex
    rcases mem_blocked.mp hblk with hrow | hcol
    · obtain ⟨t, htq, ht_eq⟩ := mem_rowBlocked.mp hrow
      by_cases htr₀ : t ≤ r₀
      · rw [Nat.min_eq_left htr₀] at ht_eq
        exact (encodedPPos_diag_ne_of_lt (htr₀.trans_lt hr₀s) hsq ht_eq).elim
      · have hr₀t : r₀ < t := lt_of_not_ge htr₀
        rw [Nat.min_eq_right hr₀t.le] at ht_eq
        exact Finset.mem_image.mpr ⟨t, Finset.mem_Ioo.mpr ⟨hr₀t, htq⟩, ht_eq⟩
    · obtain ⟨b, hbr₀, hb_eq⟩ := mem_colBlocked.mp hcol
      exact absurd (encodedPPos_inj_of_le (hbr₀.le.trans hr₀q.le) hsq hb_eq)
        (hbr₀.trans hr₀s).ne
  have hinj_I : Set.InjOn (encodedPPos q) (I : Set ℕ) := by
    intro s₁ hs₁ s₂ hs₂ h
    exact encodedPPos_inj_of_le (Finset.mem_Ioc.mp hs₁).2 (Finset.mem_Ioc.mp hs₂).2 h
  have hcard : (I.image (encodedPPos q)).card ≤ J.card :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_image_of_injOn hinj_I, Nat.card_Ioc, Nat.card_Ioo] at hcard
  omega

/-- For every `q : ℕ`, the diagonal entry `encodedPPos q q` equals the maximum of `encodedPPos q`
over `Finset.Iic q`. -/
theorem encodedPPos_diag_eq_sup' (q : ℕ) :
    encodedPPos q q = (Finset.Iic q).sup' Finset.nonempty_Iic (encodedPPos q) :=
  le_antisymm (Finset.le_sup' (encodedPPos q) (Finset.mem_Iic.mpr le_rfl))
    (Finset.sup'_le Finset.nonempty_Iic (encodedPPos q) fun _ hr ↦
      encodedPPos_le_diag (Finset.mem_Iic.mp hr))

/-- Every diagonal value satisfies `q < encodedPPos q q`. -/
theorem lt_encodedPPos_diag (q : ℕ) : q < encodedPPos q q :=
  lt_of_forall_encodedPPos_le fun _ hr ↦ encodedPPos_le_diag hr

/-- The diagonal map `a ↦ encodedPPos a a` is injective on `ℕ`. -/
theorem encodedPPos_diag_injective : Function.Injective (fun a : ℕ ↦ encodedPPos a a) := by
  intro a b hab
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact encodedPPos_diag_ne_of_lt hlt le_rfl hab
  · exact encodedPPos_diag_ne_of_lt hgt le_rfl hab.symm

/-! ### 2. Row-Start Propagation -/

/-- Once `encodedPPos q r ≤ q` with `r ≤ q`, the recurrence remains in its constant branch for all
larger first arguments `t ≥ q`. -/
private lemma encodedPPos_eq_of_le_of_le {q r t : ℕ} (hrq : r ≤ q)
    (hle : encodedPPos q r ≤ q) (hqt : q ≤ t) :
    encodedPPos t r = encodedPPos q r := by
  induction t, hqt using Nat.le_induction with
  | base => rfl
  | succ k hqk ih =>
    have hrk : r < k + 1 := by omega
    have hprev : encodedPPos ((k + 1) - 1) r < k + 1 := by
      change encodedPPos k r < k + 1
      omega
    rw [encodedPPos_eq_prev hrk hprev]
    exact ih

/-- **Row-Start Propagation.** If `encodedPPos p r = p`, then `p ∈ colBlocked q r` for every `q`
with `r < q < p`. -/
theorem mem_colBlocked_of_encodedPPos_eq {p q r : ℕ} (hp : encodedPPos p r = p)
    (hrq : r < q) (hqp : q < p) : p ∈ colBlocked q r := by
  classical
  by_contra hnot
  let bad : Finset ℕ := (Finset.Ioo r p).filter fun t ↦ p ∉ colBlocked t r
  have hbad_ne : bad.Nonempty :=
    ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hrq, hqp⟩, hnot⟩⟩
  let q' : ℕ := bad.max' hbad_ne
  have hq'_mem : q' ∈ bad := Finset.max'_mem bad hbad_ne
  obtain ⟨hq'_Ioo, hnot'⟩ := Finset.mem_filter.mp hq'_mem
  obtain ⟨hrq', hq'p⟩ := Finset.mem_Ioo.mp hq'_Ioo
  have hall : ∀ t, q' < t → t < p → p ∈ colBlocked t r := by
    intro t hq't htp
    by_contra ht_not
    have ht_mem : t ∈ bad :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hrq'.trans hq't, htp⟩, ht_not⟩
    exact (Finset.le_max' bad t ht_mem).not_gt hq't
  have hlarge : q' < encodedPPos q' r := by
    by_contra hle_not
    have hle : encodedPPos q' r ≤ q' := le_of_not_gt hle_not
    have hconst : encodedPPos p r = encodedPPos q' r :=
      encodedPPos_eq_of_le_of_le hrq'.le hle hq'p.le
    omega
  have hp_le : p ≤ encodedPPos q' r :=
    le_encodedPPos_of_rightmost_hole hrq' hq'p hnot' hall hlarge
  have hp_not_row : p ∉ rowBlocked q' r :=
    notMem_rowBlocked_of_encodedPPos_eq hp hq'p
  have hp_not_blk : p ∉ blocked q' r := by
    rw [mem_blocked]
    exact not_or.mpr ⟨hp_not_row, hnot'⟩
  have hmex : IsMexCell q' r := isMexCell_of_lt_encodedPPos hrq'.le hlarge
  have hle_p : encodedPPos q' r ≤ p := by
    rw [hmex.encodedPPos_eq_posMex hrq'.le]
    exact posMex_le_of_notMem (Nat.zero_lt_of_lt hq'p) hp_not_blk
  have hq'_eq : encodedPPos q' r = p := le_antisymm hle_p hp_le
  have hrp : r ≤ p := (hrq'.trans hq'p).le
  have hPq' : IsPPos ⟨p, q', r, hq'p.le, hrq'.le⟩ :=
    (isPPos_iff_encodedPPos_eq hq'p.le hrq'.le).mpr hq'_eq
  have hPp : IsPPos ⟨p, p, r, le_rfl, hrp⟩ :=
    (isPPos_iff_encodedPPos_eq le_rfl hrp).mpr hp
  let u : ChompPos := ⟨p, p, r, le_rfl, hrp⟩
  have hred : u.reduceRow2 q' hq'p.le = ⟨p, q', r, hq'p.le, hrq'.le⟩ :=
    reduceRow2_eq_of_r_le u hq'p.le hrq'.le
  exact not_isPPos_of_chompMove hPp (chompMove_reduceRow2_of_lt hq'p.le hq'p) (hred.symm ▸ hPq')

/-! ### 3. Diagonal Values `D`, Row-Starts `S`, Disjointness, and Partition -/

/-- Set `D = {encodedPPos a a : a ≥ 0}` of first coordinates of diagonal three-row P-positions. -/
noncomputable def diagValues : Set ℕ :=
  Set.range fun a : ℕ ↦ encodedPPos a a

/-- Definitional unfolding of `diagValues`. -/
lemma diagValues_def : diagValues = Set.range fun a : ℕ ↦ encodedPPos a a := rfl

/-- Membership characterization for `diagValues`. -/
@[simp, grind =] theorem mem_diagValues {p : ℕ} :
    p ∈ diagValues ↔ ∃ a : ℕ, encodedPPos a a = p := by
  rw [diagValues_def, Set.mem_range]

/-- Every element of `diagValues` is positive. -/
theorem pos_of_mem_diagValues {p : ℕ} (hp : p ∈ diagValues) : 0 < p := by
  obtain ⟨a, rfl⟩ := mem_diagValues.mp hp
  exact encodedPPos_pos a a

/-- Set `S = {p ≥ 1 : ∃ r < p, encodedPPos p r = p}` of first coordinates at which some row of
`encodedPPos` begins to stay constant. -/
def rowStarts : Set ℕ :=
  {p : ℕ | 1 ≤ p ∧ ∃ r < p, encodedPPos p r = p}

/-- Definitional unfolding of `rowStarts`. -/
lemma rowStarts_def : rowStarts = {p : ℕ | 1 ≤ p ∧ ∃ r < p, encodedPPos p r = p} := rfl

/-- Membership characterization for `rowStarts`. -/
@[simp, grind =] theorem mem_rowStarts {p : ℕ} :
    p ∈ rowStarts ↔ 1 ≤ p ∧ ∃ r < p, encodedPPos p r = p := by
  rw [rowStarts_def, Set.mem_ofPred_eq]

/-- Existential characterization of membership in `rowStarts` (`r < p` already implies `1 ≤ p`). -/
theorem mem_rowStarts_iff_exists {p : ℕ} :
    p ∈ rowStarts ↔ ∃ r < p, encodedPPos p r = p := by
  rw [mem_rowStarts]
  exact ⟨fun h ↦ h.2, fun ⟨r, hrp, heq⟩ ↦ ⟨by omega, r, hrp, heq⟩⟩

/-- Every element of `rowStarts` is positive. -/
theorem pos_of_mem_rowStarts {p : ℕ} (hp : p ∈ rowStarts) : 0 < p :=
  (mem_rowStarts.mp hp).1

/-- **Disjointness of Diagonal Values and Row-Starts.** The sets `diagValues` and `rowStarts` are
disjoint. -/
theorem disjoint_diagValues_rowStarts : Disjoint diagValues rowStarts := by
  rw [Set.disjoint_left]
  intro p hD hS
  obtain ⟨a, ha⟩ := mem_diagValues.mp hD
  obtain ⟨r, hrp, hr⟩ := mem_rowStarts_iff_exists.mp hS
  have hap : a < p := ha ▸ lt_encodedPPos_diag a
  by_cases har : a ≤ r
  · have hPa : IsPPos ⟨p, a, a, hap.le, le_rfl⟩ :=
      (isPPos_iff_encodedPPos_eq hap.le le_rfl).mpr ha
    have hPr : IsPPos ⟨p, p, r, le_rfl, hrp.le⟩ :=
      (isPPos_iff_encodedPPos_eq le_rfl hrp.le).mpr hr
    let u : ChompPos := ⟨p, p, r, le_rfl, hrp.le⟩
    have hred : u.reduceRow2 a hap.le = ⟨p, a, a, hap.le, le_rfl⟩ :=
      reduceRow2_eq_of_le_r u hap.le har
    exact not_isPPos_of_chompMove hPr (chompMove_reduceRow2_of_lt hap.le hap) (hred.symm ▸ hPa)
  · have hra : r < a := lt_of_not_ge har
    have hcol : p ∈ colBlocked a r := mem_colBlocked_of_encodedPPos_eq hr hra hap
    obtain ⟨b, hbr, hb⟩ := mem_colBlocked.mp hcol
    have hba : b < a := hbr.trans hra
    exact hba.ne (encodedPPos_inj_of_le hba.le le_rfl (hb.trans ha.symm))

/-- Intersection formulation of disjointness: `diagValues ∩ rowStarts = ∅`. -/
theorem diagValues_inter_rowStarts : diagValues ∩ rowStarts = ∅ :=
  disjoint_diagValues_rowStarts.inter_eq

/-- Classification of any winning move from `rectPos n` into a row-2 diagonal reduction or a row-3
row-start reduction. -/
private lemma winningMove_rectPos_cases {n : ℕ} {v : ChompPos} (hw : IsWinningMove (rectPos n) v) :
    (∃ (a : ℕ) (han : a < n), encodedPPos a a = n ∧ v = (rectPos n).reduceRow2 a han.le) ∨
      (∃ (r : ℕ) (hrn : r < n), encodedPPos n r = n ∧ v = (rectPos n).reduceRow3 r hrn.le) := by
  obtain ⟨hmv, hPv⟩ := isWinningMove_iff.mp hw
  rcases chompMove_iff.mp hmv with ⟨m, hmn, rfl⟩ | ⟨a, han, rfl⟩ | ⟨r, hrn, rfl⟩
  · change m < n at hmn
    rw [reduceRow1_eq_rectPos (u := rectPos n) hmn.le] at hPv
    by_cases hm0 : m = 0
    · rw [hm0, rectPos_zero] at hPv
      exact (not_isPPos_zeroPos hPv).elim
    · exact (not_isPPos_rectPos (Nat.pos_of_ne_zero hm0) hPv).elim
  · change a < n at han
    have hv_eq : (rectPos n).reduceRow2 a han.le = ⟨n, a, a, han.le, le_rfl⟩ :=
      reduceRow2_eq_of_le_r (rectPos n) han.le han.le
    have ha_eq : encodedPPos a a = n :=
      (isPPos_iff_encodedPPos_eq han.le le_rfl).mp (hv_eq ▸ hPv)
    exact .inl ⟨a, han, ha_eq, rfl⟩
  · change r < n at hrn
    have hv_eq : (rectPos n).reduceRow3 r hrn.le = ⟨n, n, r, le_rfl, hrn.le⟩ :=
      ChompPos.ext rfl rfl rfl
    have hr_eq : encodedPPos n r = n :=
      (isPPos_iff_encodedPPos_eq le_rfl hrn.le).mp (hv_eq ▸ hPv)
    exact .inr ⟨r, hrn, hr_eq, rfl⟩

/-- Every positive integer belongs to `diagValues` or `rowStarts`. -/
theorem mem_diagValues_or_mem_rowStarts {p : ℕ} (hp : 0 < p) :
    p ∈ diagValues ∨ p ∈ rowStarts := by
  have hN : IsNPos (rectPos p) := isNPos_rectPos hp
  obtain ⟨v, hmv, hPv⟩ := (isNPos_iff_of_pos (u := rectPos p) hp).mp hN
  rcases winningMove_rectPos_cases (isWinningMove_iff.mpr ⟨hmv, hPv⟩) with
    ⟨a, _, ha, _⟩ | ⟨r, hrp, hr, _⟩
  · exact .inl (mem_diagValues.mpr ⟨a, ha⟩)
  · exact .inr (mem_rowStarts_iff_exists.mpr ⟨r, hrp, hr⟩)

/-- `diagValues` and `rowStarts` cover the set of positive integers `{p : ℕ | 0 < p}`. -/
theorem diagValues_union_rowStarts : diagValues ∪ rowStarts = {p : ℕ | 0 < p} := by
  ext p
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ h.elim pos_of_mem_diagValues pos_of_mem_rowStarts,
    mem_diagValues_or_mem_rowStarts⟩

/-- **Partition of Positive Integers (`Xor` form).** Every positive integer belongs to `diagValues`
or `rowStarts`, but not both. -/
theorem mem_diagValues_xor_mem_rowStarts {p : ℕ} (hp : 0 < p) :
    Xor (p ∈ diagValues) (p ∈ rowStarts) := by
  rcases mem_diagValues_or_mem_rowStarts hp with hD | hS
  · exact .inl ⟨hD, Set.disjoint_left.mp disjoint_diagValues_rowStarts hD⟩
  · exact .inr ⟨hS, Set.disjoint_right.mp disjoint_diagValues_rowStarts hS⟩

/-- Among positive integers, membership in `diagValues` is equivalent to non-membership in
`rowStarts`. -/
theorem mem_diagValues_iff_notMem_rowStarts {p : ℕ} (hp : 0 < p) :
    p ∈ diagValues ↔ p ∉ rowStarts :=
  ⟨fun hD ↦ Set.disjoint_left.mp disjoint_diagValues_rowStarts hD,
    fun hnot ↦ (mem_diagValues_or_mem_rowStarts hp).resolve_right hnot⟩

/-! ### 4. Main Theorem: Unique Winning Opening Move in Three-Row Chomp -/

/-- When `a < n` and `encodedPPos a a = n`, reducing row 2 of `rectPos n` to `[n, a, a]` is a
winning opening move. -/
theorem isWinningMove_rectPos_diag {n a : ℕ} (han : a < n) (ha : encodedPPos a a = n) :
    IsWinningMove (rectPos n) ⟨n, a, a, han.le, le_rfl⟩ := by
  have hred : (rectPos n).reduceRow2 a han.le = ⟨n, a, a, han.le, le_rfl⟩ :=
    reduceRow2_eq_of_le_r (rectPos n) han.le han.le
  rw [← hred]
  exact isWinningMove_iff.mpr ⟨chompMove_reduceRow2_of_lt han.le han,
    hred ▸ (isPPos_iff_encodedPPos_eq han.le le_rfl).mpr ha⟩

/-- When `r < n` and `encodedPPos n r = n`, reducing row 3 of `rectPos n` to `[n, n, r]` is a
winning opening move. -/
theorem isWinningMove_rectPos_rowStart {n r : ℕ} (hrn : r < n) (hr : encodedPPos n r = n) :
    IsWinningMove (rectPos n) ⟨n, n, r, le_rfl, hrn.le⟩ := by
  have hred : (rectPos n).reduceRow3 r hrn.le = ⟨n, n, r, le_rfl, hrn.le⟩ :=
    ChompPos.ext rfl rfl rfl
  rw [← hred]
  exact isWinningMove_iff.mpr ⟨chompMove_reduceRow3_of_lt hrn.le hrn,
    hred ▸ (isPPos_iff_encodedPPos_eq le_rfl hrn.le).mpr hr⟩

/-- **Classification of Winning Opening Moves from `rectPos n`.** A position `v` is a winning move
from `[n, n, n]` if and only if either `v` reduces the second row to `a < n` with
`encodedPPos a a = n`, or `v` reduces the third row to `r < n` with `encodedPPos n r = n`. -/
theorem isWinningMove_rectPos_iff {n : ℕ} {v : ChompPos} :
    IsWinningMove (rectPos n) v ↔
      (∃ (a : ℕ) (han : a < n), encodedPPos a a = n ∧ v = (rectPos n).reduceRow2 a han.le) ∨
        (∃ (r : ℕ) (hrn : r < n), encodedPPos n r = n ∧ v = (rectPos n).reduceRow3 r hrn.le) := by
  refine ⟨winningMove_rectPos_cases, fun h ↦ ?_⟩
  rcases h with ⟨a, han, ha, rfl⟩ | ⟨r, hrn, hr, rfl⟩
  · rw [reduceRow2_eq_of_le_r (rectPos n) han.le han.le]
    exact isWinningMove_rectPos_diag han ha
  · have hred : (rectPos n).reduceRow3 r hrn.le = ⟨n, n, r, le_rfl, hrn.le⟩ :=
      ChompPos.ext rfl rfl rfl
    rw [hred]
    exact isWinningMove_rectPos_rowStart hrn hr

/-- Entrywise evaluation of `applyMatrixMove (chompInitialMatrix 3 n)` on each of the three rows. -/
private lemma applyMatrixMove_initial_eq_toMatrix {n : ℕ} (i : Fin 3) (j : Fin n) :
    applyMatrixMove (chompInitialMatrix 3 n) i j =
      match i with
      | ⟨0, _⟩ => (rectPos (j : ℕ)).toMatrix n
      | ⟨1, _⟩ => (⟨n, (j : ℕ), (j : ℕ), j.isLt.le, le_rfl⟩ : ChompPos).toMatrix n
      | ⟨2, _⟩ => (⟨n, n, (j : ℕ), le_rfl, j.isLt.le⟩ : ChompPos).toMatrix n := by
  have hlt : ∀ {a r : Fin 3} (_ : r < a) (c : Fin n),
      applyMatrixMove (chompInitialMatrix 3 n) a j r c = if (c : ℕ) < n then 1 else 0 := by
    intro a r hra c
    have hnot : ¬ (a ≤ r ∧ j ≤ c) := fun h ↦ hra.not_ge h.1
    rw [applyMatrixMove_apply, ite_eq_right hnot, chompInitialMatrix_apply, ite_eq_left c.isLt]
  have hle : ∀ {a r : Fin 3} (_ : a ≤ r) (c : Fin n),
      applyMatrixMove (chompInitialMatrix 3 n) a j r c = if (c : ℕ) < j then 1 else 0 := by
    intro a r har c
    simp only [applyMatrixMove_apply, chompInitialMatrix_apply, har, true_and, Fin.le_def]
    by_cases h : (j : ℕ) ≤ c <;> simp [h, not_lt.mpr, lt_of_not_ge]
  rcases i with ⟨_ | _ | _ | i, hi⟩
  · refine Matrix.ext fun r c ↦ ?_
    rcases r with ⟨_ | _ | _ | r, hr⟩
    · exact (hle (a := ⟨0, hi⟩) (r := ⟨0, hr⟩) le_rfl c).trans
        (toMatrix_apply_zero (rectPos (j : ℕ)) n c).symm
    · exact (hle (a := ⟨0, hi⟩) (r := ⟨1, hr⟩) (Fin.le_def.mpr (by simp)) c).trans
        (toMatrix_apply_one (rectPos (j : ℕ)) n c).symm
    · exact (hle (a := ⟨0, hi⟩) (r := ⟨2, hr⟩) (Fin.le_def.mpr (by simp)) c).trans
        (toMatrix_apply_two (rectPos (j : ℕ)) n c).symm
    · omega
  · refine Matrix.ext fun r c ↦ ?_
    let u : ChompPos := ⟨n, (j : ℕ), (j : ℕ), j.isLt.le, le_rfl⟩
    rcases r with ⟨_ | _ | _ | r, hr⟩
    · exact (hlt (a := ⟨1, hi⟩) (r := ⟨0, hr⟩) (Fin.lt_def.mpr (by simp)) c).trans
        (toMatrix_apply_zero u n c).symm
    · exact (hle (a := ⟨1, hi⟩) (r := ⟨1, hr⟩) le_rfl c).trans (toMatrix_apply_one u n c).symm
    · exact (hle (a := ⟨1, hi⟩) (r := ⟨2, hr⟩) (Fin.le_def.mpr (by simp)) c).trans
        (toMatrix_apply_two u n c).symm
    · omega
  · refine Matrix.ext fun r c ↦ ?_
    let u : ChompPos := ⟨n, n, (j : ℕ), le_rfl, j.isLt.le⟩
    rcases r with ⟨_ | _ | _ | r, hr⟩
    · exact (hlt (a := ⟨2, hi⟩) (r := ⟨0, hr⟩) (Fin.lt_def.mpr (by simp)) c).trans
        (toMatrix_apply_zero u n c).symm
    · exact (hlt (a := ⟨2, hi⟩) (r := ⟨1, hr⟩) (Fin.lt_def.mpr (by simp)) c).trans
        (toMatrix_apply_one u n c).symm
    · exact (hle (a := ⟨2, hi⟩) (r := ⟨2, hr⟩) le_rfl c).trans (toMatrix_apply_two u n c).symm
    · omega
  · omega

/-- **Classification of Winning Opening Matrix Moves.** A cell `(i, j)` of `chompInitialMatrix 3 n`
is a winning opening move if and only if either `i = 1` and `encodedPPos j j = n`, or `i = 2` and
`encodedPPos n j = n`. -/
theorem isWinningMatrixMove_initial_iff {n : ℕ} {i : Fin 3} {j : Fin n} :
    IsWinningMatrixMove (chompInitialMatrix 3 n) i j ↔
      (i = 1 ∧ encodedPPos (j : ℕ) (j : ℕ) = n) ∨ (i = 2 ∧ encodedPPos n (j : ℕ) = n) := by
  simp only [isWinningMatrixMove_iff, isLegalMatrixMove_iff, chompInitialMatrix_apply, true_and,
    applyMatrixMove_initial_eq_toMatrix]
  rcases i with ⟨_ | _ | _ | i, hi⟩
  · change IsChompMatrixPPos ((rectPos (j : ℕ)).toMatrix n) ↔ _
    rw [isChompMatrixPPos_toMatrix_iff ((rectPos_p (j : ℕ)).trans_le j.isLt.le)]
    have hnotP : ¬ IsPPos (rectPos (j : ℕ)) := by
      by_cases hj0 : (j : ℕ) = 0
      · rw [hj0, rectPos_zero]
        exact not_isPPos_zeroPos
      · exact not_isPPos_rectPos (Nat.pos_of_ne_zero hj0)
    exact iff_of_false hnotP
      (by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact absurd (congr_arg Fin.val h) (by simp))
  · change IsChompMatrixPPos
        ((⟨n, (j : ℕ), (j : ℕ), j.isLt.le, le_rfl⟩ : ChompPos).toMatrix n) ↔ _
    rw [isChompMatrixPPos_toMatrix_iff le_rfl, isPPos_iff_encodedPPos_eq j.isLt.le le_rfl]
    exact ⟨fun h ↦ .inl ⟨rfl, h⟩,
      fun h ↦ h.elim (fun ⟨_, h'⟩ ↦ h')
        (fun ⟨h2, _⟩ ↦ absurd (congr_arg Fin.val h2) (by simp))⟩
  · change IsChompMatrixPPos ((⟨n, n, (j : ℕ), le_rfl, j.isLt.le⟩ : ChompPos).toMatrix n) ↔ _
    rw [isChompMatrixPPos_toMatrix_iff le_rfl, isPPos_iff_encodedPPos_eq le_rfl j.isLt.le]
    exact ⟨fun h ↦ .inr ⟨rfl, h⟩,
      fun h ↦ h.elim (fun ⟨h1, _⟩ ↦ absurd (congr_arg Fin.val h1) (by simp))
        (fun ⟨_, h'⟩ ↦ h')⟩
  · omega

/-- **Sharp Dichotomy for Opening-Move Parameters.** For every positive integer `n`, either there
is a unique `a < n` with `encodedPPos a a = n` and no `r < n` with `encodedPPos n r = n`, or there
is a unique `r < n` with `encodedPPos n r = n` and no `a < n` with `encodedPPos a a = n`. -/
theorem existsUnique_diag_or_rowStart {n : ℕ} (hn : 0 < n) :
    ((∃! a : ℕ, a < n ∧ encodedPPos a a = n) ∧ ¬ ∃ r < n, encodedPPos n r = n) ∨
      ((∃! r : ℕ, r < n ∧ encodedPPos n r = n) ∧ ¬ ∃ a < n, encodedPPos a a = n) := by
  rcases mem_diagValues_or_mem_rowStarts hn with hD | hS
  · obtain ⟨a, ha⟩ := mem_diagValues.mp hD
    have han : a < n := ha ▸ lt_encodedPPos_diag a
    refine .inl ⟨⟨a, ⟨han, ha⟩, fun b ⟨_, hb⟩ ↦ encodedPPos_diag_injective (hb.trans ha.symm)⟩,
      fun ⟨r, hrn, hr⟩ ↦ Set.disjoint_left.mp disjoint_diagValues_rowStarts hD
        (mem_rowStarts_iff_exists.mpr ⟨r, hrn, hr⟩)⟩
  · obtain ⟨r, hrn, hr⟩ := mem_rowStarts_iff_exists.mp hS
    refine .inr ⟨⟨r, ⟨hrn, hr⟩, fun s ⟨hsn, hs⟩ ↦
        encodedPPos_inj_of_le hsn.le hrn.le (hs.trans hr.symm)⟩,
      fun ⟨a, _, ha⟩ ↦ Set.disjoint_right.mp disjoint_diagValues_rowStarts hS
        (mem_diagValues.mpr ⟨a, ha⟩)⟩

/-- **Unique Winning Opening Move in Three-Row Chomp (`ChompPos` form).** For every positive
integer `n`, the initial three-row Chomp rectangle `rectPos n` (`[n, n, n]`) has a unique winning
opening move. -/
theorem unique_winning_opening_move {n : ℕ} (hn : 0 < n) :
    ∃! v : ChompPos, IsWinningMove (rectPos n) v := by
  rcases existsUnique_diag_or_rowStart hn with
    ⟨⟨a, ⟨han, ha⟩, ha_uniq⟩, hno_r⟩ | ⟨⟨r, ⟨hrn, hr⟩, hr_uniq⟩, hno_a⟩
  · refine ⟨(rectPos n).reduceRow2 a han.le,
      isWinningMove_rectPos_iff.mpr (.inl ⟨a, han, ha, rfl⟩), fun v hv ↦ ?_⟩
    rcases isWinningMove_rectPos_iff.mp hv with ⟨b, hbn, hb, rfl⟩ | ⟨r, hrn, hr, _⟩
    · have hba : b = a := ha_uniq b ⟨hbn, hb⟩
      subst hba
      rfl
    · exact (hno_r ⟨r, hrn, hr⟩).elim
  · refine ⟨(rectPos n).reduceRow3 r hrn.le,
      isWinningMove_rectPos_iff.mpr (.inr ⟨r, hrn, hr, rfl⟩), fun v hv ↦ ?_⟩
    rcases isWinningMove_rectPos_iff.mp hv with ⟨a, han, ha, _⟩ | ⟨s, hsn, hs, rfl⟩
    · exact (hno_a ⟨a, han, ha⟩).elim
    · have hsr : s = r := hr_uniq s ⟨hsn, hs⟩
      subst hsr
      rfl

/-- **Unique Winning Opening Move in Three-Row Chomp (`Matrix` form).** For every positive integer
`n`, the initial `3 × n` binary Chomp matrix `chompInitialMatrix 3 n` has a unique winning opening
move `(i, j) : Fin 3 × Fin n`. -/
theorem unique_winning_opening_matrix_move {n : ℕ} (hn : 0 < n) :
    ∃! ij : Fin 3 × Fin n, IsWinningMatrixMove (chompInitialMatrix 3 n) ij.1 ij.2 :=
  (existsUnique_isWinningMatrixMove_iff n).mpr (unique_winning_opening_move hn)

/-- **Unique Winning Opening Move in Three-Row Chomp (`Digraph` form).** For every positive integer
`n`, the initial vertex `⟨rectPos n, hn⟩` in the normal-play impartial game digraph
`nonemptyChompDigraph` has a unique adjacent P-position option. -/
theorem unique_winning_opening_digraph_move {n : ℕ} (hn : 0 < n) :
    ∃! v : {u : ChompPos // 0 < u.p},
      nonemptyChompDigraph.Adj ⟨rectPos n, hn⟩ v ∧
        nonemptyChompDigraph.IsPPosition nonemptyChompDigraph_wellFounded_flip v := by
  obtain ⟨w, hw, hw_uniq⟩ := unique_winning_opening_move hn
  obtain ⟨hmv, hPw⟩ := isWinningMove_iff.mp hw
  refine ⟨⟨w, hPw.p_pos⟩,
    ⟨nonemptyChompDigraph_adj_iff.mpr hmv,
      (nonemptyChompDigraph_isPPosition_iff ⟨w, hPw.p_pos⟩).mpr hPw⟩,
    fun v ⟨hadj, hPv⟩ ↦ Subtype.ext (hw_uniq v.1 (isWinningMove_iff.mpr
      ⟨nonemptyChompDigraph_adj_iff.mp hadj,
        (nonemptyChompDigraph_isPPosition_iff v).mp hPv⟩))⟩

/-! ### 5. Small-Parameter Evaluations and Intended-Domain Benchmarks (`n = 1, …, 5`) -/

/-- Closed form along `r = 0`: for every `q : ℕ`, `encodedPPos q 0 = q + 1`. -/
theorem encodedPPos_zero_right (q : ℕ) : encodedPPos q 0 = q + 1 := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    cases q with
    | zero => exact encodedPPos_zero_zero
    | succ q =>
      have hmex : IsMexCell (q + 1) 0 := by
        rw [isMexCell_iff]
        rintro ⟨_, hlt⟩
        change encodedPPos q 0 < q + 1 at hlt
        rw [ih q (Nat.lt_succ_self q)] at hlt
        exact Nat.lt_irrefl (q + 1) hlt
      rw [hmex.encodedPPos_eq_posMex (Nat.zero_le (q + 1))]
      refine posMex_eq_iff.mpr ⟨by omega, ?_, fun k hk0 hlt ↦ ?_⟩
      · rw [mem_blocked, colBlocked_zero_right]
        rintro (hrow | hcol)
        · obtain ⟨a, ha, ha_eq⟩ := mem_rowBlocked.mp hrow
          rw [Nat.min_zero, ih a ha] at ha_eq
          omega
        · exact Finset.notMem_empty _ hcol
      · refine mem_blocked.mpr (.inl (mem_rowBlocked.mpr ⟨k - 1, by omega, ?_⟩))
        rw [Nat.min_zero, ih (k - 1) (by omega)]
        omega

/-- Unfolding-free image-union representation of `blocked q r` for finite-table evaluations. -/
private lemma blocked_eq_image_union (q r : ℕ) :
    blocked q r = (Finset.range q).image (fun a ↦ encodedPPos a (min a r)) ∪
      (Finset.range r).image (fun b ↦ encodedPPos q b) := by
  ext k
  simp [mem_blocked, mem_rowBlocked, mem_colBlocked]

/-- Factored evaluator for `encodedPPos` at any mex cell `(q, r)`. -/
private lemma eval_mexCell {q r m : ℕ} {A : Finset ℕ} (hrq : r ≤ q)
    (hmex : r = q ∨ q ≤ encodedPPos (q - 1) r)
    (hA : (Finset.range q).image (fun a ↦ encodedPPos a (min a r)) ∪
        (Finset.range r).image (fun b ↦ encodedPPos q b) = A)
    (hm : 0 < m ∧ m ∉ A ∧ ∀ k < m, 0 < k → k ∈ A) :
    encodedPPos q r = m := by
  have hcell : IsMexCell q r := by
    rw [isMexCell_iff]
    omega
  rw [hcell.encodedPPos_eq_posMex hrq, blocked_eq_image_union, hA]
  exact posMex_eq_iff.mpr ⟨hm.1, hm.2.1, fun k hk0 hkm ↦ hm.2.2 k hkm hk0⟩

/-- Table value `encodedPPos 1 0 = 2`. -/
@[simp, grind =] theorem encodedPPos_one_zero : encodedPPos 1 0 = 2 :=
  encodedPPos_zero_right 1

/-- Table value `encodedPPos 1 1 = 3`. -/
@[simp, grind =] theorem encodedPPos_one_one : encodedPPos 1 1 = 3 :=
  eval_mexCell (by decide) (.inl rfl) (by simp [Finset.range_add_one]; rfl) (by decide)

/-- Table value `encodedPPos 2 0 = 3`. -/
@[simp, grind =] theorem encodedPPos_two_zero : encodedPPos 2 0 = 3 :=
  encodedPPos_zero_right 2

/-- Table value `encodedPPos 2 1 = 2` (the first row-start). -/
@[simp, grind =] theorem encodedPPos_two_one : encodedPPos 2 1 = 2 :=
  eval_mexCell (by decide) (.inr (by simp)) (by simp [Finset.range_add_one]; rfl) (by decide)

/-- Closed form along `r = 1`: for every `q ≥ 2`, `encodedPPos q 1 = 2`. -/
theorem encodedPPos_one_right_of_two_le {q : ℕ} (hq : 2 ≤ q) : encodedPPos q 1 = 2 := by
  rw [encodedPPos_eq_of_le_of_le (q := 2) (r := 1) (by decide) (by simp) hq, encodedPPos_two_one]

/-- Table value `encodedPPos 2 2 = 4`. -/
@[simp, grind =] theorem encodedPPos_two_two : encodedPPos 2 2 = 4 :=
  eval_mexCell (by decide) (.inl rfl) (by simp [Finset.range_add_one]; rfl) (by decide)

/-- Table value `encodedPPos 3 0 = 4`. -/
@[simp, grind =] theorem encodedPPos_three_zero : encodedPPos 3 0 = 4 :=
  encodedPPos_zero_right 3

/-- Table value `encodedPPos 3 1 = 2` (constant propagation from `(2, 1)`). -/
@[simp, grind =] theorem encodedPPos_three_one : encodedPPos 3 1 = 2 :=
  encodedPPos_one_right_of_two_le (by decide)

/-- Table value `encodedPPos 3 2 = 5`. -/
@[simp, grind =] theorem encodedPPos_three_two : encodedPPos 3 2 = 5 :=
  eval_mexCell (by decide) (.inr (by simp)) (by simp [Finset.range_add_one]; rfl) (by decide)

/-- Table value `encodedPPos 3 3 = 6`. -/
@[simp, grind =] theorem encodedPPos_three_three : encodedPPos 3 3 = 6 :=
  eval_mexCell (by decide) (.inl rfl) (by simp [Finset.range_add_one]; rfl) (by decide)

/-- Table value `encodedPPos 4 0 = 5`. -/
@[simp, grind =] theorem encodedPPos_four_zero : encodedPPos 4 0 = 5 :=
  encodedPPos_zero_right 4

/-- Table value `encodedPPos 4 1 = 2` (constant propagation from `(2, 1)`). -/
@[simp, grind =] theorem encodedPPos_four_one : encodedPPos 4 1 = 2 :=
  encodedPPos_one_right_of_two_le (by decide)

/-- Table value `encodedPPos 4 2 = 6`. -/
@[simp, grind =] theorem encodedPPos_four_two : encodedPPos 4 2 = 6 :=
  eval_mexCell (by decide) (.inr (by simp)) (by simp [Finset.range_add_one]; rfl) (by decide)

/-- Table value `encodedPPos 4 3 = 7`. -/
@[simp, grind =] theorem encodedPPos_four_three : encodedPPos 4 3 = 7 :=
  eval_mexCell (by decide) (.inr (by simp)) (by simp [Finset.range_add_one]; rfl) (by decide)

/-- Table value `encodedPPos 4 4 = 8`. -/
@[simp, grind =] theorem encodedPPos_four_four : encodedPPos 4 4 = 8 :=
  eval_mexCell (by decide) (.inl rfl) (by simp [Finset.range_add_one]; rfl) (by decide)

/-- Table value `encodedPPos 5 0 = 6`. -/
@[simp, grind =] theorem encodedPPos_five_zero : encodedPPos 5 0 = 6 :=
  encodedPPos_zero_right 5

/-- Table value `encodedPPos 5 1 = 2` (constant propagation from `(2, 1)`). -/
@[simp, grind =] theorem encodedPPos_five_one : encodedPPos 5 1 = 2 :=
  encodedPPos_one_right_of_two_le (by decide)

/-- Table value `encodedPPos 5 2 = 7`. -/
@[simp, grind =] theorem encodedPPos_five_two : encodedPPos 5 2 = 7 :=
  eval_mexCell (by decide) (.inr (by simp)) (by simp [Finset.range_add_one]; rfl) (by decide)

/-- Table value `encodedPPos 5 3 = 5` (the second row-start). -/
@[simp, grind =] theorem encodedPPos_five_three : encodedPPos 5 3 = 5 :=
  eval_mexCell (by decide) (.inr (by simp)) (by simp [Finset.range_add_one]; rfl) (by decide)

/-- Concrete non-vacuity witness for the interval-blocking principle `Ioo_subset_colBlocked` at
`r = 1 < q = 3 < p = 5` with non-empty interval `Finset.Ioo 3 5 = {4}`: `5 ∉ colBlocked 3 1` and
`5 ∈ colBlocked 4 1`, forcing `4 ∈ colBlocked 3 1`. -/
theorem interval_blocking_benchmark_three_five :
    5 ∉ colBlocked 3 1 ∧ 5 ∈ colBlocked 4 1 ∧ 4 ∈ colBlocked 3 1 := by
  have hnot : 5 ∉ colBlocked 3 1 := by simp [mem_colBlocked]
  have hmem4 : 5 ∈ colBlocked 4 1 := mem_colBlocked.mpr ⟨0, by decide, encodedPPos_four_zero⟩
  have hall : ∀ t, 3 < t → t < 5 → 5 ∈ colBlocked t 1 := by
    intro t ht3 ht5
    have ht4 : t = 4 := by omega
    exact ht4 ▸ hmem4
  have hsub : Finset.Ioo 3 5 ⊆ colBlocked 3 1 :=
    Ioo_subset_colBlocked (by decide) (by decide) hnot hall
  exact ⟨hnot, hmem4, hsub (by decide)⟩

/-- **Concrete Intended-Domain Opening-Move Benchmarks (`n = 1, 2, 3, 4, 5`).** Joint verification
across both opening-move regimes (`diagValues` at `n = 1, 3, 4` and `rowStarts` at `n = 2, 5`),
winning `ChompPos` and `3 × n` matrix moves, row-start propagation (`5 ∈ colBlocked 4 3`), and
non-empty interval blocking (`r = 1 < q = 3 < p = 5`). -/
theorem opening_move_benchmarks :
    (1 ∈ diagValues ∧ IsWinningMove (rectPos 1) ⟨1, 0, 0, by decide, by decide⟩ ∧
      IsWinningMatrixMove (chompInitialMatrix 3 1) 1 0) ∧
    (2 ∈ rowStarts ∧ IsWinningMove (rectPos 2) ⟨2, 2, 1, by decide, by decide⟩ ∧
      IsWinningMatrixMove (chompInitialMatrix 3 2) 2 1) ∧
    (3 ∈ diagValues ∧ IsWinningMove (rectPos 3) ⟨3, 1, 1, by decide, by decide⟩ ∧
      IsWinningMatrixMove (chompInitialMatrix 3 3) 1 1) ∧
    (4 ∈ diagValues ∧ IsWinningMove (rectPos 4) ⟨4, 2, 2, by decide, by decide⟩ ∧
      IsWinningMatrixMove (chompInitialMatrix 3 4) 1 2) ∧
    (5 ∈ rowStarts ∧ IsWinningMove (rectPos 5) ⟨5, 5, 3, by decide, by decide⟩ ∧
      IsWinningMatrixMove (chompInitialMatrix 3 5) 2 3 ∧
      5 ∈ colBlocked 4 3 ∧
      5 ∉ colBlocked 3 1 ∧ 5 ∈ colBlocked 4 1 ∧ 4 ∈ colBlocked 3 1) := by
  obtain ⟨h5_not31, h5_mem41, h4_mem31⟩ := interval_blocking_benchmark_three_five
  refine ⟨⟨mem_diagValues.mpr ⟨0, encodedPPos_zero_zero⟩,
      isWinningMove_rectPos_diag (by decide) encodedPPos_zero_zero,
      isWinningMatrixMove_initial_iff.mpr (.inl ⟨rfl, encodedPPos_zero_zero⟩)⟩,
    ⟨mem_rowStarts_iff_exists.mpr ⟨1, by decide, encodedPPos_two_one⟩,
      isWinningMove_rectPos_rowStart (by decide) encodedPPos_two_one,
      isWinningMatrixMove_initial_iff.mpr (.inr ⟨rfl, encodedPPos_two_one⟩)⟩,
    ⟨mem_diagValues.mpr ⟨1, encodedPPos_one_one⟩,
      isWinningMove_rectPos_diag (by decide) encodedPPos_one_one,
      isWinningMatrixMove_initial_iff.mpr (.inl ⟨rfl, encodedPPos_one_one⟩)⟩,
    ⟨mem_diagValues.mpr ⟨2, encodedPPos_two_two⟩,
      isWinningMove_rectPos_diag (by decide) encodedPPos_two_two,
      isWinningMatrixMove_initial_iff.mpr (.inl ⟨rfl, encodedPPos_two_two⟩)⟩,
    ⟨mem_rowStarts_iff_exists.mpr ⟨3, by decide, encodedPPos_five_three⟩,
      isWinningMove_rectPos_rowStart (by decide) encodedPPos_five_three,
      isWinningMatrixMove_initial_iff.mpr (.inr ⟨rfl, encodedPPos_five_three⟩),
      mem_colBlocked_of_encodedPPos_eq encodedPPos_five_three (by decide) (by decide),
      h5_not31, h5_mem41, h4_mem31⟩⟩

end Papers.arxiv_2605_23837
