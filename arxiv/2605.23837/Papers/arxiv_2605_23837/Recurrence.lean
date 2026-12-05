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

public import Papers.arxiv_2605_23837.Game

/-!
# Encoded P-Positions, Blocked-Value Recurrence, and Interval Blocking

This module formalizes the two-variable P-position encoding and the local interval-blocking
theory for three-row Chomp under standard Lean axioms:

1. **Encoded P-position function (`encodedPPos`)**:
   - Strict inequality `IsPPos.r_lt_p` (`r < p` for every three-row P-position) derived from
     three-row rectangular strategy-stealing.
   - Existence and uniqueness `encoded_pPos_existsUnique` of the integer `p > r` encoding the
     unique P-position reachable by reducing the top row of any sufficiently long `[k, q, r]`
     (`r ≤ q`), proved by uniqueness under row-1 reductions and strong induction on `q + r`.
   - The function `encodedPPos q r` (`f(q, r)`), its specification `encodedPPos_spec`, winning
     top-row reduction `isWinningMove_reduceRow1_encodedPPos`, and exact P-position equivalence
     `isPPos_iff_encodedPPos_eq`.
2. **Blocked-value sets and the Brouwer–Horváth–Molnár-Sáska–Szabó recurrence**:
   - Row-blocked values `rowBlocked q r` (`R(q, r)`), column-blocked values `colBlocked q r`
     (`C(q, r)`), combined blocked set `blocked q r` (`B(q, r)`), positive minimum excluded value
     `posMex` (`\mathrm{mex}(A) = \min \{k > 0 : k \notin A\}`), and mex-cell predicate `IsMexCell`.
   - Complete proof of the two-branch recurrence `encodedPPos_recurrence` together with branch
     specializations `encodedPPos_eq_prev` and `IsMexCell.encodedPPos_eq_posMex`.
3. **Mex-cell saturation and non-attacking properties**:
   - Mex-cell and initial-interval blocking `isMexCell_of_lt_encodedPPos`,
     `Icc_subset_blocked_of_lt_encodedPPos`, and `isMexCell_and_Icc_subset_blocked` when
     `q < encodedPPos q r`.
   - Non-attacking consequences `encodedPPos_inj_of_le`, `injOn_encodedPPos_Iic`,
     `encodedPPos_ne_of_lt`, and `notMem_rowBlocked_of_encodedPPos_eq`.
4. **Local interval-blocking and rightmost-hole principles**:
   - Interval blocking `Ioo_subset_colBlocked` and `Icc_subset_colBlocked`: if `0 ≤ r < q < p`,
     `p ∉ colBlocked q r`, and `p ∈ colBlocked t r` for every `q < t < p`, then every intermediate
     value `q + 1, …, p - 1` lies in `colBlocked q r`.
   - Rightmost-hole lower bound `le_encodedPPos_of_rightmost_hole`: under the same hypotheses,
     `q < encodedPPos q r` forces `p ≤ encodedPPos q r`.

## Main declarations

- `Papers.arxiv_2605_23837.encoded_pPos_existsUnique`,
  `Papers.arxiv_2605_23837.encodedPPos`, `Papers.arxiv_2605_23837.encodedPPos_spec`,
  `Papers.arxiv_2605_23837.isWinningMove_reduceRow1_encodedPPos`,
  `Papers.arxiv_2605_23837.isPPos_iff_encodedPPos_eq`
- `Papers.arxiv_2605_23837.rowBlocked`, `Papers.arxiv_2605_23837.colBlocked`,
  `Papers.arxiv_2605_23837.blocked`, `Papers.arxiv_2605_23837.posMex`,
  `Papers.arxiv_2605_23837.IsMexCell`
- `Papers.arxiv_2605_23837.encodedPPos_recurrence`,
  `Papers.arxiv_2605_23837.encodedPPos_eq_prev`,
  `Papers.arxiv_2605_23837.IsMexCell.encodedPPos_eq_posMex`
- `Papers.arxiv_2605_23837.isMexCell_of_lt_encodedPPos`,
  `Papers.arxiv_2605_23837.Icc_subset_blocked_of_lt_encodedPPos`,
  `Papers.arxiv_2605_23837.injOn_encodedPPos_Iic`,
  `Papers.arxiv_2605_23837.encodedPPos_ne_of_lt`,
  `Papers.arxiv_2605_23837.notMem_rowBlocked_of_encodedPPos_eq`
- `Papers.arxiv_2605_23837.Ioo_subset_colBlocked`,
  `Papers.arxiv_2605_23837.Icc_subset_colBlocked`,
  `Papers.arxiv_2605_23837.le_encodedPPos_of_rightmost_hole`

## Source correspondence

- `chomp_unique_opening_sheiner_revised.tex`, Section 2
  ("The recurrence", lines 87–292) and Section 3 ("A local blocking principle", lines 294–389):
  - `\label{lem:encodedexistence}`: `encoded_pPos_existsUnique`, `encodedPPos`, `lt_encodedPPos`,
    `encodedPPos_spec`, `encodedPPos_eq_of_isPPos_diag`, `encodedPPos_eq_of_isPPos`,
    `isPPos_of_encodedPPos_lt`, `isPPos_of_le_encodedPPos`, `reduceRow1_encodedPPos_of_lt`,
    `reduceRow1_encodedPPos_of_le`, `isWinningMove_reduceRow1_encodedPPos`, `IsPPos.r_lt_p`,
    `IsPPos.encodedPPos_eq`, `isPPos_iff_encodedPPos_eq`, `encodedPPos_zero_zero`.
  - `\label{eq:recurrence}`: `rowBlocked`, `rowBlocked_eq_union`, `colBlocked`, `blocked`,
    `posMex`, `posMex_eq_sInf`, `IsMexCell`, `encodedPPos_recurrence`, `encodedPPos_eq_prev`,
    `IsMexCell.encodedPPos_eq_posMex`.
  - `\label{lem:mexcell}`: `isMexCell_of_lt_encodedPPos`, `Icc_subset_blocked_of_lt_encodedPPos`,
    `isMexCell_and_Icc_subset_blocked`.
  - `\label{lem:nonattacking}`: `injOn_encodedPPos_Iic`, `encodedPPos_inj_of_le`,
    `encodedPPos_ne_of_lt`, `notMem_rowBlocked_of_encodedPPos_eq`.
  - `\label{lem:intervalblocking}`: `Ioo_subset_colBlocked`, `Icc_subset_colBlocked`.
  - `\label{lem:rightmosthole}`: `le_encodedPPos_of_rightmost_hole`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_23837

/-! ### 1. Encoded P-Position Function (`encodedPPos`) -/

/-- Every three-row P-position `u = [p, q, r]` satisfies `r < p`, since `r = p` would force
`u = [p, p, p]` (`rectPos p`) with `p > 0`, contradicting strategy-stealing. -/
theorem IsPPos.r_lt_p {u : ChompPos} (hu : IsPPos u) : u.r < u.p := by
  have hp : 0 < u.p := hu.p_pos
  have hqp : u.q ≤ u.p := u.q_le_p
  have hrq : u.r ≤ u.q := u.r_le_q
  by_contra hnot
  have heq : u = rectPos u.p :=
    ChompPos.ext rfl (by rw [rectPos_q]; omega) (by rw [rectPos_r]; omega)
  exact not_isPPos_rectPos hp (heq ▸ hu)

private def encodedPos (p q r : ℕ) (hrq : r ≤ q) : ChompPos :=
  (ChompPos.mk (max p q) q r (le_max_right p q) hrq).reduceRow1 p

private lemma encodedPos_eq_diag {p q r : ℕ} (hrq : r ≤ q) (hrp : r ≤ p) (hpq : p < q) :
    encodedPos p q r hrq = ⟨p, p, r, le_rfl, hrp⟩ :=
  reduceRow1_eq_of_r_le_of_le_q hrp hpq.le

private lemma encodedPos_eq_of_le {p q r : ℕ} (hrq : r ≤ q) (hqp : q ≤ p) :
    encodedPos p q r hrq = ⟨p, q, r, hqp, hrq⟩ :=
  reduceRow1_eq_of_q_le hqp

private lemma encodedPos_reduceRow1 {p₁ p₂ q r : ℕ} (hrq : r ≤ q) (hp : p₁ ≤ p₂) :
    (encodedPos p₂ q r hrq).reduceRow1 p₁ = encodedPos p₁ q r hrq := by
  refine ChompPos.ext rfl ?_ ?_
  · change min p₁ (min p₂ q) = min p₁ q; omega
  · change min p₁ (min p₂ r) = min p₁ r; omega

private lemma isPPos_encodedPos_iff {p q r : ℕ} (hrq : r ≤ q) (hrp : r < p) :
    IsPPos (encodedPos p q r hrq) ↔
      (∃ _ : p < q, IsPPos ⟨p, p, r, le_rfl, hrp.le⟩) ∨
        (∃ hqp : q ≤ p, IsPPos ⟨p, q, r, hqp, hrq⟩) := by
  by_cases hpq : p < q
  · rw [encodedPos_eq_diag hrq hrp.le hpq]
    exact ⟨fun hP ↦ .inl ⟨hpq, hP⟩,
      fun h ↦ h.elim (fun ⟨_, hP⟩ ↦ hP) (fun ⟨hqp, _⟩ ↦ absurd hpq (not_lt.mpr hqp))⟩
  · have hqp : q ≤ p := le_of_not_gt hpq
    rw [encodedPos_eq_of_le hrq hqp]
    exact ⟨fun hP ↦ .inr ⟨hqp, hP⟩,
      fun h ↦ h.elim (fun ⟨hlt, _⟩ ↦ absurd hlt hpq) (fun ⟨_, hP⟩ ↦ hP)⟩

private lemma encoded_pPos_unique {q r p₁ p₂ : ℕ} (hrq : r ≤ q)
    (h₁ : ∃ hrp₁ : r < p₁,
      (∃ _ : p₁ < q, IsPPos ⟨p₁, p₁, r, le_rfl, hrp₁.le⟩) ∨
        (∃ hqp₁ : q ≤ p₁, IsPPos ⟨p₁, q, r, hqp₁, hrq⟩))
    (h₂ : ∃ hrp₂ : r < p₂,
      (∃ _ : p₂ < q, IsPPos ⟨p₂, p₂, r, le_rfl, hrp₂.le⟩) ∨
        (∃ hqp₂ : q ≤ p₂, IsPPos ⟨p₂, q, r, hqp₂, hrq⟩)) :
    p₁ = p₂ := by
  obtain ⟨hrp₁, hor₁⟩ := h₁
  obtain ⟨hrp₂, hor₂⟩ := h₂
  have hP₁ : IsPPos (encodedPos p₁ q r hrq) := (isPPos_encodedPos_iff hrq hrp₁).mpr hor₁
  have hP₂ : IsPPos (encodedPos p₂ q r hrq) := (isPPos_encodedPos_iff hrq hrp₂).mpr hor₂
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmv : ChompMove (encodedPos p₂ q r hrq) (encodedPos p₁ q r hrq) := by
      rw [← encodedPos_reduceRow1 hrq hlt.le]
      exact chompMove_reduceRow1 hlt
    exact not_isPPos_of_chompMove hP₂ hmv hP₁
  · have hmv : ChompMove (encodedPos p₁ q r hrq) (encodedPos p₂ q r hrq) := by
      rw [← encodedPos_reduceRow1 hrq hgt.le]
      exact chompMove_reduceRow1 hgt
    exact not_isPPos_of_chompMove hP₁ hmv hP₂

/-- **Existence and Uniqueness of the Encoded P-Position.** For every `q ≥ r ≥ 0`, there is a
unique integer `p > r` such that either `r < p < q` and `[p, p, r]` is a P-position, or `q ≤ p`
and `[p, q, r]` is a P-position. -/
theorem encoded_pPos_existsUnique {q r : ℕ} (hrq : r ≤ q) :
    ∃! p : ℕ, ∃ hrp : r < p,
      (∃ _ : p < q, IsPPos ⟨p, p, r, le_rfl, hrp.le⟩) ∨
        (∃ hqp : q ≤ p, IsPPos ⟨p, q, r, hqp, hrq⟩) := by
  suffices ∀ s : ℕ, ∀ q r : ℕ, q + r = s → ∀ hrq : r ≤ q,
      ∃ p : ℕ, ∃ hrp : r < p,
        (∃ _ : p < q, IsPPos ⟨p, p, r, le_rfl, hrp.le⟩) ∨
          (∃ hqp : q ≤ p, IsPPos ⟨p, q, r, hqp, hrq⟩) by
    obtain ⟨p, hp⟩ := this (q + r) q r rfl hrq
    exact ⟨p, hp, fun p' hp' ↦ encoded_pPos_unique hrq hp' hp⟩
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro q r hsum hrq
    classical
    let rowCand : Fin q → ℕ := fun a ↦
      Classical.choose
        (ih (a.1 + min a.1 r) (by have := a.2; omega) a.1 (min a.1 r) rfl (Nat.min_le_left _ _))
    let colCand : Fin r → ℕ := fun b ↦
      Classical.choose
        (ih (q + b.1) (by have := b.2; omega) q b.1 rfl (b.2.le.trans hrq))
    let blockedCand : Finset ℕ := Finset.univ.image rowCand ∪ Finset.univ.image colCand
    let p : ℕ := max q (blockedCand.sup id) + 1
    have hq_lt_p : q < p := Nat.lt_succ_of_le (le_max_left _ _)
    have hsup_lt_p : blockedCand.sup id < p := Nat.lt_succ_of_le (le_max_right _ _)
    have hqp : q ≤ p := hq_lt_p.le
    have hrp : r < p := hrq.trans_lt hq_lt_p
    let u : ChompPos := ⟨p, q, r, hqp, hrq⟩
    by_cases hex : ∃ k : ℕ, r < k ∧ k < p ∧ IsPPos (u.reduceRow1 k)
    · obtain ⟨k, hrk, _, hPk⟩ := hex
      refine ⟨k, hrk, ?_⟩
      by_cases hkq : k < q
      · rw [reduceRow1_eq_of_r_le_of_le_q (u := u) hrk.le hkq.le] at hPk
        exact .inl ⟨hkq, hPk⟩
      · have hqk : q ≤ k := le_of_not_gt hkq
        rw [reduceRow1_eq_of_q_le (u := u) hqk] at hPk
        exact .inr ⟨hqk, hPk⟩
    · refine ⟨p, hrp, .inr ⟨hqp, isPPos_iff.mpr ⟨Nat.zero_lt_of_lt hq_lt_p, fun v huv hPv ↦ ?_⟩⟩⟩
      rcases chompMove_iff.mp huv with ⟨k, hkp, rfl⟩ | ⟨a, haq, rfl⟩ | ⟨b, hbr, rfl⟩
      · by_cases hk0 : k = 0
        · rw [hk0, reduceRow1_zero] at hPv
          exact not_isPPos_zeroPos hPv
        · by_cases hkr : k ≤ r
          · rw [reduceRow1_eq_rectPos hkr] at hPv
            exact not_isPPos_rectPos (Nat.pos_of_ne_zero hk0) hPv
          · exact hex ⟨k, lt_of_not_ge hkr, hkp, hPv⟩
      · change a < q at haq
        have hsum_a : a + min a r < s := by have := Nat.min_le_right a r; omega
        have hspec := Classical.choose_spec
          (ih (a + min a r) hsum_a a (min a r) rfl (Nat.min_le_left a r))
        have hap : a ≤ p := haq.le.trans hqp
        have hp_eq : p = rowCand ⟨a, haq⟩ :=
          encoded_pPos_unique (Nat.min_le_left a r) ⟨hPv.r_lt_p, .inr ⟨hap, hPv⟩⟩ hspec
        have hmem : p ∈ blockedCand := by
          rw [hp_eq]
          exact Finset.mem_union_left _ (Finset.mem_image_of_mem rowCand (Finset.mem_univ _))
        exact (Finset.le_sup (f := id) hmem).not_gt hsup_lt_p
      · change b < r at hbr
        have hbq : b ≤ q := hbr.le.trans hrq
        have hspec := Classical.choose_spec (ih (q + b) (by omega) q b rfl hbq)
        have hp_eq : p = colCand ⟨b, hbr⟩ :=
          encoded_pPos_unique hbq ⟨hPv.r_lt_p, .inr ⟨hqp, hPv⟩⟩ hspec
        have hmem : p ∈ blockedCand := by
          rw [hp_eq]
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem colCand (Finset.mem_univ _))
        exact (Finset.le_sup (f := id) hmem).not_gt hsup_lt_p

/-- Two-variable P-position encoding `f(q, r)`: for `r ≤ q`, the unique `p > r` encoding a
three-row P-position with lower parameters `(q, r)` (and totalized to `r + 1` when `q < r`). -/
noncomputable def encodedPPos (q r : ℕ) : ℕ :=
  if hrq : r ≤ q then Classical.choose (encoded_pPos_existsUnique hrq) else r + 1

/-- Definitional unfolding of `encodedPPos`. -/
lemma encodedPPos_def (q r : ℕ) :
    encodedPPos q r =
      if hrq : r ≤ q then Classical.choose (encoded_pPos_existsUnique hrq) else r + 1 := rfl

/-- `encodedPPos q r` is strictly larger than `r` for all `q, r : ℕ`. -/
theorem lt_encodedPPos (q r : ℕ) : r < encodedPPos q r := by
  rw [encodedPPos_def]
  split_ifs with hrq
  · exact (Classical.choose_spec (encoded_pPos_existsUnique hrq)).1.1
  · omega

/-- `encodedPPos q r` is positive for all `q, r : ℕ`. -/
theorem encodedPPos_pos (q r : ℕ) : 0 < encodedPPos q r :=
  Nat.zero_lt_of_lt (lt_encodedPPos q r)

/-- Any fixed point `encodedPPos p r = p` satisfies `r < p`. -/
theorem lt_of_encodedPPos_eq {p r : ℕ} (h : encodedPPos p r = p) : r < p :=
  h ▸ lt_encodedPPos p r

/-- **Specification of `encodedPPos`.** When `r ≤ q`, either `encodedPPos q r < q` and
`[encodedPPos q r, encodedPPos q r, r]` is a P-position, or `q ≤ encodedPPos q r` and
`[encodedPPos q r, q, r]` is a P-position. -/
theorem encodedPPos_spec {q r : ℕ} (hrq : r ≤ q) :
    (encodedPPos q r < q ∧
        IsPPos ⟨encodedPPos q r, encodedPPos q r, r, le_rfl, (lt_encodedPPos q r).le⟩) ∨
      ∃ hqp : q ≤ encodedPPos q r, IsPPos ⟨encodedPPos q r, q, r, hqp, hrq⟩ := by
  have hspec := (Classical.choose_spec (encoded_pPos_existsUnique hrq)).1
  have heq : Classical.choose (encoded_pPos_existsUnique hrq) = encodedPPos q r := by
    rw [encodedPPos_def, dite_eq_left hrq]
  obtain ⟨_, hor⟩ := heq ▸ hspec
  exact hor.elim (fun ⟨hlt, hP⟩ ↦ .inl ⟨hlt, hP⟩) .inr

/-- Uniqueness of `encodedPPos` in the diagonal branch `r < p < q`: if `[p, p, r]` is a
P-position, then `encodedPPos q r = p`. -/
theorem encodedPPos_eq_of_isPPos_diag {p q r : ℕ} (hrp : r < p) (hpq : p < q)
    (hP : IsPPos ⟨p, p, r, le_rfl, hrp.le⟩) : encodedPPos q r = p := by
  have hrq : r ≤ q := (hrp.trans hpq).le
  rw [encodedPPos_def, dite_eq_left hrq]
  exact ((Classical.choose_spec (encoded_pPos_existsUnique hrq)).2 p ⟨hrp, .inl ⟨hpq, hP⟩⟩).symm

/-- Uniqueness of `encodedPPos` in the upper branch `r ≤ q ≤ p`: if `[p, q, r]` is a P-position,
then `encodedPPos q r = p`. -/
theorem encodedPPos_eq_of_isPPos {p q r : ℕ} (hqp : q ≤ p) (hrq : r ≤ q)
    (hP : IsPPos ⟨p, q, r, hqp, hrq⟩) : encodedPPos q r = p := by
  rw [encodedPPos_def, dite_eq_left hrq]
  exact ((Classical.choose_spec (encoded_pPos_existsUnique hrq)).2 p
    ⟨hP.r_lt_p, .inr ⟨hqp, hP⟩⟩).symm

/-- When `r ≤ q` and `encodedPPos q r < q`, `[encodedPPos q r, encodedPPos q r, r]` is a
P-position. -/
theorem isPPos_of_encodedPPos_lt {q r : ℕ} (hrq : r ≤ q) (hlt : encodedPPos q r < q) :
    IsPPos ⟨encodedPPos q r, encodedPPos q r, r, le_rfl, (lt_encodedPPos q r).le⟩ := by
  rcases encodedPPos_spec hrq with ⟨_, hP⟩ | ⟨hqp, _⟩
  · exact hP
  · exact absurd hlt (not_lt.mpr hqp)

/-- When `r ≤ q` and `q ≤ encodedPPos q r`, `[encodedPPos q r, q, r]` is a P-position. -/
theorem isPPos_of_le_encodedPPos {q r : ℕ} (hrq : r ≤ q) (hle : q ≤ encodedPPos q r) :
    IsPPos ⟨encodedPPos q r, q, r, hle, hrq⟩ := by
  rcases encodedPPos_spec hrq with ⟨hlt, _⟩ | ⟨_, hP⟩
  · exact absurd hlt (not_lt.mpr hle)
  · exact hP

/-- When `encodedPPos q r < q`, reducing the first row of `[k, q, r]` to `encodedPPos q r` gives
`[encodedPPos q r, encodedPPos q r, r]`. -/
theorem reduceRow1_encodedPPos_of_lt {k q r : ℕ} (hqk : q ≤ k) (hrq : r ≤ q)
    (hlt : encodedPPos q r < q) :
    (ChompPos.mk k q r hqk hrq).reduceRow1 (encodedPPos q r) =
      ⟨encodedPPos q r, encodedPPos q r, r, le_rfl, (lt_encodedPPos q r).le⟩ :=
  reduceRow1_eq_of_r_le_of_le_q (lt_encodedPPos q r).le hlt.le

/-- When `q ≤ encodedPPos q r`, reducing the first row of `[k, q, r]` to `encodedPPos q r` gives
`[encodedPPos q r, q, r]`. -/
theorem reduceRow1_encodedPPos_of_le {k q r : ℕ} (hqk : q ≤ k) (hrq : r ≤ q)
    (hle : q ≤ encodedPPos q r) :
    (ChompPos.mk k q r hqk hrq).reduceRow1 (encodedPPos q r) =
      ⟨encodedPPos q r, q, r, hle, hrq⟩ :=
  reduceRow1_eq_of_q_le hle

/-- Reducing the first row of `[k, q, r]` (`r ≤ q ≤ k`) to `encodedPPos q r` always produces the
encoded P-position. -/
theorem isPPos_reduceRow1_encodedPPos {k q r : ℕ} (hqk : q ≤ k) (hrq : r ≤ q) :
    IsPPos ((ChompPos.mk k q r hqk hrq).reduceRow1 (encodedPPos q r)) := by
  by_cases hlt : encodedPPos q r < q
  · rw [reduceRow1_encodedPPos_of_lt hqk hrq hlt]
    exact isPPos_of_encodedPPos_lt hrq hlt
  · have hle : q ≤ encodedPPos q r := le_of_not_gt hlt
    rw [reduceRow1_encodedPPos_of_le hqk hrq hle]
    exact isPPos_of_le_encodedPPos hrq hle

/-- From any sufficiently long position `[k, q, r]` with `encodedPPos q r < k`, reducing the
first row to `encodedPPos q r` is a winning move. -/
theorem isWinningMove_reduceRow1_encodedPPos {k q r : ℕ} (hqk : q ≤ k) (hrq : r ≤ q)
    (hk : encodedPPos q r < k) :
    IsWinningMove ⟨k, q, r, hqk, hrq⟩ ((ChompPos.mk k q r hqk hrq).reduceRow1 (encodedPPos q r)) :=
  isWinningMove_iff.mpr ⟨chompMove_reduceRow1 hk, isPPos_reduceRow1_encodedPPos hqk hrq⟩

/-- Every three-row P-position `u` satisfies `encodedPPos u.q u.r = u.p`. -/
theorem IsPPos.encodedPPos_eq {u : ChompPos} (hu : IsPPos u) :
    encodedPPos u.q u.r = u.p :=
  encodedPPos_eq_of_isPPos u.q_le_p u.r_le_q hu

/-- A three-row position `[p, q, r]` (`r ≤ q ≤ p`) is a P-position if and only if
`encodedPPos q r = p`. -/
theorem isPPos_iff_encodedPPos_eq {p q r : ℕ} (hqp : q ≤ p) (hrq : r ≤ q) :
    IsPPos ⟨p, q, r, hqp, hrq⟩ ↔ encodedPPos q r = p :=
  ⟨fun hP ↦ encodedPPos_eq_of_isPPos hqp hrq hP,
    fun heq ↦ heq ▸ isPPos_of_le_encodedPPos hrq (heq.symm ▸ hqp)⟩

/-- Base value `encodedPPos 0 0 = 1`, encoding the unique single-row P-position `[1, 0, 0]`. -/
@[simp, grind =] theorem encodedPPos_zero_zero : encodedPPos 0 0 = 1 :=
  (isPPos_iff_encodedPPos_eq (Nat.zero_le 1) le_rfl).mp
    (singleRowPos_def 1 ▸ isPPos_singleRowPos_iff.mpr rfl)

/-! ### 2. Blocked Sets, Positive Minimum Excluded Value, and the Recurrence -/

/-- Set `R(q, r) = {encodedPPos a (min a r) : 0 ≤ a < q}` of values blocked by moves reducing the
second row when computing `encodedPPos q r`. -/
noncomputable def rowBlocked (q r : ℕ) : Finset ℕ :=
  (Finset.range q).image fun a ↦ encodedPPos a (min a r)

/-- Definitional unfolding of `rowBlocked`. -/
lemma rowBlocked_def (q r : ℕ) :
    rowBlocked q r = (Finset.range q).image fun a ↦ encodedPPos a (min a r) := rfl

/-- Membership characterization for `rowBlocked q r`. -/
@[simp, grind =] theorem mem_rowBlocked {q r k : ℕ} :
    k ∈ rowBlocked q r ↔ ∃ a < q, encodedPPos a (min a r) = k := by
  rw [rowBlocked_def, Finset.mem_image]
  simp only [Finset.mem_range]

/-- `rowBlocked 0 r` is empty. -/
@[simp, grind =] theorem rowBlocked_zero_left (r : ℕ) : rowBlocked 0 r = ∅ := by
  rw [rowBlocked_def, Finset.range_zero, Finset.image_empty]

/-- When `r ≤ q`, `rowBlocked q r` decomposes into the diagonal values `{encodedPPos a a : a < r}`
and the row-`r` values `{encodedPPos a r : r ≤ a < q}`. -/
theorem rowBlocked_eq_union {q r : ℕ} (hrq : r ≤ q) :
    rowBlocked q r =
      (Finset.range r).image (fun a ↦ encodedPPos a a) ∪
        (Finset.Ico r q).image (fun a ↦ encodedPPos a r) := by
  ext k
  simp only [mem_rowBlocked, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_Ico]
  refine ⟨fun ⟨a, haq, heq⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_cases har : a < r
    · exact .inl ⟨a, har, by rwa [Nat.min_eq_left har.le] at heq⟩
    · exact .inr ⟨a, ⟨le_of_not_gt har, haq⟩,
        by rwa [Nat.min_eq_right (le_of_not_gt har)] at heq⟩
  · rcases h with ⟨a, har, rfl⟩ | ⟨a, ⟨hra, haq⟩, rfl⟩
    · exact ⟨a, har.trans_le hrq, congr_arg (encodedPPos a) (Nat.min_eq_left har.le)⟩
    · exact ⟨a, haq, congr_arg (encodedPPos a) (Nat.min_eq_right hra)⟩

/-- Set `C(q, r) = {encodedPPos q b : 0 ≤ b < r}` of values blocked by moves reducing the third
row when computing `encodedPPos q r`. -/
noncomputable def colBlocked (q r : ℕ) : Finset ℕ :=
  (Finset.range r).image fun b ↦ encodedPPos q b

/-- Definitional unfolding of `colBlocked`. -/
lemma colBlocked_def (q r : ℕ) :
    colBlocked q r = (Finset.range r).image fun b ↦ encodedPPos q b := rfl

/-- Membership characterization for `colBlocked q r`. -/
@[simp, grind =] theorem mem_colBlocked {q r k : ℕ} :
    k ∈ colBlocked q r ↔ ∃ b < r, encodedPPos q b = k := by
  rw [colBlocked_def, Finset.mem_image]
  simp only [Finset.mem_range]

/-- `colBlocked q 0` is empty. -/
@[simp, grind =] theorem colBlocked_zero_right (q : ℕ) : colBlocked q 0 = ∅ := by
  rw [colBlocked_def, Finset.range_zero, Finset.image_empty]

/-- Combined set `B(q, r) = rowBlocked q r ∪ colBlocked q r` of values blocked by moves reducing
the second or third row when computing `encodedPPos q r`. -/
noncomputable def blocked (q r : ℕ) : Finset ℕ :=
  rowBlocked q r ∪ colBlocked q r

/-- Definitional unfolding of `blocked`. -/
lemma blocked_def (q r : ℕ) : blocked q r = rowBlocked q r ∪ colBlocked q r := rfl

/-- Membership characterization for `blocked q r`. -/
@[simp, grind =] theorem mem_blocked {q r k : ℕ} :
    k ∈ blocked q r ↔ k ∈ rowBlocked q r ∨ k ∈ colBlocked q r := by
  rw [blocked_def, Finset.mem_union]

/-- `rowBlocked q r` is contained in `blocked q r`. -/
theorem rowBlocked_subset_blocked (q r : ℕ) : rowBlocked q r ⊆ blocked q r := by
  rw [blocked_def]; exact Finset.subset_union_left

/-- `colBlocked q r` is contained in `blocked q r`. -/
theorem colBlocked_subset_blocked (q r : ℕ) : colBlocked q r ⊆ blocked q r := by
  rw [blocked_def]; exact Finset.subset_union_right

/-- Positive minimum excluded value `\mathrm{mex}(A) = \min \{k > 0 : k \notin A\}` of a finite set
`A : Finset ℕ`, defined as `(insert 0 A).mex`. -/
def posMex (A : Finset ℕ) : ℕ :=
  (insert 0 A).mex

/-- Definitional unfolding of `posMex`. -/
lemma posMex_def (A : Finset ℕ) : posMex A = (insert 0 A).mex := rfl

/-- Set-infimum characterization `posMex A = sInf {k : ℕ | 0 < k ∧ k ∉ (A : Set ℕ)}`. -/
theorem posMex_eq_sInf (A : Finset ℕ) :
    posMex A = sInf {k : ℕ | 0 < k ∧ k ∉ (A : Set ℕ)} := by
  rw [posMex_def, Finset.mex_def]
  congr 1
  ext k
  simp [Nat.pos_iff_ne_zero]

/-- `posMex A` is always positive. -/
theorem posMex_pos (A : Finset ℕ) : 0 < posMex A := by
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  have hnot : (insert 0 A).mex ∉ insert 0 A := (insert 0 A).mex_notMem
  rw [← posMex_def, h0] at hnot
  exact hnot (Finset.mem_insert_self 0 A)

/-- `posMex A` never belongs to `A`. -/
theorem posMex_notMem (A : Finset ℕ) : posMex A ∉ A := by
  rw [posMex_def]
  exact fun h ↦ (insert 0 A).mex_notMem (Finset.mem_insert_of_mem h)

/-- Every positive integer `k ∉ A` is an upper bound for `posMex A`. -/
theorem posMex_le_of_notMem {A : Finset ℕ} {k : ℕ} (hk0 : 0 < k) (hk : k ∉ A) :
    posMex A ≤ k := by
  rw [posMex_def]
  exact Finset.mex_le_of_notMem fun hmem ↦ by
    rcases Finset.mem_insert.mp hmem with rfl | hA
    · exact Nat.lt_irrefl 0 hk0
    · exact hk hA

/-- Every positive integer `k < posMex A` belongs to `A`. -/
theorem mem_of_lt_posMex {A : Finset ℕ} {k : ℕ} (hk0 : 0 < k) (hk : k < posMex A) : k ∈ A := by
  rw [posMex_def] at hk
  rcases Finset.mem_insert.mp (Finset.of_lt_mex hk) with rfl | hA
  · exact absurd hk0 (Nat.lt_irrefl 0)
  · exact hA

/-- Uniqueness characterization of `posMex`: `posMex A = m` if and only if `0 < m`, `m ∉ A`, and
every positive `k < m` belongs to `A`. -/
@[simp] theorem posMex_eq_iff {A : Finset ℕ} {m : ℕ} :
    posMex A = m ↔ 0 < m ∧ m ∉ A ∧ ∀ k, 0 < k → k < m → k ∈ A := by
  rw [posMex_def, Finset.mex_eq_iff, Finset.mem_insert]
  refine ⟨fun ⟨hnot, hall⟩ ↦ ⟨Nat.pos_of_ne_zero fun h0 ↦ hnot (.inl h0),
      fun hA ↦ hnot (.inr hA), fun k hk0 hkm ↦ ?_⟩,
    fun ⟨hm0, hmA, hall⟩ ↦ ⟨fun h ↦ h.elim (fun h0 ↦ hm0.ne' h0) hmA, fun b hbm ↦ ?_⟩⟩
  · rcases Finset.mem_insert.mp (hall k hkm) with rfl | hA
    · exact absurd hk0 (Nat.lt_irrefl 0)
    · exact hA
  · by_cases hb0 : b = 0
    · exact hb0 ▸ Finset.mem_insert_self 0 A
    · exact Finset.mem_insert_of_mem (hall b (Nat.pos_of_ne_zero hb0) hbm)

/-- A pair `(q, r)` is a mex cell when the constant-propagation condition
`r < q ∧ encodedPPos (q - 1) r < q` does not hold. -/
def IsMexCell (q r : ℕ) : Prop :=
  ¬ (r < q ∧ encodedPPos (q - 1) r < q)

/-- Definitional unfolding of `IsMexCell`. -/
lemma isMexCell_def (q r : ℕ) : IsMexCell q r = ¬ (r < q ∧ encodedPPos (q - 1) r < q) := rfl

/-- Characterization of `IsMexCell q r`. -/
@[simp, grind =] theorem isMexCell_iff {q r : ℕ} :
    IsMexCell q r ↔ ¬ (r < q ∧ encodedPPos (q - 1) r < q) := .rfl

private lemma le_encodedPPos_of_isMexCell {q r : ℕ} (hrq : r ≤ q) (hmex : IsMexCell q r) :
    q ≤ encodedPPos q r := by
  by_contra hnot
  have hlt : encodedPPos q r < q := lt_of_not_ge hnot
  let p := encodedPPos q r
  have hrp : r < p := lt_encodedPPos q r
  have hP : IsPPos ⟨p, p, r, le_rfl, hrp.le⟩ := isPPos_of_encodedPPos_lt hrq hlt
  have hrq1 : r ≤ q - 1 := by omega
  have hp_prev : encodedPPos (q - 1) r = p := by
    by_cases hp1 : p < q - 1
    · exact encodedPPos_eq_of_isPPos_diag hrp hp1 hP
    · have hp_eq : q - 1 = p := by change q - 1 = encodedPPos q r; omega
      have hpos_eq : (⟨p, p, r, le_rfl, hrp.le⟩ : ChompPos) = ⟨p, q - 1, r, hp_eq.le, hrq1⟩ :=
        ChompPos.ext rfl hp_eq.symm rfl
      exact encodedPPos_eq_of_isPPos hp_eq.le hrq1 (hpos_eq ▸ hP)
  exact hmex ⟨hrp.trans hlt, hp_prev ▸ hlt⟩

/-- **Blocked-Value Recurrence for `encodedPPos`.** For all `r ≤ q`, `encodedPPos q r` equals
`encodedPPos (q - 1) r` when `r < q` and `encodedPPos (q - 1) r < q`, and `posMex (blocked q r)`
otherwise. -/
theorem encodedPPos_recurrence {q r : ℕ} (hrq : r ≤ q) :
    encodedPPos q r =
      if r < q ∧ encodedPPos (q - 1) r < q then encodedPPos (q - 1) r
      else posMex (blocked q r) := by
  split_ifs with hconst
  · obtain ⟨hrq', hlt⟩ := hconst
    let p := encodedPPos (q - 1) r
    have hrp : r < p := lt_encodedPPos (q - 1) r
    have hrq1 : r ≤ q - 1 := by omega
    have hPdiag : IsPPos ⟨p, p, r, le_rfl, hrp.le⟩ := by
      by_cases hp1 : p < q - 1
      · exact isPPos_of_encodedPPos_lt hrq1 hp1
      · have hp_eq : q - 1 = p := by change q - 1 = encodedPPos (q - 1) r; omega
        have hpos_eq : (⟨p, q - 1, r, hp_eq.le, hrq1⟩ : ChompPos) =
            ⟨p, p, r, le_rfl, hrp.le⟩ :=
          ChompPos.ext rfl hp_eq rfl
        exact hpos_eq ▸ isPPos_of_le_encodedPPos hrq1 hp_eq.le
    exact encodedPPos_eq_of_isPPos_diag hrp hlt hPdiag
  · have hmex : IsMexCell q r := hconst
    let p := encodedPPos q r
    have hqp : q ≤ p := le_encodedPPos_of_isMexCell hrq hmex
    have hP : IsPPos ⟨p, q, r, hqp, hrq⟩ := isPPos_of_le_encodedPPos hrq hqp
    symm
    refine posMex_eq_iff.mpr ⟨encodedPPos_pos q r, ?_, fun k hk0 hkp ↦ ?_⟩
    · rintro hmem
      rcases mem_blocked.mp hmem with hrow | hcol
      · obtain ⟨a, haq, ha_eq⟩ := mem_rowBlocked.mp hrow
        have hap : a ≤ p := haq.le.trans hqp
        have hPa : IsPPos ⟨p, a, min a r, hap, Nat.min_le_left a r⟩ :=
          (isPPos_iff_encodedPPos_eq hap (Nat.min_le_left a r)).mpr ha_eq
        exact not_isPPos_of_chompMove hP (chompMove_reduceRow2 haq) hPa
      · obtain ⟨b, hbr, hb_eq⟩ := mem_colBlocked.mp hcol
        have hbq : b ≤ q := hbr.le.trans hrq
        have hPb : IsPPos ⟨p, q, b, hqp, hbq⟩ :=
          (isPPos_iff_encodedPPos_eq hqp hbq).mpr hb_eq
        exact not_isPPos_of_chompMove hP (chompMove_reduceRow3 hbr) hPb
    · let u : ChompPos := ⟨p, q, r, hqp, hrq⟩
      let w : ChompPos := u.reduceRow1 k
      have hNw : IsNPos w := isNPos_of_chompMove hP (chompMove_reduceRow1 hkp)
      obtain ⟨v, hwv, hPv⟩ := (isNPos_iff_of_pos (u := w) hk0).mp hNw
      rcases chompMove_iff.mp hwv with ⟨m, hmk, rfl⟩ | ⟨a, haw, rfl⟩ | ⟨b, hbw, rfl⟩
      · change m < k at hmk
        have hw_eq : w.reduceRow1 m = u.reduceRow1 m := reduceRow1_reduceRow1 u hmk.le
        rw [hw_eq] at hPv
        exact (not_isPPos_of_chompMove hP (chompMove_reduceRow1 (hmk.trans hkp)) hPv).elim
      · have ha_eq : encodedPPos a (min a (min k r)) = k := hPv.encodedPPos_eq
        change a < min k q at haw
        have hmin_eq : min a (min k r) = min a r := by omega
        rw [hmin_eq] at ha_eq
        exact mem_blocked.mpr (.inl (mem_rowBlocked.mpr ⟨a, by omega, ha_eq⟩))
      · change b < min k r at hbw
        have hbk : b < k := by omega
        have hbr : b < r := by omega
        have hb_eq : encodedPPos q b = k := by
          by_cases hkq : k < q
          · have hv_eq : w.reduceRow3 b (hbw.le.trans w.r_le_q) =
              ⟨k, k, b, le_rfl, hbk.le⟩ :=
              ChompPos.ext rfl (Nat.min_eq_left hkq.le) rfl
            exact encodedPPos_eq_of_isPPos_diag hbk hkq (hv_eq ▸ hPv)
          · have hqk : q ≤ k := le_of_not_gt hkq
            have hv_eq : w.reduceRow3 b (hbw.le.trans w.r_le_q) =
              ⟨k, q, b, hqk, (hbr.trans_le hrq).le⟩ :=
              ChompPos.ext rfl (Nat.min_eq_right hqk) rfl
            exact (isPPos_iff_encodedPPos_eq hqk (hbr.trans_le hrq).le).mp (hv_eq ▸ hPv)
        exact mem_blocked.mpr (.inr (mem_colBlocked.mpr ⟨b, hbr, hb_eq⟩))

/-- Constant-propagation branch of the recurrence: when `r < q` and `encodedPPos (q - 1) r < q`,
`encodedPPos q r = encodedPPos (q - 1) r`. -/
theorem encodedPPos_eq_prev {q r : ℕ} (hrq : r < q) (hlt : encodedPPos (q - 1) r < q) :
    encodedPPos q r = encodedPPos (q - 1) r := by
  rw [encodedPPos_recurrence hrq.le, ite_eq_left ⟨hrq, hlt⟩]

/-- Mex-cell branch of the recurrence: when `r ≤ q` and `IsMexCell q r`,
`encodedPPos q r = posMex (blocked q r)`. -/
theorem IsMexCell.encodedPPos_eq_posMex {q r : ℕ} (hrq : r ≤ q) (hmex : IsMexCell q r) :
    encodedPPos q r = posMex (blocked q r) := by
  rw [encodedPPos_recurrence hrq, ite_eq_right hmex]

/-! ### 3. Mex-Cell Saturation and Non-Attacking Properties -/

/-- Whenever `r ≤ q` and `q < encodedPPos q r`, `(q, r)` is a mex cell. -/
theorem isMexCell_of_lt_encodedPPos {q r : ℕ} (hrq : r ≤ q) (hq : q < encodedPPos q r) :
    IsMexCell q r := by
  intro hconst
  rw [encodedPPos_recurrence hrq, ite_eq_left hconst] at hq
  exact hq.not_gt hconst.2

/-- Whenever `r ≤ q` and `q < encodedPPos q r`, every integer in `{1, …, q}` belongs to
`blocked q r`. -/
theorem Icc_subset_blocked_of_lt_encodedPPos {q r : ℕ} (hrq : r ≤ q) (hq : q < encodedPPos q r) :
    Finset.Icc 1 q ⊆ blocked q r := by
  have hmex : IsMexCell q r := isMexCell_of_lt_encodedPPos hrq hq
  have heq : encodedPPos q r = posMex (blocked q r) := hmex.encodedPPos_eq_posMex hrq
  intro k hk
  rw [Finset.mem_Icc] at hk
  exact mem_of_lt_posMex (by omega) (by omega)

/-- Combined mex-cell and initial-interval blocking property when `r ≤ q` and
`q < encodedPPos q r`. -/
theorem isMexCell_and_Icc_subset_blocked {q r : ℕ} (hrq : r ≤ q) (hq : q < encodedPPos q r) :
    IsMexCell q r ∧ Finset.Icc 1 q ⊆ blocked q r :=
  ⟨isMexCell_of_lt_encodedPPos hrq hq, Icc_subset_blocked_of_lt_encodedPPos hrq hq⟩

/-- For fixed `q`, `encodedPPos q` is injective on `{0, 1, …, q}`. -/
theorem encodedPPos_inj_of_le {q b₁ b₂ : ℕ} (hb₁ : b₁ ≤ q) (hb₂ : b₂ ≤ q)
    (h : encodedPPos q b₁ = encodedPPos q b₂) : b₁ = b₂ := by
  by_contra hne
  have aux : ∀ {x y : ℕ}, x < y → y ≤ q → encodedPPos q x = encodedPPos q y → False := by
    intro x y hxy hyq heq
    have hxq : x ≤ q := hxy.le.trans hyq
    let p := encodedPPos q x
    have hyp : y < p := by change y < encodedPPos q x; rw [heq]; exact lt_encodedPPos q y
    have hxp : x < p := hxy.trans hyp
    by_cases hpq : p < q
    · have hPx : IsPPos ⟨p, p, x, le_rfl, hxp.le⟩ := isPPos_of_encodedPPos_lt hxq hpq
      have hPy' := isPPos_of_encodedPPos_lt hyq (by rwa [← heq])
      have hpos_eq :
          (⟨encodedPPos q y, encodedPPos q y, y, le_rfl, (lt_encodedPPos q y).le⟩ : ChompPos) =
            ⟨p, p, y, le_rfl, hyp.le⟩ :=
        ChompPos.ext heq.symm heq.symm rfl
      have hPy : IsPPos ⟨p, p, y, le_rfl, hyp.le⟩ := hpos_eq ▸ hPy'
      exact not_isPPos_of_chompMove hPy (chompMove_reduceRow3 hxy) hPx
    · have hqp : q ≤ p := le_of_not_gt hpq
      have hPx : IsPPos ⟨p, q, x, hqp, hxq⟩ := isPPos_of_le_encodedPPos hxq hqp
      have hqp_y : q ≤ encodedPPos q y := by rwa [← heq]
      have hPy' := isPPos_of_le_encodedPPos hyq hqp_y
      have hpos_eq :
          (⟨encodedPPos q y, q, y, hqp_y, hyq⟩ : ChompPos) = ⟨p, q, y, hqp, hyq⟩ :=
        ChompPos.ext heq.symm rfl rfl
      have hPy : IsPPos ⟨p, q, y, hqp, hyq⟩ := hpos_eq ▸ hPy'
      exact not_isPPos_of_chompMove hPy (chompMove_reduceRow3 hxy) hPx
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact aux hlt hb₂ h
  · exact aux hgt hb₁ h.symm

/-- `Set.InjOn` formulation of distinctness of `encodedPPos q 0, …, encodedPPos q q`. -/
theorem injOn_encodedPPos_Iic (q : ℕ) : Set.InjOn (encodedPPos q) (Set.Iic q) :=
  fun _ hb₁ _ hb₂ h ↦ encodedPPos_inj_of_le hb₁ hb₂ h

/-- If `s < t₁ < t₂ < p` and `encodedPPos t₁ s = p`, then `encodedPPos t₂ s ≠ p`. -/
theorem encodedPPos_ne_of_lt {s t₁ t₂ p : ℕ} (hst₁ : s < t₁) (ht₁t₂ : t₁ < t₂) (ht₂p : t₂ < p)
    (h₁ : encodedPPos t₁ s = p) : encodedPPos t₂ s ≠ p := by
  intro h₂
  have ht₁p : t₁ ≤ p := (ht₁t₂.trans ht₂p).le
  have hst₂ : s ≤ t₂ := (hst₁.trans ht₁t₂).le
  have hP₁ : IsPPos ⟨p, t₁, s, ht₁p, hst₁.le⟩ :=
    (isPPos_iff_encodedPPos_eq ht₁p hst₁.le).mpr h₁
  have hP₂ : IsPPos ⟨p, t₂, s, ht₂p.le, hst₂⟩ :=
    (isPPos_iff_encodedPPos_eq ht₂p.le hst₂).mpr h₂
  have hred : (ChompPos.mk p t₂ s ht₂p.le hst₂).reduceRow2 t₁ ht₁p =
      ⟨p, t₁, s, ht₁p, hst₁.le⟩ :=
    reduceRow2_eq_of_r_le _ ht₁p hst₁.le
  exact not_isPPos_of_chompMove hP₂ (chompMove_reduceRow2 ht₁t₂) (hred.symm ▸ hP₁)

/-- If `encodedPPos p r = p`, then `p ∉ rowBlocked q r` for every `q < p`. -/
theorem notMem_rowBlocked_of_encodedPPos_eq {p q r : ℕ} (hp : encodedPPos p r = p) (hqp : q < p) :
    p ∉ rowBlocked q r := by
  have hrp : r < p := lt_of_encodedPPos_eq hp
  have hPp : IsPPos ⟨p, p, r, le_rfl, hrp.le⟩ :=
    (isPPos_iff_encodedPPos_eq le_rfl hrp.le).mpr hp
  rintro hmem
  obtain ⟨a, haq, ha_eq⟩ := mem_rowBlocked.mp hmem
  have hap : a < p := haq.trans hqp
  have hPa : IsPPos ⟨p, a, min a r, hap.le, Nat.min_le_left a r⟩ :=
    (isPPos_iff_encodedPPos_eq hap.le (Nat.min_le_left a r)).mpr ha_eq
  exact not_isPPos_of_chompMove hPp (chompMove_reduceRow2 hap) hPa

/-! ### 4. Local Interval-Blocking and Rightmost-Hole Principles -/

/-- **Interval-Blocking Lemma (`Finset.Ioo` form).** If `0 ≤ r < q < p`, `p ∉ colBlocked q r`,
and `p ∈ colBlocked t r` for every `q < t < p`, then `{q + 1, …, p - 1}` is contained in
`colBlocked q r`. -/
theorem Ioo_subset_colBlocked {r q p : ℕ} (hrq : r < q) (hqp : q < p)
    (hnot : p ∉ colBlocked q r) (hall : ∀ t, q < t → t < p → p ∈ colBlocked t r) :
    Finset.Ioo q p ⊆ colBlocked q r := by
  classical
  let I : Finset ℕ := Finset.Ioo q p
  let s : ℕ → ℕ := fun t ↦
    if ht : q < t ∧ t < p then Classical.choose (mem_colBlocked.mp (hall t ht.1 ht.2)) else 0
  have hs_spec : ∀ {t : ℕ}, t ∈ I → s t < r ∧ encodedPPos t (s t) = p := by
    intro t ht
    have ht' : q < t ∧ t < p := Finset.mem_Ioo.mp ht
    have hch := Classical.choose_spec (mem_colBlocked.mp (hall t ht'.1 ht'.2))
    simpa only [s, dite_eq_left ht'] using hch
  have hs_inj : Set.InjOn s (I : Set ℕ) := by
    intro t₁ ht₁ t₂ ht₂ hs_eq
    have ht₁' : q < t₁ ∧ t₁ < p := Finset.mem_Ioo.mp ht₁
    have ht₂' : q < t₂ ∧ t₂ < p := Finset.mem_Ioo.mp ht₂
    obtain ⟨hs₁_lt, hf₁⟩ := hs_spec ht₁
    obtain ⟨hs₂_lt, hf₂⟩ := hs_spec ht₂
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact encodedPPos_ne_of_lt (hs₁_lt.trans (hrq.trans ht₁'.1)) hlt ht₂'.2 hf₁ (hs_eq ▸ hf₂)
    · exact encodedPPos_ne_of_lt (hs₂_lt.trans (hrq.trans ht₂'.1)) hgt ht₁'.2 hf₂
        (hs_eq.symm ▸ hf₁)
  let u : ℕ → ℕ := fun t ↦ encodedPPos q (s t)
  have hu_mem : ∀ {t : ℕ}, t ∈ I → u t ∈ I := by
    intro t ht
    have ht' : q < t ∧ t < p := Finset.mem_Ioo.mp ht
    obtain ⟨hs_lt, hf_t⟩ := hs_spec ht
    have hsq : s t < q := hs_lt.trans hrq
    have hst : s t < t := hsq.trans ht'.1
    let pos_t : ChompPos := ⟨p, t, s t, ht'.2.le, hst.le⟩
    have hPt : IsPPos pos_t := (isPPos_iff_encodedPPos_eq ht'.2.le hst.le).mpr hf_t
    let pos_q : ChompPos := ⟨p, q, s t, hqp.le, hsq.le⟩
    have hred_q : pos_t.reduceRow2 q hqp.le = pos_q :=
      reduceRow2_eq_of_r_le pos_t hqp.le hsq.le
    have hNq : IsNPos pos_q :=
      hred_q ▸ isNPos_of_chompMove hPt (chompMove_reduceRow2_of_lt hqp.le ht'.1)
    obtain ⟨v, hqv, hPv⟩ := (isNPos_iff_of_pos (u := pos_q) (Nat.zero_lt_of_lt hqp)).mp hNq
    rcases chompMove_iff.mp hqv with ⟨m, hmp, rfl⟩ | ⟨a, haq, rfl⟩ | ⟨b, hbs, rfl⟩
    · by_cases hmq : m ≤ q
      · have heq_m : pos_q.reduceRow1 m = pos_t.reduceRow1 m := by
          rw [← hred_q]
          exact reduceRow1_reduceRow2_of_le pos_t ht'.1.le hmq
        exact (not_isPPos_of_chompMove hPt (chompMove_reduceRow1 hmp) (heq_m ▸ hPv)).elim
      · have hqm : q < m := lt_of_not_ge hmq
        rw [reduceRow1_eq_of_q_le (u := pos_q) hqm.le] at hPv
        have hu_eq : u t = m := (isPPos_iff_encodedPPos_eq hqm.le hsq.le).mp hPv
        exact Finset.mem_Ioo.mpr ⟨hu_eq ▸ hqm, hu_eq ▸ hmp⟩
    · change a < q at haq
      have heq_a : pos_q.reduceRow2 a (haq.le.trans pos_q.q_le_p) =
          pos_t.reduceRow2 a (haq.le.trans hqp.le) :=
        ChompPos.ext rfl rfl rfl
      exact (not_isPPos_of_chompMove hPt
        (chompMove_reduceRow2_of_lt (haq.le.trans hqp.le) (haq.trans ht'.1))
        (heq_a ▸ hPv)).elim
    · have hb_eq : encodedPPos q b = p := hPv.encodedPPos_eq
      exact (hnot (mem_colBlocked.mpr ⟨b, hbs.trans hs_lt, hb_eq⟩)).elim
  have hu_inj : Set.InjOn u (I : Set ℕ) := by
    intro t₁ ht₁ t₂ ht₂ hu_eq
    have hs₁_le : s t₁ ≤ q := ((hs_spec ht₁).1.trans hrq).le
    have hs₂_le : s t₂ ≤ q := ((hs_spec ht₂).1.trans hrq).le
    exact hs_inj ht₁ ht₂ (encodedPPos_inj_of_le hs₁_le hs₂_le hu_eq)
  have himg_sub : I.image u ⊆ I := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    exact hu_mem ht
  have himg_eq : I.image u = I :=
    Finset.eq_of_subset_of_card_le himg_sub (by rw [Finset.card_image_of_injOn hu_inj])
  intro x hx
  change x ∈ I at hx
  rw [← himg_eq] at hx
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
  exact mem_colBlocked.mpr ⟨s t, (hs_spec ht).1, rfl⟩

/-- **Interval-Blocking Lemma (`Finset.Icc` form).** If `0 ≤ r < q < p`, `p ∉ colBlocked q r`,
and `p ∈ colBlocked t r` for every `q < t < p`, then `Finset.Icc (q + 1) (p - 1) ⊆ colBlocked q r`.
-/
theorem Icc_subset_colBlocked {r q p : ℕ} (hrq : r < q) (hqp : q < p)
    (hnot : p ∉ colBlocked q r) (hall : ∀ t, q < t → t < p → p ∈ colBlocked t r) :
    Finset.Icc (q + 1) (p - 1) ⊆ colBlocked q r := by
  intro x hx
  apply Ioo_subset_colBlocked hrq hqp hnot hall
  rw [Finset.mem_Icc] at hx
  rw [Finset.mem_Ioo]
  omega

/-- **Rightmost-Hole Lemma.** Let `0 ≤ r < q < p`. If `p ∉ colBlocked q r`, `p ∈ colBlocked t r`
for every `q < t < p`, and `q < encodedPPos q r`, then `p ≤ encodedPPos q r`. -/
theorem le_encodedPPos_of_rightmost_hole {r q p : ℕ} (hrq : r < q) (hqp : q < p)
    (hnot : p ∉ colBlocked q r) (hall : ∀ t, q < t → t < p → p ∈ colBlocked t r)
    (hlarge : q < encodedPPos q r) : p ≤ encodedPPos q r := by
  have hmex : IsMexCell q r := isMexCell_of_lt_encodedPPos hrq.le hlarge
  have heq : encodedPPos q r = posMex (blocked q r) := hmex.encodedPPos_eq_posMex hrq.le
  have hIcc : Finset.Icc 1 q ⊆ blocked q r := Icc_subset_blocked_of_lt_encodedPPos hrq.le hlarge
  have hIoo : Finset.Ioo q p ⊆ colBlocked q r := Ioo_subset_colBlocked hrq hqp hnot hall
  by_contra hnot_le
  have hlt : encodedPPos q r < p := lt_of_not_ge hnot_le
  have hpos : 0 < encodedPPos q r := encodedPPos_pos q r
  have hmem : encodedPPos q r ∈ blocked q r := by
    by_cases hle : encodedPPos q r ≤ q
    · exact hIcc (Finset.mem_Icc.mpr ⟨hpos, hle⟩)
    · exact colBlocked_subset_blocked q r
        (hIoo (Finset.mem_Ioo.mpr ⟨lt_of_not_ge hle, hlt⟩))
  exact posMex_notMem (blocked q r) (heq ▸ hmem)

end Papers.arxiv_2605_23837
