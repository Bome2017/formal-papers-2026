module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shutao Tang and Zixuan Zhao,
   "A note on the rectangular Schoenberg-Whitney theorem for clamped B-splines",
   arXiv:2610.24425 (v1), https://arxiv.org/abs/2610.24425.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.Approximation.BSplineSupport
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The Published Rectangular Schoenberg–Whitney Argument Revisited

Complete formalization of Section 3 of Shutao Tang and Zixuan Zhao,
*"A note on the rectangular Schoenberg-Whitney theorem for clamped B-splines"*,
`arXiv:2610.24425v1`:

1. **Conditions and endpoint conventions**: full row rank $P$
   (`Papers.arxiv_2610_24425.HasFullRowRankCollocation`), literal all-index conditions $Q$
   (, `HasAllIndexSubseqSW`) and $R$ (,
   `HasAllIndexColumnSW`), their impossibility at $t_0 = 0$ on nonnegative knot vectors, and the
   clamped endpoint-adjusted conditions $Q_{\mathrm{cl}}$ (,
   `HasClampedSubseqSW`) and $R_{\mathrm{cl}}$ (, `HasClampedColumnSW`).
2. **Disputed recursive column construction**: strict shift set
   (, `strictShiftSet`), abstract refutation of the backward anchor
   inequality $u_{f(k-c)+j_{k-c}+p+1} \le u_{f(k-c)}$ (,
   `not_disputed_backward_anchor_inequality`), endpoint-aware positivity shift set and recurrence
   (, `posShiftSet`, `minPosShift`, `posAnchor`,
   `endpointRecurrenceG`), interior agreement with `strictShiftSet`, and the concrete reachable
   clamped counterexample (, Table ).
3. **Endpoints and full-multiplicity interior knots**: the linear
   Bézier endpoint obstruction, the discontinuous single-break interior example without endpoint
   sites refuting $Q \iff R$ with empty middle shift set while
   $P$ and $Q$ hold, and the two-breaks discontinuous example
   refuting necessity of $Q_{\mathrm{cl}}$ under interior multiplicity $p + 1$.
4. **Set membership without occurrence multiplicity**: the degree-`2`
   counterexample showing that $\bar u_k \in \mathbf{U}$ without occurrence multiplicity fails
   sufficiency for full row rank.

## Main declarations

* `Papers.arxiv_2610_24425.HasFullRowRankCollocation`,
  `Papers.arxiv_2610_24425.HasAllIndexSubseqSW`,
  `Papers.arxiv_2610_24425.HasAllIndexColumnSW`,
  `Papers.arxiv_2610_24425.not_hasAllIndexSubseqSW_of_nonneg_zero`,
  `Papers.arxiv_2610_24425.not_hasAllIndexColumnSW_of_nonneg_zero`,
  `Papers.arxiv_2610_24425.HasClampedSubseqSW`,
  `Papers.arxiv_2610_24425.HasClampedColumnSW`
* `Papers.arxiv_2610_24425.strictShiftSet`,
  `Papers.arxiv_2610_24425.disputed_backward_anchor_lt`,
  `Papers.arxiv_2610_24425.not_disputed_backward_anchor_inequality`,
  `Papers.arxiv_2610_24425.posShiftSet`,
  `Papers.arxiv_2610_24425.mem_posShiftSet_iff_mem_strictShiftSet_of_interior`,
  `Papers.arxiv_2610_24425.minPosShift`, `Papers.arxiv_2610_24425.posAnchor`,
  `Papers.arxiv_2610_24425.endpointRecurrenceG`
* `Papers.arxiv_2610_24425.reachableKnots`, `Papers.arxiv_2610_24425.reachableSites`,
  `Papers.arxiv_2610_24425.reachableSubseqIdx`,
  `Papers.arxiv_2610_24425.reachableReducedKnots`,
  `Papers.arxiv_2610_24425.minPosShift_reachable_eq`,
  `Papers.arxiv_2610_24425.posAnchor_reachable_eq`,
  `Papers.arxiv_2610_24425.endpointRecurrenceG_reachable_eq`,
  `Papers.arxiv_2610_24425.reachable_backward_anchor_refutation`,
  `Papers.arxiv_2610_24425.hasClampedColumnSW_reachable`,
  `Papers.arxiv_2610_24425.det_submatrix_reachableCollocationMatrix`,
  `Papers.arxiv_2610_24425.det_finCollocationMatrix_reachableReduced`,
  `Papers.arxiv_2610_24425.hasFullRowRankCollocation_reachable`,
  `Papers.arxiv_2610_24425.isUnit_finCollocationMatrix_reachableReduced`
* `Papers.arxiv_2610_24425.bezierLinearKnots`, `Papers.arxiv_2610_24425.endpointTwoSites`,
  `Papers.arxiv_2610_24425.finCollocationMatrix_bezierLinearKnots`,
  `Papers.arxiv_2610_24425.singleBreakKnots`, `Papers.arxiv_2610_24425.interiorThreeSites`,
  `Papers.arxiv_2610_24425.strictShiftSet_singleBreak_one_eq_empty`,
  `Papers.arxiv_2610_24425.not_hasAllIndexSubseqSW_iff_hasAllIndexColumnSW_singleBreak`,
  `Papers.arxiv_2610_24425.twoBreaksKnots`, `Papers.arxiv_2610_24425.twoBreaksSites`,
  `Papers.arxiv_2610_24425.twoBreaksReducedKnots`,
  `Papers.arxiv_2610_24425.mulVec_finCollocationMatrix_twoBreaks`,
  `Papers.arxiv_2610_24425.not_hasClampedSubseqSW_twoBreaks`,
  `Papers.arxiv_2610_24425.det_finCollocationMatrix_twoBreaksReduced`
* `Papers.arxiv_2610_24425.membershipKnots`, `Papers.arxiv_2610_24425.membershipSites`,
  `Papers.arxiv_2610_24425.membershipRepeatedKnots`,
  `Papers.arxiv_2610_24425.col_one_finCollocationMatrix_membership_eq_zero`,
  `Papers.arxiv_2610_24425.det_finCollocationMatrix_membership_eq_zero`,
  `Papers.arxiv_2610_24425.not_hasFullRowRankCollocation_membership`,
  `Papers.arxiv_2610_24425.not_isOccurrenceSubseq_membershipRepeatedKnots`,
  `Papers.arxiv_2610_24425.membership_without_multiplicity_counterexample`

## Source correspondence

`main.tex` (`arXiv:2610.24425v1`, Section 3 ):
* Subsection 3.1: `HasFullRowRankCollocation`,
  `HasAllIndexSubseqSW`, `HasAllIndexColumnSW`, `not_hasAllIndexSubseqSW_of_nonneg_zero`,
  `not_hasAllIndexColumnSW_of_nonneg_zero`, `HasClampedSubseqSW`,
  `hasClampedSubseqSW_iff_exists_clampedSubseq`, `HasClampedColumnSW`.
* Subsection 3.2: `strictShiftSet`,
  `disputed_backward_anchor_lt`, `not_disputed_backward_anchor_inequality`,
  `posShiftSet`, `mem_posShiftSet_iff_mem_strictShiftSet_of_interior`,
  `posShiftSet_eq_strictShiftSet_of_interior`, `minPosShift`, `posAnchor`,
  `endpointRecurrenceG`, `reachableKnots`, `reachableSites`, `reachableSubseqIdx`,
  `reachableReducedKnots`, `hasClampedSubseqSW_reachable`, `posShiftSet_reachable_zero`,
  `posShiftSet_reachable_one`, `posShiftSet_reachable_two`, `posShiftSet_reachable_three`,
  `posShiftSet_reachable_four`, `minPosShift_reachable_eq`, `posAnchor_reachable_eq`,
  `endpointRecurrenceG_reachable_eq`, `reachable_backward_anchor_refutation`,
  `hasClampedColumnSW_reachable`, `finCollocationMatrix_reachable_eq`,
  `finCollocationMatrix_reachableReduced_eq`, `det_submatrix_reachableCollocationMatrix`,
  `det_finCollocationMatrix_reachableReduced`, `hasFullRowRankCollocation_reachable`,
  `isUnit_finCollocationMatrix_reachableReduced`.
* Subsection 3.3: `bezierLinearKnots`, `endpointTwoSites`,
  `finCollocationMatrix_bezierLinearKnots`, `hasFullRowRankCollocation_bezierLinearKnots`,
  `not_hasAllIndexSubseqSW_bezierLinearKnots`, `not_hasAllIndexColumnSW_bezierLinearKnots`,
  `singleBreakKnots`, `interiorThreeSites`, `singleBreakSubseqIdx`, `singleBreakReducedKnots`,
  `hasAllIndexSubseqSW_singleBreak`, `strictShiftSet_singleBreak_one_eq_empty`,
  `not_hasAllIndexColumnSW_singleBreak`,
  `not_hasAllIndexSubseqSW_iff_hasAllIndexColumnSW_singleBreak`,
  `finCollocationMatrix_singleBreak_eq`, `det_submatrix_singleBreakCollocationMatrix`,
  `hasFullRowRankCollocation_singleBreak`, `twoBreaksKnots`, `twoBreaksSites`,
  `twoBreaksReducedKnots`, `finCollocationMatrix_twoBreaks_eq`,
  `mulVec_finCollocationMatrix_twoBreaks`, `det_submatrix_twoBreaksCollocationMatrix`,
  `hasFullRowRankCollocation_twoBreaks`, `not_hasClampedSubseqSW_twoBreaks`,
  `isClampedSubseq_twoBreaksReducedKnots`, `det_finCollocationMatrix_twoBreaksReduced`,
  `not_twoBreaksReducedKnots_three_lt_sites_three`.
* Subsection 3.4: `membershipKnots`, `membershipSites`,
  `membershipRepeatedKnots`, `col_one_finCollocationMatrix_membership_eq_zero`,
  `det_finCollocationMatrix_membership_eq_zero`, `not_hasFullRowRankCollocation_membership`,
  `range_membershipRepeatedKnots_subset`, `membershipRepeatedKnots_interior_sw`,
  `finKnotMult_membershipRepeatedKnots_half`, `finKnotMult_membershipKnots_half`,
  `not_isOccurrenceSubseq_membershipRepeatedKnots`,
  `membership_without_multiplicity_counterexample`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_24425

open BSpline

/-! ### 1. Conditions and Endpoint Conventions (Section 3.1) -/

/-- Condition $P$: `BSpline.finCollocationMatrix u t` has full row rank `s + 1`. -/
def HasFullRowRankCollocation {p m s : ℕ} (u : Fin (m + p + 2) → ℝ) (t : Fin (s + 1) → ℝ) : Prop :=
  (finCollocationMatrix u t).rank = s + 1
theorem hasFullRowRankCollocation_def {p m s : ℕ} (u : Fin (m + p + 2) → ℝ)
    (t : Fin (s + 1) → ℝ) :
    HasFullRowRankCollocation u t = ((finCollocationMatrix u t).rank = s + 1) := rfl
@[simp, grind =] theorem hasFullRowRankCollocation_iff {p m s : ℕ} {u : Fin (m + p + 2) → ℝ}
    {t : Fin (s + 1) → ℝ} :
    HasFullRowRankCollocation u t ↔ (finCollocationMatrix u t).rank = s + 1 := Iff.rfl

/-- All-index selected-knot Schoenberg–Whitney condition $Q$: there exists a strictly increasing
`f : Fin (s + p + 2) → Fin (m + p + 2)` with `u (f i) < t i < u (f (i + p + 1))` for all `i`. -/
def HasAllIndexSubseqSW {p m s : ℕ} (u : Fin (m + p + 2) → ℝ) (t : Fin (s + 1) → ℝ) : Prop :=
  ∃ f : Fin (s + p + 2) → Fin (m + p + 2), StrictMono f ∧
    ∀ i : Fin (s + 1), u (f ⟨i.1, by omega⟩) < t i ∧ t i < u (f ⟨i.1 + p + 1, by omega⟩)
theorem hasAllIndexSubseqSW_def {p m s : ℕ} (u : Fin (m + p + 2) → ℝ) (t : Fin (s + 1) → ℝ) :
    HasAllIndexSubseqSW u t = (∃ f : Fin (s + p + 2) → Fin (m + p + 2), StrictMono f ∧
      ∀ i : Fin (s + 1), u (f ⟨i.1, by omega⟩) < t i ∧ t i < u (f ⟨i.1 + p + 1, by omega⟩)) := rfl
@[simp, grind =] theorem hasAllIndexSubseqSW_iff {p m s : ℕ} {u : Fin (m + p + 2) → ℝ}
    {t : Fin (s + 1) → ℝ} :
    HasAllIndexSubseqSW u t ↔ ∃ f : Fin (s + p + 2) → Fin (m + p + 2), StrictMono f ∧
      ∀ i : Fin (s + 1), u (f ⟨i.1, by omega⟩) < t i ∧ t i < u (f ⟨i.1 + p + 1, by omega⟩) :=
  Iff.rfl

/-- All-index column Schoenberg–Whitney condition $R$: there exists a strictly increasing column
map `g : Fin (s + 1) → Fin (m + 1)` with `u (g i) < t i < u (g i + p + 1)` for all `i`. -/
def HasAllIndexColumnSW {p m s : ℕ} (u : Fin (m + p + 2) → ℝ) (t : Fin (s + 1) → ℝ) : Prop :=
  ∃ g : Fin (s + 1) → Fin (m + 1), StrictMono g ∧
    ∀ i : Fin (s + 1), u ⟨(g i).1, by omega⟩ < t i ∧ t i < u ⟨(g i).1 + p + 1, by omega⟩
theorem hasAllIndexColumnSW_def {p m s : ℕ} (u : Fin (m + p + 2) → ℝ) (t : Fin (s + 1) → ℝ) :
    HasAllIndexColumnSW u t = (∃ g : Fin (s + 1) → Fin (m + 1), StrictMono g ∧
      ∀ i : Fin (s + 1), u ⟨(g i).1, by omega⟩ < t i ∧ t i < u ⟨(g i).1 + p + 1, by omega⟩) := rfl
@[simp, grind =] theorem hasAllIndexColumnSW_iff {p m s : ℕ} {u : Fin (m + p + 2) → ℝ}
    {t : Fin (s + 1) → ℝ} :
    HasAllIndexColumnSW u t ↔ ∃ g : Fin (s + 1) → Fin (m + 1), StrictMono g ∧
      ∀ i : Fin (s + 1), u ⟨(g i).1, by omega⟩ < t i ∧ t i < u ⟨(g i).1 + p + 1, by omega⟩ :=
  Iff.rfl

/-- Impossibility of $Q$ when all knots are nonnegative and `t 0 = 0`. -/
theorem not_hasAllIndexSubseqSW_of_nonneg_zero {p m s : ℕ} {u : Fin (m + p + 2) → ℝ}
    {t : Fin (s + 1) → ℝ} (hu : ∀ k, 0 ≤ u k) (ht0 : t 0 = 0) : ¬ HasAllIndexSubseqSW u t :=
  fun ⟨_, _, hsw⟩ ↦ absurd ((hsw 0).1.trans_eq ht0) (not_lt_of_ge (hu _))

/-- Impossibility of $R$ when all knots are nonnegative and `t 0 = 0`. -/
theorem not_hasAllIndexColumnSW_of_nonneg_zero {p m s : ℕ} {u : Fin (m + p + 2) → ℝ}
    {t : Fin (s + 1) → ℝ} (hu : ∀ k, 0 ≤ u k) (ht0 : t 0 = 0) : ¬ HasAllIndexColumnSW u t :=
  fun ⟨_, _, hsw⟩ ↦ absurd ((hsw 0).1.trans_eq ht0) (not_lt_of_ge (hu _))

/-- Clamped endpoint-adjusted selected-knot condition $Q_{\mathrm{cl}}$: there exists a strictly
increasing `f` with `u ∘ f` `(p + 1)`-clamped on `[0, 1]` and `u (f i) < t i < u (f (i + p + 1))`
for all interior indices `1 ≤ i < s`. -/
def HasClampedSubseqSW {p m s : ℕ} (u : Fin (m + p + 2) → ℝ) (t : Fin (s + 1) → ℝ) : Prop :=
  ∃ f : Fin (s + p + 2) → Fin (m + p + 2), StrictMono f ∧
    IsClampedFinKnot (p := p) (m := s) (u ∘ f) 0 1 ∧ ∀ i : Fin (s + 1), 1 ≤ i.1 → i.1 < s →
      u (f ⟨i.1, by omega⟩) < t i ∧ t i < u (f ⟨i.1 + p + 1, by omega⟩)
theorem hasClampedSubseqSW_def {p m s : ℕ} (u : Fin (m + p + 2) → ℝ) (t : Fin (s + 1) → ℝ) :
    HasClampedSubseqSW u t = (∃ f : Fin (s + p + 2) → Fin (m + p + 2), StrictMono f ∧
      IsClampedFinKnot (p := p) (m := s) (u ∘ f) 0 1 ∧ ∀ i : Fin (s + 1), 1 ≤ i.1 → i.1 < s →
        u (f ⟨i.1, by omega⟩) < t i ∧ t i < u (f ⟨i.1 + p + 1, by omega⟩)) := rfl
@[simp, grind =] theorem hasClampedSubseqSW_iff {p m s : ℕ} {u : Fin (m + p + 2) → ℝ}
    {t : Fin (s + 1) → ℝ} :
    HasClampedSubseqSW u t ↔ ∃ f : Fin (s + p + 2) → Fin (m + p + 2), StrictMono f ∧
      IsClampedFinKnot (p := p) (m := s) (u ∘ f) 0 1 ∧ ∀ i : Fin (s + 1), 1 ≤ i.1 → i.1 < s →
        u (f ⟨i.1, by omega⟩) < t i ∧ t i < u (f ⟨i.1 + p + 1, by omega⟩) := Iff.rfl

/-- Reformulation of `BSpline.HasClampedSubseqSW` via `BSpline.IsClampedSubseq v u 0 1`. -/
theorem hasClampedSubseqSW_iff_exists_clampedSubseq {p m s : ℕ} {u : Fin (m + p + 2) → ℝ}
    {t : Fin (s + 1) → ℝ} :
    HasClampedSubseqSW u t ↔
      ∃ v : Fin (s + p + 2) → ℝ, IsClampedSubseq (p := p) (s := s) (m := m) v u 0 1 ∧
        ∀ i : Fin (s + 1), 1 ≤ i.1 → i.1 < s →
          v ⟨i.1, by omega⟩ < t i ∧ t i < v ⟨i.1 + p + 1, by omega⟩ :=
  ⟨fun ⟨f, hf, hcl, hsw⟩ ↦ ⟨u ∘ f, ⟨hcl, ⟨f, hf, rfl⟩⟩, hsw⟩,
    fun ⟨_, ⟨hcl, f, hf, hvf⟩, hsw⟩ ↦
      ⟨f, hf, hvf ▸ hcl, fun i hi1 his ↦ by simpa [hvf] using hsw i hi1 his⟩⟩

/-- Clamped endpoint-adjusted column condition $R_{\mathrm{cl}}$: there exists a strictly
increasing `g : Fin (s + 1) → Fin (m + 1)` with `g 0 = 0`, `g (Fin.last s) = Fin.last m`, and
`u (g i) < t i < u (g i + p + 1)` for `1 ≤ i < s`. -/
def HasClampedColumnSW {p m s : ℕ} (u : Fin (m + p + 2) → ℝ) (t : Fin (s + 1) → ℝ) : Prop :=
  ∃ g : Fin (s + 1) → Fin (m + 1), StrictMono g ∧ g 0 = 0 ∧ g (Fin.last s) = Fin.last m ∧
    ∀ i : Fin (s + 1), 1 ≤ i.1 → i.1 < s →
      u ⟨(g i).1, by omega⟩ < t i ∧ t i < u ⟨(g i).1 + p + 1, by omega⟩
theorem hasClampedColumnSW_def {p m s : ℕ} (u : Fin (m + p + 2) → ℝ) (t : Fin (s + 1) → ℝ) :
    HasClampedColumnSW u t = (∃ g : Fin (s + 1) → Fin (m + 1), StrictMono g ∧ g 0 = 0 ∧
      g (Fin.last s) = Fin.last m ∧ ∀ i : Fin (s + 1), 1 ≤ i.1 → i.1 < s →
        u ⟨(g i).1, by omega⟩ < t i ∧ t i < u ⟨(g i).1 + p + 1, by omega⟩) := rfl
@[simp, grind =] theorem hasClampedColumnSW_iff {p m s : ℕ} {u : Fin (m + p + 2) → ℝ}
    {t : Fin (s + 1) → ℝ} :
    HasClampedColumnSW u t ↔ ∃ g : Fin (s + 1) → Fin (m + 1), StrictMono g ∧ g 0 = 0 ∧
      g (Fin.last s) = Fin.last m ∧ ∀ i : Fin (s + 1), 1 ≤ i.1 → i.1 < s →
        u ⟨(g i).1, by omega⟩ < t i ∧ t i < u ⟨(g i).1 + p + 1, by omega⟩ := Iff.rfl

/-! ### 2. The Disputed Construction and Reachable Counterexample (Section 3.2) -/

/-- Set of nonnegative shifts `h` with `(f i).1 + h ≤ m` satisfying the strict open-support
inequalities `u ((f i).1 + h) < t i < u ((f i).1 + h + p + 1)`. -/
noncomputable def strictShiftSet {p m s : ℕ} (u : Fin (m + p + 2) → ℝ) (t : Fin (s + 1) → ℝ)
    (f : Fin (s + p + 2) → Fin (m + p + 2)) (i : Fin (s + 1)) : Finset ℕ :=
  (Finset.range (m + 1)).filter fun h ↦ ∃ hle : (f ⟨i.1, by omega⟩).1 + h ≤ m,
    u ⟨(f ⟨i.1, by omega⟩).1 + h, by omega⟩ < t i ∧
      t i < u ⟨(f ⟨i.1, by omega⟩).1 + h + p + 1, by omega⟩
theorem strictShiftSet_def {p m s : ℕ} (u : Fin (m + p + 2) → ℝ) (t : Fin (s + 1) → ℝ)
    (f : Fin (s + p + 2) → Fin (m + p + 2)) (i : Fin (s + 1)) :
    strictShiftSet u t f i = (Finset.range (m + 1)).filter fun h ↦
      ∃ hle : (f ⟨i.1, by omega⟩).1 + h ≤ m, u ⟨(f ⟨i.1, by omega⟩).1 + h, by omega⟩ < t i ∧
        t i < u ⟨(f ⟨i.1, by omega⟩).1 + h + p + 1, by omega⟩ := rfl
@[simp, grind =] theorem mem_strictShiftSet_iff {p m s : ℕ} {u : Fin (m + p + 2) → ℝ}
    {t : Fin (s + 1) → ℝ} {f : Fin (s + p + 2) → Fin (m + p + 2)} {i : Fin (s + 1)} {h : ℕ} :
    h ∈ strictShiftSet u t f i ↔ ∃ hle : (f ⟨i.1, by omega⟩).1 + h ≤ m,
      u ⟨(f ⟨i.1, by omega⟩).1 + h, by omega⟩ < t i ∧
        t i < u ⟨(f ⟨i.1, by omega⟩).1 + h + p + 1, by omega⟩ := by
  rw [strictShiftSet_def, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun ⟨_, hsw⟩ ↦ hsw, fun ⟨hle, hsw⟩ ↦ ⟨by omega, hle, hsw⟩⟩

/-- Strict forward knot inequality forced at any backward anchor `g_kc = a_kc = f_kc + j_kc`
satisfying `u g_kc < t_kc < u (g_kc + p + 1)` on a monotone knot vector `u`. -/
theorem disputed_backward_anchor_lt {p m : ℕ} {u : Fin (m + p + 2) → ℝ} (hu : Monotone u)
    {f_kc j_kc a_kc g_kc : ℕ} {t_kc : ℝ} (ha : a_kc = f_kc + j_kc) (hg : g_kc = a_kc)
    (hgm : g_kc ≤ m) (hsw : u ⟨g_kc, by omega⟩ < t_kc ∧ t_kc < u ⟨g_kc + p + 1, by omega⟩) :
    u ⟨f_kc, by omega⟩ < u ⟨f_kc + j_kc + p + 1, by omega⟩ := by
  have hle : u ⟨f_kc, by omega⟩ ≤ u ⟨g_kc, by omega⟩ :=
    hu (Fin.le_def.mpr (by change f_kc ≤ g_kc; omega))
  have heq : (⟨g_kc + p + 1, by omega⟩ : Fin (m + p + 2)) =
      ⟨f_kc + j_kc + p + 1, by omega⟩ := Fin.ext (by dsimp; omega)
  exact (hle.trans_lt (hsw.1.trans hsw.2)).trans_eq (congrArg u heq)

/-- **Abstract refutation of the backward-anchor inequality**: on any monotone knot vector `u`,
whenever `a_kc = f_kc + j_kc`, `g_kc = a_kc ≤ m`, and `u g_kc < t_kc < u (g_kc + p + 1)`, the
inequality `u (f_kc + j_kc + p + 1) ≤ u f_kc` is impossible. -/
theorem not_disputed_backward_anchor_inequality {p m : ℕ} {u : Fin (m + p + 2) → ℝ}
    (hu : Monotone u) {f_kc j_kc a_kc g_kc : ℕ} {t_kc : ℝ} (ha : a_kc = f_kc + j_kc)
    (hg : g_kc = a_kc) (hgm : g_kc ≤ m)
    (hsw : u ⟨g_kc, by omega⟩ < t_kc ∧ t_kc < u ⟨g_kc + p + 1, by omega⟩) :
    ¬ u ⟨f_kc + j_kc + p + 1, by omega⟩ ≤ u ⟨f_kc, by omega⟩ :=
  not_le_of_gt (disputed_backward_anchor_lt hu ha hg hgm hsw)

/-- Endpoint-aware shift set $H_i = \{h \ge 0 : N_{f(i)+h,p}^{\mathbf U}(t_i) > 0\}$ over valid
basis indices `(f i).1 + h ≤ m`. -/
noncomputable def posShiftSet {p m s : ℕ} (u : Fin (m + p + 2) → ℝ) (t : Fin (s + 1) → ℝ)
    (f : Fin (s + p + 2) → Fin (m + p + 2)) (i : Fin (s + 1)) : Finset ℕ :=
  (Finset.range (m + 1)).filter fun h ↦ ∃ hle : (f ⟨i.1, by omega⟩).1 + h ≤ m,
    0 < finClampedBasis u ⟨(f ⟨i.1, by omega⟩).1 + h, Nat.lt_succ_of_le hle⟩ (t i)
theorem posShiftSet_def {p m s : ℕ} (u : Fin (m + p + 2) → ℝ) (t : Fin (s + 1) → ℝ)
    (f : Fin (s + p + 2) → Fin (m + p + 2)) (i : Fin (s + 1)) :
    posShiftSet u t f i = (Finset.range (m + 1)).filter fun h ↦
      ∃ hle : (f ⟨i.1, by omega⟩).1 + h ≤ m,
        0 < finClampedBasis u ⟨(f ⟨i.1, by omega⟩).1 + h, Nat.lt_succ_of_le hle⟩ (t i) := rfl
@[simp, grind =] theorem mem_posShiftSet_iff {p m s : ℕ} {u : Fin (m + p + 2) → ℝ}
    {t : Fin (s + 1) → ℝ} {f : Fin (s + p + 2) → Fin (m + p + 2)} {i : Fin (s + 1)} {h : ℕ} :
    h ∈ posShiftSet u t f i ↔ ∃ hle : (f ⟨i.1, by omega⟩).1 + h ≤ m,
      0 < finClampedBasis u ⟨(f ⟨i.1, by omega⟩).1 + h, Nat.lt_succ_of_le hle⟩ (t i) := by
  rw [posShiftSet_def, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun ⟨_, hpos⟩ ↦ hpos, fun ⟨hle, hpos⟩ ↦ ⟨by omega, hle, hpos⟩⟩

/-- In the continuous clamped class, membership in `posShiftSet` agrees with membership in
`strictShiftSet` at every interior site `t i ∈ Set.Ioo 0 1`. -/
theorem mem_posShiftSet_iff_mem_strictShiftSet_of_interior {p m s : ℕ}
    {u : Fin (m + p + 2) → ℝ} {t : Fin (s + 1) → ℝ} (hu : IsClampedFinKnot u 0 1) (hp : 1 ≤ p)
    (hmult : HasInteriorMultLe u 0 1 p) (f : Fin (s + p + 2) → Fin (m + p + 2))
    {i : Fin (s + 1)} (hti : t i ∈ Set.Ioo 0 1) (h : ℕ) :
    h ∈ posShiftSet u t f i ↔ h ∈ strictShiftSet u t f i := by
  rw [mem_posShiftSet_iff, mem_strictShiftSet_iff]
  exact exists_congr fun hle ↦ finClampedBasis_pos_iff_of_mem_Ioo hu hp hmult hti
    ⟨(f ⟨i.1, by omega⟩).1 + h, Nat.lt_succ_of_le hle⟩

/-- Equality `posShiftSet u t f i = strictShiftSet u t f i` at interior sites `t i ∈ Set.Ioo 0 1`
in the continuous clamped class. -/
theorem posShiftSet_eq_strictShiftSet_of_interior {p m s : ℕ} {u : Fin (m + p + 2) → ℝ}
    {t : Fin (s + 1) → ℝ} (hu : IsClampedFinKnot u 0 1) (hp : 1 ≤ p)
    (hmult : HasInteriorMultLe u 0 1 p) (f : Fin (s + p + 2) → Fin (m + p + 2))
    {i : Fin (s + 1)} (hti : t i ∈ Set.Ioo 0 1) :
    posShiftSet u t f i = strictShiftSet u t f i :=
  Finset.ext (mem_posShiftSet_iff_mem_strictShiftSet_of_interior hu hp hmult f hti)

/-- Minimal shift $j_i = \min H_i$ of `BSpline.posShiftSet u t f i` (`0` when empty). -/
noncomputable def minPosShift {p m s : ℕ} (u : Fin (m + p + 2) → ℝ) (t : Fin (s + 1) → ℝ)
    (f : Fin (s + p + 2) → Fin (m + p + 2)) (i : Fin (s + 1)) : ℕ :=
  if h : (posShiftSet u t f i).Nonempty then (posShiftSet u t f i).min' h else 0
theorem minPosShift_def {p m s : ℕ} (u : Fin (m + p + 2) → ℝ) (t : Fin (s + 1) → ℝ)
    (f : Fin (s + p + 2) → Fin (m + p + 2)) (i : Fin (s + 1)) :
    minPosShift u t f i =
      if h : (posShiftSet u t f i).Nonempty then (posShiftSet u t f i).min' h else 0 := rfl

/-- Shifted anchor index $a_i = f(i) + j_i$ from the endpoint-aware construction. -/
noncomputable def posAnchor {p m s : ℕ} (u : Fin (m + p + 2) → ℝ) (t : Fin (s + 1) → ℝ)
    (f : Fin (s + p + 2) → Fin (m + p + 2)) (i : Fin (s + 1)) : ℕ :=
  (f ⟨i.1, by omega⟩).1 + minPosShift u t f i
theorem posAnchor_def {p m s : ℕ} (u : Fin (m + p + 2) → ℝ) (t : Fin (s + 1) → ℝ)
    (f : Fin (s + p + 2) → Fin (m + p + 2)) (i : Fin (s + 1)) :
    posAnchor u t f i = (f ⟨i.1, by omega⟩).1 + minPosShift u t f i := rfl

/-- Endpoint-aware recursive column sequence `g 0 = a 0` and
`g (i + 1) = max (a (i + 1)) (g i + 1)`. -/
noncomputable def endpointRecurrenceG {p m s : ℕ} (u : Fin (m + p + 2) → ℝ)
    (t : Fin (s + 1) → ℝ) (f : Fin (s + p + 2) → Fin (m + p + 2)) : Fin (s + 1) → ℕ :=
  Fin.induction (posAnchor u t f 0) (fun i prev ↦ max (posAnchor u t f i.succ) (prev + 1))
theorem endpointRecurrenceG_def {p m s : ℕ} (u : Fin (m + p + 2) → ℝ)
    (t : Fin (s + 1) → ℝ) (f : Fin (s + p + 2) → Fin (m + p + 2)) :
    endpointRecurrenceG u t f = Fin.induction (posAnchor u t f 0)
      (fun i prev ↦ max (posAnchor u t f i.succ) (prev + 1)) := rfl
@[simp, grind =] theorem endpointRecurrenceG_zero {p m s : ℕ} (u : Fin (m + p + 2) → ℝ)
    (t : Fin (s + 1) → ℝ) (f : Fin (s + p + 2) → Fin (m + p + 2)) :
    endpointRecurrenceG u t f 0 = posAnchor u t f 0 := Fin.induction_zero _ _
@[simp, grind =] theorem endpointRecurrenceG_succ {p m s : ℕ} (u : Fin (m + p + 2) → ℝ)
    (t : Fin (s + 1) → ℝ) (f : Fin (s + p + 2) → Fin (m + p + 2)) (i : Fin s) :
    endpointRecurrenceG u t f i.succ =
      max (posAnchor u t f i.succ) (endpointRecurrenceG u t f i.castSucc + 1) :=
  Fin.induction_succ _ _ i

/-- Strict monotonicity of `BSpline.endpointRecurrenceG u t f`. -/
theorem strictMono_endpointRecurrenceG {p m s : ℕ} (u : Fin (m + p + 2) → ℝ)
    (t : Fin (s + 1) → ℝ) (f : Fin (s + p + 2) → Fin (m + p + 2)) :
    StrictMono (endpointRecurrenceG u t f) :=
  Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    rw [endpointRecurrenceG_succ]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)

/-! #### Private Structural Helpers for Concrete Examples -/

private lemma hasInteriorMultLe_of_clamped_step {p m : ℕ} {u : Fin (m + p + 2) → ℝ} {a b : ℝ}
    (hu : IsClampedFinKnot (p := p) (m := m) u a b)
    (hstep : ∀ i : Fin (m + 1), a < u ⟨i.1, by omega⟩ →
      u ⟨i.1, by omega⟩ < u ⟨i.1 + p, by omega⟩) :
    HasInteriorMultLe u a b p := fun τ hτ ↦ by
  by_contra hgt
  let S := Finset.univ.filter fun k : Fin (m + p + 2) ↦ u k = τ
  have hcard : p + 1 ≤ S.card := by have := not_le.mp hgt; rwa [finKnotMult_apply] at this
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  let kmin := S.min' hne
  let kmax := S.max' hne
  have hkmin_eq : u kmin = τ := (Finset.mem_filter.mp (Finset.min'_mem S hne)).2
  have hkmax_eq : u kmax = τ := (Finset.mem_filter.mp (Finset.max'_mem S hne)).2
  have hkmin_le : kmin.1 ≤ m := by
    by_contra hge; linarith [hu.right_eq (k := kmin) (by omega), hτ.2]
  have hsub : S.map ⟨Fin.val, Fin.val_injective⟩ ⊆ Finset.Icc kmin.1 kmax.1 := fun j hj ↦ by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hj
    exact Finset.mem_Icc.mpr ⟨Fin.le_def.mp (Finset.min'_le S k hk),
      Fin.le_def.mp (Finset.le_max' S k hk)⟩
  have hle_card := Finset.card_le_card hsub
  rw [Finset.card_map, Nat.card_Icc] at hle_card
  have hlt := hstep ⟨kmin.1, by omega⟩ (hkmin_eq.symm ▸ hτ.1)
  have hle : u ⟨kmin.1 + p, by omega⟩ ≤ u kmax := hu.monotone (Fin.le_def.mpr (by dsimp; omega))
  linarith

private lemma not_hasInteriorMultLe_of_pair {n : ℕ} {u : Fin n → ℝ} {τ : ℝ}
    (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) {k₁ k₂ : Fin n} (hne : k₁ ≠ k₂)
    (h1 : u k₁ = τ) (h2 : u k₂ = τ) : ¬ HasInteriorMultLe u 0 1 1 := fun hmult ↦ by
  have hsub : ({k₁, k₂} : Finset (Fin n)) ⊆ Finset.univ.filter (fun k ↦ u k = τ) := fun k hk ↦ by
    rcases Finset.mem_insert.mp hk with rfl | hk2
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
    · rw [Finset.mem_singleton.mp hk2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
  have hle := (Finset.card_le_card hsub).trans (hmult τ hτ)
  rw [Finset.card_pair hne] at hle; omega

private noncomputable def linearBasisVal {m : ℕ} (u : Fin (m + 3) → ℝ)
    (i : Fin (m + 1)) (x : ℝ) : ℝ :=
  (if u ⟨i.1 + 1, by omega⟩ = u ⟨i.1, by omega⟩ then 0
   else (x - u ⟨i.1, by omega⟩) / (u ⟨i.1 + 1, by omega⟩ - u ⟨i.1, by omega⟩) *
     (if u ⟨i.1, by omega⟩ ≤ x ∧ x < u ⟨i.1 + 1, by omega⟩ then 1 else 0)) +
  (if u ⟨i.1 + 2, by omega⟩ = u ⟨i.1 + 1, by omega⟩ then 0
   else (u ⟨i.1 + 2, by omega⟩ - x) / (u ⟨i.1 + 2, by omega⟩ - u ⟨i.1 + 1, by omega⟩) *
     (if u ⟨i.1 + 1, by omega⟩ ≤ x ∧ x < u ⟨i.1 + 2, by omega⟩ then 1 else 0))

private lemma finClampedBasis_one_of_lt {m : ℕ} {u : Fin (m + 3) → ℝ} {a b : ℝ}
    (hu : IsClampedFinKnot (p := 1) (m := m) u a b) (i : Fin (m + 1)) {x : ℝ} (hx : x < b) :
    finClampedBasis (p := 1) (m := m) u i x = linearBasisVal u i x := by
  rw [finClampedBasis_eq_basis_of_lt hu i hx, basis_succ_apply, basis_zero_apply, basis_zero_apply,
    extendFinSeq_of_lt u (by omega), extendFinSeq_of_lt u (by omega),
    extendFinSeq_of_lt u (by omega)]
  rfl

private lemma finCollocationMatrix_eq_of_linear {m s : ℕ} {u : Fin (m + 3) → ℝ}
    {t : Fin (s + 1) → ℝ} {M : Matrix (Fin (s + 1)) (Fin (m + 1)) ℝ}
    (hu : IsClampedFinKnot (p := 1) (m := m) u 0 1) (ht0 : t 0 = 0) (hts : t (Fin.last s) = 1)
    (h0 : ∀ i : Fin (m + 1), M 0 i = if i = 0 then 1 else 0)
    (hlast : ∀ i : Fin (m + 1), M (Fin.last s) i = if i = Fin.last m then 1 else 0)
    (hint : ∀ j : Fin (s + 1), j ≠ 0 → j ≠ Fin.last s → t j < 1 ∧
      ∀ i : Fin (m + 1), linearBasisVal u i (t j) = M j i) :
    finCollocationMatrix (p := 1) (m := m) u t = M := by
  ext j i; rw [finCollocationMatrix_apply]
  by_cases hj0 : j = 0
  · subst hj0; rw [ht0, finClampedBasis_left hu i, h0 i]
  · by_cases hjl : j = Fin.last s
    · subst hjl; rw [hts, finClampedBasis_right hu i, hlast i]
    · obtain ⟨htj, hij⟩ := hint j hj0 hjl
      rw [finClampedBasis_one_of_lt hu i htj, hij i]

private lemma det_fin_five_of_top_two_rows {M : Matrix (Fin 5) (Fin 5) ℝ}
    (h0 : ∀ j : Fin 4, M 0 j.succ = 0) (h1 : ∀ j : Fin 3, M 1 j.succ.succ = 0) :
    M.det = M 0 0 * (M 1 1 *
      (M.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)).det) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul,
    Fin.succAbove_zero, Finset.sum_eq_zero (fun j _ ↦ by rw [h0 j, mul_zero, zero_mul]), add_zero]
  congr 1
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul,
    Fin.succAbove_zero, Finset.sum_eq_zero (fun j _ ↦ by
      simp only [Matrix.submatrix_apply, Fin.succ_zero_eq_one, h1 j, mul_zero, zero_mul]),
    add_zero]
  rfl

private lemma hasFullRowRankCollocation_of_submatrix_det_ne_zero {p m s : ℕ}
    {u : Fin (m + p + 2) → ℝ} {t : Fin (s + 1) → ℝ} (cols : Fin (s + 1) → Fin (m + 1))
    (hdet : ((finCollocationMatrix u t).submatrix id cols).det ≠ 0) :
    HasFullRowRankCollocation u t := by
  rw [hasFullRowRankCollocation_iff]
  refine le_antisymm ((Matrix.rank_le_card_height _).trans_eq (Fintype.card_fin (s + 1))) ?_
  calc s + 1 = Fintype.card (Fin (s + 1)) := (Fintype.card_fin (s + 1)).symm
    _ = ((finCollocationMatrix u t).submatrix id cols).rank :=
      (Matrix.rank_of_det_ne_zero hdet).symm
    _ ≤ (finCollocationMatrix u t).rank := Matrix.rank_submatrix_le _ id cols

private lemma posShiftSet_eq_singleton_of_eq_zero {p m s : ℕ} {u : Fin (m + p + 2) → ℝ}
    {t : Fin (s + 1) → ℝ} (hu : IsClampedFinKnot u 0 1)
    {f : Fin (s + p + 2) → Fin (m + p + 2)} {i : Fin (s + 1)}
    (hti : t i = 0) (hfi : (f ⟨i.1, by omega⟩).1 = 0) : posShiftSet u t f i = {0} := by
  ext h; rw [mem_posShiftSet_iff, Finset.mem_singleton, hti]
  refine ⟨fun ⟨_, hpos⟩ ↦ ?_, fun hh ↦ ?_⟩
  · rw [finClampedBasis_left hu] at hpos; split_ifs at hpos with heq
    · have := congrArg Fin.val heq; dsimp at this; omega
    · linarith
  · subst hh; refine ⟨by omega, ?_⟩
    rw [finClampedBasis_left hu, ite_eq_left (Fin.ext (by dsimp; omega))]; exact zero_lt_one

private lemma posShiftSet_eq_singleton_of_eq_one {p m s : ℕ} {u : Fin (m + p + 2) → ℝ}
    {t : Fin (s + 1) → ℝ} (hu : IsClampedFinKnot u 0 1)
    {f : Fin (s + p + 2) → Fin (m + p + 2)} {i : Fin (s + 1)}
    (hti : t i = 1) (hfi : (f ⟨i.1, by omega⟩).1 ≤ m) :
    posShiftSet u t f i = {m - (f ⟨i.1, by omega⟩).1} := by
  ext h; rw [mem_posShiftSet_iff, Finset.mem_singleton, hti]
  refine ⟨fun ⟨_, hpos⟩ ↦ ?_, fun hh ↦ ?_⟩
  · rw [finClampedBasis_right hu] at hpos; split_ifs at hpos with heq
    · have := congrArg Fin.val heq; dsimp at this; omega
    · linarith
  · subst hh; refine ⟨by omega, ?_⟩
    rw [finClampedBasis_right hu, ite_eq_left (Fin.ext (by dsimp; omega))]; exact zero_lt_one

private lemma posShiftSet_eq_of_interior_fin {p m s : ℕ} {u : Fin (m + p + 2) → ℝ}
    {t : Fin (s + 1) → ℝ} (hu : IsClampedFinKnot u 0 1) (hp : 1 ≤ p)
    (hmult : HasInteriorMultLe u 0 1 p) (f : Fin (s + p + 2) → Fin (m + p + 2))
    {i : Fin (s + 1)} (hti : t i ∈ Set.Ioo 0 1) (S : Finset ℕ) (hS : ∀ h ∈ S, h ≤ m)
    (hmem : ∀ h : Fin (m + 1),
      ((f ⟨i.1, by omega⟩).1 + h.1 ≤ m ∧
        extendFinSeq u ((f ⟨i.1, by omega⟩).1 + h.1) < t i ∧
        t i < extendFinSeq u ((f ⟨i.1, by omega⟩).1 + h.1 + p + 1) ↔ h.1 ∈ S)) :
    posShiftSet u t f i = S := by
  rw [posShiftSet_eq_strictShiftSet_of_interior hu hp hmult f hti]
  ext h; rw [mem_strictShiftSet_iff]
  by_cases hlt : h < m + 1
  · refine (iff_congr ?_ Iff.rfl).mp (hmem ⟨h, hlt⟩)
    dsimp only
    exact ⟨fun ⟨hle, h1, h2⟩ ↦ ⟨hle, by rwa [extendFinSeq_of_lt u (by omega)] at h1,
        by rwa [extendFinSeq_of_lt u (by omega)] at h2⟩,
      fun ⟨hle, h1, h2⟩ ↦ ⟨hle, by rwa [extendFinSeq_of_lt u (by omega)],
        by rwa [extendFinSeq_of_lt u (by omega)]⟩⟩
  · exact ⟨fun ⟨hle, _⟩ ↦ absurd hle (by omega), fun hh ↦ absurd (hS h hh) (by omega)⟩

private lemma minPosShift_eq_of_posShiftSet_eq_singleton {p m s : ℕ} {u : Fin (m + p + 2) → ℝ}
    {t : Fin (s + 1) → ℝ} {f : Fin (s + p + 2) → Fin (m + p + 2)} {i : Fin (s + 1)} {a : ℕ}
    (heq : posShiftSet u t f i = {a}) : minPosShift u t f i = a := by
  have hne : (posShiftSet u t f i).Nonempty := heq ▸ Finset.singleton_nonempty a
  rw [minPosShift_def, dite_eq_left hne]
  exact le_antisymm (Finset.min'_le _ a (heq ▸ Finset.mem_singleton_self a))
    (Finset.le_min' _ _ _ fun _ hx ↦ (Finset.mem_singleton.mp (heq ▸ hx)).ge)

private lemma minPosShift_eq_of_posShiftSet_eq_insert {p m s : ℕ} {u : Fin (m + p + 2) → ℝ}
    {t : Fin (s + 1) → ℝ} {f : Fin (s + p + 2) → Fin (m + p + 2)} {i : Fin (s + 1)}
    {a : ℕ} {S : Finset ℕ} (heq : posShiftSet u t f i = insert a S) (hle : ∀ x ∈ S, a ≤ x) :
    minPosShift u t f i = a := by
  have hne : (posShiftSet u t f i).Nonempty := heq ▸ Finset.insert_nonempty a S
  rw [minPosShift_def, dite_eq_left hne]
  refine le_antisymm (Finset.min'_le _ a (heq ▸ Finset.mem_insert_self a S))
    (Finset.le_min' _ _ _ fun x hx ↦ ?_)
  rcases Finset.mem_insert.mp (heq ▸ hx) with rfl | hxS
  · exact le_rfl
  · exact hle x hxS

/-! #### Concrete Reachable Clamped Counterexample and Table 1 -/

/-- Normalized linear clamped knot vector `u = (0, 0, 1/4, 1/2, 3/4, 15/16, 1, 1)` (`p = 1`). -/
noncomputable def reachableKnots : Fin 8 → ℝ := ![0, 0, 1 / 4, 1 / 2, 3 / 4, 15 / 16, 1, 1]
theorem reachableKnots_def : reachableKnots = ![0, 0, 1 / 4, 1 / 2, 3 / 4, 15 / 16, 1, 1] := rfl

/-- Data parameter vector `t = (0, 1/8, 13/16, 7/8, 1)` (`s = 4`) for the reachable example. -/
noncomputable def reachableSites : Fin 5 → ℝ := ![0, 1 / 8, 13 / 16, 7 / 8, 1]
theorem reachableSites_def : reachableSites = ![0, 1 / 8, 13 / 16, 7 / 8, 1] := rfl

/-- Selected occurrence-index map `f = (0, 1, 2, 3, 5, 6, 7)` for the reachable example. -/
def reachableSubseqIdx : Fin 7 → Fin 8 := ![0, 1, 2, 3, 5, 6, 7]
theorem reachableSubseqIdx_def : reachableSubseqIdx = ![0, 1, 2, 3, 5, 6, 7] := rfl

/-- Selected reduced knot vector `reachableKnots ∘ reachableSubseqIdx` (`s = 4, p = 1`). -/
noncomputable def reachableReducedKnots : Fin 7 → ℝ := reachableKnots ∘ reachableSubseqIdx
theorem reachableReducedKnots_def : reachableReducedKnots = reachableKnots ∘ reachableSubseqIdx :=
  rfl
@[simp, grind =] theorem reachableReducedKnots_apply (k : Fin 7) :
    reachableReducedKnots k = reachableKnots (reachableSubseqIdx k) := rfl

/-- `BSpline.reachableKnots` is `(p + 1)`-clamped on `[0, 1]` for `p = 1, m = 5`. -/
theorem isClampedFinKnot_reachableKnots :
    IsClampedFinKnot (p := 1) (m := 5) reachableKnots 0 1 :=
  ⟨Fin.monotone_iff_le_succ.mpr fun i ↦ by fin_cases i <;> norm_num [reachableKnots],
    fun k hk ↦ by fin_cases k <;> simp [reachableKnots] at hk ⊢, by norm_num [reachableKnots],
    by norm_num [reachableKnots], fun k hk ↦ by fin_cases k <;> simp [reachableKnots] at hk ⊢⟩

/-- Every interior knot of `BSpline.reachableKnots` in `(0, 1)` has multiplicity at most `1`. -/
theorem hasInteriorMultLe_reachableKnots : HasInteriorMultLe reachableKnots 0 1 1 :=
  hasInteriorMultLe_of_clamped_step isClampedFinKnot_reachableKnots fun i ↦ by
    fin_cases i <;> norm_num [reachableKnots]

/-- Strict monotonicity of the data sites `BSpline.reachableSites`. -/
theorem strictMono_reachableSites : StrictMono reachableSites :=
  Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> norm_num [reachableSites]

/-- Strict monotonicity of the selected occurrence map `BSpline.reachableSubseqIdx`. -/
theorem strictMono_reachableSubseqIdx : StrictMono reachableSubseqIdx :=
  Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> decide

/-- Explicit vector entries `(0, 0, 1/4, 1/2, 15/16, 1, 1)` of `BSpline.reachableReducedKnots`. -/
theorem reachableReducedKnots_eq :
    reachableReducedKnots = ![0, 0, 1 / 4, 1 / 2, 15 / 16, 1, 1] := by
  ext k; fin_cases k <;> simp [reachableKnots, reachableSubseqIdx]

/-- `BSpline.reachableReducedKnots` is a clamped occurrence subsequence of `BSpline.reachableKnots`
on `[0, 1]`. -/
theorem isClampedSubseq_reachableReducedKnots :
    IsClampedSubseq (p := 1) (s := 4) (m := 5) reachableReducedKnots reachableKnots 0 1 :=
  ⟨⟨Fin.monotone_iff_le_succ.mpr fun i ↦ by fin_cases i <;> norm_num [reachableReducedKnots_eq],
    fun k hk ↦ by fin_cases k <;> simp [reachableReducedKnots_eq] at hk ⊢,
    by norm_num [reachableReducedKnots_eq], by norm_num [reachableReducedKnots_eq],
    fun k hk ↦ by fin_cases k <;> simp [reachableReducedKnots_eq] at hk ⊢⟩,
    ⟨reachableSubseqIdx, strictMono_reachableSubseqIdx, rfl⟩⟩

/-- `BSpline.reachableKnots` and `BSpline.reachableSites` satisfy $Q_{\mathrm{cl}}$, witnessed by
`BSpline.reachableSubseqIdx`. -/
theorem hasClampedSubseqSW_reachable :
    HasClampedSubseqSW (p := 1) (m := 5) reachableKnots reachableSites :=
  ⟨reachableSubseqIdx, strictMono_reachableSubseqIdx,
    isClampedSubseq_reachableReducedKnots.isClampedFinKnot, fun i hi1 hi4 ↦ by
      fin_cases i <;> simp [reachableKnots, reachableSites, reachableSubseqIdx] at hi1 hi4 ⊢ <;>
        norm_num⟩

/-- Endpoint shift set $H_0 = \{0\}$ for the reachable counterexample. -/
theorem posShiftSet_reachable_zero :
    posShiftSet (p := 1) (m := 5) reachableKnots reachableSites reachableSubseqIdx 0 = {0} :=
  posShiftSet_eq_singleton_of_eq_zero isClampedFinKnot_reachableKnots rfl rfl

/-- Interior shift set $H_1 = \{0\}$ for the reachable counterexample. -/
theorem posShiftSet_reachable_one :
    posShiftSet (p := 1) (m := 5) reachableKnots reachableSites reachableSubseqIdx 1 = {0} :=
  posShiftSet_eq_of_interior_fin isClampedFinKnot_reachableKnots le_rfl
    hasInteriorMultLe_reachableKnots reachableSubseqIdx
    ⟨by norm_num [reachableSites], by norm_num [reachableSites]⟩ {0} (by simp) fun h ↦ by
      fin_cases h <;>
        norm_num [extendFinSeq_def, reachableKnots, reachableSites, reachableSubseqIdx]

/-- Interior shift set $H_2 = \{1, 2\}$ for the reachable counterexample. -/
theorem posShiftSet_reachable_two :
    posShiftSet (p := 1) (m := 5) reachableKnots reachableSites reachableSubseqIdx 2 = {1, 2} :=
  posShiftSet_eq_of_interior_fin isClampedFinKnot_reachableKnots le_rfl
    hasInteriorMultLe_reachableKnots reachableSubseqIdx
    ⟨by norm_num [reachableSites], by norm_num [reachableSites]⟩ {1, 2} (by simp) fun h ↦ by
      fin_cases h <;>
        norm_num [extendFinSeq_def, reachableKnots, reachableSites, reachableSubseqIdx]

/-- Interior shift set $H_3 = \{0, 1\}$ for the reachable counterexample. -/
theorem posShiftSet_reachable_three :
    posShiftSet (p := 1) (m := 5) reachableKnots reachableSites reachableSubseqIdx 3 = {0, 1} :=
  posShiftSet_eq_of_interior_fin isClampedFinKnot_reachableKnots le_rfl
    hasInteriorMultLe_reachableKnots reachableSubseqIdx
    ⟨by norm_num [reachableSites], by norm_num [reachableSites]⟩ {0, 1} (by simp) fun h ↦ by
      fin_cases h <;>
        norm_num [extendFinSeq_def, reachableKnots, reachableSites, reachableSubseqIdx]

/-- Right-endpoint shift set $H_4 = \{0\}$ for the reachable counterexample. -/
theorem posShiftSet_reachable_four :
    posShiftSet (p := 1) (m := 5) reachableKnots reachableSites reachableSubseqIdx 4 = {0} :=
  posShiftSet_eq_singleton_of_eq_one isClampedFinKnot_reachableKnots rfl
    (by simp [reachableSubseqIdx])

/-- Every shift set $H_i$ (`0 ≤ i ≤ 4`) in the reachable counterexample is nonempty. -/
theorem posShiftSet_reachable_nonempty (i : Fin 5) :
    (posShiftSet (p := 1) (m := 5) reachableKnots reachableSites
      reachableSubseqIdx i).Nonempty := by
  fin_cases i; exacts [posShiftSet_reachable_zero ▸ Finset.singleton_nonempty 0,
    posShiftSet_reachable_one ▸ Finset.singleton_nonempty 0,
    posShiftSet_reachable_two ▸ Finset.insert_nonempty 1 {2},
    posShiftSet_reachable_three ▸ Finset.insert_nonempty 0 {1},
    posShiftSet_reachable_four ▸ Finset.singleton_nonempty 0]

/-- Minimal shifts $j = (0, 0, 1, 0, 0)$ in Table 1 for the reachable counterexample. -/
theorem minPosShift_reachable_eq :
    minPosShift (p := 1) (m := 5) reachableKnots reachableSites reachableSubseqIdx =
      ![0, 0, 1, 0, 0] := by
  ext i; fin_cases i; exacts [
    minPosShift_eq_of_posShiftSet_eq_singleton posShiftSet_reachable_zero,
    minPosShift_eq_of_posShiftSet_eq_singleton posShiftSet_reachable_one,
    minPosShift_eq_of_posShiftSet_eq_insert posShiftSet_reachable_two (by simp),
    minPosShift_eq_of_posShiftSet_eq_insert posShiftSet_reachable_three (by simp),
    minPosShift_eq_of_posShiftSet_eq_singleton posShiftSet_reachable_four]

/-- Shifted anchors $a = (0, 1, 3, 3, 5)$ in Table 1 for the reachable counterexample. -/
theorem posAnchor_reachable_eq :
    posAnchor (p := 1) (m := 5) reachableKnots reachableSites reachableSubseqIdx =
      ![0, 1, 3, 3, 5] := by
  ext i; rw [posAnchor_def, minPosShift_reachable_eq]; fin_cases i <;> simp [reachableSubseqIdx]

/-- Recursive column indices $g = (0, 1, 3, 4, 5)$ in Table 1 for the reachable counterexample. -/
theorem endpointRecurrenceG_reachable_eq :
    endpointRecurrenceG (p := 1) (m := 5) reachableKnots reachableSites reachableSubseqIdx =
      ![0, 1, 3, 4, 5] := by
  set g := endpointRecurrenceG (p := 1) (m := 5) reachableKnots reachableSites reachableSubseqIdx
  have h0 : g 0 = 0 := by simp [g, posAnchor_reachable_eq]
  have h1 : g 1 = 1 := by
    simpa [g, h0, posAnchor_reachable_eq] using
      endpointRecurrenceG_succ (p := 1) (m := 5) reachableKnots reachableSites reachableSubseqIdx 0
  have h2 : g 2 = 3 := by
    simpa [g, h1, posAnchor_reachable_eq] using
      endpointRecurrenceG_succ (p := 1) (m := 5) reachableKnots reachableSites reachableSubseqIdx 1
  have h3 : g 3 = 4 := by
    simpa [g, h2, posAnchor_reachable_eq] using
      endpointRecurrenceG_succ (p := 1) (m := 5) reachableKnots reachableSites reachableSubseqIdx 2
  have h4 : g 4 = 5 := by
    simpa [g, h3, posAnchor_reachable_eq] using
      endpointRecurrenceG_succ (p := 1) (m := 5) reachableKnots reachableSites reachableSubseqIdx 3
  ext i; fin_cases i <;> assumption

/-- Concrete backward-anchor refutation at `k = 3, c = 1` on the reachable input:
`a 3 = 3 < 4 = g 3`, the first backward anchor is `g 2 = a 2 = 3`, the disputed left index
`(f 2).1 + j 2 + 1 + 1 = 5`, and `reachableKnots 5 ≤ reachableKnots 2` (`15/16 ≤ 1/4`) is false. -/
theorem reachable_backward_anchor_refutation :
    posAnchor (p := 1) (m := 5) reachableKnots reachableSites reachableSubseqIdx 3 <
        endpointRecurrenceG (p := 1) (m := 5) reachableKnots reachableSites reachableSubseqIdx 3 ∧
      endpointRecurrenceG (p := 1) (m := 5) reachableKnots reachableSites reachableSubseqIdx 2 =
        posAnchor (p := 1) (m := 5) reachableKnots reachableSites reachableSubseqIdx 2 ∧
      (reachableSubseqIdx 2).1 +
        minPosShift (p := 1) (m := 5) reachableKnots reachableSites reachableSubseqIdx 2 + 1 + 1 =
          5 ∧ ¬ reachableKnots 5 ≤ reachableKnots 2 := by
  rw [posAnchor_reachable_eq, endpointRecurrenceG_reachable_eq, minPosShift_reachable_eq]
  exact ⟨by decide, rfl, rfl, by norm_num [reachableKnots]⟩

/-- The endpoint-adjusted recurrence output `g = (0, 1, 3, 4, 5)` satisfies $R_{\mathrm{cl}}$ on
`BSpline.reachableKnots` and `BSpline.reachableSites`. -/
theorem hasClampedColumnSW_reachable :
    HasClampedColumnSW (p := 1) (m := 5) reachableKnots reachableSites := by
  let g : Fin 5 → Fin 6 := ![0, 1, 3, 4, 5]
  have hg_val : ∀ i : Fin 5, (g i).1 =
      endpointRecurrenceG (p := 1) (m := 5) reachableKnots reachableSites reachableSubseqIdx i := by
    intro i; rw [endpointRecurrenceG_reachable_eq]; fin_cases i <;> rfl
  have hg_mono : StrictMono g := fun i j hij ↦ by
    rw [Fin.lt_def, hg_val i, hg_val j]
    exact strictMono_endpointRecurrenceG
      (p := 1) (m := 5) reachableKnots reachableSites reachableSubseqIdx hij
  exact ⟨g, hg_mono, rfl, rfl, fun i hi1 hi4 ↦ by
    fin_cases i <;> simp [g, reachableKnots, reachableSites] at hi1 hi4 ⊢ <;> norm_num⟩

/-- Explicit $5 \times 6$ collocation matrix $\mathbf{A}$ for the reachable example. -/
noncomputable def reachableCollocationMatrix : Matrix (Fin 5) (Fin 6) ℝ :=
  Matrix.of ![![1, 0, 0, 0, 0, 0], ![1 / 2, 1 / 2, 0, 0, 0, 0],
    ![0, 0, 0, 2 / 3, 1 / 3, 0], ![0, 0, 0, 1 / 3, 2 / 3, 0], ![0, 0, 0, 0, 0, 1]]
theorem reachableCollocationMatrix_def : reachableCollocationMatrix =
  Matrix.of ![![1, 0, 0, 0, 0, 0], ![1 / 2, 1 / 2, 0, 0, 0, 0],
    ![0, 0, 0, 2 / 3, 1 / 3, 0], ![0, 0, 0, 1 / 3, 2 / 3, 0], ![0, 0, 0, 0, 0, 1]] := rfl

/-- Explicit $5 \times 5$ reduced collocation matrix $\bar{\mathbf{A}}$ for the reachable input. -/
noncomputable def reachableReducedMatrix : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![![1, 0, 0, 0, 0], ![1 / 2, 1 / 2, 0, 0, 0],
    ![0, 0, 2 / 7, 5 / 7, 0], ![0, 0, 1 / 7, 6 / 7, 0], ![0, 0, 0, 0, 1]]
theorem reachableReducedMatrix_def : reachableReducedMatrix =
  Matrix.of ![![1, 0, 0, 0, 0], ![1 / 2, 1 / 2, 0, 0, 0],
    ![0, 0, 2 / 7, 5 / 7, 0], ![0, 0, 1 / 7, 6 / 7, 0], ![0, 0, 0, 0, 1]] := rfl

/-- Evaluation of `BSpline.finCollocationMatrix` on `reachableKnots` and `reachableSites`. -/
theorem finCollocationMatrix_reachable_eq :
    finCollocationMatrix (p := 1) (m := 5) reachableKnots reachableSites =
      reachableCollocationMatrix :=
  finCollocationMatrix_eq_of_linear isClampedFinKnot_reachableKnots rfl rfl
    (fun i ↦ by fin_cases i <;> rfl) (fun i ↦ by fin_cases i <;> rfl) fun j hj0 hjl ↦ by
      fin_cases j <;> [exact absurd rfl hj0; skip; skip; skip; exact absurd rfl hjl] <;>
        exact ⟨by norm_num [reachableSites], fun i ↦ by fin_cases i <;>
          norm_num [linearBasisVal, reachableKnots, reachableSites, reachableCollocationMatrix]⟩

/-- Evaluation of `BSpline.finCollocationMatrix` on `reachableReducedKnots` and `reachableSites`. -/
theorem finCollocationMatrix_reachableReduced_eq :
    finCollocationMatrix (p := 1) (m := 4) reachableReducedKnots reachableSites =
      reachableReducedMatrix :=
  finCollocationMatrix_eq_of_linear isClampedSubseq_reachableReducedKnots.isClampedFinKnot rfl rfl
    (fun i ↦ by fin_cases i <;> rfl) (fun i ↦ by fin_cases i <;> rfl) fun j hj0 hjl ↦ by
      fin_cases j <;> [exact absurd rfl hj0; skip; skip; skip; exact absurd rfl hjl] <;>
        exact ⟨by norm_num [reachableSites], fun i ↦ by fin_cases i <;> norm_num [linearBasisVal,
          reachableReducedKnots_eq, reachableSites, reachableReducedMatrix]⟩

/-- The minor of $\mathbf{A}$ in columns `(0, 1, 3, 4, 5)` has determinant `1 / 6`. -/
theorem det_submatrix_reachableCollocationMatrix :
    ((finCollocationMatrix (p := 1) (m := 5) reachableKnots reachableSites).submatrix
      id ![0, 1, 3, 4, 5]).det = 1 / 6 := by
  rw [finCollocationMatrix_reachable_eq, det_fin_five_of_top_two_rows
    (fun j ↦ by fin_cases j <;> rfl) (fun j ↦ by fin_cases j <;> rfl), Matrix.det_fin_three]
  norm_num [reachableCollocationMatrix]

/-- The reduced square collocation matrix $\bar{\mathbf{A}}$ has determinant `1 / 14`. -/
theorem det_finCollocationMatrix_reachableReduced :
    (finCollocationMatrix (p := 1) (m := 4) reachableReducedKnots reachableSites).det = 1 / 14 := by
  rw [finCollocationMatrix_reachableReduced_eq, det_fin_five_of_top_two_rows
    (fun j ↦ by fin_cases j <;> rfl) (fun j ↦ by fin_cases j <;> rfl), Matrix.det_fin_three]
  norm_num [reachableReducedMatrix]

/-- Full row rank $P$ holds for `BSpline.reachableKnots` and `BSpline.reachableSites`. -/
theorem hasFullRowRankCollocation_reachable :
    HasFullRowRankCollocation (p := 1) (m := 5) reachableKnots reachableSites :=
  hasFullRowRankCollocation_of_submatrix_det_ne_zero ![0, 1, 3, 4, 5]
    (by rw [det_submatrix_reachableCollocationMatrix]; norm_num)

/-- Nonsingularity (`IsUnit`) of the reduced square collocation matrix $\bar{\mathbf{A}}$. -/
theorem isUnit_finCollocationMatrix_reachableReduced :
    IsUnit (finCollocationMatrix (p := 1) (m := 4) reachableReducedKnots reachableSites) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_finCollocationMatrix_reachableReduced]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

/-! ### 3. Endpoints and Full-Multiplicity Interior Knots (Section 3.3) -/

/-- Linear Bézier clamped knot vector `u = (0, 0, 1, 1)` (`p = 1, m = 1`). -/
def bezierLinearKnots : Fin 4 → ℝ := ![0, 0, 1, 1]
theorem bezierLinearKnots_def : bezierLinearKnots = ![0, 0, 1, 1] := rfl

/-- Two-point endpoint site vector `t = (0, 1)` (`s = 1`). -/
def endpointTwoSites : Fin 2 → ℝ := ![0, 1]
theorem endpointTwoSites_def : endpointTwoSites = ![0, 1] := rfl

/-- `BSpline.bezierLinearKnots` is `(p + 1)`-clamped on `[0, 1]` for `p = 1, m = 1`. -/
theorem isClampedFinKnot_bezierLinearKnots :
    IsClampedFinKnot (p := 1) (m := 1) bezierLinearKnots 0 1 :=
  ⟨Fin.monotone_iff_le_succ.mpr fun i ↦ by fin_cases i <;> norm_num [bezierLinearKnots],
    fun k hk ↦ by fin_cases k <;> simp [bezierLinearKnots] at hk ⊢, by norm_num [bezierLinearKnots],
    by norm_num [bezierLinearKnots], fun k hk ↦ by fin_cases k <;> simp [bezierLinearKnots] at hk ⊢⟩

/-- Vacuous interior multiplicity bound `≤ 1` on `BSpline.bezierLinearKnots`. -/
theorem hasInteriorMultLe_bezierLinearKnots : HasInteriorMultLe bezierLinearKnots 0 1 1 :=
  hasInteriorMultLe_of_clamped_step isClampedFinKnot_bezierLinearKnots fun i ↦ by
    fin_cases i <;> norm_num [bezierLinearKnots]

/-- On `bezierLinearKnots = (0, 0, 1, 1)` and `endpointTwoSites = (0, 1)`, the collocation matrix
is the $2 \times 2$ identity matrix `1`. -/
theorem finCollocationMatrix_bezierLinearKnots :
    finCollocationMatrix (p := 1) (m := 1) bezierLinearKnots endpointTwoSites = 1 :=
  finCollocationMatrix_eq_of_linear isClampedFinKnot_bezierLinearKnots rfl rfl
    (fun i ↦ by fin_cases i <;> rfl) (fun i ↦ by fin_cases i <;> rfl)
    (fun j hj0 hjl ↦ by fin_cases j; exacts [absurd rfl hj0, absurd rfl hjl])

/-- Full row rank holds on the linear Bézier endpoint example. -/
theorem hasFullRowRankCollocation_bezierLinearKnots :
    HasFullRowRankCollocation (p := 1) (m := 1) bezierLinearKnots endpointTwoSites := by
  rw [hasFullRowRankCollocation_iff, finCollocationMatrix_bezierLinearKnots, Matrix.rank_one,
    Fintype.card_fin]

/-- The all-index condition $Q$ fails on the linear Bézier endpoint example. -/
theorem not_hasAllIndexSubseqSW_bezierLinearKnots :
    ¬ HasAllIndexSubseqSW (p := 1) (m := 1) bezierLinearKnots endpointTwoSites :=
  not_hasAllIndexSubseqSW_of_nonneg_zero
    (fun k ↦ (isClampedFinKnot_bezierLinearKnots.mem_Icc k).1) rfl

/-- The all-index condition $R$ fails on the linear Bézier endpoint example. -/
theorem not_hasAllIndexColumnSW_bezierLinearKnots :
    ¬ HasAllIndexColumnSW (p := 1) (m := 1) bezierLinearKnots endpointTwoSites :=
  not_hasAllIndexColumnSW_of_nonneg_zero
    (fun k ↦ (isClampedFinKnot_bezierLinearKnots.mem_Icc k).1) rfl

/-! #### Discontinuous Single-Break Interior Example Without Endpoints -/

/-- Discontinuous clamped linear knot vector `u = (0, 0, 1/2, 1/2, 1, 1)` (`p = 1, m = 3`). -/
noncomputable def singleBreakKnots : Fin 6 → ℝ := ![0, 0, 1 / 2, 1 / 2, 1, 1]
theorem singleBreakKnots_def : singleBreakKnots = ![0, 0, 1 / 2, 1 / 2, 1, 1] := rfl

/-- Interior data sites `t = (1/4, 1/2, 3/4)` (`s = 2`) omitting `0` and `1`. -/
noncomputable def interiorThreeSites : Fin 3 → ℝ := ![1 / 4, 1 / 2, 3 / 4]
theorem interiorThreeSites_def : interiorThreeSites = ![1 / 4, 1 / 2, 3 / 4] := rfl

/-- Occurrence-selection map `f = (0, 1, 2, 4, 5)` for the single-break example. -/
def singleBreakSubseqIdx : Fin 5 → Fin 6 := ![0, 1, 2, 4, 5]
theorem singleBreakSubseqIdx_def : singleBreakSubseqIdx = ![0, 1, 2, 4, 5] := rfl

/-- Reduced clamped knot vector `v = (0, 0, 1/2, 1, 1)` (`s = 2, p = 1`). -/
noncomputable def singleBreakReducedKnots : Fin 5 → ℝ := singleBreakKnots ∘ singleBreakSubseqIdx
theorem singleBreakReducedKnots_def :
    singleBreakReducedKnots = singleBreakKnots ∘ singleBreakSubseqIdx := rfl

/-- Explicit $3 \times 4$ collocation matrix for the single-break example. -/
noncomputable def singleBreakCollocationMatrix : Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of ![![1 / 2, 1 / 2, 0, 0], ![0, 0, 1, 0], ![0, 0, 1 / 2, 1 / 2]]
theorem singleBreakCollocationMatrix_def : singleBreakCollocationMatrix =
  Matrix.of ![![1 / 2, 1 / 2, 0, 0], ![0, 0, 1, 0], ![0, 0, 1 / 2, 1 / 2]] := rfl

/-- `BSpline.singleBreakKnots` is `(p + 1)`-clamped on `[0, 1]` for `p = 1, m = 3`. -/
theorem isClampedFinKnot_singleBreakKnots :
    IsClampedFinKnot (p := 1) (m := 3) singleBreakKnots 0 1 :=
  ⟨Fin.monotone_iff_le_succ.mpr fun i ↦ by fin_cases i <;> norm_num [singleBreakKnots],
    fun k hk ↦ by fin_cases k <;> simp [singleBreakKnots] at hk ⊢, by norm_num [singleBreakKnots],
    by norm_num [singleBreakKnots], fun k hk ↦ by fin_cases k <;> simp [singleBreakKnots] at hk ⊢⟩

/-- `BSpline.singleBreakKnots` has interior multiplicity `2 > 1` at `1 / 2`. -/
theorem not_hasInteriorMultLe_singleBreakKnots : ¬ HasInteriorMultLe singleBreakKnots 0 1 1 :=
  not_hasInteriorMultLe_of_pair ⟨by norm_num [singleBreakKnots], by norm_num [singleBreakKnots]⟩
    (k₁ := 2) (k₂ := 3) (by decide) rfl rfl

/-- `BSpline.singleBreakReducedKnots` is a clamped occurrence subsequence of
`BSpline.singleBreakKnots` on `[0, 1]`. -/
theorem isClampedSubseq_singleBreakReducedKnots :
    IsClampedSubseq (p := 1) (s := 2) (m := 3) singleBreakReducedKnots singleBreakKnots 0 1 :=
  ⟨⟨Fin.monotone_iff_le_succ.mpr fun i ↦ by
      fin_cases i <;> norm_num [singleBreakReducedKnots, singleBreakKnots, singleBreakSubseqIdx],
    fun k hk ↦ by fin_cases k <;>
      simp [singleBreakReducedKnots, singleBreakKnots, singleBreakSubseqIdx] at hk ⊢,
    by norm_num [singleBreakReducedKnots, singleBreakKnots, singleBreakSubseqIdx],
    by norm_num [singleBreakReducedKnots, singleBreakKnots, singleBreakSubseqIdx],
    fun k hk ↦ by fin_cases k <;>
      simp [singleBreakReducedKnots, singleBreakKnots, singleBreakSubseqIdx] at hk ⊢⟩,
    ⟨singleBreakSubseqIdx, Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> decide, rfl⟩⟩

/-- All-index condition $Q$ holds on `singleBreakKnots` and `interiorThreeSites` via
`singleBreakSubseqIdx`. -/
theorem hasAllIndexSubseqSW_singleBreak :
    HasAllIndexSubseqSW (p := 1) (m := 3) singleBreakKnots interiorThreeSites :=
  ⟨singleBreakSubseqIdx, Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> decide,
    fun i ↦ by
      fin_cases i <;> norm_num [singleBreakKnots, interiorThreeSites, singleBreakSubseqIdx]⟩

private lemma not_singleBreak_open_support_mid (k : Fin 4) :
    ¬ (singleBreakKnots ⟨k.1, by omega⟩ < interiorThreeSites 1 ∧
      interiorThreeSites 1 < singleBreakKnots ⟨k.1 + 2, by omega⟩) := by
  fin_cases k <;> norm_num [singleBreakKnots, interiorThreeSites]

/-- At the middle site `i = 1` (`t 1 = 1 / 2`), the strict shift set is empty, so its minimum does
not exist. -/
theorem strictShiftSet_singleBreak_one_eq_empty :
    strictShiftSet (p := 1) (m := 3) singleBreakKnots interiorThreeSites
      singleBreakSubseqIdx 1 = ∅ := by
  ext h; simp only [mem_strictShiftSet_iff, Finset.notMem_empty, iff_false]
  exact fun ⟨hle, hsw⟩ ↦ not_singleBreak_open_support_mid ⟨_, Nat.lt_succ_of_le hle⟩ hsw

/-- All-index column condition $R$ fails on `singleBreakKnots` and `interiorThreeSites`. -/
theorem not_hasAllIndexColumnSW_singleBreak :
    ¬ HasAllIndexColumnSW (p := 1) (m := 3) singleBreakKnots interiorThreeSites :=
  fun ⟨g, _, hsw⟩ ↦ not_singleBreak_open_support_mid (g 1) (hsw 1)

/-- Refutation of the intermediate equivalence $Q \iff R$ in the discontinuous setting. -/
theorem not_hasAllIndexSubseqSW_iff_hasAllIndexColumnSW_singleBreak :
    ¬ (HasAllIndexSubseqSW (p := 1) (m := 3) singleBreakKnots interiorThreeSites ↔
        HasAllIndexColumnSW (p := 1) (m := 3) singleBreakKnots interiorThreeSites) :=
  fun hiff ↦ not_hasAllIndexColumnSW_singleBreak (hiff.mp hasAllIndexSubseqSW_singleBreak)

/-- Exact $3 \times 4$ collocation matrix for `singleBreakKnots` and `interiorThreeSites`. -/
theorem finCollocationMatrix_singleBreak_eq :
    finCollocationMatrix (p := 1) (m := 3) singleBreakKnots interiorThreeSites =
      singleBreakCollocationMatrix := by
  have hu := isClampedFinKnot_singleBreakKnots
  ext j i; rw [finCollocationMatrix_apply, singleBreakCollocationMatrix_def]
  fin_cases j <;>
    (rw [finClampedBasis_one_of_lt hu i (by norm_num [interiorThreeSites])]
     fin_cases i <;> norm_num [linearBasisVal, singleBreakKnots, interiorThreeSites])

/-- The minor of `singleBreakCollocationMatrix` in columns `(0, 2, 3)` has determinant `1 / 4`. -/
theorem det_submatrix_singleBreakCollocationMatrix :
    ((finCollocationMatrix (p := 1) (m := 3) singleBreakKnots interiorThreeSites).submatrix
      id ![0, 2, 3]).det = 1 / 4 := by
  rw [finCollocationMatrix_singleBreak_eq, Matrix.det_fin_three]
  norm_num [singleBreakCollocationMatrix]

/-- Full row rank $P$ holds on `singleBreakKnots` and `interiorThreeSites`. -/
theorem hasFullRowRankCollocation_singleBreak :
    HasFullRowRankCollocation (p := 1) (m := 3) singleBreakKnots interiorThreeSites :=
  hasFullRowRankCollocation_of_submatrix_det_ne_zero ![0, 2, 3]
    (by rw [det_submatrix_singleBreakCollocationMatrix]; norm_num)

/-! #### Two-Breaks Discontinuous Example With Endpoints -/

/-- Two-breaks discontinuous linear knot vector `u = (0, 0, 1/3, 1/3, 2/3, 2/3, 1, 1)` (`p = 1`). -/
noncomputable def twoBreaksKnots : Fin 8 → ℝ := ![0, 0, 1 / 3, 1 / 3, 2 / 3, 2 / 3, 1, 1]
theorem twoBreaksKnots_def : twoBreaksKnots = ![0, 0, 1 / 3, 1 / 3, 2 / 3, 2 / 3, 1, 1] := rfl

/-- Endpoint-inclusive data sites `t = (0, 1/3, 1/2, 2/3, 1)` (`s = 4`) for the two-breaks test. -/
noncomputable def twoBreaksSites : Fin 5 → ℝ := ![0, 1 / 3, 1 / 2, 2 / 3, 1]
theorem twoBreaksSites_def : twoBreaksSites = ![0, 1 / 3, 1 / 2, 2 / 3, 1] := rfl

/-- Reduced knot vector `v = (0, 0, 1/3, 2/3, 2/3, 1, 1)` (`s = 4, p = 1`) deleting one `1 / 3`. -/
noncomputable def twoBreaksReducedKnots : Fin 7 → ℝ := ![0, 0, 1 / 3, 2 / 3, 2 / 3, 1, 1]
theorem twoBreaksReducedKnots_def :
    twoBreaksReducedKnots = ![0, 0, 1 / 3, 2 / 3, 2 / 3, 1, 1] := rfl

/-- Explicit $5 \times 6$ collocation matrix for the two-breaks example. -/
noncomputable def twoBreaksCollocationMatrix : Matrix (Fin 5) (Fin 6) ℝ :=
  Matrix.of ![![1, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0],
    ![0, 0, 1 / 2, 1 / 2, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1]]
theorem twoBreaksCollocationMatrix_def : twoBreaksCollocationMatrix =
  Matrix.of ![![1, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0],
    ![0, 0, 1 / 2, 1 / 2, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1]] := rfl

/-- `BSpline.twoBreaksKnots` is `(p + 1)`-clamped on `[0, 1]` for `p = 1, m = 5`. -/
theorem isClampedFinKnot_twoBreaksKnots :
    IsClampedFinKnot (p := 1) (m := 5) twoBreaksKnots 0 1 :=
  ⟨Fin.monotone_iff_le_succ.mpr fun i ↦ by fin_cases i <;> norm_num [twoBreaksKnots],
    fun k hk ↦ by fin_cases k <;> simp [twoBreaksKnots] at hk ⊢, by norm_num [twoBreaksKnots],
    by norm_num [twoBreaksKnots], fun k hk ↦ by fin_cases k <;> simp [twoBreaksKnots] at hk ⊢⟩

/-- `BSpline.twoBreaksKnots` has interior knots of multiplicity `2 > 1`. -/
theorem not_hasInteriorMultLe_twoBreaksKnots : ¬ HasInteriorMultLe twoBreaksKnots 0 1 1 :=
  not_hasInteriorMultLe_of_pair ⟨by norm_num [twoBreaksKnots], by norm_num [twoBreaksKnots]⟩
    (k₁ := 2) (k₂ := 3) (by decide) rfl rfl

/-- Evaluation of `BSpline.finCollocationMatrix` on `twoBreaksKnots` and `twoBreaksSites`. -/
theorem finCollocationMatrix_twoBreaks_eq :
    finCollocationMatrix (p := 1) (m := 5) twoBreaksKnots twoBreaksSites =
      twoBreaksCollocationMatrix :=
  finCollocationMatrix_eq_of_linear isClampedFinKnot_twoBreaksKnots rfl rfl
    (fun i ↦ by fin_cases i <;> rfl) (fun i ↦ by fin_cases i <;> rfl) fun j hj0 hjl ↦ by
      fin_cases j <;> [exact absurd rfl hj0; skip; skip; skip; exact absurd rfl hjl] <;>
        exact ⟨by norm_num [twoBreaksSites], fun i ↦ by fin_cases i <;>
          norm_num [linearBasisVal, twoBreaksKnots, twoBreaksSites, twoBreaksCollocationMatrix]⟩

/-- Explicit interpolating control vector `(y 0, 0, y 1, 2 * y 2 - y 1, y 3, y 4)` reproducing any
prescribed data `y : Fin 5 → ℝ` on the two-breaks example. -/
theorem mulVec_finCollocationMatrix_twoBreaks (y : Fin 5 → ℝ) :
    (finCollocationMatrix (p := 1) (m := 5) twoBreaksKnots twoBreaksSites).mulVec
      ![y 0, 0, y 1, 2 * y 2 - y 1, y 3, y 4] = y := by
  rw [finCollocationMatrix_twoBreaks_eq]; ext j
  fin_cases j <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, twoBreaksCollocationMatrix]; ring

/-- The minor of `twoBreaksCollocationMatrix` in columns `(0, 2, 3, 4, 5)` has det `1 / 2`. -/
theorem det_submatrix_twoBreaksCollocationMatrix :
    ((finCollocationMatrix (p := 1) (m := 5) twoBreaksKnots twoBreaksSites).submatrix
      id ![0, 2, 3, 4, 5]).det = 1 / 2 := by
  rw [finCollocationMatrix_twoBreaks_eq, det_fin_five_of_top_two_rows
    (fun j ↦ by fin_cases j <;> rfl) (fun j ↦ by fin_cases j <;> rfl), Matrix.det_fin_three]
  norm_num [twoBreaksCollocationMatrix]

/-- Full row rank $P$ holds on `twoBreaksKnots` and `twoBreaksSites`. -/
theorem hasFullRowRankCollocation_twoBreaks :
    HasFullRowRankCollocation (p := 1) (m := 5) twoBreaksKnots twoBreaksSites :=
  hasFullRowRankCollocation_of_submatrix_det_ne_zero ![0, 2, 3, 4, 5]
    (by rw [det_submatrix_twoBreaksCollocationMatrix]; norm_num)

/-- Necessity of interior multiplicity `≤ p`: $Q_{\mathrm{cl}}$ fails on `twoBreaksKnots` and
`twoBreaksSites`, since `i = 1` and `i = 3` force `1 / 3 < u (f 3) < 2 / 3`. -/
theorem not_hasClampedSubseqSW_twoBreaks :
    ¬ HasClampedSubseqSW (p := 1) (m := 5) twoBreaksKnots twoBreaksSites := by
  rintro ⟨f, _, _, hsw⟩
  have hnone : ∀ k : Fin 8, ¬ ((1 / 3 : ℝ) < twoBreaksKnots k ∧ twoBreaksKnots k < 2 / 3) :=
    fun k ↦ by fin_cases k <;> norm_num [twoBreaksKnots]
  exact hnone (f 3) ⟨(hsw 1 le_rfl (by decide)).2, (hsw 3 (by decide) (by decide)).1⟩

/-- `BSpline.twoBreaksReducedKnots` is a clamped occurrence subsequence of `BSpline.twoBreaksKnots`
on `[0, 1]`. -/
theorem isClampedSubseq_twoBreaksReducedKnots :
    IsClampedSubseq (p := 1) (s := 4) (m := 5) twoBreaksReducedKnots twoBreaksKnots 0 1 :=
  ⟨⟨Fin.monotone_iff_le_succ.mpr fun i ↦ by fin_cases i <;> norm_num [twoBreaksReducedKnots],
    fun k hk ↦ by fin_cases k <;> simp [twoBreaksReducedKnots] at hk ⊢,
    by norm_num [twoBreaksReducedKnots], by norm_num [twoBreaksReducedKnots],
    fun k hk ↦ by fin_cases k <;> simp [twoBreaksReducedKnots] at hk ⊢⟩,
    ⟨![0, 1, 2, 4, 5, 6, 7], Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> decide,
      by ext k; fin_cases k <;> simp [twoBreaksReducedKnots, twoBreaksKnots]⟩⟩

/-- `BSpline.twoBreaksReducedKnots` is an occurrence subsequence of `BSpline.twoBreaksKnots`. -/
theorem isOccurrenceSubseq_twoBreaksReducedKnots :
    IsOccurrenceSubseq twoBreaksReducedKnots twoBreaksKnots :=
  isClampedSubseq_twoBreaksReducedKnots.isOccurrenceSubseq

/-- Square collocation matrix of `BSpline.twoBreaksReducedKnots` at `BSpline.twoBreaksSites` has
determinant `1 / 2`. -/
theorem det_finCollocationMatrix_twoBreaksReduced :
    (finCollocationMatrix (p := 1) (m := 4) twoBreaksReducedKnots twoBreaksSites).det = 1 / 2 := by
  have heq : finCollocationMatrix (p := 1) (m := 4) twoBreaksReducedKnots twoBreaksSites =
      twoBreaksCollocationMatrix.submatrix id ![0, 2, 3, 4, 5] :=
    finCollocationMatrix_eq_of_linear isClampedSubseq_twoBreaksReducedKnots.isClampedFinKnot rfl rfl
      (fun i ↦ by fin_cases i <;> rfl) (fun i ↦ by fin_cases i <;> rfl) fun j hj0 hjl ↦ by
        fin_cases j <;> [exact absurd rfl hj0; skip; skip; skip; exact absurd rfl hjl] <;>
          exact ⟨by norm_num [twoBreaksSites], fun i ↦ by fin_cases i <;> norm_num [linearBasisVal,
            twoBreaksReducedKnots, twoBreaksSites, twoBreaksCollocationMatrix]⟩
  rw [heq, ← finCollocationMatrix_twoBreaks_eq]
  exact det_submatrix_twoBreaksCollocationMatrix

/-- Failure of the strict interior lower inequality at `i = 3` (`2 / 3 = v 3 ≮ t 3 = 2 / 3`). -/
theorem not_twoBreaksReducedKnots_three_lt_sites_three :
    ¬ twoBreaksReducedKnots 3 < twoBreaksSites 3 := by
  norm_num [twoBreaksReducedKnots, twoBreaksSites]

/-! ### 4. Membership Without Multiplicity Is Insufficient (Section 3.4) -/

/-- Quadratic clamped knot vector `u = (0, 0, 0, 1/10, 1/5, 1/2, 1, 1, 1)` (`p = 2, m = 5`). -/
noncomputable def membershipKnots : Fin 9 → ℝ := ![0, 0, 0, 1 / 10, 1 / 5, 1 / 2, 1, 1, 1]
theorem membershipKnots_def :
    membershipKnots = ![0, 0, 0, 1 / 10, 1 / 5, 1 / 2, 1, 1, 1] := rfl

/-- Data site vector `t = (0, 3/10, 2/5, 3/5, 7/10, 1)` (`s = 5`) for the membership example. -/
noncomputable def membershipSites : Fin 6 → ℝ := ![0, 3 / 10, 2 / 5, 3 / 5, 7 / 10, 1]
theorem membershipSites_def : membershipSites = ![0, 3 / 10, 2 / 5, 3 / 5, 7 / 10, 1] := rfl

/-- Candidate clamped quadratic knot vector `v = (0, 0, 0, 1/10, 1/2, 1/2, 1, 1, 1)` (`p = 2`)
using only values from `BSpline.membershipKnots` while repeating `1 / 2` twice. -/
noncomputable def membershipRepeatedKnots : Fin 9 → ℝ := ![0, 0, 0, 1 / 10, 1 / 2, 1 / 2, 1, 1, 1]
theorem membershipRepeatedKnots_def :
    membershipRepeatedKnots = ![0, 0, 0, 1 / 10, 1 / 2, 1 / 2, 1, 1, 1] := rfl

/-- `BSpline.membershipKnots` is `(p + 1)`-clamped on `[0, 1]` for `p = 2, m = 5`. -/
theorem isClampedFinKnot_membershipKnots :
    IsClampedFinKnot (p := 2) (m := 5) membershipKnots 0 1 :=
  ⟨Fin.monotone_iff_le_succ.mpr fun i ↦ by fin_cases i <;> norm_num [membershipKnots],
    fun k hk ↦ by fin_cases k <;> simp [membershipKnots] at hk ⊢, by norm_num [membershipKnots],
    by norm_num [membershipKnots], fun k hk ↦ by fin_cases k <;> simp [membershipKnots] at hk ⊢⟩

/-- Every interior knot of `BSpline.membershipKnots` in `(0, 1)` has multiplicity at most `2`. -/
theorem hasInteriorMultLe_membershipKnots : HasInteriorMultLe membershipKnots 0 1 2 :=
  hasInteriorMultLe_of_clamped_step isClampedFinKnot_membershipKnots fun i ↦ by
    fin_cases i <;> norm_num [membershipKnots]

/-- Strict monotonicity of `BSpline.membershipSites`. -/
theorem strictMono_membershipSites : StrictMono membershipSites :=
  Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> norm_num [membershipSites]

/-- Column `1` of the $6 \times 6$ collocation matrix for `BSpline.membershipKnots` and
`BSpline.membershipSites` vanishes identically because $N_{1,2}^{\mathbf U}(0) = 0$, the support of
$N_{1,2}^{\mathbf U}$ ends at $u_4 = 1 / 5 \le 3 / 10 \le t_j$ for `1 ≤ j ≤ 4`, and
$N_{1,2}^{\mathbf U}(1) = 0$. -/
theorem col_one_finCollocationMatrix_membership_eq_zero (j : Fin 6) :
    finCollocationMatrix (p := 2) (m := 5) membershipKnots membershipSites j 1 = 0 := by
  have hu := isClampedFinKnot_membershipKnots
  rw [finCollocationMatrix_apply]
  by_cases hj0 : j = 0
  · subst hj0; rw [show membershipSites 0 = 0 from rfl, finClampedBasis_left hu 1]; rfl
  · by_cases hj5 : j = Fin.last 5
    · subst hj5; rw [show membershipSites (Fin.last 5) = 1 from rfl, finClampedBasis_right hu 1]
      rfl
    · refine finClampedBasis_eq_zero_of_right_le hu 1 ?_ ?_ <;>
        (fin_cases j <;> [exact absurd rfl hj0; skip; skip; skip; skip; exact absurd rfl hj5] <;>
          norm_num [membershipKnots, membershipSites])

/-- Singularity (`det = 0`) of the square collocation matrix for `BSpline.membershipKnots`. -/
theorem det_finCollocationMatrix_membership_eq_zero :
    (finCollocationMatrix (p := 2) (m := 5) membershipKnots membershipSites).det = 0 :=
  Matrix.det_eq_zero_of_column_eq_zero 1 col_one_finCollocationMatrix_membership_eq_zero

/-- Failure of full row rank $P$ on `BSpline.membershipKnots` and `BSpline.membershipSites`. -/
theorem not_hasFullRowRankCollocation_membership :
    ¬ HasFullRowRankCollocation (p := 2) (m := 5) membershipKnots membershipSites := by
  rw [hasFullRowRankCollocation_iff]; intro hrank
  set A := finCollocationMatrix (p := 2) (m := 5) membershipKnots membershipSites
  let v : Fin 6 → ℝ := Pi.single 1 1
  have hv_mem : v ∈ LinearMap.ker A.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; ext j
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply, Finset.sum_eq_single 1
      (fun b _ hb ↦ by simp [v, Pi.single_eq_of_ne hb]) (fun h ↦ absurd (Finset.mem_univ 1) h)]
    simpa [v, A] using col_one_finCollocationMatrix_membership_eq_zero j
  have hv_ne : (⟨v, hv_mem⟩ : LinearMap.ker A.mulVecLin) ≠ 0 := fun h0 ↦ by
    have : v 1 = 0 := congr_fun (congrArg Subtype.val h0) 1; simp [v] at this
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker A.mulVecLin) :=
    Module.finrank_pos_iff.mpr ⟨⟨v, hv_mem⟩, 0, hv_ne⟩
  have hsum := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hsum
  change A.rank + Module.finrank ℝ (LinearMap.ker A.mulVecLin) = 6 at hsum
  omega

/-- `BSpline.membershipRepeatedKnots` is `(p + 1)`-clamped on `[0, 1]` for `p = 2, m = 5`. -/
theorem isClampedFinKnot_membershipRepeatedKnots :
    IsClampedFinKnot (p := 2) (m := 5) membershipRepeatedKnots 0 1 :=
  ⟨Fin.monotone_iff_le_succ.mpr fun i ↦ by fin_cases i <;> norm_num [membershipRepeatedKnots],
    fun k hk ↦ by fin_cases k <;> simp [membershipRepeatedKnots] at hk ⊢,
    by norm_num [membershipRepeatedKnots], by norm_num [membershipRepeatedKnots],
    fun k hk ↦ by fin_cases k <;> simp [membershipRepeatedKnots] at hk ⊢⟩

/-- Every interior knot of `BSpline.membershipRepeatedKnots` in `(0, 1)` has multiplicity `≤ 2`. -/
theorem hasInteriorMultLe_membershipRepeatedKnots :
    HasInteriorMultLe membershipRepeatedKnots 0 1 2 :=
  hasInteriorMultLe_of_clamped_step isClampedFinKnot_membershipRepeatedKnots fun i ↦ by
    fin_cases i <;> norm_num [membershipRepeatedKnots]

/-- Setwise value containment `Set.range membershipRepeatedKnots ⊆ Set.range membershipKnots`. -/
theorem range_membershipRepeatedKnots_subset :
    Set.range membershipRepeatedKnots ⊆ Set.range membershipKnots := by
  rintro _ ⟨k, rfl⟩; fin_cases k
  exacts [⟨0, rfl⟩, ⟨0, rfl⟩, ⟨0, rfl⟩, ⟨3, rfl⟩, ⟨5, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩, ⟨6, rfl⟩, ⟨6, rfl⟩]

/-- `BSpline.membershipRepeatedKnots` satisfies all four interior Schoenberg–Whitney inequalities
`v i < t i < v (i + 3)` (`1 ≤ i < 5`) for `BSpline.membershipSites`. -/
theorem membershipRepeatedKnots_interior_sw (i : Fin 6) (hi1 : 1 ≤ i.1) (hi5 : i.1 < 5) :
    membershipRepeatedKnots ⟨i.1, by omega⟩ < membershipSites i ∧
      membershipSites i < membershipRepeatedKnots ⟨i.1 + 3, by omega⟩ := by
  fin_cases i <;> simp [membershipRepeatedKnots, membershipSites] at hi1 hi5 ⊢ <;> norm_num

/-- Knot value `1 / 2` has multiplicity `2` in `BSpline.membershipRepeatedKnots`. -/
theorem finKnotMult_membershipRepeatedKnots_half :
    finKnotMult membershipRepeatedKnots (1 / 2) = 2 := by
  have heq : (Finset.univ.filter fun k : Fin 9 ↦ membershipRepeatedKnots k = 1 / 2) = {4, 5} := by
    ext k; fin_cases k <;> norm_num [membershipRepeatedKnots]
  rw [finKnotMult_apply, heq]; decide

/-- Knot value `1 / 2` has multiplicity `1` in `BSpline.membershipKnots`. -/
theorem finKnotMult_membershipKnots_half :
    finKnotMult membershipKnots (1 / 2) = 1 := by
  have heq : (Finset.univ.filter fun k : Fin 9 ↦ membershipKnots k = 1 / 2) = {5} := by
    ext k; fin_cases k <;> norm_num [membershipKnots]
  rw [finKnotMult_apply, heq]; decide

/-- `BSpline.membershipRepeatedKnots` is not an occurrence subsequence of `BSpline.membershipKnots`
because `1 / 2` occurs twice in `membershipRepeatedKnots` and only once in `membershipKnots`. -/
theorem not_isOccurrenceSubseq_membershipRepeatedKnots :
    ¬ IsOccurrenceSubseq membershipRepeatedKnots membershipKnots := fun hocc ↦ by
  have hle := hocc.finKnotMult_le (1 / 2)
  rw [finKnotMult_membershipRepeatedKnots_half, finKnotMult_membershipKnots_half] at hle
  omega

/-- **Sufficiency counterexample under set membership without multiplicity**:
`membershipRepeatedKnots` is clamped on `[0, 1]` with interior multiplicity `≤ 2`, takes all its
values in `Set.range membershipKnots`, and satisfies all interior Schoenberg–Whitney inequalities
for `membershipSites`, yet `membershipRepeatedKnots` is not an occurrence subsequence of
`membershipKnots` and `finCollocationMatrix membershipKnots membershipSites` is singular. -/
theorem membership_without_multiplicity_counterexample :
    IsClampedFinKnot (p := 2) (m := 5) membershipKnots 0 1 ∧
      HasInteriorMultLe membershipKnots 0 1 2 ∧
      IsClampedFinKnot (p := 2) (m := 5) membershipRepeatedKnots 0 1 ∧
      HasInteriorMultLe membershipRepeatedKnots 0 1 2 ∧
      Set.range membershipRepeatedKnots ⊆ Set.range membershipKnots ∧
      (∀ i : Fin 6, 1 ≤ i.1 → i.1 < 5 →
        membershipRepeatedKnots ⟨i.1, by omega⟩ < membershipSites i ∧
          membershipSites i < membershipRepeatedKnots ⟨i.1 + 3, by omega⟩) ∧
      ¬ IsOccurrenceSubseq membershipRepeatedKnots membershipKnots ∧
      ¬ HasFullRowRankCollocation (p := 2) (m := 5) membershipKnots membershipSites :=
  ⟨isClampedFinKnot_membershipKnots, hasInteriorMultLe_membershipKnots,
    isClampedFinKnot_membershipRepeatedKnots, hasInteriorMultLe_membershipRepeatedKnots,
    range_membershipRepeatedKnots_subset, membershipRepeatedKnots_interior_sw,
    not_isOccurrenceSubseq_membershipRepeatedKnots, not_hasFullRowRankCollocation_membership⟩

end Papers.arxiv_2610_24425

end
