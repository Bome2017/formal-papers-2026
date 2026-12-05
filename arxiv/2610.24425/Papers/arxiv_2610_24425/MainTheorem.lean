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

public import Papers.arxiv_2610_24425.Preliminaries
public import Papers.arxiv_2610_24425.Revisited

import PaperLib.NumericalAnalysis.Approximation.SchoenbergWhitney

/-!
# The Rectangular Schoenberg–Whitney Theorem for Clamped B-Splines

Corrected statement and non-recursive proof of the rectangular Schoenberg–Whitney full-row-rank
characterization for continuous clamped B-splines from Shutao Tang and Zixuan Zhao,
*"A note on the rectangular Schoenberg-Whitney theorem for clamped B-splines"*,
`arXiv:2610.24425v1` (Sections 4 and 5).

1. **Support positivity, interior endpoint vanishing, and Kronecker-delta endpoints**:
open-support characterization on $(0, 1)$, boundary evaluations at
   $0$ and $1$ (`Papers.arxiv_2610_24425.clamped_support_and_endpoints_unit`), vanishing at
   interior support endpoints (`finClampedBasis_eq_zero_of_interior_support_endpoint`), and
   equivalence between the interior Schoenberg–Whitney inequalities and positive collocation
   diagonal on a reduced knot vector (`clampedSubseq_schoenbergWhitney_iff_pos_diag`,
   `deletedInteriorKnots_schoenbergWhitney_iff_pos_diag`).
2. **Sufficiency via spline-space inclusion and knot insertion**: full row
   rank $\mathrm{rank}(\mathbf{A}) = s + 1$ from any clamped occurrence subsequence (or interior
   knot deletion) satisfying the Schoenberg–Whitney condition, via square nonsingularity of
   $\bar{\mathbf{A}}$ and the Böhm transition factorization
   $\bar{\mathbf{A}} = \mathbf{A}\mathbf{C}$
   (`rank_finCollocationMatrix_eq_of_isClampedSubseq_sw`,
   `rank_finCollocationMatrix_eq_of_isDeletedInteriorKnots_sw`).
3. **Necessity Part (1) — Independent column selection and minor interlacing**:
   extraction of a strictly increasing column tuple yielding a nonsingular $(s + 1) \times (s + 1)$
   submatrix (`exists_nonsingular_column_submatrix_of_rank_eq`), boundary column pinning
   $i_0 = 0$ and $i_s = m$ (`column_submatrix_endpoints`), and strict interior interlacing
   $u_{i_k} < t_k < u_{i_k + p + 1}$ (`column_submatrix_endpoints_and_interlacing`).
4. **Necessity Part (2) — Reduced knot construction**: the explicit
   reduced knot vector `constructedReducedKnots` and strictly increasing occurrence-index map
   `constructedSubseqIdx`, their clamped subsequence and interior-deletion properties, and
   verification of the Schoenberg–Whitney inequalities
   (`constructedReducedKnots_schoenbergWhitney`).
5. **Corrected Rectangular Schoenberg–Whitney Theorem**:
   the main equivalence `rank_finCollocationMatrix_eq_iff_exists_deletedInteriorKnots`, its
   positive-diagonal form `rank_finCollocationMatrix_eq_iff_exists_deletedInteriorKnots_pos_diag`,
   spline-space and Euclidean curve interpolation corollaries, unified six-way `List.TFAE`
   equivalence `rectangular_schoenbergWhitney_tfae`, and hypothesis-sharpness summaries.
6. **General interval $[a, b]$, simple interior knots in lofting, and cubic witness**: positive
   affine reparametrization to any $[a, b]$ with $a < b$
   (`rank_finCollocationMatrix_eq_iff_exists_clampedSubseq_Icc`), automatic interior multiplicity
   bound for simple interior knots (`hasInteriorMultLe_of_strictMono_interior`,
   `rank_finCollocationMatrix_eq_iff_of_simple_interior_knots`), and a concrete cubic rectangular
   witness (`p = 3, s = 5, m = 7`, `exists_cubic_rectangular_schoenbergWhitney_witness`).

## Main declarations

* `Papers.arxiv_2610_24425.clamped_support_and_endpoints_unit`,
  `Papers.arxiv_2610_24425.finClampedBasis_eq_zero_of_interior_support_endpoint`,
  `Papers.arxiv_2610_24425.clampedSubseq_schoenbergWhitney_iff_pos_diag`,
  `Papers.arxiv_2610_24425.deletedInteriorKnots_schoenbergWhitney_iff_pos_diag`
* `Papers.arxiv_2610_24425.rank_finCollocationMatrix_eq_of_isClampedSubseq_sw`,
  `Papers.arxiv_2610_24425.rank_finCollocationMatrix_eq_of_isDeletedInteriorKnots_sw`
* `Papers.arxiv_2610_24425.exists_nonsingular_column_submatrix_of_rank_eq`,
  `Papers.arxiv_2610_24425.column_submatrix_endpoints`,
  `Papers.arxiv_2610_24425.column_submatrix_endpoints_and_interlacing`
* `Papers.arxiv_2610_24425.constructedReducedKnots`,
  `Papers.arxiv_2610_24425.constructedSubseqIdx`,
  `Papers.arxiv_2610_24425.strictMono_constructedSubseqIdx`,
  `Papers.arxiv_2610_24425.constructedReducedKnots_eq_comp`,
  `Papers.arxiv_2610_24425.isClampedSubseq_constructedReducedKnots`,
  `Papers.arxiv_2610_24425.isDeletedInteriorKnots_constructedReducedKnots`,
  `Papers.arxiv_2610_24425.hasInteriorMultLe_constructedReducedKnots`,
  `Papers.arxiv_2610_24425.constructedReducedKnots_schoenbergWhitney`
* `Papers.arxiv_2610_24425.rank_finCollocationMatrix_eq_iff_exists_deletedInteriorKnots`,
  `Papers.arxiv_2610_24425.rank_finCollocationMatrix_eq_iff_exists_deletedInteriorKnots_pos_diag`,
  `Papers.arxiv_2610_24425.rank_finCollocationMatrix_eq_iff_hasClampedSubseqSW`,
  `Papers.arxiv_2610_24425.rank_finCollocationMatrix_eq_iff_hasClampedColumnSW`,
  `Papers.arxiv_2610_24425.rectangular_schoenbergWhitney_tfae`,
  `forall_exists_finClampedSplineSpace_interp_iff_exists_deletedInteriorKnots`,
  `forall_exists_finClampedCurve_interp_iff_exists_deletedInteriorKnots`
* `Papers.arxiv_2610_24425.rank_finCollocationMatrix_eq_iff_exists_clampedSubseq_Icc`,
  `Papers.arxiv_2610_24425.hasInteriorMultLe_one_of_strictMono_interior`,
  `Papers.arxiv_2610_24425.hasInteriorMultLe_of_strictMono_interior`,
  `Papers.arxiv_2610_24425.rank_finCollocationMatrix_eq_iff_of_simple_interior_knots`,
  `Papers.arxiv_2610_24425.exists_cubic_rectangular_schoenbergWhitney_witness`

## Source correspondence

`main.tex` (`arXiv:2610.24425v1`):
* Section 4, Theorem 1:
  `rank_finCollocationMatrix_eq_iff_exists_deletedInteriorKnots`,
  `deletedInteriorKnots_schoenbergWhitney_iff_pos_diag`,
  `rank_finCollocationMatrix_eq_iff_exists_deletedInteriorKnots_pos_diag`,
  `rectangular_schoenbergWhitney_tfae`,
  `forall_exists_finClampedSplineSpace_interp_iff_exists_deletedInteriorKnots`,
  `forall_exists_finClampedCurve_interp_iff_exists_deletedInteriorKnots`,
  `essentiality_of_interior_multiplicity_bound`,
  `essentiality_of_occurrence_subsequence`.
* Section 4, general-interval and lofting remarks:
  `rank_finCollocationMatrix_eq_iff_exists_clampedSubseq_Icc`,
  `hasInteriorMultLe_one_of_strictMono_interior`,
  `hasInteriorMultLe_of_strictMono_interior`,
  `rank_finCollocationMatrix_eq_iff_of_simple_interior_knots`.
* Section 5, Equation:
  `clamped_support_and_endpoints_unit`,
  `finClampedBasis_eq_zero_of_interior_support_endpoint`.
* Section 5, Sufficiency:
  `rank_finCollocationMatrix_eq_of_isClampedSubseq_sw`,
  `rank_finCollocationMatrix_eq_of_isDeletedInteriorKnots_sw`.
* Section 5, Necessity Part (1):
  `exists_nonsingular_column_submatrix_of_rank_eq`,
  `column_submatrix_endpoints`,
  `column_submatrix_endpoints_and_interlacing`.
* Section 5, Necessity Part (2):
  `constructedReducedKnots`, `constructedSubseqIdx`,
  `strictMono_constructedSubseqIdx`, `constructedReducedKnots_eq_comp`,
  `isClampedSubseq_constructedReducedKnots`,
  `isDeletedInteriorKnots_constructedReducedKnots`,
  `hasInteriorMultLe_constructedReducedKnots`,
  `constructedReducedKnots_schoenbergWhitney`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_24425

open BSpline

/-! ### 1. Support Positivity, Interior Support Endpoints, and Diagonal Positivity -/

/-- Support positivity on `(0, 1)` and Kronecker-delta endpoint evaluations at `0` and `1` for
continuous clamped B-splines (`1 ≤ p`, `IsClampedFinKnot u 0 1`, `HasInteriorMultLe u 0 1 p`). -/
theorem clamped_support_and_endpoints_unit {p m : ℕ} (hp : 1 ≤ p)
    {u : Fin (m + p + 2) → ℝ} (hu : IsClampedFinKnot u 0 1)
    (hmult : HasInteriorMultLe u 0 1 p) (i : Fin (m + 1)) :
    (∀ x : ℝ, 0 < x ∧ x < 1 →
      (0 < finClampedBasis u i x ↔
        u ⟨i.1, by omega⟩ < x ∧ x < u ⟨i.1 + p + 1, by omega⟩)) ∧
    finClampedBasis u i 0 = (if i = 0 then 1 else 0) ∧
    finClampedBasis u i 1 = (if i = Fin.last m then 1 else 0) :=
  ⟨fun _ hx ↦ finClampedBasis_pos_iff_of_mem_Ioo hu hp hmult hx i,
    finClampedBasis_eval_zero_eq_kronecker hu i,
    finClampedBasis_eval_one_eq_kronecker hu i⟩

/-- In the continuous clamped setting (`1 ≤ p`, `HasInteriorMultLe u 0 1 p`), a B-spline basis
function `finClampedBasis u i` vanishes at any support endpoint `u i` or `u (i + p + 1)` that lies
in the open interval `Set.Ioo 0 1`. -/
theorem finClampedBasis_eq_zero_of_interior_support_endpoint {p m : ℕ} (hp : 1 ≤ p)
    {u : Fin (m + p + 2) → ℝ} (hu : IsClampedFinKnot u 0 1)
    (hmult : HasInteriorMultLe u 0 1 p) (i : Fin (m + 1)) :
    (u ⟨i.1, by omega⟩ ∈ Set.Ioo 0 1 → finClampedBasis u i (u ⟨i.1, by omega⟩) = 0) ∧
    (u ⟨i.1 + p + 1, by omega⟩ ∈ Set.Ioo 0 1 →
      finClampedBasis u i (u ⟨i.1 + p + 1, by omega⟩) = 0) := by
  refine ⟨fun hmem ↦ ?_, fun hmem ↦ finClampedBasis_eq_zero_of_right_le hu i le_rfl hmem.2⟩
  have hnot_pos : ¬ 0 < finClampedBasis u i (u ⟨i.1, by omega⟩) := by
    rw [finClampedBasis_pos_iff_of_mem_Ioo hu hp hmult hmem i]; exact fun h ↦ lt_irrefl _ h.1
  exact le_antisymm (le_of_not_gt hnot_pos) (finClampedBasis_nonneg hu i _)

/-- For a clamped occurrence subsequence `v` of `u` on `[0, 1]` under `1 ≤ p` and
`HasInteriorMultLe u 0 1 p`, the interior Schoenberg–Whitney inequalities hold at unit-interval
data sites `t` iff every diagonal entry `finClampedBasis v i (t i)` (`i : Fin (s + 1)`) is
strictly positive. -/
theorem clampedSubseq_schoenbergWhitney_iff_pos_diag {p s m : ℕ} (hp : 1 ≤ p)
    {t : Fin (s + 1) → ℝ} (ht_mono : StrictMono t) (ht0 : t 0 = 0)
    (hts : t (Fin.last s) = 1) {u : Fin (m + p + 2) → ℝ}
    (hmult : HasInteriorMultLe u 0 1 p) {v : Fin (s + p + 2) → ℝ}
    (hv : IsClampedSubseq v u 0 1) :
    (∀ i : Fin (s + 1), 1 ≤ i.1 → i.1 < s →
      v ⟨i.1, by omega⟩ < t i ∧ t i < v ⟨i.1 + p + 1, by omega⟩) ↔
      ∀ i : Fin (s + 1), 0 < finClampedBasis v i (t i) := by
  have hv_cl := hv.isClampedFinKnot
  have hv_mult := hv.hasInteriorMultLe hmult
  rw [← isUnit_finCollocationMatrix_iff_schoenbergWhitney hp hv_cl hv_mult ht_mono ht0 hts,
    isUnit_finCollocationMatrix_iff_pos_diag hp hv_cl hv_mult ht_mono ht0 hts]

/-- Equivalence between the interior Schoenberg–Whitney inequalities `v_i < t_i < v_{i+p+1}`
(`1 ≤ i < s`) and strict positivity of all diagonal basis values `0 < finClampedBasis v i (t i)`
(`0 ≤ i ≤ s`) for a reduced knot vector `IsDeletedInteriorKnots v u`. -/
theorem deletedInteriorKnots_schoenbergWhitney_iff_pos_diag
    {p s m : ℕ} (hp : 1 ≤ p) (hps : p ≤ s) (hsm : s ≤ m)
    {t : Fin (s + 1) → ℝ} (ht_mono : StrictMono t) (ht0 : t 0 = 0)
    (hts : t (Fin.last s) = 1)
    {u : Fin (m + p + 2) → ℝ} (hu : IsClampedFinKnot u 0 1)
    (hmult : HasInteriorMultLe u 0 1 p)
    {v : Fin (s + p + 2) → ℝ} (hv : IsDeletedInteriorKnots v u) :
    (∀ i : Fin (s + 1), 1 ≤ i.1 → i.1 < s →
      v ⟨i.1, by omega⟩ < t i ∧ t i < v ⟨i.1 + p + 1, by omega⟩) ↔
      ∀ i : Fin (s + 1), 0 < finClampedBasis v i (t i) :=
  clampedSubseq_schoenbergWhitney_iff_pos_diag hp ht_mono ht0 hts hmult
    ((isDeletedInteriorKnots_iff_isClampedSubseq hps hsm hu).mp hv)

/-! ### 2. Sufficiency via Spline-Space Inclusion and Knot Insertion -/

/-- **Sufficiency for clamped occurrence subsequences**: if `v : Fin (s + p + 2) → ℝ` is a clamped
occurrence subsequence of `u` on `[0, 1]` satisfying the interior Schoenberg–Whitney inequalities
for `0 = t 0 < ... < t s = 1`, then `(finCollocationMatrix u t).rank = s + 1`. -/
theorem rank_finCollocationMatrix_eq_of_isClampedSubseq_sw {p s m : ℕ} (hp : 1 ≤ p)
    {t : Fin (s + 1) → ℝ} (ht_mono : StrictMono t) (ht0 : t 0 = 0)
    (hts : t (Fin.last s) = 1) {u : Fin (m + p + 2) → ℝ}
    (hu : IsClampedFinKnot u 0 1) (hmult : HasInteriorMultLe u 0 1 p)
    {v : Fin (s + p + 2) → ℝ} (hv : IsClampedSubseq v u 0 1)
    (hsw : ∀ i : Fin (s + 1), 1 ≤ i.1 → i.1 < s →
      v ⟨i.1, by omega⟩ < t i ∧ t i < v ⟨i.1 + p + 1, by omega⟩) :
    (finCollocationMatrix u t).rank = s + 1 := by
  have hv_unit : IsUnit (finCollocationMatrix v t) :=
    (isUnit_finCollocationMatrix_iff_schoenbergWhitney hp hv.isClampedFinKnot
      (hv.hasInteriorMultLe hmult) ht_mono ht0 hts).mpr hsw
  have hv_rank : (finCollocationMatrix v t).rank = s + 1 := by
    rw [Matrix.rank_of_isUnit (finCollocationMatrix v t) hv_unit, Fintype.card_fin]
  obtain ⟨C, _, hfac⟩ := finCollocationMatrix_eq_mul_of_isClampedSubseq hu hv t
  refine le_antisymm (rank_finCollocationMatrix_le u t) ?_
  calc s + 1 = (finCollocationMatrix v t).rank := hv_rank.symm
    _ = (finCollocationMatrix u t * C).rank := by rw [hfac]
    _ ≤ (finCollocationMatrix u t).rank := Matrix.rank_mul_le_left _ C

/-- **Sufficiency for reduced knot vectors (`IsDeletedInteriorKnots`)**: if `v` is obtained from
`u` by deleting `m - s` interior knot occurrences and satisfies the interior Schoenberg–Whitney
inequalities at `t`, then `(finCollocationMatrix u t).rank = s + 1`. -/
theorem rank_finCollocationMatrix_eq_of_isDeletedInteriorKnots_sw {p s m : ℕ} (hp : 1 ≤ p)
    {t : Fin (s + 1) → ℝ} (ht_mono : StrictMono t) (ht0 : t 0 = 0)
    (hts : t (Fin.last s) = 1) {u : Fin (m + p + 2) → ℝ}
    (hu : IsClampedFinKnot u 0 1) (hmult : HasInteriorMultLe u 0 1 p)
    {v : Fin (s + p + 2) → ℝ} (hv : IsDeletedInteriorKnots v u)
    (hsw : ∀ i : Fin (s + 1), 1 ≤ i.1 → i.1 < s →
      v ⟨i.1, by omega⟩ < t i ∧ t i < v ⟨i.1 + p + 1, by omega⟩) :
    (finCollocationMatrix u t).rank = s + 1 :=
  rank_finCollocationMatrix_eq_of_isClampedSubseq_sw hp ht_mono ht0 hts hu hmult
    ((isDeletedInteriorKnots_iff_isClampedSubseq hv.le_degree hv.le_knots hu).mp hv) hsw

/-! ### 3. Necessity Part (1): Independent Column Selection and Minor Interlacing -/

/-- If `finCollocationMatrix u t` has full row rank `s + 1`, there exist strictly increasing column
indices `colIdx : Fin (s + 1) → Fin (m + 1)` such that the square `(s + 1) × (s + 1)` submatrix
`(finCollocationMatrix u t).submatrix id colIdx` is nonsingular (`IsUnit`). -/
theorem exists_nonsingular_column_submatrix_of_rank_eq {p m s : ℕ}
    (u : Fin (m + p + 2) → ℝ) (t : Fin (s + 1) → ℝ)
    (hrank : (finCollocationMatrix u t).rank = s + 1) :
    ∃ colIdx : Fin (s + 1) → Fin (m + 1),
      StrictMono colIdx ∧ IsUnit ((finCollocationMatrix u t).submatrix id colIdx) := by
  classical
  set A := finCollocationMatrix u t
  obtain ⟨κ, a, _, hspan, hli⟩ := exists_linearIndependent' ℝ A.col
  let S : Finset (Fin (m + 1)) := Finset.univ.filter fun c ↦ c ∈ Set.range a
  choose idx hidx using fun c : S ↦ (Finset.mem_filter.mp c.2).2
  have hidx_inj : Function.Injective idx := fun c₁ c₂ heq ↦
    Subtype.ext (by rw [← hidx c₁, ← hidx c₂, heq])
  have hli_S : LinearIndependent ℝ (fun c : S ↦ A.col c.1) := by
    convert hli.comp idx hidx_inj using 1; ext c; simp [hidx c]
  have hrange_S : Set.range (fun c : S ↦ A.col c.1) = Set.range (A.col ∘ a) := by
    ext v; exact ⟨fun ⟨c, hc⟩ ↦ ⟨idx c, by simpa [hidx c] using hc⟩,
      fun ⟨x, hx⟩ ↦ ⟨⟨a x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, rfl⟩⟩⟩, hx⟩⟩
  have hScard : S.card = s + 1 := by
    have hfin := finrank_span_eq_card hli_S
    rw [Fintype.card_coe, hrange_S, hspan, ← A.rank_eq_finrank_span_cols, hrank] at hfin
    exact hfin.symm
  let colIdx : Fin (s + 1) → Fin (m + 1) := S.orderEmbOfFin hScard
  have hcol_mono : StrictMono colIdx := (S.orderEmbOfFin hScard).strictMono
  let embS : Fin (s + 1) → S := fun k ↦ ⟨colIdx k, Finset.orderEmbOfFin_mem S hScard k⟩
  have hembS_inj : Function.Injective embS := fun _ _ heq ↦
    hcol_mono.injective (congrArg Subtype.val heq)
  have hli_sub : LinearIndependent ℝ (A.submatrix id colIdx).col := by
    convert hli_S.comp embS hembS_inj using 1; ext k r; rfl
  have hrank_sub : (A.submatrix id colIdx).rank = Fintype.card (Fin (s + 1)) :=
    Matrix.vecMul_surjective_iff_rank_eq_card.mp hli_sub.vecMul_surjective
  exact ⟨colIdx, hcol_mono, Matrix.mulVec_surjective_iff_isUnit.mp
    (Matrix.mulVec_surjective_iff_rank_eq_card.mpr hrank_sub)⟩

/-- Boundary column pinning for nonsingular collocation submatrices: because rows `0` and
`Fin.last s` of `finCollocationMatrix u t` are the first and last coordinate vectors, any strictly
increasing nonsingular column selection satisfies `colIdx 0 = 0` and
`colIdx (Fin.last s) = Fin.last m`. -/
theorem column_submatrix_endpoints {p m s : ℕ} {u : Fin (m + p + 2) → ℝ}
    (hu : IsClampedFinKnot u 0 1) {t : Fin (s + 1) → ℝ} (ht0 : t 0 = 0)
    (hts : t (Fin.last s) = 1) {colIdx : Fin (s + 1) → Fin (m + 1)}
    (hcol : StrictMono colIdx)
    (hunit : IsUnit ((finCollocationMatrix u t).submatrix id colIdx)) :
    colIdx 0 = 0 ∧ colIdx (Fin.last s) = Fin.last m := by
  have hdet_ne : ((finCollocationMatrix u t).submatrix id colIdx).det ≠ 0 :=
    ((finCollocationMatrix u t).submatrix id colIdx).isUnit_iff_isUnit_det.mp hunit |>.ne_zero
  exact ⟨by by_contra h0
            exact hdet_ne (det_submatrix_finCollocationMatrix_eq_zero_of_first_ne hu ht0 hcol h0),
    by by_contra hs
       exact hdet_ne (det_submatrix_finCollocationMatrix_eq_zero_of_last_ne hu hts hcol hs)⟩

/-- **Endpoint pinning and interior knot interlacing for nonsingular column submatrices**: if
`(finCollocationMatrix u t).submatrix id colIdx` is nonsingular with `StrictMono colIdx` on a
continuous clamped knot vector (`1 ≤ p`, `IsClampedFinKnot u 0 1`, `HasInteriorMultLe u 0 1 p`) and
unit-interval data sites `0 = t 0 < ... < t s = 1`, then `colIdx 0 = 0`,
`colIdx (Fin.last s) = Fin.last m`, and `u (colIdx k) < t k < u (colIdx k + p + 1)` for every
interior index `1 ≤ k < s`. -/
theorem column_submatrix_endpoints_and_interlacing {p m s : ℕ} (hp : 1 ≤ p)
    {u : Fin (m + p + 2) → ℝ} (hu : IsClampedFinKnot u 0 1)
    (hmult : HasInteriorMultLe u 0 1 p) {t : Fin (s + 1) → ℝ}
    (ht_mono : StrictMono t) (ht0 : t 0 = 0) (hts : t (Fin.last s) = 1)
    {colIdx : Fin (s + 1) → Fin (m + 1)} (hcol : StrictMono colIdx)
    (hunit : IsUnit ((finCollocationMatrix u t).submatrix id colIdx)) :
    colIdx 0 = 0 ∧ colIdx (Fin.last s) = Fin.last m ∧
      ∀ k : Fin (s + 1), 1 ≤ k.1 → k.1 < s →
        u ⟨(colIdx k).1, by omega⟩ < t k ∧ t k < u ⟨(colIdx k).1 + p + 1, by omega⟩ := by
  obtain ⟨h0, hs⟩ := column_submatrix_endpoints hu ht0 hts hcol hunit
  have hdet_ne : ((finCollocationMatrix u t).submatrix id colIdx).det ≠ 0 :=
    ((finCollocationMatrix u t).submatrix id colIdx).isUnit_iff_isUnit_det.mp hunit |>.ne_zero
  refine ⟨h0, hs, fun k hk1 hks ↦ ⟨?_, ?_⟩⟩
  · by_contra hnot_lt
    exact hdet_ne (det_submatrix_finCollocationMatrix_eq_zero_of_le_knot hp hu hmult ht_mono ht0
      hts hcol hk1 hks (le_of_not_gt hnot_lt))
  · by_contra hnot_lt
    exact hdet_ne (det_submatrix_finCollocationMatrix_eq_zero_of_knot_le hu ht_mono hts hcol hks
      (le_of_not_gt hnot_lt))

/-! ### 4. Necessity Part (2): Reduced Knot Vector Construction -/

/-- Reduced clamped knot vector $\bar{\mathbf{U}} = (\bar u_0, \dots, \bar u_{s+p+1})$ constructed
from `u : Fin (m + p + 2) → ℝ` and column indices `colIdx : Fin (s + 1) → Fin (m + 1)` by clamping
`0 ≤ k ≤ p` to `0`, selecting `u (colIdx k)` for `p + 1 ≤ k ≤ s`, and clamping `s + 1 ≤ k` to `1`.
-/
def constructedReducedKnots {p s m : ℕ} (u : Fin (m + p + 2) → ℝ)
    (colIdx : Fin (s + 1) → Fin (m + 1)) (k : Fin (s + p + 2)) : ℝ :=
  if k.1 ≤ p then 0
  else if hk : k.1 ≤ s then
    u ⟨(colIdx ⟨k.1, Nat.lt_succ_of_le hk⟩).1,
      by have := (colIdx ⟨k.1, Nat.lt_succ_of_le hk⟩).isLt; omega⟩
  else 1

theorem constructedReducedKnots_def {p s m : ℕ} (u : Fin (m + p + 2) → ℝ)
    (colIdx : Fin (s + 1) → Fin (m + 1)) (k : Fin (s + p + 2)) :
    constructedReducedKnots u colIdx k =
      if k.1 ≤ p then 0
      else if hk : k.1 ≤ s then
        u ⟨(colIdx ⟨k.1, Nat.lt_succ_of_le hk⟩).1,
          by have := (colIdx ⟨k.1, Nat.lt_succ_of_le hk⟩).isLt; omega⟩
      else 1 := rfl

/-- Left-clamped evaluation `constructedReducedKnots u colIdx k = 0` for `k.1 ≤ p`. -/
theorem constructedReducedKnots_of_le_p {p s m : ℕ} (u : Fin (m + p + 2) → ℝ)
    (colIdx : Fin (s + 1) → Fin (m + 1)) {k : Fin (s + p + 2)} (hk : k.1 ≤ p) :
    constructedReducedKnots u colIdx k = 0 := by
  rw [constructedReducedKnots_def, ite_eq_left hk]

/-- Interior-knot evaluation `constructedReducedKnots u colIdx k = u (colIdx k)` for
`p + 1 ≤ k.1 ≤ s`. -/
theorem constructedReducedKnots_of_interior {p s m : ℕ} (u : Fin (m + p + 2) → ℝ)
    (colIdx : Fin (s + 1) → Fin (m + 1)) {k : Fin (s + p + 2)} (hk1 : p + 1 ≤ k.1)
    (hk2 : k.1 ≤ s) :
    constructedReducedKnots u colIdx k =
      u ⟨(colIdx ⟨k.1, Nat.lt_succ_of_le hk2⟩).1,
        by have := (colIdx ⟨k.1, Nat.lt_succ_of_le hk2⟩).isLt; omega⟩ := by
  rw [constructedReducedKnots_def, ite_eq_right (by omega), dite_eq_left hk2]

/-- Right-clamped evaluation `constructedReducedKnots u colIdx k = 1` when `p ≤ s` and
`s + 1 ≤ k.1`. -/
theorem constructedReducedKnots_of_gt_s {p s m : ℕ} (hps : p ≤ s) (u : Fin (m + p + 2) → ℝ)
    (colIdx : Fin (s + 1) → Fin (m + 1)) {k : Fin (s + p + 2)} (hk : s + 1 ≤ k.1) :
    constructedReducedKnots u colIdx k = 1 := by
  rw [constructedReducedKnots_def, ite_eq_right (not_le.mpr (Nat.lt_of_le_of_lt hps hk)),
    dite_eq_right (not_le.mpr hk)]

/-- Strictly increasing knot-occurrence index map `Fin (s + p + 2) → Fin (m + p + 2)` realizing
`BSpline.constructedReducedKnots` as an occurrence subsequence of `u`: maps `0 ≤ k ≤ p` to `k`,
`p + 1 ≤ k ≤ s` to `colIdx k`, and `s + 1 + r` to `m + 1 + r`. -/
def constructedSubseqIdx {p s m : ℕ} (colIdx : Fin (s + 1) → Fin (m + 1))
    (k : Fin (s + p + 2)) : Fin (m + p + 2) :=
  if hkp : k.1 ≤ p then ⟨k.1, by omega⟩
  else if hk : k.1 ≤ s then
    ⟨(colIdx ⟨k.1, Nat.lt_succ_of_le hk⟩).1,
      by have := (colIdx ⟨k.1, Nat.lt_succ_of_le hk⟩).isLt; omega⟩
  else ⟨m + 1 + (k.1 - (s + 1)), by have := k.isLt; omega⟩

theorem constructedSubseqIdx_def {p s m : ℕ} (colIdx : Fin (s + 1) → Fin (m + 1))
    (k : Fin (s + p + 2)) :
    constructedSubseqIdx colIdx k =
      if hkp : k.1 ≤ p then ⟨k.1, by omega⟩
      else if hk : k.1 ≤ s then
        ⟨(colIdx ⟨k.1, Nat.lt_succ_of_le hk⟩).1,
          by have := (colIdx ⟨k.1, Nat.lt_succ_of_le hk⟩).isLt; omega⟩
      else ⟨m + 1 + (k.1 - (s + 1)), by have := k.isLt; omega⟩ := rfl

private lemma strictMono_fin_add_le {n₁ n₂ : ℕ} {g : Fin n₁ → Fin n₂} (hg : StrictMono g)
    {a b : Fin n₁} (hab : a ≤ b) : (g a).1 + (b.1 - a.1) ≤ (g b).1 := by
  obtain ⟨r, hr⟩ : ∃ r : ℕ, b.1 = a.1 + r := ⟨b.1 - a.1, by have := Fin.le_def.mp hab; omega⟩
  induction r generalizing b with
  | zero =>
    have heq : a = b := Fin.ext (by omega)
    subst heq; omega
  | succ r ih =>
    let b' : Fin n₁ := ⟨a.1 + r, by have := b.isLt; omega⟩
    have hih := ih (b := b') (Fin.le_def.mpr (by dsimp [b']; omega)) rfl
    have hb' : b'.1 = a.1 + r := rfl
    have hlt : (g b').1 < (g b).1 := hg (Fin.lt_def.mpr (by rw [hb']; omega))
    rw [hb'] at hih; omega

private lemma strictMono_fin_val_ge {n₁ n₂ : ℕ} {g : Fin n₁ → Fin n₂} (hg : StrictMono g)
    (c : Fin n₁) : c.1 ≤ (g c).1 := by
  cases n₁ with
  | zero => exact c.elim0
  | succ n =>
    have h := strictMono_fin_add_le hg (Fin.zero_le c)
    rw [Fin.val_zero, Nat.sub_zero] at h; omega

/-- Whenever `colIdx : Fin (s + 1) → Fin (m + 1)` is strictly increasing, the companion occurrence
map `BSpline.constructedSubseqIdx colIdx` is strictly increasing. -/
theorem strictMono_constructedSubseqIdx {p s m : ℕ} {colIdx : Fin (s + 1) → Fin (m + 1)}
    (hcol : StrictMono colIdx) :
    StrictMono (constructedSubseqIdx (p := p) colIdx) := by
  have hsm : s ≤ m := by
    have hge := strictMono_fin_val_ge hcol (Fin.last s)
    have hlt := (colIdx (Fin.last s)).isLt
    rw [Fin.val_last] at hge; omega
  intro i j hij
  have hij_val : i.1 < j.1 := Fin.lt_def.mp hij
  rw [Fin.lt_def, constructedSubseqIdx_def, constructedSubseqIdx_def]
  by_cases hip : i.1 ≤ p
  · rw [dite_eq_left hip]
    by_cases hjp : j.1 ≤ p
    · rw [dite_eq_left hjp]; exact hij_val
    · rw [dite_eq_right hjp]
      by_cases hjs : j.1 ≤ s
      · rw [dite_eq_left hjs]
        have hj_ge := strictMono_fin_val_ge hcol ⟨j.1, Nat.lt_succ_of_le hjs⟩
        dsimp at hj_ge ⊢; omega
      · rw [dite_eq_right hjs]; dsimp; omega
  · rw [dite_eq_right hip, dite_eq_right (by omega : ¬ j.1 ≤ p)]
    by_cases his : i.1 ≤ s
    · rw [dite_eq_left his]
      by_cases hjs : j.1 ≤ s
      · rw [dite_eq_left hjs]; exact Fin.lt_def.mp (hcol (Fin.lt_def.mpr hij_val))
      · rw [dite_eq_right hjs]
        have hi_lt := (colIdx ⟨i.1, Nat.lt_succ_of_le his⟩).isLt
        dsimp; omega
    · rw [dite_eq_right his, dite_eq_right (by omega : ¬ j.1 ≤ s)]; dsimp; omega

/-- On any knot vector `u` clamped on `[0, 1]`, `constructedReducedKnots u colIdx` coincides with
the occurrence composition `u ∘ constructedSubseqIdx colIdx`. -/
theorem constructedReducedKnots_eq_comp {p s m : ℕ} {u : Fin (m + p + 2) → ℝ}
    (hu : IsClampedFinKnot u 0 1) (colIdx : Fin (s + 1) → Fin (m + 1)) :
    constructedReducedKnots u colIdx = u ∘ constructedSubseqIdx colIdx := by
  ext k
  rw [Function.comp_apply, constructedReducedKnots_def, constructedSubseqIdx_def]
  by_cases hkp : k.1 ≤ p
  · rw [ite_eq_left hkp, dite_eq_left hkp, hu.left_eq (by dsimp; exact hkp)]
  · rw [ite_eq_right hkp, dite_eq_right hkp]
    by_cases hks : k.1 ≤ s
    · rw [dite_eq_left hks, dite_eq_left hks]
    · rw [dite_eq_right hks, dite_eq_right hks, hu.right_eq (by dsimp; omega)]

/-- Under `p ≤ s`, `IsClampedFinKnot u 0 1`, and `StrictMono colIdx`, the constructed vector
`constructedReducedKnots u colIdx` is a clamped occurrence subsequence of `u` on `[0, 1]`. -/
theorem isClampedSubseq_constructedReducedKnots {p s m : ℕ} (hps : p ≤ s)
    {u : Fin (m + p + 2) → ℝ} (hu : IsClampedFinKnot u 0 1)
    {colIdx : Fin (s + 1) → Fin (m + 1)} (hcol : StrictMono colIdx) :
    IsClampedSubseq (constructedReducedKnots u colIdx) u 0 1 := by
  have hcomp := constructedReducedKnots_eq_comp hu colIdx
  have hf := strictMono_constructedSubseqIdx (p := p) hcol
  have hv_mono : Monotone (constructedReducedKnots u colIdx) :=
    hcomp ▸ hu.monotone.comp hf.monotone
  exact (isClampedSubseq_iff_exists_strictMono hu hps).mpr
    ⟨hv_mono, fun _ hk ↦ constructedReducedKnots_of_le_p u colIdx hk,
      fun _ hk ↦ constructedReducedKnots_of_gt_s hps u colIdx hk,
      ⟨constructedSubseqIdx colIdx, hf, hcomp⟩⟩

/-- Under `p ≤ s`, `s ≤ m`, `IsClampedFinKnot u 0 1`, and `StrictMono colIdx`, the constructed
vector `constructedReducedKnots u colIdx` is obtained from `u` by deleting `m - s` interior knot
occurrences (`IsDeletedInteriorKnots`). -/
theorem isDeletedInteriorKnots_constructedReducedKnots {p s m : ℕ} (hps : p ≤ s) (hsm : s ≤ m)
    {u : Fin (m + p + 2) → ℝ} (hu : IsClampedFinKnot u 0 1)
    {colIdx : Fin (s + 1) → Fin (m + 1)} (hcol : StrictMono colIdx) :
    IsDeletedInteriorKnots (constructedReducedKnots u colIdx) u :=
  (isDeletedInteriorKnots_iff_isClampedSubseq hps hsm hu).mpr
    (isClampedSubseq_constructedReducedKnots hps hu hcol)

/-- Inheritance of `HasInteriorMultLe · 0 1 p` by `constructedReducedKnots u colIdx`. -/
theorem hasInteriorMultLe_constructedReducedKnots {p s m : ℕ} (hps : p ≤ s)
    {u : Fin (m + p + 2) → ℝ} (hu : IsClampedFinKnot u 0 1)
    (hmult : HasInteriorMultLe u 0 1 p)
    {colIdx : Fin (s + 1) → Fin (m + 1)} (hcol : StrictMono colIdx) :
    HasInteriorMultLe (constructedReducedKnots u colIdx) 0 1 p :=
  (isClampedSubseq_constructedReducedKnots hps hu hcol).hasInteriorMultLe hmult

/-- **Schoenberg–Whitney verification for `constructedReducedKnots`**: if `u` is monotone,
`0 = t 0 < ... < t s = 1`, `colIdx` is strictly increasing, and `u (colIdx k) < t k <
u (colIdx k + p + 1)` for every `1 ≤ k < s`, then `constructedReducedKnots u colIdx` satisfies all
interior Schoenberg–Whitney inequalities `v_k < t_k < v_{k+p+1}` (`1 ≤ k < s`). -/
theorem constructedReducedKnots_schoenbergWhitney {p s m : ℕ} {u : Fin (m + p + 2) → ℝ}
    (hu_mono : Monotone u) {t : Fin (s + 1) → ℝ} (ht_mono : StrictMono t) (ht0 : t 0 = 0)
    (hts : t (Fin.last s) = 1) {colIdx : Fin (s + 1) → Fin (m + 1)} (hcol : StrictMono colIdx)
    (hminor : ∀ k : Fin (s + 1), 1 ≤ k.1 → k.1 < s →
      u ⟨(colIdx k).1, by omega⟩ < t k ∧ t k < u ⟨(colIdx k).1 + p + 1, by omega⟩) :
    ∀ k : Fin (s + 1), 1 ≤ k.1 → k.1 < s →
      constructedReducedKnots u colIdx ⟨k.1, by omega⟩ < t k ∧
        t k < constructedReducedKnots u colIdx ⟨k.1 + p + 1, by omega⟩ := by
  intro k hk1 hks
  have htk_pos : 0 < t k := ht0 ▸ ht_mono (Fin.lt_def.mpr hk1)
  have htk_lt_one : t k < 1 :=
    hts ▸ ht_mono (Fin.lt_def.mpr (by simpa [Fin.val_last] using hks))
  refine ⟨?_, ?_⟩
  · by_cases hkp : k.1 ≤ p
    · rw [constructedReducedKnots_of_le_p u colIdx (by dsimp; exact hkp)]; exact htk_pos
    · rw [constructedReducedKnots_of_interior u colIdx (by dsimp; omega) (by dsimp; omega)]
      exact (hminor k hk1 hks).1
  · rw [constructedReducedKnots_def, ite_eq_right (by dsimp; omega)]
    by_cases hkps : k.1 + p + 1 ≤ s
    · rw [dite_eq_left hkps]
      have hstep := strictMono_fin_add_le hcol
        (a := k) (b := ⟨k.1 + p + 1, Nat.lt_succ_of_le hkps⟩) (Fin.le_def.mpr (by dsimp; omega))
      have hu_le : u ⟨(colIdx k).1 + p + 1, by omega⟩ ≤
          u ⟨(colIdx ⟨k.1 + p + 1, Nat.lt_succ_of_le hkps⟩).1,
            by have := (colIdx ⟨k.1 + p + 1, Nat.lt_succ_of_le hkps⟩).isLt; omega⟩ :=
        hu_mono (Fin.le_def.mpr (by dsimp at hstep ⊢; omega))
      exact (hminor k hk1 hks).2.trans_le hu_le
    · rw [dite_eq_right hkps]; exact htk_lt_one

/-! ### 5. The Corrected Rectangular Schoenberg–Whitney Theorem -/

/-- **Rectangular Schoenberg–Whitney theorem for continuous clamped B-splines**: let
`1 ≤ p ≤ s ≤ m`, let `0 = t 0 < t 1 < ... < t s = 1` be strictly increasing data sites, and let `u`
be a knot vector `(p + 1)`-clamped on `[0, 1]` whose interior knots have multiplicity at most `p`.
Then the collocation matrix `finCollocationMatrix u t` has full row rank `s + 1` if and only if one
can delete `m - s` interior knot occurrences from `u` to obtain a clamped vector `v` satisfying
`v_i < t_i < v_{i+p+1}` for all `1 ≤ i < s`. -/
theorem rank_finCollocationMatrix_eq_iff_exists_deletedInteriorKnots
    {p s m : ℕ} (hp : 1 ≤ p) (hps : p ≤ s) (hsm : s ≤ m)
    {t : Fin (s + 1) → ℝ} (ht_mono : StrictMono t) (ht0 : t 0 = 0)
    (hts : t (Fin.last s) = 1)
    {u : Fin (m + p + 2) → ℝ} (hu : IsClampedFinKnot u 0 1)
    (hmult : HasInteriorMultLe u 0 1 p) :
    (finCollocationMatrix u t).rank = s + 1 ↔
      ∃ v : Fin (s + p + 2) → ℝ,
        IsDeletedInteriorKnots v u ∧
        ∀ i : Fin (s + 1), 1 ≤ i.1 → i.1 < s →
          v ⟨i.1, by omega⟩ < t i ∧ t i < v ⟨i.1 + p + 1, by omega⟩ := by
  refine ⟨fun hrank ↦ ?_, fun ⟨v, hv, hsw⟩ ↦ ?_⟩
  · obtain ⟨colIdx, hcol, hunit⟩ := exists_nonsingular_column_submatrix_of_rank_eq u t hrank
    have hminor :=
      (column_submatrix_endpoints_and_interlacing hp hu hmult ht_mono ht0 hts hcol hunit).2.2
    exact ⟨constructedReducedKnots u colIdx,
      isDeletedInteriorKnots_constructedReducedKnots hps hsm hu hcol,
      constructedReducedKnots_schoenbergWhitney hu.monotone ht_mono ht0 hts hcol hminor⟩
  · exact rank_finCollocationMatrix_eq_of_isClampedSubseq_sw hp ht_mono ht0 hts hu hmult
      ((isDeletedInteriorKnots_iff_isClampedSubseq hps hsm hu).mp hv) hsw

/-- **Positive-diagonal form of the rectangular Schoenberg–Whitney theorem**: under `1 ≤ p ≤ s ≤ m`,
`0 = t 0 < ... < t s = 1`, `IsClampedFinKnot u 0 1`, and `HasInteriorMultLe u 0 1 p`, the
collocation matrix `finCollocationMatrix u t` has full row rank `s + 1` iff there exists a reduced
knot vector `IsDeletedInteriorKnots v u` with `0 < finClampedBasis v i (t i)` for every
`i : Fin (s + 1)`. -/
theorem rank_finCollocationMatrix_eq_iff_exists_deletedInteriorKnots_pos_diag
    {p s m : ℕ} (hp : 1 ≤ p) (hps : p ≤ s) (hsm : s ≤ m)
    {t : Fin (s + 1) → ℝ} (ht_mono : StrictMono t) (ht0 : t 0 = 0)
    (hts : t (Fin.last s) = 1)
    {u : Fin (m + p + 2) → ℝ} (hu : IsClampedFinKnot u 0 1)
    (hmult : HasInteriorMultLe u 0 1 p) :
    (finCollocationMatrix u t).rank = s + 1 ↔
      ∃ v : Fin (s + p + 2) → ℝ,
        IsDeletedInteriorKnots v u ∧
        ∀ i : Fin (s + 1), 0 < finClampedBasis v i (t i) := by
  rw [rank_finCollocationMatrix_eq_iff_exists_deletedInteriorKnots hp hps hsm ht_mono ht0 hts hu
    hmult]
  exact exists_congr fun v ↦ and_congr_right fun hv ↦
    deletedInteriorKnots_schoenbergWhitney_iff_pos_diag hp hps hsm ht_mono ht0 hts hu hmult hv

/-- Equivalence between full row rank of `finCollocationMatrix u t` and the endpoint-adjusted
selected-knot condition `BSpline.HasClampedSubseqSW u t` ($Q_{\mathrm{cl}}$). -/
theorem rank_finCollocationMatrix_eq_iff_hasClampedSubseqSW
    {p s m : ℕ} (hp : 1 ≤ p) (hps : p ≤ s)
    {t : Fin (s + 1) → ℝ} (ht_mono : StrictMono t) (ht0 : t 0 = 0)
    (hts : t (Fin.last s) = 1)
    {u : Fin (m + p + 2) → ℝ} (hu : IsClampedFinKnot u 0 1)
    (hmult : HasInteriorMultLe u 0 1 p) :
    (finCollocationMatrix u t).rank = s + 1 ↔ HasClampedSubseqSW u t := by
  rw [hasClampedSubseqSW_iff_exists_clampedSubseq]
  refine ⟨fun hrank ↦ ?_, fun ⟨v, hv, hsw⟩ ↦
    rank_finCollocationMatrix_eq_of_isClampedSubseq_sw hp ht_mono ht0 hts hu hmult hv hsw⟩
  obtain ⟨colIdx, hcol, hunit⟩ := exists_nonsingular_column_submatrix_of_rank_eq u t hrank
  have hminor :=
    (column_submatrix_endpoints_and_interlacing hp hu hmult ht_mono ht0 hts hcol hunit).2.2
  exact ⟨constructedReducedKnots u colIdx,
    isClampedSubseq_constructedReducedKnots hps hu hcol,
    constructedReducedKnots_schoenbergWhitney hu.monotone ht_mono ht0 hts hcol hminor⟩

/-- Equivalence between full row rank of `finCollocationMatrix u t` and the endpoint-adjusted
column-interlacing condition `BSpline.HasClampedColumnSW u t` ($R_{\mathrm{cl}}$). -/
theorem rank_finCollocationMatrix_eq_iff_hasClampedColumnSW
    {p s m : ℕ} (hp : 1 ≤ p)
    {t : Fin (s + 1) → ℝ} (ht_mono : StrictMono t) (ht0 : t 0 = 0)
    (hts : t (Fin.last s) = 1)
    {u : Fin (m + p + 2) → ℝ} (hu : IsClampedFinKnot u 0 1)
    (hmult : HasInteriorMultLe u 0 1 p) :
    (finCollocationMatrix u t).rank = s + 1 ↔ HasClampedColumnSW u t := by
  rw [hasClampedColumnSW_iff]
  refine ⟨fun hrank ↦ ?_, fun ⟨g, hg, hg0, hgs, hsw⟩ ↦ ?_⟩
  · obtain ⟨colIdx, hcol, hunit⟩ := exists_nonsingular_column_submatrix_of_rank_eq u t hrank
    exact ⟨colIdx, hcol,
      column_submatrix_endpoints_and_interlacing hp hu hmult ht_mono ht0 hts hcol hunit⟩
  · have hpos := det_submatrix_finCollocationMatrix_pos_of_interlacing hp hu hmult ht_mono ht0
      hts hg hg0 hgs hsw
    refine le_antisymm (rank_finCollocationMatrix_le u t) ?_
    calc s + 1 = Fintype.card (Fin (s + 1)) := (Fintype.card_fin (s + 1)).symm
      _ = ((finCollocationMatrix u t).submatrix id g).rank :=
        (Matrix.rank_of_det_ne_zero hpos.ne').symm
      _ ≤ (finCollocationMatrix u t).rank := Matrix.rank_submatrix_le _ id g

/-- **Unified six-way equivalence (`List.TFAE`) for rectangular clamped B-spline collocation**:
under `1 ≤ p ≤ s ≤ m`, `0 = t 0 < ... < t s = 1`, `IsClampedFinKnot u 0 1`, and
`HasInteriorMultLe u 0 1 p`, full row rank ($P$), universal linear-system solvability
$\mathbf{A}\mathbf{P} = \mathbf{Q}$, interior-knot deletion with interior Schoenberg–Whitney
inequalities, interior-knot deletion with positive diagonal, `HasClampedSubseqSW`
($Q_{\mathrm{cl}}$), and `HasClampedColumnSW` ($R_{\mathrm{cl}}$) are all equivalent. -/
theorem rectangular_schoenbergWhitney_tfae
    {p s m : ℕ} (hp : 1 ≤ p) (hps : p ≤ s) (hsm : s ≤ m)
    {t : Fin (s + 1) → ℝ} (ht_mono : StrictMono t) (ht0 : t 0 = 0)
    (hts : t (Fin.last s) = 1)
    {u : Fin (m + p + 2) → ℝ} (hu : IsClampedFinKnot u 0 1)
    (hmult : HasInteriorMultLe u 0 1 p) :
    [HasFullRowRankCollocation u t,
      ∀ q : Fin (s + 1) → ℝ, ∃ pVec : Fin (m + 1) → ℝ,
        (finCollocationMatrix u t).mulVec pVec = q,
      ∃ v : Fin (s + p + 2) → ℝ, IsDeletedInteriorKnots v u ∧
        ∀ i : Fin (s + 1), 1 ≤ i.1 → i.1 < s →
          v ⟨i.1, by omega⟩ < t i ∧ t i < v ⟨i.1 + p + 1, by omega⟩,
      ∃ v : Fin (s + p + 2) → ℝ, IsDeletedInteriorKnots v u ∧
        ∀ i : Fin (s + 1), 0 < finClampedBasis v i (t i),
      HasClampedSubseqSW u t,
      HasClampedColumnSW u t].TFAE := by
  refine List.tfae_of_forall (b := (finCollocationMatrix u t).rank = s + 1) fun prop hmem ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hasFullRowRankCollocation_iff
  · exact forall_exists_mulVec_finCollocationMatrix_iff_rank_eq u t
  · exact (rank_finCollocationMatrix_eq_iff_exists_deletedInteriorKnots hp hps hsm ht_mono ht0
      hts hu hmult).symm
  · exact (rank_finCollocationMatrix_eq_iff_exists_deletedInteriorKnots_pos_diag hp hps hsm
      ht_mono ht0 hts hu hmult).symm
  · exact (rank_finCollocationMatrix_eq_iff_hasClampedSubseqSW hp hps ht_mono ht0 hts hu
      hmult).symm
  · exact (rank_finCollocationMatrix_eq_iff_hasClampedColumnSW hp ht_mono ht0 hts hu hmult).symm

/-- **Spline-space universal interpolation characterization**: under `1 ≤ p ≤ s ≤ m`,
`0 = t 0 < ... < t s = 1`, `IsClampedFinKnot u 0 1`, and `HasInteriorMultLe u 0 1 p`, every scalar
data assignment `q : Fin (s + 1) → ℝ` is interpolated at `t` by a spline in
`finClampedSplineSpace u` iff there exists a reduced knot vector `IsDeletedInteriorKnots v u`
satisfying the interior Schoenberg–Whitney inequalities. -/
theorem forall_exists_finClampedSplineSpace_interp_iff_exists_deletedInteriorKnots
    {p s m : ℕ} (hp : 1 ≤ p) (hps : p ≤ s) (hsm : s ≤ m)
    {t : Fin (s + 1) → ℝ} (ht_mono : StrictMono t) (ht0 : t 0 = 0)
    (hts : t (Fin.last s) = 1)
    {u : Fin (m + p + 2) → ℝ} (hu : IsClampedFinKnot u 0 1)
    (hmult : HasInteriorMultLe u 0 1 p) :
    (∀ q : Fin (s + 1) → ℝ, ∃ g ∈ finClampedSplineSpace u, ∀ j : Fin (s + 1), g (t j) = q j) ↔
      ∃ v : Fin (s + p + 2) → ℝ,
        IsDeletedInteriorKnots v u ∧
        ∀ i : Fin (s + 1), 1 ≤ i.1 → i.1 < s →
          v ⟨i.1, by omega⟩ < t i ∧ t i < v ⟨i.1 + p + 1, by omega⟩ :=
  (forall_exists_finClampedSplineSpace_interp_iff_rank_eq u t).trans
    (rank_finCollocationMatrix_eq_iff_exists_deletedInteriorKnots hp hps hsm ht_mono ht0 hts hu
      hmult)

/-- **Euclidean B-spline curve interpolation characterization**: for ambient dimension `1 ≤ d`,
`1 ≤ p ≤ s ≤ m`, `0 = t 0 < ... < t s = 1`, `IsClampedFinKnot u 0 1`, and
`HasInteriorMultLe u 0 1 p`, every point sequence `Q : Fin (s + 1) → EuclideanSpace ℝ (Fin d)` is
interpolated at `t` by `finClampedCurve u P` for some control polygon `P` iff `u` admits an
interior-knot deletion `IsDeletedInteriorKnots v u` satisfying the interior Schoenberg–Whitney
inequalities. -/
theorem forall_exists_finClampedCurve_interp_iff_exists_deletedInteriorKnots
    {p s m d : ℕ} (hd : 1 ≤ d) (hp : 1 ≤ p) (hps : p ≤ s) (hsm : s ≤ m)
    {t : Fin (s + 1) → ℝ} (ht_mono : StrictMono t) (ht0 : t 0 = 0)
    (hts : t (Fin.last s) = 1)
    {u : Fin (m + p + 2) → ℝ} (hu : IsClampedFinKnot u 0 1)
    (hmult : HasInteriorMultLe u 0 1 p) :
    (∀ Q : Fin (s + 1) → EuclideanSpace ℝ (Fin d),
      ∃ P : Fin (m + 1) → EuclideanSpace ℝ (Fin d),
        ∀ j : Fin (s + 1), finClampedCurve u P (t j) = Q j) ↔
      ∃ v : Fin (s + p + 2) → ℝ,
        IsDeletedInteriorKnots v u ∧
        ∀ i : Fin (s + 1), 1 ≤ i.1 → i.1 < s →
          v ⟨i.1, by omega⟩ < t i ∧ t i < v ⟨i.1 + p + 1, by omega⟩ :=
  (forall_exists_finClampedCurve_interp_iff_rank_eq hd u t).trans
    (rank_finCollocationMatrix_eq_iff_exists_deletedInteriorKnots hp hps hsm ht_mono ht0 hts hu
      hmult)

/-- **Essentiality of the interior multiplicity bound (`HasInteriorMultLe u 0 1 p`)**: when interior
knots of multiplicity `p + 1` are admitted (`p = 1, s = 4, m = 5`), `(finCollocationMatrix u t).rank
= s + 1` can hold even though no interior-knot deletion `IsDeletedInteriorKnots v u` satisfies the
strict interior Schoenberg–Whitney inequalities. -/
theorem essentiality_of_interior_multiplicity_bound :
    ∃ (u : Fin (5 + 1 + 2) → ℝ) (t : Fin (4 + 1) → ℝ),
      IsClampedFinKnot (p := 1) (m := 5) u 0 1 ∧
      ¬ HasInteriorMultLe u 0 1 1 ∧
      StrictMono t ∧ t 0 = 0 ∧ t (Fin.last 4) = 1 ∧
      (finCollocationMatrix (p := 1) (m := 5) u t).rank = 5 ∧
      ¬ ∃ v : Fin (4 + 1 + 2) → ℝ,
        IsDeletedInteriorKnots (p := 1) (s := 4) (m := 5) v u ∧
        ∀ i : Fin 5, 1 ≤ i.1 → i.1 < 4 →
          v ⟨i.1, by omega⟩ < t i ∧ t i < v ⟨i.1 + 2, by omega⟩ := by
  have ht_mono : StrictMono twoBreaksSites :=
    Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> norm_num [twoBreaksSites_def]
  refine ⟨twoBreaksKnots, twoBreaksSites, isClampedFinKnot_twoBreaksKnots,
    not_hasInteriorMultLe_twoBreaksKnots, ht_mono, by rw [twoBreaksSites_def]; rfl,
    by rw [twoBreaksSites_def]; rfl,
    hasFullRowRankCollocation_iff.mp hasFullRowRankCollocation_twoBreaks, fun ⟨v, hv, hsw⟩ ↦
      not_hasClampedSubseqSW_twoBreaks (hasClampedSubseqSW_iff_exists_clampedSubseq.mpr
        ⟨v, (isDeletedInteriorKnots_iff_isClampedSubseq (by decide) (by decide)
          isClampedFinKnot_twoBreaksKnots).mp hv, hsw⟩)⟩

/-- **Essentiality of occurrence selection (`IsDeletedInteriorKnots`) over set membership**: for
`p = 2, s = m = 5`, there exist a clamped continuous knot vector `u`, unit-interval data sites `t`,
and a clamped continuous knot vector `v` with `Set.range v ⊆ Set.range u` satisfying all interior
Schoenberg–Whitney inequalities, yet `v` is not obtained by occurrence selection and
`finCollocationMatrix u t` fails to have full row rank. -/
theorem essentiality_of_occurrence_subsequence :
    ∃ (u : Fin (5 + 2 + 2) → ℝ) (t : Fin (5 + 1) → ℝ) (v : Fin (5 + 2 + 2) → ℝ),
      IsClampedFinKnot (p := 2) (m := 5) u 0 1 ∧
      HasInteriorMultLe u 0 1 2 ∧
      StrictMono t ∧ t 0 = 0 ∧ t (Fin.last 5) = 1 ∧
      IsClampedFinKnot (p := 2) (m := 5) v 0 1 ∧
      HasInteriorMultLe v 0 1 2 ∧
      Set.range v ⊆ Set.range u ∧
      (∀ i : Fin 6, 1 ≤ i.1 → i.1 < 5 →
        v ⟨i.1, by omega⟩ < t i ∧ t i < v ⟨i.1 + 3, by omega⟩) ∧
      ¬ IsDeletedInteriorKnots (p := 2) (s := 5) (m := 5) v u ∧
      (finCollocationMatrix (p := 2) (m := 5) u t).rank ≠ 6 :=
  ⟨membershipKnots, membershipSites, membershipRepeatedKnots,
    isClampedFinKnot_membershipKnots, hasInteriorMultLe_membershipKnots,
    strictMono_membershipSites, by rw [membershipSites_def]; rfl,
    by rw [membershipSites_def]; rfl,
    isClampedFinKnot_membershipRepeatedKnots, hasInteriorMultLe_membershipRepeatedKnots,
    range_membershipRepeatedKnots_subset, membershipRepeatedKnots_interior_sw,
    fun hdel ↦ not_isOccurrenceSubseq_membershipRepeatedKnots hdel.isOccurrenceSubseq,
    fun hrank ↦ not_hasFullRowRankCollocation_membership
      (hasFullRowRankCollocation_iff.mpr hrank)⟩

/-! ### 6. General Interval `[a, b]`, Simple Interior Knots in Lofting, and Cubic Witness -/

/-- **Rectangular Schoenberg–Whitney theorem on any nondegenerate interval `[a, b]`**: for `a < b`,
`1 ≤ p ≤ s ≤ m`, strictly increasing data sites `a = t 0 < ... < t s = b`, `IsClampedFinKnot u a b`,
and `HasInteriorMultLe u a b p`, the collocation matrix `finCollocationMatrix u t` has full row rank
`s + 1` iff there exists a clamped occurrence subsequence `IsClampedSubseq v u a b` satisfying
`v_i < t_i < v_{i+p+1}` for all `1 ≤ i < s`. -/
theorem rank_finCollocationMatrix_eq_iff_exists_clampedSubseq_Icc
    {a b : ℝ} (hab : a < b) {p s m : ℕ} (hp : 1 ≤ p) (hps : p ≤ s) (hsm : s ≤ m)
    {t : Fin (s + 1) → ℝ} (ht_mono : StrictMono t) (ht0 : t 0 = a)
    (hts : t (Fin.last s) = b)
    {u : Fin (m + p + 2) → ℝ} (hu : IsClampedFinKnot u a b)
    (hmult : HasInteriorMultLe u a b p) :
    (finCollocationMatrix u t).rank = s + 1 ↔
      ∃ v : Fin (s + p + 2) → ℝ,
        IsClampedSubseq v u a b ∧
        ∀ i : Fin (s + 1), 1 ≤ i.1 → i.1 < s →
          v ⟨i.1, by omega⟩ < t i ∧ t i < v ⟨i.1 + p + 1, by omega⟩ := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hba_ne : b - a ≠ 0 := hba.ne'
  let α : ℝ := 1 / (b - a)
  let β : ℝ := -a / (b - a)
  have hα : 0 < α := one_div_pos.mpr hba
  have h_aff_a : α * a + β = 0 := by dsimp [α, β]; ring
  have h_aff_b : α * b + β = 1 := by
    dsimp [α, β]
    rw [show 1 / (b - a) * b + -a / (b - a) = (b - a) / (b - a) by ring, div_self hba_ne]
  have h_left_inv : ∀ x : ℝ, (b - a) * (α * x + β) + a = x := fun x ↦ by
    dsimp [α, β]; field_simp; ring
  let u' : Fin (m + p + 2) → ℝ := fun k ↦ α * u k + β
  let t' : Fin (s + 1) → ℝ := fun j ↦ α * t j + β
  have hu' : IsClampedFinKnot u' 0 1 := by simpa [u', h_aff_a, h_aff_b] using hu.affine hα β
  have hmult' : HasInteriorMultLe u' 0 1 p := by
    simpa [u', h_aff_a, h_aff_b] using hmult.affine hα β
  have ht'_mono : StrictMono t' := fun _ _ hj ↦ by dsimp [t']; have := ht_mono hj; nlinarith
  have ht'0 : t' 0 = 0 := by dsimp [t']; rw [ht0, h_aff_a]
  have ht's : t' (Fin.last s) = 1 := by dsimp [t']; rw [hts, h_aff_b]
  rw [← finCollocationMatrix_affine u t hα β,
    rank_finCollocationMatrix_eq_iff_exists_deletedInteriorKnots hp hps hsm ht'_mono ht'0 ht's
      hu' hmult']
  refine ⟨fun ⟨v', hv'_del, hsw'⟩ ↦ ?_, fun ⟨v, ⟨hv_cl, f, hf, hv_eq⟩, hsw⟩ ↦ ?_⟩
  · obtain ⟨hv'_cl, f, hf, hv'_eq⟩ :=
      (isDeletedInteriorKnots_iff_isClampedSubseq hps hsm hu').mp hv'_del
    let v : Fin (s + p + 2) → ℝ := fun k ↦ (b - a) * v' k + a
    have hv_cl : IsClampedFinKnot v a b := by simpa [v] using hv'_cl.affine hba a
    have hv_eq : v = u ∘ f := funext fun k ↦ by
      dsimp [v, u']; rw [congr_fun hv'_eq k, Function.comp_apply, h_left_inv]
    refine ⟨v, ⟨hv_cl, f, hf, hv_eq⟩, fun i hi1 his ↦ ?_⟩
    obtain ⟨hL, hR⟩ := hsw' i hi1 his
    have hti : (b - a) * t' i + a = t i := h_left_inv (t i)
    exact ⟨by dsimp [v]; nlinarith, by dsimp [v]; nlinarith⟩
  · let v' : Fin (s + p + 2) → ℝ := fun k ↦ α * v k + β
    have hv'_cl : IsClampedFinKnot v' 0 1 := by
      simpa [v', h_aff_a, h_aff_b] using hv_cl.affine hα β
    have hv'_eq : v' = u' ∘ f := funext fun k ↦ by
      dsimp [v', u']; rw [congr_fun hv_eq k, Function.comp_apply]
    refine ⟨v', (isDeletedInteriorKnots_iff_isClampedSubseq hps hsm hu').mpr
      ⟨hv'_cl, f, hf, hv'_eq⟩, fun i hi1 his ↦ ?_⟩
    obtain ⟨hL, hR⟩ := hsw i hi1 his
    exact ⟨by dsimp [v', t']; nlinarith, by dsimp [v', t']; nlinarith⟩

/-- If the interior knots (`p + 1 ≤ k ≤ m`) of a clamped knot vector `IsClampedFinKnot u a b` are
strictly increasing, every interior value `τ ∈ Set.Ioo a b` occurs at most once in `u`
(`HasInteriorMultLe u a b 1`). -/
theorem hasInteriorMultLe_one_of_strictMono_interior {p m : ℕ} {a b : ℝ}
    {u : Fin (m + p + 2) → ℝ} (hu : IsClampedFinKnot u a b)
    (hsimple : ∀ k₁ k₂ : Fin (m + p + 2), p + 1 ≤ k₁.1 → k₁ < k₂ → k₂.1 ≤ m → u k₁ < u k₂) :
    HasInteriorMultLe u a b 1 := by
  intro τ hτ
  rw [finKnotMult_apply, Finset.card_le_one_iff]
  intro k₁ k₂ hk₁ hk₂
  have hu₁ : u k₁ = τ := (Finset.mem_filter.mp hk₁).2
  have hu₂ : u k₂ = τ := (Finset.mem_filter.mp hk₂).2
  have hlo : ∀ k : Fin (m + p + 2), u k = τ → p + 1 ≤ k.1 ∧ k.1 ≤ m := fun k huk ↦
    ⟨by by_contra hle; linarith [hu.left_eq (by omega : k.1 ≤ p), huk, hτ.1],
      by by_contra hge; linarith [hu.right_eq (by omega : m + 1 ≤ k.1), huk, hτ.2]⟩
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · linarith [hsimple k₁ k₂ (hlo k₁ hu₁).1 hlt (hlo k₂ hu₂).2]
  · rfl
  · linarith [hsimple k₂ k₁ (hlo k₂ hu₂).1 hgt (hlo k₁ hu₁).2]

/-- When interior knots (`p + 1 ≤ k ≤ m`) are simple (strictly increasing) and `1 ≤ p`, the interior
multiplicity bound `HasInteriorMultLe u a b p` holds automatically. -/
theorem hasInteriorMultLe_of_strictMono_interior {p m : ℕ} {a b : ℝ} (hp : 1 ≤ p)
    {u : Fin (m + p + 2) → ℝ} (hu : IsClampedFinKnot u a b)
    (hsimple : ∀ k₁ k₂ : Fin (m + p + 2), p + 1 ≤ k₁.1 → k₁ < k₂ → k₂.1 ≤ m → u k₁ < u k₂) :
    HasInteriorMultLe u a b p :=
  fun τ hτ ↦ (hasInteriorMultLe_one_of_strictMono_interior hu hsimple τ hτ).trans hp

/-- **Lofting simple-knot specialization of the rectangular Schoenberg–Whitney theorem**: when all
interior knots of `u` are simple (`u (p + 1) < ... < u m`) and `1 ≤ p ≤ s ≤ m`, the interior
multiplicity bound holds automatically, so `(finCollocationMatrix u t).rank = s + 1` iff `u` admits
an interior-knot deletion satisfying the interior Schoenberg–Whitney inequalities. -/
theorem rank_finCollocationMatrix_eq_iff_of_simple_interior_knots
    {p s m : ℕ} (hp : 1 ≤ p) (hps : p ≤ s) (hsm : s ≤ m)
    {t : Fin (s + 1) → ℝ} (ht_mono : StrictMono t) (ht0 : t 0 = 0)
    (hts : t (Fin.last s) = 1)
    {u : Fin (m + p + 2) → ℝ} (hu : IsClampedFinKnot u 0 1)
    (hsimple : ∀ k₁ k₂ : Fin (m + p + 2), p + 1 ≤ k₁.1 → k₁ < k₂ → k₂.1 ≤ m → u k₁ < u k₂) :
    (finCollocationMatrix u t).rank = s + 1 ↔
      ∃ v : Fin (s + p + 2) → ℝ,
        IsDeletedInteriorKnots v u ∧
        ∀ i : Fin (s + 1), 1 ≤ i.1 → i.1 < s →
          v ⟨i.1, by omega⟩ < t i ∧ t i < v ⟨i.1 + p + 1, by omega⟩ :=
  rank_finCollocationMatrix_eq_iff_exists_deletedInteriorKnots hp hps hsm ht_mono ht0 hts hu
    (hasInteriorMultLe_of_strictMono_interior hp hu hsimple)

/-- **Cubic rectangular Schoenberg–Whitney non-vacuity witness (`p = 3, s = 5, m = 7`)**: on the
clamped cubic knot vector `u = (0, 0, 0, 0, 1/6, 1/3, 1/2, 2/3, 1, 1, 1, 1)` with simple interior
knots and uniform data sites `t = (0, 1/5, 2/5, 3/5, 4/5, 1)`, deleting `1/3` and `1/2` yields a
reduced cubic knot vector `v = (0, 0, 0, 0, 1/6, 2/3, 1, 1, 1, 1)` satisfying all interior
Schoenberg–Whitney inequalities, and `(finCollocationMatrix u t).rank = 6`. -/
theorem exists_cubic_rectangular_schoenbergWhitney_witness :
    ∃ (u : Fin (7 + 3 + 2) → ℝ) (t : Fin (5 + 1) → ℝ) (v : Fin (5 + 3 + 2) → ℝ),
      IsClampedFinKnot (p := 3) (m := 7) u 0 1 ∧
      HasInteriorMultLe u 0 1 3 ∧
      StrictMono t ∧ t 0 = 0 ∧ t (Fin.last 5) = 1 ∧
      IsDeletedInteriorKnots (p := 3) (s := 5) (m := 7) v u ∧
      (∀ i : Fin 6, 1 ≤ i.1 → i.1 < 5 →
        v ⟨i.1, by omega⟩ < t i ∧ t i < v ⟨i.1 + 4, by omega⟩) ∧
      (finCollocationMatrix (p := 3) (m := 7) u t).rank = 6 := by
  let u : Fin 12 → ℝ := ![0, 0, 0, 0, 1 / 6, 1 / 3, 1 / 2, 2 / 3, 1, 1, 1, 1]
  let t : Fin 6 → ℝ := ![0, 1 / 5, 2 / 5, 3 / 5, 4 / 5, 1]
  let f : Fin 10 → Fin 12 := ![0, 1, 2, 3, 4, 7, 8, 9, 10, 11]
  let v : Fin 10 → ℝ := u ∘ f
  have hu : IsClampedFinKnot (p := 3) (m := 7) u 0 1 :=
    ⟨Fin.monotone_iff_le_succ.mpr fun i ↦ by fin_cases i <;> norm_num [u],
      fun k hk ↦ by fin_cases k <;> simp [u] at hk ⊢, by norm_num [u], by norm_num [u],
      fun k hk ↦ by fin_cases k <;> simp [u] at hk ⊢⟩
  have hsimple : ∀ k₁ k₂ : Fin 12, 4 ≤ k₁.1 → k₁ < k₂ → k₂.1 ≤ 7 → u k₁ < u k₂ := by
    have hint : StrictMono (fun r : Fin 4 ↦ u ⟨r.1 + 4, by omega⟩) :=
      Fin.strictMono_iff_lt_succ.mpr fun r ↦ by fin_cases r <;> norm_num [u]
    intro k₁ k₂ hk₁ hlt hk₂
    rw [show k₁ = ⟨(k₁.1 - 4) + 4, by omega⟩ from Fin.ext (by dsimp; omega),
      show k₂ = ⟨(k₂.1 - 4) + 4, by omega⟩ from Fin.ext (by dsimp; omega)]
    exact @hint ⟨k₁.1 - 4, by omega⟩ ⟨k₂.1 - 4, by omega⟩
      (Fin.lt_def.mpr (by have := Fin.lt_def.mp hlt; change k₁.1 - 4 < k₂.1 - 4; omega))
  have hmult : HasInteriorMultLe u 0 1 3 :=
    hasInteriorMultLe_of_strictMono_interior (by decide) hu hsimple
  have ht_mono : StrictMono t :=
    Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> norm_num [t]
  have hf_mono : StrictMono f :=
    Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> decide
  have hv_cl : IsClampedFinKnot (p := 3) (m := 5) v 0 1 :=
    ⟨hu.monotone.comp hf_mono.monotone,
      fun k hk ↦ by fin_cases k <;> simp [v, u, f] at hk ⊢, by norm_num [v, u, f],
      by norm_num [v, u, f], fun k hk ↦ by fin_cases k <;> simp [v, u, f] at hk ⊢⟩
  have hv_del : IsDeletedInteriorKnots (p := 3) (s := 5) (m := 7) v u :=
    (isDeletedInteriorKnots_iff_isClampedSubseq (by decide) (by decide) hu).mpr
      ⟨hv_cl, f, hf_mono, rfl⟩
  have hsw : ∀ i : Fin 6, 1 ≤ i.1 → i.1 < 5 →
      v ⟨i.1, by omega⟩ < t i ∧ t i < v ⟨i.1 + 4, by omega⟩ :=
    fun i hi1 hi5 ↦ by fin_cases i <;> simp [v, u, f, t] at hi1 hi5 ⊢ <;> norm_num
  exact ⟨u, t, v, hu, hmult, ht_mono, rfl, rfl, hv_del, hsw,
    (rank_finCollocationMatrix_eq_iff_exists_deletedInteriorKnots (by decide) (by decide)
      (by decide) ht_mono rfl rfl hu hmult).mpr ⟨v, hv_del, hsw⟩⟩

end Papers.arxiv_2610_24425

end
