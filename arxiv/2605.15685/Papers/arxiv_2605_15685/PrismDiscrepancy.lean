module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taiki Yamada, "Forman--Ricci Curvature on
   Contact-Sequence Temporal Networks via Spatiotemporal Prism Complexes", arXiv:2605.15685,
   https://arxiv.org/abs/2605.15685. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_15685.ContactPrism
public import Papers.arxiv_2605_15685.WeightedForman

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Pointwise Discrepancy Specialization on Spatiotemporal Prism Complexes

Formalization of the specialization of the Forman–Ricci curvature discrepancy to the
spatiotemporal prism complex `C.spatiotemporalPrismComplex K` equipped with `defaultPrismWeight g`,
the `hGapFactor` decomposition for temporal and diagonal edges, and a concrete joint non-vacuity
witness (`arXiv:2605.15685`), under standard Lean axioms.

## Main declarations

- `defaultPrismWeight_sharedVertex_eq_one`
- `formanCurvature_eq_augmentedFormanCurvature_of_isSpatialEdge`
- `formanCurvature_sub_augmentedFormanCurvature_of_isTemporalOrDiagonal`
- `formanCurvature_sub_augmentedFormanCurvature_of_isTemporalEdge`
- `formanCurvature_sub_augmentedFormanCurvature_of_isDiagonalEdge`
- `formanCurvature_ne_augmentedFormanCurvature_of_isTemporalEdge`
- `formanCurvature_ne_augmentedFormanCurvature_of_isDiagonalEdge`
- `formanCurvature_lt_augmentedFormanCurvature_of_isTemporalEdge`
- `formanCurvature_lt_augmentedFormanCurvature_of_isDiagonalEdge`
- `abs_discrepancy_isTemporalEdge_eq_hGapFactor`
- `abs_discrepancy_isDiagonalEdge_eq_hGapFactor`
- `prismDiscrepancy_nonvacuity_witness`

## Source correspondence

- `main.tex`:
  - `\label{cor:prism_specialization}` (i):
    `formanCurvature_eq_augmentedFormanCurvature_of_isSpatialEdge`.
  - `\label{cor:prism_specialization}` (ii) and `\label{eq:temp_diag_disc}`:
    `formanCurvature_sub_augmentedFormanCurvature_of_isTemporalOrDiagonal`,
    `formanCurvature_sub_augmentedFormanCurvature_of_isTemporalEdge`,
    `formanCurvature_sub_augmentedFormanCurvature_of_isDiagonalEdge`,
    `formanCurvature_ne_augmentedFormanCurvature_of_isTemporalEdge`,
    `formanCurvature_ne_augmentedFormanCurvature_of_isDiagonalEdge`.
  - `\label{eq:hg_decomp}`:
    `abs_discrepancy_isTemporalEdge_eq_hGapFactor`,
    `abs_discrepancy_isDiagonalEdge_eq_hGapFactor`.

## Formalization Notes

- In `main.tex` (`\label{cor:prism_specialization}` (ii)), the discrepancy formula inherits the
  sign flip from
  `\label{prop:discrepancy}`, writing `(1 - w(e))` instead of `(w(e) - 1)`. Moreover, the
  non-vanishing conclusion requires `(parallelFinset ... e).Nonempty` (since an empty parallel set
  gives zero discrepancy), and for diagonal edges `w(e) = (1 / 2) * g (edgeTimeGap e)` requires
  `(1 / 2) * g (edgeTimeGap e) ≠ 1` rather than `g (edgeTimeGap e) ≠ 1`.
- In `\label{eq:hg_decomp}`, the factorization `|F(e) - F_aug(e)| = hGapFactor (w e) * ...`
  additionally assumes `w e ≤ 1` (equivalently `g (edgeTimeGap e) ≤ 1` for temporal edges, and
  `(1 / 2) * g (edgeTimeGap e) ≤ 1` for diagonal edges).
-/

public section

namespace Papers.arxiv_2605_15685

section Specialization

variable {V : Type*} [LinearOrder V]

/-- Every shared vertex between an edge `e` of `C.spatiotemporalPrismComplex K` and a parallel edge
`e'` has default prism weight `1`. -/
theorem defaultPrismWeight_sharedVertex_eq_one [Nonempty (V × ℝ)]
    {C : ContactSequence V} {K : ℕ} {hK : (C.spatiotemporalPrismComplex K).faces.Finite}
    (g : ℝ → ℝ) {e e' : Finset (V × ℝ)}
    (he : e ∈ C.spatiotemporalPrismComplex K) (hcard : e.card = 2)
    (he' : e' ∈ parallelFinset (C.spatiotemporalPrismComplex K) hK e) :
    defaultPrismWeight g {sharedVertex e e'} = 1 := by
  have hpar : IsParallel (C.spatiotemporalPrismComplex K) e e' := mem_parallelFinset.mp he'
  have he'2 : e'.card = 2 := by rw [← hpar.card_eq, hcard]
  have hinter : (e ∩ e').Nonempty :=
    ((isParallel_one_simplex_iff he hpar.mem_right hcard he'2 hpar.ne').mp hpar).1
  have hcard1 : (e ∩ e').card = 1 := card_inter_eq_one_of_isParallel hpar hcard
  have hsing : ({sharedVertex e e'} : Finset (V × ℝ)) = e ∩ e' :=
    (Finset.eq_singleton_iff_unique_mem.mpr ⟨sharedVertex_mem_inter hinter, fun x hx ↦
      Finset.card_le_one.mp hcard1.le x hx (sharedVertex e e')
        (sharedVertex_mem_inter hinter)⟩).symm
  rw [hsing, defaultPrismWeight_def, ite_eq_left hcard1.le]

/-- On any spatial edge of `C.spatiotemporalPrismComplex K`, the original and augmented Forman–Ricci
curvatures with default prism weights coincide. -/
theorem formanCurvature_eq_augmentedFormanCurvature_of_isSpatialEdge
    {C : ContactSequence V} {K : ℕ} {g : ℝ → ℝ} (hg : ∀ {x : ℝ}, 0 < x → 0 < g x)
    {e : Finset (V × ℝ)} (he : C.IsSpatialEdge K e) :
    formanCurvature (C.spatiotemporalPrismComplex K) (defaultPrismWeight g) e =
      augmentedFormanCurvature (C.spatiotemporalPrismComplex K) (defaultPrismWeight g) e := by
  classical
  obtain ⟨he_mem, he_card, _⟩ := (ContactSequence.isSpatialEdge_def C K e).mp he
  have hne : Nonempty (V × ℝ) := ⟨(Finset.card_pos.mp (by omega : 0 < e.card)).choose⟩
  have hdiff := formanCurvature_sub_augmentedFormanCurvature_eq_factored
    (C.spatiotemporalPrismComplex K) (C.finite_faces_spatiotemporalPrismComplex K)
    (defaultPrismWeight g) (fun σ _ ↦ defaultPrismWeight_pos hg σ) he_mem he_card
  have hsum :
      (∑ e' ∈ parallelFinset (C.spatiotemporalPrismComplex K)
        (C.finite_faces_spatiotemporalPrismComplex K) e,
        Real.sqrt (defaultPrismWeight g e / defaultPrismWeight g e') *
          (defaultPrismWeight g e - defaultPrismWeight g {sharedVertex e e'})) = 0 := by
    refine Finset.sum_eq_zero fun e' he' ↦ ?_
    rw [defaultPrismWeight_spatial g he,
      defaultPrismWeight_sharedVertex_eq_one g he_mem he_card he', sub_self, mul_zero]
  rw [hsum] at hdiff
  exact sub_eq_zero.mp hdiff

/-- Closed-form discrepancy between original and augmented Forman–Ricci curvatures on a temporal
or diagonal edge of `C.spatiotemporalPrismComplex K` under default prism weights. -/
theorem formanCurvature_sub_augmentedFormanCurvature_of_isTemporalOrDiagonal
    {C : ContactSequence V} {K : ℕ} {g : ℝ → ℝ} (hg : ∀ {x : ℝ}, 0 < x → 0 < g x)
    {e : Finset (V × ℝ)} (he : C.IsTemporalEdge K e ∨ C.IsDiagonalEdge K e) :
    formanCurvature (C.spatiotemporalPrismComplex K) (defaultPrismWeight g) e -
        augmentedFormanCurvature (C.spatiotemporalPrismComplex K) (defaultPrismWeight g) e =
      ∑ e' ∈ parallelFinset (C.spatiotemporalPrismComplex K)
        (C.finite_faces_spatiotemporalPrismComplex K) e,
        Real.sqrt (defaultPrismWeight g e / defaultPrismWeight g e') *
          (defaultPrismWeight g e - 1) := by
  classical
  have hmem_card : e ∈ C.spatiotemporalPrismComplex K ∧ e.card = 2 := by
    rcases he with ht | hd
    · obtain ⟨h1, h2, _⟩ := (ContactSequence.isTemporalEdge_def C K e).mp ht
      exact ⟨h1, h2⟩
    · obtain ⟨h1, h2, _⟩ := (ContactSequence.isDiagonalEdge_def C K e).mp hd
      exact ⟨h1, h2⟩
  have hne : Nonempty (V × ℝ) :=
    ⟨(Finset.card_pos.mp (by omega : 0 < e.card)).choose⟩
  rw [formanCurvature_sub_augmentedFormanCurvature_eq_factored
    (C.spatiotemporalPrismComplex K) (C.finite_faces_spatiotemporalPrismComplex K)
    (defaultPrismWeight g) (fun σ _ ↦ defaultPrismWeight_pos hg σ) hmem_card.1 hmem_card.2]
  refine Finset.sum_congr rfl fun e' he' ↦ ?_
  rw [defaultPrismWeight_sharedVertex_eq_one g hmem_card.1 hmem_card.2 he']

/-- Specialization of the discrepancy formula to a temporal edge `e`, where
`defaultPrismWeight g e = g (edgeTimeGap e)`. -/
theorem formanCurvature_sub_augmentedFormanCurvature_of_isTemporalEdge
    {C : ContactSequence V} {K : ℕ} {g : ℝ → ℝ} (hg : ∀ {x : ℝ}, 0 < x → 0 < g x)
    {e : Finset (V × ℝ)} (he : C.IsTemporalEdge K e) :
    formanCurvature (C.spatiotemporalPrismComplex K) (defaultPrismWeight g) e -
        augmentedFormanCurvature (C.spatiotemporalPrismComplex K) (defaultPrismWeight g) e =
      ∑ e' ∈ parallelFinset (C.spatiotemporalPrismComplex K)
        (C.finite_faces_spatiotemporalPrismComplex K) e,
        Real.sqrt (g (edgeTimeGap e) / defaultPrismWeight g e') * (g (edgeTimeGap e) - 1) := by
  rw [formanCurvature_sub_augmentedFormanCurvature_of_isTemporalOrDiagonal hg (Or.inl he),
    defaultPrismWeight_temporal g he]

/-- Specialization of the discrepancy formula to a diagonal edge `e`, where
`defaultPrismWeight g e = (1 / 2 : ℝ) * g (edgeTimeGap e)`. -/
theorem formanCurvature_sub_augmentedFormanCurvature_of_isDiagonalEdge
    {C : ContactSequence V} {K : ℕ} {g : ℝ → ℝ} (hg : ∀ {x : ℝ}, 0 < x → 0 < g x)
    {e : Finset (V × ℝ)} (he : C.IsDiagonalEdge K e) :
    formanCurvature (C.spatiotemporalPrismComplex K) (defaultPrismWeight g) e -
        augmentedFormanCurvature (C.spatiotemporalPrismComplex K) (defaultPrismWeight g) e =
      ∑ e' ∈ parallelFinset (C.spatiotemporalPrismComplex K)
        (C.finite_faces_spatiotemporalPrismComplex K) e,
        Real.sqrt ((1 / 2 : ℝ) * g (edgeTimeGap e) / defaultPrismWeight g e') *
          ((1 / 2 : ℝ) * g (edgeTimeGap e) - 1) := by
  rw [formanCurvature_sub_augmentedFormanCurvature_of_isTemporalOrDiagonal hg (Or.inr he),
    defaultPrismWeight_diagonal g he]

private lemma sum_sqrt_div_mul_ne_zero {C : ContactSequence V} {K : ℕ} {g : ℝ → ℝ}
    (hg : ∀ {x : ℝ}, 0 < x → 0 < g x) {e : Finset (V × ℝ)}
    (hpar : (parallelFinset (C.spatiotemporalPrismComplex K)
      (C.finite_faces_spatiotemporalPrismComplex K) e).Nonempty)
    {a : ℝ} (ha : 0 < a) (hne : a ≠ 1) :
    (∑ e' ∈ parallelFinset (C.spatiotemporalPrismComplex K)
      (C.finite_faces_spatiotemporalPrismComplex K) e,
      Real.sqrt (a / defaultPrismWeight g e') * (a - 1)) ≠ 0 := by
  rw [← Finset.sum_mul]
  refine mul_ne_zero (Finset.sum_pos (fun e' _ ↦ ?_) hpar).ne' (sub_ne_zero.mpr hne)
  exact Real.sqrt_pos.mpr (div_pos ha (defaultPrismWeight_pos hg e'))

private lemma sum_sqrt_div_mul_neg {C : ContactSequence V} {K : ℕ} {g : ℝ → ℝ}
    (hg : ∀ {x : ℝ}, 0 < x → 0 < g x) {e : Finset (V × ℝ)}
    (hpar : (parallelFinset (C.spatiotemporalPrismComplex K)
      (C.finite_faces_spatiotemporalPrismComplex K) e).Nonempty)
    {a : ℝ} (ha : 0 < a) (hlt : a < 1) :
    (∑ e' ∈ parallelFinset (C.spatiotemporalPrismComplex K)
      (C.finite_faces_spatiotemporalPrismComplex K) e,
      Real.sqrt (a / defaultPrismWeight g e') * (a - 1)) < 0 := by
  rw [← Finset.sum_mul]
  refine mul_neg_of_pos_of_neg (Finset.sum_pos (fun e' _ ↦ ?_) hpar) (sub_neg.mpr hlt)
  exact Real.sqrt_pos.mpr (div_pos ha (defaultPrismWeight_pos hg e'))

/-- On a temporal edge with nonempty parallel-edge set and `g (edgeTimeGap e) ≠ 1`, the original
and augmented Forman–Ricci curvatures differ. -/
theorem formanCurvature_ne_augmentedFormanCurvature_of_isTemporalEdge
    {C : ContactSequence V} {K : ℕ} {g : ℝ → ℝ} (hg : ∀ {x : ℝ}, 0 < x → 0 < g x)
    {e : Finset (V × ℝ)} (he : C.IsTemporalEdge K e)
    (hpar : (parallelFinset (C.spatiotemporalPrismComplex K)
      (C.finite_faces_spatiotemporalPrismComplex K) e).Nonempty)
    (hne : g (edgeTimeGap e) ≠ 1) :
    formanCurvature (C.spatiotemporalPrismComplex K) (defaultPrismWeight g) e ≠
      augmentedFormanCurvature (C.spatiotemporalPrismComplex K) (defaultPrismWeight g) e := by
  intro heq
  have hdiff := formanCurvature_sub_augmentedFormanCurvature_of_isTemporalEdge hg he
  rw [heq, sub_self] at hdiff
  obtain ⟨_, _, _, hsnd⟩ := (ContactSequence.isTemporalEdge_def C K e).mp he
  have hgpos : 0 < g (edgeTimeGap e) :=
    hg (edgeTimeGap_pos_of_one_lt_snd_card (by omega))
  exact sum_sqrt_div_mul_ne_zero hg hpar hgpos hne hdiff.symm

/-- On a diagonal edge with nonempty parallel-edge set and `(1 / 2) * g (edgeTimeGap e) ≠ 1`, the
original and augmented Forman–Ricci curvatures differ. -/
theorem formanCurvature_ne_augmentedFormanCurvature_of_isDiagonalEdge
    {C : ContactSequence V} {K : ℕ} {g : ℝ → ℝ} (hg : ∀ {x : ℝ}, 0 < x → 0 < g x)
    {e : Finset (V × ℝ)} (he : C.IsDiagonalEdge K e)
    (hpar : (parallelFinset (C.spatiotemporalPrismComplex K)
      (C.finite_faces_spatiotemporalPrismComplex K) e).Nonempty)
    (hne : (1 / 2 : ℝ) * g (edgeTimeGap e) ≠ 1) :
    formanCurvature (C.spatiotemporalPrismComplex K) (defaultPrismWeight g) e ≠
      augmentedFormanCurvature (C.spatiotemporalPrismComplex K) (defaultPrismWeight g) e := by
  intro heq
  have hdiff := formanCurvature_sub_augmentedFormanCurvature_of_isDiagonalEdge hg he
  rw [heq, sub_self] at hdiff
  obtain ⟨_, _, _, hsnd⟩ := (ContactSequence.isDiagonalEdge_def C K e).mp he
  have hpos : 0 < (1 / 2 : ℝ) * g (edgeTimeGap e) :=
    mul_pos (by norm_num) (hg (edgeTimeGap_pos_of_one_lt_snd_card (by omega)))
  exact sum_sqrt_div_mul_ne_zero hg hpar hpos hne hdiff.symm

/-- On a temporal edge with nonempty parallel-edge set and `g (edgeTimeGap e) < 1`, the original
Forman–Ricci curvature is strictly less than the augmented Forman–Ricci curvature. -/
theorem formanCurvature_lt_augmentedFormanCurvature_of_isTemporalEdge
    {C : ContactSequence V} {K : ℕ} {g : ℝ → ℝ} (hg : ∀ {x : ℝ}, 0 < x → 0 < g x)
    {e : Finset (V × ℝ)} (he : C.IsTemporalEdge K e)
    (hpar : (parallelFinset (C.spatiotemporalPrismComplex K)
      (C.finite_faces_spatiotemporalPrismComplex K) e).Nonempty)
    (hlt : g (edgeTimeGap e) < 1) :
    formanCurvature (C.spatiotemporalPrismComplex K) (defaultPrismWeight g) e <
      augmentedFormanCurvature (C.spatiotemporalPrismComplex K) (defaultPrismWeight g) e := by
  rw [← sub_neg, formanCurvature_sub_augmentedFormanCurvature_of_isTemporalEdge hg he]
  obtain ⟨_, _, _, hsnd⟩ := (ContactSequence.isTemporalEdge_def C K e).mp he
  have hgpos : 0 < g (edgeTimeGap e) :=
    hg (edgeTimeGap_pos_of_one_lt_snd_card (by omega))
  exact sum_sqrt_div_mul_neg hg hpar hgpos hlt

/-- On a diagonal edge with nonempty parallel-edge set and `(1 / 2) * g (edgeTimeGap e) < 1`, the
original Forman–Ricci curvature is strictly less than the augmented Forman–Ricci curvature. -/
theorem formanCurvature_lt_augmentedFormanCurvature_of_isDiagonalEdge
    {C : ContactSequence V} {K : ℕ} {g : ℝ → ℝ} (hg : ∀ {x : ℝ}, 0 < x → 0 < g x)
    {e : Finset (V × ℝ)} (he : C.IsDiagonalEdge K e)
    (hpar : (parallelFinset (C.spatiotemporalPrismComplex K)
      (C.finite_faces_spatiotemporalPrismComplex K) e).Nonempty)
    (hlt : (1 / 2 : ℝ) * g (edgeTimeGap e) < 1) :
    formanCurvature (C.spatiotemporalPrismComplex K) (defaultPrismWeight g) e <
      augmentedFormanCurvature (C.spatiotemporalPrismComplex K) (defaultPrismWeight g) e := by
  rw [← sub_neg, formanCurvature_sub_augmentedFormanCurvature_of_isDiagonalEdge hg he]
  obtain ⟨_, _, _, hsnd⟩ := (ContactSequence.isDiagonalEdge_def C K e).mp he
  have hpos : 0 < (1 / 2 : ℝ) * g (edgeTimeGap e) :=
    mul_pos (by norm_num) (hg (edgeTimeGap_pos_of_one_lt_snd_card (by omega)))
  exact sum_sqrt_div_mul_neg hg hpar hpos hlt

/-- Time-gap modulation factorization of the absolute discrepancy on a temporal edge `e` with
`g (edgeTimeGap e) ≤ 1`. -/
theorem abs_discrepancy_isTemporalEdge_eq_hGapFactor
    {C : ContactSequence V} {K : ℕ} {g : ℝ → ℝ} (hg : ∀ {x : ℝ}, 0 < x → 0 < g x)
    {e : Finset (V × ℝ)} (he : C.IsTemporalEdge K e) (hle : g (edgeTimeGap e) ≤ 1) :
    |formanCurvature (C.spatiotemporalPrismComplex K) (defaultPrismWeight g) e -
        augmentedFormanCurvature (C.spatiotemporalPrismComplex K) (defaultPrismWeight g) e| =
      hGapFactor (g (edgeTimeGap e)) *
        ∑ e' ∈ parallelFinset (C.spatiotemporalPrismComplex K)
          (C.finite_faces_spatiotemporalPrismComplex K) e,
          (1 / Real.sqrt (defaultPrismWeight g e')) := by
  classical
  obtain ⟨he_mem, he_card, _⟩ := (ContactSequence.isTemporalEdge_def C K e).mp he
  have hne : Nonempty (V × ℝ) :=
    ⟨(Finset.card_pos.mp (by omega : 0 < e.card)).choose⟩
  have hw_e : defaultPrismWeight g e = g (edgeTimeGap e) := defaultPrismWeight_temporal g he
  have hfac := abs_formanCurvature_sub_augmentedFormanCurvature_eq_hGapFactor
    (C.spatiotemporalPrismComplex K) (C.finite_faces_spatiotemporalPrismComplex K)
    (defaultPrismWeight g) (fun σ _ ↦ defaultPrismWeight_pos hg σ) he_mem he_card
    (hw_e.symm ▸ hle) (fun e' he' ↦ defaultPrismWeight_sharedVertex_eq_one g he_mem he_card he')
  rwa [hw_e] at hfac

/-- Time-gap modulation factorization of the absolute discrepancy on a diagonal edge `e` with
`(1 / 2) * g (edgeTimeGap e) ≤ 1`. -/
theorem abs_discrepancy_isDiagonalEdge_eq_hGapFactor
    {C : ContactSequence V} {K : ℕ} {g : ℝ → ℝ} (hg : ∀ {x : ℝ}, 0 < x → 0 < g x)
    {e : Finset (V × ℝ)} (he : C.IsDiagonalEdge K e)
    (hle : (1 / 2 : ℝ) * g (edgeTimeGap e) ≤ 1) :
    |formanCurvature (C.spatiotemporalPrismComplex K) (defaultPrismWeight g) e -
        augmentedFormanCurvature (C.spatiotemporalPrismComplex K) (defaultPrismWeight g) e| =
      hGapFactor ((1 / 2 : ℝ) * g (edgeTimeGap e)) *
        ∑ e' ∈ parallelFinset (C.spatiotemporalPrismComplex K)
          (C.finite_faces_spatiotemporalPrismComplex K) e,
          (1 / Real.sqrt (defaultPrismWeight g e')) := by
  classical
  obtain ⟨he_mem, he_card, _⟩ := (ContactSequence.isDiagonalEdge_def C K e).mp he
  have hne : Nonempty (V × ℝ) :=
    ⟨(Finset.card_pos.mp (by omega : 0 < e.card)).choose⟩
  have hw_e : defaultPrismWeight g e = (1 / 2 : ℝ) * g (edgeTimeGap e) :=
    defaultPrismWeight_diagonal g he
  have hfac := abs_formanCurvature_sub_augmentedFormanCurvature_eq_hGapFactor
    (C.spatiotemporalPrismComplex K) (C.finite_faces_spatiotemporalPrismComplex K)
    (defaultPrismWeight g) (fun σ _ ↦ defaultPrismWeight_pos hg σ) he_mem he_card
    (hw_e.symm ▸ hle) (fun e' he' ↦ defaultPrismWeight_sharedVertex_eq_one g he_mem he_card he')
  rwa [hw_e] at hfac

end Specialization

section NonVacuity

private def witnessContactSequence : ContactSequence (Fin 3) where
  contacts := {((0 : Fin 3), (1 : Fin 3), (0 : ℝ)), ((1 : Fin 3), (2 : Fin 3), (0 : ℝ)),
    ((0 : Fin 3), (2 : Fin 3), (0 : ℝ)), ((0 : Fin 3), (1 : Fin 3), (1 : ℝ))}
  finite_contacts := by simp
  loopless := by
    rintro i j t h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> decide

private lemma mem_witness_activeTimes_iff {t : ℝ} :
    t ∈ witnessContactSequence.activeTimes ↔ t = 0 ∨ t = 1 := by
  rw [ContactSequence.mem_activeTimes_iff]
  constructor
  · rintro ⟨i, j, h⟩
    simp only [witnessContactSequence, Set.mem_insert_iff, Set.mem_singleton_iff,
      Prod.mk.injEq] at h
    rcases h with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, 1, by simp [witnessContactSequence]⟩
    · exact ⟨0, 1, by simp [witnessContactSequence]⟩

private lemma witness_activeTimesList_eq :
    witnessContactSequence.activeTimesList = [0, 1] := by
  have hfin : witnessContactSequence.activeTimesFinset = ({0, 1} : Finset ℝ) := by
    ext t
    rw [ContactSequence.mem_activeTimesFinset_iff, mem_witness_activeTimes_iff]
    simp
  have hlen : witnessContactSequence.activeTimesList.length = 2 := by
    rw [ContactSequence.activeTimesList_def, Finset.length_sort, hfin,
      Finset.card_pair (by norm_num)]
  obtain ⟨a, b, hab⟩ := List.length_eq_two.mp hlen
  have hsorted : witnessContactSequence.activeTimesList.SortedLT :=
    witnessContactSequence.activeTimesList_sortedLT
  rw [hab] at hsorted
  have hlt : a < b := List.pairwise_cons.mp hsorted.pairwise |>.1 b (by simp)
  have ha : a = 0 ∨ a = 1 :=
    mem_witness_activeTimes_iff.mp (ContactSequence.mem_activeTimesList_iff.mp (by rw [hab]; simp))
  have hb : b = 0 ∨ b = 1 :=
    mem_witness_activeTimes_iff.mp (ContactSequence.mem_activeTimesList_iff.mp (by rw [hab]; simp))
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · linarith
  · exact hab
  · linarith
  · linarith

private lemma mem_witness_activeTimePairs_iff {p : ℝ × ℝ} :
    p ∈ witnessContactSequence.activeTimePairs 1 ↔ p = (0, 1) := by
  rw [ContactSequence.mem_activeTimePairs_iff]
  constructor
  · rintro ⟨i, j, hi, hj, hpos, _, heq⟩
    simp only [witness_activeTimesList_eq, List.length_cons, List.length_nil] at hi hj
    have hi0 : i = 0 := by omega
    have hj1 : j = 1 := by omega
    subst hi0; subst hj1
    simpa [witness_activeTimesList_eq] using heq
  · rintro rfl
    refine ⟨0, 1, by simp [witness_activeTimesList_eq], by simp [witness_activeTimesList_eq],
      by omega, by omega, by simp [witness_activeTimesList_eq]⟩

private lemma two_notMem_witness_activeVerticesAt_one :
    (2 : Fin 3) ∉ witnessContactSequence.activeVerticesAt 1 := by
  rw [ContactSequence.mem_activeVerticesAt_iff]
  rintro ⟨w, hw⟩
  rw [ContactSequence.instantaneousGraph_adj] at hw
  simp only [witnessContactSequence, Set.mem_insert_iff, Set.mem_singleton_iff,
    Prod.mk.injEq] at hw
  rcases hw with (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) |
    (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;>
    first | (exfalso; linarith) | exact absurd h1 (by decide) | exact absurd h2 (by decide)

private lemma witness_spatial_edge_mem {i j : Fin 3} (hij : i ≠ j)
    (hadj : (witnessContactSequence.instantaneousGraph 0).Adj i j) :
    ({(i, (0 : ℝ)), (j, (0 : ℝ))} : Finset (Fin 3 × ℝ)) ∈
      witnessContactSequence.spatiotemporalPrismComplex 1 := by
  refine (IsConcreteLE.le_iff.mp
    (witnessContactSequence.spacetimeFlagComplex_le_spatiotemporalPrismComplex 1 0)) ?_
  rw [ContactSequence.mem_spacetimeFlagComplex_iff]
  refine ⟨?_, fun p hp ↦ ?_⟩
  · have himg : ({(i, (0 : ℝ)), (j, (0 : ℝ))} : Finset (Fin 3 × ℝ)).image Prod.fst = {i, j} := by
      rw [Finset.image_insert, Finset.image_singleton]
    rw [himg]
    exact (ContactSequence.pair_mem_spatialFlagComplex_iff hij).mpr hadj
  · rcases Finset.mem_insert.mp hp with rfl | hp'
    · rfl
    · rw [Finset.mem_singleton.mp hp']

private lemma witness_parallel_zero_two {e : Finset (Fin 3 × ℝ)}
    (he : e ∈ witnessContactSequence.spatiotemporalPrismComplex 1) (he2 : e.card = 2)
    (h0 : ((0 : Fin 3), (0 : ℝ)) ∈ e) (h1 : ∃ p ∈ e, p.2 = 1) :
    IsParallel (witnessContactSequence.spatiotemporalPrismComplex 1)
      e {((0 : Fin 3), (0 : ℝ)), ((2 : Fin 3), (0 : ℝ))} := by
  have he' : ({((0 : Fin 3), (0 : ℝ)), ((2 : Fin 3), (0 : ℝ))} : Finset (Fin 3 × ℝ)) ∈
      witnessContactSequence.spatiotemporalPrismComplex 1 :=
    witness_spatial_edge_mem (by decide)
      (ContactSequence.instantaneousGraph_adj.mpr (Or.inl (by simp [witnessContactSequence])))
  have he'2 : ({((0 : Fin 3), (0 : ℝ)), ((2 : Fin 3), (0 : ℝ))} : Finset (Fin 3 × ℝ)).card = 2 :=
    Finset.card_pair (by decide)
  have hne : e ≠ {((0 : Fin 3), (0 : ℝ)), ((2 : Fin 3), (0 : ℝ))} := by
    intro h
    obtain ⟨p, hp, hp1⟩ := h1
    rw [h] at hp
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact absurd hp1 (by norm_num)
    · rw [Finset.mem_singleton.mp hp'] at hp1
      exact absurd hp1 (by norm_num)
  refine (isParallel_one_simplex_iff he he' he2 he'2 hne).mpr ⟨⟨(0, 0), Finset.mem_inter.mpr
    ⟨h0, Finset.mem_insert_self _ _⟩⟩, ?_⟩
  rintro ⟨β, hβ, -, heβ, he'β⟩
  obtain ⟨p, hp, hp1⟩ := h1
  have hpβ : p ∈ β := heβ.subset hp
  have h0β : ((0 : Fin 3), (0 : ℝ)) ∈ β := he'β.subset (Finset.mem_insert_self _ _)
  have h2β : ((2 : Fin 3), (0 : ℝ)) ∈ β := he'β.subset (by simp)
  rcases ContactSequence.mem_spatiotemporalPrismComplex_iff.mp hβ with
    ⟨t, -, hβt⟩ | ⟨pair, hpair, hβp⟩
  · have ht0 : (0 : ℝ) = t := (ContactSequence.mem_spacetimeFlagComplex_iff.mp hβt).2 _ h0β
    have ht1 : (1 : ℝ) = t := hp1 ▸ (ContactSequence.mem_spacetimeFlagComplex_iff.mp hβt).2 _ hpβ
    exact absurd (ht0.trans ht1.symm) (by norm_num)
  · rw [mem_witness_activeTimePairs_iff] at hpair
    subst hpair
    obtain ⟨σ, hσ, hβσ⟩ := ContactSequence.mem_prismStack_iff.mp hβp
    have h2σ : (2 : Fin 3) ∈ σ :=
      fst_image_subset_of_mem_hatcherPrism hβσ (Finset.mem_image.mpr ⟨(2, 0), h2β, rfl⟩)
    have h2act : (2 : Fin 3) ∈ witnessContactSequence.activeVerticesAt 1 :=
      (ContactSequence.mem_spatialFlagComplex_iff.mp
        (PreAbstractSimplicialComplex.mem_inf.mp hσ).2).2.1 h2σ
    exact two_notMem_witness_activeVerticesAt_one h2act

private lemma edgeTimeGap_pair_zero_one (a b : Fin 3) :
    edgeTimeGap ({(a, (0 : ℝ)), (b, (1 : ℝ))} : Finset (Fin 3 × ℝ)) = 1 := by
  have himg : ({(a, (0 : ℝ)), (b, (1 : ℝ))} : Finset (Fin 3 × ℝ)).image Prod.snd = {0, 1} := by
    rw [Finset.image_insert, Finset.image_singleton]
  have hne : (({(a, (0 : ℝ)), (b, (1 : ℝ))} : Finset (Fin 3 × ℝ)).image Prod.snd).Nonempty := by
    rw [himg]; exact Finset.insert_nonempty _ _
  rw [edgeTimeGap_def, dite_eq_left hne]
  have hmax :
      (({(a, (0 : ℝ)), (b, (1 : ℝ))} : Finset (Fin 3 × ℝ)).image Prod.snd).max' hne = 1 := by
    refine le_antisymm ?_ ?_
    · refine Finset.max'_le _ _ _ fun y hy ↦ ?_
      rw [himg] at hy
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · norm_num
      · rw [Finset.mem_singleton.mp hy']
    · exact Finset.le_max' _ _ (himg ▸ by simp)
  have hmin :
      (({(a, (0 : ℝ)), (b, (1 : ℝ))} : Finset (Fin 3 × ℝ)).image Prod.snd).min' hne = 0 := by
    refine le_antisymm ?_ ?_
    · exact Finset.min'_le _ _ (himg ▸ Finset.mem_insert_self _ _)
    · refine Finset.le_min' _ _ _ fun y hy ↦ ?_
      rw [himg] at hy
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · norm_num
      · rw [Finset.mem_singleton.mp hy']; norm_num
  rw [hmax, hmin, sub_zero]

/-- Joint non-vacuity witness on a `3`-node contact sequence (`K = 1`, `g(x) = 1 / (1 + x)`)
realizing a spatial edge with `F = F_aug`, a temporal edge with `F ≠ F_aug` and `F < F_aug`, and a
diagonal edge with `F ≠ F_aug` and `F < F_aug`. -/
theorem prismDiscrepancy_nonvacuity_witness :
    ∃ (C : ContactSequence (Fin 3)) (K : ℕ) (g : ℝ → ℝ)
      (eSp eTp eDg : Finset (Fin 3 × ℝ)),
      (∀ {x : ℝ}, 0 < x → 0 < g x) ∧
      C.IsSpatialEdge K eSp ∧
      formanCurvature (C.spatiotemporalPrismComplex K) (defaultPrismWeight g) eSp =
        augmentedFormanCurvature (C.spatiotemporalPrismComplex K) (defaultPrismWeight g) eSp ∧
      C.IsTemporalEdge K eTp ∧
      formanCurvature (C.spatiotemporalPrismComplex K) (defaultPrismWeight g) eTp ≠
        augmentedFormanCurvature (C.spatiotemporalPrismComplex K) (defaultPrismWeight g) eTp ∧
      formanCurvature (C.spatiotemporalPrismComplex K) (defaultPrismWeight g) eTp <
        augmentedFormanCurvature (C.spatiotemporalPrismComplex K) (defaultPrismWeight g) eTp ∧
      C.IsDiagonalEdge K eDg ∧
      formanCurvature (C.spatiotemporalPrismComplex K) (defaultPrismWeight g) eDg ≠
        augmentedFormanCurvature (C.spatiotemporalPrismComplex K) (defaultPrismWeight g) eDg ∧
      formanCurvature (C.spatiotemporalPrismComplex K) (defaultPrismWeight g) eDg <
        augmentedFormanCurvature (C.spatiotemporalPrismComplex K) (defaultPrismWeight g) eDg := by
  let g : ℝ → ℝ := fun x ↦ 1 / (1 + x)
  have hg : ∀ {x : ℝ}, 0 < x → 0 < g x := fun hx ↦ by positivity
  let eSp : Finset (Fin 3 × ℝ) := {(0, 0), (1, 0)}
  let eTp : Finset (Fin 3 × ℝ) := {(0, 0), (0, 1)}
  let eDg : Finset (Fin 3 × ℝ) := {(0, 0), (1, 1)}
  have hSp : witnessContactSequence.IsSpatialEdge 1 eSp := by
    rw [ContactSequence.isSpatialEdge_def]
    refine ⟨witness_spatial_edge_mem (by decide)
      (ContactSequence.instantaneousGraph_adj.mpr (Or.inl (by simp [witnessContactSequence]))),
      Finset.card_pair (by decide), ?_⟩
    have himg : eSp.image Prod.snd = {0} := by
      ext y; simp [eSp]
    rw [himg, Finset.card_singleton]
  have hTp : witnessContactSequence.IsTemporalEdge 1 eTp := by
    refine ContactSequence.isTemporalEdge_iff.mpr ⟨0, 0, 1,
      mem_witness_activeTimePairs_iff.mpr rfl,
      ContactSequence.mem_activeVerticesAt_iff.mpr ⟨1,
        ContactSequence.instantaneousGraph_adj.mpr (Or.inl (by simp [witnessContactSequence]))⟩,
      ContactSequence.mem_activeVerticesAt_iff.mpr ⟨1,
        ContactSequence.instantaneousGraph_adj.mpr (Or.inl (by simp [witnessContactSequence]))⟩,
      rfl⟩
  have hDg : witnessContactSequence.IsDiagonalEdge 1 eDg := by
    refine ContactSequence.isDiagonalEdge_iff.mpr ⟨0, 1, 0, 1,
      mem_witness_activeTimePairs_iff.mpr rfl, by norm_num, by decide,
      ContactSequence.instantaneousGraph_adj.mpr (Or.inl (by simp [witnessContactSequence])),
      ContactSequence.instantaneousGraph_adj.mpr (Or.inl (by simp [witnessContactSequence])),
      rfl⟩
  obtain ⟨hTp_mem, hTp_card, _⟩ := (ContactSequence.isTemporalEdge_def _ _ _).mp hTp
  obtain ⟨hDg_mem, hDg_card, _⟩ := (ContactSequence.isDiagonalEdge_def _ _ _).mp hDg
  have hparTp : (parallelFinset (witnessContactSequence.spatiotemporalPrismComplex 1)
      (witnessContactSequence.finite_faces_spatiotemporalPrismComplex 1) eTp).Nonempty :=
    ⟨{(0, 0), (2, 0)}, mem_parallelFinset.mpr (witness_parallel_zero_two hTp_mem hTp_card
      (Finset.mem_insert_self _ _) ⟨(0, 1), by simp [eTp], rfl⟩)⟩
  have hparDg : (parallelFinset (witnessContactSequence.spatiotemporalPrismComplex 1)
      (witnessContactSequence.finite_faces_spatiotemporalPrismComplex 1) eDg).Nonempty :=
    ⟨{(0, 0), (2, 0)}, mem_parallelFinset.mpr (witness_parallel_zero_two hDg_mem hDg_card
      (Finset.mem_insert_self _ _) ⟨(1, 1), by simp [eDg], rfl⟩)⟩
  have hgapTp : g (edgeTimeGap eTp) = 1 / 2 := by
    dsimp [g, eTp]; rw [edgeTimeGap_pair_zero_one]; norm_num
  have hgapDg : (1 / 2 : ℝ) * g (edgeTimeGap eDg) = 1 / 4 := by
    dsimp [g, eDg]; rw [edgeTimeGap_pair_zero_one]; norm_num
  refine ⟨witnessContactSequence, 1, g, eSp, eTp, eDg, hg, hSp,
    formanCurvature_eq_augmentedFormanCurvature_of_isSpatialEdge hg hSp,
    hTp,
    formanCurvature_ne_augmentedFormanCurvature_of_isTemporalEdge hg hTp hparTp
      (by rw [hgapTp]; norm_num),
    formanCurvature_lt_augmentedFormanCurvature_of_isTemporalEdge hg hTp hparTp
      (by rw [hgapTp]; norm_num),
    hDg,
    formanCurvature_ne_augmentedFormanCurvature_of_isDiagonalEdge hg hDg hparDg
      (by rw [hgapDg]; norm_num),
    formanCurvature_lt_augmentedFormanCurvature_of_isDiagonalEdge hg hDg hparDg
      (by rw [hgapDg]; norm_num)⟩

end NonVacuity

end Papers.arxiv_2605_15685

end
