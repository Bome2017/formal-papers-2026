module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Grimmer, Sunghyeon Jo, Chanwoo
   Park, "On Minimax Optimality and Uniqueness of Fixed-Step First-Order Methods for Smooth
   Convex Optimization", arXiv:2609.07671, https://arxiv.org/abs/2609.07671. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Papers.arxiv_2609_07671.Defs

import PaperLib.Optimization.Convex.SmoothInterpolation.Basic
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Primal PEP Gram–Interpolation Equivalences and Objective Boundedness

Gram-matrix factorization, Taylor–Hendrickx–Glineur smooth-convex interpolation equivalences for
`d ≥ N + 2`, primal feasibility of the zero trace, and primal objective boundedness for fixed-step
first-order methods (`arXiv:2609.07671`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_07671.zero_isDistPrimalPEPFeasible`,
  `Papers.arxiv_2609_07671.zero_isGradPrimalPEPFeasible`,
  `Papers.arxiv_2609_07671.zero_isLemniPrimalPEPFeasible`: feasibility of `(0, 0)` in all three
  primal PEPs.
* `Papers.arxiv_2609_07671.bddAbove_distPrimalPEP`,
  `Papers.arxiv_2609_07671.bddAbove_gradPrimalPEP`,
  `Papers.arxiv_2609_07671.bddAbove_lemniPrimalPEP`: finite upper bounds on all three primal PEP
  objectives.
* `Papers.arxiv_2609_07671.nonempty_probClassDist`,
  `Papers.arxiv_2609_07671.nonempty_probClassSubopt`,
  `Papers.arxiv_2609_07671.trace_of_smooth_convex`: nonemptiness of problem classes and
  extraction of feasible primal PEP traces from `1`-smooth convex instances.
* `Papers.arxiv_2609_07671.worstCaseDistToSubopt_le_distPrimalPEPVal`,
  `Papers.arxiv_2609_07671.worstCaseSuboptToGrad_le_gradPrimalPEPVal`,
  `Papers.arxiv_2609_07671.worstCaseDistToGrad_le_lemniPrimalPEPVal`,
  `Papers.arxiv_2609_07671.worstCaseDistToSubopt_eq_distPrimalPEPVal`,
  `Papers.arxiv_2609_07671.worstCaseSuboptToGrad_eq_gradPrimalPEPVal`,
  `Papers.arxiv_2609_07671.worstCaseDistToGrad_eq_lemniPrimalPEPVal`: general upper bounds and
  exact Gram–interpolation equivalences for `N + 2 ≤ d`.

## Source correspondence

Formalizes primal PEP equivalences and boundedness from `arXiv:2609.07671`
(`arXiv:2609.07671`):
* `contents/preliminaries.tex`, `contents/ogmg.tex`, and `contents/lemniscate.tex`.
* `appendix/strong_duality.tex`: primal zero-trace feasibility and inductive iterate/gradient
  bounds.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_07671

open Matrix Set

/-! ### 0. Smooth-convex interpolation slack and Hilbert-space extension helpers -/

section SmoothInterpLocal

/-- Affine smooth-convexity interpolation slack
`fVal i - fVal j - ⟪g j, x i - x j⟫ - 1 / (2 * L) * ‖g i - g j‖ ^ 2`. -/
noncomputable def smoothInterpSlack {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : ℝ) (fVal : ι → ℝ) (g x : ι → E) (i j : ι) : ℝ :=
  fVal i - fVal j - inner ℝ (g j) (x i - x j) - (1 / (2 * L)) * ‖g i - g j‖ ^ 2

theorem smoothInterpSlack_def {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : ℝ) (fVal : ι → ℝ) (g x : ι → E) (i j : ι) :
    smoothInterpSlack L fVal g x i j =
      fVal i - fVal j - inner ℝ (g j) (x i - x j) - (1 / (2 * L)) * ‖g i - g j‖ ^ 2 := by rfl

theorem smoothInterpSlack_apply {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : ℝ) (fVal : ι → ℝ) (g x : ι → E) (i j : ι) :
    smoothInterpSlack L fVal g x i j =
      fVal i - fVal j - inner ℝ (g j) (x i - x j) - (1 / (2 * L)) * ‖g i - g j‖ ^ 2 := by rfl

@[simp]
theorem smoothInterpSlack_self {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : ℝ) (fVal : ι → ℝ) (g x : ι → E) (i : ι) :
    smoothInterpSlack L fVal g x i i = 0 := by
  simp [smoothInterpSlack_apply]

private lemma norm_sub_le_mul_norm_of_slack_nonneg {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : ℝ} (hL : 0 < L) {fVal : ι → ℝ} {g x : ι → E} {i j : ι}
    (hij : 0 ≤ smoothInterpSlack L fVal g x i j)
    (hji : 0 ≤ smoothInterpSlack L fVal g x j i) :
    ‖g i - g j‖ ≤ L * ‖x i - x j‖ := by
  rw [smoothInterpSlack_apply] at hij hji
  have hsub : x j - x i = -(x i - x j) := by abel
  have hgnorm : ‖g j - g i‖ = ‖g i - g j‖ := norm_sub_rev _ _
  rw [hsub, inner_neg_right, hgnorm] at hji
  have hsum : (1 / L) * ‖g i - g j‖ ^ 2 ≤ inner ℝ (g i - g j) (x i - x j) := by
    rw [inner_sub_left]
    have halg : (1 / L) * ‖g i - g j‖ ^ 2 =
        (1 / (2 * L)) * ‖g i - g j‖ ^ 2 + (1 / (2 * L)) * ‖g i - g j‖ ^ 2 := by
      field_simp [hL.ne']; ring
    linarith
  have hcs := hsum.trans (real_inner_le_norm (g i - g j) (x i - x j))
  by_cases hg : g i = g j
  · simp only [hg, sub_self, norm_zero]; positivity
  · have hpos : 0 < ‖g i - g j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hg)
    have hsq : (1 / L) * ‖g i - g j‖ ^ 2 = (1 / L * ‖g i - g j‖) * ‖g i - g j‖ := by ring
    have hle : 1 / L * ‖g i - g j‖ ≤ ‖x i - x j‖ :=
      le_of_mul_le_mul_right (by linarith) hpos
    calc
      ‖g i - g j‖ = L * (1 / L * ‖g i - g j‖) := by field_simp [hL.ne']
      _ ≤ L * ‖x i - x j‖ := mul_le_mul_of_nonneg_left hle hL.le

private lemma isMinOn_univ_iff_gradient_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L : ℝ} {f : E → ℝ}
    (hconv : ConvexOn ℝ univ f) (hlip : TauCeti.HasLipschitzGrad L f (gradient f))
    (xStar : E) :
    IsMinOn f univ xStar ↔ gradient f xStar = 0 := by
  refine ⟨fun hmin ↦ hlip.grad_eq_zero_of_isMin hmin, fun hg y _ ↦ ?_⟩
  have hle := hconv.add_inner_le_of_hasFDerivAt (hlip.hasFDerivAt xStar) y
  rw [hg, inner_zero_left, add_zero] at hle
  exact hle

private lemma smoothInterpSlack_nonneg_of_gradient {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L : ℝ} (hL : 0 < L) {f : E → ℝ}
    (hconv : ConvexOn ℝ univ f) (hlip : TauCeti.HasLipschitzGrad L f (gradient f))
    {fVal : ι → ℝ} {gVal xVal : ι → E}
    (hinterp : ∀ a : ι, f (xVal a) = fVal a ∧ gradient f (xVal a) = gVal a) (i j : ι) :
    0 ≤ smoothInterpSlack L fVal gVal xVal i j := by
  have hi :=
    (PaperLib.Optimization.isSmoothConvexInterpolable_iff.mp
      (PaperLib.Optimization.isSmoothConvexInterpolable_of_convexOn_hasLipschitzGrad
        hL hconv hlip xVal)) i j
  rw [(hinterp i).1, (hinterp j).1, (hinterp i).2, (hinterp j).2] at hi
  rw [smoothInterpSlack_apply]
  linarith

private lemma exists_smooth_convex_interpolant_isMinOn_iff {ι E : Type*} [Finite ι] [Nonempty ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {L : ℝ} (hL : 0 < L) (fVal : ι → ℝ) (gVal xVal : ι → E) (iStar : ι) :
    (∃ f : E → ℝ, ConvexOn ℝ univ f ∧ TauCeti.HasLipschitzGrad L f (gradient f) ∧
        IsMinOn f univ (xVal iStar) ∧
        ∀ a : ι, f (xVal a) = fVal a ∧ gradient f (xVal a) = gVal a) ↔
      gVal iStar = 0 ∧ ∀ i j : ι, 0 ≤ smoothInterpSlack L fVal gVal xVal i j := by
  constructor
  · rintro ⟨f, hconv, hlip, hmin, hinterp⟩
    refine ⟨?_, smoothInterpSlack_nonneg_of_gradient hL hconv hlip hinterp⟩
    rw [← (hinterp iStar).2]
    exact (isMinOn_univ_iff_gradient_eq_zero hconv hlip (xVal iStar)).mp hmin
  · rintro ⟨hg0, hslack⟩
    have hint : PaperLib.Optimization.IsSmoothConvexInterpolable L xVal gVal fVal :=
      PaperLib.Optimization.isSmoothConvexInterpolable_iff.mpr fun i j ↦ by
        have hij := hslack i j
        rw [smoothInterpSlack_apply] at hij
        linarith
    obtain ⟨f, gExt, hconv, hsmooth, hfval, hgval⟩ :=
      (PaperLib.Optimization.isSmoothConvexInterpolable_iff_exists_convexOn_hasLipschitzGrad
        hL xVal gVal fVal).mp hint
    have hgrad : gExt = gradient f := funext fun z ↦
      (PaperLib.Optimization.HasLipschitzGrad.gradient_eq hsmooth z).symm
    subst hgrad
    have hmin : IsMinOn f univ (xVal iStar) :=
      (isMinOn_univ_iff_gradient_eq_zero hconv hsmooth (xVal iStar)).mpr
        ((hgval iStar).trans hg0)
    exact ⟨f, hconv, hsmooth, hmin, fun a ↦ ⟨hfval a, hgval a⟩⟩

end SmoothInterpLocal

/-! ### 1. Gram–interpolation equivalence, primal feasibility, and primal boundedness -/

section GramInterpolation

/-- Rewrites `pepSlack W F (Matrix.gram ℝ P) i j` as `smoothInterpSlack 1` along the
shifted iterate trajectory induced by `P`. -/
theorem pepSlack_gram_eq_smoothInterpSlack {N : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (F : Fin (N + 1) → ℝ)
    (P : Unit ⊕ Fin (N + 1) → H) (fStar : ℝ) (xStar : H)
    (i j : Option (Fin (N + 1))) :
    let fVal : Option (Fin (N + 1)) → ℝ := fun a ↦ fStar + pepFunVal F a
    let gVal : Option (Fin (N + 1)) → H := fun
      | none => 0
      | some k => P (.inr k)
    let xVal : Option (Fin (N + 1)) → H := fun
      | none => xStar
      | some k => xStar + P (.inl ()) - ∑ l ∈ Finset.Iio k, W k l • P (.inr l)
    pepSlack W F (Matrix.gram ℝ P) i j =
      smoothInterpSlack 1 fVal gVal xVal i j := by
  intro fVal gVal xVal
  have hgram : ∀ x y : Unit ⊕ Fin (N + 1) → ℝ,
      dotProduct x ((Matrix.gram ℝ P).mulVec y) =
        inner ℝ (∑ u, x u • P u) (∑ u, y u • P u) := fun x y ↦ by
    simpa only [star_trivial] using Matrix.star_dotProduct_gram_mulVec P x y
  have hGrad : ∀ a : Option (Fin (N + 1)),
      ∑ u : Unit ⊕ Fin (N + 1), pepGradCoord a u • P u = gVal a := by
    rintro (_ | k)
    · simp [gVal]
    · rw [Fintype.sum_sum_type, Fintype.sum_unique, PUnit.default_eq_unit]
      have h0 : pepGradCoord (some k) (.inl ()) = 0 := by simp [pepGradCoord_some]
      have h1 : ∑ l : Fin (N + 1), pepGradCoord (some k) (.inr l) • P (.inr l) = P (.inr k) := by
        rw [Finset.sum_eq_single k]
        · rw [pepGradCoord_some, stdBasis_apply_same, one_smul]
        · intro l _ hlk
          rw [pepGradCoord_some, stdBasis_apply_ne (fun h ↦ hlk (Sum.inr.inj h)), zero_smul]
        · intro hk; exact (hk (Finset.mem_univ k)).elim
      rw [h0, zero_smul, zero_add, h1]
  have hIter : ∀ a : Option (Fin (N + 1)),
      ∑ u : Unit ⊕ Fin (N + 1), pepIterCoord W a u • P u = xVal a - xStar := by
    rintro (_ | k)
    · simp [xVal]
    · rw [Fintype.sum_sum_type, Fintype.sum_unique, PUnit.default_eq_unit,
        pepIterCoord_some_inl, one_smul]
      have hsum : ∑ l : Fin (N + 1), pepIterCoord W (some k) (.inr l) • P (.inr l) =
          -∑ l ∈ Finset.Iio k, W k l • P (.inr l) := by
        simp only [pepIterCoord_some_inr, ite_smul, neg_smul, zero_smul]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_neg_distrib]
        have hflt : Finset.univ.filter (· < k) = Finset.Iio k := by ext l; simp
        rw [hflt]
      rw [hsum]; dsimp [xVal]; abel
  have hSubGrad : ∀ a b : Option (Fin (N + 1)),
      ∑ u, (pepGradCoord a - pepGradCoord b) u • P u = gVal a - gVal b := fun a b ↦ by
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, hGrad]
  have hSubIter : ∀ a b : Option (Fin (N + 1)),
      ∑ u, (pepIterCoord W a - pepIterCoord W b) u • P u = xVal a - xVal b := fun a b ↦ by
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, hIter]; abel
  rw [pepSlack_def, smoothInterpSlack_apply, hgram, hgram, hGrad, hSubIter, hSubGrad,
    real_inner_self_eq_norm_sq]
  dsimp [fVal]; ring

private lemma exists_gram_factorization {N d : ℕ} (hd : N + 2 ≤ d)
    {G : Matrix (Unit ⊕ Fin (N + 1)) (Unit ⊕ Fin (N + 1)) ℝ} (hG : G.PosSemidef) :
    ∃ P : Unit ⊕ Fin (N + 1) → EuclideanSpace ℝ (Fin d), Matrix.gram ℝ P = G := by
  have hcard : Fintype.card (Unit ⊕ Fin (N + 1)) ≤ Fintype.card (Fin d) := by
    simp only [Fintype.card_sum, Fintype.card_unique, Fintype.card_fin]; omega
  have hrank : G.rank ≤ Fintype.card (Fin d) := (Matrix.rank_le_card_width G).trans hcard
  obtain ⟨A, hA⟩ := hG.exists_eq_conjTranspose_mul_self_of_rank_le hrank
  refine ⟨fun u ↦ WithLp.toLp 2 (fun r ↦ A r u), ?_⟩
  ext u v
  rw [Matrix.gram_apply, PiLp.inner_apply, hA, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun r _ ↦ by
    simp only [RCLike.inner_apply, conj_trivial, conjTranspose_apply, star_trivial, mul_comm]

/-- The zero trace `(0, 0)` is feasible in the distance-to-suboptimality primal PEP. -/
theorem zero_isDistPrimalPEPFeasible {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    IsDistPrimalPEPFeasible W 0 0 := by
  rw [isDistPrimalPEPFeasible_def]
  exact ⟨fun i j _ ↦ by cases i <;> cases j <;> simp [pepSlack_def],
    by simp [pepDistNorm_apply], PosSemidef.zero⟩

/-- The zero trace `(0, 0)` is feasible in the suboptimality-to-gradient primal PEP. -/
theorem zero_isGradPrimalPEPFeasible {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    IsGradPrimalPEPFeasible W 0 0 := by
  rw [isGradPrimalPEPFeasible_def]
  exact ⟨fun i j _ ↦ by cases i <;> cases j <;> simp [pepSlack_def],
    by simp [pepSuboptNorm_apply], PosSemidef.zero⟩

/-- The zero trace `(0, 0)` is feasible in the distance-to-gradient primal PEP. -/
theorem zero_isLemniPrimalPEPFeasible {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    IsLemniPrimalPEPFeasible W 0 0 := by
  rw [isLemniPrimalPEPFeasible_def, ← isDistPrimalPEPFeasible_def]
  exact zero_isDistPrimalPEPFeasible W

private def primalDistIterBound {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    Fin (N + 1) → ℝ
  | ⟨k, hk⟩ =>
    2 + ∑ j : Fin k, |W ⟨k, hk⟩ ⟨j.1, j.2.trans hk⟩| *
      primalDistIterBound W ⟨j.1, j.2.trans hk⟩
termination_by k => k.1

private lemma primalDistIterBound_eq {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (k : Fin (N + 1)) :
    primalDistIterBound W k =
      2 + ∑ j ∈ Finset.Iio k, |W k j| * primalDistIterBound W j := by
  rcases k with ⟨k, hk⟩; rw [primalDistIterBound]; congr 1
  refine Finset.sum_bij (fun (j : Fin k) _ ↦ (⟨j.1, j.2.trans hk⟩ : Fin (N + 1))) ?_ ?_ ?_ ?_
  · intro j _; simp [Fin.lt_def, j.2]
  · intro i _ j _ hij; exact Fin.ext (Fin.mk.inj hij)
  · intro j hj; exact ⟨⟨j.1, Fin.lt_def.mp (Finset.mem_Iio.mp hj)⟩, Finset.mem_univ _, rfl⟩
  · intro _ _; rfl

private lemma primalDistIterBound_nonneg {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (k : Fin (N + 1)) : 0 ≤ primalDistIterBound W k := by
  suffices ∀ (m : ℕ) (k : Fin (N + 1)), k.1 = m → 0 ≤ primalDistIterBound W k from this k.1 k rfl
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro k hm; rw [primalDistIterBound_eq]
    have hsum : 0 ≤ ∑ j ∈ Finset.Iio k, |W k j| * primalDistIterBound W j :=
      Finset.sum_nonneg fun j hj ↦ mul_nonneg (abs_nonneg _)
        (ih j.1 (hm ▸ Fin.lt_def.mp (Finset.mem_Iio.mp hj)) j rfl)
    linarith

private lemma dist_primal_bounds {N : ℕ} {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {F : Fin (N + 1) → ℝ} {G : Matrix (Unit ⊕ Fin (N + 1)) (Unit ⊕ Fin (N + 1)) ℝ}
    (hslack : ∀ i j : Option (Fin (N + 1)), i ≠ j → 0 ≤ pepSlack W F G i j)
    (hdist : 0 ≤ pepDistNorm G) (hG : G.PosSemidef) :
    F (Fin.last N) ≤ (primalDistIterBound W (Fin.last N)) ^ 2 ∧
      (1 / 2 : ℝ) * G (.inr (Fin.last N)) (.inr (Fin.last N)) ≤
        (primalDistIterBound W (Fin.last N)) ^ 2 := by
  obtain ⟨P, hP⟩ := exists_gram_factorization (d := N + 2) le_rfl hG
  let fVal : Option (Fin (N + 1)) → ℝ := fun a ↦ 0 + pepFunVal F a
  let gVal : Option (Fin (N + 1)) → EuclideanSpace ℝ (Fin (N + 2)) := fun
    | none => 0
    | some k => P (.inr k)
  let xVal : Option (Fin (N + 1)) → EuclideanSpace ℝ (Fin (N + 2)) := fun
    | none => 0
    | some k => 0 + P (.inl ()) - ∑ l ∈ Finset.Iio k, W k l • P (.inr l)
  have hslack' : ∀ i j : Option (Fin (N + 1)),
      0 ≤ smoothInterpSlack 1 fVal gVal xVal i j := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp
    · rw [← pepSlack_gram_eq_smoothInterpSlack W F P 0 0 i j, hP]
      exact hslack i j hij
  have hv_le : ‖P (.inl ())‖ ≤ 2 := by
    have h1 : G (.inl ()) (.inl ()) = ‖P (.inl ())‖ ^ 2 := by
      rw [← hP, Matrix.gram_apply, real_inner_self_eq_norm_sq]
    rw [pepDistNorm_apply, h1] at hdist
    nlinarith [norm_nonneg (P (.inl ()))]
  have hgk_le_xk : ∀ k : Fin (N + 1), ‖gVal (some k)‖ ≤ ‖xVal (some k)‖ := fun k ↦ by
    have h := norm_sub_le_mul_norm_of_slack_nonneg zero_lt_one
      (hslack' (some k) none) (hslack' none (some k))
    simpa [gVal, xVal] using h
  have hxk_le : ∀ k : Fin (N + 1), ‖xVal (some k)‖ ≤ primalDistIterBound W k := by
    suffices ∀ (m : ℕ) (k : Fin (N + 1)), k.1 = m → ‖xVal (some k)‖ ≤ primalDistIterBound W k from
      fun k ↦ this k.1 k rfl
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro k hm; rw [primalDistIterBound_eq]
      have htri : ‖xVal (some k)‖ ≤
          ‖P (.inl ())‖ + ∑ l ∈ Finset.Iio k, |W k l| * ‖gVal (some l)‖ := by
        dsimp [xVal]; rw [zero_add]
        refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ by
          rw [norm_smul, Real.norm_eq_abs])
      refine htri.trans (add_le_add hv_le (Finset.sum_le_sum fun l hl ↦ ?_))
      exact mul_le_mul_of_nonneg_left
        ((hgk_le_xk l).trans (ih l.1 (hm ▸ Fin.lt_def.mp (Finset.mem_Iio.mp hl)) l rfl))
        (abs_nonneg _)
  have hgN : ‖P (.inr (Fin.last N))‖ ≤ primalDistIterBound W (Fin.last N) :=
    (hgk_le_xk (Fin.last N)).trans (hxk_le (Fin.last N))
  refine ⟨?_, ?_⟩
  · have hN := hslack' none (some (Fin.last N))
    rw [smoothInterpSlack_apply] at hN
    simp only [fVal, gVal, xVal, pepFunVal_none, pepFunVal_some, zero_add, zero_sub,
      inner_neg_right, norm_neg] at hN
    have hcs := real_inner_le_norm (P (.inr (Fin.last N)))
      (P (.inl ()) - ∑ l ∈ Finset.Iio (Fin.last N), W (Fin.last N) l • P (.inr l))
    have hxN : ‖P (.inl ()) - ∑ l ∈ Finset.Iio (Fin.last N), W (Fin.last N) l • P (.inr l)‖ ≤
        primalDistIterBound W (Fin.last N) := by simpa [xVal] using hxk_le (Fin.last N)
    have hmul : ‖P (.inr (Fin.last N))‖ *
        ‖P (.inl ()) - ∑ l ∈ Finset.Iio (Fin.last N), W (Fin.last N) l • P (.inr l)‖ ≤
        (primalDistIterBound W (Fin.last N)) ^ 2 := by
      rw [sq]
      exact mul_le_mul hgN hxN (norm_nonneg _) (primalDistIterBound_nonneg W (Fin.last N))
    nlinarith [sq_nonneg ‖P (.inr (Fin.last N))‖]
  · have hGN : G (.inr (Fin.last N)) (.inr (Fin.last N)) = ‖P (.inr (Fin.last N))‖ ^ 2 := by
      rw [← hP, Matrix.gram_apply, real_inner_self_eq_norm_sq]
    rw [hGN]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hgN 2
    linarith [sq_nonneg (primalDistIterBound W (Fin.last N))]

/-- The primal distance-to-suboptimality PEP objective is bounded above for every matrix `W`. -/
theorem bddAbove_distPrimalPEP {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    BddAbove ((fun p : (Fin (N + 1) → ℝ) × Matrix (Unit ⊕ Fin (N + 1)) (Unit ⊕ Fin (N + 1)) ℝ ↦
      p.1 (Fin.last N)) '' {p | IsDistPrimalPEPFeasible W p.1 p.2}) := by
  refine ⟨(primalDistIterBound W (Fin.last N)) ^ 2, ?_⟩
  rintro _ ⟨⟨F, G⟩, hFG, rfl⟩
  rw [mem_ofPred_eq] at hFG
  dsimp only at hFG ⊢
  rw [isDistPrimalPEPFeasible_def] at hFG
  exact (dist_primal_bounds hFG.1 hFG.2.1 hFG.2.2).1

/-- The primal distance-to-gradient PEP objective is bounded above for every matrix `W`. -/
theorem bddAbove_lemniPrimalPEP {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    BddAbove ((fun p : (Fin (N + 1) → ℝ) × Matrix (Unit ⊕ Fin (N + 1)) (Unit ⊕ Fin (N + 1)) ℝ ↦
      (1 / 2 : ℝ) * p.2 (.inr (Fin.last N)) (.inr (Fin.last N))) ''
        {p | IsLemniPrimalPEPFeasible W p.1 p.2}) := by
  refine ⟨(primalDistIterBound W (Fin.last N)) ^ 2, ?_⟩
  rintro _ ⟨⟨F, G⟩, hFG, rfl⟩
  rw [mem_ofPred_eq] at hFG
  dsimp only at hFG ⊢
  rw [isLemniPrimalPEPFeasible_def] at hFG
  exact (dist_primal_bounds hFG.1 hFG.2.1 hFG.2.2).2

/-- The primal suboptimality-to-gradient PEP objective is bounded above for every matrix `W`. -/
theorem bddAbove_gradPrimalPEP {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    BddAbove ((fun p : (Fin (N + 1) → ℝ) × Matrix (Unit ⊕ Fin (N + 1)) (Unit ⊕ Fin (N + 1)) ℝ ↦
      (1 / 2 : ℝ) * p.2 (.inr (Fin.last N)) (.inr (Fin.last N))) ''
        {p | IsGradPrimalPEPFeasible W p.1 p.2}) := by
  refine ⟨(primalDistIterBound W (Fin.last N)) ^ 2, ?_⟩
  rintro _ ⟨⟨F, G⟩, hFG, rfl⟩
  rw [mem_ofPred_eq] at hFG
  dsimp only at hFG ⊢
  rw [isGradPrimalPEPFeasible_def] at hFG
  rcases hFG with ⟨hslack, hsub, hG⟩
  obtain ⟨P, hP⟩ := exists_gram_factorization (d := N + 2) le_rfl hG
  let fVal : Option (Fin (N + 1)) → ℝ := fun a ↦ 0 + pepFunVal F a
  let gVal : Option (Fin (N + 1)) → EuclideanSpace ℝ (Fin (N + 2)) := fun
    | none => 0
    | some k => P (.inr k)
  let xVal : Option (Fin (N + 1)) → EuclideanSpace ℝ (Fin (N + 2)) := fun
    | none => 0
    | some k => 0 + P (.inl ()) - ∑ l ∈ Finset.Iio k, W k l • P (.inr l)
  have hslack' : ∀ i j : Option (Fin (N + 1)),
      0 ≤ smoothInterpSlack 1 fVal gVal xVal i j := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp
    · rw [← pepSlack_gram_eq_smoothInterpSlack W F P 0 0 i j, hP]
      exact hslack i j hij
  have hg0_le : ‖gVal (some 0)‖ ≤ 2 := by
    have h0 := hslack' (some 0) none
    rw [smoothInterpSlack_apply] at h0
    simp only [fVal, gVal, pepFunVal_some, pepFunVal_none, zero_add, sub_zero,
      inner_zero_left] at h0
    rw [pepSuboptNorm_apply] at hsub
    nlinarith [norm_nonneg (P (.inr 0))]
  have hgk_le : ∀ k : Fin (N + 1), ‖gVal (some k)‖ ≤ primalDistIterBound W k := by
    suffices ∀ (m : ℕ) (k : Fin (N + 1)), k.1 = m → ‖gVal (some k)‖ ≤ primalDistIterBound W k from
      fun k ↦ this k.1 k rfl
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro k hm; rw [primalDistIterBound_eq]
      have hdiff := norm_sub_le_mul_norm_of_slack_nonneg zero_lt_one
        (hslack' (some k) (some 0)) (hslack' (some 0) (some k))
      have hx0 : xVal (some k) - xVal (some 0) = -∑ l ∈ Finset.Iio k, W k l • P (.inr l) := by
        dsimp [xVal]
        have hI0 : (Finset.Iio (0 : Fin (N + 1))) = ∅ := by ext i; simp
        rw [hI0, Finset.sum_empty]; abel
      rw [one_mul, hx0, norm_neg] at hdiff
      have htri : ‖gVal (some k)‖ ≤ ‖gVal (some 0)‖ + ‖gVal (some k) - gVal (some 0)‖ := by
        simpa [add_sub_cancel] using norm_add_le (gVal (some 0)) (gVal (some k) - gVal (some 0))
      have hsum : ‖∑ l ∈ Finset.Iio k, W k l • P (.inr l)‖ ≤
          ∑ l ∈ Finset.Iio k, |W k l| * ‖gVal (some l)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ by
          rw [norm_smul, Real.norm_eq_abs])
      refine (htri.trans (add_le_add le_rfl (hdiff.trans hsum))).trans
        (add_le_add hg0_le (Finset.sum_le_sum fun l hl ↦ ?_))
      exact mul_le_mul_of_nonneg_left
        (ih l.1 (hm ▸ Fin.lt_def.mp (Finset.mem_Iio.mp hl)) l rfl) (abs_nonneg _)
  have hGN : G (.inr (Fin.last N)) (.inr (Fin.last N)) = ‖gVal (some (Fin.last N))‖ ^ 2 := by
    rw [← hP, Matrix.gram_apply, real_inner_self_eq_norm_sq]
  rw [hGN]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (hgk_le (Fin.last N)) 2
  linarith [sq_nonneg (primalDistIterBound W (Fin.last N))]

private lemma isOneSmoothConvex_zero (d : ℕ) :
    IsOneSmoothConvex (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) := by
  rw [isOneSmoothConvex_def, isSmoothConvex_def]
  refine ⟨convexOn_const 0 convex_univ, ?_⟩
  have hs : TauCeti.HasLipschitzGrad 1
      (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) (fun _ ↦ 0) :=
    ⟨zero_le_one, fun x ↦ by simpa using hasFDerivAt_const (0 : ℝ) x,
      fun x y ↦ by simp⟩
  have hgrad : gradient (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) = fun _ ↦ 0 :=
    funext fun z ↦ PaperLib.Optimization.HasLipschitzGrad.gradient_eq hs z
  rwa [hgrad]

/-- `probClassDist d` is nonempty for every dimension `d` (containing `(0, 0)`). -/
theorem nonempty_probClassDist (d : ℕ) : (probClassDist d).Nonempty :=
  ⟨(0, 0), mem_probClassDist_iff.mpr ⟨isOneSmoothConvex_zero d, 0, fun _ _ ↦ le_rfl, by simp⟩⟩

/-- `probClassSubopt d` is nonempty for every dimension `d` (containing `(0, 0)`). -/
theorem nonempty_probClassSubopt (d : ℕ) : (probClassSubopt d).Nonempty :=
  ⟨(0, 0), mem_probClassSubopt_iff.mpr ⟨isOneSmoothConvex_zero d, 0, fun _ _ ↦ le_rfl, by simp⟩⟩

/-- Every `1`-smooth convex function `f` on `EuclideanSpace ℝ (Fin d)` attaining a global minimum
at `xStar` generates a primal PEP trace `(F, G)` along `fixedStepIter W f x₀`. -/
theorem trace_of_smooth_convex {N d : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsOneSmoothConvex f)
    (x₀ xStar : EuclideanSpace ℝ (Fin d)) (hmin : IsMinOn f univ xStar) :
    ∃ (F : Fin (N + 1) → ℝ) (G : Matrix (Unit ⊕ Fin (N + 1)) (Unit ⊕ Fin (N + 1)) ℝ),
      (∀ i j : Option (Fin (N + 1)), i ≠ j → 0 ≤ pepSlack W F G i j) ∧
      G.PosSemidef ∧
      G (.inl ()) (.inl ()) = ‖x₀ - xStar‖ ^ 2 ∧
      F 0 = f x₀ - f xStar ∧
      F (Fin.last N) = f (fixedStepIter W f x₀ (Fin.last N)) - sInf (range f) ∧
      (1 / 2 : ℝ) * G (.inr (Fin.last N)) (.inr (Fin.last N)) =
        (1 / 2 : ℝ) * ‖gradient f (fixedStepIter W f x₀ (Fin.last N))‖ ^ 2 := by
  let P : Unit ⊕ Fin (N + 1) → EuclideanSpace ℝ (Fin d) := fun
    | .inl () => x₀ - xStar
    | .inr k => gradient f (fixedStepIter W f x₀ k)
  let F : Fin (N + 1) → ℝ := fun k ↦ f (fixedStepIter W f x₀ k) - f xStar
  let G := Matrix.gram ℝ P
  rw [isOneSmoothConvex_def, isSmoothConvex_def] at hf
  rcases hf with ⟨hconv, hlip⟩
  have hg0 : gradient f xStar = 0 :=
    (isMinOn_univ_iff_gradient_eq_zero hconv hlip xStar).mp hmin
  let fVal : Option (Fin (N + 1)) → ℝ := fun a ↦ f xStar + pepFunVal F a
  let gVal : Option (Fin (N + 1)) → EuclideanSpace ℝ (Fin d) := fun
    | none => 0
    | some k => P (.inr k)
  let xVal : Option (Fin (N + 1)) → EuclideanSpace ℝ (Fin d) := fun
    | none => xStar
    | some k => xStar + P (.inl ()) - ∑ l ∈ Finset.Iio k, W k l • P (.inr l)
  have hinterp : ∀ a : Option (Fin (N + 1)),
      f (xVal a) = fVal a ∧ gradient f (xVal a) = gVal a := by
    rintro (_ | k)
    · exact ⟨by simp [xVal, fVal], by simpa [xVal, gVal] using hg0⟩
    · have hxk : xVal (some k) = fixedStepIter W f x₀ k := by
        dsimp [xVal, P]; rw [fixedStepIter_eq]; abel
      rw [hxk]; exact ⟨by simp [fVal, F], rfl⟩
  refine ⟨F, G, fun i j _ ↦ ?_, Matrix.posSemidef_gram ℝ P, ?_, ?_, ?_, ?_⟩
  · rw [pepSlack_gram_eq_smoothInterpSlack W F P (f xStar) xStar i j]
    exact smoothInterpSlack_nonneg_of_gradient zero_lt_one hconv hlip hinterp i j
  · simp [G, P, Matrix.gram_apply]
  · simp [F]
  · rw [sInf_range_eq_of_isMinOn hmin]
  · simp [G, P, Matrix.gram_apply]

private lemma interpolant_of_primal_trace {N d : ℕ} (hd : N + 2 ≤ d)
    (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (F : Fin (N + 1) → ℝ)
    {G : Matrix (Unit ⊕ Fin (N + 1)) (Unit ⊕ Fin (N + 1)) ℝ}
    (hslack : ∀ i j : Option (Fin (N + 1)), i ≠ j → 0 ≤ pepSlack W F G i j)
    (hG : G.PosSemidef) :
    ∃ (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)),
      IsOneSmoothConvex f ∧
      IsMinOn f univ 0 ∧
      f 0 = 0 ∧
      (1 / 2 : ℝ) * ‖x₀ - 0‖ ^ 2 = (1 / 2 : ℝ) * G (.inl ()) (.inl ()) ∧
      f x₀ - f 0 = F 0 ∧
      f (fixedStepIter W f x₀ (Fin.last N)) - sInf (range f) = F (Fin.last N) ∧
      (1 / 2 : ℝ) * ‖gradient f (fixedStepIter W f x₀ (Fin.last N))‖ ^ 2 =
        (1 / 2 : ℝ) * G (.inr (Fin.last N)) (.inr (Fin.last N)) := by
  obtain ⟨P, hP⟩ := exists_gram_factorization hd hG
  let fVal : Option (Fin (N + 1)) → ℝ := fun a ↦ 0 + pepFunVal F a
  let gVal : Option (Fin (N + 1)) → EuclideanSpace ℝ (Fin d) := fun
    | none => 0
    | some k => P (.inr k)
  let xVal : Option (Fin (N + 1)) → EuclideanSpace ℝ (Fin d) := fun
    | none => 0
    | some k => 0 + P (.inl ()) - ∑ l ∈ Finset.Iio k, W k l • P (.inr l)
  have hslack' : ∀ i j : Option (Fin (N + 1)),
      0 ≤ smoothInterpSlack 1 fVal gVal xVal i j := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp
    · rw [← pepSlack_gram_eq_smoothInterpSlack W F P 0 0 i j, hP]
      exact hslack i j hij
  obtain ⟨f, hconv, hlip, hmin, hinterp⟩ :=
    (exists_smooth_convex_interpolant_isMinOn_iff zero_lt_one
      fVal gVal xVal none).mpr ⟨rfl, hslack'⟩
  let x₀ : EuclideanSpace ℝ (Fin d) := P (.inl ())
  have hiter : ∀ k : Fin (N + 1), fixedStepIter W f x₀ k = xVal (some k) := by
    suffices ∀ (m : ℕ) (k : Fin (N + 1)), k.1 = m → fixedStepIter W f x₀ k = xVal (some k) from
      fun k ↦ this k.1 k rfl
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro k hm; rw [fixedStepIter_eq]; dsimp [xVal]; rw [zero_add]
      congr 1; refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [ih l.1 (hm ▸ Fin.lt_def.mp (Finset.mem_Iio.mp hl)) l rfl, (hinterp (some l)).2]
  have hf0 : f 0 = 0 := by simpa [xVal, fVal] using (hinterp none).1
  have hx₀ : x₀ = xVal (some 0) := by
    dsimp [x₀, xVal]
    have hI0 : (Finset.Iio (0 : Fin (N + 1))) = ∅ := by ext i; simp
    rw [hI0, Finset.sum_empty, zero_add, sub_zero]
  have hf_smooth : IsOneSmoothConvex f := by
    rw [isOneSmoothConvex_def, isSmoothConvex_def]; exact ⟨hconv, hlip⟩
  refine ⟨f, x₀, hf_smooth, hmin, hf0, ?_, ?_, ?_, ?_⟩
  · rw [sub_zero, ← hP, Matrix.gram_apply, real_inner_self_eq_norm_sq]
  · rw [hf0, sub_zero, hx₀, (hinterp (some 0)).1]; simp [fVal]
  · rw [sInf_range_eq_of_isMinOn hmin, hf0, sub_zero, hiter (Fin.last N),
      (hinterp (some (Fin.last N))).1]
    simp [fVal]
  · rw [hiter (Fin.last N), (hinterp (some (Fin.last N))).2, ← hP, Matrix.gram_apply,
      real_inner_self_eq_norm_sq]

/-- For any dimension `d` and matrix `W`, `worstCaseDistToSubopt d W ≤ distPrimalPEPVal W`. -/
theorem worstCaseDistToSubopt_le_distPrimalPEPVal (d : ℕ) {N : ℕ}
    (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    worstCaseDistToSubopt d W ≤ distPrimalPEPVal W := by
  rw [worstCaseDistToSubopt_def, distPrimalPEPVal_def]
  refine csSup_le ((nonempty_probClassDist d).image _) ?_
  rintro _ ⟨⟨f, x₀⟩, hmem, rfl⟩
  rw [mem_probClassDist_iff] at hmem
  dsimp only at hmem ⊢
  obtain ⟨hf, xStar, hmin, hdist⟩ := hmem
  obtain ⟨F, G, hslack, hG, hG0, _, hFN, _⟩ := trace_of_smooth_convex W hf x₀ xStar hmin
  refine le_csSup (bddAbove_distPrimalPEP W) ⟨(F, G), ?_, hFN⟩
  rw [mem_ofPred_eq]
  dsimp only
  rw [isDistPrimalPEPFeasible_def, pepDistNorm_apply, hG0]
  exact ⟨hslack, by linarith, hG⟩

/-- For any dimension `d` and matrix `W`, `worstCaseSuboptToGrad d W ≤ gradPrimalPEPVal W`. -/
theorem worstCaseSuboptToGrad_le_gradPrimalPEPVal (d : ℕ) {N : ℕ}
    (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    worstCaseSuboptToGrad d W ≤ gradPrimalPEPVal W := by
  rw [worstCaseSuboptToGrad_def, gradPrimalPEPVal_def]
  refine csSup_le ((nonempty_probClassSubopt d).image _) ?_
  rintro _ ⟨⟨f, x₀⟩, hmem, rfl⟩
  rw [mem_probClassSubopt_iff] at hmem
  dsimp only at hmem ⊢
  obtain ⟨hf, xStar, hmin, hsub⟩ := hmem
  obtain ⟨F, G, hslack, hG, _, hF0, _, hgN⟩ := trace_of_smooth_convex W hf x₀ xStar hmin
  refine le_csSup (bddAbove_gradPrimalPEP W) ⟨(F, G), ?_, hgN⟩
  rw [mem_ofPred_eq]
  dsimp only
  rw [isGradPrimalPEPFeasible_def, pepSuboptNorm_apply, hF0]
  exact ⟨hslack, by linarith, hG⟩

/-- For any dimension `d` and matrix `W`, `worstCaseDistToGrad d W ≤ lemniPrimalPEPVal W`. -/
theorem worstCaseDistToGrad_le_lemniPrimalPEPVal (d : ℕ) {N : ℕ}
    (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    worstCaseDistToGrad d W ≤ lemniPrimalPEPVal W := by
  rw [worstCaseDistToGrad_def, lemniPrimalPEPVal_def]
  refine csSup_le ((nonempty_probClassDist d).image _) ?_
  rintro _ ⟨⟨f, x₀⟩, hmem, rfl⟩
  rw [mem_probClassDist_iff] at hmem
  dsimp only at hmem ⊢
  obtain ⟨hf, xStar, hmin, hdist⟩ := hmem
  obtain ⟨F, G, hslack, hG, hG0, _, _, hgN⟩ := trace_of_smooth_convex W hf x₀ xStar hmin
  refine le_csSup (bddAbove_lemniPrimalPEP W) ⟨(F, G), ?_, hgN⟩
  rw [mem_ofPred_eq]
  dsimp only
  rw [isLemniPrimalPEPFeasible_def, pepDistNorm_apply, hG0]
  exact ⟨hslack, by linarith, hG⟩

/-- **Gram–interpolation equivalence for distance-to-suboptimality (`d ≥ N + 2`, `eq:PEP-SDP`)**:
when `N + 2 ≤ d`, the worst-case suboptimality over `probClassDist d` equals `distPrimalPEPVal W`.
-/
theorem worstCaseDistToSubopt_eq_distPrimalPEPVal {N d : ℕ} (hd : N + 2 ≤ d)
    (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    worstCaseDistToSubopt d W = distPrimalPEPVal W := by
  rw [worstCaseDistToSubopt_def, distPrimalPEPVal_def]
  congr 1; ext v; constructor
  · rintro ⟨⟨f, x₀⟩, hmem, rfl⟩
    rw [mem_probClassDist_iff] at hmem
    dsimp only at hmem ⊢
    obtain ⟨hf, xStar, hmin, hdist⟩ := hmem
    obtain ⟨F, G, hslack, hG, hG0, _, hFN, _⟩ := trace_of_smooth_convex W hf x₀ xStar hmin
    refine ⟨(F, G), ?_, hFN⟩
    rw [mem_ofPred_eq]
    dsimp only
    rw [isDistPrimalPEPFeasible_def, pepDistNorm_apply, hG0]
    exact ⟨hslack, by linarith, hG⟩
  · rintro ⟨⟨F, G⟩, hFG, rfl⟩
    rw [mem_ofPred_eq] at hFG
    dsimp only at hFG ⊢
    rw [isDistPrimalPEPFeasible_def, pepDistNorm_apply] at hFG
    rcases hFG with ⟨hslack, hdist, hG⟩
    obtain ⟨f, x₀, hf, hmin, _, hG0, _, hFN, _⟩ := interpolant_of_primal_trace hd W F hslack hG
    exact ⟨(f, x₀), mem_probClassDist_iff.mpr ⟨hf, 0, hmin, by linarith⟩, hFN⟩

/-- **Gram–interpolation equivalence for suboptimality-to-gradient (`d ≥ N + 2`,
`eq:ogmg-PEP-SDP`)**: when `N + 2 ≤ d`, the worst-case final half squared gradient norm over
`probClassSubopt d` equals `gradPrimalPEPVal W`. -/
theorem worstCaseSuboptToGrad_eq_gradPrimalPEPVal {N d : ℕ} (hd : N + 2 ≤ d)
    (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    worstCaseSuboptToGrad d W = gradPrimalPEPVal W := by
  rw [worstCaseSuboptToGrad_def, gradPrimalPEPVal_def]
  congr 1; ext v; constructor
  · rintro ⟨⟨f, x₀⟩, hmem, rfl⟩
    rw [mem_probClassSubopt_iff] at hmem
    dsimp only at hmem ⊢
    obtain ⟨hf, xStar, hmin, hsub⟩ := hmem
    obtain ⟨F, G, hslack, hG, _, hF0, _, hgN⟩ := trace_of_smooth_convex W hf x₀ xStar hmin
    refine ⟨(F, G), ?_, hgN⟩
    rw [mem_ofPred_eq]
    dsimp only
    rw [isGradPrimalPEPFeasible_def, pepSuboptNorm_apply, hF0]
    exact ⟨hslack, by linarith, hG⟩
  · rintro ⟨⟨F, G⟩, hFG, rfl⟩
    rw [mem_ofPred_eq] at hFG
    dsimp only at hFG ⊢
    rw [isGradPrimalPEPFeasible_def, pepSuboptNorm_apply] at hFG
    rcases hFG with ⟨hslack, hsub, hG⟩
    obtain ⟨f, x₀, hf, hmin, _, _, hF0, _, hgN⟩ := interpolant_of_primal_trace hd W F hslack hG
    exact ⟨(f, x₀), mem_probClassSubopt_iff.mpr ⟨hf, 0, hmin, by linarith⟩, hgN⟩

/-- **Gram–interpolation equivalence for distance-to-gradient (`d ≥ N + 2`, `eq:lemni-PEP-SDP`)**:
when `N + 2 ≤ d`, the worst-case final half squared gradient norm over `probClassDist d` equals
`lemniPrimalPEPVal W`. -/
theorem worstCaseDistToGrad_eq_lemniPrimalPEPVal {N d : ℕ} (hd : N + 2 ≤ d)
    (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    worstCaseDistToGrad d W = lemniPrimalPEPVal W := by
  rw [worstCaseDistToGrad_def, lemniPrimalPEPVal_def]
  congr 1; ext v; constructor
  · rintro ⟨⟨f, x₀⟩, hmem, rfl⟩
    rw [mem_probClassDist_iff] at hmem
    dsimp only at hmem ⊢
    obtain ⟨hf, xStar, hmin, hdist⟩ := hmem
    obtain ⟨F, G, hslack, hG, hG0, _, _, hgN⟩ := trace_of_smooth_convex W hf x₀ xStar hmin
    refine ⟨(F, G), ?_, hgN⟩
    rw [mem_ofPred_eq]
    dsimp only
    rw [isLemniPrimalPEPFeasible_def, pepDistNorm_apply, hG0]
    exact ⟨hslack, by linarith, hG⟩
  · rintro ⟨⟨F, G⟩, hFG, rfl⟩
    rw [mem_ofPred_eq] at hFG
    dsimp only at hFG ⊢
    rw [isLemniPrimalPEPFeasible_def, pepDistNorm_apply] at hFG
    rcases hFG with ⟨hslack, hdist, hG⟩
    obtain ⟨f, x₀, hf, hmin, _, hG0, _, _, hgN⟩ := interpolant_of_primal_trace hd W F hslack hG
    exact ⟨(f, x₀), mem_probClassDist_iff.mpr ⟨hf, 0, hmin, by linarith⟩, hgN⟩

end GramInterpolation

end Papers.arxiv_2609_07671
