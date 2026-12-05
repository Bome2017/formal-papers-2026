module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Duncan, Ana Vargas, "Sharp L^4
   restriction estimates for surfaces of codimension two in R^5", arXiv:2607.16113,
   https://arxiv.org/abs/2607.16113. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16113.Defs
public import Papers.arxiv_2607_16113.Invariance

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Classification of `(CM)` Quadratic Surfaces in `ℝ⁵`

Formalization of Section 2 (`\label{classif}`, Theorem `\ref{classification}`) of Jennifer Duncan
and Ana Vargas, *Sharp $L^4$ restriction estimates for surfaces of codimension two in
$\mathbb{R}^5$* (`arXiv:2607.16113v1`).

## Main declarations

* `Papers.«arxiv-2607.16113».isIrreducibleQuadPair_one_lt_rank`: every irreducible pair of
  `3 × 3` matrices contains at least one matrix of rank `> 1`.
* `Papers.«arxiv-2607.16113».satisfiesCM_isIrreducibleQuadPair`: every pair satisfying `(CM)` is
  irreducible (`IsIrreducibleQuadPair`).
* `Papers.«arxiv-2607.16113».exists_irreducible_not_equiv_rank_two`: counterexample showing that
  irreducibility alone without `(CM)` does not imply equivalence to a pair containing a rank-2
  matrix.
* `Papers.«arxiv-2607.16113».exists_equiv_rank_two_of_satisfiesCM`: every `(CM)` pair is
  equivalent to a pair whose first matrix has rank `2`.
* `Papers.«arxiv-2607.16113».classification`: every symmetric irreducible `(CM)` pair `(A, B)` is
  equivalent to either `(cmDiagMatA s₁, cmDiagMatB s₂)` for `s₁, s₂ ∈ {-1, 1}` or
  `(cmCrossMatA, cmCrossMatB)`.

## Source correspondence

From `L4-estimates_archiv_submission.tex` (`arXiv:2607.16113v1`),
Section 2 (`\label{classif}`):
* Remark `\ref{basic}` (`L345–363`): `areEquivQuadPairs_sub_smul`,
  `areEquivQuadPairs_smul_right`.
* Claim 1 (`L368–370`): `isIrreducibleQuadPair_one_lt_rank`, `satisfiesCM_isIrreducibleQuadPair`.
* Claim 2 (`L373–380`): `exists_irreducible_not_equiv_rank_two`,
  `exists_equiv_rank_two_of_satisfiesCM`.
* Step 3, Case 1, and Case 2 (`L383–664`): `classification`.

## Formalization notes

* **Lines 373–380 (Claim 2)**: Claim 2 is stated for every irreducible pair `(A, B)` without
  assuming `(CM)`, and its proof invokes Claim 1 (which requires `(CM)`). For the irreducible
  non-`(CM)` pair `(diag(1, 1, -1), [[0, 0, 0], [0, 1, 1], [0, 1, 1]])`, every nontrivial linear
  combination has rank `3` or `1`, so no equivalent pair contains a rank-2 matrix
  (`exists_irreducible_not_equiv_rank_two`). Under `(CM)`, Claim 2 holds
  (`exists_equiv_rank_two_of_satisfiesCM`).
-/

public section

namespace Papers.arxiv_2607_16113

open MeasureTheory
open scoped ENNReal Matrix Real

noncomputable section

section NonCMDeterminantCriterion

private lemma lintegral_ofReal_inv_Ioo_eq_top :
    ∫⁻ x in Set.Ioo (0 : ℝ) (1 / 4), ENNReal.ofReal x⁻¹ = ⊤ := by
  by_contra hne
  have hlt : ∫⁻ x in Set.Ioo (0 : ℝ) (1 / 4), ENNReal.ofReal x⁻¹ < ⊤ :=
    lt_top_iff_ne_top.mpr hne
  let I : ℕ → Set ℝ := fun n ↦ Set.Ioo ((2 : ℝ)⁻¹ ^ (n + 3)) ((2 : ℝ)⁻¹ ^ (n + 2))
  have hI_meas (n : ℕ) : MeasurableSet (I n) := measurableSet_Ioo
  have hI_sub (n : ℕ) : I n ⊆ Set.Ioo (0 : ℝ) (1 / 4) := by
    intro x hx
    refine ⟨lt_trans (by positivity) hx.1, lt_of_lt_of_le hx.2 ?_⟩
    have hp : (2 : ℝ)⁻¹ ^ (n + 2) ≤ (2 : ℝ)⁻¹ ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    exact hp.trans (by norm_num)
  have hI_disj : Pairwise (Function.onFun Disjoint I) := by
    intro m n hmn
    dsimp only [Function.onFun]
    rcases Nat.lt_or_gt_of_ne hmn with hlt' | hgt'
    · rw [Set.disjoint_left]; intro x hxm hxn
      have hp : (2 : ℝ)⁻¹ ^ (n + 2) ≤ (2 : ℝ)⁻¹ ^ (m + 3) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith [hxm.1, hxn.2]
    · rw [Set.disjoint_left]; intro x hxm hxn
      have hp : (2 : ℝ)⁻¹ ^ (m + 2) ≤ (2 : ℝ)⁻¹ ^ (n + 3) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith [hxm.2, hxn.1]
  have hI_bound (n : ℕ) : ENNReal.ofReal (1 / 2) ≤ ∫⁻ x in I n, ENNReal.ofReal x⁻¹ := by
    have hmono : ENNReal.ofReal ((2 : ℝ) ^ (n + 2)) * volume (I n) ≤
        ∫⁻ x in I n, ENNReal.ofReal x⁻¹ := by
      rw [← setLIntegral_const]
      refine setLIntegral_mono' (hI_meas n) fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
      have hx0 : 0 < x := lt_trans (by positivity) hx.1
      have hle : x ≤ ((2 : ℝ) ^ (n + 2))⁻¹ := by
        simpa [inv_pow] using hx.2.le
      exact (le_inv_comm₀ hx0 (by positivity)).mp hle
    refine le_trans ?_ hmono
    rw [Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcalc : (2 : ℝ) ^ (n + 2) * ((2 : ℝ)⁻¹ ^ (n + 2) - (2 : ℝ)⁻¹ ^ (n + 3)) = 1 / 2 := by
      rw [inv_pow, inv_pow, pow_succ]
      have hp : (2 : ℝ) ^ (n + 2) ≠ 0 := by positivity
      field_simp; ring
    linarith
  have hN (N : ℕ) : (N : ℝ≥0∞) * ENNReal.ofReal (1 / 2) ≤
      ∫⁻ x in Set.Ioo (0 : ℝ) (1 / 4), ENNReal.ofReal x⁻¹ := by
    have hsub : (⋃ n ∈ Finset.range N, I n) ⊆ Set.Ioo (0 : ℝ) (1 / 4) :=
      Set.iUnion₂_subset fun n _ ↦ hI_sub n
    calc (N : ℝ≥0∞) * ENNReal.ofReal (1 / 2)
        = ∑ _n ∈ Finset.range N, ENNReal.ofReal (1 / 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ n ∈ Finset.range N, ∫⁻ x in I n, ENNReal.ofReal x⁻¹ :=
          Finset.sum_le_sum fun n _ ↦ hI_bound n
      _ = ∫⁻ x in (⋃ n ∈ Finset.range N, I n), ENNReal.ofReal x⁻¹ :=
          (lintegral_biUnion_finset (hI_disj.set_pairwise _) (fun n _ ↦ hI_meas n) _).symm
      _ ≤ ∫⁻ x in Set.Ioo (0 : ℝ) (1 / 4), ENNReal.ofReal x⁻¹ := lintegral_mono_set hsub
  obtain ⟨N, hNgt⟩ := exists_nat_gt
    ((∫⁻ x in Set.Ioo (0 : ℝ) (1 / 4), ENNReal.ofReal x⁻¹).toReal * 2)
  have hle := hN N
  have htoReal := ENNReal.toReal_mono hlt.ne hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by norm_num)] at htoReal
  linarith

private theorem not_satisfiesCM_of_abs_det_le_sq_zero {A B : Matrix (Fin 3) (Fin 3) ℝ}
    {C : ℝ} (hC : 0 < C)
    (hbound : ∀ y : EuclideanSpace ℝ (Fin 2), 1 / 2 < ‖y‖ → ‖y‖ < 1 →
      |(y 0 • A + y 1 • B).det| ≤ C * |y 0| ^ 2) :
    ¬ SatisfiesCM A B := by
  intro hCM
  have hann := (satisfiesCM_iff_annulus A B).mp hCM (1 / 2) (by norm_num) (by norm_num)
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow)
  have he : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 2)).trans
      (volume_preserving_finTwoArrow ℝ)
  let R : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) (1 / 4) ×ˢ Set.Ioo (5 / 8 : ℝ) (3 / 4)
  have hR_meas : MeasurableSet R := measurableSet_Ioo.prod measurableSet_Ioo
  have hR_sub : e ⁻¹' R ⊆ {y : EuclideanSpace ℝ (Fin 2) | 1 / 2 < ‖y‖ ∧ ‖y‖ < 1} := by
    intro y hy
    rcases hy with ⟨hx, hz⟩
    have hsq : ‖y‖ ^ 2 = (e y).1 ^ 2 + (e y).2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [e, Real.norm_eq_abs, sq_abs]
    have hx2 : (e y).1 ^ 2 < (1 / 4) ^ 2 := sq_lt_sq' (by linarith [hx.1]) hx.2
    have hz_lo : (5 / 8 : ℝ) ^ 2 < (e y).2 ^ 2 := sq_lt_sq' (by linarith [hz.1]) hz.1
    have hz_hi : (e y).2 ^ 2 < (3 / 4 : ℝ) ^ 2 := sq_lt_sq' (by linarith [hz.1]) hz.2
    refine ⟨?_, ?_⟩
    · rw [← Real.sqrt_sq (norm_nonneg y)]
      refine Real.lt_sqrt_of_sq_lt ?_
      linarith [sq_nonneg (e y).1]
    · rw [← Real.sqrt_sq (norm_nonneg y)]
      refine (Real.sqrt_lt' (by norm_num)).mpr ?_
      linarith
  let F : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun y ↦
    (ENNReal.ofReal |(y 0 • A + y 1 • B).det|) ^ (-(1 / 2 : ℝ))
  let c₀ : ℝ≥0∞ := (ENNReal.ofReal C) ^ (-(1 / 2 : ℝ))
  have hlow : ∫⁻ p in R, c₀ * ENNReal.ofReal p.1⁻¹ ≤ ∫⁻ y in e ⁻¹' R, F y := by
    rw [← he.setLIntegral_comp_preimage_emb e.measurableEmbedding
      (fun p : ℝ × ℝ ↦ c₀ * ENNReal.ofReal p.1⁻¹) R]
    refine setLIntegral_mono' (e.measurable hR_meas) fun y hy ↦ ?_
    obtain ⟨h1, h2⟩ := hR_sub hy
    have hdet : |(y 0 • A + y 1 • B).det| ≤ C * (e y).1 ^ 2 := by
      have hx0 : 0 < (e y).1 := hy.1.1
      have h0 : |y 0| = (e y).1 := abs_of_pos hx0
      simpa [h0] using hbound y h1 h2
    have hx_pos : 0 < (e y).1 := hy.1.1
    have hrew : c₀ * ENNReal.ofReal (e y).1⁻¹ =
        (ENNReal.ofReal (C * (e y).1 ^ 2)) ^ (-(1 / 2 : ℝ)) := by
      have hsq : ENNReal.ofReal ((e y).1 ^ 2) = ENNReal.ofReal (e y).1 ^ 2 := by
        rw [sq, ENNReal.ofReal_mul hx_pos.le, sq]
      rw [ENNReal.ofReal_mul hC.le, hsq,
        ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top
          (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
      congr 1
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        show ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, ENNReal.rpow_neg_one,
        ENNReal.ofReal_inv_of_pos hx_pos]
    rw [hrew]
    dsimp only [F]
    rw [ENNReal.rpow_neg, ENNReal.rpow_neg, ENNReal.inv_le_inv]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hdet) (by norm_num)
  have hprod : ∫⁻ p in R, c₀ * ENNReal.ofReal p.1⁻¹ =
      (c₀ * volume (Set.Ioo (5 / 8 : ℝ) (3 / 4))) *
        ∫⁻ x in Set.Ioo (0 : ℝ) (1 / 4), ENNReal.ofReal x⁻¹ := by
    have hm : Measurable (fun p : ℝ × ℝ ↦ c₀ * ENNReal.ofReal p.1⁻¹) :=
      measurable_const.mul (ENNReal.continuous_ofReal.measurable.comp measurable_fst.inv)
    have hmul_meas : Measurable (fun x : ℝ ↦ c₀ * ENNReal.ofReal x⁻¹) :=
      measurable_const.mul (ENNReal.continuous_ofReal.measurable.comp measurable_inv)
    have hinv_meas : Measurable (fun x : ℝ ↦ ENNReal.ofReal x⁻¹) :=
      ENNReal.continuous_ofReal.measurable.comp measurable_inv
    rw [Measure.volume_eq_prod, setLIntegral_prod _ hm.aemeasurable]
    simp_rw [setLIntegral_const]
    rw [lintegral_mul_const (volume (Set.Ioo (5 / 8 : ℝ) (3 / 4))) hmul_meas,
      lintegral_const_mul c₀ hinv_meas]
    ring
  have htop : ∫⁻ p in R, c₀ * ENNReal.ofReal p.1⁻¹ = ⊤ := by
    rw [hprod, lintegral_ofReal_inv_Ioo_eq_top, ENNReal.mul_top]
    have hc₀ : c₀ ≠ 0 := by
      dsimp only [c₀]
      rw [ENNReal.rpow_neg]
      have hnt : (ENNReal.ofReal C) ^ (1 / 2 : ℝ) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
      exact ENNReal.inv_ne_zero.mpr hnt
    have hvol : volume (Set.Ioo (5 / 8 : ℝ) (3 / 4)) ≠ 0 := by
      rw [Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 3 / 4 - 5 / 8)).ne'
    exact mul_ne_zero hc₀ hvol
  have hfin := (lintegral_mono_set hR_sub).trans_lt hann
  rw [← htop] at hfin
  exact not_lt_of_ge hlow hfin

private theorem not_satisfiesCM_of_abs_det_le_sq_one {A B : Matrix (Fin 3) (Fin 3) ℝ}
    {C : ℝ} (hC : 0 < C)
    (hbound : ∀ y : EuclideanSpace ℝ (Fin 2), 1 / 2 < ‖y‖ → ‖y‖ < 1 →
      |(y 0 • A + y 1 • B).det| ≤ C * |y 1| ^ 2) :
    ¬ SatisfiesCM A B := by
  intro hCM
  have hCM' : SatisfiesCM B A :=
    (areEquivQuadPairs_satisfiesCM (areEquivQuadPairs_swap A B)).mp hCM
  refine not_satisfiesCM_of_abs_det_le_sq_zero (A := B) (B := A) hC (fun y hy1 hy2 ↦ ?_) hCM'
  let y' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![y 1, y 0]
  have hnorm : ‖y'‖ = ‖y‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [y', add_comm]
  have hdet : y 0 • B + y 1 • A = y' 0 • A + y' 1 • B := by
    simp [y', add_comm]
  simpa [y', hdet] using hbound y' (hnorm ▸ hy1) (hnorm ▸ hy2)

end NonCMDeterminantCriterion

section ClaimOneAndIrreducibility

private lemma gl_det_ne_zero {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    M.1.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det M.1).mp (Units.isUnit M)).ne_zero

private lemma isSymm_congr_gl {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm)
    (M : Matrix.GeneralLinearGroup (Fin 3) ℝ) : (M.1ᵀ * A * M.1).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hA.eq, Matrix.mul_assoc]

private lemma rank_le_three (A : Matrix (Fin 3) (Fin 3) ℝ) : A.rank ≤ 3 :=
  (Matrix.rank_le_card_height A).trans_eq (Fintype.card_fin 3)

private lemma det_eq_zero_of_rank_lt_three {A : Matrix (Fin 3) (Fin 3) ℝ}
    (h : A.rank < 3) : A.det = 0 := by
  by_contra hdet
  have hrank : A.rank = 3 := by
    simpa using Matrix.rank_mul_eq_right_of_det_ne_zero A (1 : Matrix (Fin 3) (Fin 3) ℝ) hdet
  omega

private lemma rank_eq_three_of_det_ne_zero {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hdet : A.det ≠ 0) : A.rank = 3 :=
  le_antisymm (rank_le_three A)
    (not_lt.mp fun hlt ↦ hdet (det_eq_zero_of_rank_lt_three hlt))

private lemma rank_congr_gl {A : Matrix (Fin 3) (Fin 3) ℝ}
    (M : Matrix.GeneralLinearGroup (Fin 3) ℝ) : (M.1ᵀ * A * M.1).rank = A.rank := by
  have hdetT : M.1ᵀ.det ≠ 0 := by rw [Matrix.det_transpose]; exact gl_det_ne_zero M
  rw [Matrix.rank_mul_eq_left_of_det_ne_zero M.1 _ (gl_det_ne_zero M),
    Matrix.rank_mul_eq_right_of_det_ne_zero M.1ᵀ A hdetT]

private lemma areEquivQuadPairs_congr_gl {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (M : Matrix.GeneralLinearGroup (Fin 3) ℝ) :
    AreEquivQuadPairs A B (M.1ᵀ * A * M.1) (M.1ᵀ * B * M.1) :=
  ⟨M, 1, by simp, by simp⟩

private lemma areEquivQuadPairs_sub_smul_left (A B : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) :
    AreEquivQuadPairs A B (A - c • B) B :=
  areEquivQuadPairs_trans (areEquivQuadPairs_swap A B)
    (areEquivQuadPairs_trans (areEquivQuadPairs_sub_smul B A c)
      (areEquivQuadPairs_swap B (A - c • B)))

private lemma exists_common_ker_of_rank_le_one {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.rank ≤ 1) (hB : B.rank ≤ 1) :
    ∃ x : Fin 3 → ℝ, x ≠ 0 ∧ A *ᵥ x = 0 ∧ B *ᵥ x = 0 := by
  have hdimA : 2 ≤ Module.finrank ℝ (LinearMap.ker A.mulVecLin) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at h1
    have hr : Module.finrank ℝ (LinearMap.range A.mulVecLin) ≤ 1 := by
      simpa [Matrix.rank, Matrix.mulVecLin_apply] using hA
    omega
  have hdimB : 2 ≤ Module.finrank ℝ (LinearMap.ker B.mulVecLin) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at h1
    have hr : Module.finrank ℝ (LinearMap.range B.mulVecLin) ≤ 1 := by
      simpa [Matrix.rank, Matrix.mulVecLin_apply] using hB
    omega
  let kA : Submodule ℝ (Fin 3 → ℝ) := LinearMap.ker A.mulVecLin
  let kB : Submodule ℝ (Fin 3 → ℝ) := LinearMap.ker B.mulVecLin
  have hinf : 1 ≤ Module.finrank ℝ ↥(kA ⊓ kB) := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq kA kB
    have hsup : Module.finrank ℝ ↥(kA ⊔ kB) ≤ 3 := by
      simpa [Module.finrank_pi, Fintype.card_fin] using Submodule.finrank_le (kA ⊔ kB)
    dsimp only [kA, kB] at hsum hsup ⊢
    omega
  have hne_bot : kA ⊓ kB ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hinf; omega
  obtain ⟨x, hxmem, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker] at hxmem
  exact ⟨x, hx0, hxmem.1, hxmem.2⟩

/-- **Claim 1 (irreducible rank part)**: any irreducible pair `(A, B)` of `3 × 3` matrices has
`rank A > 1` or `rank B > 1`. -/
theorem isIrreducibleQuadPair_one_lt_rank {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hirr : IsIrreducibleQuadPair A B) : 1 < A.rank ∨ 1 < B.rank := by
  by_contra hnot
  push Not at hnot
  obtain ⟨x, hx0, hAx, hBx⟩ := exists_common_ker_of_rank_le_one hnot.1 hnot.2
  exact hx0 (((isIrreducibleQuadPair_def A B).mp hirr).2 x hAx hBx)

/-- **Claim 1**: every pair `(A, B)` satisfying `(CM)` is irreducible. -/
theorem satisfiesCM_isIrreducibleQuadPair {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hCM : SatisfiesCM A B) : IsIrreducibleQuadPair A B := by
  refine (isIrreducibleQuadPair_def A B).mpr ⟨?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg0 : g 0 • A + g 1 • B = 0 := by simpa [Fin.sum_univ_two] using hg
    have hg1_zero : g 1 = 0 := by
      by_contra hg1
      have hB_eq : B = (-g 0 / g 1) • A := by
        have h1 : g 1 • B = (-g 0) • A := by
          rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hg0
        calc B = (g 1)⁻¹ • (g 1 • B) := by rw [smul_smul, inv_mul_cancel₀ hg1, one_smul]
          _ = (g 1)⁻¹ • ((-g 0) • A) := by rw [h1]
          _ = (-g 0 / g 1) • A := by rw [smul_smul, div_eq_inv_mul]
      have hsub : B - (-g 0 / g 1) • A = 0 := sub_eq_zero.mpr hB_eq
      have hCM0 : SatisfiesCM A 0 := by
        have heq := areEquivQuadPairs_sub_smul A B (-g 0 / g 1)
        rw [hsub] at heq
        exact (areEquivQuadPairs_satisfiesCM heq).mp hCM
      refine not_satisfiesCM_of_abs_det_le_sq_zero (A := A) (B := 0) (C := |A.det| + 1)
        (by positivity) (fun y _ hy2 ↦ ?_) hCM0
      have hy0_le : |y 0| ≤ 1 := by
        have h0 : |y 0| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y 0
        linarith
      simp only [smul_zero, add_zero, Matrix.det_smul, Fintype.card_fin, abs_mul, abs_pow]
      calc |y 0| ^ 3 * |A.det| = |A.det| * |y 0| * |y 0| ^ 2 := by ring
        _ ≤ (|A.det| + 1) * |y 0| ^ 2 := by
          have h1 : |A.det| * |y 0| ≤ |A.det| + 1 := by nlinarith [abs_nonneg A.det]
          exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    have hg0_zero : g 0 = 0 := by
      by_contra hg0'
      have hA_zero : A = 0 := by
        have h1 : g 0 • A = 0 := by simpa [hg1_zero] using hg0
        calc A = (g 0)⁻¹ • (g 0 • A) := by rw [smul_smul, inv_mul_cancel₀ hg0', one_smul]
          _ = 0 := by rw [h1, smul_zero]
      have hCM0 : SatisfiesCM 0 B := hA_zero ▸ hCM
      refine not_satisfiesCM_of_abs_det_le_sq_one (A := 0) (B := B) (C := |B.det| + 1)
        (by positivity) (fun y _ hy2 ↦ ?_) hCM0
      have hy1_le : |y 1| ≤ 1 := by
        have h1 : |y 1| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y 1
        linarith
      simp only [smul_zero, zero_add, Matrix.det_smul, Fintype.card_fin, abs_mul, abs_pow]
      calc |y 1| ^ 3 * |B.det| = |B.det| * |y 1| * |y 1| ^ 2 := by ring
        _ ≤ (|B.det| + 1) * |y 1| ^ 2 := by
          have h1 : |B.det| * |y 1| ≤ |B.det| + 1 := by nlinarith [abs_nonneg B.det]
          exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    intro i; fin_cases i <;> assumption
  · intro x hAx hBx
    by_contra hx0
    refine not_satisfiesCM_of_abs_det_le_sq_zero (A := A) (B := B) (C := 1)
      zero_lt_one (fun y _ _ ↦ ?_) hCM
    have hmul : (y 0 • A + y 1 • B) *ᵥ x = 0 := by
      simp [Matrix.add_mulVec, Matrix.smul_mulVec, hAx, hBx]
    have hlt : (y 0 • A + y 1 • B).rank < 3 := by
      by_contra hge
      have hrank : (y 0 • A + y 1 • B).rank = 3 :=
        le_antisymm (rank_le_three _) (not_lt.mp hge)
      have hinj : Function.Injective (y 0 • A + y 1 • B).mulVec :=
        (Matrix.rank_eq_card_iff_mulVec_injective _).mp
          (hrank.trans (Fintype.card_fin 3).symm)
      exact hx0 (hinj (by simpa using hmul))
    simp only [det_eq_zero_of_rank_lt_three hlt, abs_zero, one_mul]
    positivity

end ClaimOneAndIrreducibility

section ClaimTwoCounterexampleAndRepair

/-- Counterexample to unguarded Claim 2 (`L373–378`): `(diag(1, 1, -1), [[0, 0, 0], [0, 1, 1],
[0, 1, 1]])` is symmetric and irreducible, yet every nontrivial linear combination has rank `3`
or `1`, so no equivalent pair contains a rank-`2` matrix. -/
theorem exists_irreducible_not_equiv_rank_two :
    ∃ A₀ B₀ : Matrix (Fin 3) (Fin 3) ℝ,
      A₀.IsSymm ∧ B₀.IsSymm ∧ IsIrreducibleQuadPair A₀ B₀ ∧
      ¬ ∃ A' B' : Matrix (Fin 3) (Fin 3) ℝ,
        AreEquivQuadPairs A₀ B₀ A' B' ∧ (A'.rank = 2 ∨ B'.rank = 2) := by
  let A₀ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, -1]
  let B₀ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 0, 0], ![0, 1, 1], ![0, 1, 1]]
  refine ⟨A₀, B₀, Matrix.isSymm_diagonal _, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · refine (isIrreducibleQuadPair_def A₀ B₀).mpr ⟨?_, ?_⟩
    · rw [Fintype.linearIndependent_iff]; intro g hg
      have hg0 : g 0 • A₀ + g 1 • B₀ = 0 := by simpa [Fin.sum_univ_two] using hg
      have h00 : g 0 = 0 := by simpa [A₀, B₀] using congrFun (congrFun hg0 0) 0
      have h12 : g 1 = 0 := by simpa [A₀, B₀] using congrFun (congrFun hg0 1) 2
      intro i; fin_cases i <;> assumption
    · intro x hAx _
      have h2 : -x 2 = 0 := by
        simpa [A₀, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hAx 2
      ext i; fin_cases i
      · simpa [A₀, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hAx 0
      · simpa [A₀, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hAx 1
      · dsimp; linarith
  · have hB₀_rank : B₀.rank ≤ 1 := by
      have hrange : LinearMap.range B₀.mulVecLin ≤
          Submodule.span ℝ ({![(0 : ℝ), 1, 1]} : Set (Fin 3 → ℝ)) := by
        rintro _ ⟨x, rfl⟩
        rw [Submodule.mem_span_singleton]
        refine ⟨x 1 + x 2, ?_⟩
        ext i; fin_cases i <;>
          simp [B₀, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      calc B₀.rank = Module.finrank ℝ (LinearMap.range B₀.mulVecLin) := rfl
        _ ≤ Module.finrank ℝ (Submodule.span ℝ ({![(0 : ℝ), 1, 1]} : Set (Fin 3 → ℝ))) :=
            Submodule.finrank_mono hrange
        _ ≤ 1 := (finrank_span_le_card _).trans (by simp)
    have hcomb_ne_two (u v : ℝ) (huv : u ≠ 0 ∨ v ≠ 0) :
        (u • A₀ + v • B₀).rank ≠ 2 := by
      rcases eq_or_ne u 0 with rfl | hu
      · have hsmul : ((0 : ℝ) • A₀ + v • B₀).rank ≤ 1 := by
          rw [zero_smul, zero_add]
          have hlin : (v • B₀).mulVecLin = v • B₀.mulVecLin := by
            ext x i; simp
          have hle : LinearMap.range (v • B₀).mulVecLin ≤ LinearMap.range B₀.mulVecLin := by
            rintro _ ⟨x, rfl⟩; exact ⟨v • x, by simp [hlin, map_smul]⟩
          exact (Submodule.finrank_mono hle).trans hB₀_rank
        omega
      · have hdet : (u • A₀ + v • B₀).det = -u ^ 3 := by
          simp [Matrix.det_fin_three, A₀, B₀]; ring
        have hdet_ne : (u • A₀ + v • B₀).det ≠ 0 := by
          rw [hdet]; exact neg_ne_zero.mpr (pow_ne_zero 3 hu)
        rw [rank_eq_three_of_det_ne_zero hdet_ne]
        omega
    rintro ⟨A', B', heq, hrank⟩
    obtain ⟨M₁, M₂, hA', hB'⟩ := (areEquivQuadPairs_def A₀ B₀ A' B').mp heq
    have hM₂_det := gl_det_ne_zero M₂
    rw [Matrix.det_fin_two] at hM₂_det
    have hA'_rank : A'.rank = (M₂.1 0 0 • A₀ + M₂.1 0 1 • B₀).rank := by
      have hfac : A' = M₁.1ᵀ * (M₂.1 0 0 • A₀ + M₂.1 0 1 • B₀) * M₁.1 := by
        rw [hA', Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.smul_mul]
      rw [hfac, rank_congr_gl]
    have hB'_rank : B'.rank = (M₂.1 1 0 • A₀ + M₂.1 1 1 • B₀).rank := by
      have hfac : B' = M₁.1ᵀ * (M₂.1 1 0 • A₀ + M₂.1 1 1 • B₀) * M₁.1 := by
        rw [hB', Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.smul_mul]
      rw [hfac, rank_congr_gl]
    rcases hrank with hA2 | hB2
    · refine hcomb_ne_two (M₂.1 0 0) (M₂.1 0 1) ?_ (hA'_rank ▸ hA2)
      by_contra h0; push Not at h0; simp [h0.1, h0.2] at hM₂_det
    · refine hcomb_ne_two (M₂.1 1 0) (M₂.1 1 1) ?_ (hB'_rank ▸ hB2)
      by_contra h0; push Not at h0; simp [h0.1, h0.2] at hM₂_det

private lemma det_sub_smul_affine_of_rank_le_one {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hB : B.rank ≤ 1) (t : ℝ) :
    (A - t • B).det = A.det + t * ((A - B).det - A.det) := by
  have hex : ∃ u v : Fin 3 → ℝ, ∀ i j : Fin 3, B i j = u i * v j := by
    by_cases hbot : LinearMap.range B.mulVecLin = ⊥
    · refine ⟨0, 0, fun i j ↦ ?_⟩
      have hcol : B.mulVecLin (Pi.single j 1) = 0 := by
        have hmem : B.mulVecLin (Pi.single j 1) ∈ (⊥ : Submodule ℝ (Fin 3 → ℝ)) := by
          rw [← hbot]; exact ⟨Pi.single j 1, rfl⟩
        simpa using hmem
      have hij : B i j = 0 := by
        simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply] using
          congrFun hcol i
      simp [hij]
    · obtain ⟨u, hu_mem, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      have hle1 : Module.finrank ℝ (LinearMap.range B.mulVecLin) ≤ 1 := hB
      have hspan_eq : Submodule.span ℝ ({u} : Set (Fin 3 → ℝ)) = LinearMap.range B.mulVecLin := by
        refine Submodule.eq_of_le_of_finrank_eq
          ((Submodule.span_singleton_le_iff_mem _ _).mpr hu_mem) ?_
        have hpos : Module.finrank ℝ ↥(Submodule.span ℝ ({u} : Set (Fin 3 → ℝ))) = 1 :=
          finrank_span_singleton hu0
        have hle' := Submodule.finrank_mono
          ((Submodule.span_singleton_le_iff_mem u _).mpr hu_mem)
        omega
      have hcol (j : Fin 3) : ∃ c : ℝ, c • u = B.mulVecLin (Pi.single j 1) := by
        have hmem : B.mulVecLin (Pi.single j 1) ∈ Submodule.span ℝ ({u} : Set (Fin 3 → ℝ)) := by
          rw [hspan_eq]; exact ⟨Pi.single j 1, rfl⟩
        exact Submodule.mem_span_singleton.mp hmem
      choose v hv using hcol
      refine ⟨u, v, fun i j ↦ ?_⟩
      have hij : B i j = (B.mulVecLin (Pi.single j 1)) i := by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hij, ← hv j, Pi.smul_apply, smul_eq_mul, mul_comm]
  obtain ⟨u, v, huv⟩ := hex
  simp only [Matrix.det_fin_three, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, huv]
  ring

private lemma det_eq_zero_of_rank_eq_three_contradiction {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM3 : M.rank = 3) (hdet : M.det = 0) : False := by
  have hlin : ¬ LinearIndependent ℝ M.col := by
    rw [Matrix.linearIndependent_col_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero, not_not]
    exact hdet
  rw [Fintype.linearIndependent_iff] at hlin
  push Not at hlin
  obtain ⟨g, hg, i, hi⟩ := hlin
  have hmul : M *ᵥ g = 0 := by
    ext k
    have hk := congrFun hg k
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul, Pi.zero_apply] at hk
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hk
  have hinj : M.mulVec.Injective :=
    (Matrix.rank_eq_card_iff_mulVec_injective M).mp (hM3.trans (Fintype.card_fin 3).symm)
  have hg0 : g = 0 := hinj (hmul.trans (Matrix.mulVec_zero M).symm)
  exact hi (congrFun hg0 i)

private lemma exists_det_sub_smul_eq_zero_of_rank_three {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hCM : SatisfiesCM A B) (hA3 : A.rank = 3) (hB_ne2 : B.rank ≠ 2) :
    ∃ t₀ : ℝ, (A - t₀ • B).det = 0 := by
  have hAdet : A.det ≠ 0 := fun h0 ↦ det_eq_zero_of_rank_eq_three_contradiction hA3 h0
  have hB_le3 : B.rank ≤ 3 := rank_le_three B
  by_cases hB3 : B.rank = 3
  · have hBdet : B.det ≠ 0 := fun h0 ↦ det_eq_zero_of_rank_eq_three_contradiction hB3 h0
    let g : ℝ → ℝ := fun s ↦ (B - s • A).det
    have hg_cont : Continuous g :=
      Continuous.matrix_det (continuous_matrix fun _ _ ↦ by fun_prop)
    have hnhds : ∀ᶠ s in nhds (0 : ℝ), |g s - B.det| < |B.det| / 2 := by
      have ht := hg_cont.tendsto 0
      rw [Metric.tendsto_nhds] at ht
      simpa [g, Real.dist_eq] using ht (|B.det| / 2) (half_pos (abs_pos.mpr hBdet))
    rw [Metric.eventually_nhds_iff] at hnhds
    obtain ⟨δ, hδ_pos, hδ⟩ := hnhds
    let R : ℝ := (δ / 2)⁻¹
    have hR_pos : 0 < R := by positivity
    have hR_inv : |R⁻¹| < δ := by
      rw [inv_inv, abs_of_pos (half_pos hδ_pos)]; linarith
    have hnR_inv : |(-R)⁻¹| < δ := by
      rw [inv_neg, abs_neg, inv_inv, abs_of_pos (half_pos hδ_pos)]; linarith
    have hg_pos := hδ (y := R⁻¹) (by simpa [Real.dist_eq] using hR_inv)
    have hg_neg := hδ (y := (-R)⁻¹) (by simpa [Real.dist_eq] using hnR_inv)
    let f : ℝ → ℝ := fun t ↦ (A - t • B).det
    have hf_cont : Continuous f :=
      Continuous.matrix_det (continuous_matrix fun _ _ ↦ by fun_prop)
    have hf_eq (t : ℝ) (ht : t ≠ 0) : f t = -t ^ 3 * g t⁻¹ := by
      have hmat : A - t • B = (-t) • (B - t⁻¹ • A) := by
        ext i j; simp; field_simp; ring
      dsimp only [f, g]
      rw [hmat, Matrix.det_smul, Fintype.card_fin]
      ring
    rcases lt_or_gt_of_ne hBdet with hBlt | hBgt
    · have h1 : g R⁻¹ < 0 := by
        rw [abs_of_neg hBlt] at hg_pos; linarith [(abs_lt.mp hg_pos).2]
      have h2 : g (-R)⁻¹ < 0 := by
        rw [abs_of_neg hBlt] at hg_neg; linarith [(abs_lt.mp hg_neg).2]
      have hf_neg : f (-R) ≤ 0 := by
        rw [hf_eq (-R) (neg_ne_zero.mpr hR_pos.ne')]
        have : -(-R) ^ 3 = R ^ 3 := by ring
        rw [this]; nlinarith [pow_pos hR_pos 3]
      have hf_pos : 0 ≤ f R := by
        rw [hf_eq R hR_pos.ne']; nlinarith [pow_pos hR_pos 3]
      obtain ⟨t₀, _, ht₀⟩ := intermediate_value_Icc (by linarith : -R ≤ R)
        hf_cont.continuousOn ⟨hf_neg, hf_pos⟩
      exact ⟨t₀, ht₀⟩
    · have h1 : 0 < g R⁻¹ := by
        rw [abs_of_pos hBgt] at hg_pos; linarith [(abs_lt.mp hg_pos).1]
      have h2 : 0 < g (-R)⁻¹ := by
        rw [abs_of_pos hBgt] at hg_neg; linarith [(abs_lt.mp hg_neg).1]
      have hf_pos : 0 ≤ f (-R) := by
        rw [hf_eq (-R) (neg_ne_zero.mpr hR_pos.ne')]
        have : -(-R) ^ 3 = R ^ 3 := by ring
        rw [this]; nlinarith [pow_pos hR_pos 3]
      have hf_neg : f R ≤ 0 := by
        rw [hf_eq R hR_pos.ne']; nlinarith [pow_pos hR_pos 3]
      obtain ⟨t₀, _, ht₀⟩ := intermediate_value_Icc' (by linarith : -R ≤ R)
        hf_cont.continuousOn ⟨hf_neg, hf_pos⟩
      exact ⟨t₀, ht₀⟩
  · have hB_le1 : B.rank ≤ 1 := by omega
    have hslope : (A - B).det - A.det ≠ 0 := by
      intro h0
      have hconst (t : ℝ) : (A - t • B).det = A.det := by
        rw [det_sub_smul_affine_of_rank_le_one hB_le1 t, h0, mul_zero, add_zero]
      refine not_satisfiesCM_of_abs_det_le_sq_zero (A := A) (B := B) (C := |A.det| + 1)
        (by positivity) (fun y _ hy2 ↦ ?_) hCM
      have hdet_y : (y 0 • A + y 1 • B).det = y 0 ^ 3 * A.det := by
        by_cases hy0 : y 0 = 0
        · have hlt : (y 0 • A + y 1 • B).rank < 3 := by
            rw [hy0, zero_smul, zero_add]
            have hlin : (y 1 • B).mulVecLin = y 1 • B.mulVecLin := by
              ext x i; simp
            have hle : LinearMap.range (y 1 • B).mulVecLin ≤ LinearMap.range B.mulVecLin := by
              rintro _ ⟨x, rfl⟩; exact ⟨y 1 • x, by simp [hlin, map_smul]⟩
            have hr1 : (y 1 • B).rank ≤ 1 := (Submodule.finrank_mono hle).trans hB_le1
            omega
          rw [det_eq_zero_of_rank_lt_three hlt, hy0]; ring
        · have hmat : y 0 • A + y 1 • B = y 0 • (A - (-y 1 / y 0) • B) := by
            ext i j; simp; field_simp; ring
          rw [hmat, Matrix.det_smul, Fintype.card_fin, hconst]
      have hy0_le : |y 0| ≤ 1 := by
        have h0 : |y 0| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y 0
        linarith
      rw [hdet_y, abs_mul, abs_pow]
      calc |y 0| ^ 3 * |A.det| = |A.det| * |y 0| * |y 0| ^ 2 := by ring
        _ ≤ (|A.det| + 1) * |y 0| ^ 2 := by
          have h1 : |A.det| * |y 0| ≤ |A.det| + 1 := by nlinarith [abs_nonneg A.det]
          exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    refine ⟨-A.det / ((A - B).det - A.det), ?_⟩
    rw [det_sub_smul_affine_of_rank_le_one hB_le1]
    field_simp
    ring

private theorem exists_equiv_rank_two_of_irreducible_cm {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hirr : IsIrreducibleQuadPair A B) (hCM : SatisfiesCM A B) :
    ∃ A' B' : Matrix (Fin 3) (Fin 3) ℝ,
      AreEquivQuadPairs A B A' B' ∧ A'.rank = 2 := by
  have h1 := isIrreducibleQuadPair_one_lt_rank hirr
  have hAle3 : A.rank ≤ 3 := rank_le_three A
  have hBle3 : B.rank ≤ 3 := rank_le_three B
  by_cases hA2 : A.rank = 2
  · exact ⟨A, B, areEquivQuadPairs_refl A B, hA2⟩
  by_cases hB2 : B.rank = 2
  · exact ⟨B, A, areEquivQuadPairs_swap A B, hB2⟩
  by_cases hA3 : A.rank = 3
  · obtain ⟨t₀, ht₀⟩ := exists_det_sub_smul_eq_zero_of_rank_three hCM hA3 hB2
    have heq₁ : AreEquivQuadPairs A B (A - t₀ • B) B := areEquivQuadPairs_sub_smul_left A B t₀
    have hirr₁ : IsIrreducibleQuadPair (A - t₀ • B) B :=
      (areEquivQuadPairs_isIrreducibleQuadPair heq₁).mp hirr
    have hCM₁ : SatisfiesCM (A - t₀ • B) B :=
      (areEquivQuadPairs_satisfiesCM heq₁).mp hCM
    have hlt3 : (A - t₀ • B).rank < 3 := by
      by_contra hge
      exact det_eq_zero_of_rank_eq_three_contradiction
        (le_antisymm (rank_le_three _) (not_lt.mp hge)) ht₀
    by_cases hsub2 : (A - t₀ • B).rank = 2
    · exact ⟨A - t₀ • B, B, heq₁, hsub2⟩
    · have hsub_le1 : (A - t₀ • B).rank ≤ 1 := by omega
      have hB3 : B.rank = 3 := by
        have := isIrreducibleQuadPair_one_lt_rank hirr₁
        omega
      have hCM₂ : SatisfiesCM B (A - t₀ • B) :=
        (areEquivQuadPairs_satisfiesCM (areEquivQuadPairs_swap _ _)).mp hCM₁
      have hirr₂ : IsIrreducibleQuadPair B (A - t₀ • B) :=
        (areEquivQuadPairs_isIrreducibleQuadPair (areEquivQuadPairs_swap _ _)).mp hirr₁
      have hsub_ne2 : (A - t₀ • B).rank ≠ 2 := hsub2
      obtain ⟨t₁, ht₁⟩ := exists_det_sub_smul_eq_zero_of_rank_three hCM₂ hB3 hsub_ne2
      have heq₂ : AreEquivQuadPairs B (A - t₀ • B) (B - t₁ • (A - t₀ • B)) (A - t₀ • B) :=
        areEquivQuadPairs_sub_smul_left _ _ t₁
      have hirr₃ : IsIrreducibleQuadPair (B - t₁ • (A - t₀ • B)) (A - t₀ • B) :=
        (areEquivQuadPairs_isIrreducibleQuadPair heq₂).mp hirr₂
      have hgt1 : 1 < (B - t₁ • (A - t₀ • B)).rank := by
        have := isIrreducibleQuadPair_one_lt_rank hirr₃
        omega
      have hlt3' : (B - t₁ • (A - t₀ • B)).rank < 3 := by
        by_contra hge
        exact det_eq_zero_of_rank_eq_three_contradiction
          (le_antisymm (rank_le_three _) (not_lt.mp hge)) ht₁
      refine ⟨B - t₁ • (A - t₀ • B), A - t₀ • B, ?_, by omega⟩
      exact areEquivQuadPairs_trans heq₁
        (areEquivQuadPairs_trans (areEquivQuadPairs_swap _ _) heq₂)
  · have hB3 : B.rank = 3 := by omega
    have hCM' : SatisfiesCM B A :=
      (areEquivQuadPairs_satisfiesCM (areEquivQuadPairs_swap A B)).mp hCM
    have hirr' : IsIrreducibleQuadPair B A :=
      (areEquivQuadPairs_isIrreducibleQuadPair (areEquivQuadPairs_swap A B)).mp hirr
    obtain ⟨t₀, ht₀⟩ := exists_det_sub_smul_eq_zero_of_rank_three hCM' hB3 hA2
    have heq₁ : AreEquivQuadPairs B A (B - t₀ • A) A := areEquivQuadPairs_sub_smul_left B A t₀
    have hirr₁ : IsIrreducibleQuadPair (B - t₀ • A) A :=
      (areEquivQuadPairs_isIrreducibleQuadPair heq₁).mp hirr'
    have hlt3 : (B - t₀ • A).rank < 3 := by
      by_contra hge
      exact det_eq_zero_of_rank_eq_three_contradiction
        (le_antisymm (rank_le_three _) (not_lt.mp hge)) ht₀
    have hgt1 : 1 < (B - t₀ • A).rank := by
      have := isIrreducibleQuadPair_one_lt_rank hirr₁
      omega
    exact ⟨B - t₀ • A, A, areEquivQuadPairs_trans (areEquivQuadPairs_swap A B) heq₁, by omega⟩

/-- **Repaired Claim 2 (`L373–380`)**: every `(CM)` pair `(A, B)` is equivalent to a pair
`(A', B')` with `A'.rank = 2`. -/
theorem exists_equiv_rank_two_of_satisfiesCM {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hCM : SatisfiesCM A B) :
    ∃ A' B' : Matrix (Fin 3) (Fin 3) ℝ,
      AreEquivQuadPairs A B A' B' ∧ A'.rank = 2 :=
  exists_equiv_rank_two_of_irreducible_cm (satisfiesCM_isIrreducibleQuadPair hCM) hCM

end ClaimTwoCounterexampleAndRepair

section DiagonalizationAndNormalForms

private def gl_of_det_ne_zero (M : Matrix (Fin 3) (Fin 3) ℝ) (hdet : M.det ≠ 0) :
    Matrix.GeneralLinearGroup (Fin 3) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero M hdet

private lemma gl_of_det_ne_zero_val (M : Matrix (Fin 3) (Fin 3) ℝ) (hdet : M.det ≠ 0) :
    (gl_of_det_ne_zero M hdet).1 = M := rfl

private lemma areEquivQuadPairs_congr_gl_eq {A B A' B' : Matrix (Fin 3) (Fin 3) ℝ}
    (M : Matrix.GeneralLinearGroup (Fin 3) ℝ)
    (hA' : M.1ᵀ * A * M.1 = A') (hB' : M.1ᵀ * B * M.1 = B') :
    AreEquivQuadPairs A B A' B' :=
  ⟨M, 1, by simp [hA'], by simp [hB']⟩

private lemma scale_left_equiv_eq {A B A' : Matrix (Fin 3) (Fin 3) ℝ} {c : ℝ}
    (hc : c ≠ 0) (hA' : c • A = A') :
    AreEquivQuadPairs A B A' B := by
  rw [← hA']
  exact areEquivQuadPairs_trans (areEquivQuadPairs_swap A B)
    (areEquivQuadPairs_trans (areEquivQuadPairs_smul_right B A hc)
      (areEquivQuadPairs_swap B (c • A)))

private lemma scale_right_equiv_eq {A B B' : Matrix (Fin 3) (Fin 3) ℝ} {c : ℝ}
    (hc : c ≠ 0) (hB' : c • B = B') :
    AreEquivQuadPairs A B A B' := by
  rw [← hB']; exact areEquivQuadPairs_smul_right A B hc

private lemma cmDiagMatA_eq (s₁ : ℝ) : cmDiagMatA s₁ = Matrix.diagonal ![0, 1, s₁] := rfl
private lemma cmDiagMatB_eq (s₂ : ℝ) : cmDiagMatB s₂ = Matrix.diagonal ![1, s₂, 0] := rfl
private lemma cmCrossMatA_eq :
    cmCrossMatA = Matrix.of ![![0, 0, 0], ![0, 0, 1 / 2], ![0, 1 / 2, 0]] := rfl
private lemma cmCrossMatB_eq : cmCrossMatB = Matrix.diagonal ![1, 1, -1] := rfl

private lemma det3_formula (M : Matrix (Fin 3) (Fin 3) ℝ) :
    M.det =
      M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) -
      M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0) +
      M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0) := by
  simp [Matrix.det_fin_three]; ring

private lemma det_of_rows (r0 r1 r2 : Fin 3 → ℝ) :
    (Matrix.of ![r0, r1, r2]).det =
      r0 0 * (r1 1 * r2 2 - r1 2 * r2 1) -
      r0 1 * (r1 0 * r2 2 - r1 2 * r2 0) +
      r0 2 * (r1 0 * r2 1 - r1 1 * r2 0) :=
  det3_formula _

private lemma mul3_apply (A B : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_three]

private lemma congr3_apply (Q A : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    (Qᵀ * A * Q) i j =
      Q 0 i * (A 0 0 * Q 0 j + A 0 1 * Q 1 j + A 0 2 * Q 2 j) +
      Q 1 i * (A 1 0 * Q 0 j + A 1 1 * Q 1 j + A 1 2 * Q 2 j) +
      Q 2 i * (A 2 0 * Q 0 j + A 2 1 * Q 1 j + A 2 2 * Q 2 j) := by
  simp only [mul3_apply, Matrix.transpose_apply]; ring

private lemma congr_diagonal3 (d₀ d₁ d₂ a₀ a₁ a₂ : ℝ) :
    (Matrix.diagonal ![d₀, d₁, d₂])ᵀ * Matrix.diagonal ![a₀, a₁, a₂] *
        Matrix.diagonal ![d₀, d₁, d₂] =
      Matrix.diagonal ![d₀ ^ 2 * a₀, d₁ ^ 2 * a₁, d₂ ^ 2 * a₂] := by
  ext i j; fin_cases i <;> fin_cases j <;> rw [congr3_apply] <;> simp <;> ring

private theorem sylvester_exists_gl_three {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) :
    ∃ (P : Matrix.GeneralLinearGroup (Fin 3) ℝ) (s : Fin 3 → ℝ),
      (∀ i, s i = 0 ∨ s i = 1 ∨ s i = -1) ∧ P.1ᵀ * A * P.1 = Matrix.diagonal s := by
  have hH : A.IsHermitian := hA
  let U := hH.eigenvectorUnitary
  have hU_det : (U : Matrix (Fin 3) (Fin 3) ℝ).det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det (Unitary.coe_star_mul_self U)
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at h1
    exact zero_ne_one h1
  let P₀ := gl_of_det_ne_zero (U : Matrix (Fin 3) (Fin 3) ℝ) hU_det
  have hU_diag : P₀.1ᵀ * A * P₀.1 = Matrix.diagonal hH.eigenvalues := by
    have hsp := hH.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] at hsp
    exact hsp
  let d : Fin 3 → ℝ := hH.eigenvalues
  let w : Fin 3 → ℝ := fun i ↦ if d i = 0 then 1 else 1 / Real.sqrt |d i|
  let s : Fin 3 → ℝ := fun i ↦ if d i = 0 then 0 else d i / |d i|
  have hw_det : (Matrix.diagonal w).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    dsimp only [w]; split_ifs with hd
    · exact one_ne_zero
    · have : 0 < |d i| := abs_pos.mpr hd
      positivity
  let D := gl_of_det_ne_zero (Matrix.diagonal w) hw_det
  have hD_diag : D.1ᵀ * Matrix.diagonal d * D.1 = Matrix.diagonal s := by
    have hw_eq : Matrix.diagonal w = Matrix.diagonal ![w 0, w 1, w 2] := by
      congr 1; ext i; fin_cases i <;> rfl
    have hd_eq : Matrix.diagonal d = Matrix.diagonal ![d 0, d 1, d 2] := by
      congr 1; ext i; fin_cases i <;> rfl
    have hs_eq : Matrix.diagonal s = Matrix.diagonal ![s 0, s 1, s 2] := by
      congr 1; ext i; fin_cases i <;> rfl
    have hcoord (i : Fin 3) : w i ^ 2 * d i = s i := by
      dsimp only [w, s]
      split_ifs with hd
      · simp [hd]
      · have hsq : Real.sqrt |d i| ^ 2 = |d i| := Real.sq_sqrt (abs_nonneg _)
        field_simp; nlinarith [hsq]
    rw [gl_of_det_ne_zero_val, hw_eq, hd_eq, hs_eq, congr_diagonal3]
    congr 1; ext i; fin_cases i <;> simp [hcoord]
  refine ⟨P₀ * D, s, fun i ↦ ?_, ?_⟩
  · dsimp only [s]; split_ifs with hd
    · exact Or.inl rfl
    · rcases lt_or_gt_of_ne hd with hn | hp
      · exact Or.inr (Or.inr (by rw [abs_of_neg hn, div_neg, div_self hd]))
      · exact Or.inr (Or.inl (by simp [abs_of_pos hp, div_self hp.ne']))
  · calc (P₀ * D).1ᵀ * A * (P₀ * D).1
        = D.1ᵀ * (P₀.1ᵀ * A * P₀.1) * D.1 := by
          simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Matrix.diagonal s := by rw [hU_diag, hD_diag]

private theorem exists_equiv_cmDiagMatA_of_rank_two {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.IsSymm) (hA2 : A.rank = 2) :
    ∃ (s₁ : ℝ) (B' : Matrix (Fin 3) (Fin 3) ℝ),
      s₁ ∈ ({-1, 1} : Set ℝ) ∧ AreEquivQuadPairs A B (cmDiagMatA s₁) B' := by
  obtain ⟨P, s, hs, hdiag⟩ := sylvester_exists_gl_three hA
  have hrank_s : (Matrix.diagonal s).rank = 2 := by
    rw [← hdiag, rank_congr_gl, hA2]
  rw [Matrix.rank_diagonal, Fintype.card_subtype, Finset.card_filter, Fin.sum_univ_three]
    at hrank_s
  have hex_perm : ∃ (Q : Matrix.GeneralLinearGroup (Fin 3) ℝ) (ε₁ ε₂ : ℝ),
      ε₁ ∈ ({-1, 1} : Set ℝ) ∧ ε₂ ∈ ({-1, 1} : Set ℝ) ∧
      Q.1ᵀ * Matrix.diagonal s * Q.1 = Matrix.diagonal ![0, ε₁, ε₂] := by
    have hs_mem (i : Fin 3) (hi : s i ≠ 0) : s i ∈ ({-1, 1} : Set ℝ) := by
      rcases hs i with h0 | h1 | hm1
      · exact absurd h0 hi
      · simp [h1]
      · simp [hm1]
    by_cases h0 : s 0 = 0 <;> by_cases h1 : s 1 = 0 <;> by_cases h2 : s 2 = 0
    · simp [h0, h1, h2] at hrank_s
    · simp [h0, h1, h2] at hrank_s
    · simp [h0, h1, h2] at hrank_s
    · refine ⟨1, s 1, s 2, hs_mem 1 h1, hs_mem 2 h2, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [h0]
    · simp [h0, h1, h2] at hrank_s
    · let Qmat : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1]]
      refine ⟨gl_of_det_ne_zero Qmat (by rw [det3_formula]; norm_num [Qmat]),
        s 0, s 2, hs_mem 0 h0, hs_mem 2 h2, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        rw [gl_of_det_ne_zero_val, congr3_apply] <;>
        simp [Qmat, h1]
    · let Qmat : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]]
      refine ⟨gl_of_det_ne_zero Qmat (by rw [det3_formula]; norm_num [Qmat]),
        s 0, s 1, hs_mem 0 h0, hs_mem 1 h1, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        rw [gl_of_det_ne_zero_val, congr3_apply] <;>
        simp [Qmat, h2]
    · simp [h0, h1, h2] at hrank_s
  obtain ⟨Q, ε₁, ε₂, hε₁, hε₂, hQ⟩ := hex_perm
  have heq₁ : AreEquivQuadPairs A B (Matrix.diagonal ![0, ε₁, ε₂])
      (Q.1ᵀ * (P.1ᵀ * B * P.1) * Q.1) :=
    areEquivQuadPairs_trans (areEquivQuadPairs_congr_gl_eq P hdiag rfl)
      (areEquivQuadPairs_congr_gl_eq Q hQ rfl)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hε₁ hε₂
  rcases hε₁ with rfl | rfl
  · refine ⟨-ε₂, Q.1ᵀ * (P.1ᵀ * B * P.1) * Q.1, ?_, ?_⟩
    · rcases hε₂ with rfl | rfl <;> simp
    · have hsc : (-1 : ℝ) • Matrix.diagonal ![0, -1, ε₂] = cmDiagMatA (-ε₂) := by
        rw [cmDiagMatA_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp
      exact areEquivQuadPairs_trans heq₁ (scale_left_equiv_eq (by norm_num) hsc)
  · refine ⟨ε₂, Q.1ᵀ * (P.1ᵀ * B * P.1) * Q.1, ?_, ?_⟩
    · rcases hε₂ with rfl | rfl <;> simp
    · rwa [← cmDiagMatA_eq ε₂] at heq₁

private theorem classification_case_one {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hB : B.IsSymm) (hCM : SatisfiesCM (cmDiagMatA (-1)) B) :
    (∃ s₂ ∈ ({-1, 1} : Set ℝ),
      AreEquivQuadPairs (cmDiagMatA (-1)) B (cmDiagMatA (-1)) (cmDiagMatB s₂)) ∨
    AreEquivQuadPairs (cmDiagMatA (-1)) B cmCrossMatA cmCrossMatB := by
  let A₁ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 0, 0], ![0, 0, 1], ![0, 1, 0]]
  let Q₁mat : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![1, 0, 0], ![0, 1 / Real.sqrt 2, 1 / Real.sqrt 2],
      ![0, 1 / Real.sqrt 2, -(1 / Real.sqrt 2)]]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hQ₁_det : Q₁mat.det ≠ 0 := by
    dsimp only [Q₁mat]
    rw [det_of_rows]
    change 1 * (1 / Real.sqrt 2 * -(1 / Real.sqrt 2) - 1 / Real.sqrt 2 * (1 / Real.sqrt 2)) -
        0 * (0 * -(1 / Real.sqrt 2) - 1 / Real.sqrt 2 * 0) +
        0 * (0 * (1 / Real.sqrt 2) - 1 / Real.sqrt 2 * 0) ≠ 0
    have hd : 1 * (1 / Real.sqrt 2 * -(1 / Real.sqrt 2) - 1 / Real.sqrt 2 * (1 / Real.sqrt 2)) -
        0 * (0 * -(1 / Real.sqrt 2) - 1 / Real.sqrt 2 * 0) +
        0 * (0 * (1 / Real.sqrt 2) - 1 / Real.sqrt 2 * 0) = -(2 / Real.sqrt 2 ^ 2) := by ring
    rw [hd, hsq2]; norm_num
  let Q₁ := gl_of_det_ne_zero Q₁mat hQ₁_det
  have hQ₁A : Q₁.1ᵀ * cmDiagMatA (-1) * Q₁.1 = A₁ := by
    rw [cmDiagMatA_eq, gl_of_det_ne_zero_val]
    ext i j; fin_cases i <;> fin_cases j <;>
      dsimp only [Q₁mat, A₁] <;>
      rw [congr3_apply] <;> simp <;> field_simp <;> linarith [hsq2]
  let B₁ : Matrix (Fin 3) (Fin 3) ℝ := Q₁.1ᵀ * B * Q₁.1
  have hB₁_symm : B₁.IsSymm := isSymm_congr_gl hB Q₁
  have heq₁ : AreEquivQuadPairs (cmDiagMatA (-1)) B A₁ B₁ :=
    areEquivQuadPairs_congr_gl_eq Q₁ hQ₁A rfl
  have hCM₁ : SatisfiesCM A₁ B₁ := (areEquivQuadPairs_satisfiesCM heq₁).mp hCM
  let a : ℝ := B₁ 0 0; let b : ℝ := B₁ 0 1; let c : ℝ := B₁ 0 2
  let d : ℝ := B₁ 1 1; let f : ℝ := B₁ 1 2; let g : ℝ := B₁ 2 2
  have ha_ne : a ≠ 0 := by
    intro ha0
    let C : ℝ := 2 * |b| * |c| * (1 + |f|) + b ^ 2 * |g| + c ^ 2 * |d| + 1
    refine not_satisfiesCM_of_abs_det_le_sq_one (A := A₁) (B := B₁) (C := C)
      (by positivity) (fun y _ hy2 ↦ ?_) hCM₁
    have hy0_le : |y 0| ≤ 1 := by
      have h0 : |y 0| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y 0
      linarith
    have hy1_le : |y 1| ≤ 1 := by
      have h1 : |y 1| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y 1
      linarith
    have hdet : (y 0 • A₁ + y 1 • B₁).det =
        y 1 ^ 2 * (2 * b * c * (y 0 + y 1 * f) - b ^ 2 * (y 1 * g) - c ^ 2 * (y 1 * d)) := by
      have h10 : B₁ 1 0 = b := (hB₁_symm.apply 1 0).symm
      have h20 : B₁ 2 0 = c := (hB₁_symm.apply 2 0).symm
      have h21 : B₁ 2 1 = f := (hB₁_symm.apply 2 1).symm
      rw [det3_formula]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        show B₁ 0 0 = 0 from ha0, show B₁ 0 1 = b from rfl, show B₁ 0 2 = c from rfl,
        show B₁ 1 1 = d from rfl, show B₁ 1 2 = f from rfl, show B₁ 2 2 = g from rfl,
        h10, h20, h21]
      dsimp only [A₁, Matrix.of_apply]; norm_num; ring
    rw [hdet, abs_mul, abs_pow]
    have hfac : |2 * b * c * (y 0 + y 1 * f) - b ^ 2 * (y 1 * g) - c ^ 2 * (y 1 * d)| ≤ C := by
      calc |2 * b * c * (y 0 + y 1 * f) - b ^ 2 * (y 1 * g) - c ^ 2 * (y 1 * d)|
          ≤ |2 * b * c * (y 0 + y 1 * f)| + |b ^ 2 * (y 1 * g)| + |c ^ 2 * (y 1 * d)| := by
            linarith [abs_sub (2 * b * c * (y 0 + y 1 * f) - b ^ 2 * (y 1 * g))
              (c ^ 2 * (y 1 * d)), abs_sub (2 * b * c * (y 0 + y 1 * f)) (b ^ 2 * (y 1 * g))]
        _ = 2 * |b| * |c| * |y 0 + y 1 * f| + b ^ 2 * (|y 1| * |g|) +
              c ^ 2 * (|y 1| * |d|) := by
            simp only [abs_mul, abs_pow, sq_abs]; norm_num
        _ ≤ 2 * |b| * |c| * (1 + |f|) + b ^ 2 * (1 * |g|) + c ^ 2 * (1 * |d|) := by
            have htri : |y 0 + y 1 * f| ≤ 1 + |f| := by
              calc |y 0 + y 1 * f| ≤ |y 0| + |y 1| * |f| := by
                    simpa [abs_mul] using abs_add_le (y 0) (y 1 * f)
                _ ≤ 1 + 1 * |f| := by gcongr
                _ = 1 + |f| := by ring
            gcongr
        _ ≤ C := by dsimp only [C]; linarith
    calc |y 1| ^ 2 * |2 * b * c * (y 0 + y 1 * f) - b ^ 2 * (y 1 * g) - c ^ 2 * (y 1 * d)|
        ≤ |y 1| ^ 2 * C := by gcongr
      _ = C * |y 1| ^ 2 := mul_comm _ _
  let M₁mat : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![1, -(b / a), -(c / a)], ![0, 1, 0], ![0, 0, 1]]
  let M₁ := gl_of_det_ne_zero M₁mat (by rw [det3_formula]; norm_num [M₁mat])
  have hM₁A : M₁.1ᵀ * A₁ * M₁.1 = A₁ := by
    rw [gl_of_det_ne_zero_val]
    ext i j; fin_cases i <;> fin_cases j <;>
      dsimp only [M₁mat, A₁] <;>
      rw [congr3_apply] <;> norm_num
  let d' : ℝ := d - b ^ 2 / a; let f' : ℝ := f - b * c / a; let g' : ℝ := g - c ^ 2 / a
  let B₂ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![a, d', g']
  have hM₁B : M₁.1ᵀ * B₁ * M₁.1 - f' • A₁ = B₂ := by
    have h10 : B₁ 1 0 = b := (hB₁_symm.apply 1 0).symm
    have h20 : B₁ 2 0 = c := (hB₁_symm.apply 2 0).symm
    have h21 : B₁ 2 1 = f := (hB₁_symm.apply 2 1).symm
    rw [gl_of_det_ne_zero_val]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] <;>
      dsimp only [M₁mat, A₁, B₂] <;>
      rw [congr3_apply] <;>
      simp only [show B₁ 0 0 = a from rfl, show B₁ 0 1 = b from rfl, show B₁ 0 2 = c from rfl,
        show B₁ 1 1 = d from rfl, show B₁ 1 2 = f from rfl, show B₁ 2 2 = g from rfl,
        h10, h20, h21, d', f', g', Matrix.diagonal_apply, Matrix.of_apply] <;>
      norm_num <;> field_simp <;> ring
  have heq₂ : AreEquivQuadPairs A₁ B₁ A₁ B₂ := by
    refine areEquivQuadPairs_trans (areEquivQuadPairs_congr_gl_eq M₁ hM₁A rfl) ?_
    rw [← hM₁B]; exact areEquivQuadPairs_sub_smul A₁ (M₁.1ᵀ * B₁ * M₁.1) f'
  have hCM₂ : SatisfiesCM A₁ B₂ := (areEquivQuadPairs_satisfiesCM heq₂).mp hCM₁
  have hd'_ne : d' ≠ 0 := by
    intro hd0
    refine not_satisfiesCM_of_abs_det_le_sq_zero (A := A₁) (B := B₂) (C := |a| + 1)
      (by positivity) (fun y _ hy2 ↦ ?_) hCM₂
    have hy1_le : |y 1| ≤ 1 := by
      have h1 : |y 1| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y 1
      linarith
    have hdet : (y 0 • A₁ + y 1 • B₂).det = -a * y 1 * y 0 ^ 2 := by
      rw [det3_formula]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, B₂, hd0]
      dsimp only [A₁, Matrix.diagonal_apply, Matrix.of_apply]; norm_num; ring
    rw [hdet, abs_mul, abs_mul, abs_neg, abs_pow]
    calc |a| * |y 1| * |y 0| ^ 2 ≤ |a| * 1 * |y 0| ^ 2 := by gcongr
      _ ≤ (|a| + 1) * |y 0| ^ 2 := by
        have h1 : |a| * 1 ≤ |a| + 1 := by linarith
        exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  have hg'_ne : g' ≠ 0 := by
    intro hg0
    refine not_satisfiesCM_of_abs_det_le_sq_zero (A := A₁) (B := B₂) (C := |a| + 1)
      (by positivity) (fun y _ hy2 ↦ ?_) hCM₂
    have hy1_le : |y 1| ≤ 1 := by
      have h1 : |y 1| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y 1
      linarith
    have hdet : (y 0 • A₁ + y 1 • B₂).det = -a * y 1 * y 0 ^ 2 := by
      rw [det3_formula]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, B₂, hg0]
      dsimp only [A₁, Matrix.diagonal_apply, Matrix.of_apply]; norm_num; ring
    rw [hdet, abs_mul, abs_mul, abs_neg, abs_pow]
    calc |a| * |y 1| * |y 0| ^ 2 ≤ |a| * 1 * |y 0| ^ 2 := by gcongr
      _ ≤ (|a| + 1) * |y 0| ^ 2 := by
        have h1 : |a| * 1 ≤ |a| + 1 := by linarith
        exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  have hex_eps : ∃ ε₁ ε₂ : ℝ, ε₁ ∈ ({-1, 1} : Set ℝ) ∧ ε₂ ∈ ({-1, 1} : Set ℝ) ∧
      AreEquivQuadPairs A₁ B₂ cmCrossMatA (Matrix.diagonal ![1, ε₁, ε₂]) := by
    have hpos_a : ∃ (a' d'' g'' : ℝ), 0 < a' ∧ d'' ≠ 0 ∧ g'' ≠ 0 ∧
        AreEquivQuadPairs A₁ B₂ A₁ (Matrix.diagonal ![a', d'', g'']) := by
      rcases lt_or_gt_of_ne ha_ne with hneg | hpos
      · refine ⟨-a, -d', -g', neg_pos.mpr hneg, neg_ne_zero.mpr hd'_ne, neg_ne_zero.mpr hg'_ne, ?_⟩
        have hsc : (-1 : ℝ) • B₂ = Matrix.diagonal ![-a, -d', -g'] := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [B₂]
        exact scale_right_equiv_eq (by norm_num) hsc
      · exact ⟨a, d', g', hpos, hd'_ne, hg'_ne, areEquivQuadPairs_refl A₁ B₂⟩
    obtain ⟨a', d'', g'', ha', hd'', hg'', heq_pos⟩ := hpos_a
    have hd''_abs : 0 < |d''| := abs_pos.mpr hd''
    have hg''_abs : 0 < |g''| := abs_pos.mpr hg''
    let S₁mat : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.diagonal ![1 / Real.sqrt a', 1 / Real.sqrt |d''|, 1 / Real.sqrt |g''|]
    have hS₁_det : S₁mat.det ≠ 0 := by
      have hsq_a_ne : Real.sqrt a' ≠ 0 := Real.sqrt_ne_zero'.mpr ha'
      rw [det3_formula]; simp [S₁mat, hsq_a_ne, hd''_abs.ne', hg''_abs.ne']
    let S₁ := gl_of_det_ne_zero S₁mat hS₁_det
    have hS₁A : S₁.1ᵀ * A₁ * S₁.1 = (2 / (Real.sqrt |d''| * Real.sqrt |g''|)) • cmCrossMatA := by
      rw [cmCrossMatA_eq, gl_of_det_ne_zero_val]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Matrix.smul_apply, smul_eq_mul] <;>
        dsimp only [S₁mat, A₁] <;>
        rw [congr3_apply] <;> simp <;> ring
    have hS₁B : S₁.1ᵀ * Matrix.diagonal ![a', d'', g''] * S₁.1 =
        Matrix.diagonal ![1, d'' / |d''|, g'' / |g''|] := by
      have hsq_a : Real.sqrt a' ^ 2 = a' := Real.sq_sqrt ha'.le
      rw [gl_of_det_ne_zero_val]
      dsimp only [S₁mat]
      rw [congr_diagonal3]
      congr 1; ext i; fin_cases i <;> simp [div_eq_inv_mul]
      field_simp; nlinarith [hsq_a]
    have hsign_mem (x : ℝ) (hx : x ≠ 0) : x / |x| ∈ ({-1, 1} : Set ℝ) := by
      rcases lt_or_gt_of_ne hx with hn | hp
      · simp [abs_of_neg hn, div_neg, div_self hx]
      · simp [abs_of_pos hp, div_self hx]
    have hsc_ne : (Real.sqrt |d''| * Real.sqrt |g''|) / 2 ≠ 0 := by positivity
    have hback : ((Real.sqrt |d''| * Real.sqrt |g''|) / 2) •
        ((2 / (Real.sqrt |d''| * Real.sqrt |g''|)) • cmCrossMatA) = cmCrossMatA := by
      rw [smul_smul]; field_simp; simp
    refine ⟨d'' / |d''|, g'' / |g''|, hsign_mem d'' hd'', hsign_mem g'' hg'', ?_⟩
    exact areEquivQuadPairs_trans heq_pos
      (areEquivQuadPairs_trans (areEquivQuadPairs_congr_gl_eq S₁ hS₁A hS₁B)
        (scale_left_equiv_eq hsc_ne hback))
  obtain ⟨ε₁, ε₂, hε₁, hε₂, heq₃⟩ := hex_eps
  have heq_base : AreEquivQuadPairs (cmDiagMatA (-1)) B cmCrossMatA
      (Matrix.diagonal ![1, ε₁, ε₂]) :=
    areEquivQuadPairs_trans heq₁ (areEquivQuadPairs_trans heq₂ heq₃)
  have hQ₁_cross : Q₁.1ᵀ * cmCrossMatA * Q₁.1 = (1 / 2 : ℝ) • cmDiagMatA (-1) := by
    rw [cmCrossMatA_eq, cmDiagMatA_eq, gl_of_det_ne_zero_val]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.smul_apply, smul_eq_mul] <;>
      dsimp only [Q₁mat] <;>
      rw [congr3_apply] <;> simp <;> field_simp <;> linarith [hsq2]
  let S₂mat : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![Real.sqrt 2, 1, 1]
  let S₂ := gl_of_det_ne_zero S₂mat (by rw [det3_formula]; simp [S₂mat])
  have hS₂A : S₂.1ᵀ * cmDiagMatA (-1) * S₂.1 = cmDiagMatA (-1) := by
    rw [cmDiagMatA_eq, gl_of_det_ne_zero_val]
    dsimp only [S₂mat]
    rw [congr_diagonal3]; congr 1; ext i; fin_cases i <;> simp [hsq2]
  have hsc2 : (2 : ℝ) • ((1 / 2 : ℝ) • cmDiagMatA (-1)) = cmDiagMatA (-1) := by
    rw [smul_smul]; norm_num
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hε₁ hε₂
  rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl
  · -- `ε₁ = -1, ε₂ = -1`
    refine Or.inl ⟨-1, by simp, ?_⟩
    have hQ₁_id : Q₁.1ᵀ * Matrix.diagonal ![1, -1, -1] * Q₁.1 = Matrix.diagonal ![1, -1, -1] := by
      rw [gl_of_det_ne_zero_val]
      ext i j; fin_cases i <;> fin_cases j <;>
        dsimp only [Q₁mat] <;>
        rw [congr3_apply] <;> simp <;> field_simp <;> linarith [hsq2]
    have hsub : Matrix.diagonal ![1, -1, -1] - (1 : ℝ) • cmDiagMatA (-1) =
        Matrix.diagonal ![1, -2, 0] := by
      rw [cmDiagMatA_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num
    have hhalf : (1 / 2 : ℝ) • Matrix.diagonal (![1, -2, 0] : Fin 3 → ℝ) =
        Matrix.diagonal ![1 / 2, -1, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hS₂B : S₂.1ᵀ * Matrix.diagonal ![1 / 2, -1, 0] * S₂.1 = cmDiagMatB (-1) := by
      rw [cmDiagMatB_eq, gl_of_det_ne_zero_val]
      dsimp only [S₂mat]
      rw [congr_diagonal3]; congr 1; ext i; fin_cases i <;> simp
    refine areEquivQuadPairs_trans heq_base
      (areEquivQuadPairs_trans (areEquivQuadPairs_congr_gl_eq Q₁ hQ₁_cross hQ₁_id) ?_)
    refine areEquivQuadPairs_trans (scale_left_equiv_eq (by norm_num) hsc2) ?_
    refine areEquivQuadPairs_trans (areEquivQuadPairs_sub_smul _ _ 1) ?_
    rw [hsub]
    exact areEquivQuadPairs_trans
      (scale_right_equiv_eq (by norm_num : (1 / 2 : ℝ) ≠ 0) hhalf)
      (areEquivQuadPairs_congr_gl_eq S₂ hS₂A hS₂B)
  · -- `ε₁ = -1, ε₂ = 1`
    refine Or.inr ?_
    let P₂₃mat : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]]
    let P₂₃ := gl_of_det_ne_zero P₂₃mat (by rw [det3_formula]; norm_num [P₂₃mat])
    have hPA : P₂₃.1ᵀ * cmCrossMatA * P₂₃.1 = cmCrossMatA := by
      rw [cmCrossMatA_eq, gl_of_det_ne_zero_val]
      ext i j; fin_cases i <;> fin_cases j <;>
        dsimp only [P₂₃mat] <;>
        rw [congr3_apply] <;> norm_num
    have hPB : P₂₃.1ᵀ * Matrix.diagonal ![1, -1, 1] * P₂₃.1 = cmCrossMatB := by
      rw [cmCrossMatB_eq, gl_of_det_ne_zero_val]
      ext i j; fin_cases i <;> fin_cases j <;>
        dsimp only [P₂₃mat] <;>
        rw [congr3_apply] <;> simp
    exact areEquivQuadPairs_trans heq_base (areEquivQuadPairs_congr_gl_eq P₂₃ hPA hPB)
  · -- `ε₁ = 1, ε₂ = -1`
    refine Or.inr ?_
    rwa [← cmCrossMatB_eq] at heq_base
  · -- `ε₁ = 1, ε₂ = 1`
    refine Or.inl ⟨1, by simp, ?_⟩
    have hQ₁_id : Q₁.1ᵀ * Matrix.diagonal ![1, 1, 1] * Q₁.1 = Matrix.diagonal ![1, 1, 1] := by
      rw [gl_of_det_ne_zero_val]
      ext i j; fin_cases i <;> fin_cases j <;>
        dsimp only [Q₁mat] <;>
        rw [congr3_apply] <;> simp <;> field_simp <;> linarith [hsq2]
    have hsub : Matrix.diagonal ![1, 1, 1] - (-1 : ℝ) • cmDiagMatA (-1) =
        Matrix.diagonal ![1, 2, 0] := by
      rw [cmDiagMatA_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num
    have hhalf : (1 / 2 : ℝ) • Matrix.diagonal (![1, 2, 0] : Fin 3 → ℝ) =
        Matrix.diagonal ![1 / 2, 1, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hS₂B : S₂.1ᵀ * Matrix.diagonal ![1 / 2, 1, 0] * S₂.1 = cmDiagMatB 1 := by
      rw [cmDiagMatB_eq, gl_of_det_ne_zero_val]
      dsimp only [S₂mat]
      rw [congr_diagonal3]; congr 1; ext i; fin_cases i <;> simp
    refine areEquivQuadPairs_trans heq_base
      (areEquivQuadPairs_trans (areEquivQuadPairs_congr_gl_eq Q₁ hQ₁_cross hQ₁_id) ?_)
    refine areEquivQuadPairs_trans (scale_left_equiv_eq (by norm_num) hsc2) ?_
    refine areEquivQuadPairs_trans
      (areEquivQuadPairs_sub_smul (cmDiagMatA (-1)) (Matrix.diagonal ![1, 1, 1]) (-1 : ℝ)) ?_
    rw [hsub]
    exact areEquivQuadPairs_trans
      (scale_right_equiv_eq (by norm_num : (1 / 2 : ℝ) ≠ 0) hhalf)
      (areEquivQuadPairs_congr_gl_eq S₂ hS₂A hS₂B)

private theorem classification_case_two {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hB : B.IsSymm) (hCM : SatisfiesCM (cmDiagMatA 1) B) :
    ∃ s₂ ∈ ({-1, 1} : Set ℝ),
      AreEquivQuadPairs (cmDiagMatA 1) B (cmDiagMatA 1) (cmDiagMatB s₂) := by
  let a : ℝ := B 0 0; let b : ℝ := B 0 1; let c : ℝ := B 0 2
  let d : ℝ := B 1 1; let f : ℝ := B 1 2; let g : ℝ := B 2 2
  have ha_ne : a ≠ 0 := by
    intro ha0
    let C : ℝ := 2 * |b| * |c| * |f| + b ^ 2 * (1 + |g|) + c ^ 2 * (1 + |d|) + 1
    refine not_satisfiesCM_of_abs_det_le_sq_one (A := cmDiagMatA 1) (B := B) (C := C)
      (by positivity) (fun y _ hy2 ↦ ?_) hCM
    have hy0_le : |y 0| ≤ 1 := by
      have h0 : |y 0| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y 0
      linarith
    have hy1_le : |y 1| ≤ 1 := by
      have h1 : |y 1| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y 1
      linarith
    have hdet : (y 0 • cmDiagMatA 1 + y 1 • B).det =
        y 1 ^ 2 * (2 * b * c * (y 1 * f) - b ^ 2 * (y 0 + y 1 * g) - c ^ 2 * (y 0 + y 1 * d)) := by
      have h10 : B 1 0 = b := (hB.apply 1 0).symm
      have h20 : B 2 0 = c := (hB.apply 2 0).symm
      have h21 : B 2 1 = f := (hB.apply 2 1).symm
      rw [det3_formula, cmDiagMatA_eq]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        show B 0 0 = 0 from ha0, show B 0 1 = b from rfl, show B 0 2 = c from rfl,
        show B 1 1 = d from rfl, show B 1 2 = f from rfl, show B 2 2 = g from rfl,
        h10, h20, h21, Matrix.diagonal_apply]
      norm_num; ring
    rw [hdet, abs_mul, abs_pow]
    have hfac :
        |2 * b * c * (y 1 * f) - b ^ 2 * (y 0 + y 1 * g) - c ^ 2 * (y 0 + y 1 * d)| ≤ C := by
      calc |2 * b * c * (y 1 * f) - b ^ 2 * (y 0 + y 1 * g) - c ^ 2 * (y 0 + y 1 * d)|
          ≤ |2 * b * c * (y 1 * f)| + |b ^ 2 * (y 0 + y 1 * g)| +
              |c ^ 2 * (y 0 + y 1 * d)| := by
            linarith [abs_sub (2 * b * c * (y 1 * f) - b ^ 2 * (y 0 + y 1 * g))
              (c ^ 2 * (y 0 + y 1 * d)), abs_sub (2 * b * c * (y 1 * f)) (b ^ 2 * (y 0 + y 1 * g))]
        _ = 2 * |b| * |c| * (|y 1| * |f|) + b ^ 2 * |y 0 + y 1 * g| +
              c ^ 2 * |y 0 + y 1 * d| := by
            simp only [abs_mul, abs_pow, sq_abs]; norm_num
        _ ≤ 2 * |b| * |c| * (1 * |f|) + b ^ 2 * (1 + |g|) + c ^ 2 * (1 + |d|) := by
            have htri1 : |y 0 + y 1 * g| ≤ 1 + |g| := by
              calc |y 0 + y 1 * g| ≤ |y 0| + |y 1| * |g| := by
                    simpa [abs_mul] using abs_add_le (y 0) (y 1 * g)
                _ ≤ 1 + 1 * |g| := by gcongr
                _ = 1 + |g| := by ring
            have htri2 : |y 0 + y 1 * d| ≤ 1 + |d| := by
              calc |y 0 + y 1 * d| ≤ |y 0| + |y 1| * |d| := by
                    simpa [abs_mul] using abs_add_le (y 0) (y 1 * d)
                _ ≤ 1 + 1 * |d| := by gcongr
                _ = 1 + |d| := by ring
            gcongr
        _ ≤ C := by dsimp only [C]; linarith
    calc |y 1| ^ 2 * |2 * b * c * (y 1 * f) - b ^ 2 * (y 0 + y 1 * g) - c ^ 2 * (y 0 + y 1 * d)|
        ≤ |y 1| ^ 2 * C := by gcongr
      _ = C * |y 1| ^ 2 := mul_comm _ _
  have hpos_step : ∃ (B₁ : Matrix (Fin 3) (Fin 3) ℝ) (d' f' g' : ℝ),
      AreEquivQuadPairs (cmDiagMatA 1) B (cmDiagMatA 1) B₁ ∧
      B₁ = Matrix.of ![![1, 0, 0], ![0, d', f'], ![0, f', g']] := by
    have hpos_a : ∃ (B₀ : Matrix (Fin 3) (Fin 3) ℝ), 0 < B₀ 0 0 ∧ B₀.IsSymm ∧
        AreEquivQuadPairs (cmDiagMatA 1) B (cmDiagMatA 1) B₀ := by
      rcases lt_or_gt_of_ne ha_ne with hn | hp
      · exact ⟨(-1 : ℝ) • B, by simp [a, hn], hB.smul _,
          areEquivQuadPairs_smul_right (cmDiagMatA 1) B (by norm_num)⟩
      · exact ⟨B, hp, hB, areEquivQuadPairs_refl (cmDiagMatA 1) B⟩
    obtain ⟨B₀, ha₀, hB₀, heq₀⟩ := hpos_a
    let a₀ := B₀ 0 0; let b₀ := B₀ 0 1; let c₀ := B₀ 0 2
    let d₀ := B₀ 1 1; let f₀ := B₀ 1 2; let g₀ := B₀ 2 2
    let M₁mat : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![1 / Real.sqrt a₀, -(b₀ / a₀), -(c₀ / a₀)], ![0, 1, 0], ![0, 0, 1]]
    let M₁ := gl_of_det_ne_zero M₁mat (by
      dsimp only [M₁mat]
      rw [det_of_rows]
      change (1 / Real.sqrt a₀) * (1 * 1 - 0 * 0) -
          (-(b₀ / a₀)) * (0 * 1 - 0 * 0) +
          (-(c₀ / a₀)) * (0 * 0 - 1 * 0) ≠ 0
      ring_nf; positivity)
    have hM₁A : M₁.1ᵀ * cmDiagMatA 1 * M₁.1 = cmDiagMatA 1 := by
      rw [cmDiagMatA_eq, gl_of_det_ne_zero_val]
      ext i j; fin_cases i <;> fin_cases j <;>
        dsimp only [M₁mat] <;>
        rw [congr3_apply] <;> simp
    let d' := d₀ - b₀ ^ 2 / a₀; let f' := f₀ - b₀ * c₀ / a₀; let g' := g₀ - c₀ ^ 2 / a₀
    have ha₀_ne : a₀ ≠ 0 := ha₀.ne'
    have hsqrt_ne : Real.sqrt a₀ ≠ 0 := Real.sqrt_ne_zero'.mpr ha₀
    have hsq_a₀ : Real.sqrt a₀ ^ 2 = a₀ := Real.sq_sqrt ha₀.le
    have hM₁B : M₁.1ᵀ * B₀ * M₁.1 = Matrix.of ![![1, 0, 0], ![0, d', f'], ![0, f', g']] := by
      have h10 : B₀ 1 0 = b₀ := (hB₀.apply 1 0).symm
      have h20 : B₀ 2 0 = c₀ := (hB₀.apply 2 0).symm
      have h21 : B₀ 2 1 = f₀ := (hB₀.apply 2 1).symm
      rw [gl_of_det_ne_zero_val]
      ext i j; fin_cases i <;> fin_cases j <;>
        dsimp only [M₁mat] <;>
        rw [congr3_apply] <;>
        norm_num [Matrix.of_apply, show B₀ 0 0 = a₀ from rfl, show B₀ 0 1 = b₀ from rfl,
          show B₀ 0 2 = c₀ from rfl, show B₀ 1 1 = d₀ from rfl, show B₀ 1 2 = f₀ from rfl,
          show B₀ 2 2 = g₀ from rfl, h10, h20, h21, d', f', g'] <;>
        (first
          | (field_simp; exact hsq_a₀.symm)
          | (field_simp; ring_nf; exact Or.inr trivial)
          | (field_simp; ring))
    exact ⟨M₁.1ᵀ * B₀ * M₁.1, d', f', g',
      areEquivQuadPairs_trans heq₀ (areEquivQuadPairs_congr_gl_eq M₁ hM₁A rfl), hM₁B⟩
  obtain ⟨B₁, d', f', g', heq₁, hB₁_eq⟩ := hpos_step
  have hex_diag : ∃ d'' g'' : ℝ,
      AreEquivQuadPairs (cmDiagMatA 1) B₁ (cmDiagMatA 1) (Matrix.diagonal ![1, d'', g'']) := by
    by_cases hf' : f' = 0
    · refine ⟨d', g', ?_⟩
      have hdiag : B₁ = Matrix.diagonal ![1, d', g'] := by
        rw [hB₁_eq, hf']; ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [← hdiag]; exact areEquivQuadPairs_refl _ _
    · let disc : ℝ := (d' - g') ^ 2 + 4 * f' ^ 2
      have hdisc_pos : 0 < disc := by positivity
      let t : ℝ := ((d' - g') + Real.sqrt disc) / (2 * f')
      have ht_quad : f' * (1 - t ^ 2) = -(d' - g') * t := by
        have hsq : Real.sqrt disc ^ 2 = disc := Real.sq_sqrt hdisc_pos.le
        dsimp only [t]; field_simp; nlinarith [hsq]
      let r : ℝ := Real.sqrt (1 + t ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
      have hr_sq : r ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
      let ν : ℝ := 1 / r; let ρ : ℝ := t / r
      have hunit : ν ^ 2 + ρ ^ 2 = 1 := by
        dsimp only [ν, ρ]; field_simp; linarith
      have horth : ν * ρ * (d' - g') + (ν ^ 2 - ρ ^ 2) * f' = 0 := by
        have hnum : (1 : ℝ) * t * (d' - g') + (1 ^ 2 - t ^ 2) * f' = 0 := by
          calc (1 : ℝ) * t * (d' - g') + (1 ^ 2 - t ^ 2) * f'
              = f' * (1 - t ^ 2) - -(d' - g') * t := by ring
            _ = 0 := sub_eq_zero.mpr ht_quad
        calc ν * ρ * (d' - g') + (ν ^ 2 - ρ ^ 2) * f'
            = ((1 : ℝ) * t * (d' - g') + (1 ^ 2 - t ^ 2) * f') / r ^ 2 := by
              dsimp only [ν, ρ]; ring
          _ = 0 := by rw [hnum, zero_div]
      let R₂mat : Matrix (Fin 3) (Fin 3) ℝ :=
        Matrix.of ![![1, 0, 0], ![0, ν, ρ], ![0, -ρ, ν]]
      let R₂ := gl_of_det_ne_zero R₂mat (by
        dsimp only [R₂mat]
        rw [det_of_rows]
        have hd : ![1, 0, 0] 0 * (![0, ν, ρ] 1 * ![0, -ρ, ν] 2 - ![0, ν, ρ] 2 * ![0, -ρ, ν] 1) -
            ![1, 0, 0] 1 * (![0, ν, ρ] 0 * ![0, -ρ, ν] 2 - ![0, ν, ρ] 2 * ![0, -ρ, ν] 0) +
            ![1, 0, 0] 2 * (![0, ν, ρ] 0 * ![0, -ρ, ν] 1 - ![0, ν, ρ] 1 * ![0, -ρ, ν] 0) = 1 := by
          norm_num
          linear_combination hunit
        rw [hd]
        exact one_ne_zero)
      have hR₂A : R₂.1ᵀ * cmDiagMatA 1 * R₂.1 = cmDiagMatA 1 := by
        rw [cmDiagMatA_eq, gl_of_det_ne_zero_val]
        ext i j; fin_cases i <;> fin_cases j <;>
          dsimp only [R₂mat] <;>
          rw [congr3_apply] <;>
          norm_num [Matrix.of_apply, Matrix.diagonal_apply] <;>
          first | linear_combination hunit | ring
      let d'' := ν ^ 2 * d' - 2 * ν * ρ * f' + ρ ^ 2 * g'
      let g'' := ρ ^ 2 * d' + 2 * ν * ρ * f' + ν ^ 2 * g'
      have hR₂B : R₂.1ᵀ * B₁ * R₂.1 = Matrix.diagonal ![1, d'', g''] := by
        rw [hB₁_eq, gl_of_det_ne_zero_val]
        ext i j; fin_cases i <;> fin_cases j <;>
          dsimp only [R₂mat] <;>
          rw [congr3_apply] <;>
          norm_num [Matrix.of_apply, Matrix.diagonal_apply, d'', g''] <;>
          first | linear_combination horth | ring
      exact ⟨d'', g'', areEquivQuadPairs_congr_gl_eq R₂ hR₂A hR₂B⟩
  obtain ⟨d'', g'', heq₂⟩ := hex_diag
  let d3 := d'' - g''
  have hsub : Matrix.diagonal ![1, d'', g''] - g'' • cmDiagMatA 1 =
      Matrix.diagonal ![1, d3, 0] := by
    rw [cmDiagMatA_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [d3]
  have heq₃ : AreEquivQuadPairs (cmDiagMatA 1) B (cmDiagMatA 1) (Matrix.diagonal ![1, d3, 0]) := by
    refine areEquivQuadPairs_trans heq₁ (areEquivQuadPairs_trans heq₂ ?_)
    rw [← hsub]; exact areEquivQuadPairs_sub_smul _ _ g''
  have hCM₃ : SatisfiesCM (cmDiagMatA 1) (Matrix.diagonal ![1, d3, 0]) :=
    (areEquivQuadPairs_satisfiesCM heq₃).mp hCM
  have hd3_ne : d3 ≠ 0 := by
    intro hd0
    refine not_satisfiesCM_of_abs_det_le_sq_zero (A := cmDiagMatA 1)
      (B := Matrix.diagonal ![1, d3, 0]) (C := 1) zero_lt_one (fun y _ hy2 ↦ ?_) hCM₃
    have hy1_le : |y 1| ≤ 1 := by
      have h1 : |y 1| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y 1
      linarith
    have hdet : (y 0 • cmDiagMatA 1 + y 1 • Matrix.diagonal ![1, d3, 0]).det =
        y 1 * y 0 ^ 2 := by
      rw [det3_formula, cmDiagMatA_eq]
      have h00 : (![(0 : ℝ), 1, 1] 0) = 0 := rfl
      have h01 : (![(0 : ℝ), 1, 1] 1) = 1 := rfl
      have h02 : (![(0 : ℝ), 1, 1] 2) = 1 := rfl
      have h10 : (![(1 : ℝ), 0, 0] 0) = 1 := rfl
      have h11 : (![(1 : ℝ), 0, 0] 1) = 0 := rfl
      have h12 : (![(1 : ℝ), 0, 0] 2) = 0 := rfl
      have hi01 : ((0 : Fin 3) = 1) ↔ False := by decide
      have hi02 : ((0 : Fin 3) = 2) ↔ False := by decide
      have hi10 : ((1 : Fin 3) = 0) ↔ False := by decide
      have hi12 : ((1 : Fin 3) = 2) ↔ False := by decide
      have hi20 : ((2 : Fin 3) = 0) ↔ False := by decide
      have hi21 : ((2 : Fin 3) = 1) ↔ False := by decide
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hd0,
        Matrix.diagonal_apply, Fin.isValue, ite_true, ite_false,
        h00, h01, h02, h10, h11, h12, hi01, hi02, hi10, hi12, hi20, hi21]
      ring
    rw [hdet, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_right hy1_le (sq_nonneg _)
  have hd3_abs : 0 < |d3| := abs_pos.mpr hd3_ne
  let S₂mat : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![Real.sqrt |d3|, 1, 1]
  let S₂ := gl_of_det_ne_zero S₂mat (by rw [det3_formula]; simp [S₂mat, hd3_abs.ne'])
  have hS₂A : S₂.1ᵀ * cmDiagMatA 1 * S₂.1 = cmDiagMatA 1 := by
    rw [cmDiagMatA_eq, gl_of_det_ne_zero_val]
    dsimp only [S₂mat]
    rw [congr_diagonal3]; congr 1; ext i; fin_cases i <;> simp
  have hS₂B : (1 / |d3|) • (S₂.1ᵀ * Matrix.diagonal ![1, d3, 0] * S₂.1) =
      cmDiagMatB (d3 / |d3|) := by
    rw [cmDiagMatB_eq, gl_of_det_ne_zero_val]
    dsimp only [S₂mat]
    rw [congr_diagonal3]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.smul_apply, Matrix.diagonal_apply, Real.sq_sqrt hd3_abs.le, div_eq_inv_mul]
    exact inv_mul_cancel₀ hd3_abs.ne'
  refine ⟨d3 / |d3|, ?_, ?_⟩
  · rcases lt_or_gt_of_ne hd3_ne with hn | hp
    · simp [abs_of_neg hn, div_neg, div_self hn.ne]
    · simp [abs_of_pos hp, div_self hp.ne']
  · exact areEquivQuadPairs_trans heq₃
      (areEquivQuadPairs_trans (areEquivQuadPairs_congr_gl_eq S₂ hS₂A rfl)
        (scale_right_equiv_eq (by positivity) hS₂B))

/-- **Theorem `\ref{classification}`**: if `(A, B)` is a symmetric irreducible pair of `3 × 3`
real matrices satisfying `(CM)`, then `(Q_A, Q_B)` is equivalent to either
`(ξ₂² ± ξ₃², ξ₁² ± ξ₂²)` (`(cmDiagMatA s₁, cmDiagMatB s₂)` with `s₁, s₂ ∈ {-1, 1}`) or
`(ξ₂ ξ₃, ξ₁² + ξ₂² - ξ₃²)` (`(cmCrossMatA, cmCrossMatB)`). -/
theorem classification {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm)
    (hirr : IsIrreducibleQuadPair A B) (hCM : SatisfiesCM A B) :
    (∃ s₁ ∈ ({-1, 1} : Set ℝ), ∃ s₂ ∈ ({-1, 1} : Set ℝ),
      AreEquivQuadPairs A B (cmDiagMatA s₁) (cmDiagMatB s₂)) ∨
    AreEquivQuadPairs A B cmCrossMatA cmCrossMatB := by
  obtain ⟨A₁, B₁, heq₁, hA₁_rank⟩ := exists_equiv_rank_two_of_irreducible_cm hirr hCM
  have hA₁_symm : A₁.IsSymm := (areEquivQuadPairs_isSymm heq₁ hA hB).1
  obtain ⟨s₁, B₂, hs₁, heq₂⟩ := exists_equiv_cmDiagMatA_of_rank_two (B := B₁) hA₁_symm hA₁_rank
  have heq₁₂ : AreEquivQuadPairs A B (cmDiagMatA s₁) B₂ := areEquivQuadPairs_trans heq₁ heq₂
  have hB₂_symm : B₂.IsSymm := (areEquivQuadPairs_isSymm heq₁₂ hA hB).2
  have hCM₂ : SatisfiesCM (cmDiagMatA s₁) B₂ := (areEquivQuadPairs_satisfiesCM heq₁₂).mp hCM
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs₁
  rcases hs₁ with rfl | rfl
  · rcases classification_case_one hB₂_symm hCM₂ with ⟨s₂, hs₂, heq₃⟩ | heq₃
    · exact Or.inl ⟨-1, by simp, s₂, hs₂, areEquivQuadPairs_trans heq₁₂ heq₃⟩
    · exact Or.inr (areEquivQuadPairs_trans heq₁₂ heq₃)
  · obtain ⟨s₂, hs₂, heq₃⟩ := classification_case_two hB₂_symm hCM₂
    exact Or.inl ⟨1, by simp, s₂, hs₂, areEquivQuadPairs_trans heq₁₂ heq₃⟩

end DiagonalizationAndNormalForms

end
end Papers.arxiv_2607_16113
