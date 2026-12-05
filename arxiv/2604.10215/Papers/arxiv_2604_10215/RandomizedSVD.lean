module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Townsend, Christopher Wang, "Oblivious
   Subspace Injection Is Not Enough for Relative Error", arXiv:2604.10215 (v2),
   https://arxiv.org/abs/2604.10215. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_10215.Defs
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Randomized SVD with Oblivious Subspace Injections

This module formalizes Section 4 of Townsend and Wang (`arXiv:2604.10215v2`), studying the
Frobenius-norm accuracy of the rangefinder randomized SVD approximation
$\widetilde{A} = (A \Omega)(A \Omega)^{+} A$ under oblivious subspace injection (OSI) assumptions,
proved under standard Lean axioms:

1. **Rangefinder Randomized SVD (`rsvdApprox`) and Augmented Singular Subspaces
   (`augmentedSingularSubspace`)**: the orthogonal projection approximation
   $(A \Omega)(A \Omega)^{+} A$ onto $\mathrm{range}(A \Omega)$, and the
   $(r + 1)$-dimensional subspaces $W_j = \mathrm{span}(V_1, v_j)$ spanned by the top $r$
   right singular vectors together with a single trailing right singular vector $v_j$
   ($r \le j < \mathrm{rank}(A)$).
2. **Counterexample to Relative Accuracy under OSI (`exists_rsvd_counterexample`)**: Theorem 4.1,
   constructing for every $\tau \in (0, 1)$ a $2 \times 2$ matrix $A = \mathrm{diag}(1, \tau)$
   with target rank $r = 1$ and a $(1, 1, 1/2)$-OSI $\Omega \in \mathbb{R}^{2 \times 1}$ such
   that $\|A - \widetilde{A}\|_F = \sqrt{2 / (1 + \tau^2)} \min_{\mathrm{rank}(B) \le 1}
   \|A - B\|_F$ almost surely.
3. **Relative Error from Augmented Subspace Injectivity
   (`rsvd_relative_error_of_augmented_injectivity`)**: Proposition 4.2, showing that simultaneous
   one-sided lower injectivity with probability at least $1 - \delta$ on all augmented subspaces
   $W_j$ ($r \le j < q$) together with isotropy $\mathbb{E}[\Omega \Omega^{\top}] = I_d$ recovers
   the near-relative Frobenius error bound
   $\|A - \widetilde{A}\|_F^2 \le (1 + (1 - \alpha + \alpha \delta) / (4 \alpha \eta))
   \|A - A_r\|_F^2$ with probability at least $1 - \delta - \eta$.
4. **Relative Error under $(r + 1)$-Dimensional OSI (`rsvd_relative_error_of_isOSI`)**:
   Corollary 4.3, specializing Proposition 4.2 to an $(r + 1, \alpha, \rho)$-OSI when
   $(q - r)\rho < 1$.

## Main declarations

- `rsvdApprox`, `rsvdApprox_def`: randomized SVD rangefinder approximation
  `(A * Ω) * (A * Ω).pinv * A`.
- `augmentedSingularSubspace`, `augmentedSingularSubspace_def`,
  `finrank_augmentedSingularSubspace`: the $(r + 1)$-dimensional augmented right singular subspaces.
- `exists_rsvd_counterexample`: Theorem 4.1 (`\label{thm:rsvd-counterexample}`).
- `rsvd_relative_error_of_augmented_injectivity`: Proposition 4.2
  (`\label{prop:rsvd-r-plus-one}`).
- `rsvd_relative_error_of_isOSI`: Corollary 4.3 (`\label{cor:rsvd-r-plus-one}`).

## Source correspondence

- `OSI.tex` (`arXiv:2604.10215v2`), Section 4 (`\label{sec:rsvd}`):
  - Section 4, equation for $\widetilde{A}$: `rsvdApprox`, `rsvdApprox_def`.
  - Section 4.1, `\label{thm:rsvd-counterexample}`: `exists_rsvd_counterexample`.
  - Section 4.2, definition of $W_j$: `augmentedSingularSubspace`,
    `augmentedSingularSubspace_def`, `finrank_augmentedSingularSubspace`.
  - Section 4.2, `\label{prop:rsvd-r-plus-one}`: `rsvd_relative_error_of_augmented_injectivity`.
  - Section 4.2, `\label{cor:rsvd-r-plus-one}`: `rsvd_relative_error_of_isOSI`.
-/

public section

namespace Papers.arxiv_2604_10215

open MeasureTheory
open scoped Matrix InnerProductSpace ENNReal

/-! ### 1. Rangefinder Randomized SVD and Augmented Singular Subspaces -/

section Defs

/-- Randomized SVD rangefinder approximation `(A * Ω) * (A * Ω).pinv * A`. -/
@[expose] noncomputable def rsvdApprox {n d k : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (Ω : Matrix (Fin d) (Fin k) ℝ) : Matrix (Fin n) (Fin d) ℝ :=
  (A * Ω) * (A * Ω).pinv * A

/-- Definitional formula for `rsvdApprox`. -/
theorem rsvdApprox_def {n d k : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (Ω : Matrix (Fin d) (Fin k) ℝ) :
    rsvdApprox A Ω = (A * Ω) * (A * Ω).pinv * A := rfl

/-- The `(r + 1)`-dimensional subspace spanned by the leading `r` right singular vectors of `A`
together with the `j`-th right singular vector (`r ≤ j < d`). -/
@[expose] noncomputable def augmentedSingularSubspace {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (r j : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  A.toEuclideanLin.rightSingularBasis.spanIndices
    {i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) | (i : ℕ) < r ∨ (i : ℕ) = j}

/-- Definitional formula for `augmentedSingularSubspace`. -/
theorem augmentedSingularSubspace_def {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (r j : ℕ) :
    augmentedSingularSubspace A r j =
      A.toEuclideanLin.rightSingularBasis.spanIndices
        {i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) | (i : ℕ) < r ∨ (i : ℕ) = j} :=
  rfl

/-- When `r ≤ j < d`, `augmentedSingularSubspace A r j` has dimension `r + 1`. -/
theorem finrank_augmentedSingularSubspace {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    {r j : ℕ} (hrj : r ≤ j) (hjd : j < d) :
    Module.finrank ℝ (augmentedSingularSubspace A r j) = r + 1 := by
  let m := Module.finrank ℝ (EuclideanSpace ℝ (Fin d))
  have hm : m = d := finrank_euclideanSpace_fin
  let S : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ (i : ℕ) < r ∨ (i : ℕ) = j
  have hset : {i : Fin m | (i : ℕ) < r ∨ (i : ℕ) = j} = (S : Set (Fin m)) := by
    ext i; simp [S]
  rw [augmentedSingularSubspace_def]
  change Module.finrank ℝ
    (A.toEuclideanLin.rightSingularBasis.spanIndices {i : Fin m | (i : ℕ) < r ∨ (i : ℕ) = j}) =
    r + 1
  rw [hset, A.toEuclideanLin.rightSingularBasis.finrank_spanIndices]
  let S₁ : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ (i : ℕ) < r
  let j₀ : Fin m := ⟨j, hm.symm ▸ hjd⟩
  have hSunion : S = insert j₀ S₁ := by
    ext i
    simp only [S, S₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff, j₀]
    tauto
  have hj₀ : j₀ ∉ S₁ := by simp [S₁, j₀, not_lt.mpr hrj]
  have hcard₁ : S₁.card = r := by
    dsimp [S₁]; rw [Fin.card_filter_val_lt]; exact min_eq_right (le_trans hrj (hm ▸ hjd.le))
  rw [hSunion, Finset.card_insert_of_notMem hj₀, hcard₁, add_comm]

end Defs

/-! ### 2. Counterexample to Relative Accuracy for Randomized SVD with OSI (Theorem 4.1) -/

section Counterexample

open scoped Matrix.Norms.Frobenius

private noncomputable def rsvdCounterexamplePMF : PMF Bool :=
  PMF.ofFintype (fun _ : Bool ↦ (1 / 2 : ℝ≥0∞)) (by rw [Fintype.sum_bool, ENNReal.add_halves])

private def rsvdCounterexampleMat (τ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1, τ]

private def rsvdCounterexampleSketch : Bool → Matrix (Fin 2) (Fin 1) ℝ
  | true => Matrix.of ![![(1 : ℝ)], ![1]]
  | false => Matrix.of ![![(1 : ℝ)], ![-1]]

private lemma frobenius_norm_sq_fin2 (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖M‖ ^ 2 = (M 0 0) ^ 2 + (M 0 1) ^ 2 + (M 1 0) ^ 2 + (M 1 1) ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  ring

private lemma frobenius_norm_sq_sub_diag_ge_of_rank_le_one {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.rank ≤ 1) :
    τ ^ 2 ≤ ‖rsvdCounterexampleMat τ - B‖ ^ 2 := by
  have hnotunit : ¬ IsUnit B := by
    intro hu; have hr := B.rank_of_isUnit hu; simp only [Fintype.card_fin] at hr; omega
  have hdet0 : B.det = 0 := by
    by_contra hd; exact hnotunit ((Matrix.isUnit_iff_isUnit_det B).mpr (Ne.isUnit hd))
  rw [Matrix.det_fin_two] at hdet0
  have hdet : B 0 0 * B 1 1 = B 0 1 * B 1 0 := sub_eq_zero.mp hdet0
  rw [frobenius_norm_sq_fin2]
  simp only [Matrix.sub_apply, rsvdCounterexampleMat, Matrix.diagonal_apply, zero_ne_one,
    one_ne_zero, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, zero_sub, neg_sq]
  set a := B 0 0; set b := B 0 1; set c := B 1 0; set d := B 1 1
  by_cases ha : a = 0
  · rw [ha, zero_mul] at hdet
    rcases mul_eq_zero.mp hdet.symm with hb | hc
    · rw [ha, hb]; nlinarith [sq_nonneg c, sq_nonneg (d - τ)]
    · rw [ha, hc]; nlinarith [sq_nonneg b, sq_nonneg (d - τ)]
  · have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
    have hac2 : 0 < a ^ 2 + c ^ 2 := by positivity
    have hpoly :
        (a ^ 2 + c ^ 2) * (a ^ 2 * ((1 - a) ^ 2 + b ^ 2 + c ^ 2 + (τ - d) ^ 2 - τ ^ 2)) =
          (b * (a ^ 2 + c ^ 2) - a * τ * c) ^ 2 +
            a ^ 2 * c ^ 2 * (1 - τ ^ 2) + a ^ 2 * (a * (1 - a) - c ^ 2) ^ 2 := by
      calc (a ^ 2 + c ^ 2) * (a ^ 2 * ((1 - a) ^ 2 + b ^ 2 + c ^ 2 + (τ - d) ^ 2 - τ ^ 2))
          = (a ^ 2 + c ^ 2) *
              (a ^ 2 * (1 - a) ^ 2 + a ^ 2 * b ^ 2 + a ^ 2 * c ^ 2 +
                (a * τ - a * d) ^ 2 - a ^ 2 * τ ^ 2) := by ring
        _ = (a ^ 2 + c ^ 2) *
              (a ^ 2 * (1 - a) ^ 2 + a ^ 2 * b ^ 2 + a ^ 2 * c ^ 2 +
                (a * τ - b * c) ^ 2 - a ^ 2 * τ ^ 2) := by rw [hdet]
        _ = (b * (a ^ 2 + c ^ 2) - a * τ * c) ^ 2 +
              a ^ 2 * c ^ 2 * (1 - τ ^ 2) + a ^ 2 * (a * (1 - a) - c ^ 2) ^ 2 := by ring
    have h1m : 0 ≤ 1 - τ ^ 2 := by nlinarith
    have hrhs : 0 ≤ (b * (a ^ 2 + c ^ 2) - a * τ * c) ^ 2 +
        a ^ 2 * c ^ 2 * (1 - τ ^ 2) + a ^ 2 * (a * (1 - a) - c ^ 2) ^ 2 := by positivity
    have hdiff : 0 ≤ (1 - a) ^ 2 + b ^ 2 + c ^ 2 + (τ - d) ^ 2 - τ ^ 2 :=
      nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right (hpoly ▸ hrhs) hac2) ha2
    linarith

private lemma rsvdCounterexample_best_rank_one {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    ‖rsvdCounterexampleMat τ - (rsvdCounterexampleMat τ).truncatedSVD 1‖ = τ ∧
      ∀ B : Matrix (Fin 2) (Fin 2) ℝ, B.rank ≤ 1 → τ ≤ ‖rsvdCounterexampleMat τ - B‖ := by
  let A := rsvdCounterexampleMat τ
  have hlow (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.rank ≤ 1) : τ ≤ ‖A - B‖ :=
    (sq_le_sq₀ hτ0.le (norm_nonneg _)).mp
      (frobenius_norm_sq_sub_diag_ge_of_rank_le_one hτ0 hτ1 hB)
  let B₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  have hB₀_rank : B₀.rank ≤ 1 := by
    have hfac : B₀ = Matrix.of ![![(1 : ℝ)], ![0]] * Matrix.of ![![(1 : ℝ), 0]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [B₀]
    rw [hfac]
    exact (Matrix.rank_mul_le_left _ _).trans
      (by simpa using Matrix.rank_le_card_width (Matrix.of ![![(1 : ℝ)], ![0]]))
  have hB₀_err : ‖A - B₀‖ ^ 2 = τ ^ 2 := by
    rw [frobenius_norm_sq_fin2]; simp [A, B₀, rsvdCounterexampleMat]
  have hsvd_le : ‖A - A.truncatedSVD 1‖ ≤ τ := by
    refine (sq_le_sq₀ (norm_nonneg _) hτ0.le).mp ?_
    rw [Matrix.frobenius_norm_sub_truncatedSVD_sq A 1, ← hB₀_err]
    exact Matrix.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le A hB₀_rank
  exact ⟨le_antisymm hsvd_le (hlow _ (Matrix.rank_truncatedSVD_le A 1)), hlow⟩

private lemma rsvdCounterexample_isOSI :
    IsOSI rsvdCounterexamplePMF.toMeasure rsvdCounterexampleSketch 1 1 (1 / 2) := by
  let P := rsvdCounterexamplePMF.toMeasure
  have hP : IsProbabilityMeasure P := PMF.toMeasure.isProbabilityMeasure _
  rw [isOSI_iff]
  refine ⟨hP, le_rfl, by omega, le_rfl, zero_lt_one, le_rfl, by norm_num, by norm_num,
    measurable_of_countable _, fun i j ↦ ⟨Integrable.of_finite, ?_⟩, fun V hV ↦ ?_⟩
  · rw [PMF.integral_eq_sum]
    simp only [Fintype.sum_bool, rsvdCounterexamplePMF, PMF.ofFintype_apply,
      ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]
    fin_cases i <;> fin_cases j <;>
      simp [rsvdCounterexampleSketch, Matrix.mul_apply] <;> ring
  · have hne : V ≠ ⊥ := by
      intro hbot; rw [hbot, finrank_bot] at hV; omega
    obtain ⟨v₀, hv₀V, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hspan_le : Submodule.span ℝ {v₀} ≤ V :=
      (Submodule.span_singleton_le_iff_mem v₀ V).mpr hv₀V
    have hspan_eq : Submodule.span ℝ {v₀} = V :=
      Submodule.eq_of_le_of_finrank_eq hspan_le ((finrank_span_singleton hv₀_ne).trans hV.symm)
    let x := v₀ 0; let y := v₀ 1
    have hv₀_sq : ‖v₀‖ ^ 2 = x ^ 2 + y ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [x, y, Real.norm_eq_abs, sq_abs]
    have htrue_sq :
        ‖(rsvdCounterexampleSketch true).transpose.toEuclideanLin v₀‖ ^ 2 = (x + y) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp [rsvdCounterexampleSketch, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, x, y, Real.norm_eq_abs, sq_abs]
    have hfalse_sq :
        ‖(rsvdCounterexampleSketch false).transpose.toEuclideanLin v₀‖ ^ 2 = (x - y) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp [rsvdCounterexampleSketch, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, x, y, Real.norm_eq_abs, sq_abs]
      ring
    have hex : ∃ b : Bool,
        ‖v₀‖ ^ 2 ≤ ‖(rsvdCounterexampleSketch b).transpose.toEuclideanLin v₀‖ ^ 2 := by
      rw [hv₀_sq]
      by_cases h : x ^ 2 + y ^ 2 ≤ (x + y) ^ 2
      · exact ⟨true, htrue_sq ▸ h⟩
      · refine ⟨false, ?_⟩; rw [hfalse_sq]; nlinarith [sq_nonneg x, sq_nonneg y]
    obtain ⟨b, hb⟩ := hex
    have hsub : ({b} : Set Bool) ⊆ {ω : Bool |
        ∀ v ∈ V, 1 * ‖v‖ ^ 2 ≤ ‖(rsvdCounterexampleSketch ω).transpose.toEuclideanLin v‖ ^ 2} := by
      refine Set.singleton_subset_iff.mpr fun v hv ↦ ?_
      rw [← hspan_eq, Submodule.mem_span_singleton] at hv
      rcases hv with ⟨c, rfl⟩
      rw [one_mul, map_smul, norm_smul, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
      exact mul_le_mul_of_nonneg_left hb (sq_nonneg c)
    have hb_meas : P.real {b} = 1 / 2 := by
      simp [P, Measure.real, rsvdCounterexamplePMF, PMF.ofFintype_apply]
    calc (1 : ℝ) - 1 / 2 = P.real {b} := by linarith
      _ ≤ P.real _ := measureReal_mono hsub

private lemma rsvdCounterexample_approx_error {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (ω : Bool) :
    ‖rsvdCounterexampleMat τ -
        rsvdApprox (rsvdCounterexampleMat τ) (rsvdCounterexampleSketch ω)‖ =
      Real.sqrt (2 / (1 + τ ^ 2)) *
        ‖rsvdCounterexampleMat τ - (rsvdCounterexampleMat τ).truncatedSVD 1‖ := by
  let A := rsvdCounterexampleMat τ; let Ω := rsvdCounterexampleSketch ω
  let Y : Matrix (Fin 2) (Fin 1) ℝ := A * Ω
  have hY_inj : Function.Injective Y.mulVec := by
    intro u v huv
    have h0 := congrFun huv 0
    ext i; fin_cases i
    cases ω <;> simpa [Y, A, Ω, rsvdCounterexampleMat, rsvdCounterexampleSketch,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
  have hY_pinv : Y.pinv = (Y.transpose * Y)⁻¹ * Y.transpose := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.pinv_eq_of_mulVec_injective hY_inj
  have hpos : 0 < 1 + τ ^ 2 := by positivity
  have hgram : Y.transpose * Y = Matrix.of ![![1 + τ ^ 2]] := by
    ext i j; fin_cases i; fin_cases j
    cases ω <;> simp [Y, A, Ω, rsvdCounterexampleMat, rsvdCounterexampleSketch,
      Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hgram_inv : (Y.transpose * Y)⁻¹ = Matrix.of ![![(1 + τ ^ 2)⁻¹]] := by
    rw [hgram]; refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply, mul_inv_cancel₀ hpos.ne']
  have herr_sq : ‖A - rsvdApprox A Ω‖ ^ 2 = (2 * τ ^ 2) / (1 + τ ^ 2) := by
    rw [rsvdApprox_def]; change ‖A - Y * Y.pinv * A‖ ^ 2 = (2 * τ ^ 2) / (1 + τ ^ 2)
    rw [hY_pinv, hgram_inv, frobenius_norm_sq_fin2]
    cases ω <;>
      simp only [Y, A, Ω, rsvdCounterexampleMat, rsvdCounterexampleSketch, Matrix.sub_apply,
        Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
        Fin.sum_univ_two, Fin.sum_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_ne_one, one_ne_zero, ↓reduceIte] <;>
      field_simp [hpos.ne'] <;> ring
  rw [(rsvdCounterexample_best_rank_one hτ0 hτ1).1]
  calc ‖A - rsvdApprox A Ω‖
      = Real.sqrt (‖A - rsvdApprox A Ω‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt ((2 / (1 + τ ^ 2)) * τ ^ 2) := by rw [herr_sq]; congr 1; ring
    _ = Real.sqrt (2 / (1 + τ ^ 2)) * Real.sqrt (τ ^ 2) := Real.sqrt_mul (by positivity) (τ ^ 2)
    _ = Real.sqrt (2 / (1 + τ ^ 2)) * τ := by rw [Real.sqrt_sq hτ0.le]

/-- **Theorem 4.1 (`thm:rsvd-counterexample`).** For every `τ ∈ (0, 1)`, there exist a probability
space `(X, P)`, a matrix `A : Matrix (Fin 2) (Fin 2) ℝ` with target rank `r = 1`, and a
`(1, 1, 1 / 2)`-OSI `Ω : X → Matrix (Fin 2) (Fin 1) ℝ` such that
`‖A - rsvdApprox A (Ω ω)‖ = Real.sqrt (2 / (1 + τ ^ 2)) * ‖A - A.truncatedSVD 1‖`
for every `ω : X` (and hence with `P`-probability `1`), where
`‖A - A.truncatedSVD 1‖ = τ = min_{rank(B) ≤ 1} ‖A - B‖`. -/
theorem exists_rsvd_counterexample {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    ∃ (X : Type) (_ : MeasurableSpace X) (P : Measure X)
      (A : Matrix (Fin 2) (Fin 2) ℝ) (Ω : X → Matrix (Fin 2) (Fin 1) ℝ),
      IsOSI P Ω 1 1 (1 / 2) ∧
        ‖A - A.truncatedSVD 1‖ = τ ∧
        (∀ B : Matrix (Fin 2) (Fin 2) ℝ, B.rank ≤ 1 → τ ≤ ‖A - B‖) ∧
        (∀ ω : X,
          ‖A - rsvdApprox A (Ω ω)‖ = Real.sqrt (2 / (1 + τ ^ 2)) * ‖A - A.truncatedSVD 1‖) ∧
        P.real {ω : X |
          ‖A - rsvdApprox A (Ω ω)‖ = Real.sqrt (2 / (1 + τ ^ 2)) * ‖A - A.truncatedSVD 1‖} = 1 := by
  refine ⟨Bool, inferInstance, rsvdCounterexamplePMF.toMeasure, rsvdCounterexampleMat τ,
    rsvdCounterexampleSketch, rsvdCounterexample_isOSI,
    (rsvdCounterexample_best_rank_one hτ0 hτ1).1,
    (rsvdCounterexample_best_rank_one hτ0 hτ1).2,
    fun ω ↦ rsvdCounterexample_approx_error hτ0 hτ1 ω, ?_⟩
  have huniv : {ω : Bool |
      ‖rsvdCounterexampleMat τ - rsvdApprox (rsvdCounterexampleMat τ)
        (rsvdCounterexampleSketch ω)‖ =
        Real.sqrt (2 / (1 + τ ^ 2)) *
          ‖rsvdCounterexampleMat τ - (rsvdCounterexampleMat τ).truncatedSVD 1‖} = Set.univ := by
    ext ω; simp [rsvdCounterexample_approx_error hτ0 hτ1 ω]
  have : IsProbabilityMeasure rsvdCounterexamplePMF.toMeasure :=
    PMF.toMeasure.isProbabilityMeasure _
  rw [huniv, probReal_univ]

end Counterexample

/-! ### 3. Relative Error from Augmented Subspace Injectivity (Proposition 4.2 & Corollary 4.3) -/

section PositiveBounds

open scoped Matrix.Norms.Frobenius

private lemma sum_sq_dot_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : ι → κ → ℝ) (z : κ → ℝ) :
    ∑ i : ι, (∑ a : κ, M i a * z a) ^ 2 =
      ∑ a : κ, ∑ b : κ, z a * ((∑ i : ι, M i a * M i b) * z b) := by
  calc ∑ i : ι, (∑ a : κ, M i a * z a) ^ 2
      = ∑ i : ι, ∑ a : κ, ∑ b : κ, z a * (M i a * M i b * z b) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
    _ = ∑ a : κ, ∑ b : κ, ∑ i : ι, z a * (M i a * M i b * z b) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    _ = ∑ a : κ, ∑ b : κ, z a * ((∑ i : ι, M i a * M i b) * z b) :=
          Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
            rw [← Finset.mul_sum, ← Finset.sum_mul]

private lemma sum_sum_mul_swap {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ι → κ → ℝ) (g : κ → ℝ) :
    (∑ i : ι, ∑ j : κ, f i j * g j) = ∑ j : κ, (∑ i : ι, f i j) * g j := by
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm

private lemma sum_mul_sum_swap {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ι → ℝ) (g : ι → κ → ℝ) :
    (∑ i : ι, f i * ∑ j : κ, g i j) = ∑ j : κ, ∑ i : ι, f i * g i j := by
  calc (∑ i : ι, f i * ∑ j : κ, g i j)
      = ∑ i : ι, ∑ j : κ, f i * g i j := Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    _ = ∑ j : κ, ∑ i : ι, f i * g i j := Finset.sum_comm

private lemma integrable_finset_sum {X ι : Type*} [MeasurableSpace X] {P : Measure X}
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
        ext ω; rw [Finset.sum_insert ha]
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum {X ι : Type*} [MeasurableSpace X] {P : Measure X}
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Integrable (f i) P) :
    (∫ ω, ∑ i ∈ s, f i ω ∂P) = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
        ext ω; rw [Finset.sum_insert ha]
      have hfa := hf a (Finset.mem_insert_self a s)
      have hfs := integrable_finset_sum s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      rw [heq]
      exact (integral_add hfa hfs).trans
        (by rw [Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)])

private lemma frobenius_norm_sq_eq_trace_transpose_mul {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) :
    ‖M‖ ^ 2 = Matrix.trace (M.transpose * M) := by
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Real.norm_eq_abs, sq_abs, sq]
  rw [Finset.sum_comm]

private lemma frobenius_norm_sq_add_of_transpose_mul_eq_zero {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) ℝ) (hAB : A.transpose * B = 0) :
    ‖A + B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_trace_transpose_mul, frobenius_norm_sq_eq_trace_transpose_mul,
    frobenius_norm_sq_eq_trace_transpose_mul]
  have hBA : B.transpose * A = 0 := by
    simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using congrArg Matrix.transpose hAB
  have hexp : (A + B).transpose * (A + B) = A.transpose * A + B.transpose * B := by
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hAB, hBA,
      add_zero, zero_add]
  rw [hexp, Matrix.trace_add]

private lemma inner_rightSingularBasis {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))) :
    ⟪A.toEuclideanLin.rightSingularBasis i, A.toEuclideanLin.rightSingularBasis j⟫_ℝ =
      if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, real_inner_self_eq_norm_sq,
      A.toEuclideanLin.rightSingularBasis.orthonormal.1 i, one_pow]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij,
      A.toEuclideanLin.rightSingularBasis.orthonormal.2 hij]

private noncomputable def topRightSingularMat {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (r : ℕ) (hrd : r ≤ d) : Matrix (Fin d) (Fin r) ℝ :=
  Matrix.of fun row (col : Fin r) ↦
    (A.toEuclideanLin.rightSingularBasis
      ⟨(col : ℕ), by rw [finrank_euclideanSpace_fin]; exact lt_of_lt_of_le col.isLt hrd⟩).ofLp row

private noncomputable def tailRightSingularMat {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (r q : ℕ) (hqd : q ≤ d) : Matrix (Fin d) (Fin (q - r)) ℝ :=
  Matrix.of fun row (col : Fin (q - r)) ↦
    (A.toEuclideanLin.rightSingularBasis
      ⟨r + (col : ℕ), by rw [finrank_euclideanSpace_fin]; omega⟩).ofLp row

private lemma mul_topRightSingularMat_apply {n d r : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (hrd : r ≤ d) (row : Fin n) (a : Fin r) :
    (A * topRightSingularMat A r hrd) row a =
      (A.toEuclideanLin (A.toEuclideanLin.rightSingularBasis
        ⟨(a : ℕ), by rw [finrank_euclideanSpace_fin]; exact lt_of_lt_of_le a.isLt hrd⟩)).ofLp
        row := by
  simp [topRightSingularMat, Matrix.mul_apply, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma mul_tailRightSingularMat_apply {n d r q : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (hqd : q ≤ d) (row : Fin n) (m : Fin (q - r)) :
    (A * tailRightSingularMat A r q hqd) row m =
      (A.toEuclideanLin (A.toEuclideanLin.rightSingularBasis
        ⟨r + (m : ℕ), by rw [finrank_euclideanSpace_fin]; omega⟩)).ofLp row := by
  simp [tailRightSingularMat, Matrix.mul_apply, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma topRightSingularMat_transpose_mul_self {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (r : ℕ) (hrd : r ≤ d) :
    (topRightSingularMat A r hrd).transpose * topRightSingularMat A r hrd = 1 := by
  ext a b
  have horth := inner_rightSingularBasis A
    ⟨(a : ℕ), by rw [finrank_euclideanSpace_fin]; exact lt_of_lt_of_le a.isLt hrd⟩
    ⟨(b : ℕ), by rw [finrank_euclideanSpace_fin]; exact lt_of_lt_of_le b.isLt hrd⟩
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.mk.injEq] at horth
  simpa [topRightSingularMat, Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff, mul_comm] using horth

private lemma tailRightSingularMat_transpose_mul_self {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (r q : ℕ) (hqd : q ≤ d) :
    (tailRightSingularMat A r q hqd).transpose * tailRightSingularMat A r q hqd = 1 := by
  ext a b
  have horth := inner_rightSingularBasis A
    ⟨r + (a : ℕ), by rw [finrank_euclideanSpace_fin]; omega⟩
    ⟨r + (b : ℕ), by rw [finrank_euclideanSpace_fin]; omega⟩
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.mk.injEq,
    Nat.add_left_cancel_iff] at horth
  simpa [tailRightSingularMat, Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff, mul_comm] using
    horth

private lemma tailRightSingularMat_transpose_mul_top {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (r q : ℕ) (hrd : r ≤ d) (hqd : q ≤ d) :
    (tailRightSingularMat A r q hqd).transpose * topRightSingularMat A r hrd = 0 := by
  ext a b
  have horth := inner_rightSingularBasis A
    ⟨r + (a : ℕ), by rw [finrank_euclideanSpace_fin]; omega⟩
    ⟨(b : ℕ), by rw [finrank_euclideanSpace_fin]; exact lt_of_lt_of_le b.isLt hrd⟩
  have hne : r + (a : ℕ) ≠ (b : ℕ) := by omega
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.mk.injEq, hne,
    ↓reduceIte] at horth
  simpa [tailRightSingularMat, topRightSingularMat, Matrix.mul_apply, mul_comm] using horth

private lemma matrix_eq_top_add_tail_svd {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    {r q : ℕ} (hrank : A.rank = q) (hrq : r ≤ q) (hqd : q ≤ d) :
    A = (A * topRightSingularMat A r (hrq.trans hqd)) *
          (topRightSingularMat A r (hrq.trans hqd)).transpose +
        (A * tailRightSingularMat A r q hqd) *
          (tailRightSingularMat A r q hqd).transpose := by
  let v := A.toEuclideanLin.rightSingularBasis
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  ext row col
  let e : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single col 1)
  have hAe : (A.toEuclideanLin e).ofLp row = A row col := by
    simp [e, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hinner_e (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))) :
      ⟪v i, e⟫_ℝ = (v i).ofLp col := by
    simp [e, PiLp.inner_apply]
  have hrepr := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ (A.toEuclideanLin z).ofLp row)
    (v.sum_repr e).symm
  simp_rw [OrthonormalBasis.repr_apply_apply, hinner_e] at hrepr
  rw [hAe, map_sum, WithLp.ofLp_sum, Finset.sum_apply] at hrepr
  have hsplit :
      (∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))),
        (A.toEuclideanLin ((v i).ofLp col • v i)).ofLp row) =
      (∑ i ∈ Finset.univ.filter
        (fun i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) ↦ (i : ℕ) < r),
        (A.toEuclideanLin ((v i).ofLp col • v i)).ofLp row) +
      (∑ i ∈ Finset.univ.filter
        (fun i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) ↦ r ≤ (i : ℕ) ∧ (i : ℕ) < q),
        (A.toEuclideanLin ((v i).ofLp col • v i)).ofLp row) := by
    have hzero :
        ∀ i ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))))),
          i ∉ (Finset.univ.filter
              (fun i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) ↦ (i : ℕ) < r) ∪
            Finset.univ.filter
              (fun i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) ↦
                r ≤ (i : ℕ) ∧ (i : ℕ) < q)) →
          (A.toEuclideanLin ((v i).ofLp col • v i)).ofLp row = 0 := by
      intro i _ hi
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hi
      have hLi : A.toEuclideanLin (v i) = 0 := by
        rw [A.toEuclideanLin.apply_rightSingularBasis_eq_zero_iff,
          A.toEuclideanLin.singularValues_eq_zero_iff_le_finrank_range,
          ← Matrix.rank_eq_finrank_range_toEuclideanLin, hrank]
        omega
      simp [map_smul, hLi]
    rw [← Finset.sum_subset (Finset.subset_univ _) hzero, Finset.sum_union]
    rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
  rw [hrepr, hsplit]
  have htop_sum :
      (∑ i ∈ Finset.univ.filter
        (fun i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) ↦ (i : ℕ) < r),
        (A.toEuclideanLin ((v i).ofLp col • v i)).ofLp row) =
      ((A * topRightSingularMat A r (hrq.trans hqd)) *
        (topRightSingularMat A r (hrq.trans hqd)).transpose) row col := by
    symm; rw [Matrix.mul_apply]
    refine Finset.sum_bij (fun (a : Fin r) _ ↦
      (⟨(a : ℕ), by rw [hd]; exact lt_of_lt_of_le a.isLt (hrq.trans hqd)⟩ :
        Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))))) ?_ ?_ ?_ ?_
    · intro a _; simp
    · intro a b _ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i, hi⟩, Finset.mem_univ _, by ext; rfl⟩
    · intro a _
      rw [map_smul, PiLp.smul_apply, smul_eq_mul, mul_topRightSingularMat_apply, mul_comm]
      rfl
  have htail_sum :
      (∑ i ∈ Finset.univ.filter
        (fun i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) ↦ r ≤ (i : ℕ) ∧ (i : ℕ) < q),
        (A.toEuclideanLin ((v i).ofLp col • v i)).ofLp row) =
      ((A * tailRightSingularMat A r q hqd) *
        (tailRightSingularMat A r q hqd).transpose) row col := by
    symm; rw [Matrix.mul_apply]
    refine Finset.sum_bij (fun (m : Fin (q - r)) _ ↦
      (⟨r + (m : ℕ), by rw [hd]; omega⟩ :
        Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))))) ?_ ?_ ?_ ?_
    · intro m _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro a b _ _ h
      have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨(i : ℕ) - r, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
    · intro m _
      rw [map_smul, PiLp.smul_apply, smul_eq_mul, mul_tailRightSingularMat_apply, mul_comm]
      rfl
  rw [htop_sum, htail_sum]; rfl

private lemma tail_gram_eq_diagonal {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (r q : ℕ) (hqd : q ≤ d) :
    (A * tailRightSingularMat A r q hqd).transpose * (A * tailRightSingularMat A r q hqd) =
      Matrix.diagonal fun m : Fin (q - r) ↦
        (A.toEuclideanLin.singularValues (r + (m : ℕ))) ^ 2 := by
  let v := A.toEuclideanLin.rightSingularBasis
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  ext a b
  let ia : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) := ⟨r + (a : ℕ), by rw [hd]; omega⟩
  let ib : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) := ⟨r + (b : ℕ), by rw [hd]; omega⟩
  have hinner :
      ⟪A.toEuclideanLin (v ia), A.toEuclideanLin (v ib)⟫_ℝ =
        (A.toEuclideanLin.singularValues ia) ^ 2 * ⟪v ia, v ib⟫_ℝ := by
    simpa [LinearMap.adjoint_inner_right] using
      A.toEuclideanLin.inner_apply_rightSingularBasis ia (v ib)
  have hlhs :
      ((A * tailRightSingularMat A r q hqd).transpose *
        (A * tailRightSingularMat A r q hqd)) a b =
        ⟪A.toEuclideanLin (v ia), A.toEuclideanLin (v ib)⟫_ℝ := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun row _ ↦ mul_comm _ _
  rw [hlhs, hinner, inner_rightSingularBasis]
  by_cases hab : a = b
  · subst hab
    have hiab : ia = ib := rfl
    rw [hiab, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one, Matrix.diagonal_apply_eq]
  · have hiab : ia ≠ ib := fun h ↦ hab (Fin.ext (by
      have := congrArg Fin.val h; dsimp [ia, ib] at this; omega))
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hiab, mul_zero, Matrix.diagonal_apply_ne _ hab]

private lemma frobenius_norm_sub_truncatedSVD_sq_eq_tail_sum {n d : ℕ}
    (A : Matrix (Fin n) (Fin d) ℝ) {r q : ℕ} (hrank : A.rank = q) (hrq : r ≤ q) :
    ‖A - A.truncatedSVD r‖ ^ 2 =
      ∑ m : Fin (q - r), (A.toEuclideanLin.singularValues (r + (m : ℕ))) ^ 2 := by
  rw [Matrix.frobenius_norm_sub_truncatedSVD_sq A r]
  have hqd : q ≤ d := by simpa [hrank] using A.rank_le_card_width
  have hqn : q ≤ n := by simpa [hrank] using A.rank_le_card_height
  have hqmin : q ≤ min (Fintype.card (Fin d)) (Fintype.card (Fin n)) := by
    simpa using le_min hqd hqn
  symm
  refine Finset.sum_bij_ne_zero (fun (m : Fin (q - r)) _ _ ↦
    (⟨r + (m : ℕ), by omega⟩ : Fin (min (Fintype.card (Fin d)) (Fintype.card (Fin n)))))
    ?_ ?_ ?_ ?_
  · intro m _ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Nat.le_add_right r _
  · intro a b _ _ _ _ h; have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)
  · intro j hj hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hjq : (j : ℕ) < q := by
      by_contra hge; apply hne
      have hsz : A.toEuclideanLin.singularValues j = 0 := by
        rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
          ← Matrix.rank_eq_finrank_range_toEuclideanLin, hrank]; omega
      rw [hsz, zero_pow two_ne_zero]
    have hne' : (A.toEuclideanLin.singularValues (r + ((j : ℕ) - r))) ^ 2 ≠ 0 := by
      rwa [Nat.add_sub_of_le hj]
    exact ⟨⟨(j : ℕ) - r, by omega⟩, Finset.mem_univ _, hne', Fin.ext (by dsimp; omega)⟩
  · intro _ _ _; rfl

private lemma tail_singularValues_sum_pos {n d r q : ℕ}
    (A : Matrix (Fin n) (Fin d) ℝ) (hrank : A.rank = q) (hrq : r < q) :
    0 < ∑ m : Fin (q - r), (A.toEuclideanLin.singularValues (r + (m : ℕ))) ^ 2 := by
  let m₀ : Fin (q - r) := ⟨0, Nat.sub_pos_of_lt hrq⟩
  have h0 : 0 < (A.toEuclideanLin.singularValues (r + (m₀ : ℕ))) ^ 2 := by
    have hne : A.toEuclideanLin.singularValues (r + (m₀ : ℕ)) ≠ 0 := by
      rw [ne_eq, LinearMap.singularValues_eq_zero_iff_le_finrank_range,
        ← Matrix.rank_eq_finrank_range_toEuclideanLin, hrank]; dsimp [m₀]; omega
    exact sq_pos_of_ne_zero hne
  exact Finset.sum_pos' (fun m _ ↦ sq_nonneg _) ⟨m₀, Finset.mem_univ _, h0⟩

private lemma row_pinv_norm_sq_le_of_augmented_injectivity {d k r : ℕ}
    {Ω : Matrix (Fin d) (Fin k) ℝ} {V₁ : Matrix (Fin d) (Fin r) ℝ}
    (hV₁ : V₁.transpose * V₁ = 1)
    {v_j : EuclideanSpace ℝ (Fin d)}
    (hv_j_norm : ‖v_j‖ ^ 2 = 1)
    (hv_j_orth : ∀ a : Fin r, ∑ row : Fin d, V₁ row a * v_j.ofLp row = 0)
    {α : ℝ} (hα0 : 0 < α)
    (hinj : ∀ (z : Fin r → ℝ) (s : ℝ),
      let x : EuclideanSpace ℝ (Fin d) := v_j - s • WithLp.toLp 2 (V₁ *ᵥ z)
      α * ‖x‖ ^ 2 ≤ ‖Ω.transpose.toEuclideanLin x‖ ^ 2) :
    let Ω₁ : Matrix (Fin r) (Fin k) ℝ := V₁.transpose * Ω
    let ω_j : Fin k → ℝ := Ω.transpose *ᵥ v_j.ofLp
    let t_j : ℝ := ∑ l : Fin k, (ω_j l) ^ 2
    Function.Injective Ω₁.vecMul ∧
      ∑ a : Fin r, (Matrix.vecMul ω_j Ω₁.pinv a) ^ 2 ≤ (t_j - α) / (4 * α) := by
  intro Ω₁ ω_j t_j
  have hV₁_norm (z : Fin r → ℝ) :
      ‖(WithLp.toLp 2 (V₁ *ᵥ z) : EuclideanSpace ℝ (Fin d))‖ ^ 2 = ∑ a : Fin r, (z a) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    change ∑ row : Fin d, (∑ a : Fin r, V₁ row a * z a) ^ 2 = _
    rw [sum_sq_dot_eq (fun row a ↦ V₁ row a) z]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hrow : ∑ b : Fin r, z a * ((∑ row : Fin d, V₁ row a * V₁ row b) * z b) =
        ∑ b : Fin r, z a * ((V₁.transpose * V₁) a b * z b) := rfl
    rw [hrow, hV₁]; simp [Matrix.one_apply, sq]
  have horth_vec (z : Fin r → ℝ) :
      ⟪v_j, (WithLp.toLp 2 (V₁ *ᵥ z) : EuclideanSpace ℝ (Fin d))⟫_ℝ = 0 := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    change ∑ row : Fin d, (∑ a : Fin r, V₁ row a * z a) * v_j.ofLp row = 0
    have hrew : (∑ row : Fin d, (∑ a : Fin r, V₁ row a * z a) * v_j.ofLp row) =
        ∑ row : Fin d, ∑ a : Fin r, (V₁ row a * v_j.ofLp row) * z a :=
      Finset.sum_congr rfl fun row _ ↦ by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ by ring
    rw [hrew, sum_sum_mul_swap (fun row a ↦ V₁ row a * v_j.ofLp row) z]
    exact Finset.sum_eq_zero fun a _ ↦ by rw [hv_j_orth a, zero_mul]
  have hΩ₁_vecMul (z : Fin r → ℝ) :
      Ω.transpose.toEuclideanLin (WithLp.toLp 2 (V₁ *ᵥ z)) = WithLp.toLp 2 (Ω₁.vecMul z) := by
    ext l
    change (∑ row : Fin d, Ω row l * ∑ a : Fin r, V₁ row a * z a) =
      ∑ a : Fin r, z a * ∑ row : Fin d, V₁ row a * Ω row l
    rw [sum_mul_sum_swap (fun row ↦ Ω row l) (fun row a ↦ V₁ row a * z a)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun row _ ↦ by ring
  have hquad (z : Fin r → ℝ) (s : ℝ) :
      α * (1 + s ^ 2 * ∑ a : Fin r, (z a) ^ 2) ≤
        t_j - 2 * s * ∑ a : Fin r, z a * (Ω₁ *ᵥ ω_j) a +
          s ^ 2 * ∑ l : Fin k, (Ω₁.vecMul z l) ^ 2 := by
    have h0 := hinj z s; dsimp only at h0
    have hlhs :
        ‖v_j - s • (WithLp.toLp 2 (V₁ *ᵥ z) : EuclideanSpace ℝ (Fin d))‖ ^ 2 =
          1 + s ^ 2 * ∑ a : Fin r, (z a) ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, horth_vec, mul_zero, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs, hv_j_norm, hV₁_norm]; ring
    have hrhs_vec :
        Ω.transpose.toEuclideanLin (v_j - s • WithLp.toLp 2 (V₁ *ᵥ z)) =
          WithLp.toLp 2 (fun l : Fin k ↦ ω_j l - s * Ω₁.vecMul z l) := by
      rw [map_sub, map_smul, hΩ₁_vecMul]; ext l
      simp [ω_j, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    have hcross :
        ∑ l : Fin k, ω_j l * Ω₁.vecMul z l = ∑ a : Fin r, z a * (Ω₁ *ᵥ ω_j) a := by
      change (∑ l : Fin k, ω_j l * ∑ a : Fin r, z a * Ω₁ a l) =
        ∑ a : Fin r, z a * ∑ l : Fin k, Ω₁ a l * ω_j l
      rw [sum_mul_sum_swap ω_j (fun l a ↦ z a * Ω₁ a l)]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
    have hrhs :
        ‖Ω.transpose.toEuclideanLin (v_j - s • WithLp.toLp 2 (V₁ *ᵥ z))‖ ^ 2 =
          t_j - 2 * s * ∑ a : Fin r, z a * (Ω₁ *ᵥ ω_j) a +
            s ^ 2 * ∑ l : Fin k, (Ω₁.vecMul z l) ^ 2 := by
      rw [hrhs_vec, EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]
      calc ∑ l : Fin k, (ω_j l - s * Ω₁.vecMul z l) ^ 2
          = (∑ l : Fin k, (ω_j l) ^ 2) - 2 * s * (∑ l : Fin k, ω_j l * Ω₁.vecMul z l) +
              s ^ 2 * (∑ l : Fin k, (Ω₁.vecMul z l) ^ 2) := by
              simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
              refine congrArg₂ (· + ·) (congrArg₂ (· - ·) rfl ?_) ?_ <;>
                exact Finset.sum_congr rfl fun l _ ↦ by ring
        _ = _ := by rw [hcross]
    rwa [hlhs, hrhs] at h0
  have hlow (z : Fin r → ℝ) :
      α * ∑ a : Fin r, (z a) ^ 2 ≤ ∑ l : Fin k, (Ω₁.vecMul z l) ^ 2 := by
    by_contra hlt; push Not at hlt
    set A₀ := α * ∑ a : Fin r, (z a) ^ 2; set B₀ := ∑ l : Fin k, (Ω₁.vecMul z l) ^ 2
    set L₀ := ∑ a : Fin r, z a * (Ω₁ *ᵥ ω_j) a
    have hD : 0 < A₀ - B₀ := sub_pos.mpr hlt
    set s : ℝ := (2 * |L₀| + |t_j - α| + 1) / (A₀ - B₀) + 1
    have hs_ge : 2 * |L₀| + |t_j - α| + 1 ≤ (A₀ - B₀) * s := by
      have h1 :
          2 * |L₀| + |t_j - α| + 1 ≤
            (A₀ - B₀) * ((2 * |L₀| + |t_j - α| + 1) / (A₀ - B₀)) := by
        rw [mul_div_cancel₀ _ hD.ne']
      nlinarith
    have hq := hquad z s
    have hL_le : -L₀ ≤ |L₀| := neg_le_abs L₀; have ht_le : t_j - α ≤ |t_j - α| := le_abs_self _
    have hs1 : 1 ≤ s := by
      have : 0 ≤ (2 * |L₀| + |t_j - α| + 1) / (A₀ - B₀) := by positivity
      linarith
    nlinarith [sq_nonneg (s - 1), abs_nonneg L₀, abs_nonneg (t_j - α)]
  have hΩ₁_inj : Function.Injective Ω₁.vecMul := by
    intro z₁ z₂ heq
    have hdiff : Ω₁.vecMul (z₁ - z₂) = 0 := by
      ext l
      have hl : ∑ x, z₁ x * Ω₁ x l = ∑ x, z₂ x * Ω₁ x l := congrFun heq l
      simp only [Matrix.vecMul, dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib,
        Pi.zero_apply]
      exact sub_eq_zero.mpr hl
    have hle := hlow (z₁ - z₂); rw [hdiff] at hle
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero] at hle
    have hsum0 : ∑ a : Fin r, (z₁ a - z₂ a) ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hle hα0) (Finset.sum_nonneg fun a _ ↦ sq_nonneg _)
    ext a
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)).mp hsum0 a (Finset.mem_univ a)))
  refine ⟨hΩ₁_inj, ?_⟩
  let M : Matrix (Fin r) (Fin r) ℝ := Ω₁ * Ω₁.transpose
  let g : Fin r → ℝ := Ω₁ *ᵥ ω_j
  let u : Fin r → ℝ := M⁻¹ *ᵥ g
  have hM_unit : IsUnit M := by
    simpa [M, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective Ω₁).mpr hΩ₁_inj
  have hM_det : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM_unit
  have hMinv_symm : (M⁻¹).transpose = M⁻¹ := by
    rw [Matrix.transpose_nonsing_inv]
    simp [M, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hpinv : Ω₁.pinv = Ω₁.transpose * M⁻¹ := by
    simpa [M, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.pinv_eq_of_vecMul_injective hΩ₁_inj
  have hvecMul_u : Matrix.vecMul ω_j Ω₁.pinv = u := by
    ext a; rw [hpinv]
    have hsymm_a (b : Fin r) : M⁻¹ b a = M⁻¹ a b := congrFun (congrFun hMinv_symm a) b
    change (∑ l : Fin k, ω_j l * ∑ b : Fin r, Ω₁ b l * M⁻¹ b a) =
      ∑ b : Fin r, M⁻¹ a b * ∑ l : Fin k, Ω₁ b l * ω_j l
    rw [sum_mul_sum_swap ω_j (fun l b ↦ Ω₁ b l * M⁻¹ b a)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by rw [hsymm_a b]; ring
  have hMu : M *ᵥ u = g := by
    dsimp [u]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM_det, Matrix.one_mulVec]
  have hnorm_Ω₁u : ∑ l : Fin k, (Ω₁.vecMul u l) ^ 2 = ∑ a : Fin r, u a * g a := by
    calc ∑ l : Fin k, (Ω₁.vecMul u l) ^ 2
        = ∑ l : Fin k, (∑ a : Fin r, Ω₁ a l * u a) ^ 2 :=
          Finset.sum_congr rfl fun l _ ↦ by
            dsimp only [Matrix.vecMul, dotProduct]
            rw [Finset.sum_congr rfl fun a _ ↦ mul_comm _ _]
      _ = ∑ a : Fin r, ∑ b : Fin r, u a * ((∑ l : Fin k, Ω₁ a l * Ω₁ b l) * u b) :=
          sum_sq_dot_eq (fun l a ↦ Ω₁ a l) u
      _ = ∑ a : Fin r, u a * (M *ᵥ u) a :=
          Finset.sum_congr rfl fun a _ ↦ by
            simp only [M, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
              Finset.mul_sum]
      _ = ∑ a : Fin r, u a * g a := by rw [hMu]
  rw [hvecMul_u]
  set B := ∑ a : Fin r, u a * g a; set C := ∑ a : Fin r, (u a) ^ 2
  have hαC_le_B : α * C ≤ B := by simpa [B, C, hnorm_Ω₁u] using hlow u
  have hB_nn : 0 ≤ B :=
    le_trans (mul_nonneg hα0.le (Finset.sum_nonneg fun a _ ↦ sq_nonneg _)) hαC_le_B
  have hquad_u (s : ℝ) : 0 ≤ (t_j - α) - 2 * s * B + s ^ 2 * (B - α * C) := by
    have hq := hquad u s; rw [hnorm_Ω₁u] at hq
    change α * (1 + s ^ 2 * C) ≤ t_j - 2 * s * B + s ^ 2 * B at hq; linarith
  have ht_ge : α ≤ t_j := by have h0 := hquad_u 0; linarith
  by_cases hB0 : B = 0
  · exact (nonpos_of_mul_nonpos_right (hB0 ▸ hαC_le_B) hα0).trans
      (div_nonneg (sub_nonneg.mpr ht_ge) (by positivity))
  · have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
    have ht_ne : t_j ≠ α := by
      intro hteq
      set s₁ : ℝ := B / (B - α * C + 1)
      have hden : 0 < B - α * C + 1 := by linarith
      have hs₁_pos : 0 < s₁ := div_pos hB_pos hden
      have hs₁_mul : s₁ * (B - α * C + 1) = B := div_mul_cancel₀ B hden.ne'
      have hq1 := hquad_u s₁; rw [hteq, sub_self, zero_sub] at hq1
      nlinarith [sq_nonneg s₁]
    have ht_pos : 0 < t_j - α :=
      lt_of_le_of_ne (sub_nonneg.mpr ht_ge) (sub_ne_zero.mpr ht_ne).symm
    set s₂ : ℝ := (t_j - α) / B
    have hs₂_mul : s₂ * B = t_j - α := div_mul_cancel₀ _ hB_pos.ne'
    have hmul_B2 : 0 ≤ ((t_j - α) - 2 * s₂ * B + s₂ ^ 2 * (B - α * C)) * B ^ 2 :=
      mul_nonneg (hquad_u s₂) (sq_nonneg B)
    have hpoly2 :
        ((t_j - α) - 2 * s₂ * B + s₂ ^ 2 * (B - α * C)) * B ^ 2 =
          (t_j - α) ^ 2 * (B - α * C) - (t_j - α) * B ^ 2 := by
      calc ((t_j - α) - 2 * s₂ * B + s₂ ^ 2 * (B - α * C)) * B ^ 2
          = (t_j - α) * B ^ 2 - 2 * (s₂ * B) * B ^ 2 + (s₂ * B) ^ 2 * (B - α * C) := by ring
        _ = (t_j - α) * B ^ 2 - 2 * (t_j - α) * B ^ 2 + (t_j - α) ^ 2 * (B - α * C) := by
              rw [hs₂_mul]
        _ = (t_j - α) ^ 2 * (B - α * C) - (t_j - α) * B ^ 2 := by ring
    rw [hpoly2] at hmul_B2
    have hB2_le : B ^ 2 ≤ (t_j - α) * (B - α * C) := by
      have hsub := nonneg_of_mul_nonneg_right
        (show 0 ≤ (t_j - α) * ((t_j - α) * (B - α * C) - B ^ 2) by linarith) ht_pos
      linarith
    have hquad_B : 4 * (α * C * (t_j - α)) ≤ (t_j - α) ^ 2 := by
      nlinarith [sq_nonneg (2 * B - (t_j - α))]
    rw [le_div_iff₀ (by positivity)]
    have hfac2 : (C * (4 * α)) * (t_j - α) ≤ (t_j - α) * (t_j - α) := by
      calc (C * (4 * α)) * (t_j - α) = 4 * (α * C * (t_j - α)) := by ring
        _ ≤ (t_j - α) ^ 2 := hquad_B
        _ = (t_j - α) * (t_j - α) := sq _
    exact le_of_mul_le_mul_right hfac2 ht_pos

private lemma frobenius_norm_sub_rsvdApprox_sq_le {n d k r q : ℕ}
    (A : Matrix (Fin n) (Fin d) ℝ) (hrank : A.rank = q) (hrq : r < q)
    (Ω : Matrix (Fin d) (Fin k) ℝ) {α : ℝ} (hα0 : 0 < α)
    (hE : ∀ (j : Fin q) (_ : r ≤ (j : ℕ)),
      ∀ x ∈ augmentedSingularSubspace A r j,
        α * ‖x‖ ^ 2 ≤ ‖Ω.transpose.toEuclideanLin x‖ ^ 2) :
    let hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
    let hqd : q ≤ d := by simpa [hrank] using A.rank_le_card_width
    let errSq := ‖A - A.truncatedSVD r‖ ^ 2
    let T :=
      (∑ m : Fin (q - r),
        (A.toEuclideanLin.singularValues (r + (m : ℕ))) ^ 2 *
          ∑ l : Fin k,
            (Matrix.mulVec Ω.transpose
              (A.toEuclideanLin.rightSingularBasis
                ⟨r + (m : ℕ), by rw [hd]; omega⟩).ofLp l) ^ 2) / errSq
    α ≤ T ∧ ‖A - rsvdApprox A Ω‖ ^ 2 ≤ (1 + (T - α) / (4 * α)) * errSq := by
  intro hd hqd errSq T
  have hrd : r ≤ d := hrq.le.trans hqd
  let v := A.toEuclideanLin.rightSingularBasis
  let V₁ := topRightSingularMat A r hrd
  let V₂ := tailRightSingularMat A r q hqd
  have hV₁_orth : V₁.transpose * V₁ = 1 := topRightSingularMat_transpose_mul_self A r hrd
  have hV₂_orth : V₂.transpose * V₂ = 1 := tailRightSingularMat_transpose_mul_self A r q hqd
  have hV₂V₁ : V₂.transpose * V₁ = 0 := tailRightSingularMat_transpose_mul_top A r q hrd hqd
  have hV₁V₂ : V₁.transpose * V₂ = 0 := by
    simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using congrArg Matrix.transpose hV₂V₁
  have hterm (m : Fin (q - r)) :
      let Ω₁ : Matrix (Fin r) (Fin k) ℝ := V₁.transpose * Ω
      let v_m : EuclideanSpace ℝ (Fin d) := v ⟨r + (m : ℕ), by rw [hd]; omega⟩
      let ω_m : Fin k → ℝ := Ω.transpose *ᵥ v_m.ofLp
      let t_m : ℝ := ∑ l : Fin k, (ω_m l) ^ 2
      Function.Injective Ω₁.vecMul ∧
        ∑ a : Fin r, (Matrix.vecMul ω_m Ω₁.pinv a) ^ 2 ≤ (t_m - α) / (4 * α) := by
    let v_m : EuclideanSpace ℝ (Fin d) := v ⟨r + (m : ℕ), by rw [hd]; omega⟩
    have hv_m_norm : ‖v_m‖ ^ 2 = 1 := by rw [v.orthonormal.1 _, one_pow]
    have hv_m_orth : ∀ a : Fin r, ∑ row : Fin d, V₁ row a * v_m.ofLp row = 0 := by
      intro a
      have horth := inner_rightSingularBasis A
        ⟨(a : ℕ), by rw [hd]; exact lt_of_lt_of_le a.isLt hrd⟩
        ⟨r + (m : ℕ), by rw [hd]; omega⟩
      have hne : (a : ℕ) ≠ r + (m : ℕ) := by omega
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.mk.injEq, hne,
        ↓reduceIte] at horth
      simpa [V₁, v, v_m, topRightSingularMat, mul_comm] using horth
    refine row_pinv_norm_sq_le_of_augmented_injectivity hV₁_orth hv_m_norm hv_m_orth hα0 ?_
    intro z s; dsimp only
    refine hE ⟨r + (m : ℕ), by omega⟩ (Nat.le_add_right r _) _ ?_
    refine Submodule.sub_mem _ (v.mem_spanIndices_of_mem (Or.inr rfl)) (Submodule.smul_mem _ _ ?_)
    have hvec :
        (WithLp.toLp 2 (V₁ *ᵥ z) : EuclideanSpace ℝ (Fin d)) =
          ∑ a : Fin r, z a • v ⟨(a : ℕ), by rw [hd]; exact lt_of_lt_of_le a.isLt hrd⟩ := by
      ext row; simp [V₁, v, topRightSingularMat, Matrix.mulVec, dotProduct, mul_comm]
    rw [hvec]
    exact Submodule.sum_mem _ fun a _ ↦
      Submodule.smul_mem _ _ (v.mem_spanIndices_of_mem (Or.inl a.isLt))
  let m₀ : Fin (q - r) := ⟨0, Nat.sub_pos_of_lt hrq⟩
  have hΩ₁_inj : Function.Injective (V₁.transpose * Ω).vecMul := (hterm m₀).1
  let Ω₁ : Matrix (Fin r) (Fin k) ℝ := V₁.transpose * Ω
  let Ω₂ : Matrix (Fin (q - r)) (Fin k) ℝ := V₂.transpose * Ω
  have hΩ₁_pinv_mul : Ω₁ * Ω₁.pinv = 1 := by
    have hunit : IsUnit (Ω₁ * Ω₁.transpose) := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective Ω₁).mpr hΩ₁_inj
    have hpinv : Ω₁.pinv = Ω₁.transpose * (Ω₁ * Ω₁.transpose)⁻¹ := by
      simpa [Ω₁, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.pinv_eq_of_vecMul_injective hΩ₁_inj
    rw [hpinv, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)]
  let Y : Matrix (Fin n) (Fin k) ℝ := A * Ω
  let P_Y : Matrix (Fin n) (Fin n) ℝ := Y * Y.pinv
  let X_star : Matrix (Fin k) (Fin d) ℝ := Ω₁.pinv * V₁.transpose
  have hsplit_Y : A - Y * X_star = (1 - P_Y) * A + P_Y * (A - Y * X_star) := by
    have hPY_Y : P_Y * Y = Y := Matrix.mul_pinv_mul_self Y
    calc A - Y * X_star
        = (A - P_Y * A) + (P_Y * A - (P_Y * Y) * X_star) := by rw [hPY_Y]; abel
      _ = (A - P_Y * A) + (P_Y * A - P_Y * (Y * X_star)) := by rw [← Matrix.mul_assoc P_Y Y X_star]
      _ = (1 - P_Y) * A + P_Y * (A - Y * X_star) := by
            rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub]
  have horth_Y : ((1 - P_Y) * A).transpose * (P_Y * (A - Y * X_star)) = 0 := by
    have hPY_symm : P_Y.transpose = P_Y := by
      simpa [P_Y, Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.isHermitian_mul_pinv Y).eq
    have hPY_idem : P_Y * P_Y = P_Y := by
      calc P_Y * P_Y = Y * (Y.pinv * Y * Y.pinv) := by simp only [P_Y, Matrix.mul_assoc]
        _ = Y * Y.pinv := by rw [Matrix.pinv_mul_self_mul_pinv]
    have hproj : (1 - P_Y).transpose * P_Y = 0 := by
      rw [Matrix.transpose_sub, Matrix.transpose_one, hPY_symm, Matrix.sub_mul, Matrix.one_mul,
        hPY_idem, sub_self]
    calc ((1 - P_Y) * A).transpose * (P_Y * (A - Y * X_star))
        = A.transpose * ((1 - P_Y).transpose * P_Y) * (A - Y * X_star) := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hproj, Matrix.mul_zero, Matrix.zero_mul]
  have hrsvd_le_Xstar : ‖A - rsvdApprox A Ω‖ ^ 2 ≤ ‖A - Y * X_star‖ ^ 2 := by
    have h1 : A - rsvdApprox A Ω = (1 - P_Y) * A := by
      rw [rsvdApprox_def, Matrix.sub_mul, Matrix.one_mul]
    rw [h1, hsplit_Y, frobenius_norm_sq_add_of_transpose_mul_eq_zero _ _ horth_Y]
    exact le_add_of_nonneg_right (sq_nonneg _)
  let Z : Matrix (Fin (q - r)) (Fin d) ℝ := V₂.transpose - (Ω₂ * Ω₁.pinv) * V₁.transpose
  have hres_eq : A - Y * X_star = (A * V₂) * Z := by
    have hA_svd := matrix_eq_top_add_tail_svd A hrank hrq.le hqd
    have hY_svd : Y = (A * V₁) * Ω₁ + (A * V₂) * Ω₂ := by
      calc Y = ((A * V₁) * V₁.transpose + (A * V₂) * V₂.transpose) * Ω := by
              conv_lhs => rw [show Y = A * Ω from rfl, hA_svd]
        _ = (A * V₁) * Ω₁ + (A * V₂) * Ω₂ := by
              simp only [Ω₁, Ω₂, Matrix.add_mul, Matrix.mul_assoc]
    have hYX :
        Y * X_star =
          (A * V₁) * V₁.transpose + (A * V₂) * ((Ω₂ * Ω₁.pinv) * V₁.transpose) := by
      calc Y * X_star
          = ((A * V₁) * Ω₁ + (A * V₂) * Ω₂) * (Ω₁.pinv * V₁.transpose) := by rw [hY_svd]
        _ = (A * V₁) * (Ω₁ * Ω₁.pinv) * V₁.transpose +
              (A * V₂) * ((Ω₂ * Ω₁.pinv) * V₁.transpose) := by
              rw [Matrix.add_mul]; simp only [Matrix.mul_assoc]
        _ = (A * V₁) * V₁.transpose + (A * V₂) * ((Ω₂ * Ω₁.pinv) * V₁.transpose) := by
              rw [hΩ₁_pinv_mul, Matrix.mul_one]
    calc A - Y * X_star
        = ((A * V₁) * V₁.transpose + (A * V₂) * V₂.transpose) -
            ((A * V₁) * V₁.transpose + (A * V₂) * ((Ω₂ * Ω₁.pinv) * V₁.transpose)) := by
            conv_lhs => rw [hA_svd, hYX]
      _ = (A * V₂) * Z := by
            rw [add_sub_add_left_eq_sub, ← Matrix.mul_sub]
  have hZ_norm_sq :
      ‖(A * V₂) * Z‖ ^ 2 =
        ∑ m : Fin (q - r),
          (A.toEuclideanLin.singularValues (r + (m : ℕ))) ^ 2 *
            (1 + ∑ a : Fin r, ((Ω₂ * Ω₁.pinv) m a) ^ 2) := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul]
    have hmul : ((A * V₂) * Z).transpose * ((A * V₂) * Z) =
        Z.transpose * ((A * V₂).transpose * (A * V₂)) * Z := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hmul, tail_gram_eq_diagonal, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.diagonal_apply, mul_ite, mul_zero]
    have hite (col : Fin d) (m : Fin (q - r)) :
        (∑ i : Fin (q - r), if i = m then Z i col *
          (A.toEuclideanLin.singularValues (r + (i : ℕ))) ^ 2 else 0) =
          Z m col * (A.toEuclideanLin.singularValues (r + (m : ℕ))) ^ 2 := by
      rw [Finset.sum_ite_eq']; exact ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ m) h
    simp_rw [hite]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hZZT : ∑ col : Fin d, Z m col * Z m col =
        1 + ∑ a : Fin r, ((Ω₂ * Ω₁.pinv) m a) ^ 2 := by
      have hmat :
          Z * Z.transpose =
            (1 : Matrix (Fin (q - r)) (Fin (q - r)) ℝ) +
              (Ω₂ * Ω₁.pinv) * (Ω₂ * Ω₁.pinv).transpose := by
        calc Z * Z.transpose
            = (V₂.transpose - (Ω₂ * Ω₁.pinv) * V₁.transpose) *
                (V₂ - V₁ * (Ω₂ * Ω₁.pinv).transpose) := by
                simp [Z, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose]
          _ = V₂.transpose * V₂ - (Ω₂ * Ω₁.pinv) * (V₁.transpose * V₂) -
                (V₂.transpose * V₁) * (Ω₂ * Ω₁.pinv).transpose +
                (Ω₂ * Ω₁.pinv) * (V₁.transpose * V₁) * (Ω₂ * Ω₁.pinv).transpose := by
                rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
                simp only [Matrix.mul_assoc]; abel
          _ = _ := by rw [hV₂_orth, hV₁V₂, hV₂V₁, hV₁_orth]; simp
      have hentry := congrFun (congrFun hmat m) m
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, Matrix.one_apply,
        ↓reduceIte] at hentry
      refine hentry.trans ?_
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← sq]
      exact congrArg (· ^ 2) Matrix.mul_apply.symm
    calc ∑ col : Fin d, Z m col * (A.toEuclideanLin.singularValues (r + (m : ℕ))) ^ 2 * Z m col
        = (A.toEuclideanLin.singularValues (r + (m : ℕ))) ^ 2 *
            ∑ col : Fin d, Z m col * Z m col := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun col _ ↦ by ring
      _ = (A.toEuclideanLin.singularValues (r + (m : ℕ))) ^ 2 *
            (1 + ∑ a : Fin r, ((Ω₂ * Ω₁.pinv) m a) ^ 2) := by
            rw [hZZT]
  have hrow_eq (m : Fin (q - r)) (a : Fin r) :
      (Ω₂ * Ω₁.pinv) m a =
        Matrix.vecMul
          (Ω.transpose *ᵥ (v ⟨r + (m : ℕ), by rw [hd]; omega⟩).ofLp) Ω₁.pinv a := by
    change (∑ l : Fin k, (∑ row : Fin d, V₂ row m * Ω row l) * Ω₁.pinv l a) =
      ∑ l : Fin k, (∑ row : Fin d, Ω row l *
        (v ⟨r + (m : ℕ), by rw [hd]; omega⟩).ofLp row) * Ω₁.pinv l a
    refine Finset.sum_congr rfl fun l _ ↦ congrArg₂ (· * ·) ?_ rfl
    exact Finset.sum_congr rfl fun row _ ↦ mul_comm _ _
  have herr_eq : errSq = ∑ m : Fin (q - r), (A.toEuclideanLin.singularValues (r + (m : ℕ))) ^ 2 :=
    frobenius_norm_sub_truncatedSVD_sq_eq_tail_sum A hrank hrq.le
  have herr_pos : 0 < errSq := herr_eq ▸ tail_singularValues_sum_pos A hrank hrq
  have hT_ge : α ≤ T := by
    dsimp [T]; rw [le_div_iff₀ herr_pos, herr_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    have hm_t : α ≤ ∑ l : Fin k,
        (Matrix.mulVec Ω.transpose (v ⟨r + (m : ℕ), by rw [hd]; omega⟩).ofLp l) ^ 2 := by
      have h0 := hE ⟨r + (m : ℕ), by omega⟩ (Nat.le_add_right r _)
        (v ⟨r + (m : ℕ), by rw [hd]; omega⟩) (v.mem_spanIndices_of_mem (Or.inr rfl))
      rw [v.orthonormal.1 _, one_pow, mul_one, EuclideanSpace.norm_sq_eq] at h0
      exact h0.trans_eq (Finset.sum_congr rfl fun l _ ↦ by rw [Real.norm_eq_abs, sq_abs]; rfl)
    calc α * (A.toEuclideanLin.singularValues (r + (m : ℕ))) ^ 2
        = (A.toEuclideanLin.singularValues (r + (m : ℕ))) ^ 2 * α := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hm_t (sq_nonneg _)
  refine ⟨hT_ge, ?_⟩
  have hsum_bound :
      ∑ m : Fin (q - r),
        (A.toEuclideanLin.singularValues (r + (m : ℕ))) ^ 2 *
          (1 + ∑ a : Fin r, ((Ω₂ * Ω₁.pinv) m a) ^ 2) ≤
        (1 + (T - α) / (4 * α)) * errSq := by
    have hstep :
        ∑ m : Fin (q - r),
          (A.toEuclideanLin.singularValues (r + (m : ℕ))) ^ 2 *
            (1 + ∑ a : Fin r, ((Ω₂ * Ω₁.pinv) m a) ^ 2) ≤
          ∑ m : Fin (q - r),
            (A.toEuclideanLin.singularValues (r + (m : ℕ))) ^ 2 *
              (1 + ((∑ l : Fin k,
                (Matrix.mulVec Ω.transpose
                  (v ⟨r + (m : ℕ), by rw [hd]; omega⟩).ofLp l) ^ 2) - α) / (4 * α)) := by
      refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left
        (add_le_add_right ?_ 1) (sq_nonneg _)
      simp_rw [hrow_eq m]; exact (hterm m).2
    refine hstep.trans_eq ?_
    have hnum :
        (∑ m : Fin (q - r),
          (A.toEuclideanLin.singularValues (r + (m : ℕ))) ^ 2 *
            (1 + ((∑ l : Fin k,
              (Matrix.mulVec Ω.transpose
                (v ⟨r + (m : ℕ), by rw [hd]; omega⟩).ofLp l) ^ 2) - α) / (4 * α))) =
          errSq +
            ((∑ m : Fin (q - r),
              (A.toEuclideanLin.singularValues (r + (m : ℕ))) ^ 2 *
                ∑ l : Fin k,
                  (Matrix.mulVec Ω.transpose
                    (v ⟨r + (m : ℕ), by rw [hd]; omega⟩).ofLp l) ^ 2) - α * errSq) / (4 * α) := by
      rw [herr_eq]
      simp only [mul_add, mul_sub, mul_div_assoc', Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_div, mul_one]
      rw [← Finset.sum_mul, mul_comm _ α]
    rw [hnum]; dsimp [T]; field_simp [herr_pos.ne', hα0.ne']; ring
  calc ‖A - rsvdApprox A Ω‖ ^ 2
      ≤ ‖A - Y * X_star‖ ^ 2 := hrsvd_le_Xstar
    _ = ‖(A * V₂) * Z‖ ^ 2 := by rw [hres_eq]
    _ = _ := hZ_norm_sq
    _ ≤ (1 + (T - α) / (4 * α)) * errSq := hsum_bound

/-- **Proposition 4.2 (`prop:rsvd-r-plus-one`).** Let `A : Matrix (Fin n) (Fin d) ℝ` have rank
`q > r`, and let `W_j = augmentedSingularSubspace A r j` (`r ≤ j < q`) be the `(r + 1)`-dimensional
subspace spanned by the top `r` right singular vectors of `A` together with the `j`-th right
singular vector. Suppose `(X, P)` is a probability space, `Ω : X → Matrix (Fin d) (Fin k) ℝ`
is measurable and isotropic (`𝔼[Ω Ωᵀ] = I_d`), and with `P`-probability at least `1 - δ` we have
`α * ‖x‖ ^ 2 ≤ ‖(Ω ω)ᵀ x‖ ^ 2` for all `x ∈ W_j` and every `r ≤ j < q`. Then for every
`η ∈ (0, 1)`,
`1 - δ - η ≤ P.real {ω | ‖A - rsvdApprox A (Ω ω)‖ ^ 2 ≤ (1 + (1 - α + α * δ) / (4 * α * η)) *`
`‖A - A.truncatedSVD r‖ ^ 2}`. -/
theorem rsvd_relative_error_of_augmented_injectivity {n d k r q : ℕ}
    (A : Matrix (Fin n) (Fin d) ℝ) (hrank : A.rank = q) (hrq : r < q)
    {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {Ω : X → Matrix (Fin d) (Fin k) ℝ} (hΩ : Measurable Ω)
    (hisotropy : ∀ i j : Fin d,
      Integrable (fun ω ↦ (Ω ω * (Ω ω).transpose) i j) P ∧
        (∫ ω, (Ω ω * (Ω ω).transpose) i j ∂P) = (1 : Matrix (Fin d) (Fin d) ℝ) i j)
    {α δ η : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hδ0 : 0 ≤ δ) (_hδ1 : δ < 1)
    (hη0 : 0 < η) (_hη1 : η < 1)
    (hinj : 1 - δ ≤ P.real {ω : X |
      ∀ (j : Fin q) (_ : r ≤ (j : ℕ)),
        ∀ x ∈ augmentedSingularSubspace A r j,
          α * ‖x‖ ^ 2 ≤ ‖(Ω ω).transpose.toEuclideanLin x‖ ^ 2}) :
    1 - δ - η ≤ P.real {ω : X |
      ‖A - rsvdApprox A (Ω ω)‖ ^ 2 ≤
        (1 + (1 - α + α * δ) / (4 * α * η)) * ‖A - A.truncatedSVD r‖ ^ 2} := by
  let hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hqd : q ≤ d := by simpa [hrank] using A.rank_le_card_width
  let v := A.toEuclideanLin.rightSingularBasis
  let errSq := ‖A - A.truncatedSVD r‖ ^ 2
  have herr_eq : errSq = ∑ m : Fin (q - r), (A.toEuclideanLin.singularValues (r + (m : ℕ))) ^ 2 :=
    frobenius_norm_sub_truncatedSVD_sq_eq_tail_sum A hrank hrq.le
  have herr_pos : 0 < errSq := herr_eq ▸ tail_singularValues_sum_pos A hrank hrq
  let tVal (ω : X) (m : Fin (q - r)) : ℝ :=
    ∑ l : Fin k,
      (Matrix.mulVec (Ω ω).transpose (v ⟨r + (m : ℕ), by rw [hd]; omega⟩).ofLp l) ^ 2
  let T (ω : X) : ℝ :=
    (∑ m : Fin (q - r), (A.toEuclideanLin.singularValues (r + (m : ℕ))) ^ 2 * tVal ω m) / errSq
  have ht_quad (ω : X) (m : Fin (q - r)) :
      tVal ω m =
        ∑ i : Fin d, ∑ j : Fin d,
          (v ⟨r + (m : ℕ), by rw [hd]; omega⟩).ofLp i *
            (Ω ω * (Ω ω).transpose) i j *
            (v ⟨r + (m : ℕ), by rw [hd]; omega⟩).ofLp j := by
    let u_m := (v ⟨r + (m : ℕ), by rw [hd]; omega⟩).ofLp
    change (∑ l : Fin k, (∑ i : Fin d, Ω ω i l * u_m i) ^ 2) =
      ∑ i : Fin d, ∑ j : Fin d, u_m i * (∑ l : Fin k, Ω ω i l * Ω ω j l) * u_m j
    rw [sum_sq_dot_eq (fun l i ↦ Ω ω i l) u_m]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have ht_int (m : Fin (q - r)) :
      Integrable (fun ω ↦ tVal ω m) P ∧ (∫ ω, tVal ω m ∂P) = 1 := by
    let u_m : Fin d → ℝ := (v ⟨r + (m : ℕ), by rw [hd]; omega⟩).ofLp
    have ht_eq : (fun ω ↦ tVal ω m) = fun ω ↦
        ∑ i : Fin d, ∑ j : Fin d, u_m i * (Ω ω * (Ω ω).transpose) i j * u_m j :=
      funext fun ω ↦ ht_quad ω m
    rw [ht_eq]
    have hterm_int (i j : Fin d) :
        Integrable (fun ω ↦ u_m i * (Ω ω * (Ω ω).transpose) i j * u_m j) P :=
      ((hisotropy i j).1.const_mul _).mul_const _
    refine ⟨integrable_finset_sum _ _ fun i _ ↦ integrable_finset_sum _ _ fun j _ ↦
      hterm_int i j, ?_⟩
    rw [integral_finset_sum _ _ fun i _ ↦ integrable_finset_sum _ _ fun j _ ↦ hterm_int i j]
    have hinner (i : Fin d) :
        (∫ ω, ∑ j : Fin d, u_m i * (Ω ω * (Ω ω).transpose) i j * u_m j ∂P) =
          ∑ j : Fin d, u_m i * (1 : Matrix (Fin d) (Fin d) ℝ) i j * u_m j := by
      rw [integral_finset_sum _ _ fun j _ ↦ hterm_int i j]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_mul_const, integral_const_mul, (hisotropy i j).2]
    simp only [hinner, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    have hsq1 : ‖v ⟨r + (m : ℕ), by rw [hd]; omega⟩‖ ^ 2 = 1 := by
      rw [v.orthonormal.1 _, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq1
    exact (Finset.sum_congr rfl fun i _ ↦ by
      simp [u_m, Real.norm_eq_abs, sq]).trans hsq1
  have hT_int : Integrable T P ∧ (∫ ω, T ω ∂P) = 1 := by
    dsimp [T]
    refine ⟨(integrable_finset_sum _ _ fun m _ ↦ (ht_int m).1.const_mul _).div_const _, ?_⟩
    rw [integral_div, integral_finset_sum _ _ fun m _ ↦ (ht_int m).1.const_mul _]
    simp_rw [integral_const_mul, (ht_int _).2, mul_one, ← herr_eq]
    exact div_self herr_pos.ne'
  have hT_nn (ω : X) : 0 ≤ T ω := by
    dsimp [T, tVal]
    exact div_nonneg (Finset.sum_nonneg fun m _ ↦ mul_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun l _ ↦ sq_nonneg _)) herr_pos.le
  let E : Set X := {ω : X |
    ∀ (j : Fin q) (_ : r ≤ (j : ℕ)),
      ∀ x ∈ augmentedSingularSubspace A r j,
        α * ‖x‖ ^ 2 ≤ ‖(Ω ω).transpose.toEuclideanLin x‖ ^ 2}
  have hE_meas : MeasurableSet E := by
    have hEq : E = ⋂ j ∈ Finset.univ.filter (fun j : Fin q ↦ r ≤ (j : ℕ)),
        {ω : X | ∀ x ∈ augmentedSingularSubspace A r j,
          α * ‖x‖ ^ 2 ≤ ‖(Ω ω).transpose.toEuclideanLin x‖ ^ 2} := by
      ext ω; simp [E]
    rw [hEq]
    exact Finset.measurableSet_biInter _ fun j _ ↦ measurableSet_subspaceLowerBound hΩ _ α
  let Y_ind : X → ℝ := E.indicator (fun ω ↦ T ω - α)
  have hY_nn (ω : X) : 0 ≤ Y_ind ω := by
    dsimp only [Y_ind]
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω]
      exact sub_nonneg.mpr (frobenius_norm_sub_rsvdApprox_sq_le A hrank hrq (Ω ω) hα0 hω).1
    · rw [Set.indicator_of_notMem hω]
  have hY_int : Integrable Y_ind P := (hT_int.1.sub (integrable_const α)).indicator hE_meas
  have hY_exp : (∫ ω, Y_ind ω ∂P) ≤ 1 - α + α * δ := by
    have h1 : (∫ ω, Y_ind ω ∂P) = (∫ ω in E, T ω ∂P) - α * P.real E := by
      rw [integral_indicator hE_meas,
        integral_sub hT_int.1.integrableOn (integrable_const α).integrableOn,
        setIntegral_const, smul_eq_mul, mul_comm]
    have h2 : (∫ ω in E, T ω ∂P) ≤ ∫ ω, T ω ∂P :=
      setIntegral_le_integral hT_int.1 (Filter.Eventually.of_forall hT_nn)
    nlinarith [h1, h2, hT_int.2, hinj, hα0.le]
  let c : ℝ := (1 - α + α * δ) / η
  have hc_nn : 0 ≤ c := div_nonneg (by nlinarith) hη0.le
  let Bad : Set X := E ∩ {ω : X | c < T ω - α}
  have hBad_le : P.real Bad ≤ η := by
    by_cases hc0 : c = 0
    · have hnum0 : 1 - α + α * δ = 0 := by
        have := congrArg (· * η) hc0; rwa [div_mul_cancel₀ _ hη0.ne', zero_mul] at this
      have hY_ae0 : Y_ind =ᵐ[P] 0 :=
        (integral_eq_zero_iff_of_nonneg hY_nn hY_int).mp
          (le_antisymm (hnum0 ▸ hY_exp) (integral_nonneg hY_nn))
      have hsub_null : Bad ⊆ {ω : X | Y_ind ω ≠ 0} := by
        intro ω ⟨hωE, hωc⟩
        simp only [Set.mem_ofPred_eq, hc0] at hωc
        simp only [Set.mem_ofPred_eq, Y_ind, Set.indicator_of_mem hωE]; linarith
      have hbad0 : P.real Bad = 0 := by
        rw [Measure.real, measure_mono_null hsub_null (ae_iff.mp hY_ae0), ENNReal.toReal_zero]
      linarith
    · have hc_pos : 0 < c := lt_of_le_of_ne hc_nn (Ne.symm hc0)
      have hsub_ge : Bad ⊆ {ω : X | c ≤ Y_ind ω} := by
        intro ω ⟨hωE, hωc⟩
        simp only [Set.mem_ofPred_eq] at hωc
        simp only [Set.mem_ofPred_eq, Y_ind, Set.indicator_of_mem hωE]; exact hωc.le
      have hmarkov :=
        mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hY_nn) hY_int c
      have hmono : c * P.real Bad ≤ ∫ ω, Y_ind ω ∂P :=
        (mul_le_mul_of_nonneg_left (measureReal_mono hsub_ge) hc_pos.le).trans hmarkov
      have hcη : c * η = 1 - α + α * δ := div_mul_cancel₀ _ hη0.ne'
      exact le_of_mul_le_mul_left (by linarith) hc_pos
  let Good : Set X := {ω : X |
    ‖A - rsvdApprox A (Ω ω)‖ ^ 2 ≤
      (1 + (1 - α + α * δ) / (4 * α * η)) * ‖A - A.truncatedSVD r‖ ^ 2}
  have hdiff_sub : E \ Bad ⊆ Good := by
    intro ω ⟨hωE, hω_not_bad⟩
    have hle_c : T ω - α ≤ c := not_lt.mp fun hgt ↦ hω_not_bad ⟨hωE, hgt⟩
    have hbound := (frobenius_norm_sub_rsvdApprox_sq_le A hrank hrq (Ω ω) hα0 hωE).2
    have hdiv_le : (T ω - α) / (4 * α) ≤ (1 - α + α * δ) / (4 * α * η) := by
      refine (div_le_div_of_nonneg_right hle_c (by positivity)).trans_eq ?_
      dsimp [c]; field_simp [hα0.ne', hη0.ne']
    exact hbound.trans (mul_le_mul_of_nonneg_right (add_le_add_right hdiv_le 1) herr_pos.le)
  have hE_split : P.real E ≤ P.real (E \ Bad) + P.real Bad := by
    have hunion : E ⊆ (E \ Bad) ∪ Bad := fun ω hω ↦ by
      by_cases hb : ω ∈ Bad
      · exact Or.inr hb
      · exact Or.inl ⟨hω, hb⟩
    exact (measureReal_mono hunion).trans (measureReal_union_le _ _)
  have hE_le : P.real E ≤ P.real Good + η := by
    linarith [measureReal_mono (μ := P) hdiff_sub]
  linarith

/-- **Corollary 4.3 (`cor:rsvd-r-plus-one`).** Let `A : Matrix (Fin n) (Fin d) ℝ` have rank
`q > r`, and suppose `(q - r) * ρ < 1`. If `Ω : X → Matrix (Fin d) (Fin k) ℝ` is an
`(r + 1, α, ρ)`-OSI on `(X, P)`, then for every `η ∈ (0, 1)`,
`1 - (q - r) * ρ - η ≤ P.real {ω | ‖A - rsvdApprox A (Ω ω)‖ ^ 2 ≤`
`(1 + (1 - α + α * (q - r) * ρ) / (4 * α * η)) * ‖A - A.truncatedSVD r‖ ^ 2}`. -/
theorem rsvd_relative_error_of_isOSI {n d k r q : ℕ}
    (A : Matrix (Fin n) (Fin d) ℝ) (hrank : A.rank = q) (hrq : r < q)
    {X : Type*} [MeasurableSpace X] {P : Measure X}
    {Ω : X → Matrix (Fin d) (Fin k) ℝ} {α ρ η : ℝ}
    (hOSI : IsOSI P Ω (r + 1) α ρ)
    (hqrρ : ((q - r : ℕ) : ℝ) * ρ < 1)
    (hη0 : 0 < η) (hη1 : η < 1) :
    1 - ((q - r : ℕ) : ℝ) * ρ - η ≤ P.real {ω : X |
      ‖A - rsvdApprox A (Ω ω)‖ ^ 2 ≤
        (1 + (1 - α + α * (((q - r : ℕ) : ℝ) * ρ)) / (4 * α * η)) *
          ‖A - A.truncatedSVD r‖ ^ 2} := by
  rw [isOSI_iff] at hOSI
  obtain ⟨hP, _, _, _, hα0, hα1, hρ0, _, hΩ, hisotropy, hsub⟩ := hOSI
  have hqd : q ≤ d := by simpa [hrank] using A.rank_le_card_width
  have hprob_compl {S₀ : Set X} (hS₀ : MeasurableSet S₀) : P.real S₀ᶜ = 1 - P.real S₀ := by
    rw [Measure.real, measure_compl hS₀ (measure_ne_top P _), measure_univ,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    rfl
  let S : Finset (Fin q) := Finset.univ.filter fun j : Fin q ↦ r ≤ (j : ℕ)
  have hS_card : S.card = q - r := by
    have hcompl : S = Finset.univ \ (Finset.univ.filter fun j : Fin q ↦ (j : ℕ) < r) := by
      ext j; simp [S, not_lt]
    rw [hcompl, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_univ,
      Fintype.card_fin, Fin.card_filter_val_lt, min_eq_right hrq.le]
  let E_j (j : Fin q) : Set X := {ω : X |
    ∀ x ∈ augmentedSingularSubspace A r j,
      α * ‖x‖ ^ 2 ≤ ‖(Ω ω).transpose.toEuclideanLin x‖ ^ 2}
  have hE_j_meas (j : Fin q) : MeasurableSet (E_j j) := measurableSet_subspaceLowerBound hΩ _ α
  have hE_j_compl (j : Fin q) (hj : j ∈ S) : P.real (E_j j)ᶜ ≤ ρ := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [hprob_compl (hE_j_meas j)]
    linarith [hsub _ (finrank_augmentedSingularSubspace A hj (lt_of_lt_of_le j.isLt hqd))]
  let E : Set X := {ω : X |
    ∀ (j : Fin q) (_ : r ≤ (j : ℕ)),
      ∀ x ∈ augmentedSingularSubspace A r j,
        α * ‖x‖ ^ 2 ≤ ‖(Ω ω).transpose.toEuclideanLin x‖ ^ 2}
  have hE_eq : E = ⋂ j ∈ S, E_j j := by ext ω; simp [E, E_j, S]
  have hE_meas : MeasurableSet E := by
    rw [hE_eq]; exact Finset.measurableSet_biInter S fun j _ ↦ hE_j_meas j
  have hE_compl_le : P.real Eᶜ ≤ ((q - r : ℕ) : ℝ) * ρ := by
    rw [hE_eq, Set.compl_iInter₂]
    calc P.real (⋃ j ∈ S, (E_j j)ᶜ)
        ≤ ∑ j ∈ S, P.real (E_j j)ᶜ := measureReal_biUnion_finset_le S _
      _ ≤ ∑ _j ∈ S, ρ := Finset.sum_le_sum fun j hj ↦ hE_j_compl j hj
      _ = ((q - r : ℕ) : ℝ) * ρ := by rw [Finset.sum_const, hS_card, nsmul_eq_mul]
  have hE_prob : 1 - ((q - r : ℕ) : ℝ) * ρ ≤ P.real E := by
    rw [hprob_compl hE_meas] at hE_compl_le; linarith
  exact rsvd_relative_error_of_augmented_injectivity A hrank hrq hΩ hisotropy
    hα0 hα1 (mul_nonneg (Nat.cast_nonneg _) hρ0) hqrρ hη0 hη1 hE_prob

end PositiveBounds

end Papers.arxiv_2604_10215
