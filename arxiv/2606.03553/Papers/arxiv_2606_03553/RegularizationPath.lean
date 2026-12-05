module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Vävinggren, Francis Bach,
   André M. H. Teixeira, Dave Zachariah, and Antônio H. Ribeiro, "A Robust Optimization
   Approach to Sparse Principal Component Analysis", arXiv:2606.03553 (v1),
   https://arxiv.org/abs/2606.03553.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied.
   See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2606_03553.InterpolationDuality
public import Papers.arxiv_2606_03553.Procrustes

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regularization Path Thresholds $\bar{\delta}$ and $\delta_{\max}$ (`arXiv:2606.03553v1`)

This module formalizes the regularization-path phase-transition thresholds of the empirical
Adversarial PCA risk $\widehat{\mathcal{R}}_\delta(\beta)$:
1. Exact interpolation-threshold characterizations via minimum-$\ell_\infty$-norm dual optimizers
   $\bar{\delta} = \frac{1}{n \|\hat{\nu}_*\|_\infty}$, unique-dual specialization, the boundary
   $X\alpha = 0$ ($\widehat{\beta} = 0$) regime, and a genuine-carrier counterexample showing that
   dual optimizers need not be unique under $1 \le n < d$ and full row rank.
2. Exact zero-solution threshold $\delta_{\max} = \frac{\|X^\top X \alpha\|_\infty}{\|X \alpha\|_1}$
   and singular-value simplification $\delta_{\max} = \sigma_j \frac{\|v_j\|_\infty}{\|u_j\|_1}$
   for positive singular values $\sigma_j > 0$, together with the ordering
   $\bar{\delta} \le \delta_{\max}$ and a concrete $3 \times 4$ intended-domain witness.

## Main declarations

* `exists_minNormDualOpt`, `minNormDualOpt`, `minNormDualOpt_spec`, `deltaBar`, `deltaBar_def`,
  `deltaBar_nonneg`, `isMinOn_advPCARisk_iff_exists_dualOpt`,
  `isMinOn_advPCARisk_iff_le_deltaBar`, `isMinOn_advPCARisk_iff_le_of_unique_dual`:
  minimum-$\ell_\infty$-norm dual optimizer, interpolation threshold $\bar{\delta}$, and exact
  interpolation-optimality characterizations for $X\alpha \ne 0$.
* `isMinOn_advPCARisk_zero_interpolator_of_mulVec_eq_zero`, `exists_zero_image_unbounded_delta`:
  boundary $X\alpha = 0$ ($\widehat{\beta} = 0$) regime where $0$ minimizes
  $\widehat{\mathcal{R}}_\delta$ for all $\delta \ge 0$.
* `prop4_nonunique_dual_counterexample`:
  full-row-rank $2 \times 3$ counterexample with unique nonzero primal interpolator and multiple
  dual optimizers of distinct $\ell_\infty$ norms.
* `deltaMax`, `deltaMax_def`, `deltaMax_nonneg`, `isMinOn_advPCARisk_zero_iff_mul_le`,
  `isMinOn_advPCARisk_zero_iff_ge_deltaMax`, `deltaMax_eq_of_fullSVD`,
  `isMinOn_advPCARisk_zero_svd_iff`, `deltaBar_le_deltaMax`,
  `exists_nontrivial_prop4_prop5_witness`:
  zero-solution threshold $\delta_{\max}$, singular-value simplification under $\sigma_j > 0$,
  threshold ordering $\bar{\delta} \le \delta_{\max}$, and $3 \times 4$ intended-domain witness.

## Source correspondence

Corresponds to `main_preprint.tex` (`arXiv:2606.03553v1`):
* Section 6 Proposition 4 and Appendix B.4 (L1076--1130, including the
  $\widehat{\beta} \ne 0$ step at L1101):
  `exists_minNormDualOpt`, `minNormDualOpt`, `deltaBar`, `isMinOn_advPCARisk_iff_exists_dualOpt`,
  `isMinOn_advPCARisk_iff_le_deltaBar`, `isMinOn_advPCARisk_iff_le_of_unique_dual`,
  `isMinOn_advPCARisk_zero_interpolator_of_mulVec_eq_zero`, `exists_zero_image_unbounded_delta`,
  `prop4_nonunique_dual_counterexample`.
* Section 6 Proposition 5 and Appendix B.5 (L1132--1204):
  `deltaMax`, `isMinOn_advPCARisk_zero_iff_mul_le`, `isMinOn_advPCARisk_zero_iff_ge_deltaMax`,
  `deltaMax_eq_of_fullSVD`, `isMinOn_advPCARisk_zero_svd_iff`, `deltaBar_le_deltaMax`,
  `exists_nontrivial_prop4_prop5_witness`.

## Formalization notes

See `README.md#formalization-notes`:
* Section 6 Proposition 4: when $n < d$ and $X$ has full row rank with
  $\|\alpha\|_2 = 1$ and $X\alpha \ne 0$, even when the minimum-$\ell_1$-norm primal interpolator
  $\widehat{\beta} \ne 0$ is unique, the dual maximizer $\hat{\nu}$ of
  $\max_{\|X^\top \nu\|_\infty \le 1} \nu^\top X\alpha$ need not be unique and different dual
  maximizers can have strictly different $\ell_\infty$ norms
  (`prop4_nonunique_dual_counterexample`). Defining $\bar{\delta}$ via a
  minimum-$\ell_\infty$-norm dual optimizer $\hat{\nu}_*$ under $X\alpha \ne 0$ yields the exact
  threshold equivalence (`isMinOn_advPCARisk_iff_le_deltaBar`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2606_03553

/-! ### 1. Minimum-norm dual optimizers and the interpolation threshold $\bar{\delta}$ -/

/-- **Existence of a minimum-$\ell_\infty$-norm dual optimizer.** For any matrix
`X : Matrix (Fin n) (Fin d) ℝ` and `α : Fin d → ℝ`, there exists `νStar : Fin n → ℝ`
minimizing `lInfVecNorm` over all dual optimizers `{ν | IsDualOpt X α ν}`. -/
theorem exists_minNormDualOpt {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (α : Fin d → ℝ) :
    ∃ νStar : Fin n → ℝ,
      IsDualOpt X α νStar ∧ ∀ ν : Fin n → ℝ, IsDualOpt X α ν →
        lInfVecNorm νStar ≤ lInfVecNorm ν := by
  obtain ⟨βHat, hβHat⟩ := exists_isMinL1Interpolator X α
  obtain ⟨ν₀, hν₀, _⟩ := strong_duality_l1Interpolator X α βHat hβHat
  let D : Set (Fin n → ℝ) := {ν | IsDualOpt X α ν ∧ lInfVecNorm ν ≤ lInfVecNorm ν₀}
  have hD_ne : D.Nonempty := ⟨ν₀, hν₀, le_rfl⟩
  have hD_closed : IsClosed D := by
    have hcontX : Continuous (fun ν : Fin n → ℝ ↦ Xᵀ *ᵥ ν) :=
      Continuous.matrix_mulVec continuous_const continuous_id
    have hopt_val : {ν : Fin n → ℝ | IsDualOpt X α ν} =
        {ν | lInfVecNorm (Xᵀ *ᵥ ν) ≤ 1} ∩ {ν | ν ⬝ᵥ (X *ᵥ α) = l1VecNorm βHat} := by
      ext ν
      refine ⟨fun h ↦ ⟨h.1, dotProduct_mulVec_eq_of_isDualOpt X α βHat ν hβHat h⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, fun ν' hν' ↦ h2.symm ▸
          weak_duality_l1Interpolator X α βHat ν' hβHat.1 hν'⟩⟩
    change IsClosed ({ν : Fin n → ℝ | IsDualOpt X α ν} ∩
      {ν : Fin n → ℝ | lInfVecNorm ν ≤ lInfVecNorm ν₀})
    rw [hopt_val]
    refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
    · simp_rw [lInfVecNorm_le_iff zero_le_one, Set.ofPred_forall]
      exact isClosed_iInter fun j ↦
        isClosed_le ((continuous_apply j).comp hcontX).abs continuous_const
    · exact isClosed_eq (by fun_prop : Continuous fun ν : Fin n → ℝ ↦
        ∑ i : Fin n, ν i * (X *ᵥ α) i) continuous_const
    · simp_rw [lInfVecNorm_le_iff (lInfVecNorm_nonneg ν₀), Set.ofPred_forall]
      exact isClosed_iInter fun i ↦
        isClosed_le (continuous_apply i).abs continuous_const
  have hD_sub : D ⊆ Set.univ.pi fun _ : Fin n ↦
      Set.Icc (-lInfVecNorm ν₀) (lInfVecNorm ν₀) :=
    fun ν hν i _ ↦ abs_le.mp ((abs_le_lInfVecNorm ν i).trans hν.2)
  have hD_comp : IsCompact D :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hD_closed hD_sub
  have hlInf_cont : Continuous (lInfVecNorm (m := n)) := by
    rw [show (lInfVecNorm (m := n)) = norm by ext ν; rw [lInfVecNorm_def, PiLp.norm_toLp]]
    exact continuous_norm
  obtain ⟨νStar, hνStar_mem, hνStar_min⟩ := hD_comp.exists_isMinOn hD_ne hlInf_cont.continuousOn
  refine ⟨νStar, hνStar_mem.1, fun ν hν ↦ ?_⟩
  by_cases hle : lInfVecNorm ν ≤ lInfVecNorm ν₀
  · exact hνStar_min ⟨hν, hle⟩
  · exact le_trans hνStar_mem.2 (le_of_not_ge hle)

/-- Canonical choice of a minimum-$\ell_\infty$-norm dual optimizer for `min_{Xα = Xβ} ‖β‖₁`. -/
noncomputable def minNormDualOpt {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (α : Fin d → ℝ) : Fin n → ℝ :=
  (exists_minNormDualOpt X α).choose

/-- Definitional specification of `minNormDualOpt`. -/
lemma minNormDualOpt_spec {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (α : Fin d → ℝ) :
    IsDualOpt X α (minNormDualOpt X α) ∧
      ∀ ν : Fin n → ℝ, IsDualOpt X α ν →
        lInfVecNorm (minNormDualOpt X α) ≤ lInfVecNorm ν :=
  (exists_minNormDualOpt X α).choose_spec

/-- Interpolation threshold $\bar{\delta} = \frac{1}{n \|\hat{\nu}_*\|_\infty}$ defined via a
minimum-$\ell_\infty$-norm dual optimizer $\hat{\nu}_*$ (`minNormDualOpt X α`). -/
def deltaBar {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (α : Fin d → ℝ) : ℝ :=
  (1 / (n : ℝ)) * (lInfVecNorm (minNormDualOpt X α))⁻¹

/-- Definitional equality for `deltaBar`. -/
lemma deltaBar_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (α : Fin d → ℝ) :
    deltaBar X α = (1 / (n : ℝ)) * (lInfVecNorm (minNormDualOpt X α))⁻¹ :=
  rfl

/-- Nonnegativity of `deltaBar`. -/
lemma deltaBar_nonneg {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (α : Fin d → ℝ) :
    0 ≤ deltaBar X α := by
  rw [deltaBar_def]
  exact mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg n))
    (inv_nonneg.mpr (lInfVecNorm_nonneg _))

private lemma nat_pos_of_mulVec_ne_zero {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ} {α : Fin d → ℝ}
    (hXα : X *ᵥ α ≠ 0) : 0 < n := by
  by_contra hn0
  have hn_eq : n = 0 := Nat.eq_zero_of_not_pos hn0
  subst hn_eq
  exact hXα (Subsingleton.elim _ _)

private lemma l1VecNorm_pos_of_ne_zero {m : ℕ} {v : Fin m → ℝ} (hv : v ≠ 0) :
    0 < l1VecNorm v := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  exact lt_of_lt_of_le (abs_pos.mpr hj)
    (Finset.single_le_sum (fun i _ ↦ abs_nonneg (v i)) (Finset.mem_univ j))

/-- **Exact dual-certificate characterization of interpolation optimality.** When `X *ᵥ α ≠ 0` and
`δ ≥ 0`, a minimum $\ell_1$-norm interpolator `βHat` globally minimizes `advPCARisk X α δ` if and
only if there exists a dual optimizer `νHat` with `(n : ℝ) * δ * lInfVecNorm νHat ≤ 1`. -/
theorem isMinOn_advPCARisk_iff_exists_dualOpt {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (α βHat : Fin d → ℝ) (hXα : X *ᵥ α ≠ 0) (hmin : IsMinL1Interpolator X α βHat)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    IsMinOn (advPCARisk X α δ) Set.univ βHat ↔
      ∃ νHat : Fin n → ℝ, IsDualOpt X α νHat ∧ (n : ℝ) * δ * lInfVecNorm νHat ≤ 1 := by
  have hn_real_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (nat_pos_of_mulVec_ne_zero hXα)
  have hβ_ne : βHat ≠ 0 := fun h0 ↦ hXα (by rw [← hmin.1, h0, Matrix.mulVec_zero])
  have hl1_pos : 0 < l1VecNorm βHat := l1VecNorm_pos_of_ne_zero hβ_ne
  rw [isMinOn_advPCARisk_iff X α hδ βHat, halfSubdiffAdvPCARisk_def]
  have hXdiff : X *ᵥ (βHat - α) = 0 := by rw [Matrix.mulVec_sub, hmin.1, sub_self]
  have hXdiff' : X *ᵥ (α - βHat) = 0 := by rw [Matrix.mulVec_sub, hmin.1, sub_self]
  simp only [Set.mem_ofPred_eq, hXdiff, hXdiff', Matrix.mulVec_zero, l1VecNorm_zero,
    mul_zero, zero_smul, add_zero]
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
    · obtain ⟨νHat, hνHat, _⟩ := strong_duality_l1Interpolator X α βHat hmin
      exact ⟨νHat, hνHat, by simp⟩
    · exact ⟨0, (mem_l1Subdiff_zero_iff 0).mpr (by rw [lInfVecNorm_le_iff zero_le_one]; simp),
        _, posSign_mem_l1Subdiff βHat, by simp⟩
  · constructor
    · rintro ⟨s, hs, z, hz, hw0⟩
      have hs_norm : lInfVecNorm s ≤ 1 := (mem_l1Subdiff_zero_iff s).mp hs
      have hcancel : Xᵀ *ᵥ s = ((n : ℝ) * δ) • z := by
        have hsmul : (δ * l1VecNorm βHat) • (Xᵀ *ᵥ s) =
            (δ * l1VecNorm βHat) • (((n : ℝ) * δ) • z) := by
          ext j
          have hj := congrFun hw0 j
          simp only [Pi.zero_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
          linarith
        exact smul_right_injective (Fin d → ℝ) (mul_pos hδ_pos hl1_pos).ne' hsmul
      let νHat : Fin n → ℝ := ((n : ℝ) * δ)⁻¹ • s
      have hnδ_pos : 0 < (n : ℝ) * δ := mul_pos hn_real_pos hδ_pos
      have hkkt : Xᵀ *ᵥ νHat = z := by
        rw [Matrix.mulVec_smul, hcancel, smul_smul, inv_mul_cancel₀ hnδ_pos.ne', one_smul]
      have hopt := isMinL1Interpolator_and_isDualOpt_of_subdiff X α βHat νHat hmin.1 (hkkt ▸ hz)
      refine ⟨νHat, hopt.2.1, ?_⟩
      have hlInf_ν : lInfVecNorm νHat ≤ ((n : ℝ) * δ)⁻¹ := by
        rw [lInfVecNorm_le_iff (inv_pos.mpr hnδ_pos).le]
        intro i
        change |((n : ℝ) * δ)⁻¹ * s i| ≤ ((n : ℝ) * δ)⁻¹
        rw [abs_mul, abs_of_pos (inv_pos.mpr hnδ_pos)]
        exact mul_le_of_le_one_right (inv_pos.mpr hnδ_pos).le
          ((abs_le_lInfVecNorm s i).trans hs_norm)
      exact (mul_le_mul_of_nonneg_left hlInf_ν hnδ_pos.le).trans_eq (mul_inv_cancel₀ hnδ_pos.ne')
    · rintro ⟨νHat, hνHat, hle1⟩
      have hkkt : Xᵀ *ᵥ νHat ∈ l1Subdiff βHat :=
        ((isMinL1Interpolator_and_isDualOpt_iff X α βHat νHat).mp ⟨hmin, hνHat⟩).2
      let s : Fin n → ℝ := ((n : ℝ) * δ) • νHat
      have hs_mem : s ∈ l1Subdiff (0 : Fin n → ℝ) := by
        rw [mem_l1Subdiff_zero_iff, lInfVecNorm_le_iff zero_le_one]
        intro i
        change |((n : ℝ) * δ) * νHat i| ≤ 1
        rw [abs_mul, abs_of_pos (mul_pos hn_real_pos hδ_pos)]
        exact (mul_le_mul_of_nonneg_left (abs_le_lInfVecNorm νHat i)
          (mul_pos hn_real_pos hδ_pos).le).trans hle1
      refine ⟨s, hs_mem, Xᵀ *ᵥ νHat, hkkt, ?_⟩
      ext j; simp [s, Matrix.mulVec_smul, smul_eq_mul]; ring

/-- **Exact interpolation-threshold equivalence.** When `X *ᵥ α ≠ 0` and `δ ≥ 0`, any minimum
$\ell_1$-norm interpolator `βHat` globally minimizes `advPCARisk X α δ` if and only if
`δ ≤ deltaBar X α`. -/
theorem isMinOn_advPCARisk_iff_le_deltaBar {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (α βHat : Fin d → ℝ) (hXα : X *ᵥ α ≠ 0) (hmin : IsMinL1Interpolator X α βHat)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    IsMinOn (advPCARisk X α δ) Set.univ βHat ↔ δ ≤ deltaBar X α := by
  have hn_real_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (nat_pos_of_mulVec_ne_zero hXα)
  have hβ_ne : βHat ≠ 0 := fun h0 ↦ hXα (by rw [← hmin.1, h0, Matrix.mulVec_zero])
  have hl1_pos : 0 < l1VecNorm βHat := l1VecNorm_pos_of_ne_zero hβ_ne
  obtain ⟨hνStar_opt, hνStar_min⟩ := minNormDualOpt_spec X α
  have hνStar_pos : 0 < lInfVecNorm (minNormDualOpt X α) := by
    by_contra hle0
    have h0 : minNormDualOpt X α = 0 :=
      (lInfVecNorm_eq_zero _).mp (le_antisymm (not_lt.mp hle0) (lInfVecNorm_nonneg _))
    have hdot := dotProduct_mulVec_eq_of_isDualOpt X α βHat (minNormDualOpt X α) hmin hνStar_opt
    rw [h0, zero_dotProduct] at hdot
    linarith
  rw [isMinOn_advPCARisk_iff_exists_dualOpt X α βHat hXα hmin hδ, deltaBar_def]
  have hden_pos : 0 < (n : ℝ) * lInfVecNorm (minNormDualOpt X α) := mul_pos hn_real_pos hνStar_pos
  have hinv_eq : 1 / ((n : ℝ) * lInfVecNorm (minNormDualOpt X α)) =
      (1 / (n : ℝ)) * (lInfVecNorm (minNormDualOpt X α))⁻¹ := by
    rw [one_div, one_div, mul_inv]
  constructor
  · rintro ⟨νHat, hνHat, hle1⟩
    have hle_star : (n : ℝ) * δ * lInfVecNorm (minNormDualOpt X α) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (hνStar_min νHat hνHat)
        (mul_nonneg hn_real_pos.le hδ)).trans hle1
    exact ((le_div_iff₀ hden_pos).mpr (by linarith)).trans_eq hinv_eq
  · intro hle_bar
    refine ⟨minNormDualOpt X α, hνStar_opt, ?_⟩
    have hmul := (le_div_iff₀ hden_pos).mp (hle_bar.trans_eq hinv_eq.symm)
    linarith

/-- **Unique-dual specialization of the interpolation threshold.** Whenever `νHat` is the unique
dual optimizer, `deltaBar X α` coincides with `(1 / (n : ℝ)) * (lInfVecNorm νHat)⁻¹` and
`IsMinOn (advPCARisk X α δ) Set.univ βHat` holds if and only if
`δ ≤ (1 / (n : ℝ)) * (lInfVecNorm νHat)⁻¹`. -/
theorem isMinOn_advPCARisk_iff_le_of_unique_dual {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (α βHat : Fin d → ℝ) (νHat : Fin n → ℝ) (hXα : X *ᵥ α ≠ 0)
    (hmin : IsMinL1Interpolator X α βHat) (_hνHat : IsDualOpt X α νHat)
    (huniq : ∀ ν : Fin n → ℝ, IsDualOpt X α ν → ν = νHat) {δ : ℝ} (hδ : 0 ≤ δ) :
    IsMinOn (advPCARisk X α δ) Set.univ βHat ↔
      δ ≤ (1 / (n : ℝ)) * (lInfVecNorm νHat)⁻¹ := by
  have hstar : minNormDualOpt X α = νHat := huniq _ (minNormDualOpt_spec X α).1
  rw [isMinOn_advPCARisk_iff_le_deltaBar X α βHat hXα hmin hδ, deltaBar_def, hstar]

/-- **Boundary `X *ᵥ α = 0` regime.** When `X *ᵥ α = 0`, `βHat = 0` is the unique minimum
$\ell_1$-norm interpolator and globally minimizes `advPCARisk X α δ` for all `δ ≥ 0`. -/
theorem isMinOn_advPCARisk_zero_interpolator_of_mulVec_eq_zero {n d : ℕ}
    (X : Matrix (Fin n) (Fin d) ℝ) (α : Fin d → ℝ) (hXα : X *ᵥ α = 0) :
    IsMinL1Interpolator X α 0 ∧
      (∀ β : Fin d → ℝ, IsMinL1Interpolator X α β → β = 0) ∧
      (∀ δ : ℝ, 0 ≤ δ → IsMinOn (advPCARisk X α δ) Set.univ 0) := by
  refine ⟨⟨by simp [hXα], fun β _ ↦ by rw [l1VecNorm_zero]; exact l1VecNorm_nonneg β⟩,
    fun β hβ ↦ ?_, fun δ _ ↦ isMinOn_univ_iff.mpr fun β ↦ ?_⟩
  · have hle := hβ.2 0 (by simp [hXα])
    rw [l1VecNorm_zero] at hle
    ext j
    rw [Pi.zero_apply, ← abs_eq_zero]
    exact le_antisymm
      (le_trans (Finset.single_le_sum (fun i _ ↦ abs_nonneg (β i)) (Finset.mem_univ j)) hle)
      (abs_nonneg _)
  · rw [advPCARisk_def, advPCARisk_def]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hXi : α ⬝ᵥ X i = 0 := by
      have hi := congrFun hXα i
      simp only [Matrix.mulVec, Pi.zero_apply] at hi
      rwa [dotProduct_comm]
    simp only [hXi, zero_dotProduct, sub_zero, abs_zero, l1VecNorm_zero, mul_zero, add_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact sq_nonneg _

private lemma rank_eq_of_transpose_mulVec_injective {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (hinj : Function.Injective (Matrix.mulVecLin Xᵀ)) : X.rank = n := by
  rw [← Matrix.rank_transpose]
  have hker : LinearMap.ker (Matrix.mulVecLin Xᵀ) = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  have hnull := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin Xᵀ)
  rw [hker, finrank_bot, add_zero, Module.finrank_fin_fun] at hnull
  simpa [Matrix.rank, Matrix.mulVecBilin] using hnull

private def counterexample2x3Matrix : Matrix (Fin 2) (Fin 3) ℝ :=
  ![![1, 1, 0], ![0, 1, 0]]

private lemma counterexample2x3Matrix_transpose_inj :
    Function.Injective (fun ν : Fin 2 → ℝ ↦ counterexample2x3Matrixᵀ *ᵥ ν) := by
  change Function.Injective (Matrix.mulVecLin counterexample2x3Matrixᵀ)
  rw [injective_iff_map_eq_zero]
  intro ν hν
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_transpose] at hν
  have h0 := congrFun hν 0
  have h1 := congrFun hν 1
  simp [counterexample2x3Matrix, Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h0 h1
  ext i; fin_cases i <;> simp <;> linarith

private lemma counterexample2x3Matrix_rank : counterexample2x3Matrix.rank = 2 :=
  rank_eq_of_transpose_mulVec_injective counterexample2x3Matrix
    counterexample2x3Matrix_transpose_inj

/-- **Genuine-carrier counterexample to dual-optimizer uniqueness.** With `n = 2 < 3 = d`,
`X : Matrix (Fin 2) (Fin 3) ℝ` of full row rank `2` (so `ν ↦ Xᵀ *ᵥ ν` is injective), and unit
vector `α = ![1, 0, 0]` satisfying `X *ᵥ α ≠ 0`, `βHat = ![1, 0, 0] ≠ 0` is the unique minimum
$\ell_1$-norm interpolator, yet the dual maximizer is non-unique: `νHat = ![1, -2]` is dual optimal
with `lInfVecNorm νHat = 2` (giving `(1 / 2) * (lInfVecNorm νHat)⁻¹ = 1 / 4`), while `βHat` still
globally minimizes `advPCARisk X α (3 / 8)` at `δ = 3 / 8 > 1 / 4` (certified by the minimum-norm
dual maximizer `νStar = ![1, 0]` with `lInfVecNorm νStar = 1`). -/
theorem prop4_nonunique_dual_counterexample :
    ∃ (X : Matrix (Fin 2) (Fin 3) ℝ) (α βHat : Fin 3 → ℝ) (νHat νStar : Fin 2 → ℝ),
      X.rank = 2 ∧ Function.Injective (fun ν : Fin 2 → ℝ ↦ Xᵀ *ᵥ ν) ∧
      l2VecNormSq α = 1 ∧ X *ᵥ α ≠ 0 ∧ βHat ≠ 0 ∧ IsMinL1Interpolator X α βHat ∧
      (∀ β : Fin 3 → ℝ, IsMinL1Interpolator X α β → β = βHat) ∧
      IsDualOpt X α νHat ∧ IsDualOpt X α νStar ∧ νHat ≠ νStar ∧
      lInfVecNorm νHat = 2 ∧ lInfVecNorm νStar = 1 ∧
      (1 / (2 : ℝ)) * (lInfVecNorm νHat)⁻¹ < (3 / 8 : ℝ) ∧
      IsMinOn (advPCARisk X α (3 / 8)) Set.univ βHat := by
  let X : Matrix (Fin 2) (Fin 3) ℝ := counterexample2x3Matrix
  let α : Fin 3 → ℝ := ![1, 0, 0]
  let νHat : Fin 2 → ℝ := ![1, -2]
  let νStar : Fin 2 → ℝ := ![1, 0]
  have hα_norm : l2VecNormSq α = 1 := by rw [l2VecNormSq_def, Fin.sum_univ_three]; simp [α]
  have hXα : X *ᵥ α ≠ 0 := fun h0 ↦ by
    simpa [X, counterexample2x3Matrix, α, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
      congrFun h0 0
  have hα_ne : α ≠ 0 := fun h0 ↦ by simpa [α] using congrFun h0 0
  have hprimal : IsMinL1Interpolator X α α := by
    refine ⟨rfl, fun β hβ ↦ ?_⟩
    have h0 : β 0 + β 1 = 1 := by
      simpa [X, counterexample2x3Matrix, α, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
        congrFun hβ 0
    rw [l1VecNorm_def, l1VecNorm_def, Fin.sum_univ_three, Fin.sum_univ_three]
    have hl1_α : |α 0| + |α 1| + |α 2| = 1 := by simp [α]
    linarith [abs_add_le (β 0) (β 1), show |β 0 + β 1| = 1 by rw [h0]; norm_num, abs_nonneg (β 2)]
  have hprimal_uniq : ∀ β : Fin 3 → ℝ, IsMinL1Interpolator X α β → β = α := by
    intro β hβ
    have hb1 : β 1 = 0 := by
      simpa [X, counterexample2x3Matrix, α, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
        congrFun hβ.1 1
    have hb0 : β 0 = 1 := by
      have h0 : β 0 + β 1 = 1 := by
        simpa [X, counterexample2x3Matrix, α, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
          congrFun hβ.1 0
      linarith
    have hle : l1VecNorm β ≤ l1VecNorm α := hβ.2 α rfl
    rw [l1VecNorm_def, l1VecNorm_def, Fin.sum_univ_three, Fin.sum_univ_three] at hle
    simp [α, hb0, hb1] at hle
    ext j; fin_cases j <;> simp [α, hb0, hb1, hle]
  have hXa : X *ᵥ α = ![1, 0] := by
    ext i; fin_cases i <;>
      simp [X, counterexample2x3Matrix, α, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hdual_of : ∀ μ : Fin 2 → ℝ, lInfVecNorm (Xᵀ *ᵥ μ) ≤ 1 → μ 0 = 1 → IsDualOpt X α μ := by
    refine fun μ hμ hμ0 ↦ ⟨hμ, fun ν hν ↦ ?_⟩
    have h0' := (lInfVecNorm_le_iff zero_le_one).mp hν 0
    rw [Matrix.mulVec_transpose] at h0'
    have h0 : |ν 0| ≤ 1 :=
      by simpa [X, counterexample2x3Matrix, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using h0'
    rw [hXa, dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two]
    simpa [hμ0] using (le_abs_self (ν 0)).trans h0
  have hdual_hat : IsDualOpt X α νHat := hdual_of νHat
    ((lInfVecNorm_le_iff zero_le_one).mpr fun j ↦ by
      rw [Matrix.mulVec_transpose]
      fin_cases j <;>
        norm_num [X, counterexample2x3Matrix, νHat, Matrix.vecMul, dotProduct, Fin.sum_univ_two])
    rfl
  have hdual_star : IsDualOpt X α νStar := hdual_of νStar
    ((lInfVecNorm_le_iff zero_le_one).mpr fun j ↦ by
      rw [Matrix.mulVec_transpose]
      fin_cases j <;>
        simp [X, counterexample2x3Matrix, νStar, Matrix.vecMul, dotProduct, Fin.sum_univ_two]) rfl
  have hne : νHat ≠ νStar := fun h ↦ by simpa [νHat, νStar] using congrFun h 1
  have hlInf_hat : lInfVecNorm νHat = 2 := by
    refine le_antisymm ((lInfVecNorm_le_iff (by norm_num)).mpr fun i ↦ ?_)
      (by simpa [νHat] using abs_le_lInfVecNorm νHat 1)
    fin_cases i <;> simp [νHat]
  have hlInf_star : lInfVecNorm νStar = 1 := by
    refine le_antisymm ((lInfVecNorm_le_iff zero_le_one).mpr fun i ↦ ?_)
      (by simpa [νStar] using abs_le_lInfVecNorm νStar 0)
    fin_cases i <;> simp [νStar]
  have hmin_risk : IsMinOn (advPCARisk X α (3 / 8)) Set.univ α :=
    (isMinOn_advPCARisk_iff_exists_dualOpt X α α hXα hprimal (by norm_num)).mpr
      ⟨νStar, hdual_star, by rw [hlInf_star]; norm_num⟩
  exact ⟨X, α, α, νHat, νStar, counterexample2x3Matrix_rank,
    counterexample2x3Matrix_transpose_inj, hα_norm, hXα, hα_ne, hprimal, hprimal_uniq,
    hdual_hat, hdual_star, hne, hlInf_hat, hlInf_star, by rw [hlInf_hat]; norm_num, hmin_risk⟩

/-- **Explicit witness for the boundary `X *ᵥ α = 0` (`βHat = 0`) regime.** With full-row-rank
`X : Matrix (Fin 2) (Fin 3) ℝ` (`X.rank = 2`) and unit kernel vector `α = ![0, 0, 1]`,
`X *ᵥ α = 0`, so `βHat = 0` is the unique minimum $\ell_1$-norm interpolator and globally minimizes
`advPCARisk X α δ` for all `δ ≥ 0` (in particular at `δ = 1`), whereas `νHat = ![1, 0]` is dual
optimal with `(1 / 2) * (lInfVecNorm νHat)⁻¹ = 1 / 2 < 1`. -/
theorem exists_zero_image_unbounded_delta :
    ∃ (X : Matrix (Fin 2) (Fin 3) ℝ) (α : Fin 3 → ℝ) (νHat : Fin 2 → ℝ),
      X.rank = 2 ∧ l2VecNormSq α = 1 ∧ X *ᵥ α = 0 ∧
      IsMinL1Interpolator X α 0 ∧ IsDualOpt X α νHat ∧
      (1 / (2 : ℝ)) * (lInfVecNorm νHat)⁻¹ < 1 ∧ IsMinOn (advPCARisk X α 1) Set.univ 0 := by
  let X : Matrix (Fin 2) (Fin 3) ℝ := counterexample2x3Matrix
  let α : Fin 3 → ℝ := ![0, 0, 1]
  let νHat : Fin 2 → ℝ := ![1, 0]
  have hα_norm : l2VecNormSq α = 1 := by rw [l2VecNormSq_def, Fin.sum_univ_three]; simp [α]
  have hXα0 : X *ᵥ α = 0 := by
    ext i; fin_cases i <;>
      simp [X, counterexample2x3Matrix, α, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hdual : IsDualOpt X α νHat := by
    refine ⟨(lInfVecNorm_le_iff zero_le_one).mpr fun j ↦ ?_, fun ν _ ↦ by simp [hXα0]⟩
    rw [Matrix.mulVec_transpose]
    fin_cases j <;>
      simp [X, counterexample2x3Matrix, νHat, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hlInf : lInfVecNorm νHat = 1 := by
    refine le_antisymm ((lInfVecNorm_le_iff zero_le_one).mpr fun i ↦ ?_)
      (by simpa [νHat] using abs_le_lInfVecNorm νHat 0)
    fin_cases i <;> simp [νHat]
  have h0 := isMinOn_advPCARisk_zero_interpolator_of_mulVec_eq_zero X α hXα0
  exact ⟨X, α, νHat, counterexample2x3Matrix_rank, hα_norm, hXα0, h0.1, hdual,
    by rw [hlInf]; norm_num, h0.2.2 1 zero_le_one⟩

/-! ### 2. Zero-solution threshold $\delta_{\max}$, SVD simplification, and path ordering -/

/-- Zero-solution regularization threshold $\delta_{\max} = \frac{\|X^\top X \alpha\|_\infty}
{\|X \alpha\|_1}$. -/
def deltaMax {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (α : Fin d → ℝ) : ℝ :=
  lInfVecNorm (Xᵀ *ᵥ (X *ᵥ α)) / l1VecNorm (X *ᵥ α)

/-- Definitional equality for `deltaMax`. -/
lemma deltaMax_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (α : Fin d → ℝ) :
    deltaMax X α = lInfVecNorm (Xᵀ *ᵥ (X *ᵥ α)) / l1VecNorm (X *ᵥ α) :=
  rfl

/-- Nonnegativity of `deltaMax`. -/
lemma deltaMax_nonneg {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (α : Fin d → ℝ) :
    0 ≤ deltaMax X α :=
  div_nonneg (lInfVecNorm_nonneg _) (l1VecNorm_nonneg _)

/-- **Zero-solution optimality in product form.** For any matrix `X`, vector `α`, and `δ ≥ 0`,
`β = 0` globally minimizes `advPCARisk X α δ` if and only if
`lInfVecNorm (Xᵀ *ᵥ (X *ᵥ α)) ≤ δ * l1VecNorm (X *ᵥ α)`. -/
theorem isMinOn_advPCARisk_zero_iff_mul_le {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (α : Fin d → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    IsMinOn (advPCARisk X α δ) Set.univ 0 ↔
      lInfVecNorm (Xᵀ *ᵥ (X *ᵥ α)) ≤ δ * l1VecNorm (X *ᵥ α) := by
  rw [isMinOn_advPCARisk_iff X α hδ 0, halfSubdiffAdvPCARisk_def]
  have hXsub0 : X *ᵥ (0 - α) = -(X *ᵥ α) := by rw [zero_sub, Matrix.mulVec_neg]
  simp only [Set.mem_ofPred_eq, hXsub0, Matrix.mulVec_neg, l1VecNorm_neg,
    l1VecNorm_zero, mul_zero, zero_smul, sub_zero, add_zero]
  constructor
  · rintro ⟨_, _, z, hz, hw0⟩
    have hz_norm : lInfVecNorm z ≤ 1 := (mem_l1Subdiff_zero_iff z).mp hz
    have heq : Xᵀ *ᵥ (X *ᵥ α) = (δ * l1VecNorm (X *ᵥ α)) • z := by
      ext j
      have hj := congrFun hw0 j
      simp only [Pi.zero_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
      linarith
    rw [lInfVecNorm_le_iff (mul_nonneg hδ (l1VecNorm_nonneg _))]
    intro j
    rw [heq, Pi.smul_apply, smul_eq_mul, abs_mul,
      abs_of_nonneg (mul_nonneg hδ (l1VecNorm_nonneg _))]
    exact mul_le_of_le_one_right (mul_nonneg hδ (l1VecNorm_nonneg _))
      ((abs_le_lInfVecNorm z j).trans hz_norm)
  · intro hle
    by_cases hzero : δ * l1VecNorm (X *ᵥ α) = 0
    · have hnorm0 : lInfVecNorm (Xᵀ *ᵥ (X *ᵥ α)) = 0 :=
        le_antisymm (hle.trans hzero.le) (lInfVecNorm_nonneg _)
      have hvec0 : Xᵀ *ᵥ (X *ᵥ α) = 0 := (lInfVecNorm_eq_zero _).mp hnorm0
      refine ⟨_, posSign_mem_l1Subdiff (X *ᵥ α), 0,
        (mem_l1Subdiff_zero_iff 0).mpr (by rw [lInfVecNorm_le_iff zero_le_one]; simp), ?_⟩
      simp [hvec0]
    · have hpos : 0 < δ * l1VecNorm (X *ᵥ α) :=
        lt_of_le_of_ne (mul_nonneg hδ (l1VecNorm_nonneg _)) (Ne.symm hzero)
      let z : Fin d → ℝ := (δ * l1VecNorm (X *ᵥ α))⁻¹ • (Xᵀ *ᵥ (X *ᵥ α))
      have hz_mem : z ∈ l1Subdiff (0 : Fin d → ℝ) := by
        rw [mem_l1Subdiff_zero_iff, lInfVecNorm_le_iff zero_le_one]
        intro j
        change |(δ * l1VecNorm (X *ᵥ α))⁻¹ * (Xᵀ *ᵥ (X *ᵥ α)) j| ≤ 1
        rw [abs_mul, abs_of_pos (inv_pos.mpr hpos)]
        exact (inv_mul_le_iff₀ hpos).mpr
          (((abs_le_lInfVecNorm (Xᵀ *ᵥ (X *ᵥ α)) j).trans hle).trans_eq (mul_one _).symm)
      refine ⟨_, posSign_mem_l1Subdiff (X *ᵥ α), z, hz_mem, ?_⟩
      ext j
      rw [Pi.zero_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      change 0 = -((Xᵀ *ᵥ (X *ᵥ α)) j) +
        δ * l1VecNorm (X *ᵥ α) * ((δ * l1VecNorm (X *ᵥ α))⁻¹ * (Xᵀ *ᵥ (X *ᵥ α)) j)
      have hδ0 : δ ≠ 0 := left_ne_zero_of_mul hzero
      have hl10 : l1VecNorm (X *ᵥ α) ≠ 0 := right_ne_zero_of_mul hzero
      field_simp [hδ0, hl10]; ring

/-- **Zero-solution threshold in ratio form.** Whenever `X *ᵥ α ≠ 0` and `δ ≥ 0`, `β = 0` globally
minimizes `advPCARisk X α δ` if and only if `deltaMax X α ≤ δ`. -/
theorem isMinOn_advPCARisk_zero_iff_ge_deltaMax {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (α : Fin d → ℝ) (hXα : X *ᵥ α ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ) :
    IsMinOn (advPCARisk X α δ) Set.univ 0 ↔ deltaMax X α ≤ δ := by
  rw [isMinOn_advPCARisk_zero_iff_mul_le X α hδ, deltaMax_def,
    div_le_iff₀ (l1VecNorm_pos_of_ne_zero hXα)]

/-- **Singular-value simplification of $\delta_{\max}$.** If `D : Matrix.FullSVD n d` is a full
singular value decomposition of `X` and `v` is the `j`-th right singular vector with positive
singular value `0 < D.s j` and left singular vector `u`, then `0 < l1VecNorm u`, `X *ᵥ v ≠ 0`, and
`deltaMax X v = D.s j * (lInfVecNorm v / l1VecNorm u)`. -/
theorem deltaMax_eq_of_fullSVD {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    {D : Matrix.FullSVD n d} (hD : D.IsFullSVD X) (j : Fin (min n d)) (hσ : 0 < D.s j) :
    let v : Fin d → ℝ := fun c ↦ D.V c (j.castLE (min_le_right n d))
    let u : Fin n → ℝ := fun r ↦ D.U r (j.castLE (min_le_left n d))
    0 < l1VecNorm u ∧ X *ᵥ v ≠ 0 ∧
      deltaMax X v = D.s j * (lInfVecNorm v / l1VecNorm u) := by
  intro v u
  have hthin := hD.toOrderedThinSVD.1
  have hv_col : (fun c ↦ D.toThin.V c j) = v := by ext c; simp [v]
  have hu_col : (fun r ↦ D.toThin.U r j) = u := by ext r; simp [u]
  have hu_dot : u ⬝ᵥ u = 1 := by simpa [hu_col] using hthin.dotProduct_col_U j j
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu_dot
  have hl1_u_pos : 0 < l1VecNorm u := l1VecNorm_pos_of_ne_zero hu_ne
  have hXv : X *ᵥ v = D.s j • u := by simpa [hv_col, hu_col] using hthin.mulVec_col_V j
  have hXv_ne : X *ᵥ v ≠ 0 := by rw [hXv]; exact smul_ne_zero hσ.ne' hu_ne
  have hXtXv : Xᵀ *ᵥ (X *ᵥ v) = (D.s j ^ 2) • v := by
    rw [Matrix.mulVec_mulVec]
    simpa [hv_col, hu_col] using hthin.transpose_mul_self_mulVec_col_V j
  have hl1_Xv : l1VecNorm (X *ᵥ v) = D.s j * l1VecNorm u := by
    simp only [l1VecNorm_def, hXv, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hσ,
      ← Finset.mul_sum]
  have hlInf_XtXv : lInfVecNorm (Xᵀ *ᵥ (X *ᵥ v)) = D.s j ^ 2 * lInfVecNorm v := by
    have hσ2 : 0 < D.s j ^ 2 := sq_pos_of_pos hσ
    refine le_antisymm ?_ ?_
    · rw [lInfVecNorm_le_iff (mul_nonneg hσ2.le (lInfVecNorm_nonneg v))]
      intro c
      rw [hXtXv, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hσ2]
      exact mul_le_mul_of_nonneg_left (abs_le_lInfVecNorm v c) hσ2.le
    · rw [← le_div_iff₀' hσ2, lInfVecNorm_le_iff (div_nonneg (lInfVecNorm_nonneg _) hσ2.le)]
      intro c
      rw [le_div_iff₀' hσ2, ← abs_of_pos hσ2, ← abs_mul]
      simpa [hXtXv, Pi.smul_apply, smul_eq_mul] using abs_le_lInfVecNorm (Xᵀ *ᵥ (X *ᵥ v)) c
  refine ⟨hl1_u_pos, hXv_ne, ?_⟩
  rw [deltaMax_def, hlInf_XtXv, hl1_Xv, sq, mul_assoc, mul_div_mul_left _ _ hσ.ne', mul_div_assoc]

/-- **Zero-solution optimality at a principal component via singular values.** For a full singular
value decomposition `D` of `X`, singular index `j` with `0 < D.s j`, and `0 ≤ δ`, `0` globally
minimizes `advPCARisk X v δ` if and only if `D.s j * (lInfVecNorm v / l1VecNorm u) ≤ δ`. -/
theorem isMinOn_advPCARisk_zero_svd_iff {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    {D : Matrix.FullSVD n d} (hD : D.IsFullSVD X) (j : Fin (min n d)) (hσ : 0 < D.s j)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    let v : Fin d → ℝ := fun c ↦ D.V c (j.castLE (min_le_right n d))
    let u : Fin n → ℝ := fun r ↦ D.U r (j.castLE (min_le_left n d))
    IsMinOn (advPCARisk X v δ) Set.univ 0 ↔
      D.s j * (lInfVecNorm v / l1VecNorm u) ≤ δ := by
  intro v u
  obtain ⟨_, hXv, hmax⟩ := deltaMax_eq_of_fullSVD X hD j hσ
  rw [isMinOn_advPCARisk_zero_iff_ge_deltaMax X v hXv hδ, hmax]

/-- **Ordering of the regularization path thresholds.** Whenever `X *ᵥ α ≠ 0`,
`deltaBar X α ≤ deltaMax X α`. -/
theorem deltaBar_le_deltaMax {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (α : Fin d → ℝ)
    (hXα : X *ᵥ α ≠ 0) : deltaBar X α ≤ deltaMax X α := by
  have hn_real_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (nat_pos_of_mulVec_ne_zero hXα)
  have hl1_pos : 0 < l1VecNorm (X *ᵥ α) := l1VecNorm_pos_of_ne_zero hXα
  obtain ⟨βHat, hβHat⟩ := exists_isMinL1Interpolator X α
  have hβ_ne : βHat ≠ 0 := fun h0 ↦ hXα (by rw [← hβHat.1, h0, Matrix.mulVec_zero])
  have hl1_βHat_pos : 0 < l1VecNorm βHat := l1VecNorm_pos_of_ne_zero hβ_ne
  obtain ⟨hνStar_opt, _⟩ := minNormDualOpt_spec X α
  have hνStar_pos : 0 < lInfVecNorm (minNormDualOpt X α) := by
    by_contra hle0
    have h0 : minNormDualOpt X α = 0 :=
      (lInfVecNorm_eq_zero _).mp (le_antisymm (not_lt.mp hle0) (lInfVecNorm_nonneg _))
    have hdot := dotProduct_mulVec_eq_of_isDualOpt X α βHat (minNormDualOpt X α) hβHat hνStar_opt
    rw [h0, zero_dotProduct] at hdot
    linarith
  have hdot_hat : l1VecNorm βHat ≤ lInfVecNorm (minNormDualOpt X α) * l1VecNorm (X *ᵥ α) := by
    rw [← dotProduct_mulVec_eq_of_isDualOpt X α βHat (minNormDualOpt X α) hβHat hνStar_opt]
    exact dotProduct_le_lInfVecNorm_mul_l1VecNorm (minNormDualOpt X α) (X *ᵥ α)
  have hl1_sq_le : l1VecNorm (X *ᵥ α) ^ 2 ≤ (n : ℝ) * l2VecNormSq (X *ᵥ α) := by
    rw [l1VecNorm_def, l2VecNormSq_def]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun _ : Fin n ↦ (1 : ℝ)) (fun i : Fin n ↦ |(X *ᵥ α) i|)
    simpa [sq_abs, mul_comm] using hcs
  have hXtX_pos : 0 < lInfVecNorm (Xᵀ *ᵥ (X *ᵥ α)) := by
    by_contra hle0
    have h0 : Xᵀ *ᵥ (X *ᵥ α) = 0 :=
      (lInfVecNorm_eq_zero _).mp (le_antisymm (not_lt.mp hle0) (lInfVecNorm_nonneg _))
    have hl2_0 : l2VecNormSq (X *ᵥ α) = 0 := by
      rw [l2VecNormSq_eq_dotProduct, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        h0, zero_dotProduct]
    refine hXα (funext fun i ↦ sq_eq_zero_iff.mp (le_antisymm ?_ (sq_nonneg _)))
    exact (Finset.single_le_sum (fun k _ ↦ sq_nonneg ((X *ᵥ α) k))
      (Finset.mem_univ i)).trans hl2_0.le
  have hl2_le_dual : l2VecNormSq (X *ᵥ α) ≤
      lInfVecNorm (Xᵀ *ᵥ (X *ᵥ α)) * l1VecNorm βHat := by
    let ν : Fin n → ℝ := (lInfVecNorm (Xᵀ *ᵥ (X *ᵥ α)))⁻¹ • (X *ᵥ α)
    have hν_feas : lInfVecNorm (Xᵀ *ᵥ ν) ≤ 1 := by
      rw [lInfVecNorm_le_iff zero_le_one]
      intro j
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
        abs_of_pos (inv_pos.mpr hXtX_pos)]
      exact (inv_mul_le_iff₀ hXtX_pos).mpr
        ((abs_le_lInfVecNorm (Xᵀ *ᵥ (X *ᵥ α)) j).trans_eq (mul_one _).symm)
    have hweak := weak_duality_l1Interpolator X α βHat ν hβHat.1 hν_feas
    have hdot_ν : ν ⬝ᵥ (X *ᵥ α) = (lInfVecNorm (Xᵀ *ᵥ (X *ᵥ α)))⁻¹ * l2VecNormSq (X *ᵥ α) := by
      dsimp only [ν]; rw [smul_dotProduct, smul_eq_mul, l2VecNormSq_eq_dotProduct]
    rwa [hdot_ν, inv_mul_le_iff₀ hXtX_pos] at hweak
  rw [deltaBar_def, deltaMax_def]
  have h1 : (1 / (n : ℝ)) * (lInfVecNorm (minNormDualOpt X α))⁻¹ ≤
      l1VecNorm (X *ᵥ α) / ((n : ℝ) * l1VecNorm βHat) := by
    rw [one_div, ← mul_inv, ← one_div,
      div_le_div_iff₀ (mul_pos hn_real_pos hνStar_pos) (mul_pos hn_real_pos hl1_βHat_pos)]
    nlinarith
  have h2 : l1VecNorm (X *ᵥ α) / ((n : ℝ) * l1VecNorm βHat) ≤
      l2VecNormSq (X *ᵥ α) / (l1VecNorm βHat * l1VecNorm (X *ᵥ α)) := by
    rw [div_le_div_iff₀ (mul_pos hn_real_pos hl1_βHat_pos) (mul_pos hl1_βHat_pos hl1_pos)]
    nlinarith
  have h3 : l2VecNormSq (X *ᵥ α) / (l1VecNorm βHat * l1VecNorm (X *ᵥ α)) ≤
      lInfVecNorm (Xᵀ *ᵥ (X *ᵥ α)) / l1VecNorm (X *ᵥ α) := by
    rw [div_le_div_iff₀ (mul_pos hl1_βHat_pos hl1_pos) hl1_pos]
    nlinarith
  exact h1.trans (h2.trans h3)

/-- **Non-degenerate `3 × 4` intended-domain witness for both phase-transition thresholds.**
Exhibits a full-row-rank matrix `X : Matrix (Fin 3) (Fin 4) ℝ` (`X.rank = 3`), unit vector
`α = ![2 / 3, 2 / 3, 1 / 3, 0]` with `X *ᵥ α ≠ 0`, minimum $\ell_1$-norm interpolator `βHat = α`,
unique dual optimizer `νHat = ![1, 1, 1]` (`deltaBar X α = 1 / 3`), and `deltaMax X α = 2 / 5`
(`deltaBar X α < deltaMax X α`), verifying interpolation optimality at `δ = 1 / 4` and
zero-solution optimality at `δ = 1`. -/
theorem exists_nontrivial_prop4_prop5_witness :
    ∃ (X : Matrix (Fin 3) (Fin 4) ℝ) (α βHat : Fin 4 → ℝ) (νHat : Fin 3 → ℝ),
      X.rank = 3 ∧ l2VecNormSq α = 1 ∧ X *ᵥ α ≠ 0 ∧
      IsMinL1Interpolator X α βHat ∧ IsDualOpt X α νHat ∧
      (∀ ν : Fin 3 → ℝ, IsDualOpt X α ν → ν = νHat) ∧
      deltaBar X α = 1 / 3 ∧ deltaMax X α = 2 / 5 ∧
      IsMinOn (advPCARisk X α (1 / 4)) Set.univ βHat ∧
      IsMinOn (advPCARisk X α 1) Set.univ 0 := by
  let X : Matrix (Fin 3) (Fin 4) ℝ := Matrix.of fun i j ↦
    if (i : ℕ) = (j : ℕ) then 1
    else if (i : ℕ) = 0 ∧ (j : ℕ) = 3 then 1 else 0
  let α : Fin 4 → ℝ := ![2 / 3, 2 / 3, 1 / 3, 0]
  let νHat : Fin 3 → ℝ := fun _ ↦ 1
  have hT_inj : Function.Injective (fun ν : Fin 3 → ℝ ↦ Xᵀ *ᵥ ν) := by
    change Function.Injective (Matrix.mulVecLin Xᵀ)
    rw [injective_iff_map_eq_zero]
    intro ν hν; rw [Matrix.mulVecLin_apply, Matrix.mulVec_transpose] at hν
    ext i
    have hi := congrFun hν ⟨i.1, Nat.lt_succ_of_lt i.2⟩
    fin_cases i <;> simpa [X, Matrix.vecMul, dotProduct, Fin.sum_univ_three] using hi
  have hrank : X.rank = 3 := rank_eq_of_transpose_mulVec_injective X hT_inj
  have hα_norm : l2VecNormSq α = 1 := by
    rw [l2VecNormSq_def, Fin.sum_univ_four]
    simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
  have hXα : X *ᵥ α ≠ 0 := fun h0 ↦ by
    simpa [X, α, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun h0 0
  have hprimal : IsMinL1Interpolator X α α := by
    refine ⟨rfl, fun β hβ ↦ ?_⟩
    have h0 : β 0 + β 3 = 2 / 3 := by
      simpa [X, α, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun hβ 0
    have h1 : β 1 = 2 / 3 := by
      simpa [X, α, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun hβ 1
    have h2 : β 2 = 1 / 3 := by
      simpa [X, α, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun hβ 2
    rw [l1VecNorm_def, l1VecNorm_def, Fin.sum_univ_four, Fin.sum_univ_four]
    have hl1_α : |α 0| + |α 1| + |α 2| + |α 3| = 5 / 3 := by
      simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
    linarith [abs_add_le (β 0) (β 3), show |β 0 + β 3| = 2 / 3 by rw [h0]; norm_num,
      show |β 1| = 2 / 3 by rw [h1]; norm_num, show |β 2| = 1 / 3 by rw [h2]; norm_num]
  have hXt_apply : ∀ (ν : Fin 3 → ℝ) (j : Fin 4),
      (Xᵀ *ᵥ ν) j =
        if (j : ℕ) = 3 then ν 0
        else if (j : ℕ) = 0 then ν 0 else if (j : ℕ) = 1 then ν 1 else ν 2 := by
    intro ν j; rw [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_three]; fin_cases j <;> simp [X]
  have hXa_apply : X *ᵥ α = ![2 / 3, 2 / 3, 1 / 3] := by
    ext i; rw [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_four]; fin_cases i <;> simp [X, α]
  have hcoord_le : ∀ ν : Fin 3 → ℝ, lInfVecNorm (Xᵀ *ᵥ ν) ≤ 1 →
      ν 0 ≤ 1 ∧ ν 1 ≤ 1 ∧ ν 2 ≤ 1 := fun ν hν ↦ by
    have hfeas := (lInfVecNorm_le_iff zero_le_one).mp hν
    exact ⟨(le_abs_self _).trans (by simpa [hXt_apply] using hfeas 0),
      (le_abs_self _).trans (by simpa [hXt_apply] using hfeas 1),
      (le_abs_self _).trans (by simpa [hXt_apply] using hfeas 2)⟩
  have hdual : IsDualOpt X α νHat := by
    refine ⟨(lInfVecNorm_le_iff zero_le_one).mpr fun j ↦ ?_, fun ν hν ↦ ?_⟩
    · rw [hXt_apply]; fin_cases j <;> simp [νHat]
    · obtain ⟨hle0, hle1, hle2⟩ := hcoord_le ν hν
      rw [hXa_apply, dotProduct, dotProduct, Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [νHat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
  have huniq : ∀ ν : Fin 3 → ℝ, IsDualOpt X α ν → ν = νHat := by
    intro ν hν
    obtain ⟨hle0, hle1, hle2⟩ := hcoord_le ν hν.1
    have hopt := dotProduct_mulVec_eq_of_isDualOpt X α α ν hprimal hν
    rw [l1VecNorm_def, Fin.sum_univ_four, hXa_apply, dotProduct, Fin.sum_univ_three] at hopt
    simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hopt
    norm_num at hopt
    ext i; fin_cases i <;> simp [νHat] <;> linarith
  have hlInf_νHat : lInfVecNorm νHat = 1 := by
    refine le_antisymm ((lInfVecNorm_le_iff zero_le_one).mpr fun i ↦ ?_)
      (by simpa [νHat] using abs_le_lInfVecNorm νHat 0)
    fin_cases i <;> simp [νHat]
  have hbar : deltaBar X α = 1 / 3 := by
    rw [deltaBar_def, huniq _ (minNormDualOpt_spec X α).1, hlInf_νHat]; norm_num
  have hmax : deltaMax X α = 2 / 5 := by
    have hXtXa : Xᵀ *ᵥ (X *ᵥ α) = ![2 / 3, 2 / 3, 1 / 3, 2 / 3] := by
      ext j; rw [hXt_apply, hXa_apply]; fin_cases j <;> norm_num
    have hXtX : lInfVecNorm (Xᵀ *ᵥ (X *ᵥ α)) = 2 / 3 := by
      rw [hXtXa]
      refine le_antisymm ((lInfVecNorm_le_iff (by norm_num)).mpr fun j ↦ ?_) ?_
      · fin_cases j <;> simp <;> norm_num
      · have h0 := abs_le_lInfVecNorm (![2 / 3, 2 / 3, 1 / 3, 2 / 3] : Fin 4 → ℝ) 0
        have h0_eq : |(![2 / 3, 2 / 3, 1 / 3, 2 / 3] : Fin 4 → ℝ) 0| = 2 / 3 := by norm_num
        exact h0_eq.symm.trans_le h0
    have hl1X : l1VecNorm (X *ᵥ α) = 5 / 3 := by
      rw [l1VecNorm_def, hXa_apply, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
    rw [deltaMax_def, hXtX, hl1X]; norm_num
  have hmin1 : IsMinOn (advPCARisk X α (1 / 4)) Set.univ α := by
    rw [isMinOn_advPCARisk_iff_le_deltaBar X α α hXα hprimal (by norm_num), hbar]; norm_num
  have hmin2 : IsMinOn (advPCARisk X α 1) Set.univ 0 := by
    rw [isMinOn_advPCARisk_zero_iff_ge_deltaMax X α hXα zero_le_one, hmax]; norm_num
  exact ⟨X, α, α, νHat, hrank, hα_norm, hXα, hprimal, hdual, huniq, hbar, hmax, hmin1, hmin2⟩

end Papers.arxiv_2606_03553

end
