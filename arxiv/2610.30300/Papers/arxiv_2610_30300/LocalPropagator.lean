module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel P. Langlois, Akwum Onwunta,
   Jérôme Darbon, "Continuous-time analysis and algorithms for linear and convex quadratic
   programs via exactly solvable differential inclusions", arXiv:2610.30300,
   https://arxiv.org/abs/2610.30300. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import Papers.arxiv_2610_30300.Defs
public import Papers.arxiv_2610_30300.NNLSDirection

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Local Descent, Active-Set Evolution Rule, and Matrix Exponential Propagator

Formalization of the local descent properties, active-set persistence lemma, projected evolution
rule, and matrix-exponential propagator calculus from Section 3 of
Gabriel P. Langlois, Akwum Onwunta, and Jérôme Darbon, *"Continuous-time analysis and algorithms
for linear and convex quadratic programs via exactly solvable differential inclusions"*
(`arXiv:2610.30300`).

## Main declarations

- **Descent properties**: `deltaPlus`, `deltaPlus_def`,
  `deltaPlus_pos`, `prop_descent_direction`.
- **Active-set persistence and evolution rule**: `deltaJ`,
  `deltaJ_def`, `deltaJ_pos`, `deltaStar`, `deltaStar_def`, `deltaStar_pos`, `lem_active_set`,
  `prop_evolution_rule`.
- **Matrix exponential propagator**: `expNegNullProjQ`,
  `expNegNullProjQ_def`, `expNegNullProjQ_zero`, `intExpNegNullProjQ`, `intExpNegNullProjQ_def`,
  `intExpNegNullProjQ_zero`, `candidateCurve`, `candidateCurve_def`, `candidateCurve_zero`,
  `continuous_expNegNullProjQ`, `hasDerivAt_expNegNullProjQ`, `hasDerivAt_expNegNullProjQ_right`,
  `hasDerivAt_intExpNegNullProjQ`, `continuous_intExpNegNullProjQ`, `hasDerivAt_candidateCurve`,
  `continuous_candidateCurve`, `expNegNullProjQ_sub_one`, `hasSum_expNegNullProjQ`,
  `mulVec_expNegNullProjQ_eq_zero`, `mulVec_intExpNegNullProjQ_eq_zero`,
  `mulVec_candidateCurve_eq_b`, `expNegNullProjQ_slowDirection_eq_neg_nullProj_quadGrad`.

## Source correspondence

Read against `sections/3_main-results_I.tex`
(`arXiv:2610.30300`, lines 1–180):
- `\label{eq:delta_plus}`, `\label{prop:descent_direction}`: `deltaPlus`, `deltaPlus_pos`,
  `prop_descent_direction`.
- `\label{eq:delta_J}`,
  `\label{eq:evolution_rule}`: `deltaJ`, `deltaStar`, `deltaStar_pos`, `lem_active_set`,
  `prop_evolution_rule`.
- `\label{eq:int_mexp}`–`\label{eq:active_rows_invariant}`: `expNegNullProjQ`,
  `intExpNegNullProjQ`, `candidateCurve`, `hasDerivAt_expNegNullProjQ`,
  `hasDerivAt_intExpNegNullProjQ`, `hasDerivAt_candidateCurve`, `expNegNullProjQ_sub_one`,
  `mulVec_expNegNullProjQ_eq_zero`, `mulVec_intExpNegNullProjQ_eq_zero`,
  `mulVec_candidateCurve_eq_b`, `expNegNullProjQ_slowDirection_eq_neg_nullProj_quadGrad`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2610_30300

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped BigOperators ENNReal Matrix NNReal Pointwise RealInnerProductSpace Topology

/-! ### Private helpers -/

private lemma cont_toLp_fun {α : Type*} : Continuous (fun v : α → ℝ ↦ WithLp.toLp 2 v) := by
  simpa using PiLp.continuous_toLp 2 (fun _ : α ↦ ℝ)

private noncomputable def mulVecMatCLM {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) where
  toLinearMap :=
    { toFun := fun M ↦ M.toEuclideanLin v
      map_add' := fun M N ↦ by apply WithLp.ofLp_injective 2; simp
      map_smul' := fun r M ↦ by apply WithLp.ofLp_injective 2; simp }
  cont := by
    refine cont_toLp_fun.comp (continuous_pi fun i ↦ ?_)
    change Continuous fun M : Matrix (Fin n) (Fin n) ℝ ↦ ∑ j : Fin n, M i j * v.ofLp j
    exact continuous_finsetSum _ fun j _ ↦ (continuous_apply_apply i j).mul continuous_const

private lemma mulVecMatCLM_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (M : Matrix (Fin n) (Fin n) ℝ) :
    mulVecMatCLM v M = M.toEuclideanLin v := rfl

/-! ### Section 3.1.1: Descent Properties -/

section DescentProperties
variable {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
  {c x₀ : EuclideanSpace ℝ (Fin n)}

/-- Maximum descent step `Δ₊(x₀) = min(Δ_feas(x₀), 2 ‖d(x₀)‖² / ⟪d(x₀), Q d(x₀)⟫)` along
`slowDirection`. -/
def deltaPlus (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c x₀ : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  min (deltaFeas Q A b c x₀)
    (ENNReal.ofReal (2 * ‖slowDirection Q A b c x₀‖ ^ 2) /
      ENNReal.ofReal ⟪slowDirection Q A b c x₀, Q.toEuclideanLin (slowDirection Q A b c x₀)⟫_ℝ)

/-- Definitional expansion of `deltaPlus`. -/
theorem deltaPlus_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c x₀ : EuclideanSpace ℝ (Fin n)) :
    deltaPlus Q A b c x₀ =
      min (deltaFeas Q A b c x₀)
        (ENNReal.ofReal (2 * ‖slowDirection Q A b c x₀‖ ^ 2) /
          ENNReal.ofReal
            ⟪slowDirection Q A b c x₀, Q.toEuclideanLin (slowDirection Q A b c x₀)⟫_ℝ) := by
  rw [deltaPlus]

/-- When `x₀ ∈ C` and `d(x₀) ≠ 0`, `0 < deltaPlus Q A b c x₀`. -/
theorem deltaPlus_pos (hx₀ : x₀ ∈ qpPolyhedron A b) (hd : slowDirection Q A b c x₀ ≠ 0) :
    0 < deltaPlus Q A b c x₀ := by
  rw [deltaPlus_def, lt_min_iff]
  have hnum : 0 < ENNReal.ofReal (2 * ‖slowDirection Q A b c x₀‖ ^ 2) :=
    ENNReal.ofReal_pos.mpr (mul_pos two_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hd)))
  exact ⟨deltaFeas_pos hx₀, ENNReal.div_pos hnum.ne' ENNReal.ofReal_ne_top⟩

/-- Ray descent along `slowDirection`: for SPSD `Q`, feasible `x₀ ∈ C`, nonzero `d(x₀) ≠ 0`, and
`0 < Δ` with `ENNReal.ofReal Δ < deltaPlus Q A b c x₀`, the ray point `x₀ + Δ • d(x₀)` stays in
`C` and strictly decreases `quadFun` and `qpPotential`. -/
theorem prop_descent_direction (hQ : Q.PosSemidef) (hx₀ : x₀ ∈ qpPolyhedron A b)
    (hd : slowDirection Q A b c x₀ ≠ 0) {Δ : ℝ} (hΔ_pos : 0 < Δ)
    (hΔ_lt : ENNReal.ofReal Δ < deltaPlus Q A b c x₀) :
    x₀ + Δ • slowDirection Q A b c x₀ ∈ qpPolyhedron A b ∧
      quadFun Q c (x₀ + Δ • slowDirection Q A b c x₀) < quadFun Q c x₀ ∧
      qpPotential Q A b c (x₀ + Δ • slowDirection Q A b c x₀) < qpPotential Q A b c x₀ := by
  rw [deltaPlus_def, lt_min_iff] at hΔ_lt
  have hmem : x₀ + Δ • slowDirection Q A b c x₀ ∈ qpPolyhedron A b :=
    (add_smul_mem_qpPolyhedron_iff_le_deltaFeas hx₀ hΔ_pos.le).mpr hΔ_lt.1.le
  set d := slowDirection Q A b c x₀
  have hd_sq : 0 < ‖d‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hd)
  have hquad_eq := quadFun_along_slowDirection (Q := Q) (A := A) (b := b) (c := c)
    (isSymm_of_posSemidef hQ) hx₀ Δ
  have hq_nonneg : 0 ≤ ⟪d, Q.toEuclideanLin d⟫_ℝ := inner_toEuclideanLin_nonneg hQ d
  have hlt_quad : quadFun Q c (x₀ + Δ • d) < quadFun Q c x₀ := by
    rw [hquad_eq]
    rcases hq_nonneg.eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero, add_zero]; linarith [mul_pos hΔ_pos hd_sq]
    · have hdiv_lt : ENNReal.ofReal Δ <
          ENNReal.ofReal (2 * ‖d‖ ^ 2 / ⟪d, Q.toEuclideanLin d⟫_ℝ) := by
        rw [ENNReal.ofReal_div_of_pos hpos]; exact hΔ_lt.2
      have hreal_lt : Δ < 2 * ‖d‖ ^ 2 / ⟪d, Q.toEuclideanLin d⟫_ℝ :=
        (ENNReal.ofReal_lt_ofReal_iff (div_pos (mul_pos two_pos hd_sq) hpos)).mp hdiv_lt
      have hmul : Δ * ⟪d, Q.toEuclideanLin d⟫_ℝ < 2 * ‖d‖ ^ 2 := (lt_div_iff₀ hpos).mp hreal_lt
      have hneg : (Δ / 2) * (Δ * ⟪d, Q.toEuclideanLin d⟫_ℝ - 2 * ‖d‖ ^ 2) < 0 :=
        mul_neg_of_pos_of_neg (half_pos hΔ_pos) (sub_neg.mpr hmul)
      linarith
  refine ⟨hmem, hlt_quad, ?_⟩
  rw [qpPotential_of_mem c hmem, qpPotential_of_mem c hx₀]
  exact EReal.coe_lt_coe_iff.mpr hlt_quad

end DescentProperties

/-! ### Section 3.1.2: Active-Set Persistence and Evolution Rule -/

section EvolutionRule
variable {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
  {c x₀ : EuclideanSpace ℝ (Fin n)} {p₀ : Fin m → ℝ}

/-- Active-set persistence step bound `Δ_J(x₀, p₀)` along `x₀ + Δ • d(x₀)`. -/
def deltaJ (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c x₀ : EuclideanSpace ℝ (Fin n)) (p₀ : Fin m → ℝ) : ℝ≥0∞ :=
  let J := activeSet p₀
  let rate : J → ℝ :=
    ((submatrixRows A J * (submatrixRows A J)ᵀ)⁻¹ * submatrixRows A J) *ᵥ
      (Q.toEuclideanLin (slowDirection Q A b c x₀)).ofLp
  (Finset.univ : Finset J).inf fun j ↦
    ENNReal.ofReal (p₀ j.1) / ENNReal.ofReal (max 0 (rate j))

/-- Definitional expansion of `deltaJ`. -/
theorem deltaJ_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c x₀ : EuclideanSpace ℝ (Fin n)) (p₀ : Fin m → ℝ) :
    deltaJ Q A b c x₀ p₀ =
      (Finset.univ : Finset (activeSet p₀)).inf (fun j ↦
        ENNReal.ofReal (p₀ j.1) / ENNReal.ofReal (max 0
          ((((submatrixRows A (activeSet p₀) * (submatrixRows A (activeSet p₀))ᵀ)⁻¹ *
            submatrixRows A (activeSet p₀)) *ᵥ
              (Q.toEuclideanLin (slowDirection Q A b c x₀)).ofLp) j))) := by
  rw [deltaJ]

/-- `0 < deltaJ Q A b c x₀ p₀` unconditionally. -/
theorem deltaJ_pos (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c x₀ : EuclideanSpace ℝ (Fin n)) (p₀ : Fin m → ℝ) :
    0 < deltaJ Q A b c x₀ p₀ := by
  rw [deltaJ_def, Finset.lt_inf_iff]
  · intro j _
    exact ENNReal.div_pos (ENNReal.ofReal_pos.mpr (mem_activeSet_iff.mp j.2)).ne'
      ENNReal.ofReal_ne_top
  · exact ENNReal.zero_lt_top

/-- Combined ray breakpoint `Δ_*(x₀, p₀) = min(Δ_feas(x₀), Δ_J(x₀, p₀))`. -/
def deltaStar (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c x₀ : EuclideanSpace ℝ (Fin n)) (p₀ : Fin m → ℝ) : ℝ≥0∞ :=
  min (deltaFeas Q A b c x₀) (deltaJ Q A b c x₀ p₀)

/-- Definitional expansion of `deltaStar`. -/
theorem deltaStar_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c x₀ : EuclideanSpace ℝ (Fin n)) (p₀ : Fin m → ℝ) :
    deltaStar Q A b c x₀ p₀ = min (deltaFeas Q A b c x₀) (deltaJ Q A b c x₀ p₀) := by
  rw [deltaStar]

/-- Positivity of `deltaStar` at any feasible `x₀ ∈ C`. -/
theorem deltaStar_pos (hx₀ : x₀ ∈ qpPolyhedron A b) (p₀ : Fin m → ℝ) :
    0 < deltaStar Q A b c x₀ p₀ := by
  rw [deltaStar_def, lt_min_iff]
  exact ⟨deltaFeas_pos hx₀, deltaJ_pos Q A b c x₀ p₀⟩

/-- Active-set persistence along the descent ray: under `(LI)` and `(SCC)` at `x₀ ∈ C`, for every
`0 ≤ Δ` with `ENNReal.ofReal Δ < deltaStar Q A b c x₀ p₀`, `x₀ + Δ • d(x₀) ∈ C`, for `0 < Δ` its
equicorrelation set equals `activeSet p₀`, and every NNLS solution `pΔ` at `x₀ + Δ • d(x₀)` (and
in particular there is a unique one) satisfies `activeSet pΔ = activeSet p₀`. -/
theorem lem_active_set (hx₀ : x₀ ∈ qpPolyhedron A b) (hp₀ : IsLINNLSSolution Q A b c x₀ p₀)
    (hscc : SatisfiesSCC Q A b c x₀ p₀) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hΔ_lt : ENNReal.ofReal Δ < deltaStar Q A b c x₀ p₀) :
    let xΔ := x₀ + Δ • slowDirection Q A b c x₀
    xΔ ∈ qpPolyhedron A b ∧
      (0 < Δ → equicorrelationSet A b xΔ = activeSet p₀) ∧
      ∃! pΔ : Fin m → ℝ, IsNNLSSolution Q A b c xΔ pΔ ∧
        ∀ q, IsNNLSSolution Q A b c xΔ q → activeSet q = activeSet p₀ := by
  intro xΔ
  rw [deltaStar_def, lt_min_iff] at hΔ_lt
  obtain ⟨hΔ_feas, hΔ_J⟩ := hΔ_lt
  have hxΔ_mem : xΔ ∈ qpPolyhedron A b :=
    (add_smul_mem_qpPolyhedron_iff_le_deltaFeas hx₀ hΔ).mpr hΔ_feas.le
  obtain ⟨hp₀_sol, hp₀_li⟩ := isLINNLSSolution_iff.mp hp₀
  have hp₀_feas : IsNNLSFeasible A b x₀ p₀ := (isNNLSSolution_iff.mp hp₀_sol).1
  have hp₀_nonneg : ∀ i, 0 ≤ p₀ i := (isNNLSFeasible_iff.mp hp₀_feas).1
  rw [satisfiesSCC_iff] at hscc
  set J := activeSet p₀
  set d := slowDirection Q A b c x₀
  have hE_pos : 0 < Δ → equicorrelationSet A b xΔ = J := fun hΔ_pos ↦ by
    ext i
    rw [mem_equicorrelationSet_iff]
    change (A *ᵥ (x₀ + Δ • d).ofLp) i = b i ↔ i ∈ J
    rw [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    refine ⟨fun heq ↦ ?_, fun hiJ ↦ ?_⟩
    · by_contra hiJ
      by_cases hiE : i ∈ equicorrelationSet A b x₀
      · have hAx := mem_equicorrelationSet_iff.mp hiE
        have hAd := hscc i (Finset.mem_sdiff.mpr ⟨hiE, hiJ⟩)
        linarith [mul_neg_of_pos_of_neg hΔ_pos hAd]
      · have hlt := lt_b_of_lt_deltaFeas hx₀ hΔ hΔ_feas hiE
        rw [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hlt
        exact hlt.ne heq
    · have hiE := activeSet_subset_equicorrelationSet hp₀_feas hiJ
      rw [mem_equicorrelationSet_iff.mp hiE, nnls_kkt_active_zero hx₀ hp₀_sol hiJ, mul_zero,
        add_zero]
  let rate : J → ℝ :=
    ((submatrixRows A J * (submatrixRows A J)ᵀ)⁻¹ * submatrixRows A J) *ᵥ
      (Q.toEuclideanLin d).ofLp
  let pCand : Fin m → ℝ := fun i ↦ if hi : i ∈ J then p₀ i - Δ * rate ⟨i, hi⟩ else 0
  have hpCand_pos : ∀ j : J, 0 < pCand j.1 := fun j ↦ by
    simp only [pCand, j.2, ↓reduceDIte]
    rcases le_or_gt (rate j) 0 with hr | hr
    · linarith [mem_activeSet_iff.mp j.2, mul_nonpos_of_nonneg_of_nonpos hΔ hr]
    · have hj_lt := lt_of_lt_of_le hΔ_J (Finset.inf_le (Finset.mem_univ j))
      change ENNReal.ofReal Δ < ENNReal.ofReal (p₀ j.1) / ENNReal.ofReal (max 0 (rate j)) at hj_lt
      rw [max_eq_right hr.le, ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.ofReal_pos.mpr hr).ne')
        (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul hΔ,
        ENNReal.ofReal_lt_ofReal_iff (mem_activeSet_iff.mp j.2)] at hj_lt
      linarith
  have hpCand_act : activeSet pCand = J := by
    ext i; rw [mem_activeSet_iff]
    by_cases hi : i ∈ J
    · simpa [hi] using hpCand_pos ⟨i, hi⟩
    · simp [pCand, hi]
  have hpCand_feas : IsNNLSFeasible A b xΔ pCand := by
    rw [isNNLSFeasible_iff]
    refine ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩
    · by_cases hiJ : i ∈ J
      · exact (hpCand_pos ⟨i, hiJ⟩).le
      · simp [pCand, hiJ]
    · by_cases hiJ : i ∈ J
      · exfalso; apply hi
        rcases hΔ.eq_or_lt with rfl | hΔ_pos
        · simpa [xΔ] using activeSet_subset_equicorrelationSet hp₀_feas hiJ
        · rw [hE_pos hΔ_pos]; exact hiJ
      · simp [pCand, hiJ]
  have hpCand_ls : (fun j : J ↦ pCand j.1) = lsMultiplier Q A c xΔ J := by
    have hgrad_xΔ : (quadGrad Q c xΔ).ofLp =
        (quadGrad Q c x₀).ofLp + Δ • (Q.toEuclideanLin d).ofLp := by
      rw [quadGrad_add_smul, WithLp.ofLp_add, WithLp.ofLp_smul]
    ext j
    simp only [pCand, j.2, ↓reduceDIte, lsMultiplier_def, hgrad_xΔ, Matrix.mulVec_add,
      Matrix.mulVec_smul, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hj_ls := nnls_explicit_formula hx₀ hp₀ j
    rw [lsMultiplier_def, Pi.neg_apply] at hj_ls
    rw [hj_ls]; dsimp only [rate]; ring
  have hpCand_sol : IsNNLSSolution Q A b c xΔ pCand := by
    rw [isNNLSSolution_iff_kkt hxΔ_mem]
    have hproj_eq : -Aᵀ.toEuclideanLin (WithLp.toLp 2 pCand) - quadGrad Q c xΔ =
        -(nullProj A J).toEuclideanLin (quadGrad Q c xΔ) := by
      have hT : Aᵀ.toEuclideanLin (WithLp.toLp 2 pCand) =
          (submatrixRows A J)ᵀ.toEuclideanLin (WithLp.toLp 2 (lsMultiplier Q A c xΔ J)) := by
        rw [transpose_toEuclideanLin_eq_submatrixRows A J pCand (fun i hi ↦ by simp [pCand, hi]),
          ← hpCand_ls]
      have hdecomp := neg_quadGrad_eq_neg_nullProj_add_lsMultiplier hp₀_li Q c xΔ
      rw [← hT] at hdecomp
      calc -Aᵀ.toEuclideanLin (WithLp.toLp 2 pCand) - quadGrad Q c xΔ
          = -quadGrad Q c xΔ - Aᵀ.toEuclideanLin (WithLp.toLp 2 pCand) := by abel
        _ = -(nullProj A J).toEuclideanLin (quadGrad Q c xΔ) := by rw [hdecomp]; abel
    have hker_J : ∀ i ∈ J,
        (A *ᵥ (-Aᵀ.toEuclideanLin (WithLp.toLp 2 pCand) - quadGrad Q c xΔ).ofLp) i = 0 := by
      intro i hi
      rw [hproj_eq, WithLp.ofLp_neg, Matrix.mulVec_neg, Pi.neg_apply,
        mulVec_nullProj_apply_of_mem hi, neg_zero]
    refine ⟨hpCand_feas, fun i hiE ↦ ?_, fun i ↦ ?_⟩
    · rcases hΔ.eq_or_lt with rfl | hΔ_pos
      · have hcand_eq : pCand = p₀ := by
          ext k; by_cases hk : k ∈ J
          · simp [pCand, hk]
          · simp [pCand, hk, eq_zero_of_notMem_activeSet hp₀_nonneg hk]
        rw [hcand_eq, show xΔ = x₀ by simp [xΔ], ← slowDirection_eq_of_isNNLSSolution hx₀ hp₀_sol]
        exact nnls_kkt_primal hx₀ i (by simpa [xΔ] using hiE)
      · rw [hE_pos hΔ_pos] at hiE; exact (hker_J i hiE).le
    · by_cases hiJ : i ∈ J
      · rw [hker_J i hiJ, mul_zero]
      · simp [pCand, hiJ]
  have hscc_xΔ : SatisfiesSCC Q A b c xΔ pCand := by
    rw [satisfiesSCC_iff, hpCand_act]
    rcases hΔ.eq_or_lt with rfl | hΔ_pos
    · simpa [xΔ] using hscc
    · rw [hE_pos hΔ_pos, Finset.sdiff_self]; intro i hi; exact absurd hi (Finset.notMem_empty _)
  have hpCand_li : IsLINNLSSolution Q A b c xΔ pCand :=
    isLINNLSSolution_iff.mpr ⟨hpCand_sol, hpCand_act ▸ hp₀_li⟩
  refine ⟨hxΔ_mem, hE_pos, ⟨pCand, ⟨hpCand_sol, fun q hq ↦ ?_⟩, fun q hq ↦ ?_⟩⟩
  · rw [eq_of_isNNLSSolution_of_satisfiesSCC hxΔ_mem hpCand_li hscc_xΔ hq, hpCand_act]
  · exact eq_of_isNNLSSolution_of_satisfiesSCC hxΔ_mem hpCand_li hscc_xΔ hq.1

/-- Local projected evolution rule: under `(LI)` and `(SCC)` at `x₀ ∈ C`, for every `0 ≤ Δ`
with `ENNReal.ofReal Δ < deltaStar Q A b c x₀ p₀`,
`d(x₀ + Δ • d(x₀)) = (I - Δ • P^⊥_{J(x₀)} Q) d(x₀)`. -/
theorem prop_evolution_rule (hx₀ : x₀ ∈ qpPolyhedron A b) (hp₀ : IsLINNLSSolution Q A b c x₀ p₀)
    (hscc : SatisfiesSCC Q A b c x₀ p₀) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hΔ_lt : ENNReal.ofReal Δ < deltaStar Q A b c x₀ p₀) :
    slowDirection Q A b c (x₀ + Δ • slowDirection Q A b c x₀) =
      ((1 : Matrix (Fin n) (Fin n) ℝ) -
        Δ • (nullProj A (activeSet p₀) * Q)).toEuclideanLin (slowDirection Q A b c x₀) := by
  obtain ⟨hxΔ, -, ⟨pΔ, ⟨hpΔ_sol, hpΔ_act⟩, _⟩⟩ := lem_active_set hx₀ hp₀ hscc hΔ hΔ_lt
  have hact_eq : activeSet pΔ = activeSet p₀ := hpΔ_act pΔ hpΔ_sol
  have hpΔ_li : IsLINNLSSolution Q A b c (x₀ + Δ • slowDirection Q A b c x₀) pΔ :=
    isLINNLSSolution_iff.mpr ⟨hpΔ_sol, hact_eq ▸ (isLINNLSSolution_iff.mp hp₀).2⟩
  rw [slowDirection_eq_neg_nullProj_quadGrad hxΔ hpΔ_li, hact_eq, quadGrad_add_smul, map_add,
    map_smul, neg_add, ← slowDirection_eq_neg_nullProj_quadGrad hx₀ hp₀]
  apply WithLp.ofLp_injective 2
  simp [Matrix.mulVec_mulVec, sub_eq_add_neg]

end EvolutionRule

/-! ### Section 3.2: Matrix Exponential Propagator -/

section Propagator
variable {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
  {c x₀ : EuclideanSpace ℝ (Fin n)} {p₀ : Fin m → ℝ}

/-- Matrix exponential propagator `exp(-τ P^⊥_K Q)` for any index subset `K : Finset (Fin m)`. -/
def expNegNullProjQ (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (K : Finset (Fin m)) (τ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  NormedSpace.exp (-τ • (nullProj A K * Q))

/-- Definitional expansion of `expNegNullProjQ`. -/
theorem expNegNullProjQ_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (K : Finset (Fin m)) (τ : ℝ) :
    expNegNullProjQ Q A K τ = NormedSpace.exp (-τ • (nullProj A K * Q)) := by
  rw [expNegNullProjQ]

/-- Evaluation of `expNegNullProjQ` at `τ = 0`. -/
@[simp] theorem expNegNullProjQ_zero (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (K : Finset (Fin m)) :
    expNegNullProjQ Q A K 0 = 1 := by
  simp [expNegNullProjQ_def]

/-- Integrated propagator `M_K(τ) = ∫₀^τ exp(-s P^⊥_K Q) ds`. -/
def intExpNegNullProjQ (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (K : Finset (Fin m)) (τ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.matrixIntervalIntegral (expNegNullProjQ Q A K) 0 τ

/-- Definitional expansion of `intExpNegNullProjQ` as an entrywise `matrixIntervalIntegral`. -/
theorem intExpNegNullProjQ_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (K : Finset (Fin m)) (τ : ℝ) :
    intExpNegNullProjQ Q A K τ =
      Matrix.matrixIntervalIntegral (expNegNullProjQ Q A K) 0 τ := by
  rw [intExpNegNullProjQ]

/-- Evaluation of `intExpNegNullProjQ` at `τ = 0`. -/
@[simp] theorem intExpNegNullProjQ_zero (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (K : Finset (Fin m)) :
    intExpNegNullProjQ Q A K 0 = 0 := by
  simp [intExpNegNullProjQ_def]

/-- Candidate curve `x₀ + M_K(τ) d(x₀)` parameterized by `K : Finset (Fin m)`. -/
def candidateCurve (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c x₀ : EuclideanSpace ℝ (Fin n)) (K : Finset (Fin m)) (τ : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  x₀ + (intExpNegNullProjQ Q A K τ).toEuclideanLin (slowDirection Q A b c x₀)

/-- Definitional expansion of `candidateCurve`. -/
theorem candidateCurve_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c x₀ : EuclideanSpace ℝ (Fin n)) (K : Finset (Fin m)) (τ : ℝ) :
    candidateCurve Q A b c x₀ K τ =
      x₀ + (intExpNegNullProjQ Q A K τ).toEuclideanLin (slowDirection Q A b c x₀) := by
  rw [candidateCurve]

/-- Evaluation of `candidateCurve` at `τ = 0`. -/
@[simp] theorem candidateCurve_zero (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c x₀ : EuclideanSpace ℝ (Fin n))
    (K : Finset (Fin m)) :
    candidateCurve Q A b c x₀ K 0 = x₀ := by
  simp [candidateCurve_def]

/-- Continuity of the matrix exponential propagator `τ ↦ exp(-τ P^⊥_K Q)`. -/
theorem continuous_expNegNullProjQ (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (K : Finset (Fin m)) :
    Continuous (expNegNullProjQ Q A K) :=
  (Matrix.continuous_exp_smul (-(nullProj A K * Q))).congr fun s ↦ by
    rw [expNegNullProjQ_def, smul_neg, neg_smul]

/-- Left-factor derivative `d/dτ exp(-τ P^⊥_K Q) = -(P^⊥_K Q) exp(-τ P^⊥_K Q)`. -/
theorem hasDerivAt_expNegNullProjQ (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (K : Finset (Fin m)) (τ : ℝ) :
    HasDerivAt (expNegNullProjQ Q A K)
      (-(nullProj A K * Q) * expNegNullProjQ Q A K τ) τ := by
  have hd := Matrix.hasDerivAt_exp_smul_left (-(nullProj A K * Q)) τ
  have heq : (fun s : ℝ ↦ NormedSpace.exp (s • (-(nullProj A K * Q)))) =
      expNegNullProjQ Q A K :=
    funext fun s ↦ by rw [expNegNullProjQ_def, smul_neg, neg_smul]
  have hval : NormedSpace.exp (τ • (-(nullProj A K * Q))) = expNegNullProjQ Q A K τ := by
    rw [expNegNullProjQ_def, smul_neg, neg_smul]
  rwa [heq, hval] at hd

/-- Right-factor derivative `d/dτ exp(-τ P^⊥_K Q) = -exp(-τ P^⊥_K Q) (P^⊥_K Q)`. -/
theorem hasDerivAt_expNegNullProjQ_right (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (K : Finset (Fin m)) (τ : ℝ) :
    HasDerivAt (expNegNullProjQ Q A K)
      (-expNegNullProjQ Q A K τ * (nullProj A K * Q)) τ := by
  have hd := Matrix.hasDerivAt_exp_smul (-(nullProj A K * Q)) τ
  have heq : (fun s : ℝ ↦ NormedSpace.exp (s • (-(nullProj A K * Q)))) =
      expNegNullProjQ Q A K :=
    funext fun s ↦ by rw [expNegNullProjQ_def, smul_neg, neg_smul]
  have hval : NormedSpace.exp (τ • (-(nullProj A K * Q))) = expNegNullProjQ Q A K τ := by
    rw [expNegNullProjQ_def, smul_neg, neg_smul]
  rwa [heq, hval, mul_neg, ← neg_mul] at hd

/-- Derivative of the integrated propagator `d/dτ M_K(τ) = exp(-τ P^⊥_K Q)`. -/
theorem hasDerivAt_intExpNegNullProjQ (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (K : Finset (Fin m)) (τ : ℝ) :
    HasDerivAt (intExpNegNullProjQ Q A K) (expNegNullProjQ Q A K τ) τ := by
  have hcont := continuous_expNegNullProjQ Q A K
  have hcomp : ∀ i j : Fin n,
      HasDerivAt (fun s ↦ intExpNegNullProjQ Q A K s i j) (expNegNullProjQ Q A K τ i j) τ :=
    fun i j ↦ by
      have hcij : Continuous fun s ↦ expNegNullProjQ Q A K s i j :=
        (continuous_apply_apply i j).comp hcont
      simpa only [intExpNegNullProjQ_def, Matrix.matrixIntervalIntegral_apply] using
        intervalIntegral.integral_hasDerivAt_right (hcij.intervalIntegrable 0 τ)
          (hcij.stronglyMeasurableAtFilter volume (𝓝 τ)) hcij.continuousAt
  exact hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ hcomp i j

/-- Continuity of the integrated propagator `τ ↦ M_K(τ)`. -/
theorem continuous_intExpNegNullProjQ (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (K : Finset (Fin m)) :
    Continuous (intExpNegNullProjQ Q A K) :=
  continuous_matrix fun i j ↦ continuous_iff_continuousAt.mpr fun τ ↦
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp (hasDerivAt_intExpNegNullProjQ Q A K τ) i) j).continuousAt

/-- Derivative of the candidate curve `d/dτ (x₀ + M_K(τ) d(x₀)) = exp(-τ P^⊥_K Q) d(x₀)`. -/
theorem hasDerivAt_candidateCurve (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c x₀ : EuclideanSpace ℝ (Fin n))
    (K : Finset (Fin m)) (τ : ℝ) :
    HasDerivAt (candidateCurve Q A b c x₀ K)
      ((expNegNullProjQ Q A K τ).toEuclideanLin (slowDirection Q A b c x₀)) τ := by
  let d := slowDirection Q A b c x₀
  have h1 := hasDerivAt_intExpNegNullProjQ Q A K τ
  have hcomp : HasDerivAt (fun s ↦ (intExpNegNullProjQ Q A K s) *ᵥ d.ofLp)
      ((expNegNullProjQ Q A K τ) *ᵥ d.ofLp) τ := by
    refine hasDerivAt_pi.mpr fun i ↦ ?_
    simpa [Matrix.mulVec, dotProduct] using
      HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
        ((hasDerivAt_pi.mp (hasDerivAt_pi.mp h1 i) j).mul_const (d.ofLp j))
  have htoLp : HasDerivAt (fun s ↦ (intExpNegNullProjQ Q A K s).toEuclideanLin d)
      ((expNegNullProjQ Q A K τ).toEuclideanLin d) τ := by
    let equivCLM := (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap
    have he := equivCLM.hasFDerivAt.comp_hasDerivAt τ hcomp
    convert he using 1
    · ext s i; rfl
    · ext i; rfl
  have hfun : (fun s ↦ x₀ + (intExpNegNullProjQ Q A K s).toEuclideanLin d) =
      candidateCurve Q A b c x₀ K :=
    funext fun s ↦ (candidateCurve_def Q A b c x₀ K s).symm
  rw [← hfun]
  exact htoLp.const_add x₀

/-- Continuity of the candidate curve `τ ↦ x₀ + M_K(τ) d(x₀)`. -/
theorem continuous_candidateCurve (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c x₀ : EuclideanSpace ℝ (Fin n))
    (K : Finset (Fin m)) :
    Continuous (candidateCurve Q A b c x₀ K) :=
  continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_candidateCurve Q A b c x₀ K τ).continuousAt

/-- Fundamental theorem of calculus identity:
`exp(-τ P^⊥_K Q) - 1 = -(P^⊥_K Q) M_K(τ)`. -/
theorem expNegNullProjQ_sub_one (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (K : Finset (Fin m)) (τ : ℝ) :
    expNegNullProjQ Q A K τ - 1 = -(nullProj A K * Q) * intExpNegNullProjQ Q A K τ := by
  have hcont := continuous_expNegNullProjQ Q A K
  have hftc : Matrix.matrixIntervalIntegral
      (fun s ↦ -(nullProj A K * Q) * expNegNullProjQ Q A K s) 0 τ =
      expNegNullProjQ Q A K τ - 1 := by
    have h := Matrix.matrixIntervalIntegral_deriv_eq_sub_of_continuousOn
      (a := (0 : ℝ)) (b := τ) (fun s _ ↦ hasDerivAt_expNegNullProjQ Q A K s)
      ((continuous_const.mul hcont).continuousOn)
    simpa only [expNegNullProjQ_zero] using h
  have hcomm : Matrix.matrixIntervalIntegral
      (fun s ↦ -(nullProj A K * Q) * expNegNullProjQ Q A K s) 0 τ =
      -(nullProj A K * Q) * intExpNegNullProjQ Q A K τ :=
    Matrix.matrixIntervalIntegral_const_mul (-(nullProj A K * Q))
      fun r j ↦ Matrix.intervalIntegrable_apply_of_continuous hcont 0 τ r j
  exact (hcomm.symm.trans hftc).symm

/-- Power-series `HasSum` expansion of `expNegNullProjQ Q A K τ`. -/
theorem hasSum_expNegNullProjQ (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (K : Finset (Fin m)) (τ : ℝ) :
    HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • (-τ • (nullProj A K * Q)) ^ k)
      (expNegNullProjQ Q A K τ) := by
  rw [expNegNullProjQ_def]
  open scoped Matrix.Norms.Operator in
  exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (-τ • (nullProj A K * Q))

/-- Kernel invariance: if `v ∈ ker(A_K)`, then
`exp(-τ P^⊥_K Q) v ∈ ker(A_K)` for all `τ`. -/
theorem mulVec_expNegNullProjQ_eq_zero (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (K : Finset (Fin m))
    {v : EuclideanSpace ℝ (Fin n)} (hv : ∀ i ∈ K, (A *ᵥ v.ofLp) i = 0) (τ : ℝ) :
    ∀ i ∈ K, (A *ᵥ ((expNegNullProjQ Q A K τ).toEuclideanLin v).ofLp) i = 0 := by
  have hpow : ∀ k : ℕ,
      ∀ i ∈ K, (A *ᵥ (((-τ • (nullProj A K * Q)) ^ k).toEuclideanLin v).ofLp) i = 0 := by
    intro k
    induction k with
    | zero => simpa using hv
    | succ k _ =>
      intro i hi
      have hpow_eq : (-τ • (nullProj A K * Q)) ^ (k + 1) =
          -(τ • ((nullProj A K * Q) * (-τ • (nullProj A K * Q)) ^ k)) := by
        rw [pow_succ', neg_smul, neg_mul, Matrix.smul_mul]
      have hmul :
          A *ᵥ (((nullProj A K * Q) * (-τ • (nullProj A K * Q)) ^ k).toEuclideanLin v).ofLp =
          A *ᵥ ((nullProj A K).toEuclideanLin
            ((Q * (-τ • (nullProj A K * Q)) ^ k).toEuclideanLin v)).ofLp := by
        simp only [toEuclideanLin_apply_coord, Matrix.mul_assoc, Matrix.mulVec_mulVec]
      rw [hpow_eq, toEuclideanLin_apply_coord, Matrix.neg_mulVec, Matrix.smul_mulVec,
        Matrix.mulVec_neg, Matrix.mulVec_smul, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      have hm := congrFun hmul i
      rw [toEuclideanLin_apply_coord] at hm
      rw [hm, mulVec_nullProj_apply_of_mem hi, mul_zero, neg_zero]
  have hhas : HasSum
      (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • ((-τ • (nullProj A K * Q)) ^ k).toEuclideanLin v)
      ((expNegNullProjQ Q A K τ).toEuclideanLin v) := by
    have h1 := hasSum_expNegNullProjQ Q A K τ
    have hmap := h1.map (mulVecMatCLM v).toAddMonoidHom (mulVecMatCLM v).continuous
    refine hmap.congr_fun fun k ↦ ?_
    simp [mulVecMatCLM_apply]
  let rowCLM : Fin m → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := fun i ↦ innerSL ℝ (rowVec A i)
  intro i hi
  have hrow : HasSum
      (fun k : ℕ ↦
        (k.factorial : ℝ)⁻¹ *
          (A *ᵥ (((-τ • (nullProj A K * Q)) ^ k).toEuclideanLin v).ofLp) i)
      ((A *ᵥ ((expNegNullProjQ Q A K τ).toEuclideanLin v).ofLp) i) := by
    have h2 := hhas.map (rowCLM i).toAddMonoidHom (rowCLM i).continuous
    have hlim : (rowCLM i).toAddMonoidHom ((expNegNullProjQ Q A K τ).toEuclideanLin v) =
        (A *ᵥ ((expNegNullProjQ Q A K τ).toEuclideanLin v).ofLp) i := by
      simp [rowCLM]
    rw [hlim] at h2
    refine h2.congr_fun fun k ↦ ?_
    change _ = (rowCLM i) (((k.factorial : ℝ)⁻¹) •
      ((-τ • (nullProj A K * Q)) ^ k).toEuclideanLin v)
    simp only [rowCLM, innerSL_apply_apply, inner_smul_right, inner_rowVec_left]
  have hzero : (fun k : ℕ ↦
      (k.factorial : ℝ)⁻¹ *
        (A *ᵥ (((-τ • (nullProj A K * Q)) ^ k).toEuclideanLin v).ofLp) i) = 0 :=
    funext fun k ↦ by dsimp only; rw [hpow k i hi, mul_zero]; rfl
  rw [hzero] at hrow
  exact hrow.unique hasSum_zero

/-- Integrated kernel invariance: if `v ∈ ker(A_K)`, then
`M_K(τ) v ∈ ker(A_K)` for all `τ`. -/
theorem mulVec_intExpNegNullProjQ_eq_zero (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (K : Finset (Fin m))
    {v : EuclideanSpace ℝ (Fin n)} (hv : ∀ i ∈ K, (A *ᵥ v.ofLp) i = 0) (τ : ℝ) :
    ∀ i ∈ K, (A *ᵥ ((intExpNegNullProjQ Q A K τ).toEuclideanLin v).ofLp) i = 0 := by
  intro i hi
  have hcont := continuous_expNegNullProjQ Q A K
  have hint : ∀ r j, IntervalIntegrable (fun s ↦ expNegNullProjQ Q A K s r j) volume 0 τ :=
    fun r j ↦ Matrix.intervalIntegrable_apply_of_continuous hcont 0 τ r j
  have hmul : A *ᵥ ((intExpNegNullProjQ Q A K τ).toEuclideanLin v).ofLp =
      (A * intExpNegNullProjQ Q A K τ) *ᵥ v.ofLp := by
    rw [toEuclideanLin_apply_coord, Matrix.mulVec_mulVec]
  have hcomm : A * intExpNegNullProjQ Q A K τ =
      Matrix.matrixIntervalIntegral (fun s ↦ A * expNegNullProjQ Q A K s) 0 τ :=
    (Matrix.matrixIntervalIntegral_const_mul A hint).symm
  rw [hmul, hcomm]
  change (∑ j : Fin n,
    (∫ s in (0 : ℝ)..τ, (A * expNegNullProjQ Q A K s) i j) * v.ofLp j) = 0
  have hint_mul : ∀ j : Fin n, IntervalIntegrable
      (fun s ↦ (A * expNegNullProjQ Q A K s) i j * v.ofLp j) volume 0 τ := fun j ↦
    (Matrix.intervalIntegrable_matrix_mul_apply continuous_const hcont 0 τ i j).mul_const _
  simp_rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_finsetSum
    fun j _ ↦ hint_mul j]
  have hzero : ∀ s : ℝ, ∑ j : Fin n, (A * expNegNullProjQ Q A K s) i j * v.ofLp j = 0 :=
    fun s ↦ by
      have h1 := mulVec_expNegNullProjQ_eq_zero Q A K hv s i hi
      rwa [toEuclideanLin_apply_coord, Matrix.mulVec_mulVec] at h1
  simp_rw [hzero, intervalIntegral.integral_zero]

/-- Along `candidateCurve`, every constraint `i ∈ K ⊆ E(x₀)` stays active for all `τ` whenever
`∀ i ∈ K, [A d(x₀)]_i = 0`. -/
theorem mulVec_candidateCurve_eq_b (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c x₀ : EuclideanSpace ℝ (Fin n))
    {K : Finset (Fin m)} (hKE : K ⊆ equicorrelationSet A b x₀)
    (hdK : ∀ i ∈ K, (A *ᵥ (slowDirection Q A b c x₀).ofLp) i = 0) (τ : ℝ) :
    ∀ i ∈ K, (A *ᵥ (candidateCurve Q A b c x₀ K τ).ofLp) i = b i := fun i hi ↦ by
  rw [candidateCurve_def, WithLp.ofLp_add, Matrix.mulVec_add, Pi.add_apply,
    mulVec_intExpNegNullProjQ_eq_zero Q A K hdK τ i hi, add_zero]
  exact mem_equicorrelationSet_iff.mp (hKE hi)

/-- Velocity identity along `candidateCurve`: if `x₀ ∈ C`, `p₀` is an NNLS solution at `x₀`,
`activeSet p₀ ⊆ K`, and `∀ i ∈ K, [A d(x₀)]_i = 0`, then
`exp(-τ P^⊥_K Q) d(x₀) = -P^⊥_K ∇f(candidateCurve ... τ)` for all `τ`. -/
theorem expNegNullProjQ_slowDirection_eq_neg_nullProj_quadGrad (hx₀ : x₀ ∈ qpPolyhedron A b)
    (hp₀ : IsNNLSSolution Q A b c x₀ p₀) {K : Finset (Fin m)} (hJK : activeSet p₀ ⊆ K)
    (hdK : ∀ i ∈ K, (A *ᵥ (slowDirection Q A b c x₀).ofLp) i = 0) (τ : ℝ) :
    (expNegNullProjQ Q A K τ).toEuclideanLin (slowDirection Q A b c x₀) =
      -(nullProj A K).toEuclideanLin (quadGrad Q c (candidateCurve Q A b c x₀ K τ)) := by
  set d := slowDirection Q A b c x₀
  have hgrad0 : -(nullProj A K).toEuclideanLin (quadGrad Q c x₀) = d := by
    have hdecomp := slowDirection_eq_of_isNNLSSolution hx₀ hp₀
    have hp₀_nonneg := (isNNLSFeasible_iff.mp (isNNLSSolution_iff.mp hp₀).1).1
    have hnorm0 : (nullProj A K).toEuclideanLin (Aᵀ.toEuclideanLin (WithLp.toLp 2 p₀)) = 0 := by
      have hsub := transpose_toEuclideanLin_eq_submatrixRows A (activeSet p₀) p₀
        (fun i hi ↦ eq_zero_of_notMem_activeSet hp₀_nonneg hi)
      rw [hsub, transpose_submatrixRows_toEuclideanLin, map_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hrow : (nullProj A K).toEuclideanLin (rowVec A j.1) = 0 := by
        apply WithLp.ofLp_injective 2; ext k
        have h0 := congrFun (congrFun (submatrixRows_mul_nullProj A K) ⟨j.1, hJK j.2⟩) k
        rw [submatrixRows_def, Matrix.mul_apply] at h0
        simpa [Matrix.mulVec, dotProduct, mul_comm, (isSymm_nullProj A K).apply] using h0
      rw [map_smul, hrow, smul_zero]
    have h1 := congrArg (nullProj A K).toEuclideanLin hdecomp
    rw [map_sub, map_neg, hnorm0, neg_zero, zero_sub, nullProj_apply_eq_self hdK] at h1
    exact h1.symm
  rw [candidateCurve_def, quadGrad_add, map_add, neg_add, hgrad0]
  have hftc := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.toEuclideanLin d)
    (expNegNullProjQ_sub_one Q A K τ)
  have h1d : (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin d = d := by
    apply WithLp.ofLp_injective 2; simp
  rw [map_sub, LinearMap.sub_apply, h1d, neg_mul, map_neg, LinearMap.neg_apply] at hftc
  have hmul : (nullProj A K * Q * intExpNegNullProjQ Q A K τ).toEuclideanLin d =
      (nullProj A K).toEuclideanLin
        (Q.toEuclideanLin ((intExpNegNullProjQ Q A K τ).toEuclideanLin d)) := by
    apply WithLp.ofLp_injective 2
    simp [Matrix.mulVec_mulVec]
  rw [hmul] at hftc
  exact eq_add_of_sub_eq' hftc

end Propagator

end Papers.arxiv_2610_30300
