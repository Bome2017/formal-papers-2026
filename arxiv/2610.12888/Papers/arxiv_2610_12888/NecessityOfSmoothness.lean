module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tong Sun, "Numerical Smoothness and Error
   Analysis for Evolution Equations", arXiv:2610.12888v1, https://arxiv.org/abs/2610.12888v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.IntervalTaylor
public import Papers.arxiv_2610_12888.DualTaylorInterp
public import Papers.arxiv_2610_12888.QuadraticForms

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Necessity of Numerical Smoothness for Optimal-Rate Approximation

Formalization of Chapter 2, Section 2.3 (necessity theorems `(
ef{T2})`, `(
ef{T1})`, and
`(
ef{Tinfinity})`, quadratic-form entrywise equivalence, and concluding numerical-smoothness
corollaries `(
ef{Hsmoothness})`, `(
ef{HHsmoothness})`, and `(
ef{Csmoothness})`) of Tong Sun,
*Numerical Smoothness and Error Analysis for Evolution Equations* (`arXiv:2610.12888`).

## Main declarations

- `necessity_L2`, `necessity_L2_integral`, `necessity_L1`, `necessity_L1_integral`,
  `necessity_Linfty`, `necessity_Linfty_sup`, `necessity_Linfty_eLpNorm`
- `jumpQuadForm_le_iff_entries_le`, `bounded_jumpQuadForm_iff_bounded_entries`,
  `numericallyHp1Smooth_of_optimal_L2`, `numericallyWp1OneSmooth_of_optimal_L1`,
  `numericallyWp1InftySmooth_of_optimal_Linfty`, `isNumericallyWp1InftySmooth_of_optimal_Linfty`

## Source correspondence

- `chapter02.tex`, lines 285–369.

-/

namespace Papers.arxiv_2610_12888

public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Polynomial

private lemma poly_continuous (P : ℝ[X]) : Continuous fun x : ℝ ↦ P.eval x := by
  induction P using Polynomial.induction_on with
  | C a => simp only [Polynomial.eval_C]; exact continuous_const
  | add p q hp hq => simp only [Polynomial.eval_add]; exact hp.add hq
  | monomial n a _ =>
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    exact continuous_const.mul (continuous_pow (n + 1))

private lemma continuous_memLp_Ioo {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) (q : ℝ≥0∞) :
    MemLp f q (volume.restrict (Ioo a b)) := by
  have hfin : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C
    ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun _ hx ↦
      hC _ (Ioo_subset_Icc_self hx)))

/-! ### Necessity of Numerical Smoothness in `L²`, `L¹`, and `L^∞` -/

private lemma integrableOn_Ioo_of_eqOn {f g : ℝ → ℝ} {c d : ℝ}
    (hg : Continuous g) (hfg : EqOn f g (Ioo c d)) : IntegrableOn f (Ioo c d) :=
  (hg.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
    (fun _ hx ↦ (hfg hx).symm) measurableSet_Ioo

private lemma sum_Ico_one_eq_sum_fin (N : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ i ∈ Finset.Ico 1 N, f (i - 1) i = ∑ j : Fin (N - 1), f j.1 (j.1 + 1) := by
  rw [Fin.sum_univ_eq_sum_range (n := N - 1) (fun j ↦ f j (j + 1))]
  refine Finset.sum_nbij' (fun i ↦ i - 1) (fun j ↦ j + 1) ?_ ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_Ico] at hi; exact Finset.mem_range.mpr (by omega)
  · intro j hj; rw [Finset.mem_range] at hj; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  · intro i hi; rw [Finset.mem_Ico] at hi; omega
  · intro _ _; omega
  · intro i hi; rw [Finset.mem_Ico] at hi; simp [Nat.sub_add_cancel hi.1]

private lemma cellIndicatorD_eq_indicator_D (a b : ℝ) {p N : ℕ} (uR : PiecewisePoly p N)
    (j : Fin (N - 1)) :
    cellIndicatorD a b uR (j.1 + 1) (by omega) = (spatialSmoothnessIndicator a b uR).D j := by
  ext k; exact (spatialSmoothnessIndicator_D a b uR j k).symm

private lemma jumpQuadForm_nonneg (p : ℕ) (D : Fin (p + 1) → ℝ) : 0 ≤ jumpQuadForm p D := by
  rw [jumpQuadForm_apply]; exact sq_nonneg _

private lemma norm_sub_le_add_interp {E : Type*} [NormedAddCommGroup E] (f uI uR : E) :
    ‖uI - uR‖ ≤ ‖f - uI‖ + ‖f - uR‖ := by
  rw [show uI - uR = -(f - uI) + (f - uR) by abel]
  exact (norm_add_le _ _).trans_eq (by rw [norm_neg])

private lemma central_l2_sq_lower_bound {a b : ℝ} (hab : a < b) (p : ℕ) {N : ℕ} (hN : 1 ≤ N)
    {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ q (p + 1)) (uR : PiecewisePoly p N) :
    (Real.uniformMeshStep a b N) ^ (2 * p + 2) *
        (∑ j : Fin (N - 1),
          Real.uniformMeshStep a b N *
            jumpQuadForm p ((spatialSmoothnessIndicator a b uR).D j)) ≤
      ∫ x in Ioo a b, (piecewiseTaylorInterp hab p hN u x - evalPiecewisePoly a b hN uR x) ^ 2 := by
  let h := Real.uniformMeshStep a b N
  have herr_memLp : MemLp
      (fun x ↦ piecewiseTaylorInterp hab p hN u x - evalPiecewisePoly a b hN uR x) 2
      (volume.restrict (Ioo a b)) :=
    (memLp_piecewiseTaylorInterp hab p hN 2 u).sub (memLp_evalPiecewisePoly hab hN 2 uR)
  have herr_int : IntegrableOn
      (fun x ↦ (piecewiseTaylorInterp hab p hN u x - evalPiecewisePoly a b hN uR x) ^ 2)
      (Ioo a b) := by
    simpa [IntegrableOn, Real.norm_eq_abs, sq_abs] using
      herr_memLp.integrable_norm_rpow (by norm_num) (by norm_num)
  have hsum_le := sum_integral_Ioo_midNode_le_integral_Ioo hab hN herr_int (fun _ _ ↦ sq_nonneg _)
  rw [sum_Ico_one_eq_sum_fin N fun l r ↦ ∫ x in Ioo (midNode a b N l) (midNode a b N r),
      (piecewiseTaylorInterp hab p hN u x - evalPiecewisePoly a b hN uR x) ^ 2] at hsum_le
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun j _ ↦ ?_).trans hsum_le
  let i := j.1 + 1
  let v : Polynomial.degreeLE ℝ p :=
    ⟨Sobolev.taylorPoly hab p u (dualNodeIcc hab N ⟨i, Nat.lt_succ_of_lt (by omega)⟩),
      Sobolev.taylorPoly_mem_degreeLE hab p u _⟩
  have hcongr : ∫ x in Ioo (midNode a b N j.1) (midNode a b N (j.1 + 1)),
        (piecewiseTaylorInterp hab p hN u x - evalPiecewisePoly a b hN uR x) ^ 2 =
      ∫ x in Ioo (midNode a b N (i - 1)) (midNode a b N i),
        (v.1.eval x - evalPiecewisePoly a b hN uR x) ^ 2 := by
    rw [show i - 1 = j.1 by omega]
    exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
      rw [piecewiseTaylorInterp_eq_central hab p hN u (by omega) (by omega) ⟨hx.1.le, hx.2⟩]
  rw [← mul_assoc, ← pow_succ, hcongr, ← cellIndicatorD_eq_indicator_D a b uR j]
  exact centralCell_sq_le_integral hab hN uR (by omega) (by omega) v

/-- **Theorem `\ref{T2}` (`\ref{L2D}`)**: for `u ∈ H^{p+1}(a, b)` and any piecewise polynomial
`u^R ∈ P_h`, there exists `C₂ > 0` independent of `h, u, u^R` such that
`h^{p+1} [ √(∑_{i=1}^{N-1} h Q(D_i)) - C₂ |u|_{H^{p+1}(a, b)} ] ≤ ‖u - u^R‖_{L²(a, b)}`. -/
theorem necessity_L2 (p : ℕ) :
    ∃ C₂ > 0, ∀ {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
      (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 (p + 1))
      (uR : PiecewisePoly p N),
      (Real.uniformMeshStep a b N) ^ (p + 1) *
        (Real.sqrt (∑ j : Fin (N - 1),
          Real.uniformMeshStep a b N *
            jumpQuadForm p ((spatialSmoothnessIndicator a b uR).D j)) -
          C₂ * ‖Sobolev.weakDerivLpL a b 2 (p + 1) (p + 1) u‖) ≤
        ‖Sobolev.weakDerivLpL a b 2 (p + 1) 0 u - evalPiecewisePolyLp hab hN 2 uR‖ := by
  obtain ⟨C₂, hC₂_pos, hinterp⟩ := exists_norm_sub_piecewiseTaylorInterpLp_le_two p
  refine ⟨C₂, hC₂_pos, fun {a b} hab {N} hN u uR ↦ ?_⟩
  let h := Real.uniformMeshStep a b N; have hh : 0 < h := Real.uniformMeshStep_pos hab hN
  let uILp := piecewiseTaylorInterpLp hab p hN 2 u; let uRLp := evalPiecewisePolyLp hab hN 2 uR
  have hIR_sq : ‖uILp - uRLp‖ ^ 2 =
      ∫ x in Ioo a b, (piecewiseTaylorInterp hab p hN u x - evalPiecewisePoly a b hN uR x) ^ 2 := by
    rw [lp2_norm_sq_eq_integral]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub uILp uRLp, piecewiseTaylorInterpLp_coeFn_ae hab p hN 2 u,
      evalPiecewisePolyLp_coeFn_ae hab hN 2 uR] with x hx1 hx2 hx3
    simp only [Pi.sub_apply] at hx1; rw [hx1, hx2, hx3]
  have hQ_nn : 0 ≤ ∑ j : Fin (N - 1),
      h * jumpQuadForm p ((spatialSmoothnessIndicator a b uR).D j) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg hh.le (jumpQuadForm_nonneg p _)
  have hIR_lb : h ^ (p + 1) * Real.sqrt (∑ j : Fin (N - 1),
      h * jumpQuadForm p ((spatialSmoothnessIndicator a b uR).D j)) ≤ ‖uILp - uRLp‖ := by
    have hsq := central_l2_sq_lower_bound hab p hN u uR; rw [← hIR_sq] at hsq
    have hsq' : (h ^ (p + 1) * Real.sqrt (∑ j : Fin (N - 1),
        h * jumpQuadForm p ((spatialSmoothnessIndicator a b uR).D j))) ^ 2 ≤ ‖uILp - uRLp‖ ^ 2 := by
      rw [mul_pow, ← pow_mul, show (p + 1) * 2 = 2 * p + 2 by ring, Real.sq_sqrt hQ_nn]; exact hsq
    have hlhs_nn : 0 ≤ h ^ (p + 1) * Real.sqrt (∑ j : Fin (N - 1),
        h * jumpQuadForm p ((spatialSmoothnessIndicator a b uR).D j)) := by positivity
    nlinarith [norm_nonneg (uILp - uRLp)]
  rw [mul_sub]
  have htri := norm_sub_le_add_interp (Sobolev.weakDerivLpL a b 2 (p + 1) 0 u) uILp uRLp
  have hinterp' := hinterp hab hN u
  linarith [show h ^ (p + 1) * (C₂ * ‖Sobolev.weakDerivLpL a b 2 (p + 1) (p + 1) u‖) =
    C₂ * h ^ (p + 1) * ‖Sobolev.weakDerivLpL a b 2 (p + 1) (p + 1) u‖ by ring]

/-- Integral form of **Theorem `\ref{T2}` (`\ref{L2D}`)** using `Sobolev.intervalRepr` and
`evalPiecewisePoly`. -/
theorem necessity_L2_integral (p : ℕ) :
    ∃ C₂ > 0, ∀ {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
      (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 (p + 1))
      (uR : PiecewisePoly p N),
      (Real.uniformMeshStep a b N) ^ (p + 1) *
        (Real.sqrt (∑ j : Fin (N - 1),
          Real.uniformMeshStep a b N *
            jumpQuadForm p ((spatialSmoothnessIndicator a b uR).D j)) -
          C₂ * Real.sqrt (∫ t in Ioo a b,
            (Sobolev.weakDerivLpL a b 2 (p + 1) (p + 1) u t) ^ 2)) ≤
        Real.sqrt (∫ x in Ioo a b,
          (Sobolev.intervalRepr hab p u x - evalPiecewisePoly a b hN uR x) ^ 2) := by
  obtain ⟨C₂, hC₂_pos, hT2⟩ := necessity_L2 p
  refine ⟨C₂, hC₂_pos, fun {a b} hab {N} hN u uR ↦ ?_⟩
  have hdg_eq : ‖Sobolev.weakDerivLpL a b 2 (p + 1) (p + 1) u‖ =
      Real.sqrt (∫ t in Ioo a b, (Sobolev.weakDerivLpL a b 2 (p + 1) (p + 1) u t) ^ 2) := by
    rw [← lp2_norm_sq_eq_integral, Real.sqrt_sq (norm_nonneg _)]
  have hdiff_eq : ‖Sobolev.weakDerivLpL a b 2 (p + 1) 0 u - evalPiecewisePolyLp hab hN 2 uR‖ =
      Real.sqrt (∫ x in Ioo a b,
        (Sobolev.intervalRepr hab p u x - evalPiecewisePoly a b hN uR x) ^ 2) := by
    rw [← norm_sub_weakDeriv0_sq hab p u (evalPiecewisePolyLp_coeFn_ae hab hN 2 uR),
      Real.sqrt_sq (norm_nonneg _)]
  simpa only [hdg_eq, hdiff_eq] using hT2 hab hN u uR

private lemma central_cell_l1_lower_bound {a b : ℝ} (hab : a < b) (p : ℕ) {N : ℕ} (hN : 1 ≤ N)
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 1 (p + 1)) (uR : PiecewisePoly p N)
    {C₁₂ : ℝ} (hC₁₂_nn : 0 ≤ C₁₂)
    (hcoerc : ∀ (x_i h : ℝ), 0 < h → ∀ P₁ P₂ : Polynomial.degreeLE ℝ p,
      C₁₂ * Real.sqrt h * Real.sqrt
          ((∫ x in Ioo (x_i - h / 2) x_i, (P₁.1.eval x) ^ 2) +
            (∫ x in Ioo x_i (x_i + h / 2), (P₂.1.eval x) ^ 2)) ≤
        (∫ x in Ioo (x_i - h / 2) x_i, |P₁.1.eval x|) +
          (∫ x in Ioo x_i (x_i + h / 2), |P₂.1.eval x|))
    (j : Fin (N - 1)) :
    C₁₂ * (Real.uniformMeshStep a b N) ^ (p + 2) *
        Real.sqrt (jumpQuadForm p ((spatialSmoothnessIndicator a b uR).D j)) ≤
      ∫ x in Ioo (midNode a b N j.1) (midNode a b N (j.1 + 1)),
        |piecewiseTaylorInterp hab p hN u x - evalPiecewisePoly a b hN uR x| := by
  let h := Real.uniformMeshStep a b N; have hh : 0 < h := Real.uniformMeshStep_pos hab hN
  let i := j.1 + 1; let x_i := Real.uniformMeshNode a b N i
  let v : Polynomial.degreeLE ℝ p :=
    ⟨Sobolev.taylorPoly hab p u (dualNodeIcc hab N ⟨i, Nat.lt_succ_of_lt (by omega)⟩),
      Sobolev.taylorPoly_mem_degreeLE hab p u _⟩
  let P₁ : Polynomial.degreeLE ℝ p := v - uR ⟨i - 1, by omega⟩
  let P₂ : Polynomial.degreeLE ℝ p := v - uR ⟨i, by omega⟩
  have hAeL : EqOn (fun x ↦ v.1.eval x - evalPiecewisePoly a b hN uR x)
      (fun x ↦ P₁.1.eval x) (Ioo (midNode a b N (i - 1)) x_i) := fun x hx ↦ by
    have hx_cell : x ∈ Ioo (Real.uniformMeshNode a b N (i - 1))
        (Real.uniformMeshNode a b N ((i - 1) + 1)) := by
      simpa [show i - 1 + 1 = i by omega] using Ioo_midNode_left_subset_Ioo hab hN i hx
    dsimp only; rw [evalPiecewisePoly_eq_on_Ioo hN uR ⟨i - 1, by omega⟩ hx_cell]
    simp [P₁, Polynomial.eval_sub]
  have hAeR : EqOn (fun x ↦ v.1.eval x - evalPiecewisePoly a b hN uR x)
      (fun x ↦ P₂.1.eval x) (Ioo x_i (midNode a b N i)) := fun x hx ↦ by
    dsimp only
    rw [evalPiecewisePoly_eq_on_Ioo hN uR ⟨i, by omega⟩ (Ioo_midNode_right_subset_Ioo hab hN i hx)]
    simp [P₂, Polynomial.eval_sub]
  have hcongr_uI : (∫ x in Ioo (midNode a b N j.1) (midNode a b N (j.1 + 1)),
        |piecewiseTaylorInterp hab p hN u x - evalPiecewisePoly a b hN uR x|) =
      ∫ x in Ioo (midNode a b N (i - 1)) (midNode a b N i),
        |v.1.eval x - evalPiecewisePoly a b hN uR x| := by
    rw [show i - 1 = j.1 by omega]
    exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
      rw [piecewiseTaylorInterp_eq_central hab p hN u (by omega) (by omega) ⟨hx.1.le, hx.2⟩]
  rw [hcongr_uI, integral_Ioo_midNode_split hab hN (by omega)
    (integrableOn_Ioo_of_eqOn (poly_continuous _).abs fun _ hx ↦ congr_arg abs (hAeL hx))
    (integrableOn_Ioo_of_eqOn (poly_continuous _).abs fun _ hx ↦ congr_arg abs (hAeR hx)),
    setIntegral_congr_fun measurableSet_Ioo (fun _ hx ↦ congr_arg abs (hAeL hx)),
    midNode_pred_eq_sub_half_step a b N (by omega),
    setIntegral_congr_fun measurableSet_Ioo (fun _ hx ↦ congr_arg abs (hAeR hx)),
    midNode_eq_add_half_step]
  have hjpL :=
    centralCell_sq_le_integral hab hN uR (by omega : 1 ≤ j.1 + 1) (by omega : j.1 + 1 < N) v
  rw [integral_Ioo_midNode_split hab hN (by omega)
    (integrableOn_Ioo_of_eqOn ((poly_continuous _).pow 2) fun _ hx ↦ congr_arg (· ^ 2) (hAeL hx))
    (integrableOn_Ioo_of_eqOn ((poly_continuous _).pow 2) fun _ hx ↦ congr_arg (· ^ 2) (hAeR hx)),
    setIntegral_congr_fun measurableSet_Ioo (fun _ hx ↦ congr_arg (· ^ 2) (hAeL hx)),
    midNode_pred_eq_sub_half_step a b N (by omega),
    setIntegral_congr_fun measurableSet_Ioo (fun _ hx ↦ congr_arg (· ^ 2) (hAeR hx)),
    midNode_eq_add_half_step, cellIndicatorD_eq_indicator_D a b uR j] at hjpL
  have hQ_nn := jumpQuadForm_nonneg p ((spatialSmoothnessIndicator a b uR).D j)
  have hsqrt_le : h ^ (p + 1) * Real.sqrt h *
      Real.sqrt (jumpQuadForm p ((spatialSmoothnessIndicator a b uR).D j)) ≤
      Real.sqrt ((∫ x in Ioo (x_i - h / 2) x_i, (P₁.1.eval x) ^ 2) +
        (∫ x in Ioo x_i (x_i + h / 2), (P₂.1.eval x) ^ 2)) := by
    have hsq_le : (h ^ (p + 1) * Real.sqrt h *
        Real.sqrt (jumpQuadForm p ((spatialSmoothnessIndicator a b uR).D j))) ^ 2 ≤
        (∫ x in Ioo (x_i - h / 2) x_i, (P₁.1.eval x) ^ 2) +
          (∫ x in Ioo x_i (x_i + h / 2), (P₂.1.eval x) ^ 2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hh.le, ← pow_mul, ← pow_succ,
        show (p + 1) * 2 + 1 = 2 * p + 3 by omega, Real.sq_sqrt hQ_nn]
      exact hjpL
    have hlhs_nn : 0 ≤ h ^ (p + 1) * Real.sqrt h *
        Real.sqrt (jumpQuadForm p ((spatialSmoothnessIndicator a b uR).D j)) := by positivity
    rw [← Real.sqrt_sq hlhs_nn]; exact Real.sqrt_le_sqrt hsq_le
  rw [show C₁₂ * h ^ (p + 2) *
        Real.sqrt (jumpQuadForm p ((spatialSmoothnessIndicator a b uR).D j)) =
      C₁₂ * Real.sqrt h * (h ^ (p + 1) * Real.sqrt h *
        Real.sqrt (jumpQuadForm p ((spatialSmoothnessIndicator a b uR).D j))) by
    rw [show h ^ (p + 2) = h ^ (p + 1) * (Real.sqrt h * Real.sqrt h) by
      rw [pow_succ, Real.mul_self_sqrt hh.le]]; ring]
  exact (mul_le_mul_of_nonneg_left hsqrt_le (mul_nonneg hC₁₂_nn (Real.sqrt_nonneg h))).trans
    (hcoerc x_i h hh P₁ P₂)

/-- **Theorem `\ref{T1}` (`\ref{L1D}`)**: for `u ∈ W^{p+1}_1(a, b)` and any piecewise polynomial
`u^R ∈ P_h`, there exist `C₁ > 0` and `C_{12}^p > 0` independent of `h, u, u^R` such that
`h^{p+1} [ C_{12}^p ∑_{i=1}^{N-1} h √Q(D_i) - C₁ |u|_{W^{p+1}_1(a, b)} ] ≤ ‖u - u^R‖_{L¹(a, b)}`. -/
theorem necessity_L1 (p : ℕ) :
    ∃ C₁ C₁₂ : ℝ, 0 < C₁ ∧ 0 < C₁₂ ∧
      ∀ {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
        (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 1 (p + 1))
        (uR : PiecewisePoly p N),
        (Real.uniformMeshStep a b N) ^ (p + 1) *
          (C₁₂ * (∑ j : Fin (N - 1),
            Real.uniformMeshStep a b N *
              Real.sqrt (jumpQuadForm p ((spatialSmoothnessIndicator a b uR).D j))) -
            C₁ * ‖Sobolev.weakDerivLpL a b 1 (p + 1) (p + 1) u‖) ≤
          ‖Sobolev.weakDerivLpL a b 1 (p + 1) 0 u - evalPiecewisePolyLp hab hN 1 uR‖ := by
  obtain ⟨C₁, hC₁_pos, hinterp⟩ := exists_norm_sub_piecewiseTaylorInterpLp_le_one p
  obtain ⟨C₁₂, hC₁₂_pos, hcoerc⟩ := exists_l1_l2_splitPoly_coercivity_scaled p
  refine ⟨C₁, C₁₂, hC₁_pos, hC₁₂_pos, fun {a b} hab {N} hN u uR ↦ ?_⟩
  let h := Real.uniformMeshStep a b N
  let uILp := piecewiseTaylorInterpLp hab p hN 1 u; let uRLp := evalPiecewisePolyLp hab hN 1 uR
  have hIR_l1 : ‖uILp - uRLp‖ =
      ∫ x in Ioo a b, |piecewiseTaylorInterp hab p hN u x - evalPiecewisePoly a b hN uR x| := by
    rw [lp1_norm_eq_integral]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub uILp uRLp, piecewiseTaylorInterpLp_coeFn_ae hab p hN 1 u,
      evalPiecewisePolyLp_coeFn_ae hab hN 1 uR] with x hx1 hx2 hx3
    simp only [Pi.sub_apply] at hx1; rw [hx1, hx2, hx3]
  have herr_int : IntegrableOn
      (fun x ↦ |piecewiseTaylorInterp hab p hN u x - evalPiecewisePoly a b hN uR x|) (Ioo a b) :=
    (((memLp_piecewiseTaylorInterp hab p hN 1 u).sub
      (memLp_evalPiecewisePoly hab hN 1 uR)).integrable le_rfl).abs
  have hsum_le := sum_integral_Ioo_midNode_le_integral_Ioo hab hN herr_int (fun _ _ ↦ abs_nonneg _)
  rw [sum_Ico_one_eq_sum_fin N fun l r ↦ ∫ x in Ioo (midNode a b N l) (midNode a b N r),
      |piecewiseTaylorInterp hab p hN u x - evalPiecewisePoly a b hN uR x|] at hsum_le
  have hIR_lb : h ^ (p + 1) * (C₁₂ * ∑ j : Fin (N - 1),
      h * Real.sqrt (jumpQuadForm p ((spatialSmoothnessIndicator a b uR).D j))) ≤
      ‖uILp - uRLp‖ := by
    rw [hIR_l1, Finset.mul_sum, Finset.mul_sum]
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans hsum_le
    rw [show h ^ (p + 1) * (C₁₂ * (h * Real.sqrt (jumpQuadForm p
        ((spatialSmoothnessIndicator a b uR).D j)))) =
      C₁₂ * h ^ (p + 2) * Real.sqrt (jumpQuadForm p ((spatialSmoothnessIndicator a b uR).D j)) by
      rw [show p + 2 = (p + 1) + 1 by omega, pow_succ]; ring]
    exact central_cell_l1_lower_bound hab p hN u uR hC₁₂_pos.le hcoerc j
  rw [mul_sub]
  have htri := norm_sub_le_add_interp (Sobolev.weakDerivLpL a b 1 (p + 1) 0 u) uILp uRLp
  have hinterp' := hinterp hab hN u
  linarith [show h ^ (p + 1) * (C₁ * ‖Sobolev.weakDerivLpL a b 1 (p + 1) (p + 1) u‖) =
    C₁ * h ^ (p + 1) * ‖Sobolev.weakDerivLpL a b 1 (p + 1) (p + 1) u‖ by ring]

/-- Integral form of **Theorem `\ref{T1}` (`\ref{L1D}`)** using `Sobolev.intervalRepr` and
`evalPiecewisePoly`. -/
theorem necessity_L1_integral (p : ℕ) :
    ∃ C₁ C₁₂ : ℝ, 0 < C₁ ∧ 0 < C₁₂ ∧
      ∀ {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
        (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 1 (p + 1))
        (uR : PiecewisePoly p N),
        (Real.uniformMeshStep a b N) ^ (p + 1) *
          (C₁₂ * (∑ j : Fin (N - 1),
            Real.uniformMeshStep a b N *
              Real.sqrt (jumpQuadForm p ((spatialSmoothnessIndicator a b uR).D j))) -
            C₁ * ∫ t in Ioo a b,
              |Sobolev.weakDerivLpL a b 1 (p + 1) (p + 1) u t|) ≤
          ∫ x in Ioo a b,
            |Sobolev.intervalRepr hab p u x - evalPiecewisePoly a b hN uR x| := by
  obtain ⟨C₁, C₁₂, hC₁, hC₁₂, hT1⟩ := necessity_L1 p
  refine ⟨C₁, C₁₂, hC₁, hC₁₂, fun {a b} hab {N} hN u uR ↦ ?_⟩
  simpa only [lp1_norm_eq_integral,
    norm_sub_weakDeriv0_one hab p u (evalPiecewisePolyLp_coeFn_ae hab hN 1 uR)] using
    hT1 hab hN u uR

/-- **Theorem `\ref{Tinfinity}` (`\ref{L8D}`)**: for `u ∈ W^{p+1}_∞[a, b]`, any piecewise
polynomial `u^R ∈ P_h`, and every interior grid node `1 ≤ i ≤ N - 1`, there exists `C_∞ > 0`
independent of `h, u, u^R` such that
`h^{p+1} [ √Q(D_i) - C_∞ |u|_{W^{p+1}_∞[a, b]} ] ≤ ‖u - u^R‖_{L^∞(a, b)}`. -/
theorem necessity_Linfty (p : ℕ) :
    ∃ C_infty > 0, ∀ {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
      (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ ⊤ (p + 1))
      (uR : PiecewisePoly p N) (j : Fin (N - 1)),
      (Real.uniformMeshStep a b N) ^ (p + 1) *
        (Real.sqrt (jumpQuadForm p ((spatialSmoothnessIndicator a b uR).D j)) -
          C_infty * ‖Sobolev.weakDerivLpL a b ⊤ (p + 1) (p + 1) u‖) ≤
        ‖Sobolev.weakDerivLpL a b ⊤ (p + 1) 0 u - evalPiecewisePolyLp hab hN ⊤ uR‖ := by
  obtain ⟨C_infty, hC_pos, hinterp⟩ := exists_norm_sub_piecewiseTaylorInterpLp_le_top p
  refine ⟨C_infty, hC_pos, fun {a b} hab {N} hN u uR j ↦ ?_⟩
  let h := Real.uniformMeshStep a b N; have hh : 0 < h := Real.uniformMeshStep_pos hab hN
  let uILp := piecewiseTaylorInterpLp hab p hN ⊤ u; let uRLp := evalPiecewisePolyLp hab hN ⊤ uR
  let U := ‖uILp - uRLp‖; let i := j.1 + 1
  let v : Polynomial.degreeLE ℝ p :=
    ⟨Sobolev.taylorPoly hab p u (dualNodeIcc hab N ⟨i, Nat.lt_succ_of_lt (by omega)⟩),
      Sobolev.taylorPoly_mem_degreeLE hab p u _⟩
  have hae_U : ∀ᵐ x ∂volume.restrict (Ioo (midNode a b N (i - 1)) (midNode a b N i)),
      (v.1.eval x - evalPiecewisePoly a b hN uR x) ^ 2 ≤ U ^ 2 := by
    have hsub := Ioo_midNode_subset_Ioo hab hN (by omega : i < N)
    have hmem : ∀ᵐ x ∂volume.restrict (Ioo (midNode a b N (i - 1)) (midNode a b N i)),
        x ∈ Ioo (midNode a b N (i - 1)) (midNode a b N i) := by
      rw [ae_restrict_iff' measurableSet_Ioo]; exact Filter.Eventually.of_forall fun _ hx ↦ hx
    filter_upwards
      [ae_restrict_of_ae_restrict_of_subset hsub (Lp.ae_norm_le_norm_top (uILp - uRLp)),
       ae_restrict_of_ae_restrict_of_subset hsub (Lp.coeFn_sub uILp uRLp),
       ae_restrict_of_ae_restrict_of_subset hsub (piecewiseTaylorInterpLp_coeFn_ae hab p hN ⊤ u),
       ae_restrict_of_ae_restrict_of_subset hsub (evalPiecewisePolyLp_coeFn_ae hab hN ⊤ uR),
       hmem] with x hxU hx1 hx2 hx3 hxI
    simp only [Pi.sub_apply, Real.norm_eq_abs] at hxU hx1
    rw [hx1, hx2, hx3, piecewiseTaylorInterp_eq_central hab p hN u (by omega) (by omega)
      ⟨hxI.1.le, hxI.2⟩] at hxU
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hxU 2
  have hint_le : ∫ x in Ioo (midNode a b N (i - 1)) (midNode a b N i),
      (v.1.eval x - evalPiecewisePoly a b hN uR x) ^ 2 ≤ h * U ^ 2 := by
    have hlen : midNode a b N i - midNode a b N (i - 1) = h :=
      midNode_sub_midNode_pred a b N (by omega)
    have hint1 : IntegrableOn (fun x ↦ (v.1.eval x - evalPiecewisePoly a b hN uR x) ^ 2)
        (Ioo (midNode a b N (i - 1)) (midNode a b N i)) := by
      have hm := ((continuous_memLp_Ioo (poly_continuous v.1) a b 2).sub
        (memLp_evalPiecewisePoly hab hN 2 uR)).mono_measure
          (Measure.restrict_mono (Ioo_midNode_subset_Ioo hab hN (by omega : i < N)) le_rfl)
      simpa [IntegrableOn, Real.norm_eq_abs, sq_abs] using
        hm.integrable_norm_rpow (by norm_num) (by norm_num)
    have hmon := setIntegral_mono_ae_restrict hint1
      (integrableOn_const (C := U ^ 2) (by simp)) hae_U
    rwa [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith [hlen]), hlen] at hmon
  have hjpL :=
    centralCell_sq_le_integral hab hN uR (by omega : 1 ≤ j.1 + 1) (by omega : j.1 + 1 < N) v
  rw [cellIndicatorD_eq_indicator_D a b uR j] at hjpL
  have hU_lb : h ^ (p + 1) *
      Real.sqrt (jumpQuadForm p ((spatialSmoothnessIndicator a b uR).D j)) ≤ U := by
    have hQ_nn := jumpQuadForm_nonneg p ((spatialSmoothnessIndicator a b uR).D j)
    have hdiv := le_of_mul_le_mul_left (by
      rw [← mul_assoc, ← pow_succ']; exact hjpL.trans hint_le :
      h * (h ^ (2 * p + 2) * jumpQuadForm p ((spatialSmoothnessIndicator a b uR).D j)) ≤
        h * U ^ 2) hh
    have hsq : (h ^ (p + 1) *
        Real.sqrt (jumpQuadForm p ((spatialSmoothnessIndicator a b uR).D j))) ^ 2 ≤ U ^ 2 := by
      rw [mul_pow, ← pow_mul, show (p + 1) * 2 = 2 * p + 2 by ring, Real.sq_sqrt hQ_nn]; exact hdiv
    have hlhs_nn : 0 ≤ h ^ (p + 1) *
        Real.sqrt (jumpQuadForm p ((spatialSmoothnessIndicator a b uR).D j)) := by positivity
    nlinarith [norm_nonneg (uILp - uRLp)]
  rw [mul_sub]
  have htri := norm_sub_le_add_interp (Sobolev.weakDerivLpL a b ⊤ (p + 1) 0 u) uILp uRLp
  have hinterp' := hinterp hab hN u
  linarith [show h ^ (p + 1) * (C_infty * ‖Sobolev.weakDerivLpL a b ⊤ (p + 1) (p + 1) u‖) =
    C_infty * h ^ (p + 1) * ‖Sobolev.weakDerivLpL a b ⊤ (p + 1) (p + 1) u‖ by ring]

/-- Maximum-over-interior-nodes form of **Theorem `\ref{Tinfinity}` (`\ref{L8D}`)** for `2 ≤ N`. -/
theorem necessity_Linfty_sup (p : ℕ) :
    ∃ C_infty > 0, ∀ {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 2 ≤ N)
      (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ ⊤ (p + 1))
      (uR : PiecewisePoly p N),
      have : Nonempty (Fin (N - 1)) := ⟨⟨0, by omega⟩⟩
      (Real.uniformMeshStep a b N) ^ (p + 1) *
        ((Finset.univ.sup' Finset.univ_nonempty fun j : Fin (N - 1) ↦
            Real.sqrt (jumpQuadForm p ((spatialSmoothnessIndicator a b uR).D j))) -
          C_infty * ‖Sobolev.weakDerivLpL a b ⊤ (p + 1) (p + 1) u‖) ≤
        ‖Sobolev.weakDerivLpL a b ⊤ (p + 1) 0 u - evalPiecewisePolyLp hab (by omega) ⊤ uR‖ := by
  obtain ⟨C_infty, hC_pos, hT8⟩ := necessity_Linfty p
  refine ⟨C_infty, hC_pos, fun {a b} hab {N} hN u uR ↦ ?_⟩
  have : Nonempty (Fin (N - 1)) := ⟨⟨0, by omega⟩⟩
  let h := Real.uniformMeshStep a b N; have hh : 0 < h := Real.uniformMeshStep_pos hab (by omega)
  have hsup : (Finset.univ.sup' Finset.univ_nonempty fun j : Fin (N - 1) ↦
      Real.sqrt (jumpQuadForm p ((spatialSmoothnessIndicator a b uR).D j))) ≤
      ‖Sobolev.weakDerivLpL a b ⊤ (p + 1) 0 u - evalPiecewisePolyLp hab (by omega) ⊤ uR‖ /
        h ^ (p + 1) + C_infty * ‖Sobolev.weakDerivLpL a b ⊤ (p + 1) (p + 1) u‖ := by
    refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
    have hj := hT8 hab (by omega) u uR j; rw [mul_sub] at hj
    have hdiv_j := (le_div_iff₀ (pow_pos hh (p + 1))).mpr
      (by linarith : Real.sqrt (jumpQuadForm p ((spatialSmoothnessIndicator a b uR).D j)) *
        h ^ (p + 1) ≤
        ‖Sobolev.weakDerivLpL a b ⊤ (p + 1) 0 u - evalPiecewisePolyLp hab (by omega) ⊤ uR‖ +
        (C_infty * ‖Sobolev.weakDerivLpL a b ⊤ (p + 1) (p + 1) u‖) * h ^ (p + 1))
    rwa [add_div, mul_div_cancel_right₀ _ (pow_pos hh (p + 1)).ne'] at hdiv_j
  have hmul := mul_le_mul_of_nonneg_left hsup (pow_nonneg hh.le (p + 1))
  rw [mul_add, mul_div_cancel₀ _ (pow_pos hh (p + 1)).ne'] at hmul
  exact (mul_sub _ _ _).trans_le (by linarith)

/-- `eLpNorm`-based form of **Theorem `\ref{Tinfinity}` (`\ref{L8D}`)** using `eLpNorm ... ⊤`. -/
theorem necessity_Linfty_eLpNorm (p : ℕ) :
    ∃ C_infty > 0, ∀ {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
      (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ ⊤ (p + 1))
      (uR : PiecewisePoly p N) (j : Fin (N - 1)),
      (Real.uniformMeshStep a b N) ^ (p + 1) *
        (Real.sqrt (jumpQuadForm p ((spatialSmoothnessIndicator a b uR).D j)) -
          C_infty * ENNReal.toReal (eLpNorm
            (Sobolev.weakDerivLpL a b ⊤ (p + 1) (p + 1) u : ℝ → ℝ) ⊤
            (volume.restrict (Ioo a b)))) ≤
        ENNReal.toReal (eLpNorm
          (fun x ↦ Sobolev.intervalRepr hab p u x - evalPiecewisePoly a b hN uR x) ⊤
          (volume.restrict (Ioo a b))) := by
  obtain ⟨C_infty, hC_pos, hT8⟩ := necessity_Linfty p
  refine ⟨C_infty, hC_pos, fun {a b} hab {N} hN u uR j ↦ ?_⟩
  have hdiff_eq : ‖Sobolev.weakDerivLpL a b ⊤ (p + 1) 0 u - evalPiecewisePolyLp hab hN ⊤ uR‖ =
      ENNReal.toReal (eLpNorm
        (fun x ↦ Sobolev.intervalRepr hab p u x - evalPiecewisePoly a b hN uR x) ⊤
        (volume.restrict (Ioo a b))) := by
    rw [Lp.norm_def]; congr 1; refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub
      (Sobolev.weakDerivLpL a b ⊤ (p + 1) 0 u) (evalPiecewisePolyLp hab hN ⊤ uR),
      Sobolev.weakDerivLpL_ae_eq_nthDerivReprL hab (Nat.zero_le p) u,
      evalPiecewisePolyLp_coeFn_ae hab hN ⊤ uR] with x hx1 hx2 hx3
    simp only [Pi.sub_apply] at hx1; rw [hx1, hx2, hx3, ← Sobolev.intervalRepr_def]
  rw [← hdiff_eq, ← Lp.norm_def]; exact hT8 hab hN u uR j

/-! ### Quadratic-Form Equivalence and Concluding Necessity Corollaries -/

private lemma jumpQuadForm_le_mul_sum_sq (p : ℕ) (D : Fin (p + 1) → ℝ) :
    jumpQuadForm p D ≤ (p + 1 : ℝ) * ∑ k : Fin (p + 1), (D k) ^ 2 := by
  have hsplit := jumpQuadForm_le_split p D 0
  simp only [Submodule.coe_zero, Polynomial.eval_zero, zero_add, zero_sub, neg_sq] at hsplit
  let M := (p + 1 : ℝ) * ∑ k : Fin (p + 1), (D k) ^ 2
  have hpt : ∀ ξ ∈ Ioo (-1 / 2 : ℝ) (1 / 2), ((jumpPoly p D).eval ξ) ^ 2 ≤ M := by
    intro ξ hξ
    have hξ1 : |ξ| ≤ 1 := abs_le.mpr ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
    have habs_le : |(jumpPoly p D).eval ξ| ≤ ∑ k : Fin (p + 1), |D k| := by
      rw [jumpPoly_eval, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hsum_le : |∑ k : Fin (p + 1), (D k / (k.1.factorial : ℝ)) * ξ ^ k.1| ≤
          ∑ k : Fin (p + 1), |D k| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        have hfac : (1 : ℝ) ≤ (k.1.factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos k.1)
        rw [abs_mul, abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < k.1.factorial)]
        have hdiv : |D k| / (k.1.factorial : ℝ) ≤ |D k| := by
          rw [div_le_iff₀ (by positivity)]; nlinarith [abs_nonneg (D k)]
        exact (mul_le_mul hdiv (pow_le_one₀ (abs_nonneg _) hξ1) (pow_nonneg (abs_nonneg _) _)
          (abs_nonneg _)).trans (mul_one _).le
      linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ abs_nonneg (D k)]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (p + 1)))
      (fun _ ↦ (1 : ℝ)) (fun k ↦ |D k|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sq_abs, Nat.cast_add, Nat.cast_one] at hcs
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) habs_le 2).trans hcs
  have hbound_half : ∀ {c d : ℝ}, (-1 / 2 : ℝ) ≤ c → d ≤ 1 / 2 → d - c = 1 / 2 →
      ∫ ξ in Ioo c d, ((jumpPoly p D).eval ξ) ^ 2 ≤ (1 / 2 : ℝ) * M := by
    intro c d hc hd hlen
    have hint : IntegrableOn (fun ξ ↦ ((jumpPoly p D).eval ξ) ^ 2) (Ioo c d) :=
      ((poly_continuous _).pow 2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hmon := setIntegral_mono_on hint (integrableOn_const (C := M) (by simp))
      measurableSet_Ioo fun ξ hξ ↦ hpt ξ ⟨lt_of_le_of_lt hc hξ.1, lt_of_lt_of_le hξ.2 hd⟩
    rwa [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith), hlen] at hmon
  linarith [hbound_half (c := -1 / 2) (d := 0) le_rfl (by norm_num) (by norm_num),
    hbound_half (c := 0) (d := 1 / 2) (by norm_num) le_rfl (by norm_num)]

/-- Quantitative two-sided equivalence between `jumpQuadForm p D ≤ M` and coordinatewise bounds
`∀ k : Fin (p + 1), |D k| ≤ B` (Chapter 2, Section 2.3). -/
theorem jumpQuadForm_le_iff_entries_le (p : ℕ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      (∀ (D : Fin (p + 1) → ℝ) {M : ℝ}, 0 ≤ M →
        jumpQuadForm p D ≤ M → ∀ k : Fin (p + 1), |D k| ≤ c₁ * Real.sqrt M) ∧
      (∀ (D : Fin (p + 1) → ℝ) {B : ℝ}, 0 ≤ B →
        (∀ k : Fin (p + 1), |D k| ≤ B) → jumpQuadForm p D ≤ c₂ * B ^ 2) := by
  obtain ⟨c, hc_pos, hcoerc⟩ := exists_pos_mul_sum_sq_le_jumpQuadForm p
  refine ⟨1 / Real.sqrt c, (p + 1 : ℝ) ^ 2, by positivity, by positivity, ?_, ?_⟩
  · intro D M hM hQ k
    have hk_sq : c * (D k) ^ 2 ≤ M :=
      (mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ ↦ sq_nonneg (D j))
        (Finset.mem_univ k)) hc_pos.le).trans ((hcoerc D).trans hQ)
    rw [← Real.sqrt_sq_eq_abs, one_div, inv_mul_eq_div, ← Real.sqrt_div hM]
    exact Real.sqrt_le_sqrt ((le_div_iff₀' hc_pos).mpr hk_sq)
  · intro D B _ hD
    have hsum : ∑ k : Fin (p + 1), (D k) ^ 2 ≤ (p + 1 : ℝ) * B ^ 2 :=
      (Finset.sum_le_sum (f := fun k : Fin (p + 1) ↦ (D k) ^ 2) (g := fun _ : Fin (p + 1) ↦ B ^ 2)
        fun k _ ↦ by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hD k) 2).trans_eq
        (by simp)
    exact (jumpQuadForm_le_mul_sum_sq p D).trans
      ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring))

/-- Family equivalence: uniform boundedness of `Q(D_i)` across any index set `ι` is equivalent
to uniform boundedness of all coordinate entries `|D_i^k|`. -/
theorem bounded_jumpQuadForm_iff_bounded_entries {ι : Type*} (p : ℕ)
    (D : ι → Fin (p + 1) → ℝ) :
    (∃ M : ℝ, ∀ i : ι, jumpQuadForm p (D i) ≤ M) ↔
      (∃ B : ℝ, ∀ (i : ι) (k : Fin (p + 1)), |D i k| ≤ B) := by
  obtain ⟨c₁, c₂, _, _, hfwd, hbwd⟩ := jumpQuadForm_le_iff_entries_le p
  exact ⟨fun ⟨M, hM⟩ ↦ ⟨c₁ * Real.sqrt (max M 0), fun i k ↦
      hfwd (D i) (le_max_right M 0) ((hM i).trans (le_max_left M 0)) k⟩,
    fun ⟨B, hB⟩ ↦ ⟨c₂ * (max B 0) ^ 2, fun i ↦
      hbwd (D i) (le_max_right B 0) fun k ↦ (hB i k).trans (le_max_left B 0)⟩⟩

/-- Concluding necessity corollary `(\ref{Hsmoothness})`: optimal `O(h^{p+1})` `L²` convergence
implies uniform boundedness `∑_{i=1}^{N-1} h Q(D_i) ≤ M` and numerical `H^{p+1}`-smoothness
`IsNumericallyHp1Smooth a b uR`. -/
theorem numericallyHp1Smooth_of_optimal_L2 (p : ℕ) (C B : ℝ) :
    ∃ M ≥ 0, ∀ {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
      (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 (p + 1))
      (uR : PiecewisePoly p N),
      ‖Sobolev.weakDerivLpL a b 2 (p + 1) (p + 1) u‖ ≤ B →
      ‖Sobolev.weakDerivLpL a b 2 (p + 1) 0 u - evalPiecewisePolyLp hab hN 2 uR‖ ≤
        C * (Real.uniformMeshStep a b N) ^ (p + 1) →
      (∑ j : Fin (N - 1),
        Real.uniformMeshStep a b N *
          jumpQuadForm p ((spatialSmoothnessIndicator a b uR).D j)) ≤ M ∧
      IsNumericallyHp1Smooth a b uR := by
  obtain ⟨C₂, hC₂, hT2⟩ := necessity_L2 p
  obtain ⟨c, hc_pos, hcoerc⟩ := exists_pos_mul_sum_sq_le_jumpQuadForm p
  let M : ℝ := (max (C + C₂ * B) 0) ^ 2
  refine ⟨M, sq_nonneg _, fun {a b} hab {N} hN u uR huB hopt ↦ ?_⟩
  let h := Real.uniformMeshStep a b N; have hh : 0 < h := Real.uniformMeshStep_pos hab hN
  let S := ∑ j : Fin (N - 1), h * jumpQuadForm p ((spatialSmoothnessIndicator a b uR).D j)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ mul_nonneg hh.le (jumpQuadForm_nonneg p _)
  have hcancel : Real.sqrt S - C₂ * ‖Sobolev.weakDerivLpL a b 2 (p + 1) (p + 1) u‖ ≤ C := by
    have hlow := (hT2 hab hN u uR).trans hopt; rw [mul_comm C (h ^ (p + 1))] at hlow
    exact le_of_mul_le_mul_left hlow (pow_pos hh (p + 1))
  have hsqrt_le : Real.sqrt S ≤ max (C + C₂ * B) 0 :=
    (by nlinarith [hcancel, huB, hC₂] : Real.sqrt S ≤ C + C₂ * B).trans (le_max_left _ 0)
  have hSM : S ≤ M := by
    dsimp [M]; rw [← Real.sq_sqrt hS_nn]; exact pow_le_pow_left₀ (Real.sqrt_nonneg S) hsqrt_le 2
  refine ⟨hSM, ?_⟩
  rw [isNumericallyHp1Smooth_def]; refine ⟨Real.sqrt (M / c), ?_⟩
  rw [Real.sq_sqrt (div_nonneg (sq_nonneg _) hc_pos.le)]
  have hsum_le : c * ∑ j : Fin (N - 1), h * ∑ k : Fin (p + 1),
      ((spatialSmoothnessIndicator a b uR).D j k) ^ 2 ≤ S := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← mul_assoc, mul_comm c h, mul_assoc]; exact mul_le_mul_of_nonneg_left (hcoerc _) hh.le
  exact (le_div_iff₀' hc_pos).mpr (hsum_le.trans hSM)

/-- Concluding necessity corollary `(\ref{HHsmoothness})`: optimal `O(h^{p+1})` `L¹` convergence
implies uniform boundedness `∑_{i=1}^{N-1} h √Q(D_i) ≤ M` and numerical `W^{p+1}_1`-smoothness
`IsNumericallyWp1OneSmooth a b uR`. -/
theorem numericallyWp1OneSmooth_of_optimal_L1 (p : ℕ) (C B : ℝ) :
    ∃ M ≥ 0, ∀ {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
      (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 1 (p + 1))
      (uR : PiecewisePoly p N),
      ‖Sobolev.weakDerivLpL a b 1 (p + 1) (p + 1) u‖ ≤ B →
      ‖Sobolev.weakDerivLpL a b 1 (p + 1) 0 u - evalPiecewisePolyLp hab hN 1 uR‖ ≤
        C * (Real.uniformMeshStep a b N) ^ (p + 1) →
      (∑ j : Fin (N - 1),
        Real.uniformMeshStep a b N *
          Real.sqrt (jumpQuadForm p ((spatialSmoothnessIndicator a b uR).D j))) ≤ M ∧
      IsNumericallyWp1OneSmooth a b uR := by
  obtain ⟨C₁, C₁₂, hC₁, hC₁₂, hT1⟩ := necessity_L1 p
  obtain ⟨c₁, _, hc₁, _, hfwd, _⟩ := jumpQuadForm_le_iff_entries_le p
  let M : ℝ := max ((C + C₁ * B) / C₁₂) 0
  refine ⟨M, le_max_right _ 0, fun {a b} hab {N} hN u uR huB hopt ↦ ?_⟩
  let h := Real.uniformMeshStep a b N; have hh : 0 < h := Real.uniformMeshStep_pos hab hN
  let S := ∑ j : Fin (N - 1),
    h * Real.sqrt (jumpQuadForm p ((spatialSmoothnessIndicator a b uR).D j))
  have hcancel : C₁₂ * S - C₁ * ‖Sobolev.weakDerivLpL a b 1 (p + 1) (p + 1) u‖ ≤ C := by
    have hlow := (hT1 hab hN u uR).trans hopt; rw [mul_comm C (h ^ (p + 1))] at hlow
    exact le_of_mul_le_mul_left hlow (pow_pos hh (p + 1))
  have hSM : S ≤ M :=
    ((le_div_iff₀' hC₁₂).mpr (by nlinarith [hcancel, huB, hC₁])).trans (le_max_left _ 0)
  refine ⟨hSM, ?_⟩
  rw [isNumericallyWp1OneSmooth_def]; refine ⟨((p + 1 : ℝ) * c₁) * M, ?_⟩
  have hsum_le : ∑ j : Fin (N - 1), h * ∑ k : Fin (p + 1),
      |(spatialSmoothnessIndicator a b uR).D j k| ≤ ((p + 1 : ℝ) * c₁) * S := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    have hk_bound : ∑ k : Fin (p + 1), |(spatialSmoothnessIndicator a b uR).D j k| ≤
        ((p + 1 : ℝ) * c₁) * Real.sqrt (jumpQuadForm p ((spatialSmoothnessIndicator a b uR).D j)) :=
      (Finset.sum_le_sum fun k _ ↦ hfwd _ (jumpQuadForm_nonneg p _) le_rfl k).trans_eq
        (by simp [mul_assoc])
    exact (mul_le_mul_of_nonneg_left hk_bound hh.le).trans_eq (by ring)
  exact hsum_le.trans (mul_le_mul_of_nonneg_left hSM (by positivity))

/-- Concluding necessity corollary `(\ref{Csmoothness})`: optimal `O(h^{p+1})` `L^∞` convergence
implies `Q(D_i) ≤ M`, `|D_i^k| ≤ C'`, and `|J_i^k| ≤ C' h^{p+1-k}` for all interior nodes
`1 ≤ i ≤ N - 1` and all `0 ≤ k ≤ p`. -/
theorem numericallyWp1InftySmooth_of_optimal_Linfty (p : ℕ) (C B : ℝ) :
    ∃ M C' : ℝ, 0 ≤ M ∧ 0 ≤ C' ∧
      ∀ {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
        (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ ⊤ (p + 1))
        (uR : PiecewisePoly p N),
        ‖Sobolev.weakDerivLpL a b ⊤ (p + 1) (p + 1) u‖ ≤ B →
        ‖Sobolev.weakDerivLpL a b ⊤ (p + 1) 0 u - evalPiecewisePolyLp hab hN ⊤ uR‖ ≤
          C * (Real.uniformMeshStep a b N) ^ (p + 1) →
        (∀ j : Fin (N - 1),
          jumpQuadForm p ((spatialSmoothnessIndicator a b uR).D j) ≤ M) ∧
        (∀ (j : Fin (N - 1)) (k : Fin (p + 1)),
          |(spatialSmoothnessIndicator a b uR).D j k| ≤ C') ∧
        (∀ (j : Fin (N - 1)) (k : Fin (p + 1)),
          |derivJump a b uR (j.1 + 1) (by omega) k.1| ≤
            C' * (Real.uniformMeshStep a b N) ^ (p + 1 - k.1)) := by
  obtain ⟨C_infty, hC_inf, hT8⟩ := necessity_Linfty p
  obtain ⟨c₁, _, hc₁, _, hfwd, _⟩ := jumpQuadForm_le_iff_entries_le p
  let M : ℝ := (max (C + C_infty * B) 0) ^ 2; let C' : ℝ := c₁ * Real.sqrt M
  refine ⟨M, C', sq_nonneg _, mul_nonneg hc₁.le (Real.sqrt_nonneg M),
    fun {a b} hab {N} hN u uR huB hopt ↦ ?_⟩
  let h := Real.uniformMeshStep a b N; have hh : 0 < h := Real.uniformMeshStep_pos hab hN
  have hQ : ∀ j : Fin (N - 1), jumpQuadForm p ((spatialSmoothnessIndicator a b uR).D j) ≤ M := by
    intro j
    have hcancel : Real.sqrt (jumpQuadForm p ((spatialSmoothnessIndicator a b uR).D j)) -
        C_infty * ‖Sobolev.weakDerivLpL a b ⊤ (p + 1) (p + 1) u‖ ≤ C := by
      have hlow := (hT8 hab hN u uR j).trans hopt; rw [mul_comm C (h ^ (p + 1))] at hlow
      exact le_of_mul_le_mul_left hlow (pow_pos hh (p + 1))
    have hsqrt_le : Real.sqrt (jumpQuadForm p ((spatialSmoothnessIndicator a b uR).D j)) ≤
        max (C + C_infty * B) 0 :=
      (by nlinarith [hcancel, huB, hC_inf] :
        Real.sqrt (jumpQuadForm p ((spatialSmoothnessIndicator a b uR).D j)) ≤
          C + C_infty * B).trans (le_max_left _ 0)
    dsimp [M]; rw [← Real.sq_sqrt (jumpQuadForm_nonneg p _)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
  have hD : ∀ (j : Fin (N - 1)) (k : Fin (p + 1)),
      |(spatialSmoothnessIndicator a b uR).D j k| ≤ C' := fun j k ↦ hfwd _ (sq_nonneg _) (hQ j) k
  refine ⟨hQ, hD, fun j k ↦ ?_⟩
  have hDk := hD j k
  rw [spatialSmoothnessIndicator_D, cellIndicatorD_apply, scaledDerivJump_def, abs_div,
    abs_of_pos (pow_pos hh (p + 1 - k.1))] at hDk
  exact (div_le_iff₀ (pow_pos hh (p + 1 - k.1))).mp hDk

private lemma iteratedDeriv_poly_eval_eq_factorial_mul_taylor_coeff (P : ℝ[X]) (x₀ : ℝ) (k : ℕ) :
    ((Polynomial.derivative^[k]) P).eval x₀ =
      (k.factorial : ℝ) * (Polynomial.taylor x₀ P).coeff k := by
  have h1 : (k.factorial : ℝ) * (Polynomial.hasseDeriv k P).eval x₀ =
      ((Polynomial.derivative^[k]) P).eval x₀ := by
    simpa [nsmul_eq_mul] using congr_arg (Polynomial.eval x₀)
      (congr_fun (Polynomial.factorial_smul_hasseDeriv (R := ℝ) k) P)
  rw [Polynomial.taylor_coeff]; exact h1.symm

private lemma iteratedDeriv_poly_add (n : ℕ) (R₁ R₂ : ℝ[X]) :
    (Polynomial.derivative^[n]) (R₁ + R₂) =
      (Polynomial.derivative^[n]) R₁ + (Polynomial.derivative^[n]) R₂ := by
  induction n generalizing R₁ R₂ with
  | zero => rfl
  | succ n ih => simp [Function.iterate_succ_apply, Polynomial.derivative_add, ih]

private lemma exists_poly_deriv_zero_le_int_unit (p : ℕ) :
    ∃ K > 0, ∀ (Q : Polynomial.degreeLE ℝ p) (k : Fin (p + 1)),
      |((Polynomial.derivative^[k.1]) Q.1).eval 0| ≤
        K * ∫ ξ in Ioo (0 : ℝ) 1, |Q.1.eval ξ| := by
  let V := Fin (p + 1) → ℝ
  let f : V → ℝ := fun a ↦ ∫ ξ in Ioo (0 : ℝ) 1, |(coeffToDegLE p a).1.eval ξ|
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]; intro a₀; rw [Metric.continuousAt_iff]; intro ε hε
    refine ⟨ε / (p + 1 : ℝ), div_pos hε (by positivity), fun a ha ↦ ?_⟩
    have hint : ∀ v : V, IntegrableOn (fun ξ ↦ |(coeffToDegLE p v).1.eval ξ|) (Ioo (0 : ℝ) 1) :=
      fun _ ↦ (poly_continuous _).abs.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hsub_eq : f a - f a₀ =
        ∫ ξ in Ioo (0 : ℝ) 1, (|(coeffToDegLE p a).1.eval ξ| - |(coeffToDegLE p a₀).1.eval ξ|) :=
      (integral_sub (hint a) (hint a₀)).symm
    have hbound : ∀ ξ ∈ Ioo (0 : ℝ) 1,
        ‖|(coeffToDegLE p a).1.eval ξ| - |(coeffToDegLE p a₀).1.eval ξ|‖ ≤
          (p + 1 : ℝ) * dist a a₀ := fun ξ hξ ↦ by
      have htri : |(|(coeffToDegLE p a).1.eval ξ| - |(coeffToDegLE p a₀).1.eval ξ|)| ≤
          |(coeffToDegLE p (a - a₀)).1.eval ξ| := by
        rw [map_sub, Submodule.coe_sub, Polynomial.eval_sub]; exact abs_abs_sub_abs_le _ _
      have hξ_abs : |ξ| ≤ 1 := abs_le.mpr ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
      have hsum : |(coeffToDegLE p (a - a₀)).1.eval ξ| ≤ (p + 1 : ℝ) * dist a a₀ := by
        rw [coeffToDegLE_apply, Polynomial.eval_finsetSum]
        calc |∑ k : Fin (p + 1), ((a - a₀) k • Polynomial.X ^ k.1).eval ξ|
            ≤ ∑ _ : Fin (p + 1), dist a a₀ :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ by
                rw [Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_pow, Polynomial.eval_X,
                  abs_mul, abs_pow]
                exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg _) hξ_abs)
                  (abs_nonneg _)).trans
                  (by rw [mul_one, dist_eq_norm]; exact norm_le_pi_norm (a - a₀) k))
          _ = (p + 1 : ℝ) * dist a a₀ := by simp
      simpa [Real.norm_eq_abs] using htri.trans hsum
    have hb : ‖∫ ξ in Ioo (0 : ℝ) 1,
        (|(coeffToDegLE p a).1.eval ξ| - |(coeffToDegLE p a₀).1.eval ξ|)‖ ≤
        ((p + 1 : ℝ) * dist a a₀) * volume.real (Ioo (0 : ℝ) 1) :=
      norm_setIntegral_le_of_norm_le_const measure_Ioo_lt_top hbound
    rw [measureReal_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal zero_le_one,
      mul_one, ← hsub_eq, Real.norm_eq_abs] at hb
    rw [Real.dist_eq]
    exact hb.trans_lt ((mul_lt_mul_of_pos_left ha (by positivity)).trans_eq
      (mul_div_cancel₀ ε (by positivity)))
  have hS_ne : (Metric.sphere (0 : V) 1).Nonempty := by
    let v₀ : V := fun _ ↦ 1
    have hv₀ : v₀ ≠ 0 := fun h ↦ by have h0 : (1 : ℝ) = 0 := congr_fun h 0; norm_num at h0
    exact ⟨‖v₀‖⁻¹ • v₀, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]⟩
  obtain ⟨u₁, hu₁, hmin⟩ := (isCompact_sphere (0 : V) 1).exists_isMinOn hS_ne hf_cont.continuousOn
  have hm_pos : 0 < f u₁ := by
    refine lt_of_le_of_ne (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ abs_nonneg _)
      fun hzero ↦ ?_
    have hae : (fun ξ ↦ |(coeffToDegLE p u₁).1.eval ξ|) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 :=
      (setIntegral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
        ((poly_continuous _).abs.continuousOn.integrableOn_Icc.mono_set
          Ioo_subset_Icc_self)).mp hzero.symm
    have hcont := poly_continuous (coeffToDegLE p u₁).1
    have hzero_Ioo : ∀ ξ ∈ Ioo (0 : ℝ) 1, (coeffToDegLE p u₁).1.eval ξ = 0 := by
      intro ξ hξ; by_contra hne
      have hU_pos : 0 < volume ((fun x ↦ (coeffToDegLE p u₁).1.eval x) ⁻¹' {0}ᶜ ∩ Ioo (0 : ℝ) 1) :=
        ((hcont.isOpen_preimage _ isClosed_singleton.isOpen_compl).inter isOpen_Ioo).measure_pos
          volume ⟨ξ, hne, hξ⟩
      have hae' : volume ({x | |(coeffToDegLE p u₁).1.eval x| ≠ 0} ∩ Ioo (0 : ℝ) 1) = 0 := by
        rw [Filter.EventuallyEq, ae_iff] at hae; simp only [Pi.zero_apply] at hae
        rwa [Measure.restrict_apply' measurableSet_Ioo] at hae
      exact hU_pos.ne' (measure_mono_null (fun x hx ↦
        Set.mem_inter (abs_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hx.1)) hx.2) hae')
    have hp0 : coeffToDegLE p u₁ = 0 := Subtype.ext <| Polynomial.eq_zero_of_infinite_isRoot _
      ((Ioo_infinite (by norm_num : (0 : ℝ) < 1)).mono fun ξ hξ ↦ hzero_Ioo ξ hξ)
    have hu₁0 : u₁ = 0 := (coeffToDegLE p).injective (hp0.trans (map_zero _).symm)
    have hnorm : ‖u₁‖ = 1 := by simpa [Metric.mem_sphere] using hu₁
    simp [hu₁0] at hnorm
  let K : ℝ := (p.factorial : ℝ) / f u₁
  refine ⟨K, div_pos (by positivity) hm_pos, fun Q k ↦ ?_⟩
  let a : V := (coeffToDegLE p).symm Q
  have haQ : coeffToDegLE p a = Q := (coeffToDegLE p).apply_symm_apply Q
  have hderiv_coeff : ((Polynomial.derivative^[k.1]) Q.1).eval 0 = (k.1.factorial : ℝ) * a k := by
    rw [iteratedDeriv_poly_eval_eq_factorial_mul_taylor_coeff, Polynomial.taylor_zero', ← haQ,
      coeffToDegLE_apply, LinearMap.id_apply, Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [(Fin.val_ne_of_ne hjk).symm]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  have hfac_le : (k.1.factorial : ℝ) ≤ (p.factorial : ℝ) :=
    Nat.cast_le.mpr (Nat.factorial_le (Nat.lt_succ_iff.mp k.2))
  have hf_smul : ∀ {r : ℝ}, 0 ≤ r → ∀ v : V, f (r • v) = r * f v := fun {r} hr v ↦ by
    dsimp only [f]; simp only [map_smul, SetLike.val_smul, Polynomial.eval_smul, smul_eq_mul,
      abs_mul, abs_of_nonneg hr, integral_const_mul]
  rw [← haQ]
  by_cases ha0 : a = 0
  · simp [ha0]
  · have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha0
    let u : V := ‖a‖⁻¹ • a
    have hu_mem : u ∈ Metric.sphere (0 : V) 1 := by simp [u, norm_smul, inv_mul_cancel₀ hna.ne']
    have ha_eq : a = ‖a‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hna.ne']
    have hf_lb : ‖a‖ * f u₁ ≤ f a := by
      conv_rhs => rw [ha_eq, hf_smul hna.le u]
      exact mul_le_mul_of_nonneg_left (hmin hu_mem) hna.le
    rw [haQ, hderiv_coeff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < k.1.factorial), ← haQ]
    have hcoeff_le : |a k| ≤ ‖a‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm a k
    exact (mul_le_mul hfac_le hcoeff_le (abs_nonneg _) (by positivity)).trans
      ((show (p.factorial : ℝ) * ‖a‖ = K * (‖a‖ * f u₁) by
        simp only [K]; field_simp [hm_pos.ne']).le.trans
        (mul_le_mul_of_nonneg_left hf_lb (div_nonneg (by positivity) hm_pos.le)))

private lemma iteratedDeriv_comp_affine_zero (P : ℝ[X]) (x_i h : ℝ) :
    ∀ k : ℕ,
      ((Polynomial.derivative^[k])
        (P.comp (Polynomial.C h * Polynomial.X + Polynomial.C x_i))).eval 0 =
        h ^ k * ((Polynomial.derivative^[k]) P).eval x_i
  | 0 => by simp [add_comm]
  | k + 1 => by
      have hderiv : Polynomial.derivative
          (P.comp (Polynomial.C h * Polynomial.X + Polynomial.C x_i)) =
          h • (Polynomial.derivative P).comp
            (Polynomial.C h * Polynomial.X + Polynomial.C x_i) := by
        rw [Polynomial.derivative_comp, Polynomial.derivative_add, Polynomial.derivative_C_mul_X,
          Polynomial.derivative_C, add_zero, Polynomial.smul_eq_C_mul]
      have hsmul : ∀ (n : ℕ) (R : ℝ[X]),
          (Polynomial.derivative^[n]) (h • R) = h • (Polynomial.derivative^[n]) R := fun n ↦
        Nat.recOn n (fun _ ↦ rfl) fun n ih R ↦ by simp [Function.iterate_succ_apply', ih]
      rw [Function.iterate_succ_apply Polynomial.derivative k _, hderiv, hsmul,
        Polynomial.eval_smul, smul_eq_mul, Function.iterate_succ_apply Polynomial.derivative k P,
        iteratedDeriv_comp_affine_zero (Polynomial.derivative P) x_i h k, pow_succ']
      ring

private lemma integral_Ioo_unit_affine (f : ℝ → ℝ) (x₀ : ℝ) {h : ℝ} (hh : 0 < h) :
    ∫ x in Ioo x₀ (x₀ + h), f x = h * ∫ ξ in Ioo (0 : ℝ) 1, f (x₀ + h * ξ) := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith), ← intervalIntegral.integral_of_le zero_le_one]
  have hsub := intervalIntegral.integral_comp_mul_add f hh.ne' x₀ (a := 0) (b := 1)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, add_comm (h * _)] at hsub
  rw [hsub, add_comm h x₀]; field_simp [hh.ne']

private lemma uniformMeshNode_mem_Icc {a b : ℝ} (hab : a < b) {N m : ℕ} (hm : m ≤ N) :
    Real.uniformMeshNode a b N m ∈ Icc a b := by
  rw [← dualNodeIcc_val hab N ⟨m, Nat.lt_succ_of_le hm⟩]
  exact (dualNodeIcc hab N ⟨m, Nat.lt_succ_of_le hm⟩).2

/-- Full numerical `W^{p+1}_∞`-smoothness (`IsNumericallyWp1InftySmooth a b uR`) under optimal
`O(h^{p+1})` `L^∞` convergence on `[a, b]`, with uniform bound `M_infty` independent of `N` and
`uR`. -/
theorem isNumericallyWp1InftySmooth_of_optimal_Linfty {a b : ℝ} (hab : a < b) (p : ℕ)
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ ⊤ (p + 1)) (C : ℝ) :
    ∃ M_infty : ℝ, ∀ {N : ℕ} (hN : 1 ≤ N) (uR : PiecewisePoly p N),
      ‖Sobolev.weakDerivLpL a b ⊤ (p + 1) 0 u - evalPiecewisePolyLp hab hN ⊤ uR‖ ≤
        C * (Real.uniformMeshStep a b N) ^ (p + 1) →
      (∀ (i : Fin N) (k : Fin (p + 1)),
        |(spatialSmoothnessIndicator a b uR).M i k| ≤ M_infty) ∧
      (∀ (j : Fin (N - 1)) (k : Fin (p + 1)),
        |(spatialSmoothnessIndicator a b uR).D j k| ≤ M_infty) ∧
      IsNumericallyWp1InftySmooth a b uR := by
  let B := ‖Sobolev.weakDerivLpL a b ⊤ (p + 1) (p + 1) u‖
  obtain ⟨_, C', _, _, hD_all⟩ := numericallyWp1InftySmooth_of_optimal_Linfty p C B
  obtain ⟨K, hK_pos, hK⟩ := exists_poly_deriv_zero_le_int_unit p
  let M_u : ℝ := Finset.univ.sup' Finset.univ_nonempty fun k : Fin (p + 1) ↦
    ‖Sobolev.nthDerivReprL hab p k.1 (Nat.le_of_lt_succ k.2) u‖
  let R : ℝ := max (b - a) 1
  let M_M : ℝ := M_u + K * (max C 0 + (1 / (p.factorial : ℝ)) * B) * R ^ (p + 1)
  refine ⟨max M_M C', fun {N} hN uR hopt ↦ ?_⟩
  let h := Real.uniformMeshStep a b N; have hh : 0 < h := Real.uniformMeshStep_pos hab hN
  have hh_le : h ≤ R := ((Real.uniformMeshStep_def a b N).trans_le
    (div_le_self (sub_nonneg.mpr hab.le) (Nat.one_le_cast.mpr hN))).trans (le_max_left _ _)
  have hD : ∀ (j : Fin (N - 1)) (k : Fin (p + 1)),
      |(spatialSmoothnessIndicator a b uR).D j k| ≤ max M_M C' :=
    fun j k ↦ ((hD_all hab hN u uR le_rfl hopt).2.1 j k).trans (le_max_right M_M C')
  have hM : ∀ (i : Fin N) (k : Fin (p + 1)),
      |(spatialSmoothnessIndicator a b uR).M i k| ≤ max M_M C' := by
    intro i k
    let x_i : Icc a b := dualNodeIcc hab N ⟨i.1, Nat.lt_succ_of_lt i.2⟩
    let T_i : Polynomial.degreeLE ℝ p :=
      ⟨Sobolev.taylorPoly hab p u x_i, Sobolev.taylorPoly_mem_degreeLE hab p u x_i⟩
    let P : Polynomial.degreeLE ℝ p := uR i - T_i
    let Q : Polynomial.degreeLE ℝ p :=
      ⟨P.1.comp (Polynomial.C h * Polynomial.X + Polynomial.C x_i.1), by
        rw [Polynomial.mem_degreeLE]
        refine Polynomial.degree_le_natDegree.trans (Nat.cast_le.mpr ?_)
        have hlin : (Polynomial.C h * Polynomial.X + Polynomial.C x_i.1).natDegree ≤ 1 :=
          Polynomial.natDegree_le_of_degree_le ((Polynomial.degree_add_le _ _).trans
            (max_le (Polynomial.degree_C_mul_X_le h) (Polynomial.degree_C_le.trans zero_le_one)))
        exact Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul_left _ hlin).trans
          (by simpa using Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp P.2)))⟩
    have hcell_sub : Ioo (Real.uniformMeshNode a b N i.1)
        (Real.uniformMeshNode a b N (i.1 + 1)) ⊆ Ioo a b := fun x hx ↦
      ⟨lt_of_le_of_lt (uniformMeshNode_mem_Icc hab (Nat.le_of_lt i.2)).1 hx.1,
       lt_of_lt_of_le hx.2 (uniformMeshNode_mem_Icc hab (Nat.succ_le_of_lt i.2)).2⟩
    have hae_P : ∀ᵐ x ∂volume.restrict
        (Ioo (Real.uniformMeshNode a b N i.1) (Real.uniformMeshNode a b N (i.1 + 1))),
        |P.1.eval x| ≤ (max C 0 + (1 / (p.factorial : ℝ)) * B) * h ^ (p + 1) := by
      have hmem : ∀ᵐ x ∂volume.restrict
          (Ioo (Real.uniformMeshNode a b N i.1) (Real.uniformMeshNode a b N (i.1 + 1))),
          x ∈ Ioo (Real.uniformMeshNode a b N i.1) (Real.uniformMeshNode a b N (i.1 + 1)) := by
        rw [ae_restrict_iff' measurableSet_Ioo]; exact Filter.Eventually.of_forall fun _ hx ↦ hx
      filter_upwards
        [ae_restrict_of_ae_restrict_of_subset hcell_sub (Lp.ae_norm_le_norm_top
           (Sobolev.weakDerivLpL a b ⊤ (p + 1) 0 u - evalPiecewisePolyLp hab hN ⊤ uR)),
         ae_restrict_of_ae_restrict_of_subset hcell_sub (Lp.coeFn_sub
           (Sobolev.weakDerivLpL a b ⊤ (p + 1) 0 u) (evalPiecewisePolyLp hab hN ⊤ uR)),
         ae_restrict_of_ae_restrict_of_subset hcell_sub
           (Sobolev.weakDerivLpL_ae_eq_nthDerivReprL hab (Nat.zero_le p) u),
         ae_restrict_of_ae_restrict_of_subset hcell_sub
           (evalPiecewisePolyLp_coeFn_ae hab hN ⊤ uR), hmem] with x hxt hx1 hx2 hx3 hxI
      simp only [Pi.sub_apply, Real.norm_eq_abs] at hxt hx1
      rw [hx1, hx2, hx3, ← Sobolev.intervalRepr_def, evalPiecewisePoly_eq_on_Ioo hN uR i hxI] at hxt
      have hcd := Real.uniformMeshNode_strictMono hab hN (by omega : i.1 < i.1 + 1)
      have hx_i_mem : (x_i : ℝ) ∈ Icc (Real.uniformMeshNode a b N i.1)
          (Real.uniformMeshNode a b N (i.1 + 1)) := by
        rw [dualNodeIcc_val]; exact left_mem_Icc.mpr hcd.le
      have htay := Sobolev.abs_intervalRepr_sub_taylorPoly_le_top hab p u
        (uniformMeshNode_mem_Icc hab (Nat.le_of_lt i.2))
        (uniformMeshNode_mem_Icc hab (Nat.succ_le_of_lt i.2)) hcd (x₀ := x_i)
        hx_i_mem (Ioo_subset_Icc_self hxI)
      rw [Real.uniformMeshNode_succ_sub] at htay
      change |Sobolev.intervalRepr hab p u x - (Sobolev.taylorPoly hab p u x_i).eval x| ≤
        h ^ (p + 1) / (p.factorial : ℝ) * B at htay
      have hopt' : |Sobolev.intervalRepr hab p u x - (uR i).1.eval x| ≤ max C 0 * h ^ (p + 1) :=
        hxt.trans (hopt.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)))
      have heq : P.1.eval x =
          (Sobolev.intervalRepr hab p u x - (Sobolev.taylorPoly hab p u x_i).eval x) -
            (Sobolev.intervalRepr hab p u x - (uR i).1.eval x) := by
        simp [P, T_i, Polynomial.eval_sub]
      have habs :=
        abs_sub (Sobolev.intervalRepr hab p u x - (Sobolev.taylorPoly hab p u x_i).eval x)
          (Sobolev.intervalRepr hab p u x - (uR i).1.eval x)
      rw [heq]; linarith [show max C 0 * h ^ (p + 1) + h ^ (p + 1) / (p.factorial : ℝ) * B =
        (max C 0 + (1 / (p.factorial : ℝ)) * B) * h ^ (p + 1) by ring]
    have hQ_int : ∫ ξ in Ioo (0 : ℝ) 1, |Q.1.eval ξ| ≤
        (max C 0 + (1 / (p.factorial : ℝ)) * B) * h ^ (p + 1) := by
      have haff : ∫ x in Ioo (Real.uniformMeshNode a b N i.1)
          (Real.uniformMeshNode a b N (i.1 + 1)), |P.1.eval x| =
          h * ∫ ξ in Ioo (0 : ℝ) 1, |Q.1.eval ξ| := by
        have hsub := integral_Ioo_unit_affine (fun x ↦ |P.1.eval x|) x_i.1 hh
        have hR : x_i.1 + h = Real.uniformMeshNode a b N (i.1 + 1) := by
          simpa [x_i, h] using (Real.uniformMeshNode_succ_sub a b N i.1).symm ▸
            add_sub_cancel (Real.uniformMeshNode a b N i.1) (Real.uniformMeshNode a b N (i.1 + 1))
        rw [hR] at hsub; simpa [x_i, Q, Polynomial.eval_comp, add_comm] using hsub
      have hmon := setIntegral_mono_ae_restrict
        ((poly_continuous _).abs.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (integrableOn_const (C := _) (by simp)) hae_P
      rwa [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith [Real.uniformMeshNode_succ_sub a b N i.1]),
        Real.uniformMeshNode_succ_sub, haff, mul_le_mul_iff_right₀ hh] at hmon
    have hP_deriv : |((Polynomial.derivative^[k.1]) P.1).eval x_i.1| ≤
        K * (max C 0 + (1 / (p.factorial : ℝ)) * B) * R ^ (p + 1) := by
      have hQk := hK Q k
      rw [iteratedDeriv_comp_affine_zero P.1 x_i.1 h k.1, abs_mul,
        abs_of_pos (pow_pos hh k.1)] at hQk
      have hle1 := hQk.trans (mul_le_mul_of_nonneg_left hQ_int hK_pos.le)
      rw [show h ^ (p + 1) = h ^ k.1 * h ^ (p + 1 - k.1) by
        rw [← pow_add, show k.1 + (p + 1 - k.1) = p + 1 by omega]] at hle1
      have hcancel : |((Polynomial.derivative^[k.1]) P.1).eval x_i.1| ≤
          K * (max C 0 + (1 / (p.factorial : ℝ)) * B) * h ^ (p + 1 - k.1) :=
        le_of_mul_le_mul_left (by linarith [show K * ((max C 0 + (1 / (p.factorial : ℝ)) * B) *
            (h ^ k.1 * h ^ (p + 1 - k.1))) =
          h ^ k.1 * (K * (max C 0 + (1 / (p.factorial : ℝ)) * B) * h ^ (p + 1 - k.1)) by ring])
          (pow_pos hh k.1)
      exact hcancel.trans (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hh.le hh_le _).trans
        (pow_le_pow_right₀ (le_max_right _ 1) (Nat.sub_le _ _))) (by positivity))
    have hTi_deriv : ((Polynomial.derivative^[k.1]) T_i.1).eval x_i.1 =
        Sobolev.nthDerivReprL hab p k.1 (Nat.le_of_lt_succ k.2) u x_i := by
      rw [iteratedDeriv_poly_eval_eq_factorial_mul_taylor_coeff]
      have hTaylor_id : Polynomial.taylor x_i.1 T_i.1 = ∑ j : Fin (p + 1),
          Polynomial.C (Sobolev.nthDerivReprL hab p j.1 (Nat.le_of_lt_succ j.2) u x_i /
            (j.1.factorial : ℝ)) * Polynomial.X ^ j.1 := by
        dsimp [T_i]; rw [Sobolev.taylorPoly_def, Polynomial.taylor_apply]
        simp [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
          Polynomial.sub_comp, Polynomial.X_comp]
      rw [hTaylor_id, Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
      · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one]
        field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k.1)]
      · intro j _ hjk
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, (Fin.val_ne_of_ne hjk).symm]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    have hM_eq : (spatialSmoothnessIndicator a b uR).M i k =
        ((Polynomial.derivative^[k.1]) P.1).eval x_i.1 +
          ((Polynomial.derivative^[k.1]) T_i.1).eval x_i.1 := by
      simp only [spatialSmoothnessIndicator_M, rightDerivTrace_def, x_i, dualNodeIcc_val,
        show (uR i).1 = P.1 + T_i.1 by simp [P], iteratedDeriv_poly_add, Polynomial.eval_add]
    have hu_le : |Sobolev.nthDerivReprL hab p k.1 (Nat.le_of_lt_succ k.2) u x_i| ≤ M_u :=
      (ContinuousMap.norm_coe_le_norm _ x_i).trans (Finset.le_sup' (fun j : Fin (p + 1) ↦
        ‖Sobolev.nthDerivReprL hab p j.1 (Nat.le_of_lt_succ j.2) u‖) (Finset.mem_univ k))
    rw [hM_eq, hTi_deriv]
    linarith [abs_add_le (((Polynomial.derivative^[k.1]) P.1).eval x_i.1)
      (Sobolev.nthDerivReprL hab p k.1 (Nat.le_of_lt_succ k.2) u x_i), le_max_left M_M C']
  exact ⟨hM, hD, isNumericallyWp1InftySmooth_def a b uR |>.mpr ⟨max M_M C', hM, hD⟩⟩
end
end
end Papers.arxiv_2610_12888
