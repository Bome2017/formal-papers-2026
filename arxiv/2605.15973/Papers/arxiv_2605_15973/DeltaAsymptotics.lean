module

/- Source paper attribution (adapted work):
Authors/Creators: Joaquín Menacho, Marta Pellicer, J. Solà-Morales
Title: On the rate of convergence to steady state in a linear chromatography model
Source: arXiv:2605.15973, https://arxiv.org/abs/2605.15973
Copyright (c) 2026 Joaquín Menacho, Marta Pellicer, J. Solà-Morales
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
  legalcode: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of Warranties: Provided without warranties (CC BY 4.0 Section 5).
Modifications: Adapted into a Lean 4 formalization from the source preprint;
  no endorsement by the original authors is implied. -/

public import Papers.arxiv_2605_15973.ZoneAsymptotics

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Return-Map Asymptotics, Divergence `Δ(λ) → +∞`, and Real Root Structure

Return-map trace and determinant asymptotics, `Δ(λ) → +∞` as `λ → ±∞`, continuity of `Δ`,
strict positivity of `Δ(λ)` on `[0, ∞)` in the dissipative regime, compactness of the real
eigenvalue set, and intermediate-value root existence corollaries (`arXiv:2605.15973`,
Section 3.1 and Appendix B).

## Main declarations

* `tendsto_exp_smul_returnMatrixReal_atBot`, `tendsto_exp_smul_returnMatrixReal_atTop`.
* `trace_returnMatrixReal_isBigOPlusOne_atBot`, `trace_returnMatrixReal_isBigOPlusOne_atTop`,
  `det_returnMatrixReal_isBigOPlusOne`.
* `charDeltaReal_isBigOPlusOne_atBot`, `charDeltaReal_isBigOPlusOne_atTop`,
  `tendsto_charDeltaReal_atBot_atTop`, `tendsto_charDeltaReal_atTop_atTop`.
* `continuous_charDelta`, `continuous_charDeltaReal`, `charDeltaReal_pos_of_pos`,
  `charDeltaReal_pos_of_nonneg`, `isCompact_charDeltaReal_zero_set`,
  `exists_extremal_charDeltaReal_zeros`, `exists_root_charDeltaReal_le_of_nonpos`,
  `exists_lt_root_charDeltaReal_of_neg`, `exists_two_neg_real_eigenvalues_of_neg`,
  `exists_second_real_eigenvalue_of_neg_below`.

## Source correspondence

* Section 3.1, `\eqref{traceminusinfty}`, `\eqref{traceplusinfty}`:
  `trace_returnMatrixReal_isBigOPlusOne_atBot`, `trace_returnMatrixReal_isBigOPlusOne_atTop`,
  `tendsto_charDeltaReal_atBot_atTop`, `tendsto_charDeltaReal_atTop_atTop`,
  `charDeltaReal_pos_of_nonneg`, `exists_two_neg_real_eigenvalues_of_neg`.
* Appendix B, `\eqref{eq:traceinfinity}`: `tendsto_exp_smul_returnMatrixReal_atBot`,
  `tendsto_exp_smul_returnMatrixReal_atTop`.
-/

@[expose] public section

namespace Papers.arxiv_2605_15973

open Filter MeasureTheory Set TopologicalSpace
open scoped Asymptotics Matrix Matrix.Norms.Operator Topology

private lemma tendsto_abs_atTop_atTop_real : Tendsto (fun x : ℝ ↦ |x|) atTop atTop :=
  tendsto_atTop.mpr fun b ↦ (eventually_ge_atTop (max b 0)).mono fun x hx ↦ by
    rw [abs_of_nonneg (le_trans (le_max_right b 0) hx)]
    exact le_trans (le_max_left b 0) hx

private lemma tendsto_abs_atBot_atTop_real : Tendsto (fun x : ℝ ↦ |x|) atBot atTop :=
  tendsto_atTop.mpr fun b ↦ (eventually_le_atBot (-max b 0)).mono fun x hx ↦ by
    have hx0 : x ≤ 0 := by linarith [le_max_right b 0]
    rw [abs_of_nonpos hx0]
    linarith [le_max_left b 0]

private lemma tendsto_neg_mul_atTop_atBot {c : ℝ} (hc : 0 < c)
    {l : Filter ℝ} {g : ℝ → ℝ} (hg : Tendsto g l atTop) :
    Tendsto (fun x ↦ -c * g x) l atBot :=
  tendsto_atBot.mpr fun B ↦ (tendsto_atTop.mp hg (-B / c)).mono fun x hx ↦ by
    have hmul := mul_le_mul_of_nonneg_left hx hc.le
    have hB : c * (-B / c) = -B := by field_simp [hc.ne']
    linarith

/-! ### 3. Asymptotics of `C(λ)`, `tr(C(λ))`, `det(C(λ))`, and `Δ(λ)` as `λ → ±∞` -/

private lemma tendsto_matrix_mul_fin2 {l : Filter ℝ} {A B : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {A₀ B₀ : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ r c, Tendsto (fun x ↦ A x r c) l (𝓝 (A₀ r c)))
    (hB : ∀ r c, Tendsto (fun x ↦ B x r c) l (𝓝 (B₀ r c))) (r c : Fin 2) :
    Tendsto (fun x ↦ (A x * B x) r c) l (𝓝 ((A₀ * B₀) r c)) := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  exact ((hA r 0).mul (hB 0 c)).add ((hA r 1).mul (hB 1 c))

private lemma portJumpMatrixReal_zero_zero (v : Fin 4 → ℝ) (i j : Fin 4) :
    portJumpMatrixReal v i j 0 0 = v i / v j := by
  have h := congrFun (congrFun (portJumpMatrixReal_map_ofReal v i j) 0) 0
  simpa using congrArg Complex.re h

private lemma portJumpMatrixReal_zero_one (v : Fin 4 → ℝ) (i j : Fin 4) :
    portJumpMatrixReal v i j 0 1 = 0 := by
  have h := congrFun (congrFun (portJumpMatrixReal_map_ofReal v i j) 0) 1
  simpa using congrArg Complex.re h

private lemma portJumpMatrixReal_one_zero (v : Fin 4 → ℝ) (i j : Fin 4) :
    portJumpMatrixReal v i j 1 0 = 0 := by
  have h := congrFun (congrFun (portJumpMatrixReal_map_ofReal v i j) 1) 0
  simpa using congrArg Complex.re h

private lemma portJumpMatrixReal_one_one (v : Fin 4 → ℝ) (i j : Fin 4) :
    portJumpMatrixReal v i j 1 1 = 1 := by
  have h := congrFun (congrFun (portJumpMatrixReal_map_ofReal v i j) 1) 1
  simpa using congrArg Complex.re h

/-- Scaled entrywise limit of the Poincaré return matrix `C(λ)` as `λ → -∞`. -/
theorem tendsto_exp_smul_returnMatrixReal_atBot {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i)
    {R P : ℝ} (hR : 0 < R) (hP : 0 < P) (r c : Fin 2) :
    Tendsto (fun lam ↦
        Real.exp (-(∑ i : Fin 4, 1 / v i) * |lam|) * returnMatrixReal v R P lam r c) atBot
      (𝓝 (Matrix.of
        ![![(v 1 * v 3) / (v 0 * v 2) * Real.exp (-R * P ^ 2 * ∑ i : Fin 4, 1 / v i), (0 : ℝ)],
          ![0, 0] ] r c)) := by
  let S : Fin 4 → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun i lam ↦
    Real.exp (-|lam| / v i) • fundamentalMatrixReal v R P i lam
  let L : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ := fun i ↦
    Matrix.of ![![Real.exp (-R * P ^ 2 / v i), (0 : ℝ)], ![0, 0] ]
  have hS : ∀ i r' c', Tendsto (fun lam ↦ S i lam r' c') atBot (𝓝 (L i r' c')) :=
    fun i r' c' ↦ tendsto_exp_smul_fundamentalMatrixReal_atBot hv hR hP i r' c'
  have hp1 : ∀ r' c', Tendsto (fun lam ↦ (S 0 lam * portJumpMatrixReal v 3 0) r' c') atBot
      (𝓝 ((L 0 * portJumpMatrixReal v 3 0) r' c')) :=
    tendsto_matrix_mul_fin2 (hS 0) (fun _ _ ↦ tendsto_const_nhds)
  have hp2 := tendsto_matrix_mul_fin2 hp1 (hS 3)
  have hp3 := tendsto_matrix_mul_fin2 hp2 (hS 2)
  have hp4 := tendsto_matrix_mul_fin2 hp3
    (fun r' c' ↦ tendsto_const_nhds (x := portJumpMatrixReal v 1 2 r' c'))
  have hp5 := tendsto_matrix_mul_fin2 hp4 (hS 1) r c
  have hlim_eq : (L 0 * portJumpMatrixReal v 3 0 * L 3 * L 2 *
        portJumpMatrixReal v 1 2 * L 1) r c =
      Matrix.of ![![(v 1 * v 3) / (v 0 * v 2) * Real.exp (-R * P ^ 2 * ∑ i : Fin 4, 1 / v i),
        (0 : ℝ)], ![0, 0] ] r c := by
    fin_cases r <;> fin_cases c
    · simp only [L, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        portJumpMatrixReal_zero_zero, portJumpMatrixReal_zero_one, portJumpMatrixReal_one_zero,
        portJumpMatrixReal_one_one]; dsimp
      simp only [mul_zero, zero_mul, add_zero, Fin.sum_univ_four, one_div]
      rw [show -R * P ^ 2 * ((v 0)⁻¹ + (v 1)⁻¹ + (v 2)⁻¹ + (v 3)⁻¹) =
        (-R * P ^ 2 / v 0) + (-R * P ^ 2 / v 1) + (-R * P ^ 2 / v 2) + (-R * P ^ 2 / v 3) by
        simp only [div_eq_mul_inv]; ring,
        Real.exp_add, Real.exp_add, Real.exp_add]
      field_simp [(hv 0).ne', (hv 2).ne']
    · simp only [L, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        portJumpMatrixReal_zero_one, portJumpMatrixReal_one_zero, portJumpMatrixReal_one_one]; dsimp
      ring
    · simp only [L, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        portJumpMatrixReal_zero_zero, portJumpMatrixReal_zero_one,
        portJumpMatrixReal_one_zero]; dsimp
      ring
    · simp only [L, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        portJumpMatrixReal_zero_one, portJumpMatrixReal_one_zero, portJumpMatrixReal_one_one]; dsimp
      ring
  rw [← hlim_eq]
  refine hp5.congr' (Eventually.of_forall fun lam ↦ ?_)
  dsimp only
  have hexp : Real.exp (-(∑ i : Fin 4, 1 / v i) * |lam|) =
      Real.exp (-|lam| / v 0) * Real.exp (-|lam| / v 3) *
        Real.exp (-|lam| / v 2) * Real.exp (-|lam| / v 1) := by
    rw [Fin.sum_univ_four, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have hmat : (S 0 lam * portJumpMatrixReal v 3 0 * S 3 lam * S 2 lam *
        portJumpMatrixReal v 1 2 * S 1 lam) =
      Real.exp (-(∑ i : Fin 4, 1 / v i) * |lam|) • returnMatrixReal v R P lam := by
    rw [returnMatrixReal_eq, hexp]
    dsimp [S]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1; ring
  simpa using congrFun (congrFun hmat r) c

/-- Scaled entrywise limit of the Poincaré return matrix `C(λ)` as `λ → +∞`. -/
theorem tendsto_exp_smul_returnMatrixReal_atTop {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i)
    {R P : ℝ} (hR : 0 < R) (hP : 0 < P) (r c : Fin 2) :
    Tendsto (fun lam ↦ Real.exp (-4 * lam) * returnMatrixReal v R P lam r c) atTop
      (𝓝 (Matrix.of ![![(0 : ℝ), 0], ![0, Real.exp (4 * R)] ] r c)) := by
  let S : Fin 4 → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun i lam ↦
    Real.exp (-lam) • fundamentalMatrixReal v R P i lam
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 0], ![0, Real.exp R] ]
  have hS : ∀ i r' c', Tendsto (fun lam ↦ S i lam r' c') atTop (𝓝 (L r' c')) :=
    fun i r' c' ↦ tendsto_exp_smul_fundamentalMatrixReal_atTop hv hR hP i r' c'
  have hp1 : ∀ r' c', Tendsto (fun lam ↦ (S 0 lam * portJumpMatrixReal v 3 0) r' c') atTop
      (𝓝 ((L * portJumpMatrixReal v 3 0) r' c')) :=
    tendsto_matrix_mul_fin2 (hS 0) (fun _ _ ↦ tendsto_const_nhds)
  have hp2 := tendsto_matrix_mul_fin2 hp1 (hS 3)
  have hp3 := tendsto_matrix_mul_fin2 hp2 (hS 2)
  have hp4 := tendsto_matrix_mul_fin2 hp3
    (fun r' c' ↦ tendsto_const_nhds (x := portJumpMatrixReal v 1 2 r' c'))
  have hp5 := tendsto_matrix_mul_fin2 hp4 (hS 1) r c
  have hlim_eq : (L * portJumpMatrixReal v 3 0 * L * L *
        portJumpMatrixReal v 1 2 * L) r c =
      Matrix.of ![![(0 : ℝ), 0], ![0, Real.exp (4 * R)] ] r c := by
    fin_cases r <;> fin_cases c
    · simp only [L, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        portJumpMatrixReal_zero_zero, portJumpMatrixReal_zero_one,
        portJumpMatrixReal_one_zero]; dsimp
      ring
    · simp only [L, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        portJumpMatrixReal_zero_one, portJumpMatrixReal_one_zero, portJumpMatrixReal_one_one]; dsimp
      ring
    · simp only [L, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        portJumpMatrixReal_zero_zero, portJumpMatrixReal_zero_one,
        portJumpMatrixReal_one_zero]; dsimp
      ring
    · simp only [L, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        portJumpMatrixReal_zero_one, portJumpMatrixReal_one_zero, portJumpMatrixReal_one_one]; dsimp
      rw [show 4 * R = R + R + R + R by ring, Real.exp_add, Real.exp_add, Real.exp_add]; ring
  rw [← hlim_eq]
  refine hp5.congr' (Eventually.of_forall fun lam ↦ ?_)
  dsimp only
  have hexp : Real.exp (-4 * lam) =
      Real.exp (-lam) * Real.exp (-lam) * Real.exp (-lam) * Real.exp (-lam) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hmat : (S 0 lam * portJumpMatrixReal v 3 0 * S 3 lam * S 2 lam *
        portJumpMatrixReal v 1 2 * S 1 lam) =
      Real.exp (-4 * lam) • returnMatrixReal v R P lam := by
    rw [returnMatrixReal_eq, hexp]
    dsimp [S]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1; ring
  simpa using congrFun (congrFun hmat r) c

/-- Exact positive limit of `exp(-(∑ 1/v_i) |λ|) * tr(C(λ))` as `λ → -∞`. -/
theorem tendsto_exp_mul_trace_returnMatrixReal_atBot {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i)
    {R P : ℝ} (hR : 0 < R) (hP : 0 < P) :
    Tendsto (fun lam ↦
        Real.exp (-(∑ i : Fin 4, 1 / v i) * |lam|) * (returnMatrixReal v R P lam).trace) atBot
      (𝓝 ((v 1 * v 3) / (v 0 * v 2) * Real.exp (-R * P ^ 2 * ∑ i : Fin 4, 1 / v i))) := by
  have h00 := tendsto_exp_smul_returnMatrixReal_atBot hv hR hP 0 0
  have h11 := tendsto_exp_smul_returnMatrixReal_atBot hv hR hP 1 1
  have hsum := h00.add h11
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero] at hsum
  refine hsum.congr' (Eventually.of_forall fun lam ↦ ?_)
  dsimp only; rw [Matrix.trace_fin_two]; ring

/-- Exact positive limit of `exp(-4 λ) * tr(C(λ))` as `λ → +∞`. -/
theorem tendsto_exp_mul_trace_returnMatrixReal_atTop {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i)
    {R P : ℝ} (hR : 0 < R) (hP : 0 < P) :
    Tendsto (fun lam ↦ Real.exp (-4 * lam) * (returnMatrixReal v R P lam).trace) atTop
      (𝓝 (Real.exp (4 * R))) := by
  have h00 := tendsto_exp_smul_returnMatrixReal_atTop hv hR hP 0 0
  have h11 := tendsto_exp_smul_returnMatrixReal_atTop hv hR hP 1 1
  have hsum := h00.add h11
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_add] at hsum
  refine hsum.congr' (Eventually.of_forall fun lam ↦ ?_)
  dsimp only; rw [Matrix.trace_fin_two]; ring

/-- `tr(C(λ)) = O^+(1) exp((∑_{i=1}^4 1/v_i) |λ|)` as `λ → -∞`. -/
theorem trace_returnMatrixReal_div_exp_isBigOPlusOne_atBot {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i)
    {R P : ℝ} (hR : 0 < R) (hP : 0 < P) :
    IsBigOPlusOne atBot fun lam ↦
      (returnMatrixReal v R P lam).trace / Real.exp ((∑ i : Fin 4, 1 / v i) * |lam|) := by
  have hc : 0 < (v 1 * v 3) / (v 0 * v 2) * Real.exp (-R * P ^ 2 * ∑ i : Fin 4, 1 / v i) :=
    mul_pos (div_pos (mul_pos (hv 1) (hv 3)) (mul_pos (hv 0) (hv 2))) (Real.exp_pos _)
  refine (isBigOPlusOne_of_tendsto_pos hc
    (tendsto_exp_mul_trace_returnMatrixReal_atBot hv hR hP)).congr ?_
  refine Eventually.of_forall fun lam ↦ ?_
  dsimp only
  rw [show -(∑ i : Fin 4, 1 / v i) * |lam| = -((∑ i : Fin 4, 1 / v i) * |lam|) by ring,
    Real.exp_neg, inv_mul_eq_div]

/-- `tr(C(λ)) = O^+(1) exp(4 λ)` as `λ → +∞`. -/
theorem trace_returnMatrixReal_div_exp_isBigOPlusOne_atTop {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i)
    {R P : ℝ} (hR : 0 < R) (hP : 0 < P) :
    IsBigOPlusOne atTop fun lam ↦
      (returnMatrixReal v R P lam).trace / Real.exp (4 * lam) := by
  refine (isBigOPlusOne_of_tendsto_pos (Real.exp_pos _)
    (tendsto_exp_mul_trace_returnMatrixReal_atTop hv hR hP)).congr ?_
  refine Eventually.of_forall fun lam ↦ ?_
  dsimp only
  rw [show -4 * lam = -(4 * lam) by ring, Real.exp_neg, inv_mul_eq_div]

/-- `det(C(λ)) = O^+(1) exp((∑_{i=1}^4 1/v_i - 4) |λ|)` as `λ → -∞`. -/
theorem det_returnMatrixReal_div_exp_isBigOPlusOne_atBot {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i)
    (R P : ℝ) :
    IsBigOPlusOne atBot fun lam ↦
      (returnMatrixReal v R P lam).det / Real.exp ((∑ i : Fin 4, 1 / v i - 4) * |lam|) := by
  let c := (v 1 * v 3) / (v 0 * v 2) * Real.exp (R * (4 - P ^ 2 * ∑ i : Fin 4, 1 / v i))
  have hc : 0 < c :=
    mul_pos (div_pos (mul_pos (hv 1) (hv 3)) (mul_pos (hv 0) (hv 2))) (Real.exp_pos _)
  refine (isBigOPlusOne_of_tendsto_pos hc tendsto_const_nhds).congr
    ((eventually_lt_atBot 0).mono fun lam hlam ↦ ?_)
  dsimp only [c]
  rw [det_returnMatrixReal hv, abs_of_neg hlam, Real.exp_add]
  have he : lam * (4 - ∑ i : Fin 4, 1 / v i) = (∑ i : Fin 4, 1 / v i - 4) * -lam := by ring
  rw [he]; field_simp [(Real.exp_pos _).ne']

/-- `det(C(λ)) = O^+(1) exp((4 - ∑_{i=1}^4 1/v_i) λ)` as `λ → +∞`. -/
theorem det_returnMatrixReal_div_exp_isBigOPlusOne_atTop {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i)
    (R P : ℝ) :
    IsBigOPlusOne atTop fun lam ↦
      (returnMatrixReal v R P lam).det / Real.exp ((4 - ∑ i : Fin 4, 1 / v i) * lam) := by
  let c := (v 1 * v 3) / (v 0 * v 2) * Real.exp (R * (4 - P ^ 2 * ∑ i : Fin 4, 1 / v i))
  have hc : 0 < c :=
    mul_pos (div_pos (mul_pos (hv 1) (hv 3)) (mul_pos (hv 0) (hv 2))) (Real.exp_pos _)
  refine (isBigOPlusOne_of_tendsto_pos hc tendsto_const_nhds).congr
    (Eventually.of_forall fun lam ↦ ?_)
  dsimp only [c]
  rw [det_returnMatrixReal hv, Real.exp_add, mul_comm lam]
  field_simp [(Real.exp_pos _).ne']

/-- Exact positive limit of `exp(-(∑ 1/v_i) |λ|) * Δ(λ)` as `λ → -∞`. -/
theorem tendsto_exp_mul_charDeltaReal_atBot {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i)
    {R P : ℝ} (hR : 0 < R) (hP : 0 < P) :
    Tendsto (fun lam ↦ Real.exp (-(∑ i : Fin 4, 1 / v i) * |lam|) * charDeltaReal v R P lam) atBot
      (𝓝 ((v 1 * v 3) / (v 0 * v 2) * Real.exp (-R * P ^ 2 * ∑ i : Fin 4, 1 / v i))) := by
  have htr := tendsto_exp_mul_trace_returnMatrixReal_atBot hv hR hP
  have hsum_pos : 0 < ∑ i : Fin 4, 1 / v i :=
    Finset.sum_pos (fun i _ ↦ one_div_pos.mpr (hv i)) Finset.univ_nonempty
  have hexp0 : Tendsto (fun lam ↦ Real.exp (-(∑ i : Fin 4, 1 / v i) * |lam|)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_mul_atTop_atBot hsum_pos tendsto_abs_atBot_atTop_real)
  have hdet0 : Tendsto (fun lam ↦
      Real.exp (-(∑ i : Fin 4, 1 / v i) * |lam|) * (returnMatrixReal v R P lam).det) atBot
      (𝓝 0) := by
    have he4 : Tendsto (fun lam ↦ Real.exp (-4 * |lam|)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_neg_mul_atTop_atBot (c := 4) (by norm_num) tendsto_abs_atBot_atTop_real)
    have hmul := he4.const_mul
      ((v 1 * v 3) / (v 0 * v 2) * Real.exp (R * (4 - P ^ 2 * ∑ i : Fin 4, 1 / v i)))
    rw [mul_zero] at hmul
    refine hmul.congr' ((eventually_lt_atBot 0).mono fun lam hlam ↦ ?_)
    dsimp only
    rw [det_returnMatrixReal hv]
    have hexp_eq : Real.exp (-(∑ i : Fin 4, 1 / v i) * |lam|) *
        Real.exp (lam * (4 - ∑ i : Fin 4, 1 / v i) +
          R * (4 - P ^ 2 * ∑ i : Fin 4, 1 / v i)) =
        Real.exp (-4 * |lam|) * Real.exp (R * (4 - P ^ 2 * ∑ i : Fin 4, 1 / v i)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; rw [abs_of_neg hlam]; ring
    linear_combination (v 1 * v 3) / (v 0 * v 2) * hexp_eq.symm
  have hall := (htr.sub hdet0).sub hexp0
  simp only [sub_zero] at hall
  refine hall.congr' (Eventually.of_forall fun lam ↦ ?_)
  dsimp only; rw [charDeltaReal_eq]; ring

/-- Exact positive limit of `exp(-4 λ) * Δ(λ)` as `λ → +∞`. -/
theorem tendsto_exp_mul_charDeltaReal_atTop {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i)
    {R P : ℝ} (hR : 0 < R) (hP : 0 < P) :
    Tendsto (fun lam ↦ Real.exp (-4 * lam) * charDeltaReal v R P lam) atTop
      (𝓝 (Real.exp (4 * R))) := by
  have htr := tendsto_exp_mul_trace_returnMatrixReal_atTop hv hR hP
  have hsum_pos : 0 < ∑ i : Fin 4, 1 / v i :=
    Finset.sum_pos (fun i _ ↦ one_div_pos.mpr (hv i)) Finset.univ_nonempty
  have hexp0 : Tendsto (fun lam ↦ Real.exp (-4 * lam)) atTop (𝓝 0) := by
    refine (Real.tendsto_exp_atBot.comp
      (tendsto_neg_mul_atTop_atBot (c := 4) (by norm_num) tendsto_abs_atTop_atTop_real)).congr' ?_
    exact (eventually_gt_atTop 0).mono fun lam hlam ↦ by
      dsimp only [Function.comp_apply]; rw [abs_of_pos hlam]
  have hdet0 : Tendsto (fun lam ↦
      Real.exp (-4 * lam) * (returnMatrixReal v R P lam).det) atTop (𝓝 0) := by
    have hes : Tendsto (fun lam ↦ Real.exp (-(∑ i : Fin 4, 1 / v i) * |lam|)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_neg_mul_atTop_atBot hsum_pos tendsto_abs_atTop_atTop_real)
    have hmul := hes.const_mul
      ((v 1 * v 3) / (v 0 * v 2) * Real.exp (R * (4 - P ^ 2 * ∑ i : Fin 4, 1 / v i)))
    rw [mul_zero] at hmul
    refine hmul.congr' ((eventually_gt_atTop 0).mono fun lam hlam ↦ ?_)
    dsimp only
    rw [det_returnMatrixReal hv]
    have hexp_eq : Real.exp (-4 * lam) *
        Real.exp (lam * (4 - ∑ i : Fin 4, 1 / v i) +
          R * (4 - P ^ 2 * ∑ i : Fin 4, 1 / v i)) =
        Real.exp (-(∑ i : Fin 4, 1 / v i) * |lam|) *
          Real.exp (R * (4 - P ^ 2 * ∑ i : Fin 4, 1 / v i)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; rw [abs_of_pos hlam]; ring
    linear_combination (v 1 * v 3) / (v 0 * v 2) * hexp_eq.symm
  have hall := (htr.sub hdet0).sub hexp0
  simp only [sub_zero] at hall
  refine hall.congr' (Eventually.of_forall fun lam ↦ ?_)
  dsimp only; rw [charDeltaReal_eq]; ring

/-- `Δ(λ) = O^+(1) exp((∑_{i=1}^4 1/v_i) |λ|)` as `λ → -∞`. -/
theorem charDeltaReal_div_exp_isBigOPlusOne_atBot {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i)
    {R P : ℝ} (hR : 0 < R) (hP : 0 < P) :
    IsBigOPlusOne atBot fun lam ↦
      charDeltaReal v R P lam / Real.exp ((∑ i : Fin 4, 1 / v i) * |lam|) := by
  have hc : 0 < (v 1 * v 3) / (v 0 * v 2) * Real.exp (-R * P ^ 2 * ∑ i : Fin 4, 1 / v i) :=
    mul_pos (div_pos (mul_pos (hv 1) (hv 3)) (mul_pos (hv 0) (hv 2))) (Real.exp_pos _)
  refine (isBigOPlusOne_of_tendsto_pos hc (tendsto_exp_mul_charDeltaReal_atBot hv hR hP)).congr ?_
  refine Eventually.of_forall fun lam ↦ ?_
  dsimp only
  rw [show -(∑ i : Fin 4, 1 / v i) * |lam| = -((∑ i : Fin 4, 1 / v i) * |lam|) by ring,
    Real.exp_neg, inv_mul_eq_div]

/-- `Δ(λ) = O^+(1) exp(4 λ)` as `λ → +∞`. -/
theorem charDeltaReal_div_exp_isBigOPlusOne_atTop {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i)
    {R P : ℝ} (hR : 0 < R) (hP : 0 < P) :
    IsBigOPlusOne atTop fun lam ↦ charDeltaReal v R P lam / Real.exp (4 * lam) := by
  refine (isBigOPlusOne_of_tendsto_pos (Real.exp_pos _)
    (tendsto_exp_mul_charDeltaReal_atTop hv hR hP)).congr ?_
  refine Eventually.of_forall fun lam ↦ ?_
  dsimp only
  rw [show -4 * lam = -(4 * lam) by ring, Real.exp_neg, inv_mul_eq_div]

private lemma tendsto_atTop_of_tendsto_pos_mul {l : Filter ℝ} {g h : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hg : Tendsto g l (𝓝 c)) (hh : Tendsto h l atTop) :
    Tendsto (fun x ↦ g x * h x) l atTop :=
  tendsto_atTop.mpr fun B ↦ by
    have hg1 := (tendsto_order.mp hg).1 (c / 2) (half_lt_self hc)
    have hh1 := tendsto_atTop.mp hh (max 0 (2 * B / c))
    refine (hg1.and hh1).mono fun x ⟨hx1, hx2⟩ ↦ ?_
    have hh0 : 0 ≤ h x := le_trans (le_max_left 0 _) hx2
    have hhB : 2 * B / c ≤ h x := le_trans (le_max_right 0 _) hx2
    calc B = (c / 2) * (2 * B / c) := by field_simp [hc.ne']
      _ ≤ (c / 2) * h x := mul_le_mul_of_nonneg_left hhB (half_pos hc).le
      _ ≤ g x * h x := mul_le_mul_of_nonneg_right hx1.le hh0

/-- `Δ(λ) → +∞` as `λ → -∞` for any positive velocities `v_i > 0`, `R > 0`, `P > 0`. -/
theorem tendsto_charDeltaReal_atBot_atTop {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i)
    {R P : ℝ} (hR : 0 < R) (hP : 0 < P) :
    Tendsto (charDeltaReal v R P) atBot atTop := by
  have hc : 0 < (v 1 * v 3) / (v 0 * v 2) * Real.exp (-R * P ^ 2 * ∑ i : Fin 4, 1 / v i) :=
    mul_pos (div_pos (mul_pos (hv 1) (hv 3)) (mul_pos (hv 0) (hv 2))) (Real.exp_pos _)
  have hsum_pos : 0 < ∑ i : Fin 4, 1 / v i :=
    Finset.sum_pos (fun i _ ↦ one_div_pos.mpr (hv i)) Finset.univ_nonempty
  have hexp_top : Tendsto (fun lam ↦ Real.exp ((∑ i : Fin 4, 1 / v i) * |lam|)) atBot atTop :=
    Real.tendsto_exp_atTop.comp
      (tendsto_atTop.mpr fun B ↦
        (tendsto_atTop.mp tendsto_abs_atBot_atTop_real (B / ∑ i : Fin 4, 1 / v i)).mono
          fun lam hlam ↦ by
            have hm := mul_le_mul_of_nonneg_left hlam hsum_pos.le
            rwa [mul_div_cancel₀ _ hsum_pos.ne'] at hm)
  refine (tendsto_atTop_of_tendsto_pos_mul hc
    (tendsto_exp_mul_charDeltaReal_atBot hv hR hP) hexp_top).congr' ?_
  refine Eventually.of_forall fun lam ↦ ?_
  dsimp only
  rw [mul_right_comm, ← Real.exp_add]
  have hz : -(∑ i : Fin 4, 1 / v i) * |lam| + (∑ i : Fin 4, 1 / v i) * |lam| = 0 := by ring
  rw [hz, Real.exp_zero, one_mul]

/-- `(charDelta v R P (λ : ℂ)).re → +∞` as `λ → -∞`. -/
theorem tendsto_charDelta_atBot_atTop {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i)
    {R P : ℝ} (hR : 0 < R) (hP : 0 < P) :
    Tendsto (fun lam : ℝ ↦ (charDelta v R P (lam : ℂ)).re) atBot atTop := by
  refine (tendsto_charDeltaReal_atBot_atTop hv hR hP).congr'
    (Eventually.of_forall fun lam ↦ ?_)
  dsimp only; rw [← ofReal_charDeltaReal, Complex.ofReal_re]

/-- `Δ(λ) → +∞` as `λ → +∞` for any positive velocities `v_i > 0`, `R > 0`, `P > 0`. -/
theorem tendsto_charDeltaReal_atTop_atTop {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i)
    {R P : ℝ} (hR : 0 < R) (hP : 0 < P) :
    Tendsto (charDeltaReal v R P) atTop atTop := by
  have hexp_top : Tendsto (fun lam : ℝ ↦ Real.exp (4 * lam)) atTop atTop :=
    Real.tendsto_exp_atTop.comp
      (tendsto_atTop.mpr fun B ↦ (eventually_ge_atTop (B / 4)).mono fun lam hlam ↦ by linarith)
  refine (tendsto_atTop_of_tendsto_pos_mul (Real.exp_pos _)
    (tendsto_exp_mul_charDeltaReal_atTop hv hR hP) hexp_top).congr' ?_
  refine Eventually.of_forall fun lam ↦ ?_
  dsimp only
  rw [mul_right_comm, ← Real.exp_add, show -4 * lam + 4 * lam = 0 by ring, Real.exp_zero, one_mul]

/-- `(charDelta v R P (λ : ℂ)).re → +∞` as `λ → +∞`. -/
theorem tendsto_charDelta_atTop_atTop {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i)
    {R P : ℝ} (hR : 0 < R) (hP : 0 < P) :
    Tendsto (fun lam : ℝ ↦ (charDelta v R P (lam : ℂ)).re) atTop atTop := by
  refine (tendsto_charDeltaReal_atTop_atTop hv hR hP).congr'
    (Eventually.of_forall fun lam ↦ ?_)
  dsimp only; rw [← ofReal_charDeltaReal, Complex.ofReal_re]

/-! ### 4. Continuity, Nonnegative-Axis Positivity, Compactness, and Intermediate Roots -/

private noncomputable def deltaEntryCLM (r c : Fin 2) :
    Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun B ↦ B r c
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    fun B ↦ by change ‖B r c‖ ≤ 1 * ‖B‖; simpa using Matrix.norm_apply_le_linfty_opNorm B r c

/-- Continuity of `λ ↦ zoneMatrix v R P i λ` on `ℂ`. -/
theorem continuous_zoneMatrix (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) :
    Continuous (zoneMatrix v R P i) := by
  have heq : zoneMatrix v R P i = fun z : ℂ ↦
      zoneMatrix v R P i 0 + z • Matrix.of ![![-1 / (v i : ℂ), (0 : ℂ)], ![0, 1] ] := by
    funext z; ext r c; fin_cases r <;> fin_cases c <;> simp [zoneMatrix_def] <;> ring
  rw [heq]
  exact continuous_const.add (continuous_id.smul continuous_const)

/-- Continuity of `λ ↦ fundamentalMatrix v R P i λ` on `ℂ`. -/
theorem continuous_fundamentalMatrix (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) :
    Continuous (fundamentalMatrix v R P i) := by
  have heq : fundamentalMatrix v R P i = fun z ↦ NormedSpace.exp (zoneMatrix v R P i z) := by
    funext z; exact fundamentalMatrix_def v R P i z
  rw [heq]
  exact NormedSpace.exp_continuous.comp (continuous_zoneMatrix v R P i)

/-- Continuity of `λ ↦ returnMatrix v R P λ` on `ℂ`. -/
theorem continuous_returnMatrix (v : Fin 4 → ℝ) (R P : ℝ) :
    Continuous (returnMatrix v R P) := by
  have heq : returnMatrix v R P = fun z ↦
      fundamentalMatrix v R P 0 z * portJumpMatrix v 3 0 *
        fundamentalMatrix v R P 3 z * fundamentalMatrix v R P 2 z *
        portJumpMatrix v 1 2 * fundamentalMatrix v R P 1 z := by
    funext z; exact returnMatrix_def v R P z
  rw [heq]
  exact (((((continuous_fundamentalMatrix v R P 0).mul continuous_const).mul
    (continuous_fundamentalMatrix v R P 3)).mul (continuous_fundamentalMatrix v R P 2)).mul
    continuous_const).mul (continuous_fundamentalMatrix v R P 1)

/-- Continuity of `charDelta v R P` on `ℂ`. -/
theorem continuous_charDelta (v : Fin 4 → ℝ) (R P : ℝ) :
    Continuous (charDelta v R P) := by
  have hc : ∀ r c : Fin 2, Continuous (fun z ↦ returnMatrix v R P z r c) := fun r c ↦
    (deltaEntryCLM r c).continuous.comp (continuous_returnMatrix v R P)
  have heq : charDelta v R P = fun z ↦
      (returnMatrix v R P z 0 0 + returnMatrix v R P z 1 1) -
        (returnMatrix v R P z 0 0 * returnMatrix v R P z 1 1 -
          returnMatrix v R P z 0 1 * returnMatrix v R P z 1 0) - 1 := by
    funext z; rw [charDelta_def, Matrix.trace_fin_two, Matrix.det_fin_two]
  rw [heq]
  exact (((hc 0 0).add (hc 1 1)).sub
    (((hc 0 0).mul (hc 1 1)).sub ((hc 0 1).mul (hc 1 0)))).sub continuous_const

/-- Continuity of `charDeltaReal v R P` on `ℝ`. -/
theorem continuous_charDeltaReal (v : Fin 4 → ℝ) (R P : ℝ) :
    Continuous (charDeltaReal v R P) := by
  have heq : charDeltaReal v R P = fun lam : ℝ ↦ (charDelta v R P (lam : ℂ)).re := by
    funext lam; rw [← ofReal_charDeltaReal, Complex.ofReal_re]
  rw [heq]
  exact Complex.continuous_re.comp ((continuous_charDelta v R P).comp Complex.continuous_ofReal)

private lemma exists_root_charDeltaReal_ge_of_nonpos {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i)
    {R P : ℝ} (hR : 0 < R) (hP : 0 < P) {lam : ℝ} (hle : charDeltaReal v R P lam ≤ 0) :
    ∃ ξ ≥ lam, ∃ u : (tmbOperatorReal v R P).domain,
      (u : TMBRealSpace) ≠ 0 ∧ tmbOperatorReal v R P u = ξ • (u : TMBRealSpace) := by
  obtain ⟨M, hM1, hM2⟩ := ((tendsto_atTop.mp (tendsto_charDeltaReal_atTop_atTop hv hR hP) 1).and
    (eventually_ge_atTop lam)).exists
  obtain ⟨ξ, hξ_mem, hξ0⟩ := intermediate_value_Icc hM2
    (continuous_charDeltaReal v R P).continuousOn ⟨hle, by linarith⟩
  exact ⟨ξ, hξ_mem.1, (hasRealEigenvalue_iff_charDeltaReal_eq_zero hv R P ξ).mpr hξ0⟩

/-- Under non-strict dissipative inequalities, `charDeltaReal v R P λ > 0` for all `λ > 0`. -/
theorem charDeltaReal_pos_of_pos {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i) {R P : ℝ}
    (hR : 0 < R) (hP : 0 < P) (hnd : IsNonStrictDissipative v) {lam : ℝ} (hlam : 0 < lam) :
    0 < charDeltaReal v R P lam := by
  by_contra hnot
  obtain ⟨ξ, hξ, u, hu, heig⟩ := exists_root_charDeltaReal_ge_of_nonpos hv hR hP (not_lt.mp hnot)
  linarith [real_eigenvalue_le_zero hv hR hnd hu heig]

/-- When non-strict dissipative inequalities hold and at least one port inequality is strict,
`charDeltaReal v R P λ > 0` for all `λ ≥ 0` (including `λ = 0`). -/
theorem charDeltaReal_pos_of_nonneg {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i) {R P : ℝ}
    (hR : 0 < R) (hP : 0 < P) (hsd : IsAnyStrictDissipative v) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 < charDeltaReal v R P lam := by
  by_contra hnot
  obtain ⟨ξ, hξ, u, hu, heig⟩ := exists_root_charDeltaReal_ge_of_nonpos hv hR hP (not_lt.mp hnot)
  linarith [real_eigenvalue_lt_zero hv hR hsd hu heig]

/-- The set of real eigenvalues `{λ ∈ ℝ | charDeltaReal v R P λ = 0}` is compact for any positive
parameters `v_i > 0`, `R > 0`, `P > 0`. -/
theorem isCompact_charDeltaReal_zero_set {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i)
    {R P : ℝ} (hR : 0 < R) (hP : 0 < P) :
    IsCompact {lam : ℝ | charDeltaReal v R P lam = 0} := by
  obtain ⟨a, ha⟩ := eventually_atBot.mp
    (tendsto_atTop.mp (tendsto_charDeltaReal_atBot_atTop hv hR hP) 1)
  obtain ⟨b, hb⟩ := eventually_atTop.mp
    (tendsto_atTop.mp (tendsto_charDeltaReal_atTop_atTop hv hR hP) 1)
  have hsub : {lam : ℝ | charDeltaReal v R P lam = 0} ⊆ Set.Icc a b := fun lam h0 ↦ by
    change charDeltaReal v R P lam = 0 at h0
    refine ⟨?_, ?_⟩
    · by_contra hlt; linarith [ha lam (not_le.mp hlt).le]
    · by_contra hgt; linarith [hb lam (not_le.mp hgt).le]
  exact isCompact_Icc.of_isClosed_subset
    (isClosed_singleton.preimage (continuous_charDeltaReal v R P)) hsub

/-- Whenever `charDeltaReal v R P` admits at least one real zero, there exist both a largest
(dominant) real zero and a smallest real zero. -/
theorem exists_extremal_charDeltaReal_zeros {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i)
    {R P : ℝ} (hR : 0 < R) (hP : 0 < P)
    (hne : ∃ lam : ℝ, charDeltaReal v R P lam = 0) :
    (∃ lam_max : ℝ, IsGreatest {lam : ℝ | charDeltaReal v R P lam = 0} lam_max) ∧
    (∃ lam_min : ℝ, IsLeast {lam : ℝ | charDeltaReal v R P lam = 0} lam_min) := by
  have hcomp := isCompact_charDeltaReal_zero_set hv hR hP
  exact ⟨hcomp.exists_isGreatest hne, hcomp.exists_isLeast hne⟩

/-- If `charDeltaReal v R P μ ≤ 0`, then `charDeltaReal v R P` has a real zero (hence a real
eigenvalue of `tmbOperatorReal v R P`) in `(-∞, μ]`. -/
theorem exists_root_charDeltaReal_le_of_nonpos {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i)
    {R P : ℝ} (hR : 0 < R) (hP : 0 < P) {μ : ℝ} (hμ : charDeltaReal v R P μ ≤ 0) :
    ∃ lam ≤ μ, charDeltaReal v R P lam = 0 := by
  obtain ⟨a, ha_le, ha_pos⟩ : ∃ a : ℝ, a ≤ μ ∧ 0 < charDeltaReal v R P a := by
    have hbot := (tendsto_atTop.mp (tendsto_charDeltaReal_atBot_atTop hv hR hP) 1).and
      (eventually_le_atBot μ)
    obtain ⟨a, ha1, ha2⟩ := hbot.exists
    exact ⟨a, ha2, by linarith⟩
  have h0_mem : (0 : ℝ) ∈ Set.uIcc (charDeltaReal v R P a) (charDeltaReal v R P μ) := by
    rw [Set.uIcc_of_ge (hμ.trans ha_pos.le)]
    exact ⟨hμ, ha_pos.le⟩
  obtain ⟨lam, hlam_mem, hlam0⟩ := intermediate_value_uIcc (a := a) (b := μ)
    (continuous_charDeltaReal v R P).continuousOn h0_mem
  rw [Set.uIcc_of_le ha_le] at hlam_mem
  exact ⟨lam, hlam_mem.2, hlam0⟩

/-- If `charDeltaReal v R P μ < 0`, then `charDeltaReal v R P` has a strictly smaller real zero
`lam < μ`. -/
theorem exists_lt_root_charDeltaReal_of_neg {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i)
    {R P : ℝ} (hR : 0 < R) (hP : 0 < P) {μ : ℝ} (hμ : charDeltaReal v R P μ < 0) :
    ∃ lam < μ, charDeltaReal v R P lam = 0 := by
  obtain ⟨lam, hle, h0⟩ := exists_root_charDeltaReal_le_of_nonpos hv hR hP hμ.le
  refine ⟨lam, lt_of_le_of_ne hle ?_, h0⟩
  rintro rfl
  linarith

/-- In the strictly port-dissipative regime (`IsAnyStrictDissipative v`), if `charDeltaReal` takes
a negative value at some `μ < 0`, then `tmbOperatorReal v R P` admits at least two distinct
negative real eigenvalues `λ₁ < μ < λ₂ < 0`. -/
theorem exists_two_neg_real_eigenvalues_of_neg {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i)
    {R P : ℝ} (hR : 0 < R) (hP : 0 < P) (hsd : IsAnyStrictDissipative v)
    {μ : ℝ} (hμ_neg : μ < 0) (hμ : charDeltaReal v R P μ < 0) :
    ∃ lam₁ lam₂ : ℝ, lam₁ < μ ∧ μ < lam₂ ∧ lam₂ < 0 ∧
      charDeltaReal v R P lam₁ = 0 ∧ charDeltaReal v R P lam₂ = 0 := by
  obtain ⟨lam₁, hlam₁_lt, hlam₁_0⟩ := exists_lt_root_charDeltaReal_of_neg hv hR hP hμ
  have h0_pos := charDeltaReal_pos_of_nonneg hv hR hP hsd le_rfl
  obtain ⟨lam₂, hlam₂_mem, hlam₂_0⟩ := intermediate_value_Icc hμ_neg.le
    (continuous_charDeltaReal v R P).continuousOn ⟨hμ.le, h0_pos.le⟩
  have hne_μ : μ ≠ lam₂ := by rintro rfl; linarith
  have hne_0 : lam₂ ≠ 0 := by rintro rfl; linarith
  exact ⟨lam₁, lam₂, hlam₁_lt, lt_of_le_of_ne hlam₂_mem.1 hne_μ,
    lt_of_le_of_ne hlam₂_mem.2 hne_0, hlam₁_0, hlam₂_0⟩

/-- If `λ₀` is a real eigenvalue and `charDeltaReal v R P` becomes strictly negative at some point
`μ < λ₀`, then `tmbOperatorReal v R P` admits a second real eigenvalue `λ₁ < μ < λ₀`. -/
theorem exists_second_real_eigenvalue_of_neg_below {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i)
    {R P : ℝ} (hR : 0 < R) (hP : 0 < P) {lam₀ μ : ℝ}
    (hμ_lt : μ < lam₀) (hμ : charDeltaReal v R P μ < 0) :
    ∃ lam₁ : ℝ, lam₁ < μ ∧ lam₁ < lam₀ ∧
      ∃ u : (tmbOperatorReal v R P).domain,
        (u : TMBRealSpace) ≠ 0 ∧ tmbOperatorReal v R P u = lam₁ • (u : TMBRealSpace) := by
  obtain ⟨lam₁, hlt, h0⟩ := exists_lt_root_charDeltaReal_of_neg hv hR hP hμ
  exact ⟨lam₁, hlt, lt_trans hlt hμ_lt,
    (hasRealEigenvalue_iff_charDeltaReal_eq_zero hv R P lam₁).mpr h0⟩

end Papers.arxiv_2605_15973
