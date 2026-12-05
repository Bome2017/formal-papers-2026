module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudip Halder, Jaume de Haro, Supriya Pan,
   Emmanuel N. Saridakis, Tapan Saha, Subenoy Chakraborty, "Accelerating scaling solutions from
   dark matter particle creation", arXiv:2604.21770 (v2), https://arxiv.org/abs/2604.21770, DOI:
   https://doi.org/10.1016/j.physletb.2026.140483. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_21770.ModelFSetup

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Boundary Critical Points `F₀`, `F₁`, `F₂`, `F₃` of Model F

Boundary equilibrium analysis for Model F (`vfF w α ν`, `Q = Γ̄ ρ_dm ρ_f / (ρ_dm + ρ_f)`) from
Section 3.3.2, Section 4, and Table 3 (`\label{tab:model3-positive-w}`, lines 1455–1497) of
Halder et al. (`arXiv:2604.21770v2`):

* `F₀ = (0, 0)` and `F₁ = (1, 0)`: deceleration parameters, eigenvalues, and unconditional
  instability in `physicalDomain`.
* `F₂ = (0, 1)`: eigenvalues, indeterminate deceleration parameter
  (`not_tendsto_decelerationParam_ptF2`), instability for `ν < α`, Lyapunov stability for
  `ν > α`, quadratic-wedge instability on the omitted boundary `ν = α, w > 0`, and Lyapunov
  stability at `w = 0, ν = α` via `fst_eq_const_of_vfF_w_zero_eq`.
* `F₃ = (1, 1)`: deceleration divergence `q → -∞`, eigenvalues, saddle determinant for `ν < α`,
  zero determinant at `ν = α`, and unconditional instability disproving the Section 3.3.2 /
  Section 4 prose claim `"stable for ν < α"`.

## Main results

* `eval_charpoly_jacF_ptF0`, `not_isLyapunovStableIn_vfF_ptF0`, `not_isLyapunovStable_vfF_ptF0`
* `eval_charpoly_jacF_ptF1`, `jacF_ptF1_det_neg`, `not_isLyapunovStableIn_vfF_ptF1`,
  `not_isLyapunovStable_vfF_ptF1`
* `eval_charpoly_jacF_ptF2`, `not_tendsto_decelerationParam_ptF2`,
  `not_isLyapunovStableIn_vfF_ptF2_of_lt`, `isLyapunovStableIn_vfF_ptF2_of_gt`,
  `not_isLyapunovStableIn_vfF_ptF2_of_eq_pos`, `fst_eq_const_of_vfF_w_zero_eq`,
  `isLyapunovStableIn_vfF_ptF2_of_eq_w_zero`
* `tendsto_decelerationParam_ptF3`, `eval_charpoly_jacF_ptF3`, `jacF_ptF3_det_neg_of_lt`,
  `jacF_ptF3_det_eq_zero_of_eq`, `not_isLyapunovStableIn_vfF_ptF3`, `not_isLyapunovStable_vfF_ptF3`

## Source correspondence

- `Matter_Creation+interaction.tex`: Sec. 3.3.2 (lines 874–929),
  Sec. 4 (lines 1033, 1115, 1167), and Table 3 (lines 1455–1497).
-/

public section

open Filter Matrix Metric Set Topology

namespace Papers.arxiv_2604_21770

/-! ### 5. Critical Points `F₀`, `F₁`, `F₂`, `F₃` and Source Discrepancies -/

private lemma charpoly_mat2_of_triangular {a b c d : ℝ} (h : b = 0 ∨ c = 0) (μ : ℂ) :
    ((mat2 a b c d).map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = (a : ℂ) ∨ μ = (d : ℂ) :=
  eval_charpoly_finTwo_eq_iff_of_sum_prod (by rw [mat2_trace, Complex.ofReal_add])
    (by rw [mat2_det]; rcases h with rfl | rfl <;> simp [Complex.ofReal_mul]) μ

private lemma wedge_ball_aux {r₀ m δ : ℝ} (hr₀ : 0 < r₀) (hm : 0 < m) (hδ : 0 < δ) :
    ∃ u₀ > 0, u₀ < δ ∧ m * u₀ < δ ∧ u₀ ≤ r₀ / 2 ∧ m * u₀ ≤ r₀ / 2 := by
  have hm1 : 0 < m + 1 := by linarith
  let B : ℝ := 2 * (m + 1); let u₀ : ℝ := min (δ / B) (r₀ / B)
  have hδ_le : (m + 1) * u₀ ≤ δ / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_left (δ / B) (r₀ / B)) hm1.le).trans_eq
      (by dsimp [B]; field_simp [hm1.ne'])
  have hr_le : (m + 1) * u₀ ≤ r₀ / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_right (δ / B) (r₀ / B)) hm1.le).trans_eq
      (by dsimp [B]; field_simp [hm1.ne'])
  exact ⟨u₀, by positivity, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- Deceleration parameter at `F₀ = (0, 0)`: `q = (1 + 3 w) / 2`. -/
theorem decelerationParam_ptF0 (w α : ℝ) :
    decelerationParam w α ptF0.1 ptF0.2 = (1 + 3 * w) / 2 := by simp [ptF0_apply]

/-- Eigenvalues of `jacF` at `F₀ = (0, 0)` are `3 w` and `(3 / 2) (1 + w)`. -/
theorem eval_charpoly_jacF_ptF0 (w α ν : ℝ) (μ : ℂ) :
    ((jacF w α ν ptF0).map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = ((3 * w : ℝ) : ℂ) ∨ μ = (((3 / 2) * (1 + w) : ℝ) : ℂ) := by
  have hM : jacF w α ν ptF0 = mat2 (3 * w) 0 0 ((3 / 2) * (1 + w)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [jacF_apply, ptF0_apply]
  rw [hM]; exact charpoly_mat2_of_triangular (Or.inl rfl) μ

/-- `F₀ = (0, 0)` is unstable in `physicalDomain` for all `w ≥ 0`. -/
theorem not_isLyapunovStableIn_vfF_ptF0 {w α ν : ℝ} (hw : 0 ≤ w) :
    ¬ ODE.IsLyapunovStableIn (vfF w α ν) physicalDomain ptF0 :=
  ptF0_apply.symm ▸ not_isLyapunovStableIn_of_z_pos (contDiff_vfF w α ν) (vfF_snd w α ν)
    ⟨le_rfl, zero_le_one⟩ (by linarith)

/-- Unconstrained instability at `F₀ = (0, 0)` for all `w ≥ 0`. -/
theorem not_isLyapunovStable_vfF_ptF0 {w α ν : ℝ} (hw : 0 ≤ w) :
    ¬ ODE.IsLyapunovStable (vfF w α ν) ptF0 :=
  ODE.not_isLyapunovStable_of_not_isLyapunovStableIn ptF0_mem_physicalDomain
    (not_isLyapunovStableIn_vfF_ptF0 hw)

/-- Deceleration parameter at `F₁ = (1, 0)`: `q = 1 / 2`. -/
theorem decelerationParam_ptF1 (w α : ℝ) :
    decelerationParam w α ptF1.1 ptF1.2 = 1 / 2 := by simp [ptF1_apply]

/-- Eigenvalues of `jacF` at `F₁ = (1, 0)` are `-3 w` and `3 / 2`. -/
theorem eval_charpoly_jacF_ptF1 (w α ν : ℝ) (μ : ℂ) :
    ((jacF w α ν ptF1).map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = ((-3 * w : ℝ) : ℂ) ∨ μ = ((3 / 2 : ℝ) : ℂ) := by
  have hM : jacF w α ν ptF1 = mat2 (-3 * w) 0 0 (3 / 2) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [jacF_apply, ptF1_apply]; ring
  rw [hM]; exact charpoly_mat2_of_triangular (Or.inl rfl) μ

/-- For `w > 0`, `F₁ = (1, 0)` has negative Jacobian determinant (hyperbolic saddle). -/
theorem jacF_ptF1_det_neg {w α ν : ℝ} (hw : 0 < w) : (jacF w α ν ptF1).det < 0 := by
  rw [Matrix.det_fin_two, jacF_apply, ptF1_apply]
  simp only [mat2_00, mat2_01, mat2_10, mat2_11]; nlinarith

/-- `F₁ = (1, 0)` is unstable in `physicalDomain` for all parameters `w, α, ν : ℝ`. -/
theorem not_isLyapunovStableIn_vfF_ptF1 (w α ν : ℝ) :
    ¬ ODE.IsLyapunovStableIn (vfF w α ν) physicalDomain ptF1 :=
  ptF1_apply.symm ▸ not_isLyapunovStableIn_of_z_pos (contDiff_vfF w α ν) (vfF_snd w α ν)
    ⟨zero_le_one, le_rfl⟩ (by norm_num)

/-- Unconstrained instability at `F₁ = (1, 0)` for all parameters `w, α, ν : ℝ`. -/
theorem not_isLyapunovStable_vfF_ptF1 (w α ν : ℝ) :
    ¬ ODE.IsLyapunovStable (vfF w α ν) ptF1 :=
  ODE.not_isLyapunovStable_of_not_isLyapunovStableIn ptF1_mem_physicalDomain
    (not_isLyapunovStableIn_vfF_ptF1 w α ν)

/-- Eigenvalues of `jacF` at `F₂ = (0, 1)` are `α - ν` and `0`. -/
theorem eval_charpoly_jacF_ptF2 (w α ν : ℝ) (μ : ℂ) :
    ((jacF w α ν ptF2).map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = ((α - ν : ℝ) : ℂ) ∨ μ = 0 := by
  have hM : jacF w α ν ptF2 = mat2 (α - ν) 0 0 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [jacF_apply, ptF2_apply]; ring
  rw [hM]; exact (charpoly_mat2_of_triangular (Or.inl rfl) μ).trans (by simp)

/-- The deceleration parameter has no finite limit at `F₂ = (0, 1)` when `α > 0`. -/
theorem not_tendsto_decelerationParam_ptF2 {w α : ℝ} (hα : 0 < α) (L : ℝ) :
    ¬ Tendsto (fun p : ℝ × ℝ ↦ decelerationParam w α p.1 p.2)
      (𝓝[Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1] ptF2) (𝓝 L) := by
  rw [ptF2_apply]; exact not_tendsto_decelerationParam_at_zero_one hα L

/-- For `ν < α`, `F₂ = (0, 1)` is unstable in `physicalDomain`. -/
theorem not_isLyapunovStableIn_vfF_ptF2_of_lt {w α ν : ℝ} (hνα : ν < α) :
    ¬ ODE.IsLyapunovStableIn (vfF w α ν) physicalDomain ptF2 :=
  ptF2_apply.symm ▸ not_isLyapunovStableIn_of_x_pos (contDiff_vfF w α ν)
    (g := fun q ↦ (1 - q.1) * (-ν * q.2 + 3 * w * (1 - q.2) + α * q.2))
    (fun q ↦ by simp only [vfF_apply]; ring)
    (Continuous.continuousAt (by fun_prop)) ⟨zero_le_one, le_rfl⟩ (by linarith)

/-- For `ν < α`, `F₂ = (0, 1)` is unconstrainedly unstable. -/
theorem not_isLyapunovStable_vfF_ptF2_of_lt {w α ν : ℝ} (hνα : ν < α) :
    ¬ ODE.IsLyapunovStable (vfF w α ν) ptF2 :=
  ODE.not_isLyapunovStable_of_not_isLyapunovStableIn ptF2_mem_physicalDomain
    (not_isLyapunovStableIn_vfF_ptF2_of_lt hνα)

/-- For `w ≥ 0` and `ν > α`, `F₂ = (0, 1)` is Lyapunov stable in `physicalDomain` via
`V(x, z) = x + (1 - z) * exp (K * x)` (`K = 2 * max α 0 / (ν - α)`). -/
theorem isLyapunovStableIn_vfF_ptF2_of_gt {w α ν : ℝ} (hw : 0 ≤ w) (hαν : α < ν) :
    ODE.IsLyapunovStableIn (vfF w α ν) physicalDomain ptF2 := by
  let K : ℝ := 2 * max α 0 / (ν - α); let C : ℝ := ν - α + 3 * w + 1
  have hna : 0 < ν - α := sub_pos.mpr hαν; have hC : 0 < C := by positivity
  have hK_nn : 0 ≤ K := div_nonneg (mul_nonneg (by norm_num) (le_max_right _ _)) hna.le
  let r₀ : ℝ := min (1 / 4) ((ν - α) / (2 * C))
  have hr₀ : 0 < r₀ := lt_min (by norm_num) (div_pos hna (by positivity))
  let V : ℝ × ℝ → ℝ := fun q ↦ q.1 + (1 - q.2) * Real.exp (K * q.1)
  let V' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ := fun q ↦
    (1 + K * (1 - q.2) * Real.exp (K * q.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (-Real.exp (K * q.1)) • ContinuousLinearMap.snd ℝ ℝ ℝ
  refine isLyapunovStableIn_of_lyapunov_on (V := V) (V' := V') hr₀ (vfF_ptF2 w α ν)
    ptF2_mem_physicalDomain
    (fun T _ x hx hxS t ht ↦ vfF_mem_physicalDomain_of_local w α ν hxS (hx.apply_zero ▸ hx) t ht)
    (by simp [V, ptF2_apply]) (Continuous.continuousAt (by fun_prop))
    (fun ε hε ↦ ⟨ε, hε.1, fun y hy hnorm ↦ ?_⟩) (fun y hy ↦ ?_)
  · have hy_in := mem_physicalDomain_iff.mp hy
    have hv : 0 ≤ 1 - y.2 := sub_nonneg.mpr hy_in.2.2
    have hmax : max y.1 (1 - y.2) = ε := by
      rw [← hnorm, ptF2_apply, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs,
        Real.norm_eq_abs, sub_zero, abs_of_nonneg hy_in.1.1, abs_sub_comm, abs_of_nonneg hv]
    have hge : ε ≤ y.1 + (1 - y.2) :=
      hmax ▸ max_le (le_add_of_nonneg_right hv) (le_add_of_nonneg_left hy_in.1.1)
    dsimp [V]; linarith [le_mul_of_one_le_right hv (Real.one_le_exp (mul_nonneg hK_nn hy_in.1.1))]
  · have hV_deriv : HasFDerivAt V (V' y) y := by
      have hx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := y)
      have hz := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := y)
      exact (hx.add (((hasFDerivAt_const (1 : ℝ) y).sub hz).mul
        ((Real.hasDerivAt_exp (K * y.1)).comp_hasFDerivAt y (hx.const_mul K)))).congr_fderiv
        (ContinuousLinearMap.ext fun ⟨dx, dz⟩ ↦ by simp [V']; ring)
    refine ⟨hV_deriv, ?_⟩
    have hy_in := mem_physicalDomain_iff.mp hy.2
    have hball : max |y.1 - 0| |y.2 - 1| < r₀ := by
      simpa [ptF2_apply, Prod.norm_def] using mem_ball_iff_norm.mp hy.1
    let u : ℝ := y.1; let v : ℝ := 1 - y.2
    have hu_nn : 0 ≤ u := hy_in.1.1; have hv_nn : 0 ≤ v := sub_nonneg.mpr hy_in.2.2
    have h1v_nn : 0 ≤ 1 - v := by dsimp [v]; linarith [hy_in.2.1]
    have hv_lt : v < r₀ := by
      have h := (le_max_right |y.1 - 0| |y.2 - 1|).trans_lt hball
      rwa [abs_sub_comm, abs_of_nonneg hv_nn] at h
    have hu_lt : u < r₀ := by
      simpa [u, abs_of_nonneg hu_nn] using (le_max_left |y.1 - 0| |y.2 - 1|).trans_lt hball
    have h1u_ge : 3 / 4 ≤ 1 - u := by linarith [hu_lt.le.trans (min_le_left _ _)]
    have hdrift_le : -(ν - α) + (ν - α + 3 * w) * v ≤ -(ν - α) / 2 := by
      have hCr₀ : C * r₀ ≤ (ν - α) / 2 :=
        (mul_le_mul_of_nonneg_left (min_le_right (1 / 4) ((ν - α) / (2 * C))) hC.le).trans_eq
          (by field_simp [hC.ne'])
      linarith [mul_le_mul (show ν - α + 3 * w ≤ C by dsimp [C]; linarith) hv_lt.le hv_nn hC.le]
    have hcross : K * (1 - u) * (-(ν - α) + (ν - α + 3 * w) * v) +
        (1 / 2) * α * (1 - v) ^ 2 ≤ 0 := by
      rcases le_or_gt α 0 with hα0 | hα_pos
      · have hK0 : K = 0 := by dsimp [K]; rw [max_eq_right hα0]; ring
        rw [hK0, zero_mul, zero_mul, zero_add]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
      · have hK_eq : K = 2 * α / (ν - α) := by dsimp [K]; rw [max_eq_left hα_pos.le]
        have hprod_le : (1 - u) * (-(ν - α) + (ν - α + 3 * w) * v) ≤ -(3 / 8) * (ν - α) := by
          have := mul_le_mul_of_nonneg_left hdrift_le (by linarith [hy_in.1.2]); nlinarith
        have hK_le : K * ((1 - u) * (-(ν - α) + (ν - α + 3 * w) * v)) ≤ -(3 / 4) * α :=
          (mul_le_mul_of_nonneg_left hprod_le hK_nn).trans_eq
            (by rw [hK_eq]; field_simp [hna.ne']; ring)
        nlinarith [hK_le, show (1 - v) ^ 2 ≤ 1 by nlinarith [h1v_nn]]
    have hv2_term : -(3 / 2) * (1 + w * (1 - u)) * (1 - v) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by nlinarith [hy_in.1.2])) h1v_nn
    have hid : V' y (vfF w α ν y) = u * (1 - u) * (-(ν - α) + (ν - α + 3 * w) * v) +
        Real.exp (K * u) * u * v *
          (K * (1 - u) * (-(ν - α) + (ν - α + 3 * w) * v) + (1 / 2) * α * (1 - v) ^ 2) +
        Real.exp (K * u) * v ^ 2 * (-(3 / 2) * (1 + w * (1 - u)) * (1 - v)) := by
      simp only [V', add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul, vfF_apply]; dsimp [u, v]; ring
    exact hid.symm ▸ add_nonpos (add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hu_nn (by linarith [hy_in.1.2])) (by linarith))
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hcross))
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hv2_term)

private lemma ptF2_wedge_ineq {w α m u v : ℝ} (hw : 0 < w) (hα : 0 < α) (hm_pos : 0 < m)
    (hm_eq : (1 + 3 * w) * m = α / 6) (hu0 : 0 ≤ u) (hu_le : u ≤ 1 / 8)
    (hv0 : 0 ≤ v) (hv_le : v ≤ 1 / 8) (hvm : v ≤ m * u) :
    m * (3 * w * u * (1 - u) * v) ≤
      (3 / 2) * v * (1 - v) * (α * u * (1 - v) / 3 - (1 + w * (1 - u)) * v) := by
  have h1v_le : 1 - v ≤ 1 := by linarith
  have hL : 2 * w * m * u * (1 - u) ≤ 2 * w * m * u :=
    mul_le_of_le_one_right (by positivity) (by linarith)
  have hpos : (49 / 192 : ℝ) * α * u ≤ (1 - v) ^ 2 * α * u / 3 := by
    linarith [mul_le_mul_of_nonneg_right (show (49 / 64 : ℝ) ≤ (1 - v) ^ 2 by nlinarith)
      (mul_nonneg hα.le hu0)]
  have hneg : (1 - v) * (1 + w * (1 - u)) * v ≤ (1 + w) * m * u := by
    have h1 : (1 - v) * (1 + w * (1 - u)) ≤ 1 * (1 + w) :=
      mul_le_mul h1v_le (by nlinarith) (by nlinarith) zero_le_one
    linarith [mul_le_mul h1 hvm hv0 (by linarith)]
  have hm_u : (1 + 3 * w) * m * u = (α / 6) * u := by
    rw [show (1 + 3 * w) * m * u = ((1 + 3 * w) * m) * u by ring, hm_eq]
  have hmain : 2 * w * m * u * (1 - u) ≤
      (1 - v) * (α * u * (1 - v) / 3 - (1 + w * (1 - u)) * v) := by nlinarith [hα.le, hu0]
  convert mul_le_mul_of_nonneg_left hmain (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) hv0)
    using 1 <;> ring

/-- **Table 3 (`F₂` boundary `ν = α`)**: for `w > 0` and `α > 0`, `F₂ = (0, 1)` is unstable in
`physicalDomain` via a quadratic wedge `m x ≤ 1 - z` with `m = α / (6 (1 + 3 w))`. -/
theorem not_isLyapunovStableIn_vfF_ptF2_of_eq_pos {w α : ℝ} (hw : 0 < w) (hα : 0 < α) :
    ¬ ODE.IsLyapunovStableIn (vfF w α α) physicalDomain ptF2 := by
  let r₀ : ℝ := 1 / 8; let m : ℝ := α / (6 * (1 + 3 * w)); let c : ℝ := 3 * w * m / 2
  have hm_pos : 0 < m := div_pos hα (by positivity)
  rw [ptF2_apply]
  refine not_isLyapunovStableIn_of_quadratic_wedge (s₁ := 1) (s₂ := -1)
    (r₀ := r₀) (m := m) (c := c) (Or.inl rfl) (Or.inr rfl) (by norm_num) hm_pos (by positivity)
    (contDiff_vfF w α α) (fun q hu hv ↦ ?_) (fun q hu hv hvm ↦ ?_) (fun δ hδ ↦ ?_)
  · have hu' : 0 ≤ q.1 ∧ q.1 ≤ r₀ := by simpa [mem_Icc] using hu
    have hv' : m * q.1 ≤ 1 - q.2 := by
      simp only [mem_Icc, one_mul, sub_zero, neg_mul, neg_sub] at hv; exact hv.1
    have hf1 : 1 * (vfF w α α q).1 = 3 * w * q.1 * (1 - q.1) * (1 - q.2) := by
      simp [vfF_apply]; ring
    have hstep : (3 * w * q.1) * (1 / 2) * (m * q.1) ≤
        (3 * w * q.1) * (1 - q.1) * (1 - q.2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by dsimp [r₀] at hu'; linarith : 1 / 2 ≤ 1 - q.1)
        (mul_nonneg (by positivity) hu'.1)) hv' (mul_nonneg hm_pos.le hu'.1)
        (mul_nonneg (mul_nonneg (by positivity) hu'.1) (by dsimp [r₀] at hu'; linarith))
    rwa [hf1, show c * (1 * (q.1 - 0)) ^ 2 = (3 * w * q.1) * (1 / 2) * (m * q.1) by
      dsimp [c]; ring]
  · have hu' : 0 ≤ q.1 ∧ q.1 ≤ r₀ := by simpa [mem_Icc] using hu
    have hv' : m * q.1 / 2 ≤ 1 - q.2 ∧ 1 - q.2 ≤ r₀ := by simpa [mem_Icc] using hv
    have hv_le : 1 - q.2 ≤ m * q.1 := by simpa using hvm
    have h1u0 : 0 ≤ 1 - q.1 := by dsimp [r₀] at hu'; linarith [hu'.2]
    have hv0 : 0 ≤ 1 - q.2 := by linarith [hv'.1, mul_nonneg hm_pos.le hu'.1]
    have hm_eq : (1 + 3 * w) * m = α / 6 := by
      dsimp [m]; field_simp [show 1 + 3 * w ≠ 0 by linarith]
    rw [show 1 * (vfF w α α q).1 = 3 * w * q.1 * (1 - q.1) * (1 - q.2) by simp [vfF_apply]; ring,
      show (-1 : ℝ) * (vfF w α α q).2 = (3 / 2) * (1 - q.2) * (1 - (1 - q.2)) *
        (α * q.1 * (1 - (1 - q.2)) / 3 - (1 + w * (1 - q.1)) * (1 - q.2)) by
          simp [vfF_apply]; ring]
    exact ⟨mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hu'.1) h1u0) hv0,
      ptF2_wedge_ineq hw hα hm_pos hm_eq hu'.1 hu'.2 hv0 hv'.2 hv_le⟩
  · obtain ⟨u₀, hu₀_pos, hu₀_δ, hmu₀_δ, hu₀_r, hmu₀_r⟩ :=
      wedge_ball_aux (by norm_num : (0 : ℝ) < r₀) hm_pos hδ
    refine ⟨(u₀, 1 - m * u₀), ⟨?_, ?_⟩, ?_⟩
    · rw [mem_ball_iff_norm]; change max |u₀ - 0| |(1 - m * u₀) - 1| < δ
      rw [sub_zero, sub_sub_cancel_left, abs_neg, abs_of_pos hu₀_pos,
        abs_of_pos (mul_pos hm_pos hu₀_pos)]; exact max_lt hu₀_δ hmu₀_δ
    · rw [mem_physicalDomain_iff]; dsimp [r₀] at hu₀_r hmu₀_r
      exact ⟨⟨hu₀_pos.le, by linarith⟩, ⟨by linarith, by linarith [mul_pos hm_pos hu₀_pos]⟩⟩
    · simp only [one_mul, sub_zero, neg_mul, neg_sub, sub_sub_cancel]
      exact ⟨hu₀_pos, hu₀_r, le_rfl, hmu₀_r⟩

/-- Along any local forward ODE solution of `vfF 0 α α`, the `x`-coordinate is constant. -/
theorem fst_eq_const_of_vfF_w_zero_eq {α : ℝ} {p₀ : ℝ × ℝ} {T : ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsLocalForwardODESol (vfF 0 α α) univ p₀ T x) :
    ∀ t ∈ Icc 0 T, (x t).1 = (x 0).1 := fun t ht ↦ by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rfl
  · obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ (x s).1) (fun _ ↦ 0) ht_pos
      ((continuous_fst.comp_continuousOn hx.continuousOn).mono (Icc_subset_Icc_right ht.2))
      fun s hs ↦ by
        have hd := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
          (hx.hasDerivAt ⟨hs.1, hs.2.trans_le ht.2⟩)
        simpa [Function.comp_def, show (vfF 0 α α (x s)).1 = 0 by simp [vfF_apply]] using hd
    linarith [(div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr ht_pos.ne')]

/-- **Table 3 (`F₂` boundary `w = 0, ν = α`)**: at `w = 0, ν = α`, `(vfF 0 α α).1 = 0` so `x`
is constant along trajectories and `F₂ = (0, 1)` is Lyapunov stable in `physicalDomain`. -/
theorem isLyapunovStableIn_vfF_ptF2_of_eq_w_zero (α : ℝ) :
    ODE.IsLyapunovStableIn (vfF 0 α α) physicalDomain ptF2 := by
  refine ⟨vfF_ptF2 0 α α, ptF2_mem_physicalDomain, fun ε hε ↦ ?_⟩
  let δ : ℝ := ε / (|α| / 3 + 1); have hδ : 0 < δ := div_pos hε (by positivity)
  have hδ_le : δ ≤ ε := div_le_self hε.le (by linarith [abs_nonneg α])
  refine ⟨δ, hδ, fun T hT x hx hx₀ hinit t ht ↦ ?_⟩
  have hx0_in := mem_physicalDomain_iff.mp hx₀
  have hnorm0 : max |(x 0).1 - 0| |(x 0).2 - 1| < δ := by
    simpa [ptF2_apply, Prod.norm_def] using hinit
  have hx0_lt : (x 0).1 < δ := by
    simpa [abs_of_nonneg hx0_in.1.1] using (le_max_left _ _).trans_lt hnorm0
  have hv0_lt : 1 - (x 0).2 < δ := by
    have h := (le_max_right |(x 0).1 - 0| |(x 0).2 - 1|).trans_lt hnorm0
    rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx0_in.2.2)] at h
  have hconst := fst_eq_const_of_vfF_w_zero_eq hx
  have hphys := vfF_mem_physicalDomain_of_local 0 α α (hx.apply_zero ▸ hx₀) hx
  let B : ℝ := max (1 - (x 0).2) (|α| * (x 0).1 / 3)
  have hv_le : ∀ s ∈ Icc 0 T, 1 - (x s).2 ≤ B := le_bound_of_hasDerivWithinAt_le_mul_sub
    (u := fun s ↦ 1 - (x s).2)
    (u' := fun s ↦ -(3 / 2) * (1 - (x s).2) * (x s).2 *
      ((1 - (x s).2) - α * (x 0).1 * (x s).2 / 3))
    (B := B) (M := B + 1) (K := 0) (by linarith)
    (continuousOn_const.sub (continuous_snd.comp_continuousOn hx.continuousOn))
    (fun s hs ↦ by
      have hd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
        (hx.hasDerivWithinAt_Ici hs)
      refine ((hasDerivWithinAt_const s (Ici s) (1 : ℝ)).sub hd).congr_deriv ?_
      simp only [ContinuousLinearMap.coe_snd', vfF_apply, zero_mul]
      rw [hconst s (Ico_subset_Icc_self hs)]; ring)
    (le_max_left _ _)
    (fun s hs hvs ↦ by
      have hzs := (mem_physicalDomain_iff.mp (hphys s (Ico_subset_Icc_self hs))).2
      have hα_bd : α * (x 0).1 * (x s).2 ≤ |α| * (x 0).1 := by
        nlinarith [mul_le_mul_of_nonneg_right (le_abs_self α) hx0_in.1.1,
          mul_nonneg (abs_nonneg α) hx0_in.1.1, hzs.1, hzs.2]
      rw [zero_mul]
      nlinarith [(le_max_right _ _).trans hvs.1,
        mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) (sub_nonneg.mpr hzs.2)) hzs.1])
  have hB_lt : B < ε := by
    have : (|α| / 3 + 1) * δ = ε := by
      dsimp [δ]; field_simp [show |α| / 3 + 1 ≠ 0 by positivity]
    exact max_lt (lt_of_lt_of_le hv0_lt hδ_le) (by nlinarith [abs_nonneg α])
  have hxt_in := mem_physicalDomain_iff.mp (hphys t ht)
  rw [ptF2_apply]
  change max |(x t).1 - 0| |(x t).2 - 1| < ε
  rw [sub_zero, abs_of_nonneg hxt_in.1.1, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr hxt_in.2.2), hconst t ht]
  exact max_lt (lt_of_lt_of_le hx0_lt hδ_le) ((hv_le t ht).trans_lt hB_lt)

/-- At `F₃ = (1, 1)` (`α > 0`), `q → -∞` along `{p | p.2 < 1}`. -/
theorem tendsto_decelerationParam_ptF3 {w α : ℝ} (hα : 0 < α) :
    Tendsto (fun p : ℝ × ℝ ↦ decelerationParam w α p.1 p.2)
      (𝓝[{p : ℝ × ℝ | p.2 < 1}] ptF3) atBot := by
  rw [ptF3_apply]; exact tendsto_decelerationParam_at_one_pos hα one_pos

/-- Eigenvalues of `jacF` at `F₃ = (1, 1)` are `ν - α` and `α / 2`. -/
theorem eval_charpoly_jacF_ptF3 (w α ν : ℝ) (μ : ℂ) :
    ((jacF w α ν ptF3).map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = ((ν - α : ℝ) : ℂ) ∨ μ = ((α / 2 : ℝ) : ℂ) := by
  have hM : jacF w α ν ptF3 = mat2 (ν - α) 0 0 (α / 2) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [jacF_apply, ptF3_apply] <;> ring
  rw [hM]; exact charpoly_mat2_of_triangular (Or.inl rfl) μ

/-- **Major Model F erratum (L909, L1033, L1115, L1167)**: for `α > 0` and `ν < α`, `F₃ = (1, 1)`
has strictly negative Jacobian determinant `(ν - α) (α / 2) < 0` (hyperbolic saddle as in Table 3
L1474, refuting the prose `"stable for ν < α"` claim). -/
theorem jacF_ptF3_det_neg_of_lt {w α ν : ℝ} (hα : 0 < α) (hνα : ν < α) :
    (jacF w α ν ptF3).det < 0 := by
  rw [Matrix.det_fin_two, jacF_apply, ptF3_apply]
  simp only [mat2_00, mat2_01, mat2_10, mat2_11]; nlinarith

/-- At `ν = α`, `jacF` at `F₃ = (1, 1)` has zero determinant (omitted in Table 3 L1474). -/
theorem jacF_ptF3_det_eq_zero_of_eq (w α : ℝ) : (jacF w α α ptF3).det = 0 := by
  rw [Matrix.det_fin_two, jacF_apply, ptF3_apply]
  simp only [mat2_00, mat2_01, mat2_10, mat2_11]; ring

/-- **Major Model F erratum disproof (in `physicalDomain`)**: for `α > 0` and **all** `ν : ℝ`
(including `ν < α` and `ν = α`), `F₃ = (1, 1)` is not Lyapunov stable in `physicalDomain`,
refuting L909, L1033, L1115, and L1167 (while covering the `ν = α` case omitted in Table 3
L1474). -/
theorem not_isLyapunovStableIn_vfF_ptF3 {w α : ℝ} (hα : 0 < α) (ν : ℝ) :
    ¬ ODE.IsLyapunovStableIn (vfF w α ν) physicalDomain ptF3 :=
  ptF3_apply.symm ▸ not_isLyapunovStableIn_of_one_sub_z_pos (contDiff_vfF w α ν) (vfF_snd w α ν)
    ⟨zero_le_one, le_rfl⟩ (by linarith)

/-- **Major Model F erratum disproof (unconstrained)**: for `α > 0` and **all** `ν : ℝ`,
`F₃ = (1, 1)` is not Lyapunov stable. -/
theorem not_isLyapunovStable_vfF_ptF3 {w α : ℝ} (hα : 0 < α) (ν : ℝ) :
    ¬ ODE.IsLyapunovStable (vfF w α ν) ptF3 :=
  ODE.not_isLyapunovStable_of_not_isLyapunovStableIn ptF3_mem_physicalDomain
    (not_isLyapunovStableIn_vfF_ptF3 hα ν)

end Papers.arxiv_2604_21770
