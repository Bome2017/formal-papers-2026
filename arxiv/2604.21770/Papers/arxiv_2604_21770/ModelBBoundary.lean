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

public import Papers.arxiv_2604_21770.ModelBSetup

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Model B Boundary Equilibria (`B₀` and Hyperbolic `B₁`)

Stability, linearization, and deceleration-parameter analysis for `B₀` and the hyperbolic
regimes (`α > β` and `α < β`) of `B₁` for Model B (`vfB w α β`) in Section 3.1.2 and Table 1
of Halder et al. (`arXiv:2604.21770v2`). For `B₁` center-manifold stability at `α = β`, `B₂`,
`B₃`, and `B₅`, see `ModelBCenter`.

## Main declarations

* `ptB0_mem_physicalDomain`, `vfB_ptB0`, `decelerationParam_ptB0`, `eval_charpoly_jacB_ptB0`,
  `not_isLyapunovStableIn_vfB_ptB0`, `not_isLyapunovStable_vfB_ptB0`
* `ptB1_mem_physicalDomain`, `vfB_ptB1`, `eval_charpoly_jacB_ptB1`,
  `not_tendsto_decelerationParam_ptB1`, `not_isLyapunovStableIn_vfB_ptB1_of_gt`,
  `not_isLyapunovStable_vfB_ptB1_of_gt`, `isLyapunovStableIn_vfB_ptB1_of_lt`

## Source correspondence

- `Matter_Creation+interaction.tex`:
  Sec. 3.1.2 (lines 545–655) and Table 1 (lines 1297–1320).
-/

public section

open Filter Matrix Metric Set Topology

namespace Papers.arxiv_2604_21770

/-! ### 5. Critical Points `B₀` and `B₁` (Hyperbolic Regimes) -/

/-- `B₀ = (0, 0)` belongs to `physicalDomain` and is an equilibrium of `vfB w α β`. -/
theorem ptB0_mem_physicalDomain : ptB0 ∈ physicalDomain := by
  simp [ptB0_apply, mem_physicalDomain_iff]

/-- `B₀ = (0, 0)` is an equilibrium of `vfB w α β`. -/
theorem vfB_ptB0 (w α β : ℝ) : vfB w α β ptB0 = 0 := by
  simp [vfB_apply, ptB0_apply]

/-- Deceleration parameter at `B₀`: `q = (1 + 3 w) / 2`. -/
theorem decelerationParam_ptB0 (w α : ℝ) :
    decelerationParam w α ptB0.1 ptB0.2 = (1 + 3 * w) / 2 := by
  simp [ptB0_apply]

/-- Eigenvalues of `jacB` at `B₀` are `3 w` and `(3 / 2) (1 + w)`. -/
theorem eval_charpoly_jacB_ptB0 (w α β : ℝ) (μ : ℂ) :
    ((jacB w α β ptB0).map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = ((3 * w : ℝ) : ℂ) ∨ μ = (((3 / 2) * (1 + w) : ℝ) : ℂ) := by
  have hM : jacB w α β ptB0 = mat2 (3 * w) 0 0 ((3 / 2) * (1 + w)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [jacB_apply, ptB0_apply]
  rw [hM]
  exact eval_charpoly_finTwo_eq_iff_of_sum_prod
    (by simp [mat2_trace]) (by simp [mat2_det]) μ

/-- `B₀` is unstable in `physicalDomain` (and hence unconstrained) for all `w ≥ 0`. -/
theorem not_isLyapunovStableIn_vfB_ptB0 {w α β : ℝ} (hw : 0 ≤ w) :
    ¬ ODE.IsLyapunovStableIn (vfB w α β) physicalDomain ptB0 := by
  rw [ptB0_apply]
  exact not_isLyapunovStableIn_of_z_pos (contDiff_vfB w α β) (vfB_snd w α β)
    ⟨le_rfl, zero_le_one⟩ (by linarith)

/-- Unconstrained instability at `B₀` for all `w ≥ 0`. -/
theorem not_isLyapunovStable_vfB_ptB0 {w α β : ℝ} (hw : 0 ≤ w) :
    ¬ ODE.IsLyapunovStable (vfB w α β) ptB0 :=
  ODE.not_isLyapunovStable_of_not_isLyapunovStableIn ptB0_mem_physicalDomain
    (not_isLyapunovStableIn_vfB_ptB0 hw)

/-- `B₁ = (0, 1)` belongs to `physicalDomain` and is an equilibrium of `vfB w α β`. -/
theorem ptB1_mem_physicalDomain : ptB1 ∈ physicalDomain := by
  simp [ptB1_apply, mem_physicalDomain_iff]

/-- `B₁ = (0, 1)` is an equilibrium of `vfB w α β`. -/
theorem vfB_ptB1 (w α β : ℝ) : vfB w α β ptB1 = 0 := by
  simp [vfB_apply, ptB1_apply]

/-- Eigenvalues of `jacB` at `B₁` are `α - β` and `0`. -/
theorem eval_charpoly_jacB_ptB1 (w α β : ℝ) (μ : ℂ) :
    ((jacB w α β ptB1).map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = ((α - β : ℝ) : ℂ) ∨ μ = 0 := by
  have hM : jacB w α β ptB1 = mat2 (α - β) 0 0 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [jacB_apply, ptB1_apply]; ring
  rw [hM]
  exact eval_charpoly_finTwo_eq_iff_of_sum_prod
    (by simp [mat2_trace]) (by simp [mat2_det]) μ

/-- The deceleration parameter has no finite limit at `B₁ = (0, 1)` when `α > 0`. -/
theorem not_tendsto_decelerationParam_ptB1 {w α : ℝ} (hα : 0 < α) (L : ℝ) :
    ¬ Tendsto (fun p : ℝ × ℝ ↦ decelerationParam w α p.1 p.2)
      (𝓝[Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1] ptB1) (𝓝 L) := by
  rw [ptB1_apply]
  exact not_tendsto_decelerationParam_at_zero_one hα L

/-- For `α > β`, `B₁` is unstable in `physicalDomain`. -/
theorem not_isLyapunovStableIn_vfB_ptB1_of_gt {w α β : ℝ} (hβα : β < α) :
    ¬ ODE.IsLyapunovStableIn (vfB w α β) physicalDomain ptB1 := by
  rw [ptB1_apply]
  exact not_isLyapunovStableIn_of_x_pos (contDiff_vfB w α β)
    (g := fun q ↦ -β * q.2 + (1 - q.1) * (3 * w * (1 - q.2) + α * q.2))
    (fun q ↦ by simp only [vfB_apply]; ring)
    (Continuous.continuousAt (by fun_prop)) ⟨zero_le_one, le_rfl⟩ (by linarith)

/-- For `α > β`, `B₁` is unconstrainedly unstable. -/
theorem not_isLyapunovStable_vfB_ptB1_of_gt {w α β : ℝ} (hβα : β < α) :
    ¬ ODE.IsLyapunovStable (vfB w α β) ptB1 :=
  ODE.not_isLyapunovStable_of_not_isLyapunovStableIn ptB1_mem_physicalDomain
    (not_isLyapunovStableIn_vfB_ptB1_of_gt hβα)

/-- For `α < β`, `0 ≤ β`, and `0 ≤ w`, `B₁ = (0, 1)` is Lyapunov stable in `physicalDomain`
via the Lyapunov function `V(x, z) = x + (1 - z) * exp (K * x)` with `K = 2 * max α 0 / (β - α)`. -/
theorem isLyapunovStableIn_vfB_ptB1_of_lt {w α β : ℝ} (hw : 0 ≤ w) (hβ : 0 ≤ β)
    (hαβ : α < β) : ODE.IsLyapunovStableIn (vfB w α β) physicalDomain ptB1 := by
  let K : ℝ := 2 * max α 0 / (β - α)
  let C : ℝ := β - α + 3 * w + |α| + 1
  have hba : 0 < β - α := sub_pos.mpr hαβ
  have hK_nn : 0 ≤ K := div_nonneg (mul_nonneg (by norm_num) (le_max_right _ _)) hba.le
  have hC : 0 < C := by positivity
  let r₀ : ℝ := min (1 / 2) ((β - α) / (2 * C))
  have hr₀ : 0 < r₀ := lt_min (by norm_num) (div_pos hba (by positivity))
  let V : ℝ × ℝ → ℝ := fun q ↦ q.1 + (1 - q.2) * Real.exp (K * q.1)
  let V' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ := fun q ↦
    (1 + K * (1 - q.2) * Real.exp (K * q.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (-Real.exp (K * q.1)) • ContinuousLinearMap.snd ℝ ℝ ℝ
  refine isLyapunovStableIn_of_lyapunov_on (V := V) (V' := V') hr₀ (vfB_ptB1 w α β)
    ptB1_mem_physicalDomain
    (fun T _ x hx hxS t ht ↦ vfB_mem_physicalDomain_of_local hβ hxS (hx.apply_zero ▸ hx) t ht)
    (by simp [V, ptB1_apply]) (Continuous.continuousAt (by fun_prop))
    (fun ε hε ↦ ⟨ε, hε.1, fun y hy hnorm ↦ ?_⟩) (fun y hy ↦ ?_)
  · have hy_in := mem_physicalDomain_iff.mp hy
    have hu : 0 ≤ y.1 := hy_in.1.1
    have hv : 0 ≤ 1 - y.2 := sub_nonneg.mpr hy_in.2.2
    have hexp : 1 ≤ Real.exp (K * y.1) := Real.one_le_exp (mul_nonneg hK_nn hu)
    have hmax : max y.1 (1 - y.2) = ε := by
      rw [← hnorm, ptB1_apply, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs,
        Real.norm_eq_abs, sub_zero, abs_of_nonneg hu, abs_sub_comm, abs_of_nonneg hv]
    have hle : ε ≤ y.1 + (1 - y.2) := by
      rw [← hmax]; exact max_le (by linarith) (by linarith)
    nlinarith
  · have hV_deriv : HasFDerivAt V (V' y) y := by
      have hx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := y)
      have hz := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := y)
      have hexp := (Real.hasDerivAt_exp (K * y.1)).comp_hasFDerivAt y (hx.const_mul K)
      have h1z := (hasFDerivAt_const (1 : ℝ) y).sub hz
      refine (hx.add (h1z.mul hexp)).congr_fderiv (ContinuousLinearMap.ext fun ⟨dx, dz⟩ ↦ ?_)
      simp [V', add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd']
      ring
    refine ⟨hV_deriv, ?_⟩
    have hy_in := mem_physicalDomain_iff.mp hy.2
    have hball : max |y.1 - 0| |y.2 - 1| < r₀ := by
      simpa [ptB1_apply, Prod.norm_def] using mem_ball_iff_norm.mp hy.1
    let u : ℝ := y.1
    let v : ℝ := 1 - y.2
    have hu_nn : 0 ≤ u := hy_in.1.1
    have hv_nn : 0 ≤ v := sub_nonneg.mpr hy_in.2.2
    have hu_lt : u < r₀ := by
      have : |y.1 - 0| < r₀ := (le_max_left _ _).trans_lt hball
      simpa [u, abs_of_nonneg hu_nn] using this
    have hv_lt : v < r₀ := by
      have : |y.2 - 1| < r₀ := (le_max_right _ _).trans_lt hball
      rwa [abs_sub_comm, abs_of_nonneg hv_nn] at this
    have hv_half : v ≤ 1 / 2 := (hv_lt.trans_le (min_le_left _ _)).le
    have hz_ge : 1 / 2 ≤ y.2 := by dsimp [v] at hv_half; linarith
    have hz_le : y.2 ≤ 1 := hy_in.2.2
    have hCr₀ : C * r₀ ≤ (β - α) / 2 := by
      have : r₀ ≤ (β - α) / (2 * C) := min_le_right _ _
      have := mul_le_mul_of_nonneg_left this hC.le
      rwa [show C * ((β - α) / (2 * C)) = (β - α) / 2 by field_simp [hC.ne']] at this
    have hrem_bd : (β - α + 3 * w * (1 - u)) * v - α * u * y.2 ≤ C * r₀ := by
      have h1 : (β - α + 3 * w * (1 - u)) * v ≤ (β - α + 3 * w) * r₀ := by
        have hcoef1 : β - α + 3 * w * (1 - u) ≤ β - α + 3 * w := by
          have : 3 * w * (1 - u) ≤ 3 * w * 1 :=
            mul_le_mul_of_nonneg_left (sub_le_self 1 hu_nn) (by linarith)
          linarith
        exact mul_le_mul hcoef1 hv_lt.le hv_nn (by linarith)
      have h2 : -α * u * y.2 ≤ |α| * r₀ := by
        have hneg : -α ≤ |α| := neg_le_abs α
        calc -α * u * y.2
            ≤ |α| * u * y.2 := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hneg hu_nn) hy_in.2.1
          _ ≤ |α| * u * 1 := mul_le_mul_of_nonneg_left hz_le (mul_nonneg (abs_nonneg α) hu_nn)
          _ ≤ |α| * r₀ := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_left hu_lt.le (abs_nonneg α)
      have hC_eq : C * r₀ = (β - α + 3 * w) * r₀ + |α| * r₀ + r₀ := by dsimp [C]; ring
      linarith
    have hneg_lin : -(β - α) + ((β - α + 3 * w * (1 - u)) * v - α * u * y.2) ≤ -(β - α) / 2 := by
      linarith
    have hcross : K * (-(β - α) + ((β - α + 3 * w * (1 - u)) * v - α * u * y.2)) +
        (1 / 2) * α * y.2 ^ 2 ≤ 0 := by
      rcases le_or_gt α 0 with hα0 | hα_pos
      · have hK0 : K = 0 := by dsimp [K]; rw [max_eq_right hα0]; ring
        rw [hK0, zero_mul, zero_add]
        exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hα0)
          (sq_nonneg _)
      · have hK_eq : K = 2 * α / (β - α) := by dsimp [K]; rw [max_eq_left hα_pos.le]
        have hK_le :
            K * (-(β - α) + ((β - α + 3 * w * (1 - u)) * v - α * u * y.2)) ≤ -α := by
          have := mul_le_mul_of_nonneg_left hneg_lin hK_nn
          rwa [show K * (-(β - α) / 2) = -α by rw [hK_eq]; field_simp [hba.ne']] at this
        have hsq : y.2 ^ 2 ≤ 1 := by nlinarith [hy_in.2.1]
        nlinarith
    have hv2_term : -(3 / 2) * y.2 * (1 + w * (1 - u)) ≤ 0 := by
      have : 0 ≤ 1 + w * (1 - u) := by nlinarith [hy_in.1.2]
      nlinarith [hy_in.2.1]
    have hexp_pos : 0 < Real.exp (K * u) := Real.exp_pos _
    have hid : V' y (vfB w α β y) =
        u * (-(β - α) + ((β - α + 3 * w * (1 - u)) * v - α * u * y.2)) +
        Real.exp (K * u) * u * v *
          (K * (-(β - α) + ((β - α + 3 * w * (1 - u)) * v - α * u * y.2)) +
            (1 / 2) * α * y.2 ^ 2) +
        Real.exp (K * u) * v ^ 2 * (-(3 / 2) * y.2 * (1 + w * (1 - u))) := by
      simp only [V', add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul, vfB_apply]
      dsimp [u, v]
      ring
    rw [hid]
    have ht1 : u * (-(β - α) + ((β - α + 3 * w * (1 - u)) * v - α * u * y.2)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hu_nn (by linarith)
    have ht2 : Real.exp (K * u) * u * v *
        (K * (-(β - α) + ((β - α + 3 * w * (1 - u)) * v - α * u * y.2)) +
          (1 / 2) * α * y.2 ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg hexp_pos.le hu_nn) hv_nn) hcross
    have ht3 : Real.exp (K * u) * v ^ 2 * (-(3 / 2) * y.2 * (1 + w * (1 - u))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hexp_pos.le (sq_nonneg v)) hv2_term
    linarith

end Papers.arxiv_2604_21770
