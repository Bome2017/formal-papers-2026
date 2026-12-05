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

public import Papers.arxiv_2604_21770.ModelESetup
public import Papers.arxiv_2604_21770.ModelEBoundary
public import Papers.arxiv_2604_21770.ModelECenterAux

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Model E Threshold Center-Manifold Lyapunov Stability of `E₄` (`δ = 3 * (1 + w)`)

Non-hyperbolic stability analysis of the dark-matter-dominated de Sitter critical point
`E₄(1, 3 / (3 + α))` for Model E (`vfE w α δ`) from Section 3.3.1 and Appendix Table 3 of
Halder et al. (`arXiv:2604.21770v2`):

* At the bifurcation threshold `δ = 3 * (1 + w)` (`0 < α`, `0 ≤ w`), `E₄` has a zero eigenvalue
  and remains Lyapunov stable in `physicalDomain`, proved via an explicit smooth Lyapunov
  function `V(x, z) = (1 - x) * exp (-K * (z - 3 / (3 + α))) + M * (z - 3 / (3 + α)) ^ 2`
  (`isLyapunovStableIn_vfE_ptE4_of_eq`, using `vfE_ptE4_lyapunov_dissipative` from
  `ModelECenterAux`).
* Combining the Hurwitz regime `δ < 3 * (1 + w)` with the threshold gives full Lyapunov stability
  in `physicalDomain` for all `δ ≤ 3 * (1 + w)` (`isLyapunovStableIn_vfE_ptE4_of_le`).

## Main declarations

* `isLyapunovStableIn_vfE_ptE4_of_eq`, `isLyapunovStableIn_vfE_ptE4_of_le`

## Source correspondence

- `Matter_Creation+interaction.tex`:
  Sec. 3.3.1 (line 816) and Appendix Table 3 (`\label{tab:model3-positive-w}`, lines 1437–1440).
-/

public section

open Filter Matrix Metric Set Topology

namespace Papers.arxiv_2604_21770

/-! ### Threshold Lyapunov Stability of `E₄(1, 3 / (3 + α))` at `δ = 3 * (1 + w)` -/

/-- At the threshold `δ = 3 * (1 + w)` (`0 < α`, `0 ≤ w`), `E₄(1, 3 / (3 + α))` remains
Lyapunov stable in `physicalDomain`, proved via the explicit smooth Lyapunov function
`V(x, z) = (1 - x) * exp (-K * (z - 3 / (3 + α))) + M * (z - 3 / (3 + α)) ^ 2` with
`K = 2 * (3 + α) ^ 2 / (3 * α)` and `M = 2 * (3 + α) ^ 4 / (9 * α ^ 2 * (1 + w))`. -/
theorem isLyapunovStableIn_vfE_ptE4_of_eq {w α : ℝ} (hα : 0 < α) (hw : 0 ≤ w) :
    ODE.IsLyapunovStableIn (vfE w α (3 * (1 + w))) physicalDomain (ptE4 α) := by
  have h3α : 0 < 3 + α := by linarith
  have h1w : 0 < 1 + w := by linarith
  let K : ℝ := 2 * (3 + α) ^ 2 / (3 * α)
  let M : ℝ := 2 * (3 + α) ^ 4 / (9 * α ^ 2 * (1 + w))
  let P₀ : ℝ := 9 * α / (2 * (3 + α) ^ 2)
  let a : ℝ := 3 * α * (1 + w) / (3 + α)
  let b : ℝ := 2 * (3 + α)
  let c : ℝ := 2 * (3 + α) ^ 3 / (3 * α * (1 + w))
  let C₁ : ℝ := α * (1 + w) / (3 + α) + (3 + α) / 3 + α / 3 + w
  let Du : ℝ := 6 * (1 + w) + 6 * K * C₁
  let Dv : ℝ := 6 * K * C₁ + 2 * M * P₀ * (α / 3 + w) + 12 * M * C₁
  have hK : 0 < K := by positivity
  have hM : 0 < M := by positivity
  have hP₀ : 0 < P₀ := by positivity
  have ha : 0 < a := by positivity
  have hc : 0 < c := by positivity
  have hC₁ : 0 < C₁ := by positivity
  have hDu : 0 < Du := by positivity
  have hDv : 0 < Dv := by positivity
  let r₀ : ℝ := min 1 (min (1 / (8 * K)) (min (a / (8 * Du)) (c / (3 * Dv))))
  have hr₀ : 0 < r₀ := by positivity
  have hr₀_one : r₀ ≤ 1 := min_le_left _ _
  have hr₀_K : r₀ ≤ 1 / (8 * K) := (min_le_right _ _).trans (min_le_left _ _)
  have hr₀_u : r₀ ≤ a / (8 * Du) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr₀_v : r₀ ≤ c / (3 * Dv) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let V : ℝ × ℝ → ℝ := fun q ↦
    (1 - q.1) * Real.exp (-K * (q.2 - 3 / (3 + α))) + M * (q.2 - 3 / (3 + α)) ^ 2
  let V' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ := fun q ↦
    (-Real.exp (-K * (q.2 - 3 / (3 + α)))) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (-K * (1 - q.1) * Real.exp (-K * (q.2 - 3 / (3 + α))) +
        2 * M * (q.2 - 3 / (3 + α))) • ContinuousLinearMap.snd ℝ ℝ ℝ
  refine isLyapunovStableIn_of_lyapunov_on (V := V) (V' := V') hr₀
    (vfE_ptE4_eq_zero w h3α.ne' (3 * (1 + w))) (ptE4_mem_physicalDomain hα)
    (fun T _ x hx hxS t ht ↦ vfE_mem_physicalDomain_of_local hxS (hx.apply_zero ▸ hx) t ht)
    (by simp [V, ptE4_apply]) (Continuous.continuousAt (by fun_prop))
    (fun ε hε ↦ ?_) (fun y hy ↦ ?_)
  · refine ⟨min (ε / 2) (M * ε ^ 2), lt_min (half_pos hε.1) (mul_pos hM (sq_pos_of_pos hε.1)),
      fun y hy hnorm ↦ ?_⟩
    have hy_in := mem_physicalDomain_iff.mp hy
    let u : ℝ := 1 - y.1
    let v : ℝ := y.2 - 3 / (3 + α)
    have hu_nn : 0 ≤ u := sub_nonneg.mpr hy_in.1.2
    have hmax : max u |v| = ε := by
      rw [← hnorm, ptE4_apply, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_sub_comm y.1 1, abs_of_nonneg hu_nn]
    have hv_lt : |v| < r₀ := ((le_max_right u |v|).trans_eq hmax).trans_lt hε.2
    have hKv : K * |v| ≤ 1 / 8 := by
      calc K * |v| ≤ K * r₀ := mul_le_mul_of_nonneg_left hv_lt.le hK.le
        _ ≤ K * (1 / (8 * K)) := mul_le_mul_of_nonneg_left hr₀_K hK.le
        _ = 1 / 8 := by field_simp [hK.ne']
    have hexp_ge : 1 / 2 ≤ Real.exp (-K * v) := by
      have h1 := Real.add_one_le_exp (-K * v)
      have h2 := mul_le_mul_of_nonneg_left (le_abs_self v) hK.le
      linarith only [h1, h2, hKv]
    rcases max_cases u |v| with ⟨hu_eq, _⟩ | ⟨hv_eq, _⟩
    · have hu_eps : u = ε := hu_eq ▸ hmax
      have h1 : ε / 2 ≤ u * Real.exp (-K * v) := by
        rw [hu_eps]; nlinarith only [hexp_ge, hε.1]
      have h2 : 0 ≤ M * v ^ 2 := mul_nonneg hM.le (sq_nonneg v)
      change min (ε / 2) (M * ε ^ 2) ≤ u * Real.exp (-K * v) + M * v ^ 2
      exact (min_le_left _ _).trans (by linarith only [h1, h2])
    · have hv_sq : v ^ 2 = ε ^ 2 := by
        rw [← sq_abs v]; exact congrArg (· ^ 2) (hv_eq ▸ hmax)
      have h1 : 0 ≤ u * Real.exp (-K * v) := mul_nonneg hu_nn (Real.exp_pos _).le
      change min (ε / 2) (M * ε ^ 2) ≤ u * Real.exp (-K * v) + M * v ^ 2
      exact (min_le_right _ _).trans (by rw [hv_sq]; linarith only [h1])
  · have hV_deriv : HasFDerivAt V (V' y) y := by
      have hx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := y)
      have hz := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := y)
      have h1x := (hasFDerivAt_const (1 : ℝ) y).sub hx
      have hzv := hz.sub_const (3 / (3 + α))
      have hexp := (Real.hasDerivAt_exp (-K * (y.2 - 3 / (3 + α)))).comp_hasFDerivAt y
        (hzv.const_mul (-K))
      have hsq := (hzv.pow 2).const_mul M
      refine ((h1x.mul hexp).add hsq).congr_fderiv (ContinuousLinearMap.ext fun ⟨dx, dz⟩ ↦ ?_)
      simp [V', add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd']
      ring
    refine ⟨hV_deriv, ?_⟩
    simpa only [V', add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul] using
      vfE_ptE4_lyapunov_dissipative hα hw rfl rfl rfl rfl rfl rfl rfl rfl rfl
        hK hM hP₀ ha hC₁ hDu hDv hr₀ hr₀_one hr₀_K hr₀_u hr₀_v hy

/-- For `α > 0`, `w ≥ 0`, and `δ ≤ 3 * (1 + w)`, `E₄(1, 3 / (3 + α))` is Lyapunov stable in
`physicalDomain` (Sec. 3.3.1 `L816`, Table 3 `L1437–1440`). -/
theorem isLyapunovStableIn_vfE_ptE4_of_le {w α δ : ℝ} (hα : 0 < α) (hw : 0 ≤ w)
    (hδ : δ ≤ 3 * (1 + w)) :
    ODE.IsLyapunovStableIn (vfE w α δ) physicalDomain (ptE4 α) := by
  rcases lt_or_eq_of_le hδ with hlt | rfl
  · exact isLyapunovStableIn_vfE_ptE4 hα hlt
  · exact isLyapunovStableIn_vfE_ptE4_of_eq hα hw

end Papers.arxiv_2604_21770
