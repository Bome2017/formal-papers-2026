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

/-!
# Model E Boundary Critical Points (`E₀`, `E₁`, `E₂`, `E₃`, `E₆`) and Hyperbolic `E₄` Analysis

Point-by-point boundary and corner dynamical analysis for Model E (`vfE w α δ`) from Section 3.3.1
and Appendix Table 3 of Halder et al. (`arXiv:2604.21770v2`):

* **Corner equilibria `E₀(0, 0)` and `E₁(1, 0)`**: decelerating unstable / saddle points with
  exact Jacobians, characteristic roots, and `not_isLyapunovStableIn`.
* **Upper-boundary corners `E₂(0, 1)` and `E₃(1, 1)`**: non-hyperbolic saddle `E₂` with
  undetermined `q`, and accelerating hyperbolic saddle `E₃` with `q → -∞`.
* **Critical line `E₆(x_c, 0)` (`δ = 3 * w`)**: decelerating unstable continuum for all `w ≥ 0`,
  including `w = 0, δ = 0` (`ptE6_w_zero_erratum`).
* **Dark-matter-dominated de Sitter point `E₄(1, 3 / (3 + α))`**: Hurwitz asymptotic stability
  for `δ < 3 * (1 + w)`, hyperbolic saddle instability for `δ > 3 * (1 + w)`, and determinant
  degeneracy at `δ = 3 * (1 + w)`.

## Main declarations

* `not_isLyapunovStableIn_vfE_ptE0`, `not_isLyapunovStable_vfE_ptE0_saddle`,
  `jacE_ptE0_degenerate_at_threshold`
* `not_isLyapunovStableIn_vfE_ptE1`, `not_isLyapunovStable_vfE_ptE1_saddle`
* `not_isLyapunovStableIn_vfE_ptE2`, `not_tendsto_decelerationParam_ptE2`
* `not_isLyapunovStableIn_vfE_ptE3`, `not_isLyapunovStable_vfE_ptE3`,
  `tendsto_decelerationParam_ptE3`
* `not_isLyapunovStableIn_vfE_ptE6`, `ptE6_w_zero_erratum`
* `isLocallyAsymptoticallyStable_vfE_ptE4`, `isLyapunovStableIn_vfE_ptE4`,
  `not_isLyapunovStableIn_vfE_ptE4_of_gt`, `jacE_ptE4_det_eq_zero_of_eq`

## Source correspondence

- `Matter_Creation+interaction.tex`:
  Sec. 3.3.1 (lines 781–840) and Appendix Table 3 (`\label{tab:model3-positive-w}`,
  lines 1416–1453).
-/

public section

open Filter Matrix Metric Set Topology

namespace Papers.arxiv_2604_21770

/-! ### 4. Boundary and Corner Critical Points (`E₀`, `E₁`, `E₂`, `E₃`, `E₆`) -/

private lemma charpoly_mat2_of_triangular {a b c d : ℝ} (h : b = 0 ∨ c = 0) (μ : ℂ) :
    ((mat2 a b c d).map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = (a : ℂ) ∨ μ = (d : ℂ) :=
  eval_charpoly_finTwo_eq_iff_of_sum_prod
    (by rw [mat2_trace, Complex.ofReal_add])
    (by rw [mat2_det]; rcases h with rfl | rfl <;> simp [Complex.ofReal_mul])
    μ

/-! #### Critical Point `E₀(0, 0)` -/

/-- `E₀ = (0, 0)` lies in `physicalDomain`. -/
theorem ptE0_mem_physicalDomain : ptE0 ∈ physicalDomain := by
  simp [ptE0_apply, mem_physicalDomain_iff]

/-- Deceleration parameter `q = (1 + 3 * w) / 2` at `E₀(0, 0)`. -/
theorem decelerationParam_ptE0 (w α : ℝ) :
    decelerationParam w α ptE0.1 ptE0.2 = (1 + 3 * w) / 2 := by
  simp [ptE0_apply]

/-- For `w ≥ 0`, the deceleration parameter at `E₀(0, 0)` is strictly positive. -/
theorem decelerationParam_ptE0_pos {w α : ℝ} (hw : 0 ≤ w) :
    0 < decelerationParam w α ptE0.1 ptE0.2 := by
  rw [decelerationParam_ptE0]; linarith

/-- Jacobian matrix of `vfE w α δ` at `E₀(0, 0)`. -/
theorem jacE_ptE0 (w α δ : ℝ) :
    jacE w α δ ptE0 = mat2 (3 * w - δ) 0 0 ((3 / 2) * (1 + w)) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [jacE_apply, ptE0_apply]; ring

/-- Characteristic roots of `jacE w α δ` at `E₀(0, 0)` are `3 * w - δ` and `(3 / 2) * (1 + w)`. -/
theorem eval_charpoly_jacE_ptE0 (w α δ : ℝ) (μ : ℂ) :
    ((jacE w α δ ptE0).map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = ((3 * w - δ : ℝ) : ℂ) ∨ μ = (((3 / 2) * (1 + w) : ℝ) : ℂ) := by
  rw [jacE_ptE0]
  exact charpoly_mat2_of_triangular (Or.inl rfl) μ

/-- `E₀(0, 0)` is never Lyapunov stable in `physicalDomain` when `w ≥ 0` (for any `δ`). -/
theorem not_isLyapunovStableIn_vfE_ptE0 {w α δ : ℝ} (hw : 0 ≤ w) :
    ¬ ODE.IsLyapunovStableIn (vfE w α δ) physicalDomain ptE0 := by
  rw [ptE0_apply]
  exact not_isLyapunovStableIn_of_z_pos (contDiff_vfE w α δ) (vfE_snd w α δ)
    ⟨le_rfl, zero_le_one⟩ (by linarith)

/-- `E₀(0, 0)` is never Lyapunov stable (unconstrained) when `w ≥ 0`. -/
theorem not_isLyapunovStable_vfE_ptE0 {w α δ : ℝ} (hw : 0 ≤ w) :
    ¬ ODE.IsLyapunovStable (vfE w α δ) ptE0 :=
  ODE.not_isLyapunovStable_of_not_isLyapunovStableIn ptE0_mem_physicalDomain
    (not_isLyapunovStableIn_vfE_ptE0 hw)

/-- For `δ > 3 * w` (`w ≥ 0`), `E₀(0, 0)` is a hyperbolic saddle (`det < 0`) and is not
Lyapunov stable. -/
theorem not_isLyapunovStable_vfE_ptE0_saddle {w α δ : ℝ} (hw : 0 ≤ w) (hδ : 3 * w < δ) :
    (jacE w α δ ptE0).det < 0 ∧ ¬ ODE.IsLyapunovStable (vfE w α δ) ptE0 := by
  have hdet : (jacE w α δ ptE0).det < 0 := by
    rw [jacE_ptE0, mat2_det]
    have h1 : 3 * w - δ < 0 := sub_neg.mpr hδ
    have h2 : 0 < (3 / 2 : ℝ) * (1 + w) := by linarith
    nlinarith
  exact ⟨hdet, not_isLyapunovStable_vfE_ptE0 hw⟩

/-- At the threshold `δ = 3 * w`, `jacE` at `E₀(0, 0)` has zero eigenvalue and zero determinant. -/
theorem jacE_ptE0_degenerate_at_threshold (w α : ℝ) :
    ((jacE w α (3 * w) ptE0).map Complex.ofReal).charpoly.eval 0 = 0 ∧
      (jacE w α (3 * w) ptE0).det = 0 := by
  refine ⟨(eval_charpoly_jacE_ptE0 w α (3 * w) 0).mpr (Or.inl (by simp)), ?_⟩
  rw [jacE_ptE0, mat2_det]; ring

/-! #### Critical Point `E₁(1, 0)` -/

/-- `E₁ = (1, 0)` lies in `physicalDomain`. -/
theorem ptE1_mem_physicalDomain : ptE1 ∈ physicalDomain := by
  simp [ptE1_apply, mem_physicalDomain_iff]

/-- Deceleration parameter `q = 1 / 2` at `E₁(1, 0)`. -/
theorem decelerationParam_ptE1 (w α : ℝ) :
    decelerationParam w α ptE1.1 ptE1.2 = 1 / 2 := by
  simp [ptE1_apply]

/-- Jacobian matrix of `vfE w α δ` at `E₁(1, 0)`. -/
theorem jacE_ptE1 (w α δ : ℝ) :
    jacE w α δ ptE1 = mat2 (δ - 3 * w) 0 0 (3 / 2) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [jacE_apply, ptE1_apply]; ring

/-- Characteristic roots of `jacE w α δ` at `E₁(1, 0)` are `δ - 3 * w` and `3 / 2`. -/
theorem eval_charpoly_jacE_ptE1 (w α δ : ℝ) (μ : ℂ) :
    ((jacE w α δ ptE1).map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = ((δ - 3 * w : ℝ) : ℂ) ∨ μ = ((3 / 2 : ℝ) : ℂ) := by
  rw [jacE_ptE1]
  exact charpoly_mat2_of_triangular (Or.inl rfl) μ

/-- `E₁(1, 0)` is never Lyapunov stable in `physicalDomain` (for all `w, α, δ : ℝ`). -/
theorem not_isLyapunovStableIn_vfE_ptE1 (w α δ : ℝ) :
    ¬ ODE.IsLyapunovStableIn (vfE w α δ) physicalDomain ptE1 := by
  rw [ptE1_apply]
  exact not_isLyapunovStableIn_of_z_pos (contDiff_vfE w α δ) (vfE_snd w α δ)
    ⟨zero_le_one, le_rfl⟩ (by norm_num)

/-- `E₁(1, 0)` is never Lyapunov stable (unconstrained) for any `w, α, δ : ℝ`. -/
theorem not_isLyapunovStable_vfE_ptE1 (w α δ : ℝ) :
    ¬ ODE.IsLyapunovStable (vfE w α δ) ptE1 :=
  ODE.not_isLyapunovStable_of_not_isLyapunovStableIn ptE1_mem_physicalDomain
    (not_isLyapunovStableIn_vfE_ptE1 w α δ)

/-- For `δ < 3 * w`, `E₁(1, 0)` is a hyperbolic saddle (`det < 0`) and is not Lyapunov stable. -/
theorem not_isLyapunovStable_vfE_ptE1_saddle {w α δ : ℝ} (hδ : δ < 3 * w) :
    (jacE w α δ ptE1).det < 0 ∧ ¬ ODE.IsLyapunovStable (vfE w α δ) ptE1 := by
  have hdet : (jacE w α δ ptE1).det < 0 := by
    rw [jacE_ptE1, mat2_det]; linarith
  exact ⟨hdet, not_isLyapunovStable_vfE_ptE1 w α δ⟩

/-! #### Critical Point `E₂(0, 1)` -/

/-- `E₂ = (0, 1)` lies in `physicalDomain`. -/
theorem ptE2_mem_physicalDomain : ptE2 ∈ physicalDomain := by
  simp [ptE2_apply, mem_physicalDomain_iff]

/-- Jacobian matrix of `vfE w α δ` at `E₂(0, 1)`. -/
theorem jacE_ptE2 (w α δ : ℝ) : jacE w α δ ptE2 = mat2 α 0 0 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [jacE_apply, ptE2_apply]

/-- Characteristic roots of `jacE w α δ` at `E₂(0, 1)` are `α` and `0`. -/
theorem eval_charpoly_jacE_ptE2 (w α δ : ℝ) (μ : ℂ) :
    ((jacE w α δ ptE2).map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = (α : ℂ) ∨ μ = 0 := by
  rw [jacE_ptE2]
  exact (charpoly_mat2_of_triangular (Or.inl rfl) μ).trans (by simp)

/-- `E₂(0, 1)` is a non-hyperbolic saddle and is not Lyapunov stable in `physicalDomain`
when `α > 0`. -/
theorem not_isLyapunovStableIn_vfE_ptE2 {w α δ : ℝ} (hα : 0 < α) :
    ¬ ODE.IsLyapunovStableIn (vfE w α δ) physicalDomain ptE2 := by
  rw [ptE2_apply]
  exact not_isLyapunovStableIn_of_logistic_z_one hα fun x ↦
    Prod.ext (by simp [vfE_apply]; ring) (by simp [vfE_apply])

/-- `E₂(0, 1)` is not Lyapunov stable (unconstrained) when `α > 0`. -/
theorem not_isLyapunovStable_vfE_ptE2 {w α δ : ℝ} (hα : 0 < α) :
    ¬ ODE.IsLyapunovStable (vfE w α δ) ptE2 :=
  ODE.not_isLyapunovStable_of_not_isLyapunovStableIn ptE2_mem_physicalDomain
    (not_isLyapunovStableIn_vfE_ptE2 hα)

/-- At `E₂(0, 1)`, the deceleration parameter `q` is undetermined along the interior
`Ioo 0 1 ×ˢ Ioo 0 1` when `α > 0`. -/
theorem not_tendsto_decelerationParam_ptE2 {w α : ℝ} (hα : 0 < α) (L : ℝ) :
    ¬ Tendsto (fun p : ℝ × ℝ ↦ decelerationParam w α p.1 p.2)
      (𝓝[Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1] ptE2) (𝓝 L) := by
  rw [ptE2_apply]
  exact not_tendsto_decelerationParam_at_zero_one hα L

/-! #### Critical Point `E₃(1, 1)` -/

/-- `E₃ = (1, 1)` lies in `physicalDomain`. -/
theorem ptE3_mem_physicalDomain : ptE3 ∈ physicalDomain := by
  simp [ptE3_apply, mem_physicalDomain_iff]

/-- Jacobian matrix of `vfE w α δ` at `E₃(1, 1)`. -/
theorem jacE_ptE3 (w α δ : ℝ) : jacE w α δ ptE3 = mat2 (-α) 0 0 (α / 2) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [jacE_apply, ptE3_apply] <;> ring

/-- Characteristic roots of `jacE w α δ` at `E₃(1, 1)` are `-α` and `α / 2`. -/
theorem eval_charpoly_jacE_ptE3 (w α δ : ℝ) (μ : ℂ) :
    ((jacE w α δ ptE3).map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = ((-α : ℝ) : ℂ) ∨ μ = ((α / 2 : ℝ) : ℂ) := by
  rw [jacE_ptE3]
  exact charpoly_mat2_of_triangular (Or.inl rfl) μ

/-- `E₃(1, 1)` is not Lyapunov stable in `physicalDomain` when `α > 0`. -/
theorem not_isLyapunovStableIn_vfE_ptE3 {w α δ : ℝ} (hα : 0 < α) :
    ¬ ODE.IsLyapunovStableIn (vfE w α δ) physicalDomain ptE3 := by
  rw [ptE3_apply]
  exact not_isLyapunovStableIn_of_one_sub_z_pos (contDiff_vfE w α δ) (vfE_snd w α δ)
    ⟨zero_le_one, le_rfl⟩ (by linarith)

/-- `E₃(1, 1)` is a hyperbolic saddle (`det < 0`) and is not Lyapunov stable when `α > 0`. -/
theorem not_isLyapunovStable_vfE_ptE3 {w α δ : ℝ} (hα : 0 < α) :
    (jacE w α δ ptE3).det < 0 ∧ ¬ ODE.IsLyapunovStable (vfE w α δ) ptE3 := by
  have hdet : (jacE w α δ ptE3).det < 0 := by
    rw [jacE_ptE3, mat2_det]; nlinarith [sq_pos_of_pos hα]
  exact ⟨hdet, ODE.not_isLyapunovStable_of_contDiffAt_det_neg (vfE_ptE3_eq_zero w α δ)
    (contDiff_vfE w α δ).contDiffAt (hasFDerivAt_vfE w α δ ptE3) hdet⟩

/-- At `E₃(1, 1)`, `q → -∞` along `{p | p.2 < 1}` when `α > 0`. -/
theorem tendsto_decelerationParam_ptE3 {w α : ℝ} (hα : 0 < α) :
    Tendsto (fun p : ℝ × ℝ ↦ decelerationParam w α p.1 p.2)
      (𝓝[{p : ℝ × ℝ | p.2 < 1}] ptE3) atBot := by
  rw [ptE3_apply]
  exact tendsto_decelerationParam_at_one_pos hα one_pos

/-! #### Critical Line `E₆(x_c, 0)` (`δ = 3 * w`) and Table 3 L1447 Omission -/

/-- Every point `E₆(x_c) = (x_c, 0)` with `x_c ∈ [0, 1]` lies in `physicalDomain`. -/
theorem ptE6_mem_physicalDomain {xc : ℝ} (hxc : xc ∈ Icc 0 1) : ptE6 xc ∈ physicalDomain := by
  simp only [ptE6_apply, mem_physicalDomain_iff]
  exact ⟨hxc, le_rfl, zero_le_one⟩

/-- Deceleration parameter `q = (1 + 3 * w * (1 - x_c)) / 2` along `E₆(x_c, 0)`. -/
theorem decelerationParam_ptE6 (w α xc : ℝ) :
    decelerationParam w α (ptE6 xc).1 (ptE6 xc).2 = (1 + 3 * w * (1 - xc)) / 2 := by
  simp [ptE6_apply]

/-- Along `E₆(x_c, 0)` (`w ≥ 0`, `x_c ∈ [0, 1]`), the deceleration parameter is positive. -/
theorem decelerationParam_ptE6_pos {w α xc : ℝ} (hw : 0 ≤ w) (hxc : xc ∈ Icc 0 1) :
    0 < decelerationParam w α (ptE6 xc).1 (ptE6 xc).2 := by
  rw [decelerationParam_ptE6]
  have : 0 ≤ w * (1 - xc) := mul_nonneg hw (sub_nonneg.mpr hxc.2)
  linarith

/-- Jacobian matrix of `vfE w α (3 * w)` along the continuum `E₆(x_c, 0)`. -/
theorem jacE_ptE6 (w α xc : ℝ) :
    jacE w α (3 * w) (ptE6 xc) =
      mat2 0 (xc * (1 - xc) * α) 0 ((3 / 2) * (1 + w * (1 - xc))) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [jacE_apply, ptE6_apply]

/-- Characteristic roots of `jacE w α (3 * w)` along `E₆(x_c, 0)` are `0` and
`(3 / 2) * (1 + w * (1 - x_c))`. -/
theorem eval_charpoly_jacE_ptE6 (w α xc : ℝ) (μ : ℂ) :
    ((jacE w α (3 * w) (ptE6 xc)).map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = 0 ∨ μ = (((3 / 2) * (1 + w * (1 - xc)) : ℝ) : ℂ) := by
  rw [jacE_ptE6]
  exact (charpoly_mat2_of_triangular (Or.inr rfl) μ).trans (by simp)

/-- `E₆(x_c, 0)` is unstable in `physicalDomain` for all `w ≥ 0` (including `w = 0, δ = 0`)
and all `x_c ∈ [0, 1]`. -/
theorem not_isLyapunovStableIn_vfE_ptE6 {w α xc : ℝ} (hw : 0 ≤ w) (hxc : xc ∈ Icc 0 1) :
    ¬ ODE.IsLyapunovStableIn (vfE w α (3 * w)) physicalDomain (ptE6 xc) := by
  rw [ptE6_apply]
  have h1w : 0 < 1 + w * (1 - xc) := by
    have : 0 ≤ w * (1 - xc) := mul_nonneg hw (sub_nonneg.mpr hxc.2)
    linarith
  exact not_isLyapunovStableIn_of_z_pos (contDiff_vfE w α (3 * w)) (vfE_snd w α (3 * w)) hxc h1w

/-- `E₆(x_c, 0)` is not Lyapunov stable (unconstrained) for `w ≥ 0` and `x_c ∈ [0, 1]`. -/
theorem not_isLyapunovStable_vfE_ptE6 {w α xc : ℝ} (hw : 0 ≤ w) (hxc : xc ∈ Icc 0 1) :
    ¬ ODE.IsLyapunovStable (vfE w α (3 * w)) (ptE6 xc) :=
  ODE.not_isLyapunovStable_of_not_isLyapunovStableIn (ptE6_mem_physicalDomain hxc)
    (not_isLyapunovStableIn_vfE_ptE6 hw hxc)

/-- **Table 3 (L1447) erratum**: Table 3 requires `w ≠ 0` for `E₆(x_c, 0)`, whereas for
`w = 0, δ = 0` every point `ptE6 xc = (x_c, 0)` with `x_c ∈ [0, 1]` is still an equilibrium in
`physicalDomain` with eigenvalues `(0, 3 / 2)`, `q = 1 / 2 > 0`, and Chetaev instability. -/
theorem ptE6_w_zero_erratum (α : ℝ) {xc : ℝ} (hxc : xc ∈ Icc 0 1) :
    ptE6 xc ∈ physicalDomain ∧
      vfE 0 α 0 (ptE6 xc) = 0 ∧
      decelerationParam 0 α (ptE6 xc).1 (ptE6 xc).2 = 1 / 2 ∧
      (∀ μ : ℂ, ((jacE 0 α 0 (ptE6 xc)).map Complex.ofReal).charpoly.eval μ = 0 ↔
        μ = 0 ∨ μ = ((3 / 2 : ℝ) : ℂ)) ∧
      ¬ ODE.IsLyapunovStableIn (vfE 0 α 0) physicalDomain (ptE6 xc) := by
  refine ⟨ptE6_mem_physicalDomain hxc, ?_, ?_, ?_, ?_⟩
  · simpa only [mul_zero] using vfE_ptE6_eq_zero 0 α xc
  · simp
  · intro μ
    simpa only [mul_zero, sub_self, zero_mul, add_zero, mul_one] using
      eval_charpoly_jacE_ptE6 0 α xc μ
  · simpa only [mul_zero] using not_isLyapunovStableIn_vfE_ptE6 (w := 0) (α := α) le_rfl hxc

/-! ### 5. Critical Point `E₄(1, 3 / (3 + α))` -/

/-- For `α > 0`, the second coordinate of `E₄(1, 3 / (3 + α))` lies in `(0, 1)`. -/
theorem ptE4_snd_mem_Ioo {α : ℝ} (hα : 0 < α) : (ptE4 α).2 ∈ Ioo (0 : ℝ) 1 := by
  simp only [ptE4_apply, mem_Ioo]
  exact ⟨div_pos (by norm_num) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- For `α > 0`, `E₄(1, 3 / (3 + α))` lies in `physicalDomain`. -/
theorem ptE4_mem_physicalDomain {α : ℝ} (hα : 0 < α) : ptE4 α ∈ physicalDomain := by
  have h2 := ptE4_snd_mem_Ioo hα
  rw [ptE4_apply] at h2 ⊢
  exact mem_physicalDomain_iff.mpr ⟨⟨zero_le_one, le_rfl⟩, Ioo_subset_Icc_self h2⟩

/-- At `E₄(1, 3 / (3 + α))` (`α > 0`), `q = -1` (de Sitter acceleration). -/
theorem decelerationParam_ptE4 (w : ℝ) {α : ℝ} (hα : 0 < α) :
    decelerationParam w α (ptE4 α).1 (ptE4 α).2 = -1 := by
  have hz := ptE4_snd_mem_Ioo hα
  exact (regZ_eq_zero_iff_decelerationParam_eq_neg_one hz.1.ne' hz.2.ne).mp
    (by simpa [vfE_def] using
      congrArg Prod.snd (vfE_ptE4_eq_zero w (by linarith : 3 + α ≠ 0) 0))

/-- Exact Jacobian matrix of `vfE w α δ` at `E₄(1, 3 / (3 + α))` when `3 + α ≠ 0`. -/
theorem jacE_ptE4 (w : ℝ) {α : ℝ} (h3α : 3 + α ≠ 0) (δ : ℝ) :
    jacE w α δ (ptE4 α) =
      mat2 (α * (δ - 3 * w - 3) / (3 + α)) 0
        (-9 * α ^ 2 * (1 + w) / (2 * (3 + α) ^ 3))
        (-3 * α / (2 * (3 + α))) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [jacE_apply, ptE4_apply] <;> field_simp [h3α] <;> ring

/-- Characteristic roots of `jacE w α δ` at `E₄(1, 3 / (3 + α))` when `3 + α ≠ 0`. -/
theorem eval_charpoly_jacE_ptE4 (w : ℝ) {α : ℝ} (h3α : 3 + α ≠ 0) (δ : ℝ) (μ : ℂ) :
    ((jacE w α δ (ptE4 α)).map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = ((α * (δ - 3 * w - 3) / (3 + α) : ℝ) : ℂ) ∨
        μ = ((-3 * α / (2 * (3 + α)) : ℝ) : ℂ) := by
  rw [jacE_ptE4 w h3α δ]
  exact charpoly_mat2_of_triangular (Or.inl rfl) μ

/-- For `α > 0` and `δ < 3 * (1 + w)`, `E₄(1, 3 / (3 + α))` is locally asymptotically stable. -/
theorem isLocallyAsymptoticallyStable_vfE_ptE4 {w α δ : ℝ} (hα : 0 < α) (hδ : δ < 3 * (1 + w)) :
    ODE.IsLocallyAsymptoticallyStable (vfE w α δ) (ptE4 α) := by
  have h3α : 0 < 3 + α := by linarith
  have hM := jacE_ptE4 w h3α.ne' δ
  have heig1 : α * (δ - 3 * w - 3) / (3 + α) < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hα (by linarith)) h3α
  have heig2 : -3 * α / (2 * (3 + α)) < 0 :=
    div_neg_of_neg_of_pos (by linarith) (by linarith)
  have htr : (jacE w α δ (ptE4 α)).trace < 0 := by rw [hM, mat2_trace]; linarith
  have hdet : 0 < (jacE w α δ (ptE4 α)).det := by
    rw [hM, mat2_det, zero_mul, sub_zero]
    exact mul_pos_of_neg_of_neg heig1 heig2
  exact ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz
    (vfE_ptE4_eq_zero w h3α.ne' δ) (hasFDerivAt_vfE w α δ (ptE4 α)) htr hdet

/-- For `α > 0` and `δ < 3 * (1 + w)`, `E₄(1, 3 / (3 + α))` is Lyapunov stable in
`physicalDomain`. -/
theorem isLyapunovStableIn_vfE_ptE4 {w α δ : ℝ} (hα : 0 < α) (hδ : δ < 3 * (1 + w)) :
    ODE.IsLyapunovStableIn (vfE w α δ) physicalDomain (ptE4 α) :=
  isLyapunovStableIn_of_isLocallyAsymptoticallyStable_of_mem
    (isLocallyAsymptoticallyStable_vfE_ptE4 hα hδ) (ptE4_mem_physicalDomain hα)

/-- For `α > 0` and `δ > 3 * (1 + w)`, `E₄` has negative Jacobian determinant (hyperbolic
saddle). -/
theorem jacE_ptE4_det_neg_of_gt {w α δ : ℝ} (hα : 0 < α) (hδ : 3 * (1 + w) < δ) :
    (jacE w α δ (ptE4 α)).det < 0 := by
  have h3α : 0 < 3 + α := by linarith
  rw [jacE_ptE4 w h3α.ne' δ, mat2_det, zero_mul, sub_zero]
  have heig1 : 0 < α * (δ - 3 * w - 3) / (3 + α) :=
    div_pos (mul_pos hα (by linarith)) h3α
  have heig2 : -3 * α / (2 * (3 + α)) < 0 :=
    div_neg_of_neg_of_pos (by linarith) (by linarith)
  exact mul_neg_of_pos_of_neg heig1 heig2

/-- For `α > 0` and `δ > 3 * (1 + w)`, `E₄` is not Lyapunov stable in `physicalDomain`. -/
theorem not_isLyapunovStableIn_vfE_ptE4_of_gt {w α δ : ℝ} (hα : 0 < α) (hδ : 3 * (1 + w) < δ) :
    ¬ ODE.IsLyapunovStableIn (vfE w α δ) physicalDomain (ptE4 α) := by
  let h : ℝ × ℝ → ℝ := fun q ↦ q.1 * (-δ * (1 - q.2) + 3 * w * (1 - q.2) + α * q.2)
  have hh_neg : h (1, 3 / (3 + α)) < 0 := by
    have h3α : 0 < 3 + α := by linarith
    have heq : h (1, 3 / (3 + α)) = α * (3 * (1 + w) - δ) / (3 + α) := by
      dsimp [h]; field_simp [h3α.ne']; ring
    rw [heq]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hα (by linarith)) h3α
  simpa only [ptE4_apply] using not_isLyapunovStableIn_of_one_sub_x_neg (h := h)
    (contDiff_vfE w α δ) (fun q ↦ by simp [vfE_apply, h]; ring)
    (Continuous.continuousAt (by fun_prop))
    (by simpa only [ptE4_apply] using Ioo_subset_Icc_self (ptE4_snd_mem_Ioo hα)) hh_neg

/-- For `α > 0` and `δ > 3 * (1 + w)`, `E₄` is a hyperbolic saddle and not Lyapunov stable
(unconstrained). -/
theorem not_isLyapunovStable_vfE_ptE4_of_gt {w α δ : ℝ} (hα : 0 < α) (hδ : 3 * (1 + w) < δ) :
    ¬ ODE.IsLyapunovStable (vfE w α δ) (ptE4 α) :=
  ODE.not_isLyapunovStable_of_contDiffAt_det_neg (vfE_ptE4_eq_zero w (by linarith : 3 + α ≠ 0) δ)
    (contDiff_vfE w α δ).contDiffAt (hasFDerivAt_vfE w α δ (ptE4 α))
    (jacE_ptE4_det_neg_of_gt hα hδ)

/-- At the threshold `δ = 3 * (1 + w)`, the Jacobian determinant of `vfE` at `E₄` vanishes. -/
theorem jacE_ptE4_det_eq_zero_of_eq (w : ℝ) {α : ℝ} (h3α : 3 + α ≠ 0) :
    (jacE w α (3 * (1 + w)) (ptE4 α)).det = 0 := by
  rw [jacE_ptE4 w h3α (3 * (1 + w)), mat2_det, zero_mul, sub_zero]
  have hnum : 3 * (1 + w) - 3 * w - 3 = 0 := by ring
  rw [hnum, mul_zero, zero_div, zero_mul]

end Papers.arxiv_2604_21770
