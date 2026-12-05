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
public import Papers.arxiv_2604_21770.ModelFBoundary

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Dynamical Analysis of Model F (`Q = Γ̄ ρ_dm ρ_f / (ρ_dm + ρ_f)`)

Re-exports `Papers.arxiv_2604_21770.ModelFSetup` (critical points, boundary invariance,
equilibrium classification, Jacobian) and `Papers.arxiv_2604_21770.ModelFBoundary`
(`F₀`, `F₁`, `F₂`, `F₃` analysis), and completes Section 3.3.2, Section 4, and Table 3
(`\label{tab:model3-positive-w}`, lines 1455–1497 and 1510–1513) of Halder et al.
(`arXiv:2604.21770v2`) for `vfF w α ν` (`ν = Γ̄ / H₀`):

* `F₄ = (1, 3 / (3 + α))`: de Sitter deceleration (`q = -1`), eigenvalues, Hurwitz asymptotic
  stability for `ν < α (1 + w)`, saddle instability for `ν > α (1 + w)`, quadratic-wedge
  instability at threshold `ν = α (1 + w)` when `w > 0`, and Lyapunov-only stability at
  `w = 0, ν = α`.
* `F₅`: interior coexistence equilibrium (`0 < w`, `α < ν < α (1 + w)`), exact Table 3 caption
  trace/determinant/eigenvalue formulas (`jacF_ptF5_trace`, `jacF_ptF5_det`,
  `eval_charpoly_jacF_ptF5`), hyperbolic saddle instability, and endpoint collapses
  (`ptF5_collapse_of_eq_left`, `ptF5_collapse_of_eq_right`).
* `F₆(x_c, 1)`, `F₇(x_c, 0)`, omitted equilibrium curve `ptFcurve`, and global interior
  non-existence of accelerating scaling attractors (`no_scaling_attractor_vfF`).

## Main results

* `eval_charpoly_jacF_ptF4`, `isLocallyAsymptoticallyStable_vfF_ptF4`,
  `not_isLyapunovStableIn_vfF_ptF4_of_gt`, `not_isLyapunovStableIn_vfF_ptF4_of_eq_pos`,
  `isLyapunovStableIn_vfF_ptF4_of_eq_w_zero`
* `jacF_ptF5_trace`, `jacF_ptF5_det`, `eval_charpoly_jacF_ptF5`,
  `not_isLyapunovStableIn_vfF_ptF5`, `ptF5_collapse_of_eq_left`, `ptF5_collapse_of_eq_right`
* `eval_charpoly_jacF_ptF6`, `not_isLyapunovStableIn_vfF_ptF6_of_pos`,
  `isLyapunovStableIn_vfF_ptF6_zero_of_w_zero`, `eval_charpoly_jacF_ptF7`,
  `not_isLyapunovStableIn_vfF_ptF7`, `not_isLocallyAsymptoticallyStable_vfF_ptFcurve`,
  `no_scaling_attractor_vfF`

## Source correspondence & formalization notes

- `Matter_Creation+interaction.tex`: Sec. 3.3.2 (lines 874–929),
  Sec. 4 (lines 1033, 1115, 1167), and Table 3 (lines 1455–1497, 1510–1513).
- `F₃(1, 1)` is unconditionally unstable in `physicalDomain` for all `ν : ℝ` (saddle for
  `ν < α`), refuting the prose claim `"stable for ν < α"` (L909, L1033, L1115, L1167; Table 3
  L1474 already states saddle for `ν < α` and omits `ν = α`). At `ν = α (1 + w)` (L911, L1480),
  `F₄` is unstable for `w > 0` and Lyapunov-only for `w = 0, ν = α`. Table 3 omits `ν = α` at
  `F₂` (unstable for `w > 0`, Lyapunov stable for `w = 0`), omits `ptFcurve`, improperly extends
  `F₅` to the endpoints (`ptF5_collapse_of_eq_left`/`right`), and mislabels `F₆(0, 1)` at `w = 0`
  (L1490).
-/

public section

open Filter Matrix Metric Set Topology

namespace Papers.arxiv_2604_21770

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

/-! ### 5b. Critical Point `F₄` and Threshold Stability Analysis -/

/-- At `F₄` (`α > 0`), the deceleration parameter is `q = -1` (de Sitter). -/
theorem decelerationParam_ptF4 {w α : ℝ} (hα : 0 < α) :
    decelerationParam w α (ptF4 α).1 (ptF4 α).2 = -1 :=
  have hz := ptF4_snd_mem_Ioo hα
  (regZ_eq_zero_iff_decelerationParam_eq_neg_one hz.1.ne' hz.2.ne).mp
    (by rw [Prod.eta, ← vfF_snd w α 0, vfF_ptF4 w hα 0, Prod.snd_zero])

private lemma jacF_ptF4_entries (w : ℝ) {α : ℝ} (hα : 0 < α) (ν : ℝ) :
    jacF w α ν (ptF4 α) 0 0 = 3 * (ν - α * (1 + w)) / (3 + α) ∧
    jacF w α ν (ptF4 α) 0 1 = 0 ∧
    jacF w α ν (ptF4 α) 1 1 = -3 * α / (2 * (3 + α)) := by
  have h3α : 3 + α ≠ 0 := by linarith
  exact ⟨by simp only [jacF_apply, ptF4_apply, mat2_00]; field_simp [h3α]; ring,
    by simp [jacF_apply, ptF4_apply],
    by simp only [jacF_apply, ptF4_apply, mat2_11]; field_simp [h3α]; ring⟩

/-- Eigenvalues of `jacF` at `F₄` (`α > 0`) are `3 (ν - α (1 + w)) / (3 + α)` and
`-3 α / (2 (3 + α))`. -/
theorem eval_charpoly_jacF_ptF4 (w : ℝ) {α : ℝ} (hα : 0 < α) (ν : ℝ) (μ : ℂ) :
    ((jacF w α ν (ptF4 α)).map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = ((3 * (ν - α * (1 + w)) / (3 + α) : ℝ) : ℂ) ∨
      μ = ((-3 * α / (2 * (3 + α)) : ℝ) : ℂ) := by
  obtain ⟨h00, h01, h11⟩ := jacF_ptF4_entries w hα ν
  refine eval_charpoly_finTwo_eq_iff_of_sum_prod
    (by rw [Matrix.trace_fin_two, h00, h11]; push_cast; ring)
    (by rw [Matrix.det_fin_two, h00, h01, h11, zero_mul, sub_zero]; push_cast; ring) μ

/-- For `α > 0` and `ν < α (1 + w)`, `F₄` is locally asymptotically stable. -/
theorem isLocallyAsymptoticallyStable_vfF_ptF4 {w α ν : ℝ} (hα : 0 < α)
    (hν : ν < α * (1 + w)) :
    ODE.IsLocallyAsymptoticallyStable (vfF w α ν) (ptF4 α) := by
  obtain ⟨h00, h01, h11⟩ := jacF_ptF4_entries w hα ν
  have h3α : 0 < 3 + α := by linarith
  have heig1 : 3 * (ν - α * (1 + w)) / (3 + α) < 0 := div_neg_of_neg_of_pos (by linarith) h3α
  have heig2 : -3 * α / (2 * (3 + α)) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  exact ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz (vfF_ptF4 w hα ν)
    (hasFDerivAt_vfF w α ν (ptF4 α)) (by rw [Matrix.trace_fin_two, h00, h11]; linarith)
    (by
      rw [Matrix.det_fin_two, h00, h01, h11, zero_mul, sub_zero]
      exact mul_pos_of_neg_of_neg heig1 heig2)

/-- For `α > 0` and `ν < α (1 + w)`, `F₄` is Lyapunov stable in `physicalDomain`. -/
theorem isLyapunovStableIn_vfF_ptF4 {w α ν : ℝ} (hα : 0 < α) (hν : ν < α * (1 + w)) :
    ODE.IsLyapunovStableIn (vfF w α ν) physicalDomain (ptF4 α) :=
  isLyapunovStableIn_of_isLocallyAsymptoticallyStable_of_mem
    (isLocallyAsymptoticallyStable_vfF_ptF4 hα hν) (ptF4_mem_physicalDomain hα)

/-- For `α > 0` and `ν > α (1 + w)`, `F₄` has negative Jacobian determinant (saddle). -/
theorem jacF_ptF4_det_neg_of_gt {w α ν : ℝ} (hα : 0 < α) (hν : α * (1 + w) < ν) :
    (jacF w α ν (ptF4 α)).det < 0 := by
  obtain ⟨h00, h01, h11⟩ := jacF_ptF4_entries w hα ν
  rw [Matrix.det_fin_two, h00, h01, h11, zero_mul, sub_zero]
  exact mul_neg_of_pos_of_neg (div_pos (by linarith) (by linarith))
    (div_neg_of_neg_of_pos (by linarith) (by linarith))

/-- For `α > 0` and `ν > α (1 + w)`, `F₄` is unstable in `physicalDomain`. -/
theorem not_isLyapunovStableIn_vfF_ptF4_of_gt {w α ν : ℝ} (hα : 0 < α)
    (hν : α * (1 + w) < ν) :
    ¬ ODE.IsLyapunovStableIn (vfF w α ν) physicalDomain (ptF4 α) := by
  let h : ℝ × ℝ → ℝ := fun q ↦ q.1 * (-ν * q.2 + 3 * w * (1 - q.2) + α * q.2)
  have hh_neg : h (1, 3 / (3 + α)) < 0 := by
    rw [show h (1, 3 / (3 + α)) = 3 * (α * (1 + w) - ν) / (3 + α) by
      dsimp [h]; field_simp [show 3 + α ≠ 0 by linarith]; ring]
    exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hz_mem : (3 / (3 + α) : ℝ) ∈ Icc 0 1 := by
    have hz := ptF4_snd_mem_Ioo hα
    rw [ptF4_apply] at hz
    exact Ioo_subset_Icc_self hz
  rw [ptF4_apply]
  exact not_isLyapunovStableIn_of_one_sub_x_neg (h := h) (contDiff_vfF w α ν)
    (fun q ↦ by simp only [vfF_apply]; dsimp [h]; ring)
    (Continuous.continuousAt (by fun_prop)) hz_mem hh_neg

/-- For `α > 0` and `ν > α (1 + w)`, `F₄` is unconstrainedly unstable. -/
theorem not_isLyapunovStable_vfF_ptF4_of_gt {w α ν : ℝ} (hα : 0 < α)
    (hν : α * (1 + w) < ν) :
    ¬ ODE.IsLyapunovStable (vfF w α ν) (ptF4 α) :=
  ODE.not_isLyapunovStable_of_contDiffAt_det_neg (vfF_ptF4 w hα ν)
    (contDiff_vfF w α ν).contDiffAt (hasFDerivAt_vfF w α ν (ptF4 α))
    (jacF_ptF4_det_neg_of_gt hα hν)

private lemma ptF4_wedge_ineq {w α A m u v : ℝ} (hw : 0 < w) (hα : 0 < α)
    (hA_eq : A = 3 + α) (hm_eq : m = 3 * α ^ 2 / (8 * A ^ 4))
    (hu0 : 0 ≤ u) (hu_half : u ≤ 1 / 2) (hv0 : 0 ≤ v) (hv_α : v ≤ α / (2 * A))
    (hvm : v ≤ m * u) :
    m * (w * A * u * (1 - u) * v) ≤
      (3 / 2) * (3 / A + v) * (α / A - v) *
        (α * (1 + w) * u / A - v * (1 + w * u + α * (1 - u) / 3)) := by
  have hA_pos : 0 < A := by linarith
  have hm_pos : 0 < m := by rw [hm_eq]; positivity
  have h1z_ge : α / (2 * A) ≤ α / A - v := by
    linarith [show α / A - α / (2 * A) = α / (2 * A) by field_simp [hA_pos.ne']; ring]
  have hzz_le : 3 / A + v ≤ 1 := by
    linarith [show 3 / A + α / A = 1 by rw [← add_div, ← hA_eq, div_self hA_pos.ne'],
      div_le_div_of_nonneg_left hα.le hA_pos (by linarith : A ≤ 2 * A)]
  have h1z_le : α / A - v ≤ 1 := by linarith [(div_le_one hA_pos).mpr (by linarith : α ≤ A)]
  have hv1 : v ≤ 1 := hv_α.trans ((div_le_one (by positivity)).mpr (by linarith))
  have h1 : m * (w * A * u * (1 - u) * v) ≤ w * A * m * u := by
    have h1u_v := mul_le_mul (by linarith : 1 - u ≤ 1) hv1 hv0 zero_le_one
    linarith [mul_le_mul_of_nonneg_left h1u_v (by positivity : 0 ≤ m * (w * A * u))]
  have hneg : (3 / 2) * (3 / A + v) * (α / A - v) * (v * (1 + w * u + α * (1 - u) / 3)) ≤
      ((A + 3 * w) / 2) * m * u := by
    have hpre : (3 / 2) * (3 / A + v) * (α / A - v) ≤ 3 / 2 := by
      linarith [mul_le_mul hzz_le h1z_le (le_trans (by positivity) h1z_ge) zero_le_one]
    have hbr_nn : 0 ≤ 1 + w * u + α * (1 - u) / 3 := by nlinarith
    linarith [mul_le_mul hpre (mul_le_mul hvm (by nlinarith [hw.le, hα.le] :
      1 + w * u + α * (1 - u) / 3 ≤ A / 3 + w) hbr_nn (by positivity))
      (mul_nonneg hv0 hbr_nn) (by norm_num)]
  have hpos : 9 * α ^ 2 * (1 + w) * u / (4 * A ^ 3) ≤
      (3 / 2) * (3 / A + v) * (α / A - v) * (α * (1 + w) * u / A) := by
    have hzz := mul_le_mul (by linarith : 3 / A ≤ 3 / A + v) h1z_ge (by positivity)
      (by positivity : 0 ≤ 3 / A + v)
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hzz (by norm_num : (0 : ℝ) ≤ 3 / 2))
      (by positivity : 0 ≤ α * (1 + w) * u / A)
    linarith [show 3 / 2 * (3 / A * (α / (2 * A))) * (α * (1 + w) * u / A) =
      9 * α ^ 2 * (1 + w) * u / (4 * A ^ 3) by field_simp [hA_pos.ne']; ring]
  have hcoef : (w * A + (A + 3 * w) / 2) * m ≤ 9 * α ^ 2 * (1 + w) / (4 * A ^ 3) := by
    have h2 := mul_le_mul_of_nonneg_right
      (show w * A + (A + 3 * w) / 2 ≤ 2 * A * (1 + w) by nlinarith) hm_pos.le
    have h3 : 2 * A * (1 + w) * m = 3 * α ^ 2 * (1 + w) / (4 * A ^ 3) := by
      rw [hm_eq]; field_simp [hA_pos.ne']; ring
    linarith [show 0 ≤ 3 * α ^ 2 * (1 + w) / (4 * A ^ 3) by positivity,
      show 9 * α ^ 2 * (1 + w) / (4 * A ^ 3) =
        3 * (3 * α ^ 2 * (1 + w) / (4 * A ^ 3)) by ring]
  have hfinal := mul_le_mul_of_nonneg_right hcoef hu0
  rw [div_mul_eq_mul_div] at hfinal
  linarith [show w * A * m * u + ((A + 3 * w) / 2) * m * u = (w * A + (A + 3 * w) / 2) * m * u
      by ring,
    show (3 / 2) * (3 / A + v) * (α / A - v) *
        (α * (1 + w) * u / A - v * (1 + w * u + α * (1 - u) / 3)) =
      (3 / 2) * (3 / A + v) * (α / A - v) * (α * (1 + w) * u / A) -
        (3 / 2) * (3 / A + v) * (α / A - v) * (v * (1 + w * u + α * (1 - u) / 3)) by ring]

/-- **Model F erratum (L911, Table 3 L1480)**: at the threshold `ν = α (1 + w)` with `w > 0`
and `α > 0`, `F₄ = (1, 3 / (3 + α))` is unstable in `physicalDomain` via a quadratic wedge in
`u = 1 - x`, `v = z - 3 / (3 + α)` (`m = 3 α² / (8 (3 + α)⁴)`). -/
theorem not_isLyapunovStableIn_vfF_ptF4_of_eq_pos {w α : ℝ} (hw : 0 < w) (hα : 0 < α) :
    ¬ ODE.IsLyapunovStableIn (vfF w α (α * (1 + w))) physicalDomain (ptF4 α) := by
  let A : ℝ := 3 + α; have hA_pos : 0 < A := by dsimp [A]; linarith
  let r₀ : ℝ := min (1 / 2) (min (3 / (2 * A)) (α / (2 * A)))
  let m : ℝ := 3 * α ^ 2 / (8 * A ^ 4); let c : ℝ := w * A * m / 2
  have hr₀_pos : 0 < r₀ := lt_min (by norm_num)
    (lt_min (div_pos (by norm_num) (by positivity)) (div_pos hα (by positivity)))
  have hm_pos : 0 < m := by positivity
  have hr₀_half : r₀ ≤ 1 / 2 := min_le_left _ _
  have hr₀_α : r₀ ≤ α / (2 * A) := (min_le_right _ _).trans (min_le_right _ _)
  have hsum_A : 3 / A + α / (2 * A) ≤ 1 := by
    rw [div_add_div _ _ hA_pos.ne' (by positivity), div_le_one (by positivity)]
    dsimp [A]; nlinarith
  rw [ptF4_apply]
  refine not_isLyapunovStableIn_of_quadratic_wedge (s₁ := -1) (s₂ := 1)
    (r₀ := r₀) (m := m) (c := c) (Or.inr rfl) (Or.inl rfl) hr₀_pos hm_pos (by positivity)
    (contDiff_vfF w α (α * (1 + w))) (fun q hu hv ↦ ?_) (fun q hu hv hvm ↦ ?_) (fun δ hδ ↦ ?_)
  · have hu' : 0 ≤ 1 - q.1 ∧ 1 - q.1 ≤ r₀ := by simpa [mem_Icc, neg_mul, neg_sub] using hu
    have hv' : m * (1 - q.1) ≤ q.2 - 3 / A := by
      simp only [mem_Icc, one_mul, neg_mul, neg_sub] at hv; exact hv.1
    have hf1 : (-1 : ℝ) * (vfF w α (α * (1 + w)) q).1 =
        w * A * (1 - q.1) * q.1 * (q.2 - 3 / A) := by
      simp only [vfF_apply]; dsimp [A]; field_simp [hA_pos.ne']; ring
    have hstep : (w * A * (1 - q.1)) * (1 / 2) * (m * (1 - q.1)) ≤
        (w * A * (1 - q.1)) * q.1 * (q.2 - 3 / A) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by linarith [hu'.2] : 1 / 2 ≤ q.1)
        (mul_nonneg (by positivity) hu'.1)) hv' (mul_nonneg hm_pos.le hu'.1)
        (mul_nonneg (mul_nonneg (by positivity) hu'.1) (by linarith [hu'.2]))
    rwa [hf1, show c * (-1 * (q.1 - 1)) ^ 2 = (w * A * (1 - q.1)) * (1 / 2) * (m * (1 - q.1)) by
      dsimp [c]; ring]
  · have hu' : 0 ≤ 1 - q.1 ∧ 1 - q.1 ≤ r₀ := by simpa [mem_Icc, neg_mul, neg_sub] using hu
    have hv' : m * (1 - q.1) / 2 ≤ q.2 - 3 / A ∧ q.2 - 3 / A ≤ r₀ := by
      simpa [mem_Icc, one_mul, neg_mul, neg_sub] using hv
    have hv_le : q.2 - 3 / A ≤ m * (1 - q.1) := by simpa [one_mul, neg_mul, neg_sub] using hvm
    have h11q_nn : 0 ≤ 1 - (1 - q.1) := by dsimp [r₀] at hu'; linarith [hu'.2]
    have hv0 : 0 ≤ q.2 - 3 / A := by linarith [hv'.1, mul_nonneg hm_pos.le hu'.1]
    rw [show (-1 : ℝ) * (vfF w α (α * (1 + w)) q).1 =
          w * A * (1 - q.1) * (1 - (1 - q.1)) * (q.2 - 3 / A) by
        simp only [vfF_apply]; dsimp [A]; field_simp [hA_pos.ne']; ring,
      show 1 * (vfF w α (α * (1 + w)) q).2 = (3 / 2) * (3 / A + (q.2 - 3 / A)) *
          (α / A - (q.2 - 3 / A)) * (α * (1 + w) * (1 - q.1) / A -
            (q.2 - 3 / A) * (1 + w * (1 - q.1) + α * (1 - (1 - q.1)) / 3)) by
        simp only [vfF_apply, one_mul]; dsimp [A]; field_simp [hA_pos.ne']; ring]
    exact ⟨mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hu'.1) h11q_nn) hv0,
      ptF4_wedge_ineq (A := A) (m := m) hw hα rfl rfl hu'.1
        (hu'.2.trans hr₀_half) hv0 (hv'.2.trans hr₀_α) hv_le⟩
  · obtain ⟨u₀, hu₀_pos, hu₀_δ, hmu₀_δ, hu₀_r, hmu₀_r⟩ := wedge_ball_aux hr₀_pos hm_pos hδ
    have hu₀_half : u₀ ≤ 1 / 2 := (hu₀_r.trans (half_le_self hr₀_pos.le)).trans hr₀_half
    have hmu₀_α : m * u₀ ≤ α / (2 * A) := (hmu₀_r.trans (half_le_self hr₀_pos.le)).trans hr₀_α
    refine ⟨(1 - u₀, 3 / A + m * u₀), ⟨?_, ?_⟩, ?_⟩
    · rw [mem_ball_iff_norm]; change max |(1 - u₀) - 1| |(3 / A + m * u₀) - 3 / A| < δ
      rw [sub_sub_cancel_left, abs_neg, add_sub_cancel_left, abs_of_pos hu₀_pos,
        abs_of_pos (mul_pos hm_pos hu₀_pos)]; exact max_lt hu₀_δ hmu₀_δ
    · rw [mem_physicalDomain_iff]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by positivity, by linarith⟩⟩
    · rw [show (-1 : ℝ) * ((1 - u₀) - 1) = u₀ by ring,
        show (1 : ℝ) * (3 / A + m * u₀ - 3 / (3 + α)) = m * u₀ by dsimp [A]; ring]
      exact ⟨hu₀_pos, hu₀_r, le_rfl, hmu₀_r⟩

/-- Unconstrained instability of `F₄` at `ν = α (1 + w)` when `w > 0` and `α > 0`. -/
theorem not_isLyapunovStable_vfF_ptF4_of_eq_pos {w α : ℝ} (hw : 0 < w) (hα : 0 < α) :
    ¬ ODE.IsLyapunovStable (vfF w α (α * (1 + w))) (ptF4 α) :=
  ODE.not_isLyapunovStable_of_not_isLyapunovStableIn (ptF4_mem_physicalDomain hα)
    (not_isLyapunovStableIn_vfF_ptF4_of_eq_pos hw hα)

/-- **Table 3 (`F₄` at `w = 0, ν = α`)**: at `w = 0, ν = α` (`α > 0`), `x` is constant along
trajectories and `F₄ = (1, 3 / (3 + α))` is Lyapunov stable in `physicalDomain`. -/
theorem isLyapunovStableIn_vfF_ptF4_of_eq_w_zero {α : ℝ} (hα : 0 < α) :
    ODE.IsLyapunovStableIn (vfF 0 α α) physicalDomain (ptF4 α) := by
  refine ⟨vfF_ptF4 0 hα α, ptF4_mem_physicalDomain hα, fun ε hε ↦ ?_⟩
  let δ : ℝ := ε / (2 * α / 3 + 1); have hδ : 0 < δ := div_pos hε (by positivity)
  have hδ_le : δ ≤ ε := div_le_self hε.le (by linarith)
  refine ⟨δ, hδ, fun T hT x hx hx₀ hinit t ht ↦ ?_⟩
  have hx0_in := mem_physicalDomain_iff.mp hx₀
  have hnorm0 : max |(x 0).1 - 1| |(x 0).2 - 3 / (3 + α)| < δ := by
    simpa [ptF4_apply, Prod.norm_def] using hinit
  have h1x_lt : 1 - (x 0).1 < δ := by
    have := (le_max_left |(x 0).1 - 1| |(x 0).2 - 3 / (3 + α)|).trans_lt hnorm0
    rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx0_in.1.2)] at this
  have hz0_lt : |(x 0).2 - 3 / (3 + α)| < δ :=
    (le_max_right |(x 0).1 - 1| |(x 0).2 - 3 / (3 + α)|).trans_lt hnorm0
  have hconst := fst_eq_const_of_vfF_w_zero_eq hx
  have hphys := vfF_mem_physicalDomain_of_local 0 α α (hx.apply_zero ▸ hx₀) hx
  let x₀ : ℝ := (x 0).1; let zstar : ℝ := 3 / (3 + α * x₀)
  have hden0 : 0 < 3 + α * x₀ := by nlinarith [hx0_in.1.1]
  have hden1 : 0 < 3 + α := by linarith
  have hW_le := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
    (V := fun s ↦ ((x s).2 - zstar) ^ 2)
    (V' := fun s ↦ 2 * ((x s).2 - zstar) * regZ 0 α (x s)) (lam := 0)
    ((((continuous_snd.comp_continuousOn hx.continuousOn).mono
      (Icc_subset_Icc_right ht.2)).sub continuousOn_const).pow 2)
    (fun s hs ↦ by
      have hd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
        (hx.hasDerivWithinAt_Ici ⟨hs.1, hs.2.trans_le ht.2⟩)
      exact ((by simpa only [Function.comp_def, ContinuousLinearMap.coe_snd', vfF_snd] using
        hd.sub_const zstar : HasDerivWithinAt (fun r ↦ (x r).2 - zstar)
          (regZ 0 α (x s)) (Ici s) s).pow 2).congr_deriv (by ring))
    (fun s hs ↦ by
      have hzs := (mem_physicalDomain_iff.mp (hphys s ⟨hs.1, hs.2.le.trans ht.2⟩)).2
      have hxs : (x s).1 = x₀ := hconst s ⟨hs.1, hs.2.le.trans ht.2⟩
      rw [show 2 * ((x s).2 - zstar) * regZ 0 α (x s) =
          -(3 + α * x₀) * (x s).2 * (1 - (x s).2) * ((x s).2 - zstar) ^ 2 by
          simp only [regZ_apply, hxs, zero_mul, add_zero, one_mul]
          dsimp [zstar]; field_simp [hden0.ne']; ring, neg_zero, zero_mul]
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) hzs.1) (sub_nonneg.mpr hzs.2))
        (sq_nonneg _))
    ⟨ht.1, le_rfl⟩
  have hwt_abs : |(x t).2 - zstar| ≤ |(x 0).2 - zstar| := sq_le_sq.mp (by simpa using hW_le)
  have hgap : |zstar - 3 / (3 + α)| ≤ (α / 3) * (1 - x₀) := by
    rw [show zstar - 3 / (3 + α) = 3 * α * (1 - x₀) / ((3 + α * x₀) * (3 + α)) by
        dsimp [zstar]; field_simp [hden0.ne', hden1.ne']; ring,
      abs_of_nonneg (div_nonneg (by nlinarith [hx0_in.1.2]) (mul_pos hden0 hden1).le)]
    linarith [div_le_div_of_nonneg_left (by nlinarith [hx0_in.1.2] : 0 ≤ 3 * α * (1 - x₀))
      (by norm_num : (0 : ℝ) < 9) (by nlinarith [hx0_in.1.1] : 9 ≤ (3 + α * x₀) * (3 + α))]
  have h1 := abs_sub_le ((x t).2) zstar (3 / (3 + α))
  have h2 : |(x 0).2 - zstar| ≤ |(x 0).2 - 3 / (3 + α)| + |zstar - 3 / (3 + α)| := by
    simpa only [abs_sub_comm zstar] using abs_sub_le ((x 0).2) (3 / (3 + α)) zstar
  have hε_eq : (2 * α / 3 + 1) * δ = ε := by
    dsimp [δ]; field_simp [show 2 * α / 3 + 1 ≠ 0 by positivity]
  rw [ptF4_apply]
  change max |(x t).1 - 1| |(x t).2 - 3 / (3 + α)| < ε
  rw [hconst t ht, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx0_in.1.2)]
  exact max_lt (lt_of_lt_of_le h1x_lt hδ_le) (by nlinarith [h1x_lt, hz0_lt])

/-! ### 6. Interior Point `F₅`, Caption Eigenvalues, `F₆`, `F₇`, and Scaling Attractor -/

/-- For `0 < w` and `α < ν < α (1 + w)`, `F₅` lies in the strict interior `(0, 1) × (0, 1)`. -/
theorem ptF5_mem_interior {w α ν : ℝ} (hw : 0 < w) (hαν : α < ν) (hνw : ν < α * (1 + w)) :
    ptF5 w α ν ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
  obtain ⟨_, _, hDx, hDz⟩ := ptF5_pos_aux hw hαν hνw
  rw [ptF5_apply, mem_prod, mem_Ioo, mem_Ioo]
  exact ⟨⟨div_pos (mul_pos (by linarith) (sub_pos.mpr hαν)) hDx,
      (div_lt_one hDx).mpr (by linarith)⟩,
    ⟨div_pos (by linarith) hDz, (div_lt_one hDz).mpr (by linarith)⟩⟩

/-- For `0 < w` and `α < ν < α (1 + w)`, `F₅` belongs to `physicalDomain`. -/
theorem ptF5_mem_physicalDomain {w α ν : ℝ} (hw : 0 < w) (hαν : α < ν)
    (hνw : ν < α * (1 + w)) : ptF5 w α ν ∈ physicalDomain :=
  mem_physicalDomain_iff.mpr
    (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self (ptF5_mem_interior hw hαν hνw))

/-- At `F₅` (`0 < w`, `α < ν < α (1 + w)`), the deceleration parameter is `q = -1`. -/
theorem decelerationParam_ptF5 {w α ν : ℝ} (hw : 0 < w) (hαν : α < ν) (hνw : ν < α * (1 + w)) :
    decelerationParam w α (ptF5 w α ν).1 (ptF5 w α ν).2 = -1 :=
  have hz := (ptF5_mem_interior hw hαν hνw).2
  (regZ_eq_zero_iff_decelerationParam_eq_neg_one hz.1.ne' hz.2.ne).mp
    (by rw [Prod.eta, ← vfF_snd w α ν, vfF_ptF5 hw hαν hνw, Prod.snd_zero])

private lemma jacF_ptF5_entries {w α ν : ℝ} (hw : 0 < w) (hαν : α < ν) (hνw : ν < α * (1 + w)) :
    let D := 3 * w + ν - α; let x := (ptF5 w α ν).1; let z := (ptF5 w α ν).2
    jacF w α ν (ptF5 w α ν) 0 0 = 0 ∧ jacF w α ν (ptF5 w α ν) 0 1 = -x * (1 - x) * D ∧
    jacF w α ν (ptF5 w α ν) 1 0 = -(3 / 2) * z * (1 - z) * (ν * w / D) ∧
    jacF w α ν (ptF5 w α ν) 1 1 = 3 * α * (1 + w) * (α - ν) / (2 * ν * D) := by
  obtain ⟨_, hν, _, hDz⟩ := ptF5_pos_aux hw hαν hνw
  obtain ⟨_, h1z, h1wx⟩ := ptF5_one_sub_eqs hw.ne' hν.ne' hDz.ne'
  refine ⟨by simp only [jacF_apply, mat2_00]; rw [h1z, ptF5_apply]; ring,
    by simp only [jacF_apply, mat2_01]; ring, ?_, ?_⟩
  · simp only [jacF_apply, mat2_10]
    rw [show -w * (1 - (ptF5 w α ν).2) - α * (ptF5 w α ν).2 / 3 = -(ν * w / (3 * w + ν - α)) by
      rw [h1z, ptF5_apply]; ring]; ring
  · simp only [jacF_apply, mat2_11]
    rw [show (1 + w * (1 - (ptF5 w α ν).1)) * (1 - (ptF5 w α ν).2) -
        α * (ptF5 w α ν).1 * (ptF5 w α ν).2 / 3 = 0 by
        rw [h1wx, h1z, ptF5_apply]; field_simp [hw.ne']; ring, mul_zero, zero_add,
      show -(1 + w * (1 - (ptF5 w α ν).1)) - α * (ptF5 w α ν).1 / 3 =
        -(α * (1 + w) * (3 * w + ν - α) / (3 * ν * w)) by
        rw [h1wx, ptF5_apply]; field_simp [hw.ne', hν.ne']; ring, h1z, ptF5_apply]
    field_simp [hw.ne', hν.ne', hDz.ne']; ring

private lemma phiF_S_sq_sub_T (w α ν : ℝ) :
    phiF_S w α ν ^ 2 - phiF_T w α ν = 72 * (1 + w) * ν * (ν - α * (1 + w)) := by
  rw [phiF_S_apply, phiF_T_apply]; ring

/-- Exact Table 3 caption trace identity for `F₅`:
`2 * (α - ν) * phiF_S w α ν / phiF_R w α ν = (jacF w α ν (ptF5 w α ν)).trace`. -/
theorem jacF_ptF5_trace {w α ν : ℝ} (hw : 0 < w) (hαν : α < ν) (hνw : ν < α * (1 + w)) :
    2 * (α - ν) * phiF_S w α ν / phiF_R w α ν = (jacF w α ν (ptF5 w α ν)).trace := by
  obtain ⟨_, hν, _, hDz⟩ := ptF5_pos_aux hw hαν hνw
  obtain ⟨h00, _, _, h11⟩ := jacF_ptF5_entries hw hαν hνw
  rw [Matrix.trace_fin_two, h00, h11, zero_add, phiF_S_apply, phiF_R_apply,
    show 3 * w - α + ν = 3 * w + ν - α by ring]
  field_simp [hν.ne', hDz.ne']; ring

/-- Exact Table 3 caption determinant identity for `F₅`:
`(α - ν) ^ 2 * (phiF_S w α ν ^ 2 - phiF_T w α ν) / phiF_R w α ν ^ 2 =`
`(jacF w α ν (ptF5 w α ν)).det`. -/
theorem jacF_ptF5_det {w α ν : ℝ} (hw : 0 < w) (hαν : α < ν) (hνw : ν < α * (1 + w)) :
    (α - ν) ^ 2 * (phiF_S w α ν ^ 2 - phiF_T w α ν) / phiF_R w α ν ^ 2 =
      (jacF w α ν (ptF5 w α ν)).det := by
  obtain ⟨_, hν, _, hDz⟩ := ptF5_pos_aux hw hαν hνw
  obtain ⟨h1x, h1z, _⟩ := ptF5_one_sub_eqs hw.ne' hν.ne' hDz.ne'
  obtain ⟨h00, h01, h10, _⟩ := jacF_ptF5_entries hw hαν hνw
  rw [Matrix.det_fin_two, h00, h01, h10, zero_mul, zero_sub, phiF_S_sq_sub_T, phiF_R_apply,
    show 3 * w - α + ν = 3 * w + ν - α by ring, h1x, h1z, ptF5_apply]
  field_simp [hw.ne', hν.ne', hDz.ne']; ring

/-- In the interior regime `0 < w`, `α < ν < α (1 + w)`, `phiF_S ^ 2 - phiF_T < 0`, so
`phiF_T > 0`. -/
theorem phiF_T_pos {w α ν : ℝ} (hw : 0 < w) (hαν : α < ν) (hνw : ν < α * (1 + w)) :
    0 < phiF_T w α ν := by
  obtain ⟨_, hν, _, _⟩ := ptF5_pos_aux hw hαν hνw
  nlinarith [phiF_S_sq_sub_T w α ν, sq_nonneg (phiF_S w α ν),
    mul_neg_of_pos_of_neg (mul_pos (by positivity) hν) (sub_neg.mpr hνw)]

/-- Exact Table 3 caption eigenvalues of `jacF` at `F₅`:
`Φ_{1,2} = ((α - ν) / R) (S ± √T)`. -/
theorem eval_charpoly_jacF_ptF5 {w α ν : ℝ} (hw : 0 < w) (hαν : α < ν)
    (hνw : ν < α * (1 + w)) (μ : ℂ) :
    ((jacF w α ν (ptF5 w α ν)).map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = (((α - ν) * (phiF_S w α ν + Real.sqrt (phiF_T w α ν)) / phiF_R w α ν : ℝ) : ℂ) ∨
      μ = (((α - ν) * (phiF_S w α ν - Real.sqrt (phiF_T w α ν)) / phiF_R w α ν : ℝ) : ℂ) := by
  obtain ⟨_, hν, _, _⟩ := ptF5_pos_aux hw hαν hνw
  have hR : phiF_R w α ν ≠ 0 := by
    rw [phiF_R_apply]; exact mul_ne_zero (by linarith) (by linarith)
  have hs := Real.sq_sqrt (phiF_T_pos hw hαν hνw).le
  refine eval_charpoly_finTwo_eq_iff_of_sum_prod
    (by exact_mod_cast (by rw [← jacF_ptF5_trace hw hαν hνw]; field_simp [hR]; ring)) ?_ μ
  exact_mod_cast (by
    rw [← jacF_ptF5_det hw hαν hνw, show
      ((α - ν) * (phiF_S w α ν + Real.sqrt (phiF_T w α ν)) / phiF_R w α ν) *
        ((α - ν) * (phiF_S w α ν - Real.sqrt (phiF_T w α ν)) / phiF_R w α ν) =
      (α - ν) ^ 2 * (phiF_S w α ν ^ 2 - Real.sqrt (phiF_T w α ν) ^ 2) / phiF_R w α ν ^ 2 by
        field_simp [hR]; ring, hs])

/-- In the coexistence regime `0 < w`, `α < ν < α (1 + w)`, `F₅` has strictly negative Jacobian
determinant (hyperbolic saddle). -/
theorem jacF_ptF5_det_neg {w α ν : ℝ} (hw : 0 < w) (hαν : α < ν) (hνw : ν < α * (1 + w)) :
    (jacF w α ν (ptF5 w α ν)).det < 0 := by
  obtain ⟨_, hν, _, _⟩ := ptF5_pos_aux hw hαν hνw
  rw [← jacF_ptF5_det hw hαν hνw, phiF_S_sq_sub_T]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (sub_ne_zero.mpr hαν.ne))
    (mul_neg_of_pos_of_neg (mul_pos (by positivity) hν) (sub_neg.mpr hνw)))
    (sq_pos_of_pos (by rw [phiF_R_apply]; nlinarith))

/-- For `0 < w` and `α < ν < α (1 + w)`, `F₅` is unconstrainedly unstable (saddle). -/
theorem not_isLyapunovStable_vfF_ptF5 {w α ν : ℝ} (hw : 0 < w) (hαν : α < ν)
    (hνw : ν < α * (1 + w)) : ¬ ODE.IsLyapunovStable (vfF w α ν) (ptF5 w α ν) :=
  ODE.not_isLyapunovStable_of_contDiffAt_det_neg (vfF_ptF5 hw hαν hνw)
    (contDiff_vfF w α ν).contDiffAt (hasFDerivAt_vfF w α ν (ptF5 w α ν))
    (jacF_ptF5_det_neg hw hαν hνw)

/-- For `0 < w` and `α < ν < α (1 + w)`, `F₅` is unstable in `physicalDomain`. -/
theorem not_isLyapunovStableIn_vfF_ptF5 {w α ν : ℝ} (hw : 0 < w) (hαν : α < ν)
    (hνw : ν < α * (1 + w)) :
    ¬ ODE.IsLyapunovStableIn (vfF w α ν) physicalDomain (ptF5 w α ν) :=
  (isLyapunovStableIn_physicalDomain_iff_of_interior (ptF5_mem_interior hw hαν hνw).1
    (ptF5_mem_interior hw hαν hνw).2).not.mpr (not_isLyapunovStable_vfF_ptF5 hw hαν hνw)

/-- **Table 3 collapse erratum (`F₅` at `ν = α`)**: for `w ≠ 0`, `ptF5 w α α` collapses to
`ptF2 = (0, 1)` (`Ω_dm = 0`), with undetermined deceleration parameter `q` when `α > 0`. -/
theorem ptF5_collapse_of_eq_left {w α : ℝ} (hw : w ≠ 0) (hα : 0 < α) :
    ptF5 w α α = ptF2 ∧ (ptF5 w α α).1 = 0 ∧
      ptF5 w α α ∉ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ∧
      ∀ L : ℝ, ¬ Tendsto (fun p : ℝ × ℝ ↦ decelerationParam w α p.1 p.2)
        (𝓝[Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1] (ptF5 w α α)) (𝓝 L) := by
  have heq : ptF5 w α α = ptF2 := by
    ext <;> simp only [ptF5_apply, ptF2_apply]
    · simp
    · rw [show 3 * w + α - α = 3 * w by ring, div_self (mul_ne_zero (by norm_num) hw)]
  refine ⟨heq, by rw [heq, ptF2_apply],
    fun h ↦ by rw [heq, ptF2_apply] at h; exact lt_irrefl _ h.1.1,
    fun L ↦ by rw [heq]; exact not_tendsto_decelerationParam_ptF2 hα L⟩

/-- **Table 3 collapse erratum (`F₅` at `ν = α (1 + w)`)**: for `w > 0` and `α > 0`,
`ptF5 w α (α (1 + w))` collapses to boundary point `ptF4 α = (1, 3 / (3 + α))` (`Ω_f = 0`). -/
theorem ptF5_collapse_of_eq_right {w α : ℝ} (hw : 0 < w) (hα : 0 < α) :
    ptF5 w α (α * (1 + w)) = ptF4 α ∧
      ptF5 w α (α * (1 + w)) ∉ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
  have heq : ptF5 w α (α * (1 + w)) = ptF4 α := by
    ext <;> simp only [ptF5_apply, ptF4_apply]
    · rw [show (1 + w) * (α * (1 + w) - α) = α * (1 + w) * w by ring,
        div_self (mul_ne_zero (mul_ne_zero hα.ne' (by linarith)) hw.ne')]
    · rw [show 3 * w + α * (1 + w) - α = (3 + α) * w by ring]
      field_simp [hw.ne', show 3 + α ≠ 0 by linarith]
  exact ⟨heq, fun h ↦ by rw [heq, ptF4_apply] at h; exact lt_irrefl _ h.1.2⟩

/-- `F₆(x_c, 1)` belongs to `physicalDomain` for `x_c ∈ [0, 1]`. -/
theorem ptF6_mem_physicalDomain {xc : ℝ} (hxc : xc ∈ Icc 0 1) : ptF6 xc ∈ physicalDomain := by
  simp only [ptF6_apply, mem_physicalDomain_iff]; exact ⟨hxc, zero_le_one, le_rfl⟩

/-- `F₆(x_c, 1)` is an equilibrium of `vfF w α α` (`ν = α`). -/
theorem vfF_ptF6 (w α xc : ℝ) : vfF w α α (ptF6 xc) = 0 := by simp [vfF_apply, ptF6_apply]

/-- Eigenvalues of `jacF` at `F₆(x_c, 1)` (`ν = α`) are `0` and `α x_c / 2` (`= ν x_c / 2`). -/
theorem eval_charpoly_jacF_ptF6 (w α xc : ℝ) (μ : ℂ) :
    ((jacF w α α (ptF6 xc)).map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = 0 ∨ μ = ((α * xc / 2 : ℝ) : ℂ) := by
  have hM : jacF w α α (ptF6 xc) = mat2 0 (-3 * w * xc * (1 - xc)) 0 (α * xc / 2) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [jacF_apply, ptF6_apply] <;> ring
  rw [hM]; exact (charpoly_mat2_of_triangular (Or.inr rfl) μ).trans (by simp)

/-- At `F₆(x_c, 1)` with `α > 0` and `x_c > 0`, `q → -∞` along `{p | p.2 < 1}`. -/
theorem tendsto_decelerationParam_ptF6 {w α xc : ℝ} (hα : 0 < α) (hxc : 0 < xc) :
    Tendsto (fun p : ℝ × ℝ ↦ decelerationParam w α p.1 p.2)
      (𝓝[{p : ℝ × ℝ | p.2 < 1}] (ptF6 xc)) atBot := by
  rw [ptF6_apply]; exact tendsto_decelerationParam_at_one_pos hα hxc

/-- For `α > 0` and `x_c ∈ (0, 1]`, `F₆(x_c, 1)` is unstable in `physicalDomain`. -/
theorem not_isLyapunovStableIn_vfF_ptF6_of_pos {w α xc : ℝ} (hα : 0 < α)
    (hxc : xc ∈ Icc 0 1) (hxc_pos : 0 < xc) :
    ¬ ODE.IsLyapunovStableIn (vfF w α α) physicalDomain (ptF6 xc) :=
  (ptF6_apply xc).symm ▸ not_isLyapunovStableIn_of_one_sub_z_pos (contDiff_vfF w α α)
    (vfF_snd w α α) hxc (mul_pos hα hxc_pos)

/-- For `α > 0` and `x_c ∈ (0, 1]`, `F₆(x_c, 1)` is unconstrainedly unstable. -/
theorem not_isLyapunovStable_vfF_ptF6_of_pos {w α xc : ℝ} (hα : 0 < α)
    (hxc : xc ∈ Icc 0 1) (hxc_pos : 0 < xc) :
    ¬ ODE.IsLyapunovStable (vfF w α α) (ptF6 xc) :=
  ODE.not_isLyapunovStable_of_not_isLyapunovStableIn (ptF6_mem_physicalDomain hxc)
    (not_isLyapunovStableIn_vfF_ptF6_of_pos hα hxc hxc_pos)

/-- For `w > 0` and `α > 0`, `F₆(0, 1) = F₂` is unstable in `physicalDomain`. -/
theorem not_isLyapunovStableIn_vfF_ptF6_zero_of_w_pos {w α : ℝ} (hw : 0 < w) (hα : 0 < α) :
    ¬ ODE.IsLyapunovStableIn (vfF w α α) physicalDomain (ptF6 0) := by
  simpa only [ptF6_apply, ptF2_apply] using not_isLyapunovStableIn_vfF_ptF2_of_eq_pos hw hα

/-- **Table 3 (`F₆(0, 1)` erratum, line 1490)**: when `w = 0`, `F₆(0, 1) = F₂` is Lyapunov stable
in `physicalDomain`, refuting the unqualified `"Unstable"` claim for `0 ≤ x_c ≤ 1`. -/
theorem isLyapunovStableIn_vfF_ptF6_zero_of_w_zero (α : ℝ) :
    ODE.IsLyapunovStableIn (vfF 0 α α) physicalDomain (ptF6 0) := by
  simpa only [ptF6_apply, ptF2_apply] using isLyapunovStableIn_vfF_ptF2_of_eq_w_zero α

/-- `F₇(x_c, 0)` belongs to `physicalDomain` for `x_c ∈ [0, 1]`. -/
theorem ptF7_mem_physicalDomain {xc : ℝ} (hxc : xc ∈ Icc 0 1) : ptF7 xc ∈ physicalDomain := by
  simp only [ptF7_apply, mem_physicalDomain_iff]; exact ⟨hxc, le_rfl, zero_le_one⟩

/-- `F₇(x_c, 0)` is an equilibrium of `vfF 0 α ν` (`w = 0`). -/
theorem vfF_ptF7 (α ν xc : ℝ) : vfF 0 α ν (ptF7 xc) = 0 := by simp [vfF_apply, ptF7_apply]

/-- Deceleration parameter at `F₇(x_c, 0)` (`w = 0`): `q = 1 / 2`. -/
theorem decelerationParam_ptF7 (α xc : ℝ) :
    decelerationParam 0 α (ptF7 xc).1 (ptF7 xc).2 = 1 / 2 := by simp [ptF7_apply]

/-- Eigenvalues of `jacF` at `F₇(x_c, 0)` (`w = 0`) are `0` and `3 / 2`. -/
theorem eval_charpoly_jacF_ptF7 (α ν xc : ℝ) (μ : ℂ) :
    ((jacF 0 α ν (ptF7 xc)).map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = 0 ∨ μ = ((3 / 2 : ℝ) : ℂ) := by
  have hM : jacF 0 α ν (ptF7 xc) = mat2 0 (xc * (1 - xc) * (α - ν)) 0 (3 / 2) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [jacF_apply, ptF7_apply]
  rw [hM]; exact (charpoly_mat2_of_triangular (Or.inr rfl) μ).trans (by simp)

/-- `F₇(x_c, 0)` is unstable in `physicalDomain` for every `x_c ∈ [0, 1]`. -/
theorem not_isLyapunovStableIn_vfF_ptF7 {α ν xc : ℝ} (hxc : xc ∈ Icc 0 1) :
    ¬ ODE.IsLyapunovStableIn (vfF 0 α ν) physicalDomain (ptF7 xc) :=
  (ptF7_apply xc).symm ▸ not_isLyapunovStableIn_of_z_pos (contDiff_vfF 0 α ν) (vfF_snd 0 α ν)
    hxc (by norm_num)

/-- Unconstrained instability at `F₇(x_c, 0)` for every `x_c ∈ [0, 1]`. -/
theorem not_isLyapunovStable_vfF_ptF7 {α ν xc : ℝ} (hxc : xc ∈ Icc 0 1) :
    ¬ ODE.IsLyapunovStable (vfF 0 α ν) (ptF7 xc) :=
  ODE.not_isLyapunovStable_of_not_isLyapunovStableIn (ptF7_mem_physicalDomain hxc)
    (not_isLyapunovStableIn_vfF_ptF7 hxc)

/-- At `w = 0, ν = α` (`α ≥ 0`), no point on the equilibrium curve `ptFcurve α x₀` (`x₀ ∈ [0, 1]`)
is locally attracting even inside `physicalDomain`, because every neighborhood contains distinct
equilibria on `ptFcurve α`. -/
theorem not_locallyAttractingIn_physicalDomain_vfF_ptFcurve {α x₀ : ℝ}
    (hα : 0 ≤ α) (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) :
    ¬ ∃ δ > 0, ∀ x : ℝ → ℝ × ℝ,
      ODE.IsGlobalForwardODESol (vfF 0 α α) physicalDomain (x 0) x →
      ‖x 0 - ptFcurve α x₀‖ < δ → Tendsto x atTop (𝓝 (ptFcurve α x₀)) := by
  rintro ⟨δ, hδ, hattr⟩
  have hcont_curve : ContinuousAt (ptFcurve α) x₀ := by
    have heq : ptFcurve α = fun xc ↦ (xc, 3 / (3 + α * xc)) := funext (ptFcurve_apply α)
    rw [heq]
    exact ContinuousAt.prodMk continuousAt_id
      (ContinuousAt.div (Continuous.continuousAt (by fun_prop))
        (Continuous.continuousAt (by fun_prop)) (by nlinarith [hx₀.1]))
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp hcont_curve δ hδ
  let d : ℝ := min (1 / 4 : ℝ) (r / 2); let s : ℝ := if x₀ ≤ 1 / 2 then d else -d
  have hd_pos : 0 < d := lt_min (by norm_num) (half_pos hr)
  have hd_lt : d < r := (min_le_right _ _).trans_lt (half_lt_self hr)
  have hs_abs : |s| < r := by dsimp [s]; split_ifs <;> simp [abs_of_pos hd_pos, hd_lt]
  have hx1_mem : x₀ + s ∈ Icc (0 : ℝ) 1 := by
    have hd_le : d ≤ 1 / 4 := min_le_left _ _
    dsimp [s]; split_ifs <;> exact ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩
  let q : ℝ × ℝ := ptFcurve α (x₀ + s)
  have hq_sol : ODE.IsGlobalForwardODESol (vfF 0 α α) physicalDomain q (fun _ ↦ q) :=
    ODE.isGlobalForwardODESol_const_iff.mpr
      ⟨ptFcurve_mem_physicalDomain hα hx1_mem,
        ptFcurve_eq_zero_of_w_zero_eq (by nlinarith [hx1_mem.1] : 3 + α * (x₀ + s) ≠ 0)⟩
  have hfst := congrArg Prod.fst (tendsto_const_nhds_iff.mp (hattr (fun _ ↦ q) hq_sol
    (by rw [← dist_eq_norm]; exact hball (by simpa [Real.dist_eq] using hs_abs))))
  simp only [q, ptFcurve_apply] at hfst; dsimp [s] at hfst; split_ifs at hfst <;> linarith

/-- At `w = 0, ν = α` (`α ≥ 0`), no point on `ptFcurve α x₀` (`x₀ ∈ [0, 1]`) is locally
asymptotically stable. -/
theorem not_isLocallyAsymptoticallyStable_vfF_ptFcurve {α x₀ : ℝ}
    (hα : 0 ≤ α) (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) :
    ¬ ODE.IsLocallyAsymptoticallyStable (vfF 0 α α) (ptFcurve α x₀) := fun ⟨_, δ, hδ, hattr⟩ ↦
  not_locallyAttractingIn_physicalDomain_vfF_ptFcurve hα hx₀
    ⟨δ, hδ, fun x hx hinit ↦ hattr x (hx.mono_domain (subset_univ _)) hinit⟩

/-- **Table 3 (`F₄` at `w = 0, ν = α`) non-attraction**: at `w = 0, ν = α` (`α > 0`), `F₄` is
not locally asymptotically stable (since it lies on the continuum `ptFcurve α`). -/
theorem not_isLocallyAsymptoticallyStable_vfF_ptF4_of_eq_w_zero {α : ℝ} (hα : 0 < α) :
    ¬ ODE.IsLocallyAsymptoticallyStable (vfF 0 α α) (ptF4 α) := by
  simpa only [ptFcurve_one] using
    not_isLocallyAsymptoticallyStable_vfF_ptFcurve hα.le ⟨zero_le_one, le_rfl⟩

/-- **Main Model F non-existence theorem**: for `α > 0`, `w ≥ 0`, and **any** `ν : ℝ`, no strict
interior point `p ∈ (0, 1) × (0, 1)` is locally asymptotically stable for `vfF w α ν`. Hence
local mixed interaction `Q = Γ̄ ρ_dm ρ_f / (ρ_dm + ρ_f)` admits no accelerating scaling
attractor. -/
theorem no_scaling_attractor_vfF {w α : ℝ} (hα : 0 < α) (hw : 0 ≤ w) (ν : ℝ)
    {p : ℝ × ℝ} (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    ¬ ODE.IsLocallyAsymptoticallyStable (vfF w α ν) p := by
  intro hstab
  rcases (vfF_eq_zero_iff_mem_interior hα hw ν hp).mp hstab.apply_eq_zero with
    ⟨hw_pos, hαν, hνw, rfl⟩ | ⟨hw0, hνα, hp_eq⟩
  · exact not_isLyapunovStable_vfF_ptF5 hw_pos hαν hνw hstab.isLyapunovStable
  · rw [hw0, hνα, hp_eq] at hstab
    exact not_isLocallyAsymptoticallyStable_vfF_ptFcurve hα.le (Ioo_subset_Icc_self hp.1) hstab

end Papers.arxiv_2604_21770
