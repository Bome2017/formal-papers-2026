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
public import Papers.arxiv_2604_21770.ModelECenter

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Dynamical Analysis of Model E (`Q = δ H ρ_dm ρ_f / (ρ_dm + ρ_f)`)

Complete formalization of Section 3.3.1, Table 3 (Model E), and the corresponding discussion in
Section 4 of Halder et al. (`arXiv:2604.21770v2`) for the regularized planar vector field
`vfE w α δ`. This module re-exports:

* `ModelESetup`: critical points `ptE0`–`ptE6`, Table 3 caption expressions `psiE_O`/`M`/`N`,
  exact Jacobian `jacE`, boundary invariance, unconditional global forward ODE existence, and
  complete equilibrium classification.
* `ModelEBoundary`: point-by-point analysis of `E₀`, `E₁`, `E₂`, `E₃`, `E₆` (including the
  `w = 0, δ = 0` Table 3 omission `ptE6_w_zero_erratum`), and hyperbolic/saddle analysis of `E₄`.
* `ModelECenter`: non-hyperbolic threshold Lyapunov stability of `E₄` at `δ = 3 * (1 + w)`
  (`isLyapunovStableIn_vfE_ptE4_of_eq`, `isLyapunovStableIn_vfE_ptE4_of_le`).

Here we prove Section 6: the accelerating scaling attractor `E₅` (`q = -1`,
`w_dm^{eff} = w_f^{eff} = -1`, exact Table 3 caption eigenvalue match, Hurwitz stability and
focus/node trichotomy for `3 * (1 + w) < δ`), non-existence of interior attractors for
`δ ≤ 3 * (1 + w)`, collapse of `E₅` onto `E₄` at `δ = 3 * (1 + w)` (`ptE5_collapse_of_eq`), and
the Figs. 5–6 / three-regime non-vacuity witness (`ptE5_fig5_fig6_witness`).

## Main declarations

* `ptE5_mem_interior`, `ptE5_mem_physicalDomain`, `decelerationParam_ptE5`,
  `effectiveEosDm_ptE5`, `effectiveEosF_ptE5`, `effectiveEos_interactionE_ptE5`
* `jacE_ptE5_trace_eq`, `jacE_ptE5_det_eq`, `jacE_ptE5_disc_eq`, `jacE_ptE5_trace_neg`,
  `jacE_ptE5_det_pos`, `eval_charpoly_jacE_ptE5_of_nonneg`, `eval_charpoly_jacE_ptE5_of_neg`,
  `jacE_ptE5_hurwitz_trichotomy`
* `isLocallyAsymptoticallyStable_vfE_ptE5`, `isLyapunovStableIn_vfE_ptE5`,
  `no_scaling_attractor_vfE_of_le`, `ptE5_collapse_of_eq`, `ptE5_fig5_fig6_witness`

## Source correspondence

- `Matter_Creation+interaction.tex`:
  Sec. 3.3.1 (lines 781–870), Sec. 4 (lines 1017–1027), and Appendix Table 3
  (`\label{tab:model3-positive-w}`, lines 1416–1453 and caption lines 1507–1509).

## Formalization notes

- Table 3 (L1442–1445) and Sec. 4 (L1024) list `δ ≥ 3 * (1 + w)` for `E₅`; at `δ = 3 * (1 + w)`,
  `ptE5 w α (3 * (1 + w)) = ptE4 α = (1, 3 / (3 + α))` (`Ω_dm = 1`, zero eigenvalue
  `(0, -3 * α / (2 * (3 + α)))`, not a coexistence equilibrium).
- Table 3 (L1447) writes `δ = 3 w, w ≠ 0` for `E₆(x_c, 0)`, omitting `w = 0, δ = 0` where
  `(x_c, 0)` is also a continuum of unstable equilibria with eigenvalues `(0, 3 / 2)` and
  `q = 1 / 2`.
-/

public section

open Filter Matrix Metric Set Topology

namespace Papers.arxiv_2604_21770

/-! ### 6. Accelerating Scaling Attractor `E₅`, Caption Eigenvalues, and `δ = 3 (1 + w)` Case -/

private lemma ptE5_aux {w α δ : ℝ} (hα : 0 < α) (hw : 0 ≤ w) (hδ : 3 * (1 + w) < δ) :
    0 < δ ∧ 0 < δ - 3 * w ∧ 0 < δ - 3 * w + α ∧ 0 < 1 + w ∧ 0 < δ - 3 * (1 + w) :=
  ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- For `α > 0`, `w ≥ 0`, and `δ > 3 (1 + w)`, `E₅` lies in the strict interior
`(0, 1) × (0, 1)`. -/
theorem ptE5_mem_interior {w α δ : ℝ} (hα : 0 < α) (hw : 0 ≤ w) (hδ : 3 * (1 + w) < δ) :
    ptE5 w α δ ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
  obtain ⟨hδ_pos, hδw, hD, _, _⟩ := ptE5_aux hα hw hδ
  rw [ptE5_apply, mem_prod, mem_Ioo, mem_Ioo]
  refine ⟨⟨div_pos (by linarith) hδ_pos, (div_lt_one hδ_pos).mpr hδ⟩,
    ⟨div_pos hδw hD, (div_lt_one hD).mpr (by linarith)⟩⟩

/-- For `α > 0`, `w ≥ 0`, and `δ > 3 (1 + w)`, `E₅` belongs to `physicalDomain`. -/
theorem ptE5_mem_physicalDomain {w α δ : ℝ} (hα : 0 < α) (hw : 0 ≤ w)
    (hδ : 3 * (1 + w) < δ) : ptE5 w α δ ∈ physicalDomain := by
  rw [physicalDomain_def]
  exact Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self (ptE5_mem_interior hα hw hδ)

/-- At `E₅` (`α > 0`, `w ≥ 0`, `δ > 3 (1 + w)`), the deceleration parameter is `q = -1`. -/
theorem decelerationParam_ptE5 {w α δ : ℝ} (hα : 0 < α) (hw : 0 ≤ w) (hδ : 3 * (1 + w) < δ) :
    decelerationParam w α (ptE5 w α δ).1 (ptE5 w α δ).2 = -1 := by
  obtain ⟨hδ_pos, _, hD, _, _⟩ := ptE5_aux hα hw hδ
  have hz := (ptE5_mem_interior hα hw hδ).2
  have hz0 : regZ w α ((ptE5 w α δ).1, (ptE5 w α δ).2) = 0 := by
    rw [Prod.eta, ← vfE_snd w α δ, vfE_ptE5_eq_zero hδ_pos.ne' hD.ne', Prod.snd_zero]
  exact (regZ_eq_zero_iff_decelerationParam_eq_neg_one hz.1.ne' hz.2.ne).mp hz0

/-- Effective dark-matter equation of state `w_dm^{eff} = -1` at `E₅` in `(x, z)` variables. -/
theorem effectiveEosDm_ptE5 {w α δ : ℝ} (hα : 0 < α) (hw : 0 ≤ w) (hδ : 3 * (1 + w) < δ) :
    (δ * (ptE5 w α δ).1 * (1 - (ptE5 w α δ).1)) / (3 * (ptE5 w α δ).1) -
      α * (ptE5 w α δ).2 / (3 * (1 - (ptE5 w α δ).2)) = -1 := by
  obtain ⟨hδ_pos, _, hD, h1w, _⟩ := ptE5_aux hα hw hδ
  simp only [ptE5_apply]
  field_simp [hδ_pos.ne', hD.ne', h1w.ne', hα.ne']
  ring

/-- Effective second-fluid equation of state `w_f^{eff} = -1` at `E₅` in `(x, z)` variables. -/
theorem effectiveEosF_ptE5 {w α δ : ℝ} (hw : 0 ≤ w) (hδ : 3 * (1 + w) < δ) :
    w - (δ * (ptE5 w α δ).1 * (1 - (ptE5 w α δ).1)) / (3 * (1 - (ptE5 w α δ).1)) = -1 := by
  have h1w : 0 < 1 + w := by linarith
  have hδ_pos : 0 < δ := by linarith
  have hsub : δ - 3 * (1 + w) ≠ 0 := by linarith
  simp only [ptE5_apply]
  field_simp [hδ_pos.ne', hsub]
  ring

/-- FLRW evaluation of `effectiveEosDm` and `effectiveEosF` at `E₅` via `FieldEquations`. -/
theorem effectiveEos_interactionE_ptE5 {w α δ κ H₀ H ρdm ρf : ℝ}
    (hα : 0 < α) (hw : 0 ≤ w) (hδ : 3 * (1 + w) < δ)
    (hH₀ : H₀ ≠ 0) (hH : H ≠ 0) (hκ : κ ≠ 0)
    (hxz : ptE5 w α δ = (κ ^ 2 * ρdm / (3 * H ^ 2), H₀ / (H₀ + H)))
    (hΩ : 1 - (ptE5 w α δ).1 = κ ^ 2 * ρf / (3 * H ^ 2)) :
    effectiveEosDm (interactionE δ H ρdm ρf) (α * H₀) H ρdm = -1 ∧
      effectiveEosF w (interactionE δ H ρdm ρf) H ρf = -1 := by
  have hint := ptE5_mem_interior hα hw hδ
  have hx1 : (ptE5 w α δ).1 = κ ^ 2 * ρdm / (3 * H ^ 2) := congrArg Prod.fst hxz
  have hz1 : (ptE5 w α δ).2 = H₀ / (H₀ + H) := congrArg Prod.snd hxz
  refine ⟨?_, ?_⟩
  · rw [effectiveEosDm_in_vars hH₀ hH hint.1.1.ne' hint.2.1.ne' hint.2.2.ne hx1 hz1,
      qNorm_interactionE hH hκ hx1 hΩ]
    exact effectiveEosDm_ptE5 hα hw hδ
  · rw [effectiveEosF_in_vars hH hint.1.2.ne hκ hΩ, qNorm_interactionE hH hκ hx1 hΩ]
    exact effectiveEosF_ptE5 hw hδ

private lemma psiE_O_ne_zero {w α δ : ℝ} (hδ : δ ≠ 0) (hD : δ - 3 * w + α ≠ 0) :
    psiE_O w α δ ≠ 0 := by
  rw [psiE_O_apply, show 3 * w - α - δ = -(δ - 3 * w + α) by ring]
  exact mul_ne_zero (mul_ne_zero (by norm_num) hδ) (neg_ne_zero.mpr hD)

private lemma jacE_ptE5_entries {w α δ : ℝ} (hδ : δ ≠ 0) (hD : δ - 3 * w + α ≠ 0) :
    let D := δ - 3 * w + α
    jacE w α δ (ptE5 w α δ) 0 0 = 0 ∧
      jacE w α δ (ptE5 w α δ) 0 1 = 3 * (1 + w) * (δ - 3 * (1 + w)) * D / δ ^ 2 ∧
      jacE w α δ (ptE5 w α δ) 1 0 = -(α ^ 2 * δ * (δ - 3 * w) / (2 * D ^ 3)) ∧
      jacE w α δ (ptE5 w α δ) 1 1 = -(3 * α * (1 + w) * (δ - 3 * w) / (2 * δ * D)) := by
  intro D
  simp only [jacE_apply, mat2_00, mat2_01, mat2_10, mat2_11, ptE5_apply]
  dsimp only [D]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp [hδ, hD] <;> ring

/-- Exact Table 3 caption trace identity for `E₅`:
`2 * psiE_M w α δ / psiE_O w α δ = (jacE w α δ (ptE5 w α δ)).trace`. -/
theorem jacE_ptE5_trace_eq {w α δ : ℝ} (hδ : δ ≠ 0) (hD : δ - 3 * w + α ≠ 0) :
    2 * psiE_M w α δ / psiE_O w α δ = (jacE w α δ (ptE5 w α δ)).trace := by
  obtain ⟨h00, _, _, h11⟩ := jacE_ptE5_entries hδ hD
  rw [Matrix.trace_fin_two, h00, h11, psiE_M_apply, psiE_O_apply,
    show 3 * w - α - δ = -(δ - 3 * w + α) by ring]
  field_simp [hδ, hD]; ring

/-- Exact Table 3 caption determinant identity for `E₅`:
`(psiE_M w α δ ^ 2 - psiE_N w α δ) / psiE_O w α δ ^ 2 = (jacE w α δ (ptE5 w α δ)).det`. -/
theorem jacE_ptE5_det_eq {w α δ : ℝ} (hδ : δ ≠ 0) (hD : δ - 3 * w + α ≠ 0) :
    (psiE_M w α δ ^ 2 - psiE_N w α δ) / psiE_O w α δ ^ 2 =
      (jacE w α δ (ptE5 w α δ)).det := by
  obtain ⟨h00, h01, h10, h11⟩ := jacE_ptE5_entries hδ hD
  rw [Matrix.det_fin_two, h00, h01, h10, h11, psiE_M_apply, psiE_N_apply, psiE_O_apply,
    show 3 * w - α - δ = -(δ - 3 * w + α) by ring]
  field_simp [hδ, hD]; ring

/-- Exact characteristic discriminant identity relating `trace² - 4 * det` to `psiE_N`. -/
theorem jacE_ptE5_disc_eq {w α δ : ℝ} (hδ : δ ≠ 0) (hD : δ - 3 * w + α ≠ 0) :
    (jacE w α δ (ptE5 w α δ)).trace ^ 2 - 4 * (jacE w α δ (ptE5 w α δ)).det =
      4 * psiE_N w α δ / psiE_O w α δ ^ 2 := by
  have hO := psiE_O_ne_zero hδ hD
  rw [← jacE_ptE5_trace_eq hδ hD, ← jacE_ptE5_det_eq hδ hD]
  field_simp [hO]; ring

/-- For `α > 0`, `w ≥ 0`, and `δ > 3 (1 + w)`, the Jacobian trace at `E₅` is negative. -/
theorem jacE_ptE5_trace_neg {w α δ : ℝ} (hα : 0 < α) (hw : 0 ≤ w) (hδ : 3 * (1 + w) < δ) :
    (jacE w α δ (ptE5 w α δ)).trace < 0 := by
  obtain ⟨hδ_pos, _, hD, h1w, _⟩ := ptE5_aux hα hw hδ
  rw [← jacE_ptE5_trace_eq hδ_pos.ne' hD.ne', psiE_M_apply, psiE_O_apply]
  have hnum : 0 < 2 * (-3 * α * (1 + w) * (3 * w - δ)) := by
    have : 3 * w - δ < 0 := by linarith
    nlinarith [mul_pos hα h1w]
  have hden : 4 * δ * (3 * w - α - δ) < 0 := by
    have : 3 * w - α - δ < 0 := by linarith
    nlinarith
  exact div_neg_of_pos_of_neg hnum hden

/-- For `α > 0`, `w ≥ 0`, and `δ > 3 (1 + w)`, the Jacobian determinant at `E₅` is positive. -/
theorem jacE_ptE5_det_pos {w α δ : ℝ} (hα : 0 < α) (hw : 0 ≤ w) (hδ : 3 * (1 + w) < δ) :
    0 < (jacE w α δ (ptE5 w α δ)).det := by
  obtain ⟨hδ_pos, hδw, hD, h1w, hsub⟩ := ptE5_aux hα hw hδ
  have hid : psiE_M w α δ ^ 2 - psiE_N w α δ =
      24 * α ^ 2 * (1 + w) * (δ - 3 * w) * δ * (δ - 3 * (1 + w)) := by
    simp only [psiE_M_apply, psiE_N_apply]; ring
  rw [← jacE_ptE5_det_eq hδ_pos.ne' hD.ne', hid]
  have hnum : 0 < 24 * α ^ 2 * (1 + w) * (δ - 3 * w) * δ * (δ - 3 * (1 + w)) := by positivity
  exact div_pos hnum (sq_pos_of_ne_zero (psiE_O_ne_zero hδ_pos.ne' hD.ne'))

/-- Exact Table 3 caption eigenvalues of `jacE` at `E₅` when `0 ≤ psiE_N w α δ`:
`Ψ_{1,2} = (M ± √N) / O`. -/
theorem eval_charpoly_jacE_ptE5_of_nonneg {w α δ : ℝ} (hδ : δ ≠ 0) (hD : δ - 3 * w + α ≠ 0)
    (hN : 0 ≤ psiE_N w α δ) (μ : ℂ) :
    ((jacE w α δ (ptE5 w α δ)).map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = (((psiE_M w α δ + Real.sqrt (psiE_N w α δ)) / psiE_O w α δ : ℝ) : ℂ) ∨
        μ = (((psiE_M w α δ - Real.sqrt (psiE_N w α δ)) / psiE_O w α δ : ℝ) : ℂ) := by
  have hO := psiE_O_ne_zero hδ hD
  have hsq : Real.sqrt (psiE_N w α δ) ^ 2 = psiE_N w α δ := Real.sq_sqrt hN
  refine eval_charpoly_finTwo_eq_iff_of_sum_prod ?_ ?_ μ
  · exact_mod_cast (by rw [← jacE_ptE5_trace_eq hδ hD]; field_simp [hO]; ring :
      (psiE_M w α δ + Real.sqrt (psiE_N w α δ)) / psiE_O w α δ +
          (psiE_M w α δ - Real.sqrt (psiE_N w α δ)) / psiE_O w α δ =
        (jacE w α δ (ptE5 w α δ)).trace)
  · exact_mod_cast (by
      rw [← jacE_ptE5_det_eq hδ hD]
      calc ((psiE_M w α δ + Real.sqrt (psiE_N w α δ)) / psiE_O w α δ) *
              ((psiE_M w α δ - Real.sqrt (psiE_N w α δ)) / psiE_O w α δ)
          = (psiE_M w α δ ^ 2 - Real.sqrt (psiE_N w α δ) ^ 2) / psiE_O w α δ ^ 2 := by
              field_simp [hO]; ring
        _ = (psiE_M w α δ ^ 2 - psiE_N w α δ) / psiE_O w α δ ^ 2 := by rw [hsq] :
      ((psiE_M w α δ + Real.sqrt (psiE_N w α δ)) / psiE_O w α δ) *
          ((psiE_M w α δ - Real.sqrt (psiE_N w α δ)) / psiE_O w α δ) =
        (jacE w α δ (ptE5 w α δ)).det)

/-- Exact Table 3 caption complex-conjugate eigenvalues of `jacE` at `E₅` when
`psiE_N w α δ < 0`: `Ψ_{1,2} = M / O ± i √(-N) / O`. -/
theorem eval_charpoly_jacE_ptE5_of_neg {w α δ : ℝ} (hδ : δ ≠ 0) (hD : δ - 3 * w + α ≠ 0)
    (hN : psiE_N w α δ < 0) (μ : ℂ) :
    ((jacE w α δ (ptE5 w α δ)).map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = ⟨psiE_M w α δ / psiE_O w α δ, Real.sqrt (-psiE_N w α δ) / psiE_O w α δ⟩ ∨
        μ = ⟨psiE_M w α δ / psiE_O w α δ, -(Real.sqrt (-psiE_N w α δ) / psiE_O w α δ)⟩ := by
  have hO := psiE_O_ne_zero hδ hD
  have hsq : Real.sqrt (-psiE_N w α δ) ^ 2 = -psiE_N w α δ := Real.sq_sqrt (neg_pos.mpr hN).le
  refine eval_charpoly_finTwo_eq_iff_of_sum_prod ?_ ?_ μ
  · apply Complex.ext
    · simp only [Complex.add_re, Complex.ofReal_re, ← jacE_ptE5_trace_eq hδ hD]; ring
    · simp
  · apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, ← jacE_ptE5_det_eq hδ hD]
      have hω2 : (Real.sqrt (-psiE_N w α δ) / psiE_O w α δ) ^ 2 =
          -psiE_N w α δ / psiE_O w α δ ^ 2 := by rw [div_pow, hsq]
      have hid : (psiE_M w α δ ^ 2 - psiE_N w α δ) / psiE_O w α δ ^ 2 =
          (psiE_M w α δ / psiE_O w α δ) ^ 2 +
            (Real.sqrt (-psiE_N w α δ) / psiE_O w α δ) ^ 2 := by
        rw [hω2]; field_simp [hO]; ring
      nlinarith [sq_nonneg (psiE_M w α δ / psiE_O w α δ),
        sq_nonneg (Real.sqrt (-psiE_N w α δ) / psiE_O w α δ)]
    · simp only [Complex.mul_im, Complex.ofReal_im]; ring

/-- Hurwitz classification of `E₅` into stable focus (`psiE_N < 0`), stable node (`0 < psiE_N`),
and degenerate stable node (`psiE_N = 0`) for `α > 0`, `w ≥ 0`, `δ > 3 (1 + w)`. -/
theorem jacE_ptE5_hurwitz_trichotomy {w α δ : ℝ} (hα : 0 < α) (hw : 0 ≤ w)
    (hδ : 3 * (1 + w) < δ) :
    let M := jacE w α δ (ptE5 w α δ)
    (M.trace ^ 2 < 4 * M.det ∧
      ∃ ω > 0, ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔
        μ = ⟨M.trace / 2, ω⟩ ∨ μ = ⟨M.trace / 2, -ω⟩) ∨
    (4 * M.det < M.trace ^ 2 ∧
      ∃ r₁ r₂ : ℝ, r₂ < r₁ ∧ r₁ < 0 ∧
        ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = (r₁ : ℂ) ∨ μ = (r₂ : ℂ)) ∨
    (M.trace ^ 2 = 4 * M.det ∧
      ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = ((M.trace / 2 : ℝ) : ℂ)) :=
  ODE.charpoly_finTwo_hurwitz_trichotomy (jacE_ptE5_trace_neg hα hw hδ)
    (jacE_ptE5_det_pos hα hw hδ)

/-- **Main attractor theorem for Model E**: for `α > 0`, `w ≥ 0`, and `δ > 3 (1 + w)`, `E₅` is
locally asymptotically stable (accelerating scaling attractor in `(0, 1) × (0, 1)`). -/
theorem isLocallyAsymptoticallyStable_vfE_ptE5 {w α δ : ℝ} (hα : 0 < α) (hw : 0 ≤ w)
    (hδ : 3 * (1 + w) < δ) :
    ODE.IsLocallyAsymptoticallyStable (vfE w α δ) (ptE5 w α δ) := by
  obtain ⟨hδ_pos, _, hD, _, _⟩ := ptE5_aux hα hw hδ
  exact ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz
    (vfE_ptE5_eq_zero hδ_pos.ne' hD.ne') (hasFDerivAt_vfE w α δ (ptE5 w α δ))
    (jacE_ptE5_trace_neg hα hw hδ) (jacE_ptE5_det_pos hα hw hδ)

/-- For `α > 0`, `w ≥ 0`, and `δ > 3 (1 + w)`, `E₅` is Lyapunov stable in `physicalDomain`. -/
theorem isLyapunovStableIn_vfE_ptE5 {w α δ : ℝ} (hα : 0 < α) (hw : 0 ≤ w)
    (hδ : 3 * (1 + w) < δ) :
    ODE.IsLyapunovStableIn (vfE w α δ) physicalDomain (ptE5 w α δ) :=
  isLyapunovStableIn_of_isLocallyAsymptoticallyStable_of_mem
    (isLocallyAsymptoticallyStable_vfE_ptE5 hα hw hδ) (ptE5_mem_physicalDomain hα hw hδ)

/-- For `α > 0`, `w ≥ 0`, and `δ ≤ 3 * (1 + w)` (in particular `δ ≤ 0`), no point in the strict
interior `Ioo 0 1 ×ˢ Ioo 0 1` is locally asymptotically stable (or Lyapunov stable) for
`vfE w α δ`. -/
theorem no_scaling_attractor_vfE_of_le {w α δ : ℝ} (hα : 0 < α) (hw : 0 ≤ w)
    (hδ : δ ≤ 3 * (1 + w)) {p : ℝ × ℝ} (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    ¬ ODE.IsLocallyAsymptoticallyStable (vfE w α δ) p :=
  fun hstab ↦ no_scaling_equilibrium_vfE_of_le hα hw hδ p hp hstab.apply_eq_zero

/-- **Table 3 (L1442–1445) and Sec. 4 (L1024) erratum (`E₅` at `δ = 3 (1 + w)`)**: when
`δ = 3 * (1 + w)` (`α > 0`, `w ≥ 0`), `ptE5 w α (3 * (1 + w))` collapses onto the boundary point
`ptE4 α = (1, 3 / (3 + α))` (`Ω_dm = 1`), does not lie in the coexistence interior
`(0, 1) × (0, 1)`, has zero Jacobian determinant with eigenvalues `0` and `-3 α / (2 (3 + α))`,
and is Lyapunov stable in `physicalDomain` rather than a coexistence attractor. -/
theorem ptE5_collapse_of_eq {w α : ℝ} (hα : 0 < α) (hw : 0 ≤ w) :
    ptE5 w α (3 * (1 + w)) = ptE4 α ∧
      (ptE5 w α (3 * (1 + w))).1 = 1 ∧
      ptE5 w α (3 * (1 + w)) ∉ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ∧
      (jacE w α (3 * (1 + w)) (ptE5 w α (3 * (1 + w)))).det = 0 ∧
      (∀ μ : ℂ,
        ((jacE w α (3 * (1 + w)) (ptE5 w α (3 * (1 + w)))).map Complex.ofReal).charpoly.eval μ =
          0 ↔ μ = 0 ∨ μ = ((-3 * α / (2 * (3 + α)) : ℝ) : ℂ)) ∧
      ODE.IsLyapunovStableIn (vfE w α (3 * (1 + w))) physicalDomain
        (ptE5 w α (3 * (1 + w))) := by
  have h1w : 1 + w ≠ 0 := by linarith
  have h3α : 3 + α ≠ 0 := by linarith
  have heq : ptE5 w α (3 * (1 + w)) = ptE4 α := by
    ext
    · simp only [ptE5_apply, ptE4_apply]; exact div_self (mul_ne_zero (by norm_num) h1w)
    · simp only [ptE5_apply, ptE4_apply, show 3 * (1 + w) - 3 * w = 3 by ring]
  refine ⟨heq, by rw [heq, ptE4_apply],
    fun h ↦ by rw [heq, ptE4_apply] at h; exact lt_irrefl _ h.1.2, ?_, ?_, ?_⟩
  · rw [heq]; exact jacE_ptE4_det_eq_zero_of_eq w h3α
  · intro μ
    rw [heq, eval_charpoly_jacE_ptE4 w h3α (3 * (1 + w)) μ,
      show α * (3 * (1 + w) - 3 * w - 3) / (3 + α) = 0 by ring, Complex.ofReal_zero]
  · rw [heq]; exact isLyapunovStableIn_vfE_ptE4_of_eq hα hw

/-- Non-vacuity witness covering all three Hurwitz regimes of `E₅` and Figs. 5–6:
* **Fig. 5 (`phase-plot5.pdf`, L842–843)**: `(w, α, δ) = (1 / 10, 5 / 2, 5)`, stable focus
  at `(33 / 50, 47 / 72)`.
* **Fig. 6 (`Evolution-Plot3.pdf`, L867)**: `(w, α, δ) = (1 / 10, 2, 7 / 2)`, stable node at
  `(33 / 35, 8 / 13)` together with consistent FLRW densities realizing `w_dm^{eff} = -1`,
  `w_f^{eff} = -1`, and positive interaction `Q > 0`.
* **Degenerate stable node**: `(w, α, δ) = (0, 1, 27 / 8)` with `trace² = 4 * det`. -/
theorem ptE5_fig5_fig6_witness :
    (ptE5 (1 / 10) (5 / 2) 5 = (33 / 50, 47 / 72) ∧
      (jacE (1 / 10) (5 / 2) 5 (ptE5 (1 / 10) (5 / 2) 5)).trace ^ 2 <
        4 * (jacE (1 / 10) (5 / 2) 5 (ptE5 (1 / 10) (5 / 2) 5)).det ∧
      ODE.IsLocallyAsymptoticallyStable (vfE (1 / 10) (5 / 2) 5) (ptE5 (1 / 10) (5 / 2) 5)) ∧
    (ptE5 (1 / 10) 2 (7 / 2) = (33 / 35, 8 / 13) ∧
      4 * (jacE (1 / 10) 2 (7 / 2) (ptE5 (1 / 10) 2 (7 / 2))).det <
        (jacE (1 / 10) 2 (7 / 2) (ptE5 (1 / 10) 2 (7 / 2))).trace ^ 2 ∧
      ODE.IsLocallyAsymptoticallyStable (vfE (1 / 10) 2 (7 / 2)) (ptE5 (1 / 10) 2 (7 / 2)) ∧
      effectiveEosDm (interactionE (7 / 2) (5 / 8) (495 / 448) (15 / 224))
        (2 * 1) (5 / 8) (495 / 448) = -1 ∧
      effectiveEosF (1 / 10) (interactionE (7 / 2) (5 / 8) (495 / 448) (15 / 224))
        (5 / 8) (15 / 224) = -1 ∧
      0 < interactionE (7 / 2) (5 / 8) (495 / 448) (15 / 224)) ∧
    ((jacE 0 1 (27 / 8) (ptE5 0 1 (27 / 8))).trace ^ 2 =
        4 * (jacE 0 1 (27 / 8) (ptE5 0 1 (27 / 8))).det ∧
      ODE.IsLocallyAsymptoticallyStable (vfE 0 1 (27 / 8)) (ptE5 0 1 (27 / 8))) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · ext <;> simp [ptE5_apply] <;> norm_num
  · have hd := jacE_ptE5_disc_eq (w := 1 / 10) (α := 5 / 2) (δ := 5) (by norm_num) (by norm_num)
    have hN : psiE_N (1 / 10) (5 / 2) 5 < 0 := by norm_num [psiE_N_apply]
    have hO : 0 < psiE_O (1 / 10) (5 / 2) 5 ^ 2 := by norm_num [psiE_O_apply]
    linarith [div_neg_of_neg_of_pos (by linarith : 4 * psiE_N (1 / 10) (5 / 2) 5 < 0) hO]
  · exact isLocallyAsymptoticallyStable_vfE_ptE5 (by norm_num) (by norm_num) (by norm_num)
  · ext <;> simp [ptE5_apply] <;> norm_num
  · have hd := jacE_ptE5_disc_eq (w := 1 / 10) (α := 2) (δ := 7 / 2) (by norm_num) (by norm_num)
    have hN : 0 < psiE_N (1 / 10) 2 (7 / 2) := by norm_num [psiE_N_apply]
    have hO : 0 < psiE_O (1 / 10) 2 (7 / 2) ^ 2 := by norm_num [psiE_O_apply]
    linarith [div_pos (by linarith : 0 < 4 * psiE_N (1 / 10) 2 (7 / 2)) hO]
  · exact isLocallyAsymptoticallyStable_vfE_ptE5 (by norm_num) (by norm_num) (by norm_num)
  · norm_num [effectiveEosDm_apply, interactionE_apply]
  · norm_num [effectiveEosF_apply, interactionE_apply]
  · norm_num [interactionE_apply]
  · have hd := jacE_ptE5_disc_eq (w := 0) (α := 1) (δ := 27 / 8) (by norm_num) (by norm_num)
    have hN : psiE_N 0 1 (27 / 8) = 0 := by norm_num [psiE_N_apply]
    rw [hN, mul_zero, zero_div] at hd; linarith
  · exact isLocallyAsymptoticallyStable_vfE_ptE5 (by norm_num) le_rfl (by norm_num)

end Papers.arxiv_2604_21770
