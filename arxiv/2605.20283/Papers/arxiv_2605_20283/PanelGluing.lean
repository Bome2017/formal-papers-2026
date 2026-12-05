module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. Kounchev, H. Render, G. Simeonov, Ts.
   Tsachev, "Fast algorithms for interpolation with clamped $L$-splines of order four",
   arXiv:2605.20283, https://arxiv.org/abs/2605.20283. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20283.HyperbolicBasis

import PaperLib.Order.Interval.Subdivision
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Cubic-Spline $\xi \to 0^+$ Limits, Local Panel Representation, and $C^2$ Gluing

Local-to-global spline theory for $L_\xi^2$-splines from Sections 2--3 of
Kounchev--Render--Simeonov--Tsachev (arXiv:2605.20283):

1. **Cubic-spline limits as $\xi \to 0^+$**: convergence of $\psi_\xi(s) \to s$,
   $\Phi_\xi(s) \to s^3 / 6$, $\rho(\xi, s) \to s / 3$, and $\sigma(\xi, s) \to s / 6$.
2. **Local panel representation (Proposition 1)**: every $L_\xi^2$-spline coincides on each
   closed panel $[t_j, t_{j+1}]$ with its four-parameter hyperbolic panel spline `panelSpline`
   and matches its endpoint first derivatives.
3. **Global $C^2$ piecewise gluing**: `piecewisePanelSpline`, $C^1(\mathbb{R})$ and
   $C^2(\mathbb{R})$ regularity under interior slope matching, `IsLSpline` membership, endpoint
   slopes, nodal $L_\xi$-values, and `IsLSpline.eqOn_piecewisePanelSpline`.

## Main declarations

* `tendsto_psiXi_nhdsGT_zero`, `tendsto_phiXi_nhdsGT_zero`, `tendsto_rhoFun_nhdsGT_zero`,
  `tendsto_sigmaFun_nhdsGT_zero`
* `IsLSpline.eq_panelSpline_on_Icc`, `IsLSpline.derivWithin_eq_deriv_panelSpline_on_Icc`,
  `IsLSpline.derivWithin_left_eq_deriv_panelSpline`,
  `IsLSpline.derivWithin_right_eq_deriv_panelSpline`, `IsLSpline.deriv_panel_match`
* `piecewisePanelSpline`, `piecewisePanelSpline_def`,
  `piecewisePanelSpline_eq_panelSpline_on_Icc`, `piecewisePanelSpline_apply_knot`,
  `contDiff_one_piecewisePanelSpline`, `contDiff_two_piecewisePanelSpline`,
  `isLSpline_piecewisePanelSpline`, `deriv_piecewisePanelSpline_left`,
  `deriv_piecewisePanelSpline_right`, `derivWithin_piecewisePanelSpline_left`,
  `derivWithin_piecewisePanelSpline_right`, `diffOpLWithin_piecewisePanelSpline_knot`,
  `IsLSpline.eqOn_piecewisePanelSpline`

## Source correspondence

* `CLAMPLED__SPLINES__v_17__OK___ARXIV__CORRECT.tex`, Section 2
  (`Proppsij`, `eqpsij`) and Section 3 (`psi_j`): panel representation and global $C^2$ gluing.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped ContDiff

namespace Papers.arxiv_2605_20283

/-! ### 1. Cubic-Spline Limits as $\xi \to 0^+$ -/

section CubicLimits

private lemma tendsto_sinh_div_nhdsNE : Tendsto (fun u : ℝ ↦ Real.sinh u / u) (𝓝[≠] 0) (𝓝 1) := by
  simpa [Real.sinh_zero, sub_zero, div_eq_inv_mul] using (Real.hasDerivAt_sinh 0).tendsto_slope_zero

private lemma tendsto_phi_core_nhdsNE :
    Tendsto (fun u : ℝ ↦ (u * Real.cosh u - Real.sinh u) / u ^ 3) (𝓝[≠] 0) (𝓝 (1 / 3)) := by
  refine HasDerivAt.lhopital_zero_nhdsNE (f' := fun u ↦ u * Real.sinh u)
    (g' := fun u ↦ 3 * u ^ 2) ?_ ?_ ?_
    (((continuous_id.mul Real.continuous_cosh).sub
      Real.continuous_sinh).continuousWithinAt.tendsto.trans (by simp))
    ((continuous_pow 3).continuousWithinAt.tendsto.trans (by simp)) ?_
  · filter_upwards with u
    have hp := ((hasDerivAt_id u).mul (Real.hasDerivAt_cosh u)).sub (Real.hasDerivAt_sinh u)
    rw [show (1 * Real.cosh u + id u * Real.sinh u - Real.cosh u : ℝ) = u * Real.sinh u by simp]
      at hp
    exact hp
  · filter_upwards with u; simpa using hasDerivAt_pow 3 u
  · filter_upwards [self_mem_nhdsWithin] with u (hu : u ≠ 0); positivity
  · refine (tendsto_sinh_div_nhdsNE.div_const 3).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : u ≠ 0); field_simp [hu]

private lemma tendsto_rho_core_nhdsNE :
    Tendsto (fun u : ℝ ↦ (Real.sinh (2 * u) - 2 * u) / u ^ 3) (𝓝[≠] 0) (𝓝 (4 / 3)) := by
  refine HasDerivAt.lhopital_zero_nhdsNE (f' := fun u ↦ 2 * Real.cosh (2 * u) - 2)
    (g' := fun u ↦ 3 * u ^ 2) ?_ ?_ ?_
    ((by fun_prop : Continuous fun u : ℝ ↦ Real.sinh (2 * u) - 2 * u
      ).continuousWithinAt.tendsto.trans (by simp))
    ((continuous_pow 3).continuousWithinAt.tendsto.trans (by simp)) ?_
  · filter_upwards with u
    have hlin : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 u := by simpa using (hasDerivAt_id u).const_mul 2
    convert hlin.sinh.sub hlin using 1; ring
  · filter_upwards with u; simpa using hasDerivAt_pow 3 u
  · filter_upwards [self_mem_nhdsWithin] with u (hu : u ≠ 0); positivity
  · have hdiv : Tendsto (fun u : ℝ ↦ (4 / 3 : ℝ) * (Real.sinh u / u) ^ 2)
        (𝓝[≠] 0) (𝓝 (4 / 3)) := by
      simpa using ((tendsto_sinh_div_nhdsNE.pow 2).const_mul (4 / 3 : ℝ))
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : u ≠ 0)
    have hc2 := Real.cosh_two_mul u; have hc1 := Real.cosh_sq u
    have hmul2 : u * 2 = 2 * u := mul_comm _ _
    field_simp [hu]; rw [hmul2]; linarith

private lemma tendsto_comp_mul_nhdsGT_zero {s : ℝ} (hs : s ≠ 0) {F G : ℝ → ℝ} {L : ℝ}
    (hF : Tendsto F (𝓝[≠] 0) (𝓝 L)) (hEq : ∀ xi : ℝ, 0 < xi → G xi = F (xi * s)) :
    Tendsto G (𝓝[>] 0) (𝓝 L) := by
  have hmul : Tendsto (fun xi : ℝ ↦ xi * s) (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨((continuous_id.mul continuous_const).tendsto 0).mono_left
      nhdsWithin_le_nhds |>.trans (by simp), by
        filter_upwards [self_mem_nhdsWithin] with xi (hxi : 0 < xi); exact mul_ne_zero hxi.ne' hs⟩
  refine (hF.comp hmul).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with xi (hxi : 0 < xi); exact (hEq xi hxi).symm

/-- Limit `ψ_ξ(s) → s` as `ξ → 0⁺`. -/
theorem tendsto_psiXi_nhdsGT_zero (s : ℝ) : Tendsto (fun xi ↦ psiXi xi s) (𝓝[>] 0) (𝓝 s) := by
  by_cases hs : s = 0
  · subst hs; simp
  · exact tendsto_comp_mul_nhdsGT_zero hs (by simpa using tendsto_sinh_div_nhdsNE.mul_const s)
      (fun xi hxi ↦ by rw [psiXi_def]; field_simp [hxi.ne', hs])

/-- Limit `Φ_ξ(s) → s³ / 6` as `ξ → 0⁺`. -/
theorem tendsto_phiXi_nhdsGT_zero (s : ℝ) :
    Tendsto (fun xi ↦ phiXi xi s) (𝓝[>] 0) (𝓝 (s ^ 3 / 6)) := by
  by_cases hs : s = 0
  · subst hs; simp
  · have hF : Tendsto (fun u : ℝ ↦ (u * Real.cosh u - Real.sinh u) / u ^ 3 * (s ^ 3 / 2))
        (𝓝[≠] 0) (𝓝 (s ^ 3 / 6)) := by
      convert tendsto_phi_core_nhdsNE.mul_const (s ^ 3 / 2) using 2; ring
    refine tendsto_comp_mul_nhdsGT_zero hs hF fun xi hxi ↦ ?_
    rw [phiXi_def]; field_simp [hxi.ne', hs]

/-- Limit `ρ(ξ, s) → s / 3` as `ξ → 0⁺`. -/
theorem tendsto_rhoFun_nhdsGT_zero (s : ℝ) :
    Tendsto (fun xi ↦ rhoFun xi s) (𝓝[>] 0) (𝓝 (s / 3)) := by
  by_cases hs : s = 0
  · subst hs; simp [rhoFun_def]
  · have hF : Tendsto (fun u : ℝ ↦
        (s / 4 * ((Real.sinh (2 * u) - 2 * u) / u ^ 3)) / (Real.sinh u / u) ^ 2)
        (𝓝[≠] 0) (𝓝 (s / 3)) := by
      convert (tendsto_rho_core_nhdsNE.const_mul (s / 4)).div
        (tendsto_sinh_div_nhdsNE.pow 2) (by norm_num) using 2; ring
    refine tendsto_comp_mul_nhdsGT_zero hs hF fun xi hxi ↦ ?_
    rw [rhoFun_def]
    have hsinh := Real.sinh_ne_zero.mpr (mul_ne_zero hxi.ne' hs)
    field_simp [hxi.ne', hs, hsinh]

/-- Limit `σ(ξ, s) → s / 6` as `ξ → 0⁺`. -/
theorem tendsto_sigmaFun_nhdsGT_zero (s : ℝ) :
    Tendsto (fun xi ↦ sigmaFun xi s) (𝓝[>] 0) (𝓝 (s / 6)) := by
  by_cases hs : s = 0
  · subst hs; simp [sigmaFun_def]
  · have hF : Tendsto (fun u : ℝ ↦
        (s / 2 * ((u * Real.cosh u - Real.sinh u) / u ^ 3)) / (Real.sinh u / u) ^ 2)
        (𝓝[≠] 0) (𝓝 (s / 6)) := by
      convert (tendsto_phi_core_nhdsNE.const_mul (s / 2)).div
        (tendsto_sinh_div_nhdsNE.pow 2) (by norm_num) using 2; ring
    refine tendsto_comp_mul_nhdsGT_zero hs hF fun xi hxi ↦ ?_
    rw [sigmaFun_def]
    have hsinh := Real.sinh_ne_zero.mpr (mul_ne_zero hxi.ne' hs)
    field_simp [hxi.ne', hs, hsinh]

end CubicLimits

/-! ### 2. Local Panel Representation of $L_\xi^2$-Splines -/

section PanelRepresentation

/-- Local panel representation of an `L_ξ²`-spline `g` on every closed panel
`[t j.castSucc, t j.succ]` for `0 < ξ`. -/
theorem IsLSpline.eq_panelSpline_on_Icc {m : ℕ} {xi : ℝ} (hxi : 0 < xi)
    {t : Fin (m + 2) → ℝ} {g : ℝ → ℝ} (hg : IsLSpline xi t g) (j : Fin (m + 1)) :
    ∀ s ∈ Set.Icc (t j.castSucc) (t j.succ),
      g s = panelSpline xi (t j.castSucc) (t j.succ)
        (diffOpLWithin xi (Set.Icc (t 0) (t (Fin.last (m + 1)))) g (t j.castSucc))
        (diffOpLWithin xi (Set.Icc (t 0) (t (Fin.last (m + 1)))) g (t j.succ))
        (g (t j.castSucc)) (g (t j.succ)) s := by
  have ht := hg.strictMono
  have hg2 := hg.contDiffOn_Icc
  have hg4 := hg.contDiffOn_Ioo
  have hL2 := hg.diffOpL2_eq_zero
  set I := Set.Icc (t 0) (t (Fin.last (m + 1)))
  set a := t j.castSucc; set b := t j.succ; set J := Set.Icc a b
  have hab : a < b := ht j.castSucc_lt_succ
  have hJI : J ⊆ I := Set.Icc_subset_Icc (ht.monotone (Fin.zero_le _)) (ht.monotone (Fin.le_last _))
  set ψ : ℝ → ℝ := panelSpline xi a b
    (diffOpLWithin xi I g a) (diffOpLWithin xi I g b) (g a) (g b)
  let w : ℝ → ℝ := g - ψ; let v : ℝ → ℝ := fun s ↦ diffOpLWithin xi J w s
  have hψ_inf := contDiff_panelSpline xi a b
    (diffOpLWithin xi I g a) (diffOpLWithin xi I g b) (g a) (g b)
  have hw2 : ContDiffOn ℝ 2 w J := (hg2.mono hJI).sub (hψ_inf.of_le (by decide)).contDiffOn
  have hv_cont : ContinuousOn v J := by
    change ContinuousOn (fun s ↦ diffOpLWithin xi J w s) J
    simp_rw [diffOpLWithin_def]
    exact (hw2.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab)).sub
      (continuousOn_const.mul hw2.continuousOn)
  have hv_end : ∀ s ∈ J, v s = diffOpLWithin xi I g s - diffOpL xi ψ s := fun s hs ↦ by
    rw [show v s = diffOpLWithin xi J (g - ψ) s from rfl, diffOpLWithin_sub hs
      (uniqueDiffOn_Icc hab) (hg2.mono hJI s hs) ((hψ_inf.contDiffAt.of_le
      (by decide)).contDiffWithinAt), diffOpLWithin_panel_subset ht hg2 j hs xi,
      diffOpLWithin_Icc_eq_diffOpL_of_contDiff hab (hψ_inf.of_le (by decide)) hs]
  have hv_nhds : ∀ s ∈ Set.Ioo a b, v =ᶠ[𝓝 s] diffOpL xi w := fun s hs ↦ by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
    exact diffOpLWithin_eq_diffOpL_of_mem_nhds (Icc_mem_nhds hu.1 hu.2)
  have hw4 : ∀ s ∈ Set.Ioo a b, ContDiffAt ℝ 4 w s := fun s hs ↦
    ((hg4 j).contDiffAt (Ioo_mem_nhds hs.1 hs.2)).sub (hψ_inf.contDiffAt.of_le (by decide))
  have hv_cd2 : ∀ s ∈ Set.Ioo a b, ContDiffAt ℝ 2 v s := fun s hs ↦
    (contDiffAt_diffOpL (hw4 s hs)).congr_of_eventuallyEq (hv_nhds s hs)
  have hv_zero := eq_zero_of_diffOpL_eq_zero hxi.le hab hv_cont
    (fun s hs ↦ (hv_cd2 s hs).differentiableAt (by decide))
    (fun s hs ↦ ((hv_cd2 s hs).derivWithin (m := 1) (by decide)).differentiableAt (by decide))
    (by rw [hv_end a ⟨le_rfl, hab.le⟩, diffOpL_panelSpline_left hxi.ne' hab.ne, sub_self])
    (by rw [hv_end b ⟨hab.le, le_rfl⟩, diffOpL_panelSpline_right hxi.ne' hab.ne, sub_self])
    fun s hs ↦ by
      rw [diffOpL_congr_of_nhds (hv_nhds s hs), ← diffOpL2_def,
        diffOpL2_sub ((hg4 j).contDiffAt (Ioo_mem_nhds hs.1 hs.2))
          (hψ_inf.contDiffAt.of_le (by decide)), hL2 j hs, diffOpL2_panelSpline, sub_zero]
  have hw_zero := eq_zero_of_diffOpL_eq_zero hxi.le hab hw2.continuousOn
    (fun s hs ↦ (hw4 s hs).differentiableAt (by decide))
    (fun s hs ↦ ((hw4 s hs).derivWithin (m := 3) (by decide)).differentiableAt (by decide))
    (by simp [w, ψ, panelSpline_left hxi.ne' hab.ne])
    (by simp [w, ψ, panelSpline_right hxi.ne' hab.ne])
    fun s hs ↦ by have h1 := hv_zero s ⟨hs.1.le, hs.2.le⟩; rwa [(hv_nhds s hs).eq_of_nhds] at h1
  intro s hs; exact sub_eq_zero.mp (hw_zero s hs)

/-- Along every closed panel `[t j.castSucc, t j.succ]`, `derivWithin g I` coincides with the
derivative of the local panel representation `panelSpline`. -/
theorem IsLSpline.derivWithin_eq_deriv_panelSpline_on_Icc {m : ℕ} {xi : ℝ} (hxi : 0 < xi)
    {t : Fin (m + 2) → ℝ} {g : ℝ → ℝ} (hg : IsLSpline xi t g) (j : Fin (m + 1)) :
    ∀ s ∈ Set.Icc (t j.castSucc) (t j.succ),
      derivWithin g (Set.Icc (t 0) (t (Fin.last (m + 1)))) s =
        deriv (panelSpline xi (t j.castSucc) (t j.succ)
          (diffOpLWithin xi (Set.Icc (t 0) (t (Fin.last (m + 1)))) g (t j.castSucc))
          (diffOpLWithin xi (Set.Icc (t 0) (t (Fin.last (m + 1)))) g (t j.succ))
          (g (t j.castSucc)) (g (t j.succ))) s := by
  intro s hs
  set I := Set.Icc (t 0) (t (Fin.last (m + 1))); set J := Set.Icc (t j.castSucc) (t j.succ)
  have hJI : J ⊆ I := Set.Icc_subset_Icc (hg.strictMono.monotone (Fin.zero_le _))
    (hg.strictMono.monotone (Fin.le_last _))
  have hU := (uniqueDiffOn_Icc (hg.strictMono j.castSucc_lt_succ)).uniqueDiffWithinAt hs
  have hg_diff : HasDerivWithinAt g (derivWithin g I s) J s :=
    ((hg.contDiffOn_Icc.differentiableOn (by decide) s (hJI hs)).hasDerivWithinAt).mono hJI
  have hψ_diff := (((contDiff_panelSpline xi (t j.castSucc) (t j.succ)
      (diffOpLWithin xi I g (t j.castSucc)) (diffOpLWithin xi I g (t j.succ))
      (g (t j.castSucc)) (g (t j.succ))).differentiable (by simp) s).hasDerivAt
      |>.hasDerivWithinAt).congr (fun u hu ↦ hg.eq_panelSpline_on_Icc hxi j u hu)
      (hg.eq_panelSpline_on_Icc hxi j s hs)
  rw [← hg_diff.derivWithin hU, hψ_diff.derivWithin hU]

/-- Left endpoint slope matching on panel `j`. -/
theorem IsLSpline.derivWithin_left_eq_deriv_panelSpline {m : ℕ} {xi : ℝ} (hxi : 0 < xi)
    {t : Fin (m + 2) → ℝ} {g : ℝ → ℝ} (hg : IsLSpline xi t g) (j : Fin (m + 1)) :
    derivWithin g (Set.Icc (t 0) (t (Fin.last (m + 1)))) (t j.castSucc) =
      deriv (panelSpline xi (t j.castSucc) (t j.succ)
        (diffOpLWithin xi (Set.Icc (t 0) (t (Fin.last (m + 1)))) g (t j.castSucc))
        (diffOpLWithin xi (Set.Icc (t 0) (t (Fin.last (m + 1)))) g (t j.succ))
        (g (t j.castSucc)) (g (t j.succ))) (t j.castSucc) :=
  hg.derivWithin_eq_deriv_panelSpline_on_Icc hxi j _ ⟨le_rfl, (hg.strictMono j.castSucc_lt_succ).le⟩

/-- Right endpoint slope matching on panel `j`. -/
theorem IsLSpline.derivWithin_right_eq_deriv_panelSpline {m : ℕ} {xi : ℝ} (hxi : 0 < xi)
    {t : Fin (m + 2) → ℝ} {g : ℝ → ℝ} (hg : IsLSpline xi t g) (j : Fin (m + 1)) :
    derivWithin g (Set.Icc (t 0) (t (Fin.last (m + 1)))) (t j.succ) =
      deriv (panelSpline xi (t j.castSucc) (t j.succ)
        (diffOpLWithin xi (Set.Icc (t 0) (t (Fin.last (m + 1)))) g (t j.castSucc))
        (diffOpLWithin xi (Set.Icc (t 0) (t (Fin.last (m + 1)))) g (t j.succ))
        (g (t j.castSucc)) (g (t j.succ))) (t j.succ) :=
  hg.derivWithin_eq_deriv_panelSpline_on_Icc hxi j _ ⟨(hg.strictMono j.castSucc_lt_succ).le, le_rfl⟩

/-- Interior-knot first-derivative continuity for the panel representation of any `IsLSpline`. -/
theorem IsLSpline.deriv_panel_match {m : ℕ} {xi : ℝ} (hxi : 0 < xi)
    {t : Fin (m + 2) → ℝ} {g : ℝ → ℝ} (hg : IsLSpline xi t g) (r : Fin m) :
    deriv (panelSpline xi (t r.castSucc.castSucc) (t r.castSucc.succ)
        (diffOpLWithin xi (Set.Icc (t 0) (t (Fin.last (m + 1)))) g (t r.castSucc.castSucc))
        (diffOpLWithin xi (Set.Icc (t 0) (t (Fin.last (m + 1)))) g (t r.castSucc.succ))
        (g (t r.castSucc.castSucc)) (g (t r.castSucc.succ))) (t r.succ.castSucc) =
      deriv (panelSpline xi (t r.succ.castSucc) (t r.succ.succ)
        (diffOpLWithin xi (Set.Icc (t 0) (t (Fin.last (m + 1)))) g (t r.succ.castSucc))
        (diffOpLWithin xi (Set.Icc (t 0) (t (Fin.last (m + 1)))) g (t r.succ.succ))
        (g (t r.succ.castSucc)) (g (t r.succ.succ))) (t r.succ.castSucc) := by
  have hr : r.succ.castSucc = r.castSucc.succ := (Fin.succ_castSucc r).symm
  rw [hr, ← hg.derivWithin_right_eq_deriv_panelSpline hxi r.castSucc, ← hr,
    ← hg.derivWithin_left_eq_deriv_panelSpline hxi r.succ]

end PanelRepresentation

/-! ### 3. Global $C^2$ Piecewise Gluing -/

section PiecewiseGluing

private noncomputable def piecewiseGlue {m : ℕ} (t : Fin (m + 2) → ℝ)
    (p : Fin (m + 1) → ℝ → ℝ) (s : ℝ) : ℝ := by
  classical
  exact if s ≤ t 0 then p 0 s else if h : ∃ j : Fin (m + 1), s ∈ Set.Ioc (t j.castSucc) (t j.succ)
    then p h.choose s else p (Fin.last m) s

private lemma piecewiseGlue_eq_of_mem_Ioc {m : ℕ} {t : Fin (m + 2) → ℝ} (ht : StrictMono t)
    (p : Fin (m + 1) → ℝ → ℝ) {j : Fin (m + 1)} {s : ℝ}
    (hs : s ∈ Set.Ioc (t j.castSucc) (t j.succ)) : piecewiseGlue t p s = p j s := by
  classical
  unfold piecewiseGlue
  have hgt0 : ¬ s ≤ t 0 := not_le.mpr ((ht.monotone (Fin.zero_le _)).trans_lt hs.1)
  have hex : ∃ k : Fin (m + 1), s ∈ Set.Ioc (t k.castSucc) (t k.succ) := ⟨j, hs⟩
  rw [ite_eq_right_iff.mpr (fun h ↦ (hgt0 h).elim), dite_eq_left_of_eq_true (eq_true hex)]
  by_contra hne
  exact Set.disjoint_left.mp (Order.pairwiseDisjoint_Ioc_castSucc_succ ht.monotone trivial trivial
    fun hc ↦ hne (congrArg (p · s) hc)) hex.choose_spec hs

private lemma piecewiseGlue_eq_of_le_zero {m : ℕ} {t : Fin (m + 2) → ℝ}
    (p : Fin (m + 1) → ℝ → ℝ) {s : ℝ} (hs : s ≤ t 0) : piecewiseGlue t p s = p 0 s := by
  classical
  unfold piecewiseGlue
  exact ite_eq_left_iff.mpr (fun h ↦ (h hs).elim)

private lemma piecewiseGlue_eq_on_Icc {m : ℕ} {t : Fin (m + 2) → ℝ} (ht : StrictMono t)
    {p : Fin (m + 1) → ℝ → ℝ}
    (hmatch : ∀ r : Fin m, p r.castSucc (t r.succ.castSucc) = p r.succ (t r.succ.castSucc))
    (j : Fin (m + 1)) {s : ℝ} (hs : s ∈ Set.Icc (t j.castSucc) (t j.succ)) :
    piecewiseGlue t p s = p j s := by
  rcases eq_or_lt_of_le hs.1 with rfl | hlt
  · refine Fin.cases (piecewiseGlue_eq_of_le_zero p le_rfl) (fun r ↦ ?_) j
    have hr : r.succ.castSucc = r.castSucc.succ := (Fin.succ_castSucc r).symm
    rw [hr, piecewiseGlue_eq_of_mem_Ioc ht p ⟨ht r.castSucc.castSucc_lt_succ, le_rfl⟩,
      ← hr, hmatch r]
  · exact piecewiseGlue_eq_of_mem_Ioc ht p ⟨hlt, hs.2⟩

private lemma piecewiseGlue_local_cases {m : ℕ} {t : Fin (m + 2) → ℝ} (ht : StrictMono t)
    {p : Fin (m + 1) → ℝ → ℝ}
    (hmatch : ∀ r : Fin m, p r.castSucc (t r.succ.castSucc) = p r.succ (t r.succ.castSucc))
    (s : ℝ) :
    (∃ j : Fin (m + 1), piecewiseGlue t p =ᶠ[𝓝 s] p j ∧
      ∀ q : Fin (m + 1) → ℝ → ℝ,
        (∀ r : Fin m, q r.castSucc (t r.succ.castSucc) = q r.succ (t r.succ.castSucc)) →
        piecewiseGlue t q s = q j s) ∨
    (∃ r : Fin m, s = t r.succ.castSucc ∧ piecewiseGlue t p =ᶠ[𝓝[≤] s] p r.castSucc ∧
      piecewiseGlue t p =ᶠ[𝓝[≥] s] p r.succ) := by
  have hIic : ∀ {q : Fin (m + 1) → ℝ → ℝ},
      (∀ r : Fin m, q r.castSucc (t r.succ.castSucc) = q r.succ (t r.succ.castSucc)) →
      ∀ {u : ℝ}, u ≤ t (0 : Fin (m + 1)).succ → piecewiseGlue t q u = q 0 u := fun {q} hq {u} hu ↦
    (le_or_gt u (t 0)).elim (piecewiseGlue_eq_of_le_zero q)
      (fun hgt ↦ piecewiseGlue_eq_on_Icc ht hq 0 ⟨hgt.le, hu⟩)
  have hIci : ∀ {q : Fin (m + 1) → ℝ → ℝ},
      (∀ r : Fin m, q r.castSucc (t r.succ.castSucc) = q r.succ (t r.succ.castSucc)) →
      ∀ {u : ℝ}, t (Fin.last m).castSucc ≤ u → piecewiseGlue t q u = q (Fin.last m) u :=
    fun {q} hq {u} hu ↦ (le_or_gt u (t (Fin.last (m + 1)))).elim
      (fun hle ↦ piecewiseGlue_eq_on_Icc ht hq (Fin.last m) ⟨hu, by simpa using hle⟩)
      fun hgt ↦ by
        classical
        unfold piecewiseGlue
        have hgt0 : ¬ u ≤ t 0 := not_le.mpr ((ht.monotone (Fin.zero_le _)).trans_lt hgt)
        have hnex : ¬ ∃ j : Fin (m + 1), u ∈ Set.Ioc (t j.castSucc) (t j.succ) := fun ⟨j, hj⟩ ↦
          not_le.mpr hgt (hj.2.trans (ht.monotone (Fin.le_last _)))
        rw [ite_eq_right_iff.mpr (fun h ↦ (hgt0 h).elim), dite_eq_right_of_eq_false (eq_false hnex)]
  by_cases hlt1 : s < t (0 : Fin (m + 1)).succ
  · left; refine ⟨0, ?_, fun q hq ↦ hIic hq hlt1.le⟩
    filter_upwards [Iio_mem_nhds hlt1] with u hu; exact hIic hmatch hu.le
  · push Not at hlt1
    by_cases hgtN : t (Fin.last m).castSucc < s
    · left; refine ⟨Fin.last m, ?_, fun q hq ↦ hIci hq hgtN.le⟩
      filter_upwards [Ioi_mem_nhds hgtN] with u hu; exact hIci hmatch hu.le
    · push Not at hgtN
      have hsub : Order.IsIntervalSubdivision t (t 0) (t (Fin.last (m + 1))) :=
        Order.isIntervalSubdivision_iff.mpr ⟨ht.monotone, rfl, rfl⟩
      obtain ⟨j, hj, _⟩ := hsub.existsUnique_mem_Ioc ⟨(ht (0 : Fin (m + 1)).castSucc_lt_succ
        ).trans_le hlt1, hgtN.trans (ht (Fin.last m).castSucc_lt_succ).le⟩
      rcases lt_or_eq_of_le hj.2 with hlt | heq
      · left; refine ⟨j, ?_, fun q hq ↦ piecewiseGlue_eq_on_Icc ht hq j ⟨hj.1.le, hlt.le⟩⟩
        filter_upwards [Ioo_mem_nhds hj.1 hlt] with u hu
        exact piecewiseGlue_eq_on_Icc ht hmatch j ⟨hu.1.le, hu.2.le⟩
      · right
        have hj_lt : j.val < m := by
          by_contra hge
          have hjlast : j = Fin.last m := Fin.ext (by rw [Fin.val_last]; omega)
          linarith [show t (Fin.last m).castSucc < s by rw [← hjlast]; exact hj.1]
        let r : Fin m := ⟨j.val, hj_lt⟩
        have hs_eq : s = t r.succ.castSucc := heq.trans (congrArg t (Fin.ext (by simp [r])))
        refine ⟨r, hs_eq, ?_, ?_⟩
        · filter_upwards [hs_eq.symm ▸ Icc_mem_nhdsLE (ht r.castSucc.castSucc_lt_succ)] with u hu
          exact piecewiseGlue_eq_on_Icc ht hmatch r.castSucc ⟨hu.1, hs_eq ▸ hu.2⟩
        · filter_upwards [hs_eq.symm ▸ Icc_mem_nhdsGE (ht r.succ.castSucc_lt_succ)] with u hu
          exact piecewiseGlue_eq_on_Icc ht hmatch r.succ ⟨hs_eq ▸ hu.1, hu.2⟩

private lemma piecewiseGlue_hasDerivAt {m : ℕ} {t : Fin (m + 2) → ℝ} (ht : StrictMono t)
    {p p' : Fin (m + 1) → ℝ → ℝ}
    (hmatch : ∀ r : Fin m, p r.castSucc (t r.succ.castSucc) = p r.succ (t r.succ.castSucc))
    (hmatch' : ∀ r : Fin m, p' r.castSucc (t r.succ.castSucc) = p' r.succ (t r.succ.castSucc))
    (hderiv : ∀ j s, HasDerivAt (p j) (p' j s) s) (s : ℝ) :
    HasDerivAt (piecewiseGlue t p) (piecewiseGlue t p' s) s := by
  rcases piecewiseGlue_local_cases ht hmatch s with ⟨j, hEq, hval⟩ | ⟨r, rfl, hL, hR⟩
  · rw [hval p' hmatch']; exact (hderiv j s).congr_of_eventuallyEq hEq
  · have hmL : t r.succ.castSucc ∈ Set.Icc (t r.castSucc.castSucc) (t r.castSucc.succ) :=
      ⟨(ht r.castSucc.castSucc_lt_succ).le, by rw [Fin.succ_castSucc]⟩
    have hmR : t r.succ.castSucc ∈ Set.Icc (t r.succ.castSucc) (t r.succ.succ) :=
      ⟨le_rfl, (ht r.succ.castSucc_lt_succ).le⟩
    have hdL : HasDerivWithinAt (piecewiseGlue t p) (piecewiseGlue t p' (t r.succ.castSucc))
        (Set.Iic (t r.succ.castSucc)) (t r.succ.castSucc) := by
      rw [piecewiseGlue_eq_on_Icc ht hmatch' r.castSucc hmL]
      exact (hderiv r.castSucc _).hasDerivWithinAt.congr_of_eventuallyEq hL
        (piecewiseGlue_eq_on_Icc ht hmatch r.castSucc hmL)
    have hdR : HasDerivWithinAt (piecewiseGlue t p) (piecewiseGlue t p' (t r.succ.castSucc))
        (Set.Ici (t r.succ.castSucc)) (t r.succ.castSucc) := by
      rw [piecewiseGlue_eq_on_Icc ht hmatch' r.succ hmR]
      exact (hderiv r.succ _).hasDerivWithinAt.congr_of_eventuallyEq hR
        (piecewiseGlue_eq_on_Icc ht hmatch r.succ hmR)
    simpa only [Set.Iic_union_Ici, hasDerivWithinAt_univ] using hdL.union hdR

private lemma piecewiseGlue_continuous {m : ℕ} {t : Fin (m + 2) → ℝ} (ht : StrictMono t)
    {p : Fin (m + 1) → ℝ → ℝ}
    (hmatch : ∀ r : Fin m, p r.castSucc (t r.succ.castSucc) = p r.succ (t r.succ.castSucc))
    (hcont : ∀ j, Continuous (p j)) : Continuous (piecewiseGlue t p) := by
  refine continuous_iff_continuousAt.mpr fun s ↦ ?_
  rcases piecewiseGlue_local_cases ht hmatch s with ⟨j, hEq, _⟩ | ⟨r, rfl, hL, hR⟩
  · exact (hcont j).continuousAt.congr hEq.symm
  · have hmL : t r.succ.castSucc ∈ Set.Icc (t r.castSucc.castSucc) (t r.castSucc.succ) :=
      ⟨(ht r.castSucc.castSucc_lt_succ).le, by rw [Fin.succ_castSucc]⟩
    have hmR : t r.succ.castSucc ∈ Set.Icc (t r.succ.castSucc) (t r.succ.succ) :=
      ⟨le_rfl, (ht r.succ.castSucc_lt_succ).le⟩
    have hunion := ((hcont r.castSucc).continuousWithinAt.congr_of_eventuallyEq hL
      (piecewiseGlue_eq_on_Icc ht hmatch r.castSucc hmL)).union
      ((hcont r.succ).continuousWithinAt.congr_of_eventuallyEq hR
        (piecewiseGlue_eq_on_Icc ht hmatch r.succ hmR))
    rwa [Set.Iic_union_Ici, continuousWithinAt_univ] at hunion

/-- Global piecewise `L_ξ²` panel spline assembled from nodal values `y` and `L_ξ`-values
`gamma`, extending the first and last panels outside `[t 0, t (Fin.last (m + 1))]`. -/
noncomputable def piecewisePanelSpline {m : ℕ} (xi : ℝ) (t y gamma : Fin (m + 2) → ℝ)
    (s : ℝ) : ℝ := by
  classical
  exact if s ≤ t 0 then panelSpline xi (t 0) (t (0 : Fin (m + 1)).succ)
      (gamma 0) (gamma (0 : Fin (m + 1)).succ) (y 0) (y (0 : Fin (m + 1)).succ) s
    else if h : ∃ j : Fin (m + 1), s ∈ Set.Ioc (t j.castSucc) (t j.succ) then
      panelSpline xi (t h.choose.castSucc) (t h.choose.succ) (gamma h.choose.castSucc)
        (gamma h.choose.succ) (y h.choose.castSucc) (y h.choose.succ) s
    else panelSpline xi (t (Fin.last m).castSucc) (t (Fin.last m).succ)
      (gamma (Fin.last m).castSucc) (gamma (Fin.last m).succ)
      (y (Fin.last m).castSucc) (y (Fin.last m).succ) s

private lemma piecewisePanelSpline_eq_glue {m : ℕ} (xi : ℝ) (t y gamma : Fin (m + 2) → ℝ) :
    piecewisePanelSpline xi t y gamma =
      piecewiseGlue t (fun j u ↦ panelSpline xi (t j.castSucc) (t j.succ)
        (gamma j.castSucc) (gamma j.succ) (y j.castSucc) (y j.succ) u) := rfl

/-- Branch characterization of `piecewisePanelSpline`. -/
theorem piecewisePanelSpline_def {m : ℕ} (xi : ℝ) (t y gamma : Fin (m + 2) → ℝ) (s : ℝ) :
    (s ≤ t 0 → piecewisePanelSpline xi t y gamma s = panelSpline xi (t 0) (t (0 : Fin (m + 1)).succ)
        (gamma 0) (gamma (0 : Fin (m + 1)).succ) (y 0) (y (0 : Fin (m + 1)).succ) s) ∧
      (∀ h : ¬ s ≤ t 0 ∧ ∃ j : Fin (m + 1), s ∈ Set.Ioc (t j.castSucc) (t j.succ),
        piecewisePanelSpline xi t y gamma s = panelSpline xi (t h.2.choose.castSucc)
          (t h.2.choose.succ) (gamma h.2.choose.castSucc) (gamma h.2.choose.succ)
          (y h.2.choose.castSucc) (y h.2.choose.succ) s) ∧
      (¬ s ≤ t 0 → (¬ ∃ j : Fin (m + 1), s ∈ Set.Ioc (t j.castSucc) (t j.succ)) →
        piecewisePanelSpline xi t y gamma s = panelSpline xi (t (Fin.last m).castSucc)
          (t (Fin.last m).succ) (gamma (Fin.last m).castSucc) (gamma (Fin.last m).succ)
          (y (Fin.last m).castSucc) (y (Fin.last m).succ) s) := by
  classical
  unfold piecewisePanelSpline
  refine ⟨fun h ↦ ite_eq_left_iff.mpr (fun hc ↦ (hc h).elim), fun ⟨h0, hex⟩ ↦ ?_,
    fun h0 hnex ↦ ?_⟩
  · rw [ite_eq_right_iff.mpr (fun h ↦ (h0 h).elim), dite_eq_left_of_eq_true (eq_true hex)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (h0 h).elim), dite_eq_right_of_eq_false (eq_false hnex)]

private lemma panel_eval_match {m : ℕ} {xi : ℝ} (hxi : xi ≠ 0) {t : Fin (m + 2) → ℝ}
    (ht : StrictMono t) (y gamma : Fin (m + 2) → ℝ) (r : Fin m) :
    panelSpline xi (t r.castSucc.castSucc) (t r.castSucc.succ) (gamma r.castSucc.castSucc)
        (gamma r.castSucc.succ) (y r.castSucc.castSucc) (y r.castSucc.succ) (t r.succ.castSucc) =
      panelSpline xi (t r.succ.castSucc) (t r.succ.succ) (gamma r.succ.castSucc)
        (gamma r.succ.succ) (y r.succ.castSucc) (y r.succ.succ) (t r.succ.castSucc) := by
  have hr : r.succ.castSucc = r.castSucc.succ := (Fin.succ_castSucc r).symm
  rw [hr, panelSpline_right hxi (ht r.castSucc.castSucc_lt_succ).ne,
    ← hr, panelSpline_left hxi (ht r.succ.castSucc_lt_succ).ne]

private lemma panel_second_deriv_match {m : ℕ} {xi : ℝ} (hxi : xi ≠ 0) {t : Fin (m + 2) → ℝ}
    (ht : StrictMono t) (y gamma : Fin (m + 2) → ℝ) (r : Fin m) :
    iteratedDeriv 2 (panelSpline xi (t r.castSucc.castSucc) (t r.castSucc.succ)
        (gamma r.castSucc.castSucc) (gamma r.castSucc.succ)
        (y r.castSucc.castSucc) (y r.castSucc.succ)) (t r.succ.castSucc) =
      iteratedDeriv 2 (panelSpline xi (t r.succ.castSucc) (t r.succ.succ)
        (gamma r.succ.castSucc) (gamma r.succ.succ)
        (y r.succ.castSucc) (y r.succ.succ)) (t r.succ.castSucc) := by
  have hr : r.succ.castSucc = r.castSucc.succ := (Fin.succ_castSucc r).symm
  have hL := diffOpL_panelSpline_right hxi (ht r.castSucc.castSucc_lt_succ).ne
    (gamma r.castSucc.castSucc) (gamma r.castSucc.succ) (y r.castSucc.castSucc) (y r.castSucc.succ)
  rw [diffOpL_def, panelSpline_right hxi (ht r.castSucc.castSucc_lt_succ).ne] at hL
  have hR := diffOpL_panelSpline_left hxi (ht r.succ.castSucc_lt_succ).ne
    (gamma r.succ.castSucc) (gamma r.succ.succ) (y r.succ.castSucc) (y r.succ.succ)
  rw [diffOpL_def, panelSpline_left hxi (ht r.succ.castSucc_lt_succ).ne] at hR
  rw [hr] at hR ⊢; linarith

/-- On `[t j.castSucc, t j.succ]`, `piecewisePanelSpline` agrees with `panelSpline`. -/
theorem piecewisePanelSpline_eq_panelSpline_on_Icc {m : ℕ} {xi : ℝ} (hxi : xi ≠ 0)
    {t : Fin (m + 2) → ℝ} (ht : StrictMono t) (y gamma : Fin (m + 2) → ℝ)
    (j : Fin (m + 1)) {s : ℝ} (hs : s ∈ Set.Icc (t j.castSucc) (t j.succ)) :
    piecewisePanelSpline xi t y gamma s = panelSpline xi (t j.castSucc) (t j.succ)
      (gamma j.castSucc) (gamma j.succ) (y j.castSucc) (y j.succ) s :=
  piecewisePanelSpline_eq_glue xi t y gamma ▸
    piecewiseGlue_eq_on_Icc ht (panel_eval_match hxi ht y gamma) j hs

/-- Nodal interpolation of `piecewisePanelSpline` at every knot `t i`. -/
theorem piecewisePanelSpline_apply_knot {m : ℕ} {xi : ℝ} (hxi : xi ≠ 0)
    {t : Fin (m + 2) → ℝ} (ht : StrictMono t) (y gamma : Fin (m + 2) → ℝ) (i : Fin (m + 2)) :
    piecewisePanelSpline xi t y gamma (t i) = y i := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [← Fin.succ_last, piecewisePanelSpline_eq_panelSpline_on_Icc hxi ht y gamma
      (Fin.last m) ⟨(ht (Fin.last m).castSucc_lt_succ).le, le_rfl⟩]
    exact panelSpline_right hxi (ht (Fin.last m).castSucc_lt_succ).ne ..
  · rw [piecewisePanelSpline_eq_panelSpline_on_Icc hxi ht y gamma j
      ⟨le_rfl, (ht j.castSucc_lt_succ).le⟩]
    exact panelSpline_left hxi (ht j.castSucc_lt_succ).ne ..

private lemma piecewisePanelSpline_hasDerivAt {m : ℕ} {xi : ℝ} (hxi : xi ≠ 0)
    {t : Fin (m + 2) → ℝ} (ht : StrictMono t) (y gamma : Fin (m + 2) → ℝ)
    (hmatch1 : ∀ r : Fin m,
      deriv (panelSpline xi (t r.castSucc.castSucc) (t r.castSucc.succ) (gamma r.castSucc.castSucc)
        (gamma r.castSucc.succ) (y r.castSucc.castSucc) (y r.castSucc.succ)) (t r.succ.castSucc) =
      deriv (panelSpline xi (t r.succ.castSucc) (t r.succ.succ) (gamma r.succ.castSucc)
        (gamma r.succ.succ) (y r.succ.castSucc) (y r.succ.succ)) (t r.succ.castSucc)) (s : ℝ) :
    HasDerivAt (piecewisePanelSpline xi t y gamma)
      (piecewiseGlue t (fun j u ↦ deriv (panelSpline xi (t j.castSucc) (t j.succ)
        (gamma j.castSucc) (gamma j.succ) (y j.castSucc) (y j.succ)) u) s) s :=
  piecewisePanelSpline_eq_glue xi t y gamma ▸ piecewiseGlue_hasDerivAt ht
    (p' := fun j u ↦ deriv (panelSpline xi (t j.castSucc) (t j.succ)
      (gamma j.castSucc) (gamma j.succ) (y j.castSucc) (y j.succ)) u)
    (panel_eval_match hxi ht y gamma) hmatch1
    (fun j u ↦ ((contDiff_panelSpline _ _ _ _ _ _ _).differentiable (by simp) u).hasDerivAt) s

/-- Global `C¹(ℝ)` regularity of `piecewisePanelSpline` when first derivatives match at interior
knots. -/
theorem contDiff_one_piecewisePanelSpline {m : ℕ} {xi : ℝ} (hxi : xi ≠ 0)
    {t : Fin (m + 2) → ℝ} (ht : StrictMono t) (y gamma : Fin (m + 2) → ℝ)
    (hmatch1 : ∀ r : Fin m,
      deriv (panelSpline xi (t r.castSucc.castSucc) (t r.castSucc.succ) (gamma r.castSucc.castSucc)
        (gamma r.castSucc.succ) (y r.castSucc.castSucc) (y r.castSucc.succ)) (t r.succ.castSucc) =
      deriv (panelSpline xi (t r.succ.castSucc) (t r.succ.succ) (gamma r.succ.castSucc)
        (gamma r.succ.succ) (y r.succ.castSucc) (y r.succ.succ)) (t r.succ.castSucc)) :
    ContDiff ℝ 1 (piecewisePanelSpline xi t y gamma) := by
  have hd := piecewisePanelSpline_hasDerivAt hxi ht y gamma hmatch1
  rw [contDiff_one_iff_deriv, show deriv (piecewisePanelSpline xi t y gamma) = _ from
    funext fun s ↦ (hd s).deriv]
  exact ⟨fun s ↦ (hd s).differentiableAt, piecewiseGlue_continuous ht hmatch1 fun j ↦
    (contDiff_panelSpline _ _ _ _ _ _ _).continuous_deriv (by simp)⟩

/-- Global `C²(ℝ)` regularity of `piecewisePanelSpline` whenever first derivatives match at
interior knots. -/
theorem contDiff_two_piecewisePanelSpline {m : ℕ} {xi : ℝ} (hxi : xi ≠ 0)
    {t : Fin (m + 2) → ℝ} (ht : StrictMono t) (y gamma : Fin (m + 2) → ℝ)
    (hmatch1 : ∀ r : Fin m,
      deriv (panelSpline xi (t r.castSucc.castSucc) (t r.castSucc.succ) (gamma r.castSucc.castSucc)
        (gamma r.castSucc.succ) (y r.castSucc.castSucc) (y r.castSucc.succ)) (t r.succ.castSucc) =
      deriv (panelSpline xi (t r.succ.castSucc) (t r.succ.succ) (gamma r.succ.castSucc)
        (gamma r.succ.succ) (y r.succ.castSucc) (y r.succ.succ)) (t r.succ.castSucc)) :
    ContDiff ℝ 2 (piecewisePanelSpline xi t y gamma) := by
  rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨(contDiff_one_piecewisePanelSpline hxi ht y gamma hmatch1).differentiable (by decide),
    by simp, ?_⟩
  rw [show deriv (piecewisePanelSpline xi t y gamma) = _ from
    funext fun s ↦ (piecewisePanelSpline_hasDerivAt hxi ht y gamma hmatch1 s).deriv,
    contDiff_one_iff_deriv]
  let p' : Fin (m + 1) → ℝ → ℝ := fun j u ↦ deriv (panelSpline xi (t j.castSucc) (t j.succ)
      (gamma j.castSucc) (gamma j.succ) (y j.castSucc) (y j.succ)) u
  let p'' : Fin (m + 1) → ℝ → ℝ := fun j u ↦ iteratedDeriv 2 (panelSpline xi (t j.castSucc)
      (t j.succ) (gamma j.castSucc) (gamma j.succ) (y j.castSucc) (y j.succ)) u
  have hderiv2 : ∀ j s, HasDerivAt (p' j) (p'' j s) s := fun j s ↦ by
    have hd1 := (contDiff_infty_iff_deriv.mp (contDiff_panelSpline xi (t j.castSucc) (t j.succ)
        (gamma j.castSucc) (gamma j.succ) (y j.castSucc) (y j.succ))).2
    simpa only [p', p'', show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
      iteratedDeriv_one, iteratedDeriv_zero] using (hd1.differentiable (by simp) s).hasDerivAt
  have hmatch2 := panel_second_deriv_match hxi ht y gamma
  refine ⟨fun s ↦ (piecewiseGlue_hasDerivAt ht hmatch1 hmatch2 hderiv2 s).differentiableAt, ?_⟩
  rw [show deriv (piecewiseGlue t p') = piecewiseGlue t p'' from
    funext fun s ↦ (piecewiseGlue_hasDerivAt ht hmatch1 hmatch2 hderiv2 s).deriv]
  exact piecewiseGlue_continuous ht hmatch2 fun j ↦
    (contDiff_panelSpline _ _ _ _ _ _ _).continuous_iteratedDeriv 2 (by simp)

/-- Every `piecewisePanelSpline` with interior-knot first-derivative continuity is an
`L_ξ²`-spline (`IsLSpline`). -/
theorem isLSpline_piecewisePanelSpline {m : ℕ} {xi : ℝ} (hxi : xi ≠ 0)
    {t : Fin (m + 2) → ℝ} (ht : StrictMono t) (y gamma : Fin (m + 2) → ℝ)
    (hmatch1 : ∀ r : Fin m,
      deriv (panelSpline xi (t r.castSucc.castSucc) (t r.castSucc.succ) (gamma r.castSucc.castSucc)
        (gamma r.castSucc.succ) (y r.castSucc.castSucc) (y r.castSucc.succ)) (t r.succ.castSucc) =
      deriv (panelSpline xi (t r.succ.castSucc) (t r.succ.succ) (gamma r.succ.castSucc)
        (gamma r.succ.succ) (y r.succ.castSucc) (y r.succ.succ)) (t r.succ.castSucc)) :
    IsLSpline xi t (piecewisePanelSpline xi t y gamma) := by
  refine isLSpline_iff.mpr ⟨ht,
    (contDiff_two_piecewisePanelSpline hxi ht y gamma hmatch1).contDiffOn, fun j ↦
    ((contDiff_panelSpline xi (t j.castSucc) (t j.succ) (gamma j.castSucc) (gamma j.succ)
      (y j.castSucc) (y j.succ)).of_le (by decide)).contDiffOn.congr fun s hs ↦
      piecewisePanelSpline_eq_panelSpline_on_Icc hxi ht y gamma j ⟨hs.1.le, hs.2.le⟩,
    fun j s hs ↦ ?_⟩
  have hev : piecewisePanelSpline xi t y gamma =ᶠ[𝓝 s]
      panelSpline xi (t j.castSucc) (t j.succ)
        (gamma j.castSucc) (gamma j.succ) (y j.castSucc) (y j.succ) := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
    exact piecewisePanelSpline_eq_panelSpline_on_Icc hxi ht y gamma j ⟨hu.1.le, hu.2.le⟩
  rw [diffOpL2_congr_of_nhds hev, diffOpL2_panelSpline]

/-- Left endpoint derivative of `piecewisePanelSpline` at `t 0`. -/
theorem deriv_piecewisePanelSpline_left {m : ℕ} {xi : ℝ} (hxi : xi ≠ 0)
    {t : Fin (m + 2) → ℝ} (ht : StrictMono t) (y gamma : Fin (m + 2) → ℝ)
    (hmatch1 : ∀ r : Fin m,
      deriv (panelSpline xi (t r.castSucc.castSucc) (t r.castSucc.succ) (gamma r.castSucc.castSucc)
        (gamma r.castSucc.succ) (y r.castSucc.castSucc) (y r.castSucc.succ)) (t r.succ.castSucc) =
      deriv (panelSpline xi (t r.succ.castSucc) (t r.succ.succ) (gamma r.succ.castSucc)
        (gamma r.succ.succ) (y r.succ.castSucc) (y r.succ.succ)) (t r.succ.castSucc)) :
    deriv (piecewisePanelSpline xi t y gamma) (t 0) = deriv (panelSpline xi (t 0)
      (t (0 : Fin (m + 1)).succ) (gamma 0) (gamma (0 : Fin (m + 1)).succ)
      (y 0) (y (0 : Fin (m + 1)).succ)) (t 0) := by
  rw [show deriv (piecewisePanelSpline xi t y gamma) = _ from
    funext fun s ↦ (piecewisePanelSpline_hasDerivAt hxi ht y gamma hmatch1 s).deriv]
  exact piecewiseGlue_eq_on_Icc ht hmatch1 0 ⟨le_rfl, (ht (0 : Fin (m + 1)).castSucc_lt_succ).le⟩

/-- Right endpoint derivative of `piecewisePanelSpline` at `t (Fin.last (m + 1))`. -/
theorem deriv_piecewisePanelSpline_right {m : ℕ} {xi : ℝ} (hxi : xi ≠ 0)
    {t : Fin (m + 2) → ℝ} (ht : StrictMono t) (y gamma : Fin (m + 2) → ℝ)
    (hmatch1 : ∀ r : Fin m,
      deriv (panelSpline xi (t r.castSucc.castSucc) (t r.castSucc.succ) (gamma r.castSucc.castSucc)
        (gamma r.castSucc.succ) (y r.castSucc.castSucc) (y r.castSucc.succ)) (t r.succ.castSucc) =
      deriv (panelSpline xi (t r.succ.castSucc) (t r.succ.succ) (gamma r.succ.castSucc)
        (gamma r.succ.succ) (y r.succ.castSucc) (y r.succ.succ)) (t r.succ.castSucc)) :
    deriv (piecewisePanelSpline xi t y gamma) (t (Fin.last (m + 1))) =
      deriv (panelSpline xi (t (Fin.last m).castSucc) (t (Fin.last m).succ)
        (gamma (Fin.last m).castSucc) (gamma (Fin.last m).succ)
        (y (Fin.last m).castSucc) (y (Fin.last m).succ)) (t (Fin.last (m + 1))) := by
  rw [show deriv (piecewisePanelSpline xi t y gamma) = _ from
    funext fun s ↦ (piecewisePanelSpline_hasDerivAt hxi ht y gamma hmatch1 s).deriv]
  rw [show t (Fin.last (m + 1)) = t (Fin.last m).succ from congrArg t (Fin.succ_last m).symm]
  exact piecewiseGlue_eq_on_Icc ht hmatch1 (Fin.last m)
    ⟨(ht (Fin.last m).castSucc_lt_succ).le, le_rfl⟩

/-- Left endpoint restricted derivative of `piecewisePanelSpline` on `[t 0, t (Fin.last (m + 1))]`.
-/
theorem derivWithin_piecewisePanelSpline_left {m : ℕ} {xi : ℝ} (hxi : xi ≠ 0)
    {t : Fin (m + 2) → ℝ} (ht : StrictMono t) (y gamma : Fin (m + 2) → ℝ)
    (hmatch1 : ∀ r : Fin m,
      deriv (panelSpline xi (t r.castSucc.castSucc) (t r.castSucc.succ) (gamma r.castSucc.castSucc)
        (gamma r.castSucc.succ) (y r.castSucc.castSucc) (y r.castSucc.succ)) (t r.succ.castSucc) =
      deriv (panelSpline xi (t r.succ.castSucc) (t r.succ.succ) (gamma r.succ.castSucc)
        (gamma r.succ.succ) (y r.succ.castSucc) (y r.succ.succ)) (t r.succ.castSucc)) :
    derivWithin (piecewisePanelSpline xi t y gamma)
        (Set.Icc (t 0) (t (Fin.last (m + 1)))) (t 0) =
      deriv (panelSpline xi (t 0) (t (0 : Fin (m + 1)).succ) (gamma 0)
        (gamma (0 : Fin (m + 1)).succ) (y 0) (y (0 : Fin (m + 1)).succ)) (t 0) := by
  have hd := (contDiff_one_piecewisePanelSpline hxi ht y gamma hmatch1).differentiable
    (by decide) (t 0)
  rw [hd.hasDerivAt.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc (ht (Fin.lt_def.mpr
    (by simp)))).uniqueDiffWithinAt ⟨le_rfl, (ht.monotone (Fin.zero_le _))⟩),
    deriv_piecewisePanelSpline_left hxi ht y gamma hmatch1]

/-- Right endpoint restricted derivative of `piecewisePanelSpline` on
`[t 0, t (Fin.last (m + 1))]`. -/
theorem derivWithin_piecewisePanelSpline_right {m : ℕ} {xi : ℝ} (hxi : xi ≠ 0)
    {t : Fin (m + 2) → ℝ} (ht : StrictMono t) (y gamma : Fin (m + 2) → ℝ)
    (hmatch1 : ∀ r : Fin m,
      deriv (panelSpline xi (t r.castSucc.castSucc) (t r.castSucc.succ) (gamma r.castSucc.castSucc)
        (gamma r.castSucc.succ) (y r.castSucc.castSucc) (y r.castSucc.succ)) (t r.succ.castSucc) =
      deriv (panelSpline xi (t r.succ.castSucc) (t r.succ.succ) (gamma r.succ.castSucc)
        (gamma r.succ.succ) (y r.succ.castSucc) (y r.succ.succ)) (t r.succ.castSucc)) :
    derivWithin (piecewisePanelSpline xi t y gamma)
        (Set.Icc (t 0) (t (Fin.last (m + 1)))) (t (Fin.last (m + 1))) =
      deriv (panelSpline xi (t (Fin.last m).castSucc) (t (Fin.last m).succ)
        (gamma (Fin.last m).castSucc) (gamma (Fin.last m).succ)
        (y (Fin.last m).castSucc) (y (Fin.last m).succ)) (t (Fin.last (m + 1))) := by
  have hd := (contDiff_one_piecewisePanelSpline hxi ht y gamma hmatch1).differentiable
    (by decide) (t (Fin.last (m + 1)))
  rw [hd.hasDerivAt.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc (ht (Fin.lt_def.mpr
    (by simp)))).uniqueDiffWithinAt ⟨(ht.monotone (Fin.zero_le _)), le_rfl⟩),
    deriv_piecewisePanelSpline_right hxi ht y gamma hmatch1]

/-- Knot `L_ξ`-value of `piecewisePanelSpline` equals `gamma i` at every knot `t i`. -/
theorem diffOpLWithin_piecewisePanelSpline_knot {m : ℕ} {xi : ℝ} (hxi : xi ≠ 0)
    {t : Fin (m + 2) → ℝ} (ht : StrictMono t) (y gamma : Fin (m + 2) → ℝ)
    (hmatch1 : ∀ r : Fin m,
      deriv (panelSpline xi (t r.castSucc.castSucc) (t r.castSucc.succ) (gamma r.castSucc.castSucc)
        (gamma r.castSucc.succ) (y r.castSucc.castSucc) (y r.castSucc.succ)) (t r.succ.castSucc) =
      deriv (panelSpline xi (t r.succ.castSucc) (t r.succ.succ) (gamma r.succ.castSucc)
        (gamma r.succ.succ) (y r.succ.castSucc) (y r.succ.succ)) (t r.succ.castSucc))
    (i : Fin (m + 2)) :
    diffOpLWithin xi (Set.Icc (t 0) (t (Fin.last (m + 1))))
      (piecewisePanelSpline xi t y gamma) (t i) = gamma i := by
  have hg2 := (contDiff_two_piecewisePanelSpline hxi ht y gamma hmatch1).contDiffOn
    (s := Set.Icc (t 0) (t (Fin.last (m + 1))))
  have hpanel : ∀ j : Fin (m + 1), ∀ s ∈ Set.Icc (t j.castSucc) (t j.succ),
      diffOpLWithin xi (Set.Icc (t 0) (t (Fin.last (m + 1))))
        (piecewisePanelSpline xi t y gamma) s =
      diffOpL xi (panelSpline xi (t j.castSucc) (t j.succ)
        (gamma j.castSucc) (gamma j.succ) (y j.castSucc) (y j.succ)) s := fun j s hs ↦ by
    rw [← diffOpLWithin_panel_subset ht hg2 j hs xi,
      diffOpLWithin_congr (fun u hu ↦ piecewisePanelSpline_eq_panelSpline_on_Icc hxi ht y gamma
        j hu) hs,
      diffOpLWithin_Icc_eq_diffOpL_of_contDiff (ht j.castSucc_lt_succ)
        ((contDiff_panelSpline _ _ _ _ _ _ _).of_le (by decide)) hs]
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · have hmem : t (Fin.last (m + 1)) ∈ Set.Icc (t (Fin.last m).castSucc) (t (Fin.last m).succ) :=
      ⟨(ht.monotone (by rw [← Fin.succ_last]; exact Fin.castSucc_le_succ _)),
        by rw [Fin.succ_last]⟩
    rw [hpanel (Fin.last m) _ hmem,
      show t (Fin.last (m + 1)) = t (Fin.last m).succ from congrArg t (Fin.succ_last m).symm,
      diffOpL_panelSpline_right hxi (ht (Fin.last m).castSucc_lt_succ).ne, Fin.succ_last]
  · rw [hpanel j _ ⟨le_rfl, (ht j.castSucc_lt_succ).le⟩,
      diffOpL_panelSpline_left hxi (ht j.castSucc_lt_succ).ne]

/-- Every `L_ξ²`-spline (`0 < ξ`) coincides on `[t 0, t (Fin.last (m + 1))]` with its canonical
`piecewisePanelSpline` reconstruction from nodal values and nodal `L_ξ`-values. -/
theorem IsLSpline.eqOn_piecewisePanelSpline {m : ℕ} {xi : ℝ} (hxi : 0 < xi)
    {t : Fin (m + 2) → ℝ} {g : ℝ → ℝ} (hg : IsLSpline xi t g) :
    Set.EqOn g (piecewisePanelSpline xi t (fun i ↦ g (t i))
      (fun i ↦ diffOpLWithin xi (Set.Icc (t 0) (t (Fin.last (m + 1)))) g (t i)))
      (Set.Icc (t 0) (t (Fin.last (m + 1)))) := by
  intro s hs
  have hsub : Order.IsIntervalSubdivision t (t 0) (t (Fin.last (m + 1))) :=
    Order.isIntervalSubdivision_iff.mpr ⟨hg.strictMono.monotone, rfl, rfl⟩
  have hs' : s ∈ ⋃ j : Fin (m + 1), Set.Icc (t j.castSucc) (t j.succ) := by
    rwa [hsub.iUnion_Icc_castSucc_succ (Nat.succ_pos m)]
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hs'
  rw [hg.eq_panelSpline_on_Icc hxi j s hj,
    piecewisePanelSpline_eq_panelSpline_on_Icc hxi.ne' hg.strictMono _ _ j hj]

end PiecewiseGluing

end Papers.arxiv_2605_20283
