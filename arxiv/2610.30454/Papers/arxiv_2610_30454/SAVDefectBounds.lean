module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suki Shergill and JF Williams,
   "Energy-rate equidistribution for adaptive SSAV--BDF2 integration of gradient flows",
   arXiv:2610.30454 (v1), https://arxiv.org/abs/2610.30454v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpHolder
public import Papers.arxiv_2610_30454.SAVGradientFlow

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Module

/-!
# Coupled Error Defect Bounds and Infinite-Dimensional Realization for SSAV--$\mathrm{vBDF}2$

One-step coupled $(u, w) \in H \times \mathbb{R}$ error defect bounds, $\mathrm{BDF}1$ starter
step accuracy, and an infinite-dimensional $\ell^2(\mathbb{N}, \mathbb{R})$ realization for the
SSAV--$\mathrm{vBDF}2$ gradient-flow integrator of Suki Shergill and JF Williams,
*"Energy-rate equidistribution for adaptive SSAV--BDF2 integration of gradient flows"*
(`arXiv:2610.30454v1`):

* **Coupled three-level error defect estimate** (`ssavDefectLip`, `ssavDefectTrunc`,
  `norm_ssavvBDF2_defect_le`): explicit mesh-independent Lipschitz and truncation prefactors
  governing the three-level $\mathrm{vBDF}2$ error defect of $(U_k - u(t_k), W_k - w(t_k))$ on
  $H \times \mathbb{R}$ across any variable-step SSAV--$\mathrm{vBDF}2$ step.
* **Starter step accuracy** (`norm_ssavBDF1_error_le`): explicit $O(\Delta t_0^2)$ error bound for
  the backward-Euler starter step `IsSSAVBDF1Step` from exact initial data $(u(0), w(0))$.
* **Infinite-dimensional $\ell^2(\mathbb{N}, \mathbb{R})$ realization** (`l2MobilityOp`,
  `l2LinearOp`, `l2MassVec`, `l2Mode1Vec`, `l2QuadNlEnergy`, `l2QuadNlGrad`, `l2ExactSol`,
  `l2ExactSol_gradientFlow`, `existsUnique_l2_isSSAVvBDF2Step`): non-stationary closed-form
  gradient flow on `lp (fun _ : ℕ ↦ ℝ) 2` exhibiting exact mode-`0` mass conservation, strictly
  negative energy dissipation rate `-4 * exp (-4 * t) < 0` at every `t`, and unconditional unique
  SSAV--$\mathrm{vBDF}2$ step solvability for all `dt > 0, ρ ≥ 0, S ≥ 0`.

## Main declarations

- `Papers.arxiv_2610_30454.ssavDefectLip`, `Papers.arxiv_2610_30454.ssavDefectTrunc`,
  `Papers.arxiv_2610_30454.ssavDefectLip_nonneg`,
  `Papers.arxiv_2610_30454.ssavDefectTrunc_nonneg`,
  `Papers.arxiv_2610_30454.norm_ssavvBDF2_defect_le`,
  `Papers.arxiv_2610_30454.norm_ssavBDF1_error_le`.
- `Papers.arxiv_2610_30454.l2MobilityOp`, `Papers.arxiv_2610_30454.l2LinearOp`,
  `Papers.arxiv_2610_30454.l2MassVec`,
  `Papers.arxiv_2610_30454.l2Mode1Vec`, `Papers.arxiv_2610_30454.l2QuadNlEnergy`,
  `Papers.arxiv_2610_30454.l2QuadNlGrad`,
  `Papers.arxiv_2610_30454.l2ExactSol`, `Papers.arxiv_2610_30454.l2MobilityOp_properties`,
  `Papers.arxiv_2610_30454.hasFDerivAt_l2QuadNlEnergy`,
  `Papers.arxiv_2610_30454.l2ExactSol_gradientFlow`,
  `Papers.arxiv_2610_30454.existsUnique_l2_isSSAVvBDF2Step`.

## Source correspondence

From `main.tex` (`arXiv:2610.30454v1`):

- Section 2.3 (`\label{eq:scheme-u}`, lines 281--318) and Section 4.3
  (`\label{prop:global-accuracy}`, lines 935--948): `ssavDefectLip`, `ssavDefectTrunc`,
  `norm_ssavvBDF2_defect_le`, `norm_ssavBDF1_error_le`.
- Infinite-dimensional Hilbert-space instantiation of Sections 2.1--2.3: `l2MobilityOp`,
  `l2LinearOp`, `l2MassVec`, `l2Mode1Vec`, `l2QuadNlEnergy`, `l2QuadNlGrad`, `l2ExactSol`,
  `l2MobilityOp_properties`, `hasFDerivAt_l2QuadNlEnergy`, `l2ExactSol_gradientFlow`,
  `existsUnique_l2_isSSAVvBDF2Step`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_30454

open NumericalAnalysis


/-! ### Section 4.3: One-Step SSAV--vBDF2 Error Defect and BDF1 Starter Accuracy -/

section ErrorDefect

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Explicit Lipschitz constant $L_{\mathrm{err}} \ge 0$ governing the three-level coupled
$(u, w) \in H \times \mathbb{R}$ error defect of one SSAV--$\mathrm{vBDF}2$ step. -/
noncomputable def ssavDefectLip (M L : H →L[ℝ] H)
    (S ρMax c₀ M_G L_Enl L_G M_u1 M_w0 : ℝ) : ℝ :=
  let rc₀ := Real.sqrt (max c₀ 0)
  let cBar := 1 + 2 * max ρMax 0
  let L_r := max L_Enl 0 / (2 * rc₀)
  let L_u := ‖M‖ * (‖L‖ + |S| + max M_G 0 / rc₀ +
      (max M_w0 0 * L_r / max c₀ 0) * max M_G 0 * cBar + max L_G 0 * cBar + |S| * cBar)
  let L_w := (max M_G 0 / (2 * rc₀)) * L_u +
      (max L_G 0 / (2 * rc₀) + max M_G 0 * L_r / (2 * max c₀ 0)) * cBar * max M_u1 0
  max L_u L_w

/-- Explicit consistency prefactor $K_{\mathrm{err}} \ge 0$ multiplying $\Delta t^3$ in the
one-step coupled SSAV--$\mathrm{vBDF}2$ defect estimate (completely independent of $\Delta t$ and
the mesh). -/
noncomputable def ssavDefectTrunc (M : H →L[ℝ] H)
    (S ρMin c₀ M_G L_Enl L_G M_u1 M_u2 M_u3 M_w0 M_w3 : ℝ) : ℝ :=
  let rc₀ := Real.sqrt (max c₀ 0)
  let L_r := max L_Enl 0 / (2 * rc₀)
  let K_u := ((1 + (max ρMin 0)⁻¹) / 6) * max M_u3 0 +
      ((1 + (max ρMin 0)⁻¹) / 2) * max M_u2 0 *
        (‖M‖ * ((max M_w0 0 * L_r / max c₀ 0) * max M_G 0 + max L_G 0 + |S|))
  let K_w := ((1 + (max ρMin 0)⁻¹) / 6) * max M_w3 0 +
      (max M_G 0 / (2 * rc₀)) * (K_u + ((1 + (max ρMin 0)⁻¹) / 6) * max M_u3 0) +
      ((1 + (max ρMin 0)⁻¹) / 2) * max M_u2 0 *
        (max L_G 0 / (2 * rc₀) + max M_G 0 * L_r / (2 * max c₀ 0)) * max M_u1 0
  max K_u K_w

/-- Non-negativity of `ssavDefectLip`. -/
theorem ssavDefectLip_nonneg (M L : H →L[ℝ] H) (S ρMax c₀ M_G L_Enl L_G M_u1 M_w0 : ℝ) :
    0 ≤ ssavDefectLip M L S ρMax c₀ M_G L_Enl L_G M_u1 M_w0 := by
  dsimp only [ssavDefectLip]
  positivity

/-- Monotonicity of `ssavDefectLip` with respect to `ρMax`. -/
theorem ssavDefectLip_mono_rhoMax (M L : H →L[ℝ] H)
    {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) (S c₀ M_G L_Enl L_G M_u1 M_w0 : ℝ) :
    ssavDefectLip M L S ρ₁ c₀ M_G L_Enl L_G M_u1 M_w0 ≤
      ssavDefectLip M L S ρ₂ c₀ M_G L_Enl L_G M_u1 M_w0 := by
  dsimp only [ssavDefectLip]
  have hcBar : (1 : ℝ) + 2 * max ρ₁ 0 ≤ 1 + 2 * max ρ₂ 0 := by
    have hm : max ρ₁ 0 ≤ max ρ₂ 0 := max_le_max hρ le_rfl
    linarith
  have hLu : ‖M‖ * (‖L‖ + |S| + max M_G 0 / Real.sqrt (max c₀ 0) +
      (max M_w0 0 * (max L_Enl 0 / (2 * Real.sqrt (max c₀ 0))) / max c₀ 0) * max M_G 0 *
        (1 + 2 * max ρ₁ 0) +
      max L_G 0 * (1 + 2 * max ρ₁ 0) + |S| * (1 + 2 * max ρ₁ 0)) ≤
    ‖M‖ * (‖L‖ + |S| + max M_G 0 / Real.sqrt (max c₀ 0) +
      (max M_w0 0 * (max L_Enl 0 / (2 * Real.sqrt (max c₀ 0))) / max c₀ 0) * max M_G 0 *
        (1 + 2 * max ρ₂ 0) +
      max L_G 0 * (1 + 2 * max ρ₂ 0) + |S| * (1 + 2 * max ρ₂ 0)) := by
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg M)
    have h1 : 0 ≤ (max M_w0 0 * (max L_Enl 0 / (2 * Real.sqrt (max c₀ 0))) / max c₀ 0) *
        max M_G 0 := by positivity
    nlinarith [le_max_right L_G 0, abs_nonneg S]
  refine max_le_max hLu ?_
  have h2 : 0 ≤ (max L_G 0 / (2 * Real.sqrt (max c₀ 0)) +
      max M_G 0 * (max L_Enl 0 / (2 * Real.sqrt (max c₀ 0))) / (2 * max c₀ 0)) := by positivity
  have hmul1 := mul_le_mul_of_nonneg_left hLu
    (by positivity : 0 ≤ max M_G 0 / (2 * Real.sqrt (max c₀ 0)))
  have hmul2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hcBar h2) (le_max_right M_u1 0)
  linarith

/-- Non-negativity of `ssavDefectTrunc`. -/
theorem ssavDefectTrunc_nonneg (M : H →L[ℝ] H)
    (S ρMin c₀ M_G L_Enl L_G M_u1 M_u2 M_u3 M_w0 M_w3 : ℝ) :
    0 ≤ ssavDefectTrunc M S ρMin c₀ M_G L_Enl L_G M_u1 M_u2 M_u3 M_w0 M_w3 := by
  dsimp only [ssavDefectTrunc]
  positivity

omit [InnerProductSpace ℝ H] in
private lemma abs_savAuxVar_sub_le {Enl : H → ℝ} {C c₀ L_Enl : ℝ} {x y : H}
    (hc₀ : 0 < c₀) (hx : c₀ ≤ Enl x + C) (hy : c₀ ≤ Enl y + C)
    (hLip : |Enl x - Enl y| ≤ L_Enl * ‖x - y‖) :
    |savAuxVar Enl C x - savAuxVar Enl C y| ≤ (max L_Enl 0 / (2 * Real.sqrt c₀)) * ‖x - y‖ := by
  have hrx : Real.sqrt c₀ ≤ savAuxVar Enl C x := Real.sqrt_le_sqrt hx
  have hry : Real.sqrt c₀ ≤ savAuxVar Enl C y := Real.sqrt_le_sqrt hy
  have hrc₀_pos : 0 < Real.sqrt c₀ := Real.sqrt_pos.mpr hc₀
  have hsum_ge : 2 * Real.sqrt c₀ ≤ savAuxVar Enl C x + savAuxVar Enl C y := by linarith
  have hdiff_sq :
      (savAuxVar Enl C x - savAuxVar Enl C y) * (savAuxVar Enl C x + savAuxVar Enl C y) =
        Enl x - Enl y := by
    have hsx := sq_savAuxVar (hc₀.le.trans hx)
    have hsy := sq_savAuxVar (hc₀.le.trans hy)
    linarith [show (savAuxVar Enl C x - savAuxVar Enl C y) *
      (savAuxVar Enl C x + savAuxVar Enl C y) =
      (savAuxVar Enl C x) ^ 2 - (savAuxVar Enl C y) ^ 2 by ring]
  have habs_prod :
      |savAuxVar Enl C x - savAuxVar Enl C y| * (2 * Real.sqrt c₀) ≤ max L_Enl 0 * ‖x - y‖ := by
    calc
      |savAuxVar Enl C x - savAuxVar Enl C y| * (2 * Real.sqrt c₀)
        ≤ |savAuxVar Enl C x - savAuxVar Enl C y| *
            (savAuxVar Enl C x + savAuxVar Enl C y) :=
          mul_le_mul_of_nonneg_left hsum_ge (abs_nonneg _)
      _ = |(savAuxVar Enl C x - savAuxVar Enl C y) *
            (savAuxVar Enl C x + savAuxVar Enl C y)| := by
          have hpos_sum : 0 < savAuxVar Enl C x + savAuxVar Enl C y := by
            linarith [hrc₀_pos, hsum_ge]
          rw [abs_mul, abs_of_pos hpos_sum]
      _ = |Enl x - Enl y| := by rw [hdiff_sq]
      _ ≤ L_Enl * ‖x - y‖ := hLip
      _ ≤ max L_Enl 0 * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right (le_max_left L_Enl 0) (norm_nonneg _)
  rw [← le_div_iff₀ (by positivity : 0 < 2 * Real.sqrt c₀)] at habs_prod
  exact habs_prod.trans_eq (by ring)

private lemma norm_weighted_grad_sub_le {Enl : H → ℝ} {G : H → H} {C c₀ M_G L_Enl L_G : ℝ}
    {x y : H} (hc₀ : 0 < c₀) (hx : c₀ ≤ Enl x + C) (hy : c₀ ≤ Enl y + C)
    (hGx : ‖G x‖ ≤ M_G)
    (hEnl_lip : |Enl x - Enl y| ≤ L_Enl * ‖x - y‖)
    (hG_lip : ‖G x - G y‖ ≤ L_G * ‖x - y‖) :
    ‖(1 / (2 * savAuxVar Enl C x)) • G x - (1 / (2 * savAuxVar Enl C y)) • G y‖ ≤
      (max L_G 0 / (2 * Real.sqrt c₀) +
        M_G * (max L_Enl 0 / (2 * Real.sqrt c₀)) / (2 * c₀)) * ‖x - y‖ := by
  let rc₀ := Real.sqrt c₀
  have hrc₀_pos : 0 < rc₀ := Real.sqrt_pos.mpr hc₀
  let rx := savAuxVar Enl C x
  let ry := savAuxVar Enl C y
  have hrx_lb : rc₀ ≤ rx := Real.sqrt_le_sqrt hx
  have hry_lb : rc₀ ≤ ry := Real.sqrt_le_sqrt hy
  have hrx_pos : 0 < rx := hrc₀_pos.trans_le hrx_lb
  have hry_pos : 0 < ry := hrc₀_pos.trans_le hry_lb
  have hsplit :
      (1 / (2 * rx)) • G x - (1 / (2 * ry)) • G y =
        (1 / (2 * ry)) • (G x - G y) + ((ry - rx) / (2 * rx * ry)) • G x := by
    have hscal : 1 / (2 * rx) - 1 / (2 * ry) = (ry - rx) / (2 * rx * ry) := by
      field_simp [hrx_pos.ne', hry_pos.ne']
    calc
      (1 / (2 * rx)) • G x - (1 / (2 * ry)) • G y
        = (1 / (2 * ry)) • (G x - G y) + (1 / (2 * rx) - 1 / (2 * ry)) • G x := by module
      _ = (1 / (2 * ry)) • (G x - G y) + ((ry - rx) / (2 * rx * ry)) • G x := by rw [hscal]
  rw [hsplit]
  have hr_diff := abs_savAuxVar_sub_le hc₀ hx hy hEnl_lip
  have hprod_lb : 2 * c₀ ≤ 2 * rx * ry := by
    have hc₀_sq : c₀ = rc₀ * rc₀ := (Real.mul_self_sqrt hc₀.le).symm
    nlinarith [mul_le_mul hrx_lb hry_lb hrc₀_pos.le hrx_pos.le]
  have ht1 : ‖(1 / (2 * ry)) • (G x - G y)‖ ≤ (max L_G 0 / (2 * rc₀)) * ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hGl : ‖G x - G y‖ ≤ max L_G 0 * ‖x - y‖ :=
      hG_lip.trans (mul_le_mul_of_nonneg_right (le_max_left L_G 0) (norm_nonneg _))
    calc
      (1 / (2 * ry)) * ‖G x - G y‖
        ≤ (1 / (2 * rc₀)) * (max L_G 0 * ‖x - y‖) :=
          mul_le_mul (one_div_le_one_div_of_le (by positivity) (by linarith)) hGl
            (norm_nonneg _) (by positivity)
      _ = (max L_G 0 / (2 * rc₀)) * ‖x - y‖ := by ring
  have ht2 : ‖((ry - rx) / (2 * rx * ry)) • G x‖ ≤
      (M_G * (max L_Enl 0 / (2 * rc₀)) / (2 * c₀)) * ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 2 * rx * ry),
      abs_sub_comm]
    calc
      (|rx - ry| / (2 * rx * ry)) * ‖G x‖
        ≤ ((max L_Enl 0 / (2 * rc₀) * ‖x - y‖) / (2 * c₀)) * M_G :=
          mul_le_mul
            ((div_le_div_of_nonneg_right hr_diff (by positivity)).trans
              (div_le_div_of_nonneg_left (by positivity) (by positivity) hprod_lb))
            hGx (norm_nonneg _) (by positivity)
      _ = (M_G * (max L_Enl 0 / (2 * rc₀)) / (2 * c₀)) * ‖x - y‖ := by ring
  exact (norm_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))

private lemma norm_quad_step_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v v' v'' : ℝ → E} {t₀ t₁ dt M₂ : ℝ}
    (hdt : 0 ≤ dt) (ht₁ : t₁ = t₀ + dt)
    (hv : ∀ s ∈ Set.Icc t₀ t₁, HasDerivAt v (v' s) s)
    (hv' : ∀ s ∈ Set.Icc t₀ t₁, HasDerivAt v' (v'' s) s)
    (hM₂ : ∀ s ∈ Set.Icc t₀ t₁, ‖v'' s‖ ≤ M₂) :
    ‖(v t₁ - v t₀) - dt • v' t₁‖ ≤ (1 / 2) * M₂ * dt ^ 2 := by
  let φ : ℝ → E := fun s ↦ v (t₁ - s) - v t₁ + s • v' t₁
  let B : ℝ → ℝ := fun s ↦ (1 / 2) * M₂ * s ^ 2
  have hφ_deriv : ∀ s ∈ Set.Icc 0 dt, HasDerivAt φ (-v' (t₁ - s) + v' t₁) s := fun s hs ↦ by
    have hmem : t₁ - s ∈ Set.Icc t₀ t₁ := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hlin : HasDerivAt (fun τ : ℝ ↦ t₁ - τ) (-1) s :=
      ((hasDerivAt_const s t₁).sub (hasDerivAt_id s)).congr_deriv (by ring)
    have hd1 : HasDerivAt (fun τ ↦ v (t₁ - τ)) (-v' (t₁ - s)) s :=
      ((hv (t₁ - s) hmem).scomp s hlin).congr_deriv (by simp)
    have hd2 : HasDerivAt (fun τ : ℝ ↦ τ • v' t₁) (v' t₁) s :=
      ((hasDerivAt_id s).smul_const (v' t₁)).congr_deriv (one_smul ℝ _)
    exact (hd1.sub_const (v t₁)).add hd2
  have hφ'_bound : ∀ s ∈ Set.Ico 0 dt, ‖-v' (t₁ - s) + v' t₁‖ ≤ M₂ * s := fun s hs ↦ by
    have hsub : ∀ τ ∈ Set.Icc (t₁ - s) t₁,
        HasDerivWithinAt v' (v'' τ) (Set.Icc (t₁ - s) t₁) τ := fun τ hτ ↦
      (hv' τ ⟨by linarith [hτ.1, hs.2.le], hτ.2⟩).hasDerivWithinAt
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hsub
      (fun τ hτ ↦ hM₂ τ ⟨by linarith [hτ.1, hs.2.le], hτ.2.le⟩) t₁ ⟨by linarith [hs.1], le_rfl⟩
    have heq_sub : -v' (t₁ - s) + v' t₁ = v' t₁ - v' (t₁ - s) := by abel
    rw [heq_sub]
    exact hmvt.trans_eq (by ring)
  have hB_deriv : ∀ s : ℝ, HasDerivAt B (M₂ * s) s := fun s ↦
    (((hasDerivAt_pow 2 s).const_mul ((1 / 2) * M₂)).congr_deriv (by ring))
  have hbound : ‖φ dt‖ ≤ B dt :=
    image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f := φ) (f' := fun s ↦ -v' (t₁ - s) + v' t₁) (B := B) (B' := fun s ↦ M₂ * s)
      (a := 0) (b := dt)
      (fun s hs ↦ (hφ_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hφ_deriv s (Set.Ico_subset_Icc_self hs)).hasDerivWithinAt)
      (by simp [φ, B]) hB_deriv hφ'_bound ⟨hdt, le_rfl⟩
  have hφ_dt : φ dt = -((v t₁ - v t₀) - dt • v' t₁) := by
    dsimp only [φ]
    have ht_eq : t₁ - dt = t₀ := by linarith
    rw [ht_eq]
    module
  rw [hφ_dt, norm_neg] at hbound
  exact hbound

/-- **One-Step Coupled SSAV--$\mathrm{vBDF}2$ Error Defect Estimate**: along a smooth exact
gradient-flow trajectory `u` on `[0, T]` with `w = savAuxVar Enl C ∘ u`, `0 < c₀ ≤ Enl v + C`,
`‖G v‖ ≤ M_G`, and Lipschitz `Enl, G`, any `IsSSAVvBDF2Step` with `0 < ρMin ≤ ρ ≤ ρMax` and
`0 < dt` satisfies the coupled three-level defect inequality
`‖vBDF2Coeff0 ρ • eNext + vBDF2Coeff1 ρ • eCurr + vBDF2Coeff2 ρ • ePrev‖ ≤
dt * ssavDefectLip ... * (‖eNext‖ + ‖eCurr‖ + ‖ePrev‖) + ssavDefectTrunc ... * dt ^ 3`
with explicit constants `ssavDefectLip ≥ 0` and `ssavDefectTrunc ≥ 0` completely independent of
`dt` and the mesh! -/
theorem norm_ssavvBDF2_defect_le
    {M L : H →L[ℝ] H} {Enl : H → ℝ} {G : H → H}
    {u u' u'' u''' : ℝ → H} {w w' w'' w''' : ℝ → ℝ}
    {C S T ρMin ρMax c₀ M_G L_Enl L_G M_u1 M_u2 M_u3 M_w0 M_w3 : ℝ}
    {tPrev tCurr tNext dtPrev dt ρ : ℝ}
    {uCurr uPrev uNext : H} {wCurr wPrev wNext : ℝ}
    (hdtPrev : 0 < dtPrev) (hdt : 0 < dt)
    (htPrev0 : 0 ≤ tPrev) (htCurr : tCurr = tPrev + dtPrev) (htNext : tNext = tCurr + dt)
    (htNextT : tNext ≤ T)
    (hρ : ρ = dt / dtPrev) (hρMin_pos : 0 < ρMin) (hρ_mem : ρ ∈ Set.Icc ρMin ρMax)
    (hc₀ : 0 < c₀) (hEnl_lb : ∀ v : H, c₀ ≤ Enl v + C)
    (hG_bd : ∀ v : H, ‖G v‖ ≤ M_G)
    (hEnl_lip : ∀ x y : H, |Enl x - Enl y| ≤ L_Enl * ‖x - y‖)
    (hG_lip : ∀ x y : H, ‖G x - G y‖ ≤ L_G * ‖x - y‖)
    (hu : ∀ s ∈ Set.Icc 0 T, HasDerivAt u (u' s) s)
    (hu' : ∀ s ∈ Set.Icc 0 T, HasDerivAt u' (u'' s) s)
    (hu'' : ∀ s ∈ Set.Icc 0 T, HasDerivAt u'' (u''' s) s)
    (hode : ∀ s ∈ Set.Icc 0 T, u' s = M (chemPotential L G (u s)))
    (hw_eq : ∀ s ∈ Set.Icc 0 T, w s = savAuxVar Enl C (u s))
    (hw : ∀ s ∈ Set.Icc 0 T, HasDerivAt w (w' s) s)
    (hw' : ∀ s ∈ Set.Icc 0 T, HasDerivAt w' (w'' s) s)
    (hw'' : ∀ s ∈ Set.Icc 0 T, HasDerivAt w'' (w''' s) s)
    (hw_ode : ∀ s ∈ Set.Icc 0 T,
      w' s = (1 / (2 * savAuxVar Enl C (u s))) * inner ℝ (G (u s)) (u' s))
    (hu1_bd : ∀ s ∈ Set.Icc 0 T, ‖u' s‖ ≤ M_u1)
    (hu2_bd : ∀ s ∈ Set.Icc 0 T, ‖u'' s‖ ≤ M_u2)
    (hu3_bd : ∀ s ∈ Set.Icc 0 T, ‖u''' s‖ ≤ M_u3)
    (hw0_bd : ∀ s ∈ Set.Icc 0 T, |w s| ≤ M_w0)
    (hw3_bd : ∀ s ∈ Set.Icc 0 T, |w''' s| ≤ M_w3)
    (hstep : IsSSAVvBDF2Step M L Enl G C S dt ρ uCurr uPrev wCurr wPrev uNext wNext) :
    let eNext : H × ℝ := (uNext - u tNext, wNext - w tNext)
    let eCurr : H × ℝ := (uCurr - u tCurr, wCurr - w tCurr)
    let ePrev : H × ℝ := (uPrev - u tPrev, wPrev - w tPrev)
    ‖vBDF2Coeff0 ρ • eNext + vBDF2Coeff1 ρ • eCurr + vBDF2Coeff2 ρ • ePrev‖ ≤
      dt * ssavDefectLip M L S ρMax c₀ M_G L_Enl L_G M_u1 M_w0 *
          (‖eNext‖ + ‖eCurr‖ + ‖ePrev‖) +
        ssavDefectTrunc M S ρMin c₀ M_G L_Enl L_G M_u1 M_u2 M_u3 M_w0 M_w3 * dt ^ 3 := by
  intro eNext eCurr ePrev
  have hρ_pos : 0 < ρ := hρMin_pos.trans_le hρ_mem.1
  have hρMax_pos : 0 < ρMax := hρ_pos.trans_le hρ_mem.2
  have hsub_Icc : Set.Icc tPrev tNext ⊆ Set.Icc 0 T := fun s hs ↦
    ⟨htPrev0.trans hs.1, hs.2.trans htNextT⟩
  have htNext_mem : tNext ∈ Set.Icc 0 T := hsub_Icc ⟨by linarith, le_rfl⟩
  have hc₀_max : max c₀ 0 = c₀ := max_eq_left hc₀.le
  have hρMin_max : max ρMin 0 = ρMin := max_eq_left hρMin_pos.le
  have hρMax_max : max ρMax 0 = ρMax := max_eq_left hρMax_pos.le
  have hMG_nn : 0 ≤ M_G := (norm_nonneg _).trans (hG_bd 0)
  have hMG_max : max M_G 0 = M_G := max_eq_left hMG_nn
  have hMu1_nn : 0 ≤ M_u1 := (norm_nonneg _).trans (hu1_bd tNext htNext_mem)
  have hMu1_max : max M_u1 0 = M_u1 := max_eq_left hMu1_nn
  have hMu2_nn : 0 ≤ M_u2 := (norm_nonneg _).trans (hu2_bd tNext htNext_mem)
  have hMu2_max : max M_u2 0 = M_u2 := max_eq_left hMu2_nn
  have hMu3_nn : 0 ≤ M_u3 := (norm_nonneg _).trans (hu3_bd tNext htNext_mem)
  have hMu3_max : max M_u3 0 = M_u3 := max_eq_left hMu3_nn
  have hMw0_nn : 0 ≤ M_w0 := (abs_nonneg _).trans (hw0_bd tNext htNext_mem)
  have hMw0_max : max M_w0 0 = M_w0 := max_eq_left hMw0_nn
  have hMw3_nn : 0 ≤ M_w3 := (abs_nonneg _).trans (hw3_bd tNext htNext_mem)
  have hMw3_max : max M_w3 0 = M_w3 := max_eq_left hMw3_nn
  let rc₀ := Real.sqrt c₀
  have hrc₀_pos : 0 < rc₀ := Real.sqrt_pos.mpr hc₀
  let cBar := 1 + 2 * ρMax
  let L_Enl' := max L_Enl 0
  let L_G' := max L_G 0
  let L_r := L_Enl' / (2 * rc₀)
  let euNext := uNext - u tNext
  let euCurr := uCurr - u tCurr
  let euPrev := uPrev - u tPrev
  let ewNext := wNext - w tNext
  let ewCurr := wCurr - w tCurr
  let ewPrev := wPrev - w tPrev
  let E_sum := ‖eNext‖ + ‖eCurr‖ + ‖ePrev‖
  have heuNext : ‖euNext‖ ≤ ‖eNext‖ := le_max_left _ _
  have hewNext : |ewNext| ≤ ‖eNext‖ := le_max_right _ _
  have heuCurr : ‖euCurr‖ ≤ ‖eCurr‖ := le_max_left _ _
  have heuPrev : ‖euPrev‖ ≤ ‖ePrev‖ := le_max_left _ _
  have heuNext_sum : ‖euNext‖ ≤ E_sum :=
    heuNext.trans (by dsimp only [E_sum]; linarith [norm_nonneg eCurr, norm_nonneg ePrev])
  have hewNext_sum : |ewNext| ≤ E_sum :=
    hewNext.trans (by dsimp only [E_sum]; linarith [norm_nonneg eCurr, norm_nonneg ePrev])
  -- Extrapolation decomposition: uBar - u tNext = eBar + ηBar
  let uBar := vBDF2Extrap ρ uCurr uPrev
  let uExBar := vBDF2Extrap ρ (u tCurr) (u tPrev)
  let eBar := vBDF2Extrap ρ euCurr euPrev
  let ηBar := uExBar - u tNext
  have huBar_sub : uBar - u tNext = eBar + ηBar := by
    dsimp only [uBar, uExBar, eBar, ηBar, euCurr, euPrev]
    rw [vBDF2Extrap_def, vBDF2Extrap_def, vBDF2Extrap_def]
    module
  have heBar_le : ‖eBar‖ ≤ cBar * E_sum := by
    rw [show eBar = (1 + ρ) • euCurr - ρ • euPrev from rfl]
    calc
      ‖(1 + ρ) • euCurr - ρ • euPrev‖
        ≤ ‖(1 + ρ) • euCurr‖ + ‖ρ • euPrev‖ := norm_sub_le _ _
      _ = (1 + ρ) * ‖euCurr‖ + ρ * ‖euPrev‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos (by linarith), abs_of_pos hρ_pos]
      _ ≤ (1 + ρMax) * ‖eCurr‖ + ρMax * ‖ePrev‖ := by
          have h1 : 1 + ρ ≤ 1 + ρMax := by linarith [hρ_mem.2]
          exact add_le_add
            (mul_le_mul h1 heuCurr (norm_nonneg _) (by positivity))
            (mul_le_mul hρ_mem.2 heuPrev (norm_nonneg _) hρMax_pos.le)
      _ ≤ (1 + 2 * ρMax) * (‖eNext‖ + ‖eCurr‖ + ‖ePrev‖) := by
          nlinarith [norm_nonneg eNext, norm_nonneg eCurr, norm_nonneg ePrev]
  have hηBar_le : ‖ηBar‖ ≤ ((1 + ρMin⁻¹) / 2) * M_u2 * dt ^ 2 := by
    have h := norm_vBDF2Extrap_sub_le_of_rhoMin hdtPrev hdt htCurr htNext hρ hρMin_pos hρ_mem.1
      (fun s hs ↦ hu s (hsub_Icc hs)) (fun s hs ↦ hu' s (hsub_Icc hs))
      (fun s hs ↦ hu2_bd s (hsub_Icc hs))
    exact h.trans_eq (by ring)
  have huBar_norm : ‖uBar - u tNext‖ ≤ cBar * E_sum + ((1 + ρMin⁻¹) / 2) * M_u2 * dt ^ 2 := by
    rw [huBar_sub]
    exact (norm_add_le _ _).trans (add_le_add heBar_le hηBar_le)
  -- Bounds on savAuxVar and ssavRatio - 1
  let rBar := savAuxVar Enl C uBar
  let rExact := savAuxVar Enl C (u tNext)
  have hrBar_lb : rc₀ ≤ rBar := Real.sqrt_le_sqrt (hEnl_lb uBar)
  have hrExact_lb : rc₀ ≤ rExact := Real.sqrt_le_sqrt (hEnl_lb (u tNext))
  have hrBar_pos : 0 < rBar := hrc₀_pos.trans_le hrBar_lb
  have hrExact_pos : 0 < rExact := hrc₀_pos.trans_le hrExact_lb
  have hr_diff : |rBar - rExact| ≤ L_r * ‖uBar - u tNext‖ :=
    abs_savAuxVar_sub_le hc₀ (hEnl_lb uBar) (hEnl_lb (u tNext)) (hEnl_lip uBar (u tNext))
  have hw_tNext : w tNext = rExact := hw_eq tNext htNext_mem
  have hq_sub_one :
      |ssavRatio Enl C uBar wNext - 1| ≤
        |ewNext| / rc₀ + (M_w0 * L_r / c₀) * ‖uBar - u tNext‖ := by
    have hq_id : ssavRatio Enl C uBar wNext - 1 =
        ewNext / rBar + w tNext * (rExact - rBar) / (rBar * rExact) := by
      rw [ssavRatio_def]
      change wNext / rBar - 1 =
        (wNext - w tNext) / rBar + w tNext * (rExact - rBar) / (rBar * rExact)
      rw [hw_tNext]
      have h1 : rBar ≠ 0 := hrBar_pos.ne'
      have h2 : rExact ≠ 0 := hrExact_pos.ne'
      field_simp [h1, h2]
      ring
    rw [hq_id]
    have hprod_lb : c₀ ≤ rBar * rExact := by
      calc
        c₀ = rc₀ * rc₀ := (Real.mul_self_sqrt hc₀.le).symm
        _ ≤ rBar * rExact := mul_le_mul hrBar_lb hrExact_lb hrc₀_pos.le hrBar_pos.le
    have hterm1 : |ewNext / rBar| ≤ |ewNext| / rc₀ := by
      rw [abs_div, abs_of_pos hrBar_pos]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hrc₀_pos hrBar_lb
    have hterm2 : |w tNext * (rExact - rBar) / (rBar * rExact)| ≤
        (M_w0 * L_r / c₀) * ‖uBar - u tNext‖ := by
      rw [abs_div, abs_mul, abs_of_pos (mul_pos hrBar_pos hrExact_pos), abs_sub_comm]
      calc
        |w tNext| * |rBar - rExact| / (rBar * rExact)
          ≤ (M_w0 * (L_r * ‖uBar - u tNext‖)) / (rBar * rExact) :=
            div_le_div_of_nonneg_right
              (mul_le_mul (hw0_bd tNext htNext_mem) hr_diff (abs_nonneg _) hMw0_nn)
              (by positivity)
        _ ≤ (M_w0 * (L_r * ‖uBar - u tNext‖)) / c₀ :=
            div_le_div_of_nonneg_left (by positivity) hc₀ hprod_lb
        _ = (M_w0 * L_r / c₀) * ‖uBar - u tNext‖ := by ring
    exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
  -- Chemical potential difference μ̃^{n+1} - μ(u(t_{n+1}))
  let μDisc := ssavChemPotential L Enl G C S uNext uBar wNext
  let μEx := chemPotential L G (u tNext)
  have hμ_diff :
      ‖μDisc - μEx‖ ≤
        (‖L‖ + |S|) * ‖euNext‖ + M_G * |ssavRatio Enl C uBar wNext - 1| +
          (L_G' + |S|) * ‖uBar - u tNext‖ := by
    have hμ_id : μDisc - μEx =
        L euNext + S • euNext + (ssavRatio Enl C uBar wNext - 1) • G uBar +
          (G uBar - G (u tNext)) - S • (uBar - u tNext) := by
      dsimp only [μDisc, μEx, euNext]
      rw [ssavChemPotential_def, chemPotential_def, map_sub]
      module
    rw [hμ_id]
    have h1 : ‖L euNext + S • euNext‖ ≤ (‖L‖ + |S|) * ‖euNext‖ := by
      calc
        ‖L euNext + S • euNext‖ ≤ ‖L euNext‖ + ‖S • euNext‖ := norm_add_le _ _
        _ ≤ ‖L‖ * ‖euNext‖ + |S| * ‖euNext‖ := by
            rw [norm_smul, Real.norm_eq_abs]
            exact add_le_add (L.le_opNorm euNext) le_rfl
        _ = (‖L‖ + |S|) * ‖euNext‖ := by ring
    have h2 : ‖(ssavRatio Enl C uBar wNext - 1) • G uBar‖ ≤
        M_G * |ssavRatio Enl C uBar wNext - 1| := by
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (hG_bd uBar) (abs_nonneg _)
    have h3 : ‖G uBar - G (u tNext)‖ ≤ L_G' * ‖uBar - u tNext‖ :=
      (hG_lip uBar (u tNext)).trans
        (mul_le_mul_of_nonneg_right (le_max_left L_G 0) (norm_nonneg _))
    have h4 : ‖S • (uBar - u tNext)‖ = |S| * ‖uBar - u tNext‖ := by
      rw [norm_smul, Real.norm_eq_abs]
    calc
      ‖L euNext + S • euNext + (ssavRatio Enl C uBar wNext - 1) • G uBar +
          (G uBar - G (u tNext)) - S • (uBar - u tNext)‖
        ≤ ‖L euNext + S • euNext + (ssavRatio Enl C uBar wNext - 1) • G uBar +
            (G uBar - G (u tNext))‖ + ‖S • (uBar - u tNext)‖ := norm_sub_le _ _
      _ ≤ ‖L euNext + S • euNext + (ssavRatio Enl C uBar wNext - 1) • G uBar‖ +
            ‖G uBar - G (u tNext)‖ + ‖S • (uBar - u tNext)‖ := by
            linarith [norm_add_le
              (L euNext + S • euNext + (ssavRatio Enl C uBar wNext - 1) • G uBar)
              (G uBar - G (u tNext))]
      _ ≤ ‖L euNext + S • euNext‖ + ‖(ssavRatio Enl C uBar wNext - 1) • G uBar‖ +
            ‖G uBar - G (u tNext)‖ + ‖S • (uBar - u tNext)‖ := by
            linarith [norm_add_le (L euNext + S • euNext)
              ((ssavRatio Enl C uBar wNext - 1) • G uBar)]
      _ ≤ (‖L‖ + |S|) * ‖euNext‖ + M_G * |ssavRatio Enl C uBar wNext - 1| +
            (L_G' + |S|) * ‖uBar - u tNext‖ := by linarith [h1, h2, h3, h4]
  let L_u := ‖M‖ * (‖L‖ + |S| + M_G / rc₀ + (M_w0 * L_r / c₀) * M_G * cBar +
      L_G' * cBar + |S| * cBar)
  let K_u := ((1 + ρMin⁻¹) / 6) * M_u3 +
      ((1 + ρMin⁻¹) / 2) * M_u2 * (‖M‖ * ((M_w0 * L_r / c₀) * M_G + L_G' + |S|))
  let L_w := (M_G / (2 * rc₀)) * L_u +
      (L_G' / (2 * rc₀) + M_G * L_r / (2 * c₀)) * cBar * M_u1
  let K_w := ((1 + ρMin⁻¹) / 6) * M_w3 +
      (M_G / (2 * rc₀)) * (K_u + ((1 + ρMin⁻¹) / 6) * M_u3) +
      ((1 + ρMin⁻¹) / 2) * M_u2 *
        (L_G' / (2 * rc₀) + M_G * L_r / (2 * c₀)) * M_u1
  -- 1. Bound the u-defect
  let D_u := vBDF2Coeff0 ρ • euNext + vBDF2Coeff1 ρ • euCurr + vBDF2Coeff2 ρ • euPrev
  let τ_u := (vBDF2Coeff0 ρ • u tNext + vBDF2Coeff1 ρ • u tCurr + vBDF2Coeff2 ρ • u tPrev) -
    dt • u' tNext
  have hτ_u : ‖τ_u‖ ≤ ((1 + ρMin⁻¹) / 6) * M_u3 * dt ^ 3 :=
    norm_vBDF2_truncation_le hdtPrev hdt htCurr htNext hρ hρMin_pos hρ_mem.1
      (fun s hs ↦ hu s (hsub_Icc hs)) (fun s hs ↦ hu' s (hsub_Icc hs))
      (fun s hs ↦ hu'' s (hsub_Icc hs)) (fun s hs ↦ hu3_bd s (hsub_Icc hs))
  have hDu_bound : ‖D_u‖ ≤ dt * L_u * E_sum + K_u * dt ^ 3 := by
    have hu_step_smul :
        vBDF2Coeff0 ρ • uNext + vBDF2Coeff1 ρ • uCurr + vBDF2Coeff2 ρ • uPrev = dt • M μDisc :=
      (smul_vBDF2Diff_of_ne_zero hdt.ne' ρ uNext uCurr uPrev).symm.trans
        (congrArg (dt • ·) hstep.1)
    have hDu_id : D_u = dt • M (μDisc - μEx) - τ_u := by
      dsimp only [D_u, τ_u, euNext, euCurr, euPrev, μEx]
      rw [hode tNext htNext_mem]
      have hlin : vBDF2Coeff0 ρ • (uNext - u tNext) + vBDF2Coeff1 ρ • (uCurr - u tCurr) +
          vBDF2Coeff2 ρ • (uPrev - u tPrev) =
          (vBDF2Coeff0 ρ • uNext + vBDF2Coeff1 ρ • uCurr + vBDF2Coeff2 ρ • uPrev) -
            (vBDF2Coeff0 ρ • u tNext + vBDF2Coeff1 ρ • u tCurr + vBDF2Coeff2 ρ • u tPrev) := by
        module
      rw [hlin, hu_step_smul, map_sub]
      module
    have hμ_comb :
        ‖μDisc - μEx‖ ≤
          (‖L‖ + |S| + M_G / rc₀ + (M_w0 * L_r / c₀) * M_G * cBar +
              L_G' * cBar + |S| * cBar) * E_sum +
            (((1 + ρMin⁻¹) / 2) * M_u2 *
              ((M_w0 * L_r / c₀) * M_G + L_G' + |S|)) * dt ^ 2 := by
      have hq_mul := mul_le_mul_of_nonneg_left hq_sub_one hMG_nn
      have hcoeff_nn : 0 ≤ (M_w0 * L_r / c₀) * M_G + L_G' + |S| := by positivity
      have huBar_mul := mul_le_mul_of_nonneg_left huBar_norm hcoeff_nn
      calc
        ‖μDisc - μEx‖
          ≤ (‖L‖ + |S|) * ‖euNext‖ +
              M_G * (|ewNext| / rc₀ + (M_w0 * L_r / c₀) * ‖uBar - u tNext‖) +
              (L_G' + |S|) * ‖uBar - u tNext‖ := by linarith [hμ_diff, hq_mul]
        _ = (‖L‖ + |S|) * ‖euNext‖ + (M_G / rc₀) * |ewNext| +
              ((M_w0 * L_r / c₀) * M_G + L_G' + |S|) * ‖uBar - u tNext‖ := by ring
        _ ≤ (‖L‖ + |S|) * E_sum + (M_G / rc₀) * E_sum +
              ((M_w0 * L_r / c₀) * M_G + L_G' + |S|) *
                (cBar * E_sum + ((1 + ρMin⁻¹) / 2) * M_u2 * dt ^ 2) := by
            have ha1 : (‖L‖ + |S|) * ‖euNext‖ ≤ (‖L‖ + |S|) * E_sum :=
              mul_le_mul_of_nonneg_left heuNext_sum (by positivity)
            have ha2 : (M_G / rc₀) * |ewNext| ≤ (M_G / rc₀) * E_sum :=
              mul_le_mul_of_nonneg_left hewNext_sum (by positivity)
            linarith [huBar_mul]
        _ = (‖L‖ + |S| + M_G / rc₀ + (M_w0 * L_r / c₀) * M_G * cBar +
              L_G' * cBar + |S| * cBar) * E_sum +
            (((1 + ρMin⁻¹) / 2) * M_u2 *
              ((M_w0 * L_r / c₀) * M_G + L_G' + |S|)) * dt ^ 2 := by ring
    have hMμ_le : ‖dt • M (μDisc - μEx)‖ ≤
        dt * L_u * E_sum +
          (((1 + ρMin⁻¹) / 2) * M_u2 *
            (‖M‖ * ((M_w0 * L_r / c₀) * M_G + L_G' + |S|))) * dt ^ 3 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hdt]
      have h1 : ‖M (μDisc - μEx)‖ ≤ ‖M‖ * ‖μDisc - μEx‖ := M.le_opNorm _
      have h2 := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hμ_comb
        (norm_nonneg M))) hdt.le
      exact h2.trans_eq (by dsimp only [L_u]; ring)
    rw [hDu_id]
    calc
      ‖dt • M (μDisc - μEx) - τ_u‖
        ≤ ‖dt • M (μDisc - μEx)‖ + ‖τ_u‖ := norm_sub_le _ _
      _ ≤ dt * L_u * E_sum + K_u * dt ^ 3 := by
          dsimp only [K_u]
          linarith [hMμ_le, hτ_u]
  -- 2. Bound the scalar w-defect
  let D_w : ℝ := vBDF2Coeff0 ρ * ewNext + vBDF2Coeff1 ρ * ewCurr + vBDF2Coeff2 ρ * ewPrev
  have hDw_bound : |D_w| ≤ dt * L_w * E_sum + K_w * dt ^ 3 := by
    let τ_w : ℝ := (vBDF2Coeff0 ρ * w tNext + vBDF2Coeff1 ρ * w tCurr +
      vBDF2Coeff2 ρ * w tPrev) - dt * w' tNext
    have hτ_w : |τ_w| ≤ ((1 + ρMin⁻¹) / 6) * M_w3 * dt ^ 3 := by
      have h := norm_vBDF2_truncation_le (E := ℝ) hdtPrev hdt htCurr htNext hρ hρMin_pos hρ_mem.1
        (fun s hs ↦ hw s (hsub_Icc hs)) (fun s hs ↦ hw' s (hsub_Icc hs))
        (fun s hs ↦ hw'' s (hsub_Icc hs))
        (fun s hs ↦ by rw [Real.norm_eq_abs]; exact hw3_bd s (hsub_Icc hs))
      simpa [Real.norm_eq_abs, smul_eq_mul, τ_w] using h
    have hw_step_mul :
        vBDF2Coeff0 ρ * wNext + vBDF2Coeff1 ρ * wCurr + vBDF2Coeff2 ρ * wPrev =
          (1 / (2 * rBar)) * inner ℝ (G uBar)
            (vBDF2Coeff0 ρ • uNext + vBDF2Coeff1 ρ • uCurr + vBDF2Coeff2 ρ • uPrev) := by
      have hs := smul_vBDF2Diff_of_ne_zero (E := ℝ) hdt.ne' ρ wNext wCurr wPrev
      simp only [smul_eq_mul] at hs
      have hu_s := smul_vBDF2Diff_of_ne_zero hdt.ne' ρ uNext uCurr uPrev
      calc
        vBDF2Coeff0 ρ * wNext + vBDF2Coeff1 ρ * wCurr + vBDF2Coeff2 ρ * wPrev
          = dt * vBDF2Diff dt ρ wNext wCurr wPrev := hs.symm
        _ = dt * ((1 / (2 * rBar)) * inner ℝ (G uBar) (vBDF2Diff dt ρ uNext uCurr uPrev)) := by
            rw [hstep.2]
        _ = (1 / (2 * rBar)) * inner ℝ (G uBar) (dt • vBDF2Diff dt ρ uNext uCurr uPrev) := by
            rw [inner_smul_right]; ring
        _ = (1 / (2 * rBar)) * inner ℝ (G uBar)
              (vBDF2Coeff0 ρ • uNext + vBDF2Coeff1 ρ • uCurr + vBDF2Coeff2 ρ • uPrev) := by
            rw [hu_s]
    have hu_comb_decomp :
        vBDF2Coeff0 ρ • uNext + vBDF2Coeff1 ρ • uCurr + vBDF2Coeff2 ρ • uPrev =
          D_u + τ_u + dt • u' tNext := by
      dsimp only [D_u, τ_u, euNext, euCurr, euPrev]
      module
    have hDw_id :
        D_w = (1 / (2 * rBar)) * inner ℝ (G uBar) (D_u + τ_u) +
          dt * inner ℝ
            ((1 / (2 * rBar)) • G uBar - (1 / (2 * rExact)) • G (u tNext)) (u' tNext) - τ_w := by
      have hw_ode_t : dt * w' tNext =
          dt * inner ℝ ((1 / (2 * rExact)) • G (u tNext)) (u' tNext) := by
        change dt * w' tNext = dt * inner ℝ ((1 / (2 * savAuxVar Enl C (u tNext))) • G (u tNext))
          (u' tNext)
        rw [hw_ode tNext htNext_mem, inner_smul_left, RCLike.conj_to_real]
      have h1 : D_w =
          (vBDF2Coeff0 ρ * wNext + vBDF2Coeff1 ρ * wCurr + vBDF2Coeff2 ρ * wPrev) -
            dt * w' tNext - τ_w := by
        dsimp only [D_w, τ_w, ewNext, ewCurr, ewPrev]
        ring
      rw [h1, hw_step_mul, hu_comb_decomp, hw_ode_t]
      rw [show D_u + τ_u + dt • u' tNext = (D_u + τ_u) + dt • u' tNext by abel]
      rw [inner_add_right, inner_smul_right, inner_sub_left, inner_smul_left, inner_smul_left,
        RCLike.conj_to_real, RCLike.conj_to_real]
      ring
    have ht1 :
        |(1 / (2 * rBar)) * inner ℝ (G uBar) (D_u + τ_u)| ≤
          (M_G / (2 * rc₀)) * (dt * L_u * E_sum +
            (K_u + ((1 + ρMin⁻¹) / 6) * M_u3) * dt ^ 3) := by
      rw [abs_mul, abs_of_pos (by positivity)]
      calc
        (1 / (2 * rBar)) * |inner ℝ (G uBar) (D_u + τ_u)|
          ≤ (1 / (2 * rc₀)) * (‖G uBar‖ * ‖D_u + τ_u‖) :=
            mul_le_mul (one_div_le_one_div_of_le (by positivity) (by linarith))
              (abs_real_inner_le_norm _ _) (abs_nonneg _) (by positivity)
        _ ≤ (1 / (2 * rc₀)) * (M_G * (‖D_u‖ + ‖τ_u‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (hG_bd uBar) (norm_add_le _ _) (norm_nonneg _) hMG_nn) (by positivity)
        _ ≤ (1 / (2 * rc₀)) * (M_G * ((dt * L_u * E_sum + K_u * dt ^ 3) +
              ((1 + ρMin⁻¹) / 6) * M_u3 * dt ^ 3)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (add_le_add hDu_bound hτ_u) hMG_nn) (by positivity)
        _ = (M_G / (2 * rc₀)) * (dt * L_u * E_sum +
              (K_u + ((1 + ρMin⁻¹) / 6) * M_u3) * dt ^ 3) := by ring
    have ht2 :
        |dt * inner ℝ
            ((1 / (2 * rBar)) • G uBar - (1 / (2 * rExact)) • G (u tNext)) (u' tNext)| ≤
          dt * ((L_G' / (2 * rc₀) + M_G * L_r / (2 * c₀)) * cBar * M_u1) * E_sum +
            (((1 + ρMin⁻¹) / 2) * M_u2 *
              (L_G' / (2 * rc₀) + M_G * L_r / (2 * c₀)) * M_u1) * dt ^ 3 := by
      rw [abs_mul, abs_of_pos hdt]
      have hwg := norm_weighted_grad_sub_le hc₀ (hEnl_lb uBar) (hEnl_lb (u tNext))
        (hG_bd uBar) (hEnl_lip uBar (u tNext)) (hG_lip uBar (u tNext))
      have hin :
          |inner ℝ ((1 / (2 * rBar)) • G uBar - (1 / (2 * rExact)) • G (u tNext)) (u' tNext)| ≤
            ((L_G' / (2 * rc₀) + M_G * L_r / (2 * c₀)) * M_u1) * ‖uBar - u tNext‖ := by
        calc
          |inner ℝ ((1 / (2 * rBar)) • G uBar - (1 / (2 * rExact)) • G (u tNext)) (u' tNext)|
            ≤ ‖(1 / (2 * rBar)) • G uBar - (1 / (2 * rExact)) • G (u tNext)‖ * ‖u' tNext‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ ((L_G' / (2 * rc₀) + M_G * L_r / (2 * c₀)) * ‖uBar - u tNext‖) * M_u1 :=
              mul_le_mul hwg (hu1_bd tNext htNext_mem) (norm_nonneg _) (by positivity)
          _ = ((L_G' / (2 * rc₀) + M_G * L_r / (2 * c₀)) * M_u1) * ‖uBar - u tNext‖ := by ring
      have hcomb_in :
          |inner ℝ ((1 / (2 * rBar)) • G uBar - (1 / (2 * rExact)) • G (u tNext)) (u' tNext)| ≤
            ((L_G' / (2 * rc₀) + M_G * L_r / (2 * c₀)) * cBar * M_u1) * E_sum +
              (((1 + ρMin⁻¹) / 2) * M_u2 *
                (L_G' / (2 * rc₀) + M_G * L_r / (2 * c₀)) * M_u1) * dt ^ 2 :=
        (hin.trans (mul_le_mul_of_nonneg_left huBar_norm (by positivity))).trans_eq (by ring)
      exact (mul_le_mul_of_nonneg_left hcomb_in hdt.le).trans_eq (by ring)
    rw [hDw_id]
    have habs3 :
        |(1 / (2 * rBar)) * inner ℝ (G uBar) (D_u + τ_u) +
            dt * inner ℝ
              ((1 / (2 * rBar)) • G uBar - (1 / (2 * rExact)) • G (u tNext)) (u' tNext) - τ_w| ≤
          |(1 / (2 * rBar)) * inner ℝ (G uBar) (D_u + τ_u)| +
            |dt * inner ℝ
              ((1 / (2 * rBar)) • G uBar - (1 / (2 * rExact)) • G (u tNext)) (u' tNext)| +
            |τ_w| := by
      have ha := abs_sub_le
        ((1 / (2 * rBar)) * inner ℝ (G uBar) (D_u + τ_u) +
          dt * inner ℝ
            ((1 / (2 * rBar)) • G uBar - (1 / (2 * rExact)) • G (u tNext)) (u' tNext)) 0 τ_w
      have hb := abs_add_le
        ((1 / (2 * rBar)) * inner ℝ (G uBar) (D_u + τ_u))
        (dt * inner ℝ
          ((1 / (2 * rBar)) • G uBar - (1 / (2 * rExact)) • G (u tNext)) (u' tNext))
      simp only [sub_zero, zero_sub, abs_neg] at ha
      linarith
    dsimp only [L_w, K_w]
    linarith [habs3, ht1, ht2, hτ_w]
  -- 3. Combine D_u and D_w in the sup product norm on H × ℝ
  have hLip_eq : ssavDefectLip M L S ρMax c₀ M_G L_Enl L_G M_u1 M_w0 = max L_u L_w := by
    simp only [ssavDefectLip, hc₀_max, hρMax_max, hMG_max, hMu1_max, hMw0_max, rc₀, cBar, L_r,
      L_Enl', L_G', L_u, L_w]
  have hTrunc_eq :
      ssavDefectTrunc M S ρMin c₀ M_G L_Enl L_G M_u1 M_u2 M_u3 M_w0 M_w3 = max K_u K_w := by
    simp only [ssavDefectTrunc, hc₀_max, hρMin_max, hMG_max, hMu1_max, hMu2_max, hMu3_max,
      hMw0_max, hMw3_max, rc₀, L_r, L_Enl', L_G', K_u, K_w]
  have hprod_eq :
      vBDF2Coeff0 ρ • eNext + vBDF2Coeff1 ρ • eCurr + vBDF2Coeff2 ρ • ePrev = (D_u, D_w) :=
    Prod.ext rfl rfl
  have hE_nn : 0 ≤ E_sum := by
    dsimp only [E_sum]
    positivity
  have hnorm_eq :
      ‖vBDF2Coeff0 ρ • eNext + vBDF2Coeff1 ρ • eCurr + vBDF2Coeff2 ρ • ePrev‖ =
        max ‖D_u‖ |D_w| := by
    rw [hprod_eq, Prod.norm_def, Real.norm_eq_abs]
  calc
    ‖vBDF2Coeff0 ρ • eNext + vBDF2Coeff1 ρ • eCurr + vBDF2Coeff2 ρ • ePrev‖
      = max ‖D_u‖ |D_w| := hnorm_eq
    _ ≤ dt * max L_u L_w * E_sum + max K_u K_w * dt ^ 3 := by
        refine max_le ?_ ?_
        · exact hDu_bound.trans (add_le_add
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (le_max_left L_u L_w) hdt.le) hE_nn)
            (mul_le_mul_of_nonneg_right (le_max_left K_u K_w) (by positivity)))
        · exact hDw_bound.trans (add_le_add
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (le_max_right L_u L_w) hdt.le) hE_nn)
            (mul_le_mul_of_nonneg_right (le_max_right K_u K_w) (by positivity)))
    _ = dt * ssavDefectLip M L S ρMax c₀ M_G L_Enl L_G M_u1 M_w0 * E_sum +
          ssavDefectTrunc M S ρMin c₀ M_G L_Enl L_G M_u1 M_u2 M_u3 M_w0 M_w3 * dt ^ 3 := by
        rw [hLip_eq, hTrunc_eq]

/-- **BDF1 Starter Step $O(\Delta t_0^2)$ Accuracy**: starting from exact initial data
`u₀ = u 0, w₀ = w 0` on `[0, T]`, if `0 < dt₀ ≤ T` satisfies
`dt₀ * L₁ ≤ 1 / 2` (where `L₁ = ssavDefectLip M L S 0 c₀ M_G L_Enl L_G M_u1 M_w0`), then any
solution `(u₁, w₁)` of `IsSSAVBDF1Step M L Enl G C S dt₀ (u 0) (w 0) u₁ w₁` satisfies
`‖(u₁ - u dt₀, w₁ - w dt₀)‖ ≤ 2 * K₁ * dt₀ ^ 2` with explicit constant `K₁ ≥ 0`! -/
theorem norm_ssavBDF1_error_le
    {M L : H →L[ℝ] H} {Enl : H → ℝ} {G : H → H}
    {u u' u'' : ℝ → H} {w w' w'' : ℝ → ℝ}
    {C S T c₀ M_G L_Enl L_G M_u1 M_u2 M_w0 M_w2 dt₀ : ℝ}
    {u₁ : H} {w₁ : ℝ}
    (hdt₀ : 0 < dt₀) (hdt₀T : dt₀ ≤ T)
    (hc₀ : 0 < c₀) (hEnl_lb : ∀ v : H, c₀ ≤ Enl v + C)
    (hG_bd : ∀ v : H, ‖G v‖ ≤ M_G)
    (hEnl_lip : ∀ x y : H, |Enl x - Enl y| ≤ L_Enl * ‖x - y‖)
    (hG_lip : ∀ x y : H, ‖G x - G y‖ ≤ L_G * ‖x - y‖)
    (hu : ∀ s ∈ Set.Icc 0 T, HasDerivAt u (u' s) s)
    (hu' : ∀ s ∈ Set.Icc 0 T, HasDerivAt u' (u'' s) s)
    (hode : ∀ s ∈ Set.Icc 0 T, u' s = M (chemPotential L G (u s)))
    (hw_eq : ∀ s ∈ Set.Icc 0 T, w s = savAuxVar Enl C (u s))
    (hw : ∀ s ∈ Set.Icc 0 T, HasDerivAt w (w' s) s)
    (hw' : ∀ s ∈ Set.Icc 0 T, HasDerivAt w' (w'' s) s)
    (hw_ode : ∀ s ∈ Set.Icc 0 T,
      w' s = (1 / (2 * savAuxVar Enl C (u s))) * inner ℝ (G (u s)) (u' s))
    (hu1_bd : ∀ s ∈ Set.Icc 0 T, ‖u' s‖ ≤ M_u1)
    (hu2_bd : ∀ s ∈ Set.Icc 0 T, ‖u'' s‖ ≤ M_u2)
    (hw0_bd : ∀ s ∈ Set.Icc 0 T, |w s| ≤ M_w0)
    (hw2_bd : ∀ s ∈ Set.Icc 0 T, |w'' s| ≤ M_w2)
    (hdt_small : dt₀ * ssavDefectLip M L S 0 c₀ M_G L_Enl L_G M_u1 M_w0 ≤ 1 / 2)
    (hstep : IsSSAVBDF1Step M L Enl G C S dt₀ (u 0) (w 0) u₁ w₁) :
    let rc₀ := Real.sqrt c₀
    let L_r := max L_Enl 0 / (2 * rc₀)
    let K₁_u := (1 / 2) * M_u2 +
        M_u1 * (‖M‖ * ((M_w0 * L_r / c₀) * M_G + max L_G 0 + |S|))
    let K₁_w := (1 / 2) * M_w2 +
        (M_G / (2 * rc₀)) * (K₁_u + (1 / 2) * M_u2) +
        M_u1 ^ 2 * (max L_G 0 / (2 * rc₀) + M_G * L_r / (2 * c₀))
    ‖(u₁ - u dt₀, w₁ - w dt₀)‖ ≤ 2 * max K₁_u K₁_w * dt₀ ^ 2 := by
  intro rc₀ L_r K₁_u K₁_w
  have hrc₀_pos : 0 < rc₀ := Real.sqrt_pos.mpr hc₀
  have hsub_Icc : Set.Icc 0 dt₀ ⊆ Set.Icc 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans hdt₀T⟩
  have hdt₀_mem : dt₀ ∈ Set.Icc 0 T := ⟨hdt₀.le, hdt₀T⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hdt₀.le.trans hdt₀T⟩
  have hc₀_max : max c₀ 0 = c₀ := max_eq_left hc₀.le
  have hMG_nn : 0 ≤ M_G := (norm_nonneg _).trans (hG_bd 0)
  have hMG_max : max M_G 0 = M_G := max_eq_left hMG_nn
  have hMu1_nn : 0 ≤ M_u1 := (norm_nonneg _).trans (hu1_bd dt₀ hdt₀_mem)
  have hMu1_max : max M_u1 0 = M_u1 := max_eq_left hMu1_nn
  have hMu2_nn : 0 ≤ M_u2 := (norm_nonneg _).trans (hu2_bd dt₀ hdt₀_mem)
  have hMw0_nn : 0 ≤ M_w0 := (abs_nonneg _).trans (hw0_bd dt₀ hdt₀_mem)
  have hMw0_max : max M_w0 0 = M_w0 := max_eq_left hMw0_nn
  have hMw2_nn : 0 ≤ M_w2 := (abs_nonneg _).trans (hw2_bd dt₀ hdt₀_mem)
  let L_G' := max L_G 0
  let e₁ : H × ℝ := (u₁ - u dt₀, w₁ - w dt₀)
  let eu₁ := u₁ - u dt₀
  let ew₁ := w₁ - w dt₀
  have heu₁ : ‖eu₁‖ ≤ ‖e₁‖ := le_max_left _ _
  have hew₁ : |ew₁| ≤ ‖e₁‖ := le_max_right _ _
  -- Bound ‖u 0 - u dt₀‖ ≤ M_u1 * dt₀ via MVT
  have hu_step_diff : ‖u 0 - u dt₀‖ ≤ M_u1 * dt₀ := by
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := u) (f' := u') (C := M_u1) (a := 0) (b := dt₀)
      (fun s hs ↦ (hu s (hsub_Icc hs)).hasDerivWithinAt)
      (fun s hs ↦ hu1_bd s (hsub_Icc (Set.Ico_subset_Icc_self hs)))
      dt₀ ⟨hdt₀.le, le_rfl⟩
    rw [norm_sub_rev]
    exact hmvt.trans_eq (by ring)
  -- Auxiliary variables at u 0 and u dt₀
  let r0 := savAuxVar Enl C (u 0)
  let r1 := savAuxVar Enl C (u dt₀)
  have hr0_lb : rc₀ ≤ r0 := Real.sqrt_le_sqrt (hEnl_lb (u 0))
  have hr1_lb : rc₀ ≤ r1 := Real.sqrt_le_sqrt (hEnl_lb (u dt₀))
  have hr0_pos : 0 < r0 := hrc₀_pos.trans_le hr0_lb
  have hr1_pos : 0 < r1 := hrc₀_pos.trans_le hr1_lb
  have hr_diff : |r0 - r1| ≤ L_r * ‖u 0 - u dt₀‖ :=
    abs_savAuxVar_sub_le hc₀ (hEnl_lb (u 0)) (hEnl_lb (u dt₀)) (hEnl_lip (u 0) (u dt₀))
  have hq_sub_one :
      |ssavRatio Enl C (u 0) w₁ - 1| ≤
        |ew₁| / rc₀ + (M_w0 * L_r / c₀) * ‖u 0 - u dt₀‖ := by
    have hq_id : ssavRatio Enl C (u 0) w₁ - 1 =
        ew₁ / r0 + w dt₀ * (r1 - r0) / (r0 * r1) := by
      rw [ssavRatio_def]
      change w₁ / r0 - 1 = (w₁ - w dt₀) / r0 + w dt₀ * (r1 - r0) / (r0 * r1)
      have hw1 : w dt₀ = r1 := hw_eq dt₀ hdt₀_mem
      rw [hw1]
      field_simp [hr0_pos.ne', hr1_pos.ne']
      ring
    rw [hq_id]
    have hprod_lb : c₀ ≤ r0 * r1 := by
      calc
        c₀ = rc₀ * rc₀ := (Real.mul_self_sqrt hc₀.le).symm
        _ ≤ r0 * r1 := mul_le_mul hr0_lb hr1_lb hrc₀_pos.le hr0_pos.le
    have ht1 : |ew₁ / r0| ≤ |ew₁| / rc₀ := by
      rw [abs_div, abs_of_pos hr0_pos]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hrc₀_pos hr0_lb
    have ht2 : |w dt₀ * (r1 - r0) / (r0 * r1)| ≤ (M_w0 * L_r / c₀) * ‖u 0 - u dt₀‖ := by
      rw [abs_div, abs_mul, abs_of_pos (mul_pos hr0_pos hr1_pos), abs_sub_comm]
      calc
        |w dt₀| * |r0 - r1| / (r0 * r1)
          ≤ (M_w0 * (L_r * ‖u 0 - u dt₀‖)) / (r0 * r1) :=
            div_le_div_of_nonneg_right
              (mul_le_mul (hw0_bd dt₀ hdt₀_mem) hr_diff (abs_nonneg _) hMw0_nn) (by positivity)
        _ ≤ (M_w0 * (L_r * ‖u 0 - u dt₀‖)) / c₀ :=
            div_le_div_of_nonneg_left (by positivity) hc₀ hprod_lb
        _ = (M_w0 * L_r / c₀) * ‖u 0 - u dt₀‖ := by ring
    exact (abs_add_le _ _).trans (add_le_add ht1 ht2)
  -- Chemical potential difference for BDF1
  let μDisc := ssavChemPotential L Enl G C S u₁ (u 0) w₁
  let μEx := chemPotential L G (u dt₀)
  let L_u0 := ‖M‖ * (‖L‖ + |S| + M_G / rc₀)
  let L_w0 := (M_G / (2 * rc₀)) * L_u0
  have hμ_comb :
      ‖μDisc - μEx‖ ≤
        (‖L‖ + |S| + M_G / rc₀) * ‖e₁‖ +
          (M_u1 * ((M_w0 * L_r / c₀) * M_G + L_G' + |S|)) * dt₀ := by
    have hμ_id : μDisc - μEx =
        L eu₁ + S • eu₁ + (ssavRatio Enl C (u 0) w₁ - 1) • G (u 0) +
          (G (u 0) - G (u dt₀)) - S • (u 0 - u dt₀) := by
      dsimp only [μDisc, μEx, eu₁]
      rw [ssavChemPotential_def, chemPotential_def, map_sub]
      module
    rw [hμ_id]
    have h1 : ‖L eu₁ + S • eu₁‖ ≤ (‖L‖ + |S|) * ‖e₁‖ := by
      calc
        ‖L eu₁ + S • eu₁‖ ≤ ‖L eu₁‖ + ‖S • eu₁‖ := norm_add_le _ _
        _ ≤ ‖L‖ * ‖eu₁‖ + |S| * ‖eu₁‖ := by
            rw [norm_smul, Real.norm_eq_abs]; exact add_le_add (L.le_opNorm eu₁) le_rfl
        _ ≤ (‖L‖ + |S|) * ‖e₁‖ := by nlinarith [heu₁, norm_nonneg L, abs_nonneg S]
    have h2 : ‖(ssavRatio Enl C (u 0) w₁ - 1) • G (u 0)‖ ≤
        (M_G / rc₀) * ‖e₁‖ + ((M_w0 * L_r / c₀) * M_G) * ‖u 0 - u dt₀‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc
        |ssavRatio Enl C (u 0) w₁ - 1| * ‖G (u 0)‖
          ≤ (|ew₁| / rc₀ + (M_w0 * L_r / c₀) * ‖u 0 - u dt₀‖) * M_G :=
            mul_le_mul hq_sub_one (hG_bd (u 0)) (norm_nonneg _) (by positivity)
        _ ≤ (‖e₁‖ / rc₀ + (M_w0 * L_r / c₀) * ‖u 0 - u dt₀‖) * M_G :=
            mul_le_mul_of_nonneg_right
              (add_le_add (div_le_div_of_nonneg_right hew₁ hrc₀_pos.le) le_rfl) hMG_nn
        _ = (M_G / rc₀) * ‖e₁‖ + ((M_w0 * L_r / c₀) * M_G) * ‖u 0 - u dt₀‖ := by ring
    have h3 : ‖G (u 0) - G (u dt₀)‖ ≤ L_G' * ‖u 0 - u dt₀‖ :=
      (hG_lip (u 0) (u dt₀)).trans
        (mul_le_mul_of_nonneg_right (le_max_left L_G 0) (norm_nonneg _))
    have h4 : ‖S • (u 0 - u dt₀)‖ = |S| * ‖u 0 - u dt₀‖ := by rw [norm_smul, Real.norm_eq_abs]
    have hsum1 :
        ‖L eu₁ + S • eu₁ + (ssavRatio Enl C (u 0) w₁ - 1) • G (u 0) +
            (G (u 0) - G (u dt₀)) - S • (u 0 - u dt₀)‖ ≤
          (‖L‖ + |S| + M_G / rc₀) * ‖e₁‖ +
            ((M_w0 * L_r / c₀) * M_G + L_G' + |S|) * ‖u 0 - u dt₀‖ := by
      have ha := norm_sub_le
        (L eu₁ + S • eu₁ + (ssavRatio Enl C (u 0) w₁ - 1) • G (u 0) + (G (u 0) - G (u dt₀)))
        (S • (u 0 - u dt₀))
      have hb := norm_add_le
        (L eu₁ + S • eu₁ + (ssavRatio Enl C (u 0) w₁ - 1) • G (u 0)) (G (u 0) - G (u dt₀))
      have hc := norm_add_le (L eu₁ + S • eu₁) ((ssavRatio Enl C (u 0) w₁ - 1) • G (u 0))
      linarith
    exact hsum1.trans (add_le_add le_rfl
      ((mul_le_mul_of_nonneg_left hu_step_diff (by positivity)).trans_eq (by ring)))
  -- Truncation errors for BDF1
  let τ₁_u := (u dt₀ - u 0) - dt₀ • u' dt₀
  have hτ₁_u : ‖τ₁_u‖ ≤ (1 / 2) * M_u2 * dt₀ ^ 2 :=
    norm_quad_step_le hdt₀.le (zero_add dt₀).symm
      (fun s hs ↦ hu s (hsub_Icc hs)) (fun s hs ↦ hu' s (hsub_Icc hs))
      (fun s hs ↦ hu2_bd s (hsub_Icc hs))
  have heu₁_bound : ‖eu₁‖ ≤ dt₀ * L_u0 * ‖e₁‖ + K₁_u * dt₀ ^ 2 := by
    have hu_smul : u₁ - u 0 = dt₀ • M μDisc := by
      calc
        u₁ - u 0 = dt₀ • (dt₀⁻¹ • (u₁ - u 0)) := by
          rw [smul_smul, mul_inv_cancel₀ hdt₀.ne', one_smul]
        _ = dt₀ • M μDisc := congrArg (dt₀ • ·) hstep.1
    have heu₁_id : eu₁ = dt₀ • M (μDisc - μEx) - τ₁_u := by
      dsimp only [eu₁, τ₁_u, μEx]
      rw [hode dt₀ hdt₀_mem]
      have hlin : u₁ - u dt₀ = (u₁ - u 0) - ((u dt₀ - u 0) - dt₀ • M (chemPotential L G (u dt₀))) -
          dt₀ • M (chemPotential L G (u dt₀)) := by module
      rw [hlin, hu_smul, map_sub]
      module
    rw [heu₁_id]
    have hMμ : ‖dt₀ • M (μDisc - μEx)‖ ≤
        dt₀ * L_u0 * ‖e₁‖ +
          (M_u1 * (‖M‖ * ((M_w0 * L_r / c₀) * M_G + L_G' + |S|))) * dt₀ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hdt₀]
      have h1 := (M.le_opNorm (μDisc - μEx)).trans
        (mul_le_mul_of_nonneg_left hμ_comb (norm_nonneg M))
      exact (mul_le_mul_of_nonneg_left h1 hdt₀.le).trans_eq (by dsimp only [L_u0]; ring)
    exact (norm_sub_le _ _).trans (by dsimp only [K₁_u]; linarith [hMμ, hτ₁_u])
  -- Bound ew₁
  let τ₁_w : ℝ := (w dt₀ - w 0) - dt₀ * w' dt₀
  have hτ₁_w : |τ₁_w| ≤ (1 / 2) * M_w2 * dt₀ ^ 2 := by
    have h := norm_quad_step_le (E := ℝ) hdt₀.le (zero_add dt₀).symm
      (fun s hs ↦ hw s (hsub_Icc hs)) (fun s hs ↦ hw' s (hsub_Icc hs))
      (fun s hs ↦ by rw [Real.norm_eq_abs]; exact hw2_bd s (hsub_Icc hs))
    simpa [Real.norm_eq_abs, smul_eq_mul, τ₁_w] using h
  have hew₁_bound : |ew₁| ≤ dt₀ * L_w0 * ‖e₁‖ + K₁_w * dt₀ ^ 2 := by
    have hw_mul : w₁ - w 0 = (1 / (2 * r0)) * inner ℝ (G (u 0)) (u₁ - u 0) := by
      have h1 : w₁ - w 0 = dt₀ * (dt₀⁻¹ * (w₁ - w 0)) := by field_simp [hdt₀.ne']
      have hstep_w : dt₀⁻¹ * (w₁ - w 0) =
          (1 / (2 * r0)) * inner ℝ (G (u 0)) (dt₀⁻¹ • (u₁ - u 0)) := hstep.2
      rw [h1, hstep_w, inner_smul_right]
      field_simp [hdt₀.ne', hr0_pos.ne']
    have hu_split : u₁ - u 0 = (eu₁ + τ₁_u) + dt₀ • u' dt₀ := by
      dsimp only [eu₁, τ₁_u]; module
    have hew₁_id :
        ew₁ = (1 / (2 * r0)) * inner ℝ (G (u 0)) (eu₁ + τ₁_u) +
          dt₀ * inner ℝ
            ((1 / (2 * r0)) • G (u 0) - (1 / (2 * r1)) • G (u dt₀)) (u' dt₀) - τ₁_w := by
      have hw_ode_t : dt₀ * w' dt₀ =
          dt₀ * inner ℝ ((1 / (2 * r1)) • G (u dt₀)) (u' dt₀) := by
        change dt₀ * w' dt₀ = dt₀ * inner ℝ ((1 / (2 * savAuxVar Enl C (u dt₀))) • G (u dt₀))
          (u' dt₀)
        rw [hw_ode dt₀ hdt₀_mem, inner_smul_left, RCLike.conj_to_real]
      have h1 : ew₁ = (w₁ - w 0) - dt₀ * w' dt₀ - τ₁_w := by
        dsimp only [ew₁, τ₁_w]; ring
      rw [h1, hw_mul, hu_split, hw_ode_t, inner_add_right, inner_smul_right, inner_sub_left,
        inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]
      ring
    have ht1 :
        |(1 / (2 * r0)) * inner ℝ (G (u 0)) (eu₁ + τ₁_u)| ≤
          dt₀ * L_w0 * ‖e₁‖ + (M_G / (2 * rc₀)) * (K₁_u + (1 / 2) * M_u2) * dt₀ ^ 2 := by
      rw [abs_mul, abs_of_pos (by positivity)]
      calc
        (1 / (2 * r0)) * |inner ℝ (G (u 0)) (eu₁ + τ₁_u)|
          ≤ (1 / (2 * rc₀)) * (M_G * (‖eu₁‖ + ‖τ₁_u‖)) :=
            mul_le_mul (one_div_le_one_div_of_le (by positivity) (by linarith))
              ((abs_real_inner_le_norm _ _).trans
                (mul_le_mul (hG_bd (u 0)) (norm_add_le _ _) (norm_nonneg _) hMG_nn))
              (abs_nonneg _) (by positivity)
        _ ≤ (1 / (2 * rc₀)) * (M_G * ((dt₀ * L_u0 * ‖e₁‖ + K₁_u * dt₀ ^ 2) +
              (1 / 2) * M_u2 * dt₀ ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (add_le_add heu₁_bound hτ₁_u) hMG_nn) (by positivity)
        _ = dt₀ * L_w0 * ‖e₁‖ + (M_G / (2 * rc₀)) * (K₁_u + (1 / 2) * M_u2) * dt₀ ^ 2 := by
            dsimp only [L_w0]; ring
    have ht2 :
        |dt₀ * inner ℝ
            ((1 / (2 * r0)) • G (u 0) - (1 / (2 * r1)) • G (u dt₀)) (u' dt₀)| ≤
          (M_u1 ^ 2 * (L_G' / (2 * rc₀) + M_G * L_r / (2 * c₀))) * dt₀ ^ 2 := by
      rw [abs_mul, abs_of_pos hdt₀]
      have hwg := norm_weighted_grad_sub_le hc₀ (hEnl_lb (u 0)) (hEnl_lb (u dt₀))
        (hG_bd (u 0)) (hEnl_lip (u 0) (u dt₀)) (hG_lip (u 0) (u dt₀))
      have hin :
          |inner ℝ ((1 / (2 * r0)) • G (u 0) - (1 / (2 * r1)) • G (u dt₀)) (u' dt₀)| ≤
            (M_u1 ^ 2 * (L_G' / (2 * rc₀) + M_G * L_r / (2 * c₀))) * dt₀ := by
        calc
          |inner ℝ ((1 / (2 * r0)) • G (u 0) - (1 / (2 * r1)) • G (u dt₀)) (u' dt₀)|
            ≤ ‖(1 / (2 * r0)) • G (u 0) - (1 / (2 * r1)) • G (u dt₀)‖ * ‖u' dt₀‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ ((L_G' / (2 * rc₀) + M_G * L_r / (2 * c₀)) * (M_u1 * dt₀)) * M_u1 :=
              mul_le_mul (hwg.trans (mul_le_mul_of_nonneg_left hu_step_diff (by positivity)))
                (hu1_bd dt₀ hdt₀_mem) (norm_nonneg _) (by positivity)
          _ = (M_u1 ^ 2 * (L_G' / (2 * rc₀) + M_G * L_r / (2 * c₀))) * dt₀ := by ring
      exact (mul_le_mul_of_nonneg_left hin hdt₀.le).trans_eq (by ring)
    rw [hew₁_id]
    have habs3 := (abs_sub_le
      ((1 / (2 * r0)) * inner ℝ (G (u 0)) (eu₁ + τ₁_u) +
        dt₀ * inner ℝ ((1 / (2 * r0)) • G (u 0) - (1 / (2 * r1)) • G (u dt₀)) (u' dt₀)) 0 τ₁_w)
    have habs2 := abs_add_le
      ((1 / (2 * r0)) * inner ℝ (G (u 0)) (eu₁ + τ₁_u))
      (dt₀ * inner ℝ ((1 / (2 * r0)) • G (u 0) - (1 / (2 * r1)) • G (u dt₀)) (u' dt₀))
    simp only [sub_zero, zero_sub, abs_neg] at habs3
    dsimp only [K₁_w]
    linarith
  -- Observe max L_u0 L_w0 ≤ ssavDefectLip M L S 0 c₀ M_G L_Enl L_G M_u1 M_w0
  have hL0_le : max L_u0 L_w0 ≤ ssavDefectLip M L S 0 c₀ M_G L_Enl L_G M_u1 M_w0 := by
    simp only [ssavDefectLip, max_self, mul_zero, add_zero, mul_one, hc₀_max, hMG_max, hMu1_max,
      hMw0_max]
    have hextra_u : 0 ≤ ‖M‖ * ((M_w0 * L_r / c₀) * M_G + L_G' + |S|) := by positivity
    have hLu_le : L_u0 ≤ ‖M‖ * (‖L‖ + |S| + M_G / rc₀ +
        (M_w0 * L_r / c₀) * M_G + L_G' + |S|) := by dsimp only [L_u0]; linarith
    have hextra_w : 0 ≤ (L_G' / (2 * rc₀) + M_G * L_r / (2 * c₀)) * M_u1 := by positivity
    have hLw_le : L_w0 ≤ (M_G / (2 * rc₀)) *
        (‖M‖ * (‖L‖ + |S| + M_G / rc₀ + (M_w0 * L_r / c₀) * M_G + L_G' + |S|)) +
        (L_G' / (2 * rc₀) + M_G * L_r / (2 * c₀)) * M_u1 := by
      dsimp only [L_w0]
      have hmul := mul_le_mul_of_nonneg_left hLu_le (by positivity : 0 ≤ M_G / (2 * rc₀))
      linarith
    exact max_le_max hLu_le hLw_le
  have hdtL0 : dt₀ * max L_u0 L_w0 ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hL0_le hdt₀.le).trans hdt_small
  have he₁_self :
      ‖e₁‖ ≤ (1 / 2) * ‖e₁‖ + max K₁_u K₁_w * dt₀ ^ 2 := by
    have hnorm_e₁ : ‖e₁‖ = max ‖eu₁‖ |ew₁| := by simp [e₁, eu₁, ew₁, Prod.norm_def]
    have hmax_bd : max ‖eu₁‖ |ew₁| ≤ dt₀ * max L_u0 L_w0 * ‖e₁‖ + max K₁_u K₁_w * dt₀ ^ 2 := by
      refine max_le ?_ ?_
      · exact heu₁_bound.trans (add_le_add
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_max_left L_u0 L_w0) hdt₀.le) (norm_nonneg e₁))
          (mul_le_mul_of_nonneg_right (le_max_left K₁_u K₁_w) (sq_nonneg dt₀)))
      · exact hew₁_bound.trans (add_le_add
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_max_right L_u0 L_w0) hdt₀.le) (norm_nonneg e₁))
          (mul_le_mul_of_nonneg_right (le_max_right K₁_u K₁_w) (sq_nonneg dt₀)))
    rw [hnorm_e₁]
    exact hmax_bd.trans (add_le_add (mul_le_mul_of_nonneg_right hdtL0 (norm_nonneg e₁)) le_rfl)
  linarith

end ErrorDefect

/-! ### Infinite-Dimensional $\ell^2(\mathbb{N}, \mathbb{R})$ Realization -/

section L2Realization

/-- Bounded diagonal mobility operator $\mathcal{M}_{\ell^2}$ on `lp (fun _ : ℕ ↦ ℝ) 2`:
mode `0` is annihilated (`0`), and mode `k + 1` is multiplied by `-1`. -/
noncomputable def l2MobilityOp : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  lp.mapCLM 2
    (fun k ↦ match k with
      | 0 => 0
      | _ + 1 => -ContinuousLinearMap.id ℝ ℝ)
    zero_le_one
    (fun k ↦ by
      cases k with
      | zero => simp
      | succ _ =>
        rw [norm_neg]
        exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp)

/-- Bounded positive-definite diagonal linear operator $\mathcal{L}_{\ell^2} = I$ on
`lp (fun _ : ℕ ↦ ℝ) 2`. -/
noncomputable def l2LinearOp : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)

/-- Mode-`0` mass vector $e_0 = \mathrm{single}\; 2\; 0\; 1 \in \ell^2(\mathbb{N}, \mathbb{R})$. -/
noncomputable def l2MassVec : lp (fun _ : ℕ ↦ ℝ) 2 :=
  lp.single 2 0 (1 : ℝ)

/-- Mode-`1` active basis vector $e_1 = \mathrm{single}\; 2\; 1\; 1$ in
$\ell^2(\mathbb{N}, \mathbb{R})$. -/
noncomputable def l2Mode1Vec : lp (fun _ : ℕ ↦ ℝ) 2 :=
  lp.single 2 1 (1 : ℝ)

/-- Quadratic mode-`1` nonlinear energy functional $E_{\mathrm{nl}}(u) = \frac{1}{2} u_1^2 \ge 0$
on $\ell^2(\mathbb{N}, \mathbb{R})$, bounded below by $0$ everywhere so $E_{\mathrm{nl}}(u) + 1 \ge
1 > 0$. -/
noncomputable def l2QuadNlEnergy (u : lp (fun _ : ℕ ↦ ℝ) 2) : ℝ :=
  (1 / 2) * (u 1) ^ 2

/-- Non-negativity of `l2QuadNlEnergy` across $\ell^2(\mathbb{N}, \mathbb{R})$. -/
theorem l2QuadNlEnergy_nonneg (u : lp (fun _ : ℕ ↦ ℝ) 2) : 0 ≤ l2QuadNlEnergy u := by
  dsimp only [l2QuadNlEnergy]; positivity

/-- Variational gradient $G(u) = u_1 e_1$ of `l2QuadNlEnergy` on
$\ell^2(\mathbb{N}, \mathbb{R})$. -/
noncomputable def l2QuadNlGrad (u : lp (fun _ : ℕ ↦ ℝ) 2) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  (u 1) • l2Mode1Vec

/-- Closed-form non-stationary gradient-flow solution $u(t) = e_0 + e^{-2 t} e_1$ in the
infinite-dimensional Hilbert space $\ell^2(\mathbb{N}, \mathbb{R})$. -/
noncomputable def l2ExactSol (t : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  l2MassVec + Real.exp (-2 * t) • l2Mode1Vec

@[simp, grind =] lemma l2MobilityOp_apply_zero (u : lp (fun _ : ℕ ↦ ℝ) 2) :
    (l2MobilityOp u) 0 = 0 := by
  simp [l2MobilityOp]

@[simp, grind =] lemma l2MobilityOp_apply_succ (u : lp (fun _ : ℕ ↦ ℝ) 2) (k : ℕ) :
    (l2MobilityOp u) (k + 1) = -u (k + 1) := by
  simp [l2MobilityOp]

@[simp, grind =] lemma l2MassVec_apply_zero : l2MassVec 0 = 1 := by
  simp [l2MassVec]

@[simp, grind =] lemma l2MassVec_apply_succ (k : ℕ) : l2MassVec (k + 1) = 0 := by
  simp [l2MassVec]

@[simp, grind =] lemma l2Mode1Vec_apply_zero : l2Mode1Vec 0 = 0 := by
  simp [l2Mode1Vec]

@[simp, grind =] lemma l2Mode1Vec_apply_one : l2Mode1Vec 1 = 1 := by
  simp [l2Mode1Vec]

@[simp, grind =] lemma l2Mode1Vec_apply_succ_succ (k : ℕ) : l2Mode1Vec (k + 2) = 0 := by
  simp [l2Mode1Vec]

lemma l2LinearOp_def :
    l2LinearOp = ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := rfl

@[simp, grind =] lemma l2LinearOp_apply (u : lp (fun _ : ℕ ↦ ℝ) 2) : l2LinearOp u = u := rfl

lemma l2MassVec_def : l2MassVec = lp.single 2 0 (1 : ℝ) := rfl

lemma l2Mode1Vec_def : l2Mode1Vec = lp.single 2 1 (1 : ℝ) := rfl

lemma l2QuadNlEnergy_def (u : lp (fun _ : ℕ ↦ ℝ) 2) :
    l2QuadNlEnergy u = (1 / 2) * (u 1) ^ 2 := rfl

lemma l2QuadNlGrad_def (u : lp (fun _ : ℕ ↦ ℝ) 2) :
    l2QuadNlGrad u = (u 1) • l2Mode1Vec := rfl

lemma l2ExactSol_def (t : ℝ) :
    l2ExactSol t = l2MassVec + Real.exp (-2 * t) • l2Mode1Vec := rfl

@[simp, grind =] lemma inner_l2MassVec_eq (u : lp (fun _ : ℕ ↦ ℝ) 2) :
    inner ℝ l2MassVec u = u 0 := by
  rw [l2MassVec_def, lp.inner_single_left]
  simp

@[simp, grind =] lemma inner_l2Mode1Vec_eq (u : lp (fun _ : ℕ ↦ ℝ) 2) :
    inner ℝ l2Mode1Vec u = u 1 := by
  rw [l2Mode1Vec_def, lp.inner_single_left]
  simp

@[simp, grind =] lemma norm_l2Mode1Vec : ‖l2Mode1Vec‖ = 1 := by
  rw [l2Mode1Vec_def, lp.norm_single (by norm_num)]
  norm_num

@[simp, grind =] lemma l2MassVec_add_smul_apply_one (s : ℝ) :
    (l2MassVec + s • l2Mode1Vec) 1 = s := by
  change l2MassVec 1 + s * l2Mode1Vec 1 = s
  rw [l2MassVec_apply_succ 0, l2Mode1Vec_apply_one]
  ring

@[simp, grind =] lemma l2MassVec_add_smul_apply_zero (s : ℝ) :
    (l2MassVec + s • l2Mode1Vec) 0 = 1 := by
  change l2MassVec 0 + s * l2Mode1Vec 0 = 1
  rw [l2MassVec_apply_zero, l2Mode1Vec_apply_zero]
  ring

@[simp, grind =] lemma l2MassVec_add_smul_apply_succ_succ (s : ℝ) (m : ℕ) :
    (l2MassVec + s • l2Mode1Vec) (m + 2) = 0 := by
  change l2MassVec (m + 2) + s * l2Mode1Vec (m + 2) = 0
  rw [l2MassVec_apply_succ (m + 1), l2Mode1Vec_apply_succ_succ m]
  ring

/-- `l2MobilityOp` is symmetric and non-positive on $\ell^2(\mathbb{N}, \mathbb{R})$, annihilates
the mass mode `l2MassVec`, and commutes with `l2LinearOp`. -/
theorem l2MobilityOp_properties :
    l2MobilityOp.IsSymmetric ∧
      (∀ u : lp (fun _ : ℕ ↦ ℝ) 2, inner ℝ u (l2MobilityOp u) ≤ 0) ∧
      l2MobilityOp l2MassVec = 0 ∧
      l2MobilityOp.comp l2LinearOp = l2LinearOp.comp l2MobilityOp := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v
    change inner ℝ (l2MobilityOp u) v = inner ℝ u (l2MobilityOp v)
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    congr 1; ext k
    cases k with
    | zero => simp
    | succ _ => simp [mul_comm]
  · intro u
    rw [lp.inner_eq_tsum]
    refine tsum_nonpos (α := ℝ) fun k ↦ ?_
    cases k with
    | zero => simp
    | succ k =>
      simp only [l2MobilityOp_apply_succ, RCLike.inner_apply, RCLike.conj_to_real]
      linarith [mul_self_nonneg (u (k + 1))]
  · ext k
    cases k with
    | zero => simp
    | succ _ => simp
  · ext u k; rfl

/-- Fréchet derivative of `l2QuadNlEnergy` on $\ell^2(\mathbb{N}, \mathbb{R})$ is represented by
`l2QuadNlGrad u`. -/
theorem hasFDerivAt_l2QuadNlEnergy (u : lp (fun _ : ℕ ↦ ℝ) 2) :
    HasFDerivAt l2QuadNlEnergy (innerSL ℝ (l2QuadNlGrad u)) u := by
  have hcoord : HasFDerivAt (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ v 1)
      (innerSL ℝ l2Mode1Vec) u := by
    have heq : (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ v 1) = fun v ↦ inner ℝ l2Mode1Vec v := by
      ext v
      rw [l2Mode1Vec, lp.inner_single_left]
      simp
    rw [heq]
    exact (innerSL ℝ l2Mode1Vec).hasFDerivAt
  have hsq : HasFDerivAt l2QuadNlEnergy ((u 1) • innerSL ℝ l2Mode1Vec) u := by
    have hmul := (hcoord.mul hcoord).const_mul (1 / 2 : ℝ)
    refine (show HasFDerivAt (fun v ↦ (1 / 2 : ℝ) * (v 1 * v 1)) _ u from
      hmul).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun v ↦ by simp [l2QuadNlEnergy, sq]) |>.congr_fderiv ?_
    ext h
    simp only [FunLike.coe_smul, Pi.smul_apply, add_apply, smul_eq_mul, innerSL_apply_apply]
    ring
  refine hsq.congr_fderiv ?_
  ext h
  simp [l2QuadNlGrad]

/-- **Infinite-Dimensional $\ell^2(\mathbb{N}, \mathbb{R})$ Gradient-Flow Realization**:
`l2ExactSol` is a genuine non-stationary gradient-flow trajectory on `lp (fun _ : ℕ ↦ ℝ) 2` with
conserved mode-`0` mass `1` and strictly negative energy dissipation rate `-4 * exp (-4 * t) < 0`
at every `t`. -/
theorem l2ExactSol_gradientFlow :
    IsGradientFlowTrajectory l2MobilityOp l2LinearOp l2QuadNlGrad l2ExactSol Set.univ ∧
      (∀ t : ℝ, inner ℝ l2MassVec (l2ExactSol t) = 1) ∧
      (∀ t : ℝ, deriv (totalEnergy l2LinearOp l2QuadNlEnergy ∘ l2ExactSol) t =
        -4 * Real.exp (-4 * t)) ∧
      (∀ t : ℝ, deriv (totalEnergy l2LinearOp l2QuadNlEnergy ∘ l2ExactSol) t < 0) := by
  have hu0 : ∀ t : ℝ, (l2ExactSol t) 0 = 1 := fun t ↦ by
    change l2MassVec 0 + Real.exp (-2 * t) * l2Mode1Vec 0 = 1
    rw [l2MassVec_apply_zero, l2Mode1Vec_apply_zero]
    ring
  have hu1 : ∀ t : ℝ, (l2ExactSol t) 1 = Real.exp (-2 * t) := fun t ↦ by
    change l2MassVec 1 + Real.exp (-2 * t) * l2Mode1Vec 1 = Real.exp (-2 * t)
    rw [l2MassVec_apply_succ 0, l2Mode1Vec_apply_one]
    ring
  have hu2 : ∀ (t : ℝ) (m : ℕ), (l2ExactSol t) (m + 2) = 0 := fun t m ↦ by
    change l2MassVec (m + 2) + Real.exp (-2 * t) * l2Mode1Vec (m + 2) = 0
    rw [l2MassVec_apply_succ (m + 1), l2Mode1Vec_apply_succ_succ m]
    ring
  have hμ1 : ∀ t : ℝ, (chemPotential l2LinearOp l2QuadNlGrad (l2ExactSol t)) 1 =
      2 * Real.exp (-2 * t) := fun t ↦ by
    change (l2ExactSol t) 1 + ((l2ExactSol t) 1) * l2Mode1Vec 1 = 2 * Real.exp (-2 * t)
    rw [hu1 t, l2Mode1Vec_apply_one]
    ring
  have hμ2 : ∀ (t : ℝ) (m : ℕ),
      (chemPotential l2LinearOp l2QuadNlGrad (l2ExactSol t)) (m + 2) = 0 := fun t m ↦ by
    change (l2ExactSol t) (m + 2) + ((l2ExactSol t) 1) * l2Mode1Vec (m + 2) = 0
    rw [hu2 t m, l2Mode1Vec_apply_succ_succ m]
    ring
  have hflow : ∀ t : ℝ,
      HasDerivAt l2ExactSol (l2MobilityOp (chemPotential l2LinearOp l2QuadNlGrad (l2ExactSol t)))
        t := fun t ↦ by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t :=
        ((hasDerivAt_id t).const_mul (-2 : ℝ)).congr_deriv (by ring)
      exact ((Real.hasDerivAt_exp (-2 * t)).comp t hlin).congr_deriv (by ring)
    have hu_deriv : HasDerivAt l2ExactSol ((-2 * Real.exp (-2 * t)) • l2Mode1Vec) t :=
      ((hasDerivAt_const t l2MassVec).add (hexp.smul_const l2Mode1Vec)).congr_deriv (zero_add _)
    refine hu_deriv.congr_deriv ?_
    let μ := chemPotential l2LinearOp l2QuadNlGrad (l2ExactSol t)
    ext k
    cases k with
    | zero =>
      change (-2 * Real.exp (-2 * t)) * l2Mode1Vec 0 = (l2MobilityOp μ) 0
      rw [l2Mode1Vec_apply_zero, l2MobilityOp_apply_zero, mul_zero]
    | succ n =>
      cases n with
      | zero =>
        change (-2 * Real.exp (-2 * t)) * l2Mode1Vec 1 = (l2MobilityOp μ) (0 + 1)
        rw [l2Mode1Vec_apply_one, l2MobilityOp_apply_succ μ 0]
        change (-2 * Real.exp (-2 * t)) * 1 = -μ 1
        rw [hμ1 t]
        ring
      | succ m =>
        change (-2 * Real.exp (-2 * t)) * l2Mode1Vec (m + 2) = (l2MobilityOp μ) ((m + 1) + 1)
        rw [l2Mode1Vec_apply_succ_succ m, l2MobilityOp_apply_succ μ (m + 1)]
        change (-2 * Real.exp (-2 * t)) * 0 = -μ (m + 2)
        rw [hμ2 t m]
        ring
  have hderiv_eq : ∀ t : ℝ,
      deriv (totalEnergy l2LinearOp l2QuadNlEnergy ∘ l2ExactSol) t = -4 * Real.exp (-4 * t) :=
    fun t ↦ by
      have hLs : l2LinearOp.IsSymmetric := LinearMap.IsSymmetric.id
      have hd := hasDerivAt_totalEnergy_along_flow hLs
        (hasFDerivAt_l2QuadNlEnergy (l2ExactSol t)) (hflow t)
      rw [hd.deriv]
      let μ := chemPotential l2LinearOp l2QuadNlGrad (l2ExactSol t)
      have hhas : HasSum (fun k : ℕ ↦ inner ℝ (μ k) ((l2MobilityOp μ) k))
          (inner ℝ μ (l2MobilityOp μ)) := lp.hasSum_inner μ (l2MobilityOp μ)
      have hsingle : HasSum (fun k : ℕ ↦ inner ℝ (μ k) ((l2MobilityOp μ) k))
          (-4 * Real.exp (-4 * t)) := by
        convert hasSum_ite_eq (1 : ℕ) (-4 * Real.exp (-4 * t)) using 1
        ext k
        cases k with
        | zero => simp
        | succ n =>
          cases n with
          | zero =>
            simp only [↓reduceIte, l2MobilityOp_apply_succ, RCLike.inner_apply,
              RCLike.conj_to_real]
            have hm1 : μ (0 + 1) = 2 * Real.exp (-2 * t) := hμ1 t
            rw [hm1, show -4 * t = -2 * t + -2 * t by ring, Real.exp_add]
            ring
          | succ m =>
            have hne : m + 2 ≠ 1 := by omega
            simp only [hne, ↓reduceIte, l2MobilityOp_apply_succ, RCLike.inner_apply,
              RCLike.conj_to_real]
            have hm2 : μ (m + 1 + 1) = 0 := hμ2 t m
            rw [hm2]
            ring
      exact hhas.unique hsingle
  refine ⟨fun t _ ↦ hflow t, fun t ↦ ?_, hderiv_eq, fun t ↦ ?_⟩
  · rw [l2MassVec, lp.inner_single_left]
    simpa using hu0 t
  · rw [hderiv_eq t]
    linarith [Real.exp_pos (-4 * t)]

/-- Unconditional arbitrary-step unique solvability of the infinite-dimensional
$\ell^2(\mathbb{N}, \mathbb{R})$ SSAV--$\mathrm{vBDF}2$ scheme for ALL `dt > 0`, `ρ ≥ 0`, and
`S ≥ 0` (with shift `C = 1`). -/
theorem existsUnique_l2_isSSAVvBDF2Step {S dt ρ : ℝ}
    (hS : 0 ≤ S) (hdt : 0 < dt) (hρ : 0 ≤ ρ)
    (uCurr uPrev : lp (fun _ : ℕ ↦ ℝ) 2) (wCurr wPrev : ℝ) :
    ∃! p : lp (fun _ : ℕ ↦ ℝ) 2 × ℝ,
      IsSSAVvBDF2Step l2MobilityOp l2LinearOp l2QuadNlEnergy l2QuadNlGrad 1 S dt ρ
        uCurr uPrev wCurr wPrev p.1 p.2 := by
  let H2 := lp (fun _ : ℕ ↦ ℝ) 2
  obtain ⟨hMsym, hMnonpos, -, hcomm⟩ := l2MobilityOp_properties
  have hpos_uBar : 0 < l2QuadNlEnergy (vBDF2Extrap ρ uCurr uPrev) + 1 := by
    dsimp only [l2QuadNlEnergy]; positivity
  have hLSsym : (l2LinearOp + S • ContinuousLinearMap.id ℝ H2).IsSymmetric := fun x y ↦ by
    change inner ℝ (x + S • x) y = inner ℝ x (y + S • y)
    rw [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  have hLSnonneg : ∀ x : H2,
      0 ≤ inner ℝ x ((l2LinearOp + S • ContinuousLinearMap.id ℝ H2) x) := fun x ↦ by
    change 0 ≤ inner ℝ x (x + S • x)
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
    positivity
  exact (existsUnique_isSSAVvBDF2Step_of_commuting hdt hρ hpos_uBar hMsym hMnonpos
    hLSsym hLSnonneg hcomm).1

end L2Realization

end Papers.arxiv_2610_30454
