module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Crouzeix, Anne Greenbaum, "Update
   to: Spectral sets: Numerical range and beyond", arXiv:2609.22460,
   https://arxiv.org/abs/2609.22460. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.BerberianQuigley
public import Papers.arxiv_2609_22460.BoundaryDoubleLayer

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Modified Double-Layer Kernel $K$-Spectral Set Theorem

This module formalizes `Theorem \ref{th}` (Section 1, lines 122–131) and its complete proof
(Section 2, lines 138–224) from Michel Crouzeix and Anne Greenbaum,
*Update to: Spectral sets: Numerical range and beyond* (`arXiv:2609.22460`).

## Main declarations

- `Papers.arxiv_2609_22460.Complex.RectifiableBoundaryDomain.modifiedDoubleLayerKernel`:
  $N(s) = \mu(\sigma(s), A) - \lambda(s) I$.
- `Papers.arxiv_2609_22460.Complex.RectifiableBoundaryDomain.integral_modifiedDoubleLayerKernel`
  and `norm_integral_modifiedDoubleLayerKernel`: mass identity
  $\int_{\partial \omega} N(s)\,ds = \bigl(2 - \int_{\partial \omega} \lambda(s)\,ds\bigr) I$
  and $\rho = \bigl\|\int_{\partial \omega} N(s)\,ds\bigr\| =
  2 - \int_{\partial \omega} \lambda(s)\,ds$.
- `Papers.arxiv_2609_22460.Complex.RectifiableBoundaryDomain.remainderOp` and
  `norm_remainderOp_le`: the remainder operator $E(g)$ and its uniform operator-norm bound
  $C_E$ for $\|g\|_{\infty, \Omega} \le 1$.
- `Papers.arxiv_2609_22460.Complex.RectifiableBoundaryDomain.`
  `isKSpectralSet_closure_of_modifiedDoubleLayer_isPositive`:
  **Theorem 1 (`\ref{th}`)**: $\overline{\Omega}$ is a $K$-spectral set for $A$ with
  $K = \max(\rho, 1 + \sqrt{\rho/2})$.
- `Papers.arxiv_2609_22460.Complex.RectifiableBoundaryDomain.`
  `isKSpectralSet_closure_two_of_doubleLayerKernel_isPositive`:
  specialization $\lambda \equiv 0$ ($\rho = 2$, $K = 2$, Section 2 Remark, line 223).

## Source correspondence

- `CR_GR_n5more.tex`, Section 1 & Section 2 (lines 122–224):
  - Definition of $N(s)$ and $\rho$ (lines 125–130):
    `Complex.RectifiableBoundaryDomain.modifiedDoubleLayerKernel`,
    `Complex.RectifiableBoundaryDomain.integral_modifiedDoubleLayerKernel`,
    `Complex.RectifiableBoundaryDomain.norm_integral_modifiedDoubleLayerKernel`.
  - Remainder operator $E(g)$ and norm bound $C_E$ (lines 147–150, 182–188):
    `Complex.RectifiableBoundaryDomain.remainderOp`,
    `Complex.RectifiableBoundaryDomain.norm_remainderOp_le`.
  - `Theorem \ref{th}` (lines 122–131, proved in lines 138–216):
    `Complex.RectifiableBoundaryDomain.isKSpectralSet_closure_of_modifiedDoubleLayer_isPositive`.
  - Remark on $\lambda \equiv 0$ (lines 223–224):
    `Complex.RectifiableBoundaryDomain.isKSpectralSet_closure_two_of_doubleLayerKernel_isPositive`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped Real Interval InnerProductSpace
open Complex

namespace Papers.arxiv_2609_22460

namespace Complex.RectifiableBoundaryDomain

section ModifiedKernel

variable {Ω : Set ℂ} (D : Complex.RectifiableBoundaryDomain Ω)
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Modified double-layer potential kernel $N(s) = \mu(\sigma(s), A) - \lambda(s) I$
(equation (7), line 125). -/
noncomputable def modifiedDoubleLayerKernel (A : H →L[ℂ] H) (lam : ℝ → ℝ) (s : ℝ) : H →L[ℂ] H :=
  A.operatorDoubleLayerKernel (D.param s) (D.outwardNormal s) -
    ((lam s : ℝ) : ℂ) • (1 : H →L[ℂ] H)

/-- Definitional expansion of `RectifiableBoundaryDomain.modifiedDoubleLayerKernel`. -/
theorem modifiedDoubleLayerKernel_def (A : H →L[ℂ] H) (lam : ℝ → ℝ) (s : ℝ) :
    D.modifiedDoubleLayerKernel A lam s =
      A.operatorDoubleLayerKernel (D.param s) (D.outwardNormal s) -
        ((lam s : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by rfl

/-- Integrability of `lam` on `D.paramDomain` from measurability and boundedness. -/
theorem integrableOn_of_bounded {lam : ℝ → ℝ}
    (hlam_meas : AEStronglyMeasurable lam (volume.restrict D.paramDomain))
    (hlam_bdd : ∃ M : ℝ, ∀ s ∈ D.paramDomain, |lam s| ≤ M) :
    IntegrableOn lam D.paramDomain volume := by
  obtain ⟨M, hM⟩ := hlam_bdd
  refine Integrable.of_bound hlam_meas (max M 0) ?_
  filter_upwards [ae_restrict_mem D.measurableSet_paramDomain] with s hs
  rw [Real.norm_eq_abs]
  exact (hM s hs).trans (le_max_left M 0)

omit [CompleteSpace H] in
/-- Integrability of `s ↦ ((lam s : ℝ) : ℂ) • (1 : H →L[ℂ] H)` on `D.paramDomain`. -/
private theorem integrableOn_lam_smul_one {lam : ℝ → ℝ}
    (hlam_int : IntegrableOn lam D.paramDomain volume) :
    IntegrableOn (fun s ↦ ((lam s : ℝ) : ℂ) • (1 : H →L[ℂ] H)) D.paramDomain volume := by
  let L : ℝ →L[ℝ] (H →L[ℂ] H) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (1 : H →L[ℂ] H)
  have hL : ∀ r : ℝ, L r = ((r : ℝ) : ℂ) • (1 : H →L[ℂ] H) := fun r ↦ by
    ext v; simp [L]
  have hint : Integrable (fun s ↦ ((lam s : ℝ) : ℂ) • (1 : H →L[ℂ] H))
      (volume.restrict D.paramDomain) := by
    simpa only [hL] using L.integrable_comp hlam_int
  exact hint

/-- Integrability of the modified double-layer kernel $N(s)$ on $\partial \omega$. -/
theorem integrableOn_modifiedDoubleLayerKernel {A : H →L[ℂ] H} (hA : spectrum ℂ A ⊆ Ω)
    {lam : ℝ → ℝ} (hlam_int : IntegrableOn lam D.paramDomain volume) :
    IntegrableOn (D.modifiedDoubleLayerKernel A lam) D.paramDomain volume :=
  (D.integrableOn_operatorDoubleLayerKernel hA).sub (D.integrableOn_lam_smul_one hlam_int)

/-- Total mass identity $\int_{\partial \omega} N(s)\,ds =
\bigl(2 - \int_{\partial \omega} \lambda(s)\,ds\bigr) I$ (line 129). -/
theorem integral_modifiedDoubleLayerKernel {A : H →L[ℂ] H} (hA : spectrum ℂ A ⊆ Ω)
    {lam : ℝ → ℝ} (hlam_int : IntegrableOn lam D.paramDomain volume) :
    ∫ s in D.paramDomain, D.modifiedDoubleLayerKernel A lam s =
      ((2 - ∫ s in D.paramDomain, lam s : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
  have hdef : D.modifiedDoubleLayerKernel A lam =
      fun s ↦ A.operatorDoubleLayerKernel (D.param s) (D.outwardNormal s) -
        ((lam s : ℝ) : ℂ) • (1 : H →L[ℂ] H) := rfl
  rw [hdef, MeasureTheory.integral_sub (D.integrableOn_operatorDoubleLayerKernel hA)
    (D.integrableOn_lam_smul_one hlam_int), D.integral_operatorDoubleLayerKernel_eq_two hA]
  let L : ℝ →L[ℝ] (H →L[ℂ] H) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (1 : H →L[ℂ] H)
  have hL : ∀ r : ℝ, L r = ((r : ℝ) : ℂ) • (1 : H →L[ℂ] H) := fun r ↦ by
    ext v; simp [L]
  have hint_L : ∫ s in D.paramDomain, ((lam s : ℝ) : ℂ) • (1 : H →L[ℂ] H) =
      ((∫ s in D.paramDomain, lam s : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
    have hc := L.integral_comp_comm hlam_int
    simpa only [hL] using hc
  have htwo : (2 : ℝ) • (1 : H →L[ℂ] H) = (2 : ℂ) • (1 : H →L[ℂ] H) := by
    ext v; rw [smul_apply, smul_apply, one_apply_eq_self]; norm_cast
  rw [htwo, hint_L, Complex.ofReal_sub, Complex.ofReal_ofNat, sub_smul]

/-- Positivity of the total integral $\int_{\partial \omega} N(s)\,ds$ whenever $N(s) \succeq 0$
a.e. on $\partial \omega$. -/
theorem isPositive_integral_modifiedDoubleLayerKernel {A : H →L[ℂ] H} (hA : spectrum ℂ A ⊆ Ω)
    {lam : ℝ → ℝ} (hlam_int : IntegrableOn lam D.paramDomain volume)
    (hN : ∀ᵐ s ∂volume.restrict D.paramDomain, (D.modifiedDoubleLayerKernel A lam s).IsPositive) :
    (∫ s in D.paramDomain, D.modifiedDoubleLayerKernel A lam s).IsPositive := by
  rw [ContinuousLinearMap.isPositive_def']
  have hInt := D.integrableOn_modifiedDoubleLayerKernel hA hlam_int
  refine ⟨?_, fun x ↦ ?_⟩
  · have hsa : IsSelfAdjoint (∫ s in D.paramDomain, D.modifiedDoubleLayerKernel A lam s) := by
      rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
      let adjL : (H →L[ℂ] H) →L[ℝ] (H →L[ℂ] H) :=
        LinearMap.mkContinuous
          { toFun := ContinuousLinearMap.adjoint
            map_add' := fun a b ↦ map_add ContinuousLinearMap.adjoint a b
            map_smul' := fun r a ↦ by
              change (((r : ℝ) : ℂ) • a).adjoint = ((r : ℝ) : ℂ) • a.adjoint
              rw [map_smulₛₗ ContinuousLinearMap.adjoint, Complex.conj_ofReal] }
          1 fun a ↦ by rw [one_mul]; exact (ContinuousLinearMap.adjoint.norm_map a).le
      have hcomm := adjL.integral_comp_comm hInt
      change ∫ x in D.paramDomain, (D.modifiedDoubleLayerKernel A lam x).adjoint =
        (∫ x in D.paramDomain, D.modifiedDoubleLayerKernel A lam x).adjoint at hcomm
      rw [← hcomm]
      refine setIntegral_congr_fun D.measurableSet_paramDomain fun s _ ↦ ?_
      rw [modifiedDoubleLayerKernel_def, map_sub,
        (A.isSelfAdjoint_operatorDoubleLayerKernel (D.param s) (D.outwardNormal s)).adjoint_eq,
        map_smulₛₗ ContinuousLinearMap.adjoint, ContinuousLinearMap.adjoint_one,
        Complex.conj_ofReal]
    exact hsa
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply]
    let ev : (H →L[ℂ] H) →L[ℝ] ℝ :=
      Complex.reCLM.comp (((innerSL ℂ x).comp (ContinuousLinearMap.apply ℂ H x)).restrictScalars ℝ)
    have hev : ∀ T : H →L[ℂ] H, ev T = (⟪x, T x⟫_ℂ).re := fun _ ↦ rfl
    have hcomm := ev.integral_comp_comm hInt
    simp only [hev] at hcomm
    have hsym_int :
        RCLike.re ⟪(∫ s in D.paramDomain, D.modifiedDoubleLayerKernel A lam s) x, x⟫_ℂ =
          (⟪x, (∫ s in D.paramDomain, D.modifiedDoubleLayerKernel A lam s) x⟫_ℂ).re := by
      rw [RCLike.re_to_complex, ← Complex.conj_re, inner_conj_symm]
    rw [hsym_int, ← hcomm]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hN] with s hs
    have hnn := hs.re_inner_nonneg_right x
    rwa [RCLike.re_to_complex] at hnn

/-- Norm identity $\rho = \bigl\|\int_{\partial \omega} N(s)\,ds\bigr\| =
2 - \int_{\partial \omega} \lambda(s)\,ds \ge 0$ on nontrivial Hilbert spaces (line 129). -/
theorem norm_integral_modifiedDoubleLayerKernel [Nontrivial H] {A : H →L[ℂ] H}
    (hA : spectrum ℂ A ⊆ Ω) {lam : ℝ → ℝ} (hlam_int : IntegrableOn lam D.paramDomain volume)
    (hN : ∀ᵐ s ∂volume.restrict D.paramDomain, (D.modifiedDoubleLayerKernel A lam s).IsPositive) :
    0 ≤ 2 - ∫ s in D.paramDomain, lam s ∧
      ‖∫ s in D.paramDomain, D.modifiedDoubleLayerKernel A lam s‖ =
        2 - ∫ s in D.paramDomain, lam s := by
  have hpos := D.isPositive_integral_modifiedDoubleLayerKernel hA hlam_int hN
  rw [D.integral_modifiedDoubleLayerKernel hA hlam_int] at hpos ⊢
  obtain ⟨w, hw0⟩ := exists_ne (0 : H)
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  let x : H := (‖w‖⁻¹ : ℝ) • w
  have hx : ‖x‖ = 1 := by
    dsimp only [x]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos),
      inv_mul_cancel₀ hw_pos.ne']
  have hquad := hpos.re_inner_nonneg_right x
  rw [RCLike.re_to_complex, smul_apply, one_apply_eq_self, inner_smul_right,
    inner_self_eq_norm_sq_to_K, hx] at hquad
  have hquad' : 0 ≤ 2 - ∫ s in D.paramDomain, lam s := by
    norm_num at hquad
    linarith
  refine ⟨hquad', ?_⟩
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hquad', norm_one, mul_one]

/-- Remainder operator $E(g) = \frac{1}{2\pi i}\int_{\partial \Omega} \overline{g(\sigma)}
(\sigma I - A)^{-1}\,d\sigma - \int_{\partial \omega} \overline{g(\sigma)} \lambda(s) I\,ds$
(line 147). -/
noncomputable def remainderOp (A : H →L[ℂ] H) (lam : ℝ → ℝ) (g : ℂ → ℂ) : H →L[ℂ] H :=
  D.operatorCauchy (star ∘ g) A -
    (∫ s in D.paramDomain, star (g (D.param s)) * ((lam s : ℝ) : ℂ)) • (1 : H →L[ℂ] H)

omit [CompleteSpace H] in
/-- Definitional expansion of `RectifiableBoundaryDomain.remainderOp`. -/
theorem remainderOp_def (A : H →L[ℂ] H) (lam : ℝ → ℝ) (g : ℂ → ℂ) :
    D.remainderOp A lam g =
      D.operatorCauchy (star ∘ g) A -
        (∫ s in D.paramDomain, star (g (D.param s)) * ((lam s : ℝ) : ℂ)) • (1 : H →L[ℂ] H) := by
  rfl

/-- Uniform operator-norm bound $\|E(g)\| \le C_E$ for any continuous function $g$ on
$\overline{\Omega}$ bounded by $1$ on $\Omega$ (lines 182–188). -/
theorem norm_remainderOp_le {A : H →L[ℂ] H} (hA : spectrum ℂ A ⊆ Ω)
    {lam : ℝ → ℝ} (hlam_int : IntegrableOn lam D.paramDomain volume)
    {g : ℂ → ℂ} (hg_cont : ContinuousOn g (closure Ω)) (hg_le1 : ∀ z ∈ Ω, ‖g z‖ ≤ 1) :
    ‖D.remainderOp A lam g‖ ≤
      ((2 * Real.pi)⁻¹ * ∫ s in D.paramDomain, ‖resolvent A (D.param s)‖) +
        ∫ s in D.paramDomain, |lam s| := by
  have hg_cl_le1 : ∀ z ∈ closure Ω, ‖g z‖ ≤ 1 := by
    have hsup_eq := Complex.uniformNormOn_closure_eq_of_continuousOn hg_cont
    intro z hz
    have hbdd_cl : BddAbove ((fun w ↦ ‖g w‖) '' closure Ω) :=
      D.isBounded_domain.isCompact_closure.bddAbove_image hg_cont.norm
    have hle := Complex.norm_le_uniformNormOn_of_bddAbove hbdd_cl hz
    rw [hsup_eq] at hle
    exact hle.trans (Complex.uniformNormOn_le_of_forall_le zero_le_one hg_le1)
  have hb1 : ‖D.operatorCauchy (star ∘ g) A‖ ≤
      (2 * Real.pi)⁻¹ * ∫ s in D.paramDomain, ‖resolvent A (D.param s)‖ := by
    rw [operatorCauchy_def, norm_smul]
    have h2pi : ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
      rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
    rw [h2pi]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hres_int : IntegrableOn (fun s ↦ ‖resolvent A (D.param s)‖) D.paramDomain volume :=
      (D.continuousOn_resolvent_param hA).norm.integrableOn_compact D.isCompact_paramDomain
    refine norm_integral_le_of_norm_le hres_int ?_
    filter_upwards [D.ae_norm_deriv_eq_one, ae_restrict_mem D.measurableSet_paramDomain]
      with s hnorm hs
    dsimp only [Function.comp_apply]
    rw [norm_smul, norm_mul, norm_star, hnorm, mul_one]
    exact mul_le_of_le_one_left (norm_nonneg _) (hg_cl_le1 (D.param s) (D.param_mem_closure hs))
  have hb2 :
      ‖(∫ s in D.paramDomain, star (g (D.param s)) * ((lam s : ℝ) : ℂ)) • (1 : H →L[ℂ] H)‖ ≤
        ∫ s in D.paramDomain, |lam s| := by
    have hone : ‖(1 : H →L[ℂ] H)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
    rw [norm_smul]
    refine (mul_le_of_le_one_right (norm_nonneg _) hone).trans ?_
    refine (norm_integral_le_of_norm_le hlam_int.norm ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem D.measurableSet_paramDomain] with s hs
      rw [norm_mul, norm_star, Complex.norm_real]
      exact mul_le_of_le_one_left (norm_nonneg _) (hg_cl_le1 (D.param s) (D.param_mem_closure hs))
    · refine setIntegral_congr_fun D.measurableSet_paramDomain fun s _ ↦ Real.norm_eq_abs _
  rw [remainderOp_def]
  exact (norm_sub_le _ _).trans (add_le_add hb1 hb2)

/-- Kernel representation $E(p / q) = \int_{\partial \omega} \overline{(p/q)(\sigma(s))}
N(s)\,ds - ((p/q)(A))^*$ for rational functions $p / q$ without poles on $\overline{\Omega}$
(line 149). -/
private theorem remainderOp_ratEval_eq {A : H →L[ℂ] H} (hA : spectrum ℂ A ⊆ Ω)
    {lam : ℝ → ℝ} (hlam_int : IntegrableOn lam D.paramDomain volume)
    (p : Polynomial ℂ) {q : Polynomial ℂ} (hq : ∀ z ∈ closure Ω, q.eval z ≠ 0) :
    D.remainderOp A lam (fun z ↦ p.eval z / q.eval z) =
      (∫ s in D.paramDomain,
        star (p.eval (D.param s) / q.eval (D.param s)) • D.modifiedDoubleLayerKernel A lam s) -
      (ContinuousLinearMap.ratEval A p q).adjoint := by
  let g : ℂ → ℂ := fun z ↦ p.eval z / q.eval z
  have hg_cont : ContinuousOn g (closure Ω) :=
    p.continuous.continuousOn.div q.continuous.continuousOn hq
  have hg_s : ContinuousOn (fun s ↦ star (g (D.param s))) D.paramDomain :=
    continuous_star.comp_continuousOn
      (hg_cont.comp D.continuousOn_param fun _ hs ↦ D.param_mem_closure hs)
  obtain ⟨M_g, hM_g⟩ := D.isCompact_paramDomain.bddAbove_image hg_s.norm
  have hint_M : IntegrableOn
      (fun s ↦ star (g (D.param s)) •
        A.operatorDoubleLayerKernel (D.param s) (D.outwardNormal s))
      D.paramDomain volume := by
    have haes : AEStronglyMeasurable
        (fun s ↦ star (g (D.param s)) •
          A.operatorDoubleLayerKernel (D.param s) (D.outwardNormal s))
        (volume.restrict D.paramDomain) :=
      (hg_s.aestronglyMeasurable D.measurableSet_paramDomain).smul
        (D.integrableOn_operatorDoubleLayerKernel hA).aestronglyMeasurable
    refine Integrable.mono'
      ((D.integrableOn_operatorDoubleLayerKernel hA).norm.const_mul (max M_g 0)) haes ?_
    filter_upwards [ae_restrict_mem D.measurableSet_paramDomain] with s hs
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right
      ((hM_g (mem_image_of_mem _ hs)).trans (le_max_left _ _)) (norm_nonneg _)
  have hint_L : IntegrableOn
      (fun s ↦ star (g (D.param s)) • (((lam s : ℝ) : ℂ) • (1 : H →L[ℂ] H)))
      D.paramDomain volume := by
    have haes : AEStronglyMeasurable
        (fun s ↦ star (g (D.param s)) • (((lam s : ℝ) : ℂ) • (1 : H →L[ℂ] H)))
        (volume.restrict D.paramDomain) :=
      (hg_s.aestronglyMeasurable D.measurableSet_paramDomain).smul
        (D.integrableOn_lam_smul_one hlam_int).aestronglyMeasurable
    refine Integrable.mono'
      ((D.integrableOn_lam_smul_one (H := H) hlam_int).norm.const_mul (max M_g 0)) haes ?_
    filter_upwards [ae_restrict_mem D.measurableSet_paramDomain] with s hs
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right
      ((hM_g (mem_image_of_mem _ hs)).trans (le_max_left _ _))
      (norm_nonneg (((lam s : ℝ) : ℂ) • (1 : H →L[ℂ] H)))
  have hdl := D.operatorDoubleLayer_eq_operatorCauchy_add_adjoint hA
    ((continuous_star.comp_continuousOn hg_cont).mono frontier_subset_closure)
  have hstar_star : star ∘ (star ∘ g) = g := by ext z; simp
  rw [hstar_star, D.operatorCauchy_ratEval hA p hq] at hdl
  have hL_eq :
      (∫ s in D.paramDomain,
        star (g (D.param s)) • (((lam s : ℝ) : ℂ) • (1 : H →L[ℂ] H))) =
      (∫ s in D.paramDomain, star (g (D.param s)) * ((lam s : ℝ) : ℂ)) • (1 : H →L[ℂ] H) := by
    let smulOne : ℂ →L[ℂ] (H →L[ℂ] H) :=
      (ContinuousLinearMap.id ℂ ℂ).smulRight (1 : H →L[ℂ] H)
    have hsmulOne : ∀ c : ℂ, smulOne c = c • (1 : H →L[ℂ] H) := fun c ↦ by
      ext v; simp [smulOne]
    have hlam_c : IntegrableOn (fun s ↦ ((lam s : ℝ) : ℂ)) D.paramDomain volume :=
      Complex.ofRealCLM.integrable_comp hlam_int
    have hint_c : IntegrableOn (fun s ↦ star (g (D.param s)) * ((lam s : ℝ) : ℂ))
        D.paramDomain volume :=
      (hlam_c.smul_continuousOn hg_s D.isCompact_paramDomain).congr_fun
        (fun _ _ ↦ by dsimp only [smul_eq_mul]; rw [mul_comm]) D.measurableSet_paramDomain
    have hcomm := smulOne.integral_comp_comm hint_c
    simp only [hsmulOne] at hcomm
    rw [← hcomm]
    refine setIntegral_congr_fun D.measurableSet_paramDomain fun s _ ↦ ?_
    rw [smul_smul]
  rw [remainderOp_def]
  have hsub_int :
      (∫ s in D.paramDomain,
        star (g (D.param s)) • D.modifiedDoubleLayerKernel A lam s) =
      D.operatorDoubleLayer (star ∘ g) A -
        (∫ s in D.paramDomain,
          star (g (D.param s)) • (((lam s : ℝ) : ℂ) • (1 : H →L[ℂ] H))) := by
    have hsub_eq :
        (fun s ↦ star (g (D.param s)) • D.modifiedDoubleLayerKernel A lam s) =
        fun s ↦ star (g (D.param s)) •
          A.operatorDoubleLayerKernel (D.param s) (D.outwardNormal s) -
          star (g (D.param s)) • (((lam s : ℝ) : ℂ) • (1 : H →L[ℂ] H)) := by
      ext s; rw [modifiedDoubleLayerKernel_def, smul_sub]
    have hdl_def : D.operatorDoubleLayer (star ∘ g) A =
        ∫ s in D.paramDomain, star (g (D.param s)) •
          A.operatorDoubleLayerKernel (D.param s) (D.outwardNormal s) :=
      D.operatorDoubleLayer_def (star ∘ g) A
    rw [hdl_def, hsub_eq, MeasureTheory.integral_sub hint_M hint_L]
  dsimp only [g] at hsub_int hdl hL_eq ⊢
  rw [hsub_int, hdl, hL_eq]
  abel

/-- Commutativity of $E(g)$ with $(p / q)(A)$ for continuous $g$ on $\partial \Omega$ and
rational $p / q$ with no poles on $\mathrm{Sp}(A)$. -/
private theorem remainderOp_comm_ratEval {A : H →L[ℂ] H} (hA : spectrum ℂ A ⊆ Ω)
    (lam : ℝ → ℝ) {g : ℂ → ℂ} (hg_cont : ContinuousOn g (frontier Ω))
    (p : Polynomial ℂ) {q : Polynomial ℂ} (hq : ∀ z ∈ spectrum ℂ A, q.eval z ≠ 0) :
    Commute (D.remainderOp A lam g) (ContinuousLinearMap.ratEval A p q) := by
  let T := ContinuousLinearMap.ratEval A p q
  have hres_comm : ∀ s ∈ D.paramDomain, Commute (resolvent A (D.param s)) T := by
    intro s hs
    have hz_res : D.param s ∈ resolventSet ℂ A :=
      spectrum.notMem_iff.mp fun hm ↦ D.param_notMem_domain hs (hA hm)
    let R := resolvent A (D.param s)
    let S := algebraMap ℂ (H →L[ℂ] H) (D.param s) - A
    have hSR : S * R = 1 := Ring.mul_inverse_cancel _ (spectrum.mem_resolventSet_iff.mp hz_res)
    have hRS : R * S = 1 := Ring.inverse_mul_cancel _ (spectrum.mem_resolventSet_iff.mp hz_res)
    have hSA : S * A = A * S := by
      dsimp only [S]; rw [sub_mul, mul_sub, Algebra.commutes]
    have hRA : R * A = A * R := by
      calc R * A = (R * A) * (S * R) := by rw [hSR, mul_one]
        _ = R * (A * S) * R := by simp only [mul_assoc]
        _ = R * (S * A) * R := by rw [← hSA]
        _ = ((R * S) * A) * R := by simp only [mul_assoc]
        _ = A * R := by rw [hRS, one_mul]
    have hR_pow : ∀ n : ℕ, R * A ^ n = A ^ n * R := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', ← mul_assoc, hRA, mul_assoc, ih, ← mul_assoc]
    have hR_poly : ∀ r : Polynomial ℂ, R * Polynomial.aeval A r = Polynomial.aeval A r * R := by
      intro r
      induction r using Polynomial.induction_on' with
      | add r₁ r₂ ih₁ ih₂ =>
        rw [map_add, mul_add, add_mul, ih₁, ih₂]
      | monomial n c =>
        rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_one_mul,
          mul_smul_comm, smul_mul_assoc, hR_pow n]
    have hRq_inv :
        R * Ring.inverse (Polynomial.aeval A q) = Ring.inverse (Polynomial.aeval A q) * R := by
      have hq_unit : IsUnit (Polynomial.aeval A q) :=
        ContinuousLinearMap.isUnit_aeval_of_forall_mem_spectrum_ne_zero A hq
      obtain ⟨uq, huq⟩ := hq_unit
      have hR_uq : R * (uq : H →L[ℂ] H) = (uq : H →L[ℂ] H) * R := huq ▸ hR_poly q
      rw [← huq, Ring.inverse_unit]
      calc R * (uq⁻¹ : (H →L[ℂ] H)ˣ)
          = ((uq⁻¹ : (H →L[ℂ] H)ˣ) * (uq : H →L[ℂ] H)) * R * (uq⁻¹ : (H →L[ℂ] H)ˣ) := by
              rw [Units.inv_mul, one_mul]
        _ = (uq⁻¹ : (H →L[ℂ] H)ˣ) * ((uq : H →L[ℂ] H) * R) * (uq⁻¹ : (H →L[ℂ] H)ˣ) := by
              simp only [mul_assoc]
        _ = (uq⁻¹ : (H →L[ℂ] H)ˣ) * (R * ((uq : H →L[ℂ] H) * (uq⁻¹ : (H →L[ℂ] H)ˣ))) := by
              rw [← hR_uq]; simp only [mul_assoc]
        _ = (uq⁻¹ : (H →L[ℂ] H)ˣ) * R := by rw [Units.mul_inv, mul_one]
    change R * T = T * R
    dsimp only [T]
    rw [ContinuousLinearMap.ratEval_def, ← mul_assoc, hR_poly p, mul_assoc, hRq_inv, ← mul_assoc]
  have hcauchy_comm : Commute (D.operatorCauchy (star ∘ g) A) T := by
    rw [Commute, SemiconjBy, D.operatorCauchy_def, smul_mul_assoc, mul_smul_comm]
    congr 1
    have hint : IntegrableOn
        (fun s ↦ ((star ∘ g) (D.param s) * deriv D.param s) • resolvent A (D.param s))
        D.paramDomain volume := by
      have hg_param : ContinuousOn (fun s ↦ (star ∘ g) (D.param s)) D.paramDomain :=
        continuous_star.comp_continuousOn
          (hg_cont.comp D.continuousOn_param fun _ hs ↦ D.param_mem_frontier hs)
      exact (D.integrableOn_deriv.smul_continuousOn
        (ContinuousOn.smul hg_param (D.continuousOn_resolvent_param hA))
        D.isCompact_paramDomain).congr_fun
        (fun s _ ↦ by
          change deriv D.param s • ((star ∘ g) (D.param s) • resolvent A (D.param s)) = _
          rw [smul_smul, mul_comm])
        D.measurableSet_paramDomain
    let mulR : (H →L[ℂ] H) →L[ℝ] (H →L[ℂ] H) :=
      ((ContinuousLinearMap.mul ℂ (H →L[ℂ] H)).flip T).restrictScalars ℝ
    let mulL : (H →L[ℂ] H) →L[ℝ] (H →L[ℂ] H) :=
      (ContinuousLinearMap.mul ℂ (H →L[ℂ] H) T).restrictScalars ℝ
    have hR := mulR.integral_comp_comm hint
    have hL := mulL.integral_comp_comm hint
    change (∫ s in D.paramDomain,
      ((star ∘ g) (D.param s) * deriv D.param s) • resolvent A (D.param s) * T) =
      (∫ s in D.paramDomain,
        ((star ∘ g) (D.param s) * deriv D.param s) • resolvent A (D.param s)) * T at hR
    change (∫ s in D.paramDomain,
      T * ((star ∘ g) (D.param s) * deriv D.param s) • resolvent A (D.param s)) =
      T * (∫ s in D.paramDomain,
        ((star ∘ g) (D.param s) * deriv D.param s) • resolvent A (D.param s)) at hL
    rw [← hR, ← hL]
    refine setIntegral_congr_fun D.measurableSet_paramDomain fun s hs ↦ ?_
    rw [smul_mul_assoc, mul_smul_comm, (hres_comm s hs).eq]
  rw [remainderOp_def]
  refine hcauchy_comm.sub_left ?_
  rw [Commute, SemiconjBy, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

end ModifiedKernel

section AbstractModifiedKernelProof

private lemma integrableOn_smul_op {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {S : Set ℝ} (hS_meas : MeasurableSet S) (hS_comp : IsCompact S)
    {c : ℝ → ℂ} (hc : ContinuousOn c S)
    {F : ℝ → E} (hF : IntegrableOn F S volume) :
    IntegrableOn (fun s ↦ c s • F s) S volume := by
  obtain ⟨M, hM⟩ := hS_comp.bddAbove_image hc.norm
  have haes : AEStronglyMeasurable (fun s ↦ c s • F s) (volume.restrict S) :=
    (hc.aestronglyMeasurable hS_meas).smul hF.aestronglyMeasurable
  refine Integrable.mono' (hF.norm.const_mul (max M 0)) haes ?_
  filter_upwards [ae_restrict_mem hS_meas] with s hs
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right
    ((hM (mem_image_of_mem _ hs)).trans (le_max_left _ _)) (norm_nonneg (F s))

/-- Positive-operator Bochner-integral Cauchy–Schwarz inequality (lines 153–156):
if $N(s) \succeq 0$ a.e. on $\partial \omega$ and $\int_{\partial \omega} N(s)\,ds = \rho I$
($0 \le \rho$), then for any continuous $u : \mathbb{R} \to E$ and fixed $v \in E$,
$\bigl\|\int_{\partial \omega} \langle N(s) u(s), v \rangle\,ds\bigr\| \le
\sqrt{\rho} \bigl(\int_{\partial \omega} \mathrm{Re}\langle N(s) u(s), u(s) \rangle\,ds\bigr)^{1/2}
\|v\|$. -/
private theorem norm_integral_inner_modified_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {N : ℝ → (E →L[ℂ] E)} {S : Set ℝ}
    (hS_meas : MeasurableSet S) (hS_comp : IsCompact S)
    (hN_int : IntegrableOn N S volume)
    (hN_pos : ∀ᵐ s ∂volume.restrict S, (N s).IsPositive)
    {ρ : ℝ} (hρ_nn : 0 ≤ ρ)
    (hN_mass : ∫ s in S, N s = ((ρ : ℝ) : ℂ) • (1 : E →L[ℂ] E))
    {u : ℝ → E} (hu_cont : ContinuousOn u S) (v : E) :
    ‖∫ s in S, ⟪N s (u s), v⟫_ℂ‖ ≤
      Real.sqrt ρ *
        Real.sqrt (∫ s in S, (⟪N s (u s), u s⟫_ℂ).re) * ‖v‖ := by
  let I_uv : ℂ := ∫ s in S, ⟪N s (u s), v⟫_ℂ
  let q_u : ℝ := ∫ s in S, (⟪N s (u s), u s⟫_ℂ).re
  have hNu_int : IntegrableOn (fun s ↦ N s (u s)) S volume := by
    have hcomp : Continuous (fun p : (E →L[ℂ] E) × E ↦ p.1 p.2) :=
      isBoundedBilinearMap_apply.continuous
    obtain ⟨M_u, hM_u⟩ := hS_comp.bddAbove_image hu_cont.norm
    have haes : AEStronglyMeasurable (fun s ↦ N s (u s)) (volume.restrict S) :=
      hcomp.comp_aestronglyMeasurable (hN_int.aestronglyMeasurable.prodMk
        (hu_cont.aestronglyMeasurable hS_meas))
    refine Integrable.mono' (hN_int.norm.const_mul (max M_u 0)) haes ?_
    filter_upwards [ae_restrict_mem hS_meas] with s hs
    calc ‖N s (u s)‖ ≤ ‖N s‖ * ‖u s‖ := (N s).le_opNorm _
      _ ≤ ‖N s‖ * max M_u 0 := mul_le_mul_of_nonneg_left
          ((hM_u (mem_image_of_mem _ hs)).trans (le_max_left _ _)) (norm_nonneg _)
      _ = max M_u 0 * ‖N s‖ := mul_comm _ _
  have h_uv_int : IntegrableOn (fun s ↦ ⟪N s (u s), v⟫_ℂ) S volume := by
    let Lv : E →L[ℝ] ℂ :=
      (Complex.conjCLE.toContinuousLinearMap).comp ((innerSL ℂ v).restrictScalars ℝ)
    have hLv : ∀ w : E, Lv w = ⟪w, v⟫_ℂ := fun w ↦ by
      change starRingEnd ℂ ⟪v, w⟫_ℂ = ⟪w, v⟫_ℂ
      exact inner_conj_symm _ _
    have hc : Integrable (fun s ↦ ⟪N s (u s), v⟫_ℂ) (volume.restrict S) := by
      simpa only [hLv] using Lv.integrable_comp hNu_int
    exact hc
  have h_uu_int : IntegrableOn (fun s ↦ (⟪N s (u s), u s⟫_ℂ).re) S volume := by
    obtain ⟨M_u, hM_u⟩ := hS_comp.bddAbove_image hu_cont.norm
    have haes : AEStronglyMeasurable (fun s ↦ (⟪N s (u s), u s⟫_ℂ).re) (volume.restrict S) :=
      Complex.continuous_re.comp_aestronglyMeasurable
        (continuous_inner.comp_aestronglyMeasurable
          (hNu_int.aestronglyMeasurable.prodMk (hu_cont.aestronglyMeasurable hS_meas)))
    refine Integrable.mono' (hNu_int.norm.const_mul (max M_u 0)) haes ?_
    filter_upwards [ae_restrict_mem hS_meas] with s hs
    rw [Real.norm_eq_abs]
    calc |(⟪N s (u s), u s⟫_ℂ).re| ≤ ‖⟪N s (u s), u s⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖N s (u s)‖ * ‖u s‖ := norm_inner_le_norm _ _
      _ ≤ ‖N s (u s)‖ * max M_u 0 := mul_le_mul_of_nonneg_left
          ((hM_u (mem_image_of_mem _ hs)).trans (le_max_left _ _)) (norm_nonneg _)
      _ = max M_u 0 * ‖N s (u s)‖ := mul_comm _ _
  have hq_nn : 0 ≤ q_u := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hN_pos] with s hs
    have hnn := hs.re_inner_nonneg_right (u s)
    rw [RCLike.re_to_complex, ← Complex.conj_re, inner_conj_symm] at hnn
    exact hnn
  let ω : ℂ := if I_uv = 0 then 1 else star I_uv / ‖I_uv‖
  have hω_norm : ‖ω‖ = 1 := by
    dsimp only [ω]
    split_ifs with h0
    · exact norm_one
    · rw [norm_div, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        div_self (norm_ne_zero_iff.mpr h0)]
  have hω_prod : (ω * I_uv).re = ‖I_uv‖ := by
    dsimp only [ω]
    split_ifs with h0
    · simp [h0]
    · have h1 : (star I_uv / (‖I_uv‖ : ℂ)) * I_uv = ((‖I_uv‖ : ℝ) : ℂ) := by
        have hsq : star I_uv * I_uv = (‖I_uv‖ : ℂ) ^ 2 := by
          rw [Complex.star_def, Complex.conj_mul']
        rw [div_mul_eq_mul_div, hsq]
        have hn0 : (‖I_uv‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
        field_simp [hn0]
      rw [h1, Complex.ofReal_re]
  have h_vv_int : ∫ s in S, (⟪N s v, v⟫_ℂ).re = ρ * ‖v‖ ^ 2 := by
    let ev : (E →L[ℂ] E) →L[ℝ] ℝ :=
      Complex.reCLM.comp (((innerSL ℂ v).comp (ContinuousLinearMap.apply ℂ E v)).restrictScalars ℝ)
    have hcomm := ev.integral_comp_comm hN_int
    have hev : ∀ T : E →L[ℂ] E, ev T = (⟪T v, v⟫_ℂ).re := fun T ↦ by
      change (⟪v, T v⟫_ℂ).re = (⟪T v, v⟫_ℂ).re
      rw [← Complex.conj_re, inner_conj_symm]
    simp only [hev] at hcomm
    rw [hcomm, hN_mass, smul_apply, one_apply_eq_self,
      inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K,
      Complex.re_ofReal_mul]
    norm_cast
  have hquad_t : ∀ t : ℝ, 0 ≤ t ^ 2 * q_u + 2 * t * ‖I_uv‖ + ρ * ‖v‖ ^ 2 := by
    intro t
    have h_uv_c_int : IntegrableOn (fun s ↦ (ω * ⟪N s (u s), v⟫_ℂ).re) S volume :=
      (Complex.reCLM.comp ((ContinuousLinearMap.lsmul ℂ ℂ ω).restrictScalars ℝ)).integrable_comp
        h_uv_int
    have h_vv_r_int : IntegrableOn (fun s ↦ (⟪N s v, v⟫_ℂ).re) S volume := by
      let ev : (E →L[ℂ] E) →L[ℝ] ℝ :=
        Complex.reCLM.comp
          (((innerSL ℂ v).comp (ContinuousLinearMap.apply ℂ E v)).restrictScalars ℝ)
      have hev : ∀ T : E →L[ℂ] E, ev T = (⟪T v, v⟫_ℂ).re := fun T ↦ by
        change (⟪v, T v⟫_ℂ).re = (⟪T v, v⟫_ℂ).re
        rw [← Complex.conj_re, inner_conj_symm]
      have hc : Integrable (fun s ↦ (⟪N s v, v⟫_ℂ).re) (volume.restrict S) := by
        simpa only [hev] using ev.integrable_comp hN_int
      exact hc
    have hint1 : IntegrableOn
        (fun s ↦ t ^ 2 * (⟪N s (u s), u s⟫_ℂ).re + 2 * t * (ω * ⟪N s (u s), v⟫_ℂ).re)
        S volume :=
      (h_uu_int.const_mul (t ^ 2)).add (h_uv_c_int.const_mul (2 * t))
    have hpoint : ∀ᵐ s ∂volume.restrict S,
        0 ≤ t ^ 2 * (⟪N s (u s), u s⟫_ℂ).re +
          2 * t * (ω * ⟪N s (u s), v⟫_ℂ).re + (⟪N s v, v⟫_ℂ).re := by
      filter_upwards [hN_pos] with s hs
      let w : E := ((t : ℝ) : ℂ) • u s + ω • v
      have hnn := hs.re_inner_nonneg_right w
      rw [RCLike.re_to_complex, ← Complex.conj_re, inner_conj_symm] at hnn
      have hsym : ⟪N s v, u s⟫_ℂ = star ⟪N s (u s), v⟫_ℂ := by
        rw [hs.inner_left_eq_inner_right v (u s), ← inner_conj_symm]; rfl
      have hexp : (⟪N s w, w⟫_ℂ).re =
          t ^ 2 * (⟪N s (u s), u s⟫_ℂ).re +
            2 * t * (ω * ⟪N s (u s), v⟫_ℂ).re + (⟪N s v, v⟫_ℂ).re := by
        dsimp only [w]
        rw [map_add, map_smul, map_smul, inner_add_left, inner_add_right, inner_add_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, hsym]
        have h1 : (((t : ℝ) : ℂ) * (((t : ℝ) : ℂ) * ⟪N s (u s), u s⟫_ℂ)).re =
            t ^ 2 * (⟪N s (u s), u s⟫_ℂ).re := by
          rw [← mul_assoc, ← Complex.ofReal_mul, ← sq, Complex.re_ofReal_mul]
        have h2a : (((t : ℝ) : ℂ) * (ω * ⟪N s (u s), v⟫_ℂ)).re =
            t * (ω * ⟪N s (u s), v⟫_ℂ).re :=
          Complex.re_ofReal_mul _ _
        have h2b : (star ω * (((t : ℝ) : ℂ) * star ⟪N s (u s), v⟫_ℂ)).re =
            t * (ω * ⟪N s (u s), v⟫_ℂ).re := by
          have hm : star ω * (((t : ℝ) : ℂ) * star ⟪N s (u s), v⟫_ℂ) =
              ((t : ℝ) : ℂ) * star (ω * ⟪N s (u s), v⟫_ℂ) := by
            rw [star_mul]; ring
          rw [hm, Complex.re_ofReal_mul, Complex.star_def, Complex.conj_re]
        have h3 : (star ω * (ω * ⟪N s v, v⟫_ℂ)).re = (⟪N s v, v⟫_ℂ).re := by
          have hm : star ω * (ω * ⟪N s v, v⟫_ℂ) = ⟪N s v, v⟫_ℂ := by
            rw [← mul_assoc, Complex.star_def, Complex.conj_mul',
              hω_norm, Complex.ofReal_one, one_pow, one_mul]
          rw [hm]
        simp only [Complex.conj_ofReal, ← Complex.star_def, add_re]
        rw [h1, h2a, h2b, h3]
        ring
      linarith
    have hint_ge := integral_nonneg_of_ae hpoint
    rw [MeasureTheory.integral_add hint1 h_vv_r_int,
      MeasureTheory.integral_add (h_uu_int.const_mul (t ^ 2)) (h_uv_c_int.const_mul (2 * t)),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, h_vv_int] at hint_ge
    have hcomm_ω : ∫ s in S, (ω * ⟪N s (u s), v⟫_ℂ).re = ‖I_uv‖ := by
      let Lω : ℂ →L[ℝ] ℝ := Complex.reCLM.comp ((ContinuousLinearMap.lsmul ℂ ℂ ω).restrictScalars ℝ)
      have hc := Lω.integral_comp_comm h_uv_int
      change (∫ s in S, (ω * ⟪N s (u s), v⟫_ℂ).re) = (ω * I_uv).re at hc
      rw [hc, hω_prod]
    rw [hcomm_ω] at hint_ge
    exact hint_ge
  rcases hq_nn.eq_or_lt with hq0 | hq_pos
  · have h0 : ‖I_uv‖ = 0 := by
      by_contra hne
      have hpos_norm : 0 < ‖I_uv‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      have h := hquad_t (-(ρ * ‖v‖ ^ 2 + 1) / (2 * ‖I_uv‖))
      rw [← hq0, mul_zero, zero_add] at h
      have hsimpl : 2 * (-(ρ * ‖v‖ ^ 2 + 1) / (2 * ‖I_uv‖)) * ‖I_uv‖ =
          -(ρ * ‖v‖ ^ 2 + 1) := by field_simp [hpos_norm.ne']
      rw [hsimpl] at h
      linarith
    rw [h0]; positivity
  · let t₀ : ℝ := -(‖I_uv‖ / q_u)
    have h := hquad_t t₀
    dsimp only [t₀] at h
    have hsimpl : (-(‖I_uv‖ / q_u)) ^ 2 * q_u + 2 * (-(‖I_uv‖ / q_u)) * ‖I_uv‖ =
        -(‖I_uv‖ ^ 2 / q_u) := by field_simp [hq_pos.ne']; ring
    rw [hsimpl] at h
    have hsq_le : ‖I_uv‖ ^ 2 ≤ (Real.sqrt ρ * Real.sqrt q_u * ‖v‖) ^ 2 := by
      have h1 : ‖I_uv‖ ^ 2 ≤ ρ * ‖v‖ ^ 2 * q_u := by
        rw [← sub_nonneg]; have := mul_le_mul_of_nonneg_right h hq_pos.le
        have hmul : (-(‖I_uv‖ ^ 2 / q_u) + ρ * ‖v‖ ^ 2) * q_u =
            ρ * ‖v‖ ^ 2 * q_u - ‖I_uv‖ ^ 2 := by field_simp [hq_pos.ne']; ring
        linarith
      have h2 : (Real.sqrt ρ * Real.sqrt q_u * ‖v‖) ^ 2 = ρ * ‖v‖ ^ 2 * q_u := by
        calc (Real.sqrt ρ * Real.sqrt q_u * ‖v‖) ^ 2
            = (Real.sqrt ρ) ^ 2 * (Real.sqrt q_u) ^ 2 * ‖v‖ ^ 2 := by ring
          _ = ρ * q_u * ‖v‖ ^ 2 := by
              rw [Real.sq_sqrt hρ_nn, Real.sq_sqrt hq_nn]
          _ = ρ * ‖v‖ ^ 2 * q_u := by ring
      linarith
    exact le_of_pow_le_pow_left₀ (by decide) (by positivity) hsq_le

private lemma aux_pos_factor_contradiction {ρ κ r₁ : ℝ}
    (hρ_nn : 0 ≤ ρ) (hκ_gt_ρ : ρ < κ) (hκ_gt1 : 1 < κ)
    (hκ_gt_sqrt : 1 + Real.sqrt (ρ / 2) < κ)
    (hfinal : r₁ ^ 2 * (1 - ρ / (2 * (κ - 1) ^ 2)) ≤ 2 * κ ^ 2 * (ρ - κ)) : False := by
  have hκ_pos : 0 < κ := zero_lt_one.trans hκ_gt1
  have hden_pos : 0 < 2 * (κ - 1) ^ 2 := by positivity
  have hsqrt_lt : Real.sqrt (ρ / 2) < κ - 1 := by linarith
  have hsq_lt : (Real.sqrt (ρ / 2)) ^ 2 < (κ - 1) ^ 2 := by
    have ha1 : |Real.sqrt (ρ / 2)| = Real.sqrt (ρ / 2) := abs_of_nonneg (Real.sqrt_nonneg _)
    have ha2 : |κ - 1| = κ - 1 := abs_of_pos (sub_pos.mpr hκ_gt1)
    exact sq_lt_sq.mpr (by rw [ha1, ha2]; exact hsqrt_lt)
  rw [Real.sq_sqrt (by positivity)] at hsq_lt
  have hdiv_lt : ρ / (2 * (κ - 1) ^ 2) < 1 := by
    rw [div_lt_one hden_pos]
    linarith
  have hlhs_nn : 0 ≤ r₁ ^ 2 * (1 - ρ / (2 * (κ - 1) ^ 2)) :=
    mul_nonneg (sq_nonneg r₁) (sub_nonneg.mpr hdiv_lt.le)
  have hrhs_neg : 2 * κ ^ 2 * (ρ - κ) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hκ_gt_ρ)
  linarith

private theorem not_gt_max_of_modifiedKernel_data
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {S : Set ℝ} (hS_meas : MeasurableSet S) (hS_comp : IsCompact S)
    (T : E →L[ℂ] E) (N : ℝ → E →L[ℂ] E) (E_op : ℕ → E →L[ℂ] E) (f_param : ℝ → ℂ)
    {ρ C_E : ℝ} (hρ_nn : 0 ≤ ρ) (hCE_nn : 0 ≤ C_E)
    (hf_cont : ContinuousOn f_param S) (hf_le1 : ∀ s ∈ S, ‖f_param s‖ ≤ 1)
    (hN_int : IntegrableOn N S volume)
    (hN_pos : ∀ᵐ s ∂volume.restrict S, (N s).IsPositive)
    (hN_mass : ∫ s in S, N s = ((ρ : ℝ) : ℂ) • (1 : E →L[ℂ] E))
    (hE_comm : ∀ k : ℕ, E_op k * T = T * E_op k)
    (hE_pow_eq : ∀ k : ℕ,
      E_op k = (∫ s in S, star (f_param s) ^ k • N s) - T.adjoint ^ k)
    (hE_norm_le : ∀ k : ℕ, ‖E_op (k + 1)‖ ≤ C_E)
    {x : E} (hx_norm : ‖x‖ = 1) (hx_eig : (T.adjoint * T) x = ((‖T‖ ^ 2 : ℝ) : ℂ) • x)
    (hgt : max ρ (1 + Real.sqrt (ρ / 2)) < ‖T‖) : False := by
  let κ : ℝ := ‖T‖
  have hκ_gt_ρ : ρ < κ := lt_of_le_of_lt (le_max_left _ _) hgt
  have hκ_gt_sq : 1 + Real.sqrt (ρ / 2) < κ := lt_of_le_of_lt (le_max_right _ _) hgt
  have hκ_gt1 : 1 < κ := by
    have : 0 ≤ Real.sqrt (ρ / 2) := Real.sqrt_nonneg _
    linarith
  have hκ_pos : 0 < κ := lt_trans zero_lt_one hκ_gt1
  have hTx_norm : ‖T x‖ = κ := by
    have hsq : ‖T x‖ ^ 2 = κ ^ 2 := by
      have hin : ⟪T x, T x⟫_ℂ = ((κ ^ 2 : ℝ) : ℂ) := by
        rw [← ContinuousLinearMap.adjoint_inner_left]
        refine (congrArg (fun v ↦ ⟪v, x⟫_ℂ) hx_eig).trans ?_
        dsimp only [κ]
        rw [inner_smul_left, inner_self_eq_norm_sq_to_K, hx_norm]
        simp
      have hre := congrArg Complex.re hin
      rw [inner_self_eq_norm_sq_to_K] at hre
      norm_cast at hre
    exact (sq_eq_sq₀ (norm_nonneg _) hκ_pos.le).mp hsq
  have hadj_pow : ∀ k : ℕ, (T ^ k).adjoint = T.adjoint ^ k := by
    intro k
    induction k with
    | zero =>
      refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℂ fun v ↦ ?_
      simp [ContinuousLinearMap.adjoint_inner_left]
    | succ k ih =>
      refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℂ fun v ↦ ?_
      have hL : ((T ^ (k + 1)).adjoint) u = (T ^ k * T).adjoint u := by rw [pow_succ]
      have hR : (T.adjoint ^ (k + 1)) u = T.adjoint ((T.adjoint ^ k) u) := by
        rw [pow_succ']; rfl
      have hmul : (T ^ k * T) v = (T ^ k) (T v) := rfl
      rw [hL, hR, ContinuousLinearMap.adjoint_inner_left, hmul,
        ← ContinuousLinearMap.adjoint_inner_left (T ^ k),
        ih, ContinuousLinearMap.adjoint_inner_left]
  have hinner_pow : ∀ (k : ℕ) (w z : E), ⟪(T ^ k) w, z⟫_ℂ = ⟪w, (T.adjoint ^ k) z⟫_ℂ := by
    intro k w z
    rw [← ContinuousLinearMap.adjoint_inner_right, hadj_pow]
  have hE_comm_pow : ∀ m k : ℕ, E_op m * (T ^ k) = (T ^ k) * E_op m := by
    intro m k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, ih, mul_assoc, hE_comm m, ← mul_assoc]
  have hint_N_vec : ∀ (c : ℝ → ℂ) (v : E), ContinuousOn c S →
      IntegrableOn (fun s ↦ c s • N s v) S volume := by
    intro c v hc
    exact integrableOn_smul_op hS_meas hS_comp hc
      ((ContinuousLinearMap.apply ℂ E v).integrable_comp hN_int)
  have hint_N_inner : ∀ (c : ℝ → ℂ) (v w : E), ContinuousOn c S →
      IntegrableOn (fun s ↦ c s * ⟪N s v, w⟫_ℂ) S volume := by
    intro c v w hc
    have hNv : IntegrableOn (fun s ↦ N s v) S volume :=
      (ContinuousLinearMap.apply ℂ E v).integrable_comp hN_int
    let Lw : E →L[ℝ] ℂ :=
      (Complex.conjCLE.toContinuousLinearMap).comp ((innerSL ℂ w).restrictScalars ℝ)
    have hLw : ∀ z : E, Lw z = ⟪z, w⟫_ℂ := fun z ↦ by
      change starRingEnd ℂ ⟪w, z⟫_ℂ = ⟪z, w⟫_ℂ
      exact inner_conj_symm _ _
    have hinner_int : IntegrableOn (fun s ↦ ⟪N s v, w⟫_ℂ) S volume := by
      have hi : Integrable (fun s ↦ ⟪N s v, w⟫_ℂ) (volume.restrict S) := by
        simpa only [hLw] using Lw.integrable_comp hNv
      exact hi
    exact integrableOn_smul_op hS_meas hS_comp hc hinner_int
  let m : ℕ → ℝ := fun n ↦ (⟪E_op n ((T ^ n) x), x⟫_ℂ).re
  let yn : ℕ → E := fun n ↦ (T.adjoint ^ n) x
  have hm_formula1 : ∀ n : ℕ,
      m n = (∫ s in S, f_param s ^ n * ⟪N s x, yn n⟫_ℂ).re - ‖yn n‖ ^ 2 := by
    intro n
    dsimp only [m, yn]
    have hcomm_app : E_op n ((T ^ n) x) = (T ^ n) (E_op n x) := by
      have h := congrArg (fun op : E →L[ℂ] E ↦ op x) (hE_comm_pow n n)
      simpa using h
    rw [hcomm_app, hinner_pow n (E_op n x) x, hE_pow_eq n, sub_apply,
      inner_sub_left, Complex.sub_re]
    congr 1
    · have hint_k : IntegrableOn (fun s ↦ star (f_param s) ^ n • N s) S volume :=
        integrableOn_smul_op hS_meas hS_comp
          ((continuous_star.comp_continuousOn hf_cont).pow n) hN_int
      have happ := ((ContinuousLinearMap.apply ℂ E x).integral_comp_comm hint_k).symm
      change (∫ s in S, star (f_param s) ^ n • N s) x =
        ∫ s in S, (star (f_param s) ^ n • N s) x at happ
      rw [happ]
      let Lw : E →L[ℝ] ℂ :=
        (Complex.conjCLE.toContinuousLinearMap).comp
          ((innerSL ℂ ((T.adjoint ^ n) x)).restrictScalars ℝ)
      have hLw : ∀ z : E, Lw z = ⟪z, (T.adjoint ^ n) x⟫_ℂ := fun z ↦ by
        change starRingEnd ℂ ⟪(T.adjoint ^ n) x, z⟫_ℂ = ⟪z, (T.adjoint ^ n) x⟫_ℂ
        exact inner_conj_symm _ _
      have hlin := Lw.integral_comp_comm
        (hint_N_vec (fun s ↦ star (f_param s) ^ n) x
          ((continuous_star.comp_continuousOn hf_cont).pow n))
      simp only [hLw] at hlin
      have heq_v : ∫ s in S, (star (f_param s) ^ n • N s) x =
          ∫ s in S, star (f_param s) ^ n • N s x :=
        setIntegral_congr_fun hS_meas fun s _ ↦ smul_apply _ _ _
      rw [heq_v]
      refine (congrArg Complex.re hlin.symm).trans (congrArg Complex.re ?_)
      refine setIntegral_congr_fun hS_meas fun s _ ↦ ?_
      rw [inner_smul_left, ← star_pow, Complex.star_def, Complex.conj_conj]
    · rw [inner_self_eq_norm_sq_to_K]
      norm_cast
  have hm_formula2 : ∀ n : ℕ,
      m (n + 1) =
        (∫ s in S, f_param s ^ (n + 1) * ⟪N s (T x), yn n⟫_ℂ).re - κ ^ 2 * ‖yn n‖ ^ 2 := by
    intro n
    dsimp only [m, yn]
    have hpow_step : (T ^ (n + 1)) x = (T ^ n) (T x) := by rw [pow_succ]; rfl
    have hcomm_app : E_op (n + 1) ((T ^ n) (T x)) = (T ^ n) (E_op (n + 1) (T x)) := by
      have h := congrArg (fun op : E →L[ℂ] E ↦ op (T x)) (hE_comm_pow (n + 1) n)
      simpa using h
    rw [hpow_step, hcomm_app, hinner_pow n (E_op (n + 1) (T x)) x,
      hE_pow_eq (n + 1), sub_apply, inner_sub_left, Complex.sub_re]
    congr 1
    · have hint_k : IntegrableOn (fun s ↦ star (f_param s) ^ (n + 1) • N s) S volume :=
        integrableOn_smul_op hS_meas hS_comp
          ((continuous_star.comp_continuousOn hf_cont).pow (n + 1)) hN_int
      have happ := ((ContinuousLinearMap.apply ℂ E (T x)).integral_comp_comm hint_k).symm
      change (∫ s in S, star (f_param s) ^ (n + 1) • N s) (T x) =
        ∫ s in S, (star (f_param s) ^ (n + 1) • N s) (T x) at happ
      rw [happ]
      let Lw : E →L[ℝ] ℂ :=
        (Complex.conjCLE.toContinuousLinearMap).comp
          ((innerSL ℂ ((T.adjoint ^ n) x)).restrictScalars ℝ)
      have hLw : ∀ z : E, Lw z = ⟪z, (T.adjoint ^ n) x⟫_ℂ := fun z ↦ by
        change starRingEnd ℂ ⟪(T.adjoint ^ n) x, z⟫_ℂ = ⟪z, (T.adjoint ^ n) x⟫_ℂ
        exact inner_conj_symm _ _
      have hlin := Lw.integral_comp_comm
        (hint_N_vec (fun s ↦ star (f_param s) ^ (n + 1)) (T x)
          ((continuous_star.comp_continuousOn hf_cont).pow (n + 1)))
      simp only [hLw] at hlin
      have heq_v : ∫ s in S, (star (f_param s) ^ (n + 1) • N s) (T x) =
          ∫ s in S, star (f_param s) ^ (n + 1) • N s (T x) :=
        setIntegral_congr_fun hS_meas fun s _ ↦ smul_apply _ _ _
      rw [heq_v]
      refine (congrArg Complex.re hlin.symm).trans (congrArg Complex.re ?_)
      refine setIntegral_congr_fun hS_meas fun s _ ↦ ?_
      rw [inner_smul_left, ← star_pow, Complex.star_def, Complex.conj_conj]
    · have hadj_step : (T.adjoint ^ (n + 1)) (T x) = ((κ ^ 2 : ℝ) : ℂ) • ((T.adjoint ^ n) x) := by
        have h1 : (T.adjoint ^ (n + 1)) (T x) = (T.adjoint ^ n) (T.adjoint (T x)) := by
          rw [pow_succ]; rfl
        have h2 : T.adjoint (T x) = ((κ ^ 2 : ℝ) : ℂ) • x := hx_eig
        rw [h1, h2, map_smul]
      rw [hadj_step, inner_smul_left, inner_self_eq_norm_sq_to_K,
        Complex.conj_ofReal, Complex.re_ofReal_mul]
      norm_cast
  let u : ℝ → E := fun s ↦ star (f_param s) • T x - ((κ : ℝ) : ℂ) • x
  have hu_cont : ContinuousOn u S :=
    ((continuous_star.comp_continuousOn hf_cont).smul continuousOn_const).sub continuousOn_const
  let r₁ : ℝ := Real.sqrt (∫ s in S, (⟪N s (u s), u s⟫_ℂ).re)
  have hr₁_nn : 0 ≤ r₁ := Real.sqrt_nonneg _
  have hr₁_sq : r₁ ^ 2 = ∫ s in S, (⟪N s (u s), u s⟫_ℂ).re := by
    refine Real.sq_sqrt (integral_nonneg_of_ae ?_)
    filter_upwards [hN_pos] with s hs
    have hnn := hs.re_inner_nonneg_right (u s)
    rw [RCLike.re_to_complex, ← Complex.conj_re, inner_conj_symm] at hnn
    exact hnn
  have h_quad_int : ∀ (w : ℝ → E), ContinuousOn w S →
      IntegrableOn (fun s ↦ (⟪N s (w s), w s⟫_ℂ).re) S volume := by
    intro w hw
    obtain ⟨M_w, hM_w⟩ := hS_comp.bddAbove_image hw.norm
    have hNw_int : IntegrableOn (fun s ↦ N s (w s)) S volume := by
      have haes : AEStronglyMeasurable (fun s ↦ N s (w s)) (volume.restrict S) :=
        isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
          (hN_int.aestronglyMeasurable.prodMk (hw.aestronglyMeasurable hS_meas))
      refine Integrable.mono' (hN_int.norm.const_mul (max M_w 0)) haes ?_
      filter_upwards [ae_restrict_mem hS_meas] with s hs
      calc ‖N s (w s)‖ ≤ ‖N s‖ * ‖w s‖ := (N s).le_opNorm _
        _ ≤ ‖N s‖ * max M_w 0 := mul_le_mul_of_nonneg_left
            ((hM_w (mem_image_of_mem _ hs)).trans (le_max_left _ _)) (norm_nonneg _)
        _ = max M_w 0 * ‖N s‖ := mul_comm _ _
    have haes : AEStronglyMeasurable (fun s ↦ (⟪N s (w s), w s⟫_ℂ).re) (volume.restrict S) :=
      Complex.continuous_re.comp_aestronglyMeasurable
        (continuous_inner.comp_aestronglyMeasurable
          (hNw_int.aestronglyMeasurable.prodMk (hw.aestronglyMeasurable hS_meas)))
    refine Integrable.mono' (hNw_int.norm.const_mul (max M_w 0)) haes ?_
    filter_upwards [ae_restrict_mem hS_meas] with s hs
    rw [Real.norm_eq_abs]
    calc |(⟪N s (w s), w s⟫_ℂ).re| ≤ ‖⟪N s (w s), w s⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖N s (w s)‖ * ‖w s‖ := norm_inner_le_norm _ _
      _ ≤ ‖N s (w s)‖ * max M_w 0 := mul_le_mul_of_nonneg_left
          ((hM_w (mem_image_of_mem _ hs)).trans (le_max_left _ _)) (norm_nonneg _)
      _ = max M_w 0 * ‖N s (w s)‖ := mul_comm _ _
  have h_const_quad_int : ∀ w : E, ∫ s in S, (⟪N s w, w⟫_ℂ).re = ρ * ‖w‖ ^ 2 := by
    intro w
    let ev : (E →L[ℂ] E) →L[ℝ] ℝ :=
      Complex.reCLM.comp (((innerSL ℂ w).comp (ContinuousLinearMap.apply ℂ E w)).restrictScalars ℝ)
    have hcomm := ev.integral_comp_comm hN_int
    have hev : ∀ op : E →L[ℂ] E, ev op = (⟪op w, w⟫_ℂ).re := fun op ↦ by
      change (⟪w, op w⟫_ℂ).re = (⟪op w, w⟫_ℂ).re
      rw [← Complex.conj_re, inner_conj_symm]
    simp only [hev] at hcomm
    rw [hcomm, hN_mass, smul_apply, one_apply_eq_self,
      inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K,
      Complex.re_ofReal_mul]
    norm_cast
  have hκ_sub_pos : 0 < κ ^ 2 - κ := by nlinarith
  let c_step : ℝ := ρ * r₁ ^ 2 / (4 * (κ ^ 2 - κ))
  have hc_step_nn : 0 ≤ c_step := by positivity
  have hrec_diff : ∀ n : ℕ, -c_step ≤ κ * m n - m (n + 1) := by
    intro n
    let un : ℝ → E := fun s ↦ (star (f_param s) ^ n) • u s
    have hun_cont : ContinuousOn un S :=
      ((continuous_star.comp_continuousOn hf_cont).pow n).smul hu_cont
    have hdiff_id : κ * m n - m (n + 1) =
        (κ ^ 2 - κ) * ‖yn n‖ ^ 2 - (∫ s in S, ⟪N s (un s), yn n⟫_ℂ).re := by
      rw [hm_formula1 n, hm_formula2 n]
      have hlin_re :
          κ * (∫ s in S, f_param s ^ n * ⟪N s x, yn n⟫_ℂ).re -
          (∫ s in S, f_param s ^ (n + 1) * ⟪N s (T x), yn n⟫_ℂ).re =
          -(∫ s in S, ⟪N s (un s), yn n⟫_ℂ).re := by
        have hi1 := hint_N_inner (fun s ↦ f_param s ^ n) x (yn n) (hf_cont.pow n)
        have hi2 := hint_N_inner (fun s ↦ f_param s ^ (n + 1)) (T x) (yn n) (hf_cont.pow (n + 1))
        have hre1 : κ * (∫ s in S, f_param s ^ n * ⟪N s x, yn n⟫_ℂ).re =
            (∫ s in S, ((κ : ℝ) : ℂ) * (f_param s ^ n * ⟪N s x, yn n⟫_ℂ)).re := by
          have hc : ∫ s in S, ((κ : ℝ) : ℂ) * (f_param s ^ n * ⟪N s x, yn n⟫_ℂ) =
              ((κ : ℝ) : ℂ) * ∫ s in S, f_param s ^ n * ⟪N s x, yn n⟫_ℂ :=
            MeasureTheory.integral_const_mul _ _
          rw [hc, Complex.re_ofReal_mul]
        rw [hre1, ← sub_re, ← MeasureTheory.integral_sub (hi1.const_mul ((κ : ℝ) : ℂ)) hi2,
          ← neg_re, ← MeasureTheory.integral_neg]
        congr 1
        refine setIntegral_congr_fun hS_meas fun s _ ↦ ?_
        dsimp only [un, u]
        rw [map_smul, map_sub, map_smul, map_smul, inner_smul_left, inner_sub_left,
          inner_smul_left, inner_smul_left, ← star_pow, Complex.star_def, Complex.conj_conj,
          Complex.conj_conj, Complex.conj_ofReal, pow_succ']
        ring
      linarith
    have hcs :=
      norm_integral_inner_modified_le hS_meas hS_comp hN_int hN_pos hρ_nn hN_mass hun_cont (yn n)
    have hq_un_le : ∫ s in S, (⟪N s (un s), un s⟫_ℂ).re ≤ r₁ ^ 2 := by
      rw [hr₁_sq]
      refine integral_mono_of_nonneg ?_ (h_quad_int u hu_cont) ?_
      · filter_upwards [hN_pos] with s hs
        have hnn := hs.re_inner_nonneg_right (un s)
        rw [RCLike.re_to_complex, ← Complex.conj_re, inner_conj_symm] at hnn
        exact hnn
      · filter_upwards [hN_pos, ae_restrict_mem hS_meas] with s hs_pos hs_mem
        dsimp only [un]
        rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc,
          Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_ofReal_mul]
        have hfn_le : ‖star (f_param s) ^ n‖ ^ 2 ≤ 1 := by
          rw [norm_pow, norm_star]
          have h1 : ‖f_param s‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) (hf_le1 s hs_mem)
          nlinarith [pow_nonneg (norm_nonneg (f_param s)) n]
        have hnn := hs_pos.re_inner_nonneg_right (u s)
        rw [RCLike.re_to_complex, ← Complex.conj_re, inner_conj_symm] at hnn
        nlinarith
    have hre_le : (∫ s in S, ⟪N s (un s), yn n⟫_ℂ).re ≤ Real.sqrt ρ * r₁ * ‖yn n‖ := by
      refine (Complex.re_le_norm _).trans (hcs.trans ?_)
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      exact (Real.sqrt_le_sqrt hq_un_le).trans_eq (Real.sqrt_sq hr₁_nn)
    have hsq_comp : 0 ≤ (κ ^ 2 - κ) * ‖yn n‖ ^ 2 - Real.sqrt ρ * r₁ * ‖yn n‖ + c_step := by
      let a : ℝ := Real.sqrt (κ ^ 2 - κ)
      have ha_pos : 0 < a := Real.sqrt_pos.mpr hκ_sub_pos
      have ha_sq : a ^ 2 = κ ^ 2 - κ := Real.sq_sqrt hκ_sub_pos.le
      have h0 : 0 ≤ (a * ‖yn n‖ - Real.sqrt ρ * r₁ / (2 * a)) ^ 2 := sq_nonneg _
      have hexp : (a * ‖yn n‖ - Real.sqrt ρ * r₁ / (2 * a)) ^ 2 =
          (κ ^ 2 - κ) * ‖yn n‖ ^ 2 - Real.sqrt ρ * r₁ * ‖yn n‖ + c_step := by
        have h1 : (a * ‖yn n‖ - Real.sqrt ρ * r₁ / (2 * a)) ^ 2 =
            a ^ 2 * ‖yn n‖ ^ 2 - Real.sqrt ρ * r₁ * ‖yn n‖ +
              (Real.sqrt ρ) ^ 2 * r₁ ^ 2 / (4 * a ^ 2) := by
          field_simp [ha_pos.ne']; ring
        rw [h1, ha_sq, Real.sq_sqrt hρ_nn]
      linarith
    linarith
  have htel : ∀ k : ℕ,
      (κ⁻¹) ^ k * m (k + 1) - c_step * ∑ i ∈ Finset.range k, (κ⁻¹) ^ (i + 1) ≤ m 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := hrec_diff (k + 1)
      have hmul : -((κ⁻¹) ^ (k + 1) * c_step) ≤
          (κ⁻¹) ^ k * m (k + 1) - (κ⁻¹) ^ (k + 1) * m (k + 2) := by
        have h1 := mul_le_mul_of_nonneg_left hstep (pow_nonneg (inv_nonneg.mpr hκ_pos.le) (k + 1))
        have hsimpl : (κ⁻¹) ^ (k + 1) * (κ * m (k + 1) - m (k + 2)) =
            (κ⁻¹) ^ k * m (k + 1) - (κ⁻¹) ^ (k + 1) * m (k + 2) := by
          rw [pow_succ, mul_sub]
          congr 1
          calc (κ⁻¹) ^ k * κ⁻¹ * (κ * m (k + 1))
              = (κ⁻¹) ^ k * ((κ⁻¹ * κ) * m (k + 1)) := by ring
            _ = (κ⁻¹) ^ k * m (k + 1) := by rw [inv_mul_cancel₀ hκ_pos.ne', one_mul]
        linarith
      rw [Finset.sum_range_succ]
      linarith
  have hm_bdd : ∀ k : ℕ, |m (k + 1)| ≤ C_E * (ρ + C_E) := by
    intro k
    have hE_norm := hE_norm_le k
    have hInt_norm : ‖∫ s in S, star (f_param s) ^ (k + 1) • N s‖ ≤ ρ := by
      let I_op : E →L[ℂ] E := ∫ s in S, star (f_param s) ^ (k + 1) • N s
      have hint_k : IntegrableOn (fun s ↦ star (f_param s) ^ (k + 1) • N s) S volume :=
        integrableOn_smul_op hS_meas hS_comp
          ((continuous_star.comp_continuousOn hf_cont).pow (k + 1)) hN_int
      refine ContinuousLinearMap.opNorm_le_bound I_op hρ_nn fun w ↦ ?_
      rcases eq_or_ne (I_op w) 0 with hIw0 | hIw_ne
      · rw [hIw0, norm_zero]; exact mul_nonneg hρ_nn (norm_nonneg w)
      · have hIw_pos : 0 < ‖I_op w‖ := norm_pos_iff.mpr hIw_ne
        let wk : ℝ → E := fun s ↦ (star (f_param s) ^ (k + 1)) • w
        have hwk_cont : ContinuousOn wk S :=
          ((continuous_star.comp_continuousOn hf_cont).pow (k + 1)).smul continuousOn_const
        have hcs_w := norm_integral_inner_modified_le hS_meas hS_comp hN_int hN_pos hρ_nn hN_mass
          hwk_cont (I_op w)
        have hinner_id : ⟪I_op w, I_op w⟫_ℂ = ∫ s in S, ⟪N s (wk s), I_op w⟫_ℂ := by
          have happ := ((ContinuousLinearMap.apply ℂ E w).integral_comp_comm hint_k).symm
          change I_op w = ∫ s in S, (star (f_param s) ^ (k + 1) • N s) w at happ
          let Lw : E →L[ℝ] ℂ :=
            (Complex.conjCLE.toContinuousLinearMap).comp ((innerSL ℂ (I_op w)).restrictScalars ℝ)
          have hLw : ∀ z : E, Lw z = ⟪z, I_op w⟫_ℂ := fun z ↦ by
            change starRingEnd ℂ ⟪I_op w, z⟫_ℂ = ⟪z, I_op w⟫_ℂ
            exact inner_conj_symm _ _
          have hlin := Lw.integral_comp_comm
            (hint_N_vec (fun s ↦ star (f_param s) ^ (k + 1)) w
              ((continuous_star.comp_continuousOn hf_cont).pow (k + 1)))
          simp only [hLw] at hlin
          have heq_vec : ∫ s in S, (star (f_param s) ^ (k + 1) • N s) w =
              ∫ s in S, star (f_param s) ^ (k + 1) • N s w := by
            refine setIntegral_congr_fun hS_meas fun s _ ↦ ?_
            rw [smul_apply]
          have h1 : ⟪I_op w, I_op w⟫_ℂ =
              ⟪∫ s in S, (star (f_param s) ^ (k + 1) • N s) w, I_op w⟫_ℂ :=
            congrArg (fun v ↦ ⟪v, I_op w⟫_ℂ) happ
          calc ⟪I_op w, I_op w⟫_ℂ
              = ⟪∫ s in S, (star (f_param s) ^ (k + 1) • N s) w, I_op w⟫_ℂ := h1
            _ = ⟪∫ s in S, star (f_param s) ^ (k + 1) • N s w, I_op w⟫_ℂ := by rw [heq_vec]
            _ = ∫ s in S, ⟪star (f_param s) ^ (k + 1) • N s w, I_op w⟫_ℂ := hlin.symm
            _ = ∫ s in S, ⟪N s (wk s), I_op w⟫_ℂ := by
                  refine setIntegral_congr_fun hS_meas fun s _ ↦ ?_
                  dsimp only [wk]; rw [map_smul]
        have hwk_quad : ∫ s in S, (⟪N s (wk s), wk s⟫_ℂ).re ≤ ρ * ‖w‖ ^ 2 := by
          rw [← h_const_quad_int w]
          refine integral_mono_of_nonneg ?_ (h_quad_int (fun _ ↦ w) continuousOn_const) ?_
          · filter_upwards [hN_pos] with s hs
            have hnn := hs.re_inner_nonneg_right (wk s)
            rw [RCLike.re_to_complex, ← Complex.conj_re, inner_conj_symm] at hnn
            exact hnn
          · filter_upwards [hN_pos, ae_restrict_mem hS_meas] with s hs_pos hs_mem
            dsimp only [wk]
            rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc,
              Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_ofReal_mul]
            have hfn_le : ‖star (f_param s) ^ (k + 1)‖ ^ 2 ≤ 1 := by
              rw [norm_pow, norm_star]
              have h1 : ‖f_param s‖ ^ (k + 1) ≤ 1 :=
                pow_le_one₀ (norm_nonneg _) (hf_le1 s hs_mem)
              nlinarith [pow_nonneg (norm_nonneg (f_param s)) (k + 1)]
            have hnn := hs_pos.re_inner_nonneg_right w
            rw [RCLike.re_to_complex, ← Complex.conj_re, inner_conj_symm] at hnn
            nlinarith
        have hnorm_sq : ‖I_op w‖ ^ 2 ≤ (ρ * ‖w‖) * ‖I_op w‖ := by
          have hre_sq : ‖I_op w‖ ^ 2 = (⟪I_op w, I_op w⟫_ℂ).re :=
            (inner_self_eq_norm_sq (𝕜 := ℂ) (I_op w)).symm
          rw [hre_sq, hinner_id]
          refine (Complex.re_le_norm _).trans (hcs_w.trans ?_)
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have hsqrt_le : Real.sqrt (∫ s in S, (⟪N s (wk s), wk s⟫_ℂ).re) ≤ Real.sqrt ρ * ‖w‖ := by
            refine (Real.sqrt_le_sqrt hwk_quad).trans_eq ?_
            rw [Real.sqrt_mul hρ_nn, Real.sqrt_sq (norm_nonneg w)]
          calc Real.sqrt ρ * Real.sqrt (∫ s in S, (⟪N s (wk s), wk s⟫_ℂ).re)
              ≤ Real.sqrt ρ * (Real.sqrt ρ * ‖w‖) :=
                mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _)
            _ = (Real.sqrt ρ) ^ 2 * ‖w‖ := by ring
            _ = ρ * ‖w‖ := by rw [Real.sq_sqrt hρ_nn]
        have hmul : ‖I_op w‖ * ‖I_op w‖ ≤ ‖I_op w‖ * (ρ * ‖w‖) := by
          linarith [show ‖I_op w‖ ^ 2 = ‖I_op w‖ * ‖I_op w‖ by ring]
        exact (mul_le_mul_iff_right₀ hIw_pos).mp hmul
    have hTadj_pow_norm : ‖T.adjoint ^ (k + 1)‖ ≤ ρ + C_E := by
      have heq_sub : T.adjoint ^ (k + 1) =
          (∫ s in S, star (f_param s) ^ (k + 1) • N s) - E_op (k + 1) := by
        rw [hE_pow_eq (k + 1)]; abel
      rw [heq_sub]
      exact (norm_sub_le _ _).trans (add_le_add hInt_norm hE_norm)
    have hTpow_norm : ‖T ^ (k + 1)‖ ≤ ρ + C_E := by
      rw [← ContinuousLinearMap.adjoint.norm_map, hadj_pow]
      exact hTadj_pow_norm
    dsimp only [m]
    calc |(⟪E_op (k + 1) ((T ^ (k + 1)) x), x⟫_ℂ).re|
        ≤ ‖⟪E_op (k + 1) ((T ^ (k + 1)) x), x⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖E_op (k + 1) ((T ^ (k + 1)) x)‖ * ‖x‖ := norm_inner_le_norm _ _
      _ ≤ (‖E_op (k + 1)‖ * ‖(T ^ (k + 1)) x‖) * 1 := by
          rw [hx_norm]
          exact mul_le_mul_of_nonneg_right ((E_op (k + 1)).le_opNorm _) zero_le_one
      _ ≤ C_E * (‖T ^ (k + 1)‖ * ‖x‖) := by
          rw [mul_one]
          exact mul_le_mul hE_norm ((T ^ (k + 1)).le_opNorm x) (norm_nonneg _) hCE_nn
      _ ≤ C_E * (ρ + C_E) := by
          rw [hx_norm, mul_one]
          exact mul_le_mul_of_nonneg_left hTpow_norm hCE_nn
  have hm1_ge : -(ρ * r₁ ^ 2 / (4 * κ * (κ - 1) ^ 2)) ≤ m 1 := by
    have hinv_nn : 0 ≤ κ⁻¹ := inv_nonneg.mpr hκ_pos.le
    have hinv_lt1 : κ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hκ_gt1
    have hlim1 : Filter.Tendsto (fun k : ℕ ↦ (κ⁻¹) ^ k * m (k + 1)) Filter.atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k ↦ ?_)
        (by simpa only [zero_mul] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one hinv_nn hinv_lt1).mul_const (C_E * (ρ + C_E)))
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hinv_nn k), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hm_bdd k) (pow_nonneg hinv_nn k)
    have hgeom : Filter.Tendsto (fun k : ℕ ↦ ∑ i ∈ Finset.range k, (κ⁻¹) ^ (i + 1))
        Filter.atTop (𝓝 ((κ - 1)⁻¹)) := by
      have h0 := (hasSum_geometric_of_lt_one hinv_nn hinv_lt1).tendsto_sum_nat
      have h1 : (fun k : ℕ ↦ ∑ i ∈ Finset.range k, (κ⁻¹) ^ (i + 1)) =
          fun k ↦ κ⁻¹ * ∑ i ∈ Finset.range k, (κ⁻¹) ^ i := by
        ext k
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [pow_succ']
      rw [h1]
      have hlim_val : κ⁻¹ * (1 - κ⁻¹)⁻¹ = (κ - 1)⁻¹ := by
        field_simp [hκ_pos.ne', (sub_pos.mpr hκ_gt1).ne']
      rw [← hlim_val]
      exact h0.const_mul κ⁻¹
    have hlim_lhs : Filter.Tendsto
        (fun k : ℕ ↦ (κ⁻¹) ^ k * m (k + 1) - c_step * ∑ i ∈ Finset.range k, (κ⁻¹) ^ (i + 1))
        Filter.atTop (𝓝 (0 - c_step * (κ - 1)⁻¹)) :=
      hlim1.sub (hgeom.const_mul c_step)
    have hge := le_of_tendsto' hlim_lhs htel
    have hval : 0 - c_step * (κ - 1)⁻¹ = -(ρ * r₁ ^ 2 / (4 * κ * (κ - 1) ^ 2)) := by
      dsimp only [c_step]
      have hsub_eq : κ ^ 2 - κ = κ * (κ - 1) := by ring
      rw [hsub_eq]
      field_simp [hκ_pos.ne', (sub_pos.mpr hκ_gt1).ne']
      ring
    linarith
  have hm1_id : m 1 = (∫ s in S, f_param s * ⟪N s (T x), x⟫_ℂ).re - κ ^ 2 := by
    have h := hm_formula2 0
    simpa [yn, hx_norm] using h
  have hr₁_le : r₁ ^ 2 ≤ 2 * κ ^ 2 * (ρ - κ) - 2 * κ * m 1 := by
    rw [hr₁_sq]
    have h_xx_int : ∫ s in S, (⟪N s x, x⟫_ℂ).re = ρ := by
      rw [h_const_quad_int x, hx_norm, one_pow, mul_one]
    have h_TxTx_int : ∫ s in S, (⟪N s (T x), T x⟫_ℂ).re = ρ * κ ^ 2 := by
      rw [h_const_quad_int (T x), hTx_norm]
    have hpoint_u : ∀ᵐ s ∂volume.restrict S,
        (⟪N s (u s), u s⟫_ℂ).re ≤
          (⟪N s (T x), T x⟫_ℂ).re + κ ^ 2 * (⟪N s x, x⟫_ℂ).re -
            2 * κ * (f_param s * ⟪N s (T x), x⟫_ℂ).re := by
      filter_upwards [hN_pos, ae_restrict_mem hS_meas] with s hs_pos hs_mem
      have hsym : ⟪N s x, T x⟫_ℂ = star ⟪N s (T x), x⟫_ℂ := by
        rw [hs_pos.inner_left_eq_inner_right x (T x), ← inner_conj_symm]
        rfl
      have hexp : (⟪N s (u s), u s⟫_ℂ).re =
          ‖f_param s‖ ^ 2 * (⟪N s (T x), T x⟫_ℂ).re + κ ^ 2 * (⟪N s x, x⟫_ℂ).re -
            2 * κ * (f_param s * ⟪N s (T x), x⟫_ℂ).re := by
        dsimp only [u]
        rw [map_sub, map_smul, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, hsym]
        simp only [sub_re, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj,
          Complex.re_ofReal_mul]
        have hff : (f_param s * ((starRingEnd ℂ) (f_param s) * ⟪N s (T x), T x⟫_ℂ)).re =
            ‖f_param s‖ ^ 2 * (⟪N s (T x), T x⟫_ℂ).re := by
          have h1 : f_param s * ((starRingEnd ℂ) (f_param s) * ⟪N s (T x), T x⟫_ℂ) =
              ((‖f_param s‖ ^ 2 : ℝ) : ℂ) * ⟪N s (T x), T x⟫_ℂ := by
            rw [← mul_assoc, mul_comm (f_param s), Complex.conj_mul', Complex.ofReal_pow]
          rw [h1, Complex.re_ofReal_mul]
        have hcross : (f_param s * ((κ : ℂ) * ⟪N s (T x), x⟫_ℂ)).re =
            κ * (f_param s * ⟪N s (T x), x⟫_ℂ).re := by
          have h1 : f_param s * ((κ : ℂ) * ⟪N s (T x), x⟫_ℂ) =
              (κ : ℂ) * (f_param s * ⟪N s (T x), x⟫_ℂ) := by ring
          rw [h1, Complex.re_ofReal_mul]
        have hcross2 : ((starRingEnd ℂ) (f_param s) *
            (starRingEnd ℂ) ⟪N s (T x), x⟫_ℂ).re =
            (f_param s * ⟪N s (T x), x⟫_ℂ).re := by
          rw [← map_mul, Complex.conj_re]
        rw [hff, hcross, hcross2]
        ring
      have hnn := hs_pos.re_inner_nonneg_right (T x)
      rw [RCLike.re_to_complex, ← Complex.conj_re, inner_conj_symm] at hnn
      have hf_sq : ‖f_param s‖ ^ 2 ≤ 1 := by
        have h1 := hf_le1 s hs_mem
        nlinarith [norm_nonneg (f_param s)]
      nlinarith
    have hi1 := h_quad_int (fun _ ↦ T x) continuousOn_const
    have hi2 := h_quad_int (fun _ ↦ x) continuousOn_const
    have hi3 : IntegrableOn (fun s ↦ (f_param s * ⟪N s (T x), x⟫_ℂ).re) S volume :=
      Complex.reCLM.integrable_comp (hint_N_inner (fun s ↦ f_param s) (T x) x hf_cont)
    have h_rhs_int : IntegrableOn
        (fun s ↦ (⟪N s (T x), T x⟫_ℂ).re + κ ^ 2 * (⟪N s x, x⟫_ℂ).re -
          2 * κ * (f_param s * ⟪N s (T x), x⟫_ℂ).re) S volume :=
      (hi1.add (hi2.const_mul (κ ^ 2))).sub (hi3.const_mul (2 * κ))
    have hint_le := integral_mono_ae (h_quad_int u hu_cont) h_rhs_int hpoint_u
    have h_cross_int : ∫ s in S, (f_param s * ⟪N s (T x), x⟫_ℂ).re =
        (∫ s in S, f_param s * ⟪N s (T x), x⟫_ℂ).re :=
      Complex.reCLM.integral_comp_comm (hint_N_inner (fun s ↦ f_param s) (T x) x hf_cont)
    have h_int_eval :
        ∫ s in S, ((⟪N s (T x), T x⟫_ℂ).re + κ ^ 2 * (⟪N s x, x⟫_ℂ).re -
            2 * κ * (f_param s * ⟪N s (T x), x⟫_ℂ).re) =
          ρ * κ ^ 2 + κ ^ 2 * ρ - 2 * κ * (∫ s in S, f_param s * ⟪N s (T x), x⟫_ℂ).re := by
      have hs1 : ∫ s in S,
          ((⟪N s (T x), T x⟫_ℂ).re + κ ^ 2 * (⟪N s x, x⟫_ℂ).re -
            2 * κ * (f_param s * ⟪N s (T x), x⟫_ℂ).re) =
          (∫ s in S, ((⟪N s (T x), T x⟫_ℂ).re + κ ^ 2 * (⟪N s x, x⟫_ℂ).re)) -
          ∫ s in S, (2 * κ * (f_param s * ⟪N s (T x), x⟫_ℂ).re) :=
        MeasureTheory.integral_sub (hi1.add (hi2.const_mul (κ ^ 2))) (hi3.const_mul (2 * κ))
      have hs2 : ∫ s in S, ((⟪N s (T x), T x⟫_ℂ).re + κ ^ 2 * (⟪N s x, x⟫_ℂ).re) =
          (∫ s in S, (⟪N s (T x), T x⟫_ℂ).re) + ∫ s in S, (κ ^ 2 * (⟪N s x, x⟫_ℂ).re) :=
        MeasureTheory.integral_add hi1 (hi2.const_mul (κ ^ 2))
      rw [hs1, hs2, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        h_TxTx_int, h_xx_int, h_cross_int]
    rw [h_int_eval] at hint_le
    have hlin_sub : ρ * κ ^ 2 + κ ^ 2 * ρ -
        2 * κ * (∫ s in S, f_param s * ⟪N s (T x), x⟫_ℂ).re =
        2 * κ ^ 2 * (ρ - κ) - 2 * κ * m 1 := by
      rw [hm1_id]; ring
    linarith
  have hfinal_ineq : r₁ ^ 2 * (1 - ρ / (2 * (κ - 1) ^ 2)) ≤ 2 * κ ^ 2 * (ρ - κ) := by
    have h1 : -2 * κ * m 1 ≤ ρ * r₁ ^ 2 / (2 * (κ - 1) ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_left hm1_ge (by positivity : 0 ≤ 2 * κ)
      have hsimpl : 2 * κ * -(ρ * r₁ ^ 2 / (4 * κ * (κ - 1) ^ 2)) =
          -(ρ * r₁ ^ 2 / (2 * (κ - 1) ^ 2)) := by
        field_simp [hκ_pos.ne', (sub_pos.mpr hκ_gt1).ne']
        ring
      linarith
    have h2 : r₁ ^ 2 * (1 - ρ / (2 * (κ - 1) ^ 2)) =
        r₁ ^ 2 - ρ * r₁ ^ 2 / (2 * (κ - 1) ^ 2) := by ring
    linarith
  exact aux_pos_factor_contradiction hρ_nn hκ_gt_ρ hκ_gt1 hκ_gt_sq hfinal_ineq

end AbstractModifiedKernelProof

section ModifiedKernelTheorem

variable {Ω : Set ℂ} (D : Complex.RectifiableBoundaryDomain Ω)
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Theorem 1 (`\ref{th}`, lines 122–131)**: assume $\mathrm{Sp}(A) \subseteq \Omega$ and
there exists a bounded measurable real-valued function $\lambda$ on $\partial \omega$ such that
$N(s) = \mu(\sigma(s), A) - \lambda(s) I$ is positive semi-definite for almost all
$s \in \partial \omega$. Then $\overline{\Omega}$ is a $K$-spectral set for $A$ with
$K = \max(\rho, 1 + \sqrt{\rho / 2})$ where $\rho = 2 - \int_{\partial \omega} \lambda(s)\,ds$. -/
theorem isKSpectralSet_closure_of_modifiedDoubleLayer_isPositive
    {A : H →L[ℂ] H} (hA : spectrum ℂ A ⊆ Ω)
    {lam : ℝ → ℝ} (hlam_meas : AEStronglyMeasurable lam (volume.restrict D.paramDomain))
    (hlam_bdd : ∃ M : ℝ, ∀ s ∈ D.paramDomain, |lam s| ≤ M)
    (hN : ∀ᵐ s ∂volume.restrict D.paramDomain, (D.modifiedDoubleLayerKernel A lam s).IsPositive) :
    ContinuousLinearMap.IsKSpectralSet A (closure Ω)
      (max (2 - ∫ s in D.paramDomain, lam s)
        (1 + Real.sqrt ((2 - ∫ s in D.paramDomain, lam s) / 2))) := by
  let ρ : ℝ := 2 - ∫ s in D.paramDomain, lam s
  let K : ℝ := max ρ (1 + Real.sqrt (ρ / 2))
  rcases subsingleton_or_nontrivial H with _ | _
  · rw [ContinuousLinearMap.isKSpectralSet_iff_of_isCompact D.isBounded_domain.isCompact_closure]
    refine ⟨hA.trans subset_closure, fun p q _ ↦ ?_⟩
    have h0 : ContinuousLinearMap.ratEval A p q = 0 := Subsingleton.elim _ _
    have hK_nn : 0 ≤ K := le_max_of_le_right (by positivity)
    rw [h0, norm_zero]
    exact mul_nonneg hK_nn (Complex.uniformNormOn_nonneg _ _)
  · have hlam_int : IntegrableOn lam D.paramDomain volume :=
      D.integrableOn_of_bounded hlam_meas hlam_bdd
    obtain ⟨hρ_nn, _⟩ := D.norm_integral_modifiedDoubleLayerKernel hA hlam_int hN
    rw [ContinuousLinearMap.isKSpectralSet_iff_of_isCompact D.isBounded_domain.isCompact_closure]
    refine ⟨hA.trans subset_closure, fun p q hq ↦ ?_⟩
    let f : ℂ → ℂ := fun z ↦ p.eval z / q.eval z
    have hf_cont : ContinuousOn f (closure Ω) :=
      p.continuous.continuousOn.div q.continuous.continuousOn hq
    let M_f : ℝ := Complex.uniformNormOn f (closure Ω)
    have hM_nn : 0 ≤ M_f := Complex.uniformNormOn_nonneg f (closure Ω)
    rcases hM_nn.eq_or_lt with hM0 | hM_pos
    · have hf0 : ∀ z ∈ closure Ω, f z = 0 := fun z hz ↦ by
        have hle := Complex.norm_le_uniformNormOn_of_isCompact
          D.isBounded_domain.isCompact_closure hf_cont hz
        exact norm_le_zero_iff.mp (hle.trans hM0.symm.le)
      have hrat0 : ContinuousLinearMap.ratEval A p q = 0 := by
        rw [← D.operatorCauchy_ratEval hA p hq, D.operatorCauchy_def]
        have hint0 : ∫ s in D.paramDomain,
            (f (D.param s) * deriv D.param s) • resolvent A (D.param s) = 0 := by
          refine MeasureTheory.integral_eq_zero_of_ae
            (ae_restrict_of_forall_mem D.measurableSet_paramDomain fun s hs ↦ ?_)
          change (f (D.param s) * deriv D.param s) • resolvent A (D.param s) = 0
          rw [hf0 (D.param s) (D.param_mem_closure hs), zero_mul, zero_smul]
        rw [hint0, smul_zero]
      rw [hrat0, norm_zero]
      exact mul_nonneg (le_max_of_le_right (by positivity)) (Complex.uniformNormOn_nonneg _ _)
    · let p₁ : Polynomial ℂ := Polynomial.C (((M_f⁻¹ : ℝ) : ℂ)) * p
      let f₁ : ℂ → ℂ := fun z ↦ p₁.eval z / q.eval z
      have hf₁_eq : ∀ z : ℂ, f₁ z = ((M_f⁻¹ : ℝ) : ℂ) * f z := fun z ↦ by
        dsimp only [f₁, p₁, f]; simp [mul_div_assoc]
      have hf₁_cont : ContinuousOn f₁ (closure Ω) :=
        p₁.continuous.continuousOn.div q.continuous.continuousOn hq
      have hf₁_le1 : ∀ z ∈ closure Ω, ‖f₁ z‖ ≤ 1 := fun z hz ↦ by
        rw [hf₁_eq z, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hM_pos)]
        have hle := Complex.norm_le_uniformNormOn_of_isCompact
          D.isBounded_domain.isCompact_closure hf_cont hz
        exact (inv_mul_le_iff₀ hM_pos).mpr (by linarith)
      have hrat₁ : ContinuousLinearMap.ratEval A p₁ q =
          ((M_f⁻¹ : ℝ) : ℂ) • ContinuousLinearMap.ratEval A p q :=
        ContinuousLinearMap.ratEval_C_mul A ((M_f⁻¹ : ℝ) : ℂ) p q
      suffices hT₁_le : ‖ContinuousLinearMap.ratEval A p₁ q‖ ≤ K by
        rw [hrat₁, norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hM_pos)] at hT₁_le
        rw [mul_comm]
        exact (inv_mul_le_iff₀ hM_pos).mp hT₁_le
      by_contra hgt
      push Not at hgt
      let T : H →L[ℂ] H := ContinuousLinearMap.ratEval A p₁ q
      let Ttilde :
          InnerProductSpace.BerberianQuigleySpace ℂ H →L[ℂ]
            InnerProductSpace.BerberianQuigleySpace ℂ H :=
        T.berberianQuigleyMap
      let Ntilde :
          ℝ → (InnerProductSpace.BerberianQuigleySpace ℂ H →L[ℂ]
            InnerProductSpace.BerberianQuigleySpace ℂ H) :=
        fun s ↦ (D.modifiedDoubleLayerKernel A lam s).berberianQuigleyMap
      obtain ⟨x, hx_norm, hx_eig⟩ := T.exists_unit_adjoint_mul_self_apply_eq
      have hTtilde_norm : ‖Ttilde‖ = ‖T‖ := T.norm_berberianQuigleyMap
      let π_clm :
          (H →L[ℂ] H) →L[ℝ]
            (InnerProductSpace.BerberianQuigleySpace ℂ H →L[ℂ]
              InnerProductSpace.BerberianQuigleySpace ℂ H) :=
        LinearMap.mkContinuous
          { toFun := ContinuousLinearMap.berberianQuigleyMap
            map_add' := fun a b ↦ a.berberianQuigleyMap_add b
            map_smul' := fun r a ↦ by
              change (((r : ℝ) : ℂ) • a).berberianQuigleyMap =
                ((r : ℝ) : ℂ) • a.berberianQuigleyMap
              exact a.berberianQuigleyMap_smul ((r : ℝ) : ℂ) }
          1 fun a ↦ by simp
      have hN_int := D.integrableOn_modifiedDoubleLayerKernel hA hlam_int
      have hNtilde_int : IntegrableOn Ntilde D.paramDomain volume := π_clm.integrable_comp hN_int
      have hNtilde_pos : ∀ᵐ s ∂volume.restrict D.paramDomain, (Ntilde s).IsPositive := by
        filter_upwards [hN] with s hs
        exact (ContinuousLinearMap.isPositive_berberianQuigleyMap_iff _).mpr hs
      have hNtilde_mass : ∫ s in D.paramDomain, Ntilde s =
          ((ρ : ℝ) : ℂ) • (1 : InnerProductSpace.BerberianQuigleySpace ℂ H →L[ℂ]
            InnerProductSpace.BerberianQuigleySpace ℂ H) := by
        have hcomm := π_clm.integral_comp_comm hN_int
        change ∫ s in D.paramDomain, Ntilde s =
          (∫ s in D.paramDomain, D.modifiedDoubleLayerKernel A lam s).berberianQuigleyMap at hcomm
        rw [hcomm, D.integral_modifiedDoubleLayerKernel hA hlam_int,
          ContinuousLinearMap.berberianQuigleyMap_smul, ContinuousLinearMap.berberianQuigleyMap_one]
      have hpi_sub : ∀ A₁ A₂ : H →L[ℂ] H,
          (A₁ - A₂).berberianQuigleyMap = A₁.berberianQuigleyMap - A₂.berberianQuigleyMap :=
        fun A₁ A₂ ↦ by
          rw [sub_eq_add_neg, A₁.berberianQuigleyMap_add (-A₂), show -A₂ = (-1 : ℂ) • A₂ by simp,
            A₂.berberianQuigleyMap_smul (-1), neg_one_smul, ← sub_eq_add_neg]
      have hpi_pow : ∀ (B : H →L[ℂ] H) (k : ℕ),
          (B ^ k).berberianQuigleyMap = B.berberianQuigleyMap ^ k := by
        intro B k
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, pow_succ, ContinuousLinearMap.berberianQuigleyMap_mul, ih]
      let fn : ℕ → ℂ → ℂ := fun n z ↦ (p₁.eval z) ^ n / (q.eval z) ^ n
      have hfn_eq : ∀ (n : ℕ) (z : ℂ), fn n z = (f₁ z) ^ n := fun n z ↦ by
        dsimp only [fn, f₁]; rw [div_pow]
      let E_op : ℕ →
          InnerProductSpace.BerberianQuigleySpace ℂ H →L[ℂ]
            InnerProductSpace.BerberianQuigleySpace ℂ H :=
        fun k ↦ (D.remainderOp A lam (fn k)).berberianQuigleyMap
      have hq_sp : ∀ z ∈ spectrum ℂ A, q.eval z ≠ 0 :=
        fun z hz ↦ hq z (subset_closure (hA hz))
      have hE_comm : ∀ k : ℕ, E_op k * Ttilde = Ttilde * E_op k := by
        intro k
        have hfn_cont : ContinuousOn (fn k) (frontier Ω) :=
          ((p₁.continuous.continuousOn.pow k).div (q.continuous.continuousOn.pow k)
            fun z hz ↦ pow_ne_zero k (hq z hz)).mono frontier_subset_closure
        dsimp only [E_op, Ttilde, T]
        rw [← ContinuousLinearMap.berberianQuigleyMap_mul,
          ← ContinuousLinearMap.berberianQuigleyMap_mul,
          (D.remainderOp_comm_ratEval hA lam hfn_cont p₁ hq_sp).eq]
      have hE_pow_eq : ∀ k : ℕ,
          E_op k = (∫ s in D.paramDomain, star (f₁ (D.param s)) ^ k • Ntilde s) -
            Ttilde.adjoint ^ k := by
        intro k
        have hqk : ∀ z ∈ closure Ω, (q ^ k).eval z ≠ 0 := fun z hz ↦ by
          rw [Polynomial.eval_pow]; exact pow_ne_zero k (hq z hz)
        have hfn_poly : (fun z ↦ (p₁ ^ k).eval z / (q ^ k).eval z) = fn k := by
          ext z; simp [fn, Polynomial.eval_pow]
        have hrem := D.remainderOp_ratEval_eq hA hlam_int (p₁ ^ k) hqk
        rw [hfn_poly, ContinuousLinearMap.ratEval_pow A p₁ hq_sp k] at hrem
        dsimp only [E_op, Ttilde, T]
        rw [hrem, hpi_sub, ContinuousLinearMap.berberianQuigleyMap_adjoint, hpi_pow _ k]
        refine congrArg₂ (· - ·) ?_ ?_
        · have hint_k : IntegrableOn
              (fun s ↦ star (fn k (D.param s)) • D.modifiedDoubleLayerKernel A lam s)
              D.paramDomain volume :=
            integrableOn_smul_op D.measurableSet_paramDomain D.isCompact_paramDomain
              (continuous_star.comp_continuousOn
                (((p₁.continuous.continuousOn.pow k).div (q.continuous.continuousOn.pow k)
                  fun z hz ↦ pow_ne_zero k (hq z hz)).comp D.continuousOn_param
                  fun _ hs ↦ D.param_mem_closure hs)) hN_int
          have hc := (π_clm.integral_comp_comm hint_k).symm
          change (∫ s in D.paramDomain, star (fn k (D.param s)) •
            D.modifiedDoubleLayerKernel A lam s).berberianQuigleyMap =
            ∫ s in D.paramDomain, (star (fn k (D.param s)) •
              D.modifiedDoubleLayerKernel A lam s).berberianQuigleyMap at hc
          have heq_f : (∫ s in D.paramDomain,
              star (Polynomial.eval (D.param s) (p₁ ^ k) / Polynomial.eval (D.param s) (q ^ k)) •
                D.modifiedDoubleLayerKernel A lam s) =
              ∫ s in D.paramDomain,
                star (fn k (D.param s)) • D.modifiedDoubleLayerKernel A lam s := by
            refine setIntegral_congr_fun D.measurableSet_paramDomain fun s _ ↦ ?_
            have hp : Polynomial.eval (D.param s) (p₁ ^ k) / Polynomial.eval (D.param s) (q ^ k) =
                fn k (D.param s) := congrFun hfn_poly (D.param s)
            rw [hp]
          rw [heq_f, hc]
          refine setIntegral_congr_fun D.measurableSet_paramDomain fun s _ ↦ ?_
          rw [ContinuousLinearMap.berberianQuigleyMap_smul, hfn_eq k (D.param s), star_pow]
        · clear hqk hfn_poly hrem
          let B := (ContinuousLinearMap.ratEval A p₁ q).berberianQuigleyMap
          change (B ^ k).adjoint = B.adjoint ^ k
          induction k with
          | zero =>
            refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℂ fun v ↦ ?_
            simp [ContinuousLinearMap.adjoint_inner_left]
          | succ m ihm =>
            refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℂ fun v ↦ ?_
            have hL : ((B ^ (m + 1)).adjoint) u = (B ^ m * B).adjoint u := by rw [pow_succ]
            have hR : (B.adjoint ^ (m + 1)) u = B.adjoint ((B.adjoint ^ m) u) := by
              rw [pow_succ']; rfl
            have hmul : (B ^ m * B) v = (B ^ m) (B v) := rfl
            rw [hL, hR, ContinuousLinearMap.adjoint_inner_left, hmul,
              ← ContinuousLinearMap.adjoint_inner_left (B ^ m),
              ihm, ContinuousLinearMap.adjoint_inner_left]
      let C_E : ℝ := ((2 * Real.pi)⁻¹ * ∫ s in D.paramDomain, ‖resolvent A (D.param s)‖) +
        ∫ s in D.paramDomain, |lam s|
      have hCE_nn : 0 ≤ C_E := by
        dsimp only [C_E]
        have h1 : 0 ≤ ∫ s in D.paramDomain, ‖resolvent A (D.param s)‖ :=
          integral_nonneg fun _ ↦ norm_nonneg _
        have h2 : 0 ≤ ∫ s in D.paramDomain, |lam s| := integral_nonneg fun _ ↦ abs_nonneg _
        positivity
      have hE_norm_le : ∀ k : ℕ, ‖E_op (k + 1)‖ ≤ C_E := by
        intro k
        have hfn1_cont : ContinuousOn (fn (k + 1)) (closure Ω) :=
          (p₁.continuous.continuousOn.pow (k + 1)).div (q.continuous.continuousOn.pow (k + 1))
            fun z hz ↦ pow_ne_zero (k + 1) (hq z hz)
        have hfn1_le1 : ∀ z ∈ Ω, ‖fn (k + 1) z‖ ≤ 1 := fun z hz ↦ by
          rw [hfn_eq (k + 1) z, norm_pow]
          exact pow_le_one₀ (norm_nonneg _) (hf₁_le1 z (subset_closure hz))
        dsimp only [E_op]
        rw [ContinuousLinearMap.norm_berberianQuigleyMap]
        exact D.norm_remainderOp_le hA hlam_int hfn1_cont hfn1_le1
      have hx_eig' : (Ttilde.adjoint * Ttilde) x = ((‖Ttilde‖ ^ 2 : ℝ) : ℂ) • x := by
        rw [hTtilde_norm]; exact hx_eig
      have hgt' : max ρ (1 + Real.sqrt (ρ / 2)) < ‖Ttilde‖ := by
        rw [hTtilde_norm]; exact hgt
      exact not_gt_max_of_modifiedKernel_data D.measurableSet_paramDomain D.isCompact_paramDomain
        Ttilde Ntilde E_op (fun s ↦ f₁ (D.param s)) hρ_nn hCE_nn
        (hf₁_cont.comp D.continuousOn_param fun _ hs ↦ D.param_mem_closure hs)
        (fun s hs ↦ hf₁_le1 (D.param s) (D.param_mem_closure hs))
        hNtilde_int hNtilde_pos hNtilde_mass hE_comm hE_pow_eq hE_norm_le hx_norm hx_eig' hgt'

/-- **Remark ($\lambda \equiv 0$, line 223)**: when the unmodified double-layer potential kernel
$\mu(\sigma(s), A)$ is positive semi-definite a.e. on $\partial \omega$, $\rho = 2$ and
$\overline{\Omega}$ is a $2$-spectral set for $A$. -/
theorem isKSpectralSet_closure_two_of_doubleLayerKernel_isPositive
    {A : H →L[ℂ] H} (hA : spectrum ℂ A ⊆ Ω)
    (hM : ∀ᵐ s ∂volume.restrict D.paramDomain,
      (A.operatorDoubleLayerKernel (D.param s) (D.outwardNormal s)).IsPositive) :
    ContinuousLinearMap.IsKSpectralSet A (closure Ω) 2 := by
  have hN : ∀ᵐ s ∂volume.restrict D.paramDomain,
      (D.modifiedDoubleLayerKernel A (fun _ ↦ 0) s).IsPositive := by
    filter_upwards [hM] with s hs
    simpa [modifiedDoubleLayerKernel_def] using hs
  have hth := D.isKSpectralSet_closure_of_modifiedDoubleLayer_isPositive
    hA aestronglyMeasurable_const ⟨0, fun _ _ ↦ by simp⟩ hN
  have hK : max (2 - ∫ s in D.paramDomain, (0 : ℝ))
      (1 + Real.sqrt ((2 - ∫ s in D.paramDomain, (0 : ℝ)) / 2)) = 2 := by
    simp only [MeasureTheory.integral_zero, sub_zero,
      div_self (two_ne_zero (α := ℝ)), Real.sqrt_one]
    norm_num
  rwa [hK] at hth

end ModifiedKernelTheorem

end Complex.RectifiableBoundaryDomain

end Papers.arxiv_2609_22460
