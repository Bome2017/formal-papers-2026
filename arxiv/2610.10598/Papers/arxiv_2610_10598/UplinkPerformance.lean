module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vo Phi Son, Van-Dinh Nguyen, Nhan Thanh
   Nguyen, Tuan-Vu Truong, Symeon Shatzinotas, "Performance Analysis and Sensing-Aware Resource
   Allocation for Full-Duplex Massive MIMO ISCC Networks", arXiv:2610.10598,
   https://arxiv.org/abs/2610.10598. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Vo Phi Son, Van-Dinh Nguyen,
Nhan Thanh Nguyen, Tuan-Vu Truong, and Symeon Shatzinotas (S. Chatzinotas),
"Performance Analysis and Sensing-Aware Resource Allocation for Full-Duplex
Massive MIMO ISCC Networks", arXiv:2610.10598 (v1),
https://arxiv.org/abs/2610.10598. Original paper copyright (c) 2026 the
author(s), licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2610_10598/README.md.
-/

public import Papers.arxiv_2610_10598.SystemModel
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Uplink Communication Performance and Asymptotic Scaling Analysis

This module formalizes Section III-A (Communication Performance), Appendix A (Proof of Theorem 1),
and Appendix B (Proof of Remark 2) of Vo Phi Son, Van-Dinh Nguyen, Nhan Thanh Nguyen,
Tuan-Vu Truong, and Symeon Shatzinotas (S. Chatzinotas), *Performance Analysis and Sensing-Aware
Resource Allocation for Full-Duplex Massive MIMO ISCC Networks*
(`main_1stSubmission.tex`, `arXiv:2610.10598v1`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2610_10598`:

- **UatF uplink rate** (Section III-A): `uatfExpectedUplinkRate`, `uatfExpectedUplinkRate_def`,
  `uatfExpectedUplinkRate_pos`, `instCsiErrorInterf`, `instCsiErrorInterf_def`,
  `uatfBochnerUplinkRate`, `uatfBochnerUplinkRate_def`.
- **2D UPA spatial Dirichlet kernels** (Appendix A): `sum_centeredExp_eq_div_sin`,
  `norm_sq_sum_centeredExp_eq_upaDirichletKernel`,
  `norm_sq_inner_upaSteeringHoriz_eq_horizDirichletKernel`,
  `norm_sq_inner_upaSteeringVert_eq_vertDirichletKernel`, `inner_upaSteeringVec_eq_mul`,
  `norm_sq_inner_upaSteeringVec_eq_dirichletKernel_mul`.
- **Aligned unit beamformer & isotropic power** (Appendix A): `norm_alignedUnitBeamformer_apply`,
  `sum_norm_sq_alignedUnitBeamformer`, `targetResponseMatrix_mulVec_alignedUnitBeamformer`,
  `isotropicEchoPower_alignedUnitBeamformer`,
  `losSIMatrix_conjTranspose_mulVec_alignedUnitBeamformer`,
  `isotropicLosSIPower_alignedUnitBeamformer`.
- **Bochner-integral Theorem 1 & radar-power monotonicity** (Section III-A & Appendix A):
  `echo_add_rsi_expectation_eq_radarCrossInterf_mul`, `uatfExpectedUplinkRate_eq_mecUplinkRate`,
  `uatfExpectedUplinkRate_eq_commUplinkRate`, `integral_norm_sq_sqrt_mul`,
  `integral_norm_sq_dotProduct_of_isotropic`, `integral_norm_sq_dotProduct_of_indep_white`,
  `integral_instCsiErrorInterf_eq`, `integral_norm_sq_nlos_of_indep_unit`,
  `integral_cross_re_eq_zero_of_indep_zero_mean`, `integral_norm_sq_aligned_echo_eq`,
  `integral_norm_sq_aligned_ricianRSI_eq`, `theorem1_mecUplinkRate`, `theorem1_commUplinkRate`,
  `radarCrossInterf_mono_radarPower`, `radarCrossInterf_strictMono_radarPower`,
  `mecUplinkRate_antitone_radarPower`, `commUplinkRate_antitone_radarPower`,
  `mecUplinkRate_strictAnti_radarPower`, `commUplinkRate_strictAnti_radarPower`.
- **Asymptotic DoF & power-scaling limits** (Section III-A & Appendix B): `fixedPowerSinrSlope`,
  `fixedPowerSinrSlope_def`, `fixedPowerSinrSlope_pos`, `fixedPowerSinr`, `fixedPowerSinr_def`,
  `mecUplinkRate_eq_fixedPowerSinr`, `tendsto_fixedPowerSinr_div_nr`,
  `tendsto_mecUplinkRate_sub_log2_nr`, `scaledPowerLimitRate`, `scaledPowerLimitRate_def`,
  `tendsto_scaledPowerDesiredSignal`, `scaledPowerInterUserErrorInterf_eq_div`,
  `tendsto_scaledPowerInterUserErrorInterf`, `tendsto_mecUplinkRate_scaledPower`,
  `tendsto_commUplinkRate_scaledPower`, `scaledPowerLimitRate_lt_of_pos_radarCrossInterf`.

## Source correspondence

- Section III-A (`\label{sec_System_analysis}`, lines 128–171) & Appendix A
  (`\label{proof_uplink_rate}`, lines 624–650):
  - UatF uplink rate (`\label{eq:Rate_MC}`, lines 130–132): `uatfExpectedUplinkRate`,
    `instCsiErrorInterf`, `uatfBochnerUplinkRate`.
  - Theorem 1 (`\label{theorem_uplink_rate}`, lines 135–158; `\label{eq:up_link_rate}`) & Appendix A
    (`\label{eq:P_sen_decomposed}`, lines 634–637; `\label{eq:echo_power}`, lines 639–643):
    Dirichlet-kernel, beamformer, and Bochner-integral lemmas through `theorem1_mecUplinkRate` and
    `theorem1_commUplinkRate`.
  - Radar-power monotonicity (line 161): `mecUplinkRate_antitone_radarPower`,
    `commUplinkRate_antitone_radarPower`, `mecUplinkRate_strictAnti_radarPower`,
    `commUplinkRate_strictAnti_radarPower`.
- Remark 2 (`\label{remark_dof_limits}`, lines 162–171; `\label{eq:ultimate_upper_bound}`,
  lines 164–166) & Appendix B (`\label{proof_remark_dof}`, lines 652–668; displays,
  lines 654–666): `fixedPowerSinrSlope`, `fixedPowerSinr`, `tendsto_fixedPowerSinr_div_nr`,
  `tendsto_mecUplinkRate_sub_log2_nr`, `scaledPowerLimitRate`, `tendsto_scaledPowerDesiredSignal`,
  `tendsto_scaledPowerInterUserErrorInterf`, `tendsto_mecUplinkRate_scaledPower`,
  `tendsto_commUplinkRate_scaledPower`, `scaledPowerLimitRate_lt_of_pos_radarCrossInterf`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_10598

open MeasureTheory
open scoped BigOperators Matrix ComplexConjugate

/-! ### Section III-A: Expectation-Based UatF Uplink Rate -/

/-- Achievable uplink rate lower bound under use-and-then-forget (UatF) bounding in terms of the
expected desired signal power $E_{\mathrm{sig}} = \mathbb{E}[|\sqrt{p_k} s_k|^2]$, expected
inter-user CSI estimation-error interference $E_{\mathrm{ce}} = \mathbb{E}[I_k^{\mathtt{ce}}]$,
expected target-echo interference $E_{\mathrm{ec}} = \mathbb{E}[I_k^{\mathtt{ec}}]$, expected
residual self-interference $E_{\mathrm{rsi}} = \mathbb{E}[I_k^{\mathtt{rsi}}]$, and expected
post-combining AWGN power $E_{\mathrm{noise}} = \mathbb{E}[|\boldsymbol{u}_k^{\mathtt{H}}
\boldsymbol{n}_c|^2]$:
$R_k^{\mathtt{cp}} = B \log_2\left(1 + \frac{E_{\mathrm{sig}}}{E_{\mathrm{ce}} + E_{\mathrm{ec}} +
E_{\mathrm{rsi}} + E_{\mathrm{noise}}}\right)$. -/
noncomputable def uatfExpectedUplinkRate (B E_sig E_ce E_ec E_rsi E_noise : ℝ) : ℝ :=
  B * Real.logb 2 (1 + E_sig / (E_ce + E_ec + E_rsi + E_noise))

theorem uatfExpectedUplinkRate_def (B E_sig E_ce E_ec E_rsi E_noise : ℝ) :
    uatfExpectedUplinkRate B E_sig E_ce E_ec E_rsi E_noise =
      B * Real.logb 2 (1 + E_sig / (E_ce + E_ec + E_rsi + E_noise)) := by rfl

theorem uatfExpectedUplinkRate_pos {B E_sig E_ce E_ec E_rsi E_noise : ℝ}
    (hB : 0 < B) (hsig : 0 < E_sig) (hce : 0 ≤ E_ce) (hec : 0 ≤ E_ec)
    (hrsi : 0 ≤ E_rsi) (hnoise : 0 < E_noise) :
    0 < uatfExpectedUplinkRate B E_sig E_ce E_ec E_rsi E_noise := by
  rw [uatfExpectedUplinkRate_def]
  have : 0 < E_sig / (E_ce + E_ec + E_rsi + E_noise) := div_pos hsig (by linarith)
  exact mul_pos hB (Real.logb_pos (by norm_num) (by linarith))

/-! ### Appendix A: Centered Exponential Sum and 2D UPA Spatial Dirichlet Kernels -/

private theorem exp_I_sub_exp_neg_I (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (-Complex.I * (x : ℂ)) =
      2 * Complex.I * (Real.sin x : ℂ) := by
  rw [mul_comm Complex.I, show -Complex.I * (x : ℂ) = -(x : ℂ) * Complex.I by ring,
    Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    ← Complex.ofReal_sin]; ring

/-- Exact closed-form evaluation of the 1D centered complex exponential array sum:
$\sum_{n=1}^{N} \exp\left(j\pi\left(n - \frac{N+1}{2}\right)\Delta\right) =
\frac{\sin(N\pi\Delta/2)}{\sin(\pi\Delta/2)}$ whenever $\sin(\pi\Delta/2) \neq 0$. -/
theorem sum_centeredExp_eq_div_sin (N : ℕ) (Δ : ℝ) (hΔ : Real.sin (Real.pi * Δ / 2) ≠ 0) :
    ∑ n : Fin N, Complex.exp (Complex.I * Real.pi * centeredArrayOffset N n * Δ) =
      ((Real.sin ((N : ℝ) * Real.pi * Δ / 2) / Real.sin (Real.pi * Δ / 2) : ℝ) : ℂ) := by
  simp_rw [centeredArrayOffset_def]
  rw [Fin.sum_univ_eq_sum_range
    (fun k : ℕ ↦ Complex.exp (Complex.I * Real.pi * ↑((k : ℝ) + 1 - ((N : ℝ) + 1) / 2) * Δ))]
  set d : ℂ := Complex.exp (Complex.I * ↑(Real.pi * Δ / 2)) -
    Complex.exp (-Complex.I * ↑(Real.pi * Δ / 2))
  set f : ℕ → ℂ := fun k ↦ Complex.exp (Complex.I * Real.pi * ↑((k : ℝ) - (N : ℝ) / 2) * Δ)
  have hstep : ∀ k : ℕ,
      Complex.exp (Complex.I * Real.pi * ↑((k : ℝ) + 1 - ((N : ℝ) + 1) / 2) * Δ) * d =
        f (k + 1) - f k := fun k ↦ by
    dsimp [d, f]; rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    congr 1 <;> { congr 1; push_cast; ring }
  have htele : (∑ k ∈ Finset.range N,
      Complex.exp (Complex.I * Real.pi * ↑((k : ℝ) + 1 - ((N : ℝ) + 1) / 2) * Δ)) * d =
      f N - f 0 := by
    rw [Finset.sum_mul, Finset.sum_congr rfl (fun k _ ↦ hstep k), Finset.sum_range_sub]
  have hfN : f N - f 0 = 2 * Complex.I * (Real.sin ((N : ℝ) * Real.pi * Δ / 2) : ℂ) := by
    dsimp [f]
    rw [show Complex.I * Real.pi * ↑((N : ℝ) - (N : ℝ) / 2) * Δ =
        Complex.I * ↑((N : ℝ) * Real.pi * Δ / 2) by push_cast; ring,
      show Complex.I * Real.pi * ↑(((0 : ℕ) : ℝ) - (N : ℝ) / 2) * Δ =
        -Complex.I * ↑((N : ℝ) * Real.pi * Δ / 2) by push_cast; ring, exp_I_sub_exp_neg_I]
  dsimp [d] at htele; rw [exp_I_sub_exp_neg_I, hfN] at htele
  have hsinC : (Real.sin (Real.pi * Δ / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ
  rw [Complex.ofReal_div]
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hsinC)
  rw [htele, mul_left_comm, div_mul_cancel₀ _ hsinC]

/-- The squared norm of the 1D centered complex exponential array sum equals the spatial Dirichlet
kernel $\left[\frac{\sin(N\pi\Delta/2)}{\sin(\pi\Delta/2)}\right]^2$ whenever
$\sin(\pi\Delta/2) \neq 0$. -/
theorem norm_sq_sum_centeredExp_eq_upaDirichletKernel (N : ℕ) (Δ : ℝ)
    (hΔ : Real.sin (Real.pi * Δ / 2) ≠ 0) :
    ‖∑ n : Fin N, Complex.exp (Complex.I * Real.pi * centeredArrayOffset N n * Δ)‖ ^ 2 =
      upaDirichletKernel N Δ := by
  rw [sum_centeredExp_eq_div_sin N Δ hΔ, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    upaDirichletKernel_def]

private theorem star_exp_mul_exp (a b c : ℝ) :
    star (Complex.exp (Complex.I * Real.pi * a * b)) *
      Complex.exp (Complex.I * Real.pi * a * c) =
      Complex.exp (Complex.I * Real.pi * a * ((c - b : ℝ) : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; congr 1; simp; ring

/-- The squared magnitude of the inner product between the horizontal UPA steering vectors at
$(\theta_{\mathtt{SI}},\phi_{\mathtt{SI}})$ and $(\theta,\phi)$ equals the horizontal Dirichlet
kernel $\mathcal{D}_{\mathtt{H}}(\theta,\phi)$. -/
theorem norm_sq_inner_upaSteeringHoriz_eq_horizDirichletKernel
    (N_th : ℕ) (θ φ θ_SI φ_SI : ℝ)
    (hΔ : Real.sin (Real.pi * (Real.sin θ * Real.sin φ - Real.sin θ_SI * Real.sin φ_SI) / 2) ≠ 0) :
    ‖∑ n : Fin N_th, star (upaSteeringHoriz N_th θ_SI φ_SI n) * upaSteeringHoriz N_th θ φ n‖ ^ 2 =
      horizDirichletKernel N_th θ φ θ_SI φ_SI := by
  have hterm : ∀ n : Fin N_th, star (upaSteeringHoriz N_th θ_SI φ_SI n) *
      upaSteeringHoriz N_th θ φ n = Complex.exp (Complex.I * Real.pi * centeredArrayOffset N_th n *
        ((Real.sin θ * Real.sin φ - Real.sin θ_SI * Real.sin φ_SI : ℝ) : ℂ)) := fun _ ↦ by
    simp_rw [upaSteeringHoriz_def]; exact_mod_cast star_exp_mul_exp _ _ _
  simp_rw [hterm, horizDirichletKernel_def]
  exact norm_sq_sum_centeredExp_eq_upaDirichletKernel N_th _ hΔ

/-- The squared magnitude of the inner product between the vertical UPA steering vectors at
$\phi_{\mathtt{SI}}$ and $\phi$ equals the vertical Dirichlet kernel
$\mathcal{D}_{\mathtt{V}}(\phi)$. -/
theorem norm_sq_inner_upaSteeringVert_eq_vertDirichletKernel
    (N_tv : ℕ) (φ φ_SI : ℝ)
    (hΔ : Real.sin (Real.pi * (Real.cos φ - Real.cos φ_SI) / 2) ≠ 0) :
    ‖∑ q : Fin N_tv, star (upaSteeringVert N_tv φ_SI q) * upaSteeringVert N_tv φ q‖ ^ 2 =
      vertDirichletKernel N_tv φ φ_SI := by
  have hterm : ∀ q : Fin N_tv, star (upaSteeringVert N_tv φ_SI q) * upaSteeringVert N_tv φ q =
      Complex.exp (Complex.I * Real.pi * centeredArrayOffset N_tv q *
        ((Real.cos φ - Real.cos φ_SI : ℝ) : ℂ)) := fun _ ↦ by
    simp_rw [upaSteeringVert_def]; exact_mod_cast star_exp_mul_exp _ _ _
  simp_rw [hterm, vertDirichletKernel_def]
  exact norm_sq_sum_centeredExp_eq_upaDirichletKernel N_tv _ hΔ

/-- Kronecker inner-product factorization of the 2D UPA steering vector into horizontal and
vertical sub-array inner products:
$\boldsymbol{a}_{\mathtt{t}}^{\mathtt{H}}(\theta_{\mathtt{SI}},\phi_{\mathtt{SI}})
\boldsymbol{a}_{\mathtt{t}}(\theta,\phi) =
\left(\boldsymbol{a}_{\mathtt{t},\mathtt{h}}^{\mathtt{H}}(\theta_{\mathtt{SI}},\phi_{\mathtt{SI}})
\boldsymbol{a}_{\mathtt{t},\mathtt{h}}(\theta,\phi)\right)
\left(\boldsymbol{a}_{\mathtt{t},\mathtt{v}}^{\mathtt{H}}(\phi_{\mathtt{SI}})
\boldsymbol{a}_{\mathtt{t},\mathtt{v}}(\phi)\right)$. -/
theorem inner_upaSteeringVec_eq_mul (N_th N_tv : ℕ) (θ φ θ_SI φ_SI : ℝ) :
    ∑ p : Fin N_th × Fin N_tv,
      star (upaSteeringVec N_th N_tv θ_SI φ_SI p) * upaSteeringVec N_th N_tv θ φ p =
      (∑ n : Fin N_th, star (upaSteeringHoriz N_th θ_SI φ_SI n) * upaSteeringHoriz N_th θ φ n) *
      (∑ q : Fin N_tv, star (upaSteeringVert N_tv φ_SI q) * upaSteeringVert N_tv φ q) := by
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  simp_rw [upaSteeringVec_def]; rw [star_mul]; ring

/-- The squared magnitude of the 2D UPA steering inner product
$|\boldsymbol{a}_{\mathtt{t}}^{\mathtt{H}}(\theta_{\mathtt{SI}},\phi_{\mathtt{SI}})
\boldsymbol{a}_{\mathtt{t}}(\theta,\phi)|^2$ factorizes into the product of the horizontal and
vertical Dirichlet kernels
$\mathcal{D}_{\mathtt{H}}(\theta,\phi)\mathcal{D}_{\mathtt{V}}(\phi)$. -/
theorem norm_sq_inner_upaSteeringVec_eq_dirichletKernel_mul
    (N_th N_tv : ℕ) (θ φ θ_SI φ_SI : ℝ)
    (hH : Real.sin (Real.pi * (Real.sin θ * Real.sin φ - Real.sin θ_SI * Real.sin φ_SI) / 2) ≠ 0)
    (hV : Real.sin (Real.pi * (Real.cos φ - Real.cos φ_SI) / 2) ≠ 0) :
    ‖∑ p : Fin N_th × Fin N_tv,
      star (upaSteeringVec N_th N_tv θ_SI φ_SI p) * upaSteeringVec N_th N_tv θ φ p‖ ^ 2 =
      horizDirichletKernel N_th θ φ θ_SI φ_SI * vertDirichletKernel N_tv φ φ_SI := by
  rw [inner_upaSteeringVec_eq_mul, norm_mul, mul_pow,
    norm_sq_inner_upaSteeringHoriz_eq_horizDirichletKernel N_th θ φ θ_SI φ_SI hH,
    norm_sq_inner_upaSteeringVert_eq_vertDirichletKernel N_tv φ φ_SI hV]

/-! ### Appendix A: Aligned Unit Transmit Beamformer and Isotropic Power Evaluations -/

theorem norm_alignedUnitBeamformer_apply
    (N_th N_tv : ℕ) (θ φ : ℝ) (p : Fin N_th × Fin N_tv) :
    ‖alignedUnitBeamformer N_th N_tv θ φ p‖ = 1 / Real.sqrt (N_th * N_tv : ℝ) := by
  rw [alignedUnitBeamformer_apply, norm_mul, norm_upaSteeringVec_apply, mul_one, norm_div,
    norm_one, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- The aligned unit transmit beamformer $\tilde{\boldsymbol{w}}$ has unit Euclidean norm
$\|\tilde{\boldsymbol{w}}\|^2 = 1$ whenever $N_{\mathtt{t},\mathtt{h}} > 0$ and
$N_{\mathtt{t},\mathtt{v}} > 0$. -/
theorem sum_norm_sq_alignedUnitBeamformer {N_th N_tv : ℕ}
    (hNth : 0 < N_th) (hNtv : 0 < N_tv) (θ φ : ℝ) :
    ∑ p : Fin N_th × Fin N_tv, ‖alignedUnitBeamformer N_th N_tv θ φ p‖ ^ 2 = 1 := by
  have hNt_pos : 0 < (N_th * N_tv : ℝ) := by positivity
  simp only [norm_alignedUnitBeamformer_apply, div_pow, one_pow, Real.sq_sqrt hNt_pos.le,
    Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul]
  exact mul_one_div_cancel (ne_of_gt hNt_pos)

/-- Applying the two-way target response matrix $\boldsymbol{G}(\theta,\phi) =
\boldsymbol{a}_{\mathtt{r}}(\theta,\phi)\boldsymbol{a}_{\mathtt{t}}^{\mathtt{H}}(\theta,\phi)$
to the aligned unit transmit beamformer $\tilde{\boldsymbol{w}} =
\frac{1}{\sqrt{N_{\mathtt{t}}}}\boldsymbol{a}_{\mathtt{t}}(\theta,\phi)$ yields
$\boldsymbol{G}(\theta,\phi)\tilde{\boldsymbol{w}} =
\sqrt{N_{\mathtt{t}}}\,\boldsymbol{a}_{\mathtt{r}}(\theta,\phi)$. -/
theorem targetResponseMatrix_mulVec_alignedUnitBeamformer
    {N_rh N_rv N_th N_tv : ℕ} (hNth : 0 < N_th) (hNtv : 0 < N_tv) (θ φ : ℝ) :
    (targetResponseMatrix N_rh N_rv N_th N_tv θ φ).mulVec
      (alignedUnitBeamformer N_th N_tv θ φ) =
      fun r ↦ (Real.sqrt (N_th * N_tv : ℝ) : ℂ) * upaSteeringVec N_rh N_rv θ φ r := by
  ext r
  simp only [Matrix.mulVec, dotProduct, targetResponseMatrix_apply, alignedUnitBeamformer_def]
  have hterm : ∀ t : Fin N_th × Fin N_tv,
      upaSteeringVec N_rh N_rv θ φ r * star (upaSteeringVec N_th N_tv θ φ t) *
        ((1 / Real.sqrt (N_th * N_tv : ℝ) : ℂ) * upaSteeringVec N_th N_tv θ φ t) =
        upaSteeringVec N_rh N_rv θ φ r * (1 / Real.sqrt (N_th * N_tv : ℝ) : ℂ) *
          (star (upaSteeringVec N_th N_tv θ φ t) * upaSteeringVec N_th N_tv θ φ t) := fun _ ↦ by
    ring
  simp_rw [hterm, ← Finset.mul_sum, sum_star_mul_self_upaSteeringVec]
  have hNt_pos : 0 < (N_th * N_tv : ℝ) := by positivity
  have hR : (1 / Real.sqrt (N_th * N_tv : ℝ)) * (N_th * N_tv : ℝ) =
      Real.sqrt (N_th * N_tv : ℝ) := by
    nth_rw 2 [← Real.mul_self_sqrt hNt_pos.le]
    rw [← mul_assoc, one_div_mul_cancel (ne_of_gt (Real.sqrt_pos.mpr hNt_pos)), one_mul]
  rw [mul_assoc, show (1 / (Real.sqrt (N_th * N_tv : ℝ) : ℂ)) * (N_th * N_tv : ℂ) =
    (Real.sqrt (N_th * N_tv : ℝ) : ℂ) by exact_mod_cast hR, mul_comm]

/-- Isotropic combining evaluation of the normalized target-echo power:
$\frac{1}{N_{\mathtt{r}}}\|\boldsymbol{G}(\theta,\phi)\tilde{\boldsymbol{w}}\|^2 =
\frac{1}{N_{\mathtt{r}}}\|\sqrt{N_{\mathtt{t}}}\,\boldsymbol{a}_{\mathtt{r}}(\theta,\phi)\|^2 =
N_{\mathtt{t}}$. -/
theorem isotropicEchoPower_alignedUnitBeamformer
    {N_rh N_rv N_th N_tv : ℕ} (hNrh : 0 < N_rh) (hNrv : 0 < N_rv)
    (hNth : 0 < N_th) (hNtv : 0 < N_tv) (θ φ : ℝ) :
    (1 / (N_rh * N_rv : ℝ)) * (∑ r : Fin N_rh × Fin N_rv,
      ‖(targetResponseMatrix N_rh N_rv N_th N_tv θ φ).mulVec
        (alignedUnitBeamformer N_th N_tv θ φ) r‖ ^ 2) = (N_th * N_tv : ℝ) := by
  rw [targetResponseMatrix_mulVec_alignedUnitBeamformer hNth hNtv θ φ]
  have hNt_pos : 0 < (N_th * N_tv : ℝ) := by positivity
  have hNr_pos : 0 < (N_rh * N_rv : ℝ) := by positivity
  simp only [norm_mul, norm_upaSteeringVec_apply, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hNt_pos.le, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  rw [← mul_assoc, one_div_mul_cancel (ne_of_gt hNr_pos), one_mul]

/-- Action of the conjugate-transposed line-of-sight self-interference matrix
$(\boldsymbol{G}_{\mathtt{SI}}^{\mathtt{LoS}})^{\mathtt{H}} =
\boldsymbol{a}_{\mathtt{r}}(\theta_{\mathtt{SI}},\phi_{\mathtt{SI}})
\boldsymbol{a}_{\mathtt{t}}^{\mathtt{H}}(\theta_{\mathtt{SI}},\phi_{\mathtt{SI}})$ on the aligned
unit transmit beamformer $\tilde{\boldsymbol{w}} =
\frac{1}{\sqrt{N_{\mathtt{t}}}}\boldsymbol{a}_{\mathtt{t}}(\theta,\phi)$. -/
theorem losSIMatrix_conjTranspose_mulVec_alignedUnitBeamformer
    (N_rh N_rv N_th N_tv : ℕ) (θ φ θ_SI φ_SI : ℝ) :
    (targetResponseMatrix N_th N_tv N_rh N_rv θ_SI φ_SI).conjTranspose.mulVec
      (alignedUnitBeamformer N_th N_tv θ φ) =
      fun r ↦ upaSteeringVec N_rh N_rv θ_SI φ_SI r * (1 / Real.sqrt (N_th * N_tv : ℝ) : ℂ) *
        (∑ t : Fin N_th × Fin N_tv,
          star (upaSteeringVec N_th N_tv θ_SI φ_SI t) * upaSteeringVec N_th N_tv θ φ t) := by
  ext r
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, targetResponseMatrix_apply,
    alignedUnitBeamformer_apply, star_mul, star_star]
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Isotropic combining evaluation of the line-of-sight residual self-interference power under the
aligned unit transmit beamformer:
$\frac{1}{N_{\mathtt{r}}}\|(\boldsymbol{G}_{\mathtt{SI}}^{\mathtt{LoS}})^{\mathtt{H}}
\tilde{\boldsymbol{w}}\|^2 =
\frac{\mathcal{D}_{\mathtt{H}}(\theta,\phi)\mathcal{D}_{\mathtt{V}}(\phi)}{N_{\mathtt{t}}}$. -/
theorem isotropicLosSIPower_alignedUnitBeamformer
    {N_rh N_rv N_th N_tv : ℕ} (hNrh : 0 < N_rh) (hNrv : 0 < N_rv)
    (hNth : 0 < N_th) (hNtv : 0 < N_tv) (θ φ θ_SI φ_SI : ℝ)
    (hH : Real.sin (Real.pi * (Real.sin θ * Real.sin φ - Real.sin θ_SI * Real.sin φ_SI) / 2) ≠ 0)
    (hV : Real.sin (Real.pi * (Real.cos φ - Real.cos φ_SI) / 2) ≠ 0) :
    (1 / (N_rh * N_rv : ℝ)) * (∑ r : Fin N_rh × Fin N_rv,
      ‖(targetResponseMatrix N_th N_tv N_rh N_rv θ_SI φ_SI).conjTranspose.mulVec
        (alignedUnitBeamformer N_th N_tv θ φ) r‖ ^ 2) =
      horizDirichletKernel N_th θ φ θ_SI φ_SI * vertDirichletKernel N_tv φ φ_SI /
        (N_th * N_tv : ℝ) := by
  rw [losSIMatrix_conjTranspose_mulVec_alignedUnitBeamformer]
  have hNt_pos : 0 < (N_th * N_tv : ℝ) := by positivity
  have hNr_pos : 0 < (N_rh * N_rv : ℝ) := by positivity
  simp only [norm_mul, norm_upaSteeringVec_apply, one_mul, norm_div, norm_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt hNt_pos.le,
    norm_sq_inner_upaSteeringVec_eq_dirichletKernel_mul N_th N_tv θ φ θ_SI φ_SI hH hV,
    one_div_mul_eq_div, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul]
  exact mul_div_cancel_left₀ _ (ne_of_gt hNr_pos)

/-! ### Section III-A & Appendix A: Closed-Form UatF Rate Reduction and Monotonicity -/

/-- Combining the evaluated target-echo interference expectation
$\mathbb{E}[I_k^{\mathtt{ec}}] = \rho|\alpha|^2 N_{\mathtt{t}}\mathbb{E}[\|\boldsymbol{u}_k\|^2]$
and Rician residual self-interference expectation
$\mathbb{E}[I_k^{\mathtt{rsi}}] = \left(\frac{\rho\chi_{\mathtt{SI}}\kappa_{\mathtt{SI}}}
{\kappa_{\mathtt{SI}}+1}\frac{\mathcal{D}_{\mathtt{H}}\mathcal{D}_{\mathtt{V}}}{N_{\mathtt{t}}} +
\frac{\rho\chi_{\mathtt{SI}}}{\kappa_{\mathtt{SI}}+1}\right)\mathbb{E}[\|\boldsymbol{u}_k\|^2]$
yields $\mathbb{E}[I_k^{\mathtt{ec}}] + \mathbb{E}[I_k^{\mathtt{rsi}}] =
I^{\mathtt{se}}(\rho)\mathbb{E}[\|\boldsymbol{u}_k\|^2]$. -/
theorem echo_add_rsi_expectation_eq_radarCrossInterf_mul
    (N_t : ℕ) (α_sq χ_SI κ_SI D_H D_V ρ E_norm_u_sq : ℝ) :
    ρ * α_sq * (N_t : ℝ) * E_norm_u_sq +
      (ρ * χ_SI * κ_SI / (κ_SI + 1) * (D_H * D_V / (N_t : ℝ)) +
        ρ * χ_SI / (κ_SI + 1)) * E_norm_u_sq =
      radarCrossInterf N_t α_sq χ_SI κ_SI D_H D_V ρ * E_norm_u_sq := by
  rw [radarCrossInterf_def]; simp only [div_eq_mul_inv, mul_inv]; ring

private theorem uatfExpectedUplinkRate_eq_uplinkRateFormula
    (B p_u dof ξ_u I_er : ℝ) (N_t : ℕ) (α_sq χ_SI κ_SI D_H D_V ρ σ_c_sq : ℝ)
    (E_sig E_ce E_ec E_rsi E_noise E_norm_u_sq : ℝ)
    (h_sig : E_sig = p_u) (h_ce : E_ce = I_er * E_norm_u_sq)
    (h_ec : E_ec = ρ * α_sq * (N_t : ℝ) * E_norm_u_sq)
    (h_rsi : E_rsi = (ρ * χ_SI * κ_SI / (κ_SI + 1) * (D_H * D_V / (N_t : ℝ)) +
      ρ * χ_SI / (κ_SI + 1)) * E_norm_u_sq)
    (h_noise : E_noise = σ_c_sq * E_norm_u_sq)
    (h_wishart : 1 / E_norm_u_sq = dof * ξ_u) (h_norm_ne : E_norm_u_sq ≠ 0) :
    uatfExpectedUplinkRate B E_sig E_ce E_ec E_rsi E_noise =
      uplinkRateFormula B p_u dof ξ_u I_er
        (radarCrossInterf N_t α_sq χ_SI κ_SI D_H D_V ρ) σ_c_sq := by
  rw [uatfExpectedUplinkRate_def, uplinkRateFormula_def, h_sig, h_ce, h_ec, h_rsi, h_noise]
  have hse := echo_add_rsi_expectation_eq_radarCrossInterf_mul
    N_t α_sq χ_SI κ_SI D_H D_V ρ E_norm_u_sq
  have hden : I_er * E_norm_u_sq + ρ * α_sq * (N_t : ℝ) * E_norm_u_sq +
      (ρ * χ_SI * κ_SI / (κ_SI + 1) * (D_H * D_V / (N_t : ℝ)) +
        ρ * χ_SI / (κ_SI + 1)) * E_norm_u_sq + σ_c_sq * E_norm_u_sq =
      (I_er + radarCrossInterf N_t α_sq χ_SI κ_SI D_H D_V ρ + σ_c_sq) * E_norm_u_sq := by linarith
  have hnum : p_u = (p_u * dof * ξ_u) * E_norm_u_sq := by
    have h1 : 1 = dof * ξ_u * E_norm_u_sq := (div_eq_iff h_norm_ne).mp h_wishart
    rw [show (p_u * dof * ξ_u) * E_norm_u_sq = p_u * (dof * ξ_u * E_norm_u_sq) by ring, ← h1,
      mul_one]
  rw [hden]; nth_rw 1 [hnum]; rw [mul_div_mul_right _ _ h_norm_ne]

section ExpectedRateReduction

variable {K_MEC K_com : Type*} [Fintype K_MEC] [Fintype K_com]
  (B : ℝ) (N_r N_t : ℕ) (p_MEC ε_MEC : K_MEC → ℝ) (p_com ε_com : K_com → ℝ)
  (α_sq χ_SI κ_SI D_H D_V ρ σ_c_sq E_sig E_ce E_ec E_rsi E_noise E_norm_u_sq : ℝ)
  (h_ce : E_ce = interUserErrorInterf p_MEC ε_MEC p_com ε_com * E_norm_u_sq)
  (h_ec : E_ec = ρ * α_sq * (N_t : ℝ) * E_norm_u_sq)
  (h_rsi : E_rsi = (ρ * χ_SI * κ_SI / (κ_SI + 1) * (D_H * D_V / (N_t : ℝ)) +
    ρ * χ_SI / (κ_SI + 1)) * E_norm_u_sq)
  (h_noise : E_noise = σ_c_sq * E_norm_u_sq) (h_norm_ne : E_norm_u_sq ≠ 0)

include h_ce h_ec h_rsi h_noise h_norm_ne

/-- Reduction of the expectation-based UatF uplink rate formula to the closed-form MEC offloading
rate $R_k^{\mathtt{cp}}(\boldsymbol{p},\rho)$ under the evaluated signal, CSI-error, target-echo,
Rician RSI, and AWGN expectations together with the zero-forcing inverse-Wishart identity
$1/\mathbb{E}[\|\boldsymbol{u}_k\|^2] = (N_{\mathtt{r}} - K)\xi_k$. -/
theorem uatfExpectedUplinkRate_eq_mecUplinkRate (ξ_MEC : K_MEC → ℝ) (k : K_MEC)
    (h_sig : E_sig = p_MEC k) (h_wishart : 1 / E_norm_u_sq =
      ((N_r : ℝ) - ((Fintype.card K_MEC + Fintype.card K_com : ℕ) : ℝ)) * ξ_MEC k) :
    uatfExpectedUplinkRate B E_sig E_ce E_ec E_rsi E_noise =
      mecUplinkRate B N_r N_t p_MEC ξ_MEC ε_MEC p_com ε_com α_sq χ_SI κ_SI D_H D_V ρ σ_c_sq k := by
  rw [mecUplinkRate_def]; apply uatfExpectedUplinkRate_eq_uplinkRateFormula <;> assumption

/-- Symmetrical reduction of the expectation-based UatF uplink rate formula to the closed-form
communication user rate $R_{k'}^{\mathtt{cm}}(\boldsymbol{p},\rho)$ under the evaluated
expectations and the zero-forcing inverse-Wishart identity
$1/\mathbb{E}[\|\boldsymbol{u}_{k'}\|^2] = (N_{\mathtt{r}} - K)\xi_{k'}$. -/
theorem uatfExpectedUplinkRate_eq_commUplinkRate (ξ_com : K_com → ℝ) (k' : K_com)
    (h_sig : E_sig = p_com k') (h_wishart : 1 / E_norm_u_sq =
      ((N_r : ℝ) - ((Fintype.card K_MEC + Fintype.card K_com : ℕ) : ℝ)) * ξ_com k') :
    uatfExpectedUplinkRate B E_sig E_ce E_ec E_rsi E_noise =
      commUplinkRate B N_r N_t p_MEC ε_MEC p_com ξ_com ε_com
        α_sq χ_SI κ_SI D_H D_V ρ σ_c_sq k' := by
  rw [commUplinkRate_def]; apply uatfExpectedUplinkRate_eq_uplinkRateFormula <;> assumption

end ExpectedRateReduction

/-! ### Section III-A & Appendix A: Bochner-Integral Theorem 1 -/

/-- Instantaneous inter-user interference power caused by CSI estimation errors:
$I_k^{\mathtt{ce}} = \sum_{j \in \mathcal{K}_{\mathtt{MEC}}} p_j |\boldsymbol{u}_k^{\mathtt{H}}
\boldsymbol{e}_j|^2 + \sum_{k' \in \mathcal{K}_{\mathtt{com}}} p_{k'}
|\boldsymbol{u}_k^{\mathtt{H}} \boldsymbol{e}_{k'}|^2$. -/
noncomputable def instCsiErrorInterf {Idx_r K_MEC K_com : Type*} [Fintype Idx_r]
    [Fintype K_MEC] [Fintype K_com] (p_MEC : K_MEC → ℝ) (p_com : K_com → ℝ)
    (e_MEC : K_MEC → Idx_r → ℂ) (e_com : K_com → Idx_r → ℂ) (u_k : Idx_r → ℂ) : ℝ :=
  (∑ j : K_MEC, p_MEC j * ‖star u_k ⬝ᵥ e_MEC j‖ ^ 2) +
  (∑ k' : K_com, p_com k' * ‖star u_k ⬝ᵥ e_com k'‖ ^ 2)

theorem instCsiErrorInterf_def {Idx_r K_MEC K_com : Type*} [Fintype Idx_r]
    [Fintype K_MEC] [Fintype K_com] (p_MEC : K_MEC → ℝ) (p_com : K_com → ℝ)
    (e_MEC : K_MEC → Idx_r → ℂ) (e_com : K_com → Idx_r → ℂ) (u_k : Idx_r → ℂ) :
    instCsiErrorInterf p_MEC p_com e_MEC e_com u_k =
      (∑ j : K_MEC, p_MEC j * ‖star u_k ⬝ᵥ e_MEC j‖ ^ 2) +
      (∑ k' : K_com, p_com k' * ‖star u_k ⬝ᵥ e_com k'‖ ^ 2) := by rfl

/-- Use-and-then-forget (UatF) achievable uplink rate on a measure space $(\Omega,\mu)$
evaluated from Bochner integrals of the desired signal power, instantaneous CSI-error
interference power, target-echo interference power, residual self-interference power, and
post-combining AWGN power. -/
noncomputable def uatfBochnerUplinkRate {Ω : Type*} [MeasurableSpace Ω] (B : ℝ) (μ : Measure Ω)
    (sig : Ω → ℂ) (ce : Ω → ℝ) (ec rsi noise : Ω → ℂ) : ℝ :=
  uatfExpectedUplinkRate B (∫ ω, ‖sig ω‖ ^ 2 ∂μ) (∫ ω, ce ω ∂μ)
    (∫ ω, ‖ec ω‖ ^ 2 ∂μ) (∫ ω, ‖rsi ω‖ ^ 2 ∂μ) (∫ ω, ‖noise ω‖ ^ 2 ∂μ)

theorem uatfBochnerUplinkRate_def {Ω : Type*} [MeasurableSpace Ω] (B : ℝ) (μ : Measure Ω)
    (sig : Ω → ℂ) (ce : Ω → ℝ) (ec rsi noise : Ω → ℂ) :
    uatfBochnerUplinkRate B μ sig ce ec rsi noise =
      uatfExpectedUplinkRate B (∫ ω, ‖sig ω‖ ^ 2 ∂μ) (∫ ω, ce ω ∂μ)
        (∫ ω, ‖ec ω‖ ^ 2 ∂μ) (∫ ω, ‖rsi ω‖ ^ 2 ∂μ) (∫ ω, ‖noise ω‖ ^ 2 ∂μ) := by rfl

/-- Desired-signal power evaluation: for transmit power $p \ge 0$ and a unit-power symbol
$\mathbb{E}[|s|^2] = 1$, $\mathbb{E}[|\sqrt{p}\,s|^2] = p$. -/
theorem integral_norm_sq_sqrt_mul {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {p : ℝ} (hp : 0 ≤ p) (s : Ω → ℂ) (hs : ∫ ω, ‖s ω‖ ^ 2 ∂μ = 1) :
    ∫ ω, ‖(Real.sqrt p : ℂ) * s ω‖ ^ 2 ∂μ = p := by
  have hrew : ∀ ω, ‖(Real.sqrt p : ℂ) * s ω‖ ^ 2 = p * ‖s ω‖ ^ 2 := fun ω ↦ by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg p),
      Real.sq_sqrt hp]
  simp_rw [hrew, integral_const_mul, hs, mul_one]

private theorem star_mul_self_eq_ofReal_norm_sq (z : ℂ) :
    star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem ofReal_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) :
    ((∫ ω, f ω ∂μ : ℝ) : ℂ) = ∫ ω, (f ω : ℂ) ∂μ :=
  (integral_ofReal (𝕜 := ℂ)).symm

private theorem integrable_norm_sq_of_integrable_star_mul {Ω Idx_r : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (u : Ω → Idx_r → ℂ)
    (h_int : ∀ r₁ r₂, Integrable (fun ω ↦ star (u ω r₁) * u ω r₂) μ) (r : Idx_r) :
    Integrable (fun ω ↦ ‖u ω r‖ ^ 2) μ := by
  simpa only [Function.comp_def, Complex.reCLM_apply, star_mul_self_eq_ofReal_norm_sq,
    Complex.ofReal_re] using Complex.reCLM.integrable_comp (h_int r r)

private theorem ofReal_norm_sq_dotProduct {Idx_r : Type*} [Fintype Idx_r] (u v : Idx_r → ℂ) :
    ((‖star u ⬝ᵥ v‖ ^ 2 : ℝ) : ℂ) =
      ∑ r₁ : Idx_r, ∑ r₂ : Idx_r, (star (u r₁) * u r₂) * (v r₁ * star (v r₂)) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def]
  simp only [dotProduct, Pi.star_apply, star_sum, star_mul, star_star, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ by ring

private theorem integrable_norm_sq_dotProduct_of_entries {Ω Idx_r : Type*} [MeasurableSpace Ω]
    [Fintype Idx_r] (μ : Measure Ω) (u v : Ω → Idx_r → ℂ)
    (h_int_uv : ∀ r₁ r₂,
      Integrable (fun ω ↦ (star (u ω r₁) * u ω r₂) * (v ω r₁ * star (v ω r₂))) μ) :
    Integrable (fun ω ↦ ‖star (u ω) ⬝ᵥ v ω‖ ^ 2) μ := by
  have hC : Integrable (fun ω ↦ ((‖star (u ω) ⬝ᵥ v ω‖ ^ 2 : ℝ) : ℂ)) μ := by
    simp_rw [ofReal_norm_sq_dotProduct]
    exact integrable_finsetSum Finset.univ fun r₁ _ ↦
      integrable_finsetSum Finset.univ fun r₂ _ ↦ h_int_uv r₁ r₂
  simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using
    Complex.reCLM.integrable_comp hC

private theorem integrable_norm_sq_dotProduct {Ω Idx_r : Type*} [MeasurableSpace Ω]
    [Fintype Idx_r] (μ : Measure Ω) (u : Ω → Idx_r → ℂ) (v : Idx_r → ℂ)
    (h_int : ∀ r₁ r₂, Integrable (fun ω ↦ star (u ω r₁) * u ω r₂) μ) :
    Integrable (fun ω ↦ ‖star (u ω) ⬝ᵥ v‖ ^ 2) μ :=
  integrable_norm_sq_dotProduct_of_entries μ u (fun _ ↦ v) fun r₁ r₂ ↦ (h_int r₁ r₂).mul_const _

/-- Isotropic combining quadratic-form evaluation: if a random combining vector
$\boldsymbol{u} \in \mathbb{C}^{N_{\mathtt{r}}}$ has isotropic second-moment matrix
$\mathbb{E}[\bar{u}_{r_1} u_{r_2}] = \frac{E}{N_{\mathtt{r}}} \delta_{r_1, r_2}$, then for any
deterministic vector $\boldsymbol{v} \in \mathbb{C}^{N_{\mathtt{r}}}$,
$\mathbb{E}[|\boldsymbol{u}^{\mathtt{H}} \boldsymbol{v}|^2] =
\frac{E}{N_{\mathtt{r}}} \|\boldsymbol{v}\|^2$. -/
theorem integral_norm_sq_dotProduct_of_isotropic {Ω Idx_r : Type*} [MeasurableSpace Ω]
    [Fintype Idx_r] [DecidableEq Idx_r] (μ : Measure Ω)
    (u : Ω → Idx_r → ℂ) (v : Idx_r → ℂ) (E : ℝ)
    (h_int : ∀ r₁ r₂, Integrable (fun ω ↦ star (u ω r₁) * u ω r₂) μ)
    (h_iso : ∀ r₁ r₂, ∫ ω, star (u ω r₁) * u ω r₂ ∂μ =
      ((E / (Fintype.card Idx_r : ℝ) : ℝ) : ℂ) * (1 : Matrix Idx_r Idx_r ℂ) r₁ r₂) :
    ∫ ω, ‖star (u ω) ⬝ᵥ v‖ ^ 2 ∂μ = (E / (Fintype.card Idx_r : ℝ)) * ∑ r, ‖v r‖ ^ 2 := by
  apply Complex.ofReal_injective; rw [ofReal_integral]; simp_rw [ofReal_norm_sq_dotProduct]
  rw [integral_finsetSum Finset.univ fun r₁ _ ↦
    integrable_finsetSum Finset.univ fun r₂ _ ↦ (h_int r₁ r₂).mul_const _]
  have hinner : ∀ r₁ : Idx_r,
      ∫ ω, (∑ r₂ : Idx_r, (star (u ω r₁) * u ω r₂) * (v r₁ * star (v r₂))) ∂μ =
        ((E / (Fintype.card Idx_r : ℝ) : ℝ) : ℂ) * ((‖v r₁‖ ^ 2 : ℝ) : ℂ) := fun r₁ ↦ by
    rw [integral_finsetSum Finset.univ fun r₂ _ ↦ (h_int r₁ r₂).mul_const _]
    simp only [integral_mul_const, h_iso, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [mul_comm (v r₁), star_mul_self_eq_ofReal_norm_sq]
  simp_rw [hinner, ← Finset.mul_sum, Complex.ofReal_mul, Complex.ofReal_sum]

/-- White-covariance quadratic-form evaluation: if a random vector $\boldsymbol{v}$ is entrywise
uncorrelated with $\boldsymbol{u}\boldsymbol{u}^{\mathtt{H}}$ and has white second-moment
covariance $\mathbb{E}[\boldsymbol{v}\boldsymbol{v}^{\mathtt{H}}] = c\boldsymbol{I}$, then
$\mathbb{E}[|\boldsymbol{u}^{\mathtt{H}}\boldsymbol{v}|^2] =
c\,\mathbb{E}[\|\boldsymbol{u}\|^2]$. -/
theorem integral_norm_sq_dotProduct_of_indep_white
    {Ω Idx_r : Type*} [MeasurableSpace Ω] [Fintype Idx_r] [DecidableEq Idx_r]
    (μ : Measure Ω) (u v : Ω → Idx_r → ℂ) (c : ℝ)
    (h_int_uv : ∀ r₁ r₂,
      Integrable (fun ω ↦ (star (u ω r₁) * u ω r₂) * (v ω r₁ * star (v ω r₂))) μ)
    (h_int_u : ∀ r, Integrable (fun ω ↦ ‖u ω r‖ ^ 2) μ)
    (h_indep : ∀ r₁ r₂,
      ∫ ω, (star (u ω r₁) * u ω r₂) * (v ω r₁ * star (v ω r₂)) ∂μ =
        (∫ ω, star (u ω r₁) * u ω r₂ ∂μ) * (∫ ω, v ω r₁ * star (v ω r₂) ∂μ))
    (h_white : ∀ r₁ r₂,
      ∫ ω, v ω r₁ * star (v ω r₂) ∂μ = (c : ℂ) * (1 : Matrix Idx_r Idx_r ℂ) r₁ r₂) :
    ∫ ω, ‖star (u ω) ⬝ᵥ v ω‖ ^ 2 ∂μ = c * ∫ ω, (∑ r : Idx_r, ‖u ω r‖ ^ 2) ∂μ := by
  apply Complex.ofReal_injective; rw [ofReal_integral]; simp_rw [ofReal_norm_sq_dotProduct]
  rw [integral_finsetSum Finset.univ fun r₁ _ ↦
    integrable_finsetSum Finset.univ fun r₂ _ ↦ h_int_uv r₁ r₂]
  have hinner : ∀ r₁ : Idx_r,
      ∫ ω, (∑ r₂ : Idx_r, (star (u ω r₁) * u ω r₂) * (v ω r₁ * star (v ω r₂))) ∂μ =
        (c : ℂ) * ∫ ω, ((‖u ω r₁‖ ^ 2 : ℝ) : ℂ) ∂μ := fun r₁ ↦ by
    rw [integral_finsetSum Finset.univ fun r₂ _ ↦ h_int_uv r₁ r₂]
    simp only [h_indep, h_white, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, star_mul_self_eq_ofReal_norm_sq]
    rw [mul_comm]
  simp_rw [hinner, ← Finset.mul_sum]
  rw [← integral_finsetSum Finset.univ fun r _ ↦ (h_int_u r).ofReal]
  simp_rw [← Complex.ofReal_sum, ← ofReal_integral, Complex.ofReal_mul]

/-- Expected inter-user CSI estimation-error interference: when each user's estimation error vector
$\boldsymbol{e}_i$ is entrywise uncorrelated with $\boldsymbol{u}_k\boldsymbol{u}_k^{\mathtt{H}}$
and has white covariance $\epsilon_i\boldsymbol{I}$,
$\mathbb{E}[I_k^{\mathtt{ce}}] = I^{\mathtt{er}}(\boldsymbol{p})\,
\mathbb{E}[\|\boldsymbol{u}_k\|^2]$. -/
theorem integral_instCsiErrorInterf_eq
    {Ω Idx_r K_MEC K_com : Type*} [MeasurableSpace Ω] [Fintype Idx_r] [DecidableEq Idx_r]
    [Fintype K_MEC] [Fintype K_com] (μ : Measure Ω)
    (p_MEC ε_MEC : K_MEC → ℝ) (p_com ε_com : K_com → ℝ)
    (e_MEC : Ω → K_MEC → Idx_r → ℂ) (e_com : Ω → K_com → Idx_r → ℂ) (u_k : Ω → Idx_r → ℂ)
    (h_int_u : ∀ r, Integrable (fun ω ↦ ‖u_k ω r‖ ^ 2) μ)
    (h_int_e_MEC : ∀ j r₁ r₂,
      Integrable (fun ω ↦ (star (u_k ω r₁) * u_k ω r₂) * (e_MEC ω j r₁ * star (e_MEC ω j r₂))) μ)
    (h_indep_e_MEC : ∀ j r₁ r₂,
      ∫ ω, (star (u_k ω r₁) * u_k ω r₂) * (e_MEC ω j r₁ * star (e_MEC ω j r₂)) ∂μ =
        (∫ ω, star (u_k ω r₁) * u_k ω r₂ ∂μ) * (∫ ω, e_MEC ω j r₁ * star (e_MEC ω j r₂) ∂μ))
    (h_white_e_MEC : ∀ j r₁ r₂,
      ∫ ω, e_MEC ω j r₁ * star (e_MEC ω j r₂) ∂μ = (ε_MEC j : ℂ) * (1 : Matrix _ _ ℂ) r₁ r₂)
    (h_int_e_com : ∀ k' r₁ r₂,
      Integrable (fun ω ↦ (star (u_k ω r₁) * u_k ω r₂) * (e_com ω k' r₁ * star (e_com ω k' r₂))) μ)
    (h_indep_e_com : ∀ k' r₁ r₂,
      ∫ ω, (star (u_k ω r₁) * u_k ω r₂) * (e_com ω k' r₁ * star (e_com ω k' r₂)) ∂μ =
        (∫ ω, star (u_k ω r₁) * u_k ω r₂ ∂μ) * (∫ ω, e_com ω k' r₁ * star (e_com ω k' r₂) ∂μ))
    (h_white_e_com : ∀ k' r₁ r₂,
      ∫ ω, e_com ω k' r₁ * star (e_com ω k' r₂) ∂μ = (ε_com k' : ℂ) * (1 : Matrix _ _ ℂ) r₁ r₂) :
    ∫ ω, instCsiErrorInterf p_MEC p_com (e_MEC ω) (e_com ω) (u_k ω) ∂μ =
      interUserErrorInterf p_MEC ε_MEC p_com ε_com * ∫ ω, (∑ r : Idx_r, ‖u_k ω r‖ ^ 2) ∂μ := by
  simp_rw [instCsiErrorInterf_def]
  have hM : ∀ j, Integrable (fun ω ↦ p_MEC j * ‖star (u_k ω) ⬝ᵥ e_MEC ω j‖ ^ 2) μ := fun j ↦
    (integrable_norm_sq_dotProduct_of_entries μ u_k (fun ω ↦ e_MEC ω j)
      (h_int_e_MEC j)).const_mul _
  have hC : ∀ k', Integrable (fun ω ↦ p_com k' * ‖star (u_k ω) ⬝ᵥ e_com ω k'‖ ^ 2) μ := fun k' ↦
    (integrable_norm_sq_dotProduct_of_entries μ u_k (fun ω ↦ e_com ω k')
      (h_int_e_com k')).const_mul _
  rw [integral_add (integrable_finsetSum Finset.univ fun j _ ↦ hM j)
      (integrable_finsetSum Finset.univ fun k' _ ↦ hC k'),
    integral_finsetSum Finset.univ fun j _ ↦ hM j, integral_finsetSum Finset.univ fun k' _ ↦ hC k',
    interUserErrorInterf_def, add_mul, Finset.sum_mul, Finset.sum_mul]
  congr 1
  · exact Finset.sum_congr rfl fun j _ ↦ by
      rw [integral_const_mul, integral_norm_sq_dotProduct_of_indep_white μ u_k (fun ω ↦ e_MEC ω j)
        (ε_MEC j) (h_int_e_MEC j) h_int_u (h_indep_e_MEC j) (h_white_e_MEC j), mul_assoc]
  · exact Finset.sum_congr rfl fun k' _ ↦ by
      rw [integral_const_mul, integral_norm_sq_dotProduct_of_indep_white μ u_k (fun ω ↦ e_com ω k')
        (ε_com k') (h_int_e_com k') h_int_u (h_indep_e_com k') (h_white_e_com k'), mul_assoc]

private theorem ofReal_norm_sq_dotProduct_conjTranspose_mulVec
    {Idx_r Idx_t : Type*} [Fintype Idx_r] [Fintype Idx_t]
    (u : Idx_r → ℂ) (G : Matrix Idx_t Idx_r ℂ) (w : Idx_t → ℂ) :
    ((‖star u ⬝ᵥ G.conjTranspose.mulVec w‖ ^ 2 : ℝ) : ℂ) =
      ∑ r₁ : Idx_r, ∑ r₂ : Idx_r, ∑ t₁ : Idx_t, ∑ t₂ : Idx_t,
        (w t₁ * star (w t₂)) * ((star (u r₁) * u r₂) * (star (G t₁ r₁) * G t₂ r₂)) := by
  rw [ofReal_norm_sq_dotProduct]
  refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul, star_star]
  rw [Finset.sum_mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t₂ _ ↦ by ring

private theorem integrable_norm_sq_nlos_of_entries
    {Ω Idx_r Idx_t : Type*} [MeasurableSpace Ω] [Fintype Idx_r] [Fintype Idx_t]
    (μ : Measure Ω) (u : Ω → Idx_r → ℂ) (G_NLoS : Ω → Matrix Idx_t Idx_r ℂ) (w : Idx_t → ℂ)
    (h_int : ∀ r₁ r₂ t₁ t₂, Integrable
      (fun ω ↦ (star (u ω r₁) * u ω r₂) * (star (G_NLoS ω t₁ r₁) * G_NLoS ω t₂ r₂)) μ) :
    Integrable (fun ω ↦ ‖star (u ω) ⬝ᵥ (G_NLoS ω).conjTranspose.mulVec w‖ ^ 2) μ := by
  have hC : Integrable (fun ω ↦
      ((‖star (u ω) ⬝ᵥ (G_NLoS ω).conjTranspose.mulVec w‖ ^ 2 : ℝ) : ℂ)) μ := by
    simp_rw [ofReal_norm_sq_dotProduct_conjTranspose_mulVec]
    exact integrable_finsetSum Finset.univ fun r₁ _ ↦ integrable_finsetSum Finset.univ fun r₂ _ ↦
      integrable_finsetSum Finset.univ fun t₁ _ ↦
        integrable_finsetSum Finset.univ fun t₂ _ ↦ (h_int r₁ r₂ t₁ t₂).const_mul _
  simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using
    Complex.reCLM.integrable_comp hC

/-- NLoS self-interference variance evaluation: for a unit-norm beamformer
$\|\boldsymbol{w}\|^2 = 1$ and an i.i.d. unit-variance NLoS matrix
$\boldsymbol{G}_{\mathtt{SI}}^{\mathtt{NLoS}}$ entrywise uncorrelated with
$\boldsymbol{u}\boldsymbol{u}^{\mathtt{H}}$,
$\mathbb{E}[|\boldsymbol{u}^{\mathtt{H}} (\boldsymbol{G}_{\mathtt{SI}}^{\mathtt{NLoS}})^{\mathtt{H}}
\boldsymbol{w}|^2] = \mathbb{E}[\|\boldsymbol{u}\|^2]$. -/
theorem integral_norm_sq_nlos_of_indep_unit
    {Ω Idx_r Idx_t : Type*} [MeasurableSpace Ω]
    [Fintype Idx_r] [DecidableEq Idx_r] [Fintype Idx_t] [DecidableEq Idx_t]
    (μ : Measure Ω) (u : Ω → Idx_r → ℂ) (G_NLoS : Ω → Matrix Idx_t Idx_r ℂ) (w : Idx_t → ℂ)
    (hunit : ∑ t : Idx_t, ‖w t‖ ^ 2 = 1)
    (h_int_u : ∀ r, Integrable (fun ω ↦ ‖u ω r‖ ^ 2) μ)
    (h_int_nlos : ∀ r₁ r₂ t₁ t₂, Integrable
      (fun ω ↦ (star (u ω r₁) * u ω r₂) * (star (G_NLoS ω t₁ r₁) * G_NLoS ω t₂ r₂)) μ)
    (h_indep_nlos : ∀ r₁ r₂ t₁ t₂,
      ∫ ω, (star (u ω r₁) * u ω r₂) * (star (G_NLoS ω t₁ r₁) * G_NLoS ω t₂ r₂) ∂μ =
        (∫ ω, star (u ω r₁) * u ω r₂ ∂μ) * (∫ ω, star (G_NLoS ω t₁ r₁) * G_NLoS ω t₂ r₂ ∂μ))
    (h_iid : ∀ t₁ t₂ r₁ r₂,
      ∫ ω, star (G_NLoS ω t₁ r₁) * G_NLoS ω t₂ r₂ ∂μ = if t₁ = t₂ ∧ r₁ = r₂ then 1 else 0) :
    ∫ ω, ‖star (u ω) ⬝ᵥ (G_NLoS ω).conjTranspose.mulVec w‖ ^ 2 ∂μ =
      ∫ ω, (∑ r : Idx_r, ‖u ω r‖ ^ 2) ∂μ := by
  apply Complex.ofReal_injective; rw [ofReal_integral]
  simp_rw [ofReal_norm_sq_dotProduct_conjTranspose_mulVec]
  have hint1 : ∀ r₁ r₂ t₁, Integrable (fun ω ↦ ∑ t₂ : Idx_t, (w t₁ * star (w t₂)) *
      ((star (u ω r₁) * u ω r₂) * (star (G_NLoS ω t₁ r₁) * G_NLoS ω t₂ r₂))) μ :=
    fun r₁ r₂ t₁ ↦ integrable_finsetSum Finset.univ fun t₂ _ ↦ (h_int_nlos r₁ r₂ t₁ t₂).const_mul _
  have hint2 : ∀ r₁ r₂, Integrable (fun ω ↦ ∑ t₁ : Idx_t, ∑ t₂ : Idx_t, (w t₁ * star (w t₂)) *
      ((star (u ω r₁) * u ω r₂) * (star (G_NLoS ω t₁ r₁) * G_NLoS ω t₂ r₂))) μ :=
    fun r₁ r₂ ↦ integrable_finsetSum Finset.univ fun t₁ _ ↦ hint1 r₁ r₂ t₁
  rw [integral_finsetSum Finset.univ fun r₁ _ ↦
    integrable_finsetSum Finset.univ fun r₂ _ ↦ hint2 r₁ r₂]
  have hsum_w : (∑ t : Idx_t, w t * star (w t)) = 1 := by
    simp_rw [mul_comm (w _), star_mul_self_eq_ofReal_norm_sq, ← Complex.ofReal_sum, hunit,
      Complex.ofReal_one]
  trans ∑ r₁ : Idx_r, ∫ ω, ((‖u ω r₁‖ ^ 2 : ℝ) : ℂ) ∂μ
  · refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun r₂ _ ↦ hint2 r₁ r₂]
    trans ∑ r₂ : Idx_r, if r₁ = r₂ then ∫ ω, star (u ω r₁) * u ω r₂ ∂μ else 0
    · refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun t₁ _ ↦ hint1 r₁ r₂ t₁]
      trans ∑ t₁ : Idx_t,
          if r₁ = r₂ then (w t₁ * star (w t₁)) * ∫ ω, star (u ω r₁) * u ω r₂ ∂μ else 0
      · refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
        rw [integral_finsetSum Finset.univ fun t₂ _ ↦ (h_int_nlos r₁ r₂ t₁ t₂).const_mul _]
        simp only [integral_const_mul, h_indep_nlos, h_iid]; by_cases hr : r₁ = r₂ <;> simp [hr]
      · by_cases hr : r₁ = r₂
        · simp only [hr, ↓reduceIte, ← Finset.sum_mul, hsum_w, one_mul]
        · simp only [hr, ↓reduceIte, Finset.sum_const_zero]
    · simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, star_mul_self_eq_ofReal_norm_sq]
  · rw [← integral_finsetSum Finset.univ fun r _ ↦ (h_int_u r).ofReal]
    simp_rw [← Complex.ofReal_sum, ← ofReal_integral]

private theorem cross_mul_star_expand {Idx_r Idx_t : Type*} [Fintype Idx_r] [Fintype Idx_t]
    (u v_det : Idx_r → ℂ) (G : Matrix Idx_t Idx_r ℂ) (w : Idx_t → ℂ) :
    (star u ⬝ᵥ v_det) * star (star u ⬝ᵥ G.conjTranspose.mulVec w) =
      ∑ r₁ : Idx_r, ∑ r₂ : Idx_r, ∑ t : Idx_t,
        (v_det r₁ * star (w t)) * ((star (u r₁) * u r₂) * G t r₂) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
    star_sum, star_mul, star_star, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
  simp only [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun t _ ↦ by ring

private theorem integrable_cross_mul_star {Ω Idx_r Idx_t : Type*} [MeasurableSpace Ω]
    [Fintype Idx_r] [Fintype Idx_t] (μ : Measure Ω) (u : Ω → Idx_r → ℂ) (v_det : Idx_r → ℂ)
    (G_NLoS : Ω → Matrix Idx_t Idx_r ℂ) (w : Idx_t → ℂ)
    (h_int_cross : ∀ r₁ r₂ t, Integrable (fun ω ↦ (star (u ω r₁) * u ω r₂) * G_NLoS ω t r₂) μ) :
    Integrable (fun ω ↦
      (star (u ω) ⬝ᵥ v_det) * star (star (u ω) ⬝ᵥ (G_NLoS ω).conjTranspose.mulVec w)) μ := by
  simp_rw [cross_mul_star_expand]
  exact integrable_finsetSum Finset.univ fun r₁ _ ↦ integrable_finsetSum Finset.univ fun r₂ _ ↦
    integrable_finsetSum Finset.univ fun t _ ↦ (h_int_cross r₁ r₂ t).const_mul _

private theorem re_star_mul_eq_re_mul_star (z₁ z₂ : ℂ) :
    (star z₁ * z₂).re = (z₁ * star z₂).re := by
  simpa only [← Complex.star_def, star_mul, star_star, mul_comm] using
    Complex.conj_re (z₁ * star z₂)

/-- LoS–NLoS cross-term vanishing: when the NLoS channel matrix
$\boldsymbol{G}_{\mathtt{SI}}^{\mathtt{NLoS}}$ has zero-mean entries that are entrywise
uncorrelated with $\boldsymbol{u}\boldsymbol{u}^{\mathtt{H}}$, the real part of the LoS–NLoS
cross-correlation has zero expectation. -/
theorem integral_cross_re_eq_zero_of_indep_zero_mean
    {Ω Idx_r Idx_t : Type*} [MeasurableSpace Ω] [Fintype Idx_r] [Fintype Idx_t]
    (μ : Measure Ω) (u : Ω → Idx_r → ℂ) (v_det : Idx_r → ℂ)
    (G_NLoS : Ω → Matrix Idx_t Idx_r ℂ) (w : Idx_t → ℂ)
    (h_int_cross : ∀ r₁ r₂ t, Integrable (fun ω ↦ (star (u ω r₁) * u ω r₂) * G_NLoS ω t r₂) μ)
    (h_indep_cross : ∀ r₁ r₂ t,
      ∫ ω, (star (u ω r₁) * u ω r₂) * G_NLoS ω t r₂ ∂μ =
        (∫ ω, star (u ω r₁) * u ω r₂ ∂μ) * (∫ ω, G_NLoS ω t r₂ ∂μ))
    (h_nlos_mean : ∀ t r, ∫ ω, G_NLoS ω t r ∂μ = 0) :
    ∫ ω, (star (star (u ω) ⬝ᵥ v_det) *
      (star (u ω) ⬝ᵥ (G_NLoS ω).conjTranspose.mulVec w)).re ∂μ = 0 := by
  simp_rw [re_star_mul_eq_re_mul_star]
  have hcomm := Complex.reCLM.integral_comp_comm
    (integrable_cross_mul_star μ u v_det G_NLoS w h_int_cross)
  simp only [Complex.reCLM_apply] at hcomm
  rw [hcomm]; suffices h0 : ∫ ω, (star (u ω) ⬝ᵥ v_det) *
      star (star (u ω) ⬝ᵥ (G_NLoS ω).conjTranspose.mulVec w) ∂μ = 0 by rw [h0, Complex.zero_re]
  simp_rw [cross_mul_star_expand]
  have hint2 : ∀ r₁ r₂, Integrable (fun ω ↦ ∑ t : Idx_t,
      (v_det r₁ * star (w t)) * ((star (u ω r₁) * u ω r₂) * G_NLoS ω t r₂)) μ :=
    fun r₁ r₂ ↦ integrable_finsetSum Finset.univ fun t _ ↦ (h_int_cross r₁ r₂ t).const_mul _
  rw [integral_finsetSum Finset.univ fun r₁ _ ↦
    integrable_finsetSum Finset.univ fun r₂ _ ↦ hint2 r₁ r₂]
  refine Finset.sum_eq_zero fun r₁ _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun r₂ _ ↦ hint2 r₁ r₂]
  refine Finset.sum_eq_zero fun r₂ _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun t _ ↦ (h_int_cross r₁ r₂ t).const_mul _]
  simp_rw [integral_const_mul, h_indep_cross, h_nlos_mean]; simp

private theorem integral_sum_norm_sq_of_isotropic {Ω Idx_r : Type*} [MeasurableSpace Ω]
    [Fintype Idx_r] [DecidableEq Idx_r] (μ : Measure Ω) (u : Ω → Idx_r → ℂ) (E : ℝ)
    (hcard : 0 < Fintype.card Idx_r)
    (h_u_int : ∀ r₁ r₂, Integrable (fun ω ↦ star (u ω r₁) * u ω r₂) μ)
    (h_u_iso : ∀ r₁ r₂, ∫ ω, star (u ω r₁) * u ω r₂ ∂μ =
      ((E / (Fintype.card Idx_r : ℝ) : ℝ) : ℂ) * (1 : Matrix Idx_r Idx_r ℂ) r₁ r₂) :
    ∫ ω, (∑ r : Idx_r, ‖u ω r‖ ^ 2) ∂μ = E := by
  apply Complex.ofReal_injective; rw [ofReal_integral]; simp_rw [Complex.ofReal_sum]
  rw [integral_finsetSum Finset.univ fun r _ ↦
    (integrable_norm_sq_of_integrable_star_mul μ u h_u_int r).ofReal]
  have hdiag : ∀ r : Idx_r,
      ∫ ω, ((‖u ω r‖ ^ 2 : ℝ) : ℂ) ∂μ = ((E / (Fintype.card Idx_r : ℝ) : ℝ) : ℂ) := fun r ↦ by
    simpa only [star_mul_self_eq_ofReal_norm_sq, Matrix.one_apply_eq, mul_one] using h_u_iso r r
  simp_rw [hdiag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (ne_of_gt hcard))]

/-- Target-echo interference power evaluation under the beam-aligned transmit beamformer
$\boldsymbol{w} = \sqrt{\rho}\,\tilde{\boldsymbol{w}}$: combining radar-symbol power factorization,
isotropic combining covariance, and the aligned two-way target response gain gives
$\mathbb{E}[|\alpha s_{\mathtt{rad}} \boldsymbol{u}_k^{\mathtt{H}} \boldsymbol{G}(\theta,\phi)
\boldsymbol{w}|^2] = \rho |\alpha|^2 N_{\mathtt{t}} E_{\|\boldsymbol{u}_k\|^2}$. -/
theorem integral_norm_sq_aligned_echo_eq
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N_rh N_rv N_th N_tv : ℕ} (hNrh : 0 < N_rh) (hNrv : 0 < N_rv)
    (hNth : 0 < N_th) (hNtv : 0 < N_tv)
    (θ φ : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (α : ℂ) (E_norm_u_sq : ℝ)
    (u_k : Ω → (Fin N_rh × Fin N_rv) → ℂ) (s_rad : Ω → ℂ)
    (h_u_int : ∀ r₁ r₂, Integrable (fun ω ↦ star (u_k ω r₁) * u_k ω r₂) μ)
    (h_u_iso : ∀ r₁ r₂, ∫ ω, star (u_k ω r₁) * u_k ω r₂ ∂μ =
      ((E_norm_u_sq / (N_rh * N_rv : ℝ) : ℝ) : ℂ) *
        (1 : Matrix (Fin N_rh × Fin N_rv) (Fin N_rh × Fin N_rv) ℂ) r₁ r₂)
    (h_srad_unit : ∫ ω, ‖s_rad ω‖ ^ 2 ∂μ = 1)
    (h_srad_ec : ∫ ω, ‖s_rad ω‖ ^ 2 *
      ‖star (u_k ω) ⬝ᵥ (targetResponseMatrix N_rh N_rv N_th N_tv θ φ).mulVec
        (alignedUnitBeamformer N_th N_tv θ φ)‖ ^ 2 ∂μ =
      (∫ ω, ‖s_rad ω‖ ^ 2 ∂μ) *
        ∫ ω, ‖star (u_k ω) ⬝ᵥ (targetResponseMatrix N_rh N_rv N_th N_tv θ φ).mulVec
          (alignedUnitBeamformer N_th N_tv θ φ)‖ ^ 2 ∂μ) :
    ∫ ω, ‖(α * s_rad ω) * (star (u_k ω) ⬝ᵥ
      (targetResponseMatrix N_rh N_rv N_th N_tv θ φ).mulVec
        ((Real.sqrt ρ : ℂ) • alignedUnitBeamformer N_th N_tv θ φ))‖ ^ 2 ∂μ =
      ρ * ‖α‖ ^ 2 * (N_th * N_tv : ℝ) * E_norm_u_sq := by
  have hrew : ∀ ω, ‖(α * s_rad ω) * (star (u_k ω) ⬝ᵥ
      (targetResponseMatrix N_rh N_rv N_th N_tv θ φ).mulVec
        ((Real.sqrt ρ : ℂ) • alignedUnitBeamformer N_th N_tv θ φ))‖ ^ 2 =
      (ρ * ‖α‖ ^ 2) * (‖s_rad ω‖ ^ 2 *
        ‖star (u_k ω) ⬝ᵥ (targetResponseMatrix N_rh N_rv N_th N_tv θ φ).mulVec
          (alignedUnitBeamformer N_th N_tv θ φ)‖ ^ 2) := fun ω ↦ by
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, norm_mul, norm_mul, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg ρ), mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt hρ]; ring
  simp_rw [hrew]; rw [integral_const_mul, h_srad_ec, h_srad_unit, one_mul]
  have hcard : (Fintype.card (Fin N_rh × Fin N_rv) : ℝ) = (N_rh * N_rv : ℝ) := by
    simp [Fintype.card_prod, Fintype.card_fin]
  have hiso' : ∀ r₁ r₂, ∫ ω, star (u_k ω r₁) * u_k ω r₂ ∂μ =
      ((E_norm_u_sq / (Fintype.card (Fin N_rh × Fin N_rv) : ℝ) : ℝ) : ℂ) *
        (1 : Matrix _ _ ℂ) r₁ r₂ := by simpa [hcard] using h_u_iso
  rw [integral_norm_sq_dotProduct_of_isotropic μ u_k _ E_norm_u_sq h_u_int hiso', hcard,
    div_eq_mul_inv E_norm_u_sq, mul_assoc E_norm_u_sq, ← one_div,
    isotropicEchoPower_alignedUnitBeamformer hNrh hNrv hNth hNtv θ φ]; ring

private theorem norm_add_sq_complex (x y : ℂ) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * (star x * y).re := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring

/-- Rician residual self-interference power evaluation under the beam-aligned transmit beamformer
$\boldsymbol{w} = \sqrt{\rho}\,\tilde{\boldsymbol{w}}$: decomposing
$\boldsymbol{H}_{\mathtt{SI}} = \sqrt{\chi_{\mathtt{SI}}} \boldsymbol{G}_{\mathtt{SI}}^{\mathtt{H}}$
into its deterministic LoS and zero-mean i.i.d. unit-variance NLoS components, deriving both the
NLoS variance and LoS–NLoS cross-term vanishing from entrywise independence, and applying isotropic
combining to the LoS projection gives
$\mathbb{E}[|s_{\mathtt{rad}} \boldsymbol{u}_k^{\mathtt{H}} \boldsymbol{H}_{\mathtt{SI}}
\boldsymbol{w}|^2] = \left(\frac{\rho \chi_{\mathtt{SI}} \kappa_{\mathtt{SI}}}
{\kappa_{\mathtt{SI}}+1}
\frac{\mathcal{D}_{\mathtt{H}}\mathcal{D}_{\mathtt{V}}}{N_{\mathtt{t}}} +
\frac{\rho \chi_{\mathtt{SI}}}{\kappa_{\mathtt{SI}}+1}\right) E_{\|\boldsymbol{u}_k\|^2}$. -/
theorem integral_norm_sq_aligned_ricianRSI_eq
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N_rh N_rv N_th N_tv : ℕ} (hNrh : 0 < N_rh) (hNrv : 0 < N_rv)
    (hNth : 0 < N_th) (hNtv : 0 < N_tv)
    (θ φ θ_SI φ_SI : ℝ)
    (hH : Real.sin (Real.pi * (Real.sin θ * Real.sin φ - Real.sin θ_SI * Real.sin φ_SI) / 2) ≠ 0)
    (hV : Real.sin (Real.pi * (Real.cos φ - Real.cos φ_SI) / 2) ≠ 0)
    {χ_SI κ_SI ρ : ℝ} (hχ : 0 ≤ χ_SI) (hκ : 0 ≤ κ_SI) (hρ : 0 ≤ ρ)
    (E_norm_u_sq : ℝ)
    (u_k : Ω → (Fin N_rh × Fin N_rv) → ℂ) (s_rad : Ω → ℂ)
    (G_NLoS : Ω → Matrix (Fin N_th × Fin N_tv) (Fin N_rh × Fin N_rv) ℂ)
    (h_u_int : ∀ r₁ r₂, Integrable (fun ω ↦ star (u_k ω r₁) * u_k ω r₂) μ)
    (h_u_iso : ∀ r₁ r₂, ∫ ω, star (u_k ω r₁) * u_k ω r₂ ∂μ =
      ((E_norm_u_sq / (N_rh * N_rv : ℝ) : ℝ) : ℂ) * (1 : Matrix _ _ ℂ) r₁ r₂)
    (h_srad_unit : ∫ ω, ‖s_rad ω‖ ^ 2 ∂μ = 1)
    (h_srad_rsi : ∫ ω, ‖s_rad ω‖ ^ 2 *
      ‖star (u_k ω) ⬝ᵥ (rsiChannelMatrix χ_SI (ricianSIFadingMatrix κ_SI
        (targetResponseMatrix N_th N_tv N_rh N_rv θ_SI φ_SI) (G_NLoS ω))).mulVec
        (alignedUnitBeamformer N_th N_tv θ φ)‖ ^ 2 ∂μ =
      (∫ ω, ‖s_rad ω‖ ^ 2 ∂μ) *
        ∫ ω, ‖star (u_k ω) ⬝ᵥ (rsiChannelMatrix χ_SI (ricianSIFadingMatrix κ_SI
          (targetResponseMatrix N_th N_tv N_rh N_rv θ_SI φ_SI) (G_NLoS ω))).mulVec
          (alignedUnitBeamformer N_th N_tv θ φ)‖ ^ 2 ∂μ)
    (h_int_nlos : ∀ r₁ r₂ t₁ t₂, Integrable
      (fun ω ↦ (star (u_k ω r₁) * u_k ω r₂) * (star (G_NLoS ω t₁ r₁) * G_NLoS ω t₂ r₂)) μ)
    (h_indep_nlos : ∀ r₁ r₂ t₁ t₂,
      ∫ ω, (star (u_k ω r₁) * u_k ω r₂) * (star (G_NLoS ω t₁ r₁) * G_NLoS ω t₂ r₂) ∂μ =
        (∫ ω, star (u_k ω r₁) * u_k ω r₂ ∂μ) * (∫ ω, star (G_NLoS ω t₁ r₁) * G_NLoS ω t₂ r₂ ∂μ))
    (h_nlos_iid : ∀ t₁ t₂ r₁ r₂,
      ∫ ω, star (G_NLoS ω t₁ r₁) * G_NLoS ω t₂ r₂ ∂μ = if t₁ = t₂ ∧ r₁ = r₂ then 1 else 0)
    (h_int_cross : ∀ r₁ r₂ t, Integrable (fun ω ↦ (star (u_k ω r₁) * u_k ω r₂) * G_NLoS ω t r₂) μ)
    (h_indep_cross : ∀ r₁ r₂ t,
      ∫ ω, (star (u_k ω r₁) * u_k ω r₂) * G_NLoS ω t r₂ ∂μ =
        (∫ ω, star (u_k ω r₁) * u_k ω r₂ ∂μ) * (∫ ω, G_NLoS ω t r₂ ∂μ))
    (h_nlos_mean : ∀ t r, ∫ ω, G_NLoS ω t r ∂μ = 0) :
    ∫ ω, ‖s_rad ω * (star (u_k ω) ⬝ᵥ
      (rsiChannelMatrix χ_SI (ricianSIFadingMatrix κ_SI
        (targetResponseMatrix N_th N_tv N_rh N_rv θ_SI φ_SI) (G_NLoS ω))).mulVec
        ((Real.sqrt ρ : ℂ) • alignedUnitBeamformer N_th N_tv θ φ))‖ ^ 2 ∂μ =
      (ρ * χ_SI * κ_SI / (κ_SI + 1) *
        (horizDirichletKernel N_th θ φ θ_SI φ_SI * vertDirichletKernel N_tv φ φ_SI /
          (N_th * N_tv : ℝ)) +
        ρ * χ_SI / (κ_SI + 1)) * E_norm_u_sq := by
  set G_LoS := targetResponseMatrix N_th N_tv N_rh N_rv θ_SI φ_SI
  set w_tilde := alignedUnitBeamformer N_th N_tv θ φ
  set a : ℝ := Real.sqrt (κ_SI / (κ_SI + 1)); set b : ℝ := Real.sqrt (1 / (κ_SI + 1))
  set L : Ω → ℂ := fun ω ↦ star (u_k ω) ⬝ᵥ G_LoS.conjTranspose.mulVec w_tilde
  set N : Ω → ℂ := fun ω ↦ star (u_k ω) ⬝ᵥ (G_NLoS ω).conjTranspose.mulVec w_tilde
  have hρ_rew : ∀ ω, ‖s_rad ω * (star (u_k ω) ⬝ᵥ
      (rsiChannelMatrix χ_SI (ricianSIFadingMatrix κ_SI G_LoS (G_NLoS ω))).mulVec
        ((Real.sqrt ρ : ℂ) • w_tilde))‖ ^ 2 = ρ * (‖s_rad ω‖ ^ 2 * ‖star (u_k ω) ⬝ᵥ
        (rsiChannelMatrix χ_SI (ricianSIFadingMatrix κ_SI G_LoS (G_NLoS ω))).mulVec
          w_tilde‖ ^ 2) := fun ω ↦ by
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg ρ), mul_pow, mul_pow, Real.sq_sqrt hρ]; ring
  simp_rw [hρ_rew]; rw [integral_const_mul, h_srad_rsi, h_srad_unit, one_mul]
  have hκ1 : 0 < κ_SI + 1 := by linarith
  have hdecomp : ∀ ω, ‖star (u_k ω) ⬝ᵥ
      (rsiChannelMatrix χ_SI (ricianSIFadingMatrix κ_SI G_LoS (G_NLoS ω))).mulVec w_tilde‖ ^ 2 =
      χ_SI * (((κ_SI / (κ_SI + 1)) * ‖L ω‖ ^ 2 + (1 / (κ_SI + 1)) * ‖N ω‖ ^ 2) +
        (2 * (a * b)) * (star (L ω) * N ω).re) := fun ω ↦ by
    have hvec : star (u_k ω) ⬝ᵥ
        (rsiChannelMatrix χ_SI (ricianSIFadingMatrix κ_SI G_LoS (G_NLoS ω))).mulVec w_tilde =
        (Real.sqrt χ_SI : ℂ) * ((a : ℂ) * L ω + (b : ℂ) * N ω) := by
      simp only [rsiChannelMatrix_def, ricianSIFadingMatrix_def, Matrix.conjTranspose_add,
        Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mulVec,
        Matrix.add_mulVec, dotProduct_smul, dotProduct_add, smul_eq_mul]; rfl
    have h3 : (star ((a : ℂ) * L ω) * ((b : ℂ) * N ω)).re = (a * b) * (star (L ω) * N ω).re := by
      simp only [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]; ring
    simp only [hvec, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt hχ, norm_add_sq_complex, h3, a, b, Real.sq_sqrt (div_nonneg hκ hκ1.le),
      Real.sq_sqrt (div_nonneg zero_le_one hκ1.le)]
    ring
  simp_rw [hdecomp]; rw [integral_const_mul]
  have hL_int : Integrable (fun ω ↦ (κ_SI / (κ_SI + 1)) * ‖L ω‖ ^ 2) μ :=
    (integrable_norm_sq_dotProduct μ u_k (G_LoS.conjTranspose.mulVec w_tilde) h_u_int).const_mul _
  have hN_int : Integrable (fun ω ↦ (1 / (κ_SI + 1)) * ‖N ω‖ ^ 2) μ :=
    (integrable_norm_sq_nlos_of_entries μ u_k G_NLoS w_tilde h_int_nlos).const_mul _
  have hLN_int : Integrable (fun ω ↦ (κ_SI / (κ_SI + 1)) * ‖L ω‖ ^ 2 +
      (1 / (κ_SI + 1)) * ‖N ω‖ ^ 2) μ := hL_int.add hN_int
  have hcross_re_int : Integrable (fun ω ↦ (2 * (a * b)) * (star (L ω) * N ω).re) μ := by
    refine Integrable.const_mul ?_ _; simp_rw [re_star_mul_eq_re_mul_star]
    simpa [Complex.reCLM_apply] using Complex.reCLM.integrable_comp
      (integrable_cross_mul_star μ u_k (G_LoS.conjTranspose.mulVec w_tilde) G_NLoS w_tilde
        h_int_cross)
  rw [integral_add hLN_int hcross_re_int, integral_add hL_int hN_int,
    integral_const_mul, integral_const_mul, integral_const_mul]
  have hcard : (Fintype.card (Fin N_rh × Fin N_rv) : ℝ) = (N_rh * N_rv : ℝ) := by simp
  have hiso' : ∀ r₁ r₂, ∫ ω, star (u_k ω r₁) * u_k ω r₂ ∂μ =
      ((E_norm_u_sq / (Fintype.card (Fin N_rh × Fin N_rv) : ℝ) : ℝ) : ℂ) *
        (1 : Matrix _ _ ℂ) r₁ r₂ := by simpa [hcard] using h_u_iso
  rw [integral_norm_sq_dotProduct_of_isotropic μ u_k _ E_norm_u_sq h_u_int hiso', hcard,
    div_eq_mul_inv E_norm_u_sq, mul_assoc E_norm_u_sq, ← one_div,
    isotropicLosSIPower_alignedUnitBeamformer hNrh hNrv hNth hNtv θ φ θ_SI φ_SI hH hV,
    integral_norm_sq_nlos_of_indep_unit μ u_k G_NLoS w_tilde
      (sum_norm_sq_alignedUnitBeamformer hNth hNtv θ φ)
      (integrable_norm_sq_of_integrable_star_mul μ u_k h_u_int)
      h_int_nlos h_indep_nlos h_nlos_iid,
    integral_sum_norm_sq_of_isotropic μ u_k E_norm_u_sq
      (by simp [Fintype.card_prod, Fintype.card_fin, Nat.mul_pos hNrh hNrv]) h_u_int hiso',
    integral_cross_re_eq_zero_of_indep_zero_mean μ u_k
      (G_LoS.conjTranspose.mulVec w_tilde) G_NLoS w_tilde h_int_cross h_indep_cross h_nlos_mean]
  ring

section Theorem1

variable {Ω K_MEC K_com : Type*} [MeasurableSpace Ω] [Fintype K_MEC] [Fintype K_com]
  (μ : Measure Ω) (B : ℝ) (N_rh N_rv N_th N_tv : ℕ)
  (p_MEC ε_MEC : K_MEC → ℝ) (p_com ε_com : K_com → ℝ)
  (θ φ θ_SI φ_SI χ_SI κ_SI ρ σ_c_sq : ℝ) (α : ℂ)
  (u_k : Ω → (Fin N_rh × Fin N_rv) → ℂ) (s_rad : Ω → ℂ)
  (e_MEC : Ω → K_MEC → (Fin N_rh × Fin N_rv) → ℂ)
  (e_com : Ω → K_com → (Fin N_rh × Fin N_rv) → ℂ)
  (G_NLoS : Ω → Matrix (Fin N_th × Fin N_tv) (Fin N_rh × Fin N_rv) ℂ)
  (n_c : Ω → (Fin N_rh × Fin N_rv) → ℂ)
  (hNrh : 0 < N_rh) (hNrv : 0 < N_rv) (hNth : 0 < N_th) (hNtv : 0 < N_tv)
  (hH : Real.sin (Real.pi * (Real.sin θ * Real.sin φ - Real.sin θ_SI * Real.sin φ_SI) / 2) ≠ 0)
  (hV : Real.sin (Real.pi * (Real.cos φ - Real.cos φ_SI) / 2) ≠ 0)
  (hχ : 0 ≤ χ_SI) (hκ : 0 ≤ κ_SI) (hρ : 0 ≤ ρ) (h_srad_unit : ∫ ω, ‖s_rad ω‖ ^ 2 ∂μ = 1)
  (h_u_int : ∀ r₁ r₂, Integrable (fun ω ↦ star (u_k ω r₁) * u_k ω r₂) μ)
  (h_u_iso : ∀ r₁ r₂, ∫ ω, star (u_k ω r₁) * u_k ω r₂ ∂μ =
    (((∫ ω, (∑ r, ‖u_k ω r‖ ^ 2) ∂μ) / (N_rh * N_rv : ℝ) : ℝ) : ℂ) * (1 : Matrix _ _ ℂ) r₁ r₂)
  (h_int_e_MEC : ∀ j r₁ r₂,
    Integrable (fun ω ↦ (star (u_k ω r₁) * u_k ω r₂) * (e_MEC ω j r₁ * star (e_MEC ω j r₂))) μ)
  (h_indep_e_MEC : ∀ j r₁ r₂,
    ∫ ω, (star (u_k ω r₁) * u_k ω r₂) * (e_MEC ω j r₁ * star (e_MEC ω j r₂)) ∂μ =
      (∫ ω, star (u_k ω r₁) * u_k ω r₂ ∂μ) * (∫ ω, e_MEC ω j r₁ * star (e_MEC ω j r₂) ∂μ))
  (h_white_e_MEC : ∀ j r₁ r₂,
    ∫ ω, e_MEC ω j r₁ * star (e_MEC ω j r₂) ∂μ = (ε_MEC j : ℂ) * (1 : Matrix _ _ ℂ) r₁ r₂)
  (h_int_e_com : ∀ j' r₁ r₂,
    Integrable (fun ω ↦ (star (u_k ω r₁) * u_k ω r₂) * (e_com ω j' r₁ * star (e_com ω j' r₂))) μ)
  (h_indep_e_com : ∀ j' r₁ r₂,
    ∫ ω, (star (u_k ω r₁) * u_k ω r₂) * (e_com ω j' r₁ * star (e_com ω j' r₂)) ∂μ =
      (∫ ω, star (u_k ω r₁) * u_k ω r₂ ∂μ) * (∫ ω, e_com ω j' r₁ * star (e_com ω j' r₂) ∂μ))
  (h_white_e_com : ∀ j' r₁ r₂,
    ∫ ω, e_com ω j' r₁ * star (e_com ω j' r₂) ∂μ = (ε_com j' : ℂ) * (1 : Matrix _ _ ℂ) r₁ r₂)
  (h_srad_ec : ∫ ω, ‖s_rad ω‖ ^ 2 *
    ‖star (u_k ω) ⬝ᵥ (targetResponseMatrix N_rh N_rv N_th N_tv θ φ).mulVec
      (alignedUnitBeamformer N_th N_tv θ φ)‖ ^ 2 ∂μ =
    (∫ ω, ‖s_rad ω‖ ^ 2 ∂μ) *
      ∫ ω, ‖star (u_k ω) ⬝ᵥ (targetResponseMatrix N_rh N_rv N_th N_tv θ φ).mulVec
        (alignedUnitBeamformer N_th N_tv θ φ)‖ ^ 2 ∂μ)
  (h_srad_rsi : ∫ ω, ‖s_rad ω‖ ^ 2 *
    ‖star (u_k ω) ⬝ᵥ (rsiChannelMatrix χ_SI (ricianSIFadingMatrix κ_SI
      (targetResponseMatrix N_th N_tv N_rh N_rv θ_SI φ_SI) (G_NLoS ω))).mulVec
      (alignedUnitBeamformer N_th N_tv θ φ)‖ ^ 2 ∂μ =
    (∫ ω, ‖s_rad ω‖ ^ 2 ∂μ) *
      ∫ ω, ‖star (u_k ω) ⬝ᵥ (rsiChannelMatrix χ_SI (ricianSIFadingMatrix κ_SI
        (targetResponseMatrix N_th N_tv N_rh N_rv θ_SI φ_SI) (G_NLoS ω))).mulVec
        (alignedUnitBeamformer N_th N_tv θ φ)‖ ^ 2 ∂μ)
  (h_int_nlos : ∀ r₁ r₂ t₁ t₂, Integrable
    (fun ω ↦ (star (u_k ω r₁) * u_k ω r₂) * (star (G_NLoS ω t₁ r₁) * G_NLoS ω t₂ r₂)) μ)
  (h_indep_nlos : ∀ r₁ r₂ t₁ t₂,
    ∫ ω, (star (u_k ω r₁) * u_k ω r₂) * (star (G_NLoS ω t₁ r₁) * G_NLoS ω t₂ r₂) ∂μ =
      (∫ ω, star (u_k ω r₁) * u_k ω r₂ ∂μ) * (∫ ω, star (G_NLoS ω t₁ r₁) * G_NLoS ω t₂ r₂ ∂μ))
  (h_nlos_iid : ∀ t₁ t₂ r₁ r₂,
    ∫ ω, star (G_NLoS ω t₁ r₁) * G_NLoS ω t₂ r₂ ∂μ = if t₁ = t₂ ∧ r₁ = r₂ then 1 else 0)
  (h_int_cross : ∀ r₁ r₂ t, Integrable (fun ω ↦ (star (u_k ω r₁) * u_k ω r₂) * G_NLoS ω t r₂) μ)
  (h_indep_cross : ∀ r₁ r₂ t,
    ∫ ω, (star (u_k ω r₁) * u_k ω r₂) * G_NLoS ω t r₂ ∂μ =
      (∫ ω, star (u_k ω r₁) * u_k ω r₂ ∂μ) * (∫ ω, G_NLoS ω t r₂ ∂μ))
  (h_nlos_mean : ∀ t r, ∫ ω, G_NLoS ω t r ∂μ = 0)
  (h_int_nc : ∀ r₁ r₂,
    Integrable (fun ω ↦ (star (u_k ω r₁) * u_k ω r₂) * (n_c ω r₁ * star (n_c ω r₂))) μ)
  (h_indep_nc : ∀ r₁ r₂,
    ∫ ω, (star (u_k ω r₁) * u_k ω r₂) * (n_c ω r₁ * star (n_c ω r₂)) ∂μ =
      (∫ ω, star (u_k ω r₁) * u_k ω r₂ ∂μ) * (∫ ω, n_c ω r₁ * star (n_c ω r₂) ∂μ))
  (h_white_nc : ∀ r₁ r₂,
    ∫ ω, n_c ω r₁ * star (n_c ω r₂) ∂μ = (σ_c_sq : ℂ) * (1 : Matrix _ _ ℂ) r₁ r₂)
  (h_norm_ne : ∫ ω, (∑ r, ‖u_k ω r‖ ^ 2) ∂μ ≠ 0)

include hNrh hNrv hNth hNtv hH hV hχ hκ hρ h_srad_unit h_u_int h_u_iso
  h_int_e_MEC h_indep_e_MEC h_white_e_MEC h_int_e_com h_indep_e_com h_white_e_com
  h_srad_ec h_srad_rsi h_int_nlos h_indep_nlos h_nlos_iid
  h_int_cross h_indep_cross h_nlos_mean h_int_nc h_indep_nc h_white_nc h_norm_ne

private theorem theorem1_uplinkRate_core (p_u ξ_u : ℝ) (s_u : Ω → ℂ)
    (hpu : 0 ≤ p_u) (h_su_unit : ∫ ω, ‖s_u ω‖ ^ 2 ∂μ = 1)
    (h_wishart : 1 / (∫ ω, (∑ r, ‖u_k ω r‖ ^ 2) ∂μ) =
      ((N_rh * N_rv : ℝ) - ((Fintype.card K_MEC + Fintype.card K_com : ℕ) : ℝ)) * ξ_u) :
    uatfBochnerUplinkRate B μ
      (fun ω ↦ (Real.sqrt p_u : ℂ) * s_u ω)
      (fun ω ↦ instCsiErrorInterf p_MEC p_com (e_MEC ω) (e_com ω) (u_k ω))
      (fun ω ↦ (α * s_rad ω) * (star (u_k ω) ⬝ᵥ
        (targetResponseMatrix N_rh N_rv N_th N_tv θ φ).mulVec
          ((Real.sqrt ρ : ℂ) • alignedUnitBeamformer N_th N_tv θ φ)))
      (fun ω ↦ s_rad ω * (star (u_k ω) ⬝ᵥ
        (rsiChannelMatrix χ_SI (ricianSIFadingMatrix κ_SI
          (targetResponseMatrix N_th N_tv N_rh N_rv θ_SI φ_SI) (G_NLoS ω))).mulVec
          ((Real.sqrt ρ : ℂ) • alignedUnitBeamformer N_th N_tv θ φ)))
      (fun ω ↦ star (u_k ω) ⬝ᵥ n_c ω) =
    uplinkRateFormula B p_u
      (((N_rh * N_rv : ℕ) : ℝ) - ((Fintype.card K_MEC + Fintype.card K_com : ℕ) : ℝ))
      ξ_u (interUserErrorInterf p_MEC ε_MEC p_com ε_com)
      (radarCrossInterf (N_th * N_tv) (‖α‖ ^ 2) χ_SI κ_SI
        (horizDirichletKernel N_th θ φ θ_SI φ_SI) (vertDirichletKernel N_tv φ φ_SI) ρ) σ_c_sq := by
  rw [uatfBochnerUplinkRate_def]
  have h_int_u := integrable_norm_sq_of_integrable_star_mul μ u_k h_u_int
  have h_ec := integral_norm_sq_aligned_echo_eq μ hNrh hNrv hNth hNtv θ φ hρ α
    (∫ ω, (∑ r, ‖u_k ω r‖ ^ 2) ∂μ) u_k s_rad h_u_int h_u_iso h_srad_unit h_srad_ec
  have h_rsi := integral_norm_sq_aligned_ricianRSI_eq μ hNrh hNrv hNth hNtv θ φ θ_SI φ_SI hH hV
    hχ hκ hρ (∫ ω, (∑ r, ‖u_k ω r‖ ^ 2) ∂μ) u_k s_rad G_NLoS h_u_int h_u_iso h_srad_unit
    h_srad_rsi h_int_nlos h_indep_nlos h_nlos_iid h_int_cross h_indep_cross h_nlos_mean
  rw [← Nat.cast_mul N_th N_tv] at h_ec h_rsi; rw [← Nat.cast_mul N_rh N_rv] at h_wishart
  exact uatfExpectedUplinkRate_eq_uplinkRateFormula B p_u _ ξ_u _ (N_th * N_tv) (‖α‖ ^ 2) χ_SI
    κ_SI (horizDirichletKernel N_th θ φ θ_SI φ_SI) (vertDirichletKernel N_tv φ φ_SI) ρ σ_c_sq
    _ _ _ _ _ _ (integral_norm_sq_sqrt_mul μ hpu s_u h_su_unit)
    (integral_instCsiErrorInterf_eq μ p_MEC ε_MEC p_com ε_com e_MEC e_com u_k h_int_u
      h_int_e_MEC h_indep_e_MEC h_white_e_MEC h_int_e_com h_indep_e_com h_white_e_com)
    h_ec h_rsi (integral_norm_sq_dotProduct_of_indep_white μ u_k n_c σ_c_sq h_int_nc h_int_u
      h_indep_nc h_white_nc) h_wishart h_norm_ne

/-- Closed-form achievable MEC user uplink offloading rate under the use-and-then-forget (UatF)
bound on a measure space $(\Omega,\mu)$, derived via Bochner integrals from unit-power symbols,
isotropic combining covariance, white MMSE CSI-error vectors, zero-mean i.i.d. unit-variance
Rician NLoS self-interference, white AWGN, and the zero-forcing inverse-Wishart identity
$1/\mathbb{E}[\|\boldsymbol{u}_k\|^2] = (N_{\mathtt{r}} - K)\xi_k$. -/
theorem theorem1_mecUplinkRate (ξ_MEC : K_MEC → ℝ) (k : K_MEC) (s_k : Ω → ℂ)
    (hpk : 0 ≤ p_MEC k) (h_sk_unit : ∫ ω, ‖s_k ω‖ ^ 2 ∂μ = 1)
    (h_wishart : 1 / (∫ ω, (∑ r, ‖u_k ω r‖ ^ 2) ∂μ) =
      ((N_rh * N_rv : ℝ) - ((Fintype.card K_MEC + Fintype.card K_com : ℕ) : ℝ)) * ξ_MEC k) :
    uatfBochnerUplinkRate B μ
      (fun ω ↦ (Real.sqrt (p_MEC k) : ℂ) * s_k ω)
      (fun ω ↦ instCsiErrorInterf p_MEC p_com (e_MEC ω) (e_com ω) (u_k ω))
      (fun ω ↦ (α * s_rad ω) * (star (u_k ω) ⬝ᵥ
        (targetResponseMatrix N_rh N_rv N_th N_tv θ φ).mulVec
          ((Real.sqrt ρ : ℂ) • alignedUnitBeamformer N_th N_tv θ φ)))
      (fun ω ↦ s_rad ω * (star (u_k ω) ⬝ᵥ
        (rsiChannelMatrix χ_SI (ricianSIFadingMatrix κ_SI
          (targetResponseMatrix N_th N_tv N_rh N_rv θ_SI φ_SI) (G_NLoS ω))).mulVec
          ((Real.sqrt ρ : ℂ) • alignedUnitBeamformer N_th N_tv θ φ)))
      (fun ω ↦ star (u_k ω) ⬝ᵥ n_c ω) =
    mecUplinkRate B (N_rh * N_rv) (N_th * N_tv) p_MEC ξ_MEC ε_MEC p_com ε_com
      (‖α‖ ^ 2) χ_SI κ_SI (horizDirichletKernel N_th θ φ θ_SI φ_SI)
      (vertDirichletKernel N_tv φ φ_SI) ρ σ_c_sq k := by
  rw [mecUplinkRate_def]; apply theorem1_uplinkRate_core <;> assumption

/-- Closed-form achievable uplink communication rate for a conventional communication user
$k' \in \mathcal{K}_{\mathtt{com}}$ under the use-and-then-forget (UatF) bound on a measure space
$(\Omega,\mu)$, derived symmetrically via Bochner integrals from unit-power symbols, isotropic
combining covariance, white MMSE CSI-error vectors, zero-mean i.i.d. unit-variance Rician NLoS
self-interference, white AWGN, and the zero-forcing inverse-Wishart identity. -/
theorem theorem1_commUplinkRate (ξ_com : K_com → ℝ) (k' : K_com) (s_k' : Ω → ℂ)
    (hpk' : 0 ≤ p_com k') (h_sk'_unit : ∫ ω, ‖s_k' ω‖ ^ 2 ∂μ = 1)
    (h_wishart : 1 / (∫ ω, (∑ r, ‖u_k ω r‖ ^ 2) ∂μ) =
      ((N_rh * N_rv : ℝ) - ((Fintype.card K_MEC + Fintype.card K_com : ℕ) : ℝ)) * ξ_com k') :
    uatfBochnerUplinkRate B μ
      (fun ω ↦ (Real.sqrt (p_com k') : ℂ) * s_k' ω)
      (fun ω ↦ instCsiErrorInterf p_MEC p_com (e_MEC ω) (e_com ω) (u_k ω))
      (fun ω ↦ (α * s_rad ω) * (star (u_k ω) ⬝ᵥ
        (targetResponseMatrix N_rh N_rv N_th N_tv θ φ).mulVec
          ((Real.sqrt ρ : ℂ) • alignedUnitBeamformer N_th N_tv θ φ)))
      (fun ω ↦ s_rad ω * (star (u_k ω) ⬝ᵥ
        (rsiChannelMatrix χ_SI (ricianSIFadingMatrix κ_SI
          (targetResponseMatrix N_th N_tv N_rh N_rv θ_SI φ_SI) (G_NLoS ω))).mulVec
          ((Real.sqrt ρ : ℂ) • alignedUnitBeamformer N_th N_tv θ φ)))
      (fun ω ↦ star (u_k ω) ⬝ᵥ n_c ω) =
    commUplinkRate B (N_rh * N_rv) (N_th * N_tv) p_MEC ε_MEC p_com ξ_com ε_com
      (‖α‖ ^ 2) χ_SI κ_SI (horizDirichletKernel N_th θ φ θ_SI φ_SI)
      (vertDirichletKernel N_tv φ φ_SI) ρ σ_c_sq k' := by
  rw [commUplinkRate_def]; apply theorem1_uplinkRate_core <;> assumption

end Theorem1

/-- Co-site radar cross-interference $I^{\mathtt{se}}(\rho)$ is non-decreasing in the radar
transmit power $\rho$. -/
theorem radarCrossInterf_mono_radarPower
    {N_t : ℕ} {α_sq χ_SI κ_SI D_H D_V ρ₁ ρ₂ : ℝ}
    (hα : 0 ≤ α_sq) (hχ : 0 ≤ χ_SI) (hκ : 0 ≤ κ_SI)
    (hDH : 0 ≤ D_H) (hDV : 0 ≤ D_V) (hρ : ρ₁ ≤ ρ₂) :
    radarCrossInterf N_t α_sq χ_SI κ_SI D_H D_V ρ₁ ≤
      radarCrossInterf N_t α_sq χ_SI κ_SI D_H D_V ρ₂ := by
  simp_rw [radarCrossInterf_def]; exact mul_le_mul_of_nonneg_right hρ (by positivity)

/-- Co-site radar cross-interference $I^{\mathtt{se}}(\rho)$ is strictly increasing in the radar
transmit power $\rho$ whenever the target echo path gain $|\alpha|^2 N_{\mathtt{t}}$ is positive. -/
theorem radarCrossInterf_strictMono_radarPower
    {N_t : ℕ} {α_sq χ_SI κ_SI D_H D_V ρ₁ ρ₂ : ℝ}
    (hNt : 0 < N_t) (hα : 0 < α_sq) (hχ : 0 ≤ χ_SI) (hκ : 0 ≤ κ_SI)
    (hDH : 0 ≤ D_H) (hDV : 0 ≤ D_V) (hρ : ρ₁ < ρ₂) :
    radarCrossInterf N_t α_sq χ_SI κ_SI D_H D_V ρ₁ <
      radarCrossInterf N_t α_sq χ_SI κ_SI D_H D_V ρ₂ := by
  simp_rw [radarCrossInterf_def]; exact mul_lt_mul_of_pos_right hρ (by positivity)

private theorem uplinkRateFormula_antitone_radarCrossInterf
    {B p_u dof ξ_u I_er I_se₁ I_se₂ σ_c_sq : ℝ}
    (hB : 0 ≤ B) (hp : 0 ≤ p_u) (hdof : 0 ≤ dof) (hξ : 0 ≤ ξ_u)
    (hIer : 0 ≤ I_er) (hIse₁ : 0 ≤ I_se₁) (hσ : 0 < σ_c_sq) (hIse : I_se₁ ≤ I_se₂) :
    uplinkRateFormula B p_u dof ξ_u I_er I_se₂ σ_c_sq ≤
      uplinkRateFormula B p_u dof ξ_u I_er I_se₁ σ_c_sq := by
  simp_rw [uplinkRateFormula_def]
  have hdiv : p_u * dof * ξ_u / (I_er + I_se₂ + σ_c_sq) ≤
      p_u * dof * ξ_u / (I_er + I_se₁ + σ_c_sq) :=
    div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  have harg₂ : 0 < 1 + p_u * dof * ξ_u / (I_er + I_se₂ + σ_c_sq) := by
    have : 0 ≤ p_u * dof * ξ_u / (I_er + I_se₂ + σ_c_sq) :=
      div_nonneg (by positivity) (by linarith)
    linarith
  exact mul_le_mul_of_nonneg_left ((Real.strictMonoOn_logb (by norm_num)).monotoneOn
    (Set.mem_Ioi.mpr harg₂) (Set.mem_Ioi.mpr (by linarith)) (by linarith)) hB

private theorem uplinkRateFormula_strictAnti_radarCrossInterf
    {B p_u dof ξ_u I_er I_se₁ I_se₂ σ_c_sq : ℝ}
    (hB : 0 < B) (hp : 0 < p_u) (hdof : 0 < dof) (hξ : 0 < ξ_u)
    (hIer : 0 ≤ I_er) (hIse₁ : 0 ≤ I_se₁) (hσ : 0 < σ_c_sq) (hIse : I_se₁ < I_se₂) :
    uplinkRateFormula B p_u dof ξ_u I_er I_se₂ σ_c_sq <
      uplinkRateFormula B p_u dof ξ_u I_er I_se₁ σ_c_sq := by
  simp_rw [uplinkRateFormula_def]
  have hdiv : p_u * dof * ξ_u / (I_er + I_se₂ + σ_c_sq) <
      p_u * dof * ξ_u / (I_er + I_se₁ + σ_c_sq) :=
    div_lt_div_of_pos_left (by positivity) (by linarith) (by linarith)
  have harg₂ : 0 < 1 + p_u * dof * ξ_u / (I_er + I_se₂ + σ_c_sq) := by
    have : 0 < p_u * dof * ξ_u / (I_er + I_se₂ + σ_c_sq) :=
      div_pos (by positivity) (by linarith)
    linarith
  exact mul_lt_mul_of_pos_left (Real.strictMonoOn_logb (by norm_num)
    (Set.mem_Ioi.mpr harg₂) (Set.mem_Ioi.mpr (by linarith)) (by linarith)) hB

section RadarPowerMonotonicity

variable {K_MEC K_com : Type*} [Fintype K_MEC] [Fintype K_com]
  {B : ℝ} {N_r N_t : ℕ} {p_MEC ε_MEC : K_MEC → ℝ} {p_com ε_com : K_com → ℝ}
  {α_sq χ_SI κ_SI D_H D_V ρ₁ ρ₂ σ_c_sq : ℝ}
  (hp_MEC : ∀ j, 0 ≤ p_MEC j) (hε_MEC : ∀ j, 0 ≤ ε_MEC j)
  (hp_com : ∀ j', 0 ≤ p_com j') (hε_com : ∀ j', 0 ≤ ε_com j')
  (hχ : 0 ≤ χ_SI) (hκ : 0 ≤ κ_SI) (hDH : 0 ≤ D_H) (hDV : 0 ≤ D_V) (hσ : 0 < σ_c_sq) (hρ₁ : 0 ≤ ρ₁)

include hp_MEC hε_MEC hp_com hε_com hχ hκ hDH hDV hσ hρ₁

/-- Increasing the radar transmit power $\rho$ raises target-echo and residual self-interference,
monotonically non-increasing the achievable MEC offloading rate
$R_k^{\mathtt{cp}}(\boldsymbol{p},\rho)$. -/
theorem mecUplinkRate_antitone_radarPower {ξ_MEC : K_MEC → ℝ} {k : K_MEC}
    (hB : 0 ≤ B) (hNr : Fintype.card K_MEC + Fintype.card K_com ≤ N_r)
    (hpk : 0 ≤ p_MEC k) (hξk : 0 ≤ ξ_MEC k) (hα : 0 ≤ α_sq) (hρ : ρ₁ ≤ ρ₂) :
    mecUplinkRate B N_r N_t p_MEC ξ_MEC ε_MEC p_com ε_com α_sq χ_SI κ_SI D_H D_V ρ₂ σ_c_sq k ≤
      mecUplinkRate B N_r N_t p_MEC ξ_MEC ε_MEC p_com ε_com α_sq χ_SI κ_SI D_H D_V ρ₁ σ_c_sq k := by
  simp_rw [mecUplinkRate_def]
  exact uplinkRateFormula_antitone_radarCrossInterf hB hpk (sub_nonneg.mpr (Nat.cast_le.mpr hNr))
    hξk (interUserErrorInterf_nonneg hp_MEC hε_MEC hp_com hε_com)
    (radarCrossInterf_nonneg hα hχ hκ hDH hDV hρ₁) hσ
    (radarCrossInterf_mono_radarPower hα hχ hκ hDH hDV hρ)

/-- Increasing the radar transmit power $\rho$ raises target-echo and residual self-interference,
monotonically non-increasing the achievable communication user uplink rate
$R_{k'}^{\mathtt{cm}}(\boldsymbol{p},\rho)$. -/
theorem commUplinkRate_antitone_radarPower {ξ_com : K_com → ℝ} {k' : K_com}
    (hB : 0 ≤ B) (hNr : Fintype.card K_MEC + Fintype.card K_com ≤ N_r)
    (hpk' : 0 ≤ p_com k') (hξk' : 0 ≤ ξ_com k') (hα : 0 ≤ α_sq) (hρ : ρ₁ ≤ ρ₂) :
    commUplinkRate B N_r N_t p_MEC ε_MEC p_com ξ_com ε_com α_sq χ_SI κ_SI D_H D_V ρ₂ σ_c_sq k' ≤
      commUplinkRate B N_r N_t p_MEC ε_MEC p_com ξ_com ε_com
        α_sq χ_SI κ_SI D_H D_V ρ₁ σ_c_sq k' := by
  simp_rw [commUplinkRate_def]
  exact uplinkRateFormula_antitone_radarCrossInterf hB hpk' (sub_nonneg.mpr (Nat.cast_le.mpr hNr))
    hξk' (interUserErrorInterf_nonneg hp_MEC hε_MEC hp_com hε_com)
    (radarCrossInterf_nonneg hα hχ hκ hDH hDV hρ₁) hσ
    (radarCrossInterf_mono_radarPower hα hχ hκ hDH hDV hρ)

/-- Under active user transmission and positive target/SI coupling, increasing the radar transmit
power $\rho$ strictly decreases the achievable MEC offloading rate
$R_k^{\mathtt{cp}}(\boldsymbol{p},\rho)$. -/
theorem mecUplinkRate_strictAnti_radarPower {ξ_MEC : K_MEC → ℝ} {k : K_MEC}
    (hB : 0 < B) (hNr : Fintype.card K_MEC + Fintype.card K_com < N_r)
    (hNt : 0 < N_t) (hpk : 0 < p_MEC k) (hξk : 0 < ξ_MEC k) (hα : 0 < α_sq) (hρ : ρ₁ < ρ₂) :
    mecUplinkRate B N_r N_t p_MEC ξ_MEC ε_MEC p_com ε_com α_sq χ_SI κ_SI D_H D_V ρ₂ σ_c_sq k <
      mecUplinkRate B N_r N_t p_MEC ξ_MEC ε_MEC p_com ε_com α_sq χ_SI κ_SI D_H D_V ρ₁ σ_c_sq k := by
  simp_rw [mecUplinkRate_def]
  exact uplinkRateFormula_strictAnti_radarCrossInterf hB hpk (sub_pos.mpr (Nat.cast_lt.mpr hNr))
    hξk (interUserErrorInterf_nonneg hp_MEC hε_MEC hp_com hε_com)
    (radarCrossInterf_nonneg hα.le hχ hκ hDH hDV hρ₁) hσ
    (radarCrossInterf_strictMono_radarPower hNt hα hχ hκ hDH hDV hρ)

/-- Under active user transmission and positive target/SI coupling, increasing the radar transmit
power $\rho$ strictly decreases the achievable communication user uplink rate
$R_{k'}^{\mathtt{cm}}(\boldsymbol{p},\rho)$. -/
theorem commUplinkRate_strictAnti_radarPower {ξ_com : K_com → ℝ} {k' : K_com}
    (hB : 0 < B) (hNr : Fintype.card K_MEC + Fintype.card K_com < N_r)
    (hNt : 0 < N_t) (hpk' : 0 < p_com k') (hξk' : 0 < ξ_com k') (hα : 0 < α_sq) (hρ : ρ₁ < ρ₂) :
    commUplinkRate B N_r N_t p_MEC ε_MEC p_com ξ_com ε_com α_sq χ_SI κ_SI D_H D_V ρ₂ σ_c_sq k' <
      commUplinkRate B N_r N_t p_MEC ε_MEC p_com ξ_com ε_com
        α_sq χ_SI κ_SI D_H D_V ρ₁ σ_c_sq k' := by
  simp_rw [commUplinkRate_def]
  exact uplinkRateFormula_strictAnti_radarCrossInterf hB hpk' (sub_pos.mpr (Nat.cast_lt.mpr hNr))
    hξk' (interUserErrorInterf_nonneg hp_MEC hε_MEC hp_com hε_com)
    (radarCrossInterf_nonneg hα.le hχ hκ hDH hDV hρ₁) hσ
    (radarCrossInterf_strictMono_radarPower hNt hα hχ hκ hDH hDV hρ)

end RadarPowerMonotonicity

/-! ### Section III-A & Appendix B: Massive-Array Degrees-of-Freedom and Power-Scaling Limits -/

/-- Per-antenna SINR slope $g_k = \frac{p_k \xi_k}{I^{\mathtt{er}}(\boldsymbol{p}) +
I^{\mathtt{se}}(\rho) + \sigma_c^2}$ in the fixed-user-power regime where $K$, $N_{\mathtt{t}}$,
pilot powers, user powers, and radar power are independent of $N_{\mathtt{r}}$. -/
noncomputable def fixedPowerSinrSlope (p_k ξ_k I_er I_se σ_c_sq : ℝ) : ℝ :=
  (p_k * ξ_k) / (I_er + I_se + σ_c_sq)

theorem fixedPowerSinrSlope_def (p_k ξ_k I_er I_se σ_c_sq : ℝ) :
    fixedPowerSinrSlope p_k ξ_k I_er I_se σ_c_sq =
      (p_k * ξ_k) / (I_er + I_se + σ_c_sq) := by rfl

theorem fixedPowerSinrSlope_pos {p_k ξ_k I_er I_se σ_c_sq : ℝ}
    (hp : 0 < p_k) (hξ : 0 < ξ_k) (hIer : 0 ≤ I_er) (hIse : 0 ≤ I_se) (hσ : 0 < σ_c_sq) :
    0 < fixedPowerSinrSlope p_k ξ_k I_er I_se σ_c_sq := by
  rw [fixedPowerSinrSlope_def]; exact div_pos (mul_pos hp hξ) (by linarith)

/-- Effective post-ZF SINR $\gamma_k(N_{\mathtt{r}}) = g_k (N_{\mathtt{r}} - K)$ as a function of
the receive array size $N_{\mathtt{r}}$ for fixed per-antenna SINR slope $g_k$ and total user
count $K$. -/
def fixedPowerSinr (g_k : ℝ) (K N_r : ℕ) : ℝ := g_k * ((N_r : ℝ) - (K : ℝ))

theorem fixedPowerSinr_def (g_k : ℝ) (K N_r : ℕ) :
    fixedPowerSinr g_k K N_r = g_k * ((N_r : ℝ) - (K : ℝ)) := by rfl

/-- Representation of the closed-form MEC uplink rate in terms of the fixed-power SINR
$\gamma_k(N_{\mathtt{r}}) = g_k(N_{\mathtt{r}} - K)$:
$R_k^{\mathtt{cp}} = B\log_2(1 + \gamma_k(N_{\mathtt{r}}))$. -/
theorem mecUplinkRate_eq_fixedPowerSinr
    {K_MEC K_com : Type*} [Fintype K_MEC] [Fintype K_com]
    (B : ℝ) (N_r N_t : ℕ) (p_MEC ξ_MEC ε_MEC : K_MEC → ℝ) (p_com ε_com : K_com → ℝ)
    (α_sq χ_SI κ_SI D_H D_V ρ σ_c_sq : ℝ) (k : K_MEC) :
    mecUplinkRate B N_r N_t p_MEC ξ_MEC ε_MEC p_com ε_com α_sq χ_SI κ_SI D_H D_V ρ σ_c_sq k =
      B * Real.logb 2 (1 + fixedPowerSinr
        (fixedPowerSinrSlope (p_MEC k) (ξ_MEC k) (interUserErrorInterf p_MEC ε_MEC p_com ε_com)
          (radarCrossInterf N_t α_sq χ_SI κ_SI D_H D_V ρ) σ_c_sq)
        (Fintype.card K_MEC + Fintype.card K_com) N_r) := by
  rw [mecUplinkRate_def, uplinkRateFormula_def, fixedPowerSinr_def, fixedPowerSinrSlope_def]
  congr 2; congr 1; ring

/-- In the fixed-power regime, the normalized SINR $\gamma_k(N_{\mathtt{r}}) / N_{\mathtt{r}}$
converges to the per-antenna SINR slope $g_k$ as $N_{\mathtt{r}} \to \infty$. -/
theorem tendsto_fixedPowerSinr_div_nr (g_k : ℝ) (K : ℕ) :
    Filter.Tendsto (fun N_r : ℕ ↦ fixedPowerSinr g_k K N_r / (N_r : ℝ))
      Filter.atTop (nhds g_k) := by
  have h_one_sub : Filter.Tendsto (fun N_r : ℕ ↦ g_k * (1 - (K : ℝ) / (N_r : ℝ)))
      Filter.atTop (nhds g_k) := by
    simpa [sub_zero, mul_one] using (tendsto_const_nhds (x := g_k)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (K : ℝ))).div_atTop tendsto_natCast_atTop_atTop))
  refine h_one_sub.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N_r hNr
  rw [fixedPowerSinr_def, mul_div_assoc, sub_div,
    div_self (Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hNr))]

/-- Logarithmic array-gain asymptotic expansion in the fixed-power regime:
$R_k^{\mathtt{cp}}(N_{\mathtt{r}}) - \left(B\log_2 N_{\mathtt{r}} + B\log_2 g_k\right) \to 0$
as $N_{\mathtt{r}} \to \infty$ whenever $g_k > 0$. -/
theorem tendsto_mecUplinkRate_sub_log2_nr (B g_k : ℝ) (K : ℕ) (hg : 0 < g_k) :
    Filter.Tendsto
      (fun N_r : ℕ ↦ B * Real.logb 2 (1 + fixedPowerSinr g_k K N_r) -
        (B * Real.logb 2 (N_r : ℝ) + B * Real.logb 2 g_k))
      Filter.atTop (nhds 0) := by
  have h_ratio : Filter.Tendsto (fun N_r : ℕ ↦ (1 + fixedPowerSinr g_k K N_r) / ((N_r : ℝ) * g_k))
      Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto
        (fun N_r : ℕ ↦ (1 / g_k) / (N_r : ℝ) + (fixedPowerSinr g_k K N_r / (N_r : ℝ)) / g_k)
        Filter.atTop (nhds 1) := by
      simpa [zero_add, div_self (ne_of_gt hg)] using
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add
          ((tendsto_fixedPowerSinr_div_nr g_k K).div_const g_k)
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N_r _
    rw [add_div, div_mul_eq_div_div_swap, div_mul_eq_div_div]
  have h_log : Filter.Tendsto
      (fun N_r : ℕ ↦ B * Real.logb 2 ((1 + fixedPowerSinr g_k K N_r) / ((N_r : ℝ) * g_k)))
      Filter.atTop (nhds 0) := by
    simpa [Function.comp_def, Real.logb, Real.log_one, zero_div, mul_zero] using
      (continuousAt_const.mul ((Real.continuousAt_log one_ne_zero).div_const _)).tendsto.comp
        h_ratio
  refine h_log.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop K] with N_r hNr
  have hNr_ne : (N_r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt hNr))
  have hsinr_pos : 0 < fixedPowerSinr g_k K N_r := by
    rw [fixedPowerSinr_def]; exact mul_pos hg (sub_pos.mpr (Nat.cast_lt.mpr hNr))
  rw [Real.logb_div (by linarith) (mul_ne_zero hNr_ne (ne_of_gt hg)),
    Real.logb_mul hNr_ne (ne_of_gt hg)]; ring

/-- Asymptotic uplink rate limit
$\bar{R}_k^{\mathtt{cp},\infty}(\rho) =
B \log_2\left(1 + \frac{P_k^{\mathtt{ref}}\xi_k}{I^{\mathtt{se}}(\rho) + \sigma_c^2}\right)$
as $N_{\mathtt{r}} \to \infty$ under the inverse-array transmit power scaling law
$p_u = P_u^{\mathtt{ref}} / N_{\mathtt{r}}$ for all $u \in \mathcal{K}$. -/
noncomputable def scaledPowerLimitRate (B P_ref_k ξ_k I_se σ_c_sq : ℝ) : ℝ :=
  B * Real.logb 2 (1 + P_ref_k * ξ_k / (I_se + σ_c_sq))

theorem scaledPowerLimitRate_def (B P_ref_k ξ_k I_se σ_c_sq : ℝ) :
    scaledPowerLimitRate B P_ref_k ξ_k I_se σ_c_sq =
      B * Real.logb 2 (1 + P_ref_k * ξ_k / (I_se + σ_c_sq)) := by rfl

/-- Under inverse-array transmit power scaling $p_k(N_{\mathtt{r}}) =
P_k^{\mathtt{ref}} / N_{\mathtt{r}}$ with fixed pilot powers, the desired-signal numerator
$p_k(N_{\mathtt{r}})(N_{\mathtt{r}} - K)\xi_k$ converges to $P_k^{\mathtt{ref}}\xi_k$ as
$N_{\mathtt{r}} \to \infty$. -/
theorem tendsto_scaledPowerDesiredSignal (P_ref_k ξ_k : ℝ) (K : ℕ) :
    Filter.Tendsto (fun N_r : ℕ ↦ (P_ref_k / (N_r : ℝ)) * ((N_r : ℝ) - (K : ℝ)) * ξ_k)
      Filter.atTop (nhds (P_ref_k * ξ_k)) :=
  ((tendsto_fixedPowerSinr_div_nr P_ref_k K).mul_const ξ_k).congr fun _ ↦ by
    rw [fixedPowerSinr_def]; ring

/-- Under inverse-array transmit power scaling $p_u(N_{\mathtt{r}}) =
P_u^{\mathtt{ref}} / N_{\mathtt{r}}$, the inter-user CSI estimation-error interference factors as
$I^{\mathtt{er}}(\boldsymbol{p}(N_{\mathtt{r}})) =
\frac{1}{N_{\mathtt{r}}} I^{\mathtt{er}}(\boldsymbol{P}^{\mathtt{ref}})$. -/
theorem scaledPowerInterUserErrorInterf_eq_div
    {K_MEC K_com : Type*} [Fintype K_MEC] [Fintype K_com]
    (P_ref_MEC ε_MEC : K_MEC → ℝ) (P_ref_com ε_com : K_com → ℝ) (N_r : ℕ) :
    interUserErrorInterf (fun j ↦ P_ref_MEC j / (N_r : ℝ)) ε_MEC
      (fun k' ↦ P_ref_com k' / (N_r : ℝ)) ε_com =
      interUserErrorInterf P_ref_MEC ε_MEC P_ref_com ε_com / (N_r : ℝ) := by
  simp_rw [interUserErrorInterf_def, div_eq_mul_inv, mul_right_comm _ (N_r : ℝ)⁻¹,
    ← Finset.sum_mul, ← add_mul]

/-- Under inverse-array transmit power scaling $p_u(N_{\mathtt{r}}) =
P_u^{\mathtt{ref}} / N_{\mathtt{r}}$ for all $u \in \mathcal{K}$, the aggregate inter-user CSI
estimation-error interference $I^{\mathtt{er}}(\boldsymbol{p}(N_{\mathtt{r}}))$ vanishes as
$N_{\mathtt{r}} \to \infty$. -/
theorem tendsto_scaledPowerInterUserErrorInterf
    {K_MEC K_com : Type*} [Fintype K_MEC] [Fintype K_com]
    (P_ref_MEC ε_MEC : K_MEC → ℝ) (P_ref_com ε_com : K_com → ℝ) :
    Filter.Tendsto
      (fun N_r : ℕ ↦ interUserErrorInterf (fun j ↦ P_ref_MEC j / (N_r : ℝ)) ε_MEC
        (fun k' ↦ P_ref_com k' / (N_r : ℝ)) ε_com)
      Filter.atTop (nhds 0) := by
  simp_rw [scaledPowerInterUserErrorInterf_eq_div]
  exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

private theorem tendsto_uplinkRateFormula_scaledPower
    {K_MEC K_com : Type*} [Fintype K_MEC] [Fintype K_com]
    (B P_ref_u ξ_u : ℝ) (P_ref_MEC ε_MEC : K_MEC → ℝ) (P_ref_com ε_com : K_com → ℝ)
    (I_se σ_c_sq : ℝ) (h_sig : 0 ≤ P_ref_u * ξ_u) (h_den : 0 < I_se + σ_c_sq) :
    Filter.Tendsto
      (fun N_r : ℕ ↦ uplinkRateFormula B (P_ref_u / (N_r : ℝ))
        ((N_r : ℝ) - ((Fintype.card K_MEC + Fintype.card K_com : ℕ) : ℝ)) ξ_u
        (interUserErrorInterf (fun j ↦ P_ref_MEC j / (N_r : ℝ)) ε_MEC
          (fun j' ↦ P_ref_com j' / (N_r : ℝ)) ε_com) I_se σ_c_sq)
      Filter.atTop (nhds (scaledPowerLimitRate B P_ref_u ξ_u I_se σ_c_sq)) := by
  simp_rw [uplinkRateFormula_def, scaledPowerLimitRate_def]
  have h_den_lim : Filter.Tendsto
      (fun N_r : ℕ ↦ interUserErrorInterf (fun j ↦ P_ref_MEC j / (N_r : ℝ)) ε_MEC
        (fun j' ↦ P_ref_com j' / (N_r : ℝ)) ε_com + I_se + σ_c_sq)
      Filter.atTop (nhds (I_se + σ_c_sq)) := by
    simpa [zero_add] using ((tendsto_scaledPowerInterUserErrorInterf P_ref_MEC ε_MEC P_ref_com
      ε_com).add_const I_se).add_const σ_c_sq
  have h_arg_ne : 1 + P_ref_u * ξ_u / (I_se + σ_c_sq) ≠ 0 := by
    have : 0 ≤ P_ref_u * ξ_u / (I_se + σ_c_sq) := div_nonneg h_sig h_den.le; linarith
  exact (continuousAt_const.mul ((Real.continuousAt_log h_arg_ne).div_const _)).tendsto.comp
    (tendsto_const_nhds.add
      ((tendsto_scaledPowerDesiredSignal P_ref_u ξ_u _).div h_den_lim (ne_of_gt h_den)))

section ScaledPower

variable {K_MEC K_com : Type*} [Fintype K_MEC] [Fintype K_com] (B : ℝ) (N_t : ℕ)
  (P_ref_MEC ε_MEC : K_MEC → ℝ) (P_ref_com ε_com : K_com → ℝ)
  (α_sq χ_SI κ_SI D_H D_V ρ σ_c_sq : ℝ)
  (h_den : 0 < radarCrossInterf N_t α_sq χ_SI κ_SI D_H D_V ρ + σ_c_sq)

include h_den

/-- Under the inverse-array transmit power scaling regime $p_u(N_{\mathtt{r}}) =
P_u^{\mathtt{ref}} / N_{\mathtt{r}}$ for all $u \in \mathcal{K}$, the MEC user uplink offloading
rate $R_k^{\mathtt{cp}}$ converges as $N_{\mathtt{r}} \to \infty$ to the finite ceiling
$\bar{R}_k^{\mathtt{cp},\infty}(\rho) =
B\log_2\left(1 + \frac{P_k^{\mathtt{ref}}\xi_k}{I^{\mathtt{se}}(\rho) + \sigma_c^2}\right)$,
in which co-site radar cross-interference $I^{\mathtt{se}}(\rho)$ persists. -/
theorem tendsto_mecUplinkRate_scaledPower (ξ_MEC : K_MEC → ℝ) (k : K_MEC)
    (h_sig : 0 ≤ P_ref_MEC k * ξ_MEC k) :
    Filter.Tendsto
      (fun N_r : ℕ ↦ mecUplinkRate B N_r N_t (fun j ↦ P_ref_MEC j / (N_r : ℝ)) ξ_MEC ε_MEC
        (fun k' ↦ P_ref_com k' / (N_r : ℝ)) ε_com α_sq χ_SI κ_SI D_H D_V ρ σ_c_sq k)
      Filter.atTop (nhds (scaledPowerLimitRate B (P_ref_MEC k) (ξ_MEC k)
        (radarCrossInterf N_t α_sq χ_SI κ_SI D_H D_V ρ) σ_c_sq)) := by
  simp_rw [mecUplinkRate_def]
  exact tendsto_uplinkRateFormula_scaledPower B _ _ P_ref_MEC ε_MEC P_ref_com ε_com _ σ_c_sq
    h_sig h_den

/-- Symmetrical asymptotic convergence of the conventional communication user uplink rate
$R_{k'}^{\mathtt{cm}}$ under the inverse-array transmit power scaling regime
$p_u(N_{\mathtt{r}}) = P_u^{\mathtt{ref}} / N_{\mathtt{r}}$. -/
theorem tendsto_commUplinkRate_scaledPower (ξ_com : K_com → ℝ) (k' : K_com)
    (h_sig : 0 ≤ P_ref_com k' * ξ_com k') :
    Filter.Tendsto
      (fun N_r : ℕ ↦ commUplinkRate B N_r N_t (fun j ↦ P_ref_MEC j / (N_r : ℝ)) ε_MEC
        (fun j' ↦ P_ref_com j' / (N_r : ℝ)) ξ_com ε_com α_sq χ_SI κ_SI D_H D_V ρ σ_c_sq k')
      Filter.atTop (nhds (scaledPowerLimitRate B (P_ref_com k') (ξ_com k')
        (radarCrossInterf N_t α_sq χ_SI κ_SI D_H D_V ρ) σ_c_sq)) := by
  simp_rw [commUplinkRate_def]
  exact tendsto_uplinkRateFormula_scaledPower B _ _ P_ref_MEC ε_MEC P_ref_com ε_com _ σ_c_sq
    h_sig h_den

end ScaledPower

/-- Positive co-site radar cross-interference $I^{\mathtt{se}}(\rho) > 0$ strictly lowers the
asymptotic power-scaled uplink rate ceiling $\bar{R}_k^{\mathtt{cp},\infty}(\rho)$ compared to the
radar-free baseline $I^{\mathtt{se}}(0) = 0$. -/
theorem scaledPowerLimitRate_lt_of_pos_radarCrossInterf
    {B P_ref_k ξ_k I_se σ_c_sq : ℝ}
    (hB : 0 < B) (h_sig : 0 < P_ref_k * ξ_k) (hσ : 0 < σ_c_sq) (hIse : 0 < I_se) :
    scaledPowerLimitRate B P_ref_k ξ_k I_se σ_c_sq <
      scaledPowerLimitRate B P_ref_k ξ_k 0 σ_c_sq := by
  rw [scaledPowerLimitRate_def, scaledPowerLimitRate_def]
  have hdiv := div_lt_div_of_pos_left h_sig (by linarith : 0 < 0 + σ_c_sq)
    (by linarith : 0 + σ_c_sq < I_se + σ_c_sq)
  have hpos : 0 < P_ref_k * ξ_k / (I_se + σ_c_sq) := div_pos h_sig (by linarith)
  exact mul_lt_mul_of_pos_left (Real.strictMonoOn_logb (by norm_num)
    (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith)) (by linarith)) hB

end Papers.arxiv_2610_10598
