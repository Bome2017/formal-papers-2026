module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavinia Bîrdac, Alexandru Fikl, Eva
   Kaslik, Raluca Mureșan, "Macroscopic Multistability and Bifurcations in Theta-Neuron
   Networks with Distributed Delays", arXiv:2607.17645, https://arxiv.org/abs/2607.17645.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17645.GeneralCharacteristic
public import Papers.arxiv_2607_17645.KernelExamples
public import Papers.arxiv_2607_17645.Type2DelayFree

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.ImplicitFunction

/-!
# Stability, Small-Delay Effect, and Hopf Bifurcations of Type 2 Equilibria

This module formalizes the delay stability and Hopf bifurcation analysis of type 2 equilibria
`z⋆ ∈ (-1, 1)` for the reduced macroscopic theta-neuron network with admissible and
phase-regular distributed delay kernels:

* **Delay-independent instability of the delay-free saddle `z_s⋆`**: for every admissible delay
  kernel and every mean delay `τ ≥ 0`, `z_s⋆` remains spectrally unstable.
* **Small-delay effect on the delay-free center `z_c⋆`**: via the complex implicit function
  theorem at `(τ, s) = (0, i √(a₂ - b₂))`, the conjugate root branches satisfy
  `s_±'(0) = -b₂ / 2` with `sign b₂ = sign κ`; combined with uniform closed right-half-plane root
  bounds and compactness, `z_c⋆` becomes spectrally asymptotically stable for small `τ > 0` when
  `κ > 0` and spectrally unstable for small `τ > 0` when `κ < 0`.
* **Hopf candidate curves for phase-regular kernels and concrete examples**: real/imaginary
  decomposition along `s = i ν / τ`, phase resonance `a(ν) = n π`, explicit parametric Hopf curves
  `Γ_{H,n}^{(2)}(l_τ)`, absence of Hopf bifurcations (and all-delay persistence of small-delay
  stability/instability) for the weak and strong Gamma kernels, and the explicit Dirac Hopf
  curves.
* **Dirac critical delays and alternating transversality**: exact characterization of purely
  imaginary roots at `τ_n^{(2)} = n π / √(a₂ - (-1)^n b₂)`, simplicity of `± i √(a₂ - (-1)^n b₂)`,
  and the alternating transversality identity `sign (Re s'(τ_n^{(2)})) = (-1)^{n + 1} sign κ`.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_17645.type2_saddle_delayIndep_unstable`,
  `Papers.arxiv_2607_17645.type2_saddle_delayIndep_unstable_polar`,
  `Papers.arxiv_2607_17645.type2SaddleEquil_delayIndep_unstable`: delay-independent instability
  of the type 2 delay-free saddle.
* `Papers.arxiv_2607_17645.b2Coeff_sign_eq_kappa_sign`,
  `Papers.arxiv_2607_17645.exists_branch_type2_center_small_delay`,
  `Papers.arxiv_2607_17645.type2_center_small_delay_stable_of_kappa_pos`,
  `Papers.arxiv_2607_17645.type2_center_small_delay_unstable_of_kappa_neg`,
  `Papers.arxiv_2607_17645.type2_center_small_delay_effect`,
  `Papers.arxiv_2607_17645.type2CenterEquil_small_delay_effect`: small-delay asymptotic root
  perturbation and stability/instability of the type 2 delay-free center.
* `Papers.arxiv_2607_17645.type2CharDelta_imag_eq_zero_iff`,
  `Papers.arxiv_2607_17645.type2_phase_imag_part_eq_zero_iff`,
  `Papers.arxiv_2607_17645.type2HopfKappa`, `Papers.arxiv_2607_17645.type2HopfEta`,
  `Papers.arxiv_2607_17645.type2Hopf_iff`: general phase-regular Hopf candidate curves.
* `Papers.arxiv_2607_17645.weakGammaPhase_ne_nat_mul_pi`,
  `Papers.arxiv_2607_17645.type2_weakGamma_no_imag_roots`,
  `Papers.arxiv_2607_17645.type2_weakGamma_all_delays_stable_of_kappa_pos`,
  `Papers.arxiv_2607_17645.type2_weakGamma_all_delays_unstable_of_kappa_neg`,
  `Papers.arxiv_2607_17645.strongGammaPhase_ne_nat_mul_pi`,
  `Papers.arxiv_2607_17645.type2_strongGamma_no_imag_roots`,
  `Papers.arxiv_2607_17645.type2_strongGamma_all_delays_stable_of_kappa_pos`,
  `Papers.arxiv_2607_17645.type2_strongGamma_all_delays_unstable_of_kappa_neg`: non-existence of
  Hopf bifurcations and all-delay stability/instability for weak and strong Gamma kernels.
* `Papers.arxiv_2607_17645.diracType2HopfKappa`,
  `Papers.arxiv_2607_17645.diracType2HopfEta`,
  `Papers.arxiv_2607_17645.diracType2Hopf_iff`,
  `Papers.arxiv_2607_17645.type2DiracCritDelay`,
  `Papers.arxiv_2607_17645.type2_dirac_imag_eq_zero_iff`,
  `Papers.arxiv_2607_17645.type2_dirac_hopf_transversality`,
  `Papers.arxiv_2607_17645.type2CenterEquil_dirac_hopf`: Dirac Hopf curves, critical delays,
  simplicity, and alternating transversality.

## Source correspondence

* `article_theta.tex` (`arXiv:2607.17645`):
  Section 5.2,
  Section 5.3,
  Section 5.4,
  Section 5.5.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_17645

open Filter MeasureTheory Metric Set Topology
open scoped Complex

/-! ### Delay-independent instability of the type 2 delay-free saddle -/

/-- Any type 2 delay-free saddle remains spectrally unstable for every admissible delay kernel
and every mean delay `τ ≥ 0`. -/
theorem type2_saddle_delayIndep_unstable {l : ℝ → Measure ℝ} {μ : Measure ℝ} {σ η κ z τ : ℝ}
    (h : IsAdmissibleDelayKernel l μ σ) (heq : IsType2Equilibrium η κ z)
    (hsad : IsDelayFreeType2Saddle κ z) (hτ : 0 ≤ τ) :
    IsSpectrallyUnstable (fun s ↦ cartesianCharDet η κ z (laplaceStieltjes μ) s τ) := by
  have hunstab := isSpectrallyUnstable_charDelta_of_lt h (p := 2) (by norm_num) hτ
    ((isDelayFreeType2Saddle_iff κ z).mp hsad).2
  rw [isSpectrallyUnstable_iff] at hunstab ⊢
  obtain ⟨s, hs_zero, hs_re⟩ := hunstab
  exact ⟨s, by rw [cartesianCharDet_type2_eq heq, type2CharDelta_def]; exact hs_zero, hs_re⟩

/-- Polar characteristic determinant version of delay-independent saddle instability for a nonzero
type 2 delay-free saddle `z ∈ (-1, 1) \ {0}`. -/
theorem type2_saddle_delayIndep_unstable_polar {l : ℝ → Measure ℝ} {μ : Measure ℝ}
    {σ η κ z τ : ℝ} (h : IsAdmissibleDelayKernel l μ σ) (heq : IsType2Equilibrium η κ z)
    (hz : z ≠ 0) (hsad : IsDelayFreeType2Saddle κ z) (hτ : 0 ≤ τ) :
    IsSpectrallyUnstable
      (fun s ↦ polarCharDet η κ |z| (if 0 < z then 0 else Real.pi) (laplaceStieltjes μ) s τ) := by
  have hcart := type2_saddle_delayIndep_unstable h heq hsad hτ
  rw [isSpectrallyUnstable_iff] at hcart ⊢
  obtain ⟨s, hs_zero, hs_re⟩ := hcart
  refine ⟨s, ?_, hs_re⟩
  rwa [polarCharDet_type2_eq heq hz, ← cartesianCharDet_type2_eq heq]

/-- Specialization of delay-independent saddle instability to the named type 2 saddle equilibrium
`z_s⋆ = type2SaddleEquil η κ` in the two-equilibrium region `0 < κ ∧ η_SN^{(2)}(κ) < η < 0`. -/
theorem type2SaddleEquil_delayIndep_unstable {l : ℝ → Measure ℝ} {μ : Measure ℝ} {σ η κ τ : ℝ}
    (h : IsAdmissibleDelayKernel l μ σ) (hκ : 0 < κ)
    (hη_gt : type2SaddleNodeEtaFn κ < η) (hη_lt : η < 0) (hτ : 0 ≤ τ) :
    IsSpectrallyUnstable
      (fun s ↦ cartesianCharDet η κ (type2SaddleEquil η κ) (laplaceStieltjes μ) s τ) := by
  obtain ⟨heq, hsad⟩ := type2SaddleEquil_spec hκ hη_gt hη_lt
  exact type2_saddle_delayIndep_unstable h heq hsad hτ

/-! ### Coefficient signs and small-delay perturbation of the type 2 delay-free center -/

/-- For every `z ∈ (-1, 1)`, the coefficient `a₂(z) = 4 ((1 - z) / (1 + z))²` is strictly
positive. -/
theorem a2Coeff_pos {z : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 1) : 0 < a2Coeff z := by
  rw [a2Coeff_apply]
  have h1 : 0 < 1 - z := by linarith [hz.2]
  have h2 : 0 < 1 + z := by linarith [hz.1]
  positivity

private lemma b2Coeff_factor_pos {z : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 1) :
    0 < (1 - z ^ 2) * (2 - z) := by
  have h1 : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
  have h2 : 0 < 2 - z := by linarith [hz.2]
  positivity

/-- For `z ∈ (-1, 1)`, `b₂(κ, z) > 0` if and only if `κ > 0`. -/
theorem b2Coeff_pos_iff {κ z : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 1) :
    0 < b2Coeff κ z ↔ 0 < κ := by
  rw [b2Coeff_apply, mul_assoc]
  exact mul_pos_iff_of_pos_right (b2Coeff_factor_pos hz)

/-- For `z ∈ (-1, 1)`, `b₂(κ, z) < 0` if and only if `κ < 0`. -/
theorem b2Coeff_neg_iff {κ z : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 1) :
    b2Coeff κ z < 0 ↔ κ < 0 := by
  have hfac := b2Coeff_factor_pos hz
  rw [b2Coeff_apply, mul_assoc]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- For `z ∈ (-1, 1)`, `b₂(κ, z) = 0` if and only if `κ = 0`. -/
theorem b2Coeff_eq_zero_iff {κ z : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 1) :
    b2Coeff κ z = 0 ↔ κ = 0 := by
  rw [b2Coeff_apply, mul_assoc, mul_eq_zero, or_iff_left (b2Coeff_factor_pos hz).ne']

/-- For `z ∈ (-1, 1)`, `sign (b₂(κ, z)) = sign κ`. -/
theorem b2Coeff_sign_eq_kappa_sign {κ z : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 1) :
    Real.sign (b2Coeff κ z) = Real.sign κ := by
  rcases lt_trichotomy κ 0 with hlt | rfl | hgt
  · rw [Real.sign_of_neg hlt, Real.sign_of_neg ((b2Coeff_neg_iff hz).mpr hlt)]
  · rw [Real.sign_zero, (b2Coeff_eq_zero_iff hz).mpr rfl, Real.sign_zero]
  · rw [Real.sign_of_pos hgt, Real.sign_of_pos ((b2Coeff_pos_iff hz).mpr hgt)]

/-- Implicit root branch near `(τ, s) = (0, i √(a₂ - b₂))` for a type 2 delay-free center:
the perturbed characteristic root satisfies `s(0) = i √(a₂ - b₂)`, `s'(0) = -b₂ / 2`, and is
locally unique in a ball around `i √(a₂ - b₂)`. -/
theorem exists_branch_type2_center_small_delay {l : ℝ → Measure ℝ} {μ : Measure ℝ}
    {σ κ z : ℝ} (h : IsAdmissibleDelayKernel l μ σ) (hc : IsDelayFreeType2Center κ z) :
    let ω₀ := Real.sqrt (a2Coeff z - b2Coeff κ z)
    0 < ω₀ ∧
    ∃ s : ℝ → ℂ,
      s 0 = Complex.I * (ω₀ : ℂ) ∧
      HasDerivAt s (-((b2Coeff κ z : ℂ) / 2)) 0 ∧
      (∀ᶠ τ in 𝓝 (0 : ℝ), type2CharDelta κ z (laplaceStieltjes μ) (s τ) τ = 0) ∧
      (∃ r > 0, ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ w ∈ Metric.ball (Complex.I * (ω₀ : ℂ)) r,
        type2CharDelta κ z (laplaceStieltjes μ) w τ = 0 → w = s τ) := by
  intro ω₀
  have hsub_pos : 0 < a2Coeff z - b2Coeff κ z :=
    sub_pos.mpr ((isDelayFreeType2Center_iff κ z).mp hc).2
  have hω₀_pos : 0 < ω₀ := Real.sqrt_pos.mpr hsub_pos
  set z₀ : ℂ := Complex.I * (ω₀ : ℂ)
  have hz₀_ne : z₀ ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω₀_pos.ne')
  let G : ℂ × ℂ → ℂ := fun q ↦
    q.2 ^ 2 + (a2Coeff z : ℂ) - (b2Coeff κ z : ℂ) * laplaceStieltjes μ (q.1 * q.2)
  have hopen : IsOpen {q : ℂ × ℂ | -σ < (q.1 * q.2).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_fst.mul continuous_snd))
  have hmem0 : ((0 : ℂ), z₀) ∈ {q : ℂ × ℂ | -σ < (q.1 * q.2).re} := by
    simp [h.sigma_pos]
  have hG_diff : ∀ᶠ q in 𝓝 ((0 : ℂ), z₀), DifferentiableAt ℂ G q := by
    filter_upwards [hopen.mem_nhds hmem0] with q hq
    exact ((differentiableAt_snd.pow 2).add (differentiableAt_const _)).sub
      ((differentiableAt_const _).mul
        (((h.hasDerivAt_laplaceStieltjes hq).differentiableAt).comp q
          (differentiableAt_fst.mul differentiableAt_snd)))
  have hG_diff0 : DifferentiableAt ℂ G ((0 : ℂ), z₀) := hG_diff.self_of_nhds
  have hG_zero : G ((0 : ℂ), z₀) = 0 := by
    dsimp only [G, z₀]
    rw [zero_mul, h.laplaceStieltjes_zero, mul_one, mul_pow, Complex.I_sq,
      ← Complex.ofReal_pow, Real.sq_sqrt hsub_pos.le, Complex.ofReal_sub]
    ring
  let dz : ℂ := 2 * z₀
  let dξ : ℂ := (b2Coeff κ z : ℂ) * z₀
  have hdz : dz ≠ 0 := mul_ne_zero (by norm_num) hz₀_ne
  have hG_z : HasDerivAt (fun w : ℂ ↦ G ((0 : ℂ), w)) dz z₀ := by
    have heq : (fun w : ℂ ↦ G ((0 : ℂ), w)) =
        fun w : ℂ ↦ w ^ 2 + ((a2Coeff z : ℂ) - (b2Coeff κ z : ℂ)) := by
      ext w
      dsimp only [G]
      rw [zero_mul, h.laplaceStieltjes_zero, mul_one]
      ring
    rw [heq]
    simpa [dz] using (hasDerivAt_pow 2 z₀).add_const ((a2Coeff z : ℂ) - (b2Coeff κ z : ℂ))
  have hG_ξ : HasDerivAt (fun ξ : ℂ ↦ G (ξ, z₀)) dξ (0 : ℂ) := by
    have hmul : HasDerivAt (fun ξ : ℂ ↦ ξ * z₀) z₀ (0 : ℂ) := by
      simpa using (hasDerivAt_id (0 : ℂ)).mul_const z₀
    have hL : HasDerivAt (fun ξ : ℂ ↦ laplaceStieltjes μ (ξ * z₀)) ((-1 : ℂ) * z₀) (0 : ℂ) := by
      have h0 := h.hasDerivAt_laplaceStieltjes_zero
      rw [show (0 : ℂ) = (0 : ℂ) * z₀ by simp] at h0
      exact h0.comp (0 : ℂ) hmul
    convert (hasDerivAt_const (0 : ℂ) (z₀ ^ 2 + (a2Coeff z : ℂ))).sub
      (hL.const_mul (b2Coeff κ z : ℂ)) using 1
    dsimp only [dξ]
    ring
  let mulDz : ℂ →L[ℂ] ℂ := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) dz
  let invDz : ℂ →L[ℂ] ℂ := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) dz⁻¹
  let equivDz : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.equivOfInverse mulDz invDz
    (fun w ↦ by
      simp only [mulDz, invDz, ContinuousLinearMap.smulRight_apply,
        one_apply_eq_self, smul_eq_mul]
      rw [mul_assoc, mul_inv_cancel₀ hdz, mul_one])
    (fun w ↦ by
      simp only [mulDz, invDz, ContinuousLinearMap.smulRight_apply,
        one_apply_eq_self, smul_eq_mul]
      rw [mul_assoc, inv_mul_cancel₀ hdz, mul_one])
  have hfd_inr : (equivDz : ℂ →L[ℂ] ℂ) =
      fderiv ℂ G ((0 : ℂ), z₀) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ :=
    ((hG_diff0.hasFDerivAt.comp z₀
      (hasFDerivAt_prodMk_right (0 : ℂ) z₀)).unique hG_z.hasFDerivAt).symm
  obtain ⟨ψ, hψ_ana, hψ0, hψ_eq, hψ_iff⟩ :=
    TauCeti.exists_jointImplicitFunction_of_eventually_differentiableAt hG_diff ⟨equivDz, hfd_inr⟩
  rw [hG_zero] at hψ_ana hψ0 hψ_eq hψ_iff
  let s : ℝ → ℂ := fun τ ↦ ψ ((τ : ℂ), 0)
  have hs0 : s 0 = z₀ := by simpa [s] using hψ0
  have hs_ev : ∀ᶠ τ in 𝓝 (0 : ℝ), type2CharDelta κ z (laplaceStieltjes μ) (s τ) τ = 0 := by
    have hcont : ContinuousAt (fun τ : ℝ ↦ ((τ : ℂ), (0 : ℂ))) 0 :=
      (Complex.continuous_ofReal.prodMk continuous_const).continuousAt
    refine (hcont.eventually (by simpa using hψ_eq)).mono fun τ hτ ↦ ?_
    simpa [G, s, type2CharDelta_apply] using hτ
  have hs_diff : DifferentiableAt ℝ s 0 :=
    ((hψ_ana.self_of_nhds).differentiableAt.restrictScalars ℝ).comp (0 : ℝ)
      (Complex.ofRealCLM.differentiableAt.prodMk (differentiableAt_const (0 : ℂ)))
  have hs_deriv : HasDerivAt s (-((b2Coeff κ z : ℂ) / 2)) 0 := by
    have hL : HasDerivAt s (deriv s 0) 0 := hs_diff.hasDerivAt
    have hpair : HasDerivAt (fun τ : ℝ ↦ ((τ : ℂ), s τ)) ((1 : ℂ), deriv s 0) 0 :=
      Complex.ofRealCLM.hasDerivAt.prodMk hL
    have hfd_G' : HasFDerivAt G ((fderiv ℂ G ((0 : ℂ), z₀)).restrictScalars ℝ)
        (((0 : ℝ) : ℂ), s 0) := by
      simpa [hs0] using hG_diff0.hasFDerivAt.restrictScalars ℝ
    have hcomp : HasDerivAt (fun τ : ℝ ↦ G ((τ : ℂ), s τ))
        (fderiv ℂ G ((0 : ℂ), z₀) ((1 : ℂ), deriv s 0)) 0 :=
      hfd_G'.comp_hasDerivAt 0 hpair
    have hzero_d : HasDerivAt (fun τ : ℝ ↦ G ((τ : ℂ), s τ)) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq
        (hs_ev.mono fun τ hτ ↦ by simpa [G, type2CharDelta_apply] using hτ)
    have hsum0 : fderiv ℂ G ((0 : ℂ), z₀) ((1 : ℂ), deriv s 0) = 0 := hcomp.unique hzero_d
    have hinl : fderiv ℂ G ((0 : ℂ), z₀) ((1 : ℂ), 0) = dξ := by
      have h1 : HasDerivAt (fun ξ : ℂ ↦ G (ξ, z₀))
          ((fderiv ℂ G ((0 : ℂ), z₀) ∘L ContinuousLinearMap.inl ℂ ℂ ℂ) 1) (0 : ℂ) :=
        (hG_diff0.hasFDerivAt.comp (0 : ℂ) (hasFDerivAt_prodMk_left (0 : ℂ) z₀)).hasDerivAt
      exact h1.unique hG_ξ
    have hinr : fderiv ℂ G ((0 : ℂ), z₀) (0, deriv s 0) = deriv s 0 * dz := by
      change (fderiv ℂ G ((0 : ℂ), z₀) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ) (deriv s 0) =
        mulDz (deriv s 0)
      exact congrArg (fun T : ℂ →L[ℂ] ℂ ↦ T (deriv s 0)) hfd_inr.symm
    have hsplit : fderiv ℂ G ((0 : ℂ), z₀) ((1 : ℂ), deriv s 0) =
        fderiv ℂ G ((0 : ℂ), z₀) ((1 : ℂ), 0) + fderiv ℂ G ((0 : ℂ), z₀) (0, deriv s 0) := by
      rw [← map_add]; congr 1; ext <;> simp
    rw [hsplit, hinl, hinr] at hsum0
    have heq : deriv s 0 = -((b2Coeff κ z : ℂ) / 2) := by
      have h1 : deriv s 0 = -(dξ / dz) := by
        rw [← neg_div, eq_div_iff hdz]
        linear_combination hsum0
      rw [h1]
      dsimp only [dξ, dz]
      field_simp [hz₀_ne]
    exact heq ▸ hL
  have huniq : ∃ r > 0, ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ w ∈ Metric.ball z₀ r,
      type2CharDelta κ z (laplaceStieltjes μ) w τ = 0 → w = s τ := by
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hψ_iff
    refine ⟨ε, hε, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with τ hτ w hw hzero
    have hdist : dist (((τ : ℂ), w), (0 : ℂ)) (((0 : ℂ), z₀), (0 : ℂ)) < ε := by
      rw [Prod.dist_eq, dist_self]
      refine max_lt ?_ hε
      rw [Prod.dist_eq, Complex.dist_eq, sub_zero, Complex.norm_real, Real.norm_eq_abs]
      exact max_lt (by simpa [Real.dist_eq] using mem_ball.mp hτ) (mem_ball.mp hw)
    exact ((hball hdist).mp (by simpa [G, type2CharDelta_apply] using hzero)).symm
  exact ⟨hω₀_pos, s, hs0, hs_deriv, hs_ev, huniq⟩

private lemma eventually_re_lt_zero_of_hasDerivAt_neg {s : ℝ → ℂ} {v : ℂ}
    (hs0 : (s 0).re = 0) (hd : HasDerivAt s v 0) (hv : v.re < 0) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), (s τ).re < 0 := by
  have hre : HasDerivAt (fun τ : ℝ ↦ (s τ).re) v.re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hd
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hre).mono_left
    (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt (mem_Ioi.mp ht))
  filter_upwards [hslope.eventually (Iio_mem_nhds hv), self_mem_nhdsWithin] with τ hτs hτpos
  have hpos : 0 < τ := mem_Ioi.mp hτpos
  rw [slope_def_field, hs0, sub_zero, sub_zero, div_lt_iff₀ hpos, zero_mul] at hτs
  exact hτs

private lemma eventually_re_pos_of_hasDerivAt_pos {s : ℝ → ℂ} {v : ℂ}
    (hs0 : (s 0).re = 0) (hd : HasDerivAt s v 0) (hv : 0 < v.re) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < (s τ).re := by
  have hre : HasDerivAt (fun τ : ℝ ↦ (s τ).re) v.re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hd
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hre).mono_left
    (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt (mem_Ioi.mp ht))
  filter_upwards [hslope.eventually (Ioi_mem_nhds hv), self_mem_nhdsWithin] with τ hτs hτpos
  have hpos : 0 < τ := mem_Ioi.mp hτpos
  rw [slope_def_field, hs0, sub_zero, sub_zero, lt_div_iff₀ hpos, zero_mul] at hτs
  exact hτs

/-- Small-delay stabilization of a type 2 delay-free center when `κ > 0`: there exists `τ₀ > 0`
such that `z_c⋆` is spectrally asymptotically stable for every `τ ∈ (0, τ₀)`. -/
theorem type2_center_small_delay_stable_of_kappa_pos {l : ℝ → Measure ℝ} {μ : Measure ℝ}
    {σ η κ z : ℝ} (h : IsAdmissibleDelayKernel l μ σ) (heq : IsType2Equilibrium η κ z)
    (hc : IsDelayFreeType2Center κ z) (hκ : 0 < κ) :
    ∃ τ₀ > 0, ∀ τ ∈ Ioo 0 τ₀,
      IsSpectrallyAsympStable (fun s ↦ cartesianCharDet η κ z (laplaceStieltjes μ) s τ) := by
  have hzI : z ∈ Ioo (-1 : ℝ) 1 := ((isDelayFreeType2Center_iff κ z).mp hc).1
  have hb_pos : 0 < b2Coeff κ z := (b2Coeff_pos_iff hzI).mpr hκ
  have ha_pos : 0 < a2Coeff z := a2Coeff_pos hzI
  obtain ⟨_, s, hs0, hs_deriv, _, r, hr_pos, huniq⟩ :=
    exists_branch_type2_center_small_delay h hc
  set ω₀ : ℝ := Real.sqrt (a2Coeff z - b2Coeff κ z)
  have hs0_re : (s 0).re = 0 := by rw [hs0]; simp
  have hv_neg : (-((b2Coeff κ z : ℂ) / 2)).re < 0 := by
    simp only [Complex.neg_re, Complex.div_ofNat_re, Complex.ofReal_re]
    linarith
  have hre_neg := eventually_re_lt_zero_of_hasDerivAt_neg hs0_re hs_deriv hv_neg
  have hcomb : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      (s τ).re < 0 ∧ ∀ w ∈ Metric.ball (Complex.I * (ω₀ : ℂ)) r,
        type2CharDelta κ z (laplaceStieltjes μ) w τ = 0 → w = s τ :=
    hre_neg.and (huniq.filter_mono nhdsWithin_le_nhds)
  obtain ⟨δ, hδ_pos, hδ_prop⟩ := (mem_nhdsGT_iff_exists_Ioo_subset.mp hcomb)
  by_contra hno
  push Not at hno
  have hseq : ∀ k : ℕ, ∃ τ ∈ Ioo (0 : ℝ) (1 / ((k : ℝ) + 1)),
      ∃ w : ℂ, type2CharDelta κ z (laplaceStieltjes μ) w τ = 0 ∧ 0 ≤ w.re := by
    intro k
    obtain ⟨τ, hτ_mem, hnot_stab⟩ := hno (1 / ((k : ℝ) + 1)) (by positivity)
    rw [isSpectrallyAsympStable_iff] at hnot_stab
    push Not at hnot_stab
    obtain ⟨w, hw_zero, hw_re⟩ := hnot_stab
    exact ⟨τ, hτ_mem, w, by rwa [cartesianCharDet_type2_eq heq] at hw_zero, hw_re⟩
  choose τs hτs_mem ws hws_zero hws_re using hseq
  let R₀ : ℝ := Real.sqrt (a2Coeff z + b2Coeff κ z)
  have hws_K : ∀ k : ℕ, ws k ∈ {w : ℂ | 0 ≤ w.re ∧ ‖w‖ ≤ R₀} := by
    intro k
    refine ⟨hws_re k, ?_⟩
    have hpow := norm_pow_le_of_charDelta_eq_zero h (p := 2) (hτs_mem k).1.le (hws_re k)
      (by rw [← type2CharDelta_def]; exact hws_zero k)
    rw [abs_of_pos ha_pos, abs_of_pos hb_pos] at hpow
    calc
      ‖ws k‖ = Real.sqrt (‖ws k‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (a2Coeff z + b2Coeff κ z) := Real.sqrt_le_sqrt hpow
  have hK_compact : IsCompact {w : ℂ | 0 ≤ w.re ∧ ‖w‖ ≤ R₀} :=
    (isCompact_closedBall (0 : ℂ) R₀).of_isClosed_subset
      ((isClosed_le continuous_const Complex.continuous_re).inter
        (isClosed_le continuous_norm continuous_const))
      (fun _ hw ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hw.2)
  obtain ⟨w₀, hw₀_K, φ, hφ_mono, hφ_tend⟩ := hK_compact.isSeqCompact hws_K
  have hτs_tend : Tendsto τs atTop (𝓝 (0 : ℝ)) := by
    refine squeeze_zero (fun k ↦ (hτs_mem k).1.le) (fun k ↦ (hτs_mem k).2.le) ?_
    exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hτφ_tend : Tendsto (fun k ↦ τs (φ k)) atTop (𝓝 (0 : ℝ)) :=
    hτs_tend.comp hφ_mono.tendsto_atTop
  have hopen_U : IsOpen {q : ℝ × ℂ | -σ < q.1 * q.2.re} :=
    isOpen_lt continuous_const (continuous_fst.mul (Complex.continuous_re.comp continuous_snd))
  have hmem_U : ((0 : ℝ), w₀) ∈ {q : ℝ × ℂ | -σ < q.1 * q.2.re} := by
    simp [h.sigma_pos]
  have hcontAt : ContinuousAt
      (fun q : ℝ × ℂ ↦ charDelta 2 (a2Coeff z) (b2Coeff κ z) (laplaceStieltjes μ) q.2 q.1)
      ((0 : ℝ), w₀) :=
    (continuousOn_charDelta h 2 (a2Coeff z) (b2Coeff κ z)).continuousAt (hopen_U.mem_nhds hmem_U)
  have hw₀_zero : cartesianCharDet η κ z (laplaceStieltjes μ) w₀ 0 = 0 := by
    rw [cartesianCharDet_type2_eq heq, type2CharDelta_def]
    have hpair : Tendsto (fun k ↦ (τs (φ k), ws (φ k))) atTop (𝓝 ((0 : ℝ), w₀)) := by
      rw [nhds_prod_eq]
      exact hτφ_tend.prodMk hφ_tend
    exact tendsto_nhds_unique (hcontAt.tendsto.comp hpair)
      (tendsto_const_nhds.congr fun k ↦ by
        rw [← type2CharDelta_def]; exact (hws_zero (φ k)).symm)
  have hw₀_pm := ((isDelayFreeType2Center_charRoots_iff h heq hc).2 w₀).mp hw₀_zero
  have hτ_small : ∀ᶠ k in atTop, τs (φ k) ∈ Ioo 0 δ :=
    (hτφ_tend.eventually (Iio_mem_nhds hδ_pos)).mono fun k hk ↦ ⟨(hτs_mem (φ k)).1, hk⟩
  have hw_near : ∀ᶠ k in atTop, ws (φ k) ∈ Metric.ball w₀ r :=
    hφ_tend.eventually (Metric.ball_mem_nhds w₀ hr_pos)
  obtain ⟨k, hkτ, hkw⟩ := (hτ_small.and hw_near).exists
  obtain ⟨hs_neg, hloc⟩ := hδ_prop hkτ
  rcases hw₀_pm with rfl | rfl
  · have heq_s : ws (φ k) = s (τs (φ k)) := hloc (ws (φ k)) hkw (hws_zero (φ k))
    linarith [hws_re (φ k), heq_s ▸ hs_neg]
  · have hconj_mem : starRingEnd ℂ (ws (φ k)) ∈ Metric.ball (Complex.I * (ω₀ : ℂ)) r := by
      rw [mem_ball, Complex.dist_eq]
      have hstar : starRingEnd ℂ (-(Complex.I * (ω₀ : ℂ))) = Complex.I * (ω₀ : ℂ) := by simp
      rw [← hstar, ← map_sub, RCLike.norm_conj, ← Complex.dist_eq]
      exact mem_ball.mp hkw
    have hconj_zero : type2CharDelta κ z (laplaceStieltjes μ)
        (starRingEnd ℂ (ws (φ k))) (τs (φ k)) = 0 := by
      rw [type2CharDelta_def, charDelta_conj, ← type2CharDelta_def, hws_zero (φ k), map_zero]
    have heq_s : starRingEnd ℂ (ws (φ k)) = s (τs (φ k)) :=
      hloc (starRingEnd ℂ (ws (φ k))) hconj_mem hconj_zero
    have hre_eq : (ws (φ k)).re = (s (τs (φ k))).re := by
      simpa using congrArg Complex.re heq_s
    linarith [hws_re (φ k), hre_eq ▸ hs_neg]

/-- Small-delay destabilization of a type 2 delay-free center when `κ < 0`: there exists `τ₀ > 0`
such that `z_c⋆` is spectrally unstable for every `τ ∈ (0, τ₀)`. -/
theorem type2_center_small_delay_unstable_of_kappa_neg {l : ℝ → Measure ℝ} {μ : Measure ℝ}
    {σ η κ z : ℝ} (h : IsAdmissibleDelayKernel l μ σ) (heq : IsType2Equilibrium η κ z)
    (hc : IsDelayFreeType2Center κ z) (hκ : κ < 0) :
    ∃ τ₀ > 0, ∀ τ ∈ Ioo 0 τ₀,
      IsSpectrallyUnstable (fun s ↦ cartesianCharDet η κ z (laplaceStieltjes μ) s τ) := by
  have hb_neg : b2Coeff κ z < 0 :=
    (b2Coeff_neg_iff ((isDelayFreeType2Center_iff κ z).mp hc).1).mpr hκ
  obtain ⟨_, s, hs0, hs_deriv, hs_ev, _⟩ := exists_branch_type2_center_small_delay h hc
  have hs0_re : (s 0).re = 0 := by rw [hs0]; simp
  have hv_pos : 0 < (-((b2Coeff κ z : ℂ) / 2)).re := by
    simp only [Complex.neg_re, Complex.div_ofNat_re, Complex.ofReal_re]
    linarith
  have hre_pos := eventually_re_pos_of_hasDerivAt_pos hs0_re hs_deriv hv_pos
  have hcomb : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      0 < (s τ).re ∧ type2CharDelta κ z (laplaceStieltjes μ) (s τ) τ = 0 :=
    hre_pos.and (hs_ev.filter_mono nhdsWithin_le_nhds)
  obtain ⟨τ₀, hτ₀_pos, hτ₀_prop⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hcomb
  refine ⟨τ₀, hτ₀_pos, fun τ hτ ↦ ?_⟩
  obtain ⟨hre, hzero⟩ := hτ₀_prop hτ
  rw [isSpectrallyUnstable_iff]
  exact ⟨s τ, by rw [cartesianCharDet_type2_eq heq]; exact hzero, hre⟩

/-- Combined small-delay effect on a type 2 delay-free center (`κ ≠ 0`): for all sufficiently
small `τ > 0`, `z_c⋆` is spectrally asymptotically stable when `κ > 0` and spectrally unstable
when `κ < 0`. -/
theorem type2_center_small_delay_effect {l : ℝ → Measure ℝ} {μ : Measure ℝ}
    {σ η κ z : ℝ} (h : IsAdmissibleDelayKernel l μ σ) (heq : IsType2Equilibrium η κ z)
    (hc : IsDelayFreeType2Center κ z) (hκ : κ ≠ 0) :
    ∃ τ₀ > 0, ∀ τ ∈ Ioo 0 τ₀,
      (0 < κ →
        IsSpectrallyAsympStable (fun s ↦ cartesianCharDet η κ z (laplaceStieltjes μ) s τ)) ∧
      (κ < 0 →
        IsSpectrallyUnstable (fun s ↦ cartesianCharDet η κ z (laplaceStieltjes μ) s τ)) := by
  rcases lt_or_gt_of_ne hκ with hneg | hpos
  · obtain ⟨τ₀, hτ₀, hstab⟩ := type2_center_small_delay_unstable_of_kappa_neg h heq hc hneg
    exact ⟨τ₀, hτ₀, fun τ hτ ↦ ⟨fun hgt ↦ absurd hgt (not_lt.mpr hneg.le), fun _ ↦ hstab τ hτ⟩⟩
  · obtain ⟨τ₀, hτ₀, hstab⟩ := type2_center_small_delay_stable_of_kappa_pos h heq hc hpos
    exact ⟨τ₀, hτ₀, fun τ hτ ↦ ⟨fun _ ↦ hstab τ hτ, fun hlt ↦ absurd hlt (not_lt.mpr hpos.le)⟩⟩

/-- Specialization of the small-delay effect to the named delay-free center `type2CenterEquil η κ`
whenever `0 < η` or `(0 < κ ∧ η_SN^{(2)}(κ) < η < 0)` and `κ ≠ 0`. -/
theorem type2CenterEquil_small_delay_effect {l : ℝ → Measure ℝ} {μ : Measure ℝ}
    {σ η κ : ℝ} (h : IsAdmissibleDelayKernel l μ σ)
    (hreg : 0 < η ∨ (0 < κ ∧ type2SaddleNodeEtaFn κ < η ∧ η < 0)) (hκ : κ ≠ 0) :
    ∃ τ₀ > 0, ∀ τ ∈ Ioo 0 τ₀,
      (0 < κ →
        IsSpectrallyAsympStable
          (fun s ↦ cartesianCharDet η κ (type2CenterEquil η κ) (laplaceStieltjes μ) s τ)) ∧
      (κ < 0 →
        IsSpectrallyUnstable
          (fun s ↦ cartesianCharDet η κ (type2CenterEquil η κ) (laplaceStieltjes μ) s τ)) := by
  obtain ⟨heq, hc⟩ := type2CenterEquil_spec hreg
  exact type2_center_small_delay_effect h heq hc hκ

/-! ### Hopf candidate curves for phase-regular kernels and concrete kernel examples -/

/-- Real and imaginary part decomposition of `Δ₂(i ν / τ, τ) = 0` for a phase-regular delay
kernel with `τ > 0` and `ν > 0`. -/
theorem type2CharDelta_imag_eq_zero_iff {l : ℝ → Measure ℝ} {μ : Measure ℝ} {σ : ℝ}
    {r a : ℝ → ℝ} (hp : IsPhaseRegularKernel l μ σ r a) {κ u τ ν : ℝ}
    (hτ : 0 < τ) (hν : 0 < ν) :
    type2CharDelta κ u (laplaceStieltjes μ) (Complex.I * ((ν / τ : ℝ) : ℂ)) τ = 0 ↔
      -ν ^ 2 / τ ^ 2 + a2Coeff u - b2Coeff κ u * r ν * Real.cos (a ν) = 0 ∧
        b2Coeff κ u * r ν * Real.sin (a ν) = 0 := by
  have harg : (τ : ℂ) * (Complex.I * ((ν / τ : ℝ) : ℂ)) = Complex.I * (ν : ℂ) := by
    rw [← mul_assoc, mul_comm (τ : ℂ) Complex.I, mul_assoc, ← Complex.ofReal_mul,
      mul_div_cancel₀ _ hτ.ne']
  have hsq : (Complex.I * ((ν / τ : ℝ) : ℂ)) ^ 2 = ((-ν ^ 2 / τ ^ 2 : ℝ) : ℂ) := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, div_pow, neg_one_mul, ← Complex.ofReal_neg,
      neg_div]
  rw [type2CharDelta_apply, harg, hsq, Complex.ext_iff]
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.zero_re, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.zero_im,
    hp.re_laplace_I_mul hν.le, hp.im_laplace_I_mul hν.le, zero_mul, sub_zero, zero_add]
  constructor <;> rintro ⟨hre, him⟩ <;> constructor <;> linarith

/-- Phase resonance characterization for `κ ≠ 0`, `u ∈ (-1, 1)`, and `ν > 0`:
`b₂(κ, u) r(ν) sin (a(ν)) = 0` holds if and only if `a(ν) = n π` for some `n ≥ 1`. -/
theorem type2_phase_imag_part_eq_zero_iff {l : ℝ → Measure ℝ} {μ : Measure ℝ} {σ : ℝ}
    {r a : ℝ → ℝ} (hp : IsPhaseRegularKernel l μ σ r a) {κ u ν : ℝ}
    (hκ : κ ≠ 0) (hu : u ∈ Ioo (-1 : ℝ) 1) (hν : 0 < ν) :
    b2Coeff κ u * r ν * Real.sin (a ν) = 0 ↔ ∃ n : ℕ, 1 ≤ n ∧ a ν = (n : ℝ) * Real.pi := by
  have hb_ne : b2Coeff κ u ≠ 0 := mt (b2Coeff_eq_zero_iff hu).mp hκ
  have hr_ne : r ν ≠ 0 := (hp.r_pos hν.le).ne'
  rw [mul_eq_zero, mul_eq_zero, or_iff_right hb_ne, or_iff_right hr_ne, Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    have ha_pos : 0 < a ν := hp.a_pos hν
    have hk_pos : (0 : ℤ) < k := by
      exact_mod_cast pos_of_mul_pos_left (hk.symm ▸ ha_pos) Real.pi_pos.le
    lift k to ℕ using hk_pos.le
    exact ⟨k, by exact_mod_cast hk_pos, by exact_mod_cast hk.symm⟩
  · rintro ⟨n, _, hn⟩
    exact ⟨(n : ℤ), by exact_mod_cast hn.symm⟩

/-- Parametric `κ`-coordinate of the `n`-th type 2 Hopf candidate curve `Γ_{H,n}^{(2)}(l_τ)` for a
phase-regular kernel with modulus function `r`. -/
noncomputable def type2HopfKappa (r : ℝ → ℝ) (n : ℕ) (ν τ u : ℝ) : ℝ :=
  (-1 : ℝ) ^ n * (4 * ((1 - u) / (1 + u)) ^ 2 - ν ^ 2 / τ ^ 2) /
    ((1 - u ^ 2) * (2 - u) * r ν)

lemma type2HopfKappa_def (r : ℝ → ℝ) (n : ℕ) (ν τ : ℝ) :
    type2HopfKappa r n ν τ = fun u ↦
      (-1 : ℝ) ^ n * (4 * ((1 - u) / (1 + u)) ^ 2 - ν ^ 2 / τ ^ 2) /
        ((1 - u ^ 2) * (2 - u) * r ν) := by
  rfl

@[simp]
lemma type2HopfKappa_apply (r : ℝ → ℝ) (n : ℕ) (ν τ u : ℝ) :
    type2HopfKappa r n ν τ u =
      (-1 : ℝ) ^ n * (4 * ((1 - u) / (1 + u)) ^ 2 - ν ^ 2 / τ ^ 2) /
        ((1 - u ^ 2) * (2 - u) * r ν) := by
  rfl

/-- Parametric `η`-coordinate of the `n`-th type 2 Hopf candidate curve `Γ_{H,n}^{(2)}(l_τ)` for a
phase-regular kernel with modulus function `r`. -/
noncomputable def type2HopfEta (r : ℝ → ℝ) (n : ℕ) (ν τ u : ℝ) : ℝ :=
  ((1 - u) / (1 + u)) ^ 2 -
    (-1 : ℝ) ^ n * ((3 - u) / (2 * (1 + u) * (2 - u) * r ν)) *
      (4 * ((1 - u) / (1 + u)) ^ 2 - ν ^ 2 / τ ^ 2)

lemma type2HopfEta_def (r : ℝ → ℝ) (n : ℕ) (ν τ : ℝ) :
    type2HopfEta r n ν τ = fun u ↦
      ((1 - u) / (1 + u)) ^ 2 -
        (-1 : ℝ) ^ n * ((3 - u) / (2 * (1 + u) * (2 - u) * r ν)) *
          (4 * ((1 - u) / (1 + u)) ^ 2 - ν ^ 2 / τ ^ 2) := by
  rfl

@[simp]
lemma type2HopfEta_apply (r : ℝ → ℝ) (n : ℕ) (ν τ u : ℝ) :
    type2HopfEta r n ν τ u =
      ((1 - u) / (1 + u)) ^ 2 -
        (-1 : ℝ) ^ n * ((3 - u) / (2 * (1 + u) * (2 - u) * r ν)) *
          (4 * ((1 - u) / (1 + u)) ^ 2 - ν ^ 2 / τ ^ 2) := by
  rfl

/-- Equivalence characterizing the type 2 Hopf candidate curves `Γ_{H,n}^{(2)}(l_τ)`: whenever
`a(ν) = n π` with `τ > 0`, `ν > 0`, and `u ∈ (-1, 1)`, `u` is a type 2 equilibrium with
`Δ₂(i ν / τ, τ) = 0` if and only if `(κ, η) = (type2HopfKappa r n ν τ u, type2HopfEta r n ν τ u)`.
-/
theorem type2Hopf_iff {l : ℝ → Measure ℝ} {μ : Measure ℝ} {σ : ℝ} {r a : ℝ → ℝ}
    (hp : IsPhaseRegularKernel l μ σ r a) {η κ u τ ν : ℝ} {n : ℕ}
    (hτ : 0 < τ) (hν : 0 < ν) (ha : a ν = (n : ℝ) * Real.pi) (hu : u ∈ Ioo (-1 : ℝ) 1) :
    IsType2Equilibrium η κ u ∧
        type2CharDelta κ u (laplaceStieltjes μ) (Complex.I * ((ν / τ : ℝ) : ℂ)) τ = 0 ↔
      κ = type2HopfKappa r n ν τ u ∧ η = type2HopfEta r n ν τ u := by
  have h1u : 1 + u ≠ 0 := by linarith [hu.1]
  have h1mu : 1 - u ≠ 0 := by linarith [hu.2]
  have h1u2 : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2]
  have h2u : 2 - u ≠ 0 := by linarith [hu.2]
  have hr : r ν ≠ 0 := (hp.r_pos hν.le).ne'
  have hden : (1 - u ^ 2) * (2 - u) * r ν ≠ 0 := mul_ne_zero (mul_ne_zero h1u2 h2u) hr
  have hsign_sq : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hcos : Real.cos (a ν) = (-1 : ℝ) ^ n := by rw [ha]; exact Real.cos_nat_mul_pi n
  have hsin : Real.sin (a ν) = 0 := by rw [ha]; exact Real.sin_nat_mul_pi n
  rw [isType2Equilibrium_iff_type2EquilFn hu, type2CharDelta_imag_eq_zero_iff hp hτ hν,
    hcos, hsin, mul_zero, eq_self_iff_true, and_true, a2Coeff_apply, b2Coeff_apply]
  have hκ_iff : -ν ^ 2 / τ ^ 2 + 4 * ((1 - u) / (1 + u)) ^ 2 -
      κ * (1 - u ^ 2) * (2 - u) * r ν * (-1 : ℝ) ^ n = 0 ↔
      κ = type2HopfKappa r n ν τ u := by
    rw [type2HopfKappa_apply, eq_div_iff hden]
    constructor
    · intro hre
      have hmul : κ * ((1 - u ^ 2) * (2 - u) * r ν) * ((-1 : ℝ) ^ n) ^ 2 =
          (-1 : ℝ) ^ n * (4 * ((1 - u) / (1 + u)) ^ 2 - ν ^ 2 / τ ^ 2) := by
        linear_combination -((-1 : ℝ) ^ n) * hre
      rwa [hsign_sq, mul_one] at hmul
    · intro hκ_eq
      have h1 : κ * ((1 - u ^ 2) * (2 - u) * r ν) * (-1 : ℝ) ^ n =
          ((-1 : ℝ) ^ n) ^ 2 * (4 * ((1 - u) / (1 + u)) ^ 2 - ν ^ 2 / τ ^ 2) := by
        linear_combination (-1 : ℝ) ^ n * hκ_eq
      rw [hsign_sq, one_mul] at h1
      linear_combination -h1
  have hη_eq : type2EquilFn (type2HopfKappa r n ν τ u) u = type2HopfEta r n ν τ u := by
    rw [type2EquilFn_apply, type2HopfKappa_apply, type2HopfEta_apply]
    field_simp [h1u, h1mu, h1u2, h2u, hr]
    ring
  rw [hκ_iff]
  constructor
  · rintro ⟨hFn, hκ_eq⟩
    exact ⟨hκ_eq, by rw [← hFn, hκ_eq, hη_eq]⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨hη_eq, rfl⟩

/-- Absence of purely imaginary roots for any phase-regular kernel whose phase never hits a
positive integer multiple of `π`. -/
theorem type2_phaseRegular_no_imag_roots_of_phase_ne {l : ℝ → Measure ℝ} {μ : Measure ℝ}
    {σ η κ z τ : ℝ} {r a : ℝ → ℝ} (hp : IsPhaseRegularKernel l μ σ r a)
    (hne : ∀ n : ℕ, 1 ≤ n → ∀ ν : ℝ, 0 < ν → a ν ≠ (n : ℝ) * Real.pi)
    (heq : IsType2Equilibrium η κ z) (hc : IsDelayFreeType2Center κ z)
    (hκ : κ ≠ 0) (hτ : 0 < τ) (ω : ℝ) :
    cartesianCharDet η κ z (laplaceStieltjes μ) (Complex.I * (ω : ℂ)) τ ≠ 0 := by
  obtain ⟨hzI, hab⟩ := (isDelayFreeType2Center_iff κ z).mp hc
  rw [cartesianCharDet_type2_eq heq]
  have hpos_case : ∀ ω' : ℝ, 0 < ω' →
      type2CharDelta κ z (laplaceStieltjes μ) (Complex.I * (ω' : ℂ)) τ ≠ 0 := by
    intro ω' hω' hzero
    set ν : ℝ := ω' * τ
    have hν : 0 < ν := mul_pos hω' hτ
    have hω'_eq : ω' = ν / τ := (mul_div_cancel_right₀ ω' hτ.ne').symm
    rw [hω'_eq, type2CharDelta_imag_eq_zero_iff hp hτ hν] at hzero
    obtain ⟨n, hn, ha⟩ := (type2_phase_imag_part_eq_zero_iff hp hκ hzI hν).mp hzero.2
    exact hne n hn ν hν ha
  rcases lt_trichotomy ω 0 with hlt | rfl | hgt
  · intro hzero
    have hconj := charDelta_conj 2 (a2Coeff z) (b2Coeff κ z) μ (Complex.I * (ω : ℂ)) τ
    have hstar : starRingEnd ℂ (Complex.I * (ω : ℂ)) = Complex.I * ((-ω : ℝ) : ℂ) := by
      simp [mul_comm]
    rw [hstar, ← type2CharDelta_def, hzero, map_zero] at hconj
    exact hpos_case (-ω) (neg_pos.mpr hlt) hconj
  · intro hzero
    rw [Complex.ofReal_zero, mul_zero, type2CharDelta_def,
      charDelta_zero_eq_zero_iff hp.admissible (by norm_num)] at hzero
    exact hab.ne' hzero
  · exact hpos_case ω hgt

/-- All-delay spectral asymptotic stability for `κ > 0` under any phase-regular kernel whose phase
never hits `n π` (`n ≥ 1`). -/
theorem type2_phaseRegular_all_delays_stable_of_phase_ne {l : ℝ → Measure ℝ} {μ : Measure ℝ}
    {σ η κ z τ : ℝ} {r a : ℝ → ℝ} (hp : IsPhaseRegularKernel l μ σ r a)
    (hne : ∀ n : ℕ, 1 ≤ n → ∀ ν : ℝ, 0 < ν → a ν ≠ (n : ℝ) * Real.pi)
    (heq : IsType2Equilibrium η κ z) (hc : IsDelayFreeType2Center κ z)
    (hκ : 0 < κ) (hτ : 0 < τ) :
    IsSpectrallyAsympStable (fun s ↦ cartesianCharDet η κ z (laplaceStieltjes μ) s τ) := by
  obtain ⟨τ₀, hτ₀_pos, hsmall⟩ :=
    type2_center_small_delay_stable_of_kappa_pos hp.admissible heq hc hκ
  let t₀ : ℝ := min (τ₀ / 2) (τ / 2)
  have ht₀_pos : 0 < t₀ := lt_min (half_pos hτ₀_pos) (half_pos hτ)
  have ht₀_lt : t₀ < τ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hτ₀_pos)
  have ht₀_le : t₀ ≤ τ := le_trans (min_le_right _ _) (half_le_self hτ.le)
  have hstab₀ : IsSpectrallyAsympStable
      (fun s ↦ charDelta 2 (a2Coeff z) (b2Coeff κ z) (laplaceStieltjes μ) s t₀) := by
    have h0 := hsmall t₀ ⟨ht₀_pos, ht₀_lt⟩
    rw [isSpectrallyAsympStable_iff] at h0 ⊢
    exact fun s hs ↦ h0 s (by rw [cartesianCharDet_type2_eq heq, type2CharDelta_def]; exact hs)
  have himag : ∀ t ∈ Icc t₀ τ, ∀ ω : ℝ, 0 ≤ ω →
      charDelta 2 (a2Coeff z) (b2Coeff κ z) (laplaceStieltjes μ) (Complex.I * (ω : ℂ)) t ≠ 0 := by
    intro t ht ω _ hzero
    exact type2_phaseRegular_no_imag_roots_of_phase_ne hp hne heq hc hκ.ne'
      (lt_of_lt_of_le ht₀_pos ht.1) ω
      (by rw [cartesianCharDet_type2_eq heq, type2CharDelta_def]; exact hzero)
  have hres := isSpectrallyAsympStable_charDelta_of_Icc_no_imag hp.admissible (p := 2)
    (by norm_num) ht₀_pos.le ⟨le_rfl, ht₀_le⟩ hstab₀ himag τ ⟨ht₀_le, le_rfl⟩
  rw [isSpectrallyAsympStable_iff] at hres ⊢
  exact fun s hs ↦ hres s (by rwa [cartesianCharDet_type2_eq heq, type2CharDelta_def] at hs)

/-- All-delay spectral instability for `κ < 0` under any phase-regular kernel whose phase never
hits `n π` (`n ≥ 1`). -/
theorem type2_phaseRegular_all_delays_unstable_of_phase_ne {l : ℝ → Measure ℝ} {μ : Measure ℝ}
    {σ η κ z τ : ℝ} {r a : ℝ → ℝ} (hp : IsPhaseRegularKernel l μ σ r a)
    (hne : ∀ n : ℕ, 1 ≤ n → ∀ ν : ℝ, 0 < ν → a ν ≠ (n : ℝ) * Real.pi)
    (heq : IsType2Equilibrium η κ z) (hc : IsDelayFreeType2Center κ z)
    (hκ : κ < 0) (hτ : 0 < τ) :
    IsSpectrallyUnstable (fun s ↦ cartesianCharDet η κ z (laplaceStieltjes μ) s τ) := by
  obtain ⟨τ₀, hτ₀_pos, hsmall⟩ :=
    type2_center_small_delay_unstable_of_kappa_neg hp.admissible heq hc hκ
  let t₀ : ℝ := min (τ₀ / 2) (τ / 2)
  have ht₀_pos : 0 < t₀ := lt_min (half_pos hτ₀_pos) (half_pos hτ)
  have ht₀_lt : t₀ < τ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hτ₀_pos)
  have ht₀_le : t₀ ≤ τ := le_trans (min_le_right _ _) (half_le_self hτ.le)
  have hunstab₀ : IsSpectrallyUnstable
      (fun s ↦ charDelta 2 (a2Coeff z) (b2Coeff κ z) (laplaceStieltjes μ) s t₀) := by
    have h0 := hsmall t₀ ⟨ht₀_pos, ht₀_lt⟩
    rw [isSpectrallyUnstable_iff] at h0 ⊢
    obtain ⟨s, hs_zero, hs_re⟩ := h0
    exact ⟨s, by rwa [cartesianCharDet_type2_eq heq, type2CharDelta_def] at hs_zero, hs_re⟩
  have himag : ∀ t ∈ Icc t₀ τ, ∀ ω : ℝ, 0 ≤ ω →
      charDelta 2 (a2Coeff z) (b2Coeff κ z) (laplaceStieltjes μ) (Complex.I * (ω : ℂ)) t ≠ 0 := by
    intro t ht ω _ hzero
    exact type2_phaseRegular_no_imag_roots_of_phase_ne hp hne heq hc hκ.ne
      (lt_of_lt_of_le ht₀_pos ht.1) ω
      (by rw [cartesianCharDet_type2_eq heq, type2CharDelta_def]; exact hzero)
  have hres := isSpectrallyUnstable_charDelta_of_Icc_no_imag hp.admissible (p := 2)
    (by norm_num) ht₀_pos.le ⟨le_rfl, ht₀_le⟩ hunstab₀ himag τ ⟨ht₀_le, le_rfl⟩
  rw [isSpectrallyUnstable_iff] at hres ⊢
  obtain ⟨s, hs_zero, hs_re⟩ := hres
  exact ⟨s, by rw [cartesianCharDet_type2_eq heq, type2CharDelta_def]; exact hs_zero, hs_re⟩

/-! #### Weak Gamma kernel example -/

/-- The weak Gamma phase `a(ν) = arctan ν` never attains `n π` for any `n ≥ 1`. -/
theorem weakGammaPhase_ne_nat_mul_pi {n : ℕ} (hn : 1 ≤ n) (ν : ℝ) :
    weakGammaPhase ν ≠ (n : ℝ) * Real.pi := by
  rw [weakGammaPhase_apply]
  have hlt : Real.arctan ν < Real.pi / 2 := Real.arctan_lt_pi_div_two ν
  have hn' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hle : Real.pi ≤ (n : ℝ) * Real.pi := by nlinarith [Real.pi_pos]
  linarith [Real.pi_pos]

/-- Under the weak Gamma kernel, a type 2 delay-free center (`κ ≠ 0`) has no purely imaginary
characteristic roots for any `τ > 0`. -/
theorem type2_weakGamma_no_imag_roots {η κ z τ : ℝ} (heq : IsType2Equilibrium η κ z)
    (hc : IsDelayFreeType2Center κ z) (hκ : κ ≠ 0) (hτ : 0 < τ) (ω : ℝ) :
    cartesianCharDet η κ z (laplaceStieltjes weakGammaRefMeasure) (Complex.I * (ω : ℂ)) τ ≠ 0 :=
  type2_phaseRegular_no_imag_roots_of_phase_ne isPhaseRegularKernel_weakGamma
    (fun _ hn ν _ ↦ weakGammaPhase_ne_nat_mul_pi hn ν) heq hc hκ hτ ω

/-- Under the weak Gamma kernel, a type 2 delay-free center with `κ > 0` is spectrally
asymptotically stable for every `τ > 0`. -/
theorem type2_weakGamma_all_delays_stable_of_kappa_pos {η κ z τ : ℝ}
    (heq : IsType2Equilibrium η κ z) (hc : IsDelayFreeType2Center κ z)
    (hκ : 0 < κ) (hτ : 0 < τ) :
    IsSpectrallyAsympStable
      (fun s ↦ cartesianCharDet η κ z (laplaceStieltjes weakGammaRefMeasure) s τ) :=
  type2_phaseRegular_all_delays_stable_of_phase_ne isPhaseRegularKernel_weakGamma
    (fun _ hn ν _ ↦ weakGammaPhase_ne_nat_mul_pi hn ν) heq hc hκ hτ

/-- Under the weak Gamma kernel, a type 2 delay-free center with `κ < 0` is spectrally unstable
for every `τ > 0`. -/
theorem type2_weakGamma_all_delays_unstable_of_kappa_neg {η κ z τ : ℝ}
    (heq : IsType2Equilibrium η κ z) (hc : IsDelayFreeType2Center κ z)
    (hκ : κ < 0) (hτ : 0 < τ) :
    IsSpectrallyUnstable
      (fun s ↦ cartesianCharDet η κ z (laplaceStieltjes weakGammaRefMeasure) s τ) :=
  type2_phaseRegular_all_delays_unstable_of_phase_ne isPhaseRegularKernel_weakGamma
    (fun _ hn ν _ ↦ weakGammaPhase_ne_nat_mul_pi hn ν) heq hc hκ hτ

/-! #### Strong Gamma kernel example -/

/-- For every `ν > 0`, the strong Gamma phase satisfies `0 < a(ν) < π`. -/
theorem strongGammaPhase_mem_Ioo_zero_pi {ν : ℝ} (hν : 0 < ν) :
    strongGammaPhase ν ∈ Ioo 0 Real.pi :=
  ⟨isPhaseRegularKernel_strongGamma.a_pos hν, strongGammaPhase_lt_pi ν⟩

/-- The strong Gamma phase `a(ν) = 2 arctan (ν / 2)` never attains `n π` for any `n ≥ 1`. -/
theorem strongGammaPhase_ne_nat_mul_pi {n : ℕ} (hn : 1 ≤ n) (ν : ℝ) :
    strongGammaPhase ν ≠ (n : ℝ) * Real.pi := by
  have hlt : strongGammaPhase ν < Real.pi := strongGammaPhase_lt_pi ν
  have hn' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hle : Real.pi ≤ (n : ℝ) * Real.pi := by nlinarith [Real.pi_pos]
  linarith

/-- Under the strong Gamma kernel, a type 2 delay-free center (`κ ≠ 0`) has no purely imaginary
characteristic roots for any `τ > 0`. -/
theorem type2_strongGamma_no_imag_roots {η κ z τ : ℝ} (heq : IsType2Equilibrium η κ z)
    (hc : IsDelayFreeType2Center κ z) (hκ : κ ≠ 0) (hτ : 0 < τ) (ω : ℝ) :
    cartesianCharDet η κ z (laplaceStieltjes strongGammaRefMeasure) (Complex.I * (ω : ℂ)) τ ≠
      0 :=
  type2_phaseRegular_no_imag_roots_of_phase_ne isPhaseRegularKernel_strongGamma
    (fun _ hn ν _ ↦ strongGammaPhase_ne_nat_mul_pi hn ν) heq hc hκ hτ ω

/-- Under the strong Gamma kernel, a type 2 delay-free center with `κ > 0` is spectrally
asymptotically stable for every `τ > 0`. -/
theorem type2_strongGamma_all_delays_stable_of_kappa_pos {η κ z τ : ℝ}
    (heq : IsType2Equilibrium η κ z) (hc : IsDelayFreeType2Center κ z)
    (hκ : 0 < κ) (hτ : 0 < τ) :
    IsSpectrallyAsympStable
      (fun s ↦ cartesianCharDet η κ z (laplaceStieltjes strongGammaRefMeasure) s τ) :=
  type2_phaseRegular_all_delays_stable_of_phase_ne isPhaseRegularKernel_strongGamma
    (fun _ hn ν _ ↦ strongGammaPhase_ne_nat_mul_pi hn ν) heq hc hκ hτ

/-- Under the strong Gamma kernel, a type 2 delay-free center with `κ < 0` is spectrally unstable
for every `τ > 0`. -/
theorem type2_strongGamma_all_delays_unstable_of_kappa_neg {η κ z τ : ℝ}
    (heq : IsType2Equilibrium η κ z) (hc : IsDelayFreeType2Center κ z)
    (hκ : κ < 0) (hτ : 0 < τ) :
    IsSpectrallyUnstable
      (fun s ↦ cartesianCharDet η κ z (laplaceStieltjes strongGammaRefMeasure) s τ) :=
  type2_phaseRegular_all_delays_unstable_of_phase_ne isPhaseRegularKernel_strongGamma
    (fun _ hn ν _ ↦ strongGammaPhase_ne_nat_mul_pi hn ν) heq hc hκ hτ

/-! #### Dirac kernel Hopf candidate curves -/

/-- Parametric `κ`-coordinate of the `n`-th Dirac type 2 Hopf candidate curve `Γ_{H,n}^{(2)}`. -/
noncomputable def diracType2HopfKappa (n : ℕ) (τ u : ℝ) : ℝ :=
  (-1 : ℝ) ^ n * (4 * ((1 - u) / (1 + u)) ^ 2 - Real.pi ^ 2 * (n : ℝ) ^ 2 / τ ^ 2) /
    ((1 - u ^ 2) * (2 - u))

lemma diracType2HopfKappa_def (n : ℕ) (τ : ℝ) :
    diracType2HopfKappa n τ = fun u ↦
      (-1 : ℝ) ^ n * (4 * ((1 - u) / (1 + u)) ^ 2 - Real.pi ^ 2 * (n : ℝ) ^ 2 / τ ^ 2) /
        ((1 - u ^ 2) * (2 - u)) := by
  rfl

@[simp]
lemma diracType2HopfKappa_apply (n : ℕ) (τ u : ℝ) :
    diracType2HopfKappa n τ u =
      (-1 : ℝ) ^ n * (4 * ((1 - u) / (1 + u)) ^ 2 - Real.pi ^ 2 * (n : ℝ) ^ 2 / τ ^ 2) /
        ((1 - u ^ 2) * (2 - u)) := by
  rfl

/-- Parametric `η`-coordinate of the `n`-th Dirac type 2 Hopf candidate curve `Γ_{H,n}^{(2)}`. -/
noncomputable def diracType2HopfEta (n : ℕ) (τ u : ℝ) : ℝ :=
  ((1 - u) / (1 + u)) ^ 2 -
    (-1 : ℝ) ^ n * ((3 - u) / (2 * (1 + u) * (2 - u))) *
      (4 * ((1 - u) / (1 + u)) ^ 2 - Real.pi ^ 2 * (n : ℝ) ^ 2 / τ ^ 2)

lemma diracType2HopfEta_def (n : ℕ) (τ : ℝ) :
    diracType2HopfEta n τ = fun u ↦
      ((1 - u) / (1 + u)) ^ 2 -
        (-1 : ℝ) ^ n * ((3 - u) / (2 * (1 + u) * (2 - u))) *
          (4 * ((1 - u) / (1 + u)) ^ 2 - Real.pi ^ 2 * (n : ℝ) ^ 2 / τ ^ 2) := by
  rfl

@[simp]
lemma diracType2HopfEta_apply (n : ℕ) (τ u : ℝ) :
    diracType2HopfEta n τ u =
      ((1 - u) / (1 + u)) ^ 2 -
        (-1 : ℝ) ^ n * ((3 - u) / (2 * (1 + u) * (2 - u))) *
          (4 * ((1 - u) / (1 + u)) ^ 2 - Real.pi ^ 2 * (n : ℝ) ^ 2 / τ ^ 2) := by
  rfl

/-- The Dirac `κ`-curve equals `type2HopfKappa (fun _ ↦ 1) n (n π) τ u`. -/
theorem diracType2HopfKappa_eq (n : ℕ) (τ u : ℝ) :
    diracType2HopfKappa n τ u = type2HopfKappa (fun _ ↦ 1) n ((n : ℝ) * Real.pi) τ u := by
  rw [diracType2HopfKappa_apply, type2HopfKappa_apply]
  ring

/-- The Dirac `η`-curve equals `type2HopfEta (fun _ ↦ 1) n (n π) τ u`. -/
theorem diracType2HopfEta_eq (n : ℕ) (τ u : ℝ) :
    diracType2HopfEta n τ u = type2HopfEta (fun _ ↦ 1) n ((n : ℝ) * Real.pi) τ u := by
  rw [diracType2HopfEta_apply, type2HopfEta_apply]
  ring

/-- Parametric characterization of the `n`-th Dirac type 2 Hopf candidate curve (`n ≥ 1`, `τ > 0`,
`u ∈ (-1, 1)`). -/
theorem diracType2Hopf_iff {η κ u τ : ℝ} {n : ℕ} (hτ : 0 < τ) (hn : 1 ≤ n)
    (hu : u ∈ Ioo (-1 : ℝ) 1) :
    IsType2Equilibrium η κ u ∧
        type2CharDelta κ u (laplaceStieltjes diracRefMeasure)
          (Complex.I * (((n : ℝ) * Real.pi / τ : ℝ) : ℂ)) τ = 0 ↔
      κ = diracType2HopfKappa n τ u ∧ η = diracType2HopfEta n τ u := by
  have hν : 0 < (n : ℝ) * Real.pi := mul_pos (Nat.cast_pos.mpr hn) Real.pi_pos
  rw [diracType2HopfKappa_eq, diracType2HopfEta_eq]
  exact type2Hopf_iff isPhaseRegularKernel_dirac hτ hν rfl hu

/-! ### Dirac Hopf bifurcations at `z_c⋆` with respect to `τ` -/

/-- Critical delay `τ_n^{(2)} = n π / √(a₂(z) - (-1)^n b₂(κ, z))` for the Dirac type 2
characteristic equation. -/
noncomputable def type2DiracCritDelay (κ z : ℝ) (n : ℕ) : ℝ :=
  diracCritDelay2 (a2Coeff z) (b2Coeff κ z) n

lemma type2DiracCritDelay_def (κ z : ℝ) :
    type2DiracCritDelay κ z = diracCritDelay2 (a2Coeff z) (b2Coeff κ z) := by
  rfl

@[simp]
lemma type2DiracCritDelay_apply (κ z : ℝ) (n : ℕ) :
    type2DiracCritDelay κ z n = diracCritDelay2 (a2Coeff z) (b2Coeff κ z) n := by
  rfl

/-- Exact characterization of purely imaginary characteristic roots at a type 2 delay-free center
for the Dirac kernel (`τ > 0`, `κ ≠ 0`). -/
theorem type2_dirac_imag_eq_zero_iff {η κ z τ : ℝ} (hτ : 0 < τ) (hκ : κ ≠ 0)
    (heq : IsType2Equilibrium η κ z) (hc : IsDelayFreeType2Center κ z) :
    (∃ ω : ℝ,
      cartesianCharDet η κ z (laplaceStieltjes diracRefMeasure) (Complex.I * (ω : ℂ)) τ = 0) ↔
      ∃ n : ℕ, 1 ≤ n ∧ 0 < a2Coeff z - (-1 : ℝ) ^ n * b2Coeff κ z ∧
        τ = type2DiracCritDelay κ z n := by
  obtain ⟨hzI, hab⟩ := (isDelayFreeType2Center_iff κ z).mp hc
  have hb : b2Coeff κ z ≠ 0 := mt (b2Coeff_eq_zero_iff hzI).mp hκ
  constructor
  · rintro ⟨ω, hzero⟩
    rw [cartesianCharDet_type2_eq heq, type2CharDelta_def,
      charDelta_laplaceStieltjes_diracRef] at hzero
    rcases lt_trichotomy ω 0 with hlt | rfl | hgt
    · have hconj := charDelta_dirac_conj 2 (a2Coeff z) (b2Coeff κ z) (Complex.I * (ω : ℂ)) τ
      have hstar : starRingEnd ℂ (Complex.I * (ω : ℂ)) = Complex.I * ((-ω : ℝ) : ℂ) := by
        simp [mul_comm]
      rw [hstar, hzero, map_zero] at hconj
      obtain ⟨n, hn, hpos, _, hτ_eq⟩ :=
        (charDelta_two_dirac_imag_eq_zero_iff hb (neg_pos.mpr hlt) hτ).mp hconj
      exact ⟨n, hn, hpos, by rw [type2DiracCritDelay_apply]; exact hτ_eq⟩
    · rw [Complex.ofReal_zero, mul_zero, ← charDelta_laplaceStieltjes_diracRef,
        charDelta_zero_eq_zero_iff (isAdmissibleDelayKernel_dirac zero_lt_one) (by norm_num)]
        at hzero
      exact absurd hzero hab.ne'
    · obtain ⟨n, hn, hpos, _, hτ_eq⟩ :=
        (charDelta_two_dirac_imag_eq_zero_iff hb hgt hτ).mp hzero
      exact ⟨n, hn, hpos, by rw [type2DiracCritDelay_apply]; exact hτ_eq⟩
  · rintro ⟨n, hn, hpos, hτ_eq⟩
    set ω : ℝ := diracCritFreq2 (a2Coeff z) (b2Coeff κ z) n
    have hω_pos : 0 < ω := by
      rw [show ω = _ from diracCritFreq2_apply _ _ _]
      exact Real.sqrt_pos.mpr hpos
    refine ⟨ω, ?_⟩
    rw [cartesianCharDet_type2_eq heq, type2CharDelta_def, charDelta_laplaceStieltjes_diracRef]
    exact (charDelta_two_dirac_imag_eq_zero_iff hb hω_pos hτ).mpr
      ⟨n, hn, hpos, rfl, by rwa [type2DiracCritDelay_apply] at hτ_eq⟩

private lemma deriv_charDelta_two_dirac_crit_neg_ne_zero {a b : ℝ} {n : ℕ}
    (hpos : 0 < a - (-1 : ℝ) ^ n * b) :
    deriv (fun s : ℂ ↦ charDelta 2 a b (fun ξ ↦ Complex.exp (-ξ)) s (diracCritDelay2 a b n))
        (-(Complex.I * (diracCritFreq2 a b n : ℂ))) ≠ 0 := by
  set ω : ℝ := diracCritFreq2 a b n
  set τ : ℝ := diracCritDelay2 a b n
  have hω_pos : 0 < ω := by
    rw [show ω = _ from diracCritFreq2_apply _ _ _]
    exact Real.sqrt_pos.mpr hpos
  have hprod : ω * τ = (n : ℝ) * Real.pi := by
    dsimp only [ω, τ]
    rw [diracCritFreq2_apply, diracCritDelay2_apply,
      mul_div_cancel₀ _ (Real.sqrt_pos.mpr hpos).ne']
  have hexp : Complex.exp (-(τ : ℂ) * -(Complex.I * (ω : ℂ))) = (((-1 : ℝ) ^ n : ℝ) : ℂ) := by
    have harg : -(τ : ℂ) * -(Complex.I * (ω : ℂ)) = ((ω * τ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      hprod, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]
    simp
  rw [(hasDerivAt_charDelta_dirac 2 a b τ (-(Complex.I * (ω : ℂ)))).deriv, hexp]
  intro h0
  have him := congrArg Complex.im h0
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Complex.add_im, Complex.mul_im,
    Complex.neg_im, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.zero_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, one_mul,
    mul_zero, add_zero, zero_add] at him
  linarith

/-- Simplicity of the conjugate pair `± i √(a₂ - (-1)^n b₂)` and alternating transversality
`sign (Re s'(τ_n^{(2)})) = (-1)^{n + 1} sign κ` at each Dirac critical delay `τ_n^{(2)}`. -/
theorem type2_dirac_hopf_transversality {η κ z : ℝ} {n : ℕ} (hκ : κ ≠ 0)
    (heq : IsType2Equilibrium η κ z) (hn : 1 ≤ n)
    (hpos : 0 < a2Coeff z - (-1 : ℝ) ^ n * b2Coeff κ z) :
    let ω := Real.sqrt (a2Coeff z - (-1 : ℝ) ^ n * b2Coeff κ z)
    let τ_n := type2DiracCritDelay κ z n
    0 < ω ∧ 0 < τ_n ∧
    cartesianCharDet η κ z (laplaceStieltjes diracRefMeasure) (Complex.I * (ω : ℂ)) τ_n = 0 ∧
    deriv (fun s : ℂ ↦ cartesianCharDet η κ z (laplaceStieltjes diracRefMeasure) s τ_n)
      (Complex.I * (ω : ℂ)) ≠ 0 ∧
    cartesianCharDet η κ z (laplaceStieltjes diracRefMeasure)
      (-(Complex.I * (ω : ℂ))) τ_n = 0 ∧
    deriv (fun s : ℂ ↦ cartesianCharDet η κ z (laplaceStieltjes diracRefMeasure) s τ_n)
      (-(Complex.I * (ω : ℂ))) ≠ 0 ∧
    ∃ s : ℝ → ℂ, ∃ v : ℂ,
      s τ_n = Complex.I * (ω : ℂ) ∧
      (∀ᶠ t in 𝓝 τ_n,
        cartesianCharDet η κ z (laplaceStieltjes diracRefMeasure) (s t) t = 0) ∧
      HasDerivAt s v τ_n ∧
      Real.sign v.re = (-1 : ℝ) ^ (n + 1) * Real.sign κ := by
  intro ω τ_n
  have hzI : z ∈ Ioo (-1 : ℝ) 1 := ((isType2Equilibrium_iff η κ z).mp heq).1
  have hb : b2Coeff κ z ≠ 0 := mt (b2Coeff_eq_zero_iff hzI).mp hκ
  have hω_eq : ω = diracCritFreq2 (a2Coeff z) (b2Coeff κ z) n :=
    (diracCritFreq2_apply (a2Coeff z) (b2Coeff κ z) n).symm
  have hτ_eq : τ_n = diracCritDelay2 (a2Coeff z) (b2Coeff κ z) n :=
    type2DiracCritDelay_apply κ z n
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr hpos
  have hτ_pos : 0 < τ_n := by rw [hτ_eq]; exact diracCritDelay2_pos hn hpos
  have hfun : ∀ t : ℝ,
      (fun s : ℂ ↦ cartesianCharDet η κ z (laplaceStieltjes diracRefMeasure) s t) =
        fun s : ℂ ↦ charDelta 2 (a2Coeff z) (b2Coeff κ z) (fun ξ ↦ Complex.exp (-ξ)) s t := by
    intro t
    ext s
    rw [cartesianCharDet_type2_eq heq, type2CharDelta_def, charDelta_laplaceStieltjes_diracRef]
  have hzero_pos :
      charDelta 2 (a2Coeff z) (b2Coeff κ z) (fun ξ ↦ Complex.exp (-ξ)) (Complex.I * (ω : ℂ)) τ_n =
        0 :=
    (charDelta_two_dirac_imag_eq_zero_iff hb hω_pos hτ_pos).mpr ⟨n, hn, hpos, hω_eq, hτ_eq⟩
  have hzero_neg :
      charDelta 2 (a2Coeff z) (b2Coeff κ z) (fun ξ ↦ Complex.exp (-ξ))
        (-(Complex.I * (ω : ℂ))) τ_n = 0 := by
    have hconj := charDelta_dirac_conj 2 (a2Coeff z) (b2Coeff κ z) (Complex.I * (ω : ℂ)) τ_n
    have hstar : starRingEnd ℂ (Complex.I * (ω : ℂ)) = -(Complex.I * (ω : ℂ)) := by simp
    rw [hstar, hzero_pos, map_zero] at hconj
    exact hconj
  obtain ⟨s, v, hs0, hs_ev, hs_deriv, _, hsign⟩ :=
    exists_branch_charDelta_two_dirac_transverse hb hn hpos
  refine ⟨hω_pos, hτ_pos, ?_, ?_, ?_, ?_, s, v, ?_, ?_, ?_, ?_⟩
  · simpa only [cartesianCharDet_type2_eq heq, type2CharDelta_def,
      charDelta_laplaceStieltjes_diracRef] using hzero_pos
  · rw [hfun τ_n, hω_eq, hτ_eq]
    exact deriv_charDelta_two_dirac_crit_ne_zero hpos
  · simpa only [cartesianCharDet_type2_eq heq, type2CharDelta_def,
      charDelta_laplaceStieltjes_diracRef] using hzero_neg
  · rw [hfun τ_n, hω_eq, hτ_eq]
    exact deriv_charDelta_two_dirac_crit_neg_ne_zero hpos
  · rwa [hω_eq, hτ_eq]
  · rw [hτ_eq]
    exact hs_ev.mono fun t ht ↦ by
      rw [cartesianCharDet_type2_eq heq, type2CharDelta_def, charDelta_laplaceStieltjes_diracRef]
      exact ht
  · rwa [hτ_eq]
  · rw [hsign, b2Coeff_sign_eq_kappa_sign hzI]

/-- Specialization of the Dirac Hopf bifurcation theorem (purely imaginary root characterization
and alternating transversality) to the named type 2 delay-free center `type2CenterEquil η κ`. -/
theorem type2CenterEquil_dirac_hopf {η κ : ℝ}
    (hreg : 0 < η ∨ (0 < κ ∧ type2SaddleNodeEtaFn κ < η ∧ η < 0)) (hκ : κ ≠ 0) :
    let z := type2CenterEquil η κ
    (∀ τ : ℝ, 0 < τ →
      ((∃ ω : ℝ,
          cartesianCharDet η κ z (laplaceStieltjes diracRefMeasure) (Complex.I * (ω : ℂ)) τ = 0) ↔
        ∃ n : ℕ, 1 ≤ n ∧ 0 < a2Coeff z - (-1 : ℝ) ^ n * b2Coeff κ z ∧
          τ = type2DiracCritDelay κ z n)) ∧
    ∀ n : ℕ, 1 ≤ n → 0 < a2Coeff z - (-1 : ℝ) ^ n * b2Coeff κ z →
      let ω := Real.sqrt (a2Coeff z - (-1 : ℝ) ^ n * b2Coeff κ z)
      let τ_n := type2DiracCritDelay κ z n
      0 < ω ∧ 0 < τ_n ∧
      cartesianCharDet η κ z (laplaceStieltjes diracRefMeasure) (Complex.I * (ω : ℂ)) τ_n = 0 ∧
      deriv (fun s : ℂ ↦ cartesianCharDet η κ z (laplaceStieltjes diracRefMeasure) s τ_n)
        (Complex.I * (ω : ℂ)) ≠ 0 ∧
      cartesianCharDet η κ z (laplaceStieltjes diracRefMeasure)
        (-(Complex.I * (ω : ℂ))) τ_n = 0 ∧
      deriv (fun s : ℂ ↦ cartesianCharDet η κ z (laplaceStieltjes diracRefMeasure) s τ_n)
        (-(Complex.I * (ω : ℂ))) ≠ 0 ∧
      ∃ s : ℝ → ℂ, ∃ v : ℂ,
        s τ_n = Complex.I * (ω : ℂ) ∧
        (∀ᶠ t in 𝓝 τ_n,
          cartesianCharDet η κ z (laplaceStieltjes diracRefMeasure) (s t) t = 0) ∧
        HasDerivAt s v τ_n ∧
        Real.sign v.re = (-1 : ℝ) ^ (n + 1) * Real.sign κ := by
  obtain ⟨heq, hc⟩ := type2CenterEquil_spec hreg
  exact ⟨fun τ hτ ↦ type2_dirac_imag_eq_zero_iff hτ hκ heq hc,
    fun n hn hpos ↦ type2_dirac_hopf_transversality hκ heq hn hpos⟩

end Papers.arxiv_2607_17645
