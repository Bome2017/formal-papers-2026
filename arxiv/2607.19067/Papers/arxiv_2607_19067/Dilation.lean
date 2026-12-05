module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kejun Liu, "Metric completion of the
   Bender--Brody--Müller Hamiltonian: dilation spectrum and missing eigenstates",
   arXiv:2607.19067 (v1), https://arxiv.org/abs/2607.19067. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnboundedOperator.Deficiency
public import PaperLib.Analysis.UnboundedOperator.RealMultiplication
public import PaperLib.Analysis.UnboundedOperator.WeylSpectrum
public import Papers.arxiv_2607_19067.MellinDilation

import TauCeti.Analysis.Distribution.DuBoisReymond

/-!
# Essential Self-Adjointness of Dilation and Free BBM Spectral Reduction

This module establishes the Mellin intertwining relation `(𝓜 (D ψ))(τ) = 2 τ (𝓜 ψ)(τ)` on
`C_c^∞(0, ∞)`, proves essential self-adjointness of `dilationCore` via deficiency indices `(0, 0)`
and diagonalizes its closure `D̄ = 𝓜⁻¹ (2τ) 𝓜`, and establishes the spectral reduction of the free
transported Bender--Brody--Müller realization `H̃_BBM = Δ̄⁻¹ D̄ Δ̄` on `H̃_{η₀}` together with
the minimal symmetric operator `T = D̄|_{Δ 𝓓₀}` (`arXiv:2607.19067v1`).

## Main declarations

* `Papers.«arxiv-2607.19067».coeFn_mellinUnitary_testDilation`,
  `Papers.«arxiv-2607.19067».dilationCore_le_unitaryConj_twoTauMulOp`: Mellin `2τ`-intertwining.
* `Papers.«arxiv-2607.19067».isEssentiallySelfAdjoint_dilationCore`,
  `Papers.«arxiv-2607.19067».dilationClosure`,
  `Papers.«arxiv-2607.19067».isSelfAdjoint_dilationClosure`,
  `Papers.«arxiv-2607.19067».dilationClosure_eq_unitaryConj_twoTauMulOp`,
  `Papers.«arxiv-2607.19067».realSpectralPVM_dilationClosure`: essential self-adjointness and
  Mellin diagonalization of `D̄`.
* `Papers.«arxiv-2607.19067».freeBbmRealization`,
  `Papers.«arxiv-2607.19067».completedShiftDiff_freeBbmRealization_coe`,
  `Papers.«arxiv-2607.19067».isSelfAdjoint_freeBbmRealization`,
  `Papers.«arxiv-2607.19067».spectrum_freeBbmRealization`,
  `Papers.«arxiv-2607.19067».pointSpectrum_freeBbmRealization`,
  `Papers.«arxiv-2607.19067».isPurelyAbsolutelyContinuousOn_freeBbmRealization`,
  `Papers.«arxiv-2607.19067».absolutelyContinuousSubspace_freeBbmRealization`,
  `Papers.«arxiv-2607.19067».exists_isCyclicVector_freeBbmRealization`,
  `Papers.«arxiv-2607.19067».transportedMinimalOp`, `Papers.«arxiv-2607.19067».formalBbmCoreOp`:
  free realization `H̃_BBM`, simple AC real spectrum, and minimal operator `T = D̄|_{Δ 𝓓₀}`.

## Source correspondence

* Free transported realization and Proposition S7 (`main.tex` `eq:completed-h`, `eq:compat`;
  `supp.tex` `eq:S-completed-H`, `prop:S-compat`): `dilationClosure`, `freeBbmRealization`,
  `coe_mem_freeBbmRealization_domain`, `completedShiftDiff_freeBbmRealization_coe`.
* Mellin diagonalization and Theorem S8 (`main.tex` `eq:mellin`, `eq:main`; `supp.tex` L283--286,
  `thm:S-main`): `coeFn_mellinUnitary_testDilation`, `isEssentiallySelfAdjoint_dilationCore`,
  `dilationClosure_eq_unitaryConj_twoTauMulOp`, `isSelfAdjoint_freeBbmRealization`,
  `unitaryConj_completedShiftDiff_freeBbmRealization`, `spectrum_freeBbmRealization`,
  `pointSpectrum_freeBbmRealization`, `isPurelyAbsolutelyContinuousOn_freeBbmRealization`,
  `absolutelyContinuousSubspace_freeBbmRealization`, `exists_isCyclicVector_freeBbmRealization`.
* Transported minimal symmetric operator (`main.tex` L90, L236; `supp.tex` `eq:S-T`, L294--298):
  `transportedMinimalOp`, `formalBbmCoreOp`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_19067

open MeasureTheory Set Filter TopologicalSpace ContinuousLinearMap
open scoped InnerProductSpace Distributions ENNReal Topology FourierTransform ContDiff LinearPMap

/-! ### 1. Mellin intertwining and essential self-adjointness of `dilationCore` -/

private def logCoordTestFun (ψ : TestDomain) (t : ℝ) : ℂ :=
  Real.exp (t / 2) • (ψ : ℝ → ℂ) (Real.exp t)

private theorem hasCompactSupport_logCoordTestFun (ψ : TestDomain) :
    HasCompactSupport (logCoordTestFun ψ) := by
  obtain ⟨a, b, hab, ha0⟩ : ∃ a b : ℝ, tsupport (ψ : ℝ → ℂ) ⊆ Set.Icc a b ∧ 0 < a := by
    rcases Set.eq_empty_or_nonempty (tsupport (ψ : ℝ → ℂ)) with hemp | hne
    · exact ⟨1, 2, by simp [hemp], zero_lt_one⟩
    · obtain ⟨a, ha_mem, ha_min⟩ :=
        ψ.hasCompactSupport.isCompact.exists_isMinOn hne continuous_id.continuousOn
      obtain ⟨b, _, hb_max⟩ :=
        ψ.hasCompactSupport.isCompact.exists_isMaxOn hne continuous_id.continuousOn
      exact ⟨a, b, fun x hx ↦ ⟨ha_min hx, hb_max hx⟩,
        mem_posHalfLineOpens_iff.mp (ψ.tsupport_subset ha_mem)⟩
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := Real.log a) (b := Real.log b))
    (isClosed_tsupport _) (closure_minimal (fun t ht ↦ ?_) isClosed_Icc)
  have hmem : Real.exp t ∈ Set.Icc a b :=
    hab (subset_tsupport _ fun h0 ↦ ht (by simp [logCoordTestFun, h0]))
  exact ⟨by simpa [Real.log_exp] using Real.log_le_log ha0 hmem.1,
    by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos t) hmem.2⟩

private theorem integrable_logCoordTestFun (ψ : TestDomain) :
    Integrable (logCoordTestFun ψ) (volume : Measure ℝ) :=
  ((Real.continuous_exp.comp (continuous_id.div_const 2)).smul
    (ψ.continuous.comp Real.continuous_exp)).integrable_of_hasCompactSupport
    (hasCompactSupport_logCoordTestFun ψ)

private theorem fourier_logCoordTestFun_eq_mellin (ψ : TestDomain) (τ : ℝ) :
    𝓕 (logCoordTestFun ψ) (τ / (2 * Real.pi)) =
      mellin (ψ : ℝ → ℂ) ((1 / 2 : ℂ) - Complex.I * (τ : ℂ)) := by
  rw [Real.fourier_real_eq_integral_exp_smul, mellin, ← integral_comp_exp]
  congr 1; ext t; simp only [logCoordTestFun, smul_eq_mul, Complex.real_smul]
  have hcpow : ((Real.exp t : ℝ) : ℂ) ^ (((1 / 2 : ℂ) - Complex.I * (τ : ℂ)) - 1) =
      Complex.exp ((t : ℂ) * (((1 / 2 : ℂ) - Complex.I * (τ : ℂ)) - 1)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos t).ne'),
      ← Complex.ofReal_log (Real.exp_pos t).le, Real.log_exp]
  rw [hcpow, Complex.ofReal_exp, Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add, ← mul_assoc]
  congr 1; rw [← Complex.exp_add]; congr 1; push_cast; field_simp [Real.pi_ne_zero]; ring

private theorem tsupport_deriv_subset_tsupport' (f : ℝ → ℂ) : tsupport (deriv f) ⊆ tsupport f := by
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport f)
  by_contra hnot
  exact hx ((notMem_tsupport_iff_eventuallyEq.mp hnot).deriv_eq.trans (deriv_const x (0 : ℂ)))

private theorem hasDerivAt_logCoordTestFun (ψ : TestDomain) (t : ℝ) :
    HasDerivAt (logCoordTestFun ψ)
      (((1 / 2 : ℝ) : ℂ) * (Real.exp (t / 2) : ℂ) * ψ (Real.exp t) +
        (Real.exp (t / 2) : ℂ) * ((Real.exp t : ℂ) * deriv (ψ : ℝ → ℂ) (Real.exp t))) t := by
  have hr := (Real.hasDerivAt_exp (t / 2)).comp t ((hasDerivAt_id t).div_const 2)
  have hexp_half : HasDerivAt (fun s : ℝ ↦ (Real.exp (s / 2) : ℂ))
      (((1 / 2 : ℝ) : ℂ) * (Real.exp (t / 2) : ℂ)) t :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hr).congr_deriv
      (by simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul]; ring)
  have hψ_diff : Differentiable ℝ (ψ : ℝ → ℂ) := (contDiff_infty_iff_deriv.mp ψ.contDiff).1
  have hψ_exp : HasDerivAt (fun s : ℝ ↦ (ψ : ℝ → ℂ) (Real.exp s))
      ((Real.exp t : ℂ) * deriv (ψ : ℝ → ℂ) (Real.exp t)) t :=
    ((hψ_diff (Real.exp t)).hasDerivAt.scomp t (Real.hasDerivAt_exp t)).congr_deriv
      (by simp [Complex.real_smul])
  have hfun : logCoordTestFun ψ =
      fun s : ℝ ↦ (Real.exp (s / 2) : ℂ) * (ψ : ℝ → ℂ) (Real.exp s) := by
    ext s; simp [logCoordTestFun, Complex.real_smul]
  exact hfun ▸ hexp_half.mul hψ_exp

private theorem logCoordTestFun_testDilation_eq (ψ : TestDomain) (t : ℝ) :
    logCoordTestFun (testDilation ψ) t = (-2 * Complex.I) * deriv (logCoordTestFun ψ) t := by
  rw [(hasDerivAt_logCoordTestFun ψ t).deriv]
  simp only [logCoordTestFun, testDilation_apply, dilationDiffFun_apply, Complex.real_smul,
    Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_one]; ring

/-- Mellin intertwining on `C_c^∞(0, ∞)`: `(𝓜 (D ψ))(τ) = 2 τ (𝓜 ψ)(τ)` almost everywhere on
`ℝ`. -/
theorem coeFn_mellinUnitary_testDilation (ψ : TestDomain) :
    (mellinUnitary (testDomainToL2 (testDilation ψ)) : ℝ → ℂ) =ᵐ[volume]
      fun τ : ℝ ↦ ((2 * τ : ℝ) : ℂ) * (mellinUnitary (testDomainToL2 ψ) : ℝ → ℂ) τ := by
  filter_upwards [coeFn_mellinUnitary_testDomain (testDilation ψ),
    coeFn_mellinUnitary_testDomain ψ] with τ h1 h2
  rw [h1, h2, ← fourier_logCoordTestFun_eq_mellin, ← fourier_logCoordTestFun_eq_mellin]
  suffices hF : 𝓕 (logCoordTestFun (testDilation ψ)) (τ / (2 * Real.pi)) =
      ((2 * τ : ℝ) : ℂ) * 𝓕 (logCoordTestFun ψ) (τ / (2 * Real.pi)) by rw [hF]; ring
  set g : ℝ → ℂ := logCoordTestFun ψ
  set G : ℝ → ℂ := logCoordTestFun (testDilation ψ)
  set w : ℝ := τ / (2 * Real.pi)
  obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp
    (hasCompactSupport_logCoordTestFun ψ).isCompact.isBounded
  set R : ℝ := max M 1 + 1
  have hR_pos : 0 < R := by positivity
  have htsupp_Ioo : tsupport g ⊆ Set.Ioo (-R) R := fun t ht ↦ by
    have hle : |t| ≤ M := by simpa [Real.closedBall_eq_Icc, abs_le] using hM ht
    have hlt : M < R := lt_of_le_of_lt (le_max_left M 1) (lt_add_one _)
    exact ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  let H : ℝ → ℂ :=
    fun t ↦ Complex.exp (↑(-2 * Real.pi * t * w) * Complex.I) * (-2 * Complex.I * g t)
  have hH_deriv : ∀ t : ℝ, HasDerivAt H
      (Complex.exp (↑(-2 * Real.pi * t * w) * Complex.I) * G t -
        ((2 * τ : ℝ) : ℂ) * (Complex.exp (↑(-2 * Real.pi * t * w) * Complex.I) * g t)) t := by
    intro t
    have hr : HasDerivAt (fun s : ℝ ↦ -2 * Real.pi * s * w) (-τ) t :=
      (((hasDerivAt_id t).const_mul (-2 * Real.pi)).mul_const w).congr_deriv
        (by dsimp only [w]; field_simp [Real.pi_ne_zero])
    have hlin : HasDerivAt (fun s : ℝ ↦ (↑(-2 * Real.pi * s * w) : ℂ) * Complex.I)
        (((-τ : ℝ) : ℂ) * Complex.I) t := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hr).mul_const Complex.I
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (↑(-2 * Real.pi * s * w) * Complex.I))
        ((((-τ : ℝ) : ℂ) * Complex.I) *
          Complex.exp (↑(-2 * Real.pi * t * w) * Complex.I)) t :=
      ((Complex.hasDerivAt_exp _).scomp t hlin).congr_deriv (by simp [smul_eq_mul, mul_comm])
    have hg_d : HasDerivAt (fun s : ℝ ↦ -2 * Complex.I * g s) (-2 * Complex.I * deriv g t) t := by
      have hd := hasDerivAt_logCoordTestFun ψ t
      rw [← hd.deriv] at hd; exact hd.const_mul (-2 * Complex.I)
    refine (hexp.mul hg_d).congr_deriv ?_
    rw [show G t = -2 * Complex.I * deriv g t from logCoordTestFun_testDilation_eq ψ t,
      show ((((-τ : ℝ) : ℂ) * Complex.I) * Complex.exp (↑(-2 * Real.pi * t * w) * Complex.I)) *
          (-2 * Complex.I * g t) =
        (2 * (τ : ℂ) * (Complex.I * Complex.I)) *
          (Complex.exp (↑(-2 * Real.pi * t * w) * Complex.I) * g t) by push_cast; ring,
      Complex.I_mul_I]
    push_cast; ring
  have hint_exp : ∀ φ : TestDomain, Integrable
      (fun t : ℝ ↦ Complex.exp (↑(-2 * Real.pi * t * w) * Complex.I) *
        logCoordTestFun φ t) volume := fun φ ↦
    (integrable_logCoordTestFun φ).norm.mono'
      (((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const)).mul
        ((Real.continuous_exp.comp (continuous_id.div_const 2)).smul
          (φ.continuous.comp Real.continuous_exp))).aestronglyMeasurable)
      (Eventually.of_forall fun _ ↦ by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
  have hF1 : Integrable (fun t : ℝ ↦ Complex.exp (↑(-2 * Real.pi * t * w) * Complex.I) * G t)
      volume := hint_exp (testDilation ψ)
  have hF2 : Integrable (fun t : ℝ ↦ Complex.exp (↑(-2 * Real.pi * t * w) * Complex.I) * g t)
      volume := hint_exp ψ
  have htot : ∫ t : ℝ, (Complex.exp (↑(-2 * Real.pi * t * w) * Complex.I) * G t -
      ((2 * τ : ℝ) : ℂ) * (Complex.exp (↑(-2 * Real.pi * t * w) * Complex.I) * g t)) = 0 := by
    have hsupp_zero : ∀ t : ℝ, t ∉ Set.Ioc (-R) R →
        Complex.exp (↑(-2 * Real.pi * t * w) * Complex.I) * G t -
          ((2 * τ : ℝ) : ℂ) * (Complex.exp (↑(-2 * Real.pi * t * w) * Complex.I) * g t) = 0 := by
      intro t ht
      have hnot_Ioo : t ∉ Set.Ioo (-R) R := fun hmem ↦ ht ⟨hmem.1, hmem.2.le⟩
      have hgt : g t = 0 := image_eq_zero_of_notMem_tsupport (fun hg ↦ hnot_Ioo (htsupp_Ioo hg))
      have hdgt : deriv g t = 0 := image_eq_zero_of_notMem_tsupport
        (fun hd ↦ hnot_Ioo (htsupp_Ioo (tsupport_deriv_subset_tsupport' g hd)))
      have hGt : G t = 0 := (logCoordTestFun_testDilation_eq ψ t).trans (by rw [hdgt, mul_zero])
      simp [hgt, hGt]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_zero,
      ← intervalIntegral.integral_of_le (by linarith : -R ≤ R),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hH_deriv t)
        (hF1.sub (hF2.const_mul _)).intervalIntegrable]
    have hgR : g R = 0 := image_eq_zero_of_notMem_tsupport (fun hg ↦ (htsupp_Ioo hg).2.ne rfl)
    have hgnR : g (-R) = 0 := image_eq_zero_of_notMem_tsupport (fun hg ↦ (htsupp_Ioo hg).1.ne rfl)
    simp [H, hgR, hgnR]
  rw [integral_sub hF1 (hF2.const_mul _), MeasureTheory.integral_const_mul, sub_eq_zero] at htot
  simpa [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul, w, G, g] using htot

/-- The core dilation operator `dilationCore` is restricted from the unitary conjugate of
multiplication by `2τ` under `mellinUnitary`. -/
theorem dilationCore_le_unitaryConj_twoTauMulOp :
    dilationCore ≤ LinearPMap.unitaryConj mellinUnitary.symm twoTauMulOp := by
  refine ⟨fun u hu ↦ ?_, ?_⟩
  · obtain ⟨ψ, rfl⟩ := mem_testDomainSubmodule_iff.mp (dilationCore_domain ▸ hu)
    rw [LinearPMap.mem_unitaryConj_domain_iff, LinearIsometryEquiv.symm_symm,
      mem_twoTauMulOp_domain_iff]
    exact (Lp.memLp (mellinUnitary (testDomainToL2 (testDilation ψ)))).ae_eq
      (coeFn_mellinUnitary_testDilation ψ)
  · rintro ⟨u, hu⟩ ⟨v, hv⟩ (huv : u = v); subst huv
    obtain ⟨ψ, rfl⟩ := mem_testDomainSubmodule_iff.mp (dilationCore_domain ▸ hu)
    let w : twoTauMulOp.domain :=
      ⟨mellinUnitary.symm.symm (testDomainToL2 ψ),
        (LinearPMap.mem_unitaryConj_domain_iff (U := mellinUnitary.symm)
          (A := twoTauMulOp)).mp hv⟩
    have hw_coe : (w : Lp ℂ 2 volume) = mellinUnitary (testDomainToL2 ψ) := by simp [w]
    have hEq : twoTauMulOp w = mellinUnitary (testDomainToL2 (testDilation ψ)) := by
      rw [Lp.ext_iff]
      refine (coeFn_twoTauMulOp_apply w).trans ?_
      rw [hw_coe]; exact (coeFn_mellinUnitary_testDilation ψ).symm
    rw [dilationCore_apply_testDomainToL2, LinearPMap.unitaryConj_apply]
    change testDomainToL2 (testDilation ψ) = mellinUnitary.symm (twoTauMulOp w)
    rw [hEq, mellinUnitary.symm_apply_apply]

private def logTestLift {a b : ℝ} (μ : ℝ) (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχs : tsupport χ ⊆ Set.Ioo a b) : TestDomain :=
  let F_pos : ℝ → ℂ := fun x ↦
    (Real.exp (((-μ - 1) / 2) * Real.log x) : ℂ) * (χ (Real.log x) : ℂ)
  let ψ_fun : ℝ → ℂ := fun x ↦ if 0 < x then F_pos x else 0
  have hzero_Iio : EqOn ψ_fun 0 (Set.Iio (Real.exp a)) := fun x hx ↦ by
    dsimp only [ψ_fun, Pi.zero_apply]; split_ifs with hx0
    · have hlog : Real.log x < a := by
        simpa [Real.log_exp] using Real.log_lt_log hx0 (Set.mem_Iio.mp hx)
      have hχ0 : χ (Real.log x) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ (hχs hm).1.not_gt hlog
      simp [F_pos, hχ0]
    · rfl
  have hF_on : ContDiffOn ℝ ∞ F_pos (Set.Ioi 0) := by
    have hlog_on : ContDiffOn ℝ ∞ Real.log (Set.Ioi 0) :=
      Real.contDiffOn_log.mono fun x hx ↦ ne_of_gt (Set.mem_Ioi.mp hx)
    exact ((Complex.ofRealCLM.contDiff.comp Real.contDiff_exp).comp_contDiffOn
      (contDiffOn_const.mul hlog_on)).mul
      ((Complex.ofRealCLM.contDiff.comp hχ).comp_contDiffOn hlog_on)
  have hsmooth : ContDiff ℝ ∞ ψ_fun := contDiff_iff_contDiffAt.mpr fun x ↦ by
    rcases lt_or_ge 0 x with hx | hx
    · exact (hF_on.contDiffAt (isOpen_Ioi.mem_nhds hx)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx)
          fun y hy ↦ by simp [ψ_fun, Set.mem_Ioi.mp hy])
    · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds (lt_of_le_of_lt hx (Real.exp_pos a)))
          fun y hy ↦ hzero_Iio hy)
  have hsupp_Icc : tsupport ψ_fun ⊆ Set.Icc (Real.exp a) (Real.exp b) :=
    closure_minimal (fun x hx ↦ by
      by_cases hx0 : 0 < x
      · have hlog_supp : Real.log x ∈ Function.support χ := fun h0 ↦
          hx (by simp [ψ_fun, hx0, F_pos, h0])
        have hmem := hχs (subset_tsupport χ hlog_supp)
        exact ⟨by simpa [Real.exp_log hx0] using Real.exp_le_exp.mpr hmem.1.le,
          by simpa [Real.exp_log hx0] using Real.exp_le_exp.mpr hmem.2.le⟩
      · exact absurd (by simp [ψ_fun, hx0] : ψ_fun x = 0) hx) isClosed_Icc
  { toFun := ψ_fun
    contDiff' := hsmooth
    hasCompactSupport' :=
      IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _) hsupp_Icc
    tsupport_subset' := hsupp_Icc.trans fun x hx ↦
      mem_posHalfLineOpens_iff.2 (lt_of_lt_of_le (Real.exp_pos a) hx.1) }

private theorem logCoordTestFun_logTestLift_eq {a b : ℝ} (μ : ℝ) (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχs : tsupport χ ⊆ Set.Ioo a b) (t : ℝ) :
    logCoordTestFun (logTestLift μ χ hχ hχs) t =
      (Real.exp (-μ * t / 2) : ℂ) * (χ t : ℂ) := by
  change Real.exp (t / 2) •
    (if 0 < Real.exp t then
      (Real.exp (((-μ - 1) / 2) * Real.log (Real.exp t)) : ℂ) * (χ (Real.log (Real.exp t)) : ℂ)
     else 0) = _
  simp only [Real.exp_pos t, ↓reduceIte, Real.log_exp, Complex.real_smul]
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring_nf

private theorem orthogonal_range_smulSub_mul_I_eq_bot (μ : ℝ) :
    (dilationCore.smulSub ((μ : ℂ) * Complex.I)).rangeᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro g hg
  set h : Lp ℂ 2 (volume : Measure ℝ) := logCoordEquiv g
  let F_h : ℝ → ℂ := fun t ↦ (Real.exp (-μ * t / 2) : ℂ) * star ((h : ℝ → ℂ) t)
  have hF_loc : ∀ a b : ℝ, LocallyIntegrableOn F_h (Set.Ioo a b) volume := fun a b ↦ by
    rcases le_or_gt b a with hba | hab
    · simp [Set.Ioo_eq_empty (not_lt.mpr hba), LocallyIntegrableOn]
    · refine IntegrableOn.locallyIntegrableOn ?_
      have hh_int : IntegrableOn (h : ℝ → ℂ) (Set.Ioo a b) volume := by
        refine ((integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioo_lt_top.ne)).add
          ((Lp.memLp h).norm.integrable_sq).integrableOn).mono'
          (Lp.aestronglyMeasurable h).restrict ?_
        filter_upwards with t
        dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (‖(h : ℝ → ℂ) t‖ - 1)]
      refine (hh_int.norm.const_mul (Real.exp (max (-μ * a / 2) (-μ * b / 2)))).mono'
        (((Complex.continuous_ofReal.comp
          (Real.continuous_exp.comp (by fun_prop))).aestronglyMeasurable.restrict.mul
          (continuous_star.comp_aestronglyMeasurable hh_int.aestronglyMeasurable))) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      simp only [F_h, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
      rcases le_or_gt μ 0 with hμ_neg | hμ_pos
      · exact le_trans (by nlinarith [ht.2]) (le_max_right _ _)
      · exact le_trans (by nlinarith [ht.1]) (le_max_left _ _)
  have hderiv_zero : ∀ (a b : ℝ) (χ : ℝ → ℝ), ContDiff ℝ ∞ χ → tsupport χ ⊆ Set.Ioo a b →
      ∫ t : ℝ, deriv χ t • F_h t = 0 := by
    intro a b χ hχ hχs
    let ψ : TestDomain := logTestLift μ χ hχ hχs
    have horth : ⟪g, dilationCore.smulSub ((μ : ℂ) * Complex.I)
        ⟨testDomainToL2 ψ, testDomainToL2_mem_dilationCore_domain ψ⟩⟫_ℂ = 0 :=
      inner_eq_zero_symm.mp
        ((Submodule.mem_orthogonal _ g).mp hg _ (LinearMap.mem_range_self _ _))
    rw [LinearPMap.smulSub_apply, dilationCore_apply_testDomainToL2, ← map_smul, ← map_sub,
      ← logCoordEquiv.inner_map_map, L2.inner_def] at horth
    have hlog_sub : (logCoordEquiv (testDomainToL2 (((μ : ℂ) * Complex.I) • ψ - testDilation ψ)) :
        ℝ → ℂ) =ᵐ[volume]
        fun t : ℝ ↦ (2 * Complex.I) * (Real.exp (-μ * t / 2) : ℂ) * ((deriv χ t : ℝ) : ℂ) := by
      filter_upwards [coeFn_logCoordEquiv_testDomain (((μ : ℂ) * Complex.I) • ψ - testDilation ψ)]
        with t ht
      rw [ht]
      change logCoordTestFun (((μ : ℂ) * Complex.I) • ψ - testDilation ψ) t = _
      simp only [logCoordTestFun, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply,
        smul_sub, smul_comm (Real.exp (t / 2))]
      change ((μ : ℂ) * Complex.I) • logCoordTestFun ψ t -
        logCoordTestFun (testDilation ψ) t = _
      rw [logCoordTestFun_testDilation_eq ψ t]
      have hfun : logCoordTestFun ψ =
          fun s : ℝ ↦ (Real.exp (-μ * s / 2) : ℂ) * (χ s : ℂ) :=
        funext (logCoordTestFun_logTestLift_eq μ χ hχ hχs)
      have hr := (Real.hasDerivAt_exp (-μ * t / 2)).comp t
        (((hasDerivAt_id t).const_mul (-μ)).div_const 2)
      have hd_exp : HasDerivAt (fun s : ℝ ↦ (Real.exp (-μ * s / 2) : ℂ))
          (((-μ / 2 : ℝ) : ℂ) * (Real.exp (-μ * t / 2) : ℂ)) t :=
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hr).congr_deriv
          (by simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul]; ring_nf)
      have hd_χ : HasDerivAt (fun s : ℝ ↦ (χ s : ℂ)) ((deriv χ t : ℝ) : ℂ) t :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
          ((contDiff_infty_iff_deriv.mp hχ).1 t).hasDerivAt
      have hd_prod : deriv (logCoordTestFun ψ) t =
          ((-μ / 2 : ℝ) : ℂ) * (Real.exp (-μ * t / 2) : ℂ) * (χ t : ℂ) +
            (Real.exp (-μ * t / 2) : ℂ) * ((deriv χ t : ℝ) : ℂ) := hfun ▸ (hd_exp.mul hd_χ).deriv
      rw [hd_prod, hfun, smul_eq_mul]
      simp only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat]; ring
    have hcongr : (fun t : ℝ ↦ ⟪(h : ℝ → ℂ) t,
        (logCoordEquiv (testDomainToL2 (((μ : ℂ) * Complex.I) • ψ - testDilation ψ)) :
          ℝ → ℂ) t⟫_ℂ) =ᵐ[volume]
        fun t : ℝ ↦ (2 * Complex.I) * (deriv χ t • F_h t) := by
      filter_upwards [hlog_sub] with t ht
      dsimp only [F_h]; rw [ht, RCLike.inner_apply', RCLike.star_def, Complex.real_smul]; ring
    rw [integral_congr_ae hcongr, MeasureTheory.integral_const_mul] at horth
    exact (mul_eq_zero.mp horth).resolve_left (by simp)
  obtain ⟨c₁, hc₁⟩ :=
    (hF_loc (-1) 1).exists_ae_eq_const_Ioo_of_integral_deriv_smul_eq_zero (hderiv_zero (-1) 1)
  have hconst_nat : ∀ N : ℕ, ∀ᵐ t ∂(volume : Measure ℝ),
      t ∈ Set.Ioo (-((N + 1 : ℕ) : ℝ)) (N + 1 : ℕ) → F_h t = c₁ := fun N ↦ by
    set R_N : ℝ := ((N + 1 : ℕ) : ℝ)
    obtain ⟨cN, hcN⟩ :=
      (hF_loc (-R_N) R_N).exists_ae_eq_const_Ioo_of_integral_deriv_smul_eq_zero
        (hderiv_zero (-R_N) R_N)
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hsub : Set.Ioo (-1 : ℝ) 1 ⊆ Set.Ioo (-R_N) R_N :=
      Set.Ioo_subset_Ioo (by dsimp [R_N]; push_cast; linarith)
        (by dsimp [R_N]; push_cast; linarith)
    have h1_ae := (ae_restrict_iff' measurableSet_Ioo).mp hc₁
    have hN_ae := (ae_restrict_iff' measurableSet_Ioo).mp hcN
    have hc_eq : cN = c₁ := by
      have hae_both : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.Ioo (-1 : ℝ) 1 → cN = c₁ := by
        filter_upwards [h1_ae, hN_ae] with t ht1 htN htmem
        exact (htN (hsub htmem)).symm.trans (ht1 htmem)
      by_contra hne
      have hnull : volume {t : ℝ | ¬ t ∉ Set.Ioo (-1 : ℝ) 1} = 0 :=
        ae_iff.mp (hae_both.mono fun t ht hmem ↦ hne (ht hmem))
      have hset : {t : ℝ | ¬ t ∉ Set.Ioo (-1 : ℝ) 1} = Set.Ioo (-1 : ℝ) 1 := by ext t; simp
      rw [hset, Real.volume_Ioo] at hnull; norm_num at hnull
    filter_upwards [hN_ae] with t ht htmem; exact (ht htmem).trans hc_eq
  have hF_ae : F_h =ᵐ[volume] fun _ ↦ c₁ := by
    filter_upwards [ae_all_iff.mpr hconst_nat] with t ht
    obtain ⟨N, hN⟩ := exists_nat_gt |t|
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    exact ht N ⟨by push_cast; linarith [neg_abs_le t], by push_cast; linarith [le_abs_self t]⟩
  have hnorm_sq : (fun t : ℝ ↦ ‖(h : ℝ → ℂ) t‖ ^ 2) =ᵐ[volume]
      fun t : ℝ ↦ ‖c₁‖ ^ 2 * Real.exp (μ * t) := by
    filter_upwards [hF_ae] with t ht
    have hnorm := congrArg norm ht
    simp only [F_h, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)] at hnorm
    have hht : ‖(h : ℝ → ℂ) t‖ = ‖c₁‖ * Real.exp (μ * t / 2) := by
      calc ‖(h : ℝ → ℂ) t‖ =
            Real.exp (μ * t / 2) * (Real.exp (-μ * t / 2) * ‖(h : ℝ → ℂ) t‖) := by
            rw [← mul_assoc, ← Real.exp_add, show μ * t / 2 + -μ * t / 2 = 0 by ring,
              Real.exp_zero, one_mul]
        _ = ‖c₁‖ * Real.exp (μ * t / 2) := by rw [hnorm, mul_comm]
    rw [hht, mul_pow, ← Real.exp_nat_mul]; congr 1; ring_nf
  have hint_exp : Integrable (fun t : ℝ ↦ ‖c₁‖ ^ 2 * Real.exp (μ * t)) volume :=
    ((Lp.memLp h).norm.integrable_sq).congr hnorm_sq
  have hc₁_zero : c₁ = 0 := by
    by_contra hc_ne
    have hpos_c : 0 < ‖c₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc_ne)
    have hint_raw : Integrable (fun t : ℝ ↦ Real.exp (μ * t)) volume :=
      (hint_exp.const_mul (‖c₁‖ ^ 2)⁻¹).congr
        (Eventually.of_forall fun t ↦ inv_mul_cancel_left₀ hpos_c.ne' _)
    let s : Set ℝ := if μ < 0 then Set.Iic 0 else Set.Ioi 0
    have hs_meas : MeasurableSet s := by
      dsimp only [s]; split_ifs <;> [exact measurableSet_Iic; exact measurableSet_Ioi]
    have hs_vol : (volume : Measure ℝ) s = ⊤ := by
      dsimp only [s]; split_ifs <;> [exact Real.volume_Iic; exact Real.volume_Ioi]
    have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) s volume :=
      hint_raw.integrableOn.mono' measurable_const.aestronglyMeasurable
        ((ae_restrict_mem hs_meas).mono fun t ht ↦ by
          rw [Real.norm_eq_abs, abs_one]; refine Real.one_le_exp ?_
          dsimp only [s] at ht; split_ifs at ht with hlt
          · nlinarith [Set.mem_Iic.mp ht]
          · exact mul_nonneg (not_lt.mp hlt) (Set.mem_Ioi.mp ht).le)
    rw [MeasureTheory.integrableOn_const_iff] at h1
    rcases h1 with h0 | hlt
    · norm_num at h0
    · exact lt_irrefl ⊤ (hs_vol ▸ hlt)
  have hh_zero : h = 0 := Lp.ext_iff.mpr
    (Filter.EventuallyEq.trans
      (hnorm_sq.mono fun t ht ↦ by
        dsimp only at ht
        rw [hc₁_zero, norm_zero, zero_pow two_ne_zero, zero_mul, sq_eq_zero_iff,
          norm_eq_zero] at ht
        exact ht)
      (Lp.coeFn_zero ℂ 2 volume).symm)
  exact logCoordEquiv.injective (hh_zero.trans (map_zero logCoordEquiv).symm)

/-- The positive deficiency subspace of `dilationCore` on `C_c^∞(0, ∞)` is trivial. -/
theorem deficiencyPlus_dilationCore : dilationCore.deficiencyPlus = ⊥ := by
  rw [LinearPMap.deficiencyPlus_eq_range_orthogonal dense_dilationCore_domain]
  simpa using orthogonal_range_smulSub_mul_I_eq_bot (-1)

/-- The negative deficiency subspace of `dilationCore` on `C_c^∞(0, ∞)` is trivial. -/
theorem deficiencyMinus_dilationCore : dilationCore.deficiencyMinus = ⊥ := by
  rw [LinearPMap.deficiencyMinus_eq_range_orthogonal dense_dilationCore_domain]
  simpa using orthogonal_range_smulSub_mul_I_eq_bot 1

private theorem range_smulSub_le_of_le {A B : HalfLineL2 →ₗ.[ℂ] HalfLineL2}
    (h : A ≤ B) (c : ℂ) : (A.smulSub c).range ≤ (B.smulSub c).range := by
  rintro _ ⟨x, rfl⟩; refine ⟨⟨x.1, h.1 x.2⟩, ?_⟩
  rw [LinearPMap.smulSub_apply, LinearPMap.smulSub_apply,
    ← h.2 (x := x) (y := ⟨x.1, h.1 x.2⟩) rfl]

/-- The dilation generator `D = -i(2x ∂_x + 1)` is essentially self-adjoint on `C_c^∞(0, ∞)`. -/
theorem isEssentiallySelfAdjoint_dilationCore : dilationCore.IsEssentiallySelfAdjoint := by
  have hc := isFormalAdjoint_dilationCore.isClosable dense_dilationCore_domain
  have hdens_cl := LinearPMap.dense_closure_domain dense_dilationCore_domain
  have hplus : dilationCore.closure.deficiencyPlus = ⊥ := by
    rw [LinearPMap.deficiencyPlus_eq_range_orthogonal hdens_cl, eq_bot_iff,
      ← deficiencyPlus_dilationCore,
      LinearPMap.deficiencyPlus_eq_range_orthogonal dense_dilationCore_domain]
    exact Submodule.orthogonal_le (range_smulSub_le_of_le dilationCore.le_closure _)
  have hminus : dilationCore.closure.deficiencyMinus = ⊥ := by
    rw [LinearPMap.deficiencyMinus_eq_range_orthogonal hdens_cl, eq_bot_iff,
      ← deficiencyMinus_dilationCore,
      LinearPMap.deficiencyMinus_eq_range_orthogonal dense_dilationCore_domain]
    exact Submodule.orthogonal_le (range_smulSub_le_of_le dilationCore.le_closure _)
  exact ⟨dense_dilationCore_domain, hc,
    (LinearPMap.isSelfAdjoint_iff_deficiency_eq_bot hdens_cl
      isFormalAdjoint_dilationCore.closure hc.closure_isClosed).mpr ⟨hplus, hminus⟩⟩

/-- The self-adjoint closure `D̄` of the dilation generator `D` on `C_c^∞(0, ∞) ⊂ L²(ℝ₊)`. -/
def dilationClosure : HalfLineL2 →ₗ.[ℂ] HalfLineL2 := dilationCore.closure

/-- Definitional expansion of `dilationClosure`. -/
theorem dilationClosure_def : dilationClosure = dilationCore.closure := (rfl)

/-- `dilationCore` is restricted from its closure `dilationClosure`. -/
theorem dilationCore_le_dilationClosure : dilationCore ≤ dilationClosure :=
  dilationClosure_def ▸ dilationCore.le_closure

/-- The closure `D̄` of `dilationCore` is self-adjoint on `L²(ℝ₊)`. -/
theorem isSelfAdjoint_dilationClosure : IsSelfAdjoint dilationClosure :=
  dilationClosure_def ▸ isEssentiallySelfAdjoint_dilationCore.isSelfAdjoint_closure

private theorem measurable_twoTau : Measurable (fun τ : ℝ ↦ 2 * τ) :=
  measurable_const.mul measurable_id

/-- Multiplication by `2τ` on `L²(ℝ)` is self-adjoint. -/
theorem isSelfAdjoint_twoTauMulOp : IsSelfAdjoint twoTauMulOp :=
  twoTauMulOp_def ▸ MeasureTheory.isSelfAdjoint_mulRealLp volume (fun τ : ℝ ↦ 2 * τ)
    measurable_twoTau.aemeasurable

/-- Mellin diagonalization: the self-adjoint dilation closure `D̄` equals `𝓜⁻¹ (2τ) 𝓜`. -/
theorem dilationClosure_eq_unitaryConj_twoTauMulOp :
    dilationClosure = LinearPMap.unitaryConj mellinUnitary.symm twoTauMulOp :=
  dilationClosure_def ▸ (isEssentiallySelfAdjoint_dilationCore.eq_closure_of_le_of_isSelfAdjoint
    (LinearPMap.isSelfAdjoint_unitaryConj isSelfAdjoint_twoTauMulOp)
    dilationCore_le_unitaryConj_twoTauMulOp).symm

private theorem realSpectralPVM_congr {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A B : H →ₗ.[ℂ] H} (h : A = B) (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) : A.realSpectralPVM hA = B.realSpectralPVM hB := by subst h; rfl

private theorem realSpectralPVM_twoTauMulOp :
    twoTauMulOp.realSpectralPVM isSelfAdjoint_twoTauMulOp =
      MeasureTheory.mulRealLpPVM volume (fun τ : ℝ ↦ 2 * τ) measurable_twoTau := by
  symm; refine LinearPMap.eq_realSpectralPVM_of_integral_resolvent isSelfAdjoint_twoTauMulOp
    (hz := by simp) ?_
  rw [twoTauMulOp_def, MeasureTheory.resolvent_mulRealLp_eq_integral_mulRealLpPVM volume
    (fun τ : ℝ ↦ 2 * τ) measurable_twoTau (by simp)]

/-- The spectral projection-valued measure of `D̄` is the `mellinUnitary.symm`-conjugate of the
multiplication PVM for `τ ↦ 2τ` on `L²(ℝ)`. -/
theorem realSpectralPVM_dilationClosure :
    dilationClosure.realSpectralPVM isSelfAdjoint_dilationClosure =
      (MeasureTheory.mulRealLpPVM (volume : Measure ℝ) (fun τ : ℝ ↦ 2 * τ)
        (measurable_const.mul measurable_id)).unitaryConj mellinUnitary.symm := by
  rw [realSpectralPVM_congr dilationClosure_eq_unitaryConj_twoTauMulOp
    isSelfAdjoint_dilationClosure
    (LinearPMap.isSelfAdjoint_unitaryConj isSelfAdjoint_twoTauMulOp),
    LinearPMap.realSpectralPVM_unitaryConj mellinUnitary.symm isSelfAdjoint_twoTauMulOp,
    realSpectralPVM_twoTauMulOp]

/-! ### 2. Free transported realization `H̃_BBM`, minimal operator `T`, and spectral reduction -/

/-- Free transported Bender--Brody--Müller realization `H̃_BBM = Δ̄⁻¹ D̄ Δ̄` on `H̃_{η₀}`. -/
def freeBbmRealization : BbmCompletion →ₗ.[ℂ] BbmCompletion :=
  LinearPMap.unitaryConj completedShiftDiff.symm dilationClosure

/-- Definitional expansion of `freeBbmRealization`. -/
theorem freeBbmRealization_def :
    freeBbmRealization = LinearPMap.unitaryConj completedShiftDiff.symm dilationClosure := (rfl)

/-- Domain identity `Dom(H̃_BBM) = Δ̄⁻¹ Dom(D̄)` on the metric completion `H̃_{η₀}`. -/
@[simp] theorem mem_freeBbmRealization_domain_iff {Ψ : BbmCompletion} :
    Ψ ∈ freeBbmRealization.domain ↔ completedShiftDiff Ψ ∈ dilationClosure.domain := by
  rw [freeBbmRealization_def, LinearPMap.mem_unitaryConj_domain_iff,
    LinearIsometryEquiv.symm_symm]

/-- Every test vector `ψ ∈ 𝓓₀` viewed in `H̃_{η₀}` lies in `Dom(H̃_BBM)`. -/
theorem coe_mem_freeBbmRealization_domain (ψ : TestDomain) :
    (BbmCore.ofTestDomain ψ : BbmCompletion) ∈ freeBbmRealization.domain := by
  rw [mem_freeBbmRealization_domain_iff, completedShiftDiff_coe]
  exact dilationCore_le_dilationClosure.1
    (testDomainToL2_testShiftDiff ψ ▸ testDomainToL2_mem_dilationCore_domain (testShiftDiff ψ))

/-- Compatibility of `H̃_BBM` with the formal BBM expression on `𝓓₀`:
`Δ̄ (H̃_BBM ψ) = D (Δ ψ)` in `L²(ℝ₊)`. -/
theorem completedShiftDiff_freeBbmRealization_coe (ψ : TestDomain) :
    completedShiftDiff (freeBbmRealization
      ⟨(BbmCore.ofTestDomain ψ : BbmCompletion), coe_mem_freeBbmRealization_domain ψ⟩) =
      testDomainToL2 (testDilation (testShiftDiff ψ)) := by
  have hfree : freeBbmRealization
      ⟨(BbmCore.ofTestDomain ψ : BbmCompletion), coe_mem_freeBbmRealization_domain ψ⟩ =
      LinearPMap.unitaryConj completedShiftDiff.symm dilationClosure
        ⟨(BbmCore.ofTestDomain ψ : BbmCompletion), coe_mem_freeBbmRealization_domain ψ⟩ := rfl
  rw [hfree, LinearPMap.unitaryConj_apply, completedShiftDiff.apply_symm_apply]
  have heq : completedShiftDiff.symm.symm (BbmCore.ofTestDomain ψ : BbmCompletion) =
      testDomainToL2 (testShiftDiff ψ) := by
    simp [completedShiftDiff_coe, testDomainToL2_testShiftDiff]
  exact (dilationCore_le_dilationClosure.2 (x := ⟨testDomainToL2 (testShiftDiff ψ),
    testDomainToL2_mem_dilationCore_domain (testShiftDiff ψ)⟩) heq.symm).symm.trans
    (dilationCore_apply_testDomainToL2 _ _)

/-- Equivalent operator-core form of `Δ̄ (H̃_BBM ψ) = D (Δ ψ)` on `𝓓₀`. -/
theorem completedShiftDiff_freeBbmRealization_coe_eq_dilationCore (ψ : TestDomain) :
    completedShiftDiff (freeBbmRealization
      ⟨(BbmCore.ofTestDomain ψ : BbmCompletion), coe_mem_freeBbmRealization_domain ψ⟩) =
      dilationCore ⟨shiftDiff (testDomainToL2 ψ),
        testDomainToL2_testShiftDiff ψ ▸
          testDomainToL2_mem_dilationCore_domain (testShiftDiff ψ)⟩ := by
  rw [completedShiftDiff_freeBbmRealization_coe]
  have hsub : (⟨shiftDiff (testDomainToL2 ψ),
      testDomainToL2_testShiftDiff ψ ▸
        testDomainToL2_mem_dilationCore_domain (testShiftDiff ψ)⟩ : dilationCore.domain) =
      ⟨testDomainToL2 (testShiftDiff ψ),
        testDomainToL2_mem_dilationCore_domain (testShiftDiff ψ)⟩ :=
    Subtype.ext (testDomainToL2_testShiftDiff ψ).symm
  rw [hsub, dilationCore_apply_testDomainToL2]

/-- The free transported realization `H̃_BBM` is self-adjoint on `H̃_{η₀}`. -/
theorem isSelfAdjoint_freeBbmRealization : IsSelfAdjoint freeBbmRealization :=
  freeBbmRealization_def ▸ LinearPMap.isSelfAdjoint_unitaryConj isSelfAdjoint_dilationClosure

/-- Conjugating `H̃_BBM` by `Δ̄` recovers the self-adjoint dilation closure `D̄`. -/
theorem unitaryConj_completedShiftDiff_freeBbmRealization :
    LinearPMap.unitaryConj completedShiftDiff freeBbmRealization = dilationClosure := by
  rw [freeBbmRealization_def, LinearPMap.unitaryConj_unitaryConj_symm]

/-- Spectral PVM unitary transport between `H̃_BBM` and `D̄`. -/
theorem realSpectralPVM_freeBbmRealization :
    freeBbmRealization.realSpectralPVM isSelfAdjoint_freeBbmRealization =
      (dilationClosure.realSpectralPVM isSelfAdjoint_dilationClosure).unitaryConj
        completedShiftDiff.symm := by
  rw [realSpectralPVM_congr freeBbmRealization_def isSelfAdjoint_freeBbmRealization
    (LinearPMap.isSelfAdjoint_unitaryConj isSelfAdjoint_dilationClosure),
    LinearPMap.realSpectralPVM_unitaryConj completedShiftDiff.symm isSelfAdjoint_dilationClosure]

private theorem isResolventAt_unitaryConj_aux {H H' : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    (U : H ≃ₗᵢ[ℂ] H') {A : H →ₗ.[ℂ] H} {z : ℂ} {R : H →L[ℂ] H} (hR : A.IsResolventAt z R) :
    (LinearPMap.unitaryConj U A).IsResolventAt z
      (U.toLinearIsometry.toContinuousLinearMap.comp
        (R.comp U.symm.toLinearIsometry.toContinuousLinearMap)) := by
  let R' : H' →L[ℂ] H' := U.toLinearIsometry.toContinuousLinearMap.comp
    (R.comp U.symm.toLinearIsometry.toContinuousLinearMap)
  have hR'_apply : ∀ y : H', R' y = U (R (U.symm y)) := fun _ ↦ rfl
  have hmem : ∀ y : H', U.symm (R' y) ∈ A.domain := fun y ↦ by
    rw [hR'_apply, U.symm_apply_apply]; exact hR.mem_domain (U.symm y)
  refine ⟨fun y ↦ LinearPMap.mem_unitaryConj_domain_iff.mpr (hmem y), fun y ↦ ?_, fun x ↦ ?_⟩
  · have hsub : (⟨U.symm (R' y), hmem y⟩ : A.domain) = ⟨R (U.symm y), hR.mem_domain (U.symm y)⟩ :=
      Subtype.ext (by dsimp only; rw [hR'_apply, U.symm_apply_apply])
    change z • R' y - LinearPMap.unitaryConj U A ⟨R' y, _⟩ = y
    rw [LinearPMap.unitaryConj_apply, hsub, hR'_apply, ← U.map_smul, ← U.map_sub,
      hR.smul_sub_apply, U.apply_symm_apply]
  · change R' (z • (x : H') - LinearPMap.unitaryConj U A x) = (x : H')
    rw [hR'_apply, LinearPMap.unitaryConj_apply, U.symm.map_sub, U.symm.map_smul,
      U.symm_apply_apply]
    set w : A.domain := ⟨U.symm (x : H'), (LinearPMap.mem_unitaryConj_domain_iff).mp x.2⟩
    change U (R (z • (w : H) - A w)) = (x : H'); rw [hR.apply_smul_sub w, U.apply_symm_apply]

private theorem spectrum_unitaryConj_eq {H H' : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    (U : H ≃ₗᵢ[ℂ] H') (A : H →ₗ.[ℂ] H) :
    (LinearPMap.unitaryConj U A).spectrum = A.spectrum := by
  ext z; simp only [LinearPMap.mem_spectrum_iff, not_iff_not, LinearPMap.mem_resolventSet_iff]
  refine ⟨fun ⟨R, hR⟩ ↦ ?_, fun ⟨R, hR⟩ ↦ ⟨_, isResolventAt_unitaryConj_aux U hR⟩⟩
  have hR' := isResolventAt_unitaryConj_aux U.symm hR
  rw [LinearPMap.unitaryConj_symm_unitaryConj] at hR'; exact ⟨_, hR'⟩

private theorem pointSpectrum_unitaryConj_eq {H H' : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    (U : H ≃ₗᵢ[ℂ] H') (A : H →ₗ.[ℂ] H) :
    (LinearPMap.unitaryConj U A).pointSpectrum = A.pointSpectrum := by
  ext z; simp only [LinearPMap.mem_pointSpectrum_iff]; constructor
  · rintro ⟨x, hx0, hAx⟩
    refine ⟨⟨U.symm (x : H'), LinearPMap.mem_unitaryConj_domain_iff.mp x.2⟩,
      fun h ↦ hx0 (U.symm.injective (by simpa using h)), ?_⟩
    have heq := congrArg U.symm hAx
    rw [LinearPMap.unitaryConj_apply, U.symm_apply_apply, U.symm.map_smul] at heq; exact heq
  · rintro ⟨x, hx0, hAx⟩
    refine ⟨⟨U (x : H), LinearPMap.map_mem_unitaryConj_domain U A x⟩,
      fun h ↦ hx0 (U.injective (by simpa using h)), ?_⟩
    rw [LinearPMap.unitaryConj_apply_map, hAx, U.map_smul]

/-- The spectrum of the self-adjoint dilation closure `D̄` is the entire real line `ℝ ⊂ ℂ`. -/
theorem spectrum_dilationClosure : dilationClosure.spectrum = Complex.ofReal '' Set.univ := by
  rw [dilationClosure_eq_unitaryConj_twoTauMulOp, spectrum_unitaryConj_eq, twoTauMulOp_def,
    MeasureTheory.spectrum_mulRealLp_eq_ofReal_essentialRange volume (fun τ : ℝ ↦ 2 * τ)
      measurable_twoTau.aemeasurable,
    MeasureTheory.essentialRange_eq_closure_image_of_continuousOn volume isOpen_univ (by simp)
      (fun U hU _ hne ↦ hU.measure_ne_zero volume hne) (by fun_prop)]
  have himg : (fun τ : ℝ ↦ 2 * τ) '' Set.univ = Set.univ := by
    ext y; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨y / 2, trivial, by ring⟩⟩
  rw [himg, closure_univ]

/-- The spectrum of the free transported realization `H̃_BBM` is the entire real line `ℝ ⊂ ℂ`. -/
theorem spectrum_freeBbmRealization :
    freeBbmRealization.spectrum = Complex.ofReal '' Set.univ := by
  rw [freeBbmRealization_def, spectrum_unitaryConj_eq, spectrum_dilationClosure]

/-- The self-adjoint dilation closure `D̄` has empty point spectrum. -/
theorem pointSpectrum_dilationClosure : dilationClosure.pointSpectrum = ∅ := by
  rw [dilationClosure_eq_unitaryConj_twoTauMulOp, pointSpectrum_unitaryConj_eq]
  ext z; simp only [LinearPMap.mem_pointSpectrum_iff, Set.mem_empty_iff_false, iff_false,
    not_exists, not_and]; intro g hg_ne heig
  by_cases hz : z.im = 0
  · have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simp [hz])
    rw [hz_eq] at heig
    have hpre : (fun τ : ℝ ↦ 2 * τ) ⁻¹' {z.re} = {z.re / 2} := by
      ext τ; simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    have hnull : (volume : Measure ℝ) ((fun τ : ℝ ↦ 2 * τ) ⁻¹' {z.re}) = 0 := by
      rw [hpre, Real.volume_singleton]
    exact hg_ne (no_eigenvalue_twoTauMulOp_of_preimage_null hnull g heig)
  · exact hg_ne (isSelfAdjoint_twoTauMulOp.isFormalAdjoint.eq_zero_of_apply_eq_smul hz heig)

/-- The free transported realization `H̃_BBM` has empty point spectrum. -/
theorem pointSpectrum_freeBbmRealization : freeBbmRealization.pointSpectrum = ∅ := by
  rw [freeBbmRealization_def, pointSpectrum_unitaryConj_eq, pointSpectrum_dilationClosure]

/-- Every real point lies in the continuous spectrum of `H̃_BBM`. -/
theorem continuousSpectrum_freeBbmRealization :
    freeBbmRealization.continuousSpectrum = Complex.ofReal '' Set.univ := by
  ext z; rw [isSelfAdjoint_freeBbmRealization.mem_continuousSpectrum_iff,
    spectrum_freeBbmRealization, pointSpectrum_freeBbmRealization]; simp

private theorem map_volume_twoTau_ac :
    (volume : Measure ℝ).map (fun τ : ℝ ↦ 2 * τ) ≪ volume := by
  simpa only [Measure.restrict_univ] using
    MeasureTheory.map_restrict_volume_absolutelyContinuous_of_leftInverse
      (s := Set.univ) (g_inv := fun y : ℝ ↦ y / 2) measurable_twoTau (fun x _ ↦ by ring)
      ((differentiable_id.div_const 2).differentiableOn)

/-- The pure-point spectral subspace of `D̄` is trivial. -/
theorem purePointSubspace_dilationClosure :
    (dilationClosure.realSpectralPVM isSelfAdjoint_dilationClosure).purePointSubspace = ⊥ := by
  rw [realSpectralPVM_dilationClosure,
    TauCeti.ProjValMeasure.purePointSubspace_unitaryConj_eq_bot_iff]
  exact MeasureTheory.purePointSubspace_mulRealLpPVM_eq_bot volume (fun τ : ℝ ↦ 2 * τ)
    measurable_twoTau map_volume_twoTau_ac

/-- The pure-point spectral subspace of `H̃_BBM` is trivial. -/
theorem purePointSubspace_freeBbmRealization :
    (freeBbmRealization.realSpectralPVM
      isSelfAdjoint_freeBbmRealization).purePointSubspace = ⊥ := by
  rw [realSpectralPVM_freeBbmRealization,
    TauCeti.ProjValMeasure.purePointSubspace_unitaryConj_eq_bot_iff]
  exact purePointSubspace_dilationClosure

/-- The spectral PVM of `D̄` is purely absolutely continuous on `ℝ`. -/
theorem isPurelyAbsolutelyContinuousOn_dilationClosure :
    (dilationClosure.realSpectralPVM isSelfAdjoint_dilationClosure).IsPurelyAbsolutelyContinuousOn
      Set.univ := by
  rw [realSpectralPVM_dilationClosure,
    TauCeti.ProjValMeasure.isPurelyAbsolutelyContinuousOn_unitaryConj_iff]
  exact MeasureTheory.isPurelyAbsolutelyContinuousOn_mulRealLpPVM volume (fun τ : ℝ ↦ 2 * τ)
    measurable_twoTau map_volume_twoTau_ac Set.univ

/-- The spectral PVM of `H̃_BBM` is purely absolutely continuous on `ℝ`. -/
theorem isPurelyAbsolutelyContinuousOn_freeBbmRealization :
    (freeBbmRealization.realSpectralPVM
      isSelfAdjoint_freeBbmRealization).IsPurelyAbsolutelyContinuousOn Set.univ := by
  rw [realSpectralPVM_freeBbmRealization,
    TauCeti.ProjValMeasure.isPurelyAbsolutelyContinuousOn_unitaryConj_iff]
  exact isPurelyAbsolutelyContinuousOn_dilationClosure

/-- The absolutely continuous subspace of `D̄` spans all of `L²(ℝ₊)`. -/
theorem absolutelyContinuousSubspace_dilationClosure :
    (dilationClosure.realSpectralPVM
      isSelfAdjoint_dilationClosure).absolutelyContinuousSubspace = ⊤ := by
  rw [realSpectralPVM_dilationClosure,
    TauCeti.ProjValMeasure.absolutelyContinuousSubspace_unitaryConj_eq_top_iff]
  exact MeasureTheory.absolutelyContinuousSubspace_mulRealLpPVM_eq_top volume (fun τ : ℝ ↦ 2 * τ)
    measurable_twoTau map_volume_twoTau_ac

/-- The absolutely continuous subspace of `H̃_BBM` spans all of `H̃_{η₀}`. -/
theorem absolutelyContinuousSubspace_freeBbmRealization :
    (freeBbmRealization.realSpectralPVM
      isSelfAdjoint_freeBbmRealization).absolutelyContinuousSubspace = ⊤ := by
  rw [realSpectralPVM_freeBbmRealization,
    TauCeti.ProjValMeasure.absolutelyContinuousSubspace_unitaryConj_eq_top_iff]
  exact absolutelyContinuousSubspace_dilationClosure

/-- `D̄` has simple spectrum (multiplicity one): it admits a cyclic vector in `L²(ℝ₊)`. -/
theorem exists_isCyclicVector_dilationClosure :
    ∃ v : HalfLineL2,
      (dilationClosure.realSpectralPVM isSelfAdjoint_dilationClosure).IsCyclicVector v := by
  let w_fun : ℝ → ℂ := fun τ ↦ (((1 + τ ^ 2)⁻¹ : ℝ) : ℂ)
  have hw_cont : Continuous w_fun := Complex.continuous_ofReal.comp
    ((continuous_const.add (continuous_pow 2)).inv₀
      fun τ ↦ (by positivity : (0 : ℝ) < 1 + τ ^ 2).ne')
  have hw_mem : MemLp w_fun 2 (volume : Measure ℝ) :=
    (memLp_two_iff_integrable_sq_norm hw_cont.aestronglyMeasurable).mpr
      (integrable_inv_one_add_sq.mono' ((continuous_norm.comp hw_cont).pow 2).aestronglyMeasurable
        (Eventually.of_forall fun τ ↦ by
          have hpos : 0 < (1 + τ ^ 2)⁻¹ := inv_pos.mpr (by positivity)
          have hle1 : (1 + τ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg τ])
          rw [Real.norm_of_nonneg (sq_nonneg _), Complex.norm_real,
            Real.norm_of_nonneg hpos.le, sq]
          exact mul_le_of_le_one_left hpos.le hle1))
  let w : Lp ℂ 2 (volume : Measure ℝ) := hw_mem.toLp w_fun
  have hw_cyc : (MeasureTheory.mulRealLpPVM volume (fun τ : ℝ ↦ 2 * τ)
      measurable_twoTau).IsCyclicVector w := by
    refine MeasureTheory.isCyclicVector_mulRealLpPVM_of_leftInverse
      (g_inv := fun y : ℝ ↦ y / 2) volume (fun τ : ℝ ↦ 2 * τ)
      measurable_twoTau MeasurableSet.univ (by simp) (measurable_id.div_const 2)
      (fun τ _ ↦ by ring) ?_
    filter_upwards [MemLp.coeFn_toLp hw_mem] with τ hτ
    rw [hτ]
    exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (by positivity : (0 : ℝ) < 1 + τ ^ 2).ne')
  exact ⟨mellinUnitary.symm w,
    realSpectralPVM_dilationClosure ▸ hw_cyc.unitaryConj mellinUnitary.symm⟩

/-- `H̃_BBM` has simple spectrum (multiplicity one): it admits a cyclic vector in `H̃_{η₀}`. -/
theorem exists_isCyclicVector_freeBbmRealization :
    ∃ v : BbmCompletion,
      (freeBbmRealization.realSpectralPVM isSelfAdjoint_freeBbmRealization).IsCyclicVector v := by
  obtain ⟨u, hu⟩ := exists_isCyclicVector_dilationClosure
  exact ⟨completedShiftDiff.symm u,
    realSpectralPVM_freeBbmRealization ▸ hu.unitaryConj completedShiftDiff.symm⟩

/-! ### 3. Transported minimal symmetric operator `T = D̄|_{Δ 𝓓₀}` -/

/-- Transported minimal operator `T = D̄|_{Δ 𝓓₀}` on `L²(ℝ₊)` with domain `Δ 𝓓₀`. -/
def transportedMinimalOp : HalfLineL2 →ₗ.[ℂ] HalfLineL2 :=
  dilationClosure.domRestrict deltaTestSubmodule

/-- Definitional expansion of `transportedMinimalOp`. -/
theorem transportedMinimalOp_def :
    transportedMinimalOp = dilationClosure.domRestrict deltaTestSubmodule := (rfl)

/-- The domain of `transportedMinimalOp` is `Δ 𝓓₀ = deltaTestSubmodule`. -/
@[simp] theorem transportedMinimalOp_domain :
    transportedMinimalOp.domain = deltaTestSubmodule := by
  rw [transportedMinimalOp_def, LinearPMap.domRestrict_domain, inf_eq_left]
  exact le_testDomainSubmodule_deltaTestSubmodule.trans
    (dilationCore_domain.symm ▸ dilationCore_le_dilationClosure.1)

/-- `transportedMinimalOp` is a restriction of `dilationClosure`. -/
theorem transportedMinimalOp_le_dilationClosure : transportedMinimalOp ≤ dilationClosure :=
  transportedMinimalOp_def ▸ LinearPMap.domRestrict_le

/-- Every shifted-difference test state `Δ ψ` (`ψ ∈ 𝓓₀`) lies in `Dom(T)`. -/
theorem shiftDiff_mem_transportedMinimalOp_domain (ψ : TestDomain) :
    shiftDiff (testDomainToL2 ψ) ∈ transportedMinimalOp.domain :=
  transportedMinimalOp_domain.symm ▸ mem_deltaTestSubmodule_iff.2 ⟨ψ, rfl⟩

/-- Evaluation of `transportedMinimalOp` on `Δ ψ` (`ψ ∈ 𝓓₀`). -/
@[simp] theorem transportedMinimalOp_apply_shiftDiff (ψ : TestDomain)
    (hv : shiftDiff (testDomainToL2 ψ) ∈ transportedMinimalOp.domain) :
    transportedMinimalOp ⟨shiftDiff (testDomainToL2 ψ), hv⟩ =
      testDomainToL2 (testDilation (testShiftDiff ψ)) := by
  have hcl_mem := transportedMinimalOp_le_dilationClosure.1 hv
  have hcore_mem := testDomainToL2_mem_dilationCore_domain (testShiftDiff ψ)
  have h1 : transportedMinimalOp ⟨shiftDiff (testDomainToL2 ψ), hv⟩ =
      dilationClosure ⟨shiftDiff (testDomainToL2 ψ), hcl_mem⟩ :=
    transportedMinimalOp_le_dilationClosure.2 rfl
  have h2 : dilationCore ⟨testDomainToL2 (testShiftDiff ψ), hcore_mem⟩ =
      dilationClosure ⟨shiftDiff (testDomainToL2 ψ), hcl_mem⟩ :=
    dilationCore_le_dilationClosure.2 (testDomainToL2_testShiftDiff ψ)
  rw [h1, ← h2, dilationCore_apply_testDomainToL2]

/-- The minimal operator `T = D̄|_{Δ 𝓓₀}` has dense domain in `L²(ℝ₊)`. -/
theorem dense_transportedMinimalOp_domain :
    Dense (transportedMinimalOp.domain : Set HalfLineL2) :=
  transportedMinimalOp_domain.symm ▸ dense_deltaTestSubmodule

/-- The minimal operator `T = D̄|_{Δ 𝓓₀}` is formally symmetric on `L²(ℝ₊)`. -/
theorem isFormalAdjoint_transportedMinimalOp :
    transportedMinimalOp.IsFormalAdjoint transportedMinimalOp :=
  isSelfAdjoint_dilationClosure.isFormalAdjoint.mono
    transportedMinimalOp_le_dilationClosure transportedMinimalOp_le_dilationClosure

/-- Formal BBM core operator `Δ̄⁻¹ T Δ̄` on `H̃_{η₀}` corresponding to `Δ⁻¹ D Δ` on `𝓓₀`. -/
def formalBbmCoreOp : BbmCompletion →ₗ.[ℂ] BbmCompletion :=
  LinearPMap.unitaryConj completedShiftDiff.symm transportedMinimalOp

/-- Definitional expansion of `formalBbmCoreOp`. -/
theorem formalBbmCoreOp_def :
    formalBbmCoreOp = LinearPMap.unitaryConj completedShiftDiff.symm transportedMinimalOp := (rfl)

/-- Domain membership criterion for `formalBbmCoreOp`. -/
@[simp] theorem mem_formalBbmCoreOp_domain_iff {Ψ : BbmCompletion} :
    Ψ ∈ formalBbmCoreOp.domain ↔ completedShiftDiff Ψ ∈ deltaTestSubmodule := by
  rw [formalBbmCoreOp_def, LinearPMap.mem_unitaryConj_domain_iff,
    LinearIsometryEquiv.symm_symm, transportedMinimalOp_domain]

/-- `formalBbmCoreOp` is restricted from `freeBbmRealization`. -/
theorem formalBbmCoreOp_le_freeBbmRealization : formalBbmCoreOp ≤ freeBbmRealization := by
  rw [formalBbmCoreOp_def, freeBbmRealization_def]
  exact LinearPMap.unitaryConj_le_unitaryConj transportedMinimalOp_le_dilationClosure

/-- `formalBbmCoreOp` is densely defined on `H̃_{η₀}`. -/
theorem dense_formalBbmCoreOp_domain : Dense (formalBbmCoreOp.domain : Set BbmCompletion) :=
  formalBbmCoreOp_def ▸ LinearPMap.dense_unitaryConj_domain _ _ dense_transportedMinimalOp_domain

/-- `formalBbmCoreOp` is formally symmetric on `H̃_{η₀}`. -/
theorem isFormalAdjoint_formalBbmCoreOp : formalBbmCoreOp.IsFormalAdjoint formalBbmCoreOp :=
  formalBbmCoreOp_def ▸ isFormalAdjoint_transportedMinimalOp.unitaryConj

end Papers.arxiv_2607_19067
