module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Runlong Yu, "Finite-Window Computational
   Anti-Phantom Theorems for Scale-Critical Navier-Stokes Defects", arXiv:2606.15456 (v1),
   https://arxiv.org/abs/2606.15456. Original paper copyright (c) 2026 Runlong Yu, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_15456.CleanSpaces

/-!
# Clean Computational Anti-Phantom Theorem and Finite-State Sector Cover

This module formalizes the kernel-free gap characterization, quantitative clean computational
anti-phantom inequality, and six-sector finite-state detector alternative from Runlong Yu,
*Finite-Window Computational Anti-Phantom Theorems for Scale-Critical Navier-Stokes Defects*
(`arXiv:2606.15456v1`), proved under standard Lean axioms.

In a nontrivial finite-dimensional clean quotient $\mathcal{Q}_\Lambda^{\mathrm{cl}} \neq \{0\}$
equipped with a gauge-compatible computational detector $\mathcal{M}_\Lambda^{\mathrm{comp}}$, we
prove that positivity of the anti-phantom gap $\mu_\Lambda^{\mathrm{comp}} > 0$ is equivalent to
the kernel-free condition modulo gauge, deduce the quantitative lower bound
$\mu_\Lambda^{\mathrm{comp}} \, \mathrm{dist}_{\mathrm{cl}}(d, \Gamma_\Lambda^{\mathrm{cl}}) \le
\mathcal{M}_\Lambda^{\mathrm{comp}}(d)$, resolve the detector into six ordered observation,
reproduction, and tax sectors $\mathfrak{S}_\Lambda$, prove the dominant-sector alternative and
normalized quotient sphere cover, and verify joint satisfiability on a concrete two-scale
six-component clean defect space with nontrivial pressure-mean gauge.

## Main declarations

- `Papers.«arxiv-2606.15456».IsKernelFreeDetector`: kernel-free detector condition modulo clean
  gauge directions.
- `Papers.«arxiv-2606.15456».antiphantomConst_pos_iff_isKernelFreeDetector`: equivalence between
  $\mu_\Lambda^{\mathrm{comp}} > 0$ and `IsKernelFreeDetector`.
- `Papers.«arxiv-2606.15456».clean_computational_antiphantom`,
  `Papers.«arxiv-2606.15456».antiphantomConst_mul_cleanQuotientDist_le`: quantitative clean
  finite-window computational anti-phantom theorem.
- `Papers.«arxiv-2606.15456».DetectorSector`, `Papers.«arxiv-2606.15456».obsChannelConst`,
  `Papers.«arxiv-2606.15456».norm_obs_le_obsChannelConst_mul_sum`,
  `Papers.«arxiv-2606.15456».sectorAmplitude`, `Papers.«arxiv-2606.15456».dominantSector`:
  six-sector detector set, observation channel norm resolution, sector amplitudes, and tie-broken
  dominant sector selection.
- `Papers.«arxiv-2606.15456».finite_state_detector_alternative`,
  `Papers.«arxiv-2606.15456».sectorSphereSet`,
  `Papers.«arxiv-2606.15456».cleanQuotientSphere_subset_iUnion_sectorSphereSet`,
  `Papers.«arxiv-2606.15456».cleanQuotientSphere_eq_iUnion_sectorSphereSet`: finite-state detector
  alternative and six-sector cover of $S_\Lambda^{\mathrm{cl}}$.
- `Papers.«arxiv-2606.15456».exists_nontrivial_sixComponent_cleanGap`: concrete two-scale
  six-component non-vacuity verification.

## Source correspondence

- `\label{sec:main-theorem}`, `\label{ass:kernel-free-computational-detector}`:
  `IsKernelFreeDetector`
- `\label{thm:kernel-free-characterization}`: `antiphantomConst_pos_iff_isKernelFreeDetector`
- `\label{thm:clean-computational-antiphantom}`: `clean_computational_antiphantom`,
  `antiphantomConst_pos_of_isKernelFree`, `antiphantomConst_mul_cleanQuotientDist_le`
- `\label{sec:finite-state-sector}`, `\label{def:detector-sector-set}`: `DetectorSector`,
  `card_detectorSector`, `detectorSector_lt_chain`
- `\label{lem:observation-channel-resolution}`: `obsChannelConst`,
  `norm_obs_le_obsChannelConst_mul_sum`, `exists_obsChannelConst`
- `\label{def:sector-detector-amplitudes}`: `sectorAmplitude`, `dominantSector`
- `\label{prop:finite-state-detector-alternative}`: `sectorAmplitude_dominantSector_ge`,
  `finite_state_detector_alternative`
- `\label{cor:sector-cover}`: `sectorSphereSet`,
  `cleanQuotientSphere_subset_iUnion_sectorSphereSet`,
  `cleanQuotientSphere_eq_iUnion_sectorSphereSet`
-/

public section

noncomputable section

namespace Papers.arxiv_2606_15456

/-! ### Clean computational anti-phantom theorems -/

section MainTheorem

variable {Λ : Finset ℤ} {D : ℤ → Type*}
  [∀ k, NormedAddCommGroup (D k)] [∀ k, NormedSpace ℝ (D k)]
  {Dcl Yobs : Type*} [NormedAddCommGroup Dcl] [NormedSpace ℝ Dcl]
  [NormedAddCommGroup Yobs] [NormedSpace ℝ Yobs] {Kcl : Submodule ℝ Dcl}

/-- The clean computational detector is kernel-free modulo gauge if every constrained defect
`d : ↥Kcl` with zero observation, zero reproduction residual, and zero tax lies in `Γcl`. -/
def IsKernelFreeDetector (Γcl : Submodule ℝ ↥Kcl) (coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k)
    (Ocl : ↥Kcl →ₗ[ℝ] Yobs) (Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1)) (tax : CleanTaxFunctional ↥Kcl) :
    Prop :=
  ∀ d : ↥Kcl, Ocl d = 0 → cleanRepResidual coordEquiv Rcl d = 0 → tax d = 0 → d ∈ Γcl

/-- Unfolding identity for `IsKernelFreeDetector`. -/
theorem isKernelFreeDetector_def (Γcl : Submodule ℝ ↥Kcl) (coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k)
    (Ocl : ↥Kcl →ₗ[ℝ] Yobs) (Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1)) (tax : CleanTaxFunctional ↥Kcl) :
    IsKernelFreeDetector Γcl coordEquiv Ocl Rcl tax =
      (∀ d : ↥Kcl, Ocl d = 0 → cleanRepResidual coordEquiv Rcl d = 0 →
        tax d = 0 → d ∈ Γcl) := by rfl

@[simp, grind =]
theorem isKernelFreeDetector_iff {Γcl : Submodule ℝ ↥Kcl} {coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k}
    {Ocl : ↥Kcl →ₗ[ℝ] Yobs} {Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1)} {tax : CleanTaxFunctional ↥Kcl} :
    IsKernelFreeDetector Γcl coordEquiv Ocl Rcl tax ↔
      ∀ d : ↥Kcl, Ocl d = 0 → cleanRepResidual coordEquiv Rcl d = 0 →
        tax d = 0 → d ∈ Γcl := by rfl

/-- Kernel-free characterization of the computational gap: in the nontrivial finite-dimensional
quotient regime $\mathcal{Q}_\Lambda^{\mathrm{cl}} \neq \{0\}$ with $C_R > 0$, $C_T > 0$, and a
gauge-compatible detector, $\mu_\Lambda^{\mathrm{comp}} > 0$ if and only if the detector is
kernel-free modulo gauge. -/
theorem antiphantomConst_pos_iff_isKernelFreeDetector [FiniteDimensional ℝ Dcl]
    {Γcl : Submodule ℝ ↥Kcl} [Nontrivial (↥Kcl ⧸ Γcl)]
    {coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k} {Ocl : ↥Kcl →ₗ[ℝ] Yobs}
    {Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1)} {tax : CleanTaxFunctional ↥Kcl} {CR CT : ℝ}
    (hCR : 0 < CR) (hCT : 0 < CT)
    (hcompat : IsGaugeCompatibleDetector Γcl coordEquiv Ocl Rcl tax) :
    0 < antiphantomConst coordEquiv Ocl Rcl tax CR CT hcompat ↔
      IsKernelFreeDetector Γcl coordEquiv Ocl Rcl tax := by
  constructor
  · intro hμ d hO hR hT
    by_contra hd
    have hpos : 0 < cleanQuotientDist Γcl d := cleanQuotientDist_pos_iff.mpr hd
    let q : ↥Kcl ⧸ Γcl := (cleanQuotientDist Γcl d)⁻¹ • Submodule.Quotient.mk d
    have hq_mem : q ∈ cleanQuotientSphere Kcl Γcl := by
      dsimp only [q]
      rw [mem_cleanQuotientSphere_iff, ← Submodule.Quotient.mk_smul,
        ← cleanQuotientDist_eq_quotient_norm]
      exact cleanQuotientDist_inv_smul_eq_one hpos
    have hle := antiphantomConst_le_of_mem_sphere hCR.le hCT.le hcompat hq_mem
    have hq_zero : quotientCompDetector coordEquiv Ocl Rcl tax CR CT hcompat q = 0 := by
      dsimp only [q]
      rw [quotientCompDetector_smul, quotientCompDetector_mk, compDetectorSize_def,
        hO, norm_zero, hR, hT]
      ring
    linarith
  · intro hkf
    obtain ⟨q₀, hq₀_mem, hq₀_min⟩ :=
      (isCompact_cleanQuotientSphere Kcl Γcl).exists_isMinOn cleanQuotientSphere_nonempty
        (continuous_quotientCompDetector coordEquiv Ocl Rcl tax CR CT hcompat).continuousOn
    have h_eq : antiphantomConst coordEquiv Ocl Rcl tax CR CT hcompat =
        quotientCompDetector coordEquiv Ocl Rcl tax CR CT hcompat q₀ := by
      refine le_antisymm
        (antiphantomConst_le_of_mem_sphere hCR.le hCT.le hcompat hq₀_mem) ?_
      rw [antiphantomConst_def]
      refine le_csInf (cleanQuotientSphere_nonempty.image _) ?_
      rintro _ ⟨q, hq, rfl⟩; exact hq₀_min hq
    rw [h_eq]
    obtain ⟨d₀, rfl⟩ := Submodule.Quotient.mk_surjective Γcl q₀
    rw [quotientCompDetector_mk]
    refine lt_of_le_of_ne (compDetectorSize_nonneg coordEquiv Ocl Rcl tax hCR.le hCT.le d₀) ?_
    intro hzero
    obtain ⟨hO, hR, hT⟩ := (compDetectorSize_eq_zero_iff hCR hCT).mp hzero.symm
    have hnorm0 : ‖(Submodule.Quotient.mk d₀ : ↥Kcl ⧸ Γcl)‖ = 0 := by
      rw [(Submodule.Quotient.mk_eq_zero Γcl).mpr (hkf d₀ hO hR hT), norm_zero]
    have hnorm1 : ‖(Submodule.Quotient.mk d₀ : ↥Kcl ⧸ Γcl)‖ = 1 :=
      mem_cleanQuotientSphere_iff.mp hq₀_mem
    linarith

/-- Positivity of $\mu_\Lambda^{\mathrm{comp}} > 0$ under quotient nontriviality, $C_R > 0$,
$C_T > 0$, gauge compatibility, and the kernel-free condition. -/
theorem antiphantomConst_pos_of_isKernelFree [FiniteDimensional ℝ Dcl]
    {Γcl : Submodule ℝ ↥Kcl} [Nontrivial (↥Kcl ⧸ Γcl)]
    {coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k} {Ocl : ↥Kcl →ₗ[ℝ] Yobs}
    {Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1)} {tax : CleanTaxFunctional ↥Kcl} {CR CT : ℝ}
    (hCR : 0 < CR) (hCT : 0 < CT)
    (hcompat : IsGaugeCompatibleDetector Γcl coordEquiv Ocl Rcl tax)
    (hkf : IsKernelFreeDetector Γcl coordEquiv Ocl Rcl tax) :
    0 < antiphantomConst coordEquiv Ocl Rcl tax CR CT hcompat :=
  (antiphantomConst_pos_iff_isKernelFreeDetector hCR hCT hcompat).mpr hkf

/-- Quantitative lower bound controlling $\mu_\Lambda^{\mathrm{comp}} \,
\mathrm{dist}_{\mathrm{cl}}(d, \Gamma_\Lambda^{\mathrm{cl}})$ by
$\mathcal{M}_\Lambda^{\mathrm{comp}}(d)$ for every constrained clean defect `d : ↥Kcl`. -/
theorem antiphantomConst_mul_cleanQuotientDist_le {Γcl : Submodule ℝ ↥Kcl}
    {coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k} {Ocl : ↥Kcl →ₗ[ℝ] Yobs}
    {Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1)} {tax : CleanTaxFunctional ↥Kcl} {CR CT : ℝ}
    (hCR : 0 ≤ CR) (hCT : 0 ≤ CT)
    (hcompat : IsGaugeCompatibleDetector Γcl coordEquiv Ocl Rcl tax) (d : ↥Kcl) :
    antiphantomConst coordEquiv Ocl Rcl tax CR CT hcompat * cleanQuotientDist Γcl d ≤
      compDetectorSize coordEquiv Ocl Rcl tax CR CT d := by
  rcases eq_or_lt_of_le (cleanQuotientDist_nonneg Γcl d) with hdist0 | hdist_pos
  · rw [← hdist0, mul_zero]; exact compDetectorSize_nonneg coordEquiv Ocl Rcl tax hCR hCT d
  · let q : ↥Kcl ⧸ Γcl := (cleanQuotientDist Γcl d)⁻¹ • Submodule.Quotient.mk d
    have hq_mem : q ∈ cleanQuotientSphere Kcl Γcl := by
      dsimp only [q]
      rw [mem_cleanQuotientSphere_iff, ← Submodule.Quotient.mk_smul,
        ← cleanQuotientDist_eq_quotient_norm]
      exact cleanQuotientDist_inv_smul_eq_one hdist_pos
    have hle := antiphantomConst_le_of_mem_sphere hCR hCT hcompat hq_mem
    have hq_val : quotientCompDetector coordEquiv Ocl Rcl tax CR CT hcompat q =
        (cleanQuotientDist Γcl d)⁻¹ * compDetectorSize coordEquiv Ocl Rcl tax CR CT d := by
      dsimp only [q]
      rw [quotientCompDetector_smul, quotientCompDetector_mk, abs_of_pos (inv_pos.mpr hdist_pos)]
    rw [hq_val] at hle
    have hmul := mul_le_mul_of_nonneg_right hle hdist_pos.le
    rwa [mul_right_comm, inv_mul_cancel₀ hdist_pos.ne', one_mul] at hmul

/-- Clean finite-window computational anti-phantom theorem: in a nontrivial finite-dimensional clean
quotient with $C_R > 0$, $C_T > 0$, gauge compatibility, and a kernel-free detector modulo gauge,
the gap constant satisfies $\mu_\Lambda^{\mathrm{comp}} > 0$ and every constrained clean defect
$d \in \mathcal{K}_\Lambda^{\mathrm{cl}}$ obeys
$\mu_\Lambda^{\mathrm{comp}} \, \mathrm{dist}_{\mathrm{cl}}(d, \Gamma_\Lambda^{\mathrm{cl}}) \le
\|O_\Lambda^{\mathrm{cl}} d\| + C_R \, \mathrm{Rep}_\Lambda^{\mathrm{cl}}(d) +
C_T \, \mathrm{Tax}_\Lambda^{\mathrm{cl}}(d)$. -/
theorem clean_computational_antiphantom [FiniteDimensional ℝ Dcl]
    {Γcl : Submodule ℝ ↥Kcl} [Nontrivial (↥Kcl ⧸ Γcl)]
    {coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k} {Ocl : ↥Kcl →ₗ[ℝ] Yobs}
    {Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1)} {tax : CleanTaxFunctional ↥Kcl} {CR CT : ℝ}
    (hCR : 0 < CR) (hCT : 0 < CT)
    (hcompat : IsGaugeCompatibleDetector Γcl coordEquiv Ocl Rcl tax)
    (hkf : IsKernelFreeDetector Γcl coordEquiv Ocl Rcl tax) :
    0 < antiphantomConst coordEquiv Ocl Rcl tax CR CT hcompat ∧
      ∀ d : ↥Kcl,
        antiphantomConst coordEquiv Ocl Rcl tax CR CT hcompat * cleanQuotientDist Γcl d ≤
          ‖Ocl d‖ + CR * cleanRepResidual coordEquiv Rcl d + CT * tax d :=
  ⟨antiphantomConst_pos_of_isKernelFree hCR hCT hcompat hkf, fun d ↦ by
    rw [← compDetectorSize_def]
    exact antiphantomConst_mul_cleanQuotientDist_le hCR.le hCT.le hcompat d⟩

end MainTheorem

/-! ### Finite-state sector interpretation -/

/-- Six-element finite detector-sector type
$\mathfrak{S}_\Lambda = \{\mathsf{P}, \mathsf{F}, \mathsf{E}, \mathsf{T}, \mathsf{R},
\mathsf{Tax}\}$ representing pressure observation, flux observation, energy/dissipation
observation, trace observation, reproduction failure, and tax. -/
inductive DetectorSector : Type
  /-- Active pressure observation sector $\mathsf{P}$. -/
  | pressure
  /-- Interscale flux observation sector $\mathsf{F}$. -/
  | flux
  /-- Energy or dissipation observation sector $\mathsf{E}$. -/
  | energy
  /-- Trace or adjoint-trace observation sector $\mathsf{T}$. -/
  | trace
  /-- Adjacent-scale reproduction residual sector $\mathsf{R}$. -/
  | reproduction
  /-- Tax or ledger-slack sector $\mathsf{Tax}$. -/
  | tax
  deriving DecidableEq

namespace DetectorSector

/-- Order-determining equivalence between `DetectorSector` and `Fin 6` realizing the tie-breaking
order $\mathsf{P} \prec \mathsf{F} \prec \mathsf{E} \prec \mathsf{T} \prec \mathsf{R} \prec
\mathsf{Tax}$. -/
def equivFin6 : DetectorSector ≃ Fin 6 where
  toFun
    | .pressure => 0
    | .flux => 1
    | .energy => 2
    | .trace => 3
    | .reproduction => 4
    | .tax => 5
  invFun i :=
    match i.1 with
    | 0 => .pressure
    | 1 => .flux
    | 2 => .energy
    | 3 => .trace
    | 4 => .reproduction
    | _ => .tax
  left_inv σ := by cases σ <;> rfl
  right_inv
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => rfl
    | ⟨n + 6, hn⟩ => absurd hn (by omega)

/-- Finite enumeration instance for `DetectorSector`. -/
instance instFintype : Fintype DetectorSector := Fintype.ofEquiv (Fin 6) equivFin6.symm

/-- Linear order on `DetectorSector` given by
`pressure < flux < energy < trace < reproduction < tax`. -/
instance instLinearOrder : LinearOrder DetectorSector :=
  LinearOrder.lift' equivFin6 equivFin6.injective

/-- Inhabited instance on `DetectorSector` defaulting to `pressure`. -/
instance instInhabited : Inhabited DetectorSector := ⟨.pressure⟩

end DetectorSector

/-- Strict tie-breaking chain `pressure < flux < energy < trace < reproduction < tax` on
`DetectorSector`. -/
theorem detectorSector_lt_chain :
    DetectorSector.pressure < DetectorSector.flux ∧
      DetectorSector.flux < DetectorSector.energy ∧
      DetectorSector.energy < DetectorSector.trace ∧
      DetectorSector.trace < DetectorSector.reproduction ∧
      DetectorSector.reproduction < DetectorSector.tax := by decide

/-- The detector-sector set `DetectorSector` has exactly `6` elements. -/
@[simp]
theorem card_detectorSector : Fintype.card DetectorSector = 6 := by
  rw [Fintype.card_congr DetectorSector.equivFin6, Fintype.card_fin]

private lemma sum_detectorSector (f : DetectorSector → ℝ) :
    (∑ σ : DetectorSector, f σ) =
      f .pressure + f .flux + f .energy + f .trace + f .reproduction + f .tax := by
  rw [← DetectorSector.equivFin6.symm.sum_comp, Fin.sum_univ_six]; rfl

section SectorResolution

variable {Λ : Finset ℤ} {D : ℤ → Type*}
  [∀ k, NormedAddCommGroup (D k)] [∀ k, NormedSpace ℝ (D k)]
  {Dcl YP YF YE YT Yobs : Type*}
  [NormedAddCommGroup Dcl] [NormedSpace ℝ Dcl]
  [NormedAddCommGroup YP] [NormedSpace ℝ YP] [FiniteDimensional ℝ YP]
  [NormedAddCommGroup YF] [NormedSpace ℝ YF] [FiniteDimensional ℝ YF]
  [NormedAddCommGroup YE] [NormedSpace ℝ YE] [FiniteDimensional ℝ YE]
  [NormedAddCommGroup YT] [NormedSpace ℝ YT] [FiniteDimensional ℝ YT]
  [NormedAddCommGroup Yobs] [NormedSpace ℝ Yobs] {Kcl : Submodule ℝ Dcl}

/-- Positive finite-dimensional norm-comparison constant $A_{\mathrm{obs}, \Lambda} > 0$ bounding
the ambient observation norm on `Yobs` by the sum of the four observation channel norms. -/
def obsChannelConst (obsEquiv : Yobs ≃ₗ[ℝ] YP × YF × YE × YT) : ℝ :=
  max ‖obsEquiv.symm.toLinearMap.toContinuousLinearMap‖ 1

/-- Unfolding identity for `obsChannelConst`. -/
theorem obsChannelConst_def (obsEquiv : Yobs ≃ₗ[ℝ] YP × YF × YE × YT) :
    obsChannelConst obsEquiv = max ‖obsEquiv.symm.toLinearMap.toContinuousLinearMap‖ 1 := by rfl

/-- Strict positivity of `obsChannelConst obsEquiv`. -/
theorem obsChannelConst_pos (obsEquiv : Yobs ≃ₗ[ℝ] YP × YF × YE × YT) :
    0 < obsChannelConst obsEquiv := zero_lt_one.trans_le (le_max_right _ _)

/-- Observation norm resolved by channels: for every constrained clean defect `d : ↥Kcl`,
$\|O_\Lambda^{\mathrm{cl}} d\| \le A_{\mathrm{obs}, \Lambda}
(\|O_\Lambda^P d\| + \|O_\Lambda^F d\| + \|O_\Lambda^E d\| + \|O_\Lambda^T d\|)$. -/
theorem norm_obs_le_obsChannelConst_mul_sum (obsEquiv : Yobs ≃ₗ[ℝ] YP × YF × YE × YT)
    (Ocl : ↥Kcl →ₗ[ℝ] Yobs) (d : ↥Kcl) :
    ‖Ocl d‖ ≤ obsChannelConst obsEquiv *
      (‖obsP obsEquiv Ocl d‖ + ‖obsF obsEquiv Ocl d‖ +
        ‖obsE obsEquiv Ocl d‖ + ‖obsT obsEquiv Ocl d‖) := by
  let L : (YP × YF × YE × YT) →L[ℝ] Yobs := obsEquiv.symm.toLinearMap.toContinuousLinearMap
  have hsymm : L (obsEquiv (Ocl d)) = Ocl d := obsEquiv.symm_apply_apply (Ocl d)
  have h1 : ‖Ocl d‖ ≤ ‖L‖ * ‖obsEquiv (Ocl d)‖ :=
    (congrArg norm hsymm).symm.trans_le (L.le_opNorm (obsEquiv (Ocl d)))
  have h2 : ‖L‖ ≤ obsChannelConst obsEquiv := le_max_left _ _
  have hprod : ‖obsEquiv (Ocl d)‖ ≤
      ‖obsP obsEquiv Ocl d‖ + ‖obsF obsEquiv Ocl d‖ +
        ‖obsE obsEquiv Ocl d‖ + ‖obsT obsEquiv Ocl d‖ := by
    rw [obsEquiv_apply_eq, Prod.norm_mk, Prod.norm_mk, Prod.norm_mk]
    have hp := norm_nonneg (obsP obsEquiv Ocl d)
    have hf := norm_nonneg (obsF obsEquiv Ocl d)
    have he := norm_nonneg (obsE obsEquiv Ocl d)
    have ht := norm_nonneg (obsT obsEquiv Ocl d)
    exact max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (by linarith)))
  exact h1.trans ((mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left hprod (obsChannelConst_pos obsEquiv).le))

/-- Existence form of observation channel resolution on finite-dimensional observation spaces. -/
theorem exists_obsChannelConst (obsEquiv : Yobs ≃ₗ[ℝ] YP × YF × YE × YT)
    (Ocl : ↥Kcl →ₗ[ℝ] Yobs) :
    ∃ A > 0, ∀ d : ↥Kcl,
      ‖Ocl d‖ ≤ A * (‖obsP obsEquiv Ocl d‖ + ‖obsF obsEquiv Ocl d‖ +
        ‖obsE obsEquiv Ocl d‖ + ‖obsT obsEquiv Ocl d‖) :=
  ⟨obsChannelConst obsEquiv, obsChannelConst_pos obsEquiv,
    norm_obs_le_obsChannelConst_mul_sum obsEquiv Ocl⟩

/-- Sector detector amplitude $D_\sigma(d)$ associated with a sector
$\sigma \in \mathfrak{S}_\Lambda$ and a constrained clean defect
$d \in \mathcal{K}_\Lambda^{\mathrm{cl}}$. -/
def sectorAmplitude (coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k)
    (obsEquiv : Yobs ≃ₗ[ℝ] YP × YF × YE × YT) (Ocl : ↥Kcl →ₗ[ℝ] Yobs)
    (Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1)) (tax : CleanTaxFunctional ↥Kcl) (CR CT : ℝ)
    (σ : DetectorSector) (d : ↥Kcl) : ℝ :=
  match σ with
  | .pressure => obsChannelConst obsEquiv * ‖obsP obsEquiv Ocl d‖
  | .flux => obsChannelConst obsEquiv * ‖obsF obsEquiv Ocl d‖
  | .energy => obsChannelConst obsEquiv * ‖obsE obsEquiv Ocl d‖
  | .trace => obsChannelConst obsEquiv * ‖obsT obsEquiv Ocl d‖
  | .reproduction => CR * cleanRepResidual coordEquiv Rcl d
  | .tax => CT * tax d

@[simp, grind =]
theorem sectorAmplitude_pressure (coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k)
    (obsEquiv : Yobs ≃ₗ[ℝ] YP × YF × YE × YT) (Ocl : ↥Kcl →ₗ[ℝ] Yobs)
    (Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1)) (tax : CleanTaxFunctional ↥Kcl) (CR CT : ℝ) (d : ↥Kcl) :
    sectorAmplitude coordEquiv obsEquiv Ocl Rcl tax CR CT .pressure d =
      obsChannelConst obsEquiv * ‖obsP obsEquiv Ocl d‖ := by rfl

@[simp, grind =]
theorem sectorAmplitude_flux (coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k)
    (obsEquiv : Yobs ≃ₗ[ℝ] YP × YF × YE × YT) (Ocl : ↥Kcl →ₗ[ℝ] Yobs)
    (Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1)) (tax : CleanTaxFunctional ↥Kcl) (CR CT : ℝ) (d : ↥Kcl) :
    sectorAmplitude coordEquiv obsEquiv Ocl Rcl tax CR CT .flux d =
      obsChannelConst obsEquiv * ‖obsF obsEquiv Ocl d‖ := by rfl

@[simp, grind =]
theorem sectorAmplitude_energy (coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k)
    (obsEquiv : Yobs ≃ₗ[ℝ] YP × YF × YE × YT) (Ocl : ↥Kcl →ₗ[ℝ] Yobs)
    (Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1)) (tax : CleanTaxFunctional ↥Kcl) (CR CT : ℝ) (d : ↥Kcl) :
    sectorAmplitude coordEquiv obsEquiv Ocl Rcl tax CR CT .energy d =
      obsChannelConst obsEquiv * ‖obsE obsEquiv Ocl d‖ := by rfl

@[simp, grind =]
theorem sectorAmplitude_trace (coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k)
    (obsEquiv : Yobs ≃ₗ[ℝ] YP × YF × YE × YT) (Ocl : ↥Kcl →ₗ[ℝ] Yobs)
    (Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1)) (tax : CleanTaxFunctional ↥Kcl) (CR CT : ℝ) (d : ↥Kcl) :
    sectorAmplitude coordEquiv obsEquiv Ocl Rcl tax CR CT .trace d =
      obsChannelConst obsEquiv * ‖obsT obsEquiv Ocl d‖ := by rfl

@[simp, grind =]
theorem sectorAmplitude_reproduction (coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k)
    (obsEquiv : Yobs ≃ₗ[ℝ] YP × YF × YE × YT) (Ocl : ↥Kcl →ₗ[ℝ] Yobs)
    (Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1)) (tax : CleanTaxFunctional ↥Kcl) (CR CT : ℝ) (d : ↥Kcl) :
    sectorAmplitude coordEquiv obsEquiv Ocl Rcl tax CR CT .reproduction d =
      CR * cleanRepResidual coordEquiv Rcl d := by rfl

@[simp, grind =]
theorem sectorAmplitude_tax (coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k)
    (obsEquiv : Yobs ≃ₗ[ℝ] YP × YF × YE × YT) (Ocl : ↥Kcl →ₗ[ℝ] Yobs)
    (Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1)) (tax : CleanTaxFunctional ↥Kcl) (CR CT : ℝ) (d : ↥Kcl) :
    sectorAmplitude coordEquiv obsEquiv Ocl Rcl tax CR CT .tax d = CT * tax d := by rfl

/-- Upper bound $\mathcal{M}_\Lambda^{\mathrm{comp}}(d) \le \sum_{\sigma \in \mathfrak{S}_\Lambda}
D_\sigma(d)$ resolving the computational detector into the six sector amplitudes. -/
theorem compDetectorSize_le_sum_sectorAmplitude (coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k)
    (obsEquiv : Yobs ≃ₗ[ℝ] YP × YF × YE × YT) (Ocl : ↥Kcl →ₗ[ℝ] Yobs)
    (Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1)) (tax : CleanTaxFunctional ↥Kcl) (CR CT : ℝ) (d : ↥Kcl) :
    compDetectorSize coordEquiv Ocl Rcl tax CR CT d ≤
      ∑ σ : DetectorSector, sectorAmplitude coordEquiv obsEquiv Ocl Rcl tax CR CT σ d := by
  rw [sum_detectorSector, compDetectorSize_def]
  have hobs := norm_obs_le_obsChannelConst_mul_sum obsEquiv Ocl d
  simp only [sectorAmplitude_pressure, sectorAmplitude_flux, sectorAmplitude_energy,
    sectorAmplitude_trace, sectorAmplitude_reproduction, sectorAmplitude_tax]
  linarith

/-- Dominant sector $\mathrm{Sector}_\Lambda(d) \in \mathfrak{S}_\Lambda$, defined as the minimum
sector in the fixed order $\mathsf{P} \prec \mathsf{F} \prec \mathsf{E} \prec \mathsf{T} \prec
\mathsf{R} \prec \mathsf{Tax}$ attaining $\max_{\sigma \in \mathfrak{S}_\Lambda} D_\sigma(d)$. -/
def dominantSector (coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k)
    (obsEquiv : Yobs ≃ₗ[ℝ] YP × YF × YE × YT) (Ocl : ↥Kcl →ₗ[ℝ] Yobs)
    (Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1)) (tax : CleanTaxFunctional ↥Kcl) (CR CT : ℝ)
    (d : ↥Kcl) : DetectorSector := by
  classical
  let f := fun σ ↦ sectorAmplitude coordEquiv obsEquiv Ocl Rcl tax CR CT σ d
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty f
  have hne : (Finset.univ.filter fun σ : DetectorSector ↦ f σ = M).Nonempty := by
    obtain ⟨σ, hσ, hM⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
    exact ⟨σ, Finset.mem_filter.mpr ⟨hσ, hM.symm⟩⟩
  exact (Finset.univ.filter fun σ : DetectorSector ↦ f σ = M).min' hne

/-- The dominant sector `dominantSector ... d` maximizes `sectorAmplitude` over all six sectors. -/
theorem sectorAmplitude_le_dominantSector (coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k)
    (obsEquiv : Yobs ≃ₗ[ℝ] YP × YF × YE × YT) (Ocl : ↥Kcl →ₗ[ℝ] Yobs)
    (Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1)) (tax : CleanTaxFunctional ↥Kcl) (CR CT : ℝ)
    (σ : DetectorSector) (d : ↥Kcl) :
    sectorAmplitude coordEquiv obsEquiv Ocl Rcl tax CR CT σ d ≤
      sectorAmplitude coordEquiv obsEquiv Ocl Rcl tax CR CT
        (dominantSector coordEquiv obsEquiv Ocl Rcl tax CR CT d) d := by
  classical
  let f := fun τ ↦ sectorAmplitude coordEquiv obsEquiv Ocl Rcl tax CR CT τ d
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty f
  have hmem : dominantSector coordEquiv obsEquiv Ocl Rcl tax CR CT d ∈
      Finset.univ.filter (fun τ : DetectorSector ↦ f τ = M) := by
    unfold dominantSector; exact Finset.min'_mem _ _
  change f σ ≤ f (dominantSector coordEquiv obsEquiv Ocl Rcl tax CR CT d)
  rw [(Finset.mem_filter.mp hmem).2]; exact Finset.le_sup' f (Finset.mem_univ σ)

/-- Tie-breaking minimality: `dominantSector ... d` is less than or equal to every sector `σ` that
attains the maximum of `sectorAmplitude` at `d`. -/
theorem dominantSector_le_of_forall_le (coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k)
    (obsEquiv : Yobs ≃ₗ[ℝ] YP × YF × YE × YT) (Ocl : ↥Kcl →ₗ[ℝ] Yobs)
    (Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1)) (tax : CleanTaxFunctional ↥Kcl) (CR CT : ℝ)
    {σ : DetectorSector} {d : ↥Kcl}
    (hmax : ∀ τ : DetectorSector,
      sectorAmplitude coordEquiv obsEquiv Ocl Rcl tax CR CT τ d ≤
        sectorAmplitude coordEquiv obsEquiv Ocl Rcl tax CR CT σ d) :
    dominantSector coordEquiv obsEquiv Ocl Rcl tax CR CT d ≤ σ := by
  classical
  let f := fun τ ↦ sectorAmplitude coordEquiv obsEquiv Ocl Rcl tax CR CT τ d
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty f
  have hσM : f σ = M :=
    le_antisymm (Finset.le_sup' f (Finset.mem_univ σ))
      (Finset.sup'_le Finset.univ_nonempty f fun τ _ ↦ hmax τ)
  unfold dominantSector
  exact Finset.min'_le _ σ (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hσM⟩)

/-- Unconditional dominant-sector lower bound: for every constrained clean defect `d : ↥Kcl`,
the dominant sector amplitude controls at least one sixth of the computational anti-phantom
lower bound. -/
theorem sectorAmplitude_dominantSector_ge {Γcl : Submodule ℝ ↥Kcl}
    {coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k} {obsEquiv : Yobs ≃ₗ[ℝ] YP × YF × YE × YT}
    {Ocl : ↥Kcl →ₗ[ℝ] Yobs} {Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1)} {tax : CleanTaxFunctional ↥Kcl}
    {CR CT : ℝ} (hCR : 0 ≤ CR) (hCT : 0 ≤ CT)
    (hcompat : IsGaugeCompatibleDetector Γcl coordEquiv Ocl Rcl tax) (d : ↥Kcl) :
    (antiphantomConst coordEquiv Ocl Rcl tax CR CT hcompat / 6) * cleanQuotientDist Γcl d ≤
      sectorAmplitude coordEquiv obsEquiv Ocl Rcl tax CR CT
        (dominantSector coordEquiv obsEquiv Ocl Rcl tax CR CT d) d := by
  have h1 := antiphantomConst_mul_cleanQuotientDist_le hCR hCT hcompat d
  have h2 := compDetectorSize_le_sum_sectorAmplitude coordEquiv obsEquiv Ocl Rcl tax CR CT d
  have h3 : (∑ σ : DetectorSector, sectorAmplitude coordEquiv obsEquiv Ocl Rcl tax CR CT σ d) ≤
      ∑ _σ : DetectorSector, sectorAmplitude coordEquiv obsEquiv Ocl Rcl tax CR CT
        (dominantSector coordEquiv obsEquiv Ocl Rcl tax CR CT d) d :=
    Finset.sum_le_sum fun σ _ ↦
      sectorAmplitude_le_dominantSector coordEquiv obsEquiv Ocl Rcl tax CR CT σ d
  rw [Finset.sum_const, Finset.card_univ, card_detectorSector, nsmul_eq_mul, Nat.cast_ofNat] at h3
  linarith

/-- Finite-state detector alternative: in a nontrivial finite-dimensional clean quotient with
$C_R > 0$, $C_T > 0$, gauge compatibility, and a kernel-free detector modulo gauge, every non-gauge
defect $d \in \mathcal{K}_\Lambda^{\mathrm{cl}}$ with
$\mathrm{dist}_{\mathrm{cl}}(d, \Gamma_\Lambda^{\mathrm{cl}}) > 0$ satisfies
$D_{\mathrm{Sector}_\Lambda(d)}(d) \ge \frac{\mu_\Lambda^{\mathrm{comp}}}{6} \,
\mathrm{dist}_{\mathrm{cl}}(d, \Gamma_\Lambda^{\mathrm{cl}}) > 0$. -/
theorem finite_state_detector_alternative [FiniteDimensional ℝ Dcl]
    {Γcl : Submodule ℝ ↥Kcl} [Nontrivial (↥Kcl ⧸ Γcl)]
    {coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k} {obsEquiv : Yobs ≃ₗ[ℝ] YP × YF × YE × YT}
    {Ocl : ↥Kcl →ₗ[ℝ] Yobs} {Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1)} {tax : CleanTaxFunctional ↥Kcl}
    {CR CT : ℝ} (hCR : 0 < CR) (hCT : 0 < CT)
    (hcompat : IsGaugeCompatibleDetector Γcl coordEquiv Ocl Rcl tax)
    (hkf : IsKernelFreeDetector Γcl coordEquiv Ocl Rcl tax)
    {d : ↥Kcl} (hd : 0 < cleanQuotientDist Γcl d) :
    (antiphantomConst coordEquiv Ocl Rcl tax CR CT hcompat / 6) * cleanQuotientDist Γcl d ≤
        sectorAmplitude coordEquiv obsEquiv Ocl Rcl tax CR CT
          (dominantSector coordEquiv obsEquiv Ocl Rcl tax CR CT d) d ∧
      0 < sectorAmplitude coordEquiv obsEquiv Ocl Rcl tax CR CT
        (dominantSector coordEquiv obsEquiv Ocl Rcl tax CR CT d) d := by
  have hge := sectorAmplitude_dominantSector_ge (obsEquiv := obsEquiv) hCR.le hCT.le hcompat d
  have hμ := antiphantomConst_pos_of_isKernelFree hCR hCT hcompat hkf
  have hpos : 0 < (antiphantomConst coordEquiv Ocl Rcl tax CR CT hcompat / 6) *
      cleanQuotientDist Γcl d :=
    mul_pos (div_pos hμ (by norm_num)) hd
  exact ⟨hge, hpos.trans_le hge⟩

/-- Sector cover subset $\mathcal{S}_\sigma \subset S_\Lambda^{\mathrm{cl}}$ consisting of unit
quotient classes admitting a unit-distance representative $d \in \mathcal{K}_\Lambda^{\mathrm{cl}}$
with $D_\sigma(d) \ge \mu_\Lambda^{\mathrm{comp}} / 6$. -/
def sectorSphereSet {Γcl : Submodule ℝ ↥Kcl} (coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k)
    (obsEquiv : Yobs ≃ₗ[ℝ] YP × YF × YE × YT) (Ocl : ↥Kcl →ₗ[ℝ] Yobs)
    (Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1)) (tax : CleanTaxFunctional ↥Kcl) (CR CT : ℝ)
    (hcompat : IsGaugeCompatibleDetector Γcl coordEquiv Ocl Rcl tax)
    (σ : DetectorSector) : Set (↥Kcl ⧸ Γcl) :=
  {q ∈ cleanQuotientSphere Kcl Γcl | ∃ d : ↥Kcl, Submodule.Quotient.mk d = q ∧
    cleanQuotientDist Γcl d = 1 ∧
    antiphantomConst coordEquiv Ocl Rcl tax CR CT hcompat / 6 ≤
      sectorAmplitude coordEquiv obsEquiv Ocl Rcl tax CR CT σ d}

/-- Unfolding identity for `sectorSphereSet`. -/
theorem sectorSphereSet_def {Γcl : Submodule ℝ ↥Kcl} (coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k)
    (obsEquiv : Yobs ≃ₗ[ℝ] YP × YF × YE × YT) (Ocl : ↥Kcl →ₗ[ℝ] Yobs)
    (Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1)) (tax : CleanTaxFunctional ↥Kcl) (CR CT : ℝ)
    (hcompat : IsGaugeCompatibleDetector Γcl coordEquiv Ocl Rcl tax) (σ : DetectorSector) :
    sectorSphereSet coordEquiv obsEquiv Ocl Rcl tax CR CT hcompat σ =
      {q ∈ cleanQuotientSphere Kcl Γcl | ∃ d : ↥Kcl, Submodule.Quotient.mk d = q ∧
        cleanQuotientDist Γcl d = 1 ∧
        antiphantomConst coordEquiv Ocl Rcl tax CR CT hcompat / 6 ≤
          sectorAmplitude coordEquiv obsEquiv Ocl Rcl tax CR CT σ d} := by rfl

/-- Every sector set `sectorSphereSet ... σ` is contained in `cleanQuotientSphere Kcl Γcl`. -/
theorem sectorSphereSet_subset_cleanQuotientSphere {Γcl : Submodule ℝ ↥Kcl}
    (coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k) (obsEquiv : Yobs ≃ₗ[ℝ] YP × YF × YE × YT)
    (Ocl : ↥Kcl →ₗ[ℝ] Yobs) (Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1)) (tax : CleanTaxFunctional ↥Kcl)
    (CR CT : ℝ) (hcompat : IsGaugeCompatibleDetector Γcl coordEquiv Ocl Rcl tax)
    (σ : DetectorSector) :
    sectorSphereSet coordEquiv obsEquiv Ocl Rcl tax CR CT hcompat σ ⊆
      cleanQuotientSphere Kcl Γcl :=
  fun _ hq ↦ hq.1

/-- Sector cover of normalized quotient classes: the clean quotient unit sphere
$S_\Lambda^{\mathrm{cl}}$ is covered by the six sector sets
$\bigcup_{\sigma \in \mathfrak{S}_\Lambda} \mathcal{S}_\sigma$. -/
theorem cleanQuotientSphere_subset_iUnion_sectorSphereSet {Γcl : Submodule ℝ ↥Kcl}
    {coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k} {obsEquiv : Yobs ≃ₗ[ℝ] YP × YF × YE × YT}
    {Ocl : ↥Kcl →ₗ[ℝ] Yobs} {Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1)} {tax : CleanTaxFunctional ↥Kcl}
    {CR CT : ℝ} (hCR : 0 ≤ CR) (hCT : 0 ≤ CT)
    (hcompat : IsGaugeCompatibleDetector Γcl coordEquiv Ocl Rcl tax) :
    cleanQuotientSphere Kcl Γcl ⊆
      ⋃ σ : DetectorSector, sectorSphereSet coordEquiv obsEquiv Ocl Rcl tax CR CT hcompat σ := by
  intro q hq
  obtain ⟨d, rfl⟩ := Submodule.Quotient.mk_surjective Γcl q
  have hdist : cleanQuotientDist Γcl d = 1 := by
    rw [cleanQuotientDist_eq_quotient_norm]; exact mem_cleanQuotientSphere_iff.mp hq
  let σ := dominantSector coordEquiv obsEquiv Ocl Rcl tax CR CT d
  refine Set.mem_iUnion.mpr ⟨σ, ?_⟩
  rw [sectorSphereSet_def]
  refine ⟨hq, d, rfl, hdist, ?_⟩
  have hge := sectorAmplitude_dominantSector_ge (obsEquiv := obsEquiv) hCR hCT hcompat d
  rwa [hdist, mul_one] at hge

/-- Exact set equality $S_\Lambda^{\mathrm{cl}} =
\bigcup_{\sigma \in \mathfrak{S}_\Lambda} \mathcal{S}_\sigma$ for the six-sector cover of the clean
quotient unit sphere. -/
theorem cleanQuotientSphere_eq_iUnion_sectorSphereSet {Γcl : Submodule ℝ ↥Kcl}
    {coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k} {obsEquiv : Yobs ≃ₗ[ℝ] YP × YF × YE × YT}
    {Ocl : ↥Kcl →ₗ[ℝ] Yobs} {Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1)} {tax : CleanTaxFunctional ↥Kcl}
    {CR CT : ℝ} (hCR : 0 ≤ CR) (hCT : 0 ≤ CT)
    (hcompat : IsGaugeCompatibleDetector Γcl coordEquiv Ocl Rcl tax) :
    cleanQuotientSphere Kcl Γcl =
      ⋃ σ : DetectorSector, sectorSphereSet coordEquiv obsEquiv Ocl Rcl tax CR CT hcompat σ :=
  Set.Subset.antisymm
    (cleanQuotientSphere_subset_iUnion_sectorSphereSet hCR hCT hcompat)
    (Set.iUnion_subset fun σ ↦
      sectorSphereSet_subset_cleanQuotientSphere coordEquiv obsEquiv Ocl Rcl tax CR CT hcompat σ)

end SectorResolution

/-! ### Concrete six-component multi-scale non-vacuity verification -/

section NonVacuity

private abbrev SixScalarDefect : Type := ScaleDefectSix ℝ ℝ ℝ ℝ ℝ ℝ
private abbrev TwoScaleDefect : Type := ∀ _ : ↥(dyadicWindow 0 1), SixScalarDefect

private def twoScaleBaseIdx : ↥(dyadicWindow 0 1) :=
  ⟨0, mem_dyadicWindow_iff.mpr ⟨le_rfl, by omega⟩⟩

private def twoScaleGaugeLM : ℝ →ₗ[ℝ] TwoScaleDefect where
  toFun c _ := (0, c, 0, 0, 0, 0)
  map_add' _ _ := funext fun _ ↦ by simp
  map_smul' _ _ := funext fun _ ↦ by simp

private def twoScaleObsLM : ↥(⊤ : Submodule ℝ TwoScaleDefect) →ₗ[ℝ] ℝ × ℝ × ℝ × ℝ where
  toFun d := ((d.1 twoScaleBaseIdx).1, (d.1 twoScaleBaseIdx).2.2.2.1,
    (d.1 twoScaleBaseIdx).2.2.2.2.1, (d.1 twoScaleBaseIdx).2.2.1)
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

private def twoScaleTaxLM : ↥(⊤ : Submodule ℝ TwoScaleDefect) →ₗ[ℝ] ℝ where
  toFun d := (d.1 twoScaleBaseIdx).2.2.2.2.2
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

/-- Concrete non-vacuity verification on the two-scale dyadic window `dyadicWindow 0 1` with
six-component scale defects `ScaleDefectSix ℝ ℝ ℝ ℝ ℝ ℝ`, nontrivial pressure-mean gauge subspace
`Γcl ≠ ⊥`, nontrivial quotient `↥Kcl ⧸ Γcl`, active four-channel observations, adjacent-scale
reproduction, and nonzero continuous linear tax, confirming joint satisfiability of all hypotheses
of `clean_computational_antiphantom` and `finite_state_detector_alternative`. -/
theorem exists_nontrivial_sixComponent_cleanGap :
    ∃ (Kcl : Submodule ℝ (∀ _ : ↥(dyadicWindow 0 1), ScaleDefectSix ℝ ℝ ℝ ℝ ℝ ℝ))
      (Gcl : ℝ →ₗ[ℝ] ∀ _ : ↥(dyadicWindow 0 1), ScaleDefectSix ℝ ℝ ℝ ℝ ℝ ℝ)
      (Ocl : ↥Kcl →ₗ[ℝ] ℝ × ℝ × ℝ × ℝ)
      (Rcl : ∀ _ : ℤ, ScaleDefectSix ℝ ℝ ℝ ℝ ℝ ℝ →ₗ[ℝ] ScaleDefectSix ℝ ℝ ℝ ℝ ℝ ℝ)
      (tax : CleanTaxFunctional ↥Kcl)
      (hcompat : IsGaugeCompatibleDetector (cleanGaugeSubspace Kcl Gcl)
        (LinearEquiv.refl ℝ _) Ocl Rcl tax)
      (d : ↥Kcl),
      cleanGaugeSubspace Kcl Gcl ≠ ⊥ ∧
      Nontrivial (↥Kcl ⧸ cleanGaugeSubspace Kcl Gcl) ∧
      IsKernelFreeDetector (cleanGaugeSubspace Kcl Gcl) (LinearEquiv.refl ℝ _) Ocl Rcl tax ∧
      0 < antiphantomConst (LinearEquiv.refl ℝ _) Ocl Rcl tax 1 1 hcompat ∧
      0 < cleanQuotientDist (cleanGaugeSubspace Kcl Gcl) d ∧
      tax d ≠ 0 := by
  let Γcl := cleanGaugeSubspace (⊤ : Submodule ℝ TwoScaleDefect) twoScaleGaugeLM
  let Rcl : ∀ _ : ℤ, SixScalarDefect →ₗ[ℝ] SixScalarDefect := fun _ ↦ LinearMap.id
  let tax : CleanTaxFunctional ↥(⊤ : Submodule ℝ TwoScaleDefect) :=
    CleanTaxFunctional.ofContinuousLinearNorm twoScaleTaxLM.toContinuousLinearMap
  have h1 : (1 : ℤ) ∈ dyadicWindow 0 1 := mem_dyadicWindow_iff.mpr ⟨by omega, by omega⟩
  have hcompat : IsGaugeCompatibleDetector Γcl (LinearEquiv.refl ℝ _) twoScaleObsLM Rcl tax := by
    refine ⟨fun d {γ} hγ ↦ ?_, fun d {γ} hγ ↦ ?_, fun d {γ} hγ ↦ ?_⟩
    · obtain ⟨c, hc⟩ := mem_cleanGaugeSubspace_iff.mp hγ
      rw [map_add, show twoScaleObsLM γ = 0 by simp [twoScaleObsLM, ← hc, twoScaleGaugeLM],
        add_zero]
    · obtain ⟨c, hc⟩ := mem_cleanGaugeSubspace_iff.mp hγ
      simp only [cleanRepResidual_def, LinearEquiv.refl_apply, Submodule.coe_add, Pi.add_apply,
        ← hc, twoScaleGaugeLM, Rcl, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
        add_sub_add_right_eq_sub]
    · obtain ⟨c, hc⟩ := mem_cleanGaugeSubspace_iff.mp hγ
      have hTγ : twoScaleTaxLM γ = 0 := by
        change (γ.1 twoScaleBaseIdx).2.2.2.2.2 = 0; rw [← hc]; rfl
      simp [tax, map_add, hTγ]
  have hkf : IsKernelFreeDetector Γcl (LinearEquiv.refl ℝ _) twoScaleObsLM Rcl tax := by
    intro d hO hR hT
    have htax0 : (d.1 twoScaleBaseIdx).2.2.2.2.2 = 0 := by simpa [tax, twoScaleTaxLM] using hT
    rw [cleanRepResidual_eq_zero_iff] at hR
    have hrep0 := hR 0 (mem_adjacentWindow_iff.mpr ⟨twoScaleBaseIdx.2, h1⟩)
    simp only [LinearEquiv.refl_apply, Rcl, LinearMap.id_apply] at hrep0
    rcases hx : d.1 twoScaleBaseIdx with ⟨u, p, r, pi, phi, tau⟩
    simp only [twoScaleObsLM, LinearMap.coe_mk, AddHom.coe_mk, hx, Prod.mk_eq_zero] at hO
    rcases hO with ⟨rfl, rfl, rfl, rfl⟩
    have hx0 : d.1 twoScaleBaseIdx = (0, p, 0, 0, 0, 0) := by
      rw [hx, show tau = 0 by simpa [hx] using htax0]
    refine mem_cleanGaugeSubspace_iff.mpr ⟨p, funext fun ⟨k, hk⟩ ↦ ?_⟩
    rcases (show k = 0 ∨ k = 1 by have := mem_dyadicWindow_iff.mp hk; omega) with rfl | rfl
    · exact hx0.symm
    · exact (hrep0.trans hx0).symm
  let d : ↥(⊤ : Submodule ℝ TwoScaleDefect) := ⟨fun _ ↦ (1, 0, 0, 0, 0, 1), trivial⟩
  have hd_not_mem : d ∉ Γcl := fun hd_mem ↦ by
    obtain ⟨c, hc⟩ := mem_cleanGaugeSubspace_iff.mp hd_mem
    have h01 := congrArg (fun f : TwoScaleDefect ↦ (f twoScaleBaseIdx).1) hc
    norm_num [twoScaleGaugeLM, d] at h01
  have hquot_nontriv : Nontrivial (↥(⊤ : Submodule ℝ TwoScaleDefect) ⧸ Γcl) :=
    nontrivial_cleanQuotient_iff.mpr fun htop ↦ hd_not_mem (htop ▸ trivial)
  have hΓ_ne_bot : Γcl ≠ ⊥ := fun hbot ↦ by
    have hmem : (⟨twoScaleGaugeLM 1, trivial⟩ : ↥(⊤ : Submodule ℝ TwoScaleDefect)) ∈ Γcl :=
      mem_cleanGaugeSubspace_iff.mpr ⟨1, rfl⟩
    have h10 := congrArg (fun x : ↥(⊤ : Submodule ℝ TwoScaleDefect) ↦ (x.1 twoScaleBaseIdx).2.1)
      ((Submodule.mem_bot ℝ).mp (hbot ▸ hmem))
    norm_num [twoScaleGaugeLM] at h10
  have htax_ne : tax d ≠ 0 := by norm_num [tax, twoScaleTaxLM, d]
  exact ⟨⊤, twoScaleGaugeLM, twoScaleObsLM, Rcl, tax, hcompat, d, hΓ_ne_bot, hquot_nontriv, hkf,
    antiphantomConst_pos_of_isKernelFree zero_lt_one zero_lt_one hcompat hkf,
    cleanQuotientDist_pos_iff.mpr hd_not_mem, htax_ne⟩

end NonVacuity

end Papers.arxiv_2606_15456

end
