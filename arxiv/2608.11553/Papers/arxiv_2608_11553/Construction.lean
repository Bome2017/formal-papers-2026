module

/- Source paper attribution (adapted work):
Title: Pure-swirl loss of boundedness under $L^1_tL^2_x$ forcing: exact mixed-norm ranges
Authors: Hugo Beirão da Veiga, Jiaqi Yang
Source: arXiv:2608.11553 (August 2026), https://arxiv.org/abs/2608.11553
Copyright: Copyright (c) 2026 Hugo Beirão da Veiga, Jiaqi Yang
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2608_11553.Profile
public import Papers.arxiv_2608_11553.Domain
public import Papers.arxiv_2608_11553.WeakFormulation

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Explicit Pure-Swirl Construction and Classical Solution Verification

Construction of the pure-swirl velocity amplitude $W(r, t) = r^\alpha \phi(r, t) + \beta r$ and
external force amplitude $F(r, t)$ for $0 < \alpha < 1$, inner/outer formulas, radial and
temporal derivatives, azimuthal PDE verification, $C^\infty$ smoothness on
$\overline{D} \times [0, T)$, and verification of the classical forced Navier--Stokes and Stokes
equations with mixed no-slip / free-slip boundary conditions.

## Main declarations

* `swirlAmp`, `forceAmp`, `swirlVel`, `swirlPress`, `swirlForce`: pure-swirl ansatz
  `\eqref{eq:W-def}`--`\eqref{eq:F-def}`.
* `memMixedLp_cyl_iff_of_ae_memLp`: slicewise `MemLp` characterization of canonical mixed-norm
  membership `MeasureTheory.MemMixedLp u m σ cylDomainMeas (timeIntervalMeas T)`.
* `swirlAmp_inner`, `forceAmp_inner`, `swirlAmp_outer`, `swirlAmp_one_eq_zero`,
  `forceAmp_outer`: inner/outer regions and lateral no-slip boundary condition.
* `swirlAmp_pde`, `contDiff_swirlVel_space`, `contDiffOn_swirlVel_spacetime`,
  `contDiff_swirlForce_space`, `contDiffOn_swirlForce_spacetime`, `contDiff_swirlPress_space`,
  `swirl_isClassicalNS_and_Stokes`: smoothness and classical Navier--Stokes / Stokes solution
  on $D \times [0, T)$.

## Source correspondence (`main.tex`)

* Section 4 (`\eqref{eq:W-def}`--`\eqref{eq:F-def}`): `swirlAmp`, `forceAmp`, `swirlVel`,
  `swirlPress`, `swirlForce`, `swirlAmp_pde`, `swirl_isClassicalNS_and_Stokes`.
* Lemma `\label{lem:force-rate}` (`\eqref{eq:F-outer}`): `forceAmp_outer`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_11553

open EuclideanSpace Filter IncompressibleNavierStokes InnerProductSpace Laplacian
  MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace
  Topology

/-! ### 1. Pure-swirl velocity, pressure, and force (`\eqref{eq:W-def}`--`\eqref{eq:F-def}`) -/

/-- Azimuthal velocity amplitude $W(r, t) = r^\alpha \phi(r, t) + \beta r$ (`\eqref{eq:W-def}`). -/
def swirlAmp (P : AnnularBump) (α r t : ℝ) : ℝ :=
  r ^ α * P.scaledPhi r t + P.beta * r

theorem swirlAmp_def (P : AnnularBump) (α r t : ℝ) :
    swirlAmp P α r t = r ^ α * P.scaledPhi r t + P.beta * r := rfl

/-- Azimuthal external force amplitude
$F(r, t) = -r^\alpha h - \alpha^2 r^{\alpha-2}\phi - 2\alpha r^{\alpha-1}\partial_r\phi$
(`\eqref{eq:F-def}`). -/
def forceAmp (P : AnnularBump) (α r t : ℝ) : ℝ :=
  -r ^ α * P.scaledH r t - α ^ 2 * r ^ (α - 2) * P.scaledPhi r t -
    2 * α * r ^ (α - 1) * deriv (fun ρ ↦ P.scaledPhi ρ t) r

theorem forceAmp_def (P : AnnularBump) (α r t : ℝ) :
    forceAmp P α r t =
      -r ^ α * P.scaledH r t - α ^ 2 * r ^ (α - 2) * P.scaledPhi r t -
        2 * α * r ^ (α - 1) * deriv (fun ρ ↦ P.scaledPhi ρ t) r := rfl

/-- Pure-swirl velocity field $v(x, t) = W(r, t)e_\theta$ on $\mathbb{R}^3 \times (-\infty, T)$. -/
def swirlVel (P : AnnularBump) (α : ℝ) (z : Spacetime3) : Vec3 :=
  pureSwirlVec (fun r ↦ swirlAmp P α r z.2) z.1

theorem swirlVel_def (P : AnnularBump) (α : ℝ) (z : Spacetime3) :
    swirlVel P α z = pureSwirlVec (fun r ↦ swirlAmp P α r z.2) z.1 := rfl

/-- Radial pressure field $P(x, t) = \int_0^r \frac{W(\ell, t)^2}{\ell}\,d\ell$
(`\eqref{eq:pressure}`). -/
def swirlPress (P : AnnularBump) (α : ℝ) (z : Spacetime3) : ℝ :=
  pureSwirlPressure (fun r ↦ swirlAmp P α r z.2) (TauCeti.PDE.cylRadius z.1)

theorem swirlPress_def (P : AnnularBump) (α : ℝ) (z : Spacetime3) :
    swirlPress P α z =
      pureSwirlPressure (fun r ↦ swirlAmp P α r z.2) (TauCeti.PDE.cylRadius z.1) := rfl

/-- Pure-swirl external force $f(x, t) = F(r, t)e_\theta$ (`\eqref{eq:F-def}`). -/
def swirlForce (P : AnnularBump) (α : ℝ) (z : Spacetime3) : Vec3 :=
  pureSwirlVec (fun r ↦ forceAmp P α r z.2) z.1

theorem swirlForce_def (P : AnnularBump) (α : ℝ) (z : Spacetime3) :
    swirlForce P α z = pureSwirlVec (fun r ↦ forceAmp P α r z.2) z.1 := rfl

/-- Characterization of canonical mixed-norm membership
`MeasureTheory.MemMixedLp u m σ cylDomainMeas (timeIntervalMeas T)` given joint
measurability and slicewise spatial `MemLp` membership. -/
theorem memMixedLp_cyl_iff_of_ae_memLp {T : ℝ} {m σ : ℝ≥0∞} {u : Spacetime3 → Vec3}
    (haes : AEStronglyMeasurable u (cylDomainMeas.prod (timeIntervalMeas T)))
    (hslice : ∀ᵐ t ∂timeIntervalMeas T, MemLp (fun x ↦ u (x, t)) m cylDomainMeas) :
    MeasureTheory.MemMixedLp u m σ cylDomainMeas (timeIntervalMeas T) ↔
      MemLp (fun t ↦ (eLpNorm (fun x ↦ u (x, t)) m cylDomainMeas).toReal) σ
        (timeIntervalMeas T) := by
  let g : ℝ → ℝ≥0∞ := fun t ↦ eLpNorm (fun x ↦ u (x, t)) m cylDomainMeas
  have hg_aes : AEStronglyMeasurable g (timeIntervalMeas T) :=
    haes.eLpNorm_prod_left
  have hreal_aes : AEStronglyMeasurable (fun t ↦ (g t).toReal) (timeIntervalMeas T) :=
    hg_aes.aemeasurable.ennreal_toReal.aestronglyMeasurable
  have henorm_ae : (fun t ↦ ‖(g t).toReal‖ₑ) =ᵐ[timeIntervalMeas T] g := by
    filter_upwards [hslice] with t ht
    rw [Real.eNorm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ht.eLpNorm_ne_top]
  have heLp_eq :
      eLpNorm (fun t ↦ (g t).toReal) σ (timeIntervalMeas T) =
        eLpNorm g σ (timeIntervalMeas T) :=
    le_antisymm
      (eLpNorm_mono_eNorm_ae hreal_aes (henorm_ae.mono fun _ h ↦ h.le))
      (eLpNorm_mono_eNorm_ae hg_aes (henorm_ae.mono fun _ h ↦ h.ge))
  rw [MeasureTheory.memMixedLp_iff, MeasureTheory.eMixedLpNorm_def, memLp_iff, ← heLp_eq]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨haes, h⟩⟩

/-- Extraction of joint measurability, slicewise spatial `MemLp`, and temporal `MemLp` from
canonical mixed-norm membership `MeasureTheory.MemMixedLp u m σ cylDomainMeas (timeIntervalMeas T)`
for finite positive temporal exponent `σ`. -/
theorem memMixedLp_cyl_mp {T : ℝ} {m σ : ℝ≥0∞} (hσ0 : σ ≠ 0) (hσtop : σ ≠ (∞ : ℝ≥0∞))
    {u : Spacetime3 → Vec3}
    (hu : MeasureTheory.MemMixedLp u m σ cylDomainMeas (timeIntervalMeas T)) :
    AEStronglyMeasurable u (cylDomainMeas.prod (timeIntervalMeas T)) ∧
    (∀ᵐ t ∂timeIntervalMeas T, MemLp (fun x ↦ u (x, t)) m cylDomainMeas) ∧
    MemLp (fun t ↦ (eLpNorm (fun x ↦ u (x, t)) m cylDomainMeas).toReal) σ
      (timeIntervalMeas T) := by
  let g : ℝ → ℝ≥0∞ := fun t ↦ eLpNorm (fun x ↦ u (x, t)) m cylDomainMeas
  have hg_aes : AEStronglyMeasurable g (timeIntervalMeas T) :=
    hu.1.eLpNorm_prod_left
  have hlt_top : eLpNorm g σ (timeIntervalMeas T) < (∞ : ℝ≥0∞) := hu.2
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hσ0 hσtop hg_aes] at hlt_top
  have hσ_pos : 0 < σ.toReal := ENNReal.toReal_pos hσ0 hσtop
  have hlint_lt : ∫⁻ t, g t ^ σ.toReal ∂timeIntervalMeas T < (∞ : ℝ≥0∞) := by
    have h1 := ENNReal.rpow_lt_rpow hlt_top hσ_pos
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hσ_pos.ne', ENNReal.rpow_one,
      ENNReal.top_rpow_of_pos hσ_pos] at h1
  have hae_lt : ∀ᵐ t ∂timeIntervalMeas T, g t < (∞ : ℝ≥0∞) := by
    filter_upwards [ae_lt_top' (hg_aes.aemeasurable.pow_const σ.toReal) hlint_lt.ne] with t ht
    by_contra hnot
    rw [not_lt, top_le_iff] at hnot
    rw [hnot, ENNReal.top_rpow_of_pos hσ_pos] at ht
    exact lt_irrefl (∞ : ℝ≥0∞) ht
  have hslice : ∀ᵐ t ∂timeIntervalMeas T, MemLp (fun x ↦ u (x, t)) m cylDomainMeas := by
    filter_upwards [hu.1.prodMk_right, hae_lt] with t ht_aes ht_lt
    exact ht_lt
  exact ⟨hu.1, hslice, (memMixedLp_cyl_iff_of_ae_memLp hu.1 hslice).mp hu⟩

/-! ### 2. Inner/outer formulas, radial derivatives, and azimuthal PDE -/

/-- Near the symmetry axis ($0 \le r \le a R(t)$), $W(r, t) = \beta r$. -/
theorem swirlAmp_inner {P : AnnularBump} {α r t : ℝ} (ht : t < P.T)
    (hr : r ≤ P.a * P.rescaleR t) :
    swirlAmp P α r t = P.beta * r := by
  rw [swirlAmp_def, (P.scaledPhi_inner_zero ht hr).1, mul_zero, zero_add]

/-- Near the symmetry axis ($0 \le r \le a R(t)$), $F(r, t) = 0$. -/
theorem forceAmp_inner {P : AnnularBump} {α r t : ℝ} (ht : t < P.T)
    (hr : r ≤ P.a * P.rescaleR t) :
    forceAmp P α r t = 0 := by
  obtain ⟨hphi, hh⟩ := P.scaledPhi_inner_zero ht hr
  rw [forceAmp_def, hh, hphi, P.deriv_r_scaledPhi_inner_zero ht hr]
  ring

/-- In the outer region ($r \ge b R(t)$), $W(r, t) = \beta(r - r^{\alpha - 1})$. -/
theorem swirlAmp_outer {P : AnnularBump} {α r t : ℝ} (ht : t < P.T)
    (hr : P.b * P.rescaleR t ≤ r) :
    swirlAmp P α r t = P.beta * (r - r ^ (α - 1)) := by
  have hr_pos : 0 < r := (mul_pos P.b_pos (P.rescaleR_pos ht)).trans_le hr
  obtain ⟨hphi, -, -⟩ := P.scaledPhi_outer ht hr
  rw [swirlAmp_def, hphi]
  have hrpow : r ^ α * (-P.beta / r) = -P.beta * r ^ (α - 1) := by
    rw [sub_eq_add_neg, Real.rpow_add hr_pos, Real.rpow_neg_one]
    ring
  rw [hrpow]
  ring

/-- Lateral no-slip boundary condition $W(1, t) = 0$ for $0 \le t < T$. -/
theorem swirlAmp_one_eq_zero {P : AnnularBump} {α t : ℝ} (ht0 : 0 ≤ t) (htT : t < P.T) :
    swirlAmp P α 1 t = 0 := by
  rw [swirlAmp_outer htT (P.b_mul_rescaleR_lt_one ht0 htT.le).le, Real.one_rpow, sub_self, mul_zero]

/-- Exact outer force identity `\eqref{eq:F-outer}`:
$F(r, t) = -\beta \alpha (2 - \alpha) r^{\alpha - 3}$ for $r \ge b R(t)$ ($t < T$). -/
theorem forceAmp_outer {P : AnnularBump} {α r t : ℝ} (ht : t < P.T)
    (hr : P.b * P.rescaleR t ≤ r) :
    forceAmp P α r t = -P.beta * α * (2 - α) * r ^ (α - 3) := by
  have hr_pos : 0 < r := (mul_pos P.b_pos (P.rescaleR_pos ht)).trans_le hr
  obtain ⟨hphi, hdphi, hh⟩ := P.scaledPhi_outer ht hr
  rw [forceAmp_def, hh, hphi, hdphi]
  have h1 : r ^ (α - 2) * (-P.beta / r) = -P.beta * r ^ (α - 3) := by
    have hsub : α - 3 = (α - 2) + (-1 : ℝ) := by ring
    rw [hsub, Real.rpow_add hr_pos, Real.rpow_neg_one]
    ring
  have h2 : r ^ (α - 1) * (P.beta / r ^ 2) = P.beta * r ^ (α - 3) := by
    have hsub : α - 3 = (α - 1) + (-2 : ℝ) := by ring
    rw [hsub, Real.rpow_add hr_pos, Real.rpow_neg hr_pos.le 2, Real.rpow_two]
    ring
  calc -r ^ α * 0 - α ^ 2 * r ^ (α - 2) * (-P.beta / r) -
        2 * α * r ^ (α - 1) * (P.beta / r ^ 2)
      = -α ^ 2 * (r ^ (α - 2) * (-P.beta / r)) -
          2 * α * (r ^ (α - 1) * (P.beta / r ^ 2)) := by ring
    _ = -α ^ 2 * (-P.beta * r ^ (α - 3)) - 2 * α * (P.beta * r ^ (α - 3)) := by rw [h1, h2]
    _ = -P.beta * α * (2 - α) * r ^ (α - 3) := by ring

theorem contDiff_scaledPhi_space {P : AnnularBump} {t : ℝ} (ht : t < P.T) :
    ContDiff ℝ ∞ (fun ρ ↦ P.scaledPhi ρ t) := by
  rw [contDiff_iff_contDiffAt]
  intro ρ
  have hmap : ContDiff ℝ ∞ (fun u : ℝ ↦ (u, t)) := contDiff_id.prodMk contDiff_const
  exact (P.contDiffOn_scaledPhi.contDiffAt ((isOpen_univ.prod isOpen_Iio).mem_nhds
    ⟨mem_univ ρ, mem_Iio.mpr ht⟩)).comp ρ hmap.contDiffAt

theorem contDiffAt_swirlAmp_r {P : AnnularBump} {α r t : ℝ} (hr : 0 < r) (ht : t < P.T) :
    ContDiffAt ℝ ∞ (fun ρ ↦ swirlAmp P α ρ t) r := by
  have hrpow : ContDiffAt ℝ ∞ (fun ρ : ℝ ↦ ρ ^ α) r :=
    contDiffAt_infty.mpr fun _ ↦ Real.contDiffAt_rpow_const (p := α) (Or.inl hr.ne')
  exact (hrpow.mul ((contDiff_scaledPhi_space ht).contDiffAt)).add
    ((contDiffAt_const (𝕜 := ℝ) (n := ∞)).mul (contDiffAt_id (𝕜 := ℝ) (n := ∞)))

theorem hasDerivAt_r_swirlAmp {P : AnnularBump} {α r t : ℝ} (hr : 0 < r) (ht : t < P.T) :
    HasDerivAt (fun ρ ↦ swirlAmp P α ρ t)
      (α * r ^ (α - 1) * P.scaledPhi r t + r ^ α * deriv (fun ρ ↦ P.scaledPhi ρ t) r + P.beta)
      r := by
  have h1 : HasDerivAt (fun ρ : ℝ ↦ ρ ^ α) (α * r ^ (α - 1)) r := by
    simpa using (Real.hasDerivAt_rpow_const (Or.inl hr.ne') (p := α))
  have h2 : HasDerivAt (fun ρ ↦ P.scaledPhi ρ t) (deriv (fun ρ ↦ P.scaledPhi ρ t) r) r :=
    ((contDiff_scaledPhi_space ht).differentiable (by simp)).differentiableAt.hasDerivAt
  have h3 : HasDerivAt (fun ρ : ℝ ↦ P.beta * ρ) P.beta r := by
    simpa using (hasDerivAt_id r).const_mul P.beta
  have hsum := (h1.mul h2).add h3
  have hval : (α * r ^ (α - 1)) * P.scaledPhi r t + r ^ α * deriv (fun ρ ↦ P.scaledPhi ρ t) r +
      P.beta =
      α * r ^ (α - 1) * P.scaledPhi r t + r ^ α * deriv (fun ρ ↦ P.scaledPhi ρ t) r + P.beta := by
    ring
  rw [hval] at hsum
  exact hsum

theorem deriv_r_swirlAmp {P : AnnularBump} {α r t : ℝ} (hr : 0 < r) (ht : t < P.T) :
    deriv (fun ρ ↦ swirlAmp P α ρ t) r =
      α * r ^ (α - 1) * P.scaledPhi r t + r ^ α * deriv (fun ρ ↦ P.scaledPhi ρ t) r + P.beta :=
  (hasDerivAt_r_swirlAmp hr ht).deriv

theorem deriv2_r_swirlAmp {P : AnnularBump} {α r t : ℝ} (hr : 0 < r) (ht : t < P.T) :
    deriv (deriv (fun ρ ↦ swirlAmp P α ρ t)) r =
      α * (α - 1) * r ^ (α - 2) * P.scaledPhi r t +
        2 * α * r ^ (α - 1) * deriv (fun ρ ↦ P.scaledPhi ρ t) r +
        r ^ α * deriv (deriv (fun ρ ↦ P.scaledPhi ρ t)) r := by
  have hev : deriv (fun ρ ↦ swirlAmp P α ρ t) =ᶠ[𝓝 r]
      fun ρ ↦ α * ρ ^ (α - 1) * P.scaledPhi ρ t +
        ρ ^ α * deriv (fun u ↦ P.scaledPhi u t) ρ + P.beta :=
    Filter.eventually_of_mem (Ioi_mem_nhds hr) fun ρ hρ ↦ deriv_r_swirlAmp hρ ht
  rw [hev.deriv_eq]
  have hd_phi : DifferentiableAt ℝ (fun ρ ↦ P.scaledPhi ρ t) r :=
    ((contDiff_scaledPhi_space ht).differentiable (by simp)).differentiableAt
  have hd_dphi : DifferentiableAt ℝ (deriv (fun u ↦ P.scaledPhi u t)) r :=
    (((contDiff_infty_iff_deriv.mp (contDiff_scaledPhi_space ht)).2).differentiable
      (by simp)).differentiableAt
  have h1 : HasDerivAt (fun ρ : ℝ ↦ ρ ^ (α - 1)) ((α - 1) * r ^ (α - 2)) r := by
    have h := Real.hasDerivAt_rpow_const (Or.inl hr.ne') (p := α - 1)
    have hsub : α - 1 - 1 = α - 2 := by ring
    rwa [hsub] at h
  have h2 : HasDerivAt (fun ρ : ℝ ↦ ρ ^ α) (α * r ^ (α - 1)) r := by
    simpa using (Real.hasDerivAt_rpow_const (Or.inl hr.ne') (p := α))
  have ht1 := (h1.const_mul α).mul hd_phi.hasDerivAt
  have ht2 := h2.mul hd_dphi.hasDerivAt
  have ht3 := hasDerivAt_const r P.beta
  exact (((ht1.add ht2).add ht3).deriv).trans (by ring)

theorem deriv_t_swirlAmp {P : AnnularBump} {α r t : ℝ} (ht : t < P.T) :
    deriv (fun s ↦ swirlAmp P α r s) t = r ^ α * deriv (fun s ↦ P.scaledPhi r s) t := by
  have hmap : ContDiff ℝ ∞ (fun s : ℝ ↦ (r, s)) := contDiff_const.prodMk contDiff_id
  have hphi_t : DifferentiableAt ℝ (fun s ↦ P.scaledPhi r s) t :=
    ((P.contDiffOn_scaledPhi.contDiffAt ((isOpen_univ.prod isOpen_Iio).mem_nhds
      ⟨mem_univ r, mem_Iio.mpr ht⟩)).comp t
      hmap.contDiffAt).differentiableAt (by simp)
  have hd := (hphi_t.hasDerivAt.const_mul (r ^ α)).add_const (P.beta * r)
  exact hd.deriv

/-- Azimuthal parabolic identity `\eqref{eq:scalar-standard}`:
$\partial_t W - (\partial_r^2 + r^{-1}\partial_r - r^{-2})W = F$ for $r > 0$, $t < T$. -/
theorem swirlAmp_pde {P : AnnularBump} {α r t : ℝ} (hr : 0 < r) (ht : t < P.T) :
    deriv (fun s ↦ swirlAmp P α r s) t -
      (deriv (deriv (fun ρ ↦ swirlAmp P α ρ t)) r +
        deriv (fun ρ ↦ swirlAmp P α ρ t) r / r -
        swirlAmp P α r t / r ^ 2) = forceAmp P α r t := by
  rw [deriv_t_swirlAmp ht, deriv2_r_swirlAmp hr ht, deriv_r_swirlAmp hr ht, swirlAmp_def,
    forceAmp_def]
  have hpde := P.scaledPhi_pde hr ht
  have h1 : r ^ (α - 1) / r = r ^ (α - 2) := by
    have hsub : α - 2 = (α - 1) - 1 := by ring
    rw [hsub, Real.rpow_sub hr (α - 1) 1, Real.rpow_one]
  have h_pde_eq :
      deriv (fun s ↦ P.scaledPhi r s) t =
        deriv (deriv (fun ρ ↦ P.scaledPhi ρ t)) r +
          deriv (fun ρ ↦ P.scaledPhi ρ t) r / r -
          P.scaledPhi r t / r ^ 2 - P.scaledH r t := by
    have ha : 1 / r * deriv (fun ρ ↦ P.scaledPhi ρ t) r =
        deriv (fun ρ ↦ P.scaledPhi ρ t) r / r := by ring
    have hb : 1 / r ^ 2 * P.scaledPhi r t = P.scaledPhi r t / r ^ 2 := by ring
    linarith
  have h_pde_mul :
      r ^ α * deriv (fun s ↦ P.scaledPhi r s) t =
        r ^ α * deriv (deriv (fun ρ ↦ P.scaledPhi ρ t)) r +
          r ^ α * (deriv (fun ρ ↦ P.scaledPhi ρ t) r / r) -
          r ^ α * (P.scaledPhi r t / r ^ 2) -
          r ^ α * P.scaledH r t := by
    rw [h_pde_eq]; ring
  calc r ^ α * deriv (fun s ↦ P.scaledPhi r s) t -
        (α * (α - 1) * r ^ (α - 2) * P.scaledPhi r t +
          2 * α * r ^ (α - 1) * deriv (fun ρ ↦ P.scaledPhi ρ t) r +
          r ^ α * deriv (deriv (fun ρ ↦ P.scaledPhi ρ t)) r +
          (α * r ^ (α - 1) * P.scaledPhi r t +
            r ^ α * deriv (fun ρ ↦ P.scaledPhi ρ t) r + P.beta) / r -
          (r ^ α * P.scaledPhi r t + P.beta * r) / r ^ 2)
      = (r ^ α * deriv (deriv (fun ρ ↦ P.scaledPhi ρ t)) r +
          r ^ α * (deriv (fun ρ ↦ P.scaledPhi ρ t) r / r) -
          r ^ α * (P.scaledPhi r t / r ^ 2) -
          r ^ α * P.scaledH r t) -
        (α * (α - 1) * r ^ (α - 2) * P.scaledPhi r t +
          2 * α * r ^ (α - 1) * deriv (fun ρ ↦ P.scaledPhi ρ t) r +
          r ^ α * deriv (deriv (fun ρ ↦ P.scaledPhi ρ t)) r +
          α * (r ^ (α - 1) / r) * P.scaledPhi r t +
          r ^ α * (deriv (fun ρ ↦ P.scaledPhi ρ t) r / r) +
          P.beta / r -
          r ^ α * (P.scaledPhi r t / r ^ 2) -
          (P.beta * r) / r ^ 2) := by rw [h_pde_mul]; ring
    _ = -r ^ α * P.scaledH r t -
        α ^ 2 * r ^ (α - 2) * P.scaledPhi r t -
        2 * α * r ^ (α - 1) * deriv (fun ρ ↦ P.scaledPhi ρ t) r := by
          rw [h1]
          have hr_ne : r ≠ 0 := hr.ne'
          field_simp [hr_ne]
          ring

/-! ### 3. Space-time smoothness and classical Navier--Stokes / Stokes solution -/

private lemma contDiff_coord (i : Fin 3) : ContDiff ℝ ∞ (fun y : Vec3 ↦ y i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private lemma contDiffOn_cylRadius_pos :
    ContDiffOn ℝ ∞ TauCeti.PDE.cylRadius {x : Vec3 | 0 < TauCeti.PDE.cylRadius x} := by
  intro x hx
  have hsq_pos : 0 < x 0 ^ 2 + x 1 ^ 2 := by
    rw [← TauCeti.PDE.cylRadius_sq]
    exact sq_pos_of_pos hx
  have hinner : ContDiffAt ℝ ∞ (fun y : Vec3 ↦ y 0 ^ 2 + y 1 ^ 2) x :=
    ((contDiff_coord 0).contDiffAt.pow 2).add ((contDiff_coord 1).contDiffAt.pow 2)
  have heq : TauCeti.PDE.cylRadius = fun y : Vec3 ↦ Real.sqrt (y 0 ^ 2 + y 1 ^ 2) :=
    funext fun y ↦ TauCeti.PDE.cylRadius_def y
  rw [heq]
  exact (hinner.sqrt hsq_pos.ne').contDiffWithinAt

private lemma cylBasisPhi_apply (x : Vec3) :
    TauCeti.PDE.cylBasisPhi x =
      WithLp.toLp 2 ![-x 1 / TauCeti.PDE.cylRadius x, x 0 / TauCeti.PDE.cylRadius x, 0] := rfl

private lemma contDiffOn_pureSwirlVec_of_radial {g : Spacetime3 → ℝ} {U : Set Spacetime3}
    (hg : ContDiffOn ℝ ∞ g U) (hpos : ∀ z ∈ U, 0 < TauCeti.PDE.cylRadius z.1) :
    ContDiffOn ℝ ∞ (fun z : Spacetime3 ↦ pureSwirlVec (fun _ ↦ g z) z.1) U := by
  have heq : EqOn (fun z : Spacetime3 ↦ pureSwirlVec (fun _ ↦ g z) z.1)
      (fun z : Spacetime3 ↦ WithLp.toLp 2
        ![-(g z / TauCeti.PDE.cylRadius z.1) * z.1 1,
          (g z / TauCeti.PDE.cylRadius z.1) * z.1 0, 0]) U := by
    intro z hz
    dsimp only
    ext i
    rw [pureSwirlVec_def, ite_eq_right (hpos z hz).ne', cylBasisPhi_apply]
    fin_cases i <;> simp [div_eq_mul_inv] <;> ring
  refine ContDiffOn.congr ?_ heq
  have hrad_cd : ContDiffOn ℝ ∞ (fun z : Spacetime3 ↦ TauCeti.PDE.cylRadius z.1) U :=
    contDiffOn_cylRadius_pos.comp contDiffOn_fst (fun z hz ↦ hpos z hz)
  have hquot : ContDiffOn ℝ ∞ (fun z : Spacetime3 ↦ g z / TauCeti.PDE.cylRadius z.1) U :=
    hg.div hrad_cd (fun z hz ↦ (hpos z hz).ne')
  have hx0 : ContDiffOn ℝ ∞ (fun z : Spacetime3 ↦ z.1 0) U :=
    ((contDiff_coord 0).comp (contDiff_fst (n := ∞))).contDiffOn
  have hx1 : ContDiffOn ℝ ∞ (fun z : Spacetime3 ↦ z.1 1) U :=
    ((contDiff_coord 1).comp (contDiff_fst (n := ∞))).contDiffOn
  refine ((EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff).comp_contDiffOn ?_
  rw [contDiffOn_pi]
  intro i
  fin_cases i
  · exact (hquot.neg.mul hx1)
  · exact (hquot.mul hx0)
  · exact contDiffOn_const

private lemma pureSwirlVec_linear_of_swirlAmp_inner {P : AnnularBump} {α t : ℝ} (ht : t < P.T)
    {x : Vec3} (hx : TauCeti.PDE.cylRadius x ≤ P.a * P.rescaleR t) :
    swirlVel P α (x, t) = WithLp.toLp 2 ![-P.beta * x 1, P.beta * x 0, 0] := by
  ext i
  have hW : swirlAmp P α (TauCeti.PDE.cylRadius x) t = P.beta * TauCeti.PDE.cylRadius x :=
    swirlAmp_inner ht hx
  by_cases hr : TauCeti.PDE.cylRadius x = 0
  · have hx01 : x 0 = 0 ∧ x 1 = 0 := by
      by_contra h
      push Not at h
      have hpos := (TauCeti.PDE.cylRadius_pos_iff x).mpr (by tauto)
      linarith
    fin_cases i <;> simp [swirlVel_def, pureSwirlVec_def, hr, hx01.1, hx01.2]
  · rw [swirlVel_def, pureSwirlVec_def, ite_eq_right hr, hW, cylBasisPhi_apply]
    fin_cases i
    · simp [PiLp.smul_apply, smul_eq_mul]
      field_simp [hr]
    · simp [PiLp.smul_apply, smul_eq_mul]
      field_simp [hr]
    · simp

private lemma continuous_cylRadius_local : Continuous TauCeti.PDE.cylRadius := by
  have h : TauCeti.PDE.cylRadius = fun x : Vec3 ↦ Real.sqrt (x 0 ^ 2 + x 1 ^ 2) :=
    funext TauCeti.PDE.cylRadius_def
  rw [h]
  fun_prop

/-- Space-time $C^\infty$ smoothness of $v = W e_\theta$ on $\mathbb{R}^3 \times (-\infty, T')$
for every $T' < T$. -/
theorem contDiffOn_swirlVel_spacetime {P : AnnularBump} (α : ℝ) {T' : ℝ} (hT' : T' < P.T) :
    ContDiffOn ℝ ∞ (swirlVel P α) (univ ×ˢ Iio T') := by
  rintro ⟨x₀, t₀⟩ ⟨-, ht₀ : t₀ < T'⟩
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases hr₀ : TauCeti.PDE.cylRadius x₀ = 0
  · let t₁ : ℝ := (t₀ + T') / 2
    have ht₀_lt : t₀ < t₁ := by dsimp [t₁]; linarith
    have ht₁_lt : t₁ < P.T := by dsimp [t₁]; linarith
    let δ : ℝ := P.a * P.rescaleR t₁
    have hδ_pos : 0 < δ := mul_pos P.a_pos (P.rescaleR_pos ht₁_lt)
    let U : Set Spacetime3 := {x : Vec3 | TauCeti.PDE.cylRadius x < δ} ×ˢ Iio t₁
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_cylRadius_local continuous_const).prod isOpen_Iio
    have hz₀_mem : (x₀, t₀) ∈ U := ⟨by simp [hr₀, hδ_pos], ht₀_lt⟩
    have hev : swirlVel P α =ᶠ[𝓝 (x₀, t₀)]
        fun z : Spacetime3 ↦ WithLp.toLp 2 ![-P.beta * z.1 1, P.beta * z.1 0, 0] := by
      refine Filter.eventually_of_mem (hU_open.mem_nhds hz₀_mem) ?_
      rintro ⟨x, t⟩ ⟨hx : TauCeti.PDE.cylRadius x < δ, ht : t < t₁⟩
      have ht_lt : t < P.T := ht.trans ht₁_lt
      have hR_le : P.rescaleR t₁ ≤ P.rescaleR t := by
        rw [P.rescaleR_def, P.rescaleR_def]
        exact Real.sqrt_le_sqrt (by linarith)
      have hrad_le : TauCeti.PDE.cylRadius x ≤ P.a * P.rescaleR t :=
        hx.le.trans (mul_le_mul_of_nonneg_left hR_le P.a_pos.le)
      exact pureSwirlVec_linear_of_swirlAmp_inner ht_lt hrad_le
    have hlin_cd : ContDiff ℝ ∞
        (fun z : Spacetime3 ↦ WithLp.toLp 2 ![-P.beta * z.1 1, P.beta * z.1 0, 0]) := by
      refine ((EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff).comp ?_
      rw [contDiff_pi]
      intro i
      fin_cases i
      · exact (contDiff_const (c := -P.beta)).mul
          ((contDiff_coord 1).comp (contDiff_fst (n := ∞)))
      · exact (contDiff_const (c := P.beta)).mul
          ((contDiff_coord 0).comp (contDiff_fst (n := ∞)))
      · exact contDiff_const
    exact hlin_cd.contDiffAt.congr_of_eventuallyEq hev
  · have hr₀_pos : 0 < TauCeti.PDE.cylRadius x₀ :=
      lt_of_le_of_ne (TauCeti.PDE.cylRadius_nonneg x₀) (Ne.symm hr₀)
    let U : Set Spacetime3 := {x : Vec3 | 0 < TauCeti.PDE.cylRadius x} ×ˢ Iio T'
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const continuous_cylRadius_local).prod isOpen_Iio
    have hrad_cd : ContDiffOn ℝ ∞ (fun z : Spacetime3 ↦ TauCeti.PDE.cylRadius z.1) U :=
      contDiffOn_cylRadius_pos.comp contDiffOn_fst (fun _ hz ↦ hz.1)
    have hphi_cd : ContDiffOn ℝ ∞
        (fun z : Spacetime3 ↦ P.scaledPhi (TauCeti.PDE.cylRadius z.1) z.2) U :=
      P.contDiffOn_scaledPhi.comp (hrad_cd.prodMk contDiffOn_snd)
        (fun z hz ↦ ⟨mem_univ _, hz.2.trans hT'⟩)
    have hrad_rpow : ContDiffOn ℝ ∞ (fun z : Spacetime3 ↦ TauCeti.PDE.cylRadius z.1 ^ α) U :=
      fun z hz ↦ (contDiffAt_infty.mpr fun _ ↦
        (Real.contDiffAt_rpow_const (p := α) (Or.inl hz.1.ne')).comp z
          ((hrad_cd.contDiffAt (hU_open.mem_nhds hz)).of_le
            (WithTop.coe_le_coe.mpr le_top))).contDiffWithinAt
    have hW_cd : ContDiffOn ℝ ∞
        (fun z : Spacetime3 ↦ swirlAmp P α (TauCeti.PDE.cylRadius z.1) z.2) U :=
      (hrad_rpow.mul hphi_cd).add ((contDiffOn_const (c := P.beta)).mul hrad_cd)
    have hv_cd : ContDiffOn ℝ ∞ (swirlVel P α) U :=
      contDiffOn_pureSwirlVec_of_radial hW_cd (fun _ hz ↦ hz.1)
    exact hv_cd.contDiffAt (hU_open.mem_nhds ⟨hr₀_pos, ht₀⟩)

/-- Spatial $C^\infty$ smoothness of $v(\cdot, t)$ on $\mathbb{R}^3$ for every $t < T$. -/
theorem contDiff_swirlVel_space {P : AnnularBump} (α : ℝ) {t : ℝ} (ht : t < P.T) :
    ContDiff ℝ ∞ (fun x : Vec3 ↦ swirlVel P α (x, t)) := by
  let T' : ℝ := (t + P.T) / 2
  have ht_lt : t < T' := by dsimp [T']; linarith
  have hT'_lt : T' < P.T := by dsimp [T']; linarith
  rw [contDiff_iff_contDiffAt]
  intro x
  have hmap : ContDiff ℝ ∞ (fun y : Vec3 ↦ (y, t)) := contDiff_id.prodMk contDiff_const
  exact ((contDiffOn_swirlVel_spacetime α hT'_lt).contDiffAt
    ((isOpen_univ.prod isOpen_Iio).mem_nhds
      ⟨mem_univ x, mem_Iio.mpr ht_lt⟩)).comp x hmap.contDiffAt

/-- Space-time $C^\infty$ smoothness of $f = F e_\theta$ on $\mathbb{R}^3 \times (-\infty, T')$
for every $T' < T$. -/
theorem contDiffOn_swirlForce_spacetime {P : AnnularBump} (α : ℝ) {T' : ℝ} (hT' : T' < P.T) :
    ContDiffOn ℝ ∞ (swirlForce P α) (univ ×ˢ Iio T') := by
  rintro ⟨x₀, t₀⟩ ⟨-, ht₀ : t₀ < T'⟩
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases hr₀ : TauCeti.PDE.cylRadius x₀ = 0
  · let t₁ : ℝ := (t₀ + T') / 2
    have ht₀_lt : t₀ < t₁ := by dsimp [t₁]; linarith
    have ht₁_lt : t₁ < P.T := by dsimp [t₁]; linarith
    let δ : ℝ := P.a * P.rescaleR t₁
    have hδ_pos : 0 < δ := mul_pos P.a_pos (P.rescaleR_pos ht₁_lt)
    let U : Set Spacetime3 := {x : Vec3 | TauCeti.PDE.cylRadius x < δ} ×ˢ Iio t₁
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_cylRadius_local continuous_const).prod isOpen_Iio
    have hev : swirlForce P α =ᶠ[𝓝 (x₀, t₀)] fun _ : Spacetime3 ↦ (0 : Vec3) := by
      refine Filter.eventually_of_mem (hU_open.mem_nhds ⟨by simp [hr₀, hδ_pos], ht₀_lt⟩) ?_
      rintro ⟨x, t⟩ ⟨hx : TauCeti.PDE.cylRadius x < δ, ht : t < t₁⟩
      have ht_lt : t < P.T := ht.trans ht₁_lt
      have hR_le : P.rescaleR t₁ ≤ P.rescaleR t := by
        rw [P.rescaleR_def, P.rescaleR_def]
        exact Real.sqrt_le_sqrt (by linarith)
      have hrad_le : TauCeti.PDE.cylRadius x ≤ P.a * P.rescaleR t :=
        hx.le.trans (mul_le_mul_of_nonneg_left hR_le P.a_pos.le)
      simp only [swirlForce_def, pureSwirlVec_def]
      split_ifs with h0
      · rfl
      · rw [forceAmp_inner ht_lt hrad_le, zero_smul]
    exact (contDiffAt_const (𝕜 := ℝ) (n := ∞)).congr_of_eventuallyEq hev
  · have hr₀_pos : 0 < TauCeti.PDE.cylRadius x₀ :=
      lt_of_le_of_ne (TauCeti.PDE.cylRadius_nonneg x₀) (Ne.symm hr₀)
    let U : Set Spacetime3 := {x : Vec3 | 0 < TauCeti.PDE.cylRadius x} ×ˢ Iio T'
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const continuous_cylRadius_local).prod isOpen_Iio
    have hrad_cd : ContDiffOn ℝ ∞ (fun z : Spacetime3 ↦ TauCeti.PDE.cylRadius z.1) U :=
      contDiffOn_cylRadius_pos.comp contDiffOn_fst (fun _ hz ↦ hz.1)
    have hF_cd : ContDiffOn ℝ ∞
        (fun z : Spacetime3 ↦ forceAmp P α (TauCeti.PDE.cylRadius z.1) z.2) U := by
      intro z hz
      have hU_nhds : U ∈ 𝓝 z := hU_open.mem_nhds hz
      have hrad_at : ContDiffAt ℝ ∞ (fun w : Spacetime3 ↦ TauCeti.PDE.cylRadius w.1) z :=
        hrad_cd.contDiffAt hU_nhds
      have hR_at : ContDiffAt ℝ ∞ (fun w : Spacetime3 ↦ P.rescaleR w.2) z :=
        (P.contDiffOn_rescaleR.contDiffAt (isOpen_Iio.mem_nhds (hz.2.trans hT'))).comp z
          contDiffAt_snd
      have hR_ne : P.rescaleR z.2 ≠ 0 := (P.rescaleR_pos (hz.2.trans hT')).ne'
      have harg_at : ContDiffAt ℝ ∞
          (fun w : Spacetime3 ↦ TauCeti.PDE.cylRadius w.1 / P.rescaleR w.2) z :=
        hrad_at.div hR_at hR_ne
      have hphi_at : ContDiffAt ℝ ∞
          (fun w : Spacetime3 ↦ P.scaledPhi (TauCeti.PDE.cylRadius w.1) w.2) z :=
        (P.contDiff_phi0.contDiffAt.comp z harg_at).div hR_at hR_ne
      have hh_at : ContDiffAt ℝ ∞
          (fun w : Spacetime3 ↦ P.scaledH (TauCeti.PDE.cylRadius w.1) w.2) z :=
        (P.contDiff_k.contDiffAt.comp z harg_at).div (hR_at.pow 3) (pow_ne_zero 3 hR_ne)
      have hdphi_at : ContDiffAt ℝ ∞
          (fun w : Spacetime3 ↦
            deriv (fun ρ ↦ P.scaledPhi ρ w.2) (TauCeti.PDE.cylRadius w.1)) z := by
        have hev_d : (fun w : Spacetime3 ↦
            deriv (fun ρ ↦ P.scaledPhi ρ w.2) (TauCeti.PDE.cylRadius w.1)) =ᶠ[𝓝 z]
            fun w : Spacetime3 ↦
              deriv P.phi0 (TauCeti.PDE.cylRadius w.1 / P.rescaleR w.2) / P.rescaleR w.2 ^ 2 :=
          Filter.eventually_of_mem hU_nhds fun w hw ↦ P.deriv_r_scaledPhi (hw.2.trans hT')
        have hd0 : ContDiff ℝ ∞ (deriv P.phi0) :=
          (contDiff_infty_iff_deriv.mp P.contDiff_phi0).2
        have hquot := (hd0.contDiffAt.comp z (hrad_at.div hR_at
          (P.rescaleR_pos (hz.2.trans hT')).ne')).div (hR_at.pow 2)
          (sq_pos_of_pos (P.rescaleR_pos (hz.2.trans hT'))).ne'
        exact hquot.congr_of_eventuallyEq hev_d
      have hrpow_at (p : ℝ) : ContDiffAt ℝ ∞
          (fun w : Spacetime3 ↦ TauCeti.PDE.cylRadius w.1 ^ p) z :=
        contDiffAt_infty.mpr fun _ ↦
          (Real.contDiffAt_rpow_const (p := p) (Or.inl hz.1.ne')).comp z
            (hrad_at.of_le (WithTop.coe_le_coe.mpr le_top))
      have ht1 : ContDiffAt ℝ ∞
          (fun w : Spacetime3 ↦
            -TauCeti.PDE.cylRadius w.1 ^ α * P.scaledH (TauCeti.PDE.cylRadius w.1) w.2) z :=
        (hrpow_at α).neg.mul hh_at
      have ht2 : ContDiffAt ℝ ∞
          (fun w : Spacetime3 ↦
            α ^ 2 * TauCeti.PDE.cylRadius w.1 ^ (α - 2) *
              P.scaledPhi (TauCeti.PDE.cylRadius w.1) w.2) z :=
        ((contDiffAt_const (𝕜 := ℝ) (n := ∞)).mul (hrpow_at (α - 2))).mul hphi_at
      have ht3 : ContDiffAt ℝ ∞
          (fun w : Spacetime3 ↦
            2 * α * TauCeti.PDE.cylRadius w.1 ^ (α - 1) *
              deriv (fun ρ ↦ P.scaledPhi ρ w.2) (TauCeti.PDE.cylRadius w.1)) z :=
        ((contDiffAt_const (𝕜 := ℝ) (n := ∞)).mul (hrpow_at (α - 1))).mul hdphi_at
      exact ((ht1.sub ht2).sub ht3).contDiffWithinAt
    exact (contDiffOn_pureSwirlVec_of_radial hF_cd (fun _ hz ↦ hz.1)).contDiffAt
      (hU_open.mem_nhds ⟨hr₀_pos, ht₀⟩)

/-- Spatial $C^\infty$ smoothness of $f(\cdot, t)$ on $\mathbb{R}^3$ for every $t < T$. -/
theorem contDiff_swirlForce_space {P : AnnularBump} (α : ℝ) {t : ℝ} (ht : t < P.T) :
    ContDiff ℝ ∞ (fun x : Vec3 ↦ swirlForce P α (x, t)) := by
  let T' : ℝ := (t + P.T) / 2
  have ht_lt : t < T' := by dsimp [T']; linarith
  have hT'_lt : T' < P.T := by dsimp [T']; linarith
  rw [contDiff_iff_contDiffAt]
  intro x
  have hmap : ContDiff ℝ ∞ (fun y : Vec3 ↦ (y, t)) := contDiff_id.prodMk contDiff_const
  exact ((contDiffOn_swirlForce_spacetime α hT'_lt).contDiffAt
    ((isOpen_univ.prod isOpen_Iio).mem_nhds
      ⟨mem_univ x, mem_Iio.mpr ht_lt⟩)).comp x hmap.contDiffAt

private lemma pureSwirlPressure_inner_eq {P : AnnularBump} {α r t : ℝ} (ht : t < P.T)
    (hr0 : 0 ≤ r) (hr : r ≤ P.a * P.rescaleR t) :
    pureSwirlPressure (fun ℓ ↦ swirlAmp P α ℓ t) r = P.beta ^ 2 * r ^ 2 / 2 := by
  have hcongr : ∀ ℓ ∈ uIcc (0 : ℝ) r,
      pureSwirlIntegrand (fun s ↦ swirlAmp P α s t) ℓ = P.beta ^ 2 * ℓ := by
    intro ℓ hℓ
    rw [uIcc_of_le hr0] at hℓ
    rw [pureSwirlIntegrand_def, swirlAmp_inner ht (hℓ.2.trans hr)]
    by_cases h0 : ℓ = 0
    · simp [h0]
    · rw [ite_eq_right h0]
      field_simp [h0]
  have hd : ∀ ℓ ∈ uIcc (0 : ℝ) r, HasDerivAt (fun x : ℝ ↦ P.beta ^ 2 * x ^ 2 / 2)
      (pureSwirlIntegrand (fun s ↦ swirlAmp P α s t) ℓ) ℓ := by
    intro ℓ hℓ
    rw [hcongr ℓ hℓ]
    have h := (((hasDerivAt_id ℓ).pow 2).const_mul (P.beta ^ 2)).div_const 2
    simpa only [Pi.pow_apply, id_eq, Nat.cast_ofNat] using
      h.congr_deriv (by simp only [id_eq, Nat.cast_ofNat]; ring)
  have hint : IntervalIntegrable (pureSwirlIntegrand (fun s ↦ swirlAmp P α s t)) volume 0 r :=
    (Continuous.intervalIntegrable (by fun_prop) 0 r).congr fun ℓ hℓ ↦
      (hcongr ℓ (uIoc_subset_uIcc hℓ)).symm
  rw [pureSwirlPressure_def, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  ring

private lemma contDiffAt_pureSwirlPressure_pos {P : AnnularBump} {α r t : ℝ} (hr : 0 < r)
    (ht : t < P.T) :
    ContDiffAt ℝ ∞ (fun ρ ↦ pureSwirlPressure (fun ℓ ↦ swirlAmp P α ℓ t) ρ) r ∧
      HasDerivAt (fun ρ ↦ pureSwirlPressure (fun ℓ ↦ swirlAmp P α ℓ t) ρ)
        (swirlAmp P α r t ^ 2 / r) r := by
  let r₀ : ℝ := r / 2
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; linarith
  have hr₀_lt : r₀ < r := by dsimp [r₀]; linarith
  have hcd_int : ContDiffOn ℝ ∞
      (fun ℓ ↦ pureSwirlIntegrand (fun s ↦ swirlAmp P α s t) ℓ) (Ioi 0) := by
    intro ℓ (hℓ : 0 < ℓ)
    have hev_i : pureSwirlIntegrand (fun s ↦ swirlAmp P α s t) =ᶠ[𝓝 ℓ]
        fun u ↦ swirlAmp P α u t ^ 2 / u :=
      Filter.eventually_of_mem (Ioi_mem_nhds hℓ) fun u (hu : 0 < u) ↦ by
        rw [pureSwirlIntegrand_def, ite_eq_right hu.ne']
    have hW := contDiffAt_swirlAmp_r (P := P) (α := α) hℓ ht
    exact (((hW.pow 2).div (contDiffAt_id (𝕜 := ℝ) (n := ∞)) hℓ.ne').congr_of_eventuallyEq
      hev_i).contDiffWithinAt
  have hsplit : ∀ ρ ∈ Ioi r₀,
      pureSwirlPressure (fun ℓ ↦ swirlAmp P α ℓ t) ρ =
        pureSwirlPressure (fun ℓ ↦ swirlAmp P α ℓ t) r₀ +
          ∫ ℓ in r₀..ρ, pureSwirlIntegrand (fun s ↦ swirlAmp P α s t) ℓ := by
    intro ρ (hρ : r₀ < ρ)
    rw [pureSwirlPressure_def, pureSwirlPressure_def]
    have hint1 : IntervalIntegrable
        (pureSwirlIntegrand (fun s ↦ swirlAmp P α s t)) volume 0 r₀ := by
      have hcont : ContinuousOn (pureSwirlIntegrand (fun s ↦ swirlAmp P α s t)) (uIcc 0 r₀) := by
        rw [uIcc_of_le hr₀_pos.le]
        intro ℓ hℓ
        by_cases h0 : ℓ = 0
        · have hev : pureSwirlIntegrand (fun s ↦ swirlAmp P α s t) =ᶠ[𝓝[Icc 0 r₀] 0]
              fun u ↦ P.beta ^ 2 * u := by
            filter_upwards [nhdsWithin_mono (0 : ℝ) Icc_subset_Ici_self
              (Icc_mem_nhdsGE (lt_min hr₀_pos (mul_pos P.a_pos (P.rescaleR_pos ht))))] with u hu
            rw [pureSwirlIntegrand_def, swirlAmp_inner ht (hu.2.trans (min_le_right _ _))]
            by_cases hu0 : u = 0
            · simp [hu0]
            · rw [ite_eq_right hu0]; field_simp [hu0]
          rw [h0]
          exact ((continuous_const.mul continuous_id).continuousWithinAt).congr_of_eventuallyEq
            hev (by simp [pureSwirlIntegrand_def])
        · have hℓ_pos : 0 < ℓ := lt_of_le_of_ne hℓ.1 (Ne.symm h0)
          exact ((hcd_int.continuousOn.continuousAt
            (isOpen_Ioi.mem_nhds hℓ_pos)).continuousWithinAt)
      exact hcont.intervalIntegrable
    have hint2 : IntervalIntegrable
        (pureSwirlIntegrand (fun s ↦ swirlAmp P α s t)) volume r₀ ρ :=
      (hcd_int.continuousOn.mono (fun u hu ↦ by
        rw [uIcc_of_le hρ.le] at hu
        exact hr₀_pos.trans_le hu.1)).intervalIntegrable
    exact (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
  have hev : (fun ρ ↦ pureSwirlPressure (fun ℓ ↦ swirlAmp P α ℓ t) ρ) =ᶠ[𝓝 r]
      fun ρ ↦ pureSwirlPressure (fun ℓ ↦ swirlAmp P α ℓ t) r₀ +
        ∫ ℓ in r₀..ρ, pureSwirlIntegrand (fun s ↦ swirlAmp P α s t) ℓ :=
    Filter.eventually_of_mem (Ioi_mem_nhds hr₀_lt) hsplit
  have hderiv_prim : ∀ ρ ∈ Ioi r₀,
      HasDerivAt (fun u ↦ ∫ ℓ in r₀..u, pureSwirlIntegrand (fun s ↦ swirlAmp P α s t) ℓ)
        (pureSwirlIntegrand (fun s ↦ swirlAmp P α s t) ρ) ρ := by
    intro ρ (hρ : r₀ < ρ)
    have hcont_at : ContinuousAt (pureSwirlIntegrand (fun s ↦ swirlAmp P α s t)) ρ :=
      hcd_int.continuousOn.continuousAt (isOpen_Ioi.mem_nhds (hr₀_pos.trans hρ))
    have hmeas : StronglyMeasurableAtFilter
        (pureSwirlIntegrand (fun s ↦ swirlAmp P α s t)) (𝓝 ρ) volume :=
      hcd_int.continuousOn.stronglyMeasurableAtFilter isOpen_Ioi ρ (hr₀_pos.trans hρ)
    have hint_at : IntervalIntegrable
        (pureSwirlIntegrand (fun s ↦ swirlAmp P α s t)) volume r₀ ρ :=
      (hcd_int.continuousOn.mono (fun u hu ↦ by
        rw [uIcc_of_le hρ.le] at hu
        exact hr₀_pos.trans_le hu.1)).intervalIntegrable
    exact intervalIntegral.integral_hasDerivAt_right hint_at hmeas hcont_at
  have hcd_prim : ContDiffAt ℝ ∞
      (fun u ↦ ∫ ℓ in r₀..u, pureSwirlIntegrand (fun s ↦ swirlAmp P α s t) ℓ) r := by
    have hcd_on : ContDiffOn ℝ ∞
        (fun u ↦ ∫ ℓ in r₀..u, pureSwirlIntegrand (fun s ↦ swirlAmp P α s t) ℓ) (Ioi r₀) := by
      rw [contDiffOn_infty]
      intro n
      cases n with
      | zero =>
        rw [Nat.cast_zero, contDiffOn_zero]
        exact fun u hu ↦ (hderiv_prim u hu).continuousAt.continuousWithinAt
      | succ n =>
        rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
        refine ⟨fun u hu ↦ (hderiv_prim u hu).differentiableAt.differentiableWithinAt,
          fun h ↦ absurd h WithTop.coe_ne_top, ?_⟩
        have heq_d : EqOn
            (deriv (fun u ↦ ∫ ℓ in r₀..u, pureSwirlIntegrand (fun s ↦ swirlAmp P α s t) ℓ))
            (pureSwirlIntegrand (fun s ↦ swirlAmp P α s t)) (Ioi r₀) :=
          fun u hu ↦ (hderiv_prim u hu).deriv
        exact ((hcd_int.mono (Ioi_subset_Ioi hr₀_pos.le)).of_le
          (WithTop.coe_le_coe.mpr le_top)).congr heq_d
    exact hcd_on.contDiffAt (isOpen_Ioi.mem_nhds hr₀_lt)
  refine ⟨((contDiffAt_const (𝕜 := ℝ) (n := ∞)).add hcd_prim).congr_of_eventuallyEq hev, ?_⟩
  have hd_r : HasDerivAt
      (fun ρ ↦ pureSwirlPressure (fun ℓ ↦ swirlAmp P α ℓ t) r₀ +
        ∫ ℓ in r₀..ρ, pureSwirlIntegrand (fun s ↦ swirlAmp P α s t) ℓ)
      (swirlAmp P α r t ^ 2 / r) r := by
    have h := (hasDerivAt_const r (pureSwirlPressure (fun ℓ ↦ swirlAmp P α ℓ t) r₀)).add
      (hderiv_prim r hr₀_lt)
    have hval : (0 : ℝ) + pureSwirlIntegrand (fun s ↦ swirlAmp P α s t) r =
        swirlAmp P α r t ^ 2 / r := by
      simp [pureSwirlIntegrand_def, hr.ne']
    rwa [hval] at h
  exact hd_r.congr_of_eventuallyEq hev

/-- Spatial $C^\infty$ smoothness of the radial pressure $P(\cdot, t)$ on $\mathbb{R}^3$ for
every $t < T$. -/
theorem contDiff_swirlPress_space {P : AnnularBump} (α : ℝ) {t : ℝ} (ht : t < P.T) :
    ContDiff ℝ ∞ (fun x : Vec3 ↦ swirlPress P α (x, t)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hr : TauCeti.PDE.cylRadius x = 0
  · let δ : ℝ := P.a * P.rescaleR t
    have hδ_pos : 0 < δ := mul_pos P.a_pos (P.rescaleR_pos ht)
    let U : Set Vec3 := {y : Vec3 | TauCeti.PDE.cylRadius y < δ}
    have hU_open : IsOpen U := isOpen_lt continuous_cylRadius_local continuous_const
    have hev : (fun y : Vec3 ↦ swirlPress P α (y, t)) =ᶠ[𝓝 x]
        fun y : Vec3 ↦ P.beta ^ 2 * (y 0 ^ 2 + y 1 ^ 2) / 2 := by
      refine Filter.eventually_of_mem (hU_open.mem_nhds (by simp [U, hr, hδ_pos])) ?_
      intro y (hy : TauCeti.PDE.cylRadius y < δ)
      dsimp only
      rw [swirlPress_def, pureSwirlPressure_inner_eq ht (TauCeti.PDE.cylRadius_nonneg y) hy.le,
        TauCeti.PDE.cylRadius_sq]
    have hpoly : ContDiff ℝ ∞ (fun y : Vec3 ↦ P.beta ^ 2 * (y 0 ^ 2 + y 1 ^ 2) / 2) :=
      ((contDiff_const (c := P.beta ^ 2)).mul
        (((contDiff_coord 0).pow 2).add ((contDiff_coord 1).pow 2))).div_const 2
    exact hpoly.contDiffAt.congr_of_eventuallyEq hev
  · have hr_pos : 0 < TauCeti.PDE.cylRadius x :=
      lt_of_le_of_ne (TauCeti.PDE.cylRadius_nonneg x) (Ne.symm hr)
    exact (contDiffAt_pureSwirlPressure_pos hr_pos ht).1.comp x
      (contDiffOn_cylRadius_pos.contDiffAt
        ((isOpen_lt continuous_const continuous_cylRadius_local).mem_nhds hr_pos))

/-- The pure-swirl triple `(swirlVel P α, swirlPress P α, swirlForce P α)` is a classical
solution of the forced Navier--Stokes system `\eqref{eq:NS}`--`\eqref{eq:boundary}` (and of the
forced Stokes system with zero pressure) on $D \times [0, T)$. -/
theorem swirl_isClassicalNS_and_Stokes {P : AnnularBump} {α : ℝ} :
    IsClassicalNSOnCylinder (Ico 0 P.T) (swirlForce P α) (swirlVel P α) (swirlPress P α) ∧
    IsClassicalStokesOnCylinder (Ico 0 P.T) (swirlForce P α) (swirlVel P α) (fun _ ↦ 0) := by
  refine pureSwirl_reduces_NS_and_Stokes
    (fun t ht ↦ (contDiff_swirlVel_space α ht.2).contDiffOn.of_le (by simp))
    (fun t ht ↦ ((contDiff_swirlPress_space α ht.2).differentiable (by simp)).differentiableOn)
    (fun t ht x _ ↦
      ((contDiffOn_swirlVel_spacetime α (show (t + P.T) / 2 < P.T by linarith [ht.2])).contDiffAt
        ((isOpen_univ.prod isOpen_Iio).mem_nhds
          ⟨mem_univ x, mem_Iio.mpr (by dsimp; linarith [ht.2])⟩)).differentiableAt
        (by simp) |>.comp t (differentiableAt_const x |>.prodMk differentiableAt_id))
    (fun t ht x _ hr ↦ ?_)
    (fun _ ht _ hr ↦ (contDiffAt_swirlAmp_r hr.1 ht.2).of_le (by simp))
    (fun t ht r _ ↦ ((P.contDiffOn_scaledPhi.contDiffAt ((isOpen_univ.prod isOpen_Iio).mem_nhds
      ⟨mem_univ r, mem_Iio.mpr ht.2⟩)).differentiableAt
      (by simp) |>.comp t
      (differentiableAt_const r |>.prodMk differentiableAt_id)).const_mul (r ^ α)
      |>.add_const (P.beta * r))
    (fun _ ht _ hr ↦ (contDiffAt_pureSwirlPressure_pos hr.1 ht.2).2)
    (fun _ ht _ hr ↦ swirlAmp_pde hr.1 ht.2)
    (fun _ ht ↦ swirlAmp_one_eq_zero ht.1 ht.2)
    (fun _ ht ↦ ⟨univ, isOpen_univ, subset_univ _,
      ((contDiff_swirlVel_space α ht.2).differentiable (by simp)).differentiableOn⟩)
  have htT : t < P.T := ht.2
  have hv_axis_t : (fun s ↦ pureSwirlVec (fun r ↦ swirlAmp P α r s) x) = fun _ ↦ (0 : Vec3) :=
    funext fun s ↦ by
      ext i; fin_cases i <;> simp [pureSwirlVec_def, hr]
  have hf_axis : pureSwirlVec (fun r ↦ forceAmp P α r t) x = 0 := by
    ext i; fin_cases i <;> simp [pureSwirlVec_def, hr]
  let δ : ℝ := P.a * P.rescaleR t
  have hδ_pos : 0 < δ := mul_pos P.a_pos (P.rescaleR_pos htT)
  let U : Set Vec3 := {y : Vec3 | TauCeti.PDE.cylRadius y < δ}
  have hU_open : IsOpen U := isOpen_lt continuous_cylRadius_local continuous_const
  have hxU : x ∈ U := by simp [U, hr, hδ_pos]
  let vLin : Vec3 → Vec3 := fun y ↦ WithLp.toLp 2 ![-P.beta * y 1, P.beta * y 0, 0]
  have hv_eq : (fun y ↦ pureSwirlVec (fun r ↦ swirlAmp P α r t) y) =ᶠ[𝓝 x] vLin :=
    Filter.eventually_of_mem (hU_open.mem_nhds hxU) fun y (hy : TauCeti.PDE.cylRadius y < δ) ↦
      pureSwirlVec_linear_of_swirlAmp_inner htT hy.le
  have hlap_zero : Δ (fun y ↦ pureSwirlVec (fun r ↦ swirlAmp P α r t) y) x = 0 := by
    have hvLin_cd : ContDiff ℝ ∞ vLin := by
      refine ((EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff).comp ?_
      rw [contDiff_pi]; intro i; fin_cases i
      · exact (contDiff_const (c := -P.beta)).mul (contDiff_coord 1)
      · exact (contDiff_const (c := P.beta)).mul (contDiff_coord 0)
      · exact contDiff_const
    let hb : OrthonormalBasis (Fin 3) ℝ Vec3 := EuclideanSpace.basisFun (Fin 3) ℝ
    have hdiff_fderiv_lin : DifferentiableAt ℝ (fderiv ℝ vLin) x :=
      ((contDiff_infty_iff_fderiv.mp hvLin_cd).2.differentiable (by simp)).differentiableAt
    have hdiff_fderiv :
        DifferentiableAt ℝ (fderiv ℝ (fun y ↦ pureSwirlVec (fun r ↦ swirlAmp P α r t) y)) x :=
      hdiff_fderiv_lin.congr_of_eventuallyEq hv_eq.fderiv
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply hb hdiff_fderiv]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hev_j : (fun y ↦
        fderiv ℝ (fun y ↦ pureSwirlVec (fun r ↦ swirlAmp P α r t) y) y (hb j)) =ᶠ[𝓝 x]
        fun y ↦ fderiv ℝ vLin y (hb j) :=
      hv_eq.fderiv.mono fun y hy ↦ congrArg (fun L : Vec3 →L[ℝ] Vec3 ↦ L (hb j)) hy
    rw [hev_j.fderiv_eq]
    have hconst : (fun y ↦ fderiv ℝ vLin y (hb j)) = fun _ ↦ fderiv ℝ vLin x (hb j) := by
      have hdiff_at (w : Vec3) : DifferentiableAt ℝ vLin w :=
        (hvLin_cd.differentiable (by simp)).differentiableAt
      have hev_line (w : Vec3) : (fun s : ℝ ↦ vLin (w + s • hb j)) =
          fun s : ℝ ↦ vLin w + s • vLin (hb j) := by
        ext s k; fin_cases k <;> simp [vLin, PiLp.add_apply, PiLp.smul_apply] <;> ring
      have hval (w : Vec3) : fderiv ℝ vLin w (hb j) = vLin (hb j) := by
        have harg : HasDerivAt (fun s : ℝ ↦ w + s • hb j) (hb j) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (hb j)).const_add w
        have hfw : HasFDerivAt vLin (fderiv ℝ vLin w) (w + (0 : ℝ) • hb j) := by
          simpa using (hdiff_at w).hasFDerivAt
        have hd1 : HasDerivAt (fun s : ℝ ↦ vLin (w + s • hb j)) (fderiv ℝ vLin w (hb j)) 0 :=
          hfw.comp_hasDerivAt 0 harg
        have hd2 : HasDerivAt (fun s : ℝ ↦ vLin w + s • vLin (hb j)) (vLin (hb j)) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (vLin (hb j))).const_add (vLin w)
        rw [hev_line w] at hd1
        exact hd1.unique hd2
      ext z i
      rw [hval z, hval x]
    rw [hconst, fderiv_const_apply, zero_apply]
  have hp_eq : (fun y ↦ pureSwirlPressure (fun r ↦ swirlAmp P α r t) (TauCeti.PDE.cylRadius y))
      =ᶠ[𝓝 x] fun y : Vec3 ↦ P.beta ^ 2 * (y 0 ^ 2 + y 1 ^ 2) / 2 :=
    Filter.eventually_of_mem (hU_open.mem_nhds hxU) fun y (hy : TauCeti.PDE.cylRadius y < δ) ↦ by
      dsimp only
      rw [pureSwirlPressure_inner_eq htT (TauCeti.PDE.cylRadius_nonneg y) hy.le,
        TauCeti.PDE.cylRadius_sq]
  have hgrad_p_zero :
      ∇ (fun y ↦ pureSwirlPressure (fun r ↦ swirlAmp P α r t) (TauCeti.PDE.cylRadius y)) x = 0 := by
    have hx01 : x 0 = 0 ∧ x 1 = 0 := by
      by_contra h
      push Not at h
      have hpos := (TauCeti.PDE.cylRadius_pos_iff x).mpr (by tauto)
      linarith
    have hfd : HasFDerivAt (fun y : Vec3 ↦ P.beta ^ 2 * (y 0 ^ 2 + y 1 ^ 2) / 2)
        (0 : Vec3 →L[ℝ] ℝ) x := by
      have hd0 : HasFDerivAt (fun y : Vec3 ↦ y 0 ^ 2) (0 : Vec3 →L[ℝ] ℝ) x := by
        simpa [hx01.1] using ((EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt (x := x)).pow 2
      have hd1 : HasFDerivAt (fun y : Vec3 ↦ y 1 ^ 2) (0 : Vec3 →L[ℝ] ℝ) x := by
        simpa [hx01.2] using ((EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt (x := x)).pow 2
      have heq_f : (fun y : Vec3 ↦ P.beta ^ 2 * (y 0 ^ 2 + y 1 ^ 2) / 2) =
          fun y : Vec3 ↦ (P.beta ^ 2 / 2) * (y 0 ^ 2 + y 1 ^ 2) := by
        ext y; ring
      rw [heq_f]
      simpa using (hd0.add hd1).const_mul (P.beta ^ 2 / 2)
    rw [gradient, hp_eq.fderiv_eq, hfd.fderiv, map_zero]
  have hconv_zero : TauCeti.PDE.directionalConvection (pureSwirlVec (fun r ↦ swirlAmp P α r t))
      (pureSwirlVec (fun r ↦ swirlAmp P α r t)) x = 0 := by
    rw [TauCeti.PDE.directionalConvection_apply]
    have hv0 : pureSwirlVec (fun r ↦ swirlAmp P α r t) x = 0 := by
      ext i; fin_cases i <;> simp [pureSwirlVec_def, hr]
    rw [hv0, map_zero]
  refine ⟨?_, hconv_zero⟩
  rw [hv_axis_t, deriv_const, hlap_zero, hgrad_p_zero, hf_axis]
  simp

end Papers.arxiv_2608_11553
