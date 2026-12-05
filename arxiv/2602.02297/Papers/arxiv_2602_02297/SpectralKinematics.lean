module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicos Makris, "Spectral Analysis of
   Brownian Motion with its Rheological Analogues", arXiv:2602.02297 (v1),
   https://arxiv.org/abs/2602.02297. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Papers.arxiv_2602_02297.LaplaceUniqueness
import TauCeti.Analysis.Fourier.ExpNegAbs

/-!
# Kinematic and Spectral Identities for Brownian Motion

Formalizes the kinematic and spectral identities for Brownian motion of probe microspheres of
mass `m` and radius `R` in a fluid of shear viscosity `η` at temperature `T` (equations (1)–(17)
and (21) of Nicos Makris, *Spectral Analysis of Brownian Motion with its Rheological Analogues*,
`arXiv:2602.02297v1`).

## Main declarations

* `Papers.arxiv_2602_02297.ensembleVelCorr`, `ensembleMSD`, `hasDerivAt_ensembleMSD`,
  `deriv_ensembleMSD_zero`, `langevin_div_mass_iff`: ensemble velocity correlation, ensemble MSD
  and its derivative, and mass-normalized Langevin equation (Eqs. (1)–(3), (5), (8)).
* `Papers.arxiv_2602_02297.stokesDrag`, `dissipationTime`, `distributedInertance`,
  `ornsteinMSD`, `einsteinMSD`, `ornsteinMSD_tendsto_einstein_ratio`, `viscousVACF`,
  `viscousFluidPSD`: physical parameters, Ornstein and Einstein MSDs and their long-time diffusive
  ratio limit, viscous VACF, and Lorentzian PSD (Eqs. (2)–(5), (11)–(12), (15)).
* `Papers.arxiv_2602_02297.laplaceTransform_deriv`, `laplaceTransform_second_deriv`,
  `laplaceTransform_vacf_eq_half_second_deriv`, `vacf_eq_half_second_deriv_of_laplace`,
  `vacf_eq_half_second_deriv`, `realLaplaceTransform_viscousVACF`,
  `realLaplaceTransform_ornsteinMSD_eq`: Laplace-domain differentiation identities via
  `LaplaceTransform.realLaplaceTransform`, Lerch-uniqueness inversion yielding
  `⟨v(0)v(t)⟩ = (1/2) d²⟨Δr²(t)⟩/dt²`, and Ornstein MSD verification (Eqs. (6)–(10)).
* `Papers.arxiv_2602_02297.twoSidedFourier`, `twoSidedFourier_add`,
  `twoSidedFourier_const_mul`, `twoSidedFourier_deriv`, `twoSidedFourier_second_deriv`,
  `twoSidedFourier_third_deriv`, `twoSidedFourier_inversion`: two-sided Fourier transform, its
  differentiation identities, and Fourier inversion.
* `Papers.arxiv_2602_02297.oneSidedFourier`, `unnormalizedOneSidedFourier`,
  `twoSidedEvenPSD_eq_two_re_oneSidedFourier`, `oneSidedFourier_viscousVACF`,
  `re_unnormalizedOneSidedFourier_viscousVACF`, `twoSidedEvenPSD_viscousVACF`: one-sided and
  two-sided spectral evaluations (Eqs. (13)–(17)).

## Formalization notes

* Eq. (13) omits `1 / (2π)` and retains `τ` in the numerator (`oneSidedFourier_viscousVACF`).
* Eq. (15) omits `1 / (2π)` relative to its integral (`twoSidedEvenPSD_viscousVACF`).
* Eq. (17) prints `6πkη` instead of `6πRη` (`re_unnormalizedOneSidedFourier_viscousVACF`).
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Real Topology

namespace Papers.arxiv_2602_02297

/-! ### Physical Parameters, Mean-Square Displacement, and Autocorrelation -/

/-- Ensemble-average velocity correlation
`⟨v(ξ)v(ξ + t)⟩ = (1/M) ∑_{j=1}^{M} v_j(ξ) v_j(ξ + t)` (Eq. (1)). -/
@[expose] def ensembleVelCorr (M : ℕ) (v : Fin M → ℝ → ℝ) (ξ t : ℝ) : ℝ :=
  (1 / (M : ℝ)) * ∑ j : Fin M, v j ξ * v j (ξ + t)

/-- Ensemble-average mean-square displacement
`⟨Δr²(t)⟩ = (1/M) ∑_{j=1}^{M} (r_j(t) - r_j(0))²` (Eq. (5)). -/
@[expose] def ensembleMSD (M : ℕ) (r : Fin M → ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / (M : ℝ)) * ∑ j : Fin M, (r j t - r j 0) ^ 2

theorem ensembleVelCorr_def (M : ℕ) (v : Fin M → ℝ → ℝ) (ξ t : ℝ) :
    ensembleVelCorr M v ξ t = (1 / (M : ℝ)) * ∑ j : Fin M, v j ξ * v j (ξ + t) := rfl
theorem ensembleMSD_def (M : ℕ) (r : Fin M → ℝ → ℝ) (t : ℝ) :
    ensembleMSD M r t = (1 / (M : ℝ)) * ∑ j : Fin M, (r j t - r j 0) ^ 2 := rfl

@[simp]
theorem ensembleMSD_zero (M : ℕ) (r : Fin M → ℝ → ℝ) : ensembleMSD M r 0 = 0 := by
  simp [ensembleMSD_def]

/-- Time derivative of the ensemble-average mean-square displacement (Eq. (8)). -/
theorem hasDerivAt_ensembleMSD (M : ℕ) {r r' : Fin M → ℝ → ℝ} {t : ℝ}
    (hderiv : ∀ j, HasDerivAt (r j) (r' j t) t) :
    HasDerivAt (ensembleMSD M r) ((2 / (M : ℝ)) * ∑ j : Fin M, (r j t - r j 0) * r' j t) t := by
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin M)),
      HasDerivAt (fun x : ℝ ↦ (r j x - r j 0) ^ 2)
        (2 * (r j t - r j 0) ^ (2 - 1) * r' j t) t := fun j _ ↦
    ((hderiv j).sub_const (r j 0)).pow 2
  refine ((HasDerivAt.fun_sum hterm).const_mul (1 / (M : ℝ))).congr_deriv ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Nat.reduceSub, pow_one]; ring

/-- The time derivative of `ensembleMSD` vanishes at `t = 0` (Eq. (8)). -/
theorem deriv_ensembleMSD_zero (M : ℕ) {r r' : Fin M → ℝ → ℝ}
    (hderiv : ∀ j, HasDerivAt (r j) (r' j 0) 0) :
    deriv (ensembleMSD M r) 0 = 0 := by
  rw [(hasDerivAt_ensembleMSD M hderiv).deriv]; simp

/-- Stokes viscous drag coefficient `ζ = 6πRη`. -/
@[expose] def stokesDrag (R η : ℝ) : ℝ := 6 * Real.pi * R * η
/-- Dissipation (momentum relaxation) time `τ = m / (6πRη)`. -/
@[expose] def dissipationTime (m R η : ℝ) : ℝ := m / (6 * Real.pi * R * η)
/-- Distributed inertance `m_R = m / (6πR)`. -/
@[expose] def distributedInertance (m R : ℝ) : ℝ := m / (6 * Real.pi * R)
/-- Ornstein's all-time-scale mean-square displacement `⟨Δr²(t)⟩` in a viscous fluid. -/
@[expose] def ornsteinMSD (N : ℕ) (kB T R η τ t : ℝ) : ℝ :=
  (N * kB * T) / (3 * Real.pi * R * η) * (t - τ * (1 - Real.exp (-t / τ)))
/-- Einstein's long-time diffusive mean-square displacement `⟨Δr²(t)⟩ = 2 N D t`. -/
@[expose] def einsteinMSD (N : ℕ) (D t : ℝ) : ℝ := 2 * N * D * t
/-- One-sided velocity autocorrelation function `⟨v(0)v(t)⟩ = (N k_B T / m) exp(-t / τ)`. -/
@[expose] def viscousVACF (N : ℕ) (kB T m τ t : ℝ) : ℝ :=
  (N * kB * T) / m * Real.exp (-t / τ)
/-- Power spectral density `S(ω) = (N k_B T / (3πRη)) / (1 + (ωτ)²)` in a viscous fluid. -/
@[expose] def viscousFluidPSD (N : ℕ) (kB T R η τ ω : ℝ) : ℝ :=
  (N * kB * T) / (3 * Real.pi * R * η) * (1 / (1 + (ω * τ) ^ 2))

theorem stokesDrag_def (R η : ℝ) : stokesDrag R η = 6 * Real.pi * R * η := rfl
theorem dissipationTime_def (m R η : ℝ) : dissipationTime m R η = m / (6 * Real.pi * R * η) := rfl
theorem distributedInertance_def (m R : ℝ) :
    distributedInertance m R = m / (6 * Real.pi * R) := rfl
theorem ornsteinMSD_def (N : ℕ) (kB T R η τ t : ℝ) :
    ornsteinMSD N kB T R η τ t =
      (N * kB * T) / (3 * Real.pi * R * η) * (t - τ * (1 - Real.exp (-t / τ))) := rfl
theorem einsteinMSD_def (N : ℕ) (D t : ℝ) : einsteinMSD N D t = 2 * N * D * t := rfl
theorem viscousVACF_def (N : ℕ) (kB T m τ t : ℝ) :
    viscousVACF N kB T m τ t = (N * kB * T) / m * Real.exp (-t / τ) := rfl
theorem viscousFluidPSD_def (N : ℕ) (kB T R η τ ω : ℝ) :
    viscousFluidPSD N kB T R η τ ω =
      (N * kB * T) / (3 * Real.pi * R * η) * (1 / (1 + (ω * τ) ^ 2)) := rfl

/-- Product of dissipation time and Stokes drag equals the particle mass `m`. -/
theorem dissipationTime_mul_stokesDrag (m : ℝ) {R η : ℝ} (hR : R ≠ 0) (hη : η ≠ 0) :
    dissipationTime m R η * stokesDrag R η = m := by
  rw [dissipationTime_def, stokesDrag_def]; have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp

/-- Ratio of distributed inertance `m_R` to viscosity `η` equals the dissipation time `τ`. -/
theorem distributedInertance_div_viscosity (m R η : ℝ) :
    distributedInertance m R / η = dissipationTime m R η := by
  rw [distributedInertance_def, dissipationTime_def]; ring

/-- Equivalence between the force-balance Langevin equation `m v' = -ζ v + f_R` and its
mass-normalized form `v' + (1/τ) v = f_R / m` (Eqs. (2)–(3)). -/
theorem langevin_div_mass_iff {m R η : ℝ} (hm : m ≠ 0) (hR : R ≠ 0) (hη : η ≠ 0)
    (v v' fR : ℝ) :
    m * v' = -stokesDrag R η * v + fR ↔ v' + (1 / dissipationTime m R η) * v = fR / m := by
  let τ := dissipationTime m R η
  have hmul : τ * stokesDrag R η = m := dissipationTime_mul_stokesDrag m hR hη
  have hτ : τ ≠ 0 := fun h0 ↦ hm (by simpa [h0] using hmul.symm)
  have hcancel : m * ((1 / τ) * v) = stokesDrag R η * v := by
    calc m * ((1 / τ) * v) = (τ * stokesDrag R η) * ((1 / τ) * v) := by rw [hmul]
      _ = (τ * (1 / τ)) * (stokesDrag R η * v) := by ring
      _ = stokesDrag R η * v := by rw [mul_one_div_cancel hτ, one_mul]
  constructor <;> intro h
  · have h1 : m * (v' + (1 / τ) * v) = fR := by rw [mul_add, hcancel]; linarith
    rw [← h1, mul_div_cancel_left₀ _ hm]
  · have h1 := congrArg (m * ·) h
    rw [mul_div_cancel₀ fR hm, mul_add, hcancel] at h1; linarith

@[simp]
theorem ornsteinMSD_zero (N : ℕ) (kB T R η τ : ℝ) : ornsteinMSD N kB T R η τ 0 = 0 := by
  simp [ornsteinMSD_def]

private lemma hasDerivAt_exp_neg_div (τ t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (-x / τ)) (Real.exp (-t / τ) * (-1 / τ)) t := by
  simpa [Function.comp_def] using
    (Real.hasDerivAt_exp (-t / τ)).comp t (by simpa using (hasDerivAt_id t).neg.div_const τ)

/-- First time derivative of Ornstein's mean-square displacement (Eq. (11)). -/
theorem hasDerivAt_ornsteinMSD (N : ℕ) (kB T R η : ℝ) {τ : ℝ} (hτ : τ ≠ 0) (t : ℝ) :
    HasDerivAt (ornsteinMSD N kB T R η τ)
      ((N * kB * T) / (3 * Real.pi * R * η) * (1 - Real.exp (-t / τ))) t := by
  have hinner := (hasDerivAt_id t).sub
    (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_exp_neg_div τ t)).const_mul τ)
  exact (hinner.const_mul ((N * kB * T) / (3 * Real.pi * R * η))).congr_deriv (by field_simp; ring)

/-- The time derivative of Ornstein's mean-square displacement vanishes at `t = 0` (Eq. (11)). -/
theorem deriv_ornsteinMSD_zero (N : ℕ) (kB T R η : ℝ) {τ : ℝ} (hτ : τ ≠ 0) :
    deriv (ornsteinMSD N kB T R η τ) 0 = 0 := by
  rw [(hasDerivAt_ornsteinMSD N kB T R η hτ 0).deriv]; simp

/-- Second time derivative of Ornstein's mean-square displacement. -/
theorem hasDerivAt_deriv_ornsteinMSD (N : ℕ) (kB T R η : ℝ) {τ : ℝ} (hτ : τ ≠ 0) (t : ℝ) :
    HasDerivAt (deriv (ornsteinMSD N kB T R η τ))
      ((N * kB * T) / (3 * Real.pi * R * η * τ) * Real.exp (-t / τ)) t := by
  rw [show deriv (ornsteinMSD N kB T R η τ) =
      fun x : ℝ ↦ (N * kB * T) / (3 * Real.pi * R * η) * (1 - Real.exp (-x / τ)) from
    funext fun x ↦ (hasDerivAt_ornsteinMSD N kB T R η hτ x).deriv]
  exact (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_exp_neg_div τ t)).const_mul
    ((N * kB * T) / (3 * Real.pi * R * η))).congr_deriv (by field_simp; ring)

/-- Half the second time derivative of Ornstein's mean-square displacement equals the
exponential velocity autocorrelation function `(N k_B T / m) exp(-t / τ)` (Eq. (12)). -/
theorem vacf_from_ornsteinMSD (N : ℕ) (kB T : ℝ) {R η m : ℝ}
    (hR : R ≠ 0) (hη : η ≠ 0) (hm : m ≠ 0) (t : ℝ) :
    (1 / 2 : ℝ) * deriv (deriv (ornsteinMSD N kB T R η (dissipationTime m R η))) t =
      viscousVACF N kB T m (dissipationTime m R η) t := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hτ : dissipationTime m R η ≠ 0 := by
    rw [dissipationTime_def]
    exact div_ne_zero hm (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpi) hR) hη)
  rw [(hasDerivAt_deriv_ornsteinMSD N kB T R η hτ t).deriv, viscousVACF_def, dissipationTime_def]
  field_simp; ring

/-- Einstein's long-time diffusive mean-square displacement `2 N D t` yields an identically
zero velocity autocorrelation function upon taking half the second derivative. -/
theorem vacf_from_einsteinMSD (N : ℕ) (D t : ℝ) :
    (1 / 2 : ℝ) * deriv (deriv (einsteinMSD N D)) t = 0 := by
  have h1 : deriv (einsteinMSD N D) = fun _ : ℝ ↦ 2 * N * D := funext fun x ↦
    ((hasDerivAt_id x).const_mul (2 * N * D)).congr_deriv (mul_one _) |>.deriv
  rw [h1]; simp

/-- Ornstein's all-time-scale mean-square displacement approaches Einstein's long-time diffusive
regime `2 N D t` with Stokes–Einstein diffusivity `D = k_B T / (6πRη)` as `t → ∞`. -/
theorem ornsteinMSD_tendsto_einstein_ratio (N : ℕ) {kB T R η τ : ℝ}
    (hN : 0 < (N : ℝ)) (hkB : 0 < kB) (hT : 0 < T) (hR : 0 < R) (hη : 0 < η) (hτ : 0 < τ) :
    let D := kB * T / (6 * Real.pi * R * η)
    Tendsto (fun t : ℝ ↦ ornsteinMSD N kB T R η τ t / einsteinMSD N D t) atTop (𝓝 1) := by
  intro D
  have hev : (fun t : ℝ ↦ ornsteinMSD N kB T R η τ t / einsteinMSD N D t) =ᶠ[atTop]
      fun t : ℝ ↦ 1 - (τ / t) * (1 - Real.exp (-t / τ)) := by
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t ht
    have ht0 : t ≠ 0 := ht.ne'
    have hN0 : (N : ℝ) ≠ 0 := hN.ne'
    have hkB0 : kB ≠ 0 := hkB.ne'
    have hT0 : T ≠ 0 := hT.ne'
    have hR0 : R ≠ 0 := hR.ne'
    have hη0 : η ≠ 0 := hη.ne'
    have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
    rw [ornsteinMSD_def, einsteinMSD_def]
    dsimp [D]
    field_simp
    ring
  have h_inv : Tendsto (fun t : ℝ ↦ τ / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h_exp : Tendsto (fun t : ℝ ↦ Real.exp (-t / τ)) atTop (𝓝 0) := by
    rw [show (fun t : ℝ ↦ Real.exp (-t / τ)) =
        (fun x ↦ Real.exp (-x)) ∘ (fun t ↦ (1 / τ) * t) by
      ext t; simp [div_eq_mul_inv, mul_comm]]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (div_pos one_pos hτ))
  have h_lim : Tendsto (fun t : ℝ ↦ 1 - (τ / t) * (1 - Real.exp (-t / τ))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (h_inv.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h_exp))
  exact Tendsto.congr' hev.symm h_lim

/-! ### One-Sided Laplace Transform and MSD–VACF Identity (Eqs. (6)–(10)) -/

/-- Laplace transform of a first derivative: `ℒ{f'}(s) = s ℒ{f}(s) - f(0)`. -/
theorem laplaceTransform_deriv {f f' : ℝ → ℝ} {s : ℝ}
    (hcont : ContinuousOn f (Ici 0))
    (hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (f' t) t)
    (htend : Tendsto (fun t ↦ Real.exp (-s * t) * f t) atTop (𝓝 0))
    (hint_f : IntegrableOn (fun t ↦ Real.exp (-s * t) * f t) (Ioi 0))
    (hint_f' : IntegrableOn (fun t ↦ Real.exp (-s * t) * f' t) (Ioi 0)) :
    LaplaceTransform.realLaplaceTransform f' s =
      s * LaplaceTransform.realLaplaceTransform f s - f 0 := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (-s * t) * f t
  let g' : ℝ → ℝ := fun t ↦ Real.exp (-s * t) * f' t - s * (Real.exp (-s * t) * f t)
  have hg'_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt g (g' t) t := fun t ht ↦ by
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-s * x)) (Real.exp (-s * t) * (-s)) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-s * t)).comp t
        (((hasDerivAt_id t).const_mul (-s)).congr_deriv (mul_one (-s)))
    convert hexp.mul (hderiv t ht) using 1; dsimp [g']; ring
  have hg'_int : IntegrableOn g' (Ioi 0) := hint_f'.sub (hint_f.const_mul s)
  have htend_ftc : Tendsto (fun b : ℝ ↦ ∫ t in (0 : ℝ)..b, g' t) atTop (𝓝 (-f 0)) := by
    have hev : (fun b : ℝ ↦ ∫ t in (0 : ℝ)..b, g' t) =ᶠ[atTop] fun b ↦ g b - g 0 := by
      filter_upwards [Ioi_mem_atTop (0 : ℝ)] with b hb
      have hb0 : (0 : ℝ) ≤ b := le_of_lt hb
      have hexp_cont : Continuous (fun x : ℝ ↦ Real.exp (-s * x)) := by fun_prop
      have htendb : Tendsto g (𝓝[<] b) (𝓝 (g b)) := by
        have hmem : Icc (0 : ℝ) b ∈ 𝓝[<] b := Filter.mem_of_superset
          (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Ioi_mem_nhds hb)))
          (fun x hx ↦ ⟨le_of_lt hx.2, le_of_lt hx.1⟩)
        exact (hexp_cont.continuousWithinAt.mul
          ((hcont.mono Icc_subset_Ici_self).continuousWithinAt (right_mem_Icc.mpr hb0))).mono_left
          (nhdsWithin_le_of_mem hmem)
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hb
        (fun x hx ↦ hg'_deriv x hx.1)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb0).mpr
          (hg'_int.mono_set Ioc_subset_Ioi_self))
        ((hexp_cont.continuousWithinAt.mul (hcont.continuousWithinAt self_mem_Ici)).mono_left
          (nhdsWithin_mono 0 Ioi_subset_Ici_self))
        htendb
    refine Tendsto.congr' hev.symm ?_
    rw [show g 0 = f 0 by simp [g], show -f 0 = 0 - f 0 by ring]
    exact htend.sub_const (f 0)
  have h_eq := tendsto_nhds_unique
    (intervalIntegral_tendsto_integral_Ioi 0 hg'_int tendsto_id) htend_ftc
  have h_sub : ∫ t in Ioi (0 : ℝ), g' t =
      LaplaceTransform.realLaplaceTransform f' s -
        s * LaplaceTransform.realLaplaceTransform f s := by
    rw [LaplaceTransform.realLaplaceTransform_def, LaplaceTransform.realLaplaceTransform_def,
      ← integral_const_mul, ← integral_sub hint_f' (hint_f.const_mul s)]
  linarith

/-- Laplace transform of a second derivative (Eq. (7)):
`s² ℒ{M}(s) = ℒ{M''}(s) + s M(0) + M'(0)`. -/
theorem laplaceTransform_second_deriv {M M' M'' : ℝ → ℝ} {s : ℝ}
    (hcont : ContinuousOn M (Ici 0)) (hcont' : ContinuousOn M' (Ici 0))
    (hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt M (M' t) t)
    (hderiv' : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt M' (M'' t) t)
    (htend : Tendsto (fun t ↦ Real.exp (-s * t) * M t) atTop (𝓝 0))
    (htend' : Tendsto (fun t ↦ Real.exp (-s * t) * M' t) atTop (𝓝 0))
    (hint : IntegrableOn (fun t ↦ Real.exp (-s * t) * M t) (Ioi 0))
    (hint' : IntegrableOn (fun t ↦ Real.exp (-s * t) * M' t) (Ioi 0))
    (hint'' : IntegrableOn (fun t ↦ Real.exp (-s * t) * M'' t) (Ioi 0)) :
    s ^ 2 * LaplaceTransform.realLaplaceTransform M s =
      LaplaceTransform.realLaplaceTransform M'' s + s * M 0 + M' 0 := by
  rw [laplaceTransform_deriv hcont' hderiv' htend' hint' hint'',
    laplaceTransform_deriv hcont hderiv htend hint hint']; ring

/-- Laplace-domain relation between velocity autocorrelation and mean-square displacement
(Eq. (9)): when `M(0) = 0` and `M'(0) = 0`, `ℒ{V}(s) = (s²/2) ℒ{M}(s)` implies
`ℒ{V}(s) = (1/2) ℒ{M''}(s)`. -/
theorem laplaceTransform_vacf_eq_half_second_deriv {V M M' M'' : ℝ → ℝ} {s : ℝ}
    (hM0 : M 0 = 0) (hM'0 : M' 0 = 0)
    (hrel : LaplaceTransform.realLaplaceTransform V s =
      (s ^ 2 / 2) * LaplaceTransform.realLaplaceTransform M s)
    (hcont : ContinuousOn M (Ici 0)) (hcont' : ContinuousOn M' (Ici 0))
    (hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt M (M' t) t)
    (hderiv' : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt M' (M'' t) t)
    (htend : Tendsto (fun t ↦ Real.exp (-s * t) * M t) atTop (𝓝 0))
    (htend' : Tendsto (fun t ↦ Real.exp (-s * t) * M' t) atTop (𝓝 0))
    (hint : IntegrableOn (fun t ↦ Real.exp (-s * t) * M t) (Ioi 0))
    (hint' : IntegrableOn (fun t ↦ Real.exp (-s * t) * M' t) (Ioi 0))
    (hint'' : IntegrableOn (fun t ↦ Real.exp (-s * t) * M'' t) (Ioi 0)) :
    LaplaceTransform.realLaplaceTransform V s =
      (1 / 2 : ℝ) * LaplaceTransform.realLaplaceTransform M'' s := by
  have h2 :=
    laplaceTransform_second_deriv hcont hcont' hderiv hderiv' htend htend' hint hint' hint''
  rw [hM0, hM'0] at h2; linarith

/-- Time-domain velocity autocorrelation–MSD identity (Eq. (10)) obtained by inverting Eq. (9) via
Lerch uniqueness of the one-sided real Laplace transform: if `V` and `M''` are continuous on
`[0, ∞)` with exponentially integrable tails at `s₀` and satisfy
`ℒ{V}(s) = (1/2) ℒ{M''}(s)` for all `s > s₀`, then `V(t) = (1/2) M''(t)` for all `t ≥ 0`. -/
theorem vacf_eq_half_second_deriv_of_laplace {V M'' : ℝ → ℝ} {s₀ : ℝ}
    (hV_cont : ContinuousOn V (Ici 0)) (hM''_cont : ContinuousOn M'' (Ici 0))
    (hV_int : IntegrableOn (fun t ↦ Real.exp (-s₀ * t) * V t) (Ioi 0))
    (hM''_int : IntegrableOn (fun t ↦ Real.exp (-s₀ * t) * M'' t) (Ioi 0))
    (hlap : ∀ s > s₀,
      LaplaceTransform.realLaplaceTransform V s =
        (1 / 2 : ℝ) * LaplaceTransform.realLaplaceTransform M'' s) :
    ∀ t ≥ (0 : ℝ), V t = (1 / 2 : ℝ) * M'' t := by
  have hhalf_int : IntegrableOn (fun t ↦ Real.exp (-s₀ * t) * ((1 / 2 : ℝ) * M'' t)) (Ioi 0) := by
    have hpt : (fun t ↦ Real.exp (-s₀ * t) * ((1 / 2 : ℝ) * M'' t)) =
        fun t ↦ (1 / 2 : ℝ) * (Real.exp (-s₀ * t) * M'' t) := by ext t; ring
    rw [hpt]; exact hM''_int.const_mul (1 / 2 : ℝ)
  have heq : ∀ s > s₀,
      LaplaceTransform.realLaplaceTransform V s =
        LaplaceTransform.realLaplaceTransform (fun t ↦ (1 / 2 : ℝ) * M'' t) s := fun s hs ↦ by
    rw [hlap s hs, LaplaceTransform.realLaplaceTransform_def,
      LaplaceTransform.realLaplaceTransform_def, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
  exact realLaplaceTransform_injective_of_continuousOn hV_cont (hM''_cont.const_mul (1 / 2 : ℝ))
    hV_int hhalf_int heq

/-- Complete derivation of Eq. (10) (`⟨v(0)v(t)⟩ = (1/2) d²⟨Δr²(t)⟩/dt²`) from Eqs. (6)–(9):
combining `M(0) = 0`, `M'(0) = 0`, and `ℒ{V}(s) = (s²/2) ℒ{M}(s)` for `s > s₀` yields
`V(t) = (1/2) M''(t)` for every `t ≥ 0`. -/
theorem vacf_eq_half_second_deriv {V M M' M'' : ℝ → ℝ} {s₀ : ℝ}
    (hM0 : M 0 = 0) (hM'0 : M' 0 = 0)
    (hV_cont : ContinuousOn V (Ici 0)) (hcont : ContinuousOn M (Ici 0))
    (hcont' : ContinuousOn M' (Ici 0)) (hcont'' : ContinuousOn M'' (Ici 0))
    (hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt M (M' t) t)
    (hderiv' : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt M' (M'' t) t)
    (hV_int : IntegrableOn (fun t ↦ Real.exp (-s₀ * t) * V t) (Ioi 0))
    (hint : IntegrableOn (fun t ↦ Real.exp (-s₀ * t) * M t) (Ioi 0))
    (hint' : IntegrableOn (fun t ↦ Real.exp (-s₀ * t) * M' t) (Ioi 0))
    (hint'' : IntegrableOn (fun t ↦ Real.exp (-s₀ * t) * M'' t) (Ioi 0))
    (htend : ∀ s > s₀, Tendsto (fun t ↦ Real.exp (-s * t) * M t) atTop (𝓝 0))
    (htend' : ∀ s > s₀, Tendsto (fun t ↦ Real.exp (-s * t) * M' t) atTop (𝓝 0))
    (hrel : ∀ s > s₀,
      LaplaceTransform.realLaplaceTransform V s =
        (s ^ 2 / 2) * LaplaceTransform.realLaplaceTransform M s) :
    ∀ t ≥ (0 : ℝ), V t = (1 / 2 : ℝ) * M'' t :=
  vacf_eq_half_second_deriv_of_laplace hV_cont hcont'' hV_int hint'' fun s hs ↦
    laplaceTransform_vacf_eq_half_second_deriv hM0 hM'0 (hrel s hs) hcont hcont' hderiv hderiv'
      (htend s hs) (htend' s hs)
      (integrableOn_exp_neg_mul_of_le hs.le hint)
      (integrableOn_exp_neg_mul_of_le hs.le hint')
      (integrableOn_exp_neg_mul_of_le hs.le hint'')

private lemma tendsto_exp_neg_mul_atTop {s : ℝ} (hs : 0 < s) :
    Tendsto (fun t : ℝ ↦ Real.exp (-s * t)) atTop (𝓝 0) := by
  rw [show (fun t : ℝ ↦ Real.exp (-s * t)) = (fun x ↦ Real.exp (-x)) ∘ (fun t ↦ s * t) by
    ext t; simp [mul_comm]]
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hs)

private lemma tendsto_self_mul_exp_neg_mul_atTop {s : ℝ} (hs : 0 < s) :
    Tendsto (fun t : ℝ ↦ t * Real.exp (-s * t)) atTop (𝓝 0) := by
  refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 s hs).congr' ?_
  filter_upwards [Ici_mem_atTop (0 : ℝ)] with t _; rw [Real.rpow_one]

private lemma integrableOn_self_mul_exp_neg_mul_Ioi {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ ↦ t * Real.exp (-s * t)) (Ioi 0) := by
  have ha : -(s / 2) < 0 := by linarith
  have hcont : Continuous (fun t : ℝ ↦ t * Real.exp (-s * t)) :=
    continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  refine Integrable.mono' ((integrableOn_exp_mul_Ioi ha 0).const_mul ((2 / s) * Real.exp (-1)))
    (hcont.continuousOn.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (mul_nonneg (mem_Ioi.mp ht).le (Real.exp_pos _).le)]
  have hexp_eq : Real.exp (-s * t) = Real.exp (-(s / 2 * t)) * Real.exp (-(s / 2) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  calc t * Real.exp (-s * t)
      = ((2 / s) * Real.exp (-(s / 2) * t)) * ((s / 2 * t) * Real.exp (-(s / 2 * t))) := by
          rw [hexp_eq]; field_simp
    _ ≤ ((2 / s) * Real.exp (-(s / 2) * t)) * Real.exp (-1) :=
          mul_le_mul_of_nonneg_left (Real.mul_exp_neg_le_exp_neg_one (s / 2 * t))
            (mul_pos (div_pos two_pos hs) (Real.exp_pos _)).le
    _ = (2 / s) * Real.exp (-1) * Real.exp (-(s / 2) * t) := by ring

/-- Explicit unilateral real Laplace transform of the viscous velocity autocorrelation function
`ℒ{⟨v(0)v(t)⟩}(s) = (N k_B T / m) / (s + 1 / τ)` for `τ > 0` and `s > 0`. -/
theorem realLaplaceTransform_viscousVACF (N : ℕ) (kB T : ℝ) {m τ s : ℝ}
    (hτ : 0 < τ) (hs : 0 < s) :
    LaplaceTransform.realLaplaceTransform (viscousVACF N kB T m τ) s =
      ((N * kB * T) / m) * (1 / (s + 1 / τ)) := by
  rw [LaplaceTransform.realLaplaceTransform_def]
  have hpt : ∀ t : ℝ, Real.exp (-s * t) * viscousVACF N kB T m τ t =
      ((N * kB * T) / m) * Real.exp (-(s + 1 / τ) * t) := fun t ↦ by
    rw [viscousVACF_def]
    calc Real.exp (-s * t) * ((N * kB * T) / m * Real.exp (-t / τ))
        = ((N * kB * T) / m) * (Real.exp (-s * t) * Real.exp (-t / τ)) := by ring
      _ = ((N * kB * T) / m) * Real.exp (-(s + 1 / τ) * t) := by
            rw [← Real.exp_add]; congr 2; ring
  simp_rw [hpt, integral_const_mul]
  have ha : -(s + 1 / τ) < 0 := by have h1 : 0 < 1 / τ := div_pos one_pos hτ; linarith
  rw [integral_exp_mul_Ioi ha 0]
  simp only [mul_zero, Real.exp_zero]
  have hne : s + 1 / τ ≠ 0 := by positivity
  field_simp

/-- Explicit verification of the Laplace-domain VACF–MSD identity (Eqs. (6) and (9)) on
Ornstein's mean-square displacement and the viscous velocity autocorrelation function. -/
theorem realLaplaceTransform_ornsteinMSD_eq (N : ℕ) (kB T : ℝ) {R η m s : ℝ}
    (hR : R ≠ 0) (hη : η ≠ 0) (hτ : 0 < dissipationTime m R η) (hs : 0 < s) :
    LaplaceTransform.realLaplaceTransform (viscousVACF N kB T m (dissipationTime m R η)) s =
      (s ^ 2 / 2) *
        LaplaceTransform.realLaplaceTransform
          (ornsteinMSD N kB T R η (dissipationTime m R η)) s := by
  let τ := dissipationTime m R η
  let C : ℝ := (N * kB * T) / (3 * Real.pi * R * η)
  let M : ℝ → ℝ := ornsteinMSD N kB T R η τ
  let M' : ℝ → ℝ := fun t ↦ C * (1 - Real.exp (-t / τ))
  let M'' : ℝ → ℝ := fun t ↦ 2 * viscousVACF N kB T m τ t
  have hcont : ContinuousOn M (Ici 0) :=
    (show Continuous M from by unfold M ornsteinMSD; fun_prop).continuousOn
  have hcont' : ContinuousOn M' (Ici 0) := Continuous.continuousOn (by dsimp [M']; fun_prop)
  have hderiv' : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt M' (M'' t) t := fun t _ ↦ by
    have hd := hasDerivAt_deriv_ornsteinMSD N kB T R η hτ.ne' t
    rw [show deriv M = M' from funext fun x ↦ (hasDerivAt_ornsteinMSD N kB T R η hτ.ne' x).deriv]
      at hd
    refine hd.congr_deriv ?_
    have hmul : τ * (6 * Real.pi * R * η) = m := by
      have h := dissipationTime_mul_stokesDrag m hR hη; rwa [stokesDrag_def] at h
    have hdiv_eq : (N * kB * T) / m = (N * kB * T) / (6 * Real.pi * R * η * τ) := by
      rw [← hmul]; ring_nf
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hτ_ne : τ ≠ 0 := hτ.ne'
    dsimp [M'']; rw [viscousVACF_def, hdiv_eq]; field_simp; ring
  have hsτ : 0 < s + 1 / τ := add_pos hs (div_pos one_pos hτ)
  have hneg_s : -s < 0 := neg_neg_of_pos hs
  have hneg_sτ : -(s + 1 / τ) < 0 := neg_neg_of_pos hsτ
  have hexp : ∀ t : ℝ, Real.exp (-s * t) * Real.exp (-t / τ) = Real.exp (-(s + 1 / τ) * t) :=
    fun t ↦ by rw [← Real.exp_add]; congr 1; ring
  have hM_eq : (fun t : ℝ ↦ Real.exp (-s * t) * M t) = fun t : ℝ ↦
      C * (t * Real.exp (-s * t)) - (C * τ) * Real.exp (-s * t) +
        (C * τ) * Real.exp (-(s + 1 / τ) * t) := funext fun t ↦ by
    dsimp [M, C]; rw [ornsteinMSD_def]; linear_combination (C * τ) * hexp t
  have hM'_eq : (fun t : ℝ ↦ Real.exp (-s * t) * M' t) = fun t : ℝ ↦
      C * Real.exp (-s * t) - C * Real.exp (-(s + 1 / τ) * t) := funext fun t ↦ by
    dsimp [M', C]; linear_combination -C * hexp t
  have hM''_eq : (fun t : ℝ ↦ Real.exp (-s * t) * M'' t) = fun t : ℝ ↦
      (2 * ((N * kB * T) / m)) * Real.exp (-(s + 1 / τ) * t) := funext fun t ↦ by
    dsimp [M'']; rw [viscousVACF_def]; linear_combination (2 * ((N * kB * T) / m)) * hexp t
  have h2 := laplaceTransform_second_deriv hcont hcont'
    (fun t _ ↦ hasDerivAt_ornsteinMSD N kB T R η hτ.ne' t) hderiv'
    (by rw [hM_eq, show (0 : ℝ) = C * 0 - (C * τ) * 0 + (C * τ) * 0 by ring]
        exact (((tendsto_self_mul_exp_neg_mul_atTop hs).const_mul C).sub
          ((tendsto_exp_neg_mul_atTop hs).const_mul (C * τ))).add
          ((tendsto_exp_neg_mul_atTop hsτ).const_mul (C * τ)))
    (by rw [hM'_eq, show (0 : ℝ) = C * 0 - C * 0 by ring]
        exact ((tendsto_exp_neg_mul_atTop hs).const_mul C).sub
          ((tendsto_exp_neg_mul_atTop hsτ).const_mul C))
    (by rw [hM_eq]
        exact (((integrableOn_self_mul_exp_neg_mul_Ioi hs).const_mul C).sub
          ((integrableOn_exp_mul_Ioi hneg_s 0).const_mul (C * τ))).add
          ((integrableOn_exp_mul_Ioi hneg_sτ 0).const_mul (C * τ)))
    (by rw [hM'_eq]
        exact ((integrableOn_exp_mul_Ioi hneg_s 0).const_mul C).sub
          ((integrableOn_exp_mul_Ioi hneg_sτ 0).const_mul C))
    (by rw [hM''_eq]; exact (integrableOn_exp_mul_Ioi hneg_sτ 0).const_mul _)
  have hM0 : M 0 = 0 := ornsteinMSD_zero N kB T R η τ
  have hM'0 : M' 0 = 0 := by simp [M']
  have hM''_lap : LaplaceTransform.realLaplaceTransform M'' s =
      2 * LaplaceTransform.realLaplaceTransform (viscousVACF N kB T m τ) s := by
    rw [LaplaceTransform.realLaplaceTransform_def, LaplaceTransform.realLaplaceTransform_def,
      ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp [M'']; ring
  rw [hM0, hM'0, hM''_lap] at h2; linarith

/-! ### Two-Sided Fourier Transform and Higher-Derivative Identities -/

/-- Normalized two-sided Fourier transform
`ℱ{f}(ω) = (1 / 2π) ∫_{-∞}^{∞} f(t) exp(-iωt) dt`. -/
@[expose] def twoSidedFourier (f : ℝ → ℝ) (ω : ℝ) : ℂ :=
  (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, (f t : ℂ) * Complex.exp (-Complex.I * ω * t)

theorem twoSidedFourier_def (f : ℝ → ℝ) (ω : ℝ) :
    twoSidedFourier f ω =
      (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, (f t : ℂ) * Complex.exp (-Complex.I * ω * t) := rfl

@[simp]
theorem twoSidedFourier_zero (ω : ℝ) : twoSidedFourier 0 ω = 0 := by
  simp [twoSidedFourier_def]

private lemma integrable_ofReal_mul_cexp {f : ℝ → ℝ} (hf : Integrable f) (ω : ℝ) :
    Integrable (fun t : ℝ ↦ (f t : ℂ) * Complex.exp (-Complex.I * ω * t)) := by
  refine Integrable.mono' hf.norm
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable).mul
      (by fun_prop)) ?_
  filter_upwards with t
  have hnorm : ‖Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ))‖ = 1 := by
    have hre : (-Complex.I * (ω : ℂ) * (t : ℂ)).re = 0 := by simp
    rw [Complex.norm_exp, hre, Real.exp_zero]
  rw [norm_mul, Complex.norm_real, hnorm, mul_one]

/-- Additivity of `twoSidedFourier`. -/
theorem twoSidedFourier_add {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) (ω : ℝ) :
    twoSidedFourier (fun t ↦ f t + g t) ω = twoSidedFourier f ω + twoSidedFourier g ω := by
  rw [twoSidedFourier_def, twoSidedFourier_def, twoSidedFourier_def]
  have hpt : ∀ t : ℝ, ((f t + g t : ℝ) : ℂ) * Complex.exp (-Complex.I * ω * t) =
      (f t : ℂ) * Complex.exp (-Complex.I * ω * t) +
        (g t : ℂ) * Complex.exp (-Complex.I * ω * t) := fun t ↦ by push_cast; ring
  simp_rw [hpt]
  rw [integral_add (integrable_ofReal_mul_cexp hf ω) (integrable_ofReal_mul_cexp hg ω), mul_add]

/-- Scalar homogeneity of `twoSidedFourier`. -/
theorem twoSidedFourier_const_mul (c : ℝ) (f : ℝ → ℝ) (ω : ℝ) :
    twoSidedFourier (fun t ↦ c * f t) ω = (c : ℂ) * twoSidedFourier f ω := by
  rw [twoSidedFourier_def, twoSidedFourier_def]
  have hpt : ∀ t : ℝ, ((c * f t : ℝ) : ℂ) * Complex.exp (-Complex.I * ω * t) =
      (c : ℂ) * ((f t : ℂ) * Complex.exp (-Complex.I * ω * t)) := fun t ↦ by push_cast; ring
  simp_rw [hpt, integral_const_mul]; ring

/-- First-derivative identity for the two-sided Fourier transform:
`ℱ{f'}(ω) = iω ℱ{f}(ω)`. -/
theorem twoSidedFourier_deriv {f f' : ℝ → ℝ} (ω : ℝ)
    (hderiv : ∀ t : ℝ, HasDerivAt f (f' t) t)
    (htop : Tendsto f atTop (𝓝 0)) (hbot : Tendsto f atBot (𝓝 0))
    (hf : Integrable f) (hf' : Integrable f') :
    twoSidedFourier f' ω = (Complex.I * ω) * twoSidedFourier f ω := by
  let u : ℝ → ℂ := fun t ↦ (f t : ℂ)
  let u' : ℝ → ℂ := fun t ↦ (f' t : ℂ)
  let v : ℝ → ℂ := fun t ↦ Complex.exp (-Complex.I * ω * t)
  let v' : ℝ → ℂ := fun t ↦ (-Complex.I * ω) * Complex.exp (-Complex.I * ω * t)
  have hu : ∀ t ∈ tsupport v, HasDerivAt u (u' t) t := fun t _ ↦
    (Complex.ofRealCLM.hasDerivAt.scomp t (hderiv t)).congr_deriv (by simp [u', Complex.real_smul])
  have hv : ∀ t ∈ tsupport u, HasDerivAt v (v' t) t := fun t _ ↦
    ((Complex.hasDerivAt_exp (-Complex.I * (ω : ℂ) * (t : ℂ))).comp t
      (by simpa using Complex.ofRealCLM.hasDerivAt.const_mul (-Complex.I * (ω : ℂ)))).congr_deriv
      (by ring)
  have hnorm_v : ∀ t : ℝ, ‖v t‖ = 1 := fun t ↦ by
    dsimp [v]; rw [Complex.norm_exp, show (-Complex.I * (ω : ℂ) * (t : ℂ)).re = 0 by simp,
      Real.exp_zero]
  have huv' : Integrable (u * v') volume := by
    rw [show (u * v') = fun t : ℝ ↦ (-Complex.I * ω) * (u t * v t) by ext t; dsimp [u, v, v']; ring]
    exact (integrable_ofReal_mul_cexp hf ω).const_mul (-Complex.I * ω)
  have htend_uv : ∀ {l : Filter ℝ}, Tendsto f l (𝓝 0) → Tendsto (u * v) l (𝓝 (0 : ℂ)) :=
    fun {l} hl ↦ tendsto_zero_iff_norm_tendsto_zero.mpr <| by
      have hnorm : (fun t : ℝ ↦ ‖(u * v) t‖) = fun t : ℝ ↦ ‖f t‖ := by
        ext t; dsimp [u, v]; rw [norm_mul, Complex.norm_real, hnorm_v t, mul_one, Real.norm_eq_abs]
      rw [hnorm]; exact tendsto_zero_iff_norm_tendsto_zero.mp hl
  have hibp := MeasureTheory.integral_mul_deriv_eq_deriv_mul hu hv huv'
    (integrable_ofReal_mul_cexp hf' ω) (htend_uv hbot) (htend_uv htop)
  have hlhs : ∫ t : ℝ, u t * v' t = (-Complex.I * ω) * ∫ t : ℝ, u t * v t := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by dsimp [u, v, v']; ring)
  rw [hlhs, sub_self, zero_sub] at hibp
  have hint_f' : ∫ t : ℝ, u' t * v t = (Complex.I * ω) * ∫ t : ℝ, u t * v t := by
    rw [← neg_neg (∫ t : ℝ, u' t * v t), ← hibp]; ring
  dsimp only [u', u, v] at hint_f'
  rw [twoSidedFourier_def, twoSidedFourier_def, hint_f']; ring

/-- Second-derivative identity for the two-sided Fourier transform:
`ℱ{f''}(ω) = -ω² ℱ{f}(ω)`. -/
theorem twoSidedFourier_second_deriv {f f' f'' : ℝ → ℝ} (ω : ℝ)
    (hderiv : ∀ t : ℝ, HasDerivAt f (f' t) t)
    (hderiv' : ∀ t : ℝ, HasDerivAt f' (f'' t) t)
    (htop : Tendsto f atTop (𝓝 0)) (hbot : Tendsto f atBot (𝓝 0))
    (htop' : Tendsto f' atTop (𝓝 0)) (hbot' : Tendsto f' atBot (𝓝 0))
    (hf : Integrable f) (hf' : Integrable f') (hf'' : Integrable f'') :
    twoSidedFourier f'' ω = -((ω : ℂ) ^ 2) * twoSidedFourier f ω := by
  rw [twoSidedFourier_deriv ω hderiv' htop' hbot' hf' hf'',
    twoSidedFourier_deriv ω hderiv htop hbot hf hf', ← mul_assoc]
  congr 1
  calc (Complex.I * (ω : ℂ)) * (Complex.I * (ω : ℂ))
      = Complex.I ^ 2 * (ω : ℂ) ^ 2 := by ring
    _ = -((ω : ℂ) ^ 2) := by rw [Complex.I_sq]; ring

/-- Third-derivative identity for the two-sided Fourier transform:
`ℱ{f'''}(ω) = -iω³ ℱ{f}(ω)`. -/
theorem twoSidedFourier_third_deriv {f f' f'' f''' : ℝ → ℝ} (ω : ℝ)
    (hderiv : ∀ t : ℝ, HasDerivAt f (f' t) t)
    (hderiv' : ∀ t : ℝ, HasDerivAt f' (f'' t) t)
    (hderiv'' : ∀ t : ℝ, HasDerivAt f'' (f''' t) t)
    (htop : Tendsto f atTop (𝓝 0)) (hbot : Tendsto f atBot (𝓝 0))
    (htop' : Tendsto f' atTop (𝓝 0)) (hbot' : Tendsto f' atBot (𝓝 0))
    (htop'' : Tendsto f'' atTop (𝓝 0)) (hbot'' : Tendsto f'' atBot (𝓝 0))
    (hf : Integrable f) (hf' : Integrable f') (hf'' : Integrable f'')
    (hf''' : Integrable f''') :
    twoSidedFourier f''' ω = -(Complex.I * (ω : ℂ) ^ 3) * twoSidedFourier f ω := by
  rw [twoSidedFourier_deriv ω hderiv'' htop'' hbot'' hf'' hf''',
    twoSidedFourier_second_deriv ω hderiv hderiv' htop hbot htop' hbot' hf hf' hf'']
  ring

section
open scoped FourierTransform

/-- Fourier inversion formula for the `1 / (2π)`-normalized two-sided Fourier transform:
`∫_{-∞}^{∞} ℱ{f}(ω) exp(iωt) dω = f(t)` at every point of continuity `t`. -/
theorem twoSidedFourier_inversion {f : ℝ → ℝ} {t : ℝ}
    (hf_int : Integrable f) (hf_hat : Integrable (twoSidedFourier f))
    (hf_cont : ContinuousAt f t) :
    (∫ ω : ℝ, twoSidedFourier f ω * Complex.exp (Complex.I * ω * t)) = (f t : ℂ) := by
  let fc : ℝ → ℂ := fun x ↦ (f x : ℂ)
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hpi_c : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi
  have hfourier_eq : ∀ ν : ℝ,
      twoSidedFourier f (2 * Real.pi * ν) = (1 / (2 * Real.pi : ℂ)) * 𝓕 fc ν := by
    intro ν
    rw [twoSidedFourier_def, Real.fourier_real_eq_integral_exp_smul]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp [fc]
    rw [mul_comm (f x : ℂ)]
    congr 2
    push_cast
    ring
  have h𝓕_eq : 𝓕 fc = fun ν : ℝ ↦ (2 * Real.pi : ℂ) * twoSidedFourier f (2 * Real.pi * ν) := by
    ext ν
    rw [hfourier_eq ν]
    field_simp
  have hfc_int : Integrable fc := Complex.ofRealCLM.integrable_comp hf_int
  have h𝓕_int : Integrable (𝓕 fc) := by
    rw [h𝓕_eq]
    exact (hf_hat.comp_mul_left' hpi).const_mul (2 * Real.pi : ℂ)
  have hfc_cont : ContinuousAt fc t := Complex.continuous_ofReal.continuousAt.comp hf_cont
  have hinv : 𝓕⁻ (𝓕 fc) t = fc t := hfc_int.fourierInv_fourier_eq h𝓕_int hfc_cont
  have hinv_eq : 𝓕⁻ (𝓕 fc) t =
      (2 * Real.pi : ℂ) *
        ∫ ν : ℝ, twoSidedFourier f (2 * Real.pi * ν) *
          Complex.exp (Complex.I * ↑(2 * Real.pi * ν) * t) := by
    rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
    calc (∫ ν : ℝ, Complex.exp (↑(-2 * Real.pi * ν * (-t)) * Complex.I) • 𝓕 fc ν)
        = ∫ ν : ℝ, (2 * Real.pi : ℂ) *
            (twoSidedFourier f (2 * Real.pi * ν) *
              Complex.exp (Complex.I * ↑(2 * Real.pi * ν) * t)) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun ν ↦ ?_)
          rw [h𝓕_eq]
          simp only [smul_eq_mul]
          have hexp : (↑(-2 * Real.pi * ν * (-t)) : ℂ) * Complex.I =
              Complex.I * ↑(2 * Real.pi * ν) * t := by push_cast; ring
          rw [hexp]
          ring
      _ = (2 * Real.pi : ℂ) *
            ∫ ν : ℝ, twoSidedFourier f (2 * Real.pi * ν) *
              Complex.exp (Complex.I * ↑(2 * Real.pi * ν) * t) :=
          integral_const_mul _ _
  have hcov := MeasureTheory.Measure.integral_comp_mul_left
    (fun ω : ℝ ↦ twoSidedFourier f ω * Complex.exp (Complex.I * ω * t)) (2 * Real.pi)
  have hpos : 0 < (2 * Real.pi)⁻¹ := inv_pos.mpr Real.two_pi_pos
  have hcancel : (2 * Real.pi : ℂ) * (2 * Real.pi : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hpi_c
  rw [hcov, abs_of_pos hpos, Complex.real_smul, ← mul_assoc] at hinv_eq
  push_cast at hinv_eq
  rw [hcancel, one_mul] at hinv_eq
  exact hinv_eq.symm.trans hinv

end

/-! ### One-Sided vs. Two-Sided Fourier Transform & Power Spectral Density (Eqs. (13)–(17)) -/

/-- Normalized one-sided Fourier transform `(1 / 2π) ∫_{0}^{∞} ψ(t) exp(-iωt) dt` (Eq. (13)). -/
@[expose] def oneSidedFourier (ψ : ℝ → ℝ) (ω : ℝ) : ℂ :=
  (1 / (2 * Real.pi : ℂ)) * ∫ t in Ioi (0 : ℝ), (ψ t : ℂ) * Complex.exp (-Complex.I * ω * t)

/-- Unnormalized one-sided Fourier transform `∫_{0}^{∞} ψ(t) exp(-iωt) dt` (Eq. (17)). -/
@[expose] def unnormalizedOneSidedFourier (ψ : ℝ → ℝ) (ω : ℝ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), (ψ t : ℂ) * Complex.exp (-Complex.I * ω * t)

/-- Normalized two-sided Fourier transform `(1 / 2π) ∫_{-∞}^{∞} ψ(|t|) exp(-iωt) dt` (Eq. (16)). -/
@[expose] def twoSidedEvenPSD (ψ : ℝ → ℝ) (ω : ℝ) : ℂ :=
  (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, (ψ |t| : ℂ) * Complex.exp (-Complex.I * ω * t)

/-- Unnormalized two-sided Fourier transform `∫_{-∞}^{∞} ψ(|t|) exp(-iωt) dt`. -/
@[expose] def unnormalizedTwoSidedPSD (ψ : ℝ → ℝ) (ω : ℝ) : ℂ :=
  ∫ t : ℝ, (ψ |t| : ℂ) * Complex.exp (-Complex.I * ω * t)

theorem oneSidedFourier_def (ψ : ℝ → ℝ) (ω : ℝ) :
    oneSidedFourier ψ ω =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ t in Ioi (0 : ℝ), (ψ t : ℂ) * Complex.exp (-Complex.I * ω * t) := rfl
theorem unnormalizedOneSidedFourier_def (ψ : ℝ → ℝ) (ω : ℝ) :
    unnormalizedOneSidedFourier ψ ω =
      ∫ t in Ioi (0 : ℝ), (ψ t : ℂ) * Complex.exp (-Complex.I * ω * t) := rfl
theorem twoSidedEvenPSD_def (ψ : ℝ → ℝ) (ω : ℝ) :
    twoSidedEvenPSD ψ ω =
      (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, (ψ |t| : ℂ) * Complex.exp (-Complex.I * ω * t) := rfl
theorem twoSidedEvenPSD_eq_twoSidedFourier (ψ : ℝ → ℝ) (ω : ℝ) :
    twoSidedEvenPSD ψ ω = twoSidedFourier (fun t ↦ ψ |t|) ω := rfl
theorem unnormalizedTwoSidedPSD_def (ψ : ℝ → ℝ) (ω : ℝ) :
    unnormalizedTwoSidedPSD ψ ω =
      ∫ t : ℝ, (ψ |t| : ℂ) * Complex.exp (-Complex.I * ω * t) := rfl

private lemma integrableOn_ofReal_mul_cexp_Ioi {ψ : ℝ → ℝ} (hψ : IntegrableOn ψ (Ioi 0))
    (ω : ℝ) :
    IntegrableOn (fun t : ℝ ↦ (ψ t : ℂ) * Complex.exp (Complex.I * ω * t)) (Ioi 0) := by
  refine Integrable.mono' hψ.norm
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable hψ.aestronglyMeasurable).mul
      (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  have hnorm : ‖Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))‖ = 1 := by
    have hre : (Complex.I * (ω : ℂ) * (t : ℂ)).re = 0 := by simp
    rw [Complex.norm_exp, hre, Real.exp_zero]
  rw [norm_mul, Complex.norm_real, hnorm, mul_one]

/-- General relation between the two-sided even power spectral density and the one-sided
Fourier transform of a real-valued response function `ψ` (Eq. (16)):
`S(ω) = (1/π) ∫_{0}^{∞} ψ(t) cos(ωt) dt = 2 Re{φ(ω)}`. -/
theorem twoSidedEvenPSD_eq_two_re_oneSidedFourier {ψ : ℝ → ℝ} (hψ : IntegrableOn ψ (Ioi 0))
    (ω : ℝ) :
    twoSidedEvenPSD ψ ω = ((2 * (oneSidedFourier ψ ω).re : ℝ) : ℂ) ∧
      twoSidedEvenPSD ψ ω =
        (((1 / Real.pi) * ∫ t in Ioi (0 : ℝ), ψ t * Real.cos (ω * t) : ℝ) : ℂ) := by
  let f : ℝ → ℂ := fun t ↦ (ψ |t| : ℂ) * Complex.exp (-Complex.I * ω * t)
  have hint_conj := integrableOn_ofReal_mul_cexp_Ioi hψ ω
  have hint_pos :
      IntegrableOn (fun t : ℝ ↦ (ψ t : ℂ) * Complex.exp (-Complex.I * ω * t)) (Ioi 0) := by
    simpa [neg_mul] using integrableOn_ofReal_mul_cexp_Ioi hψ (-ω)
  have hint_Ioi : IntegrableOn f (Ioi 0) :=
    hint_pos.congr_fun (fun t ht ↦ by simp [f, abs_of_pos (mem_Ioi.mp ht)]) measurableSet_Ioi
  have hint_Iic : IntegrableOn f (Iic 0) := by
    have hcomp : IntegrableOn (f ∘ Neg.neg) (Ioi 0) := hint_conj.congr_fun (fun t ht ↦ by
      simp only [Function.comp_apply, f, abs_neg, abs_of_pos (mem_Ioi.mp ht), Complex.ofReal_neg]
      ring_nf) measurableSet_Ioi
    exact ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).mp
      (by rw [show Neg.neg ⁻¹' Iic (0 : ℝ) = Ici 0 by ext x; simp,
        integrableOn_Ici_iff_integrableOn_Ioi]; exact hcomp)
  have hint_all : Integrable f := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]; exact hint_Iic.union hint_Ioi
  have hsplit : ∫ t : ℝ, f t = (∫ t in Iic (0 : ℝ), f t) + ∫ t in Ioi (0 : ℝ), f t := by
    simpa [compl_Iic] using (integral_add_compl measurableSet_Iic hint_all).symm
  have hIic_eq : ∫ t in Iic (0 : ℝ), f t =
      ∫ t in Ioi (0 : ℝ), (ψ t : ℂ) * Complex.exp (Complex.I * ω * t) := by
    have hneg := (integral_comp_neg_Ioi (c := 0) (f := f)).symm
    rw [neg_zero] at hneg; rw [hneg]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ ?_)
    simp only [f, abs_neg, abs_of_pos (mem_Ioi.mp ht), Complex.ofReal_neg]; ring_nf
  have hIoi_eq : ∫ t in Ioi (0 : ℝ), f t =
      ∫ t in Ioi (0 : ℝ), (ψ t : ℂ) * Complex.exp (-Complex.I * ω * t) :=
    setIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ by simp [f, abs_of_pos (mem_Ioi.mp ht)])
  have hcos_int : ∫ t : ℝ, f t =
      ((2 * ∫ t in Ioi (0 : ℝ), ψ t * Real.cos (ω * t) : ℝ) : ℂ) := by
    rw [hsplit, hIic_eq, hIoi_eq, ← integral_add hint_conj hint_pos]
    have hpt : ∀ t : ℝ, (ψ t : ℂ) * Complex.exp (Complex.I * ω * t) +
        (ψ t : ℂ) * Complex.exp (-Complex.I * ω * t) =
        ((2 * (ψ t * Real.cos (ω * t)) : ℝ) : ℂ) := fun t ↦ by
      have heul : Complex.exp (Complex.I * ω * t) + Complex.exp (-Complex.I * ω * t) =
          2 * Complex.cos ((ω : ℂ) * t) := by
        convert (Complex.two_cos ((ω : ℂ) * t)).symm using 2 <;> ring_nf
      rw [← mul_add, heul]; push_cast; ring
    simp_rw [hpt, integral_complex_ofReal, integral_const_mul]
  have h_re_oneSided : (oneSidedFourier ψ ω).re =
      (1 / (2 * Real.pi)) * ∫ t in Ioi (0 : ℝ), ψ t * Real.cos (ω * t) := by
    rw [oneSidedFourier_def,
      show (1 / (2 * Real.pi : ℂ)) = (((1 / (2 * Real.pi) : ℝ)) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul]
    congr 1
    have hre_pt : ∀ t : ℝ,
        ((ψ t : ℂ) * Complex.exp (-Complex.I * ω * t)).re = ψ t * Real.cos (ω * t) := fun t ↦ by
      have hexp_re : (Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ))).re = Real.cos (ω * t) := by
        rw [show -Complex.I * (ω : ℂ) * (t : ℂ) = ↑(-(ω * t)) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
          Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
        simp [Real.cos_neg]
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hexp_re]; ring
    exact (Complex.reCLM.integral_comp_comm hint_pos).symm.trans
      (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ hre_pt t)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  refine ⟨?_, ?_⟩
  · rw [twoSidedEvenPSD_def, hcos_int, h_re_oneSided]; push_cast; field_simp
  · rw [twoSidedEvenPSD_def, hcos_int]; push_cast; field_simp

/-- Explicit one-sided Fourier transform of the viscous velocity autocorrelation function
(exact evaluation of Eq. (13)). -/
theorem oneSidedFourier_viscousVACF (N : ℕ) (kB T : ℝ) {R η m : ℝ}
    (hR : R ≠ 0) (hη : η ≠ 0) (hτ : 0 < dissipationTime m R η) (ω : ℝ) :
    oneSidedFourier (viscousVACF N kB T m (dissipationTime m R η)) ω =
      (1 / (2 * Real.pi : ℂ)) * ((N * kB * T : ℂ) / (6 * Real.pi * R * η)) *
        (1 / (1 + Complex.I * ω * dissipationTime m R η)) := by
  let τ := dissipationTime m R η
  rw [oneSidedFourier_def]
  have h_integrand : ∀ t : ℝ,
      (viscousVACF N kB T m τ t : ℂ) * Complex.exp (-Complex.I * ω * t) =
      ((N * kB * T : ℂ) / m) * Complex.exp ((-(1 / τ : ℂ) - Complex.I * ω) * t) := fun t ↦ by
    rw [viscousVACF_def]; push_cast; rw [mul_assoc, ← Complex.exp_add]; congr 2; ring
  rw [setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ h_integrand t, integral_const_mul]
  have hre_eq : (-(1 / (τ : ℂ)) - Complex.I * ω).re = -(1 / τ) := by
    simp [Complex.sub_re, Complex.mul_re]
  have hre : (-(1 / (τ : ℂ)) - Complex.I * ω).re < 0 := by
    rw [hre_eq]; linarith [div_pos one_pos hτ]
  have hne1 : (-(1 / (τ : ℂ)) - Complex.I * ω) ≠ 0 := fun h0 ↦ by
    have him := congrArg Complex.re h0; rw [hre_eq, Complex.zero_re] at him
    linarith [div_pos one_pos hτ]
  have hne2 : (1 + Complex.I * ω * (τ : ℂ)) ≠ 0 := fun h0 ↦ by
    have hre2 := congrArg Complex.re h0; simp at hre2
  have hτ_ne : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  have hm_eq : (m : ℂ) = 6 * Real.pi * R * η * τ := by
    have hmul := dissipationTime_mul_stokesDrag m hR hη; rw [stokesDrag_def] at hmul
    exact_mod_cast (show m = 6 * Real.pi * R * η * τ by dsimp [τ]; linarith)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hR_c : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR
  have hη_c : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη
  rw [integral_exp_mul_complex_Ioi hre 0, hm_eq]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  change 1 / (2 * Real.pi : ℂ) * ((N * kB * T : ℂ) / (6 * Real.pi * R * η * τ) *
      (-1 / (-(1 / (τ : ℂ)) - Complex.I * ω))) =
    1 / (2 * Real.pi : ℂ) * ((N * kB * T : ℂ) / (6 * Real.pi * R * η)) *
      (1 / (1 + Complex.I * ω * τ))
  field_simp
  rw [show (-1 - (τ : ℂ) * Complex.I * ω) = -(1 + (τ : ℂ) * Complex.I * ω) by ring,
    div_neg, neg_neg]

/-- Real part of the unnormalized one-sided Fourier transform of the viscous velocity
autocorrelation function and its relation `2 Re{VAC(ω)} = S(ω)` to the power spectral density
(repaired Eq. (17) with `R` in place of the source's `k`). -/
theorem re_unnormalizedOneSidedFourier_viscousVACF (N : ℕ) (kB T : ℝ) {R η m : ℝ}
    (hR : R ≠ 0) (hη : η ≠ 0) (hτ : 0 < dissipationTime m R η) (ω : ℝ) :
    (unnormalizedOneSidedFourier (viscousVACF N kB T m (dissipationTime m R η)) ω).re =
      (N * kB * T) / (6 * Real.pi * R * η) * (1 / (1 + (ω * dissipationTime m R η) ^ 2)) ∧
    2 * (unnormalizedOneSidedFourier (viscousVACF N kB T m (dissipationTime m R η)) ω).re =
      viscousFluidPSD N kB T R η (dissipationTime m R η) ω := by
  let τ := dissipationTime m R η
  have h1 := oneSidedFourier_viscousVACF N kB T hR hη hτ ω
  rw [oneSidedFourier_def, ← unnormalizedOneSidedFourier_def] at h1
  have hpi2 : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hunnorm : unnormalizedOneSidedFourier (viscousVACF N kB T m τ) ω =
      (((N * kB * T) / (6 * Real.pi * R * η) : ℝ) : ℂ) *
        (1 / (1 + Complex.I * (ω : ℂ) * (τ : ℂ))) := by
    have h2 := congrArg ((2 * Real.pi : ℂ) * ·) h1
    dsimp only [τ] at h2 ⊢; push_cast; field_simp at h2 ⊢; exact h2
  have hre_val : (unnormalizedOneSidedFourier (viscousVACF N kB T m τ) ω).re =
      (N * kB * T) / (6 * Real.pi * R * η) * (1 / (1 + (ω * τ) ^ 2)) := by
    rw [hunnorm, Complex.re_ofReal_mul]
    congr 1; rw [Complex.div_re]; simp [Complex.normSq_apply]; ring
  exact ⟨hre_val, by rw [hre_val, viscousFluidPSD_def]; ring⟩

/-- Explicit two-sided power spectral density of Brownian motion in a memoryless Newtonian
viscous fluid (Eq. (15) in both `1 / (2π)`-normalized and unnormalized conventions). -/
theorem twoSidedEvenPSD_viscousVACF (N : ℕ) (kB T : ℝ) {R η m : ℝ}
    (hR : R ≠ 0) (hη : η ≠ 0) (hτ : 0 < dissipationTime m R η) (ω : ℝ) :
    twoSidedEvenPSD (viscousVACF N kB T m (dissipationTime m R η)) ω =
      (((1 / (2 * Real.pi)) * viscousFluidPSD N kB T R η (dissipationTime m R η) ω : ℝ) : ℂ) ∧
    unnormalizedTwoSidedPSD (viscousVACF N kB T m (dissipationTime m R η)) ω =
      ((viscousFluidPSD N kB T R η (dissipationTime m R η) ω : ℝ) : ℂ) := by
  let τ := dissipationTime m R η
  have ha : 0 < 1 / τ := div_pos one_pos hτ
  have h_integrand : ∀ t : ℝ,
      (viscousVACF N kB T m τ |t| : ℂ) * Complex.exp (-Complex.I * ω * t) =
      ((N * kB * T : ℂ) / m) *
        (Complex.exp (((-ω : ℝ) : ℂ) * t * Complex.I) * (Real.exp (-(1 / τ * |t|)) : ℂ)) :=
    fun t ↦ by
      rw [viscousVACF_def, show Real.exp (-|t| / τ) = Real.exp (-(1 / τ * |t|)) by ring_nf]
      push_cast; rw [mul_comm (Complex.exp _), ← mul_assoc]; congr 2; ring
  have heval : unnormalizedTwoSidedPSD (viscousVACF N kB T m τ) ω =
      ((viscousFluidPSD N kB T R η τ ω : ℝ) : ℂ) := by
    rw [unnormalizedTwoSidedPSD_def]
    simp_rw [h_integrand, integral_const_mul]
    rw [TauCeti.integral_exp_mul_I_mul_exp_neg_mul_abs ha (-ω), viscousFluidPSD_def]
    have hm_eq : m = 6 * Real.pi * R * η * τ := by
      have hmul := dissipationTime_mul_stokesDrag m hR hη; rw [stokesDrag_def] at hmul; linarith
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hτ_ne : τ ≠ 0 := hτ.ne'
    have hden : (1 / τ) ^ 2 + (-ω) ^ 2 ≠ 0 := by positivity
    have hden2 : 1 + (ω * τ) ^ 2 ≠ 0 := by positivity
    rw [hm_eq]
    exact_mod_cast (show (N * kB * T) / (6 * Real.pi * R * η * τ) *
        (2 * (1 / τ) / ((1 / τ) ^ 2 + (-ω) ^ 2)) =
        (N * kB * T) / (3 * Real.pi * R * η) * (1 / (1 + (ω * τ) ^ 2)) by field_simp; ring)
  exact ⟨by rw [twoSidedEvenPSD_def, ← unnormalizedTwoSidedPSD_def, heval]; push_cast; ring, heval⟩

end Papers.arxiv_2602_02297
