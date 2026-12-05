module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Fransson, A. P. Sowa,
   "Entanglement-Inducing Quantum Markov Processes", arXiv:2609.21438 (v1),
   https://arxiv.org/abs/2609.21438. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2609_21438.SchrodingerDirichlet
public import Papers.arxiv_2609_21438.TwoSiteFunctional

import all Papers.arxiv_2609_21438.EnergyFunctional
import all Papers.arxiv_2609_21438.SchrodingerDirichlet

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Energy Conservation, Two-Site Hamiltonian ODE, Erratum 4a, and Stationary Solutions

This module formalizes the variational/Hamiltonian structure of Sections 4.1 and 4.3 together with
all Section 4.4 stationary-solution results of J. Fransson and A. P. Sowa:
- Fréchet derivatives of `energyFunctional` and the repaired Hamiltonian energy
  `sdeEnergyFunctional`, plus norm and energy conservation along operator-SDE solutions;
- **Erratum 4a** (`\label{Energy}`, line 918): exact Wirtinger-factor discrepancy ($t/2$ vs. $t$)
  and explicit two-site non-conservation counterexample (`2/9 ≠ 0` vs. `0`);
- the two-site two-particle Hamiltonian ODE system (`\label{time-three}`, lines 748--774);
- Section 4.4 pairwise-coprime fixed-particle stationary solutions, **Remark 1** (complete
  single-particle classification `\label{the_Ep}`), and **Remark 2** (reduced Bose--Hubbard
  $\mathcal{H}_o^b$ stationary solutions).

## Main declarations

- `twoReInnerCLM`, `sdeEnergyFunctional`, `hasFDerivAt_energyFunctional`,
  `hasFDerivAt_sdeEnergyFunctional`, `operatorSDE_norm_conserved`,
  `operatorSDE_sdeEnergy_conserved`, `erratum_energy_wirtinger_factor`: Fréchet derivatives,
  conservation laws, and Erratum 4a Wirtinger discrepancy.
- `SatisfiesTwoSiteODE`, `twoSiteHamiltonian`, `cubicNonlinSeq_twoSiteState`,
  `twoSiteState_sde_iff_ode`, `twoSiteHamiltonian_eq_half_sdeEnergy`,
  `twoSiteHamiltonian_wirtinger`, `twoSiteHamiltonian_conserved`, `twoSiteNorm_conserved`,
  `erratum_energy_not_conserved_twoSite`: two-site Hamiltonian ODE and Erratum 4a
  non-conservation.
- `cubicNonlinSeq_coprime_set`, `cubicNonlinSeq_coprime_particle`, `IsStationarySDE`,
  `stationarySDE_iff_phase_evolution`, `stationarySDE_coprime_eigenvalue_and_amplitudes`,
  `stationarySDE_coprime_of_amplitudes`, `stationarySDE_singleParticle_classification`,
  `stationarySDE_singleParticle_of_uniform`, `IsStationaryReducedSDE`,
  `stationaryReducedSDE_coprime`, `stationaryReducedSDE_coprime_of_uniform`: Section 4.4
  stationary solutions, Remark 1, and Remark 2.

## Source correspondence

Formalizes Section 4.1 (lines 748--774), Section 4.3 (`\label{Energy}`, lines 916--926), and
Section 4.4 (lines 930--986) of J. Fransson and A. P. Sowa, *Entanglement-Inducing Quantum Markov
Processes*, `arXiv:2609.21438v1`.

## Formalization Notes

Documents **Erratum 4a** (`\label{Energy}`, line 918): the Euler--Lagrange equation of
$\mathcal{E} = \langle \psi \mid \mathcal{H}_o \psi \rangle - \frac{t}{4} \|\psi \odot \psi\|^2$
carries $-\frac{t}{2} \mathcal{B}_\psi \mathcal{B}_\psi^\dagger \psi$ rather than
$-t \mathcal{B}_\psi \mathcal{B}_\psi^\dagger \psi$, and $\mathcal{E}$ is not conserved along
two-site SDE trajectories (`erratum_energy_wirtinger_factor`,
`erratum_energy_not_conserved_twoSite`).
The repaired Hamiltonian functional is `sdeEnergyFunctional`
($\langle \psi \mid \mathcal{H}_o \psi \rangle - \frac{t}{2} \|\psi \odot \psi\|^2$, twice the
two-site Hamiltonian `twoSiteHamiltonian` on line 773).
-/

public section

namespace Papers.arxiv_2609_21438

open Filter Set
open scoped BigOperators ComplexConjugate InnerProductSpace Real Topology

/-! ### Section 1: Fréchet Derivatives, Conservation Laws, and Erratum 4a -/

/-- Real-linear Wirtinger pairing $h \mapsto 2 \mathrm{Re}\langle h, v \rangle$ on a complex inner
product space equipped with its compatible real scalar multiplication. -/
noncomputable def twoReInnerCLM {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] (v : E) : E →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ 2 * (⟪h, v⟫_ℂ).re
      map_add' := fun h₁ h₂ ↦ by rw [inner_add_left, Complex.add_re, mul_add]
      map_smul' := fun r h ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        have hsmul : r • h = (r : ℂ) • h := by
          rw [← smul_one_smul ℂ r h, Complex.real_smul, mul_one]
        rw [hsmul, inner_smul_left, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]; ring }
    (2 * ‖v‖)
    (fun h ↦ by
      change ‖2 * (⟪h, v⟫_ℂ).re‖ ≤ 2 * ‖v‖ * ‖h‖
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
      calc 2 * |(⟪h, v⟫_ℂ).re| ≤ 2 * ‖⟪h, v⟫_ℂ‖ :=
            mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)
        _ ≤ 2 * (‖h‖ * ‖v‖) := mul_le_mul_of_nonneg_left (norm_inner_le_norm h v) (by positivity)
        _ = 2 * ‖v‖ * ‖h‖ := by ring)

@[simp]
theorem twoReInnerCLM_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] (v h : E) :
    twoReInnerCLM v h = 2 * (⟪h, v⟫_ℂ).re := by
  rfl

/-- Repaired SDE Hamiltonian energy functional on $\mathbb{H}_{\mathrm{SP}}^{\odot N}$:
$\mathcal{E}_{\mathrm{SDE}}[\psi] = \langle \psi \mid \mathcal{H}_o \psi \rangle -
\frac{t}{2} \|\psi \odot \psi\|^2$, whose Wirtinger gradient equals
$\mathcal{H}_o \psi - t \mathcal{B}_\psi \mathcal{B}_\psi^\dagger \psi$. -/
noncomputable def sdeEnergyFunctional (U μ t : ℝ) (N : ℕ) (ψ : particleSubspace N) : ℝ :=
  (⟪ψ.1, (boseHubbardOnParticle U μ N ψ).1⟫_ℂ).re - (t / 2) * ‖symMulFock ψ.2 ψ.2‖ ^ 2

private lemma inner_boseHubbard_symm (U μ : ℝ) (N : ℕ) (ψ φ : particleSubspace N) :
    ⟪ψ.1, (boseHubbardOnParticle U μ N φ).1⟫_ℂ = ⟪(boseHubbardOnParticle U μ N ψ).1, φ.1⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [boseHubbardOnParticle_apply, boseHubbardOnParticle_apply, RCLike.inner_apply,
    RCLike.inner_apply, map_mul, Complex.conj_ofReal]; ring

private lemma inner_boseHubbard_im_eq_zero (U μ : ℝ) (N : ℕ) (ψ : particleSubspace N) :
    (⟪ψ.1, (boseHubbardOnParticle U μ N ψ).1⟫_ℂ).im = 0 := by
  have h := inner_boseHubbard_symm U μ N ψ ψ
  rw [← inner_conj_symm] at h
  have him := congrArg Complex.im h
  simp only [Complex.conj_im] at him
  have h2 : (⟪(boseHubbardOnParticle U μ N ψ).1, ψ.1⟫_ℂ).im = 0 := by linarith
  have h3 := congrArg Complex.im (inner_boseHubbard_symm U μ N ψ ψ)
  linarith

private lemma hasFDerivAt_norm_sq_complex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] (v : E) :
    HasFDerivAt (fun x : E ↦ ‖x‖ ^ 2) (twoReInnerCLM v) v := by
  refine hasFDerivAt_iff_isLittleO_nhds_zero.mpr ?_
  have heq : (fun h : E ↦ ‖v + h‖ ^ 2 - ‖v‖ ^ 2 - twoReInnerCLM v h) = fun h ↦ ‖h‖ ^ 2 := by
    ext h
    have hre : (⟪v, h⟫_ℂ).re = (⟪h, v⟫_ℂ).re := by rw [← inner_conj_symm, Complex.conj_re]
    rw [norm_add_sq (𝕜 := ℂ), twoReInnerCLM_apply]
    change ‖v‖ ^ 2 + 2 * (⟪v, h⟫_ℂ).re + ‖h‖ ^ 2 - ‖v‖ ^ 2 - 2 * (⟪h, v⟫_ℂ).re = ‖h‖ ^ 2
    rw [hre]; ring
  rw [heq]
  refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
  filter_upwards [Metric.ball_mem_nhds (0 : E) hc] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg _)

private lemma hasFDerivAt_boseHubbard_quad (U μ : ℝ) (N : ℕ) (ψ : particleSubspace N) :
    HasFDerivAt (fun φ : particleSubspace N ↦ (⟪φ.1, (boseHubbardOnParticle U μ N φ).1⟫_ℂ).re)
      (twoReInnerCLM (boseHubbardOnParticle U μ N ψ)) ψ := by
  refine hasFDerivAt_iff_isLittleO_nhds_zero.mpr ?_
  let H := boseHubbardOnParticle U μ N
  have hdiff : ∀ h : particleSubspace N,
      (⟪(ψ + h).1, (H (ψ + h)).1⟫_ℂ).re - (⟪ψ.1, (H ψ).1⟫_ℂ).re -
        twoReInnerCLM (H ψ) h = (⟪h.1, (H h).1⟫_ℂ).re := fun h ↦ by
    have hadd : (H (ψ + h)).1 = (H ψ).1 + (H h).1 := by rw [map_add]; rfl
    have hre : (⟪(H ψ).1, h.1⟫_ℂ).re = (⟪h.1, (H ψ).1⟫_ℂ).re := by
      rw [← inner_conj_symm, Complex.conj_re]
    change (⟪ψ.1 + h.1, (H (ψ + h)).1⟫_ℂ).re - (⟪ψ.1, (H ψ).1⟫_ℂ).re -
      2 * (⟪h.1, (H ψ).1⟫_ℂ).re = (⟪h.1, (H h).1⟫_ℂ).re
    rw [hadd, inner_add_left, inner_add_right, inner_add_right, Complex.add_re, Complex.add_re,
      Complex.add_re, inner_boseHubbard_symm U μ N ψ h, hre]; ring
  have heq : (fun h : particleSubspace N ↦
      (⟪(ψ + h).1, (boseHubbardOnParticle U μ N (ψ + h)).1⟫_ℂ).re -
        (⟪ψ.1, (boseHubbardOnParticle U μ N ψ).1⟫_ℂ).re -
        twoReInnerCLM (boseHubbardOnParticle U μ N ψ) h) =
      fun h ↦ (⟪h.1, (H h).1⟫_ℂ).re := funext hdiff
  rw [heq]
  refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
  filter_upwards [Metric.ball_mem_nhds (0 : particleSubspace N)
      (show 0 < c / (‖H‖ + 1) by positivity)] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  rw [Real.norm_eq_abs]
  have hle1 : |(⟪h.1, (H h).1⟫_ℂ).re| ≤ ‖h‖ * (‖H‖ * ‖h‖) :=
    (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm h.1 (H h).1).trans
      (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm H h) (norm_nonneg _)))
  have hlt : ‖H‖ * ‖h‖ ≤ c := by
    have h1 : ‖h‖ * (‖H‖ + 1) < c := (lt_div_iff₀ (by positivity : (0 : ℝ) < ‖H‖ + 1)).mp hh
    nlinarith [norm_nonneg h, norm_nonneg H]
  nlinarith [norm_nonneg h]

private lemma hasFDerivAt_symMul_sq (N : ℕ) (ψ : particleSubspace N) :
    HasFDerivAt (fun φ : particleSubspace N ↦ ‖symMulFock φ.2 φ.2‖ ^ 2)
      ((2 : ℝ) • twoReInnerCLM (cubicNonlinParticle ψ)) ψ := by
  have hsym : HasFDerivAt (fun φ : particleSubspace N ↦ symMulFock φ.2 φ.2)
      (((2 : ℂ) • symMulCLM ψ).restrictScalars ℝ) ψ := by
    refine hasFDerivAt_iff_isLittleO_nhds_zero.mpr ?_
    have hdiff : ∀ h : particleSubspace N,
        symMulFock (ψ + h).2 (ψ + h).2 - symMulFock ψ.2 ψ.2 -
          (((2 : ℂ) • symMulCLM ψ).restrictScalars ℝ) h = symMulFock h.2 h.2 := fun h ↦ by
      have h1 : symMulFock (ψ + h).2 (ψ + h).2 =
          symMulFock ψ.2 (ψ + h).2 + symMulFock h.2 (ψ + h).2 :=
        symMulFock_add_left ψ.2 h.2 (ψ + h).2
      have h2 : symMulFock ψ.2 (ψ + h).2 = symMulFock ψ.2 ψ.2 + symMulFock h.2 ψ.2 := by
        rw [symMulFock_comm ψ.2 (ψ + h).2, symMulFock_add_left ψ.2 h.2 ψ.2]
      have h3 : symMulFock h.2 (ψ + h).2 = symMulFock h.2 ψ.2 + symMulFock h.2 h.2 := by
        rw [symMulFock_comm h.2 (ψ + h).2, symMulFock_add_left ψ.2 h.2 h.2,
          symMulFock_comm ψ.2 h.2]
      have h2smul : (((2 : ℂ) • symMulCLM ψ).restrictScalars ℝ) h =
          (2 : ℂ) • symMulFock h.2 ψ.2 := by
        change ((2 : ℂ) • symMulCLM ψ) h = _
        rw [smul_apply, symMulCLM_apply]
      rw [h2smul, h1, h2, h3, two_smul]
      abel
    simp_rw [hdiff]
    let C : ℝ := Real.sqrt (Nat.choose (2 * N) N : ℝ)
    refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : particleSubspace N)
        (show 0 < c / (C + 1) by positivity)] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    have hbound : ‖symMulFock h.2 h.2‖ ≤ C * ‖h‖ ^ 2 := by
      have hsq := norm_symMulFock_sq_le h.2 h.2
      have hrhs : (C * ‖h‖ ^ 2) ^ 2 = (Nat.choose (2 * N) N : ℝ) * ‖h.1‖ ^ 2 * ‖h.1‖ ^ 2 := by
        change (C * ‖h.1‖ ^ 2) ^ 2 = _
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
      have hnn : 0 ≤ C * ‖h‖ ^ 2 := by positivity
      nlinarith [norm_nonneg (symMulFock h.2 h.2)]
    have hlt : C * ‖h‖ ≤ c := by
      have h1 : ‖h‖ * (C + 1) < c := (lt_div_iff₀ (by positivity : (0 : ℝ) < C + 1)).mp hh
      nlinarith [norm_nonneg h, Real.sqrt_nonneg (Nat.choose (2 * N) N : ℝ)]
    calc ‖symMulFock h.2 h.2‖
        ≤ (C * ‖h‖) * ‖h‖ := by linarith [show C * ‖h‖ ^ 2 = (C * ‖h‖) * ‖h‖ by ring]
      _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hlt (norm_nonneg _)
  have hcomp := (hasFDerivAt_norm_sq_complex (symMulFock ψ.2 ψ.2)).comp ψ hsym
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
  have h2smul : (((2 : ℂ) • symMulCLM ψ).restrictScalars ℝ) h =
      (2 : ℂ) • symMulFock h.2 ψ.2 := by
    change ((2 : ℂ) • symMulCLM ψ) h = _
    rw [smul_apply, symMulCLM_apply]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, twoReInnerCLM_apply, smul_eq_mul, h2smul]
  change 2 * (⟪(2 : ℂ) • symMulFock h.2 ψ.2, symMulFock ψ.2 ψ.2⟫_ℂ).re =
    2 * (2 * (⟪h.1, cubicNonlinFock ψ⟫_ℂ).re)
  rw [inner_cubicNonlinFock, inner_smul_left, map_ofNat, Complex.mul_re,
    Complex.re_ofNat, Complex.im_ofNat]; ring

/-- **Fréchet derivative of `energyFunctional`**: the Wirtinger gradient of
$\langle \psi \mid \mathcal{H}_o \psi \rangle - \frac{t}{4} \|\psi \odot \psi\|^2$ is
$\mathcal{H}_o \psi - \frac{t}{2} \mathcal{B}_\psi \mathcal{B}_\psi^\dagger \psi$
(factor $t / 2$, not $t$). -/
theorem hasFDerivAt_energyFunctional (U μ t : ℝ) (N : ℕ) (ψ : particleSubspace N) :
    HasFDerivAt (energyFunctional U μ t N)
      (twoReInnerCLM
        (boseHubbardOnParticle U μ N ψ - ((t / 2 : ℝ) : ℂ) • cubicNonlinParticle ψ)) ψ := by
  have h := (hasFDerivAt_boseHubbard_quad U μ N ψ).sub
    ((hasFDerivAt_symMul_sq N ψ).const_mul (t / 4))
  have hfn : ((fun φ : particleSubspace N ↦
      (⟪φ.1, (boseHubbardOnParticle U μ N φ).1⟫_ℂ).re) -
      fun φ : particleSubspace N ↦ t / 4 * ‖symMulFock φ.2 φ.2‖ ^ 2) =
      energyFunctional U μ t N := funext fun _ ↦ rfl
  rw [hfn] at h
  refine h.congr_fderiv (ContinuousLinearMap.ext fun hvec ↦ ?_)
  simp only [sub_apply, smul_apply, smul_eq_mul, twoReInnerCLM_apply]
  change 2 * (⟪hvec.1, (boseHubbardOnParticle U μ N ψ).1⟫_ℂ).re -
      t / 4 * (2 * (2 * (⟪hvec.1, cubicNonlinFock ψ⟫_ℂ).re)) =
    2 * (⟪hvec.1, (boseHubbardOnParticle U μ N ψ).1 -
      ((t / 2 : ℝ) : ℂ) • cubicNonlinFock ψ⟫_ℂ).re
  rw [inner_sub_right, inner_smul_right, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]; ring

/-- **Fréchet derivative of `sdeEnergyFunctional`**: the Wirtinger gradient of the repaired energy
functional $\langle \psi \mid \mathcal{H}_o \psi \rangle - \frac{t}{2} \|\psi \odot \psi\|^2$ is
precisely $\mathcal{H}_o \psi - t \mathcal{B}_\psi \mathcal{B}_\psi^\dagger \psi$. -/
theorem hasFDerivAt_sdeEnergyFunctional (U μ t : ℝ) (N : ℕ) (ψ : particleSubspace N) :
    HasFDerivAt (sdeEnergyFunctional U μ t N)
      (twoReInnerCLM
        (boseHubbardOnParticle U μ N ψ - (t : ℂ) • cubicNonlinParticle ψ)) ψ := by
  have h := (hasFDerivAt_boseHubbard_quad U μ N ψ).sub
    ((hasFDerivAt_symMul_sq N ψ).const_mul (t / 2))
  refine h.congr_fderiv (ContinuousLinearMap.ext fun hvec ↦ ?_)
  simp only [sub_apply, smul_apply, smul_eq_mul, twoReInnerCLM_apply]
  change 2 * (⟪hvec.1, (boseHubbardOnParticle U μ N ψ).1⟫_ℂ).re -
      t / 2 * (2 * (2 * (⟪hvec.1, cubicNonlinFock ψ⟫_ℂ).re)) =
    2 * (⟪hvec.1, (boseHubbardOnParticle U μ N ψ).1 -
      (t : ℂ) • cubicNonlinFock ψ⟫_ℂ).re
  rw [inner_sub_right, inner_smul_right, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]; ring

/-- **Norm conservation** along any solution of the operator SDE with
$\hbar \ne 0$. -/
theorem operatorSDE_norm_conserved {hbar : ℝ} (hh : hbar ≠ 0) (U μ t : ℝ) (N : ℕ)
    {ψ : ℝ → particleSubspace N} (hSDE : SatisfiesOperatorSDE hbar U μ t N ψ) (τ : ℝ) :
    HasDerivAt (fun s ↦ ‖(ψ s).1‖ ^ 2) 0 τ := by
  obtain ⟨d, hd, heq⟩ := hSDE τ
  have hnorm : HasDerivAt (fun s ↦ ‖ψ s‖ ^ 2) (2 * (⟪d, ψ τ⟫_ℂ).re) τ :=
    (hasFDerivAt_norm_sq_complex (ψ τ)).comp_hasDerivAt τ hd
  have him : (⟪(ψ τ).1, (Complex.I * (hbar : ℂ)) • d.1⟫_ℂ).im = 0 := by
    rw [heq, inner_sub_right, inner_smul_right, inner_cubicNonlinFock, inner_self_eq_norm_sq_to_K,
      Complex.sub_im, inner_boseHubbard_im_eq_zero]
    have hreal : ((t : ℂ) * (RCLike.ofReal ‖symMulFock (ψ τ).2 (ψ τ).2‖ ^ 2 : ℂ)).im = 0 := by
      change ((t : ℂ) * ((‖symMulFock (ψ τ).2 (ψ τ).2‖ : ℂ) ^ 2)).im = 0
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_im]
    rw [hreal, sub_self]
  rw [inner_smul_right, Complex.mul_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im] at him
  have hre : (⟪(ψ τ).1, d.1⟫_ℂ).re = 0 := by
    have hmul : hbar * (⟪(ψ τ).1, d.1⟫_ℂ).re = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hh
  have hre' : (⟪d, ψ τ⟫_ℂ).re = 0 := by
    change (⟪d.1, (ψ τ).1⟫_ℂ).re = 0
    rw [← inner_conj_symm, Complex.conj_re]; exact hre
  have h0 : 2 * (⟪d, ψ τ⟫_ℂ).re = 0 := by rw [hre', mul_zero]
  rw [h0] at hnorm
  exact hnorm

/-- **Energy conservation**: `sdeEnergyFunctional U μ t N` is conserved along every solution of
the operator SDE. -/
theorem operatorSDE_sdeEnergy_conserved (hbar U μ t : ℝ) (N : ℕ) {ψ : ℝ → particleSubspace N}
    (hSDE : SatisfiesOperatorSDE hbar U μ t N ψ) (τ : ℝ) :
    HasDerivAt (fun s ↦ sdeEnergyFunctional U μ t N (ψ s)) 0 τ := by
  obtain ⟨d, hd, heq⟩ := hSDE τ
  have hcomp := (hasFDerivAt_sdeEnergyFunctional U μ t N (ψ τ)).comp_hasDerivAt τ hd
  have h0 : twoReInnerCLM (boseHubbardOnParticle U μ N (ψ τ) -
      (t : ℂ) • cubicNonlinParticle (ψ τ)) d = 0 := by
    rw [twoReInnerCLM_apply]
    change 2 * (⟪d.1, (boseHubbardOnParticle U μ N (ψ τ)).1 -
      (t : ℂ) • cubicNonlinFock (ψ τ)⟫_ℂ).re = 0
    rw [← heq, inner_smul_right, inner_self_eq_norm_sq_to_K]
    have hreal : (RCLike.ofReal ‖d.1‖ ^ 2 : ℂ) = ((‖d.1‖ ^ 2 : ℝ) : ℂ) := by
      change ((‖d.1‖ : ℂ) ^ 2) = _; rw [Complex.ofReal_pow]
    rw [hreal]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [h0] at hcomp
  exact hcomp

/-- **Erratum 4a (`\label{Energy}`, line 918, Wirtinger factor)**: on the normalized
single-particle state $|2\rangle$, the Wirtinger gradient of `energyFunctional` differs from the
SDE right-hand side $\mathcal{H}_o |2\rangle - t \mathcal{B}_{|2\rangle}
\mathcal{B}_{|2\rangle}^\dagger |2\rangle$ whenever $t \ne 0$. -/
theorem erratum_energy_wirtinger_factor (U μ t : ℝ) (ht : t ≠ 0) :
    let ψ : particleSubspace 1 :=
      ⟨ket 2, (ket_mem_particleSubspace_iff 2 1).mpr (omegaTotal_prime ⟨2, Nat.prime_two⟩)⟩
    ‖ψ.1‖ = 1 ∧
    fderiv ℝ (energyFunctional U μ t 1) ψ ψ = -2 * μ - t ∧
    fderiv ℝ (sdeEnergyFunctional U μ t 1) ψ ψ = -2 * μ - 2 * t ∧
    boseHubbardOnParticle U μ 1 ψ - ((t / 2 : ℝ) : ℂ) • cubicNonlinParticle ψ ≠
      boseHubbardOnParticle U μ 1 ψ - (t : ℂ) • cubicNonlinParticle ψ := by
  intro ψ
  have hnorm : ‖ψ.1‖ = 1 := norm_ket 2
  have h2p : omegaTotal 2 = 1 := omegaTotal_prime ⟨2, Nat.prime_two⟩
  have hQ2 : factorSqSum 2 = 1 := factorSqSum_prime ⟨2, Nat.prime_two⟩
  have hbh : (⟪ψ.1, (boseHubbardOnParticle U μ 1 ψ).1⟫_ℂ).re = -μ := by
    change (⟪ket 2, (boseHubbardOnParticle U μ 1 ψ).1⟫_ℂ).re = -μ
    rw [inner_ket_left, boseHubbardOnParticle_apply, boseHubbardDiagCoeff_def, h2p, hQ2]
    change (((U / 2 * (1 : ℕ) - (U / 2 + μ) * (1 : ℕ) : ℝ) : ℂ) * ket 2 2).re = -μ
    simp
  have hsym : symMulFock ψ.2 ψ.2 = ket ((2 : ℕ+) * 2) := by
    ext m; rw [symMulFock_apply]; exact congrFun (dirichletProd_ket 2 2) m
  have hcub : (⟪ψ.1, cubicNonlinFock ψ⟫_ℂ).re = 1 := by
    rw [inner_cubicNonlinFock, hsym, inner_ket]; simp
  have hf1 : fderiv ℝ (energyFunctional U μ t 1) ψ ψ = -2 * μ - t := by
    rw [(hasFDerivAt_energyFunctional U μ t 1 ψ).fderiv, twoReInnerCLM_apply]
    change 2 * (⟪ψ.1, (boseHubbardOnParticle U μ 1 ψ).1 -
      ((t / 2 : ℝ) : ℂ) • cubicNonlinFock ψ⟫_ℂ).re = -2 * μ - t
    rw [inner_sub_right, inner_smul_right, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, hbh, hcub]; ring
  have hf2 : fderiv ℝ (sdeEnergyFunctional U μ t 1) ψ ψ = -2 * μ - 2 * t := by
    rw [(hasFDerivAt_sdeEnergyFunctional U μ t 1 ψ).fderiv, twoReInnerCLM_apply]
    change 2 * (⟪ψ.1, (boseHubbardOnParticle U μ 1 ψ).1 -
      (t : ℂ) • cubicNonlinFock ψ⟫_ℂ).re = -2 * μ - 2 * t
    rw [inner_sub_right, inner_smul_right, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, hbh, hcub]; ring
  refine ⟨hnorm, hf1, hf2, fun heq ↦ ht ?_⟩
  have hval := congrArg (fun v : particleSubspace 1 ↦ twoReInnerCLM v ψ) heq
  rw [← (hasFDerivAt_energyFunctional U μ t 1 ψ).fderiv,
    ← (hasFDerivAt_sdeEnergyFunctional U μ t 1 ψ).fderiv, hf1, hf2] at hval
  linarith

/-! ### Section 2: Two-Site Two-Particle Hamiltonian ODE and Erratum 4a -/

/-- Two-site two-particle Hamiltonian ODE system (`\label{time-three}`, lines 753--760) for
$\hbar = 1$. -/
def SatisfiesTwoSiteODE (U μ t : ℝ) (x y z : ℝ → ℂ) : Prop :=
  ∀ τ : ℝ, ∃ dx dy dz : ℂ,
    HasDerivAt x dx τ ∧ HasDerivAt y dy τ ∧ HasDerivAt z dz τ ∧
    Complex.I * dx = ((U - 2 * μ : ℝ) : ℂ) * x τ -
      (t : ℂ) * ((((‖x τ‖ ^ 2 + 2 * ‖y τ‖ ^ 2 + 2 * ‖z τ‖ ^ 2 : ℝ) : ℂ) * x τ) +
        star (z τ) * (y τ) ^ 2) ∧
    Complex.I * dy = ((-2 * μ : ℝ) : ℂ) * y τ -
      (t : ℂ) * ((((2 * ‖x τ‖ ^ 2 + ‖y τ‖ ^ 2 + 2 * ‖z τ‖ ^ 2 : ℝ) : ℂ) * y τ) +
        2 * x τ * star (y τ) * z τ) ∧
    Complex.I * dz = ((U - 2 * μ : ℝ) : ℂ) * z τ -
      (t : ℂ) * ((((2 * ‖x τ‖ ^ 2 + 2 * ‖y τ‖ ^ 2 + ‖z τ‖ ^ 2 : ℝ) : ℂ) * z τ) +
        star (x τ) * (y τ) ^ 2)

/-- Two-site Hamiltonian energy functional $\mathcal{E}(x, y, z)$ from Section 4.1 (line 773). -/
noncomputable def twoSiteHamiltonian (U μ t : ℝ) (x y z : ℂ) : ℝ :=
  ((U / 2 - μ) * (‖x‖ ^ 2 + ‖z‖ ^ 2) - μ * ‖y‖ ^ 2) -
    t * ((1 / 4) * (‖x‖ ^ 4 + ‖y‖ ^ 4 + ‖z‖ ^ 4) +
      ‖x‖ ^ 2 * ‖y‖ ^ 2 + ‖y‖ ^ 2 * ‖z‖ ^ 2 + ‖z‖ ^ 2 * ‖x‖ ^ 2 +
      (star x * y ^ 2 * star z).re)

private lemma prime_coe_val (p : Nat.Primes) : ((p : ℕ+) : ℕ) = (p : ℕ) := rfl

private lemma prime_pow_eq_iff {p q : Nat.Primes} (hpq : p ≠ q) {a b c d : ℕ} :
    (p : ℕ+) ^ a * (q : ℕ+) ^ b = (p : ℕ+) ^ c * (q : ℕ+) ^ d ↔ a = c ∧ b = d := by
  have hval : (p : ℕ) ≠ (q : ℕ) := fun h ↦ hpq (Subtype.ext h)
  constructor
  · intro h
    have hv := congrArg PNat.val h
    have hfp := congrArg (fun m : ℕ ↦ m.factorization p) hv
    have hfq := congrArg (fun m : ℕ ↦ m.factorization q) hv
    simp only [PNat.mul_coe, PNat.pow_coe, prime_coe_val,
      Nat.factorization_mul (pow_ne_zero _ p.prop.ne_zero) (pow_ne_zero _ q.prop.ne_zero),
      Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      p.prop.factorization, q.prop.factorization, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hval, Finsupp.single_eq_of_ne hval.symm, mul_one, mul_zero,
      add_zero, zero_add] at hfp hfq
    exact ⟨hfp, hfq⟩
  · rintro ⟨rfl, rfl⟩; rfl

private lemma factorSqSum_prime_mul {p q : Nat.Primes} (hpq : p ≠ q) :
    factorSqSum ((p : ℕ+) * (q : ℕ+)) = 2 := by
  have hval : (p : ℕ) ≠ (q : ℕ) := fun h ↦ hpq (Subtype.ext h)
  rw [factorSqSum_eq_sum_primeFactors, PNat.mul_coe, prime_coe_val, prime_coe_val,
    Nat.primeFactors_mul p.prop.ne_zero q.prop.ne_zero, p.prop.primeFactors, q.prop.primeFactors,
    Finset.union_comm, Finset.singleton_union, Finset.sum_pair hval.symm]
  simp [Nat.factorization_mul p.prop.ne_zero q.prop.ne_zero, p.prop.factorization,
    q.prop.factorization, hval, hval.symm]

private lemma boseHubbardDiagCoeff_twoSite {p q : Nat.Primes} (hpq : p ≠ q) (U μ : ℝ) :
    boseHubbardDiagCoeff U μ ((p : ℕ+) ^ 2) = U - 2 * μ ∧
    boseHubbardDiagCoeff U μ ((p : ℕ+) * (q : ℕ+)) = -2 * μ ∧
    boseHubbardDiagCoeff U μ ((q : ℕ+) ^ 2) = U - 2 * μ := by
  have h1 : omegaTotal ((p : ℕ+) ^ 2) = 2 := omegaTotal_prime_pow p 2
  have h2 : omegaTotal ((p : ℕ+) * (q : ℕ+)) = 2 := by
    rw [omegaTotal_mul, omegaTotal_prime, omegaTotal_prime]
  have h3 : omegaTotal ((q : ℕ+) ^ 2) = 2 := omegaTotal_prime_pow q 2
  have q1 : factorSqSum ((p : ℕ+) ^ 2) = 4 := by rw [factorSqSum_prime_pow p 2]; norm_num
  have q2 : factorSqSum ((p : ℕ+) * (q : ℕ+)) = 2 := factorSqSum_prime_mul hpq
  have q3 : factorSqSum ((q : ℕ+) ^ 2) = 4 := by rw [factorSqSum_prime_pow q 2]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [boseHubbardDiagCoeff_def, h1, q1]; push_cast; ring
  · rw [boseHubbardDiagCoeff_def, h2, q2]; push_cast; ring
  · rw [boseHubbardDiagCoeff_def, h3, q3]; push_cast; ring

private lemma star_mul_self_ofReal_sq (w : ℂ) : star w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

private lemma twoSite_distinct {p q : Nat.Primes} (hpq : p ≠ q) :
    (p : ℕ+) ^ 2 ≠ (p : ℕ+) * (q : ℕ+) ∧
    (p : ℕ+) ^ 2 ≠ (q : ℕ+) ^ 2 ∧
    (p : ℕ+) * (q : ℕ+) ≠ (q : ℕ+) ^ 2 := by
  have h : ∀ a b c d : ℕ, (a ≠ c ∨ b ≠ d) →
      (p : ℕ+) ^ a * (q : ℕ+) ^ b ≠ (p : ℕ+) ^ c * (q : ℕ+) ^ d := fun a b c d hne heq ↦ by
    have := (prime_pow_eq_iff hpq).mp heq; omega
  refine ⟨by simpa using h 2 0 1 1 (by omega),
    by simpa using h 2 0 0 2 (by omega),
    by simpa using h 1 1 0 2 (by omega)⟩

private lemma twoSiteState_coords {p q : Nat.Primes} (hpq : p ≠ q) (x y z : ℂ) :
    twoSiteState p q x y z ((p : ℕ+) ^ 2) = x ∧
    twoSiteState p q x y z ((p : ℕ+) * (q : ℕ+)) = y ∧
    twoSiteState p q x y z ((q : ℕ+) ^ 2) = z := by
  obtain ⟨h12, h13, h23⟩ := twoSite_distinct hpq
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [twoSiteState_apply, ket_apply, h12, h12.symm, h13, h13.symm, h23, h23.symm]

private lemma twoSiteState_off {p q : Nat.Primes} (x y z : ℂ) {r : ℕ+}
    (hr : r ∉ ({(p : ℕ+) ^ 2, (p : ℕ+) * (q : ℕ+), (q : ℕ+) ^ 2} : Finset ℕ+)) :
    twoSiteState p q x y z r = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
  simp [twoSiteState_apply, ket_apply, hr.1, hr.2.1, hr.2.2]

/-- Exact coordinate evaluation of `cubicNonlinSeq` on `twoSiteState p q x y z` (and vanishing
outside $\{p^2, pq, q^2\}$). -/
theorem cubicNonlinSeq_twoSiteState {p q : Nat.Primes} (hpq : p ≠ q) (x y z : ℂ) :
    let ψ := twoSiteState p q x y z
    cubicNonlinSeq ψ ((p : ℕ+) ^ 2) =
      (((‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 + 2 * ‖z‖ ^ 2 : ℝ) : ℂ) * x) + star z * y ^ 2 ∧
    cubicNonlinSeq ψ ((p : ℕ+) * (q : ℕ+)) =
      (((2 * ‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * ‖z‖ ^ 2 : ℝ) : ℂ) * y) + 2 * x * star y * z ∧
    cubicNonlinSeq ψ ((q : ℕ+) ^ 2) =
      (((2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ) * z) + star x * y ^ 2 ∧
    ∀ m : ℕ+, m ∉ ({(p : ℕ+) ^ 2, (p : ℕ+) * (q : ℕ+), (q : ℕ+) ^ 2} : Finset ℕ+) →
      cubicNonlinSeq ψ m = 0 := by
  intro ψ
  obtain ⟨h12, h13, h23⟩ := twoSite_distinct hpq
  obtain ⟨hψ1, hψ2, hψ3⟩ := twoSiteState_coords hpq x y z
  have htsum : ∀ m : ℕ+, cubicNonlinSeq ψ m =
      star x * dirichletProd ψ ψ ((p : ℕ+) ^ 2 * m) +
      star y * dirichletProd ψ ψ ((p : ℕ+) * (q : ℕ+) * m) +
      star z * dirichletProd ψ ψ ((q : ℕ+) ^ 2 * m) := fun m ↦ by
    rw [cubicNonlinSeq_def, dirichletAdjMul_def,
      tsum_eq_sum (s := ({(p : ℕ+) ^ 2, (p : ℕ+) * (q : ℕ+), (q : ℕ+) ^ 2} : Finset ℕ+))]
    · rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
        Finset.sum_singleton, hψ1, hψ2, hψ3]; ring
    · intro r hr; rw [twoSiteState_off x y z hr, star_zero, zero_mul]
  obtain ⟨c40, c31, c22, c13, c04, coff⟩ := dirichletProd_twoSiteState_coords hpq x y z
  have hmul_eq :
      (p : ℕ+) ^ 2 * (p : ℕ+) ^ 2 = (p : ℕ+) ^ 4 ∧
      (p : ℕ+) * (q : ℕ+) * (p : ℕ+) ^ 2 = (p : ℕ+) ^ 3 * (q : ℕ+) ∧
      (q : ℕ+) ^ 2 * (p : ℕ+) ^ 2 = (p : ℕ+) ^ 2 * (q : ℕ+) ^ 2 ∧
      (p : ℕ+) ^ 2 * ((p : ℕ+) * (q : ℕ+)) = (p : ℕ+) ^ 3 * (q : ℕ+) ∧
      (p : ℕ+) * (q : ℕ+) * ((p : ℕ+) * (q : ℕ+)) = (p : ℕ+) ^ 2 * (q : ℕ+) ^ 2 ∧
      (q : ℕ+) ^ 2 * ((p : ℕ+) * (q : ℕ+)) = (p : ℕ+) * (q : ℕ+) ^ 3 ∧
      (p : ℕ+) ^ 2 * (q : ℕ+) ^ 2 = (p : ℕ+) ^ 2 * (q : ℕ+) ^ 2 ∧
      (p : ℕ+) * (q : ℕ+) * (q : ℕ+) ^ 2 = (p : ℕ+) * (q : ℕ+) ^ 3 ∧
      (q : ℕ+) ^ 2 * (q : ℕ+) ^ 2 = (q : ℕ+) ^ 4 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_⟩ <;> ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [htsum, hmul_eq.1, hmul_eq.2.1, hmul_eq.2.2.1, c40, c31, c22]
    have hx := star_mul_self_ofReal_sq x; have hy := star_mul_self_ofReal_sq y
    have hz := star_mul_self_ofReal_sq z; push_cast at hx hy hz ⊢
    linear_combination x * hx + 2 * x * hy + 2 * x * hz
  · rw [htsum, hmul_eq.2.2.2.1, hmul_eq.2.2.2.2.1, hmul_eq.2.2.2.2.2.1, c31, c22, c13]
    have hx := star_mul_self_ofReal_sq x; have hy := star_mul_self_ofReal_sq y
    have hz := star_mul_self_ofReal_sq z; push_cast at hx hy hz ⊢
    linear_combination 2 * y * hx + y * hy + 2 * y * hz
  · rw [htsum, hmul_eq.2.2.2.2.2.2.1, hmul_eq.2.2.2.2.2.2.2.1, hmul_eq.2.2.2.2.2.2.2.2,
      c22, c13, c04]
    have hx := star_mul_self_ofReal_sq x; have hy := star_mul_self_ofReal_sq y
    have hz := star_mul_self_ofReal_sq z; push_cast at hx hy hz ⊢
    linear_combination 2 * z * hx + 2 * z * hy + z * hz
  · intro m hm
    let v : ℕ → ℕ → ℕ+ := fun a b ↦ (p : ℕ+) ^ a * (q : ℕ+) ^ b
    have hnot5 : ∀ a b : ℕ, a + b = 2 →
        v a b * m ∉ ({(p : ℕ+) ^ 4, (p : ℕ+) ^ 3 * (q : ℕ+), (p : ℕ+) ^ 2 * (q : ℕ+) ^ 2,
          (p : ℕ+) * (q : ℕ+) ^ 3, (q : ℕ+) ^ 4} : Finset ℕ+) := by
      intro a b hab hmem
      have hfactor : ∀ c d : ℕ, c + d = 4 → v a b * m ≠ v c d := fun c d hcd heq ↦ by
        have hdv : ((v a b : ℕ+) : ℕ) ∣ ((v c d : ℕ+) : ℕ) :=
          ⟨(m : ℕ), by simpa [PNat.mul_coe] using (congrArg PNat.val heq).symm⟩
        have hle : ∀ ℓ : ℕ, ((v a b : ℕ+) : ℕ).factorization ℓ ≤
            ((v c d : ℕ+) : ℕ).factorization ℓ :=
          fun ℓ ↦ (Nat.factorization_le_iff_dvd (v a b).ne_zero (v c d).ne_zero).mpr hdv ℓ
        have hval : (p : ℕ) ≠ (q : ℕ) := fun h ↦ hpq (Subtype.ext h)
        have ha_le : a ≤ c := by
          have := hle p
          simp only [v, PNat.mul_coe, PNat.pow_coe, prime_coe_val,
            Nat.factorization_mul (pow_ne_zero _ p.prop.ne_zero) (pow_ne_zero _ q.prop.ne_zero),
            Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
            p.prop.factorization, q.prop.factorization, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne hval, mul_one, mul_zero, add_zero] at this
          exact this
        have hb_le : b ≤ d := by
          have := hle q
          simp only [v, PNat.mul_coe, PNat.pow_coe, prime_coe_val,
            Nat.factorization_mul (pow_ne_zero _ p.prop.ne_zero) (pow_ne_zero _ q.prop.ne_zero),
            Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
            p.prop.factorization, q.prop.factorization, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne hval.symm, mul_one, mul_zero, zero_add] at this
          exact this
        have hm_eq : m = v (c - a) (d - b) := by
          apply mul_left_cancel (a := v a b)
          rw [heq]; dsimp only [v]
          have h1 : (p : ℕ+) ^ a * (p : ℕ+) ^ (c - a) = (p : ℕ+) ^ c := by
            rw [← pow_add, Nat.add_sub_of_le ha_le]
          have h2 : (q : ℕ+) ^ b * (q : ℕ+) ^ (d - b) = (q : ℕ+) ^ d := by
            rw [← pow_add, Nat.add_sub_of_le hb_le]
          calc (p : ℕ+) ^ c * (q : ℕ+) ^ d
              = ((p : ℕ+) ^ a * (p : ℕ+) ^ (c - a)) * ((q : ℕ+) ^ b * (q : ℕ+) ^ (d - b)) := by
                rw [h1, h2]
            _ = (p : ℕ+) ^ a * (q : ℕ+) ^ b * ((p : ℕ+) ^ (c - a) * (q : ℕ+) ^ (d - b)) := by ring
        apply hm
        have hcases : (c - a = 2 ∧ d - b = 0) ∨ (c - a = 1 ∧ d - b = 1) ∨
            (c - a = 0 ∧ d - b = 2) := by omega
        rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [hm_eq, h1, h2]; simp [v]
        · rw [hm_eq, h1, h2]; simp [v]
        · rw [hm_eq, h1, h2]; simp [v]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h | h | h
      · exact hfactor 4 0 rfl (by simpa [v] using h)
      · exact hfactor 3 1 rfl (by simpa [v] using h)
      · exact hfactor 2 2 rfl (by simpa [v] using h)
      · exact hfactor 1 3 rfl (by simpa [v] using h)
      · exact hfactor 0 4 rfl (by simpa [v] using h)
    rw [htsum, coff _ (by simpa [v] using hnot5 2 0 rfl),
      coff _ (by simpa [v] using hnot5 1 1 rfl),
      coff _ (by simpa [v] using hnot5 0 2 rfl)]
    simp

/-- **Two-site ODE reduction**: for distinct primes $p \ne q$, the two-site
Ansatz $\psi(\tau) = x(\tau)|p^2\rangle + y(\tau)|pq\rangle + z(\tau)|q^2\rangle$ satisfies
`SatisfiesPureSDE 1 U μ t` if and only if $(x, y, z)$ satisfies `SatisfiesTwoSiteODE U μ t`. -/
theorem twoSiteState_sde_iff_ode {p q : Nat.Primes} (hpq : p ≠ q) (U μ t : ℝ)
    (x y z : ℝ → ℂ) :
    SatisfiesPureSDE 1 U μ t (fun τ ↦ twoSiteState p q (x τ) (y τ) (z τ)) ↔
      SatisfiesTwoSiteODE U μ t x y z := by
  have hcoord : ∀ τ : ℝ,
      twoSiteState p q (x τ) (y τ) (z τ) ((p : ℕ+) ^ 2) = x τ ∧
      twoSiteState p q (x τ) (y τ) (z τ) ((p : ℕ+) * (q : ℕ+)) = y τ ∧
      twoSiteState p q (x τ) (y τ) (z τ) ((q : ℕ+) ^ 2) = z τ :=
    fun τ ↦ twoSiteState_coords hpq (x τ) (y τ) (z τ)
  obtain ⟨hbh1, hbh2, hbh3⟩ := boseHubbardDiagCoeff_twoSite hpq U μ
  constructor
  · intro hSDE τ
    obtain ⟨dx, hdx, heqx⟩ := hSDE τ ((p : ℕ+) ^ 2)
    obtain ⟨dy, hdy, heqy⟩ := hSDE τ ((p : ℕ+) * (q : ℕ+))
    obtain ⟨dz, hdz, heqz⟩ := hSDE τ ((q : ℕ+) ^ 2)
    obtain ⟨c1, c2, c3, -⟩ := cubicNonlinSeq_twoSiteState hpq (x τ) (y τ) (z τ)
    refine ⟨dx, dy, dz, by simpa only [(hcoord _).1] using hdx,
      by simpa only [(hcoord _).2.1] using hdy,
      by simpa only [(hcoord _).2.2] using hdz, ?_, ?_, ?_⟩
    · simpa only [Complex.ofReal_one, mul_one, hbh1, (hcoord τ).1, c1] using heqx
    · simpa only [Complex.ofReal_one, mul_one, hbh2, (hcoord τ).2.1, c2] using heqy
    · simpa only [Complex.ofReal_one, mul_one, hbh3, (hcoord τ).2.2, c3] using heqz
  · intro hODE τ m
    obtain ⟨dx, dy, dz, hdx, hdy, hdz, heqx, heqy, heqz⟩ := hODE τ
    obtain ⟨c1, c2, c3, coff⟩ := cubicNonlinSeq_twoSiteState hpq (x τ) (y τ) (z τ)
    by_cases hm1 : m = (p : ℕ+) ^ 2
    · subst hm1
      refine ⟨dx, by simpa only [(hcoord _).1] using hdx, ?_⟩
      simpa only [Complex.ofReal_one, mul_one, hbh1, (hcoord τ).1, c1] using heqx
    · by_cases hm2 : m = (p : ℕ+) * (q : ℕ+)
      · subst hm2
        refine ⟨dy, by simpa only [(hcoord _).2.1] using hdy, ?_⟩
        simpa only [Complex.ofReal_one, mul_one, hbh2, (hcoord τ).2.1, c2] using heqy
      · by_cases hm3 : m = (q : ℕ+) ^ 2
        · subst hm3
          refine ⟨dz, by simpa only [(hcoord _).2.2] using hdz, ?_⟩
          simpa only [Complex.ofReal_one, mul_one, hbh3, (hcoord τ).2.2, c3] using heqz
        · have hnot : m ∉ ({(p : ℕ+) ^ 2, (p : ℕ+) * (q : ℕ+), (q : ℕ+) ^ 2} : Finset ℕ+) := by
            simp [hm1, hm2, hm3]
          have hzero : (fun s ↦ twoSiteState p q (x s) (y s) (z s) m) = fun _ ↦ (0 : ℂ) :=
            funext fun s ↦ twoSiteState_off (x s) (y s) (z s) hnot
          refine ⟨0, hzero.symm ▸ hasDerivAt_const τ (0 : ℂ), ?_⟩
          rw [coff m hnot, show twoSiteState p q (x τ) (y τ) (z τ) m = 0 from congrFun hzero τ]
          simp

/-- Exact relation between `twoSiteHamiltonian` (line 773) and `sdeEnergyFunctional`:
$\mathcal{E}(x, y, z) = \frac{1}{2} \mathcal{E}_{\mathrm{SDE}}[\psi] =
\frac{1}{2} \langle \psi \mid \mathcal{H}_o \psi \rangle - \frac{t}{4} \|\psi \odot \psi\|^2$
(note the factor $\frac{1}{2}$ on the linear term, absent from `\label{Energy}`). -/
theorem twoSiteHamiltonian_eq_half_sdeEnergy {p q : Nat.Primes} (hpq : p ≠ q)
    (U μ t : ℝ) (x y z : ℂ) :
    let ψ : particleSubspace 2 :=
      ⟨twoSiteState p q x y z, twoSiteState_mem_particleSubspace p q x y z⟩
    twoSiteHamiltonian U μ t x y z = (1 / 2) * sdeEnergyFunctional U μ t 2 ψ ∧
    twoSiteHamiltonian U μ t x y z =
      (1 / 2) * (⟪ψ.1, (boseHubbardOnParticle U μ 2 ψ).1⟫_ℂ).re -
        (t / 4) * ‖symMulFock ψ.2 ψ.2‖ ^ 2 := by
  intro ψ
  obtain ⟨h12, h13, h23⟩ := twoSite_distinct hpq
  obtain ⟨hx, hy, hz⟩ := twoSiteState_coords hpq x y z
  obtain ⟨hbh1, hbh2, hbh3⟩ := boseHubbardDiagCoeff_twoSite hpq U μ
  have hmul_re : ∀ (r : ℝ) (w : ℂ), ((r : ℂ) * w * starRingEnd ℂ w).re = r * ‖w‖ ^ 2 :=
    fun r w ↦ by
      rw [← Complex.star_def, show (r : ℂ) * w * star w = (r : ℂ) * (star w * w) by ring,
        star_mul_self_ofReal_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hlin : (⟪ψ.1, (boseHubbardOnParticle U μ 2 ψ).1⟫_ℂ).re =
      (U - 2 * μ) * (‖x‖ ^ 2 + ‖z‖ ^ 2) - 2 * μ * ‖y‖ ^ 2 := by
    rw [lp.inner_eq_tsum,
      tsum_eq_sum (s := ({(p : ℕ+) ^ 2, (p : ℕ+) * (q : ℕ+), (q : ℕ+) ^ 2} : Finset ℕ+))]
    · rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
        Finset.sum_singleton]
      simp only [RCLike.inner_apply, boseHubbardOnParticle_apply, hbh1, hbh2, hbh3, ψ]
      rw [hx, hy, hz, Complex.add_re, Complex.add_re, hmul_re, hmul_re, hmul_re]; ring
    · intro m hm
      change ⟪twoSiteState p q x y z m, (boseHubbardOnParticle U μ 2 ψ).1 m⟫_ℂ = 0
      rw [twoSiteState_off x y z hm, inner_zero_left]
  have hsym : ‖symMulFock ψ.2 ψ.2‖ ^ 2 = twoSiteF x y z := by
    rw [fock_norm_sq_eq_tsum]
    exact (tsum_congr fun m ↦ by rw [symMulFock_apply]).trans
      (symProdSqNorm_twoSiteState hpq x y z)
  have hphase : (star x * y ^ 2 * star z).re = (x * z * star (y ^ 2)).re := by
    rw [← Complex.conj_re, ← Complex.star_def]
    simp only [star_mul, star_pow, star_star]; congr 1; ring
  have hmain : twoSiteHamiltonian U μ t x y z =
      (1 / 2) * (⟪ψ.1, (boseHubbardOnParticle U μ 2 ψ).1⟫_ℂ).re -
        (t / 4) * ‖symMulFock ψ.2 ψ.2‖ ^ 2 := by
    rw [twoSiteHamiltonian, hlin, hsym, twoSiteF_eq_expanded, hphase]; ring
  exact ⟨by rw [hmain, sdeEnergyFunctional]; ring, hmain⟩

/-- **Two-site Wirtinger / Hamiltonian derivative** (lines 763--774): for
$(x, y, z) \in \mathbb{C}^3$, the Fréchet derivative of `twoSiteHamiltonian U μ t` at $(x, y, z)$
evaluated at $(v_x, v_y, v_z)$ equals
$\mathrm{Re}(\overline{R_x} v_x + \overline{R_y} v_y + \overline{R_z} v_z)$ where
$(R_x, R_y, R_z)$ is the right-hand side of, i.e.
$\frac{1}{2} i (\dot{x}, \dot{y}, \dot{z}) = (\partial \mathcal{E}/\partial x^*,
\partial \mathcal{E}/\partial y^*, \partial \mathcal{E}/\partial z^*)$. -/
theorem twoSiteHamiltonian_wirtinger (U μ t : ℝ) (x y z : ℂ) :
    ∃ L : (ℂ × ℂ × ℂ) →L[ℝ] ℝ,
      HasFDerivAt (fun w : ℂ × ℂ × ℂ ↦ twoSiteHamiltonian U μ t w.1 w.2.1 w.2.2) L (x, y, z) ∧
      ∀ vx vy vz : ℂ, L (vx, vy, vz) =
        (star (((U - 2 * μ : ℝ) : ℂ) * x -
            (t : ℂ) * ((((‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 + 2 * ‖z‖ ^ 2 : ℝ) : ℂ) * x) +
              star z * y ^ 2)) * vx +
          star (((-2 * μ : ℝ) : ℂ) * y -
            (t : ℂ) * ((((2 * ‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * ‖z‖ ^ 2 : ℝ) : ℂ) * y) +
              2 * x * star y * z)) * vy +
          star (((U - 2 * μ : ℝ) : ℂ) * z -
            (t : ℂ) * ((((2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ) * z) +
              star x * y ^ 2)) * vz).re := by
  let p0 : (ℂ × ℂ × ℂ) →L[ℝ] ℂ := ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ)
  let p1 : (ℂ × ℂ × ℂ) →L[ℝ] ℂ :=
    (ContinuousLinearMap.fst ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ))
  let p2 : (ℂ × ℂ × ℂ) →L[ℝ] ℂ :=
    (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ))
  have hp0 : ∀ w : ℂ × ℂ × ℂ, p0 w = w.1 := fun _ ↦ rfl
  have hp1 : ∀ w : ℂ × ℂ × ℂ, p1 w = w.2.1 := fun _ ↦ rfl
  have hp2 : ∀ w : ℂ × ℂ × ℂ, p2 w = w.2.2 := fun _ ↦ rfl
  have h0 := (hasFDerivAt_norm_sq_complex x).comp (x, y, z) p0.hasFDerivAt
  have h1 := (hasFDerivAt_norm_sq_complex y).comp (x, y, z) p1.hasFDerivAt
  have h2 := (hasFDerivAt_norm_sq_complex z).comp (x, y, z) p2.hasFDerivAt
  have htot := (((h0.add h2).const_mul (U / 2 - μ)).sub (h1.const_mul μ)).sub
    ((hasFDerivAt_twoSiteF x y z).const_mul (t / 4))
  have hfn : (fun w : ℂ × ℂ × ℂ ↦ twoSiteHamiltonian U μ t w.1 w.2.1 w.2.2) =
      fun w ↦ (U / 2 - μ) * (‖p0 w‖ ^ 2 + ‖p2 w‖ ^ 2) - μ * ‖p1 w‖ ^ 2 -
        (t / 4) * twoSiteF w.1 w.2.1 w.2.2 := funext fun w ↦ by
    have hph : (star w.1 * w.2.1 ^ 2 * star w.2.2).re = (w.1 * w.2.2 * star (w.2.1 ^ 2)).re := by
      rw [← Complex.conj_re, ← Complex.star_def]
      simp only [star_mul, star_pow, star_star]; congr 1; ring
    rw [twoSiteHamiltonian, twoSiteF_eq_expanded, hph, hp0, hp1, hp2]
    ring
  rw [hfn]
  refine ⟨_, htot, fun vx vy vz ↦ ?_⟩
  simp only [sub_apply, smul_apply, add_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
    twoReInnerCLM_apply, twoSiteFDeriv_apply, RCLike.inner_apply, hp0, hp1, hp2]
  have hconj : ∀ a b : ℂ, (a * starRingEnd ℂ b).re = (star a * b).re := fun a b ↦ by
    rw [← Complex.conj_re, ← Complex.star_def, star_mul, star_star, mul_comm]
  have hre_mul : ∀ (r : ℝ) (w : ℂ), r * w.re = ((r : ℂ) * w).re := fun r w ↦ by
    simp [Complex.mul_re]
  rw [hconj x vx, hconj y vy, hconj z vz]
  have hlin_comb :
      (U / 2 - μ) * (2 * (star x * vx).re + 2 * (star z * vz).re) - μ * (2 * (star y * vy).re) -
        t / 4 * (4 * (star (((‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 + 2 * ‖z‖ ^ 2 : ℝ) : ℂ) * x +
              y ^ 2 * star z) * vx +
            star (((2 * ‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * ‖z‖ ^ 2 : ℝ) : ℂ) * y +
              2 * x * star y * z) * vy +
            star (((2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ) * z +
              y ^ 2 * star x) * vz).re) =
      (U - 2 * μ) * (star x * vx).re + (-2 * μ) * (star y * vy).re +
        (U - 2 * μ) * (star z * vz).re -
        t * (star (((‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 + 2 * ‖z‖ ^ 2 : ℝ) : ℂ) * x +
              y ^ 2 * star z) * vx +
            star (((2 * ‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * ‖z‖ ^ 2 : ℝ) : ℂ) * y +
              2 * x * star y * z) * vy +
            star (((2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ) * z +
              y ^ 2 * star x) * vz).re := by
    ring
  rw [hlin_comb, hre_mul, hre_mul, hre_mul, hre_mul, ← Complex.add_re, ← Complex.add_re,
    ← Complex.sub_re]
  congr 1
  simp only [star_sub, star_add, star_mul, star_pow, star_star]
  simp only [Complex.star_def, Complex.conj_ofReal]
  ring

/-- Conservation of `twoSiteHamiltonian` along any solution of `SatisfiesTwoSiteODE`. -/
theorem twoSiteHamiltonian_conserved (U μ t : ℝ) {x y z : ℝ → ℂ}
    (hODE : SatisfiesTwoSiteODE U μ t x y z) (τ : ℝ) :
    HasDerivAt (fun s ↦ twoSiteHamiltonian U μ t (x s) (y s) (z s)) 0 τ := by
  obtain ⟨dx, dy, dz, hdx, hdy, hdz, heqx, heqy, heqz⟩ := hODE τ
  obtain ⟨L, hL, hLeval⟩ := twoSiteHamiltonian_wirtinger U μ t (x τ) (y τ) (z τ)
  have hcomp := hL.comp_hasDerivAt τ (hdx.prodMk (hdy.prodMk hdz))
  have h0 : L (dx, dy, dz) = 0 := by
    have hI : ∀ u : ℂ, (star (Complex.I * u) * u).re = 0 := fun u ↦ by
      simp only [star_mul, Complex.star_def, Complex.conj_I, Complex.mul_re, Complex.mul_im,
        Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.conj_re,
        Complex.conj_im]
      ring
    rw [hLeval, ← heqx, ← heqy, ← heqz, Complex.add_re, Complex.add_re, hI, hI, hI]
    ring
  rw [h0] at hcomp; exact hcomp

/-- Conservation of total probability $|x(\tau)|^2 + |y(\tau)|^2 + |z(\tau)|^2$ along any
solution of `SatisfiesTwoSiteODE`. -/
theorem twoSiteNorm_conserved (U μ t : ℝ) {x y z : ℝ → ℂ}
    (hODE : SatisfiesTwoSiteODE U μ t x y z) (τ : ℝ) :
    HasDerivAt (fun s ↦ ‖x s‖ ^ 2 + ‖y s‖ ^ 2 + ‖z s‖ ^ 2) 0 τ := by
  obtain ⟨dx, dy, dz, hdx, hdy, hdz, heqx, heqy, heqz⟩ := hODE τ
  have hnx := (hasFDerivAt_norm_sq_complex (x τ)).comp_hasDerivAt τ hdx
  have hny := (hasFDerivAt_norm_sq_complex (y τ)).comp_hasDerivAt τ hdy
  have hnz := (hasFDerivAt_norm_sq_complex (z τ)).comp_hasDerivAt τ hdz
  have hsum := (hnx.add hny).add hnz
  have h0 : twoReInnerCLM (x τ) dx + twoReInnerCLM (y τ) dy + twoReInnerCLM (z τ) dz = 0 := by
    have hre : ∀ u du : ℂ, (⟪du, u⟫_ℂ).re = (star u * (Complex.I * du)).im := fun u du ↦ by
      simp only [RCLike.inner_apply, Complex.star_def, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]; ring
    simp only [twoReInnerCLM_apply, hre, heqx, heqy, heqz]
    have h1 := star_mul_self_ofReal_sq (x τ)
    have h2 := star_mul_self_ofReal_sq (y τ)
    have h3 := star_mul_self_ofReal_sq (z τ)
    have him : (star (x τ) * (star (z τ) * y τ ^ 2) +
        star (y τ) * (2 * x τ * star (y τ) * z τ) +
        star (z τ) * (star (x τ) * y τ ^ 2)).im = 0 := by
      let w : ℂ := star (x τ) * y τ ^ 2 * star (z τ)
      have heq : star (x τ) * (star (z τ) * y τ ^ 2) +
          star (y τ) * (2 * x τ * star (y τ) * z τ) +
          star (z τ) * (star (x τ) * y τ ^ 2) = 2 * (w + star w) := by
        dsimp only [w]; simp only [star_mul, star_pow, star_star]; ring
      rw [heq]
      simp [Complex.mul_im, Complex.add_im]
    have hcomb :
        star (x τ) * (((U - 2 * μ : ℝ) : ℂ) * x τ -
          (t : ℂ) * ((((‖x τ‖ ^ 2 + 2 * ‖y τ‖ ^ 2 + 2 * ‖z τ‖ ^ 2 : ℝ) : ℂ) * x τ) +
            star (z τ) * y τ ^ 2)) +
        star (y τ) * (((-2 * μ : ℝ) : ℂ) * y τ -
          (t : ℂ) * ((((2 * ‖x τ‖ ^ 2 + ‖y τ‖ ^ 2 + 2 * ‖z τ‖ ^ 2 : ℝ) : ℂ) * y τ) +
            2 * x τ * star (y τ) * z τ)) +
        star (z τ) * (((U - 2 * μ : ℝ) : ℂ) * z τ -
          (t : ℂ) * ((((2 * ‖x τ‖ ^ 2 + 2 * ‖y τ‖ ^ 2 + ‖z τ‖ ^ 2 : ℝ) : ℂ) * z τ) +
            star (x τ) * y τ ^ 2)) =
        (((U - 2 * μ) * (‖x τ‖ ^ 2 + ‖z τ‖ ^ 2) - 2 * μ * ‖y τ‖ ^ 2 -
          t * (‖x τ‖ ^ 4 + ‖y τ‖ ^ 4 + ‖z τ‖ ^ 4 +
            4 * (‖x τ‖ ^ 2 * ‖y τ‖ ^ 2 + ‖y τ‖ ^ 2 * ‖z τ‖ ^ 2 +
              ‖z τ‖ ^ 2 * ‖x τ‖ ^ 2)) : ℝ) : ℂ) -
        (t : ℂ) * (star (x τ) * (star (z τ) * y τ ^ 2) +
          star (y τ) * (2 * x τ * star (y τ) * z τ) +
          star (z τ) * (star (x τ) * y τ ^ 2)) := by
      push_cast at h1 h2 h3 ⊢
      linear_combination
        ((U - 2 * μ : ℂ) - (t : ℂ) * (‖x τ‖ ^ 2 + 2 * ‖y τ‖ ^ 2 + 2 * ‖z τ‖ ^ 2)) * h1 +
        ((-2 * μ : ℂ) - (t : ℂ) * (2 * ‖x τ‖ ^ 2 + ‖y τ‖ ^ 2 + 2 * ‖z τ‖ ^ 2)) * h2 +
        ((U - 2 * μ : ℂ) - (t : ℂ) * (2 * ‖x τ‖ ^ 2 + 2 * ‖y τ‖ ^ 2 + ‖z τ‖ ^ 2)) * h3
    have him0 := congrArg Complex.im hcomb
    rw [Complex.add_im, Complex.add_im] at him0
    conv_rhs at him0 =>
      rw [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_im, him]
    linarith
  rw [h0] at hsum; exact hsum

/-- **Erratum 4a (`\label{Energy}`, line 918, non-conservation)**: for any distinct primes
$p \ne q$ and the normalized two-site state $\psi_0 = \frac{1}{\sqrt{3}}(|p^2\rangle +
|pq\rangle + i|q^2\rangle)$ with parameters $U = 1, \mu = 0, t = 1, \hbar = 1$, the directional
derivative of `energyFunctional` along the SDE vector field is $\frac{2}{9} \ne 0$ (so
`energyFunctional` is not conserved along any SDE trajectory through $\psi_0$), whereas
`sdeEnergyFunctional` has derivative $0$. -/
theorem erratum_energy_not_conserved_twoSite {p q : Nat.Primes} (hpq : p ≠ q) :
    let s : ℂ := (((Real.sqrt 3 : ℝ)⁻¹ : ℝ) : ℂ)
    let ψ₀ : particleSubspace 2 :=
      ⟨twoSiteState p q s s (s * Complex.I),
        twoSiteState_mem_particleSubspace p q s s (s * Complex.I)⟩
    let d₀ : particleSubspace 2 :=
      (-Complex.I) • (boseHubbardOnParticle 1 0 2 ψ₀ - (1 : ℂ) • cubicNonlinParticle ψ₀)
    ‖ψ₀.1‖ = 1 ∧
    fderiv ℝ (sdeEnergyFunctional 1 0 1 2) ψ₀ d₀ = 0 ∧
    fderiv ℝ (energyFunctional 1 0 1 2) ψ₀ d₀ = 2 / 9 ∧
    ∀ ψ : ℝ → particleSubspace 2, SatisfiesOperatorSDE 1 1 0 1 2 ψ → ψ 0 = ψ₀ →
      HasDerivAt (fun τ ↦ energyFunctional 1 0 1 2 (ψ τ)) (2 / 9) 0 ∧
      HasDerivAt (fun τ ↦ sdeEnergyFunctional 1 0 1 2 (ψ τ)) 0 0 := by
  intro s ψ₀ d₀
  have hs_norm : ‖s‖ ^ 2 = 1 / 3 := by
    simp only [s, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 3)),
      inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have hsi_norm : ‖s * Complex.I‖ ^ 2 = 1 / 3 := by
    rw [norm_mul, Complex.norm_I, mul_one]; exact hs_norm
  have hs_sq : s * s = 1 / 3 := by
    simp only [s, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have hnorm : ‖ψ₀.1‖ = 1 := by
    have hsq : ‖ψ₀.1‖ ^ 2 = 1 := by
      change ‖twoSiteState p q s s (s * Complex.I)‖ ^ 2 = 1
      rw [norm_sq_twoSiteState hpq, hs_norm, hsi_norm]; norm_num
    nlinarith [norm_nonneg ψ₀.1]
  have hd0_eq : (Complex.I * (1 : ℂ)) • d₀.1 =
      (boseHubbardOnParticle 1 0 2 ψ₀).1 - (1 : ℂ) • cubicNonlinFock ψ₀ := by
    change (Complex.I * 1) • ((-Complex.I) • _) = _
    rw [mul_one, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    rfl
  have hder_sde : fderiv ℝ (sdeEnergyFunctional 1 0 1 2) ψ₀ d₀ = 0 := by
    rw [(hasFDerivAt_sdeEnergyFunctional 1 0 1 2 ψ₀).fderiv, twoReInnerCLM_apply]
    change 2 * (⟪d₀.1, (boseHubbardOnParticle 1 0 2 ψ₀).1 -
      (1 : ℂ) • cubicNonlinFock ψ₀⟫_ℂ).re = 0
    rw [← hd0_eq, mul_one, inner_smul_right, inner_self_eq_norm_sq_to_K]
    have hreal : (RCLike.ofReal ‖d₀.1‖ ^ 2 : ℂ) = ((‖d₀.1‖ ^ 2 : ℝ) : ℂ) := by
      change ((‖d₀.1‖ : ℂ) ^ 2) = _; rw [Complex.ofReal_pow]
    rw [hreal, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have him_inner : (⟪(boseHubbardOnParticle 1 0 2 ψ₀).1, cubicNonlinFock ψ₀⟫_ℂ).im = -2 / 9 := by
    obtain ⟨h12, h13, h23⟩ := twoSite_distinct hpq
    obtain ⟨hx, hy, hz⟩ := twoSiteState_coords hpq s s (s * Complex.I)
    obtain ⟨hbh1, hbh2, hbh3⟩ := boseHubbardDiagCoeff_twoSite hpq 1 0
    have hbh1' : boseHubbardDiagCoeff 1 0 ((p : ℕ+) ^ 2) = 1 := by linarith
    have hbh2' : boseHubbardDiagCoeff 1 0 ((p : ℕ+) * (q : ℕ+)) = 0 := by linarith
    have hbh3' : boseHubbardDiagCoeff 1 0 ((q : ℕ+) ^ 2) = 1 := by linarith
    obtain ⟨c1, c2, c3, coff⟩ := cubicNonlinSeq_twoSiteState hpq s s (s * Complex.I)
    rw [lp.inner_eq_tsum,
      tsum_eq_sum (s := ({(p : ℕ+) ^ 2, (p : ℕ+) * (q : ℕ+), (q : ℕ+) ^ 2} : Finset ℕ+))]
    · rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
        Finset.sum_singleton]
      simp only [RCLike.inner_apply, boseHubbardOnParticle_apply, cubicNonlinFock_apply,
        hbh1', hbh2', hbh3', ψ₀]
      rw [hx, hy, hz, c1, c2, c3, hs_norm, hsi_norm]
      have hsc : star s = s := by simp [s]
      have hsc' : (starRingEnd ℂ) s = s := by rw [← Complex.star_def]; exact hsc
      have hcalc :
          ((((1 / 3 + 2 * (1 / 3) + 2 * (1 / 3) : ℝ) : ℂ) * s + star (s * Complex.I) * s ^ 2) *
              (starRingEnd ℂ) (((1 : ℝ) : ℂ) * s) +
            (((((2 * (1 / 3) + 1 / 3 + 2 * (1 / 3) : ℝ) : ℂ) * s +
                2 * s * star s * (s * Complex.I)) * (starRingEnd ℂ) (((0 : ℝ) : ℂ) * s)) +
            ((((2 * (1 / 3) + 2 * (1 / 3) + 1 / 3 : ℝ) : ℂ) * (s * Complex.I) + star s * s ^ 2) *
              (starRingEnd ℂ) (((1 : ℝ) : ℂ) * (s * Complex.I))))) =
          ((10 / 9 : ℝ) : ℂ) - ((2 / 9 : ℝ) : ℂ) * Complex.I := by
        simp only [Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, map_zero, mul_zero,
          zero_add, map_mul, hsc', Complex.conj_I, star_mul, hsc, Complex.star_def]
        have hs4 : s * s * (s * s) = 1 / 9 := by rw [hs_sq]; norm_num
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        push_cast
        linear_combination (10 / 3) * hs_sq - (2 * Complex.I) * hs4 - (5 / 3 * s * s) * hI2
      rw [hcalc]
      simp [Complex.sub_im]; ring
    · intro m hm
      rw [RCLike.inner_apply, cubicNonlinFock_apply]; simp [ψ₀, coff m hm]
  have hder_eng : fderiv ℝ (energyFunctional 1 0 1 2) ψ₀ d₀ = 2 / 9 := by
    rw [(hasFDerivAt_energyFunctional 1 0 1 2 ψ₀).fderiv, twoReInnerCLM_apply]
    change 2 * (⟪d₀.1, (boseHubbardOnParticle 1 0 2 ψ₀).1 -
      ((1 / 2 : ℝ) : ℂ) • cubicNonlinFock ψ₀⟫_ℂ).re = 2 / 9
    have hsplit : (boseHubbardOnParticle 1 0 2 ψ₀).1 - ((1 / 2 : ℝ) : ℂ) • cubicNonlinFock ψ₀ =
        Complex.I • d₀.1 + ((1 / 2 : ℝ) : ℂ) • cubicNonlinFock ψ₀ := by
      have := hd0_eq; rw [mul_one] at this; rw [this]
      ext m; simp only [lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]; push_cast; ring
    have hre1 : (⟪d₀.1, Complex.I • d₀.1⟫_ℂ).re = 0 := by
      rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
      have hreal : (RCLike.ofReal ‖d₀.1‖ ^ 2 : ℂ) = ((‖d₀.1‖ ^ 2 : ℝ) : ℂ) := by
        change ((‖d₀.1‖ : ℂ) ^ 2) = _; rw [Complex.ofReal_pow]
      rw [hreal, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hre2 : (⟪d₀.1, cubicNonlinFock ψ₀⟫_ℂ).re =
        -(⟪(boseHubbardOnParticle 1 0 2 ψ₀).1, cubicNonlinFock ψ₀⟫_ℂ).im := by
      change (⟪(-Complex.I) • ((boseHubbardOnParticle 1 0 2 ψ₀).1 -
        (1 : ℂ) • cubicNonlinFock ψ₀), cubicNonlinFock ψ₀⟫_ℂ).re = _
      rw [inner_smul_left, inner_sub_left, one_smul, inner_self_eq_norm_sq_to_K]
      have hreal : (RCLike.ofReal ‖cubicNonlinFock ψ₀‖ ^ 2 : ℂ) =
          ((‖cubicNonlinFock ψ₀‖ ^ 2 : ℝ) : ℂ) := by
        change ((‖cubicNonlinFock ψ₀‖ : ℂ) ^ 2) = _; rw [Complex.ofReal_pow]
      rw [hreal, map_neg, Complex.conj_I, neg_neg, Complex.mul_re, Complex.sub_re,
        Complex.sub_im, Complex.I_re, Complex.I_im, Complex.ofReal_im]; ring
    rw [hsplit, inner_add_right, Complex.add_re, hre1, zero_add, inner_smul_right, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hre2, him_inner]
    norm_num
  refine ⟨hnorm, hder_sde, hder_eng, fun ψ hSDE h0 ↦ ?_⟩
  obtain ⟨d, hd, heq⟩ := hSDE 0
  rw [h0] at heq
  have hd_eq : d = d₀ := Subtype.ext <| by
    have hmul := congrArg (fun v : FockSpace ↦ (-Complex.I) • v) heq
    rw [Complex.ofReal_one, mul_one, smul_smul, neg_mul, Complex.I_mul_I, neg_neg,
      one_smul] at hmul
    exact hmul
  have h1 := (hasFDerivAt_energyFunctional 1 0 1 2 (ψ 0)).comp_hasDerivAt (0 : ℝ) hd
  rw [h0, hd_eq, ← (hasFDerivAt_energyFunctional 1 0 1 2 ψ₀).fderiv, hder_eng] at h1
  exact ⟨h1, operatorSDE_sdeEnergy_conserved 1 1 0 1 2 hSDE 0⟩

/-! ### Section 3: Pairwise-Coprime Stationary Solutions, Remark 1, and Remark 2 (Section 4.4) -/

/-- **Pairwise-coprime cubic evaluation** (`\label{XdXx}`, general set form): if $\psi \in
\mathbb{H}^\odot$ is supported on a pairwise coprime set $S \subseteq \mathbb{N}^+$ satisfying
$1 \in S \Rightarrow S \subseteq \{1\}$ (automatic for fixed $\Omega = N$ or $\omega = N$), then
$(\mathcal{B}_\psi \mathcal{B}_\psi^\dagger \psi)_k = (2 \|\psi\|^2 - |\psi_k|^2) \psi_k$ for
$k \in S$ and $0$ for $k \notin S$. -/
theorem cubicNonlinSeq_coprime_set {S : Set ℕ+} (hS : IsPairwiseCoprime S)
    (h1 : (1 : ℕ+) ∈ S → ∀ n ∈ S, n = 1) {ψ : FockSpace} (hsupp : ∀ k, k ∉ S → ψ k = 0)
    (k : ℕ+) [Decidable (k ∈ S)] :
    cubicNonlinSeq ψ k =
      if k ∈ S then ((2 * ‖ψ‖ ^ 2 - ‖ψ k‖ ^ 2 : ℝ) : ℂ) * ψ k else 0 := by
  classical
  rw [cubicNonlinSeq_def, dirichletAdjMul_def]
  by_cases hk : k ∈ S
  · simp only [hk, ↓reduceIte]
    have hterm : ∀ r : ℕ+, star (ψ r) * dirichletProd ψ ψ (r * k) =
        ((2 * ‖ψ r‖ ^ 2 : ℝ) : ℂ) * ψ k -
          (if r = k then ((‖ψ k‖ ^ 2 : ℝ) : ℂ) * ψ k else 0) := fun r ↦ by
      by_cases hr : r ∈ S
      · by_cases hrk : r = k
        · subst hrk
          simp only [↓reduceIte]
          rw [dirichletProd_coprime_sq hS hsupp hr, sq, ← mul_assoc, star_mul_self_ofReal_sq]
          push_cast; ring
        · simp only [hrk, ↓reduceIte, sub_zero]
          rw [dirichletProd_coprime_mul hS hsupp hr hk hrk,
            show star (ψ r) * (2 * ψ r * ψ k) = 2 * (star (ψ r) * ψ r) * ψ k by ring,
            star_mul_self_ofReal_sq]
          push_cast; ring
      · have hrk : r ≠ k := fun h ↦ hr (h ▸ hk)
        simp only [hrk, ↓reduceIte, sub_zero]
        rw [hsupp r hr, star_zero, zero_mul, norm_zero]; simp
    have hsum1 : Summable fun r : ℕ+ ↦ ((2 * ‖ψ r‖ ^ 2 : ℝ) : ℂ) * ψ k := by
      have hreal : Summable fun r : ℕ+ ↦ 2 * ‖ψ r‖ ^ 2 := (fock_summable_norm_sq ψ).mul_left 2
      exact (Complex.ofRealCLM.summable hreal).mul_right (ψ k)
    have hsum2 : Summable fun r : ℕ+ ↦ if r = k then ((‖ψ k‖ ^ 2 : ℝ) : ℂ) * ψ k else 0 :=
      summable_of_ne_finset_zero (s := {k}) fun r hr ↦ by simp [Finset.mem_singleton.not.mp hr]
    rw [tsum_congr hterm, hsum1.tsum_sub hsum2, tsum_ite_eq, tsum_mul_right]
    have hts : ∑' r : ℕ+, ((2 * ‖ψ r‖ ^ 2 : ℝ) : ℂ) = ((2 * ‖ψ‖ ^ 2 : ℝ) : ℂ) := by
      have hmap := Complex.ofRealCLM.map_tsum ((fock_summable_norm_sq ψ).mul_left 2)
      rw [tsum_mul_left, ← fock_norm_sq_eq_tsum ψ] at hmap
      exact hmap.symm
    rw [hts]; push_cast; ring
  · simp only [hk, ↓reduceIte]
    have hSp := (isPairwiseCoprime_iff S).mp hS
    refine (tsum_congr fun r ↦ ?_).trans tsum_zero
    by_cases hr : r ∈ S
    · rw [dirichletProd_coprime_eq_zero hsupp, mul_zero]
      intro a ha b hb hab
      by_cases hra : r = a
      · exact hk (mul_left_cancel (hra ▸ hab.symm) ▸ hb)
      · by_cases hrb : r = b
        · subst hrb
          have hka : a = k := mul_left_cancel (by rw [mul_comm r a]; exact hab)
          exact hk (hka ▸ ha)
        · have hcop : Nat.Coprime (r : ℕ) ((a : ℕ) * (b : ℕ)) :=
            (hSp hr ha hra).mul_right (hSp hr hb hrb)
          have hdvd : (r : ℕ) ∣ (a : ℕ) * (b : ℕ) :=
            ⟨(k : ℕ), by simpa [PNat.mul_coe] using congrArg PNat.val hab⟩
          have hr1 : r = 1 :=
            PNat.eq (Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using hdvd)))
          exact hra (hr1.trans (h1 (hr1 ▸ hr) a ha).symm)
    · rw [hsupp r hr, star_zero, zero_mul]

/-- **Pairwise-coprime fixed-particle cubic evaluation**: for a finite pairwise
coprime set $S$ with $\Omega(n) = N$ for all $n \in S$ and $\psi$ supported on $S$,
$(\mathcal{B}_\psi \mathcal{B}_\psi^\dagger \psi)_k = (2 \|\psi\|^2 - |\psi_k|^2) \psi_k$ on $S$
and $0$ outside $S$. -/
theorem cubicNonlinSeq_coprime_particle {S : Finset ℕ+} (hS : IsPairwiseCoprime (S : Set ℕ+))
    {N : ℕ} (hN : ∀ n ∈ S, omegaTotal n = N) {ψ : FockSpace} (hsupp : ∀ k, k ∉ S → ψ k = 0)
    (k : ℕ+) :
    cubicNonlinSeq ψ k =
      if k ∈ S then ((2 * ‖ψ‖ ^ 2 - ‖ψ k‖ ^ 2 : ℝ) : ℂ) * ψ k else 0 := by
  classical
  have h1 : (1 : ℕ+) ∈ (S : Set ℕ+) → ∀ n ∈ (S : Set ℕ+), n = 1 := fun h1S n hn ↦ by
    have h0 : N = 0 := by rw [← hN 1 h1S, omegaTotal_one]
    exact (omegaTotal_eq_zero_iff n).mp (h0 ▸ hN n hn)
  have h := cubicNonlinSeq_coprime_set hS h1 hsupp k
  by_cases hk : k ∈ S <;> simp only [hk, Finset.mem_coe, ↓reduceIte] at h ⊢ <;> exact h

/-- Stationary eigenvalue equation for the pure-state SDE:
$(\mathcal{H}_o \psi)_n - t (\mathcal{B}_\psi \mathcal{B}_\psi^\dagger \psi)_n = E \psi_n$ for
all $n \in \mathbb{N}^+$. -/
def IsStationarySDE (U μ t E : ℝ) (ψ : FockSpace) : Prop :=
  ∀ n : ℕ+, (boseHubbardDiagCoeff U μ n : ℂ) * ψ n - (t : ℂ) * cubicNonlinSeq ψ n = (E : ℂ) * ψ n

private lemma cubicNonlinSeq_phase_smul (θ : ℝ) (ψ : FockSpace) (n : ℕ+) :
    cubicNonlinSeq (Complex.exp (Complex.I * (θ : ℂ)) • ψ) n =
      Complex.exp (Complex.I * (θ : ℂ)) * cubicNonlinSeq ψ n := by
  let c : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hnorm : star c * c = 1 := by
    rw [star_mul_self_ofReal_sq]; simp [c]
  have hprod : ∀ m : ℕ+, dirichletProd (c • ψ) (c • ψ) m = c * c * dirichletProd ψ ψ m :=
    fun m ↦ by
      rw [dirichletProd_def, dirichletProd_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      split_ifs
      · change (c * ψ _) * (c * ψ _) = c * c * (ψ _ * ψ _); ring
      · rw [mul_zero]
  rw [cubicNonlinSeq_def, cubicNonlinSeq_def, dirichletAdjMul_def, dirichletAdjMul_def,
    ← tsum_mul_left]
  refine tsum_congr fun r ↦ ?_
  change star (c * ψ r) * dirichletProd (c • ψ) (c • ψ) (r * n) = _
  rw [hprod, star_mul]
  linear_combination (c * star (ψ r) * dirichletProd ψ ψ (r * n)) * hnorm

/-- A state $\psi$ solves `IsStationarySDE U μ t E` if and only if the harmonic phase evolution
$\tau \mapsto e^{-i (E / \hbar) \tau} \psi$ solves `SatisfiesPureSDE hbar U μ t`. -/
theorem stationarySDE_iff_phase_evolution {hbar : ℝ} (hh : hbar ≠ 0) (U μ t E : ℝ)
    (ψ : FockSpace) :
    IsStationarySDE U μ t E ψ ↔
      SatisfiesPureSDE hbar U μ t
        (fun τ ↦ Complex.exp (Complex.I * ((-(E / hbar) * τ : ℝ) : ℂ)) • ψ) := by
  let c : ℝ → ℂ := fun τ ↦ Complex.exp (Complex.I * ((-(E / hbar) * τ : ℝ) : ℂ))
  have hc_deriv : ∀ τ : ℝ, HasDerivAt c (Complex.I * ((-(E / hbar) : ℝ) : ℂ) * c τ) τ :=
    fun τ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * ((-(E / hbar) * s : ℝ) : ℂ))
          (Complex.I * ((-(E / hbar) : ℝ) : ℂ)) τ := by
        have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 τ := Complex.ofRealCLM.hasFDerivAt.hasDerivAt
        simpa [Complex.ofReal_mul, mul_assoc] using
          h1.const_mul (Complex.I * ((-(E / hbar) : ℝ) : ℂ))
      simpa [c, mul_comm] using hlin.cexp
  have hih : Complex.I * (hbar : ℂ) * (Complex.I * ((-(E / hbar) : ℝ) : ℂ)) = (E : ℂ) := by
    have hhc : (hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
    push_cast
    calc Complex.I * (hbar : ℂ) * (Complex.I * -((E : ℂ) / (hbar : ℂ)))
        = -(Complex.I * Complex.I) * ((hbar : ℂ) * ((E : ℂ) / (hbar : ℂ))) := by ring
      _ = (E : ℂ) := by rw [Complex.I_mul_I, neg_neg, one_mul, mul_div_cancel₀ _ hhc]
  constructor
  · intro hStat τ n
    have hdn : HasDerivAt (fun s ↦ (c s • ψ) n)
        (Complex.I * ((-(E / hbar) : ℝ) : ℂ) * c τ * ψ n) τ :=
      (hc_deriv τ).mul_const (ψ n)
    refine ⟨_, hdn, ?_⟩
    change Complex.I * (hbar : ℂ) * (Complex.I * ((-(E / hbar) : ℝ) : ℂ) * c τ * ψ n) =
      (boseHubbardDiagCoeff U μ n : ℂ) * (c τ * ψ n) - (t : ℂ) * cubicNonlinSeq (c τ • ψ) n
    rw [cubicNonlinSeq_phase_smul, ← mul_assoc, ← mul_assoc, hih]
    have hst := hStat n
    linear_combination -c τ * hst
  · intro hSDE n
    obtain ⟨d, hd, heq⟩ := hSDE 0 n
    have hd0 : HasDerivAt (fun s ↦ (c s • ψ) n)
        (Complex.I * ((-(E / hbar) : ℝ) : ℂ) * c 0 * ψ n) 0 :=
      (hc_deriv 0).mul_const (ψ n)
    have hdeq : d = Complex.I * ((-(E / hbar) : ℝ) : ℂ) * c 0 * ψ n := hd.unique hd0
    have hc0 : c 0 = 1 := by simp [c]
    dsimp only at heq
    rw [hdeq, hc0, mul_one,
      show Complex.exp (Complex.I * ((-(E / hbar) * (0 : ℝ) : ℝ) : ℂ)) = 1 by simp,
      one_smul, ← mul_assoc, hih] at heq
    exact heq.symm

/-- **Pairwise-coprime stationary eigenvalue and probability distribution**: for a normalized
stationary solution $\psi$ supported on a nonempty finite
pairwise coprime set $S$ with $\Omega(n) = N$ and $\psi_n \ne 0$ for all $n \in S$, the eigenvalue
$E$ and probabilities $|\psi_n|^2$ (for $t \ne 0$) are given explicitly by and. -/
theorem stationarySDE_coprime_eigenvalue_and_amplitudes {S : Finset ℕ+} (hne : S.Nonempty)
    (hS : IsPairwiseCoprime (S : Set ℕ+)) {N : ℕ} (hN : ∀ n ∈ S, omegaTotal n = N)
    {U μ t E : ℝ} {ψ : FockSpace} (hsupp : ∀ k, k ∉ S → ψ k = 0)
    (hnz : ∀ n ∈ S, ψ n ≠ 0) (hnorm : ‖ψ‖ = 1) (hStat : IsStationarySDE U μ t E ψ) :
    E = (U / 2) * ((∑ n ∈ S, (factorSqSum n : ℝ)) / (S.card : ℝ)) -
        (U / 2 + μ) * (N : ℝ) - t * (2 - 1 / (S.card : ℝ)) ∧
    (t ≠ 0 → ∀ n ∈ S, ‖ψ n‖ ^ 2 =
      1 / (S.card : ℝ) +
        (U / (2 * t)) *
          ((∑ k ∈ S, (factorSqSum k : ℝ)) / (S.card : ℝ) - (factorSqSum n : ℝ))) := by
  have hm_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have hm_ne : (S.card : ℝ) ≠ 0 := hm_pos.ne'
  have hsum_norm : ∑ n ∈ S, ‖ψ n‖ ^ 2 = 1 := by
    have hts : ∑' n : ℕ+, ‖ψ n‖ ^ 2 = 1 := by rw [← fock_norm_sq_eq_tsum ψ, hnorm]; norm_num
    rw [← hts, tsum_eq_sum (s := S) fun k hk ↦ by
      rw [hsupp k hk, norm_zero, zero_pow two_ne_zero]]
  have heq_n : ∀ n ∈ S,
      (U / 2) * (factorSqSum n : ℝ) - (U / 2 + μ) * (N : ℝ) - t * (2 - ‖ψ n‖ ^ 2) = E := by
    intro n hn
    have h := hStat n
    rw [cubicNonlinSeq_coprime_particle hS hN hsupp n] at h
    simp only [hn, ↓reduceIte] at h
    rw [hnorm, one_pow, mul_one, boseHubbardDiagCoeff_def, hN n hn] at h
    have hfac : ((((U / 2) * (factorSqSum n : ℝ) - (U / 2 + μ) * (N : ℝ) -
        t * (2 - ‖ψ n‖ ^ 2) : ℝ) : ℂ)) * ψ n = (E : ℂ) * ψ n := by
      push_cast at h ⊢; linear_combination h
    exact Complex.ofReal_injective (mul_right_cancel₀ (hnz n hn) hfac)
  have hE : E = (U / 2) * ((∑ n ∈ S, (factorSqSum n : ℝ)) / (S.card : ℝ)) -
      (U / 2 + μ) * (N : ℝ) - t * (2 - 1 / (S.card : ℝ)) := by
    have hsum := Finset.sum_congr rfl fun n hn ↦ heq_n n hn
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
      hsum_norm] at hsum
    field_simp [hm_ne] at hsum ⊢; linarith
  refine ⟨hE, fun ht n hn ↦ ?_⟩
  have h1 := heq_n n hn
  rw [hE] at h1
  field_simp [hm_ne, ht] at h1 ⊢; linarith

/-- Converse to `stationarySDE_coprime_eigenvalue_and_amplitudes`: any normalized state supported
on $S$ whose squared amplitudes satisfy solves `IsStationarySDE` with
eigenvalue. -/
theorem stationarySDE_coprime_of_amplitudes {S : Finset ℕ+} (hne : S.Nonempty)
    (hS : IsPairwiseCoprime (S : Set ℕ+)) {N : ℕ} (hN : ∀ n ∈ S, omegaTotal n = N)
    {U μ t : ℝ} (ht : t ≠ 0) {ψ : FockSpace} (hsupp : ∀ k, k ∉ S → ψ k = 0) (hnorm : ‖ψ‖ = 1)
    (hamp : ∀ n ∈ S, ‖ψ n‖ ^ 2 =
      1 / (S.card : ℝ) +
        (U / (2 * t)) *
          ((∑ k ∈ S, (factorSqSum k : ℝ)) / (S.card : ℝ) - (factorSqSum n : ℝ))) :
    IsStationarySDE U μ t
      ((U / 2) * ((∑ n ∈ S, (factorSqSum n : ℝ)) / (S.card : ℝ)) -
        (U / 2 + μ) * (N : ℝ) - t * (2 - 1 / (S.card : ℝ))) ψ := by
  have hm_ne : (S.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hne.card_pos).ne'
  intro n
  rw [cubicNonlinSeq_coprime_particle hS hN hsupp n]
  by_cases hn : n ∈ S
  · simp only [hn, ↓reduceIte]
    rw [hnorm, one_pow, mul_one, boseHubbardDiagCoeff_def, hN n hn]
    have hcoeff : (U / 2) * (factorSqSum n : ℝ) - (U / 2 + μ) * (N : ℝ) - t * (2 - ‖ψ n‖ ^ 2) =
        (U / 2) * ((∑ k ∈ S, (factorSqSum k : ℝ)) / (S.card : ℝ)) -
          (U / 2 + μ) * (N : ℝ) - t * (2 - 1 / (S.card : ℝ)) := by
      rw [hamp n hn]; field_simp [hm_ne, ht]; ring
    have hc := congrArg (fun r : ℝ ↦ (r : ℂ) * ψ n) hcoeff
    push_cast at hc ⊢; linear_combination hc
  · simp [hn, hsupp n hn]

/-- **Remark 1 (complete single-particle classification, lines 976--981)**:
every normalized single-particle stationary solution $\psi \in \mathbb{H}_{\mathrm{SP}}$ with
$t \ne 0$ has finite prime support $P$ ($m = |P| \ge 1$), eigenvalue
$E = -\mu - t(2 - 1/m)$, and uniform amplitudes $|\psi_p|^2 = 1/m$ on $P$. -/
theorem stationarySDE_singleParticle_classification {U μ t E : ℝ} (ht : t ≠ 0) {ψ : FockSpace}
    (hsp : ψ ∈ singleParticleSubspace) (hnorm : ‖ψ‖ = 1) (hStat : IsStationarySDE U μ t E ψ) :
    ∃ P : Finset ℕ+, P.Nonempty ∧ (∀ n : ℕ+, n ∈ P ↔ ψ n ≠ 0) ∧
      (∀ n ∈ P, Nat.Prime (n : ℕ)) ∧
      E = -μ - t * (2 - 1 / (P.card : ℝ)) ∧
      ∀ n ∈ P, ‖ψ n‖ ^ 2 = 1 / (P.card : ℝ) := by
  classical
  let Pr : Set ℕ+ := {n : ℕ+ | omegaTotal n = 1}
  have hPr_prime : ∀ n ∈ Pr, Nat.Prime (n : ℕ) := fun n hn ↦ (omegaTotal_eq_one_iff n).mp hn
  have hPr_cop : IsPairwiseCoprime Pr := (isPairwiseCoprime_iff Pr).mpr fun a ha b hb hab ↦
    (Nat.coprime_primes (hPr_prime a ha) (hPr_prime b hb)).mpr (fun h ↦ hab (PNat.eq h))
  have hPr_1 : (1 : ℕ+) ∈ Pr → ∀ n ∈ Pr, n = 1 := fun h1 ↦ by
    simp [Pr, omegaTotal_one] at h1
  have hsupp : ∀ k, k ∉ Pr → ψ k = 0 := fun k hk ↦ (mem_particleSubspace_iff 1 ψ).mp hsp k hk
  have hconst : ∀ n : ℕ+, ψ n ≠ 0 → ‖ψ n‖ ^ 2 = (E + μ + 2 * t) / t := fun n hn ↦ by
    have hnP : n ∈ Pr := by by_contra hnot; exact hn (hsupp n hnot)
    have hst := hStat n
    rw [cubicNonlinSeq_coprime_set hPr_cop hPr_1 hsupp n] at hst
    simp only [hnP, ↓reduceIte] at hst
    have hq : factorSqSum n = 1 := factorSqSum_prime ⟨(n : ℕ), hPr_prime n hnP⟩
    rw [hnorm, one_pow, mul_one, boseHubbardDiagCoeff_def, hnP, hq] at hst
    have hfac : (((-μ - t * (2 - ‖ψ n‖ ^ 2) : ℝ) : ℂ)) * ψ n = (E : ℂ) * ψ n := by
      push_cast at hst ⊢; linear_combination hst
    have hreal := Complex.ofReal_injective (mul_right_cancel₀ hn hfac)
    field_simp [ht]; linarith
  have hex : ∃ n₀ : ℕ+, ψ n₀ ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : ‖ψ‖ ^ 2 = 0 := by
      rw [fock_norm_sq_eq_tsum ψ]
      exact (tsum_congr fun n ↦ by rw [h n, norm_zero, zero_pow two_ne_zero]).trans tsum_zero
    rw [hnorm] at h0; norm_num at h0
  obtain ⟨n₀, hn₀⟩ := hex
  set c : ℝ := (E + μ + 2 * t) / t
  have hc_pos : 0 < c := by rw [← hconst n₀ hn₀]; positivity
  have hfin : {n : ℕ+ | ψ n ≠ 0}.Finite := by
    have hev : ∀ᶠ n : ℕ+ in cofinite, ‖ψ n‖ ^ 2 < c :=
      (fock_summable_norm_sq ψ).tendsto_cofinite_zero (Iio_mem_nhds hc_pos)
    refine (Filter.mem_cofinite.mp hev).subset fun n hn ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
    rw [hconst n hn]
  refine ⟨hfin.toFinset, ⟨n₀, hfin.mem_toFinset.mpr hn₀⟩, fun n ↦ hfin.mem_toFinset,
    fun n hn ↦ hPr_prime n (by
      by_contra hnot; exact (hfin.mem_toFinset.mp hn) (hsupp n hnot)), ?_⟩
  have hsum : ∑ n ∈ hfin.toFinset, ‖ψ n‖ ^ 2 = 1 := by
    have hts : ∑' n : ℕ+, ‖ψ n‖ ^ 2 = 1 := by rw [← fock_norm_sq_eq_tsum ψ, hnorm]; norm_num
    rw [← hts, tsum_eq_sum (s := hfin.toFinset) fun k hk ↦ by
      have h0 : ψ k = 0 := by by_contra hnz; exact hk (hfin.mem_toFinset.mpr hnz)
      rw [h0, norm_zero, zero_pow two_ne_zero]]
  have hsum_c : (hfin.toFinset.card : ℝ) * c = 1 := by
    rw [← hsum]
    calc (hfin.toFinset.card : ℝ) * c = ∑ _n ∈ hfin.toFinset, c := by simp
      _ = ∑ n ∈ hfin.toFinset, ‖ψ n‖ ^ 2 :=
          Finset.sum_congr rfl fun n hn ↦ (hconst n (hfin.mem_toFinset.mp hn)).symm
  have hm_ne : (hfin.toFinset.card : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨n₀, hfin.mem_toFinset.mpr hn₀⟩)).ne'
  have hc_eq : c = 1 / (hfin.toFinset.card : ℝ) := by field_simp [hm_ne]; linarith
  refine ⟨?_, fun n hn ↦ (hconst n (hfin.mem_toFinset.mp hn)).trans hc_eq⟩
  have hE : (E + μ + 2 * t) / t = 1 / (hfin.toFinset.card : ℝ) := hc_eq
  field_simp [ht, hm_ne] at hE ⊢; linarith

/-- **Remark 1 (converse)**: any state supported on a nonempty finite set $P$ of primes with
uniform amplitudes $|\psi_p|^2 = 1/|P|$ belongs to `singleParticleSubspace`, has norm $1$, and
solves `IsStationarySDE` with $E = -\mu - t(2 - 1/|P|)$. -/
theorem stationarySDE_singleParticle_of_uniform {P : Finset ℕ+} (hne : P.Nonempty)
    (hprime : ∀ p ∈ P, Nat.Prime (p : ℕ)) (U μ t : ℝ) {ψ : FockSpace}
    (hsupp : ∀ k, k ∉ P → ψ k = 0) (hamp : ∀ p ∈ P, ‖ψ p‖ ^ 2 = 1 / (P.card : ℝ)) :
    ψ ∈ singleParticleSubspace ∧ ‖ψ‖ = 1 ∧
      IsStationarySDE U μ t (-μ - t * (2 - 1 / (P.card : ℝ))) ψ := by
  have hm_ne : (P.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hne.card_pos).ne'
  have hN : ∀ p ∈ P, omegaTotal p = 1 := fun p hp ↦ omegaTotal_prime ⟨(p : ℕ), hprime p hp⟩
  have hsp : ψ ∈ singleParticleSubspace := (mem_particleSubspace_iff 1 ψ).mpr fun k hk ↦
    hsupp k fun hkP ↦ hk (hN k hkP)
  have hnorm : ‖ψ‖ = 1 := by
    have hsq : ‖ψ‖ ^ 2 = 1 := by
      rw [fock_norm_sq_eq_tsum ψ, tsum_eq_sum (s := P) fun k hk ↦ by
        rw [hsupp k hk, norm_zero, zero_pow two_ne_zero],
        Finset.sum_congr rfl fun p hp ↦ hamp p hp, Finset.sum_const, nsmul_eq_mul]
      field_simp [hm_ne]
    nlinarith [norm_nonneg ψ]
  have hcop : IsPairwiseCoprime (P : Set ℕ+) :=
    (isPairwiseCoprime_iff (P : Set ℕ+)).mpr fun a ha b hb hab ↦
      (Nat.coprime_primes (hprime a ha) (hprime b hb)).mpr (fun h ↦ hab (PNat.eq h))
  refine ⟨hsp, hnorm, fun n ↦ ?_⟩
  rw [cubicNonlinSeq_coprime_particle hcop hN hsupp n]
  by_cases hn : n ∈ P
  · simp only [hn, ↓reduceIte]
    have hq : factorSqSum n = 1 := factorSqSum_prime ⟨(n : ℕ), hprime n hn⟩
    rw [hnorm, one_pow, mul_one, boseHubbardDiagCoeff_def, hN n hn, hq, hamp n hn]
    push_cast; ring
  · simp [hn, hsupp n hn]

/-- Stationary eigenvalue equation for the reduced generalized-boson SDE (Remark 2, line 985) with
$\mathcal{H}_o^b$ (`reducedBoseHubbardCoeff`) in place of $\mathcal{H}_o$. -/
def IsStationaryReducedSDE (μ t E : ℝ) (ψ : FockSpace) : Prop :=
  ∀ n : ℕ+, (reducedBoseHubbardCoeff μ n : ℂ) * ψ n - (t : ℂ) * cubicNonlinSeq ψ n = (E : ℂ) * ψ n

private lemma eq_one_of_omegaDistinct_const {S : Finset ℕ+} {N : ℕ}
    (hN : ∀ n ∈ S, omegaDistinct n = N) :
    (1 : ℕ+) ∈ (S : Set ℕ+) → ∀ n ∈ (S : Set ℕ+), n = 1 := fun h1S n hn ↦ by
  have h0 : omegaDistinct n = 0 := by rw [hN n hn, ← hN 1 h1S, omegaDistinct_one]
  rw [omegaDistinct_eq_card_primeFactors, Finset.card_eq_zero] at h0
  rcases Nat.primeFactors_eq_empty.mp h0 with h | h
  · exact absurd h n.ne_zero
  · exact PNat.eq h

/-- **Remark 2 (line 985)**: for the reduced Hamiltonian $\mathcal{H}_o^b$, any normalized
stationary solution supported on a nonempty finite pairwise coprime set $S$ with $\omega(n) = N$
and $\psi_n \ne 0$ for all $n \in S$ has $E = -\mu N - t(2 - 1/|S|)$ and (for $t \ne 0$) constant
probabilities $|\psi_n|^2 = 1/|S|$. -/
theorem stationaryReducedSDE_coprime {S : Finset ℕ+} (hne : S.Nonempty)
    (hS : IsPairwiseCoprime (S : Set ℕ+)) {N : ℕ} (hN : ∀ n ∈ S, omegaDistinct n = N)
    {μ t E : ℝ} {ψ : FockSpace} (hsupp : ∀ k, k ∉ S → ψ k = 0)
    (hnz : ∀ n ∈ S, ψ n ≠ 0) (hnorm : ‖ψ‖ = 1) (hStat : IsStationaryReducedSDE μ t E ψ) :
    E = -μ * (N : ℝ) - t * (2 - 1 / (S.card : ℝ)) ∧
    (t ≠ 0 → ∀ n ∈ S, ‖ψ n‖ ^ 2 = 1 / (S.card : ℝ)) := by
  classical
  have hm_ne : (S.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hne.card_pos).ne'
  have h1 := eq_one_of_omegaDistinct_const hN
  have hsum_norm : ∑ n ∈ S, ‖ψ n‖ ^ 2 = 1 := by
    have hts : ∑' n : ℕ+, ‖ψ n‖ ^ 2 = 1 := by rw [← fock_norm_sq_eq_tsum ψ, hnorm]; norm_num
    rw [← hts, tsum_eq_sum (s := S) fun k hk ↦ by
      rw [hsupp k hk, norm_zero, zero_pow two_ne_zero]]
  have heq_n : ∀ n ∈ S, -μ * (N : ℝ) - t * (2 - ‖ψ n‖ ^ 2) = E := fun n hn ↦ by
    have h := hStat n
    rw [cubicNonlinSeq_coprime_set hS h1 hsupp n] at h
    simp only [Finset.mem_coe.mpr hn, ↓reduceIte] at h
    rw [hnorm, one_pow, mul_one, reducedBoseHubbardCoeff_def, hN n hn] at h
    have hfac : (((-μ * (N : ℝ) - t * (2 - ‖ψ n‖ ^ 2) : ℝ) : ℂ)) * ψ n = (E : ℂ) * ψ n := by
      push_cast at h ⊢; linear_combination h
    exact Complex.ofReal_injective (mul_right_cancel₀ (hnz n hn) hfac)
  have hE : E = -μ * (N : ℝ) - t * (2 - 1 / (S.card : ℝ)) := by
    have hsum := Finset.sum_congr rfl fun n hn ↦ heq_n n hn
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
      hsum_norm] at hsum
    field_simp [hm_ne] at hsum ⊢; linarith
  refine ⟨hE, fun ht n hn ↦ ?_⟩
  have h1' := heq_n n hn
  rw [hE] at h1'
  have hmul : t * (‖ψ n‖ ^ 2 - 1 / (S.card : ℝ)) = 0 := by linarith
  linarith [(mul_eq_zero.mp hmul).resolve_left ht]

/-- **Remark 2 (converse)**: any state supported on a nonempty finite pairwise coprime set $S$
with $\omega(n) = N$ and uniform probabilities $|\psi_n|^2 = 1/|S|$ has norm $1$ and solves
`IsStationaryReducedSDE` with $E = -\mu N - t(2 - 1/|S|)$. -/
theorem stationaryReducedSDE_coprime_of_uniform {S : Finset ℕ+} (hne : S.Nonempty)
    (hS : IsPairwiseCoprime (S : Set ℕ+)) {N : ℕ} (hN : ∀ n ∈ S, omegaDistinct n = N)
    (μ t : ℝ) {ψ : FockSpace} (hsupp : ∀ k, k ∉ S → ψ k = 0)
    (hamp : ∀ n ∈ S, ‖ψ n‖ ^ 2 = 1 / (S.card : ℝ)) :
    ‖ψ‖ = 1 ∧ IsStationaryReducedSDE μ t (-μ * (N : ℝ) - t * (2 - 1 / (S.card : ℝ))) ψ := by
  classical
  have hm_ne : (S.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hne.card_pos).ne'
  have h1 := eq_one_of_omegaDistinct_const hN
  have hnorm : ‖ψ‖ = 1 := by
    have hsq : ‖ψ‖ ^ 2 = 1 := by
      rw [fock_norm_sq_eq_tsum ψ, tsum_eq_sum (s := S) fun k hk ↦ by
        rw [hsupp k hk, norm_zero, zero_pow two_ne_zero],
        Finset.sum_congr rfl fun n hn ↦ hamp n hn, Finset.sum_const, nsmul_eq_mul]
      field_simp [hm_ne]
    nlinarith [norm_nonneg ψ]
  refine ⟨hnorm, fun n ↦ ?_⟩
  rw [cubicNonlinSeq_coprime_set hS h1 hsupp n]
  by_cases hn : n ∈ S
  · simp only [Finset.mem_coe.mpr hn, ↓reduceIte]
    rw [hnorm, one_pow, mul_one, reducedBoseHubbardCoeff_def, hN n hn, hamp n hn]
    push_cast; ring
  · simp [hn, hsupp n hn]

end Papers.arxiv_2609_21438
