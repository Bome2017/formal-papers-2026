module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wilten Nicola, Sue Ann Campbell,
   "Approximate Macroscopic Dynamics of Spiking Neural Networks Based on Solutions to the
   Transport Equation", arXiv:2605.14319 (v1), https://arxiv.org/abs/2605.14319v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14319.TransportPDE
public import Papers.arxiv_2605_14319.NeuronModels

/-!
# Single-Coupled and Two-Coupled Transport Mean-Field Systems

This module formalizes the closed transport mean-field ODE/PDE systems for:
1. A single all-to-all self-coupled integrate-and-fire population driven by baseline bias `I`,
   recurrent coupling weight `w`, synaptic filter `s(t)` with time constant `τ_s`, and
   time-varying external input `c(t)`.
2. Two coupled excitatory/inhibitory (`E`/`I`) integrate-and-fire populations with synaptic weights
   `w_EE, w_EI, w_IE, w_II ≥ 0`, synaptic time constants `τ_E, τ_I`, and time-varying external
   inputs `c_E(t), c_I(t)`.

For both architectures, we formalize the transport mean-field ODEs, their asynchronous mean-field
counterparts, the exact reduction to the asynchronous system and asynchronous steady states when
initialized at the asynchronous density, total probability mass conservation, boundary flux
matching, and closed-form leaky integrate-and-fire (LIF) specializations.

## Main declarations

- `Papers.arxiv_2605_14319.singleCoupledInput`,
  `Papers.arxiv_2605_14319.IsSingleCoupledTransportSolution`,
  `Papers.arxiv_2605_14319.IsSingleCoupledAsynchronousSolution`: single-population transport
  and asynchronous mean-field systems.
- `Papers.arxiv_2605_14319.isSingleCoupledTransportSolution_of_asynchronous_const`,
  `Papers.arxiv_2605_14319.singleCoupledTransportDensity_mass_and_boundary`,
  `Papers.arxiv_2605_14319.singleCoupledTransportFiringRate_lif`: asynchronous reduction, mass
  conservation, boundary flux matching, and LIF firing rate for a single coupled population.
- `Papers.arxiv_2605_14319.twoPopExcitatoryInput`,
  `Papers.arxiv_2605_14319.twoPopInhibitoryInput`,
  `Papers.arxiv_2605_14319.IsTwoPopExcitationDriven`,
  `Papers.arxiv_2605_14319.IsTwoPopTransportSolution`,
  `Papers.arxiv_2605_14319.IsTwoPopAsynchronousSolution`: two-population `E`/`I` transport and
  asynchronous mean-field systems.
- `Papers.arxiv_2605_14319.isTwoPopTransportSolution_of_asynchronous_const`,
  `Papers.arxiv_2605_14319.twoPopTransportDensity_mass_and_boundary`,
  `Papers.arxiv_2605_14319.twoPopTransportFiringRate_lif`: two-population asynchronous
  reduction, mass conservation, boundary flux matching, and LIF specialization.

## Source correspondence

- `main.tex` (`arXiv:2605.14319v1`): Background (`\label{asy1}`–
  `\label{mf4}`), Single-Coupled Population of Neurons, Two-Coupled Populations of Neurons
  (`\label{ve1}`–`\label{Fp2}` and the unnumbered `E`/`I` transport mean-field system), and
  Materials and Methods Figures 3 and 5.

## Formalization Notes

Closed-form LIF oscillation-rate and inverse-phase-transform formulas inherit the sign repairs
documented in `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2605_14319

open MeasureTheory Set intervalIntegral

public section

/-! ### Single-Coupled Population Transport Mean-Field System -/

/-- Total synaptic and external input current `Ī(t) = I + w s(t) + c(t)` for a single all-to-all
coupled integrate-and-fire population. -/
def singleCoupledInput (I w : ℝ) (s c : ℝ → ℝ) (t : ℝ) : ℝ :=
  I + w * s t + c t

theorem singleCoupledInput_def (I w : ℝ) (s c : ℝ → ℝ) :
    singleCoupledInput I w s c = fun t ↦ I + w * s t + c t := by
  rfl

@[simp]
theorem singleCoupledInput_apply (I w : ℝ) (s c : ℝ → ℝ) (t : ℝ) :
    singleCoupledInput I w s c t = I + w * s t + c t := by
  rfl

/-- Predicate stating that `s : ℝ → ℝ` solves the single-population transport mean-field ODE
`τ_s ds/dt = -s(t) + ν(t)` with `τ_s ≠ 0`, where `ν(t)` is the transport firing rate induced by
initial voltage density `ρ₀v` and total input `Ī(t) = I + w s(t) + c(t)`. -/
def IsSingleCoupledTransportSolution (F : ℝ → ℝ) (vReset vThr : ℝ)
    (ρ₀v : ℝ → ℝ) (I w tau_s : ℝ) (c s : ℝ → ℝ) : Prop :=
  tau_s ≠ 0 ∧
    ∀ t : ℝ, HasDerivAt s
      ((-s t + transportFiringRate F vReset vThr ρ₀v (singleCoupledInput I w s c) t) / tau_s) t

/-- Predicate stating that `s : ℝ → ℝ` solves the single-population asynchronous mean-field ODE
`τ_s ds/dt = -s(t) + Ω(I + w s(t) + c(t))` with `τ_s ≠ 0`. -/
def IsSingleCoupledAsynchronousSolution (F : ℝ → ℝ) (vReset vThr : ℝ)
    (I w tau_s : ℝ) (c s : ℝ → ℝ) : Prop :=
  tau_s ≠ 0 ∧
    ∀ t : ℝ, HasDerivAt s
      ((-s t + oscillationRate F vReset vThr (singleCoupledInput I w s c t)) / tau_s) t

/-- Equivalent product form `τ_s * ds = -s(t) + ν(t)` of the single-population transport mean-field
ODE. -/
theorem isSingleCoupledTransportSolution_iff_mul {F : ℝ → ℝ} {vReset vThr : ℝ}
    {ρ₀v : ℝ → ℝ} {I w tau_s : ℝ} {c s : ℝ → ℝ} :
    IsSingleCoupledTransportSolution F vReset vThr ρ₀v I w tau_s c s ↔
      tau_s ≠ 0 ∧ ∀ t : ℝ, ∃ ds : ℝ, HasDerivAt s ds t ∧
        tau_s * ds =
          -s t + transportFiringRate F vReset vThr ρ₀v (singleCoupledInput I w s c) t := by
  refine ⟨fun ⟨htau, hode⟩ ↦ ⟨htau, fun t ↦ ⟨_, hode t, ?_⟩⟩,
    fun ⟨htau, hode⟩ ↦ ⟨htau, fun t ↦ ?_⟩⟩
  · exact mul_div_cancel₀ _ htau
  · obtain ⟨ds, hds, hmul⟩ := hode t
    have hdiv : ds =
        (-s t + transportFiringRate F vReset vThr ρ₀v (singleCoupledInput I w s c) t) / tau_s := by
      rw [eq_div_iff htau, mul_comm]
      exact hmul
    rwa [hdiv] at hds

/-- When the initial voltage density equals the asynchronous stationary density at current `I*` and
the total input `Ī(t) = I*` is constant in the excitation-driven regime, any single-coupled
transport solution satisfies the asynchronous mean-field ODE at every time `t`. -/
theorem isSingleCoupledTransportSolution_of_asynchronous_const {F : ℝ → ℝ} {vReset vThr : ℝ}
    {I I_star w tau_s : ℝ} {c s : ℝ → ℝ}
    (hv : vReset < vThr) (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsExcitationDriven F vReset vThr I_star)
    (hI_const : ∀ t : ℝ, singleCoupledInput I w s c t = I_star)
    (hsol : IsSingleCoupledTransportSolution F vReset vThr
      (asynchronousDensity F vReset vThr I_star) I w tau_s c s) :
    IsSingleCoupledAsynchronousSolution F vReset vThr I w tau_s c s := by
  refine ⟨hsol.1, fun t ↦ ?_⟩
  have hrate :
      transportFiringRate F vReset vThr (asynchronousDensity F vReset vThr I_star)
        (singleCoupledInput I w s c) t =
      oscillationRate F vReset vThr (singleCoupledInput I w s c t) := by
    have hfun :
        transportFiringRate F vReset vThr (asynchronousDensity F vReset vThr I_star)
          (singleCoupledInput I w s c) t =
        transportFiringRate F vReset vThr
          (asynchronousDensity F vReset vThr (singleCoupledInput I w s c t))
          (singleCoupledInput I w s c) t := by
      simp only [transportFiringRate_def, hI_const]
    rw [hfun]
    exact transportFiringRate_of_asynchronousDensity hv hF (by rwa [hI_const])
  have ht := hsol.2 t
  rwa [hrate] at ht

/-- A constant synaptic filter `s(t) ≡ Ω(I*)` satisfying the self-consistency fixed point
`I* = I + w * Ω(I*) + c₀` in the excitation-driven regime is an exact stationary solution of both
the single-coupled transport mean-field system (initialized at `ρ^v_{AS}(·; I*)`) and the
single-coupled asynchronous mean-field system. -/
theorem singleCoupled_asynchronous_equilibrium {F : ℝ → ℝ} {vReset vThr : ℝ}
    {I I_star w tau_s c₀ : ℝ}
    (hv : vReset < vThr) (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsExcitationDriven F vReset vThr I_star) (htau : tau_s ≠ 0)
    (hfp : I_star = I + w * oscillationRate F vReset vThr I_star + c₀) :
    IsSingleCoupledTransportSolution F vReset vThr
        (asynchronousDensity F vReset vThr I_star) I w tau_s
        (fun _ ↦ c₀) (fun _ ↦ oscillationRate F vReset vThr I_star) ∧
      IsSingleCoupledAsynchronousSolution F vReset vThr
        I w tau_s (fun _ ↦ c₀) (fun _ ↦ oscillationRate F vReset vThr I_star) := by
  set Ω := oscillationRate F vReset vThr I_star
  have hI_eq : ∀ t : ℝ, singleCoupledInput I w (fun _ ↦ Ω) (fun _ ↦ c₀) t = I_star := fun _ ↦ by
    simp only [singleCoupledInput_apply]
    exact hfp.symm
  have hasy :
      IsSingleCoupledAsynchronousSolution F vReset vThr I w tau_s (fun _ ↦ c₀) (fun _ ↦ Ω) := by
    refine ⟨htau, fun t ↦ ?_⟩
    have hzero : (-Ω + oscillationRate F vReset vThr
        (singleCoupledInput I w (fun _ ↦ Ω) (fun _ ↦ c₀) t)) / tau_s = 0 := by
      rw [hI_eq, neg_add_cancel, zero_div]
    rw [hzero]
    exact hasDerivAt_const t Ω
  refine ⟨⟨htau, fun t ↦ ?_⟩, hasy⟩
  have hrate :
      transportFiringRate F vReset vThr (asynchronousDensity F vReset vThr I_star)
        (singleCoupledInput I w (fun _ ↦ Ω) (fun _ ↦ c₀)) t = Ω := by
    have hfun :
        transportFiringRate F vReset vThr (asynchronousDensity F vReset vThr I_star)
          (singleCoupledInput I w (fun _ ↦ Ω) (fun _ ↦ c₀)) t =
        transportFiringRate F vReset vThr
          (asynchronousDensity F vReset vThr
            (singleCoupledInput I w (fun _ ↦ Ω) (fun _ ↦ c₀) t))
          (singleCoupledInput I w (fun _ ↦ Ω) (fun _ ↦ c₀)) t := by
      simp only [transportFiringRate_def, hI_eq]
    rw [hfun, transportFiringRate_of_asynchronousDensity hv hF (by rwa [hI_eq]), hI_eq]
  have hzero :
      (-Ω + transportFiringRate F vReset vThr (asynchronousDensity F vReset vThr I_star)
        (singleCoupledInput I w (fun _ ↦ Ω) (fun _ ↦ c₀)) t) / tau_s = 0 := by
    rw [hrate, neg_add_cancel, zero_div]
  rw [hzero]
  exact hasDerivAt_const t Ω

/-- For a single-coupled population in the excitation-driven regime at time `t`, the reconstructed
transport voltage density preserves total probability mass on `[vReset, vThr]` and matches the
firing rate `ν(t)` at both the threshold and reset boundaries. -/
theorem singleCoupledTransportDensity_mass_and_boundary {F ρ₀v c s : ℝ → ℝ}
    {vReset vThr I w t : ℝ}
    (hv : vReset < vThr) (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsExcitationDriven F vReset vThr (singleCoupledInput I w s c t)) :
    (∫ v in vReset..vThr,
        transportVoltageDensity F vReset vThr ρ₀v (singleCoupledInput I w s c) v t) =
        (∫ v in vReset..vThr, ρ₀v v) ∧
      transportVoltageFlux F vReset vThr ρ₀v (singleCoupledInput I w s c) vThr t =
        transportFiringRate F vReset vThr ρ₀v (singleCoupledInput I w s c) t ∧
      transportVoltageFlux F vReset vThr ρ₀v (singleCoupledInput I w s c) vReset t =
        transportFiringRate F vReset vThr ρ₀v (singleCoupledInput I w s c) t := by
  obtain ⟨hbc_thr, hbc_rst⟩ :=
    transportVoltageFlux_boundary (ρ₀v := ρ₀v) (Ibar := singleCoupledInput I w s c) hv hF hex
  exact ⟨integral_transportVoltageDensity hv hF hex, hbc_thr, hbc_rst⟩

/-- Along a single-coupled transport mean-field trajectory with slow external drive `t ↦ c(ε * t)`,
the total input `Ī(t) = I + w s(t) + c(ε * t)` varies at rate `O(ε)` under either weak coupling
(`|w| ≤ C_w * ε`) or slow synaptic filtering (`1 / τ_s ≤ C_τ * ε`). -/
theorem singleCoupledInput_slow_bounds {F ρ₀v c s : ℝ → ℝ}
    {vReset vThr I w tau_s eps t dc M_s M_c : ℝ}
    (htau : 0 < tau_s) (heps : 0 ≤ eps)
    (hsol : IsSingleCoupledTransportSolution F vReset vThr ρ₀v I w tau_s (fun t' ↦ c (eps * t')) s)
    (hc : HasDerivAt c dc (eps * t))
    (hs_bound : |-s t +
        transportFiringRate F vReset vThr ρ₀v
          (singleCoupledInput I w s (fun t' ↦ c (eps * t'))) t| ≤ M_s)
    (hc_bound : |dc| ≤ M_c) :
    (∀ C_w : ℝ, |w| ≤ C_w * eps →
      |deriv (singleCoupledInput I w s (fun t' ↦ c (eps * t'))) t| ≤
        (C_w * M_s / tau_s + M_c) * eps) ∧
    (∀ M_w C_tau : ℝ, |w| ≤ M_w → 1 / tau_s ≤ C_tau * eps →
      |deriv (singleCoupledInput I w s (fun t' ↦ c (eps * t'))) t| ≤
        (M_w * C_tau * M_s + M_c) * eps) := by
  have hs_ode : tau_s *
      ((-s t + transportFiringRate F vReset vThr ρ₀v
        (singleCoupledInput I w s (fun t' ↦ c (eps * t'))) t) / tau_s) =
      -s t + transportFiringRate F vReset vThr ρ₀v
        (singleCoupledInput I w s (fun t' ↦ c (eps * t'))) t :=
    mul_div_cancel₀ _ htau.ne'
  have hI_deriv : HasDerivAt (singleCoupledInput I w s (fun t' ↦ c (eps * t')))
      ((w / tau_s) * (-s t + transportFiringRate F vReset vThr ρ₀v
        (singleCoupledInput I w s (fun t' ↦ c (eps * t'))) t) + eps * dc) t :=
    slowInputRate_eq (hsol.2 t) hc htau.ne' hs_ode
  rw [hI_deriv.deriv]
  exact ⟨fun C_w hw ↦ slowInputRate_bound_weakCoupling htau heps hw hs_bound hc_bound,
    fun M_w C_tau hw htau_slow ↦
      slowInputRate_bound_slowSynapse htau heps htau_slow hw hs_bound hc_bound⟩

/-- Closed-form LIF specialization of the single-coupled transport firing rate when
`vReset < vThr < Ī(t)`. -/
theorem singleCoupledTransportFiringRate_lif {ρ₀v c s : ℝ → ℝ} {vReset vThr I w t : ℝ}
    (hv : vReset < vThr) (hI : vThr < singleCoupledInput I w s c t) :
    transportFiringRate lifDrift vReset vThr ρ₀v (singleCoupledInput I w s c) t =
      ρ₀v (lifInvPhaseTransform vReset vThr (singleCoupledInput I w s c t)
          (modOne (-cumulativePhase
            (fun t' ↦ oscillationRate lifDrift vReset vThr (singleCoupledInput I w s c t')) t))) *
        (-lifInvPhaseTransform vReset vThr (singleCoupledInput I w s c t)
          (modOne (-cumulativePhase
            (fun t' ↦ oscillationRate lifDrift vReset vThr (singleCoupledInput I w s c t')) t)) +
          singleCoupledInput I w s c t) := by
  rw [transportFiringRate_def, boundaryCharacteristic_def,
    invPhaseTransform_lif hv hI (Ico_subset_Icc_self (modOne_mem_Ico _)), lifDrift_apply]

/-! ### Two-Coupled Excitatory/Inhibitory Populations Transport Mean-Field System -/

/-- Total input current `I^E(t) = I^E_{bias} + w^{EE} s_E(t) - w^{EI} s_I(t) + c_E(t)` to the
excitatory population in a two-population `E`/`I` network. -/
def twoPopExcitatoryInput (I_E w_EE w_EI : ℝ) (s_E s_I c_E : ℝ → ℝ) (t : ℝ) : ℝ :=
  I_E + w_EE * s_E t - w_EI * s_I t + c_E t

theorem twoPopExcitatoryInput_def (I_E w_EE w_EI : ℝ) (s_E s_I c_E : ℝ → ℝ) :
    twoPopExcitatoryInput I_E w_EE w_EI s_E s_I c_E =
      fun t ↦ I_E + w_EE * s_E t - w_EI * s_I t + c_E t := by
  rfl

@[simp]
theorem twoPopExcitatoryInput_apply (I_E w_EE w_EI : ℝ) (s_E s_I c_E : ℝ → ℝ) (t : ℝ) :
    twoPopExcitatoryInput I_E w_EE w_EI s_E s_I c_E t =
      I_E + w_EE * s_E t - w_EI * s_I t + c_E t := by
  rfl

/-- Total input current `I^I(t) = I^I_{bias} - w^{II} s_I(t) + w^{IE} s_E(t) + c_I(t)` to the
inhibitory population in a two-population `E`/`I` network. -/
def twoPopInhibitoryInput (I_I w_IE w_II : ℝ) (s_E s_I c_I : ℝ → ℝ) (t : ℝ) : ℝ :=
  I_I - w_II * s_I t + w_IE * s_E t + c_I t

theorem twoPopInhibitoryInput_def (I_I w_IE w_II : ℝ) (s_E s_I c_I : ℝ → ℝ) :
    twoPopInhibitoryInput I_I w_IE w_II s_E s_I c_I =
      fun t ↦ I_I - w_II * s_I t + w_IE * s_E t + c_I t := by
  rfl

@[simp]
theorem twoPopInhibitoryInput_apply (I_I w_IE w_II : ℝ) (s_E s_I c_I : ℝ → ℝ) (t : ℝ) :
    twoPopInhibitoryInput I_I w_IE w_II s_E s_I c_I t =
      I_I - w_II * s_I t + w_IE * s_E t + c_I t := by
  rfl

/-- Joint excitation-driven regime at time `t` for both the excitatory and inhibitory
populations. -/
def IsTwoPopExcitationDriven (F : ℝ → ℝ) (vReset vThr : ℝ)
    (I_E I_I w_EE w_EI w_IE w_II : ℝ) (s_E s_I c_E c_I : ℝ → ℝ) (t : ℝ) : Prop :=
  IsExcitationDriven F vReset vThr (twoPopExcitatoryInput I_E w_EE w_EI s_E s_I c_E t) ∧
    IsExcitationDriven F vReset vThr (twoPopInhibitoryInput I_I w_IE w_II s_E s_I c_I t)

/-- For LIF neurons (`F(v) = -v`) with `vReset ≤ vThr`, both `E` and `I` populations operate in
the excitation-driven regime at time `t` if and only if `vThr < I^E(t)` and `vThr < I^I(t)`. -/
theorem isTwoPopExcitationDriven_lif_iff {vReset vThr : ℝ} (hv : vReset ≤ vThr)
    {I_E I_I w_EE w_EI w_IE w_II : ℝ} {s_E s_I c_E c_I : ℝ → ℝ} {t : ℝ} :
    IsTwoPopExcitationDriven lifDrift vReset vThr I_E I_I w_EE w_EI w_IE w_II s_E s_I c_E c_I t ↔
      vThr < twoPopExcitatoryInput I_E w_EE w_EI s_E s_I c_E t ∧
        vThr < twoPopInhibitoryInput I_I w_IE w_II s_E s_I c_I t := by
  simp only [IsTwoPopExcitationDriven, isExcitationDriven_lif_iff hv]

/-- Predicate stating that `(s_E, s_I)` solves the two-population `E`/`I` transport mean-field
system `τ_E ds_E/dt = -s_E(t) + ν^E(t)` and `τ_I ds_I/dt = -s_I(t) + ν^I(t)` with
`τ_E ≠ 0` and `τ_I ≠ 0`. -/
def IsTwoPopTransportSolution (F : ℝ → ℝ) (vReset vThr : ℝ)
    (ρ₀E ρ₀I : ℝ → ℝ) (I_E I_I w_EE w_EI w_IE w_II tau_E tau_I : ℝ)
    (c_E c_I s_E s_I : ℝ → ℝ) : Prop :=
  tau_E ≠ 0 ∧ tau_I ≠ 0 ∧
    (∀ t : ℝ, HasDerivAt s_E
      ((-s_E t + transportFiringRate F vReset vThr ρ₀E
        (twoPopExcitatoryInput I_E w_EE w_EI s_E s_I c_E) t) / tau_E) t) ∧
    (∀ t : ℝ, HasDerivAt s_I
      ((-s_I t + transportFiringRate F vReset vThr ρ₀I
        (twoPopInhibitoryInput I_I w_IE w_II s_E s_I c_I) t) / tau_I) t)

/-- Predicate stating that `(s_E, s_I)` solves the two-population `E`/`I` asynchronous mean-field
ODE system `τ_E ds_E/dt = -s_E(t) + Ω(I^E(t))` and `τ_I ds_I/dt = -s_I(t) + Ω(I^I(t))` with
`τ_E ≠ 0` and `τ_I ≠ 0`. -/
def IsTwoPopAsynchronousSolution (F : ℝ → ℝ) (vReset vThr : ℝ)
    (I_E I_I w_EE w_EI w_IE w_II tau_E tau_I : ℝ)
    (c_E c_I s_E s_I : ℝ → ℝ) : Prop :=
  tau_E ≠ 0 ∧ tau_I ≠ 0 ∧
    (∀ t : ℝ, HasDerivAt s_E
      ((-s_E t + oscillationRate F vReset vThr
        (twoPopExcitatoryInput I_E w_EE w_EI s_E s_I c_E t)) / tau_E) t) ∧
    (∀ t : ℝ, HasDerivAt s_I
      ((-s_I t + oscillationRate F vReset vThr
        (twoPopInhibitoryInput I_I w_IE w_II s_E s_I c_I t)) / tau_I) t)

/-- When both initial voltage densities equal the asynchronous stationary densities at constant
excitation-driven currents `I_E*` and `I_I*`, any two-population transport solution reduces to
a two-population asynchronous mean-field solution. -/
theorem isTwoPopTransportSolution_of_asynchronous_const {F : ℝ → ℝ} {vReset vThr : ℝ}
    {I_E I_I I_E_star I_I_star w_EE w_EI w_IE w_II tau_E tau_I : ℝ}
    {c_E c_I s_E s_I : ℝ → ℝ}
    (hv : vReset < vThr) (hF : ContinuousOn F (Icc vReset vThr))
    (hexE : IsExcitationDriven F vReset vThr I_E_star)
    (hexI : IsExcitationDriven F vReset vThr I_I_star)
    (hIE_const : ∀ t : ℝ, twoPopExcitatoryInput I_E w_EE w_EI s_E s_I c_E t = I_E_star)
    (hII_const : ∀ t : ℝ, twoPopInhibitoryInput I_I w_IE w_II s_E s_I c_I t = I_I_star)
    (hsol : IsTwoPopTransportSolution F vReset vThr
      (asynchronousDensity F vReset vThr I_E_star)
      (asynchronousDensity F vReset vThr I_I_star)
      I_E I_I w_EE w_EI w_IE w_II tau_E tau_I c_E c_I s_E s_I) :
    IsTwoPopAsynchronousSolution F vReset vThr
      I_E I_I w_EE w_EI w_IE w_II tau_E tau_I c_E c_I s_E s_I := by
  obtain ⟨htauE, htauI, hodeE, hodeI⟩ := hsol
  refine ⟨htauE, htauI, fun t ↦ ?_, fun t ↦ ?_⟩
  · have hrateE :
        transportFiringRate F vReset vThr (asynchronousDensity F vReset vThr I_E_star)
          (twoPopExcitatoryInput I_E w_EE w_EI s_E s_I c_E) t =
        oscillationRate F vReset vThr (twoPopExcitatoryInput I_E w_EE w_EI s_E s_I c_E t) := by
      have hfun :
          transportFiringRate F vReset vThr (asynchronousDensity F vReset vThr I_E_star)
            (twoPopExcitatoryInput I_E w_EE w_EI s_E s_I c_E) t =
          transportFiringRate F vReset vThr
            (asynchronousDensity F vReset vThr
              (twoPopExcitatoryInput I_E w_EE w_EI s_E s_I c_E t))
            (twoPopExcitatoryInput I_E w_EE w_EI s_E s_I c_E) t := by
        simp only [transportFiringRate_def, hIE_const]
      rw [hfun]
      exact transportFiringRate_of_asynchronousDensity hv hF (by rwa [hIE_const])
    have ht := hodeE t
    rwa [hrateE] at ht
  · have hrateI :
        transportFiringRate F vReset vThr (asynchronousDensity F vReset vThr I_I_star)
          (twoPopInhibitoryInput I_I w_IE w_II s_E s_I c_I) t =
        oscillationRate F vReset vThr (twoPopInhibitoryInput I_I w_IE w_II s_E s_I c_I t) := by
      have hfun :
          transportFiringRate F vReset vThr (asynchronousDensity F vReset vThr I_I_star)
            (twoPopInhibitoryInput I_I w_IE w_II s_E s_I c_I) t =
          transportFiringRate F vReset vThr
            (asynchronousDensity F vReset vThr
              (twoPopInhibitoryInput I_I w_IE w_II s_E s_I c_I t))
            (twoPopInhibitoryInput I_I w_IE w_II s_E s_I c_I) t := by
        simp only [transportFiringRate_def, hII_const]
      rw [hfun]
      exact transportFiringRate_of_asynchronousDensity hv hF (by rwa [hII_const])
    have ht := hodeI t
    rwa [hrateI] at ht

/-- For a two-population `E`/`I` network in the joint excitation-driven regime at time `t`, both
reconstructed transport voltage densities preserve total probability mass on `[vReset, vThr]`
and satisfy the reset-threshold flux boundary conditions `J^E(vThr, t) = J^E(vReset, t) = ν^E(t)`
and `J^I(vThr, t) = J^I(vReset, t) = ν^I(t)`. -/
theorem twoPopTransportDensity_mass_and_boundary {F ρ₀E ρ₀I c_E c_I s_E s_I : ℝ → ℝ}
    {vReset vThr I_E I_I w_EE w_EI w_IE w_II t : ℝ}
    (hv : vReset < vThr) (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsTwoPopExcitationDriven F vReset vThr I_E I_I w_EE w_EI w_IE w_II s_E s_I c_E c_I t) :
    ((∫ v in vReset..vThr,
        transportVoltageDensity F vReset vThr ρ₀E
          (twoPopExcitatoryInput I_E w_EE w_EI s_E s_I c_E) v t) =
        (∫ v in vReset..vThr, ρ₀E v) ∧
      transportVoltageFlux F vReset vThr ρ₀E
          (twoPopExcitatoryInput I_E w_EE w_EI s_E s_I c_E) vThr t =
        transportVoltageFlux F vReset vThr ρ₀E
          (twoPopExcitatoryInput I_E w_EE w_EI s_E s_I c_E) vReset t) ∧
    ((∫ v in vReset..vThr,
        transportVoltageDensity F vReset vThr ρ₀I
          (twoPopInhibitoryInput I_I w_IE w_II s_E s_I c_I) v t) =
        (∫ v in vReset..vThr, ρ₀I v) ∧
      transportVoltageFlux F vReset vThr ρ₀I
          (twoPopInhibitoryInput I_I w_IE w_II s_E s_I c_I) vThr t =
        transportVoltageFlux F vReset vThr ρ₀I
          (twoPopInhibitoryInput I_I w_IE w_II s_E s_I c_I) vReset t) := by
  obtain ⟨hE_thr, hE_rst⟩ := transportVoltageFlux_boundary
    (ρ₀v := ρ₀E) (Ibar := twoPopExcitatoryInput I_E w_EE w_EI s_E s_I c_E) hv hF hex.1
  obtain ⟨hI_thr, hI_rst⟩ := transportVoltageFlux_boundary
    (ρ₀v := ρ₀I) (Ibar := twoPopInhibitoryInput I_I w_IE w_II s_E s_I c_I) hv hF hex.2
  exact ⟨⟨integral_transportVoltageDensity hv hF hex.1, hE_thr.trans hE_rst.symm⟩,
    ⟨integral_transportVoltageDensity hv hF hex.2, hI_thr.trans hI_rst.symm⟩⟩

/-- Closed-form LIF specialization of the two-population `E`/`I` transport firing rates `ν^E(t)`
and `ν^I(t)` when `vReset < vThr < I^E(t)` and `vReset < vThr < I^I(t)`. -/
theorem twoPopTransportFiringRate_lif {ρ₀E ρ₀I c_E c_I s_E s_I : ℝ → ℝ}
    {vReset vThr I_E I_I w_EE w_EI w_IE w_II t : ℝ}
    (hv : vReset < vThr)
    (hIE : vThr < twoPopExcitatoryInput I_E w_EE w_EI s_E s_I c_E t)
    (hII : vThr < twoPopInhibitoryInput I_I w_IE w_II s_E s_I c_I t) :
    transportFiringRate lifDrift vReset vThr ρ₀E
        (twoPopExcitatoryInput I_E w_EE w_EI s_E s_I c_E) t =
      ρ₀E (lifInvPhaseTransform vReset vThr (twoPopExcitatoryInput I_E w_EE w_EI s_E s_I c_E t)
          (modOne (-cumulativePhase (fun t' ↦ oscillationRate lifDrift vReset vThr
            (twoPopExcitatoryInput I_E w_EE w_EI s_E s_I c_E t')) t))) *
        (-lifInvPhaseTransform vReset vThr (twoPopExcitatoryInput I_E w_EE w_EI s_E s_I c_E t)
          (modOne (-cumulativePhase (fun t' ↦ oscillationRate lifDrift vReset vThr
            (twoPopExcitatoryInput I_E w_EE w_EI s_E s_I c_E t')) t)) +
          twoPopExcitatoryInput I_E w_EE w_EI s_E s_I c_E t) ∧
    transportFiringRate lifDrift vReset vThr ρ₀I
        (twoPopInhibitoryInput I_I w_IE w_II s_E s_I c_I) t =
      ρ₀I (lifInvPhaseTransform vReset vThr (twoPopInhibitoryInput I_I w_IE w_II s_E s_I c_I t)
          (modOne (-cumulativePhase (fun t' ↦ oscillationRate lifDrift vReset vThr
            (twoPopInhibitoryInput I_I w_IE w_II s_E s_I c_I t')) t))) *
        (-lifInvPhaseTransform vReset vThr (twoPopInhibitoryInput I_I w_IE w_II s_E s_I c_I t)
          (modOne (-cumulativePhase (fun t' ↦ oscillationRate lifDrift vReset vThr
            (twoPopInhibitoryInput I_I w_IE w_II s_E s_I c_I t')) t)) +
          twoPopInhibitoryInput I_I w_IE w_II s_E s_I c_I t) := by
  refine ⟨?_, ?_⟩
  · rw [transportFiringRate_def, boundaryCharacteristic_def,
      invPhaseTransform_lif hv hIE (Ico_subset_Icc_self (modOne_mem_Ico _)), lifDrift_apply]
  · rw [transportFiringRate_def, boundaryCharacteristic_def,
      invPhaseTransform_lif hv hII (Ico_subset_Icc_self (modOne_mem_Ico _)), lifDrift_apply]

end

end Papers.arxiv_2605_14319
