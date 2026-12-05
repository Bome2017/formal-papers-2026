module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. V. Talalov, "Quantum vortex in a fluid
   flow: negative effective mass and a novel mechanism for turbulence formation",
   arXiv:2606.15803 (v1), https://arxiv.org/abs/2606.15803. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_15803.Defs
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Operator
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.HilbertBasis
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Oscillator
public import PaperLib.Analysis.UnboundedOperator.HarmonicOscillator1D
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import Mathlib.Analysis.InnerProductSpace.TensorProduct

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Quantization, Cylindrical Eigenmodes, Real-Time Restoration, and Factor-of-2 Erratum

Formalization of Section 2 (`Talalov_14_June_26.tex`, lines 298–473) of `arXiv:2606.15803v1`:

1. **Fock Ladder Algebra & Oscillator Quantization** (`\label{space_quant}`,
   `\label{quant_rules}`, `\label{H_quant}`): vacuum annihilation, creation-power Fock states
   `|n⟩ = (n!)⁻¹/² (b⁺)^n |0⟩`, CCR `[b, b⁺] = I`, quantized coordinate operators
   `quantizedChiCLM` (`χ̂`) and `quantizedVarpiAuxCLM` (`i ϖ̂`), the exact identity
   `χ̂² + ϖ̂² = 2 σ_ph² (b⁺ b + 1/2)` on `𝓢(ℝ, ℝ)`, and the `L²(ℝ; ℂ)` oscillator Hamiltonian via
   `TauCeti.harmonicOscillator1D`.
2. **Cylindrical Pipe Eigenmodes** (`\label{R_state}`): globally smooth radial power series
   `besselJ0Series` (`J₀(u) = besselJ0Series(u²)`), the zero-order Bessel ODE extended
   continuously through `ρ = 0`, global `C^∞` regularity of `cylindricalMode`, Dirichlet wall
   vanishing on `P.pipeBoundary`, the 2D and 3D Laplacian eigenproblems via `TauCeti.laplacian`,
   and the shifted axial momentum operator `(-i ℏ ∂_z - p₀)² - ℏ² Δ₂` (`\label{eq_sp_Gamma}`).
3. **Joint Spectral Problem & Real-Time Restoration** (`\label{eq_sp_Gamma}`, `\label{Gamma_val}`,
   `\label{E_eigen1}`, `\label{t_ev1}`, `\label{t_real}`, `\label{t_ev2}`, `\label{E_true}`,
   `\label{E_dim_less}`): product Hilbert space `H_pq ⊗[ℂ] Lp ℂ 2 volume`, circulation and
   conditional-energy spectral problems, phase invariance `E^# t^# = E t`, and real-time energy
   restoration yielding `repairedTrueEnergy`.
4. **Erratum 2 & Marchenko–Parshin Positivity**: standard-Lean-axiom disproofs of the missing
   factor of `2` in `\label{eq_sp_Gamma}` and `\label{E_dim_less}` (including a concrete
   `sampleMedium` counterexample), together with strict positivity of both `trueEnergy` and
   `repairedTrueEnergy` at `p = p₀ = 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_15803

open Filter InnerProductSpace Laplacian MeasureTheory Real Set Topology
open scoped ContDiff RealInnerProductSpace SchwartzMap TensorProduct

/-! ### 1. Fock Space, Quantization Rules, and Harmonic Oscillator Hamiltonian -/

section OscillatorQuantization

/-- Vacuum annihilation `b |0⟩ = 0` on `𝓢(ℝ, ℝ)` (`\label{quant_rules}`, line 311). -/
theorem hermiteAnnihilation_vacuum :
    TauCeti.hermiteAnnihilationCLM (TauCeti.hermiteSchwartzMap 0) = 0 := by
  simp [TauCeti.hermiteAnnihilationCLM_apply_hermiteSchwartzMap]

/-- Fock ladder creation formula `(b⁺)^n |0⟩ = √(n!) |n⟩` on `𝓢(ℝ, ℝ)`
(`\label{quant_rules}`, line 310). -/
theorem hermiteCreation_pow_vacuum (n : ℕ) :
    (TauCeti.hermiteCreationCLM ^ n) (TauCeti.hermiteSchwartzMap 0) =
      Real.sqrt (n.factorial : ℝ) • TauCeti.hermiteSchwartzMap n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul,
      TauCeti.hermiteCreationCLM_apply_hermiteSchwartzMap, smul_smul,
      ← Real.sqrt_mul (Nat.cast_nonneg _), Nat.factorial_succ]
    congr 2
    push_cast
    ring

open TauCeti in
/-- Canonical commutation relation `[b, b⁺] = I` on `𝓢(ℝ, ℝ)` (`\label{quant_rules}`,
line 311). -/
theorem fock_ccr :
    TauCeti.hermiteAnnihilationCLM.comp TauCeti.hermiteCreationCLM -
        TauCeti.hermiteCreationCLM.comp TauCeti.hermiteAnnihilationCLM =
      ContinuousLinearMap.id ℝ 𝓢(ℝ, ℝ) :=
hermiteAnnihilationCLM_comp_hermiteCreationCLM_sub_hermiteCreationCLM_comp_hermiteAnnihilationCLM

/-- Quantized position-like oscillator operator `χ̂ = σ_ph (b + b⁺) / √2` on `𝓢(ℝ, ℝ)`
(`\label{quant_rules}`, line 317). -/
def quantizedChiCLM (σph : ℝ) : 𝓢(ℝ, ℝ) →L[ℝ] 𝓢(ℝ, ℝ) :=
  (σph / Real.sqrt 2) • (TauCeti.hermiteAnnihilationCLM + TauCeti.hermiteCreationCLM)

theorem quantizedChiCLM_def (σph : ℝ) :
    quantizedChiCLM σph =
      (σph / Real.sqrt 2) • (TauCeti.hermiteAnnihilationCLM + TauCeti.hermiteCreationCLM) := by
  rfl

/-- Pointwise evaluation `(χ̂ f)(x) = (σ_ph x) f(x)`. -/
@[simp]
theorem quantizedChiCLM_apply_apply (σph : ℝ) (f : 𝓢(ℝ, ℝ)) (x : ℝ) :
    quantizedChiCLM σph f x = (σph * x) * f x := by
  rw [quantizedChiCLM_def]
  simp only [smul_apply, add_apply, smul_eq_mul,
    TauCeti.hermiteAnnihilationCLM_apply_apply, TauCeti.hermiteCreationCLM_apply_apply]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
  calc
    σph / Real.sqrt 2 * ((Real.sqrt 2)⁻¹ * (x * f x + deriv f x) +
        (Real.sqrt 2)⁻¹ * (x * f x - deriv f x))
        = σph * ((Real.sqrt 2 * Real.sqrt 2)⁻¹ * 2) * (x * f x) := by ring
    _ = (σph * x) * f x := by rw [h2]; field_simp

/-- Auxiliary real continuous linear operator `i ϖ̂ = σ_ph (b - b⁺) / √2` on `𝓢(ℝ, ℝ)`,
so that `ϖ̂² = -(quantizedVarpiAuxCLM σ_ph)²` (`\label{quant_rules}`, line 318). -/
def quantizedVarpiAuxCLM (σph : ℝ) : 𝓢(ℝ, ℝ) →L[ℝ] 𝓢(ℝ, ℝ) :=
  (σph / Real.sqrt 2) • (TauCeti.hermiteAnnihilationCLM - TauCeti.hermiteCreationCLM)

theorem quantizedVarpiAuxCLM_def (σph : ℝ) :
    quantizedVarpiAuxCLM σph =
      (σph / Real.sqrt 2) • (TauCeti.hermiteAnnihilationCLM - TauCeti.hermiteCreationCLM) := by
  rfl

/-- Pointwise evaluation `(i ϖ̂ f)(x) = σ_ph f'(x)`. -/
@[simp]
theorem quantizedVarpiAuxCLM_apply_apply (σph : ℝ) (f : 𝓢(ℝ, ℝ)) (x : ℝ) :
    quantizedVarpiAuxCLM σph f x = σph * deriv f x := by
  rw [quantizedVarpiAuxCLM_def]
  simp only [smul_apply, sub_apply, smul_eq_mul,
    TauCeti.hermiteAnnihilationCLM_apply_apply, TauCeti.hermiteCreationCLM_apply_apply]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
  calc
    σph / Real.sqrt 2 * ((Real.sqrt 2)⁻¹ * (x * f x + deriv f x) -
        (Real.sqrt 2)⁻¹ * (x * f x - deriv f x))
        = σph * ((Real.sqrt 2 * Real.sqrt 2)⁻¹ * 2) * deriv f x := by ring
    _ = σph * deriv f x := by rw [h2]; field_simp

/-- **Key factor-of-2 operator identity**: `χ̂² + ϖ̂² = 2 σ_ph² (b⁺ b + 1/2)` on `𝓢(ℝ, ℝ)`
(via `ϖ̂² = -(i ϖ̂)²`). -/
theorem quantizedChiCLM_sq_sub_quantizedVarpiAuxCLM_sq (σph : ℝ) :
    quantizedChiCLM σph ∘L quantizedChiCLM σph -
        quantizedVarpiAuxCLM σph ∘L quantizedVarpiAuxCLM σph =
      (2 * σph ^ 2) • TauCeti.hermiteOscillatorCLM := by
  ext f x
  simp only [sub_apply, ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul,
    quantizedChiCLM_apply_apply, quantizedVarpiAuxCLM_apply_apply,
    TauCeti.hermiteOscillatorCLM_apply_apply]
  have hd_f : DifferentiableAt ℝ (deriv f) x :=
    (f.smooth 2).deriv'.differentiable one_ne_zero x
  have hderiv2 : deriv (fun y ↦ σph * deriv f y) x = σph * deriv (deriv f) x :=
    deriv_const_mul σph hd_f
  have hfun1 : ⇑(quantizedVarpiAuxCLM σph f) = fun y ↦ σph * deriv f y :=
    funext (quantizedVarpiAuxCLM_apply_apply σph f)
  rw [hfun1, hderiv2]
  ring

/-- Action of `χ̂² + ϖ̂²` on the `n`-th Hermite state `|n⟩ ∈ 𝓢(ℝ, ℝ)`: eigenvalue
`2 σ_ph² (n + 1/2)`. -/
theorem quantizedChiCLM_sq_sub_quantizedVarpiAuxCLM_sq_apply_hermiteSchwartzMap
    (σph : ℝ) (n : ℕ) :
    (quantizedChiCLM σph ^ 2 - quantizedVarpiAuxCLM σph ^ 2) (TauCeti.hermiteSchwartzMap n) =
      (2 * σph ^ 2 * ((n : ℝ) + 1 / 2)) • TauCeti.hermiteSchwartzMap n := by
  have hsq1 : quantizedChiCLM σph ^ 2 = quantizedChiCLM σph ∘L quantizedChiCLM σph := by
    rw [sq, ContinuousLinearMap.mul_def]
  have hsq2 : quantizedVarpiAuxCLM σph ^ 2 =
      quantizedVarpiAuxCLM σph ∘L quantizedVarpiAuxCLM σph := by
    rw [sq, ContinuousLinearMap.mul_def]
  rw [hsq1, hsq2, quantizedChiCLM_sq_sub_quantizedVarpiAuxCLM_sq, smul_apply,
    TauCeti.hermiteOscillatorCLM_apply_hermiteSchwartzMap, smul_smul]

/-- Oscillator part `(ℏ ω / t₀) (b⁺ b + 1/2)` of the conditional Hamiltonian `\label{H_quant}` on
`Lp ℂ 2 (volume : Measure ℝ)` realized as `(P.ℏ * P.ω / P.timeScale) • (1 / 2) • H_1D`. -/
def oscillatorHamiltonian (P : PipeMedium) :
    Lp ℂ 2 (volume : Measure ℝ) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (P.ℏ * P.ω / P.timeScale) • ((1 / 2 : ℝ) • TauCeti.harmonicOscillator1D)

theorem oscillatorHamiltonian_def (P : PipeMedium) :
    oscillatorHamiltonian P =
      (P.ℏ * P.ω / P.timeScale) • ((1 / 2 : ℝ) • TauCeti.harmonicOscillator1D) := by rfl

/-- Every Hermite function `hermiteFunctionLp ℂ n` belongs to the domain of
`oscillatorHamiltonian P`. -/
theorem hermiteFunctionLp_mem_oscillatorHamiltonian_domain (P : PipeMedium) (n : ℕ) :
    TauCeti.hermiteFunctionLp ℂ n ∈ (oscillatorHamiltonian P).domain := by
  rw [oscillatorHamiltonian_def, LinearPMap.smul_domain, LinearPMap.smul_domain]
  exact TauCeti.hermiteFunctionLp_mem_harmonicOscillator1D_domain n

/-- Eigenvalue action of `(ℏ ω / t₀) (b⁺ b + 1/2)` on `hermiteFunctionLp ℂ n`:
eigenvalue `(ℏ ω / t₀) (n + 1/2)` (`\label{E_eigen1}`, line 379). -/
theorem oscillatorHamiltonian_hermiteFunctionLp (P : PipeMedium) (n : ℕ) :
    oscillatorHamiltonian P ⟨TauCeti.hermiteFunctionLp ℂ n,
        hermiteFunctionLp_mem_oscillatorHamiltonian_domain P n⟩ =
      ((P.ℏ * P.ω / P.timeScale * ((n : ℝ) + 1 / 2) : ℝ) : ℂ) •
        TauCeti.hermiteFunctionLp ℂ n := by
  change ((P.ℏ * P.ω / P.timeScale) • ((1 / 2 : ℝ) • TauCeti.harmonicOscillator1D))
      ⟨TauCeti.hermiteFunctionLp ℂ n, _⟩ = _
  rw [LinearPMap.smul_apply, LinearPMap.smul_apply]
  have h1D := TauCeti.harmonicOscillator1D_hermiteFunctionLp n
  change TauCeti.harmonicOscillator1D
      ⟨TauCeti.hermiteFunctionLp ℂ n,
        TauCeti.hermiteFunctionLp_mem_harmonicOscillator1D_domain n⟩ =
      ((2 * (n : ℝ) + 1 : ℝ) : ℂ) • TauCeti.hermiteFunctionLp ℂ n at h1D
  rw [h1D, ← smul_assoc (1 / 2 : ℝ), ← smul_assoc (P.ℏ * P.ω / P.timeScale), Complex.real_smul,
    Complex.real_smul]
  congr 1
  push_cast
  ring

end OscillatorQuantization

/-! ### 2. Cylindrical Pipe Eigenmodes, Bessel ODE, and Boundary Condition -/

section CylindricalEigenmodes

private def besselJ0Coeff (j : ℕ) : ℝ :=
  (-1 : ℝ) ^ j / ((j.factorial : ℝ) ^ 2 * (4 : ℝ) ^ j)

/-- Globally analytic radial power series `besselJ0Series(s) = ∑_{j=0}^∞ (-1)^j / ((j!)² 4^j) s^j`
satisfying `besselJ0Series(u²) = J₀(u)` everywhere on `ℝ`. -/
def besselJ0Series (s : ℝ) : ℝ :=
  ∑' j : ℕ, (-1 : ℝ) ^ j / ((j.factorial : ℝ) ^ 2 * (4 : ℝ) ^ j) * s ^ j

theorem besselJ0Series_def (s : ℝ) :
    besselJ0Series s =
      ∑' j : ℕ, (-1 : ℝ) ^ j / ((j.factorial : ℝ) ^ 2 * (4 : ℝ) ^ j) * s ^ j := by rfl

@[simp]
theorem besselJ0Series_zero : besselJ0Series 0 = 1 := by
  rw [besselJ0Series_def, tsum_eq_single 0] <;> simp +contextual

private lemma abs_besselJ0Coeff_le (j : ℕ) :
    |besselJ0Coeff j| ≤ (1 / 4 : ℝ) ^ j / (j.factorial : ℝ) := by
  rw [besselJ0Coeff, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos (by positivity : (0 : ℝ) < (j.factorial : ℝ) ^ 2 * (4 : ℝ) ^ j),
    show (1 / 4 : ℝ) ^ j / (j.factorial : ℝ) = 1 / ((j.factorial : ℝ) * (4 : ℝ) ^ j) by
      rw [div_pow, one_pow]; ring]
  refine (div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_
  have hfac : (1 : ℝ) ≤ j.factorial := by exact_mod_cast Nat.factorial_pos j
  nlinarith [show (0 : ℝ) < (j.factorial : ℝ) * (4 : ℝ) ^ j by positivity]

/-- The radial power series `besselJ0Series` is real-analytic on all of `ℝ`. -/
theorem analyticOnNhd_besselJ0Series : AnalyticOnNhd ℝ besselJ0Series Set.univ := by
  set p := FormalMultilinearSeries.ofScalars ℝ besselJ0Coeff
  have hrad : p.radius = ⊤ :=
    FormalMultilinearSeries.radius_eq_top_of_summable_norm p fun R ↦ by
      refine .of_norm_bounded (Real.summable_pow_div_factorial ((1 / 4 : ℝ) * (R : ℝ))) fun j ↦
        ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow, mul_div_assoc]
      have hnp : ‖p j‖ = |besselJ0Coeff j| := by simp [p, Real.norm_eq_abs]
      rw [hnp]
      exact (mul_le_mul_of_nonneg_right (abs_besselJ0Coeff_le j) (by positivity)).trans_eq
        (by ring)
  have hpow := p.hasFPowerSeriesOnBall (by rw [hrad]; exact ENNReal.zero_lt_top)
  have hfun : besselJ0Series = p.sum := funext fun s ↦ by
    rw [besselJ0Series_def, FormalMultilinearSeries.sum]
    exact tsum_congr fun j ↦ by simp [p, besselJ0Coeff, mul_comm]
  rw [hfun]
  exact fun _ _ ↦ hpow.analyticAt_of_mem (by simp [hrad])

/-- `besselJ0Series` is `C^∞` on all of `ℝ`. -/
theorem contDiff_besselJ0Series : ContDiff ℝ ∞ besselJ0Series :=
  analyticOnNhd_besselJ0Series.contDiff

/-- Even power-series bridge `besselJ0Series(u²) = J₀(u)` for every `u : ℝ`. -/
theorem besselJ0Series_sq (u : ℝ) : besselJ0Series (u ^ 2) = Real.besselJ 0 u := by
  have hs := Real.hasSum_besselJ_natCast 0 u
  simp only [Nat.cast_zero] at hs
  rw [besselJ0Series_def]
  exact (hs.congr_fun fun j ↦ by
    simp_rw [add_zero, div_pow, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
    ring).tsum_eq

/-- Transformed zero-order Bessel ODE `4 s F''(s) + 4 F'(s) + F(s) = 0` for all `s : ℝ`
(removing the apparent `ρ = 0` singularity via `Real.besselJ_zero_ode`). -/
theorem besselJ0Series_ode (s : ℝ) :
    4 * s * deriv (deriv besselJ0Series) s + 4 * deriv besselJ0Series s +
      besselJ0Series s = 0 := by
  have hc2 : ContDiff ℝ 2 besselJ0Series :=
    contDiff_besselJ0Series.of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞)
  have hc1 : ContDiff ℝ 1 (deriv besselJ0Series) := hc2.deriv'
  have hd_F : ∀ z : ℝ, HasDerivAt besselJ0Series (deriv besselJ0Series z) z := fun z ↦
    (hc2.differentiable (by norm_num) z).hasDerivAt
  have hd_F1 : ∀ z : ℝ, HasDerivAt (deriv besselJ0Series) (deriv (deriv besselJ0Series) z) z :=
    fun z ↦ (hc1.differentiable one_ne_zero z).hasDerivAt
  have hcomp : (fun y : ℝ ↦ besselJ0Series (y ^ 2)) = Real.besselJ 0 :=
    funext besselJ0Series_sq
  have hderiv1 : ∀ u : ℝ, deriv (Real.besselJ 0) u = 2 * u * deriv besselJ0Series (u ^ 2) := by
    intro u
    have h := (hd_F (u ^ 2)).comp u (hasDerivAt_pow 2 u)
    rw [← hcomp]
    simpa [Function.comp_def, mul_comm, mul_assoc] using h.deriv
  have hderiv2 : ∀ u : ℝ,
      deriv (deriv (Real.besselJ 0)) u =
        2 * deriv besselJ0Series (u ^ 2) + 4 * u ^ 2 * deriv (deriv besselJ0Series) (u ^ 2) := by
    intro u
    have hfun : deriv (Real.besselJ 0) = fun y : ℝ ↦ 2 * y * deriv besselJ0Series (y ^ 2) :=
      funext hderiv1
    have h2y : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 u := by
      simpa using (hasDerivAt_id' u).const_mul (2 : ℝ)
    have hF1 : HasDerivAt (fun y : ℝ ↦ deriv besselJ0Series (y ^ 2))
        (deriv (deriv besselJ0Series) (u ^ 2) * (2 * u)) u := by
      simpa [Function.comp_def] using (hd_F1 (u ^ 2)).comp u (hasDerivAt_pow 2 u)
    have hp := (h2y.mul hF1).deriv
    rw [hfun]
    linear_combination hp
  let G : ℝ → ℝ := fun t ↦
    4 * t * deriv (deriv besselJ0Series) t + 4 * deriv besselJ0Series t + besselJ0Series t
  have hG_pos : ∀ t ∈ Set.Ioi (0 : ℝ), G t = 0 := by
    intro t (ht : 0 < t)
    set u := Real.sqrt t
    have hu_pos : 0 < u := Real.sqrt_pos.mpr ht
    have husq : u ^ 2 = t := Real.sq_sqrt ht.le
    have hode := Real.besselJ_zero_ode u
    rw [hderiv2 u, hderiv1 u, ← besselJ0Series_sq u, husq] at hode
    have hfac : u * G t = 0 := by
      dsimp only [G]
      linear_combination hode
    exact (mul_eq_zero.mp hfac).resolve_left hu_pos.ne'
  have hG_analytic : AnalyticOnNhd ℝ G Set.univ := by
    have ha1 : AnalyticOnNhd ℝ (deriv besselJ0Series) Set.univ :=
      fun z _ ↦ (analyticOnNhd_besselJ0Series z trivial).deriv
    have ha2 : AnalyticOnNhd ℝ (deriv (deriv besselJ0Series)) Set.univ :=
      fun z _ ↦ (ha1 z trivial).deriv
    intro z _
    exact (((analyticAt_const.mul analyticAt_id).mul (ha2 z trivial)).add
      (analyticAt_const.mul (ha1 z trivial))).add (analyticOnNhd_besselJ0Series z trivial)
  have hG_ev : G =ᶠ[𝓝 (1 : ℝ)] 0 :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds one_pos) hG_pos
  exact hG_analytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ trivial hG_ev trivial

/-- Cylindrical pipe eigenmode `⟨q | p; 0, m⟩ = exp(i p z / ℏ) J₀(ζ_m ρ / R₀)`
(`\label{R_state}`, lines 355–359, with `ℓ = 0`). -/
def cylindricalMode (R₀ ℏ p : ℝ) (m : ℕ) (q : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  Complex.exp (Complex.I * ((p * q 2 / ℏ : ℝ) : ℂ)) *
    (Real.besselJ 0 (besselZero m * Real.sqrt (q 0 ^ 2 + q 1 ^ 2) / R₀) : ℂ)

theorem cylindricalMode_def (R₀ ℏ p : ℝ) (m : ℕ) (q : EuclideanSpace ℝ (Fin 3)) :
    cylindricalMode R₀ ℏ p m q =
      Complex.exp (Complex.I * ((p * q 2 / ℏ : ℝ) : ℂ)) *
        (Real.besselJ 0 (besselZero m * Real.sqrt (q 0 ^ 2 + q 1 ^ 2) / R₀) : ℂ) := by rfl

/-- General angular-momentum cylindrical mode `⟨q | p; ℓ, m⟩ = exp(i p z / ℏ) exp(i ℓ φ)
J_ℓ(ζ_m^{(ℓ)} ρ / R₀)` (`\label{R_state}`, line 355) with radial root parameter `ζ`. -/
def cylindricalModeGeneral (R₀ ℏ p : ℝ) (ℓ : ℤ) (ζ : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  Complex.exp (Complex.I * ((p * q 2 / ℏ : ℝ) : ℂ)) *
    Complex.exp (Complex.I * (ℓ : ℂ) * (Complex.arg ((q 0 : ℂ) + Complex.I * (q 1 : ℂ)) : ℂ)) *
    (Real.besselJ (ℓ : ℝ) (ζ * Real.sqrt (q 0 ^ 2 + q 1 ^ 2) / R₀) : ℂ)

theorem cylindricalModeGeneral_def (R₀ ℏ p : ℝ) (ℓ : ℤ) (ζ : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) :
    cylindricalModeGeneral R₀ ℏ p ℓ ζ q =
      Complex.exp (Complex.I * ((p * q 2 / ℏ : ℝ) : ℂ)) *
        Complex.exp
          (Complex.I * (ℓ : ℂ) * (Complex.arg ((q 0 : ℂ) + Complex.I * (q 1 : ℂ)) : ℂ)) *
        (Real.besselJ (ℓ : ℝ) (ζ * Real.sqrt (q 0 ^ 2 + q 1 ^ 2) / R₀) : ℂ) := by rfl

/-- Specialization of the general `ℓ`-mode to `ℓ = 0` and `ζ = besselZero m` gives
`cylindricalMode`. -/
theorem cylindricalModeGeneral_zero_eq (R₀ ℏ p : ℝ) (m : ℕ)
    (q : EuclideanSpace ℝ (Fin 3)) :
    cylindricalModeGeneral R₀ ℏ p 0 (besselZero m) q = cylindricalMode R₀ ℏ p m q := by
  simp [cylindricalModeGeneral_def, cylindricalMode_def]

/-- Series representation of `cylindricalMode` removing the radial square-root singularity at
`ρ = 0`. -/
theorem cylindricalMode_eq_series (R₀ ℏ p : ℝ) (m : ℕ) (q : EuclideanSpace ℝ (Fin 3)) :
    cylindricalMode R₀ ℏ p m q =
      Complex.exp (Complex.I * ((p * q 2 / ℏ : ℝ) : ℂ)) *
        (besselJ0Series ((besselZero m / R₀) ^ 2 * (q 0 ^ 2 + q 1 ^ 2)) : ℂ) := by
  rw [cylindricalMode_def]
  congr 2
  have hnn : 0 ≤ q 0 ^ 2 + q 1 ^ 2 := by positivity
  have harg : (besselZero m * Real.sqrt (q 0 ^ 2 + q 1 ^ 2) / R₀) ^ 2 =
      (besselZero m / R₀) ^ 2 * (q 0 ^ 2 + q 1 ^ 2) := by
    rw [mul_div_assoc, mul_pow, div_pow, Real.sq_sqrt hnn]
    ring
  rw [← harg, besselJ0Series_sq]

private lemma contDiff_axialExp (ℏ p : ℝ) :
    ContDiff ℝ ∞ (fun z : ℝ ↦ Complex.exp (Complex.I * ((p * z / ℏ : ℝ) : ℂ))) :=
  Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    ((contDiff_const.mul contDiff_id).div_const ℏ)))

private lemma deriv_axialExp (ℏ p z : ℝ) :
    deriv (fun t : ℝ ↦ Complex.exp (Complex.I * ((p * t / ℏ : ℝ) : ℂ))) z =
      (Complex.I * ((p / ℏ : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((p * z / ℏ : ℝ) : ℂ)) := by
  have h0 : HasDerivAt (fun t : ℝ ↦ p * t / ℏ) (p / ℏ) z := by
    simpa using ((hasDerivAt_id' z).const_mul p).div_const ℏ
  have h1 : HasDerivAt (fun t : ℝ ↦ ((p * t / ℏ : ℝ) : ℂ)) ((p / ℏ : ℝ) : ℂ) z :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z h0
  simpa [mul_comm] using (h1.const_mul Complex.I).cexp.deriv

/-- Global smoothness (`C^∞`) of `cylindricalMode` on all of `EuclideanSpace ℝ (Fin 3)`, including
the pipe axis `ρ = 0`. -/
theorem cylindricalMode_smooth (R₀ ℏ p : ℝ) (m : ℕ) :
    ContDiff ℝ ∞ (cylindricalMode R₀ ℏ p m) := by
  have heq : cylindricalMode R₀ ℏ p m = fun q : EuclideanSpace ℝ (Fin 3) ↦
      Complex.exp (Complex.I * ((p * q 2 / ℏ : ℝ) : ℂ)) *
        (besselJ0Series ((besselZero m / R₀) ^ 2 * (q 0 ^ 2 + q 1 ^ 2)) : ℂ) :=
    funext (cylindricalMode_eq_series R₀ ℏ p m)
  rw [heq]
  have hq0 : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).contDiff
  have hq1 : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).contDiff
  have hq2 : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).contDiff
  exact ((contDiff_axialExp ℏ p).comp hq2).mul (Complex.ofRealCLM.contDiff.comp
    (contDiff_besselJ0Series.comp (contDiff_const.mul ((hq0.pow 2).add (hq1.pow 2)))))

/-- **Dirichlet boundary condition**: `cylindricalMode` vanishes on `P.pipeBoundary` for `m ≥ 1`
(`\label{R_state}`, line 353). -/
theorem cylindricalMode_dirichlet_bc (P : PipeMedium) {m : ℕ} (hm : 1 ≤ m) (p : ℝ)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ P.pipeBoundary) :
    cylindricalMode P.R₀ P.ℏ p m q = 0 := by
  rw [PipeMedium.mem_pipeBoundary_iff] at hq
  rw [cylindricalMode_def, hq, Real.sqrt_sq P.hR₀.le,
    mul_div_cancel_right₀ _ P.hR₀.ne', besselJ_zero_at_besselZero hm, Complex.ofReal_zero,
    mul_zero]

/-- Two-dimensional radial eigenmode `J₀(ζ_m ‖y‖ / R₀)` on `EuclideanSpace ℝ (Fin 2)`. -/
def cylindricalRadialMode (R₀ : ℝ) (m : ℕ) (y : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (Real.besselJ 0 (besselZero m * ‖y‖ / R₀) : ℂ)

theorem cylindricalRadialMode_def (R₀ : ℝ) (m : ℕ) (y : EuclideanSpace ℝ (Fin 2)) :
    cylindricalRadialMode R₀ m y = (Real.besselJ 0 (besselZero m * ‖y‖ / R₀) : ℂ) := by rfl

private lemma cylindricalRadialMode_eq_series (R₀ : ℝ) (m : ℕ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    cylindricalRadialMode R₀ m y =
      (besselJ0Series ((besselZero m / R₀) ^ 2 * ‖y‖ ^ 2) : ℂ) := by
  rw [cylindricalRadialMode_def]
  congr 1
  rw [← besselJ0Series_sq, mul_div_assoc, mul_pow, div_pow]
  ring_nf

private lemma contDiff_cylindricalRadialMode (R₀ : ℝ) (m : ℕ) :
    ContDiff ℝ ∞ (cylindricalRadialMode R₀ m) := by
  have hrad : cylindricalRadialMode R₀ m = fun y : EuclideanSpace ℝ (Fin 2) ↦
      (besselJ0Series ((besselZero m / R₀) ^ 2 * ‖y‖ ^ 2) : ℂ) :=
    funext (cylindricalRadialMode_eq_series R₀ m)
  rw [hrad]
  exact Complex.ofRealCLM.contDiff.comp (contDiff_besselJ0Series.comp
    (contDiff_const.mul ((contDiff_norm_sq ℝ).of_le le_top)))

/-- **2D transverse Laplacian eigenproblem**:
`Δ₂ J₀(ζ_m ‖y‖ / R₀) = -(ζ_m / R₀)² J₀(ζ_m ‖y‖ / R₀)` at every `y : EuclideanSpace ℝ (Fin 2)`,
including `y = 0`. -/
theorem cylindricalMode_laplacian_2d (R₀ : ℝ) (m : ℕ) (y : EuclideanSpace ℝ (Fin 2)) :
    Δ (cylindricalRadialMode R₀ m) y =
      (-((besselZero m / R₀) ^ 2) : ℂ) • cylindricalRadialMode R₀ m y := by
  set c : ℝ := besselZero m / R₀
  let ρ : ℝ → ℝ := fun r ↦ besselJ0Series (c ^ 2 * r)
  have hρ_cd : ContDiff ℝ ∞ ρ := contDiff_besselJ0Series.comp (contDiff_const.mul contDiff_id)
  have hρ_cd2 : ContDiff ℝ 2 ρ := hρ_cd.of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞)
  have hf_cd2 : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin 2) ↦ ρ (‖z‖ ^ 2)) y :=
    hρ_cd2.contDiffAt.comp y ((contDiff_norm_sq ℝ).of_le (by norm_num : (2 : ℕ∞ω) ≤ ⊤)).contDiffAt
  have hrad_eq : cylindricalRadialMode R₀ m =
      Complex.ofRealCLM ∘ fun z : EuclideanSpace ℝ (Fin 2) ↦ ρ (‖z‖ ^ 2) :=
    funext fun z ↦ by
      simpa [Function.comp_apply, ρ, c] using cylindricalRadialMode_eq_series R₀ m z
  rw [hrad_eq, hf_cd2.laplacian_CLM_comp_left, Function.comp_apply, Complex.ofRealCLM_apply,
    hρ_cd2.laplacian_comp_norm_sq y, finrank_euclideanSpace_fin]
  have hd_F : ∀ s : ℝ, HasDerivAt besselJ0Series (deriv besselJ0Series s) s := fun s ↦
    (contDiff_besselJ0Series.differentiable (by simp) s).hasDerivAt
  have hd_F1 : ∀ s : ℝ, HasDerivAt (deriv besselJ0Series) (deriv (deriv besselJ0Series) s) s :=
    fun s ↦ ((contDiff_besselJ0Series.of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞)).deriv'.differentiable
      one_ne_zero s).hasDerivAt
  have hd_ρ : ∀ r : ℝ, deriv ρ r = c ^ 2 * deriv besselJ0Series (c ^ 2 * r) := fun r ↦ by
    have h := (hd_F (c ^ 2 * r)).comp r (by simpa using (hasDerivAt_id' r).const_mul (c ^ 2))
    simpa [ρ, Function.comp_def, mul_comm] using h.deriv
  have hd2_ρ : ∀ r : ℝ,
      deriv (deriv ρ) r = c ^ 4 * deriv (deriv besselJ0Series) (c ^ 2 * r) := fun r ↦ by
    have hfun : deriv ρ = fun t : ℝ ↦ c ^ 2 * deriv besselJ0Series (c ^ 2 * t) := funext hd_ρ
    have hmul : HasDerivAt (fun t : ℝ ↦ c ^ 2 * t) (c ^ 2) r := by
      simpa using (hasDerivAt_id' r).const_mul (c ^ 2)
    have hcomp : HasDerivAt (fun t : ℝ ↦ deriv besselJ0Series (c ^ 2 * t))
        (deriv (deriv besselJ0Series) (c ^ 2 * r) * c ^ 2) r :=
      (hd_F1 (c ^ 2 * r)).comp r hmul
    rw [hfun, (hcomp.const_mul (c ^ 2)).deriv]
    ring
  rw [hd2_ρ (‖y‖ ^ 2), hd_ρ (‖y‖ ^ 2)]
  have hode := besselJ0Series_ode (c ^ 2 * ‖y‖ ^ 2)
  have hval : 4 * ‖y‖ ^ 2 * (c ^ 4 * deriv (deriv besselJ0Series) (c ^ 2 * ‖y‖ ^ 2)) +
      2 * ((2 : ℕ) : ℝ) * (c ^ 2 * deriv besselJ0Series (c ^ 2 * ‖y‖ ^ 2)) =
      -(c ^ 2) * ρ (‖y‖ ^ 2) := by
    dsimp only [ρ]
    linear_combination c ^ 2 * hode
  rw [hval, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow, smul_eq_mul]
  dsimp only [c]
  push_cast
  rfl

private def projXY : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q ↦ WithLp.toLp 2 ![q 0, q 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }

private lemma norm_sq_projXY (q : EuclideanSpace ℝ (Fin 3)) :
    ‖projXY q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [projXY, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma projXY_basisFun (i : Fin 2) :
    projXY (EuclideanSpace.basisFun (Fin 3) ℝ i.castSucc) =
      EuclideanSpace.basisFun (Fin 2) ℝ i := by
  ext j
  fin_cases i <;> fin_cases j <;> simp [projXY, EuclideanSpace.basisFun_apply]

private lemma projXY_basisFun_two :
    projXY (EuclideanSpace.basisFun (Fin 3) ℝ 2) = 0 := by
  ext i
  fin_cases i <;> simp [projXY, EuclideanSpace.basisFun_apply]

private lemma fderiv_separable_mul (h : ℝ → ℂ) (g : EuclideanSpace ℝ (Fin 2) → ℂ)
    (hh : ContDiff ℝ 2 h) (hg : ContDiff ℝ 2 g) (q : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun y ↦ h (y 2) * g (projXY y)) q =
      (h (q 2) • ((fderiv ℝ g (projXY q)).comp projXY)) +
        ((g (projXY q) * deriv h (q 2)) •
          (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2))) := by
  have hd_h : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ h (y 2))
      (deriv h (q 2) • (Complex.ofRealCLM.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2))) q := by
    have hz : HasDerivAt h (deriv h (q 2)) (q 2) :=
      (hh.differentiable (by norm_num) (q 2)).hasDerivAt
    refine (hz.hasFDerivAt.comp q
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).hasFDerivAt).congr_fderiv ?_
    ext v
    simp [Complex.real_smul, mul_comm]
  have hd_g : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ g (projXY y))
      ((fderiv ℝ g (projXY q)).comp projXY) q :=
    (hg.differentiable (by norm_num) (projXY q)).hasFDerivAt.comp q projXY.hasFDerivAt
  refine (hd_h.mul hd_g).fderiv.trans ?_
  ext v
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    PiLp.proj_apply, smul_eq_mul]
  ring

private lemma laplacian_separable_mul (h : ℝ → ℂ) (g : EuclideanSpace ℝ (Fin 2) → ℂ)
    (hh : ContDiff ℝ 2 h) (hg : ContDiff ℝ 2 g) (q : EuclideanSpace ℝ (Fin 3)) :
    Δ (fun y ↦ h (y 2) * g (projXY y)) q =
      h (q 2) * Δ g (projXY q) + deriv (deriv h) (q 2) * g (projXY q) := by
  set F : EuclideanSpace ℝ (Fin 3) → ℂ := fun y ↦ h (y 2) * g (projXY y)
  set b₃ := EuclideanSpace.basisFun (Fin 3) ℝ
  set b₂ := EuclideanSpace.basisFun (Fin 2) ℝ
  have hF_cd : ContDiff ℝ 2 F :=
    (hh.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).contDiff).mul (hg.comp projXY.contDiff)
  have hF_df : DifferentiableAt ℝ (fderiv ℝ F) q :=
    (hF_cd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero q
  have hg_df : DifferentiableAt ℝ (fderiv ℝ g) (projXY q) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero (projXY q)
  have hh_d2 : HasDerivAt (deriv h) (deriv (deriv h) (q 2)) (q 2) :=
    (hh.deriv'.differentiable one_ne_zero (q 2)).hasDerivAt
  have hh_d1 : HasDerivAt h (deriv h (q 2)) (q 2) :=
    (hh.differentiable (by norm_num) (q 2)).hasDerivAt
  have hfd_eq := fderiv_separable_mul h g hh hg
  have hd_hy : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ h (y 2))
      (deriv h (q 2) • (Complex.ofRealCLM.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2))) q := by
    refine (hh_d1.hasFDerivAt.comp q
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).hasFDerivAt).congr_fderiv ?_
    ext v; simp [Complex.real_smul, mul_comm]
  have hterm_xy : ∀ i : Fin 2,
      fderiv ℝ (fun y ↦ fderiv ℝ F y (b₃ i.castSucc)) q (b₃ i.castSucc) =
        h (q 2) * fderiv ℝ (fun u ↦ fderiv ℝ g u (b₂ i)) (projXY q) (b₂ i) := by
    intro i
    have hc : b₃ i.castSucc 2 = 0 := by
      fin_cases i <;> simp [b₃, EuclideanSpace.basisFun_apply]
    have hp : projXY (b₃ i.castSucc) = b₂ i := projXY_basisFun i
    have hfun : (fun y ↦ fderiv ℝ F y (b₃ i.castSucc)) =
        fun y ↦ h (y 2) * fderiv ℝ g (projXY y) (b₂ i) := by
      ext y
      rw [hfd_eq y]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
        PiLp.proj_apply, hp, hc, Complex.ofReal_zero, smul_eq_mul, mul_zero, add_zero]
    have hd_gi : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ g u (b₂ i))
        (fderiv ℝ (fun u ↦ fderiv ℝ g u (b₂ i)) (projXY q)) (projXY q) :=
      (hg_df.clm_apply (differentiableAt_const (b₂ i))).hasFDerivAt
    have hmul := (hd_hy.mul (hd_gi.comp q projXY.hasFDerivAt)).fderiv
    change fderiv ℝ (fun y ↦ h (y 2) * fderiv ℝ g (projXY y) (b₂ i)) q = _ at hmul
    rw [hfun, hmul]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      PiLp.proj_apply, hp, hc, Complex.ofReal_zero, smul_eq_mul, mul_zero, add_zero]
  have hc2 : b₃ 2 2 = 1 := by simp [b₃, EuclideanSpace.basisFun_apply]
  have hp2 : projXY (b₃ 2) = 0 := projXY_basisFun_two
  have hfun2 : (fun y ↦ fderiv ℝ F y (b₃ 2)) = fun y ↦ g (projXY y) * deriv h (y 2) := by
    ext y
    rw [hfd_eq y]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      PiLp.proj_apply, hp2, map_zero, mul_zero, zero_add, hc2, Complex.ofReal_one, smul_eq_mul,
      mul_one]
  have hd_gy : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ g (projXY y))
      ((fderiv ℝ g (projXY q)).comp projXY) q :=
    (hg.differentiable (by norm_num) (projXY q)).hasFDerivAt.comp q projXY.hasFDerivAt
  have hd_dh : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ deriv h (y 2))
      (deriv (deriv h) (q 2) • (Complex.ofRealCLM.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2))) q := by
    refine (hh_d2.hasFDerivAt.comp q
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).hasFDerivAt).congr_fderiv ?_
    ext v; simp [Complex.real_smul, mul_comm]
  have hmul2 := (hd_gy.mul hd_dh).fderiv
  change fderiv ℝ (fun y ↦ g (projXY y) * deriv h (y 2)) q = _ at hmul2
  have hterm2 : fderiv ℝ (fun y ↦ fderiv ℝ F y (b₃ 2)) q (b₃ 2) =
      deriv (deriv h) (q 2) * g (projXY q) := by
    rw [hfun2, hmul2]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      PiLp.proj_apply, hp2, map_zero, smul_eq_mul, mul_zero, add_zero, hc2, Complex.ofReal_one,
      mul_one]
    ring
  have h0 : fderiv ℝ (fun y ↦ fderiv ℝ F y (b₃ 0)) q (b₃ 0) =
      h (q 2) * fderiv ℝ (fun u ↦ fderiv ℝ g u (b₂ 0)) (projXY q) (b₂ 0) := hterm_xy 0
  have h1 : fderiv ℝ (fun y ↦ fderiv ℝ F y (b₃ 1)) q (b₃ 1) =
      h (q 2) * fderiv ℝ (fun u ↦ fderiv ℝ g u (b₂ 1)) (projXY q) (b₂ 1) := hterm_xy 1
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b₃ hF_df, Fin.sum_univ_three, h0, h1, hterm2,
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b₂ hg_df, Fin.sum_univ_two]
  ring

private lemma cylindricalMode_eq_mul_radial (R₀ ℏ p : ℝ) (m : ℕ)
    (q : EuclideanSpace ℝ (Fin 3)) :
    cylindricalMode R₀ ℏ p m q =
      Complex.exp (Complex.I * ((p * q 2 / ℏ : ℝ) : ℂ)) *
        cylindricalRadialMode R₀ m (projXY q) := by
  rw [cylindricalMode_eq_series, cylindricalRadialMode_eq_series, norm_sq_projXY]

/-- **3D Laplacian eigenproblem**: `cylindricalMode` satisfies
`Δ ψ = -((p / ℏ)² + (ζ_m / R₀)²) ψ` everywhere on `EuclideanSpace ℝ (Fin 3)`. -/
theorem cylindricalMode_laplacian_3d (R₀ ℏ p : ℝ) (m : ℕ)
    (q : EuclideanSpace ℝ (Fin 3)) :
    Δ (cylindricalMode R₀ ℏ p m) q =
      (-((p / ℏ) ^ 2 + (besselZero m / R₀) ^ 2) : ℂ) • cylindricalMode R₀ ℏ p m q := by
  let h : ℝ → ℂ := fun z ↦ Complex.exp (Complex.I * ((p * z / ℏ : ℝ) : ℂ))
  have hh_cd2 : ContDiff ℝ 2 h := (contDiff_axialExp ℏ p).of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞)
  have hg_cd2 : ContDiff ℝ 2 (cylindricalRadialMode R₀ m) :=
    (contDiff_cylindricalRadialMode R₀ m).of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞)
  have hd_h : ∀ z : ℝ, deriv h z = (Complex.I * ((p / ℏ : ℝ) : ℂ)) * h z :=
    deriv_axialExp ℏ p
  have hd2_h : ∀ z : ℝ, deriv (deriv h) z = (-((p / ℏ) ^ 2 : ℝ) : ℂ) * h z := fun z ↦ by
    have hfun : deriv h = fun t : ℝ ↦ (Complex.I * ((p / ℏ : ℝ) : ℂ)) * h t := funext hd_h
    have h1 : HasDerivAt h (deriv h z) z :=
      (hh_cd2.differentiable (by norm_num) z).hasDerivAt
    rw [hfun, (h1.const_mul (Complex.I * ((p / ℏ : ℝ) : ℂ))).deriv, hd_h]
    push_cast
    calc
      Complex.I * (p / ℏ : ℂ) * (Complex.I * (p / ℏ : ℂ) * h z)
          = (Complex.I ^ 2) * (p / ℏ : ℂ) ^ 2 * h z := by ring
      _ = (-((p / ℏ : ℂ) ^ 2)) * h z := by rw [Complex.I_sq]; ring
  have hmode : cylindricalMode R₀ ℏ p m =
      fun y ↦ h (y 2) * cylindricalRadialMode R₀ m (projXY y) :=
    funext (cylindricalMode_eq_mul_radial R₀ ℏ p m)
  rw [hmode, laplacian_separable_mul h (cylindricalRadialMode R₀ m) hh_cd2 hg_cd2 q,
    cylindricalMode_laplacian_2d R₀ m (projXY q), hd2_h (q 2)]
  simp only [smul_eq_mul, Complex.ofReal_pow, Complex.ofReal_div]
  ring

/-- Axial partial derivative `∂_z f(q) = Df(q)(e₂)` on `EuclideanSpace ℝ (Fin 3)`. -/
def axialDeriv (f : EuclideanSpace ℝ (Fin 3) → ℂ) (q : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  fderiv ℝ f q (EuclideanSpace.basisFun (Fin 3) ℝ 2)

theorem axialDeriv_def (f : EuclideanSpace ℝ (Fin 3) → ℂ) (q : EuclideanSpace ℝ (Fin 3)) :
    axialDeriv f q = fderiv ℝ f q (EuclideanSpace.basisFun (Fin 3) ℝ 2) := by rfl

/-- Transverse two-dimensional Laplacian `(Δ₂ f)(q)` in the `(x, y)` plane at fixed `z = q 2`. -/
def transverseLaplacian (f : EuclideanSpace ℝ (Fin 3) → ℂ) (q : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ f (WithLp.toLp 2 ![y 0, y 1, q 2]))
    (WithLp.toLp 2 ![q 0, q 1])

theorem transverseLaplacian_def (f : EuclideanSpace ℝ (Fin 3) → ℂ)
    (q : EuclideanSpace ℝ (Fin 3)) :
    transverseLaplacian f q =
      Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ f (WithLp.toLp 2 ![y 0, y 1, q 2]))
        (WithLp.toLp 2 ![q 0, q 1]) := by rfl

/-- Shifted axial momentum operator `(-i ℏ ∂_z - p₀) f` (`\label{eq_sp_Gamma}`, line 331). -/
def shiftedAxialMomentumOp (ℏ p₀ : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℂ)
    (q : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  (-Complex.I * (ℏ : ℂ)) * axialDeriv f q - (p₀ : ℂ) * f q

theorem shiftedAxialMomentumOp_def (ℏ p₀ : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℂ)
    (q : EuclideanSpace ℝ (Fin 3)) :
    shiftedAxialMomentumOp ℏ p₀ f q =
      (-Complex.I * (ℏ : ℂ)) * axialDeriv f q - (p₀ : ℂ) * f q := by rfl

private lemma axialDeriv_cylindricalMode (P : PipeMedium) (p : ℝ) (m : ℕ)
    (q : EuclideanSpace ℝ (Fin 3)) :
    axialDeriv (cylindricalMode P.R₀ P.ℏ p m) q =
      (Complex.I * ((p / P.ℏ : ℝ) : ℂ)) * cylindricalMode P.R₀ P.ℏ p m q := by
  let h : ℝ → ℂ := fun z ↦ Complex.exp (Complex.I * ((p * z / P.ℏ : ℝ) : ℂ))
  have hh_cd : ContDiff ℝ 2 h := (contDiff_axialExp P.ℏ p).of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞)
  have hg_cd : ContDiff ℝ 2 (cylindricalRadialMode P.R₀ m) :=
    (contDiff_cylindricalRadialMode P.R₀ m).of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞)
  have hmode : cylindricalMode P.R₀ P.ℏ p m =
      fun y ↦ h (y 2) * cylindricalRadialMode P.R₀ m (projXY y) :=
    funext (cylindricalMode_eq_mul_radial P.R₀ P.ℏ p m)
  have hb2 : EuclideanSpace.basisFun (Fin 3) ℝ 2 2 = 1 := by
    simp [EuclideanSpace.basisFun_apply]
  rw [axialDeriv_def, hmode, fderiv_separable_mul h (cylindricalRadialMode P.R₀ m) hh_cd hg_cd q]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    PiLp.proj_apply, projXY_basisFun_two, map_zero, mul_zero, zero_add, hb2, Complex.ofReal_one,
    mul_one, smul_eq_mul]
  dsimp only [h]
  rw [deriv_axialExp]
  ring

private lemma transverseLaplacian_cylindricalMode (P : PipeMedium) (p : ℝ) (m : ℕ)
    (q : EuclideanSpace ℝ (Fin 3)) :
    transverseLaplacian (cylindricalMode P.R₀ P.ℏ p m) q =
      (-((besselZero m / P.R₀) ^ 2) : ℂ) • cylindricalMode P.R₀ P.ℏ p m q := by
  rw [transverseLaplacian_def]
  have hslice : (fun y : EuclideanSpace ℝ (Fin 2) ↦
      cylindricalMode P.R₀ P.ℏ p m (WithLp.toLp 2 ![y 0, y 1, q 2])) =
      Complex.exp (Complex.I * ((p * q 2 / P.ℏ : ℝ) : ℂ)) •
        cylindricalRadialMode P.R₀ m := by
    ext y
    rw [cylindricalMode_eq_mul_radial]
    have hxy : projXY (WithLp.toLp 2 ![y 0, y 1, q 2]) = y := by
      ext i; fin_cases i <;> simp [projXY]
    rw [hxy]
    rfl
  have hcd : ContDiffAt ℝ 2 (cylindricalRadialMode P.R₀ m) (projXY q) :=
    ((contDiff_cylindricalRadialMode P.R₀ m).of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞)).contDiffAt
  have hxy : WithLp.toLp 2 ![q 0, q 1] = projXY q := by
    ext i; fin_cases i <;> simp [projXY]
  rw [hslice, hxy, laplacian_smul _ hcd, cylindricalMode_laplacian_2d,
    cylindricalMode_eq_mul_radial]
  simp only [smul_eq_mul]
  ring

/-- **Spatial part of the circulation spectral problem (`\label{eq_sp_Gamma}`, line 331)**:
`((-i ℏ ∂_z - p₀)² - ℏ² Δ₂) f = p_ℏ² ((κ - κ₀)² + ζ_m²) f` for
`f = cylindricalMode P.R₀ P.ℏ p m`. -/
theorem cylindricalMode_shifted_axial_op (P : PipeMedium) (m : ℕ) (p p₀ : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) :
    shiftedAxialMomentumOp P.ℏ p₀
        (shiftedAxialMomentumOp P.ℏ p₀ (cylindricalMode P.R₀ P.ℏ p m)) q -
        ((P.ℏ ^ 2 : ℝ) : ℂ) * transverseLaplacian (cylindricalMode P.R₀ P.ℏ p m) q =
      ((P.momentumScale ^ 2 *
        ((P.dimlessMomentum p - P.dimlessMomentum p₀) ^ 2 + besselZero m ^ 2) : ℝ) : ℂ) •
        cylindricalMode P.R₀ P.ℏ p m q := by
  have h1 : ∀ y : EuclideanSpace ℝ (Fin 3),
      shiftedAxialMomentumOp P.ℏ p₀ (cylindricalMode P.R₀ P.ℏ p m) y =
        ((p - p₀ : ℝ) : ℂ) * cylindricalMode P.R₀ P.ℏ p m y := fun y ↦ by
    rw [shiftedAxialMomentumOp_def, axialDeriv_cylindricalMode]
    have hℏ : (P.ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.hℏ.ne'
    push_cast
    calc
      -Complex.I * (P.ℏ : ℂ) * (Complex.I * ((p : ℂ) / (P.ℏ : ℂ)) *
          cylindricalMode P.R₀ P.ℏ p m y) - (p₀ : ℂ) * cylindricalMode P.R₀ P.ℏ p m y
          = -(Complex.I ^ 2) * ((P.ℏ : ℂ) * ((p : ℂ) / (P.ℏ : ℂ))) *
              cylindricalMode P.R₀ P.ℏ p m y - (p₀ : ℂ) * cylindricalMode P.R₀ P.ℏ p m y := by
            ring
      _ = ((p : ℂ) - (p₀ : ℂ)) * cylindricalMode P.R₀ P.ℏ p m y := by
            rw [Complex.I_sq, mul_div_cancel₀ _ hℏ]; ring
  have h2 :
      shiftedAxialMomentumOp P.ℏ p₀
          (shiftedAxialMomentumOp P.ℏ p₀ (cylindricalMode P.R₀ P.ℏ p m)) q =
        (((p - p₀) ^ 2 : ℝ) : ℂ) * cylindricalMode P.R₀ P.ℏ p m q := by
    have hfun : shiftedAxialMomentumOp P.ℏ p₀ (cylindricalMode P.R₀ P.ℏ p m) =
        ((p - p₀ : ℝ) : ℂ) • cylindricalMode P.R₀ P.ℏ p m :=
      funext fun y ↦ by simpa [smul_eq_mul] using h1 y
    have hcd : DifferentiableAt ℝ (cylindricalMode P.R₀ P.ℏ p m) q :=
      ((cylindricalMode_smooth P.R₀ P.ℏ p m).differentiable (by simp)) q
    rw [shiftedAxialMomentumOp_def, hfun, axialDeriv_def, fderiv_const_smul hcd, smul_apply,
      smul_eq_mul, ← axialDeriv_def, axialDeriv_cylindricalMode]
    have hℏ : (P.ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.hℏ.ne'
    simp only [Pi.smul_apply, smul_eq_mul]
    push_cast
    calc
      -Complex.I * (P.ℏ : ℂ) * (((p : ℂ) - (p₀ : ℂ)) *
          (Complex.I * ((p : ℂ) / (P.ℏ : ℂ)) * cylindricalMode P.R₀ P.ℏ p m q)) -
          (p₀ : ℂ) * (((p : ℂ) - (p₀ : ℂ)) * cylindricalMode P.R₀ P.ℏ p m q)
          = (-(Complex.I ^ 2) * ((P.ℏ : ℂ) * ((p : ℂ) / (P.ℏ : ℂ))) - (p₀ : ℂ)) *
              ((p : ℂ) - (p₀ : ℂ)) * cylindricalMode P.R₀ P.ℏ p m q := by ring
      _ = ((p : ℂ) - (p₀ : ℂ)) ^ 2 * cylindricalMode P.R₀ P.ℏ p m q := by
            rw [Complex.I_sq, mul_div_cancel₀ _ hℏ]; ring
  rw [h2, transverseLaplacian_cylindricalMode, PipeMedium.dimlessMomentum_def,
    PipeMedium.dimlessMomentum_def, PipeMedium.momentumScale_def]
  simp only [smul_eq_mul]
  have hR₀C : (P.R₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.hR₀.ne'
  have hℏC : (P.ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.hℏ.ne'
  push_cast
  field_simp
  ring

end CylindricalEigenmodes

/-! ### 3. Joint Spectral Problem, Real-Time Restoration, and Erratum 2 -/

section SpectralAndRestoration

/-- Pure product vector `ψ_pq ⊗ |n⟩` in the total Hilbert space
`H_pq ⊗[ℂ] Lp ℂ 2 (volume : Measure ℝ)` (`\label{space_quant}`, `\label{R_state}`). -/
def productVortexState {H_pq : Type*} [NormedAddCommGroup H_pq] [InnerProductSpace ℂ H_pq]
    (ψ_pq : H_pq) (n : ℕ) : H_pq ⊗[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  ψ_pq ⊗ₜ[ℂ] TauCeti.hermiteFunctionLp ℂ n

theorem productVortexState_def {H_pq : Type*} [NormedAddCommGroup H_pq] [InnerProductSpace ℂ H_pq]
    (ψ_pq : H_pq) (n : ℕ) :
    productVortexState ψ_pq n = ψ_pq ⊗ₜ[ℂ] TauCeti.hermiteFunctionLp ℂ n := by rfl

/-- Tensor-product inner product on pure vortex states (`\label{R_state}` orthogonality in `n`).
-/
theorem inner_productVortexState {H_pq : Type*} [NormedAddCommGroup H_pq]
    [InnerProductSpace ℂ H_pq] (ψ₁ ψ₂ : H_pq) (n₁ n₂ : ℕ) :
    ⟪productVortexState ψ₁ n₁, productVortexState ψ₂ n₂⟫_ℂ =
      ⟪ψ₁, ψ₂⟫_ℂ * if n₁ = n₂ then 1 else 0 := by
  rw [productVortexState_def, productVortexState_def, TensorProduct.inner_tmul,
    TauCeti.inner_hermiteFunctionLp]

/-- **First spectral problem (`\label{eq_sp_Gamma}`, `\label{Gamma_val}`)**: substituting
`Γ = circulationEigenvalue P sgn m n p p₀` (`sgn = ±1`) solves the printed eigenvalue equation
`p_ℏ² ((κ - κ₀)² + ζ_m²) - π² ϱ₀² Γ² Rf⁴ (1 + σ_ph² (n + 1/2))² = 0`. -/
theorem circulationEigenvalue_solves_printed_eq_sp_Gamma (P : PipeMedium) {sgn : ℝ}
    (hsgn : sgn ∈ ({-1, 1} : Set ℝ)) (m n : ℕ) (p p₀ : ℝ) :
    P.momentumScale ^ 2 *
        ((P.dimlessMomentum p - P.dimlessMomentum p₀) ^ 2 + besselZero m ^ 2) -
      Real.pi ^ 2 * P.ϱ₀ ^ 2 * circulationEigenvalue P sgn m n p p₀ ^ 2 * P.Rf ^ 4 *
        (1 + P.oscillatorCouplingSq * ((n : ℝ) + 1 / 2)) ^ 2 = 0 := by
  have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  set D : ℝ := 1 + P.oscillatorCouplingSq * ((n : ℝ) + 1 / 2)
  have hD : D ≠ 0 := by
    dsimp only [D]
    have := mul_pos P.oscillatorCouplingSq_pos (by positivity : 0 < (n : ℝ) + 1 / 2)
    linarith
  have hsq : Real.sqrt ((P.dimlessMomentum p - P.dimlessMomentum p₀) ^ 2 + besselZero m ^ 2) ^ 2 =
      (P.dimlessMomentum p - P.dimlessMomentum p₀) ^ 2 + besselZero m ^ 2 :=
    Real.sq_sqrt (by positivity)
  rw [circulationEigenvalue_def, PipeMedium.massConst_def, PipeMedium.momentumScale_def]
  change (P.ℏ / P.R₀) ^ 2 *
        ((P.dimlessMomentum p - P.dimlessMomentum p₀) ^ 2 + besselZero m ^ 2) -
      Real.pi ^ 2 * P.ϱ₀ ^ 2 *
        (sgn * (P.ℏ / (Real.pi * P.ϱ₀ * P.Rf ^ 2 * P.R₀)) *
          (Real.sqrt ((P.dimlessMomentum p - P.dimlessMomentum p₀) ^ 2 + besselZero m ^ 2) /
            D)) ^ 2 * P.Rf ^ 4 * D ^ 2 = 0
  have hR₀ : P.R₀ ≠ 0 := P.hR₀.ne'
  have hRf : P.Rf ≠ 0 := P.hRf.ne'
  have hϱ₀ : P.ϱ₀ ≠ 0 := P.hϱ₀.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp
  rw [hsgn2, hsq]
  ring

/-- Full PDE version of `\label{eq_sp_Gamma}` on `cylindricalMode P.R₀ P.ℏ p m`. -/
theorem cylindricalMode_solves_printed_eq_sp_Gamma (P : PipeMedium) {sgn : ℝ}
    (hsgn : sgn ∈ ({-1, 1} : Set ℝ)) (m n : ℕ) (p p₀ : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) :
    (shiftedAxialMomentumOp P.ℏ p₀
        (shiftedAxialMomentumOp P.ℏ p₀ (cylindricalMode P.R₀ P.ℏ p m)) q -
        ((P.ℏ ^ 2 : ℝ) : ℂ) * transverseLaplacian (cylindricalMode P.R₀ P.ℏ p m) q) -
        ((Real.pi ^ 2 * P.ϱ₀ ^ 2 * circulationEigenvalue P sgn m n p p₀ ^ 2 * P.Rf ^ 4 *
          (1 + P.oscillatorCouplingSq * ((n : ℝ) + 1 / 2)) ^ 2 : ℝ) : ℂ) •
          cylindricalMode P.R₀ P.ℏ p m q = 0 := by
  rw [cylindricalMode_shifted_axial_op]
  have heq := circulationEigenvalue_solves_printed_eq_sp_Gamma P hsgn m n p p₀
  simp only [smul_eq_mul]
  rw [← sub_mul, ← Complex.ofReal_sub, heq, Complex.ofReal_zero, zero_mul]

/-- **Second spectral problem (`\label{H_quant}`, `\label{E_eigen1}`)**: combining the `3D`
Laplacian eigenvalue from `cylindricalMode_laplacian_3d` and the oscillator eigenvalue from
`oscillatorHamiltonian_hermiteFunctionLp` produces `conditionalEnergyEigenvalue P m n p`. -/
theorem conditionalEnergyEigenvalue_from_spectral_problem (P : PipeMedium) (m n : ℕ) (p : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) :
    -((P.ℏ ^ 2 / (2 * P.μ₀) : ℝ) : ℂ) * Δ (cylindricalMode P.R₀ P.ℏ p m) q +
        ((P.ℏ * P.ω / P.timeScale * ((n : ℝ) + 1 / 2) : ℝ) : ℂ) *
          cylindricalMode P.R₀ P.ℏ p m q =
      (conditionalEnergyEigenvalue P m n p : ℂ) * cylindricalMode P.R₀ P.ℏ p m q := by
  rw [cylindricalMode_laplacian_3d P.R₀ P.ℏ p m q, conditionalEnergyEigenvalue_def,
    PipeMedium.dimlessMomentum_def, PipeMedium.momentumScale_def]
  simp only [smul_eq_mul]
  have hR₀ : (P.R₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.hR₀.ne'
  have hℏ : (P.ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.hℏ.ne'
  push_cast
  field_simp

/-- Product-space action of `H^#` on `ψ_pq ⊗ |n⟩` whenever `ψ_pq` carries the spatial kinetic
eigenvalue `-(ℏ²/(2μ₀)) Δ_3 = (p_ℏ² / (2μ₀)) (κ² + ζ_m²)` (`\label{R_state}`,
`\label{H_quant}`). -/
theorem productState_conditional_energy_action {H_pq : Type*} [NormedAddCommGroup H_pq]
    [InnerProductSpace ℂ H_pq] (P : PipeMedium) (m n : ℕ) (p : ℝ)
    (K : H_pq →ₗ[ℂ] H_pq) (ψ_pq : H_pq)
    (hK : K ψ_pq =
      ((P.momentumScale ^ 2 / (2 * P.μ₀) * (P.dimlessMomentum p ^ 2 + besselZero m ^ 2) : ℝ) :
        ℂ) • ψ_pq) :
    (K ψ_pq) ⊗ₜ[ℂ] TauCeti.hermiteFunctionLp ℂ n +
        ψ_pq ⊗ₜ[ℂ] (oscillatorHamiltonian P ⟨TauCeti.hermiteFunctionLp ℂ n,
          hermiteFunctionLp_mem_oscillatorHamiltonian_domain P n⟩) =
      (conditionalEnergyEigenvalue P m n p : ℂ) • productVortexState ψ_pq n := by
  rw [hK, oscillatorHamiltonian_hermiteFunctionLp, ← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul, ← add_smul, productVortexState_def, conditionalEnergyEigenvalue_def]
  congr 1
  push_cast
  ring

/-- Strict positivity of `|Γ_{m,n}(p)|` for `m ≥ 1` and `sgn = ±1`. -/
theorem abs_circulationEigenvalue_pos (P : PipeMedium) {sgn : ℝ}
    (hsgn : sgn ∈ ({-1, 1} : Set ℝ)) {m : ℕ} (hm : 1 ≤ m) (n : ℕ) (p p₀ : ℝ) :
    0 < |circulationEigenvalue P sgn m n p p₀| := by
  have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hrad_pos : 0 < (P.dimlessMomentum p - P.dimlessMomentum p₀) ^ 2 + besselZero m ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (besselZero_pos hm))
  have hden_pos : 0 < 1 + P.oscillatorCouplingSq * ((n : ℝ) + 1 / 2) := by
    have := mul_pos P.oscillatorCouplingSq_pos (by positivity : 0 < (n : ℝ) + 1 / 2)
    linarith
  rw [circulationEigenvalue_def, abs_mul, abs_mul, hsgn_abs, one_mul,
    abs_of_pos (div_pos P.hℏ P.massConst_pos),
    abs_of_pos (div_pos (Real.sqrt_pos.mpr hrad_pos) hden_pos)]
  exact mul_pos (div_pos P.hℏ P.massConst_pos) (div_pos (Real.sqrt_pos.mpr hrad_pos) hden_pos)

/-- Sign independence of `|Γ_{m,n}(p)|`: `|circulationEigenvalue P sgn m n p p₀| =
|circulationEigenvalue P 1 m n p p₀|` for `sgn = ±1`. -/
theorem abs_circulationEigenvalue_eq (P : PipeMedium) {sgn : ℝ}
    (hsgn : sgn ∈ ({-1, 1} : Set ℝ)) (m n : ℕ) (p p₀ : ℝ) :
    |circulationEigenvalue P sgn m n p p₀| = |circulationEigenvalue P 1 m n p p₀| := by
  have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  simp [circulationEigenvalue_def, abs_mul, hsgn_abs]

/-- Real-time restoration map `t^# ↦ t = (4 π R_n² / (t₀ |Γ_{m,n}(p)|)) t^#`
(`\label{t_real}`, line 404). -/
def conditionalTimeToPhysicalTime (P : PipeMedium) (m n : ℕ) (p p₀ tSharp : ℝ) : ℝ :=
  4 * Real.pi * P.quantizedRadiusSq n /
    (P.timeScale * |circulationEigenvalue P 1 m n p p₀|) * tSharp

theorem conditionalTimeToPhysicalTime_def (P : PipeMedium) (m n : ℕ) (p p₀ tSharp : ℝ) :
    conditionalTimeToPhysicalTime P m n p p₀ tSharp =
      4 * Real.pi * P.quantizedRadiusSq n /
        (P.timeScale * |circulationEigenvalue P 1 m n p p₀|) * tSharp := by rfl

/-- **Real-time energy restoration theorem**: for all `P`, `sgn ∈ {-1, 1}`, `m ≥ 1`, `n`, `p`,
`p₀`, restoring physical time from `t^#` produces `repairedTrueEnergy P m n p p₀` (with the exact
factor of `2` in front of `σ_ph²`). -/
theorem restored_energy_eq_repairedTrueEnergy (P : PipeMedium) {sgn : ℝ}
    (hsgn : sgn ∈ ({-1, 1} : Set ℝ)) {m : ℕ} (hm : 1 ≤ m) (n : ℕ) (p p₀ : ℝ) :
    (P.timeScale * |circulationEigenvalue P sgn m n p p₀| /
        (4 * Real.pi * P.quantizedRadiusSq n)) * conditionalEnergyEigenvalue P m n p =
      repairedTrueEnergy P m n p p₀ := by
  have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hden_pos : 0 < 1 + P.oscillatorCouplingSq * ((n : ℝ) + 1 / 2) := by
    have := mul_pos P.oscillatorCouplingSq_pos (by positivity : 0 < (n : ℝ) + 1 / 2)
    linarith
  have hsqrt_pos :
      0 < Real.sqrt ((P.dimlessMomentum p - P.dimlessMomentum p₀) ^ 2 + besselZero m ^ 2) :=
    Real.sqrt_pos.mpr
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (besselZero_pos hm)))
  have habs :
      |circulationEigenvalue P sgn m n p p₀| =
        (P.ℏ / P.massConst) *
          (Real.sqrt ((P.dimlessMomentum p - P.dimlessMomentum p₀) ^ 2 + besselZero m ^ 2) /
            (1 + P.oscillatorCouplingSq * ((n : ℝ) + 1 / 2))) := by
    rw [circulationEigenvalue_def, abs_mul, abs_mul, hsgn_abs, one_mul,
      abs_of_pos (div_pos P.hℏ P.massConst_pos),
      abs_of_pos (div_pos hsqrt_pos hden_pos)]
  rw [habs, PipeMedium.quantizedRadiusSq_def, conditionalEnergyEigenvalue_def,
    repairedTrueEnergy_def, repairedDimensionlessEnergy_def, PipeMedium.quantumEnergyScale_def,
    PipeMedium.oscillatorCouplingSq_def, PipeMedium.energyScale_def, PipeMedium.timeScale_def,
    PipeMedium.momentumScale_def]
  have hR₀ : P.R₀ ≠ 0 := P.hR₀.ne'
  have hRf : P.Rf ≠ 0 := P.hRf.ne'
  have hv₀ : P.v₀ ≠ 0 := P.hv₀.ne'
  have hμ₀ : P.μ₀ ≠ 0 := P.hμ₀.ne'
  have hℏ : P.ℏ ≠ 0 := P.hℏ.ne'
  have hM₀ : P.massConst ≠ 0 := P.massConst_pos.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hden :
      1 + P.ℏ / (P.μ₀ * P.v₀ ^ 2 * (2 * P.R₀ / P.v₀)) * ((n : ℝ) + 1 / 2) ≠ 0 := by
    rw [← PipeMedium.timeScale_def, ← PipeMedium.energyScale_def,
      ← PipeMedium.oscillatorCouplingSq_def]
    exact hden_pos.ne'
  field_simp
  ring

/-- Action-angle invariance `E^#_{m,n}(p) t^# = E_{m,n}(p) t` (line 415). -/
theorem energy_time_phase_invariance (P : PipeMedium) {m : ℕ} (hm : 1 ≤ m) (n : ℕ)
    (p p₀ tSharp : ℝ) :
    conditionalEnergyEigenvalue P m n p * tSharp =
      repairedTrueEnergy P m n p p₀ * conditionalTimeToPhysicalTime P m n p p₀ tSharp := by
  have hsgn : (1 : ℝ) ∈ ({-1, 1} : Set ℝ) := by simp
  have hrest := restored_energy_eq_repairedTrueEnergy P hsgn hm n p p₀
  have hΓ : 0 < |circulationEigenvalue P 1 m n p p₀| :=
    abs_circulationEigenvalue_pos P hsgn hm n p p₀
  rw [← hrest, conditionalTimeToPhysicalTime_def]
  set A : ℝ := P.timeScale * |circulationEigenvalue P 1 m n p p₀|
  set B : ℝ := 4 * Real.pi * P.quantizedRadiusSq n
  have hA : A ≠ 0 := (mul_pos P.timeScale_pos hΓ).ne'
  have hB : B ≠ 0 :=
    (mul_pos (mul_pos (by norm_num) Real.pi_pos) (P.quantizedRadiusSq_pos n)).ne'
  field_simp

/-- Equivalence of unitary evolution phases (`\label{t_ev1}` = `\label{t_ev2}`, lines 396 &
420). -/
theorem unitary_time_evolution_phase_eq (P : PipeMedium) {m : ℕ} (hm : 1 ≤ m) (n : ℕ)
    (p p₀ tSharp : ℝ) :
    Complex.exp (Complex.I * ((conditionalEnergyEigenvalue P m n p * tSharp / P.ℏ : ℝ) : ℂ)) =
      Complex.exp
        (Complex.I *
          ((repairedTrueEnergy P m n p p₀ *
            conditionalTimeToPhysicalTime P m n p p₀ tSharp / P.ℏ : ℝ) : ℂ)) := by
  rw [energy_time_phase_invariance P hm n p p₀ tSharp]

/-- **Erratum 2 (Part A — operator discrepancy at `\label{eq_sp_Gamma}`, line 331)**: on
`𝓢(ℝ, ℝ)`, `χ̂² + ϖ̂²` acts on `|n⟩` as `2 σ_ph² (n + 1/2) • |n⟩`, which strictly differs from the
printed factor `σ_ph² (n + 1/2) • |n⟩` whenever `σ_ph ≠ 0`. -/
theorem erratum_oscillator_factor_two_discrepancy {σph : ℝ} (hσ : σph ≠ 0) (n : ℕ) :
    (quantizedChiCLM σph ^ 2 - quantizedVarpiAuxCLM σph ^ 2) (TauCeti.hermiteSchwartzMap n) =
        (2 * σph ^ 2 * ((n : ℝ) + 1 / 2)) • TauCeti.hermiteSchwartzMap n ∧
      (quantizedChiCLM σph ^ 2 - quantizedVarpiAuxCLM σph ^ 2) (TauCeti.hermiteSchwartzMap n) ≠
        (σph ^ 2 * ((n : ℝ) + 1 / 2)) • TauCeti.hermiteSchwartzMap n := by
  have heq := quantizedChiCLM_sq_sub_quantizedVarpiAuxCLM_sq_apply_hermiteSchwartzMap σph n
  refine ⟨heq, ?_⟩
  rw [heq]
  intro hbad
  have hzero : (σph ^ 2 * ((n : ℝ) + 1 / 2)) • TauCeti.hermiteSchwartzMap n = 0 := by
    have hsub := sub_eq_zero.mpr hbad
    rwa [← sub_smul,
      show 2 * σph ^ 2 * ((n : ℝ) + 1 / 2) - σph ^ 2 * ((n : ℝ) + 1 / 2) =
        σph ^ 2 * ((n : ℝ) + 1 / 2) by ring] at hsub
  have hc_pos : 0 < σph ^ 2 * ((n : ℝ) + 1 / 2) :=
    mul_pos (sq_pos_of_ne_zero hσ) (by positivity)
  have hsmul := (smul_eq_zero.mp hzero).resolve_left hc_pos.ne'
  have hx : ∀ x : ℝ, TauCeti.hermiteFunction n x = 0 := fun x ↦ by
    have hx' := congrArg (fun f : 𝓢(ℝ, ℝ) ↦ f x) hsmul
    simpa using hx'
  have hint := TauCeti.integral_hermiteFunction_mul_hermiteFunction n n
  simp [hx] at hint

/-- Exact algebraic gap between `repairedTrueEnergy` and printed `trueEnergy`
(`\label{E_dim_less}`, line 462). -/
theorem repairedTrueEnergy_sub_trueEnergy (P : PipeMedium) (m n : ℕ) (p p₀ : ℝ) :
    repairedTrueEnergy P m n p p₀ - trueEnergy P m n p p₀ =
      P.quantumEnergyScale *
        (Real.sqrt ((P.dimlessMomentum p - P.dimlessMomentum p₀) ^ 2 + besselZero m ^ 2) /
          (1 + P.oscillatorCouplingSq * ((n : ℝ) + 1 / 2)) ^ 2 *
          (P.oscillatorCouplingSq * (P.dimlessMomentum p ^ 2 + besselZero m ^ 2))) := by
  rw [repairedTrueEnergy_def, trueEnergy_def, repairedDimensionlessEnergy_def,
    dimensionlessEnergy_def]
  ring

/-- Strict positivity of the factor-of-2 discrepancy `repairedTrueEnergy - trueEnergy` for all
parameters with `m ≥ 1`. -/
theorem repairedTrueEnergy_sub_trueEnergy_pos (P : PipeMedium) {m : ℕ} (hm : 1 ≤ m) (n : ℕ)
    (p p₀ : ℝ) :
    0 < repairedTrueEnergy P m n p p₀ - trueEnergy P m n p p₀ := by
  rw [repairedTrueEnergy_sub_trueEnergy]
  have hz : 0 < besselZero m ^ 2 := sq_pos_of_pos (besselZero_pos hm)
  have hsqrt :
      0 < Real.sqrt ((P.dimlessMomentum p - P.dimlessMomentum p₀) ^ 2 + besselZero m ^ 2) :=
    Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) hz)
  have hden : 0 < (1 + P.oscillatorCouplingSq * ((n : ℝ) + 1 / 2)) ^ 2 := by
    have := mul_pos P.oscillatorCouplingSq_pos (by positivity : 0 < (n : ℝ) + 1 / 2)
    positivity
  have h2 : 0 < P.oscillatorCouplingSq * (P.dimlessMomentum p ^ 2 + besselZero m ^ 2) :=
    mul_pos P.oscillatorCouplingSq_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) hz)
  exact mul_pos P.quantumEnergyScale_pos (mul_pos (div_pos hsqrt hden) h2)

/-- **Erratum 2 (Part B — spectrum discrepancy at `\label{E_dim_less}`, line 462)**:
`repairedTrueEnergy - trueEnergy > 0` for all `P` and `m ≥ 1`, and on `sampleMedium` at
`m = 1, n = 0, p = 0, p₀ = 0`, the restored spectrum `(t₀ |Γ_{1,0}(0)| / (4 π R_0²)) E^#_{1,0}(0)`
strictly differs from `trueEnergy sampleMedium 1 0 0 0`. -/
theorem erratum_trueEnergy_factor_two_counterexample (P : PipeMedium) {m : ℕ} (hm : 1 ≤ m)
    (n : ℕ) (p p₀ : ℝ) :
    0 < repairedTrueEnergy P m n p p₀ - trueEnergy P m n p p₀ ∧
      (sampleMedium.timeScale * |circulationEigenvalue sampleMedium 1 1 0 0 0| /
          (4 * Real.pi * sampleMedium.quantizedRadiusSq 0)) *
          conditionalEnergyEigenvalue sampleMedium 1 0 0 ≠
        trueEnergy sampleMedium 1 0 0 0 := by
  refine ⟨repairedTrueEnergy_sub_trueEnergy_pos P hm n p p₀, ?_⟩
  have hrest := restored_energy_eq_repairedTrueEnergy sampleMedium
    (by simp : (1 : ℝ) ∈ ({-1, 1} : Set ℝ)) (by norm_num : 1 ≤ 1) 0 0 0
  rw [hrest]
  exact (sub_pos.mp (repairedTrueEnergy_sub_trueEnergy_pos sampleMedium
    (by norm_num : 1 ≤ 1) 0 0 0)).ne'

end SpectralAndRestoration

/-! ### 4. Marchenko–Parshin Positivity at Zero Momentum and Zero Flow -/

section MarchenkoParshin

/-- Strict positivity of the printed energy spectrum `trueEnergy` for every `m ≥ 1`. -/
theorem trueEnergy_pos (P : PipeMedium) {m : ℕ} (hm : 1 ≤ m) (n : ℕ) (p p₀ : ℝ) :
    0 < trueEnergy P m n p p₀ := by
  rw [trueEnergy_def, dimensionlessEnergy_def]
  have hz : 0 < besselZero m ^ 2 := sq_pos_of_pos (besselZero_pos hm)
  have hsqrt :
      0 < Real.sqrt ((P.dimlessMomentum p - P.dimlessMomentum p₀) ^ 2 + besselZero m ^ 2) :=
    Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) hz)
  have hden : 0 < (1 + P.oscillatorCouplingSq * ((n : ℝ) + 1 / 2)) ^ 2 := by
    have := mul_pos P.oscillatorCouplingSq_pos (by positivity : 0 < (n : ℝ) + 1 / 2)
    positivity
  have hbr :
      0 < P.ω * ((n : ℝ) + 1 / 2) +
        P.oscillatorCouplingSq * (P.dimlessMomentum p ^ 2 + besselZero m ^ 2) := by
    have h1 : 0 < P.ω * ((n : ℝ) + 1 / 2) := mul_pos P.hω (by positivity)
    have h2 : 0 < P.oscillatorCouplingSq * (P.dimlessMomentum p ^ 2 + besselZero m ^ 2) :=
      mul_pos P.oscillatorCouplingSq_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) hz)
    linarith
  exact mul_pos P.quantumEnergyScale_pos (mul_pos (div_pos hsqrt hden) hbr)

/-- Strict positivity of the repaired energy spectrum `repairedTrueEnergy` for every `m ≥ 1`. -/
theorem repairedTrueEnergy_pos (P : PipeMedium) {m : ℕ} (hm : 1 ≤ m) (n : ℕ) (p p₀ : ℝ) :
    0 < repairedTrueEnergy P m n p p₀ :=
  (trueEnergy_pos P hm n p p₀).trans
    (sub_pos.mp (repairedTrueEnergy_sub_trueEnergy_pos P hm n p p₀))

/-- **Marchenko–Parshin positivity (`Talalov_14_June_26.tex`, lines 470–471)**: at `p = 0` and
`p₀ = 0`, the printed energy gap `trueEnergy P m n 0 0` is strictly positive and finite. -/
theorem trueEnergy_zero_pos (P : PipeMedium) {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    0 < trueEnergy P m n 0 0 :=
  trueEnergy_pos P hm n 0 0

/-- **Marchenko–Parshin positivity (repaired spectrum)**: at `p = 0` and `p₀ = 0`,
`repairedTrueEnergy P m n 0 0` is strictly positive and finite. -/
theorem repairedTrueEnergy_zero_pos (P : PipeMedium) {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    0 < repairedTrueEnergy P m n 0 0 :=
  repairedTrueEnergy_pos P hm n 0 0

end MarchenkoParshin

end Papers.arxiv_2606_15803
