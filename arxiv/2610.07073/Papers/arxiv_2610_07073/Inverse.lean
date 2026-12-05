module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. V. Kaptsov, "Inverse construction of
   exact atmospheric models and the 3.7--4.4\,mHz acoustic resonances", arXiv:2610.07073 (v1),
   https://arxiv.org/abs/2610.07073v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2610_07073/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2610_07073.Formulation

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Explicit Atmospheric Reconstruction from the Klein–Gordon Potential

Formalizes Section 3 of O. V. Kaptsov, *"Inverse construction of exact
atmospheric models and the 3.7--4.4\,mHz acoustic resonances"* (`arXiv:2610.07073v1`):

1. **Theorem 3.1(i)**: given a continuous potential
   `Q` on an open interval `I`, a positive `C^2` zero-energy solution `\ddot{\psi} = Q \psi`,
   and an integration constant `C` such that
   `c(\tau) = (C + \gamma g \int_\tau^{\tau_*} \psi^2\,d\tau') / \psi(\tau)^2 > 0`,
   the reconstructed profile `c` is `C^2(I)`, `z(\tau) = \int_{\tau_0}^\tau c\,d\tau'` is
   strictly increasing onto an open interval `J`, the travel-time potential of `c` equals `Q`,
   and `w = u / \psi` solves the vertical wave equation for every solution
   `u` of the Klein–Gordon equation.
2. **Theorem 3.1(ii)** (`thm_inverse_converse`): conversely, for every `C^2` atmosphere
   `c > 0` on `I`, `\psi(\tau) = \exp(-\frac12 \int_{\tau_*}^\tau a\,d\tau')` is positive,
   solves `\ddot{\psi} = Q \psi`, and recovers `c` via `\label{eq:inverse}` with
   `C = c(\tau_*) \psi(\tau_*)^2`.
3. **Theorem 3.1(iii)** (`reconstructSoundSpeed_scale`, `isZeroEnergySolSubmodule`,
   `isPosZeroEnergySolOn_convexCone`, `reconstructSoundSpeed_eq_iff_scale`): scaling invariance
   `(\psi, C) \mapsto (A \psi, A^2 C)`, linear and convex-cone structure of zero-energy
   solutions, and bijective parameterization modulo positive scaling.
4. **Remark 3.2**: explicit `Q = 0` profiles (`\psi = 1` and `\psi(\tau) = \tau`),
   atmosphere dependence on `C`, and existence/convexity of positive zero-energy solutions
   whenever `Q \ge 0`.

## Main declarations

* `Papers.arxiv_2610_07073.reconstructSoundSpeed`,
  `Papers.arxiv_2610_07073.reconstructHeight`,
  `Papers.arxiv_2610_07073.isZeroEnergySolOn`,
  `Papers.arxiv_2610_07073.isPosZeroEnergySolOn`,
  `Papers.arxiv_2610_07073.isAtmosphereSoundSpeedOn`,
  `Papers.arxiv_2610_07073.forwardGaugeFactor`.
* `Papers.arxiv_2610_07073.reconstructSoundSpeed_isAtmosphere`,
  `Papers.arxiv_2610_07073.reconstructHeight_strictMono_open_interval`,
  `Papers.arxiv_2610_07073.travelTimePotential_reconstructSoundSpeed`,
  `Papers.arxiv_2610_07073.reconstruct_wave_of_kleinGordon`,
  `Papers.arxiv_2610_07073.thm_inverse_converse`,
  `Papers.arxiv_2610_07073.reconstructSoundSpeed_scale`,
  `Papers.arxiv_2610_07073.isZeroEnergySolSubmodule`,
  `Papers.arxiv_2610_07073.isPosZeroEnergySolOn_convexCone`,
  `Papers.arxiv_2610_07073.reconstructSoundSpeed_eq_iff_scale`.
* `Papers.arxiv_2610_07073.remark_zero_potential_const`,
  `Papers.arxiv_2610_07073.remark_zero_potential_linear`,
  `Papers.arxiv_2610_07073.remark_const_change_atmosphere`,
  `Papers.arxiv_2610_07073.remark_nonneg_potential_pos_sol`.

## Source correspondence

* `resonances.tex`, `\label{sec:inverse}`:
  - `\label{eq:inverse}` and `\label{thm:inverse}` (i):
    `reconstructSoundSpeed`, `reconstructHeight`, `reconstructSoundSpeed_isAtmosphere`,
    `reconstructHeight_strictMono_open_interval`, `travelTimePotential_reconstructSoundSpeed`,
    `reconstruct_wave_of_kleinGordon`.
  - `\label{thm:inverse}` (ii): `forwardGaugeFactor`, `thm_inverse_converse`.
  - `\label{thm:inverse}` (iii): `reconstructSoundSpeed_scale`, `isZeroEnergySolSubmodule`,
    `isPosZeroEnergySolOn_convexCone`, `reconstructSoundSpeed_eq_iff_scale`.
  - Remark 3.2: `remark_zero_potential_const`, `remark_zero_potential_linear`,
    `remark_const_change_atmosphere`, `remark_nonneg_potential_pos_sol`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace Papers.arxiv_2610_07073

/-! ### 1. Definitions for the Inverse Construction -/

/-- Explicit sound-speed profile reconstructed by quadrature:
`c(\tau) = (C + \gamma g \int_\tau^{\tau_*} \psi(\tau')^2\,d\tau') / \psi(\tau)^2`. -/
noncomputable def reconstructSoundSpeed (γ g : ℝ) (ψ : ℝ → ℝ) (τStar C τ : ℝ) : ℝ :=
  (C + γ * g * ∫ τ' in τ..τStar, (ψ τ') ^ 2) / (ψ τ) ^ 2

/-- Definitional formula for `reconstructSoundSpeed`. -/
theorem reconstructSoundSpeed_def (γ g : ℝ) (ψ : ℝ → ℝ) (τStar C τ : ℝ) :
    reconstructSoundSpeed γ g ψ τStar C τ =
      (C + γ * g * ∫ τ' in τ..τStar, (ψ τ') ^ 2) / (ψ τ) ^ 2 := rfl

/-- Height coordinate `z(\tau) = \int_{\tau_0}^\tau c(\tau')\,d\tau'` induced by a
travel-time sound-speed profile `c`. -/
noncomputable def reconstructHeight (c : ℝ → ℝ) (τ₀ τ : ℝ) : ℝ :=
  ∫ τ' in τ₀..τ, c τ'

/-- Definitional formula for `reconstructHeight`. -/
theorem reconstructHeight_def (c : ℝ → ℝ) (τ₀ τ : ℝ) :
    reconstructHeight c τ₀ τ = ∫ τ' in τ₀..τ, c τ' := rfl

/-- `ψ` is a `C^2` zero-energy solution of `\ddot{\psi} = Q \psi` on `I`. -/
def isZeroEnergySolOn (Q ψ : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ContDiffOn ℝ 2 ψ I ∧ ∀ τ ∈ I, deriv (deriv ψ) τ = Q τ * ψ τ

/-- `ψ` is a positive `C^2` zero-energy solution of `\ddot{\psi} = Q \psi` on `I`. -/
def isPosZeroEnergySolOn (Q ψ : ℝ → ℝ) (I : Set ℝ) : Prop :=
  isZeroEnergySolOn Q ψ I ∧ ∀ τ ∈ I, 0 < ψ τ

/-- `c` is a positive `C^2` sound-speed profile on `I`. -/
def isAtmosphereSoundSpeedOn (c : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ContDiffOn ℝ 2 c I ∧ ∀ τ ∈ I, 0 < c τ

/-- Forward gauge factor `\psi(\tau) = \exp(-\frac12 \int_{\tau_*}^\tau a(\tau')\,d\tau')`
associating a positive zero-energy solution to an atmosphere `c`. -/
noncomputable def forwardGaugeFactor (γ g : ℝ) (c : ℝ → ℝ) (τStar τ : ℝ) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * ∫ τ' in τStar..τ, travelTimeCoeff γ g c τ')

/-- Definitional formula for `forwardGaugeFactor`. -/
theorem forwardGaugeFactor_def (γ g : ℝ) (c : ℝ → ℝ) (τStar τ : ℝ) :
    forwardGaugeFactor γ g c τStar τ =
      Real.exp (-(1 / 2 : ℝ) * ∫ τ' in τStar..τ, travelTimeCoeff γ g c τ') := rfl

/-! ### 2. Interval-Integral Calculus Helpers -/

private lemma contDiffAt_deriv_of_two {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    ContDiffAt ℝ 1 (deriv f) x :=
  hf.derivWithin (m := 1) (by norm_num)

private lemma continuousOn_deriv_of_two {f : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hf : ContDiffOn ℝ 2 f I) : ContinuousOn (deriv f) I := fun _ hx ↦
  (contDiffAt_deriv_of_two (hf.contDiffAt (hI.mem_nhds hx))).continuousAt.continuousWithinAt

private lemma hasDerivAt_sq_pointwise {f : ℝ → ℝ} {f' : ℝ} (x : ℝ) (hf : HasDerivAt f f' x) :
    HasDerivAt (fun s ↦ (f s) ^ 2) (2 * f x * f') x := by
  have hmul : HasDerivAt (fun s ↦ f s * f s) (2 * f x * f') x :=
    (hf.fun_mul hf).congr_deriv (by ring)
  simpa only [sq] using hmul

private lemma hasDerivAt_integral_right_on_open {f : ℝ → ℝ} {I : Set ℝ} {a b : ℝ}
    (hI : IsOpen I) (hIconn : I.OrdConnected) (hf : ContinuousOn f I)
    (ha : a ∈ I) (hb : b ∈ I) :
    HasDerivAt (fun x ↦ ∫ t in a..x, f t) (f b) b := by
  have hsub : [[a, b]] ⊆ I := hIconn.uIcc_subset ha hb
  have hint : IntervalIntegrable f volume a b := (hf.mono hsub).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter f (𝓝 b) volume :=
    hf.stronglyMeasurableAtFilter hI b hb
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas (hf.continuousAt (hI.mem_nhds hb))

private lemma hasDerivAt_integral_left_on_open {f : ℝ → ℝ} {I : Set ℝ} {a b : ℝ}
    (hI : IsOpen I) (hIconn : I.OrdConnected) (hf : ContinuousOn f I)
    (ha : a ∈ I) (hb : b ∈ I) :
    HasDerivAt (fun x ↦ ∫ t in x..b, f t) (-f a) a := by
  have hsymm : (fun x ↦ ∫ t in x..b, f t) = fun x ↦ -(∫ t in b..x, f t) := by
    ext x; exact intervalIntegral.integral_symm b x
  rw [hsymm]
  exact (hasDerivAt_integral_right_on_open hI hIconn hf hb ha).neg

private lemma contDiffOn_of_hasDerivAt_on_open (k : ℕ) {F f : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hF : ∀ x ∈ I, HasDerivAt F (f x) x) (hf : ContDiffOn ℝ k f I) :
    ContDiffOn ℝ (k + 1 : ℕ) F I := by
  rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen hI]
  exact ⟨fun x hx ↦ (hF x hx).differentiableAt.differentiableWithinAt,
    fun h ↦ absurd h (by simp), hf.congr fun x hx ↦ (hF x hx).deriv⟩

private lemma contDiffOn_integral_right {f : ℝ → ℝ} {I : Set ℝ} {a : ℝ} (k : ℕ)
    (hI : IsOpen I) (hIconn : I.OrdConnected) (hf : ContDiffOn ℝ k f I) (ha : a ∈ I) :
    ContDiffOn ℝ (k + 1 : ℕ) (fun x ↦ ∫ t in a..x, f t) I :=
  contDiffOn_of_hasDerivAt_on_open k hI
    (fun _ hx ↦ hasDerivAt_integral_right_on_open hI hIconn (hf.continuousOn) ha hx) hf

/-! ### 3. Theorem 3.1(i): Reconstruction of Atmosphere and Wave Solution -/

/-- **Theorem 3.1(i), smoothness and positivity**: for a positive `C^2` zero-energy solution `ψ`
on an open interval `I`, if `c(τ) = reconstructSoundSpeed γ g ψ τStar C τ > 0` on `I`, then
`c ∈ C^2(I)` (`isAtmosphereSoundSpeedOn c I`). -/
theorem reconstructSoundSpeed_isAtmosphere {γ g : ℝ} {Q ψ : ℝ → ℝ} {I : Set ℝ}
    {τStar C : ℝ} (hI : IsOpen I) (hIconn : I.OrdConnected)
    (hψ : isPosZeroEnergySolOn Q ψ I) (hτStar : τStar ∈ I)
    (hc_pos : ∀ τ ∈ I, 0 < reconstructSoundSpeed γ g ψ τStar C τ) :
    isAtmosphereSoundSpeedOn (reconstructSoundSpeed γ g ψ τStar C) I := by
  refine ⟨?_, hc_pos⟩
  have hψ_cd : ContDiffOn ℝ 2 ψ I := hψ.1.1
  have hψsq_cd : ContDiffOn ℝ 2 (fun τ ↦ (ψ τ) ^ 2) I := hψ_cd.pow 2
  have hint_symm : (fun τ ↦ ∫ τ' in τ..τStar, (ψ τ') ^ 2) =
      fun τ ↦ -(∫ τ' in τStar..τ, (ψ τ') ^ 2) := by
    ext τ; exact intervalIntegral.integral_symm τStar τ
  have hint_cd : ContDiffOn ℝ 2 (fun τ ↦ ∫ τ' in τ..τStar, (ψ τ') ^ 2) I := by
    rw [hint_symm]
    exact ((contDiffOn_integral_right 2 hI hIconn hψsq_cd hτStar).of_le
      (by exact_mod_cast (by omega : 2 ≤ 3))).neg
  have hnum_cd : ContDiffOn ℝ 2 (fun τ ↦ C + γ * g * ∫ τ' in τ..τStar, (ψ τ') ^ 2) I :=
    contDiffOn_const.add (contDiffOn_const.mul hint_cd)
  exact hnum_cd.div hψsq_cd fun τ hτ ↦ pow_ne_zero 2 (hψ.2 τ hτ).ne'

/-- **Theorem 3.1(i), height map**: `z(τ) = ∫_{τ₀}^τ c(τ') dτ'` has derivative `c(τ) > 0`,
is `C^3` and strictly increasing on `I`, and maps `I` onto an open interval `J = z '' I`. -/
theorem reconstructHeight_strictMono_open_interval {c : ℝ → ℝ} {I : Set ℝ} {τ₀ : ℝ}
    (hI : IsOpen I) (hIconn : I.OrdConnected)
    (hc : isAtmosphereSoundSpeedOn c I) (hτ₀ : τ₀ ∈ I) :
    (∀ τ ∈ I, HasDerivAt (reconstructHeight c τ₀) (c τ) τ) ∧
      ContDiffOn ℝ 3 (reconstructHeight c τ₀) I ∧
      StrictMonoOn (reconstructHeight c τ₀) I ∧
      IsOpen (reconstructHeight c τ₀ '' I) ∧
      (reconstructHeight c τ₀ '' I).OrdConnected := by
  have hderiv : ∀ τ ∈ I, HasDerivAt (reconstructHeight c τ₀) (c τ) τ := fun τ hτ ↦
    hasDerivAt_integral_right_on_open hI hIconn hc.1.continuousOn hτ₀ hτ
  have hcd3 : ContDiffOn ℝ 3 (reconstructHeight c τ₀) I :=
    contDiffOn_integral_right 2 hI hIconn hc.1 hτ₀
  have hmono : StrictMonoOn (reconstructHeight c τ₀) I :=
    strictMonoOn_of_hasDerivWithinAt_pos hIconn.convex
      (hcd3.continuousOn) (fun τ hτ ↦ (hderiv τ (interior_subset hτ)).hasDerivWithinAt)
      (fun τ hτ ↦ hc.2 τ (interior_subset hτ))
  have hopen : IsOpen (reconstructHeight c τ₀ '' I) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨τ, hτ, rfl⟩
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hI τ hτ
    have ha_I : τ - δ / 2 ∈ I := hball (by
      rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos hδ_pos)]; linarith)
    have hb_I : τ + δ / 2 ∈ I := hball (by
      rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos hδ_pos)]; linarith)
    have hab : τ - δ / 2 ≤ τ + δ / 2 := by linarith
    have hlt_a : reconstructHeight c τ₀ (τ - δ / 2) < reconstructHeight c τ₀ τ :=
      hmono ha_I hτ (by linarith)
    have hlt_b : reconstructHeight c τ₀ τ < reconstructHeight c τ₀ (τ + δ / 2) :=
      hmono hτ hb_I (by linarith)
    refine Filter.mem_of_superset (Ioo_mem_nhds hlt_a hlt_b) fun y hy ↦ ?_
    have hsub : Icc (τ - δ / 2) (τ + δ / 2) ⊆ I := by
      have := hIconn.uIcc_subset ha_I hb_I; rwa [uIcc_of_le hab] at this
    obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc hab (hcd3.continuousOn.mono hsub)
      ⟨hy.1.le, hy.2.le⟩
    exact ⟨s, hsub hs_mem, hs_eq⟩
  have hconn : (reconstructHeight c τ₀ '' I).OrdConnected :=
    (hIconn.isPreconnected.image (reconstructHeight c τ₀) hcd3.continuousOn).ordConnected
  exact ⟨hderiv, hcd3, hmono, hopen, hconn⟩

/-- **Theorem 3.1(i), potential identity**: the travel-time potential of the
reconstructed atmosphere `c = reconstructSoundSpeed γ g ψ τStar C` equals `Q` on `I`. -/
theorem travelTimePotential_reconstructSoundSpeed {γ g : ℝ} {Q ψ : ℝ → ℝ} {I : Set ℝ}
    {τStar C : ℝ} (hI : IsOpen I) (hIconn : I.OrdConnected)
    (hψ : isPosZeroEnergySolOn Q ψ I) (hτStar : τStar ∈ I)
    (hc_pos : ∀ τ ∈ I, 0 < reconstructSoundSpeed γ g ψ τStar C τ)
    {τ : ℝ} (hτ : τ ∈ I) :
    travelTimePotential γ g (reconstructSoundSpeed γ g ψ τStar C) τ = Q τ := by
  set c := reconstructSoundSpeed γ g ψ τStar C
  have hc_atm := reconstructSoundSpeed_isAtmosphere hI hIconn hψ hτStar hc_pos
  have hIN : I ∈ 𝓝 τ := hI.mem_nhds hτ
  have hψ_at : ContDiffAt ℝ 2 ψ τ := hψ.1.1.contDiffAt hIN
  have hψ_diff : DifferentiableAt ℝ ψ τ := hψ_at.differentiableAt (by simp)
  have hψ'_diff : DifferentiableAt ℝ (deriv ψ) τ :=
    (contDiffAt_deriv_of_two hψ_at).differentiableAt (by simp)
  have ha_eq : ∀ s ∈ I, travelTimeCoeff γ g c s = -2 * deriv ψ s / ψ s := by
    intro s hs
    have hINs : I ∈ 𝓝 s := hI.mem_nhds hs
    have hψs_diff : DifferentiableAt ℝ ψ s := (hψ.1.1.contDiffAt hINs).differentiableAt (by simp)
    have hcs_diff : DifferentiableAt ℝ c s := (hc_atm.1.contDiffAt hINs).differentiableAt (by simp)
    have hprod_evs : (fun r ↦ c r * (ψ r) ^ 2) =ᶠ[𝓝 s]
        fun r ↦ C + γ * g * ∫ τ' in r..τStar, (ψ τ') ^ 2 := by
      filter_upwards [hINs] with r hr
      simp [c, reconstructSoundSpeed_def, div_mul_cancel₀ _ (pow_ne_zero 2 (hψ.2 r hr).ne')]
    have hLHSs : HasDerivAt (fun r ↦ c r * (ψ r) ^ 2)
        (deriv c s * (ψ s) ^ 2 + c s * (2 * ψ s * deriv ψ s)) s :=
      (hcs_diff.hasDerivAt.fun_mul (hasDerivAt_sq_pointwise s hψs_diff.hasDerivAt)).congr_deriv
        (by ring)
    have hRHSs : HasDerivAt (fun r ↦ C + γ * g * ∫ τ' in r..τStar, (ψ τ') ^ 2)
        (-(γ * g * (ψ s) ^ 2)) s := by
      have hint_d : HasDerivAt (fun r ↦ ∫ τ' in r..τStar, (ψ τ') ^ 2) (-((ψ s) ^ 2)) s := by
        simpa only [Pi.pow_apply] using hasDerivAt_integral_left_on_open hI hIconn
          (fun x hx ↦ (hψ.1.1.continuousOn x hx).pow 2) hs hτStar
      exact ((hint_d.const_mul (γ * g)).const_add C).congr_deriv (by ring)
    have heqs := hprod_evs.deriv_eq
    rw [hLHSs.deriv, hRHSs.deriv] at heqs
    have hcs_ne : c s ≠ 0 := (hc_atm.2 s hs).ne'
    have hψs_ne : ψ s ≠ 0 := (hψ.2 s hs).ne'
    rw [travelTimeCoeff_def]
    field_simp [hcs_ne, hψs_ne]
    apply mul_left_cancel₀ hψs_ne; linarith
  have ha_ev : travelTimeCoeff γ g c =ᶠ[𝓝 τ] fun s ↦ -2 * deriv ψ s / ψ s := by
    filter_upwards [hIN] with s hs using ha_eq s hs
  have hψ_ne : ψ τ ≠ 0 := (hψ.2 τ hτ).ne'
  have ha_deriv : deriv (travelTimeCoeff γ g c) τ =
      (-2 * deriv (deriv ψ) τ * ψ τ - (-2 * deriv ψ τ) * deriv ψ τ) / (ψ τ) ^ 2 := by
    rw [ha_ev.deriv_eq]
    have hnum : HasDerivAt (fun s ↦ -2 * deriv ψ s) (-2 * deriv (deriv ψ) τ) τ :=
      hψ'_diff.hasDerivAt.const_mul (-2)
    exact (hnum.fun_div hψ_diff.hasDerivAt hψ_ne).deriv
  rw [travelTimePotential_def, ha_eq τ hτ, ha_deriv, hψ.1.2 τ hτ]
  field_simp [hψ_ne]; ring

/-- **Theorem 3.1(i), wave-equation correspondence**: if `u` solves the Klein–Gordon equation
`kleinGordonResidual Q u τ t = 0` on `I`, then `w(z(τ), t) = u(τ, t) / ψ(τ)` solves the
vertical acoustic–gravity wave equation in height coordinates `z`. -/
theorem reconstruct_wave_of_kleinGordon {γ g τStar C : ℝ} {Q ψ z τ_z : ℝ → ℝ}
    {u w : ℝ → ℝ → ℝ} {I : Set ℝ} {t : ℝ}
    (hI : IsOpen I) (hIconn : I.OrdConnected)
    (hψ : isPosZeroEnergySolOn Q ψ I) (hτStar : τStar ∈ I)
    (hc_pos : ∀ τ ∈ I, 0 < reconstructSoundSpeed γ g ψ τStar C τ)
    (hz_deriv : ∀ τ ∈ I, HasDerivAt z (reconstructSoundSpeed γ g ψ τStar C τ) τ)
    (hτ_left : ∀ τ ∈ I, τ_z (z τ) = τ)
    (hw_space : ∀ τ ∈ I, ContDiffAt ℝ 2 (fun ζ ↦ w ζ t) (z τ))
    (hu_space : ContDiffOn ℝ 2 (fun τ' ↦ u τ' t) I)
    (hw_gauge : ∀ τ ∈ I, ∀ t' : ℝ, w (z τ) t' = u τ t' / ψ τ)
    (hu_kg : ∀ τ ∈ I, kleinGordonResidual Q u τ t = 0)
    {τ : ℝ} (hτ : τ ∈ I) :
    verticalWaveResidual γ g (reconstructSoundSpeed γ g ψ τStar C ∘ τ_z) w (z τ) t = 0 := by
  set c := reconstructSoundSpeed γ g ψ τStar C
  have hc_atm := reconstructSoundSpeed_isAtmosphere hI hIconn hψ hτStar hc_pos
  have hIN : I ∈ 𝓝 τ := hI.mem_nhds hτ
  let φ : ℝ → ℝ := fun s ↦ (ψ s)⁻¹
  have hφ_cd : ContDiffOn ℝ 2 φ I := hψ.1.1.inv fun s hs ↦ (hψ.2 s hs).ne'
  have hφ_ode : ∀ s ∈ I, deriv φ s = (1 / 2 : ℝ) * travelTimeCoeff γ g c s * φ s := by
    intro s hs
    have hINs : I ∈ 𝓝 s := hI.mem_nhds hs
    have hψs_diff : DifferentiableAt ℝ ψ s := (hψ.1.1.contDiffAt hINs).differentiableAt (by simp)
    have hcs_diff : DifferentiableAt ℝ c s := (hc_atm.1.contDiffAt hINs).differentiableAt (by simp)
    have hprod_evs : (fun r ↦ c r * (ψ r) ^ 2) =ᶠ[𝓝 s]
        fun r ↦ C + γ * g * ∫ τ' in r..τStar, (ψ τ') ^ 2 := by
      filter_upwards [hINs] with r hr
      simp [c, reconstructSoundSpeed_def, div_mul_cancel₀ _ (pow_ne_zero 2 (hψ.2 r hr).ne')]
    have hLHSs : HasDerivAt (fun r ↦ c r * (ψ r) ^ 2)
        (deriv c s * (ψ s) ^ 2 + c s * (2 * ψ s * deriv ψ s)) s :=
      (hcs_diff.hasDerivAt.fun_mul (hasDerivAt_sq_pointwise s hψs_diff.hasDerivAt)).congr_deriv
        (by ring)
    have hRHSs : HasDerivAt (fun r ↦ C + γ * g * ∫ τ' in r..τStar, (ψ τ') ^ 2)
        (-(γ * g * (ψ s) ^ 2)) s := by
      have hint_d : HasDerivAt (fun r ↦ ∫ τ' in r..τStar, (ψ τ') ^ 2) (-((ψ s) ^ 2)) s := by
        simpa only [Pi.pow_apply] using hasDerivAt_integral_left_on_open hI hIconn
          (fun x hx ↦ (hψ.1.1.continuousOn x hx).pow 2) hs hτStar
      exact ((hint_d.const_mul (γ * g)).const_add C).congr_deriv (by ring)
    have heqs := hprod_evs.deriv_eq
    rw [hLHSs.deriv, hRHSs.deriv] at heqs
    have hcs_ne : c s ≠ 0 := (hc_atm.2 s hs).ne'
    have hψs_ne : ψ s ≠ 0 := (hψ.2 s hs).ne'
    have hφd : deriv φ s = -deriv ψ s / (ψ s) ^ 2 := (hψs_diff.hasDerivAt.inv hψs_ne).deriv
    rw [hφd, travelTimeCoeff_def]
    dsimp only [φ]
    field_simp [hcs_ne, hψs_ne]
    apply mul_left_cancel₀ hψs_ne; linarith
  have hmain := travelTime_verticalWave_eq_kleinGordon (c_z := c ∘ τ_z) (c_τ := c) (z := z)
    (φ := φ) (w := w) (u := u) (I := I) (t := t) hI hc_atm.1
    (fun s hs ↦ (hc_atm.2 s hs).ne') (fun s hs ↦ by simp [hτ_left s hs])
    hz_deriv hφ_cd hφ_ode hw_space hu_space
    (fun s hs t' ↦ by rw [hw_gauge s hs t', div_eq_inv_mul]) hτ
  dsimp only [c] at hmain
  have hkg_t := hu_kg τ hτ
  rw [kleinGordonResidual_def] at hkg_t
  rw [hmain, kleinGordonResidual_def,
    travelTimePotential_reconstructSoundSpeed (Q := Q) hI hIconn hψ hτStar hc_pos hτ,
    hkg_t, mul_zero]

/-! ### 4. Theorem 3.1(ii): Converse Reconstruction -/

/-- **Theorem 3.1(ii)**: for any `C^2` atmosphere `c > 0` on an open interval `I`,
`ψ(τ) = exp(-\frac12 \int_{\tau_*}^\tau a dτ')` is a positive `C^2` zero-energy solution
of `\ddot{\psi} = Q \psi`, and `c` is recovered by `\label{eq:inverse}` with
`C = c(\tau_*) \psi(\tau_*)^2`. -/
theorem thm_inverse_converse {γ g : ℝ} {c : ℝ → ℝ} {I : Set ℝ} {τStar : ℝ}
    (hI : IsOpen I) (hIconn : I.OrdConnected)
    (hc : isAtmosphereSoundSpeedOn c I) (hτStar : τStar ∈ I) :
    isPosZeroEnergySolOn (travelTimePotential γ g c) (forwardGaugeFactor γ g c τStar) I ∧
      ∀ τ ∈ I,
        reconstructSoundSpeed γ g (forwardGaugeFactor γ g c τStar) τStar
          (c τStar * (forwardGaugeFactor γ g c τStar τStar) ^ 2) τ = c τ := by
  set a := travelTimeCoeff γ g c
  set ψ := forwardGaugeFactor γ g c τStar
  have ha_cd : ContDiffOn ℝ 1 a I := by
    have hc' : ContDiffOn ℝ 1 (deriv c) I := hc.1.deriv_of_isOpen hI (by norm_num)
    exact (hc'.add contDiffOn_const).div (hc.1.of_le (by norm_num))
      fun τ hτ ↦ (hc.2 τ hτ).ne'
  have hint_cd : ContDiffOn ℝ 2 (fun τ ↦ ∫ τ' in τStar..τ, a τ') I :=
    contDiffOn_integral_right 1 hI hIconn ha_cd hτStar
  have hψ_cd : ContDiffOn ℝ 2 ψ I :=
    Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul hint_cd)
  have hψ_pos : ∀ τ ∈ I, 0 < ψ τ := fun τ _ ↦ Real.exp_pos _
  have hψ_deriv : ∀ τ ∈ I, HasDerivAt ψ (-(1 / 2 : ℝ) * a τ * ψ τ) τ := by
    intro τ hτ
    have hint_d := hasDerivAt_integral_right_on_open hI hIconn ha_cd.continuousOn hτStar hτ
    have hexp_d := (hint_d.const_mul (-(1 / 2 : ℝ))).exp
    exact hexp_d.congr_deriv (by dsimp only [ψ, forwardGaugeFactor_def]; ring)
  have hψ_ode : ∀ τ ∈ I, deriv (deriv ψ) τ = travelTimePotential γ g c τ * ψ τ := by
    intro τ hτ
    have hIN : I ∈ 𝓝 τ := hI.mem_nhds hτ
    have hev : deriv ψ =ᶠ[𝓝 τ] fun s ↦ -(1 / 2 : ℝ) * a s * ψ s := by
      filter_upwards [hIN] with s hs using (hψ_deriv s hs).deriv
    rw [hev.deriv_eq]
    have ha_diff : DifferentiableAt ℝ a τ := (ha_cd.contDiffAt hIN).differentiableAt (by simp)
    have hd := ((ha_diff.hasDerivAt.const_mul (-(1 / 2 : ℝ))).fun_mul (hψ_deriv τ hτ)).deriv
    rw [hd, travelTimePotential_def]
    dsimp only [a]; ring
  refine ⟨⟨⟨hψ_cd, hψ_ode⟩, hψ_pos⟩, ?_⟩
  intro τ hτ
  have hprod_deriv : ∀ s ∈ I,
      HasDerivAt (fun r ↦ c r * (ψ r) ^ 2 + γ * g * ∫ τ' in τStar..r, (ψ τ') ^ 2) 0 s := by
    intro s hs
    have hINs : I ∈ 𝓝 s := hI.mem_nhds hs
    have hcs_diff : DifferentiableAt ℝ c s := (hc.1.contDiffAt hINs).differentiableAt (by simp)
    have hψ2_d := hasDerivAt_sq_pointwise s (hψ_deriv s hs)
    have hint_d : HasDerivAt (fun r ↦ ∫ τ' in τStar..r, (ψ τ') ^ 2) ((ψ s) ^ 2) s := by
      simpa only [Pi.pow_apply] using hasDerivAt_integral_right_on_open hI hIconn
        (fun x hx ↦ (hψ_cd.continuousOn x hx).pow 2) hτStar hs
    have hcomb := (hcs_diff.hasDerivAt.fun_mul hψ2_d).fun_add (hint_d.const_mul (γ * g))
    refine hcomb.congr_deriv ?_
    have hcs_ne : c s ≠ 0 := (hc.2 s hs).ne'
    dsimp only [a, travelTimeCoeff_def]
    field_simp [hcs_ne]; ring
  have hconst := hI.is_const_of_deriv_eq_zero hIconn.isPreconnected
    (fun s hs ↦ (hprod_deriv s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ (hprod_deriv s hs).deriv) hτ hτStar
  have hsymm : (∫ τ' in τ..τStar, (ψ τ') ^ 2) = -(∫ τ' in τStar..τ, (ψ τ') ^ 2) :=
    intervalIntegral.integral_symm τStar τ
  have hψτ_ne : ψ τ ≠ 0 := (hψ_pos τ hτ).ne'
  simp only [intervalIntegral.integral_same, mul_zero, add_zero] at hconst
  rw [reconstructSoundSpeed_def, hsymm]
  field_simp [hψτ_ne]
  linarith [hconst]

/-! ### 5. Theorem 3.1(iii): Scaling Invariance, Convex Cone, and Parameterization -/

/-- **Theorem 3.1(iii), scaling invariance**: the simultaneous rescaling `ψ ↦ A ψ`,
`C ↦ A^2 C` (`A ≠ 0`) leaves the reconstructed sound speed invariant. -/
theorem reconstructSoundSpeed_scale {γ g : ℝ} {ψ : ℝ → ℝ} {τStar C A : ℝ}
    (hA : A ≠ 0) (τ : ℝ) :
    reconstructSoundSpeed γ g (fun s ↦ A * ψ s) τStar (A ^ 2 * C) τ =
      reconstructSoundSpeed γ g ψ τStar C τ := by
  have hsq : (fun s ↦ (A * ψ s) ^ 2) = fun s ↦ A ^ 2 * (ψ s) ^ 2 := by
    ext s; ring
  rw [reconstructSoundSpeed_def, reconstructSoundSpeed_def, hsq,
    intervalIntegral.integral_const_mul]
  have hA2 : A ^ 2 ≠ 0 := pow_ne_zero 2 hA
  field_simp [hA2]

/-- The set of `C^2` zero-energy solutions of `\ddot{\psi} = Q \psi` on an open set `I`
forms an `ℝ`-linear subspace of `ℝ → ℝ`. -/
def isZeroEnergySolSubmodule (Q : ℝ → ℝ) {I : Set ℝ} (hI : IsOpen I) :
    Submodule ℝ (ℝ → ℝ) where
  carrier := {ψ | isZeroEnergySolOn Q ψ I}
  zero_mem' := ⟨contDiffOn_const, fun _ _ ↦ by simp⟩
  add_mem' {ψ₁ ψ₂} h₁ h₂ := by
    refine ⟨h₁.1.add h₂.1, fun τ hτ ↦ ?_⟩
    have hIN : I ∈ 𝓝 τ := hI.mem_nhds hτ
    have hd1 : deriv (ψ₁ + ψ₂) =ᶠ[𝓝 τ] fun s ↦ deriv ψ₁ s + deriv ψ₂ s := by
      filter_upwards [hIN] with s hs
      have d1 : DifferentiableAt ℝ ψ₁ s :=
        (h₁.1.contDiffAt (hI.mem_nhds hs)).differentiableAt (by simp)
      have d2 : DifferentiableAt ℝ ψ₂ s :=
        (h₂.1.contDiffAt (hI.mem_nhds hs)).differentiableAt (by simp)
      exact (d1.hasDerivAt.fun_add d2.hasDerivAt).deriv
    rw [hd1.deriv_eq]
    have d1' : DifferentiableAt ℝ (deriv ψ₁) τ :=
      (contDiffAt_deriv_of_two (h₁.1.contDiffAt hIN)).differentiableAt (by simp)
    have d2' : DifferentiableAt ℝ (deriv ψ₂) τ :=
      (contDiffAt_deriv_of_two (h₂.1.contDiffAt hIN)).differentiableAt (by simp)
    rw [(d1'.hasDerivAt.fun_add d2'.hasDerivAt).deriv]
    simp only [Pi.add_apply]
    rw [h₁.2 τ hτ, h₂.2 τ hτ]; ring
  smul_mem' a {ψ} h := by
    refine ⟨contDiffOn_const.mul h.1, fun τ hτ ↦ ?_⟩
    have hd1 : deriv (a • ψ) = fun s ↦ a * deriv ψ s := by
      ext s; exact deriv_const_mul_field a
    rw [hd1, deriv_const_mul_field]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [h.2 τ hτ]; ring

/-- **Theorem 3.1(iii), convex cone**: positive zero-energy solutions of `\ddot{\psi} = Q \psi`
on an open set `I` are closed under non-trivial conic combinations `a • ψ₁ + b • ψ₂`
(`0 ≤ a`, `0 ≤ b`, `0 < a + b`). -/
theorem isPosZeroEnergySolOn_convexCone {Q ψ₁ ψ₂ : ℝ → ℝ} {I : Set ℝ} {a b : ℝ}
    (hI : IsOpen I) (h₁ : isPosZeroEnergySolOn Q ψ₁ I) (h₂ : isPosZeroEnergySolOn Q ψ₂ I)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) :
    isPosZeroEnergySolOn Q (a • ψ₁ + b • ψ₂) I := by
  let S := isZeroEnergySolSubmodule Q hI
  refine ⟨S.add_mem (S.smul_mem a h₁.1) (S.smul_mem b h₂.1), fun τ hτ ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb_pos : 0 < b := by linarith
    have h2 := mul_pos hb_pos (h₂.2 τ hτ)
    linarith
  · have h1 := mul_pos ha_pos (h₁.2 τ hτ)
    have h2 := mul_nonneg hb (h₂.2 τ hτ).le
    linarith

/-- **Theorem 3.1(iii), parameterization equivalence**: on an open interval `I`, two pairs
`(ψ₁, C₁)` and `(ψ₂, C₂)` of positive zero-energy solutions reconstruct the same positive
atmosphere `c` on `I` if and only if `(ψ₂, C₂) = (A ψ₁, A^2 C₁)` for some `A > 0`. -/
theorem reconstructSoundSpeed_eq_iff_scale {γ g : ℝ} {Q ψ₁ ψ₂ : ℝ → ℝ} {I : Set ℝ}
    {τStar C₁ C₂ : ℝ} (hI : IsOpen I) (hIconn : I.OrdConnected)
    (hψ₁ : isPosZeroEnergySolOn Q ψ₁ I) (hψ₂ : isPosZeroEnergySolOn Q ψ₂ I)
    (hτStar : τStar ∈ I)
    (hc₁_pos : ∀ τ ∈ I, 0 < reconstructSoundSpeed γ g ψ₁ τStar C₁ τ) :
    (∀ τ ∈ I,
        reconstructSoundSpeed γ g ψ₁ τStar C₁ τ =
          reconstructSoundSpeed γ g ψ₂ τStar C₂ τ) ↔
      ∃ A : ℝ, 0 < A ∧ (∀ τ ∈ I, ψ₂ τ = A * ψ₁ τ) ∧ C₂ = A ^ 2 * C₁ := by
  constructor
  · intro heq
    set c₁ := reconstructSoundSpeed γ g ψ₁ τStar C₁
    set c₂ := reconstructSoundSpeed γ g ψ₂ τStar C₂
    have hc₂_pos : ∀ τ ∈ I, 0 < c₂ τ := fun τ hτ ↦ by rw [← heq τ hτ]; exact hc₁_pos τ hτ
    have hc₁_atm := reconstructSoundSpeed_isAtmosphere hI hIconn hψ₁ hτStar hc₁_pos
    have hc₂_atm := reconstructSoundSpeed_isAtmosphere hI hIconn hψ₂ hτStar hc₂_pos
    have ha_ratio : ∀ τ ∈ I, deriv (fun s ↦ ψ₂ s / ψ₁ s) τ = 0 := by
      intro τ hτ
      have hIN : I ∈ 𝓝 τ := hI.mem_nhds hτ
      have hψ₁_d : DifferentiableAt ℝ ψ₁ τ := (hψ₁.1.1.contDiffAt hIN).differentiableAt (by simp)
      have hψ₂_d : DifferentiableAt ℝ ψ₂ τ := (hψ₂.1.1.contDiffAt hIN).differentiableAt (by simp)
      have hc₁_d : DifferentiableAt ℝ c₁ τ := (hc₁_atm.1.contDiffAt hIN).differentiableAt (by simp)
      have hc₂_d : DifferentiableAt ℝ c₂ τ := (hc₂_atm.1.contDiffAt hIN).differentiableAt (by simp)
      have hp₁ : (fun s ↦ c₁ s * (ψ₁ s) ^ 2) =ᶠ[𝓝 τ]
          fun s ↦ C₁ + γ * g * ∫ τ' in s..τStar, (ψ₁ τ') ^ 2 := by
        filter_upwards [hIN] with s hs
        simp [c₁, reconstructSoundSpeed_def, div_mul_cancel₀ _ (pow_ne_zero 2 (hψ₁.2 s hs).ne')]
      have hp₂ : (fun s ↦ c₂ s * (ψ₂ s) ^ 2) =ᶠ[𝓝 τ]
          fun s ↦ C₂ + γ * g * ∫ τ' in s..τStar, (ψ₂ τ') ^ 2 := by
        filter_upwards [hIN] with s hs
        simp [c₂, reconstructSoundSpeed_def, div_mul_cancel₀ _ (pow_ne_zero 2 (hψ₂.2 s hs).ne')]
      have hd₁ : deriv c₁ τ * (ψ₁ τ) ^ 2 + c₁ τ * (2 * ψ₁ τ * deriv ψ₁ τ) =
          -(γ * g * (ψ₁ τ) ^ 2) := by
        have hL : HasDerivAt (fun s ↦ c₁ s * (ψ₁ s) ^ 2)
            (deriv c₁ τ * (ψ₁ τ) ^ 2 + c₁ τ * (2 * ψ₁ τ * deriv ψ₁ τ)) τ :=
          (hc₁_d.hasDerivAt.fun_mul (hasDerivAt_sq_pointwise τ hψ₁_d.hasDerivAt)).congr_deriv
            (by ring)
        have hR : HasDerivAt (fun s ↦ C₁ + γ * g * ∫ τ' in s..τStar, (ψ₁ τ') ^ 2)
            (-(γ * g * (ψ₁ τ) ^ 2)) τ := by
          have hid : HasDerivAt (fun r ↦ ∫ τ' in r..τStar, (ψ₁ τ') ^ 2) (-((ψ₁ τ) ^ 2)) τ := by
            simpa only [Pi.pow_apply] using hasDerivAt_integral_left_on_open hI hIconn
              (fun x hx ↦ (hψ₁.1.1.continuousOn x hx).pow 2) hτ hτStar
          exact ((hid.const_mul (γ * g)).const_add C₁).congr_deriv (by ring)
        have h := hp₁.deriv_eq; rw [hL.deriv, hR.deriv] at h; exact h
      have hd₂ : deriv c₂ τ * (ψ₂ τ) ^ 2 + c₂ τ * (2 * ψ₂ τ * deriv ψ₂ τ) =
          -(γ * g * (ψ₂ τ) ^ 2) := by
        have hL : HasDerivAt (fun s ↦ c₂ s * (ψ₂ s) ^ 2)
            (deriv c₂ τ * (ψ₂ τ) ^ 2 + c₂ τ * (2 * ψ₂ τ * deriv ψ₂ τ)) τ :=
          (hc₂_d.hasDerivAt.fun_mul (hasDerivAt_sq_pointwise τ hψ₂_d.hasDerivAt)).congr_deriv
            (by ring)
        have hR : HasDerivAt (fun s ↦ C₂ + γ * g * ∫ τ' in s..τStar, (ψ₂ τ') ^ 2)
            (-(γ * g * (ψ₂ τ) ^ 2)) τ := by
          have hid : HasDerivAt (fun r ↦ ∫ τ' in r..τStar, (ψ₂ τ') ^ 2) (-((ψ₂ τ) ^ 2)) τ := by
            simpa only [Pi.pow_apply] using hasDerivAt_integral_left_on_open hI hIconn
              (fun x hx ↦ (hψ₂.1.1.continuousOn x hx).pow 2) hτ hτStar
          exact ((hid.const_mul (γ * g)).const_add C₂).congr_deriv (by ring)
        have h := hp₂.deriv_eq; rw [hL.deriv, hR.deriv] at h; exact h
      have hc_eq_ev : c₁ =ᶠ[𝓝 τ] c₂ := by filter_upwards [hIN] with s hs using heq s hs
      have hcd_eq : deriv c₁ τ = deriv c₂ τ := hc_eq_ev.deriv_eq
      have hc_val : c₁ τ = c₂ τ := heq τ hτ
      have hψ₁_ne : ψ₁ τ ≠ 0 := (hψ₁.2 τ hτ).ne'
      have hψ₂_ne : ψ₂ τ ≠ 0 := (hψ₂.2 τ hτ).ne'
      have hc₂_ne : c₂ τ ≠ 0 := (hc₂_atm.2 τ hτ).ne'
      rw [(hψ₂_d.hasDerivAt.fun_div hψ₁_d.hasDerivAt hψ₁_ne).deriv]
      rw [hcd_eq, hc_val] at hd₁
      have hcross : deriv ψ₂ τ * ψ₁ τ - ψ₂ τ * deriv ψ₁ τ = 0 := by
        have hdiff :
            (deriv c₂ τ * (ψ₁ τ) ^ 2 + c₂ τ * (2 * ψ₁ τ * deriv ψ₁ τ) + γ * g * (ψ₁ τ) ^ 2) *
              (ψ₂ τ) ^ 2 -
            (deriv c₂ τ * (ψ₂ τ) ^ 2 + c₂ τ * (2 * ψ₂ τ * deriv ψ₂ τ) + γ * g * (ψ₂ τ) ^ 2) *
              (ψ₁ τ) ^ 2 = 0 := by
          have h1 :
              deriv c₂ τ * (ψ₁ τ) ^ 2 + c₂ τ * (2 * ψ₁ τ * deriv ψ₁ τ) +
                γ * g * (ψ₁ τ) ^ 2 = 0 := by
            linarith
          have h2 :
              deriv c₂ τ * (ψ₂ τ) ^ 2 + c₂ τ * (2 * ψ₂ τ * deriv ψ₂ τ) +
                γ * g * (ψ₂ τ) ^ 2 = 0 := by
            linarith
          rw [h1, h2]; ring
        have hfac :
            2 * c₂ τ * ψ₁ τ * ψ₂ τ * (deriv ψ₁ τ * ψ₂ τ - ψ₁ τ * deriv ψ₂ τ) = 0 := by
          linarith
        have hpre : 2 * c₂ τ * ψ₁ τ * ψ₂ τ ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hc₂_ne) hψ₁_ne) hψ₂_ne
        have h0 := (mul_eq_zero.mp hfac).resolve_left hpre
        linarith
      rw [hcross, zero_div]
    let A : ℝ := ψ₂ τStar / ψ₁ τStar
    have hA_pos : 0 < A := div_pos (hψ₂.2 τStar hτStar) (hψ₁.2 τStar hτStar)
    have hratio_diff : DifferentiableOn ℝ (fun s ↦ ψ₂ s / ψ₁ s) I := by
      intro s hs
      have d2 : DifferentiableAt ℝ ψ₂ s :=
        (hψ₂.1.1.contDiffAt (hI.mem_nhds hs)).differentiableAt (by simp)
      have d1 : DifferentiableAt ℝ ψ₁ s :=
        (hψ₁.1.1.contDiffAt (hI.mem_nhds hs)).differentiableAt (by simp)
      exact (d2.fun_div d1 (hψ₁.2 s hs).ne').differentiableWithinAt
    have hratio_const : ∀ τ ∈ I, ψ₂ τ / ψ₁ τ = A := fun τ hτ ↦
      hI.is_const_of_deriv_eq_zero hIconn.isPreconnected hratio_diff ha_ratio hτ hτStar
    have hψ_scale : ∀ τ ∈ I, ψ₂ τ = A * ψ₁ τ := fun τ hτ ↦
      (div_eq_iff (hψ₁.2 τ hτ).ne').mp (hratio_const τ hτ)
    have heq_star := heq τStar hτStar
    simp only [c₁, c₂, reconstructSoundSpeed_def, intervalIntegral.integral_same, mul_zero,
      add_zero] at heq_star
    rw [hψ_scale τStar hτStar] at heq_star
    have hψ₁s_ne : ψ₁ τStar ≠ 0 := (hψ₁.2 τStar hτStar).ne'
    have hA_ne : A ≠ 0 := hA_pos.ne'
    have hC2 : C₂ = A ^ 2 * C₁ := by
      field_simp [hψ₁s_ne, hA_ne] at heq_star
      linarith
    exact ⟨A, hA_pos, hψ_scale, hC2⟩
  · rintro ⟨A, hA_pos, hψ_scale, rfl⟩ τ hτ
    have hsq : ∫ τ' in τ..τStar, (ψ₂ τ') ^ 2 = ∫ τ' in τ..τStar, A ^ 2 * (ψ₁ τ') ^ 2 := by
      refine intervalIntegral.integral_congr fun τ' hτ' ↦ ?_
      have hmem : τ' ∈ I := hIconn.uIcc_subset hτ hτStar hτ'
      rw [hψ_scale τ' hmem]; ring
    rw [reconstructSoundSpeed_def, reconstructSoundSpeed_def, hsq,
      intervalIntegral.integral_const_mul, hψ_scale τ hτ]
    have hA2 : A ^ 2 ≠ 0 := pow_ne_zero 2 hA_pos.ne'
    field_simp [hA2]

/-! ### 6. Remark 3.2: Special Zero-Potential Profiles and Nonnegative Potentials -/

/-- **Remark 3.2 (constant zero-energy mode for `Q = 0`)**: taking `ψ = 1` gives linear
sound speed `c(τ) = C - γ g (τ - τ_*)` and quadratic height `z(τ)` satisfying
`c(τ)^2 = c(τ_0)^2 - 2 γ g z(τ)`. -/
theorem remark_zero_potential_const (γ g τStar τ₀ C τ : ℝ) :
    reconstructSoundSpeed γ g (fun _ ↦ 1) τStar C τ = C - γ * g * (τ - τStar) ∧
      (reconstructSoundSpeed γ g (fun _ ↦ 1) τStar C τ) ^ 2 =
        (reconstructSoundSpeed γ g (fun _ ↦ 1) τStar C τ₀) ^ 2 -
          2 * γ * g * reconstructHeight (reconstructSoundSpeed γ g (fun _ ↦ 1) τStar C) τ₀ τ := by
  have hc : ∀ s : ℝ, reconstructSoundSpeed γ g (fun _ ↦ 1) τStar C s = C - γ * g * (s - τStar) := by
    intro s
    simp only [reconstructSoundSpeed_def, one_pow, intervalIntegral.integral_const,
      smul_eq_mul, mul_one, div_one]
    ring
  have hz : reconstructHeight (reconstructSoundSpeed γ g (fun _ ↦ 1) τStar C) τ₀ τ =
      C * (τ - τ₀) - (1 / 2 : ℝ) * γ * g * ((τ - τStar) ^ 2 - (τ₀ - τStar) ^ 2) := by
    have hfun : reconstructSoundSpeed γ g (fun _ ↦ 1) τStar C =
        fun s ↦ C - γ * g * (s - τStar) := funext hc
    rw [reconstructHeight_def, hfun]
    have hderiv : ∀ x ∈ [[τ₀, τ]],
        HasDerivAt
          (fun s ↦ C * (s - τ₀) - (1 / 2 : ℝ) * γ * g * ((s - τStar) ^ 2 - (τ₀ - τStar) ^ 2))
          (C - γ * g * (x - τStar)) x := by
      intro x _
      have hd1 : HasDerivAt (fun s ↦ C * (s - τ₀)) C x := by
        simpa using ((hasDerivAt_id' x).sub_const τ₀).const_mul C
      have hd2 : HasDerivAt (fun s ↦ (s - τStar) ^ 2 - (τ₀ - τStar) ^ 2) (2 * (x - τStar)) x :=
        ((hasDerivAt_sq_pointwise x ((hasDerivAt_id' x).sub_const τStar)).sub_const
          ((τ₀ - τStar) ^ 2)).congr_deriv (by ring)
      exact (hd1.fun_sub (hd2.const_mul ((1 / 2 : ℝ) * γ * g))).congr_deriv (by ring)
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by continuity) τ₀ τ)
    rw [hint]; ring
  rw [hc τ, hc τ₀, hz]
  exact ⟨rfl, by ring⟩

/-- **Remark 3.2 (linear zero-energy mode for `Q = 0`)**: taking `ψ(τ) = τ` (`τ < 0`) with
`C = 0` and `τ_* = 0` gives `c(τ) = -\frac13 γ g τ` and `z(τ) = z_* - \frac16 γ g τ^2`,
satisfying `c(τ)^2 = \frac23 γ g (z_* - z(τ))`. -/
theorem remark_zero_potential_linear (γ g zStar : ℝ) {τ : ℝ} (hτ : τ ≠ 0) :
    reconstructSoundSpeed γ g id 0 0 τ = -(1 / 3 : ℝ) * γ * g * τ ∧
      HasDerivAt (fun s ↦ zStar - (1 / 6 : ℝ) * γ * g * s ^ 2)
        (reconstructSoundSpeed γ g id 0 0 τ) τ ∧
      (reconstructSoundSpeed γ g id 0 0 τ) ^ 2 =
        (2 / 3 : ℝ) * γ * g * (zStar - (zStar - (1 / 6 : ℝ) * γ * g * τ ^ 2)) := by
  have hint : ∫ τ' in τ..0, (τ') ^ 2 = -(τ ^ 3 / 3) := by
    have hderiv : ∀ x ∈ [[τ, 0]], HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (x ^ 2) x := fun x _ ↦ by
      have h3 : HasDerivAt (fun s : ℝ ↦ s * s ^ 2) (3 * x ^ 2) x :=
        ((hasDerivAt_id' x).fun_mul (hasDerivAt_sq_pointwise x (hasDerivAt_id' x))).congr_deriv
          (by ring)
      have h3' : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * x ^ 2) x := by
        simpa only [pow_succ'] using h3
      exact (h3'.div_const 3).congr_deriv (by ring)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by continuity) τ 0)
    rw [h]; ring
  have hc : reconstructSoundSpeed γ g id 0 0 τ = -(1 / 3 : ℝ) * γ * g * τ := by
    rw [reconstructSoundSpeed_def]
    simp only [id_eq, hint, zero_add]
    field_simp [hτ]
  have hz_deriv : HasDerivAt (fun s ↦ zStar - (1 / 6 : ℝ) * γ * g * s ^ 2)
      (-(1 / 3 : ℝ) * γ * g * τ) τ := by
    have hd := hasDerivAt_sq_pointwise τ (hasDerivAt_id' τ)
    exact ((hd.const_mul ((1 / 6 : ℝ) * γ * g)).const_sub zStar).congr_deriv (by ring)
  rw [hc]
  exact ⟨rfl, hz_deriv, by ring⟩

/-- **Remark 3.2 (dependence on `C`)**: changing `C` changes the reconstructed sound speed
whenever `ψ(τ) ≠ 0`, while leaving the Klein–Gordon potential `Q` unchanged. -/
theorem remark_const_change_atmosphere {γ g : ℝ} {ψ : ℝ → ℝ} {τStar C₁ C₂ τ : ℝ}
    (hψ : ψ τ ≠ 0) (hC : C₁ ≠ C₂) :
    reconstructSoundSpeed γ g ψ τStar C₁ τ ≠ reconstructSoundSpeed γ g ψ τStar C₂ τ := by
  intro heq
  simp only [reconstructSoundSpeed_def] at heq
  have hψ2 : (ψ τ) ^ 2 ≠ 0 := pow_ne_zero 2 hψ
  field_simp [hψ2] at heq
  exact hC (by linarith)

private lemma nonneg_potential_pos_sol_right {Q ψ : ℝ → ℝ} {I : Set ℝ} {τ₀ : ℝ}
    (hI : IsOpen I) (hIconn : I.OrdConnected) (hQ_nonneg : ∀ τ ∈ I, 0 ≤ Q τ)
    (hψ : isZeroEnergySolOn Q ψ I) (hτ₀ : τ₀ ∈ I)
    (hψ₀ : ψ τ₀ = 1) (hψ'₀ : deriv ψ τ₀ = 0) :
    ∀ τ ∈ I, τ₀ ≤ τ → 1 ≤ ψ τ ∧ 0 ≤ deriv ψ τ := by
  intro τ hτ hle
  by_contra hnot
  let E : Set ℝ := {s ∈ Icc τ₀ τ | ∀ r ∈ Icc τ₀ s, 1 ≤ ψ r ∧ 0 ≤ deriv ψ r}
  have hτ₀E : τ₀ ∈ E := ⟨⟨le_rfl, hle⟩, fun r hr ↦ by
    have : r = τ₀ := le_antisymm hr.2 hr.1
    subst this; exact ⟨by linarith, by linarith⟩⟩
  have hEbdd : BddAbove E := ⟨τ, fun _ hs ↦ hs.1.2⟩
  let sStar := sSup E
  have hsStar_mem : sStar ∈ Icc τ₀ τ :=
    ⟨le_csSup hEbdd hτ₀E, csSup_le ⟨τ₀, hτ₀E⟩ fun _ hs ↦ hs.1.2⟩
  have hsStar_I : sStar ∈ I := hIconn.out hτ₀ hτ hsStar_mem
  have hIcc_sub : Icc τ₀ τ ⊆ I := by
    have := hIconn.uIcc_subset hτ₀ hτ; rwa [uIcc_of_le hle] at this
  have hψ_cont : ContinuousOn ψ (Icc τ₀ τ) := hψ.1.continuousOn.mono hIcc_sub
  have hψ'_cont : ContinuousOn (deriv ψ) (Icc τ₀ τ) :=
    (continuousOn_deriv_of_two hI hψ.1).mono hIcc_sub
  have hlt_ok : ∀ r ∈ Ico τ₀ sStar, 1 ≤ ψ r ∧ 0 ≤ deriv ψ r := by
    intro r hr
    obtain ⟨s, hsE, hrs⟩ := exists_lt_of_lt_csSup ⟨τ₀, hτ₀E⟩ hr.2
    exact hsE.2 r ⟨hr.1, hrs.le⟩
  have hsStar_ok : 1 ≤ ψ sStar ∧ 0 ≤ deriv ψ sStar := by
    rcases eq_or_lt_of_le hsStar_mem.1 with heq | hlt
    · rw [← heq]; exact ⟨by linarith, by linarith⟩
    · have hcl : sStar ∈ closure (Ico τ₀ sStar) := by
        rw [closure_Ico hlt.ne]; exact ⟨hlt.le, le_rfl⟩
      have hnb : (𝓝[Ico τ₀ sStar] sStar).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
      have ht1 : Tendsto ψ (𝓝[Ico τ₀ sStar] sStar) (𝓝 (ψ sStar)) :=
        tendsto_nhdsWithin_of_tendsto_nhds (hψ.1.continuousOn.continuousAt (hI.mem_nhds hsStar_I))
      have ht2 : Tendsto (deriv ψ) (𝓝[Ico τ₀ sStar] sStar) (𝓝 (deriv ψ sStar)) :=
        tendsto_nhdsWithin_of_tendsto_nhds
          ((continuousOn_deriv_of_two hI hψ.1).continuousAt (hI.mem_nhds hsStar_I))
      have hge1 : 1 ≤ ψ sStar :=
        ge_of_tendsto ht1 (Filter.eventually_of_mem self_mem_nhdsWithin fun r hr ↦ (hlt_ok r hr).1)
      have hge2 : 0 ≤ deriv ψ sStar :=
        ge_of_tendsto ht2 (Filter.eventually_of_mem self_mem_nhdsWithin fun r hr ↦ (hlt_ok r hr).2)
      exact ⟨hge1, hge2⟩
  have hsStar_in_E : sStar ∈ E := ⟨hsStar_mem, fun r hr ↦ by
    rcases eq_or_lt_of_le hr.2 with rfl | hlt
    · exact hsStar_ok
    · exact hlt_ok r ⟨hr.1, hlt⟩⟩
  rcases eq_or_lt_of_le hsStar_mem.2 with heq_τ | hlt_τ
  · exact hnot (heq_τ ▸ hsStar_ok)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp
    ((hψ.1.continuousOn.continuousAt (hI.mem_nhds hsStar_I)).eventually
      (Ioi_mem_nhds (by linarith [hsStar_ok.1] : (0 : ℝ) < ψ sStar)))
  let s₁ := min τ (sStar + δ / 2)
  have hs₁_gt : sStar < s₁ := lt_min hlt_τ (by linarith)
  have hs₁_le_τ : s₁ ≤ τ := min_le_left _ _
  have hpos_seg : ∀ r ∈ Icc sStar s₁, 0 ≤ ψ r := fun r hr ↦ by
    have hdist : dist r sStar < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.1)]
      have : r ≤ sStar + δ / 2 := le_trans hr.2 (min_le_right _ _)
      linarith
    exact (hball hdist).le
  have hmono_d : MonotoneOn (deriv ψ) (Icc sStar s₁) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc sStar s₁)
      (hψ'_cont.mono (Icc_subset_Icc hsStar_mem.1 hs₁_le_τ))
      (fun r hr ↦ (contDiffAt_deriv_of_two (hψ.1.contDiffAt (hI.mem_nhds
        (hIconn.out hτ₀ hτ ⟨le_trans hsStar_mem.1 (interior_subset hr).1,
          le_trans (interior_subset hr).2 hs₁_le_τ⟩)))).differentiableAt
          (by simp) |>.differentiableWithinAt)
      fun r hr ↦ ?_
    have hr' : r ∈ Icc sStar s₁ := interior_subset hr
    have hr_I : r ∈ I := hIconn.out hτ₀ hτ ⟨le_trans hsStar_mem.1 hr'.1, le_trans hr'.2 hs₁_le_τ⟩
    rw [hψ.2 r hr_I]
    exact mul_nonneg (hQ_nonneg r hr_I) (hpos_seg r hr')
  have hmono_ψ : MonotoneOn ψ (Icc sStar s₁) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc sStar s₁)
      (hψ_cont.mono (Icc_subset_Icc hsStar_mem.1 hs₁_le_τ))
      (fun r hr ↦ (hψ.1.contDiffAt (hI.mem_nhds
        (hIconn.out hτ₀ hτ ⟨le_trans hsStar_mem.1 (interior_subset hr).1,
          le_trans (interior_subset hr).2 hs₁_le_τ⟩))).differentiableAt
          (by simp) |>.differentiableWithinAt)
      fun r hr ↦ ?_
    have hr' : r ∈ Icc sStar s₁ := interior_subset hr
    have hd := hmono_d ⟨le_rfl, hs₁_gt.le⟩ hr' hr'.1
    linarith [hsStar_ok.2]
  have hs₁_in_E : s₁ ∈ E := by
    refine ⟨⟨le_trans hsStar_mem.1 hs₁_gt.le, hs₁_le_τ⟩, fun r hr ↦ ?_⟩
    by_cases hrs : r ≤ sStar
    · exact hsStar_in_E.2 r ⟨hr.1, hrs⟩
    · push Not at hrs
      have h1 := hmono_ψ ⟨le_rfl, hs₁_gt.le⟩ ⟨hrs.le, hr.2⟩ hrs.le
      have h2 := hmono_d ⟨le_rfl, hs₁_gt.le⟩ ⟨hrs.le, hr.2⟩ hrs.le
      exact ⟨by linarith [hsStar_ok.1], by linarith [hsStar_ok.2]⟩
  exact not_lt.mpr (le_csSup hEbdd hs₁_in_E) hs₁_gt

/-- **Remark 3.2 (positivity and convexity for `Q ≥ 0`)**: if `Q ≥ 0` on an open interval `I`,
then the zero-energy solution `ψ` of `\ddot{\psi} = Q \psi` with `ψ(τ₀) = 1` and
`\dot{\psi}(τ₀) = 0` at `τ₀ ∈ I` satisfies `ψ(τ) ≥ 1 > 0` and is convex on `I`. -/
theorem remark_nonneg_potential_pos_sol {Q ψ : ℝ → ℝ} {I : Set ℝ} {τ₀ : ℝ}
    (hI : IsOpen I) (hIconn : I.OrdConnected)
    (hQ_nonneg : ∀ τ ∈ I, 0 ≤ Q τ)
    (hψ : isZeroEnergySolOn Q ψ I) (hτ₀ : τ₀ ∈ I)
    (hψ₀ : ψ τ₀ = 1) (hψ'₀ : deriv ψ τ₀ = 0) :
    (∀ τ ∈ I, 1 ≤ ψ τ) ∧ (∀ τ ∈ I, 0 < ψ τ) ∧ ConvexOn ℝ I ψ := by
  have hge1 : ∀ τ ∈ I, 1 ≤ ψ τ := by
    intro τ hτ
    rcases le_total τ₀ τ with hle | hle
    · exact (nonneg_potential_pos_sol_right hI hIconn hQ_nonneg hψ hτ₀ hψ₀ hψ'₀ τ hτ hle).1
    · let refl : ℝ → ℝ := fun s ↦ 2 * τ₀ - s
      let I' : Set ℝ := refl ⁻¹' I
      have hrefl_invol : ∀ s, refl (refl s) = s := fun s ↦ by dsimp [refl]; ring
      have hrefl_deriv : ∀ s, HasDerivAt refl (-1) s := fun s ↦
        ((hasDerivAt_id' s).const_sub (2 * τ₀)).congr_deriv (by ring)
      have hI'_open : IsOpen I' := hI.preimage (by continuity)
      have hI'_conn : I'.OrdConnected := ⟨fun a ha b hb x hx ↦ by
        have hsub := hIconn.uIcc_subset hb ha
        have hmem : refl x ∈ [[refl b, refl a]] := by
          rw [uIcc_of_le (by dsimp [refl]; linarith [hx.1, hx.2])]
          exact ⟨by dsimp [refl]; linarith [hx.2], by dsimp [refl]; linarith [hx.1]⟩
        exact hsub hmem⟩
      have hd_refl : ∀ s ∈ I', deriv (ψ ∘ refl) s = -deriv ψ (refl s) := fun s hs ↦ by
        have hd := (hψ.1.contDiffAt (hI.mem_nhds hs)).differentiableAt (by simp)
        exact (hd.hasDerivAt.comp s (hrefl_deriv s)).deriv.trans (by ring)
      have hψ_refl : isZeroEnergySolOn (Q ∘ refl) (ψ ∘ refl) I' := by
        refine ⟨hψ.1.comp (contDiffOn_const.sub contDiffOn_id) (fun _ hs ↦ hs), fun s hs ↦ ?_⟩
        have hIN : I ∈ 𝓝 (refl s) := hI.mem_nhds hs
        have hd1 : deriv (ψ ∘ refl) =ᶠ[𝓝 s] fun r ↦ -deriv ψ (refl r) := by
          filter_upwards [hI'_open.mem_nhds hs] with r hr using hd_refl r hr
        rw [hd1.deriv_eq]
        have hψ'_diff : DifferentiableAt ℝ (deriv ψ) (refl s) :=
          (contDiffAt_deriv_of_two (hψ.1.contDiffAt hIN)).differentiableAt (by simp)
        have hd2 : deriv (fun r ↦ -deriv ψ (refl r)) s =
            -(deriv (deriv ψ) (refl s) * (-1)) :=
          ((hψ'_diff.hasDerivAt.comp s (hrefl_deriv s)).neg).deriv
        rw [hd2, Function.comp_apply, Function.comp_apply, hψ.2 (refl s) hs]
        ring
      have hτ₀_refl : refl τ₀ = τ₀ := by dsimp [refl]; ring
      have hτ₀' : τ₀ ∈ I' := by change refl τ₀ ∈ I; rwa [hτ₀_refl]
      have hτ' : refl τ ∈ I' := by change refl (refl τ) ∈ I; rwa [hrefl_invol]
      have hres := nonneg_potential_pos_sol_right hI'_open hI'_conn
        (fun s hs ↦ hQ_nonneg (refl s) hs) hψ_refl hτ₀'
        (by simp [hτ₀_refl, hψ₀]) (by rw [hd_refl τ₀ hτ₀', hτ₀_refl, hψ'₀, neg_zero])
        (refl τ) hτ' (by dsimp [refl]; linarith)
      simpa [hrefl_invol] using hres.1
  refine ⟨hge1, fun τ hτ ↦ by linarith [hge1 τ hτ], ?_⟩
  refine convexOn_of_deriv2_nonneg hIconn.convex hψ.1.continuousOn
    (fun τ hτ ↦ (hψ.1.contDiffAt (hI.mem_nhds (interior_subset hτ))).differentiableAt
      (by simp) |>.differentiableWithinAt)
    (fun τ hτ ↦ (contDiffAt_deriv_of_two (hψ.1.contDiffAt
      (hI.mem_nhds (interior_subset hτ)))).differentiableAt (by simp) |>.differentiableWithinAt)
    fun τ hτ ↦ ?_
  have hτI : τ ∈ I := interior_subset hτ
  simp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp, Function.comp_apply]
  rw [hψ.2 τ hτI]
  exact mul_nonneg (hQ_nonneg τ hτI) (by linarith [hge1 τ hτI])

end Papers.arxiv_2610_07073
