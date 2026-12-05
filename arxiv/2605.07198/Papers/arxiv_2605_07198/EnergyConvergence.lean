module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Ichida, "Minimal speed of unbounded
   traveling wave solutions for a 1D reaction-diffusion equation and their relationship with the
   dynamics at infinity", arXiv:2605.07198v1, https://arxiv.org/abs/2605.07198v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_07198/README.md.
-/

public import PaperLib.Analysis.ODE.BistableTravelingWave.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2605_07198.PlanarODE

import PaperLib.Analysis.ODE.BarbalatSplit
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Push

/-!
# Mechanical Energy, Forward Convergence, and Backward Unboundedness

Formalizes the energy-dissipation analysis, forward convergence to the origin, backward
unboundedness, and non-existence of bounded or front-type traveling waves for the
reaction-diffusion profile ODE (`arXiv:2605.07198v1`) under standard Lean axioms.

## Main declarations

* `potential`, `potential_eq_dampedPotential`, `energy`, `energy_eq_dampedMechanicalEnergy`:
  explicit potential and mechanical energy functions, bridged via the Fundamental Theorem of
  Calculus to `ODE.dampedPotential` and `ODE.dampedMechanicalEnergy`.
* `hasDerivAt_energy_planarSol`, `antitone_energy_planarSol`, `bounded_planarSol_Ici`:
  energy dissipation along `planarSol` and uniform forward-half-line boundedness for `c ≥ 0`.
* `tendsto_planarSol_zero_atTop`, `isProfileSolution_tendsto_zero_atTop`:
  convergence `(φ(ξ), φ'(ξ)) → (0, 0)` as `ξ → +∞` via the generalized Barbalat lemma
  `ODE.tendsto_zero_of_integrableOn_of_hasDerivAt_add_bound`.
* `bounded_atBot_eq_zero_of_isProfileSolution`, `tendsto_atBot_eq_zero_of_isProfileSolution`,
  `not_exists_front_traveling_wave`, `unbounded_atBot_of_isProfileSolution_ne_zero`:
  any nontrivial global `C²` profile solution is unbounded as `ξ → -∞`, ruling out front-type
  and bounded traveling waves.

## Source correspondence

Corresponds to `arXiv-ichidayu.tex`, Section 1 and Section 5.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2605_07198

private lemma one_add_mul_sq_pos {s : ℝ} (hs : 0 ≤ s) (u : ℝ) : 0 < 1 + s * u ^ 2 := by
  positivity

/-! ### 1. Potential and Mechanical Energy -/

section PotentialAndEnergy

/-- Mechanical potential `u ^ 2 / (2 * s) - Real.log (1 + s * u ^ 2) / (2 * s ^ 2)` for the
reaction nonlinearity `reaction s`. -/
noncomputable def potential (s u : ℝ) : ℝ :=
  u ^ 2 / (2 * s) - Real.log (1 + s * u ^ 2) / (2 * s ^ 2)

/-- Explicit defining equation for `potential`. -/
theorem potential_def (s u : ℝ) :
    potential s u = u ^ 2 / (2 * s) - Real.log (1 + s * u ^ 2) / (2 * s ^ 2) := (rfl)

/-- Evaluation formula for `potential`. -/
@[simp, grind =] theorem potential_apply (s u : ℝ) :
    potential s u = u ^ 2 / (2 * s) - Real.log (1 + s * u ^ 2) / (2 * s ^ 2) := (rfl)

/-- The potential vanishes at `u = 0`. -/
theorem potential_zero (s : ℝ) : potential s 0 = 0 := by simp

/-- The potential is an even function of `u`. -/
theorem potential_neg (s u : ℝ) : potential s (-u) = potential s u := by simp

/-- For `s > 0`, the derivative of `potential s` at `u` equals `reaction s u`. -/
theorem hasDerivAt_potential {s : ℝ} (hs : 0 < s) (u : ℝ) :
    HasDerivAt (potential s) (reaction s u) u := by
  have harg : HasDerivAt (fun x : ℝ ↦ 1 + s * x ^ 2) (2 * s * u) u := by
    convert ((hasDerivAt_pow 2 u).const_mul s).const_add (1 : ℝ) using 1; ring
  have hden : 1 + s * u ^ 2 ≠ 0 := (one_add_mul_sq_pos hs.le u).ne'
  refine (((hasDerivAt_pow 2 u).div_const (2 * s)).sub
    ((harg.log hden).div_const (2 * s ^ 2))).congr_deriv ?_
  rw [reaction_apply]; field_simp [hs.ne', hden]; ring

/-- For `s > 0`, `potential s u` coincides with the canonical integral potential
`ODE.dampedPotential (reaction s) u`. -/
theorem potential_eq_dampedPotential {s : ℝ} (hs : 0 < s) (u : ℝ) :
    potential s u = ODE.dampedPotential (reaction s) u := by
  have hf : Continuous (reaction s) := (contDiff_reaction hs.le 0).continuous
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := u)
    (fun x _ ↦ ((hasDerivAt_potential hs x).sub
      (ODE.hasDerivAt_dampedPotential hf x)).congr_deriv (sub_self _))
    intervalIntegrable_const
  simp only [Pi.sub_apply, intervalIntegral.integral_zero, potential_zero,
    ODE.dampedPotential_zero, sub_zero] at hFTC
  exact eq_of_sub_eq_zero hFTC.symm

/-- For `s > 0`, `potential s u` is everywhere nonnegative. -/
theorem potential_nonneg {s : ℝ} (hs : 0 < s) (u : ℝ) : 0 ≤ potential s u := by
  have hlog := Real.log_le_sub_one_of_pos (one_add_mul_sq_pos hs.le u)
  rw [add_sub_cancel_left] at hlog
  rw [potential_apply, sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- For `s > 0`, `potential s u` is strictly positive whenever `u ≠ 0`. -/
theorem potential_pos_of_ne_zero {s : ℝ} (hs : 0 < s) {u : ℝ} (hu : u ≠ 0) :
    0 < potential s u := by
  have hlog : Real.log (1 + s * u ^ 2) < s * u ^ 2 :=
    (Real.log_lt_iff_lt_exp (one_add_mul_sq_pos hs.le u)).mpr
      (by simpa [add_comm] using Real.add_one_lt_exp (mul_ne_zero hs.ne' (pow_ne_zero 2 hu)))
  rw [potential_apply, sub_pos, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- For `s > 0`, `potential s u = 0` if and only if `u = 0`. -/
theorem potential_eq_zero_iff {s : ℝ} (hs : 0 < s) {u : ℝ} : potential s u = 0 ↔ u = 0 :=
  ⟨fun h ↦ by_contra fun hne ↦ (potential_pos_of_ne_zero hs hne).ne' h,
   fun h ↦ h ▸ potential_zero s⟩

/-- For `s > 0`, `potential s` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_potential_Ici {s : ℝ} (hs : 0 < s) :
    StrictMonoOn (potential s) (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun u _ ↦ (hasDerivAt_potential hs u).continuousAt.continuousWithinAt) fun u hu ↦
    (hasDerivAt_potential hs u).deriv ▸ reaction_pos hs.le (by simpa [interior_Ici] using hu)

/-- For `s > 0`, `potential s` is strictly decreasing on `(-∞, 0]`. -/
theorem strictAntiOn_potential_Iic {s : ℝ} (hs : 0 < s) :
    StrictAntiOn (potential s) (Iic 0) :=
  fun _ _ _ _ hab ↦ by
    simpa only [potential_neg] using
      strictMonoOn_potential_Ici hs (neg_nonneg.mpr ‹_›) (neg_nonneg.mpr ‹_›) (neg_lt_neg hab)

/-- Quadratic coercivity lower bound on `potential s u` for `s > 0`. -/
theorem potential_lower_bound {s : ℝ} (hs : 0 < s) (u : ℝ) :
    (s * u ^ 2 / 2 - (Real.log 2 - 1 / 2)) / (2 * s ^ 2) ≤ potential s u := by
  have hy : 0 < (1 + s * u ^ 2) / 2 := div_pos (one_add_mul_sq_pos hs.le u) two_pos
  have hlog2 := Real.log_le_sub_one_of_pos hy
  have hlog : Real.log (1 + s * u ^ 2) = Real.log 2 + Real.log ((1 + s * u ^ 2) / 2) := by
    rw [← Real.log_mul two_ne_zero hy.ne']; ring_nf
  rw [potential_apply, div_le_iff₀ (by positivity), show
    (u ^ 2 / (2 * s) - Real.log (1 + s * u ^ 2) / (2 * s ^ 2)) * (2 * s ^ 2) =
      s * u ^ 2 - Real.log (1 + s * u ^ 2) by field_simp [hs.ne'], hlog]
  linarith

/-- For `s > 0`, `potential s u → +∞` as `u → +∞`. -/
theorem tendsto_potential_atTop {s : ℝ} (hs : 0 < s) : Tendsto (potential s) atTop atTop :=
  tendsto_atTop_mono (potential_lower_bound hs)
    ((tendsto_atTop_add_const_right atTop (-(Real.log 2 - 1 / 2))
      (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop hs).atTop_div_const
        two_pos)).atTop_div_const (by positivity))

/-- For `s > 0`, `potential s u → +∞` as `u → -∞`. -/
theorem tendsto_potential_atBot {s : ℝ} (hs : 0 < s) : Tendsto (potential s) atBot atTop := by
  rw [show potential s = fun u : ℝ ↦ potential s (-u) from
    funext fun u ↦ (potential_neg s u).symm]
  exact (tendsto_potential_atTop hs).comp tendsto_neg_atBot_atTop

/-- Mechanical energy `ψ ^ 2 / 2 + potential s φ` for the planar traveling-wave system. -/
noncomputable def energy (s : ℝ) (p : ℝ × ℝ) : ℝ := p.2 ^ 2 / 2 + potential s p.1

/-- Explicit defining equation for `energy`. -/
theorem energy_def (s : ℝ) (p : ℝ × ℝ) : energy s p = p.2 ^ 2 / 2 + potential s p.1 := (rfl)

/-- Evaluation formula for `energy`. -/
@[simp, grind =] theorem energy_apply (s : ℝ) (p : ℝ × ℝ) :
    energy s p = p.2 ^ 2 / 2 + potential s p.1 := (rfl)

/-- For `s > 0`, `energy s p` coincides with `ODE.dampedMechanicalEnergy (reaction s) p.1 p.2`. -/
theorem energy_eq_dampedMechanicalEnergy {s : ℝ} (hs : 0 < s) (p : ℝ × ℝ) :
    energy s p = ODE.dampedMechanicalEnergy (reaction s) p.1 p.2 := by
  rw [energy_apply, ODE.dampedMechanicalEnergy_def, potential_eq_dampedPotential hs p.1]

/-- The mechanical energy vanishes at the equilibrium `(0, 0)`. -/
theorem energy_zero (s : ℝ) : energy s (0, 0) = 0 := by simp

/-- For `s > 0`, `energy s p` is everywhere nonnegative. -/
theorem energy_nonneg {s : ℝ} (hs : 0 < s) (p : ℝ × ℝ) : 0 ≤ energy s p :=
  add_nonneg (by positivity) (potential_nonneg hs p.1)

/-- For `s > 0`, `energy s p = 0` if and only if `p = (0, 0)`. -/
theorem energy_eq_zero_iff {s : ℝ} (hs : 0 < s) {p : ℝ × ℝ} : energy s p = 0 ↔ p = (0, 0) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ energy_zero s⟩
  have h2 := potential_nonneg hs p.1
  rw [energy_apply] at h
  exact Prod.ext ((potential_eq_zero_iff hs).mp (by linarith [sq_nonneg p.2]))
    (sq_eq_zero_iff.mp (by linarith [sq_nonneg p.2]))

/-- Energy dissipation derivative `(d/dξ) E(planarSol c s hs p₀ ξ) = -c * ψ(ξ) ^ 2`. -/
theorem hasDerivAt_energy_planarSol (c : ℝ) {s : ℝ} (hs : 0 < s) (p₀ : ℝ × ℝ) (ξ : ℝ) :
    HasDerivAt (fun t ↦ energy s (planarSol c s hs p₀ t))
      (-c * (planarSol c s hs p₀ ξ).2 ^ 2) ξ := by
  have hkin := ((hasDerivAt_planarSol_snd c hs p₀ ξ).pow 2).div_const 2
  have hpot := (hasDerivAt_potential hs (planarSol c s hs p₀ ξ).1).comp ξ
    (hasDerivAt_planarSol_fst c hs p₀ ξ)
  exact (hkin.add hpot).congr_deriv (by ring)

/-- For `c ≥ 0` and `s > 0`, mechanical energy is antitone along `planarSol`. -/
theorem antitone_energy_planarSol {c s : ℝ} (hc : 0 ≤ c) (hs : 0 < s) (p₀ : ℝ × ℝ) :
    Antitone (fun t ↦ energy s (planarSol c s hs p₀ t)) :=
  antitone_of_deriv_nonpos (fun ξ ↦ (hasDerivAt_energy_planarSol c hs p₀ ξ).differentiableAt)
    fun ξ ↦ (hasDerivAt_energy_planarSol c hs p₀ ξ).deriv ▸
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (sq_nonneg _)

/-- For `c ≥ 0` and `s > 0`, every orbit `planarSol c s hs p₀` is bounded on `[0, ∞)`. -/
theorem bounded_planarSol_Ici {c s : ℝ} (hc : 0 ≤ c) (hs : 0 < s) (p₀ : ℝ × ℝ) :
    ∃ M : ℝ, ∀ ξ ≥ 0, ‖planarSol c s hs p₀ ξ‖ ≤ M := by
  let E0 := energy s p₀
  let C1 := max (2 * E0) 0
  let C2 := max ((2 * (2 * s ^ 2 * E0 + Real.log 2 - 1 / 2)) / s) 0
  refine ⟨max (Real.sqrt C1) (Real.sqrt C2), fun ξ hξ ↦ ?_⟩
  have hEξ : energy s (planarSol c s hs p₀ ξ) ≤ E0 := by
    simpa [E0, planarSol_zero] using antitone_energy_planarSol hc hs p₀ hξ
  have hpot_nonneg := potential_nonneg hs (planarSol c s hs p₀ ξ).1
  have h2_sq : (planarSol c s hs p₀ ξ).2 ^ 2 ≤ C1 :=
    le_max_of_le_left (by linarith [energy_apply s (planarSol c s hs p₀ ξ)])
  have h1_sq : (planarSol c s hs p₀ ξ).1 ^ 2 ≤ C2 := by
    have hpot_le : potential s (planarSol c s hs p₀ ξ).1 ≤ E0 := by
      linarith [energy_apply s (planarSol c s hs p₀ ξ), sq_nonneg (planarSol c s hs p₀ ξ).2]
    have hlb := (potential_lower_bound hs (planarSol c s hs p₀ ξ).1).trans hpot_le
    rw [div_le_iff₀ (by positivity)] at hlb
    exact le_max_of_le_left ((le_div_iff₀ hs).mpr (by linarith))
  rw [Prod.norm_def]
  exact max_le ((Real.abs_le_sqrt h1_sq).trans (le_max_right _ _))
    ((Real.abs_le_sqrt h2_sq).trans (le_max_left _ _))

end PotentialAndEnergy

/-! ### 2. Forward Convergence to Zero -/

section ForwardConvergence

private lemma tendsto_deriv_zero_of_tendsto_zero_of_bounded_snd_deriv {f f' f'' : ℝ → ℝ}
    {B : ℝ} (hB : 0 ≤ B) (hf : ∀ t ≥ 0, HasDerivAt f (f' t) t)
    (hf' : ∀ t ≥ 0, HasDerivAt f' (f'' t) t) (hbd : ∀ t ≥ 0, |f'' t| ≤ B)
    (hlim : Tendsto f atTop (𝓝 0)) : Tendsto f' atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hlim ⊢
  intro ε hε
  let δ : ℝ := ε / (2 * (B + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨T, hT⟩ := hlim (ε * δ / 4) (by positivity)
  refine ⟨max T 0, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := (le_max_right T 0).trans ht
  obtain ⟨ξ, hξm, hξe⟩ := exists_hasDerivAt_eq_slope f f' (by linarith : t < t + δ)
    (fun s hs ↦ (hf s (ht0.trans hs.1)).continuousAt.continuousWithinAt)
    (fun s hs ↦ hf s (ht0.trans hs.1.le))
  obtain ⟨η, hηm, hηe⟩ := exists_hasDerivAt_eq_slope f' f'' hξm.1
    (fun s hs ↦ (hf' s (ht0.trans hs.1)).continuousAt.continuousWithinAt)
    (fun s hs ↦ hf' s (ht0.trans hs.1.le))
  have hdiff : |f' ξ - f' t| ≤ B * δ := by
    rw [show f' ξ - f' t = f'' η * (ξ - t) by
      rw [hηe, div_mul_cancel₀ _ (sub_ne_zero.mpr hξm.1.ne')],
      abs_mul, abs_of_pos (sub_pos.mpr hξm.1)]
    exact mul_le_mul (hbd η (ht0.trans hηm.1.le)) (by linarith [hξm.2]) (by linarith [hξm.1]) hB
  have hslope : |f' ξ| < ε / 2 := by
    have h1a := hT (t + δ) (by linarith [le_max_left T 0])
    have h1b := hT t ((le_max_left T 0).trans ht)
    rw [Real.dist_eq, sub_zero] at h1a h1b
    rw [hξe, show t + δ - t = δ by ring, abs_div, abs_of_pos hδ, div_lt_iff₀ hδ]
    exact (abs_sub _ _).trans_lt (by linarith)
  have hBδ : B * δ < ε / 2 := by
    dsimp only [δ]
    rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith
  rw [Real.dist_eq, sub_zero, show f' t = f' ξ - (f' ξ - f' t) by ring]
  exact (abs_sub _ _).trans_lt (by linarith)

private lemma tendsto_zero_of_reaction_tendsto_zero {s M : ℝ} (hs : 0 < s) {φ : ℝ → ℝ}
    (hbd : ∀ t ≥ 0, |φ t| ≤ M) (hreac : Tendsto (fun t ↦ reaction s (φ t)) atTop (𝓝 0)) :
    Tendsto φ atTop (𝓝 0) := by
  have hM0 : 0 ≤ M := (abs_nonneg (φ 0)).trans (hbd 0 le_rfl)
  rw [Metric.tendsto_atTop] at hreac ⊢
  intro ε hε
  have hden : 0 < 1 + s * M ^ 2 := one_add_mul_sq_pos hs.le M
  obtain ⟨T, hT⟩ := hreac (ε ^ 3 / (1 + s * M ^ 2)) (div_pos (pow_pos hε 3) hden)
  refine ⟨max T 0, fun t ht ↦ ?_⟩
  have hlt := hT t ((le_max_left T 0).trans ht)
  rw [Real.dist_eq, sub_zero] at hlt ⊢
  have hcube : |φ t| ^ 3 ≤ (1 + s * M ^ 2) * |reaction s (φ t)| := by
    rw [reaction_apply, abs_div, abs_pow, abs_of_pos (one_add_mul_sq_pos hs.le (φ t)),
      div_eq_mul_inv]
    have hle : 1 + s * φ t ^ 2 ≤ 1 + s * M ^ 2 := by
      rw [← sq_abs (φ t)]
      gcongr
      exact hbd t ((le_max_right T 0).trans ht)
    calc |φ t| ^ 3 = (1 + s * φ t ^ 2) * (|φ t| ^ 3 * (1 + s * φ t ^ 2)⁻¹) := by
          field_simp [(one_add_mul_sq_pos hs.le (φ t)).ne']
      _ ≤ (1 + s * M ^ 2) * _ := by gcongr
  exact (pow_lt_pow_iff_left₀ (abs_nonneg _) hε.le (by norm_num : 3 ≠ 0)).mp
    (hcube.trans_lt ((mul_lt_mul_of_pos_left hlt hden).trans_eq (mul_div_cancel₀ _ hden.ne')))

private lemma tendsto_deriv_and_state_zero_halfline {c s M D : ℝ} (hc : 0 < c) (hs : 0 < s)
    {φ ψ : ℝ → ℝ} (hφ_bd : ∀ t ≥ 0, |φ t| ≤ M) (hψ_bd : ∀ t ≥ 0, |ψ t| ≤ D)
    (hφ_cont : Continuous φ) (hψ_cont : Continuous ψ)
    (hψ2_int : IntegrableOn (fun t ↦ ψ t ^ 2) (Ici (0 : ℝ)) volume)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hφ_deriv : ∀ t, HasDerivAt φ (σ * ψ t) t)
    (hψ_deriv : ∀ t, HasDerivAt ψ (σ * (-c * ψ t - reaction s (φ t))) t) :
    Tendsto (fun t ↦ ψ t ^ 2) atTop (𝓝 0) ∧ Tendsto ψ atTop (𝓝 0) ∧ Tendsto φ atTop (𝓝 0) := by
  let ψ' : ℝ → ℝ := fun t ↦ σ * (-c * ψ t - reaction s (φ t))
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hφ_bd 0 le_rfl)
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hψ_bd 0 le_rfl)
  have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  have hψ'_bd : ∀ t ≥ 0, |ψ' t| ≤ c * D + M ^ 3 := fun t ht ↦ by
    have hr := (abs_reaction_le_cube hs.le (φ t)).trans
      (pow_le_pow_left₀ (abs_nonneg _) (hφ_bd t ht) 3)
    dsimp only [ψ']
    rw [abs_mul, hσ_abs, one_mul]
    exact (abs_sub _ _).trans (add_le_add
      (by rw [abs_mul, abs_neg, abs_of_pos hc]
          exact mul_le_mul_of_nonneg_left (hψ_bd t ht) hc.le)
      hr)
  have hψ2_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt (fun u ↦ ψ u ^ 2) (0 + 2 * ψ t * ψ' t) t :=
    fun t _ ↦ by
      simpa [Function.comp_def, zero_add] using
        ((hasDerivAt_pow 2 (ψ t)).comp t (hψ_deriv t)).congr_deriv (by ring)
  have hν_bd : ∀ t ≥ (0 : ℝ), ‖2 * ψ t * ψ' t‖ ≤ 2 * D * (c * D + M ^ 3) := fun t ht ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hψ_bd t ht) two_pos.le) (hψ'_bd t ht)
      (abs_nonneg _) (by positivity)
  have hψ'_cont : Continuous ψ' := continuous_const.mul ((continuous_const.mul hψ_cont).sub
    ((contDiff_reaction hs.le 0).continuous.comp hφ_cont))
  have hψ2_lim : Tendsto (fun t ↦ ψ t ^ 2) atTop (𝓝 0) :=
    (ODE.tendsto_zero_of_integrableOn_of_hasDerivAt_add_bound hψ2_int hψ2_deriv
      integrableOn_zero ((hψ_cont.const_mul 2).mul hψ'_cont).aestronglyMeasurable hν_bd).2
  have hψ_lim : Tendsto ψ atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at hψ2_lim ⊢
    intro ε hε
    obtain ⟨T, hT⟩ := hψ2_lim (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨T, fun t ht ↦ ?_⟩
    have hlt := hT t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _), ← sq_abs] at hlt
    rw [Real.dist_eq, sub_zero]
    exact (sq_lt_sq₀ (abs_nonneg _) hε.le).mp hlt
  have hψ'_lim := tendsto_deriv_zero_of_tendsto_zero_of_bounded_snd_deriv
    (B := c * (c * D + M ^ 3) + (9 / (8 * s)) * D) (by positivity) (fun t _ ↦ hψ_deriv t)
    (fun t _ ↦ (((hψ_deriv t).const_mul (-c)).sub
      ((hasDerivAt_reaction hs.le (φ t)).comp t (hφ_deriv t))).const_mul σ)
    (fun t ht ↦ by
      have hdr :
          |(φ t) ^ 2 * (3 + s * (φ t) ^ 2) / (1 + s * (φ t) ^ 2) ^ 2| ≤ 9 / (8 * s) := by
        rw [abs_of_nonneg (by positivity), ← (hasDerivAt_reaction hs.le (φ t)).deriv]
        exact deriv_reaction_le hs (φ t)
      rw [abs_mul, hσ_abs, one_mul]
      refine (abs_sub _ _).trans ?_
      simp only [abs_mul, abs_neg, abs_of_pos hc, hσ_abs, one_mul]
      rw [show |-c * ψ t - reaction s (φ t)| = |ψ' t| by
        dsimp [ψ']; rw [abs_mul, hσ_abs, one_mul]]
      exact add_le_add (mul_le_mul_of_nonneg_left (hψ'_bd t ht) hc.le)
        (mul_le_mul hdr (hψ_bd t ht) (abs_nonneg _) (by positivity))) hψ_lim
  have hreac_lim : Tendsto (fun t ↦ reaction s (φ t)) atTop (𝓝 0) := by
    have hsub := (hψ_lim.const_mul (-c)).sub (hψ'_lim.const_mul σ)
    rw [mul_zero, mul_zero, sub_zero] at hsub
    exact hsub.congr fun t ↦ by rcases hσ with rfl | rfl <;> ring
  exact ⟨hψ2_lim, hψ_lim, tendsto_zero_of_reaction_tendsto_zero hs hφ_bd hreac_lim⟩

/-- For `c > 0` and `s > 0`, every orbit `planarSol c s hs p₀` converges to `(0, 0)` as
`ξ → +∞`. -/
theorem tendsto_planarSol_zero_atTop {c s : ℝ} (hc : 0 < c) (hs : 0 < s) (p₀ : ℝ × ℝ) :
    Tendsto (planarSol c s hs p₀) atTop (𝓝 (0, 0)) := by
  let γ := planarSol c s hs p₀
  obtain ⟨M, hM⟩ := bounded_planarSol_Ici hc.le hs p₀
  have hψ2_int : IntegrableOn (fun ξ ↦ (γ ξ).2 ^ 2) (Ici (0 : ℝ)) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (energy s p₀ / c) 0
      (fun T ↦ ((continuous_planarSol_apply c hs p₀).snd.pow 2).integrableOn_Ioc) tendsto_id ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with T _
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := T)
      (fun ξ _ ↦ hasDerivAt_energy_planarSol c hs p₀ ξ)
      ((((continuous_planarSol_apply c hs p₀).snd.pow 2).const_mul (-c)).intervalIntegrable 0 T)
    simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
    rw [intervalIntegral.integral_const_mul (-c)] at hFTC
    change ∫ ξ in (0 : ℝ)..T, (γ ξ).2 ^ 2 ≤ energy s p₀ / c
    rw [show planarSol c s hs p₀ 0 = p₀ from planarSol_zero c hs p₀] at hFTC
    exact (le_div_iff₀ hc).mpr (by linarith [energy_nonneg hs (γ T)])
  have hres := tendsto_deriv_and_state_zero_halfline hc hs
    (fun ξ hξ ↦ (le_max_left _ _).trans (hM ξ hξ))
    (fun ξ hξ ↦ (le_max_right _ _).trans (hM ξ hξ))
    (continuous_planarSol_apply c hs p₀).fst (continuous_planarSol_apply c hs p₀).snd hψ2_int
    (Or.inl rfl) (fun ξ ↦ by simpa using hasDerivAt_planarSol_fst c hs p₀ ξ)
    (fun ξ ↦ by simpa using hasDerivAt_planarSol_snd c hs p₀ ξ)
  exact hres.2.2.prodMk_nhds hres.2.1

/-- For `c > 0` and `s > 0`, every global `C²` profile solution satisfies
`φ(ξ) → 0` and `φ'(ξ) → 0` as `ξ → +∞`. -/
theorem isProfileSolution_tendsto_zero_atTop {c s : ℝ} (hc : 0 < c) (hs : 0 < s)
    {φ : ℝ → ℝ} (hφ : IsProfileSolution s c φ) :
    Tendsto φ atTop (𝓝 0) ∧ Tendsto (deriv φ) atTop (𝓝 0) := by
  have hlim := tendsto_planarSol_zero_atTop hc hs (φ 0, deriv φ 0)
  rw [show planarSol c s hs (φ 0, deriv φ 0) = fun ξ ↦ (φ ξ, deriv φ ξ) from
    funext fun ξ ↦ (eq_planarSol_of_isProfileSolution hs hφ ξ).symm] at hlim
  exact ⟨(continuous_fst.tendsto (0, 0)).comp hlim, (continuous_snd.tendsto (0, 0)).comp hlim⟩

end ForwardConvergence

/-! ### 3. Backward Unboundedness and Non-Existence of Front Waves -/

section BackwardUnboundedness

private lemma deriv_le_div_atBot_of_bounded_isProfileSolution {c s M : ℝ}
    (hc : 0 < c) (hs : 0 < s) {φ : ℝ → ℝ} (hφ : IsProfileSolution s c φ)
    (hM : ∀ ξ ≤ 0, |φ ξ| ≤ M) : ∀ ξ ≤ 0, deriv φ ξ ≤ M ^ 3 / c := by
  have hM0 : 0 ≤ M := (abs_nonneg (φ 0)).trans (hM 0 le_rfl)
  let R : ℝ := M ^ 3
  let g : ℝ → ℝ := fun t ↦ Real.exp (c * t) * deriv φ t
  have hg_cont : Continuous fun t ↦ -Real.exp (c * t) * reaction s (φ t) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).neg).mul
      ((contDiff_reaction hs.le 0).continuous.comp hφ.contDiff.continuous)
  have hexp_cont : Continuous fun t : ℝ ↦ R * Real.exp (c * t) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  intro b hb0
  by_contra hnot
  let δ : ℝ := deriv φ b - R / c
  have hδ : 0 < δ := sub_pos.mpr (lt_of_not_ge hnot)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (-Real.exp (c * t) * reaction s (φ t)) t := fun t ↦
    ((by simpa [mul_comm] using ((hasDerivAt_id' t).const_mul c).exp :
      HasDerivAt (fun u ↦ Real.exp (c * u)) (c * Real.exp (c * t)) t).mul
        (hφ.hasDerivAt_deriv t)).congr_deriv (by ring)
  have hderiv_lb : ∀ a ≤ b, δ ≤ deriv φ a := fun a hab ↦ by
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
      (fun t _ ↦ hg_deriv t) (hg_cont.intervalIntegrable a b)
    have hFTC2 : ∫ t in a..b, (R * Real.exp (c * t)) =
        (R / c) * Real.exp (c * b) - (R / c) * Real.exp (c * a) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
        (fun t _ ↦ ((((hasDerivAt_id' t).const_mul c).exp).const_mul (R / c)).congr_deriv
          (by field_simp [hc.ne'])) (hexp_cont.intervalIntegrable a b)
    have hbd_int : |g b - g a| ≤ (R / c) * (Real.exp (c * b) - Real.exp (c * a)) := by
      rw [← hFTC, show (R / c) * (Real.exp (c * b) - Real.exp (c * a)) =
          ∫ t in a..b, (R * Real.exp (c * t)) by linarith]
      simpa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hM0 3) (Real.exp_pos _).le)]
        using intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
          (f := fun t ↦ -Real.exp (c * t) * reaction s (φ t))
          (g := fun t ↦ R * Real.exp (c * t)) hab (ae_of_all volume fun t ht ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _), mul_comm]
            exact mul_le_mul_of_nonneg_right ((abs_reaction_le_cube hs.le (φ t)).trans
              (pow_le_pow_left₀ (abs_nonneg _) (hM t (ht.2.trans hb0)) 3)) (Real.exp_pos _).le)
          (hexp_cont.intervalIntegrable a b)
    have h1 : Real.exp (c * b) * δ ≤ Real.exp (c * a) * deriv φ a := by
      have := (abs_le.mp hbd_int).2
      have : 0 ≤ (R / c) * Real.exp (c * a) := by positivity
      dsimp only [g, δ] at *
      linarith
    exact (mul_le_mul_iff_of_pos_left (Real.exp_pos _)).mp
      ((mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hab hc.le))
        hδ.le).trans h1)
  let a : ℝ := b - (2 * M + 1) / δ
  have hab : a ≤ b := by dsimp only [a]; linarith [show 0 < (2 * M + 1) / δ by positivity]
  have hFTC_φ := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (fun t _ ↦ hφ.hasDerivAt t)
    ((hφ.contDiff.continuous_deriv (by norm_num)).intervalIntegrable a b)
  have hlow : (b - a) * δ ≤ φ b - φ a := by
    rw [← hFTC_φ, ← smul_eq_mul, ← intervalIntegral.integral_const (c := δ) (a := a) (b := b)]
    exact intervalIntegral.integral_mono_on hab (continuous_const.intervalIntegrable a b)
      ((hφ.contDiff.continuous_deriv (by norm_num)).intervalIntegrable a b)
      fun t ht ↦ hderiv_lb t ht.2
  have hba : (b - a) * δ = 2 * M + 1 := by dsimp only [a]; field_simp [hδ.ne']; ring
  linarith [(abs_le.mp (hM b hb0)).2, (abs_le.mp (hM a (hab.trans hb0))).1]

private lemma bounded_deriv_atBot_of_bounded_isProfileSolution {c s M : ℝ}
    (hc : 0 < c) (hs : 0 < s) {φ : ℝ → ℝ} (hφ : IsProfileSolution s c φ)
    (hM : ∀ ξ ≤ 0, |φ ξ| ≤ M) : ∀ ξ ≤ 0, |deriv φ ξ| ≤ M ^ 3 / c := fun ξ hξ ↦ by
  refine abs_le.mpr ⟨?_, deriv_le_div_atBot_of_bounded_isProfileSolution hc hs hφ hM ξ hξ⟩
  have hneg := deriv_le_div_atBot_of_bounded_isProfileSolution hc hs hφ.neg
    (fun t ht ↦ by simpa only [abs_neg] using hM t ht) ξ hξ
  have hd : deriv (fun x ↦ -φ x) ξ = -deriv φ ξ := (hφ.hasDerivAt ξ).neg.deriv
  linarith

/-- For `c > 0` and `s > 0`, any global `C²` profile solution bounded on `(-∞, 0]` vanishes
identically. -/
theorem bounded_atBot_eq_zero_of_isProfileSolution {c s : ℝ} (hc : 0 < c) (hs : 0 < s)
    {φ : ℝ → ℝ} (hφ : IsProfileSolution s c φ) (hb : ∃ M : ℝ, ∀ ξ ≤ 0, |φ ξ| ≤ M) :
    ∀ ξ : ℝ, φ ξ = 0 := by
  obtain ⟨M, hM⟩ := hb
  have hM0 : 0 ≤ M := (abs_nonneg (φ 0)).trans (hM 0 le_rfl)
  have hd_bd := bounded_deriv_atBot_of_bounded_isProfileSolution hc hs hφ hM
  let D : ℝ := M ^ 3 / c
  let γ := planarSol c s hs (φ 0, deriv φ 0)
  have hγ_eq : ∀ ξ : ℝ, γ ξ = (φ ξ, deriv φ ξ) :=
    fun ξ ↦ (eq_planarSol_of_isProfileSolution hs hφ ξ).symm
  let ψb : ℝ → ℝ := fun t ↦ deriv φ (-t)
  let E_max : ℝ := D ^ 2 / 2 + potential s M
  have hE_bd : ∀ t ≥ 0, energy s (γ (-t)) ≤ E_max := fun t ht ↦ by
    rw [hγ_eq (-t), energy_apply]
    have ht0 : -t ≤ 0 := neg_nonpos.mpr ht
    have h2 : (deriv φ (-t)) ^ 2 / 2 ≤ D ^ 2 / 2 := by
      have : (deriv φ (-t)) ^ 2 ≤ D ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hd_bd (-t) ht0) 2
      linarith
    have hpot : potential s (φ (-t)) ≤ potential s M := by
      rw [show potential s (φ (-t)) = potential s |φ (-t)| by
        rcases le_total 0 (φ (-t)) with h | h <;>
          [rw [abs_of_nonneg h]; rw [abs_of_nonpos h, potential_neg]]]
      exact (strictMonoOn_potential_Ici hs).monotoneOn (abs_nonneg _) hM0 (hM (-t) ht0)
    exact add_le_add h2 hpot
  have hψb2_int : IntegrableOn (fun t ↦ ψb t ^ 2) (Ici (0 : ℝ)) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    have hψb_cont : Continuous ψb :=
      (hφ.contDiff.continuous_deriv (by norm_num)).comp continuous_neg
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (E_max / c) 0
      (fun T ↦ (hψb_cont.pow 2).integrableOn_Ioc) tendsto_id ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with T hT
    have hderiv_Eb : ∀ t : ℝ, HasDerivAt (fun u ↦ energy s (γ (-u))) (c * ψb t ^ 2) t :=
      fun t ↦ by
        have hd := (hasDerivAt_energy_planarSol c hs (φ 0, deriv φ 0) (-t)).scomp t
          (hasDerivAt_neg t)
        rw [show (γ (-t)).2 = ψb t by simp [ψb, hγ_eq (-t)]] at hd
        exact hd.congr_deriv (by ring)
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := T)
      (fun t _ ↦ hderiv_Eb t) (((hψb_cont.pow 2).const_mul c).intervalIntegrable 0 T)
    simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
    change ∫ t in (0 : ℝ)..T, ψb t ^ 2 ≤ E_max / c
    have hγ0 : γ (-0) = (φ 0, deriv φ 0) := by rw [neg_zero]; exact planarSol_zero c hs _
    rw [intervalIntegral.integral_const_mul c, hγ0] at hFTC
    exact (le_div_iff₀ hc).mpr (by linarith [hE_bd T hT.le, energy_nonneg hs (φ 0, deriv φ 0)])
  have hres := tendsto_deriv_and_state_zero_halfline hc hs
    (fun t ht ↦ hM (-t) (neg_nonpos.mpr ht)) (fun t ht ↦ hd_bd (-t) (neg_nonpos.mpr ht))
    (hφ.contDiff.continuous.comp continuous_neg)
    ((hφ.contDiff.continuous_deriv (by norm_num)).comp continuous_neg) hψb2_int (Or.inr rfl)
    (fun t ↦ ((hφ.hasDerivAt (-t)).scomp t (hasDerivAt_neg t)).congr_deriv (by ring))
    (fun t ↦ ((hφ.hasDerivAt_deriv (-t)).scomp t (hasDerivAt_neg t)).congr_deriv (by ring))
  have hEb_lim : Tendsto (fun t ↦ energy s (γ (-t))) atTop (𝓝 0) := by
    have hpot := (continuous_iff_continuousAt.mpr
      fun x ↦ (hasDerivAt_potential hs x).continuousAt).continuousAt.tendsto.comp hres.2.2
    rw [potential_zero] at hpot
    rw [show (fun t ↦ energy s (γ (-t))) = fun t ↦ ψb t ^ 2 / 2 + potential s (φ (-t)) from
      funext fun t ↦ by simp [energy_apply, hγ_eq (-t), ψb]]
    have hadd := (hres.1.div_const 2).add hpot
    rw [zero_div, add_zero] at hadd
    exact hadd
  intro ξ
  have hEξ : energy s (γ ξ) = 0 := by
    refine le_antisymm ?_ (energy_nonneg hs (γ ξ))
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hEb_lim ε hε
    have hlt := hT (max T (-ξ)) (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (energy_nonneg hs (γ (-(max T (-ξ)))))] at hlt
    exact (antitone_energy_planarSol hc.le hs (φ 0, deriv φ 0)
      (by linarith [le_max_right T (-ξ)])).trans (hlt.le.trans (by linarith))
  exact congrArg Prod.fst ((hγ_eq ξ).symm.trans ((energy_eq_zero_iff hs).mp hEξ))

/-- For `c > 0` and `s > 0`, any global `C²` profile solution with a finite limit `L` as
`ξ → -∞` must satisfy `L = 0` and vanish identically. -/
theorem tendsto_atBot_eq_zero_of_isProfileSolution {c s : ℝ} (hc : 0 < c) (hs : 0 < s)
    {φ : ℝ → ℝ} (hφ : IsProfileSolution s c φ) {L : ℝ} (hL : Tendsto φ atBot (𝓝 L)) :
    L = 0 ∧ ∀ ξ : ℝ, φ ξ = 0 := by
  obtain ⟨K, hK⟩ := eventually_atBot.mp (hL.eventually (Metric.ball_mem_nhds L zero_lt_one))
  obtain ⟨M₀, hM₀⟩ := (no_finite_blowup_isProfileSolution hφ).1 (min K 0) 0
  have hbd : ∀ ξ ≤ 0, |φ ξ| ≤ max M₀ (|L| + 1) := fun ξ hξ ↦ by
    rcases le_total ξ (min K 0) with hle | hge
    · have h1 := hK ξ (hle.trans (min_le_left _ _))
      rw [Real.dist_eq] at h1
      have htri : |φ ξ| ≤ |φ ξ - L| + |L| :=
        (abs_add_le (φ ξ - L) L).trans_eq' (congrArg abs (sub_add_cancel (φ ξ) L))
      exact le_max_of_le_right (htri.trans (by linarith))
    · exact le_max_of_le_left (hM₀ ξ ⟨hge, hξ⟩)
  have hzero := bounded_atBot_eq_zero_of_isProfileSolution hc hs hφ ⟨_, hbd⟩
  exact ⟨tendsto_nhds_unique hL (tendsto_const_nhds.congr fun ξ ↦ (hzero ξ).symm), hzero⟩

/-- For `c > 0` and `s > 0`, there is no front-type traveling wave connecting `1` at `-∞` to `0`
at `+∞`. -/
theorem not_exists_front_traveling_wave {c s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    ¬ ∃ φ : ℝ → ℝ,
      IsProfileSolution s c φ ∧ Tendsto φ atBot (𝓝 1) ∧ Tendsto φ atTop (𝓝 0) := by
  rintro ⟨φ, hφ, hbot, _⟩
  have h1 := (tendsto_atBot_eq_zero_of_isProfileSolution hc hs hφ hbot).1
  norm_num at h1

/-- For `c > 0` and `s > 0`, every nontrivial global `C²` profile solution is unbounded as
`ξ → -∞`. -/
theorem unbounded_atBot_of_isProfileSolution_ne_zero {c s : ℝ} (hc : 0 < c) (hs : 0 < s)
    {φ : ℝ → ℝ} (hφ : IsProfileSolution s c φ) (hne : ∃ ξ₀ : ℝ, φ ξ₀ ≠ 0) :
    ∀ M : ℝ, ∃ ξ ≤ 0, M < |φ ξ| := by
  intro M
  by_contra hnot
  push Not at hnot
  obtain ⟨ξ₀, hξ₀⟩ := hne
  exact hξ₀ (bounded_atBot_eq_zero_of_isProfileSolution hc hs hφ ⟨M, hnot⟩ ξ₀)

end BackwardUnboundedness

end Papers.arxiv_2605_07198
