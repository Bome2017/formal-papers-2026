module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Wu, Tomás Arias, "Vacuum Wannier
   Functions for First-Principles Scattering and Photoemission", arXiv:2603.14105 (v1),
   https://arxiv.org/abs/2603.14105v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Effective-Mass Photoemission Baselines and Inversion-Symmetry Selection Rules

Formalizes the analytic photoemission observables and symmetry selection rules of Wu and Arias
(`arXiv:2603.14105v1`):

1. **Isotropic longitudinal energy spread**: For longitudinal kinetic energy
   $E_{\mathrm{L}}(u) = E_{\mathrm{excess}} u^2$ with direction cosine $u \in [0, 1]$, the
   mean, second moment, variance, and rms energy spread satisfy
   $\sigma_{E_{\mathrm{L}}} = \frac{2}{3\sqrt{5}} E_{\mathrm{excess}}$, independent of the
   carrier effective masses.
2. **Multi-band effective-mass mean transverse energy (MTE)**: For valence bands indexed by
   $i \in \iota$ with effective masses $m_i^* > 0$ and free-electron mass $m_e > 0$,
   $\mathrm{MTE} / E_{\mathrm{excess}} = \frac{2}{3}
   \bigl(\sum_i (m_i^* / (m_e + m_i^*))^{3/2}\bigr) /
   \bigl(\sum_i (m_i^* / (m_e + m_i^*))^{1/2}\bigr)$, reducing to $\frac{1}{3}$ for a single
   parabolic band with $m^* = m_e$ (the Dowell--Schmerge limit).
3. **Zone-center inversion-symmetry selection rules**: At $k_{\parallel} = 0$, a parity-odd
   dipole/momentum transition operator has vanishing matrix element between states of equal
   inversion parity. Thus the first-Born plane-wave matrix element vanishes identically, and
   the full Born-series scattered state preserves vanishing zone-center weight when the
   crystal potential commutes with transverse spatial inversion.

## Main declarations

- `longitudinalEnergy`: longitudinal kinetic energy $E_{\mathrm{excess}} u^2$ along the surface
  normal.
- `longitudinalEnergySpread`: rms longitudinal energy spread $\sigma_{E_{\mathrm{L}}}$.
- `longitudinalEnergySpread_eq`: proof that
  $\sigma_{E_{\mathrm{L}}} = \frac{2}{3\sqrt{5}} E_{\mathrm{excess}}$ for
  $E_{\mathrm{excess}} \ge 0$.
- `mteEstimate`: multi-band effective-mass mean transverse energy formula.
- `mteEstimate_dowell_schmerge`: reduction to $\frac{1}{3} E_{\mathrm{excess}}$ for a single
  parabolic band with $m^* = m_e$.
- `zone_center_matrix_element_eq_zero_of_parity`: vanishing of parity-odd transition matrix
  elements between states of identical inversion parity.
- `born_series_zone_center_vanishing`: persistence of vanishing zone-center optical matrix
  elements to all orders of the Born series under inversion symmetry.

## Source correspondence

- `submission.tex:98-111` (Eqs. `eqn:sigmaEL_estimate` and `eqn:mte_estimate`, Dowell--Schmerge
  reduction).
- `submission.tex:135` (two-band graphene and hexagonal boron-nitride effective-mass MTE slope
  benchmarks).
- `submission.tex:139-144` (inversion-symmetry protection of zone-center depletion in the
  first-Born and full Born-series photoemission matrix elements).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_14105

open scoped BigOperators
open MeasureTheory intervalIntegral

section LongitudinalSpread

/-- Longitudinal photoelectron kinetic energy $E_{\mathrm{L}}(u) = E_{\mathrm{excess}} u^2$ as a
function of the surface-normal direction cosine $u = \cos\theta \in [0, 1]$ at excess photon
energy $E_{\mathrm{excess}}$. -/
def longitudinalEnergy (excessEnergy u : ℝ) : ℝ :=
  excessEnergy * u ^ 2

/-- Definitional unfolding for `longitudinalEnergy`. -/
theorem longitudinalEnergy_def (excessEnergy u : ℝ) :
    longitudinalEnergy excessEnergy u = excessEnergy * u ^ 2 := by
  unfold longitudinalEnergy
  rfl

/-- Mean longitudinal kinetic energy
$\int_0^1 E_{\mathrm{L}}(u)\,du = \frac{1}{3} E_{\mathrm{excess}}$ over uniform direction cosines
$u \in [0, 1]$. -/
noncomputable def meanLongitudinalEnergy (excessEnergy : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, longitudinalEnergy excessEnergy u

/-- Second moment $\int_0^1 E_{\mathrm{L}}(u)^2\,du$ of the longitudinal kinetic energy over
uniform direction cosines $u \in [0, 1]$. -/
noncomputable def secondMomentLongitudinalEnergy (excessEnergy : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, (longitudinalEnergy excessEnergy u) ^ 2

/-- Variance
$\sigma_{E_{\mathrm{L}}}^2 = \mathbb{E}[E_{\mathrm{L}}^2] - \mathbb{E}[E_{\mathrm{L}}]^2$ of the
longitudinal kinetic energy distribution on $u \in [0, 1]$. -/
noncomputable def longitudinalEnergyVariance (excessEnergy : ℝ) : ℝ :=
  secondMomentLongitudinalEnergy excessEnergy - (meanLongitudinalEnergy excessEnergy) ^ 2

/-- Root-mean-square longitudinal energy spread
$\sigma_{E_{\mathrm{L}}} = \sqrt{\mathrm{Var}(E_{\mathrm{L}})}$ for excess energy
$E_{\mathrm{excess}}$. -/
noncomputable def longitudinalEnergySpread (excessEnergy : ℝ) : ℝ :=
  Real.sqrt (longitudinalEnergyVariance excessEnergy)

/-- Evaluation of the mean longitudinal kinetic energy:
$\int_0^1 E_{\mathrm{excess}} u^2\,du = \frac{1}{3} E_{\mathrm{excess}}$. -/
theorem meanLongitudinalEnergy_eq (excessEnergy : ℝ) :
    meanLongitudinalEnergy excessEnergy = excessEnergy / 3 := by
  unfold meanLongitudinalEnergy longitudinalEnergy
  rw [intervalIntegral.integral_const_mul]
  have hint : ∫ u in (0 : ℝ)..1, u ^ 2 = (1 : ℝ) / 3 := by
    rw [integral_pow]
    norm_num
  rw [hint]
  ring

/-- Evaluation of the second moment of longitudinal kinetic energy:
$\int_0^1 (E_{\mathrm{excess}} u^2)^2\,du = \frac{1}{5} E_{\mathrm{excess}}^2$. -/
theorem secondMomentLongitudinalEnergy_eq (excessEnergy : ℝ) :
    secondMomentLongitudinalEnergy excessEnergy = excessEnergy ^ 2 / 5 := by
  unfold secondMomentLongitudinalEnergy longitudinalEnergy
  have hfn : (fun u : ℝ ↦ (excessEnergy * u ^ 2) ^ 2) = fun u : ℝ ↦ excessEnergy ^ 2 * u ^ 4 := by
    ext u
    ring
  rw [hfn, intervalIntegral.integral_const_mul]
  have hint : ∫ u in (0 : ℝ)..1, u ^ 4 = (1 : ℝ) / 5 := by
    rw [integral_pow]
    norm_num
  rw [hint]
  ring

/-- Exact longitudinal energy variance
$\sigma_{E_{\mathrm{L}}}^2 = \frac{4}{45} E_{\mathrm{excess}}^2$. -/
theorem longitudinalEnergyVariance_eq (excessEnergy : ℝ) :
    longitudinalEnergyVariance excessEnergy = 4 / 45 * excessEnergy ^ 2 := by
  unfold longitudinalEnergyVariance
  rw [secondMomentLongitudinalEnergy_eq, meanLongitudinalEnergy_eq]
  ring

/-- Exact rms longitudinal energy spread
$\sigma_{E_{\mathrm{L}}} = \frac{2}{3\sqrt{5}} E_{\mathrm{excess}}$ for $E_{\mathrm{excess}} \ge 0$,
independent of the band effective masses. -/
theorem longitudinalEnergySpread_eq {excessEnergy : ℝ} (hE : 0 ≤ excessEnergy) :
    longitudinalEnergySpread excessEnergy = 2 / (3 * Real.sqrt 5) * excessEnergy := by
  unfold longitudinalEnergySpread
  rw [longitudinalEnergyVariance_eq]
  have h45 : (4 : ℝ) / 45 * excessEnergy ^ 2 = (2 / (3 * Real.sqrt 5) * excessEnergy) ^ 2 := by
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    calc
      (4 : ℝ) / 45 * excessEnergy ^ 2 = (4 / (9 * 5)) * excessEnergy ^ 2 := by norm_num
      _ = (4 / (9 * Real.sqrt 5 ^ 2)) * excessEnergy ^ 2 := by rw [hsq]
      _ = (2 / (3 * Real.sqrt 5) * excessEnergy) ^ 2 := by ring
  rw [h45, Real.sqrt_sq]
  positivity

/-- Numerical verification of the approximation $\sigma_{E_{\mathrm{L}}} / E_{\mathrm{excess}}
= \frac{2}{3\sqrt{5}} \in (0.298, 0.299)$ (matching $\approx 0.298\,E_{\mathrm{excess}}$). -/
theorem longitudinalEnergySpread_approx_bounds :
    (0.298 : ℝ) < longitudinalEnergySpread 1 ∧ longitudinalEnergySpread 1 < (0.299 : ℝ) := by
  rw [longitudinalEnergySpread_eq (by norm_num), mul_one]
  have h5_lo : (2.236 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h5_hi : Real.sqrt 5 < (2.237 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hpos : 0 < 3 * Real.sqrt 5 := by positivity
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hpos]
    linarith
  · rw [div_lt_iff₀ hpos]
    linarith

end LongitudinalSpread

section EffectiveMassMTE

/-- Dimensionless mass-ratio factor $\frac{m^*}{m_e + m^*}$ entering the multi-band
effective-mass mean transverse energy formula. -/
noncomputable def effectiveMassRatio (electronMass effMass : ℝ) : ℝ :=
  effMass / (electronMass + effMass)

/-- Definitional unfolding for `effectiveMassRatio`. -/
theorem effectiveMassRatio_def (electronMass effMass : ℝ) :
    effectiveMassRatio electronMass effMass = effMass / (electronMass + effMass) := by
  unfold effectiveMassRatio
  rfl

/-- Multi-band effective-mass mean transverse energy (MTE) estimate at excess energy
$E_{\mathrm{excess}}$ for free-electron mass $m_e$ and valence-band effective masses
$m^* : \iota \to \mathbb{R}$. -/
noncomputable def mteEstimate {ι : Type*} [Fintype ι] (electronMass : ℝ) (effMass : ι → ℝ)
    (excessEnergy : ℝ) : ℝ :=
  (2 / 3) * excessEnergy *
    (∑ i : ι, (effectiveMassRatio electronMass (effMass i)) ^ ((3 : ℝ) / 2)) /
    (∑ i : ι, (effectiveMassRatio electronMass (effMass i)) ^ ((1 : ℝ) / 2))

/-- Ratio $\mathrm{MTE} / E_{\mathrm{excess}}$ for nonzero excess energy
$E_{\mathrm{excess}} \neq 0$. -/
theorem mteEstimate_div_excess {ι : Type*} [Fintype ι] (electronMass : ℝ) (effMass : ι → ℝ)
    {excessEnergy : ℝ} (hE : excessEnergy ≠ 0) :
    mteEstimate electronMass effMass excessEnergy / excessEnergy =
      (2 / 3) * (∑ i : ι, (effectiveMassRatio electronMass (effMass i)) ^ ((3 : ℝ) / 2)) /
        (∑ i : ι, (effectiveMassRatio electronMass (effMass i)) ^ ((1 : ℝ) / 2)) := by
  unfold mteEstimate
  field_simp [hE]

/-- Single-band specialization (`ι = Unit`) of the effective-mass MTE formula for positive
free-electron mass $m_e > 0$ and positive effective mass $m^* > 0$:
$\mathrm{MTE} = \frac{2}{3} \frac{m^*}{m_e + m^*} E_{\mathrm{excess}}$. -/
theorem mteEstimate_single_band {electronMass effMass : ℝ} (hme : 0 < electronMass)
    (hm : 0 < effMass) (excessEnergy : ℝ) :
    mteEstimate electronMass (fun _ : Unit ↦ effMass) excessEnergy =
      (2 / 3) * effectiveMassRatio electronMass effMass * excessEnergy := by
  unfold mteEstimate
  simp only [Fintype.univ_punit, Finset.sum_singleton]
  have hr : 0 < effectiveMassRatio electronMass effMass := by
    unfold effectiveMassRatio
    positivity
  have h12 : (effectiveMassRatio electronMass effMass) ^ ((1 : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos hr _).ne'
  have h32 : (effectiveMassRatio electronMass effMass) ^ ((3 : ℝ) / 2) =
      effectiveMassRatio electronMass effMass *
        (effectiveMassRatio electronMass effMass) ^ ((1 : ℝ) / 2) := by
    conv_lhs => rw [show ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 by norm_num]
    rw [Real.rpow_add hr, Real.rpow_one]
  rw [h32]
  field_simp [h12]

/-- Reduction to the Dowell--Schmerge limit $\mathrm{MTE} = \frac{1}{3} E_{\mathrm{excess}}$ for a
single parabolic band with effective mass equal to the free-electron mass $m^* = m_e > 0$. -/
theorem mteEstimate_dowell_schmerge {electronMass : ℝ} (hme : 0 < electronMass)
    (excessEnergy : ℝ) :
    mteEstimate electronMass (fun _ : Unit ↦ electronMass) excessEnergy =
      (1 / 3) * excessEnergy := by
  rw [mteEstimate_single_band hme hme excessEnergy]
  unfold effectiveMassRatio
  have hne : electronMass ≠ 0 := hme.ne'
  field_simp [hne]
  ring

/-- Universal upper bound $\mathrm{MTE} < \frac{2}{3} E_{\mathrm{excess}}$ for any nonempty finite
family of valence bands with positive effective masses $m_i^* > 0$ at $E_{\mathrm{excess}} > 0$. -/
theorem mteEstimate_lt_two_thirds_excess {ι : Type*} [Fintype ι] [Nonempty ι]
    {electronMass : ℝ} (hme : 0 < electronMass) {effMass : ι → ℝ} (hm : ∀ i, 0 < effMass i)
    {excessEnergy : ℝ} (hE : 0 < excessEnergy) :
    mteEstimate electronMass effMass excessEnergy < (2 / 3) * excessEnergy := by
  unfold mteEstimate
  have hterm : ∀ i : ι,
      (effectiveMassRatio electronMass (effMass i)) ^ ((3 : ℝ) / 2) <
        (effectiveMassRatio electronMass (effMass i)) ^ ((1 : ℝ) / 2) := by
    intro i
    have hr0 : 0 < effectiveMassRatio electronMass (effMass i) := by
      unfold effectiveMassRatio
      have := hm i
      positivity
    have hr1 : effectiveMassRatio electronMass (effMass i) < 1 := by
      unfold effectiveMassRatio
      rw [div_lt_one (by have := hm i; linarith)]
      linarith
    have h32 : (effectiveMassRatio electronMass (effMass i)) ^ ((3 : ℝ) / 2) =
        effectiveMassRatio electronMass (effMass i) *
          (effectiveMassRatio electronMass (effMass i)) ^ ((1 : ℝ) / 2) := by
      conv_lhs => rw [show ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 by norm_num]
      rw [Real.rpow_add hr0, Real.rpow_one]
    rw [h32]
    exact mul_lt_of_lt_one_left (Real.rpow_pos_of_pos hr0 _) hr1
  have hsum_lt :
      ∑ i : ι, (effectiveMassRatio electronMass (effMass i)) ^ ((3 : ℝ) / 2) <
        ∑ i : ι, (effectiveMassRatio electronMass (effMass i)) ^ ((1 : ℝ) / 2) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ ↦ hterm i)
  have hden_pos :
      0 < ∑ i : ι, (effectiveMassRatio electronMass (effMass i)) ^ ((1 : ℝ) / 2) := by
    refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
    have hr0 : 0 < effectiveMassRatio electronMass (effMass i) := by
      unfold effectiveMassRatio
      have := hm i
      positivity
    exact Real.rpow_pos_of_pos hr0 _
  rw [div_lt_iff₀ hden_pos]
  nlinarith

/-- Sub-Dowell--Schmerge upper bound $\mathrm{MTE} < \frac{1}{3} E_{\mathrm{excess}}$ whenever
every contributing valence band has lighter effective mass $0 < m_i^* < m_e$ (explaining why
graphene and h-BN effective-mass baselines lie strictly below $1/3$). -/
theorem mteEstimate_lt_dowell_schmerge_of_lt {ι : Type*} [Fintype ι] [Nonempty ι]
    {electronMass : ℝ} (hme : 0 < electronMass) {effMass : ι → ℝ}
    (hm_pos : ∀ i, 0 < effMass i) (hm_lt : ∀ i, effMass i < electronMass)
    {excessEnergy : ℝ} (hE : 0 < excessEnergy) :
    mteEstimate electronMass effMass excessEnergy < (1 / 3) * excessEnergy := by
  unfold mteEstimate
  have hterm : ∀ i : ι,
      (effectiveMassRatio electronMass (effMass i)) ^ ((3 : ℝ) / 2) <
        (1 / 2) * (effectiveMassRatio electronMass (effMass i)) ^ ((1 : ℝ) / 2) := by
    intro i
    have hr0 : 0 < effectiveMassRatio electronMass (effMass i) := by
      unfold effectiveMassRatio
      have := hm_pos i
      positivity
    have hr_half : effectiveMassRatio electronMass (effMass i) < 1 / 2 := by
      unfold effectiveMassRatio
      rw [div_lt_div_iff₀ (by have := hm_pos i; linarith) (by norm_num)]
      linarith [hm_lt i]
    have h32 : (effectiveMassRatio electronMass (effMass i)) ^ ((3 : ℝ) / 2) =
        effectiveMassRatio electronMass (effMass i) *
          (effectiveMassRatio electronMass (effMass i)) ^ ((1 : ℝ) / 2) := by
      conv_lhs => rw [show ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 by norm_num]
      rw [Real.rpow_add hr0, Real.rpow_one]
    rw [h32]
    exact mul_lt_mul_of_pos_right hr_half (Real.rpow_pos_of_pos hr0 _)
  have hsum_lt :
      ∑ i : ι, (effectiveMassRatio electronMass (effMass i)) ^ ((3 : ℝ) / 2) <
        (1 / 2) * ∑ i : ι, (effectiveMassRatio electronMass (effMass i)) ^ ((1 : ℝ) / 2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ ↦ hterm i)
  have hden_pos :
      0 < ∑ i : ι, (effectiveMassRatio electronMass (effMass i)) ^ ((1 : ℝ) / 2) := by
    refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
    have hr0 : 0 < effectiveMassRatio electronMass (effMass i) := by
      unfold effectiveMassRatio
      have := hm_pos i
      positivity
    exact Real.rpow_pos_of_pos hr0 _
  rw [div_lt_iff₀ hden_pos]
  nlinarith

/-- Two-band graphene effective-mass slope ($m_1^* = 0.66\,m_e$, $m_2^* = 0.35\,m_e$) lies strictly
in $(0.215, 0.225)$ (rounding to the reported benchmark slope $0.22$). -/
theorem graphene_two_band_mte_slope_bounds {electronMass : ℝ} (hme : 0 < electronMass) :
    let m : Fin 2 → ℝ := ![0.66 * electronMass, 0.35 * electronMass]
    (0.215 : ℝ) < mteEstimate electronMass m 1 ∧ mteEstimate electronMass m 1 < (0.225 : ℝ) := by
  intro m
  have hr0 : effectiveMassRatio electronMass (m 0) = 66 / 166 := by
    simp only [m, Matrix.cons_val_zero, effectiveMassRatio]
    have hne : electronMass ≠ 0 := hme.ne'
    field_simp [hne]
    norm_num
  have hr1 : effectiveMassRatio electronMass (m 1) = 35 / 135 := by
    simp only [m, Matrix.cons_val_one, Matrix.cons_val_zero, effectiveMassRatio]
    have hne : electronMass ≠ 0 := hme.ne'
    field_simp [hne]
    norm_num
  have hval : mteEstimate electronMass m 1 =
      (2 / 3) * ((66 / 166 : ℝ) ^ ((3 : ℝ) / 2) + (35 / 135 : ℝ) ^ ((3 : ℝ) / 2)) /
        ((66 / 166 : ℝ) ^ ((1 : ℝ) / 2) + (35 / 135 : ℝ) ^ ((1 : ℝ) / 2)) := by
    unfold mteEstimate
    simp only [Fin.sum_univ_two, hr0, hr1, mul_one]
  rw [hval]
  have h32_a : (66 / 166 : ℝ) ^ ((3 : ℝ) / 2) = (66 / 166 : ℝ) * Real.sqrt (66 / 166) := by
    conv_lhs => rw [show ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 by norm_num]
    rw [Real.rpow_add (by norm_num), Real.rpow_one, Real.sqrt_eq_rpow]
  have h32_b : (35 / 135 : ℝ) ^ ((3 : ℝ) / 2) = (35 / 135 : ℝ) * Real.sqrt (35 / 135) := by
    conv_lhs => rw [show ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 by norm_num]
    rw [Real.rpow_add (by norm_num), Real.rpow_one, Real.sqrt_eq_rpow]
  rw [h32_a, h32_b, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  have hs1_lo : (0.630 : ℝ) < Real.sqrt (66 / 166) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hs1_hi : Real.sqrt (66 / 166) < (0.631 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hs2_lo : (0.509 : ℝ) < Real.sqrt (35 / 135) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hs2_hi : Real.sqrt (35 / 135) < (0.510 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hden : 0 < Real.sqrt (66 / 166) + Real.sqrt (35 / 135) := by linarith
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hden]
    nlinarith
  · rw [div_lt_iff₀ hden]
    nlinarith

/-- Two-band hexagonal boron-nitride effective-mass slope ($m_1^* = 0.81\,m_e$, $m_2^* = 0.43\,m_e$)
lies strictly in $(0.245, 0.255)$ (rounding to the reported benchmark slope $0.25$). -/
theorem hbn_two_band_mte_slope_bounds {electronMass : ℝ} (hme : 0 < electronMass) :
    let m : Fin 2 → ℝ := ![0.81 * electronMass, 0.43 * electronMass]
    (0.245 : ℝ) < mteEstimate electronMass m 1 ∧ mteEstimate electronMass m 1 < (0.255 : ℝ) := by
  intro m
  have hr0 : effectiveMassRatio electronMass (m 0) = 81 / 181 := by
    simp only [m, Matrix.cons_val_zero, effectiveMassRatio]
    have hne : electronMass ≠ 0 := hme.ne'
    field_simp [hne]
    norm_num
  have hr1 : effectiveMassRatio electronMass (m 1) = 43 / 143 := by
    simp only [m, Matrix.cons_val_one, Matrix.cons_val_zero, effectiveMassRatio]
    have hne : electronMass ≠ 0 := hme.ne'
    field_simp [hne]
    norm_num
  have hval : mteEstimate electronMass m 1 =
      (2 / 3) * ((81 / 181 : ℝ) ^ ((3 : ℝ) / 2) + (43 / 143 : ℝ) ^ ((3 : ℝ) / 2)) /
        ((81 / 181 : ℝ) ^ ((1 : ℝ) / 2) + (43 / 143 : ℝ) ^ ((1 : ℝ) / 2)) := by
    unfold mteEstimate
    simp only [Fin.sum_univ_two, hr0, hr1, mul_one]
  rw [hval]
  have h32_a : (81 / 181 : ℝ) ^ ((3 : ℝ) / 2) = (81 / 181 : ℝ) * Real.sqrt (81 / 181) := by
    conv_lhs => rw [show ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 by norm_num]
    rw [Real.rpow_add (by norm_num), Real.rpow_one, Real.sqrt_eq_rpow]
  have h32_b : (43 / 143 : ℝ) ^ ((3 : ℝ) / 2) = (43 / 143 : ℝ) * Real.sqrt (43 / 143) := by
    conv_lhs => rw [show ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 by norm_num]
    rw [Real.rpow_add (by norm_num), Real.rpow_one, Real.sqrt_eq_rpow]
  rw [h32_a, h32_b, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  have hs1_lo : (0.668 : ℝ) < Real.sqrt (81 / 181) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hs1_hi : Real.sqrt (81 / 181) < (0.670 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hs2_lo : (0.548 : ℝ) < Real.sqrt (43 / 143) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hs2_hi : Real.sqrt (43 / 143) < (0.549 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hden : 0 < Real.sqrt (81 / 181) + Real.sqrt (43 / 143) := by linarith
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hden]
    nlinarith
  · rw [div_lt_iff₀ hden]
    nlinarith

end EffectiveMassMTE

section InversionSymmetry

/-- A unitary spatial inversion operator $\mathcal{I}$ on a complex inner-product space $H$
satisfies $\mathcal{I}^2 = \mathrm{id}$ and preserves inner products. -/
def IsInversionOperator {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (invOp : H →ₗᵢ[ℂ] H) : Prop :=
  ∀ ψ : H, invOp (invOp ψ) = ψ

/-- An operator $O$ is parity-odd under an inversion isometry $\mathcal{I}$ if
$\langle \mathcal{I} u, O (\mathcal{I} v) \rangle = -\langle u, O v \rangle$ for all
$u, v \in H$. -/
def IsParityOddOperator {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (invOp : H →ₗᵢ[ℂ] H) (dipoleOp : H →ₗ[ℂ] H) : Prop :=
  ∀ u v : H, inner ℂ (invOp u) (dipoleOp (invOp v)) = -inner ℂ u (dipoleOp v)

/-- Zone-center optical selection rule: if initial and final states $\psi_i, \psi_f$ at
$k_{\parallel} = 0$ have identical inversion parity ($\mathcal{I}\psi_i = \eta \psi_i$ and
$\mathcal{I}\psi_f = \eta \psi_f$ with $\eta \in \{1, -1\}$), then any parity-odd transition
operator $O$ has vanishing matrix element $\langle \psi_f, O \psi_i \rangle = 0$. -/
theorem zone_center_matrix_element_eq_zero_of_parity {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {invOp : H →ₗᵢ[ℂ] H} {dipoleOp : H →ₗ[ℂ] H}
    (hOdd : IsParityOddOperator invOp dipoleOp) {ψi ψf : H} {η : ℂ}
    (hSign : η * η = 1) (hConj : starRingEnd ℂ η = η)
    (hParI : invOp ψi = η • ψi) (hParF : invOp ψf = η • ψf) :
    inner ℂ ψf (dipoleOp ψi) = 0 := by
  have h1 : inner ℂ (invOp ψf) (dipoleOp (invOp ψi)) = -inner ℂ ψf (dipoleOp ψi) :=
    hOdd ψf ψi
  have h2 : inner ℂ (invOp ψf) (dipoleOp (invOp ψi)) = inner ℂ ψf (dipoleOp ψi) := by
    rw [hParF, hParI, dipoleOp.map_smul η ψi, inner_smul_left, inner_smul_right, hConj]
    calc
      η * (η * inner ℂ ψf (dipoleOp ψi)) = (η * η) * inner ℂ ψf (dipoleOp ψi) := by ring
      _ = 1 * inner ℂ ψf (dipoleOp ψi) := by rw [hSign]
      _ = inner ℂ ψf (dipoleOp ψi) := one_mul _
  have hsum : inner ℂ ψf (dipoleOp ψi) + inner ℂ ψf (dipoleOp ψi) = 0 := by
    calc
      inner ℂ ψf (dipoleOp ψi) + inner ℂ ψf (dipoleOp ψi)
        = inner ℂ (invOp ψf) (dipoleOp (invOp ψi)) + inner ℂ ψf (dipoleOp ψi) := by rw [h2]
      _ = -inner ℂ ψf (dipoleOp ψi) + inner ℂ ψf (dipoleOp ψi) := by rw [h1]
      _ = 0 := neg_add_cancel _
  exact add_self_eq_zero.mp hsum

/-- Any eigenvalue $\eta$ of an inversion operator ($\mathcal{I}^2 = \mathrm{id}$) on a nonzero
state $\psi \neq 0$ satisfies $\eta^2 = 1$ (and hence $\overline{\eta} = \eta$ and
$\eta \in \{1, -1\}$). -/
theorem parity_sq_eq_one_of_isInversionOperator {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {invOp : H →ₗᵢ[ℂ] H} (hInv : IsInversionOperator invOp)
    {ψ : H} (hψ : ψ ≠ 0) {η : ℂ} (hPar : invOp ψ = η • ψ) :
    η * η = 1 ∧ starRingEnd ℂ η = η := by
  have hsq : (η * η) • ψ = (1 : ℂ) • ψ := by
    calc
      (η * η) • ψ = η • (η • ψ) := by rw [smul_smul]
      _ = η • invOp ψ := by rw [hPar]
      _ = invOp (η • ψ) := (invOp.map_smul η ψ).symm
      _ = invOp (invOp ψ) := by rw [hPar]
      _ = ψ := hInv ψ
      _ = (1 : ℂ) • ψ := (one_smul ℂ ψ).symm
  have hsub : ((η * η - 1) : ℂ) • ψ = 0 := by
    rw [sub_smul, hsq, sub_self]
  have hmul : η * η = 1 := sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hψ)
  refine ⟨hmul, ?_⟩
  rcases mul_eq_one_iff_eq_inv₀ (by intro h0; rw [h0, mul_zero] at hmul; exact zero_ne_one hmul)
      |>.mp hmul with _
  have hcases : (η - 1) * (η + 1) = 0 := by linear_combination hmul
  rcases mul_eq_zero.mp hcases with h1 | h1
  · have : η = 1 := sub_eq_zero.mp h1
    simp [this]
  · have : η = -1 := eq_neg_of_add_eq_zero_left h1
    simp [this]

/-- First-Born (plane-wave final state) zone-center vanishing directly from spatial inversion:
if $\mathcal{I}^2 = \mathrm{id}$, $O$ is parity-odd, and $\psi_i, \psi_0 \neq 0$ share the same
inversion eigenvalue $\eta$, then $\langle \psi_0, O \psi_i \rangle = 0$. -/
theorem first_born_zone_center_vanishing {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {invOp : H →ₗᵢ[ℂ] H} (hInv : IsInversionOperator invOp)
    {dipoleOp : H →ₗ[ℂ] H} (hOdd : IsParityOddOperator invOp dipoleOp)
    {ψ0 ψi : H} (hψ0 : ψ0 ≠ 0) {η : ℂ}
    (hPar0 : invOp ψ0 = η • ψ0) (hParI : invOp ψi = η • ψi) :
    inner ℂ ψ0 (dipoleOp ψi) = 0 := by
  obtain ⟨hSign, hConj⟩ := parity_sq_eq_one_of_isInversionOperator hInv hψ0 hPar0
  exact zone_center_matrix_element_eq_zero_of_parity hOdd hSign hConj hParI hPar0

/-- Order-$N$ finite Born-series zone-center vanishing: when the scattering kernel $T = G_0 V$
commutes with inversion $\mathcal{I}$, the $N$-th partial Born sum
$\psi_f^{(N)} = \sum_{k=0}^N T^k \psi_0$ preserves the incident plane-wave parity $\eta$ and
thus yields zero matrix element $\langle \psi_f^{(N)}, O \psi_i \rangle = 0$. -/
theorem finite_born_series_zone_center_vanishing {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {invOp : H →ₗᵢ[ℂ] H} (hInv : IsInversionOperator invOp)
    {dipoleOp scatterKernel : H →ₗ[ℂ] H} (hOdd : IsParityOddOperator invOp dipoleOp)
    (hComm : ∀ ψ : H, scatterKernel (invOp ψ) = invOp (scatterKernel ψ))
    {ψ0 ψi : H} (hψ0 : ψ0 ≠ 0) {η : ℂ}
    (hPar0 : invOp ψ0 = η • ψ0) (hParI : invOp ψi = η • ψi) (order : ℕ) :
    inner ℂ (∑ k ∈ Finset.range (order + 1), (scatterKernel ^ k) ψ0) (dipoleOp ψi) = 0 := by
  obtain ⟨hSign, hConj⟩ := parity_sq_eq_one_of_isInversionOperator hInv hψ0 hPar0
  have hpow : ∀ k : ℕ, invOp ((scatterKernel ^ k) ψ0) = η • ((scatterKernel ^ k) ψ0) := by
    intro k
    induction k with
    | zero => simpa using hPar0
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ← hComm, ih, scatterKernel.map_smul]
  have hParF : invOp (∑ k ∈ Finset.range (order + 1), (scatterKernel ^ k) ψ0) =
      η • (∑ k ∈ Finset.range (order + 1), (scatterKernel ^ k) ψ0) := by
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ hpow k
  exact zone_center_matrix_element_eq_zero_of_parity hOdd hSign hConj hParI hParF

/-- Full Born-series inversion-symmetry protection: if a Lippmann--Schwinger scattered state
$\psi_f$ solves $(I - T)\psi_f = \psi_0$ where $I - T$ is injective and the scattering kernel
$T = G_0 V$ commutes with spatial inversion $\mathcal{I}$, then $\psi_f$ inherits the inversion
parity of the incident plane wave $\psi_0$ ($\mathcal{I}\psi_0 = \eta \psi_0$) to all orders,
forcing $\langle \psi_f, O \psi_i \rangle = 0$ whenever $\mathcal{I}\psi_i = \eta \psi_i$. -/
theorem born_series_zone_center_vanishing {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {invOp : H →ₗᵢ[ℂ] H} {dipoleOp scatterKernel : H →ₗ[ℂ] H}
    (hOdd : IsParityOddOperator invOp dipoleOp)
    (hComm : ∀ ψ : H, scatterKernel (invOp ψ) = invOp (scatterKernel ψ))
    (hInj : Function.Injective ((LinearMap.id : H →ₗ[ℂ] H) - scatterKernel))
    {ψ0 ψi ψf : H} {η : ℂ} (hSign : η * η = 1) (hConj : starRingEnd ℂ η = η)
    (hPar0 : invOp ψ0 = η • ψ0) (hParI : invOp ψi = η • ψi)
    (hLS : ψf - scatterKernel ψf = ψ0) :
    inner ℂ ψf (dipoleOp ψi) = 0 := by
  have hParF : invOp ψf = η • ψf := by
    apply hInj
    change invOp ψf - scatterKernel (invOp ψf) = η • ψf - scatterKernel (η • ψf)
    calc
      invOp ψf - scatterKernel (invOp ψf)
        = invOp ψf - invOp (scatterKernel ψf) := by rw [hComm]
      _ = invOp (ψf - scatterKernel ψf) := (invOp.map_sub ψf (scatterKernel ψf)).symm
      _ = invOp ψ0 := by rw [hLS]
      _ = η • ψ0 := hPar0
      _ = η • (ψf - scatterKernel ψf) := by rw [hLS]
      _ = η • ψf - scatterKernel (η • ψf) := by rw [smul_sub, scatterKernel.map_smul η ψf]
  exact zone_center_matrix_element_eq_zero_of_parity hOdd hSign hConj hParI hParF

/-- Non-vacuity witness on $\mathbb{C}^2$ (even/odd parity sectors under reflection $(z_1, z_2)
\mapsto (z_1, -z_2)$) jointly satisfying `IsInversionOperator`, `IsParityOddOperator`,
commuting invertible Lippmann--Schwinger scattering $(I - T)\psi_f = \psi_0$, and nonzero
states $\psi_0, \psi_i, \psi_f$. -/
theorem inversion_parity_joint_satisfiability :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (invOp : H →ₗᵢ[ℂ] H) (dipoleOp scatterKernel : H →ₗ[ℂ] H)
      (ψ0 ψi ψf : H),
      ψ0 ≠ 0 ∧ ψi ≠ 0 ∧ ψf ≠ 0 ∧ dipoleOp ψi ≠ 0 ∧ scatterKernel ≠ 0 ∧
      IsInversionOperator invOp ∧ IsParityOddOperator invOp dipoleOp ∧
      (∀ ψ : H, scatterKernel (invOp ψ) = invOp (scatterKernel ψ)) ∧
      Function.Injective ((LinearMap.id : H →ₗ[ℂ] H) - scatterKernel) ∧
      invOp ψ0 = (1 : ℂ) • ψ0 ∧ invOp ψi = (1 : ℂ) • ψi ∧ ψf - scatterKernel ψf = ψ0 ∧
      inner ℂ ψf (dipoleOp ψi) = 0 := by
  let invMap : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    { toFun := fun v ↦ WithLp.toLp 2 ![v 0, -v 1]
      map_add' := fun u v ↦ by
        ext i
        fin_cases i <;> simp [add_comm]
      map_smul' := fun c v ↦ by
        ext i
        fin_cases i <;> simp }
  have hnorm : ∀ v : EuclideanSpace ℂ (Fin 2), ‖invMap v‖ = ‖v‖ := by
    intro v
    have hsq : ‖invMap v‖ ^ 2 = ‖v‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, invMap, LinearMap.coe_mk,
        AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, norm_neg]
    have h1 : 0 ≤ ‖invMap v‖ := norm_nonneg _
    have h2 : 0 ≤ ‖v‖ := norm_nonneg _
    nlinarith
  let invOp : EuclideanSpace ℂ (Fin 2) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    { toLinearMap := invMap
      norm_map' := hnorm }
  let dipoleOp : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    { toFun := fun v ↦ WithLp.toLp 2 ![v 1, v 0]
      map_add' := fun u v ↦ by
        ext i
        fin_cases i <;> simp
      map_smul' := fun c v ↦ by
        ext i
        fin_cases i <;> simp }
  let scatterKernel : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    ((1 / 2 : ℂ) • (LinearMap.id : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)))
  let ψ0 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let ψf : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![2, 0]
  have hInv : IsInversionOperator invOp := fun v ↦ by
    ext i
    fin_cases i <;> simp [invOp, invMap]
  have hOdd : IsParityOddOperator invOp dipoleOp := by
    intro u v
    simp only [invOp, invMap, dipoleOp, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.inner_apply, map_neg]
    ring
  have hComm : ∀ ψ, scatterKernel (invOp ψ) = invOp (scatterKernel ψ) := fun ψ ↦ by
    simp [scatterKernel]
  have hInj : Function.Injective ((LinearMap.id :
      EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) - scatterKernel) := by
    intro u v huv
    ext i
    have hcomp := congr_arg (fun w : EuclideanSpace ℂ (Fin 2) ↦ (2 : ℂ) * w i) huv
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, scatterKernel] at hcomp
    linear_combination hcomp
  have hLS : ψf - scatterKernel ψf = ψ0 := by
    ext i
    fin_cases i
    · simp [scatterKernel, ψf, ψ0]
      norm_num
    · simp [scatterKernel, ψf, ψ0]
  have hPar0 : invOp ψ0 = (1 : ℂ) • ψ0 := by
    ext i
    fin_cases i <;> simp [invOp, invMap, ψ0]
  have hψ0_ne : ψ0 ≠ 0 := fun h ↦ by
    have := congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h
    simp [ψ0] at this
  have hψf_ne : ψf ≠ 0 := fun h ↦ by
    have := congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h
    simp [ψf] at this
  have hdip_ne : dipoleOp ψ0 ≠ 0 := fun h ↦ by
    have := congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) h
    simp [dipoleOp, ψ0] at this
  have hsc_ne : scatterKernel ≠ 0 := fun h ↦ by
    have := congr_arg (fun T :
        EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) ↦ (T ψ0) 0) h
    simp [scatterKernel, ψ0] at this
  refine ⟨EuclideanSpace ℂ (Fin 2), inferInstance, inferInstance, invOp, dipoleOp,
    scatterKernel, ψ0, ψ0, ψf, hψ0_ne, hψ0_ne, hψf_ne, hdip_ne, hsc_ne, hInv, hOdd, hComm,
    hInj, hPar0, hPar0, hLS, ?_⟩
  exact born_series_zone_center_vanishing hOdd hComm hInj (by ring) (by simp) hPar0 hPar0 hLS

/-- Higher-order symmetry-breaking witness (corresponding to heteropolar h-BN vs. centrosymmetric
graphene): even when the first-Born matrix element $\langle \psi_0, O \psi_i \rangle = 0$
vanishes by parity, a scattering kernel $T$ that breaks spatial inversion symmetry produces a
Lippmann--Schwinger state $\psi_f$ with $(I - T)\psi_f = \psi_0$ and nonzero zone-center matrix
element $\langle \psi_f, O \psi_i \rangle \neq 0$. -/
theorem broken_inversion_born_series_nonzero :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (invOp : H →ₗᵢ[ℂ] H) (dipoleOp scatterKernel : H →ₗ[ℂ] H)
      (ψ0 ψi ψf : H),
      IsInversionOperator invOp ∧ IsParityOddOperator invOp dipoleOp ∧
      Function.Injective ((LinearMap.id : H →ₗ[ℂ] H) - scatterKernel) ∧
      invOp ψ0 = (1 : ℂ) • ψ0 ∧ invOp ψi = (1 : ℂ) • ψi ∧
      ψf - scatterKernel ψf = ψ0 ∧
      inner ℂ ψ0 (dipoleOp ψi) = 0 ∧
      inner ℂ ψf (dipoleOp ψi) ≠ 0 := by
  let invMap : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    { toFun := fun v ↦ WithLp.toLp 2 ![v 0, -v 1]
      map_add' := fun u v ↦ by
        ext i
        fin_cases i <;> simp [add_comm]
      map_smul' := fun c v ↦ by
        ext i
        fin_cases i <;> simp }
  have hnorm : ∀ v : EuclideanSpace ℂ (Fin 2), ‖invMap v‖ = ‖v‖ := by
    intro v
    have hsq : ‖invMap v‖ ^ 2 = ‖v‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, invMap, LinearMap.coe_mk,
        AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, norm_neg]
    nlinarith [norm_nonneg (invMap v), norm_nonneg v]
  let invOp : EuclideanSpace ℂ (Fin 2) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    { toLinearMap := invMap
      norm_map' := hnorm }
  let dipoleOp : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    { toFun := fun v ↦ WithLp.toLp 2 ![v 1, v 0]
      map_add' := fun u v ↦ by
        ext i
        fin_cases i <;> simp
      map_smul' := fun c v ↦ by
        ext i
        fin_cases i <;> simp }
  let scatterKernel : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    { toFun := fun v ↦ WithLp.toLp 2 ![0, v 0]
      map_add' := fun u v ↦ by
        ext i
        fin_cases i <;> simp
      map_smul' := fun c v ↦ by
        ext i
        fin_cases i <;> simp }
  let ψ0 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let ψf : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hInv : IsInversionOperator invOp := fun v ↦ by
    ext i
    fin_cases i <;> simp [invOp, invMap]
  have hOdd : IsParityOddOperator invOp dipoleOp := by
    intro u v
    simp only [invOp, invMap, dipoleOp, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.inner_apply, map_neg]
    ring
  have hInj : Function.Injective ((LinearMap.id :
      EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) - scatterKernel) := by
    intro u v huv
    ext i
    have h0 := congr_arg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0) huv
    have h1 := congr_arg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 1) huv
    simp only [LinearMap.sub_apply, LinearMap.id_apply, PiLp.sub_apply, scatterKernel,
      LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] at h0 h1
    fin_cases i
    · exact h0
    · change u.ofLp 1 = v.ofLp 1
      linear_combination h0 + h1
  have hPar0 : invOp ψ0 = (1 : ℂ) • ψ0 := by
    ext i
    fin_cases i <;> simp [invOp, invMap, ψ0]
  have hLS : ψf - scatterKernel ψf = ψ0 := by
    ext i
    fin_cases i <;> simp [scatterKernel, ψf, ψ0]
  have hFirst : inner ℂ ψ0 (dipoleOp ψ0) = 0 := by
    simp [dipoleOp, ψ0, PiLp.inner_apply, Fin.sum_univ_two]
  have hFull : inner ℂ ψf (dipoleOp ψ0) ≠ 0 := by
    simp [dipoleOp, ψf, ψ0, PiLp.inner_apply, Fin.sum_univ_two]
  exact ⟨EuclideanSpace ℂ (Fin 2), inferInstance, inferInstance, invOp, dipoleOp,
    scatterKernel, ψ0, ψ0, ψf, hInv, hOdd, hInj, hPar0, hPar0, hLS, hFirst, hFull⟩

end InversionSymmetry

end Papers.arxiv_2603_14105
