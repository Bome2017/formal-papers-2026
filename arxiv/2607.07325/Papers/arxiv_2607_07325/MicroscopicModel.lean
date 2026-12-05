module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. I. Hurtado, G. Cortés-Guillén, "Taming
   nonlinear energy diffusion: The case of time-crystal energy condensates", arXiv:2607.07325
   (v1), https://arxiv.org/abs/2607.07325v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Topology.Defs.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bulk-Driven Nonlinear Energy Diffusion Model (Microscopic Dynamics)

Formalization of Section II of P. I. Hurtado and G. Cortés-Guillén,
*Taming nonlinear energy diffusion: The case of time-crystal energy condensates*,
`arXiv:2607.07325v1`.

## Main declarations

- `EnergyConfig`: energy configurations on a periodic 1D lattice `ZMod L`.
- `pairEnergy`, `totalExitRate`, `escapeRateFactor`, `pairSelectProb`, `waitingTimePdf`:
  nearest-neighbor pair energies, escape rates, pair selection probabilities, and Poisson
  waiting-time density.
- `collideConfig`, `microCurrent`: stochastic energy-conserving collision rule
  (`\eqref{collisionrule}`) and instantaneous microscopic energy current (`\eqref{current}`).
- `tiltedAlphaPdf`: exponentially tilted collision-parameter probability density
  (`\eqref{alphapdf}`), together with normalization, positivity, local detailed balance
  (`\eqref{LDB}`, `\eqref{LDBalphas}`), uniqueness from local detailed balance, and the unbiased
  KMP limit `χ → 0`.

## Source correspondence

- `\label{sec2}` (`controlling-energy-diffusion-subm-v3.tex`, lines 157–202): periodic lattice
  `ZMod L`, pair selection probability `\Pi(i|\bm{\epsilon})`, waiting-time density
  `P(\delta\tau)`, collision rule `\eqref{collisionrule}`, local detailed balance `\eqref{LDB}`,
  microscopic current `\eqref{current}`, and tilted collision density `\eqref{alphapdf}`.
- `\label{sec3}` (`controlling-energy-diffusion-subm-v3.tex`, line 215): total exit rate
  `L \Omega(\bm{\epsilon}) = \sum_{k=1}^L \pi(\nu_k)`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_07325

open Filter MeasureTheory Set Topology
open scoped Interval

noncomputable section

/-- Energy configuration on a periodic 1D lattice with `L` sites. -/
abbrev EnergyConfig (L : ℕ) : Type := ZMod L → ℝ

/-- Physical nonnegativity predicate for an energy configuration on `ZMod L`. -/
def IsNonnegConfig {L : ℕ} (ε : EnergyConfig L) : Prop :=
  ∀ i : ZMod L, 0 ≤ ε i

@[simp]
theorem isNonnegConfig_iff {L : ℕ} (ε : EnergyConfig L) :
    IsNonnegConfig ε ↔ ∀ i : ZMod L, 0 ≤ ε i :=
  Iff.rfl

/-- Total energy `\sum_{i=1}^L \epsilon_i` of a lattice configuration. -/
def totalEnergy {L : ℕ} [NeZero L] (ε : EnergyConfig L) : ℝ :=
  ∑ i : ZMod L, ε i

/-- Definitional equation for `totalEnergy`. -/
theorem totalEnergy_def {L : ℕ} [NeZero L] :
    @totalEnergy L _ = fun ε ↦ ∑ i : ZMod L, ε i :=
  rfl

/-- Total energy of a nonnegative configuration is nonnegative. -/
theorem totalEnergy_nonneg {L : ℕ} [NeZero L] {ε : EnergyConfig L}
    (hε : IsNonnegConfig ε) : 0 ≤ totalEnergy ε :=
  Finset.sum_nonneg fun i _ ↦ hε i

/-- Spatial mean energy density `\rho_0 = L^{-1} \sum_{i=1}^L \epsilon_i`. -/
def meanDensity {L : ℕ} [NeZero L] (ε : EnergyConfig L) : ℝ :=
  totalEnergy ε / (L : ℝ)

/-- Definitional equation for `meanDensity`. -/
theorem meanDensity_def {L : ℕ} [NeZero L] :
    @meanDensity L _ = fun ε ↦ totalEnergy ε / (L : ℝ) :=
  rfl

/-- Mean energy density of a nonnegative configuration is nonnegative. -/
theorem meanDensity_nonneg {L : ℕ} [NeZero L] {ε : EnergyConfig L}
    (hε : IsNonnegConfig ε) : 0 ≤ meanDensity ε :=
  div_nonneg (totalEnergy_nonneg hε) (Nat.cast_nonneg L)

/-- Total pair energy `\nu_i(\bm{\epsilon}) = \epsilon_i + \epsilon_{i+1}` on bond `(i, i + 1)`. -/
def pairEnergy {L : ℕ} (ε : EnergyConfig L) (i : ZMod L) : ℝ :=
  ε i + ε (i + 1)

/-- Definitional equation for `pairEnergy`. -/
theorem pairEnergy_def {L : ℕ} :
    @pairEnergy L = fun ε i ↦ ε i + ε (i + 1) :=
  rfl

/-- Pointwise formula for `pairEnergy`. -/
@[simp]
theorem pairEnergy_apply {L : ℕ} (ε : EnergyConfig L) (i : ZMod L) :
    pairEnergy ε i = ε i + ε (i + 1) :=
  rfl

/-- Pair energy is nonnegative for a nonnegative configuration. -/
theorem pairEnergy_nonneg {L : ℕ} {ε : EnergyConfig L}
    (hε : IsNonnegConfig ε) (i : ZMod L) : 0 ≤ pairEnergy ε i :=
  add_nonneg (hε i) (hε (i + 1))

/-- Total escape rate `\sum_{k=1}^L \pi(\nu_k(\bm{\epsilon}))` from configuration `ε`. -/
def totalExitRate {L : ℕ} [NeZero L] (π : ℝ → ℝ) (ε : EnergyConfig L) : ℝ :=
  ∑ k : ZMod L, π (pairEnergy ε k)

/-- Definitional equation for `totalExitRate`. -/
theorem totalExitRate_def {L : ℕ} [NeZero L] :
    @totalExitRate L _ = fun π ε ↦ ∑ k : ZMod L, π (pairEnergy ε k) :=
  rfl

/-- Evaluation formula for `totalExitRate`. -/
theorem totalExitRate_apply {L : ℕ} [NeZero L] (π : ℝ → ℝ) (ε : EnergyConfig L) :
    totalExitRate π ε = ∑ k : ZMod L, π (pairEnergy ε k) :=
  rfl

/-- Normalized escape-rate factor `\Omega(\bm{\epsilon}) = L^{-1} \sum_{l=1}^L \pi(\nu_l)`. -/
def escapeRateFactor {L : ℕ} [NeZero L] (π : ℝ → ℝ) (ε : EnergyConfig L) : ℝ :=
  totalExitRate π ε / (L : ℝ)

/-- Definitional equation for `escapeRateFactor`. -/
theorem escapeRateFactor_def {L : ℕ} [NeZero L] :
    @escapeRateFactor L _ = fun π ε ↦ totalExitRate π ε / (L : ℝ) :=
  rfl

/-- Relation `L \Omega(\bm{\epsilon}) = \sum_{k=1}^L \pi(\nu_k)` for `L ≠ 0`. -/
theorem totalExitRate_eq_mul_escapeRateFactor {L : ℕ} [NeZero L]
    (π : ℝ → ℝ) (ε : EnergyConfig L) :
    totalExitRate π ε = (L : ℝ) * escapeRateFactor π ε := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  rw [escapeRateFactor, mul_div_cancel₀ _ hL]

/-- Pair selection probability `\Pi(i | \bm{\epsilon}) = \pi(\nu_i) / (L \Omega(\bm{\epsilon}))`. -/
def pairSelectProb {L : ℕ} [NeZero L] (π : ℝ → ℝ) (ε : EnergyConfig L) (i : ZMod L) : ℝ :=
  π (pairEnergy ε i) / ((L : ℝ) * escapeRateFactor π ε)

/-- Definitional equation for `pairSelectProb`. -/
theorem pairSelectProb_def {L : ℕ} [NeZero L] :
    @pairSelectProb L _ =
      fun π ε i ↦ π (pairEnergy ε i) / ((L : ℝ) * escapeRateFactor π ε) :=
  rfl

/-- Pair selection probabilities are nonnegative when the collision rate and escape factor are. -/
theorem pairSelectProb_nonneg {L : ℕ} [NeZero L] (π : ℝ → ℝ) (ε : EnergyConfig L) (i : ZMod L)
    (hπ : 0 ≤ π (pairEnergy ε i)) (hΩ : 0 ≤ escapeRateFactor π ε) :
    0 ≤ pairSelectProb π ε i :=
  div_nonneg hπ (mul_nonneg (Nat.cast_nonneg L) hΩ)

/-- Pair selection probabilities sum to `1` over all nearest-neighbor bonds. -/
theorem sum_pairSelectProb_eq_one {L : ℕ} [NeZero L] (π : ℝ → ℝ) (ε : EnergyConfig L)
    (hΩ : escapeRateFactor π ε ≠ 0) :
    ∑ i : ZMod L, pairSelectProb π ε i = 1 := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hden : (L : ℝ) * escapeRateFactor π ε ≠ 0 := mul_ne_zero hL hΩ
  simp only [pairSelectProb, ← Finset.sum_div]
  rw [← totalExitRate_apply, totalExitRate_eq_mul_escapeRateFactor]
  exact div_self hden

/-- Exponential waiting-time probability density
`P(\delta\tau) = \omega^{-1} e^{-\delta\tau/\omega}` with mean inverse exit rate
`\omega = \Omega(\bm{\epsilon})`. -/
def waitingTimePdf (ω δτ : ℝ) : ℝ :=
  (1 / ω) * Real.exp (-δτ / ω)

/-- Definitional equation for `waitingTimePdf`. -/
theorem waitingTimePdf_def :
    waitingTimePdf = fun ω δτ ↦ (1 / ω) * Real.exp (-δτ / ω) :=
  rfl

/-- Exponential waiting-time density is strictly positive for `0 < ω`. -/
theorem waitingTimePdf_pos {ω : ℝ} (hω : 0 < ω) (δτ : ℝ) :
    0 < waitingTimePdf ω δτ :=
  mul_pos (one_div_pos.mpr hω) (Real.exp_pos _)

/-- Normalization `\int_0^\infty P(\delta\tau) \, d(\delta\tau) = 1` for `0 < ω`. -/
theorem integral_waitingTimePdf_Ioi {ω : ℝ} (hω : 0 < ω) :
    ∫ δτ in Ioi (0 : ℝ), waitingTimePdf ω δτ = 1 := by
  have hderiv : ∀ δτ ∈ Ici (0 : ℝ),
      HasDerivAt (fun x ↦ -Real.exp (-x / ω)) (waitingTimePdf ω δτ) δτ := by
    intro δτ _
    have hd1 : HasDerivAt (fun x ↦ -x / ω) (-1 / ω) δτ := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id δτ).neg).div_const ω
    convert hd1.exp.neg using 1
    simp only [waitingTimePdf]
    ring
  have hlimTop : Tendsto (fun x ↦ -Real.exp (-x / ω)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun x : ℝ ↦ -x / ω) atTop atBot := by
      have : (fun x : ℝ ↦ -x / ω) = fun x ↦ -(x * ω⁻¹) := by
        ext x
        ring
      rw [this]
      exact tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const (inv_pos.mpr hω))
    simpa using (Real.tendsto_exp_atBot.comp hlin).neg
  have hnonneg : ∀ δτ ∈ Ioi (0 : ℝ), 0 ≤ waitingTimePdf ω δτ :=
    fun δτ _ ↦ (waitingTimePdf_pos hω δτ).le
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg hlimTop
  simp [hint]

/-- Post-collision energy configuration `\bm{\epsilon}_\alpha^{(i)}` after redistributing
pair energy `\nu_i` across `(i, i + 1)` with fraction `\alpha` at site `i` and `1 - \alpha`
at site `i + 1` (`\eqref{collisionrule}`). -/
def collideConfig {L : ℕ} (ε : EnergyConfig L) (i : ZMod L) (α : ℝ) :
    EnergyConfig L := by
  classical
  exact fun j ↦
    if j = i then α * pairEnergy ε i
    else if j = i + 1 then (1 - α) * pairEnergy ε i
    else ε j

/-- Definitional equation for `collideConfig`. -/
theorem collideConfig_def {L : ℕ} [DecidableEq (ZMod L)]
    (ε : EnergyConfig L) (i : ZMod L) (α : ℝ) :
    collideConfig ε i α = fun j ↦
      if j = i then α * pairEnergy ε i
      else if j = i + 1 then (1 - α) * pairEnergy ε i
      else ε j := by
  unfold collideConfig
  ext j
  split_ifs <;> rfl

private lemma zmod_succ_ne_self {L : ℕ} (hL : 2 ≤ L) (i : ZMod L) : i + 1 ≠ i := by
  intro h
  have h1 : (1 : ZMod L) = 0 := by
    simpa using congrArg (fun x : ZMod L ↦ x - i) h
  have hdvd : L ∣ 1 := (ZMod.natCast_eq_zero_iff 1 L).mp (by simpa using h1)
  have hle : L ≤ 1 := Nat.le_of_dvd zero_lt_one hdvd
  omega

/-- Post-collision energy at site `i` equals `\alpha \nu_i`. -/
@[simp]
theorem collideConfig_apply_self {L : ℕ} (ε : EnergyConfig L) (i : ZMod L) (α : ℝ) :
    collideConfig ε i α i = α * pairEnergy ε i := by
  classical
  rw [collideConfig_def]
  simp

/-- Post-collision energy at site `i + 1` equals `(1 - \alpha) \nu_i` when `2 ≤ L`. -/
theorem collideConfig_apply_succ {L : ℕ} (hL : 2 ≤ L)
    (ε : EnergyConfig L) (i : ZMod L) (α : ℝ) :
    collideConfig ε i α (i + 1) = (1 - α) * pairEnergy ε i := by
  classical
  rw [collideConfig_def]
  simp [zmod_succ_ne_self hL i]

/-- Post-collision energy is unchanged away from `{i, i + 1}`. -/
theorem collideConfig_apply_of_ne {L : ℕ} (ε : EnergyConfig L) {i j : ZMod L}
    (hji : j ≠ i) (hji1 : j ≠ i + 1) (α : ℝ) :
    collideConfig ε i α j = ε j := by
  classical
  rw [collideConfig_def]
  simp [hji, hji1]

/-- Local pair energy `\nu_i` is conserved by a collision at `(i, i + 1)` (`2 ≤ L`). -/
theorem collideConfig_pairEnergy {L : ℕ} (hL : 2 ≤ L)
    (ε : EnergyConfig L) (i : ZMod L) (α : ℝ) :
    pairEnergy (collideConfig ε i α) i = pairEnergy ε i := by
  rw [pairEnergy_apply, collideConfig_apply_self, collideConfig_apply_succ hL]
  ring

/-- Global total energy `\sum_{j=1}^L \epsilon_j` is conserved by every collision (`2 ≤ L`). -/
theorem collideConfig_totalEnergy {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (ε : EnergyConfig L) (i : ZMod L) (α : ℝ) :
    totalEnergy (collideConfig ε i α) = totalEnergy ε := by
  classical
  have hne : i + 1 ≠ i := zmod_succ_ne_self hL i
  simp only [totalEnergy]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ (i + 1)⟩),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ (i + 1)⟩)]
  have hrest :
      ∑ x ∈ (Finset.univ.erase i).erase (i + 1), collideConfig ε i α x =
        ∑ x ∈ (Finset.univ.erase i).erase (i + 1), ε x := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx1 : x ≠ i + 1 := (Finset.mem_erase.mp hx).1
    have hx0 : x ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    exact collideConfig_apply_of_ne ε hx0 hx1 α
  rw [hrest, collideConfig_apply_self, collideConfig_apply_succ hL, pairEnergy_apply]
  ring

/-- Nonnegativity of energies is preserved when `\alpha \in [0, 1]` and `2 ≤ L`. -/
theorem collideConfig_nonneg {L : ℕ} (hL : 2 ≤ L) {ε : EnergyConfig L}
    (hε : IsNonnegConfig ε) (i : ZMod L) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    IsNonnegConfig (collideConfig ε i α) := by
  intro j
  by_cases hji : j = i
  · subst hji
    rw [collideConfig_apply_self]
    exact mul_nonneg hα.1 (pairEnergy_nonneg hε j)
  · by_cases hji1 : j = i + 1
    · subst hji1
      rw [collideConfig_apply_succ hL]
      exact mul_nonneg (sub_nonneg.mpr hα.2) (pairEnergy_nonneg hε i)
    · rw [collideConfig_apply_of_ne ε hji hji1]
      exact hε j

/-- Reversing a collision with pre-collisional energy fraction `\beta = \epsilon_i / \nu_i`
restores the original configuration (`\nu_i ≠ 0`, `2 ≤ L`). -/
theorem collideConfig_involutive {L : ℕ} (hL : 2 ≤ L) (ε : EnergyConfig L) (i : ZMod L)
    (hν : pairEnergy ε i ≠ 0) (α : ℝ) :
    collideConfig (collideConfig ε i α) i (ε i / pairEnergy ε i) = ε := by
  ext j
  by_cases hji : j = i
  · subst hji
    rw [collideConfig_apply_self, collideConfig_pairEnergy hL, div_mul_cancel₀ _ hν]
  · by_cases hji1 : j = i + 1
    · subst hji1
      rw [collideConfig_apply_succ hL, collideConfig_pairEnergy hL]
      have hsub : 1 - ε i / pairEnergy ε i = ε (i + 1) / pairEnergy ε i := by
        rw [one_sub_div hν, pairEnergy_apply]
        ring
      rw [hsub, div_mul_cancel₀ _ hν]
    · rw [collideConfig_apply_of_ne _ hji hji1, collideConfig_apply_of_ne ε hji hji1]

/-- Microscopic energy current
`q(\bm{\epsilon}_\alpha^{(i)} | \bm{\epsilon}) = \epsilon_i - \alpha \nu_i`
exchanged across bond `(i, i + 1)` (`\eqref{current}`). -/
def microCurrent {L : ℕ} (ε : EnergyConfig L) (i : ZMod L) (α : ℝ) : ℝ :=
  ε i - α * pairEnergy ε i

/-- Definitional equation for `microCurrent`. -/
theorem microCurrent_def {L : ℕ} :
    @microCurrent L = fun ε i α ↦ ε i - α * pairEnergy ε i :=
  rfl

/-- Pointwise evaluation formula for `microCurrent`. -/
theorem microCurrent_apply {L : ℕ} (ε : EnergyConfig L) (i : ZMod L) (α : ℝ) :
    microCurrent ε i α = ε i - α * pairEnergy ε i :=
  rfl

/-- Bilinear form
`q(\bm{\epsilon}_\alpha^{(i)} | \bm{\epsilon}) = (1 - \alpha)\epsilon_i - \alpha \epsilon_{i+1}`
(`\eqref{current}`). -/
theorem microCurrent_eq_bilinear {L : ℕ} (ε : EnergyConfig L) (i : ZMod L) (α : ℝ) :
    microCurrent ε i α = (1 - α) * ε i - α * ε (i + 1) := by
  rw [microCurrent_apply, pairEnergy_apply]
  ring

/-- Fraction-difference form
`q(\bm{\epsilon}_\alpha^{(i)} | \bm{\epsilon}) = \nu_i (\beta - \alpha)`
with `\beta = \epsilon_i / \nu_i` (`\nu_i ≠ 0`). -/
theorem microCurrent_eq_fraction_sub {L : ℕ} (ε : EnergyConfig L) (i : ZMod L)
    (hν : pairEnergy ε i ≠ 0) (α : ℝ) :
    microCurrent ε i α = pairEnergy ε i * (ε i / pairEnergy ε i - α) := by
  rw [microCurrent_apply, mul_sub, mul_div_cancel₀ _ hν]
  ring

/-- Antisymmetry of the microscopic current under the reverse collision (`2 ≤ L`, `\nu_i ≠ 0`). -/
theorem microCurrent_antisymm {L : ℕ} (hL : 2 ≤ L) (ε : EnergyConfig L) (i : ZMod L)
    (hν : pairEnergy ε i ≠ 0) (α : ℝ) :
    microCurrent (collideConfig ε i α) i (ε i / pairEnergy ε i) = -microCurrent ε i α := by
  rw [microCurrent_apply, collideConfig_apply_self, collideConfig_pairEnergy hL,
    div_mul_cancel₀ _ hν, microCurrent_apply]
  ring

/-- Field- and energy-dependent tilted collision-parameter probability density
`f_\chi(\alpha | \nu) = \frac{2\chi\nu}{1 - e^{-2\chi\nu}} e^{-2\chi\nu\alpha}`, extended
continuously by `1` at `2\chi\nu = 0` (`\eqref{alphapdf}`). -/
def tiltedAlphaPdf (χ ν α : ℝ) : ℝ :=
  if 2 * χ * ν = 0 then 1
  else (2 * χ * ν) / (1 - Real.exp (-2 * χ * ν)) * Real.exp (-2 * χ * ν * α)

/-- Definitional equation for `tiltedAlphaPdf`. -/
theorem tiltedAlphaPdf_def :
    tiltedAlphaPdf = fun χ ν α ↦
      if 2 * χ * ν = 0 then 1
      else (2 * χ * ν) / (1 - Real.exp (-2 * χ * ν)) * Real.exp (-2 * χ * ν * α) :=
  rfl

/-- In the unbiased case `2\chi\nu = 0`, `tiltedAlphaPdf` reduces to the uniform density `1`. -/
@[simp]
theorem tiltedAlphaPdf_apply_zero {χ ν : ℝ} (h : 2 * χ * ν = 0) (α : ℝ) :
    tiltedAlphaPdf χ ν α = 1 :=
  ite_eq_left_iff.mpr fun hne ↦ absurd h hne

/-- Closed-form expression for `tiltedAlphaPdf` when `2\chi\nu ≠ 0` (`\eqref{alphapdf}`). -/
theorem tiltedAlphaPdf_apply_ne_zero {χ ν : ℝ} (h : 2 * χ * ν ≠ 0) (α : ℝ) :
    tiltedAlphaPdf χ ν α =
      (2 * χ * ν) / (1 - Real.exp (-2 * χ * ν)) * Real.exp (-2 * χ * ν * α) :=
  ite_eq_right_iff.mpr fun heq ↦ absurd heq h

/-- The tilted collision density `f_\chi(\alpha | \nu)` is strictly positive for all
`\chi, \nu, \alpha \in \mathbb{R}`. -/
theorem tiltedAlphaPdf_pos (χ ν α : ℝ) : 0 < tiltedAlphaPdf χ ν α := by
  by_cases h : 2 * χ * ν = 0
  · rw [tiltedAlphaPdf_apply_zero h]
    exact zero_lt_one
  · rw [tiltedAlphaPdf_apply_ne_zero h]
    refine mul_pos ?_ (Real.exp_pos _)
    rcases lt_or_gt_of_ne h with hneg | hpos
    · have hexp : 1 < Real.exp (-2 * χ * ν) := Real.one_lt_exp_iff.mpr (by linarith)
      exact div_pos_of_neg_of_neg hneg (by linarith)
    · have hexp : Real.exp (-2 * χ * ν) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      exact div_pos hpos (by linarith)

/-- Continuity of `α ↦ tiltedAlphaPdf χ ν α` on `ℝ`. -/
theorem continuous_tiltedAlphaPdf (χ ν : ℝ) : Continuous (tiltedAlphaPdf χ ν) := by
  by_cases h : 2 * χ * ν = 0
  · have hfn : tiltedAlphaPdf χ ν = fun _ ↦ (1 : ℝ) := funext (tiltedAlphaPdf_apply_zero h)
    rw [hfn]
    exact continuous_const
  · have hfn : tiltedAlphaPdf χ ν = fun α ↦
        (2 * χ * ν) / (1 - Real.exp (-2 * χ * ν)) * Real.exp (-2 * χ * ν * α) :=
      funext (tiltedAlphaPdf_apply_ne_zero h)
    rw [hfn]
    fun_prop

/-- Normalization `\int_0^1 f_\chi(\alpha | \nu) \, d\alpha = 1` on `[0, 1]`
(`\eqref{alphapdf}`). -/
theorem integral_tiltedAlphaPdf (χ ν : ℝ) :
    ∫ α in (0 : ℝ)..1, tiltedAlphaPdf χ ν α = 1 := by
  by_cases h : 2 * χ * ν = 0
  · have hfn : (fun α ↦ tiltedAlphaPdf χ ν α) = fun _ ↦ (1 : ℝ) :=
      funext (tiltedAlphaPdf_apply_zero h)
    rw [hfn]
    simp
  · let u : ℝ := 2 * χ * ν
    let c : ℝ := u / (1 - Real.exp (-u))
    have hu : u ≠ 0 := h
    have hfn : (fun α ↦ tiltedAlphaPdf χ ν α) = fun α ↦ c * Real.exp (-u * α) := by
      ext α
      rw [tiltedAlphaPdf_apply_ne_zero h]
      dsimp [c, u]
      simp only [neg_mul]
    rw [hfn, intervalIntegral.integral_const_mul]
    have hderiv : ∀ α ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun x ↦ -(1 / u) * Real.exp (-u * x)) (Real.exp (-u * α)) α := by
      intro α _
      have hd : HasDerivAt (fun x ↦ -u * x) (-u) α := by
        simpa using (hasDerivAt_id α).const_mul (-u)
      convert (hd.exp).const_mul (-(1 / u)) using 1
      field_simp [hu]
    have hint : IntervalIntegrable (fun x ↦ Real.exp (-u * x)) volume 0 1 :=
      (by fun_prop : Continuous fun x ↦ Real.exp (-u * x)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hsub : -(1 / u) * Real.exp (-u * 1) - -(1 / u) * Real.exp (-u * 0) =
        (1 - Real.exp (-u)) / u := by
      simp only [mul_one, mul_zero, Real.exp_zero]
      ring
    have hden : 1 - Real.exp (-u) ≠ 0 := by
      intro heq
      have h0 : -u = 0 := by
        have := congrArg Real.log (show Real.exp (-u) = 1 by linarith)
        simpa using this
      exact hu (by linarith)
    rw [hsub]
    dsimp [c]
    field_simp [hu, hden]

/-- Exponential invariance
`f_\chi(\alpha | \nu) e^{2\chi\nu\alpha} = f_\chi(\beta | \nu) e^{2\chi\nu\beta}`
for all `\alpha, \beta \in \mathbb{R}`. -/
theorem tiltedAlphaPdf_exp_invariant (χ ν α β : ℝ) :
    tiltedAlphaPdf χ ν α * Real.exp (2 * χ * ν * α) =
      tiltedAlphaPdf χ ν β * Real.exp (2 * χ * ν * β) := by
  by_cases h : 2 * χ * ν = 0
  · simp [h]
  · rw [tiltedAlphaPdf_apply_ne_zero h, tiltedAlphaPdf_apply_ne_zero h]
    have h1 : Real.exp (-2 * χ * ν * α) * Real.exp (2 * χ * ν * α) = 1 := by
      rw [← Real.exp_add]
      simp
    have h2 : Real.exp (-2 * χ * ν * β) * Real.exp (2 * χ * ν * β) = 1 := by
      rw [← Real.exp_add]
      simp
    calc
      (2 * χ * ν) / (1 - Real.exp (-2 * χ * ν)) * Real.exp (-2 * χ * ν * α) *
          Real.exp (2 * χ * ν * α)
        = (2 * χ * ν) / (1 - Real.exp (-2 * χ * ν)) *
            (Real.exp (-2 * χ * ν * α) * Real.exp (2 * χ * ν * α)) := by ring
      _ = (2 * χ * ν) / (1 - Real.exp (-2 * χ * ν)) := by rw [h1, mul_one]
      _ = (2 * χ * ν) / (1 - Real.exp (-2 * χ * ν)) *
            (Real.exp (-2 * χ * ν * β) * Real.exp (2 * χ * ν * β)) := by rw [h2, mul_one]
      _ = (2 * χ * ν) / (1 - Real.exp (-2 * χ * ν)) * Real.exp (-2 * χ * ν * β) *
            Real.exp (2 * χ * ν * β) := by ring

/-- Local detailed balance ratio
`\frac{f_\chi(\alpha | \nu)}{f_\chi(\beta | \nu)} = e^{2\chi\nu(\beta-\alpha)}`
(`\eqref{LDBalphas}`). -/
theorem tiltedAlphaPdf_div (χ ν α β : ℝ) :
    tiltedAlphaPdf χ ν α / tiltedAlphaPdf χ ν β = Real.exp (2 * χ * ν * (β - α)) := by
  have hpos : tiltedAlphaPdf χ ν β ≠ 0 := (tiltedAlphaPdf_pos χ ν β).ne'
  have hexp : Real.exp (2 * χ * ν * α) ≠ 0 := Real.exp_ne_zero _
  rw [div_eq_iff hpos]
  apply mul_right_cancel₀ hexp
  calc
    tiltedAlphaPdf χ ν α * Real.exp (2 * χ * ν * α)
      = tiltedAlphaPdf χ ν β * Real.exp (2 * χ * ν * β) := tiltedAlphaPdf_exp_invariant χ ν α β
    _ = Real.exp (2 * χ * ν * (β - α)) * tiltedAlphaPdf χ ν β * Real.exp (2 * χ * ν * α) := by
        have hsum : Real.exp (2 * χ * ν * (β - α)) * Real.exp (2 * χ * ν * α) =
            Real.exp (2 * χ * ν * β) := by
          rw [← Real.exp_add]
          congr 1
          ring
        calc
          tiltedAlphaPdf χ ν β * Real.exp (2 * χ * ν * β)
            = tiltedAlphaPdf χ ν β *
                (Real.exp (2 * χ * ν * (β - α)) * Real.exp (2 * χ * ν * α)) := by rw [hsum]
          _ = Real.exp (2 * χ * ν * (β - α)) * tiltedAlphaPdf χ ν β *
                Real.exp (2 * χ * ν * α) := by ring

/-- Microscopic local detailed balance relation (`\eqref{LDB}`) for the forward transition
`\bm{\epsilon} \to \bm{\epsilon}_\alpha^{(i)}` and reverse transition
`\bm{\epsilon}_\alpha^{(i)} \to \bm{\epsilon}` with `\beta = \epsilon_i / \nu_i`. -/
theorem local_detailed_balance_rates {L : ℕ} (hL : 2 ≤ L) (π : ℝ → ℝ)
    (ε : EnergyConfig L) (i : ZMod L) (hν : pairEnergy ε i ≠ 0) (χ α : ℝ) :
    π (pairEnergy ε i) * tiltedAlphaPdf χ (pairEnergy ε i) α =
      π (pairEnergy (collideConfig ε i α) i) *
        tiltedAlphaPdf χ (pairEnergy (collideConfig ε i α) i) (ε i / pairEnergy ε i) *
        Real.exp (2 * χ * microCurrent ε i α) := by
  let ν : ℝ := pairEnergy ε i
  let β : ℝ := ε i / ν
  rw [collideConfig_pairEnergy hL, microCurrent_eq_fraction_sub ε i hν α]
  have hpos : tiltedAlphaPdf χ ν β ≠ 0 := (tiltedAlphaPdf_pos χ ν β).ne'
  have hratio : tiltedAlphaPdf χ ν α =
      Real.exp (2 * χ * ν * (β - α)) * tiltedAlphaPdf χ ν β :=
    (div_eq_iff hpos).mp (tiltedAlphaPdf_div χ ν α β)
  change π ν * tiltedAlphaPdf χ ν α =
    π ν * tiltedAlphaPdf χ ν β * Real.exp (2 * χ * (ν * (β - α)))
  rw [hratio]
  have harg : 2 * χ * ν * (β - α) = 2 * χ * (ν * (β - α)) := by ring
  rw [harg]
  ring

/-- Uniqueness of the tilted density: any density `g` on `[0, 1]` satisfying
`\int_0^1 g(\alpha)\,d\alpha = 1` and `g(\alpha) e^{2\chi\nu\alpha} = g(\beta) e^{2\chi\nu\beta}`
coincides with `tiltedAlphaPdf χ ν` on `[0, 1]`. -/
theorem tiltedAlphaPdf_unique_of_ldb {χ ν : ℝ} {g : ℝ → ℝ}
    (hg_int : ∫ α in (0 : ℝ)..1, g α = 1)
    (hg_ldb : ∀ α ∈ Icc (0 : ℝ) 1, ∀ β ∈ Icc (0 : ℝ) 1,
      g α * Real.exp (2 * χ * ν * α) = g β * Real.exp (2 * χ * ν * β))
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    g α = tiltedAlphaPdf χ ν α := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  let c : ℝ := g 0
  have hg_form : ∀ x ∈ Icc (0 : ℝ) 1, g x = c * Real.exp (-2 * χ * ν * x) := by
    intro x hx
    have hrel := hg_ldb x hx 0 h0
    simp only [mul_zero, Real.exp_zero, mul_one] at hrel
    have hexp : Real.exp (2 * χ * ν * x) ≠ 0 := Real.exp_ne_zero _
    apply mul_right_cancel₀ hexp
    rw [hrel]
    have h1 : Real.exp (-2 * χ * ν * x) * Real.exp (2 * χ * ν * x) = 1 := by
      rw [← Real.exp_add]
      simp
    calc
      c = c * (Real.exp (-2 * χ * ν * x) * Real.exp (2 * χ * ν * x)) := by rw [h1, mul_one]
      _ = c * Real.exp (-2 * χ * ν * x) * Real.exp (2 * χ * ν * x) := by ring
  have hcongr : ∫ x in (0 : ℝ)..1, g x = ∫ x in (0 : ℝ)..1, c * Real.exp (-2 * χ * ν * x) := by
    refine intervalIntegral.integral_congr fun x hx ↦ hg_form x ?_
    simpa [uIcc_of_le zero_le_one] using hx
  by_cases h : 2 * χ * ν = 0
  · have hg1 : ∀ x ∈ Icc (0 : ℝ) 1, g x = c := by
      intro x hx
      rw [hg_form x hx]
      simp [h]
    have hc1 : c = 1 := by
      have : ∫ x in (0 : ℝ)..1, g x = ∫ _ in (0 : ℝ)..1, c :=
        intervalIntegral.integral_congr fun x hx ↦
          hg1 x (by simpa [uIcc_of_le zero_le_one] using hx)
      rw [hg_int, intervalIntegral.integral_const] at this
      simpa using this.symm
    rw [hg1 α hα, hc1, tiltedAlphaPdf_apply_zero h]
  · let u : ℝ := 2 * χ * ν
    let d : ℝ := u / (1 - Real.exp (-u))
    have hd_ne : d ≠ 0 := by
      have hpos0 : 0 < tiltedAlphaPdf χ ν 0 := tiltedAlphaPdf_pos χ ν 0
      rw [tiltedAlphaPdf_apply_ne_zero h, mul_zero, Real.exp_zero, mul_one] at hpos0
      dsimp [d, u]
      simpa [neg_mul] using hpos0.ne'
    have hscale : ∫ x in (0 : ℝ)..1, c * Real.exp (-2 * χ * ν * x) =
        (c / d) * ∫ x in (0 : ℝ)..1, tiltedAlphaPdf χ ν x := by
      have hfun : (fun x ↦ c * Real.exp (-2 * χ * ν * x)) =
          fun x ↦ (c / d) * tiltedAlphaPdf χ ν x := by
        ext x
        rw [tiltedAlphaPdf_apply_ne_zero h]
        dsimp [d, u]
        simp only [neg_mul]
        have hu : 2 * χ * ν ≠ 0 := h
        have hden : 1 - Real.exp (-(2 * χ * ν)) ≠ 0 := by
          intro heq
          apply hd_ne
          dsimp [d, u]
          rw [heq, div_zero]
        rw [div_div_eq_mul_div, ← mul_assoc, div_mul_div_cancel₀ hu, mul_div_cancel_right₀ _ hden]
      rw [hfun, intervalIntegral.integral_const_mul]
    rw [hg_int, hscale, integral_tiltedAlphaPdf, mul_one] at hcongr
    have hcd : c = d := (div_eq_one_iff_eq hd_ne).mp hcongr.symm
    rw [hg_form α hα, hcd, tiltedAlphaPdf_apply_ne_zero h]
    dsimp [d, u]
    simp only [neg_mul]

/-- Unbiased KMP limit `\lim_{\chi \to 0} f_\chi(\alpha | \nu) = 1` (`\eqref{alphapdf}`). -/
theorem tendsto_tiltedAlphaPdf_zero (ν α : ℝ) :
    Tendsto (fun χ ↦ tiltedAlphaPdf χ ν α) (𝓝 0) (𝓝 1) := by
  by_cases hν : ν = 0
  · have hfn : (fun χ ↦ tiltedAlphaPdf χ ν α) = fun _ ↦ (1 : ℝ) := by
      ext χ
      rw [tiltedAlphaPdf_apply_zero (by simp [hν])]
    rw [hfn]
    exact tendsto_const_nhds
  · let g : ℝ → ℝ := fun u ↦ (1 - Real.exp (-u)) / u
    have hg_deriv : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-1) 0 := by
      have hd : HasDerivAt (fun u : ℝ ↦ -u) (-1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-1)
      simpa using hd.exp
    have hg_lim : Tendsto g (𝓝[≠] 0) (𝓝 1) := by
      have hsl := hg_deriv.tendsto_slope_zero.neg
      have hrewrite : (fun t : ℝ ↦ -(t⁻¹ • (Real.exp (-(0 + t)) - Real.exp (-0)))) = g := by
        ext u
        dsimp [g]
        simp only [zero_add, neg_zero, Real.exp_zero]
        ring
      rw [hrewrite, neg_neg] at hsl
      exact hsl
    have hlin : Tendsto (fun χ : ℝ ↦ 2 * χ * ν) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Tendsto (fun χ : ℝ ↦ 2 * χ * ν) (𝓝 0) (𝓝 (2 * 0 * ν)) :=
          (by fun_prop : Continuous fun χ : ℝ ↦ 2 * χ * ν).tendsto 0
        simpa using hc.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with χ hχ
        exact mul_ne_zero (mul_ne_zero two_ne_zero hχ) hν
    have hexp_lim : Tendsto (fun χ : ℝ ↦ Real.exp (-2 * χ * ν * α)) (𝓝[≠] 0) (𝓝 1) := by
      have h0 : Real.exp (-2 * (0 : ℝ) * ν * α) = 1 := by simp
      rw [← h0]
      exact (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    have hprod : Tendsto
        (fun χ : ℝ ↦ (2 * χ * ν) / (1 - Real.exp (-2 * χ * ν)) * Real.exp (-2 * χ * ν * α))
        (𝓝[≠] 0) (𝓝 1) := by
      have hinv : Tendsto (fun χ : ℝ ↦ (2 * χ * ν) / (1 - Real.exp (-2 * χ * ν)))
          (𝓝[≠] 0) (𝓝 1) := by
        have hcomp : Tendsto (fun χ : ℝ ↦ (g (2 * χ * ν))⁻¹) (𝓝[≠] 0) (𝓝 (1 : ℝ)⁻¹) :=
          (hg_lim.comp hlin).inv₀ one_ne_zero
        have heq : (fun χ : ℝ ↦ (g (2 * χ * ν))⁻¹) =
            fun χ ↦ (2 * χ * ν) / (1 - Real.exp (-2 * χ * ν)) := by
          ext χ
          dsimp [g]
          rw [inv_div]
          simp only [neg_mul]
        rw [heq, inv_one] at hcomp
        exact hcomp
      simpa using hinv.mul hexp_lim
    have hcongr : Tendsto (fun χ ↦ tiltedAlphaPdf χ ν α) (𝓝[≠] 0) (𝓝 1) := by
      refine tendsto_nhdsWithin_congr ?_ hprod
      intro χ hχ
      have hne : 2 * χ * ν ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hχ) hν
      exact (tiltedAlphaPdf_apply_ne_zero hne α).symm
    have hcont : ContinuousAt (fun χ ↦ tiltedAlphaPdf χ ν α) 0 := by
      rw [continuousAt_iff_punctured_nhds, tiltedAlphaPdf_apply_zero (by simp)]
      exact hcongr
    have h0 : tiltedAlphaPdf 0 ν α = 1 := tiltedAlphaPdf_apply_zero (by simp) α
    have ht := hcont.tendsto
    rw [h0] at ht
    exact ht

end

end Papers.arxiv_2607_07325
