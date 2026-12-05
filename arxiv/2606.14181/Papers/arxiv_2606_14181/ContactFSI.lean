module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikel Landajuela, "Robin-Neumann Coupling
   of PINN and FEM Solvers: A Steklov-Poincaré View, with Application to Fluid-Structure
   Interaction with Contact", arXiv:2606.14181 (v1), https://arxiv.org/abs/2606.14181v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Alart–Curnier Contact FSI, Hydrostatic Buoyancy, and Collocation-Exclusion Geometry

This module formalizes under standard Lean axioms the rigid-disc contact mechanics, hydrostatic
Stokes buoyancy balance, static contact equilibrium, and collocation-exclusion fluid domain
geometry from `arXiv:2606.14181v1`.

## Main declarations

* `Papers.arxiv_2606_14181.contactGap`, `beFreeHeight`, `bePosition`, `beVelocity`:
  relaxed normal contact gap and backward-Euler rigid-disc predictor-corrector step.
* `Papers.arxiv_2606_14181.alartCurnierMap`, `IsContactComplementarity`, `exactContactReaction`,
  `alContractionFactor`: Alart–Curnier augmented-Lagrangian normal contact projector, discrete
  Signorini/KKT complementarity equivalence, unique closed-form contact reaction, Lipschitz
  contraction factor, and geometric convergence on `0 < ω_AL < 2 * m_s / (γ_c * dt ^ 2)`.
* `Papers.arxiv_2606_14181.optimalAlRelaxation`, `penaltyContactReaction`:
  closed-form one-step optimal over-relaxation `ω_AL = m_s / (γ_c * dt ^ 2)` achieving zero
  contraction factor and exact one-step landing from any initial multiplier `lam₀`, strictly
  improving on the pure penalty method's negative `O(γ_c⁻¹)` residual gap.
* `Papers.arxiv_2606_14181.hydrostaticPressure`, `hydrostaticVelocity`, `discBoundaryPoint`,
  `discOutwardNormal`, `hydrostaticVerticalTractionIntegrand`: planar hydrostatic Stokes field on
  `EuclideanSpace ℝ (Fin 2)`, exact partial derivatives, Euclidean gradient, zero divergence, and
  exact evaluation of the circular Archimedes traction integral `ρ_f * π * R ^ 2 * g`.
* `Papers.arxiv_2606_14181.discMass`, `archimedesBuoyancy`, `submergedWeight`:
  static Newton force balance `F_c = (ρ_s - ρ_f) * π * R ^ 2 * g`, exact static-equilibrium fixed
  point of the coupled backward-Euler and optimal Alart–Curnier step at `y_c = R + ε_g`, and
  evaluation of the benchmark buoyancy and submerged-weight constants.
* `Papers.arxiv_2606_14181.discCenter`, `movingFluidDomain`, `movingFluidInteriorDomain`,
  `movingFluidStrictWallDomain`: collocation-exclusion moving fluid domain geometry across the
  contact event without mesh degeneration.

## Source correspondence

* Section 4.1: steady Stokes
  equations, rigid-disc vertical Newton ODE, Archimedes circular traction integral, and moving
  collocation fluid domain `\Omega_f(t) = \Omega_+ \setminus (B((0, y_c(t)), R) \cup \{y < ε_g\})`.
* Section 4.3: free-fall Archimedes buoyancy level `π / 16` (`E12`) and
  post-impact static-equilibrium contact reaction matching submerged weight `Π = 3 * π / 16`
  (`E13d`).
* Appendix I: Alart–Curnier
  augmented-Lagrangian contact projection, contraction factor `|1 - ω_AL * γ_c * dt ^ 2 / m_s|`,
  closed-form one-step optimal over-relaxation `ω_AL = m_s / (γ_c * dt ^ 2)`, comparison against
  penalty-method `O(γ_c⁻¹)` interpenetration, and backward-Euler predictor-corrector equations.
* Figure 2c and Figure 26 (`\label{fig:contact-topology}`,
  Appendix Q `\label{app:fsi-figs}`): moving fluid topology near and at contact `y_c = R + ε_g`
  with sub-gap strip exclusion.
* Appendix T: submerged weight symbol `Π = (ρ_s - ρ_f) * π * R ^ 2 * g`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_14181

/-! ### Part 1: Alart–Curnier Contact Projection and Optimal One-Step Over-Relaxation -/

/-- Relaxed normal contact gap `y_c - R - ε_g` between a rigid disc of radius `R` centered at
vertical height `y_c` and a horizontal bottom wall buffered by relaxed gap parameter `ε_g`. -/
def contactGap (R ε_g y_c : ℝ) : ℝ := y_c - R - ε_g

theorem contactGap_def (R ε_g y_c : ℝ) : contactGap R ε_g y_c = y_c - R - ε_g := by rfl

@[simp, grind =]
theorem contactGap_at_contact (R ε_g : ℝ) : contactGap R ε_g (R + ε_g) = 0 := by
  rw [contactGap_def]; ring

@[simp, grind =]
theorem contactGap_add (R ε_g y_c δ : ℝ) :
    contactGap R ε_g (y_c + δ) = contactGap R ε_g y_c + δ := by
  rw [contactGap_def, contactGap_def]; ring

@[simp, grind =]
theorem contactGap_nonneg_iff (R ε_g y_c : ℝ) : 0 ≤ contactGap R ε_g y_c ↔ R + ε_g ≤ y_c := by
  rw [contactGap_def]; constructor <;> intro h <;> linarith

@[simp, grind =]
theorem contactGap_eq_zero_iff (R ε_g y_c : ℝ) : contactGap R ε_g y_c = 0 ↔ y_c = R + ε_g := by
  rw [contactGap_def]; constructor <;> intro h <;> linarith

@[simp, grind =]
theorem contactGap_neg_iff (R ε_g y_c : ℝ) : contactGap R ε_g y_c < 0 ↔ y_c < R + ε_g := by
  rw [contactGap_def]; constructor <;> intro h <;> linarith

/-- The relaxed contact gap is strictly increasing with respect to the disc center height `y_c`. -/
theorem strictMono_contactGap (R ε_g : ℝ) : StrictMono (contactGap R ε_g) := by
  intro y₁ y₂ hy; rw [contactGap_def, contactGap_def]; linarith

/-- Backward-Euler contact-free predictor height of a rigid disc of mass `m_s` advancing over step
`dt` from height `y_n` and vertical velocity `v_n` under gravity `g` and vertical fluid traction
force `F_y`. -/
def beFreeHeight (y_n v_n dt m_s g F_y : ℝ) : ℝ :=
  y_n + dt * v_n + (dt ^ 2 / m_s) * (-m_s * g + F_y)

theorem beFreeHeight_def (y_n v_n dt m_s g F_y : ℝ) :
    beFreeHeight y_n v_n dt m_s g F_y = y_n + dt * v_n + (dt ^ 2 / m_s) * (-m_s * g + F_y) := by
  rfl

@[simp, grind =]
theorem beFreeHeight_zero_dt (y_n v_n m_s g F_y : ℝ) : beFreeHeight y_n v_n 0 m_s g F_y = y_n := by
  rw [beFreeHeight_def]; ring

/-- When the vertical fluid force `F_y` vanishes and `m_s ≠ 0`, the backward-Euler predictor height
reduces to the vacuum free-fall step `y_n + dt * v_n - dt ^ 2 * g`. -/
theorem beFreeHeight_zero_fluidForce (y_n v_n dt : ℝ) {m_s : ℝ} (hm : m_s ≠ 0) (g : ℝ) :
    beFreeHeight y_n v_n dt m_s g 0 = y_n + dt * v_n - dt ^ 2 * g := by
  rw [beFreeHeight_def]; field_simp; ring

/-- Decomposition of the backward-Euler predictor height into the gravity predictor plus the
fluid-traction contribution when `m_s ≠ 0`. -/
theorem beFreeHeight_eq_gravity_add_fluid (y_n v_n dt : ℝ) {m_s : ℝ} (hm : m_s ≠ 0)
    (g F_y : ℝ) :
    beFreeHeight y_n v_n dt m_s g F_y = y_n + dt * v_n - dt ^ 2 * g + (dt ^ 2 / m_s) * F_y := by
  rw [beFreeHeight_def]; field_simp; ring

/-- Backward-Euler updated disc center height given contact-free predictor height `y_free`, disc
mass `m_s`, step `dt`, and normal contact reaction `lam_c`. -/
def bePosition (y_free m_s dt lam_c : ℝ) : ℝ := y_free + (dt ^ 2 / m_s) * lam_c

theorem bePosition_def (y_free m_s dt lam_c : ℝ) :
    bePosition y_free m_s dt lam_c = y_free + (dt ^ 2 / m_s) * lam_c := by rfl

@[simp, grind =]
theorem bePosition_zero_reaction (y_free m_s dt : ℝ) : bePosition y_free m_s dt 0 = y_free := by
  rw [bePosition_def]; ring

@[simp, grind =]
theorem bePosition_zero_dt (y_free m_s lam_c : ℝ) : bePosition y_free m_s 0 lam_c = y_free := by
  rw [bePosition_def]; ring

@[simp, grind =]
theorem contactGap_bePosition (R ε_g y_free m_s dt lam_c : ℝ) :
    contactGap R ε_g (bePosition y_free m_s dt lam_c) =
      contactGap R ε_g y_free + (dt ^ 2 / m_s) * lam_c := by
  rw [bePosition_def, contactGap_add]

/-- Backward-Euler discrete vertical velocity `(y_next - y_n) / dt`. -/
def beVelocity (y_n y_next dt : ℝ) : ℝ := (y_next - y_n) / dt

theorem beVelocity_def (y_n y_next dt : ℝ) : beVelocity y_n y_next dt = (y_next - y_n) / dt := by
  rfl

@[simp, grind =]
theorem beVelocity_self (y_n dt : ℝ) : beVelocity y_n y_n dt = 0 := by
  rw [beVelocity_def, sub_self, zero_div]

/-- Consistency of the predictor-corrector step with the backward-Euler discretization of the
vertical solid equation of motion `m_s * (v_{n+1} - v_n) / dt = -m_s * g + F_y + lam_c`. -/
theorem beVelocity_discrete_newton_balance (y_n v_n : ℝ) {dt m_s : ℝ} (hdt : dt ≠ 0)
    (hm : m_s ≠ 0) (g F_y lam_c : ℝ) :
    m_s * ((beVelocity y_n (bePosition (beFreeHeight y_n v_n dt m_s g F_y) m_s dt lam_c) dt -
      v_n) / dt) = -m_s * g + F_y + lam_c := by
  rw [beVelocity_def, bePosition_def, beFreeHeight_def]; field_simp; ring

/-- Alart–Curnier augmented-Lagrangian normal contact projection map
`lam_c ↦ max 0 (lam_c - ω_AL * γ_c * contactGap R ε_g (bePosition y_free m_s dt lam_c))`. -/
def alartCurnierMap (R ε_g y_free m_s dt γ_c ω_AL lam_c : ℝ) : ℝ :=
  max 0 (lam_c - ω_AL * γ_c * contactGap R ε_g (bePosition y_free m_s dt lam_c))

theorem alartCurnierMap_def (R ε_g y_free m_s dt γ_c ω_AL lam_c : ℝ) :
    alartCurnierMap R ε_g y_free m_s dt γ_c ω_AL lam_c =
      max 0 (lam_c - ω_AL * γ_c * contactGap R ε_g (bePosition y_free m_s dt lam_c)) := by rfl

/-- The `max 0` clamp keeps the Alart–Curnier projected contact multiplier non-negative for all
parameter values, including over-relaxation `ω_AL > 1`. -/
theorem alartCurnierMap_nonneg (R ε_g y_free m_s dt γ_c ω_AL lam_c : ℝ) :
    0 ≤ alartCurnierMap R ε_g y_free m_s dt γ_c ω_AL lam_c := by
  rw [alartCurnierMap_def]; exact le_max_left _ _

/-- Discrete Signorini / Karush–Kuhn–Tucker contact complementarity conditions at the
backward-Euler updated height: non-negative reaction `0 ≤ lam_c`, non-penetration `0 ≤ gap`, and
orthogonal complementarity `lam_c * gap = 0`. -/
def IsContactComplementarity (R ε_g y_free m_s dt lam_c : ℝ) : Prop :=
  0 ≤ lam_c ∧
    0 ≤ contactGap R ε_g (bePosition y_free m_s dt lam_c) ∧
    lam_c * contactGap R ε_g (bePosition y_free m_s dt lam_c) = 0

theorem isContactComplementarity_def (R ε_g y_free m_s dt lam_c : ℝ) :
    IsContactComplementarity R ε_g y_free m_s dt lam_c =
      (0 ≤ lam_c ∧
        0 ≤ contactGap R ε_g (bePosition y_free m_s dt lam_c) ∧
        lam_c * contactGap R ε_g (bePosition y_free m_s dt lam_c) = 0) := by rfl

@[simp, grind =]
theorem isContactComplementarity_iff (R ε_g y_free m_s dt lam_c : ℝ) :
    IsContactComplementarity R ε_g y_free m_s dt lam_c ↔
      0 ≤ lam_c ∧
        0 ≤ contactGap R ε_g (bePosition y_free m_s dt lam_c) ∧
        lam_c * contactGap R ε_g (bePosition y_free m_s dt lam_c) = 0 := Iff.rfl

/-- Closed-form exact normal contact reaction `max 0 ((m_s / dt ^ 2) * (R + ε_g - y_free))` solving
the discrete backward-Euler Signorini complementarity problem. -/
def exactContactReaction (R ε_g y_free m_s dt : ℝ) : ℝ :=
  max 0 ((m_s / dt ^ 2) * (R + ε_g - y_free))

theorem exactContactReaction_def (R ε_g y_free m_s dt : ℝ) :
    exactContactReaction R ε_g y_free m_s dt = max 0 ((m_s / dt ^ 2) * (R + ε_g - y_free)) := by
  rfl

/-- Non-negativity of the exact discrete Signorini contact reaction `exactContactReaction`. -/
theorem exactContactReaction_nonneg (R ε_g y_free m_s dt : ℝ) :
    0 ≤ exactContactReaction R ε_g y_free m_s dt := by
  rw [exactContactReaction_def]; exact le_max_left _ _

/-- For positive augmented-Lagrangian stiffness `γ_c > 0` and relaxation `ω_AL > 0`, fixed points of
the Alart–Curnier projection coincide with solutions of the discrete Signorini complementarity
system. -/
theorem alartCurnierMap_eq_self_iff_isContactComplementarity (R ε_g y_free m_s dt : ℝ)
    {γ_c ω_AL : ℝ} (hγ : 0 < γ_c) (hω : 0 < ω_AL) (lam_c : ℝ) :
    alartCurnierMap R ε_g y_free m_s dt γ_c ω_AL lam_c = lam_c ↔
      IsContactComplementarity R ε_g y_free m_s dt lam_c := by
  rw [alartCurnierMap_def, isContactComplementarity_def]
  set G := contactGap R ε_g (bePosition y_free m_s dt lam_c)
  have hωγ : 0 < ω_AL * γ_c := mul_pos hω hγ
  constructor
  · intro hfp
    have hlam : 0 ≤ lam_c := (le_max_left 0 (lam_c - ω_AL * γ_c * G)).trans_eq hfp
    have hsub : lam_c - ω_AL * γ_c * G ≤ lam_c :=
      (le_max_right 0 (lam_c - ω_AL * γ_c * G)).trans_eq hfp
    have hG_nonneg : 0 ≤ G := nonneg_of_mul_nonneg_right (by linarith) hωγ
    refine ⟨hlam, hG_nonneg, ?_⟩
    rcases eq_or_lt_of_le hlam with rfl | hlam_pos
    · simp
    · have hmax : max 0 (lam_c - ω_AL * γ_c * G) = lam_c - ω_AL * γ_c * G := by
        rcases max_choice 0 (lam_c - ω_AL * γ_c * G) with h0 | h1
        · linarith
        · exact h1
      have hG_zero : G = 0 := (mul_eq_zero.mp (by linarith : ω_AL * γ_c * G = 0)).resolve_left
        hωγ.ne'
      simp [hG_zero]
  · rintro ⟨hlam, hG, hcomp⟩
    rcases mul_eq_zero.mp hcomp with rfl | hG_zero
    · have hneg : 0 - ω_AL * γ_c * G ≤ 0 := by
        have : 0 ≤ ω_AL * γ_c * G := mul_nonneg hωγ.le hG
        linarith
      exact max_eq_left hneg
    · rw [hG_zero, mul_zero, sub_zero]
      exact max_eq_right hlam

private lemma contactGap_bePosition_factor (R ε_g y_free : ℝ) {m_s dt : ℝ} (hm : m_s ≠ 0)
    (hdt : dt ≠ 0) (lam_c : ℝ) :
    contactGap R ε_g (bePosition y_free m_s dt lam_c) =
      (dt ^ 2 / m_s) * (lam_c - (m_s / dt ^ 2) * (R + ε_g - y_free)) := by
  rw [bePosition_def, contactGap_def]; field_simp; ring

/-- For `0 < m_s` and `0 < dt`, `exactContactReaction` satisfies the discrete Signorini
complementarity conditions. -/
theorem isContactComplementarity_exactContactReaction (R ε_g y_free : ℝ) {m_s dt : ℝ}
    (hm : 0 < m_s) (hdt : 0 < dt) :
    IsContactComplementarity R ε_g y_free m_s dt (exactContactReaction R ε_g y_free m_s dt) := by
  rw [isContactComplementarity_def, exactContactReaction_def,
    contactGap_bePosition_factor R ε_g y_free hm.ne' hdt.ne']
  set L := (m_s / dt ^ 2) * (R + ε_g - y_free)
  have hk : 0 < dt ^ 2 / m_s := by positivity
  refine ⟨le_max_left 0 L, mul_nonneg hk.le (sub_nonneg.mpr (le_max_right 0 L)), ?_⟩
  rcases max_choice 0 L with h0 | hL
  · simp [h0]
  · simp [hL]

/-- Characterization of discrete Signorini complementarity: for `0 < m_s` and `0 < dt`, a contact
reaction `lam_c` satisfies `IsContactComplementarity` if and only if it equals
`exactContactReaction`. -/
theorem isContactComplementarity_iff_eq_exactContactReaction (R ε_g y_free : ℝ) {m_s dt : ℝ}
    (hm : 0 < m_s) (hdt : 0 < dt) (lam_c : ℝ) :
    IsContactComplementarity R ε_g y_free m_s dt lam_c ↔
      lam_c = exactContactReaction R ε_g y_free m_s dt := by
  constructor
  · intro hcomp
    rw [isContactComplementarity_def,
      contactGap_bePosition_factor R ε_g y_free hm.ne' hdt.ne'] at hcomp
    rcases hcomp with ⟨hlam, hgap, horth⟩
    rw [exactContactReaction_def]
    set L := (m_s / dt ^ 2) * (R + ε_g - y_free)
    have hk : 0 < dt ^ 2 / m_s := by positivity
    have hL_le : L ≤ lam_c := by
      have : 0 ≤ lam_c - L := nonneg_of_mul_nonneg_right hgap hk
      linarith
    have hmax_le : max 0 L ≤ lam_c := max_le hlam hL_le
    rcases mul_eq_zero.mp horth with rfl | hfac
    · exact le_antisymm (le_max_left 0 L) hmax_le
    · have hlam_eq : lam_c = L := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hk.ne')
      exact le_antisymm (hlam_eq ▸ le_max_right 0 L) hmax_le
  · rintro rfl
    exact isContactComplementarity_exactContactReaction R ε_g y_free hm hdt

/-- Existence and uniqueness of the discrete Signorini contact complementarity reaction for
`0 < m_s` and `0 < dt`. -/
theorem existsUnique_contactComplementarity (R ε_g y_free : ℝ) {m_s dt : ℝ}
    (hm : 0 < m_s) (hdt : 0 < dt) :
    ∃! lam_c : ℝ, IsContactComplementarity R ε_g y_free m_s dt lam_c := by
  exact ⟨exactContactReaction R ε_g y_free m_s dt,
    isContactComplementarity_exactContactReaction R ε_g y_free hm hdt,
    fun _ hlam ↦ (isContactComplementarity_iff_eq_exactContactReaction R ε_g y_free hm hdt _).mp
      hlam⟩

/-- For `0 < m_s`, `0 < dt`, `0 < γ_c`, and `0 < ω_AL`, `exactContactReaction` is the unique fixed
point of the Alart–Curnier projection map. -/
theorem alartCurnierMap_eq_self_iff_eq_exactContactReaction (R ε_g y_free : ℝ)
    {m_s dt γ_c ω_AL : ℝ} (hm : 0 < m_s) (hdt : 0 < dt) (hγ : 0 < γ_c) (hω : 0 < ω_AL)
    (lam_c : ℝ) :
    alartCurnierMap R ε_g y_free m_s dt γ_c ω_AL lam_c = lam_c ↔
      lam_c = exactContactReaction R ε_g y_free m_s dt := by
  exact (alartCurnierMap_eq_self_iff_isContactComplementarity R ε_g y_free m_s dt hγ hω
    lam_c).trans (isContactComplementarity_iff_eq_exactContactReaction R ε_g y_free hm hdt lam_c)

/-- Active-branch Lipschitz contraction factor `|1 - ω_AL * γ_c * dt ^ 2 / m_s|` of the
Alart–Curnier projection coupled with the backward-Euler position update. -/
def alContractionFactor (m_s dt γ_c ω_AL : ℝ) : ℝ := |1 - ω_AL * γ_c * dt ^ 2 / m_s|

theorem alContractionFactor_def (m_s dt γ_c ω_AL : ℝ) :
    alContractionFactor m_s dt γ_c ω_AL = |1 - ω_AL * γ_c * dt ^ 2 / m_s| := by rfl

/-- Non-negativity of the Alart–Curnier Lipschitz contraction factor `alContractionFactor`. -/
theorem alContractionFactor_nonneg (m_s dt γ_c ω_AL : ℝ) :
    0 ≤ alContractionFactor m_s dt γ_c ω_AL := by
  rw [alContractionFactor_def]; exact abs_nonneg _

private lemma abs_max_zero_sub_max_zero_le (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · simp [max_eq_left ha, max_eq_left hb]
  · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb,
      abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha,
      abs_of_nonneg (by linarith)]
    linarith
  · simp [max_eq_right ha, max_eq_right hb]

/-- Global Lipschitz bound for the Alart–Curnier projection map with Lipschitz constant
`alContractionFactor m_s dt γ_c ω_AL`. -/
theorem abs_alartCurnierMap_sub_le (R ε_g y_free m_s dt γ_c ω_AL lam₁ lam₂ : ℝ) :
    |alartCurnierMap R ε_g y_free m_s dt γ_c ω_AL lam₁ -
        alartCurnierMap R ε_g y_free m_s dt γ_c ω_AL lam₂| ≤
      alContractionFactor m_s dt γ_c ω_AL * |lam₁ - lam₂| := by
  rw [alartCurnierMap_def, alartCurnierMap_def, alContractionFactor_def]
  refine (abs_max_zero_sub_max_zero_le _ _).trans ?_
  have hdiff :
      (lam₁ - ω_AL * γ_c * contactGap R ε_g (bePosition y_free m_s dt lam₁)) -
          (lam₂ - ω_AL * γ_c * contactGap R ε_g (bePosition y_free m_s dt lam₂)) =
        (1 - ω_AL * γ_c * dt ^ 2 / m_s) * (lam₁ - lam₂) := by
    rw [contactGap_def, contactGap_def, bePosition_def, bePosition_def]; ring
  rw [hdiff, abs_mul]

/-- The Alart–Curnier contraction factor is strictly less than `1` whenever
`0 < ω_AL < 2 * m_s / (γ_c * dt ^ 2)`. -/
theorem alContractionFactor_lt_one {m_s dt γ_c ω_AL : ℝ} (hm : 0 < m_s) (hdt : 0 < dt)
    (hγ : 0 < γ_c) (hω_pos : 0 < ω_AL) (hω_lt : ω_AL < 2 * m_s / (γ_c * dt ^ 2)) :
    alContractionFactor m_s dt γ_c ω_AL < 1 := by
  rw [alContractionFactor_def, abs_lt]
  have hden : 0 < γ_c * dt ^ 2 := by positivity
  have hprod_pos : 0 < ω_AL * γ_c * dt ^ 2 / m_s := by positivity
  have hprod_lt_two : ω_AL * γ_c * dt ^ 2 / m_s < 2 := by
    have hmul : ω_AL * (γ_c * dt ^ 2) < 2 * m_s := (lt_div_iff₀ hden).mp hω_lt
    rw [div_lt_iff₀ hm]; linarith
  constructor <;> linarith

/-- Geometric error bound after `k` iterations of the Alart–Curnier projection toward
`exactContactReaction`. -/
theorem abs_iterate_alartCurnierMap_sub_exactContactReaction_le (R ε_g y_free : ℝ)
    {m_s dt γ_c ω_AL : ℝ} (hm : 0 < m_s) (hdt : 0 < dt) (hγ : 0 < γ_c) (hω : 0 < ω_AL)
    (lam₀ : ℝ) (k : ℕ) :
    |(alartCurnierMap R ε_g y_free m_s dt γ_c ω_AL)^[k] lam₀ -
        exactContactReaction R ε_g y_free m_s dt| ≤
      alContractionFactor m_s dt γ_c ω_AL ^ k *
        |lam₀ - exactContactReaction R ε_g y_free m_s dt| := by
  have hfp :
      alartCurnierMap R ε_g y_free m_s dt γ_c ω_AL
        (exactContactReaction R ε_g y_free m_s dt) =
        exactContactReaction R ε_g y_free m_s dt :=
    (alartCurnierMap_eq_self_iff_eq_exactContactReaction R ε_g y_free hm hdt hγ hω _).mpr rfl
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      |(alartCurnierMap R ε_g y_free m_s dt γ_c ω_AL)^[k + 1] lam₀ -
          exactContactReaction R ε_g y_free m_s dt|
        = |alartCurnierMap R ε_g y_free m_s dt γ_c ω_AL
              ((alartCurnierMap R ε_g y_free m_s dt γ_c ω_AL)^[k] lam₀) -
            alartCurnierMap R ε_g y_free m_s dt γ_c ω_AL
              (exactContactReaction R ε_g y_free m_s dt)| := by
          rw [Function.iterate_succ_apply', hfp]
      _ ≤ alContractionFactor m_s dt γ_c ω_AL *
            |(alartCurnierMap R ε_g y_free m_s dt γ_c ω_AL)^[k] lam₀ -
              exactContactReaction R ε_g y_free m_s dt| :=
          abs_alartCurnierMap_sub_le R ε_g y_free m_s dt γ_c ω_AL _ _
      _ ≤ alContractionFactor m_s dt γ_c ω_AL ^ (k + 1) *
            |lam₀ - exactContactReaction R ε_g y_free m_s dt| := by
          rw [pow_succ', mul_assoc]
          exact mul_le_mul_of_nonneg_left ih (alContractionFactor_nonneg m_s dt γ_c ω_AL)

/-- Geometric convergence of iterated Alart–Curnier projections to `exactContactReaction` from any
initial multiplier `lam₀` whenever `0 < ω_AL < 2 * m_s / (γ_c * dt ^ 2)`. -/
theorem tendsto_iterate_alartCurnierMap_exactContactReaction (R ε_g y_free : ℝ)
    {m_s dt γ_c ω_AL : ℝ} (hm : 0 < m_s) (hdt : 0 < dt) (hγ : 0 < γ_c)
    (hω_pos : 0 < ω_AL) (hω_lt : ω_AL < 2 * m_s / (γ_c * dt ^ 2)) (lam₀ : ℝ) :
    Filter.Tendsto
      (fun k : ℕ ↦ (alartCurnierMap R ε_g y_free m_s dt γ_c ω_AL)^[k] lam₀)
      Filter.atTop
      (nhds (exactContactReaction R ε_g y_free m_s dt)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hq_nonneg := alContractionFactor_nonneg m_s dt γ_c ω_AL
  have hq_lt_one := alContractionFactor_lt_one hm hdt hγ hω_pos hω_lt
  have hpow :
      Filter.Tendsto
        (fun k : ℕ ↦ alContractionFactor m_s dt γ_c ω_AL ^ k *
          |lam₀ - exactContactReaction R ε_g y_free m_s dt|)
        Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one).mul_const
        |lam₀ - exactContactReaction R ε_g y_free m_s dt|
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hpow
  rw [Real.norm_eq_abs]
  exact abs_iterate_alartCurnierMap_sub_exactContactReaction_le R ε_g y_free hm hdt hγ hω_pos
    lam₀ k

/-- Closed-form optimal one-step Alart–Curnier over-relaxation parameter
`m_s / (γ_c * dt ^ 2)`. -/
def optimalAlRelaxation (m_s γ_c dt : ℝ) : ℝ := m_s / (γ_c * dt ^ 2)

theorem optimalAlRelaxation_def (m_s γ_c dt : ℝ) :
    optimalAlRelaxation m_s γ_c dt = m_s / (γ_c * dt ^ 2) := by rfl

/-- Strict positivity of `optimalAlRelaxation m_s γ_c dt` for `0 < m_s`, `0 < γ_c`, `0 < dt`. -/
theorem optimalAlRelaxation_pos {m_s γ_c dt : ℝ} (hm : 0 < m_s) (hγ : 0 < γ_c) (hdt : 0 < dt) :
    0 < optimalAlRelaxation m_s γ_c dt := by
  rw [optimalAlRelaxation_def]; positivity

/-- At the optimal over-relaxation `optimalAlRelaxation m_s γ_c dt`, the Alart–Curnier contraction
factor vanishes identically. -/
theorem alContractionFactor_optimalAlRelaxation {m_s γ_c dt : ℝ} (hm : 0 < m_s) (hγ : 0 < γ_c)
    (hdt : 0 < dt) :
    alContractionFactor m_s dt γ_c (optimalAlRelaxation m_s γ_c dt) = 0 := by
  rw [alContractionFactor_def, optimalAlRelaxation_def]
  have hm_ne : m_s ≠ 0 := hm.ne'
  have hγ_ne : γ_c ≠ 0 := hγ.ne'
  have hdt_ne : dt ≠ 0 := hdt.ne'
  have hzero : 1 - m_s / (γ_c * dt ^ 2) * γ_c * dt ^ 2 / m_s = 0 := by field_simp; ring
  rw [hzero, abs_zero]

/-- Exact one-step landing of the Alart–Curnier projection under optimal over-relaxation: from any
initial guess `lam₀ : ℝ`, a single projection step returns `exactContactReaction`. -/
theorem alartCurnierMap_optimalAlRelaxation (R ε_g y_free : ℝ) {m_s γ_c dt : ℝ}
    (hm : 0 < m_s) (hγ : 0 < γ_c) (hdt : 0 < dt) (lam₀ : ℝ) :
    alartCurnierMap R ε_g y_free m_s dt γ_c (optimalAlRelaxation m_s γ_c dt) lam₀ =
      exactContactReaction R ε_g y_free m_s dt := by
  rw [alartCurnierMap_def, optimalAlRelaxation_def, contactGap_def, bePosition_def,
    exactContactReaction_def]
  congr 1
  have hm_ne : m_s ≠ 0 := hm.ne'
  have hγ_ne : γ_c ≠ 0 := hγ.ne'
  have hdt_ne : dt ≠ 0 := hdt.ne'
  field_simp; ring

/-- Every positive iterate `k ≥ 1` of the optimally relaxed Alart–Curnier projection equals
`exactContactReaction` independently of `lam₀`. -/
theorem iterate_alartCurnierMap_optimalAlRelaxation (R ε_g y_free : ℝ) {m_s γ_c dt : ℝ}
    (hm : 0 < m_s) (hγ : 0 < γ_c) (hdt : 0 < dt) (lam₀ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (alartCurnierMap R ε_g y_free m_s dt γ_c (optimalAlRelaxation m_s γ_c dt))^[k] lam₀ =
      exactContactReaction R ε_g y_free m_s dt := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm 1 j, Function.iterate_succ_apply']
  exact alartCurnierMap_optimalAlRelaxation R ε_g y_free hm hγ hdt _

/-- Under optimal over-relaxation, a single Alart–Curnier step from any `lam₀` satisfies the
discrete Signorini complementarity system. -/
theorem isContactComplementarity_alartCurnierMap_optimalAlRelaxation (R ε_g y_free : ℝ)
    {m_s γ_c dt : ℝ} (hm : 0 < m_s) (hγ : 0 < γ_c) (hdt : 0 < dt) (lam₀ : ℝ) :
    IsContactComplementarity R ε_g y_free m_s dt
      (alartCurnierMap R ε_g y_free m_s dt γ_c (optimalAlRelaxation m_s γ_c dt) lam₀) := by
  rw [alartCurnierMap_optimalAlRelaxation R ε_g y_free hm hγ hdt lam₀]
  exact isContactComplementarity_exactContactReaction R ε_g y_free hm hdt

/-- Active-contact regime (`y_free ≤ R + ε_g`): under optimal over-relaxation, the backward-Euler
position update lands the disc center at `R + ε_g` in a single step from any `lam₀`. -/
theorem bePosition_alartCurnierMap_optimalAlRelaxation_of_le {R ε_g y_free m_s γ_c dt : ℝ}
    (hy : y_free ≤ R + ε_g) (hm : 0 < m_s) (hγ : 0 < γ_c) (hdt : 0 < dt) (lam₀ : ℝ) :
    bePosition y_free m_s dt
        (alartCurnierMap R ε_g y_free m_s dt γ_c (optimalAlRelaxation m_s γ_c dt) lam₀) =
      R + ε_g := by
  rw [alartCurnierMap_optimalAlRelaxation R ε_g y_free hm hγ hdt lam₀, exactContactReaction_def]
  have hnonneg : 0 ≤ (m_s / dt ^ 2) * (R + ε_g - y_free) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hy)
  rw [max_eq_right hnonneg, bePosition_def]
  have hm_ne : m_s ≠ 0 := hm.ne'
  have hdt_ne : dt ≠ 0 := hdt.ne'
  field_simp; ring

/-- Active-contact regime (`y_free ≤ R + ε_g`): under optimal over-relaxation, the updated contact
gap is identically zero in one step from any `lam₀`. -/
theorem contactGap_alartCurnierMap_optimalAlRelaxation_of_le {R ε_g y_free m_s γ_c dt : ℝ}
    (hy : y_free ≤ R + ε_g) (hm : 0 < m_s) (hγ : 0 < γ_c) (hdt : 0 < dt) (lam₀ : ℝ) :
    contactGap R ε_g
        (bePosition y_free m_s dt
          (alartCurnierMap R ε_g y_free m_s dt γ_c (optimalAlRelaxation m_s γ_c dt) lam₀)) =
      0 := by
  rw [bePosition_alartCurnierMap_optimalAlRelaxation_of_le hy hm hγ hdt lam₀, contactGap_at_contact]

/-- Inactive-contact regime (`R + ε_g ≤ y_free`): under optimal over-relaxation, the projected
contact reaction vanishes in one step from any `lam₀`. -/
theorem alartCurnierMap_optimalAlRelaxation_of_ge {R ε_g y_free m_s γ_c dt : ℝ}
    (hy : R + ε_g ≤ y_free) (hm : 0 < m_s) (hγ : 0 < γ_c) (hdt : 0 < dt) (lam₀ : ℝ) :
    alartCurnierMap R ε_g y_free m_s dt γ_c (optimalAlRelaxation m_s γ_c dt) lam₀ = 0 := by
  rw [alartCurnierMap_optimalAlRelaxation R ε_g y_free hm hγ hdt lam₀, exactContactReaction_def]
  exact max_eq_left (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hy))

/-- Inactive-contact regime (`R + ε_g ≤ y_free`): under optimal over-relaxation, the backward-Euler
position equals the contact-free predictor height `y_free`. -/
theorem bePosition_alartCurnierMap_optimalAlRelaxation_of_ge {R ε_g y_free m_s γ_c dt : ℝ}
    (hy : R + ε_g ≤ y_free) (hm : 0 < m_s) (hγ : 0 < γ_c) (hdt : 0 < dt) (lam₀ : ℝ) :
    bePosition y_free m_s dt
        (alartCurnierMap R ε_g y_free m_s dt γ_c (optimalAlRelaxation m_s γ_c dt) lam₀) =
      y_free := by
  rw [alartCurnierMap_optimalAlRelaxation_of_ge hy hm hγ hdt lam₀, bePosition_zero_reaction]

/-- Closed-form contact reaction of the pure penalty method
`max 0 (γ_c * (R + ε_g - y_free) / (1 + γ_c * dt ^ 2 / m_s))`. -/
def penaltyContactReaction (R ε_g y_free m_s dt γ_c : ℝ) : ℝ :=
  max 0 (γ_c * (R + ε_g - y_free) / (1 + γ_c * dt ^ 2 / m_s))

theorem penaltyContactReaction_def (R ε_g y_free m_s dt γ_c : ℝ) :
    penaltyContactReaction R ε_g y_free m_s dt γ_c =
      max 0 (γ_c * (R + ε_g - y_free) / (1 + γ_c * dt ^ 2 / m_s)) := by rfl

/-- `penaltyContactReaction` solves the implicit pure-penalty contact equation
`lam_pen = max 0 (-γ_c * contactGap R ε_g (bePosition y_free m_s dt lam_pen))`. -/
theorem penaltyContactReaction_fixedPoint (R ε_g y_free : ℝ) {m_s dt γ_c : ℝ}
    (hm : 0 < m_s) (hγ : 0 < γ_c) :
    penaltyContactReaction R ε_g y_free m_s dt γ_c =
      max 0 (-γ_c *
        contactGap R ε_g (bePosition y_free m_s dt
          (penaltyContactReaction R ε_g y_free m_s dt γ_c))) := by
  have hden : 0 < 1 + γ_c * dt ^ 2 / m_s := by
    have : 0 ≤ γ_c * dt ^ 2 / m_s := div_nonneg (mul_nonneg hγ.le (sq_nonneg dt)) hm.le
    linarith
  rcases le_or_gt y_free (R + ε_g) with hy | hy
  · have hq_nonneg : 0 ≤ γ_c * (R + ε_g - y_free) / (1 + γ_c * dt ^ 2 / m_s) :=
      div_nonneg (mul_nonneg hγ.le (sub_nonneg.mpr hy)) hden.le
    have hpen :
        penaltyContactReaction R ε_g y_free m_s dt γ_c =
          γ_c * (R + ε_g - y_free) / (1 + γ_c * dt ^ 2 / m_s) := by
      rw [penaltyContactReaction_def, max_eq_right hq_nonneg]
    rw [hpen]
    have hrhs :
        -γ_c * contactGap R ε_g
            (bePosition y_free m_s dt (γ_c * (R + ε_g - y_free) / (1 + γ_c * dt ^ 2 / m_s))) =
          γ_c * (R + ε_g - y_free) / (1 + γ_c * dt ^ 2 / m_s) := by
      rw [contactGap_def, bePosition_def]
      have hm_ne : m_s ≠ 0 := hm.ne'
      have hden_ne : 1 + γ_c * dt ^ 2 / m_s ≠ 0 := hden.ne'
      field_simp; ring
    rw [hrhs, max_eq_right hq_nonneg]
  · have hq_neg : γ_c * (R + ε_g - y_free) / (1 + γ_c * dt ^ 2 / m_s) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hγ.le (by linarith)) hden.le
    have hpen : penaltyContactReaction R ε_g y_free m_s dt γ_c = 0 := by
      rw [penaltyContactReaction_def, max_eq_left hq_neg]
    rw [hpen, bePosition_zero_reaction, contactGap_def]
    rw [max_eq_left (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]

/-- Under strict contact penetration `y_free < R + ε_g`, the pure penalty method leaves the exact
negative residual gap `-(R + ε_g - y_free) / (1 + γ_c * dt ^ 2 / m_s)`. -/
theorem contactGap_penaltyContactReaction_of_lt {R ε_g y_free m_s dt γ_c : ℝ}
    (hy : y_free < R + ε_g) (hm : 0 < m_s) (hγ : 0 < γ_c) :
    contactGap R ε_g
        (bePosition y_free m_s dt (penaltyContactReaction R ε_g y_free m_s dt γ_c)) =
      -(R + ε_g - y_free) / (1 + γ_c * dt ^ 2 / m_s) := by
  have hden : 0 < 1 + γ_c * dt ^ 2 / m_s := by
    have : 0 ≤ γ_c * dt ^ 2 / m_s := div_nonneg (mul_nonneg hγ.le (sq_nonneg dt)) hm.le
    linarith
  have hq_nonneg : 0 ≤ γ_c * (R + ε_g - y_free) / (1 + γ_c * dt ^ 2 / m_s) :=
    div_nonneg (mul_nonneg hγ.le (by linarith)) hden.le
  rw [penaltyContactReaction_def, max_eq_right hq_nonneg, bePosition_def, contactGap_def]
  have hm_ne : m_s ≠ 0 := hm.ne'
  have hden_ne : 1 + γ_c * dt ^ 2 / m_s ≠ 0 := hden.ne'
  field_simp; ring

/-- Strict interpenetration of the pure penalty method (`contactGap < 0`) and explicit `O(γ_c⁻¹)`
residual-gap bound whenever `y_free < R + ε_g`, contrasting with the exact zero gap achieved in one
step by optimal Alart–Curnier over-relaxation. -/
theorem contactGap_penaltyContactReaction_neg_and_inv_stiffness_bound
    {R ε_g y_free m_s dt γ_c : ℝ} (hy : y_free < R + ε_g) (hm : 0 < m_s) (hdt : 0 < dt)
    (hγ : 0 < γ_c) :
    contactGap R ε_g
        (bePosition y_free m_s dt (penaltyContactReaction R ε_g y_free m_s dt γ_c)) < 0 ∧
      |contactGap R ε_g
          (bePosition y_free m_s dt (penaltyContactReaction R ε_g y_free m_s dt γ_c))| <
        (m_s * (R + ε_g - y_free) / dt ^ 2) * γ_c⁻¹ := by
  rw [contactGap_penaltyContactReaction_of_lt hy hm hγ]
  have hΔ : 0 < R + ε_g - y_free := sub_pos.mpr hy
  have hterm : 0 < γ_c * dt ^ 2 / m_s := by positivity
  have hden : 0 < 1 + γ_c * dt ^ 2 / m_s := by linarith
  have hneg : -(R + ε_g - y_free) / (1 + γ_c * dt ^ 2 / m_s) < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos hΔ) hden
  refine ⟨hneg, ?_⟩
  rw [abs_of_neg hneg, neg_div, neg_neg]
  refine (div_lt_div_of_pos_left hΔ hterm (by linarith)).trans_eq ?_
  have hm_ne : m_s ≠ 0 := hm.ne'
  have hdt_ne : dt ≠ 0 := hdt.ne'
  have hγ_ne : γ_c ≠ 0 := hγ.ne'
  field_simp

/-! ### Part 2: Hydrostatic Steady Stokes Field, Archimedes Traction Integral, and Equilibrium -/

/-- Planar hydrostatic fluid pressure `p(x) = p₀ - ρ_f * g * x 1` on `EuclideanSpace ℝ (Fin 2)`,
where `x 0` is the horizontal coordinate and `x 1` is the vertical coordinate. -/
def hydrostaticPressure (p₀ ρ_f g : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  p₀ - ρ_f * g * x 1

theorem hydrostaticPressure_def (p₀ ρ_f g : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    hydrostaticPressure p₀ ρ_f g x = p₀ - ρ_f * g * x 1 := by rfl

/-- Zero fluid velocity field `u = 0` of hydrostatic rest on `EuclideanSpace ℝ (Fin 2)`. -/
def hydrostaticVelocity : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0

theorem hydrostaticVelocity_def :
    hydrostaticVelocity = fun (_ : EuclideanSpace ℝ (Fin 2)) ↦ (0 : EuclideanSpace ℝ (Fin 2)) := by
  rfl

@[simp, grind =]
theorem hydrostaticVelocity_apply (x : EuclideanSpace ℝ (Fin 2)) : hydrostaticVelocity x = 0 := by
  rfl

/-- Planar Euclidean divergence `∂₀ u₀(x) + ∂₁ u₁(x)` of a vector field on
`EuclideanSpace ℝ (Fin 2)`. -/
def planarDivergence (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i : Fin 2, fderiv ℝ u x (EuclideanSpace.single i 1) i

theorem planarDivergence_def (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarDivergence u x = ∑ i : Fin 2, fderiv ℝ u x (EuclideanSpace.single i 1) i := by rfl

/-- Fréchet derivative of the hydrostatic pressure field on `EuclideanSpace ℝ (Fin 2)`. -/
theorem hasFDerivAt_hydrostaticPressure (p₀ ρ_f g : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (hydrostaticPressure p₀ ρ_f g)
      (-(ρ_f * g) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
  have hproj : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hmul : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ρ_f * g * z 1)
      ((ρ_f * g) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x :=
    hproj.const_mul (ρ_f * g)
  have hsub := (hasFDerivAt_const p₀ x).sub hmul
  rw [zero_sub, ← neg_smul] at hsub
  exact hsub

/-- Horizontal partial derivative of hydrostatic pressure vanishes (`∂_x p = 0`). -/
theorem fderiv_hydrostaticPressure_single_zero (p₀ ρ_f g : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (hydrostaticPressure p₀ ρ_f g) x (EuclideanSpace.single 0 1) = 0 := by
  rw [(hasFDerivAt_hydrostaticPressure p₀ ρ_f g x).fderiv]; simp

/-- Vertical partial derivative of hydrostatic pressure equals `-ρ_f * g` (`∂_y p = -ρ_f * g`),
balancing the gravitational body force `-ρ_f * g * e_y` in steady Stokes `-∇ · σ_f(0, p) = ∇p`. -/
theorem fderiv_hydrostaticPressure_single_one (p₀ ρ_f g : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (hydrostaticPressure p₀ ρ_f g) x (EuclideanSpace.single 1 1) = -ρ_f * g := by
  rw [(hasFDerivAt_hydrostaticPressure p₀ ρ_f g x).fderiv]; simp

/-- Euclidean gradient of hydrostatic pressure equals `(0, -ρ_f * g)`. -/
theorem hasGradientAt_hydrostaticPressure (p₀ ρ_f g : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (hydrostaticPressure p₀ ρ_f g) (WithLp.toLp 2 ![0, -ρ_f * g]) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hasFDerivAt_hydrostaticPressure p₀ ρ_f g x).congr_fderiv ?_
  ext v
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

/-- Pointwise gradient formula `∇p(x) = -(ρ_f * g) • e₁` for hydrostatic pressure. -/
theorem gradient_hydrostaticPressure (p₀ ρ_f g : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (hydrostaticPressure p₀ ρ_f g) x =
      -(ρ_f * g) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  rw [(hasGradientAt_hydrostaticPressure p₀ ρ_f g x).gradient]
  ext i; fin_cases i <;> simp

/-- The hydrostatic velocity field `u = 0` has identically zero Fréchet derivative (hence zero
symmetric strain-rate tensor) at every point. -/
@[simp, grind =]
theorem fderiv_hydrostaticVelocity (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ hydrostaticVelocity x = 0 := by
  rw [hydrostaticVelocity_def]; exact fderiv_const_apply 0

/-- The hydrostatic velocity field satisfies the steady Stokes incompressibility condition
`∇ · u = 0` everywhere. -/
@[simp, grind =]
theorem planarDivergence_hydrostaticVelocity (x : EuclideanSpace ℝ (Fin 2)) :
    planarDivergence hydrostaticVelocity x = 0 := by
  simp [planarDivergence_def]

/-- Center `(x_c, y_c)` of the rigid disc in `EuclideanSpace ℝ (Fin 2)`. -/
def discCenter (x_c y_c : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x_c, y_c]

theorem discCenter_def (x_c y_c : ℝ) : discCenter x_c y_c = WithLp.toLp 2 ![x_c, y_c] := by rfl

@[simp, grind =]
theorem discCenter_zero (x_c y_c : ℝ) : discCenter x_c y_c 0 = x_c := by rfl

@[simp, grind =]
theorem discCenter_one (x_c y_c : ℝ) : discCenter x_c y_c 1 = y_c := by rfl

/-- Polar parametrization `(x_c + R cos θ, y_c + R sin θ)` of the circular solid-fluid interface
`∂B((x_c, y_c), R)`. -/
def discBoundaryPoint (x_c y_c R θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x_c + R * Real.cos θ, y_c + R * Real.sin θ]

theorem discBoundaryPoint_def (x_c y_c R θ : ℝ) :
    discBoundaryPoint x_c y_c R θ =
      WithLp.toLp 2 ![x_c + R * Real.cos θ, y_c + R * Real.sin θ] := by rfl

@[simp, grind =]
theorem discBoundaryPoint_zero (x_c y_c R θ : ℝ) :
    discBoundaryPoint x_c y_c R θ 0 = x_c + R * Real.cos θ := by rfl

@[simp, grind =]
theorem discBoundaryPoint_one (x_c y_c R θ : ℝ) :
    discBoundaryPoint x_c y_c R θ 1 = y_c + R * Real.sin θ := by rfl

/-- Outward unit normal `(cos θ, sin θ)` from the solid disc into the surrounding fluid along the
circular interface. -/
def discOutwardNormal (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

theorem discOutwardNormal_def (θ : ℝ) :
    discOutwardNormal θ = WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := by rfl

@[simp, grind =]
theorem discOutwardNormal_zero (θ : ℝ) : discOutwardNormal θ 0 = Real.cos θ := by rfl

@[simp, grind =]
theorem discOutwardNormal_one (θ : ℝ) : discOutwardNormal θ 1 = Real.sin θ := by rfl

/-- `discOutwardNormal θ` has unit Euclidean norm for every angle `θ`. -/
@[simp, grind =]
theorem norm_discOutwardNormal (θ : ℝ) : ‖discOutwardNormal θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.cos_sq_add_sin_sq]

/-- Displacement from the disc center to the boundary point at angle `θ` equals
`R • discOutwardNormal θ`. -/
theorem discBoundaryPoint_sub_discCenter (x_c y_c R θ : ℝ) :
    discBoundaryPoint x_c y_c R θ - discCenter x_c y_c = R • discOutwardNormal θ := by
  ext i; fin_cases i <;> simp

/-- Every boundary point `discBoundaryPoint x_c y_c R θ` lies at Euclidean distance `R` from
`discCenter x_c y_c` when `0 ≤ R`. -/
theorem dist_discBoundaryPoint_discCenter (x_c y_c : ℝ) {R : ℝ} (hR : 0 ≤ R) (θ : ℝ) :
    dist (discBoundaryPoint x_c y_c R θ) (discCenter x_c y_c) = R := by
  rw [dist_eq_norm, discBoundaryPoint_sub_discCenter, norm_smul, norm_discOutwardNormal, mul_one,
    Real.norm_of_nonneg hR]

/-- Vertical traction integrand `-(p(x(θ))) * sin θ * R` of the hydrostatic stress
`σ_f(0, p) = -p I` acting on the circular interface `∂B((x_c, y_c), R)`. -/
def hydrostaticVerticalTractionIntegrand (p₀ ρ_f g x_c y_c R θ : ℝ) : ℝ :=
  -(hydrostaticPressure p₀ ρ_f g (discBoundaryPoint x_c y_c R θ)) * Real.sin θ * R

theorem hydrostaticVerticalTractionIntegrand_def (p₀ ρ_f g x_c y_c R θ : ℝ) :
    hydrostaticVerticalTractionIntegrand p₀ ρ_f g x_c y_c R θ =
      -(hydrostaticPressure p₀ ρ_f g (discBoundaryPoint x_c y_c R θ)) * Real.sin θ * R := by rfl

/-- Equivalence between `hydrostaticVerticalTractionIntegrand` and the Euclidean inner product
`⟪-p(x(θ)) • n(θ), e₁⟫ * R` of the hydrostatic Cauchy traction `-p n` with the vertical unit vector
times the arc-length factor `R`. -/
theorem hydrostaticVerticalTractionIntegrand_eq_inner (p₀ ρ_f g x_c y_c R θ : ℝ) :
    hydrostaticVerticalTractionIntegrand p₀ ρ_f g x_c y_c R θ =
      inner ℝ
        ((-hydrostaticPressure p₀ ρ_f g (discBoundaryPoint x_c y_c R θ)) • discOutwardNormal θ)
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) * R := by
  rw [hydrostaticVerticalTractionIntegrand_def]
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

/-- Horizontal traction integrand `-(p(x(θ))) * cos θ * R` of the hydrostatic stress along the
circular interface. -/
def hydrostaticHorizontalTractionIntegrand (p₀ ρ_f g x_c y_c R θ : ℝ) : ℝ :=
  -(hydrostaticPressure p₀ ρ_f g (discBoundaryPoint x_c y_c R θ)) * Real.cos θ * R

theorem hydrostaticHorizontalTractionIntegrand_def (p₀ ρ_f g x_c y_c R θ : ℝ) :
    hydrostaticHorizontalTractionIntegrand p₀ ρ_f g x_c y_c R θ =
      -(hydrostaticPressure p₀ ρ_f g (discBoundaryPoint x_c y_c R θ)) * Real.cos θ * R := by rfl

/-- Continuity of `hydrostaticVerticalTractionIntegrand` in the polar angle `θ`. -/
theorem continuous_hydrostaticVerticalTractionIntegrand (p₀ ρ_f g x_c y_c R : ℝ) :
    Continuous (hydrostaticVerticalTractionIntegrand p₀ ρ_f g x_c y_c R) := by
  have h :
      hydrostaticVerticalTractionIntegrand p₀ ρ_f g x_c y_c R =
        fun θ ↦ -(p₀ - ρ_f * g * (y_c + R * Real.sin θ)) * Real.sin θ * R := by
    ext θ; simp [hydrostaticVerticalTractionIntegrand_def, hydrostaticPressure_def]
  rw [h]; fun_prop

/-- Interval integrability of `hydrostaticVerticalTractionIntegrand` on `[0, 2π]`. -/
theorem intervalIntegrable_hydrostaticVerticalTractionIntegrand (p₀ ρ_f g x_c y_c R : ℝ) :
    IntervalIntegrable (hydrostaticVerticalTractionIntegrand p₀ ρ_f g x_c y_c R)
      MeasureTheory.volume (0 : ℝ) (2 * Real.pi) := by
  exact (continuous_hydrostaticVerticalTractionIntegrand p₀ ρ_f g x_c y_c R).intervalIntegrable _ _

/-- Exact Archimedes circular traction integral: integrating the vertical hydrostatic traction
around `∂B((x_c, y_c), R)` yields the upward buoyancy force `ρ_f * π * R ^ 2 * g`, independent of
reference pressure `p₀` and disc center `(x_c, y_c)`. -/
theorem integral_hydrostaticVerticalTractionIntegrand (p₀ ρ_f g x_c y_c R : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
        hydrostaticVerticalTractionIntegrand p₀ ρ_f g x_c y_c R θ) =
      ρ_f * Real.pi * R ^ 2 * g := by
  have hexpand :
      (fun θ ↦ hydrostaticVerticalTractionIntegrand p₀ ρ_f g x_c y_c R θ) =
        fun θ ↦ (-(p₀ - ρ_f * g * y_c) * R) * Real.sin θ +
          (ρ_f * R ^ 2 * g) * Real.sin θ ^ 2 := by
    ext θ
    simp only [hydrostaticVerticalTractionIntegrand_def, hydrostaticPressure_def,
      discBoundaryPoint_one]
    ring
  rw [hexpand]
  have hint₁ : IntervalIntegrable (fun θ ↦ (-(p₀ - ρ_f * g * y_c) * R) * Real.sin θ)
      MeasureTheory.volume (0 : ℝ) (2 * Real.pi) :=
    (Real.continuous_sin.const_mul _).intervalIntegrable _ _
  have hint₂ : IntervalIntegrable (fun θ ↦ (ρ_f * R ^ 2 * g) * Real.sin θ ^ 2)
      MeasureTheory.volume (0 : ℝ) (2 * Real.pi) :=
    ((Real.continuous_sin.pow 2).const_mul _).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hint₁ hint₂, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_sin, integral_sin_sq]
  simp only [Real.cos_zero, Real.cos_two_pi, Real.sin_zero, Real.sin_two_pi]
  ring

/-- Horizontal hydrostatic traction integrates to zero around the full circular interface. -/
theorem integral_hydrostaticHorizontalTractionIntegrand (p₀ ρ_f g x_c y_c R : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
        hydrostaticHorizontalTractionIntegrand p₀ ρ_f g x_c y_c R θ) = 0 := by
  have hexpand :
      (fun θ ↦ hydrostaticHorizontalTractionIntegrand p₀ ρ_f g x_c y_c R θ) =
        fun θ ↦ (-(p₀ - ρ_f * g * y_c) * R) * Real.cos θ +
          (ρ_f * R ^ 2 * g) * (Real.sin θ * Real.cos θ) := by
    ext θ
    simp only [hydrostaticHorizontalTractionIntegrand_def, hydrostaticPressure_def,
      discBoundaryPoint_one]
    ring
  rw [hexpand]
  have hint₁ : IntervalIntegrable (fun θ ↦ (-(p₀ - ρ_f * g * y_c) * R) * Real.cos θ)
      MeasureTheory.volume (0 : ℝ) (2 * Real.pi) :=
    (Real.continuous_cos.const_mul _).intervalIntegrable _ _
  have hint₂ : IntervalIntegrable (fun θ ↦ (ρ_f * R ^ 2 * g) * (Real.sin θ * Real.cos θ))
      MeasureTheory.volume (0 : ℝ) (2 * Real.pi) :=
    ((Real.continuous_sin.mul Real.continuous_cos).const_mul _).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hint₁ hint₂, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos, integral_sin_mul_cos₁]
  simp [Real.sin_zero, Real.sin_two_pi]

/-- Mass `ρ_s * π * R ^ 2` of a uniform two-dimensional solid disc of density `ρ_s` and radius
`R`. -/
def discMass (ρ_s R : ℝ) : ℝ := ρ_s * Real.pi * R ^ 2

theorem discMass_def (ρ_s R : ℝ) : discMass ρ_s R = ρ_s * Real.pi * R ^ 2 := by rfl

/-- Strict positivity of `discMass ρ_s R` for `0 < ρ_s` and `0 < R`. -/
theorem discMass_pos {ρ_s R : ℝ} (hρs : 0 < ρ_s) (hR : 0 < R) : 0 < discMass ρ_s R := by
  rw [discMass_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- Archimedes vertical buoyancy force `ρ_f * π * R ^ 2 * g` on a submerged circular disc of
radius `R`. -/
def archimedesBuoyancy (ρ_f R g : ℝ) : ℝ := ρ_f * Real.pi * R ^ 2 * g

theorem archimedesBuoyancy_def (ρ_f R g : ℝ) :
    archimedesBuoyancy ρ_f R g = ρ_f * Real.pi * R ^ 2 * g := by rfl

/-- The circular hydrostatic vertical traction integral equals `archimedesBuoyancy ρ_f R g`. -/
theorem integral_hydrostaticVerticalTractionIntegrand_eq_archimedesBuoyancy
    (p₀ ρ_f g x_c y_c R : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
        hydrostaticVerticalTractionIntegrand p₀ ρ_f g x_c y_c R θ) =
      archimedesBuoyancy ρ_f R g := by
  rw [archimedesBuoyancy_def]
  exact integral_hydrostaticVerticalTractionIntegrand p₀ ρ_f g x_c y_c R

/-- Submerged weight `(ρ_s - ρ_f) * π * R ^ 2 * g` of an immersed solid disc. -/
def submergedWeight (ρ_s ρ_f R g : ℝ) : ℝ := (ρ_s - ρ_f) * Real.pi * R ^ 2 * g

theorem submergedWeight_def (ρ_s ρ_f R g : ℝ) :
    submergedWeight ρ_s ρ_f R g = (ρ_s - ρ_f) * Real.pi * R ^ 2 * g := by rfl

/-- Decomposition of `submergedWeight` as gravitational weight minus `archimedesBuoyancy`. -/
theorem submergedWeight_eq_weight_sub_buoyancy (ρ_s ρ_f R g : ℝ) :
    submergedWeight ρ_s ρ_f R g = discMass ρ_s R * g - archimedesBuoyancy ρ_f R g := by
  rw [submergedWeight_def, discMass_def, archimedesBuoyancy_def]; ring

/-- Static Newton vertical force balance (`-m_s * g + F_y + F_c = 0` under Archimedes hydrostatic
buoyancy) holds if and only if the normal contact reaction `F_c` equals `submergedWeight`. -/
theorem staticForceBalance_iff_eq_submergedWeight (ρ_s ρ_f R g F_c : ℝ) :
    -discMass ρ_s R * g + archimedesBuoyancy ρ_f R g + F_c = 0 ↔
      F_c = submergedWeight ρ_s ρ_f R g := by
  rw [submergedWeight_eq_weight_sub_buoyancy]; constructor <;> intro h <;> linarith

/-- For a denser-than-fluid immersed disc (`ρ_f < ρ_s`, `0 < R`, `0 < g`), the submerged weight is
strictly positive. -/
theorem submergedWeight_pos {ρ_s ρ_f R g : ℝ} (hρ : ρ_f < ρ_s) (hR : 0 < R) (hg : 0 < g) :
    0 < submergedWeight ρ_s ρ_f R g := by
  rw [submergedWeight_def]
  have hdiff : 0 < ρ_s - ρ_f := sub_pos.mpr hρ
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- Exact static contact equilibrium of the coupled backward-Euler and optimal Alart–Curnier step:
for a denser-than-fluid immersed disc (`0 ≤ ρ_f`, `ρ_f < ρ_s`, `0 < R`, `0 < g`) starting at rest
at the contact height (`y_n = R + ε_g`, `v_n = 0`) under hydrostatic buoyancy
`archimedesBuoyancy ρ_f R g`, a single step from any initial multiplier `lam₀` yields contact
reaction `submergedWeight ρ_s ρ_f R g`, updated height `R + ε_g`, and updated velocity `0`. -/
theorem staticContactEquilibrium_optimalAlartCurnier {ρ_s ρ_f R ε_g g dt γ_c : ℝ}
    (hρf : 0 ≤ ρ_f) (hρ : ρ_f < ρ_s) (hR : 0 < R) (hg : 0 < g) (hdt : 0 < dt)
    (hγ : 0 < γ_c) (lam₀ : ℝ) :
    let m_s := discMass ρ_s R
    let y_free := beFreeHeight (R + ε_g) 0 dt m_s g (archimedesBuoyancy ρ_f R g)
    let lam_next :=
      alartCurnierMap R ε_g y_free m_s dt γ_c (optimalAlRelaxation m_s γ_c dt) lam₀
    let y_next := bePosition y_free m_s dt lam_next
    lam_next = submergedWeight ρ_s ρ_f R g ∧
      y_next = R + ε_g ∧
      beVelocity (R + ε_g) y_next dt = 0 := by
  dsimp only
  have hρs : 0 < ρ_s := lt_of_le_of_lt hρf hρ
  have hm : 0 < discMass ρ_s R := discMass_pos hρs hR
  have hsub_pos : 0 < submergedWeight ρ_s ρ_f R g := submergedWeight_pos hρ hR hg
  have hy_free :
      beFreeHeight (R + ε_g) 0 dt (discMass ρ_s R) g (archimedesBuoyancy ρ_f R g) =
        R + ε_g - (dt ^ 2 / discMass ρ_s R) * submergedWeight ρ_s ρ_f R g := by
    rw [beFreeHeight_def, submergedWeight_eq_weight_sub_buoyancy]; ring
  have hlam :
      alartCurnierMap R ε_g
          (beFreeHeight (R + ε_g) 0 dt (discMass ρ_s R) g (archimedesBuoyancy ρ_f R g))
          (discMass ρ_s R) dt γ_c
          (optimalAlRelaxation (discMass ρ_s R) γ_c dt) lam₀ =
        submergedWeight ρ_s ρ_f R g := by
    rw [alartCurnierMap_optimalAlRelaxation R ε_g _ hm hγ hdt lam₀, exactContactReaction_def,
      hy_free]
    have hcancel :
        discMass ρ_s R / dt ^ 2 *
            (R + ε_g - (R + ε_g - dt ^ 2 / discMass ρ_s R * submergedWeight ρ_s ρ_f R g)) =
          submergedWeight ρ_s ρ_f R g := by
      have hm_ne : discMass ρ_s R ≠ 0 := hm.ne'
      have hdt_ne : dt ≠ 0 := hdt.ne'
      field_simp; ring
    rw [hcancel, max_eq_right hsub_pos.le]
  have hy_le :
      beFreeHeight (R + ε_g) 0 dt (discMass ρ_s R) g (archimedesBuoyancy ρ_f R g) ≤ R + ε_g := by
    rw [hy_free]
    have hdrop : 0 < (dt ^ 2 / discMass ρ_s R) * submergedWeight ρ_s ρ_f R g := by positivity
    linarith
  have hy_next :
      bePosition (beFreeHeight (R + ε_g) 0 dt (discMass ρ_s R) g (archimedesBuoyancy ρ_f R g))
          (discMass ρ_s R) dt
          (alartCurnierMap R ε_g
            (beFreeHeight (R + ε_g) 0 dt (discMass ρ_s R) g (archimedesBuoyancy ρ_f R g))
            (discMass ρ_s R) dt γ_c
            (optimalAlRelaxation (discMass ρ_s R) γ_c dt) lam₀) =
        R + ε_g :=
    bePosition_alartCurnierMap_optimalAlRelaxation_of_le hy_le hm hγ hdt lam₀
  exact ⟨hlam, hy_next, by rw [hy_next, beVelocity_self]⟩

/-- Benchmark buoyancy force for `ρ_f = 1`, `R = 1 / 4`, and `g = 1` equals `π / 16`. -/
theorem archimedesBuoyancy_benchmark_freeFall :
    archimedesBuoyancy 1 (1 / 4) 1 = Real.pi / 16 := by
  rw [archimedesBuoyancy_def]; ring

/-- Benchmark submerged weight for `ρ_s = 2`, `ρ_f = 1`, `R = 1 / 4`, and `g = 1` equals
`π / 16`. -/
theorem submergedWeight_benchmark_freeFall :
    submergedWeight 2 1 (1 / 4) 1 = Real.pi / 16 := by
  rw [submergedWeight_def]; ring

/-- Benchmark submerged weight for `ρ_s = 2`, `ρ_f = 1`, `R = 1 / 4`, and `g = 3` equals
`3 * π / 16`. -/
theorem submergedWeight_benchmark_contact :
    submergedWeight 2 1 (1 / 4) 3 = 3 * Real.pi / 16 := by
  rw [submergedWeight_def]; ring

/-! ### Part 3: Collocation-Exclusion Moving Fluid Domain Geometry at Contact -/

/-- Moving fluid collocation domain obtained from a container box `Ω_box` by excluding the open
solid disc `Metric.ball (discCenter x_c y_c) R` and the sub-gap strip `{x | x 1 < ε_g}`. -/
def movingFluidDomain (Ω_box : Set (EuclideanSpace ℝ (Fin 2))) (x_c y_c R ε_g : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  Ω_box \ (Metric.ball (discCenter x_c y_c) R ∪ {x | x 1 < ε_g})

theorem movingFluidDomain_def (Ω_box : Set (EuclideanSpace ℝ (Fin 2))) (x_c y_c R ε_g : ℝ) :
    movingFluidDomain Ω_box x_c y_c R ε_g =
      Ω_box \ (Metric.ball (discCenter x_c y_c) R ∪ {x | x 1 < ε_g}) := by rfl

/-- Closed-disc exclusion variant of the moving fluid domain, excluding both the closed solid disc
`Metric.closedBall (discCenter x_c y_c) R` and the sub-gap strip `{x | x 1 < ε_g}`. -/
def movingFluidInteriorDomain (Ω_box : Set (EuclideanSpace ℝ (Fin 2))) (x_c y_c R ε_g : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  Ω_box \ (Metric.closedBall (discCenter x_c y_c) R ∪ {x | x 1 < ε_g})

theorem movingFluidInteriorDomain_def (Ω_box : Set (EuclideanSpace ℝ (Fin 2)))
    (x_c y_c R ε_g : ℝ) :
    movingFluidInteriorDomain Ω_box x_c y_c R ε_g =
      Ω_box \ (Metric.closedBall (discCenter x_c y_c) R ∪ {x | x 1 < ε_g}) := by rfl

/-- Strict-wall exclusion variant of the moving fluid domain, excluding the open solid disc and the
closed wall strip `{x | x 1 ≤ ε_g}`. -/
def movingFluidStrictWallDomain (Ω_box : Set (EuclideanSpace ℝ (Fin 2))) (x_c y_c R ε_g : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  Ω_box \ (Metric.ball (discCenter x_c y_c) R ∪ {x | x 1 ≤ ε_g})

theorem movingFluidStrictWallDomain_def (Ω_box : Set (EuclideanSpace ℝ (Fin 2)))
    (x_c y_c R ε_g : ℝ) :
    movingFluidStrictWallDomain Ω_box x_c y_c R ε_g =
      Ω_box \ (Metric.ball (discCenter x_c y_c) R ∪ {x | x 1 ≤ ε_g}) := by rfl

@[simp, grind =]
theorem mem_movingFluidDomain_iff (Ω_box : Set (EuclideanSpace ℝ (Fin 2)))
    (x_c y_c R ε_g : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ movingFluidDomain Ω_box x_c y_c R ε_g ↔
      x ∈ Ω_box ∧ R ≤ dist x (discCenter x_c y_c) ∧ ε_g ≤ x 1 := by
  simp only [movingFluidDomain_def, Set.mem_sdiff, Set.mem_union, Metric.mem_ball,
    Set.mem_ofPred_eq, not_or, not_lt]

@[simp, grind =]
theorem mem_movingFluidInteriorDomain_iff (Ω_box : Set (EuclideanSpace ℝ (Fin 2)))
    (x_c y_c R ε_g : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ movingFluidInteriorDomain Ω_box x_c y_c R ε_g ↔
      x ∈ Ω_box ∧ R < dist x (discCenter x_c y_c) ∧ ε_g ≤ x 1 := by
  simp only [movingFluidInteriorDomain_def, Set.mem_sdiff, Set.mem_union, Metric.mem_closedBall,
    Set.mem_ofPred_eq, not_or, not_le, not_lt]

@[simp, grind =]
theorem mem_movingFluidStrictWallDomain_iff (Ω_box : Set (EuclideanSpace ℝ (Fin 2)))
    (x_c y_c R ε_g : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ movingFluidStrictWallDomain Ω_box x_c y_c R ε_g ↔
      x ∈ Ω_box ∧ R ≤ dist x (discCenter x_c y_c) ∧ ε_g < x 1 := by
  simp only [movingFluidStrictWallDomain_def, Set.mem_sdiff, Set.mem_union, Metric.mem_ball,
    Set.mem_ofPred_eq, not_or, not_lt, not_le]

/-- Every collocation point in `movingFluidDomain` lies at vertical height at least `ε_g`. -/
theorem gap_le_of_mem_movingFluidDomain {Ω_box : Set (EuclideanSpace ℝ (Fin 2))}
    {x_c y_c R ε_g : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ movingFluidDomain Ω_box x_c y_c R ε_g) :
    ε_g ≤ x 1 := by
  exact ((mem_movingFluidDomain_iff Ω_box x_c y_c R ε_g x).mp hx).2.2

/-- Every collocation point in `movingFluidDomain` lies at distance at least `R` from the disc
center. -/
theorem radius_le_dist_of_mem_movingFluidDomain {Ω_box : Set (EuclideanSpace ℝ (Fin 2))}
    {x_c y_c R ε_g : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ movingFluidDomain Ω_box x_c y_c R ε_g) :
    R ≤ dist x (discCenter x_c y_c) := by
  exact ((mem_movingFluidDomain_iff Ω_box x_c y_c R ε_g x).mp hx).2.1

/-- Inclusion of the closed-disc exclusion fluid domain in `movingFluidDomain`. -/
theorem movingFluidInteriorDomain_subset_movingFluidDomain
    (Ω_box : Set (EuclideanSpace ℝ (Fin 2))) (x_c y_c R ε_g : ℝ) :
    movingFluidInteriorDomain Ω_box x_c y_c R ε_g ⊆ movingFluidDomain Ω_box x_c y_c R ε_g := by
  intro x hx
  rcases (mem_movingFluidInteriorDomain_iff Ω_box x_c y_c R ε_g x).mp hx with ⟨hxΩ, hR, hε⟩
  exact (mem_movingFluidDomain_iff Ω_box x_c y_c R ε_g x).mpr ⟨hxΩ, hR.le, hε⟩

/-- Inclusion of the strict-wall exclusion fluid domain in `movingFluidDomain`. -/
theorem movingFluidStrictWallDomain_subset_movingFluidDomain
    (Ω_box : Set (EuclideanSpace ℝ (Fin 2))) (x_c y_c R ε_g : ℝ) :
    movingFluidStrictWallDomain Ω_box x_c y_c R ε_g ⊆ movingFluidDomain Ω_box x_c y_c R ε_g := by
  intro x hx
  rcases (mem_movingFluidStrictWallDomain_iff Ω_box x_c y_c R ε_g x).mp hx with ⟨hxΩ, hR, hε⟩
  exact (mem_movingFluidDomain_iff Ω_box x_c y_c R ε_g x).mpr ⟨hxΩ, hR, hε.le⟩

/-- Increasing the excluded gap threshold `ε_g` shrinks the collocation fluid domain
antitonically. -/
theorem movingFluidDomain_antitone_gap (Ω_box : Set (EuclideanSpace ℝ (Fin 2))) (x_c y_c R : ℝ)
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    movingFluidDomain Ω_box x_c y_c R ε₂ ⊆ movingFluidDomain Ω_box x_c y_c R ε₁ := by
  intro x hx
  rcases (mem_movingFluidDomain_iff Ω_box x_c y_c R ε₂ x).mp hx with ⟨hxΩ, hR, hxε⟩
  exact (mem_movingFluidDomain_iff Ω_box x_c y_c R ε₁ x).mpr ⟨hxΩ, hR, hε.trans hxε⟩

/-- Increasing the excluded disc radius `R` shrinks the collocation fluid domain antitonically. -/
theorem movingFluidDomain_antitone_radius (Ω_box : Set (EuclideanSpace ℝ (Fin 2)))
    (x_c y_c ε_g : ℝ) {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    movingFluidDomain Ω_box x_c y_c R₂ ε_g ⊆ movingFluidDomain Ω_box x_c y_c R₁ ε_g := by
  intro x hx
  rcases (mem_movingFluidDomain_iff Ω_box x_c y_c R₂ ε_g x).mp hx with ⟨hxΩ, hxR, hxε⟩
  exact (mem_movingFluidDomain_iff Ω_box x_c y_c R₁ ε_g x).mpr ⟨hxΩ, hR.trans hxR, hxε⟩

/-- The horizontal sub-gap strip `{x | x 1 < ε_g}` is disjoint from `movingFluidDomain` for every
disc center `(x_c, y_c)` and radius `R`. -/
theorem disjoint_movingFluidDomain_gapStrip (Ω_box : Set (EuclideanSpace ℝ (Fin 2)))
    (x_c y_c R ε_g : ℝ) :
    Disjoint (movingFluidDomain Ω_box x_c y_c R ε_g) {x | x 1 < ε_g} := by
  rw [Set.disjoint_left]
  intro x hx hstrip
  exact not_lt_of_ge (gap_le_of_mem_movingFluidDomain hx) hstrip

/-- At the contact height `y_c = R + ε_g`, the nadir contact point `(x_c, ε_g)` lies at Euclidean
distance exactly `R` from `discCenter x_c (R + ε_g)` whenever `0 ≤ R`. -/
theorem dist_contactNadir_discCenter (x_c : ℝ) {R : ℝ} (hR : 0 ≤ R) (ε_g : ℝ) :
    dist (WithLp.toLp 2 ![x_c, ε_g]) (discCenter x_c (R + ε_g)) = R := by
  have hsub :
      (WithLp.toLp 2 ![x_c, ε_g] : EuclideanSpace ℝ (Fin 2)) - discCenter x_c (R + ε_g) =
        (-R) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext i; fin_cases i <;> simp [discCenter_def]
  rw [dist_eq_norm, hsub, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
    abs_neg, abs_of_nonneg hR]

/-- At the contact height `y_c = R + ε_g` (`0 ≤ R`), the nadir contact point `(x_c, ε_g)` is
excluded from both `movingFluidInteriorDomain` (closed-disc exclusion) and
`movingFluidStrictWallDomain` (strict-wall exclusion). -/
theorem contactNadir_notMem_movingFluidExclusionVariants
    (Ω_box : Set (EuclideanSpace ℝ (Fin 2))) (x_c : ℝ) {R : ℝ} (hR : 0 ≤ R) (ε_g : ℝ) :
    (WithLp.toLp 2 ![x_c, ε_g] : EuclideanSpace ℝ (Fin 2)) ∉
        movingFluidInteriorDomain Ω_box x_c (R + ε_g) R ε_g ∧
      (WithLp.toLp 2 ![x_c, ε_g] : EuclideanSpace ℝ (Fin 2)) ∉
        movingFluidStrictWallDomain Ω_box x_c (R + ε_g) R ε_g := by
  constructor
  · intro hmem
    have hlt := ((mem_movingFluidInteriorDomain_iff Ω_box x_c (R + ε_g) R ε_g _).mp hmem).2.1
    rw [dist_contactNadir_discCenter x_c hR ε_g] at hlt
    exact lt_irrefl R hlt
  · intro hmem
    have hlt := ((mem_movingFluidStrictWallDomain_iff Ω_box x_c (R + ε_g) R ε_g _).mp hmem).2.2
    exact lt_irrefl ε_g hlt

/-- Non-degeneracy of the collocation fluid domain at contact `y_c = R + ε_g`: on any rectangular
container box `{x | |x 0 - x_c| ≤ W ∧ 0 ≤ x 1 ∧ x 1 ≤ H}` wider than the disc (`R < W`) and
taller than the contact center (`R + ε_g ≤ H`, with `0 ≤ R` and `0 ≤ ε_g`),
`movingFluidInteriorDomain` (and hence `movingFluidDomain`) is nonempty. -/
theorem movingFluidInteriorDomain_nonempty_at_contact (x_c : ℝ) {R ε_g W H : ℝ}
    (hR : 0 ≤ R) (hε : 0 ≤ ε_g) (hRW : R < W) (hH : R + ε_g ≤ H) :
    (movingFluidInteriorDomain
      {x : EuclideanSpace ℝ (Fin 2) | |x 0 - x_c| ≤ W ∧ 0 ≤ x 1 ∧ x 1 ≤ H}
      x_c (R + ε_g) R ε_g).Nonempty := by
  refine ⟨WithLp.toLp 2 ![x_c + W, R + ε_g], ?_⟩
  rw [mem_movingFluidInteriorDomain_iff]
  have hW_nonneg : 0 ≤ W := hR.trans hRW.le
  have hdist :
      dist (WithLp.toLp 2 ![x_c + W, R + ε_g] : EuclideanSpace ℝ (Fin 2))
          (discCenter x_c (R + ε_g)) = W := by
    have hsub :
        (WithLp.toLp 2 ![x_c + W, R + ε_g] : EuclideanSpace ℝ (Fin 2)) -
            discCenter x_c (R + ε_g) =
          W • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
      ext i; fin_cases i <;> simp [discCenter_def]
    rw [dist_eq_norm, hsub, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
      abs_of_nonneg hW_nonneg]
  simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, add_sub_cancel_left, abs_of_nonneg hW_nonneg, hdist]
  exact ⟨⟨le_rfl, by linarith, hH⟩, hRW, by linarith⟩

end Papers.arxiv_2606_14181
