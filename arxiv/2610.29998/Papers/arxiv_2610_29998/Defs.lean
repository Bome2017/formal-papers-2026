module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parameshwar R. Pasnoori, "Generalized
   Coordinate Bethe Ansatz and Quantum Integrability of the Time-Dependent Massive Thirring
   Model", arXiv:2610.29998 (v1), https://arxiv.org/abs/2610.29998v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Core Definitions for the Time-Dependent Massive Thirring Model

Core types, spectral conventions, null coordinates, one-particle spinor normalizations, scalar
S-matrix, $q$-Pochhammer interaction weight, and renormalization-group scaling exponents for
Parameshwar R. Pasnoori, *Generalized Coordinate Bethe Ansatz and Quantum Integrability of the
Time-Dependent Massive Thirring Model* (`arXiv:2610.29998v1`).

## Main declarations

* `Papers.arxiv_2610_29998.SpinorComp`: chiral spinor component index (`R` and `L`).
* `Papers.arxiv_2610_29998.muOfG0`: spectral parameter $\mu = \pi/2 + \arctan(g_0/2)$ with
  $\cot \mu = -g_0/2$ and $0 < \mu < \pi$.
* `Papers.arxiv_2610_29998.heaviside`, `Papers.arxiv_2610_29998.signStep`: Heaviside step
  and symmetric sign functions.
* `Papers.arxiv_2610_29998.nullZ`, `Papers.arxiv_2610_29998.nullZBar`,
  `Papers.arxiv_2610_29998.xOfNull`, `Papers.arxiv_2610_29998.tOfNull`: light-cone
  coordinates $z = x - t$, $\bar{z} = x + t$ and inverse map.
* `Papers.arxiv_2610_29998.expMass`, `Papers.arxiv_2610_29998.nullFactorF`,
  `Papers.arxiv_2610_29998.nullFactorFBar`, `Papers.arxiv_2610_29998.hatG`,
  `Papers.arxiv_2610_29998.hatSpinor`, `Papers.arxiv_2610_29998.dampedHatSpinor`:
  exponential mass protocol $m_b(t) = m_* e^{\kappa t}$, spectrally normalized one-particle spinor
  $\widehat f_\beta$, and analytically damped kernel ($\mathrm{Re}\, z > 0$).
* `Papers.arxiv_2610_29998.rapidityStep`, `Papers.arxiv_2610_29998.planeWavePhase`,
  `Papers.arxiv_2610_29998.planeWaveSpinor`, `Papers.arxiv_2610_29998.windingPhaseP`,
  `Papers.arxiv_2610_29998.staticSpinor`: rapidity lattice step $p = \kappa L$, plane-wave
  normalization $f_\beta$, winding phase $P(\beta)$, and static limit spinor.
* `Papers.arxiv_2610_29998.scalarSMatrix`, `Papers.arxiv_2610_29998.rParam`,
  `Papers.arxiv_2610_29998.rGParam`, `Papers.arxiv_2610_29998.qParam`,
  `Papers.arxiv_2610_29998.etaQ`, `Papers.arxiv_2610_29998.zetaQ`,
  `Papers.arxiv_2610_29998.etaG`, `Papers.arxiv_2610_29998.phiP`: massive-Thirring scalar
  S-matrix $S_\mu(\theta)$, $q$-special parameters, difference weight $\Phi_p(\theta)$, and unit
  modulus identities.
* `Papers.arxiv_2610_29998.scalingDim`, `Papers.arxiv_2610_29998.massRGExp`: sine-Gordon
  vertex scaling dimension $\Delta = \beta_{\mathrm{SG}}^2 / (4\pi)$ and RG exponent
  $y_m = 2 - \Delta$.

## Source correspondence

Formalizes the definitions in `NewversionMT_JHEP.tex`
(`arXiv:2610.29998v1`):
* `\label{sec:model}`: `SpinorComp`, `muOfG0`,
  `heaviside`, `signStep`.
* `\label{sec:one}`: `nullZ`, `nullZBar`, `xOfNull`,
  `tOfNull`, `expMass`, `nullFactorF`, `nullFactorFBar`, `hatG`, `hatSpinor`, `rapidityStep`.
* `\label{sec:HLT}`: `scalingDim`, `massRGExp`.
* `\label{sec:two}`: `scalarSMatrix`, `planeWavePhase`, `planeWaveSpinor`, `windingPhaseP`,
  `staticSpinor`.
* `\label{sec:solution}`, `\label{app:special}`: `rParam`, `rGParam`, `qParam`, `etaQ`, `zetaQ`,
  `etaG`, `phiP`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_29998

/-! ### Spinor Components, Spectral Parameter, and Step Functions -/

/-- Chiral spinor component index (`R` for right-moving, `L` for left-moving). -/
inductive SpinorComp : Type
  | /-- Right-moving chiral spinor component. -/
    R
  | /-- Left-moving chiral spinor component. -/
    L
  deriving DecidableEq, Repr

/-- Finite enumeration of the two chiral spinor components. -/
instance instFintypeSpinorComp : Fintype SpinorComp where
  elems := {.R, .L}
  complete c := by cases c <;> simp

theorem univ_spinorComp : (Finset.univ : Finset SpinorComp) = {.R, .L} := by rfl

@[simp]
theorem card_spinorComp : Fintype.card SpinorComp = 2 := by
  rw [Fintype.card, univ_spinorComp, Finset.card_pair (by decide)]

@[simp]
theorem sum_spinorComp {M : Type*} [AddCommMonoid M] (f : SpinorComp → M) :
    (∑ c : SpinorComp, f c) = f .R + f .L := by
  rw [univ_spinorComp, Finset.sum_pair (by decide)]

@[simp]
theorem prod_spinorComp {M : Type*} [CommMonoid M] (f : SpinorComp → M) :
    (∏ c : SpinorComp, f c) = f .R * f .L := by
  rw [univ_spinorComp, Finset.prod_pair (by decide)]

@[simp]
theorem forall_spinorComp {P : SpinorComp → Prop} : (∀ c, P c) ↔ P .R ∧ P .L :=
  ⟨fun h ↦ ⟨h .R, h .L⟩, fun ⟨hR, hL⟩ c ↦ by cases c <;> assumption⟩

@[simp]
theorem exists_spinorComp {P : SpinorComp → Prop} : (∃ c, P c) ↔ P .R ∨ P .L :=
  ⟨fun ⟨c, hc⟩ ↦ by cases c <;> [exact Or.inl hc; exact Or.inr hc],
    fun h ↦ h.elim (fun hR ↦ ⟨.R, hR⟩) (fun hL ↦ ⟨.L, hL⟩)⟩

theorem spinorComp_eq_R_or_L (c : SpinorComp) : c = .R ∨ c = .L := by
  cases c <;> [exact Or.inl rfl; exact Or.inr rfl]

/-- Spectral parameter $\mu(g_0) = \frac{\pi}{2} + \arctan\frac{g_0}{2}$ satisfying
$\cot\mu = -\frac{g_0}{2}$ and $0 < \mu < \pi$. -/
noncomputable def muOfG0 (g₀ : ℝ) : ℝ :=
  Real.pi / 2 + Real.arctan (g₀ / 2)

theorem muOfG0_def (g₀ : ℝ) : muOfG0 g₀ = Real.pi / 2 + Real.arctan (g₀ / 2) := by rfl

/-- Positivity $0 < \mu(g_0)$ for every real coupling $g_0$. -/
theorem muOfG0_pos (g₀ : ℝ) : 0 < muOfG0 g₀ := by
  rw [muOfG0_def]
  linarith [Real.neg_pi_div_two_lt_arctan (g₀ / 2)]

/-- Upper bound $\mu(g_0) < \pi$ for every real coupling $g_0$. -/
theorem muOfG0_lt_pi (g₀ : ℝ) : muOfG0 g₀ < Real.pi := by
  rw [muOfG0_def]
  linarith [Real.arctan_lt_pi_div_two (g₀ / 2)]

/-- Strict positivity of $\sin(\mu(g_0))$ for all $g_0 \in \mathbb{R}$. -/
theorem sin_muOfG0_pos (g₀ : ℝ) : 0 < Real.sin (muOfG0 g₀) :=
  Real.sin_pos_of_pos_of_lt_pi (muOfG0_pos g₀) (muOfG0_lt_pi g₀)

/-- Spectral relation $\cot(\mu(g_0)) = -g_0 / 2$. -/
theorem real_cot_muOfG0 (g₀ : ℝ) : Real.cot (muOfG0 g₀) = -g₀ / 2 := by
  rw [muOfG0_def, Real.cot_eq_cos_div_sin, Real.cos_add, Real.sin_add, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  have hclean :
      (0 * Real.cos (Real.arctan (g₀ / 2)) - 1 * Real.sin (Real.arctan (g₀ / 2))) /
          (1 * Real.cos (Real.arctan (g₀ / 2)) + 0 * Real.sin (Real.arctan (g₀ / 2))) =
        -(Real.sin (Real.arctan (g₀ / 2)) / Real.cos (Real.arctan (g₀ / 2))) := by
    ring
  rw [hclean, ← Real.tan_eq_sin_div_cos, Real.tan_arctan, neg_div]

@[simp]
theorem muOfG0_zero : muOfG0 0 = Real.pi / 2 := by
  simp [muOfG0_def]

/-- Repulsive regime characterization $\mu(g_0) < \pi / 2 \iff g_0 < 0$. -/
theorem muOfG0_lt_pi_div_two_iff (g₀ : ℝ) : muOfG0 g₀ < Real.pi / 2 ↔ g₀ < 0 := by
  rw [muOfG0_def]
  have harc : Real.arctan (g₀ / 2) < 0 ↔ g₀ / 2 < 0 := Real.arctan_lt_zero
  constructor <;> intro h
  · have h1 : Real.arctan (g₀ / 2) < 0 := by linarith
    linarith [harc.mp h1]
  · have h1 : Real.arctan (g₀ / 2) < 0 := harc.mpr (by linarith)
    linarith

/-- Attractive regime characterization $\pi / 2 < \mu(g_0) \iff 0 < g_0$. -/
theorem pi_div_two_lt_muOfG0_iff (g₀ : ℝ) : Real.pi / 2 < muOfG0 g₀ ↔ 0 < g₀ := by
  rw [muOfG0_def]
  have harc : 0 < Real.arctan (g₀ / 2) ↔ 0 < g₀ / 2 := Real.arctan_pos
  constructor <;> intro h
  · have h1 : 0 < Real.arctan (g₀ / 2) := by linarith
    linarith [harc.mp h1]
  · have h1 : 0 < Real.arctan (g₀ / 2) := harc.mpr (by linarith)
    linarith

/-- Complex-valued Heaviside step function $\theta(r)$ equal to $1$ on $(0, \infty)$ and $0$ on
$(-\infty, 0]$. -/
noncomputable def heaviside (r : ℝ) : ℂ := by
  classical
  exact if 0 < r then 1 else 0

theorem heaviside_def (r : ℝ) [Decidable (0 < r)] :
    heaviside r = if 0 < r then 1 else 0 := by
  classical
  change @ite ℂ (0 < r) (Classical.propDecidable _) 1 0 = if 0 < r then 1 else 0
  split_ifs <;> rfl

@[simp]
theorem heaviside_of_pos {r : ℝ} (hr : 0 < r) : heaviside r = 1 := by
  classical
  rw [heaviside_def]
  exact ite_eq_left_iff.mpr fun h ↦ (h hr).elim

@[simp]
theorem heaviside_of_nonpos {r : ℝ} (hr : r ≤ 0) : heaviside r = 0 := by
  classical
  rw [heaviside_def]
  exact ite_eq_right_iff.mpr fun h ↦ (not_lt_of_ge hr h).elim

theorem heaviside_zero : heaviside 0 = 0 :=
  heaviside_of_nonpos le_rfl

/-- Complement identity $\theta(r) + \theta(-r) = 1$ away from $r = 0$. -/
theorem heaviside_add_heaviside_neg {r : ℝ} (hr : r ≠ 0) :
    heaviside r + heaviside (-r) = 1 := by
  rcases lt_trichotomy r 0 with h | h | h
  · rw [heaviside_of_nonpos h.le, heaviside_of_pos (neg_pos.mpr h), zero_add]
  · exact (hr h).elim
  · rw [heaviside_of_pos h, heaviside_of_nonpos (neg_nonpos.mpr h.le), add_zero]

/-- Symmetric sign step function $\epsilon(r)$ taking values $1$ for $r > 0$, $-1$ for $r < 0$,
and $0$ at $r = 0$. -/
noncomputable def signStep (r : ℝ) : ℂ := by
  classical
  exact if 0 < r then 1 else if r < 0 then -1 else 0

theorem signStep_def (r : ℝ) [Decidable (0 < r)] [Decidable (r < 0)] :
    signStep r = if 0 < r then 1 else if r < 0 then -1 else 0 := by
  classical
  change @ite ℂ (0 < r) (Classical.propDecidable _) 1
      (@ite ℂ (r < 0) (Classical.propDecidable _) (-1) 0) =
    if 0 < r then 1 else if r < 0 then -1 else 0
  split_ifs with h1 h2 <;> simp_all [lt_asymm]

@[simp]
theorem signStep_of_pos {r : ℝ} (hr : 0 < r) : signStep r = 1 := by
  classical
  rw [signStep_def]
  exact ite_eq_left_iff.mpr fun h ↦ (h hr).elim

@[simp]
theorem signStep_of_neg {r : ℝ} (hr : r < 0) : signStep r = -1 := by
  classical
  rw [signStep_def]
  split_ifs with h1
  · exfalso; linarith
  · rfl

@[simp]
theorem signStep_zero : signStep 0 = 0 := by
  classical
  rw [signStep_def]
  split_ifs <;> simp_all

/-- Oddness $\epsilon(-r) = -\epsilon(r)$ of the symmetric sign function. -/
theorem signStep_neg (r : ℝ) : signStep (-r) = -signStep r := by
  rcases lt_trichotomy r 0 with h | rfl | h
  · rw [signStep_of_neg h, signStep_of_pos (neg_pos.mpr h), neg_neg]
  · simp
  · rw [signStep_of_pos h, signStep_of_neg (neg_neg_of_pos h)]

/-- Decomposition $\epsilon(r) = \theta(r) - \theta(-r)$ in terms of `heaviside`. -/
theorem signStep_eq_heaviside_sub (r : ℝ) : signStep r = heaviside r - heaviside (-r) := by
  rcases lt_trichotomy r 0 with h | rfl | h
  · rw [signStep_of_neg h, heaviside_of_nonpos h.le, heaviside_of_pos (neg_pos.mpr h), zero_sub]
  · simp
  · rw [signStep_of_pos h, heaviside_of_pos h, heaviside_of_nonpos (neg_nonpos.mpr h.le),
      sub_zero]

/-! ### Null Coordinates, Exponential Mass, and One-Particle Spinors -/

/-- Light-cone null coordinate $z = x - t$. -/
def nullZ (x t : ℝ) : ℝ := x - t

theorem nullZ_def (x t : ℝ) : nullZ x t = x - t := by rfl

/-- Conjugate light-cone null coordinate $\bar{z} = x + t$. -/
def nullZBar (x t : ℝ) : ℝ := x + t

theorem nullZBar_def (x t : ℝ) : nullZBar x t = x + t := by rfl

/-- Spatial coordinate $x = (z + \bar{z}) / 2$ recovered from null coordinates. -/
noncomputable def xOfNull (z zBar : ℝ) : ℝ := (z + zBar) / 2

theorem xOfNull_def (z zBar : ℝ) : xOfNull z zBar = (z + zBar) / 2 := by rfl

/-- Time coordinate $t = (\bar{z} - z) / 2$ recovered from null coordinates. -/
noncomputable def tOfNull (z zBar : ℝ) : ℝ := (zBar - z) / 2

theorem tOfNull_def (z zBar : ℝ) : tOfNull z zBar = (zBar - z) / 2 := by rfl

@[simp]
theorem nullZ_xOfNull_tOfNull (z zBar : ℝ) :
    nullZ (xOfNull z zBar) (tOfNull z zBar) = z := by
  rw [nullZ_def, xOfNull_def, tOfNull_def]
  ring

@[simp]
theorem nullZBar_xOfNull_tOfNull (z zBar : ℝ) :
    nullZBar (xOfNull z zBar) (tOfNull z zBar) = zBar := by
  rw [nullZBar_def, xOfNull_def, tOfNull_def]
  ring

@[simp]
theorem xOfNull_nullZ_nullZBar (x t : ℝ) :
    xOfNull (nullZ x t) (nullZBar x t) = x := by
  rw [xOfNull_def, nullZ_def, nullZBar_def]
  ring

@[simp]
theorem tOfNull_nullZ_nullZBar (x t : ℝ) :
    tOfNull (nullZ x t) (nullZBar x t) = t := by
  rw [tOfNull_def, nullZ_def, nullZBar_def]
  ring

theorem nullZ_add_left (x L t : ℝ) : nullZ (x + L) t = nullZ x t + L := by
  rw [nullZ_def, nullZ_def]
  ring

theorem nullZBar_add_left (x L t : ℝ) : nullZBar (x + L) t = nullZBar x t + L := by
  rw [nullZBar_def, nullZBar_def]
  ring

/-- Exponentially driven bare mass protocol $m_b(t) = m_* e^{\kappa t}$. -/
noncomputable def expMass (m₀ κ t : ℝ) : ℝ :=
  m₀ * Real.exp (κ * t)

theorem expMass_def (m₀ κ t : ℝ) : expMass m₀ κ t = m₀ * Real.exp (κ * t) := by rfl

@[simp]
theorem expMass_zero (m₀ κ : ℝ) : expMass m₀ κ 0 = m₀ := by
  simp [expMass_def]

@[simp]
theorem expMass_zero_rate (m₀ t : ℝ) : expMass m₀ 0 t = m₀ := by
  simp [expMass_def]

/-- Nonvanishing of `expMass` whenever $m_* \ne 0$. -/
theorem expMass_ne_zero {m₀ : ℝ} (hm₀ : m₀ ≠ 0) (κ t : ℝ) : expMass m₀ κ t ≠ 0 := by
  rw [expMass_def]
  exact mul_ne_zero hm₀ (Real.exp_ne_zero _)

/-- Positivity of `expMass` whenever $m_* > 0$. -/
theorem expMass_pos {m₀ : ℝ} (hm₀ : 0 < m₀) (κ t : ℝ) : 0 < expMass m₀ κ t := by
  rw [expMass_def]
  exact mul_pos hm₀ (Real.exp_pos _)

/-- Multiplicative time-translation identity for `expMass`. -/
theorem expMass_add (m₀ κ t₁ t₂ : ℝ) :
    expMass m₀ κ (t₁ + t₂) = expMass m₀ κ t₁ * Real.exp (κ * t₂) := by
  rw [expMass_def, expMass_def, mul_add, Real.exp_add, mul_assoc]

/-- Null-coordinate factor $F(z) = e^{-\kappa z / 2}$ entering the rapidity ansatz. -/
noncomputable def nullFactorF (κ z : ℝ) : ℂ :=
  Complex.exp (-((κ : ℂ) * (z : ℂ) / 2))

theorem nullFactorF_def (κ z : ℝ) :
    nullFactorF κ z = Complex.exp (-((κ : ℂ) * (z : ℂ) / 2)) := by rfl

theorem nullFactorF_ne_zero (κ z : ℝ) : nullFactorF κ z ≠ 0 :=
  Complex.exp_ne_zero _

@[simp]
theorem nullFactorF_zero (κ : ℝ) : nullFactorF κ 0 = 1 := by
  simp [nullFactorF_def]

/-- Conjugate null-coordinate factor $\bar{F}(\bar{z}) = e^{\kappa \bar{z} / 2}$ entering the
rapidity ansatz. -/
noncomputable def nullFactorFBar (κ zBar : ℝ) : ℂ :=
  Complex.exp ((κ : ℂ) * (zBar : ℂ) / 2)

theorem nullFactorFBar_def (κ zBar : ℝ) :
    nullFactorFBar κ zBar = Complex.exp ((κ : ℂ) * (zBar : ℂ) / 2) := by rfl

theorem nullFactorFBar_ne_zero (κ zBar : ℝ) : nullFactorFBar κ zBar ≠ 0 :=
  Complex.exp_ne_zero _

@[simp]
theorem nullFactorFBar_zero (κ : ℝ) : nullFactorFBar κ 0 = 1 := by
  simp [nullFactorFBar_def]

/-- Scalar phase factor $\widehat G_\beta(z, \bar{z})$ integrating the coupled null-coordinate
Dirac equations under the exponential mass protocol. -/
noncomputable def hatG (m₀ κ β x t : ℝ) : ℂ :=
  Complex.exp (-(Complex.I * (m₀ : ℂ) / (2 * (κ : ℂ))) *
    (Complex.exp (-(β : ℂ) + (κ : ℂ) * (nullZBar x t : ℂ)) +
      Complex.exp ((β : ℂ) - (κ : ℂ) * (nullZ x t : ℂ))))

theorem hatG_def (m₀ κ β x t : ℝ) :
    hatG m₀ κ β x t = Complex.exp (-(Complex.I * (m₀ : ℂ) / (2 * (κ : ℂ))) *
      (Complex.exp (-(β : ℂ) + (κ : ℂ) * (nullZBar x t : ℂ)) +
        Complex.exp ((β : ℂ) - (κ : ℂ) * (nullZ x t : ℂ)))) := by rfl

theorem hatG_ne_zero (m₀ κ β x t : ℝ) : hatG m₀ κ β x t ≠ 0 :=
  Complex.exp_ne_zero _

/-- Spectrally normalized one-particle Dirac spinor $\widehat f_\beta(x, t)$. -/
noncomputable def hatSpinor (m₀ κ β x t : ℝ) : SpinorComp → ℂ
  | .R =>
    Complex.exp ((κ : ℂ) * (t : ℂ) / 2) *
      Complex.exp (((β : ℂ) - (κ : ℂ) * (x : ℂ)) / 2) *
      Complex.exp (-(Complex.I / (κ : ℂ)) * (expMass m₀ κ t : ℂ) *
        (Real.cosh (β - κ * x) : ℂ))
  | .L =>
    -Complex.I * Complex.exp ((κ : ℂ) * (t : ℂ) / 2) *
      Complex.exp (-((β : ℂ) - (κ : ℂ) * (x : ℂ)) / 2) *
      Complex.exp (-(Complex.I / (κ : ℂ)) * (expMass m₀ κ t : ℂ) *
        (Real.cosh (β - κ * x) : ℂ))

theorem hatSpinor_def (m₀ κ β x t : ℝ) (c : SpinorComp) :
    hatSpinor m₀ κ β x t c = match c with
      | .R =>
        Complex.exp ((κ : ℂ) * (t : ℂ) / 2) *
          Complex.exp (((β : ℂ) - (κ : ℂ) * (x : ℂ)) / 2) *
          Complex.exp (-(Complex.I / (κ : ℂ)) * (expMass m₀ κ t : ℂ) *
            (Real.cosh (β - κ * x) : ℂ))
      | .L =>
        -Complex.I * Complex.exp ((κ : ℂ) * (t : ℂ) / 2) *
          Complex.exp (-((β : ℂ) - (κ : ℂ) * (x : ℂ)) / 2) *
          Complex.exp (-(Complex.I / (κ : ℂ)) * (expMass m₀ κ t : ℂ) *
            (Real.cosh (β - κ * x) : ℂ)) := by
  cases c <;> rfl

@[simp]
theorem hatSpinor_apply_R (m₀ κ β x t : ℝ) :
    hatSpinor m₀ κ β x t .R =
      Complex.exp ((κ : ℂ) * (t : ℂ) / 2) *
        Complex.exp (((β : ℂ) - (κ : ℂ) * (x : ℂ)) / 2) *
        Complex.exp (-(Complex.I / (κ : ℂ)) * (expMass m₀ κ t : ℂ) *
          (Real.cosh (β - κ * x) : ℂ)) := by rfl

@[simp]
theorem hatSpinor_apply_L (m₀ κ β x t : ℝ) :
    hatSpinor m₀ κ β x t .L =
      -Complex.I * Complex.exp ((κ : ℂ) * (t : ℂ) / 2) *
        Complex.exp (-((β : ℂ) - (κ : ℂ) * (x : ℂ)) / 2) *
        Complex.exp (-(Complex.I / (κ : ℂ)) * (expMass m₀ κ t : ℂ) *
          (Real.cosh (β - κ * x) : ℂ)) := by rfl

/-- Nonvanishing of `hatSpinor` for all parameter values and spinor components. -/
theorem hatSpinor_ne_zero (m₀ κ β x t : ℝ) (c : SpinorComp) :
    hatSpinor m₀ κ β x t c ≠ 0 := by
  cases c
  · simp [Complex.exp_ne_zero]
  · simp [Complex.I_ne_zero, Complex.exp_ne_zero]

private lemma hatG_exponent_eq {m₀ κ : ℝ} (hκ : κ ≠ 0) (β x t : ℝ) :
    -(Complex.I * (m₀ : ℂ) / (2 * (κ : ℂ))) *
      (Complex.exp (-(β : ℂ) + (κ : ℂ) * (nullZBar x t : ℂ)) +
        Complex.exp ((β : ℂ) - (κ : ℂ) * (nullZ x t : ℂ))) =
      -(Complex.I / (κ : ℂ)) * (expMass m₀ κ t : ℂ) * (Real.cosh (β - κ * x) : ℂ) := by
  have hκC : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
  rw [nullZ_def, nullZBar_def, expMass_def, Complex.ofReal_cosh, Complex.cosh]
  push_cast
  have h1 : -(β : ℂ) + (κ : ℂ) * ((x : ℂ) + (t : ℂ)) =
      (κ : ℂ) * (t : ℂ) + -((β : ℂ) - (κ : ℂ) * (x : ℂ)) := by ring
  have h2 : (β : ℂ) - (κ : ℂ) * ((x : ℂ) - (t : ℂ)) =
      (κ : ℂ) * (t : ℂ) + ((β : ℂ) - (κ : ℂ) * (x : ℂ)) := by ring
  rw [h1, h2, Complex.exp_add, Complex.exp_add]
  field_simp [hκC]
  ring

/-- Equivalence of the explicit `R` component of `hatSpinor` with the rapidity-factorized
ansatz built from `nullFactorF` and `hatG`. -/
theorem hatSpinor_R_eq_rapidityAnsatz {m₀ κ : ℝ} (hκ : κ ≠ 0) (β x t : ℝ) :
    hatSpinor m₀ κ β x t .R =
      Complex.exp ((β : ℂ) / 2) * nullFactorF κ (nullZ x t) * hatG m₀ κ β x t := by
  rw [hatSpinor_apply_R, nullFactorF_def, hatG_def, hatG_exponent_eq hκ, nullZ_def]
  push_cast
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  ring

/-- Equivalence of the explicit `L` component of `hatSpinor` with the rapidity-factorized
ansatz built from `nullFactorFBar` and `hatG`. -/
theorem hatSpinor_L_eq_rapidityAnsatz {m₀ κ : ℝ} (hκ : κ ≠ 0) (β x t : ℝ) :
    hatSpinor m₀ κ β x t .L =
      -Complex.I * Complex.exp (-((β : ℂ) / 2)) *
        nullFactorFBar κ (nullZBar x t) * hatG m₀ κ β x t := by
  rw [hatSpinor_apply_L, nullFactorFBar_def, hatG_def, hatG_exponent_eq hκ, nullZBar_def]
  push_cast
  simp only [mul_assoc]
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  ring

/-- Equivalence between the explicit spinor `hatSpinor` and the rapidity-factorized ansatz
for nonzero drive rate $\kappa \ne 0$. -/
theorem hatSpinor_eq_rapidityAnsatz {m₀ κ : ℝ} (hκ : κ ≠ 0) (β x t : ℝ) (c : SpinorComp) :
    hatSpinor m₀ κ β x t c = match c with
      | .R => Complex.exp ((β : ℂ) / 2) * nullFactorF κ (nullZ x t) * hatG m₀ κ β x t
      | .L => -Complex.I * Complex.exp (-((β : ℂ) / 2)) *
          nullFactorFBar κ (nullZBar x t) * hatG m₀ κ β x t := by
  cases c
  · exact hatSpinor_R_eq_rapidityAnsatz hκ β x t
  · exact hatSpinor_L_eq_rapidityAnsatz hκ β x t

/-- Rapidity-lattice shift $p = \kappa L$ induced by spatial winding over circumference $L$. -/
def rapidityStep (κ L : ℝ) : ℝ := κ * L

theorem rapidityStep_def (κ L : ℝ) : rapidityStep κ L = κ * L := by rfl

@[simp]
theorem rapidityStep_zero_left (L : ℝ) : rapidityStep 0 L = 0 := by
  simp [rapidityStep_def]

@[simp]
theorem rapidityStep_zero_right (κ : ℝ) : rapidityStep κ 0 = 0 := by
  simp [rapidityStep_def]

theorem rapidityStep_pos {κ L : ℝ} (hκ : 0 < κ) (hL : 0 < L) : 0 < rapidityStep κ L :=
  mul_pos hκ hL

/-- Analytically damped rapidity-transform kernel obtained from `hatSpinor` by replacing
$\mathrm{i} m_b(t) / \kappa$ with $z \in \mathbb{C}$ ($\mathrm{Re}\, z > 0$). -/
noncomputable def dampedHatSpinor (κ : ℝ) (z : ℂ) (β x t : ℝ) : SpinorComp → ℂ
  | .R =>
    Complex.exp ((κ : ℂ) * (t : ℂ) / 2) *
      Complex.exp (((β : ℂ) - (κ : ℂ) * (x : ℂ)) / 2) *
      Complex.exp (-z * (Real.cosh (β - κ * x) : ℂ))
  | .L =>
    -Complex.I * Complex.exp ((κ : ℂ) * (t : ℂ) / 2) *
      Complex.exp (-((β : ℂ) - (κ : ℂ) * (x : ℂ)) / 2) *
      Complex.exp (-z * (Real.cosh (β - κ * x) : ℂ))

theorem dampedHatSpinor_def (κ : ℝ) (z : ℂ) (β x t : ℝ) (c : SpinorComp) :
    dampedHatSpinor κ z β x t c = match c with
      | .R =>
        Complex.exp ((κ : ℂ) * (t : ℂ) / 2) *
          Complex.exp (((β : ℂ) - (κ : ℂ) * (x : ℂ)) / 2) *
          Complex.exp (-z * (Real.cosh (β - κ * x) : ℂ))
      | .L =>
        -Complex.I * Complex.exp ((κ : ℂ) * (t : ℂ) / 2) *
          Complex.exp (-((β : ℂ) - (κ : ℂ) * (x : ℂ)) / 2) *
          Complex.exp (-z * (Real.cosh (β - κ * x) : ℂ)) := by
  cases c <;> rfl

@[simp]
theorem dampedHatSpinor_apply_R (κ : ℝ) (z : ℂ) (β x t : ℝ) :
    dampedHatSpinor κ z β x t .R =
      Complex.exp ((κ : ℂ) * (t : ℂ) / 2) *
        Complex.exp (((β : ℂ) - (κ : ℂ) * (x : ℂ)) / 2) *
        Complex.exp (-z * (Real.cosh (β - κ * x) : ℂ)) := by rfl

@[simp]
theorem dampedHatSpinor_apply_L (κ : ℝ) (z : ℂ) (β x t : ℝ) :
    dampedHatSpinor κ z β x t .L =
      -Complex.I * Complex.exp ((κ : ℂ) * (t : ℂ) / 2) *
        Complex.exp (-((β : ℂ) - (κ : ℂ) * (x : ℂ)) / 2) *
        Complex.exp (-z * (Real.cosh (β - κ * x) : ℂ)) := by rfl

/-- Boundary evaluation of `dampedHatSpinor` at $z = \mathrm{i} m_b(t) / \kappa$, recovering
`hatSpinor` identically. -/
theorem dampedHatSpinor_at_realTime (m₀ κ β x t : ℝ) (c : SpinorComp) :
    dampedHatSpinor κ (Complex.I * (expMass m₀ κ t : ℂ) / (κ : ℂ)) β x t c =
      hatSpinor m₀ κ β x t c := by
  cases c <;> [rw [dampedHatSpinor_apply_R, hatSpinor_apply_R];
    rw [dampedHatSpinor_apply_L, hatSpinor_apply_L]] <;> congr 2 <;> ring

/-- Spatial winding translation for the analytically damped kernel `dampedHatSpinor`:
$\widehat f_\beta(x + L, t; z) = \widehat f_{\beta - \kappa L}(x, t; z)$. -/
theorem dampedHatSpinor_winding (κ L : ℝ) (z : ℂ) (β x t : ℝ) (c : SpinorComp) :
    dampedHatSpinor κ z β (x + L) t c =
      dampedHatSpinor κ z (β - rapidityStep κ L) x t c := by
  have hdiff : β - κ * (x + L) = (β - rapidityStep κ L) - κ * x := by
    rw [rapidityStep_def]; ring
  have hdiffC :
      (β : ℂ) - (κ : ℂ) * ((x + L : ℝ) : ℂ) =
        ((β - rapidityStep κ L : ℝ) : ℂ) - (κ : ℂ) * (x : ℂ) := by
    rw [rapidityStep_def]; push_cast; ring
  cases c
  · rw [dampedHatSpinor_apply_R, dampedHatSpinor_apply_R, hdiff]
    simp only [Complex.ofReal_add] at hdiffC ⊢; rw [hdiffC]
  · rw [dampedHatSpinor_apply_L, dampedHatSpinor_apply_L, hdiff]
    simp only [Complex.ofReal_add] at hdiffC ⊢; rw [hdiffC]

/-- Modulus bound on `dampedHatSpinor κ z β x t c` in terms of `z.re` and `|β - κ * x|`. -/
theorem norm_dampedHatSpinor_le (κ : ℝ) (z : ℂ) (β x t : ℝ) (c : SpinorComp) :
    ‖dampedHatSpinor κ z β x t c‖ ≤
      Real.exp (κ * t / 2) * Real.exp (|β - κ * x| / 2 - z.re * Real.cosh (β - κ * x)) := by
  have hre : (-z * (Real.cosh (β - κ * x) : ℂ)).re = -z.re * Real.cosh (β - κ * x) := by
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im]; ring
  have h1 : ((κ : ℂ) * (t : ℂ) / 2).re = κ * t / 2 := by
    rw [show (κ : ℂ) * (t : ℂ) / 2 = ((κ * t / 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  cases c
  · rw [dampedHatSpinor_apply_R, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp,
      Complex.norm_exp, hre, h1, show (((β : ℂ) - (κ : ℂ) * (x : ℂ)) / 2) =
        (((β - κ * x) / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    linarith [le_abs_self (β - κ * x)]
  · rw [dampedHatSpinor_apply_L, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_exp, Complex.norm_exp, Complex.norm_exp, hre, h1,
      show (-((β : ℂ) - (κ : ℂ) * (x : ℂ)) / 2).re = -(β - κ * x) / 2 by simp,
      mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    linarith [neg_le_abs (β - κ * x)]

/-- Norm summability of `dampedHatSpinor` along any nondegenerate rapidity lattice
`βtilde + p * n` (`p ≠ 0`, `0 < z.re`). -/
theorem summable_norm_dampedHatSpinor_lattice (κ : ℝ) {z : ℂ} (hz : 0 < z.re)
    {p : ℝ} (hp : p ≠ 0) (βtilde x t : ℝ) (c : SpinorComp) :
    Summable fun n : ℤ ↦ ‖dampedHatSpinor κ z (βtilde + p * (n : ℝ)) x t c‖ := by
  let r : ℝ := |p| / 2
  have hr : 0 < r := div_pos (abs_pos.mpr hp) two_pos
  have hgeom : Summable (fun n : ℤ ↦ Real.exp (-r * |(n : ℝ)|)) := by
    have hnat : Summable (fun k : ℕ ↦ Real.exp (-r) ^ k) :=
      summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr))
    refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
    · convert hnat using 1; ext k; rw [← Real.exp_nat_mul]; simp [abs_of_nonneg, mul_comm]
    · convert hnat using 1; ext k; rw [← Real.exp_nat_mul]; simp [abs_neg, mul_comm]
  let M : ℝ := Real.log (2 / z.re)
  let C : ℝ := Real.exp (κ * t / 2) * Real.exp (M - 1 + |βtilde - κ * x| / 2)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (hgeom.mul_left C)
  have hu_le : ∀ u : ℝ, |u| - z.re * Real.cosh u ≤ M - 1 := fun u ↦ by
    have hcosh : Real.exp |u| ≤ 2 * Real.cosh u := by
      rw [Real.cosh_eq]
      rcases le_or_gt 0 u with h | h
      · rw [abs_of_nonneg h]; linarith [Real.exp_pos (-u)]
      · rw [abs_of_neg h]; linarith [Real.exp_pos u]
    have hexpM : Real.exp M = 2 / z.re := Real.exp_log (by positivity)
    have h1 : 1 + (|u| - M) ≤ Real.exp |u| / Real.exp M := by
      rw [← Real.exp_sub]; linarith [Real.add_one_le_exp (|u| - M)]
    have h2 : 1 + (|u| - M) ≤ (z.re / 2) * Real.exp |u| := calc
      1 + (|u| - M) ≤ Real.exp |u| / Real.exp M := h1
      _ = (z.re / 2) * Real.exp |u| := by rw [hexpM]; field_simp [hz.ne']
    nlinarith
  let u : ℝ := βtilde + p * (n : ℝ) - κ * x
  have htri : |p| * |(n : ℝ)| ≤ |u| + |βtilde - κ * x| := by
    calc |p| * |(n : ℝ)| = |p * (n : ℝ)| := (abs_mul p _).symm
      _ = |u - (βtilde - κ * x)| := by dsimp only [u]; ring_nf
      _ ≤ |u| + |βtilde - κ * x| := abs_sub _ _
  have hexp : |u| / 2 - z.re * Real.cosh u ≤ (M - 1 + |βtilde - κ * x| / 2) + (-r * |(n : ℝ)|) := by
    have h3 := hu_le u
    dsimp only [r]
    linarith [abs_nonneg u]
  calc ‖dampedHatSpinor κ z (βtilde + p * (n : ℝ)) x t c‖
      ≤ Real.exp (κ * t / 2) * Real.exp (|u| / 2 - z.re * Real.cosh u) :=
        norm_dampedHatSpinor_le κ z (βtilde + p * (n : ℝ)) x t c
    _ ≤ Real.exp (κ * t / 2) *
          Real.exp ((M - 1 + |βtilde - κ * x| / 2) + (-r * |(n : ℝ)|)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (Real.exp_pos _).le
    _ = C * Real.exp (-r * |(n : ℝ)|) := by
        rw [Real.exp_add, ← mul_assoc]

/-- Plane-wave normalization factor $a(\beta) = e^{-\mathrm{i} m_* \cosh\beta / \kappa}$
relating the hatted and plane-wave spinor bases. -/
noncomputable def planeWavePhase (m₀ κ β : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (m₀ : ℂ) * (Real.cosh β : ℂ) / (κ : ℂ))

theorem planeWavePhase_def (m₀ κ β : ℝ) :
    planeWavePhase m₀ κ β =
      Complex.exp (-Complex.I * (m₀ : ℂ) * (Real.cosh β : ℂ) / (κ : ℂ)) := by rfl

theorem planeWavePhase_ne_zero (m₀ κ β : ℝ) : planeWavePhase m₀ κ β ≠ 0 :=
  Complex.exp_ne_zero _

/-- Plane-wave normalized spinor $f_\beta(x, t) = a(\beta)^{-1} \widehat f_\beta(x, t)$
manifesting the static limit $\kappa \to 0$. -/
noncomputable def planeWaveSpinor (m₀ κ β x t : ℝ) (c : SpinorComp) : ℂ :=
  (planeWavePhase m₀ κ β)⁻¹ * hatSpinor m₀ κ β x t c

theorem planeWaveSpinor_def (m₀ κ β x t : ℝ) (c : SpinorComp) :
    planeWaveSpinor m₀ κ β x t c =
      (planeWavePhase m₀ κ β)⁻¹ * hatSpinor m₀ κ β x t c := by rfl

/-- Explicit `R`-component formula for `planeWaveSpinor`. -/
theorem planeWaveSpinor_explicit_R (m₀ κ β x t : ℝ) :
    planeWaveSpinor m₀ κ β x t .R =
      Complex.exp ((κ : ℂ) * (t : ℂ) / 2) *
        Complex.exp (((β : ℂ) - (κ : ℂ) * (x : ℂ)) / 2) *
        Complex.exp (-(Complex.I / (κ : ℂ)) *
          ((expMass m₀ κ t : ℂ) * (Real.cosh (β - κ * x) : ℂ) -
            (m₀ : ℂ) * (Real.cosh β : ℂ))) := by
  rw [planeWaveSpinor_def, planeWavePhase_def, hatSpinor_apply_R, ← Complex.exp_neg]
  simp only [mul_assoc, ← Complex.exp_add]
  congr 1
  ring

/-- Explicit `L`-component formula for `planeWaveSpinor`. -/
theorem planeWaveSpinor_explicit_L (m₀ κ β x t : ℝ) :
    planeWaveSpinor m₀ κ β x t .L =
      -Complex.I * Complex.exp ((κ : ℂ) * (t : ℂ) / 2) *
        Complex.exp (-((β : ℂ) - (κ : ℂ) * (x : ℂ)) / 2) *
        Complex.exp (-(Complex.I / (κ : ℂ)) *
          ((expMass m₀ κ t : ℂ) * (Real.cosh (β - κ * x) : ℂ) -
            (m₀ : ℂ) * (Real.cosh β : ℂ))) := by
  rw [planeWaveSpinor_def, planeWavePhase_def, hatSpinor_apply_L, ← Complex.exp_neg]
  rw [mul_comm (Complex.exp (-(-Complex.I * (m₀ : ℂ) * (Real.cosh β : ℂ) / (κ : ℂ))))]
  simp only [mul_assoc, ← Complex.exp_add]
  congr 2
  ring

/-- Explicit component formula for `planeWaveSpinor`. -/
theorem planeWaveSpinor_explicit (m₀ κ β x t : ℝ) (c : SpinorComp) :
    planeWaveSpinor m₀ κ β x t c = match c with
      | .R =>
        Complex.exp ((κ : ℂ) * (t : ℂ) / 2) *
          Complex.exp (((β : ℂ) - (κ : ℂ) * (x : ℂ)) / 2) *
          Complex.exp (-(Complex.I / (κ : ℂ)) *
            ((expMass m₀ κ t : ℂ) * (Real.cosh (β - κ * x) : ℂ) -
              (m₀ : ℂ) * (Real.cosh β : ℂ)))
      | .L =>
        -Complex.I * Complex.exp ((κ : ℂ) * (t : ℂ) / 2) *
          Complex.exp (-((β : ℂ) - (κ : ℂ) * (x : ℂ)) / 2) *
          Complex.exp (-(Complex.I / (κ : ℂ)) *
            ((expMass m₀ κ t : ℂ) * (Real.cosh (β - κ * x) : ℂ) -
              (m₀ : ℂ) * (Real.cosh β : ℂ))) := by
  cases c
  · exact planeWaveSpinor_explicit_R m₀ κ β x t
  · exact planeWaveSpinor_explicit_L m₀ κ β x t

theorem planeWaveSpinor_ne_zero (m₀ κ β x t : ℝ) (c : SpinorComp) :
    planeWaveSpinor m₀ κ β x t c ≠ 0 := by
  rw [planeWaveSpinor_def]
  exact mul_ne_zero (inv_ne_zero (planeWavePhase_ne_zero m₀ κ β))
    (hatSpinor_ne_zero m₀ κ β x t c)

/-- Plane-wave spatial winding phase $P(\beta) = \exp\bigl(\frac{2\mathrm{i}m_*}{\kappa}
\sinh\frac{\kappa L}{2}\sinh(\beta - \frac{\kappa L}{2})\bigr)$. -/
noncomputable def windingPhaseP (m₀ κ L β : ℝ) : ℂ :=
  Complex.exp (2 * Complex.I * (m₀ : ℂ) / (κ : ℂ) *
    (Real.sinh (κ * L / 2) : ℂ) * (Real.sinh (β - κ * L / 2) : ℂ))

theorem windingPhaseP_def (m₀ κ L β : ℝ) :
    windingPhaseP m₀ κ L β =
      Complex.exp (2 * Complex.I * (m₀ : ℂ) / (κ : ℂ) *
        (Real.sinh (κ * L / 2) : ℂ) * (Real.sinh (β - κ * L / 2) : ℂ)) := by rfl

theorem windingPhaseP_ne_zero (m₀ κ L β : ℝ) : windingPhaseP m₀ κ L β ≠ 0 :=
  Complex.exp_ne_zero _

/-- Difference identity $a(\beta - \kappa L) = P(\beta)\,a(\beta)$ linking `planeWavePhase` and
`windingPhaseP`. -/
theorem planeWavePhase_sub_step (m₀ κ L β : ℝ) :
    planeWavePhase m₀ κ (β - κ * L) =
      windingPhaseP m₀ κ L β * planeWavePhase m₀ κ β := by
  rw [planeWavePhase_def, windingPhaseP_def, planeWavePhase_def, ← Complex.exp_add]
  congr 1
  have hcosh :
      Real.cosh (β - κ * L) =
        Real.cosh β - 2 * Real.sinh (κ * L / 2) * Real.sinh (β - κ * L / 2) := by
    have h1 : β - κ * L = (β - κ * L / 2) - κ * L / 2 := by ring
    have h2 : β = (β - κ * L / 2) + κ * L / 2 := by ring
    rw [h1]
    conv_rhs => rw [h2]
    rw [Real.cosh_sub, Real.cosh_add]
    ring
  rw [hcosh]
  push_cast
  ring

/-- Static massive Dirac plane-wave spinor
$\begin{pmatrix} e^{\beta/2} \\ -\mathrm{i} e^{-\beta/2} \end{pmatrix}
e^{\mathrm{i} m_* (x \sinh\beta - t \cosh\beta)}$. -/
noncomputable def staticSpinor (m₀ β x t : ℝ) : SpinorComp → ℂ
  | .R =>
    Complex.exp ((β : ℂ) / 2) *
      Complex.exp (Complex.I * (m₀ : ℂ) * (x : ℂ) * (Real.sinh β : ℂ) -
        Complex.I * (m₀ : ℂ) * (t : ℂ) * (Real.cosh β : ℂ))
  | .L =>
    -Complex.I * Complex.exp (-((β : ℂ) / 2)) *
      Complex.exp (Complex.I * (m₀ : ℂ) * (x : ℂ) * (Real.sinh β : ℂ) -
        Complex.I * (m₀ : ℂ) * (t : ℂ) * (Real.cosh β : ℂ))

theorem staticSpinor_def (m₀ β x t : ℝ) (c : SpinorComp) :
    staticSpinor m₀ β x t c = match c with
      | .R =>
        Complex.exp ((β : ℂ) / 2) *
          Complex.exp (Complex.I * (m₀ : ℂ) * (x : ℂ) * (Real.sinh β : ℂ) -
            Complex.I * (m₀ : ℂ) * (t : ℂ) * (Real.cosh β : ℂ))
      | .L =>
        -Complex.I * Complex.exp (-((β : ℂ) / 2)) *
          Complex.exp (Complex.I * (m₀ : ℂ) * (x : ℂ) * (Real.sinh β : ℂ) -
            Complex.I * (m₀ : ℂ) * (t : ℂ) * (Real.cosh β : ℂ)) := by
  cases c <;> rfl

@[simp]
theorem staticSpinor_apply_R (m₀ β x t : ℝ) :
    staticSpinor m₀ β x t .R =
      Complex.exp ((β : ℂ) / 2) *
        Complex.exp (Complex.I * (m₀ : ℂ) * (x : ℂ) * (Real.sinh β : ℂ) -
          Complex.I * (m₀ : ℂ) * (t : ℂ) * (Real.cosh β : ℂ)) := by rfl

@[simp]
theorem staticSpinor_apply_L (m₀ β x t : ℝ) :
    staticSpinor m₀ β x t .L =
      -Complex.I * Complex.exp (-((β : ℂ) / 2)) *
        Complex.exp (Complex.I * (m₀ : ℂ) * (x : ℂ) * (Real.sinh β : ℂ) -
          Complex.I * (m₀ : ℂ) * (t : ℂ) * (Real.cosh β : ℂ)) := by rfl

theorem staticSpinor_ne_zero (m₀ β x t : ℝ) (c : SpinorComp) :
    staticSpinor m₀ β x t c ≠ 0 := by
  cases c
  · simp [Complex.exp_ne_zero]
  · simp [Complex.I_ne_zero, Complex.exp_ne_zero]

/-! ### Scalar S-Matrix and $q$-Pochhammer Weight -/

/-- Massive-Thirring two-particle scalar S-matrix
$S_\mu(\theta) = -\frac{\sinh(\theta / 2 - \mathrm{i}\mu)}{\sinh(\theta / 2 + \mathrm{i}\mu)}$. -/
noncomputable def scalarSMatrix (μ : ℝ) (θ : ℂ) : ℂ :=
  -(Complex.sinh (θ / 2 - Complex.I * (μ : ℂ)) /
    Complex.sinh (θ / 2 + Complex.I * (μ : ℂ)))

theorem scalarSMatrix_def (μ : ℝ) (θ : ℂ) :
    scalarSMatrix μ θ = -(Complex.sinh (θ / 2 - Complex.I * (μ : ℂ)) /
      Complex.sinh (θ / 2 + Complex.I * (μ : ℂ))) := by rfl

/-- Cotangent-hyperbolic tangent representation
$S_\mu(\theta) = (1 + \mathrm{i}\cot\mu\tanh(\theta/2)) / (1 - \mathrm{i}\cot\mu\tanh(\theta/2))$
away from $\sin\mu = 0$ and $\cosh(\theta/2) = 0$. -/
theorem scalarSMatrix_of_cot {μ : ℝ} {θ : ℂ} (hsin : Real.sin μ ≠ 0)
    (hcosh : Complex.cosh (θ / 2) ≠ 0) :
    scalarSMatrix μ θ =
      (1 + Complex.I * (Real.cot μ : ℂ) * Complex.tanh (θ / 2)) /
        (1 - Complex.I * (Real.cot μ : ℂ) * Complex.tanh (θ / 2)) := by
  have hsinC : (Real.sin μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  have hscale : Complex.I * Complex.cosh (θ / 2) * (Real.sin μ : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero Complex.I_ne_zero hcosh) hsinC
  have hs1 : Complex.sinh (θ / 2 - Complex.I * (μ : ℂ)) =
      Complex.sinh (θ / 2) * (Real.cos μ : ℂ) -
        Complex.I * Complex.cosh (θ / 2) * (Real.sin μ : ℂ) := by
    rw [Complex.sinh_sub, mul_comm Complex.I (μ : ℂ), Complex.cosh_mul_I, Complex.sinh_mul_I,
      Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  have hs2 : Complex.sinh (θ / 2 + Complex.I * (μ : ℂ)) =
      Complex.sinh (θ / 2) * (Real.cos μ : ℂ) +
        Complex.I * Complex.cosh (θ / 2) * (Real.sin μ : ℂ) := by
    rw [Complex.sinh_add, mul_comm Complex.I (μ : ℂ), Complex.cosh_mul_I, Complex.sinh_mul_I,
      Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  have hnum : 1 + Complex.I * (Real.cot μ : ℂ) * Complex.tanh (θ / 2) =
      -Complex.sinh (θ / 2 - Complex.I * (μ : ℂ)) /
        (Complex.I * Complex.cosh (θ / 2) * (Real.sin μ : ℂ)) := by
    rw [hs1, Real.cot_eq_cos_div_sin, Complex.ofReal_div, Complex.tanh_eq_sinh_div_cosh]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    field_simp [hsinC, hcosh, Complex.I_ne_zero]
    linear_combination (Complex.sinh (θ / 2) * (Real.cos μ : ℂ)) * hI2
  have hbot : 1 - Complex.I * (Real.cot μ : ℂ) * Complex.tanh (θ / 2) =
      Complex.sinh (θ / 2 + Complex.I * (μ : ℂ)) /
        (Complex.I * Complex.cosh (θ / 2) * (Real.sin μ : ℂ)) := by
    rw [hs2, Real.cot_eq_cos_div_sin, Complex.ofReal_div, Complex.tanh_eq_sinh_div_cosh]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    field_simp [hsinC, hcosh, Complex.I_ne_zero]
    linear_combination -(Complex.sinh (θ / 2) * (Real.cos μ : ℂ)) * hI2
  rw [hnum, hbot, div_div_div_cancel_right₀ hscale, scalarSMatrix_def, neg_div]

/-- Nonvanishing of the denominator $\sinh(\theta / 2 + \mathrm{i}\mu)$ for real rapidity
difference $\theta$ and $0 < \mu < \pi$. -/
theorem scalarSMatrix_denom_ne_zero_real {μ : ℝ} (hμ₀ : 0 < μ) (hμπ : μ < Real.pi) (θ : ℝ) :
    Complex.sinh ((θ : ℂ) / 2 + Complex.I * (μ : ℂ)) ≠ 0 := by
  intro h0
  have him := congrArg Complex.im h0
  have heq :
      ((θ : ℂ) / 2 + Complex.I * (μ : ℂ)) = ((θ / 2 : ℝ) : ℂ) + (μ : ℂ) * Complex.I := by
    push_cast
    ring
  rw [heq, Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh] at him
  simp only [Complex.zero_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_mul, mul_one] at him
  have hpos : 0 < Real.cosh (θ / 2) * Real.sin μ :=
    mul_pos (Real.cosh_pos _) (Real.sin_pos_of_pos_of_lt_pi hμ₀ hμπ)
  linarith

/-- Nonvanishing of the numerator $\sinh(\theta / 2 - \mathrm{i}\mu)$ for real rapidity
difference $\theta$ and $0 < \mu < \pi$. -/
theorem scalarSMatrix_numer_ne_zero_real {μ : ℝ} (hμ₀ : 0 < μ) (hμπ : μ < Real.pi) (θ : ℝ) :
    Complex.sinh ((θ : ℂ) / 2 - Complex.I * (μ : ℂ)) ≠ 0 := by
  have h := scalarSMatrix_denom_ne_zero_real hμ₀ hμπ (-θ)
  intro h0
  apply h
  have hneg : ((-(θ : ℝ) : ℝ) : ℂ) / 2 + Complex.I * (μ : ℂ) =
      -((θ : ℂ) / 2 - Complex.I * (μ : ℂ)) := by
    push_cast
    ring
  rw [hneg, Complex.sinh_neg, h0, neg_zero]

/-- Nonvanishing of `scalarSMatrix` for real rapidity $\theta$ and $0 < \mu < \pi$. -/
theorem scalarSMatrix_ne_zero_real {μ : ℝ} (hμ₀ : 0 < μ) (hμπ : μ < Real.pi) (θ : ℝ) :
    scalarSMatrix μ (θ : ℂ) ≠ 0 := by
  rw [scalarSMatrix_def, neg_ne_zero]
  exact div_ne_zero (scalarSMatrix_numer_ne_zero_real hμ₀ hμπ θ)
    (scalarSMatrix_denom_ne_zero_real hμ₀ hμπ θ)

/-- Cotangent-hyperbolic tangent formula for `scalarSMatrix` at real $\theta$ and
$0 < \mu < \pi$. -/
theorem scalarSMatrix_of_cot_real {μ : ℝ} (hμ₀ : 0 < μ) (hμπ : μ < Real.pi) (θ : ℝ) :
    scalarSMatrix μ (θ : ℂ) =
      (1 + Complex.I * (Real.cot μ : ℂ) * Complex.tanh ((θ : ℂ) / 2)) /
        (1 - Complex.I * (Real.cot μ : ℂ) * Complex.tanh ((θ : ℂ) / 2)) := by
  have hsin : Real.sin μ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hμ₀ hμπ).ne'
  have hcosh : Complex.cosh ((θ : ℂ) / 2) ≠ 0 := by
    have hreal : (Real.cosh (θ / 2) : ℂ) = Complex.cosh ((θ : ℂ) / 2) := by
      rw [Complex.ofReal_cosh]
      push_cast
      rfl
    rw [← hreal]
    exact Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
  exact scalarSMatrix_of_cot hsin hcosh

/-- Unitarity $S_\mu(\theta) S_\mu(-\theta) = 1$ away from poles. -/
theorem scalarSMatrix_unitarity {μ : ℝ} {θ : ℂ}
    (h₁ : Complex.sinh (θ / 2 + Complex.I * (μ : ℂ)) ≠ 0)
    (h₂ : Complex.sinh (θ / 2 - Complex.I * (μ : ℂ)) ≠ 0) :
    scalarSMatrix μ θ * scalarSMatrix μ (-θ) = 1 := by
  rw [scalarSMatrix_def, scalarSMatrix_def]
  have ha : -θ / 2 - Complex.I * (μ : ℂ) = -(θ / 2 + Complex.I * (μ : ℂ)) := by ring
  have hb : -θ / 2 + Complex.I * (μ : ℂ) = -(θ / 2 - Complex.I * (μ : ℂ)) := by ring
  rw [ha, hb, Complex.sinh_neg, Complex.sinh_neg, neg_div_neg_eq, neg_mul_neg,
    div_mul_div_comm, mul_comm (Complex.sinh (θ / 2 - Complex.I * (μ : ℂ))),
    div_self (mul_ne_zero h₁ h₂)]

/-- Unconditional unitarity $S_\mu(\theta) S_\mu(-\theta) = 1$ for real $\theta$ and
$0 < \mu < \pi$. -/
theorem scalarSMatrix_unitarity_real {μ : ℝ} (hμ₀ : 0 < μ) (hμπ : μ < Real.pi) (θ : ℝ) :
    scalarSMatrix μ (θ : ℂ) * scalarSMatrix μ (-(θ : ℂ)) = 1 :=
  scalarSMatrix_unitarity (scalarSMatrix_denom_ne_zero_real hμ₀ hμπ θ)
    (scalarSMatrix_numer_ne_zero_real hμ₀ hμπ θ)

theorem scalarSMatrix_inv_real {μ : ℝ} (hμ₀ : 0 < μ) (hμπ : μ < Real.pi) (θ : ℝ) :
    (scalarSMatrix μ (θ : ℂ))⁻¹ = scalarSMatrix μ (-(θ : ℂ)) :=
  inv_eq_of_mul_eq_one_right (scalarSMatrix_unitarity_real hμ₀ hμπ θ)

/-- Unit modulus $\lvert S_\mu(\theta)\rvert = 1$ for real rapidity $\theta$ and
$0 < \mu < \pi$. -/
theorem norm_scalarSMatrix_real {μ : ℝ} (hμ₀ : 0 < μ) (hμπ : μ < Real.pi) (θ : ℝ) :
    ‖scalarSMatrix μ (θ : ℂ)‖ = 1 := by
  have hconj : star (Complex.sinh ((θ : ℂ) / 2 + Complex.I * (μ : ℂ))) =
      Complex.sinh ((θ : ℂ) / 2 - Complex.I * (μ : ℂ)) := by
    simp only [Complex.sinh, Complex.star_def, map_div₀, map_sub, Complex.conj_ofNat,
      ← Complex.exp_conj, map_add, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring_nf
  rw [scalarSMatrix_def, norm_neg, norm_div, ← hconj, norm_star]
  exact div_self (norm_ne_zero_iff.mpr (scalarSMatrix_denom_ne_zero_real hμ₀ hμπ θ))

/-- Free-fermion Luther--Emery point $\mu = \pi / 2$ has unit scattering matrix
$S_{\pi/2}(\theta) = 1$ for all real $\theta$. -/
theorem scalarSMatrix_pi_div_two_real (θ : ℝ) :
    scalarSMatrix (Real.pi / 2) (θ : ℂ) = 1 := by
  have hμ₀ : 0 < Real.pi / 2 := half_pos Real.pi_pos
  have hμπ : Real.pi / 2 < Real.pi := half_lt_self Real.pi_pos
  rw [scalarSMatrix_of_cot_real hμ₀ hμπ θ, Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div]
  simp

/-- Phase parameter $r(\mu) = e^{\mathrm{i}(\pi - 2\mu)}$ appearing in the $q$-Pochhammer
factorization of `scalarSMatrix`. -/
noncomputable def rParam (μ : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((Real.pi - 2 * μ : ℝ) : ℂ))

theorem rParam_def (μ : ℝ) :
    rParam μ = Complex.exp (Complex.I * ((Real.pi - 2 * μ : ℝ) : ℂ)) := by rfl

theorem rParam_ne_zero (μ : ℝ) : rParam μ ≠ 0 :=
  Complex.exp_ne_zero _

theorem norm_rParam (μ : ℝ) : ‖rParam μ‖ = 1 := by
  rw [rParam_def, Complex.norm_exp_I_mul_ofReal]

@[simp]
theorem rParam_pi_div_two : rParam (Real.pi / 2) = 1 := by
  rw [rParam_def]
  have h0 : Complex.I * ((Real.pi - 2 * (Real.pi / 2) : ℝ) : ℂ) = 0 := by
    push_cast
    ring
  rw [h0, Complex.exp_zero]

private lemma sinh_add_eq_rParam_factor (μ : ℝ) (θ : ℂ) :
    Complex.sinh (θ / 2 + Complex.I * (μ : ℂ)) =
      -(Complex.exp (-(θ / 2) - Complex.I * (μ : ℂ)) / 2) *
        (1 + (rParam μ)⁻¹ * Complex.exp θ) := by
  rw [rParam_def, ← Complex.exp_neg, Complex.sinh]
  have hpi : Complex.exp (-(Complex.I * ((Real.pi - 2 * μ : ℝ) : ℂ))) =
      -Complex.exp (2 * Complex.I * (μ : ℂ)) := by
    have hsplit : -(Complex.I * ((Real.pi - 2 * μ : ℝ) : ℂ)) =
        2 * Complex.I * (μ : ℂ) - (Real.pi : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hsplit, Complex.exp_sub_pi_mul_I]
  rw [hpi]
  have hexp_half : Complex.exp θ = Complex.exp (θ / 2) * Complex.exp (θ / 2) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have hexp_two : Complex.exp (2 * Complex.I * (μ : ℂ)) =
      Complex.exp (Complex.I * (μ : ℂ)) * Complex.exp (Complex.I * (μ : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have hexp_plus : Complex.exp (θ / 2 + Complex.I * (μ : ℂ)) =
      Complex.exp (θ / 2) * Complex.exp (Complex.I * (μ : ℂ)) := Complex.exp_add _ _
  have hexp_neg_sum : Complex.exp (-(θ / 2 + Complex.I * (μ : ℂ))) =
      (Complex.exp (θ / 2))⁻¹ * (Complex.exp (Complex.I * (μ : ℂ)))⁻¹ := by
    rw [neg_add, Complex.exp_add, Complex.exp_neg, Complex.exp_neg]
  have hexp_neg_diff : Complex.exp (-(θ / 2) - Complex.I * (μ : ℂ)) =
      (Complex.exp (θ / 2))⁻¹ * (Complex.exp (Complex.I * (μ : ℂ)))⁻¹ := by
    rw [sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, Complex.exp_neg]
  rw [hexp_half, hexp_two, hexp_plus, hexp_neg_sum, hexp_neg_diff]
  field_simp [Complex.exp_ne_zero]
  ring

private lemma sinh_sub_eq_rParam_factor (μ : ℝ) (θ : ℂ) :
    Complex.sinh (θ / 2 - Complex.I * (μ : ℂ)) =
      Complex.exp (-(θ / 2) - Complex.I * (μ : ℂ)) / 2 *
        ((rParam μ)⁻¹ * (1 + rParam μ * Complex.exp θ)) := by
  rw [rParam_def, Complex.sinh]
  have hpi : Complex.exp (Complex.I * ((Real.pi - 2 * μ : ℝ) : ℂ)) =
      -Complex.exp (-2 * Complex.I * (μ : ℂ)) := by
    have hsplit : Complex.I * ((Real.pi - 2 * μ : ℝ) : ℂ) =
        -2 * Complex.I * (μ : ℂ) + (Real.pi : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hsplit, Complex.exp_add_pi_mul_I]
  rw [hpi]
  have hexp_half : Complex.exp θ = Complex.exp (θ / 2) * Complex.exp (θ / 2) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have hexp_two : Complex.exp (-2 * Complex.I * (μ : ℂ)) =
      (Complex.exp (Complex.I * (μ : ℂ)))⁻¹ * (Complex.exp (Complex.I * (μ : ℂ)))⁻¹ := by
    rw [← Complex.exp_neg, ← Complex.exp_add]
    congr 1
    ring
  have hexp_sub_self : Complex.exp (θ / 2 - Complex.I * (μ : ℂ)) =
      Complex.exp (θ / 2) * (Complex.exp (Complex.I * (μ : ℂ)))⁻¹ := by
    rw [sub_eq_add_neg, Complex.exp_add, Complex.exp_neg]
  have hexp_neg_sub : Complex.exp (-(θ / 2 - Complex.I * (μ : ℂ))) =
      (Complex.exp (θ / 2))⁻¹ * Complex.exp (Complex.I * (μ : ℂ)) := by
    rw [neg_sub, sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, mul_comm]
  have hexp_neg_diff : Complex.exp (-(θ / 2) - Complex.I * (μ : ℂ)) =
      (Complex.exp (θ / 2))⁻¹ * (Complex.exp (Complex.I * (μ : ℂ)))⁻¹ := by
    rw [sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, Complex.exp_neg]
  rw [hexp_half, hexp_two, hexp_sub_self, hexp_neg_sub, hexp_neg_diff]
  field_simp [Complex.exp_ne_zero]
  ring

/-- Multiplicative exponential form
$S_\mu(\theta) = r^{-1} \frac{1 + r e^\theta}{1 + r^{-1} e^\theta}$ in terms of $r = r(\mu)$. -/
theorem scalarSMatrix_eq_rParam {μ : ℝ} {θ : ℂ}
    (hden : Complex.sinh (θ / 2 + Complex.I * (μ : ℂ)) ≠ 0) :
    scalarSMatrix μ θ =
      (rParam μ)⁻¹ * (1 + rParam μ * Complex.exp θ) /
        (1 + (rParam μ)⁻¹ * Complex.exp θ) := by
  have hfac : 1 + (rParam μ)⁻¹ * Complex.exp θ ≠ 0 := by
    intro h0
    apply hden
    rw [sinh_add_eq_rParam_factor, h0, mul_zero]
  rw [scalarSMatrix_def, sinh_sub_eq_rParam_factor, sinh_add_eq_rParam_factor]
  field_simp [Complex.exp_ne_zero, hfac]

/-- Multiplicative exponential form of `scalarSMatrix` for real $\theta$ and $0 < \mu < \pi$. -/
theorem scalarSMatrix_eq_rParam_real {μ : ℝ} (hμ₀ : 0 < μ) (hμπ : μ < Real.pi) (θ : ℝ) :
    scalarSMatrix μ (θ : ℂ) =
      (rParam μ)⁻¹ * (1 + rParam μ * Complex.exp (θ : ℂ)) /
        (1 + (rParam μ)⁻¹ * Complex.exp (θ : ℂ)) :=
  scalarSMatrix_eq_rParam (scalarSMatrix_denom_ne_zero_real hμ₀ hμπ θ)

/-- Principal logarithm $\log(r(\mu)) = \mathrm{i}(\pi - 2\mu)$ for $0 < \mu < \pi$. -/
theorem log_rParam {μ : ℝ} (hμ₀ : 0 < μ) (hμπ : μ < Real.pi) :
    Complex.log (rParam μ) = Complex.I * ((Real.pi - 2 * μ : ℝ) : ℂ) := by
  rw [rParam_def]
  apply Complex.log_exp
  · simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, one_mul, zero_add]
    linarith
  · simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, one_mul, zero_add]
    linarith

/-- Direct coupling parameter $r_g = \frac{1 + \mathrm{i} g_0 / 2}{1 - \mathrm{i} g_0 / 2}$. -/
noncomputable def rGParam (g₀ : ℝ) : ℂ :=
  (1 + Complex.I * (g₀ : ℂ) / 2) / (1 - Complex.I * (g₀ : ℂ) / 2)

theorem rGParam_def (g₀ : ℝ) :
    rGParam g₀ = (1 + Complex.I * (g₀ : ℂ) / 2) / (1 - Complex.I * (g₀ : ℂ) / 2) := by rfl

theorem one_add_I_mul_div_two_ne_zero (g₀ : ℝ) :
    1 + Complex.I * (g₀ : ℂ) / 2 ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  simp at hre

theorem one_sub_I_mul_div_two_ne_zero (g₀ : ℝ) :
    1 - Complex.I * (g₀ : ℂ) / 2 ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  simp at hre

theorem rGParam_ne_zero (g₀ : ℝ) : rGParam g₀ ≠ 0 := by
  rw [rGParam_def]
  exact div_ne_zero (one_add_I_mul_div_two_ne_zero g₀) (one_sub_I_mul_div_two_ne_zero g₀)

@[simp]
theorem rGParam_zero : rGParam 0 = 1 := by
  simp [rGParam_def]

/-- Conversion identity $r(\mu(g_0)) = r_g(g_0)^{-1}$ between spectral and coupling
parameterizations. -/
theorem rParam_muOfG0_eq_inv_rGParam (g₀ : ℝ) :
    rParam (muOfG0 g₀) = (rGParam g₀)⁻¹ := by
  rw [rParam_def, muOfG0_def, rGParam_def, inv_div]
  have harg : Real.pi - 2 * (Real.pi / 2 + Real.arctan (g₀ / 2)) =
      -(2 * Real.arctan (g₀ / 2)) := by ring
  rw [harg]
  have hexp : Complex.I * ((-(2 * Real.arctan (g₀ / 2)) : ℝ) : ℂ) =
      (-(Real.arctan (g₀ / 2)) : ℂ) * Complex.I - (Real.arctan (g₀ / 2) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp, Complex.exp_sub, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg,
    Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hcos : Real.cos (Real.arctan (g₀ / 2)) ≠ 0 := (Real.cos_arctan_pos _).ne'
  have hcosC : (Real.cos (Real.arctan (g₀ / 2)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hcos
  have hsin : Real.sin (Real.arctan (g₀ / 2)) = (g₀ / 2) * Real.cos (Real.arctan (g₀ / 2)) := by
    rw [Real.sin_arctan, Real.cos_arctan]
    ring
  rw [hsin, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
  field_simp [hcosC, one_add_I_mul_div_two_ne_zero g₀]
  ring

theorem norm_rGParam (g₀ : ℝ) : ‖rGParam g₀‖ = 1 := by
  have h := congrArg norm (rParam_muOfG0_eq_inv_rGParam g₀)
  rw [norm_rParam, norm_inv] at h
  exact inv_eq_one.mp h.symm

/-- Principal logarithm $\log(r_g(g_0)) = 2\mathrm{i}\arctan(g_0 / 2)$. -/
theorem log_rGParam (g₀ : ℝ) :
    Complex.log (rGParam g₀) = 2 * Complex.I * (Real.arctan (g₀ / 2) : ℂ) := by
  have hr : rGParam g₀ = Complex.exp (2 * Complex.I * (Real.arctan (g₀ / 2) : ℂ)) := by
    have h := congrArg Inv.inv (rParam_muOfG0_eq_inv_rGParam g₀)
    rw [inv_inv, rParam_def, muOfG0_def, ← Complex.exp_neg] at h
    rw [← h]
    congr 1
    push_cast
    ring
  rw [hr]
  apply Complex.log_exp
  · simp only [Complex.mul_im, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, mul_one, zero_add]
    linarith [Real.neg_pi_div_two_lt_arctan (g₀ / 2)]
  · simp only [Complex.mul_im, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, mul_one, zero_add]
    linarith [Real.arctan_lt_pi_div_two (g₀ / 2)]

theorem log_rGParam_eq_neg_log_rParam (g₀ : ℝ) :
    Complex.log (rGParam g₀) = -Complex.log (rParam (muOfG0 g₀)) := by
  rw [log_rGParam, log_rParam (muOfG0_pos g₀) (muOfG0_lt_pi g₀), muOfG0_def]
  push_cast
  ring

/-- Base parameter $q = e^{-p}$ for the $q$-Pochhammer and $q$-gamma solution. -/
noncomputable def qParam (p : ℝ) : ℝ := Real.exp (-p)

theorem qParam_def (p : ℝ) : qParam p = Real.exp (-p) := by rfl

theorem qParam_pos (p : ℝ) : 0 < qParam p := Real.exp_pos _

theorem qParam_ne_zero (p : ℝ) : qParam p ≠ 0 := (qParam_pos p).ne'

@[simp]
theorem qParam_zero : qParam 0 = 1 := by
  simp [qParam_def]

theorem qParam_lt_one_iff (p : ℝ) : qParam p < 1 ↔ 0 < p := by
  rw [qParam_def, Real.exp_lt_one_iff, neg_lt_zero]

theorem norm_ofReal_qParam_lt_one {p : ℝ} (hp : 0 < p) : ‖(qParam p : ℂ)‖ < 1 := by
  rw [Complex.norm_of_nonneg (qParam_pos p).le]
  exact (qParam_lt_one_iff p).mpr hp

theorem real_log_qParam (p : ℝ) : Real.log (qParam p) = -p := by
  rw [qParam_def, Real.log_exp]

theorem log_ofReal_qParam (p : ℝ) : Complex.log (qParam p : ℂ) = -(p : ℂ) := by
  rw [← Complex.ofReal_log (qParam_pos p).le, real_log_qParam, Complex.ofReal_neg]

/-- Spectral $q$-gamma shift parameter $\eta_q = \frac{\log r}{\log q}$. -/
noncomputable def etaQ (μ p : ℝ) : ℂ :=
  Complex.log (rParam μ) / Complex.log (qParam p : ℂ)

theorem etaQ_def (μ p : ℝ) :
    etaQ μ p = Complex.log (rParam μ) / Complex.log (qParam p : ℂ) := by rfl

/-- Rapidity $q$-gamma coordinate $\zeta = \frac{\theta + \mathrm{i}\pi}{\log q}$. -/
noncomputable def zetaQ (p : ℝ) (θ : ℂ) : ℂ :=
  (θ + Complex.I * Real.pi) / Complex.log (qParam p : ℂ)

theorem zetaQ_def (p : ℝ) (θ : ℂ) :
    zetaQ p θ = (θ + Complex.I * Real.pi) / Complex.log (qParam p : ℂ) := by rfl

/-- Coupling $q$-gamma shift parameter $\eta_g = \frac{\log r_g}{\log q}$. -/
noncomputable def etaG (g₀ p : ℝ) : ℂ :=
  Complex.log (rGParam g₀) / Complex.log (qParam p : ℂ)

theorem etaG_def (g₀ p : ℝ) :
    etaG g₀ p = Complex.log (rGParam g₀) / Complex.log (qParam p : ℂ) := by rfl

theorem etaG_eq_neg_etaQ (g₀ p : ℝ) : etaG g₀ p = -etaQ (muOfG0 g₀) p := by
  rw [etaG_def, etaQ_def, log_rGParam_eq_neg_log_rParam, neg_div]

/-- Power identity $q^{\eta_q} = r$ for nonzero rapidity step $p \ne 0$. -/
theorem qParam_cpow_etaQ {μ p : ℝ} (hp : p ≠ 0) :
    (qParam p : ℂ) ^ etaQ μ p = rParam μ := by
  have hq0 : (qParam p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (qParam_ne_zero p)
  have hlog : Complex.log (qParam p : ℂ) ≠ 0 := by
    rw [log_ofReal_qParam]
    exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hp)
  rw [etaQ_def, Complex.cpow_def_of_ne_zero hq0, mul_div_cancel₀ _ hlog,
    Complex.exp_log (rParam_ne_zero μ)]

/-- Power identity $q^{\zeta} = -e^\theta$ for nonzero rapidity step $p \ne 0$. -/
theorem qParam_cpow_zetaQ {p : ℝ} (hp : p ≠ 0) (θ : ℂ) :
    (qParam p : ℂ) ^ zetaQ p θ = -Complex.exp θ := by
  have hq0 : (qParam p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (qParam_ne_zero p)
  have hlog : Complex.log (qParam p : ℂ) ≠ 0 := by
    rw [log_ofReal_qParam]
    exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hp)
  rw [zetaQ_def, Complex.cpow_def_of_ne_zero hq0, mul_div_cancel₀ _ hlog,
    mul_comm Complex.I (Real.pi : ℂ), Complex.exp_add_pi_mul_I]

/-- Power identity $q^{\eta_g} = r_g$ for nonzero rapidity step $p \ne 0$. -/
theorem qParam_cpow_etaG {g₀ p : ℝ} (hp : p ≠ 0) :
    (qParam p : ℂ) ^ etaG g₀ p = rGParam g₀ := by
  have hq0 : (qParam p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (qParam_ne_zero p)
  have hlog : Complex.log (qParam p : ℂ) ≠ 0 := by
    rw [log_ofReal_qParam]
    exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hp)
  rw [etaG_def, Complex.cpow_def_of_ne_zero hq0, mul_div_cancel₀ _ hlog,
    Complex.exp_log (rGParam_ne_zero g₀)]

/-- Infinite $q$-Pochhammer solution $\Phi_p(\theta) = e^{(\log r)\theta / p}
\frac{(-r^{-1} e^\theta; q)_\infty}{(-r e^\theta; q)_\infty}$ to the two-particle scalar
analytic difference equation. -/
noncomputable def phiP (μ p θ : ℝ) : ℂ :=
  Complex.exp (Complex.log (rParam μ) * (θ : ℂ) / (p : ℂ)) *
    (TauCeti.qPochhammerInf (-(rParam μ)⁻¹ * Complex.exp (θ : ℂ)) (qParam p : ℂ) /
      TauCeti.qPochhammerInf (-(rParam μ) * Complex.exp (θ : ℂ)) (qParam p : ℂ))

theorem phiP_def (μ p θ : ℝ) :
    phiP μ p θ =
      Complex.exp (Complex.log (rParam μ) * (θ : ℂ) / (p : ℂ)) *
        (TauCeti.qPochhammerInf (-(rParam μ)⁻¹ * Complex.exp (θ : ℂ)) (qParam p : ℂ) /
          TauCeti.qPochhammerInf (-(rParam μ) * Complex.exp (θ : ℂ)) (qParam p : ℂ)) := by rfl

private lemma rParam_ne_neg_one {μ : ℝ} (hμ₀ : 0 < μ) (hμπ : μ < Real.pi) :
    rParam μ ≠ -1 := by
  intro hr
  have hcos := congrArg Complex.re hr
  rw [rParam_def, mul_comm Complex.I _, Complex.exp_ofReal_mul_I_re] at hcos
  simp only [Complex.neg_re, Complex.one_re] at hcos
  have hpi : Real.cos (Real.pi - 2 * μ) = -Real.cos (2 * μ) := Real.cos_pi_sub _
  rw [hpi, neg_inj] at hcos
  have hlt : 0 < 2 * μ := by linarith
  have hcos_lt : Real.cos (2 * μ) < 1 := by
    by_cases h2 : 2 * μ ≤ Real.pi
    · exact (Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hlt.le, h2⟩ hlt).trans_eq
        Real.cos_zero
    · push Not at h2
      have hsub : 0 < 2 * Real.pi - 2 * μ := by linarith
      have hsub_le : 2 * Real.pi - 2 * μ ≤ Real.pi := by linarith
      rw [← Real.cos_two_pi_sub (2 * μ)]
      exact (Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hsub.le, hsub_le⟩ hsub).trans_eq
        Real.cos_zero
  linarith

private lemma neg_rParam_mul_pos_ne_one {μ : ℝ} (hμ₀ : 0 < μ) (hμπ : μ < Real.pi)
    {c : ℝ} (hc : 0 < c) : -(rParam μ) * (c : ℂ) ≠ 1 := by
  intro h
  have hnorm := congrArg norm h
  rw [Complex.norm_mul, norm_neg, norm_rParam, one_mul, Complex.norm_of_nonneg hc.le,
    norm_one] at hnorm
  rw [hnorm] at h
  simp only [Complex.ofReal_one, mul_one, neg_eq_iff_eq_neg] at h
  exact rParam_ne_neg_one hμ₀ hμπ h

/-- Nonvanishing of the denominator $(-r e^\theta; q)_\infty$ for $0 < \mu < \pi$, $p > 0$,
and $\theta \in \mathbb{R}$. -/
theorem phiP_denom_ne_zero {μ p : ℝ} (hμ₀ : 0 < μ) (hμπ : μ < Real.pi) (hp : 0 < p) (θ : ℝ) :
    TauCeti.qPochhammerInf (-(rParam μ) * Complex.exp (θ : ℂ)) (qParam p : ℂ) ≠ 0 := by
  refine TauCeti.qPochhammerInf_ne_zero (norm_ofReal_qParam_lt_one hp) fun k ↦ ?_
  have hc : 0 < Real.exp θ * qParam p ^ k := mul_pos (Real.exp_pos θ) (pow_pos (qParam_pos p) k)
  have hmul : -(rParam μ) * Complex.exp (θ : ℂ) * (qParam p : ℂ) ^ k =
      -(rParam μ) * ((Real.exp θ * qParam p ^ k : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp]
    push_cast
    ring
  rw [hmul]
  exact neg_rParam_mul_pos_ne_one hμ₀ hμπ hc

/-- Nonvanishing of the numerator $(-r^{-1} e^\theta; q)_\infty$ for $0 < \mu < \pi$, $p > 0$,
and $\theta \in \mathbb{R}$. -/
theorem phiP_numer_ne_zero {μ p : ℝ} (hμ₀ : 0 < μ) (hμπ : μ < Real.pi) (hp : 0 < p) (θ : ℝ) :
    TauCeti.qPochhammerInf (-(rParam μ)⁻¹ * Complex.exp (θ : ℂ)) (qParam p : ℂ) ≠ 0 := by
  refine TauCeti.qPochhammerInf_ne_zero (norm_ofReal_qParam_lt_one hp) fun k ↦ ?_
  have hinv : rParam μ ≠ -1 := rParam_ne_neg_one hμ₀ hμπ
  have hinv' : (rParam μ)⁻¹ ≠ -1 := by
    intro h
    apply hinv
    simpa using congrArg Inv.inv h
  intro h
  have hc : 0 < Real.exp θ * qParam p ^ k := mul_pos (Real.exp_pos θ) (pow_pos (qParam_pos p) k)
  have hmul : -(rParam μ)⁻¹ * Complex.exp (θ : ℂ) * (qParam p : ℂ) ^ k =
      -(rParam μ)⁻¹ * ((Real.exp θ * qParam p ^ k : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp]
    push_cast
    ring
  rw [hmul] at h
  have hnorm := congrArg norm h
  rw [Complex.norm_mul, norm_neg, norm_inv, norm_rParam, inv_one, one_mul,
    Complex.norm_of_nonneg hc.le, norm_one] at hnorm
  rw [hnorm] at h
  simp only [Complex.ofReal_one, mul_one, neg_eq_iff_eq_neg] at h
  exact hinv' h

/-- Nonvanishing of $\Phi_p(\theta)$ for $0 < \mu < \pi$, $p > 0$, and $\theta \in \mathbb{R}$. -/
theorem phiP_ne_zero {μ p : ℝ} (hμ₀ : 0 < μ) (hμπ : μ < Real.pi) (hp : 0 < p) (θ : ℝ) :
    phiP μ p θ ≠ 0 := by
  rw [phiP_def]
  exact mul_ne_zero (Complex.exp_ne_zero _)
    (div_ne_zero (phiP_numer_ne_zero hμ₀ hμπ hp θ) (phiP_denom_ne_zero hμ₀ hμπ hp θ))

/-- Unit modulus $\lvert \Phi_p(\theta)\rvert = 1$ for real rapidity $\theta$,
$0 < \mu < \pi$, and $p > 0$. -/
theorem norm_phiP {μ p : ℝ} (hμ₀ : 0 < μ) (hμπ : μ < Real.pi) (hp : 0 < p) (θ : ℝ) :
    ‖phiP μ p θ‖ = 1 := by
  have hpref : ‖Complex.exp (Complex.log (rParam μ) * (θ : ℂ) / (p : ℂ))‖ = 1 := by
    rw [log_rParam hμ₀ hμπ,
      show Complex.I * ((Real.pi - 2 * μ : ℝ) : ℂ) * (θ : ℂ) / (p : ℂ) =
        Complex.I * (((Real.pi - 2 * μ) * θ / p : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal]
  have hrstar : star (rParam μ) = (rParam μ)⁻¹ := by
    rw [rParam_def, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_neg]
    simp [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofNat]
  have hstar :
      star (TauCeti.qPochhammerInf (-(rParam μ) * Complex.exp (θ : ℂ)) (qParam p : ℂ)) =
        TauCeti.qPochhammerInf (-(rParam μ)⁻¹ * Complex.exp (θ : ℂ)) (qParam p : ℂ) := by
    rw [TauCeti.star_qPochhammerInf (norm_ofReal_qParam_lt_one hp)]
    have h1 : star (-(rParam μ) * Complex.exp (θ : ℂ)) = -(rParam μ)⁻¹ * Complex.exp (θ : ℂ) := by
      rw [star_mul, star_neg, hrstar, ← Complex.ofReal_exp, Complex.star_def, Complex.conj_ofReal,
        mul_comm]
    have h2 : star (qParam p : ℂ) = (qParam p : ℂ) := Complex.conj_ofReal _
    rw [h1, h2]
  rw [phiP_def, norm_mul, hpref, one_mul, norm_div, ← hstar, norm_star]
  exact div_self (norm_ne_zero_iff.mpr (phiP_denom_ne_zero hμ₀ hμπ hp θ))

/-! ### Renormalization-Group Scaling Exponents -/

/-- Scaling dimension $\Delta = \beta_{\mathrm{SG}}^2 / (4\pi)$ of the sine-Gordon vertex
operator. -/
noncomputable def scalingDim (βSG : ℝ) : ℝ :=
  βSG ^ 2 / (4 * Real.pi)

theorem scalingDim_def (βSG : ℝ) : scalingDim βSG = βSG ^ 2 / (4 * Real.pi) := by rfl

theorem scalingDim_nonneg (βSG : ℝ) : 0 ≤ scalingDim βSG := by
  rw [scalingDim_def]
  positivity

@[simp]
theorem scalingDim_zero : scalingDim 0 = 0 := by
  simp [scalingDim_def]

/-- Renormalization-group mass exponent $y_m = 2 - \Delta$. -/
noncomputable def massRGExp (βSG : ℝ) : ℝ :=
  2 - scalingDim βSG

theorem massRGExp_def (βSG : ℝ) : massRGExp βSG = 2 - scalingDim βSG := by rfl

@[simp]
theorem massRGExp_zero : massRGExp 0 = 2 := by
  simp [massRGExp_def]

theorem massRGExp_eq_two_sub (βSG : ℝ) :
    massRGExp βSG = 2 - βSG ^ 2 / (4 * Real.pi) := by
  rw [massRGExp_def, scalingDim_def]

end Papers.arxiv_2610_29998
