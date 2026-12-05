module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Liu, Fabrice Deluzet, Chang Yang, "An
   Asymptotic-Preserving Micro--Macro Scheme for Plasma Simulations in Quasi-Neutral and
   Low-Mach-Number Regimes with Kinetic Upgrades", arXiv:2608.07197,
   https://arxiv.org/abs/2608.07197. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07197.Defs
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Positivity

/-!
# Fully Discrete Staggered AP, AP-post, and IMEX Schemes

Formalization of Sections 3.3 and 4.2 (`paper-arxiv.tex`,
`arXiv:2608.07197`) on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
phase-space Lax--Friedrichs operators and quadrature projection (`\eqref{17:Bis}`,
`\eqref{eq:fully-discrete-micro}`), Proposition `prop_ge_fulldis` and CFL relaxation
(`\eqref{eq:microscopic-CFL}`), `AP ↔ AP-post ↔ IMEX` equivalence and uniform `IsUnit`, and
low-Mach steady equilibrium preservation with `O(Δt / M^2)` IMEX amplification witnesses.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_07197

open KineticTransport NumericalAnalysis Filter Topology
open scoped BigOperators Matrix

/-! ### 1. Concrete Phase-Space Lax--Friedrichs Operators and Quadrature Projection -/

section DiscretePhaseSpace

/-- 1D periodic Lax--Friedrichs physical-space numerical flux on face `i + 1/2` of `ZMod Nx`. -/
noncomputable def lfSpaceFlux {Nx : ℕ} (alphaX : ZMod Nx → ℝ) (v : ℝ) (f : ZMod Nx → ℝ)
    (i : ZMod Nx) : ℝ := v * ((f i + f (i + 1)) / 2) - (alphaX i / 2) * (f (i + 1) - f i)

theorem lfSpaceFlux_def {Nx : ℕ} (alphaX : ZMod Nx → ℝ) (v : ℝ) (f : ZMod Nx → ℝ) :
    lfSpaceFlux alphaX v f = fun i ↦ v * ((f i + f (i + 1)) / 2) - (alphaX i / 2) *
      (f (i + 1) - f i) := funext fun _ ↦ by rw [lfSpaceFlux]

@[simp, grind =] theorem lfSpaceFlux_apply {Nx : ℕ} (alphaX : ZMod Nx → ℝ) (v : ℝ)
    (f : ZMod Nx → ℝ) (i : ZMod Nx) : lfSpaceFlux alphaX v f i =
      v * ((f i + f (i + 1)) / 2) - (alphaX i / 2) * (f (i + 1) - f i) := by rw [lfSpaceFlux]

/-- 1D periodic Lax--Friedrichs physical-space divergence `D_{x,h}^{LF}` on `ZMod Nx`. -/
noncomputable def lfSpaceDiv {Nx : ℕ} (dx : ℝ) (alphaX : ZMod Nx → ℝ) (v : ℝ)
    (f : ZMod Nx → ℝ) (i : ZMod Nx) : ℝ := staggeredDiv1D dx (lfSpaceFlux alphaX v f) i

theorem lfSpaceDiv_def {Nx : ℕ} (dx : ℝ) (alphaX : ZMod Nx → ℝ) (v : ℝ) (f : ZMod Nx → ℝ) :
    lfSpaceDiv dx alphaX v f = staggeredDiv1D dx (lfSpaceFlux alphaX v f) :=
  funext fun _ ↦ by rw [lfSpaceDiv]

@[simp, grind =] theorem lfSpaceDiv_apply {Nx : ℕ} (dx : ℝ) (alphaX : ZMod Nx → ℝ) (v : ℝ)
    (f : ZMod Nx → ℝ) (i : ZMod Nx) :
    lfSpaceDiv dx alphaX v f i = staggeredDiv1D dx (lfSpaceFlux alphaX v f) i := by rw [lfSpaceDiv]

/-- Discrete periodic mass conservation for `lfSpaceDiv`: `∑ i : ZMod Nx, lfSpaceDiv ... i = 0`. -/
theorem sum_lfSpaceDiv_eq_zero {Nx : ℕ} [NeZero Nx] (dx : ℝ) (alphaX : ZMod Nx → ℝ) (v : ℝ)
    (f : ZMod Nx → ℝ) : ∑ i : ZMod Nx, lfSpaceDiv dx alphaX v f i = 0 :=
  sum_staggeredDiv_eq_zero dx (lfSpaceFlux alphaX v f)

/-- Stability bound for `lfSpaceDiv` under discrete spatial Lipschitz continuity. -/
theorem abs_lfSpaceDiv_le {Nx : ℕ} {dx v Lf alphaMax : ℝ} (hdx : 0 < dx) {alphaX f : ZMod Nx → ℝ}
    (halpha : ∀ p, |alphaX p| ≤ alphaMax) (hf : ∀ p, |f (p + 1) - f p| ≤ Lf * dx) (i : ZMod Nx) :
    |lfSpaceDiv dx alphaX v f i| ≤ (|v| + alphaMax) * Lf := by
  have hid : lfSpaceDiv dx alphaX v f i = (((v - alphaX i) / 2) * (f (i + 1) - f i) +
      ((v + alphaX (i - 1)) / 2) * (f i - f (i - 1))) / dx := by
    simp only [lfSpaceDiv_apply, staggeredDiv1D_apply, lfSpaceFlux_apply, sub_add_cancel]; ring
  have hc1 : |(v - alphaX i) / 2| ≤ (|v| + alphaMax) / 2 := by
    rw [abs_div, abs_two]; gcongr; exact (abs_sub _ _).trans (add_le_add le_rfl (halpha i))
  have hc2 : |(v + alphaX (i - 1)) / 2| ≤ (|v| + alphaMax) / 2 := by
    rw [abs_div, abs_two]; gcongr; exact (abs_add_le _ _).trans (add_le_add le_rfl (halpha _))
  have h2 : |f i - f (i - 1)| ≤ Lf * dx := by simpa only [sub_add_cancel] using hf (i - 1)
  have hnn : 0 ≤ (|v| + alphaMax) / 2 := by have := (abs_nonneg _).trans (halpha i); positivity
  rw [hid, abs_div, abs_of_pos hdx, div_le_iff₀ hdx]; refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]; exact (add_le_add (mul_le_mul hc1 (hf i) (abs_nonneg _) hnn)
    (mul_le_mul hc2 h2 (abs_nonneg _) hnn)).trans_eq (by ring)

/-- Concrete trapezoidal quadrature Maxwellian projection `Π_{M,h}` on `Fin (Nv + 2)`. -/
noncomputable def discProj1D {Nv : ℕ} (dv vMin M T0 n u : ℝ) (mDisc f : Fin (Nv + 2) → ℝ)
    (j : Fin (Nv + 2)) : ℝ := (1 / n) * (trapQuad dv f + ((velNode vMin dv j - M * u) / T0) *
  trapQuad dv (fun r ↦ (velNode vMin dv r - M * u) * f r)) * mDisc j

theorem discProj1D_def {Nv : ℕ} (dv vMin M T0 n u : ℝ) (mDisc f : Fin (Nv + 2) → ℝ) :
    discProj1D dv vMin M T0 n u mDisc f = fun j ↦ (1 / n) * (trapQuad dv f + ((velNode vMin dv j -
      M * u) / T0) * trapQuad dv (fun r ↦ (velNode vMin dv r - M * u) * f r)) * mDisc j :=
  funext fun _ ↦ by rw [discProj1D]

@[simp, grind =] theorem discProj1D_apply {Nv : ℕ} (dv vMin M T0 n u : ℝ)
    (mDisc f : Fin (Nv + 2) → ℝ) (j : Fin (Nv + 2)) : discProj1D dv vMin M T0 n u mDisc f j =
      (1 / n) * (trapQuad dv f + ((velNode vMin dv j - M * u) / T0) *
        trapQuad dv (fun r ↦ (velNode vMin dv r - M * u) * f r)) * mDisc j := by rw [discProj1D]

/-- Concrete microscopic complement projection `(I - Π_{M,h}) f` on `Fin (Nv + 2)`. -/
noncomputable def discProjPerp1D {Nv : ℕ} (dv vMin M T0 n u : ℝ) (mDisc f : Fin (Nv + 2) → ℝ)
    (j : Fin (Nv + 2)) : ℝ := f j - discProj1D dv vMin M T0 n u mDisc f j

theorem discProjPerp1D_def {Nv : ℕ} (dv vMin M T0 n u : ℝ) (mDisc f : Fin (Nv + 2) → ℝ) :
    discProjPerp1D dv vMin M T0 n u mDisc f = fun j ↦ f j - discProj1D dv vMin M T0 n u mDisc f j :=
  funext fun _ ↦ by rw [discProjPerp1D]

@[simp, grind =] theorem discProjPerp1D_apply {Nv : ℕ} (dv vMin M T0 n u : ℝ)
    (mDisc f : Fin (Nv + 2) → ℝ) (j : Fin (Nv + 2)) : discProjPerp1D dv vMin M T0 n u mDisc f j =
      f j - discProj1D dv vMin M T0 n u mDisc f j := by rw [discProjPerp1D]

/-- Expanded raw-moment formula for `discProjPerp1D`, matching `\eqref{17:Bis}`. -/
theorem discProjPerp1D_eq_expanded {Nv : ℕ} (dv vMin M T0 n u : ℝ) (mDisc f : Fin (Nv + 2) → ℝ)
    (j : Fin (Nv + 2)) : discProjPerp1D dv vMin M T0 n u mDisc f j = f j + (mDisc j / n) *
      (M * u * ((velNode vMin dv j - M * u) / T0) - 1) * trapQuad dv f - ((velNode vMin dv j -
      M * u) / (n * T0)) * trapQuad dv (fun r ↦ velNode vMin dv r * f r) * mDisc j := by
  have hfun : (fun r ↦ (velNode vMin dv r - M * u) * f r) = (fun r ↦ velNode vMin dv r * f r) -
      (M * u) • f := funext fun r ↦ by simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [discProjPerp1D_apply, discProj1D_apply, hfun, trapQuad_sub, trapQuad_smul]
  simp only [div_eq_mul_inv, mul_inv]; ring

/-- Complete fully discrete microscopic scheme update `\eqref{eq:fully-discrete-micro}`. -/
noncomputable def fullyDiscreteMicroSchemeStep {Nx Nv : ℕ} (M dt dx dv vMin kappa T0 alphaV : ℝ)
    (alphaX nuEE E fLeft fRight nK uK : ZMod Nx → ℝ) (mK gK : ZMod Nx → Fin (Nv + 2) → ℝ)
    (i : ZMod Nx) (j : Fin (Nv + 2)) : ℝ := fullyDiscreteMicroStep M dt dv kappa alphaV nuEE E
  fLeft fRight (fun p r ↦ discProjPerp1D dv vMin M T0 (nK p) (uK p) (mK p)
    (fun q ↦ lfSpaceDiv dx alphaX (velNode vMin dv q) (fun s ↦ gK s q + mK s q) p) r) gK i j

theorem fullyDiscreteMicroSchemeStep_def {Nx Nv : ℕ} (M dt dx dv vMin kappa T0 alphaV : ℝ)
    (alphaX nuEE E fLeft fRight nK uK : ZMod Nx → ℝ) (mK gK : ZMod Nx → Fin (Nv + 2) → ℝ)
    (i : ZMod Nx) : fullyDiscreteMicroSchemeStep M dt dx dv vMin kappa T0 alphaV alphaX nuEE E
      fLeft fRight nK uK mK gK i = fun j ↦ fullyDiscreteMicroStep M dt dv kappa alphaV nuEE E fLeft
        fRight (fun p r ↦ discProjPerp1D dv vMin M T0 (nK p) (uK p) (mK p) (fun q ↦ lfSpaceDiv dx
          alphaX (velNode vMin dv q) (fun s ↦ gK s q + mK s q) p) r) gK i j :=
  funext fun _ ↦ by rw [fullyDiscreteMicroSchemeStep]

@[simp, grind =] theorem fullyDiscreteMicroSchemeStep_apply {Nx Nv : ℕ}
    (M dt dx dv vMin kappa T0 alphaV : ℝ) (alphaX nuEE E fLeft fRight nK uK : ZMod Nx → ℝ)
    (mK gK : ZMod Nx → Fin (Nv + 2) → ℝ) (i : ZMod Nx) (j : Fin (Nv + 2)) :
    fullyDiscreteMicroSchemeStep M dt dx dv vMin kappa T0 alphaV alphaX nuEE E fLeft fRight
      nK uK mK gK i j = fullyDiscreteMicroStep M dt dv kappa alphaV nuEE E fLeft fRight (fun p r ↦
        discProjPerp1D dv vMin M T0 (nK p) (uK p) (mK p) (fun q ↦ lfSpaceDiv dx alphaX
          (velNode vMin dv q) (fun s ↦ gK s q + mK s q) p) r) gK i j := by
  rw [fullyDiscreteMicroSchemeStep]

/-- Exact discrete zeroth-moment identity for `discProjPerp1D`. -/
theorem trapQuad_discProjPerp1D_eq {Nv : ℕ} (dv vMin M : ℝ) {T0 n : ℝ} (hT0 : T0 ≠ 0) (hn : n ≠ 0)
    (u : ℝ) (mDisc φ : Fin (Nv + 2) → ℝ) : trapQuad dv (discProjPerp1D dv vMin M T0 n u mDisc φ) =
      ((n - trapQuad dv mDisc) / n) * trapQuad dv φ -
        (trapQuad dv (fun r ↦ (velNode vMin dv r - M * u) * mDisc r) / (n * T0)) *
          trapQuad dv (fun r ↦ (velNode vMin dv r - M * u) * φ r) := by
  have hfun : discProjPerp1D dv vMin M T0 n u mDisc φ = φ - ((1 / n) * trapQuad dv φ) • mDisc -
      ((1 / n) * (1 / T0) * trapQuad dv (fun r ↦ (velNode vMin dv r - M * u) * φ r)) •
        (fun j ↦ (velNode vMin dv j - M * u) * mDisc j) := funext fun j ↦ by
    simp only [discProjPerp1D_apply, discProj1D_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hfun, trapQuad_sub, trapQuad_sub, trapQuad_smul, trapQuad_smul]; field_simp [hn, hT0]

/-- Exact discrete centered first-moment identity for `discProjPerp1D`. -/
theorem trapQuad_sub_mul_discProjPerp1D_eq {Nv : ℕ} (dv vMin M : ℝ) {T0 n : ℝ} (hT0 : T0 ≠ 0)
    (hn : n ≠ 0) (u : ℝ) (mDisc φ : Fin (Nv + 2) → ℝ) :
    trapQuad dv (fun j ↦ (velNode vMin dv j - M * u) * discProjPerp1D dv vMin M T0 n u mDisc φ j) =
      -(trapQuad dv (fun r ↦ (velNode vMin dv r - M * u) * mDisc r) / n) * trapQuad dv φ +
        ((n * T0 - trapQuad dv (fun r ↦ (velNode vMin dv r - M * u) ^ 2 * mDisc r)) / (n * T0)) *
          trapQuad dv (fun r ↦ (velNode vMin dv r - M * u) * φ r) := by
  have hfun : (fun j ↦ (velNode vMin dv j - M * u) * discProjPerp1D dv vMin M T0 n u mDisc φ j) =
      (fun j ↦ (velNode vMin dv j - M * u) * φ j) - ((1 / n) * trapQuad dv φ) •
        (fun j ↦ (velNode vMin dv j - M * u) * mDisc j) - ((1 / n) * (1 / T0) *
          trapQuad dv (fun r ↦ (velNode vMin dv r - M * u) * φ r)) •
            (fun j ↦ (velNode vMin dv j - M * u) ^ 2 * mDisc j) := funext fun j ↦ by
    simp only [discProjPerp1D_apply, discProj1D_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hfun, trapQuad_sub, trapQuad_sub, trapQuad_smul, trapQuad_smul]; field_simp [hn, hT0]; ring

/-- Moment-controlled zeroth-moment bound for `discProjPerp1D`. -/
theorem abs_trapQuad_discProjPerp1D_le {Nv : ℕ} (dv vMin M : ℝ) {T0 n : ℝ} (hT0 : T0 ≠ 0)
    (hn : n ≠ 0) (u : ℝ) (mDisc φ : Fin (Nv + 2) → ℝ) :
    |trapQuad dv (discProjPerp1D dv vMin M T0 n u mDisc φ)| ≤
      (|trapQuad dv mDisc - n| / |n|) * |trapQuad dv φ| +
      (|trapQuad dv (fun r ↦ (velNode vMin dv r - M * u) * mDisc r)| / (|n| * |T0|)) *
        |trapQuad dv (fun r ↦ (velNode vMin dv r - M * u) * φ r)| := by
  rw [trapQuad_discProjPerp1D_eq dv vMin M hT0 hn]; refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_div, abs_div, abs_mul, abs_sub_comm n]

/-- Moment-controlled centered first-moment bound for `discProjPerp1D`. -/
theorem abs_trapQuad_sub_mul_discProjPerp1D_le {Nv : ℕ} (dv vMin M : ℝ) {T0 n : ℝ}
    (hT0 : T0 ≠ 0) (hn : n ≠ 0) (u : ℝ) (mDisc φ : Fin (Nv + 2) → ℝ) :
    |trapQuad dv (fun j ↦ (velNode vMin dv j - M * u) * discProjPerp1D dv vMin M T0 n u mDisc
      φ j)| ≤
      (|trapQuad dv (fun r ↦ (velNode vMin dv r - M * u) * mDisc r)| / |n|) * |trapQuad dv φ| +
      (|trapQuad dv (fun r ↦ (velNode vMin dv r - M * u) ^ 2 * mDisc r) - n * T0| /
        (|n| * |T0|)) * |trapQuad dv (fun r ↦ (velNode vMin dv r - M * u) * φ r)| := by
  rw [trapQuad_sub_mul_discProjPerp1D_eq dv vMin M hT0 hn]; refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_neg, abs_mul, abs_div, abs_div, abs_mul, abs_sub_comm (n * T0)]

/-- Moment-controlled raw first-moment bound for `discProjPerp1D`. -/
theorem abs_trapQuad_vel_mul_discProjPerp1D_le {Nv : ℕ} (dv vMin M : ℝ) {T0 n : ℝ}
    (hT0 : T0 ≠ 0) (hn : n ≠ 0) (u : ℝ) (mDisc φ : Fin (Nv + 2) → ℝ) :
    |trapQuad dv (fun j ↦ velNode vMin dv j * discProjPerp1D dv vMin M T0 n u mDisc φ j)| ≤
      ((|trapQuad dv (fun r ↦ (velNode vMin dv r - M * u) * mDisc r)| +
        |M * u| * |trapQuad dv mDisc - n|) / |n|) * |trapQuad dv φ| +
      ((|trapQuad dv (fun r ↦ (velNode vMin dv r - M * u) ^ 2 * mDisc r) - n * T0| +
        |M * u| * |trapQuad dv (fun r ↦ (velNode vMin dv r - M * u) * mDisc r)|) / (|n| * |T0|)) *
        |trapQuad dv (fun r ↦ (velNode vMin dv r - M * u) * φ r)| := by
  have hsplit : (fun j ↦ velNode vMin dv j * discProjPerp1D dv vMin M T0 n u mDisc φ j) =
      (fun j ↦ (velNode vMin dv j - M * u) * discProjPerp1D dv vMin M T0 n u mDisc φ j) +
        (M * u) • discProjPerp1D dv vMin M T0 n u mDisc φ := funext fun j ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hsplit, trapQuad_add, trapQuad_smul]; refine (abs_add_le _ _).trans ?_; rw [abs_mul]
  exact (add_le_add (abs_trapQuad_sub_mul_discProjPerp1D_le dv vMin M hT0 hn u mDisc φ)
    (mul_le_mul_of_nonneg_left (abs_trapQuad_discProjPerp1D_le dv vMin M hT0 hn u mDisc φ)
      (abs_nonneg _))).trans_eq (by ring)

private lemma linf_moment_combine {Nv : ℕ} {dv vMin M u Bφ vMax c0 c1 : ℝ} (hdv : 0 ≤ dv)
    (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) {φ : Fin (Nv + 2) → ℝ} (hφ : ∀ j, |φ j| ≤ Bφ)
    (hv : ∀ j : Fin (Nv + 2), |velNode vMin dv j| ≤ vMax) :
    c0 * |trapQuad dv φ| + c1 * |trapQuad dv (fun r ↦ (velNode vMin dv r - M * u) * φ r)| ≤
      ((Nv + 1 : ℝ) * dv) * Bφ * (c0 + (vMax + |M * u|) * c1) :=
  have hsub : |trapQuad dv (fun r ↦ (velNode vMin dv r - M * u) * φ r)| ≤
      ((Nv + 1 : ℝ) * dv) * ((vMax + |M * u|) * Bφ) := abs_trapQuad_le hdv fun r ↦ by
    rw [abs_mul]; exact mul_le_mul ((abs_sub _ _).trans (add_le_add (hv r) le_rfl)) (hφ r)
      (abs_nonneg _) (add_nonneg ((abs_nonneg _).trans (hv r)) (abs_nonneg _))
  (add_le_add (mul_le_mul_of_nonneg_left (abs_trapQuad_le hdv hφ) hc0)
    (mul_le_mul_of_nonneg_left hsub hc1)).trans_eq (by ring)

/-- `L^∞` discrete zeroth-moment orthogonality bound for `discProjPerp1D`. -/
theorem abs_trapQuad_discProjPerp1D_linf_le {Nv : ℕ} {dv vMin M T0 n Bφ vMax : ℝ}
    (hdv : 0 ≤ dv) (hT0 : T0 ≠ 0) (hn : n ≠ 0) (u : ℝ) {mDisc φ : Fin (Nv + 2) → ℝ}
    (hφ : ∀ j, |φ j| ≤ Bφ) (hv : ∀ j : Fin (Nv + 2), |velNode vMin dv j| ≤ vMax) :
    |trapQuad dv (discProjPerp1D dv vMin M T0 n u mDisc φ)| ≤ ((Nv + 1 : ℝ) * dv) * Bφ *
      (|trapQuad dv mDisc - n| / |n| + (vMax + |M * u|) *
        |trapQuad dv (fun r ↦ (velNode vMin dv r - M * u) * mDisc r)| / (|n| * |T0|)) :=
  (abs_trapQuad_discProjPerp1D_le dv vMin M hT0 hn u mDisc φ).trans
    ((linf_moment_combine hdv (by positivity) (by positivity) hφ hv).trans_eq (by ring))

/-- `L^∞` discrete first-moment orthogonality bound for `discProjPerp1D`. -/
theorem abs_trapQuad_vel_mul_discProjPerp1D_linf_le {Nv : ℕ} {dv vMin M T0 n Bφ vMax : ℝ}
    (hdv : 0 ≤ dv) (hT0 : T0 ≠ 0) (hn : n ≠ 0) (u : ℝ) {mDisc φ : Fin (Nv + 2) → ℝ}
    (hφ : ∀ j, |φ j| ≤ Bφ) (hv : ∀ j : Fin (Nv + 2), |velNode vMin dv j| ≤ vMax) :
    |trapQuad dv (fun j ↦ velNode vMin dv j * discProjPerp1D dv vMin M T0 n u mDisc φ j)| ≤
      ((Nv + 1 : ℝ) * dv) * Bφ *
        ((|trapQuad dv (fun r ↦ (velNode vMin dv r - M * u) * mDisc r)| +
          |M * u| * |trapQuad dv mDisc - n|) / |n| + (vMax + |M * u|) *
          (|trapQuad dv (fun r ↦ (velNode vMin dv r - M * u) ^ 2 * mDisc r) - n * T0| +
            |M * u| * |trapQuad dv (fun r ↦ (velNode vMin dv r - M * u) * mDisc r)|) /
            (|n| * |T0|)) :=
  (abs_trapQuad_vel_mul_discProjPerp1D_le dv vMin M hT0 hn u mDisc φ).trans
    ((linf_moment_combine hdv (by positivity) (by positivity) hφ hv).trans_eq (by ring))

end DiscretePhaseSpace

/-! ### 2. Asymptotic Orthogonality (`prop_ge_fulldis`) and Microscopic CFL -/

section MicroOrthogonality

private lemma abs_lfVelFlux_zero_le {Nv : ℕ} {E alpha dv epsV Cb Lv : ℝ} {g : Fin (Nv + 2) → ℝ}
    (hg0 : |g 0| ≤ Cb * epsV) (hgdiff : |g (0 : Fin (Nv + 1)).succ - g 0| ≤ Lv * dv) :
    |lfVelFlux E alpha g 0| ≤ |E| * Cb * epsV + ((|E| + |alpha|) / 2) * Lv * dv := by
  rw [show lfVelFlux E alpha g 0 = E * g 0 + ((E - alpha) / 2) * (g (0 : Fin (Nv + 1)).succ - g 0)
    from by rw [lfVelFlux_apply]; change E * ((g 0 + g (0 : Fin (Nv + 1)).succ) / 2) -
      (alpha / 2) * (g (0 : Fin (Nv + 1)).succ - g 0) = _; ring]
  refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul, abs_div, abs_two]
  have h2 := mul_le_mul (div_le_div_of_nonneg_right (abs_sub E alpha) two_pos.le) hgdiff
    (abs_nonneg _) (by positivity)
  linarith [show |E| * |g 0| ≤ |E| * (Cb * epsV) from by gcongr]

private lemma abs_lfVelFlux_last_le {Nv : ℕ} {E alpha dv epsV Cb Lv : ℝ} {g : Fin (Nv + 2) → ℝ}
    (hglast : |g (Fin.last (Nv + 1))| ≤ Cb * epsV)
    (hgdiff : |g (Fin.last (Nv + 1)) - g (Fin.last Nv).castSucc| ≤ Lv * dv) :
    |lfVelFlux E alpha g (Fin.last Nv)| ≤ |E| * Cb * epsV + ((|E| + |alpha|) / 2) * Lv * dv := by
  rw [show lfVelFlux E alpha g (Fin.last Nv) = E * g (Fin.last (Nv + 1)) - ((E + alpha) / 2) *
      (g (Fin.last (Nv + 1)) - g (Fin.last Nv).castSucc) from by
    rw [lfVelFlux_apply]; change E * ((g (Fin.last Nv).castSucc + g (Fin.last (Nv + 1))) / 2) -
      (alpha / 2) * (g (Fin.last (Nv + 1)) - g (Fin.last Nv).castSucc) = _; ring]
  refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_mul, abs_div, abs_two]
  have h2 := mul_le_mul (div_le_div_of_nonneg_right (abs_add_le E alpha) two_pos.le) hgdiff
    (abs_nonneg _) (by positivity)
  linarith [show |E| * |g (Fin.last (Nv + 1))| ≤ |E| * (Cb * epsV) from by gcongr]

/-- Zeroth-moment bound for `lfVelDiv` derived from `NumericalAnalysis.trapQuad_lfVelDiv`. -/
theorem abs_trapQuad_lfVelDiv_le {Nv : ℕ} {dv E alpha fLeft fRight epsV Cb Lv : ℝ} (hdv : 0 < dv)
    {g : Fin (Nv + 2) → ℝ} (hfL : |fLeft| ≤ Cb * (dv + epsV)) (hfR : |fRight| ≤ Cb * (dv + epsV))
    (hg0 : |g 0| ≤ Cb * epsV) (hglast : |g (Fin.last (Nv + 1))| ≤ Cb * epsV)
    (hd0 : |g (0 : Fin (Nv + 1)).succ - g 0| ≤ Lv * dv)
    (hdlast : |g (Fin.last (Nv + 1)) - g (Fin.last Nv).castSucc| ≤ Lv * dv) :
    |trapQuad dv (lfVelDiv dv E alpha fLeft fRight g)| ≤
      (Cb + ((|E| + |alpha|) / 2) * Lv) * dv + (Cb + |E| * Cb) * epsV := by
  rw [trapQuad_lfVelDiv hdv.ne']
  have hF0 := abs_lfVelFlux_zero_le (E := E) (alpha := alpha) hg0 hd0
  have hFl := abs_lfVelFlux_last_le (E := E) (alpha := alpha) hglast hdlast
  refine (abs_sub _ _).trans ?_; rw [abs_div, abs_two, abs_div, abs_two]
  linarith [(abs_add_le fRight _).trans (add_le_add hfR hFl),
    (abs_add_le _ fLeft).trans (add_le_add hF0 hfL)]

/-- First-moment bound for `lfVelDiv` derived from `NumericalAnalysis.trapQuad_vel_mul_lfVelDiv`. -/
theorem abs_trapQuad_vel_mul_lfVelDiv_le {Nv : ℕ} {dv vMin E alpha fLeft fRight epsV Cb Lv
    vMax : ℝ} (hdv : 0 < dv) {g : Fin (Nv + 2) → ℝ} (hfL : |fLeft| ≤ Cb * (dv + epsV))
    (hfR : |fRight| ≤ Cb * (dv + epsV)) (hg0 : |g 0| ≤ Cb * epsV)
    (hglast : |g (Fin.last (Nv + 1))| ≤ Cb * epsV)
    (hd0 : |g (0 : Fin (Nv + 1)).succ - g 0| ≤ Lv * dv)
    (hdlast : |g (Fin.last (Nv + 1)) - g (Fin.last Nv).castSucc| ≤ Lv * dv)
    (hv : ∀ j : Fin (Nv + 2), |velNode vMin dv j| ≤ vMax) :
    |trapQuad dv (fun j ↦ velNode vMin dv j * lfVelDiv dv E alpha fLeft fRight g j)| ≤
      |E| * |trapQuad dv g| + ((|alpha| / 2) * |g (Fin.last (Nv + 1)) - g 0| +
        vMax * (Cb + ((|E| + |alpha|) / 2) * Lv)) * dv + vMax * (Cb + |E| * Cb) * epsV := by
  rw [trapQuad_vel_mul_lfVelDiv hdv.ne']
  have hF0 := abs_lfVelFlux_zero_le (E := E) (alpha := alpha) hg0 hd0
  have hFl := abs_lfVelFlux_last_le (E := E) (alpha := alpha) hglast hdlast
  have hv0 : |vMin| ≤ vMax := by simpa only [velNode_zero] using hv 0
  have hvl := hv (Fin.last (Nv + 1)); have hvMax_nn : 0 ≤ vMax := (abs_nonneg _).trans hv0
  have hhalf : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_pos (by norm_num)
  have h1 := (abs_add_le fRight (lfVelFlux E alpha g (Fin.last Nv))).trans (add_le_add hfR hFl)
  have h2 := (abs_add_le fLeft (lfVelFlux E alpha g 0)).trans (add_le_add hfL hF0)
  have htri : |-E * trapQuad dv g + (alpha / 2) * dv * (g (Fin.last (Nv + 1)) - g 0) +
      (1 / 2) * velNode vMin dv (Fin.last (Nv + 1)) * (fRight + lfVelFlux E alpha g (Fin.last Nv)) -
      (1 / 2) * vMin * (fLeft + lfVelFlux E alpha g 0)| ≤ |E| * |trapQuad dv g| +
      (|alpha| / 2) * dv * |g (Fin.last (Nv + 1)) - g 0| + (1 / 2) * vMax * (Cb * (dv + epsV) +
      (|E| * Cb * epsV + ((|E| + |alpha|) / 2) * Lv * dv)) + (1 / 2) * vMax * (Cb * (dv + epsV) +
      (|E| * Cb * epsV + ((|E| + |alpha|) / 2) * Lv * dv)) := by
    refine ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)).trans ?_
    simp only [abs_mul, abs_neg, abs_div, abs_two, abs_of_pos hdv, hhalf]; gcongr
  linarith

private lemma velSpan_le_two_mul_vMax {Nv : ℕ} {vMin dv vMax : ℝ}
    (hv : ∀ j : Fin (Nv + 2), |velNode vMin dv j| ≤ vMax) : (Nv + 1 : ℝ) * dv ≤ 2 * vMax := by
  have h0 : |vMin| ≤ vMax := by simpa only [velNode_zero] using hv 0
  have hl : |vMin + (Nv + 1 : ℝ) * dv| ≤ vMax := by
    simpa only [velNode_apply, Fin.val_last, Nat.cast_add, Nat.cast_one] using hv (Fin.last _)
  linarith [(abs_le.mp h0).1, (abs_le.mp h0).2, (abs_le.mp hl).1, (abs_le.mp hl).2]

private lemma microStep_coeff_bounds {kappa dt M nuMin nuVal : ℝ} (hM : M ≠ 0) (hkappa : 0 < kappa)
    (hdt : 0 < dt) (hnuMin : 0 < nuMin) (hnu : nuMin ≤ nuVal) :
    |(kappa / dt) / (kappa / dt + nuVal)| ≤ (kappa / dt) / (kappa / dt + nuMin) ∧
      |(kappa / M) / (kappa / dt + nuVal)| ≤ (kappa / |M|) / (kappa / dt + nuMin) := by
  have hden1 : 0 < kappa / dt + nuMin := add_pos (div_pos hkappa hdt) hnuMin
  have hden : 0 < kappa / dt + nuVal := lt_of_lt_of_le hden1 (add_le_add le_rfl hnu)
  refine ⟨(abs_of_pos (div_pos (div_pos hkappa hdt) hden)).symm ▸
      div_le_div_of_nonneg_left (div_pos hkappa hdt).le hden1 (add_le_add le_rfl hnu), ?_⟩
  rw [abs_div, abs_div, abs_of_pos hkappa, abs_of_pos hden]
  exact div_le_div_of_nonneg_left (div_nonneg hkappa.le (abs_pos.mpr hM).le) hden1
    (add_le_add le_rfl hnu)

private lemma nonneg_of_abs_le_mul_pos {a b : ℝ} (hb : 0 < b) {x : ℝ} (hx : |x| ≤ a * b) : 0 ≤ a :=
  by by_contra ha; push Not at ha; linarith [abs_nonneg x, mul_neg_of_neg_of_pos ha hb]

private lemma microStep_lincomb_le {c1 c2 theta cK Qg Qv Qp Bv Bp : ℝ} (hc1 : |c1| ≤ theta)
    (hc2 : |c2| ≤ cK) (hcK : 0 ≤ cK) (hQv : |Qv| ≤ Bv) (hQp : |Qp| ≤ Bp) :
    |c1 * Qg - c2 * Qv - c2 * Qp| ≤ theta * |Qg| + cK * Bv + cK * Bp :=
  have htri : |c1 * Qg - c2 * Qv - c2 * Qp| ≤ |c1| * |Qg| + |c2| * |Qv| + |c2| * |Qp| :=
    ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans_eq
      (by rw [abs_mul, abs_mul, abs_mul])
  by linarith [mul_le_mul_of_nonneg_right hc1 (abs_nonneg Qg),
    mul_le_mul hc2 hQv (abs_nonneg Qv) hcK, mul_le_mul hc2 hQp (abs_nonneg Qp) hcK]

private lemma lfSpaceDiv_vel_bound {Nx Nv : ℕ} {dx vMin dv vMax alphaXMax Lx : ℝ} (hdx : 0 < dx)
    {alphaX : ZMod Nx → ℝ} {mK gK : ZMod Nx → Fin (Nv + 2) → ℝ}
    (halpha : ∀ p, |alphaX p| ≤ alphaXMax) (hv : ∀ j : Fin (Nv + 2), |velNode vMin dv j| ≤ vMax)
    (hLip : ∀ p r, |(gK (p + 1) r + mK (p + 1) r) - (gK p r + mK p r)| ≤ Lx * dx)
    (i : ZMod Nx) (r : Fin (Nv + 2)) :
    |lfSpaceDiv dx alphaX (velNode vMin dv r) (fun s ↦ gK s r + mK s r) i| ≤
      (vMax + alphaXMax) * Lx :=
  (abs_lfSpaceDiv_le hdx halpha (fun p ↦ hLip p r) i).trans (mul_le_mul_of_nonneg_right
    (add_le_add (hv r) le_rfl) (nonneg_of_abs_le_mul_pos hdx (hLip i r)))

private lemma perp_uniform_scale_le {Nv : ℕ} {dv vMin M T0 n u nMin uMax vMax alphaXMax Lx E C d :
    ℝ} (hT0 : 0 < T0) (hnMin : 0 < nMin) (hn : nMin ≤ n) (hu : |u| ≤ uMax)
    (hv : ∀ j : Fin (Nv + 2), |velNode vMin dv j| ≤ vMax) (ha : 0 ≤ alphaXMax) (hLx : 0 ≤ Lx)
    (hC : 0 ≤ C) (hd : 0 ≤ d) (hE : 0 ≤ E) (hEC : E ≤ C * d) :
    ((Nv + 1 : ℝ) * dv) * ((vMax + alphaXMax) * Lx) *
        (E / |n| + (vMax + |M * u|) * E / (|n| * |T0|)) ≤ 2 * vMax * ((vMax + alphaXMax) * Lx) *
      (C / nMin + (vMax + |M| * uMax) * C / (nMin * T0)) * d := by
  have hvM := (abs_nonneg _).trans (hv 0); have huM := (abs_nonneg _).trans hu
  have hni : 0 < n := lt_of_lt_of_le hnMin hn; have hmu : |M * u| ≤ |M| * uMax := by
    rw [abs_mul]; gcongr
  have h1 : E / |n| ≤ (C / nMin) * d := by rw [abs_of_pos hni, ← mul_div_right_comm]; gcongr
  have h2 : (vMax + |M * u|) * E / (|n| * |T0|) ≤ ((vMax + |M| * uMax) * C / (nMin * T0)) * d := by
    rw [abs_of_pos hni, abs_of_pos hT0, ← mul_div_right_comm, mul_assoc (vMax + |M| * uMax) C d]
    gcongr
  have hF := mul_le_mul_of_nonneg_right (velSpan_le_two_mul_vMax hv)
    (mul_nonneg (add_nonneg hvM ha) hLx)
  exact (mul_le_mul hF (add_le_add h1 h2) (by positivity) (by positivity)).trans_eq (by ring)

/-- One-step zeroth-moment contraction for `fullyDiscreteMicroSchemeStep`. -/
theorem microStep_moment0_contraction {Nx Nv : ℕ} {M dt dx dv vMin kappa T0 alphaV nuMin nMin uMax
    EMax alphaXMax vMax Lx Cb Lv Cm epsV : ℝ} (hM : M ≠ 0) (hdt : 0 < dt) (hdx : 0 < dx)
    (hdv : 0 < dv) (hkappa : 0 < kappa) (hepsV : 0 ≤ epsV) (hT0 : 0 < T0) (hnuMin : 0 < nuMin)
    (hnMin : 0 < nMin) {alphaX nuEE E fLeft fRight nK uK : ZMod Nx → ℝ}
    {mK gK : ZMod Nx → Fin (Nv + 2) → ℝ} (hnu : ∀ i, nuMin ≤ nuEE i) (hn : ∀ i, nMin ≤ nK i)
    (hu : ∀ i, |uK i| ≤ uMax) (hE : ∀ i, |E i| ≤ EMax) (halpha : ∀ p, |alphaX p| ≤ alphaXMax)
    (hv : ∀ j : Fin (Nv + 2), |velNode vMin dv j| ≤ vMax)
    (hm0 : ∀ i, |trapQuad dv (mK i) - nK i| ≤ Cm * (dv + epsV))
    (hm1 : ∀ i, |trapQuad dv (fun r ↦ (velNode vMin dv r - M * uK i) * mK i r)| ≤ Cm * (dv + epsV))
    (hLip : ∀ p r, |(gK (p + 1) r + mK (p + 1) r) - (gK p r + mK p r)| ≤ Lx * dx)
    (hfL : ∀ i, |fLeft i| ≤ Cb * (dv + epsV)) (hfR : ∀ i, |fRight i| ≤ Cb * (dv + epsV))
    (hg0 : ∀ i, |gK i 0| ≤ Cb * epsV) (hglast : ∀ i, |gK i (Fin.last (Nv + 1))| ≤ Cb * epsV)
    (hd0 : ∀ i, |gK i (0 : Fin (Nv + 1)).succ - gK i 0| ≤ Lv * dv)
    (hdlast : ∀ i, |gK i (Fin.last (Nv + 1)) - gK i (Fin.last Nv).castSucc| ≤ Lv * dv)
    (i : ZMod Nx) : let theta := (kappa / dt) / (kappa / dt + nuMin)
    let cK := (kappa / |M|) / (kappa / dt + nuMin); let cProj0 := 2 * vMax *
      ((vMax + alphaXMax) * Lx) * (Cm / nMin + (vMax + |M| * uMax) * Cm / (nMin * T0))
    let cVel0 := Cb + ((EMax + |alphaV|) / 2) * Lv + cProj0; let cEps0 := Cb + EMax * Cb + cProj0
    |trapQuad dv (fullyDiscreteMicroSchemeStep M dt dx dv vMin kappa T0 alphaV alphaX nuEE E fLeft
        fRight nK uK mK gK i)| ≤ theta * |trapQuad dv (gK i)| + cK * (cVel0 * dv + cEps0 * epsV) :=
  by intro theta cK cProj0 cVel0 cEps0
     rcases microStep_coeff_bounds hM hkappa hdt hnuMin (hnu i) with ⟨hc1, hc2⟩
     have hCb := nonneg_of_abs_le_mul_pos (add_pos_of_pos_of_nonneg hdv hepsV) (hfL i)
     have hLv := nonneg_of_abs_le_mul_pos hdv (hd0 i)
     let perp := discProjPerp1D dv vMin M T0 (nK i) (uK i) (mK i)
       (fun q ↦ lfSpaceDiv dx alphaX (velNode vMin dv q) (fun s ↦ gK s q + mK s q) i)
     have hPerp : |trapQuad dv perp| ≤ cProj0 * (dv + epsV) := by
       have hCm := nonneg_of_abs_le_mul_pos (add_pos_of_pos_of_nonneg hdv hepsV) (hm0 i)
       have hLx := nonneg_of_abs_le_mul_pos hdx (hLip i 0)
       have hv0 := (abs_nonneg _).trans (hv 0); have ha0 := (abs_nonneg _).trans (halpha 0)
       have hlinf : |trapQuad dv perp| ≤ ((Nv + 1 : ℝ) * dv) * ((vMax + alphaXMax) * Lx) *
           ((Cm * (dv + epsV)) / |nK i| +
             (vMax + |M * uK i|) * (Cm * (dv + epsV)) / (|nK i| * |T0|)) :=
         (abs_trapQuad_discProjPerp1D_linf_le (M := M) (mDisc := mK i) hdv.le hT0.ne'
           (lt_of_lt_of_le hnMin (hn i)).ne' (uK i) (lfSpaceDiv_vel_bound hdx halpha hv hLip i)
           hv).trans (by have := hm0 i; have := hm1 i; gcongr)
       exact hlinf.trans
         (perp_uniform_scale_le (M := M) (C := Cm) (d := dv + epsV) hT0 hnMin (hn i) (hu i) hv
           ha0 hLx hCm (by positivity) (by positivity) le_rfl)
     have hVel : |trapQuad dv (lfVelDiv dv (E i) alphaV (fLeft i) (fRight i) (gK i))| ≤
         (Cb + ((EMax + |alphaV|) / 2) * Lv) * dv + (Cb + EMax * Cb) * epsV := by
       refine (abs_trapQuad_lfVelDiv_le hdv (hfL i) (hfR i) (hg0 i) (hglast i) (hd0 i)
         (hdlast i) (E := E i) (alpha := alphaV)).trans ?_; have := hE i; gcongr
     rw [show fullyDiscreteMicroSchemeStep M dt dx dv vMin kappa T0 alphaV alphaX nuEE E fLeft
           fRight nK uK mK gK i = ((kappa / dt) / (kappa / dt + nuEE i)) • gK i -
           ((kappa / M) / (kappa / dt + nuEE i)) • lfVelDiv dv (E i) alphaV (fLeft i) (fRight i)
             (gK i) - ((kappa / M) / (kappa / dt + nuEE i)) • perp from funext fun j ↦ by
         simp only [fullyDiscreteMicroSchemeStep_apply, fullyDiscreteMicroStep_apply, Pi.sub_apply,
           Pi.smul_apply, smul_eq_mul, perp]; ring,
       trapQuad_sub, trapQuad_sub, trapQuad_smul, trapQuad_smul, trapQuad_smul]
     exact (microStep_lincomb_le hc1 hc2 (by positivity) hVel hPerp).trans_eq
       (by dsimp only [cVel0, cEps0]; ring)

/-- One-step first-moment contraction for `fullyDiscreteMicroSchemeStep`. -/
theorem microStep_moment1_contraction {Nx Nv : ℕ} {M dt dx dv vMin kappa T0 alphaV nuMin nMin uMax
    EMax alphaXMax vMax Lx Cb Lv Cm Bg epsV : ℝ} (hM : M ≠ 0) (hdt : 0 < dt) (hdx : 0 < dx)
    (hdv : 0 < dv) (hkappa : 0 < kappa) (hepsV : 0 ≤ epsV) (hT0 : 0 < T0) (hnuMin : 0 < nuMin)
    (hnMin : 0 < nMin) {alphaX nuEE E fLeft fRight nK uK : ZMod Nx → ℝ}
    {mK gK : ZMod Nx → Fin (Nv + 2) → ℝ} (hnu : ∀ i, nuMin ≤ nuEE i) (hn : ∀ i, nMin ≤ nK i)
    (hu : ∀ i, |uK i| ≤ uMax) (hE : ∀ i, |E i| ≤ EMax) (halpha : ∀ p, |alphaX p| ≤ alphaXMax)
    (hv : ∀ j : Fin (Nv + 2), |velNode vMin dv j| ≤ vMax)
    (hm0 : ∀ i, |trapQuad dv (mK i) - nK i| ≤ Cm * (dv + epsV))
    (hm1 : ∀ i, |trapQuad dv (fun r ↦ (velNode vMin dv r - M * uK i) * mK i r)| ≤ Cm * (dv + epsV))
    (hm2 : ∀ i, |trapQuad dv (fun r ↦ (velNode vMin dv r - M * uK i) ^ 2 * mK i r) - nK i * T0| ≤
      Cm * (dv + epsV)) (hLip : ∀ p r, |(gK (p + 1) r + mK (p + 1) r) - (gK p r + mK p r)| ≤
      Lx * dx) (hfL : ∀ i, |fLeft i| ≤ Cb * (dv + epsV)) (hfR : ∀ i, |fRight i| ≤ Cb * (dv + epsV))
    (hg0 : ∀ i, |gK i 0| ≤ Cb * epsV) (hglast : ∀ i, |gK i (Fin.last (Nv + 1))| ≤ Cb * epsV)
    (hd0 : ∀ i, |gK i (0 : Fin (Nv + 1)).succ - gK i 0| ≤ Lv * dv)
    (hdlast : ∀ i, |gK i (Fin.last (Nv + 1)) - gK i (Fin.last Nv).castSucc| ≤ Lv * dv)
    (hjump : ∀ i, |gK i (Fin.last (Nv + 1)) - gK i 0| ≤ Bg) (i : ZMod Nx) :
    let theta := (kappa / dt) / (kappa / dt + nuMin); let cK := (kappa / |M|) / (kappa / dt + nuMin)
    let c1 := (1 + |M| * uMax) * Cm; let cProj1 := 2 * vMax * ((vMax + alphaXMax) * Lx) *
      (c1 / nMin + (vMax + |M| * uMax) * c1 / (nMin * T0))
    let cVel1 := (|alphaV| / 2) * Bg + vMax * (Cb + ((EMax + |alphaV|) / 2) * Lv) + cProj1
    let cEps1 := vMax * (Cb + EMax * Cb) + cProj1
    |trapQuad dv (fun r ↦ velNode vMin dv r * fullyDiscreteMicroSchemeStep M dt dx dv vMin kappa T0
        alphaV alphaX nuEE E fLeft fRight nK uK mK gK i r)| ≤ theta * |trapQuad dv (fun r ↦
        velNode vMin dv r * gK i r)| + cK * EMax * |trapQuad dv (gK i)| +
      cK * (cVel1 * dv + cEps1 * epsV) := by
  intro theta cK c1 cProj1 cVel1 cEps1
  rcases microStep_coeff_bounds hM hkappa hdt hnuMin (hnu i) with ⟨hc1, hc2⟩
  have hCb := nonneg_of_abs_le_mul_pos (add_pos_of_pos_of_nonneg hdv hepsV) (hfL i)
  have hLv := nonneg_of_abs_le_mul_pos hdv (hd0 i); have hvM := (abs_nonneg _).trans (hv 0)
  let perp := discProjPerp1D dv vMin M T0 (nK i) (uK i) (mK i)
    (fun q ↦ lfSpaceDiv dx alphaX (velNode vMin dv q) (fun s ↦ gK s q + mK s q) i)
  have hPerp : |trapQuad dv (fun j ↦ velNode vMin dv j * perp j)| ≤ cProj1 * (dv + epsV) := by
    have hCm := nonneg_of_abs_le_mul_pos (add_pos_of_pos_of_nonneg hdv hepsV) (hm0 i)
    have hLx := nonneg_of_abs_le_mul_pos hdx (hLip i 0); have huM := (abs_nonneg _).trans (hu i)
    have hmu : |M * uK i| ≤ |M| * uMax := by rw [abs_mul]; gcongr; exact hu i
    have hEC : Cm * (dv + epsV) + |M * uK i| * (Cm * (dv + epsV)) ≤ c1 * (dv + epsV) :=
      (by ring : Cm * (dv + epsV) + |M * uK i| * (Cm * (dv + epsV)) =
        (1 + |M * uK i|) * Cm * (dv + epsV)) ▸ (by dsimp only [c1]; gcongr)
    have hlinf : |trapQuad dv (fun j ↦ velNode vMin dv j * perp j)| ≤
        ((Nv + 1 : ℝ) * dv) * ((vMax + alphaXMax) * Lx) *
          ((Cm * (dv + epsV) + |M * uK i| * (Cm * (dv + epsV))) / |nK i| +
            (vMax + |M * uK i|) * (Cm * (dv + epsV) + |M * uK i| * (Cm * (dv + epsV))) /
              (|nK i| * |T0|)) :=
      (abs_trapQuad_vel_mul_discProjPerp1D_linf_le (M := M) (mDisc := mK i) hdv.le
        hT0.ne' (lt_of_lt_of_le hnMin (hn i)).ne' (uK i) (lfSpaceDiv_vel_bound hdx halpha hv hLip i)
        hv).trans (by
          have ha0 := (abs_nonneg _).trans (halpha 0)
          have := hm0 i; have := hm1 i; have := hm2 i; gcongr)
    exact hlinf.trans (perp_uniform_scale_le (M := M) (C := c1) (d := dv + epsV) hT0 hnMin
      (hn i) (hu i) hv ((abs_nonneg _).trans (halpha 0)) hLx (mul_nonneg (by positivity) hCm)
      (by positivity) (by positivity) hEC)
  have hVel : |trapQuad dv (fun r ↦ velNode vMin dv r * lfVelDiv dv (E i) alphaV (fLeft i)
      (fRight i) (gK i) r)| ≤ EMax * |trapQuad dv (gK i)| + ((|alphaV| / 2) * Bg +
      vMax * (Cb + ((EMax + |alphaV|) / 2) * Lv)) * dv + vMax * (Cb + EMax * Cb) * epsV := by
    refine (abs_trapQuad_vel_mul_lfVelDiv_le hdv (hfL i) (hfR i) (hg0 i) (hglast i) (hd0 i)
      (hdlast i) hv (E := E i) (alpha := alphaV)).trans ?_
    have := hE i; have := hjump i; gcongr
  rw [show (fun r ↦ velNode vMin dv r * fullyDiscreteMicroSchemeStep M dt dx dv vMin kappa T0 alphaV
          alphaX nuEE E fLeft fRight nK uK mK gK i r) = ((kappa / dt) / (kappa / dt + nuEE i)) •
          (fun r ↦ velNode vMin dv r * gK i r) - ((kappa / M) / (kappa / dt + nuEE i)) • (fun r ↦
          velNode vMin dv r * lfVelDiv dv (E i) alphaV (fLeft i) (fRight i) (gK i) r) -
        ((kappa / M) / (kappa / dt + nuEE i)) • (fun r ↦ velNode vMin dv r * perp r) from
      funext fun r ↦ by simp only [fullyDiscreteMicroSchemeStep_apply, fullyDiscreteMicroStep_apply,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, perp]; ring,
    trapQuad_sub, trapQuad_sub, trapQuad_smul, trapQuad_smul, trapQuad_smul]
  exact (microStep_lincomb_le hc1 hc2 (by positivity) hVel hPerp).trans_eq
    (by dsimp only [cVel1, cEps1]; ring)

/-- Inductive constant `C_k` in Proposition `prop_ge_fulldis`, independent of `dx, dv, epsV`. -/
def propGeFulldisConst (theta K0 K1 K2 C0 : ℝ) : ℕ → ℝ
  | 0 => C0
  | k + 1 => (theta + K1) * propGeFulldisConst theta K0 K1 K2 C0 k + (K0 + K2)

@[simp] theorem propGeFulldisConst_zero (theta K0 K1 K2 C0 : ℝ) :
    propGeFulldisConst theta K0 K1 K2 C0 0 = C0 := by rw [propGeFulldisConst]

@[simp] theorem propGeFulldisConst_succ (theta K0 K1 K2 C0 : ℝ) (k : ℕ) :
    propGeFulldisConst theta K0 K1 K2 C0 (k + 1) =
      (theta + K1) * propGeFulldisConst theta K0 K1 K2 C0 k + (K0 + K2) := by
  rw [propGeFulldisConst]

private lemma prop_ge_step_arith {theta K1 A0 A2 C m0 m1 n0 n1 err0 err1 d : ℝ}
    (h0 : n0 ≤ theta * m0 + err0) (h1 : n1 ≤ theta * m1 + K1 * m0 + err1) (he0 : err0 ≤ A0 * d)
    (he1 : err1 ≤ A2 * d) (hm1 : 0 ≤ m1) (hK1 : 0 ≤ K1) (ht : 0 ≤ theta + K1)
    (hih : m0 + m1 ≤ C * d) : n0 + n1 ≤ ((theta + K1) * C + (A0 + A2)) * d :=
  have hm1' := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (a := theta) hK1) hm1
  have hih' := mul_le_mul_of_nonneg_left hih ht
  by linarith [show (theta + K1) * (m0 + m1) = theta * m0 + K1 * m0 + (theta + K1) * m1 by ring,
    show ((theta + K1) * C + (A0 + A2)) * d = (theta + K1) * (C * d) + A0 * d + A2 * d by ring]

private lemma mul_max_dx_dv_eps {cK a b dx dv epsV : ℝ} (hcK : 0 ≤ cK) (ha : 0 ≤ a) (hdx : 0 ≤ dx)
    (hdv : 0 ≤ dv) (heps : 0 ≤ epsV) : cK * (a * dv + b * epsV) ≤ cK * max a b * (dx + dv + epsV) :=
  by rw [mul_assoc]; gcongr; have := le_max_left a b; have := le_max_right a b
     have := ha.trans (le_max_left a b); nlinarith

/-- **Proposition `prop_ge_fulldis`** (`\eqref{eq:discrete-moment-estimate}`):
`max_i (|m_{0,i}^k| + |m_{1,i}^k|) ≤ C_k (Δx + Δv + ε_V)` uniformly in `Δx, Δv, ε_V`. -/
theorem prop_ge_fulldis {Nx Nv : ℕ} [NeZero Nx] {M dt dx dv vMin kappa T0 alphaV nuMin nMin uMax
    EMax alphaXMax vMax Lx Cb Lv Cm Bg C0 epsV : ℝ} (hM : M ≠ 0) (hdt : 0 < dt) (hdx : 0 < dx)
    (hdv : 0 < dv) (hkappa : 0 < kappa) (hepsV : 0 ≤ epsV) (hT0 : 0 < T0) (hnuMin : 0 < nuMin)
    (hnMin : 0 < nMin) {alphaX nuEE E fLeft fRight nK uK : ℕ → ZMod Nx → ℝ}
    {mK gK : ℕ → ZMod Nx → Fin (Nv + 2) → ℝ} (hgStep : ∀ k i j, gK (k + 1) i j =
      fullyDiscreteMicroSchemeStep M dt dx dv vMin kappa T0 alphaV (alphaX k) (nuEE k) (E k)
        (fLeft k) (fRight k) (nK k) (uK k) (mK k) (gK k) i j)
    (hnu : ∀ k i, nuMin ≤ nuEE k i) (hn : ∀ k i, nMin ≤ nK k i) (hu : ∀ k i, |uK k i| ≤ uMax)
    (hE : ∀ k i, |E k i| ≤ EMax) (halpha : ∀ k p, |alphaX k p| ≤ alphaXMax)
    (hv : ∀ j : Fin (Nv + 2), |velNode vMin dv j| ≤ vMax)
    (hm0 : ∀ k i, |trapQuad dv (mK k i) - nK k i| ≤ Cm * (dv + epsV))
    (hm1 : ∀ k i, |trapQuad dv (fun r ↦ (velNode vMin dv r - M * uK k i) * mK k i r)| ≤
      Cm * (dv + epsV)) (hm2 : ∀ k i, |trapQuad dv (fun r ↦ (velNode vMin dv r - M * uK k i) ^ 2 *
      mK k i r) - nK k i * T0| ≤ Cm * (dv + epsV)) (hLip : ∀ k p r, |(gK k (p + 1) r +
      mK k (p + 1) r) - (gK k p r + mK k p r)| ≤ Lx * dx)
    (hfL : ∀ k i, |fLeft k i| ≤ Cb * (dv + epsV)) (hfR : ∀ k i, |fRight k i| ≤ Cb * (dv + epsV))
    (hg0 : ∀ k i, |gK k i 0| ≤ Cb * epsV) (hglast : ∀ k i, |gK k i (Fin.last (Nv + 1))| ≤ Cb * epsV)
    (hd0 : ∀ k i, |gK k i (0 : Fin (Nv + 1)).succ - gK k i 0| ≤ Lv * dv) (hdlast : ∀ k i,
      |gK k i (Fin.last (Nv + 1)) - gK k i (Fin.last Nv).castSucc| ≤ Lv * dv)
    (hjump : ∀ k i, |gK k i (Fin.last (Nv + 1)) - gK k i 0| ≤ Bg) (hinit : ∀ i, |trapQuad dv
      (gK 0 i)| + |trapQuad dv (fun r ↦ velNode vMin dv r * gK 0 i r)| ≤ C0 * (dv + epsV))
    (k : ℕ) : let theta := (kappa / dt) / (kappa / dt + nuMin)
    let cK := (kappa / |M|) / (kappa / dt + nuMin); let cProj0 := 2 * vMax *
      ((vMax + alphaXMax) * Lx) * (Cm / nMin + (vMax + |M| * uMax) * Cm / (nMin * T0))
    let c1 := (1 + |M| * uMax) * Cm; let cProj1 := 2 * vMax * ((vMax + alphaXMax) * Lx) *
      (c1 / nMin + (vMax + |M| * uMax) * c1 / (nMin * T0))
    let cVel0 := Cb + ((EMax + |alphaV|) / 2) * Lv + cProj0; let cEps0 := Cb + EMax * Cb + cProj0
    let cVel1 := (|alphaV| / 2) * Bg + vMax * (Cb + ((EMax + |alphaV|) / 2) * Lv) + cProj1
    let cEps1 := vMax * (Cb + EMax * Cb) + cProj1
    Finset.univ.sup' Finset.univ_nonempty (fun i : ZMod Nx ↦ |trapQuad dv (gK k i)| +
      |trapQuad dv (fun r ↦ velNode vMin dv r * gK k i r)|) ≤ propGeFulldisConst theta
        (cK * max cVel0 cEps0) (cK * EMax) (cK * max cVel1 cEps1) C0 k * (dx + dv + epsV) := by
  intro theta cK cProj0 c1 cProj1 cVel0 cEps0 cVel1 cEps1; rw [Finset.sup'_le_iff]
  have hCm := nonneg_of_abs_le_mul_pos (add_pos_of_pos_of_nonneg hdv hepsV) (hm0 0 0)
  have hCb := nonneg_of_abs_le_mul_pos (add_pos_of_pos_of_nonneg hdv hepsV) (hfL 0 0)
  have hLx := nonneg_of_abs_le_mul_pos hdx (hLip 0 0 0)
  have hLv := nonneg_of_abs_le_mul_pos hdv (hd0 0 0)
  have hvM := (abs_nonneg _).trans (hv 0); have haM := (abs_nonneg _).trans (halpha 0 0)
  have hEM := (abs_nonneg _).trans (hE 0 0); have huM := (abs_nonneg _).trans (hu 0 0)
  have hBg := (abs_nonneg _).trans (hjump 0 0); have hcK : 0 ≤ cK := by positivity
  have hC0 : 0 ≤ C0 := nonneg_of_abs_le_mul_pos (add_pos_of_pos_of_nonneg hdv hepsV) (by
    rw [abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]; exact hinit 0)
  have hcV0 : 0 ≤ cVel0 := by dsimp only [cVel0, cProj0]; positivity
  have hcV1 : 0 ≤ cVel1 := by dsimp only [cVel1, cProj1, c1]; positivity
  suffices hpt : ∀ n : ℕ, ∀ i : ZMod Nx, |trapQuad dv (gK n i)| + |trapQuad dv (fun r ↦
      velNode vMin dv r * gK n i r)| ≤ propGeFulldisConst theta (cK * max cVel0 cEps0)
      (cK * EMax) (cK * max cVel1 cEps1) C0 n * (dx + dv + epsV) from fun i _ ↦ hpt k i
  intro n; induction n with
  | zero => intro i; rw [propGeFulldisConst_zero]
            exact (hinit i).trans (mul_le_mul_of_nonneg_left (by linarith) hC0)
  | succ m ih =>
    intro i; have hgEq : gK (m + 1) i = fullyDiscreteMicroSchemeStep M dt dx dv vMin kappa T0 alphaV
        (alphaX m) (nuEE m) (E m) (fLeft m) (fRight m) (nK m) (uK m) (mK m) (gK m) i :=
      funext fun j ↦ hgStep m i j
    have hs0 := microStep_moment0_contraction hM hdt hdx hdv hkappa hepsV hT0 hnuMin hnMin (hnu m)
      (hn m) (hu m) (hE m) (halpha m) hv (hm0 m) (hm1 m) (hLip m) (hfL m) (hfR m) (hg0 m) (hglast m)
      (hd0 m) (hdlast m) i (alphaV := alphaV)
    have hs1 := microStep_moment1_contraction hM hdt hdx hdv hkappa hepsV hT0 hnuMin hnMin (hnu m)
      (hn m) (hu m) (hE m) (halpha m) hv (hm0 m) (hm1 m) (hm2 m) (hLip m) (hfL m) (hfR m) (hg0 m)
      (hglast m) (hd0 m) (hdlast m) (hjump m) i (alphaV := alphaV)
    rw [← hgEq] at hs0 hs1; rw [propGeFulldisConst_succ]
    exact prop_ge_step_arith hs0 hs1 (mul_max_dx_dv_eps hcK hcV0 hdx.le hdv.le hepsV)
      (mul_max_dx_dv_eps hcK hcV1 hdx.le hdv.le hepsV) (abs_nonneg _) (mul_nonneg hcK hEM)
      (by positivity) (ih i)

/-- Convergence corollary of `prop_ge_fulldis`: moments tend to `0` as `(Δx, Δv, ε_V) → 0`. -/
theorem prop_ge_fulldis_tendsto_zero {ι : Type*} (l : Filter ι) {Nx Nv : ι → ℕ}
    [∀ p, NeZero (Nx p)] {M dt kappa T0 alphaV nuMin nMin uMax EMax alphaXMax vMax Lx Cb Lv Cm Bg
      C0 : ℝ} {dx dv vMin epsV : ι → ℝ} (hM : M ≠ 0) (hdt : 0 < dt) (hdx : ∀ p, 0 < dx p)
    (hdv : ∀ p, 0 < dv p) (hkappa : 0 < kappa) (hepsV : ∀ p, 0 ≤ epsV p) (hT0 : 0 < T0)
    (hnuMin : 0 < nuMin) (hnMin : 0 < nMin) {alphaX nuEE E fLeft fRight nK uK :
      ∀ p, ℕ → ZMod (Nx p) → ℝ} {mK gK : ∀ p, ℕ → ZMod (Nx p) → Fin (Nv p + 2) → ℝ}
    (hgStep : ∀ p k i j, gK p (k + 1) i j = fullyDiscreteMicroSchemeStep M dt (dx p) (dv p)
      (vMin p) kappa T0 alphaV (alphaX p k) (nuEE p k) (E p k) (fLeft p k) (fRight p k)
      (nK p k) (uK p k) (mK p k) (gK p k) i j) (hnu : ∀ p k i, nuMin ≤ nuEE p k i)
    (hn : ∀ p k i, nMin ≤ nK p k i) (hu : ∀ p k i, |uK p k i| ≤ uMax)
    (hE : ∀ p k i, |E p k i| ≤ EMax) (halpha : ∀ p k q, |alphaX p k q| ≤ alphaXMax)
    (hv : ∀ p (j : Fin (Nv p + 2)), |velNode (vMin p) (dv p) j| ≤ vMax)
    (hm0 : ∀ p k i, |trapQuad (dv p) (mK p k i) - nK p k i| ≤ Cm * (dv p + epsV p))
    (hm1 : ∀ p k i, |trapQuad (dv p) (fun r ↦ (velNode (vMin p) (dv p) r - M * uK p k i) *
      mK p k i r)| ≤ Cm * (dv p + epsV p)) (hm2 : ∀ p k i, |trapQuad (dv p) (fun r ↦
      (velNode (vMin p) (dv p) r - M * uK p k i) ^ 2 * mK p k i r) - nK p k i * T0| ≤
      Cm * (dv p + epsV p)) (hLip : ∀ p k q r, |(gK p k (q + 1) r + mK p k (q + 1) r) -
      (gK p k q r + mK p k q r)| ≤ Lx * dx p) (hfL : ∀ p k i, |fLeft p k i| ≤ Cb * (dv p + epsV p))
    (hfR : ∀ p k i, |fRight p k i| ≤ Cb * (dv p + epsV p)) (hg0 : ∀ p k i, |gK p k i 0| ≤
      Cb * epsV p) (hglast : ∀ p k i, |gK p k i (Fin.last (Nv p + 1))| ≤ Cb * epsV p)
    (hd0 : ∀ p k i, |gK p k i (0 : Fin (Nv p + 1)).succ - gK p k i 0| ≤ Lv * dv p)
    (hdlast : ∀ p k i, |gK p k i (Fin.last (Nv p + 1)) - gK p k i (Fin.last (Nv p)).castSucc| ≤
      Lv * dv p) (hjump : ∀ p k i, |gK p k i (Fin.last (Nv p + 1)) - gK p k i 0| ≤ Bg)
    (hinit : ∀ p i, |trapQuad (dv p) (gK p 0 i)| + |trapQuad (dv p) (fun r ↦ velNode (vMin p)
      (dv p) r * gK p 0 i r)| ≤ C0 * (dv p + epsV p)) (htdx : Tendsto dx l (𝓝 0))
    (htdv : Tendsto dv l (𝓝 0)) (hteps : Tendsto epsV l (𝓝 0)) (k : ℕ) :
    Tendsto (fun p ↦ Finset.univ.sup' Finset.univ_nonempty (fun i : ZMod (Nx p) ↦
      |trapQuad (dv p) (gK p k i)| + |trapQuad (dv p) (fun r ↦ velNode (vMin p) (dv p) r *
        gK p k i r)|)) l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ((htdx.add htdv).add hteps).const_mul _)
    (fun p ↦ le_trans (by positivity) (Finset.le_sup' (fun i : ZMod (Nx p) ↦ |trapQuad (dv p)
      (gK p k i)| + |trapQuad (dv p) (fun r ↦ velNode (vMin p) (dv p) r * gK p k i r)|)
      (Finset.mem_univ 0)))
    (fun p ↦ prop_ge_fulldis hM hdt (hdx p) (hdv p) hkappa (hepsV p) hT0 hnuMin hnMin (hgStep p)
      (hnu p) (hn p) (hu p) (hE p) (halpha p) (hv p) (hm0 p) (hm1 p) (hm2 p) (hLip p) (hfL p)
      (hfR p) (hg0 p) (hglast p) (hd0 p) (hdlast p) (hjump p) (hinit p) k)

/-- Microscopic explicit transport CFL conditions `\eqref{eq:microscopic-CFL}`. -/
def MicroscopicCFL (M dt dx dv kappa nuEE vMax EMax cCFL : ℝ) : Prop :=
  (kappa / (M * (kappa + nuEE * dt))) * (vMax * dt / dx) ≤ cCFL ∧
  (kappa / (M * (kappa + nuEE * dt))) * (EMax * dt / dv) ≤ cCFL

@[simp] theorem microscopicCFL_iff (M dt dx dv kappa nuEE vMax EMax cCFL : ℝ) :
    MicroscopicCFL M dt dx dv kappa nuEE vMax EMax cCFL ↔
      (kappa / (M * (kappa + nuEE * dt))) * (vMax * dt / dx) ≤ cCFL ∧
      (kappa / (M * (kappa + nuEE * dt))) * (EMax * dt / dv) ≤ cCFL := Iff.rfl

/-- Collisional CFL relaxation factor `κ / (κ + ν_ee Δt) ≤ 1` (and `< 1` for `0 < ν_ee Δt`). -/
theorem collisional_cfl_relaxation {kappa nuEE dt : ℝ} (hkappa : 0 < kappa) (hnu : 0 ≤ nuEE)
    (hdt : 0 ≤ dt) :
    kappa / (kappa + nuEE * dt) ≤ 1 ∧ (0 < nuEE * dt → kappa / (kappa + nuEE * dt) < 1) :=
  ⟨div_le_one_of_le₀ (by linarith [mul_nonneg hnu hdt]) (by positivity), fun hpos ↦
    (div_lt_one (add_pos hkappa hpos)).mpr (by linarith)⟩

/-- Relaxed microscopic CFL follows from unrelaxed explicit transport CFL bounds. -/
theorem microscopicCFL_of_unrelaxed {M dt dx dv kappa nuEE vMax EMax cCFL : ℝ} (hM : 0 < M)
    (hdt : 0 ≤ dt) (hdx : 0 < dx) (hdv : 0 < dv) (hkappa : 0 < kappa) (hnu : 0 ≤ nuEE)
    (hvMax : 0 ≤ vMax) (hEMax : 0 ≤ EMax) (hx : (vMax * dt) / (M * dx) ≤ cCFL)
    (hv : (EMax * dt) / (M * dv) ≤ cCFL) : MicroscopicCFL M dt dx dv kappa nuEE vMax EMax cCFL := by
  have hrel := (collisional_cfl_relaxation hkappa hnu hdt).1; rw [microscopicCFL_iff]
  have hid (A d : ℝ) : (kappa / (M * (kappa + nuEE * dt))) * (A * dt / d) =
      (kappa / (kappa + nuEE * dt)) * ((A * dt) / (M * d)) := by
    simp only [div_eq_mul_inv, mul_inv]; ring
  exact ⟨hid vMax dx ▸ (mul_le_mul_of_nonneg_right hrel (by positivity)).trans (by simpa using hx),
    hid EMax dv ▸ (mul_le_mul_of_nonneg_right hrel (by positivity)).trans (by simpa using hv)⟩

end MicroOrthogonality

/-! ### 3. Fully Discrete AP, AP-post, and IMEX Equivalence & Uniform Invertibility -/

section FullyDiscreteEquivalence

/-- **Unconditional `AP ↔ AP-post` equivalence** via `augmentedBlock3x3_iff_reducedBlock2x2`. -/
theorem solvesFullyDiscreteAP_iff_APPost {N : ℕ} [NeZero N] (M dt dx lam eta T0 : ℝ)
    (nI nK nuK qK gammaNext LNext nNext phiNext nuNext : ZMod N → ℝ) :
    SolvesFullyDiscreteAP M dt dx lam eta T0 nI nK nuK qK gammaNext LNext nNext phiNext nuNext ↔
      SolvesFullyDiscreteAPPost M dt dx lam eta T0 nI nK nuK qK gammaNext LNext nNext phiNext
        nuNext := by
  rw [solvesFullyDiscreteAP_iff, solvesFullyDiscreteAPPost_iff,
    augmentedBlock3x3_iff_reducedBlock2x2]; simp only [neg_smul, Matrix.neg_mulVec]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h2, h1, h3⟩, fun ⟨h2, h1, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩

/-- Discrete mass continuity equation implied by `SolvesFullyDiscreteAP` (`dt ≠ 0`). -/
theorem solvesFullyDiscreteAP_discrete_continuity {N : ℕ} [NeZero N] {M dt dx lam eta T0 : ℝ}
    (hdt : dt ≠ 0) {nI nK nuK qK gammaNext LNext nNext phiNext nuNext : ZMod N → ℝ}
    (hAP : SolvesFullyDiscreteAP M dt dx lam eta T0 nI nK nuK qK gammaNext LNext nNext phiNext
      nuNext) : ∀ i : ZMod N, (nNext i - nK i) / dt + staggeredDiv1D dx nuNext i = 0 := by
  rw [solvesFullyDiscreteAP_iff, augmentedBlock3x3_iff_reducedBlock2x2] at hAP
  rcases hAP with ⟨⟨hRow1, _⟩, hMom⟩; intro i; have h1i := congr_fun hRow1 i
  simp only [staggeredLaplacianMatrix_mulVec, staggeredLaplacian_apply, Pi.sub_apply, Pi.neg_apply,
    Pi.smul_apply, smul_eq_mul, fullyDiscreteRHS1_apply] at h1i
  rw [hMom, staggeredDiv1D_add, staggeredDiv1D_sub, staggeredDiv1D_smul, staggeredDiv1D_smul]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have h1m := congrArg (dt * ·) h1i; field_simp [hdt] at h1m ⊢; linarith

/-- Explicit IMEX momentum update vector `\eqref{eq:fully-discrete-IMEX-momentum}`. -/
noncomputable def imexMomentumVec {N : ℕ} (M dt dx T0 eta : ℝ)
    (nK nuK qK gammaNext nNext phiNext : ZMod N → ℝ) : ZMod N → ℝ :=
  nuK - dt • qK - dt • T0 • staggeredGrad dx nK - (dt / M ^ 2) • (((1 - M ^ 2) * T0) •
    staggeredGrad dx nNext - eta • (faceAvg nK * staggeredGrad dx phiNext) +
      staggeredGrad dx gammaNext)

theorem imexMomentumVec_def {N : ℕ} (M dt dx T0 eta : ℝ)
    (nK nuK qK gammaNext nNext phiNext : ZMod N → ℝ) :
    imexMomentumVec M dt dx T0 eta nK nuK qK gammaNext nNext phiNext =
      nuK - dt • qK - dt • T0 • staggeredGrad dx nK - (dt / M ^ 2) • (((1 - M ^ 2) * T0) •
        staggeredGrad dx nNext - eta • (faceAvg nK * staggeredGrad dx phiNext) +
          staggeredGrad dx gammaNext) := funext fun _ ↦ by rw [imexMomentumVec]

@[simp, grind =] theorem imexMomentumVec_apply {N : ℕ} (M dt dx T0 eta : ℝ)
    (nK nuK qK gammaNext nNext phiNext : ZMod N → ℝ) (i : ZMod N) :
    imexMomentumVec M dt dx T0 eta nK nuK qK gammaNext nNext phiNext i =
      nuK i - dt * qK i - dt * T0 * staggeredGrad dx nK i - (dt / M ^ 2) * (((1 - M ^ 2) * T0) *
        staggeredGrad dx nNext i - eta * (faceAvg nK i * staggeredGrad dx phiNext i) +
        staggeredGrad dx gammaNext i) := by
  rw [imexMomentumVec]; simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.smul_apply,
    smul_eq_mul]; ring

private lemma apPost_momentum_div_identity {N : ℕ} [NeZero N] {M dt dx lam eta T0 : ℝ}
    {nI nK nuK qK gammaNext LNext nNext phiNext nuNext : ZMod N → ℝ}
    (hPost : SolvesFullyDiscreteAPPost M dt dx lam eta T0 nI nK nuK qK gammaNext LNext nNext
      phiNext nuNext) : staggeredDiv1D dx (M ^ 2 • staggeredGrad dx LNext + ((1 - M ^ 2) * T0) •
        staggeredGrad dx nNext - eta • (faceAvg nK * staggeredGrad dx phiNext) + (M ^ 2 * T0) •
          staggeredGrad dx nK + staggeredGrad dx gammaNext) = 0 := by
  rw [solvesFullyDiscreteAPPost_iff] at hPost; rcases hPost with ⟨h2x2, hRow1, _⟩
  rw [reducedBlock2x2_mulVec_iff] at h2x2; ext i; have h1i := congr_fun hRow1 i
  have h2i := congr_fun h2x2.1 i; simp only [Matrix.neg_mulVec, staggeredLaplacianMatrix_mulVec,
    varCoeffEllipticMatrix_mulVec, staggeredLaplacian_apply, varCoeffEllipticOp_apply, Pi.neg_apply,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, fullyDiscreteRHS1_apply,
    fullyDiscreteRHS2_apply, div_eq_mul_inv] at h1i h2i
  rw [show faceAvg nK * staggeredGrad dx phiNext = fun j ↦ faceAvg nK j * staggeredGrad dx phiNext j
    from rfl]; simp only [staggeredDiv1D_add, staggeredDiv1D_sub, staggeredDiv1D_smul, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1i h2i ⊢
  linear_combination -h2i - M ^ 2 * h1i

/-- Unconditional `M^2`-scaled divergence identity from `SolvesFullyDiscreteAPPost`. -/
theorem solvesFullyDiscreteAPPost_to_IMEX_div_mul_sq {N : ℕ} [NeZero N] (M dt dx lam eta T0 : ℝ)
    {nI nK nuK qK gammaNext LNext nNext phiNext nuNext : ZMod N → ℝ}
    (hPost : SolvesFullyDiscreteAPPost M dt dx lam eta T0 nI nK nuK qK gammaNext LNext nNext
      phiNext nuNext) :
    M ^ 2 • staggeredDiv1D dx nuNext = M ^ 2 • staggeredDiv1D dx (nuK - dt • qK -
      dt • T0 • staggeredGrad dx nK) - dt • staggeredDiv1D dx (((1 - M ^ 2) * T0) •
        staggeredGrad dx nNext - eta • (faceAvg nK * staggeredGrad dx phiNext) +
          staggeredGrad dx gammaNext) := by
  have hR := apPost_momentum_div_identity hPost; rw [solvesFullyDiscreteAPPost_iff] at hPost
  ext i; have hRi := congr_fun hR i
  simp only [staggeredDiv1D_add, staggeredDiv1D_sub, staggeredDiv1D_smul, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hRi ⊢
  rw [hPost.2.2]; simp only [staggeredDiv1D_add, staggeredDiv1D_sub, staggeredDiv1D_smul,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linear_combination dt * hRi

/-- Unconditional divergence equivalence (`M ≠ 0`) from `SolvesFullyDiscreteAPPost`. -/
theorem solvesFullyDiscreteAPPost_to_IMEX_div {N : ℕ} [NeZero N] {M : ℝ} (hM : M ≠ 0)
    (dt dx lam eta T0 : ℝ) {nI nK nuK qK gammaNext LNext nNext phiNext nuNext : ZMod N → ℝ}
    (hPost : SolvesFullyDiscreteAPPost M dt dx lam eta T0 nI nK nuK qK gammaNext LNext nNext
      phiNext nuNext) : staggeredDiv1D dx nuNext =
        staggeredDiv1D dx (imexMomentumVec M dt dx T0 eta nK nuK qK gammaNext nNext phiNext) := by
  have hsq := solvesFullyDiscreteAPPost_to_IMEX_div_mul_sq M dt dx lam eta T0 hPost
  ext i; have hi := congr_fun hsq i
  simp only [imexMomentumVec_def, staggeredDiv1D_add, staggeredDiv1D_sub, staggeredDiv1D_smul,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
  have hM2 := pow_ne_zero 2 hM; apply mul_left_cancel₀ hM2; rw [hi]; field_simp [hM2]

/-- Unconditional divergence equivalence (`M ≠ 0`) from `SolvesFullyDiscreteAP`. -/
theorem solvesFullyDiscreteAP_to_IMEX_div {N : ℕ} [NeZero N] {M : ℝ} (hM : M ≠ 0)
    (dt dx lam eta T0 : ℝ) {nI nK nuK qK gammaNext LNext nNext phiNext nuNext : ZMod N → ℝ}
    (hAP : SolvesFullyDiscreteAP M dt dx lam eta T0 nI nK nuK qK gammaNext LNext nNext phiNext
      nuNext) : staggeredDiv1D dx nuNext =
        staggeredDiv1D dx (imexMomentumVec M dt dx T0 eta nK nuK qK gammaNext nNext phiNext) :=
  solvesFullyDiscreteAPPost_to_IMEX_div hM dt dx lam eta T0
    ((solvesFullyDiscreteAP_iff_APPost M dt dx lam eta T0 _ _ _ _ _ _ _ _ _).mp hAP)

/-- Periodic summation of forward staggered gradient vanishes on `ZMod N`. -/
theorem sum_staggeredGrad_eq_zero {N : ℕ} [NeZero N] (dx : ℝ) (ψ : ZMod N → ℝ) :
    ∑ i : ZMod N, staggeredGrad dx ψ i = 0 := by
  simp_rw [staggeredGrad_apply, sub_div, Finset.sum_sub_distrib]
  rw [show ∑ i : ZMod N, ψ (i + 1) / dx = ∑ i : ZMod N, ψ i / dx from
    Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) (fun i ↦ ψ i / dx), sub_self]

private lemma eq_const_of_staggeredDiv_eq_zero {N : ℕ} [NeZero N] {dx : ℝ} (hdx : dx ≠ 0)
    {q : ZMod N → ℝ} (hq : staggeredDiv1D dx q = 0) : ∃ c, ∀ i : ZMod N, q i = c := by
  have hstep : ∀ i : ZMod N, q (i + 1) = q i := fun i ↦ by
    have h0 := congr_fun hq (i + 1)
    rw [staggeredDiv1D_apply, Pi.zero_apply, add_sub_cancel_right, div_eq_zero_iff] at h0
    exact sub_eq_zero.mp (h0.resolve_right hdx)
  refine ⟨q 0, fun i ↦ ?_⟩; have hnat : ∀ k : ℕ, q (k : ZMod N) = q 0 := fun k ↦ by
    induction k with | zero => simp | succ k ih => push_cast; rw [hstep, ih]
  rw [← ZMod.natCast_zmod_val i, hnat]

/-- **Periodic `AP-post ↔ IMEX` equivalence**: under `M ≠ 0, dt ≠ 0, dx ≠ 0, η ≠ 0`, an AP-post
solution solves `SolvesFullyDiscreteIMEX` iff `∑ i, faceAvg nK i * staggeredGrad dx φ i = 0`. -/
theorem solvesFullyDiscreteAPPost_iff_IMEX_periodic {N : ℕ} [NeZero N] {M dt dx lam eta T0 : ℝ}
    (hM : M ≠ 0) (hdt : dt ≠ 0) (hdx : dx ≠ 0) (heta : eta ≠ 0)
    {nI nK nuK qK gammaNext LNext nNext phiNext nuNext : ZMod N → ℝ}
    (hPost : SolvesFullyDiscreteAPPost M dt dx lam eta T0 nI nK nuK qK gammaNext LNext nNext
      phiNext nuNext) :
    SolvesFullyDiscreteIMEX M dt dx lam eta T0 nI nK nuK qK gammaNext nNext phiNext nuNext ↔
      ∑ i : ZMod N, faceAvg nK i * staggeredGrad dx phiNext i = 0 := by
  let R : ZMod N → ℝ := M ^ 2 • staggeredGrad dx LNext + ((1 - M ^ 2) * T0) • staggeredGrad dx
    nNext - eta • (faceAvg nK * staggeredGrad dx phiNext) + (M ^ 2 * T0) • staggeredGrad dx nK +
    staggeredGrad dx gammaNext
  rcases eq_const_of_staggeredDiv_eq_zero hdx (apPost_momentum_div_identity hPost) with ⟨c, hc⟩
  have hc' : ∀ i : ZMod N, R i = c := hc
  have hsumR : ∑ i : ZMod N, R i = -eta * ∑ i : ZMod N, faceAvg nK i * staggeredGrad dx phiNext i :=
    by simp only [R, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul,
         Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
         sum_staggeredGrad_eq_zero]; ring
  have hc_sum : (N : ℝ) * c = ∑ i : ZMod N, R i := by
    simp only [hc', Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hc_zero_iff : c = 0 ↔ ∑ i : ZMod N, faceAvg nK i * staggeredGrad dx phiNext i = 0 :=
    ⟨fun hcz ↦ (mul_eq_zero.mp (by rw [← hsumR, ← hc_sum, hcz, mul_zero])).resolve_left
      (neg_ne_zero.mpr heta), fun hc0 ↦ (mul_eq_zero.mp (by
      rw [hc_sum, hsumR, hc0, mul_zero])).resolve_left (Nat.cast_ne_zero.mpr (NeZero.ne N))⟩
  rw [solvesFullyDiscreteAPPost_iff] at hPost; rcases hPost with ⟨h2x2, _, hMomAP⟩
  have hdiff : ∀ i : ZMod N, nuNext i - imexMomentumVec M dt dx T0 eta nK nuK qK gammaNext nNext
      phiNext i = (dt / M ^ 2) * R i := fun i ↦ by
    rw [hMomAP, imexMomentumVec_apply]; simp only [R, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      Pi.mul_apply, smul_eq_mul]; have hM2 := pow_ne_zero 2 hM; field_simp [hM2]; ring
  have hMom_iff : nuNext = imexMomentumVec M dt dx T0 eta nK nuK qK gammaNext nNext phiNext ↔
      c = 0 := ⟨fun heq ↦ (mul_eq_zero.mp (by
      have h0 := hdiff 0; rw [heq, sub_self, hc' 0] at h0; exact h0.symm)).resolve_left
      (div_ne_zero hdt (pow_ne_zero 2 hM)),
    fun hcz ↦ funext fun i ↦ by rw [← sub_eq_zero, hdiff i, hc' i, hcz, mul_zero]⟩
  rw [solvesFullyDiscreteIMEX_iff, ← imexMomentumVec_def, and_iff_right h2x2, hMom_iff, hc_zero_iff]

private lemma exists_staggeredGrad_eq_of_sum_zero {N : ℕ} [NeZero N] {dx : ℝ} (hdx : dx ≠ 0)
    {G : ZMod N → ℝ} (hsum : ∑ i : ZMod N, G i = 0) : ∃ L : ZMod N → ℝ, staggeredGrad dx L = G := by
  let S : ℕ → ℝ := fun k ↦ ∑ r ∈ Finset.range k, dx * G (r : ZMod N)
  refine ⟨fun i ↦ S i.val, funext fun i ↦ ?_⟩; rw [staggeredGrad_apply]
  have huniv : ∑ r ∈ Finset.range N, G (r : ZMod N) = ∑ j : ZMod N, G j :=
    Finset.sum_bij (fun (r : ℕ) _ ↦ (r : ZMod N)) (fun _ _ ↦ Finset.mem_univ _)
      (fun a ha b hb h ↦ by simpa [ZMod.val_natCast_of_lt (Finset.mem_range.mp ha),
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)] using congrArg ZMod.val h)
      (fun j _ ↦ ⟨j.val, Finset.mem_range.mpr (ZMod.val_lt j), ZMod.natCast_zmod_val j⟩)
      (fun _ _ ↦ rfl)
  have hSN : S N = 0 := by dsimp only [S]; rw [← Finset.mul_sum, huniv, hsum, mul_zero]
  have hdiff : S (i.val + 1) - S i.val = dx * G i := by
    dsimp only [S]; rw [Finset.sum_range_succ, ZMod.natCast_zmod_val]; ring
  have hcast : i + 1 = ((i.val + 1 : ℕ) : ZMod N) := by
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  rcases Nat.lt_or_eq_of_le (ZMod.val_lt i) with hstep | heq
  · rw [hcast, ZMod.val_natCast_of_lt hstep, hdiff, mul_div_cancel_left₀ _ hdx]
  · have h0 : (i + 1 : ZMod N) = 0 := by rw [hcast, ← Nat.succ_eq_add_one, heq, ZMod.natCast_self]
    have hS0 : S 0 = 0 := by simp [S]
    have hSi : S i.val = -(dx * G i) := by rw [← heq, Nat.succ_eq_add_one] at hSN; linarith
    rw [h0, ZMod.val_zero, hS0, hSi, zero_sub, neg_neg, mul_div_cancel_left₀ _ hdx]

/-- Converse periodic lifting: under `M ≠ 0, dt ≠ 0, dx ≠ 0, η ≠ 0`, a solution of
`SolvesFullyDiscreteIMEX` lifts to `SolvesFullyDiscreteAPPost` iff circulation vanishes. -/
theorem solvesFullyDiscreteIMEX_exists_APPost_iff_periodic {N : ℕ} [NeZero N] {M dt dx lam eta T0 :
    ℝ} (hM : M ≠ 0) (hdt : dt ≠ 0) (hdx : dx ≠ 0) (heta : eta ≠ 0)
    {nI nK nuK qK gammaNext nNext phiNext nuNext : ZMod N → ℝ}
    (hIMEX : SolvesFullyDiscreteIMEX M dt dx lam eta T0 nI nK nuK qK gammaNext nNext phiNext
      nuNext) : (∃ LNext : ZMod N → ℝ, SolvesFullyDiscreteAPPost M dt dx lam eta T0 nI nK nuK qK
        gammaNext LNext nNext phiNext nuNext) ↔
      ∑ i : ZMod N, faceAvg nK i * staggeredGrad dx phiNext i = 0 := by
  refine ⟨fun ⟨LNext, hPost⟩ ↦
      (solvesFullyDiscreteAPPost_iff_IMEX_periodic hM hdt hdx heta hPost).mp hIMEX, fun hcirc ↦ ?_⟩
  let G : ZMod N → ℝ := -(T0 • staggeredGrad dx nK) - (1 / M ^ 2) • (((1 - M ^ 2) * T0) •
    staggeredGrad dx nNext - eta • (faceAvg nK * staggeredGrad dx phiNext) + staggeredGrad dx
      gammaNext)
  have hsumG : ∑ i : ZMod N, G i = 0 := by
    simp only [G, Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, Pi.mul_apply,
      smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, sum_staggeredGrad_eq_zero, hcirc]; ring
  rcases exists_staggeredGrad_eq_of_sum_zero hdx hsumG with ⟨LNext, hLNext⟩
  rw [solvesFullyDiscreteIMEX_iff] at hIMEX; rcases hIMEX with ⟨h2x2, hMomIMEX⟩
  refine ⟨LNext, ?_⟩; rw [solvesFullyDiscreteAPPost_iff]; refine ⟨h2x2, ?_, ?_⟩
  · rw [reducedBlock2x2_mulVec_iff] at h2x2; ext i; have h2i := congr_fun h2x2.1 i
    have hneg : -(T0 • staggeredGrad dx nK) = (-T0) • staggeredGrad dx nK := by ext p; simp
    have hdivL : (-(staggeredLaplacianMatrix N dx) *ᵥ LNext) i = -staggeredDiv1D dx G i := by
      rw [Matrix.neg_mulVec, Pi.neg_apply, staggeredLaplacianMatrix_mulVec, staggeredLaplacian_def,
        hLNext]
    rw [Pi.sub_apply, hdivL, show G = (-T0) • staggeredGrad dx nK - (1 / M ^ 2) •
      (((1 - M ^ 2) * T0) • staggeredGrad dx nNext - eta • (faceAvg nK * staggeredGrad dx phiNext) +
        staggeredGrad dx gammaNext) from by simp only [G, hneg]]
    simp only [staggeredDiv1D_sub, staggeredDiv1D_smul, staggeredDiv1D_add, show faceAvg nK *
      staggeredGrad dx phiNext = fun j ↦ faceAvg nK j * staggeredGrad dx phiNext j from rfl,
      Pi.neg_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, fullyDiscreteRHS1_apply,
      fullyDiscreteRHS2_apply, varCoeffEllipticMatrix_mulVec, varCoeffEllipticOp_apply,
      staggeredLaplacianMatrix_mulVec, staggeredLaplacian_apply] at h2i ⊢
    have hM2 := pow_ne_zero 2 hM; field_simp [hM2] at h2i ⊢; linarith
  · ext i; have hMi := congr_fun hMomIMEX i; have hLi := congr_fun hLNext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul,
      G] at hMi hLi ⊢; rw [hMi, hLi]; have hM2 := pow_ne_zero 2 hM; field_simp [hM2]; ring

/-- **Uniform periodic kernel uniqueness** (`M ∈ [-1, 1]` and `λ ∈ ℝ`, including `(0, 0)`). -/
theorem fullyDiscreteAP_periodic_unique {N : ℕ} [NeZero N] {M dt dx lam eta T0 : ℝ}
    (hdx : dx ≠ 0) (heta : 0 < eta) (hT0 : 0 ≤ T0) (hM : M ∈ Set.Icc (-1 : ℝ) 1)
    {nI nK nuK qK gammaNext L₁ n₁ phi₁ nu₁ L₂ n₂ phi₂ nu₂ : ZMod N → ℝ} (hnK : ∀ i, 0 < nK i)
    (hSol₁ : SolvesFullyDiscreteAP M dt dx lam eta T0 nI nK nuK qK gammaNext L₁ n₁ phi₁ nu₁)
    (hSol₂ : SolvesFullyDiscreteAP M dt dx lam eta T0 nI nK nuK qK gammaNext L₂ n₂ phi₂ nu₂) :
    n₁ = n₂ ∧ nu₁ = nu₂ ∧ (∃ cL, ∀ i, L₁ i - L₂ i = cL) ∧ (∃ cφ, ∀ i, phi₁ i - phi₂ i = cφ) := by
  rw [solvesFullyDiscreteAP_iff] at hSol₁ hSol₂
  have hker : augmentedBlock3x3 (staggeredLaplacianMatrix N dx) (varCoeffEllipticMatrix N dx nK) M
      dt T0 eta lam *ᵥ Sum.elim (L₁ - L₂) (Sum.elim (n₁ - n₂) (phi₁ - phi₂)) = 0 := by
    rw [← show Sum.elim L₁ (Sum.elim n₁ phi₁) - Sum.elim L₂ (Sum.elim n₂ phi₂) = Sum.elim (L₁ - L₂)
        (Sum.elim (n₁ - n₂) (phi₁ - phi₂)) from by ext x; rcases x with i | (i | i) <;> rfl,
      Matrix.mulVec_sub, hSol₁.1, hSol₂.1, sub_self]
  rcases augmentedBlock3x3_periodic_zeroMean_unique N hdx hnK heta hT0
    (by nlinarith [hM.1, hM.2]) hker with ⟨hn_eq, ⟨cL, hcL⟩, hφ_const⟩
  have hgradL : staggeredGrad dx L₁ = staggeredGrad dx L₂ := by
    rw [show L₁ = L₂ + fun _ ↦ cL from funext fun i ↦ by simp [← hcL i],
      staggeredGrad_add, staggeredGrad_const, add_zero]
  exact ⟨sub_eq_zero.mp hn_eq, by rw [hSol₁.2, hSol₂.2, hgradL], ⟨cL, hcL⟩, hφ_const⟩

/-- Uniform `IsUnit` of the `3 × 3` and `2 × 2` block matrices for `M ∈ [-1, 1]` and `λ ∈ ℝ`. -/
theorem fullyDiscreteAP_posDef_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι] {Δ A : Matrix ι ι ℝ}
    (hΔ : (-Δ).PosDef) (hA : (-A).PosDef) {M dt T0 eta lam : ℝ} (heta : 0 < eta) (hT0 : 0 ≤ T0)
    (hM : M ∈ Set.Icc (-1 : ℝ) 1) : IsUnit (augmentedBlock3x3 Δ A M dt T0 eta lam) ∧
      IsUnit (reducedBlock2x2 Δ A M dt T0 eta lam) :=
  have hMsq : M ^ 2 ≤ 1 := by nlinarith [hM.1, hM.2]
  ⟨isUnit_augmentedBlock3x3_of_posDef hΔ hA heta hT0 hMsq,
    isUnit_reducedBlock2x2_of_posDef hΔ hA heta hT0 hMsq⟩

/-- Unconditional `(M, λ) = (0, 0)` `IsUnit` under `(-Δ).PosDef` and `(-A).PosDef`. -/
theorem fullyDiscreteAP_zero_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι] {Δ A : Matrix ι ι ℝ}
    (hΔ : (-Δ).PosDef) (hA : (-A).PosDef) {dt T0 eta : ℝ} (heta : 0 < eta) :
    IsUnit (augmentedBlock3x3 Δ A 0 dt T0 eta 0) ∧ IsUnit (reducedBlock2x2 Δ A 0 dt T0 eta 0) :=
  ⟨isUnit_augmentedBlock3x3_zero hΔ hA heta, isUnit_reducedBlock2x2_zero hA heta⟩

/-- Concrete 1D Dirichlet finite-difference uniform invertibility on `Fin m`. -/
theorem fullyDiscreteAP_dirichlet_isUnit (m : ℕ) {dx M dt T0 eta lam : ℝ} (hdx : dx ≠ 0)
    (heta : 0 < eta) (hT0 : 0 ≤ T0) (hM : M ∈ Set.Icc (-1 : ℝ) 1) {a : Fin (m + 1) → ℝ}
    (ha : ∀ j, 0 < a j) : let Δ := -Matrix.dirichletLaplacian1D m dx
    let A := -((1 / dx ^ 2) •
      (Matrix.diffBidiagMatrix m * Matrix.diagonal a * (Matrix.diffBidiagMatrix m)ᵀ))
    IsUnit (augmentedBlock3x3 Δ A M dt T0 eta lam) ∧
      IsUnit (reducedBlock2x2 Δ A M dt T0 eta lam) := by
  intro Δ A; refine fullyDiscreteAP_posDef_isUnit (Δ := Δ) (A := A) ?_ ?_ heta hT0 hM
  · dsimp only [Δ]; rw [neg_neg]; exact Matrix.posDef_dirichletLaplacian1D m hdx
  · dsimp only [A]; rw [neg_neg]
    exact (Matrix.posDef_diffBidiag_mul_diagonal_mul_transpose m ha).smul (by positivity)

end FullyDiscreteEquivalence

/-! ### 4. Low-Mach Steady Equilibrium Preservation and `1 / M^2` Amplification -/

section LowMachSection42

/-- Steady-state preservation (`\eqref{eq:fully-discrete-block-system}`) uniformly in `M, lam`. -/
theorem steady_equilibrium_preserved_AP {N : ℕ} [NeZero N] (M dt dx lam eta T0 : ℝ) :
    SolvesFullyDiscreteAP M dt dx lam eta T0 (fun _ : ZMod N ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
      0 0 0 (fun _ ↦ 1) 0 (fun _ ↦ 1) := by
  rw [solvesFullyDiscreteAP_iff, augmentedBlock3x3_mulVec_iff]; refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> ext i
  · simp [fullyDiscreteRHS1_apply]
  · simp [staggeredLaplacianMatrix_mulVec, staggeredLaplacian_const, fullyDiscreteRHS2_apply]
  all_goals simp

/-- Steady-state preservation for `SolvesFullyDiscreteAPPost` uniformly for all `M, lam`. -/
theorem steady_equilibrium_preserved_APPost {N : ℕ} [NeZero N] (M dt dx lam eta T0 : ℝ) :
    SolvesFullyDiscreteAPPost M dt dx lam eta T0 (fun _ : ZMod N ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
      0 0 0 (fun _ ↦ 1) 0 (fun _ ↦ 1) :=
  (solvesFullyDiscreteAP_iff_APPost M dt dx lam eta T0 _ _ _ _ _ _ _ _ _).mp
    (steady_equilibrium_preserved_AP M dt dx lam eta T0)

/-- Steady-state preservation for `SolvesFullyDiscreteIMEX` uniformly for all `M, lam`. -/
theorem steady_equilibrium_preserved_IMEX {N : ℕ} [NeZero N] (M dt dx lam eta T0 : ℝ) :
    SolvesFullyDiscreteIMEX M dt dx lam eta T0 (fun _ : ZMod N ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
      0 0 (fun _ ↦ 1) 0 (fun _ ↦ 1) := by
  have hPost := steady_equilibrium_preserved_APPost (N := N) M dt dx lam eta T0
  rw [solvesFullyDiscreteAPPost_iff] at hPost; rw [solvesFullyDiscreteIMEX_iff]
  refine ⟨hPost.1, funext fun i ↦ ?_⟩; simp

/-- Steady-state preservation for the microscopic update `fullyDiscreteMicroSchemeStep`. -/
theorem steady_equilibrium_micro_preserved {Nx Nv : ℕ} (M dt dx dv vMin kappa T0 alphaV : ℝ)
    (alphaX nuEE : ZMod Nx → ℝ) (m0 : Fin (Nv + 2) → ℝ) (i : ZMod Nx) (j : Fin (Nv + 2)) :
    fullyDiscreteMicroSchemeStep M dt dx dv vMin kappa T0 alphaV alphaX nuEE 0 0 0 (fun _ ↦ 1)
      (fun _ ↦ 1) (fun _ ↦ m0) 0 i j = 0 := by
  have hdiv : (fun q : Fin (Nv + 2) ↦ lfSpaceDiv dx alphaX (velNode vMin dv q)
      (fun _ ↦ 0 + m0 q) i) = 0 := funext fun q ↦ by simp [lfSpaceDiv_apply, staggeredDiv1D_apply]
  have hperp : discProjPerp1D dv vMin M T0 1 1 m0 (fun q ↦ lfSpaceDiv dx alphaX
      (velNode vMin dv q) (fun _ ↦ 0 + m0 q) i) j = 0 := by
    rw [hdiv]; simp only [discProjPerp1D_apply, discProj1D_apply, Pi.zero_apply, trapQuad_zero,
      show (fun _ : Fin (Nv + 2) ↦ (0 : ℝ)) = 0 from rfl, mul_zero]; ring
  have hvel : lfVelDiv dv (0 : ℝ) alphaV 0 0 (0 : Fin (Nv + 2) → ℝ) j = 0 := by
    rcases eq_or_ne j 0 with rfl | h0
    · simp [lfVelDiv_zero]
    · rcases eq_or_ne j (Fin.last (Nv + 1)) with rfl | hl
      · simp [lfVelDiv_last]
      · have hj : j = (⟨j.val - 1, by
          have := Nat.pos_of_ne_zero fun h ↦ h0 (Fin.ext h)
          have := lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) fun h ↦ hl (Fin.ext h); omega⟩ :
            Fin Nv).succ.castSucc := by
          ext; simp; have := Nat.pos_of_ne_zero fun h ↦ h0 (Fin.ext h); omega
        rw [hj, lfVelDiv_interior]; simp
  simp only [fullyDiscreteMicroSchemeStep_apply, fullyDiscreteMicroStep_apply, Pi.zero_apply,
    mul_zero, hvel, hperp, sub_zero, zero_div]

/-- Explicit AP / AP-post momentum update operator `\eqref{eq:fully-discrete-momentum}`. -/
noncomputable def apMomentumUpdate {N : ℕ} (dt dx : ℝ) (nuK qK LNext : ZMod N → ℝ) : ZMod N → ℝ :=
  nuK - dt • qK + dt • staggeredGrad dx LNext

theorem apMomentumUpdate_def {N : ℕ} (dt dx : ℝ) (nuK qK LNext : ZMod N → ℝ) :
    apMomentumUpdate dt dx nuK qK LNext = nuK - dt • qK + dt • staggeredGrad dx LNext :=
  funext fun _ ↦ by rw [apMomentumUpdate]

@[simp, grind =] theorem apMomentumUpdate_apply {N : ℕ} (dt dx : ℝ) (nuK qK LNext : ZMod N → ℝ)
    (i : ZMod N) : apMomentumUpdate dt dx nuK qK LNext i =
      nuK i - dt * qK i + dt * staggeredGrad dx LNext i := by
  rw [apMomentumUpdate]; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

/-- **Uniform-in-`M` AP / AP-post solver perturbation bound**:
for any inexact `L̃` with `‖L̃ - L‖_∞ ≤ tol`, `|nũ i - nu i| ≤ dt * (2 / |dx|) * tol`. -/
theorem ap_velocity_perturbation_bound {N : ℕ} {dt dx tol : ℝ} (hdt : 0 ≤ dt) (hdx : dx ≠ 0)
    (nuK qK L Ltilde : ZMod N → ℝ) (htol : ∀ i : ZMod N, |Ltilde i - L i| ≤ tol) (i : ZMod N) :
    |apMomentumUpdate dt dx nuK qK Ltilde i - apMomentumUpdate dt dx nuK qK L i| ≤
      dt * (2 / |dx|) * tol := by
  rw [show apMomentumUpdate dt dx nuK qK Ltilde i - apMomentumUpdate dt dx nuK qK L i = dt *
    (((Ltilde (i + 1) - L (i + 1)) - (Ltilde i - L i)) / dx) from by
      simp only [apMomentumUpdate_apply, staggeredGrad_apply]; ring,
    abs_mul, abs_of_nonneg hdt, abs_div]
  have hnum : |(Ltilde (i + 1) - L (i + 1)) - (Ltilde i - L i)| ≤ 2 * tol :=
    (abs_sub _ _).trans (by linarith [htol (i + 1), htol i])
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum (abs_pos.mpr hdx).le) hdt)
    |>.trans_eq (by ring)

/-- Exact connection of `SolvesFullyDiscreteAP` to the uniform-in-`M` perturbation bound. -/
theorem ap_exact_vs_inexact_momentum_bound {N : ℕ} [NeZero N] {M dt dx lam eta T0 tol : ℝ}
    (hdt : 0 ≤ dt) (hdx : dx ≠ 0) {nI nK nuK qK gammaNext LNext nNext phiNext nuNext Ltilde :
      ZMod N → ℝ} (hAP : SolvesFullyDiscreteAP M dt dx lam eta T0 nI nK nuK qK gammaNext LNext nNext
      phiNext nuNext) (htol : ∀ i : ZMod N, |Ltilde i - LNext i| ≤ tol) (i : ZMod N) :
    |apMomentumUpdate dt dx nuK qK Ltilde i - nuNext i| ≤ dt * (2 / |dx|) * tol := by
  rw [solvesFullyDiscreteAP_iff] at hAP; rw [hAP.2, ← apMomentumUpdate_def dt dx nuK qK LNext]
  exact ap_velocity_perturbation_bound hdt hdx nuK qK LNext Ltilde htol i

/-- Exact perturbation identity for `\eqref{eq:fully-discrete-IMEX-momentum}`. -/
theorem imex_momentum_perturbation_identity {N : ℕ} (M dt dx T0 eta : ℝ)
    (nK nuK qK gammaNext n phi dn dphi : ZMod N → ℝ) (i : ZMod N) :
    imexMomentumVec M dt dx T0 eta nK nuK qK gammaNext (n + dn) (phi + dphi) i -
        imexMomentumVec M dt dx T0 eta nK nuK qK gammaNext n phi i = -(dt / M ^ 2) *
      (((1 - M ^ 2) * T0) * staggeredGrad dx dn i - eta * faceAvg nK i * staggeredGrad dx dphi i) :=
  by simp only [imexMomentumVec_apply, staggeredGrad_add, Pi.add_apply]; ring

/-- **`1 / M^2` IMEX perturbation amplification**: `(δn, δφ)` enters IMEX scaled by `dt / M^2`. -/
theorem imex_velocity_perturbation_amplification {N : ℕ} {M : ℝ} (hM : M ≠ 0) (dt dx T0 eta : ℝ)
    (nK nuK qK gammaNext n phi dn dphi : ZMod N → ℝ) (i : ZMod N) :
    |imexMomentumVec M dt dx T0 eta nK nuK qK gammaNext (n + dn) (phi + dphi) i -
        imexMomentumVec M dt dx T0 eta nK nuK qK gammaNext n phi i| ≥
      (|dt| / M ^ 2) * (|(1 - M ^ 2) * T0| * |staggeredGrad dx dn i| -
        |eta * faceAvg nK i * staggeredGrad dx dphi i|) := by
  rw [imex_momentum_perturbation_identity, abs_mul, abs_neg, abs_div, abs_pow, sq_abs]
  have hrev := abs_sub_abs_le_abs_sub (((1 - M ^ 2) * T0) * staggeredGrad dx dn i)
    (eta * faceAvg nK i * staggeredGrad dx dphi i)
  rw [abs_mul] at hrev
  exact mul_le_mul_of_nonneg_left hrev (div_nonneg (abs_nonneg dt) (sq_pos_iff.mpr hM).le)

/-- Pure density-residual amplification lower bound in IMEX (`δφ = 0`, `M^2 ≤ 1 / 2`). -/
theorem imex_velocity_density_amplification {N : ℕ} {M dt dx T0 : ℝ} (hM : M ≠ 0) (hdt : 0 ≤ dt)
    (hT0 : 0 < T0) (hM2 : M ^ 2 ≤ 1 / 2) (eta : ℝ) (nK nuK qK gammaNext n phi dn : ZMod N → ℝ)
    (i : ZMod N) : |imexMomentumVec M dt dx T0 eta nK nuK qK gammaNext (n + dn) phi i -
      imexMomentumVec M dt dx T0 eta nK nuK qK gammaNext n phi i| ≥
        (T0 / 2) * (dt / M ^ 2) * |staggeredGrad dx dn i| := by
  have hbase := imex_velocity_perturbation_amplification hM dt dx T0 eta nK nuK qK gammaNext
    n phi dn 0 i; simp only [add_zero, staggeredGrad_zero, Pi.zero_apply, mul_zero, abs_zero,
    sub_zero, abs_of_nonneg hdt] at hbase
  have hc : T0 / 2 ≤ |(1 - M ^ 2) * T0| := by rw [abs_of_pos (mul_pos (by linarith) hT0)]; nlinarith
  refine le_trans ?_ hbase; rw [show (T0 / 2) * (dt / M ^ 2) * |staggeredGrad dx dn i| =
    (dt / M ^ 2) * ((T0 / 2) * |staggeredGrad dx dn i|) by ring]; gcongr

private lemma one_ne_zero_zmod {N : ℕ} (hN : 2 ≤ N) : (1 : ZMod N) ≠ 0 := fun h ↦ by
  have hv := congr_arg ZMod.val h
  rw [ZMod.val_zero, ← Nat.cast_one, ZMod.val_natCast_of_lt (by omega)] at hv; omega

/-- Concrete Mach-dependent tolerance witness on `ZMod N` (`2 ≤ N`): `δn_i = M δ_{i,0}` yields
`O(1/M)` blowup as `M → 0^+`, while `δn_i = M^2 δ_{i,0}` leaves floor `(T0 / 2) * (dt / |dx|)`. -/
theorem imex_mach_tolerance_blowup_witness {N : ℕ} (hN : 2 ≤ N) {dt dx T0 : ℝ} (hdt : 0 < dt)
    (hdx : dx ≠ 0) (hT0 : 0 < T0) (eta : ℝ) (nK nuK qK gammaNext n phi : ZMod N → ℝ) :
    (∀ M : ℝ, 0 < M → M ^ 2 ≤ 1 / 2 → let dnRel : ZMod N → ℝ := fun i ↦ if i = 0 then M else 0
      (∀ i, |dnRel i| ≤ M) ∧ |imexMomentumVec M dt dx T0 eta nK nuK qK gammaNext (n + dnRel) phi 0 -
        imexMomentumVec M dt dx T0 eta nK nuK qK gammaNext n phi 0| ≥
          (T0 / 2) * (dt / |dx|) * (1 / M)) ∧
    Tendsto (fun M : ℝ ↦ let dnRel : ZMod N → ℝ := fun i ↦ if i = 0 then M else 0
      |imexMomentumVec M dt dx T0 eta nK nuK qK gammaNext (n + dnRel) phi 0 -
        imexMomentumVec M dt dx T0 eta nK nuK qK gammaNext n phi 0|) (𝓝[>] 0) atTop ∧
    (∀ M : ℝ, M ≠ 0 → M ^ 2 ≤ 1 / 2 → let dnAbs : ZMod N → ℝ := fun i ↦ if i = 0 then M ^ 2 else 0
      (∀ i, |dnAbs i| ≤ M ^ 2) ∧ |imexMomentumVec M dt dx T0 eta nK nuK qK gammaNext (n + dnAbs)
        phi 0 - imexMomentumVec M dt dx T0 eta nK nuK qK gammaNext n phi 0| ≥
          (T0 / 2) * (dt / |dx|)) := by
  have h10 := one_ne_zero_zmod hN; have hdx_pos := abs_pos.mpr hdx
  have hgrad_delta : ∀ c : ℝ, |staggeredGrad dx (fun i : ZMod N ↦ if i = 0 then c else 0) 0| =
      |c| / |dx| := fun c ↦ by simp only [staggeredGrad_apply, zero_add, ite_true,
    ite_eq_right_iff.mpr (fun h ↦ (h10 h).elim), zero_sub, abs_div, abs_neg]
  have hamp_delta : ∀ {M c : ℝ}, M ≠ 0 → M ^ 2 ≤ 1 / 2 → 0 ≤ c →
      |imexMomentumVec M dt dx T0 eta nK nuK qK gammaNext (n + fun i ↦ if i = 0 then c else 0)
        phi 0 - imexMomentumVec M dt dx T0 eta nK nuK qK gammaNext n phi 0| ≥
          (T0 / 2) * (dt / |dx|) * (c / M ^ 2) := fun {M c} hM hM2 hc ↦ by
    have hamp := imex_velocity_density_amplification hM hdt.le hT0 hM2 eta nK nuK qK gammaNext n
      phi (fun i ↦ if i = 0 then c else 0) 0 (dx := dx)
    rw [hgrad_delta c, abs_of_nonneg hc] at hamp; exact hamp.trans_eq' (by ring)
  refine ⟨fun M hM hM2 ↦ ⟨fun i ↦ by dsimp only; split_ifs <;> simp [hM.le, abs_of_pos hM],
    (hamp_delta hM.ne' hM2 hM.le).trans_eq' (by have := hM.ne'; field_simp)⟩,
    tendsto_atTop_mono' (𝓝[>] 0) ?_ (Tendsto.const_mul_atTop (mul_pos (half_pos hT0)
      (div_pos hdt hdx_pos)) tendsto_inv_nhdsGT_zero),
    fun M hM hM2 ↦ ⟨fun i ↦ by dsimp only; split_ifs <;> simp [sq_nonneg M],
      (hamp_delta hM hM2 (sq_nonneg M)).trans_eq' (by have h2 := pow_ne_zero 2 hM; field_simp)⟩⟩
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with M hM
  exact (hamp_delta hM.1.ne' (by nlinarith [hM.1, hM.2]) hM.1.le).trans_eq'
    (by have := hM.1.ne'; field_simp)

end LowMachSection42

end Papers.arxiv_2608_07197
