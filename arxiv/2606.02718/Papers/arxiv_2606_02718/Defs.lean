module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul C. W. Davies, Damien A. Easson,
   "Resonant delay in a stationary quantum clock: Lifting the threshold mask", arXiv:2606.02718
   (v1), https://arxiv.org/abs/2606.02718v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import PaperLib.Analysis.Spectral.TitchmarshWeyl.Fundamental
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Shared Definitions for Stationary Quantum Clock Threshold Theory

Foundational definitions and API lemmas for the stationary Salecker--Wigner--Peres (SWP) quantum
clock, Cauchy-data transfer matrices for compactly supported one-dimensional Schrödinger potentials
via `TitchmarshWeyl` fundamental solutions (`PaperLib.Analysis.Spectral.TitchmarshWeyl`),
phase branches and branch-independent phase derivatives, and the analytically solvable square-well,
square-barrier, barrier--well--barrier cavity, and two-step attractive well models.

## Main declarations

* `Papers.arxiv_2606_02718.IsCompactPotential`: compactly supported `L¹` potentials on `[0, L]`
  paired with canonical `TitchmarshWeyl.IsSchrodingerSolOn` solutions of `-ψ'' + V ψ = E ψ`.
* `Papers.arxiv_2606_02718.transferMatrix`, `Papers.arxiv_2606_02718.scattDenom`,
  `Papers.arxiv_2606_02718.transFactor`, `Papers.arxiv_2606_02718.transAmp`,
  `Papers.arxiv_2606_02718.reflAmp`: Cauchy-data transfer matrix built from canonical
  `TitchmarshWeyl.{thetaSol, thetaDeriv, phiSol, phiDeriv}` fundamental solutions and
  left-incidence scattering amplitudes.
* `Papers.arxiv_2606_02718.thrLength`, `Papers.arxiv_2606_02718.excZeroTrans`,
  `Papers.arxiv_2606_02718.excThrLength`: generic and exceptional threshold lengths and
  zero-energy transmission value.
* `Papers.arxiv_2606_02718.IsPhaseBranch`, `Papers.arxiv_2606_02718.phaseDeriv`,
  `Papers.arxiv_2606_02718.peresClock`, `Papers.arxiv_2606_02718.subPeresClock`,
  `Papers.arxiv_2606_02718.wignerDelay`: stationary clock observables.
* Square-well, square-barrier, barrier--well--barrier cavity, and two-step well definitions.

## Source correspondence

* `main.tex` (`arXiv:2606.02718v1`):
  Sections `\ref{sec:model}`--`\ref{sec:numerics}` and Appendix `\ref{app:low-energy}`.

## Formalization Notes

None in this definitions module; see `README.md#formalization-notes` for the cavity
free-phase convention note in Section `\ref{sec:bwb}`.
-/

namespace Papers.arxiv_2606_02718

public section

open Complex MeasureTheory Set

/-! ### Compactly Supported Potentials -/

/-- A real potential `V : ℝ → ℝ` is compactly supported in `[0, L]` (`0 ≤ L`) and locally
integrable if `V` is integrable on `[0, L]` and vanishes outside `[0, L]`. -/
def IsCompactPotential (L : ℝ) (V : ℝ → ℝ) : Prop :=
  0 ≤ L ∧ IntegrableOn V (Icc 0 L) volume ∧ ∀ x, x ∉ Icc 0 L → V x = 0

/-- Definitional characterization of `IsCompactPotential`. -/
@[simp, grind =]
theorem isCompactPotential_iff {L : ℝ} {V : ℝ → ℝ} :
    IsCompactPotential L V ↔
      0 ≤ L ∧ IntegrableOn V (Icc 0 L) volume ∧ ∀ x, x ∉ Icc 0 L → V x = 0 := by
  rfl

/-- Nonnegativity of the support length `L` for a compactly supported potential. -/
theorem IsCompactPotential.nonneg {L : ℝ} {V : ℝ → ℝ} (hV : IsCompactPotential L V) : 0 ≤ L :=
  hV.1

/-- Integrability of `V` on `[0, L]`. -/
theorem IsCompactPotential.integrableOn {L : ℝ} {V : ℝ → ℝ} (hV : IsCompactPotential L V) :
    IntegrableOn V (Icc 0 L) volume :=
  hV.2.1

/-- Vanishing of `V` outside `[0, L]`. -/
theorem IsCompactPotential.eq_zero_of_notMem {L : ℝ} {V : ℝ → ℝ}
    (hV : IsCompactPotential L V) {x : ℝ} (hx : x ∉ Icc 0 L) : V x = 0 :=
  hV.2.2 x hx

/-! ### Cauchy-Data Transfer Matrix via `TitchmarshWeyl` Fundamental Solutions -/

/-- Complex spectral-parameter `(0, 0)` transfer-matrix entry `A_ℂ(L, V, λ) = θ(L, λ)`. -/
noncomputable def transferEntryAC (L : ℝ) (V : ℝ → ℝ) (lam : ℂ) : ℂ :=
  TitchmarshWeyl.thetaSol V 0 lam L

theorem transferEntryAC_def (L : ℝ) (V : ℝ → ℝ) :
    transferEntryAC L V = fun lam ↦ TitchmarshWeyl.thetaSol V 0 lam L := by rfl

@[simp, grind =]
theorem transferEntryAC_apply (L : ℝ) (V : ℝ → ℝ) (lam : ℂ) :
    transferEntryAC L V lam = TitchmarshWeyl.thetaSol V 0 lam L := by rfl

/-- Complex spectral-parameter `(0, 1)` transfer-matrix entry `B_ℂ(L, V, λ) = φ(L, λ)`. -/
noncomputable def transferEntryBC (L : ℝ) (V : ℝ → ℝ) (lam : ℂ) : ℂ :=
  TitchmarshWeyl.phiSol V 0 lam L

theorem transferEntryBC_def (L : ℝ) (V : ℝ → ℝ) :
    transferEntryBC L V = fun lam ↦ TitchmarshWeyl.phiSol V 0 lam L := by rfl

@[simp, grind =]
theorem transferEntryBC_apply (L : ℝ) (V : ℝ → ℝ) (lam : ℂ) :
    transferEntryBC L V lam = TitchmarshWeyl.phiSol V 0 lam L := by rfl

/-- Complex spectral-parameter `(1, 0)` transfer-matrix entry `C_ℂ(L, V, λ) = θ'(L, λ)`. -/
noncomputable def transferEntryCC (L : ℝ) (V : ℝ → ℝ) (lam : ℂ) : ℂ :=
  TitchmarshWeyl.thetaDeriv V 0 lam L

theorem transferEntryCC_def (L : ℝ) (V : ℝ → ℝ) :
    transferEntryCC L V = fun lam ↦ TitchmarshWeyl.thetaDeriv V 0 lam L := by rfl

@[simp, grind =]
theorem transferEntryCC_apply (L : ℝ) (V : ℝ → ℝ) (lam : ℂ) :
    transferEntryCC L V lam = TitchmarshWeyl.thetaDeriv V 0 lam L := by rfl

/-- Complex spectral-parameter `(1, 1)` transfer-matrix entry `D_ℂ(L, V, λ) = φ'(L, λ)`. -/
noncomputable def transferEntryDC (L : ℝ) (V : ℝ → ℝ) (lam : ℂ) : ℂ :=
  TitchmarshWeyl.phiDeriv V 0 lam L

theorem transferEntryDC_def (L : ℝ) (V : ℝ → ℝ) :
    transferEntryDC L V = fun lam ↦ TitchmarshWeyl.phiDeriv V 0 lam L := by rfl

@[simp, grind =]
theorem transferEntryDC_apply (L : ℝ) (V : ℝ → ℝ) (lam : ℂ) :
    transferEntryDC L V lam = TitchmarshWeyl.phiDeriv V 0 lam L := by rfl

/-- Real Cauchy-data transfer-matrix entry `A(k) = u(L, k)`. -/
noncomputable def transferA (L : ℝ) (V : ℝ → ℝ) (k : ℝ) : ℝ :=
  (transferEntryAC L V ((k : ℂ) ^ 2)).re

theorem transferA_def (L : ℝ) (V : ℝ → ℝ) :
    transferA L V = fun k : ℝ ↦ (transferEntryAC L V ((k : ℂ) ^ 2)).re := by rfl

@[simp, grind =]
theorem transferA_apply (L : ℝ) (V : ℝ → ℝ) (k : ℝ) :
    transferA L V k = (transferEntryAC L V ((k : ℂ) ^ 2)).re := by rfl

/-- Real Cauchy-data transfer-matrix entry `B(k) = v(L, k)`. -/
noncomputable def transferB (L : ℝ) (V : ℝ → ℝ) (k : ℝ) : ℝ :=
  (transferEntryBC L V ((k : ℂ) ^ 2)).re

theorem transferB_def (L : ℝ) (V : ℝ → ℝ) :
    transferB L V = fun k : ℝ ↦ (transferEntryBC L V ((k : ℂ) ^ 2)).re := by rfl

@[simp, grind =]
theorem transferB_apply (L : ℝ) (V : ℝ → ℝ) (k : ℝ) :
    transferB L V k = (transferEntryBC L V ((k : ℂ) ^ 2)).re := by rfl

/-- Real Cauchy-data transfer-matrix entry `C(k) = u'(L, k)`. -/
noncomputable def transferC (L : ℝ) (V : ℝ → ℝ) (k : ℝ) : ℝ :=
  (transferEntryCC L V ((k : ℂ) ^ 2)).re

theorem transferC_def (L : ℝ) (V : ℝ → ℝ) :
    transferC L V = fun k : ℝ ↦ (transferEntryCC L V ((k : ℂ) ^ 2)).re := by rfl

@[simp, grind =]
theorem transferC_apply (L : ℝ) (V : ℝ → ℝ) (k : ℝ) :
    transferC L V k = (transferEntryCC L V ((k : ℂ) ^ 2)).re := by rfl

/-- Real Cauchy-data transfer-matrix entry `D(k) = v'(L, k)`. -/
noncomputable def transferD (L : ℝ) (V : ℝ → ℝ) (k : ℝ) : ℝ :=
  (transferEntryDC L V ((k : ℂ) ^ 2)).re

theorem transferD_def (L : ℝ) (V : ℝ → ℝ) :
    transferD L V = fun k : ℝ ↦ (transferEntryDC L V ((k : ℂ) ^ 2)).re := by rfl

@[simp, grind =]
theorem transferD_apply (L : ℝ) (V : ℝ → ℝ) (k : ℝ) :
    transferD L V k = (transferEntryDC L V ((k : ℂ) ^ 2)).re := by rfl

/-- Cauchy-data transfer matrix `T(k) = [[A(k), B(k)], [C(k), D(k)]]` mapping `(ψ(0), ψ'(0))`
to `(ψ(L), ψ'(L))`. -/
noncomputable def transferMatrix (L : ℝ) (V : ℝ → ℝ) (k : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => transferA L V k
    | 0, 1 => transferB L V k
    | 1, 0 => transferC L V k
    | 1, 1 => transferD L V k

theorem transferMatrix_def (L : ℝ) (V : ℝ → ℝ) :
    transferMatrix L V = fun k : ℝ ↦
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => transferA L V k
        | 0, 1 => transferB L V k
        | 1, 0 => transferC L V k
        | 1, 1 => transferD L V k := by rfl

@[simp, grind =]
theorem transferMatrix_apply (L : ℝ) (V : ℝ → ℝ) (k : ℝ) (i j : Fin 2) :
    transferMatrix L V k i j =
      match i, j with
      | 0, 0 => transferA L V k
      | 0, 1 => transferB L V k
      | 1, 0 => transferC L V k
      | 1, 1 => transferD L V k := by rfl

/-- Scattering denominator `Δ(k) = i k (A(k) + D(k)) + k² B(k) - C(k)`. -/
noncomputable def scattDenom (L : ℝ) (V : ℝ → ℝ) (k : ℝ) : ℂ :=
  I * (k : ℂ) * ((transferA L V k : ℂ) + (transferD L V k : ℂ)) +
    (k : ℂ) ^ 2 * (transferB L V k : ℂ) - (transferC L V k : ℂ)

theorem scattDenom_def (L : ℝ) (V : ℝ → ℝ) :
    scattDenom L V = fun k : ℝ ↦
      I * (k : ℂ) * ((transferA L V k : ℂ) + (transferD L V k : ℂ)) +
        (k : ℂ) ^ 2 * (transferB L V k : ℂ) - (transferC L V k : ℂ) := by rfl

@[simp, grind =]
theorem scattDenom_apply (L : ℝ) (V : ℝ → ℝ) (k : ℝ) :
    scattDenom L V k =
      I * (k : ℂ) * ((transferA L V k : ℂ) + (transferD L V k : ℂ)) +
        (k : ℂ) ^ 2 * (transferB L V k : ℂ) - (transferC L V k : ℂ) := by rfl

/-- Phase-restored transmission factor `t(k) exp(i k L) = 2 i k / Δ(k)`. -/
noncomputable def transFactor (L : ℝ) (V : ℝ → ℝ) (k : ℝ) : ℂ :=
  (2 * I * (k : ℂ)) / scattDenom L V k

theorem transFactor_def (L : ℝ) (V : ℝ → ℝ) :
    transFactor L V = fun k : ℝ ↦ (2 * I * (k : ℂ)) / scattDenom L V k := by rfl

@[simp, grind =]
theorem transFactor_apply (L : ℝ) (V : ℝ → ℝ) (k : ℝ) :
    transFactor L V k = (2 * I * (k : ℂ)) / scattDenom L V k := by rfl

/-- Left-incidence transmission amplitude `t(k) = (2 i k / Δ(k)) exp(-i k L)`. -/
noncomputable def transAmp (L : ℝ) (V : ℝ → ℝ) (k : ℝ) : ℂ :=
  transFactor L V k * exp (-I * (k : ℂ) * (L : ℂ))

theorem transAmp_def (L : ℝ) (V : ℝ → ℝ) :
    transAmp L V = fun k : ℝ ↦ transFactor L V k * exp (-I * (k : ℂ) * (L : ℂ)) := by rfl

@[simp, grind =]
theorem transAmp_apply (L : ℝ) (V : ℝ → ℝ) (k : ℝ) :
    transAmp L V k = transFactor L V k * exp (-I * (k : ℂ) * (L : ℂ)) := by rfl

/-- Left-incidence reflection amplitude `r(k) = (k² B(k) + C(k) - i k (A(k) - D(k))) / Δ(k)`. -/
noncomputable def reflAmp (L : ℝ) (V : ℝ → ℝ) (k : ℝ) : ℂ :=
  ((k : ℂ) ^ 2 * (transferB L V k : ℂ) + (transferC L V k : ℂ) -
    I * (k : ℂ) * ((transferA L V k : ℂ) - (transferD L V k : ℂ))) / scattDenom L V k

theorem reflAmp_def (L : ℝ) (V : ℝ → ℝ) :
    reflAmp L V = fun k : ℝ ↦
      ((k : ℂ) ^ 2 * (transferB L V k : ℂ) + (transferC L V k : ℂ) -
        I * (k : ℂ) * ((transferA L V k : ℂ) - (transferD L V k : ℂ))) / scattDenom L V k := by
  rfl

@[simp, grind =]
theorem reflAmp_apply (L : ℝ) (V : ℝ → ℝ) (k : ℝ) :
    reflAmp L V k =
      ((k : ℂ) ^ 2 * (transferB L V k : ℂ) + (transferC L V k : ℂ) -
        I * (k : ℂ) * ((transferA L V k : ℂ) - (transferD L V k : ℂ))) / scattDenom L V k := by rfl

/-- Generic threshold length `ℓ_thr := -(A₀ + D₀) / (2 C₀)`. -/
noncomputable def thrLength (L : ℝ) (V : ℝ → ℝ) : ℝ :=
  -(transferA L V 0 + transferD L V 0) / (2 * transferC L V 0)

theorem thrLength_def (L : ℝ) (V : ℝ → ℝ) :
    thrLength L V = -(transferA L V 0 + transferD L V 0) / (2 * transferC L V 0) := by rfl

/-- Zero-energy exceptional transmission value `t₀ := 2 / (A₀ + D₀)`. -/
noncomputable def excZeroTrans (L : ℝ) (V : ℝ → ℝ) : ℝ :=
  2 / (transferA L V 0 + transferD L V 0)

theorem excZeroTrans_def (L : ℝ) (V : ℝ → ℝ) :
    excZeroTrans L V = 2 / (transferA L V 0 + transferD L V 0) := by rfl

/-- Second-order Taylor coefficient `C₂` of `k ↦ C(k)` (`dC_ℂ/dλ(0)`). -/
noncomputable def transferC2 (L : ℝ) (V : ℝ → ℝ) : ℝ :=
  (deriv (transferEntryCC L V) 0).re

theorem transferC2_def (L : ℝ) (V : ℝ → ℝ) :
    transferC2 L V = (deriv (transferEntryCC L V) 0).re := by rfl

/-- Exceptional threshold length `ℓ̃_thr := -(B₀ - C₂) / (2 (A₀ + D₀))`. -/
noncomputable def excThrLength (L : ℝ) (V : ℝ → ℝ) : ℝ :=
  -(transferB L V 0 - transferC2 L V) / (2 * (transferA L V 0 + transferD L V 0))

theorem excThrLength_def (L : ℝ) (V : ℝ → ℝ) :
    excThrLength L V =
      -(transferB L V 0 - transferC2 L V) / (2 * (transferA L V 0 + transferD L V 0)) := by rfl

/-! ### Phase Branches and Stationary Quantum Clock Observables -/

/-- A real function `δ` is a continuous phase branch of a complex amplitude `w` on `s ⊆ ℝ` if
`δ` is continuous on `s` and `exp (I * δ E) = w E / ‖w E‖` for every `E ∈ s`. -/
def IsPhaseBranch (w : ℝ → ℂ) (δ : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ContinuousOn δ s ∧ ∀ E ∈ s, exp (I * (δ E : ℂ)) = w E / (‖w E‖ : ℂ)

/-- Definitional characterization of `IsPhaseBranch`. -/
@[simp, grind =]
theorem isPhaseBranch_iff {w : ℝ → ℂ} {δ : ℝ → ℝ} {s : Set ℝ} :
    IsPhaseBranch w δ s ↔
      ContinuousOn δ s ∧ ∀ E ∈ s, exp (I * (δ E : ℂ)) = w E / (‖w E‖ : ℂ) := by
  rfl

/-- Branch-independent logarithmic phase derivative `Im (w'(E) / w(E))`, agreeing with `dδ/dE`
along any continuous phase branch of a differentiable nonzero amplitude `w`. -/
noncomputable def phaseDeriv (w : ℝ → ℂ) (E : ℝ) : ℝ :=
  (deriv w E / w E).im

theorem phaseDeriv_def (w : ℝ → ℂ) :
    phaseDeriv w = fun E ↦ (deriv w E / w E).im := by rfl

@[simp, grind =]
theorem phaseDeriv_apply (w : ℝ → ℂ) (E : ℝ) :
    phaseDeriv w E = (deriv w E / w E).im := by rfl

/-- Raw stationary Salecker--Wigner--Peres clock time `τ_P(E)` for a compactly supported
potential `V` on `[0, L]`. -/
noncomputable def peresClock (L : ℝ) (V : ℝ → ℝ) (E : ℝ) : ℝ :=
  phaseDeriv (fun e ↦ transFactor L V (Real.sqrt e)) E

theorem peresClock_def (L : ℝ) (V : ℝ → ℝ) :
    peresClock L V = fun E ↦ phaseDeriv (fun e ↦ transFactor L V (Real.sqrt e)) E := by rfl

@[simp, grind =]
theorem peresClock_apply (L : ℝ) (V : ℝ → ℝ) (E : ℝ) :
    peresClock L V E = phaseDeriv (fun e ↦ transFactor L V (Real.sqrt e)) E := by rfl

/-- Generic threshold-subtracted stationary clock time `τ_sub(E) := τ_P(E) + ℓ_thr / √E`. -/
noncomputable def subPeresClock (L : ℝ) (V : ℝ → ℝ) (E : ℝ) : ℝ :=
  peresClock L V E + thrLength L V / Real.sqrt E

theorem subPeresClock_def (L : ℝ) (V : ℝ → ℝ) :
    subPeresClock L V = fun E ↦ peresClock L V E + thrLength L V / Real.sqrt E := by rfl

@[simp, grind =]
theorem subPeresClock_apply (L : ℝ) (V : ℝ → ℝ) (E : ℝ) :
    subPeresClock L V E = peresClock L V E + thrLength L V / Real.sqrt E := by rfl

/-- Transmission Wigner phase delay `τ_W(E) := d/dE arg t(E)`. -/
noncomputable def wignerDelay (L : ℝ) (V : ℝ → ℝ) (E : ℝ) : ℝ :=
  phaseDeriv (fun e ↦ transAmp L V (Real.sqrt e)) E

theorem wignerDelay_def (L : ℝ) (V : ℝ → ℝ) :
    wignerDelay L V = fun E ↦ phaseDeriv (fun e ↦ transAmp L V (Real.sqrt e)) E := by rfl

@[simp, grind =]
theorem wignerDelay_apply (L : ℝ) (V : ℝ → ℝ) (E : ℝ) :
    wignerDelay L V E = phaseDeriv (fun e ↦ transAmp L V (Real.sqrt e)) E := by rfl

/-! ### Square-Well and Square-Barrier Models -/

/-- Attractive square-well potential `V(x) = -V₀` for `0 < x < a` and `0` otherwise. -/
noncomputable def squareWellPotential (V₀ a x : ℝ) : ℝ :=
  if x ∈ Ioo 0 a then -V₀ else 0

theorem squareWellPotential_def (V₀ a : ℝ) :
    squareWellPotential V₀ a = fun x ↦ if x ∈ Ioo 0 a then -V₀ else 0 := by rfl

@[simp, grind =]
theorem squareWellPotential_apply (V₀ a x : ℝ) :
    squareWellPotential V₀ a x = if x ∈ Ioo 0 a then -V₀ else 0 := by rfl

/-- Positive square-barrier potential `V(x) = U` for `0 < x < a` and `0` otherwise. -/
noncomputable def squareBarrierPotential (U a x : ℝ) : ℝ :=
  if x ∈ Ioo 0 a then U else 0

theorem squareBarrierPotential_def (U a : ℝ) :
    squareBarrierPotential U a = fun x ↦ if x ∈ Ioo 0 a then U else 0 := by rfl

@[simp, grind =]
theorem squareBarrierPotential_apply (U a x : ℝ) :
    squareBarrierPotential U a x = if x ∈ Ioo 0 a then U else 0 := by rfl

/-- Exterior wave number `k = √E`. -/
noncomputable def swWaveK (E : ℝ) : ℝ :=
  Real.sqrt E

@[simp, grind =]
theorem swWaveK_apply (E : ℝ) : swWaveK E = Real.sqrt E := by rfl

/-- Interior square-well wave number `q = √(E + V₀)`. -/
noncomputable def swWaveQ (V₀ E : ℝ) : ℝ :=
  Real.sqrt (E + V₀)

@[simp, grind =]
theorem swWaveQ_apply (V₀ E : ℝ) : swWaveQ V₀ E = Real.sqrt (E + V₀) := by rfl

/-- Zero-energy interior wave number `κ = √V₀`. -/
noncomputable def swKappa (V₀ : ℝ) : ℝ :=
  Real.sqrt V₀

@[simp, grind =]
theorem swKappa_apply (V₀ : ℝ) : swKappa V₀ = Real.sqrt V₀ := by rfl

/-- Phase-restored square-well transmission factor `t(E) exp(i k a)`. -/
noncomputable def swTransFactor (V₀ a E : ℝ) : ℂ :=
  (Complex.cos ((swWaveQ V₀ E * a : ℝ) : ℂ) -
    I * (((swWaveK E ^ 2 + swWaveQ V₀ E ^ 2) / (2 * swWaveK E * swWaveQ V₀ E) : ℝ) : ℂ) *
      Complex.sin ((swWaveQ V₀ E * a : ℝ) : ℂ))⁻¹

theorem swTransFactor_def (V₀ a : ℝ) :
    swTransFactor V₀ a = fun E ↦
      (Complex.cos ((swWaveQ V₀ E * a : ℝ) : ℂ) -
        I * (((swWaveK E ^ 2 + swWaveQ V₀ E ^ 2) / (2 * swWaveK E * swWaveQ V₀ E) : ℝ) : ℂ) *
          Complex.sin ((swWaveQ V₀ E * a : ℝ) : ℂ))⁻¹ := by rfl

@[simp, grind =]
theorem swTransFactor_apply (V₀ a E : ℝ) :
    swTransFactor V₀ a E =
      (Complex.cos ((swWaveQ V₀ E * a : ℝ) : ℂ) -
        I * (((swWaveK E ^ 2 + swWaveQ V₀ E ^ 2) / (2 * swWaveK E * swWaveQ V₀ E) : ℝ) : ℂ) *
          Complex.sin ((swWaveQ V₀ E * a : ℝ) : ℂ))⁻¹ := by rfl

/-- Exact square-well transmission amplitude `t(E)`. -/
noncomputable def swTransAmp (V₀ a E : ℝ) : ℂ :=
  exp (-I * (swWaveK E : ℂ) * (a : ℂ)) * swTransFactor V₀ a E

theorem swTransAmp_def (V₀ a : ℝ) :
    swTransAmp V₀ a = fun E ↦ exp (-I * (swWaveK E : ℂ) * (a : ℂ)) * swTransFactor V₀ a E := by
  rfl

@[simp, grind =]
theorem swTransAmp_apply (V₀ a E : ℝ) :
    swTransAmp V₀ a E = exp (-I * (swWaveK E : ℂ) * (a : ℂ)) * swTransFactor V₀ a E := by rfl

/-- Interior square-well right-going amplitude `A` in `ψ_{II}(x) = A e^{iqx} + B e^{-iqx}`. -/
noncomputable def swInteriorCoeffA (V₀ a E : ℝ) : ℂ :=
  (((swWaveQ V₀ E + swWaveK E) / (2 * swWaveQ V₀ E) : ℝ) : ℂ) *
    exp (-I * (swWaveQ V₀ E : ℂ) * (a : ℂ)) * swTransFactor V₀ a E

@[simp, grind =]
theorem swInteriorCoeffA_apply (V₀ a E : ℝ) :
    swInteriorCoeffA V₀ a E =
      (((swWaveQ V₀ E + swWaveK E) / (2 * swWaveQ V₀ E) : ℝ) : ℂ) *
        exp (-I * (swWaveQ V₀ E : ℂ) * (a : ℂ)) * swTransFactor V₀ a E := by rfl

/-- Interior square-well left-going amplitude `B` in `ψ_{II}(x) = A e^{iqx} + B e^{-iqx}`. -/
noncomputable def swInteriorCoeffB (V₀ a E : ℝ) : ℂ :=
  (((swWaveQ V₀ E - swWaveK E) / (2 * swWaveQ V₀ E) : ℝ) : ℂ) *
    exp (I * (swWaveQ V₀ E : ℂ) * (a : ℂ)) * swTransFactor V₀ a E

@[simp, grind =]
theorem swInteriorCoeffB_apply (V₀ a E : ℝ) :
    swInteriorCoeffB V₀ a E =
      (((swWaveQ V₀ E - swWaveK E) / (2 * swWaveQ V₀ E) : ℝ) : ℂ) *
        exp (I * (swWaveQ V₀ E : ℂ) * (a : ℂ)) * swTransFactor V₀ a E := by rfl

/-- Interior square-well wavefunction `ψ_{II}(x) = A e^{iqx} + B e^{-iqx}`. -/
noncomputable def swInteriorWave (V₀ a E x : ℝ) : ℂ :=
  swInteriorCoeffA V₀ a E * exp (I * (swWaveQ V₀ E : ℂ) * (x : ℂ)) +
    swInteriorCoeffB V₀ a E * exp (-I * (swWaveQ V₀ E : ℂ) * (x : ℂ))

@[simp, grind =]
theorem swInteriorWave_apply (V₀ a E x : ℝ) :
    swInteriorWave V₀ a E x =
      swInteriorCoeffA V₀ a E * exp (I * (swWaveQ V₀ E : ℂ) * (x : ℂ)) +
        swInteriorCoeffB V₀ a E * exp (-I * (swWaveQ V₀ E : ℂ) * (x : ℂ)) := by rfl

/-- Stationary Peres clock time `τ_P(E)` for the attractive square well. -/
noncomputable def swPeresClock (V₀ a E : ℝ) : ℝ :=
  phaseDeriv (swTransFactor V₀ a) E

theorem swPeresClock_def (V₀ a : ℝ) :
    swPeresClock V₀ a = fun E ↦ phaseDeriv (swTransFactor V₀ a) E := by rfl

@[simp, grind =]
theorem swPeresClock_apply (V₀ a E : ℝ) :
    swPeresClock V₀ a E = phaseDeriv (swTransFactor V₀ a) E := by rfl

/-- Generic square-well threshold coefficient `C_thr = -cot(κ a) / κ`. -/
noncomputable def swThresholdCoeff (V₀ a : ℝ) : ℝ :=
  -Real.cot (swKappa V₀ * a) / swKappa V₀

theorem swThresholdCoeff_def (V₀ a : ℝ) :
    swThresholdCoeff V₀ a = -Real.cot (swKappa V₀ * a) / swKappa V₀ := by rfl

/-- Generic threshold-subtracted square-well clock time `τ_sub(E) = τ_P(E) + cot(κ a) / (κ √E)`. -/
noncomputable def swSubtractedClock (V₀ a E : ℝ) : ℝ :=
  swPeresClock V₀ a E - swThresholdCoeff V₀ a / Real.sqrt E

theorem swSubtractedClock_def (V₀ a : ℝ) :
    swSubtractedClock V₀ a =
      fun E ↦ swPeresClock V₀ a E - swThresholdCoeff V₀ a / Real.sqrt E := by rfl

@[simp, grind =]
theorem swSubtractedClock_apply (V₀ a E : ℝ) :
    swSubtractedClock V₀ a E = swPeresClock V₀ a E - swThresholdCoeff V₀ a / Real.sqrt E := by rfl

/-- Square-well dwell time `τ_D(E) := (1 / (2k)) ∫₀ᵃ |ψ_{II}(x)|² dx`. -/
noncomputable def swDwellTime (V₀ a E : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..a, ‖swInteriorWave V₀ a E x‖ ^ 2) / (2 * swWaveK E)

theorem swDwellTime_def (V₀ a : ℝ) :
    swDwellTime V₀ a =
      fun E ↦ (∫ x in (0 : ℝ)..a, ‖swInteriorWave V₀ a E x‖ ^ 2) / (2 * swWaveK E) := by rfl

@[simp, grind =]
theorem swDwellTime_apply (V₀ a E : ℝ) :
    swDwellTime V₀ a E =
      (∫ x in (0 : ℝ)..a, ‖swInteriorWave V₀ a E x‖ ^ 2) / (2 * swWaveK E) := by rfl

/-- Square-well transmission Wigner phase delay `τ_W(E) := d/dE arg t(E)`. -/
noncomputable def swWignerDelay (V₀ a E : ℝ) : ℝ :=
  phaseDeriv (swTransAmp V₀ a) E

theorem swWignerDelay_def (V₀ a : ℝ) :
    swWignerDelay V₀ a = fun E ↦ phaseDeriv (swTransAmp V₀ a) E := by rfl

@[simp, grind =]
theorem swWignerDelay_apply (V₀ a E : ℝ) :
    swWignerDelay V₀ a E = phaseDeriv (swTransAmp V₀ a) E := by rfl

/-- Square-well transmission probability `T(E) = |t(E)|²`. -/
noncomputable def swTransProb (V₀ a E : ℝ) : ℝ :=
  ‖swTransAmp V₀ a E‖ ^ 2

theorem swTransProb_def (V₀ a : ℝ) :
    swTransProb V₀ a = fun E ↦ ‖swTransAmp V₀ a E‖ ^ 2 := by rfl

@[simp, grind =]
theorem swTransProb_apply (V₀ a E : ℝ) : swTransProb V₀ a E = ‖swTransAmp V₀ a E‖ ^ 2 := by rfl

/-- Square-well transmission resonance energy `E_n = n² π² / a² - V₀`. -/
noncomputable def swResonanceEnergy (V₀ a : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ 2 * Real.pi ^ 2 / a ^ 2 - V₀

theorem swResonanceEnergy_def (V₀ a : ℝ) (n : ℕ) :
    swResonanceEnergy V₀ a n = (n : ℝ) ^ 2 * Real.pi ^ 2 / a ^ 2 - V₀ := by rfl

/-- Square-well Lorentzian peak height `H_n = a (2 E_n + V₀) / (4 √E_n (E_n + V₀))`. -/
noncomputable def swResonanceHeight (V₀ a Eₙ : ℝ) : ℝ :=
  a * (2 * Eₙ + V₀) / (4 * Real.sqrt Eₙ * (Eₙ + V₀))

theorem swResonanceHeight_def (V₀ a Eₙ : ℝ) :
    swResonanceHeight V₀ a Eₙ = a * (2 * Eₙ + V₀) / (4 * Real.sqrt Eₙ * (Eₙ + V₀)) := by rfl

/-- Square-well clock Lorentzian FWHM `Γ_n = 8 √E_n (E_n + V₀) / (a (2 E_n + V₀))`. -/
noncomputable def swResonanceWidth (V₀ a Eₙ : ℝ) : ℝ :=
  8 * Real.sqrt Eₙ * (Eₙ + V₀) / (a * (2 * Eₙ + V₀))

theorem swResonanceWidth_def (V₀ a Eₙ : ℝ) :
    swResonanceWidth V₀ a Eₙ = 8 * Real.sqrt Eₙ * (Eₙ + V₀) / (a * (2 * Eₙ + V₀)) := by rfl

/-- Square-well dwell-time Lorentzian FWHM `Δ_n = 8 √E_n (E_n + V₀) / (a V₀)`. -/
noncomputable def swDwellWidth (V₀ a Eₙ : ℝ) : ℝ :=
  8 * Real.sqrt Eₙ * (Eₙ + V₀) / (a * V₀)

theorem swDwellWidth_def (V₀ a Eₙ : ℝ) :
    swDwellWidth V₀ a Eₙ = 8 * Real.sqrt Eₙ * (Eₙ + V₀) / (a * V₀) := by rfl

/-! ### Barrier--Well--Barrier Cavity and Asymmetric Two-Step Well Models -/

/-- Symmetric barrier--well--barrier cavity potential supported on `[0, 2b + a]`. -/
noncomputable def bwbPotential (U V₀ a b x : ℝ) : ℝ :=
  if x ∈ Ioo 0 b ∨ x ∈ Ioo (b + a) (2 * b + a) then U
  else if x ∈ Ioo b (b + a) then -V₀
  else 0

theorem bwbPotential_def (U V₀ a b : ℝ) :
    bwbPotential U V₀ a b = fun x ↦
      if x ∈ Ioo 0 b ∨ x ∈ Ioo (b + a) (2 * b + a) then U
      else if x ∈ Ioo b (b + a) then -V₀
      else 0 := by rfl

@[simp, grind =]
theorem bwbPotential_apply (U V₀ a b x : ℝ) :
    bwbPotential U V₀ a b x =
      if x ∈ Ioo 0 b ∨ x ∈ Ioo (b + a) (2 * b + a) then U
      else if x ∈ Ioo b (b + a) then -V₀
      else 0 := by rfl

/-- Evanescent barrier wavenumber `κ_B = √(U - E)`. -/
noncomputable def bwbKappaB (U E : ℝ) : ℝ :=
  Real.sqrt (U - E)

@[simp, grind =]
theorem bwbKappaB_apply (U E : ℝ) : bwbKappaB U E = Real.sqrt (U - E) := by rfl

/-- Single-barrier scattering denominator for a step barrier `[0, b]` separating exterior `k`
from cavity `q` with under-barrier `κ_B = √(U - E)`. -/
noncomputable def singleBarrierDenom (U V₀ b E : ℝ) : ℂ :=
  ((swWaveK E + swWaveQ V₀ E) * bwbKappaB U E * Real.cosh (bwbKappaB U E * b) : ℝ) +
    I * (((bwbKappaB U E ^ 2 - swWaveK E * swWaveQ V₀ E) *
      Real.sinh (bwbKappaB U E * b) : ℝ) : ℂ)

@[simp, grind =]
theorem singleBarrierDenom_apply (U V₀ b E : ℝ) :
    singleBarrierDenom U V₀ b E =
      ((swWaveK E + swWaveQ V₀ E) * bwbKappaB U E * Real.cosh (bwbKappaB U E * b) : ℝ) +
        I * (((bwbKappaB U E ^ 2 - swWaveK E * swWaveQ V₀ E) *
          Real.sinh (bwbKappaB U E * b) : ℝ) : ℂ) := by rfl

/-- Single-barrier left-incidence transmission amplitude `t_L(E)`. -/
noncomputable def singleBarrierTransL (U V₀ b E : ℝ) : ℂ :=
  (2 * swWaveK E * bwbKappaB U E : ℝ) / singleBarrierDenom U V₀ b E

@[simp, grind =]
theorem singleBarrierTransL_apply (U V₀ b E : ℝ) :
    singleBarrierTransL U V₀ b E =
      (2 * swWaveK E * bwbKappaB U E : ℝ) / singleBarrierDenom U V₀ b E := by rfl

/-- Single-barrier right-incidence transmission amplitude `t_R(E)`. -/
noncomputable def singleBarrierTransR (U V₀ b E : ℝ) : ℂ :=
  (2 * swWaveQ V₀ E * bwbKappaB U E : ℝ) / singleBarrierDenom U V₀ b E

@[simp, grind =]
theorem singleBarrierTransR_apply (U V₀ b E : ℝ) :
    singleBarrierTransR U V₀ b E =
      (2 * swWaveQ V₀ E * bwbKappaB U E : ℝ) / singleBarrierDenom U V₀ b E := by rfl

/-- Single-barrier left-incidence reflection amplitude `r_L(E)`. -/
noncomputable def singleBarrierReflL (U V₀ b E : ℝ) : ℂ :=
  (((swWaveK E - swWaveQ V₀ E) * bwbKappaB U E * Real.cosh (bwbKappaB U E * b) : ℝ) -
    I * (((bwbKappaB U E ^ 2 + swWaveK E * swWaveQ V₀ E) *
      Real.sinh (bwbKappaB U E * b) : ℝ) : ℂ)) / singleBarrierDenom U V₀ b E

@[simp, grind =]
theorem singleBarrierReflL_apply (U V₀ b E : ℝ) :
    singleBarrierReflL U V₀ b E =
      (((swWaveK E - swWaveQ V₀ E) * bwbKappaB U E * Real.cosh (bwbKappaB U E * b) : ℝ) -
        I * (((bwbKappaB U E ^ 2 + swWaveK E * swWaveQ V₀ E) *
          Real.sinh (bwbKappaB U E * b) : ℝ) : ℂ)) / singleBarrierDenom U V₀ b E := by rfl

/-- Single-barrier right-incidence (cavity-side) reflection amplitude `r_R(E)`. -/
noncomputable def singleBarrierReflR (U V₀ b E : ℝ) : ℂ :=
  (((swWaveQ V₀ E - swWaveK E) * bwbKappaB U E * Real.cosh (bwbKappaB U E * b) : ℝ) -
    I * (((bwbKappaB U E ^ 2 + swWaveK E * swWaveQ V₀ E) *
      Real.sinh (bwbKappaB U E * b) : ℝ) : ℂ)) / singleBarrierDenom U V₀ b E

@[simp, grind =]
theorem singleBarrierReflR_apply (U V₀ b E : ℝ) :
    singleBarrierReflR U V₀ b E =
      (((swWaveQ V₀ E - swWaveK E) * bwbKappaB U E * Real.cosh (bwbKappaB U E * b) : ℝ) -
        I * (((bwbKappaB U E ^ 2 + swWaveK E * swWaveQ V₀ E) *
          Real.sinh (bwbKappaB U E * b) : ℝ) : ℂ)) / singleBarrierDenom U V₀ b E := by rfl

/-- Left-barrier amplitude transfer matrix `M_L(r_L, t_L, r_R, t_R)`. -/
noncomputable def bwbMatrixL (rL tL rR tR : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => (tL * tR - rL * rR) / tR
    | 0, 1 => rR / tR
    | 1, 0 => -rL / tR
    | 1, 1 => 1 / tR

@[simp, grind =]
theorem bwbMatrixL_apply (rL tL rR tR : ℂ) (i j : Fin 2) :
    bwbMatrixL rL tL rR tR i j =
      match i, j with
      | 0, 0 => (tL * tR - rL * rR) / tR
      | 0, 1 => rR / tR
      | 1, 0 => -rL / tR
      | 1, 1 => 1 / tR := by rfl

/-- Right-barrier amplitude transfer matrix `M_R(r_L, t_L, r_R, t_R)`. -/
noncomputable def bwbMatrixR (rL tL rR tR : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => (tL * tR - rL * rR) / tL
    | 0, 1 => rL / tL
    | 1, 0 => -rR / tL
    | 1, 1 => 1 / tL

@[simp, grind =]
theorem bwbMatrixR_apply (rL tL rR tR : ℂ) (i j : Fin 2) :
    bwbMatrixR rL tL rR tR i j =
      match i, j with
      | 0, 0 => (tL * tR - rL * rR) / tL
      | 0, 1 => rL / tL
      | 1, 0 => -rR / tL
      | 1, 1 => 1 / tL := by rfl

/-- Central-well propagation matrix `P_q(a) = diag(e^{i q a}, e^{-i q a})`. -/
noncomputable def bwbWellProp (q a : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => exp (I * (q : ℂ) * (a : ℂ))
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => exp (-I * (q : ℂ) * (a : ℂ))

@[simp, grind =]
theorem bwbWellProp_apply (q a : ℝ) (i j : Fin 2) :
    bwbWellProp q a i j =
      match i, j with
      | 0, 0 => exp (I * (q : ℂ) * (a : ℂ))
      | 0, 1 => 0
      | 1, 0 => 0
      | 1, 1 => exp (-I * (q : ℂ) * (a : ℂ)) := by rfl

/-- Cavity composition transmission formula `t_L t_R e^{i q a} / (1 - r_R² e^{2 i q a})`. -/
noncomputable def bwbTransComp (tL tR rR : ℂ) (q a : ℝ) : ℂ :=
  (tL * tR * exp (I * (q : ℂ) * (a : ℂ))) /
    (1 - rR ^ 2 * exp (2 * I * (q : ℂ) * (a : ℂ)))

@[simp, grind =]
theorem bwbTransComp_apply (tL tR rR : ℂ) (q a : ℝ) :
    bwbTransComp tL tR rR q a =
      (tL * tR * exp (I * (q : ℂ) * (a : ℂ))) /
        (1 - rR ^ 2 * exp (2 * I * (q : ℂ) * (a : ℂ))) := by rfl

/-- Zero-energy Cauchy-data transfer matrix `M_B` of a single barrier of height `U = μ²` and
width `b`. -/
noncomputable def bwbBarrierZeroMat (μ b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => Real.cosh (μ * b)
    | 0, 1 => μ⁻¹ * Real.sinh (μ * b)
    | 1, 0 => μ * Real.sinh (μ * b)
    | 1, 1 => Real.cosh (μ * b)

@[simp, grind =]
theorem bwbBarrierZeroMat_apply (μ b : ℝ) (i j : Fin 2) :
    bwbBarrierZeroMat μ b i j =
      match i, j with
      | 0, 0 => Real.cosh (μ * b)
      | 0, 1 => μ⁻¹ * Real.sinh (μ * b)
      | 1, 0 => μ * Real.sinh (μ * b)
      | 1, 1 => Real.cosh (μ * b) := by rfl

/-- Zero-energy Cauchy-data transfer matrix `M_W` of a well of depth `V₀ = κ²` and width `a`. -/
noncomputable def wellZeroMat (κ a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => Real.cos (κ * a)
    | 0, 1 => κ⁻¹ * Real.sin (κ * a)
    | 1, 0 => -κ * Real.sin (κ * a)
    | 1, 1 => Real.cos (κ * a)

@[simp, grind =]
theorem wellZeroMat_apply (κ a : ℝ) (i j : Fin 2) :
    wellZeroMat κ a i j =
      match i, j with
      | 0, 0 => Real.cos (κ * a)
      | 0, 1 => κ⁻¹ * Real.sin (κ * a)
      | 1, 0 => -κ * Real.sin (κ * a)
      | 1, 1 => Real.cos (κ * a) := by rfl

/-- Asymmetric two-step attractive well `V(x) = -V₁` on `(0, a₁)`, `-V₂` on `(a₁, a₁ + a₂)`, and
`0` outside. -/
noncomputable def twoStepWellPotential (V₁ V₂ a₁ a₂ x : ℝ) : ℝ :=
  if x ∈ Ioo 0 a₁ then -V₁
  else if x ∈ Ioo a₁ (a₁ + a₂) then -V₂
  else 0

theorem twoStepWellPotential_def (V₁ V₂ a₁ a₂ : ℝ) :
    twoStepWellPotential V₁ V₂ a₁ a₂ = fun x ↦
      if x ∈ Ioo 0 a₁ then -V₁
      else if x ∈ Ioo a₁ (a₁ + a₂) then -V₂
      else 0 := by rfl

@[simp, grind =]
theorem twoStepWellPotential_apply (V₁ V₂ a₁ a₂ x : ℝ) :
    twoStepWellPotential V₁ V₂ a₁ a₂ x =
      if x ∈ Ioo 0 a₁ then -V₁
      else if x ∈ Ioo a₁ (a₁ + a₂) then -V₂
      else 0 := by rfl

end

end Papers.arxiv_2606_02718
