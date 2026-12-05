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

public import Papers.arxiv_2606_02718.ThresholdTheorem
public import Papers.arxiv_2606_02718.SquareWell
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Symmetric Barrier--Well--Barrier Cavity: Composition, Resonances, and Threshold Subtraction

Formalizes Section `\ref{sec:bwb}` of `arXiv:2606.02718v1`: compactness, finite- and zero-energy
transfer matrices, single-barrier unitarity and step matching, cavity composition and `transFactor`
match, Case-1 phase-convention erratum (`eq:deltaP-bwb`, `eq:delta-sm-bwb`), `ContDiffOn ℝ ⊤`
phase branches, denominator expansion, Breit--Wigner form (`eq:tauP-bwb-BW-safe`,
`eq:Gamma-bwb-safe`), non-vacuity witness, threshold subtraction (`τ_sub^{bwb}`), and `C₀ = 0`.

## Main declarations

* `Papers.arxiv_2606_02718.isCompactPotential_bwb`,
  `Papers.arxiv_2606_02718.transferMatrix_bwb`,
  `Papers.arxiv_2606_02718.transferMatrix_bwb_zero`, `Papers.arxiv_2606_02718.thrLength_bwb_eq`:
  compactness, under-barrier transfer matrix, zero-energy `T₀ = M_B M_W M_B`, and `ℓ_thr^{bwb}`.
* `Papers.arxiv_2606_02718.singleBarrier_unitarity`,
  `Papers.arxiv_2606_02718.leftBarrier_scatt_step`,
  `Papers.arxiv_2606_02718.rightBarrier_scatt_step`,
  `Papers.arxiv_2606_02718.transFactor_bwb_eq_bwbTransComp`: single-barrier flux conservation,
  step matching, and exact ODE-to-composition match (`eq:t-bwb-exact`).
* `Papers.arxiv_2606_02718.bwb_repaired_phaseDeriv_eq_peresClock`,
  `Papers.arxiv_2606_02718.bwb_literal_deltaP_erratum`,
  `Papers.arxiv_2606_02718.bwb_literal_deltaP_erratum_witness`: Case-1 phase-convention repair
  and disproof (`eq:deltaP-bwb`, `eq:delta-sm-bwb`).
* `Papers.arxiv_2606_02718.exists_bwb_phaseBranches`,
  `Papers.arxiv_2606_02718.bwb_denom_linear_expansion`,
  `Papers.arxiv_2606_02718.bwb_peresClock_local_breitWigner`,
  `Papers.arxiv_2606_02718.bwb_resonance_nonvacuity_witness`,
  `Papers.arxiv_2606_02718.bwb_subPeresClock_isBigO_sqrt`,
  `Papers.arxiv_2606_02718.bwb_exceptional_asymptotics`: smooth phase branches, Breit--Wigner
  resonance expansions, joint non-vacuity witness, and generic/exceptional threshold asymptotics.

## Source correspondence

* `main.tex` (`arXiv:2606.02718v1`):
  Section `\ref{sec:bwb}` (`main.tex:864–1177`, Equations `\eqref{eq:bwb-potential}`--
  `\eqref{eq:Gamma-bwb-safe}` and cavity threshold subtraction).

## Formalization Notes

* Case-1 free-phase convention discrepancy in `eq:deltaP-bwb` and `eq:delta-sm-bwb`; disproved in
  `bwb_literal_deltaP_erratum` and repaired in `bwb_repaired_phaseDeriv_eq_peresClock` and
  `bwb_repaired_delta_sm_phaseDeriv_eq_peresClock`. See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2606_02718

open Asymptotics Complex Filter MeasureTheory Set Topology
open scoped Matrix

public section

/-! ### 1. Cavity Definitions -/

/-- Left single-barrier step potential: `0` (`x < 0`), `U` (`0 ≤ x < b`), `-V₀` (`x ≥ b`). -/
noncomputable def leftBarrierPotential (U V₀ b x : ℝ) : ℝ :=
  if x < 0 then 0 else if x < b then U else -V₀
theorem leftBarrierPotential_def (U V₀ b : ℝ) : leftBarrierPotential U V₀ b =
    fun x ↦ if x < 0 then 0 else if x < b then U else -V₀ := by rfl
@[simp, grind =] theorem leftBarrierPotential_apply (U V₀ b x : ℝ) :
    leftBarrierPotential U V₀ b x = if x < 0 then 0 else if x < b then U else -V₀ := by rfl

/-- Right mirror barrier step potential: `-V₀` (`x < 0`), `U` (`0 ≤ x < b`), `0` (`x ≥ b`). -/
noncomputable def rightBarrierPotential (U V₀ b x : ℝ) : ℝ :=
  if x < 0 then -V₀ else if x < b then U else 0
theorem rightBarrierPotential_def (U V₀ b : ℝ) : rightBarrierPotential U V₀ b =
    fun x ↦ if x < 0 then -V₀ else if x < b then U else 0 := by rfl
@[simp, grind =] theorem rightBarrierPotential_apply (U V₀ b x : ℝ) :
    rightBarrierPotential U V₀ b x = if x < 0 then -V₀ else if x < b then U else 0 := by rfl

/-- Cavity-side single-barrier reflection probability `ρ(E) = |r_R(E)|²`. -/
noncomputable def bwbReflProb (U V₀ b E : ℝ) : ℝ := ‖singleBarrierReflR U V₀ b E‖ ^ 2
theorem bwbReflProb_def (U V₀ b : ℝ) :
    bwbReflProb U V₀ b = fun E ↦ ‖singleBarrierReflR U V₀ b E‖ ^ 2 := by rfl
@[simp, grind =] theorem bwbReflProb_apply (U V₀ b E : ℝ) :
    bwbReflProb U V₀ b E = ‖singleBarrierReflR U V₀ b E‖ ^ 2 := by rfl

/-- Single-barrier transmission product magnitude `T(E) = |t_L(E) t_R(E)|`. -/
noncomputable def bwbSingleTransMag (U V₀ b E : ℝ) : ℝ :=
  ‖singleBarrierTransL U V₀ b E * singleBarrierTransR U V₀ b E‖
theorem bwbSingleTransMag_def (U V₀ b : ℝ) : bwbSingleTransMag U V₀ b =
    fun E ↦ ‖singleBarrierTransL U V₀ b E * singleBarrierTransR U V₀ b E‖ := by rfl
@[simp, grind =] theorem bwbSingleTransMag_apply (U V₀ b E : ℝ) : bwbSingleTransMag U V₀ b E =
    ‖singleBarrierTransL U V₀ b E * singleBarrierTransR U V₀ b E‖ := by rfl

/-- Local Breit--Wigner width parameter `Γₙ = 2 (1 - ρₙ) / (ρₙ |Θ'ₙ|)` (`eq:Gamma-bwb-safe`). -/
noncomputable def bwbWidth (ρ Θ' : ℝ) : ℝ := 2 * (1 - ρ) / (ρ * |Θ'|)
theorem bwbWidth_def : bwbWidth = fun ρ Θ' ↦ 2 * (1 - ρ) / (ρ * |Θ'|) := by rfl
@[simp, grind =] theorem bwbWidth_apply (ρ Θ' : ℝ) :
    bwbWidth ρ Θ' = 2 * (1 - ρ) / (ρ * |Θ'|) := by rfl

/-- Zero-energy Cauchy-data transfer matrix `T₀ = M_B M_W M_B` of the symmetric cavity. -/
noncomputable def bwbZeroMatrix (U V₀ a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  bwbBarrierZeroMat (Real.sqrt U) b * wellZeroMat (Real.sqrt V₀) a *
    bwbBarrierZeroMat (Real.sqrt U) b
theorem bwbZeroMatrix_def (U V₀ a b : ℝ) : bwbZeroMatrix U V₀ a b =
    bwbBarrierZeroMat (Real.sqrt U) b * wellZeroMat (Real.sqrt V₀) a *
      bwbBarrierZeroMat (Real.sqrt U) b := by rfl
@[simp, grind =] theorem bwbZeroMatrix_apply (U V₀ a b : ℝ) (i j : Fin 2) :
    bwbZeroMatrix U V₀ a b i j = (bwbBarrierZeroMat (Real.sqrt U) b *
      wellZeroMat (Real.sqrt V₀) a * bwbBarrierZeroMat (Real.sqrt U) b) i j := by rfl

/-- Explicit zero-energy diagonal entry `A₀ = D₀` of `T₀ = M_B M_W M_B`. -/
noncomputable def bwbZeroA (U V₀ a b : ℝ) : ℝ :=
  Real.cos (Real.sqrt V₀ * a) * Real.cosh (2 * (Real.sqrt U * b)) +
    ((Real.sqrt U ^ 2 - Real.sqrt V₀ ^ 2) / (2 * Real.sqrt U * Real.sqrt V₀)) *
      Real.sin (Real.sqrt V₀ * a) * Real.sinh (2 * (Real.sqrt U * b))
theorem bwbZeroA_def (U V₀ a : ℝ) : bwbZeroA U V₀ a = fun b ↦
    Real.cos (Real.sqrt V₀ * a) * Real.cosh (2 * (Real.sqrt U * b)) +
      ((Real.sqrt U ^ 2 - Real.sqrt V₀ ^ 2) / (2 * Real.sqrt U * Real.sqrt V₀)) *
        Real.sin (Real.sqrt V₀ * a) * Real.sinh (2 * (Real.sqrt U * b)) := by rfl
@[simp, grind =] theorem bwbZeroA_apply (U V₀ a b : ℝ) : bwbZeroA U V₀ a b =
    Real.cos (Real.sqrt V₀ * a) * Real.cosh (2 * (Real.sqrt U * b)) +
      ((Real.sqrt U ^ 2 - Real.sqrt V₀ ^ 2) / (2 * Real.sqrt U * Real.sqrt V₀)) *
        Real.sin (Real.sqrt V₀ * a) * Real.sinh (2 * (Real.sqrt U * b)) := by rfl

/-- Explicit zero-energy lower-left entry `C₀` of `T₀ = M_B M_W M_B`. -/
noncomputable def bwbZeroC (U V₀ a b : ℝ) : ℝ :=
  Real.sqrt U * Real.cos (Real.sqrt V₀ * a) * Real.sinh (2 * (Real.sqrt U * b)) +
    Real.sin (Real.sqrt V₀ * a) * ((Real.sqrt U ^ 2 / Real.sqrt V₀) *
      Real.sinh (Real.sqrt U * b) ^ 2 - Real.sqrt V₀ * Real.cosh (Real.sqrt U * b) ^ 2)
theorem bwbZeroC_def (U V₀ a : ℝ) : bwbZeroC U V₀ a = fun b ↦
    Real.sqrt U * Real.cos (Real.sqrt V₀ * a) * Real.sinh (2 * (Real.sqrt U * b)) +
      Real.sin (Real.sqrt V₀ * a) * ((Real.sqrt U ^ 2 / Real.sqrt V₀) *
        Real.sinh (Real.sqrt U * b) ^ 2 - Real.sqrt V₀ * Real.cosh (Real.sqrt U * b) ^ 2) := by
  rfl
@[simp, grind =] theorem bwbZeroC_apply (U V₀ a b : ℝ) : bwbZeroC U V₀ a b =
    Real.sqrt U * Real.cos (Real.sqrt V₀ * a) * Real.sinh (2 * (Real.sqrt U * b)) +
      Real.sin (Real.sqrt V₀ * a) * ((Real.sqrt U ^ 2 / Real.sqrt V₀) *
        Real.sinh (Real.sqrt U * b) ^ 2 - Real.sqrt V₀ * Real.cosh (Real.sqrt U * b) ^ 2) := by
  rfl

/-- Generic cavity threshold length `ℓ_thr^{bwb} = -A₀ / C₀`. -/
noncomputable def bwbThrLength (U V₀ a b : ℝ) : ℝ := -(bwbZeroA U V₀ a b / bwbZeroC U V₀ a b)
theorem bwbThrLength_def (U V₀ a : ℝ) :
    bwbThrLength U V₀ a = fun b ↦ -(bwbZeroA U V₀ a b / bwbZeroC U V₀ a b) := by rfl
@[simp, grind =] theorem bwbThrLength_apply (U V₀ a b : ℝ) :
    bwbThrLength U V₀ a b = -(bwbZeroA U V₀ a b / bwbZeroC U V₀ a b) := by rfl

/-! ### 2. Compactness, Transfer Matrix, and Zero-Energy Matrix (`§7.3`) -/

private noncomputable def bwbLeftPotential (U V₀ a b x : ℝ) : ℝ :=
  if x ∈ Ioo 0 b then U else if x ∈ Ioo b (b + a) then -V₀ else 0
private lemma bwb_ae_ne (c : ℝ) : ∀ᵐ x ∂volume, x ≠ c := mem_ae_iff.mpr (by simp)
private lemma bwb_ae_left (U V₀ a b : ℝ) : ∀ᵐ x ∂volume, x ∈ Ioo 0 (b + a) →
    bwbPotential U V₀ a b x = bwbLeftPotential U V₀ a b x :=
  (bwb_ae_ne b).mono fun x hxb hx ↦ by
    by_cases h0b : x ∈ Ioo 0 b
    · simp [bwbPotential_apply, bwbLeftPotential, h0b]
    · simp [bwbPotential_apply, bwbLeftPotential, h0b,
        show x ∈ Ioo b (b + a) from
          ⟨lt_of_le_of_ne (not_lt.mp fun h ↦ h0b ⟨hx.1, h⟩) hxb.symm, hx.2⟩,
        show x ∉ Ioo (b + a) (2 * b + a) from fun h ↦ by linarith [hx.2, h.1]]
private lemma bwb_ae_right {U V₀ a b : ℝ} (ha : 0 ≤ a) : ∀ᵐ x ∂volume,
    x ∈ Ioo (b + a) ((b + a) + b) →
      bwbPotential U V₀ a b x = squareBarrierPotential U b (x - (b + a)) :=
  Eventually.of_forall fun x hx ↦ by
    simp [bwbPotential_apply, show x ∉ Ioo 0 b from fun h ↦ by linarith [hx.1, h.2, ha],
      show x ∈ Ioo (b + a) (2 * b + a) from ⟨hx.1, by linarith [hx.2]⟩,
      show x - (b + a) ∈ Ioo 0 b from ⟨by linarith [hx.1], by linarith [hx.2]⟩]
private lemma bwb_ae_well {U V₀ a b : ℝ} : ∀ᵐ x ∂volume, x ∈ Ioo b (b + a) →
    bwbLeftPotential U V₀ a b x = squareWellPotential V₀ a (x - b) :=
  Eventually.of_forall fun x hx ↦ by
    simp [bwbLeftPotential, show x ∉ Ioo 0 b from fun h ↦ by linarith [hx.1, h.2], hx,
      show x - b ∈ Ioo 0 a from ⟨by linarith [hx.1], by linarith [hx.2]⟩]
private lemma isCompactPotential_bwbLeft {U V₀ a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IsCompactPotential (b + a) (bwbLeftPotential U V₀ a b) :=
  isCompactPotential_concat (isCompactPotential_squareBarrier U hb)
    (isCompactPotential_squareWell V₀ ha)
    (Eventually.of_forall fun _ hx ↦ by simp [bwbLeftPotential, hx]) bwb_ae_well fun _ hx ↦ by
    simp [bwbLeftPotential, show _ ∉ Ioo 0 b from fun h ↦ hx ⟨h.1.le, by linarith [h.2, ha]⟩,
      show _ ∉ Ioo b (b + a) from fun h ↦ hx ⟨by linarith [hb, h.1], h.2.le⟩]

/-- The symmetric barrier--well--barrier cavity potential `bwbPotential U V₀ a b` is compactly
supported on `[0, 2b + a]` for `0 ≤ a`, `0 ≤ b` (`eq:bwb-potential`). -/
theorem isCompactPotential_bwb {U V₀ a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IsCompactPotential (2 * b + a) (bwbPotential U V₀ a b) := by
  rw [show 2 * b + a = (b + a) + b by ring]
  refine isCompactPotential_concat (isCompactPotential_bwbLeft ha hb)
    (isCompactPotential_squareBarrier U hb) (bwb_ae_left U V₀ a b) (bwb_ae_right ha) fun x hx ↦ ?_
  simp [bwbPotential_apply,
    show x ∉ Ioo 0 b from fun h ↦ hx ⟨h.1.le, by linarith [h.2, ha, hb]⟩,
    show x ∉ Ioo (b + a) (2 * b + a) from fun h ↦ hx ⟨by linarith [hb, ha, h.1], by linarith [h.2]⟩,
    show x ∉ Ioo b (b + a) from fun h ↦ hx ⟨by linarith [hb, h.1], by linarith [h.2, hb]⟩]

/-- Exact under-barrier finite-energy Cauchy-data transfer matrix of the cavity for `k² < U`,
`0 < V₀`, `0 ≤ a`, `0 ≤ b`. -/
theorem transferMatrix_bwb {U V₀ a b k : ℝ} (hV₀ : 0 < V₀) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hk : k ^ 2 < U) : transferMatrix (2 * b + a) (bwbPotential U V₀ a b) k =
      bwbBarrierZeroMat (bwbKappaB U (k ^ 2)) b * wellZeroMat (Real.sqrt (k ^ 2 + V₀)) a *
        bwbBarrierZeroMat (bwbKappaB U (k ^ 2)) b := by
  have hlen : (b + a) + b = 2 * b + a := by ring
  have hV12 := isCompactPotential_bwbLeft (U := U) (V₀ := V₀) ha hb
  have h12 := transferMatrix_concat (isCompactPotential_squareBarrier U hb)
    (isCompactPotential_squareWell V₀ ha) hV12
    (Eventually.of_forall fun _ hx ↦ by simp [bwbLeftPotential, hx]) bwb_ae_well k
  have hfull := transferMatrix_concat hV12 (isCompactPotential_squareBarrier U hb)
    (hlen ▸ isCompactPotential_bwb (U := U) (V₀ := V₀) ha hb)
    (bwb_ae_left U V₀ a b) (bwb_ae_right ha) k
  have hW : transferMatrix a (squareWellPotential V₀ a) k =
      wellZeroMat (Real.sqrt (k ^ 2 + V₀)) a := by
    rw [transferMatrix_squareWell hV₀ ha k]; ext i j
    fin_cases i <;> fin_cases j <;> simp [div_eq_inv_mul, mul_comm]
  rw [← hlen, hfull, h12, transferMatrix_squareBarrier hb hk, hW, Matrix.mul_assoc]

/-- Zero-energy Cauchy-data transfer matrix `T₀ = M_B M_W M_B` of the symmetric cavity. -/
theorem transferMatrix_bwb_zero {U V₀ a b : ℝ} (hU : 0 < U) (hV₀ : 0 < V₀) (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    transferMatrix (2 * b + a) (bwbPotential U V₀ a b) 0 = bwbZeroMatrix U V₀ a b := by
  have h := transferMatrix_bwb (k := 0) hV₀ ha hb (by simpa using hU)
  ext i j
  simp only [h, bwbZeroMatrix_apply, bwbKappaB_apply, zero_pow two_ne_zero, sub_zero, zero_add]

/-- Exact closed-form entries `A₀ = D₀` and `C₀` of `bwbZeroMatrix U V₀ a b`. -/
theorem bwbZeroMatrix_entries {U V₀ a b : ℝ} (hU : 0 < U) (hV₀ : 0 < V₀) :
    bwbZeroMatrix U V₀ a b 0 0 = bwbZeroA U V₀ a b ∧
      bwbZeroMatrix U V₀ a b 1 1 = bwbZeroA U V₀ a b ∧
      bwbZeroMatrix U V₀ a b 1 0 = bwbZeroC U V₀ a b := by
  have hμ := (Real.sqrt_pos.mpr hU).ne'; have hκ := (Real.sqrt_pos.mpr hV₀).ne'
  refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [bwbZeroMatrix_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
        bwbBarrierZeroMat_apply, wellZeroMat_apply, bwbZeroA_apply, bwbZeroC_apply]
      rw [show 2 * (Real.sqrt U * b) = Real.sqrt U * b + Real.sqrt U * b by ring]
      try rw [Real.cosh_add]
      rw [Real.sinh_add]; field_simp [hμ, hκ]; ring

/-- Zero-energy entries `transferA = transferD = bwbZeroA` and `transferC = bwbZeroC`. -/
theorem transferEntries_bwb_zero {U V₀ a b : ℝ} (hU : 0 < U) (hV₀ : 0 < V₀) (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    transferA (2 * b + a) (bwbPotential U V₀ a b) 0 = bwbZeroA U V₀ a b ∧
      transferD (2 * b + a) (bwbPotential U V₀ a b) 0 = bwbZeroA U V₀ a b ∧
      transferC (2 * b + a) (bwbPotential U V₀ a b) 0 = bwbZeroC U V₀ a b := by
  have e (i j : Fin 2) := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M i j)
    (transferMatrix_bwb_zero hU hV₀ ha hb)
  simp only [transferMatrix_apply] at e
  obtain ⟨h00, h11, h10⟩ := bwbZeroMatrix_entries (a := a) (b := b) hU hV₀
  exact ⟨(e 0 0).trans h00, (e 1 1).trans h11, (e 1 0).trans h10⟩

/-- Exact generic threshold length `ℓ_thr^{bwb} = -(A₀ + D₀)/(2 C₀) = -A₀ / C₀`. -/
theorem thrLength_bwb_eq {U V₀ a b : ℝ} (hU : 0 < U) (hV₀ : 0 < V₀) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    thrLength (2 * b + a) (bwbPotential U V₀ a b) = bwbThrLength U V₀ a b := by
  obtain ⟨hA, hD, hC⟩ := transferEntries_bwb_zero hU hV₀ ha hb
  rw [thrLength_def, bwbThrLength_apply, hA, hD, hC]
  by_cases hC0 : bwbZeroC U V₀ a b = 0
  · rw [hC0, mul_zero, div_zero, div_zero, neg_zero]
  · field_simp [hC0]; ring

/-! ### 3. Single-Barrier Scattering and Step Matching (`eq:singlebarrier-amps`–`eq:MR-def`) -/

private lemma bwb_scales_pos {U V₀ E : ℝ} (hE0 : 0 < E) (hEU : E < U) (hV₀ : 0 < V₀) :
    0 < swWaveK E ∧ 0 < swWaveQ V₀ E ∧ 0 < bwbKappaB U E ∧ swWaveK E < swWaveQ V₀ E :=
  ⟨swWaveK_apply E ▸ Real.sqrt_pos.mpr hE0, swWaveQ_apply V₀ E ▸ Real.sqrt_pos.mpr (by positivity),
   bwbKappaB_apply U E ▸ Real.sqrt_pos.mpr (sub_pos.mpr hEU),
   by rw [swWaveK_apply, swWaveQ_apply]; exact Real.sqrt_lt_sqrt hE0.le (by linarith)⟩

/-- Nonvanishing of the single-barrier scattering denominator for `0 < E < U` and `0 < V₀`. -/
theorem singleBarrierDenom_ne_zero {U V₀ b E : ℝ} (hE0 : 0 < E) (hEU : E < U) (hV₀ : 0 < V₀) :
    singleBarrierDenom U V₀ b E ≠ 0 := by
  obtain ⟨hk, hq, hκ, _⟩ := bwb_scales_pos hE0 hEU hV₀
  have hch := Real.cosh_pos (bwbKappaB U E * b); intro h0; have hre := congrArg Complex.re h0
  simp only [singleBarrierDenom_apply, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im,
    zero_mul, sub_zero, one_mul, add_zero, zero_re] at hre
  exact (by positivity : 0 < (swWaveK E + swWaveQ V₀ E) * bwbKappaB U E *
    Real.cosh (bwbKappaB U E * b)).ne' hre

/-- Nonvanishing of `t_L(E)` for `0 < E < U` and `0 < V₀`. -/
theorem singleBarrierTransL_ne_zero {U V₀ b E : ℝ} (hE0 : 0 < E) (hEU : E < U) (hV₀ : 0 < V₀) :
    singleBarrierTransL U V₀ b E ≠ 0 := by
  obtain ⟨hk, _, hκ, _⟩ := bwb_scales_pos hE0 hEU hV₀; rw [singleBarrierTransL_apply]
  exact div_ne_zero (ofReal_ne_zero.mpr (by positivity)) (singleBarrierDenom_ne_zero hE0 hEU hV₀)

/-- Nonvanishing of `t_R(E)` for `0 < E < U` and `0 < V₀`. -/
theorem singleBarrierTransR_ne_zero {U V₀ b E : ℝ} (hE0 : 0 < E) (hEU : E < U) (hV₀ : 0 < V₀) :
    singleBarrierTransR U V₀ b E ≠ 0 := by
  obtain ⟨_, hq, hκ, _⟩ := bwb_scales_pos hE0 hEU hV₀; rw [singleBarrierTransR_apply]
  exact div_ne_zero (ofReal_ne_zero.mpr (by positivity)) (singleBarrierDenom_ne_zero hE0 hEU hV₀)

/-- Nonvanishing of `r_R(E)` for `0 < E < U` and `0 < V₀`. -/
theorem singleBarrierReflR_ne_zero {U V₀ b E : ℝ} (hE0 : 0 < E) (hEU : E < U) (hV₀ : 0 < V₀) :
    singleBarrierReflR U V₀ b E ≠ 0 := by
  obtain ⟨_, _, hκ, hlt⟩ := bwb_scales_pos hE0 hEU hV₀; rw [singleBarrierReflR_apply]
  refine div_ne_zero (fun h0 ↦ ?_) (singleBarrierDenom_ne_zero hE0 hEU hV₀)
  have hre := congrArg Complex.re h0
  simp only [sub_re, ofReal_re, mul_re, I_re, I_im, ofReal_im,
    zero_mul, sub_zero, one_mul, zero_re] at hre
  linarith [mul_pos (mul_pos (sub_pos.mpr hlt) hκ) (Real.cosh_pos (bwbKappaB U E * b))]

/-- Single-barrier flux conservation and reciprocity `q t_L = k t_R`. -/
theorem singleBarrier_unitarity {U V₀ b E : ℝ} (hE0 : 0 < E) (hEU : E < U) (hV₀ : 0 < V₀) :
    (swWaveQ V₀ E / swWaveK E) * ‖singleBarrierTransL U V₀ b E‖ ^ 2 +
        ‖singleBarrierReflL U V₀ b E‖ ^ 2 = 1 ∧
      (swWaveK E / swWaveQ V₀ E) * ‖singleBarrierTransR U V₀ b E‖ ^ 2 +
        ‖singleBarrierReflR U V₀ b E‖ ^ 2 = 1 ∧
      (swWaveQ V₀ E : ℂ) * singleBarrierTransL U V₀ b E =
        (swWaveK E : ℂ) * singleBarrierTransR U V₀ b E := by
  obtain ⟨hk, hq, _, _⟩ := bwb_scales_pos hE0 hEU hV₀
  have hΔ := singleBarrierDenom_ne_zero (b := b) hE0 hEU hV₀
  have hnsq := (Complex.normSq_pos.mpr hΔ).ne'
  have hch := Real.cosh_sq_sub_sinh_sq (bwbKappaB U E * b)
  have hsq (z : ℂ) : ‖z‖ ^ 2 = Complex.normSq z := (Complex.normSq_eq_norm_sq z).symm
  have hdiff (s : ℝ) : Complex.normSq ((s * bwbKappaB U E * Real.cosh (bwbKappaB U E * b) : ℝ) -
      I * (((bwbKappaB U E ^ 2 + swWaveK E * swWaveQ V₀ E) *
        Real.sinh (bwbKappaB U E * b) : ℝ) : ℂ)) =
      Complex.normSq (singleBarrierDenom U V₀ b E) - ((swWaveK E + swWaveQ V₀ E) ^ 2 - s ^ 2) *
        bwbKappaB U E ^ 2 * Real.cosh (bwbKappaB U E * b) ^ 2 +
        4 * swWaveK E * swWaveQ V₀ E * bwbKappaB U E ^ 2 * Real.sinh (bwbKappaB U E * b) ^ 2 := by
    rw [singleBarrierDenom_apply, Complex.normSq_apply, Complex.normSq_apply]
    simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im,
      zero_mul, mul_zero, sub_zero, one_mul, zero_add, add_zero]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [singleBarrierTransL_apply, singleBarrierReflL_apply, norm_div, norm_div, div_pow, div_pow,
      hsq, hsq, hsq, Complex.normSq_ofReal, hdiff (swWaveK E - swWaveQ V₀ E)]
    field_simp [hk.ne', hnsq]
    linear_combination -4 * swWaveK E * swWaveQ V₀ E * bwbKappaB U E ^ 2 * hch
  · rw [singleBarrierTransR_apply, singleBarrierReflR_apply, norm_div, norm_div, div_pow, div_pow,
      hsq, hsq, hsq, Complex.normSq_ofReal, hdiff (swWaveQ V₀ E - swWaveK E)]
    field_simp [hq.ne', hnsq]
    linear_combination -4 * swWaveK E * swWaveQ V₀ E * bwbKappaB U E ^ 2 * hch
  · rw [singleBarrierTransL_apply, singleBarrierTransR_apply]; push_cast; field_simp [hΔ]

/-- Strictly positive and strictly sub-unit cavity-side reflection probability `0 < ρ(E) < 1`
(`eq:rR-polar`). -/
theorem bwbReflProb_pos_and_lt_one {U V₀ b E : ℝ} (hE0 : 0 < E) (hEU : E < U) (hV₀ : 0 < V₀) :
    0 < bwbReflProb U V₀ b E ∧ bwbReflProb U V₀ b E < 1 := by
  obtain ⟨hk, hq, _, _⟩ := bwb_scales_pos hE0 hEU hV₀
  have ht : 0 < (swWaveK E / swWaveQ V₀ E) * ‖singleBarrierTransR U V₀ b E‖ ^ 2 := mul_pos
    (div_pos hk hq) (sq_pos_of_pos (norm_pos_iff.mpr (singleBarrierTransR_ne_zero hE0 hEU hV₀)))
  rw [bwbReflProb_apply]
  exact ⟨sq_pos_of_pos (norm_pos_iff.mpr (singleBarrierReflR_ne_zero hE0 hEU hV₀)),
    by linarith [(singleBarrier_unitarity (b := b) hE0 hEU hV₀).2.1]⟩

private noncomputable def waveBasisMat (ν : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
  match i, j with | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => I * ν | 1, 1 => -I * ν
private noncomputable def waveBasisMatInv (ν : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
  match i, j with
  | 0, 0 => 1 / 2 | 0, 1 => (2 * I * ν)⁻¹ | 1, 0 => 1 / 2 | 1, 1 => -(2 * I * ν)⁻¹
private lemma waveBasisMatInv_mul {ν : ℂ} (hν : ν ≠ 0) :
    waveBasisMatInv ν * waveBasisMat ν = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, waveBasisMatInv, waveBasisMat] <;>
    field_simp [I_ne_zero, hν] <;> rw [Complex.I_sq] <;> ring
private lemma waveBasisMat_mul_inv {ν : ℂ} (hν : ν ≠ 0) :
    waveBasisMat ν * waveBasisMatInv ν = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, waveBasisMatInv, waveBasisMat] <;>
    field_simp [I_ne_zero, hν] <;> (try rw [Complex.I_sq]) <;> ring
private lemma mat_conj_right {ν : ℂ} (hν : ν ≠ 0) {M B N : Matrix (Fin 2) (Fin 2) ℂ}
    (h : waveBasisMatInv ν * M * B = N) : M * B = waveBasisMat ν * N := by
  rw [← h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, waveBasisMat_mul_inv hν, Matrix.one_mul]
private lemma waveBasis_conj_well {q a : ℝ} (hq : q ≠ 0) :
    waveBasisMatInv (q : ℂ) * (wellZeroMat q a).map Complex.ofReal * waveBasisMat (q : ℂ) =
      bwbWellProp q a := by
  have hcs (s : ℝ) : exp ((s * (q * a) : ℝ) * I) =
      (Real.cos (s * (q * a)) : ℂ) + I * (Real.sin (s * (q * a)) : ℂ) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring
  have hp : exp (I * (q : ℂ) * (a : ℂ)) = (Real.cos (q * a) : ℂ) + I * (Real.sin (q * a) : ℂ) :=
    by simpa [one_mul, mul_comm I, mul_assoc] using hcs 1
  have hm : exp (-I * (q : ℂ) * (a : ℂ)) = (Real.cos (q * a) : ℂ) - I * (Real.sin (q * a) : ℂ) :=
    by simpa [Real.cos_neg, Real.sin_neg, mul_comm I, mul_assoc, sub_eq_add_neg] using hcs (-1)
  ext i j; fin_cases i <;> fin_cases j <;>
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, waveBasisMatInv, waveBasisMat,
        Matrix.map_apply, Matrix.of_apply, wellZeroMat_apply, bwbWellProp_apply]
      try rw [hp]
      try rw [hm]
      push_cast; field_simp [I_ne_zero, ofReal_ne_zero.mpr hq]; ring_nf; rw [Complex.I_sq]; ring
private lemma waveBasis_conj_barrier_alg {k q : ℂ} {κ : ℝ} (b : ℝ) {Δ : ℂ}
    (hq : q ≠ 0) (hκ : (κ : ℂ) ≠ 0) (hΔ : Δ ≠ 0)
    (hΔ_eq : Δ = (k + q) * (κ : ℂ) * (Real.cosh (κ * b) : ℂ) +
      I * ((κ : ℂ) ^ 2 - k * q) * (Real.sinh (κ * b) : ℂ)) :
    waveBasisMatInv q * (bwbBarrierZeroMat κ b).map Complex.ofReal * waveBasisMat k =
      bwbMatrixL (((k - q) * (κ : ℂ) * (Real.cosh (κ * b) : ℂ) -
        I * ((κ : ℂ) ^ 2 + k * q) * (Real.sinh (κ * b) : ℂ)) / Δ) (2 * k * (κ : ℂ) / Δ)
        (((q - k) * (κ : ℂ) * (Real.cosh (κ * b) : ℂ) -
        I * ((κ : ℂ) ^ 2 + k * q) * (Real.sinh (κ * b) : ℂ)) / Δ) (2 * q * (κ : ℂ) / Δ) := by
  have hcs : Complex.cosh ((κ : ℂ) * (b : ℂ)) ^ 2 - Complex.sinh ((κ : ℂ) * (b : ℂ)) ^ 2 = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    exact_mod_cast Real.cosh_sq_sub_sinh_sq (κ * b)
  have hΔ' : Δ = (k + q) * (κ : ℂ) * Complex.cosh ((κ : ℂ) * (b : ℂ)) +
      I * ((κ : ℂ) ^ 2 - k * q) * Complex.sinh ((κ : ℂ) * (b : ℂ)) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]; exact hΔ_eq
  have hI2 : I ^ 2 = -1 := Complex.I_sq; have hI3 : I ^ 3 = -I := by rw [pow_succ, hI2]; ring
  ext i j; fin_cases i <;> fin_cases j <;>
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, waveBasisMatInv, waveBasisMat,
        Matrix.map_apply, Matrix.of_apply, bwbBarrierZeroMat_apply, bwbMatrixL_apply]
      push_cast; field_simp [I_ne_zero, hq, hκ, hΔ]; try rw [hΔ']
      ring_nf; try rw [show Complex.cosh ((κ : ℂ) * (b : ℂ)) ^ 2 =
        1 + Complex.sinh ((κ : ℂ) * (b : ℂ)) ^ 2 by linear_combination hcs]
      simp only [hI2, hI3]; ring
private lemma waveBasis_conj_barrierL {U V₀ b E : ℝ} (hE0 : 0 < E) (hEU : E < U) (hV₀ : 0 < V₀) :
    waveBasisMatInv (swWaveQ V₀ E : ℂ) *
        (bwbBarrierZeroMat (bwbKappaB U E) b).map Complex.ofReal * waveBasisMat (swWaveK E : ℂ) =
      bwbMatrixL (singleBarrierReflL U V₀ b E) (singleBarrierTransL U V₀ b E)
        (singleBarrierReflR U V₀ b E) (singleBarrierTransR U V₀ b E) := by
  obtain ⟨_, hq, hκ, _⟩ := bwb_scales_pos hE0 hEU hV₀
  rw [waveBasis_conj_barrier_alg b (ofReal_ne_zero.mpr hq.ne') (ofReal_ne_zero.mpr hκ.ne')
    (singleBarrierDenom_ne_zero (b := b) hE0 hEU hV₀)
    (by rw [singleBarrierDenom_apply]; push_cast; ring)]
  ext i j; fin_cases i <;> fin_cases j <;>
    · simp only [bwbMatrixL_apply, singleBarrierTransL_apply, singleBarrierTransR_apply,
        singleBarrierReflL_apply, singleBarrierReflR_apply]; push_cast; ring
private lemma waveBasis_conj_barrierR {U V₀ b E : ℝ} (hE0 : 0 < E) (hEU : E < U) (hV₀ : 0 < V₀) :
    waveBasisMatInv (swWaveK E : ℂ) *
        (bwbBarrierZeroMat (bwbKappaB U E) b).map Complex.ofReal * waveBasisMat (swWaveQ V₀ E : ℂ) =
      bwbMatrixR (singleBarrierReflL U V₀ b E) (singleBarrierTransL U V₀ b E)
        (singleBarrierReflR U V₀ b E) (singleBarrierTransR U V₀ b E) := by
  obtain ⟨hk, _, hκ, _⟩ := bwb_scales_pos hE0 hEU hV₀
  rw [waveBasis_conj_barrier_alg b (ofReal_ne_zero.mpr hk.ne') (ofReal_ne_zero.mpr hκ.ne')
    (singleBarrierDenom_ne_zero (b := b) hE0 hEU hV₀)
    (by rw [singleBarrierDenom_apply]; push_cast; ring)]
  ext i j; fin_cases i <;> fin_cases j <;>
    · simp only [bwbMatrixL_apply, bwbMatrixR_apply, singleBarrierTransL_apply,
        singleBarrierTransR_apply, singleBarrierReflL_apply, singleBarrierReflR_apply]
      push_cast; ring

private noncomputable def pw (ν c₁ c₂ : ℂ) (x₀ x : ℝ) : ℂ :=
  c₁ * exp (I * ν * ((x - x₀ : ℝ) : ℂ)) + c₂ * exp (-I * ν * ((x - x₀ : ℝ) : ℂ))
private noncomputable def pw' (ν c₁ c₂ : ℂ) (x₀ x : ℝ) : ℂ :=
  I * ν * c₁ * exp (I * ν * ((x - x₀ : ℝ) : ℂ)) -
    I * ν * c₂ * exp (-I * ν * ((x - x₀ : ℝ) : ℂ))
private lemma pw'_eq_pw (ν c₁ c₂ : ℂ) (x₀ : ℝ) :
    pw' ν c₁ c₂ x₀ = pw ν (I * ν * c₁) (-I * ν * c₂) x₀ := by ext; simp [pw, pw']; ring
private lemma pw_hasDerivAt (ν c₁ c₂ : ℂ) (x₀ x : ℝ) :
    HasDerivAt (pw ν c₁ c₂ x₀) (pw' ν c₁ c₂ x₀ x) x := by
  have hd (m d : ℂ) : HasDerivAt (fun t : ℝ ↦ d * exp (m * ((t - x₀ : ℝ) : ℂ)))
      (m * d * exp (m * ((x - x₀ : ℝ) : ℂ))) x :=
    (((((hasDerivAt_id x).sub_const x₀).ofReal_comp.const_mul m).cexp).const_mul d).congr_deriv
      (by simp; ring)
  exact ((hd (I * ν) c₁).add (hd (-I * ν) c₂)).congr_deriv (by dsimp [pw']; ring)
private lemma pw_cont (ν c₁ c₂ : ℂ) (x₀ : ℝ) : Continuous (pw ν c₁ c₂ x₀) :=
  continuous_iff_continuousAt.mpr fun t ↦ (pw_hasDerivAt ν c₁ c₂ x₀ t).continuousAt
private lemma pw'_cont (ν c₁ c₂ : ℂ) (x₀ : ℝ) : Continuous (pw' ν c₁ c₂ x₀) := by
  rw [pw'_eq_pw]; exact pw_cont _ _ _ x₀
private lemma pw'_hasDerivAt {k c : ℝ} {ν : ℂ} (hν : ν ^ 2 = ((k ^ 2 - c : ℝ) : ℂ))
    (c₁ c₂ : ℂ) (x₀ x : ℝ) :
    HasDerivAt (pw' ν c₁ c₂ x₀) (((c : ℂ) - (k : ℂ) ^ 2) * pw ν c₁ c₂ x₀ x) x := by
  have hd := pw_hasDerivAt ν (I * ν * c₁) (-I * ν * c₂) x₀ x; rw [← pw'_eq_pw] at hd
  have hck : ((c : ℂ) - (k : ℂ) ^ 2) = -(ν ^ 2) := by rw [hν]; push_cast; ring
  exact hd.congr_deriv (by simp only [pw', pw, hck]; ring_nf; rw [Complex.I_sq]; ring)
private lemma pw_boundary_eq {ψ ψ' : ℝ → ℂ} (hψ : Continuous ψ) (hψ' : Continuous ψ')
    (hd : ∀ x, HasDerivAt ψ (ψ' x) x) {s : Set ℝ} (hs : IsOpen s) {x₀ : ℝ}
    [(𝓝[s] x₀).NeBot] {ν c₁ c₂ : ℂ} (heq : ∀ x ∈ s, ψ x = pw ν c₁ c₂ x₀ x) :
    ψ x₀ = c₁ + c₂ ∧ ψ' x₀ = I * ν * (c₁ - c₂) := by
  have lim {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (hfg : ∀ x ∈ s, f x = g x) :
      f x₀ = g x₀ := tendsto_nhds_unique (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (((hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds : Tendsto g (𝓝[s] x₀) _)).congr'
      (eventually_nhdsWithin_of_forall fun t ht ↦ (hfg t ht).symm))
  have h1 := lim hψ (pw_cont ν c₁ c₂ x₀) heq
  have h2 := lim hψ' (pw'_cont ν c₁ c₂ x₀) fun t ht ↦ (((pw_hasDerivAt ν c₁ c₂ x₀ t
    ).congr_of_eventuallyEq (Eventually.mono (hs.mem_nhds ht) heq)).unique (hd t)).symm
  simp only [pw, pw', sub_self, ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h1 h2
  exact ⟨h1, by linear_combination h2⟩
private lemma integral_eq_of_eqOn_Ioo {f g : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Ioo a b, f t = g t) : ∫ t in a..b, f t = ∫ t in a..b, g t := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [bwb_ae_ne a, bwb_ae_ne b] with t _ htb ht
  rw [uIoc_of_le hab] at ht; exact h t ⟨ht.1, lt_of_le_of_ne ht.2 htb⟩
private lemma transferEntries_squareBarrier {U b k : ℝ} (hb : 0 ≤ b) (hk : k ^ 2 < U) :
    let M := bwbBarrierZeroMat (bwbKappaB U (k ^ 2)) b
    transferA b (squareBarrierPotential U b) k = M 0 0 ∧
      transferB b (squareBarrierPotential U b) k = M 0 1 ∧
      transferC b (squareBarrierPotential U b) k = M 1 0 ∧
      transferD b (squareBarrierPotential U b) k = M 1 1 := by
  have e (i j : Fin 2) := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M i j)
    (transferMatrix_squareBarrier (U := U) hb hk)
  simp only [transferMatrix_apply] at e; exact ⟨e 0 0, e 0 1, e 1 0, e 1 1⟩
private lemma barrier_sol_boundary_eq {V : ℝ → ℝ} {U b k : ℝ} (hb : 0 ≤ b) (hk : k ^ 2 < U)
    (hVM : ∀ x ∈ Ioo 0 b, V x = U) {ψ ψ' : ℝ → ℂ}
    (hsol : TitchmarshWeyl.IsSchrodingerSolOn V ((k : ℂ) ^ 2) ψ ψ' Set.univ)
    {νL νR cL₁ cL₂ cR₁ cR₂ : ℂ} (hνR : νR ≠ 0) (hL : ∀ x < 0, ψ x = pw νL cL₁ cL₂ 0 x)
    (hR : ∀ x > b, ψ x = pw νR cR₁ cR₂ b x) :
    ![cR₁, cR₂] = (waveBasisMatInv νR *
      (bwbBarrierZeroMat (bwbKappaB U (k ^ 2)) b).map Complex.ofReal *
        waveBasisMat νL) *ᵥ ![cL₁, cL₂] := by
  have hψ'_c : Continuous ψ' := hsol.continuous_deriv
  have : (𝓝[Iio (0 : ℝ)] 0).NeBot := nhdsWithin_Iio_neBot le_rfl
  have : (𝓝[Ioi b] b).NeBot := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨hψ0, hψ'0⟩ := pw_boundary_eq hsol.continuous hψ'_c hsol.hasDerivAt
    isOpen_Iio hL
  obtain ⟨hψb, hψ'b⟩ := pw_boundary_eq hsol.continuous hψ'_c hsol.hasDerivAt
    isOpen_Ioi hR
  have hOn : TitchmarshWeyl.IsSchrodingerSolOn (squareBarrierPotential U b) ((k : ℂ) ^ 2)
      ψ ψ' (Icc 0 b) := by
    refine isSchrodingerSolOn_congr_ae Set.ordConnected_Icc (hsol.mono (subset_univ _)) ?_
    filter_upwards [bwb_ae_ne 0, bwb_ae_ne b] with t ht0 htb ht
    have htoo : t ∈ Ioo 0 b := ⟨lt_of_le_of_ne ht.1 ht0.symm, lt_of_le_of_ne ht.2 htb⟩
    rw [hVM t htoo, squareBarrierPotential_apply, ite_eq_left_iff.mpr fun h ↦ (h htoo).elim]
  have hEnd := transferMatrix_endpoint_eq (isCompactPotential_squareBarrier U hb) hOn
  obtain ⟨hT00, hT01, hT10, hT11⟩ := transferEntries_squareBarrier hb hk
  rw [hψ0, hψ'0, hψb, hψ'b, hT00, hT01, hT10, hT11] at hEnd
  have hvec : waveBasisMat νR *ᵥ ![cR₁, cR₂] = ((bwbBarrierZeroMat (bwbKappaB U (k ^ 2)) b).map
      Complex.ofReal) *ᵥ (waveBasisMat νL *ᵥ ![cL₁, cL₂]) := by
    ext i; fin_cases i <;>
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
          Fin.isValue, Matrix.map_apply, waveBasisMat, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        first | linear_combination hEnd.1 | linear_combination hEnd.2
  calc ![cR₁, cR₂] = (waveBasisMatInv νR * waveBasisMat νR) *ᵥ ![cR₁, cR₂] := by
        rw [waveBasisMatInv_mul hνR, Matrix.one_mulVec]
    _ = waveBasisMatInv νR *ᵥ (waveBasisMat νR *ᵥ ![cR₁, cR₂]) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = _ := by rw [hvec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
private lemma exists_barrier_scattSol {U b k cL cR : ℝ} (hb : 0 ≤ b) (hk : k ^ 2 < U)
    (νL νR cL₁ cL₂ cR₁ cR₂ : ℂ) (hνL : νL ^ 2 = ((k ^ 2 - cL : ℝ) : ℂ))
    (hνR : νR ^ 2 = ((k ^ 2 - cR : ℝ) : ℂ))
    (hW_vec : waveBasisMat νR *ᵥ ![cR₁, cR₂] = ((bwbBarrierZeroMat (bwbKappaB U (k ^ 2)) b).map
      Complex.ofReal) *ᵥ (waveBasisMat νL *ᵥ ![cL₁, cL₂])) :
    let V : ℝ → ℝ := fun x ↦ if x < 0 then cL else if x < b then U else cR
    ∃ ψ ψ' : ℝ → ℂ, TitchmarshWeyl.IsSchrodingerSolOn V ((k : ℂ) ^ 2) ψ ψ' Set.univ ∧
      (∀ x < 0, ψ x = pw νL cL₁ cL₂ 0 x) ∧ (∀ x > b, ψ x = pw νR cR₁ cR₂ b x) := by
  intro V; let φL := pw νL cL₁ cL₂ 0; let φL' := pw' νL cL₁ cL₂ 0
  let φR := pw νR cR₁ cR₂ b; let φR' := pw' νR cR₁ cR₂ b
  obtain ⟨ψ₀, ψ₀', hsol₀, hψ₀0, hψ₀'0, _⟩ :=
    existsUnique_isSchrodingerSol (isCompactPotential_squareBarrier U hb) (k : ℂ) (φL 0) (φL' 0)
  have hOn := hsol₀.mono (subset_univ (Icc 0 b))
  have hEnd := transferMatrix_endpoint_eq (isCompactPotential_squareBarrier U hb) hOn
  obtain ⟨hT00, hT01, hT10, hT11⟩ := transferEntries_squareBarrier hb hk
  have hψ₀_end : ψ₀ b = φR b ∧ ψ₀' b = φR' b := by
    have hc (i : Fin 2) := congrArg (fun v : Fin 2 → ℂ ↦ v i) hW_vec
    have h0 := hc 0; have h1 := hc 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.map_apply,
      waveBasisMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    rw [hψ₀0, hψ₀'0, hT00, hT01, hT10, hT11] at hEnd
    dsimp only [φL, φL', φR, φR', pw, pw'] at hEnd ⊢
    simp only [sub_self, ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at hEnd ⊢
    exact ⟨by linear_combination hEnd.1 - h0, by linear_combination hEnd.2 - h1⟩
  let ψ' (x : ℝ) : ℂ := if x ≤ 0 then φL' x else if x ≤ b then ψ₀' x else φR' x
  let ψ (x : ℝ) : ℂ := φL 0 + ∫ t in (0 : ℝ)..x, ψ' t
  have hψ₀'_c : Continuous ψ₀' := hsol₀.continuous_deriv
  have hψ'_c : Continuous ψ' := (pw'_cont _ _ _ _).if_le
    (hψ₀'_c.if_le (pw'_cont _ _ _ _) continuous_id continuous_const fun _ hx ↦ hx ▸ hψ₀_end.2)
    continuous_id continuous_const fun _ hx ↦ by simp [φL', hx, hb, hψ₀'0]
  have hψ_d : ∀ x, HasDerivAt ψ (ψ' x) x := fun x ↦ (intervalIntegral.integral_hasDerivAt_right
    (hψ'_c.intervalIntegrable 0 x) (hψ'_c.stronglyMeasurableAtFilter volume (𝓝 x))
    hψ'_c.continuousAt).const_add (φL 0)
  have hψ_c : Continuous ψ := continuous_iff_continuousAt.mpr fun x ↦ (hψ_d x).continuousAt
  have hpw_int (ν d₁ d₂ : ℂ) (x₀ p q : ℝ) :
      ∫ t in p..q, pw' ν d₁ d₂ x₀ t = pw ν d₁ d₂ x₀ q - pw ν d₁ d₂ x₀ p :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ pw_hasDerivAt _ _ _ _ t)
      ((pw'_cont _ _ _ _).intervalIntegrable p q)
  have hpw_dint {c : ℝ} {ν d₁ d₂ : ℂ} (hν : ν ^ 2 = ((k ^ 2 - c : ℝ) : ℂ)) (x₀ p q : ℝ) :
      ∫ t in p..q, ((c : ℂ) - (k : ℂ) ^ 2) * pw ν d₁ d₂ x₀ t =
        pw' ν d₁ d₂ x₀ q - pw' ν d₁ d₂ x₀ p :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ pw'_hasDerivAt hν _ _ _ t)
      ((continuous_const.mul (pw_cont _ _ _ _)).intervalIntegrable p q)
  have hψ_L {x : ℝ} (hx : x ≤ 0) : ψ x = φL x := by
    have hi : ∫ t in (0 : ℝ)..x, ψ' t = ∫ t in (0 : ℝ)..x, φL' t :=
      intervalIntegral.integral_congr fun t ht ↦ by rw [uIcc_of_ge hx] at ht; simp [ψ', ht.2]
    dsimp only [ψ]; rw [hi, hpw_int]; ring
  have hψ_M {x : ℝ} (hx0 : 0 ≤ x) (hxb : x ≤ b) : ψ x = ψ₀ x := by
    have hi : ∫ t in (0 : ℝ)..x, ψ' t = ∫ t in (0 : ℝ)..x, ψ₀' t :=
      integral_eq_of_eqOn_Ioo hx0 fun t ht ↦ by simp [ψ', not_le.mpr ht.1, ht.2.le.trans hxb]
    have hsub := hOn.sub_eq_integral_deriv (by
      rw [uIcc_of_le hx0]; exact fun t ht ↦ ⟨ht.1, ht.2.trans hxb⟩)
    dsimp only [ψ]; rw [hi, ← hψ₀0]; linear_combination -hsub
  have hψ_R {x : ℝ} (hxb : b < x) : ψ x = φR x := by
    have hi1 : ∫ t in (0 : ℝ)..b, ψ' t = ∫ t in (0 : ℝ)..b, ψ₀' t :=
      integral_eq_of_eqOn_Ioo hb fun t ht ↦ by simp [ψ', not_le.mpr ht.1, ht.2.le]
    have hi2 : ∫ t in b..x, ψ' t = ∫ t in b..x, φR' t := integral_eq_of_eqOn_Ioo hxb.le
      fun t ht ↦ by simp [ψ', not_le.mpr (hb.trans_lt ht.1), not_le.mpr ht.1]
    have hE := hOn.sub_eq_integral_deriv (by rw [uIcc_of_le hb])
    dsimp only [ψ]; rw [← intervalIntegral.integral_add_adjacent_intervals
      (hψ'_c.intervalIntegrable 0 b) (hψ'_c.intervalIntegrable b x), hi1, hi2, hpw_int]
    rw [hψ₀0, hψ₀_end.1] at hE; linear_combination -hE
  have hV_loc : LocallyIntegrable (fun t : ℝ ↦ (V t : ℂ)) volume := by
    rw [show (fun t : ℝ ↦ (V t : ℂ)) = fun t ↦ (Iio 0).indicator (fun _ ↦ (cL : ℂ)) t +
        (Ico 0 b).indicator (fun _ ↦ (U : ℂ)) t + (Ici b).indicator (fun _ ↦ (cR : ℂ)) t by
      ext t
      by_cases h1 : t < 0
      · simp [V, h1, show ¬(b ≤ t) by linarith]
      · by_cases h2 : t < b
        · simp [V, h1, h2, not_lt.mp h1]
        · simp [V, h1, h2, not_lt.mp h2]]
    exact (((locallyIntegrable_const _).indicator measurableSet_Iio).add
      ((locallyIntegrable_const _).indicator measurableSet_Ico)).add
      ((locallyIntegrable_const _).indicator measurableSet_Ici)
  have hloc : LocallyIntegrable (fun t : ℝ ↦ ((V t : ℂ) - (k : ℂ) ^ 2) * ψ t) volume :=
    (hV_loc.sub (locallyIntegrable_const _)).mul_continuous hψ_c
  have hloc_int (p q : ℝ) : IntervalIntegrable (fun t : ℝ ↦ ((V t : ℂ) - (k : ℂ) ^ 2) * ψ t)
      volume p q :=
    intervalIntegrable_iff.mpr ((hloc.integrableOn_isCompact isCompact_uIcc).mono_set
      uIoc_subset_uIcc)
  have hint_0 : ∀ x : ℝ, ψ' x = ψ' 0 + ∫ t in (0 : ℝ)..x, ((V t : ℂ) - (k : ℂ) ^ 2) * ψ t := by
    intro x
    rw [show ψ' 0 = φL' 0 by simp [ψ']]
    have hint_mid {y : ℝ} (hy0 : 0 ≤ y) (hyb : y ≤ b) :
        ∫ t in (0 : ℝ)..y, ((V t : ℂ) - (k : ℂ) ^ 2) * ψ t =
          ∫ t in (0 : ℝ)..y, ((squareBarrierPotential U b t : ℂ) - (k : ℂ) ^ 2) * ψ₀ t :=
      integral_eq_of_eqOn_Ioo hy0 fun t ht ↦ by
        have htoo : t ∈ Ioo 0 b := ⟨ht.1, ht.2.trans_le hyb⟩
        simp [V, not_lt.mpr htoo.1.le, htoo.2, squareBarrierPotential_apply, htoo,
          hψ_M htoo.1.le htoo.2.le]
    by_cases hx0 : x ≤ 0
    · have hcon : ∫ t in (0 : ℝ)..x, ((V t : ℂ) - (k : ℂ) ^ 2) * ψ t =
          ∫ t in (0 : ℝ)..x, ((cL : ℂ) - (k : ℂ) ^ 2) * φL t := by
        rw [intervalIntegral.integral_symm x 0, intervalIntegral.integral_symm x 0]; congr 1
        exact integral_eq_of_eqOn_Ioo hx0 fun t ht ↦ by simp [V, ht.2, hψ_L ht.2.le]
      rw [show ψ' x = φL' x by simp [ψ', hx0], hcon, hpw_dint hνL]; ring
    · have hx0' : 0 < x := lt_of_not_ge hx0
      by_cases hxb : x ≤ b
      · have hEnd_d := hOn.deriv_sub_eq_integral ⟨le_rfl, hb⟩ ⟨hx0'.le, hxb⟩
        rw [hψ₀'0] at hEnd_d
        rw [show ψ' x = ψ₀' x by simp [ψ', hx0'.not_ge, hxb], hint_mid hx0'.le hxb]
        linear_combination hEnd_d
      · have hxb' : b < x := lt_of_not_ge hxb
        have hiR : ∫ t in b..x, ((V t : ℂ) - (k : ℂ) ^ 2) * ψ t =
            ∫ t in b..x, ((cR : ℂ) - (k : ℂ) ^ 2) * φR t := integral_eq_of_eqOn_Ioo hxb'.le
          fun t ht ↦ by simp [V, not_lt.mpr (hb.trans_lt ht.1).le, not_lt.mpr ht.1.le, hψ_R ht.1]
        rw [show ψ' x = φR' x by simp [ψ', (hb.trans_lt hxb').not_ge, hxb'.not_ge],
          ← intervalIntegral.integral_add_adjacent_intervals (hloc_int 0 b) (hloc_int b x),
          hint_mid hb le_rfl, hiR, hpw_dint hνR]
        have hEnd_d := hOn.deriv_sub_eq_integral ⟨le_rfl, hb⟩ ⟨hb, le_rfl⟩
        rw [hψ₀'0, hψ₀_end.2] at hEnd_d; linear_combination hEnd_d
  refine ⟨ψ, ψ', ?_, fun x hx ↦ hψ_L hx.le, fun x hx ↦ hψ_R hx⟩
  rw [TitchmarshWeyl.isSchrodingerSolOn_iff]
  refine ⟨hψ'_c.continuousOn, fun x _ ↦ (hψ_d x).hasDerivWithinAt, fun p _ q _ _ ↦ ?_⟩
  refine ⟨hloc_int p q, ?_⟩
  have hadj := intervalIntegral.integral_add_adjacent_intervals (hloc_int 0 p) (hloc_int p q)
  linear_combination hint_0 q - hint_0 p - hadj
private lemma bwb_step_aux {U V₀ E : ℝ} (hE0 : 0 < E) (hEU : E < U) (hV₀ : 0 < V₀) :
    swWaveK E ^ 2 < U ∧ (swWaveK E : ℂ) ^ 2 = (E : ℂ) ∧
      (swWaveQ V₀ E : ℂ) ^ 2 = ((swWaveK E ^ 2 - (-V₀) : ℝ) : ℂ) ∧
      bwbKappaB U (swWaveK E ^ 2) = bwbKappaB U E := by
  have hksq : swWaveK E ^ 2 = E := by rw [swWaveK_apply, Real.sq_sqrt hE0.le]
  refine ⟨by rw [hksq]; exact hEU, by exact_mod_cast hksq, ?_,
    by rw [bwbKappaB_apply, bwbKappaB_apply, hksq]⟩
  rw [hksq, swWaveQ_apply, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; ring

/-- Left-barrier scattering relation `eq:leftbarrier-scatt` and transfer matrix `eq:ML-def`. -/
theorem leftBarrier_scatt_step {U V₀ b E : ℝ} (hE0 : 0 < E) (hEU : E < U) (hV₀ : 0 < V₀)
    (hb : 0 ≤ b) {ψ ψ' : ℝ → ℂ} {aL bL cp cm : ℂ}
    (hsol : TitchmarshWeyl.IsSchrodingerSolOn (leftBarrierPotential U V₀ b) (E : ℂ) ψ ψ' Set.univ)
    (hL : ∀ x < 0, ψ x = aL * exp (I * (swWaveK E : ℂ) * (x : ℂ)) +
      bL * exp (-I * (swWaveK E : ℂ) * (x : ℂ)))
    (hR : ∀ x > b, ψ x = cp * exp (I * (swWaveQ V₀ E : ℂ) * ((x - b : ℝ) : ℂ)) +
      cm * exp (-I * (swWaveQ V₀ E : ℂ) * ((x - b : ℝ) : ℂ))) :
    let rL := singleBarrierReflL U V₀ b E; let tL := singleBarrierTransL U V₀ b E
    let rR := singleBarrierReflR U V₀ b E; let tR := singleBarrierTransR U V₀ b E
    ![cp, cm] = bwbMatrixL rL tL rR tR *ᵥ ![aL, bL] ∧
      bL = rL * aL + tR * cm ∧ cp = tL * aL + rR * cm := by
  obtain ⟨_, hq, _, _⟩ := bwb_scales_pos hE0 hEU hV₀
  obtain ⟨hk_lt, hE_sq, _, hκ_eq⟩ := bwb_step_aux hE0 hEU hV₀
  have hbnd := barrier_sol_boundary_eq hb hk_lt
    (fun x hx ↦ by simp [leftBarrierPotential_apply, not_lt.mpr hx.1.le, hx.2]) (hE_sq ▸ hsol)
    (ofReal_ne_zero.mpr hq.ne')
    (fun x hx ↦ by simpa only [pw, sub_zero, ofReal_zero] using hL x hx) hR
  rw [hκ_eq, waveBasis_conj_barrierL hE0 hEU hV₀] at hbnd
  have htR := singleBarrierTransR_ne_zero (b := b) hE0 hEU hV₀
  have h0 := congrArg (fun v : Fin 2 → ℂ ↦ v 0) hbnd
  have h1 := congrArg (fun v : Fin 2 → ℂ ↦ v 1) hbnd
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, bwbMatrixL_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hbL : bL = singleBarrierReflL U V₀ b E * aL + singleBarrierTransR U V₀ b E * cm := by
    rw [eq_comm] at h1; field_simp [htR] at h1 ⊢; linear_combination h1
  exact ⟨hbnd, hbL, by rw [h0, hbL]; field_simp [htR]; ring⟩

/-- Existence of a left-barrier Carathéodory scattering solution for any incoming `(a_L, c_-)`. -/
theorem exists_leftBarrier_scattSol {U V₀ b E : ℝ} (hE0 : 0 < E) (hEU : E < U) (hV₀ : 0 < V₀)
    (hb : 0 ≤ b) (aL cm : ℂ) :
    let rL := singleBarrierReflL U V₀ b E; let tL := singleBarrierTransL U V₀ b E
    let rR := singleBarrierReflR U V₀ b E; let tR := singleBarrierTransR U V₀ b E
    let bL := rL * aL + tR * cm; let cp := tL * aL + rR * cm
    ∃ ψ ψ' : ℝ → ℂ,
      TitchmarshWeyl.IsSchrodingerSolOn (leftBarrierPotential U V₀ b) (E : ℂ) ψ ψ' Set.univ ∧
      (∀ x < 0, ψ x = aL * exp (I * (swWaveK E : ℂ) * (x : ℂ)) +
        bL * exp (-I * (swWaveK E : ℂ) * (x : ℂ))) ∧
      (∀ x > b, ψ x = cp * exp (I * (swWaveQ V₀ E : ℂ) * ((x - b : ℝ) : ℂ)) +
        cm * exp (-I * (swWaveQ V₀ E : ℂ) * ((x - b : ℝ) : ℂ))) := by
  intro rL tL rR tR bL cp
  obtain ⟨_, hq, _, _⟩ := bwb_scales_pos hE0 hEU hV₀
  obtain ⟨hk2, hE_sq, hq2, hκ_eq⟩ := bwb_step_aux hE0 hEU hV₀
  have htR := singleBarrierTransR_ne_zero (b := b) hE0 hEU hV₀
  have hrel := mat_conj_right (ofReal_ne_zero.mpr hq.ne')
    (waveBasis_conj_barrierL (b := b) hE0 hEU hV₀)
  have hW_vec : waveBasisMat (swWaveQ V₀ E : ℂ) *ᵥ ![cp, cm] =
      ((bwbBarrierZeroMat (bwbKappaB U (swWaveK E ^ 2)) b).map Complex.ofReal) *ᵥ
        (waveBasisMat (swWaveK E : ℂ) *ᵥ ![aL, bL]) := by
    rw [hκ_eq, Matrix.mulVec_mulVec, hrel, ← Matrix.mulVec_mulVec]; congr 1; ext i; fin_cases i <;>
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
          Fin.isValue, bwbMatrixL_apply, Matrix.cons_val_zero, Matrix.cons_val_one, cp, bL,
          rL, tL, rR, tR]; field_simp [htR]; ring
  simpa only [leftBarrierPotential_def, hE_sq, pw, sub_zero, ofReal_zero] using
    exists_barrier_scattSol (cL := 0) (cR := -V₀) hb hk2 (swWaveK E : ℂ) (swWaveQ V₀ E : ℂ)
      aL bL cp cm (by simp) hq2 hW_vec

/-- Mirror right-barrier scattering relation `eq:MR-def`. -/
theorem rightBarrier_scatt_step {U V₀ b E : ℝ} (hE0 : 0 < E) (hEU : E < U) (hV₀ : 0 < V₀)
    (hb : 0 ≤ b) {ψ ψ' : ℝ → ℂ} {dp dm bR aR : ℂ}
    (hsol : TitchmarshWeyl.IsSchrodingerSolOn (rightBarrierPotential U V₀ b) (E : ℂ) ψ ψ' Set.univ)
    (hL : ∀ x < 0, ψ x = dp * exp (I * (swWaveQ V₀ E : ℂ) * (x : ℂ)) +
      dm * exp (-I * (swWaveQ V₀ E : ℂ) * (x : ℂ)))
    (hR : ∀ x > b, ψ x = bR * exp (I * (swWaveK E : ℂ) * ((x - b : ℝ) : ℂ)) +
      aR * exp (-I * (swWaveK E : ℂ) * ((x - b : ℝ) : ℂ))) :
    ![bR, aR] = bwbMatrixR (singleBarrierReflL U V₀ b E) (singleBarrierTransL U V₀ b E)
      (singleBarrierReflR U V₀ b E) (singleBarrierTransR U V₀ b E) *ᵥ ![dp, dm] := by
  obtain ⟨hk, _, _, _⟩ := bwb_scales_pos hE0 hEU hV₀
  obtain ⟨hk_lt, hE_sq, _, hκ_eq⟩ := bwb_step_aux hE0 hEU hV₀
  have hbnd := barrier_sol_boundary_eq hb hk_lt
    (fun x hx ↦ by simp [rightBarrierPotential_apply, not_lt.mpr hx.1.le, hx.2]) (hE_sq ▸ hsol)
    (ofReal_ne_zero.mpr hk.ne')
    (fun x hx ↦ by simpa only [pw, sub_zero, ofReal_zero] using hL x hx) hR
  rwa [hκ_eq, waveBasis_conj_barrierR hE0 hEU hV₀] at hbnd

/-- Existence of a right-barrier Carathéodory scattering solution for any incoming `(d_+, a_R)`. -/
theorem exists_rightBarrier_scattSol {U V₀ b E : ℝ} (hE0 : 0 < E) (hEU : E < U) (hV₀ : 0 < V₀)
    (hb : 0 ≤ b) (dp aR : ℂ) :
    let rL := singleBarrierReflL U V₀ b E; let tL := singleBarrierTransL U V₀ b E
    let rR := singleBarrierReflR U V₀ b E; let tR := singleBarrierTransR U V₀ b E
    let dm := rR * dp + tL * aR; let bR := tR * dp + rL * aR
    ∃ ψ ψ' : ℝ → ℂ,
      TitchmarshWeyl.IsSchrodingerSolOn (rightBarrierPotential U V₀ b) (E : ℂ) ψ ψ' Set.univ ∧
      (∀ x < 0, ψ x = dp * exp (I * (swWaveQ V₀ E : ℂ) * (x : ℂ)) +
        dm * exp (-I * (swWaveQ V₀ E : ℂ) * (x : ℂ))) ∧
      (∀ x > b, ψ x = bR * exp (I * (swWaveK E : ℂ) * ((x - b : ℝ) : ℂ)) +
        aR * exp (-I * (swWaveK E : ℂ) * ((x - b : ℝ) : ℂ))) := by
  intro rL tL rR tR dm bR
  obtain ⟨hk, _, _, _⟩ := bwb_scales_pos hE0 hEU hV₀
  obtain ⟨hk2, hE_sq, hq2, hκ_eq⟩ := bwb_step_aux hE0 hEU hV₀
  have htL := singleBarrierTransL_ne_zero (b := b) hE0 hEU hV₀
  have hrel := mat_conj_right (ofReal_ne_zero.mpr hk.ne')
    (waveBasis_conj_barrierR (b := b) hE0 hEU hV₀)
  have hW_vec : waveBasisMat (swWaveK E : ℂ) *ᵥ ![bR, aR] =
      ((bwbBarrierZeroMat (bwbKappaB U (swWaveK E ^ 2)) b).map Complex.ofReal) *ᵥ
        (waveBasisMat (swWaveQ V₀ E : ℂ) *ᵥ ![dp, dm]) := by
    rw [hκ_eq, Matrix.mulVec_mulVec, hrel, ← Matrix.mulVec_mulVec]; congr 1; ext i; fin_cases i <;>
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
          Fin.isValue, bwbMatrixR_apply, Matrix.cons_val_zero, Matrix.cons_val_one, bR, dm,
          rL, tL, rR, tR]; field_simp [htL]; ring
  simpa only [rightBarrierPotential_def, hE_sq, pw, sub_zero, ofReal_zero] using
    exists_barrier_scattSol (cL := -V₀) (cR := 0) hb hk2 (swWaveQ V₀ E : ℂ) (swWaveK E : ℂ)
      dp dm bR aR hq2 (by simp) hW_vec

/-! ### 4. Exact Cavity Composition, ODE Match (`eq:t-bwb-exact`), and Polar Form -/

/-- Nonvanishing of the cavity Fabry--Pérot denominator `1 - r_R² e^{2 i q a}` (`0 < E < U`). -/
theorem bwbTransComp_denom_ne_zero {U V₀ b E : ℝ} (hE0 : 0 < E) (hEU : E < U) (hV₀ : 0 < V₀)
    (q a : ℝ) :
    1 - singleBarrierReflR U V₀ b E ^ 2 * exp (2 * I * (q : ℂ) * (a : ℂ)) ≠ 0 := by
  have hρ := (bwbReflProb_pos_and_lt_one (b := b) hE0 hEU hV₀).2; rw [bwbReflProb_apply] at hρ
  have hexp : ‖exp (2 * I * (q : ℂ) * (a : ℂ))‖ = 1 := by
    rw [show 2 * I * (q : ℂ) * (a : ℂ) = (((2 * q * a : ℝ) : ℂ)) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hlt : ‖singleBarrierReflR U V₀ b E ^ 2 * exp (2 * I * (q : ℂ) * (a : ℂ))‖ < 1 := by
    rwa [norm_mul, norm_pow, hexp, mul_one]
  intro h0; linarith [(show singleBarrierReflR U V₀ b E ^ 2 * exp (2 * I * (q : ℂ) * (a : ℂ)) =
    1 by linear_combination -h0) ▸ hlt, norm_one (α := ℂ)]

/-- Exact left-incidence cavity matrix composition `(M_R P_q(a) M_L) [1, b_L] = [t_bwb, 0]`
(`eq:full-bwb-transfer`, `eq:t-bwb-exact`). -/
theorem bwb_matrix_comp_leftIncidence {rL tL rR tR : ℂ} {q a : ℝ} (htL : tL ≠ 0) (htR : tR ≠ 0)
    (hden : 1 - rR ^ 2 * exp (2 * I * (q : ℂ) * (a : ℂ)) ≠ 0) :
    let bL := rL + tL * tR * rR * exp (2 * I * (q : ℂ) * (a : ℂ)) /
      (1 - rR ^ 2 * exp (2 * I * (q : ℂ) * (a : ℂ)))
    (bwbMatrixR rL tL rR tR * bwbWellProp q a * bwbMatrixL rL tL rR tR) *ᵥ ![1, bL] =
      ![bwbTransComp tL tR rR q a, 0] := by
  intro bL
  have h2 : exp (2 * I * (q : ℂ) * (a : ℂ)) = exp (I * (q : ℂ) * (a : ℂ)) ^ 2 := by
    rw [sq, ← Complex.exp_add]; congr 1; ring
  have hm : exp (-I * (q : ℂ) * (a : ℂ)) = (exp (I * (q : ℂ) * (a : ℂ)))⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; ring
  rw [h2] at hden; ext i; fin_cases i <;>
    · simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta,
        Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, bwbMatrixR_apply,
        bwbWellProp_apply, bwbMatrixL_apply, bwbTransComp_apply, bL]
      rw [h2, hm]; field_simp [htL, htR, hden, Complex.exp_ne_zero]; ring

private lemma bwb_cramer_elim {A B C D k t b : ℂ} (hdet : A * D - B * C = 1)
    (h1 : A * (1 + b) + B * (I * k + -(I * k * b)) = t)
    (h2 : C * (1 + b) + D * (I * k + -(I * k * b)) = I * k * t) :
    t * (I * k * (A + D) + k ^ 2 * B - C) = 2 * I * k := by
  have ht1 : D * t - B * (I * k * t) = 1 + b := by
    linear_combination -D * h1 + B * h2 + (1 + b) * hdet
  have ht2 : -C * t + A * (I * k * t) = I * k * (1 - b) := by
    linear_combination -A * h2 + C * h1 + (I * k * (1 - b)) * hdet
  have hI2 : I ^ 2 + 1 = 0 := by rw [Complex.I_sq]; norm_num
  linear_combination I * k * ht1 + ht2 + B * k ^ 2 * t * hI2

/-- Exact ODE-to-composition identity `transFactor (2b + a) V_bwb (√E) = bwbTransComp`
(`eq:t-bwb-exact`) for `0 < E < U`, `0 < V₀`, `0 ≤ a`, `0 ≤ b`. -/
theorem transFactor_bwb_eq_bwbTransComp {U V₀ a b E : ℝ} (hE0 : 0 < E) (hEU : E < U) (hV₀ : 0 < V₀)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    transFactor (2 * b + a) (bwbPotential U V₀ a b) (Real.sqrt E) =
      bwbTransComp (singleBarrierTransL U V₀ b E) (singleBarrierTransR U V₀ b E)
        (singleBarrierReflR U V₀ b E) (swWaveQ V₀ E) a := by
  obtain ⟨hk, hq, _, _⟩ := bwb_scales_pos hE0 hEU hV₀
  let k := swWaveK E; let q := swWaveQ V₀ E; let L := 2 * b + a; let V := bwbPotential U V₀ a b
  have hV := isCompactPotential_bwb (U := U) (V₀ := V₀) ha hb
  have hk_sq : k ^ 2 = E := by dsimp only [k]; rw [swWaveK_apply, Real.sq_sqrt hE0.le]
  have hT := transferMatrix_bwb (U := U) (V₀ := V₀) (a := a) (b := b) (k := k) hV₀ ha hb
    (by rw [hk_sq]; exact hEU)
  rw [hk_sq, show Real.sqrt (E + V₀) = q from (swWaveQ_apply V₀ E).symm] at hT
  set rL := singleBarrierReflL U V₀ b E; set tL := singleBarrierTransL U V₀ b E
  set rR := singleBarrierReflR U V₀ b E; set tR := singleBarrierTransR U V₀ b E
  let MB := (bwbBarrierZeroMat (bwbKappaB U E) b).map Complex.ofReal
  let MW := (wellZeroMat q a).map Complex.ofReal
  let Wk := waveBasisMat (k : ℂ); let Wq := waveBasisMat (q : ℂ)
  have hL_rel : MB * Wk = Wq * bwbMatrixL rL tL rR tR :=
    mat_conj_right (ofReal_ne_zero.mpr hq.ne') (waveBasis_conj_barrierL hE0 hEU hV₀)
  have hW_rel : MW * Wq = Wq * bwbWellProp q a :=
    mat_conj_right (ofReal_ne_zero.mpr hq.ne') (waveBasis_conj_well (a := a) hq.ne')
  have hR_rel : MB * Wq = Wk * bwbMatrixR rL tL rR tR :=
    mat_conj_right (ofReal_ne_zero.mpr hk.ne') (waveBasis_conj_barrierR hE0 hEU hV₀)
  have hTc : (transferMatrix L V k).map Complex.ofReal = MB * MW * MB := by
    rw [hT]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [MB, MW, Matrix.mul_apply, Fin.sum_univ_two]
  have hprod : (transferMatrix L V k).map Complex.ofReal * Wk =
      Wk * (bwbMatrixR rL tL rR tR * bwbWellProp q a * bwbMatrixL rL tL rR tR) := by
    calc (transferMatrix L V k).map Complex.ofReal * Wk = MB * (MW * (MB * Wk)) := by
          rw [hTc, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = MB * ((MW * Wq) * bwbMatrixL rL tL rR tR) := by rw [hL_rel, Matrix.mul_assoc]
      _ = (MB * Wq) * (bwbWellProp q a * bwbMatrixL rL tL rR tR) := by
          rw [hW_rel, Matrix.mul_assoc, ← Matrix.mul_assoc]
      _ = _ := by rw [hR_rel, Matrix.mul_assoc, ← Matrix.mul_assoc]; simp only [Matrix.mul_assoc]
  have hcomp := bwb_matrix_comp_leftIncidence (rL := rL) (q := q) (a := a)
    (singleBarrierTransL_ne_zero (b := b) hE0 hEU hV₀)
    (singleBarrierTransR_ne_zero (b := b) hE0 hEU hV₀)
    (bwbTransComp_denom_ne_zero (b := b) hE0 hEU hV₀ q a)
  set bL := rL + tL * tR * rR * exp (2 * I * (q : ℂ) * (a : ℂ)) /
    (1 - rR ^ 2 * exp (2 * I * (q : ℂ) * (a : ℂ)))
  have hvec : (transferMatrix L V k).map Complex.ofReal *ᵥ (Wk *ᵥ ![1, bL]) =
      Wk *ᵥ ![bwbTransComp tL tR rR q a, 0] := by
    rw [Matrix.mulVec_mulVec, hprod, ← Matrix.mulVec_mulVec, hcomp]
  have h1 := congrArg (fun v : Fin 2 → ℂ ↦ v 0) hvec
  have h2 := congrArg (fun v : Fin 2 → ℂ ↦ v 1) hvec
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.map_apply,
    transferMatrix_apply, Wk, waveBasisMat, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_mul, mul_one, mul_zero, add_zero, neg_mul] at h1 h2
  have hdet : (transferA L V k : ℂ) * (transferD L V k : ℂ) -
      (transferB L V k : ℂ) * (transferC L V k : ℂ) = 1 := by
    exact_mod_cast transfer_det_eq_one hV k
  have hΔ : scattDenom L V k ≠ 0 := scattDenom_ne_zero hV hk.ne'
  rw [← swWaveK_apply E, transFactor_apply, eq_comm]; apply mul_right_cancel₀ hΔ
  rw [div_mul_cancel₀ _ hΔ, scattDenom_apply]; exact bwb_cramer_elim (b := bL) hdet h1 h2

/-- Polar form `t_bwb(E) = T(E) e^{i (χ + q a)} / (1 - ρ(E) e^{i Θ(E)})`
(`eq:t-bwb-Theta-correct`). -/
theorem bwbTransComp_polar {U V₀ b E : ℝ} (hE0 : 0 < E) (hEU : E < U) (hV₀ : 0 < V₀)
    (q a : ℝ) {φR χ : ℝ}
    (hrR : singleBarrierReflR U V₀ b E =
      (Real.sqrt (bwbReflProb U V₀ b E) : ℂ) * exp (I * (φR : ℂ)))
    (htLR : singleBarrierTransL U V₀ b E * singleBarrierTransR U V₀ b E =
      (bwbSingleTransMag U V₀ b E : ℂ) * exp (I * (χ : ℂ))) :
    bwbTransComp (singleBarrierTransL U V₀ b E) (singleBarrierTransR U V₀ b E)
        (singleBarrierReflR U V₀ b E) q a =
      ((bwbSingleTransMag U V₀ b E : ℂ) * exp (I * ((χ + q * a : ℝ) : ℂ))) /
        (1 - (bwbReflProb U V₀ b E : ℂ) * exp (I * ((2 * q * a + 2 * φR : ℝ) : ℂ))) := by
  have hρ := (bwbReflProb_pos_and_lt_one (b := b) hE0 hEU hV₀).1
  rw [bwbTransComp_apply, htLR, hrR, mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt hρ.le,
    mul_assoc, ← Complex.exp_add, ← Complex.exp_nat_mul, mul_assoc (_ : ℂ) (exp _),
    ← Complex.exp_add]
  congr 1
  · congr 2; push_cast; ring
  · congr 3; push_cast; ring

/-! ### 5. Case-1 Source Erratum and Repair (`eq:deltaP-bwb`, `eq:delta-sm-bwb`) -/

/-- Repaired phase derivative: `bwbTransComp` already equals `transFactor`, so its phase derivative
agrees with `peresClock` on `(0, U)`. -/
theorem bwb_repaired_phaseDeriv_eq_peresClock {U V₀ a b E : ℝ} (hE0 : 0 < E) (hEU : E < U)
    (hV₀ : 0 < V₀) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    phaseDeriv (fun e ↦ bwbTransComp (singleBarrierTransL U V₀ b e)
      (singleBarrierTransR U V₀ b e) (singleBarrierReflR U V₀ b e) (swWaveQ V₀ e) a) E =
      peresClock (2 * b + a) (bwbPotential U V₀ a b) E := by
  have hev : (fun e ↦ bwbTransComp (singleBarrierTransL U V₀ b e)
      (singleBarrierTransR U V₀ b e) (singleBarrierReflR U V₀ b e) (swWaveQ V₀ e) a) =ᶠ[𝓝 E]
      (fun e ↦ transFactor (2 * b + a) (bwbPotential U V₀ a b) (Real.sqrt e)) :=
    Eventually.mono (isOpen_Ioo.mem_nhds ⟨hE0, hEU⟩) fun _ he ↦
      (transFactor_bwb_eq_bwbTransComp he.1 he.2 hV₀ ha hb).symm
  rw [peresClock_apply, phaseDeriv_apply, phaseDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]

/-- Literal `eq:deltaP-bwb` erratum identity: multiplying `bwbTransComp` by `exp(i √E (2b + a))`
double-counts the free-propagation phase and shifts `peresClock` by `+(2b + a) / (2 √E)`. -/
theorem bwb_literal_phaseDeriv_eq_peresClock_add {U V₀ a b E : ℝ} (hE0 : 0 < E) (hEU : E < U)
    (hV₀ : 0 < V₀) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    phaseDeriv (fun e ↦ bwbTransComp (singleBarrierTransL U V₀ b e)
      (singleBarrierTransR U V₀ b e) (singleBarrierReflR U V₀ b e) (swWaveQ V₀ e) a *
      exp (I * (Real.sqrt e : ℂ) * ((2 * b + a : ℝ) : ℂ))) E =
      peresClock (2 * b + a) (bwbPotential U V₀ a b) E + (2 * b + a) / (2 * Real.sqrt E) := by
  have hV := isCompactPotential_bwb (U := U) (V₀ := V₀) ha hb
  obtain ⟨w', hw', _⟩ := hasDerivAt_transFactor_sqrt hV hE0
  let L := 2 * b + a; let tf := transFactor L (bwbPotential U V₀ a b) (Real.sqrt E)
  let eL := exp (I * (Real.sqrt E : ℂ) * (L : ℂ))
  have hexp := (((Real.hasDerivAt_sqrt hE0.ne').ofReal_comp.const_mul I).mul_const (L : ℂ)).cexp
  have hev : (fun e ↦ bwbTransComp (singleBarrierTransL U V₀ b e)
      (singleBarrierTransR U V₀ b e) (singleBarrierReflR U V₀ b e) (swWaveQ V₀ e) a *
      exp (I * (Real.sqrt e : ℂ) * (L : ℂ))) =ᶠ[𝓝 E]
      (fun e ↦ transFactor L (bwbPotential U V₀ a b) (Real.sqrt e) *
        exp (I * (Real.sqrt e : ℂ) * (L : ℂ))) := Eventually.mono (isOpen_Ioo.mem_nhds ⟨hE0, hEU⟩)
    fun e he ↦ by dsimp only [L]; rw [transFactor_bwb_eq_bwbTransComp he.1 he.2 hV₀ ha hb]
  have hprod := (hw'.mul hexp).congr_of_eventuallyEq hev
  have htf_ne : tf ≠ 0 := by
    dsimp only [tf]; rw [transFactor_apply]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero)
      (ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hE0)))
      (scattDenom_ne_zero hV (Real.sqrt_ne_zero'.mpr hE0))
  have hdiv : (w' * eL + tf * (eL * (I * ((1 / (2 * Real.sqrt E) : ℝ) : ℂ) * (L : ℂ)))) /
      (tf * eL) = w' / tf + I * ((L / (2 * Real.sqrt E) : ℝ) : ℂ) := by
    rw [add_div, mul_div_mul_right _ _ (Complex.exp_ne_zero _),
      mul_div_mul_left _ _ htf_ne, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]; push_cast; ring
  rw [phaseDeriv_apply, peresClock_apply, phaseDeriv_apply, hprod.deriv, hw'.deriv,
    hev.eq_of_nhds, show (w' * eL + tf * _) / (tf * eL) = w' / tf + _ from hdiv,
    add_im, mul_im, I_re, I_im, ofReal_re, ofReal_im]; ring

/-- Case-1 erratum theorem: adding `bwbThrLength / √E` to the literal `eq:deltaP-bwb` phase
derivative leaves an uncancelled `(2b + a)/(2 √E)` singularity and fails to be `O(√E)`. -/
theorem bwb_literal_deltaP_erratum {U V₀ a b : ℝ} (hU : 0 < U) (hV₀ : 0 < V₀) (ha : 0 < a)
    (hb : 0 < b) (hC0 : bwbZeroC U V₀ a b ≠ 0) :
    ¬ ((fun E : ℝ ↦
      phaseDeriv (fun e ↦ bwbTransComp (singleBarrierTransL U V₀ b e)
        (singleBarrierTransR U V₀ b e) (singleBarrierReflR U V₀ b e) (swWaveQ V₀ e) a *
        exp (I * (Real.sqrt e : ℂ) * ((2 * b + a : ℝ) : ℂ))) E +
      bwbThrLength U V₀ a b / Real.sqrt E) =O[𝓝[>] (0 : ℝ)] Real.sqrt) := by
  intro hlit
  have hC : transferC (2 * b + a) (bwbPotential U V₀ a b) 0 ≠ 0 := by
    rwa [(transferEntries_bwb_zero hU hV₀ ha.le hb.le).2.2]
  have hsub := (subPeresClock_generic_isBigO_sqrt (isCompactPotential_bwb ha.le hb.le)
    hC).congr_left fun E ↦ by rw [subPeresClock_apply, thrLength_bwb_eq hU hV₀ ha.le hb.le]
  have hdiff : (fun E : ℝ ↦ (2 * b + a) / (2 * Real.sqrt E)) =O[𝓝[>] (0 : ℝ)] Real.sqrt := by
    refine (hlit.sub hsub).congr' (Eventually.mono (Ioo_mem_nhdsGT hU) fun E hE ↦ ?_)
      EventuallyEq.rfl
    dsimp only; rw [bwb_literal_phaseDeriv_eq_peresClock_add hE.1 hE.2 hV₀ ha.le hb.le]; ring
  obtain ⟨C, hC'⟩ := isBigO_iff.mp hdiff
  have hpos : ∀ᶠ E in 𝓝[>] (0 : ℝ), 0 < E := self_mem_nhdsWithin
  have hlt : ∀ᶠ E in 𝓝[>] (0 : ℝ), C * E < (2 * b + a) / 2 :=
    ((continuous_const.mul continuous_id).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (show C * (0 : ℝ) < (2 * b + a) / 2 by rw [mul_zero]; positivity))
  obtain ⟨E, hE0, hbd, hCE⟩ := (hpos.and (hC'.and hlt)).exists
  have hsq : 0 < Real.sqrt E := Real.sqrt_pos.mpr hE0
  simp only [Real.norm_eq_abs, abs_of_pos (div_pos (by positivity : 0 < 2 * b + a)
    (by positivity : 0 < 2 * Real.sqrt E)), abs_of_pos hsq] at hbd
  have hmul := mul_le_mul_of_nonneg_right hbd hsq.le
  rw [show (2 * b + a) / (2 * Real.sqrt E) * Real.sqrt E = (2 * b + a) / 2 by
    field_simp [hsq.ne'], mul_assoc C, Real.mul_self_sqrt hE0.le] at hmul
  linarith

private lemma bwb_4_1_sinh_cosh_pos : 0 < 4 * Real.sinh 2 ^ 2 - Real.cosh 2 ^ 2 := by
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he2 : (4 : ℝ) ≤ Real.exp 2 := by
    calc (4 : ℝ) = 2 * 2 := by norm_num
      _ ≤ Real.exp 1 * Real.exp 1 := mul_le_mul he1 he1 (by norm_num) (by positivity)
      _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
  have hm2 : Real.exp (-2) ≤ 1 / 4 := by
    rw [Real.exp_neg]
    exact (one_div (Real.exp 2)).symm ▸ one_div_le_one_div_of_le (by norm_num) he2
  have hs : (3 / 2 : ℝ) ≤ Real.sinh 2 := by rw [Real.sinh_eq]; linarith
  nlinarith [Real.cosh_sq_sub_sinh_sq 2]

/-- Concrete parameter witness `U = 4, V₀ = 1, a = 1, b = 1` in the generic sector `C₀ > 0`. -/
theorem bwbZeroC_4_1_1_1_pos : 0 < bwbZeroC 4 1 1 1 := by
  have hcos : 0 < Real.cos 1 := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hsin : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi zero_lt_one
    (by linarith [Real.pi_gt_three])
  have hsq4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [bwbZeroC_apply, hsq4, Real.sqrt_one]; norm_num
  exact add_pos (mul_pos (mul_pos (by norm_num) hcos) (Real.sinh_pos_iff.mpr (by norm_num)))
    (mul_pos hsin bwb_4_1_sinh_cosh_pos)

/-- Concrete failure witness of literal `eq:deltaP-bwb` at `U = 4, V₀ = 1, a = 1, b = 1`. -/
theorem bwb_literal_deltaP_erratum_witness :
    ¬ ((fun E : ℝ ↦
      phaseDeriv (fun e ↦ bwbTransComp (singleBarrierTransL 4 1 1 e)
        (singleBarrierTransR 4 1 1 e) (singleBarrierReflR 4 1 1 e) (swWaveQ 1 e) 1 *
        exp (I * (Real.sqrt e : ℂ) * ((2 * 1 + 1 : ℝ) : ℂ))) E +
      bwbThrLength 4 1 1 1 / Real.sqrt E) =O[𝓝[>] (0 : ℝ)] Real.sqrt) :=
  bwb_literal_deltaP_erratum (by norm_num) one_pos one_pos one_pos bwbZeroC_4_1_1_1_pos.ne'

/-! ### 6. Smoothness, Phase Branches, Denominator Expansion, and Resonances (`§7.2`) -/

private lemma hasDerivAt_Ioo {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {f : ℝ → 𝕜} {U E : ℝ} (hf : ContDiffOn ℝ ⊤ f (Ioo 0 U)) (hE : E ∈ Ioo 0 U) :
    HasDerivAt f (deriv f E) E :=
  ((hf.contDiffAt (isOpen_Ioo.mem_nhds hE)).differentiableAt (by simp)).hasDerivAt
private lemma contDiffOn_bwb_scales {U V₀ : ℝ} (hV₀ : 0 < V₀) :
    ContDiffOn ℝ ⊤ swWaveK (Ioo 0 U) ∧ ContDiffOn ℝ ⊤ (swWaveQ V₀) (Ioo 0 U) ∧
      ContDiffOn ℝ ⊤ (bwbKappaB U) (Ioo 0 U) :=
  ⟨((contDiffOn_id (s := Ioo 0 U)).sqrt fun _ hE ↦ hE.1.ne').congr fun _ _ ↦ swWaveK_apply _,
   (((contDiffOn_id (s := Ioo 0 U)).add (contDiffOn_const (c := V₀))).sqrt
     fun _ hE ↦ by dsimp; linarith [hE.1, hV₀]).congr fun _ _ ↦ swWaveQ_apply _ _,
   (((contDiffOn_const (c := U)).sub (contDiffOn_id (s := Ioo 0 U))).sqrt
     fun _ hE ↦ sub_ne_zero.mpr hE.2.ne').congr fun _ _ ↦ bwbKappaB_apply _ _⟩
private lemma contDiffOn_bwb_amps {U V₀ b : ℝ} (hV₀ : 0 < V₀) :
    ContDiffOn ℝ ⊤ (singleBarrierDenom U V₀ b) (Ioo 0 U) ∧
      ContDiffOn ℝ ⊤ (singleBarrierTransL U V₀ b) (Ioo 0 U) ∧
      ContDiffOn ℝ ⊤ (singleBarrierTransR U V₀ b) (Ioo 0 U) ∧
      ContDiffOn ℝ ⊤ (singleBarrierReflR U V₀ b) (Ioo 0 U) := by
  obtain ⟨hk, hq, hκ⟩ := contDiffOn_bwb_scales (U := U) hV₀
  have toC {f : ℝ → ℝ} (hf : ContDiffOn ℝ ⊤ f (Ioo 0 U)) :
      ContDiffOn ℝ ⊤ (fun E ↦ (f E : ℂ)) (Ioo 0 U) := Complex.ofRealCLM.contDiff.comp_contDiffOn hf
  have hch := Real.contDiff_cosh.comp_contDiffOn (hκ.mul (contDiffOn_const (c := b)))
  have hsh := Real.contDiff_sinh.comp_contDiffOn (hκ.mul (contDiffOn_const (c := b)))
  have hden := ((toC (((hk.add hq).mul hκ).mul hch)).add
    ((toC (((hκ.pow 2).sub (hk.mul hq)).mul hsh)).const_smul (I : ℂ))).congr
    fun _ _ ↦ singleBarrierDenom_apply _ _ _ _
  have hinv := hden.inv fun _ hE ↦ singleBarrierDenom_ne_zero hE.1 hE.2 hV₀
  exact ⟨hden,
    ((toC (((contDiffOn_const (c := (2 : ℝ))).mul hk).mul hκ)).mul hinv).congr fun _ _ ↦ by
      rw [singleBarrierTransL_apply, div_eq_mul_inv]; push_cast; rfl,
    ((toC (((contDiffOn_const (c := (2 : ℝ))).mul hq).mul hκ)).mul hinv).congr fun _ _ ↦ by
      rw [singleBarrierTransR_apply, div_eq_mul_inv]; push_cast; rfl,
    (((toC (((hq.sub hk).mul hκ).mul hch)).sub
      ((toC (((hκ.pow 2).add (hk.mul hq)).mul hsh)).const_smul (I : ℂ))).mul hinv).congr
      fun _ _ ↦ by rw [singleBarrierReflR_apply, div_eq_mul_inv]; rfl⟩

/-- Smoothness (`ContDiffOn ℝ ⊤`) of single-barrier amplitudes, `bwbReflProb`, and
`bwbSingleTransMag` on `(0, U)`. -/
theorem contDiffOn_bwb_observables {U V₀ b : ℝ} (hV₀ : 0 < V₀) :
    ContDiffOn ℝ ⊤ (singleBarrierTransL U V₀ b) (Ioo 0 U) ∧
      ContDiffOn ℝ ⊤ (singleBarrierTransR U V₀ b) (Ioo 0 U) ∧
      ContDiffOn ℝ ⊤ (singleBarrierReflR U V₀ b) (Ioo 0 U) ∧
      ContDiffOn ℝ ⊤ (bwbReflProb U V₀ b) (Ioo 0 U) ∧
      ContDiffOn ℝ ⊤ (bwbSingleTransMag U V₀ b) (Ioo 0 U) := by
  obtain ⟨_, htL, htR, hrR⟩ := contDiffOn_bwb_amps (U := U) (b := b) hV₀
  have nsq {w : ℝ → ℂ} (hw : ContDiffOn ℝ ⊤ w (Ioo 0 U)) :
      ContDiffOn ℝ ⊤ (fun E ↦ (w E).re ^ 2 + (w E).im ^ 2) (Ioo 0 U) :=
    ((Complex.reCLM.contDiff.comp_contDiffOn hw).pow 2).add
      ((Complex.imCLM.contDiff.comp_contDiffOn hw).pow 2)
  have hρ : ContDiffOn ℝ ⊤ (bwbReflProb U V₀ b) (Ioo 0 U) := (nsq hrR).congr fun E _ ↦ by
    simp only [bwbReflProb_apply, sq]; rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, sq]
  have hp_ne : ∀ E ∈ Ioo 0 U,
      (singleBarrierTransL U V₀ b E * singleBarrierTransR U V₀ b E).re ^ 2 +
      (singleBarrierTransL U V₀ b E * singleBarrierTransR U V₀ b E).im ^ 2 ≠ 0 := fun E hE h0 ↦
    mul_ne_zero (singleBarrierTransL_ne_zero hE.1 hE.2 hV₀)
      (singleBarrierTransR_ne_zero hE.1 hE.2 hV₀)
      (by rw [← Complex.normSq_eq_zero, Complex.normSq_apply, ← sq, ← sq]; exact h0)
  have hT : ContDiffOn ℝ ⊤ (bwbSingleTransMag U V₀ b) (Ioo 0 U) :=
    ((nsq (htL.mul htR)).sqrt hp_ne).congr fun E _ ↦ by
      rw [bwbSingleTransMag_apply, Complex.norm_eq_sqrt_sq_add_sq]
  exact ⟨htL, htR, hrR, hρ, hT⟩

private lemma isPhaseBranch_contDiffOn {w : ℝ → ℂ} {δ : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hw : ContDiffOn ℝ ⊤ w s) (hw0 : ∀ E ∈ s, w E ≠ 0) (hbr : IsPhaseBranch w δ s) :
    ContDiffOn ℝ ⊤ δ s := by
  intro E₀ hE₀; let u : ℝ → ℂ := fun E ↦ (w E₀)⁻¹ * w E
  have hu_cd : ContDiffOn ℝ ⊤ u s := (contDiffOn_const (c := (w E₀)⁻¹)).mul hw
  have hre : 0 < (u E₀).re := by simp [u, inv_mul_cancel₀ (hw0 E₀ hE₀)]
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hs.mem_nhds hE₀)
    ((Complex.continuous_re.continuousAt.comp
      (hu_cd.contDiffAt (hs.mem_nhds hE₀)).continuousAt).eventually (isOpen_Ioi.mem_nhds hre)))
  let B := Metric.ball E₀ r; have huB := hu_cd.mono fun E hE ↦ (hball hE).1
  let δ₁ : ℝ → ℝ := fun E ↦ Complex.arg (w E₀) + Real.arctan ((u E).im / (u E).re)
  have hδ₁_cd : ContDiffOn ℝ ⊤ δ₁ B := (contDiffOn_const (c := Complex.arg (w E₀))).add
    (Real.contDiff_arctan.comp_contDiffOn ((Complex.imCLM.contDiff.comp_contDiffOn huB).div
      (Complex.reCLM.contDiff.comp_contDiffOn huB) fun E hE ↦ (hball hE).2.ne'))
  have harg : exp (I * (Complex.arg (w E₀) : ℂ)) = w E₀ / (‖w E₀‖ : ℂ) :=
    (eq_div_iff_mul_eq (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hw0 E₀ hE₀)))).mpr
      (by rw [mul_comm, mul_comm I]; exact Complex.norm_mul_exp_arg_mul_I (w E₀))
  have hbr₁ : IsPhaseBranch w δ₁ B := by
    have h0 := isPhaseBranch_const_mul
      (isPhaseBranch_arctan_of_re_pos huB.continuousOn fun E hE ↦ (hball hE).2) harg
    rwa [show (fun E ↦ w E₀ * u E) = w from
      funext fun E ↦ mul_inv_cancel_left₀ (hw0 E₀ hE₀) (w E)] at h0
  have hbr_loc : IsPhaseBranch w δ B := isPhaseBranch_iff.mpr
    ⟨(isPhaseBranch_iff.mp hbr).1.mono fun E hE ↦ (hball hE).1,
      fun E hE ↦ (isPhaseBranch_iff.mp hbr).2 E (hball hE).1⟩
  have hev : (fun E ↦ δ₁ E + (δ E₀ - δ₁ E₀)) =ᶠ[𝓝 E₀] δ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with E hE
    linarith [hbr_loc.sub_eq_const_of_isPreconnected hbr₁ (convex_ball E₀ r).isPreconnected
      (fun t ht ↦ hw0 t (hball ht).1) (Metric.mem_ball_self hr) hE]
  exact (((hδ₁_cd.add (contDiffOn_const (c := δ E₀ - δ₁ E₀))).contDiffAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).congr_of_eventuallyEq
      hev.symm).contDiffWithinAt

/-- Existence of smooth (`ContDiffOn ℝ ⊤`) phase branches `φ_R` and `χ` on `(0, U)`
(`eq:rR-polar`, `eq:tLtR-polar`). -/
theorem exists_bwb_phaseBranches {U V₀ b : ℝ} (hU : 0 < U) (hV₀ : 0 < V₀) :
    ∃ φR χ : ℝ → ℝ,
      IsPhaseBranch (singleBarrierReflR U V₀ b) φR (Ioo 0 U) ∧
      IsPhaseBranch (fun E ↦ singleBarrierTransL U V₀ b E * singleBarrierTransR U V₀ b E)
        χ (Ioo 0 U) ∧ ContDiffOn ℝ ⊤ φR (Ioo 0 U) ∧ ContDiffOn ℝ ⊤ χ (Ioo 0 U) := by
  obtain ⟨_, htL, htR, hrR⟩ := contDiffOn_bwb_amps (U := U) (b := b) hV₀
  have hbr_of {w : ℝ → ℂ} (hw : ContDiffOn ℝ ⊤ w (Ioo 0 U)) (hw0 : ∀ E ∈ Ioo 0 U, w E ≠ 0) :
      ∃ δ : ℝ → ℝ, IsPhaseBranch w δ (Ioo 0 U) ∧ ContDiffOn ℝ ⊤ δ (Ioo 0 U) := by
    obtain ⟨δ, hbr, _⟩ := exists_isPhaseBranch_on_open_convex isOpen_Ioo (convex_Ioo 0 U)
      ⟨U / 2, half_pos hU, half_lt_self hU⟩ (fun E hE ↦ hasDerivAt_Ioo hw hE)
      (hw.deriv_of_isOpen (m := ⊤) isOpen_Ioo (by simp)).continuousOn hw0
    exact ⟨δ, hbr, isPhaseBranch_contDiffOn isOpen_Ioo hw hw0 hbr⟩
  obtain ⟨φR, h1, h2⟩ := hbr_of hrR fun _ hE ↦ singleBarrierReflR_ne_zero hE.1 hE.2 hV₀
  obtain ⟨χ, h3, h4⟩ := hbr_of (htL.mul htR) fun _ hE ↦ mul_ne_zero
    (singleBarrierTransL_ne_zero hE.1 hE.2 hV₀) (singleBarrierTransR_ne_zero hE.1 hE.2 hV₀)
  exact ⟨φR, χ, h1, h3, h2, h4⟩

private lemma bwb_denom_contDiffOn {U V₀ a b : ℝ} (hV₀ : 0 < V₀) {φR : ℝ → ℝ}
    (hφR : IsPhaseBranch (singleBarrierReflR U V₀ b) φR (Ioo 0 U)) :
    let ρ := bwbReflProb U V₀ b; let Θ := fun E : ℝ ↦ 2 * swWaveQ V₀ E * a + 2 * φR E
    ContDiffOn ℝ ⊤ ρ (Ioo 0 U) ∧ ContDiffOn ℝ ⊤ Θ (Ioo 0 U) ∧
      ContDiffOn ℝ ⊤ (fun E : ℝ ↦ 1 - (ρ E : ℂ) * exp (I * (Θ E : ℂ))) (Ioo 0 U) ∧
      ∀ E ∈ Ioo 0 U, 1 - (ρ E : ℂ) * exp (I * (Θ E : ℂ)) ≠ 0 := by
  have hobs := contDiffOn_bwb_observables (U := U) (b := b) hV₀
  have hφR_cd := isPhaseBranch_contDiffOn isOpen_Ioo hobs.2.2.1
    (fun _ hE ↦ singleBarrierReflR_ne_zero hE.1 hE.2 hV₀) hφR
  have hΘ_cd := (((contDiffOn_const (c := (2 : ℝ))).mul (contDiffOn_bwb_scales hV₀).2.1).mul
    (contDiffOn_const (c := a))).add ((contDiffOn_const (c := (2 : ℝ))).mul hφR_cd)
  have hF_cd := (contDiffOn_const (c := (1 : ℂ))).sub
    ((Complex.ofRealCLM.contDiff.comp_contDiffOn hobs.2.2.2.1).mul
      (Complex.contDiff_exp.comp_contDiffOn
        ((Complex.ofRealCLM.contDiff.comp_contDiffOn hΘ_cd).const_smul (I : ℂ))))
  refine ⟨hobs.2.2.2.1, hΘ_cd, hF_cd, fun E hE h0 ↦ ?_⟩
  have hρ := bwbReflProb_pos_and_lt_one (b := b) hE.1 hE.2 hV₀
  have hn : ‖(bwbReflProb U V₀ b E : ℂ) * exp (I * ((2 * swWaveQ V₀ E * a + 2 * φR E : ℝ) : ℂ))‖ <
      1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.1.le, mul_comm I,
      Complex.norm_exp_ofReal_mul_I, mul_one]; exact hρ.2
  linarith [(show (bwbReflProb U V₀ b E : ℂ) *
    exp (I * ((2 * swWaveQ V₀ E * a + 2 * φR E : ℝ) : ℂ)) = 1 by linear_combination -h0) ▸ hn,
    norm_one (α := ℂ)]
private lemma bwb_denom_res_deriv {U V₀ a b Eₙ : ℝ} (hV₀ : 0 < V₀)
    (hEₙ : Eₙ ∈ Ioo 0 U) {φR : ℝ → ℝ}
    (hφR : IsPhaseBranch (singleBarrierReflR U V₀ b) φR (Ioo 0 U)) (n : ℤ)
    (hres : 2 * swWaveQ V₀ Eₙ * a + 2 * φR Eₙ = 2 * Real.pi * (n : ℝ)) :
    let ρ := bwbReflProb U V₀ b; let Θ := fun E : ℝ ↦ 2 * swWaveQ V₀ E * a + 2 * φR E
    let D : ℝ → ℂ := fun E ↦ 1 - (ρ E : ℂ) * exp (I * (Θ E : ℂ))
    exp (I * (Θ Eₙ : ℂ)) = 1 ∧ D Eₙ = ((1 - ρ Eₙ : ℝ) : ℂ) ∧
      HasDerivAt D (-(((deriv ρ Eₙ : ℝ) : ℂ) + I * (ρ Eₙ : ℂ) * ((deriv Θ Eₙ : ℝ) : ℂ))) Eₙ := by
  intro ρ Θ D; obtain ⟨hρ_cd, hΘ_cd, _, _⟩ := bwb_denom_contDiffOn (a := a) hV₀ hφR
  have hexp : exp (I * (Θ Eₙ : ℂ)) = 1 := by
    dsimp only [Θ]; rw [hres, show I * ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) =
      (n : ℂ) * (2 * Real.pi * I) by push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]
  refine ⟨hexp, by dsimp only [D]; rw [hexp, mul_one]; push_cast; rfl, ?_⟩
  refine ((((hasDerivAt_Ioo hρ_cd hEₙ).ofReal_comp).mul
    (((hasDerivAt_Ioo hΘ_cd hEₙ).ofReal_comp.const_mul I).cexp)).const_sub 1).congr_deriv ?_
  rw [hexp]; ring

/-- Quadratic denominator expansion `1 - ρ(E) e^{i Θ(E)} = (1 - ρₙ) - (ρ'ₙ + i ρₙ Θ'ₙ)(E - Eₙ) +
O((E - Eₙ)²)` around a resonance `Θ(Eₙ) = 2 π n` (`eq:bwb-den-exp-correct`). -/
theorem bwb_denom_linear_expansion {U V₀ a b Eₙ : ℝ} (hV₀ : 0 < V₀)
    (hEₙ : Eₙ ∈ Ioo 0 U) {φR : ℝ → ℝ}
    (hφR : IsPhaseBranch (singleBarrierReflR U V₀ b) φR (Ioo 0 U))
    (n : ℤ) (hres : 2 * swWaveQ V₀ Eₙ * a + 2 * φR Eₙ = 2 * Real.pi * (n : ℝ)) :
    let ρ := bwbReflProb U V₀ b; let Θ := fun E : ℝ ↦ 2 * swWaveQ V₀ E * a + 2 * φR E
    (fun E : ℝ ↦ (1 - (ρ E : ℂ) * exp (I * (Θ E : ℂ))) -
      (((1 - ρ Eₙ : ℝ) : ℂ) - (((deriv ρ Eₙ : ℝ) : ℂ) +
        I * (ρ Eₙ : ℂ) * ((deriv Θ Eₙ : ℝ) : ℂ)) * ((E - Eₙ : ℝ) : ℂ))) =O[𝓝 Eₙ]
      (fun E ↦ (E - Eₙ) ^ 2) := by
  intro ρ Θ; obtain ⟨_, _, hF_cd, _⟩ := bwb_denom_contDiffOn (a := a) hV₀ hφR
  obtain ⟨_, hF_val, hF_d⟩ := bwb_denom_res_deriv hV₀ hEₙ hφR n hres
  let F : ℝ → ℂ := fun E ↦ 1 - (ρ E : ℂ) * exp (I * (Θ E : ℂ))
  obtain ⟨C, hC⟩ := isBigO_iff.mp (hasDerivAt_Ioo
    (hF_cd.deriv_of_isOpen (m := ⊤) isOpen_Ioo (by simp)) hEₙ).differentiableAt.isBigO_sub
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (isOpen_Ioo.mem_nhds hEₙ) hC)
  let H : ℝ → ℂ := fun E ↦ F E - F Eₙ - deriv F Eₙ * ((E - Eₙ : ℝ) : ℂ)
  have hO : H =O[𝓝 Eₙ] (fun E ↦ (E - Eₙ) ^ 2) := by
    refine IsBigO.of_bound (max C 0) (Eventually.mono (Metric.ball_mem_nhds Eₙ hr) fun E hE ↦ ?_)
    rw [Real.dist_eq] at hE
    have hdt {t : ℝ} (ht : t ∈ Metric.closedBall Eₙ |E - Eₙ|) :
        t ∈ Metric.ball Eₙ r ∧ |t - Eₙ| ≤ |E - Eₙ| :=
      ⟨Metric.mem_ball.mpr ((Metric.mem_closedBall.mp ht).trans_lt hE),
        Real.dist_eq t Eₙ ▸ Metric.mem_closedBall.mp ht⟩
    have hH_d : ∀ t ∈ Metric.closedBall Eₙ |E - Eₙ|,
        HasDerivAt H (deriv F t - deriv F Eₙ) t := fun t ht ↦
      ((hasDerivAt_Ioo hF_cd (hball (hdt ht).1).1).sub_const _).sub
        (by simpa using (((hasDerivAt_id t).sub_const Eₙ).ofReal_comp).const_mul (deriv F Eₙ))
    have hbd := Convex.norm_image_sub_le_of_norm_deriv_le (f := H) (x := Eₙ) (y := E)
      (C := max C 0 * |E - Eₙ|) (fun t ht ↦ (hH_d t ht).differentiableAt) (fun t ht ↦ by
        rw [(hH_d t ht).deriv]
        have hle : ‖deriv F t - deriv F Eₙ‖ ≤ C * |t - Eₙ| :=
          Real.norm_eq_abs _ ▸ (hball (hdt ht).1).2
        exact hle.trans (mul_le_mul (le_max_left C 0) (hdt ht).2 (abs_nonneg _) (by positivity)))
      (convex_closedBall Eₙ |E - Eₙ|) (Metric.mem_closedBall_self (abs_nonneg _))
      (by rw [Metric.mem_closedBall, Real.dist_eq])
    simpa [H, Real.norm_eq_abs, mul_assoc, sq] using hbd
  have hFv : F Eₙ = ((1 - ρ Eₙ : ℝ) : ℂ) := hF_val
  have hFd : HasDerivAt F (-(((deriv ρ Eₙ : ℝ) : ℂ) +
      I * (ρ Eₙ : ℂ) * ((deriv Θ Eₙ : ℝ) : ℂ))) Eₙ := hF_d
  dsimp only [H] at hO; rw [hFv, hFd.deriv] at hO
  exact hO.congr_left fun E ↦ by dsimp only [F]; push_cast; ring

private lemma isPhaseBranch_polar {w : ℝ → ℂ} {δ : ℝ → ℝ} {s : Set ℝ}
    (hbr : IsPhaseBranch w δ s) {e : ℝ} (he : e ∈ s) (hw : w e ≠ 0) :
    w e = (‖w e‖ : ℂ) * exp (I * (δ e : ℂ)) := by
  rw [(isPhaseBranch_iff.mp hbr).2 e he,
    mul_div_cancel₀ _ (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw))]

/-- Repaired phase decomposition on `(0, U)` (`eq:delta-bwb-decomp-correct` without double-counted
free phase `+k L`): `τ_P^{bwb}(E) = d/dE (χ(E) + q(E) a) - phaseDeriv (1 - ρ(E) e^{i Θ(E)})(E)`. -/
theorem bwb_repaired_delta_sm_phaseDeriv_eq_peresClock {U V₀ a b E : ℝ} (hV₀ : 0 < V₀) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hE : E ∈ Ioo 0 U) {φR χ : ℝ → ℝ}
    (hφR : IsPhaseBranch (singleBarrierReflR U V₀ b) φR (Ioo 0 U))
    (hχ : IsPhaseBranch (fun e ↦ singleBarrierTransL U V₀ b e * singleBarrierTransR U V₀ b e)
      χ (Ioo 0 U)) :
    peresClock (2 * b + a) (bwbPotential U V₀ a b) E =
      deriv (fun e ↦ χ e + swWaveQ V₀ e * a) E -
        phaseDeriv (fun e ↦ 1 - (bwbReflProb U V₀ b e : ℂ) *
          exp (I * ((2 * swWaveQ V₀ e * a + 2 * φR e : ℝ) : ℂ))) E := by
  let ρ := bwbReflProb U V₀ b; let T := bwbSingleTransMag U V₀ b
  let Θ := fun e : ℝ ↦ 2 * swWaveQ V₀ e * a + 2 * φR e
  let δsm := fun e : ℝ ↦ χ e + swWaveQ V₀ e * a
  let D : ℝ → ℂ := fun e ↦ 1 - (ρ e : ℂ) * exp (I * (Θ e : ℂ))
  let N : ℝ → ℂ := fun e ↦ (T e : ℂ) * exp (I * (δsm e : ℂ))
  have hobs := contDiffOn_bwb_observables (U := U) (b := b) hV₀
  have hχ_cd := isPhaseBranch_contDiffOn isOpen_Ioo (hobs.1.mul hobs.2.1)
    (fun _ he ↦ mul_ne_zero (singleBarrierTransL_ne_zero he.1 he.2 hV₀)
      (singleBarrierTransR_ne_zero he.1 he.2 hV₀)) hχ
  have hδ_cd := hχ_cd.add ((contDiffOn_bwb_scales hV₀).2.1.mul (contDiffOn_const (c := a)))
  obtain ⟨_, _, hD_cd, hD_ne⟩ := bwb_denom_contDiffOn (a := a) hV₀ hφR
  have hfac : ∀ e ∈ Ioo 0 U,
      transFactor (2 * b + a) (bwbPotential U V₀ a b) (Real.sqrt e) = N e / D e := fun e he ↦ by
    have hrR_eq : singleBarrierReflR U V₀ b e = (Real.sqrt (ρ e) : ℂ) * exp (I * (φR e : ℂ)) := by
      dsimp only [ρ]; rw [bwbReflProb_apply, Real.sqrt_sq (norm_nonneg _)]
      exact isPhaseBranch_polar hφR he (singleBarrierReflR_ne_zero he.1 he.2 hV₀)
    have htLR_eq := isPhaseBranch_polar hχ he (mul_ne_zero
      (singleBarrierTransL_ne_zero he.1 he.2 hV₀) (singleBarrierTransR_ne_zero he.1 he.2 hV₀))
    simpa only [N, D, δsm, Θ, add_comm (swWaveQ V₀ e * a) (χ e)] using
      (transFactor_bwb_eq_bwbTransComp he.1 he.2 hV₀ ha hb).trans
        (bwbTransComp_polar he.1 he.2 hV₀ (swWaveQ V₀ e) a hrR_eq htLR_eq)
  have hT_ne : T E ≠ 0 := norm_ne_zero_iff.mpr (mul_ne_zero
    (singleBarrierTransL_ne_zero hE.1 hE.2 hV₀) (singleBarrierTransR_ne_zero hE.1 hE.2 hV₀))
  have hN_ne : N E ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hT_ne) (Complex.exp_ne_zero _)
  let N' : ℂ := ((deriv T E : ℝ) : ℂ) * exp (I * (δsm E : ℂ)) +
    (T E : ℂ) * (exp (I * (δsm E : ℂ)) * (I * ((deriv δsm E : ℝ) : ℂ)))
  have hN_d : HasDerivAt N N' E := ((hasDerivAt_Ioo hobs.2.2.2.2 hE).ofReal_comp).mul
    (((hasDerivAt_Ioo hδ_cd hE).ofReal_comp.const_mul I).cexp)
  have hq_d := (hN_d.div (hasDerivAt_Ioo hD_cd hE) (hD_ne E hE)).congr_of_eventuallyEq
    (Eventually.mono (isOpen_Ioo.mem_nhds hE) hfac)
  have hdiv : N' = N E * (((deriv T E / T E : ℝ) : ℂ) + I * ((deriv δsm E : ℝ) : ℂ)) := by
    dsimp only [N, N']; push_cast; field_simp [hT_ne, Complex.exp_ne_zero]
  have hD_E : D E ≠ 0 := hD_ne E hE
  rw [peresClock_apply, phaseDeriv_apply, phaseDeriv_apply, hq_d.deriv, hfac E hE,
    show (N' * D E - N E * deriv D E) / D E ^ 2 / (N E / D E) =
      ((deriv T E / T E : ℝ) : ℂ) + I * ((deriv δsm E : ℝ) : ℂ) - deriv D E / D E by
      rw [hdiv]; field_simp [hN_ne, hD_E]]
  simp only [sub_im, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, zero_mul, one_mul,
    zero_add]; rfl

/-- Local Breit--Wigner Lorentzian expansion of `peresClock` around an isolated cavity resonance
`Θ(Eₙ) = 2 π n` with `Θ'(Eₙ) ≠ 0` (`eq:tauP-bwb-BW-safe`, `eq:Gamma-bwb-safe`). -/
theorem bwb_peresClock_local_breitWigner {U V₀ a b Eₙ : ℝ} (hV₀ : 0 < V₀) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hEₙ : Eₙ ∈ Ioo 0 U) {φR χ : ℝ → ℝ}
    (hφR : IsPhaseBranch (singleBarrierReflR U V₀ b) φR (Ioo 0 U))
    (hχ : IsPhaseBranch (fun E ↦ singleBarrierTransL U V₀ b E * singleBarrierTransR U V₀ b E)
      χ (Ioo 0 U))
    (n : ℤ) (hres : 2 * swWaveQ V₀ Eₙ * a + 2 * φR Eₙ = 2 * Real.pi * (n : ℝ))
    (hΘ' : deriv (fun E : ℝ ↦ 2 * swWaveQ V₀ E * a + 2 * φR E) Eₙ ≠ 0) :
    let ρ := bwbReflProb U V₀ b; let Θ := fun E : ℝ ↦ 2 * swWaveQ V₀ E * a + 2 * φR E
    let τ_sm := deriv (fun E : ℝ ↦ χ E + swWaveQ V₀ E * a); let Γₙ := bwbWidth (ρ Eₙ) (deriv Θ Eₙ)
    let sgn := if 0 < deriv Θ Eₙ then (1 : ℝ) else -1
    0 < Γₙ ∧ (fun E : ℝ ↦ peresClock (2 * b + a) (bwbPotential U V₀ a b) E -
      (τ_sm E + sgn * (Γₙ / 2) / ((E - Eₙ) ^ 2 + (Γₙ / 2) ^ 2))) =O[𝓝 Eₙ] (fun E ↦ E - Eₙ) := by
  intro ρ Θ τ_sm Γₙ sgn; obtain ⟨hρpos, hρlt⟩ := bwbReflProb_pos_and_lt_one (b := b) hEₙ.1 hEₙ.2 hV₀
  have hΓ : 0 < Γₙ := by
    dsimp only [Γₙ]; rw [bwbWidth_apply]
    exact div_pos (mul_pos two_pos (sub_pos.mpr hρlt)) (mul_pos hρpos (abs_pos.mpr hΘ'))
  refine ⟨hΓ, ?_⟩
  obtain ⟨_, _, hD_cd, hD_ne⟩ := bwb_denom_contDiffOn (a := a) hV₀ hφR
  obtain ⟨_, hDn, hD_at⟩ := bwb_denom_res_deriv hV₀ hEₙ hφR n hres
  let D : ℝ → ℂ := fun E ↦ 1 - (ρ E : ℂ) * exp (I * (Θ E : ℂ))
  let g : ℝ → ℝ := fun E ↦ -(deriv D E / D E).im - sgn * (Γₙ / 2) / ((E - Eₙ) ^ 2 + (Γₙ / 2) ^ 2)
  have hg_d : DifferentiableAt ℝ g Eₙ := by
    have hD1 := ((hD_cd.deriv_of_isOpen (m := ⊤) isOpen_Ioo (by simp)).mul
      (hD_cd.inv hD_ne)).congr fun E _ ↦ (div_eq_mul_inv _ _).symm
    exact (hasDerivAt_Ioo (Complex.imCLM.contDiff.comp_contDiffOn hD1).neg hEₙ).differentiableAt.sub
      ((differentiableAt_const _).div (((differentiableAt_id.sub_const Eₙ).pow 2).add
        (differentiableAt_const _)) (by positivity))
  have hg0 : g Eₙ = 0 := by
    have h1ρ : 1 - ρ Eₙ ≠ 0 := (sub_pos.mpr hρlt).ne'
    have hDn' : D Eₙ = ((1 - ρ Eₙ : ℝ) : ℂ) := hDn
    have hD_at' : HasDerivAt D (-(((deriv ρ Eₙ : ℝ) : ℂ) +
        I * (ρ Eₙ : ℂ) * ((deriv Θ Eₙ : ℝ) : ℂ))) Eₙ := hD_at
    have hquot : (deriv D Eₙ / D Eₙ).im = -(ρ Eₙ * deriv Θ Eₙ / (1 - ρ Eₙ)) := by
      rw [hD_at'.deriv, hDn', show (-(((deriv ρ Eₙ : ℝ) : ℂ) + I * (ρ Eₙ : ℂ) *
        ((deriv Θ Eₙ : ℝ) : ℂ))) / ((1 - ρ Eₙ : ℝ) : ℂ) = ((-deriv ρ Eₙ / (1 - ρ Eₙ) : ℝ) : ℂ) +
          I * ((-ρ Eₙ * deriv Θ Eₙ / (1 - ρ Eₙ) : ℝ) : ℂ) by push_cast; field_simp [h1ρ]; ring]
      simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]; ring
    have hsgn : sgn * |deriv Θ Eₙ| = deriv Θ Eₙ := by
      dsimp only [sgn]; split_ifs with h
      · rw [one_mul, abs_of_pos h]
      · rw [neg_one_mul, abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hΘ'), neg_neg]
    dsimp only [g, Γₙ]; rw [hquot, bwbWidth_apply, sub_self, zero_pow two_ne_zero, zero_add]
    have habs : |deriv Θ Eₙ| ≠ 0 := abs_ne_zero.mpr hΘ'
    rw [show sgn * (2 * (1 - ρ Eₙ) / (ρ Eₙ * |deriv Θ Eₙ|) / 2) /
      (2 * (1 - ρ Eₙ) / (ρ Eₙ * |deriv Θ Eₙ|) / 2) ^ 2 = sgn * |deriv Θ Eₙ| * ρ Eₙ / (1 - ρ Eₙ) by
      field_simp [h1ρ, hρpos.ne', habs], hsgn]; ring
  refine (hg_d.isBigO_sub).congr' (Eventually.mono (isOpen_Ioo.mem_nhds hEₙ) fun E hE ↦ ?_)
    EventuallyEq.rfl
  dsimp only
  rw [bwb_repaired_delta_sm_phaseDeriv_eq_peresClock hV₀ ha hb hE hφR hχ, phaseDeriv_apply, hg0,
    sub_zero]; dsimp only [g, D]; ring

/-- Non-vacuity witness: explicit cavity parameters (`U = 4, V₀ = 1, b = 1, Eₙ = 1`) and width
`a > 0` satisfying `Θ(Eₙ) = 2 π n`, `Θ'(Eₙ) ≠ 0`, and `C₀ ≠ 0` simultaneously. -/
theorem bwb_resonance_nonvacuity_witness :
    ∃ (a : ℝ) (φR χ : ℝ → ℝ) (n : ℤ), 0 < a ∧ (1 : ℝ) ∈ Ioo (0 : ℝ) 4 ∧
      IsPhaseBranch (singleBarrierReflR 4 1 1) φR (Ioo 0 4) ∧
      IsPhaseBranch (fun E ↦ singleBarrierTransL 4 1 1 E * singleBarrierTransR 4 1 1 E)
        χ (Ioo 0 4) ∧
      2 * swWaveQ 1 1 * a + 2 * φR 1 = 2 * Real.pi * (n : ℝ) ∧
      deriv (fun E ↦ 2 * swWaveQ 1 E * a + 2 * φR E) 1 ≠ 0 ∧ bwbZeroC 4 1 a 1 ≠ 0 := by
  obtain ⟨φR, χ, hφR, hχ, hφR_cd, _⟩ := exists_bwb_phaseBranches (U := 4) (V₀ := 1) (b := 1)
    (by norm_num) one_pos
  have h1 : (1 : ℝ) ∈ Ioo (0 : ℝ) 4 := ⟨zero_lt_one, by norm_num⟩
  have hsq2 : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hsq4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  obtain ⟨m, hm⟩ := exists_nat_gt (|φR 1| + 4 * |deriv φR 1| + 1)
  have hm_pi : (m : ℝ) < (m : ℝ) * Real.pi := by
    have hm1 : (0 : ℝ) < m := by linarith [abs_nonneg (φR 1), abs_nonneg (deriv φR 1), hm]
    nlinarith [Real.pi_gt_three]
  let δ := Real.pi / Real.sqrt 2; let a₀ := ((m : ℝ) * Real.pi - φR 1) / Real.sqrt 2
  let a (j : ℕ) := a₀ + (j : ℝ) * δ
  have hδ_pos : 0 < δ := div_pos Real.pi_pos (by positivity)
  have hδ_lt : δ < Real.pi := div_lt_self Real.pi_pos hsq2
  have ha_pos (j : ℕ) : 0 < a j := add_pos_of_pos_of_nonneg
    (div_pos (by linarith [hm, hm_pi, le_abs_self (φR 1), abs_nonneg (deriv φR 1)])
      (by positivity)) (mul_nonneg (Nat.cast_nonneg j) hδ_pos.le)
  have hres (j : ℕ) : 2 * swWaveQ 1 1 * a j + 2 * φR 1 = 2 * Real.pi * ((m + j : ℤ) : ℝ) := by
    rw [swWaveQ_apply, show (1 : ℝ) + 1 = 2 by norm_num]; dsimp only [a, a₀, δ]
    push_cast; field_simp [hsq2_ne]; ring
  have hΘ'_pos (j : ℕ) : deriv (fun E ↦ 2 * swWaveQ 1 E * a j + 2 * φR E) 1 ≠ 0 := by
    have hq_d : HasDerivAt (swWaveQ 1) (1 / (2 * Real.sqrt 2)) 1 := by
      have hd := ((hasDerivAt_id (1 : ℝ)).add_const (1 : ℝ)).sqrt (by norm_num)
      simp only [id_eq] at hd; rw [show (1 : ℝ) + 1 = 2 by norm_num] at hd
      exact hd.congr_of_eventuallyEq (Eventually.of_forall fun E ↦ swWaveQ_apply 1 E)
    have hΘ_d : HasDerivAt (fun E ↦ 2 * swWaveQ 1 E * a j + 2 * φR E)
        (2 * (1 / (2 * Real.sqrt 2)) * a j + 2 * deriv φR 1) 1 :=
      ((hq_d.const_mul 2).mul_const (a j)).add ((hasDerivAt_Ioo hφR_cd h1).const_mul 2)
    have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have ha_eq : Real.sqrt 2 * a j + φR 1 = (m : ℝ) * Real.pi + (j : ℝ) * Real.pi := by
      dsimp only [a, a₀, δ]; field_simp [hsq2_ne]; ring
    rw [hΘ_d.deriv, show 2 * (1 / (2 * Real.sqrt 2)) * a j + 2 * deriv φR 1 =
      (Real.sqrt 2 * a j + 4 * deriv φR 1) / 2 by field_simp [hsq2_ne]; ring_nf; rw [hsq2_sq]]
    linarith [neg_le_abs (deriv φR 1), abs_nonneg (φR 1), le_abs_self (φR 1),
      mul_nonneg (Nat.cast_nonneg j) Real.pi_pos.le]
  have hC_alt : bwbZeroC 4 1 (a 0) 1 ≠ 0 ∨ bwbZeroC 4 1 (a 1) 1 ≠ 0 := by
    by_contra! hb; let A := 2 * Real.sinh 4; let B := 4 * Real.sinh 2 ^ 2 - Real.cosh 2 ^ 2
    have hC_eq (x : ℝ) : bwbZeroC 4 1 x 1 = A * Real.cos x + B * Real.sin x := by
      rw [bwbZeroC_apply, hsq4, Real.sqrt_one]; dsimp only [A, B]; norm_num; ring
    have ha0 : a 0 = a₀ := by simp [a]
    have ha1 : a 1 = a₀ + δ := by simp [a]
    have hc := congrArg₂ (fun u v ↦ Real.cos a₀ * u - Real.cos (a₀ + δ) * v)
      (hC_eq (a₀ + δ) ▸ ha1 ▸ hb.2) (hC_eq a₀ ▸ ha0 ▸ hb.1)
    rw [show Real.cos a₀ * (A * Real.cos (a₀ + δ) + B * Real.sin (a₀ + δ)) -
      Real.cos (a₀ + δ) * (A * Real.cos a₀ + B * Real.sin a₀) = B * Real.sin δ by
      conv_rhs => rw [show δ = (a₀ + δ) - a₀ by ring, Real.sin_sub]
      ring, mul_zero, mul_zero, sub_zero] at hc
    exact (mul_pos bwb_4_1_sinh_cosh_pos
      (Real.sin_pos_of_pos_of_lt_pi hδ_pos hδ_lt)).ne' hc
  rcases hC_alt with h0 | h1C
  · exact ⟨a 0, φR, χ, m, ha_pos 0, h1, hφR, hχ, by simpa using hres 0, hΘ'_pos 0, h0⟩
  · exact ⟨a 1, φR, χ, m + 1, ha_pos 1, h1, hφR, hχ, by simpa using hres 1, hΘ'_pos 1, h1C⟩

/-! ### 7. Zero-Energy Threshold Subtraction and Exceptional Sector (`§7.3`) -/

/-- Threshold-subtraction consequence of the generic cavity theorem: when `C₀ ≠ 0`,
`subPeresClock` and `peresClock + ℓ_thr^{bwb} / √E` are `O(√E)` as `E → 0⁺`. -/
theorem bwb_subPeresClock_isBigO_sqrt {U V₀ a b : ℝ} (hU : 0 < U) (hV₀ : 0 < V₀) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hC0 : bwbZeroC U V₀ a b ≠ 0) :
    subPeresClock (2 * b + a) (bwbPotential U V₀ a b) =O[𝓝[>] (0 : ℝ)] Real.sqrt ∧
      (fun E : ℝ ↦ peresClock (2 * b + a) (bwbPotential U V₀ a b) E +
        bwbThrLength U V₀ a b / Real.sqrt E) =O[𝓝[>] (0 : ℝ)] Real.sqrt := by
  have hO := subPeresClock_generic_isBigO_sqrt (isCompactPotential_bwb ha hb)
    (by rwa [(transferEntries_bwb_zero hU hV₀ ha hb).2.2])
  exact ⟨hO, hO.congr_left fun E ↦ by rw [subPeresClock_apply, thrLength_bwb_eq hU hV₀ ha hb]⟩

/-- Convergence of `subPeresClock` to `0` as `E → 0⁺` in the generic cavity sector (`C₀ ≠ 0`). -/
theorem tendsto_bwb_subPeresClock_zero {U V₀ a b : ℝ} (hU : 0 < U) (hV₀ : 0 < V₀) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hC0 : bwbZeroC U V₀ a b ≠ 0) :
    Tendsto (subPeresClock (2 * b + a) (bwbPotential U V₀ a b)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
  tendsto_subPeresClock_generic (isCompactPotential_bwb ha hb)
    (by rwa [(transferEntries_bwb_zero hU hV₀ ha hb).2.2])

/-- Local Breit--Wigner expansion of the threshold-subtracted clock `τ_sub^{bwb}` near an isolated
resonance `Eₙ > 0`: the `ℓ_thr^{bwb} / √E` subtraction modifies only the smooth background. -/
theorem bwb_subPeresClock_local_breitWigner {U V₀ a b Eₙ : ℝ} (hV₀ : 0 < V₀) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hEₙ : Eₙ ∈ Ioo 0 U) {φR χ : ℝ → ℝ}
    (hφR : IsPhaseBranch (singleBarrierReflR U V₀ b) φR (Ioo 0 U))
    (hχ : IsPhaseBranch (fun E ↦ singleBarrierTransL U V₀ b E * singleBarrierTransR U V₀ b E)
      χ (Ioo 0 U))
    (n : ℤ) (hres : 2 * swWaveQ V₀ Eₙ * a + 2 * φR Eₙ = 2 * Real.pi * (n : ℝ))
    (hΘ' : deriv (fun E : ℝ ↦ 2 * swWaveQ V₀ E * a + 2 * φR E) Eₙ ≠ 0) :
    let τ_sub_sm := fun E : ℝ ↦ deriv (fun e : ℝ ↦ χ e + swWaveQ V₀ e * a) E +
      thrLength (2 * b + a) (bwbPotential U V₀ a b) / Real.sqrt E
    let Γₙ :=
      bwbWidth (bwbReflProb U V₀ b Eₙ) (deriv (fun E : ℝ ↦ 2 * swWaveQ V₀ E * a + 2 * φR E) Eₙ)
    let sgn := if 0 < deriv (fun E : ℝ ↦ 2 * swWaveQ V₀ E * a + 2 * φR E) Eₙ then (1 : ℝ) else -1
    (fun E : ℝ ↦ subPeresClock (2 * b + a) (bwbPotential U V₀ a b) E -
      (τ_sub_sm E + sgn * (Γₙ / 2) / ((E - Eₙ) ^ 2 + (Γₙ / 2) ^ 2))) =O[𝓝 Eₙ] (fun E ↦ E - Eₙ) :=
  (bwb_peresClock_local_breitWigner hV₀ ha hb hEₙ hφR hχ n hres hΘ').2.congr_left fun E ↦ by
    rw [subPeresClock_apply]; ring

/-- Exceptional cavity sector (`C₀ = 0`): `A₀ = D₀ = ±1`, `excZeroTrans = A₀`, and
`τ_P^{bwb}(E) = -ℓ̃_thr / √E + O(√E)` as `E → 0⁺`. -/
theorem bwb_exceptional_asymptotics {U V₀ a b : ℝ} (hU : 0 < U) (hV₀ : 0 < V₀) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hC0 : bwbZeroC U V₀ a b = 0) :
    bwbZeroA U V₀ a b ^ 2 = 1 ∧
      excZeroTrans (2 * b + a) (bwbPotential U V₀ a b) = bwbZeroA U V₀ a b ∧
      (fun E : ℝ ↦ peresClock (2 * b + a) (bwbPotential U V₀ a b) E -
        (-excThrLength (2 * b + a) (bwbPotential U V₀ a b) / Real.sqrt E)) =O[𝓝[>] (0 : ℝ)]
        Real.sqrt := by
  have hV := isCompactPotential_bwb (U := U) (V₀ := V₀) ha hb
  obtain ⟨hA, hD, hC⟩ := transferEntries_bwb_zero hU hV₀ ha hb
  have hCz : transferC (2 * b + a) (bwbPotential U V₀ a b) 0 = 0 := by rw [hC, hC0]
  have hAD : bwbZeroA U V₀ a b ^ 2 = 1 := by
    have hm := transferA_mul_transferD_eq_one_of_transferC_eq_zero hV hCz; rwa [hA, hD, ← sq] at hm
  have hexc : excZeroTrans (2 * b + a) (bwbPotential U V₀ a b) = bwbZeroA U V₀ a b := by
    have hAne : bwbZeroA U V₀ a b ≠ 0 := fun h0 ↦ by rw [h0] at hAD; norm_num at hAD
    rw [excZeroTrans_def, hA, hD]; field_simp [hAne]; linear_combination -2 * hAD
  exact ⟨hAD, hexc, peresClock_exceptional_asymptotics hV hCz⟩

end
end Papers.arxiv_2606_02718
