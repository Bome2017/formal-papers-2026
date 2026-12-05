module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Berthier, Gabriel Niebel, Edoardo
   Provenzi, "Markovian dynamics of single-rebit open quantum systems with applications to
   colour perception", arXiv:2606.08117 (v1), https://arxiv.org/abs/2606.08117v1, DOI:
   https://doi.org/10.1007/s10773-026-06379-1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2606_08117.Defs
public import Papers.arxiv_2606_08117.SemigroupGenerator

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Unital Markovian Rebit Channels and Explicit `SL(2, ℝ)` Matrix Exponentials

This module formalizes the infinitesimal generator structure, explicit `SL(2, ℝ)` orbit matrix
exponentials, and symmetric `R(θ) D(Λ₁, Λ₂) R(θ)` decompositions for unital Markovian rebit
channels in Section 2.3 of Berthier, Niebel, and Provenzi (`arXiv:2606.08117v1`), verified under
standard Lean axioms:

* **Unital channels and generator structure**: `MarkovianRebitChannel.IsUnital`,
  `MarkovianRebitChannel.swapChannel`, `unitalGenMat`, and
  `MarkovianRebitChannel.exists_unitalGenMat`, proving unconditionally that the conjugated linear
  generator has the `σ₂`-free form `l₀ σ₀ + l₁ σ₁ + l₃ σ₃` with `l₀ + l₁ ≤ 0`, `l₀ - l₁ ≤ 0`,
  and `l₀ ≤ 0`, together with derivative formulas when `λ₁, λ₂, θ₁, θ₂` are right-differentiable
  at `0`.
* **Explicit `SL(2, ℝ)` matrix exponentials**: `unitalZeroMat`, `unitalNegMat`, `unitalPosMat`,
  and closed-form evaluations of `NormedSpace.exp (t • unitalGenMat l₀ l₁ l₃)` in the three
  `sl(2, ℝ)` orbit regimes `q = 0`, `q < 0`, and `q > 0` where `q = l₃² - l₁²`.
* **Canonical singular values and symmetric factorization (Corollary 2.1)**: `unitalLam₁Zero`
  (`unitalLam₁Zero_def`), `unitalLam₂Zero` (`unitalLam₂Zero_def`), `unitalLam₁Neg`
  (`unitalLam₁Neg_def`), `unitalLam₂Neg` (`unitalLam₂Neg_def`), `unitalLam₁Pos`
  (`unitalLam₁Pos_def`), `unitalLam₂Pos` (`unitalLam₂Pos_def`), `unitalAngleZero`,
  `unitalAngleNeg`, `unitalAnglePos`, and the symmetric `R(θ(t)) D(Λ₁(t), Λ₂(t)) R(θ(t))`
  factorization in all six subcases.

## Source correspondence

* `arXiv:2606.08117v1`, Section 2.3 (`subsec:unitalgeneral`): equations `eq:l-notations`,
  `eq:tildeC0`, `eq:dotC0`, `eq:expgenerator`, `eq:SC`, `eq:SB`, `eq:SA`, `eq:CPunital`,
  `eq:lambdaqnull`, `eq:thetaqneg`, `eq:lambda1qneg`, `eq:lambda2qneg`, `eq:thetaqpos`,
  `eq:lambdasqpositive1`, `eq:lambdasqpositive2`, and Corollary 2.1 (`eq:corRDR`).
-/

public section

noncomputable section

namespace Papers.arxiv_2606_08117

open Matrix
open scoped InnerProductSpace

/-! ### Part 1: Unital channels, generator matrix, and exponential building blocks -/

namespace MarkovianRebitChannel

/-- A Markovian rebit channel is unital if its translation parameter `w(t)` vanishes for all
`t ≥ 0`. -/
def IsUnital (C : MarkovianRebitChannel) : Prop := ∀ t : ℝ, 0 ≤ t → C.w t = 0

theorem isUnital_def (C : MarkovianRebitChannel) :
    C.IsUnital = ∀ t : ℝ, 0 ≤ t → C.w t = 0 := by rfl

@[simp] theorem isUnital_iff (C : MarkovianRebitChannel) :
    C.IsUnital ↔ ∀ t : ℝ, 0 ≤ t → C.w t = 0 := by rfl

theorem conjChannel_isUnital_iff (C : MarkovianRebitChannel) :
    C.conjChannel.IsUnital ↔ C.IsUnital := by simp [isUnital_iff]

theorem shiftVec_eq_zero_of_isUnital {C : MarkovianRebitChannel} (hU : C.IsUnital)
    {t : ℝ} (ht : 0 ≤ t) : C.shiftVec t = 0 := by rw [shiftVec_def, hU t ht, map_zero]

theorem action_eq_linMat_of_isUnital {C : MarkovianRebitChannel} (hU : C.IsUnital)
    {t : ℝ} (ht : 0 ≤ t) (v : EuclideanSpace ℝ (Fin 2)) :
    C.action t v = (C.linMat t).toEuclideanLin v := by
  rw [action_eq_linMat_add_shiftVec, shiftVec_eq_zero_of_isUnital hU ht, add_zero]

end MarkovianRebitChannel

/-- Complete-positivity characterization for unital channels (`w = 0`) with nonnegative scaling
coefficients (`eq:CPunital`). -/
theorem satisfiesChannelConstraints_zero_iff {lam₁ lam₂ : ℝ} (h1 : 0 ≤ lam₁) (h2 : 0 ≤ lam₂) :
    SatisfiesChannelConstraints lam₁ lam₂ 0 ↔ lam₁ ≤ 1 ∧ lam₂ ≤ 1 := by
  rw [satisfiesChannelConstraints_iff]
  constructor
  · rintro ⟨_, hl1, hl2, _, _⟩; exact ⟨(abs_le.mp hl1).2, (abs_le.mp hl2).2⟩
  · rintro ⟨hl1, hl2⟩
    refine ⟨?_, abs_le.mpr ⟨by linarith, hl1⟩, abs_le.mpr ⟨by linarith, hl2⟩,
      zero_mem_blochDisk, fun _ ↦ rfl⟩
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_symmChoiMatrix lam₁ lam₂ 0, fun x ↦ ?_⟩
    have hq : star x ⬝ᵥ (symmChoiMatrix lam₁ lam₂ 0) *ᵥ x =
        (1 + lam₁ + lam₂) * x 0 ^ 2 + (1 + lam₁ - lam₂) * x 1 ^ 2 +
          (1 - lam₁ + lam₂) * x 2 ^ 2 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    rw [hq]
    have ha : 0 ≤ 1 + lam₁ + lam₂ := by linarith
    have hb : 0 ≤ 1 + lam₁ - lam₂ := by linarith
    have hc : 0 ≤ 1 - lam₁ + lam₂ := by linarith
    positivity

/-- Infinitesimal generator `l₀ σ₀ + l₁ σ₁ + l₃ σ₃` of a conjugated Markovian rebit channel
(`eq:dotC0`). -/
def unitalGenMat (l₀ l₁ l₃ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  l₀ • sigma0 + l₁ • sigma1 + l₃ • sigma3

theorem unitalGenMat_def (l₀ l₁ l₃ : ℝ) :
    unitalGenMat l₀ l₁ l₃ = l₀ • sigma0 + l₁ • sigma1 + l₃ • sigma3 := by rw [unitalGenMat]

@[simp] theorem unitalGenMat_zero_zero (l₀ l₁ l₃ : ℝ) :
    unitalGenMat l₀ l₁ l₃ 0 0 = l₀ + l₁ := by simp [unitalGenMat]
@[simp] theorem unitalGenMat_zero_one (l₀ l₁ l₃ : ℝ) :
    unitalGenMat l₀ l₁ l₃ 0 1 = -l₃ := by simp [unitalGenMat]
@[simp] theorem unitalGenMat_one_zero (l₀ l₁ l₃ : ℝ) :
    unitalGenMat l₀ l₁ l₃ 1 0 = l₃ := by simp [unitalGenMat]
@[simp] theorem unitalGenMat_one_one (l₀ l₁ l₃ : ℝ) :
    unitalGenMat l₀ l₁ l₃ 1 1 = l₀ - l₁ := by simp [unitalGenMat]; ring

@[simp] theorem trace_unitalGenMat (l₀ l₁ l₃ : ℝ) :
    (unitalGenMat l₀ l₁ l₃).trace = 2 * l₀ := by simp [Matrix.trace, Fin.sum_univ_two]; ring

@[simp] theorem det_unitalGenMat (l₀ l₁ l₃ : ℝ) :
    (unitalGenMat l₀ l₁ l₃).det = (l₀ + l₁) * (l₀ - l₁) + l₃ ^ 2 := by
  rw [Matrix.det_fin_two]; simp; ring

/-- Explicit `q = 0` exponential building block `e^{l₀ t} (σ₀ + l₁ t σ₁ + l₃ t σ₃)` (`eq:SC`). -/
def unitalZeroMat (l₀ l₁ l₃ t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Real.exp (l₀ * t) • (sigma0 + (l₁ * t) • sigma1 + (l₃ * t) • sigma3)

theorem unitalZeroMat_def (l₀ l₁ l₃ t : ℝ) :
    unitalZeroMat l₀ l₁ l₃ t =
      Real.exp (l₀ * t) • (sigma0 + (l₁ * t) • sigma1 + (l₃ * t) • sigma3) := by
  rw [unitalZeroMat]

@[simp] theorem unitalZeroMat_zero (l₀ l₁ l₃ : ℝ) : unitalZeroMat l₀ l₁ l₃ 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [unitalZeroMat]

@[simp] theorem unitalZeroMat_zero_zero (l₀ l₁ l₃ t : ℝ) :
    unitalZeroMat l₀ l₁ l₃ t 0 0 = Real.exp (l₀ * t) * (1 + l₁ * t) := by simp [unitalZeroMat]
@[simp] theorem unitalZeroMat_zero_one (l₀ l₁ l₃ t : ℝ) :
    unitalZeroMat l₀ l₁ l₃ t 0 1 = -(Real.exp (l₀ * t) * (l₃ * t)) := by simp [unitalZeroMat]
@[simp] theorem unitalZeroMat_one_zero (l₀ l₁ l₃ t : ℝ) :
    unitalZeroMat l₀ l₁ l₃ t 1 0 = Real.exp (l₀ * t) * (l₃ * t) := by simp [unitalZeroMat]
@[simp] theorem unitalZeroMat_one_one (l₀ l₁ l₃ t : ℝ) :
    unitalZeroMat l₀ l₁ l₃ t 1 1 = Real.exp (l₀ * t) * (1 - l₁ * t) := by
  simp [unitalZeroMat]; ring

/-- Explicit `q < 0` exponential building block (`eq:SB`). -/
def unitalNegMat (l₀ l₁ l₃ t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let r := √(-(l₃ ^ 2 - l₁ ^ 2))
  Real.exp (l₀ * t) •
    (Real.cosh (t * r) • sigma0 + (Real.sinh (t * r) / r) • (l₁ • sigma1 + l₃ • sigma3))

theorem unitalNegMat_def (l₀ l₁ l₃ t : ℝ) :
    unitalNegMat l₀ l₁ l₃ t =
      Real.exp (l₀ * t) •
        (Real.cosh (t * √(-(l₃ ^ 2 - l₁ ^ 2))) • sigma0 +
          (Real.sinh (t * √(-(l₃ ^ 2 - l₁ ^ 2))) / √(-(l₃ ^ 2 - l₁ ^ 2))) •
            (l₁ • sigma1 + l₃ • sigma3)) := by rw [unitalNegMat]

@[simp] theorem unitalNegMat_zero (l₀ l₁ l₃ : ℝ) : unitalNegMat l₀ l₁ l₃ 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [unitalNegMat]

/-- Explicit `q > 0` exponential building block (`eq:SA`). -/
def unitalPosMat (l₀ l₁ l₃ t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let ω := √(l₃ ^ 2 - l₁ ^ 2)
  Real.exp (l₀ * t) •
    (Real.cos (t * ω) • sigma0 + (Real.sin (t * ω) / ω) • (l₁ • sigma1 + l₃ • sigma3))

theorem unitalPosMat_def (l₀ l₁ l₃ t : ℝ) :
    unitalPosMat l₀ l₁ l₃ t =
      Real.exp (l₀ * t) •
        (Real.cos (t * √(l₃ ^ 2 - l₁ ^ 2)) • sigma0 +
          (Real.sin (t * √(l₃ ^ 2 - l₁ ^ 2)) / √(l₃ ^ 2 - l₁ ^ 2)) •
            (l₁ • sigma1 + l₃ • sigma3)) := by rw [unitalPosMat]

@[simp] theorem unitalPosMat_zero (l₀ l₁ l₃ : ℝ) : unitalPosMat l₀ l₁ l₃ 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [unitalPosMat]

/-! ### Part 2: General `2 × 2` generator structure and channel-axis swap -/

/-- Pauli-basis expansion of `R(θ₁) D(λ₁, λ₂) R(θ₂)` (`eq:tildeC0`). -/
theorem rotMat_mul_scaleMat_mul_rotMat_eq_pauli (θ₁ lam₁ lam₂ θ₂ : ℝ) :
    rotMat θ₁ * scaleMat lam₁ lam₂ * rotMat θ₂ =
      (((lam₁ + lam₂) / 2) * Real.cos (θ₁ + θ₂)) • sigma0 +
      (((lam₁ - lam₂) / 2) * Real.cos (θ₁ - θ₂)) • sigma1 +
      (((lam₁ - lam₂) / 2) * Real.sin (θ₁ - θ₂)) • sigma2 +
      (((lam₁ + lam₂) / 2) * Real.sin (θ₁ + θ₂)) • sigma3 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    · simp [Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add,
        Real.cos_sub, Real.sin_sub]; ring

/-- Symmetric `R(θ) D(λ₁, λ₂) R(θ)` expansion in the Pauli basis (with vanishing `σ₂` term). -/
theorem rotMat_mul_scaleMat_mul_rotMat_same (θ lam₁ lam₂ : ℝ) :
    rotMat θ * scaleMat lam₁ lam₂ * rotMat θ =
      (((lam₁ + lam₂) / 2) * Real.cos (2 * θ)) • sigma0 +
      ((lam₁ - lam₂) / 2) • sigma1 +
      (((lam₁ + lam₂) / 2) * Real.sin (2 * θ)) • sigma3 := by
  rw [rotMat_mul_scaleMat_mul_rotMat_eq_pauli]; simp [two_mul]

/-- Conjugating `unitalGenMat l₀ l₁ l₃` by `rotMat (π / 2)` negates `l₁` while preserving `l₀`
and `l₃`. -/
theorem rotMat_pi_div_two_conj_unitalGenMat (l₀ l₁ l₃ : ℝ) :
    rotMat (Real.pi / 2) * unitalGenMat l₀ l₁ l₃ * rotMat (-(Real.pi / 2)) =
      unitalGenMat l₀ (-l₁) l₃ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring

private lemma rotMat_pi_div_two_conj_triple (θ₁ lam₁ lam₂ θ₂ : ℝ) :
    rotMat θ₁ * scaleMat lam₂ lam₁ * rotMat θ₂ =
      rotMat (Real.pi / 2) * (rotMat θ₁ * scaleMat lam₁ lam₂ * rotMat θ₂) *
        rotMat (-(Real.pi / 2)) := by
  have h1 : rotMat θ₁ * rotMat (Real.pi / 2) = rotMat (Real.pi / 2) * rotMat θ₁ := by
    rw [← rotMat_add, ← rotMat_add, add_comm]
  have h2 : rotMat (-(Real.pi / 2)) * rotMat θ₂ = rotMat θ₂ * rotMat (-(Real.pi / 2)) := by
    rw [← rotMat_add, ← rotMat_add, add_comm]
  have hs : rotMat (Real.pi / 2) * scaleMat lam₁ lam₂ * rotMat (-(Real.pi / 2)) =
      scaleMat lam₂ lam₁ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Real.cos_pi_div_two, Real.sin_pi_div_two]
  rw [← hs]
  calc rotMat θ₁ * (rotMat (Real.pi / 2) * scaleMat lam₁ lam₂ * rotMat (-(Real.pi / 2))) * rotMat θ₂
      = (rotMat θ₁ * rotMat (Real.pi / 2)) * scaleMat lam₁ lam₂ *
          (rotMat (-(Real.pi / 2)) * rotMat θ₂) := by simp only [mul_assoc]
    _ = rotMat (Real.pi / 2) * (rotMat θ₁ * scaleMat lam₁ lam₂ * rotMat θ₂) *
          rotMat (-(Real.pi / 2)) := by rw [h1, h2]; simp only [mul_assoc]

private lemma satisfiesChannelConstraints_swap {lam₁ lam₂ : ℝ} {w : EuclideanSpace ℝ (Fin 2)}
    (h : SatisfiesChannelConstraints lam₁ lam₂ w) :
    SatisfiesChannelConstraints lam₂ lam₁ ((rotMat (Real.pi / 2)).toEuclideanLin w) := by
  rw [satisfiesChannelConstraints_iff] at h ⊢
  obtain ⟨hpos, hl1, hl2, hw, hmax⟩ := h
  refine ⟨?_, hl2, hl1, (preservesBlochDisk_iff.mp (preservesBlochDisk_rotMat _)) w hw,
    fun hm ↦ by rw [max_comm] at hm; rw [hmax hm, map_zero]⟩
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hpos ⊢
  refine ⟨isHermitian_symmChoiMatrix _ _ _, fun x ↦ ?_⟩
  convert hpos.2 ![x 0, x 2, -x 1] using 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Real.cos_pi_div_two, Real.sin_pi_div_two]
  ring

private lemma swapChannel_action_eq (C : MarkovianRebitChannel) (t : ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) :
    rebitChannelAction (C.θ₁ t) (C.lam₂ t) (C.lam₁ t) (C.θ₂ t)
        ((rotMat (Real.pi / 2)).toEuclideanLin (C.w t)) u =
      (rotMat (Real.pi / 2)).toEuclideanLin
        (C.action t ((rotMat (-(Real.pi / 2))).toEuclideanLin u)) := by
  have hcomm1 : rotMat (C.θ₁ t) * rotMat (Real.pi / 2) =
      rotMat (Real.pi / 2) * rotMat (C.θ₁ t) := by
    rw [← rotMat_add, ← rotMat_add, add_comm]
  rw [rebitChannelAction_eq_linear_add_shift, C.action_apply,
    rebitChannelAction_eq_linear_add_shift, map_add, rotMat_pi_div_two_conj_triple,
    toEuclideanLin_mul, toEuclideanLin_mul, toEuclideanLin_mul, toEuclideanLin_mul]
  congr 1; rw [← toEuclideanLin_mul, ← toEuclideanLin_mul, hcomm1]

/-- Axis-swapped Markovian rebit channel obtained by conjugating `C` with `rotMat (π / 2)`,
exchanging `λ₁` and `λ₂` and flipping the sign of `l₁`. -/
def MarkovianRebitChannel.swapChannel (C : MarkovianRebitChannel) : MarkovianRebitChannel where
  θ₁ := C.θ₁; lam₁ := C.lam₂; lam₂ := C.lam₁; θ₂ := C.θ₂
  w t := (rotMat (Real.pi / 2)).toEuclideanLin (C.w t)
  semigroup t₁ t₂ ht₁ ht₂ v hv := by
    rw [swapChannel_action_eq C (t₁ + t₂), swapChannel_action_eq C t₂, swapChannel_action_eq C t₁]
    have hv' := (preservesBlochDisk_iff.mp (preservesBlochDisk_rotMat (-(Real.pi / 2)))) v hv
    rw [rotMat_neg_toEuclideanLin, C.action_apply, C.action_apply,
      C.semigroup t₁ t₂ ht₁ ht₂ _ hv']
    simp [MarkovianRebitChannel.action_apply]
  zero_id v hv := by
    rw [C.lam₁_zero, C.lam₂_zero, C.w_zero, map_zero, rebitChannelAction_eq_linear_add_shift,
      scaleMat_one_one, mul_one, C.rotMat_θ₁_mul_rotMat_θ₂_zero]; simp
  continuousOn_θ₁ := C.continuousOn_θ₁; continuousOn_lam₁ := C.continuousOn_lam₂
  continuousOn_lam₂ := C.continuousOn_lam₁; continuousOn_θ₂ := C.continuousOn_θ₂
  continuousOn_w := (rotMat (Real.pi / 2)).toEuclideanLin.continuous_of_finiteDimensional
    |>.comp_continuousOn C.continuousOn_w
  preserves_blochDisk t ht := by
    rw [preservesBlochDisk_rebitChannelAction_iff, preservesBlochDisk_iff]
    intro v hv
    have haff := (preservesBlochDisk_iff.mp
      ((preservesBlochDisk_rebitChannelAction_iff _ _ _ _ _).mp
        (C.preserves_blochDisk t ht))) _
      ((preservesBlochDisk_iff.mp (preservesBlochDisk_rotMat (-(Real.pi / 2)))) v hv)
    convert (preservesBlochDisk_iff.mp (preservesBlochDisk_rotMat (Real.pi / 2))) _ haff using 1
    apply ext_blochVec <;> simp [affineAction_def, Real.cos_pi_div_two, Real.sin_pi_div_two]
  channel_constraints t ht := satisfiesChannelConstraints_swap (C.channel_constraints t ht)

@[simp] theorem MarkovianRebitChannel.swapChannel_lam₁ (C : MarkovianRebitChannel) :
    C.swapChannel.lam₁ = C.lam₂ := by rw [swapChannel]
@[simp] theorem MarkovianRebitChannel.swapChannel_lam₂ (C : MarkovianRebitChannel) :
    C.swapChannel.lam₂ = C.lam₁ := by rw [swapChannel]
@[simp] theorem MarkovianRebitChannel.swapChannel_θ₁ (C : MarkovianRebitChannel) :
    C.swapChannel.θ₁ = C.θ₁ := by rw [swapChannel]
@[simp] theorem MarkovianRebitChannel.swapChannel_θ₂ (C : MarkovianRebitChannel) :
    C.swapChannel.θ₂ = C.θ₂ := by rw [swapChannel]

theorem MarkovianRebitChannel.swapChannel_isUnital_iff (C : MarkovianRebitChannel) :
    C.swapChannel.IsUnital ↔ C.IsUnital := by
  simp only [isUnital_iff]
  refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ ?_⟩
  · simpa [swapChannel] using congrArg (rotMat (-(Real.pi / 2))).toEuclideanLin (h t ht)
  · change (rotMat (Real.pi / 2)).toEuclideanLin (C.w t) = 0; rw [h t ht, map_zero]

theorem MarkovianRebitChannel.swapChannel_conjChannel_linMat (C : MarkovianRebitChannel) (t : ℝ) :
    C.swapChannel.conjChannel.linMat t =
      rotMat (Real.pi / 2) * C.conjChannel.linMat t * rotMat (-(Real.pi / 2)) := by
  rw [linMat_def, linMat_def, conjChannel_θ₁, conjChannel_θ₂, conjChannel_lam₁, conjChannel_lam₂,
    swapChannel_θ₁, swapChannel_θ₂, swapChannel_lam₁, swapChannel_lam₂,
    conjChannel_θ₁, conjChannel_θ₂, conjChannel_lam₁, conjChannel_lam₂]
  exact rotMat_pi_div_two_conj_triple _ _ _ _

section GeneratorStructure

open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace

private lemma tendsto_matrix_entry_slope {T : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {G : Matrix (Fin 2) (Fin 2) ℝ} (hT : HasDerivWithinAt T G (Set.Ici 0) 0) (i j : Fin 2) :
    Filter.Tendsto (fun h : ℝ ↦ h⁻¹ * (T h i j - T 0 i j))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (G i j)) := by
  rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope] at hT
  have hslope : Filter.Tendsto (fun h : ℝ ↦ h⁻¹ • (T h - T 0))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds G) := by
    refine (hT.mono_left (nhdsWithin_mono 0 fun x hx ↦ ⟨hx, ne_of_gt hx⟩)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h _; rw [slope_def_module, sub_zero]
  have hcont : Continuous (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A i j) := by
    rw [Matrix.linftyOpTopologicalSpace_eq (Fin 2) (Fin 2) ℝ]
    exact (continuous_apply j).comp (continuous_apply i)
  exact (hcont.continuousAt.tendsto.comp hslope).congr fun h ↦ by simp [smul_eq_mul]

private lemma linMat_diag_le_one (C : MarkovianRebitChannel) {t : ℝ} (ht : 0 ≤ t) :
    C.linMat t 0 0 ≤ 1 ∧ C.linMat t 1 1 ≤ 1 := by
  have hb : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 →
      ‖(C.linMat t).toEuclideanLin (blochVec x y)‖ ^ 2 ≤ 1 := fun x y hxy ↦ by
    have hnorm : ‖(C.linMat t).toEuclideanLin (blochVec x y)‖ ≤ ‖blochVec x y‖ := by
      rw [C.linMat_def, toEuclideanLin_mul, toEuclideanLin_mul, norm_rotMat_toEuclideanLin]
      set u := (rotMat (C.θ₂ t)).toEuclideanLin (blochVec x y)
      have hsq : ‖(scaleMat (C.lam₁ t) (C.lam₂ t)).toEuclideanLin u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [norm_sq_eq_coords, norm_sq_eq_coords]; simp
        have h1 : C.lam₁ t ^ 2 ≤ 1 := by nlinarith [C.lam₁_pos ht, C.lam₁_le_one ht]
        have h2 : C.lam₂ t ^ 2 ≤ 1 := by nlinarith [C.lam₂_pos ht, C.lam₂_le_one ht]
        nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
      rw [← norm_rotMat_toEuclideanLin (C.θ₂ t) (blochVec x y)]
      nlinarith [norm_nonneg ((scaleMat (C.lam₁ t) (C.lam₂ t)).toEuclideanLin u), norm_nonneg u]
    have hbn : ‖blochVec x y‖ = 1 := by rw [norm_eq_sqrt_coords]; simp [hxy]
    rw [hbn] at hnorm; nlinarith [norm_nonneg ((C.linMat t).toEuclideanLin (blochVec x y))]
  have h0 := hb 1 0 (by norm_num); have h1 := hb 0 1 (by norm_num)
  rw [norm_sq_eq_coords] at h0 h1; simp at h0 h1; exact ⟨by nlinarith, by nlinarith⟩

/-- Structural theorem on the infinitesimal generator of `C.conjChannel`: without any extra `C¹`
assumption, the generator has the `σ₂`-free form `unitalGenMat l₀ l₁ l₃` with `l₀ + l₁ ≤ 0`,
`l₀ - l₁ ≤ 0`, `l₀ ≤ 0`, and `HasDerivWithinAt (fun t ↦ C.lam₁ t - C.lam₂ t) (2 * l₁)` on `[0, ∞)`
at `0`. -/
theorem MarkovianRebitChannel.generator_eq_unitalGenMat (C : MarkovianRebitChannel)
    {G : Matrix (Fin 2) (Fin 2) ℝ}
    (hG : HasDerivWithinAt C.conjChannel.linMat G (Set.Ici 0) 0) :
    let l₀ := (G 0 0 + G 1 1) / 2
    let l₁ := (G 0 0 - G 1 1) / 2
    let l₃ := G 1 0
    G = unitalGenMat l₀ l₁ l₃ ∧
      HasDerivWithinAt (fun t ↦ C.lam₁ t - C.lam₂ t) (2 * l₁) (Set.Ici 0) 0 ∧
      l₀ + l₁ ≤ 0 ∧ l₀ - l₁ ≤ 0 ∧ l₀ ≤ 0 := by
  intro l₀ l₁ l₃; set Ct := C.conjChannel
  have hdiff_lim : Filter.Tendsto (fun h : ℝ ↦ h⁻¹ * (Ct.linMat h 0 0 - Ct.linMat h 1 1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (G 0 0 - G 1 1)) :=
    ((tendsto_matrix_entry_slope hG 0 0).sub (tendsto_matrix_entry_slope hG 1 1)).congr fun h ↦ by
      simp [Ct.linMat_zero]; ring
  have hsum_lim : Filter.Tendsto (fun h : ℝ ↦ h⁻¹ * (Ct.linMat h 0 1 + Ct.linMat h 1 0))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (G 0 1 + G 1 0)) :=
    ((tendsto_matrix_entry_slope hG 0 1).add (tendsto_matrix_entry_slope hG 1 0)).congr fun h ↦ by
      simp [Ct.linMat_zero]; ring
  have hθ_lim : Filter.Tendsto (fun h ↦ Ct.θ₁ h - Ct.θ₂ h) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hcont : ContinuousWithinAt (fun h ↦ Ct.θ₁ h - Ct.θ₂ h) (Set.Ici 0) 0 :=
      (Ct.continuousOn_θ₁ 0 Set.self_mem_Ici).sub (Ct.continuousOn_θ₂ 0 Set.self_mem_Ici)
    have h0 : Ct.θ₁ 0 - Ct.θ₂ 0 = 0 := by simp [Ct]
    simpa [h0] using hcont.tendsto.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
  have hcos_lim : Filter.Tendsto (fun h ↦ Real.cos (Ct.θ₁ h - Ct.θ₂ h))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    simpa [Function.comp_def] using Real.continuous_cos.continuousAt.tendsto.comp hθ_lim
  have hsin_lim : Filter.Tendsto (fun h ↦ Real.sin (Ct.θ₁ h - Ct.θ₂ h))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa [Function.comp_def] using Real.continuous_sin.continuousAt.tendsto.comp hθ_lim
  have hcoord : ∀ h : ℝ,
      Ct.linMat h 0 0 - Ct.linMat h 1 1 = (C.lam₁ h - C.lam₂ h) * Real.cos (Ct.θ₁ h - Ct.θ₂ h) ∧
      Ct.linMat h 0 1 + Ct.linMat h 1 0 = (C.lam₁ h - C.lam₂ h) * Real.sin (Ct.θ₁ h - Ct.θ₂ h) := by
    intro h
    have hexp := rotMat_mul_scaleMat_mul_rotMat_eq_pauli (Ct.θ₁ h) (Ct.lam₁ h) (Ct.lam₂ h) (Ct.θ₂ h)
    rw [← Ct.linMat_def h] at hexp
    have e00 := congr_fun₂ hexp 0 0; have e01 := congr_fun₂ hexp 0 1
    have e10 := congr_fun₂ hexp 1 0; have e11 := congr_fun₂ hexp 1 1
    simp only [Matrix.add_apply, Matrix.smul_apply, sigma0_zero_zero, sigma1_zero_zero,
      sigma2_zero_zero, sigma3_zero_zero, sigma0_zero_one, sigma1_zero_one, sigma2_zero_one,
      sigma3_zero_one, sigma0_one_zero, sigma1_one_zero, sigma2_one_zero, sigma3_one_zero,
      sigma0_one_one, sigma1_one_one, sigma2_one_one, sigma3_one_one, smul_eq_mul, mul_one,
      mul_zero, mul_neg, add_zero, zero_add, Ct, conjChannel_lam₁, conjChannel_lam₂]
      at e00 e01 e10 e11
    exact ⟨by linarith, by linarith⟩
  have hlam_slope : Filter.Tendsto (fun h : ℝ ↦ h⁻¹ * (C.lam₁ h - C.lam₂ h))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (G 0 0 - G 1 1)) := by
    have hdiv := hdiff_lim.div hcos_lim one_ne_zero; rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hcos_lim.eventually (isOpen_ne.mem_nhds one_ne_zero)] with h hc
    dsimp only [Pi.div_apply]; rw [(hcoord h).1, ← mul_assoc, mul_div_cancel_right₀ _ hc]
  have hlam_deriv : HasDerivWithinAt (fun t ↦ C.lam₁ t - C.lam₂ t) (2 * l₁) (Set.Ici 0) 0 := by
    rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope,
      show 2 * l₁ = G 0 0 - G 1 1 from by dsimp [l₁]; ring]
    refine (hlam_slope.mono_left (nhdsWithin_mono 0 Set.sdiff_subset)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h _
    simp [slope_def_field, div_eq_inv_mul, C.lam₁_zero, C.lam₂_zero]
  have hG_skew : G 0 1 + G 1 0 = 0 := by
    have hmul := hlam_slope.mul hsin_lim; rw [mul_zero] at hmul
    exact tendsto_nhds_unique hsum_lim (hmul.congr fun h ↦ by rw [(hcoord h).2, mul_assoc])
  have hG_eq : G = unitalGenMat l₀ l₁ l₃ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [l₀, l₁, l₃] <;> linarith
  have hdiag_le : ∀ i : Fin 2, G i i ≤ 0 := fun i ↦ by
    refine le_of_tendsto (tendsto_matrix_entry_slope hG i i) ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    rw [Ct.linMat_zero, Matrix.one_apply_eq]; have hd := linMat_diag_le_one Ct (le_of_lt hh)
    fin_cases i <;> exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt hh))
      (sub_nonpos.mpr (by first | exact hd.1 | exact hd.2))
  have hG00_le := hdiag_le 0; have hG11_le := hdiag_le 1
  refine ⟨hG_eq, hlam_deriv, ?_, ?_, ?_⟩ <;> dsimp [l₀, l₁] <;> linarith

/-- Existence of the `σ₂`-free generator `unitalGenMat l₀ l₁ l₃` and homogeneous generator for any
`MarkovianRebitChannel`. -/
theorem MarkovianRebitChannel.exists_unitalGenMat (C : MarkovianRebitChannel) :
    ∃ (l₀ l₁ l₃ : ℝ) (u : EuclideanSpace ℝ (Fin 2)),
      HasDerivWithinAt C.conjChannel.linMat (unitalGenMat l₀ l₁ l₃) (Set.Ici 0) 0 ∧
      HasDerivWithinAt C.conjChannel.shiftVec u (Set.Ici 0) 0 ∧
      HasDerivWithinAt (fun t ↦ C.lam₁ t - C.lam₂ t) (2 * l₁) (Set.Ici 0) 0 ∧
      l₀ + l₁ ≤ 0 ∧ l₀ - l₁ ≤ 0 ∧ l₀ ≤ 0 ∧
      (∀ t : ℝ, 0 ≤ t → C.conjChannel.linMat t = NormedSpace.exp (t • unitalGenMat l₀ l₁ l₃)) ∧
      (∀ t : ℝ, 0 ≤ t → C.conjChannel.homogMat t =
        NormedSpace.exp (t • homogGenMat (unitalGenMat l₀ l₁ l₃) u)) := by
  obtain ⟨G, u, _, hG_deriv, hu_deriv, hH_exp, hG_exp⟩ := C.conjChannel.exists_generator
  obtain ⟨hG_eq, hlam_d, h1, h2, h0⟩ := C.generator_eq_unitalGenMat hG_deriv
  refine ⟨(G 0 0 + G 1 1) / 2, (G 0 0 - G 1 1) / 2, G 1 0, u,
    hG_eq ▸ hG_deriv, hu_deriv, hlam_d, h1, h2, h0,
    fun t ht ↦ by rw [← hG_eq]; exact hG_exp t ht,
    fun t ht ↦ by rw [← hG_eq]; exact hH_exp t ht⟩

/-- Derivative identification (`eq:l-notations`, `eq:dotC0`, `eq:necessary`): when `λ₁, λ₂, θ₁, θ₂`
have right-derivatives at `0`, the generator parameters are `l₀ = (λ̇₁(0) + λ̇₂(0))/2`,
`l₁ = (λ̇₁(0) - λ̇₂(0))/2`, `l₃ = θ̇₁(0) + θ̇₂(0)` with `λ̇₁(0) ≤ 0` and `λ̇₂(0) ≤ 0`. -/
theorem MarkovianRebitChannel.unitalGenMat_eq_of_hasDerivWithinAt
    (C : MarkovianRebitChannel) {dlam₁ dlam₂ dθ₁ dθ₂ : ℝ}
    (hlam₁ : HasDerivWithinAt C.lam₁ dlam₁ (Set.Ici 0) 0)
    (hlam₂ : HasDerivWithinAt C.lam₂ dlam₂ (Set.Ici 0) 0)
    (hθ₁ : HasDerivWithinAt C.θ₁ dθ₁ (Set.Ici 0) 0)
    (hθ₂ : HasDerivWithinAt C.θ₂ dθ₂ (Set.Ici 0) 0)
    {G : Matrix (Fin 2) (Fin 2) ℝ}
    (hG : HasDerivWithinAt C.conjChannel.linMat G (Set.Ici 0) 0) :
    G = unitalGenMat ((dlam₁ + dlam₂) / 2) ((dlam₁ - dlam₂) / 2) (dθ₁ + dθ₂) ∧
      dlam₁ ≤ 0 ∧ dlam₂ ≤ 0 := by
  set Ct := C.conjChannel
  have hsub_d : ∀ {f : ℝ → ℝ} {d : ℝ}, HasDerivWithinAt f d (Set.Ici 0) 0 →
      HasDerivWithinAt (fun t ↦ f t - f 0) d (Set.Ici 0) 0 := by
    intro f d hf; have h := hf.sub (hasDerivWithinAt_const (0 : ℝ) (Set.Ici 0) (f 0))
    rwa [sub_zero] at h
  have hθ₁' : HasDerivWithinAt Ct.θ₁ dθ₁ (Set.Ici 0) 0 := by
    rw [show Ct.θ₁ = fun t ↦ C.θ₁ t - C.θ₁ 0 from funext C.conjChannel_θ₁]; exact hsub_d hθ₁
  have hθ₂' : HasDerivWithinAt Ct.θ₂ dθ₂ (Set.Ici 0) 0 := by
    rw [show Ct.θ₂ = fun t ↦ C.θ₂ t - C.θ₂ 0 from funext C.conjChannel_θ₂]; exact hsub_d hθ₂
  have hsum_θ := hθ₁'.add hθ₂'; have hdif_θ := hθ₁'.sub hθ₂'
  have hθp0 : Ct.θ₁ 0 + Ct.θ₂ 0 = 0 := by simp [Ct]
  have hθm0 : Ct.θ₁ 0 - Ct.θ₂ 0 = 0 := by simp [Ct]
  have hpauli_d : HasDerivWithinAt Ct.linMat
      (unitalGenMat ((dlam₁ + dlam₂) / 2) ((dlam₁ - dlam₂) / 2) (dθ₁ + dθ₂)) (Set.Ici 0) 0 := by
    have h0 := (((hlam₁.add hlam₂).div_const 2).mul
      (by simpa [Pi.add_apply, hθp0] using hsum_θ.cos)).smul_const sigma0
    have h1 := (((hlam₁.sub hlam₂).div_const 2).mul
      (by simpa [Pi.sub_apply, hθm0] using hdif_θ.cos)).smul_const sigma1
    have h2 := (((hlam₁.sub hlam₂).div_const 2).mul
      (by simpa [Pi.sub_apply, hθm0] using hdif_θ.sin)).smul_const sigma2
    have h3 := (((hlam₁.add hlam₂).div_const 2).mul
      (by simpa [Pi.add_apply, hθp0] using hsum_θ.sin)).smul_const sigma3
    have hfun : Ct.linMat = fun t ↦
        ((C.lam₁ t + C.lam₂ t) / 2 * Real.cos (Ct.θ₁ t + Ct.θ₂ t)) • sigma0 +
        ((C.lam₁ t - C.lam₂ t) / 2 * Real.cos (Ct.θ₁ t - Ct.θ₂ t)) • sigma1 +
        ((C.lam₁ t - C.lam₂ t) / 2 * Real.sin (Ct.θ₁ t - Ct.θ₂ t)) • sigma2 +
        ((C.lam₁ t + C.lam₂ t) / 2 * Real.sin (Ct.θ₁ t + Ct.θ₂ t)) • sigma3 := by
      funext t; rw [Ct.linMat_def t, rotMat_mul_scaleMat_mul_rotMat_eq_pauli]; simp [Ct]
    rw [hfun]; convert ((h0.add h1).add h2).add h3 using 1
    simp [unitalGenMat, hθp0, hθm0, C.lam₁_zero, C.lam₂_zero]
  have hG_eq : G = unitalGenMat ((dlam₁ + dlam₂) / 2) ((dlam₁ - dlam₂) / 2) (dθ₁ + dθ₂) :=
    (hG.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      (hpauli_d.derivWithin (uniqueDiffWithinAt_Ici 0))
  obtain ⟨_, _, h1, h2, _⟩ := C.generator_eq_unitalGenMat hG
  have h00 : G 0 0 = dlam₁ := by rw [hG_eq, unitalGenMat_zero_zero]; ring
  have h11 : G 1 1 = dlam₂ := by rw [hG_eq, unitalGenMat_one_one]; ring
  exact ⟨hG_eq, by linarith, by linarith⟩

end GeneratorStructure

/-! ### Part 3: Explicit `SL(2, ℝ)` matrix exponentials (`eq:SC`, `eq:SB`, `eq:SA`) -/

/-- Minimal polynomial identity `(l₁ σ₁ + l₃ σ₃)² = (-q) σ₀` where `q = l₃² - l₁²`. -/
theorem sq_sl2_gen (l₁ l₃ : ℝ) :
    (l₁ • sigma1 + l₃ • sigma3) * (l₁ • sigma1 + l₃ • sigma3) =
      (-(l₃ ^ 2 - l₁ ^ 2)) • sigma0 := by
  ext i j; fin_cases i <;> fin_cases j <;> · simp [Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- Even and odd powers of `l₁ σ₁ + l₃ σ₃` in terms of `q = l₃² - l₁²`. -/
theorem pow_sl2_gen (l₁ l₃ : ℝ) (k : ℕ) :
    (l₁ • sigma1 + l₃ • sigma3) ^ (2 * k) = (-(l₃ ^ 2 - l₁ ^ 2)) ^ k • sigma0 ∧
      (l₁ • sigma1 + l₃ • sigma3) ^ (2 * k + 1) =
        (-(l₃ ^ 2 - l₁ ^ 2)) ^ k • (l₁ • sigma1 + l₃ • sigma3) := by
  induction k with
  | zero => simp [sigma0_def]
  | succ k ih =>
    have heven : (l₁ • sigma1 + l₃ • sigma3) ^ (2 * (k + 1)) =
        (-(l₃ ^ 2 - l₁ ^ 2)) ^ (k + 1) • sigma0 := by
      rw [show 2 * (k + 1) = 2 * k + 2 from by ring, pow_add, pow_two, ih.1, sq_sl2_gen,
        smul_mul_smul_comm, sigma0_mul, ← pow_succ]
    exact ⟨heven, by rw [pow_succ, heven, smul_mul_assoc, sigma0_mul]⟩

section MatrixExponentials

open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace

private lemma eq_exp_smul_of_hasDerivAt {G : Matrix (Fin 2) (Fin 2) ℝ}
    {y : ℝ → Matrix (Fin 2) (Fin 2) ℝ} (hy0 : y 0 = 1)
    (hy' : ∀ t : ℝ, HasDerivAt y (G * y t) t) (t : ℝ) :
    y t = NormedSpace.exp (t • G) := by
  let f : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ NormedSpace.exp ((-s) • G) * y s
  have hf_deriv : ∀ s : ℝ, HasDerivAt f 0 s := fun s ↦ by
    have hexp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((-u) • G))
        (-(NormedSpace.exp ((-s) • G) * G)) s := by
      have h1 := (hasDerivAt_exp_smul_const G (-s)).scomp s (hasDerivAt_id s).neg
      rwa [neg_one_smul] at h1
    convert hexp.mul (hy' s) using 1; simp [mul_assoc]
  have heq : NormedSpace.exp ((-t) • G) * y t = 1 :=
    (is_const_of_deriv_eq_zero (fun s ↦ (hf_deriv s).differentiableAt)
      (fun s ↦ (hf_deriv s).deriv) t 0).trans (by simp [f, hy0])
  have hcomm : Commute (t • G) ((-t) • G) := by
    simp only [Commute, SemiconjBy, smul_mul_smul_comm, mul_comm]
  calc y t = (NormedSpace.exp (t • G) * NormedSpace.exp ((-t) • G)) * y t := by
        rw [← NormedSpace.exp_add_of_commute hcomm, ← add_smul, add_neg_cancel, zero_smul,
          NormedSpace.exp_zero, one_mul]
    _ = NormedSpace.exp (t • G) := by rw [mul_assoc, heq, mul_one]

private lemma exp_unitalGenMat_eq_of_ode {l₀ l₁ l₃ κ : ℝ} {c s : ℝ → ℝ}
    (hc0 : c 0 = 1) (hs0 : s 0 = 0)
    (hc' : ∀ u : ℝ, HasDerivAt c (κ * s u) u) (hs' : ∀ u : ℝ, HasDerivAt s (c u) u)
    (hκ : -(l₃ ^ 2 - l₁ ^ 2) = κ) (t : ℝ) :
    NormedSpace.exp (t • unitalGenMat l₀ l₁ l₃) =
      Real.exp (l₀ * t) • (c t • sigma0 + s t • (l₁ • sigma1 + l₃ • sigma3)) := by
  symm; set A := l₁ • sigma1 + l₃ • sigma3
  have hA2 : A * A = κ • sigma0 := by rw [sq_sl2_gen, hκ]
  let y : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun u ↦ Real.exp (l₀ * u) • (c u • sigma0 + s u • A)
  refine eq_exp_smul_of_hasDerivAt (y := y)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [y, hc0, hs0]) (fun u ↦ ?_) t
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (l₀ * x)) (l₀ * Real.exp (l₀ * u)) u := by
    simpa [mul_comm] using ((hasDerivAt_id u).const_mul l₀).exp
  have hmat : HasDerivAt (fun x : ℝ ↦ c x • sigma0 + s x • A)
      ((κ * s u) • sigma0 + c u • A) u :=
    ((hc' u).smul_const sigma0).add ((hs' u).smul_const A)
  have hG : unitalGenMat l₀ l₁ l₃ = l₀ • sigma0 + A := by simp [unitalGenMat_def, A, add_assoc]
  rw [show unitalGenMat l₀ l₁ l₃ * y u =
      Real.exp (l₀ * u) • ((κ * s u) • sigma0 + c u • A) + (l₀ * Real.exp (l₀ * u)) •
        (c u • sigma0 + s u • A) from by
    dsimp [y]
    rw [hG, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, sigma0_mul, mul_add,
      mul_smul_comm, mul_sigma0, mul_smul_comm, hA2, smul_smul, smul_smul,
      mul_comm (s u) κ, add_comm (c u • A), mul_comm (Real.exp (l₀ * u)) l₀,
      add_comm ((l₀ * Real.exp (l₀ * u)) • _)]]
  exact hexp.smul hmat

/-- Explicit matrix exponential in Case 1 (`q = 0`, `eq:SC`). -/
theorem exp_unitalGenMat_of_q_eq_zero {l₀ l₁ l₃ : ℝ} (hq : l₃ ^ 2 - l₁ ^ 2 = 0) (t : ℝ) :
    NormedSpace.exp (t • unitalGenMat l₀ l₁ l₃) = unitalZeroMat l₀ l₁ l₃ t := by
  refine (exp_unitalGenMat_eq_of_ode (κ := 0) (c := fun _ ↦ 1) (s := id) rfl rfl
    (fun u ↦ by simpa using hasDerivAt_const u (1 : ℝ)) hasDerivAt_id (by linarith) t).trans ?_
  rw [unitalZeroMat_def]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Explicit matrix exponential in Case 2 (`q < 0`, `eq:SB`). -/
theorem exp_unitalGenMat_of_q_neg {l₀ l₁ l₃ : ℝ} (hq : l₃ ^ 2 - l₁ ^ 2 < 0) (t : ℝ) :
    NormedSpace.exp (t • unitalGenMat l₀ l₁ l₃) = unitalNegMat l₀ l₁ l₃ t := by
  set r := √(-(l₃ ^ 2 - l₁ ^ 2))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (neg_pos.mpr hq)
  have hr_sq : r ^ 2 = -(l₃ ^ 2 - l₁ ^ 2) := Real.sq_sqrt (neg_nonneg.mpr hq.le)
  refine exp_unitalGenMat_eq_of_ode (κ := r ^ 2) (c := fun u ↦ Real.cosh (u * r))
    (s := fun u ↦ Real.sinh (u * r) / r) (by simp) (by simp) (fun u ↦ ?_) (fun u ↦ ?_)
    hr_sq.symm t
  · convert ((hasDerivAt_id u).mul_const r).cosh using 1; · rfl
    · simp; field_simp [hr_pos.ne']
  · convert (((hasDerivAt_id u).mul_const r).sinh).div_const r using 1; · rfl
    · simp [mul_div_cancel_right₀ _ hr_pos.ne']

/-- Explicit matrix exponential in Case 3 (`q > 0`, `eq:SA`). -/
theorem exp_unitalGenMat_of_q_pos {l₀ l₁ l₃ : ℝ} (hq : 0 < l₃ ^ 2 - l₁ ^ 2) (t : ℝ) :
    NormedSpace.exp (t • unitalGenMat l₀ l₁ l₃) = unitalPosMat l₀ l₁ l₃ t := by
  set ω := √(l₃ ^ 2 - l₁ ^ 2)
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr hq
  have hω_sq : ω ^ 2 = l₃ ^ 2 - l₁ ^ 2 := Real.sq_sqrt hq.le
  refine exp_unitalGenMat_eq_of_ode (κ := -(ω ^ 2)) (c := fun u ↦ Real.cos (u * ω))
    (s := fun u ↦ Real.sin (u * ω) / ω) (by simp) (by simp) (fun u ↦ ?_) (fun u ↦ ?_)
    (show -(l₃ ^ 2 - l₁ ^ 2) = -(ω ^ 2) by linarith [hω_sq]) t
  · convert ((hasDerivAt_id u).mul_const ω).cos using 1; · rfl
    · simp; field_simp [hω_pos.ne']
  · convert (((hasDerivAt_id u).mul_const ω).sin).div_const ω using 1; · rfl
    · simp [mul_div_cancel_right₀ _ hω_pos.ne']

end MatrixExponentials

/-- Special case `q = 0, l₁ = 0`: isotropic contraction `e^{l₀ t} σ₀`. -/
theorem unitalZeroMat_of_l1_eq_zero {l₀ l₁ l₃ : ℝ} (hq : l₃ ^ 2 - l₁ ^ 2 = 0) (hl₁ : l₁ = 0)
    (t : ℝ) : unitalZeroMat l₀ l₁ l₃ t = scaleMat (Real.exp (l₀ * t)) (Real.exp (l₀ * t)) := by
  have hl₃ : l₃ = 0 := by nlinarith
  subst hl₁; subst hl₃
  ext i j; fin_cases i <;> fin_cases j <;> simp [unitalZeroMat]

/-- Special case `q < 0, l₃ = 0` with `0 < l₁`: diagonal scaling `diag(e^{(l₀+l₁)t}, e^{(l₀-l₁)t})`.
-/
theorem unitalNegMat_of_l3_eq_zero {l₀ l₁ : ℝ} (hl₁ : 0 < l₁) (t : ℝ) :
    unitalNegMat l₀ l₁ 0 t =
      scaleMat (Real.exp ((l₀ + l₁) * t)) (Real.exp ((l₀ - l₁) * t)) := by
  have hr : √(-((0 : ℝ) ^ 2 - l₁ ^ 2)) = l₁ := by
    simpa [zero_pow, sub_eq_add_neg] using Real.sqrt_sq hl₁.le
  have hrot0 : rotMat 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp
  have hscale := rotMat_mul_scaleMat_mul_rotMat_same 0
    (Real.exp ((l₀ + l₁) * t)) (Real.exp ((l₀ - l₁) * t))
  rw [hrot0, one_mul, mul_one, mul_zero, Real.cos_zero, Real.sin_zero, mul_one, mul_zero,
    zero_smul, add_zero] at hscale
  rw [unitalNegMat_def, hr, zero_smul, add_zero, smul_smul, div_mul_cancel₀ _ hl₁.ne',
    smul_add, smul_smul, smul_smul, hscale]
  congr 1 <;> congr 1
  · rw [Real.cosh_eq, ← mul_div_assoc, mul_add, ← Real.exp_add, ← Real.exp_add]
    congr 2 <;> ring
  · rw [Real.sinh_eq, ← mul_div_assoc, mul_sub, ← Real.exp_add, ← Real.exp_add]
    congr 2 <;> ring

/-- Special case `q > 0, l₁ = 0`: isotropic contraction composed with the signed rotation
`rotMat (l₃ * t)`. -/
theorem unitalPosMat_of_l1_eq_zero {l₀ l₃ : ℝ} (hl₃ : l₃ ≠ 0) (t : ℝ) :
    unitalPosMat l₀ 0 l₃ t =
      scaleMat (Real.exp (l₀ * t)) (Real.exp (l₀ * t)) * rotMat (l₃ * t) := by
  have hω : √(l₃ ^ 2 - (0 : ℝ) ^ 2) = |l₃| := by simp [Real.sqrt_sq_eq_abs]
  rw [unitalPosMat_def, hω]
  have hcos : Real.cos (t * |l₃|) = Real.cos (l₃ * t) := by
    rw [mul_comm]; rcases le_or_gt 0 l₃ with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, neg_mul, Real.cos_neg]
  have hsin : Real.sin (t * |l₃|) / |l₃| * l₃ = Real.sin (l₃ * t) := by
    rw [mul_comm t]; rcases lt_or_gt_of_ne hl₃ with h | h
    · rw [abs_of_neg h, neg_mul, Real.sin_neg]
      have : -l₃ ≠ 0 := neg_ne_zero.mpr hl₃; field_simp
    · rw [abs_of_pos h]; field_simp [hl₃]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hcos, ← hsin]

/-! ### Part 4: Canonical singular values, rotation angles, and Corollary 2.1 (`eq:corRDR`) -/

/-- First singular value `λ₁(t)` in Case 1 (`q = 0`, `eq:lambdaqnull`). -/
def unitalLam₁Zero (l₀ l₁ t : ℝ) : ℝ := Real.exp (l₀ * t) * (√(1 + (l₁ * t) ^ 2) + l₁ * t)

/-- Second singular value `λ₂(t)` in Case 1 (`q = 0`, `eq:lambdaqnull`). -/
def unitalLam₂Zero (l₀ l₁ t : ℝ) : ℝ := Real.exp (l₀ * t) * (√(1 + (l₁ * t) ^ 2) - l₁ * t)

/-- Rotation angle `θ(t)` in Case 1 (`q = 0`), equal to `± arctan(l₁ t) / 2` when `l₃ = ±l₁`. -/
def unitalAngleZero (l₃ t : ℝ) : ℝ := Real.arctan (l₃ * t) / 2

theorem unitalLam₁Zero_def (l₀ l₁ t : ℝ) :
    unitalLam₁Zero l₀ l₁ t = Real.exp (l₀ * t) * (√(1 + (l₁ * t) ^ 2) + l₁ * t) := by
  rw [unitalLam₁Zero]
theorem unitalLam₂Zero_def (l₀ l₁ t : ℝ) :
    unitalLam₂Zero l₀ l₁ t = Real.exp (l₀ * t) * (√(1 + (l₁ * t) ^ 2) - l₁ * t) := by
  rw [unitalLam₂Zero]
theorem unitalAngleZero_def (l₃ t : ℝ) :
    unitalAngleZero l₃ t = Real.arctan (l₃ * t) / 2 := by rw [unitalAngleZero]

/-- First singular value `λ₁(t)` in Case 2 (`q < 0`, `eq:lambda1qneg`). -/
def unitalLam₁Neg (l₀ l₁ l₃ t : ℝ) : ℝ :=
  let q := l₃ ^ 2 - l₁ ^ 2
  (Real.exp (l₀ * t) / √(-q)) *
    (√(Real.sinh (t * √(-q)) ^ 2 * l₁ ^ 2 - q) + Real.sinh (t * √(-q)) * l₁)

/-- Second singular value `λ₂(t)` in Case 2 (`q < 0`, `eq:lambda2qneg`). -/
def unitalLam₂Neg (l₀ l₁ l₃ t : ℝ) : ℝ :=
  let q := l₃ ^ 2 - l₁ ^ 2
  (Real.exp (l₀ * t) / √(-q)) *
    (√(Real.sinh (t * √(-q)) ^ 2 * l₁ ^ 2 - q) - Real.sinh (t * √(-q)) * l₁)

/-- Rotation angle `θ(t)` in Case 2 (`q < 0`, `eq:thetaqneg`). -/
def unitalAngleNeg (l₁ l₃ t : ℝ) : ℝ :=
  let r := √(-(l₃ ^ 2 - l₁ ^ 2))
  Real.arctan ((l₃ / r) * Real.tanh (t * r)) / 2

theorem unitalLam₁Neg_def (l₀ l₁ l₃ t : ℝ) :
    unitalLam₁Neg l₀ l₁ l₃ t = (Real.exp (l₀ * t) / √(-(l₃ ^ 2 - l₁ ^ 2))) *
      (√(Real.sinh (t * √(-(l₃ ^ 2 - l₁ ^ 2))) ^ 2 * l₁ ^ 2 - (l₃ ^ 2 - l₁ ^ 2)) +
        Real.sinh (t * √(-(l₃ ^ 2 - l₁ ^ 2))) * l₁) := by rw [unitalLam₁Neg]

theorem unitalLam₂Neg_def (l₀ l₁ l₃ t : ℝ) :
    unitalLam₂Neg l₀ l₁ l₃ t = (Real.exp (l₀ * t) / √(-(l₃ ^ 2 - l₁ ^ 2))) *
      (√(Real.sinh (t * √(-(l₃ ^ 2 - l₁ ^ 2))) ^ 2 * l₁ ^ 2 - (l₃ ^ 2 - l₁ ^ 2)) -
        Real.sinh (t * √(-(l₃ ^ 2 - l₁ ^ 2))) * l₁) := by rw [unitalLam₂Neg]

theorem unitalAngleNeg_def (l₁ l₃ t : ℝ) : unitalAngleNeg l₁ l₃ t =
    Real.arctan ((l₃ / √(-(l₃ ^ 2 - l₁ ^ 2))) *
      Real.tanh (t * √(-(l₃ ^ 2 - l₁ ^ 2)))) / 2 := by rw [unitalAngleNeg]

/-- First singular value `λ₁(t)` in Case 3 (`q > 0`, `eq:lambdasqpositive1`). -/
def unitalLam₁Pos (l₀ l₁ l₃ t : ℝ) : ℝ :=
  let q := l₃ ^ 2 - l₁ ^ 2
  (Real.exp (l₀ * t) / √q) * (√(Real.sin (t * √q) ^ 2 * l₁ ^ 2 + q) + Real.sin (t * √q) * l₁)

/-- Second singular value `λ₂(t)` in Case 3 (`q > 0`, `eq:lambdasqpositive2`). -/
def unitalLam₂Pos (l₀ l₁ l₃ t : ℝ) : ℝ :=
  let q := l₃ ^ 2 - l₁ ^ 2
  (Real.exp (l₀ * t) / √q) * (√(Real.sin (t * √q) ^ 2 * l₁ ^ 2 + q) - Real.sin (t * √q) * l₁)

/-- Rotation angle `θ(t)` in Case 3 (`q > 0`, `eq:thetaqpos`). -/
def unitalAnglePos (l₁ l₃ t : ℝ) : ℝ :=
  let ω := √(l₃ ^ 2 - l₁ ^ 2)
  Complex.arg (↑(Real.cos (t * ω)) + ↑((l₃ / ω) * Real.sin (t * ω)) * Complex.I) / 2

theorem unitalLam₁Pos_def (l₀ l₁ l₃ t : ℝ) :
    unitalLam₁Pos l₀ l₁ l₃ t = (Real.exp (l₀ * t) / √(l₃ ^ 2 - l₁ ^ 2)) *
      (√(Real.sin (t * √(l₃ ^ 2 - l₁ ^ 2)) ^ 2 * l₁ ^ 2 + (l₃ ^ 2 - l₁ ^ 2)) +
        Real.sin (t * √(l₃ ^ 2 - l₁ ^ 2)) * l₁) := by rw [unitalLam₁Pos]

theorem unitalLam₂Pos_def (l₀ l₁ l₃ t : ℝ) :
    unitalLam₂Pos l₀ l₁ l₃ t = (Real.exp (l₀ * t) / √(l₃ ^ 2 - l₁ ^ 2)) *
      (√(Real.sin (t * √(l₃ ^ 2 - l₁ ^ 2)) ^ 2 * l₁ ^ 2 + (l₃ ^ 2 - l₁ ^ 2)) -
        Real.sin (t * √(l₃ ^ 2 - l₁ ^ 2)) * l₁) := by rw [unitalLam₂Pos]

theorem unitalAnglePos_def (l₁ l₃ t : ℝ) : unitalAnglePos l₁ l₃ t =
    Complex.arg (↑(Real.cos (t * √(l₃ ^ 2 - l₁ ^ 2))) +
      ↑((l₃ / √(l₃ ^ 2 - l₁ ^ 2)) * Real.sin (t * √(l₃ ^ 2 - l₁ ^ 2))) * Complex.I) / 2 := by
  rw [unitalAnglePos]

/-! #### Strict positivity of the canonical singular values -/

private lemma sqrt_add_pos_and_sub_pos {a b : ℝ} (hb : 0 < b) :
    0 < √(a ^ 2 + b) + a ∧ 0 < √(a ^ 2 + b) - a := by
  have hlt : |a| < √(a ^ 2 + b) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  exact ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩

theorem unitalLamZero_pos (l₀ l₁ t : ℝ) :
    0 < unitalLam₁Zero l₀ l₁ t ∧ 0 < unitalLam₂Zero l₀ l₁ t := by
  have hp := sqrt_add_pos_and_sub_pos (a := l₁ * t) (b := 1) zero_lt_one
  rw [add_comm ((l₁ * t) ^ 2) 1] at hp
  exact ⟨mul_pos (Real.exp_pos _) hp.1, mul_pos (Real.exp_pos _) hp.2⟩

theorem unitalLamNeg_pos (l₀ : ℝ) {l₁ l₃ : ℝ} (hq : l₃ ^ 2 - l₁ ^ 2 < 0) (t : ℝ) :
    0 < unitalLam₁Neg l₀ l₁ l₃ t ∧ 0 < unitalLam₂Neg l₀ l₁ l₃ t := by
  set r := √(-(l₃ ^ 2 - l₁ ^ 2)); have hr : 0 < r := Real.sqrt_pos.mpr (neg_pos.mpr hq)
  have hp := sqrt_add_pos_and_sub_pos (a := Real.sinh (t * r) * l₁) (b := -(l₃ ^ 2 - l₁ ^ 2))
    (neg_pos.mpr hq)
  rw [mul_pow, ← sub_eq_add_neg] at hp
  exact ⟨mul_pos (div_pos (Real.exp_pos _) hr) hp.1, mul_pos (div_pos (Real.exp_pos _) hr) hp.2⟩

theorem unitalLamPos_pos (l₀ : ℝ) {l₁ l₃ : ℝ} (hq : 0 < l₃ ^ 2 - l₁ ^ 2) (t : ℝ) :
    0 < unitalLam₁Pos l₀ l₁ l₃ t ∧ 0 < unitalLam₂Pos l₀ l₁ l₃ t := by
  set ω := √(l₃ ^ 2 - l₁ ^ 2); have hω : 0 < ω := Real.sqrt_pos.mpr hq
  have hp := sqrt_add_pos_and_sub_pos (a := Real.sin (t * ω) * l₁) (b := l₃ ^ 2 - l₁ ^ 2) hq
  rw [mul_pow] at hp
  exact ⟨mul_pos (div_pos (Real.exp_pos _) hω) hp.1, mul_pos (div_pos (Real.exp_pos _) hω) hp.2⟩

/-! #### Symmetric `R(θ) D(Λ₁, Λ₂) R(θ)` factorization (Corollary 2.1, `eq:corRDR`) -/

/-- Tangent formula for `unitalAngleZero` (`l₃ = ±l₁`). -/
theorem unitalAngleZero_eq_sign_arctan {l₁ l₃ : ℝ} (hq : l₃ ^ 2 - l₁ ^ 2 = 0) (hl₁ : l₁ ≠ 0)
    (t : ℝ) : unitalAngleZero l₃ t = (l₃ / (2 * l₁)) * Real.arctan (l₁ * t) := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show l₃ ^ 2 = l₁ ^ 2 by linarith) with rfl | rfl
  · rw [unitalAngleZero_def]; field_simp
  · rw [unitalAngleZero_def, neg_mul, Real.arctan_neg]; field_simp

/-- Case 1 (`q = 0`) symmetric factorization `unitalZeroMat = R(θ) D(Λ₁, Λ₂) R(θ)`. -/
theorem unitalZeroMat_eq_rotMat_scaleMat_rotMat {l₀ l₁ l₃ : ℝ} (hq : l₃ ^ 2 - l₁ ^ 2 = 0) (t : ℝ) :
    unitalZeroMat l₀ l₁ l₃ t =
      rotMat (unitalAngleZero l₃ t) *
        scaleMat (unitalLam₁Zero l₀ l₁ t) (unitalLam₂Zero l₀ l₁ t) *
        rotMat (unitalAngleZero l₃ t) := by
  rw [rotMat_mul_scaleMat_mul_rotMat_same, unitalAngleZero_def, mul_div_cancel₀ _ two_ne_zero,
    Real.cos_arctan, Real.sin_arctan, unitalLam₁Zero_def, unitalLam₂Zero_def]
  have hsq : 1 + (l₃ * t) ^ 2 = 1 + (l₁ * t) ^ 2 := by
    rw [mul_pow, mul_pow, show l₃ ^ 2 = l₁ ^ 2 by linarith]
  have hpos : 0 < √(1 + (l₁ * t) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [hsq, unitalZeroMat_def]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp [hpos.ne'] <;> ring

/-- Tangent relation for `unitalAngleNeg` (`eq:thetaqneg`). -/
theorem tan_two_mul_unitalAngleNeg (l₁ l₃ t : ℝ) :
    Real.tan (2 * unitalAngleNeg l₁ l₃ t) =
      (l₃ / √(-(l₃ ^ 2 - l₁ ^ 2))) * Real.tanh (t * √(-(l₃ ^ 2 - l₁ ^ 2))) := by
  rw [unitalAngleNeg_def, mul_div_cancel₀ _ two_ne_zero, Real.tan_arctan]

private lemma rotMat_scaleMat_rotMat_of_cos_sin {θ c s A l₀ l₁ l₃ t : ℝ} (hA : A ≠ 0)
    (hcos : Real.cos (2 * θ) = c / A) (hsin : Real.sin (2 * θ) = (l₃ * s) / A) :
    Real.exp (l₀ * t) • (c • sigma0 + s • (l₁ • sigma1 + l₃ • sigma3)) =
      rotMat θ *
        scaleMat (Real.exp (l₀ * t) * (A + l₁ * s)) (Real.exp (l₀ * t) * (A - l₁ * s)) *
        rotMat θ := by
  rw [rotMat_mul_scaleMat_mul_rotMat_same, hcos, hsin]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp [hA] <;> ring

/-- Case 2 (`q < 0`) symmetric factorization `unitalNegMat = R(θ) D(Λ₁, Λ₂) R(θ)`. -/
theorem unitalNegMat_eq_rotMat_scaleMat_rotMat {l₀ l₁ l₃ : ℝ} (hq : l₃ ^ 2 - l₁ ^ 2 < 0) (t : ℝ) :
    unitalNegMat l₀ l₁ l₃ t =
      rotMat (unitalAngleNeg l₁ l₃ t) *
        scaleMat (unitalLam₁Neg l₀ l₁ l₃ t) (unitalLam₂Neg l₀ l₁ l₃ t) *
        rotMat (unitalAngleNeg l₁ l₃ t) := by
  set q := l₃ ^ 2 - l₁ ^ 2; set r := √(-q)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (neg_pos.mpr hq)
  have hr_sq : r ^ 2 = -q := Real.sq_sqrt (neg_nonneg.mpr hq.le)
  have hcosh_pos : 0 < Real.cosh (t * r) := Real.cosh_pos _
  set A := √(Real.sinh (t * r) ^ 2 * l₁ ^ 2 - q)
  have hA_pos : 0 < A := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (Real.sinh (t * r) * l₁)])
  have hrad : 1 + ((l₃ / r) * Real.tanh (t * r)) ^ 2 =
      (Real.sinh (t * r) ^ 2 * l₁ ^ 2 - q) / (r * Real.cosh (t * r)) ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    have hcs : Real.cosh (t * r) ^ 2 = 1 + Real.sinh (t * r) ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq (t * r)]
    rw [mul_pow, div_pow, div_pow, mul_pow, hr_sq]
    have hc_ne : Real.cosh (t * r) ^ 2 ≠ 0 := pow_ne_zero 2 hcosh_pos.ne'
    dsimp [q] at *; field_simp [hq.ne, hc_ne]; rw [hcs]; ring
  have hsqrt : √(1 + ((l₃ / r) * Real.tanh (t * r)) ^ 2) = A / (r * Real.cosh (t * r)) := by
    rw [hrad, Real.sqrt_div (by nlinarith [sq_nonneg (Real.sinh (t * r) * l₁)]),
      Real.sqrt_sq (mul_pos hr_pos hcosh_pos).le]
  have hr_eq : √(-(l₃ ^ 2 - l₁ ^ 2)) = r := rfl
  have hA_eq : √(Real.sinh (t * r) ^ 2 * l₁ ^ 2 - (l₃ ^ 2 - l₁ ^ 2)) = A := rfl
  rw [unitalNegMat_def, unitalLam₁Neg_def, unitalLam₂Neg_def, hr_eq, hA_eq,
    show (Real.exp (l₀ * t) / r) * (A + Real.sinh (t * r) * l₁) =
      Real.exp (l₀ * t) * (A / r + l₁ * (Real.sinh (t * r) / r)) by field_simp [hr_pos.ne'],
    show (Real.exp (l₀ * t) / r) * (A - Real.sinh (t * r) * l₁) =
      Real.exp (l₀ * t) * (A / r - l₁ * (Real.sinh (t * r) / r)) by field_simp [hr_pos.ne']]
  refine rotMat_scaleMat_rotMat_of_cos_sin (div_pos hA_pos hr_pos).ne' ?_ ?_
  · rw [unitalAngleNeg_def, mul_div_cancel₀ _ two_ne_zero, Real.cos_arctan, hr_eq, hsqrt]
    field_simp [hr_pos.ne', hA_pos.ne', hcosh_pos.ne']
  · rw [unitalAngleNeg_def, mul_div_cancel₀ _ two_ne_zero, Real.sin_arctan, hr_eq, hsqrt,
      Real.tanh_eq_sinh_div_cosh]
    field_simp [hr_pos.ne', hA_pos.ne', hcosh_pos.ne']

private lemma unitalPos_complex_props {l₁ l₃ : ℝ} (hq : 0 < l₃ ^ 2 - l₁ ^ 2) (t : ℝ) :
    let ω := √(l₃ ^ 2 - l₁ ^ 2)
    let z : ℂ := ↑(Real.cos (t * ω)) + ↑((l₃ / ω) * Real.sin (t * ω)) * Complex.I
    z.re = Real.cos (t * ω) ∧ z.im = (l₃ / ω) * Real.sin (t * ω) ∧
      ‖z‖ = √(Real.sin (t * ω) ^ 2 * l₁ ^ 2 + (l₃ ^ 2 - l₁ ^ 2)) / ω ∧ z ≠ 0 := by
  intro ω z; have hω_pos : 0 < ω := Real.sqrt_pos.mpr hq
  have hω_sq : ω ^ 2 = l₃ ^ 2 - l₁ ^ 2 := Real.sq_sqrt hq.le
  have hre : z.re = Real.cos (t * ω) := by
    simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
  have him : z.im = (l₃ / ω) * Real.sin (t * ω) := by
    simp only [z, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
  have hnsq : Complex.normSq z =
      (Real.sin (t * ω) ^ 2 * l₁ ^ 2 + (l₃ ^ 2 - l₁ ^ 2)) / ω ^ 2 := by
    rw [Complex.normSq_apply, hre, him]
    have hsc := Real.sin_sq_add_cos_sq (t * ω); field_simp [hω_pos.ne']; nlinarith [hω_sq, hsc]
  have hnorm : ‖z‖ = √(Real.sin (t * ω) ^ 2 * l₁ ^ 2 + (l₃ ^ 2 - l₁ ^ 2)) / ω := by
    rw [Complex.norm_def, hnsq, Real.sqrt_div (by positivity), Real.sqrt_sq hω_pos.le]
  exact ⟨hre, him, hnorm, by
    rw [← norm_ne_zero_iff, hnorm]; exact (div_pos (Real.sqrt_pos.mpr (by positivity)) hω_pos).ne'⟩

/-- Tangent relation for `unitalAnglePos` whenever `cos(t √q) ≠ 0` (`eq:thetaqpos`). -/
theorem tan_two_mul_unitalAnglePos {l₁ l₃ : ℝ} (hq : 0 < l₃ ^ 2 - l₁ ^ 2) {t : ℝ}
    (hcos : Real.cos (t * √(l₃ ^ 2 - l₁ ^ 2)) ≠ 0) :
    Real.tan (2 * unitalAnglePos l₁ l₃ t) =
      (l₃ / √(l₃ ^ 2 - l₁ ^ 2)) * Real.tan (t * √(l₃ ^ 2 - l₁ ^ 2)) := by
  obtain ⟨hre, him, _, hz_ne⟩ := unitalPos_complex_props hq t
  rw [unitalAnglePos_def, mul_div_cancel₀ _ two_ne_zero, Real.tan_eq_sin_div_cos,
    Complex.sin_arg, Complex.cos_arg hz_ne, div_div_div_cancel_right₀ (norm_ne_zero_iff.mpr hz_ne),
    hre, him, Real.tan_eq_sin_div_cos, mul_div_assoc', div_eq_div_iff hcos hcos]

/-- Case 3 (`q > 0`) symmetric factorization `unitalPosMat = R(θ) D(Λ₁, Λ₂) R(θ)`. -/
theorem unitalPosMat_eq_rotMat_scaleMat_rotMat {l₀ l₁ l₃ : ℝ} (hq : 0 < l₃ ^ 2 - l₁ ^ 2) (t : ℝ) :
    unitalPosMat l₀ l₁ l₃ t =
      rotMat (unitalAnglePos l₁ l₃ t) *
        scaleMat (unitalLam₁Pos l₀ l₁ l₃ t) (unitalLam₂Pos l₀ l₁ l₃ t) *
        rotMat (unitalAnglePos l₁ l₃ t) := by
  set q := l₃ ^ 2 - l₁ ^ 2; set ω := √q; have hω_pos : 0 < ω := Real.sqrt_pos.mpr hq
  set A := √(Real.sin (t * ω) ^ 2 * l₁ ^ 2 + q)
  have hA_pos : 0 < A := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨hre, him, hnorm, hz_ne⟩ := unitalPos_complex_props hq t
  have hω_eq : √(l₃ ^ 2 - l₁ ^ 2) = ω := rfl
  have hA_eq : √(Real.sin (t * ω) ^ 2 * l₁ ^ 2 + (l₃ ^ 2 - l₁ ^ 2)) = A := rfl
  rw [unitalPosMat_def, unitalLam₁Pos_def, unitalLam₂Pos_def, hω_eq, hA_eq,
    show (Real.exp (l₀ * t) / ω) * (A + Real.sin (t * ω) * l₁) =
      Real.exp (l₀ * t) * (A / ω + l₁ * (Real.sin (t * ω) / ω)) by field_simp [hω_pos.ne'],
    show (Real.exp (l₀ * t) / ω) * (A - Real.sin (t * ω) * l₁) =
      Real.exp (l₀ * t) * (A / ω - l₁ * (Real.sin (t * ω) / ω)) by field_simp [hω_pos.ne']]
  refine rotMat_scaleMat_rotMat_of_cos_sin (div_pos hA_pos hω_pos).ne' ?_ ?_
  · rw [unitalAnglePos_def, mul_div_cancel₀ _ two_ne_zero, Complex.cos_arg hz_ne, hre, hnorm,
      hω_eq, hA_eq]
  · rw [unitalAnglePos_def, mul_div_cancel₀ _ two_ne_zero, Complex.sin_arg, him, hnorm,
      hω_eq, hA_eq]; ring

/-- Subcase `q > 0, l₁ = 0` symmetric factorization with the signed angle `θ(t) = l₃ t / 2`. -/
theorem unitalPosMat_of_l1_eq_zero_RDR {l₀ l₃ : ℝ} (hl₃ : l₃ ≠ 0) (t : ℝ) :
    unitalPosMat l₀ 0 l₃ t =
      rotMat (l₃ * t / 2) * scaleMat (Real.exp (l₀ * t)) (Real.exp (l₀ * t)) *
        rotMat (l₃ * t / 2) := by
  rw [unitalPosMat_of_l1_eq_zero hl₃ t, rotMat_mul_scaleMat_mul_rotMat_same,
    mul_div_cancel₀ _ two_ne_zero]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

end Papers.arxiv_2606_08117

end
