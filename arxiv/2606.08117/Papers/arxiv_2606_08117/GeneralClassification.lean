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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2606_08117.Defs
public import Papers.arxiv_2606_08117.MarkovianAffine
public import Papers.arxiv_2606_08117.SemigroupGenerator
public import Papers.arxiv_2606_08117.UnitalClassification

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Matrix.Normed

/-!
# Classification of General Markovian Rebit Channels

Formalizes Section 2.4 of Berthier, Niebel, and Provenzi (`arXiv:2606.08117v1`):
* **Unital part**: `MarkovianRebitChannel.unitalPart`, `unitalPart_isUnital`,
  `unitalPart_classification`, and `unitalPart_RDR`.
* **Proposition 3 (`coro1.1`)**: `MarkovianRebitChannel.proposition_general_classification`.
* **Reparameterization & counterexample**: `coro1_1_shift_reparam` and
  `exists_coro1_1_literal_R_counterexample`.
* **Remark 3**: `hasMarkovianAffineComponent_imp_unitalGen_trichotomy`,
  `hasMarkovianAffineComponent_of_unitalGen_cond`, and
  `hasMarkovianAffineComponent_iff_unitalGen_trichotomy_of_isUnital`.

## Source correspondence

* `arXiv:2606.08117v1`, Section 2.4 (`sec:general`): Proposition 3 (`coro1.1`) and Remark 3.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_08117

open Matrix
open scoped InnerProductSpace

/-! ### Part 1: Private helpers -/

private lemma eq_of_unitalGenMat_eq {l₀ l₁ l₃ l₀' l₁' l₃' : ℝ}
    (h : unitalGenMat l₀ l₁ l₃ = unitalGenMat l₀' l₁' l₃') :
    l₀ = l₀' ∧ l₁ = l₁' ∧ l₃ = l₃' := by
  have h00 := congr_fun₂ h 0 0; have h11 := congr_fun₂ h 1 1; have h10 := congr_fun₂ h 1 0
  simp only [unitalGenMat_zero_zero, unitalGenMat_one_one, unitalGenMat_one_zero] at h00 h11 h10
  exact ⟨by linarith, by linarith, h10⟩

private lemma eq_zero_of_continuousOn_sin_eq_zero {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Ici 0)) (hf0 : f 0 = 0)
    (hsin : ∀ t : ℝ, 0 ≤ t → Real.sin (f t) = 0) :
    ∀ t : ℝ, 0 ≤ t → f t = 0 := by
  intro t ht; by_contra hne
  set y := min |f t| (Real.pi / 2)
  have hy_pos : 0 < y := lt_min (abs_pos.mpr hne) (by positivity)
  have hy_lt : y < Real.pi := lt_of_le_of_lt (min_le_right _ _) (half_lt_self Real.pi_pos)
  obtain ⟨u, hu, huy⟩ := intermediate_value_Icc (f := fun s ↦ |f s|) ht
    (continuous_abs.comp_continuousOn (hcont.mono Set.Icc_subset_Ici_self))
    (show y ∈ Set.Icc |f 0| |f t| by rw [hf0, abs_zero]; exact ⟨hy_pos.le, min_le_left _ _⟩)
  have hsin_pos : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy_pos hy_lt
  have hfu0 : Real.sin (f u) = 0 := hsin u hu.1
  rcases eq_or_eq_neg_of_abs_eq huy with h | h
  · rw [h] at hfu0; linarith
  · rw [h, Real.sin_neg] at hfu0; linarith

private lemma singular_values_eq_of_rotMat_scaleMat_eq {θ₁ θ₂ lam₁ lam₂ μ₁ μ₂ : ℝ}
    (hl1 : 0 < lam₁) (hl2 : 0 < lam₂) (hm1 : 0 < μ₁) (hm2 : 0 < μ₂)
    (heq : rotMat θ₁ * scaleMat lam₁ lam₂ * rotMat θ₂ = scaleMat μ₁ μ₂) :
    (lam₁ = μ₁ ∧ lam₂ = μ₂) ∨ (lam₁ = μ₂ ∧ lam₂ = μ₁) := by
  have hdet : lam₁ * lam₂ = μ₁ * μ₂ := by
    simpa [Matrix.det_mul, det_rotMat, det_scaleMat] using congrArg Matrix.det heq
  have hfro : lam₁ ^ 2 + lam₂ ^ 2 = μ₁ ^ 2 + μ₂ ^ 2 := by
    have hm := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ (Mᵀ * M).trace) heq
    have hmt : (rotMat θ₁ * scaleMat lam₁ lam₂ * rotMat θ₂)ᵀ *
        (rotMat θ₁ * scaleMat lam₁ lam₂ * rotMat θ₂) =
        rotMat (-θ₂) * scaleMat (lam₁ ^ 2) (lam₂ ^ 2) * rotMat θ₂ := by
      simp only [Matrix.transpose_mul, rotMat_transpose, scaleMat_transpose, Matrix.mul_assoc]
      rw [← mul_assoc (rotMat (-θ₁)), rotMat_neg_mul, one_mul,
        ← mul_assoc (scaleMat lam₁ lam₂), scaleMat_mul, ← sq, ← sq, ← mul_assoc]
    rw [hmt] at hm
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.transpose_apply, rotMat_zero_zero, rotMat_zero_one, rotMat_one_zero, rotMat_one_one,
      scaleMat_apply_zero_zero, scaleMat_apply_zero_one, scaleMat_apply_one_zero,
      scaleMat_apply_one_one, Real.cos_neg, Real.sin_neg] at hm
    nlinarith [Real.sin_sq_add_cos_sq θ₂]
  have hsum : lam₁ + lam₂ = μ₁ + μ₂ := by
    nlinarith [show (lam₁ + lam₂) ^ 2 = (μ₁ + μ₂) ^ 2 by linarith]
  rcases eq_or_eq_neg_of_sq_eq_sq (lam₁ - lam₂) (μ₁ - μ₂) (by linarith) with h | h
  · left; exact ⟨by linarith, by linarith⟩
  · right; exact ⟨by linarith, by linarith⟩

section ExpScale

open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace

private lemma derivWithin_eq_of_hasDerivWithinAt_matrix {n : ℕ}
    {T : ℝ → Matrix (Fin n) (Fin n) ℝ} {G₁ G₂ : Matrix (Fin n) (Fin n) ℝ}
    (h1 : HasDerivWithinAt T G₁ (Set.Ici 0) 0)
    (h2 : HasDerivWithinAt T G₂ (Set.Ici 0) 0) : G₁ = G₂ :=
  (h1.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    (h2.derivWithin (uniqueDiffWithinAt_Ici 0))

private lemma exp_smul_unitalGenMat_l3_zero (l₀ l₁ t : ℝ) :
    NormedSpace.exp (t • unitalGenMat l₀ l₁ 0) =
      scaleMat (Real.exp ((l₀ + l₁) * t)) (Real.exp ((l₀ - l₁) * t)) := by
  rcases lt_trichotomy l₁ 0 with hl₁ | rfl | hl₁
  · have hq : (0 : ℝ) ^ 2 - l₁ ^ 2 < 0 := by nlinarith
    have hr : √(-((0 : ℝ) ^ 2 - l₁ ^ 2)) = -l₁ := by
      rw [zero_pow two_ne_zero, zero_sub, neg_neg, Real.sqrt_sq_eq_abs, abs_of_neg hl₁]
    have hcm : Real.cosh (l₁ * t) + -Real.sinh (l₁ * t) = Real.exp (-(l₁ * t)) := by
      rw [← sub_eq_add_neg, Real.cosh_sub_sinh]
    refine (exp_unitalGenMat_of_q_neg hq t).trans ?_
    rw [unitalNegMat_def, hr]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [div_mul_cancel₀ _ hl₁.ne, Real.cosh_add_sinh, hcm, ← Real.exp_add, add_mul,
        sub_eq_add_neg, mul_comm t l₁]
  · refine (exp_unitalGenMat_of_q_eq_zero (by norm_num) t).trans ?_
    rw [unitalZeroMat_of_l1_eq_zero (by norm_num) rfl]; simp
  · exact (exp_unitalGenMat_of_q_neg (by nlinarith) t).trans (unitalNegMat_of_l3_eq_zero hl₁ t)

private lemma generator_eq_conj_unitalGenMat (C : MarkovianRebitChannel)
    {G₀ : Matrix (Fin 2) (Fin 2) ℝ} (hG₀ : HasDerivWithinAt C.linMat G₀ (Set.Ici 0) 0)
    {l₀ l₁ l₃ : ℝ}
    (hG : HasDerivWithinAt C.conjChannel.linMat (unitalGenMat l₀ l₁ l₃) (Set.Ici 0) 0) :
    G₀ = rotMat (-C.θ₂ 0) * unitalGenMat l₀ l₁ l₃ * rotMat (C.θ₂ 0) := by
  have hconj : HasDerivWithinAt C.conjChannel.linMat
      (rotMat (C.θ₂ 0) * G₀ * rotMat (-C.θ₂ 0)) (Set.Ici 0) 0 := by
    rw [show C.conjChannel.linMat = fun t ↦ rotMat (C.θ₂ 0) * C.linMat t * rotMat (-C.θ₂ 0) from
      funext C.conjChannel_linMat]
    exact (hG₀.const_mul (rotMat (C.θ₂ 0))).mul_const (rotMat (-C.θ₂ 0))
  have heq := derivWithin_eq_of_hasDerivWithinAt_matrix hconj hG
  rw [← heq]; simp only [mul_assoc, rotMat_neg_mul, mul_one]
  rw [← mul_assoc (rotMat (-C.θ₂ 0)), rotMat_neg_mul, one_mul]

private lemma commute_homogGenMat_homogMat (C : MarkovianRebitChannel)
    {G₀ : Matrix (Fin 2) (Fin 2) ℝ} {u₀ : EuclideanSpace ℝ (Fin 2)}
    (hH : HasDerivWithinAt C.homogMat (homogGenMat G₀ u₀) (Set.Ici 0) 0)
    {t : ℝ} (ht : 0 ≤ t) : Commute (homogGenMat G₀ u₀) (C.homogMat t) := by
  have hl' : HasDerivWithinAt (fun s ↦ C.homogMat t * C.homogMat s)
      (homogGenMat G₀ u₀ * C.homogMat t) (Set.Ici 0) 0 := by
    refine (hH.mul_const (C.homogMat t)).congr (fun s hs ↦ ?_)
      (by rw [C.homogMat_zero, one_mul, mul_one])
    rw [← C.homogMat_add hs ht, add_comm s t, C.homogMat_add ht hs]
  exact derivWithin_eq_of_hasDerivWithinAt_matrix hl' (hH.const_mul (C.homogMat t))

private lemma hasDerivWithinAt_conj {a ω : ℝ}
    (ha : HasDerivWithinAt (fun t ↦ Real.exp (-a * t)) (-a) (Set.Ici 0) 0) :
    HasDerivWithinAt (fun t ↦ Real.exp (-a * t) • rotMat (ω * t))
      (unitalGenMat (-a) 0 ω) (Set.Ici 0) 0 := by
  have hc : HasDerivWithinAt (fun t : ℝ ↦ Real.cos (ω * t)) 0 (Set.Ici 0) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul ω).cos).hasDerivWithinAt
  have hs : HasDerivWithinAt (fun t : ℝ ↦ Real.sin (ω * t)) ω (Set.Ici 0) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul ω).sin).hasDerivWithinAt
  have hrot : HasDerivWithinAt (fun t : ℝ ↦ rotMat (ω * t)) (ω • sigma3) (Set.Ici 0) 0 := by
    convert (hc.smul_const sigma0).add (hs.smul_const sigma3) using 1
    · funext t; simp [rotMat_def]
    · simp
  convert ha.smul hrot using 1; simp [unitalGenMat_def, sigma0_def, add_comm]

private lemma hasDerivWithinAt_diag_exp (a₁ a₂ : ℝ) :
    HasDerivWithinAt (fun t : ℝ ↦ scaleMat (Real.exp (-a₁ * t)) (Real.exp (-a₂ * t)))
      (unitalGenMat (-(a₁ + a₂) / 2) ((a₂ - a₁) / 2) 0) (Set.Ici 0) 0 := by
  have hd : ∀ a : ℝ, HasDerivWithinAt (fun t ↦ Real.exp (-a * t)) (-a) (Set.Ici 0) 0 :=
    fun a ↦ by simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (-a)).exp).hasDerivWithinAt
  have hsum := ((hd a₁).smul_const (Matrix.of ![![(1 : ℝ), 0], ![0, 0]])).add
    ((hd a₂).smul_const (Matrix.of ![![(0 : ℝ), 0], ![0, 1]]))
  have heq : (fun t : ℝ ↦ scaleMat (Real.exp (-a₁ * t)) (Real.exp (-a₂ * t))) =
      fun t ↦ Real.exp (-a₁ * t) • Matrix.of ![![(1 : ℝ), 0], ![0, 0]] +
        Real.exp (-a₂ * t) • Matrix.of ![![(0 : ℝ), 0], ![0, 1]] := by
    funext t; ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [heq]; convert hsum using 1; ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

end ExpScale

/-! ### Part 2: Unital part of a general Markovian rebit channel -/

namespace MarkovianRebitChannel

/-- The unital part `C.unitalPart` of a Markovian rebit channel, obtained by keeping the rotation
and scaling parameters `(θ₁, λ₁, λ₂, θ₂)` and setting the shift vector `w` to `0`. -/
def unitalPart (C : MarkovianRebitChannel) : MarkovianRebitChannel where
  θ₁ := C.θ₁; lam₁ := C.lam₁; lam₂ := C.lam₂; θ₂ := C.θ₂; w _ := 0
  semigroup t₁ t₂ ht₁ ht₂ v _ := by
    simp only [rebitChannelAction_eq_linear_add_shift, map_zero, add_zero, ← toEuclideanLin_mul,
      ← C.linMat_def, ← C.linMat_add ht₁ ht₂]
  zero_id v _ := by
    simp only [rebitChannelAction_eq_linear_add_shift, map_zero, add_zero, ← C.linMat_def,
      C.linMat_zero]
    apply ext_blochVec <;> simp
  continuousOn_θ₁ := C.continuousOn_θ₁; continuousOn_lam₁ := C.continuousOn_lam₁
  continuousOn_lam₂ := C.continuousOn_lam₂; continuousOn_θ₂ := C.continuousOn_θ₂
  continuousOn_w := continuousOn_const
  preserves_blochDisk t ht := by
    rw [preservesBlochDisk_rebitChannelAction_iff, preservesBlochDisk_iff]
    intro v hv; rw [mem_blochDisk_iff_coords] at hv ⊢
    simp only [affineAction_zero, affineAction_one, PiLp.zero_apply, add_zero]
    have h1 : C.lam₁ t ^ 2 ≤ 1 := by nlinarith [C.lam₁_pos ht, C.lam₁_le_one ht]
    have h2 : C.lam₂ t ^ 2 ≤ 1 := by nlinarith [C.lam₂_pos ht, C.lam₂_le_one ht]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  channel_constraints t ht := by
    rw [satisfiesChannelConstraints_zero_iff (C.lam₁_pos ht).le (C.lam₂_pos ht).le]
    exact ⟨C.lam₁_le_one ht, C.lam₂_le_one ht⟩

@[simp] theorem unitalPart_θ₁ (C : MarkovianRebitChannel) : C.unitalPart.θ₁ = C.θ₁ := by
  rw [unitalPart]
@[simp] theorem unitalPart_lam₁ (C : MarkovianRebitChannel) : C.unitalPart.lam₁ = C.lam₁ := by
  rw [unitalPart]
@[simp] theorem unitalPart_lam₂ (C : MarkovianRebitChannel) : C.unitalPart.lam₂ = C.lam₂ := by
  rw [unitalPart]
@[simp] theorem unitalPart_θ₂ (C : MarkovianRebitChannel) : C.unitalPart.θ₂ = C.θ₂ := by
  rw [unitalPart]
@[simp] theorem unitalPart_w (C : MarkovianRebitChannel) : C.unitalPart.w = fun _ ↦ 0 := by
  rw [unitalPart]

@[simp] theorem unitalPart_linMat (C : MarkovianRebitChannel) (t : ℝ) :
    C.unitalPart.linMat t = C.linMat t := by
  rw [linMat_def, unitalPart_θ₁, unitalPart_lam₁, unitalPart_lam₂, unitalPart_θ₂, linMat_def]

@[simp] theorem unitalPart_shiftVec (C : MarkovianRebitChannel) (t : ℝ) :
    C.unitalPart.shiftVec t = 0 := by rw [shiftVec_def, unitalPart_w, map_zero]

theorem unitalPart_isUnital (C : MarkovianRebitChannel) : C.unitalPart.IsUnital := by
  rw [isUnital_iff]; intro _ _; simp

@[simp] theorem unitalPart_conjChannel_linMat (C : MarkovianRebitChannel) (t : ℝ) :
    C.unitalPart.conjChannel.linMat t = C.conjChannel.linMat t := by
  rw [conjChannel_linMat, conjChannel_linMat, unitalPart_θ₂, unitalPart_linMat]

theorem unitalPart_action_eq_linMat (C : MarkovianRebitChannel) (t : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    C.unitalPart.action t v = (C.linMat t).toEuclideanLin v := by
  rw [action_eq_linMat_add_shiftVec, unitalPart_linMat, unitalPart_shiftVec, add_zero]

theorem action_eq_unitalPart_add_shiftVec (C : MarkovianRebitChannel) (t : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    C.action t v = C.unitalPart.action t v + C.shiftVec t := by
  rw [C.action_eq_linMat_add_shiftVec t v, C.unitalPart_action_eq_linMat t v]

theorem shiftVec_mem_blochDisk (C : MarkovianRebitChannel) {t : ℝ} (ht : 0 ≤ t) :
    C.shiftVec t ∈ blochDisk := by
  rw [shiftVec_def, mem_blochDisk_iff, norm_rotMat_toEuclideanLin, ← mem_blochDisk_iff]
  exact (satisfiesChannelConstraints_iff.mp (C.channel_constraints t ht)).2.2.2.1

/-- Classification of `C.unitalPart` via `proposition_unital_classification` (`theo1.1`). -/
theorem unitalPart_classification (C : MarkovianRebitChannel) :
    ∃ (l₀ l₁ l₃ : ℝ),
      l₀ + l₁ ≤ 0 ∧ l₀ - l₁ ≤ 0 ∧ l₀ ≤ 0 ∧
      (∀ t : ℝ, 0 ≤ t → ∀ v : EuclideanSpace ℝ (Fin 2),
        C.unitalPart.action t v =
          (rotMat (-C.θ₂ 0) * C.conjChannel.linMat t * rotMat (C.θ₂ 0)).toEuclideanLin v) ∧
      ((l₃ ^ 2 - l₁ ^ 2 = 0 ∧ (l₃ = l₁ ∨ l₃ = -l₁) ∧
          ∀ t : ℝ, 0 ≤ t → C.conjChannel.linMat t = unitalZeroMat l₀ l₁ l₃ t) ∨
        (l₃ ^ 2 - l₁ ^ 2 < 0 ∧
          ∀ t : ℝ, 0 ≤ t → C.conjChannel.linMat t = unitalNegMat l₀ l₁ l₃ t) ∨
        (0 < l₃ ^ 2 - l₁ ^ 2 ∧
          ∀ t : ℝ, 0 ≤ t → C.conjChannel.linMat t = unitalPosMat l₀ l₁ l₃ t)) := by
  simpa [unitalPart_θ₂, unitalPart_conjChannel_linMat] using
    proposition_unital_classification C.unitalPart C.unitalPart_isUnital

/-- Symmetric `R(θ) D(Λ₁, Λ₂) R(θ)` representation of `C.unitalPart` via Corollary 2.1. -/
theorem unitalPart_RDR (C : MarkovianRebitChannel) :
    ∃ (l₀ l₁ l₃ : ℝ) (θ Λ₁ Λ₂ : ℝ → ℝ),
      l₀ + l₁ ≤ 0 ∧ l₀ - l₁ ≤ 0 ∧ l₀ ≤ 0 ∧
      HasDerivWithinAt C.conjChannel.linMat (unitalGenMat l₀ l₁ l₃) (Set.Ici 0) 0 ∧
      (∀ t : ℝ, 0 < Λ₁ t ∧ 0 < Λ₂ t) ∧
      (∀ t : ℝ, 0 ≤ t →
        C.conjChannel.linMat t = rotMat (θ t) * scaleMat (Λ₁ t) (Λ₂ t) * rotMat (θ t)) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ v : EuclideanSpace ℝ (Fin 2),
        C.unitalPart.action t v =
          (rotMat (-C.θ₂ 0) * (rotMat (θ t) * scaleMat (Λ₁ t) (Λ₂ t) * rotMat (θ t)) *
            rotMat (C.θ₂ 0)).toEuclideanLin v) := by
  obtain ⟨l₀, l₁, l₃, θ, Λ₁, Λ₂, h1, h2, h0, hderiv, hpos, hlin⟩ := C.exists_conjChannel_linMat_RDR
  refine ⟨l₀, l₁, l₃, θ, Λ₁, Λ₂, h1, h2, h0, hderiv, hpos, hlin, fun t ht v ↦ ?_⟩
  rw [C.unitalPart_action_eq_linMat t v, C.linMat_eq_conjChannel t, hlin t ht]

/-! ### Part 3: Proposition 3 (`coro1.1`) general classification -/

section GeneralClass

open scoped Matrix.Norms.Operator

private lemma shiftVec_eq_zero_of_det_eq_zero (C : MarkovianRebitChannel)
    {l₀ l₁ l₃ : ℝ} (h1 : l₀ + l₁ ≤ 0) (h2 : l₀ - l₁ ≤ 0)
    (hlin : ∀ t : ℝ, 0 ≤ t → C.conjChannel.linMat t = NormedSpace.exp (t • unitalGenMat l₀ l₁ l₃))
    (hdet : (rotMat (-C.θ₂ 0) * unitalGenMat l₀ l₁ l₃ * rotMat (C.θ₂ 0)).det = 0) :
    ∀ t : ℝ, 0 ≤ t → C.shiftVec t = 0 := by
  have hd_u : (l₀ + l₁) * (l₀ - l₁) + l₃ ^ 2 = 0 := by
    simpa [Matrix.det_mul, det_rotMat, det_unitalGenMat] using hdet
  have hprod_nn : 0 ≤ (l₀ + l₁) * (l₀ - l₁) := mul_nonneg_of_nonpos_of_nonpos h1 h2
  have hl₃ : l₃ = 0 := by nlinarith [sq_nonneg l₃]
  have hzero_eig : l₀ + l₁ = 0 ∨ l₀ - l₁ = 0 := mul_eq_zero.mp (by nlinarith)
  subst hl₃
  intro t ht
  have hM : rotMat (C.conjChannel.θ₁ t) * scaleMat (C.lam₁ t) (C.lam₂ t) *
      rotMat (C.conjChannel.θ₂ t) =
      scaleMat (Real.exp ((l₀ + l₁) * t)) (Real.exp ((l₀ - l₁) * t)) := by
    rw [← C.conjChannel_lam₁, ← C.conjChannel_lam₂, ← linMat_def]
    exact (hlin t ht).trans (exp_smul_unitalGenMat_l3_zero l₀ l₁ t)
  have hlam_eq := singular_values_eq_of_rotMat_scaleMat_eq (C.lam₁_pos ht) (C.lam₂_pos ht)
    (Real.exp_pos _) (Real.exp_pos _) hM
  have hmax : max (C.lam₁ t) (C.lam₂ t) = 1 := by
    rcases hzero_eig with hsum | hdif <;> rcases hlam_eq with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · rw [show C.lam₁ t = 1 by simpa [hsum] using hl, max_eq_left (C.lam₂_le_one ht)]
    · rw [show C.lam₂ t = 1 by simpa [hsum] using hr, max_eq_right (C.lam₁_le_one ht)]
    · rw [show C.lam₂ t = 1 by simpa [hdif] using hr, max_eq_right (C.lam₁_le_one ht)]
    · rw [show C.lam₁ t = 1 by simpa [hdif] using hl, max_eq_left (C.lam₂_le_one ht)]
  rw [shiftVec_def, (satisfiesChannelConstraints_iff.mp (C.channel_constraints t ht)).2.2.2.2 hmax,
    map_zero]

/-- **Proposition 3 (`coro1.1`)**: General classification of an arbitrary (possibly non-unital)
Markovian rebit channel `C` in terms of its unital part `C.unitalPart` and shift `C.shiftVec`,
together with the `G₀`-intertwining identity and invertible/singular shift formulas. -/
theorem proposition_general_classification (C : MarkovianRebitChannel) :
    ∃ (l₀ l₁ l₃ : ℝ) (θ Λ₁ Λ₂ : ℝ → ℝ)
      (G₀ : Matrix (Fin 2) (Fin 2) ℝ) (u₀ : EuclideanSpace ℝ (Fin 2)),
      C.unitalPart.IsUnital ∧
      l₀ + l₁ ≤ 0 ∧ l₀ - l₁ ≤ 0 ∧ l₀ ≤ 0 ∧
      G₀ = rotMat (-C.θ₂ 0) * unitalGenMat l₀ l₁ l₃ * rotMat (C.θ₂ 0) ∧
      HasDerivWithinAt C.linMat G₀ (Set.Ici 0) 0 ∧
      HasDerivWithinAt C.shiftVec u₀ (Set.Ici 0) 0 ∧
      (∀ t : ℝ, 0 ≤ t → C.homogMat t = NormedSpace.exp (t • homogGenMat G₀ u₀)) ∧
      (∀ t : ℝ, 0 < Λ₁ t ∧ 0 < Λ₂ t) ∧
      (∀ t : ℝ, 0 ≤ t →
        C.conjChannel.linMat t = rotMat (θ t) * scaleMat (Λ₁ t) (Λ₂ t) * rotMat (θ t)) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ v : EuclideanSpace ℝ (Fin 2),
        C.unitalPart.action t v =
          (rotMat (-C.θ₂ 0) * (rotMat (θ t) * scaleMat (Λ₁ t) (Λ₂ t) * rotMat (θ t)) *
            rotMat (C.θ₂ 0)).toEuclideanLin v) ∧
      ((l₃ ^ 2 - l₁ ^ 2 = 0 ∧ (l₃ = l₁ ∨ l₃ = -l₁) ∧
          ∀ t : ℝ, 0 ≤ t → C.conjChannel.linMat t = unitalZeroMat l₀ l₁ l₃ t) ∨
        (l₃ ^ 2 - l₁ ^ 2 < 0 ∧
          ∀ t : ℝ, 0 ≤ t → C.conjChannel.linMat t = unitalNegMat l₀ l₁ l₃ t) ∨
        (0 < l₃ ^ 2 - l₁ ^ 2 ∧
          ∀ t : ℝ, 0 ≤ t → C.conjChannel.linMat t = unitalPosMat l₀ l₁ l₃ t)) ∧
      C.shiftVec 0 = 0 ∧
      (∀ t : ℝ, 0 ≤ t → C.shiftVec t ∈ blochDisk) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ v : EuclideanSpace ℝ (Fin 2),
        C.action t v = C.unitalPart.action t v + C.shiftVec t) ∧
      (∀ t : ℝ, 0 ≤ t → G₀.toEuclideanLin (C.shiftVec t) = C.unitalPart.action t u₀ - u₀) ∧
      (G₀.det ≠ 0 → ∀ t : ℝ, 0 ≤ t →
        C.shiftVec t = (G₀⁻¹).toEuclideanLin (C.unitalPart.action t u₀ - u₀)) ∧
      (G₀.det = 0 → ∀ t : ℝ, 0 ≤ t → C.shiftVec t = 0) := by
  obtain ⟨l₀, l₁, l₃, _, hG_conj, _, _, h1, h2, h0, hlin_conj, _⟩ := C.exists_unitalGenMat
  obtain ⟨θ, Λ₁, Λ₂, hpos, hexp_rdr, _⟩ := corollary_unital_RDR l₀ l₁ l₃
  obtain ⟨G₀, u₀, hH_deriv, hG₀_deriv, hu₀_deriv, hH_exp, _⟩ := C.exists_generator
  have hG₀_eq := generator_eq_conj_unitalGenMat C hG₀_deriv hG_conj
  have hcomm_inter : ∀ t : ℝ, 0 ≤ t →
      G₀.toEuclideanLin (C.shiftVec t) = C.unitalPart.action t u₀ - u₀ := fun t ht ↦ by
    have hcomm := commute_homogGenMat_homogMat C hH_deriv ht
    have h10 := congr_fun₂ hcomm 1 0; have h20 := congr_fun₂ hcomm 2 0
    simp only [Matrix.mul_apply, Fin.sum_univ_three, homogGenMat_def, homogMat_def,
      homogAffineMat_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, mul_zero, mul_one, zero_add] at h10 h20
    rw [C.unitalPart_action_eq_linMat t u₀]
    apply ext_blochVec <;> simp only [PiLp.sub_apply, toEuclideanLin_apply_zero,
      toEuclideanLin_apply_one] <;> linarith
  refine ⟨l₀, l₁, l₃, θ, Λ₁, Λ₂, G₀, u₀, C.unitalPart_isUnital, h1, h2, h0, hG₀_eq,
    hG₀_deriv, hu₀_deriv, hH_exp, hpos, fun t ht ↦ (hlin_conj t ht).trans (hexp_rdr t),
    fun t ht v ↦ ?_, ?_, C.shiftVec_zero, fun t ht ↦ C.shiftVec_mem_blochDisk ht,
    fun t _ v ↦ C.action_eq_unitalPart_add_shiftVec t v, hcomm_inter, fun hdet t ht ↦ ?_,
    fun hdet ↦ C.shiftVec_eq_zero_of_det_eq_zero h1 h2 hlin_conj (hG₀_eq ▸ hdet)⟩
  · rw [C.unitalPart_action_eq_linMat t v, C.linMat_eq_conjChannel t,
      (hlin_conj t ht).trans (hexp_rdr t)]
  · rcases lt_trichotomy (l₃ ^ 2 - l₁ ^ 2) 0 with hneg | hzero | hposq
    · exact Or.inr (Or.inl ⟨hneg, fun t ht ↦
        (hlin_conj t ht).trans (exp_unitalGenMat_of_q_neg hneg t)⟩)
    · exact Or.inl ⟨hzero, sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith), fun t ht ↦
        (hlin_conj t ht).trans (exp_unitalGenMat_of_q_eq_zero hzero t)⟩
    · exact Or.inr (Or.inr ⟨hposq, fun t ht ↦
        (hlin_conj t ht).trans (exp_unitalGenMat_of_q_pos hposq t)⟩)
  · rw [← hcomm_inter t ht, ← toEuclideanLin_mul,
      Matrix.nonsing_inv_mul G₀ (isUnit_iff_ne_zero.mpr hdet)]
    apply ext_blochVec <;> simp

end GeneralClass

end MarkovianRebitChannel

/-! ### Part 4: Shift reparameterization and literal-angle counterexample -/

/-- Reparameterization of `C.shiftVec` into the symmetric `R(θ(t)) D̃(t) R(θ(t))` frame, matching
`C(t) v = R₂(0)⁻¹ R(t) (D̃(t) (R(t) R₂(0) v) + w'(t))` with `w'(t) ∈ blochDisk`. -/
theorem coro1_1_shift_reparam (C : MarkovianRebitChannel) {θ Λ₁ Λ₂ : ℝ → ℝ}
    (hRDR : ∀ t : ℝ, 0 ≤ t →
      C.conjChannel.linMat t = rotMat (θ t) * scaleMat (Λ₁ t) (Λ₂ t) * rotMat (θ t)) :
    let w' : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ (rotMat (-(θ t)) * rotMat (C.θ₂ 0)).toEuclideanLin (C.shiftVec t)
    w' 0 = 0 ∧
    (∀ t : ℝ, 0 ≤ t → w' t ∈ blochDisk) ∧
    (∀ t : ℝ, (rotMat (-C.θ₂ 0) * rotMat (θ t)).toEuclideanLin (w' t) = C.shiftVec t) ∧
    (∀ t : ℝ, 0 ≤ t →
      C.linMat t =
        rotMat (-C.θ₂ 0) * rotMat (θ t) * scaleMat (Λ₁ t) (Λ₂ t) *
          rotMat (θ t) * rotMat (C.θ₂ 0)) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ v : EuclideanSpace ℝ (Fin 2),
      C.action t v =
        (rotMat (-C.θ₂ 0) * rotMat (θ t)).toEuclideanLin
          ((scaleMat (Λ₁ t) (Λ₂ t)).toEuclideanLin
            ((rotMat (θ t) * rotMat (C.θ₂ 0)).toEuclideanLin v) + w' t)) := by
  intro w'
  have hshift : ∀ t : ℝ,
      (rotMat (-C.θ₂ 0) * rotMat (θ t)).toEuclideanLin (w' t) = C.shiftVec t := fun t ↦ by
    dsimp [w']; rw [toEuclideanLin_mul, toEuclideanLin_mul]
    rw [toEuclideanLin_rotMat_neg, rotMat_neg_toEuclideanLin]
  have hlin : ∀ t : ℝ, 0 ≤ t →
      C.linMat t = rotMat (-C.θ₂ 0) * rotMat (θ t) * scaleMat (Λ₁ t) (Λ₂ t) *
        rotMat (θ t) * rotMat (C.θ₂ 0) := fun t ht ↦ by
    rw [C.linMat_eq_conjChannel t, hRDR t ht]; simp only [mul_assoc]
  refine ⟨by simp [w'], fun t ht ↦ ?_, hshift, hlin, fun t ht v ↦ ?_⟩
  · dsimp [w']
    rw [mem_blochDisk_iff, toEuclideanLin_mul, norm_rotMat_toEuclideanLin,
      norm_rotMat_toEuclideanLin, ← mem_blochDisk_iff]
    exact C.shiftVec_mem_blochDisk ht
  · rw [C.action_eq_linMat_add_shiftVec t v, hlin t ht, ← hshift t, map_add,
      ← toEuclideanLin_mul, ← toEuclideanLin_mul, ← toEuclideanLin_mul]
    simp only [mul_assoc]

/-- Counterexample showing that the literal SVD-angle formulas `R₁(t) = R₂(0)⁻¹ R(t)` and
`R₂(t) = R(t) R₂(0)` in Proposition 3 (`coro1.1`) fail when `l₁ = 0, q > 0`: the smooth unital
channel `λ₁(t) = λ₂(t) = e^{-t}`, `θ₁(t) = t`, `θ₂(t) = 0`, `w = 0` has `l₀ = -1, l₁ = 0,
l₃ = 1, q = 1 > 0`, yet at `t = π / 2` both literal matrix identities fail. -/
theorem exists_coro1_1_literal_R_counterexample :
    ∃ (C : MarkovianRebitChannel) (l₀ l₁ l₃ t : ℝ),
      0 < t ∧ l₁ = 0 ∧ l₃ = 1 ∧ 0 < l₃ ^ 2 - l₁ ^ 2 ∧
      ContDiff ℝ ⊤ C.θ₁ ∧ ContDiff ℝ ⊤ C.θ₂ ∧
      ContDiff ℝ ⊤ C.lam₁ ∧ ContDiff ℝ ⊤ C.lam₂ ∧ ContDiff ℝ ⊤ C.w ∧
      HasDerivWithinAt C.conjChannel.linMat (unitalGenMat l₀ l₁ l₃) (Set.Ici 0) 0 ∧
      (∀ s : ℝ, 0 ≤ s →
        C.conjChannel.linMat s =
          rotMat (l₃ * s / 2) * scaleMat (Real.exp (l₀ * s)) (Real.exp (l₀ * s)) *
            rotMat (l₃ * s / 2)) ∧
      rotMat (C.θ₁ t) ≠ rotMat (-C.θ₂ 0) * rotMat (1 * t / 2) ∧
      rotMat (C.θ₂ t) ≠ rotMat (1 * t / 2) * rotMat (C.θ₂ 0) := by
  let C : MarkovianRebitChannel :=
    { θ₁ := fun t ↦ t, lam₁ := fun t ↦ Real.exp (-t), lam₂ := fun t ↦ Real.exp (-t),
      θ₂ := fun _ ↦ 0, w := fun _ ↦ 0,
      semigroup := fun t₁ t₂ _ _ v _ ↦ by
        simp only [rebitChannelAction_eq_linear_add_shift, map_zero, add_zero, rotMat_zero,
          mul_one, ← toEuclideanLin_mul]
        congr 1
        have hsc : ∀ s : ℝ, rotMat s * scaleMat (Real.exp (-s)) (Real.exp (-s)) =
            Real.exp (-s) • rotMat s := fun s ↦ by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
        rw [hsc, hsc, hsc, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Real.exp_add,
          ← rotMat_add, neg_add]
      zero_id := fun v _ ↦ by simp [rebitChannelAction_eq_linear_add_shift]
      continuousOn_θ₁ := continuous_id.continuousOn
      continuousOn_lam₁ := (Real.continuous_exp.comp continuous_neg).continuousOn
      continuousOn_lam₂ := (Real.continuous_exp.comp continuous_neg).continuousOn
      continuousOn_θ₂ := continuousOn_const, continuousOn_w := continuousOn_const
      preserves_blochDisk := fun t ht ↦ by
        rw [preservesBlochDisk_rebitChannelAction_iff, preservesBlochDisk_iff]
        intro v hv; rw [mem_blochDisk_iff_coords] at hv ⊢
        simp only [affineAction_zero, affineAction_one, PiLp.zero_apply, add_zero]
        have hl : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have he : Real.exp (-t) ^ 2 ≤ 1 := by nlinarith [Real.exp_pos (-t)]
        nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      channel_constraints := fun t ht ↦ by
        rw [satisfiesChannelConstraints_zero_iff (Real.exp_pos _).le (Real.exp_pos _).le]
        have hl : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        exact ⟨hl, hl⟩ }
  have hlin_eq : ∀ s : ℝ, C.conjChannel.linMat s = Real.exp (-1 * s) • rotMat (1 * s) := fun s ↦ by
    rw [MarkovianRebitChannel.linMat_def, C.conjChannel_θ₁, C.conjChannel_θ₂,
      C.conjChannel_lam₁, C.conjChannel_lam₂]
    ext i j; fin_cases i <;> fin_cases j <;> · simp [C, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hderiv : HasDerivWithinAt C.conjChannel.linMat (unitalGenMat (-1) 0 1) (Set.Ici 0) 0 := by
    rw [show C.conjChannel.linMat = fun s ↦ Real.exp (-1 * s) • rotMat (1 * s) from funext hlin_eq]
    have ha : HasDerivWithinAt (fun s : ℝ ↦ Real.exp (-(1 : ℝ) * s)) (-1) (Set.Ici 0) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (-1 : ℝ)).exp).hasDerivWithinAt
    exact hasDerivWithinAt_conj (ω := 1) ha
  refine ⟨C, -1, 0, 1, Real.pi / 2, by positivity, rfl, rfl, by norm_num,
    contDiff_id, contDiff_const, Real.contDiff_exp.comp contDiff_neg,
    Real.contDiff_exp.comp contDiff_neg, contDiff_const, hderiv, fun s _ ↦ ?_, ?_, ?_⟩
  · have hsc : Real.exp (-1 * s) • rotMat (1 * s) =
        scaleMat (Real.exp (-1 * s)) (Real.exp (-1 * s)) * rotMat (1 * s) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hlin_eq s, hsc, ← unitalPosMat_of_l1_eq_zero (l₀ := -1) (l₃ := 1) one_ne_zero s,
      unitalPosMat_of_l1_eq_zero_RDR one_ne_zero s]
  · intro heq; have h00 := congr_fun₂ heq 0 0
    simp only [C, neg_zero, rotMat_zero, one_mul, rotMat_zero_zero, Real.cos_pi_div_two,
      show Real.pi / 2 / 2 = Real.pi / 4 by ring] at h00
    linarith [Real.cos_pos_of_mem_Ioo (x := Real.pi / 4)
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]
  · intro heq; have h10 := congr_fun₂ heq 1 0
    simp only [C, rotMat_zero, mul_one, one_mul, rotMat_one_zero, Real.sin_zero,
      show Real.pi / 2 / 2 = Real.pi / 4 by ring] at h10
    linarith [Real.sin_pos_of_pos_of_lt_pi (x := Real.pi / 4)
      (by positivity) (by linarith [Real.pi_pos])]

/-! ### Part 5: Remark 3 characterization of Markovian affine components -/

section Remark3

open MarkovianRebitChannel
open scoped Matrix.Norms.Operator

/-- **Remark 3 (necessity)**: If `C` has a Markovian affine component and `unitalGenMat l₀ l₁ l₃`
is the infinitesimal generator of `C.conjChannel.linMat`, then with `q := l₃ ^ 2 - l₁ ^ 2` we have
`(q = 0 ∧ l₁ = 0) ∨ (q < 0 ∧ l₃ = 0) ∨ (q > 0 ∧ l₁ = 0)`. -/
theorem hasMarkovianAffineComponent_imp_unitalGen_trichotomy (C : MarkovianRebitChannel)
    (h : C.HasMarkovianAffineComponent) {l₀ l₁ l₃ : ℝ}
    (hG : HasDerivWithinAt C.conjChannel.linMat (unitalGenMat l₀ l₁ l₃) (Set.Ici 0) 0) :
    let q := l₃ ^ 2 - l₁ ^ 2
    (q = 0 ∧ l₁ = 0) ∨ (q < 0 ∧ l₃ = 0) ∨ (q > 0 ∧ l₁ = 0) := by
  rcases C.classification_of_hasMarkovianAffineComponent h with
    ⟨_, a, ω, _, _, _, _, hlin⟩ | ⟨a₁, a₂, _, _, _, _, _, _, _, _, hlin⟩
  · have hconj : ∀ t : ℝ, 0 ≤ t →
        C.conjChannel.linMat t = Real.exp (-a * t) • rotMat (ω * t) := fun t ht ↦ by
      rw [C.conjChannel_linMat t, (hlin t ht).1]
      have hsc : scaleMat (Real.exp (-a * t)) (Real.exp (-a * t)) =
          Real.exp (-a * t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [hsc, Matrix.smul_mul, one_mul, Matrix.mul_smul, Matrix.smul_mul,
        ← rotMat_add, ← rotMat_add, add_comm (C.θ₂ 0), add_assoc, add_neg_cancel, add_zero]
    have ha_d : HasDerivWithinAt (fun t : ℝ ↦ Real.exp (-a * t)) (-a) (Set.Ici 0) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (-a)).exp).hasDerivWithinAt
    obtain ⟨_, hl₁, hl₃⟩ := eq_of_unitalGenMat_eq <| derivWithin_eq_of_hasDerivWithinAt_matrix hG
      ((hasDerivWithinAt_conj ha_d).congr hconj (hconj 0 le_rfl))
    subst hl₁; subst hl₃
    rcases eq_or_ne l₃ 0 with rfl | hl
    · left; norm_num
    · right; right; exact ⟨by simpa using sq_pos_iff.mpr hl, rfl⟩
  · have hconj : ∀ t : ℝ, 0 ≤ t →
        C.conjChannel.linMat t = scaleMat (Real.exp (-a₁ * t)) (Real.exp (-a₂ * t)) := fun t ht ↦ by
      rw [C.conjChannel_linMat t, (hlin t ht).2.2.2.2.1, (hlin t ht).1, (hlin t ht).2.1]
      simp only [Matrix.mul_assoc]; rw [← mul_assoc (rotMat (C.θ₂ 0)), rotMat_mul_neg, one_mul,
        mul_one]
    have hl₃ : l₃ = 0 := (eq_of_unitalGenMat_eq <| derivWithin_eq_of_hasDerivWithinAt_matrix
      ((hasDerivWithinAt_diag_exp a₁ a₂).congr hconj (hconj 0 le_rfl)) hG).2.2.symm
    subst hl₃
    rcases eq_or_ne l₁ 0 with rfl | hl₁
    · left; norm_num
    · right; left; exact ⟨by nlinarith [sq_pos_iff.mpr hl₁], rfl⟩

/-- **Remark 3 (sufficiency)**: If `unitalGenMat l₀ l₁ l₃` generates `C.conjChannel.linMat` and
either `(l₃ = 0 ∧ l₁ ≠ 0)` (i.e. `q < 0 ∧ l₃ = 0`, even in the non-unital case) or
`(l₁ = 0 ∧ C.IsUnital)`, then `C.HasMarkovianAffineComponent`. -/
theorem hasMarkovianAffineComponent_of_unitalGen_cond (C : MarkovianRebitChannel) {l₀ l₁ l₃ : ℝ}
    (hG : HasDerivWithinAt C.conjChannel.linMat (unitalGenMat l₀ l₁ l₃) (Set.Ici 0) 0)
    (hcond : (l₃ = 0 ∧ l₁ ≠ 0) ∨ (l₁ = 0 ∧ C.IsUnital)) :
    C.HasMarkovianAffineComponent := by
  obtain ⟨l₀', l₁', l₃', _, hG', _, hlam_d', _, _, _, hlin', _⟩ := C.exists_unitalGenMat
  obtain ⟨rfl, rfl, rfl⟩ :=
    eq_of_unitalGenMat_eq <| derivWithin_eq_of_hasDerivWithinAt_matrix hG hG'
  rcases hcond with ⟨rfl, hl₁⟩ | ⟨rfl, hU⟩
  · let μ₁ : ℝ → ℝ := fun t ↦ Real.exp ((l₀ + l₁) * t)
    let μ₂ : ℝ → ℝ := fun t ↦ Real.exp ((l₀ - l₁) * t)
    have hM : ∀ t : ℝ, 0 ≤ t → C.conjChannel.linMat t = scaleMat (μ₁ t) (μ₂ t) := fun t ht ↦
      (hlin' t ht).trans (exp_smul_unitalGenMat_l3_zero l₀ l₁ t)
    have hpair : ∀ t : ℝ, 0 ≤ t →
        (C.lam₁ t = μ₁ t ∧ C.lam₂ t = μ₂ t) ∨ (C.lam₁ t = μ₂ t ∧ C.lam₂ t = μ₁ t) := fun t ht ↦ by
      have hM_rot : rotMat (C.conjChannel.θ₁ t) * scaleMat (C.lam₁ t) (C.lam₂ t) *
          rotMat (C.conjChannel.θ₂ t) = scaleMat (μ₁ t) (μ₂ t) := by
        rw [← C.conjChannel_lam₁, ← C.conjChannel_lam₂, ← C.conjChannel.linMat_def t, hM t ht]
      exact singular_values_eq_of_rotMat_scaleMat_eq (C.lam₁_pos ht) (C.lam₂_pos ht)
        (Real.exp_pos _) (Real.exp_pos _) hM_rot
    have hμ_ne : ∀ {t : ℝ}, 0 < t → μ₁ t ≠ μ₂ t := fun {t} ht heq ↦ by
      have h0 : 2 * l₁ * t = 0 := by linarith [Real.exp_injective heq]
      exact (mul_eq_zero.mp h0).elim (fun h ↦ hl₁ (by linarith)) ht.ne'
    have hlam_eq : ∀ t : ℝ, 0 ≤ t → C.lam₁ t = μ₁ t ∧ C.lam₂ t = μ₂ t := by
      intro t ht; rcases eq_or_lt_of_le ht with rfl | ht_pos
      · simp [μ₁, μ₂]
      · by_contra hbad
        have hswap := (hpair t ht).resolve_left hbad
        have hslope : Filter.Tendsto (fun s : ℝ ↦ s⁻¹ * (C.lam₁ s - C.lam₂ s) * l₁)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * l₁ ^ 2)) := by
          rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope] at hlam_d'
          simpa [slope_def_field, div_eq_inv_mul, mul_assoc, sq] using
            (hlam_d'.mono_left (nhdsWithin_mono 0 fun x hx ↦ ⟨hx, ne_of_gt hx⟩)).mul_const l₁
        have hev : ∀ᶠ s in nhdsWithin 0 (Set.Ioi 0), 0 < s⁻¹ * (C.lam₁ s - C.lam₂ s) * l₁ :=
          hslope (Ioi_mem_nhds (by positivity))
        obtain ⟨s, hs1, hs2⟩ := (hev.and (Ioo_mem_nhdsGT ht_pos)).exists
        have hs_pos : 0 < (C.lam₁ s - C.lam₂ s) * l₁ := by
          have := mul_lt_mul_of_pos_left hs1 hs2.1
          rwa [mul_zero, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hs2.1.ne', one_mul] at this
        have ht_neg : (C.lam₁ t - C.lam₂ t) * l₁ < 0 := by
          rw [hswap.1, hswap.2]
          rcases lt_or_gt_of_ne hl₁ with hl | hl
          · exact mul_neg_of_pos_of_neg (sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith))) hl
          · exact mul_neg_of_neg_of_pos (sub_neg.mpr (Real.exp_lt_exp.mpr (by nlinarith))) hl
        obtain ⟨u, hu_mem, hu0⟩ := intermediate_value_Icc' hs2.2.le
          (((C.continuousOn_lam₁.sub C.continuousOn_lam₂).mul continuousOn_const).mono
            fun u hu ↦ le_trans hs2.1.le hu.1) ⟨ht_neg.le, hs_pos.le⟩
        have hu_pos : 0 < u := lt_of_lt_of_le hs2.1 hu_mem.1
        have heq_lam : C.lam₁ u = C.lam₂ u :=
          sub_eq_zero.mp ((mul_eq_zero.mp hu0).resolve_right hl₁)
        rcases hpair u hu_pos.le with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hμ_ne hu_pos (by linarith)
    have hsin_pair : ∀ t : ℝ, 0 ≤ t →
        Real.sin (C.conjChannel.θ₁ t - C.conjChannel.θ₂ t) = 0 ∧
          Real.sin (C.conjChannel.θ₁ t + C.conjChannel.θ₂ t) = 0 := fun t ht ↦ by
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · simp
      · have hexp := rotMat_mul_scaleMat_mul_rotMat_eq_pauli (C.conjChannel.θ₁ t)
          (C.lam₁ t) (C.lam₂ t) (C.conjChannel.θ₂ t)
        rw [← C.conjChannel_lam₁, ← C.conjChannel_lam₂, ← C.conjChannel.linMat_def t, hM t ht,
          scaleMat_eq_pauli] at hexp
        have h01 := congr_fun₂ hexp 0 1; have h10 := congr_fun₂ hexp 1 0
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, sigma0_zero_one,
          sigma1_zero_one, sigma2_zero_one, sigma3_zero_one, sigma0_one_zero, sigma1_one_zero,
          sigma2_one_zero, sigma3_one_zero, conjChannel_lam₁, conjChannel_lam₂, mul_one, mul_zero,
          mul_neg, add_zero, zero_add] at h01 h10
        set δ := C.conjChannel.θ₁ t - C.conjChannel.θ₂ t
        set σ := C.conjChannel.θ₁ t + C.conjChannel.θ₂ t
        have hne_diff : (C.lam₁ t - C.lam₂ t) / 2 ≠ 0 := fun h ↦ by
          rw [(hlam_eq t ht).1, (hlam_eq t ht).2] at h; exact hμ_ne ht_pos (by linarith)
        exact ⟨(mul_eq_zero.mp (by linarith :
              (C.lam₁ t - C.lam₂ t) / 2 * Real.sin δ = 0)).resolve_left hne_diff,
          (mul_eq_zero.mp (by linarith :
              (C.lam₁ t + C.lam₂ t) / 2 * Real.sin σ = 0)).resolve_left
            (by linarith [C.lam₁_pos ht, C.lam₂_pos ht])⟩
    have hθ_diff := eq_zero_of_continuousOn_sin_eq_zero
      (C.conjChannel.continuousOn_θ₁.sub C.conjChannel.continuousOn_θ₂)
      (by simp) fun t ht ↦ (hsin_pair t ht).1
    have hθ_sum := eq_zero_of_continuousOn_sin_eq_zero
      (C.conjChannel.continuousOn_θ₁.add C.conjChannel.continuousOn_θ₂)
      (by simp) fun t ht ↦ (hsin_pair t ht).2
    have hθ₁_eq : ∀ t : ℝ, 0 ≤ t → C.θ₁ t = C.θ₁ 0 := fun t ht ↦ by
      have hd := hθ_diff t ht; have hs := hθ_sum t ht
      simp only [Pi.sub_apply, Pi.add_apply, conjChannel_θ₁, conjChannel_θ₂] at hd hs; linarith
    have hw_add : ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t →
        C.w (s + t) = C.w s + (scaleMat (C.lam₁ s) (C.lam₂ s)).toEuclideanLin (C.w t) := by
      intro s t hs ht
      have hsh := C.shiftVec_add hs ht
      rw [shiftVec_def, shiftVec_def, shiftVec_def, hθ₁_eq (s + t) (add_nonneg hs ht),
        hθ₁_eq s hs, hθ₁_eq t ht, C.rotMat_θ₁_zero, C.linMat_eq_conjChannel s, hM s hs,
        ← (hlam_eq s hs).1, ← (hlam_eq s hs).2, toEuclideanLin_mul, toEuclideanLin_mul,
        toEuclideanLin_rotMat_neg, ← map_add] at hsh
      have hw := congrArg (rotMat (C.θ₂ 0)).toEuclideanLin hsh
      rwa [toEuclideanLin_rotMat_neg, toEuclideanLin_rotMat_neg] at hw
    rw [hasMarkovianAffineComponent_iff]; intro t₁ t₂ ht₁ ht₂ v _
    have ha := hlam_eq _ (add_nonneg ht₁ ht₂); have h1 := hlam_eq _ ht₁; have h2 := hlam_eq _ ht₂
    simp only [affinePart_apply, affineAction_def, map_add, ← toEuclideanLin_mul, scaleMat_mul,
      hw_add ht₁ ht₂, ha.1, ha.2, h1.1, h1.2, h2.1, h2.2, μ₁, μ₂, ← Real.exp_add,
      show (l₀ + l₁) * (t₁ + t₂) = (l₀ + l₁) * t₁ + (l₀ + l₁) * t₂ by ring,
      show (l₀ - l₁) * (t₁ + t₂) = (l₀ - l₁) * t₁ + (l₀ - l₁) * t₂ by ring]
    abel
  · have hM : ∀ t : ℝ, 0 ≤ t → C.conjChannel.linMat t =
        scaleMat (Real.exp (l₀ * t)) (Real.exp (l₀ * t)) * rotMat (l₃ * t) := fun t ht ↦ by
      by_cases hl₃ : l₃ = 0
      · subst hl₃; rw [hlin' t ht, exp_unitalGenMat_of_q_eq_zero (by norm_num),
          unitalZeroMat_of_l1_eq_zero (by norm_num) rfl, zero_mul, rotMat_zero, mul_one]
      · rw [hlin' t ht, exp_unitalGenMat_of_q_pos (by simpa using sq_pos_iff.mpr hl₃),
          unitalPosMat_of_l1_eq_zero hl₃]
    have hlam_eq : ∀ t : ℝ, 0 ≤ t →
        C.lam₁ t = Real.exp (l₀ * t) ∧ C.lam₂ t = Real.exp (l₀ * t) := fun t ht ↦ by
      have hheq : rotMat (C.conjChannel.θ₁ t) * scaleMat (C.lam₁ t) (C.lam₂ t) *
          rotMat (C.conjChannel.θ₂ t - l₃ * t) =
          scaleMat (Real.exp (l₀ * t)) (Real.exp (l₀ * t)) := by
        rw [rotMat_sub, ← mul_assoc, ← C.conjChannel_lam₁, ← C.conjChannel_lam₂,
          ← C.conjChannel.linMat_def t, hM t ht, mul_assoc, rotMat_mul_neg, mul_one]
      rcases singular_values_eq_of_rotMat_scaleMat_eq (C.lam₁_pos ht) (C.lam₂_pos ht)
          (Real.exp_pos _) (Real.exp_pos _) hheq with h | h <;> exact h
    have hU' := (isUnital_iff C).mp hU
    rw [hasMarkovianAffineComponent_iff]; intro t₁ t₂ ht₁ ht₂ v _
    have ha := hlam_eq _ (add_nonneg ht₁ ht₂); have h1 := hlam_eq _ ht₁; have h2 := hlam_eq _ ht₂
    simp only [affinePart_apply, affineAction_def, hU' (t₁ + t₂) (add_nonneg ht₁ ht₂),
      hU' t₁ ht₁, hU' t₂ ht₂, ha.1, ha.2, h1.1, h1.2, h2.1, h2.2, add_zero, ← toEuclideanLin_mul,
      scaleMat_mul, ← Real.exp_add, mul_add]

/-- **Remark 3 (unital equivalence)**: A unital Markovian rebit channel has a Markovian affine
component if and only if `(q = 0 ∧ l₁ = 0) ∨ (q < 0 ∧ l₃ = 0) ∨ (q > 0 ∧ l₁ = 0)`. -/
theorem hasMarkovianAffineComponent_iff_unitalGen_trichotomy_of_isUnital
    (C : MarkovianRebitChannel) (hU : C.IsUnital) {l₀ l₁ l₃ : ℝ}
    (hG : HasDerivWithinAt C.conjChannel.linMat (unitalGenMat l₀ l₁ l₃) (Set.Ici 0) 0) :
    let q := l₃ ^ 2 - l₁ ^ 2
    C.HasMarkovianAffineComponent ↔
      (q = 0 ∧ l₁ = 0) ∨ (q < 0 ∧ l₃ = 0) ∨ (q > 0 ∧ l₁ = 0) := by
  intro q
  refine ⟨fun h ↦ hasMarkovianAffineComponent_imp_unitalGen_trichotomy C h hG, fun h ↦ ?_⟩
  apply hasMarkovianAffineComponent_of_unitalGen_cond C hG
  rcases h with ⟨_, rfl⟩ | ⟨hq, rfl⟩ | ⟨_, rfl⟩ <;>
    [exact Or.inr ⟨rfl, hU⟩; exact Or.inl ⟨rfl, fun hl₁ ↦ by subst hl₁; norm_num at hq⟩;
      exact Or.inr ⟨rfl, hU⟩]

end Remark3

end Papers.arxiv_2606_08117

end
