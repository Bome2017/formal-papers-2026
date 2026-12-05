module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Sharma, "Switching Hamiltonian Monte
   Carlo for sampling from mixture distributions", arXiv:2606.13234 (v1),
   https://arxiv.org/abs/2606.13234v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_13234.Defs
public import Papers.arxiv_2606_13234.OrderStats
public import Papers.arxiv_2606_13234.Integrators
public import Papers.arxiv_2606_13234.QuantIFT

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Calculus.Gradient

/-!
# Minorization Maps, Affine Decomposition, Sensitivity, and QIFT Ball

This module formalizes Claims 1 and 2, trajectory compactness, discrete Gronwall sensitivity,
Jacobian determinant bounds, and the quantitative inverse function theorem preimage ball from the
proof of Lemma `lemma_uniform_minor_sebes` (`main.tex`) for
iterated `[EBE]` chains with an arbitrary switching potential sequence `U_seq`.

## Main declarations

* `Papers.arxiv_2606_13234.eHalfStep`, `Papers.arxiv_2606_13234.ebeIter`,
  `Papers.arxiv_2606_13234.phiMap`, `Papers.arxiv_2606_13234.phiZeroMap`: `[EBE]` chain maps.
* `Papers.arxiv_2606_13234.phiZeroMap_eq_mZero_add_jZero`,
  `Papers.arxiv_2606_13234.norm_jZeroEquiv_symm_le`,
  `Papers.arxiv_2606_13234.uniform_zZero_bound`: Claim 1 affine decomposition and `Z₀` bound.
* `Papers.arxiv_2606_13234.norm_ebeIter_sub_zero_le`,
  `Papers.arxiv_2606_13234.norm_ebeHalfIter_fst_le`: trajectory compactness and perturbation.
* `Papers.arxiv_2606_13234.hasFDerivAt_phiMap`, `Papers.arxiv_2606_13234.abs_det_dPhi_le`,
  `Papers.arxiv_2606_13234.norm_dPhi_sub_jZero_le`, `Papers.arxiv_2606_13234.abs_det_dPhi_ge`:
  Claim 2 Fréchet derivative, sensitivity `‖DΦ Z - J⁰‖ ≤ C_sens * (ε + h₀)^2`, and determinants.
* `Papers.arxiv_2606_13234.minorization_preimage_ball`: QIFT preimage ball for minorization.
-/

public section
noncomputable section

open Filter MeasureTheory Set Finset
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2606_13234

/-- First coordinate projection on `PhaseSpace d`. -/
abbrev fstCLM (d : ℕ) : PhaseSpace d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
/-- Second coordinate projection on `PhaseSpace d`. -/
abbrev sndCLM (d : ℕ) : PhaseSpace d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
/-- First coordinate injection into `PhaseSpace d`. -/
abbrev inlCLM (d : ℕ) : EuclideanSpace ℝ (Fin d) →L[ℝ] PhaseSpace d :=
  ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
/-- Second coordinate injection into `PhaseSpace d`. -/
abbrev inrCLM (d : ℕ) : EuclideanSpace ℝ (Fin d) →L[ℝ] PhaseSpace d :=
  ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
/-- Zero switching potential sequence of length `K` on `ℝ^d`. -/
abbrev zeroPot (K d : ℕ) : Fin K → EuclideanSpace ℝ (Fin d) → ℝ := fun _ _ ↦ 0

private lemma stepTime_le_of_lt {a b : ℕ} {h sa sb : ℝ} (hh : 0 ≤ h) (hab : a < b)
    (hsa : sa ≤ h / 2) (hsb : 0 ≤ sb) : (a : ℝ) * (h / 2) + sa ≤ (b : ℝ) * (h / 2) + sb := by
  have h1 := mul_le_mul_of_nonneg_right (by exact_mod_cast hab : ((a + 1 : ℕ) : ℝ) ≤ b)
    (div_nonneg hh zero_le_two)
  push_cast at h1; linarith

private lemma stepTime_le_kh {a K : ℕ} {h s : ℝ} (hh : 0 ≤ h) (haK : a < 2 * K)
    (hs : s ≤ h / 2) : (a : ℝ) * (h / 2) + s ≤ (K : ℝ) * h := by
  have h1 := stepTime_le_of_lt hh haK hs le_rfl; push_cast at h1; linarith

private lemma stepTime_le_of_not_le {a m : ℕ} {h s : ℝ} (hh : 0 ≤ h) (hnot : ¬ (m ≤ a))
    (hs : s ≤ h / 2) : (a : ℝ) * (h / 2) + s ≤ (m : ℝ) * (h / 2) := by
  linarith [stepTime_le_of_lt hh (Nat.lt_of_not_le hnot) hs le_rfl]

private lemma abs_two_seg_le (φ τ₁ τ₂ tm : ℝ) (hτ₁₂ : τ₁ ≤ τ₂) (hτ₂ : τ₂ ≤ tm) :
    |(τ₂ - τ₁) + Real.cos φ * (tm - τ₂)| ≤ tm - τ₁ := by
  have h1 := mul_le_mul_of_nonneg_right (Real.abs_cos_le_one φ) (sub_nonneg.mpr hτ₂)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hτ₁₂), abs_of_nonneg (sub_nonneg.mpr hτ₂)]; linarith

private lemma abs_three_seg_le (φ τ₁ τ₂ tm : ℝ) (hτ₁ : 0 ≤ τ₁) (hτ₁₂ : τ₁ ≤ τ₂)
    (hτ₂ : τ₂ ≤ tm) : |τ₁ + Real.cos φ * (τ₂ - τ₁) + (Real.cos φ) ^ 2 * (tm - τ₂)| ≤ tm := by
  have hc := Real.abs_cos_le_one φ
  have h1 := mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hτ₁₂)
  have h2 := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) hc 2) (sub_nonneg.mpr hτ₂)
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg hτ₁, abs_of_nonneg (sub_nonneg.mpr hτ₁₂),
    abs_of_nonneg (sub_nonneg.mpr hτ₂)]; linarith

/-! ### 1. Linear Shear Operators, Half-Step Maps, and Iterated `[EBE]` Chain -/

section IteratedChain
variable {d : ℕ}

/-- Linear velocity-to-position shear operator `(x, v) ↦ (x + α • v, β • v)` on `PhaseSpace d`. -/
def shearVelCLM (α β : ℝ) : PhaseSpace d →L[ℝ] PhaseSpace d where
  toLinearMap := { toFun := fun p ↦ (p.1 + α • p.2, β • p.2)
                   map_add' := fun p q ↦ Prod.ext (by ext i; simp; ring) (by ext i; simp)
                   map_smul' := fun c p ↦ Prod.ext (by ext i; simp; ring) (by ext i; simp; ring) }
  cont := by fun_prop

/-- Pointwise evaluation of `shearVelCLM`. -/
@[simp] theorem shearVelCLM_apply (α β : ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    shearVelCLM α β (x, v) = (x + α • v, β • v) := by rfl

/-- Identity shear operator `(α, β) = (0, 1)`. -/
@[simp] theorem shearVelCLM_zero_one :
    shearVelCLM (d := d) 0 1 = ContinuousLinearMap.id ℝ (PhaseSpace d) := by
  apply ContinuousLinearMap.ext; intro p; apply Prod.ext <;> simp [shearVelCLM]

/-- Composition of two shear operators is again a shear operator. -/
theorem shearVelCLM_comp (α₂ β₂ α₁ β₁ : ℝ) :
    (shearVelCLM (d := d) α₂ β₂).comp (shearVelCLM α₁ β₁) =
      shearVelCLM (α₁ + α₂ * β₁) (β₂ * β₁) := by
  apply ContinuousLinearMap.ext; intro p
  apply Prod.ext <;> simp [shearVelCLM, smul_smul, add_assoc, add_smul]

/-- Operator norm bound `‖shearVelCLM α β‖ ≤ max (1 + |α|) |β|`. -/
theorem norm_shearVelCLM_le (α β : ℝ) : ‖shearVelCLM (d := d) α β‖ ≤ max (1 + |α|) |β| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p ↦ ?_
  rw [show shearVelCLM α β p = (p.1 + α • p.2, β • p.2) from rfl, norm_phase_eq_max]
  have hp1 := norm_fst_le_phase p; have hp2 := norm_snd_le_phase p
  refine max_le ?_ ?_
  · have h1 : ‖p.1 + α • p.2‖ ≤ (1 + |α|) * ‖p‖ := by
      refine (norm_add_le _ _).trans ?_; rw [norm_smul, Real.norm_eq_abs]
      nlinarith [abs_nonneg α]
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg p))
  · rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hp2 (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg p))

/-- Half-step drift scalar coefficient in `eHalfStep` for half-step index `a`. -/
def eHalfAlpha (a a₁ a₂ : ℕ) (φ h s₁ s₂ : ℝ) : ℝ :=
  if a = a₁ then s₁ + Real.cos φ * (h / 2 - s₁)
  else if a = a₂ then s₂ + Real.cos φ * (h / 2 - s₂) else h / 2

/-- Half-step velocity damping scalar coefficient in `eHalfStep` for half-step index `a`. -/
def eHalfBeta (a a₁ a₂ : ℕ) (φ : ℝ) : ℝ :=
  if a = a₁ then Real.cos φ else if a = a₂ then Real.cos φ else 1

/-- Uniform bound `|eHalfAlpha| ≤ h / 2` when `s₁, s₂ ∈ [0, h / 2]` and `0 ≤ h`. -/
theorem abs_eHalfAlpha_le {a a₁ a₂ : ℕ} {φ h s₁ s₂ : ℝ} (hh : 0 ≤ h)
    (hs₁ : s₁ ∈ Set.Icc 0 (h / 2)) (hs₂ : s₂ ∈ Set.Icc 0 (h / 2)) :
    |eHalfAlpha a a₁ a₂ φ h s₁ s₂| ≤ h / 2 := by
  have hseg {s : ℝ} (hs : s ∈ Set.Icc 0 (h / 2)) : |s + Real.cos φ * (h / 2 - s)| ≤ h / 2 := by
    simpa using abs_two_seg_le φ 0 s (h / 2) hs.1 hs.2
  rw [eHalfAlpha]; split_ifs
  · exact hseg hs₁
  · exact hseg hs₂
  · exact (abs_of_nonneg (div_nonneg hh zero_le_two)).le

/-- Uniform bound `|eHalfBeta| ≤ 1`. -/
theorem abs_eHalfBeta_le (a a₁ a₂ : ℕ) (φ : ℝ) : |eHalfBeta a a₁ a₂ φ| ≤ 1 := by
  rw [eHalfBeta]; split_ifs <;> simp [Real.abs_cos_le_one]

/-- Linear state-propagation part of `eHalfStep`. -/
def eHalfLin (a a₁ a₂ : ℕ) (φ h s₁ s₂ : ℝ) : PhaseSpace d →L[ℝ] PhaseSpace d :=
  shearVelCLM (eHalfAlpha a a₁ a₂ φ h s₁ s₂) (eHalfBeta a a₁ a₂ φ)

/-- Linear Gaussian-noise injection part of `eHalfStep`. -/
def eHalfShift (a a₁ a₂ : ℕ) (φ h s₁ s₂ : ℝ) : PhaseSpace d →L[ℝ] PhaseSpace d :=
  if a = a₁ then ((Real.sin φ * (h / 2 - s₁)) • inlCLM d + Real.sin φ • inrCLM d).comp (fstCLM d)
  else if a = a₂ then
    ((Real.sin φ * (h / 2 - s₂)) • inlCLM d + Real.sin φ • inrCLM d).comp (sndCLM d) else 0

/-- Half-step `E` transition map conditioned on the two refreshment events at `a₁, a₂`. -/
def eHalfStep (a a₁ a₂ : ℕ) (φ h s₁ s₂ : ℝ) (Z p : PhaseSpace d) : PhaseSpace d :=
  if a = a₁ then eJumpStep φ (h / 2) ![s₁] p ![Z.1]
  else if a = a₂ then eJumpStep φ (h / 2) ![s₂] p ![Z.2] else (p.1 + (h / 2) • p.2, p.2)
/-- Definitional unfolding of `eHalfStep`. -/
theorem eHalfStep_def (a a₁ a₂ : ℕ) (φ h s₁ s₂ : ℝ) (Z p : PhaseSpace d) :
    eHalfStep a a₁ a₂ φ h s₁ s₂ Z p = if a = a₁ then eJumpStep φ (h / 2) ![s₁] p ![Z.1]
      else if a = a₂ then eJumpStep φ (h / 2) ![s₂] p ![Z.2]
      else (p.1 + (h / 2) • p.2, p.2) := by rfl

private lemma eJumpStep_one_apply (φ t s : ℝ) (p : PhaseSpace d) (z : EuclideanSpace ℝ (Fin d)) :
    eJumpStep φ t ![s] p ![z] =
      (p.1 + (s + Real.cos φ * (t - s)) • p.2 + (Real.sin φ * (t - s)) • z,
        Real.cos φ • p.2 + Real.sin φ • z) := by
  have hb1 : jumpBoundary 1 t ![s] 1 = s := by
    simpa using jumpBoundary_succ_fin t ![s] (0 : Fin 1)
  have hA : coeffA φ t ![s] = s + Real.cos φ * (t - s) := by
    rw [coeffA_def, Finset.sum_range_succ, Finset.sum_range_one]; simp [jumpSpacing_def, hb1]
  have ha : aCoeff φ t ![s] 1 = t - s := by
    rw [aCoeff_def, Finset.Icc_self, Finset.sum_singleton]; simp [jumpSpacing_def, hb1]
  rw [eJumpStep_def, hA, show coeffB φ 1 = Real.cos φ by simp [coeffB_def]]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
    Matrix.cons_val_zero, smul_smul]
  rw [show aCoeff φ t ![s] ((0 : Fin 1).1 + 1) = t - s from ha,
    show (1 - ((0 : Fin 1).1 + 1)) = 0 by decide, pow_zero, mul_one]

/-- `eHalfStep` decomposes cleanly as `eHalfLin p + eHalfShift Z`. -/
theorem eHalfStep_eq_lin_add_shift (a a₁ a₂ : ℕ) (φ h s₁ s₂ : ℝ) (Z p : PhaseSpace d) :
    eHalfStep a a₁ a₂ φ h s₁ s₂ Z p =
      eHalfLin a a₁ a₂ φ h s₁ s₂ p + eHalfShift a a₁ a₂ φ h s₁ s₂ Z := by
  rw [eHalfStep, eHalfLin, eHalfShift, shearVelCLM, eHalfAlpha, eHalfBeta]
  split_ifs <;> try rw [eJumpStep_one_apply]
  all_goals apply Prod.ext <;> simp

/-- Iterated `[EBE]` chain up to step `K` with regime potential sequence `U_seq`. -/
def ebeIter {K : ℕ} (U_seq : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (φ h : ℝ)
    (a₁ a₂ : ℕ) (s₁ s₂ : ℝ) (Z p₀ : PhaseSpace d) : ℕ → PhaseSpace d
  | 0 => p₀
  | k + 1 => if hk : k < K then eHalfStep (2 * k + 1) a₁ a₂ φ h s₁ s₂ Z (bStep (U_seq ⟨k, hk⟩) h
      (eHalfStep (2 * k) a₁ a₂ φ h s₁ s₂ Z (ebeIter U_seq φ h a₁ a₂ s₁ s₂ Z p₀ k)))
    else ebeIter U_seq φ h a₁ a₂ s₁ s₂ Z p₀ k
/-- Base case `n = 0` for `ebeIter`. -/
@[simp] theorem ebeIter_zero {K : ℕ} (U_seq : Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (φ h : ℝ) (a₁ a₂ : ℕ) (s₁ s₂ : ℝ) (Z p₀ : PhaseSpace d) :
    ebeIter U_seq φ h a₁ a₂ s₁ s₂ Z p₀ 0 = p₀ := by rfl
/-- Step equation for `ebeIter` when `k < K`. -/
theorem ebeIter_succ_lt {K : ℕ} (U_seq : Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (φ h : ℝ) (a₁ a₂ : ℕ) (s₁ s₂ : ℝ) (Z p₀ : PhaseSpace d) {k : ℕ} (hk : k < K) :
    ebeIter U_seq φ h a₁ a₂ s₁ s₂ Z p₀ (k + 1) =
      eHalfStep (2 * k + 1) a₁ a₂ φ h s₁ s₂ Z (bStep (U_seq ⟨k, hk⟩) h
        (eHalfStep (2 * k) a₁ a₂ φ h s₁ s₂ Z (ebeIter U_seq φ h a₁ a₂ s₁ s₂ Z p₀ k))) := by
  simp [ebeIter, hk]

/-- Half-step iterate `(x_{k - 1/2}, \hat v_{k - 1/2})` right after the first `E`-half-step. -/
def ebeHalfIter {K : ℕ} (U_seq : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (φ h : ℝ)
    (a₁ a₂ : ℕ) (s₁ s₂ : ℝ) (Z p₀ : PhaseSpace d) (k : ℕ) : PhaseSpace d :=
  if k < K then eHalfStep (2 * k) a₁ a₂ φ h s₁ s₂ Z (ebeIter U_seq φ h a₁ a₂ s₁ s₂ Z p₀ k)
  else ebeIter U_seq φ h a₁ a₂ s₁ s₂ Z p₀ k
/-- Half-step `ebeHalfIter` at `k < K`. -/
theorem ebeHalfIter_lt {K : ℕ} (U_seq : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (φ h : ℝ)
    (a₁ a₂ : ℕ) (s₁ s₂ : ℝ) (Z p₀ : PhaseSpace d) {k : ℕ} (hk : k < K) :
    ebeHalfIter U_seq φ h a₁ a₂ s₁ s₂ Z p₀ k =
      eHalfStep (2 * k) a₁ a₂ φ h s₁ s₂ Z (ebeIter U_seq φ h a₁ a₂ s₁ s₂ Z p₀ k) := by
  rw [ebeHalfIter, ite_eq_left_iff.mpr (fun hnot ↦ (hnot hk).elim)]

/-- Final `[EBE]` map `Φ(Z) = ebeIter ... K`. -/
def phiMap {K : ℕ} (U_seq : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (φ h : ℝ)
    (a₁ a₂ : ℕ) (s₁ s₂ : ℝ) (p₀ Z : PhaseSpace d) : PhaseSpace d :=
  ebeIter U_seq φ h a₁ a₂ s₁ s₂ Z p₀ K
/-- Pointwise evaluation of `phiMap`. -/
@[simp] theorem phiMap_apply {K : ℕ} (U_seq : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (φ h : ℝ)
    (a₁ a₂ : ℕ) (s₁ s₂ : ℝ) (p₀ Z : PhaseSpace d) :
    phiMap U_seq φ h a₁ a₂ s₁ s₂ p₀ Z = ebeIter U_seq φ h a₁ a₂ s₁ s₂ Z p₀ K := by rfl

/-- Zero-force `[EBE]` map `Φ⁰(Z)` obtained by setting all potentials to `0`. -/
def phiZeroMap (K : ℕ) (φ h : ℝ) (a₁ a₂ : ℕ) (s₁ s₂ : ℝ) (p₀ Z : PhaseSpace d) : PhaseSpace d :=
  ebeIter (K := K) (zeroPot K d) φ h a₁ a₂ s₁ s₂ Z p₀ K
/-- Pointwise evaluation of `phiZeroMap`. -/
@[simp] theorem phiZeroMap_apply (K : ℕ) (φ h : ℝ) (a₁ a₂ : ℕ) (s₁ s₂ : ℝ) (p₀ Z : PhaseSpace d) :
    phiZeroMap K φ h a₁ a₂ s₁ s₂ p₀ Z =
      ebeIter (K := K) (zeroPot K d) φ h a₁ a₂ s₁ s₂ Z p₀ K := by rfl

/-- Pure half-step recursion for the zero-force chain. -/
def halfStepIter (φ h : ℝ) (a₁ a₂ : ℕ) (s₁ s₂ : ℝ) (Z p₀ : PhaseSpace d) : ℕ → PhaseSpace d
  | 0 => p₀
  | m + 1 => eHalfStep m a₁ a₂ φ h s₁ s₂ Z (halfStepIter φ h a₁ a₂ s₁ s₂ Z p₀ m)
/-- Base case `m = 0` for `halfStepIter`. -/
@[simp] theorem halfStepIter_zero (φ h : ℝ) (a₁ a₂ : ℕ) (s₁ s₂ : ℝ) (Z p₀ : PhaseSpace d) :
    halfStepIter φ h a₁ a₂ s₁ s₂ Z p₀ 0 = p₀ := by rfl

/-- Step equation for `halfStepIter`. -/
@[simp] theorem halfStepIter_succ (φ h : ℝ) (a₁ a₂ : ℕ) (s₁ s₂ : ℝ) (Z p₀ : PhaseSpace d)
    (m : ℕ) : halfStepIter φ h a₁ a₂ s₁ s₂ Z p₀ (m + 1) =
      eHalfStep m a₁ a₂ φ h s₁ s₂ Z (halfStepIter φ h a₁ a₂ s₁ s₂ Z p₀ m) := by rfl

private lemma bStep_zero_potential (h : ℝ) (p : PhaseSpace d) :
    bStep (fun _ ↦ (0 : ℝ)) h p = p := by
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin d), gradient (fun _ ↦ (0 : ℝ)) x = 0 := fun x ↦ by
    simp [gradient]
  rw [bStep_def, hgrad, smul_zero, sub_zero]

/-- For `n ≤ K`, the zero-force `[EBE]` iterate equals `halfStepIter` at `2 * n`. -/
theorem ebeIter_zero_eq_halfStepIter (K : ℕ) (φ h : ℝ) (a₁ a₂ : ℕ) (s₁ s₂ : ℝ)
    (Z p₀ : PhaseSpace d) : ∀ {n : ℕ}, n ≤ K →
      ebeIter (K := K) (zeroPot K d) φ h a₁ a₂ s₁ s₂ Z p₀ n =
        halfStepIter φ h a₁ a₂ s₁ s₂ Z p₀ (2 * n) := by
  intro n hn; induction n with
  | zero => simp
  | succ n ih =>
    rw [ebeIter_succ_lt (U_seq := zeroPot K d) (hk := hn), bStep_zero_potential,
      ih (Nat.le_of_succ_le hn)]; simp [halfStepIter_succ, Nat.mul_succ]

/-- For `k < K`, the zero-force half-step iterate equals `halfStepIter` at `2 * k + 1`. -/
theorem ebeHalfIter_zero_eq_halfStepIter (K : ℕ) (φ h : ℝ) (a₁ a₂ : ℕ) (s₁ s₂ : ℝ)
    (Z p₀ : PhaseSpace d) {k : ℕ} (hk : k < K) :
    ebeHalfIter (K := K) (zeroPot K d) φ h a₁ a₂ s₁ s₂ Z p₀ k =
      halfStepIter φ h a₁ a₂ s₁ s₂ Z p₀ (2 * k + 1) := by
  rw [ebeHalfIter_lt (U_seq := zeroPot K d) (hk := hk),
    ebeIter_zero_eq_halfStepIter K _ _ _ _ _ _ _ _ hk.le]; simp [halfStepIter_succ]

/-- Decomposition of jump times `τ₁ ∈ [ε/6, 2ε/6]` and `τ₂ ∈ [4ε/6, 5ε/6]` into half-step
indices `a₁ < a₂ < 2 * K` and local offsets `s₁, s₂ ∈ [0, h / 2]`. -/
theorem halfStep_decomp_of_Icc {ε h τ₁ τ₂ : ℝ} {K : ℕ} (hh : 0 < h)
    (hh_le : h ≤ ε / 12) (hKh : ε ≤ (K : ℝ) * h)
    (hτ₁ : τ₁ ∈ Set.Icc (ε / 6) (2 * ε / 6)) (hτ₂ : τ₂ ∈ Set.Icc (4 * ε / 6) (5 * ε / 6)) :
    let a₁ := Nat.floor (τ₁ / (h / 2)); let a₂ := Nat.floor (τ₂ / (h / 2))
    let s₁ := τ₁ - (a₁ : ℝ) * (h / 2); let s₂ := τ₂ - (a₂ : ℝ) * (h / 2)
    a₁ < a₂ ∧ a₂ < 2 * K ∧ s₁ ∈ Set.Icc 0 (h / 2) ∧ s₂ ∈ Set.Icc 0 (h / 2) ∧
      ε / 3 ≤ τ₂ - τ₁ ∧ (a₁ : ℝ) * (h / 2) + s₁ = τ₁ ∧ (a₂ : ℝ) * (h / 2) + s₂ = τ₂ := by
  intro a₁ a₂ s₁ s₂; rcases hτ₁ with ⟨hτ₁_lo, hτ₁_hi⟩; rcases hτ₂ with ⟨hτ₂_lo, hτ₂_hi⟩
  have hε : 0 < ε := by linarith
  have hh2 : 0 < h / 2 := half_pos hh
  have ha₁_le : (a₁ : ℝ) * (h / 2) ≤ τ₁ :=
    (le_div_iff₀ hh2).mp (Nat.floor_le (div_nonneg (by linarith : 0 ≤ τ₁) hh2.le))
  have ha₁_lt : τ₁ < ((a₁ : ℝ) + 1) * (h / 2) :=
    (div_lt_iff₀ hh2).mp (Nat.lt_floor_add_one (τ₁ / (h / 2)))
  have ha₂_le : (a₂ : ℝ) * (h / 2) ≤ τ₂ :=
    (le_div_iff₀ hh2).mp (Nat.floor_le (div_nonneg (by linarith : 0 ≤ τ₂) hh2.le))
  have ha₂_lt : τ₂ < ((a₂ : ℝ) + 1) * (h / 2) :=
    (div_lt_iff₀ hh2).mp (Nat.lt_floor_add_one (τ₂ / (h / 2)))
  have ha₁₂ : a₁ < a₂ := by
    by_contra hnot
    have := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_not_lt hnot : (a₂ : ℝ) ≤ a₁)
      hh2.le
    linarith
  have ha₂K : a₂ < 2 * K := by
    by_contra hnot
    have h1 := mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.le_of_not_lt hnot : ((2 * K : ℕ) : ℝ) ≤ a₂) hh2.le
    have h2 : ((2 * K : ℕ) : ℝ) * (h / 2) = (K : ℝ) * h := by push_cast; ring
    linarith
  refine ⟨ha₁₂, ha₂K, ⟨sub_nonneg.mpr ha₁_le, by dsimp [s₁]; linarith⟩,
    ⟨sub_nonneg.mpr ha₂_le, by dsimp [s₂]; linarith⟩, by linarith, by ring, by ring⟩

end IteratedChain

/-! ### 2. Claim 1: Explicit Affine Decomposition `Φ⁰ = M⁰ + J⁰ Z` and Uniform `Z₀` Bound -/

section Claim1
variable {d : ℕ}

/-- Affine offset `M⁰(x₀, v₀)` in `Φ⁰ = M⁰ + J⁰(Z)`. -/
def mZeroMap (φ h τ₁ τ₂ : ℝ) (K : ℕ) (p₀ : PhaseSpace d) : PhaseSpace d :=
  (p₀.1 + (τ₁ + Real.cos φ * (τ₂ - τ₁) + (Real.cos φ) ^ 2 * ((K : ℝ) * h - τ₂)) • p₀.2,
    (Real.cos φ) ^ 2 • p₀.2)

/-- Pointwise evaluation of `mZeroMap`. -/
@[simp] theorem mZeroMap_apply (φ h τ₁ τ₂ : ℝ) (K : ℕ) (x v : EuclideanSpace ℝ (Fin d)) :
    mZeroMap φ h τ₁ τ₂ K (x, v) =
      (x + (τ₁ + Real.cos φ * (τ₂ - τ₁) + (Real.cos φ) ^ 2 * ((K : ℝ) * h - τ₂)) • v,
        (Real.cos φ) ^ 2 • v) := by rfl

/-- Linear Jacobian `J⁰` of `Φ⁰` with respect to `Z = (Z₁, Z₂)`. -/
def jZeroCLM (φ tEnd τ₁ τ₂ : ℝ) : PhaseSpace d →L[ℝ] PhaseSpace d where
  toLinearMap :=
    { toFun := fun Z ↦ (Real.sin φ • (((τ₂ - τ₁) + Real.cos φ * (tEnd - τ₂)) • Z.1 +
          (tEnd - τ₂) • Z.2), Real.sin φ • (Real.cos φ • Z.1 + Z.2))
      map_add' := fun Z W ↦ Prod.ext (by ext i; simp; ring) (by ext i; simp; ring)
      map_smul' := fun c Z ↦ Prod.ext (by ext i; simp; ring) (by ext i; simp; ring) }
  cont := by fun_prop

/-- Pointwise evaluation of `jZeroCLM`. -/
@[simp] theorem jZeroCLM_apply (φ tEnd τ₁ τ₂ : ℝ) (Z₁ Z₂ : EuclideanSpace ℝ (Fin d)) :
    jZeroCLM φ tEnd τ₁ τ₂ (Z₁, Z₂) =
      (Real.sin φ • (((τ₂ - τ₁) + Real.cos φ * (tEnd - τ₂)) • Z₁ + (tEnd - τ₂) • Z₂),
        Real.sin φ • (Real.cos φ • Z₁ + Z₂)) := by rfl

/-- Explicit inverse continuous linear map `(J⁰)⁻¹`. -/
def jZeroInvCLM (φ tEnd τ₁ τ₂ : ℝ) : PhaseSpace d →L[ℝ] PhaseSpace d where
  toLinearMap :=
    { toFun := fun u ↦ ((Real.sin φ * (τ₂ - τ₁))⁻¹ • (u.1 - (tEnd - τ₂) • u.2),
        (Real.sin φ)⁻¹ • u.2 -
          (Real.cos φ * (Real.sin φ * (τ₂ - τ₁))⁻¹) • (u.1 - (tEnd - τ₂) • u.2))
      map_add' := fun u w ↦ Prod.ext (by ext i; simp; ring) (by ext i; simp; ring)
      map_smul' := fun c u ↦ Prod.ext (by ext i; simp; ring) (by ext i; simp; ring) }
  cont := by fun_prop

/-- Pointwise evaluation of `jZeroInvCLM`. -/
@[simp] theorem jZeroInvCLM_apply (φ tEnd τ₁ τ₂ : ℝ) (u₁ u₂ : EuclideanSpace ℝ (Fin d)) :
    jZeroInvCLM φ tEnd τ₁ τ₂ (u₁, u₂) =
      ((Real.sin φ * (τ₂ - τ₁))⁻¹ • (u₁ - (tEnd - τ₂) • u₂), (Real.sin φ)⁻¹ • u₂ -
        (Real.cos φ * (Real.sin φ * (τ₂ - τ₁))⁻¹) • (u₁ - (tEnd - τ₂) • u₂)) := by rfl

/-- Explicit continuous linear equivalence `J⁰ : PhaseSpace d ≃L[ℝ] PhaseSpace d`. -/
def jZeroEquiv (φ tEnd τ₁ τ₂ : ℝ) (hsin : 0 < Real.sin φ) (hτ : 0 < τ₂ - τ₁) :
    PhaseSpace d ≃L[ℝ] PhaseSpace d where
  toLinearEquiv :=
    { toFun := jZeroCLM φ tEnd τ₁ τ₂, map_add' := (jZeroCLM φ tEnd τ₁ τ₂).map_add
      map_smul' := (jZeroCLM φ tEnd τ₁ τ₂).map_smul, invFun := jZeroInvCLM φ tEnd τ₁ τ₂
      left_inv := fun ⟨Z₁, Z₂⟩ ↦ by apply Prod.ext <;>
        { ext i; simp [jZeroCLM_apply, jZeroInvCLM_apply]; field_simp [hsin.ne', hτ.ne']; ring }
      right_inv := fun ⟨u₁, u₂⟩ ↦ by apply Prod.ext <;>
        { ext i; simp [jZeroCLM_apply, jZeroInvCLM_apply]; field_simp [hsin.ne', hτ.ne']; ring } }
  continuous_toFun := (jZeroCLM φ tEnd τ₁ τ₂).continuous
  continuous_invFun := (jZeroInvCLM φ tEnd τ₁ τ₂).continuous

/-- Coercion of `jZeroEquiv` to `ContinuousLinearMap` equals `jZeroCLM`. -/
@[simp] theorem jZeroEquiv_toContinuousLinearMap (φ tEnd τ₁ τ₂ : ℝ)
    (hsin : 0 < Real.sin φ) (hτ : 0 < τ₂ - τ₁) :
    ((jZeroEquiv (d := d) φ tEnd τ₁ τ₂ hsin hτ : PhaseSpace d ≃L[ℝ] PhaseSpace d) :
        PhaseSpace d →L[ℝ] PhaseSpace d) = jZeroCLM φ tEnd τ₁ τ₂ :=
  ContinuousLinearMap.ext fun _ ↦ rfl

/-- Coercion of `(jZeroEquiv ...).symm` to `ContinuousLinearMap` equals `jZeroInvCLM`. -/
@[simp] theorem jZeroEquiv_symm_toContinuousLinearMap (φ tEnd τ₁ τ₂ : ℝ)
    (hsin : 0 < Real.sin φ) (hτ : 0 < τ₂ - τ₁) :
    (((jZeroEquiv (d := d) φ tEnd τ₁ τ₂ hsin hτ).symm : PhaseSpace d ≃L[ℝ] PhaseSpace d) :
        PhaseSpace d →L[ℝ] PhaseSpace d) = jZeroInvCLM φ tEnd τ₁ τ₂ :=
  ContinuousLinearMap.ext fun _ ↦ rfl

private lemma halfStepIter_formula {φ h s₁ s₂ : ℝ} {a₁ a₂ : ℕ} (ha₁₂ : a₁ < a₂)
    (p₀ Z : PhaseSpace d) (m : ℕ) :
    let τ₁ := (a₁ : ℝ) * (h / 2) + s₁; let τ₂ := (a₂ : ℝ) * (h / 2) + s₂
    let tm := (m : ℝ) * (h / 2)
    halfStepIter φ h a₁ a₂ s₁ s₂ Z p₀ m =
      if m ≤ a₁ then (p₀.1 + tm • p₀.2, p₀.2)
      else if m ≤ a₂ then
        (p₀.1 + (τ₁ + Real.cos φ * (tm - τ₁)) • p₀.2 + (Real.sin φ * (tm - τ₁)) • Z.1,
          Real.cos φ • p₀.2 + Real.sin φ • Z.1)
      else (p₀.1 + (τ₁ + Real.cos φ * (τ₂ - τ₁) + (Real.cos φ) ^ 2 * (tm - τ₂)) • p₀.2 +
          Real.sin φ • (((τ₂ - τ₁) + Real.cos φ * (tm - τ₂)) • Z.1 + (tm - τ₂) • Z.2),
        (Real.cos φ) ^ 2 • p₀.2 + Real.sin φ • (Real.cos φ • Z.1 + Z.2)) := by
  intro τ₁ τ₂; induction m with
  | zero => simp
  | succ m ih =>
    dsimp only at ih ⊢; rw [halfStepIter_succ, ih, eHalfStep]; split_ifs <;> try omega
    all_goals try rw [eJumpStep_one_apply]
    all_goals
      apply Prod.ext
      · ext i; simp [τ₁, τ₂, *, Nat.cast_add]; ring
      · first | rfl | (ext i; simp; ring)

/-- **Claim 1 (affine decomposition)**: `Φ⁰(Z) = M⁰(p₀) + J⁰(Z)` for `a₁ < a₂ < 2 * K`. -/
theorem phiZeroMap_eq_mZero_add_jZero {φ h s₁ s₂ : ℝ} {K a₁ a₂ : ℕ}
    (ha₁₂ : a₁ < a₂) (ha₂K : a₂ < 2 * K) (p₀ Z : PhaseSpace d) :
    let τ₁ := (a₁ : ℝ) * (h / 2) + s₁; let τ₂ := (a₂ : ℝ) * (h / 2) + s₂
    phiZeroMap K φ h a₁ a₂ s₁ s₂ p₀ Z =
      mZeroMap φ h τ₁ τ₂ K p₀ + jZeroCLM φ ((K : ℝ) * h) τ₁ τ₂ Z := by
  intro τ₁ τ₂; rw [phiZeroMap, ebeIter_zero_eq_halfStepIter K _ _ _ _ _ _ _ _ le_rfl,
    halfStepIter_formula ha₁₂ p₀ Z (2 * K)]; split_ifs <;> try omega
  have ht : ((2 * K : ℕ) : ℝ) * (h / 2) = (K : ℝ) * h := by push_cast; ring
  rw [ht, mZeroMap, jZeroCLM]; apply Prod.ext <;> { ext i; simp [τ₁, τ₂] }

/-- Uniform operator norm bound `‖(J⁰)⁻¹‖ ≤ (10 / sin φ) / ε` when `ε ∈ (0, 1]`. -/
theorem norm_jZeroEquiv_symm_le {φ tEnd τ₁ τ₂ ε : ℝ}
    (hsin : 0 < Real.sin φ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hgap : ε / 3 ≤ τ₂ - τ₁)
    (ht0 : 0 ≤ tEnd - τ₂) (ht2 : tEnd - τ₂ ≤ 2 * ε) :
    ‖((jZeroEquiv (d := d) φ tEnd τ₁ τ₂ hsin (by linarith)).symm :
        PhaseSpace d →L[ℝ] PhaseSpace d)‖ ≤ (10 / Real.sin φ) / ε := by
  have hτ : 0 < τ₂ - τ₁ := by linarith
  rw [jZeroEquiv_symm_toContinuousLinearMap]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  rw [show jZeroInvCLM φ tEnd τ₁ τ₂ u = jZeroInvCLM φ tEnd τ₁ τ₂ (u.1, u.2) from rfl,
    jZeroInvCLM_apply, norm_phase_eq_max]
  have hdiff : ‖u.1 - (tEnd - τ₂) • u.2‖ ≤ (1 + 2 * ε) * ‖u‖ := by
    refine (norm_sub_le _ _).trans ?_; rw [norm_smul, Real.norm_of_nonneg ht0]
    have := norm_fst_le_phase u; have := norm_snd_le_phase u; nlinarith [norm_nonneg u]
  have hinv_nn : 0 ≤ (Real.sin φ * (τ₂ - τ₁))⁻¹ := inv_nonneg.mpr (mul_pos hsin hτ).le
  have hinv_sd : (Real.sin φ * (τ₂ - τ₁))⁻¹ ≤ (3 / Real.sin φ) / ε :=
    ((inv_le_inv₀ (mul_pos hsin hτ) (mul_pos hsin (by linarith))).mpr
      (mul_le_mul_of_nonneg_left hgap hsin.le)).trans_eq (by field_simp [hsin.ne', hε.ne'])
  have hb1 : (Real.sin φ * (τ₂ - τ₁))⁻¹ * ‖u.1 - (tEnd - τ₂) • u.2‖ ≤
      ((3 + 6 * ε) / Real.sin φ) / ε * ‖u‖ :=
    (mul_le_mul hinv_sd hdiff (norm_nonneg _) (by positivity)).trans_eq (by ring)
  refine max_le ?_ ?_
  · rw [norm_smul, Real.norm_of_nonneg hinv_nn]; exact hb1.trans (by gcongr; linarith)
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsin.le), Real.norm_eq_abs,
      abs_mul, abs_of_nonneg hinv_nn]
    have hb2 := mul_le_mul (Real.abs_cos_le_one φ) hb1 (by positivity) zero_le_one
    have hb3 := mul_le_mul_of_nonneg_left (norm_snd_le_phase u) (inv_nonneg.mpr hsin.le)
    have hid : (Real.sin φ)⁻¹ * ‖u‖ + 1 * (((3 + 6 * ε) / Real.sin φ) / ε * ‖u‖) =
        ((3 + 7 * ε) / Real.sin φ) / ε * ‖u‖ := by field_simp [hsin.ne', hε.ne']; ring
    have h10 : ((3 + 7 * ε) / Real.sin φ) / ε * ‖u‖ ≤ (10 / Real.sin φ) / ε * ‖u‖ := by
      gcongr; linarith
    linarith

/-- Uniform operator norm bound `‖J⁰‖ ≤ max 2 (2 * (tEnd - τ₁))` when `0 ≤ τ₂ - τ₁` and
`0 ≤ tEnd - τ₂`. -/
theorem norm_jZeroCLM_le {φ tEnd τ₁ τ₂ : ℝ} (hτ₁₂ : 0 ≤ τ₂ - τ₁) (ht₂ : 0 ≤ tEnd - τ₂) :
    ‖jZeroCLM (d := d) φ tEnd τ₁ τ₂‖ ≤ max 2 (2 * (tEnd - τ₁)) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun Z ↦ ?_
  rw [show jZeroCLM φ tEnd τ₁ τ₂ Z = jZeroCLM φ tEnd τ₁ τ₂ (Z.1, Z.2) from rfl,
    jZeroCLM_apply, norm_phase_eq_max]
  have hc1 := abs_two_seg_le φ τ₁ τ₂ tEnd (sub_nonneg.mp hτ₁₂) (sub_nonneg.mp ht₂)
  have hZ1 := norm_fst_le_phase Z; have hZ2 := norm_snd_le_phase Z
  refine max_le ?_ ?_
  · refine ((norm_smul _ _).le.trans ?_).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg Z))
    rw [Real.norm_eq_abs]; refine (mul_le_mul (Real.abs_sin_le_one φ)
      ((norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_of_nonneg ht₂])) (norm_nonneg _) zero_le_one).trans ?_
    nlinarith [norm_nonneg Z, norm_nonneg Z.1, norm_nonneg Z.2]
  · refine ((norm_smul _ _).le.trans ?_).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg Z))
    rw [Real.norm_eq_abs]; refine (mul_le_mul (Real.abs_sin_le_one φ)
      ((norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs])) (norm_nonneg _)
      zero_le_one).trans ?_
    nlinarith [Real.abs_cos_le_one φ, norm_nonneg Z, norm_nonneg Z.1, norm_nonneg Z.2]

/-- Explicit unique solution `Z₀` to `Φ⁰(Z₀) = z_*`. -/
def zZeroSol {φ h s₁ s₂ : ℝ} {K a₁ a₂ : ℕ} (hsin : 0 < Real.sin φ)
    (hτ : 0 < (a₂ : ℝ) * (h / 2) + s₂ - ((a₁ : ℝ) * (h / 2) + s₁))
    (p₀ zStar : PhaseSpace d) : PhaseSpace d :=
  let τ₁ := (a₁ : ℝ) * (h / 2) + s₁; let τ₂ := (a₂ : ℝ) * (h / 2) + s₂
  (jZeroEquiv (d := d) φ ((K : ℝ) * h) τ₁ τ₂ hsin hτ).symm (zStar - mZeroMap φ h τ₁ τ₂ K p₀)

/-- **Claim 1 (existence, uniqueness, and uniform `O(1/ε)` bound on `Z₀`)**:
for `‖p₀‖ ≤ R_C`, `z_* : PhaseSpace d`, `ε ∈ (0, 1]`, `τ₂ - τ₁ ≥ ε / 3`, and `K * h ≤ 2 * ε`,
`Φ⁰(Z₀) = z_*` has a unique solution `Z₀` satisfying `‖Z₀‖ ≤ C₀ / ε`. -/
theorem uniform_zZero_bound {φ h s₁ s₂ ε R_C : ℝ} {K a₁ a₂ : ℕ}
    (hsin : 0 < Real.sin φ) (hh : 0 ≤ h) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (ha₁₂ : a₁ < a₂) (ha₂K : a₂ < 2 * K) (hs₁ : s₁ ∈ Set.Icc 0 (h / 2))
    (hs₂ : s₂ ∈ Set.Icc 0 (h / 2)) (hR_C : 0 ≤ R_C)
    (hgap : ε / 3 ≤ ((a₂ : ℝ) * (h / 2) + s₂) - ((a₁ : ℝ) * (h / 2) + s₁))
    (hKh : (K : ℝ) * h ≤ 2 * ε) {p₀ : PhaseSpace d} (hp₀ : ‖p₀‖ ≤ R_C) (zStar : PhaseSpace d) :
    let C₀ := (10 / Real.sin φ) * (‖zStar‖ + 3 * R_C + 1)
    0 < C₀ ∧ ∃! Z₀ : PhaseSpace d,
      phiZeroMap K φ h a₁ a₂ s₁ s₂ p₀ Z₀ = zStar ∧ ‖Z₀‖ ≤ C₀ / ε := by
  intro C₀; have hC₀_pos : 0 < C₀ := mul_pos (div_pos (by norm_num) hsin) (by positivity)
  let τ₁ := (a₁ : ℝ) * (h / 2) + s₁; let τ₂ := (a₂ : ℝ) * (h / 2) + s₂
  have hτ_pos : 0 < τ₂ - τ₁ := by dsimp [τ₁, τ₂]; linarith
  have hτ₁_nn : 0 ≤ τ₁ := add_nonneg (by positivity) hs₁.1
  have hτ₁₂_le : τ₁ ≤ τ₂ := by linarith
  have hτ₂K_le : τ₂ ≤ (K : ℝ) * h := stepTime_le_kh hh ha₂K hs₂.2
  have hZ₀_eq :
      phiZeroMap K φ h a₁ a₂ s₁ s₂ p₀ (zZeroSol (K := K) hsin hτ_pos p₀ zStar) = zStar := by
    rw [phiZeroMap_eq_mZero_add_jZero ha₁₂ ha₂K, zZeroSol]
    change mZeroMap φ h τ₁ τ₂ K p₀ + (jZeroEquiv (d := d) φ ((K : ℝ) * h) τ₁ τ₂ hsin hτ_pos)
      ((jZeroEquiv (d := d) φ ((K : ℝ) * h) τ₁ τ₂ hsin hτ_pos).symm
        (zStar - mZeroMap φ h τ₁ τ₂ K p₀)) = zStar
    rw [ContinuousLinearEquiv.apply_symm_apply]; abel
  have hZ₀_norm : ‖zZeroSol (K := K) hsin hτ_pos p₀ zStar‖ ≤ C₀ / ε := by
    have hτ₂_nn : 0 ≤ τ₂ := hτ₁_nn.trans hτ₁₂_le
    have hJinv := norm_jZeroEquiv_symm_le (d := d) (tEnd := (K : ℝ) * h) hsin hε hε1 hgap
      (sub_nonneg.mpr hτ₂K_le) (by dsimp [τ₂] at hτ₂_nn ⊢; linarith)
    have hcoeff := abs_three_seg_le φ τ₁ τ₂ ((K : ℝ) * h) hτ₁_nn hτ₁₂_le hτ₂K_le
    have hp1 := norm_fst_le_phase p₀; have hp2 := norm_snd_le_phase p₀
    have hM3 : ‖mZeroMap φ h τ₁ τ₂ K p₀‖ ≤ 3 * R_C := by
      rw [mZeroMap, norm_phase_eq_max]; refine max_le ?_ ?_
      · refine (norm_add_le _ _).trans ?_; rw [norm_smul, Real.norm_eq_abs]
        nlinarith [norm_nonneg p₀, norm_nonneg p₀.2]
      · rw [norm_smul, Real.norm_eq_abs, abs_pow]
        have := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_cos_le_one φ) 2
        nlinarith [norm_nonneg p₀, norm_nonneg p₀.2]
    have hrhs : ‖zStar - mZeroMap φ h τ₁ τ₂ K p₀‖ ≤ ‖zStar‖ + 3 * R_C + 1 :=
      (norm_sub_le _ _).trans (by linarith)
    dsimp only [zZeroSol]
    exact (((jZeroEquiv (d := d) φ ((K : ℝ) * h) τ₁ τ₂ hsin hτ_pos).symm :
        PhaseSpace d →L[ℝ] PhaseSpace d).le_opNorm _).trans
      ((mul_le_mul hJinv hrhs (norm_nonneg _) (by positivity)).trans_eq (by dsimp [C₀]; ring))
  refine ⟨hC₀_pos, zZeroSol (K := K) hsin hτ_pos p₀ zStar, ⟨hZ₀_eq, hZ₀_norm⟩,
    fun Z ⟨hZeq, _⟩ ↦ ?_⟩
  rw [phiZeroMap_eq_mZero_add_jZero ha₁₂ ha₂K] at hZeq
  exact (jZeroEquiv (d := d) φ ((K : ℝ) * h) τ₁ τ₂ hsin hτ_pos).eq_symm_apply.mpr (by
    change jZeroCLM φ ((K : ℝ) * h) τ₁ τ₂ Z = zStar - mZeroMap φ h τ₁ τ₂ K p₀; rw [← hZeq]; abel)

end Claim1

/-! ### 3. Transition-Matrix Propagation and Trajectory Boundedness -/

section PropagationAndCompactness
variable {d : ℕ}

/-- Product of deterministic linear half-step operators `eHalfLin m` for `i ≤ m < j`. -/
def halfLinProd (a₁ a₂ : ℕ) (φ h s₁ s₂ : ℝ) (i : ℕ) : ℕ → PhaseSpace d →L[ℝ] PhaseSpace d
  | 0 => ContinuousLinearMap.id ℝ (PhaseSpace d)
  | j + 1 =>
    if i ≤ j then (eHalfLin j a₁ a₂ φ h s₁ s₂).comp (halfLinProd a₁ a₂ φ h s₁ s₂ i j)
    else ContinuousLinearMap.id ℝ (PhaseSpace d)

private lemma halfLinProd_succ_of_le {a₁ a₂ : ℕ} {φ h s₁ s₂ : ℝ} {i j : ℕ} (hij : i ≤ j) :
    halfLinProd (d := d) a₁ a₂ φ h s₁ s₂ i (j + 1) =
      (eHalfLin j a₁ a₂ φ h s₁ s₂).comp (halfLinProd a₁ a₂ φ h s₁ s₂ i j) := by
  simp [halfLinProd, hij]

private lemma halfLinProd_of_le {a₁ a₂ : ℕ} {φ h s₁ s₂ : ℝ} {i j : ℕ} (hji : j ≤ i) :
    halfLinProd (d := d) a₁ a₂ φ h s₁ s₂ i j = ContinuousLinearMap.id ℝ (PhaseSpace d) := by
  cases j with
  | zero => rfl
  | succ j => rw [halfLinProd, ite_eq_right_iff.mpr (fun h ↦ by omega)]

private lemma norm_halfLinProd_le {a₁ a₂ : ℕ} {φ h s₁ s₂ : ℝ} (hh : 0 ≤ h)
    (hs₁ : s₁ ∈ Set.Icc 0 (h / 2)) (hs₂ : s₂ ∈ Set.Icc 0 (h / 2)) (i j : ℕ) :
    ‖halfLinProd (d := d) a₁ a₂ φ h s₁ s₂ i j‖ ≤ 1 + ((j - i : ℕ) : ℝ) * (h / 2) := by
  have hsh : ∃ α β : ℝ, halfLinProd (d := d) a₁ a₂ φ h s₁ s₂ i j = shearVelCLM α β ∧
      |α| ≤ ((j - i : ℕ) : ℝ) * (h / 2) ∧ |β| ≤ 1 := by
    induction j with
    | zero => exact ⟨0, 1, by simp [halfLinProd, shearVelCLM_zero_one]⟩
    | succ j ih =>
      by_cases hij : i ≤ j
      · obtain ⟨α, β, hsh, hα, hβ⟩ := ih
        rw [halfLinProd_succ_of_le hij, hsh, eHalfLin, shearVelCLM_comp]
        refine ⟨_, _, rfl, ?_, ?_⟩
        · have hα_j := abs_eHalfAlpha_le (a := j) (a₁ := a₁) (a₂ := a₂) (φ := φ) hh hs₁ hs₂
          have hcast : ((j + 1 - i : ℕ) : ℝ) = ((j - i : ℕ) : ℝ) + 1 := by
            rw [show j + 1 - i = (j - i) + 1 by omega]; push_cast; ring
          rw [hcast]; have hmul := mul_le_mul hα_j hβ (abs_nonneg _) (div_nonneg hh zero_le_two)
          refine (abs_add_le _ _).trans ?_; rw [abs_mul]; linarith
        · rw [abs_mul]
          exact (mul_le_mul (abs_eHalfBeta_le j a₁ a₂ φ) hβ (abs_nonneg _) zero_le_one).trans_eq
            (one_mul 1)
      · rw [halfLinProd_of_le (by omega : j + 1 ≤ i)]
        exact ⟨0, 1, shearVelCLM_zero_one.symm, by simp only [abs_zero]; positivity, by simp⟩
  obtain ⟨α, β, heq, hα, hβ⟩ := hsh; rw [heq]
  have hnn : 0 ≤ ((j - i : ℕ) : ℝ) * (h / 2) := by positivity
  exact (norm_shearVelCLM_le α β).trans (max_le (by linarith) (by linarith))

/-- Linear transition matrix `P_{n, k}` propagating a gradient kick at step `k < n` to `n`. -/
def propMat (a₁ a₂ : ℕ) (φ h s₁ s₂ : ℝ) (n k : ℕ) : PhaseSpace d →L[ℝ] PhaseSpace d :=
  halfLinProd a₁ a₂ φ h s₁ s₂ (2 * k + 1) (2 * n)

private lemma propMat_self (a₁ a₂ : ℕ) (φ h s₁ s₂ : ℝ) (k : ℕ) :
    propMat (d := d) a₁ a₂ φ h s₁ s₂ (k + 1) k = eHalfLin (2 * k + 1) a₁ a₂ φ h s₁ s₂ := by
  rw [propMat, show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
    halfLinProd_succ_of_le le_rfl, halfLinProd_of_le le_rfl, ContinuousLinearMap.comp_id]

private lemma propMat_succ {a₁ a₂ : ℕ} {φ h s₁ s₂ : ℝ} {k n : ℕ} (hkn : k < n) :
    propMat (d := d) a₁ a₂ φ h s₁ s₂ (n + 1) k =
      (eHalfLin (2 * n + 1) a₁ a₂ φ h s₁ s₂).comp
        ((eHalfLin (2 * n) a₁ a₂ φ h s₁ s₂).comp (propMat a₁ a₂ φ h s₁ s₂ n k)) := by
  rw [propMat, propMat, show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
    halfLinProd_succ_of_le (by omega), halfLinProd_succ_of_le (by omega)]

/-- Uniform operator norm bound `‖P_{n, k}‖ ≤ 1 + (K : ℝ) * h` for `n ≤ K`. -/
theorem norm_propMat_le {a₁ a₂ : ℕ} {φ h s₁ s₂ : ℝ} (hh : 0 ≤ h)
    (hs₁ : s₁ ∈ Set.Icc 0 (h / 2)) (hs₂ : s₂ ∈ Set.Icc 0 (h / 2)) {K n : ℕ} (hn : n ≤ K) (k : ℕ) :
    ‖propMat (d := d) a₁ a₂ φ h s₁ s₂ n k‖ ≤ 1 + (K : ℝ) * h := by
  rw [propMat]; refine (norm_halfLinProd_le hh hs₁ hs₂ _ _).trans ?_
  have h1 := mul_le_mul_of_nonneg_right
    (by exact_mod_cast (by omega : 2 * n - (2 * k + 1) ≤ 2 * K) :
      ((2 * n - (2 * k + 1) : ℕ) : ℝ) ≤ (2 * K : ℕ)) (div_nonneg hh zero_le_two)
  push_cast at h1; linarith

/-- Gradient evaluated at the half-step position `x_{k - 1/2}` (and `0` for `k ≥ K`). -/
def gradAtStep {K : ℕ} (U_seq : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (φ h : ℝ)
    (a₁ a₂ : ℕ) (s₁ s₂ : ℝ) (Z p₀ : PhaseSpace d) (k : ℕ) : EuclideanSpace ℝ (Fin d) :=
  if hk : k < K then gradient (U_seq ⟨k, hk⟩) (ebeHalfIter U_seq φ h a₁ a₂ s₁ s₂ Z p₀ k).1 else 0

private lemma bStep_eq_add_kick (U₀ : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ) (p : PhaseSpace d) :
    bStep U₀ h p = p - h • ((0 : EuclideanSpace ℝ (Fin d)), gradient U₀ p.1) := by
  rw [bStep_def]; apply Prod.ext <;> simp

/-- Exact transition-matrix decomposition for `y_n - y_n^0` (`n ≤ K`). -/
theorem ebeIter_sub_zero_eq {K : ℕ} (U_seq : Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (φ h : ℝ) (a₁ a₂ : ℕ) (s₁ s₂ : ℝ) (Z p₀ : PhaseSpace d) : ∀ {n : ℕ}, n ≤ K →
      ebeIter U_seq φ h a₁ a₂ s₁ s₂ Z p₀ n -
        ebeIter (K := K) (zeroPot K d) φ h a₁ a₂ s₁ s₂ Z p₀ n =
        - ∑ k ∈ Finset.range n, h • propMat a₁ a₂ φ h s₁ s₂ n k
          ((0 : EuclideanSpace ℝ (Fin d)), gradAtStep U_seq φ h a₁ a₂ s₁ s₂ Z p₀ k) := by
  intro n hn; induction n with
  | zero => simp
  | succ n ih =>
    have hn_lt : n < K := hn
    have hkick : bStep (U_seq ⟨n, hn_lt⟩) h
          (eHalfStep (2 * n) a₁ a₂ φ h s₁ s₂ Z (ebeIter U_seq φ h a₁ a₂ s₁ s₂ Z p₀ n)) =
        eHalfStep (2 * n) a₁ a₂ φ h s₁ s₂ Z (ebeIter U_seq φ h a₁ a₂ s₁ s₂ Z p₀ n) -
          h • ((0 : EuclideanSpace ℝ (Fin d)), gradAtStep U_seq φ h a₁ a₂ s₁ s₂ Z p₀ n) := by
      rw [bStep_eq_add_kick, ← ebeHalfIter_lt U_seq _ _ _ _ _ _ _ _ hn_lt, gradAtStep,
        dite_eq_left_of_eq_true (eq_true hn_lt)]
    rw [ebeIter_succ_lt (hk := hn_lt), ebeIter_succ_lt (U_seq := zeroPot K d) (hk := hn_lt),
      bStep_zero_potential, hkick]
    have hdiff : eHalfStep (2 * n + 1) a₁ a₂ φ h s₁ s₂ Z
          (eHalfStep (2 * n) a₁ a₂ φ h s₁ s₂ Z (ebeIter U_seq φ h a₁ a₂ s₁ s₂ Z p₀ n) -
            h • ((0 : EuclideanSpace ℝ (Fin d)), gradAtStep U_seq φ h a₁ a₂ s₁ s₂ Z p₀ n)) -
        eHalfStep (2 * n + 1) a₁ a₂ φ h s₁ s₂ Z (eHalfStep (2 * n) a₁ a₂ φ h s₁ s₂ Z
          (ebeIter (K := K) (zeroPot K d) φ h a₁ a₂ s₁ s₂ Z p₀ n)) =
        eHalfLin (2 * n + 1) a₁ a₂ φ h s₁ s₂ (eHalfLin (2 * n) a₁ a₂ φ h s₁ s₂
          (ebeIter U_seq φ h a₁ a₂ s₁ s₂ Z p₀ n -
            ebeIter (K := K) (zeroPot K d) φ h a₁ a₂ s₁ s₂ Z p₀ n)) -
          h • eHalfLin (2 * n + 1) a₁ a₂ φ h s₁ s₂
            ((0 : EuclideanSpace ℝ (Fin d)), gradAtStep U_seq φ h a₁ a₂ s₁ s₂ Z p₀ n) := by
      simp only [eHalfStep_eq_lin_add_shift, map_add, map_sub, map_smul]; abel
    rw [hdiff, ih hn_lt.le, map_neg, map_neg, map_sum, map_sum, Finset.sum_range_succ,
      propMat_self]; simp only [map_smul]; rw [sub_eq_add_neg, ← neg_add]; congr 2
    exact Finset.sum_congr rfl fun k hk ↦ by rw [propMat_succ (Finset.mem_range.mp hk)]; rfl

private lemma norm_halfStepIter_fst_le {φ h s₁ s₂ ε R_C C₀ : ℝ} {K a₁ a₂ m : ℕ}
    (hh : 0 ≤ h) (hε : 0 < ε) (hε1 : ε ≤ 1) (ha₁₂ : a₁ < a₂)
    (hs₁ : s₁ ∈ Set.Icc 0 (h / 2)) (hs₂ : s₂ ∈ Set.Icc 0 (h / 2))
    (hKh : (K : ℝ) * h ≤ 2 * ε) (hm : m ≤ 2 * K) (hC₀ : 0 ≤ C₀)
    {p₀ Z : PhaseSpace d} (hp₀ : ‖p₀‖ ≤ R_C) (hZ : ‖Z‖ ≤ 2 * C₀ / ε) :
    ‖(halfStepIter φ h a₁ a₂ s₁ s₂ Z p₀ m).1‖ ≤ 3 * R_C + 8 * C₀ := by
  rw [halfStepIter_formula ha₁₂]
  set τ₁ := (a₁ : ℝ) * (h / 2) + s₁; set τ₂ := (a₂ : ℝ) * (h / 2) + s₂
  set tm := (m : ℝ) * (h / 2)
  have hp1 := (norm_fst_le_phase p₀).trans hp₀; have hp2 := (norm_snd_le_phase p₀).trans hp₀
  have hZ1 := (norm_fst_le_phase Z).trans hZ; have hZ2 := (norm_snd_le_phase Z).trans hZ
  have htm_nn : 0 ≤ tm := by positivity
  have htm_le : tm ≤ 2 * ε := by
    have h1 := mul_le_mul_of_nonneg_right
      (by exact_mod_cast hm : (m : ℝ) ≤ (2 * K : ℕ)) (div_nonneg hh zero_le_two)
    dsimp only [tm]; linarith [show ((2 * K : ℕ) : ℝ) * (h / 2) = (K : ℝ) * h by push_cast; ring]
  have htm2 : tm ≤ 2 := by linarith
  have hτ₁_nn : 0 ≤ τ₁ := add_nonneg (by positivity) hs₁.1
  have hτ₁₂ : τ₁ ≤ τ₂ := stepTime_le_of_lt hh ha₁₂ hs₁.2 hs₂.1
  have hZmul : (2 * ε) * (2 * C₀ / ε) = 4 * C₀ := by field_simp [hε.ne']; ring
  split_ifs with h1 h2
  · refine (norm_add_le _ _).trans ?_; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg htm_nn]
    nlinarith [norm_nonneg p₀.2]
  · have hτ₁_tm : τ₁ ≤ tm := stepTime_le_of_not_le hh h1 hs₁.2
    have hca : |τ₁ + Real.cos φ * (tm - τ₁)| ≤ 2 :=
      (by simpa using abs_two_seg_le φ 0 τ₁ tm hτ₁_nn hτ₁_tm :
        |τ₁ + Real.cos φ * (tm - τ₁)| ≤ tm).trans htm2
    have hcz : |Real.sin φ * (tm - τ₁)| ≤ 2 * ε := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hτ₁_tm)]
      nlinarith [Real.abs_sin_le_one φ, sub_nonneg.mpr hτ₁_tm]
    refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hZterm : |Real.sin φ * (tm - τ₁)| * ‖Z.1‖ ≤ 4 * C₀ :=
      hZmul ▸ mul_le_mul hcz hZ1 (norm_nonneg _) (by positivity)
    nlinarith [norm_nonneg p₀.2]
  · have hτ₂_tm : τ₂ ≤ tm := stepTime_le_of_not_le hh h2 hs₂.2
    have hca := (abs_three_seg_le φ τ₁ τ₂ tm hτ₁_nn hτ₁₂ hτ₂_tm).trans htm2
    have hcz1 := (abs_two_seg_le φ τ₁ τ₂ tm hτ₁₂ hτ₂_tm).trans (by linarith : tm - τ₁ ≤ 2 * ε)
    have hcz2 : |tm - τ₂| ≤ 2 * ε := by rw [abs_of_nonneg (sub_nonneg.mpr hτ₂_tm)]; linarith
    have hZpart : ‖Real.sin φ • (((τ₂ - τ₁) + Real.cos φ * (tm - τ₂)) • Z.1 +
        (tm - τ₂) • Z.2)‖ ≤ 8 * C₀ := by
      rw [norm_smul, Real.norm_eq_abs]
      refine (mul_le_mul (Real.abs_sin_le_one φ) ((norm_add_le _ _).trans_eq (by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs])) (norm_nonneg _)
        zero_le_one).trans ?_
      linarith [mul_le_mul hcz1 hZ1 (norm_nonneg _) (by positivity),
        mul_le_mul hcz2 hZ2 (norm_nonneg _) (by positivity)]
    refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
    rw [norm_smul, Real.norm_eq_abs]; nlinarith [norm_nonneg p₀.2]

private lemma norm_gradAtStep_le {K a₁ a₂ j : ℕ} {U_seq : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {φ h s₁ s₂ L G₀ : ℝ}
    (hU_lip : ∀ k x y, ‖gradient (U_seq k) x - gradient (U_seq k) y‖ ≤ L * ‖x - y‖)
    (hU_zero : ∀ k, ‖gradient (U_seq k) 0‖ ≤ G₀) (Z p₀ : PhaseSpace d) (hjK : j < K) :
    ‖((0 : EuclideanSpace ℝ (Fin d)), gradAtStep U_seq φ h a₁ a₂ s₁ s₂ Z p₀ j)‖ ≤
      L * ‖(ebeHalfIter U_seq φ h a₁ a₂ s₁ s₂ Z p₀ j).1‖ + G₀ := by
  rw [norm_phase_eq_max, norm_zero, max_eq_right (norm_nonneg _), gradAtStep,
    dite_eq_left_of_eq_true (eq_true hjK)]
  have h1 := norm_add_le (gradient (U_seq ⟨j, hjK⟩)
    (ebeHalfIter U_seq φ h a₁ a₂ s₁ s₂ Z p₀ j).1 - gradient (U_seq ⟨j, hjK⟩) 0)
    (gradient (U_seq ⟨j, hjK⟩) 0)
  have h2 := hU_lip ⟨j, hjK⟩ (ebeHalfIter U_seq φ h a₁ a₂ s₁ s₂ Z p₀ j).1 0
  rw [sub_add_cancel] at h1; rw [sub_zero] at h2; linarith [hU_zero ⟨j, hjK⟩]

/-- Uniform trajectory bound on half-step positions `‖x_{k-1/2}‖ ≤ R_traj` for `k < K`. -/
theorem norm_ebeHalfIter_fst_le {K a₁ a₂ : ℕ} {U_seq : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {φ h s₁ s₂ ε R_C C₀ L G₀ : ℝ}
    (hh : 0 ≤ h) (hε : 0 < ε) (hε1 : ε ≤ 1) (ha₁₂ : a₁ < a₂)
    (hs₁ : s₁ ∈ Set.Icc 0 (h / 2)) (hs₂ : s₂ ∈ Set.Icc 0 (h / 2))
    (hKh : (K : ℝ) * h ≤ 2 * ε) (hR_C : 0 ≤ R_C) (hC₀ : 0 ≤ C₀) (hL : 0 ≤ L) (hG₀ : 0 ≤ G₀)
    (hU_lip : ∀ k x y, ‖gradient (U_seq k) x - gradient (U_seq k) y‖ ≤ L * ‖x - y‖)
    (hU_zero : ∀ k, ‖gradient (U_seq k) 0‖ ≤ G₀)
    {p₀ Z : PhaseSpace d} (hp₀ : ‖p₀‖ ≤ R_C) (hZ : ‖Z‖ ≤ 2 * C₀ / ε) : ∀ {k : ℕ}, k < K →
      ‖(ebeHalfIter U_seq φ h a₁ a₂ s₁ s₂ Z p₀ k).1‖ ≤
        (3 * R_C + 8 * C₀ + 6 * G₀) * Real.exp (6 * L) := by
  let u : ℕ → ℝ := fun k ↦ if k < K then ‖(ebeHalfIter U_seq φ h a₁ a₂ s₁ s₂ Z p₀ k).1‖ else 0
  let A : ℝ := 3 * R_C + 8 * C₀ + 6 * G₀; let B : ℝ := 3 * L * h
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  have hu : ∀ n ≤ K, u n ≤ A + B * ∑ j ∈ Finset.range n, u j := fun n hn ↦ by
    by_cases hn_lt : n < K
    · dsimp only [u]; rw [ite_eq_left_iff.mpr (fun hnot ↦ (hnot hn_lt).elim)]
      have h0 : ‖(ebeHalfIter (K := K) (zeroPot K d) φ h a₁ a₂ s₁ s₂ Z p₀ n).1‖ ≤
          3 * R_C + 8 * C₀ := by
        rw [ebeHalfIter_zero_eq_halfStepIter K _ _ _ _ _ _ _ _ hn_lt]
        exact norm_halfStepIter_fst_le hh hε hε1 ha₁₂ hs₁ hs₂ hKh (by omega) hC₀ hp₀ hZ
      have hsub : ‖ebeHalfIter U_seq φ h a₁ a₂ s₁ s₂ Z p₀ n -
            ebeHalfIter (K := K) (zeroPot K d) φ h a₁ a₂ s₁ s₂ Z p₀ n‖ ≤
          ∑ j ∈ Finset.range n, (h * 3) * (L * u j + G₀) := by
        rw [ebeHalfIter_lt (hk := hn_lt), ebeHalfIter_lt (U_seq := zeroPot K d) (hk := hn_lt),
          eHalfStep_eq_lin_add_shift, eHalfStep_eq_lin_add_shift,
          show ∀ a b c : PhaseSpace d, (a + c) - (b + c) = a - b from fun _ _ _ ↦ by abel,
          ← map_sub, ebeIter_sub_zero_eq U_seq φ h a₁ a₂ s₁ s₂ Z p₀ hn_lt.le,
          map_neg, map_sum, norm_neg]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
        have hjK : j < K := (Finset.mem_range.mp hj).trans hn_lt
        rw [map_smul, norm_smul, Real.norm_of_nonneg hh, propMat,
          ← ContinuousLinearMap.comp_apply,
          ← halfLinProd_succ_of_le (by have := Finset.mem_range.mp hj; omega : 2 * j + 1 ≤ 2 * n)]
        have hP : ‖halfLinProd (d := d) a₁ a₂ φ h s₁ s₂ (2 * j + 1) (2 * n + 1)‖ ≤ 3 := by
          refine (norm_halfLinProd_le hh hs₁ hs₂ _ _).trans ?_
          have h1 := mul_le_mul_of_nonneg_right
            (by exact_mod_cast (by omega : 2 * n + 1 - (2 * j + 1) ≤ 2 * K) :
              ((2 * n + 1 - (2 * j + 1) : ℕ) : ℝ) ≤ (2 * K : ℕ)) (div_nonneg hh zero_le_two)
          linarith [show ((2 * K : ℕ) : ℝ) * (h / 2) = (K : ℝ) * h by push_cast; ring]
        have hg : ‖((0 : EuclideanSpace ℝ (Fin d)), gradAtStep U_seq φ h a₁ a₂ s₁ s₂ Z p₀ j)‖ ≤
            L * u j + G₀ := by
          simpa [u, hjK] using norm_gradAtStep_le (a₁ := a₁) (a₂ := a₂) (φ := φ) (h := h)
            (s₁ := s₁) (s₂ := s₂) hU_lip hU_zero Z p₀ hjK
        exact (mul_le_mul_of_nonneg_left (((halfLinProd a₁ a₂ φ h s₁ s₂ _ _).le_opNorm _).trans
          (mul_le_mul hP hg (norm_nonneg _) zero_le_three)) hh).trans_eq (by ring)
      have hnh : (n : ℝ) * h ≤ 2 :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hn : (n : ℝ) ≤ K) hh).trans (by linarith)
      have hsplit : ∑ j ∈ Finset.range n, (h * 3) * (L * u j + G₀) =
          3 * ((n : ℝ) * h) * G₀ + B * ∑ j ∈ Finset.range n, u j := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]; dsimp only [B]; ring
      have htri : ‖(ebeHalfIter U_seq φ h a₁ a₂ s₁ s₂ Z p₀ n).1‖ ≤
          ‖(ebeHalfIter (K := K) (zeroPot K d) φ h a₁ a₂ s₁ s₂ Z p₀ n).1‖ +
            ‖ebeHalfIter U_seq φ h a₁ a₂ s₁ s₂ Z p₀ n -
              ebeHalfIter (K := K) (zeroPot K d) φ h a₁ a₂ s₁ s₂ Z p₀ n‖ := by
        have h1 := norm_add_le (ebeHalfIter (K := K) (zeroPot K d) φ h a₁ a₂ s₁ s₂ Z p₀ n).1
          (ebeHalfIter U_seq φ h a₁ a₂ s₁ s₂ Z p₀ n -
            ebeHalfIter (K := K) (zeroPot K d) φ h a₁ a₂ s₁ s₂ Z p₀ n).1
        rw [← Prod.fst_add, add_sub_cancel] at h1
        exact h1.trans (add_le_add le_rfl (norm_fst_le_phase _))
      linarith [show 3 * ((n : ℝ) * h) * G₀ ≤ 6 * G₀ by nlinarith]
    · dsimp only [u]; rw [ite_eq_right_iff.mpr (fun h ↦ (hn_lt h).elim)]
      exact add_nonneg hA
        (mul_nonneg hB (Finset.sum_nonneg fun j _ ↦ by split_ifs <;> positivity))
  intro k hk; have hgron := discrete_gronwall_exp_le hA hB hu k hk.le
  rw [show u k = ‖(ebeHalfIter U_seq φ h a₁ a₂ s₁ s₂ Z p₀ k).1‖ by
    dsimp only [u]; rw [ite_eq_left_iff.mpr (fun hnot ↦ (hnot hk).elim)]] at hgron
  refine hgron.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA)
  have hkh_le : h * (k : ℝ) ≤ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le : (k : ℝ) ≤ K) hh]
  calc B * (k : ℝ) = (3 * L) * (h * (k : ℝ)) := by dsimp only [B]; ring
    _ ≤ 6 * L := by nlinarith

/-- Perturbation bound `‖y_n - y_n^0‖ ≤ 3 * (n * h) * (L * R_traj + G₀)` for `n ≤ K`. -/
theorem norm_ebeIter_sub_zero_le {K a₁ a₂ : ℕ} {U_seq : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {φ h s₁ s₂ ε R_C C₀ L G₀ : ℝ}
    (hh : 0 ≤ h) (hε : 0 < ε) (hε1 : ε ≤ 1) (ha₁₂ : a₁ < a₂)
    (hs₁ : s₁ ∈ Set.Icc 0 (h / 2)) (hs₂ : s₂ ∈ Set.Icc 0 (h / 2))
    (hKh : (K : ℝ) * h ≤ 2 * ε) (hR_C : 0 ≤ R_C) (hC₀ : 0 ≤ C₀) (hL : 0 ≤ L) (hG₀ : 0 ≤ G₀)
    (hU_lip : ∀ k x y, ‖gradient (U_seq k) x - gradient (U_seq k) y‖ ≤ L * ‖x - y‖)
    (hU_zero : ∀ k, ‖gradient (U_seq k) 0‖ ≤ G₀)
    {p₀ Z : PhaseSpace d} (hp₀ : ‖p₀‖ ≤ R_C) (hZ : ‖Z‖ ≤ 2 * C₀ / ε) : ∀ {n : ℕ}, n ≤ K →
      ‖ebeIter U_seq φ h a₁ a₂ s₁ s₂ Z p₀ n -
          ebeIter (K := K) (zeroPot K d) φ h a₁ a₂ s₁ s₂ Z p₀ n‖ ≤
        3 * ((n : ℝ) * h) * (L * ((3 * R_C + 8 * C₀ + 6 * G₀) * Real.exp (6 * L)) + G₀) := by
  intro n hn; set R_traj := (3 * R_C + 8 * C₀ + 6 * G₀) * Real.exp (6 * L)
  rw [ebeIter_sub_zero_eq U_seq φ h a₁ a₂ s₁ s₂ Z p₀ hn, norm_neg]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ k ∈ Finset.range n,
      ‖h • propMat (d := d) a₁ a₂ φ h s₁ s₂ n k
          ((0 : EuclideanSpace ℝ (Fin d)), gradAtStep U_seq φ h a₁ a₂ s₁ s₂ Z p₀ k)‖ ≤
        3 * h * (L * R_traj + G₀) := fun k hk ↦ by
    have hkK : k < K := (Finset.mem_range.mp hk).trans_le hn
    rw [norm_smul, Real.norm_of_nonneg hh]
    have hP := (norm_propMat_le (d := d) (a₁ := a₁) (a₂ := a₂) (φ := φ)
      hh hs₁ hs₂ hn k).trans (by linarith [hKh, hε1] : 1 + (K : ℝ) * h ≤ 3)
    have htraj := norm_ebeHalfIter_fst_le (φ := φ) hh hε hε1 ha₁₂ hs₁ hs₂ hKh hR_C hC₀ hL hG₀
      hU_lip hU_zero hp₀ hZ hkK
    have hg : ‖((0 : EuclideanSpace ℝ (Fin d)), gradAtStep U_seq φ h a₁ a₂ s₁ s₂ Z p₀ k)‖ ≤
        L * R_traj + G₀ := (norm_gradAtStep_le (a₁ := a₁) (a₂ := a₂) (φ := φ) (h := h)
      (s₁ := s₁) (s₂ := s₂) hU_lip hU_zero Z p₀ hkK).trans
      (add_le_add (mul_le_mul_of_nonneg_left htraj hL) le_rfl)
    exact (mul_le_mul_of_nonneg_left (((propMat a₁ a₂ φ h s₁ s₂ n k).le_opNorm _).trans
      (mul_le_mul hP hg (norm_nonneg _) zero_le_three)) hh).trans_eq (by ring)
  refine (Finset.sum_le_sum hterm).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- Perturbation bound `‖Φ(Z₀) - z_*‖ ≤ C_U * (ε + h₀)` at the zero-force solution `Z₀`. -/
theorem norm_phiMap_zZero_sub_le {K a₁ a₂ : ℕ}
    {U_seq : Fin K → EuclideanSpace ℝ (Fin d) → ℝ} {φ h s₁ s₂ ε h₀ R_C C₀ L G₀ : ℝ}
    (hh : 0 ≤ h) (hε : 0 < ε) (hε1 : ε ≤ 1) (ha₁₂ : a₁ < a₂)
    (hs₁ : s₁ ∈ Set.Icc 0 (h / 2)) (hs₂ : s₂ ∈ Set.Icc 0 (h / 2))
    (hKh : (K : ℝ) * h ≤ ε + h₀) (hKh2 : (K : ℝ) * h ≤ 2 * ε)
    (hR_C : 0 ≤ R_C) (hC₀ : 0 ≤ C₀) (hL : 0 ≤ L) (hG₀ : 0 ≤ G₀)
    (hU_lip : ∀ k x y, ‖gradient (U_seq k) x - gradient (U_seq k) y‖ ≤ L * ‖x - y‖)
    (hU_zero : ∀ k, ‖gradient (U_seq k) 0‖ ≤ G₀)
    {p₀ Z₀ zStar : PhaseSpace d} (hp₀ : ‖p₀‖ ≤ R_C) (hZ₀_norm : ‖Z₀‖ ≤ C₀ / ε)
    (hZ₀_eq : phiZeroMap K φ h a₁ a₂ s₁ s₂ p₀ Z₀ = zStar) :
    ‖phiMap U_seq φ h a₁ a₂ s₁ s₂ p₀ Z₀ - zStar‖ ≤
      3 * (L * ((3 * R_C + 8 * C₀ + 6 * G₀) * Real.exp (6 * L)) + G₀) * (ε + h₀) := by
  have hZ2 : ‖Z₀‖ ≤ 2 * C₀ / ε :=
    hZ₀_norm.trans (by rw [div_le_div_iff_of_pos_right hε]; linarith)
  have hsub := norm_ebeIter_sub_zero_le (φ := φ) hh hε hε1 ha₁₂ hs₁ hs₂ hKh2 hR_C hC₀ hL hG₀
    hU_lip hU_zero hp₀ hZ2 (n := K) le_rfl
  rw [← phiMap, ← phiZeroMap, hZ₀_eq] at hsub
  nlinarith [show 0 ≤ L * ((3 * R_C + 8 * C₀ + 6 * G₀) * Real.exp (6 * L)) + G₀ by positivity]

end PropagationAndCompactness

/-! ### 4. Claim 2: Fréchet Derivatives, Discrete Gronwall Sensitivity, and Determinants -/

section Claim2
variable {d : ℕ}

/-- Fréchet derivative of `bStep U₀ h` at `p : PhaseSpace d`. -/
def bStepFDeriv (U₀ : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ) (p : PhaseSpace d) :
    PhaseSpace d →L[ℝ] PhaseSpace d :=
  (fstCLM d).prod (sndCLM d - h • ((fderiv ℝ (gradient U₀) p.1).comp (fstCLM d)))

/-- Pointwise evaluation of `bStepFDeriv`. -/
@[simp] theorem bStepFDeriv_apply (U₀ : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (p dp : PhaseSpace d) :
    bStepFDeriv U₀ h p dp = (dp.1, dp.2 - h • fderiv ℝ (gradient U₀) p.1 dp.1) := by rfl

private lemma hasFDerivAt_bStep {U₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hU : ContDiff ℝ 2 U₀)
    (h : ℝ) (p : PhaseSpace d) : HasFDerivAt (bStep U₀ h) (bStepFDeriv U₀ h p) p :=
  have hg : Differentiable ℝ (gradient U₀) :=
    (hU.gradient_right (m := 1) le_rfl).differentiable one_ne_zero
  hasFDerivAt_fst.prodMk
    (hasFDerivAt_snd.sub (((hg p.1).hasFDerivAt.comp p hasFDerivAt_fst).const_smul h))

private lemma hasFDerivAt_eHalfStep_comp {g : PhaseSpace d → PhaseSpace d}
    {Dg : PhaseSpace d →L[ℝ] PhaseSpace d} {Z : PhaseSpace d}
    (hg : HasFDerivAt g Dg Z) (a a₁ a₂ : ℕ) (φ h s₁ s₂ : ℝ) :
    HasFDerivAt (fun Z' ↦ eHalfStep a a₁ a₂ φ h s₁ s₂ Z' (g Z'))
      ((eHalfLin a a₁ a₂ φ h s₁ s₂).comp Dg + eHalfShift a a₁ a₂ φ h s₁ s₂) Z := by
  rw [show (fun Z' ↦ eHalfStep a a₁ a₂ φ h s₁ s₂ Z' (g Z')) =
    fun Z' ↦ eHalfLin a a₁ a₂ φ h s₁ s₂ (g Z') + eHalfShift a a₁ a₂ φ h s₁ s₂ Z' from
    funext fun Z' ↦ eHalfStep_eq_lin_add_shift a a₁ a₂ φ h s₁ s₂ Z' (g Z')]
  exact ((eHalfLin a a₁ a₂ φ h s₁ s₂).hasFDerivAt.comp Z hg).add
    (eHalfShift a a₁ a₂ φ h s₁ s₂).hasFDerivAt

/-- Recursive Fréchet derivative `D_Z y_n` of `Z ↦ ebeIter ... Z p₀ n`. -/
def dEbeIter {K : ℕ} (U_seq : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (φ h : ℝ)
    (a₁ a₂ : ℕ) (s₁ s₂ : ℝ) (p₀ Z : PhaseSpace d) : ℕ → PhaseSpace d →L[ℝ] PhaseSpace d
  | 0 => 0
  | k + 1 => if hk : k < K then
      (eHalfLin (2 * k + 1) a₁ a₂ φ h s₁ s₂).comp
        ((bStepFDeriv (U_seq ⟨k, hk⟩) h (ebeHalfIter U_seq φ h a₁ a₂ s₁ s₂ Z p₀ k)).comp
          ((eHalfLin (2 * k) a₁ a₂ φ h s₁ s₂).comp (dEbeIter U_seq φ h a₁ a₂ s₁ s₂ p₀ Z k) +
            eHalfShift (2 * k) a₁ a₂ φ h s₁ s₂)) + eHalfShift (2 * k + 1) a₁ a₂ φ h s₁ s₂
    else dEbeIter U_seq φ h a₁ a₂ s₁ s₂ p₀ Z k

/-- Recursive Fréchet derivative `D_Z y_{k - 1/2}` of `Z ↦ ebeHalfIter ... Z p₀ k`. -/
def dEbeHalfIter {K : ℕ} (U_seq : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (φ h : ℝ)
    (a₁ a₂ : ℕ) (s₁ s₂ : ℝ) (p₀ Z : PhaseSpace d) (k : ℕ) : PhaseSpace d →L[ℝ] PhaseSpace d :=
  if k < K then (eHalfLin (2 * k) a₁ a₂ φ h s₁ s₂).comp (dEbeIter U_seq φ h a₁ a₂ s₁ s₂ p₀ Z k) +
      eHalfShift (2 * k) a₁ a₂ φ h s₁ s₂
  else dEbeIter U_seq φ h a₁ a₂ s₁ s₂ p₀ Z k

/-- Fréchet derivative `D_Z Φ(Z)` of `phiMap U_seq φ h a₁ a₂ s₁ s₂ p₀`. -/
def dPhiMap {K : ℕ} (U_seq : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (φ h : ℝ)
    (a₁ a₂ : ℕ) (s₁ s₂ : ℝ) (p₀ Z : PhaseSpace d) : PhaseSpace d →L[ℝ] PhaseSpace d :=
  dEbeIter U_seq φ h a₁ a₂ s₁ s₂ p₀ Z K

private lemma hasFDerivAt_ebeIter {K : ℕ} {U_seq : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    (hU : ∀ k, ContDiff ℝ 2 (U_seq k)) (φ h : ℝ) (a₁ a₂ : ℕ) (s₁ s₂ : ℝ)
    (p₀ Z : PhaseSpace d) (n : ℕ) :
    HasFDerivAt (fun Z' ↦ ebeIter U_seq φ h a₁ a₂ s₁ s₂ Z' p₀ n)
      (dEbeIter U_seq φ h a₁ a₂ s₁ s₂ p₀ Z n) Z := by
  induction n with
  | zero => exact hasFDerivAt_const p₀ Z
  | succ k ih =>
    by_cases hk : k < K
    · have h1 := hasFDerivAt_eHalfStep_comp ih (2 * k) a₁ a₂ φ h s₁ s₂
      have h2 := (hasFDerivAt_bStep (hU ⟨k, hk⟩) h
        (eHalfStep (2 * k) a₁ a₂ φ h s₁ s₂ Z (ebeIter U_seq φ h a₁ a₂ s₁ s₂ Z p₀ k))).comp Z h1
      convert hasFDerivAt_eHalfStep_comp h2 (2 * k + 1) a₁ a₂ φ h s₁ s₂ using 1
      · funext Z'; exact ebeIter_succ_lt U_seq φ h a₁ a₂ s₁ s₂ Z' p₀ hk
      · simp [dEbeIter, hk, ebeHalfIter_lt]
    · convert ih using 1; · funext Z'; simp [ebeIter, hk]
      · simp [dEbeIter, hk]

private lemma hasFDerivAt_ebeHalfIter {K : ℕ} {U_seq : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    (hU : ∀ k, ContDiff ℝ 2 (U_seq k)) (φ h : ℝ) (a₁ a₂ : ℕ) (s₁ s₂ : ℝ)
    (p₀ Z : PhaseSpace d) (k : ℕ) :
    HasFDerivAt (fun Z' ↦ ebeHalfIter U_seq φ h a₁ a₂ s₁ s₂ Z' p₀ k)
      (dEbeHalfIter U_seq φ h a₁ a₂ s₁ s₂ p₀ Z k) Z := by
  by_cases hk : k < K
  · convert hasFDerivAt_eHalfStep_comp (hasFDerivAt_ebeIter hU φ h a₁ a₂ s₁ s₂ p₀ Z k)
      (2 * k) a₁ a₂ φ h s₁ s₂ using 1
    · funext Z'; exact ebeHalfIter_lt U_seq φ h a₁ a₂ s₁ s₂ Z' p₀ hk
    · simp [dEbeHalfIter, hk]
  · convert hasFDerivAt_ebeIter hU φ h a₁ a₂ s₁ s₂ p₀ Z k using 1
    · funext Z'; simp [ebeHalfIter, hk]
    · simp [dEbeHalfIter, hk]

/-- Fréchet differentiability of `phiMap U_seq φ h a₁ a₂ s₁ s₂ p₀` at every `Z`. -/
theorem hasFDerivAt_phiMap {K : ℕ} {U_seq : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    (hU : ∀ k, ContDiff ℝ 2 (U_seq k)) (φ h : ℝ) (a₁ a₂ : ℕ) (s₁ s₂ : ℝ) (p₀ Z : PhaseSpace d) :
    HasFDerivAt (phiMap U_seq φ h a₁ a₂ s₁ s₂ p₀) (dPhiMap U_seq φ h a₁ a₂ s₁ s₂ p₀ Z) Z :=
  hasFDerivAt_ebeIter hU φ h a₁ a₂ s₁ s₂ p₀ Z K

private lemma dPhiZeroMap_eq_jZeroCLM {φ h s₁ s₂ : ℝ} {K a₁ a₂ : ℕ}
    (ha₁₂ : a₁ < a₂) (ha₂K : a₂ < 2 * K) (p₀ Z : PhaseSpace d) :
    dPhiMap (K := K) (zeroPot K d) φ h a₁ a₂ s₁ s₂ p₀ Z =
      jZeroCLM φ ((K : ℝ) * h) ((a₁ : ℝ) * (h / 2) + s₁) ((a₂ : ℝ) * (h / 2) + s₂) := by
  have hd1 := hasFDerivAt_phiMap (K := K) (U_seq := zeroPot K d)
    (fun _ ↦ contDiff_const) φ h a₁ a₂ s₁ s₂ p₀ Z
  have hd2 : HasFDerivAt (phiZeroMap K φ h a₁ a₂ s₁ s₂ p₀)
      (jZeroCLM φ ((K : ℝ) * h) ((a₁ : ℝ) * (h / 2) + s₁) ((a₂ : ℝ) * (h / 2) + s₂)) Z := by
    convert ((jZeroCLM φ ((K : ℝ) * h) ((a₁ : ℝ) * (h / 2) + s₁)
      ((a₂ : ℝ) * (h / 2) + s₂)).hasFDerivAt).const_add
      (mZeroMap φ h ((a₁ : ℝ) * (h / 2) + s₁) ((a₂ : ℝ) * (h / 2) + s₂) K p₀) using 1
    funext Z'; exact phiZeroMap_eq_mZero_add_jZero ha₁₂ ha₂K p₀ Z'
  exact hd1.unique hd2

private lemma norm_dPhiZero_fst_half_le {φ h s₁ s₂ : ℝ} {K a₁ a₂ : ℕ}
    (hh : 0 ≤ h) (ha₁₂ : a₁ < a₂) (hs₁ : s₁ ∈ Set.Icc 0 (h / 2)) (hs₂ : s₂ ∈ Set.Icc 0 (h / 2))
    (p₀ Z : PhaseSpace d) {k : ℕ} (hk : k < K) :
    ‖(fstCLM d).comp (dEbeHalfIter (K := K) (zeroPot K d) φ h a₁ a₂ s₁ s₂ p₀ Z k)‖ ≤
      2 * ((K : ℝ) * h) := by
  set τ₁ := (a₁ : ℝ) * (h / 2) + s₁; set τ₂ := (a₂ : ℝ) * (h / 2) + s₂
  set tm := ((2 * k + 1 : ℕ) : ℝ) * (h / 2)
  have htm_le : tm ≤ (K : ℝ) * h := by
    simpa [tm] using stepTime_le_kh hh (by omega : 2 * k + 1 < 2 * K) (div_nonneg hh zero_le_two)
  have hτ₁_nn : 0 ≤ τ₁ := add_nonneg (by positivity) hs₁.1
  have hτ₁₂ : τ₁ ≤ τ₂ := stepTime_le_of_lt hh ha₁₂ hs₁.2 hs₂.1
  have hd_lhs : HasFDerivAt
      (fun Z' ↦ (ebeHalfIter (K := K) (zeroPot K d) φ h a₁ a₂ s₁ s₂ Z' p₀ k).1)
      ((fstCLM d).comp (dEbeHalfIter (K := K) (zeroPot K d) φ h a₁ a₂ s₁ s₂ p₀ Z k)) Z :=
    hasFDerivAt_fst.comp Z (hasFDerivAt_ebeHalfIter (K := K) (U_seq := zeroPot K d)
      (fun _ ↦ contDiff_const) φ h a₁ a₂ s₁ s₂ p₀ Z k)
  have hsin1 := Real.abs_sin_le_one φ
  by_cases hm1 : 2 * k + 1 ≤ a₁
  · have hd_rhs : HasFDerivAt
        (fun Z' ↦ (ebeHalfIter (K := K) (zeroPot K d) φ h a₁ a₂ s₁ s₂ Z' p₀ k).1)
        (0 : PhaseSpace d →L[ℝ] EuclideanSpace ℝ (Fin d)) Z := by
      convert hasFDerivAt_const (p₀.1 + tm • p₀.2) Z using 1
      funext Z'; rw [ebeHalfIter_zero_eq_halfStepIter K _ _ _ _ _ _ _ _ hk,
        halfStepIter_formula ha₁₂, ite_eq_left_iff.mpr (fun hnot ↦ (hnot hm1).elim)]
    rw [hd_lhs.unique hd_rhs, norm_zero]; positivity
  · have hτ₁_tm : τ₁ ≤ tm := stepTime_le_of_not_le hh hm1 hs₁.2
    by_cases hm2 : 2 * k + 1 ≤ a₂
    · let L₁ : PhaseSpace d →L[ℝ] EuclideanSpace ℝ (Fin d) := (Real.sin φ * (tm - τ₁)) • fstCLM d
      have hd_rhs : HasFDerivAt
          (fun Z' ↦ (ebeHalfIter (K := K) (zeroPot K d) φ h a₁ a₂ s₁ s₂ Z' p₀ k).1) L₁ Z := by
        convert L₁.hasFDerivAt.const_add (p₀.1 + (τ₁ + Real.cos φ * (tm - τ₁)) • p₀.2) using 1
        funext Z'; rw [ebeHalfIter_zero_eq_halfStepIter K _ _ _ _ _ _ _ _ hk,
          halfStepIter_formula ha₁₂, ite_eq_right_iff.mpr (fun h ↦ (hm1 h).elim),
          ite_eq_left_iff.mpr (fun hnot ↦ (hnot hm2).elim)]; rfl
      rw [hd_lhs.unique hd_rhs]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun W ↦ ?_
      dsimp only [L₁]; rw [smul_apply, ContinuousLinearMap.coe_fst', norm_smul,
        Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr hτ₁_tm)]
      have hcoef : |Real.sin φ| * (tm - τ₁) ≤ 2 * ((K : ℝ) * h) := by
        nlinarith [sub_nonneg.mpr hτ₁_tm]
      exact (mul_le_mul hcoef (norm_fst_le_phase W) (norm_nonneg _) (by positivity))
    · have hτ₂_tm : τ₂ ≤ tm := stepTime_le_of_not_le hh hm2 hs₂.2
      let L₂ : PhaseSpace d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
        Real.sin φ • (((τ₂ - τ₁) + Real.cos φ * (tm - τ₂)) • fstCLM d + (tm - τ₂) • sndCLM d)
      have hd_rhs : HasFDerivAt
          (fun Z' ↦ (ebeHalfIter (K := K) (zeroPot K d) φ h a₁ a₂ s₁ s₂ Z' p₀ k).1) L₂ Z := by
        convert L₂.hasFDerivAt.const_add
          (p₀.1 + (τ₁ + Real.cos φ * (τ₂ - τ₁) + (Real.cos φ) ^ 2 * (tm - τ₂)) • p₀.2) using 1
        funext Z'; rw [ebeHalfIter_zero_eq_halfStepIter K _ _ _ _ _ _ _ _ hk,
          halfStepIter_formula ha₁₂, ite_eq_right_iff.mpr (fun h ↦ (hm1 h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hm2 h).elim)]; rfl
      rw [hd_lhs.unique hd_rhs]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun W ↦ ?_
      change ‖Real.sin φ • (((τ₂ - τ₁) + Real.cos φ * (tm - τ₂)) • W.1 + (tm - τ₂) • W.2)‖ ≤
        2 * ((K : ℝ) * h) * ‖W‖
      have hc1 := (abs_two_seg_le φ τ₁ τ₂ tm hτ₁₂ hτ₂_tm).trans
        (by linarith [hτ₁_nn] : tm - τ₁ ≤ tm)
      rw [norm_smul, Real.norm_eq_abs]
      refine (mul_le_mul hsin1 ((norm_add_le _ _).trans_eq (by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs])) (norm_nonneg _)
        zero_le_one).trans ?_
      rw [abs_of_nonneg (sub_nonneg.mpr hτ₂_tm)]
      have := norm_fst_le_phase W; have := norm_snd_le_phase W
      nlinarith [norm_nonneg W, norm_nonneg W.1, norm_nonneg W.2]

private lemma bStepFDeriv_zero_potential (h : ℝ) (p : PhaseSpace d) :
    bStepFDeriv (fun _ ↦ (0 : ℝ)) h p = ContinuousLinearMap.id ℝ (PhaseSpace d) := by
  have hgrad : gradient (0 : EuclideanSpace ℝ (Fin d) → ℝ) = 0 := by ext x; simp [gradient]
  apply ContinuousLinearMap.ext; intro dp
  rw [bStepFDeriv_apply, show (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) = 0 from rfl,
    hgrad, fderiv_zero]; simp

private lemma clm_comp_sum {ι : Type*} (s : Finset ι)
    (A : PhaseSpace d →L[ℝ] PhaseSpace d) (f : ι → PhaseSpace d →L[ℝ] PhaseSpace d) :
    A.comp (∑ k ∈ s, f k) = ∑ k ∈ s, A.comp (f k) := by
  apply ContinuousLinearMap.ext; intro x; simp [ContinuousLinearMap.comp_apply, map_sum]

private lemma dEbeIter_sub_zero_eq {K : ℕ} (U_seq : Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (φ h : ℝ) (a₁ a₂ : ℕ) (s₁ s₂ : ℝ) (p₀ Z : PhaseSpace d) : ∀ {n : ℕ}, n ≤ K →
      dEbeIter U_seq φ h a₁ a₂ s₁ s₂ p₀ Z n -
        dEbeIter (K := K) (zeroPot K d) φ h a₁ a₂ s₁ s₂ p₀ Z n =
        - ∑ k ∈ Finset.range n,
          h • ((propMat (d := d) a₁ a₂ φ h s₁ s₂ n k).comp ((inrCLM d).comp
            ((if hk : k < K then fderiv ℝ (gradient (U_seq ⟨k, hk⟩))
              (ebeHalfIter U_seq φ h a₁ a₂ s₁ s₂ Z p₀ k).1 else 0).comp
              ((fstCLM d).comp (dEbeHalfIter U_seq φ h a₁ a₂ s₁ s₂ p₀ Z k))))) := by
  intro n hn; induction n with
  | zero => simp [dEbeIter]
  | succ n ih =>
    have hn_lt : n < K := hn
    let Hn := fderiv ℝ (gradient (U_seq ⟨n, hn_lt⟩)) (ebeHalfIter U_seq φ h a₁ a₂ s₁ s₂ Z p₀ n).1
    have hb_eq : bStepFDeriv (U_seq ⟨n, hn_lt⟩) h (ebeHalfIter U_seq φ h a₁ a₂ s₁ s₂ Z p₀ n) =
        ContinuousLinearMap.id ℝ (PhaseSpace d) - h • ((inrCLM d).comp (Hn.comp (fstCLM d))) := by
      apply ContinuousLinearMap.ext; intro dp; apply Prod.ext <;> simp [bStepFDeriv_apply, Hn]
    have hd1 : dEbeIter U_seq φ h a₁ a₂ s₁ s₂ p₀ Z (n + 1) =
        (eHalfLin (2 * n + 1) a₁ a₂ φ h s₁ s₂).comp
          ((bStepFDeriv (U_seq ⟨n, hn_lt⟩) h (ebeHalfIter U_seq φ h a₁ a₂ s₁ s₂ Z p₀ n)).comp
            (dEbeHalfIter U_seq φ h a₁ a₂ s₁ s₂ p₀ Z n)) +
          eHalfShift (2 * n + 1) a₁ a₂ φ h s₁ s₂ := by simp [dEbeIter, dEbeHalfIter, hn_lt]
    have hlhs : dEbeIter U_seq φ h a₁ a₂ s₁ s₂ p₀ Z (n + 1) =
        (eHalfLin (2 * n + 1) a₁ a₂ φ h s₁ s₂).comp (dEbeHalfIter U_seq φ h a₁ a₂ s₁ s₂ p₀ Z n) -
        h • ((eHalfLin (2 * n + 1) a₁ a₂ φ h s₁ s₂).comp ((inrCLM d).comp
          (Hn.comp ((fstCLM d).comp (dEbeHalfIter U_seq φ h a₁ a₂ s₁ s₂ p₀ Z n))))) +
        eHalfShift (2 * n + 1) a₁ a₂ φ h s₁ s₂ := by
      rw [hd1, hb_eq, ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp,
        ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_sub,
        ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_assoc,
        ContinuousLinearMap.comp_assoc]
    have hrhs : dEbeIter (K := K) (zeroPot K d) φ h a₁ a₂ s₁ s₂ p₀ Z (n + 1) =
        (eHalfLin (2 * n + 1) a₁ a₂ φ h s₁ s₂).comp
          (dEbeHalfIter (K := K) (zeroPot K d) φ h a₁ a₂ s₁ s₂ p₀ Z n) +
        eHalfShift (2 * n + 1) a₁ a₂ φ h s₁ s₂ := by
      have hd0 : dEbeIter (K := K) (zeroPot K d) φ h a₁ a₂ s₁ s₂ p₀ Z (n + 1) =
          (eHalfLin (2 * n + 1) a₁ a₂ φ h s₁ s₂).comp ((bStepFDeriv (fun _ ↦ (0 : ℝ)) h
            (ebeHalfIter (K := K) (zeroPot K d) φ h a₁ a₂ s₁ s₂ Z p₀ n)).comp
              (dEbeHalfIter (K := K) (zeroPot K d) φ h a₁ a₂ s₁ s₂ p₀ Z n)) +
            eHalfShift (2 * n + 1) a₁ a₂ φ h s₁ s₂ := by simp [dEbeIter, dEbeHalfIter, hn_lt]
      rw [hd0, bStepFDeriv_zero_potential, ContinuousLinearMap.id_comp]
    have hhalf_diff : dEbeHalfIter U_seq φ h a₁ a₂ s₁ s₂ p₀ Z n -
          dEbeHalfIter (K := K) (zeroPot K d) φ h a₁ a₂ s₁ s₂ p₀ Z n =
          (eHalfLin (2 * n) a₁ a₂ φ h s₁ s₂).comp (dEbeIter U_seq φ h a₁ a₂ s₁ s₂ p₀ Z n -
            dEbeIter (K := K) (zeroPot K d) φ h a₁ a₂ s₁ s₂ p₀ Z n) := by
      simp only [dEbeHalfIter, hn_lt, ↓reduceIte, ContinuousLinearMap.comp_sub,
        add_sub_add_right_eq_sub]
    rw [hlhs, hrhs, add_sub_add_right_eq_sub, sub_right_comm, ← ContinuousLinearMap.comp_sub,
      hhalf_diff, ih hn_lt.le, ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_neg,
      clm_comp_sum, clm_comp_sum, Finset.sum_range_succ, propMat_self]
    simp only [ContinuousLinearMap.comp_smul, dite_eq_left_of_eq_true (eq_true hn_lt)]
    rw [sub_eq_add_neg, ← neg_add]; congr 2; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [propMat_succ (Finset.mem_range.mp hk), ContinuousLinearMap.comp_assoc,
      ContinuousLinearMap.comp_assoc]

/-- **Claim 2 (sensitivity bound)**: `‖D_Z Φ(Z) - J⁰‖ ≤ C_sens * (ε + h₀) ^ 2` uniformly with
`C_sens = 6 * L * Real.exp (12 * L)`. -/
theorem norm_dPhi_sub_jZero_le {K a₁ a₂ : ℕ}
    {U_seq : Fin K → EuclideanSpace ℝ (Fin d) → ℝ} {φ h s₁ s₂ ε h₀ L : ℝ}
    (hh : 0 ≤ h) (hε1 : ε ≤ 1) (hh₀1 : h₀ ≤ 1) (ha₁₂ : a₁ < a₂) (ha₂K : a₂ < 2 * K)
    (hs₁ : s₁ ∈ Set.Icc 0 (h / 2)) (hs₂ : s₂ ∈ Set.Icc 0 (h / 2))
    (hKh : (K : ℝ) * h ≤ ε + h₀) (hL : 0 ≤ L)
    (hHess : ∀ k x, ‖fderiv ℝ (gradient (U_seq k)) x‖ ≤ L) (p₀ Z : PhaseSpace d) :
    ‖dPhiMap U_seq φ h a₁ a₂ s₁ s₂ p₀ Z -
        jZeroCLM φ ((K : ℝ) * h) ((a₁ : ℝ) * (h / 2) + s₁) ((a₂ : ℝ) * (h / 2) + s₂)‖ ≤
      (6 * L * Real.exp (12 * L)) * (ε + h₀) ^ 2 := by
  let u : ℕ → ℝ := fun n ↦ ‖dEbeIter U_seq φ h a₁ a₂ s₁ s₂ p₀ Z n -
    dEbeIter (K := K) (zeroPot K d) φ h a₁ a₂ s₁ s₂ p₀ Z n‖
  let A : ℝ := 6 * L * (ε + h₀) ^ 2; let B : ℝ := 6 * L * h
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  have hKh2 : (K : ℝ) * h ≤ 2 := by linarith
  have hinr : ‖inrCLM d‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
  have hfst : ‖fstCLM d‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by simpa using norm_fst_le_phase p
  have hu : ∀ n ≤ K, u n ≤ A + B * ∑ k ∈ Finset.range n, u k := fun n hn ↦ by
    dsimp only [u]; rw [dEbeIter_sub_zero_eq U_seq φ h a₁ a₂ s₁ s₂ p₀ Z hn, norm_neg]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ k ∈ Finset.range n,
        ‖h • ((propMat (d := d) a₁ a₂ φ h s₁ s₂ n k).comp ((inrCLM d).comp
          ((if hk : k < K then fderiv ℝ (gradient (U_seq ⟨k, hk⟩))
            (ebeHalfIter U_seq φ h a₁ a₂ s₁ s₂ Z p₀ k).1 else 0).comp
            ((fstCLM d).comp (dEbeHalfIter U_seq φ h a₁ a₂ s₁ s₂ p₀ Z k)))))‖ ≤
          6 * L * h * (ε + h₀) + B * u k := fun k hk ↦ by
      have hkK : k < K := (Finset.mem_range.mp hk).trans_le hn
      rw [norm_smul, Real.norm_of_nonneg hh, dite_eq_left_of_eq_true (eq_true hkK)]
      have hP := (norm_propMat_le (d := d) (a₁ := a₁) (a₂ := a₂) (φ := φ)
        hh hs₁ hs₂ hn k).trans (by linarith [hKh2] : 1 + (K : ℝ) * h ≤ 3)
      have hhalf_u : ‖dEbeHalfIter U_seq φ h a₁ a₂ s₁ s₂ p₀ Z k -
          dEbeHalfIter (K := K) (zeroPot K d) φ h a₁ a₂ s₁ s₂ p₀ Z k‖ ≤ 2 * u k := by
        rw [show dEbeHalfIter U_seq φ h a₁ a₂ s₁ s₂ p₀ Z k -
            dEbeHalfIter (K := K) (zeroPot K d) φ h a₁ a₂ s₁ s₂ p₀ Z k =
            (eHalfLin (2 * k) a₁ a₂ φ h s₁ s₂).comp (dEbeIter U_seq φ h a₁ a₂ s₁ s₂ p₀ Z k -
              dEbeIter (K := K) (zeroPot K d) φ h a₁ a₂ s₁ s₂ p₀ Z k) by
          simp only [dEbeHalfIter, hkK, ↓reduceIte, ContinuousLinearMap.comp_sub,
            add_sub_add_right_eq_sub]]
        have hlin2 : ‖eHalfLin (d := d) (2 * k) a₁ a₂ φ h s₁ s₂‖ ≤ 2 := by
          rw [eHalfLin]; refine (norm_shearVelCLM_le _ _).trans (max_le ?_ ?_)
          · have := abs_eHalfAlpha_le (a := 2 * k) (a₁ := a₁) (a₂ := a₂) (φ := φ) hh hs₁ hs₂
            have hk1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
            nlinarith
          · exact (abs_eHalfBeta_le (2 * k) a₁ a₂ φ).trans one_le_two
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right hlin2 (norm_nonneg _))
      have hfst_d : ‖(fstCLM d).comp (dEbeHalfIter U_seq φ h a₁ a₂ s₁ s₂ p₀ Z k)‖ ≤
          2 * (ε + h₀) + 2 * u k := by
        rw [show (fstCLM d).comp (dEbeHalfIter U_seq φ h a₁ a₂ s₁ s₂ p₀ Z k) =
            (fstCLM d).comp (dEbeHalfIter (K := K) (zeroPot K d) φ h a₁ a₂ s₁ s₂ p₀ Z k) +
              (fstCLM d).comp (dEbeHalfIter U_seq φ h a₁ a₂ s₁ s₂ p₀ Z k -
                dEbeHalfIter (K := K) (zeroPot K d) φ h a₁ a₂ s₁ s₂ p₀ Z k) by
          rw [← ContinuousLinearMap.comp_add, add_sub_cancel]]
        have h0 := norm_dPhiZero_fst_half_le (φ := φ) (K := K) (a₁ := a₁) (a₂ := a₂)
          hh ha₁₂ hs₁ hs₂ p₀ Z hkK
        have hd1 := (ContinuousLinearMap.opNorm_comp_le (fstCLM d) _).trans
          ((mul_le_mul_of_nonneg_right hfst (norm_nonneg _)).trans (by simpa using hhalf_u))
        exact (norm_add_le _ _).trans ((add_le_add h0 hd1).trans (by gcongr))
      have hHess_k := hHess ⟨k, hkK⟩ (ebeHalfIter U_seq φ h a₁ a₂ s₁ s₂ Z p₀ k).1
      have hop := (ContinuousLinearMap.opNorm_comp_le
          (propMat (d := d) a₁ a₂ φ h s₁ s₂ n k) _).trans
        (mul_le_mul hP ((ContinuousLinearMap.opNorm_comp_le (inrCLM d) _).trans
          ((mul_le_mul_of_nonneg_right hinr (norm_nonneg _)).trans
            ((one_mul _).le.trans ((ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul hHess_k hfst_d (norm_nonneg _) hL)))))
          (norm_nonneg _) zero_le_three)
      exact (mul_le_mul_of_nonneg_left hop hh).trans_eq (by dsimp [B]; ring)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum]
    have hnh : (n : ℝ) * h ≤ ε + h₀ :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hn : (n : ℝ) ≤ K) hh).trans hKh
    have hεh₀_nn : 0 ≤ ε + h₀ := (mul_nonneg (Nat.cast_nonneg K) hh).trans hKh
    have h1 : (n : ℝ) * (6 * L * h * (ε + h₀)) ≤ A :=
      (by calc (n : ℝ) * (6 * L * h * (ε + h₀)) = 6 * L * ((n : ℝ) * h) * (ε + h₀) := by ring
        _ ≤ 6 * L * (ε + h₀) * (ε + h₀) := by gcongr
        _ = A := by dsimp [A]; ring)
    linarith
  have hgron := discrete_gronwall_exp_le hA hB hu K le_rfl
  rw [dPhiMap, ← dPhiZeroMap_eq_jZeroCLM ha₁₂ ha₂K p₀ Z, dPhiMap]; refine hgron.trans ?_
  have hexp : Real.exp (B * (K : ℝ)) ≤ Real.exp (12 * L) := Real.exp_le_exp.mpr
    (by calc B * (K : ℝ) = 6 * L * ((K : ℝ) * h) := by dsimp [B]; ring
      _ ≤ 6 * L * 2 := by gcongr
      _ = 12 * L := by ring)
  exact (mul_le_mul_of_nonneg_left hexp hA).trans_eq (by dsimp [A]; ring)

private def phaseBasis (d : ℕ) : Module.Basis (Fin d ⊕ Fin d) ℝ (PhaseSpace d) :=
  (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.prod (EuclideanSpace.basisFun (Fin d) ℝ).toBasis

private lemma finset_prod_le_const {ι : Type*} (s : Finset ι) {f : ι → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf : ∀ i ∈ s, f i ≤ C) : ∏ i ∈ s, f i ≤ C ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.card_insert_of_notMem hat, pow_succ']
    exact mul_le_mul (hf a (Finset.mem_insert_self a t))
      (ih (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi)) hC

private lemma abs_det_clm_le (A : PhaseSpace d →L[ℝ] PhaseSpace d) :
    |A.det| ≤ ((2 * d).factorial : ℝ) * ‖A‖ ^ (2 * d) := by
  let b := phaseBasis d
  have hb_norm : ∀ j : Fin d ⊕ Fin d, ‖b j‖ ≤ 1 := fun j ↦ by
    dsimp only [b, phaseBasis]; rcases j with i | i
    · rw [norm_phase_eq_max, Module.Basis.prod_apply_inl_fst, Module.Basis.prod_apply_inl_snd,
        norm_zero, max_eq_left (norm_nonneg _)]
      exact ((EuclideanSpace.basisFun (Fin d) ℝ).norm_eq_one i).le
    · rw [norm_phase_eq_max, Module.Basis.prod_apply_inr_fst, Module.Basis.prod_apply_inr_snd,
        norm_zero, max_eq_right (norm_nonneg _)]
      exact ((EuclideanSpace.basisFun (Fin d) ℝ).norm_eq_one i).le
  have hrepr : ∀ (v : PhaseSpace d) (i : Fin d ⊕ Fin d), |b.repr v i| ≤ ‖v‖ := fun v i ↦ by
    dsimp only [b, phaseBasis]; rcases i with k | k
    · rw [Module.Basis.prod_repr_inl]
      exact (PiLp.norm_apply_le v.1 k).trans (norm_fst_le_phase v)
    · rw [Module.Basis.prod_repr_inr]
      exact (PiLp.norm_apply_le v.2 k).trans (norm_snd_le_phase v)
  let M := LinearMap.toMatrix b b (A : PhaseSpace d →ₗ[ℝ] PhaseSpace d)
  have hM_entry : ∀ i j, |M i j| ≤ ‖A‖ := fun i j ↦ by
    dsimp only [M]; rw [LinearMap.toMatrix_apply]
    exact (hrepr _ i).trans ((A.le_opNorm (b j)).trans
      ((mul_le_mul_of_nonneg_left (hb_norm j) (norm_nonneg A)).trans_eq (mul_one _)))
  have hcard : Fintype.card (Fin d ⊕ Fin d) = 2 * d := by simp; omega
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_apply']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ σ : Equiv.Perm (Fin d ⊕ Fin d), |(Equiv.Perm.sign σ : ℝ) * ∏ i, M (σ i) i|
      ≤ ∑ _σ : Equiv.Perm (Fin d ⊕ Fin d), ‖A‖ ^ (2 * d) := Finset.sum_le_sum fun σ _ ↦ by
        have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [abs_mul, hsign, one_mul, Finset.abs_prod]
        exact (finset_prod_le_const Finset.univ (norm_nonneg A) (fun i _ ↦ abs_nonneg _)
          (fun i _ ↦ hM_entry (σ i) i)).trans_eq (by rw [Finset.card_univ, hcard])
    _ = ((2 * d).factorial : ℝ) * ‖A‖ ^ (2 * d) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, hcard, nsmul_eq_mul]

/-- Uniform Jacobian determinant upper bound `|(DΦ Z).det| ≤ C_det`. -/
theorem abs_det_dPhi_le {K a₁ a₂ : ℕ}
    {U_seq : Fin K → EuclideanSpace ℝ (Fin d) → ℝ} {φ h s₁ s₂ ε h₀ L : ℝ}
    (hh : 0 ≤ h) (hε1 : ε ≤ 1) (hh₀1 : h₀ ≤ 1) (ha₁₂ : a₁ < a₂) (ha₂K : a₂ < 2 * K)
    (hs₁ : s₁ ∈ Set.Icc 0 (h / 2)) (hs₂ : s₂ ∈ Set.Icc 0 (h / 2))
    (hKh : (K : ℝ) * h ≤ ε + h₀) (hL : 0 ≤ L)
    (hHess : ∀ k x, ‖fderiv ℝ (gradient (U_seq k)) x‖ ≤ L) (p₀ Z : PhaseSpace d) :
    |(dPhiMap U_seq φ h a₁ a₂ s₁ s₂ p₀ Z).det| ≤
      ((2 * d).factorial : ℝ) * (4 + 4 * (6 * L * Real.exp (12 * L))) ^ (2 * d) := by
  let τ₁ := (a₁ : ℝ) * (h / 2) + s₁; let τ₂ := (a₂ : ℝ) * (h / 2) + s₂
  let D := dPhiMap U_seq φ h a₁ a₂ s₁ s₂ p₀ Z; let J := jZeroCLM (d := d) φ ((K : ℝ) * h) τ₁ τ₂
  have hτ₁_nn : 0 ≤ τ₁ := add_nonneg (by positivity) hs₁.1
  have hJ0 : ‖J‖ ≤ 4 := (norm_jZeroCLM_le (sub_nonneg.mpr (stepTime_le_of_lt hh ha₁₂ hs₁.2 hs₂.1))
    (sub_nonneg.mpr (stepTime_le_kh hh ha₂K hs₂.2))).trans
    (max_le (by norm_num) (by dsimp [τ₁] at hτ₁_nn ⊢; linarith))
  have hsens := norm_dPhi_sub_jZero_le (φ := φ) (U_seq := U_seq) hh hε1 hh₀1 ha₁₂ ha₂K
    hs₁ hs₂ hKh hL hHess p₀ Z
  have hnn : 0 ≤ ε + h₀ := (mul_nonneg (Nat.cast_nonneg K) hh).trans hKh
  have htri : ‖D‖ ≤ ‖J‖ + ‖D - J‖ := by simpa only [add_sub_cancel] using norm_add_le J (D - J)
  have hnorm : ‖D‖ ≤ 4 + 4 * (6 * L * Real.exp (12 * L)) := by
    nlinarith [show (ε + h₀) ^ 2 ≤ 4 by nlinarith,
      show 0 ≤ 6 * L * Real.exp (12 * L) by positivity]
  exact (abs_det_clm_le D).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm _) (Nat.cast_nonneg _))

private lemma det_jZeroCLM (φ tEnd τ₁ τ₂ : ℝ) :
    (jZeroCLM (d := d) φ tEnd τ₁ τ₂).det = (Real.sin φ) ^ (2 * d) * (τ₂ - τ₁) ^ d := by
  let b := phaseBasis d; let s := Real.sin φ; let c := Real.cos φ
  let a := s * ((τ₂ - τ₁) + c * (tEnd - τ₂)); let b' := s * (tEnd - τ₂)
  let M := LinearMap.toMatrix b b (jZeroCLM (d := d) φ tEnd τ₁ τ₂).toLinearMap
  have hM_eq : M = Matrix.fromBlocks (a • (1 : Matrix (Fin d) (Fin d) ℝ))
      (b' • (1 : Matrix (Fin d) (Fin d) ℝ)) ((s * c) • (1 : Matrix (Fin d) (Fin d) ℝ))
      (s • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    ext (i | i) (j | j) <;> dsimp only [M, b, phaseBasis] <;>
      rw [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe]
    · simp [Module.Basis.prod_apply, jZeroCLM_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.one_apply, a, s, c]
    · simp [Module.Basis.prod_apply, jZeroCLM_apply, Matrix.fromBlocks_apply₁₂,
        Matrix.one_apply, b', s]
    · simp [Module.Basis.prod_apply, jZeroCLM_apply, Matrix.fromBlocks_apply₂₁,
        Matrix.one_apply, s, c]
    · simp [Module.Basis.prod_apply, jZeroCLM_apply, Matrix.fromBlocks_apply₂₂,
        Matrix.one_apply, s]
  let U : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
    Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℝ) 0 ((-c) • (1 : Matrix (Fin d) (Fin d) ℝ)) 1
  have hU_det : U.det = 1 := by rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
  have hMU : M * U = Matrix.fromBlocks ((s * (τ₂ - τ₁)) • (1 : Matrix (Fin d) (Fin d) ℝ))
      (b' • (1 : Matrix (Fin d) (Fin d) ℝ)) 0 (s • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    rw [hM_eq, Matrix.fromBlocks_multiply]; congr 1
    · ext i j; simp only [Matrix.mul_one, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, a, b', s, c]; split_ifs <;> ring
    · ext i j; simp only [Matrix.mul_zero, Matrix.mul_one, zero_add, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]
    · ext i j; simp only [Matrix.mul_one, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.zero_apply, smul_eq_mul, s, c]; split_ifs <;> ring
    · ext i j; simp only [Matrix.mul_zero, Matrix.mul_one, zero_add, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b,
    show LinearMap.toMatrix b b _ = M from rfl, ← mul_one M.det, ← hU_det, ← Matrix.det_mul,
    hMU, Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul, Matrix.det_smul, Matrix.det_one,
    Fintype.card_fin, mul_one, mul_one, ← mul_pow,
    show s * (τ₂ - τ₁) * s = s ^ 2 * (τ₂ - τ₁) by ring, mul_pow, ← pow_mul]

/-- Uniform Jacobian determinant lower bound `|(DΦ Z).det| ≥ b_det > 0` when
`‖(J⁰)⁻¹‖ * ‖DΦ Z - J⁰‖ ≤ 1 / 2`. -/
theorem abs_det_dPhi_ge {φ tEnd τ₁ τ₂ ε : ℝ} (hsin : 0 < Real.sin φ) (hε : 0 < ε)
    (hgap : ε / 3 ≤ τ₂ - τ₁) (DΦ : PhaseSpace d →L[ℝ] PhaseSpace d)
    (hD : ‖((jZeroEquiv (d := d) φ tEnd τ₁ τ₂ hsin (by linarith)).symm :
        PhaseSpace d →L[ℝ] PhaseSpace d)‖ * ‖DΦ - jZeroCLM φ tEnd τ₁ τ₂‖ ≤ 1 / 2) :
    ((2 * d).factorial : ℝ)⁻¹ * (2 ^ (2 * d))⁻¹ * (Real.sin φ) ^ (2 * d) * (ε / 3) ^ d ≤
      |DΦ.det| := by
  have hτ : 0 < τ₂ - τ₁ := by linarith
  let J₀ := jZeroCLM (d := d) φ tEnd τ₁ τ₂; let J₀inv := jZeroInvCLM (d := d) φ tEnd τ₁ τ₂
  have hJ₀inv_norm : ‖J₀inv‖ =
      ‖((jZeroEquiv (d := d) φ tEnd τ₁ τ₂ hsin hτ).symm : PhaseSpace d →L[ℝ] PhaseSpace d)‖ :=
    congrArg norm (jZeroEquiv_symm_toContinuousLinearMap (d := d) φ tEnd τ₁ τ₂ hsin hτ).symm
  have hinv_mul : J₀inv.comp J₀ = 1 := ContinuousLinearMap.ext fun Z ↦
    (jZeroEquiv (d := d) φ tEnd τ₁ τ₂ hsin hτ).symm_apply_apply Z
  let T := J₀inv.comp DΦ; let R_op := 1 - T
  have hR_norm : ‖R_op‖ ≤ 1 / 2 := by
    rw [show R_op = -(J₀inv.comp (DΦ - J₀)) by
        dsimp only [R_op, T]; rw [ContinuousLinearMap.comp_sub, hinv_mul]; abel, norm_neg]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by rw [hJ₀inv_norm]; exact hD)
  let u := Units.oneSub R_op (lt_of_le_of_lt hR_norm (by norm_num))
  let Uinv : PhaseSpace d →L[ℝ] PhaseSpace d := ↑(u⁻¹)
  have hu_val : (u : PhaseSpace d →L[ℝ] PhaseSpace d) = T := by
    rw [Units.val_oneSub]; dsimp only [R_op]; abel
  have hu_inv_norm : ‖Uinv‖ ≤ 2 := by
    have h1 : (1 - R_op) * Uinv = 1 := by have hm := Units.mul_inv u; rwa [Units.val_oneSub] at hm
    have hid : Uinv = 1 + R_op * Uinv := by rw [← h1, sub_mul, one_mul]; abel
    have h1_le : ‖(1 : PhaseSpace d →L[ℝ] PhaseSpace d)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
    have hstep : ‖Uinv‖ ≤ 1 + (1 / 2 : ℝ) * ‖Uinv‖ :=
      (congrArg norm hid).le.trans ((norm_add_le _ _).trans (add_le_add h1_le
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right hR_norm (norm_nonneg _)))))
    linarith
  have hT_det : |T.det| * |Uinv.det| = 1 := by
    rw [← abs_mul, ← LinearMap.det_comp, ← ContinuousLinearMap.toLinearMap_comp, ← hu_val,
      show (u : PhaseSpace d →L[ℝ] PhaseSpace d).comp Uinv = 1 from Units.mul_inv u]; simp
  have hu_inv_det := (abs_det_clm_le Uinv).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hu_inv_norm _) (Nat.cast_nonneg _))
  have hT_det_ge : (((2 * d).factorial : ℝ) * 2 ^ (2 * d))⁻¹ ≤ |T.det| := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    exact hT_det.symm.le.trans (mul_le_mul_of_nonneg_left hu_inv_det (abs_nonneg _))
  have hJ₀_det : |J₀.det| = (Real.sin φ) ^ (2 * d) * (τ₂ - τ₁) ^ d := by
    rw [det_jZeroCLM, abs_of_pos (mul_pos (pow_pos hsin _) (pow_pos hτ _))]
  have hJ₀inv_det : |J₀inv.det| * |J₀.det| = 1 := by
    rw [← abs_mul, ← LinearMap.det_comp, ← ContinuousLinearMap.toLinearMap_comp, hinv_mul]; simp
  have hDΦ_eq : |DΦ.det| = |T.det| * |J₀.det| := by
    rw [show |T.det| = |J₀inv.det| * |DΦ.det| by
        dsimp only [T]; rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
          LinearMap.det_comp, abs_mul],
      mul_assoc, mul_comm |DΦ.det| |J₀.det|, ← mul_assoc, hJ₀inv_det, one_mul]
  have hJ₀_ge : (Real.sin φ) ^ (2 * d) * (ε / 3) ^ d ≤ |J₀.det| :=
    hJ₀_det ▸ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hgap d)
      (pow_nonneg hsin.le _)
  calc ((2 * d).factorial : ℝ)⁻¹ * (2 ^ (2 * d))⁻¹ * (Real.sin φ) ^ (2 * d) * (ε / 3) ^ d
      = (((2 * d).factorial : ℝ) * 2 ^ (2 * d))⁻¹ * ((Real.sin φ) ^ (2 * d) * (ε / 3) ^ d) := by
        rw [mul_inv]; ring
    _ ≤ |T.det| * |J₀.det| := mul_le_mul hT_det_ge hJ₀_ge (by positivity) (by positivity)
    _ = |DΦ.det| := hDΦ_eq.symm

end Claim2

/-! ### 5. Quantitative IFT Preimage Ball for Uniform Minorization -/

section MinorizationPreimage
variable {d : ℕ}

/-- **Uniform Quantitative IFT Preimage Ball**:
for any compact initial set bound `R_C ≥ 0`, target center `zStar : PhaseSpace d`, step angle
`φ ∈ (0, π / 2]`, and regularity bounds `L > 0`, `G₀ ≥ 0`, there exist uniform constants
`ε ∈ (0, 1]`, `h₀ ∈ (0, ε / 12]`, `r₀ > 0`, `R > 0`, `C_det > 0`, and `b_det > 0` independent of
`h, K, τ₁, τ₂, U_seq, p₀` such that on `closedBall Z₀ (R / 2) ⊆ closedBall 0 R`, `Φ` is injective,
maps onto `closedBall zStar (r₀ / 2)`, and has `b_det ≤ |(DΦ Z).det| ≤ C_det`. -/
theorem minorization_preimage_ball (d : ℕ) {φ L G₀ R_C : ℝ}
    (hφ0 : 0 < φ) (hφ_le : φ ≤ Real.pi / 2) (hL : 0 < L) (hG₀ : 0 ≤ G₀) (hR_C : 0 ≤ R_C)
    (zStar : PhaseSpace d) :
    ∃ ε h₀ r₀ R C_det b_det : ℝ,
      0 < ε ∧ ε ≤ 1 ∧ 0 < h₀ ∧ h₀ ≤ ε / 12 ∧ 0 < r₀ ∧ 0 < R ∧ 0 < C_det ∧ 0 < b_det ∧
      ∀ {K : ℕ} {h τ₁ τ₂ : ℝ} (U_seq : Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
        (p₀ : PhaseSpace d),
        0 < h → h ≤ h₀ → ε ≤ (K : ℝ) * h → (K : ℝ) * h ≤ ε + h₀ →
        τ₁ ∈ Set.Icc (ε / 6) (2 * ε / 6) → τ₂ ∈ Set.Icc (4 * ε / 6) (5 * ε / 6) →
        (∀ k, ContDiff ℝ 2 (U_seq k)) → (∀ k x, ‖fderiv ℝ (gradient (U_seq k)) x‖ ≤ L) →
        (∀ k, ‖gradient (U_seq k) 0‖ ≤ G₀) → ‖p₀‖ ≤ R_C →
        let a₁ := Nat.floor (τ₁ / (h / 2)); let a₂ := Nat.floor (τ₂ / (h / 2))
        let s₁ := τ₁ - (a₁ : ℝ) * (h / 2); let s₂ := τ₂ - (a₂ : ℝ) * (h / 2)
        let Φ := phiMap U_seq φ h a₁ a₂ s₁ s₂ p₀; let DΦ := dPhiMap U_seq φ h a₁ a₂ s₁ s₂ p₀
        ∃ Z₀ : PhaseSpace d,
          Metric.closedBall Z₀ (R / 2) ⊆ Metric.closedBall 0 R ∧
          Set.InjOn Φ (Metric.closedBall Z₀ (R / 2)) ∧
          Metric.closedBall zStar (r₀ / 2) ⊆ Φ '' Metric.closedBall Z₀ (R / 2) ∧
          (∀ Z ∈ Metric.closedBall Z₀ (R / 2), HasFDerivAt Φ (DΦ Z) Z) ∧
          (∀ Z ∈ Metric.closedBall Z₀ (R / 2), |(DΦ Z).det| ≤ C_det) ∧
          (∀ Z ∈ Metric.closedBall Z₀ (R / 2), b_det ≤ |(DΦ Z).det|) := by
  have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith [Real.pi_pos])
  let C_φ : ℝ := 10 / Real.sin φ; let C₀ : ℝ := C_φ * (‖zStar‖ + 3 * R_C + 1)
  let R_traj : ℝ := (3 * R_C + 8 * C₀ + 6 * G₀) * Real.exp (6 * L)
  let C_U : ℝ := 3 * (L * R_traj + G₀); let C_sens : ℝ := 6 * L * Real.exp (12 * L)
  let r₀ : ℝ := C₀ / (2 * C_φ)
  have hC_φ : 0 < C_φ := by positivity
  have hC₀ : 0 < C₀ := by positivity
  have hr₀ : 0 < r₀ := by positivity
  let ε : ℝ := min 1 (min (1 / (8 * C_φ * C_sens + 1)) (r₀ / (4 * C_U + 1)))
  have hε : 0 < ε := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε_sens : ε ≤ 1 / (8 * C_φ * C_sens + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have hε_U : ε ≤ r₀ / (4 * C_U + 1) := (min_le_right _ _).trans (min_le_right _ _)
  let h₀ : ℝ := ε / 12; have hh₀ : 0 < h₀ := by positivity
  let R : ℝ := 2 * (C₀ / ε); let C_det : ℝ := ((2 * d).factorial : ℝ) * (4 + 4 * C_sens) ^ (2 * d)
  let b_det := ((2 * d).factorial : ℝ)⁻¹ * (2 ^ (2 * d))⁻¹ * (Real.sin φ) ^ (2 * d) * (ε / 3) ^ d
  refine ⟨ε, h₀, r₀, R, C_det, b_det, hε, hε1, hh₀, le_rfl, hr₀, by positivity, by positivity,
    by positivity, ?_⟩; intro K h τ₁ τ₂ U_seq p₀ hh hh_le hKh_lo hKh_hi hτ₁ hτ₂ hU_c2 hHess
    hU_zero hp₀ a₁ a₂ s₁ s₂ Φ DΦ
  have hKh2 : (K : ℝ) * h ≤ 2 * ε := by dsimp [h₀] at hKh_hi; linarith
  obtain ⟨ha₁₂, ha₂K, hs₁, hs₂, hgap, hτ₁_eq, hτ₂_eq⟩ :=
    halfStep_decomp_of_Icc hh hh_le hKh_lo hτ₁ hτ₂
  obtain ⟨_, Z₀, ⟨hZ₀_eq, hZ₀_norm⟩, _⟩ := uniform_zZero_bound (K := K) hsin hh.le hε hε1
    ha₁₂ ha₂K hs₁ hs₂ hR_C (by rw [hτ₁_eq, hτ₂_eq]; exact hgap) hKh2 hp₀ zStar
  let r₁ : ℝ := R / 2; have hr₁_eq : r₁ = C₀ / ε := by dsimp only [r₁, R]; ring
  have hr₁_pos : 0 < r₁ := by rw [hr₁_eq]; positivity
  have hτ_pos : 0 < τ₂ - τ₁ := by linarith
  have hτ₂K : τ₂ ≤ (K : ℝ) * h := by rw [← hτ₂_eq]; exact stepTime_le_kh hh.le ha₂K hs₂.2
  have hJinv_bound := norm_jZeroEquiv_symm_le (d := d) (tEnd := (K : ℝ) * h)
    hsin hε hε1 hgap (sub_nonneg.mpr hτ₂K) (by linarith [hτ₂.1])
  have hh₀1 : h₀ ≤ 1 := by dsimp only [h₀]; linarith
  have hsens_bound : ∀ Z, ‖DΦ Z - jZeroCLM φ ((K : ℝ) * h) τ₁ τ₂‖ ≤ C_sens * (ε + h₀) ^ 2 :=
    fun Z ↦ by
      have hs := norm_dPhi_sub_jZero_le (K := K) (φ := φ) (U_seq := U_seq) hh.le hε1 hh₀1
        ha₁₂ ha₂K hs₁ hs₂ hKh_hi hL.le hHess p₀ Z
      dsimp only [DΦ]; rwa [hτ₁_eq, hτ₂_eq] at hs
  have hD_half : ∀ Z ∈ Metric.closedBall Z₀ r₁,
      ‖((jZeroEquiv (d := d) φ ((K : ℝ) * h) τ₁ τ₂ hsin hτ_pos).symm :
          PhaseSpace d →L[ℝ] PhaseSpace d)‖ *
        ‖DΦ Z - jZeroCLM φ ((K : ℝ) * h) τ₁ τ₂‖ ≤ 1 / 2 := fun Z _ ↦ by
    have h1 := mul_le_mul hJinv_bound (hsens_bound Z) (norm_nonneg _) (by positivity)
    have hεh₀_sq : (ε + h₀) ^ 2 ≤ 4 * ε ^ 2 := by
      nlinarith [show ε + h₀ ≤ 2 * ε by dsimp [h₀]; linarith]
    have h2 : (C_φ / ε) * (C_sens * (ε + h₀) ^ 2) ≤ 4 * C_φ * C_sens * ε :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hεh₀_sq (by positivity))
        (by positivity)).trans_eq (by field_simp [hε.ne'])
    have h3 : (4 * C_φ * C_sens) * (1 / (8 * C_φ * C_sens + 1)) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) zero_lt_two]; linarith
    exact h1.trans (h2.trans ((mul_le_mul_of_nonneg_left hε_sens (by positivity)).trans h3))
  have hqift := quantitative_ift_closedBall hr₁_pos
    (fun Z _ ↦ hasFDerivAt_phiMap hU_c2 φ h a₁ a₂ s₁ s₂ p₀ Z)
    (fun Z hZ ↦ by rw [jZeroEquiv_toContinuousLinearMap]; exact hD_half Z hZ)
  refine ⟨Z₀, fun Z hZ ↦ ?_, hqift.1, fun y hy ↦ ?_,
    fun Z _ ↦ hasFDerivAt_phiMap hU_c2 φ h a₁ a₂ s₁ s₂ p₀ Z,
    fun Z _ ↦ abs_det_dPhi_le (U_seq := U_seq) hh.le hε1 hh₀1 ha₁₂ ha₂K hs₁ hs₂ hKh_hi hL.le
      hHess p₀ Z, fun Z hZ ↦ abs_det_dPhi_ge hsin hε hgap (DΦ Z) (hD_half Z hZ)⟩
  · rw [Metric.mem_closedBall, dist_eq_norm] at hZ; rw [Metric.mem_closedBall, dist_zero_right]
    exact (congrArg norm (by abel : Z = (Z - Z₀) + Z₀)).le.trans
      ((norm_add_le _ _).trans ((add_le_add hZ hZ₀_norm).trans_eq (by dsimp [r₁, R]; ring)))
  · rw [Metric.mem_closedBall, dist_eq_norm] at hy
    have hΦZ₀ : ‖Φ Z₀ - zStar‖ ≤ r₀ / 2 := by
      have hU_b := norm_phiMap_zZero_sub_le (U_seq := U_seq) hh.le hε hε1 ha₁₂ hs₁ hs₂
        hKh_hi hKh2 hR_C hC₀.le hL.le hG₀ (fun k x y ↦ Convex.norm_image_sub_le_of_norm_fderiv_le
          (fun z _ ↦ ((hU_c2 k).gradient_right (m := 1) le_rfl).differentiable one_ne_zero z)
          (fun z _ ↦ hHess k z) convex_univ (Set.mem_univ _) (Set.mem_univ _))
        hU_zero hp₀ hZ₀_norm hZ₀_eq
      change ‖Φ Z₀ - zStar‖ ≤ C_U * (ε + h₀) at hU_b
      have h1 : C_U * (ε + h₀) ≤ (2 * C_U) * ε := by
        dsimp only [h₀]; nlinarith [show 0 ≤ C_U by positivity]
      have hfrac : 4 * C_U / (4 * C_U + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      have h2 : (2 * C_U) * (r₀ / (4 * C_U + 1)) ≤ r₀ / 2 :=
        (by ring : (2 * C_U) * (r₀ / (4 * C_U + 1)) = (4 * C_U / (4 * C_U + 1)) * (r₀ / 2)) ▸
          (mul_le_mul_of_nonneg_right hfrac (half_pos hr₀).le).trans_eq (one_mul _)
      exact hU_b.trans (h1.trans ((mul_le_mul_of_nonneg_left hε_U (by positivity)).trans h2))
    have hy_Z₀ : ‖y - Φ Z₀‖ ≤ r₀ :=
      (congrArg norm (by abel : y - Φ Z₀ = (y - zStar) - (Φ Z₀ - zStar))).le.trans
        ((norm_sub_le _ _).trans (by linarith))
    have hcond := (mul_le_mul hJinv_bound hy_Z₀ (norm_nonneg _) (by positivity)).trans_eq
      (by dsimp only [r₀, C_φ]; rw [hr₁_eq]; field_simp [hsin.ne', hε.ne'] :
        (C_φ / ε) * r₀ = r₁ / 2)
    obtain ⟨Z, ⟨hZ_mem, hΦZ⟩, _⟩ := hqift.2 y hcond; exact ⟨Z, hZ_mem, hΦZ⟩
end MinorizationPreimage
end Papers.arxiv_2606_13234
