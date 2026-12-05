module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Kuehn, Giacomo Landi, "Unstable
   Manifolds for the Kuramoto Model: Convergence to the Ott-Antonsen Manifold",
   arXiv:2608.24453, https://arxiv.org/abs/2608.24453. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_2608_24453.SpectralIncoherent
public import Papers.arxiv_2608_24453.UnstableManifold

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Explicit Parametrization of the Unstable Manifold: Reduced ODE, Cartesian Map, and Main Theorem

This module completes Steps 2, 3, and 4 of Theorem `\label{main_theorem}` from
`Unstable_Man.tex` of Kuehn and Landi, *Unstable Manifolds for the Kuramoto Model: Convergence to
the Ott-Antonsen Manifold* (`arXiv:2608.24453`), proved under standard Lean axioms.

## Main declarations

- `IsReduced3DSolution`, `kuramotoRealFlow_ansatzPhiVec_of_isReduced3DSolution`,
  `exists_isReduced3DSolution`, `isReduced3DSolution_unique`,
  `reduced3DSolution_beta_sq_le_at_nonpos`, `reduced3DSolution_one_sub_beta_le_at_nonneg`,
  `reduced3DSolution_beta_tendsto_zero_atBot`, `reduced3DSolution_beta_tendsto_one_atTop`,
  `unstableParamSet_subset_kuramotoUnstableSet`: global well-posedness and asymptotic convergence
  for the reduced 3D ODE system `\eqref{3d-system}` and forward inclusion (Step 2).
- `hatPhi`, `hatPhi_zero`, `hatPhi_polar`, `hatPhiDerivZero`, `hasFDerivAt_hatPhi_zero`,
  `range_fderiv_hatPhi_zero_eq_eigenspace`, `finrank_range_fderiv_hatPhi_zero`,
  `hatPhi_injOn_unitDisk`: Cartesian parametrization of the manifold, rank-2 tangent space equal
  to the unstable eigenspace at $\theta^N_q$, and global injectivity on the open unit disk
  (Step 3).
- `kuramotoUnstableSet_subset_unstableParamSet`, `kuramotoUnstableSet_eq_unstableParamSet`:
  reverse inclusion via the coupled Möbius cocycle and compactness on the closed unit disk,
  completing Theorem `\label{main_theorem}` (Step 4).

## Source correspondence (`arXiv:2608.24453`)

- `Unstable_Man.tex`: Theorem `\label{main_theorem}`, `\eqref{3d-system}`,
  `\eqref{tangency_comp}`, and Steps 2–4.
-/

public section

open Filter Function Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_2608_24453

private lemma cexp_I_mul_re_p (x : ℝ) : (Complex.exp (Complex.I * (x : ℂ))).re = Real.cos x := by
  rw [mul_comm]; exact Complex.exp_ofReal_mul_I_re x

private lemma cexp_I_mul_im_p (x : ℝ) : (Complex.exp (Complex.I * (x : ℂ))).im = Real.sin x := by
  rw [mul_comm]; exact Complex.exp_ofReal_mul_I_im x

private lemma cexp_I_mul_norm_p (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I x

private lemma cexp_neg_two_I_norm_p (A : ℝ) : ‖Complex.exp (-2 * Complex.I * (A : ℂ))‖ = 1 := by
  rw [show -2 * Complex.I * (A : ℂ) = Complex.I * ((-2 * A : ℝ) : ℂ) by push_cast; ring]
  exact cexp_I_mul_norm_p (-2 * A)

private lemma one_add_conj_mul_ne_zero_p {w η : ℂ} (hw : ‖w‖ < 1) (hη : ‖η‖ = 1) :
    1 + starRingEnd ℂ w * η ≠ 0 := fun h0 ↦ by
  have hn := congrArg norm (eq_neg_of_add_eq_zero_right h0)
  rw [norm_mul, Complex.norm_conj, hη, mul_one, norm_neg, norm_one] at hn; exact hw.ne hn

private lemma conj_beta_cexp_neg_two_I (β A : ℝ) :
    starRingEnd ℂ ((β : ℂ) * Complex.exp (-2 * Complex.I * (A : ℂ))) =
      (β : ℂ) * Complex.exp (2 * Complex.I * (A : ℂ)) := by
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2; simp only [map_mul, map_neg, map_ofNat, Complex.conj_I, Complex.conj_ofReal]; ring

private lemma cexp_ansatzPhiNode_mobius (N : ℕ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (α A : ℝ) (j : Fin N) :
    Complex.exp (Complex.I * (ansatzPhiNode N α β A j : ℂ)) =
      Complex.exp (Complex.I * ((2 * A - α : ℝ) : ℂ)) *
        (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ansatzNode N j : ℂ)) +
          (β : ℂ) * Complex.exp (-2 * Complex.I * (A : ℂ))) /
        (1 + starRingEnd ℂ ((β : ℂ) * Complex.exp (-2 * Complex.I * (A : ℂ))) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ansatzNode N j : ℂ))) := by
  rw [ansatzPhiNode_def, cexp_ansatzPhi hβ0 hβ1 α A (ansatzNode N j), conj_beta_cexp_neg_two_I]
  congr 1; rw [mul_add, mul_add]; congr 1
  · rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  · have h2 : Complex.exp (Complex.I * ((2 * A - α : ℝ) : ℂ)) *
        Complex.exp (-2 * Complex.I * (A : ℂ)) = Complex.exp (-Complex.I * (α : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    linear_combination -(β : ℂ) * h2

private lemma two_pi_ansatzNode_eq (N : ℕ) (hN : 1 ≤ N) (q : ℝ) (i : Fin N) :
    2 * Real.pi * ansatzNode N i = incoherentEquilibrium N q i + (Real.pi - q) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [ansatzNode_def, incoherentEquilibrium_apply]; field_simp [hN0]; ring

private lemma cexp_two_pi_ansatzNode_injective (N : ℕ) :
    Function.Injective (fun j : Fin N ↦
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ansatzNode N j : ℂ))) := by
  intro j k hjk
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (lt_of_le_of_lt (Nat.zero_le _) j.isLt).ne'
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hjk
  have him := congrArg Complex.im hm
  simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat,
    Complex.im_ofNat] at him
  have hsub : ansatzNode N j - ansatzNode N k = (m : ℝ) := by nlinarith [Real.pi_pos]
  rw [ansatzNode_def, ansatzNode_def] at hsub
  have hdiff : ((j : ℝ) - (k : ℝ)) / (N : ℝ) = (m : ℝ) := by
    have : (2 * (j : ℝ) + 1) / (2 * (N : ℝ)) - (2 * (k : ℝ) + 1) / (2 * (N : ℝ)) =
        ((j : ℝ) - (k : ℝ)) / (N : ℝ) := by field_simp [hN0]; ring
    linarith
  have hjkm : (j : ℤ) - (k : ℤ) = m * (N : ℤ) := by exact_mod_cast (div_eq_iff hN0).mp hdiff
  have hjlt : (j : ℤ) < (N : ℤ) := by exact_mod_cast j.isLt
  have hklt : (k : ℤ) < (N : ℤ) := by exact_mod_cast k.isLt
  have hm0 : m = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have : m * (N : ℤ) ≤ -(N : ℤ) := by nlinarith
      omega
    · have : (N : ℤ) ≤ m * (N : ℤ) := by nlinarith
      omega
  rw [hm0, zero_mul] at hjkm; exact Fin.ext (by omega)

private lemma eq_of_cexp_I_mul_eq_p {a b : ℝ}
    (h : Complex.exp (Complex.I * (a : ℂ)) = Complex.exp (Complex.I * (b : ℂ))) :
    ∃ k : ℤ, a = b + (k : ℝ) * (2 * Real.pi) := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have him := congrArg Complex.im hk
  simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
    Complex.re_ofNat, Complex.im_ofNat] at him
  exact ⟨k, by linarith⟩

private lemma abs_arctan_le_abs (x : ℝ) : |Real.arctan x| ≤ |x| := by
  have hlip : LipschitzWith 1 Real.arctan :=
    lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (Real.hasDerivAt_arctan t).differentiableAt)
      fun t ↦ by
        change ‖deriv Real.arctan t‖ ≤ 1
        rw [(Real.hasDerivAt_arctan t).deriv, Real.norm_eq_abs, one_div,
          abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < 1 + t ^ 2))]
        exact inv_le_one_of_one_le₀ (by nlinarith)
  simpa [Real.dist_eq, Real.arctan_zero] using hlip.dist_le_mul x 0

private lemma orderParam_ansatzPhiVec (K : ℝ) {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (α A : ℝ) :
    orderParam K N (ansatzPhiVec N α β A) =
      (K : ℂ) * Complex.exp (-Complex.I * (α : ℂ)) * (β : ℂ) *
        ((kuramotoBN N A β : ℂ) - Complex.I * (kuramotoDN N A β : ℂ)) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  have hden_ne : (kuramotoDenom (m + 2) A β : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (kuramotoDenom_pos (by omega) A hβ0 hβ1).ne'
  rw [orderParam_def, show ((K / ((m + 2 : ℕ) : ℝ) : ℝ) : ℂ) =
      (K : ℂ) * (((m + 2 : ℕ) : ℂ))⁻¹ by push_cast; rw [div_eq_mul_inv], mul_assoc]
  simp only [ansatzPhiVec_apply]
  rw [mean_cexp_ansatzPhiNode (by omega) hβ0 hβ1 α A, Nat.add_sub_cancel]
  set θ : ℝ := 2 * A * ((m + 2 : ℕ) : ℝ)
  set E : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  set Ebar : ℂ := Complex.exp (Complex.I * ((-θ : ℝ) : ℂ))
  have hE_def : Complex.exp (2 * Complex.I * (A : ℂ) * ((m + 2 : ℕ) : ℂ)) = E := by
    dsimp [E, θ]; congr 1; push_cast; ring
  have hEEbar : E * Ebar = 1 := by
    dsimp [E, Ebar]; rw [← Complex.exp_add]; convert Complex.exp_zero; push_cast; ring
  have hpowN : (-(β : ℂ) * Complex.exp (2 * Complex.I * (A : ℂ))) ^ (m + 2) =
      (-(β : ℂ)) ^ (m + 2) * E := by
    rw [mul_pow, ← Complex.exp_nat_mul, ← hE_def]; congr 2; ring
  have hden_eq : (1 + (-(β : ℂ)) ^ (m + 2) * E) * (1 + (-(β : ℂ)) ^ (m + 2) * Ebar) =
      (kuramotoDenom (m + 2) A β : ℂ) := by
    have hsum : E + Ebar = ((2 * Real.cos θ : ℝ) : ℂ) := by
      apply Complex.ext
      · rw [Complex.add_re, cexp_I_mul_re_p, cexp_I_mul_re_p, Real.cos_neg, Complex.ofReal_re]; ring
      · rw [Complex.add_im, cexp_I_mul_im_p, cexp_I_mul_im_p, Real.sin_neg, Complex.ofReal_im]; ring
    have hpow2 : (-(β : ℂ)) ^ (m + 2) * (-(β : ℂ)) ^ (m + 2) = (β : ℂ) ^ (2 * (m + 2)) := by
      rw [← pow_add, show (m + 2) + (m + 2) = 2 * (m + 2) by omega, pow_mul, neg_sq, ← pow_mul]
    rw [kuramotoDenom_def]
    calc (1 + (-(β : ℂ)) ^ (m + 2) * E) * (1 + (-(β : ℂ)) ^ (m + 2) * Ebar)
        = 1 + (-(β : ℂ)) ^ (m + 2) * (-(β : ℂ)) ^ (m + 2) * (E * Ebar) +
            (-(β : ℂ)) ^ (m + 2) * (E + Ebar) := by ring
      _ = _ := by rw [hEEbar, mul_one, hpow2, hsum]; dsimp [θ]; push_cast; ring
  have h1ne : 1 + (-(β : ℂ)) ^ (m + 2) * E ≠ 0 := fun h ↦ by
    rw [h, zero_mul] at hden_eq; exact hden_ne hden_eq.symm
  have h1bar_ne : 1 + (-(β : ℂ)) ^ (m + 2) * Ebar ≠ 0 := fun h ↦ by
    rw [h, mul_zero] at hden_eq; exact hden_ne hden_eq.symm
  have hnum_eq : (1 + E * (-(β : ℂ)) ^ m) * (1 + (-(β : ℂ)) ^ (m + 2) * Ebar) =
      ((1 + β ^ (2 * (m + 2) - 2) + Real.cos θ * (-β) ^ m * (1 + β ^ 2) : ℝ) : ℂ) -
        Complex.I * ((Real.sin θ * (-β) ^ m * (β ^ 2 - 1) : ℝ) : ℂ) := by
    have hpow2 : (-(β : ℂ)) ^ m * (-(β : ℂ)) ^ (m + 2) = (β : ℂ) ^ (2 * (m + 2) - 2) := by
      rw [← pow_add, show m + (m + 2) = 2 * (m + 1) by omega,
        show 2 * (m + 2) - 2 = 2 * (m + 1) by omega, pow_mul, pow_mul, neg_sq]
    have hexpand : (1 + E * (-(β : ℂ)) ^ m) * (1 + (-(β : ℂ)) ^ (m + 2) * Ebar) =
        1 + (β : ℂ) ^ (2 * (m + 2) - 2) +
          (((-β) ^ m : ℝ) : ℂ) * E + (((-β) ^ (m + 2) : ℝ) : ℂ) * Ebar := by
      calc (1 + E * (-(β : ℂ)) ^ m) * (1 + (-(β : ℂ)) ^ (m + 2) * Ebar)
          = 1 + (-(β : ℂ)) ^ m * (-(β : ℂ)) ^ (m + 2) * (E * Ebar) +
              (-(β : ℂ)) ^ m * E + (-(β : ℂ)) ^ (m + 2) * Ebar := by ring
        _ = _ := by rw [hEEbar, mul_one, hpow2]; push_cast; rfl
    rw [hexpand]; dsimp only [E, Ebar]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.one_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, ← Complex.ofReal_pow, cexp_I_mul_re_p,
        Real.cos_neg, zero_mul, sub_zero, mul_zero]
      rw [pow_succ, pow_succ]; ring
    · simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.one_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, ← Complex.ofReal_pow, cexp_I_mul_im_p,
        Real.sin_neg, zero_mul, add_zero, zero_add, one_mul, mul_zero]
      rw [pow_succ, pow_succ]; ring
  have hrat : (1 + E * (-(β : ℂ)) ^ m) / (1 + (-(β : ℂ)) ^ (m + 2) * E) =
      (kuramotoBN (m + 2) A β : ℂ) - Complex.I * (kuramotoDN (m + 2) A β : ℂ) := by
    rw [div_eq_iff h1ne]
    apply mul_right_cancel₀ h1bar_ne
    rw [hnum_eq, mul_assoc _ (1 + (-(β : ℂ)) ^ (m + 2) * E), hden_eq, kuramotoBN_def,
      kuramotoDN_def, Nat.add_sub_cancel]
    dsimp [θ]; push_cast; field_simp [hden_ne]
  rw [hE_def, hpowN, mul_div_assoc, hrat]; ring

private lemma zt_ansatzPhiVec_eq (K : ℝ) {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (α A : ℝ) :
    orderParam K N (ansatzPhiVec N α β A) * Complex.exp (-Complex.I * ((2 * A - α : ℝ) : ℂ)) =
      (K : ℂ) * (β : ℂ) * Complex.exp (-2 * Complex.I * (A : ℂ)) *
        ((kuramotoBN N A β : ℂ) - Complex.I * (kuramotoDN N A β : ℂ)) := by
  rw [orderParam_ansatzPhiVec K hN hβ0 hβ1 α A]
  have hexp : Complex.exp (-Complex.I * (α : ℂ)) *
      Complex.exp (-Complex.I * ((2 * A - α : ℝ) : ℂ)) =
      Complex.exp (-2 * Complex.I * (A : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  linear_combination (K : ℂ) * (β : ℂ) *
    ((kuramotoBN N A β : ℂ) - Complex.I * (kuramotoDN N A β : ℂ)) * hexp

private lemma im_zt_mul_conj_w (K β B D A : ℝ) :
    ((K : ℂ) * (β : ℂ) * Complex.exp (-2 * Complex.I * (A : ℂ)) *
        ((B : ℂ) - Complex.I * (D : ℂ)) *
        starRingEnd ℂ ((β : ℂ) * Complex.exp (-2 * Complex.I * (A : ℂ)))).im =
      -K * β ^ 2 * D := by
  rw [conj_beta_cexp_neg_two_I]
  have hc1 : Complex.exp (-2 * Complex.I * (A : ℂ)) *
      Complex.exp (2 * Complex.I * (A : ℂ)) = 1 := by
    rw [← Complex.exp_add, show -2 * Complex.I * (A : ℂ) + 2 * Complex.I * (A : ℂ) = 0 by ring,
      Complex.exp_zero]
  have hprod : (K : ℂ) * (β : ℂ) * Complex.exp (-2 * Complex.I * (A : ℂ)) *
      ((B : ℂ) - Complex.I * (D : ℂ)) * ((β : ℂ) * Complex.exp (2 * Complex.I * (A : ℂ))) =
      ((K * β ^ 2 * B : ℝ) : ℂ) - Complex.I * ((K * β ^ 2 * D : ℝ) : ℂ) := by
    push_cast
    linear_combination (K : ℂ) * (β : ℂ) ^ 2 * ((B : ℂ) - Complex.I * (D : ℂ)) * hc1
  rw [hprod]
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, zero_mul, one_mul, zero_sub]; ring

/-! ### 1. Reduced 3D ODE System, Global Well-Posedness, and Forward Inclusion (Step 2) -/

section Reduced3DSystem

/-- Predicate stating that `(α, β, A)` solves the reduced three-dimensional Kuramoto ODE system
on `ℝ` with `β(t) ∈ [0, 1)` for all `t`. -/
def IsReduced3DSolution (K : ℝ) (N : ℕ) (α β A : ℝ → ℝ) : Prop :=
  (∀ t, β t ∈ Set.Ico (0 : ℝ) 1) ∧
  (∀ t, HasDerivAt β ((K / 2) * β t * (1 - β t ^ 2) * kuramotoBN N (A t) (β t)) t) ∧
  (∀ t, HasDerivAt α ((K / 2) * (1 + β t ^ 2) * kuramotoDN N (A t) (β t)) t) ∧
  (∀ t, HasDerivAt A ((K / 4) * (1 - β t ^ 2) * kuramotoDN N (A t) (β t)) t)

theorem isReduced3DSolution_def (K : ℝ) (N : ℕ) (α β A : ℝ → ℝ) :
    IsReduced3DSolution K N α β A =
      ((∀ t, β t ∈ Set.Ico (0 : ℝ) 1) ∧
      (∀ t, HasDerivAt β ((K / 2) * β t * (1 - β t ^ 2) * kuramotoBN N (A t) (β t)) t) ∧
      (∀ t, HasDerivAt α ((K / 2) * (1 + β t ^ 2) * kuramotoDN N (A t) (β t)) t) ∧
      (∀ t, HasDerivAt A ((K / 4) * (1 - β t ^ 2) * kuramotoDN N (A t) (β t)) t)) := by rfl

@[simp]
theorem isReduced3DSolution_iff {K : ℝ} {N : ℕ} {α β A : ℝ → ℝ} :
    IsReduced3DSolution K N α β A ↔
      (∀ t, β t ∈ Set.Ico (0 : ℝ) 1) ∧
      (∀ t, HasDerivAt β ((K / 2) * β t * (1 - β t ^ 2) * kuramotoBN N (A t) (β t)) t) ∧
      (∀ t, HasDerivAt α ((K / 2) * (1 + β t ^ 2) * kuramotoDN N (A t) (β t)) t) ∧
      (∀ t, HasDerivAt A ((K / 4) * (1 - β t ^ 2) * kuramotoDN N (A t) (β t)) t) := Iff.rfl

private lemma hasDerivAt_ansatzPhi_comp {α β A : ℝ → ℝ} {α' β' A' t ξ : ℝ}
    (hβ0 : 0 ≤ β t) (hβ1 : β t < 1)
    (hα : HasDerivAt α α' t) (hβ : HasDerivAt β β' t) (hA : HasDerivAt A A' t) :
    HasDerivAt (fun s ↦ ansatzPhi (α s) (β s) (A s) ξ)
      (-α' - 2 * Real.sin (ansatzPhi (α t) (β t) (A t) ξ + α t) / (1 - β t ^ 2) * β' +
        2 * (1 - 2 * β t * Real.cos (ansatzPhi (α t) (β t) (A t) ξ + α t) + β t ^ 2) /
          (1 - β t ^ 2) * A') t := by
  set u : ℝ → ℝ := fun s ↦ 2 * (Real.pi * ξ + A s)
  have hu : HasDerivAt u (2 * A') t := by
    simpa [u] using ((hasDerivAt_const t (Real.pi * ξ)).fun_add hA).const_mul (2 : ℝ)
  have hD_pos : 0 < 1 + β t * Real.cos (u t) := by
    nlinarith [Real.neg_one_le_cos (u t), Real.cos_le_one (u t)]
  have hP_pos : 0 < 1 + 2 * β t * Real.cos (u t) + β t ^ 2 := by
    nlinarith [Real.neg_one_le_cos (u t), sq_pos_of_pos (sub_pos.mpr hβ1)]
  have h1β : 0 < 1 - β t ^ 2 := by nlinarith
  have hnum := hβ.fun_mul hu.sin
  have hbot : HasDerivAt (fun s ↦ 1 + β s * Real.cos (u s))
      (β' * Real.cos (u t) + β t * (-Real.sin (u t) * (2 * A'))) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hβ.fun_mul hu.cos)
  have harc := ((hnum.fun_div hbot hD_pos.ne').arctan).const_mul (2 : ℝ)
  have hfun : (fun s ↦ ansatzPhi (α s) (β s) (A s) ξ) =
      fun s ↦ u s - 2 * Real.arctan (β s * Real.sin (u s) / (1 + β s * Real.cos (u s))) - α s := by
    ext s; rw [ansatzPhi_def, ansatzVarphi_def]
  rw [hfun]
  refine ((hu.fun_sub harc).fun_sub hα).congr_deriv ?_
  have hsq : 1 + (β t * Real.sin (u t) / (1 + β t * Real.cos (u t))) ^ 2 =
      (1 + 2 * β t * Real.cos (u t) + β t ^ 2) / (1 + β t * Real.cos (u t)) ^ 2 := by
    field_simp [hD_pos.ne']; nlinarith [Real.sin_sq_add_cos_sq (u t)]
  have hsin : Real.sin (ansatzPhi (α t) (β t) (A t) ξ + α t) =
      (1 - β t ^ 2) * Real.sin (u t) / (1 + 2 * β t * Real.cos (u t) + β t ^ 2) := by
    rw [ansatzPhi_def, sub_add_cancel]; exact sin_ansatzVarphi hβ0 hβ1 (A t) ξ
  have hcos := one_sub_sq_div_eq_cos_ansatzPhi hβ0 hβ1 (α t) (A t) ξ
  rw [hsin,
    show 2 * (1 - 2 * β t * Real.cos (ansatzPhi (α t) (β t) (A t) ξ + α t) + β t ^ 2) /
        (1 - β t ^ 2) =
      2 * ((1 - 2 * β t * Real.cos (ansatzPhi (α t) (β t) (A t) ξ + α t) + β t ^ 2) /
        (1 - β t ^ 2)) by ring, ← hcos, hsq]
  dsimp only [u] at hD_pos hP_pos ⊢
  field_simp [hD_pos.ne', hP_pos.ne', h1β.ne']
  linear_combination -4 * A' * β t ^ 2 * Real.sin_sq_add_cos_sq (2 * (Real.pi * ξ + A t))

private lemma hasDerivAt_ansatzPhiVec_of_isReduced3DSolution {K : ℝ} {N : ℕ} (hN : 2 ≤ N)
    {α β A : ℝ → ℝ} (hsol : IsReduced3DSolution K N α β A) (s : ℝ) :
    HasDerivAt (fun τ ↦ ansatzPhiVec N (α τ) (β τ) (A τ))
      (kuramotoField K N (ansatzPhiVec N (α s) (β s) (A s))) s := by
  obtain ⟨hβmem, hβd, hαd, hAd⟩ := isReduced3DSolution_iff.mp hsol
  have hcoord : ∀ i : Fin N, HasDerivAt (fun τ ↦ ansatzPhiVec N (α τ) (β τ) (A τ) i)
      (kuramotoField K N (ansatzPhiVec N (α s) (β s) (A s)) i) s := fun i ↦ by
    have hβs := hβmem s
    have h1β : 1 - β s ^ 2 ≠ 0 := (by nlinarith [hβs.1, hβs.2] : 0 < 1 - β s ^ 2).ne'
    rw [show (fun τ ↦ ansatzPhiVec N (α τ) (β τ) (A τ) i) =
        fun τ ↦ ansatzPhi (α τ) (β τ) (A τ) (ansatzNode N i) from
      funext fun τ ↦ by rw [ansatzPhiVec_apply, ansatzPhiNode_def]]
    refine (hasDerivAt_ansatzPhi_comp hβs.1 hβs.2 (hαd s) (hβd s) (hAd s)).congr_deriv ?_
    rw [kuramotoField_ansatzPhiVec K hN hβs.1 hβs.2 (α s) (A s) i, ansatzPhiNode_def]
    field_simp [h1β]; ring
  exact (EuclideanSpace.equiv (Fin N) ℝ).symm.hasFDerivAt.comp_hasDerivAt s
    (hasDerivAt_pi.mpr hcoord)

/-- Any solution of the reduced 3D ODE system lifts via `ansatzPhiVec` to an exact trajectory of
the Kuramoto flow `kuramotoRealFlow`. -/
theorem kuramotoRealFlow_ansatzPhiVec_of_isReduced3DSolution {K : ℝ} {N : ℕ} (hN : 2 ≤ N)
    {α β A : ℝ → ℝ} (hsol : IsReduced3DSolution K N α β A) (t : ℝ) :
    kuramotoRealFlow K N t (ansatzPhiVec N (α 0) (β 0) (A 0)) =
      ansatzPhiVec N (α t) (β t) (A t) :=
  (eq_kuramotoRealFlow_of_hasDerivAt
    (fun s ↦ hasDerivAt_ansatzPhiVec_of_isReduced3DSolution hN hsol s) t).symm

private lemma mobiusCoupledFlow_const_of_w_zero {K : ℝ} {N : ℕ} (hN : 2 ≤ N)
    {θ : EuclideanSpace ℝ (Fin N)} {ψ : ℝ}
    (hinit : ∀ j : Fin N, Complex.exp (Complex.I * (θ j : ℂ)) =
      Complex.exp (Complex.I * (ψ : ℂ)) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ansatzNode N j : ℂ)))
    (t : ℝ) :
    mobiusCoupledFlow K N t (θ, (0 : ℂ), ψ) = (θ, (0 : ℂ), ψ) := by
  have hord : orderParam K N θ = 0 := by
    rw [orderParam_def]
    have hsum0 := mean_cexp_ansatzPhiNode hN le_rfl zero_lt_one (-ψ) 0
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_div] at hsum0
    have hzero : ∑ j : Fin N,
        Complex.exp (Complex.I * (ansatzPhiNode N (-ψ) 0 0 j : ℂ)) = 0 :=
      (mul_eq_zero.mp hsum0).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))
    have hsum : ∑ j : Fin N, Complex.exp (Complex.I * (θ j : ℂ)) = 0 :=
      (Finset.sum_congr rfl fun j _ ↦ by
        rw [hinit j, ansatzPhiNode_def, cexp_ansatzPhi le_rfl zero_lt_one (-ψ) 0 (ansatzNode N j)]
        simp only [Complex.ofReal_neg, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
          add_zero, zero_mul, div_one]
        congr 2; ring).trans hzero
    rw [hsum, mul_zero]
  have hfield : mobiusCoupledField K N (θ, (0 : ℂ), ψ) = 0 := by
    have hkf : kuramotoField K N θ = 0 := by
      ext i; rw [kuramotoField_eq_im_orderParam, hord, zero_mul, Complex.zero_im, PiLp.zero_apply]
    rw [mobiusCoupledField_def]; simp [hkf, hord, unitDiskClamp_eq_self]
  exact congrFun (ODE_solution_unique_univ
    (fun _ ↦ (lipschitzWith_mobiusCoupledField K N).lipschitzOnWith)
    (fun s ↦ ⟨hasDerivAt_mobiusCoupledFlow K N (θ, (0 : ℂ), ψ) s, Set.mem_univ _⟩)
    (fun s ↦ ⟨by rw [hfield]; exact hasDerivAt_const s _, Set.mem_univ _⟩)
    (Flow.map_zero_apply _ _)) t

/-- Global existence on `ℝ` for the reduced 3D ODE system from any initial condition with
`β₀ ∈ [0, 1)` and `3 ≤ N`. -/
theorem exists_isReduced3DSolution (K : ℝ) {N : ℕ} (hN : 3 ≤ N)
    (α₀ : ℝ) {β₀ : ℝ} (hβ₀ : β₀ ∈ Set.Ico (0 : ℝ) 1) (A₀ : ℝ) :
    ∃ α β A : ℝ → ℝ, IsReduced3DSolution K N α β A ∧ α 0 = α₀ ∧ β 0 = β₀ ∧ A 0 = A₀ := by
  by_cases hβzero : β₀ = 0
  · refine ⟨fun _ ↦ α₀, fun _ ↦ 0, fun _ ↦ A₀, ?_, rfl, hβzero.symm, rfl⟩
    rw [isReduced3DSolution_iff]
    refine ⟨fun _ ↦ ⟨le_rfl, zero_lt_one⟩, fun t ↦ by simpa using hasDerivAt_const t (0 : ℝ),
      fun t ↦ by simpa [kuramotoDN_beta_zero hN] using hasDerivAt_const t α₀,
      fun t ↦ by simpa [kuramotoDN_beta_zero hN] using hasDerivAt_const t A₀⟩
  have hβpos : 0 < β₀ := lt_of_le_of_ne hβ₀.1 (Ne.symm hβzero)
  let θ₀ : EuclideanSpace ℝ (Fin N) := ansatzPhiVec N α₀ β₀ A₀
  let w₀ : ℂ := (β₀ : ℂ) * Complex.exp (-2 * Complex.I * (A₀ : ℂ))
  let ψ₀ : ℝ := 2 * A₀ - α₀
  let x₀ : EuclideanSpace ℝ (Fin N) × ℂ × ℝ := (θ₀, w₀, ψ₀)
  let θ : ℝ → EuclideanSpace ℝ (Fin N) := fun t ↦ (mobiusCoupledFlow K N t x₀).1
  let w : ℝ → ℂ := fun t ↦ (mobiusCoupledFlow K N t x₀).2.1
  let ψ : ℝ → ℝ := fun t ↦ (mobiusCoupledFlow K N t x₀).2.2
  have hw₀_norm : ‖w₀‖ = β₀ := by
    dsimp [w₀]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβpos,
      cexp_neg_two_I_norm_p, mul_one]
  have hw₀_lt : ‖w₀‖ < 1 := by rw [hw₀_norm]; exact hβ₀.2
  have hθ_eq : ∀ t, θ t = kuramotoRealFlow K N t θ₀ := fun t ↦
    mobiusCoupledFlow_fst K N t θ₀ w₀ ψ₀
  have hw_lt : ∀ t, ‖w t‖ < 1 := fun t ↦ norm_mobiusCoupledFlow_lt_one K N t θ₀ hw₀_lt ψ₀
  let η : Fin N → ℂ := fun j ↦
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ansatzNode N j : ℂ))
  have hη_norm : ∀ j, ‖η j‖ = 1 := fun j ↦ by
    rw [show η j = Complex.exp (Complex.I * ((2 * Real.pi * ansatzNode N j : ℝ) : ℂ)) by
      dsimp [η]; congr 1; push_cast; ring]
    exact cexp_I_mul_norm_p _
  have hcexp_mob : ∀ t j, Complex.exp (Complex.I * (θ t j : ℂ)) =
      Complex.exp (Complex.I * (ψ t : ℂ)) * (η j + w t) / (1 + starRingEnd ℂ (w t) * η j) :=
    fun t j ↦ by
      rw [hθ_eq t]
      exact cexp_kuramotoRealFlow_eq_mobius K N θ₀ hw₀_lt ψ₀ (hη_norm j) j
        (by simpa [θ₀, w₀, ψ₀, η] using cexp_ansatzPhiNode_mobius N hβ₀.1 hβ₀.2 α₀ A₀ j) t
  have hw_ne : ∀ t, w t ≠ 0 := fun t hwt ↦ by
    have hconst := mobiusCoupledFlow_const_of_w_zero (K := K) (N := N) (ψ := ψ t) (by omega)
      (fun j ↦ by rw [hcexp_mob t j, hwt]; simp [η]) (-t)
    have hback : mobiusCoupledFlow K N (-t) (mobiusCoupledFlow K N t x₀) = x₀ := by
      rw [← (mobiusCoupledFlow K N).map_add, neg_add_cancel, Flow.map_zero_apply]
    rw [show mobiusCoupledFlow K N t x₀ = (θ t, (0 : ℂ), ψ t) from
      Prod.ext rfl (Prod.ext hwt rfl), hconst] at hback
    have hw0_eq := congrArg (fun p ↦ ‖p.2.1‖) hback
    dsimp [x₀] at hw0_eq; simp only [norm_zero, hw₀_norm] at hw0_eq; exact hβpos.ne hw0_eq
  let dw : ℝ → ℂ := fun t ↦ (mobiusCoupledField K N (mobiusCoupledFlow K N t x₀)).2.1
  let dψ : ℝ → ℝ := fun t ↦ (mobiusCoupledField K N (mobiusCoupledFlow K N t x₀)).2.2
  have hw_deriv : ∀ t, HasDerivAt w (dw t) t := fun t ↦
    ((ContinuousLinearMap.fst ℝ ℂ ℝ).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin N)) (ℂ × ℝ))).hasFDerivAt.comp_hasDerivAt
        t (hasDerivAt_mobiusCoupledFlow K N x₀ t)
  have hψ_deriv : ∀ t, HasDerivAt ψ (dψ t) t := fun t ↦
    ((ContinuousLinearMap.snd ℝ ℂ ℝ).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin N)) (ℂ × ℝ))).hasFDerivAt.comp_hasDerivAt
        t (hasDerivAt_mobiusCoupledFlow K N x₀ t)
  have hflow_cont : Continuous (fun t ↦ mobiusCoupledFlow K N t x₀) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_mobiusCoupledFlow K N x₀ t).continuousAt
  have hratio_cont : Continuous (fun t ↦ (dw t / w t).im) :=
    Complex.continuous_im.comp
      ((continuous_fst.comp (continuous_snd.comp
        ((lipschitzWith_mobiusCoupledField K N).continuous.comp hflow_cont))).div
        (continuous_fst.comp (continuous_snd.comp hflow_cont)) hw_ne)
  let β : ℝ → ℝ := fun t ↦ ‖w t‖
  let A : ℝ → ℝ := fun t ↦ A₀ - (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, (dw s / w s).im
  let α : ℝ → ℝ := fun t ↦ 2 * A t - ψ t
  have hβ_pos : ∀ t, 0 < β t := fun t ↦ norm_pos_iff.mpr (hw_ne t)
  have hβ_deriv : ∀ t, HasDerivAt β (β t * (dw t / w t).re) t := by
    intro t
    have hnsq : HasDerivAt (fun s ↦ ‖w s‖ ^ 2) (2 * (dw t * starRingEnd ℂ (w t)).re) t := by
      have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hw_deriv t)
      have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hw_deriv t)
      rw [show (fun s ↦ ‖w s‖ ^ 2) = fun s ↦ (w s).re ^ 2 + (w s).im ^ 2 from
        funext fun s ↦ by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring]
      refine ((hre.fun_pow 2).fun_add (him.fun_pow 2)).congr_deriv ?_
      simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply, Nat.cast_ofNat,
        Nat.add_one_sub_one, pow_one, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    have hsqrt := (Real.hasDerivAt_sqrt (sq_pos_of_pos (hβ_pos t)).ne').comp t hnsq
    rw [show ((fun x ↦ √x) ∘ fun s ↦ ‖w s‖ ^ 2) = β from
      funext fun s ↦ Real.sqrt_sq (norm_nonneg _)] at hsqrt
    refine hsqrt.congr_deriv ?_
    rw [Real.sqrt_sq (norm_nonneg _)]
    have hdiv : dw t / w t = dw t * starRingEnd ℂ (w t) / ((β t ^ 2 : ℝ) : ℂ) := by
      have hwc : w t * starRingEnd ℂ (w t) = ((β t ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [div_eq_div_iff (hw_ne t) (Complex.ofReal_ne_zero.mpr (sq_pos_of_pos (hβ_pos t)).ne'),
        ← hwc]; ring
    rw [hdiv, Complex.div_ofReal_re]
    have hβne : ‖w t‖ ≠ 0 := (hβ_pos t).ne'
    dsimp only [β]; field_simp [hβne]
  have hA_deriv : ∀ t, HasDerivAt A (-(1 / 2 : ℝ) * (dw t / w t).im) t := fun t ↦ by
    have hint := intervalIntegral.integral_hasDerivAt_right (hratio_cont.intervalIntegrable 0 t)
      (hratio_cont.stronglyMeasurableAtFilter _ _) hratio_cont.continuousAt
    exact ((hasDerivAt_const t A₀).fun_sub (hint.const_mul (1 / 2 : ℝ))).congr_deriv (by ring)
  have hw_polar : ∀ t, w t = (β t : ℂ) * Complex.exp (-2 * Complex.I * (A t : ℂ)) := by
    let u : ℝ → ℂ := fun t ↦ w t * Complex.exp (2 * Complex.I * (A t : ℂ)) / (β t : ℂ)
    have hu_deriv : ∀ t, HasDerivAt u 0 t := fun t ↦ by
      have hexp := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hA_deriv t)).const_mul
        (2 * Complex.I)).cexp
      have hden := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hβ_deriv t)
      refine (((hw_deriv t).fun_mul hexp).fun_div hden
        (Complex.ofReal_ne_zero.mpr (hβ_pos t).ne')).congr_deriv ?_
      have hsplit : dw t = w t * (((dw t / w t).re : ℂ) + ((dw t / w t).im : ℂ) * Complex.I) := by
        rw [Complex.re_add_im, mul_div_cancel₀ _ (hw_ne t)]
      rw [div_eq_zero_iff]; left
      simp only [Function.comp_apply, Complex.ofRealCLM_apply]; push_cast
      linear_combination (β t : ℂ) * Complex.exp (2 * Complex.I * (A t : ℂ)) * hsplit
    have hu0 : u 0 = 1 := by
      change w 0 * Complex.exp (2 * Complex.I * (A 0 : ℂ)) / (β 0 : ℂ) = 1
      have hw0' : w 0 = w₀ := by simp [w, x₀, Flow.map_zero_apply]
      have hA0' : A 0 = A₀ := by simp [A]
      have hβ0' : β 0 = β₀ := by simp [β, hw0', hw₀_norm]
      rw [hw0', hA0', hβ0']; dsimp [w₀]
      rw [mul_assoc, ← Complex.exp_add,
        show -2 * Complex.I * (A₀ : ℂ) + 2 * Complex.I * (A₀ : ℂ) = 0 by ring,
        Complex.exp_zero, mul_one, div_self (Complex.ofReal_ne_zero.mpr hβpos.ne')]
    intro t
    have h1 := (div_eq_iff (Complex.ofReal_ne_zero.mpr (hβ_pos t).ne')).mp
      ((is_const_of_deriv_eq_zero (fun s ↦ (hu_deriv s).differentiableAt)
        (fun s ↦ (hu_deriv s).deriv) t 0).trans hu0)
    rw [one_mul] at h1
    calc w t = w t * Complex.exp (2 * Complex.I * (A t : ℂ)) *
            Complex.exp (-2 * Complex.I * (A t : ℂ)) := by
          rw [mul_assoc, ← Complex.exp_add,
            show 2 * Complex.I * (A t : ℂ) + -2 * Complex.I * (A t : ℂ) = 0 by ring,
            Complex.exp_zero, mul_one]
      _ = (β t : ℂ) * Complex.exp (-2 * Complex.I * (A t : ℂ)) := by rw [h1]
  have hzt_t : ∀ t, orderParam K N (θ t) * Complex.exp (-Complex.I * (ψ t : ℂ)) =
      (K : ℂ) * (β t : ℂ) * Complex.exp (-2 * Complex.I * (A t : ℂ)) *
        ((kuramotoBN N (A t) (β t) : ℂ) - Complex.I * (kuramotoDN N (A t) (β t) : ℂ)) := fun t ↦ by
    have hψ : ψ t = 2 * A t - α t := by dsimp [α]; ring
    have hord_eq : orderParam K N (θ t) = orderParam K N (ansatzPhiVec N (α t) (β t) (A t)) := by
      rw [orderParam_def, orderParam_def]; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hcexp_mob t j, hw_polar t, ansatzPhiVec_apply,
        cexp_ansatzPhiNode_mobius N (hβ_pos t).le (hw_lt t) (α t) (A t) j, hψ]
    rw [hord_eq, hψ]; exact zt_ansatzPhiVec_eq K (by omega) (hβ_pos t).le (hw_lt t) (α t) (A t)
  have hratio_eq : ∀ t, dw t / w t =
      (((K / 2) * (1 - β t ^ 2) * kuramotoBN N (A t) (β t) : ℝ) : ℂ) -
        Complex.I * (((K / 2) * (1 - β t ^ 2) * kuramotoDN N (A t) (β t) : ℝ) : ℂ) := fun t ↦ by
    have hdw_eq : dw t = (1 / 2 : ℂ) * ((1 - β t ^ 2 : ℝ) : ℂ) *
        (orderParam K N (θ t) * Complex.exp (-Complex.I * (ψ t : ℂ))) := by
      dsimp [dw]; rw [mobiusCoupledField_snd_fst, unitDiskClamp_eq_self (hw_lt t).le]
    have hdw_simp : dw t = w t *
        ((((K / 2) * (1 - β t ^ 2) * kuramotoBN N (A t) (β t) : ℝ) : ℂ) -
          Complex.I * (((K / 2) * (1 - β t ^ 2) * kuramotoDN N (A t) (β t) : ℝ) : ℂ)) := by
      rw [hdw_eq, hzt_t t, hw_polar t]; push_cast; ring
    rw [hdw_simp, mul_div_cancel_left₀ _ (hw_ne t)]
  refine ⟨α, β, A, ?_, ?_, ?_, ?_⟩
  · rw [isReduced3DSolution_iff]
    refine ⟨fun t ↦ ⟨(hβ_pos t).le, hw_lt t⟩, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
    · refine (hβ_deriv t).congr_deriv ?_
      rw [hratio_eq t]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, zero_mul, mul_zero, sub_zero]; ring
    · refine (((hA_deriv t).const_mul (2 : ℝ)).fun_sub (hψ_deriv t)).congr_deriv ?_
      have hdψ_eq : dψ t = -K * β t ^ 2 * kuramotoDN N (A t) (β t) := by
        dsimp [dψ]; rw [mobiusCoupledField_def]; dsimp only
        rw [unitDiskClamp_eq_self (hw_lt t).le, hzt_t t, hw_polar t]
        exact im_zt_mul_conj_w K (β t) (kuramotoBN N (A t) (β t)) (kuramotoDN N (A t) (β t)) (A t)
      rw [hratio_eq t, hdψ_eq]
      simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, zero_mul, one_mul, zero_sub]; ring
    · refine (hA_deriv t).congr_deriv ?_
      rw [hratio_eq t]
      simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, zero_mul, one_mul, zero_sub]; ring
  · change 2 * A 0 - ψ 0 = α₀
    have hA0' : A 0 = A₀ := by simp [A]
    have hψ0' : ψ 0 = ψ₀ := by simp [ψ, x₀, Flow.map_zero_apply]
    rw [hA0', hψ0']; dsimp [ψ₀]; ring
  · change ‖w 0‖ = β₀; simp [w, x₀, Flow.map_zero_apply, hw₀_norm]
  · simp [A]

private lemma isReduced3DSolution_to_mobiusCoupledFlow {K : ℝ} {N : ℕ} (hN : 2 ≤ N)
    {α β A : ℝ → ℝ} (hsol : IsReduced3DSolution K N α β A) (t : ℝ) :
    mobiusCoupledFlow K N t
        (ansatzPhiVec N (α 0) (β 0) (A 0),
          (β 0 : ℂ) * Complex.exp (-2 * Complex.I * (A 0 : ℂ)),
          2 * A 0 - α 0) =
      (ansatzPhiVec N (α t) (β t) (A t),
        (β t : ℂ) * Complex.exp (-2 * Complex.I * (A t : ℂ)),
        2 * A t - α t) := by
  obtain ⟨hβmem, hβd, hαd, hAd⟩ := isReduced3DSolution_iff.mp hsol
  let γ : ℝ → EuclideanSpace ℝ (Fin N) × ℂ × ℝ := fun s ↦
    (ansatzPhiVec N (α s) (β s) (A s),
      (β s : ℂ) * Complex.exp (-2 * Complex.I * (A s : ℂ)), 2 * A s - α s)
  have hγ_deriv : ∀ s, HasDerivAt γ (mobiusCoupledField K N (γ s)) s := fun s ↦ by
    have hβs := hβmem s
    have hnorm_w : ‖(β s : ℂ) * Complex.exp (-2 * Complex.I * (A s : ℂ))‖ = β s := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hβs.1,
        cexp_neg_two_I_norm_p, mul_one]
    have hwc : unitDiskClamp ((β s : ℂ) * Complex.exp (-2 * Complex.I * (A s : ℂ))) =
        (β s : ℂ) * Complex.exp (-2 * Complex.I * (A s : ℂ)) :=
      unitDiskClamp_eq_self (hnorm_w.trans_le hβs.2.le)
    have hzt := zt_ansatzPhiVec_eq K hN hβs.1 hβs.2 (α s) (A s)
    have hw_d : HasDerivAt (fun τ ↦ (β τ : ℂ) * Complex.exp (-2 * Complex.I * (A τ : ℂ)))
        (mobiusCoupledField K N (γ s)).2.1 s := by
      have hβc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hβd s)
      have hAc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hAd s)
      refine (hβc.fun_mul ((hAc.const_mul (-2 * Complex.I)).cexp)).congr_deriv ?_
      rw [mobiusCoupledField_snd_fst]
      simp only [Function.comp_apply, Complex.ofRealCLM_apply]
      change _ = (1 / 2 : ℂ) * ((1 - ‖unitDiskClamp ((β s : ℂ) *
          Complex.exp (-2 * Complex.I * (A s : ℂ)))‖ ^ 2 : ℝ) : ℂ) *
        (orderParam K N (ansatzPhiVec N (α s) (β s) (A s)) *
          Complex.exp (-Complex.I * ((2 * A s - α s : ℝ) : ℂ)))
      rw [hwc, hnorm_w, hzt]; push_cast; ring
    have hψ_d : HasDerivAt (fun τ ↦ 2 * A τ - α τ) (mobiusCoupledField K N (γ s)).2.2 s := by
      refine (((hAd s).const_mul (2 : ℝ)).fun_sub (hαd s)).congr_deriv ?_
      rw [mobiusCoupledField_def]
      change 2 * ((K / 4) * (1 - β s ^ 2) * kuramotoDN N (A s) (β s)) -
          (K / 2) * (1 + β s ^ 2) * kuramotoDN N (A s) (β s) =
        (orderParam K N (ansatzPhiVec N (α s) (β s) (A s)) *
          Complex.exp (-Complex.I * ((2 * A s - α s : ℝ) : ℂ)) *
          starRingEnd ℂ (unitDiskClamp ((β s : ℂ) * Complex.exp (-2 * Complex.I * (A s : ℂ))))).im
      rw [hwc, hzt, im_zt_mul_conj_w]; ring
    exact ((hasDerivAt_ansatzPhiVec_of_isReduced3DSolution hN hsol s).prodMk
      (hw_d.prodMk hψ_d)).congr_deriv (by rw [mobiusCoupledField_def])
  exact congrFun (ODE_solution_unique_univ
    (fun _ ↦ (lipschitzWith_mobiusCoupledField K N).lipschitzOnWith)
    (fun s ↦ ⟨hasDerivAt_mobiusCoupledFlow K N (γ 0) s, Set.mem_univ _⟩)
    (fun s ↦ ⟨hγ_deriv s, Set.mem_univ _⟩) (Flow.map_zero_apply _ _)) t

private lemma isReduced3DSolution_beta_zero_iff {K : ℝ} {N : ℕ} (hN : 2 ≤ N)
    {α β A : ℝ → ℝ} (hsol : IsReduced3DSolution K N α β A) (t : ℝ) :
    β t = 0 ↔ β 0 = 0 := by
  have hflow := isReduced3DSolution_to_mobiusCoupledFlow hN hsol
  have hzero : ∀ s τ, β s = 0 →
      mobiusCoupledFlow K N τ (ansatzPhiVec N (α s) (β s) (A s),
        (β s : ℂ) * Complex.exp (-2 * Complex.I * (A s : ℂ)), 2 * A s - α s) =
      (ansatzPhiVec N (α s) (β s) (A s),
        (β s : ℂ) * Complex.exp (-2 * Complex.I * (A s : ℂ)), 2 * A s - α s) := fun s τ hβs ↦ by
    have hc := mobiusCoupledFlow_const_of_w_zero (K := K) (N := N) hN (ψ := 2 * A s - α s)
      (fun j ↦ by
        rw [ansatzPhiVec_apply,
          cexp_ansatzPhiNode_mobius N (hsol.1 s).1 (hsol.1 s).2 (α s) (A s) j, hβs]; simp) τ
    simpa [hβs] using hc
  refine ⟨fun hβt ↦ ?_, fun hβ0 ↦ ?_⟩
  · set x₀ := (ansatzPhiVec N (α 0) (β 0) (A 0),
      (β 0 : ℂ) * Complex.exp (-2 * Complex.I * (A 0 : ℂ)), 2 * A 0 - α 0)
    have hback : mobiusCoupledFlow K N (-t) (mobiusCoupledFlow K N t x₀) = x₀ := by
      rw [← (mobiusCoupledFlow K N).map_add, neg_add_cancel, Flow.map_zero_apply]
    rw [hflow t, hzero t (-t) hβt] at hback
    have hn := congrArg (fun p ↦ ‖p.2.1‖) hback
    dsimp only [x₀] at hn
    simp only [hβt, Complex.ofReal_zero, zero_mul, norm_zero, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, cexp_neg_two_I_norm_p, mul_one, abs_of_nonneg (hsol.1 0).1] at hn
    exact hn.symm
  · have hmt := hflow t; rw [hzero 0 t hβ0] at hmt
    have hn := congrArg (fun p ↦ ‖p.2.1‖) hmt
    simp only [hβ0, Complex.ofReal_zero, zero_mul, norm_zero, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, cexp_neg_two_I_norm_p, mul_one, abs_of_nonneg (hsol.1 t).1] at hn
    exact hn.symm

/-- Uniqueness of solutions to the reduced 3D ODE system for `3 ≤ N`. -/
theorem isReduced3DSolution_unique {K : ℝ} {N : ℕ} (hN : 3 ≤ N)
    {α₁ β₁ A₁ α₂ β₂ A₂ : ℝ → ℝ}
    (h1 : IsReduced3DSolution K N α₁ β₁ A₁) (h2 : IsReduced3DSolution K N α₂ β₂ A₂)
    (hα0 : α₁ 0 = α₂ 0) (hβ0 : β₁ 0 = β₂ 0) (hA0 : A₁ 0 = A₂ 0) :
    α₁ = α₂ ∧ β₁ = β₂ ∧ A₁ = A₂ := by
  have hm1 := isReduced3DSolution_to_mobiusCoupledFlow (by omega) h1
  have hm2 := isReduced3DSolution_to_mobiusCoupledFlow (by omega) h2
  have heq_t : ∀ t, ((β₁ t : ℂ) * Complex.exp (-2 * Complex.I * (A₁ t : ℂ)), 2 * A₁ t - α₁ t) =
      ((β₂ t : ℂ) * Complex.exp (-2 * Complex.I * (A₂ t : ℂ)), 2 * A₂ t - α₂ t) := fun t ↦
    congrArg Prod.snd (show (ansatzPhiVec N (α₁ t) (β₁ t) (A₁ t),
          (β₁ t : ℂ) * Complex.exp (-2 * Complex.I * (A₁ t : ℂ)), 2 * A₁ t - α₁ t) = _ by
      rw [← hm1 t, hα0, hβ0, hA0, hm2 t])
  have hβ_eq : β₁ = β₂ := by
    ext t; have hw := congrArg (fun p ↦ ‖p.1‖) (heq_t t)
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, cexp_neg_two_I_norm_p, mul_one,
      abs_of_nonneg (h1.1 t).1, abs_of_nonneg (h2.1 t).1] at hw; exact hw
  have hψ_eq : ∀ t, 2 * A₁ t - α₁ t = 2 * A₂ t - α₂ t := fun t ↦ congrArg Prod.snd (heq_t t)
  by_cases hβz : β₁ 0 = 0
  · have hβ_zero : ∀ t, β₁ t = 0 := fun t ↦
      (isReduced3DSolution_beta_zero_iff (by omega) h1 t).mpr hβz
    have hA1_c : ∀ t, A₁ t = A₁ 0 := fun t ↦
      is_const_of_deriv_eq_zero (fun s ↦ (h1.2.2.2 s).differentiableAt)
        (fun s ↦ by rw [(h1.2.2.2 s).deriv, hβ_zero s, kuramotoDN_beta_zero hN]; ring) t 0
    have hA2_c : ∀ t, A₂ t = A₂ 0 := fun t ↦
      is_const_of_deriv_eq_zero (fun s ↦ (h2.2.2.2 s).differentiableAt)
        (fun s ↦ by rw [(h2.2.2.2 s).deriv, ← hβ_eq, hβ_zero s, kuramotoDN_beta_zero hN]; ring) t 0
    have hA_eq : A₁ = A₂ := by ext t; rw [hA1_c t, hA2_c t, hA0]
    exact ⟨by ext t; linarith [hψ_eq t, congrFun hA_eq t], hβ_eq, hA_eq⟩
  · have hβ_pos : ∀ t, 0 < β₁ t := fun t ↦ lt_of_le_of_ne (h1.1 t).1 fun h0 ↦
      hβz ((isReduced3DSolution_beta_zero_iff (by omega) h1 t).mp h0.symm)
    have hexp_eq : ∀ t, Complex.exp (Complex.I * ((2 * (A₁ t - A₂ t) : ℝ) : ℂ)) = 1 := fun t ↦ by
      have hw := congrArg Prod.fst (heq_t t); rw [← hβ_eq] at hw
      have hmul := congrArg (· * Complex.exp (2 * Complex.I * (A₁ t : ℂ)))
        (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hβ_pos t).ne') hw)
      rw [← Complex.exp_add, ← Complex.exp_add,
        show -2 * Complex.I * (A₁ t : ℂ) + 2 * Complex.I * (A₁ t : ℂ) = 0 by ring,
        Complex.exp_zero] at hmul
      convert hmul.symm using 2; push_cast; ring
    have hA_eq : A₁ = A₂ := by
      ext t; by_contra hne
      let ad : ℝ → ℝ := fun s ↦ |A₁ s - A₂ s|
      have had_cont : Continuous ad :=
        ((continuous_iff_continuousAt.mpr fun s ↦ (h1.2.2.2 s).continuousAt).sub
          (continuous_iff_continuousAt.mpr fun s ↦ (h2.2.2.2 s).continuousAt)).abs
      have had0 : ad 0 = 0 := by simp [ad, hA0]
      have had_ne : ∀ s, ad s ≠ Real.pi / 2 := fun s hs ↦ by
        have hs' := hexp_eq s
        rcases eq_or_eq_neg_of_abs_eq hs with hpos | hneg
        · rw [show 2 * (A₁ s - A₂ s) = Real.pi by linarith,
            mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I] at hs'; norm_num at hs'
        · rw [show 2 * (A₁ s - A₂ s) = -Real.pi by linarith,
            Complex.ofReal_neg, mul_neg, Complex.exp_neg, mul_comm Complex.I (Real.pi : ℂ),
            Complex.exp_pi_mul_I] at hs'; norm_num at hs'
      have had_ge : Real.pi ≤ ad t := by
        obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (hexp_eq t)
        have him : 2 * (A₁ t - A₂ t) = (k : ℝ) * (2 * Real.pi) := by
          have := congrArg Complex.im hk
          have h1' : (Complex.I * ((2 * (A₁ t - A₂ t) : ℝ) : ℂ)).im = 2 * (A₁ t - A₂ t) := by simp
          rw [h1'] at this; simpa [mul_comm] using this
        have hdk : A₁ t - A₂ t = (k : ℝ) * Real.pi := by linarith
        have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
          exact_mod_cast Int.one_le_abs fun h0 ↦ hne (sub_eq_zero.mp (by rw [hdk, h0]; simp))
        dsimp [ad]; rw [hdk, abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos]
      have hmem : Real.pi / 2 ∈ Set.Icc (ad 0) (ad t) :=
        ⟨by rw [had0]; positivity, by linarith [Real.pi_pos]⟩
      rcases le_or_gt 0 t with ht | ht
      · obtain ⟨s, _, hs⟩ := intermediate_value_Icc ht had_cont.continuousOn hmem
        exact had_ne s hs
      · obtain ⟨s, _, hs⟩ := intermediate_value_Icc' ht.le had_cont.continuousOn hmem
        exact had_ne s hs
    exact ⟨by ext t; linarith [hψ_eq t, congrFun hA_eq t], hβ_eq, hA_eq⟩

private lemma monotone_beta_sq_div_one_sub_mul_exp {K : ℝ} (hK : 0 < K) {N : ℕ} (hN : 3 ≤ N)
    {α β A : ℝ → ℝ} (hsol : IsReduced3DSolution K N α β A) :
    Monotone (fun t ↦ (β t ^ 2 / (1 - β t ^ 2)) * Real.exp (-(K / 3) * t)) := by
  obtain ⟨hβmem, hβd, _, _⟩ := isReduced3DSolution_iff.mp hsol
  have hd : ∀ t, HasDerivAt (fun s ↦ (β s ^ 2 / (1 - β s ^ 2)) * Real.exp (-(K / 3) * s))
      ((β t ^ 2 / (1 - β t ^ 2)) * (K * kuramotoBN N (A t) (β t) - K / 3) *
        Real.exp (-(K / 3) * t)) t := fun t ↦ by
    have h1β : 0 < 1 - β t ^ 2 := by nlinarith [(hβmem t).1, (hβmem t).2]
    have hsq := (hβd t).fun_pow 2
    have hquot := hsq.fun_div ((hasDerivAt_const t (1 : ℝ)).fun_sub hsq) h1β.ne'
    have hexp := ((hasDerivAt_id t).const_mul (-(K / 3))).exp
    refine (hquot.fun_mul hexp).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one, id_eq]
    field_simp [h1β.ne']; ring
  refine monotone_of_deriv_nonneg (fun t ↦ (hd t).differentiableAt) fun t ↦ ?_
  rw [(hd t).deriv]
  have hβt := hβmem t
  have h1β : 0 < 1 - β t ^ 2 := by nlinarith [hβt.1, hβt.2]
  have hKBN : 0 ≤ K * kuramotoBN N (A t) (β t) - K / 3 := by
    nlinarith [(kuramotoBN_lower_bound hN hβt.1 hβt.2 (A t)).2.2]
  positivity

/-- Quantitative backward exponential decay of `β(t)^2` along any solution of the reduced 3D ODE
system for `K > 0` and `3 ≤ N`. -/
theorem reduced3DSolution_beta_sq_le_at_nonpos {K : ℝ} (hK : 0 < K) {N : ℕ} (hN : 3 ≤ N)
    {α β A : ℝ → ℝ} (hsol : IsReduced3DSolution K N α β A) {t : ℝ} (ht : t ≤ 0) :
    β t ^ 2 ≤ (β 0 ^ 2 / (1 - β 0 ^ 2)) * Real.exp ((K / 3) * t) := by
  have hmono := monotone_beta_sq_div_one_sub_mul_exp hK hN hsol ht
  simp only [mul_zero, Real.exp_zero, mul_one] at hmono
  have h1β_pos : 0 < 1 - β t ^ 2 := by nlinarith [(hsol.1 t).1, (hsol.1 t).2]
  have hstep : β t ^ 2 / (1 - β t ^ 2) ≤ (β 0 ^ 2 / (1 - β 0 ^ 2)) * Real.exp ((K / 3) * t) := by
    have hmul := mul_le_mul_of_nonneg_right hmono (Real.exp_pos ((K / 3) * t)).le
    rw [mul_assoc, ← Real.exp_add, show -(K / 3) * t + (K / 3) * t = 0 by ring, Real.exp_zero,
      mul_one] at hmul; exact hmul
  exact ((le_div_iff₀ h1β_pos).mpr (by nlinarith [sq_nonneg (β t)])).trans hstep

/-- Quantitative forward exponential convergence of `1 - β(t)` to `0` along any solution of the
reduced 3D ODE system with `K > 0`, `3 ≤ N`, and `0 < β(0)`. -/
theorem reduced3DSolution_one_sub_beta_le_at_nonneg {K : ℝ} (hK : 0 < K) {N : ℕ} (hN : 3 ≤ N)
    {α β A : ℝ → ℝ} (hsol : IsReduced3DSolution K N α β A) (hβ0_pos : 0 < β 0)
    {t : ℝ} (ht : 0 ≤ t) :
    1 - β t ≤ ((1 - β 0 ^ 2) / β 0 ^ 2) * Real.exp (-(K / 3) * t) := by
  have hmono := monotone_beta_sq_div_one_sub_mul_exp hK hN hsol ht
  simp only [mul_zero, Real.exp_zero, mul_one] at hmono
  have hβt := hsol.1 t; have hβ0 := hsol.1 0
  have h1βt : 0 < 1 - β t ^ 2 := by nlinarith [hβt.1, hβt.2]
  have h1β0 : 0 < 1 - β 0 ^ 2 := by nlinarith [hβ0.1, hβ0.2]
  have hcomb : β 0 ^ 2 / (1 - β 0 ^ 2) ≤ (1 / (1 - β t ^ 2)) * Real.exp (-(K / 3) * t) :=
    hmono.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by nlinarith [hβt.1, hβt.2]) h1βt.le) (Real.exp_pos _).le)
  have hmul := mul_le_mul_of_nonneg_left hcomb
    (mul_pos h1βt (div_pos h1β0 (sq_pos_of_pos hβ0_pos))).le
  have h1 : 1 - β t ^ 2 =
      (1 - β t ^ 2) * ((1 - β 0 ^ 2) / β 0 ^ 2) * (β 0 ^ 2 / (1 - β 0 ^ 2)) := by
    field_simp [h1β0.ne', hβ0_pos.ne']
  have h2 : (1 - β t ^ 2) * ((1 - β 0 ^ 2) / β 0 ^ 2) *
      ((1 / (1 - β t ^ 2)) * Real.exp (-(K / 3) * t)) =
      ((1 - β 0 ^ 2) / β 0 ^ 2) * Real.exp (-(K / 3) * t) := by field_simp [h1βt.ne']
  nlinarith [hβt.1, hβt.2]

/-- Backward asymptotic convergence `β(t) → 0` as `t → -∞` for `K > 0` and `3 ≤ N`. -/
theorem reduced3DSolution_beta_tendsto_zero_atBot {K : ℝ} (hK : 0 < K) {N : ℕ} (hN : 3 ≤ N)
    {α β A : ℝ → ℝ} (hsol : IsReduced3DSolution K N α β A) :
    Tendsto β atBot (𝓝 0) := by
  have hsq : Tendsto (fun t ↦ β t ^ 2) atBot (𝓝 0) := by
    refine squeeze_zero' (g := fun t ↦ (β 0 ^ 2 / (1 - β 0 ^ 2)) * Real.exp ((K / 3) * t))
      (Eventually.of_forall fun t ↦ sq_nonneg (β t)) ?_ ?_
    · filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
      exact reduced3DSolution_beta_sq_le_at_nonpos hK hN hsol ht
    · simpa using (Real.tendsto_exp_atBot.comp
        (Filter.Tendsto.const_mul_atBot (by positivity) tendsto_id)).const_mul
          (β 0 ^ 2 / (1 - β 0 ^ 2))
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  simp only [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun t ↦ Real.sqrt_sq (hsol.1 t).1

/-- Forward asymptotic convergence `β(t) → 1` as `t → +∞` for `K > 0`, `3 ≤ N`, and `0 < β(0)`. -/
theorem reduced3DSolution_beta_tendsto_one_atTop {K : ℝ} (hK : 0 < K) {N : ℕ} (hN : 3 ≤ N)
    {α β A : ℝ → ℝ} (hsol : IsReduced3DSolution K N α β A) (hβ0_pos : 0 < β 0) :
    Tendsto β atTop (𝓝 1) := by
  have hsub : Tendsto (fun t ↦ 1 - β t) atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun t ↦ ((1 - β 0 ^ 2) / β 0 ^ 2) * Real.exp (-(K / 3) * t))
      (Eventually.of_forall fun t ↦ sub_nonneg.mpr (hsol.1 t).2.le) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact reduced3DSolution_one_sub_beta_le_at_nonneg hK hN hsol hβ0_pos ht
    · simpa using (Real.tendsto_exp_atBot.comp
        (Filter.Tendsto.const_mul_atTop_of_neg (by linarith : -(K / 3) < 0) tendsto_id)).const_mul
          ((1 - β 0 ^ 2) / β 0 ^ 2)
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hsub

private lemma unstableRealVec_sub_incoherent_eq {N : ℕ} (hN : 1 ≤ N) (q β A : ℝ) (i : Fin N) :
    unstableRealVec N q β A i - incoherentEquilibrium N q i =
      -2 * Real.arctan (β * Real.sin (2 * (Real.pi * ansatzNode N i + A)) /
          (1 + β * Real.cos (2 * (Real.pi * ansatzNode N i + A)))) +
        (2 / (N : ℝ)) * ∑ j : Fin N,
          Real.arctan (β * Real.sin (2 * (Real.pi * ansatzNode N j + A)) /
            (1 + β * Real.cos (2 * (Real.pi * ansatzNode N j + A)))) := by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v i) (unstableRealVec_beta_zero hN q A)
  rw [← h0, unstableRealVec_apply, unstableRealVec_apply, ansatzPhiNode_def, ansatzPhiNode_def,
    ansatzPhi_def, ansatzPhi_def, alphaOfMeanPhase_def, alphaOfMeanPhase_def]
  simp only [ansatzVarphi_def, zero_mul, zero_div, Real.arctan_zero, mul_zero, sub_zero,
    Finset.sum_sub_distrib, ← Finset.mul_sum]; ring

private lemma abs_unstableRealVec_sub_incoherent_le {N : ℕ} (hN : 1 ≤ N) (q : ℝ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (A : ℝ) (i : Fin N) :
    |unstableRealVec N q β A i - incoherentEquilibrium N q i| ≤ 4 * β / (1 - β) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hterm : ∀ j : Fin N,
      |Real.arctan (β * Real.sin (2 * (Real.pi * ansatzNode N j + A)) /
        (1 + β * Real.cos (2 * (Real.pi * ansatzNode N j + A))))| ≤ β / (1 - β) := fun j ↦ by
    refine (abs_arctan_le_abs _).trans ?_
    have hden_ge : 1 - β ≤ 1 + β * Real.cos (2 * (Real.pi * ansatzNode N j + A)) := by
      nlinarith [Real.neg_one_le_cos (2 * (Real.pi * ansatzNode N j + A))]
    rw [abs_div, abs_of_pos (lt_of_lt_of_le h1β hden_ge), abs_mul, abs_of_nonneg hβ0]
    exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hβ0)
      h1β hden_ge).trans_eq (by rw [mul_one])
  rw [unstableRealVec_sub_incoherent_eq hN q β A i]
  refine (abs_add_le _ _).trans ?_
  have ha : |-2 * Real.arctan (β * Real.sin (2 * (Real.pi * ansatzNode N i + A)) /
      (1 + β * Real.cos (2 * (Real.pi * ansatzNode N i + A))))| ≤ 2 * (β / (1 - β)) := by
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (hterm i) (by norm_num)
  have hb : |(2 / (N : ℝ)) * ∑ j : Fin N,
      Real.arctan (β * Real.sin (2 * (Real.pi * ansatzNode N j + A)) /
        (1 + β * Real.cos (2 * (Real.pi * ansatzNode N j + A))))| ≤ 2 * (β / (1 - β)) := by
    rw [abs_mul, abs_of_pos (div_pos (by norm_num) hNpos)]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hterm j)
      (by positivity)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hNpos.ne']
  linarith [show 2 * (β / (1 - β)) + 2 * (β / (1 - β)) = 4 * β / (1 - β) by ring]

/-- Forward inclusion: every point of the explicit parametrized manifold lies in the global
unstable manifold `kuramotoUnstableSet` of the incoherent equilibrium. -/
theorem unstableParamSet_subset_kuramotoUnstableSet {K : ℝ} (hK : 0 < K) {N : ℕ} (hN : 3 ≤ N)
    (q : ℝ) :
    unstableParamSet N (q : AddCircle (2 * Real.pi)) ⊆
      kuramotoUnstableSet K N (torusProj (incoherentEquilibrium N q)) := by
  intro θ hθ
  rw [mem_unstableParamSet_iff_exists_unstableRealVec (by omega)] at hθ
  obtain ⟨β₀, hβ₀, A₀, _, rfl⟩ := hθ
  obtain ⟨α, β, A, hsol, hα0, hβ0, hA0⟩ :=
    exists_isReduced3DSolution K hN (alphaOfMeanPhase N q β₀ A₀) hβ₀ A₀
  have hflow : ∀ t, kuramotoRealFlow K N t (unstableRealVec N q β₀ A₀) =
      unstableRealVec N q (β t) (A t) := fun t ↦ by
    have h1 := kuramotoRealFlow_ansatzPhiVec_of_isReduced3DSolution (by omega) hsol t
    rw [hα0, hβ0, hA0, ← unstableRealVec_def] at h1
    have hmean := kuramotoMeanPhase_flow_eq K N t (unstableRealVec N q β₀ A₀)
    rw [h1, kuramotoMeanPhase_unstableRealVec (by omega),
      kuramotoMeanPhase_ansatzPhiVec (by omega)] at hmean
    rw [h1, show α t = alphaOfMeanPhase N q (β t) (A t) by rw [alphaOfMeanPhase_def]; linarith,
      ← unstableRealVec_def]
  have hcoord_lim : Tendsto (fun t ↦ WithLp.equiv 2 (Fin N → ℝ)
      (kuramotoRealFlow K N t (unstableRealVec N q β₀ A₀)))
      atBot (𝓝 (WithLp.equiv 2 (Fin N → ℝ) (incoherentEquilibrium N q))) := by
    rw [tendsto_pi_nhds]; intro i
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun t ↦ 4 * β t / (1 - β t)) (fun t ↦ norm_nonneg _) (fun t ↦ ?_) ?_
    · change ‖kuramotoRealFlow K N t (unstableRealVec N q β₀ A₀) i -
        incoherentEquilibrium N q i‖ ≤ _
      rw [hflow t, Real.norm_eq_abs]
      exact abs_unstableRealVec_sub_incoherent_le (by omega) q (hsol.1 t).1 (hsol.1 t).2 (A t) i
    · have hβ_lim := reduced3DSolution_beta_tendsto_zero_atBot hK hN hsol
      have hdiv := (hβ_lim.const_mul (4 : ℝ)).div
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hβ_lim) (by norm_num : (1 : ℝ) - 0 ≠ 0)
      simpa using hdiv.congr (f₂ := fun t ↦ 4 * β t / (1 - β t)) fun _ ↦ rfl
  rw [mem_kuramotoUnstableSet_iff,
    show (fun t ↦ kuramotoTorusFlow K N t (torusProj (unstableRealVec N q β₀ A₀))) =
        fun t ↦ torusProj (kuramotoRealFlow K N t (unstableRealVec N q β₀ A₀)) from
      funext fun t ↦ kuramotoTorusFlow_torusProj K N t _]
  exact ((continuous_torusProj N).tendsto _).comp
    (((EuclideanSpace.equiv (Fin N) ℝ).symm.continuous.tendsto _).comp hcoord_lim)

end Reduced3DSystem

/-! ### 2. Cartesian Parametrization `hatPhi`, Rank-2 Tangent Space, and Injectivity (Step 3) -/

section CartesianParametrization

/-- Cartesian parametrization `\hat{\phi}(x, y)` of the unstable manifold slice near `\theta^N_q`
in coordinates `(x, y) = (\beta \cos(2A), \beta \sin(2A))` on the open unit disk. -/
noncomputable def hatPhi (N : ℕ) (q : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin N) :=
  (WithLp.equiv 2 (Fin N → ℝ)).symm fun i ↦
    incoherentEquilibrium N q i -
      2 * Real.arctan ((p.1 * Real.sin (2 * Real.pi * ansatzNode N i) +
          p.2 * Real.cos (2 * Real.pi * ansatzNode N i)) /
        (1 + p.1 * Real.cos (2 * Real.pi * ansatzNode N i) -
          p.2 * Real.sin (2 * Real.pi * ansatzNode N i))) +
      (2 / (N : ℝ)) * ∑ j : Fin N, Real.arctan
        ((p.1 * Real.sin (2 * Real.pi * ansatzNode N j) +
            p.2 * Real.cos (2 * Real.pi * ansatzNode N j)) /
          (1 + p.1 * Real.cos (2 * Real.pi * ansatzNode N j) -
            p.2 * Real.sin (2 * Real.pi * ansatzNode N j)))

theorem hatPhi_def (N : ℕ) (q : ℝ) (p : ℝ × ℝ) :
    hatPhi N q p =
      (WithLp.equiv 2 (Fin N → ℝ)).symm fun i ↦
        incoherentEquilibrium N q i -
          2 * Real.arctan ((p.1 * Real.sin (2 * Real.pi * ansatzNode N i) +
              p.2 * Real.cos (2 * Real.pi * ansatzNode N i)) /
            (1 + p.1 * Real.cos (2 * Real.pi * ansatzNode N i) -
              p.2 * Real.sin (2 * Real.pi * ansatzNode N i))) +
          (2 / (N : ℝ)) * ∑ j : Fin N, Real.arctan
            ((p.1 * Real.sin (2 * Real.pi * ansatzNode N j) +
                p.2 * Real.cos (2 * Real.pi * ansatzNode N j)) /
              (1 + p.1 * Real.cos (2 * Real.pi * ansatzNode N j) -
                p.2 * Real.sin (2 * Real.pi * ansatzNode N j))) := by rfl

@[simp, grind =]
theorem hatPhi_apply (N : ℕ) (q : ℝ) (p : ℝ × ℝ) (i : Fin N) :
    hatPhi N q p i =
      incoherentEquilibrium N q i -
        2 * Real.arctan ((p.1 * Real.sin (2 * Real.pi * ansatzNode N i) +
            p.2 * Real.cos (2 * Real.pi * ansatzNode N i)) /
          (1 + p.1 * Real.cos (2 * Real.pi * ansatzNode N i) -
            p.2 * Real.sin (2 * Real.pi * ansatzNode N i))) +
        (2 / (N : ℝ)) * ∑ j : Fin N, Real.arctan
          ((p.1 * Real.sin (2 * Real.pi * ansatzNode N j) +
              p.2 * Real.cos (2 * Real.pi * ansatzNode N j)) /
            (1 + p.1 * Real.cos (2 * Real.pi * ansatzNode N j) -
              p.2 * Real.sin (2 * Real.pi * ansatzNode N j))) := by rfl

@[simp]
theorem hatPhi_zero (N : ℕ) (q : ℝ) : hatPhi N q (0, 0) = incoherentEquilibrium N q := by
  ext i; simp [hatPhi_apply]

/-- Polar-to-Cartesian equivalence: `hatPhi N q (β cos(2A), β sin(2A)) = unstableRealVec N q β A`.
-/
theorem hatPhi_polar {N : ℕ} (hN : 1 ≤ N) (q β A : ℝ) :
    hatPhi N q (β * Real.cos (2 * A), β * Real.sin (2 * A)) = unstableRealVec N q β A := by
  ext i
  have htrig : ∀ j : Fin N,
      (β * Real.cos (2 * A) * Real.sin (2 * Real.pi * ansatzNode N j) +
          β * Real.sin (2 * A) * Real.cos (2 * Real.pi * ansatzNode N j)) /
        (1 + β * Real.cos (2 * A) * Real.cos (2 * Real.pi * ansatzNode N j) -
          β * Real.sin (2 * A) * Real.sin (2 * Real.pi * ansatzNode N j)) =
      β * Real.sin (2 * (Real.pi * ansatzNode N j + A)) /
        (1 + β * Real.cos (2 * (Real.pi * ansatzNode N j + A))) := fun j ↦ by
    rw [show 2 * (Real.pi * ansatzNode N j + A) = 2 * Real.pi * ansatzNode N j + 2 * A by ring,
      Real.sin_add, Real.cos_add]; congr 1 <;> ring
  have hsub := unstableRealVec_sub_incoherent_eq hN q β A i
  rw [hatPhi_apply]; simp_rw [htrig]; linarith

/-- Fréchet derivative of `hatPhi N q` at the origin `(0, 0)` mapping `(dx, dy)` to
`(-2 dx) • sVec + (-2 dy) • cVec`. -/
noncomputable def hatPhiDerivZero (N : ℕ) : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((2 : ℝ) • sinVec (incoherentEquilibrium N 0)) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((2 : ℝ) • cosVec (incoherentEquilibrium N 0))

theorem hatPhiDerivZero_def (N : ℕ) :
    hatPhiDerivZero N =
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((2 : ℝ) • sinVec (incoherentEquilibrium N 0)) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((2 : ℝ) • cosVec (incoherentEquilibrium N 0)) :=
  by rfl

@[simp, grind =]
theorem hatPhiDerivZero_apply {N : ℕ} (hN : 1 ≤ N) (p : ℝ × ℝ) (i : Fin N) :
    hatPhiDerivZero N p i =
      -2 * p.1 * Real.sin (2 * Real.pi * ansatzNode N i) -
        2 * p.2 * Real.cos (2 * Real.pi * ansatzNode N i) := by
  have harg : 2 * Real.pi * ansatzNode N i = incoherentEquilibrium N 0 i + Real.pi := by
    simpa using two_pi_ansatzNode_eq N hN 0 i
  simp [hatPhiDerivZero_def, harg, Real.sin_add_pi, Real.cos_add_pi]; ring

/-- Fréchet differentiability of `hatPhi N q` at `(0, 0)` with Jacobian `hatPhiDerivZero N`. -/
theorem hasFDerivAt_hatPhi_zero {N : ℕ} (hN : 3 ≤ N) (q : ℝ) :
    HasFDerivAt (hatPhi N q) (hatPhiDerivZero N) (0, 0) := by
  have hN1 : 1 ≤ N := by omega
  have hinc0 := isGeneralIncoherent_incoherentEquilibrium (by omega : 2 ≤ N) 0
  have hsum_sin : ∑ j : Fin N, Real.sin (2 * Real.pi * ansatzNode N j) = 0 := by
    rw [show ∑ j : Fin N, Real.sin (2 * Real.pi * ansatzNode N j) =
        -(∑ j : Fin N, Real.sin (incoherentEquilibrium N 0 j)) by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show 2 * Real.pi * ansatzNode N j = incoherentEquilibrium N 0 j + Real.pi by
        simpa using two_pi_ansatzNode_eq N hN1 0 j, Real.sin_add_pi],
      sum_sin_eq_zero_of_isGeneralIncoherent hinc0, neg_zero]
  have hsum_cos : ∑ j : Fin N, Real.cos (2 * Real.pi * ansatzNode N j) = 0 := by
    rw [show ∑ j : Fin N, Real.cos (2 * Real.pi * ansatzNode N j) =
        -(∑ j : Fin N, Real.cos (incoherentEquilibrium N 0 j)) by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show 2 * Real.pi * ansatzNode N j = incoherentEquilibrium N 0 j + Real.pi by
        simpa using two_pi_ansatzNode_eq N hN1 0 j, Real.cos_add_pi],
      sum_cos_eq_zero_of_isGeneralIncoherent hinc0, neg_zero]
  have hterm : ∀ j : Fin N,
      HasFDerivAt (fun p : ℝ × ℝ ↦ Real.arctan
          ((p.1 * Real.sin (2 * Real.pi * ansatzNode N j) +
              p.2 * Real.cos (2 * Real.pi * ansatzNode N j)) /
            (1 + p.1 * Real.cos (2 * Real.pi * ansatzNode N j) -
              p.2 * Real.sin (2 * Real.pi * ansatzNode N j))))
        (Real.sin (2 * Real.pi * ansatzNode N j) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          Real.cos (2 * Real.pi * ansatzNode N j) • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) := by
    intro j
    set s := Real.sin (2 * Real.pi * ansatzNode N j)
    set c := Real.cos (2 * Real.pi * ansatzNode N j)
    have hnum : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 * s + p.2 * c)
        (s • ContinuousLinearMap.fst ℝ ℝ ℝ + c • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) :=
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.mul_const s).add
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.mul_const c)).congr_fderiv
          (by apply ContinuousLinearMap.ext; rintro ⟨x, y⟩; simp [mul_comm])
    have hden : HasFDerivAt (fun p : ℝ × ℝ ↦ 1 + p.1 * c - p.2 * s)
        (c • ContinuousLinearMap.fst ℝ ℝ ℝ - s • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) :=
      ((((hasFDerivAt_const (1 : ℝ) (0, 0)).add
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.mul_const c)).sub
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.mul_const s))).congr_fderiv
            (by apply ContinuousLinearMap.ext; rintro ⟨x, y⟩; simp [mul_comm])
    have hd1 : (1 : ℝ) + ((0, 0) : ℝ × ℝ).1 * c - ((0, 0) : ℝ × ℝ).2 * s = 1 := by norm_num
    have hinv := (hd1.symm ▸ hasDerivAt_inv (by norm_num : (1 : ℝ) ≠ 0)).comp_hasFDerivAt (0, 0)
      hden
    have hq : HasFDerivAt (fun p : ℝ × ℝ ↦ (p.1 * s + p.2 * c) / (1 + p.1 * c - p.2 * s))
        (s • ContinuousLinearMap.fst ℝ ℝ ℝ + c • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) := by
      rw [show (fun p : ℝ × ℝ ↦ (p.1 * s + p.2 * c) / (1 + p.1 * c - p.2 * s)) =
          fun p ↦ (p.1 * s + p.2 * c) * (1 + p.1 * c - p.2 * s)⁻¹ from
        funext fun p ↦ div_eq_mul_inv _ _]
      exact (hnum.mul hinv).congr_fderiv (by apply ContinuousLinearMap.ext; rintro ⟨x, y⟩; simp)
    have hq0 : (((0, 0) : ℝ × ℝ).1 * s + ((0, 0) : ℝ × ℝ).2 * c) /
        (1 + ((0, 0) : ℝ × ℝ).1 * c - ((0, 0) : ℝ × ℝ).2 * s) = 0 := by norm_num
    have harc := (hq0.symm ▸ Real.hasDerivAt_arctan 0).comp_hasFDerivAt (0, 0) hq
    exact harc.congr_fderiv (by apply ContinuousLinearMap.ext; rintro ⟨x, y⟩; simp)
  have hsum_fderiv :
      HasFDerivAt (fun p : ℝ × ℝ ↦ ∑ j : Fin N, Real.arctan
          ((p.1 * Real.sin (2 * Real.pi * ansatzNode N j) +
              p.2 * Real.cos (2 * Real.pi * ansatzNode N j)) /
            (1 + p.1 * Real.cos (2 * Real.pi * ansatzNode N j) -
              p.2 * Real.sin (2 * Real.pi * ansatzNode N j))))
        (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) := by
    refine (HasFDerivAt.fun_sum fun j _ ↦ hterm j).congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨x, y⟩
    simp [Finset.sum_add_distrib, ← Finset.sum_mul, hsum_sin, hsum_cos]
  have hcoord : ∀ i : Fin N, HasFDerivAt (fun p : ℝ × ℝ ↦ hatPhi N q p i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (hatPhiDerivZero N)) (0, 0) := fun i ↦
    (((hasFDerivAt_const (incoherentEquilibrium N q i) (0, 0)).sub
      ((hterm i).const_mul (2 : ℝ))).add (hsum_fderiv.const_mul (2 / (N : ℝ)))).congr_fderiv
        (by apply ContinuousLinearMap.ext; rintro ⟨x, y⟩; simp [hatPhiDerivZero_apply hN1]; ring)
  refine ((EuclideanSpace.equiv (Fin N) ℝ).symm.hasFDerivAt.comp (0, 0)
    (hasFDerivAt_pi.mpr hcoord)).congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨x, y⟩; ext i; simp [ContinuousLinearMap.comp_apply]

/-- The tangent space of `hatPhi N q` at `(0, 0)` equals the unstable eigenspace of the Kuramoto
Jacobian at `incoherentEquilibrium N q`. -/
theorem range_fderiv_hatPhi_zero_eq_eigenspace {K : ℝ} (hK : 0 < K) {N : ℕ} (hN : 3 ≤ N) (q : ℝ) :
    LinearMap.range (hatPhiDerivZero N).toLinearMap =
      Module.End.eigenspace (kuramotoJacobianCLM K N (incoherentEquilibrium N q)).toLinearMap
        (K / 2) := by
  rw [eigenspace_half_incoherentEquilibrium hK hN q, ← span_cosVec_sinVec_incoherentEquilibrium N 0]
  ext v; rw [LinearMap.mem_range, Submodule.mem_span_pair]
  exact ⟨fun ⟨⟨x, y⟩, h⟩ ↦ ⟨2 * y, 2 * x, by
      simpa [hatPhiDerivZero_def, smul_smul, add_comm, mul_comm] using h⟩,
    fun ⟨a, b, h⟩ ↦ ⟨(b / 2, a / 2), by
      simpa [hatPhiDerivZero_def, smul_smul, add_comm] using h⟩⟩

/-- The Jacobian of `hatPhi N q` at `(0, 0)` has rank `2` for every `3 ≤ N`. -/
theorem finrank_range_fderiv_hatPhi_zero {N : ℕ} (hN : 3 ≤ N) :
    Module.finrank ℝ (LinearMap.range (hatPhiDerivZero N).toLinearMap) = 2 := by
  rw [range_fderiv_hatPhi_zero_eq_eigenspace (K := 1) zero_lt_one hN 0,
    eigenspace_half_incoherentEquilibrium (K := 1) zero_lt_one hN 0,
    ← span_cosVec_sinVec_incoherentEquilibrium N 0]
  exact finrank_span_cosVec_sinVec (exists_not_pi_diff_incoherentEquilibrium hN 0)

private lemma quadratic_coeff_eq_zero_of_three_roots {a b c z₀ z₁ z₂ : ℂ}
    (h01 : z₀ ≠ z₁) (h02 : z₀ ≠ z₂) (h12 : z₁ ≠ z₂)
    (hr0 : a * z₀ ^ 2 + b * z₀ + c = 0) (hr1 : a * z₁ ^ 2 + b * z₁ + c = 0)
    (hr2 : a * z₂ ^ 2 + b * z₂ + c = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have hd1 : a * (z₁ + z₀) + b = 0 := (mul_eq_zero.mp (by linear_combination hr1 - hr0 :
    (a * (z₁ + z₀) + b) * (z₁ - z₀) = 0)).resolve_right (sub_ne_zero.mpr h01.symm)
  have hd2 : a * (z₂ + z₀) + b = 0 := (mul_eq_zero.mp (by linear_combination hr2 - hr0 :
    (a * (z₂ + z₀) + b) * (z₂ - z₀) = 0)).resolve_right (sub_ne_zero.mpr h02.symm)
  have ha : a = 0 := (mul_eq_zero.mp (by linear_combination hd2 - hd1 :
    a * (z₂ - z₁) = 0)).resolve_right (sub_ne_zero.mpr h12.symm)
  have hb : b = 0 := by rw [ha, zero_mul, zero_add] at hd1; exact hd1
  exact ⟨ha, hb, by rw [ha, hb] at hr0; simpa using hr0⟩

/-- Global injectivity of `hatPhi N q` on the open unit disk `{p | p.1 ^ 2 + p.2 ^ 2 < 1}` for
`3 ≤ N`. -/
theorem hatPhi_injOn_unitDisk {N : ℕ} (hN : 3 ≤ N) (q : ℝ) :
    Set.InjOn (hatPhi N q) {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1} := by
  intro p₁ hp₁ p₂ hp₂ heq
  have hpolar : ∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 < 1 →
      ∃ β ∈ Set.Ico (0 : ℝ) 1, ∃ A : ℝ,
        p.1 = β * Real.cos (2 * A) ∧ p.2 = β * Real.sin (2 * A) := fun ⟨x, y⟩ hxy ↦ by
    set z : ℂ := (x : ℂ) + Complex.I * (y : ℂ)
    have hz_norm : ‖z‖ ^ 2 = x ^ 2 + y ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [z, sq]
    refine ⟨‖z‖, ⟨norm_nonneg z, by nlinarith [norm_nonneg z, hz_norm, hxy]⟩, z.arg / 2, ?_, ?_⟩
    · have h := congrArg Complex.re (Complex.norm_mul_exp_arg_mul_I z)
      rw [mul_comm (z.arg : ℂ) Complex.I, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        cexp_I_mul_re_p, zero_mul, sub_zero, show z.re = x by simp [z]] at h
      rw [show 2 * (z.arg / 2) = z.arg by ring]; exact h.symm
    · have h := congrArg Complex.im (Complex.norm_mul_exp_arg_mul_I z)
      rw [mul_comm (z.arg : ℂ) Complex.I, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        cexp_I_mul_im_p, zero_mul, add_zero, show z.im = y by simp [z]] at h
      rw [show 2 * (z.arg / 2) = z.arg by ring]; exact h.symm
  obtain ⟨β₁, hβ₁, A₁, hx₁, hy₁⟩ := hpolar p₁ hp₁
  obtain ⟨β₂, hβ₂, A₂, hx₂, hy₂⟩ := hpolar p₂ hp₂
  have hvec : unstableRealVec N q β₁ A₁ = unstableRealVec N q β₂ A₂ := by
    rw [← hatPhi_polar (by omega) q β₁ A₁, ← hatPhi_polar (by omega) q β₂ A₂, ← hx₁, ← hy₁,
      ← hx₂, ← hy₂]; exact heq
  set α₁ := alphaOfMeanPhase N q β₁ A₁; set α₂ := alphaOfMeanPhase N q β₂ A₂
  set w₁ : ℂ := (β₁ : ℂ) * Complex.exp (-2 * Complex.I * (A₁ : ℂ))
  set w₂ : ℂ := (β₂ : ℂ) * Complex.exp (-2 * Complex.I * (A₂ : ℂ))
  set u₁ : ℂ := Complex.exp (Complex.I * ((2 * A₁ - α₁ : ℝ) : ℂ))
  set u₂ : ℂ := Complex.exp (Complex.I * ((2 * A₂ - α₂ : ℝ) : ℂ))
  let η : Fin N → ℂ := fun j ↦
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ansatzNode N j : ℂ))
  have hη_norm : ∀ j, ‖η j‖ = 1 := fun j ↦ by
    rw [show η j = Complex.exp (Complex.I * ((2 * Real.pi * ansatzNode N j : ℝ) : ℂ)) by
      dsimp [η]; congr 1; push_cast; ring]
    exact cexp_I_mul_norm_p _
  have hw₁_norm : ‖w₁‖ = β₁ := by
    dsimp [w₁]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hβ₁.1,
      cexp_neg_two_I_norm_p, mul_one]
  have hw₂_norm : ‖w₂‖ = β₂ := by
    dsimp [w₂]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hβ₂.1,
      cexp_neg_two_I_norm_p, mul_one]
  have hpoly : ∀ j : Fin N,
      (u₁ * starRingEnd ℂ w₂ - u₂ * starRingEnd ℂ w₁) * (η j) ^ 2 +
        (u₁ * (1 + w₁ * starRingEnd ℂ w₂) - u₂ * (1 + w₂ * starRingEnd ℂ w₁)) * η j +
        (u₁ * w₁ - u₂ * w₂) = 0 := fun j ↦ by
    have hj := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦
      Complex.exp (Complex.I * (v j : ℂ))) hvec
    simp only [unstableRealVec_apply] at hj
    rw [cexp_ansatzPhiNode_mobius N hβ₁.1 hβ₁.2 α₁ A₁ j,
      cexp_ansatzPhiNode_mobius N hβ₂.1 hβ₂.2 α₂ A₂ j] at hj
    linear_combination (div_eq_div_iff
      (one_add_conj_mul_ne_zero_p (hw₁_norm.trans_lt hβ₁.2) (hη_norm j))
      (one_add_conj_mul_ne_zero_p (hw₂_norm.trans_lt hβ₂.2) (hη_norm j))).mp hj
  have hinj := cexp_two_pi_ansatzNode_injective N
  obtain ⟨_, hlin, hconst⟩ := quadratic_coeff_eq_zero_of_three_roots
    (fun h ↦ by have := congrArg Fin.val (hinj h); dsimp at this; omega)
    (fun h ↦ by have := congrArg Fin.val (hinj h); dsimp at this; omega)
    (fun h ↦ by have := congrArg Fin.val (hinj h); dsimp at this; omega)
    (hpoly ⟨0, by omega⟩) (hpoly ⟨1, by omega⟩) (hpoly ⟨2, by omega⟩)
  have huw : u₁ * w₁ = u₂ * w₂ := sub_eq_zero.mp hconst
  have hβ_eq : β₁ = β₂ := by
    have hu1 : ‖u₁‖ = 1 := cexp_I_mul_norm_p _
    have hu2 : ‖u₂‖ = 1 := cexp_I_mul_norm_p _
    have hn := congrArg norm huw
    rw [norm_mul u₁ w₁, norm_mul u₂ w₂, hu1, hu2, one_mul, one_mul, hw₁_norm, hw₂_norm] at hn
    exact hn
  have hu_eq : u₁ = u₂ := by
    have hw1c : w₁ * starRingEnd ℂ w₁ = ((β₁ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw₁_norm]
    have hw2c : w₂ * starRingEnd ℂ w₂ = ((β₁ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw₂_norm, hβ_eq]
    have hlin' : (u₁ - u₂) * (1 - ((β₁ ^ 2 : ℝ) : ℂ)) = 0 := by
      linear_combination hlin - starRingEnd ℂ w₂ * huw - starRingEnd ℂ w₁ * huw -
        u₂ * hw2c + u₁ * hw1c
    have h1β : (1 : ℂ) - ((β₁ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      rw [show (1 : ℂ) - ((β₁ ^ 2 : ℝ) : ℂ) = ((1 - β₁ ^ 2 : ℝ) : ℂ) by push_cast; ring]
      exact Complex.ofReal_ne_zero.mpr (by nlinarith [hβ₁.1, hβ₁.2] : 0 < 1 - β₁ ^ 2).ne'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hlin').resolve_right h1β)
  have hw_eq : w₁ = w₂ := by rw [hu_eq] at huw; exact mul_left_cancel₀ (Complex.exp_ne_zero _) huw
  have hw_re : ∀ (β A : ℝ), ((β : ℂ) * Complex.exp (-2 * Complex.I * (A : ℂ))).re =
      β * Real.cos (2 * A) := fun β A ↦ by
    rw [show -2 * Complex.I * (A : ℂ) = Complex.I * ((-(2 * A) : ℝ) : ℂ) by push_cast; ring,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, cexp_I_mul_re_p, Real.cos_neg,
      zero_mul, sub_zero]
  have hw_im : ∀ (β A : ℝ), ((β : ℂ) * Complex.exp (-2 * Complex.I * (A : ℂ))).im =
      -(β * Real.sin (2 * A)) := fun β A ↦ by
    rw [show -2 * Complex.I * (A : ℂ) = Complex.I * ((-(2 * A) : ℝ) : ℂ) by push_cast; ring,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, cexp_I_mul_im_p, Real.sin_neg,
      zero_mul, add_zero]; ring
  have hre := congrArg Complex.re hw_eq; have him := congrArg Complex.im hw_eq
  rw [hw_re, hw_re] at hre; rw [hw_im, hw_im] at him
  exact Prod.ext (by linarith) (by linarith)

end CartesianParametrization

/-! ### 3. Reverse Inclusion and Main Theorem (Step 4) -/

section ReverseInclusionAndMainTheorem

private lemma cexp_incoherentEquilibrium_injective {N : ℕ} (hN : 1 ≤ N) (q : ℝ) :
    Function.Injective (fun j : Fin N ↦
      Complex.exp (Complex.I * (incoherentEquilibrium N q j : ℂ))) := by
  intro j k hjk
  have hshift : ∀ i : Fin N, Complex.exp (Complex.I * (incoherentEquilibrium N q i : ℂ)) =
      Complex.exp (Complex.I * ((q - Real.pi : ℝ) : ℂ)) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ansatzNode N i : ℂ)) := fun i ↦ by
    rw [← Complex.exp_add]; congr 1
    rw [show incoherentEquilibrium N q i = q - Real.pi + 2 * Real.pi * ansatzNode N i by
      linarith [two_pi_ansatzNode_eq N hN q i]]; push_cast; ring
  change Complex.exp (Complex.I * (incoherentEquilibrium N q j : ℂ)) =
    Complex.exp (Complex.I * (incoherentEquilibrium N q k : ℂ)) at hjk
  rw [hshift j, hshift k] at hjk
  exact cexp_two_pi_ansatzNode_injective N (mul_left_cancel₀ (Complex.exp_ne_zero _) hjk)

private lemma real_unstable_cexp_injective {K : ℝ} {N : ℕ} (hN : 1 ≤ N) (q : ℝ)
    {θ₀ : EuclideanSpace ℝ (Fin N)}
    (hlim : Tendsto (fun t ↦ kuramotoRealFlow K N t θ₀) atBot (𝓝 (incoherentEquilibrium N q)))
    (s : ℝ) :
    Function.Injective (fun j : Fin N ↦
      Complex.exp (Complex.I * (kuramotoRealFlow K N s θ₀ j : ℂ))) := by
  intro j k hjk
  set θs := kuramotoRealFlow K N s θ₀
  have hall : ∀ t : ℝ, Complex.exp (Complex.I * (kuramotoRealFlow K N (t + s) θ₀ j : ℂ)) =
      Complex.exp (Complex.I * (kuramotoRealFlow K N (t + s) θ₀ k : ℂ)) := fun t ↦ by
    rw [(kuramotoRealFlow K N).map_add t s θ₀,
      cexp_kuramotoRealFlow_eq_mobius K N θs (w₀ := (0 : ℂ)) (by simp) 0
        (cexp_I_mul_norm_p (θs j)) j (by simp) t,
      cexp_kuramotoRealFlow_eq_mobius K N θs (w₀ := (0 : ℂ)) (by simp) 0
        (cexp_I_mul_norm_p (θs j)) k (by simp [hjk]) t]
  have hcexp_lim : ∀ i : Fin N,
      Tendsto (fun t ↦ Complex.exp (Complex.I * (kuramotoRealFlow K N (t + s) θ₀ i : ℂ)))
        atBot (𝓝 (Complex.exp (Complex.I * (incoherentEquilibrium N q i : ℂ)))) := fun i ↦
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).tendsto _ |>.comp
      (((PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) i).tendsto _).comp
        (hlim.comp (tendsto_id.atBot_add tendsto_const_nhds)))
  exact cexp_incoherentEquilibrium_injective hN q
    (tendsto_nhds_unique (hcexp_lim j) ((hcexp_lim k).congr fun t ↦ (hall t).symm))

private lemma real_unstable_strict_order_and_spread {K : ℝ} {N : ℕ} (hN : 1 ≤ N) (q : ℝ)
    {θ₀ : EuclideanSpace ℝ (Fin N)}
    (hlim : Tendsto (fun t ↦ kuramotoRealFlow K N t θ₀) atBot (𝓝 (incoherentEquilibrium N q)))
    {i j : Fin N} (hij : i < j) :
    0 < θ₀ j - θ₀ i ∧ θ₀ j - θ₀ i < 2 * Real.pi := by
  let d : ℝ → ℝ := fun s ↦ kuramotoRealFlow K N s θ₀ j - kuramotoRealFlow K N s θ₀ i
  have hd_cont : Continuous d := by
    have hf : Continuous (fun s ↦ kuramotoRealFlow K N s θ₀) :=
      continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_kuramotoRealFlow K N θ₀ s).continuousAt
    exact ((PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) j).comp hf).sub
      ((PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) i).comp hf)
  have hd_ne_zero : ∀ s, d s ≠ 0 := fun s hs ↦
    hij.ne' (real_unstable_cexp_injective hN q hlim s
      (congrArg (fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ))) (sub_eq_zero.mp hs)))
  have hd_ne_2pi : ∀ s, d s ≠ 2 * Real.pi := fun s hs ↦ by
    have heq : kuramotoRealFlow K N s θ₀ j = kuramotoRealFlow K N s θ₀ i + 2 * Real.pi := by
      dsimp [d] at hs; linarith
    refine hij.ne' (real_unstable_cexp_injective hN q hlim s ?_)
    dsimp only
    rw [heq, show Complex.I * ((kuramotoRealFlow K N s θ₀ i + 2 * Real.pi : ℝ) : ℂ) =
      Complex.I * (kuramotoRealFlow K N s θ₀ i : ℂ) + 2 * (Real.pi : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hd_lim : Tendsto d atBot
      (𝓝 (incoherentEquilibrium N q j - incoherentEquilibrium N q i)) :=
    (((PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) j).tendsto _).comp hlim).sub
      (((PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) i).tendsto _).comp hlim)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hval : incoherentEquilibrium N q j - incoherentEquilibrium N q i =
      2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ) := by
    simp only [incoherentEquilibrium_apply]; field_simp [hNpos.ne']; ring
  have hval_pos : 0 < incoherentEquilibrium N q j - incoherentEquilibrium N q i := by
    rw [hval]; have : (0 : ℝ) < (j : ℝ) - (i : ℝ) := sub_pos.mpr (by exact_mod_cast hij); positivity
  have hval_lt : incoherentEquilibrium N q j - incoherentEquilibrium N q i < 2 * Real.pi := by
    rw [hval, div_lt_iff₀ hNpos]
    have hj : (j : ℝ) < (N : ℝ) := by exact_mod_cast j.isLt
    nlinarith [Real.pi_pos, (Nat.cast_nonneg (i : ℕ) : (0 : ℝ) ≤ (i : ℝ))]
  obtain ⟨T0, hT0⟩ := eventually_atBot.mp (hd_lim.eventually (Ioo_mem_nhds hval_pos hval_lt))
  let T : ℝ := min T0 0
  have hT_le : T ≤ 0 := min_le_right T0 0
  have hT_mem : d T ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) := hT0 T (min_le_left T0 0)
  have hd0 : d 0 = θ₀ j - θ₀ i := by simp [d, Flow.map_zero_apply]
  refine ⟨by by_contra hle; push Not at hle
             obtain ⟨s, _, hs⟩ := intermediate_value_Icc' hT_le hd_cont.continuousOn
               (show (0 : ℝ) ∈ Set.Icc (d 0) (d T) from ⟨by rw [hd0]; exact hle, hT_mem.1.le⟩)
             exact hd_ne_zero s hs,
    by by_contra hge; push Not at hge
       obtain ⟨s, _, hs⟩ := intermediate_value_Icc hT_le hd_cont.continuousOn
         (show 2 * Real.pi ∈ Set.Icc (d T) (d 0) from ⟨hT_mem.2.le, by rw [hd0]; exact hge⟩)
       exact hd_ne_2pi s hs⟩

/-- Reverse inclusion: every point in the global unstable manifold `kuramotoUnstableSet` of
`torusProj (incoherentEquilibrium N q)` lies in `unstableParamSet N q` (holds for any real `K`). -/
theorem kuramotoUnstableSet_subset_unstableParamSet (K : ℝ) {N : ℕ} (hN : 3 ≤ N) (q : ℝ) :
    kuramotoUnstableSet K N (torusProj (incoherentEquilibrium N q)) ⊆
      unstableParamSet N (q : AddCircle (2 * Real.pi)) := by
  intro θT hθT
  rw [mem_kuramotoUnstableSet_iff_exists_real_unstable] at hθT
  obtain ⟨θ₀, hlim, rfl⟩ := hθT
  rw [Flow.mem_unstableSet] at hlim
  have hN1 : 1 ≤ N := by omega
  have hmean : kuramotoMeanPhase θ₀ = q := by
    have hcont : Continuous (kuramotoMeanPhase (N := N)) := by
      rw [show (kuramotoMeanPhase (N := N)) =
          fun v : EuclideanSpace ℝ (Fin N) ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, v i from
        funext fun v ↦ kuramotoMeanPhase_def v]; fun_prop
    have ht2 := ((hcont.tendsto _).comp hlim).congr fun t ↦ kuramotoMeanPhase_flow_eq K N t θ₀
    rw [tendsto_nhds_unique tendsto_const_nhds ht2]
    exact kuramotoMeanPhase_incoherentEquilibrium (by omega) q
  let θn : ℕ → EuclideanSpace ℝ (Fin N) := fun n ↦ kuramotoRealFlow K N (-(n : ℝ)) θ₀
  let xn : ℕ → EuclideanSpace ℝ (Fin N) × ℂ × ℝ :=
    fun n ↦ mobiusCoupledFlow K N (n : ℝ) (θn n, (0 : ℂ), (0 : ℝ))
  let wn : ℕ → ℂ := fun n ↦ (xn n).2.1
  let un : ℕ → ℂ := fun n ↦ Complex.exp (Complex.I * ((xn n).2.2 : ℂ))
  let ζn : ℕ → Fin N → ℂ := fun n j ↦ Complex.exp (Complex.I * (θn n j : ℂ))
  let η : Fin N → ℂ := fun j ↦ Complex.exp (Complex.I * (incoherentEquilibrium N q j : ℂ))
  have hmob_n : ∀ (n : ℕ) (j : Fin N),
      Complex.exp (Complex.I * (θ₀ j : ℂ)) =
        un n * (ζn n j + wn n) / (1 + starRingEnd ℂ (wn n) * ζn n j) := fun n j ↦ by
    have hback : kuramotoRealFlow K N (n : ℝ) (θn n) = θ₀ := by
      dsimp [θn]; rw [← (kuramotoRealFlow K N).map_add, add_neg_cancel, Flow.map_zero_apply]
    have hm := cexp_kuramotoRealFlow_eq_mobius K N (θn n) (by simp : ‖(0 : ℂ)‖ < 1) 0
      (cexp_I_mul_norm_p (θn n j)) j (by simp) (n : ℝ)
    rwa [hback] at hm
  have hζ_lim : ∀ j : Fin N, Tendsto (fun n ↦ ζn n j) atTop (𝓝 (η j)) := fun j ↦
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).tendsto _ |>.comp
      (((PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) j).tendsto _).comp
        (hlim.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)))
  have hcomp : IsCompact (Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.sphere (0 : ℂ) 1) :=
    (isCompact_closedBall (0 : ℂ) 1).prod (isCompact_sphere (0 : ℂ) 1)
  obtain ⟨⟨w_inf, u_inf⟩, hw_comp, σ, hσ_mono, hσ_lim⟩ :=
    hcomp.tendsto_subseq (x := fun n ↦ (wn n, un n)) fun n ↦ ⟨by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_mobiusCoupledFlow_lt_one K N (n : ℝ) (θn n) (by simp) 0).le,
      by rw [Metric.mem_sphere, dist_zero_right]; exact cexp_I_mul_norm_p _⟩
  have hw_le : ‖w_inf‖ ≤ 1 := by
    have := hw_comp.1; rwa [Metric.mem_closedBall, dist_zero_right] at this
  have hu_norm : ‖u_inf‖ = 1 := by
    have := hw_comp.2; rwa [Metric.mem_sphere, dist_zero_right] at this
  have hw_lim : Tendsto (fun k ↦ wn (σ k)) atTop (𝓝 w_inf) := (continuous_fst.tendsto _).comp hσ_lim
  have hu_lim : Tendsto (fun k ↦ un (σ k)) atTop (𝓝 u_inf) := (continuous_snd.tendsto _).comp hσ_lim
  have hpass : ∀ j : Fin N, 1 + starRingEnd ℂ w_inf * η j ≠ 0 →
      Complex.exp (Complex.I * (θ₀ j : ℂ)) =
        u_inf * (η j + w_inf) / (1 + starRingEnd ℂ w_inf * η j) := fun j hden ↦ by
    have hζ_sub := (hζ_lim j).comp hσ_mono.tendsto_atTop
    have hq_lim := (hu_lim.mul (hζ_sub.add hw_lim)).div
      (tendsto_const_nhds.add (((Complex.continuous_conj.tendsto _).comp hw_lim).mul hζ_sub)) hden
    exact tendsto_nhds_unique tendsto_const_nhds (hq_lim.congr fun k ↦ (hmob_n (σ k) j).symm)
  have hw_lt : ‖w_inf‖ < 1 := by
    refine lt_of_le_of_ne hw_le fun hnorm1 ↦ ?_
    have hη_inj := cexp_incoherentEquilibrium_injective hN1 q
    have hex_pair : ∃ j₁ j₂ : Fin N, j₁ ≠ j₂ ∧ η j₁ ≠ -w_inf ∧ η j₂ ≠ -w_inf := by
      let i0 : Fin N := ⟨0, by omega⟩; let i1 : Fin N := ⟨1, by omega⟩
      let i2 : Fin N := ⟨2, by omega⟩
      have h01 : i0 ≠ i1 := by intro h; simp [i0, i1] at h
      have h02 : i0 ≠ i2 := by intro h; simp [i0, i2] at h
      have h12 : i1 ≠ i2 := by intro h; simp [i1, i2] at h
      by_cases h0 : η i0 = -w_inf
      · exact ⟨i1, i2, h12, fun h1 ↦ h01 (hη_inj (h0.trans h1.symm)),
          fun h2 ↦ h02 (hη_inj (h0.trans h2.symm))⟩
      · by_cases h1 : η i1 = -w_inf
        · exact ⟨i0, i2, h02, h0, fun h2 ↦ h12 (hη_inj (h1.trans h2.symm))⟩
        · exact ⟨i0, i1, h01, h0, h1⟩
    obtain ⟨j₁, j₂, hjne, hj₁, hj₂⟩ := hex_pair
    have hcol : ∀ j : Fin N, η j ≠ -w_inf → Complex.exp (Complex.I * (θ₀ j : ℂ)) = u_inf * w_inf :=
      fun j hj ↦ by
        have hww : w_inf * starRingEnd ℂ w_inf = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm1]; norm_num
        have hmul : w_inf * (1 + starRingEnd ℂ w_inf * η j) = η j + w_inf := by
          linear_combination η j * hww
        have hden : 1 + starRingEnd ℂ w_inf * η j ≠ 0 := fun h0 ↦ by
          rw [h0, mul_zero] at hmul; exact hj (eq_neg_of_add_eq_zero_left hmul.symm)
        rw [hpass j hden, ← hmul, mul_div_assoc, mul_comm w_inf _, mul_div_cancel_left₀ _ hden]
    have h0inj := real_unstable_cexp_injective hN1 q hlim 0
    simp only [Flow.map_zero_apply] at h0inj
    exact hjne (h0inj (show Complex.exp (Complex.I * (θ₀ j₁ : ℂ)) =
      Complex.exp (Complex.I * (θ₀ j₂ : ℂ)) by rw [hcol j₁ hj₁, hcol j₂ hj₂]))
  set β : ℝ := ‖w_inf‖
  have hβ0 : 0 ≤ β := norm_nonneg w_inf
  have hβ1 : β < 1 := hw_lt
  obtain ⟨A, hA_w⟩ : ∃ A : ℝ,
      w_inf = (β : ℂ) * Complex.exp (Complex.I * ((q - Real.pi - 2 * A : ℝ) : ℂ)) := by
    by_cases h0 : w_inf = 0
    · exact ⟨0, by simp [β, h0]⟩
    · refine ⟨(q - Real.pi - w_inf.arg) / 2, ?_⟩
      have h := (Complex.norm_mul_exp_arg_mul_I w_inf).symm
      rw [mul_comm (w_inf.arg : ℂ) Complex.I] at h
      convert h using 3; push_cast; ring
  let v : ℂ := u_inf * Complex.exp (Complex.I * ((q - Real.pi - 2 * A : ℝ) : ℂ))
  have hv_norm : ‖v‖ = 1 := by
    dsimp [v]; rw [norm_mul, hu_norm, cexp_I_mul_norm_p, one_mul]
  let α : ℝ := -v.arg
  have hv_eq : v = Complex.exp (-Complex.I * (α : ℂ)) := by
    have h := (Complex.norm_mul_exp_arg_mul_I v).symm
    rw [hv_norm, Complex.ofReal_one, one_mul] at h
    convert h using 2; dsimp [α]; push_cast; ring
  have hcexp_ansatz : ∀ j : Fin N,
      Complex.exp (Complex.I * (ansatzPhiNode N α β A j : ℂ)) =
        Complex.exp (Complex.I * (θ₀ j : ℂ)) := fun j ↦ by
    rw [hpass j (one_add_conj_mul_ne_zero_p hw_lt (cexp_I_mul_norm_p _)),
      ansatzPhiNode_def, cexp_ansatzPhi hβ0 hβ1 α A (ansatzNode N j), ← hv_eq]
    have hη_eq : η j = Complex.exp (Complex.I * ((q - Real.pi : ℝ) : ℂ)) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ansatzNode N j : ℂ)) := by
      dsimp [η]; rw [← Complex.exp_add]; congr 1
      rw [show incoherentEquilibrium N q j = q - Real.pi + 2 * Real.pi * ansatzNode N j by
        linarith [two_pi_ansatzNode_eq N hN1 q j]]; push_cast; ring
    have hconj : starRingEnd ℂ w_inf =
        (β : ℂ) * Complex.exp (-Complex.I * ((q - Real.pi - 2 * A : ℝ) : ℂ)) := by
      rw [hA_w, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      congr 2; simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    have hden_eq : 1 + starRingEnd ℂ w_inf * η j =
        1 + (β : ℂ) * Complex.exp (2 * Complex.I * (A : ℂ)) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ansatzNode N j : ℂ)) := by
      rw [hconj, hη_eq]
      have hcomb : Complex.exp (-Complex.I * ((q - Real.pi - 2 * A : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((q - Real.pi : ℝ) : ℂ)) =
          Complex.exp (2 * Complex.I * (A : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination (β : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ansatzNode N j : ℂ)) * hcomb
    have hnum_eq : u_inf * (η j + w_inf) =
        v * (Complex.exp (2 * Complex.I * (A : ℂ)) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ansatzNode N j : ℂ)) + (β : ℂ)) := by
      dsimp [v]; rw [hη_eq, hA_w]
      have hcomb : Complex.exp (Complex.I * ((q - Real.pi - 2 * A : ℝ) : ℂ)) *
          Complex.exp (2 * Complex.I * (A : ℂ)) =
          Complex.exp (Complex.I * ((q - Real.pi : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination -u_inf *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ansatzNode N j : ℂ)) * hcomb
    rw [hden_eq, hnum_eq]
  choose k hk using fun j : Fin N ↦ eq_of_cexp_I_mul_eq_p (hcexp_ansatz j)
  let j0 : Fin N := ⟨0, by omega⟩
  have hk_const : ∀ j : Fin N, k j = k j0 := fun j ↦ by
    by_cases hj : j = j0
    · rw [hj]
    have hlt : j0 < j := Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero fun h0 ↦ hj (Fin.ext h0))
    have hθ_b := real_unstable_strict_order_and_spread hN1 q hlim hlt
    have hφ_pos : 0 < ansatzPhiNode N α β A j - ansatzPhiNode N α β A j0 :=
      sub_pos.mpr (ansatzPhiNode_strictMono N hβ0 hβ1 α A hlt)
    have hφ_lt : ansatzPhiNode N α β A j - ansatzPhiNode N α β A j0 < 2 * Real.pi := by
      have hlast := (ansatzPhiNode_last_sub_first_bounds hN1 hβ0 hβ1 α A).2
      have hle := ansatzPhiNode_mono N hβ0 hβ1 α A
        (show j ≤ ⟨N - 1, by omega⟩ from Fin.le_def.mpr (by have := j.isLt; dsimp; omega))
      linarith
    have hdiff : ((k j - k j0 : ℤ) : ℝ) * (2 * Real.pi) =
        (ansatzPhiNode N α β A j - ansatzPhiNode N α β A j0) - (θ₀ j - θ₀ j0) := by
      rw [hk j, hk j0]; push_cast; ring
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hlo' : (-1 : ℤ) < k j - k j0 := by
      exact_mod_cast (by nlinarith : -1 < ((k j - k j0 : ℤ) : ℝ))
    have hhi' : k j - k j0 < 1 := by exact_mod_cast (by nlinarith : ((k j - k j0 : ℤ) : ℝ) < 1)
    omega
  have hθ₀_eq : θ₀ = unstableRealVec N q β A := by
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmean_phi : kuramotoMeanPhase (ansatzPhiVec N α β A) =
        q + (k j0 : ℝ) * (2 * Real.pi) := by
      rw [kuramotoMeanPhase_def, ← hmean, kuramotoMeanPhase_def]
      have hsum : ∑ j : Fin N, ansatzPhiVec N α β A j =
          (∑ j : Fin N, θ₀ j) + (N : ℝ) * ((k j0 : ℝ) * (2 * Real.pi)) := by
        simp only [ansatzPhiVec_apply, hk, hk_const, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hsum, mul_add, inv_mul_cancel_left₀ hN0]
    rw [kuramotoMeanPhase_ansatzPhiVec hN1] at hmean_phi
    have hα_eq : alphaOfMeanPhase N q β A = α + (k j0 : ℝ) * (2 * Real.pi) := by
      rw [alphaOfMeanPhase_def]; linarith
    ext j
    rw [unstableRealVec_apply, hα_eq, ansatzPhiNode_def, ansatzPhi_def]
    have hkj := hk j; rw [hk_const j, ansatzPhiNode_def, ansatzPhi_def] at hkj; linarith
  rw [hθ₀_eq]
  exact torusProj_unstableRealVec_mem_unstableParamSet hN1 q ⟨hβ0, hβ1⟩ A

/-- Explicit characterization of the global unstable manifold of the incoherent equilibrium
`\theta^N_q` for `K > 0` and `3 ≤ N`. -/
theorem kuramotoUnstableSet_eq_unstableParamSet {K : ℝ} (hK : 0 < K) {N : ℕ} (hN : 3 ≤ N)
    (q : ℝ) :
    kuramotoUnstableSet K N (torusProj (incoherentEquilibrium N q)) =
      unstableParamSet N (q : AddCircle (2 * Real.pi)) :=
  Set.Subset.antisymm
    (kuramotoUnstableSet_subset_unstableParamSet K hN q)
    (unstableParamSet_subset_kuramotoUnstableSet hK hN q)

end ReverseInclusionAndMainTheorem

end Papers.arxiv_2608_24453
