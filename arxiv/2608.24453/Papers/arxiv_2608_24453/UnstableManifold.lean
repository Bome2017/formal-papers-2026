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
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2608_24453.KuramotoModel
public import Papers.arxiv_2608_24453.AnsatzAndIdentities

import Mathlib.Analysis.Calculus.Deriv.MeanValue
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
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Explicit Parametrization of the Unstable Manifold of Incoherent Equilibria

This module formalizes Section 3 (`Unstable_Man.tex`, Theorem `\label{main_theorem}`, equation
`\eqref{3d-system}`, and Steps 1–4) of Kuehn and Landi, *Unstable Manifolds for the Kuramoto Model:
Convergence to the Ott-Antonsen Manifold* (`arXiv:2608.24453`), proving under standard Lean axioms
that for every coupling strength $K > 0$, every $N \ge 3$, and every mean phase $q \in \mathbb{R}$,
the global unstable manifold $W^{\mathrm{u}}(\theta^N_q)$ coincides with the explicit
two-dimensional parametrized manifold governed by the reduced 3D ODE system `\eqref{3d-system}`.

## Main declarations

- `alphaOfMeanPhase`, `unstableRealVec`, `unstableRealVec_sub_incoherent_abs_le`,
  `unstableRealVec_mem_cube`: mean-phase reduction and hypercube containment (Step 1).
- `unstableParamSet`, `unstableParamSetRestricted`, `unstableRealSetRestricted`,
  `mem_unstableParamSet_iff_exists_unstableRealVec`: torus and Euclidean manifold parametrizations.
- `orderParam`, `unitDiskClamp`, `mobiusCoupledField`, `mobiusCoupledFlow`,
  `cexp_kuramotoRealFlow_eq_mobius`: globally Lipschitz $\mathrm{SU}(1,1)$ Möbius cocycle flow.
- `IsReduced3DSolution`, `kuramotoRealFlow_ansatzPhiVec_of_isReduced3DSolution`,
  `exists_isReduced3DSolution`, `isReduced3DSolution_unique`,
  `reduced3DSolution_beta_tendsto_zero_atBot`, `unstableParamSet_subset_kuramotoUnstableSet`:
  global well-posedness of `\eqref{3d-system}` and forward inclusion (Step 2).
- `hatPhi`, `hatPhi_polar`, `hasFDerivAt_hatPhi_zero`, `finrank_range_fderiv_hatPhi_zero`,
  `range_fderiv_hatPhi_zero_eq_span`, `hatPhi_injOn_unitDisk`: Cartesian parametrization,
  rank-2 tangent space at $\theta^N_q$, and global injectivity on the unit disk (Step 3).
- `kuramotoUnstableSet_subset_unstableParamSet`, `kuramotoUnstableSet_eq_unstableParamSet`:
  reverse inclusion via Möbius compactness and main theorem (`\label{main_theorem}`, Step 4).

## Source correspondence (`arXiv:2608.24453`)

- `Unstable_Man.tex`: Theorem `\label{main_theorem}`, `\eqref{3d-system}`, `\eqref{3to2}`,
  `\eqref{mean_phase_new}`, `\eqref{tangency_comp}`, and Steps 1–4.
-/

public section

open Filter Function Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_2608_24453

private lemma cexp_I_mul_re' (x : ℝ) : (Complex.exp (Complex.I * (x : ℂ))).re = Real.cos x := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]

private lemma cexp_I_mul_im' (x : ℝ) : (Complex.exp (Complex.I * (x : ℂ))).im = Real.sin x := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]

private lemma cexp_I_mul_norm' (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I x

private lemma cexp_neg_I_mul_norm' (x : ℝ) : ‖Complex.exp (-Complex.I * (x : ℂ))‖ = 1 := by
  rw [show -Complex.I * (x : ℂ) = Complex.I * ((-x : ℝ) : ℂ) by push_cast; ring]
  exact cexp_I_mul_norm' (-x)

private lemma exists_int_add_mul_two_pi_mem_Icc (x : ℝ) :
    ∃ m : ℤ, x + (m : ℝ) * (2 * Real.pi) ∈ Set.Icc (-Real.pi) Real.pi := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨⌊(Real.pi - x) / (2 * Real.pi)⌋, ?_, ?_⟩
  · have hlt := Int.sub_one_lt_floor ((Real.pi - x) / (2 * Real.pi))
    have hmul := (mul_lt_mul_iff_of_pos_right h2pi).mpr hlt
    rw [sub_mul, one_mul, div_mul_cancel₀ _ h2pi.ne'] at hmul
    linarith
  · have hle := Int.floor_le ((Real.pi - x) / (2 * Real.pi))
    have hmul := (mul_le_mul_iff_of_pos_right h2pi).mpr hle
    rw [div_mul_cancel₀ _ h2pi.ne'] at hmul
    linarith

private lemma exists_int_add_mul_pi_mem_Icc (x : ℝ) :
    ∃ m : ℤ, x + (m : ℝ) * Real.pi ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  refine ⟨⌊(Real.pi / 2 - x) / Real.pi⌋, ?_, ?_⟩
  · have hlt := Int.sub_one_lt_floor ((Real.pi / 2 - x) / Real.pi)
    have hmul := (mul_lt_mul_iff_of_pos_right hpi).mpr hlt
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hpi.ne'] at hmul
    linarith
  · have hle := Int.floor_le ((Real.pi / 2 - x) / Real.pi)
    have hmul := (mul_le_mul_iff_of_pos_right hpi).mpr hle
    rw [div_mul_cancel₀ _ hpi.ne'] at hmul
    linarith

private lemma addCircle_eq_of_eq_add_int_mul {a b : ℝ} {m : ℤ}
    (h : a = b + (m : ℝ) * (2 * Real.pi)) :
    (a : AddCircle (2 * Real.pi)) = (b : AddCircle (2 * Real.pi)) := by
  rw [h, QuotientAddGroup.eq]
  have hmem : (m : ℝ) * (2 * Real.pi) ∈ AddSubgroup.zmultiples (2 * Real.pi) :=
    AddSubgroup.mem_zmultiples_iff.mpr ⟨m, by simp [zsmul_eq_mul]⟩
  convert AddSubgroup.neg_mem _ hmem using 1
  ring

private lemma exists_int_of_addCircle_eq {a b : ℝ}
    (h : (a : AddCircle (2 * Real.pi)) = (b : AddCircle (2 * Real.pi))) :
    ∃ m : ℤ, a = b + (m : ℝ) * (2 * Real.pi) := by
  rw [QuotientAddGroup.eq] at h
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp h
  refine ⟨-k, ?_⟩
  have hk' : -a + b = (k : ℝ) * (2 * Real.pi) := by simpa [zsmul_eq_mul] using hk.symm
  push_cast; linarith

/-! ### 1. Mean-Phase Reduction, Step 1 (Hypercube Containment), and Parameter Sets -/

section MeanPhaseAndStep1

/-- Unique phase offset `\alpha_N(q, \beta, A)` determined by the mean-phase constraint
`\eqref{3to2}`: `\alpha = -q + N^{-1} \sum_i \varphi_i(\beta, A)`. -/
noncomputable def alphaOfMeanPhase (N : ℕ) (q β A : ℝ) : ℝ :=
  -q + (N : ℝ)⁻¹ * ∑ i : Fin N, ansatzVarphi β A (ansatzNode N i)

theorem alphaOfMeanPhase_def (N : ℕ) (q β A : ℝ) :
    alphaOfMeanPhase N q β A =
      -q + (N : ℝ)⁻¹ * ∑ i : Fin N, ansatzVarphi β A (ansatzNode N i) := by rfl

/-- Reduced real unstable-manifold parametrization
`\theta_i = \phi_i(\alpha_N(q, \beta, A), \beta, A)` with exact mean phase `q`. -/
noncomputable def unstableRealVec (N : ℕ) (q β A : ℝ) : EuclideanSpace ℝ (Fin N) :=
  ansatzPhiVec N (alphaOfMeanPhase N q β A) β A

theorem unstableRealVec_def (N : ℕ) (q β A : ℝ) :
    unstableRealVec N q β A = ansatzPhiVec N (alphaOfMeanPhase N q β A) β A := by rfl

@[simp, grind =]
theorem unstableRealVec_apply (N : ℕ) (q β A : ℝ) (i : Fin N) :
    unstableRealVec N q β A i = ansatzPhiNode N (alphaOfMeanPhase N q β A) β A i := by
  rw [unstableRealVec_def, ansatzPhiVec_apply]

theorem kuramotoMeanPhase_ansatzPhiVec {N : ℕ} (hN : 1 ≤ N) (α β A : ℝ) :
    kuramotoMeanPhase (ansatzPhiVec N α β A) =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ansatzVarphi β A (ansatzNode N i) - α := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [kuramotoMeanPhase_def]
  simp only [ansatzPhiVec_apply, ansatzPhiNode_def, ansatzPhi_def, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_sub, inv_mul_cancel_left₀ hN0]

theorem kuramotoMeanPhase_unstableRealVec {N : ℕ} (hN : 1 ≤ N) (q β A : ℝ) :
    kuramotoMeanPhase (unstableRealVec N q β A) = q := by
  rw [unstableRealVec_def, kuramotoMeanPhase_ansatzPhiVec hN, alphaOfMeanPhase_def]
  ring

theorem alphaOfMeanPhase_beta_zero {N : ℕ} (hN : 1 ≤ N) (q A : ℝ) :
    alphaOfMeanPhase N q 0 A = -q + 2 * A + Real.pi := by
  have hmean := kuramotoMeanPhase_incoherentEquilibrium (by omega : 0 < N) q
  have heq : incoherentEquilibrium N q = ansatzPhiVec N (-q + 2 * A + Real.pi) 0 A := by
    ext i
    rw [ansatzPhiVec_apply, ansatzPhiNode_def, ansatzPhi_beta_zero_incoherent]
  rw [heq, kuramotoMeanPhase_ansatzPhiVec hN] at hmean
  rw [alphaOfMeanPhase_def]
  linarith

theorem unstableRealVec_beta_zero {N : ℕ} (hN : 1 ≤ N) (q A : ℝ) :
    unstableRealVec N q 0 A = incoherentEquilibrium N q := by
  ext i
  rw [unstableRealVec_apply, alphaOfMeanPhase_beta_zero hN, ansatzPhiNode_def,
    ansatzPhi_beta_zero_incoherent]

theorem alphaOfMeanPhase_add_pi {N : ℕ} (hN : 1 ≤ N) (q β A : ℝ) :
    alphaOfMeanPhase N q β (A + Real.pi) = alphaOfMeanPhase N q β A + 2 * Real.pi := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [alphaOfMeanPhase_def, alphaOfMeanPhase_def]
  simp only [ansatzVarphi_shift_pi, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add, inv_mul_cancel_left₀ hN0]
  ring

theorem unstableRealVec_add_pi {N : ℕ} (hN : 1 ≤ N) (q β A : ℝ) :
    unstableRealVec N q β (A + Real.pi) = unstableRealVec N q β A := by
  ext i
  rw [unstableRealVec_apply, unstableRealVec_apply, alphaOfMeanPhase_add_pi hN,
    ansatzPhiNode_def, ansatzPhiNode_def, ansatzPhi_shift_two_pi_pi]

theorem unstableRealVec_add_int_mul_pi {N : ℕ} (hN : 1 ≤ N) (q β A : ℝ) (m : ℤ) :
    unstableRealVec N q β (A + (m : ℝ) * Real.pi) = unstableRealVec N q β A := by
  induction m using Int.induction_on generalizing A with
  | zero => simp
  | succ k ih =>
    have ih' := ih A
    push_cast at ih' ⊢
    rw [show A + ((k : ℝ) + 1) * Real.pi = (A + (k : ℝ) * Real.pi) + Real.pi by ring,
      unstableRealVec_add_pi hN, ih']
  | pred k ih =>
    have ih' := ih A
    push_cast at ih' ⊢
    have hstep := unstableRealVec_add_pi hN q β (A - ((k : ℝ) + 1) * Real.pi)
    rw [show A - ((k : ℝ) + 1) * Real.pi + Real.pi = A + -((k : ℝ)) * Real.pi by ring] at hstep
    rw [show A + (-((k : ℝ)) - 1) * Real.pi = A - ((k : ℝ) + 1) * Real.pi by ring, ← hstep, ih']

private lemma kuramotoMeanPhase_ansatzPhiVec_add_int_mul_pi {N : ℕ} (hN : 1 ≤ N) (α β A : ℝ)
    (m : ℤ) :
    kuramotoMeanPhase (ansatzPhiVec N α β (A + (m : ℝ) * Real.pi)) =
      kuramotoMeanPhase (ansatzPhiVec N α β A) + (m : ℝ) * (2 * Real.pi) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hstep : ∀ x : ℝ,
      kuramotoMeanPhase (ansatzPhiVec N α β (x + Real.pi)) =
        kuramotoMeanPhase (ansatzPhiVec N α β x) + 2 * Real.pi := fun x ↦ by
    rw [kuramotoMeanPhase_ansatzPhiVec hN, kuramotoMeanPhase_ansatzPhiVec hN]
    simp only [ansatzVarphi_shift_pi, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add, inv_mul_cancel_left₀ hN0]
    ring
  induction m using Int.induction_on generalizing A with
  | zero => simp
  | succ k ih =>
    have ih' := ih A
    push_cast at ih' ⊢
    rw [show A + ((k : ℝ) + 1) * Real.pi = (A + (k : ℝ) * Real.pi) + Real.pi by ring, hstep, ih']
    ring
  | pred k ih =>
    have ih' := ih A
    push_cast at ih' ⊢
    have h' := hstep (A + (-((k : ℝ)) - 1) * Real.pi)
    rw [show A + (-((k : ℝ)) - 1) * Real.pi + Real.pi = A + -((k : ℝ)) * Real.pi by ring] at h'
    linarith

private lemma continuous_kuramotoMeanPhase_ansatzPhiVec_A {N : ℕ}
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (α : ℝ) :
    Continuous (fun A ↦ kuramotoMeanPhase (ansatzPhiVec N α β A)) := by
  have hfun : (fun A ↦ kuramotoMeanPhase (ansatzPhiVec N α β A)) =
      fun A ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, ansatzPhi α β A (ansatzNode N i) := by
    ext A
    rw [kuramotoMeanPhase_def]
    simp only [ansatzPhiVec_apply, ansatzPhiNode_def]
  rw [hfun]
  have hterm : ∀ i : Fin N, Continuous (fun A ↦ ansatzPhi α β A (ansatzNode N i)) := fun i ↦
    continuous_iff_continuousAt.mpr fun A ↦
      (hasDerivAt_ansatzPhi_A hβ0 hβ1 α A (ansatzNode N i)).continuousAt
  exact continuous_const.mul (by fun_prop)

/-- For any `α, q : ℝ` and `β ∈ [0, 1)`, there exists `A ∈ [-π/2, π/2]` matching the mean phase
`q` on `AddCircle (2 * Real.pi)`. -/
theorem exists_A_meanPhase_eq {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (α q : ℝ) :
    ∃ A ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2),
      ((kuramotoMeanPhase (ansatzPhiVec N α β A) : ℝ) : AddCircle (2 * Real.pi)) =
        (q : AddCircle (2 * Real.pi)) := by
  let f : ℝ → ℝ := fun A ↦ kuramotoMeanPhase (ansatzPhiVec N α β A)
  have hcont : ContinuousOn f (Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :=
    (continuous_kuramotoMeanPhase_ansatzPhiVec_A hβ0 hβ1 α).continuousOn
  have hshift : f (Real.pi / 2) = f (-(Real.pi / 2)) + 2 * Real.pi := by
    have h := kuramotoMeanPhase_ansatzPhiVec_add_int_mul_pi hN α β (-(Real.pi / 2)) 1
    simpa [f, show -(Real.pi / 2) + Real.pi = Real.pi / 2 by ring] using h
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let k : ℤ := ⌈(f (-(Real.pi / 2)) - q) / (2 * Real.pi)⌉
  have hk_lo : f (-(Real.pi / 2)) ≤ q + (k : ℝ) * (2 * Real.pi) := by
    have hle := Int.le_ceil ((f (-(Real.pi / 2)) - q) / (2 * Real.pi))
    have hmul := (mul_le_mul_iff_of_pos_right h2pi).mpr hle
    rw [div_mul_cancel₀ _ h2pi.ne'] at hmul
    linarith
  have hk_hi : q + (k : ℝ) * (2 * Real.pi) ≤ f (Real.pi / 2) := by
    have hlt := Int.ceil_lt_add_one ((f (-(Real.pi / 2)) - q) / (2 * Real.pi))
    have hmul := (mul_lt_mul_iff_of_pos_right h2pi).mpr hlt
    rw [add_mul, one_mul, div_mul_cancel₀ _ h2pi.ne'] at hmul
    linarith [hshift]
  obtain ⟨A, hA_mem, hA_eq⟩ := intermediate_value_Icc
    (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / 2) hcont ⟨hk_lo, hk_hi⟩
  exact ⟨A, hA_mem, addCircle_eq_of_eq_add_int_mul hA_eq⟩

/-- Real-valued intermediate-value version: for any `α, q : ℝ` and `β ∈ [0, 1)`, there exists
`A : ℝ` such that `kuramotoMeanPhase (ansatzPhiVec N α β A) = q`. -/
theorem exists_A_kuramotoMeanPhase_eq {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (α q : ℝ) :
    ∃ A : ℝ, kuramotoMeanPhase (ansatzPhiVec N α β A) = q := by
  obtain ⟨A, _, hA⟩ := exists_A_meanPhase_eq hN hβ0 hβ1 α q
  obtain ⟨m, hm⟩ := exists_int_of_addCircle_eq hA
  refine ⟨A + (-m : ℤ) * Real.pi, ?_⟩
  rw [kuramotoMeanPhase_ansatzPhiVec_add_int_mul_pi hN, hm]
  push_cast; ring

/-- Step 1 of Theorem `\label{main_theorem}`: every point of the reduced parametrization lies at
coordinatewise distance at most `π (1 - 1 / N)` from the incoherent equilibrium `θ^N_q`. -/
theorem unstableRealVec_sub_incoherent_abs_le {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (q A : ℝ) (i : Fin N) :
    |unstableRealVec N q β A i - incoherentEquilibrium N q i| ≤
      Real.pi * (1 - 1 / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  set φ : Fin N → ℝ := fun j ↦ ansatzPhiNode N 0 β A j
  have hφ_eq : ∀ j : Fin N, ansatzVarphi β A (ansatzNode N j) = φ j := fun j ↦ by
    simp [φ, ansatzPhiNode_def, ansatzPhi_def]
  have hmono : Monotone φ := ansatzPhiNode_mono N hβ0 hβ1 0 A
  have hspread := ansatzPhiNode_last_sub_first_bounds hN hβ0 hβ1 0 A
  have hdiff_le : ∀ j k : Fin N, φ j - φ k ≤ 2 * Real.pi := fun j k ↦ by
    have hj : φ j ≤ φ ⟨N - 1, by omega⟩ := hmono (Fin.mk_le_mk.mpr (by omega))
    have hk : φ ⟨0, by omega⟩ ≤ φ k := hmono (Fin.mk_le_mk.mpr (Nat.zero_le _))
    linarith [hspread.2]
  have htheta : unstableRealVec N q β A i = q + (N : ℝ)⁻¹ * ∑ j : Fin N, (φ i - φ j) := by
    rw [unstableRealVec_apply, ansatzPhiNode_def, ansatzPhi_def, alphaOfMeanPhase_def]
    simp_rw [hφ_eq]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_sub, inv_mul_cancel_left₀ hN0]
    ring
  have hsum_hi : ∑ j : Fin N, (φ i - φ j) ≤ (i : ℝ) * (2 * Real.pi) := by
    have hsplit : ∑ j : Fin N, (φ i - φ j) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j < i), (φ i - φ j) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ ¬ j < i), (φ i - φ j) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hneg : ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ ¬ j < i), (φ i - φ j) ≤ 0 :=
      Finset.sum_nonpos fun j hj ↦
        sub_nonpos.mpr (hmono (not_lt.mp (Finset.mem_filter.mp hj).2))
    have hpos : ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j < i), (φ i - φ j) ≤
        ((Finset.univ.filter (fun j : Fin N ↦ j < i)).card : ℝ) * (2 * Real.pi) := by
      calc ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j < i), (φ i - φ j)
          ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin N ↦ j < i), (2 * Real.pi) :=
            Finset.sum_le_sum fun j _ ↦ hdiff_le i j
        _ = ((Finset.univ.filter (fun j : Fin N ↦ j < i)).card : ℝ) * (2 * Real.pi) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun j : Fin N ↦ j < i)).card = (i : ℕ) := by
      rw [show Finset.univ.filter (fun j : Fin N ↦ j < i) = Finset.Iio i by ext j; simp]
      exact Fin.card_Iio i
    rw [hcard] at hpos
    linarith
  have hsum_lo : -((N : ℝ) - 1 - (i : ℝ)) * (2 * Real.pi) ≤ ∑ j : Fin N, (φ i - φ j) := by
    have hsplit : ∑ j : Fin N, (φ i - φ j) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j), (φ i - φ j) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ ¬ i < j), (φ i - φ j) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hnonneg : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ ¬ i < j), (φ i - φ j) :=
      Finset.sum_nonneg fun j hj ↦
        sub_nonneg.mpr (hmono (not_lt.mp (Finset.mem_filter.mp hj).2))
    have hlow : -((Finset.univ.filter (fun j : Fin N ↦ i < j)).card : ℝ) * (2 * Real.pi) ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j), (φ i - φ j) := by
      calc -((Finset.univ.filter (fun j : Fin N ↦ i < j)).card : ℝ) * (2 * Real.pi)
          = ∑ _j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j), (-(2 * Real.pi)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j), (φ i - φ j) :=
            Finset.sum_le_sum fun j _ ↦ by linarith [hdiff_le j i]
    have hcard : (Finset.univ.filter (fun j : Fin N ↦ i < j)).card = N - 1 - (i : ℕ) := by
      rw [show Finset.univ.filter (fun j : Fin N ↦ i < j) = Finset.Ioi i by ext j; simp]
      exact Fin.card_Ioi i
    have hcard_cast : ((N - 1 - (i : ℕ) : ℕ) : ℝ) = (N : ℝ) - 1 - (i : ℝ) := by
      have hi : (i : ℕ) ≤ N - 1 := by omega
      rw [Nat.cast_sub hi, Nat.cast_sub hN, Nat.cast_one]
    rw [hcard, hcard_cast] at hlow
    linarith
  rw [htheta, incoherentEquilibrium_apply, abs_le]
  have hmul_hi : (N : ℝ)⁻¹ * ∑ j : Fin N, (φ i - φ j) ≤ (N : ℝ)⁻¹ * ((i : ℝ) * (2 * Real.pi)) :=
    mul_le_mul_of_nonneg_left hsum_hi (inv_nonneg.mpr hNpos.le)
  have hmul_lo : (N : ℝ)⁻¹ * (-((N : ℝ) - 1 - (i : ℝ)) * (2 * Real.pi)) ≤
      (N : ℝ)⁻¹ * ∑ j : Fin N, (φ i - φ j) :=
    mul_le_mul_of_nonneg_left hsum_lo (inv_nonneg.mpr hNpos.le)
  have hid1 : (N : ℝ)⁻¹ * ((i : ℝ) * (2 * Real.pi)) -
      Real.pi * ((2 * (i : ℝ) + 1 - N) / N) = Real.pi * (1 - 1 / (N : ℝ)) := by
    field_simp [hN0]; ring
  have hid2 : (N : ℝ)⁻¹ * (-((N : ℝ) - 1 - (i : ℝ)) * (2 * Real.pi)) -
      Real.pi * ((2 * (i : ℝ) + 1 - N) / N) = -(Real.pi * (1 - 1 / (N : ℝ))) := by
    field_simp [hN0]; ring
  exact ⟨by linarith, by linarith⟩

/-- Strict hypercube containment `\mathcal{M} \subseteq \theta^N_q + (-\pi, \pi)^N` (Step 1). -/
theorem unstableRealVec_mem_cube {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (q A : ℝ) (i : Fin N) :
    |unstableRealVec N q β A i - incoherentEquilibrium N q i| < Real.pi := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have h1 : Real.pi * (1 - 1 / (N : ℝ)) < Real.pi := by
    have : 0 < Real.pi / (N : ℝ) := div_pos Real.pi_pos hNpos
    linarith [show Real.pi * (1 - 1 / (N : ℝ)) = Real.pi - Real.pi / (N : ℝ) by ring]
  exact lt_of_le_of_lt (unstableRealVec_sub_incoherent_abs_le hN hβ0 hβ1 q A i) h1

/-- Explicit parametrized unstable manifold `\mathcal{M}` on `\mathbb{T}^N` from Theorem
`\label{main_theorem}`. -/
def unstableParamSet (N : ℕ) (q : AddCircle (2 * Real.pi)) :
    Set (Fin N → AddCircle (2 * Real.pi)) :=
  {θ | ∃ α ∈ Set.Icc (-Real.pi) Real.pi,
    ∃ β ∈ Set.Ico (0 : ℝ) 1,
    ∃ A ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2),
      θ = torusProj (ansatzPhiVec N α β A) ∧
      ((kuramotoMeanPhase (ansatzPhiVec N α β A) : ℝ) : AddCircle (2 * Real.pi)) = q}

theorem unstableParamSet_def (N : ℕ) (q : AddCircle (2 * Real.pi)) :
    unstableParamSet N q =
      {θ | ∃ α ∈ Set.Icc (-Real.pi) Real.pi,
        ∃ β ∈ Set.Ico (0 : ℝ) 1,
        ∃ A ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2),
          θ = torusProj (ansatzPhiVec N α β A) ∧
          ((kuramotoMeanPhase (ansatzPhiVec N α β A) : ℝ) : AddCircle (2 * Real.pi)) = q} := by
  rfl

@[simp, grind =]
theorem mem_unstableParamSet_iff {N : ℕ} {q : AddCircle (2 * Real.pi)}
    {θ : Fin N → AddCircle (2 * Real.pi)} :
    θ ∈ unstableParamSet N q ↔
      ∃ α ∈ Set.Icc (-Real.pi) Real.pi,
      ∃ β ∈ Set.Ico (0 : ℝ) 1,
      ∃ A ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2),
        θ = torusProj (ansatzPhiVec N α β A) ∧
        ((kuramotoMeanPhase (ansatzPhiVec N α β A) : ℝ) : AddCircle (2 * Real.pi)) = q := Iff.rfl

/-- Compactly restricted unstable manifold `\mathcal{M}_{\tilde{\beta}}` on `\mathbb{T}^N` with
`\beta \in [0, \tilde{\beta}] \cap [0, 1)`. -/
def unstableParamSetRestricted (N : ℕ) (q : AddCircle (2 * Real.pi)) (βtilde : ℝ) :
    Set (Fin N → AddCircle (2 * Real.pi)) :=
  {θ | ∃ α ∈ Set.Icc (-Real.pi) Real.pi,
    ∃ β ∈ Set.Icc (0 : ℝ) βtilde ∩ Set.Ico (0 : ℝ) 1,
    ∃ A ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2),
      θ = torusProj (ansatzPhiVec N α β A) ∧
      ((kuramotoMeanPhase (ansatzPhiVec N α β A) : ℝ) : AddCircle (2 * Real.pi)) = q}

theorem unstableParamSetRestricted_def (N : ℕ) (q : AddCircle (2 * Real.pi)) (βtilde : ℝ) :
    unstableParamSetRestricted N q βtilde =
      {θ | ∃ α ∈ Set.Icc (-Real.pi) Real.pi,
        ∃ β ∈ Set.Icc (0 : ℝ) βtilde ∩ Set.Ico (0 : ℝ) 1,
        ∃ A ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2),
          θ = torusProj (ansatzPhiVec N α β A) ∧
          ((kuramotoMeanPhase (ansatzPhiVec N α β A) : ℝ) : AddCircle (2 * Real.pi)) = q} := by
  rfl

@[simp, grind =]
theorem mem_unstableParamSetRestricted_iff {N : ℕ} {q : AddCircle (2 * Real.pi)} {βtilde : ℝ}
    {θ : Fin N → AddCircle (2 * Real.pi)} :
    θ ∈ unstableParamSetRestricted N q βtilde ↔
      ∃ α ∈ Set.Icc (-Real.pi) Real.pi,
      ∃ β ∈ Set.Icc (0 : ℝ) βtilde ∩ Set.Ico (0 : ℝ) 1,
      ∃ A ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2),
        θ = torusProj (ansatzPhiVec N α β A) ∧
        ((kuramotoMeanPhase (ansatzPhiVec N α β A) : ℝ) : AddCircle (2 * Real.pi)) = q := Iff.rfl

/-- Restricted Euclidean unstable-manifold slice in `EuclideanSpace ℝ (Fin N)`. -/
def unstableRealSetRestricted (N : ℕ) (q βtilde : ℝ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {θ | ∃ β ∈ Set.Icc (0 : ℝ) βtilde,
    ∃ A ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2),
      θ = unstableRealVec N q β A}

theorem unstableRealSetRestricted_def (N : ℕ) (q βtilde : ℝ) :
    unstableRealSetRestricted N q βtilde =
      {θ | ∃ β ∈ Set.Icc (0 : ℝ) βtilde,
        ∃ A ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2),
          θ = unstableRealVec N q β A} := by rfl

@[simp, grind =]
theorem mem_unstableRealSetRestricted_iff {N : ℕ} {q βtilde : ℝ}
    {θ : EuclideanSpace ℝ (Fin N)} :
    θ ∈ unstableRealSetRestricted N q βtilde ↔
      ∃ β ∈ Set.Icc (0 : ℝ) βtilde,
      ∃ A ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2),
        θ = unstableRealVec N q β A := Iff.rfl

private lemma torusProj_ansatzPhiVec_eq_unstableRealVec_of_meanPhase {N : ℕ} (hN : 1 ≤ N)
    {q α β A : ℝ}
    (hmean : ((kuramotoMeanPhase (ansatzPhiVec N α β A) : ℝ) : AddCircle (2 * Real.pi)) =
      (q : AddCircle (2 * Real.pi))) :
    torusProj (ansatzPhiVec N α β A) = torusProj (unstableRealVec N q β A) := by
  obtain ⟨m, hm⟩ := exists_int_of_addCircle_eq hmean
  rw [kuramotoMeanPhase_ansatzPhiVec hN] at hm
  have hα : α = alphaOfMeanPhase N q β A - (m : ℝ) * (2 * Real.pi) := by
    rw [alphaOfMeanPhase_def]; linarith
  rw [torusProj_eq_iff]
  refine ⟨fun _ ↦ m, ?_⟩
  ext i
  simp only [ansatzPhiVec_apply, PiLp.add_apply, unstableRealVec_apply, WithLp.equiv_symm_apply,
    ansatzPhiNode_def, ansatzPhi_def, hα]
  ring

private lemma exists_alpha_torusProj_eq_unstableRealVec {N : ℕ} (hN : 1 ≤ N) (q β A : ℝ) :
    ∃ α ∈ Set.Icc (-Real.pi) Real.pi,
      torusProj (unstableRealVec N q β A) = torusProj (ansatzPhiVec N α β A) ∧
      ((kuramotoMeanPhase (ansatzPhiVec N α β A) : ℝ) : AddCircle (2 * Real.pi)) =
        (q : AddCircle (2 * Real.pi)) := by
  obtain ⟨m, hm⟩ := exists_int_add_mul_two_pi_mem_Icc (alphaOfMeanPhase N q β A)
  refine ⟨alphaOfMeanPhase N q β A + (m : ℝ) * (2 * Real.pi), hm, ?_, ?_⟩
  · rw [torusProj_eq_iff]
    refine ⟨fun _ ↦ m, ?_⟩
    ext i
    simp only [unstableRealVec_apply, PiLp.add_apply, ansatzPhiVec_apply, WithLp.equiv_symm_apply,
      ansatzPhiNode_def, ansatzPhi_def]
    ring
  · refine addCircle_eq_of_eq_add_int_mul (m := -m) ?_
    rw [kuramotoMeanPhase_ansatzPhiVec hN, alphaOfMeanPhase_def]
    push_cast; ring

/-- Equivalence between the 3-parameter torus definition `unstableParamSet` and the 2-parameter
mean-phase-reduced Euclidean parametrization `unstableRealVec`. -/
theorem mem_unstableParamSet_iff_exists_unstableRealVec {N : ℕ} (hN : 1 ≤ N) {q : ℝ}
    {θ : Fin N → AddCircle (2 * Real.pi)} :
    θ ∈ unstableParamSet N (q : AddCircle (2 * Real.pi)) ↔
      ∃ β ∈ Set.Ico (0 : ℝ) 1,
      ∃ A ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2),
        θ = torusProj (unstableRealVec N q β A) := by
  constructor
  · rintro ⟨α, _, β, hβ, A, hA, rfl, hmean⟩
    exact ⟨β, hβ, A, hA, torusProj_ansatzPhiVec_eq_unstableRealVec_of_meanPhase hN hmean⟩
  · rintro ⟨β, hβ, A, hA, rfl⟩
    obtain ⟨α, hα, hproj, hmean⟩ := exists_alpha_torusProj_eq_unstableRealVec hN q β A
    exact ⟨α, hα, β, hβ, A, hA, hproj, hmean⟩

/-- Restricted equivalence for `βtilde < 1`. -/
theorem mem_unstableParamSetRestricted_iff_exists_unstableRealVec {N : ℕ} (hN : 1 ≤ N)
    {q βtilde : ℝ} (hβtilde : βtilde < 1) {θ : Fin N → AddCircle (2 * Real.pi)} :
    θ ∈ unstableParamSetRestricted N (q : AddCircle (2 * Real.pi)) βtilde ↔
      ∃ β ∈ Set.Icc (0 : ℝ) βtilde,
      ∃ A ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2),
        θ = torusProj (unstableRealVec N q β A) := by
  constructor
  · rintro ⟨α, _, β, hβ, A, hA, rfl, hmean⟩
    exact ⟨β, hβ.1, A, hA, torusProj_ansatzPhiVec_eq_unstableRealVec_of_meanPhase hN hmean⟩
  · rintro ⟨β, hβ, A, hA, rfl⟩
    obtain ⟨α, hα, hproj, hmean⟩ := exists_alpha_torusProj_eq_unstableRealVec hN q β A
    exact ⟨α, hα, β, ⟨hβ, ⟨hβ.1, lt_of_le_of_lt hβ.2 hβtilde⟩⟩, A, hA, hproj, hmean⟩

/-- Any `A : ℝ` and `β ∈ [0, 1)` produce a point in `unstableParamSet` by `π`-periodicity. -/
theorem torusProj_unstableRealVec_mem_unstableParamSet {N : ℕ} (hN : 1 ≤ N) (q : ℝ)
    {β : ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1) (A : ℝ) :
    torusProj (unstableRealVec N q β A) ∈ unstableParamSet N (q : AddCircle (2 * Real.pi)) := by
  rw [mem_unstableParamSet_iff_exists_unstableRealVec hN]
  obtain ⟨m, hm⟩ := exists_int_add_mul_pi_mem_Icc A
  exact ⟨β, hβ, A + (m : ℝ) * Real.pi, hm, by rw [unstableRealVec_add_int_mul_pi hN]⟩

end MeanPhaseAndStep1

/-! ### 2. Globally Lipschitz Coupled `SU(1,1)` Möbius Flow -/

section MobiusFlow

/-- Scaled complex Kuramoto order parameter `Z_K(θ) = (K / N) ∑_j exp(i θ_j)`. -/
noncomputable def orderParam (K : ℝ) (N : ℕ) (θ : EuclideanSpace ℝ (Fin N)) : ℂ :=
  ((K / N : ℝ) : ℂ) * ∑ j : Fin N, Complex.exp (Complex.I * (θ j : ℂ))

theorem orderParam_def (K : ℝ) (N : ℕ) (θ : EuclideanSpace ℝ (Fin N)) :
    orderParam K N θ = ((K / N : ℝ) : ℂ) * ∑ j : Fin N, Complex.exp (Complex.I * (θ j : ℂ)) := by
  rfl

theorem kuramotoField_eq_im_orderParam (K : ℝ) (N : ℕ) (θ : EuclideanSpace ℝ (Fin N))
    (i : Fin N) :
    kuramotoField K N θ i =
      (orderParam K N θ * Complex.exp (-Complex.I * (θ i : ℂ))).im := by
  rw [kuramotoField_apply, orderParam_def, mul_assoc, Finset.sum_mul]
  have hsum :
      (∑ j : Fin N, Complex.exp (Complex.I * (θ j : ℂ)) * Complex.exp (-Complex.I * (θ i : ℂ))) =
        ∑ j : Fin N, Complex.exp (Complex.I * ((θ j - θ i : ℝ) : ℂ)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hsum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.im_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ (cexp_I_mul_im' (θ j - θ i)).symm

theorem norm_orderParam_le (K : ℝ) (N : ℕ) (θ : EuclideanSpace ℝ (Fin N)) :
    ‖orderParam K N θ‖ ≤ |K| := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [orderParam_def]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [orderParam_def, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_pos hNpos]
  calc |K| / (N : ℝ) * ‖∑ j : Fin N, Complex.exp (Complex.I * (θ j : ℂ))‖
      ≤ |K| / (N : ℝ) * ∑ j : Fin N, ‖Complex.exp (Complex.I * (θ j : ℂ))‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (div_nonneg (abs_nonneg K) hNpos.le)
    _ = |K| / (N : ℝ) * (N : ℝ) := by
        simp only [cexp_I_mul_norm', Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
    _ = |K| := div_mul_cancel₀ |K| hNpos.ne'

private lemma norm_cexp_I_sub_le (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ |a - b| := by
  have hlip : LipschitzWith 1 (fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ))) := by
    refine lipschitzWith_of_nnNorm_deriv_le ?_ ?_
    · intro x
      have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
      exact ((h1.const_mul Complex.I).cexp).differentiableAt
    · intro x
      have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
      have hd := (h1.const_mul Complex.I).cexp
      change ‖deriv (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ))) x‖ ≤ 1
      rw [hd.deriv, mul_one, norm_mul, cexp_I_mul_norm', Complex.norm_I, one_mul]
  simpa [dist_eq_norm, Real.norm_eq_abs] using hlip.dist_le_mul a b

private lemma norm_cexp_neg_I_sub_le (a b : ℝ) :
    ‖Complex.exp (-Complex.I * (a : ℂ)) - Complex.exp (-Complex.I * (b : ℂ))‖ ≤ |a - b| := by
  have h := norm_cexp_I_sub_le (-a) (-b)
  have heq : ∀ x : ℝ, Complex.exp (-Complex.I * (x : ℂ)) =
      Complex.exp (Complex.I * ((-x : ℝ) : ℂ)) := fun x ↦ by congr 1; push_cast; ring
  rw [heq a, heq b]
  exact h.trans_eq (by rw [← abs_neg]; congr 1; ring)

theorem lipschitzWith_orderParam (K : ℝ) (N : ℕ) :
    LipschitzWith ⟨|K|, abs_nonneg K⟩ (orderParam K N) := by
  refine LipschitzWith.of_dist_le_mul fun θ₁ θ₂ ↦ ?_
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [orderParam_def, Nat.cast_zero, div_zero, Complex.ofReal_zero, zero_mul, dist_self]
    exact mul_nonneg (NNReal.coe_nonneg _) dist_nonneg
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [dist_eq_norm, orderParam_def, orderParam_def, ← mul_sub, ← Finset.sum_sub_distrib,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hNpos]
  calc |K| / (N : ℝ) *
        ‖∑ j : Fin N, (Complex.exp (Complex.I * (θ₁ j : ℂ)) -
          Complex.exp (Complex.I * (θ₂ j : ℂ)))‖
      ≤ |K| / (N : ℝ) *
        ∑ j : Fin N, ‖Complex.exp (Complex.I * (θ₁ j : ℂ)) -
          Complex.exp (Complex.I * (θ₂ j : ℂ))‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (div_nonneg (abs_nonneg K) hNpos.le)
    _ ≤ |K| / (N : ℝ) * ∑ _j : Fin N, ‖θ₁ - θ₂‖ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
          (div_nonneg (abs_nonneg K) hNpos.le)
        refine (norm_cexp_I_sub_le (θ₁ j) (θ₂ j)).trans ?_
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (θ₁ - θ₂) j
    _ = |K| * dist θ₁ θ₂ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          div_mul_cancel₀ _ hNpos.ne', dist_eq_norm]

/-- Radial clamp projecting `ℂ` onto the closed unit disk `{w | ‖w‖ ≤ 1}` while fixing it. -/
noncomputable def unitDiskClamp (w : ℂ) : ℂ :=
  ((max 1 ‖w‖)⁻¹ : ℝ) • w

theorem unitDiskClamp_def (w : ℂ) : unitDiskClamp w = ((max 1 ‖w‖)⁻¹ : ℝ) • w := by rfl

theorem norm_unitDiskClamp (w : ℂ) : ‖unitDiskClamp w‖ = min 1 ‖w‖ := by
  rw [unitDiskClamp_def, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (le_trans zero_le_one (le_max_left 1 ‖w‖)))]
  rcases le_total ‖w‖ 1 with h | h
  · rw [max_eq_left h, min_eq_right h, inv_one, one_mul]
  · rw [max_eq_right h, min_eq_left h, inv_mul_cancel₀ (lt_of_lt_of_le zero_lt_one h).ne']

theorem norm_unitDiskClamp_le_one (w : ℂ) : ‖unitDiskClamp w‖ ≤ 1 := by
  rw [norm_unitDiskClamp]; exact min_le_left 1 ‖w‖

theorem unitDiskClamp_eq_self {w : ℂ} (hw : ‖w‖ ≤ 1) : unitDiskClamp w = w := by
  rw [unitDiskClamp_def, max_eq_left hw, inv_one, one_smul]

theorem lipschitzWith_unitDiskClamp : LipschitzWith 2 unitDiskClamp := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, unitDiskClamp_def, unitDiskClamp_def]
  set a : ℝ := max 1 ‖u‖
  set b : ℝ := max 1 ‖v‖
  have ha1 : 1 ≤ a := le_max_left 1 ‖u‖
  have hb1 : 1 ≤ b := le_max_left 1 ‖v‖
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha1
  have hb0 : 0 < b := lt_of_lt_of_le zero_lt_one hb1
  have hsplit : a⁻¹ • u - b⁻¹ • v = a⁻¹ • (u - v) + (a⁻¹ - b⁻¹) • v := by
    rw [smul_sub, sub_smul]; abel
  rw [hsplit]
  have h1 : ‖a⁻¹ • (u - v)‖ ≤ ‖u - v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha0)]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ ha1)
  have h2 : ‖(a⁻¹ - b⁻¹) • v‖ ≤ ‖u - v‖ := by
    rw [norm_smul, Real.norm_eq_abs,
      show a⁻¹ - b⁻¹ = (b - a) / (a * b) by field_simp [ha0.ne', hb0.ne'],
      abs_div, abs_of_pos (mul_pos ha0 hb0)]
    have hmax : |b - a| ≤ |‖v‖ - ‖u‖| := by
      rw [abs_le]
      have hsub : ‖v‖ - ‖u‖ ≤ |‖v‖ - ‖u‖| := le_abs_self _
      have hsub' : ‖u‖ - ‖v‖ ≤ |‖v‖ - ‖u‖| := by
        rw [abs_sub_comm]; exact le_abs_self _
      have hba : b ≤ a + |‖v‖ - ‖u‖| := max_le (by linarith [abs_nonneg (‖v‖ - ‖u‖)])
        (by linarith [le_max_right (1 : ℝ) ‖u‖])
      have hab : a ≤ b + |‖v‖ - ‖u‖| := max_le (by linarith [abs_nonneg (‖v‖ - ‖u‖)])
        (by linarith [le_max_right (1 : ℝ) ‖v‖])
      exact ⟨by linarith, by linarith⟩
    have hnorm : |‖v‖ - ‖u‖| ≤ ‖u - v‖ := by
      rw [abs_sub_comm]; exact abs_norm_sub_norm_le u v
    have hfrac : ‖v‖ / (a * b) ≤ 1 := by
      rw [div_le_one (mul_pos ha0 hb0)]
      nlinarith [le_max_right (1 : ℝ) ‖v‖]
    calc |b - a| / (a * b) * ‖v‖ = |b - a| * (‖v‖ / (a * b)) := by ring
      _ ≤ |b - a| * 1 := mul_le_mul_of_nonneg_left hfrac (abs_nonneg _)
      _ = |b - a| := mul_one _
      _ ≤ ‖u - v‖ := hmax.trans hnorm
  calc ‖a⁻¹ • (u - v) + (a⁻¹ - b⁻¹) • v‖
      ≤ ‖a⁻¹ • (u - v)‖ + ‖(a⁻¹ - b⁻¹) • v‖ := norm_add_le _ _
    _ ≤ ‖u - v‖ + ‖u - v‖ := add_le_add h1 h2
    _ = ((2 : ℝ≥0) : ℝ) * ‖u - v‖ := by norm_num; ring

/-- Globally Lipschitz coupled Kuramoto–Möbius (`SU(1,1)` / Watanabe–Strogatz) vector field on
`EuclideanSpace ℝ (Fin N) × ℂ × ℝ`. -/
noncomputable def mobiusCoupledField (K : ℝ) (N : ℕ)
    (x : EuclideanSpace ℝ (Fin N) × ℂ × ℝ) : EuclideanSpace ℝ (Fin N) × ℂ × ℝ :=
  let θ := x.1
  let w := x.2.1
  let ψ := x.2.2
  let zt := orderParam K N θ * Complex.exp (-Complex.I * (ψ : ℂ))
  let wc := unitDiskClamp w
  let dψ := (zt * starRingEnd ℂ wc).im
  let dw := (1 / 2 : ℂ) * (zt - starRingEnd ℂ zt * wc ^ 2) - Complex.I * (dψ : ℂ) * wc
  (kuramotoField K N θ, dw, dψ)

theorem mobiusCoupledField_def (K : ℝ) (N : ℕ)
    (x : EuclideanSpace ℝ (Fin N) × ℂ × ℝ) :
    mobiusCoupledField K N x =
      let zt := orderParam K N x.1 * Complex.exp (-Complex.I * (x.2.2 : ℂ))
      let wc := unitDiskClamp x.2.1
      let dψ := (zt * starRingEnd ℂ wc).im
      (kuramotoField K N x.1,
        (1 / 2 : ℂ) * (zt - starRingEnd ℂ zt * wc ^ 2) - Complex.I * (dψ : ℂ) * wc,
        dψ) := by rfl

/-- Exact algebraic simplification of the `w`-component of `mobiusCoupledField`:
`(1/2)(z̃ - z̃* wc²) - i Im(z̃ wc*) wc = (1/2)(1 - ‖wc‖²) z̃`. -/
theorem mobius_dw_eq (zt wc : ℂ) :
    (1 / 2 : ℂ) * (zt - starRingEnd ℂ zt * wc ^ 2) -
        Complex.I * (((zt * starRingEnd ℂ wc).im : ℝ) : ℂ) * wc =
      (1 / 2 : ℂ) * ((1 - ‖wc‖ ^ 2 : ℝ) : ℂ) * zt := by
  have him : Complex.I * (((zt * starRingEnd ℂ wc).im : ℝ) : ℂ) =
      (1 / 2 : ℂ) * (zt * starRingEnd ℂ wc - starRingEnd ℂ zt * wc) := by
    have hsub := Complex.sub_conj (zt * starRingEnd ℂ wc)
    have hconj : starRingEnd ℂ (zt * starRingEnd ℂ wc) = starRingEnd ℂ zt * wc := by
      simp
    rw [hconj] at hsub
    have h2 : (2 : ℂ) * Complex.I * (((zt * starRingEnd ℂ wc).im : ℝ) : ℂ) =
        zt * starRingEnd ℂ wc - starRingEnd ℂ zt * wc := by
      push_cast at hsub
      linear_combination -hsub
    linear_combination (1 / 2 : ℂ) * h2
  have hnorm : starRingEnd ℂ wc * wc = ((‖wc‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [him]
  push_cast at hnorm ⊢
  linear_combination -(1 / 2 : ℂ) * zt * hnorm

theorem mobiusCoupledField_snd_fst (K : ℝ) (N : ℕ)
    (x : EuclideanSpace ℝ (Fin N) × ℂ × ℝ) :
    (mobiusCoupledField K N x).2.1 =
      (1 / 2 : ℂ) * ((1 - ‖unitDiskClamp x.2.1‖ ^ 2 : ℝ) : ℂ) *
        (orderParam K N x.1 * Complex.exp (-Complex.I * (x.2.2 : ℂ))) := by
  rw [mobiusCoupledField_def]
  exact mobius_dw_eq _ _

theorem lipschitzWith_mobiusCoupledField (K : ℝ) (N : ℕ) :
    LipschitzWith ⟨4 * |K|, by positivity⟩ (mobiusCoupledField K N) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hK : 0 ≤ |K| := abs_nonneg K
  have h1 : ‖x.1 - y.1‖ ≤ dist x y := by
    rw [dist_eq_norm]; exact le_max_left _ _
  have h2 : ‖x.2.1 - y.2.1‖ ≤ dist x y := by
    rw [dist_eq_norm]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have h3 : ‖x.2.2 - y.2.2‖ ≤ dist x y := by
    rw [dist_eq_norm]
    exact (le_max_right _ _).trans (le_max_right _ _)
  set zt1 : ℂ := orderParam K N x.1 * Complex.exp (-Complex.I * (x.2.2 : ℂ))
  set zt2 : ℂ := orderParam K N y.1 * Complex.exp (-Complex.I * (y.2.2 : ℂ))
  set wc1 : ℂ := unitDiskClamp x.2.1
  set wc2 : ℂ := unitDiskClamp y.2.1
  have hzt1 : ‖zt1‖ ≤ |K| := by
    rw [norm_mul, cexp_neg_I_mul_norm', mul_one]; exact norm_orderParam_le K N x.1
  have hzt2 : ‖zt2‖ ≤ |K| := by
    rw [norm_mul, cexp_neg_I_mul_norm', mul_one]; exact norm_orderParam_le K N y.1
  have hzt_diff : ‖zt1 - zt2‖ ≤ 2 * |K| * dist x y := by
    have hsp : zt1 - zt2 =
        (orderParam K N x.1 - orderParam K N y.1) * Complex.exp (-Complex.I * (x.2.2 : ℂ)) +
          orderParam K N y.1 *
            (Complex.exp (-Complex.I * (x.2.2 : ℂ)) - Complex.exp (-Complex.I * (y.2.2 : ℂ))) := by
      dsimp [zt1, zt2]; ring
    rw [hsp]
    have ha : ‖(orderParam K N x.1 - orderParam K N y.1) *
        Complex.exp (-Complex.I * (x.2.2 : ℂ))‖ ≤ |K| * dist x y := by
      rw [norm_mul, cexp_neg_I_mul_norm', mul_one]
      have hl := (lipschitzWith_orderParam K N).dist_le_mul x.1 y.1
      rw [dist_eq_norm, dist_eq_norm] at hl
      exact hl.trans (mul_le_mul_of_nonneg_left h1 hK)
    have hb : ‖orderParam K N y.1 *
        (Complex.exp (-Complex.I * (x.2.2 : ℂ)) - Complex.exp (-Complex.I * (y.2.2 : ℂ)))‖ ≤
        |K| * dist x y := by
      rw [norm_mul]
      calc ‖orderParam K N y.1‖ *
            ‖Complex.exp (-Complex.I * (x.2.2 : ℂ)) - Complex.exp (-Complex.I * (y.2.2 : ℂ))‖
          ≤ |K| * |x.2.2 - y.2.2| :=
            mul_le_mul (norm_orderParam_le K N y.1) (norm_cexp_neg_I_sub_le x.2.2 y.2.2)
              (norm_nonneg _) hK
        _ ≤ |K| * dist x y :=
            mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using h3) hK
    linarith [norm_add_le
      ((orderParam K N x.1 - orderParam K N y.1) * Complex.exp (-Complex.I * (x.2.2 : ℂ)))
      (orderParam K N y.1 *
        (Complex.exp (-Complex.I * (x.2.2 : ℂ)) - Complex.exp (-Complex.I * (y.2.2 : ℂ))))]
  have hwc_diff : ‖wc1 - wc2‖ ≤ 2 * dist x y := by
    have hl := lipschitzWith_unitDiskClamp.dist_le_mul x.2.1 y.2.1
    rw [dist_eq_norm, dist_eq_norm] at hl
    exact hl.trans (by push_cast; linarith)
  have hfirst : dist (mobiusCoupledField K N x).1 (mobiusCoupledField K N y).1 ≤
      4 * |K| * dist x y := by
    have hl := (lipschitzWith_kuramotoField K N).dist_le_mul x.1 y.1
    change dist (kuramotoField K N x.1) (kuramotoField K N y.1) ≤ 4 * |K| * dist x y
    rw [dist_eq_norm] at hl
    have : (2 : ℝ) * |K| * ‖x.1 - y.1‖ ≤ 4 * |K| * dist x y := by
      have hdn : 0 ≤ dist x y := dist_nonneg
      nlinarith
    exact hl.trans this
  have hdw : dist (mobiusCoupledField K N x).2.1 (mobiusCoupledField K N y).2.1 ≤
      4 * |K| * dist x y := by
    rw [dist_eq_norm, mobiusCoupledField_snd_fst, mobiusCoupledField_snd_fst]
    set s1 : ℝ := 1 - ‖wc1‖ ^ 2
    set s2 : ℝ := 1 - ‖wc2‖ ^ 2
    have hs1 : |s1| ≤ 1 := by
      rw [abs_le]
      have hle := norm_unitDiskClamp_le_one x.2.1
      have hnn := norm_nonneg wc1
      exact ⟨by nlinarith, by nlinarith⟩
    have hs_diff : |s1 - s2| ≤ 2 * dist x y := by
      have h1_le := norm_unitDiskClamp_le_one x.2.1
      have h2_le := norm_unitDiskClamp_le_one y.2.1
      have hfac : s1 - s2 = (‖wc2‖ - ‖wc1‖) * (‖wc2‖ + ‖wc1‖) := by dsimp [s1, s2]; ring
      rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      have hn : |‖wc2‖ - ‖wc1‖| ≤ dist x y := by
        rw [norm_unitDiskClamp, norm_unitDiskClamp]
        have hmin : |min 1 ‖y.2.1‖ - min 1 ‖x.2.1‖| ≤ |‖y.2.1‖ - ‖x.2.1‖| := by
          rw [abs_le]
          have hsub : ‖y.2.1‖ - ‖x.2.1‖ ≤ |‖y.2.1‖ - ‖x.2.1‖| := le_abs_self _
          have hsub' : ‖x.2.1‖ - ‖y.2.1‖ ≤ |‖y.2.1‖ - ‖x.2.1‖| := by
            rw [abs_sub_comm]; exact le_abs_self _
          have ha : min 1 ‖x.2.1‖ ≤ min 1 ‖y.2.1‖ + |‖y.2.1‖ - ‖x.2.1‖| := by
            rcases le_total 1 ‖y.2.1‖ with hy | hy
            · rw [min_eq_left hy]
              linarith [min_le_left (1 : ℝ) ‖x.2.1‖, abs_nonneg (‖y.2.1‖ - ‖x.2.1‖)]
            · rw [min_eq_right hy]; linarith [min_le_right (1 : ℝ) ‖x.2.1‖]
          have hb : min 1 ‖y.2.1‖ ≤ min 1 ‖x.2.1‖ + |‖y.2.1‖ - ‖x.2.1‖| := by
            rcases le_total 1 ‖x.2.1‖ with hx | hx
            · rw [min_eq_left hx]
              linarith [min_le_left (1 : ℝ) ‖y.2.1‖, abs_nonneg (‖y.2.1‖ - ‖x.2.1‖)]
            · rw [min_eq_right hx]; linarith [min_le_right (1 : ℝ) ‖y.2.1‖]
          exact ⟨by linarith, by linarith⟩
        have hnorm : |‖y.2.1‖ - ‖x.2.1‖| ≤ ‖x.2.1 - y.2.1‖ := by
          rw [abs_sub_comm]; exact abs_norm_sub_norm_le x.2.1 y.2.1
        exact hmin.trans (hnorm.trans h2)
      nlinarith [abs_nonneg (‖wc2‖ - ‖wc1‖)]
    have hsp : (1 / 2 : ℂ) * (s1 : ℂ) * zt1 - (1 / 2 : ℂ) * (s2 : ℂ) * zt2 =
        (1 / 2 : ℂ) * (((s1 - s2 : ℝ) : ℂ) * zt2 + (s1 : ℂ) * (zt1 - zt2)) := by
      push_cast; ring
    rw [hsp, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    have hterm1 : ‖((s1 - s2 : ℝ) : ℂ) * zt2‖ ≤ 2 * |K| * dist x y := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |s1 - s2| * ‖zt2‖ ≤ (2 * dist x y) * |K| :=
            mul_le_mul hs_diff hzt2 (norm_nonneg _) (by positivity)
        _ = 2 * |K| * dist x y := by ring
    have hterm2 : ‖(s1 : ℂ) * (zt1 - zt2)‖ ≤ 2 * |K| * dist x y := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |s1| * ‖zt1 - zt2‖ ≤ 1 * (2 * |K| * dist x y) :=
            mul_le_mul hs1 hzt_diff (norm_nonneg _) zero_le_one
        _ = 2 * |K| * dist x y := one_mul _
    have hsum := norm_add_le (((s1 - s2 : ℝ) : ℂ) * zt2) ((s1 : ℂ) * (zt1 - zt2))
    have hdn : 0 ≤ dist x y := dist_nonneg
    nlinarith
  have hdpsi : dist (mobiusCoupledField K N x).2.2 (mobiusCoupledField K N y).2.2 ≤
      4 * |K| * dist x y := by
    rw [Real.dist_eq, mobiusCoupledField_def, mobiusCoupledField_def]
    change |(zt1 * starRingEnd ℂ wc1).im - (zt2 * starRingEnd ℂ wc2).im| ≤ 4 * |K| * dist x y
    have him : |(zt1 * starRingEnd ℂ wc1).im - (zt2 * starRingEnd ℂ wc2).im| ≤
        ‖zt1 * starRingEnd ℂ wc1 - zt2 * starRingEnd ℂ wc2‖ := by
      rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _
    refine him.trans ?_
    have hsp : zt1 * starRingEnd ℂ wc1 - zt2 * starRingEnd ℂ wc2 =
        (zt1 - zt2) * starRingEnd ℂ wc1 + zt2 * starRingEnd ℂ (wc1 - wc2) := by
      rw [map_sub]; ring
    rw [hsp]
    have ha : ‖(zt1 - zt2) * starRingEnd ℂ wc1‖ ≤ 2 * |K| * dist x y := by
      rw [norm_mul, Complex.norm_conj]
      exact (mul_le_mul_of_nonneg_left (norm_unitDiskClamp_le_one x.2.1) (norm_nonneg _)).trans
        (by simpa [mul_one] using hzt_diff)
    have hb : ‖zt2 * starRingEnd ℂ (wc1 - wc2)‖ ≤ 2 * |K| * dist x y := by
      rw [norm_mul, Complex.norm_conj]
      calc ‖zt2‖ * ‖wc1 - wc2‖ ≤ |K| * (2 * dist x y) :=
            mul_le_mul hzt2 hwc_diff (norm_nonneg _) hK
        _ = 2 * |K| * dist x y := by ring
    linarith [norm_add_le ((zt1 - zt2) * starRingEnd ℂ wc1) (zt2 * starRingEnd ℂ (wc1 - wc2))]
  change max (dist (mobiusCoupledField K N x).1 (mobiusCoupledField K N y).1)
    (max (dist (mobiusCoupledField K N x).2.1 (mobiusCoupledField K N y).2.1)
      (dist (mobiusCoupledField K N x).2.2 (mobiusCoupledField K N y).2.2)) ≤
    4 * |K| * dist x y
  exact max_le hfirst (max_le hdw hdpsi)

/-- Global flow of the coupled Kuramoto–Möbius (`SU(1,1)`) ODE system. -/
noncomputable def mobiusCoupledFlow (K : ℝ) (N : ℕ) :
    Flow ℝ (EuclideanSpace ℝ (Fin N) × ℂ × ℝ) :=
  TauCeti.flowOfLipschitz (mobiusCoupledField K N) (lipschitzWith_mobiusCoupledField K N)

theorem mobiusCoupledFlow_def (K : ℝ) (N : ℕ) :
    mobiusCoupledFlow K N =
      TauCeti.flowOfLipschitz (mobiusCoupledField K N) (lipschitzWith_mobiusCoupledField K N) := by
  rfl

theorem hasDerivAt_mobiusCoupledFlow (K : ℝ) (N : ℕ)
    (x : EuclideanSpace ℝ (Fin N) × ℂ × ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ mobiusCoupledFlow K N s x)
      (mobiusCoupledField K N (mobiusCoupledFlow K N t x)) t :=
  TauCeti.hasDerivAt_flowOfLipschitz (lipschitzWith_mobiusCoupledField K N) x t

/-- The first component of `mobiusCoupledFlow` coincides identically with `kuramotoRealFlow`. -/
theorem mobiusCoupledFlow_fst (K : ℝ) (N : ℕ) (t : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin N)) (w₀ : ℂ) (ψ₀ : ℝ) :
    (mobiusCoupledFlow K N t (θ₀, w₀, ψ₀)).1 = kuramotoRealFlow K N t θ₀ := by
  have hderiv : ∀ s, HasDerivAt (fun τ ↦ (mobiusCoupledFlow K N τ (θ₀, w₀, ψ₀)).1)
      (kuramotoField K N (mobiusCoupledFlow K N s (θ₀, w₀, ψ₀)).1) s := fun s ↦ by
    exact (ContinuousLinearMap.fst ℝ _ _).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_mobiusCoupledFlow K N (θ₀, w₀, ψ₀) s)
  have huniq := eq_kuramotoRealFlow_of_hasDerivAt hderiv t
  simpa [Flow.map_zero_apply] using huniq

private lemma hasDerivAt_mobius_w (K : ℝ) (N : ℕ)
    (x : EuclideanSpace ℝ (Fin N) × ℂ × ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ (mobiusCoupledFlow K N s x).2.1)
      ((1 / 2 : ℂ) * ((1 - ‖unitDiskClamp (mobiusCoupledFlow K N t x).2.1‖ ^ 2 : ℝ) : ℂ) *
        (orderParam K N (mobiusCoupledFlow K N t x).1 *
          Complex.exp (-Complex.I * ((mobiusCoupledFlow K N t x).2.2 : ℂ)))) t := by
  have hproj := ((ContinuousLinearMap.fst ℝ ℂ ℝ).comp
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin N)) (ℂ × ℝ))).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_mobiusCoupledFlow K N x t)
  exact hproj.congr_deriv (mobiusCoupledField_snd_fst K N _)

private lemma hasDerivAt_mobius_psi (K : ℝ) (N : ℕ)
    (x : EuclideanSpace ℝ (Fin N) × ℂ × ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ (mobiusCoupledFlow K N s x).2.2)
      ((orderParam K N (mobiusCoupledFlow K N t x).1 *
          Complex.exp (-Complex.I * ((mobiusCoupledFlow K N t x).2.2 : ℂ)) *
          starRingEnd ℂ (unitDiskClamp (mobiusCoupledFlow K N t x).2.1)).im) t := by
  have hproj := ((ContinuousLinearMap.snd ℝ ℂ ℝ).comp
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin N)) (ℂ × ℝ))).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_mobiusCoupledFlow K N x t)
  exact hproj.congr_deriv (by rw [ContinuousLinearMap.comp_apply]; rfl)

private lemma hasDerivAt_norm_sq_complex {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ ‖f s‖ ^ 2) (2 * (f' * starRingEnd ℂ (f t)).re) t := by
  have hre : HasDerivAt (fun s ↦ (f s).re) f'.re t := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf
  have him : HasDerivAt (fun s ↦ (f s).im) f'.im t := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf
  have hsq : (fun s ↦ ‖f s‖ ^ 2) = fun s ↦ (f s).re ^ 2 + (f s).im ^ 2 := by
    ext s; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [hsq]
  refine ((hre.pow 2).add (him.pow 2)).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Complex.mul_re, Complex.conj_re,
    Complex.conj_im]
  ring

/-- The open unit disk `{w : ℂ | ‖w‖ < 1}` is globally invariant (for all `t : ℝ`) under
`mobiusCoupledFlow`. -/
theorem norm_mobiusCoupledFlow_lt_one (K : ℝ) (N : ℕ) (t : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin N)) {w₀ : ℂ} (hw₀ : ‖w₀‖ < 1) (ψ₀ : ℝ) :
    ‖(mobiusCoupledFlow K N t (θ₀, w₀, ψ₀)).2.1‖ < 1 := by
  let x : EuclideanSpace ℝ (Fin N) × ℂ × ℝ := (θ₀, w₀, ψ₀)
  let w : ℝ → ℂ := fun s ↦ (mobiusCoupledFlow K N s x).2.1
  let zt : ℝ → ℂ := fun s ↦ orderParam K N (mobiusCoupledFlow K N s x).1 *
    Complex.exp (-Complex.I * ((mobiusCoupledFlow K N s x).2.2 : ℂ))
  let lam : ℝ → ℝ := fun s ↦ (zt s * starRingEnd ℂ (unitDiskClamp (w s))).re
  have hflow_cont : Continuous (fun s : ℝ ↦ mobiusCoupledFlow K N s x) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_mobiusCoupledFlow K N x s).continuousAt
  have hw_cont : Continuous w := continuous_fst.comp (continuous_snd.comp hflow_cont)
  have hlam_cont : Continuous lam := by
    refine Complex.continuous_re.comp (Continuous.mul ?_ ?_)
    · refine Continuous.mul ?_ ?_
      · exact (lipschitzWith_orderParam K N).continuous.comp (continuous_fst.comp hflow_cont)
      · refine Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp ?_))
        exact continuous_snd.comp (continuous_snd.comp hflow_cont)
    · exact Complex.continuous_conj.comp (lipschitzWith_unitDiskClamp.continuous.comp hw_cont)
  have hE_const : ∀ {a b : ℝ}, a < b → (∀ s ∈ Set.Icc a b, ‖w s‖ ≤ 1) →
      Real.exp (∫ u in (0 : ℝ)..b, lam u) * (1 - ‖w b‖ ^ 2) =
        Real.exp (∫ u in (0 : ℝ)..a, lam u) * (1 - ‖w a‖ ^ 2) := by
    intro a b hab hle
    let E : ℝ → ℝ := fun s ↦ Real.exp (∫ u in (0 : ℝ)..s, lam u) * (1 - ‖w s‖ ^ 2)
    have hE_cont : Continuous E :=
      (Real.continuous_exp.comp
        (intervalIntegral.continuous_primitive (fun u v ↦ hlam_cont.intervalIntegrable u v) 0)).mul
        (continuous_const.sub (hw_cont.norm.pow 2))
    have hE_deriv : ∀ s ∈ Set.Ioo a b, HasDerivAt E 0 s := by
      intro s hs
      have hws : ‖w s‖ ≤ 1 := hle s ⟨hs.1.le, hs.2.le⟩
      have hwc : unitDiskClamp (w s) = w s := unitDiskClamp_eq_self hws
      have hint : HasDerivAt (fun τ ↦ ∫ u in (0 : ℝ)..τ, lam u) (lam s) s :=
        intervalIntegral.integral_hasDerivAt_right (hlam_cont.intervalIntegrable 0 s)
          (hlam_cont.stronglyMeasurableAtFilter _ _) hlam_cont.continuousAt
      have hexp := hint.exp
      have hnsq := (hasDerivAt_const s (1 : ℝ)).sub
        (hasDerivAt_norm_sq_complex (hasDerivAt_mobius_w K N x s))
      refine (hexp.mul hnsq).congr_deriv ?_
      have hrew : ((1 / 2 : ℂ) * ((1 - ‖unitDiskClamp (w s)‖ ^ 2 : ℝ) : ℂ) * zt s *
          starRingEnd ℂ (w s)).re = (1 / 2 : ℝ) * (1 - ‖w s‖ ^ 2) * lam s := by
        rw [hwc]
        have hmul : (1 / 2 : ℂ) * ((1 - ‖w s‖ ^ 2 : ℝ) : ℂ) * zt s * starRingEnd ℂ (w s) =
            (((1 / 2 : ℝ) * (1 - ‖w s‖ ^ 2) : ℝ) : ℂ) * (zt s * starRingEnd ℂ (w s)) := by
          push_cast; ring
        rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        simp only [lam, hwc]
      change Real.exp (∫ u in (0 : ℝ)..s, lam u) * lam s * (1 - ‖w s‖ ^ 2) +
        Real.exp (∫ u in (0 : ℝ)..s, lam u) *
          (0 - 2 * ((1 / 2 : ℂ) * ((1 - ‖unitDiskClamp (w s)‖ ^ 2 : ℝ) : ℂ) * zt s *
            starRingEnd ℂ (w s)).re) = 0
      rw [hrew]; ring
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope E (fun _ ↦ 0) hab hE_cont.continuousOn
      (fun s hs ↦ hE_deriv s hs)
    have hsub : E b - E a = 0 := by
      have := (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hab.ne')
      exact this
    exact sub_eq_zero.mp hsub
  have hw0 : ‖w 0‖ < 1 := by simpa [w, x, Flow.map_zero_apply] using hw₀
  by_contra hnot
  push Not at hnot
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · let S : Set ℝ := Set.Icc t 0 ∩ {s | 1 ≤ ‖w s‖}
    have hSc : IsCompact S :=
      isCompact_Icc.inter_right (isClosed_le continuous_const hw_cont.norm)
    have hSne : S.Nonempty := ⟨t, ⟨le_rfl, ht.le⟩, hnot⟩
    obtain ⟨tstar, htstar_mem, htstar_max⟩ := hSc.exists_isMaxOn hSne continuousOn_id
    have htstar_lt : tstar < 0 := lt_of_le_of_ne htstar_mem.1.2 fun heq ↦ by
      have h2 : 1 ≤ ‖w tstar‖ := htstar_mem.2
      rw [heq] at h2; linarith
    have hle : ∀ s ∈ Set.Icc tstar 0, ‖w s‖ ≤ 1 := by
      intro s hs
      by_cases hst : s = tstar
      · rw [hst]
        by_contra hgt; push Not at hgt
        obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hw_cont.norm.continuousAt (x := tstar))
          (‖w tstar‖ - 1) (sub_pos.mpr hgt)
        set s' : ℝ := min (tstar + δ / 2) 0
        have hs'_lt : tstar < s' := lt_min (by linarith) htstar_lt
        have hs'_mem : s' ∈ Set.Icc t 0 := ⟨le_trans htstar_mem.1.1 hs'_lt.le, min_le_right _ _⟩
        have hs'_dist : dist s' tstar < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs'_lt)]
          linarith [min_le_left (tstar + δ / 2) 0]
        have hs'_ge : 1 ≤ ‖w s'‖ := by
          have := hball hs'_dist; rw [Real.dist_eq, abs_lt] at this; linarith
        exact not_lt.mpr (htstar_max ⟨hs'_mem, hs'_ge⟩) hs'_lt
      · by_contra hgt; push Not at hgt
        have hs_mem : s ∈ S := ⟨⟨le_trans htstar_mem.1.1 hs.1, hs.2⟩, hgt.le⟩
        exact hst (le_antisymm (htstar_max hs_mem) hs.1)
    have hnorm1 : ‖w tstar‖ = 1 := le_antisymm (hle tstar ⟨le_rfl, htstar_lt.le⟩) htstar_mem.2
    have hconst := hE_const htstar_lt hle
    rw [hnorm1] at hconst
    simp only [one_pow, sub_self, mul_zero, intervalIntegral.integral_same, Real.exp_zero,
      one_mul] at hconst
    nlinarith [norm_nonneg (w 0)]
  · exact not_lt.mpr hnot hw0
  · let S : Set ℝ := Set.Icc 0 t ∩ {s | 1 ≤ ‖w s‖}
    have hSc : IsCompact S :=
      isCompact_Icc.inter_right (isClosed_le continuous_const hw_cont.norm)
    have hSne : S.Nonempty := ⟨t, ⟨ht.le, le_rfl⟩, hnot⟩
    obtain ⟨tstar, htstar_mem, htstar_min⟩ := hSc.exists_isMinOn hSne continuousOn_id
    have htstar_pos : 0 < tstar := lt_of_le_of_ne htstar_mem.1.1 fun heq ↦ by
      have h2 : 1 ≤ ‖w tstar‖ := htstar_mem.2
      rw [← heq] at h2; linarith
    have hle : ∀ s ∈ Set.Icc 0 tstar, ‖w s‖ ≤ 1 := by
      intro s hs
      by_cases hst : s = tstar
      · rw [hst]
        by_contra hgt; push Not at hgt
        obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hw_cont.norm.continuousAt (x := tstar))
          (‖w tstar‖ - 1) (sub_pos.mpr hgt)
        set s' : ℝ := max (tstar - δ / 2) 0
        have hs'_lt : s' < tstar := max_lt (by linarith) htstar_pos
        have hs'_mem : s' ∈ Set.Icc 0 t := ⟨le_max_right _ _, le_trans hs'_lt.le htstar_mem.1.2⟩
        have hs'_dist : dist s' tstar < δ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs'_lt)]
          linarith [le_max_left (tstar - δ / 2) 0]
        have hs'_ge : 1 ≤ ‖w s'‖ := by
          have := hball hs'_dist; rw [Real.dist_eq, abs_lt] at this; linarith
        exact not_lt.mpr (htstar_min ⟨hs'_mem, hs'_ge⟩) hs'_lt
      · by_contra hgt; push Not at hgt
        have hs_mem : s ∈ S := ⟨⟨hs.1, le_trans hs.2 htstar_mem.1.2⟩, hgt.le⟩
        exact hst (le_antisymm hs.2 (htstar_min hs_mem))
    have hnorm1 : ‖w tstar‖ = 1 := le_antisymm (hle tstar ⟨htstar_pos.le, le_rfl⟩) htstar_mem.2
    have hconst := hE_const htstar_pos hle
    rw [hnorm1] at hconst
    simp only [one_pow, sub_self, mul_zero, intervalIntegral.integral_same, Real.exp_zero,
      one_mul] at hconst
    nlinarith [norm_nonneg (w 0)]

private lemma one_add_conj_mul_ne_zero {w η : ℂ} (hw : ‖w‖ < 1) (hη : ‖η‖ = 1) :
    1 + starRingEnd ℂ w * η ≠ 0 := by
  intro h
  have hn := congrArg norm (eq_neg_of_add_eq_zero_right h)
  rw [norm_mul, Complex.norm_conj, hη, mul_one, norm_neg, norm_one] at hn
  exact hw.ne hn

private lemma norm_mobius_map {w η : ℂ} (hw : ‖w‖ < 1) (hη : ‖η‖ = 1) (ψ : ℝ) :
    ‖Complex.exp (Complex.I * (ψ : ℂ)) * (η + w) / (1 + starRingEnd ℂ w * η)‖ = 1 := by
  have hden := one_add_conj_mul_ne_zero hw hη
  have hηmul : starRingEnd ℂ η * η = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hη]; norm_num
  have hconj : starRingEnd ℂ (1 + starRingEnd ℂ w * η) = starRingEnd ℂ η * (η + w) := by
    simp only [map_add, map_one, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    linear_combination -hηmul
  rw [norm_div, norm_mul, cexp_I_mul_norm', one_mul, ← Complex.norm_conj (1 + starRingEnd ℂ w * η),
    hconj, norm_mul, Complex.norm_conj, hη, one_mul]
  refine div_self ?_
  intro h0
  apply hden
  have h0' : ‖starRingEnd ℂ (1 + starRingEnd ℂ w * η)‖ = 0 := by
    rw [hconj, norm_mul, Complex.norm_conj, hη, one_mul, h0]
  rw [Complex.norm_conj, norm_eq_zero] at h0'
  exact h0'

/-- **Möbius cocycle identity**: along `mobiusCoupledFlow K N` with `‖w₀‖ < 1`, if a unit-circle
point `η` satisfies `exp(i θ₀_j) = exp(i ψ₀) (η + w₀) / (1 + conj(w₀) η)` at `t = 0`, then
`exp(i (kuramotoRealFlow K N t θ₀)_j) = exp(i ψ(t)) (η + w(t)) / (1 + conj(w(t)) η)` for all
`t : ℝ`. -/
theorem cexp_kuramotoRealFlow_eq_mobius (K : ℝ) (N : ℕ)
    (θ₀ : EuclideanSpace ℝ (Fin N)) {w₀ : ℂ} (hw₀ : ‖w₀‖ < 1) (ψ₀ : ℝ)
    {η : ℂ} (hη : ‖η‖ = 1) (j : Fin N)
    (hinit : Complex.exp (Complex.I * (θ₀ j : ℂ)) =
      Complex.exp (Complex.I * (ψ₀ : ℂ)) * (η + w₀) / (1 + starRingEnd ℂ w₀ * η))
    (t : ℝ) :
    Complex.exp (Complex.I * (kuramotoRealFlow K N t θ₀ j : ℂ)) =
      Complex.exp (Complex.I * ((mobiusCoupledFlow K N t (θ₀, w₀, ψ₀)).2.2 : ℂ)) *
          (η + (mobiusCoupledFlow K N t (θ₀, w₀, ψ₀)).2.1) /
        (1 + starRingEnd ℂ (mobiusCoupledFlow K N t (θ₀, w₀, ψ₀)).2.1 * η) := by
  let x : EuclideanSpace ℝ (Fin N) × ℂ × ℝ := (θ₀, w₀, ψ₀)
  let θ : ℝ → EuclideanSpace ℝ (Fin N) := fun s ↦ kuramotoRealFlow K N s θ₀
  let w : ℝ → ℂ := fun s ↦ (mobiusCoupledFlow K N s x).2.1
  let ψ : ℝ → ℝ := fun s ↦ (mobiusCoupledFlow K N s x).2.2
  let Z : ℝ → ℂ := fun s ↦ orderParam K N (θ s)
  let v : ℝ → ℂ → ℂ := fun s z ↦ (1 / 2 : ℂ) * (Z s - starRingEnd ℂ (Z s) * z ^ 2)
  let f : ℝ → ℂ := fun s ↦ Complex.exp (Complex.I * (θ s j : ℂ))
  let g : ℝ → ℂ := fun s ↦
    Complex.exp (Complex.I * (ψ s : ℂ)) * (η + w s) / (1 + starRingEnd ℂ (w s) * η)
  have hθ_eq : ∀ s, (mobiusCoupledFlow K N s x).1 = θ s := fun s ↦
    mobiusCoupledFlow_fst K N s θ₀ w₀ ψ₀
  have hw_lt : ∀ s, ‖w s‖ < 1 := fun s ↦ norm_mobiusCoupledFlow_lt_one K N s θ₀ hw₀ ψ₀
  have hv_lip : ∀ s, LipschitzOnWith ⟨|K|, abs_nonneg K⟩ (v s) (Metric.closedBall (0 : ℂ) 1) := by
    intro s
    refine LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hz₁ hz₂
    rw [dist_eq_norm, dist_eq_norm]
    have hdiff : v s z₁ - v s z₂ =
        -(1 / 2 : ℂ) * starRingEnd ℂ (Z s) * (z₁ + z₂) * (z₁ - z₂) := by
      dsimp [v]; ring
    rw [hdiff, norm_mul, norm_mul, norm_mul, norm_neg, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num,
      Complex.norm_conj]
    have hZ : ‖Z s‖ ≤ |K| := norm_orderParam_le K N (θ s)
    have hadd : ‖z₁ + z₂‖ ≤ 2 := by linarith [norm_add_le z₁ z₂]
    have hmul : 1 / 2 * ‖Z s‖ * ‖z₁ + z₂‖ ≤ |K| := by
      nlinarith [norm_nonneg (Z s), norm_nonneg (z₁ + z₂)]
    exact mul_le_mul_of_nonneg_right hmul (norm_nonneg _)
  have hf_sol : ∀ s, HasDerivAt f (v s (f s)) s ∧ f s ∈ Metric.closedBall (0 : ℂ) 1 := by
    intro s
    refine ⟨?_, by rw [Metric.mem_closedBall, dist_zero_right, cexp_I_mul_norm']⟩
    have hθj : HasDerivAt (fun τ ↦ θ τ j) (kuramotoField K N (θ s) j) s :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_kuramotoRealFlow K N θ₀ s)
    have hcexp : HasDerivAt f
        (f s * (Complex.I * ((kuramotoField K N (θ s) j : ℝ) : ℂ))) s :=
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hθj).const_mul Complex.I).cexp
    refine hcexp.congr_deriv ?_
    rw [kuramotoField_eq_im_orderParam K N (θ s) j]
    have hsub := Complex.sub_conj (Z s * Complex.exp (-Complex.I * (θ s j : ℂ)))
    have hconj : starRingEnd ℂ (Z s * Complex.exp (-Complex.I * (θ s j : ℂ))) =
        starRingEnd ℂ (Z s) * f s := by
      rw [map_mul, ← Complex.exp_conj]
      congr 2
      simp [Complex.conj_ofReal]
    rw [hconj] at hsub
    have h2 : (2 : ℂ) * Complex.I *
        (((Z s * Complex.exp (-Complex.I * (θ s j : ℂ))).im : ℝ) : ℂ) =
        Z s * Complex.exp (-Complex.I * (θ s j : ℂ)) - starRingEnd ℂ (Z s) * f s := by
      push_cast at hsub
      linear_combination -hsub
    have hmul_inv : f s * Complex.exp (-Complex.I * (θ s j : ℂ)) = 1 := by
      dsimp [f]; rw [← Complex.exp_add, show Complex.I * (θ s j : ℂ) + -Complex.I * (θ s j : ℂ) =
        0 by ring, Complex.exp_zero]
    dsimp [v]
    linear_combination (1 / 2 : ℂ) * f s * h2 + (1 / 2 : ℂ) * Z s * hmul_inv
  have hg_sol : ∀ s, HasDerivAt g (v s (g s)) s ∧ g s ∈ Metric.closedBall (0 : ℂ) 1 := by
    intro s
    have hws := hw_lt s
    have hwc : unitDiskClamp (w s) = w s := unitDiskClamp_eq_self hws.le
    refine ⟨?_, by rw [Metric.mem_closedBall, dist_zero_right, norm_mobius_map hws hη]⟩
    set u : ℂ := Complex.exp (Complex.I * (ψ s : ℂ))
    set uinv : ℂ := Complex.exp (-Complex.I * (ψ s : ℂ))
    set zt : ℂ := Z s * uinv
    set dw : ℂ := (1 / 2 : ℂ) * ((1 - ‖w s‖ ^ 2 : ℝ) : ℂ) * zt
    set dψ : ℝ := (zt * starRingEnd ℂ (w s)).im
    have huuinv : u * uinv = 1 := by
      dsimp [u, uinv]; rw [← Complex.exp_add, show Complex.I * (ψ s : ℂ) + -Complex.I * (ψ s : ℂ) =
        0 by ring, Complex.exp_zero]
    have hψ_d : HasDerivAt ψ dψ s := by
      have h := hasDerivAt_mobius_psi K N x s
      simpa only [hθ_eq s, hwc, dψ, zt, Z, uinv, ψ, w] using h
    have hw_d : HasDerivAt w dw s := by
      have h := hasDerivAt_mobius_w K N x s
      simpa only [hθ_eq s, hwc, dw, zt, Z, uinv, ψ, w] using h
    have hwc_d : HasDerivAt (fun τ ↦ starRingEnd ℂ (w τ)) (starRingEnd ℂ dw) s :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt s hw_d
    have hu_d : HasDerivAt (fun τ ↦ Complex.exp (Complex.I * (ψ τ : ℂ)))
        (u * (Complex.I * (dψ : ℂ))) s :=
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hψ_d).const_mul Complex.I).cexp
    have hnum_d : HasDerivAt (fun τ ↦ Complex.exp (Complex.I * (ψ τ : ℂ)) * (η + w τ))
        (u * (Complex.I * (dψ : ℂ)) * (η + w s) + u * dw) s :=
      hu_d.mul (hw_d.const_add η)
    have hden_d : HasDerivAt (fun τ ↦ 1 + starRingEnd ℂ (w τ) * η) (starRingEnd ℂ dw * η) s :=
      (hwc_d.mul_const η).const_add (1 : ℂ)
    have hden_ne : 1 + starRingEnd ℂ (w s) * η ≠ 0 := one_add_conj_mul_ne_zero hws hη
    refine (hnum_d.div hden_d hden_ne).congr_deriv ?_
    have hdψ_id : Complex.I * (dψ : ℂ) =
        (1 / 2 : ℂ) * (zt * starRingEnd ℂ (w s) - starRingEnd ℂ zt * w s) := by
      have hsub := Complex.sub_conj (zt * starRingEnd ℂ (w s))
      have hc : starRingEnd ℂ (zt * starRingEnd ℂ (w s)) = starRingEnd ℂ zt * w s := by simp
      rw [hc] at hsub
      have h2 : (2 : ℂ) * Complex.I * (dψ : ℂ) =
          zt * starRingEnd ℂ (w s) - starRingEnd ℂ zt * w s := by
        push_cast at hsub
        linear_combination -hsub
      linear_combination (1 / 2 : ℂ) * h2
    have hdw_conj : starRingEnd ℂ dw =
        (1 / 2 : ℂ) * ((1 - ‖w s‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ zt := by
      dsimp only [dw]
      rw [map_mul, map_mul, map_div₀, map_one, map_ofNat, Complex.conj_ofReal]
    have hw_norm : w s * starRingEnd ℂ (w s) = ((‖w s‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hZ_eq : Z s = u * zt := by
      dsimp [zt]; linear_combination -Z s * huuinv
    have hZ_conj : starRingEnd ℂ (Z s) = uinv * starRingEnd ℂ zt := by
      have hu_conj : starRingEnd ℂ u = uinv := by
        dsimp [u, uinv]; rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal]
      rw [hZ_eq, map_mul, hu_conj]
    set D : ℂ := 1 + starRingEnd ℂ (w s) * η
    change ((u * (Complex.I * (dψ : ℂ)) * (η + w s) + u * dw) * D -
        u * (η + w s) * (starRingEnd ℂ dw * η)) / D ^ 2 =
      (1 / 2 : ℂ) * (Z s - starRingEnd ℂ (Z s) * (u * (η + w s) / D) ^ 2)
    rw [div_eq_iff (pow_ne_zero 2 hden_ne), hZ_conj, hZ_eq]
    have hpow : (u * (η + w s) / D) ^ 2 * D ^ 2 = (u * (η + w s)) ^ 2 := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hden_ne)]
    have hrhs : (1 / 2 : ℂ) * (u * zt - uinv * starRingEnd ℂ zt * (u * (η + w s) / D) ^ 2) *
        D ^ 2 =
        (1 / 2 : ℂ) * u * zt * D ^ 2 -
          (1 / 2 : ℂ) * (u * uinv) * u * starRingEnd ℂ zt * (η + w s) ^ 2 := by
      linear_combination -(1 / 2 : ℂ) * uinv * starRingEnd ℂ zt * hpow
    rw [hrhs, hdψ_id, hdw_conj, huuinv]
    dsimp only [dw, D]
    push_cast at hw_norm ⊢
    linear_combination (1 / 2 : ℂ) * u * zt * (1 + starRingEnd ℂ (w s) * η) * hw_norm -
      (1 / 2 : ℂ) * u * starRingEnd ℂ zt * (η + w s) * η * hw_norm
  have hinit' : f 0 = g 0 := by
    simpa [f, g, θ, w, ψ, x, Flow.map_zero_apply] using hinit
  exact congrFun (ODE_solution_unique_univ hv_lip hf_sol hg_sol hinit') t

end MobiusFlow

end Papers.arxiv_2608_24453
