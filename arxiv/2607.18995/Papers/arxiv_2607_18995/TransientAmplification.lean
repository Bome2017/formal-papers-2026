module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Regenauer-Lieb, Francois Nicot, Amir
   Saker, "Topological Foundations of Multi-Field Instabilities in Continua: Part 1: Foundations
   Part 2:Analytical Formulation for 1-D Spin Chains Part 3: Numerical Upscaling",
   arXiv:2607.18995 (v1), https://arxiv.org/abs/2607.18995. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2607_18995.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Pauli Exchange Commutator and Two-Mode Transient Amplification

Non-normal Pauli commutator geometry, spectral stability, exact closed-form two-mode transient
excursions, and the $\mathcal{G}_{\mathrm{inv}} = 1$ crossover threshold for the effective
$2 \times 2$ operator $\mathsf{A}_{\mathrm{eff}}$ in Part 1 of `arXiv:2607.18995v1`, proved under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2607.18995».commutator_effOp2D`,
  `Papers.«arxiv-2607.18995».frobenius_norm_commutator_effOp2D`,
  `Papers.«arxiv-2607.18995».commutator_effOp2D_eq_zero_iff`
* `Papers.«arxiv-2607.18995».charpoly_neg_effOp2D_complex_and_roots`,
  `Papers.«arxiv-2607.18995».tendsto_zero_of_effOp2D_flow`,
  `Papers.«arxiv-2607.18995».transientTraj`, `Papers.«arxiv-2607.18995».transientPeakTime`,
  `Papers.«arxiv-2607.18995».hasDerivAt_transientTraj`,
  `Papers.«arxiv-2607.18995».isGreatest_abs_transientTraj_zero`,
  `Papers.«arxiv-2607.18995».transientPeakGeneral_isotropic`,
  `Papers.«arxiv-2607.18995».strictMonoOn_transientPeakIso`,
  `Papers.«arxiv-2607.18995».continuousOn_transientPeakIso`,
  `Papers.«arxiv-2607.18995».tendsto_transientPeakIso_atTop`,
  `Papers.«arxiv-2607.18995».transientPeakIso_crossover`

## Source correspondence

* `Paper1_Foundations.tex` (`arXiv:2607.18995v1`, §5.2): `\label{thm:transient_amplification}`,
  `\label{eq:2D_reduced}`, `\label{eq:M_isotropic}`, `\label{prop:activation}`.
* `Paper1_Foundations_Supplement.tex` (`arXiv:2607.18995v1`, §S5--S6): `\label{app:pauli}`,
  `\label{eq:commutator}`, `\label{thm:transient_amplification_supp}`, `\label{eq:M_general}`,
  `\label{eq:M_isotropic_supp}`, `\label{eq:exact_solution}`, `\label{cor:activation_threshold}`,
  `\label{rem:activation_terminology}`.
-/

public section

namespace Papers.arxiv_2607_18995
open Matrix Filter Set

/-! ### 1. Pauli Exchange Commutator and Non-Normality Geometry -/

/-- Structural symmetry of $[\mathsf{A}, \mathsf{A}^T]$ for every real square matrix. -/
theorem isSymm_mul_transpose_sub_transpose_mul {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    (A * Aᵀ - Aᵀ * A).IsSymm := by
  rw [Matrix.IsSymm, transpose_sub, transpose_mul, transpose_transpose, transpose_mul,
    transpose_transpose]

/-- Symmetry of the $2 \times 2$ Pauli exchange matrix $\sigma_x$. -/
theorem isSymm_pauliX2 : pauliX2.IsSymm := by
  rw [pauliX2_def]; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Coordinate-swapping action $\sigma_x (x_1, x_2)^T = (x_2, x_1)^T$ of `pauliX2`. -/
@[simp] theorem pauliX2_mulVec (x₁ x₂ : ℝ) : pauliX2 *ᵥ ![x₁, x₂] = ![x₂, x₁] := by
  rw [pauliX2_def]; ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]

/-- Non-normality commutator $[\mathsf{A}_{\mathrm{eff}}, \mathsf{A}_{\mathrm{eff}}^T] =
2\omega(d_{\max} - d_{\min}) \sigma_x$. -/
theorem commutator_effOp2D (dMin dMax ω : ℝ) :
    effOp2D dMin dMax ω * (effOp2D dMin dMax ω)ᵀ -
      (effOp2D dMin dMax ω)ᵀ * effOp2D dMin dMax ω = (2 * ω * (dMax - dMin)) • pauliX2 := by
  rw [effOp2D_def, pauliX2_def]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  all_goals simp [Function.swap, vecHead, vecTail]
  all_goals ring

/-- Normality criterion: $[\mathsf{A}_{\mathrm{eff}}, \mathsf{A}_{\mathrm{eff}}^T] = 0$ if and only
if $\omega = 0$ or $d_{\min} = d_{\max}$. -/
theorem commutator_effOp2D_eq_zero_iff (dMin dMax ω : ℝ) :
    effOp2D dMin dMax ω * (effOp2D dMin dMax ω)ᵀ -
      (effOp2D dMin dMax ω)ᵀ * effOp2D dMin dMax ω = 0 ↔ ω = 0 ∨ dMin = dMax := by
  rw [commutator_effOp2D, pauliX2_def]
  refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> simp⟩
  have h01 : 2 * ω * (dMax - dMin) * 1 = 0 := congr_fun (congr_fun h 0) 1
  rw [mul_one] at h01
  rcases mul_eq_zero.mp h01 with h2ω | hd
  · exact Or.inl ((mul_eq_zero.mp h2ω).resolve_left two_ne_zero)
  · exact Or.inr (sub_eq_zero.mp hd).symm

section PauliFrobenius
open scoped Matrix.Norms.Frobenius

/-- Exact Frobenius norm and squared Frobenius norm of $[\mathsf{A}_{\mathrm{eff}},
\mathsf{A}_{\mathrm{eff}}^T]$. -/
theorem frobenius_norm_commutator_effOp2D (dMin dMax ω : ℝ) :
    ‖effOp2D dMin dMax ω * (effOp2D dMin dMax ω)ᵀ -
        (effOp2D dMin dMax ω)ᵀ * effOp2D dMin dMax ω‖ =
      2 * Real.sqrt 2 * |ω * (dMax - dMin)| ∧
      ‖effOp2D dMin dMax ω * (effOp2D dMin dMax ω)ᵀ -
          (effOp2D dMin dMax ω)ᵀ * effOp2D dMin dMax ω‖ ^ 2 =
        8 * ω ^ 2 * (dMax - dMin) ^ 2 := by
  have hpauli : ‖pauliX2‖ = Real.sqrt 2 := by
    rw [frobenius_norm_def, pauliX2_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [of_apply, Fin.isValue, cons_val_zero, cons_val_one, norm_zero, norm_one]
    rw [← Real.sqrt_eq_rpow]; norm_num
  have hnorm : ‖effOp2D dMin dMax ω * (effOp2D dMin dMax ω)ᵀ -
      (effOp2D dMin dMax ω)ᵀ * effOp2D dMin dMax ω‖ = 2 * Real.sqrt 2 * |ω * (dMax - dMin)| := by
    rw [commutator_effOp2D, norm_smul, hpauli, Real.norm_eq_abs,
      show (2 * ω * (dMax - dMin) : ℝ) = 2 * (ω * (dMax - dMin)) by ring, abs_mul,
      abs_of_pos two_pos]; ring
  refine ⟨hnorm, ?_⟩
  rw [hnorm, show (2 * Real.sqrt 2 * |ω * (dMax - dMin)|) ^ 2 =
    4 * Real.sqrt 2 ^ 2 * |ω * (dMax - dMin)| ^ 2 by ring,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq_abs]; ring
end PauliFrobenius

/-! ### 2. Null-Mode Transient Amplification and Crossover Threshold -/

/-- Strict positivity and square identities of `reducedFreq` in the underdamped regime. -/
theorem reducedFreq_pos_and_sq {dMin dMax ω : ℝ} (hunder : (2⁻¹ : ℝ) * |dMax - dMin| < ω) :
    0 < reducedFreq dMin dMax ω ∧ reducedFreq dMin dMax ω ^ 2 = ω ^ 2 - (dMax - dMin) ^ 2 / 4 ∧
      (dMin + dMax) ^ 2 + 4 * reducedFreq dMin dMax ω ^ 2 = 4 * (dMin * dMax + ω ^ 2) := by
  have hω_pos : 0 < ω := lt_of_le_of_lt (by positivity) hunder
  have hsq_lt : (dMax - dMin) ^ 2 < (2 * ω) ^ 2 :=
    sq_lt_sq.mpr (by rw [abs_of_pos (by positivity : 0 < 2 * ω)]; linarith)
  have hrad : 0 < ω ^ 2 - (dMax - dMin) ^ 2 / 4 := by linarith
  rw [reducedFreq_def]; have hsq := Real.sq_sqrt hrad.le
  exact ⟨Real.sqrt_pos.mpr hrad, hsq, by rw [hsq]; ring⟩

/-- Trace and determinant of $\mathsf{A}_{\mathrm{eff}}$. -/
theorem trace_and_det_effOp2D (dMin dMax ω : ℝ) :
    (effOp2D dMin dMax ω).trace = dMin + dMax ∧
      (effOp2D dMin dMax ω).det = dMin * dMax + ω ^ 2 := by
  rw [effOp2D_def, trace_fin_two, det_fin_two]; simp; ring

/-- Spectral stability of $-\mathsf{A}_{\mathrm{eff}}$: positive trace and determinant of
$\mathsf{A}_{\mathrm{eff}}$, complex characteristic polynomial, conjugate roots
$-(d_{\min} + d_{\max})/2 \pm i\Omega$, and negative real part $-(d_{\min} + d_{\max})/2 < 0$. -/
theorem charpoly_neg_effOp2D_complex_and_roots {dMin dMax ω : ℝ} (hdMin : 0 < dMin)
    (hdMax : 0 < dMax) (hunder : (2⁻¹ : ℝ) * |dMax - dMin| < ω) :
    0 < (effOp2D dMin dMax ω).trace ∧ 0 < (effOp2D dMin dMax ω).det ∧
      ((-effOp2D dMin dMax ω).map (algebraMap ℝ ℂ)).charpoly =
        Polynomial.X ^ 2 + Polynomial.C ((dMin + dMax : ℝ) : ℂ) * Polynomial.X +
          Polynomial.C ((dMin * dMax + ω ^ 2 : ℝ) : ℂ) ∧
      ∀ μ : ℂ, ((-effOp2D dMin dMax ω).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ ↔
        (μ = ((-(dMin + dMax) / 2 : ℝ) : ℂ) + Complex.I * (reducedFreq dMin dMax ω : ℂ) ∨
          μ = ((-(dMin + dMax) / 2 : ℝ) : ℂ) - Complex.I * (reducedFreq dMin dMax ω : ℂ)) ∧
          μ.re = -(dMin + dMax) / 2 ∧ μ.re < 0 := by
  obtain ⟨htr_eq, hdet_eq⟩ := trace_and_det_effOp2D dMin dMax ω
  obtain ⟨_, _, hsum_sq⟩ := reducedFreq_pos_and_sq hunder
  have hcpR : (-effOp2D dMin dMax ω).charpoly =
      Polynomial.X ^ 2 + Polynomial.C (dMin + dMax) * Polynomial.X +
        Polynomial.C (dMin * dMax + ω ^ 2) := by
    rw [Matrix.charpoly_fin_two, trace_neg, htr_eq, map_neg, neg_mul, sub_neg_eq_add, det_neg,
      Fintype.card_fin, Even.neg_one_pow ⟨1, rfl⟩, one_mul, hdet_eq]
  let Ac : Matrix (Fin 2) (Fin 2) ℂ := (-effOp2D dMin dMax ω).map (algebraMap ℝ ℂ)
  have hcp : Ac.charpoly =
      Polynomial.X ^ 2 + Polynomial.C ((dMin + dMax : ℝ) : ℂ) * Polynomial.X +
        Polynomial.C ((dMin * dMax + ω ^ 2 : ℝ) : ℂ) := by
    rw [charpoly_map, hcpR]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, Complex.coe_algebraMap]
  refine ⟨by linarith, by nlinarith, hcp, fun μ ↦ ?_⟩
  let r : ℂ := ((-(dMin + dMax) / 2 : ℝ) : ℂ)
  let q : ℂ := (reducedFreq dMin dMax ω : ℂ)
  have hfac : μ ^ 2 + ((dMin + dMax : ℝ) : ℂ) * μ + ((dMin * dMax + ω ^ 2 : ℝ) : ℂ) =
      (μ - (r + Complex.I * q)) * (μ - (r - Complex.I * q)) := by
    have hq_sq : ((dMin : ℂ) + dMax) ^ 2 + 4 * q ^ 2 = 4 * ((dMin : ℂ) * dMax + ω ^ 2) := by
      simpa [q] using congr_arg (algebraMap ℝ ℂ) hsum_sq
    calc μ ^ 2 + ((dMin + dMax : ℝ) : ℂ) * μ + ((dMin * dMax + ω ^ 2 : ℝ) : ℂ)
        = (μ - r) ^ 2 - Complex.I ^ 2 * q ^ 2 := by
          rw [Complex.I_sq, show r = -((dMin : ℂ) + dMax) / 2 by simp [r]]
          push_cast; linear_combination (1 / 4 : ℂ) * hq_sq.symm
      _ = (μ - (r + Complex.I * q)) * (μ - (r - Complex.I * q)) := by ring
  have hroot : Ac.charpoly.IsRoot μ ↔ μ = r + Complex.I * q ∨ μ = r - Complex.I * q := by
    rw [Polynomial.IsRoot.def, hcp]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, hfac, mul_eq_zero, sub_eq_zero]
  rw [hroot]; refine ⟨fun h ↦ ⟨h, ?_⟩, fun h ↦ h.1⟩
  rcases h with rfl | rfl <;> (simp [r, q]; linarith)

/-- Global exponential decay of every trajectory of $\dot{\mathbf{x}} = -\mathsf{A}_{\mathrm{eff}}
\mathbf{x}$ for $d_{\min}, d_{\max} > 0$. -/
theorem tendsto_zero_of_effOp2D_flow {dMin dMax ω : ℝ} (hdMin : 0 < dMin) (hdMax : 0 < dMax)
    {x : ℝ → Fin 2 → ℝ} (hx : ∀ t, HasDerivAt x (-(effOp2D dMin dMax ω *ᵥ x t)) t) :
    Tendsto x atTop (nhds 0) ∧ ∀ t ≥ 0, dotProduct (x t) (x t) ≤
      dotProduct (x 0) (x 0) * Real.exp (-(2 * min dMin dMax) * t) := by
  let c := min dMin dMax
  have hc : 0 < c := lt_min hdMin hdMax
  let V : ℝ → ℝ := fun t ↦ x t 0 ^ 2 + x t 1 ^ 2
  have hV_eq (t : ℝ) : dotProduct (x t) (x t) = V t := by
    simp [V, dotProduct, Fin.sum_univ_two, sq]
  let g : ℝ → ℝ := fun t ↦ Real.exp (2 * c * t) * V t
  have hg_deriv (t : ℝ) : HasDerivAt g (Real.exp (2 * c * t) *
      (2 * ((c - dMin) * x t 0 ^ 2 + (c - dMax) * x t 1 ^ 2))) t := by
    have hx0 := hasDerivAt_pi.mp (hx t) 0
    have hx1 := hasDerivAt_pi.mp (hx t) 1
    rw [show (-(effOp2D dMin dMax ω *ᵥ x t)) 0 = -dMin * x t 0 - ω * x t 1 by
      rw [effOp2D_def]; simp [dotProduct, Fin.sum_univ_two]; ring] at hx0
    rw [show (-(effOp2D dMin dMax ω *ᵥ x t)) 1 = ω * x t 0 - dMax * x t 1 by
      rw [effOp2D_def]; simp [dotProduct, Fin.sum_univ_two]; ring] at hx1
    have hexp : HasDerivAt (fun s ↦ Real.exp (2 * c * s)) (Real.exp (2 * c * t) * (2 * c)) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * c)).exp
    have hg0 : HasDerivAt g _ t := hexp.mul ((hx0.pow 2).add (hx1.pow 2))
    have heq : Real.exp (2 * c * t) * (2 * c) * V t +
        Real.exp (2 * c * t) * ((2 : ℕ) * x t 0 ^ (2 - 1) * (-dMin * x t 0 - ω * x t 1) +
          (2 : ℕ) * x t 1 ^ (2 - 1) * (ω * x t 0 - dMax * x t 1)) =
        Real.exp (2 * c * t) * (2 * ((c - dMin) * x t 0 ^ 2 + (c - dMax) * x t 1 ^ 2)) := by
      dsimp only [V]; push_cast; ring
    exact heq ▸ hg0
  have hg_anti : Antitone g :=
    antitone_of_deriv_nonpos (fun t ↦ (hg_deriv t).differentiableAt) fun t ↦ by
      rw [(hg_deriv t).deriv]
      have hq : (c - dMin) * x t 0 ^ 2 + (c - dMax) * x t 1 ^ 2 ≤ 0 :=
        add_nonpos (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (min_le_left _ _)) (sq_nonneg _))
          (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (min_le_right _ _)) (sq_nonneg _))
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hbound (t : ℝ) (ht : 0 ≤ t) : V t ≤ V 0 * Real.exp (-(2 * c) * t) := by
    have hle : g t ≤ g 0 := hg_anti ht
    simp only [g, mul_zero, Real.exp_zero, one_mul] at hle
    calc V t = Real.exp (-(2 * c) * t) * (Real.exp (2 * c * t) * V t) := by
          rw [← mul_assoc, ← Real.exp_add]; ring_nf; rw [Real.exp_zero, one_mul]
      _ ≤ V 0 * Real.exp (-(2 * c) * t) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
  refine ⟨tendsto_pi_nhds.mpr fun i ↦ ?_, fun t ht ↦ by simpa only [hV_eq] using hbound t ht⟩
  have hexp0 : Tendsto (fun t ↦ Real.exp (-(2 * c) * t)) atTop (nhds 0) :=
    (tendsto_inv_atTop_zero.comp (Real.tendsto_exp_atTop.comp
      (Tendsto.const_mul_atTop (by positivity : 0 < 2 * c) tendsto_id))).congr fun t ↦ by
        simp [Function.comp, Real.exp_neg, neg_mul]
  have hlim0 : Tendsto (fun t ↦ Real.sqrt (V 0 * Real.exp (-(2 * c) * t))) atTop (nhds 0) :=
    (by simpa using Real.continuous_sqrt.tendsto 0 : Tendsto Real.sqrt (nhds 0) (nhds 0)).comp
      (by simpa using hexp0.const_mul (V 0))
  refine squeeze_zero_norm' ?_ hlim0
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  have hcomp : x t i ^ 2 ≤ V t := by
    fin_cases i <;>
      [exact le_add_of_nonneg_right (sq_nonneg _); exact le_add_of_nonneg_left (sq_nonneg _)]
  exact Real.sqrt_le_sqrt (hcomp.trans (hbound t ht))

/-- Exact closed-form trajectory $\mathbf{x}(t) = (x_1(t), x_2(t))^T$ of $\dot{\mathbf{x}} =
-\mathsf{A}_{\mathrm{eff}} \mathbf{x}$ starting from $\mathbf{x}(0) = (0, 1)^T$. -/
noncomputable def transientTraj (dMin dMax ω t : ℝ) : Fin 2 → ℝ :=
  let Ω := reducedFreq dMin dMax ω
  ![-(ω / Ω) * Real.exp (-(dMin + dMax) * t / 2) * Real.sin (Ω * t),
    Real.exp (-(dMin + dMax) * t / 2) *
      (Real.cos (Ω * t) - (dMax - dMin) / (2 * Ω) * Real.sin (Ω * t))]

theorem transientTraj_def (dMin dMax ω t : ℝ) :
    transientTraj dMin dMax ω t =
      ![-(ω / reducedFreq dMin dMax ω) * Real.exp (-(dMin + dMax) * t / 2) *
          Real.sin (reducedFreq dMin dMax ω * t),
        Real.exp (-(dMin + dMax) * t / 2) *
          (Real.cos (reducedFreq dMin dMax ω * t) -
            (dMax - dMin) / (2 * reducedFreq dMin dMax ω) *
              Real.sin (reducedFreq dMin dMax ω * t))] := by rfl

@[simp] theorem transientTraj_apply_zero (dMin dMax ω t : ℝ) :
    transientTraj dMin dMax ω t 0 =
      -(ω / reducedFreq dMin dMax ω) * Real.exp (-(dMin + dMax) * t / 2) *
        Real.sin (reducedFreq dMin dMax ω * t) := by rfl

@[simp] theorem transientTraj_apply_one (dMin dMax ω t : ℝ) :
    transientTraj dMin dMax ω t 1 =
      Real.exp (-(dMin + dMax) * t / 2) *
        (Real.cos (reducedFreq dMin dMax ω * t) -
          (dMax - dMin) / (2 * reducedFreq dMin dMax ω) *
            Real.sin (reducedFreq dMin dMax ω * t)) := by rfl

@[simp] theorem transientTraj_zero (dMin dMax ω : ℝ) : transientTraj dMin dMax ω 0 = ![0, 1] := by
  ext i; fin_cases i <;> simp

/-- Time $t^* = \arctan(2\Omega / (d_{\min} + d_{\max})) / \Omega$ attaining the global null-mode
peak on $[0, \infty)$. -/
noncomputable def transientPeakTime (dMin dMax ω : ℝ) : ℝ :=
  Real.arctan (2 * reducedFreq dMin dMax ω / (dMin + dMax)) / reducedFreq dMin dMax ω

theorem transientPeakTime_def (dMin dMax ω : ℝ) :
    transientPeakTime dMin dMax ω =
      Real.arctan (2 * reducedFreq dMin dMax ω / (dMin + dMax)) /
        reducedFreq dMin dMax ω := by rfl

@[simp] theorem mul_transientPeakTime {dMin dMax ω : ℝ} (hunder : (2⁻¹ : ℝ) * |dMax - dMin| < ω) :
    reducedFreq dMin dMax ω * transientPeakTime dMin dMax ω =
      Real.arctan (2 * reducedFreq dMin dMax ω / (dMin + dMax)) := by
  rw [transientPeakTime_def, mul_div_cancel₀ _ (reducedFreq_pos_and_sq hunder).1.ne']

/-- Exact ODE satisfaction, initial slope $\dot{x}_1(0) = -\omega$, asymptotic decay, and
uniqueness of `transientTraj`. -/
theorem hasDerivAt_transientTraj {dMin dMax ω : ℝ} (hdMin : 0 < dMin) (hdMax : 0 < dMax)
    (hunder : (2⁻¹ : ℝ) * |dMax - dMin| < ω) :
    (∀ t, HasDerivAt (transientTraj dMin dMax ω)
        (-(effOp2D dMin dMax ω *ᵥ transientTraj dMin dMax ω t)) t) ∧
      HasDerivAt (fun t ↦ transientTraj dMin dMax ω t 0) (-ω) 0 ∧
      Tendsto (transientTraj dMin dMax ω) atTop (nhds 0) ∧
      ∀ y : ℝ → Fin 2 → ℝ, y 0 = ![0, 1] →
        (∀ t, HasDerivAt y (-(effOp2D dMin dMax ω *ᵥ y t)) t) →
        ∀ t ≥ 0, y t = transientTraj dMin dMax ω t := by
  obtain ⟨hΩ_pos, hΩ_sq, _⟩ := reducedFreq_pos_and_sq hunder
  let Ω := reducedFreq dMin dMax ω
  have hΩ_ne : Ω ≠ 0 := hΩ_pos.ne'
  have hderiv (t : ℝ) : HasDerivAt (transientTraj dMin dMax ω)
      (-(effOp2D dMin dMax ω *ᵥ transientTraj dMin dMax ω t)) t := by
    rw [hasDerivAt_pi]; intro i
    let γ := -(dMin + dMax) / 2
    have hexp : HasDerivAt (fun s ↦ Real.exp (-(dMin + dMax) * s / 2))
        (Real.exp (-(dMin + dMax) * t / 2) * γ) t :=
      ((by dsimp only [γ]; ring : -(dMin + dMax) * 1 / 2 = γ) ▸
        (((hasDerivAt_id t).const_mul (-(dMin + dMax))).div_const 2)).exp
    have hlinΩ : HasDerivAt (fun s ↦ Ω * s) Ω t := by simpa using (hasDerivAt_id t).const_mul Ω
    fin_cases i
    · have h0 : HasDerivAt (fun s ↦ transientTraj dMin dMax ω s 0) _ t :=
        (hexp.const_mul (-(ω / Ω))).mul hlinΩ.sin
      have heq0 : -(ω / Ω) * (Real.exp (-(dMin + dMax) * t / 2) * γ) * Real.sin (Ω * t) +
          -(ω / Ω) * Real.exp (-(dMin + dMax) * t / 2) * (Real.cos (Ω * t) * Ω) =
          (-(effOp2D dMin dMax ω *ᵥ transientTraj dMin dMax ω t)) 0 := by
        rw [effOp2D_def]
        simp only [Pi.neg_apply, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, of_apply,
          cons_val_zero, cons_val_one, transientTraj_apply_zero, transientTraj_apply_one, γ, Ω]
        field_simp [hΩ_ne]; ring
      exact heq0 ▸ h0
    · have h1 : HasDerivAt (fun s ↦ transientTraj dMin dMax ω s 1) _ t :=
        hexp.mul (hlinΩ.cos.sub (hlinΩ.sin.const_mul ((dMax - dMin) / (2 * Ω))))
      have heq1 : Real.exp (-(dMin + dMax) * t / 2) * γ *
          (Real.cos (Ω * t) - (dMax - dMin) / (2 * Ω) * Real.sin (Ω * t)) +
          Real.exp (-(dMin + dMax) * t / 2) *
            (-Real.sin (Ω * t) * Ω - (dMax - dMin) / (2 * Ω) * (Real.cos (Ω * t) * Ω)) =
          (-(effOp2D dMin dMax ω *ᵥ transientTraj dMin dMax ω t)) 1 := by
        rw [effOp2D_def]
        simp only [Pi.neg_apply, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, of_apply,
          cons_val_zero, cons_val_one, transientTraj_apply_zero, transientTraj_apply_one, γ, Ω]
        field_simp [hΩ_pos.ne']
        linear_combination -4 * Real.sin (t * reducedFreq dMin dMax ω) * hΩ_sq
      exact heq1 ▸ h1
  have hslope : HasDerivAt (fun t ↦ transientTraj dMin dMax ω t 0) (-ω) 0 :=
    (show (-(effOp2D dMin dMax ω *ᵥ transientTraj dMin dMax ω 0)) 0 = -ω by
      rw [transientTraj_zero, effOp2D_def]; simp) ▸ hasDerivAt_pi.mp (hderiv 0) 0
  refine ⟨hderiv, hslope, (tendsto_zero_of_effOp2D_flow hdMin hdMax hderiv).1,
    fun y hy0 hyd t ht ↦ ?_⟩
  let δ : ℝ → Fin 2 → ℝ := fun s ↦ y s - transientTraj dMin dMax ω s
  have hδd (s : ℝ) : HasDerivAt δ (-(effOp2D dMin dMax ω *ᵥ δ s)) s :=
    (show -(effOp2D dMin dMax ω *ᵥ y s) - -(effOp2D dMin dMax ω *ᵥ transientTraj dMin dMax ω s) =
      -(effOp2D dMin dMax ω *ᵥ δ s) by dsimp only [δ]; rw [mulVec_sub]; abel) ▸
      ((hyd s).sub (hderiv s))
  have hbd := (tendsto_zero_of_effOp2D_flow hdMin hdMax hδd).2 t ht
  rw [show δ 0 = 0 by simp [δ, hy0], dotProduct_zero, zero_mul] at hbd
  have hsq0 : δ t 0 ^ 2 + δ t 1 ^ 2 ≤ 0 := by simpa [dotProduct, Fin.sum_univ_two, sq] using hbd
  ext i
  have hi : δ t i = 0 := by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
      nlinarith [sq_nonneg (δ t 0), sq_nonneg (δ t 1)]
  exact sub_eq_zero.mp hi

private theorem damped_abs_sin_le_peak {k φ : ℝ} (hk : 0 < k) (hφ0 : 0 < φ)
    (hφpi : φ < Real.pi / 2) (hcrit : Real.cos φ = k * Real.sin φ) {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-k * u) * |Real.sin u| ≤ Real.exp (-k * φ) * Real.sin φ := by
  have hsinφ : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith [Real.pi_pos])
  let g : ℝ → ℝ := fun v ↦ Real.exp (-k * v) * Real.sin v
  have hg_deriv (v : ℝ) :
      HasDerivAt g (Real.exp (-k * v) * Real.sin (φ - v) / Real.sin φ) v := by
    have hlin : HasDerivAt (fun s ↦ -k * s) (-k) v := by
      simpa using (hasDerivAt_id v).const_mul (-k)
    have hp : HasDerivAt g _ v := hlin.exp.mul (Real.hasDerivAt_sin v)
    have hk_eq : k = Real.cos φ / Real.sin φ := by rw [hcrit, mul_div_cancel_right₀ _ hsinφ.ne']
    exact (show Real.exp (-k * v) * -k * Real.sin v + Real.exp (-k * v) * Real.cos v =
      Real.exp (-k * v) * Real.sin (φ - v) / Real.sin φ by
      rw [Real.sin_sub, hk_eq]; have := hsinφ.ne'; field_simp; ring) ▸ hp
  have hg_Icc (v : ℝ) (hv0 : 0 ≤ v) (hvpi : v ≤ Real.pi) : g v ≤ g φ := by
    rcases le_total v φ with hvφ | hφv
    · refine monotoneOn_of_deriv_nonneg (convex_Icc 0 φ)
        (fun x _ ↦ (hg_deriv x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hg_deriv x).differentiableAt.differentiableWithinAt) (fun x hx ↦ ?_)
        ⟨hv0, hvφ⟩ ⟨hφ0.le, le_rfl⟩ hvφ
      rw [interior_Icc] at hx; rw [(hg_deriv x).deriv]
      exact div_nonneg (mul_nonneg (Real.exp_pos _).le
        (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.2]) (by linarith [hx.1, Real.pi_pos])))
        hsinφ.le
    · refine antitoneOn_of_deriv_nonpos (convex_Icc φ Real.pi)
        (fun x _ ↦ (hg_deriv x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hg_deriv x).differentiableAt.differentiableWithinAt) (fun x hx ↦ ?_)
        ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hφv, hvpi⟩ hφv
      rw [interior_Icc] at hx; rw [(hg_deriv x).deriv]
      have hsin_nonpos : Real.sin (φ - x) ≤ 0 := by
        rw [show φ - x = -(x - φ) by ring, Real.sin_neg]
        exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1])
          (by linarith [hx.2]))
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hsin_nonpos) hsinφ.le
  let n : ℕ := ⌊u / Real.pi⌋₊
  let v : ℝ := u - n * Real.pi
  have hv0 : 0 ≤ v := by
    have := (le_div_iff₀ Real.pi_pos).mp (Nat.floor_le (div_nonneg hu Real.pi_pos.le)); linarith
  have hvpi : v ≤ Real.pi := by
    have := (div_lt_iff₀ Real.pi_pos).mp (Nat.lt_floor_add_one (u / Real.pi)); linarith
  have hsin_eq : |Real.sin u| = Real.sin v := by
    rw [show u = v + n * Real.pi by simp [v], Real.sin_add_nat_mul_pi, abs_mul, abs_pow, abs_neg,
      abs_one, one_pow, one_mul, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hv0 hvpi)]
  have hexp_le : Real.exp (-k * u) ≤ Real.exp (-k * v) := Real.exp_le_exp.mpr (by
    have : 0 ≤ (n : ℝ) * Real.pi := by positivity
    dsimp only [v]; nlinarith)
  calc Real.exp (-k * u) * |Real.sin u|
      ≤ Real.exp (-k * v) * Real.sin v := by
        rw [hsin_eq]; exact mul_le_mul_of_nonneg_right hexp_le
          (Real.sin_nonneg_of_nonneg_of_le_pi hv0 hvpi)
    _ ≤ Real.exp (-k * φ) * Real.sin φ := hg_Icc v hv0 hvpi

/-- Global transient excursion peak on $[0, \infty)$: $t^* > 0$, $|x_1(t^*)|$ equals
`transientPeakGeneral dMin dMax ω`, and $|x_1(t)|$ is bounded above by this peak for all $t \ge 0$.
-/
theorem isGreatest_abs_transientTraj_zero {dMin dMax ω : ℝ} (hdMin : 0 < dMin)
    (hdMax : 0 < dMax) (hunder : (2⁻¹ : ℝ) * |dMax - dMin| < ω) :
    0 < transientPeakTime dMin dMax ω ∧
      |transientTraj dMin dMax ω (transientPeakTime dMin dMax ω) 0| =
        transientPeakGeneral dMin dMax ω ∧
      IsGreatest ((fun t ↦ |transientTraj dMin dMax ω t 0|) '' Ici 0)
        (transientPeakGeneral dMin dMax ω) := by
  have hω : 0 < ω := lt_of_le_of_lt (by positivity) hunder
  obtain ⟨hΩ, _, hsum_sq⟩ := reducedFreq_pos_and_sq hunder
  let Ω := reducedFreq dMin dMax ω
  have hΩ_ne : Ω ≠ 0 := hΩ.ne'
  have hd_sum : 0 < dMin + dMax := by linarith
  let φ := Real.arctan (2 * Ω / (dMin + dMax))
  have hφ0 : 0 < φ := Real.arctan_pos.mpr (by positivity)
  have ht_pos : 0 < transientPeakTime dMin dMax ω := by
    rw [transientPeakTime_def]; exact div_pos hφ0 hΩ
  have hsinφ : Real.sin φ = Ω / Real.sqrt (dMin * dMax + ω ^ 2) := by
    have h1 : 1 + (2 * Ω / (dMin + dMax)) ^ 2 =
        (4 * (dMin * dMax + ω ^ 2)) / (dMin + dMax) ^ 2 := by rw [← hsum_sq]; field_simp; ring
    have hsqrt_denom : Real.sqrt (1 + (2 * Ω / (dMin + dMax)) ^ 2) =
        2 * Real.sqrt (dMin * dMax + ω ^ 2) / (dMin + dMax) := by
      rw [h1, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), Real.sqrt_sq hd_sum.le]
    rw [Real.sin_arctan, hsqrt_denom]; field_simp
  have hcosφ : Real.cos φ = (dMin + dMax) / (2 * Ω) * Real.sin φ := by
    rw [Real.cos_arctan, Real.sin_arctan]
    have : Real.sqrt (1 + (2 * Ω / (dMin + dMax)) ^ 2) ≠ 0 := by positivity
    field_simp [hΩ_ne]
  have hat_peak : |transientTraj dMin dMax ω (transientPeakTime dMin dMax ω) 0| =
      transientPeakGeneral dMin dMax ω := by
    rw [transientTraj_apply_zero, mul_transientPeakTime hunder,
      show -(dMin + dMax) * transientPeakTime dMin dMax ω / 2 =
        -((dMin + dMax) * φ / (2 * Ω)) by rw [transientPeakTime_def]; ring,
      hsinφ, transientPeakGeneral_def,
      show -(ω / Ω) * Real.exp (-((dMin + dMax) * φ / (2 * Ω))) *
        (Ω / Real.sqrt (dMin * dMax + ω ^ 2)) =
        -((ω / Real.sqrt (dMin * dMax + ω ^ 2)) *
          Real.exp (-((dMin + dMax) * φ / (2 * Ω)))) by field_simp [hΩ_ne],
      abs_neg, abs_of_pos (by positivity)]
  refine ⟨ht_pos, hat_peak, ⟨⟨transientPeakTime dMin dMax ω, ht_pos.le, hat_peak⟩, ?_⟩⟩
  rintro _ ⟨t, ht, rfl⟩; dsimp only
  rw [transientTraj_apply_zero, transientPeakGeneral_def]
  let k := (dMin + dMax) / (2 * Ω)
  have hdamp := damped_abs_sin_le_peak (by positivity : 0 < k) hφ0 (Real.arctan_lt_pi_div_two _)
    hcosφ (mul_nonneg hΩ.le ht)
  rw [show -(dMin + dMax) * t / 2 = -k * (Ω * t) by dsimp only [k]; field_simp [hΩ_ne],
    show -((dMin + dMax) * φ / (2 * Ω)) = -k * φ by dsimp only [k]; ring,
    abs_mul, abs_mul, abs_neg, abs_of_pos (div_pos hω hΩ), abs_of_pos (Real.exp_pos _), mul_assoc]
  calc (ω / Ω) * (Real.exp (-k * (Ω * t)) * |Real.sin (Ω * t)|)
      ≤ (ω / Ω) * (Real.exp (-k * φ) * Real.sin φ) :=
        mul_le_mul_of_nonneg_left hdamp (div_pos hω hΩ).le
    _ = (ω / Real.sqrt (dMin * dMax + ω ^ 2)) * Real.exp (-k * φ) := by
        rw [hsinφ]; field_simp [hΩ_ne]

/-- Isotropic reduction: when $d_{\min} = d_{\max} = d > 0$ and $\omega > 0$,
`transientPeakGeneral d d ω` equals `transientPeakIso (ω ^ 2 / d ^ 2)`. -/
theorem transientPeakGeneral_isotropic {d ω : ℝ} (hd : 0 < d) (hω : 0 < ω) :
    transientPeakGeneral d d ω = transientPeakIso (ω ^ 2 / d ^ 2) := by
  rw [transientPeakGeneral_def, transientPeakIso_of_pos (by positivity)]
  have hΩ : reducedFreq d d ω = ω := by
    rw [reducedFreq_def, sub_self]; norm_num; exact Real.sqrt_sq hω.le
  have hsqrtG : Real.sqrt (ω ^ 2 / d ^ 2) = ω / d := by
    rw [Real.sqrt_div (sq_nonneg ω), Real.sqrt_sq hω.le, Real.sqrt_sq hd.le]
  have hpref : ω / Real.sqrt (d * d + ω ^ 2) =
      Real.sqrt ((ω ^ 2 / d ^ 2) / (1 + ω ^ 2 / d ^ 2)) := by
    rw [show (ω ^ 2 / d ^ 2) / (1 + ω ^ 2 / d ^ 2) = ω ^ 2 / (d * d + ω ^ 2) by field_simp,
      Real.sqrt_div (sq_nonneg ω), Real.sqrt_sq hω.le]
  rw [hΩ, hsqrtG, hpref]; congr 2
  rw [show 2 * ω / (d + d) = ω / d by field_simp; ring]; field_simp; ring

private noncomputable def logPeakAux (g : ℝ) : ℝ :=
  Real.log g - Real.log (1 + g ^ 2) / 2 - Real.arctan g / g

private theorem hasDerivAt_logPeakAux {g : ℝ} (hg : 0 < g) :
    HasDerivAt logPeakAux (Real.arctan g / g ^ 2) g := by
  have hg_ne : g ≠ 0 := hg.ne'
  have h1g : 0 < 1 + g ^ 2 := by positivity
  have hd_quad : HasDerivAt (fun x ↦ 1 + x ^ 2) (2 * g) g := by
    simpa using ((hasDerivAt_id g).pow 2).const_add 1
  have hcomb : HasDerivAt logPeakAux _ g :=
    ((Real.hasDerivAt_log hg_ne).sub ((hd_quad.log h1g.ne').div_const 2)).sub
      ((Real.hasDerivAt_arctan g).div (hasDerivAt_id g) hg_ne)
  exact (show g⁻¹ - 2 * g / (1 + g ^ 2) / 2 - (1 / (1 + g ^ 2) * g - Real.arctan g * 1) / g ^ 2 =
    Real.arctan g / g ^ 2 by field_simp; ring) ▸ hcomb

/-- Strict monotonicity of `transientPeakIso` on $[0, \infty)$. -/
theorem strictMonoOn_transientPeakIso : StrictMonoOn transientPeakIso (Ici 0) := by
  have hmono_aux : StrictMonoOn logPeakAux (Ioi 0) :=
    strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun g hg ↦ (hasDerivAt_logPeakAux hg).continuousAt.continuousWithinAt) fun g hg ↦ by
        rw [interior_Ioi] at hg; rw [(hasDerivAt_logPeakAux hg).deriv]
        exact div_pos (Real.arctan_pos.mpr hg) (sq_pos_of_pos hg)
  have heq_exp {G : ℝ} (hG : 0 < G) :
      transientPeakIso G = Real.exp (logPeakAux (Real.sqrt G)) := by
    let g := Real.sqrt G
    have hg : 0 < g := Real.sqrt_pos.mpr hG
    rw [transientPeakIso_of_pos hG]
    have hpref : Real.sqrt (G / (1 + G)) = Real.exp (Real.log g - Real.log (1 + g ^ 2) / 2) := by
      refine (sq_eq_sq₀ (by positivity) (Real.exp_pos _).le).mp ?_
      rw [Real.sq_sqrt (by positivity), sq, ← Real.exp_add,
        show (Real.log g - Real.log (1 + g ^ 2) / 2) + (Real.log g - Real.log (1 + g ^ 2) / 2) =
          (Real.log g + Real.log g) - Real.log (1 + g ^ 2) by ring,
        Real.exp_sub, Real.exp_add, Real.exp_log hg, Real.exp_log (by positivity), ← sq,
        Real.sq_sqrt hG.le]
    change Real.sqrt (G / (1 + G)) * Real.exp (-(Real.arctan g / g)) = Real.exp (logPeakAux g)
    rw [hpref, ← Real.exp_add]; simp [logPeakAux, sub_eq_add_neg, add_assoc]
  intro G₁ hG₁ G₂ _ hlt
  rcases eq_or_lt_of_le (mem_Ici.mp hG₁) with rfl | hG₁_pos
  · rw [transientPeakIso_zero, heq_exp hlt]; exact Real.exp_pos _
  · rw [heq_exp hG₁_pos, heq_exp (lt_trans hG₁_pos hlt)]
    exact Real.exp_strictMono (hmono_aux (Real.sqrt_pos.mpr hG₁_pos)
      (Real.sqrt_pos.mpr (lt_trans hG₁_pos hlt)) (Real.sqrt_lt_sqrt hG₁_pos.le hlt))

/-- Right-hand zero limit and continuity of `transientPeakIso` on $[0, \infty)$. -/
theorem continuousOn_transientPeakIso :
    Tendsto transientPeakIso (nhdsWithin 0 (Ioi 0)) (nhds 0) ∧
      ContinuousOn transientPeakIso (Ici 0) := by
  have hbound (G : ℝ) (hG : 0 ≤ G) : 0 ≤ transientPeakIso G ∧ transientPeakIso G ≤ Real.sqrt G := by
    rcases eq_or_lt_of_le hG with rfl | hG_pos; · simp
    rw [transientPeakIso_of_pos hG_pos]; refine ⟨by positivity, ?_⟩
    have hexp_le : Real.exp (-(Real.arctan (Real.sqrt G) / Real.sqrt G)) ≤ 1 := by
      rw [← Real.exp_zero]; apply Real.exp_le_exp.mpr
      linarith [div_pos (Real.arctan_pos.mpr (Real.sqrt_pos.mpr hG_pos))
        (Real.sqrt_pos.mpr hG_pos)]
    exact (mul_le_mul_of_nonneg_left hexp_le (Real.sqrt_nonneg _)).trans
      (by rw [mul_one]; exact Real.sqrt_le_sqrt (div_le_self hG_pos.le (by linarith)))
  have hlim_ici : Tendsto transientPeakIso (nhdsWithin 0 (Ici 0)) (nhds 0) := by
    have hsqrt0 : Tendsto Real.sqrt (nhdsWithin 0 (Ici 0)) (nhds 0) := by
      have hc := (Real.continuous_sqrt.continuousWithinAt (x := 0) (s := Ici 0)).tendsto
      rwa [Real.sqrt_zero] at hc
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt0 ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with G hG using (hbound G hG).1
    · filter_upwards [self_mem_nhdsWithin] with G hG using (hbound G hG).2
  refine ⟨hlim_ici.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self), fun G hG ↦ ?_⟩
  rcases eq_or_lt_of_le (mem_Ici.mp hG) with rfl | hG_pos
  · simpa [ContinuousWithinAt] using hlim_ici
  · refine ContinuousAt.continuousWithinAt ?_
    have hf_cont : ContinuousAt (fun x ↦
        Real.sqrt (x / (1 + x)) * Real.exp (-(Real.arctan (Real.sqrt x) / Real.sqrt x))) G := by
      have : 1 + G ≠ 0 := by linarith
      have : Real.sqrt G ≠ 0 := (Real.sqrt_pos.mpr hG_pos).ne'
      fun_prop (disch := assumption)
    exact hf_cont.congr (by filter_upwards [Ioi_mem_nhds hG_pos] with x hx
      using (transientPeakIso_of_pos hx).symm)

/-- Strong-coupling asymptotic limit: `transientPeakIso G → 1` as $G \to \infty$. -/
theorem tendsto_transientPeakIso_atTop : Tendsto transientPeakIso atTop (nhds 1) := by
  have hratio : Tendsto (fun G : ℝ ↦ G / (1 + G)) atTop (nhds 1) := by
    have h1 : Tendsto (fun G : ℝ ↦ 1 - (1 + G)⁻¹) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub
        (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop 1 tendsto_id))
    rw [sub_zero] at h1; refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with G hG
    have : 1 + G ≠ 0 := by linarith
    field_simp; ring
  have hsqrt_lim : Tendsto (fun G : ℝ ↦ Real.sqrt (G / (1 + G))) atTop (nhds 1) :=
    (by have hc := Real.continuous_sqrt.tendsto 1; rwa [Real.sqrt_one] at hc :
      Tendsto Real.sqrt (nhds 1) (nhds 1)).comp hratio
  have harctan_lim : Tendsto (fun G : ℝ ↦ Real.arctan (Real.sqrt G) / Real.sqrt G)
      atTop (nhds 0) := by
    have hup : Tendsto (fun G : ℝ ↦ (Real.pi / 2) / Real.sqrt G) atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul (Real.pi / 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with G _
      exact div_nonneg (Real.arctan_nonneg.mpr (Real.sqrt_nonneg G)) (Real.sqrt_nonneg G)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with G _
      exact div_le_div_of_nonneg_right (Real.arctan_lt_pi_div_two _).le (Real.sqrt_nonneg G)
  have hexp_lim :
      Tendsto (fun G : ℝ ↦ Real.exp (-(Real.arctan (Real.sqrt G) / Real.sqrt G)))
        atTop (nhds 1) :=
    (by have hc := Real.continuous_exp.tendsto 0; rwa [Real.exp_zero] at hc :
      Tendsto Real.exp (nhds 0) (nhds 1)).comp (by simpa using harctan_lim.neg)
  refine (by simpa using hsqrt_lim.mul hexp_lim : Tendsto (fun G : ℝ ↦
      Real.sqrt (G / (1 + G)) * Real.exp (-(Real.arctan (Real.sqrt G) / Real.sqrt G)))
      atTop (nhds 1)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with G hG using (transientPeakIso_of_pos hG).symm

/-- Transient-routing crossover at $\mathcal{G}_{\mathrm{inv}} = 1$: threshold value
$M(1) = \frac{1}{\sqrt{2}} e^{-\pi/4}$ and sub-threshold and super-threshold characterizations. -/
theorem transientPeakIso_crossover :
    transientPeakIso 1 = (Real.sqrt 2)⁻¹ * Real.exp (-Real.pi / 4) ∧
      (∀ {G : ℝ}, 0 ≤ G → (G < 1 ↔ transientPeakIso G < transientPeakIso 1)) ∧
      (∀ {G : ℝ}, 1 < G ↔ transientPeakIso 1 < transientPeakIso G) := by
  have hone : transientPeakIso 1 = (Real.sqrt 2)⁻¹ * Real.exp (-Real.pi / 4) := by
    rw [transientPeakIso_of_pos zero_lt_one]; norm_num [Real.sqrt_div, Real.arctan_one]; ring
  refine ⟨hone, fun {G} hG ↦ (strictMonoOn_transientPeakIso.lt_iff_lt hG zero_le_one).symm,
    fun {G} ↦ ?_⟩
  by_cases hG : 0 ≤ G
  · exact (strictMonoOn_transientPeakIso.lt_iff_lt zero_le_one hG).symm
  · have hG0 : transientPeakIso G = 0 := by simp [transientPeakIso_def, (not_le.mp hG).le]
    have h1pos : 0 < transientPeakIso 1 := by rw [hone]; positivity
    exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩

end Papers.arxiv_2607_18995
