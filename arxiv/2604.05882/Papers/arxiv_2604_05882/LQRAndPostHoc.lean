module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Louis Shuo Wang, "Lecture Note for Bounded
   Controls in Continuous-Time and Control of Several Variables", arXiv:2604.05882,
   https://arxiv.org/abs/2604.05882. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2604_05882.Defs

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.ProjIcc
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Finite-Horizon Continuous-Time LQR and Post Hoc Truncation Counterexample

Formalization of finite-horizon continuous-time linear quadratic regulation (§2.5), the
closed-form scalar LQR example (§2.5.4), and the failure of post hoc truncation of an
unconstrained optimum (§1.7) from Louis Shuo Wang's lecture note *Lecture Note for Bounded
Controls in Continuous-Time and Control of Several Variables* (`arXiv:2604.05882`, `ch8.tex`),
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2604_05882.lqrCost`, `Papers.arxiv_2604_05882.lqrGain`,
  `Papers.arxiv_2604_05882.IsRiccatiSolution`: finite-horizon LQR objective, Kalman feedback
  gain, and differential Riccati equation.
- `Papers.arxiv_2604_05882.isSymm_of_isRiccatiSolution`: symmetry preservation of Riccati
  solutions via backward linear adjoint uniqueness
  (`ODE.eqOn_zero_of_backwardAdjoint_terminal_zero`).
- `Papers.arxiv_2604_05882.lqrClosedLoopState`,
  `Papers.arxiv_2604_05882.lqrClosedLoopControl`,
  `Papers.arxiv_2604_05882.lqrClosedLoopAdjoint`:
  existence, uniqueness, adjoint dynamics, and Hamiltonian stationarity of the closed-loop Riccati
  trajectory.
- `Papers.arxiv_2604_05882.lqrCost_eq_completion_of_squares`,
  `Papers.arxiv_2604_05882.lqr_feedback_law`: Riccati completion-of-squares identity and
  Theorem 3 (global optimality and a.e./trajectory uniqueness of the LQR feedback law).
- `Papers.arxiv_2604_05882.scalarLqrRiccati`, `Papers.arxiv_2604_05882.scalarLqrState`,
  `Papers.arxiv_2604_05882.scalarLqrControl`, `Papers.arxiv_2604_05882.scalarLqrCost`:
  explicit scalar LQR solution, optimality, uniqueness, and exact optimal cost.
- `Papers.arxiv_2604_05882.postHocClippedControl_isAdmissible`,
  `Papers.arxiv_2604_05882.postHocClippedControl_not_optimal`:
  explicit §1.7 counterexample showing post hoc clamping `clampInterval (-1) 1 (u_hat t)` is
  admissible yet strictly suboptimal.

## Source correspondence

- `ch8.tex:752-830` (`\label{eq:bolza}`, Theorem `Finite-horizon LQR feedback law`):
  `lqrCost`, `lqrGain`, `IsRiccatiSolution`, `isSymm_of_isRiccatiSolution`, `lqrClosedLoopState`,
  `lqrCost_eq_completion_of_squares`, `lqr_feedback_law`.
- `ch8.tex:831-863` (Scalar Example): `scalarLqrRiccati`, `scalarLqrState`, `scalarLqrControl`,
  `scalarLqrCost`, and optimality/cost theorems.
- `ch8.tex:358-380` (Why post hoc truncation is generally wrong):
  `postHocClippedControl_isAdmissible`, `postHocClippedControl_not_optimal`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Matrix Matrix.Norms.Elementwise Topology

namespace Papers.arxiv_2604_05882

/-! ### Private matrix continuity and linear algebra helpers -/

section PrivateHelpers

private lemma transpose_mulVec_dotProduct {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix n m ℝ) (x : n → ℝ) (y : m → ℝ) : Mᵀ *ᵥ x ⬝ᵥ y = x ⬝ᵥ (M *ᵥ y) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.transpose_transpose]

private lemma dotProduct_mulVec_symm {n : Type*} [Fintype n] {M : Matrix n n ℝ} (hM : M.IsSymm)
    (x y : n → ℝ) : x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq, dotProduct_comm]

private lemma posSemidef_quad_nonneg {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hM : M.PosSemidef) (x : n → ℝ) : 0 ≤ x ⬝ᵥ (M *ᵥ x) := by
  simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg x

private lemma continuousOn_matrix_entry {a b : Type*} {s : Set ℝ}
    {X : ℝ → Matrix a b ℝ} (hX : ContinuousOn X s) (i : a) (j : b) :
    ContinuousOn (fun t ↦ X t i j) s :=
  (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hX)

private lemma continuousOn_matrix_mul {a b c : Type*} [Fintype b] {s : Set ℝ}
    {X : ℝ → Matrix a b ℝ} {Y : ℝ → Matrix b c ℝ}
    (hX : ContinuousOn X s) (hY : ContinuousOn Y s) : ContinuousOn (fun t ↦ X t * Y t) s :=
  continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
    continuousOn_finsetSum Finset.univ fun k _ ↦
      (continuousOn_matrix_entry hX i k).mul (continuousOn_matrix_entry hY k j)

private lemma continuousOn_matrix_transpose {a b : Type*} {s : Set ℝ} {X : ℝ → Matrix a b ℝ}
    (hX : ContinuousOn X s) : ContinuousOn (fun t ↦ (X t)ᵀ) s :=
  continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ continuousOn_matrix_entry hX j i

private lemma continuousOn_matrix_mulVec {a b : Type*} [Fintype b] {s : Set ℝ}
    {M : ℝ → Matrix a b ℝ} {v : ℝ → b → ℝ}
    (hM : ContinuousOn M s) (hv : ContinuousOn v s) : ContinuousOn (fun t ↦ M t *ᵥ v t) s :=
  continuousOn_pi.mpr fun i ↦ continuousOn_finsetSum Finset.univ fun j _ ↦
    (continuousOn_matrix_entry hM i j).mul ((continuous_apply j).comp_continuousOn hv)

private lemma continuousOn_quadForm {a : Type*} [Fintype a] {s : Set ℝ}
    {M : ℝ → Matrix a a ℝ} {v : ℝ → a → ℝ}
    (hM : ContinuousOn M s) (hv : ContinuousOn v s) :
    ContinuousOn (fun t ↦ v t ⬝ᵥ (M t *ᵥ v t)) s :=
  continuousOn_finsetSum Finset.univ fun i _ ↦ ((continuous_apply i).comp_continuousOn hv).mul
    ((continuous_apply i).comp_continuousOn (continuousOn_matrix_mulVec hM hv))

private lemma continuousOn_matrix_det {n : Type*} [Fintype n] [DecidableEq n] {s : Set ℝ}
    {M : ℝ → Matrix n n ℝ} (hM : ContinuousOn M s) : ContinuousOn (fun t ↦ (M t).det) s := by
  simp_rw [Matrix.det_apply']
  exact continuousOn_finsetSum Finset.univ fun σ _ ↦ continuousOn_const.mul
    (continuousOn_finsetProd Finset.univ fun i _ ↦ continuousOn_matrix_entry hM (σ i) i)

private lemma continuousOn_posDef_inv {n : Type*} [Fintype n] [DecidableEq n] {s : Set ℝ}
    {M : ℝ → Matrix n n ℝ} (hM : ContinuousOn M s) (hpos : ∀ t ∈ s, (M t).PosDef) :
    ContinuousOn (fun t ↦ (M t)⁻¹) s := by
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
  have hadj : ContinuousOn (fun t ↦ (M t).adjugate i j) s := by
    simp_rw [Matrix.adjugate_apply]
    refine continuousOn_matrix_det <|
      continuousOn_pi.mpr fun r ↦ continuousOn_pi.mpr fun c ↦ ?_
    by_cases hr : r = j
    · subst hr; simp only [Matrix.updateRow_self]; exact continuousOn_const
    · simp only [Matrix.updateRow_ne hr]; exact continuousOn_matrix_entry hM r c
  rw [show (fun t ↦ (M t)⁻¹ i j) = fun t ↦ ((M t).det)⁻¹ * (M t).adjugate i j from
    funext fun t ↦ by simp [Matrix.inv_def, Ring.inverse_eq_inv']]
  exact ((continuousOn_matrix_det hM).inv₀ fun t ht ↦ (hpos t ht).det_pos.ne').mul hadj

private lemma posDef_mul_inv {m : Type*} [Fintype m] [DecidableEq m]
    {R : Matrix m m ℝ} (hR : R.PosDef) : R * R⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ hR.det_pos.ne'.isUnit

private noncomputable def mulVecToCLM (n : Type*) [Fintype n] :
    Matrix n n ℝ →ₗ[ℝ] ((n → ℝ) →L[ℝ] (n → ℝ)) where
  toFun M := LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)
  map_add' M₁ M₂ := by ext v i; simp
  map_smul' r M := by ext v i; simp

end PrivateHelpers

/-! ### Finite-horizon continuous-time LQR problem and Riccati equation -/

section LQR

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Linear state dynamics `g(t, x, u) = A(t) x + B(t) u` for finite-horizon LQR. -/
@[expose] noncomputable def lqrDynamics (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ)
    (t : ℝ) (x : n → ℝ) (u : m → ℝ) : n → ℝ :=
  A t *ᵥ x + B t *ᵥ u

/-- Definitional unfolding of `lqrDynamics`. -/
lemma lqrDynamics_def (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ) :
    lqrDynamics A B = fun t x u ↦ A t *ᵥ x + B t *ᵥ u := rfl

/-- Pointwise evaluation of `lqrDynamics`. -/
@[simp, grind =] lemma lqrDynamics_apply (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ)
    (t : ℝ) (x : n → ℝ) (u : m → ℝ) : lqrDynamics A B t x u = A t *ᵥ x + B t *ᵥ u := rfl

/-- Quadratic running cost `(1 / 2) * (xᵀ Q(t) x + uᵀ R(t) u)` for finite-horizon LQR. -/
@[expose] noncomputable def lqrRunningCost (Q : ℝ → Matrix n n ℝ) (R : ℝ → Matrix m m ℝ)
    (t : ℝ) (x : n → ℝ) (u : m → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x ⬝ᵥ (Q t *ᵥ x) + u ⬝ᵥ (R t *ᵥ u))

/-- Definitional unfolding of `lqrRunningCost`. -/
lemma lqrRunningCost_def (Q : ℝ → Matrix n n ℝ) (R : ℝ → Matrix m m ℝ) :
    lqrRunningCost Q R = fun t x u ↦ (1 / 2 : ℝ) * (x ⬝ᵥ (Q t *ᵥ x) + u ⬝ᵥ (R t *ᵥ u)) := rfl

/-- Pointwise evaluation of `lqrRunningCost`. -/
@[simp, grind =] lemma lqrRunningCost_apply (Q : ℝ → Matrix n n ℝ) (R : ℝ → Matrix m m ℝ)
    (t : ℝ) (x : n → ℝ) (u : m → ℝ) :
    lqrRunningCost Q R t x u = (1 / 2 : ℝ) * (x ⬝ᵥ (Q t *ᵥ x) + u ⬝ᵥ (R t *ᵥ u)) := rfl

/-- Finite-horizon LQR quadratic objective
`J(u) = (1/2) x(T)ᵀ M x(T) + (1/2) ∫₀ᵀ (x(t)ᵀ Q(t) x(t) + u(t)ᵀ R(t) u(t)) dt`. -/
@[expose] noncomputable def lqrCost (M : Matrix n n ℝ) (Q : ℝ → Matrix n n ℝ)
    (R : ℝ → Matrix m m ℝ) (T : ℝ) (x : ℝ → n → ℝ) (u : ℝ → m → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x T ⬝ᵥ (M *ᵥ x T)) +
    (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, (x t ⬝ᵥ (Q t *ᵥ x t) + u t ⬝ᵥ (R t *ᵥ u t))

/-- Definitional unfolding of `lqrCost`. -/
lemma lqrCost_def (M : Matrix n n ℝ) (Q : ℝ → Matrix n n ℝ) (R : ℝ → Matrix m m ℝ) (T : ℝ) :
    lqrCost M Q R T = fun x u ↦ (1 / 2 : ℝ) * (x T ⬝ᵥ (M *ᵥ x T)) +
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, (x t ⬝ᵥ (Q t *ᵥ x t) + u t ⬝ᵥ (R t *ᵥ u t)) := rfl

/-- Pointwise evaluation of `lqrCost`. -/
@[simp, grind =] lemma lqrCost_apply (M : Matrix n n ℝ) (Q : ℝ → Matrix n n ℝ)
    (R : ℝ → Matrix m m ℝ) (T : ℝ) (x : ℝ → n → ℝ) (u : ℝ → m → ℝ) :
    lqrCost M Q R T x u = (1 / 2 : ℝ) * (x T ⬝ᵥ (M *ᵥ x T)) +
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, (x t ⬝ᵥ (Q t *ᵥ x t) + u t ⬝ᵥ (R t *ᵥ u t)) := rfl

/-- LQR cost equals the canonical `Dynamics.bolzaCost` for `lqrRunningCost` and terminal quadratic
cost `(1 / 2) * (zᵀ M z)`. -/
lemma lqrCost_eq_bolzaCost (M : Matrix n n ℝ) (Q : ℝ → Matrix n n ℝ) (R : ℝ → Matrix m m ℝ)
    (T : ℝ) (x : ℝ → n → ℝ) (u : ℝ → m → ℝ) :
    lqrCost M Q R T x u = Dynamics.bolzaCost (lqrRunningCost Q R)
      (fun z ↦ (1 / 2 : ℝ) * (z ⬝ᵥ (M *ᵥ z))) 0 T x u := by
  rw [lqrCost_apply, Dynamics.bolzaCost_apply]
  simp_rw [lqrRunningCost_apply]
  rw [intervalIntegral.integral_const_mul, add_comm]

private lemma integrableOn_quad_of_admissible
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ}
    {Q : ℝ → Matrix n n ℝ} {R : ℝ → Matrix m m ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hQ : ContinuousOn Q (Icc 0 T)) (hR : ContinuousOn R (Icc 0 T))
    (hR_pos : ∀ t ∈ Icc 0 T, (R t).PosDef)
    {x₀ : n → ℝ} {x : ℝ → n → ℝ} {u : ℝ → m → ℝ}
    (hadm : IsAdmissibleProcess (lqrDynamics A B) (lqrRunningCost Q R) Set.univ 0 T x₀ x u)
    {v : ℝ → m → ℝ} (hv_cont : ContinuousOn v (Icc 0 T)) :
    IntervalIntegrable (fun t ↦ u t ⬝ᵥ (R t *ᵥ u t)) volume 0 T ∧
      IntervalIntegrable (fun t ↦ (u t + v t) ⬝ᵥ (R t *ᵥ (u t + v t))) volume 0 T := by
  rcases isAdmissibleProcess_iff.mp hadm with ⟨-, hx_cont, -, hu_meas, -, hf_int, -⟩
  have hQ_on : IntegrableOn (fun t ↦ x t ⬝ᵥ (Q t *ᵥ x t)) (Icc 0 T) :=
    (continuousOn_quadForm hQ hx_cont).integrableOn_Icc
  have huRu_on : IntegrableOn (fun t ↦ u t ⬝ᵥ (R t *ᵥ u t)) (Icc 0 T) := by
    refine IntegrableOn.congr_fun
      (((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp hf_int).const_mul 2 |>.sub hQ_on)
      (fun t _ ↦ by simp only [Pi.sub_apply, lqrRunningCost_apply]; ring) measurableSet_Icc
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr huRu_on, ?_⟩
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
  have hδ_meas : AEStronglyMeasurable (fun t ↦ u t + v t) (volume.restrict (Icc 0 T)) :=
    hu_meas.add (hv_cont.aestronglyMeasurable measurableSet_Icc)
  have hquad_meas :
      AEStronglyMeasurable (fun t ↦ (u t + v t) ⬝ᵥ (R t *ᵥ (u t + v t)))
        (volume.restrict (Icc 0 T)) := by
    simp only [dotProduct, Matrix.mulVec]
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      ((continuous_apply i).comp_aestronglyMeasurable hδ_meas).mul
        (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
          ((continuousOn_matrix_entry hR i j).aestronglyMeasurable measurableSet_Icc).mul
            ((continuous_apply j).comp_aestronglyMeasurable hδ_meas))
  refine ((huRu_on.add (continuousOn_quadForm hR hv_cont).integrableOn_Icc).const_mul 2).mono'
    hquad_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hR_psd := (hR_pos t ht).posSemidef
  have hcross := dotProduct_mulVec_symm
    (Matrix.isHermitian_iff_isSymm.mp (hR_pos t ht).isHermitian) (v t) (u t)
  have hm := posSemidef_quad_nonneg hR_psd (u t - v t)
  rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hcross] at hm
  rw [Real.norm_of_nonneg (posSemidef_quad_nonneg hR_psd _), Pi.add_apply,
    Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hcross]
  linarith

section WithDecidableM

variable [DecidableEq m]

/-- Kalman/LQR state-feedback gain matrix `K(t) = R(t)⁻¹ B(t)ᵀ S(t)`. -/
@[expose] noncomputable def lqrGain (B : ℝ → Matrix n m ℝ) (R : ℝ → Matrix m m ℝ)
    (S : ℝ → Matrix n n ℝ) (t : ℝ) : Matrix m n ℝ :=
  (R t)⁻¹ * (B t)ᵀ * S t

/-- Definitional unfolding of `lqrGain`. -/
lemma lqrGain_def (B : ℝ → Matrix n m ℝ) (R : ℝ → Matrix m m ℝ) (S : ℝ → Matrix n n ℝ) :
    lqrGain B R S = fun t ↦ (R t)⁻¹ * (B t)ᵀ * S t := rfl

/-- Pointwise evaluation of `lqrGain`. -/
@[simp, grind =] lemma lqrGain_apply (B : ℝ → Matrix n m ℝ) (R : ℝ → Matrix m m ℝ)
    (S : ℝ → Matrix n n ℝ) (t : ℝ) : lqrGain B R S t = (R t)⁻¹ * (B t)ᵀ * S t := rfl

/-- Predicate expressing that `S : ℝ → Matrix n n ℝ` solves the continuous-time finite-horizon LQR
matrix differential Riccati equation on `[0, T]` with terminal condition `S(T) = M`. -/
@[expose] def IsRiccatiSolution (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ)
    (Q : ℝ → Matrix n n ℝ) (R : ℝ → Matrix m m ℝ) (M : Matrix n n ℝ)
    (T : ℝ) (S : ℝ → Matrix n n ℝ) : Prop :=
  ContinuousOn S (Icc 0 T) ∧ S T = M ∧
    ∀ t ∈ Icc 0 T,
      HasDerivAt S (-((A t)ᵀ * S t + S t * A t - S t * B t * (R t)⁻¹ * (B t)ᵀ * S t + Q t)) t

/-- Definitional unfolding of `IsRiccatiSolution`. -/
lemma isRiccatiSolution_def (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ)
    (Q : ℝ → Matrix n n ℝ) (R : ℝ → Matrix m m ℝ) (M : Matrix n n ℝ)
    (T : ℝ) (S : ℝ → Matrix n n ℝ) :
    IsRiccatiSolution A B Q R M T S = (ContinuousOn S (Icc 0 T) ∧ S T = M ∧
      ∀ t ∈ Icc 0 T, HasDerivAt S
        (-((A t)ᵀ * S t + S t * A t - S t * B t * (R t)⁻¹ * (B t)ᵀ * S t + Q t)) t) := rfl

/-- Equivalence characterization of `IsRiccatiSolution`. -/
@[simp, grind =] lemma isRiccatiSolution_iff {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ}
    {Q : ℝ → Matrix n n ℝ} {R : ℝ → Matrix m m ℝ} {M : Matrix n n ℝ}
    {T : ℝ} {S : ℝ → Matrix n n ℝ} :
    IsRiccatiSolution A B Q R M T S ↔
      ContinuousOn S (Icc 0 T) ∧ S T = M ∧
        ∀ t ∈ Icc 0 T, HasDerivAt S
          (-((A t)ᵀ * S t + S t * A t - S t * B t * (R t)⁻¹ * (B t)ᵀ * S t + Q t)) t := Iff.rfl

/-- Construct `IsRiccatiSolution` from entrywise `HasDerivAt` and terminal condition. -/
lemma isRiccatiSolution_of_entrywise_hasDerivAt {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ}
    {Q : ℝ → Matrix n n ℝ} {R : ℝ → Matrix m m ℝ} {M : Matrix n n ℝ}
    {T : ℝ} {S : ℝ → Matrix n n ℝ} (hcont : ContinuousOn S (Icc 0 T)) (hT : S T = M)
    (hderiv : ∀ t ∈ Icc 0 T, ∀ i j : n, HasDerivAt (fun τ ↦ S τ i j)
      (-((A t)ᵀ * S t + S t * A t - S t * B t * (R t)⁻¹ * (B t)ᵀ * S t + Q t) i j) t) :
    IsRiccatiSolution A B Q R M T S :=
  ⟨hcont, hT, fun t ht ↦ hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ hderiv t ht i j⟩

/-- **Symmetry of Riccati solutions.** If `S` solves the differential Riccati equation on `[0, T]`
(`0 ≤ T`) with continuous `A, B, R` (`(R t).PosDef` on `[0, T]`) and symmetric `M, Q(t), R(t)`,
then `S(t)` is symmetric for every `t ∈ Icc 0 T`, proved via backward linear adjoint uniqueness
(`ODE.eqOn_zero_of_backwardAdjoint_terminal_zero`) applied to `S - Sᵀ`. -/
theorem isSymm_of_isRiccatiSolution {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ}
    {Q : ℝ → Matrix n n ℝ} {R : ℝ → Matrix m m ℝ} {M : Matrix n n ℝ}
    {T : ℝ} {S : ℝ → Matrix n n ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hR : ContinuousOn R (Icc 0 T))
    (hM_symm : M.IsSymm)
    (hQ_symm : ∀ t ∈ Icc 0 T, (Q t).IsSymm)
    (hR_pos : ∀ t ∈ Icc 0 T, (R t).PosDef)
    (hS : IsRiccatiSolution A B Q R M T S) :
    ∀ t ∈ Icc 0 T, (S t).IsSymm := by
  classical
  rcases isRiccatiSolution_iff.mp hS with ⟨hS_cont, hS_term, hS_deriv⟩
  let G : ℝ → Matrix n n ℝ := fun t ↦ B t * (R t)⁻¹ * (B t)ᵀ
  have hG_cont : ContinuousOn G (Icc 0 T) :=
    continuousOn_matrix_mul (continuousOn_matrix_mul hB (continuousOn_posDef_inv hR hR_pos))
      (continuousOn_matrix_transpose hB)
  let M₁ : ℝ → Matrix n n ℝ := fun t ↦ (A t)ᵀ - (S t)ᵀ * G t
  let M₂ : ℝ → Matrix n n ℝ := fun t ↦ A t - G t * S t
  have hM₁_cont : ContinuousOn M₁ (Icc 0 T) :=
    (continuousOn_matrix_transpose hA).sub
      (continuousOn_matrix_mul (continuousOn_matrix_transpose hS_cont) hG_cont)
  have hM₂_cont : ContinuousOn M₂ (Icc 0 T) := hA.sub (continuousOn_matrix_mul hG_cont hS_cont)
  let toMat (X : EuclideanSpace ℝ (n × n)) : Matrix n n ℝ := Matrix.of fun i j ↦ X (i, j)
  let fromMat : Matrix n n ℝ →ₗ[ℝ] EuclideanSpace ℝ (n × n) :=
    { toFun := fun X ↦ WithLp.toLp 2 (fun p : n × n ↦ X p.1 p.2)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let linOp : Matrix n n ℝ × Matrix n n ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (n × n) →L[ℝ] EuclideanSpace ℝ (n × n)) :=
    { toFun := fun P ↦ LinearMap.toContinuousLinearMap
        { toFun := fun X ↦
            WithLp.toLp 2 (fun q : n × n ↦ -(P.1 * toMat X + toMat X * P.2) q.1 q.2)
          map_add' := fun X Y ↦ by
            ext ⟨i, j⟩; simp only [show toMat (X + Y) = toMat X + toMat Y from rfl,
              Matrix.mul_add, Matrix.add_mul, PiLp.add_apply, Matrix.add_apply]; ring
          map_smul' := fun r X ↦ by
            ext ⟨i, j⟩; simp only [show toMat (r • X) = r • toMat X from rfl, Matrix.mul_smul,
              Matrix.smul_mul, PiLp.smul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
              RingHom.id_apply]; ring }
      map_add' := fun P₁ P₂ ↦ by
        ext X ⟨i, j⟩; simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
          AddHom.coe_mk, add_apply, PiLp.add_apply, Prod.fst_add, Prod.snd_add, Matrix.add_mul,
          Matrix.mul_add, Matrix.add_apply]; ring
      map_smul' := fun r P ↦ by
        ext X ⟨i, j⟩; simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
          AddHom.coe_mk, smul_apply, PiLp.smul_apply, Prod.smul_fst, Prod.smul_snd,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          RingHom.id_apply]; ring }
  let A_op : ℝ → EuclideanSpace ℝ (n × n) →L[ℝ] EuclideanSpace ℝ (n × n) :=
    fun t ↦ -(linOp (M₁ t, M₂ t)).adjoint
  have hlin_cont : ContinuousOn (fun t ↦ linOp (M₁ t, M₂ t)) (Icc 0 T) :=
    (LinearMap.continuous_of_finiteDimensional linOp).comp_continuousOn (hM₁_cont.prodMk hM₂_cont)
  have hA_op_cont : ContinuousOn A_op (Icc 0 T) :=
    (ContinuousLinearMap.adjoint.continuous.comp_continuousOn hlin_cont).neg
  let p : ℝ → EuclideanSpace ℝ (n × n) := fun t ↦ fromMat (S t - (S t)ᵀ)
  have hp_cont : ContinuousOn p (Icc 0 T) :=
    (LinearMap.continuous_of_finiteDimensional fromMat).comp_continuousOn
      (hS_cont.sub (continuousOn_matrix_transpose hS_cont))
  have hp_T : p T = 0 := by ext ⟨i, j⟩; simp [p, fromMat, hS_term, hM_symm.eq]
  have hp_deriv : ∀ t ∈ Icc 0 T, HasDerivAt p ((linOp (M₁ t, M₂ t)) (p t)) t := fun t ht ↦ by
    have hRHS_diff :
        -((A t)ᵀ * S t + S t * A t - S t * B t * (R t)⁻¹ * (B t)ᵀ * S t + Q t) -
        (-((A t)ᵀ * S t + S t * A t - S t * B t * (R t)⁻¹ * (B t)ᵀ * S t + Q t))ᵀ =
          -(M₁ t * (S t - (S t)ᵀ) + (S t - (S t)ᵀ) * M₂ t) := by
      have hR_inv_symm : ((R t)⁻¹).IsSymm :=
        Matrix.isHermitian_iff_isSymm.mp (hR_pos t ht).inv.isHermitian
      rw [Matrix.transpose_neg, Matrix.transpose_add, Matrix.transpose_sub,
        Matrix.transpose_add, (hQ_symm t ht).eq]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hR_inv_symm.eq,
        M₁, M₂, G, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      ext i j; simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.sub_apply]; ring
    have hpi : HasDerivAt (fun τ (q : n × n) ↦ (S τ - (S τ)ᵀ) q.1 q.2)
        (fun q : n × n ↦ -(M₁ t * (S t - (S t)ᵀ) + (S t - (S t)ᵀ) * M₂ t) q.1 q.2) t :=
      hasDerivAt_pi.mpr fun q ↦
        ((hasDerivAt_pi.mp (hasDerivAt_pi.mp (hS_deriv t ht) q.1) q.2).sub
          (hasDerivAt_pi.mp (hasDerivAt_pi.mp (hS_deriv t ht) q.2) q.1)).congr_deriv
        (congrFun (congrFun hRHS_diff q.1) q.2)
    exact ((WithLp.linearEquiv 2 ℝ (n × n → ℝ)).symm.toContinuousLinearEquiv.hasFDerivAt
      |>.comp_hasDerivAt t hpi).congr_deriv (by ext ⟨i, j⟩; rfl)
  have hp_sol : ∀ t ∈ Icc 0 T, p t = p T + ∫ s in t..T, (A_op s).adjoint (p s) := fun t ht ↦ by
    have hsub : uIcc t T ⊆ Icc 0 T := by rw [uIcc_of_le ht.2]; exact Icc_subset_Icc_left ht.1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hp_deriv s (hsub hs))
      ((hlin_cont.mono hsub).clm_apply (hp_cont.mono hsub)).intervalIntegrable
    have hneg : (∫ s in t..T, (A_op s).adjoint (p s)) =
        -(∫ s in t..T, (linOp (M₁ s, M₂ s)) (p s)) := by
      rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun s _ ↦ by
        simp only [A_op, map_neg, neg_apply, ContinuousLinearMap.adjoint_adjoint]
    rw [hneg, hftc]; abel
  have hzero := ODE.eqOn_zero_of_backwardAdjoint_terminal_zero hT
    (hA_op_cont.aestronglyMeasurable measurableSet_Icc) hA_op_cont.norm.integrableOn_Icc
    hp_cont hp_sol hp_T
  intro t ht; ext i j; exact (sub_eq_zero.mp <| congrArg
    (fun v : EuclideanSpace ℝ (n × n) ↦ v (i, j)) (hzero t ht)).symm

/-- Closed-loop state feedback matrix `A(t) - B(t) K(t)` where `K(t) = R(t)⁻¹ B(t)ᵀ S(t)`. -/
@[expose] noncomputable def lqrClosedLoopMatrix (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ)
    (R : ℝ → Matrix m m ℝ) (S : ℝ → Matrix n n ℝ) (t : ℝ) : Matrix n n ℝ :=
  A t - B t * lqrGain B R S t

/-- Definitional unfolding of `lqrClosedLoopMatrix`. -/
lemma lqrClosedLoopMatrix_def (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ)
    (R : ℝ → Matrix m m ℝ) (S : ℝ → Matrix n n ℝ) :
    lqrClosedLoopMatrix A B R S = fun t ↦ A t - B t * lqrGain B R S t := rfl

/-- Pointwise evaluation of `lqrClosedLoopMatrix`. -/
@[simp, grind =] lemma lqrClosedLoopMatrix_apply (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ)
    (R : ℝ → Matrix m m ℝ) (S : ℝ → Matrix n n ℝ) (t : ℝ) :
    lqrClosedLoopMatrix A B R S t = A t - B t * lqrGain B R S t := rfl

private lemma continuousOn_lqrGain {B : ℝ → Matrix n m ℝ} {R : ℝ → Matrix m m ℝ}
    {S : ℝ → Matrix n n ℝ} {T : ℝ} (hB : ContinuousOn B (Icc 0 T))
    (hR : ContinuousOn R (Icc 0 T)) (hR_pos : ∀ t ∈ Icc 0 T, (R t).PosDef)
    (hS : ContinuousOn S (Icc 0 T)) : ContinuousOn (lqrGain B R S) (Icc 0 T) :=
  continuousOn_matrix_mul (continuousOn_matrix_mul (continuousOn_posDef_inv hR hR_pos)
    (continuousOn_matrix_transpose hB)) hS

private lemma continuousOn_lqrClosedLoopMatrix {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ}
    {R : ℝ → Matrix m m ℝ} {S : ℝ → Matrix n n ℝ} {T : ℝ} (hA : ContinuousOn A (Icc 0 T))
    (hB : ContinuousOn B (Icc 0 T)) (hR : ContinuousOn R (Icc 0 T))
    (hR_pos : ∀ t ∈ Icc 0 T, (R t).PosDef) (hS : ContinuousOn S (Icc 0 T)) :
    ContinuousOn (lqrClosedLoopMatrix A B R S) (Icc 0 T) :=
  hA.sub (continuousOn_matrix_mul hB (continuousOn_lqrGain hB hR hR_pos hS))

private noncomputable def lqrClosedLoopExt (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ)
    (R : ℝ → Matrix m m ℝ) (S : ℝ → Matrix n n ℝ) {T : ℝ} (hT : 0 ≤ T) (t : ℝ) :
    Matrix n n ℝ :=
  Set.IccExtend hT (fun τ : Icc 0 T ↦ lqrClosedLoopMatrix A B R S τ) t

private lemma continuous_lqrClosedLoopExt {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ}
    {R : ℝ → Matrix m m ℝ} {S : ℝ → Matrix n n ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hR : ContinuousOn R (Icc 0 T)) (hR_pos : ∀ t ∈ Icc 0 T, (R t).PosDef)
    (hS : ContinuousOn S (Icc 0 T)) : Continuous (lqrClosedLoopExt A B R S hT) :=
  (continuousOn_iff_continuous_domRestrict.mp
    (continuousOn_lqrClosedLoopMatrix hA hB hR hR_pos hS)).Icc_extend'

private lemma isCaratheodoryLipschitzOn_lqrClosedLoopExt {A : ℝ → Matrix n n ℝ}
    {B : ℝ → Matrix n m ℝ} {R : ℝ → Matrix m m ℝ} {S : ℝ → Matrix n n ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hR : ContinuousOn R (Icc 0 T)) (hR_pos : ∀ t ∈ Icc 0 T, (R t).PosDef)
    (hS : ContinuousOn S (Icc 0 T)) (a b : ℝ) (hab : a ≤ b) :
    ODE.IsCaratheodoryLipschitzOn (fun t x ↦ lqrClosedLoopExt A B R S hT t *ᵥ x) a b
      (fun t ↦ ‖mulVecToCLM n (lqrClosedLoopExt A B R S hT t)‖) := by
  have hL : Continuous (fun t ↦ mulVecToCLM n (lqrClosedLoopExt A B R S hT t)) :=
    (LinearMap.continuous_of_finiteDimensional (mulVecToCLM n)).comp
      (continuous_lqrClosedLoopExt hT hA hB hR hR_pos hS)
  have hlin := ODE.isCaratheodoryLipschitzOn_linear hab
    (hL.continuousOn.aestronglyMeasurable measurableSet_Icc) hL.continuousOn.norm.integrableOn_Icc
    (integrableOn_zero (μ := volume))
  exact (show (fun t x ↦ mulVecToCLM n (lqrClosedLoopExt A B R S hT t) x + (0 : n → ℝ)) =
    (fun t x ↦ lqrClosedLoopExt A B R S hT t *ᵥ x) from by
    ext t x i; exact add_zero _) ▸ hlin

private lemma isCaratheodoryLipschitzOn_lqrClosedLoop {A : ℝ → Matrix n n ℝ}
    {B : ℝ → Matrix n m ℝ} {R : ℝ → Matrix m m ℝ} {S : ℝ → Matrix n n ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hR : ContinuousOn R (Icc 0 T)) (hR_pos : ∀ t ∈ Icc 0 T, (R t).PosDef)
    (hS : ContinuousOn S (Icc 0 T)) :
    ODE.IsCaratheodoryLipschitzOn (fun t x ↦ lqrClosedLoopMatrix A B R S t *ᵥ x) 0 T
      (fun t ↦ ‖mulVecToCLM n (lqrClosedLoopMatrix A B R S t)‖) := by
  have hL : ContinuousOn (fun t ↦ mulVecToCLM n (lqrClosedLoopMatrix A B R S t)) (Icc 0 T) :=
    (LinearMap.continuous_of_finiteDimensional (mulVecToCLM n)).comp_continuousOn
      (continuousOn_lqrClosedLoopMatrix hA hB hR hR_pos hS)
  have hlin := ODE.isCaratheodoryLipschitzOn_linear hT
    (hL.aestronglyMeasurable measurableSet_Icc) hL.norm.integrableOn_Icc
    (integrableOn_zero (μ := volume))
  exact (show (fun t x ↦ mulVecToCLM n (lqrClosedLoopMatrix A B R S t) x + (0 : n → ℝ)) =
    (fun t x ↦ lqrClosedLoopMatrix A B R S t *ᵥ x) from by ext t x i; exact add_zero _) ▸ hlin

/-- The closed-loop LQR state trajectory `x*` solving `x*' = (A - B K) x*`, `x*(0) = x₀` on
`[0, T]`, constructed via `ODE.IsCaratheodoryLipschitzOn.forwardSol` and `.backwardSol` (so it is
two-sided differentiable at every point of `[0, T]`). -/
noncomputable def lqrClosedLoopState
    (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ) (R : ℝ → Matrix m m ℝ)
    (S : ℝ → Matrix n n ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hR : ContinuousOn R (Icc 0 T)) (hR_pos : ∀ t ∈ Icc 0 T, (R t).PosDef)
    (hS : ContinuousOn S (Icc 0 T)) (x₀ : n → ℝ) (t : ℝ) : n → ℝ :=
  if 0 ≤ t then
    (isCaratheodoryLipschitzOn_lqrClosedLoopExt hT hA hB hR hR_pos hS 0 (T + 1)
      (by linarith)).forwardSol x₀ t
  else
    (isCaratheodoryLipschitzOn_lqrClosedLoopExt hT hA hB hR hR_pos hS (-1) 0
      (by norm_num)).backwardSol x₀ t

/-- Riccati state-feedback control `u*(t) = -K(t) x(t)`. -/
@[expose] noncomputable def lqrClosedLoopControl (B : ℝ → Matrix n m ℝ) (R : ℝ → Matrix m m ℝ)
    (S : ℝ → Matrix n n ℝ) (x : ℝ → n → ℝ) (t : ℝ) : m → ℝ :=
  -(lqrGain B R S t *ᵥ x t)

/-- Definitional unfolding of `lqrClosedLoopControl`. -/
lemma lqrClosedLoopControl_def (B : ℝ → Matrix n m ℝ) (R : ℝ → Matrix m m ℝ)
    (S : ℝ → Matrix n n ℝ) (x : ℝ → n → ℝ) :
    lqrClosedLoopControl B R S x = fun t ↦ -(lqrGain B R S t *ᵥ x t) := rfl

/-- Pointwise evaluation of `lqrClosedLoopControl`. -/
@[simp, grind =] lemma lqrClosedLoopControl_apply (B : ℝ → Matrix n m ℝ) (R : ℝ → Matrix m m ℝ)
    (S : ℝ → Matrix n n ℝ) (x : ℝ → n → ℝ) (t : ℝ) :
    lqrClosedLoopControl B R S x t = -(lqrGain B R S t *ᵥ x t) := rfl

/-- Riccati adjoint (costate) trajectory `λ*(t) = S(t) x(t)`. -/
@[expose] noncomputable def lqrClosedLoopAdjoint (S : ℝ → Matrix n n ℝ) (x : ℝ → n → ℝ)
    (t : ℝ) : n → ℝ :=
  S t *ᵥ x t

/-- Definitional unfolding of `lqrClosedLoopAdjoint`. -/
lemma lqrClosedLoopAdjoint_def (S : ℝ → Matrix n n ℝ) (x : ℝ → n → ℝ) :
    lqrClosedLoopAdjoint S x = fun t ↦ S t *ᵥ x t := rfl

/-- Pointwise evaluation of `lqrClosedLoopAdjoint`. -/
@[simp, grind =] lemma lqrClosedLoopAdjoint_apply (S : ℝ → Matrix n n ℝ) (x : ℝ → n → ℝ)
    (t : ℝ) : lqrClosedLoopAdjoint S x t = S t *ᵥ x t := rfl

/-- Initial condition `x*(0) = x₀` for `lqrClosedLoopState`. -/
@[simp, grind =] theorem lqrClosedLoopState_initial
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {R : ℝ → Matrix m m ℝ}
    {S : ℝ → Matrix n n ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hR : ContinuousOn R (Icc 0 T)) (hR_pos : ∀ t ∈ Icc 0 T, (R t).PosDef)
    (hS : ContinuousOn S (Icc 0 T)) (x₀ : n → ℝ) :
    lqrClosedLoopState A B R S hT hA hB hR hR_pos hS x₀ 0 = x₀ := by
  rw [lqrClosedLoopState, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
  exact ODE.IsCaratheodoryLipschitzOn.forwardSol_initial _ x₀

private lemma lqrClosedLoopState_eq_integral_Icc_ext
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {R : ℝ → Matrix m m ℝ}
    {S : ℝ → Matrix n n ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hR : ContinuousOn R (Icc 0 T)) (hR_pos : ∀ t ∈ Icc 0 T, (R t).PosDef)
    (hS : ContinuousOn S (Icc 0 T)) (x₀ : n → ℝ) :
    ContinuousOn (lqrClosedLoopState A B R S hT hA hB hR hR_pos hS x₀) (Icc (-1) (T + 1)) ∧
      ∀ t ∈ Icc (-1) (T + 1),
        lqrClosedLoopState A B R S hT hA hB hR hR_pos hS x₀ t =
          x₀ + ∫ s in (0 : ℝ)..t,
            lqrClosedLoopExt A B R S hT s *ᵥ
              lqrClosedLoopState A B R S hT hA hB hR hR_pos hS x₀ s := by
  let hf_fwd := isCaratheodoryLipschitzOn_lqrClosedLoopExt hT hA hB hR hR_pos hS 0 (T + 1)
    (by linarith)
  let hf_bwd := isCaratheodoryLipschitzOn_lqrClosedLoopExt hT hA hB hR hR_pos hS (-1) 0
    (by norm_num)
  let x := lqrClosedLoopState A B R S hT hA hB hR hR_pos hS x₀
  have hEqFwd : EqOn x (hf_fwd.forwardSol x₀) (Icc 0 (T + 1)) := fun _ ht ↦
    ite_eq_left_iff.mpr fun h ↦ absurd ht.1 h
  have hEqBwd : EqOn x (hf_bwd.backwardSol x₀) (Icc (-1) 0) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.2 with rfl | ht0
    · change (if (0 : ℝ) ≤ 0 then hf_fwd.forwardSol x₀ 0 else hf_bwd.backwardSol x₀ 0) = _
      rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, hf_fwd.forwardSol_initial,
        hf_bwd.backwardSol_terminal]
    · exact ite_eq_right_iff.mpr fun h ↦ absurd h ht0.not_ge
  have hcont : ContinuousOn x (Icc (-1) (T + 1)) := by
    rw [← Icc_union_Icc_eq_Icc (by norm_num : (-1 : ℝ) ≤ 0) (by linarith)]
    exact ContinuousOn.union_of_isClosed ((hf_bwd.continuousOn_backwardSol x₀).congr hEqBwd)
      ((hf_fwd.continuousOn_forwardSol x₀).congr hEqFwd) isClosed_Icc isClosed_Icc
  refine ⟨hcont, fun t ht ↦ ?_⟩
  change x t = x₀ + ∫ s in (0 : ℝ)..t, lqrClosedLoopExt A B R S hT s *ᵥ x s
  rcases le_total 0 t with ht0 | ht0
  · rw [hEqFwd ⟨ht0, ht.2⟩, hf_fwd.forwardSol_eq_add_intervalIntegral x₀ t ⟨ht0, ht.2⟩]
    congr 1; exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht0] at hs; rw [hEqFwd ⟨hs.1, hs.2.trans ht.2⟩]
  · rw [hEqBwd ⟨ht.1, ht0⟩, hf_bwd.backwardSol_eq_sub_intervalIntegral x₀ t ⟨ht.1, ht0⟩,
      sub_eq_add_neg, ← intervalIntegral.integral_symm]
    congr 1; exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_ge ht0] at hs; rw [hEqBwd ⟨ht.1.trans hs.1, hs.2⟩]

/-- Continuity of `lqrClosedLoopState` on `Icc 0 T`. -/
theorem lqrClosedLoopState_continuousOn
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {R : ℝ → Matrix m m ℝ}
    {S : ℝ → Matrix n n ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hR : ContinuousOn R (Icc 0 T)) (hR_pos : ∀ t ∈ Icc 0 T, (R t).PosDef)
    (hS : ContinuousOn S (Icc 0 T)) (x₀ : n → ℝ) :
    ContinuousOn (lqrClosedLoopState A B R S hT hA hB hR hR_pos hS x₀) (Icc 0 T) :=
  (lqrClosedLoopState_eq_integral_Icc_ext hT hA hB hR hR_pos hS x₀).1.mono
    (Icc_subset_Icc (by norm_num) (by linarith))

/-- Closed-loop state equation `HasDerivAt x* ((A t - B t * K t) *ᵥ x* t) t` at every
`t ∈ Icc 0 T`. -/
theorem lqrClosedLoopState_hasDerivAt
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {R : ℝ → Matrix m m ℝ}
    {S : ℝ → Matrix n n ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hR : ContinuousOn R (Icc 0 T)) (hR_pos : ∀ t ∈ Icc 0 T, (R t).PosDef)
    (hS : ContinuousOn S (Icc 0 T)) (x₀ : n → ℝ) :
    ∀ t ∈ Icc 0 T, HasDerivAt (lqrClosedLoopState A B R S hT hA hB hR hR_pos hS x₀)
      (lqrClosedLoopMatrix A B R S t *ᵥ
        lqrClosedLoopState A B R S hT hA hB hR hR_pos hS x₀ t) t := by
  have hpkg := lqrClosedLoopState_eq_integral_Icc_ext hT hA hB hR hR_pos hS x₀
  let x := lqrClosedLoopState A B R S hT hA hB hR hR_pos hS x₀
  let g : ℝ → n → ℝ := fun s ↦ lqrClosedLoopExt A B R S hT s *ᵥ x s
  have hg_cont : ContinuousOn g (Icc (-1) (T + 1)) :=
    continuousOn_matrix_mulVec
      (continuous_lqrClosedLoopExt hT hA hB hR hR_pos hS).continuousOn hpkg.1
  intro t ht
  have hIcc_nhds : Icc (-1) (T + 1) ∈ 𝓝 t :=
    Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
  have hg_int : IntervalIntegrable g volume 0 t :=
    (hg_cont.mono (uIcc_subset_Icc ⟨by norm_num, by linarith⟩
      ⟨by linarith [ht.1], by linarith [ht.2]⟩)).intervalIntegrable
  have hg_meas : StronglyMeasurableAtFilter g (𝓝 t) :=
    nhdsWithin_eq_nhds.mpr hIcc_nhds ▸
      hg_cont.stronglyMeasurableAtFilter_nhdsWithin (μ := volume) measurableSet_Icc t
  have hderiv := (intervalIntegral.integral_hasDerivAt_right hg_int hg_meas
    ((hg_cont.continuousWithinAt ⟨by linarith [ht.1], by linarith [ht.2]⟩).continuousAt
      hIcc_nhds)).const_add x₀
  refine (hderiv.congr_of_eventuallyEq
    (Filter.eventually_of_mem hIcc_nhds fun r hr ↦ hpkg.2 r hr)).congr_deriv ?_
  dsimp only [g, x, lqrClosedLoopExt]; rw [Set.IccExtend_of_mem hT _ ht]

/-- Integral equation `x*(t) = x₀ + ∫ s in 0..t, (A s - B s * K s) *ᵥ x* s` on `[0, T]`. -/
theorem lqrClosedLoopState_eq_add_intervalIntegral
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {R : ℝ → Matrix m m ℝ}
    {S : ℝ → Matrix n n ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hR : ContinuousOn R (Icc 0 T)) (hR_pos : ∀ t ∈ Icc 0 T, (R t).PosDef)
    (hS : ContinuousOn S (Icc 0 T)) (x₀ : n → ℝ) :
    ∀ t ∈ Icc 0 T, lqrClosedLoopState A B R S hT hA hB hR hR_pos hS x₀ t =
      x₀ + ∫ s in (0 : ℝ)..t,
        lqrClosedLoopMatrix A B R S s *ᵥ
          lqrClosedLoopState A B R S hT hA hB hR hR_pos hS x₀ s := by
  have hpkg := lqrClosedLoopState_eq_integral_Icc_ext hT hA hB hR hR_pos hS x₀
  intro t ht
  rw [hpkg.2 t ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans ht.1, ht.2.trans (by linarith)⟩]
  congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht.1] at hs
  rw [lqrClosedLoopExt, Set.IccExtend_of_mem hT _ ⟨hs.1, hs.2.trans ht.2⟩]

/-- Uniqueness of the closed-loop trajectory `lqrClosedLoopState` on `Icc 0 T`. -/
theorem lqrClosedLoopState_eqOn_of_eq_add_intervalIntegral
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {R : ℝ → Matrix m m ℝ}
    {S : ℝ → Matrix n n ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hR : ContinuousOn R (Icc 0 T)) (hR_pos : ∀ t ∈ Icc 0 T, (R t).PosDef)
    (hS : ContinuousOn S (Icc 0 T)) {x₀ : n → ℝ} {x : ℝ → n → ℝ}
    (hx_cont : ContinuousOn x (Icc 0 T))
    (hx_sol : ∀ t ∈ Icc 0 T, x t = x₀ + ∫ s in (0 : ℝ)..t, lqrClosedLoopMatrix A B R S s *ᵥ x s) :
    EqOn x (lqrClosedLoopState A B R S hT hA hB hR hR_pos hS x₀) (Icc 0 T) := by
  have hf := isCaratheodoryLipschitzOn_lqrClosedLoop hT hA hB hR hR_pos hS
  exact fun t ht ↦ (hf.eqOn_forwardSol_of_eq_add_intervalIntegral hx_cont hx_sol ht).trans
    (hf.eqOn_forwardSol_of_eq_add_intervalIntegral
      (lqrClosedLoopState_continuousOn hT hA hB hR hR_pos hS x₀)
      (lqrClosedLoopState_eq_add_intervalIntegral hT hA hB hR hR_pos hS x₀) ht).symm

/-- Admissibility of the closed-loop pair `(x*, u*)` as an unconstrained `IsAdmissibleProcess`. -/
theorem lqrClosedLoop_isAdmissible
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ}
    {Q : ℝ → Matrix n n ℝ} {R : ℝ → Matrix m m ℝ}
    {S : ℝ → Matrix n n ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hQ : ContinuousOn Q (Icc 0 T)) (hR : ContinuousOn R (Icc 0 T))
    (hR_pos : ∀ t ∈ Icc 0 T, (R t).PosDef) (hS : ContinuousOn S (Icc 0 T)) (x₀ : n → ℝ) :
    let x := lqrClosedLoopState A B R S hT hA hB hR hR_pos hS x₀
    let u := lqrClosedLoopControl B R S x
    IsAdmissibleProcess (lqrDynamics A B) (lqrRunningCost Q R) Set.univ 0 T x₀ x u := by
  intro x u
  have hx_cont := lqrClosedLoopState_continuousOn hT hA hB hR hR_pos hS x₀
  have hu_cont : ContinuousOn u (Icc 0 T) :=
    (continuousOn_matrix_mulVec (continuousOn_lqrGain hB hR hR_pos hS) hx_cont).neg
  have hg_cont : ContinuousOn (fun t ↦ lqrDynamics A B t (x t) (u t)) (Icc 0 T) :=
    (continuousOn_matrix_mulVec hA hx_cont).add (continuousOn_matrix_mulVec hB hu_cont)
  have hf_cont : ContinuousOn (fun t ↦ lqrRunningCost Q R t (x t) (u t)) (Icc 0 T) :=
    continuousOn_const.mul
      ((continuousOn_quadForm hQ hx_cont).add (continuousOn_quadForm hR hu_cont))
  refine isAdmissibleProcess_iff.mpr ⟨lqrClosedLoopState_initial hT hA hB hR hR_pos hS x₀,
    hx_cont, fun _ _ ↦ mem_univ _, hu_cont.aestronglyMeasurable measurableSet_Icc,
    (uIcc_of_le hT ▸ hg_cont).intervalIntegrable, (uIcc_of_le hT ▸ hf_cont).intervalIntegrable,
    fun t ht ↦ ?_⟩
  refine (lqrClosedLoopState_eq_add_intervalIntegral hT hA hB hR hR_pos hS x₀ t ht).trans ?_
  congr 1; exact intervalIntegral.integral_congr fun s _ ↦ by
    simp only [x, u, lqrDynamics_apply, lqrClosedLoopMatrix_apply, lqrClosedLoopControl_apply,
      Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_neg,
      sub_eq_add_neg]

/-- Along a Riccati solution `S`, the closed-loop adjoint `λ*(t) = S(t) x*(t)` satisfies the
Hamiltonian adjoint ODE `λ*'(t) = -Q(t) x*(t) - A(t)ᵀ λ*(t)` and terminal condition
`λ*(T) = M x*(T)`. -/
theorem lqrClosedLoopAdjoint_hasDerivAt
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ}
    {Q : ℝ → Matrix n n ℝ} {R : ℝ → Matrix m m ℝ} {M : Matrix n n ℝ}
    {S : ℝ → Matrix n n ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hR : ContinuousOn R (Icc 0 T)) (hR_pos : ∀ t ∈ Icc 0 T, (R t).PosDef)
    (hS : IsRiccatiSolution A B Q R M T S) (x₀ : n → ℝ) :
    let x := lqrClosedLoopState A B R S hT hA hB hR hR_pos (isRiccatiSolution_iff.mp hS).1 x₀
    let lmd := lqrClosedLoopAdjoint S x
    lmd T = M *ᵥ x T ∧
      ∀ t ∈ Icc 0 T, HasDerivAt lmd (-Q t *ᵥ x t - (A t)ᵀ *ᵥ lmd t) t := by
  intro x lmd
  rcases isRiccatiSolution_iff.mp hS with ⟨hS_cont, hS_term, hS_deriv⟩
  refine ⟨by simp [lmd, lqrClosedLoopAdjoint_apply, hS_term], fun t ht ↦ ?_⟩
  have hx_deriv := lqrClosedLoopState_hasDerivAt hT hA hB hR hR_pos hS_cont x₀ t ht
  have hS_t := hS_deriv t ht
  have hlmd_pi : HasDerivAt lmd
      ((-((A t)ᵀ * S t + S t * A t - S t * B t * (R t)⁻¹ * (B t)ᵀ * S t + Q t)) *ᵥ x t +
        S t *ᵥ (lqrClosedLoopMatrix A B R S t *ᵥ x t)) t := by
    refine hasDerivAt_pi.mpr fun i ↦ (HasDerivAt.fun_sum fun j _ ↦
      (hasDerivAt_pi.mp (hasDerivAt_pi.mp hS_t i) j).mul
        (hasDerivAt_pi.mp hx_deriv j)).congr_deriv ?_
    simp only [Finset.sum_add_distrib, Pi.add_apply, Matrix.mulVec, dotProduct]; rfl
  refine hlmd_pi.congr_deriv ?_
  simp only [lmd, lqrClosedLoopAdjoint_apply, lqrClosedLoopMatrix_apply, lqrGain_apply,
    Matrix.neg_mulVec, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.mulVec_sub,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]
  ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]; ring

/-- Stationarity of the Hamiltonian gradient `H_u = R(t) u*(t) + B(t)ᵀ λ*(t) = 0` along the
closed-loop Riccati trajectory. -/
theorem lqrClosedLoop_stationarity
    {B : ℝ → Matrix n m ℝ} {R : ℝ → Matrix m m ℝ} {S : ℝ → Matrix n n ℝ}
    {T : ℝ} (hR_pos : ∀ t ∈ Icc 0 T, (R t).PosDef) (x : ℝ → n → ℝ) :
    ∀ t ∈ Icc 0 T,
      R t *ᵥ lqrClosedLoopControl B R S x t +
        (B t)ᵀ *ᵥ lqrClosedLoopAdjoint S x t = 0 := by
  intro t ht
  simp only [lqrClosedLoopControl_apply, lqrClosedLoopAdjoint_apply, lqrGain_apply,
    Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, posDef_mul_inv (hR_pos t ht),
    Matrix.one_mul, neg_add_cancel]

/-- **Completion-of-squares identity** (`ch8.tex:800-824`): along any Riccati solution `S` and any
admissible LQR trajectory `(x, u)` starting at `x(0) = x₀`,
`lqrCost M Q R T x u = (1/2) x₀ᵀ S(0) x₀ + (1/2) ∫₀ᵀ (u + K x)ᵀ R (u + K x)`. -/
theorem lqrCost_eq_completion_of_squares
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ}
    {Q : ℝ → Matrix n n ℝ} {R : ℝ → Matrix m m ℝ} {M : Matrix n n ℝ}
    {T : ℝ} {S : ℝ → Matrix n n ℝ} {x₀ : n → ℝ} {x : ℝ → n → ℝ} {u : ℝ → m → ℝ}
    (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hQ : ContinuousOn Q (Icc 0 T)) (hR : ContinuousOn R (Icc 0 T))
    (hM_symm : M.IsSymm)
    (hQ_symm : ∀ t ∈ Icc 0 T, (Q t).IsSymm)
    (hR_pos : ∀ t ∈ Icc 0 T, (R t).PosDef)
    (hS : IsRiccatiSolution A B Q R M T S)
    (hadm : IsAdmissibleProcess (lqrDynamics A B) (lqrRunningCost Q R) Set.univ 0 T x₀ x u) :
    lqrCost M Q R T x u = (1 / 2 : ℝ) * (x₀ ⬝ᵥ (S 0 *ᵥ x₀)) +
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T,
        (u t + lqrGain B R S t *ᵥ x t) ⬝ᵥ (R t *ᵥ (u t + lqrGain B R S t *ᵥ x t)) := by
  have hS_symm := isSymm_of_isRiccatiSolution hT hA hB hR hM_symm hQ_symm hR_pos hS
  rcases isRiccatiSolution_iff.mp hS with ⟨hS_cont, hS_term, hS_deriv⟩
  rcases isAdmissibleProcess_iff.mp hadm with ⟨hx₀, hx_cont, -, -, -, hf_int, -⟩
  have hx_ac_deriv := hadm.absolutelyContinuous_and_ae_hasDerivAt hT
  let S_rhs : ℝ → Matrix n n ℝ :=
    fun t ↦ -((A t)ᵀ * S t + S t * A t - S t * B t * (R t)⁻¹ * (B t)ᵀ * S t + Q t)
  have hS_rhs_cont : ContinuousOn S_rhs (Icc 0 T) :=
    ((continuousOn_matrix_mul (continuousOn_matrix_transpose hA) hS_cont |>.add
      (continuousOn_matrix_mul hS_cont hA)).sub
      (continuousOn_matrix_mul (continuousOn_matrix_mul (continuousOn_matrix_mul
        (continuousOn_matrix_mul hS_cont hB) (continuousOn_posDef_inv hR hR_pos))
        (continuousOn_matrix_transpose hB)) hS_cont) |>.add hQ).neg
  have hS_ac : AbsolutelyContinuousOnInterval S 0 T :=
    ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable (s := ∅)
      (uIcc_of_le hT ▸ hS_cont) countable_empty
      (fun t ht ↦ hS_deriv t <| Ioo_subset_Icc_self <| by
        simpa only [min_eq_left hT, max_eq_right hT] using ht.1)
      ((uIcc_of_le hT ▸ hS_rhs_cont).intervalIntegrable)
  have hφ : ContDiff ℝ 1
      (fun p : (n → ℝ) × Matrix n n ℝ ↦ (1 / 2 : ℝ) * (p.1 ⬝ᵥ (p.2 *ᵥ p.1))) := by
    have hfst (i : n) : ContDiff ℝ 1 (fun p : (n → ℝ) × Matrix n n ℝ ↦ p.1 i) :=
      (contDiff_apply ℝ (fun _ : n ↦ ℝ) i).comp contDiff_fst
    have hsnd (i j : n) : ContDiff ℝ 1 (fun p : (n → ℝ) × Matrix n n ℝ ↦ p.2 i j) :=
      (contDiff_apply_apply ℝ (E := ℝ) i j).comp contDiff_snd
    exact contDiff_const.mul (ContDiff.sum fun i _ ↦
      (hfst i).mul (ContDiff.sum fun j _ ↦ (hsnd i j).mul (hfst j)))
  have hV_ac : AbsolutelyContinuousOnInterval
      (fun t ↦ (1 / 2 : ℝ) * (x t ⬝ᵥ (S t *ᵥ x t))) 0 T :=
    (hx_ac_deriv.1.prodMk hS_ac).comp_of_contDiffAt fun _ _ ↦ hφ.contDiffAt
  have hquad_int := (integrableOn_quad_of_admissible (m := m) hT hQ hR hR_pos hadm
    (continuousOn_matrix_mulVec (continuousOn_lqrGain hB hR hR_pos hS_cont) hx_cont)).2
  have hV_ftc := hV_ac.integral_deriv_eq_sub.symm
  have hae_deriv : ∀ᵐ t ∂volume, t ∈ uIoc 0 T →
      deriv (fun τ ↦ (1 / 2 : ℝ) * (x τ ⬝ᵥ (S τ *ᵥ x τ))) t =
        (1 / 2 : ℝ) *
            ((u t + lqrGain B R S t *ᵥ x t) ⬝ᵥ (R t *ᵥ (u t + lqrGain B R S t *ᵥ x t))) -
          lqrRunningCost Q R t (x t) (u t) := by
    have hIoc := ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hx_ac_deriv.2
    rw [← uIoc_of_le hT, ae_restrict_iff' measurableSet_uIoc] at hIoc
    filter_upwards [hIoc] with t ht_imp ht_uIoc
    have hx_t := ht_imp ht_uIoc
    have ht : t ∈ Icc 0 T := Ioc_subset_Icc_self (uIoc_of_le hT ▸ ht_uIoc)
    have hS_t := hS_deriv t ht
    have hSx : HasDerivAt (fun τ ↦ S τ *ᵥ x τ)
        (S_rhs t *ᵥ x t + S t *ᵥ lqrDynamics A B t (x t) (u t)) t := by
      refine hasDerivAt_pi.mpr fun i ↦ (HasDerivAt.fun_sum fun j _ ↦
        (hasDerivAt_pi.mp (hasDerivAt_pi.mp hS_t i) j).mul
          (hasDerivAt_pi.mp hx_t j)).congr_deriv ?_
      simp only [Finset.sum_add_distrib, Pi.add_apply, Matrix.mulVec, dotProduct]; rfl
    have hV_t : HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * (x τ ⬝ᵥ (S τ *ᵥ x τ)))
        ((1 / 2 : ℝ) * ((lqrDynamics A B t (x t) (u t)) ⬝ᵥ (S t *ᵥ x t) +
          x t ⬝ᵥ (S_rhs t *ᵥ x t + S t *ᵥ (lqrDynamics A B t (x t) (u t))))) t :=
      ((HasDerivAt.fun_sum fun i _ ↦
        (hasDerivAt_pi.mp hx_t i).mul (hasDerivAt_pi.mp hSx i)).congr_deriv (by
          simp only [Finset.sum_add_distrib, dotProduct])).const_mul (1 / 2 : ℝ)
    rw [hV_t.deriv]
    have hSymmS := hS_symm t ht
    have hSymmR : (R t).IsSymm := Matrix.isHermitian_iff_isSymm.mp (hR_pos t ht).isHermitian
    have hR_mul : R t *ᵥ (lqrGain B R S t *ᵥ x t) = (B t)ᵀ *ᵥ (S t *ᵥ x t) := by
      simp only [lqrGain_apply, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        posDef_mul_inv (hR_pos t ht), Matrix.one_mul]
    have h1 : (A t *ᵥ x t) ⬝ᵥ (S t *ᵥ x t) = x t ⬝ᵥ (((A t)ᵀ * S t) *ᵥ x t) := by
      rw [dotProduct_comm, ← transpose_mulVec_dotProduct (A t), dotProduct_comm,
        Matrix.mulVec_mulVec]
    have h3 : (B t *ᵥ u t) ⬝ᵥ (S t *ᵥ x t) = u t ⬝ᵥ ((B t)ᵀ *ᵥ (S t *ᵥ x t)) := by
      rw [dotProduct_comm, ← transpose_mulVec_dotProduct, dotProduct_comm]
    have h4 : x t ⬝ᵥ (S t *ᵥ (B t *ᵥ u t)) = u t ⬝ᵥ ((B t)ᵀ *ᵥ (S t *ᵥ x t)) := by
      rw [dotProduct_mulVec_symm hSymmS (x t) (B t *ᵥ u t), h3]
    have h5 : (lqrGain B R S t *ᵥ x t) ⬝ᵥ (R t *ᵥ (lqrGain B R S t *ᵥ x t)) =
        x t ⬝ᵥ ((S t * B t * (R t)⁻¹ * (B t)ᵀ * S t) *ᵥ x t) := by
      rw [hR_mul, lqrGain_apply, dotProduct_comm, transpose_mulVec_dotProduct (B t),
        dotProduct_comm, ← dotProduct_mulVec_symm hSymmS]
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have h6 : (lqrGain B R S t *ᵥ x t) ⬝ᵥ (R t *ᵥ u t) = u t ⬝ᵥ ((B t)ᵀ *ᵥ (S t *ᵥ x t)) := by
      rw [dotProduct_mulVec_symm hSymmR, hR_mul]
    rw [lqrDynamics_apply, lqrRunningCost_apply]
    simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add]
    rw [h1, Matrix.mulVec_mulVec, h3, h4, h5, h6, hR_mul]
    simp only [S_rhs, Matrix.neg_mulVec, Matrix.add_mulVec, Matrix.sub_mulVec, dotProduct_neg,
      dotProduct_add, dotProduct_sub]; ring
  rw [intervalIntegral.integral_congr_ae hae_deriv,
    intervalIntegral.integral_sub (hquad_int.const_mul (1 / 2 : ℝ)) hf_int,
    intervalIntegral.integral_const_mul, hS_term, hx₀] at hV_ftc
  rw [lqrCost_eq_bolzaCost, Dynamics.bolzaCost_apply]; linarith

/-- **Theorem 3 (Finite-horizon LQR feedback law, `ch8.tex:815-824`)**:
under a Riccati solution `S` on `[0, T]`, the feedback control `u*(t) = -R(t)⁻¹ B(t)ᵀ S(t) x*(t)`
and closed-loop state `x*` are globally optimal among all admissible control processes starting at
`x₀`, and uniquely optimal (`x` agrees with `x*` on `[0, T]` and `u = u*` a.e. on `[0, T]`). -/
theorem lqr_feedback_law
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ}
    {Q : ℝ → Matrix n n ℝ} {R : ℝ → Matrix m m ℝ} {M : Matrix n n ℝ}
    {T : ℝ} {S : ℝ → Matrix n n ℝ} {x₀ : n → ℝ}
    (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hQ : ContinuousOn Q (Icc 0 T)) (hR : ContinuousOn R (Icc 0 T))
    (hM_symm : M.IsSymm)
    (hQ_symm : ∀ t ∈ Icc 0 T, (Q t).IsSymm)
    (hR_pos : ∀ t ∈ Icc 0 T, (R t).PosDef)
    (hS : IsRiccatiSolution A B Q R M T S) :
    let x_star := lqrClosedLoopState A B R S hT hA hB hR hR_pos
      (isRiccatiSolution_iff.mp hS).1 x₀
    let u_star := lqrClosedLoopControl B R S x_star
    ∀ {x : ℝ → n → ℝ} {u : ℝ → m → ℝ},
      IsAdmissibleProcess (lqrDynamics A B) (lqrRunningCost Q R) Set.univ 0 T x₀ x u →
        lqrCost M Q R T x_star u_star ≤ lqrCost M Q R T x u ∧
          (lqrCost M Q R T x u = lqrCost M Q R T x_star u_star →
            EqOn x x_star (Icc 0 T) ∧ u =ᵐ[volume.restrict (Icc 0 T)] u_star) := by
  intro x_star u_star x u hadm
  have hS_cont := (isRiccatiSolution_iff.mp hS).1
  have hcs_star := lqrCost_eq_completion_of_squares hT hA hB hQ hR hM_symm hQ_symm hR_pos hS
    (lqrClosedLoop_isAdmissible hT hA hB hQ hR hR_pos hS_cont x₀)
  simp only [lqrClosedLoopControl_apply, neg_add_cancel, Matrix.mulVec_zero,
    dotProduct_zero, intervalIntegral.integral_zero, mul_zero, add_zero] at hcs_star
  have hcs := lqrCost_eq_completion_of_squares hT hA hB hQ hR hM_symm hQ_symm hR_pos hS hadm
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..T, (u t + lqrGain B R S t *ᵥ x t) ⬝ᵥ
      (R t *ᵥ (u t + lqrGain B R S t *ᵥ x t)) :=
    intervalIntegral.integral_nonneg hT fun t ht ↦
      posSemidef_quad_nonneg (hR_pos t ht).posSemidef _
  refine ⟨by linarith, fun heq ↦ ?_⟩
  have hquad_int := (integrableOn_quad_of_admissible (m := m) hT hQ hR hR_pos hadm
    (continuousOn_matrix_mulVec (continuousOn_lqrGain hB hR hR_pos hS_cont)
      (isAdmissibleProcess_iff.mp hadm).2.1)).2
  have hae_nonneg : 0 ≤ᵐ[volume.restrict (Ioc 0 T ∪ Ioc T 0)]
      fun t ↦ (u t + lqrGain B R S t *ᵥ x t) ⬝ᵥ (R t *ᵥ (u t + lqrGain B R S t *ᵥ x t)) := by
    rw [Ioc_eq_empty_of_le hT, union_empty]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact posSemidef_quad_nonneg (hR_pos t (Ioc_subset_Icc_self ht)).posSemidef _
  have hae_zero := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae hae_nonneg hquad_int).mp
    (by linarith : ∫ t in (0 : ℝ)..T,
      (u t + lqrGain B R S t *ᵥ x t) ⬝ᵥ (R t *ᵥ (u t + lqrGain B R S t *ᵥ x t)) = 0)
  rw [Ioc_eq_empty_of_le hT, union_empty] at hae_zero
  have hae_Icc : (fun t ↦ u t + lqrGain B R S t *ᵥ x t) =ᵐ[volume.restrict (Icc 0 T)] 0 := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    filter_upwards [hae_zero, ae_restrict_mem measurableSet_Ioc] with t hqt ht
    have hRt := hR_pos t (Ioc_subset_Icc_self ht)
    change u t + lqrGain B R S t *ᵥ x t = 0
    exact hRt.mulVec_injective (by
      simpa only [Matrix.mulVec_zero] using hRt.posSemidef.dotProduct_mulVec_zero_iff.mp
        (by simpa only [Pi.zero_apply, star_trivial] using hqt))
  have hx_eq : EqOn x x_star (Icc 0 T) :=
    lqrClosedLoopState_eqOn_of_eq_add_intervalIntegral hT hA hB hR hR_pos hS_cont
      (isAdmissibleProcess_iff.mp hadm).2.1 fun t ht ↦ by
    rw [(isAdmissibleProcess_iff.mp hadm).2.2.2.2.2.2 t ht]
    congr 1; refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae_Icc] with s hs hs_uIoc
    rw [uIoc_of_le ht.1] at hs_uIoc
    have hsu : u s = -(lqrGain B R S s *ᵥ x s) :=
      eq_neg_of_add_eq_zero_left (hs ⟨hs_uIoc.1.le, hs_uIoc.2.trans ht.2⟩)
    simp only [lqrDynamics_apply, hsu, lqrClosedLoopMatrix_apply, Matrix.add_mulVec,
      Matrix.neg_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_neg, sub_eq_add_neg]
  refine ⟨hx_eq, ?_⟩
  filter_upwards [hae_Icc, ae_restrict_mem measurableSet_Icc] with t ht_zero ht_mem
  rw [eq_neg_of_add_eq_zero_left ht_zero, hx_eq ht_mem]; rfl

end WithDecidableM

end LQR

/-! ### Scalar LQR example (§2.5.4) -/

section ScalarLQR

/-- Scalar LQR dynamics `g(t, x, u) = u`. -/
@[expose] def scalarLqrDynamics (_ _ u : ℝ) : ℝ := u

/-- Definitional unfolding of `scalarLqrDynamics`. -/
lemma scalarLqrDynamics_def : scalarLqrDynamics = fun _ _ u ↦ u := rfl

/-- Pointwise evaluation of `scalarLqrDynamics`. -/
@[simp, grind =] lemma scalarLqrDynamics_apply (t x u : ℝ) : scalarLqrDynamics t x u = u := rfl

/-- Scalar LQR running cost `(1 / 2) * (x^2 + u^2)`. -/
@[expose] noncomputable def scalarLqrRunningCost (_ x u : ℝ) : ℝ := (1 / 2 : ℝ) * (x ^ 2 + u ^ 2)

/-- Definitional unfolding of `scalarLqrRunningCost`. -/
lemma scalarLqrRunningCost_def :
    scalarLqrRunningCost = fun _ x u ↦ (1 / 2 : ℝ) * (x ^ 2 + u ^ 2) := rfl

/-- Pointwise evaluation of `scalarLqrRunningCost`. -/
@[simp, grind =] lemma scalarLqrRunningCost_apply (t x u : ℝ) :
    scalarLqrRunningCost t x u = (1 / 2 : ℝ) * (x ^ 2 + u ^ 2) := rfl

/-- Finite-horizon scalar LQR cost `J(u) = (1 / 2) * ∫₀ᵀ (x(t)^2 + u(t)^2) dt`. -/
@[expose] noncomputable def scalarLqrCost (T : ℝ) (x u : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, (x t ^ 2 + u t ^ 2)

/-- Definitional unfolding of `scalarLqrCost`. -/
lemma scalarLqrCost_def (T : ℝ) :
    scalarLqrCost T = fun x u ↦ (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, (x t ^ 2 + u t ^ 2) := rfl

/-- Pointwise evaluation of `scalarLqrCost`. -/
@[simp, grind =] lemma scalarLqrCost_apply (T : ℝ) (x u : ℝ → ℝ) :
    scalarLqrCost T x u = (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, (x t ^ 2 + u t ^ 2) := rfl

/-- Closed-form scalar Riccati solution `S(t) = (1 - exp(2(t - T))) / (1 + exp(2(t - T)))`
solving `-S' = 1 - S^2`, `S(T) = 0`. -/
@[expose] noncomputable def scalarLqrRiccati (T t : ℝ) : ℝ :=
  (1 - Real.exp (2 * (t - T))) / (1 + Real.exp (2 * (t - T)))

/-- Definitional unfolding of `scalarLqrRiccati`. -/
lemma scalarLqrRiccati_def (T : ℝ) :
    scalarLqrRiccati T = fun t ↦ (1 - Real.exp (2 * (t - T))) / (1 + Real.exp (2 * (t - T))) :=
  rfl

/-- Pointwise evaluation of `scalarLqrRiccati`. -/
@[simp, grind =] lemma scalarLqrRiccati_apply (T t : ℝ) :
    scalarLqrRiccati T t = (1 - Real.exp (2 * (t - T))) / (1 + Real.exp (2 * (t - T))) := rfl

/-- Closed-form optimal scalar state `x*(t) = x₀ (e^t + e^{2T - t}) / (1 + e^{2T})`. -/
@[expose] noncomputable def scalarLqrState (x₀ T t : ℝ) : ℝ :=
  x₀ * (Real.exp t + Real.exp (2 * T - t)) / (1 + Real.exp (2 * T))

/-- Definitional unfolding of `scalarLqrState`. -/
lemma scalarLqrState_def (x₀ T : ℝ) :
    scalarLqrState x₀ T =
      fun t ↦ x₀ * (Real.exp t + Real.exp (2 * T - t)) / (1 + Real.exp (2 * T)) := rfl

/-- Pointwise evaluation of `scalarLqrState`. -/
@[simp, grind =] lemma scalarLqrState_apply (x₀ T t : ℝ) :
    scalarLqrState x₀ T t =
      x₀ * (Real.exp t + Real.exp (2 * T - t)) / (1 + Real.exp (2 * T)) := rfl

/-- Closed-form optimal scalar control `u*(t) = x₀ (e^t - e^{2T - t}) / (1 + e^{2T})`. -/
@[expose] noncomputable def scalarLqrControl (x₀ T t : ℝ) : ℝ :=
  x₀ * (Real.exp t - Real.exp (2 * T - t)) / (1 + Real.exp (2 * T))

/-- Definitional unfolding of `scalarLqrControl`. -/
lemma scalarLqrControl_def (x₀ T : ℝ) :
    scalarLqrControl x₀ T =
      fun t ↦ x₀ * (Real.exp t - Real.exp (2 * T - t)) / (1 + Real.exp (2 * T)) := rfl

/-- Pointwise evaluation of `scalarLqrControl`. -/
@[simp, grind =] lemma scalarLqrControl_apply (x₀ T t : ℝ) :
    scalarLqrControl x₀ T t =
      x₀ * (Real.exp t - Real.exp (2 * T - t)) / (1 + Real.exp (2 * T)) := rfl

/-- Terminal condition `S(T) = 0` for `scalarLqrRiccati`. -/
@[grind =] theorem scalarLqrRiccati_terminal (T : ℝ) : scalarLqrRiccati T T = 0 := by
  simp [scalarLqrRiccati_apply]

/-- Continuity of `scalarLqrRiccati T` on all of `ℝ`. -/
theorem scalarLqrRiccati_continuous (T : ℝ) : Continuous (scalarLqrRiccati T) :=
  let hexp : Continuous fun t : ℝ ↦ Real.exp (2 * (t - T)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))
  (continuous_const.sub hexp).div (continuous_const.add hexp) fun _ ↦ by positivity

/-- Scalar Riccati ODE `-S'(t) = 1 - S(t)^2` for `scalarLqrRiccati T`. -/
theorem scalarLqrRiccati_hasDerivAt (T t : ℝ) :
    HasDerivAt (scalarLqrRiccati T) (-(1 - scalarLqrRiccati T t ^ 2)) t := by
  have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (2 * (τ - T))) (Real.exp (2 * (t - T)) * 2) t :=
    (Real.hasDerivAt_exp _).comp t (by simpa using ((hasDerivAt_id t).sub_const T).const_mul 2)
  have hden : 1 + Real.exp (2 * (t - T)) ≠ 0 := by positivity
  refine (((hasDerivAt_const t (1 : ℝ)).sub hexp).div ((hasDerivAt_const t (1 : ℝ)).add hexp)
    hden).congr_deriv ?_
  simp only [Pi.add_apply, Pi.sub_apply, scalarLqrRiccati_apply]; field_simp; ring

/-- Scalar feedback relation `u*(t) = -S(t) x*(t)`. -/
theorem scalarLqrControl_eq_neg_riccati_mul_state (x₀ T t : ℝ) :
    scalarLqrControl x₀ T t = -(scalarLqrRiccati T t) * scalarLqrState x₀ T t := by
  rw [scalarLqrControl_apply, scalarLqrRiccati_apply, scalarLqrState_apply,
    show Real.exp (2 * T) = Real.exp t * Real.exp (2 * T - t) by
      rw [← Real.exp_add, add_sub_cancel],
    show Real.exp (2 * (t - T)) = Real.exp t / Real.exp (2 * T - t) by
      rw [← Real.exp_sub]; congr 1; ring]
  have h1 := Real.exp_pos t; have h2 := Real.exp_pos (2 * T - t); field_simp; ring

/-- Initial condition `x*(0) = x₀` for `scalarLqrState`. -/
@[grind =] theorem scalarLqrState_initial (x₀ T : ℝ) : scalarLqrState x₀ T 0 = x₀ := by
  rw [scalarLqrState_apply, Real.exp_zero, sub_zero]
  have hden : 1 + Real.exp (2 * T) ≠ 0 := by positivity
  field_simp

/-- State differential equation `x*'(t) = u*(t)` for `scalarLqrState` and `scalarLqrControl`. -/
theorem scalarLqrState_hasDerivAt (x₀ T t : ℝ) :
    HasDerivAt (scalarLqrState x₀ T) (scalarLqrControl x₀ T t) t := by
  have hexp2 : HasDerivAt (fun τ : ℝ ↦ Real.exp (2 * T - τ)) (-Real.exp (2 * T - t)) t :=
    ((Real.hasDerivAt_exp (2 * T - t)).comp t
      ((hasDerivAt_const t (2 * T)).sub (hasDerivAt_id t))).congr_deriv (by ring)
  refine ((((Real.hasDerivAt_exp t).add hexp2).const_mul x₀).div_const
    (1 + Real.exp (2 * T))).congr_deriv ?_
  rw [scalarLqrControl_apply]; ring

private lemma scalarLqrState_continuous (x₀ T : ℝ) : Continuous (scalarLqrState x₀ T) :=
  continuous_iff_continuousAt.mpr fun t ↦ (scalarLqrState_hasDerivAt x₀ T t).continuousAt

private lemma scalarLqrControl_continuous (x₀ T : ℝ) : Continuous (scalarLqrControl x₀ T) :=
  (continuous_const.mul (Real.continuous_exp.sub
    (Real.continuous_exp.comp (continuous_const.sub continuous_id)))).div_const _

/-- Admissibility of the closed-form scalar LQR pair `(x*, u*)` on `[0, T]`. -/
theorem scalarLqr_isAdmissible {T : ℝ} (hT : 0 ≤ T) (x₀ : ℝ) :
    IsAdmissibleProcess scalarLqrDynamics scalarLqrRunningCost Set.univ 0 T x₀
      (scalarLqrState x₀ T) (scalarLqrControl x₀ T) := by
  have hx := scalarLqrState_continuous x₀ T; have hu := scalarLqrControl_continuous x₀ T
  refine isAdmissibleProcess_iff.mpr ⟨scalarLqrState_initial x₀ T, hx.continuousOn,
    fun _ _ ↦ mem_univ _, hu.continuousOn.aestronglyMeasurable measurableSet_Icc,
    (uIcc_of_le hT ▸ (hu.continuousOn : ContinuousOn _ (Icc 0 T))).intervalIntegrable,
    (uIcc_of_le hT ▸ ((continuous_const.mul ((hx.pow 2).add (hu.pow 2))).continuousOn :
      ContinuousOn _ (Icc 0 T))).intervalIntegrable, fun t _ ↦ ?_⟩
  simp_rw [scalarLqrDynamics_apply]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ scalarLqrState_hasDerivAt x₀ T s) (hu.intervalIntegrable 0 t),
    scalarLqrState_initial, add_sub_cancel]

private noncomputable def sA1 : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
private noncomputable def sB1 : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
private noncomputable def sS1 (T t : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := scalarLqrRiccati T t • 1

private lemma scalarLqr_isRiccatiSolution (T : ℝ) :
    IsRiccatiSolution sA1 sB1 sB1 sB1 (0 : Matrix (Fin 1) (Fin 1) ℝ) T (sS1 T) := by
  refine isRiccatiSolution_of_entrywise_hasDerivAt
    ((scalarLqrRiccati_continuous T).smul continuous_const).continuousOn
    (by ext i j; simp [sS1]) fun t _ i j ↦ ?_
  fin_cases i; fin_cases j; dsimp
  rw [show (fun τ ↦ sS1 T τ 0 0) = scalarLqrRiccati T from funext fun τ ↦ by simp [sS1]]
  exact (scalarLqrRiccati_hasDerivAt T t).congr_deriv (by simp [sA1, sB1, sS1, sq]; ring)

private lemma scalarLqr_lift_admissible {T : ℝ} (hT : 0 ≤ T) {x₀ : ℝ} {x u : ℝ → ℝ}
    (hadm : IsAdmissibleProcess scalarLqrDynamics scalarLqrRunningCost Set.univ 0 T x₀ x u) :
    IsAdmissibleProcess (lqrDynamics sA1 sB1) (lqrRunningCost sB1 sB1) Set.univ 0 T
      (fun _ ↦ x₀) (fun t _ ↦ x t) (fun t _ ↦ u t) := by
  rcases isAdmissibleProcess_iff.mp hadm with ⟨hx₀, hx_cont, -, hu_meas, hg_int, hf_int, hsol⟩
  let ι : ℝ →L[ℝ] (Fin 1 → ℝ) := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  refine isAdmissibleProcess_iff.mpr ⟨funext fun _ ↦ hx₀, continuousOn_pi.mpr fun _ ↦ hx_cont,
    fun _ _ ↦ mem_univ _, ι.continuous.comp_aestronglyMeasurable hu_meas, ?_, ?_, fun t ht ↦ ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT] at hg_int ⊢
    simpa [IntegrableOn, sA1, sB1, ι] using ι.integrable_comp hg_int
  · convert hf_int using 2 with t; simp [sB1, dotProduct]; ring
  · rw [show (∫ s in (0 : ℝ)..t, lqrDynamics sA1 sB1 s (fun _ ↦ x s) (fun _ ↦ u s)) =
        ∫ s in (0 : ℝ)..t, ι (u s) from intervalIntegral.integral_congr fun s _ ↦ by
      simp [sA1, sB1, ι]]
    have hcomm : ∫ s in (0 : ℝ)..t, ι (u s) = ι (∫ s in (0 : ℝ)..t, u s) :=
      ι.intervalIntegral_comp_comm (hg_int.mono_set (by
        rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2))
    rw [hcomm]; ext i; fin_cases i; simpa [ι] using hsol t ht

private lemma scalarLqr_cost_lift (T : ℝ) (x u : ℝ → ℝ) :
    lqrCost (0 : Matrix (Fin 1) (Fin 1) ℝ) sB1 sB1 T (fun t _ ↦ x t) (fun t _ ↦ u t) =
      scalarLqrCost T x u := by simp [lqrCost_apply, scalarLqrCost_apply, sB1, dotProduct, sq]

private lemma scalarLqr_closedLoopState_eq {T : ℝ} (hT : 0 ≤ T) (x₀ : ℝ) :
    EqOn (@lqrClosedLoopState (Fin 1) (Fin 1) _ _ _ sA1 sB1 sB1 (sS1 T) T hT
        continuousOn_const continuousOn_const continuousOn_const (fun _ _ ↦ Matrix.PosDef.one)
        ((scalarLqrRiccati_continuous T).smul continuous_const).continuousOn (fun _ ↦ x₀))
      (fun t _ ↦ scalarLqrState x₀ T t) (Icc 0 T) := by
  refine (lqrClosedLoopState_eqOn_of_eq_add_intervalIntegral hT (A := sA1) (B := sB1) (R := sB1)
    (S := sS1 T) continuousOn_const continuousOn_const continuousOn_const
    (fun _ _ ↦ Matrix.PosDef.one)
    ((scalarLqrRiccati_continuous T).smul continuous_const).continuousOn
    (continuousOn_pi.mpr fun _ ↦ (scalarLqrState_continuous x₀ T).continuousOn)
    fun t _ ↦ ?_).symm
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ scalarLqrState_hasDerivAt x₀ T s)
    ((scalarLqrControl_continuous x₀ T).intervalIntegrable 0 t)
  have hL : ContinuousLinearMap.pi (fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ)
      (∫ s in (0 : ℝ)..t, scalarLqrControl x₀ T s) = ∫ s in (0 : ℝ)..t,
        lqrClosedLoopMatrix sA1 sB1 sB1 (sS1 T) s *ᵥ (fun _ ↦ scalarLqrState x₀ T s) := by
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm _
      ((scalarLqrControl_continuous x₀ T).intervalIntegrable 0 t)]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_; ext i; fin_cases i
    simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.coe_id', id_eq, sA1, sB1, sS1,
      lqrClosedLoopMatrix_apply, lqrGain_apply, inv_one, one_mul, Matrix.transpose_one,
      zero_sub, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.neg_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [← neg_mul, ← scalarLqrControl_eq_neg_riccati_mul_state x₀ T s]
  ext i; have hval := congrFun hL i; fin_cases i
  simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.coe_id', id_eq] at hval
  rw [Pi.add_apply, ← hval, hftc, scalarLqrState_initial, add_sub_cancel]

/-- **Global optimality and uniqueness for the scalar LQR example (`ch8.tex:831-863`)**,
deduced from Theorem 3 (`lqr_feedback_law`) via lifting to `Fin 1`. -/
theorem scalarLqr_optimal {T : ℝ} (hT : 0 ≤ T) (x₀ : ℝ) {x u : ℝ → ℝ}
    (hadm : IsAdmissibleProcess scalarLqrDynamics scalarLqrRunningCost Set.univ 0 T x₀ x u) :
    scalarLqrCost T (scalarLqrState x₀ T) (scalarLqrControl x₀ T) ≤ scalarLqrCost T x u ∧
      (scalarLqrCost T x u = scalarLqrCost T (scalarLqrState x₀ T) (scalarLqrControl x₀ T) →
        EqOn x (scalarLqrState x₀ T) (Icc 0 T) ∧
          u =ᵐ[volume.restrict (Icc 0 T)] scalarLqrControl x₀ T) := by
  have hS := scalarLqr_isRiccatiSolution T
  have hlaw := lqr_feedback_law hT (A := sA1) (B := sB1) (Q := sB1) (R := sB1)
    (M := (0 : Matrix (Fin 1) (Fin 1) ℝ)) continuousOn_const continuousOn_const
    continuousOn_const continuousOn_const Matrix.isSymm_zero (fun _ _ ↦ Matrix.isSymm_one)
    (fun _ _ ↦ Matrix.PosDef.one) hS (scalarLqr_lift_admissible hT hadm)
  let x_star := lqrClosedLoopState sA1 sB1 sB1 (sS1 T) hT continuousOn_const continuousOn_const
    continuousOn_const (fun _ _ ↦ Matrix.PosDef.one) (isRiccatiSolution_iff.mp hS).1
    (fun _ ↦ x₀)
  let u_star := lqrClosedLoopControl sB1 sB1 (sS1 T) x_star
  have hx_eq : EqOn x_star (fun t _ ↦ scalarLqrState x₀ T t) (Icc 0 T) :=
    scalarLqr_closedLoopState_eq hT x₀
  have hu_eq : EqOn u_star (fun t _ ↦ scalarLqrControl x₀ T t) (Icc 0 T) := fun t ht ↦ by
    ext i; fin_cases i; simp only [u_star, lqrClosedLoopControl_apply, lqrGain_apply, sB1, sS1,
      inv_one, Matrix.transpose_one, one_mul, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.neg_apply,
      Pi.smul_apply, smul_eq_mul, hx_eq ht]
    rw [← neg_mul]; exact (scalarLqrControl_eq_neg_riccati_mul_state x₀ T t).symm
  have hcost_star : lqrCost 0 sB1 sB1 T x_star u_star =
      scalarLqrCost T (scalarLqrState x₀ T) (scalarLqrControl x₀ T) := by
    rw [← scalarLqr_cost_lift]
    simp only [lqrCost_apply, Matrix.zero_mulVec, dotProduct_zero, mul_zero, zero_add]
    congr 1; refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hT] at ht; simp only [sB1, Matrix.one_mulVec, dotProduct, Fin.sum_univ_one]
    rw [congrFun (hx_eq ht) 0, congrFun (hu_eq ht) 0]
  rw [hcost_star, scalarLqr_cost_lift] at hlaw
  refine ⟨hlaw.1, fun heq ↦ ?_⟩
  rcases hlaw.2 heq with ⟨hx_u, hu_u⟩
  refine ⟨fun t ht ↦ (congrFun (hx_u ht) 0).trans (congrFun (hx_eq ht) 0), ?_⟩
  filter_upwards [hu_u, ae_restrict_mem measurableSet_Icc] with t htu ht
  exact (congrFun htu 0).trans (congrFun (hu_eq ht) 0)

/-- Exact optimal cost `(1 / 2) * x₀^2 * (1 - exp(-2T)) / (1 + exp(-2T))` for the scalar LQR
problem (`ch8.tex:831-863`), obtained from the Riccati completion-of-squares identity. -/
theorem scalarLqr_optimal_cost {T : ℝ} (hT : 0 ≤ T) (x₀ : ℝ) :
    scalarLqrCost T (scalarLqrState x₀ T) (scalarLqrControl x₀ T) =
      (1 / 2 : ℝ) * x₀ ^ 2 * (1 - Real.exp (-2 * T)) / (1 + Real.exp (-2 * T)) := by
  have hcs := lqrCost_eq_completion_of_squares hT (A := sA1) (B := sB1) (Q := sB1) (R := sB1)
    (M := (0 : Matrix (Fin 1) (Fin 1) ℝ)) continuousOn_const continuousOn_const
    continuousOn_const continuousOn_const Matrix.isSymm_zero (fun _ _ ↦ Matrix.isSymm_one)
    (fun _ _ ↦ Matrix.PosDef.one) (scalarLqr_isRiccatiSolution T)
    (scalarLqr_lift_admissible hT (scalarLqr_isAdmissible hT x₀))
  rw [show (∫ t in (0 : ℝ)..T, ((fun _ : Fin 1 ↦ scalarLqrControl x₀ T t) +
        lqrGain sB1 sB1 (sS1 T) t *ᵥ (fun _ ↦ scalarLqrState x₀ T t)) ⬝ᵥ
        (sB1 t *ᵥ ((fun _ ↦ scalarLqrControl x₀ T t) +
        lqrGain sB1 sB1 (sS1 T) t *ᵥ (fun _ ↦ scalarLqrState x₀ T t)))) = 0 by
      rw [show (∫ t in (0 : ℝ)..T, _) = ∫ _ in (0 : ℝ)..T, (0 : ℝ) from
        intervalIntegral.integral_congr fun t _ ↦ by
          simp only [sB1, sS1, lqrGain_apply, inv_one, Matrix.transpose_one, one_mul,
            Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Fin.sum_univ_one, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul, scalarLqrControl_eq_neg_riccati_mul_state x₀ T t]
          ring, intervalIntegral.integral_zero],
    show (1 / 2 : ℝ) * ((fun _ : Fin 1 ↦ x₀) ⬝ᵥ (sS1 T 0 *ᵥ fun _ ↦ x₀)) =
        (1 / 2 : ℝ) * x₀ ^ 2 * scalarLqrRiccati T 0 by
      simp only [sS1, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
        dotProduct, Fin.sum_univ_one]; ring,
    mul_zero, add_zero, scalarLqr_cost_lift, scalarLqrRiccati_apply,
    show (2 : ℝ) * (0 - T) = -2 * T by ring] at hcs
  rw [hcs]; ring

end ScalarLQR

/-! ### Post hoc truncation counterexample (§1.7) -/

section PostHocTruncation

/-- Post hoc clipped control `u^{clip}(t) = clamp_{[-1, 1]}(u_hat(t))` obtained by clamping the
unconstrained scalar LQR optimal control for `T = 1, x₀ = 2` (`ch8.tex:364`). -/
@[expose] noncomputable def postHocClippedControl (t : ℝ) : ℝ :=
  clampInterval (-1) 1 (scalarLqrControl 2 1 t)

/-- Definitional unfolding of `postHocClippedControl`. -/
lemma postHocClippedControl_def :
    postHocClippedControl = fun t ↦ clampInterval (-1) 1 (scalarLqrControl 2 1 t) := rfl

/-- Pointwise evaluation of `postHocClippedControl`. -/
@[simp, grind =] lemma postHocClippedControl_apply (t : ℝ) :
    postHocClippedControl t = clampInterval (-1) 1 (scalarLqrControl 2 1 t) := rfl

/-- State trajectory `x^{clip}(t) = 2 + ∫₀ᵗ u^{clip}(s) ds` induced by `postHocClippedControl`. -/
@[expose] noncomputable def postHocClippedState (t : ℝ) : ℝ :=
  2 + ∫ s in (0 : ℝ)..t, postHocClippedControl s

/-- Definitional unfolding of `postHocClippedState`. -/
lemma postHocClippedState_def :
    postHocClippedState = fun t ↦ 2 + ∫ s in (0 : ℝ)..t, postHocClippedControl s := rfl

/-- Pointwise evaluation of `postHocClippedState`. -/
@[simp, grind =] lemma postHocClippedState_apply (t : ℝ) :
    postHocClippedState t = 2 + ∫ s in (0 : ℝ)..t, postHocClippedControl s := rfl

private lemma postHocClippedControl_continuous : Continuous postHocClippedControl :=
  continuous_const.min (continuous_const.max (scalarLqrControl_continuous 2 1))

private lemma scalarLqrControl_two_one_zero_lt : scalarLqrControl 2 1 0 < -1 := by
  rw [scalarLqrControl_apply, Real.exp_zero, mul_one, sub_zero]
  have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have he2 : (4 : ℝ) < Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
  rw [div_lt_iff₀ (by positivity)]; linarith

private lemma intervalIntegral_pos_of_continuousOn_nonneg_of_pos {f : ℝ → ℝ} {a b c : ℝ}
    (hab : a < b) (hf_cont : ContinuousOn f (Icc a b)) (hf_nn : ∀ t ∈ Icc a b, 0 ≤ f t)
    (hc : c ∈ Icc a b) (hfc : 0 < f c) : 0 < ∫ t in a..b, f t := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hf_cont c hc (f c / 2) (half_pos hfc)
  let u := max a (c - δ / 2); let v := min b (c + δ / 2)
  have huv : u < v :=
    lt_min (max_lt hab (by linarith [hc.2])) (max_lt (by linarith [hc.1]) (by linarith))
  have hau : a ≤ u := le_max_left a _; have hvb : v ≤ b := min_le_left b _
  have hf_int : IntervalIntegrable f volume a b :=
    (uIcc_of_le hab.le ▸ hf_cont).intervalIntegrable
  have hsub : ∀ x y, a ≤ x → x ≤ y → y ≤ b → IntervalIntegrable f volume x y :=
    fun x y hax hxy hyb ↦ hf_int.mono_set (by
      rw [uIcc_of_le hxy, uIcc_of_le hab.le]; exact Icc_subset_Icc hax hyb)
  have h1 : 0 ≤ ∫ t in a..u, f t :=
    intervalIntegral.integral_nonneg hau fun t ht ↦ hf_nn t ⟨ht.1, ht.2.trans (huv.le.trans hvb)⟩
  have h3 : 0 ≤ ∫ t in v..b, f t :=
    intervalIntegral.integral_nonneg hvb fun t ht ↦ hf_nn t ⟨(hau.trans huv.le).trans ht.1, ht.2⟩
  have h2 : (v - u) * (f c / 2) ≤ ∫ t in u..v, f t := by
    simpa [smul_eq_mul] using intervalIntegral.integral_mono_on huv.le intervalIntegrable_const
      (hsub u v hau huv.le hvb) fun t ht ↦ by
        have hball := hδ t ⟨hau.trans ht.1, ht.2.trans hvb⟩ <| by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith [le_max_right a (c - δ / 2), ht.1],
            by linarith [min_le_right b (c + δ / 2), ht.2]⟩
        rw [Real.dist_eq, abs_lt] at hball; linarith
  have hmid : 0 < (v - u) * (f c / 2) := mul_pos (sub_pos.mpr huv) (half_pos hfc)
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hsub a v le_rfl (hau.trans huv.le) hvb) (hsub v b (hau.trans huv.le) hvb le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals (hsub a u le_rfl hau (huv.le.trans hvb))
      (hsub u v hau huv.le hvb)]
  linarith

/-- The unconstrained scalar LQR optimum `u_hat = scalarLqrControl 2 1` violates the control
constraint `[-1, 1]` at `t = 0` (`ch8.tex:363`). -/
theorem postHocUnconstrainedControl_violates_bounds :
    ¬ ∀ t ∈ Icc (0 : ℝ) 1, scalarLqrControl 2 1 t ∈ Icc (-1 : ℝ) 1 := fun h ↦ by
  linarith [(h 0 ⟨le_rfl, zero_le_one⟩).1, scalarLqrControl_two_one_zero_lt]

/-- Admissibility of the post hoc truncated pair `(x^{clip}, u^{clip})` on `[0, 1]` with box
constraint `[-1, 1]` (`ch8.tex:364`). -/
theorem postHocClippedControl_isAdmissible :
    IsAdmissibleProcess scalarLqrDynamics scalarLqrRunningCost (Icc (-1 : ℝ) 1) 0 1 2
      postHocClippedState postHocClippedControl := by
  have hx_full : Continuous postHocClippedState := continuous_const.add
    (intervalIntegral.continuous_primitive (fun a b ↦
      postHocClippedControl_continuous.intervalIntegrable a b) 0)
  refine isAdmissibleProcess_iff.mpr ⟨by simp [postHocClippedState_apply], hx_full.continuousOn,
    fun t _ ↦ clampInterval_mem_Icc (by norm_num) _,
    postHocClippedControl_continuous.continuousOn.aestronglyMeasurable measurableSet_Icc,
    postHocClippedControl_continuous.intervalIntegrable 0 1,
    (continuous_const.mul ((hx_full.pow 2).add
      (postHocClippedControl_continuous.pow 2))).intervalIntegrable 0 1, fun _ _ ↦ rfl⟩

/-- **Failure of post hoc truncation (`ch8.tex:358-380`)**: for the scalar LQR problem with
`T = 1`, `x₀ = 2`, and control constraint `[-1, 1]`, the post hoc clamped control `u^{clip}` is
strictly suboptimal: there exists an admissible control in `[-1, 1]` with strictly lower cost. -/
theorem postHocClippedControl_not_optimal :
    ∃ x_alt u_alt : ℝ → ℝ,
      IsAdmissibleProcess scalarLqrDynamics scalarLqrRunningCost (Icc (-1 : ℝ) 1) 0 1 2
        x_alt u_alt ∧
      scalarLqrCost 1 x_alt u_alt <
        scalarLqrCost 1 postHocClippedState postHocClippedControl := by
  let u_hat := scalarLqrControl 2 1; let x_hat := scalarLqrState 2 1
  let u_clip := postHocClippedControl; let x_clip := postHocClippedState
  let lmd_clip : ℝ → ℝ := fun t ↦ ∫ s in t..(1 : ℝ), x_clip s
  let δu : ℝ → ℝ := fun t ↦ -(1 + u_clip t); let δx : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, δu s
  have hu_hat1 : u_hat 1 = 0 := by simp [u_hat, scalarLqrControl_apply]; norm_num
  have hu_hat_nonpos : ∀ t ∈ Icc (0 : ℝ) 1, u_hat t ≤ 0 := fun t ht ↦
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
      (sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith [ht.2])))) (by positivity)
  have hu_hat_le_clip : ∀ t ∈ Icc (0 : ℝ) 1, u_hat t ≤ u_clip t := fun t ht ↦ by
    rw [show u_clip t = min 1 (max (-1) (u_hat t)) by rfl,
      min_eq_right (max_le (by norm_num) ((hu_hat_nonpos t ht).trans zero_le_one))]
    exact le_max_right _ _
  have hu_clip_eq_hat : ∀ t ∈ Icc (0 : ℝ) 1, -1 < u_clip t → u_clip t = u_hat t :=
    fun t ht hgt ↦ by
      have hnot : ¬ u_hat t ≤ -1 := fun hle ↦
        hgt.ne' ((clampInterval_eq_left_iff (by norm_num : (-1 : ℝ) < 1)).mpr hle)
      push Not at hnot
      exact clampInterval_of_mem (by norm_num) ⟨hnot.le, (hu_hat_nonpos t ht).trans zero_le_one⟩
  have hx_clip_cont : Continuous x_clip := continuous_const.add
    (intervalIntegral.continuous_primitive (fun a b ↦
      postHocClippedControl_continuous.intervalIntegrable a b) 0)
  have hx_diff : ∀ t : ℝ, x_clip t - x_hat t = ∫ s in (0 : ℝ)..t, (u_clip s - u_hat s) :=
    fun t ↦ by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ scalarLqrState_hasDerivAt 2 1 s)
        ((scalarLqrControl_continuous 2 1).intervalIntegrable 0 t)
      rw [scalarLqrState_initial] at h
      rw [intervalIntegral.integral_sub (postHocClippedControl_continuous.intervalIntegrable 0 t)
        ((scalarLqrControl_continuous 2 1).intervalIntegrable 0 t)]
      dsimp only [x_clip, postHocClippedState, u_clip]; linarith
  have hx_le : ∀ t ∈ Icc (0 : ℝ) 1, x_hat t ≤ x_clip t := fun t ht ↦ by
    rw [← sub_nonneg, hx_diff t]
    exact intervalIntegral.integral_nonneg ht.1 fun s hs ↦
      sub_nonneg.mpr (hu_hat_le_clip s ⟨hs.1, hs.2.trans ht.2⟩)
  have hx_lt : ∀ t ∈ Ioc (0 : ℝ) 1, x_hat t < x_clip t := fun t ht ↦ by
    rw [← sub_pos, hx_diff t]
    refine intervalIntegral_pos_of_continuousOn_nonneg_of_pos ht.1
      (postHocClippedControl_continuous.sub (scalarLqrControl_continuous 2 1)).continuousOn
      (fun s hs ↦ sub_nonneg.mpr (hu_hat_le_clip s ⟨hs.1, hs.2.trans ht.2⟩)) ⟨le_rfl, ht.1.le⟩ ?_
    have h0 : u_clip 0 = -1 := (clampInterval_eq_left_iff (by norm_num : (-1 : ℝ) < 1)).mpr
      scalarLqrControl_two_one_zero_lt.le
    rw [h0]; linarith [scalarLqrControl_two_one_zero_lt]
  have hlmd_hat : ∀ t : ℝ, -u_hat t = ∫ s in t..(1 : ℝ), x_hat s := fun t ↦ by
    have hd : ∀ s : ℝ, HasDerivAt (fun τ ↦ -u_hat τ) (-x_hat s) s := fun s ↦ by
      have h2 := ((Real.hasDerivAt_exp (2 * 1 - s)).comp s
        ((hasDerivAt_const s (2 * 1 : ℝ)).sub (hasDerivAt_id s))).congr_deriv
        (show Real.exp (2 * 1 - s) * (0 - 1) = -Real.exp (2 * 1 - s) by ring)
      refine ((((Real.hasDerivAt_exp s).sub h2).const_mul (2 : ℝ)).div_const
        (1 + Real.exp (2 * 1))).neg.congr_deriv (by simp [x_hat, scalarLqrState_apply])
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t) (b := 1)
      (fun s _ ↦ hd s) ((scalarLqrState_continuous 2 1).neg.intervalIntegrable t 1)
    rw [intervalIntegral.integral_neg, hu_hat1] at hftc; linarith
  have hlmd_gt : ∀ t ∈ Ico (0 : ℝ) 1, -u_hat t < lmd_clip t := fun t ht ↦ by
    rw [← sub_pos, hlmd_hat t, ← intervalIntegral.integral_sub
      (hx_clip_cont.intervalIntegrable t 1)
      ((scalarLqrState_continuous 2 1).intervalIntegrable t 1)]
    exact intervalIntegral_pos_of_continuousOn_nonneg_of_pos ht.2
      (hx_clip_cont.sub (scalarLqrState_continuous 2 1)).continuousOn
      (fun s hs ↦ sub_nonneg.mpr (hx_le s ⟨ht.1.trans hs.1, hs.2⟩))
      ⟨ht.2.le, le_rfl⟩ (sub_pos.mpr (hx_lt 1 ⟨zero_lt_one, le_rfl⟩))
  have hlmd_cont : Continuous lmd_clip := by
    rw [show lmd_clip = fun t ↦ -(∫ s in (1 : ℝ)..t, x_clip s) from
      funext fun t ↦ intervalIntegral.integral_symm _ _]
    exact (intervalIntegral.continuous_primitive (fun a b ↦
      hx_clip_cont.intervalIntegrable (μ := volume) a b) 1).neg
  have hf_cont : Continuous (fun t ↦ (lmd_clip t + u_clip t) * δu t) :=
    (hlmd_cont.add postHocClippedControl_continuous).mul
      ((continuous_const.add postHocClippedControl_continuous).neg)
  have hf_nonpos : ∀ t ∈ Icc (0 : ℝ) 1, (lmd_clip t + u_clip t) * δu t ≤ 0 := fun t ht ↦ by
    rcases eq_or_lt_of_le (clampInterval_mem_Icc (by norm_num : (-1 : ℝ) ≤ 1) (u_hat t)).1 with
      hleft | hgt
    · have hu_eq : u_clip t = -1 := hleft.symm
      dsimp only [δu]; rw [hu_eq]; norm_num
    · have hgt' : -1 < u_clip t := hgt
      rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · rw [show lmd_clip 1 = 0 by simp [lmd_clip], hu_clip_eq_hat 1 ht hgt', hu_hat1,
          add_zero, zero_mul]
      · exact mul_nonpos_of_nonneg_of_nonpos
          (by rw [hu_clip_eq_hat t ht hgt']; linarith [hlmd_gt t ⟨ht.1, ht1⟩])
          (by dsimp only [δu]; linarith)
  obtain ⟨δc, hδc_pos, hδc⟩ := Metric.continuousAt_iff.mp
    ((scalarLqrControl_continuous 2 1).continuousAt (x := 1)) (1 / 2) (by norm_num)
  let c : ℝ := max (1 / 2) (1 - δc / 2)
  have hc_mem : c ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_max_of_lt_left (by norm_num), max_lt (by norm_num) (by linarith)⟩
  have huc_gt : -1 < u_clip c := by
    have hball := hδc (x := c) <| by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_max_right (1 / 2) (1 - δc / 2)], by linarith [hc_mem.2]⟩
    change |u_hat c - u_hat 1| < 1 / 2 at hball; rw [hu_hat1, sub_zero, abs_lt] at hball
    linarith [hu_hat_le_clip c (Ioo_subset_Icc_self hc_mem)]
  have hfc_neg : (lmd_clip c + u_clip c) * δu c < 0 :=
    mul_neg_of_pos_of_neg (by
      rw [hu_clip_eq_hat c (Ioo_subset_Icc_self hc_mem) huc_gt]
      linarith [hlmd_gt c ⟨hc_mem.1.le, hc_mem.2⟩]) (by dsimp only [δu]; linarith)
  let D : ℝ := ∫ t in (0 : ℝ)..1, (lmd_clip t + u_clip t) * δu t
  have hD_neg : D < 0 := neg_pos.mp <| by
    rw [show -D = ∫ t in (0 : ℝ)..1, -((lmd_clip t + u_clip t) * δu t) by
      rw [intervalIntegral.integral_neg]]
    exact intervalIntegral_pos_of_continuousOn_nonneg_of_pos zero_lt_one
      hf_cont.neg.continuousOn (fun t ht ↦ neg_nonneg.mpr (hf_nonpos t ht))
      (Ioo_subset_Icc_self hc_mem) (neg_pos.mpr hfc_neg)
  have hδu_cont : Continuous δu := (continuous_const.add postHocClippedControl_continuous).neg
  have hδx_cont : Continuous δx := intervalIntegral.continuous_primitive
    (fun a b ↦ hδu_cont.intervalIntegrable a b) 0
  let Q : ℝ := (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, (δx t ^ 2 + δu t ^ 2)
  have hQ_nn : 0 ≤ Q := mul_nonneg (by norm_num)
    (intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ by positivity)
  let ε : ℝ := min (1 / 2 : ℝ) ((-D) / (2 * (Q + 1)))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (neg_pos.mpr hD_neg) (by positivity))
  have hε_Q : ε * Q ≤ (-D) / 2 := calc
    ε * Q ≤ ((-D) / (2 * (Q + 1))) * (Q + 1) := mul_le_mul (min_le_right _ _) (by linarith) hQ_nn
      (div_nonneg (neg_pos.mpr hD_neg).le (by positivity))
    _ = (-D) / 2 := by field_simp [show Q + 1 ≠ 0 by linarith]
  let u_alt := fun t ↦ u_clip t + ε * δu t; let x_alt := fun t ↦ x_clip t + ε * δx t
  have hu_alt_cont : Continuous u_alt :=
    postHocClippedControl_continuous.add (continuous_const.mul hδu_cont)
  have hx_alt_cont : Continuous x_alt := hx_clip_cont.add (continuous_const.mul hδx_cont)
  have hadm_alt : IsAdmissibleProcess scalarLqrDynamics scalarLqrRunningCost (Icc (-1 : ℝ) 1)
      0 1 2 x_alt u_alt := by
    refine isAdmissibleProcess_iff.mpr ⟨by simp [x_alt, x_clip, postHocClippedState_apply, δx],
      hx_alt_cont.continuousOn, fun t _ ↦ ?_,
      hu_alt_cont.continuousOn.aestronglyMeasurable measurableSet_Icc,
      hu_alt_cont.intervalIntegrable 0 1,
      (continuous_const.mul ((hx_alt_cont.pow 2).add (hu_alt_cont.pow 2))).intervalIntegrable 0 1,
      fun t _ ↦ ?_⟩
    · rw [show u_alt t = (1 - ε) * u_clip t + ε * (-1) by simp [u_alt, δu]; ring]
      exact convex_Icc (-1 : ℝ) 1 (clampInterval_mem_Icc (by norm_num) (u_hat t)) (by norm_num)
        (by linarith [min_le_left (1 / 2 : ℝ) ((-D) / (2 * (Q + 1)))]) hε_pos.le (by ring)
    · have hint := intervalIntegral.integral_add
        (postHocClippedControl_continuous.intervalIntegrable (μ := volume) 0 t)
        ((hδu_cont.const_mul ε).intervalIntegrable (μ := volume) 0 t)
      have hsmul := intervalIntegral.integral_const_mul (μ := volume) (a := 0) (b := t) ε δu
      simp only [scalarLqrDynamics_apply, u_alt] at hint ⊢
      rw [hint, hsmul]; dsimp only [x_alt, x_clip, postHocClippedState, δx]; ring
  have hibp : ∫ t in (0 : ℝ)..1, x_clip t * δx t = ∫ t in (0 : ℝ)..1, lmd_clip t * δu t := by
    have hlmd_deriv : ∀ t : ℝ, HasDerivAt lmd_clip (-x_clip t) t := fun t ↦
      intervalIntegral.integral_hasDerivAt_left
        (hx_clip_cont.intervalIntegrable (μ := volume) t 1)
        (hx_clip_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hx_clip_cont.continuousAt
    have hδx_deriv : ∀ t : ℝ, HasDerivAt δx (δu t) t := fun t ↦
      intervalIntegral.integral_hasDerivAt_right (hδu_cont.intervalIntegrable (μ := volume) 0 t)
        (hδu_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hδu_cont.continuousAt
    have h1_int : IntervalIntegrable (fun t ↦ -x_clip t * δx t) volume 0 1 :=
      (hx_clip_cont.neg.mul hδx_cont).intervalIntegrable 0 1
    have h2_int : IntervalIntegrable (fun t ↦ lmd_clip t * δu t) volume 0 1 :=
      (hlmd_cont.mul hδu_cont).intervalIntegrable 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t (_ : t ∈ uIcc (0 : ℝ) 1) ↦ (hlmd_deriv t).mul (hδx_deriv t)) (h1_int.add h2_int)
    simp only [Pi.mul_apply] at hftc
    rw [show lmd_clip 1 = 0 by simp [lmd_clip], show δx 0 = 0 by simp [δx],
      zero_mul, mul_zero, sub_zero, intervalIntegral.integral_add h1_int h2_int] at hftc
    simp only [neg_mul, intervalIntegral.integral_neg] at hftc; linarith
  have hdiff : scalarLqrCost 1 x_alt u_alt - scalarLqrCost 1 x_clip u_clip =
      ε * D + ε ^ 2 * Q := by
    have ha_int : IntervalIntegrable (fun t ↦ x_alt t ^ 2 + u_alt t ^ 2) volume 0 1 :=
      ((hx_alt_cont.pow 2).add (hu_alt_cont.pow 2)).intervalIntegrable 0 1
    have hc_int : IntervalIntegrable (fun t ↦ x_clip t ^ 2 + u_clip t ^ 2) volume 0 1 :=
      ((hx_clip_cont.pow 2).add (postHocClippedControl_continuous.pow 2)).intervalIntegrable 0 1
    have hcx_int : IntervalIntegrable (fun t ↦ x_clip t * δx t) volume 0 1 :=
      (hx_clip_cont.mul hδx_cont).intervalIntegrable 0 1
    have hcu_int : IntervalIntegrable (fun t ↦ u_clip t * δu t) volume 0 1 :=
      (postHocClippedControl_continuous.mul hδu_cont).intervalIntegrable 0 1
    have hlu_int : IntervalIntegrable (fun t ↦ lmd_clip t * δu t) volume 0 1 :=
      (hlmd_cont.mul hδu_cont).intervalIntegrable 0 1
    have hq_int : IntervalIntegrable (fun t ↦ δx t ^ 2 + δu t ^ 2) volume 0 1 :=
      ((hδx_cont.pow 2).add (hδu_cont.pow 2)).intervalIntegrable 0 1
    have hcost_eq : scalarLqrCost 1 x_alt u_alt - scalarLqrCost 1 x_clip u_clip =
        (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1,
          (2 * ε * (x_clip t * δx t + u_clip t * δu t) + ε ^ 2 * (δx t ^ 2 + δu t ^ 2)) := by
      simp only [scalarLqrCost_apply]
      rw [← mul_sub, ← intervalIntegral.integral_sub ha_int hc_int]
      congr 1; exact intervalIntegral.integral_congr fun t _ ↦ by dsimp [x_alt, u_alt]; ring
    rw [hcost_eq, intervalIntegral.integral_add ((hcx_int.add hcu_int).const_mul _)
        (hq_int.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_add hcx_int hcu_int, hibp,
      ← intervalIntegral.integral_add hlu_int hcu_int,
      show (∫ t in (0 : ℝ)..1, (lmd_clip t * δu t + u_clip t * δu t)) = D from
        intervalIntegral.integral_congr fun t _ ↦ by ring]
    dsimp only [Q]; ring
  exact ⟨x_alt, u_alt, hadm_alt, by
    have hneg := mul_neg_of_pos_of_neg hε_pos (by linarith : D + ε * Q < 0)
    rw [show ε * (D + ε * Q) = ε * D + ε ^ 2 * Q by ring] at hneg; linarith⟩

end PostHocTruncation

end Papers.arxiv_2604_05882
