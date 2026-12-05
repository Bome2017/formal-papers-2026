module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nawaf Bou-Rabee, Sonja Cox, Roy Schieven,
   "On couplings for kinetic Langevin diffusions", arXiv:2605.31088v1,
   https://arxiv.org/abs/2605.31088v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.LinearQuadraticGaussian.LinearItoSDE
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2605_31088.KineticLangevinSDE.PathLaw
public import Papers.arxiv_2605_31088.KineticLangevinSDE.StrongSolutionAndLaw
public import Papers.arxiv_2605_31088.KineticLangevinSDE.TransitionSemigroup
public import Papers.arxiv_2605_31088.Preliminaries

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Transverse Ornstein--Uhlenbeck Projection Process and Pathwise Coupling Identity

Transverse projection matrix `qProjMatrix` ($P_Q(x, v) = x - \lambda_-^{-1} v$), auxiliary
Ornstein--Uhlenbeck process `qProcess` ($Q_t = X_t - \lambda_-^{-1} V_t$), coupled position Itô
SDE, fixed-time Gaussian marginal laws under both strong solutions and `kineticLangevinPathLaw`,
exact total variation formulas for $Q_t$ in both the positive-stiffness ($\alpha > 0$) and
free-particle ($\alpha = 0$) regimes, pathwise position decay under synchronous $Q$-projection,
and concrete non-vacuity witnesses for `arXiv:2605.31088`. All results are proved under standard
Lean axioms.

## Main declarations

* `qProjMatrix`, `qProcess`, `qProcess_eq_zero_iff`: transverse projection onto
  $x - \lambda_-^{-1} v$ and characterization of the $\lambda_-$-eigenspace.
* `isLinearItoSDESolution_qProcess`, `isLinearItoSDESolution_posProcess`: autonomous linear Itô
  SDE for $Q_t$ and coupled linear ODE/Itô equation for $X_t$.
* `qProcessVar`, `qProcessVar_pos`, `hasLaw_qProcess_eval`,
  `hasLaw_qProjMatrix_kineticLangevinPathLaw`, `map_qProjMatrix_kineticLangevinPathLaw`:
  exact Gaussian marginal laws of $Q_t$ and $P_Q \eta(t)$.
* `dTV_qProcess_eq_of_pos`, `dTV_qProcess_eq_of_zero`: exact Gaussian total variation formulas
  for $Q_t$ when $\alpha > 0$ and when $\alpha = 0$.
* `pos_sub_eq_of_qProcess_eq`: pathwise exponential contraction of $\Delta X_t$ whenever two
  continuous trajectories agree in $Q$-projection.
* `exists_kineticLangevin_nonvacuity_witness`: concrete witnesses on `PhaseSpace 1` in both the
  positive-stiffness and free-particle regimes.

## Source correspondence

* `Paper_BouRabeeCoxSchieven.tex`
  (`\label{sec: non-optimality Markovian couplings}`):
  `\eqref{eq:dQ_SDE}`, `\eqref{eq:dX_SDE}`, `\eqref{eq: Q_asOU}`, `\eqref{eq: TV distance Q_t}`,
  `\eqref{eq: TV distance Q_t (alpha=0)}`, `\eqref{eq:dX_dQ_group}`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Finset Matrix TauCeti TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2605_31088

section AuxiliaryQProcess

/-- Projection matrix $P_Q = \begin{pmatrix} I_d & -\lambda_-^{-1} I_d \end{pmatrix}$ mapping
$(x, v) \in \mathrm{PhaseSpace}\ d$ to $x - \lambda_-^{-1} v \in \mathbb{R}^d$. -/
def qProjMatrix (d : ℕ) (α γ : ℝ) : Matrix (Fin d) (Fin d ⊕ Fin d) ℝ :=
  Matrix.of fun i j ↦ match j with
    | Sum.inl k => if i = k then 1 else 0
    | Sum.inr k => if i = k then -(lambdaMinus α γ)⁻¹ else 0

theorem qProjMatrix_def (d : ℕ) (α γ : ℝ) :
    qProjMatrix d α γ =
      Matrix.of fun i j ↦ match j with
        | Sum.inl k => if i = k then 1 else 0
        | Sum.inr k => if i = k then -(lambdaMinus α γ)⁻¹ else 0 := by
  rfl

/-- Auxiliary Ornstein--Uhlenbeck process $Q_t = X_t - \lambda_-^{-1} V_t$ measuring the
component transverse to the $\lambda_-$-eigenspace. -/
def qProcess {d : ℕ} {Ω : Type*} (α γ : ℝ) (Z : ℝ≥0 → Ω → PhaseSpace d) :
    ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) :=
  fun t ω ↦ posPart (Z t ω) - (lambdaMinus α γ)⁻¹ • velPart (Z t ω)

theorem qProcess_def {d : ℕ} {Ω : Type*} (α γ : ℝ) (Z : ℝ≥0 → Ω → PhaseSpace d) :
    qProcess α γ Z = fun t ω ↦ posPart (Z t ω) - (lambdaMinus α γ)⁻¹ • velPart (Z t ω) := by
  rfl

@[simp] theorem qProcess_apply {d : ℕ} {Ω : Type*} (α γ : ℝ) (Z : ℝ≥0 → Ω → PhaseSpace d)
    (t : ℝ≥0) (ω : Ω) :
    qProcess α γ Z t ω = posPart (Z t ω) - (lambdaMinus α γ)⁻¹ • velPart (Z t ω) := by
  rfl

@[simp] theorem qProjMatrix_toEuclideanLin (d : ℕ) (α γ : ℝ) (z : PhaseSpace d) :
    (qProjMatrix d α γ).toEuclideanLin z =
      posPart z - (lambdaMinus α γ)⁻¹ • velPart z := by
  ext i
  simp only [qProjMatrix, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_sum_type, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, PiLp.sub_apply, PiLp.smul_apply, posPart_apply, velPart_apply,
    smul_eq_mul, Finset.mem_univ, ↓reduceIte]
  ring

theorem qProcess_eq_toEuclideanLin {d : ℕ} {Ω : Type*} (α γ : ℝ)
    (Z : ℝ≥0 → Ω → PhaseSpace d) (t : ℝ≥0) (ω : Ω) :
    qProcess α γ Z t ω = (qProjMatrix d α γ).toEuclideanLin (Z t ω) :=
  (qProjMatrix_toEuclideanLin d α γ (Z t ω)).symm

/-- $Q_t = 0$ if and only if $\lambda_- X_t - V_t = 0$, i.e., $Z_t$ lies in the
$\lambda_-$-eigenspace of the drift matrix. -/
theorem qProcess_eq_zero_iff {d : ℕ} {Ω : Type*} {α γ : ℝ} (hγ : 0 < γ)
    (Z : ℝ≥0 → Ω → PhaseSpace d) (t : ℝ≥0) (ω : Ω) :
    qProcess α γ Z t ω = 0 ↔ lambdaMinus α γ • posPart (Z t ω) - velPart (Z t ω) = 0 := by
  have hμ : lambdaMinus α γ ≠ 0 := (lambdaMinus_neg hγ).ne
  constructor
  · intro h
    have hsm : lambdaMinus α γ • qProcess α γ Z t ω = 0 := by rw [h, smul_zero]
    rwa [qProcess_apply, smul_sub, smul_smul, mul_inv_cancel₀ hμ, one_smul] at hsm
  · intro h
    have hsm : (lambdaMinus α γ)⁻¹ • (lambdaMinus α γ • posPart (Z t ω) - velPart (Z t ω)) =
        0 := by rw [h, smul_zero]
    rwa [smul_sub, smul_smul, inv_mul_cancel₀ hμ, one_smul] at hsm

/-- Autonomous linear Ornstein--Uhlenbeck Itô SDE satisfied by $Q_t = X_t - \lambda_-^{-1} V_t$:
$$dQ_t = \lambda_+ Q_t\,dt - \frac{\sqrt{2\gamma}}{\lambda_-}\,dW_t.$$ -/
theorem isLinearItoSDESolution_qProcess {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W : (Fin d ⊕ Fin d) → ℝ≥0 → Ω → ℝ}
    (hW : ∀ k, IsFilteredPreBrownianReal ℱ (W k) P)
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {α γ : ℝ} (hγ : 0 < γ) (hdisc : 4 * α ≤ γ ^ 2)
    {Z₀ : Ω → PhaseSpace d} {Z : ℝ≥0 → Ω → PhaseSpace d}
    (hZ : IsLinearItoSDESolution ℱ W P hW (fun _ ↦ quadDriftMatrix d α γ) 0 0
      (fun k _ _ ↦ quadDiffCol d γ k) Z₀ Z) :
    IsLinearItoSDESolution ℱ (fun j : Fin d ↦ W (Sum.inr j)) P
      (fun j : Fin d ↦ hW (Sum.inr j))
      (fun _ ↦ lambdaPlus α γ • (1 : Matrix (Fin d) (Fin d) ℝ)) 0 0
      (fun j _ _ ↦ (-√(2 * γ) / lambdaMinus α γ) • EuclideanSpace.basisFun (Fin d) ℝ j)
      (fun ω ↦ (qProjMatrix d α γ).toEuclideanLin (Z₀ ω))
      (qProcess α γ Z) := by
  have hμ_ne : lambdaMinus α γ ≠ 0 := (lambdaMinus_neg hγ).ne
  have hsum := lambdaMinus_add_lambdaPlus α γ
  have hmul := lambdaMinus_mul_lambdaPlus hdisc
  let aX : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) :=
    fun s ω ↦ WithLp.toLp 2 fun j ↦ (quadDriftMatrix d α γ *ᵥ (Z s ω).ofLp) (Sum.inl j)
  let bX : (Fin d ⊕ Fin d) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) :=
    fun k _ _ ↦ WithLp.toLp 2 fun j ↦ (quadDiffCol d γ k).ofLp (Sum.inl j)
  let aV : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) :=
    fun s ω ↦ WithLp.toLp 2 fun j ↦ (quadDriftMatrix d α γ *ᵥ (Z s ω).ofLp) (Sum.inr j)
  let bV : (Fin d ⊕ Fin d) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) :=
    fun k _ _ ↦ WithLp.toLp 2 fun j ↦ (quadDiffCol d γ k).ofLp (Sum.inr j)
  have hpos_vec : IsVectorMultiItoProcess ℱ W P hW (fun t ω ↦ posPart (Z t ω))
      (fun ω ↦ posPart (Z₀ ω)) aX bX :=
    isVectorMultiItoProcess_iff.mpr fun j ↦ by
      simpa only [aX, bX, posPart_apply, Pi.zero_apply, WithLp.ofLp_zero, Matrix.zero_mulVec,
        add_zero, zero_add] using hZ.coord (Sum.inl j)
  have hvel_vec : IsVectorMultiItoProcess ℱ W P hW (fun t ω ↦ velPart (Z t ω))
      (fun ω ↦ velPart (Z₀ ω)) aV bV :=
    isVectorMultiItoProcess_iff.mpr fun j ↦ by
      simpa only [aV, bV, velPart_apply, Pi.zero_apply, WithLp.ofLp_zero, Matrix.zero_mulVec,
        add_zero, zero_add] using hZ.coord (Sum.inr j)
  have hQ_vec := hpos_vec.add hW_cont (hvel_vec.smul hW_cont (-(lambdaMinus α γ)⁻¹))
  rw [isLinearItoSDESolution_iff]
  intro i
  have hcomb := hQ_vec.coord i
  rw [isMultiItoProcess_iff] at hcomb ⊢
  rcases hcomb with ⟨hinit_sm, hinit_lp, hpred, hcont, hlp, hdrift_bi, hdiff_bi, hae⟩
  have hinit_eq : (fun ω ↦ (((fun ω ↦ posPart (Z₀ ω)) +
        (-(lambdaMinus α γ)⁻¹) • fun ω ↦ velPart (Z₀ ω)) ω).ofLp i) =
      fun ω ↦ ((qProjMatrix d α γ).toEuclideanLin (Z₀ ω)).ofLp i := by
    ext ω; simp [qProjMatrix_toEuclideanLin]; ring
  have hX_eq : (fun t ω ↦ (((fun t ω ↦ posPart (Z t ω)) +
        (-(lambdaMinus α γ)⁻¹) • fun t ω ↦ velPart (Z t ω)) t ω).ofLp i) =
      fun t ω ↦ (qProcess α γ Z t ω).ofLp i := by
    ext t ω; simp [qProcess_apply]; ring
  have hdrift_eq : (fun s ω ↦ ((aX + (-(lambdaMinus α γ)⁻¹) • aV) s ω).ofLp i) =
      fun s ω ↦ ((lambdaPlus α γ • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ
        (qProcess α γ Z s ω).ofLp) i +
        ((0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) s ω).ofLp i := by
    ext s ω
    simp only [aX, aV, Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply,
      quadDriftMatrix_mulVec_inl, quadDriftMatrix_mulVec_inr, Pi.zero_apply, WithLp.ofLp_zero,
      add_zero, Matrix.smul_mulVec, Matrix.one_mulVec, qProcess_apply, PiLp.sub_apply,
      posPart_apply, velPart_apply, smul_eq_mul]
    field_simp [hμ_ne]
    linear_combination (Z s ω).ofLp (Sum.inr i) * hsum - (Z s ω).ofLp (Sum.inl i) * hmul
  have hdiff_inl_eq : ∀ j : Fin d,
      (fun (s : ℝ≥0) (ω : Ω) ↦
        ((bX (Sum.inl j) + (-(lambdaMinus α γ)⁻¹) • bV (Sum.inl j)) s ω).ofLp i) =
      fun _ _ ↦ (0 : ℝ) := by
    intro j; ext s ω; simp [bX, bV]
  have hdiff_inr_eq : ∀ j : Fin d,
      (fun (s : ℝ≥0) (ω : Ω) ↦
        ((bX (Sum.inr j) + (-(lambdaMinus α γ)⁻¹) • bV (Sum.inr j)) s ω).ofLp i) =
      fun s ω ↦ ((0 : Fin d → ℝ≥0 → Matrix (Fin d) (Fin d) ℝ) j s *ᵥ
        (qProcess α γ Z s ω).ofLp) i +
        ((-√(2 * γ) / lambdaMinus α γ) • EuclideanSpace.basisFun (Fin d) ℝ j).ofLp i := by
    intro j; ext s ω
    simp only [bX, bV, Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply,
      quadDiffCol_inr, EuclideanSpace.basisFun_apply, PiLp.single_apply, smul_eq_mul,
      Pi.zero_apply, Matrix.zero_mulVec, zero_add]
    by_cases hij : i = j <;> simp [hij]; ring
  rw [hinit_eq] at hinit_sm hinit_lp
  have hX_pt : ∀ t ω, (((fun t ω ↦ posPart (Z t ω)) +
      (-(lambdaMinus α γ)⁻¹) • fun t ω ↦ velPart (Z t ω)) t ω).ofLp i =
      (qProcess α γ Z t ω).ofLp i := fun t ω ↦ congrFun (congrFun hX_eq t) ω
  have hdrift_pt : ∀ s ω, ((aX + (-(lambdaMinus α γ)⁻¹) • aV) s ω).ofLp i =
      ((lambdaPlus α γ • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ
        (qProcess α γ Z s ω).ofLp) i +
        ((0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) s ω).ofLp i :=
    fun s ω ↦ congrFun (congrFun hdrift_eq s) ω
  simp_rw [hX_pt] at hpred hcont hlp
  rw [hdrift_eq] at hdrift_bi
  refine ⟨hinit_sm, hinit_lp, hpred, hcont, hlp, hdrift_bi, fun j ↦ ?_, fun r ↦ ?_⟩
  · rw [← hdiff_inr_eq j]
    exact hdiff_bi (Sum.inr j)
  · have hzero_inl : ∀ j : Fin d,
        (hW (Sum.inl j)).itoIntegral (fun (s : ℝ≥0) (ω : Ω) ↦
          ((bX (Sum.inl j) + (-(lambdaMinus α γ)⁻¹) • bV (Sum.inl j)) s ω).ofLp i) r =ᵐ[P]
          fun _ ↦ 0 := fun j ↦ by
      rw [hdiff_inl_eq j]
      exact ((hW (Sum.inl j)).itoIntegral_zero_indist (hW_cont (Sum.inl j))).ae_eq_eval r
    filter_upwards [hae r, ae_all_iff.mpr hzero_inl] with ω hω h0_inl
    have hinitω := congrFun hinit_eq ω
    simp_rw [hX_pt, hinitω, hdrift_pt] at hω
    rw [hω]
    congr 1
    rw [Fintype.sum_sum_type]
    have hsum0 : (∑ j : Fin d, (hW (Sum.inl j)).itoIntegral (fun s ω ↦
        ((bX + fun k ↦ (-(lambdaMinus α γ)⁻¹) • bV k) (Sum.inl j) s ω).ofLp i) r ω) =
        0 := Finset.sum_eq_zero fun j _ ↦ h0_inl j
    rw [hsum0, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (hW (Sum.inr j)).itoIntegral (fun s ω ↦
        ((bX (Sum.inr j) + (-(lambdaMinus α γ)⁻¹) • bV (Sum.inr j)) s ω).ofLp i) r ω = _
    rw [hdiff_inr_eq j]

/-- Coupled position Itô equation driven by $Q_t$:
$$dX_t = \lambda_- X_t\,dt - \lambda_- Q_t\,dt.$$ -/
theorem isLinearItoSDESolution_posProcess {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : (Fin d ⊕ Fin d) → ℝ≥0 → Ω → ℝ}
    (hW : ∀ k, IsFilteredPreBrownianReal ℱ (W k) P)
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {α γ : ℝ} (hγ : 0 < γ)
    {Z₀ : Ω → PhaseSpace d} {Z : ℝ≥0 → Ω → PhaseSpace d}
    (hZ : IsLinearItoSDESolution ℱ W P hW (fun _ ↦ quadDriftMatrix d α γ) 0 0
      (fun k _ _ ↦ quadDiffCol d γ k) Z₀ Z) :
    IsLinearItoSDESolution ℱ (fun j : Fin d ↦ W (Sum.inr j)) P
      (fun j : Fin d ↦ hW (Sum.inr j))
      (fun _ ↦ lambdaMinus α γ • (1 : Matrix (Fin d) (Fin d) ℝ))
      (fun s ω ↦ (-lambdaMinus α γ) • qProcess α γ Z s ω) 0 0
      (fun ω ↦ posPart (Z₀ ω)) (fun t ω ↦ posPart (Z t ω)) := by
  have hμ_ne : lambdaMinus α γ ≠ 0 := (lambdaMinus_neg hγ).ne
  rw [isLinearItoSDESolution_iff]
  intro i
  have hcoord := hZ.coord (Sum.inl i)
  rw [isMultiItoProcess_iff] at hcoord ⊢
  rcases hcoord with ⟨hinit_sm, hinit_lp, hpred, hcont, hlp, hdrift_bi, hdiff_bi, hae⟩
  have hdrift_eq : (fun s ω ↦ (quadDriftMatrix d α γ *ᵥ (Z s ω).ofLp) (Sum.inl i) +
        ((0 : ℝ≥0 → Ω → PhaseSpace d) s ω).ofLp (Sum.inl i)) =
      fun s ω ↦ ((lambdaMinus α γ • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ
        (posPart (Z s ω)).ofLp) i +
        ((-lambdaMinus α γ) • qProcess α γ Z s ω).ofLp i := by
    ext s ω
    simp only [quadDriftMatrix_mulVec_inl, Pi.zero_apply, WithLp.ofLp_zero, add_zero,
      Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, qProcess_apply, PiLp.smul_apply,
      PiLp.sub_apply, posPart_apply, velPart_apply, smul_eq_mul]
    field_simp [hμ_ne]; ring
  have hdrift_pt : ∀ s ω, (quadDriftMatrix d α γ *ᵥ (Z s ω).ofLp) (Sum.inl i) +
      ((0 : ℝ≥0 → Ω → PhaseSpace d) s ω).ofLp (Sum.inl i) =
      ((lambdaMinus α γ • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ
        (posPart (Z s ω)).ofLp) i +
        ((-lambdaMinus α γ) • qProcess α γ Z s ω).ofLp i :=
    fun s ω ↦ congrFun (congrFun hdrift_eq s) ω
  have hdiff_inl_eq : ∀ j : Fin d,
      (fun (s : ℝ≥0) (ω : Ω) ↦
        ((0 : (Fin d ⊕ Fin d) → ℝ≥0 → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) (Sum.inl j) s *ᵥ
          (Z s ω).ofLp) (Sum.inl i) + (quadDiffCol d γ (Sum.inl j)).ofLp (Sum.inl i)) =
      fun _ _ ↦ 0 := by intro j; ext; simp
  have hdiff_inr_eq : ∀ j : Fin d,
      (fun (s : ℝ≥0) (ω : Ω) ↦
        ((0 : (Fin d ⊕ Fin d) → ℝ≥0 → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) (Sum.inr j) s *ᵥ
          (Z s ω).ofLp) (Sum.inl i) + (quadDiffCol d γ (Sum.inr j)).ofLp (Sum.inl i)) =
      fun _ _ ↦ 0 := by intro j; ext; simp
  rw [hdrift_eq] at hdrift_bi
  refine ⟨hinit_sm, hinit_lp, hpred, hcont, hlp, hdrift_bi, fun j ↦ ?_, fun r ↦ ?_⟩
  · have hz0 : (fun (s : ℝ≥0) (ω : Ω) ↦
        ((0 : Fin d → ℝ≥0 → Matrix (Fin d) (Fin d) ℝ) j s *ᵥ (posPart (Z s ω)).ofLp) i +
          ((0 : Fin d → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) j s ω).ofLp i) =
        fun _ _ ↦ 0 := by ext; simp
    rw [hz0]
    simpa only [hdiff_inl_eq j] using hdiff_bi (Sum.inl j)
  · have hzero_k : ∀ k : Fin d ⊕ Fin d,
        (hW k).itoIntegral (fun s ω ↦
          ((0 : (Fin d ⊕ Fin d) → ℝ≥0 → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) k s *ᵥ
            (Z s ω).ofLp) (Sum.inl i) + (quadDiffCol d γ k).ofLp (Sum.inl i)) r =ᵐ[P]
          fun _ ↦ 0 := fun k ↦ by
      rcases k with j | j
      · rw [hdiff_inl_eq j]
        exact ((hW (Sum.inl j)).itoIntegral_zero_indist (hW_cont (Sum.inl j))).ae_eq_eval r
      · rw [hdiff_inr_eq j]
        exact ((hW (Sum.inr j)).itoIntegral_zero_indist (hW_cont (Sum.inr j))).ae_eq_eval r
    have hzero_j : ∀ j : Fin d,
        (hW (Sum.inr j)).itoIntegral (fun s ω ↦
          ((0 : Fin d → ℝ≥0 → Matrix (Fin d) (Fin d) ℝ) j s *ᵥ (posPart (Z s ω)).ofLp) i +
            ((0 : Fin d → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) j s ω).ofLp i) r =ᵐ[P]
          fun _ ↦ 0 := fun j ↦ by
      have hz0 : (fun (s : ℝ≥0) (ω : Ω) ↦
          ((0 : Fin d → ℝ≥0 → Matrix (Fin d) (Fin d) ℝ) j s *ᵥ (posPart (Z s ω)).ofLp) i +
            ((0 : Fin d → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) j s ω).ofLp i) =
          fun _ _ ↦ 0 := by ext; simp
      rw [hz0]
      exact ((hW (Sum.inr j)).itoIntegral_zero_indist (hW_cont (Sum.inr j))).ae_eq_eval r
    filter_upwards [hae r, ae_all_iff.mpr hzero_k, ae_all_iff.mpr hzero_j] with ω hω hk hj
    simp_rw [hdrift_pt] at hω
    have hs1 : (∑ k : Fin d ⊕ Fin d, (hW k).itoIntegral (fun s ω ↦
        ((0 : (Fin d ⊕ Fin d) → ℝ≥0 → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) k s *ᵥ
          (Z s ω).ofLp) (Sum.inl i) + (quadDiffCol d γ k).ofLp (Sum.inl i)) r ω) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ hk k
    have hs2 : (∑ j : Fin d, (hW (Sum.inr j)).itoIntegral (fun s ω ↦
        ((0 : Fin d → ℝ≥0 → Matrix (Fin d) (Fin d) ℝ) j s *ᵥ (posPart (Z s ω)).ofLp) i +
          ((0 : Fin d → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) j s ω).ofLp i) r ω) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ hj j
    rw [hs1] at hω
    rw [hs2]
    exact hω

/-- Scalar covariance coefficient of $Q_t$:
$$\mathrm{Var}(Q_{t, i}) = \begin{cases} 2\gamma^{-1} t & (\alpha = 0), \\
-\frac{\gamma}{\alpha\lambda_-}(1 - e^{2\lambda_+ t}) & (\alpha > 0). \end{cases}$$ -/
def qProcessVar (α γ t : ℝ) : ℝ :=
  if α = 0 then 2 * γ⁻¹ * t
  else -γ / (α * lambdaMinus α γ) * (1 - Real.exp (2 * lambdaPlus α γ * t))

theorem qProcessVar_def (α γ t : ℝ) :
    qProcessVar α γ t =
      if α = 0 then 2 * γ⁻¹ * t
      else -γ / (α * lambdaMinus α γ) * (1 - Real.exp (2 * lambdaPlus α γ * t)) := by
  rfl

@[simp] theorem qProcessVar_zero_left (γ t : ℝ) :
    qProcessVar 0 γ t = 2 * γ⁻¹ * t := by
  simp [qProcessVar]

theorem qProcessVar_of_ne_zero {α : ℝ} (hα : α ≠ 0) (γ t : ℝ) :
    qProcessVar α γ t =
      -γ / (α * lambdaMinus α γ) * (1 - Real.exp (2 * lambdaPlus α γ * t)) := by
  simp [qProcessVar, hα]

theorem qProcessVar_pos {α γ t : ℝ} (ht : 0 < t) (hγ : 0 < γ) (hα : 0 ≤ α) :
    0 < qProcessVar α γ t := by
  dsimp only [qProcessVar]
  split_ifs with hα0
  · positivity
  · have hα_pos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
    have hμ₁_neg : lambdaMinus α γ < 0 := lambdaMinus_neg hγ
    have hμ₂_neg : lambdaPlus α γ < 0 := lambdaPlus_neg_of_pos hγ hα_pos
    have hexp_lt : Real.exp (2 * lambdaPlus α γ * t) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith)
    have hcoef_pos : 0 < -γ / (α * lambdaMinus α γ) := by
      have hden_neg : α * lambdaMinus α γ < 0 := mul_neg_of_pos_of_neg hα_pos hμ₁_neg
      exact div_pos_of_neg_of_neg (neg_neg_of_pos hγ) hden_neg
    exact mul_pos hcoef_pos (sub_pos.mpr hexp_lt)

/-- Fixed-time Gaussian marginal law of $Q_t$:
$$Q_t \sim \mathcal{N}\!\left(e^{\lambda_+ t} P_Q z,\,
  \mathrm{qProcessVar}(\alpha, \gamma, t) I_d\right)$$
for every $t \ge 0$. -/
theorem hasLaw_qProcess_eval {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W : (Fin d ⊕ Fin d) → ℝ≥0 → Ω → ℝ}
    (hW : ∀ k, IsFilteredPreBrownianReal ℱ (W k) P)
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {α γ : ℝ} (hγ : 0 < γ) (hα : 0 ≤ α) (hdisc : 4 * α < γ ^ 2)
    (z : PhaseSpace d) (Z : ℝ≥0 → Ω → PhaseSpace d)
    (hZ : IsLinearItoSDESolution ℱ W P hW (fun _ ↦ quadDriftMatrix d α γ) 0 0
      (fun k _ _ ↦ quadDiffCol d γ k) (fun _ ↦ z) Z)
    (t : ℝ≥0) :
    HasLaw (qProcess α γ Z t)
      (multivariateGaussian
        (Real.exp (lambdaPlus α γ * t) • (qProjMatrix d α γ).toEuclideanLin z)
        (qProcessVar α γ t • (1 : Matrix (Fin d) (Fin d) ℝ))) P := by
  have hQ_sol := isLinearItoSDESolution_qProcess hW hW_cont hγ hdisc.le hZ
  have hW_vel_orth : IsCrossOrthogonalBrownian ℱ (fun j : Fin d ↦ W (Sum.inr j)) P
      (fun j : Fin d ↦ hW (Sum.inr j)) :=
    isCrossOrthogonalBrownian_iff.mpr fun j₁ j₂ hne H₁ H₂ hH₁ hH₂ r ↦
      isCrossOrthogonalBrownian_iff.mp hW_orth (Sum.inr j₁) (Sum.inr j₂)
        (fun h ↦ hne (Sum.inr.inj h)) H₁ H₂ hH₁ hH₂ r
  have hlaw := hasLaw_autonomousLinearAdditiveSDE (fun j : Fin d ↦ hW (Sum.inr j))
    (fun j : Fin d ↦ hW_cont (Sum.inr j)) hW_vel_orth
    (lambdaPlus α γ • (1 : Matrix (Fin d) (Fin d) ℝ))
    (fun j : Fin d ↦ (-√(2 * γ) / lambdaMinus α γ) • EuclideanSpace.basisFun (Fin d) ℝ j)
    ((qProjMatrix d α γ).toEuclideanLin z) (qProcess α γ Z) hQ_sol t
  have hexp_mat : ∀ s : ℝ,
      NormedSpace.exp (s • (lambdaPlus α γ • (1 : Matrix (Fin d) (Fin d) ℝ))) =
        Real.exp (lambdaPlus α γ * s) • (1 : Matrix (Fin d) (Fin d) ℝ) := fun s ↦ by
    have h1 : s • (lambdaPlus α γ • (1 : Matrix (Fin d) (Fin d) ℝ)) =
        Matrix.diagonal (fun _ ↦ lambdaPlus α γ * s) := by
      ext a b; simp [Matrix.diagonal_apply, Matrix.one_apply, mul_comm]
    rw [h1, Matrix.exp_diagonal]
    ext a b; simp [Matrix.diagonal_apply, Matrix.one_apply, Real.exp_eq_exp_ℝ]
  have hmean : (NormedSpace.exp ((t : ℝ) •
      (lambdaPlus α γ • (1 : Matrix (Fin d) (Fin d) ℝ)))).toEuclideanLin
      ((qProjMatrix d α γ).toEuclideanLin z) =
      Real.exp (lambdaPlus α γ * t) • (qProjMatrix d α γ).toEuclideanLin z := by
    rw [hexp_mat]; ext i; simp [Matrix.toLpLin_apply]
  have hcov : (Matrix.of fun i₁ i₂ : Fin d ↦ ∫ s in (0 : ℝ)..t, ∑ j : Fin d,
      ((NormedSpace.exp (s • (lambdaPlus α γ • (1 : Matrix (Fin d) (Fin d) ℝ)))).mulVec
        ((-√(2 * γ) / lambdaMinus α γ) • EuclideanSpace.basisFun (Fin d) ℝ j).ofLp) i₁ *
      ((NormedSpace.exp (s • (lambdaPlus α γ • (1 : Matrix (Fin d) (Fin d) ℝ)))).mulVec
        ((-√(2 * γ) / lambdaMinus α γ) • EuclideanSpace.basisFun (Fin d) ℝ j).ofLp) i₂) =
      qProcessVar α γ t • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    have hμ₁_ne : lambdaMinus α γ ≠ 0 := (lambdaMinus_neg hγ).ne
    have hmul := lambdaMinus_mul_lambdaPlus hdisc.le
    ext i₁ i₂
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    have hint_eq : ∀ s : ℝ, (∑ j : Fin d,
        ((NormedSpace.exp (s • (lambdaPlus α γ • (1 : Matrix (Fin d) (Fin d) ℝ)))).mulVec
          ((-√(2 * γ) / lambdaMinus α γ) • EuclideanSpace.basisFun (Fin d) ℝ j).ofLp) i₁ *
        ((NormedSpace.exp (s • (lambdaPlus α γ • (1 : Matrix (Fin d) (Fin d) ℝ)))).mulVec
          ((-√(2 * γ) / lambdaMinus α γ) • EuclideanSpace.basisFun (Fin d) ℝ j).ofLp) i₂) =
        if i₁ = i₂ then (2 * γ / lambdaMinus α γ ^ 2) * Real.exp (2 * lambdaPlus α γ * s)
        else 0 := by
      intro s
      rw [hexp_mat]
      have hterm : ∀ j : Fin d,
          (((Real.exp (lambdaPlus α γ * s) • (1 : Matrix (Fin d) (Fin d) ℝ)).mulVec
            ((-√(2 * γ) / lambdaMinus α γ) • EuclideanSpace.basisFun (Fin d) ℝ j).ofLp) i₁ *
          ((Real.exp (lambdaPlus α γ * s) • (1 : Matrix (Fin d) (Fin d) ℝ)).mulVec
            ((-√(2 * γ) / lambdaMinus α γ) • EuclideanSpace.basisFun (Fin d) ℝ j).ofLp) i₂) =
          if j = i₁ then
            if i₁ = i₂ then (2 * γ / lambdaMinus α γ ^ 2) * Real.exp (2 * lambdaPlus α γ * s)
            else 0
          else 0 := by
        intro j
        simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, PiLp.smul_apply,
          EuclideanSpace.basisFun_apply, PiLp.single_apply, smul_eq_mul]
        by_cases hj1 : j = i₁ <;> by_cases h12 : i₁ = i₂
        · subst hj1 h12; simp only [↓reduceIte, mul_one]
          have hsq_g : √(2 * γ) * √(2 * γ) = 2 * γ := Real.mul_self_sqrt (by positivity)
          have hexp2 : Real.exp (lambdaPlus α γ * s) * Real.exp (lambdaPlus α γ * s) =
              Real.exp (2 * lambdaPlus α γ * s) := by
            rw [← Real.exp_add]; congr 1; ring
          calc (Real.exp (lambdaPlus α γ * s) * (-√(2 * γ) / lambdaMinus α γ)) *
                (Real.exp (lambdaPlus α γ * s) * (-√(2 * γ) / lambdaMinus α γ))
              = (√(2 * γ) * √(2 * γ)) / lambdaMinus α γ ^ 2 *
                  (Real.exp (lambdaPlus α γ * s) * Real.exp (lambdaPlus α γ * s)) := by ring
            _ = (2 * γ / lambdaMinus α γ ^ 2) * Real.exp (2 * lambdaPlus α γ * s) := by
                rw [hsq_g, hexp2]
        · subst hj1; simp [h12, Ne.symm h12]
        · subst h12; simp [hj1, Ne.symm hj1]
        · simp [hj1, Ne.symm hj1]
      simp_rw [hterm]
      simp
    rw [intervalIntegral.integral_congr fun s _ ↦ hint_eq s]
    by_cases h12 : i₁ = i₂
    · simp only [h12, ↓reduceIte]
      dsimp only [qProcessVar]
      split_ifs with hα0
      · have hμ₂0 : lambdaPlus α γ = 0 := by rw [hα0]; exact lambdaPlus_zero_left hγ.le
        have hμ₁g : lambdaMinus α γ = -γ := by rw [hα0]; exact lambdaMinus_zero_left hγ.le
        simp only [hμ₂0, hμ₁g, mul_zero, zero_mul, Real.exp_zero, mul_one,
          intervalIntegral.integral_const, smul_eq_mul, sub_zero]
        field_simp [hγ.ne']
      · have hα_pos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
        have hμ₂_ne : lambdaPlus α γ ≠ 0 := (lambdaPlus_neg_of_pos hγ hα_pos).ne
        have hderiv : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦
            (2 * γ / lambdaMinus α γ ^ 2) * (Real.exp (2 * lambdaPlus α γ * u) /
              (2 * lambdaPlus α γ)))
            ((2 * γ / lambdaMinus α γ ^ 2) * Real.exp (2 * lambdaPlus α γ * s)) s := by
          intro s
          have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (2 * lambdaPlus α γ * u))
              (2 * lambdaPlus α γ * Real.exp (2 * lambdaPlus α γ * s)) s := by
            have h := ((hasDerivAt_id s).const_mul (2 * lambdaPlus α γ)).exp
            simpa [mul_comm] using h
          exact ((hexp.div_const (2 * lambdaPlus α γ)).const_mul _).congr_deriv (by
            field_simp [hμ₂_ne])
        have hc : Continuous (fun s : ℝ ↦
            (2 * γ / lambdaMinus α γ ^ 2) * Real.exp (2 * lambdaPlus α γ * s)) := by fun_prop
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ ↦ hderiv s) (hc.intervalIntegrable 0 t)]
        simp only [mul_zero, Real.exp_zero]
        rw [show α * lambdaMinus α γ = lambdaMinus α γ ^ 2 * lambdaPlus α γ by
          linear_combination -lambdaMinus α γ * hmul]
        field_simp [hμ₁_ne, hμ₂_ne]
        ring
    · simp [h12]
  simpa only [hmean, hcov] using hlaw

/-- Fixed-time Gaussian marginal law of the transverse projection $\eta \mapsto P_Q \eta(t)$ under
`kineticLangevinPathLaw d α γ z`. -/
theorem hasLaw_qProjMatrix_kineticLangevinPathLaw (d : ℕ) {α γ : ℝ} (hγ : 0 < γ)
    (hα : 0 ≤ α) (hdisc : 4 * α < γ ^ 2) (z : PhaseSpace d) (t : ℝ≥0) :
    HasLaw (fun η : C(ℝ≥0, PhaseSpace d) ↦ (qProjMatrix d α γ).toEuclideanLin (η t))
      (multivariateGaussian
        (Real.exp (lambdaPlus α γ * t) • (qProjMatrix d α γ).toEuclideanLin z)
        (qProcessVar α γ t • (1 : Matrix (Fin d) (Fin d) ℝ)))
      (kineticLangevinPathLaw d α γ z) := by
  have hsol := hasLaw_qProcess_eval
    (fun k ↦ (isFilteredIndepPreBrownian_canonicalWienerCoord
      (Fin d ⊕ Fin d)).coord_isFilteredPreBrownianReal k)
    (fun k ↦ .of_forall fun ω ↦ continuous_canonicalWienerCoord k ω)
    (isCrossOrthogonalBrownian_canonicalWienerCoord (Fin d ⊕ Fin d))
    hγ hα hdisc z (kineticLangevinSol d α γ z)
    (isLinearItoSDESolution_kineticLangevinSol d α γ z) t
  have hae : (fun ω ↦ (qProjMatrix d α γ).toEuclideanLin
      (kineticLangevinPath d α γ z ω t)) =ᵐ[canonicalProductWienerMeasure (Fin d ⊕ Fin d)]
      qProcess α γ (kineticLangevinSol d α γ z) t := by
    filter_upwards [kineticLangevinPath_ae_eq_sol d α γ z t] with ω hω
    rw [qProcess_eq_toEuclideanLin, hω]
  have hpath := hsol.congr hae
  have hproj_meas : Measurable
      (fun η : C(ℝ≥0, PhaseSpace d) ↦ (qProjMatrix d α γ).toEuclideanLin (η t)) := by
    change Measurable ((qProjMatrix d α γ).toEuclideanLin ∘ fun η : C(ℝ≥0, PhaseSpace d) ↦ η t)
    exact (qProjMatrix d α γ).toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp
      (ContinuousMap.measurable_eval t)
  refine ⟨hproj_meas.aemeasurable, ?_⟩
  rw [kineticLangevinPathLaw_apply,
    Measure.map_map hproj_meas (measurable_kineticLangevinPath d α γ z), Function.comp_def]
  exact hpath.map_eq

/-- Pushforward law of $\eta \mapsto P_Q \eta(t)$ under `kineticLangevinPathLaw d α γ z`. -/
theorem map_qProjMatrix_kineticLangevinPathLaw (d : ℕ) {α γ : ℝ} (hγ : 0 < γ)
    (hα : 0 ≤ α) (hdisc : 4 * α < γ ^ 2) (z : PhaseSpace d) (t : ℝ≥0) :
    (kineticLangevinPathLaw d α γ z).map
      (fun η : C(ℝ≥0, PhaseSpace d) ↦ (qProjMatrix d α γ).toEuclideanLin (η t)) =
      multivariateGaussian
        (Real.exp (lambdaPlus α γ * t) • (qProjMatrix d α γ).toEuclideanLin z)
        (qProcessVar α γ t • (1 : Matrix (Fin d) (Fin d) ℝ)) :=
  (hasLaw_qProjMatrix_kineticLangevinPathLaw d hγ hα hdisc z t).map_eq

/-- Exact total variation distance between two Gaussian Ornstein--Uhlenbeck marginals with
variance `qProcessVar α γ t` when $\alpha > 0$:
$$d_{\mathrm{TV}}(\mathcal{L}(Q_t), \mathcal{L}(Q'_t))
= 2\Phi\!\left(\frac{\kappa e^{\lambda_+ t}\|q' - q\|}{2\sqrt{1 - e^{2\lambda_+ t}}}\right) - 1
= 2\Phi\!\left(\frac{\kappa \|q' - q\|}{2\sqrt{e^{-2\lambda_+ t} - 1}}\right) - 1,$$
where $\kappa = \sqrt{-\alpha\lambda_- / \gamma}$. -/
theorem dTV_qProcess_eq_of_pos (d : ℕ) {α γ t : ℝ} (ht : 0 < t) (hγ : 0 < γ) (hα : 0 < α)
    (q q' : EuclideanSpace ℝ (Fin d)) :
    let κ := √(-α * lambdaMinus α γ / γ)
    dTV (multivariateGaussian (Real.exp (lambdaPlus α γ * t) • q)
          (qProcessVar α γ t • (1 : Matrix (Fin d) (Fin d) ℝ)))
        (multivariateGaussian (Real.exp (lambdaPlus α γ * t) • q')
          (qProcessVar α γ t • (1 : Matrix (Fin d) (Fin d) ℝ))) =
      2 * stdNormalCDF (κ * Real.exp (lambdaPlus α γ * t) * ‖q' - q‖ /
        (2 * √(1 - Real.exp (2 * lambdaPlus α γ * t)))) - 1 ∧
    2 * stdNormalCDF (κ * Real.exp (lambdaPlus α γ * t) * ‖q' - q‖ /
        (2 * √(1 - Real.exp (2 * lambdaPlus α γ * t)))) - 1 =
      2 * stdNormalCDF (κ * ‖q' - q‖ / (2 * √(Real.exp (-2 * lambdaPlus α γ * t) - 1))) - 1 := by
  intro κ
  have hv_pos : 0 < qProcessVar α γ t := qProcessVar_pos ht hγ hα.le
  have hsqrt_v : 0 < √(qProcessVar α γ t) := Real.sqrt_pos.mpr hv_pos
  have hμ₁_neg : lambdaMinus α γ < 0 := lambdaMinus_neg hγ
  have hμ₂_neg : lambdaPlus α γ < 0 := lambdaPlus_neg_of_pos hγ hα
  have hκ_pos : 0 < κ := Real.sqrt_pos.mpr (by
    have hnum : 0 < -α * lambdaMinus α γ := mul_pos_of_neg_of_neg (neg_neg_of_pos hα) hμ₁_neg
    exact div_pos hnum hγ)
  have h1m_pos : 0 < 1 - Real.exp (2 * lambdaPlus α γ * t) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  let B : Matrix (Fin d) (Fin d) ℝ := √(qProcessVar α γ t) • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hBB : B * Bᵀ = qProcessVar α γ t • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    simp only [B, Matrix.transpose_smul, Matrix.transpose_one, smul_mul_smul_comm, mul_one,
      Real.mul_self_sqrt hv_pos.le]
  have hdetB : IsUnit B.det := by
    dsimp only [B]
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    exact (isUnit_iff_ne_zero.mpr hsqrt_v.ne').pow d
  have hBinv : B⁻¹ = (√(qProcessVar α γ t))⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) :=
    Matrix.inv_eq_right_inv (by
      dsimp only [B]
      rw [smul_mul_smul_comm, mul_one, mul_inv_cancel₀ hsqrt_v.ne', one_smul])
  have harg1 : ‖B⁻¹.toEuclideanLin (Real.exp (lambdaPlus α γ * t) • q' -
      Real.exp (lambdaPlus α γ * t) • q)‖ / 2 =
      κ * Real.exp (lambdaPlus α γ * t) * ‖q' - q‖ /
        (2 * √(1 - Real.exp (2 * lambdaPlus α γ * t))) := by
    rw [← smul_sub, hBinv, map_smul, map_smul, LinearMap.smul_apply, norm_smul, norm_smul]
    have h1_apply : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (q' - q) = q' - q := by
      ext i; simp
    rw [h1_apply, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_v.le),
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have hκ_sq : κ ^ 2 = -α * lambdaMinus α γ / γ := Real.sq_sqrt (by
      have hnum : 0 < -α * lambdaMinus α γ := mul_pos_of_neg_of_neg (neg_neg_of_pos hα) hμ₁_neg
      exact (div_pos hnum hγ).le)
    have hv_eq : √(qProcessVar α γ t) = √(1 - Real.exp (2 * lambdaPlus α γ * t)) / κ := by
      rw [← Real.sqrt_sq hκ_pos.le, ← Real.sqrt_div h1m_pos.le, hκ_sq]
      congr 1
      rw [qProcessVar_of_ne_zero hα.ne']
      field_simp [hγ.ne', hα.ne', hμ₁_neg.ne]
    rw [hv_eq]
    field_simp [hκ_pos.ne', (Real.sqrt_pos.mpr h1m_pos).ne']
  have harg2 : κ * Real.exp (lambdaPlus α γ * t) * ‖q' - q‖ /
      (2 * √(1 - Real.exp (2 * lambdaPlus α γ * t))) =
      κ * ‖q' - q‖ / (2 * √(Real.exp (-2 * lambdaPlus α γ * t) - 1)) := by
    have hexp_eq : Real.exp (-2 * lambdaPlus α γ * t) - 1 =
        (1 - Real.exp (2 * lambdaPlus α γ * t)) / Real.exp (lambdaPlus α γ * t) ^ 2 := by
      have h1 : Real.exp (lambdaPlus α γ * t) ^ 2 = Real.exp (2 * lambdaPlus α γ * t) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have h2 : Real.exp (-2 * lambdaPlus α γ * t) * Real.exp (2 * lambdaPlus α γ * t) = 1 := by
        rw [← Real.exp_add]; ring_nf; simp
      rw [h1, eq_div_iff (Real.exp_pos _).ne', sub_mul, h2, one_mul]
    rw [hexp_eq, Real.sqrt_div h1m_pos.le, Real.sqrt_sq (Real.exp_pos _).le]
    field_simp [(Real.exp_pos _).ne', (Real.sqrt_pos.mpr h1m_pos).ne']
  refine ⟨?_, ?_⟩
  · rw [dTV_multivariateGaussian_eq _ _ hBB hdetB, harg1]
  · rw [harg2]

/-- Exact total variation distance between the $Q$-projections under `kineticLangevinPathLaw` in
the overdamped positive-stiffness regime $0 < \alpha$, $4\alpha < \gamma^2$, $\gamma > 0$. -/
theorem dTV_qProjMatrix_kineticLangevinPathLaw_of_pos (d : ℕ) {α γ : ℝ} {t : ℝ≥0}
    (ht : 0 < (t : ℝ)) (hγ : 0 < γ) (hα : 0 < α) (hdisc : 4 * α < γ ^ 2)
    (z z' : PhaseSpace d) :
    let κ := √(-α * lambdaMinus α γ / γ)
    let q := (qProjMatrix d α γ).toEuclideanLin z
    let q' := (qProjMatrix d α γ).toEuclideanLin z'
    dTV ((kineticLangevinPathLaw d α γ z).map
          (fun η : C(ℝ≥0, PhaseSpace d) ↦ (qProjMatrix d α γ).toEuclideanLin (η t)))
        ((kineticLangevinPathLaw d α γ z').map
          (fun η : C(ℝ≥0, PhaseSpace d) ↦ (qProjMatrix d α γ).toEuclideanLin (η t))) =
      2 * stdNormalCDF (κ * ‖q' - q‖ / (2 * √(Real.exp (-2 * lambdaPlus α γ * t) - 1))) - 1 := by
  intro κ q q'
  rw [map_qProjMatrix_kineticLangevinPathLaw d hγ hα.le hdisc z t,
    map_qProjMatrix_kineticLangevinPathLaw d hγ hα.le hdisc z' t]
  obtain ⟨h1, h2⟩ := dTV_qProcess_eq_of_pos d ht hγ hα q q'
  exact h1.trans h2

/-- Exact total variation distance between two free Ornstein--Uhlenbeck marginals of $Q_t$ when
$\alpha = 0$:
$$d_{\mathrm{TV}}(\mathcal{L}(Q_t), \mathcal{L}(Q'_t))
= 2\Phi\!\left(\frac{\|q' - q\|}{2\sqrt{2\gamma^{-1} t}}\right) - 1.$$ -/
theorem dTV_qProcess_eq_of_zero (d : ℕ) {γ t : ℝ} (ht : 0 < t) (hγ : 0 < γ)
    (q q' : EuclideanSpace ℝ (Fin d)) :
    dTV (multivariateGaussian q (qProcessVar 0 γ t • (1 : Matrix (Fin d) (Fin d) ℝ)))
        (multivariateGaussian q' (qProcessVar 0 γ t • (1 : Matrix (Fin d) (Fin d) ℝ))) =
      2 * stdNormalCDF (‖q' - q‖ / (2 * √(2 * γ⁻¹ * t))) - 1 := by
  have hv_pos : 0 < qProcessVar 0 γ t := qProcessVar_pos ht hγ le_rfl
  have hsqrt_v : 0 < √(qProcessVar 0 γ t) := Real.sqrt_pos.mpr hv_pos
  let B : Matrix (Fin d) (Fin d) ℝ := √(qProcessVar 0 γ t) • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hBB : B * Bᵀ = qProcessVar 0 γ t • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    simp only [B, Matrix.transpose_smul, Matrix.transpose_one, smul_mul_smul_comm, mul_one,
      Real.mul_self_sqrt hv_pos.le]
  have hdetB : IsUnit B.det := by
    dsimp only [B]
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    exact (isUnit_iff_ne_zero.mpr hsqrt_v.ne').pow d
  have hBinv : B⁻¹ = (√(qProcessVar 0 γ t))⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) :=
    Matrix.inv_eq_right_inv (by
      dsimp only [B]
      rw [smul_mul_smul_comm, mul_one, mul_inv_cancel₀ hsqrt_v.ne', one_smul])
  rw [dTV_multivariateGaussian_eq _ _ hBB hdetB, hBinv, map_smul, LinearMap.smul_apply, norm_smul]
  have h1_apply : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (q' - q) = q' - q := by
    ext i; simp
  rw [h1_apply, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_v.le), qProcessVar_zero_left,
    div_eq_inv_mul, div_eq_inv_mul, mul_inv, mul_comm (2 : ℝ)⁻¹]
  ring_nf

/-- Exact total variation distance between the $Q$-projections under `kineticLangevinPathLaw` in
the free-particle regime $\alpha = 0$, $\gamma > 0$. -/
theorem dTV_qProjMatrix_kineticLangevinPathLaw_of_zero (d : ℕ) {γ : ℝ} {t : ℝ≥0}
    (ht : 0 < (t : ℝ)) (hγ : 0 < γ) (z z' : PhaseSpace d) :
    let q := (qProjMatrix d 0 γ).toEuclideanLin z
    let q' := (qProjMatrix d 0 γ).toEuclideanLin z'
    dTV ((kineticLangevinPathLaw d 0 γ z).map
          (fun η : C(ℝ≥0, PhaseSpace d) ↦ (qProjMatrix d 0 γ).toEuclideanLin (η t)))
        ((kineticLangevinPathLaw d 0 γ z').map
          (fun η : C(ℝ≥0, PhaseSpace d) ↦ (qProjMatrix d 0 γ).toEuclideanLin (η t))) =
      2 * stdNormalCDF (‖q' - q‖ / (2 * √(2 * γ⁻¹ * t))) - 1 := by
  intro q q'
  have hdisc : 4 * (0 : ℝ) < γ ^ 2 := by simpa using sq_pos_of_pos hγ
  rw [map_qProjMatrix_kineticLangevinPathLaw d hγ le_rfl hdisc z t,
    map_qProjMatrix_kineticLangevinPathLaw d hγ le_rfl hdisc z' t]
  have h0 : Real.exp (lambdaPlus 0 γ * t) = 1 := by
    rw [lambdaPlus_zero_left hγ.le, zero_mul, Real.exp_zero]
  simp only [h0, one_smul]
  exact dTV_qProcess_eq_of_zero d ht hγ q q'

/-- Pathwise synchronous $Q$-coupling identity: if two continuous phase-space trajectories
$Z, Z' : \mathbb{R}_{\ge 0} \to \mathrm{PhaseSpace}\ d$ satisfy
$\mathrm{posPart}(Z(t)) = \mathrm{posPart}(Z(0)) + \int_0^t \mathrm{velPart}(Z(s))\,ds$ and
$\mathrm{posPart}(Z'(t)) = \mathrm{posPart}(Z'(0)) + \int_0^t \mathrm{velPart}(Z'(s))\,ds$,
and agree in $Q$-projection ($P_Q Z(t) = P_Q Z'(t)$) for all $t \ge 0$, then for every $t \ge 0$:
$$\mathrm{posPart}(Z'(t)) - \mathrm{posPart}(Z(t))
= e^{\lambda_- t} \bigl(\mathrm{posPart}(Z'(0)) - \mathrm{posPart}(Z(0))\bigr).$$ -/
theorem pos_sub_eq_of_qProcess_eq {d : ℕ} {α γ : ℝ} (hγ : 0 < γ)
    (Z Z' : ℝ≥0 → PhaseSpace d)
    (hZ_cont : Continuous Z) (hZ'_cont : Continuous Z')
    (hZ_pos : ∀ (t : ℝ≥0) (i : Fin d), (posPart (Z t)).ofLp i =
      (posPart (Z 0)).ofLp i + ∫ s in (0 : ℝ)..t, (velPart (Z s.toNNReal)).ofLp i)
    (hZ'_pos : ∀ (t : ℝ≥0) (i : Fin d), (posPart (Z' t)).ofLp i =
      (posPart (Z' 0)).ofLp i + ∫ s in (0 : ℝ)..t, (velPart (Z' s.toNNReal)).ofLp i)
    (hQ_eq : ∀ t : ℝ≥0, (qProjMatrix d α γ).toEuclideanLin (Z t) =
      (qProjMatrix d α γ).toEuclideanLin (Z' t))
    (t : ℝ≥0) :
    posPart (Z' t) - posPart (Z t) =
      Real.exp (lambdaMinus α γ * t) • (posPart (Z' 0) - posPart (Z 0)) := by
  have hμ_ne : lambdaMinus α γ ≠ 0 := (lambdaMinus_neg hγ).ne
  have hvel_eq : ∀ s : ℝ≥0, velPart (Z' s) - velPart (Z s) =
      lambdaMinus α γ • (posPart (Z' s) - posPart (Z s)) := by
    intro s
    have hq := congrArg (lambdaMinus α γ • ·) (hQ_eq s)
    simp only [qProjMatrix_toEuclideanLin, smul_sub, smul_smul, mul_inv_cancel₀ hμ_ne,
      one_smul] at hq
    ext i
    have hi := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp i) hq
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
    linarith
  ext i
  let f : ℝ → ℝ := fun s ↦ (posPart (Z' s.toNNReal) - posPart (Z s.toNNReal)).ofLp i
  have hf_cont : Continuous f := by
    simp only [f, PiLp.sub_apply, posPart_apply]
    exact ((PiLp.continuous_apply 2 _ (Sum.inl i)).comp
      (hZ'_cont.comp continuous_real_toNNReal)).sub
      ((PiLp.continuous_apply 2 _ (Sum.inl i)).comp
        (hZ_cont.comp continuous_real_toNNReal))
  have hf_int_eq : ∀ r : ℝ, 0 ≤ r →
      f r = f 0 + lambdaMinus α γ * ∫ s in (0 : ℝ)..r, f s := by
    intro r hr
    set r_nn : ℝ≥0 := r.toNNReal
    have hr_coe : (r_nn : ℝ) = r := Real.coe_toNNReal r hr
    have hr0 : (0 : ℝ).toNNReal = 0 := by simp
    simp only [f, hr0, PiLp.sub_apply, posPart_apply]
    have h1 := hZ'_pos r_nn i
    have h2 := hZ_pos r_nn i
    rw [hr_coe] at h1 h2
    simp only [posPart_apply] at h1 h2
    have hind_rew : ∀ s : ℝ, lambdaMinus α γ *
        ((Z' s.toNNReal).ofLp (Sum.inl i) - (Z s.toNNReal).ofLp (Sum.inl i)) =
        (velPart (Z' s.toNNReal)).ofLp i - (velPart (Z s.toNNReal)).ofLp i := by
      intro s
      have hs := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp i) (hvel_eq s.toNNReal)
      simpa only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, posPart_apply,
        velPart_apply] using hs.symm
    have hc1 : Continuous (fun s : ℝ ↦ (velPart (Z' s.toNNReal)).ofLp i) :=
      (PiLp.continuous_apply 2 _ (Sum.inr i)).comp (hZ'_cont.comp continuous_real_toNNReal)
    have hc2 : Continuous (fun s : ℝ ↦ (velPart (Z s.toNNReal)).ofLp i) :=
      (PiLp.continuous_apply 2 _ (Sum.inr i)).comp (hZ_cont.comp continuous_real_toNNReal)
    rw [← intervalIntegral.integral_const_mul]
    simp_rw [hind_rew]
    rw [intervalIntegral.integral_sub (hc1.intervalIntegrable 0 r) (hc2.intervalIntegrable 0 r)]
    linarith
  let F : ℝ → ℝ := fun u ↦ f 0 + lambdaMinus α γ * ∫ s in (0 : ℝ)..u, f s
  have hF_deriv : ∀ u : ℝ, HasDerivAt F (lambdaMinus α γ * f u) u := fun u ↦ by
    have hi := intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 u)
      (hf_cont.stronglyMeasurableAtFilter volume (𝓝 u)) hf_cont.continuousAt
    simpa [F] using (hi.const_mul (lambdaMinus α γ)).const_add (f 0)
  let G : ℝ → ℝ := fun u ↦ Real.exp (-lambdaMinus α γ * u) * F u
  have hG_deriv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivWithinAt G 0 (Set.Ici 0) u := by
    intro u hu
    have hexp : HasDerivAt (fun v : ℝ ↦ Real.exp (-lambdaMinus α γ * v))
        (-lambdaMinus α γ * Real.exp (-lambdaMinus α γ * u)) u := by
      have h := ((hasDerivAt_id u).const_mul (-lambdaMinus α γ)).exp
      simpa [mul_comm] using h
    have hFu : F u = f u := (hf_int_eq u hu).symm
    have hd : HasDerivAt G 0 u := by
      convert hexp.mul (hF_deriv u) using 1
      rw [hFu]; ring
    exact hd.hasDerivWithinAt
  have hG_sub : ‖G t - G 0‖ ≤ 0 * ‖(t : ℝ) - 0‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hG_deriv
      (fun _ _ ↦ by simp) (convex_Ici 0) (le_rfl : (0 : ℝ) ∈ Set.Ici 0) (NNReal.coe_nonneg t)
  have hGt : G t = G 0 := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hG_sub))
  have hFt : F t = f t := (hf_int_eq t (NNReal.coe_nonneg t)).symm
  have hF0 : F 0 = f 0 := by simp [F]
  have hg_t : Real.exp (-lambdaMinus α γ * t) * f t = f 0 := by
    simpa [G, hFt, hF0] using hGt
  have hft : f t = Real.exp (lambdaMinus α γ * t) * f 0 := by
    calc f t = Real.exp (lambdaMinus α γ * t) * (Real.exp (-lambdaMinus α γ * t) * f t) := by
          rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
      _ = Real.exp (lambdaMinus α γ * t) * f 0 := by rw [hg_t]
  simpa [f] using hft

end AuxiliaryQProcess

section NonVacuityWitnesses

/-- Concrete non-vacuity and sharpness witnesses on `PhaseSpace 1` for both the overdamped
positive-stiffness regime $(\alpha, \gamma) = (1, 3)$ (with $\Delta z = (1, \lambda_-)$ in the
$\lambda_-$-eigenspace) and the free-particle regime $(\alpha, \gamma) = (0, 1)$. -/
theorem exists_kineticLangevin_nonvacuity_witness :
    (∃ (α γ : ℝ) (z z' : PhaseSpace 1),
      0 < γ ∧ 0 < α ∧ 4 * α < γ ^ 2 ∧
      lambdaMinus α γ • (posPart z' - posPart z) - (velPart z' - velPart z) = 0 ∧
      posPart z' - posPart z ≠ 0 ∧
      (kineticCovMatrix 1 α γ 1).PosDef) ∧
    (∃ (γ : ℝ) (z z' : PhaseSpace 1),
      0 < γ ∧ 4 * (0 : ℝ) < γ ^ 2 ∧
      lambdaMinus 0 γ • (posPart z' - posPart z) - (velPart z' - velPart z) = 0 ∧
      posPart z' - posPart z ≠ 0 ∧
      (kineticCovMatrix 1 0 γ 1).PosDef) := by
  refine ⟨?_, ?_⟩
  · let z : PhaseSpace 1 := 0
    let dx : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1
    let dv : EuclideanSpace ℝ (Fin 1) := lambdaMinus 1 3 • dx
    let z' : PhaseSpace 1 := mkPhase dx dv
    refine ⟨1, 3, z, z', by norm_num, by norm_num, by norm_num, ?_, ?_,
      kineticCovMatrix_posDef 1 zero_lt_one (by norm_num)⟩
    · ext i; simp [z, z', dx, dv]
    · intro h
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0) h
      simp [z, z', dx] at h0
  · let z : PhaseSpace 1 := 0
    let dx : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1
    let dv : EuclideanSpace ℝ (Fin 1) := lambdaMinus 0 1 • dx
    let z' : PhaseSpace 1 := mkPhase dx dv
    refine ⟨1, z, z', by norm_num, by norm_num, ?_, ?_,
      kineticCovMatrix_posDef 1 zero_lt_one zero_lt_one⟩
    · ext i; simp [z, z', dx, dv]
    · intro h
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0) h
      simp [z, z', dx] at h0

end NonVacuityWitnesses

end Papers.arxiv_2605_31088
