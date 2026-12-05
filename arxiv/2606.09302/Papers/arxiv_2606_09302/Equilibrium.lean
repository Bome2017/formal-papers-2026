module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grégoire Lambrecht and Mathieu Laurière,
   "Inverse Problems for Costs and Controls in LQG MFGs via Mean Field Trajectories",
   arXiv:2606.09302 (v2), https://arxiv.org/abs/2606.09302. Original paper copyright (c) 2026
   Grégoire Lambrecht and Mathieu Laurière, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.RCLike.Basic
public import Papers.arxiv_2606_09302.Defs
public import Papers.arxiv_2606_09302.Riccati
public import Papers.arxiv_2606_09302.RiccatiBVP

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.Normed

/-!
# Forward-Backward Nash Equilibria, Trajectory/Control Mappings, and Terminal State Invertibility

Formalizes Section 2.1 (Definitions 2–3), Section 2.2 (Definitions 4–7), and Section 3.1
(Theorems 1–2 and Lemma 1) of Grégoire Lambrecht and Mathieu Laurière, *Inverse Problems for
Costs and Controls in LQG MFGs via Mean Field Trajectories* (`arXiv:2606.09302v2`, `body.tex`).

## Main declarations

* `Papers.arxiv_2606_09302.IsRiccatiPSol`, `IsSigmaLyapunovSol`, `IsMeanCostateBVPSol`,
  `IsNashEquilibriumTuple`, `IsNashEquilibrium`: forward-backward ODE/BVP characterization of
  LQG mean-field Nash equilibria (Definition 2).
* `Papers.arxiv_2606_09302.existsUnique_riccatiP`, `riccatiP`, `existsUnique_sigmaTraj`,
  `sigmaTraj`, `existsUnique_meanCostateBVP`, `meanTraj`, `costateTraj`,
  `existsUnique_nashEquilibrium`: well-posedness and uniqueness of the forward Nash equilibrium
  (Theorems 1 and 2).
* `Papers.arxiv_2606_09302.trajectoryMap`, `controlMap`, `obsOperator`,
  `LocallyIdentifiableControl`, `GloballyIdentifiableControl`, `IdentifiableQuantity`,
  `ConsistentCost`: trajectory, control, and observation operators and identifiability notions
  (Definitions 3–7).
* `Papers.arxiv_2606_09302.terminalMeanLinEquiv`,
  `linearIndependent_terminalMean_of_linearIndependent`: linearity, invertibility, and basis
  preservation of the initial-to-terminal mean map `x̄₀ ↦ x̄_T` (Lemma 1).

## Source correspondence

Corresponds to `arXiv:2606.09302v2` (`body.tex`):
* Section 2.1, Definition 2: `IsRiccatiPSol`, `IsSigmaLyapunovSol`,
  `IsMeanCostateBVPSol`, `IsNashEquilibriumTuple`, `IsNashEquilibrium`.
* Section 2.1, Definition 3: `trajectoryMap`, `trajectoryMap_mem_posDef`, `controlMap`.
* Section 2.2, Definitions 4–7 (with Definition 5 `\label{definition:identifiable-control}`):
  `obsOperator`, `LocallyIdentifiableControl`, `GloballyIdentifiableControl`,
  `IdentifiableQuantity`, `ConsistentCost`. Because Definition 5 in `body.tex` writes
  `F(γ₁, ψ_γ(ℐ))` without passing `(x̄₀, Σ₀)`, the formalized predicates pass the query
  initialization `(x̄₀, Σ₀)` explicitly to `F` (see `README.md`, Note 1).
* Section 3.1, Theorem 1: `existsUnique_riccatiP`, `riccatiP`.
* Section 3.1, Theorem 2 (`\label{theorem:existence_uniqueness_mfg_lqg}`):
  `existsUnique_meanCostateBVP`, `existsUnique_nashEquilibrium`.
* Section 3.1, Lemma 1 (`\label{lemma:barx0_mapsto_barxT}`): `terminalMeanLinEquiv`,
  `linearIndependent_terminalMean_of_linearIndependent`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2606_09302

open Set
open scoped ContDiff Matrix Matrix.Norms.Operator

attribute [local instance] Matrix.linftyOpTopologicalSpace

/-! ### 1. Forward-backward Nash equilibrium system (Definition 2) -/

/-- Backward Riccati equation `P'(t) + P(t) A + Aᵀ P(t) - P(t) B R⁻¹ Bᵀ P(t) + Q = 0` on
`[0, T]` with terminal condition `P(T) = Q_T`. -/
def IsRiccatiPSol {n : ℕ} (T : ℝ) (γ : LQGCoefficients n)
    (P : ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ t ∈ Icc 0 T,
    HasDerivWithinAt P
      (-(P t * γ.dyn.A + γ.dyn.Aᵀ * P t -
        P t * γ.dyn.B * γ.cost.R⁻¹ * γ.dyn.Bᵀ * P t + γ.cost.Q))
      (Icc 0 T) t) ∧
    P T = γ.cost.QT

/-- Definitional equation for `IsRiccatiPSol`. -/
theorem isRiccatiPSol_def {n : ℕ} (T : ℝ) (γ : LQGCoefficients n)
    (P : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsRiccatiPSol T γ P =
      ((∀ t ∈ Icc 0 T,
        HasDerivWithinAt P
          (-(P t * γ.dyn.A + γ.dyn.Aᵀ * P t -
            P t * γ.dyn.B * γ.cost.R⁻¹ * γ.dyn.Bᵀ * P t + γ.cost.Q))
          (Icc 0 T) t) ∧
        P T = γ.cost.QT) := rfl

/-- Characterization of `IsRiccatiPSol`. -/
@[grind =]
theorem isRiccatiPSol_iff {n : ℕ} {T : ℝ} {γ : LQGCoefficients n}
    {P : ℝ → Matrix (Fin n) (Fin n) ℝ} :
    IsRiccatiPSol T γ P ↔
      ((∀ t ∈ Icc 0 T,
        HasDerivWithinAt P
          (-(P t * γ.dyn.A + γ.dyn.Aᵀ * P t -
            P t * γ.dyn.B * γ.cost.R⁻¹ * γ.dyn.Bᵀ * P t + γ.cost.Q))
          (Icc 0 T) t) ∧
        P T = γ.cost.QT) := Iff.rfl

/-- Covariance Lyapunov differential equation on `[0, T]` with initial condition `Σ(0) = Σ₀`. -/
def IsSigmaLyapunovSol {n : ℕ} (T : ℝ) (γ : LQGCoefficients n)
    (P : ℝ → Matrix (Fin n) (Fin n) ℝ) (Sig₀ : Matrix (Fin n) (Fin n) ℝ)
    (Sig : ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ t ∈ Icc 0 T,
    HasDerivWithinAt Sig
      ((γ.dyn.A - γ.dyn.B * γ.cost.R⁻¹ * γ.dyn.Bᵀ * P t) * Sig t +
        Sig t * (γ.dyn.A - γ.dyn.B * γ.cost.R⁻¹ * γ.dyn.Bᵀ * P t)ᵀ +
        (2 : ℝ) • γ.dyn.noiseDiff)
      (Icc 0 T) t) ∧
    Sig 0 = Sig₀

/-- Definitional equation for `IsSigmaLyapunovSol`. -/
theorem isSigmaLyapunovSol_def {n : ℕ} (T : ℝ) (γ : LQGCoefficients n)
    (P : ℝ → Matrix (Fin n) (Fin n) ℝ) (Sig₀ : Matrix (Fin n) (Fin n) ℝ)
    (Sig : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsSigmaLyapunovSol T γ P Sig₀ Sig =
      ((∀ t ∈ Icc 0 T,
        HasDerivWithinAt Sig
          ((γ.dyn.A - γ.dyn.B * γ.cost.R⁻¹ * γ.dyn.Bᵀ * P t) * Sig t +
            Sig t * (γ.dyn.A - γ.dyn.B * γ.cost.R⁻¹ * γ.dyn.Bᵀ * P t)ᵀ +
            (2 : ℝ) • γ.dyn.noiseDiff)
          (Icc 0 T) t) ∧
        Sig 0 = Sig₀) := rfl

/-- Characterization of `IsSigmaLyapunovSol`. -/
@[grind =]
theorem isSigmaLyapunovSol_iff {n : ℕ} {T : ℝ} {γ : LQGCoefficients n}
    {P : ℝ → Matrix (Fin n) (Fin n) ℝ} {Sig₀ : Matrix (Fin n) (Fin n) ℝ}
    {Sig : ℝ → Matrix (Fin n) (Fin n) ℝ} :
    IsSigmaLyapunovSol T γ P Sig₀ Sig ↔
      ((∀ t ∈ Icc 0 T,
        HasDerivWithinAt Sig
          ((γ.dyn.A - γ.dyn.B * γ.cost.R⁻¹ * γ.dyn.Bᵀ * P t) * Sig t +
            Sig t * (γ.dyn.A - γ.dyn.B * γ.cost.R⁻¹ * γ.dyn.Bᵀ * P t)ᵀ +
            (2 : ℝ) • γ.dyn.noiseDiff)
          (Icc 0 T) t) ∧
        Sig 0 = Sig₀) := Iff.rfl

/-- Coupled forward-backward mean and costate boundary value problem on `[0, T]`:
`x̄'(t) = (A - B R⁻¹ Bᵀ P(t)) x̄(t) - B R⁻¹ Bᵀ r(t)`,
`r'(t) = -((Aᵀ - P(t) B R⁻¹ Bᵀ) r(t) + (1/2) Q̄ x̄(t))`, `x̄(0) = x₀`, `r(T) = (1/2) Q̄_T x̄(T)`. -/
def IsMeanCostateBVPSol {n : ℕ} (T : ℝ) (γ : LQGCoefficients n)
    (P : ℝ → Matrix (Fin n) (Fin n) ℝ) (x₀ : Fin n → ℝ)
    (barx r : ℝ → Fin n → ℝ) : Prop :=
  (∀ t ∈ Icc 0 T,
    HasDerivWithinAt barx
      ((γ.dyn.A - γ.dyn.B * γ.cost.R⁻¹ * γ.dyn.Bᵀ * P t) *ᵥ barx t -
        (γ.dyn.B * γ.cost.R⁻¹ * γ.dyn.Bᵀ) *ᵥ r t)
      (Icc 0 T) t) ∧
    (∀ t ∈ Icc 0 T,
      HasDerivWithinAt r
        (-((γ.dyn.Aᵀ - P t * γ.dyn.B * γ.cost.R⁻¹ * γ.dyn.Bᵀ) *ᵥ r t +
          (1 / 2 : ℝ) • (γ.cost.QBar *ᵥ barx t)))
        (Icc 0 T) t) ∧
    barx 0 = x₀ ∧
    r T = (1 / 2 : ℝ) • (γ.cost.QTBar *ᵥ barx T)

/-- Definitional equation for `IsMeanCostateBVPSol`. -/
theorem isMeanCostateBVPSol_def {n : ℕ} (T : ℝ) (γ : LQGCoefficients n)
    (P : ℝ → Matrix (Fin n) (Fin n) ℝ) (x₀ : Fin n → ℝ) (barx r : ℝ → Fin n → ℝ) :
    IsMeanCostateBVPSol T γ P x₀ barx r =
      ((∀ t ∈ Icc 0 T,
        HasDerivWithinAt barx
          ((γ.dyn.A - γ.dyn.B * γ.cost.R⁻¹ * γ.dyn.Bᵀ * P t) *ᵥ barx t -
            (γ.dyn.B * γ.cost.R⁻¹ * γ.dyn.Bᵀ) *ᵥ r t)
          (Icc 0 T) t) ∧
        (∀ t ∈ Icc 0 T,
          HasDerivWithinAt r
            (-((γ.dyn.Aᵀ - P t * γ.dyn.B * γ.cost.R⁻¹ * γ.dyn.Bᵀ) *ᵥ r t +
              (1 / 2 : ℝ) • (γ.cost.QBar *ᵥ barx t)))
            (Icc 0 T) t) ∧
        barx 0 = x₀ ∧
        r T = (1 / 2 : ℝ) • (γ.cost.QTBar *ᵥ barx T)) := rfl

/-- Characterization of `IsMeanCostateBVPSol`. -/
@[grind =]
theorem isMeanCostateBVPSol_iff {n : ℕ} {T : ℝ} {γ : LQGCoefficients n}
    {P : ℝ → Matrix (Fin n) (Fin n) ℝ} {x₀ : Fin n → ℝ} {barx r : ℝ → Fin n → ℝ} :
    IsMeanCostateBVPSol T γ P x₀ barx r ↔
      ((∀ t ∈ Icc 0 T,
        HasDerivWithinAt barx
          ((γ.dyn.A - γ.dyn.B * γ.cost.R⁻¹ * γ.dyn.Bᵀ * P t) *ᵥ barx t -
            (γ.dyn.B * γ.cost.R⁻¹ * γ.dyn.Bᵀ) *ᵥ r t)
          (Icc 0 T) t) ∧
        (∀ t ∈ Icc 0 T,
          HasDerivWithinAt r
            (-((γ.dyn.Aᵀ - P t * γ.dyn.B * γ.cost.R⁻¹ * γ.dyn.Bᵀ) *ᵥ r t +
              (1 / 2 : ℝ) • (γ.cost.QBar *ᵥ barx t)))
            (Icc 0 T) t) ∧
        barx 0 = x₀ ∧
        r T = (1 / 2 : ℝ) • (γ.cost.QTBar *ᵥ barx T)) := Iff.rfl

/-- Full forward-backward LQG mean field game system solution `(P, Σ, x̄, r)`. -/
def IsNashEquilibriumTuple {n : ℕ} (T : ℝ) (γ : LQGCoefficients n)
    (x₀ : Fin n → ℝ) (Sig₀ : Matrix (Fin n) (Fin n) ℝ)
    (P Sig : ℝ → Matrix (Fin n) (Fin n) ℝ) (barx r : ℝ → Fin n → ℝ) : Prop :=
  IsRiccatiPSol T γ P ∧ IsSigmaLyapunovSol T γ P Sig₀ Sig ∧ IsMeanCostateBVPSol T γ P x₀ barx r

/-- Operational Nash equilibrium trajectory predicate (Definition 2). -/
def IsNashEquilibrium {n : ℕ} (T : ℝ) (γ : LQGCoefficients n)
    (x₀ : Fin n → ℝ) (Sig₀ : Matrix (Fin n) (Fin n) ℝ)
    (barx : ℝ → Fin n → ℝ) (Sig : ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ P r, IsNashEquilibriumTuple T γ x₀ Sig₀ P Sig barx r

/-! ### 2. Well-posedness and uniqueness of Nash equilibrium (Theorems 1 and 2) -/

private lemma posSemidef_controlGram {n : ℕ} {γ : LQGCoefficients n}
    (hγ : γ ∈ admissibleParamSet n) :
    (γ.dyn.B * γ.cost.R⁻¹ * γ.dyn.Bᵀ).PosSemidef := by
  have hRinv : γ.cost.R⁻¹.PosSemidef := hγ.2.1.inv.posSemidef
  simpa [Matrix.mul_assoc] using hRinv.mul_mul_conjTranspose_same γ.dyn.B

private lemma riccatiP_rhs_eq {n : ℕ} (γ : LQGCoefficients n) (M : Matrix (Fin n) (Fin n) ℝ) :
    -(M * γ.dyn.A + γ.dyn.Aᵀ * M - M * γ.dyn.B * γ.cost.R⁻¹ * γ.dyn.Bᵀ * M + γ.cost.Q) =
      -(γ.dyn.A)ᵀ * M - M * γ.dyn.A - γ.cost.Q +
        M * (γ.dyn.B * γ.cost.R⁻¹ * γ.dyn.Bᵀ) * M := by
  simp only [Matrix.neg_mul, Matrix.mul_assoc]; abel

/-- **Theorem 1**: for `0 ≤ T` and `γ ∈ admissibleParamSet n`, there exists a unique `C¹`
positive-semidefinite solution `P` on `[0, T]` to the backward Riccati equation with `P(T) = Q_T`.
-/
theorem existsUnique_riccatiP {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {γ : LQGCoefficients n}
    (hγ : γ ∈ admissibleParamSet n) :
    ∃ P : ℝ → Matrix (Fin n) (Fin n) ℝ,
      ContDiffOn ℝ 1 P (Icc 0 T) ∧
      IsRiccatiPSol T γ P ∧
      (∀ t ∈ Icc 0 T, (P t).PosSemidef) ∧
      ∀ P' : ℝ → Matrix (Fin n) (Fin n) ℝ, IsRiccatiPSol T γ P' → EqOn P' P (Icc 0 T) := by
  obtain ⟨P, hPT, hP_c1, hP_sol, hP_psd⟩ := exists_backwardRiccati_Icc hT
    (A := fun _ ↦ γ.dyn.A) (Q := fun _ ↦ γ.cost.Q)
    (S := fun _ ↦ γ.dyn.B * γ.cost.R⁻¹ * γ.dyn.Bᵀ)
    continuousOn_const continuousOn_const continuousOn_const
    (fun _ _ ↦ hγ.2.2.1) (fun _ _ ↦ posSemidef_controlGram hγ) hγ.2.2.2.1
  have hP_ric : IsRiccatiPSol T γ P :=
    ⟨fun t ht ↦ (hP_sol t ht).congr_deriv (riccatiP_rhs_eq γ (P t)).symm, hPT⟩
  refine ⟨P, hP_c1, hP_ric, hP_psd, fun P' hP' ↦ ?_⟩
  exact eqOn_Icc_of_generalRiccati_terminal
    (A_L := fun _ ↦ -(γ.dyn.A)ᵀ) (A_R := fun _ ↦ -γ.dyn.A)
    (B_quad := fun _ ↦ γ.dyn.B * γ.cost.R⁻¹ * γ.dyn.Bᵀ) (C_const := fun _ ↦ -γ.cost.Q)
    continuousOn_const continuousOn_const continuousOn_const
    (fun t ht ↦ (hP'.1 t ht).congr_deriv (by
      rw [riccatiP_rhs_eq]
      simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]; abel))
    (fun t ht ↦ (hP_sol t ht).congr_deriv (by
      simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]; abel))
    (hP'.2.trans hPT.symm)

/-- Canonical Riccati solution `P : ℝ → Matrix (Fin n) (Fin n) ℝ` associated to `(T, γ)`. -/
def riccatiP {n : ℕ} (T : ℝ) (γ : LQGCoefficients n) : ℝ → Matrix (Fin n) (Fin n) ℝ := by
  classical
  exact if h : 0 ≤ T ∧ γ ∈ admissibleParamSet n then
    (existsUnique_riccatiP h.1 h.2).choose
  else 0

private lemma riccatiP_eq_choose {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {γ : LQGCoefficients n}
    (hγ : γ ∈ admissibleParamSet n) :
    riccatiP T γ = (existsUnique_riccatiP hT hγ).choose := by
  classical
  unfold riccatiP
  split_ifs with hif
  · rfl
  · exact absurd ⟨hT, hγ⟩ hif

theorem contDiffOn_riccatiP {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {γ : LQGCoefficients n}
    (hγ : γ ∈ admissibleParamSet n) : ContDiffOn ℝ 1 (riccatiP T γ) (Icc 0 T) := by
  rw [riccatiP_eq_choose hT hγ]
  exact (existsUnique_riccatiP hT hγ).choose_spec.1

theorem isRiccatiPSol_riccatiP {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {γ : LQGCoefficients n}
    (hγ : γ ∈ admissibleParamSet n) : IsRiccatiPSol T γ (riccatiP T γ) := by
  rw [riccatiP_eq_choose hT hγ]
  exact (existsUnique_riccatiP hT hγ).choose_spec.2.1

theorem posSemidef_riccatiP {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {γ : LQGCoefficients n}
    (hγ : γ ∈ admissibleParamSet n) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (riccatiP T γ t).PosSemidef := by
  rw [riccatiP_eq_choose hT hγ]
  exact (existsUnique_riccatiP hT hγ).choose_spec.2.2.1 t ht

theorem eqOn_Icc_riccatiP_of_isRiccatiPSol {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {γ : LQGCoefficients n} (hγ : γ ∈ admissibleParamSet n)
    {P' : ℝ → Matrix (Fin n) (Fin n) ℝ} (hP' : IsRiccatiPSol T γ P') :
    EqOn P' (riccatiP T γ) (Icc 0 T) := by
  rw [riccatiP_eq_choose hT hγ]
  exact (existsUnique_riccatiP hT hγ).choose_spec.2.2.2 P' hP'

/-- Closed-loop drift matrix `M(t) = A - B R⁻¹ Bᵀ P(t)`. -/
def closedLoopDrift {n : ℕ} (T : ℝ) (γ : LQGCoefficients n) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  γ.dyn.A - γ.dyn.B * γ.cost.R⁻¹ * γ.dyn.Bᵀ * riccatiP T γ t

/-- Definitional equation for `closedLoopDrift`. -/
theorem closedLoopDrift_def {n : ℕ} (T : ℝ) (γ : LQGCoefficients n) (t : ℝ) :
    closedLoopDrift T γ t = γ.dyn.A - γ.dyn.B * γ.cost.R⁻¹ * γ.dyn.Bᵀ * riccatiP T γ t := rfl

theorem contDiffOn_closedLoopDrift {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {γ : LQGCoefficients n}
    (hγ : γ ∈ admissibleParamSet n) : ContDiffOn ℝ 1 (closedLoopDrift T γ) (Icc 0 T) :=
  contDiffOn_const.sub (contDiffOn_const.mul (contDiffOn_riccatiP hT hγ))

/-- Existence and uniqueness on `[0, T]` for the covariance Lyapunov equation with initial
condition `Σ(0) = Σ₀`. -/
theorem existsUnique_sigmaTraj {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {γ : LQGCoefficients n}
    (hγ : γ ∈ admissibleParamSet n) (Sig₀ : Matrix (Fin n) (Fin n) ℝ) :
    ∃ Sig : ℝ → Matrix (Fin n) (Fin n) ℝ,
      ContDiffOn ℝ 1 Sig (Icc 0 T) ∧
      IsSigmaLyapunovSol T γ (riccatiP T γ) Sig₀ Sig ∧
      ∀ Sig' : ℝ → Matrix (Fin n) (Fin n) ℝ,
        IsSigmaLyapunovSol T γ (riccatiP T γ) Sig₀ Sig' → EqOn Sig' Sig (Icc 0 T) := by
  have hM := (contDiffOn_closedLoopDrift hT hγ).continuousOn
  obtain ⟨Sig, hSig0, hSig_c1, hSig_deriv⟩ := exists_lyapunov_ode_Icc hT hM
    (N := fun _ ↦ (2 : ℝ) • γ.dyn.noiseDiff) continuousOn_const Sig₀
  refine ⟨Sig, hSig_c1, ⟨hSig_deriv, hSig0⟩, fun Sig' hSig' ↦
    eqOn_Icc_of_lyapunov_ode hM hSig'.1 hSig_deriv (hSig'.2.trans hSig0.symm)⟩

/-- Canonical covariance trajectory `Σ : ℝ → Matrix (Fin n) (Fin n) ℝ` for `(T, γ, Σ₀)`. -/
def sigmaTraj {n : ℕ} (T : ℝ) (γ : LQGCoefficients n) (Sig₀ : Matrix (Fin n) (Fin n) ℝ) :
    ℝ → Matrix (Fin n) (Fin n) ℝ := by
  classical
  exact if h : 0 ≤ T ∧ γ ∈ admissibleParamSet n then
    (existsUnique_sigmaTraj h.1 h.2 Sig₀).choose
  else 0

private lemma sigmaTraj_eq_choose {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {γ : LQGCoefficients n}
    (hγ : γ ∈ admissibleParamSet n) (Sig₀ : Matrix (Fin n) (Fin n) ℝ) :
    sigmaTraj T γ Sig₀ = (existsUnique_sigmaTraj hT hγ Sig₀).choose := by
  classical
  unfold sigmaTraj
  split_ifs with hif
  · rfl
  · exact absurd ⟨hT, hγ⟩ hif

theorem contDiffOn_sigmaTraj {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {γ : LQGCoefficients n}
    (hγ : γ ∈ admissibleParamSet n) (Sig₀ : Matrix (Fin n) (Fin n) ℝ) :
    ContDiffOn ℝ 1 (sigmaTraj T γ Sig₀) (Icc 0 T) := by
  rw [sigmaTraj_eq_choose hT hγ Sig₀]
  exact (existsUnique_sigmaTraj hT hγ Sig₀).choose_spec.1

theorem isSigmaLyapunovSol_sigmaTraj {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {γ : LQGCoefficients n}
    (hγ : γ ∈ admissibleParamSet n) (Sig₀ : Matrix (Fin n) (Fin n) ℝ) :
    IsSigmaLyapunovSol T γ (riccatiP T γ) Sig₀ (sigmaTraj T γ Sig₀) := by
  rw [sigmaTraj_eq_choose hT hγ Sig₀]
  exact (existsUnique_sigmaTraj hT hγ Sig₀).choose_spec.2.1

theorem posSemidef_sigmaTraj {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {γ : LQGCoefficients n}
    (hγ : γ ∈ admissibleParamSet n) {Sig₀ : Matrix (Fin n) (Fin n) ℝ} (hSig₀ : Sig₀.PosSemidef)
    {t : ℝ} (ht : t ∈ Icc 0 T) : (sigmaTraj T γ Sig₀ t).PosSemidef := by
  have hsol := isSigmaLyapunovSol_sigmaTraj hT hγ Sig₀
  exact posSemidef_of_lyapunov_ode (contDiffOn_closedLoopDrift hT hγ).continuousOn
    (fun _ _ ↦ γ.dyn.posSemidef_two_smul_noiseDiff) hSig₀ hsol.2 hsol.1 t ht

theorem posDef_sigmaTraj {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {γ : LQGCoefficients n}
    (hγ : γ ∈ admissibleParamSet n) {Sig₀ : Matrix (Fin n) (Fin n) ℝ} (hSig₀ : Sig₀.PosDef)
    {t : ℝ} (ht : t ∈ Icc 0 T) : (sigmaTraj T γ Sig₀ t).PosDef := by
  have hsol := isSigmaLyapunovSol_sigmaTraj hT hγ Sig₀
  exact posDef_of_lyapunov_ode (contDiffOn_closedLoopDrift hT hγ).continuousOn
    (fun _ _ ↦ γ.dyn.posSemidef_two_smul_noiseDiff) hSig₀ hsol.2 hsol.1 t ht

theorem exists_forwardDecouplingZ_of_riccatiP {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {γ : LQGCoefficients n}
    (hγ : γ ∈ admissibleParamSet n) (P : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hP_c1 : ContDiffOn ℝ 1 P (Icc 0 T))
    (hP_psd : ∀ t ∈ Icc 0 T, (P t).PosSemidef) :
    ∃ Z : ℝ → Matrix (Fin n) (Fin n) ℝ,
      Z 0 = 0 ∧
      IsForwardRiccatiSolOn
        (fun t ↦ γ.dyn.A - γ.dyn.B * γ.cost.R⁻¹ * γ.dyn.Bᵀ * P t)
        (fun _ ↦ -(γ.dyn.B * γ.cost.R⁻¹ * γ.dyn.Bᵀ))
        (fun _ ↦ -((1 / 2 : ℝ) • γ.cost.QBar))
        (fun t ↦ -(γ.dyn.Aᵀ - P t * γ.dyn.B * γ.cost.R⁻¹ * γ.dyn.Bᵀ))
        Z (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, (-Z t).PosSemidef) := by
  let rev : ℝ → ℝ := fun s ↦ T - s
  have hrev_maps : MapsTo rev (Icc 0 T) (Icc 0 T) :=
    fun s hs ↦ ⟨sub_nonneg.mpr hs.2, by linarith [hs.1]⟩
  have hrev_cont : ContinuousOn rev (Icc 0 T) := (continuous_const.sub continuous_id).continuousOn
  let U : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun s ↦ γ.dyn.A - γ.dyn.B * γ.cost.R⁻¹ * γ.dyn.Bᵀ * P (rev s)
  have hU_cont : ContinuousOn U (Icc 0 T) :=
    (continuousOn_const.sub (continuousOn_const.mul hP_c1.continuousOn)).comp hrev_cont hrev_maps
  have hU_tr_cont : ContinuousOn (fun s ↦ (U s)ᵀ) (Icc 0 T) :=
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
      (continuous_apply i).comp_continuousOn ((continuous_apply j).comp_continuousOn hU_cont)
  obtain ⟨V, hVT, -, hV_sol, hV_psd⟩ := exists_backwardRiccati_Icc hT
    (A := fun s ↦ (U s)ᵀ) (Q := fun _ ↦ γ.dyn.B * γ.cost.R⁻¹ * γ.dyn.Bᵀ)
    (S := fun _ ↦ (1 / 2 : ℝ) • γ.cost.QBar)
    hU_tr_cont continuousOn_const continuousOn_const
    (fun _ _ ↦ posSemidef_controlGram hγ)
    (fun _ _ ↦ hγ.2.2.2.2.1.smul (by norm_num))
    Matrix.PosSemidef.zero
  let Z : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ -V (rev t)
  refine ⟨Z, by simp [Z, rev, hVT], fun t ht ↦ ?_, fun t ht ↦ by
    simpa [Z] using hV_psd (rev t) (hrev_maps ht)⟩
  have hcomp := ((hV_sol (rev t) (hrev_maps ht)).scomp t
    ((hasDerivAt_id' t).const_sub T).hasDerivWithinAt hrev_maps).neg
  have hrev_t : rev (rev t) = t := by simp [rev]
  have hP_symm : (P t).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp (hP_psd t ht).isHermitian
  have hU_tr : (U (rev t))ᵀ = γ.dyn.Aᵀ - P t * γ.dyn.B * γ.cost.R⁻¹ * γ.dyn.Bᵀ := by
    have hRinv_symm : γ.cost.R⁻¹ᵀ = γ.cost.R⁻¹ := by
      rw [Matrix.transpose_nonsing_inv,
        (Matrix.isHermitian_iff_isSymm.mp hγ.2.1.isHermitian).eq]
    simp only [U, hrev_t, Matrix.transpose_sub, Matrix.transpose_mul,
      hP_symm.eq, hRinv_symm, Matrix.transpose_transpose, Matrix.mul_assoc]
  refine hcomp.congr_deriv ?_
  dsimp only [Z]
  rw [neg_one_smul, neg_neg, Matrix.transpose_transpose, hU_tr]
  simp only [U, hrev_t, Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_sub]
  norm_num
  abel

lemma exists_forwardDecouplingZ {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {γ : LQGCoefficients n}
    (hγ : γ ∈ admissibleParamSet n) :
    ∃ Z : ℝ → Matrix (Fin n) (Fin n) ℝ,
      Z 0 = 0 ∧
      IsForwardRiccatiSolOn
        (fun t ↦ closedLoopDrift T γ t)
        (fun _ ↦ -(γ.dyn.B * γ.cost.R⁻¹ * γ.dyn.Bᵀ))
        (fun _ ↦ -((1 / 2 : ℝ) • γ.cost.QBar))
        (fun t ↦ -(γ.dyn.Aᵀ - riccatiP T γ t * γ.dyn.B * γ.cost.R⁻¹ * γ.dyn.Bᵀ))
        Z (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, (-Z t).PosSemidef) :=
  exists_forwardDecouplingZ_of_riccatiP hT hγ (riccatiP T γ) (contDiffOn_riccatiP hT hγ)
    (fun _ ht ↦ posSemidef_riccatiP hT hγ ht)

private lemma meanCostateBVP_iff_isLinearBVPSolOn {n : ℕ} (T : ℝ) (γ : LQGCoefficients n)
    (P : ℝ → Matrix (Fin n) (Fin n) ℝ) (x₀ : Fin n → ℝ) (barx r : ℝ → Fin n → ℝ) :
    IsMeanCostateBVPSol T γ P x₀ barx r ↔
      IsLinearBVPSolOn T
        (fun t ↦ γ.dyn.A - γ.dyn.B * γ.cost.R⁻¹ * γ.dyn.Bᵀ * P t)
        (fun _ ↦ -(γ.dyn.B * γ.cost.R⁻¹ * γ.dyn.Bᵀ))
        (fun _ ↦ -((1 / 2 : ℝ) • γ.cost.QBar))
        (fun t ↦ -(γ.dyn.Aᵀ - P t * γ.dyn.B * γ.cost.R⁻¹ * γ.dyn.Bᵀ))
        ((1 / 2 : ℝ) • γ.cost.QTBar) x₀ barx r := by
  simp only [IsMeanCostateBVPSol, isLinearBVPSolOn_def, ← Matrix.neg_mulVec, ← Matrix.smul_mulVec,
    sub_eq_add_neg, neg_add, neg_neg, add_comm]

private theorem existsUnique_meanCostateBVP_of_riccatiP {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {γ : LQGCoefficients n} (hγ : γ ∈ admissibleParamSet n)
    (P : ℝ → Matrix (Fin n) (Fin n) ℝ) (hP_c1 : ContDiffOn ℝ 1 P (Icc 0 T))
    (hP_psd : ∀ t ∈ Icc 0 T, (P t).PosSemidef) (x₀ : Fin n → ℝ) :
    ∃ barx r : ℝ → Fin n → ℝ,
      ContDiffOn ℝ 1 barx (Icc 0 T) ∧
      ContDiffOn ℝ 1 r (Icc 0 T) ∧
      IsMeanCostateBVPSol T γ P x₀ barx r ∧
      ∀ barx' r' : ℝ → Fin n → ℝ,
        IsMeanCostateBVPSol T γ P x₀ barx' r' →
        EqOn barx' barx (Icc 0 T) ∧ EqOn r' r (Icc 0 T) := by
  obtain ⟨Z, hZ0, hZ_sol, hZ_neg_psd⟩ :=
    exists_forwardDecouplingZ_of_riccatiP hT hγ P hP_c1 hP_psd
  have hP_entry : ∀ i j : Fin n, ContinuousOn (fun t ↦ P t i j) (Icc 0 T) := fun i j ↦
    (continuous_apply j).comp_continuousOn
      ((continuous_apply i).comp_continuousOn hP_c1.continuousOn)
  have hsum_cont : ∀ (s : Finset (Fin n)) (f : Fin n → ℝ → ℝ),
      (∀ k ∈ s, ContinuousOn (f k) (Icc 0 T)) →
      ContinuousOn (fun t ↦ ∑ k ∈ s, f k t) (Icc 0 T) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _ _; simpa using continuousOn_const
    | @insert a s ha ih =>
      intro f hf
      have heq : (fun t ↦ ∑ k ∈ insert a s, f k t) = fun t ↦ f a t + ∑ k ∈ s, f k t :=
        funext fun t ↦ Finset.sum_insert ha
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih f fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))
  have hM₁₁_cont : ContinuousOn
      (fun t ↦ γ.dyn.A - γ.dyn.B * γ.cost.R⁻¹ * γ.dyn.Bᵀ * P t) (Icc 0 T) := by
    refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
    simp only [Matrix.sub_apply, Matrix.mul_apply]
    exact continuousOn_const.sub (hsum_cont _ _ fun k _ ↦
      continuousOn_const.mul (hP_entry k j))
  have hM₂₂_cont : ContinuousOn
      (fun t ↦ -(γ.dyn.Aᵀ - P t * γ.dyn.B * γ.cost.R⁻¹ * γ.dyn.Bᵀ)) (Icc 0 T) := by
    refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
    simp only [Matrix.neg_apply, Matrix.sub_apply, Matrix.mul_apply]
    exact (continuousOn_const.sub (hsum_cont _ _ fun k _ ↦
      (hsum_cont _ _ fun l _ ↦
        (hsum_cont _ _ fun m _ ↦ (hP_entry i m).mul continuousOn_const).mul
          continuousOn_const).mul continuousOn_const)).neg
  have hKT_psd : ((1 / 2 : ℝ) • γ.cost.QTBar).PosSemidef := hγ.2.2.2.2.2.smul (by norm_num)
  have hdet : (((1 / 2 : ℝ) • γ.cost.QTBar) * Z T - 1).det ≠ 0 :=
    (isUnit_one_sub_mul_of_neg_posSemidef_of_posSemidef
      (hZ_neg_psd T ⟨hT, le_rfl⟩) hKT_psd).2.2.2
  obtain ⟨barx, r, hbx_c1, hr_c1, hbvp⟩ := exists_linearBVP_of_forwardRiccati hT
    hM₁₁_cont continuousOn_const continuousOn_const hM₂₂_cont hZ_sol hZ0
    ((1 / 2 : ℝ) • γ.cost.QTBar) hdet x₀
  refine ⟨barx, r, hbx_c1, hr_c1, (meanCostateBVP_iff_isLinearBVPSolOn T γ P x₀ barx r).mpr hbvp,
    fun barx' r' h' ↦ eqOn_linearBVP_of_forwardRiccati hT hM₁₁_cont continuousOn_const
      hM₂₂_cont hZ_sol hZ0 hdet
      ((meanCostateBVP_iff_isLinearBVPSolOn T γ P x₀ barx' r').mp h') hbvp⟩

/-- **Theorem 2 (coupled BVP)**: for `0 ≤ T`, `γ ∈ admissibleParamSet n`, and `x₀ : Fin n → ℝ`,
there exists a unique `C¹` solution `(x̄, r)` on `[0, T]` to the coupled mean-costate boundary
value problem. -/
theorem existsUnique_meanCostateBVP {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {γ : LQGCoefficients n}
    (hγ : γ ∈ admissibleParamSet n) (x₀ : Fin n → ℝ) :
    ∃ barx r : ℝ → Fin n → ℝ,
      ContDiffOn ℝ 1 barx (Icc 0 T) ∧
      ContDiffOn ℝ 1 r (Icc 0 T) ∧
      IsMeanCostateBVPSol T γ (riccatiP T γ) x₀ barx r ∧
      ∀ barx' r' : ℝ → Fin n → ℝ,
        IsMeanCostateBVPSol T γ (riccatiP T γ) x₀ barx' r' →
        EqOn barx' barx (Icc 0 T) ∧ EqOn r' r (Icc 0 T) :=
  existsUnique_meanCostateBVP_of_riccatiP hT hγ (riccatiP T γ) (contDiffOn_riccatiP hT hγ)
    (fun _ ht ↦ posSemidef_riccatiP hT hγ ht) x₀

/-- Canonical mean trajectory `x̄ : ℝ → Fin n → ℝ` for `(T, γ, x₀)`. -/
def meanTraj {n : ℕ} (T : ℝ) (γ : LQGCoefficients n) (x₀ : Fin n → ℝ) : ℝ → Fin n → ℝ := by
  classical
  exact if h : 0 ≤ T ∧ γ ∈ admissibleParamSet n then
    (existsUnique_meanCostateBVP h.1 h.2 x₀).choose
  else 0

/-- Canonical costate trajectory `r : ℝ → Fin n → ℝ` for `(T, γ, x₀)`. -/
def costateTraj {n : ℕ} (T : ℝ) (γ : LQGCoefficients n) (x₀ : Fin n → ℝ) : ℝ → Fin n → ℝ := by
  classical
  exact if h : 0 ≤ T ∧ γ ∈ admissibleParamSet n then
    (existsUnique_meanCostateBVP h.1 h.2 x₀).choose_spec.choose
  else 0

private lemma meanTraj_eq_choose {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {γ : LQGCoefficients n}
    (hγ : γ ∈ admissibleParamSet n) (x₀ : Fin n → ℝ) :
    meanTraj T γ x₀ = (existsUnique_meanCostateBVP hT hγ x₀).choose := by
  classical
  unfold meanTraj
  split_ifs with hif
  · rfl
  · exact absurd ⟨hT, hγ⟩ hif

private lemma costateTraj_eq_choose {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {γ : LQGCoefficients n}
    (hγ : γ ∈ admissibleParamSet n) (x₀ : Fin n → ℝ) :
    costateTraj T γ x₀ = (existsUnique_meanCostateBVP hT hγ x₀).choose_spec.choose := by
  classical
  unfold costateTraj
  split_ifs with hif
  · rfl
  · exact absurd ⟨hT, hγ⟩ hif

theorem contDiffOn_meanTraj {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {γ : LQGCoefficients n}
    (hγ : γ ∈ admissibleParamSet n) (x₀ : Fin n → ℝ) :
    ContDiffOn ℝ 1 (meanTraj T γ x₀) (Icc 0 T) := by
  rw [meanTraj_eq_choose hT hγ x₀]
  exact (existsUnique_meanCostateBVP hT hγ x₀).choose_spec.choose_spec.1

theorem contDiffOn_costateTraj {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {γ : LQGCoefficients n}
    (hγ : γ ∈ admissibleParamSet n) (x₀ : Fin n → ℝ) :
    ContDiffOn ℝ 1 (costateTraj T γ x₀) (Icc 0 T) := by
  rw [costateTraj_eq_choose hT hγ x₀]
  exact (existsUnique_meanCostateBVP hT hγ x₀).choose_spec.choose_spec.2.1

theorem isMeanCostateBVPSol_meanTraj_costateTraj {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {γ : LQGCoefficients n} (hγ : γ ∈ admissibleParamSet n) (x₀ : Fin n → ℝ) :
    IsMeanCostateBVPSol T γ (riccatiP T γ) x₀ (meanTraj T γ x₀) (costateTraj T γ x₀) := by
  rw [meanTraj_eq_choose hT hγ x₀, costateTraj_eq_choose hT hγ x₀]
  exact (existsUnique_meanCostateBVP hT hγ x₀).choose_spec.choose_spec.2.2.1

/-- **Theorem 2 (Nash equilibrium existence and uniqueness)**: for `0 ≤ T`,
`γ ∈ admissibleParamSet n`, and `(x₀, Sig₀)`, there exists a unique solution `(P, Σ, x̄, r)` on
`[0, T]` to the forward-backward Nash equilibrium system. -/
theorem existsUnique_nashEquilibrium {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {γ : LQGCoefficients n}
    (hγ : γ ∈ admissibleParamSet n) (x₀ : Fin n → ℝ) (Sig₀ : Matrix (Fin n) (Fin n) ℝ) :
    ∃ P Sig barx r,
      IsNashEquilibriumTuple T γ x₀ Sig₀ P Sig barx r ∧
      ∀ P' Sig' barx' r',
        IsNashEquilibriumTuple T γ x₀ Sig₀ P' Sig' barx' r' →
        EqOn P' P (Icc 0 T) ∧ EqOn Sig' Sig (Icc 0 T) ∧
          EqOn barx' barx (Icc 0 T) ∧ EqOn r' r (Icc 0 T) := by
  refine ⟨riccatiP T γ, sigmaTraj T γ Sig₀, meanTraj T γ x₀, costateTraj T γ x₀,
    ⟨isRiccatiPSol_riccatiP hT hγ, isSigmaLyapunovSol_sigmaTraj hT hγ Sig₀,
      isMeanCostateBVPSol_meanTraj_costateTraj hT hγ x₀⟩, ?_⟩
  intro P' Sig' barx' r' ⟨hP', hSig', hbx'⟩
  have hP_eq : EqOn P' (riccatiP T γ) (Icc 0 T) := eqOn_Icc_riccatiP_of_isRiccatiPSol hT hγ hP'
  have hSig_as_P : IsSigmaLyapunovSol T γ (riccatiP T γ) Sig₀ Sig' := by
    refine ⟨fun t ht ↦ (hSig'.1 t ht).congr_deriv ?_, hSig'.2⟩
    rw [hP_eq ht]
  have hbx_as_P : IsMeanCostateBVPSol T γ (riccatiP T γ) x₀ barx' r' := by
    refine ⟨fun t ht ↦ (hbx'.1 t ht).congr_deriv ?_,
      fun t ht ↦ (hbx'.2.1 t ht).congr_deriv ?_, hbx'.2.2.1, hbx'.2.2.2⟩
    · rw [hP_eq ht]
    · rw [hP_eq ht]
  have hSig_eq := (existsUnique_sigmaTraj hT hγ Sig₀).choose_spec.2.2 Sig' hSig_as_P
  have hbxr_eq := (existsUnique_meanCostateBVP hT hγ x₀).choose_spec.choose_spec.2.2.2
    barx' r' hbx_as_P
  rw [sigmaTraj_eq_choose hT hγ Sig₀, meanTraj_eq_choose hT hγ x₀, costateTraj_eq_choose hT hγ x₀]
  exact ⟨hP_eq, hSig_eq, hbxr_eq.1, hbxr_eq.2⟩

/-! ### 3. Trajectory, control, and observation operators and identifiability (Definitions 3–7) -/

/-- Trajectory mapping `ψ_γ : (x̄₀, Σ₀) ↦ (x̄, Σ)` (Definition 3). -/
def trajectoryMap {n : ℕ} (T : ℝ) (γ : LQGCoefficients n)
    (ic : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) :
    (ℝ → Fin n → ℝ) × (ℝ → Matrix (Fin n) (Fin n) ℝ) :=
  (meanTraj T γ ic.1, sigmaTraj T γ ic.2)

/-- Definitional equation for `trajectoryMap`. -/
theorem trajectoryMap_def {n : ℕ} (T : ℝ) (γ : LQGCoefficients n)
    (ic : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) :
    trajectoryMap T γ ic = (meanTraj T γ ic.1, sigmaTraj T γ ic.2) := rfl

/-- For `Σ₀ ∈ 𝕊^n_{++}`, `trajectoryMap T γ (x̄₀, Σ₀)` lies in
`C¹([0, T], ℝⁿ) × C¹([0, T], 𝕊^n_{++})`. -/
theorem trajectoryMap_mem_posDef {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {γ : LQGCoefficients n}
    (hγ : γ ∈ admissibleParamSet n) {x₀ : Fin n → ℝ} {Sig₀ : Matrix (Fin n) (Fin n) ℝ}
    (hSig₀ : Sig₀.PosDef) :
    ContDiffOn ℝ 1 (trajectoryMap T γ (x₀, Sig₀)).1 (Icc 0 T) ∧
      ContDiffOn ℝ 1 (trajectoryMap T γ (x₀, Sig₀)).2 (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, ((trajectoryMap T γ (x₀, Sig₀)).2 t).PosDef :=
  ⟨contDiffOn_meanTraj hT hγ x₀, contDiffOn_sigmaTraj hT hγ Sig₀,
    fun _ ht ↦ posDef_sigmaTraj hT hγ hSig₀ ht⟩

/-- Control mapping `φ_γ : (x̄₀, Σ₀) ↦ (R⁻¹ Bᵀ r, R⁻¹ Bᵀ P)` (Definition 3). -/
def controlMap {n : ℕ} (T : ℝ) (γ : LQGCoefficients n)
    (ic : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) :
    (ℝ → Fin n → ℝ) × (ℝ → Matrix (Fin n) (Fin n) ℝ) :=
  (fun t ↦ γ.tildeOp *ᵥ costateTraj T γ ic.1 t, fun t ↦ γ.tildeOp * riccatiP T γ t)

/-- Definitional equation for `controlMap`. -/
theorem controlMap_def {n : ℕ} (T : ℝ) (γ : LQGCoefficients n)
    (ic : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) :
    controlMap T γ ic =
      (fun t ↦ γ.tildeOp *ᵥ costateTraj T γ ic.1 t, fun t ↦ γ.tildeOp * riccatiP T γ t) := rfl

/-- Observation operator `ψ_γ(ℐ) = (ψ_γ(x̄₀^i, Σ₀^i))_{i=1}^k` (Definition 4). -/
def obsOperator {n k : ℕ} (T : ℝ) (γ : LQGCoefficients n)
    (I : Fin k → (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) :
    Fin k → (ℝ → Fin n → ℝ) × (ℝ → Matrix (Fin n) (Fin n) ℝ) :=
  fun i ↦ trajectoryMap T γ (I i)

/-- Definitional equation for `obsOperator`. -/
theorem obsOperator_def {n k : ℕ} (T : ℝ) (γ : LQGCoefficients n)
    (I : Fin k → (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) :
    obsOperator T γ I = fun i ↦ trajectoryMap T γ (I i) := rfl

/-- Local identifiability of the optimal control over `Γhat` from `ψ(ℐ)` and `γ.dyn` (Definition 5).
-/
def LocallyIdentifiableControl {n k : ℕ} (T : ℝ) (Γhat : Set (LQGCoefficients n))
    (I : Fin k → (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ F : LQGDynamics n →
      (Fin k → (ℝ → Fin n → ℝ) × (ℝ → Matrix (Fin n) (Fin n) ℝ)) →
      (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ →
      (ℝ → Fin n → ℝ) × (ℝ → Matrix (Fin n) (Fin n) ℝ),
    ∀ γ ∈ Γhat, ∀ i : Fin k,
      EqOn (controlMap T γ (I i)).1 (F γ.dyn (obsOperator T γ I) (I i)).1 (Icc 0 T) ∧
      EqOn (controlMap T γ (I i)).2 (F γ.dyn (obsOperator T γ I) (I i)).2 (Icc 0 T)

/-- Global identifiability of the optimal control over `Γhat` for arbitrary initializations in
`ℝⁿ × 𝕊^n_+` (Definition 5). -/
def GloballyIdentifiableControl {n k : ℕ} (T : ℝ) (Γhat : Set (LQGCoefficients n))
    (I : Fin k → (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ F : LQGDynamics n →
      (Fin k → (ℝ → Fin n → ℝ) × (ℝ → Matrix (Fin n) (Fin n) ℝ)) →
      (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ →
      (ℝ → Fin n → ℝ) × (ℝ → Matrix (Fin n) (Fin n) ℝ),
    ∀ γ ∈ Γhat, ∀ (x₀ : Fin n → ℝ) (Sig₀ : Matrix (Fin n) (Fin n) ℝ), Sig₀.PosSemidef →
      EqOn (controlMap T γ (x₀, Sig₀)).1 (F γ.dyn (obsOperator T γ I) (x₀, Sig₀)).1 (Icc 0 T) ∧
      EqOn (controlMap T γ (x₀, Sig₀)).2 (F γ.dyn (obsOperator T γ I) (x₀, Sig₀)).2 (Icc 0 T)

/-- Identifiability of a quantity of interest `η : LQGCoefficients n → α` over `Γhat` with
respect to `γ.dyn` and `ψ(ℐ)` (Definition 6). -/
def IdentifiableQuantity {n k : ℕ} {α : Type*} (T : ℝ) (Γhat : Set (LQGCoefficients n))
    (I : Fin k → (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ)
    (η : LQGCoefficients n → α) : Prop :=
  ∃ F : LQGDynamics n →
      (Fin k → (ℝ → Fin n → ℝ) × (ℝ → Matrix (Fin n) (Fin n) ℝ)) → α,
    ∀ γ ∈ Γhat, η γ = F γ.dyn (obsOperator T γ I)

/-- Consistency of `γ₂, γ₂'` with respect to `γ₁` (Definition 7):
`ψ_{(γ₁, γ₂)} = ψ_{(γ₁, γ₂')}` on `[0, T]` for all `(x̄₀, Σ₀) ∈ ℝⁿ × 𝕊^n_{++}`. -/
def ConsistentCost {n : ℕ} (T : ℝ) (γ₁ : LQGDynamics n) (γ₂ γ₂' : LQGCost n) : Prop :=
  ∀ (x₀ : Fin n → ℝ) (Sig₀ : Matrix (Fin n) (Fin n) ℝ), Sig₀.PosDef →
    EqOn (trajectoryMap T ⟨γ₁, γ₂⟩ (x₀, Sig₀)).1
      (trajectoryMap T ⟨γ₁, γ₂'⟩ (x₀, Sig₀)).1 (Icc 0 T) ∧
    EqOn (trajectoryMap T ⟨γ₁, γ₂⟩ (x₀, Sig₀)).2
      (trajectoryMap T ⟨γ₁, γ₂'⟩ (x₀, Sig₀)).2 (Icc 0 T)

/-! ### 4. Invertibility of the initial-to-terminal mean mapping (Lemma 1) -/

/-- **Lemma 1 (part 1)**: for `0 ≤ T` and `γ ∈ admissibleParamSet n`, the initial-to-terminal
mean map `x̄₀ ↦ x̄_T` is an invertible `ℝ`-linear equivalence `(Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)` and
is independent of `Σ₀`. -/
def terminalMeanLinEquiv {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {γ : LQGCoefficients n}
    (hγ : γ ∈ admissibleParamSet n) : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) := by
  let Z : ℝ → Matrix (Fin n) (Fin n) ℝ := (exists_forwardDecouplingZ hT hγ).choose
  have hZ := (exists_forwardDecouplingZ hT hγ).choose_spec
  let M₂₁ : ℝ → Matrix (Fin n) (Fin n) ℝ := fun _ ↦ -((1 / 2 : ℝ) • γ.cost.QBar)
  have hM₁₁ : ContinuousOn (closedLoopDrift T γ) (Icc 0 T) :=
    (contDiffOn_closedLoopDrift hT hγ).continuousOn
  have hM₂₁ : ContinuousOn M₂₁ (Icc 0 T) := continuousOn_const
  have hZ_cont : ContinuousOn Z (Icc 0 T) := fun t ht ↦ (hZ.2.1 t ht).continuousWithinAt
  let Φ : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    (exists_fundamentalMatrix_Icc hT (hM₁₁.sub (hZ_cont.mul hM₂₁))).choose
  have hΦ := (exists_fundamentalMatrix_Icc hT (hM₁₁.sub (hZ_cont.mul hM₂₁))).choose_spec
  let K_T : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • γ.cost.QTBar
  have hKT_psd : K_T.PosSemidef := hγ.2.2.2.2.2.smul (by norm_num)
  have hunits := isUnit_one_sub_mul_of_neg_posSemidef_of_posSemidef
    (hZ.2.2 T ⟨hT, le_rfl⟩) hKT_psd
  have h1ZK_det : IsUnit (1 - Z T * K_T).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunits.1
  have hΦT_det : IsUnit (Φ T).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hΦ.2.2.2.1 T ⟨hT, le_rfl⟩)
  let L_T : Matrix (Fin n) (Fin n) ℝ := (1 - Z T * K_T)⁻¹ * Φ T
  have hLT_unit : IsUnit L_T := by
    dsimp only [L_T]
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact h1ZK_det.inv.mul hΦT_det
  have hformula : ∀ x₀ : Fin n → ℝ, meanTraj T γ x₀ T = L_T *ᵥ x₀ := fun x₀ ↦ by
    have hbvp := (meanCostateBVP_iff_isLinearBVPSolOn T γ _ x₀
      (meanTraj T γ x₀) (costateTraj T γ x₀)).mp (isMeanCostateBVPSol_meanTraj_costateTraj hT hγ x₀)
    have hdec := (linearBVP_decoupling_formula hT hM₁₁ hM₂₁ hZ.2.1 hZ.1
      hunits.2.2.2 hbvp hΦ.1 hΦ.2.2.1).2
    simpa [L_T, Matrix.mulVec_mulVec] using hdec
  refine
    { toFun := fun x₀ ↦ meanTraj T γ x₀ T
      invFun := fun y ↦ L_T⁻¹ *ᵥ y
      map_add' := fun x y ↦ by simp [hformula, Matrix.mulVec_add]
      map_smul' := fun c x ↦ by simp [hformula, Matrix.mulVec_smul]
      left_inv := fun x ↦ by
        dsimp only
        rw [hformula, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hLT_unit),
          Matrix.one_mulVec]
      right_inv := fun y ↦ by
        dsimp only
        rw [hformula, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hLT_unit),
          Matrix.one_mulVec] }

@[simp]
theorem terminalMeanLinEquiv_apply {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {γ : LQGCoefficients n}
    (hγ : γ ∈ admissibleParamSet n) (x₀ : Fin n → ℝ) :
    terminalMeanLinEquiv hT hγ x₀ = meanTraj T γ x₀ T := rfl

/-- **Lemma 1 (part 2)**: for any linearly independent family `(x̄₀¹, ..., x̄₀ⁿ)` in `ℝⁿ` and
arbitrary initial covariances `(Σ₀¹, ..., Σ₀ⁿ)`, the terminal mean values `(x̄_T¹, ..., x̄_Tⁿ)` are
linearly independent (hence form a basis of `ℝⁿ`). -/
theorem linearIndependent_terminalMean_of_linearIndependent {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {γ : LQGCoefficients n} (hγ : γ ∈ admissibleParamSet n)
    {x₀ : Fin n → (Fin n → ℝ)} (hx₀ : LinearIndependent ℝ x₀)
    (Sig₀ : Fin n → Matrix (Fin n) (Fin n) ℝ) :
    LinearIndependent ℝ (fun i : Fin n ↦ (trajectoryMap T γ (x₀ i, Sig₀ i)).1 T) := by
  have heq : (fun i : Fin n ↦ (trajectoryMap T γ (x₀ i, Sig₀ i)).1 T) =
      fun i ↦ terminalMeanLinEquiv hT hγ (x₀ i) := rfl
  rw [heq]
  exact hx₀.map' (terminalMeanLinEquiv hT hγ).toLinearMap (terminalMeanLinEquiv hT hγ).ker

end Papers.arxiv_2606_09302
