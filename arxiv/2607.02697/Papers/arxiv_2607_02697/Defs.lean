module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ernesto G. Birgin, Alberto De Marchi,
and Patrick Mehlitz, "Elastically safeguarded augmented Lagrangian methods",
arXiv:2607.02697 (submitted 2026-07-02, updated 2026-07-07), https://arxiv.org/abs/2607.02697.
Original paper copyright (c) 2026 Ernesto G. Birgin, Alberto De Marchi, and Patrick Mehlitz,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Core Definitions for Elastically Safeguarded Augmented Lagrangian Methods

Core data structures and predicates for the nonlinear programming framework and the
elastically safeguarded augmented Lagrangian method (ALM) of Birgin, De Marchi, and Mehlitz
(`arXiv:2607.02697`, submitted `2026-07-02`, updated `2026-07-07`):

1. **Vector operations and set extent**: `coordMax`, `coordMin`, `boxSet`, `setExtent`.
2. **Nonlinear programs and first-order conditions**: `NLP`, `NLP.toNonlinearProgram`,
   `NLP.IsFeasible`, `NLP.lagrangian`, `NLP.IsMultiplierFor`, `NLP.IsStationary`,
   `NLP.HasMFCQ`, `NLP.augLag`, `NLP.feasMeas`, `NLP.pertFeasMeas`.
3. **Subproblem criteria and Algorithm 2 iterates**: `NLP.IsApproxGlobalMin`,
   `NLP.IsApproxStationary`, `ElasticALM`, `ElasticALM.z`, `ElasticALM.residual`,
   `ElasticALM.mu`, `ElasticALM.lam`, `ElasticALM.IsElasticALM`.
4. **Approximate KKT, extended constraint qualifications, and complexity predicates**:
   `NLP.IsAKKT`, `NLP.IsSingularExtMultiplier`, `NLP.HasExtendedMFCQ`, `NLP.HasExtendedSQN`,
   `ElasticALM.MultiplierDivergenceImpliesInfeasibility`, `NLP.IsApproxKKTTol`,
   `NLP.IsApproxFeasStatTol`.

## Main declarations

- `Papers.arxiv_2607_02697.coordMax`, `Papers.arxiv_2607_02697.coordMin`,
  `Papers.arxiv_2607_02697.boxSet`, `Papers.arxiv_2607_02697.setExtent`.
- `Papers.arxiv_2607_02697.NLP`, `Papers.arxiv_2607_02697.NLP.toNonlinearProgram`,
  `Papers.arxiv_2607_02697.NLP.IsFeasible`, `Papers.arxiv_2607_02697.NLP.lagrangian`,
  `Papers.arxiv_2607_02697.NLP.IsMultiplierFor`, `Papers.arxiv_2607_02697.NLP.IsStationary`,
  `Papers.arxiv_2607_02697.NLP.HasMFCQ`, `Papers.arxiv_2607_02697.NLP.augLag`,
  `Papers.arxiv_2607_02697.NLP.feasMeas`, `Papers.arxiv_2607_02697.NLP.pertFeasMeas`.
- `Papers.arxiv_2607_02697.NLP.IsApproxGlobalMin`, `Papers.arxiv_2607_02697.NLP.IsApproxStationary`,
  `Papers.arxiv_2607_02697.ElasticALM`, `Papers.arxiv_2607_02697.ElasticALM.z`,
  `Papers.arxiv_2607_02697.ElasticALM.residual`, `Papers.arxiv_2607_02697.ElasticALM.mu`,
  `Papers.arxiv_2607_02697.ElasticALM.lam`, `Papers.arxiv_2607_02697.ElasticALM.IsElasticALM`.
- `Papers.arxiv_2607_02697.NLP.IsAKKT`, `Papers.arxiv_2607_02697.NLP.IsSingularExtMultiplier`,
  `Papers.arxiv_2607_02697.NLP.HasExtendedMFCQ`, `Papers.arxiv_2607_02697.NLP.HasExtendedSQN`,
  `Papers.arxiv_2607_02697.ElasticALM.MultiplierDivergenceImpliesInfeasibility`,
  `Papers.arxiv_2607_02697.NLP.IsApproxKKTTol`, `Papers.arxiv_2607_02697.NLP.IsApproxFeasStatTol`.
-/

@[expose] public section

open Filter Set
open scoped Topology BigOperators Gradient InnerProductSpace Pointwise

namespace Papers.arxiv_2607_02697

/-! ### 1. Componentwise Operations, Boxes, and Set Extent -/

section VectorOps

/-- Componentwise maximum of two vectors in `EuclideanSpace ℝ (Fin d)`. -/
def coordMax {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ max (u i) (v i))

/-- Definitional unfolding of `coordMax`. -/
theorem coordMax_def {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    coordMax u v = WithLp.toLp 2 (fun i ↦ max (u i) (v i)) := rfl

@[simp, grind =] theorem coordMax_apply {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (coordMax u v) i = max (u i) (v i) := rfl

/-- Componentwise minimum of two vectors in `EuclideanSpace ℝ (Fin d)`. -/
def coordMin {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ min (u i) (v i))

/-- Definitional unfolding of `coordMin`. -/
theorem coordMin_def {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    coordMin u v = WithLp.toLp 2 (fun i ↦ min (u i) (v i)) := rfl

@[simp, grind =] theorem coordMin_apply {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (coordMin u v) i = min (u i) (v i) := rfl

/-- Closed box `[u, v]` induced by componentwise lower and upper bounds in `ℝ^d`. -/
def boxSet {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, u i ≤ x i ∧ x i ≤ v i}

/-- Definitional unfolding of `boxSet`. -/
theorem boxSet_def {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    boxSet u v = {x | ∀ i, u i ≤ x i ∧ x i ≤ v i} := rfl

@[simp, grind =] theorem mem_boxSet_iff {d : ℕ} {u v x : EuclideanSpace ℝ (Fin d)} :
    x ∈ boxSet u v ↔ ∀ i, u i ≤ x i ∧ x i ≤ v i := Iff.rfl

/-- Extent `sup_{x ∈ B} ‖x‖` of a set `B ⊆ EuclideanSpace ℝ (Fin d)`. -/
noncomputable def setExtent {d : ℕ} (B : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sSup (norm '' B)

/-- Definitional unfolding of `setExtent`. -/
theorem setExtent_def {d : ℕ} (B : Set (EuclideanSpace ℝ (Fin d))) :
    setExtent B = sSup (norm '' B) := rfl

end VectorOps

/-! ### 2. Nonlinear Program, Lagrangian, Stationarity, and Augmented Lagrangian -/

/-- A nonlinear optimization problem `minimize f(x)` subject to `g(x) ≤ 0` and `h(x) = 0` on
`EuclideanSpace ℝ (Fin n)`. -/
@[ext]
structure NLP (n m l : ℕ) where
  /-- Objective function `f : ℝ^n → ℝ`. -/
  f : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Inequality constraint vector `g : ℝ^n → ℝ^m` (`g(x) ≤ 0`). -/
  g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)
  /-- Equality constraint vector `h : ℝ^n → ℝ^ℓ` (`h(x) = 0`). -/
  h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l)

namespace NLP

section Core
variable {n m l : ℕ}

/-- Embeds `P : NLP n m l` into `Optimization.NonlinearProgram` by negating `g` (`0 ≤ -g(x)`). -/
def toNonlinearProgram (P : NLP n m l) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin n)) (Fin l) (Fin m) where
  obj := P.f
  eqCon i x := P.h x i
  ineqCon j x := -P.g x j

@[simp, grind =] theorem toNonlinearProgram_obj (P : NLP n m l) :
    P.toNonlinearProgram.obj = P.f := rfl

@[simp, grind =] theorem toNonlinearProgram_eqCon (P : NLP n m l) (i : Fin l)
    (x : EuclideanSpace ℝ (Fin n)) : P.toNonlinearProgram.eqCon i x = P.h x i := rfl

@[simp, grind =] theorem toNonlinearProgram_ineqCon (P : NLP n m l) (j : Fin m)
    (x : EuclideanSpace ℝ (Fin n)) : P.toNonlinearProgram.ineqCon j x = -P.g x j := rfl

/-- Primal feasibility of `x` for `P`: `g(x) ≤ 0` componentwise and `h(x) = 0`. -/
def IsFeasible (P : NLP n m l) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ i, P.g x i ≤ 0) ∧ P.h x = 0

/-- Definitional unfolding of `NLP.IsFeasible`. -/
theorem isFeasible_def (P : NLP n m l) (x : EuclideanSpace ℝ (Fin n)) :
    P.IsFeasible x = ((∀ i, P.g x i ≤ 0) ∧ P.h x = 0) := rfl

@[simp, grind =] theorem isFeasible_iff (P : NLP n m l) (x : EuclideanSpace ℝ (Fin n)) :
    P.IsFeasible x ↔ (∀ i, P.g x i ≤ 0) ∧ P.h x = 0 := Iff.rfl

/-- Lagrangian function `L(x, μ, λ) = f(x) + ⟪μ, g(x)⟫ + ⟪λ, h(x)⟫`. -/
noncomputable def lagrangian (P : NLP n m l) (x : EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin m)) (lam : EuclideanSpace ℝ (Fin l)) : ℝ :=
  P.f x + ⟪μ, P.g x⟫_ℝ + ⟪lam, P.h x⟫_ℝ

/-- Definitional unfolding of `NLP.lagrangian`. -/
theorem lagrangian_def (P : NLP n m l) :
    P.lagrangian = fun x μ lam ↦ P.f x + ⟪μ, P.g x⟫_ℝ + ⟪lam, P.h x⟫_ℝ := rfl

@[simp, grind =] theorem lagrangian_apply (P : NLP n m l) (x : EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin m)) (lam : EuclideanSpace ℝ (Fin l)) :
    P.lagrangian x μ lam = P.f x + ⟪μ, P.g x⟫_ℝ + ⟪lam, P.h x⟫_ℝ := rfl

/-- Multiplier certificate `(μ, λ)` for stationarity at `x`: `∇_x L(x, μ, λ) = 0`,
`μ ≥ 0`, and `⟪μ, g(x)⟫ = 0`. -/
def IsMultiplierFor (P : NLP n m l) (x : EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin m)) (lam : EuclideanSpace ℝ (Fin l)) : Prop :=
  gradient (fun y ↦ P.lagrangian y μ lam) x = 0 ∧ (∀ i, 0 ≤ μ i) ∧ ⟪μ, P.g x⟫_ℝ = 0

/-- Definitional unfolding of `NLP.IsMultiplierFor`. -/
theorem isMultiplierFor_def (P : NLP n m l) (x : EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin m)) (lam : EuclideanSpace ℝ (Fin l)) :
    P.IsMultiplierFor x μ lam = (gradient (fun y ↦ P.lagrangian y μ lam) x = 0 ∧
      (∀ i, 0 ≤ μ i) ∧ ⟪μ, P.g x⟫_ℝ = 0) := rfl

@[simp, grind =] theorem isMultiplierFor_iff (P : NLP n m l) (x : EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin m)) (lam : EuclideanSpace ℝ (Fin l)) :
    P.IsMultiplierFor x μ lam ↔ gradient (fun y ↦ P.lagrangian y μ lam) x = 0 ∧
      (∀ i, 0 ≤ μ i) ∧ ⟪μ, P.g x⟫_ℝ = 0 := Iff.rfl

/-- First-order stationarity (KKT point) for `P`: `x` is feasible and admits a multiplier
pair `(μ, λ)`. -/
def IsStationary (P : NLP n m l) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  P.IsFeasible x ∧ ∃ (μ : EuclideanSpace ℝ (Fin m)) (lam : EuclideanSpace ℝ (Fin l)),
    P.IsMultiplierFor x μ lam

/-- Definitional unfolding of `NLP.IsStationary`. -/
theorem isStationary_def (P : NLP n m l) (x : EuclideanSpace ℝ (Fin n)) :
    P.IsStationary x = (P.IsFeasible x ∧ ∃ μ lam, P.IsMultiplierFor x μ lam) := rfl

@[simp, grind =] theorem isStationary_iff (P : NLP n m l) (x : EuclideanSpace ℝ (Fin n)) :
    P.IsStationary x ↔ P.IsFeasible x ∧ ∃ μ lam, P.IsMultiplierFor x μ lam := Iff.rfl

/-- Mangasarian–Fromovitz constraint qualification (MFCQ) in dual form at `x`:
only `(μ, λ) = (0, 0)` solves `g'(x)^⊤ μ + h'(x)^⊤ λ = 0`, `μ ≥ 0`, `⟪μ, g(x)⟫ = 0`. -/
def HasMFCQ (P : NLP n m l) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ (μ : EuclideanSpace ℝ (Fin m)) (lam : EuclideanSpace ℝ (Fin l)),
    (fderiv ℝ P.g x).adjoint μ + (fderiv ℝ P.h x).adjoint lam = 0 →
    (∀ i, 0 ≤ μ i) → ⟪μ, P.g x⟫_ℝ = 0 → μ = 0 ∧ lam = 0

/-- Definitional unfolding of `NLP.HasMFCQ`. -/
theorem hasMFCQ_def (P : NLP n m l) (x : EuclideanSpace ℝ (Fin n)) :
    P.HasMFCQ x = (∀ μ lam,
      (fderiv ℝ P.g x).adjoint μ + (fderiv ℝ P.h x).adjoint lam = 0 →
      (∀ i, 0 ≤ μ i) → ⟪μ, P.g x⟫_ℝ = 0 → μ = 0 ∧ lam = 0) := rfl

@[simp, grind =] theorem hasMFCQ_iff (P : NLP n m l) (x : EuclideanSpace ℝ (Fin n)) :
    P.HasMFCQ x ↔ ∀ μ lam,
      (fderiv ℝ P.g x).adjoint μ + (fderiv ℝ P.h x).adjoint lam = 0 →
      (∀ i, 0 ≤ μ i) → ⟪μ, P.g x⟫_ℝ = 0 → μ = 0 ∧ lam = 0 := Iff.rfl

/-- Augmented Lagrangian function
`L^a_υ(x, μ, λ) = f(x) + (1 / (2υ)) ‖max{0, g(x) + υ μ}‖² + (1 / (2υ)) ‖h(x) + υ λ‖²`. -/
noncomputable def augLag (P : NLP n m l) (upsilon : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin m)) (lam : EuclideanSpace ℝ (Fin l)) : ℝ :=
  P.f x + (1 / (2 * upsilon)) * ‖coordMax 0 (P.g x + upsilon • μ)‖ ^ 2 +
    (1 / (2 * upsilon)) * ‖P.h x + upsilon • lam‖ ^ 2

/-- Definitional unfolding of `NLP.augLag`. -/
theorem augLag_def (P : NLP n m l) :
    P.augLag = fun upsilon x μ lam ↦
      P.f x + (1 / (2 * upsilon)) * ‖coordMax 0 (P.g x + upsilon • μ)‖ ^ 2 +
        (1 / (2 * upsilon)) * ‖P.h x + upsilon • lam‖ ^ 2 := rfl

@[simp, grind =] theorem augLag_apply (P : NLP n m l) (upsilon : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (μ : EuclideanSpace ℝ (Fin m))
    (lam : EuclideanSpace ℝ (Fin l)) :
    P.augLag upsilon x μ lam =
      P.f x + (1 / (2 * upsilon)) * ‖coordMax 0 (P.g x + upsilon • μ)‖ ^ 2 +
        (1 / (2 * upsilon)) * ‖P.h x + upsilon • lam‖ ^ 2 := rfl

/-- Feasibility measure `F(x) = (1/2) ‖max{0, g(x)}‖² + (1/2) ‖h(x)‖²`. -/
noncomputable def feasMeas (P : NLP n m l) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖coordMax 0 (P.g x)‖ ^ 2 + (1 / 2 : ℝ) * ‖P.h x‖ ^ 2

/-- Definitional unfolding of `NLP.feasMeas`. -/
theorem feasMeas_def (P : NLP n m l) :
    P.feasMeas = fun x ↦ (1 / 2 : ℝ) * ‖coordMax 0 (P.g x)‖ ^ 2 + (1 / 2 : ℝ) * ‖P.h x‖ ^ 2 :=
  rfl

@[simp, grind =] theorem feasMeas_apply (P : NLP n m l) (x : EuclideanSpace ℝ (Fin n)) :
    P.feasMeas x = (1 / 2 : ℝ) * ‖coordMax 0 (P.g x)‖ ^ 2 + (1 / 2 : ℝ) * ‖P.h x‖ ^ 2 := rfl

/-- Perturbed feasibility measure
`P_k(x) = (1/2) ‖max{0, g(x) + υ μ}‖² + (1/2) ‖h(x) + υ λ‖²`. -/
noncomputable def pertFeasMeas (P : NLP n m l) (upsilon : ℝ) (μ : EuclideanSpace ℝ (Fin m))
    (lam : EuclideanSpace ℝ (Fin l)) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖coordMax 0 (P.g x + upsilon • μ)‖ ^ 2 +
    (1 / 2 : ℝ) * ‖P.h x + upsilon • lam‖ ^ 2

/-- Definitional unfolding of `NLP.pertFeasMeas`. -/
theorem pertFeasMeas_def (P : NLP n m l) (upsilon : ℝ) (μ : EuclideanSpace ℝ (Fin m))
    (lam : EuclideanSpace ℝ (Fin l)) :
    P.pertFeasMeas upsilon μ lam = fun x ↦
      (1 / 2 : ℝ) * ‖coordMax 0 (P.g x + upsilon • μ)‖ ^ 2 +
        (1 / 2 : ℝ) * ‖P.h x + upsilon • lam‖ ^ 2 := rfl

@[simp, grind =] theorem pertFeasMeas_apply (P : NLP n m l) (upsilon : ℝ)
    (μ : EuclideanSpace ℝ (Fin m)) (lam : EuclideanSpace ℝ (Fin l))
    (x : EuclideanSpace ℝ (Fin n)) :
    P.pertFeasMeas upsilon μ lam x =
      (1 / 2 : ℝ) * ‖coordMax 0 (P.g x + upsilon • μ)‖ ^ 2 +
        (1 / 2 : ℝ) * ‖P.h x + upsilon • lam‖ ^ 2 := rfl

/-- Approximate global optimality condition for the augmented Lagrangian subproblem at `x`. -/
def IsApproxGlobalMin (P : NLP n m l) (upsilon : ℝ) (μHat : EuclideanSpace ℝ (Fin m))
    (lamHat : EuclideanSpace ℝ (Fin l)) (eps : ℝ) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ y : EuclideanSpace ℝ (Fin n), P.augLag upsilon x μHat lamHat ≤
    P.augLag upsilon y μHat lamHat + eps

/-- Definitional unfolding of `NLP.IsApproxGlobalMin`. -/
theorem isApproxGlobalMin_def (P : NLP n m l) (upsilon : ℝ) (μHat : EuclideanSpace ℝ (Fin m))
    (lamHat : EuclideanSpace ℝ (Fin l)) (eps : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    P.IsApproxGlobalMin upsilon μHat lamHat eps x =
      (∀ y, P.augLag upsilon x μHat lamHat ≤ P.augLag upsilon y μHat lamHat + eps) := rfl

@[simp, grind =] theorem isApproxGlobalMin_iff (P : NLP n m l) (upsilon : ℝ)
    (μHat : EuclideanSpace ℝ (Fin m)) (lamHat : EuclideanSpace ℝ (Fin l)) (eps : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    P.IsApproxGlobalMin upsilon μHat lamHat eps x ↔
      ∀ y, P.augLag upsilon x μHat lamHat ≤ P.augLag upsilon y μHat lamHat + eps := Iff.rfl

/-- Approximate stationarity condition `‖∇_x L^a_υ(x, μ̂, λ̂)‖ ≤ ε` for the AL subproblem. -/
def IsApproxStationary (P : NLP n m l) (upsilon : ℝ) (μHat : EuclideanSpace ℝ (Fin m))
    (lamHat : EuclideanSpace ℝ (Fin l)) (eps : ℝ) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ‖gradient (fun y ↦ P.augLag upsilon y μHat lamHat) x‖ ≤ eps

/-- Definitional unfolding of `NLP.IsApproxStationary`. -/
theorem isApproxStationary_def (P : NLP n m l) (upsilon : ℝ) (μHat : EuclideanSpace ℝ (Fin m))
    (lamHat : EuclideanSpace ℝ (Fin l)) (eps : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    P.IsApproxStationary upsilon μHat lamHat eps x =
      (‖gradient (fun y ↦ P.augLag upsilon y μHat lamHat) x‖ ≤ eps) := rfl

@[simp, grind =] theorem isApproxStationary_iff (P : NLP n m l) (upsilon : ℝ)
    (μHat : EuclideanSpace ℝ (Fin m)) (lamHat : EuclideanSpace ℝ (Fin l)) (eps : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    P.IsApproxStationary upsilon μHat lamHat eps x ↔
      ‖gradient (fun y ↦ P.augLag upsilon y μHat lamHat) x‖ ≤ eps := Iff.rfl

end Core

end NLP

/-! ### 3. Elastically Safeguarded Augmented Lagrangian Sequence -/

/-- Parameter and iterate state of the elastically safeguarded ALM for `prob : NLP n m l`. -/
@[ext]
structure ElasticALM (n m l : ℕ) where
  /-- Underlying nonlinear programming problem. -/
  prob : NLP n m l
  /-- Initial penalty parameter `υ₀ > 0`. -/
  upsilon0 : ℝ
  /-- Base compact safeguarding set `Y_sg^g ⊆ ℝ^m` for inequality multipliers. -/
  safeG : Set (EuclideanSpace ℝ (Fin m))
  /-- Base compact safeguarding set `Y_sg^h ⊆ ℝ^ℓ` for equality multipliers. -/
  safeH : Set (EuclideanSpace ℝ (Fin l))
  /-- Feasibility decrease threshold `τ ∈ (0, 1)`. -/
  tau : ℝ
  /-- Penalty reduction factor `γ ∈ (0, 1)`. -/
  gamma : ℝ
  /-- Elastic safeguard growth factor `η ∈ (γ, √γ)`. -/
  eta : ℝ
  /-- Sequence of primal iterates `x^k ∈ ℝ^n`. -/
  x : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Sequence of safeguarded inequality multiplier estimates `μ̂^k ∈ ℝ^m`. -/
  muHat : ℕ → EuclideanSpace ℝ (Fin m)
  /-- Sequence of safeguarded equality multiplier estimates `λ̂^k ∈ ℝ^ℓ`. -/
  lamHat : ℕ → EuclideanSpace ℝ (Fin l)
  /-- Sequence of penalty parameters `υ_k > 0`. -/
  upsilon : ℕ → ℝ
  /-- Sequence of elastic safeguard scaling factors `ϱ_k > 0`. -/
  rho : ℕ → ℝ

namespace ElasticALM

section Iterates
variable {n m l : ℕ}

/-- Auxiliary slack vector `z^k = min{0, g(x^k) + υ_k μ̂^k}`. -/
def z (alg : ElasticALM n m l) (k : ℕ) : EuclideanSpace ℝ (Fin m) :=
  coordMin 0 (alg.prob.g (alg.x k) + alg.upsilon k • alg.muHat k)

/-- Definitional unfolding of `ElasticALM.z`. -/
theorem z_def (alg : ElasticALM n m l) (k : ℕ) :
    alg.z k = coordMin 0 (alg.prob.g (alg.x k) + alg.upsilon k • alg.muHat k) := rfl

/-- Constraint-complementarity violation measure `V_k = max{‖g(x^k) - z^k‖, ‖h(x^k)‖}`. -/
noncomputable def residual (alg : ElasticALM n m l) (k : ℕ) : ℝ :=
  max ‖alg.prob.g (alg.x k) - alg.z k‖ ‖alg.prob.h (alg.x k)‖

/-- Definitional unfolding of `ElasticALM.residual`. -/
theorem residual_def (alg : ElasticALM n m l) (k : ℕ) :
    alg.residual k = max ‖alg.prob.g (alg.x k) - alg.z k‖ ‖alg.prob.h (alg.x k)‖ := rfl

/-- Inequality multiplier update `μ^k = μ̂^k + (g(x^k) - z^k) / υ_k`. -/
noncomputable def mu (alg : ElasticALM n m l) (k : ℕ) : EuclideanSpace ℝ (Fin m) :=
  alg.muHat k + (alg.upsilon k)⁻¹ • (alg.prob.g (alg.x k) - alg.z k)

/-- Definitional unfolding of `ElasticALM.mu`. -/
theorem mu_def (alg : ElasticALM n m l) (k : ℕ) :
    alg.mu k = alg.muHat k + (alg.upsilon k)⁻¹ • (alg.prob.g (alg.x k) - alg.z k) := rfl

/-- Equality multiplier update `λ^k = λ̂^k + h(x^k) / υ_k`. -/
noncomputable def lam (alg : ElasticALM n m l) (k : ℕ) : EuclideanSpace ℝ (Fin l) :=
  alg.lamHat k + (alg.upsilon k)⁻¹ • alg.prob.h (alg.x k)

/-- Definitional unfolding of `ElasticALM.lam`. -/
theorem lam_def (alg : ElasticALM n m l) (k : ℕ) :
    alg.lam k = alg.lamHat k + (alg.upsilon k)⁻¹ • alg.prob.h (alg.x k) := rfl

/-- Generation predicate for an elastically safeguarded augmented Lagrangian sequence `alg`:
parameter ranges (`υ₀ > 0`, nonempty compact safeguarding sets `Y_sg^g` and `Y_sg^h`,
`τ, γ ∈ (0, 1)`, `η ∈ (γ, √γ)`), initialization (`υ₀`, `ϱ₀ = 1`, `V_{-1} = +∞`), safeguarded
choices `μ̂^k ∈ ϱ_k Y_sg^g` and `λ̂^k ∈ ϱ_k Y_sg^h`, and the elastic penalty/safeguard update
rule. -/
def IsElasticALM (alg : ElasticALM n m l) : Prop :=
  0 < alg.upsilon0 ∧
  alg.safeG.Nonempty ∧ IsCompact alg.safeG ∧
  alg.safeH.Nonempty ∧ IsCompact alg.safeH ∧
  alg.tau ∈ Set.Ioo 0 1 ∧
  alg.gamma ∈ Set.Ioo 0 1 ∧
  alg.eta ∈ Set.Ioo alg.gamma (Real.sqrt alg.gamma) ∧
  alg.upsilon 0 = alg.upsilon0 ∧
  alg.rho 0 = 1 ∧
  (∀ k, alg.muHat k ∈ alg.rho k • alg.safeG ∧ alg.lamHat k ∈ alg.rho k • alg.safeH) ∧
  (∀ k, if k = 0 ∨ alg.residual k ≤ alg.tau * alg.residual (k - 1)
        then alg.upsilon (k + 1) = alg.upsilon k ∧ alg.rho (k + 1) = alg.rho k
        else alg.upsilon (k + 1) = alg.gamma * alg.upsilon k ∧
             alg.rho (k + 1) = alg.eta * alg.rho k / alg.gamma)

/-- Definitional unfolding of `ElasticALM.IsElasticALM`. -/
theorem isElasticALM_def (alg : ElasticALM n m l) :
    alg.IsElasticALM = (0 < alg.upsilon0 ∧
      alg.safeG.Nonempty ∧ IsCompact alg.safeG ∧
      alg.safeH.Nonempty ∧ IsCompact alg.safeH ∧
      alg.tau ∈ Set.Ioo 0 1 ∧
      alg.gamma ∈ Set.Ioo 0 1 ∧
      alg.eta ∈ Set.Ioo alg.gamma (Real.sqrt alg.gamma) ∧
      alg.upsilon 0 = alg.upsilon0 ∧
      alg.rho 0 = 1 ∧
      (∀ k, alg.muHat k ∈ alg.rho k • alg.safeG ∧ alg.lamHat k ∈ alg.rho k • alg.safeH) ∧
      (∀ k, if k = 0 ∨ alg.residual k ≤ alg.tau * alg.residual (k - 1)
            then alg.upsilon (k + 1) = alg.upsilon k ∧ alg.rho (k + 1) = alg.rho k
            else alg.upsilon (k + 1) = alg.gamma * alg.upsilon k ∧
                 alg.rho (k + 1) = alg.eta * alg.rho k / alg.gamma)) := rfl

/-- Characterization of `ElasticALM.IsElasticALM`. -/
theorem isElasticALM_iff (alg : ElasticALM n m l) :
    alg.IsElasticALM ↔ 0 < alg.upsilon0 ∧
      alg.safeG.Nonempty ∧ IsCompact alg.safeG ∧
      alg.safeH.Nonempty ∧ IsCompact alg.safeH ∧
      alg.tau ∈ Set.Ioo 0 1 ∧
      alg.gamma ∈ Set.Ioo 0 1 ∧
      alg.eta ∈ Set.Ioo alg.gamma (Real.sqrt alg.gamma) ∧
      alg.upsilon 0 = alg.upsilon0 ∧
      alg.rho 0 = 1 ∧
      (∀ k, alg.muHat k ∈ alg.rho k • alg.safeG ∧ alg.lamHat k ∈ alg.rho k • alg.safeH) ∧
      (∀ k, if k = 0 ∨ alg.residual k ≤ alg.tau * alg.residual (k - 1)
            then alg.upsilon (k + 1) = alg.upsilon k ∧ alg.rho (k + 1) = alg.rho k
            else alg.upsilon (k + 1) = alg.gamma * alg.upsilon k ∧
                 alg.rho (k + 1) = alg.eta * alg.rho k / alg.gamma) := Iff.rfl

end Iterates

end ElasticALM

/-! ### 4. AKKT, Extended CQs, Divergence Condition, and Tolerance Criteria -/

namespace NLP

section QualAndTol
variable {n m l : ℕ}

/-- Approximate KKT (AKKT) stationarity at a feasible point `xBar`. -/
def IsAKKT (P : NLP n m l) (xBar : EuclideanSpace ℝ (Fin n)) : Prop :=
  P.IsFeasible xBar ∧
  ∃ (x : ℕ → EuclideanSpace ℝ (Fin n)) (μ : ℕ → EuclideanSpace ℝ (Fin m))
    (lam : ℕ → EuclideanSpace ℝ (Fin l)),
    (∀ k i, 0 ≤ μ k i) ∧
    Tendsto x atTop (𝓝 xBar) ∧
    Tendsto (fun k ↦ gradient (fun y ↦ P.lagrangian y (μ k) (lam k)) (x k)) atTop (𝓝 0) ∧
    ∀ i, Tendsto (fun k ↦ max (P.g (x k) i) (-μ k i)) atTop (𝓝 0)

/-- Definitional unfolding of `NLP.IsAKKT`. -/
theorem isAKKT_def (P : NLP n m l) (xBar : EuclideanSpace ℝ (Fin n)) :
    P.IsAKKT xBar = (P.IsFeasible xBar ∧
      ∃ (x : ℕ → EuclideanSpace ℝ (Fin n)) (μ : ℕ → EuclideanSpace ℝ (Fin m))
        (lam : ℕ → EuclideanSpace ℝ (Fin l)),
        (∀ k i, 0 ≤ μ k i) ∧
        Tendsto x atTop (𝓝 xBar) ∧
        Tendsto (fun k ↦ gradient (fun y ↦ P.lagrangian y (μ k) (lam k)) (x k)) atTop (𝓝 0) ∧
        ∀ i, Tendsto (fun k ↦ max (P.g (x k) i) (-μ k i)) atTop (𝓝 0)) := rfl

/-- Characterization of `NLP.IsAKKT`. -/
theorem isAKKT_iff (P : NLP n m l) (xBar : EuclideanSpace ℝ (Fin n)) :
    P.IsAKKT xBar ↔ P.IsFeasible xBar ∧
      ∃ (x : ℕ → EuclideanSpace ℝ (Fin n)) (μ : ℕ → EuclideanSpace ℝ (Fin m))
        (lam : ℕ → EuclideanSpace ℝ (Fin l)),
        (∀ k i, 0 ≤ μ k i) ∧
        Tendsto x atTop (𝓝 xBar) ∧
        Tendsto (fun k ↦ gradient (fun y ↦ P.lagrangian y (μ k) (lam k)) (x k)) atTop (𝓝 0) ∧
        ∀ i, Tendsto (fun k ↦ max (P.g (x k) i) (-μ k i)) atTop (𝓝 0) := Iff.rfl

/-- Singular extended multiplier pair `(μ, λ)` at `xBar`: nonvanishing with
`g'(xBar)^⊤ μ + h'(xBar)^⊤ λ = 0`, `μ ≥ 0`, and `⟪μ, min{0, g(xBar)}⟫ = 0`. -/
def IsSingularExtMultiplier (P : NLP n m l) (xBar : EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin m)) (lam : EuclideanSpace ℝ (Fin l)) : Prop :=
  (μ ≠ 0 ∨ lam ≠ 0) ∧
  (fderiv ℝ P.g xBar).adjoint μ + (fderiv ℝ P.h xBar).adjoint lam = 0 ∧
  (∀ i, 0 ≤ μ i) ∧
  ⟪μ, coordMin 0 (P.g xBar)⟫_ℝ = 0

/-- Definitional unfolding of `NLP.IsSingularExtMultiplier`. -/
theorem isSingularExtMultiplier_def (P : NLP n m l) (xBar : EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin m)) (lam : EuclideanSpace ℝ (Fin l)) :
    P.IsSingularExtMultiplier xBar μ lam = ((μ ≠ 0 ∨ lam ≠ 0) ∧
      (fderiv ℝ P.g xBar).adjoint μ + (fderiv ℝ P.h xBar).adjoint lam = 0 ∧
      (∀ i, 0 ≤ μ i) ∧ ⟪μ, coordMin 0 (P.g xBar)⟫_ℝ = 0) := rfl

@[simp, grind =] theorem isSingularExtMultiplier_iff (P : NLP n m l)
    (xBar : EuclideanSpace ℝ (Fin n)) (μ : EuclideanSpace ℝ (Fin m))
    (lam : EuclideanSpace ℝ (Fin l)) :
    P.IsSingularExtMultiplier xBar μ lam ↔ (μ ≠ 0 ∨ lam ≠ 0) ∧
      (fderiv ℝ P.g xBar).adjoint μ + (fderiv ℝ P.h xBar).adjoint lam = 0 ∧
      (∀ i, 0 ≤ μ i) ∧ ⟪μ, coordMin 0 (P.g xBar)⟫_ℝ = 0 := Iff.rfl

/-- Extended Mangasarian–Fromovitz constraint qualification (EMFCQ) at `xBar`. -/
def HasExtendedMFCQ (P : NLP n m l) (xBar : EuclideanSpace ℝ (Fin n)) : Prop :=
  ¬ ∃ (μ : EuclideanSpace ℝ (Fin m)) (lam : EuclideanSpace ℝ (Fin l)),
    P.IsSingularExtMultiplier xBar μ lam

/-- Definitional unfolding of `NLP.HasExtendedMFCQ`. -/
theorem hasExtendedMFCQ_def (P : NLP n m l) (xBar : EuclideanSpace ℝ (Fin n)) :
    P.HasExtendedMFCQ xBar = ¬ ∃ μ lam, P.IsSingularExtMultiplier xBar μ lam := rfl

@[simp, grind =] theorem hasExtendedMFCQ_iff (P : NLP n m l) (xBar : EuclideanSpace ℝ (Fin n)) :
    P.HasExtendedMFCQ xBar ↔ ¬ ∃ μ lam, P.IsSingularExtMultiplier xBar μ lam := Iff.rfl

/-- Extended strong quasinormality (ESQN) at `xBar`. -/
def HasExtendedSQN (P : NLP n m l) (xBar : EuclideanSpace ℝ (Fin n)) : Prop :=
  ¬ ∃ (μ : EuclideanSpace ℝ (Fin m)) (lam : EuclideanSpace ℝ (Fin l)),
    P.IsSingularExtMultiplier xBar μ lam ∧
    (∀ i, μ i ≠ 0 → ∃ y : ℕ → EuclideanSpace ℝ (Fin n),
      Tendsto y atTop (𝓝 xBar) ∧ ∀ k, 0 < P.g (y k) i) ∧
    (∀ j, lam j ≠ 0 → ∃ z : ℕ → EuclideanSpace ℝ (Fin n),
      Tendsto z atTop (𝓝 xBar) ∧ ∀ k, 0 < lam j * P.h (z k) j)

/-- Definitional unfolding of `NLP.HasExtendedSQN`. -/
theorem hasExtendedSQN_def (P : NLP n m l) (xBar : EuclideanSpace ℝ (Fin n)) :
    P.HasExtendedSQN xBar = ¬ ∃ μ lam,
      P.IsSingularExtMultiplier xBar μ lam ∧
      (∀ i, μ i ≠ 0 → ∃ y : ℕ → EuclideanSpace ℝ (Fin n),
        Tendsto y atTop (𝓝 xBar) ∧ ∀ k, 0 < P.g (y k) i) ∧
      (∀ j, lam j ≠ 0 → ∃ z : ℕ → EuclideanSpace ℝ (Fin n),
        Tendsto z atTop (𝓝 xBar) ∧ ∀ k, 0 < lam j * P.h (z k) j) := rfl

@[simp, grind =] theorem hasExtendedSQN_iff (P : NLP n m l) (xBar : EuclideanSpace ℝ (Fin n)) :
    P.HasExtendedSQN xBar ↔ ¬ ∃ μ lam,
      P.IsSingularExtMultiplier xBar μ lam ∧
      (∀ i, μ i ≠ 0 → ∃ y : ℕ → EuclideanSpace ℝ (Fin n),
        Tendsto y atTop (𝓝 xBar) ∧ ∀ k, 0 < P.g (y k) i) ∧
      (∀ j, lam j ≠ 0 → ∃ z : ℕ → EuclideanSpace ℝ (Fin n),
        Tendsto z atTop (𝓝 xBar) ∧ ∀ k, 0 < lam j * P.h (z k) j) := Iff.rfl

/-- Approximate KKT stopping condition (i) at tolerances `(ε, δ)` for `(x, μ, λ)`. -/
def IsApproxKKTTol (P : NLP n m l) (x : EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin m)) (lam : EuclideanSpace ℝ (Fin l)) (eps delta : ℝ) : Prop :=
  (∀ i, 0 ≤ μ i) ∧
  ‖gradient (fun y ↦ P.lagrangian y μ lam) x‖ ≤ eps ∧
  ‖WithLp.ofLp (coordMax 0 (P.g x))‖ ≤ delta ∧
  ‖WithLp.ofLp (P.h x)‖ ≤ delta ∧
  ∀ i, P.g x i < -delta → μ i = 0

/-- Definitional unfolding of `NLP.IsApproxKKTTol`. -/
theorem isApproxKKTTol_def (P : NLP n m l) (x : EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin m)) (lam : EuclideanSpace ℝ (Fin l)) (eps delta : ℝ) :
    P.IsApproxKKTTol x μ lam eps delta = ((∀ i, 0 ≤ μ i) ∧
      ‖gradient (fun y ↦ P.lagrangian y μ lam) x‖ ≤ eps ∧
      ‖WithLp.ofLp (coordMax 0 (P.g x))‖ ≤ delta ∧
      ‖WithLp.ofLp (P.h x)‖ ≤ delta ∧
      ∀ i, P.g x i < -delta → μ i = 0) := rfl

@[simp, grind =] theorem isApproxKKTTol_iff (P : NLP n m l) (x : EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin m)) (lam : EuclideanSpace ℝ (Fin l)) (eps delta : ℝ) :
    P.IsApproxKKTTol x μ lam eps delta ↔ (∀ i, 0 ≤ μ i) ∧
      ‖gradient (fun y ↦ P.lagrangian y μ lam) x‖ ≤ eps ∧
      ‖WithLp.ofLp (coordMax 0 (P.g x))‖ ≤ delta ∧
      ‖WithLp.ofLp (P.h x)‖ ≤ delta ∧
      ∀ i, P.g x i < -delta → μ i = 0 := Iff.rfl

/-- Approximate feasibility-stationarity stopping condition (ii) at tolerances `(δ, δ_low)`. -/
def IsApproxFeasStatTol (P : NLP n m l) (x : EuclideanSpace ℝ (Fin n))
    (delta deltaLow : ℝ) : Prop :=
  ‖gradient P.feasMeas x‖ ≤ deltaLow ∧
  delta < max ‖WithLp.ofLp (coordMax 0 (P.g x))‖ ‖WithLp.ofLp (P.h x)‖

/-- Definitional unfolding of `NLP.IsApproxFeasStatTol`. -/
theorem isApproxFeasStatTol_def (P : NLP n m l) (x : EuclideanSpace ℝ (Fin n))
    (delta deltaLow : ℝ) :
    P.IsApproxFeasStatTol x delta deltaLow = (‖gradient P.feasMeas x‖ ≤ deltaLow ∧
      delta < max ‖WithLp.ofLp (coordMax 0 (P.g x))‖ ‖WithLp.ofLp (P.h x)‖) := rfl

@[simp, grind =] theorem isApproxFeasStatTol_iff (P : NLP n m l) (x : EuclideanSpace ℝ (Fin n))
    (delta deltaLow : ℝ) :
    P.IsApproxFeasStatTol x delta deltaLow ↔ ‖gradient P.feasMeas x‖ ≤ deltaLow ∧
      delta < max ‖WithLp.ofLp (coordMax 0 (P.g x))‖ ‖WithLp.ofLp (P.h x)‖ := Iff.rfl

end QualAndTol

end NLP

namespace ElasticALM

/-- Multiplier-divergence infeasibility condition along an index set `K ⊆ ℕ`: whenever an
inequality multiplier diverges to `+∞` along an infinite subset `L ⊆ K`, some infinite subset
`L_i ⊆ K` witnesses strict violation `0 < g_i(x^k)`; whenever an equality multiplier diverges to
`±∞` along `L`, some infinite subset `L_j ⊆ L` witnesses `0 < λ^k_j h_j(x^k)`. -/
def MultiplierDivergenceImpliesInfeasibility {n m l : ℕ} (alg : ElasticALM n m l)
    (K : Set ℕ) : Prop :=
  (∀ L, L ⊆ K → L.Infinite → ∀ i : Fin m,
    Tendsto (fun k ↦ alg.mu k i) (atTop ⊓ 𝓟 L) atTop →
    ∃ L_i ⊆ K, L_i.Infinite ∧ ∀ k ∈ L_i, 0 < alg.prob.g (alg.x k) i) ∧
  (∀ L, L ⊆ K → L.Infinite → ∀ j : Fin l,
    (Tendsto (fun k ↦ alg.lam k j) (atTop ⊓ 𝓟 L) atTop ∨
      Tendsto (fun k ↦ alg.lam k j) (atTop ⊓ 𝓟 L) atBot) →
    ∃ L_j ⊆ L, L_j.Infinite ∧ ∀ k ∈ L_j, 0 < alg.lam k j * alg.prob.h (alg.x k) j)

/-- Definitional unfolding of `ElasticALM.MultiplierDivergenceImpliesInfeasibility`. -/
theorem multiplierDivergenceImpliesInfeasibility_def {n m l : ℕ} (alg : ElasticALM n m l)
    (K : Set ℕ) :
    alg.MultiplierDivergenceImpliesInfeasibility K =
      ((∀ L, L ⊆ K → L.Infinite → ∀ i : Fin m,
        Tendsto (fun k ↦ alg.mu k i) (atTop ⊓ 𝓟 L) atTop →
        ∃ L_i ⊆ K, L_i.Infinite ∧ ∀ k ∈ L_i, 0 < alg.prob.g (alg.x k) i) ∧
      (∀ L, L ⊆ K → L.Infinite → ∀ j : Fin l,
        (Tendsto (fun k ↦ alg.lam k j) (atTop ⊓ 𝓟 L) atTop ∨
          Tendsto (fun k ↦ alg.lam k j) (atTop ⊓ 𝓟 L) atBot) →
        ∃ L_j ⊆ L, L_j.Infinite ∧ ∀ k ∈ L_j, 0 < alg.lam k j * alg.prob.h (alg.x k) j)) := rfl

/-- Characterization of `ElasticALM.MultiplierDivergenceImpliesInfeasibility`. -/
theorem multiplierDivergenceImpliesInfeasibility_iff {n m l : ℕ} (alg : ElasticALM n m l)
    (K : Set ℕ) :
    alg.MultiplierDivergenceImpliesInfeasibility K ↔
      (∀ L, L ⊆ K → L.Infinite → ∀ i : Fin m,
        Tendsto (fun k ↦ alg.mu k i) (atTop ⊓ 𝓟 L) atTop →
        ∃ L_i ⊆ K, L_i.Infinite ∧ ∀ k ∈ L_i, 0 < alg.prob.g (alg.x k) i) ∧
      (∀ L, L ⊆ K → L.Infinite → ∀ j : Fin l,
        (Tendsto (fun k ↦ alg.lam k j) (atTop ⊓ 𝓟 L) atTop ∨
          Tendsto (fun k ↦ alg.lam k j) (atTop ⊓ 𝓟 L) atBot) →
        ∃ L_j ⊆ L, L_j.Infinite ∧ ∀ k ∈ L_j, 0 < alg.lam k j * alg.prob.h (alg.x k) j) := Iff.rfl

end ElasticALM

end Papers.arxiv_2607_02697
