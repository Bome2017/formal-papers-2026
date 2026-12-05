module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhang Huang, Wei Li, Jie Wang, "Complete
   Trajectory Tracking for Polynomial Differential Variational Inequalities: A Moment-SOS Based
   Structure-Aware Approach", arXiv:2606.09609v1, https://arxiv.org/abs/2606.09609v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Order.Positivstellensatz
public import PaperLib.Analysis.ODE.DifferentialInclusion
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Basic

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Definitions, Canonical Carrier Bridges, and Structural Predicates for PDVIs

Formalizes the core definitions of Huang, Li, and Wang (`arXiv:2606.09609`,
`PDVI.tex`):

- Polynomial Differential Variational Inequality systems (`PDVISystem`), feasible sets, VI
  solution maps bridged to `GameTheory.IsVariationalInequalitySol`, parameter feasible sets, and
  solution graphs (Definition 1, `def:pdvi`).
- Constraint qualifications: LICQ bridged to `Optimization.NonlinearProgram.HasLICQ` plus an
  algebraic Jacobian characterization (`hasLICQAt_iff_linearIndependent_pderiv`) (Definition 3),
  complex nonsingularity (`IsNonsingular`) (Definition 4, `def:nonsingular`), and the Archimedean
  condition bridged to `AddSubmonoid.IsArchimedeanQuadraticModule` with its explicit SOS
  representation (Definition 5).
- Problem regularity assumptions (`SatisfiesAssCore`, Assumption 1, `ass:core`), the parameter
  space partition into continuum, interior, and boundary regions (`contRegion`, `intRegion`,
  `bdryRegion`, Definition 6, `def:parameter_partition`), Carathéodory and piecewise-continuous
  regular solutions, switching degrees, and bifurcation sets (Definitions 7–8,
  `def:switching_degree`, `def:minimal_switching`), the VI gap function (`gapFunction`), and the
  time-stepping RK4 branch-selection trace (`IsRK4BranchTrace`) from Algorithm 3.

## Main declarations

- `Papers.«arxiv-2606.09609».PDVISystem`: polynomial ODE-VI data `(f, F, g)`.
- `Papers.«arxiv-2606.09609».PDVISystem.feasibleSet`, `solSet`, `paramFeasibleSet`, `graphS`.
- `Papers.«arxiv-2606.09609».PDVISystem.HasLICQAt`, `IsNonsingular`, `SatisfiesArchimedean`,
  `SatisfiesAssCore`.
- `Papers.«arxiv-2606.09609».PDVISystem.contRegion`, `intRegion`, `bdryRegion`,
  `bifurcationSet`.
- `Papers.«arxiv-2606.09609».PDVISystem.IsCaratheodorySol`, `IsCaratheodorySolOn`,
  `IsPiecewiseContinuousOn`, `IsRegularSol`, `switchingDegree`, `IsMinimalSwitchingSol`,
  `gapFunction`, `IsRK4BranchTrace`.

## Source correspondence

- `PDVI.tex:116-133` (`\label{def:pdvi}`): `PDVISystem`, `feasibleSet`, `solSet`,
  `IsCaratheodorySol`.
- `PDVI.tex:153-177` (`\label{def:nonsingular}`): `HasLICQAt`, `IsNonsingular`,
  `SatisfiesArchimedean`.
- `PDVI.tex:219-228` (`\label{ass:core}`): `SatisfiesAssCore`.
- `PDVI.tex:342-365` (`\label{def:parameter_partition}`): `contRegion`, `intRegion`,
  `bdryRegion`.
- `PDVI.tex:523-550` (`\label{def:switching_degree}`, `\label{def:minimal_switching}`):
  `bifurcationSet`, `IsRegularSol`, `switchingDegree`, `IsMinimalSwitchingSol`.
- `PDVI.tex:651-655`, `PDVI.tex:747-796` (`\label{alg:sos-rk4}`): `gapFunction`,
  `IsRK4BranchTrace`.

## Formalization Notes

See `README.md#formalization-notes` for full documentation of discrepancies and refuted
theorems in `PDVI.tex`.
-/

public section

open Filter MeasureTheory MvPolynomial Set Topology
open scoped BigOperators ENNReal Gradient InnerProductSpace NNReal

namespace Papers.arxiv_2606_09609

/-! ### 1. PDVI System and Static Variational Inequality Objects -/

/-- A Polynomial Differential Variational Inequality (PDVI) system with state dimension `n`,
control dimension `m`, and `p` polynomial inequality constraints defining `K ⊆ ℝ^m`
(`PDVI.tex`, Definition 1). -/
@[ext]
structure PDVISystem (n m p : ℕ) where
  /-- State ODE polynomial vector field `f : ℝ^n × ℝ^m → ℝ^n`. -/
  f : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℝ
  /-- Variational inequality polynomial operator `F : ℝ^n × ℝ^m → ℝ^m`. -/
  F : Fin m → MvPolynomial (Fin n ⊕ Fin m) ℝ
  /-- Constraint polynomials `g : Fin p → ℝ[u]` cutting out `K = {u | ∀ i, 0 ≤ g i u}`. -/
  g : Fin p → MvPolynomial (Fin m) ℝ

namespace PDVISystem

section Evaluation

variable {n m p : ℕ} (P : PDVISystem n m p)

/-- Evaluate the polynomial ODE vector field `f` at state `x` and control `u`. -/
noncomputable def evalf (x : Fin n → ℝ) (u : Fin m → ℝ) : Fin n → ℝ :=
  fun i ↦ MvPolynomial.eval (Sum.elim x u) (P.f i)

theorem evalf_def :
    P.evalf = fun x u i ↦ MvPolynomial.eval (Sum.elim x u) (P.f i) := by
  rfl

@[simp, grind =]
theorem evalf_apply (x : Fin n → ℝ) (u : Fin m → ℝ) (i : Fin n) :
    P.evalf x u i = MvPolynomial.eval (Sum.elim x u) (P.f i) := by
  rfl

/-- Evaluate the polynomial variational inequality map `F` at state `x` and control `u`. -/
noncomputable def evalF (x : Fin n → ℝ) (u : Fin m → ℝ) : Fin m → ℝ :=
  fun j ↦ MvPolynomial.eval (Sum.elim x u) (P.F j)

theorem evalF_def :
    P.evalF = fun x u j ↦ MvPolynomial.eval (Sum.elim x u) (P.F j) := by
  rfl

@[simp, grind =]
theorem evalF_apply (x : Fin n → ℝ) (u : Fin m → ℝ) (j : Fin m) :
    P.evalF x u j = MvPolynomial.eval (Sum.elim x u) (P.F j) := by
  rfl

/-- Evaluate the constraint polynomials `g` at control `u`. -/
noncomputable def evalg (u : Fin m → ℝ) : Fin p → ℝ :=
  fun k ↦ MvPolynomial.eval u (P.g k)

theorem evalg_def : P.evalg = fun u k ↦ MvPolynomial.eval u (P.g k) := by
  rfl

@[simp, grind =]
theorem evalg_apply (u : Fin m → ℝ) (k : Fin p) :
    P.evalg u k = MvPolynomial.eval u (P.g k) := by
  rfl

private lemma continuous_sumElim : Continuous (fun z : (Fin n → ℝ) × (Fin m → ℝ) ↦
    Sum.elim z.1 z.2) :=
  continuous_pi fun s ↦ match s with
    | Sum.inl i => (continuous_apply i).comp continuous_fst
    | Sum.inr j => (continuous_apply j).comp continuous_snd

/-- Uncurried `P.evalf` is continuous on `(Fin n → ℝ) × (Fin m → ℝ)`. -/
@[fun_prop]
theorem continuous_evalf_prod :
    Continuous (fun z : (Fin n → ℝ) × (Fin m → ℝ) ↦ P.evalf z.1 z.2) :=
  continuous_pi fun i ↦ (MvPolynomial.continuous_eval (P.f i)).comp continuous_sumElim

/-- Uncurried `P.evalF` is continuous on `(Fin n → ℝ) × (Fin m → ℝ)`. -/
@[fun_prop]
theorem continuous_evalF_prod :
    Continuous (fun z : (Fin n → ℝ) × (Fin m → ℝ) ↦ P.evalF z.1 z.2) :=
  continuous_pi fun j ↦ (MvPolynomial.continuous_eval (P.F j)).comp continuous_sumElim

/-- The constraint evaluation map `P.evalg` is continuous on `Fin m → ℝ`. -/
@[fun_prop]
theorem continuous_evalg : Continuous P.evalg :=
  continuous_pi fun k ↦ MvPolynomial.continuous_eval (P.g k)

end Evaluation

section StaticVI

variable {n m p : ℕ} (P : PDVISystem n m p)

/-- The basic closed semialgebraic control constraint set
`K = {u ∈ ℝ^m | ∀ i, 0 ≤ g_i(u)}`. -/
def feasibleSet : Set (Fin m → ℝ) :=
  MvPolynomial.basicClosedSet (Set.range P.g)

theorem feasibleSet_def : P.feasibleSet = MvPolynomial.basicClosedSet (Set.range P.g) := by
  rfl

@[simp, grind =]
theorem mem_feasibleSet_iff {u : Fin m → ℝ} :
    u ∈ P.feasibleSet ↔ ∀ i : Fin p, 0 ≤ P.evalg u i := by
  simp [feasibleSet, MvPolynomial.mem_basicClosedSet_iff]

/-- The feasible control set `P.feasibleSet` is closed in `Fin m → ℝ`. -/
theorem isClosed_feasibleSet : IsClosed P.feasibleSet :=
  MvPolynomial.isClosed_basicClosedSet (Set.range P.g)

/-- The feasible control set `P.feasibleSet` is semialgebraic. -/
theorem isSemialgebraic_feasibleSet : TauCeti.IsSemialgebraic P.feasibleSet := by
  convert TauCeti.IsSemialgebraic.iInter fun i : Fin p ↦
    TauCeti.isSemialgebraic_eval_nonneg (P.g i) using 1
  ext u
  simp

/-- The Euclidean-space embedding `WithLp.toLp 2 '' P.feasibleSet`. -/
def feasibleSetLp : Set (EuclideanSpace ℝ (Fin m)) :=
  WithLp.toLp 2 '' P.feasibleSet

theorem feasibleSetLp_def : P.feasibleSetLp = WithLp.toLp 2 '' P.feasibleSet := by
  rfl

@[simp, grind =]
theorem mem_feasibleSetLp_iff {w : EuclideanSpace ℝ (Fin m)} :
    w ∈ P.feasibleSetLp ↔ WithLp.ofLp w ∈ P.feasibleSet := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact hu
  · intro hw
    exact ⟨WithLp.ofLp w, hw, rfl⟩

/-- The solution set `𝒮(x) = SOL(K, F(x, ·))` of the parametric variational inequality at
parameter `x : Fin n → ℝ`, bridged to `GameTheory.IsVariationalInequalitySol`. -/
def solSet (x : Fin n → ℝ) : Set (Fin m → ℝ) :=
  {u | GameTheory.IsVariationalInequalitySol P.feasibleSetLp
    (fun w : EuclideanSpace ℝ (Fin m) ↦ WithLp.toLp 2 (P.evalF x (WithLp.ofLp w)))
    (WithLp.toLp 2 u)}

theorem solSet_def (x : Fin n → ℝ) :
    P.solSet x = {u | GameTheory.IsVariationalInequalitySol P.feasibleSetLp
      (fun w : EuclideanSpace ℝ (Fin m) ↦ WithLp.toLp 2 (P.evalF x (WithLp.ofLp w)))
      (WithLp.toLp 2 u)} := by
  rfl

@[simp, grind =]
theorem mem_solSet_iff {x : Fin n → ℝ} {u : Fin m → ℝ} :
    u ∈ P.solSet x ↔
      u ∈ P.feasibleSet ∧ ∀ z ∈ P.feasibleSet, 0 ≤ ∑ j : Fin m, P.evalF x u j * (z j - u j) := by
  simp only [solSet, mem_ofPred_eq, GameTheory.isVariationalInequalitySol_iff,
    mem_feasibleSetLp_iff]
  refine and_congr_right fun _ ↦ ⟨fun h z hz ↦ ?_, fun h w hw ↦ ?_⟩
  · have hinner := h (WithLp.toLp 2 z) (by simpa using hz)
    rw [← WithLp.toLp_sub, EuclideanSpace.inner_toLp_toLp] at hinner
    simpa [dotProduct, mul_comm] using hinner
  · have hz := h (WithLp.ofLp w) hw
    have heq : w - WithLp.toLp 2 u = WithLp.toLp 2 (WithLp.ofLp w - u) := rfl
    rw [heq, EuclideanSpace.inner_toLp_toLp]
    simpa [dotProduct, mul_comm] using hz

/-- Every VI solution at `x` belongs to `P.feasibleSet`. -/
theorem solSet_subset_feasibleSet (x : Fin n → ℝ) : P.solSet x ⊆ P.feasibleSet :=
  fun _ hu ↦ (P.mem_solSet_iff.mp hu).1

/-- For every `x`, `P.solSet x` is closed in `Fin m → ℝ`. -/
theorem isClosed_solSet (x : Fin n → ℝ) : IsClosed (P.solSet x) := by
  have heq : P.solSet x = P.feasibleSet ∩
      ⋂ z ∈ P.feasibleSet, {u : Fin m → ℝ | 0 ≤ ∑ j : Fin m, P.evalF x u j * (z j - u j)} := by
    ext u
    simp
  rw [heq]
  refine P.isClosed_feasibleSet.inter (isClosed_biInter fun z _ ↦ isClosed_le continuous_const ?_)
  have hFj (j : Fin m) : Continuous (fun u : Fin m → ℝ ↦ P.evalF x u j) :=
    (continuous_apply j).comp (P.continuous_evalF_prod.comp (continuous_const.prodMk continuous_id))
  fun_prop

/-- The parameter feasible set `𝒟 = {x ∈ ℝ^n | 𝒮(x) ≠ ∅}`. -/
def paramFeasibleSet : Set (Fin n → ℝ) :=
  {x | (P.solSet x).Nonempty}

theorem paramFeasibleSet_def : P.paramFeasibleSet = {x | (P.solSet x).Nonempty} := by
  rfl

@[simp, grind =]
theorem mem_paramFeasibleSet_iff {x : Fin n → ℝ} :
    x ∈ P.paramFeasibleSet ↔ (P.solSet x).Nonempty :=
  Iff.rfl

/-- The graph `Graph(𝒮) = {(x, u) ∈ ℝ^n × ℝ^m | u ∈ 𝒮(x)}` encoded in `Fin n ⊕ Fin m → ℝ`. -/
def graphS : Set (Fin n ⊕ Fin m → ℝ) :=
  {z | z ∘ Sum.inr ∈ P.solSet (z ∘ Sum.inl)}

theorem graphS_def : P.graphS = {z | z ∘ Sum.inr ∈ P.solSet (z ∘ Sum.inl)} := by
  rfl

@[simp, grind =]
theorem mem_graphS_iff {z : Fin n ⊕ Fin m → ℝ} :
    z ∈ P.graphS ↔ z ∘ Sum.inr ∈ P.solSet (z ∘ Sum.inl) :=
  Iff.rfl

theorem sumElim_mem_graphS_iff {x : Fin n → ℝ} {u : Fin m → ℝ} :
    Sum.elim x u ∈ P.graphS ↔ u ∈ P.solSet x := by
  simp [graphS]

end StaticVI

/-! ### 2. Constraint Qualifications, Nonsingularity, Archimedean Condition, and Assumption 1 -/

section ConstraintQualifications

variable {n m p : ℕ} (P : PDVISystem n m p)

/-- Nonlinear program representing the constraints `g_i(u) ≥ 0` on `EuclideanSpace ℝ (Fin m)`
for LICQ (Definition 3). -/
noncomputable def constraintNLP :
    Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin m)) Empty (Fin p) where
  obj := fun _ ↦ 0
  eqCon := isEmptyElim
  ineqCon := fun i u ↦ P.evalg (WithLp.ofLp u) i

theorem constraintNLP_ineqCon (i : Fin p) (u : EuclideanSpace ℝ (Fin m)) :
    P.constraintNLP.ineqCon i u = P.evalg (WithLp.ofLp u) i := by
  rfl

/-- Linear Independence Constraint Qualification (LICQ) at `u : Fin m → ℝ`, bridged to
`Optimization.NonlinearProgram.HasLICQ`. -/
def HasLICQAt (u : Fin m → ℝ) : Prop :=
  P.constraintNLP.HasLICQ (WithLp.toLp 2 u)

theorem hasLICQAt_def (u : Fin m → ℝ) :
    P.HasLICQAt u = P.constraintNLP.HasLICQ (WithLp.toLp 2 u) := by
  rfl

private lemma toDual_toLp_apply {m : ℕ} (w : Fin m → ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) (WithLp.toLp 2 w) v =
      ∑ j : Fin m, w j * v j := by
  rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
  simp [mul_comm]

private lemma hasGradientAt_eval_toLp {m : ℕ} (q : MvPolynomial (Fin m) ℝ) (u : Fin m → ℝ) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin m) ↦ MvPolynomial.eval (WithLp.ofLp z) q)
      (WithLp.toLp 2 fun j : Fin m ↦ MvPolynomial.eval u (MvPolynomial.pderiv j q))
      (WithLp.toLp 2 u) := by
  rw [hasGradientAt_iff_hasFDerivAt]
  induction q using MvPolynomial.induction_on with
  | C r =>
    have hfun : (fun z : EuclideanSpace ℝ (Fin m) ↦
        MvPolynomial.eval (WithLp.ofLp z) (C r)) = fun _ ↦ r := by
      ext z; simp
    rw [hfun]
    refine (hasFDerivAt_const (𝕜 := ℝ) r (WithLp.toLp 2 u)).congr_fderiv ?_
    ext v
    rw [zero_apply, toDual_toLp_apply]
    simp
  | add f₁ f₂ ih₁ ih₂ =>
    have hfun : (fun z : EuclideanSpace ℝ (Fin m) ↦ MvPolynomial.eval (WithLp.ofLp z) (f₁ + f₂)) =
        (fun z ↦ MvPolynomial.eval (WithLp.ofLp z) f₁ + MvPolynomial.eval (WithLp.ofLp z) f₂) := by
      ext z; simp
    rw [hfun]
    refine (ih₁.add ih₂).congr_fderiv ?_
    ext v
    rw [add_apply, toDual_toLp_apply, toDual_toLp_apply, toDual_toLp_apply]
    simp only [map_add, add_mul, Finset.sum_add_distrib]
  | mul_X f k ih =>
    let Lk : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := EuclideanSpace.proj k
    have hk : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin m) ↦ z k) Lk (WithLp.toLp 2 u) :=
      Lk.hasFDerivAt
    have hfun : (fun z : EuclideanSpace ℝ (Fin m) ↦
        MvPolynomial.eval (WithLp.ofLp z) (f * X k)) =
        (fun z ↦ MvPolynomial.eval (WithLp.ofLp z) f * z k) := by
      ext z; simp
    rw [hfun]
    refine (ih.mul hk).congr_fderiv ?_
    ext v
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      toDual_toLp_apply, toDual_toLp_apply]
    dsimp [Lk]
    have hsingle : (∑ j : Fin m,
        MvPolynomial.eval u f * MvPolynomial.eval u (MvPolynomial.pderiv j (X k)) * v j) =
        MvPolynomial.eval u f * v k := by
      have hp (j : Fin m) : MvPolynomial.eval u (MvPolynomial.pderiv j (X k)) =
          if j = k then (1 : ℝ) else 0 := by
        rw [pderiv_X]
        by_cases hjk : j = k <;> simp [hjk]
      simp_rw [hp]
      simp
    calc (MvPolynomial.eval (WithLp.ofLp (WithLp.toLp 2 u)) f * v k +
            (WithLp.toLp 2 u) k * ∑ j : Fin m, MvPolynomial.eval u (pderiv j f) * v j)
        = MvPolynomial.eval u f * v k +
            u k * ∑ j : Fin m, MvPolynomial.eval u (pderiv j f) * v j := rfl
      _ = (∑ j : Fin m,
            MvPolynomial.eval u f * MvPolynomial.eval u (pderiv j (X k)) * v j) +
            ∑ j : Fin m, MvPolynomial.eval u (pderiv j f) * u k * v j := by
          rw [hsingle, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ j : Fin m,
            (MvPolynomial.eval u (pderiv j f) * u k +
              MvPolynomial.eval u f * MvPolynomial.eval u (pderiv j (X k))) * v j := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ j : Fin m, MvPolynomial.eval u (pderiv j (f * X k)) * v j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Derivation.leibniz]
          simp only [eval_add, smul_eq_mul, eval_mul, eval_X]
          ring

/-- Algebraic gradient characterization of `HasLICQAt` via polynomial partial derivatives
`MvPolynomial.pderiv`. -/
theorem hasLICQAt_iff_linearIndependent_pderiv {u : Fin m → ℝ} :
    P.HasLICQAt u ↔ LinearIndependent ℝ (fun i : {i : Fin p // P.evalg u i = 0} ↦
      fun j : Fin m ↦ MvPolynomial.eval u (MvPolynomial.pderiv j (P.g i.1))) := by
  rw [hasLICQAt_def, P.constraintNLP.hasLICQ_iff_gradient]
  have hgrad (i : Fin p) : ∇ (P.constraintNLP.ineqCon i) (WithLp.toLp 2 u) =
      WithLp.toLp 2 (fun j ↦ MvPolynomial.eval u (MvPolynomial.pderiv j (P.g i))) :=
    (hasGradientAt_eval_toLp (P.g i) u).gradient
  let eIdx : Empty ⊕ {j : Fin p // P.constraintNLP.ineqCon j (WithLp.toLp 2 u) = 0} ≃
      {i : Fin p // P.evalg u i = 0} :=
    (Equiv.emptySum Empty _).trans
      (Equiv.subtypeEquivRight fun i ↦ by simp [constraintNLP_ineqCon])
  let eLp : (Fin m → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm
  have heq : (Sum.elim (fun i : Empty ↦ ∇ (P.constraintNLP.eqCon i) (WithLp.toLp 2 u))
      (fun j : {j : Fin p // P.constraintNLP.ineqCon j (WithLp.toLp 2 u) = 0} ↦
        ∇ (P.constraintNLP.ineqCon j.1) (WithLp.toLp 2 u))) =
      ((eLp : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) ∘
        (fun i : {i : Fin p // P.evalg u i = 0} ↦
          fun j : Fin m ↦ MvPolynomial.eval u (MvPolynomial.pderiv j (P.g i.1)))) ∘ eIdx := by
    ext (e | a) k
    · exact e.elim
    · change (∇ (P.constraintNLP.ineqCon a.1) (WithLp.toLp 2 u)) k = _
      rw [hgrad a.1]
      rfl
  rw [heq, linearIndependent_equiv eIdx]
  exact ⟨fun h ↦ h.of_comp eLp.toLinearMap, fun h ↦ h.map' eLp.toLinearMap eLp.ker⟩

/-- Complex nonsingularity of polynomial equality and inequality constraints on `ℂ^m`
(`PDVI.tex`, Definition 4, `def:nonsingular`). -/
def IsNonsingularComplex {q r : ℕ}
    (gEq : Fin q → MvPolynomial (Fin m) ℂ) (gIneq : Fin r → MvPolynomial (Fin m) ℂ) : Prop :=
  ∀ z : Fin m → ℂ, LinearIndependent ℂ
    (Sum.elim
      (fun i : Fin q ↦ fun j : Fin m ↦ MvPolynomial.eval z (MvPolynomial.pderiv j (gEq i)))
      (fun i : {i : Fin r // MvPolynomial.eval z (gIneq i) = 0} ↦
        fun j : Fin m ↦ MvPolynomial.eval z (MvPolynomial.pderiv j (gIneq i.1))))

theorem isNonsingularComplex_def {q r : ℕ}
    (gEq : Fin q → MvPolynomial (Fin m) ℂ) (gIneq : Fin r → MvPolynomial (Fin m) ℂ) :
    IsNonsingularComplex gEq gIneq = (∀ z : Fin m → ℂ, LinearIndependent ℂ
      (Sum.elim
        (fun i : Fin q ↦ fun j : Fin m ↦ MvPolynomial.eval z (MvPolynomial.pderiv j (gEq i)))
        (fun i : {i : Fin r // MvPolynomial.eval z (gIneq i) = 0} ↦
          fun j : Fin m ↦ MvPolynomial.eval z (MvPolynomial.pderiv j (gIneq i.1))))) := by
  rfl

/-- Complex nonsingularity of `P`'s constraint tuple `g` over `ℂ^m`
(`PDVI.tex`, Definition 4, `def:nonsingular`). -/
def IsNonsingular : Prop :=
  IsNonsingularComplex (fun i : Fin 0 ↦ i.elim0)
    (fun i : Fin p ↦ MvPolynomial.map (algebraMap ℝ ℂ) (P.g i))

theorem isNonsingular_def :
    P.IsNonsingular = IsNonsingularComplex (fun i : Fin 0 ↦ i.elim0)
      (fun i : Fin p ↦ MvPolynomial.map (algebraMap ℝ ℂ) (P.g i)) := by
  rfl

theorem isNonsingular_iff :
    P.IsNonsingular ↔ ∀ z : Fin m → ℂ,
      LinearIndependent ℂ (fun i : {i : Fin p // MvPolynomial.eval z
        (MvPolynomial.map (algebraMap ℝ ℂ) (P.g i)) = 0} ↦
        fun j : Fin m ↦ MvPolynomial.eval z
          (MvPolynomial.pderiv j (MvPolynomial.map (algebraMap ℝ ℂ) (P.g i.1)))) := by
  rw [isNonsingular_def, isNonsingularComplex_def]
  refine forall_congr' fun z ↦ ?_
  let e : Fin 0 ⊕ {i : Fin p // MvPolynomial.eval z
      (MvPolynomial.map (algebraMap ℝ ℂ) (P.g i)) = 0} ≃
      {i : Fin p // MvPolynomial.eval z (MvPolynomial.map (algebraMap ℝ ℂ) (P.g i)) = 0} :=
    Equiv.emptySum _ _
  have hcomp : Sum.elim (fun i : Fin 0 ↦ fun j : Fin m ↦ MvPolynomial.eval z
      (MvPolynomial.pderiv j i.elim0))
      (fun i : {i : Fin p // MvPolynomial.eval z
        (MvPolynomial.map (algebraMap ℝ ℂ) (P.g i)) = 0} ↦
        fun j : Fin m ↦ MvPolynomial.eval z
          (MvPolynomial.pderiv j (MvPolynomial.map (algebraMap ℝ ℂ) (P.g i.1)))) =
      (fun i : {i : Fin p // MvPolynomial.eval z
        (MvPolynomial.map (algebraMap ℝ ℂ) (P.g i)) = 0} ↦
        fun j : Fin m ↦ MvPolynomial.eval z
          (MvPolynomial.pderiv j (MvPolynomial.map (algebraMap ℝ ℂ) (P.g i.1)))) ∘ e := by
    ext (⟨i, hi⟩ | a) j
    · omega
    · rfl
  rw [hcomp, linearIndependent_equiv e]

private lemma eval_map_ofReal {m : ℕ} (u : Fin m → ℝ) (q : MvPolynomial (Fin m) ℝ) :
    MvPolynomial.eval (fun j ↦ (u j : ℂ)) (MvPolynomial.map (algebraMap ℝ ℂ) q) =
      (MvPolynomial.eval u q : ℂ) := by
  induction q using MvPolynomial.induction_on with
  | C r => simp
  | add p q ihp ihq => simp [ihp, ihq]
  | mul_X p k ih => simp [ih]

private lemma pderiv_map_ofReal {m : ℕ} (j : Fin m) (q : MvPolynomial (Fin m) ℝ) :
    MvPolynomial.pderiv j (MvPolynomial.map (algebraMap ℝ ℂ) q) =
      MvPolynomial.map (algebraMap ℝ ℂ) (MvPolynomial.pderiv j q) := by
  induction q using MvPolynomial.induction_on with
  | C r => simp
  | add p q ihp ihq => simp [ihp, ihq]
  | mul_X p k ih =>
    simp only [map_mul, map_X, Derivation.leibniz, pderiv_X, map_add, ih]
    by_cases hjk : j = k <;> simp [hjk]

/-- Nonsingularity over `ℂ^m` implies real LICQ at every `u : Fin m → ℝ`. -/
theorem IsNonsingular.hasLICQAt (hns : P.IsNonsingular) (u : Fin m → ℝ) : P.HasLICQAt u := by
  rw [P.hasLICQAt_iff_linearIndependent_pderiv, Fintype.linearIndependent_iff]
  have hcz := (P.isNonsingular_iff.mp hns) (fun j ↦ (u j : ℂ))
  rw [Fintype.linearIndependent_iff] at hcz
  intro c hc i
  have hact (a : Fin p) :
      MvPolynomial.eval (fun j ↦ (u j : ℂ)) (MvPolynomial.map (algebraMap ℝ ℂ) (P.g a)) =
        (P.evalg u a : ℂ) := by
    simpa [evalg_apply] using eval_map_ofReal u (P.g a)
  have hpderiv (a : Fin p) (j : Fin m) :
      MvPolynomial.eval (fun k ↦ (u k : ℂ))
        (MvPolynomial.pderiv j (MvPolynomial.map (algebraMap ℝ ℂ) (P.g a))) =
        (MvPolynomial.eval u (MvPolynomial.pderiv j (P.g a)) : ℂ) := by
    rw [pderiv_map_ofReal, eval_map_ofReal]
  let e : {a : Fin p // P.evalg u a = 0} ≃
      {a : Fin p // MvPolynomial.eval (fun j ↦ (u j : ℂ))
        (MvPolynomial.map (algebraMap ℝ ℂ) (P.g a)) = 0} :=
    Equiv.subtypeEquivRight fun a ↦ by rw [hact a]; exact Complex.ofReal_eq_zero.symm
  have hcz_sum : ∑ a : {a : Fin p // MvPolynomial.eval (fun j ↦ (u j : ℂ))
      (MvPolynomial.map (algebraMap ℝ ℂ) (P.g a)) = 0},
      (c (e.symm a) : ℂ) • (fun j : Fin m ↦ MvPolynomial.eval (fun k ↦ (u k : ℂ))
        (MvPolynomial.pderiv j (MvPolynomial.map (algebraMap ℝ ℂ) (P.g a.1)))) = 0 := by
    ext j
    have hcj : (∑ a : {a : Fin p // P.evalg u a = 0},
        c a * MvPolynomial.eval u (MvPolynomial.pderiv j (P.g a.1))) = 0 := by
      simpa using congr_fun hc j
    have hesum : ∑ a : {a : Fin p // MvPolynomial.eval (fun j ↦ (u j : ℂ))
        (MvPolynomial.map (algebraMap ℝ ℂ) (P.g a)) = 0},
        (c (e.symm a) : ℂ) * MvPolynomial.eval (fun k ↦ (u k : ℂ))
          (MvPolynomial.pderiv j (MvPolynomial.map (algebraMap ℝ ℂ) (P.g a.1))) =
        ((∑ a : {a : Fin p // P.evalg u a = 0},
          c a * MvPolynomial.eval u (MvPolynomial.pderiv j (P.g a.1)) : ℝ) : ℂ) := by
      rw [← e.sum_comp]
      push_cast
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [e.symm_apply_apply, hpderiv]
      rfl
    simpa [hcj] using hesum
  exact Complex.ofReal_eq_zero.mp (by simpa using hcz _ hcz_sum (e i))

/-- Archimedean condition for constraint tuple `g` (`PDVI.tex`, Definition 5), bridged directly
to `AddSubmonoid.IsArchimedeanQuadraticModule`. -/
def SatisfiesArchimedean : Prop :=
  (AddSubmonoid.quadraticModuleClosure (Set.range P.g)).IsArchimedeanQuadraticModule

theorem satisfiesArchimedean_def :
    P.SatisfiesArchimedean =
      (AddSubmonoid.quadraticModuleClosure (Set.range P.g)).IsArchimedeanQuadraticModule := by
  rfl

/-- Membership in `quadraticModuleClosure (Set.range g)` is equivalent to having an explicit
SOS representation `σ₀ + ∑ i, σ i * g i`. -/
theorem mem_quadraticModuleClosure_range_iff {g : Fin p → MvPolynomial (Fin m) ℝ}
    {q : MvPolynomial (Fin m) ℝ} :
    q ∈ AddSubmonoid.quadraticModuleClosure (Set.range g) ↔
      ∃ (σ₀ : MvPolynomial (Fin m) ℝ) (σ : Fin p → MvPolynomial (Fin m) ℝ),
        IsSumSq σ₀ ∧ (∀ i, IsSumSq (σ i)) ∧ q = σ₀ + ∑ i : Fin p, σ i * g i := by
  classical
  have hM := AddSubmonoid.isQuadraticModule_quadraticModuleClosure (Set.range g)
  refine ⟨fun hq ↦ ?_, ?_⟩
  · induction hq using AddSubmonoid.closure_induction with
    | mem y hy =>
      rcases hy with ⟨a, rfl⟩ | ⟨a, _, ⟨i, rfl⟩, rfl⟩
      · refine ⟨a ^ 2, 0, (IsSquare.sq a).isSumSq, fun _ ↦ IsSumSq.zero, by simp⟩
      · refine ⟨0, Pi.single i (a ^ 2), IsSumSq.zero, fun j ↦ ?_, ?_⟩
        · by_cases hji : j = i
          · subst hji; simp [(IsSquare.sq a).isSumSq]
          · simp [Pi.single_eq_of_ne hji, IsSumSq.zero]
        · simp [Pi.single_apply]
    | zero => exact ⟨0, 0, IsSumSq.zero, fun _ ↦ IsSumSq.zero, by simp⟩
    | add x y _ _ ihx ihy =>
      obtain ⟨σ₀₁, σ₁, h01, h1, rfl⟩ := ihx
      obtain ⟨σ₀₂, σ₂, h02, h2, rfl⟩ := ihy
      refine ⟨σ₀₁ + σ₀₂, σ₁ + σ₂, h01.add h02, fun i ↦ (h1 i).add (h2 i), ?_⟩
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      ring
  · rintro ⟨σ₀, σ, h0, hσ, rfl⟩
    refine (AddSubmonoid.quadraticModuleClosure (Set.range g)).add_mem
      (hM.mem_of_isSumSq h0) ?_
    exact sum_mem fun i _ ↦ hM.isSumSq_mul_mem (hσ i)
      (AddSubmonoid.subset_quadraticModuleClosure _ ⟨i, rfl⟩)

/-- Characterization of `SatisfiesArchimedean` matching Definition 5 of `PDVI.tex`:
`R - ‖u‖² = σ₀ + ∑ i, σ_i g_i` for some `R > 0` and sums-of-squares `σ₀, σ_i`. -/
theorem satisfiesArchimedean_iff_exists_sos_repr :
    P.SatisfiesArchimedean ↔
      ∃ R : ℝ, 0 < R ∧
        ∃ (σ₀ : MvPolynomial (Fin m) ℝ) (σ : Fin p → MvPolynomial (Fin m) ℝ),
          IsSumSq σ₀ ∧ (∀ i, IsSumSq (σ i)) ∧
          MvPolynomial.C R - ∑ j : Fin m, MvPolynomial.X j ^ 2 =
            σ₀ + ∑ i : Fin p, σ i * P.g i := by
  rw [satisfiesArchimedean_def, AddSubmonoid.isArchimedeanQuadraticModule_iff_sum_X_sq]
  have hqm := AddSubmonoid.isQuadraticModule_quadraticModuleClosure (Set.range P.g)
  refine ⟨fun ⟨_, N, hN⟩ ↦ ?_, fun ⟨R, _, σ₀, σ, h0, hσ, hEq⟩ ↦ ⟨hqm, Nat.ceil R, ?_⟩⟩
  · rw [mem_quadraticModuleClosure_range_iff] at hN
    obtain ⟨σ₀, σ, h0, hσ, hN_eq⟩ := hN
    refine ⟨(N : ℝ) + 1, by positivity, 1 + σ₀, σ, IsSumSq.one.add h0, hσ, ?_⟩
    have hnat : MvPolynomial.C ((N : ℝ) + 1) = ((N : MvPolynomial (Fin m) ℝ) + 1) := by
      simp [map_add, map_natCast]
    rw [hnat, add_sub_right_comm, hN_eq]
    ring
  · rw [mem_quadraticModuleClosure_range_iff]
    have hge : 0 ≤ (Nat.ceil R : ℝ) - R := sub_nonneg.mpr (Nat.le_ceil R)
    let c : MvPolynomial (Fin m) ℝ := MvPolynomial.C (Real.sqrt ((Nat.ceil R : ℝ) - R)) ^ 2
    refine ⟨c + σ₀, σ, (IsSquare.sq _).isSumSq.add h0, hσ, ?_⟩
    have hc : c = MvPolynomial.C ((Nat.ceil R : ℝ) - R) := by
      simp [c, ← map_pow, Real.sq_sqrt hge]
    have hnat : ((Nat.ceil R : ℕ) : MvPolynomial (Fin m) ℝ) = MvPolynomial.C (Nat.ceil R : ℝ) := by
      simp
    rw [hnat, hc, map_sub, add_assoc, ← hEq]
    ring

/-- Assumption 1 (`PDVI.tex`, `ass:core`): `K` is nonempty and compact (and basic closed
semialgebraic), LICQ holds at every point of `K`, and `f, F` are polynomial. -/
structure SatisfiesAssCore : Prop where
  /-- The constraint set `K` is nonempty. -/
  nonempty : P.feasibleSet.Nonempty
  /-- The constraint set `K` is compact (closed and bounded). -/
  compact : IsCompact P.feasibleSet
  /-- LICQ holds at every point `u ∈ K`. -/
  licq : ∀ u ∈ P.feasibleSet, P.HasLICQAt u

end ConstraintQualifications

/-! ### 3. Parameter Space Partition and Gap Function -/

section PartitionAndGap

variable {n m p : ℕ} (P : PDVISystem n m p)

/-- Continuum-solution region `𝒟_cont = {x ∈ 𝒟 | dim(𝒮(x)) ≥ 1}` (`PDVI.tex`, Definition 6). -/
def contRegion : Set (Fin n → ℝ) :=
  {x ∈ P.paramFeasibleSet | (1 : WithBot ℕ∞) ≤ TauCeti.semialgebraicDim (P.solSet x)}

theorem contRegion_def :
    P.contRegion =
      {x ∈ P.paramFeasibleSet | (1 : WithBot ℕ∞) ≤ TauCeti.semialgebraicDim (P.solSet x)} := by
  rfl

@[simp, grind =]
theorem mem_contRegion_iff {x : Fin n → ℝ} :
    x ∈ P.contRegion ↔
      x ∈ P.paramFeasibleSet ∧ (1 : WithBot ℕ∞) ≤ TauCeti.semialgebraicDim (P.solSet x) :=
  Iff.rfl

/-- Interior-point-solution region `𝒟_int = {x ∈ 𝒟 \ 𝒟_cont | (𝒮(x) ∩ int(K)).Nonempty}`
(`PDVI.tex`, Definition 6). -/
def intRegion : Set (Fin n → ℝ) :=
  {x ∈ P.paramFeasibleSet \ P.contRegion | (P.solSet x ∩ interior P.feasibleSet).Nonempty}

theorem intRegion_def :
    P.intRegion =
      {x ∈ P.paramFeasibleSet \ P.contRegion | (P.solSet x ∩ interior P.feasibleSet).Nonempty} := by
  rfl

@[simp, grind =]
theorem mem_intRegion_iff {x : Fin n → ℝ} :
    x ∈ P.intRegion ↔
      x ∈ P.paramFeasibleSet \ P.contRegion ∧ (P.solSet x ∩ interior P.feasibleSet).Nonempty :=
  Iff.rfl

/-- Pure-boundary-solution region `𝒟_∂ = {x ∈ 𝒟 \ 𝒟_cont | 𝒮(x) ⊆ ∂K}`
(`PDVI.tex`, Definition 6). -/
def bdryRegion : Set (Fin n → ℝ) :=
  {x ∈ P.paramFeasibleSet \ P.contRegion | P.solSet x ⊆ frontier P.feasibleSet}

theorem bdryRegion_def :
    P.bdryRegion =
      {x ∈ P.paramFeasibleSet \ P.contRegion | P.solSet x ⊆ frontier P.feasibleSet} := by
  rfl

@[simp, grind =]
theorem mem_bdryRegion_iff {x : Fin n → ℝ} :
    x ∈ P.bdryRegion ↔
      x ∈ P.paramFeasibleSet \ P.contRegion ∧ P.solSet x ⊆ frontier P.feasibleSet :=
  Iff.rfl

/-- Bifurcation set `ℬ = ∂𝒟_int ∪ ∂𝒟_∂ ∪ 𝒟_cont` (`PDVI.tex`, Definition 7). -/
def bifurcationSet : Set (Fin n → ℝ) :=
  frontier P.intRegion ∪ frontier P.bdryRegion ∪ P.contRegion

theorem bifurcationSet_def :
    P.bifurcationSet = frontier P.intRegion ∪ frontier P.bdryRegion ∪ P.contRegion := by
  rfl

@[simp, grind =]
theorem mem_bifurcationSet_iff {x : Fin n → ℝ} :
    x ∈ P.bifurcationSet ↔
      x ∈ frontier P.intRegion ∨ x ∈ frontier P.bdryRegion ∨ x ∈ P.contRegion := by
  simp [bifurcationSet, or_assoc]

/-- The regularized VI gap function `γ(u) = inf_{z ∈ K} ⟨F(x, u), z - u⟩` (`PDVI.tex:653`). -/
noncomputable def gapFunction (x : Fin n → ℝ) (u : Fin m → ℝ) : ℝ :=
  sInf ((fun z : Fin m → ℝ ↦ ∑ j : Fin m, P.evalF x u j * (z j - u j)) '' P.feasibleSet)

theorem gapFunction_def (x : Fin n → ℝ) (u : Fin m → ℝ) :
    P.gapFunction x u =
      sInf ((fun z : Fin m → ℝ ↦ ∑ j : Fin m, P.evalF x u j * (z j - u j)) '' P.feasibleSet) := by
  rfl

end PartitionAndGap

/-! ### 4. Dynamic Solutions, Piecewise Continuity, Switching Degree, and RK4 Traces -/

section Dynamics

variable {n m p : ℕ} (P : PDVISystem n m p)

/-- Carathéodory solution `(x, u)` on `[0, T]` (`T > 0`) (`PDVI.tex`, Definition 1, `def:pdvi`):
`x` is absolutely continuous, `u` is Lebesgue measurable and essentially bounded on `[0, T]`,
`x'(t) = f(x(t), u(t))` a.e., `u(t) ∈ 𝒮(x(t))` a.e., and `x(0) = x₀`. -/
def IsCaratheodorySol (T : ℝ) (x₀ : Fin n → ℝ)
    (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) : Prop :=
  0 < T ∧
    ODE.IsAbsolutelyContinuousOn x 0 T ∧
    NullMeasurable u (volume.restrict (Set.Icc 0 T)) ∧
    (∃ M : ℝ, ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), ‖u t‖ ≤ M) ∧
    (∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), HasDerivAt x (P.evalf (x t) (u t)) t) ∧
    (∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), u t ∈ P.solSet (x t)) ∧
    x 0 = x₀

theorem isCaratheodorySol_def (T : ℝ) (x₀ : Fin n → ℝ)
    (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) :
    P.IsCaratheodorySol T x₀ x u =
      (0 < T ∧ ODE.IsAbsolutelyContinuousOn x 0 T ∧
        NullMeasurable u (volume.restrict (Set.Icc 0 T)) ∧
        (∃ M : ℝ, ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), ‖u t‖ ≤ M) ∧
        (∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), HasDerivAt x (P.evalf (x t) (u t)) t) ∧
        (∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), u t ∈ P.solSet (x t)) ∧
        x 0 = x₀) := by
  rfl

@[simp, grind =]
theorem isCaratheodorySol_iff {T : ℝ} {x₀ : Fin n → ℝ}
    {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ} :
    P.IsCaratheodorySol T x₀ x u ↔
      0 < T ∧ ODE.IsAbsolutelyContinuousOn x 0 T ∧
        NullMeasurable u (volume.restrict (Set.Icc 0 T)) ∧
        (∃ M : ℝ, ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), ‖u t‖ ≤ M) ∧
        (∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), HasDerivAt x (P.evalf (x t) (u t)) t) ∧
        (∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), u t ∈ P.solSet (x t)) ∧
        x 0 = x₀ :=
  Iff.rfl

/-- Half-open interval `[0, T)` Carathéodory solution (`PDVI.tex:566-568`) with `T ∈ (0, ∞]`,
where the VI holds pointwise at every `t ∈ [0, T)`. -/
def IsCaratheodorySolOn (T : ℝ≥0∞) (x₀ : Fin n → ℝ)
    (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) : Prop :=
  0 < T ∧
    (∀ b : ℝ, 0 < b → ENNReal.ofReal b < T → P.IsCaratheodorySol b x₀ x u) ∧
    (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < T → u t ∈ P.solSet (x t))

theorem isCaratheodorySolOn_def (T : ℝ≥0∞) (x₀ : Fin n → ℝ)
    (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) :
    P.IsCaratheodorySolOn T x₀ x u =
      (0 < T ∧ (∀ b : ℝ, 0 < b → ENNReal.ofReal b < T → P.IsCaratheodorySol b x₀ x u) ∧
        (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < T → u t ∈ P.solSet (x t))) := by
  rfl

@[simp, grind =]
theorem isCaratheodorySolOn_iff {T : ℝ≥0∞} {x₀ : Fin n → ℝ}
    {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ} :
    P.IsCaratheodorySolOn T x₀ x u ↔
      0 < T ∧ (∀ b : ℝ, 0 < b → ENNReal.ofReal b < T → P.IsCaratheodorySol b x₀ x u) ∧
        (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < T → u t ∈ P.solSet (x t)) :=
  Iff.rfl

/-- Discontinuity locus of a control `u : ℝ → Fin m → ℝ` within a domain `S ⊆ ℝ`. -/
def discontSetWithin (u : ℝ → Fin m → ℝ) (S : Set ℝ) : Set ℝ :=
  {t ∈ S | ¬ ContinuousWithinAt u S t}

theorem discontSetWithin_def (u : ℝ → Fin m → ℝ) (S : Set ℝ) :
    discontSetWithin u S = {t ∈ S | ¬ ContinuousWithinAt u S t} := by
  rfl

@[simp, grind =]
theorem mem_discontSetWithin_iff {u : ℝ → Fin m → ℝ} {S : Set ℝ} {t : ℝ} :
    t ∈ discontSetWithin u S ↔ t ∈ S ∧ ¬ ContinuousWithinAt u S t :=
  Iff.rfl

/-- Piecewise continuity of `u` on `S ⊆ ℝ`: on every compact subinterval `[a, b] ⊆ S`, `u` has
only finitely many discontinuities within `S`, and finite one-sided limits exist everywhere. -/
def IsPiecewiseContinuousOn (u : ℝ → Fin m → ℝ) (S : Set ℝ) : Prop :=
  (∀ a b : ℝ, a ≤ b → Set.Icc a b ⊆ S → (discontSetWithin u S ∩ Set.Icc a b).Finite) ∧
    (∀ a b : ℝ, a ≤ b → Set.Icc a b ⊆ S →
      (∀ t ∈ Set.Ioc a b, ∃ l, Tendsto u (𝓝[<] t) (𝓝 l)) ∧
      (∀ t ∈ Set.Ico a b, ∃ r, Tendsto u (𝓝[>] t) (𝓝 r)))

theorem isPiecewiseContinuousOn_def (u : ℝ → Fin m → ℝ) (S : Set ℝ) :
    IsPiecewiseContinuousOn u S =
      ((∀ a b : ℝ, a ≤ b → Set.Icc a b ⊆ S → (discontSetWithin u S ∩ Set.Icc a b).Finite) ∧
        (∀ a b : ℝ, a ≤ b → Set.Icc a b ⊆ S →
          (∀ t ∈ Set.Ioc a b, ∃ l, Tendsto u (𝓝[<] t) (𝓝 l)) ∧
          (∀ t ∈ Set.Ico a b, ∃ r, Tendsto u (𝓝[>] t) (𝓝 r)))) := by
  rfl

theorem isPiecewiseContinuousOn_iff {u : ℝ → Fin m → ℝ} {S : Set ℝ} :
    IsPiecewiseContinuousOn u S ↔
      (∀ a b : ℝ, a ≤ b → Set.Icc a b ⊆ S → (discontSetWithin u S ∩ Set.Icc a b).Finite) ∧
        (∀ a b : ℝ, a ≤ b → Set.Icc a b ⊆ S →
          (∀ t ∈ Set.Ioc a b, ∃ l, Tendsto u (𝓝[<] t) (𝓝 l)) ∧
          (∀ t ∈ Set.Ico a b, ∃ r, Tendsto u (𝓝[>] t) (𝓝 r))) :=
  Iff.rfl

/-- Regular solution on `[0, T]` (`PDVI.tex`, Definition 7, `def:switching_degree`). -/
def IsRegularSol (T : ℝ) (x₀ : Fin n → ℝ)
    (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) : Prop :=
  P.IsCaratheodorySol T x₀ x u ∧ IsPiecewiseContinuousOn u (Set.Icc 0 T)

theorem isRegularSol_def (T : ℝ) (x₀ : Fin n → ℝ)
    (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) :
    P.IsRegularSol T x₀ x u =
      (P.IsCaratheodorySol T x₀ x u ∧ IsPiecewiseContinuousOn u (Set.Icc 0 T)) := by
  rfl

@[simp, grind =]
theorem isRegularSol_iff {T : ℝ} {x₀ : Fin n → ℝ}
    {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ} :
    P.IsRegularSol T x₀ x u ↔
      P.IsCaratheodorySol T x₀ x u ∧ IsPiecewiseContinuousOn u (Set.Icc 0 T) :=
  Iff.rfl

/-- Regular solution on the half-open interval `[0, T)` (`T ∈ (0, ∞]`). -/
def IsRegularSolOn (T : ℝ≥0∞) (x₀ : Fin n → ℝ)
    (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) : Prop :=
  P.IsCaratheodorySolOn T x₀ x u ∧
    IsPiecewiseContinuousOn u {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T}

theorem isRegularSolOn_def (T : ℝ≥0∞) (x₀ : Fin n → ℝ)
    (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) :
    P.IsRegularSolOn T x₀ x u = (P.IsCaratheodorySolOn T x₀ x u ∧
      IsPiecewiseContinuousOn u {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T}) := by
  rfl

@[simp, grind =]
theorem isRegularSolOn_iff {T : ℝ≥0∞} {x₀ : Fin n → ℝ}
    {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ} :
    P.IsRegularSolOn T x₀ x u ↔ P.IsCaratheodorySolOn T x₀ x u ∧
      IsPiecewiseContinuousOn u {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T} :=
  Iff.rfl

/-- Switching degree `σ(x, u) = #{t ∈ [0, T] | u discontinuous at t}`
(`PDVI.tex`, Definition 7, `def:switching_degree`). -/
noncomputable def switchingDegree (u : ℝ → Fin m → ℝ) (T : ℝ) : ℕ :=
  (discontSetWithin u (Set.Icc 0 T)).ncard

theorem switchingDegree_def (u : ℝ → Fin m → ℝ) (T : ℝ) :
    switchingDegree u T = (discontSetWithin u (Set.Icc 0 T)).ncard := by
  rfl

/-- Minimal-switching regular solution predicate (`PDVI.tex`, Definition 8). -/
def IsMinimalSwitchingSol (T : ℝ) (x₀ : Fin n → ℝ)
    (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) : Prop :=
  P.IsRegularSol T x₀ x u ∧
    ∀ x' u', P.IsRegularSol T x₀ x' u' → switchingDegree u T ≤ switchingDegree u' T

theorem isMinimalSwitchingSol_def (T : ℝ) (x₀ : Fin n → ℝ)
    (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) :
    P.IsMinimalSwitchingSol T x₀ x u = (P.IsRegularSol T x₀ x u ∧
      ∀ x' u', P.IsRegularSol T x₀ x' u' → switchingDegree u T ≤ switchingDegree u' T) := by
  rfl

@[simp, grind =]
theorem isMinimalSwitchingSol_iff {T : ℝ} {x₀ : Fin n → ℝ}
    {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ} :
    P.IsMinimalSwitchingSol T x₀ x u ↔ P.IsRegularSol T x₀ x u ∧
      ∀ x' u', P.IsRegularSol T x₀ x' u' → switchingDegree u T ≤ switchingDegree u' T :=
  Iff.rfl

/-- Minimal switching degree `σ_min(x₀, T)` (`PDVI.tex`, Definition 8). -/
noncomputable def minimalSwitchingDegree (T : ℝ) (x₀ : Fin n → ℝ) : ℕ :=
  sInf {d : ℕ | ∃ x u, P.IsRegularSol T x₀ x u ∧ switchingDegree u T = d}

theorem minimalSwitchingDegree_def (T : ℝ) (x₀ : Fin n → ℝ) :
    P.minimalSwitchingDegree T x₀ =
      sInf {d : ℕ | ∃ x u, P.IsRegularSol T x₀ x u ∧ switchingDegree u T = d} := by
  rfl

/-- Minimal distance selection relation: `uSel ∈ P.solSet y` minimizes Euclidean distance to
`uPrev` among all elements of `P.solSet y` (`(SEL)` rule, `PDVI.tex:738, 818`). -/
def IsClosestSol (y : Fin n → ℝ) (uPrev uSel : Fin m → ℝ) : Prop :=
  uSel ∈ P.solSet y ∧
    ∀ v ∈ P.solSet y, dist (WithLp.toLp 2 uSel) (WithLp.toLp 2 uPrev) ≤
      dist (WithLp.toLp 2 v) (WithLp.toLp 2 uPrev)

theorem isClosestSol_def (y : Fin n → ℝ) (uPrev uSel : Fin m → ℝ) :
    P.IsClosestSol y uPrev uSel = (uSel ∈ P.solSet y ∧
      ∀ v ∈ P.solSet y, dist (WithLp.toLp 2 uSel) (WithLp.toLp 2 uPrev) ≤
        dist (WithLp.toLp 2 v) (WithLp.toLp 2 uPrev)) := by
  rfl

@[simp, grind =]
theorem isClosestSol_iff {y : Fin n → ℝ} {uPrev uSel : Fin m → ℝ} :
    P.IsClosestSol y uPrev uSel ↔ uSel ∈ P.solSet y ∧
      ∀ v ∈ P.solSet y, dist (WithLp.toLp 2 uSel) (WithLp.toLp 2 uPrev) ≤
        dist (WithLp.toLp 2 v) (WithLp.toLp 2 uPrev) :=
  Iff.rfl

/-- Discrete RK4 trajectory trace with uniform step size `h > 0` and exact VI selection `(SEL)`
(`PDVI.tex`, Algorithm 3, `alg:sos-rk4`, and Assumptions `(B3)`–`(B4)`). -/
def IsRK4BranchTrace (h : ℝ) (x₀ : Fin n → ℝ)
    (xSeq : ℕ → Fin n → ℝ) (uSeq : ℕ → Fin m → ℝ) : Prop :=
  xSeq 0 = x₀ ∧ uSeq 0 ∈ P.solSet x₀ ∧
    ∀ k : ℕ, ∃ v₁ v₂ v₃ v₄ : Fin m → ℝ,
      let y₁ := xSeq k
      let y₂ := y₁ + (h / 2) • P.evalf y₁ v₁
      let y₃ := y₁ + (h / 2) • P.evalf y₂ v₂
      let y₄ := y₁ + h • P.evalf y₃ v₃
      P.IsClosestSol y₁ (uSeq k) v₁ ∧
      P.IsClosestSol y₂ v₁ v₂ ∧
      P.IsClosestSol y₃ v₂ v₃ ∧
      P.IsClosestSol y₄ v₃ v₄ ∧
      xSeq (k + 1) = y₁ + (h / 6) •
        (P.evalf y₁ v₁ + (2 : ℝ) • P.evalf y₂ v₂ + (2 : ℝ) • P.evalf y₃ v₃ + P.evalf y₄ v₄) ∧
      P.IsClosestSol (xSeq (k + 1)) v₄ (uSeq (k + 1))

theorem isRK4BranchTrace_def (h : ℝ) (x₀ : Fin n → ℝ)
    (xSeq : ℕ → Fin n → ℝ) (uSeq : ℕ → Fin m → ℝ) :
    P.IsRK4BranchTrace h x₀ xSeq uSeq = (xSeq 0 = x₀ ∧ uSeq 0 ∈ P.solSet x₀ ∧
      ∀ k : ℕ, ∃ v₁ v₂ v₃ v₄ : Fin m → ℝ,
        let y₁ := xSeq k
        let y₂ := y₁ + (h / 2) • P.evalf y₁ v₁
        let y₃ := y₁ + (h / 2) • P.evalf y₂ v₂
        let y₄ := y₁ + h • P.evalf y₃ v₃
        P.IsClosestSol y₁ (uSeq k) v₁ ∧
        P.IsClosestSol y₂ v₁ v₂ ∧
        P.IsClosestSol y₃ v₂ v₃ ∧
        P.IsClosestSol y₄ v₃ v₄ ∧
        xSeq (k + 1) = y₁ + (h / 6) •
          (P.evalf y₁ v₁ + (2 : ℝ) • P.evalf y₂ v₂ + (2 : ℝ) • P.evalf y₃ v₃ + P.evalf y₄ v₄) ∧
        P.IsClosestSol (xSeq (k + 1)) v₄ (uSeq (k + 1))) := by
  rfl

theorem isRK4BranchTrace_iff {h : ℝ} {x₀ : Fin n → ℝ}
    {xSeq : ℕ → Fin n → ℝ} {uSeq : ℕ → Fin m → ℝ} :
    P.IsRK4BranchTrace h x₀ xSeq uSeq ↔ xSeq 0 = x₀ ∧ uSeq 0 ∈ P.solSet x₀ ∧
      ∀ k : ℕ, ∃ v₁ v₂ v₃ v₄ : Fin m → ℝ,
        let y₁ := xSeq k
        let y₂ := y₁ + (h / 2) • P.evalf y₁ v₁
        let y₃ := y₁ + (h / 2) • P.evalf y₂ v₂
        let y₄ := y₁ + h • P.evalf y₃ v₃
        P.IsClosestSol y₁ (uSeq k) v₁ ∧
        P.IsClosestSol y₂ v₁ v₂ ∧
        P.IsClosestSol y₃ v₂ v₃ ∧
        P.IsClosestSol y₄ v₃ v₄ ∧
        xSeq (k + 1) = y₁ + (h / 6) •
          (P.evalf y₁ v₁ + (2 : ℝ) • P.evalf y₂ v₂ + (2 : ℝ) • P.evalf y₃ v₃ + P.evalf y₄ v₄) ∧
        P.IsClosestSol (xSeq (k + 1)) v₄ (uSeq (k + 1)) :=
  Iff.rfl

end Dynamics

end PDVISystem

end Papers.arxiv_2606_09609
