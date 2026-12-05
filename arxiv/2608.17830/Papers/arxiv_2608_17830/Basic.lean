module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Cipolla, Oliver Stein, Alain
   Zemkoho, "A single loop method for quadratic minmax optimization", arXiv:2608.17830,
   https://arxiv.org/abs/2608.17830. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Quadratic Minmax Problems with Coupled Inner Constraints

Formalization of Section 1 of Stefano Cipolla, Oliver Stein, and Alain Zemkoho,
*A single loop method for quadratic minmax optimization* (`arXiv:2608.17830`):

- `QuadraticMinMaxProblem`: problem data `(Q11, Q22, Q12, cx, cy, AO, bO, AI, BI, bI)` with
  symmetric positive semidefinite blocks `Q11`, `Q22`, dimensions `p < n`, `q < m`, and
  nonemptiness of the inner solution set `S(x)` for all outer feasible `x ∈ X`.
- `outerSet`, `innerSet`, `obj`, `innerOptSet`, `optimalValue`.
- `IsLocalOptimal`, `IsGlobalOptimal` (`Definition 1.1`), `InnerKKT`, `kktISet`, `OuterKKT`,
  `JointKKT`, `IsStationary` (`Definition 1.2`).
- Equivalence between `y ∈ S(x)` and inner KKT solvability (`mem_innerOptSet_iff_exists_innerKKT`)
  derived via `Optimization.isQPPrimalOpt_iff_exists_isQPKKT`.
- Compact joint block matrices `(Q, c, A, b)` and `(Qhat, chat, AhatT)` used in Sections 2.4 and 3.
- Concrete running example (`runningExample`, Example 1.3) for any parameter `delta > 4 / 3`,
  including full verification of `nonempty_S` for all `x ∈ X` and stationarity at `x̄ = (4, 0)`.
-/

@[expose] public section

open Matrix Set
open scoped Topology BigOperators

namespace Papers.arxiv_2608_17830

/-! ### 1. Problem Formulation, Feasible Sets, and Value Function -/

/-- A quadratic minmax optimization problem `(P)`:
`min_{x ∈ X} max_{y ∈ Y(x)} f(x, y)` where `Q11, Q22` are symmetric positive semidefinite,
`p < n`, `q < m`, and `S(x)` is nonempty for every `x ∈ X`. -/
structure QuadraticMinMaxProblem (n m p q : ℕ) where
  /-- Symmetric positive semidefinite outer quadratic Hessian block `Q11`. -/
  Q11 : Matrix (Fin n) (Fin n) ℝ
  /-- Symmetric positive semidefinite inner quadratic Hessian block `Q22`. -/
  Q22 : Matrix (Fin m) (Fin m) ℝ
  /-- Outer–inner bilinear coupling matrix `Q12`. -/
  Q12 : Matrix (Fin n) (Fin m) ℝ
  /-- Linear objective vector `c_x` for outer variables. -/
  cx : Fin n → ℝ
  /-- Linear objective vector `c_y` for inner variables. -/
  cy : Fin m → ℝ
  /-- Outer equality constraint matrix `A_O`. -/
  AO : Matrix (Fin p) (Fin n) ℝ
  /-- Outer equality constraint right-hand side `b_O`. -/
  bO : Fin p → ℝ
  /-- Inner equality coupling matrix `A_I` on outer variables. -/
  AI : Matrix (Fin q) (Fin n) ℝ
  /-- Inner equality constraint matrix `B_I` on inner variables. -/
  BI : Matrix (Fin q) (Fin m) ℝ
  /-- Inner equality constraint right-hand side `b_I`. -/
  bI : Fin q → ℝ
  /-- Positive semidefiniteness of `Q11`. -/
  Q11_posSemidef : Q11.PosSemidef
  /-- Positive semidefiniteness of `Q22`. -/
  Q22_posSemidef : Q22.PosSemidef
  /-- Strict outer dimension slack `p < n`. -/
  p_lt_n : p < n
  /-- Strict inner dimension slack `q < m`. -/
  q_lt_m : q < m
  /-- Nonemptiness of the inner solution set `S(x)` for all outer feasible `x ∈ X`. -/
  nonempty_S : ∀ x : Fin n → ℝ, (AO *ᵥ x = bO ∧ ∀ i, 0 ≤ x i) →
    ∃ y : Fin m → ℝ, (AI *ᵥ x + BI *ᵥ y = bI ∧ ∀ j, 0 ≤ y j) ∧
      ∀ y' : Fin m → ℝ, (AI *ᵥ x + BI *ᵥ y' = bI ∧ ∀ j, 0 ≤ y' j) →
        (1 / 2 : ℝ) * (x ⬝ᵥ (Q11 *ᵥ x)) + x ⬝ᵥ (Q12 *ᵥ y') -
            (1 / 2 : ℝ) * (y' ⬝ᵥ (Q22 *ᵥ y')) + cx ⬝ᵥ x + cy ⬝ᵥ y' ≤
          (1 / 2 : ℝ) * (x ⬝ᵥ (Q11 *ᵥ x)) + x ⬝ᵥ (Q12 *ᵥ y) -
            (1 / 2 : ℝ) * (y ⬝ᵥ (Q22 *ᵥ y)) + cx ⬝ᵥ x + cy ⬝ᵥ y

namespace QuadraticMinMaxProblem

private lemma continuous_mulVec_coord {ι κ : Type*} [Fintype ι] (M : Matrix κ ι ℝ) (i : κ) :
    Continuous fun x : ι → ℝ ↦ (M *ᵥ x) i := by
  simpa only [mulVec, dotProduct] using
    continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.fun_mul (continuous_apply j)

section Basic
variable {n m p q : ℕ} (P : QuadraticMinMaxProblem n m p q)

/-- Symmetry of `P.Q11`. -/
theorem Q11_isSymm : P.Q11.IsSymm := by
  ext i j
  simpa [Matrix.conjTranspose] using congr_fun (congr_fun P.Q11_posSemidef.isHermitian.eq i) j

/-- Symmetry of `P.Q22`. -/
theorem Q22_isSymm : P.Q22.IsSymm := by
  ext i j
  simpa [Matrix.conjTranspose] using congr_fun (congr_fun P.Q22_posSemidef.isHermitian.eq i) j

/-- Outer feasible set `X = {x ∈ ℝ^n | A_O x = b_O, x ≥ 0}`. -/
def outerSet : Set (Fin n → ℝ) :=
  {x | P.AO *ᵥ x = P.bO ∧ ∀ i, 0 ≤ x i}

@[simp, grind =]
theorem mem_outerSet_iff {x : Fin n → ℝ} :
    x ∈ P.outerSet ↔ P.AO *ᵥ x = P.bO ∧ ∀ i, 0 ≤ x i := Iff.rfl

/-- Inner feasible set `Y(x) = {y ∈ ℝ^m | A_I x + B_I y = b_I, y ≥ 0}`. -/
def innerSet (x : Fin n → ℝ) : Set (Fin m → ℝ) :=
  {y | P.AI *ᵥ x + P.BI *ᵥ y = P.bI ∧ ∀ j, 0 ≤ y j}

@[simp, grind =]
theorem mem_innerSet_iff {x : Fin n → ℝ} {y : Fin m → ℝ} :
    y ∈ P.innerSet x ↔ P.AI *ᵥ x + P.BI *ᵥ y = P.bI ∧ ∀ j, 0 ≤ y j := Iff.rfl

/-- Convex-concave quadratic objective `f(x, y)`. -/
noncomputable def obj (x : Fin n → ℝ) (y : Fin m → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x ⬝ᵥ (P.Q11 *ᵥ x)) + x ⬝ᵥ (P.Q12 *ᵥ y) -
    (1 / 2 : ℝ) * (y ⬝ᵥ (P.Q22 *ᵥ y)) + P.cx ⬝ᵥ x + P.cy ⬝ᵥ y

theorem obj_def (x : Fin n → ℝ) (y : Fin m → ℝ) :
    P.obj x y = (1 / 2 : ℝ) * (x ⬝ᵥ (P.Q11 *ᵥ x)) + x ⬝ᵥ (P.Q12 *ᵥ y) -
      (1 / 2 : ℝ) * (y ⬝ᵥ (P.Q22 *ᵥ y)) + P.cx ⬝ᵥ x + P.cy ⬝ᵥ y := rfl

/-- Inner optimal solution set `S(x) = argmax_{y ∈ Y(x)} f(x, y)`. -/
def innerOptSet (x : Fin n → ℝ) : Set (Fin m → ℝ) :=
  {y | y ∈ P.innerSet x ∧ ∀ y' ∈ P.innerSet x, P.obj x y' ≤ P.obj x y}

@[simp, grind =]
theorem mem_innerOptSet_iff {x : Fin n → ℝ} {y : Fin m → ℝ} :
    y ∈ P.innerOptSet x ↔ y ∈ P.innerSet x ∧ ∀ y' ∈ P.innerSet x, P.obj x y' ≤ P.obj x y :=
  Iff.rfl

theorem mem_innerOptSet_iff_isMaxOn {x : Fin n → ℝ} {y : Fin m → ℝ} :
    y ∈ P.innerOptSet x ↔ y ∈ P.innerSet x ∧ IsMaxOn (P.obj x) (P.innerSet x) y :=
  Iff.rfl

/-- By blanket assumption `P.nonempty_S`, `S(x)` is nonempty for every `x ∈ X`. -/
theorem nonempty_innerOptSet {x : Fin n → ℝ} (hx : x ∈ P.outerSet) :
    (P.innerOptSet x).Nonempty :=
  P.nonempty_S x hx

/-- Inner maximal value function `φ(x) = sup_{y ∈ Y(x)} f(x, y)`. -/
noncomputable def optimalValue (x : Fin n → ℝ) : ℝ :=
  sSup (P.obj x '' P.innerSet x)

theorem optimalValue_eq_of_mem_innerOptSet {x : Fin n → ℝ} {y : Fin m → ℝ}
    (hy : y ∈ P.innerOptSet x) : P.optimalValue x = P.obj x y := by
  refine le_antisymm ?_ (le_csSup ?_ ⟨y, hy.1, rfl⟩)
  · exact csSup_le (Set.Nonempty.image _ ⟨y, hy.1⟩) (by rintro _ ⟨y', hy', rfl⟩; exact hy.2 y' hy')
  · exact ⟨P.obj x y, by rintro _ ⟨y', hy', rfl⟩; exact hy.2 y' hy'⟩

theorem obj_le_optimalValue {x : Fin n → ℝ} (hx : x ∈ P.outerSet) {y : Fin m → ℝ}
    (hy : y ∈ P.innerSet x) : P.obj x y ≤ P.optimalValue x := by
  obtain ⟨yStar, hyStar⟩ := P.nonempty_innerOptSet hx
  rw [P.optimalValue_eq_of_mem_innerOptSet hyStar]
  exact hyStar.2 y hy

/-- Continuity of `y ↦ P.obj x y`. -/
theorem continuous_obj_right (x : Fin n → ℝ) : Continuous (P.obj x) := by
  have h1 : Continuous fun y : Fin m → ℝ ↦ x ⬝ᵥ (P.Q12 *ᵥ y) :=
    continuous_finsetSum Finset.univ fun i _ ↦
      continuous_const.mul (continuous_mulVec_coord P.Q12 i)
  have h2 : Continuous fun y : Fin m → ℝ ↦ y ⬝ᵥ (P.Q22 *ᵥ y) :=
    continuous_finsetSum Finset.univ fun i _ ↦
      (continuous_apply i).mul (continuous_mulVec_coord P.Q22 i)
  have h3 : Continuous fun y : Fin m → ℝ ↦ P.cy ⬝ᵥ y :=
    continuous_finsetSum Finset.univ fun j _ ↦
      continuous_const.mul (continuous_apply j)
  exact (((continuous_const.fun_add h1).fun_sub (continuous_const.mul h2)).fun_add
    continuous_const).fun_add h3

/-- Continuity of `(x, y) ↦ P.obj x y` on `(Fin n → ℝ) × (Fin m → ℝ)`. -/
theorem continuous_obj : Continuous fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ P.obj p.1 p.2 := by
  have hx1 : Continuous fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ p.1 ⬝ᵥ (P.Q11 *ᵥ p.1) :=
    continuous_finsetSum Finset.univ fun i _ ↦
      (continuous_apply i |>.comp continuous_fst).mul
        ((continuous_mulVec_coord P.Q11 i).comp continuous_fst)
  have hxy : Continuous fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ p.1 ⬝ᵥ (P.Q12 *ᵥ p.2) :=
    continuous_finsetSum Finset.univ fun i _ ↦
      (continuous_apply i |>.comp continuous_fst).mul
        ((continuous_mulVec_coord P.Q12 i).comp continuous_snd)
  have hy2 : Continuous fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ p.2 ⬝ᵥ (P.Q22 *ᵥ p.2) :=
    continuous_finsetSum Finset.univ fun i _ ↦
      (continuous_apply i |>.comp continuous_snd).mul
        ((continuous_mulVec_coord P.Q22 i).comp continuous_snd)
  have hcx : Continuous fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ P.cx ⬝ᵥ p.1 :=
    continuous_finsetSum Finset.univ fun i _ ↦
      continuous_const.mul (continuous_apply i |>.comp continuous_fst)
  have hcy : Continuous fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ P.cy ⬝ᵥ p.2 :=
    continuous_finsetSum Finset.univ fun j _ ↦
      continuous_const.mul (continuous_apply j |>.comp continuous_snd)
  exact ((((continuous_const.mul hx1).fun_add hxy).fun_sub
    (continuous_const.mul hy2)).fun_add hcx).fun_add hcy

/-! ### 2. Optimality, Joint KKT System, and Stationarity -/

/-- Definition 1.1 (`def:localOptimalSolution`): local optimal solution of `(P)`. -/
def IsLocalOptimal (xBar : Fin n → ℝ) : Prop :=
  xBar ∈ P.outerSet ∧ IsLocalMinOn P.optimalValue P.outerSet xBar

/-- Global optimal solution of `(P)`. -/
def IsGlobalOptimal (xBar : Fin n → ℝ) : Prop :=
  xBar ∈ P.outerSet ∧ IsMinOn P.optimalValue P.outerSet xBar

theorem IsGlobalOptimal.isLocalOptimal {xBar : Fin n → ℝ} (h : P.IsGlobalOptimal xBar) :
    P.IsLocalOptimal xBar :=
  ⟨h.1, h.2.isLocalMinOn⟩

/-- Inner KKT system of `(P_I(x))` at `(y, λ_I, s_I)`. -/
def InnerKKT (x : Fin n → ℝ) (y : Fin m → ℝ) (lamI : Fin q → ℝ) (sI : Fin m → ℝ) : Prop :=
  y ∈ P.innerSet x ∧ (∀ j, 0 ≤ sI j) ∧ (∀ j, y j * sI j = 0) ∧
    -(P.Q22 *ᵥ y) + P.Q12ᵀ *ᵥ x + P.cy + P.BIᵀ *ᵥ lamI + sI = 0

theorem innerKKT_def (x : Fin n → ℝ) (y : Fin m → ℝ) (lamI : Fin q → ℝ) (sI : Fin m → ℝ) :
    P.InnerKKT x y lamI sI =
      (y ∈ P.innerSet x ∧ (∀ j, 0 ≤ sI j) ∧ (∀ j, y j * sI j = 0) ∧
        -(P.Q22 *ᵥ y) + P.Q12ᵀ *ᵥ x + P.cy + P.BIᵀ *ᵥ lamI + sI = 0) := rfl

theorem innerKKT_iff {x : Fin n → ℝ} {y : Fin m → ℝ} {lamI : Fin q → ℝ} {sI : Fin m → ℝ} :
    P.InnerKKT x y lamI sI ↔
      y ∈ P.innerSet x ∧ (∀ j, 0 ≤ sI j) ∧ (∀ j, y j * sI j = 0) ∧
        -(P.Q22 *ᵥ y) + P.Q12ᵀ *ᵥ x + P.cy + P.BIᵀ *ᵥ lamI + sI = 0 := Iff.rfl

/-- The set `KKT_I(x)` of inner KKT triples `(y, λ_I, s_I)` at `x`. -/
def kktISet (x : Fin n → ℝ) : Set ((Fin m → ℝ) × (Fin q → ℝ) × (Fin m → ℝ)) :=
  {t | P.InnerKKT x t.1 t.2.1 t.2.2}

@[simp, grind =]
theorem mem_kktISet_iff {x : Fin n → ℝ} {y : Fin m → ℝ} {lamI : Fin q → ℝ} {sI : Fin m → ℝ} :
    (y, lamI, sI) ∈ P.kktISet x ↔ P.InnerKKT x y lamI sI := Iff.rfl

/-- Outer KKT system at `(x, y, λ_O, s_O, λ_I)`. -/
def OuterKKT (x : Fin n → ℝ) (y : Fin m → ℝ) (lamO : Fin p → ℝ) (sO : Fin n → ℝ)
    (lamI : Fin q → ℝ) : Prop :=
  x ∈ P.outerSet ∧ (∀ i, 0 ≤ sO i) ∧ (∀ i, x i * sO i = 0) ∧
    P.Q11 *ᵥ x + P.Q12 *ᵥ y + P.cx + P.AIᵀ *ᵥ lamI + P.AOᵀ *ᵥ lamO - sO = 0

theorem outerKKT_def (x : Fin n → ℝ) (y : Fin m → ℝ) (lamO : Fin p → ℝ) (sO : Fin n → ℝ)
    (lamI : Fin q → ℝ) :
    P.OuterKKT x y lamO sO lamI =
      (x ∈ P.outerSet ∧ (∀ i, 0 ≤ sO i) ∧ (∀ i, x i * sO i = 0) ∧
        P.Q11 *ᵥ x + P.Q12 *ᵥ y + P.cx + P.AIᵀ *ᵥ lamI + P.AOᵀ *ᵥ lamO - sO = 0) := rfl

theorem outerKKT_iff {x : Fin n → ℝ} {y : Fin m → ℝ} {lamO : Fin p → ℝ} {sO : Fin n → ℝ}
    {lamI : Fin q → ℝ} :
    P.OuterKKT x y lamO sO lamI ↔
      x ∈ P.outerSet ∧ (∀ i, 0 ≤ sO i) ∧ (∀ i, x i * sO i = 0) ∧
        P.Q11 *ᵥ x + P.Q12 *ᵥ y + P.cx + P.AIᵀ *ᵥ lamI + P.AOᵀ *ᵥ lamO - sO = 0 := Iff.rfl

/-- Joint outer and inner KKT system `(1.7)–(1.8)`. -/
def JointKKT (x : Fin n → ℝ) (y : Fin m → ℝ) (lamO : Fin p → ℝ) (sO : Fin n → ℝ)
    (lamI : Fin q → ℝ) (sI : Fin m → ℝ) : Prop :=
  P.OuterKKT x y lamO sO lamI ∧ P.InnerKKT x y lamI sI

theorem jointKKT_def (x : Fin n → ℝ) (y : Fin m → ℝ) (lamO : Fin p → ℝ) (sO : Fin n → ℝ)
    (lamI : Fin q → ℝ) (sI : Fin m → ℝ) :
    P.JointKKT x y lamO sO lamI sI =
      (P.OuterKKT x y lamO sO lamI ∧ P.InnerKKT x y lamI sI) := rfl

theorem jointKKT_iff {x : Fin n → ℝ} {y : Fin m → ℝ} {lamO : Fin p → ℝ} {sO : Fin n → ℝ}
    {lamI : Fin q → ℝ} {sI : Fin m → ℝ} :
    P.JointKKT x y lamO sO lamI sI ↔
      P.OuterKKT x y lamO sO lamI ∧ P.InnerKKT x y lamI sI := Iff.rfl

/-- Stationarity of `x̄` witnessed by `ȳ ∈ S(x̄)` (Definition 1.2). -/
def IsStationaryWith (xBar : Fin n → ℝ) (yBar : Fin m → ℝ) : Prop :=
  yBar ∈ P.innerOptSet xBar ∧
    ∃ lamO sO lamI sI, P.JointKKT xBar yBar lamO sO lamI sI

theorem isStationaryWith_iff {xBar : Fin n → ℝ} {yBar : Fin m → ℝ} :
    P.IsStationaryWith xBar yBar ↔
      yBar ∈ P.innerOptSet xBar ∧ ∃ lamO sO lamI sI, P.JointKKT xBar yBar lamO sO lamI sI :=
  Iff.rfl

/-- Definition 1.2 (`Def:StationarityConcept`): `x̄ ∈ X` is stationary for `(P)`. -/
def IsStationary (xBar : Fin n → ℝ) : Prop :=
  ∃ yBar : Fin m → ℝ, P.IsStationaryWith xBar yBar

theorem isStationary_iff {xBar : Fin n → ℝ} :
    P.IsStationary xBar ↔ ∃ yBar : Fin m → ℝ, P.IsStationaryWith xBar yBar := Iff.rfl

/-! ### 3. Inner Problem QP Equivalence and Inner KKT Characterization -/

/-- Inequality matrix encoding `A_I x + B_I y = b_I` and `y ≥ 0` in `Optimization.qpFeasibleSet`. -/
private def innerIneqMat : Matrix (Fin q ⊕ Fin q ⊕ Fin m) (Fin m) ℝ :=
  Matrix.of fun k j ↦ match k with
    | Sum.inl i => P.BI i j
    | Sum.inr (Sum.inl i) => -P.BI i j
    | Sum.inr (Sum.inr l) => -(1 : Matrix (Fin m) (Fin m) ℝ) l j

/-- Inequality RHS encoding `A_I x + B_I y = b_I` and `y ≥ 0`. -/
private def innerIneqRhs (x : Fin n → ℝ) : (Fin q ⊕ Fin q ⊕ Fin m) → ℝ
  | Sum.inl i => P.bI i - (P.AI *ᵥ x) i
  | Sum.inr (Sum.inl i) => -(P.bI i - (P.AI *ᵥ x) i)
  | Sum.inr (Sum.inr _) => 0

private lemma innerIneqMat_mulVec (x : Fin n → ℝ) (y : Fin m → ℝ) :
    (∀ k, (P.innerIneqMat *ᵥ y) k ≤ P.innerIneqRhs x k) ↔ y ∈ P.innerSet x := by
  have hnegOne : ∀ j : Fin m, (P.innerIneqMat *ᵥ y) (Sum.inr (Sum.inr j)) = -y j := fun j ↦ by
    simp [innerIneqMat, mulVec, dotProduct, Matrix.one_apply]
  constructor
  · intro hk
    refine ⟨funext fun i ↦ ?_, fun j ↦ ?_⟩
    · have h1 := hk (Sum.inl i)
      have h2 := hk (Sum.inr (Sum.inl i))
      have hB1 : (P.innerIneqMat *ᵥ y) (Sum.inl i) = (P.BI *ᵥ y) i := rfl
      have hB2 : (P.innerIneqMat *ᵥ y) (Sum.inr (Sum.inl i)) = -(P.BI *ᵥ y) i := by
        simp [innerIneqMat, mulVec, dotProduct, Finset.sum_neg_distrib]
      rw [hB1] at h1; rw [hB2] at h2
      simp only [innerIneqRhs] at h1 h2
      simp only [Pi.add_apply]; linarith
    · have hj := hk (Sum.inr (Sum.inr j))
      rw [hnegOne j] at hj; simp only [innerIneqRhs] at hj; linarith
  · rintro ⟨hEq, hy⟩ (i | i | j)
    · have hB1 : (P.innerIneqMat *ᵥ y) (Sum.inl i) = (P.BI *ᵥ y) i := rfl
      have hEi := congr_fun hEq i
      simp only [Pi.add_apply] at hEi
      rw [hB1]; simp only [innerIneqRhs]; linarith
    · have hB2 : (P.innerIneqMat *ᵥ y) (Sum.inr (Sum.inl i)) = -(P.BI *ᵥ y) i := by
        simp [innerIneqMat, mulVec, dotProduct, Finset.sum_neg_distrib]
      have hEi := congr_fun hEq i
      simp only [Pi.add_apply] at hEi
      rw [hB2]; simp only [innerIneqRhs]; linarith
    · rw [hnegOne j]; simp only [innerIneqRhs]; linarith [hy j]

private lemma neg_obj_eq_qpObj_sub (x : Fin n → ℝ) (y : Fin m → ℝ) :
    -P.obj x y = Optimization.qpObj P.Q22 (-(P.Q12ᵀ *ᵥ x + P.cy)) y -
      ((1 / 2 : ℝ) * (x ⬝ᵥ (P.Q11 *ᵥ x)) + P.cx ⬝ᵥ x) := by
  rw [obj_def, Optimization.qpObj_def]
  have h12 : x ⬝ᵥ (P.Q12 *ᵥ y) = (P.Q12ᵀ *ᵥ x) ⬝ᵥ y := by
    rw [dotProduct_mulVec, ← mulVec_transpose]
  rw [h12, neg_dotProduct, add_dotProduct]
  ring

private lemma innerOptSet_iff_isQPPrimalOpt (x : Fin n → ℝ) (y : Fin m → ℝ) :
    y ∈ P.innerOptSet x ↔
      Optimization.IsQPPrimalOpt P.Q22 (-(P.Q12ᵀ *ᵥ x + P.cy)) P.innerIneqMat
        (P.innerIneqRhs x) y := by
  rw [mem_innerOptSet_iff, Optimization.isQPPrimalOpt_iff,
    Optimization.isQPFeasible_iff, P.innerIneqMat_mulVec x y]
  refine and_congr_right fun _ ↦ ⟨fun h y' hy' ↦ ?_, fun h y' hy' ↦ ?_⟩
  · have hfe : y' ∈ P.innerSet x := (P.innerIneqMat_mulVec x y').mp hy'
    have := h y' hfe
    linarith [P.neg_obj_eq_qpObj_sub x y, P.neg_obj_eq_qpObj_sub x y']
  · have hfe : Optimization.IsQPFeasible P.innerIneqMat (P.innerIneqRhs x) y' :=
      (P.innerIneqMat_mulVec x y').mpr hy'
    have := h y' hfe
    linarith [P.neg_obj_eq_qpObj_sub x y, P.neg_obj_eq_qpObj_sub x y']

private lemma innerIneqMat_transpose_mulVec (lam : (Fin q ⊕ Fin q ⊕ Fin m) → ℝ) (j : Fin m) :
    (P.innerIneqMatᵀ *ᵥ lam) j =
      (P.BIᵀ *ᵥ (fun i ↦ lam (Sum.inl i) - lam (Sum.inr (Sum.inl i)))) j -
        lam (Sum.inr (Sum.inr j)) := by
  simp only [mulVec, dotProduct, transpose_apply, Fintype.sum_sum_type, innerIneqMat, of_apply]
  have hs1 : ∑ i : Fin q, P.BI i j * lam (Sum.inl i) +
      ∑ i : Fin q, -P.BI i j * lam (Sum.inr (Sum.inl i)) =
      ∑ i : Fin q, P.BI i j * (lam (Sum.inl i) - lam (Sum.inr (Sum.inl i))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hs2 : ∑ l : Fin m, -(1 : Matrix (Fin m) (Fin m) ℝ) l j * lam (Sum.inr (Sum.inr l)) =
      -lam (Sum.inr (Sum.inr j)) := by
    simp [Matrix.one_apply]
  rw [← add_assoc, hs1, hs2]; ring

/-- Characterization of the inner optimal solution set `S(x)` via the inner KKT system
`KKT_I(x)` (Section 1, discussion after Definition 1.2). -/
theorem mem_innerOptSet_iff_exists_innerKKT {x : Fin n → ℝ} {y : Fin m → ℝ} :
    y ∈ P.innerOptSet x ↔ ∃ (lamI : Fin q → ℝ) (sI : Fin m → ℝ), P.InnerKKT x y lamI sI := by
  rw [P.innerOptSet_iff_isQPPrimalOpt x y,
    Optimization.isQPPrimalOpt_iff_exists_isQPKKT P.Q22_posSemidef]
  have hnegOne : ∀ j : Fin m, (P.innerIneqMat *ᵥ y) (Sum.inr (Sum.inr j)) = -y j := fun j ↦ by
    simp [innerIneqMat, mulVec, dotProduct, Matrix.one_apply]
  constructor
  · rintro ⟨lam, hkkt⟩
    rw [Optimization.isQPKKT_iff, Optimization.isQPFeasible_iff, P.innerIneqMat_mulVec] at hkkt
    rcases hkkt with ⟨hy, hnn, hcomp, hstat⟩
    refine ⟨fun i ↦ -(lam (Sum.inl i) - lam (Sum.inr (Sum.inl i))),
      fun j ↦ lam (Sum.inr (Sum.inr j)), hy, fun j ↦ hnn _, fun j ↦ ?_, ?_⟩
    · have hc := hcomp (Sum.inr (Sum.inr j))
      rw [hnegOne j] at hc
      simp only [innerIneqRhs, sub_zero, mul_neg, neg_eq_zero] at hc
      linarith
    · refine funext fun j ↦ ?_
      have hj := congr_fun hstat j
      simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hj ⊢
      rw [P.innerIneqMat_transpose_mulVec] at hj
      have hB : (P.BIᵀ *ᵥ fun i ↦ -(lam (Sum.inl i) - lam (Sum.inr (Sum.inl i)))) j =
          -(P.BIᵀ *ᵥ fun i ↦ lam (Sum.inl i) - lam (Sum.inr (Sum.inl i))) j := by
        change (P.BIᵀ *ᵥ (-fun i ↦ lam (Sum.inl i) - lam (Sum.inr (Sum.inl i)))) j = _
        rw [mulVec_neg, Pi.neg_apply]
      rw [hB]; linarith
  · rintro ⟨lamI, sI, hy, hsI, hcomp, hstat⟩
    let lam : (Fin q ⊕ Fin q ⊕ Fin m) → ℝ := fun k ↦ match k with
      | Sum.inl i => max (-lamI i) 0
      | Sum.inr (Sum.inl i) => max (lamI i) 0
      | Sum.inr (Sum.inr j) => sI j
    refine ⟨lam, ?_⟩
    rw [Optimization.isQPKKT_iff, Optimization.isQPFeasible_iff, P.innerIneqMat_mulVec]
    refine ⟨hy, ?_, ?_, ?_⟩
    · rintro (i | i | j)
      · exact le_max_right _ _
      · exact le_max_right _ _
      · exact hsI j
    · rintro (i | i | j)
      · have hB1 : (P.innerIneqMat *ᵥ y) (Sum.inl i) = (P.BI *ᵥ y) i := rfl
        have hEi := congr_fun hy.1 i
        simp only [Pi.add_apply] at hEi
        rw [hB1]; simp only [innerIneqRhs]
        have hz : (P.BI *ᵥ y) i - (P.bI i - (P.AI *ᵥ x) i) = 0 := by linarith
        rw [hz, mul_zero]
      · have hB2 : (P.innerIneqMat *ᵥ y) (Sum.inr (Sum.inl i)) = -(P.BI *ᵥ y) i := by
          simp [innerIneqMat, mulVec, dotProduct, Finset.sum_neg_distrib]
        have hEi := congr_fun hy.1 i
        simp only [Pi.add_apply] at hEi
        rw [hB2]; simp only [innerIneqRhs]
        have hz : -(P.BI *ᵥ y) i - -(P.bI i - (P.AI *ᵥ x) i) = 0 := by linarith
        rw [hz, mul_zero]
      · rw [hnegOne j]; simp only [innerIneqRhs, sub_zero, mul_neg, neg_eq_zero]
        dsimp [lam]; linarith [hcomp j]
    · refine funext fun j ↦ ?_
      have hj := congr_fun hstat j
      simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hj ⊢
      rw [P.innerIneqMat_transpose_mulVec]
      have hdiff : (fun i ↦ lam (Sum.inl i) - lam (Sum.inr (Sum.inl i))) = -lamI := by
        refine funext fun i ↦ ?_; dsimp [lam]
        rcases le_total (lamI i) 0 with h | h <;> simp [h]
      rw [hdiff, mulVec_neg, Pi.neg_apply]
      dsimp [lam]; linarith

/-- By `nonempty_S` and inner KKT equivalence, `KKT_I(x)` is nonempty for every `x ∈ X`. -/
theorem nonempty_kktISet {x : Fin n → ℝ} (hx : x ∈ P.outerSet) :
    (P.kktISet x).Nonempty := by
  obtain ⟨y, hy⟩ := P.nonempty_innerOptSet hx
  obtain ⟨lamI, sI, hkkt⟩ := (P.mem_innerOptSet_iff_exists_innerKKT).mp hy
  exact ⟨(y, lamI, sI), hkkt⟩

/-- Every inner KKT point at `x` solves the inner maximization problem `(P_I(x))`. -/
theorem mem_innerOptSet_of_innerKKT {x : Fin n → ℝ} {y : Fin m → ℝ} {lamI : Fin q → ℝ}
    {sI : Fin m → ℝ} (hkkt : P.InnerKKT x y lamI sI) : y ∈ P.innerOptSet x :=
  P.mem_innerOptSet_iff_exists_innerKKT.mpr ⟨lamI, sI, hkkt⟩

/-! ### 4. Joint Block Matrices `(2.24)` and Hat Notation `(3.6)` -/

/-- Joint symmetric Hessian `Q = [[Q11, Q12], [Q12ᵀ, -Q22]]`. -/
def jointQ : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromBlocks P.Q11 P.Q12 P.Q12ᵀ (-P.Q22)

theorem jointQ_def : P.jointQ = Matrix.fromBlocks P.Q11 P.Q12 P.Q12ᵀ (-P.Q22) := rfl

theorem jointQ_isSymm : P.jointQ.IsSymm := by
  ext (i | j) (i' | j')
  · exact congr_fun (congr_fun P.Q11_isSymm.eq i) i'
  · rfl
  · rfl
  · simp only [jointQ, transpose_apply, fromBlocks_apply₂₂, Matrix.neg_apply]
    exact congrArg Neg.neg (congr_fun (congr_fun P.Q22_isSymm.eq j) j')

/-- Joint linear objective vector `c = (cx, cy)`. -/
def jointC : (Fin n ⊕ Fin m) → ℝ := Sum.elim P.cx P.cy

theorem jointC_def : P.jointC = Sum.elim P.cx P.cy := rfl

/-- Joint equality constraint matrix `A = [[AO, 0], [AI, BI]]`. -/
def jointA : Matrix (Fin p ⊕ Fin q) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromBlocks P.AO 0 P.AI P.BI

theorem jointA_def : P.jointA = Matrix.fromBlocks P.AO 0 P.AI P.BI := rfl

/-- Joint equality RHS `b = (bO, bI)`. -/
def jointB : (Fin p ⊕ Fin q) → ℝ := Sum.elim P.bO P.bI

theorem jointB_def : P.jointB = Sum.elim P.bO P.bI := rfl

/-- Combined feasible set `Ω = {z = (x, y) | A z = b, z ≥ 0}`. -/
def jointSet : Set ((Fin n ⊕ Fin m) → ℝ) :=
  {z | P.jointA *ᵥ z = P.jointB ∧ ∀ k, 0 ≤ z k}

@[simp, grind =]
theorem mem_jointSet_iff {z : (Fin n ⊕ Fin m) → ℝ} :
    z ∈ P.jointSet ↔ P.jointA *ᵥ z = P.jointB ∧ ∀ k, 0 ≤ z k := Iff.rfl

theorem mem_jointSet_iff_outer_inner {x : Fin n → ℝ} {y : Fin m → ℝ} :
    Sum.elim x y ∈ P.jointSet ↔ x ∈ P.outerSet ∧ y ∈ P.innerSet x := by
  simp only [jointSet, mem_ofPred_eq, mem_outerSet_iff, mem_innerSet_iff, jointA, jointB,
    Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero]
  have hcompL : (Sum.elim x y) ∘ Sum.inl = x := funext fun _ ↦ rfl
  have hcompR : (Sum.elim x y) ∘ Sum.inr = y := funext fun _ ↦ rfl
  rw [hcompL, hcompR]
  constructor
  · rintro ⟨hEq, hnn⟩
    have hO : P.AO *ᵥ x = P.bO := funext fun i ↦ congr_fun hEq (Sum.inl i)
    have hI : P.AI *ᵥ x + P.BI *ᵥ y = P.bI := funext fun j ↦ congr_fun hEq (Sum.inr j)
    exact ⟨⟨hO, fun i ↦ hnn (Sum.inl i)⟩, ⟨hI, fun j ↦ hnn (Sum.inr j)⟩⟩
  · rintro ⟨⟨hO, hx⟩, ⟨hI, hy⟩⟩
    refine ⟨funext fun k ↦ ?_, fun k ↦ ?_⟩
    · rcases k with i | j <;> [exact congr_fun hO i; exact congr_fun hI j]
    · rcases k with i | j <;> [exact hx i; exact hy j]

private lemma dotProduct_elim {α β : Type*} [Fintype α] [Fintype β]
    (u₁ u₂ : α → ℝ) (v₁ v₂ : β → ℝ) :
    Sum.elim u₁ v₁ ⬝ᵥ Sum.elim u₂ v₂ = u₁ ⬝ᵥ u₂ + v₁ ⬝ᵥ v₂ := by
  simp [dotProduct, Fintype.sum_sum_type]

theorem obj_eq_joint {x : Fin n → ℝ} {y : Fin m → ℝ} :
    P.obj x y = (1 / 2 : ℝ) * (Sum.elim x y ⬝ᵥ (P.jointQ *ᵥ Sum.elim x y)) +
      P.jointC ⬝ᵥ Sum.elim x y := by
  have h12 : y ⬝ᵥ (P.Q12ᵀ *ᵥ x) = x ⬝ᵥ (P.Q12 *ᵥ y) := by
    rw [dotProduct_comm, mulVec_transpose, ← dotProduct_mulVec]
  have hcompL : (Sum.elim x y) ∘ Sum.inl = x := funext fun _ ↦ rfl
  have hcompR : (Sum.elim x y) ∘ Sum.inr = y := funext fun _ ↦ rfl
  rw [obj_def, jointQ, jointC, Matrix.fromBlocks_mulVec, hcompL, hcompR,
    dotProduct_elim, dotProduct_elim, dotProduct_add, dotProduct_add,
    Matrix.neg_mulVec, dotProduct_neg, h12]
  ring

/-- Sign-flipped matrix `Q̂ = [[Q11, Q12], [-Q12ᵀ, Q22]]`. -/
def hatQ : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromBlocks P.Q11 P.Q12 (-P.Q12ᵀ) P.Q22

theorem hatQ_def : P.hatQ = Matrix.fromBlocks P.Q11 P.Q12 (-P.Q12ᵀ) P.Q22 := rfl

/-- Sign-flipped vector `ĉ = (cx, -cy)`. -/
def hatC : (Fin n ⊕ Fin m) → ℝ := Sum.elim P.cx (-P.cy)

theorem hatC_def : P.hatC = Sum.elim P.cx (-P.cy) := rfl

/-- Sign-flipped transpose constraint matrix `Âᵀ = [[AOᵀ, AIᵀ], [0, -BIᵀ]]`. -/
def hatAT : Matrix (Fin n ⊕ Fin m) (Fin p ⊕ Fin q) ℝ :=
  Matrix.fromBlocks P.AOᵀ P.AIᵀ 0 (-P.BIᵀ)

theorem hatAT_def : P.hatAT = Matrix.fromBlocks P.AOᵀ P.AIᵀ 0 (-P.BIᵀ) := rfl

/-- Diagonal sign reflection matrix `diag(1_n, -1_m)`. -/
def signBlock (n m : ℕ) : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromBlocks 1 0 0 (-1)

theorem signBlock_def (n m : ℕ) : signBlock n m = Matrix.fromBlocks 1 0 0 (-1) := rfl

theorem signBlock_mul_jointQ : signBlock n m * P.jointQ = P.hatQ := by
  rw [signBlock, jointQ, hatQ, Matrix.fromBlocks_multiply]
  simp

theorem signBlock_mulVec_jointC : signBlock n m *ᵥ P.jointC = P.hatC := by
  refine funext fun k ↦ ?_
  rw [signBlock, jointC, hatC, Matrix.fromBlocks_mulVec]
  rcases k with i | j <;> simp [Matrix.neg_mulVec]

theorem signBlock_mul_jointAT : signBlock n m * P.jointAᵀ = P.hatAT := by
  rw [signBlock, jointA, hatAT, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  simp

end Basic

/-! ### 5. Running Example (Example 1.3) -/

section RunningExample

theorem runningExample_Q11_posSemidef : (!![(1 : ℝ), 0; 0, 0]).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose]
  · simp only [star_trivial, Fin.isValue, mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (x 0)]

theorem runningExample_Q22_posSemidef :
    (!![(4 / 3 : ℝ), 0, 0; 0, 0, 0; 0, 0, 0]).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun y ↦ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose]
  · simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    nlinarith [sq_nonneg (y 0)]

theorem runningExample_nonempty_S (delta : ℝ) (x : Fin 2 → ℝ)
    (hx : (!![(1 : ℝ), 1] *ᵥ x = (fun _ ↦ 4)) ∧ ∀ i, 0 ≤ x i) :
    ∃ y : Fin 3 → ℝ,
      ((!![(1 : ℝ), 0; -1, 0] *ᵥ x + !![-1, 1, 0; 1, 0, 1] *ᵥ y = ![0, 1]) ∧ ∀ j, 0 ≤ y j) ∧
      ∀ y' : Fin 3 → ℝ,
        ((!![(1 : ℝ), 0; -1, 0] *ᵥ x + !![-1, 1, 0; 1, 0, 1] *ᵥ y' = ![0, 1]) ∧
          ∀ j, 0 ≤ y' j) →
          (1 / 2 : ℝ) * (x ⬝ᵥ (!![1, 0; 0, 0] *ᵥ x)) + x ⬝ᵥ ((0 : Matrix (Fin 2) (Fin 3) ℝ) *ᵥ y') -
              (1 / 2 : ℝ) * (y' ⬝ᵥ (!![4 / 3, 0, 0; 0, 0, 0; 0, 0, 0] *ᵥ y')) +
              ![(-delta : ℝ), 0] ⬝ᵥ x + ![(8 / 3 : ℝ), 0, 0] ⬝ᵥ y' ≤
            (1 / 2 : ℝ) * (x ⬝ᵥ (!![1, 0; 0, 0] *ᵥ x)) +
              x ⬝ᵥ ((0 : Matrix (Fin 2) (Fin 3) ℝ) *ᵥ y) -
              (1 / 2 : ℝ) * (y ⬝ᵥ (!![4 / 3, 0, 0; 0, 0, 0; 0, 0, 0] *ᵥ y)) +
              ![(-delta : ℝ), 0] ⬝ᵥ x + ![(8 / 3 : ℝ), 0, 0] ⬝ᵥ y := by
  have hxEq : x 0 + x 1 = 4 := by
    have h := congr_fun hx.1 0
    simpa [mulVec, dotProduct, Fin.sum_univ_two] using h
  have hx0 : 0 ≤ x 0 := hx.2 0
  have hx1 : 0 ≤ x 1 := hx.2 1
  have hY_cond : ∀ y : Fin 3 → ℝ,
      ((!![(1 : ℝ), 0; -1, 0] *ᵥ x + !![-1, 1, 0; 1, 0, 1] *ᵥ y = ![0, 1]) ∧ ∀ j, 0 ≤ y j) →
      x 0 ≤ y 0 ∧ y 0 ≤ x 0 + 1 := by
    intro y hy
    have h0 := congr_fun hy.1 0
    have h1 := congr_fun hy.1 1
    simp only [Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1
    constructor <;> linarith [hy.2 1, hy.2 2]
  have hobj_eq : ∀ y : Fin 3 → ℝ,
      (1 / 2 : ℝ) * (x ⬝ᵥ (!![1, 0; 0, 0] *ᵥ x)) +
        x ⬝ᵥ ((0 : Matrix (Fin 2) (Fin 3) ℝ) *ᵥ y) -
        (1 / 2 : ℝ) * (y ⬝ᵥ (!![4 / 3, 0, 0; 0, 0, 0; 0, 0, 0] *ᵥ y)) +
        ![(-delta : ℝ), 0] ⬝ᵥ x + ![(8 / 3 : ℝ), 0, 0] ⬝ᵥ y =
      (1 / 2 : ℝ) * (x 0) ^ 2 - delta * x 0 + 8 / 3 - (2 / 3 : ℝ) * (y 0 - 2) ^ 2 := by
    intro y
    rw [Matrix.zero_mulVec, dotProduct_zero, add_zero]
    simp only [dotProduct, mulVec, Fin.sum_univ_two, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  by_cases hx2 : 2 ≤ x 0
  · refine ⟨![x 0, 0, 1], ⟨funext fun i ↦ ?_, fun j ↦ ?_⟩, fun y' hy' ↦ ?_⟩
    · fin_cases i <;>
        simp only [Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three,
          Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val] <;>
        ring
    · fin_cases j <;> simp [hx0]
    · obtain ⟨hy0, _⟩ := hY_cond y' hy'
      rw [hobj_eq, hobj_eq]
      have hsq : (x 0 - 2) ^ 2 ≤ (y' 0 - 2) ^ 2 := by nlinarith
      simp only [Matrix.cons_val_zero]
      linarith
  · push Not at hx2
    by_cases hx1le : x 0 + 1 ≤ 2
    · refine ⟨![x 0 + 1, 1, 0], ⟨funext fun i ↦ ?_, fun j ↦ ?_⟩, fun y' hy' ↦ ?_⟩
      · fin_cases i <;>
          simp only [Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three,
            Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val] <;>
          ring
      · fin_cases j <;> simp; linarith
      · obtain ⟨_, hy1⟩ := hY_cond y' hy'
        rw [hobj_eq, hobj_eq]
        have hsq : (x 0 + 1 - 2) ^ 2 ≤ (y' 0 - 2) ^ 2 := by nlinarith
        simp only [Matrix.cons_val_zero]
        linarith
    · push Not at hx1le
      refine ⟨![2, 2 - x 0, x 0 - 1], ⟨funext fun i ↦ ?_, fun j ↦ ?_⟩, fun y' hy' ↦ ?_⟩
      · fin_cases i <;>
          simp only [Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three,
            Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val] <;>
          ring
      · fin_cases j <;> simp <;> linarith
      · rw [hobj_eq, hobj_eq]
        simp only [Matrix.cons_val_zero]
        nlinarith [sq_nonneg (y' 0 - 2)]

/-- Concrete running example (Example 1.3, `ex:running`) parametrized by `delta > 4 / 3`. -/
noncomputable def runningExample (delta : ℝ) : QuadraticMinMaxProblem 2 3 1 2 where
  Q11 := !![1, 0; 0, 0]
  Q22 := !![4 / 3, 0, 0; 0, 0, 0; 0, 0, 0]
  Q12 := 0
  cx := ![(-delta), 0]
  cy := ![8 / 3, 0, 0]
  AO := !![1, 1]
  bO := fun _ ↦ 4
  AI := !![1, 0; -1, 0]
  BI := !![-1, 1, 0; 1, 0, 1]
  bI := ![0, 1]
  Q11_posSemidef := runningExample_Q11_posSemidef
  Q22_posSemidef := runningExample_Q22_posSemidef
  p_lt_n := by decide
  q_lt_m := by decide
  nonempty_S := runningExample_nonempty_S delta

/-- In Example 1.3 (`delta > 4 / 3`), `x̄ = (4, 0)` is stationary with `ȳ = (4, 0, 1)`,
`λ̄_O = delta - 4 / 3`, `s̄_O = (0, delta - 4 / 3)`, `λ̄_I = (-8 / 3, 0)`, and
`s̄_I = (0, 8 / 3, 0)`. -/
theorem runningExample_stationary {delta : ℝ} (hdelta : 4 / 3 < delta) :
    (runningExample delta).IsStationaryWith ![4, 0] ![4, 0, 1] := by
  let P := runningExample delta
  have hInn : P.InnerKKT ![4, 0] ![4, 0, 1] ![-8 / 3, 0] ![0, 8 / 3, 0] := by
    refine ⟨⟨funext fun i ↦ ?_, fun j ↦ ?_⟩, fun j ↦ ?_, fun j ↦ ?_, funext fun j ↦ ?_⟩
    · fin_cases i <;>
        simp only [P, runningExample, Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_two,
          Fin.sum_univ_three, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val] <;>
        norm_num
    · fin_cases j <;> norm_num
    · fin_cases j <;> norm_num
    · fin_cases j <;> norm_num
    · fin_cases j <;>
        simp only [P, runningExample, Pi.add_apply, Pi.neg_apply, Pi.zero_apply,
          Matrix.transpose_apply, Matrix.zero_apply, mulVec, dotProduct, Fin.sum_univ_two,
          Fin.sum_univ_three, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val] <;>
        norm_num
  have hOut : P.OuterKKT ![4, 0] ![4, 0, 1] ![delta - 4 / 3] ![0, delta - 4 / 3] ![-8 / 3, 0] := by
    refine ⟨⟨funext fun i ↦ ?_, fun i ↦ ?_⟩, fun i ↦ ?_, fun i ↦ ?_, funext fun i ↦ ?_⟩
    · fin_cases i
      simp only [P, runningExample, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    · fin_cases i <;> norm_num
    · fin_cases i <;> simp; linarith
    · fin_cases i <;> norm_num
    · fin_cases i <;>
        simp only [P, runningExample, Pi.add_apply, Pi.sub_apply, Matrix.transpose_apply,
          Matrix.zero_apply, Pi.zero_apply, mulVec, dotProduct, Fin.sum_univ_one,
          Fin.sum_univ_two, Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, Fin.isValue,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        ring
  exact ⟨P.mem_innerOptSet_of_innerKKT hInn,
    ⟨![delta - 4 / 3], ![0, delta - 4 / 3], ![-8 / 3, 0], ![0, 8 / 3, 0], hOut, hInn⟩⟩

end RunningExample

end QuadraticMinMaxProblem

end Papers.arxiv_2608_17830
