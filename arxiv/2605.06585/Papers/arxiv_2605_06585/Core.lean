module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinit Ranjan, Jisun Park, Bartolomeo
   Stellato, "Learning Distributionally Robust First-Order Methods for Convex Optimization",
   arXiv:2605.06585 (v2), https://arxiv.org/abs/2605.06585. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SemidefiniteCone
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import PaperLib.Optimization.WassersteinDRO.Duality
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Core Definitions for Distributionally-Robust Learning to Optimize

This module formalizes the foundational objects and definitions from Sections 2 and 3 of Ranjan,
Park, and Stellato (*Learning Distributionally Robust First-Order Methods for Convex Optimization*,
`arXiv:2605.06585v2`):

1. **Lifted Gram–value space**: `LiftedSpace K`, the $L^2$ Hilbert product
   $\mathbb{S}^{K+2} \oplus_2 \mathbb{R}^{K+1}$ equipped with the Frobenius–Euclidean inner
   product and norm.
2. **Problem instances and first-order algorithms**: `ProblemInstance d` for proper convex
   lower-semicontinuous objectives $f : \mathbb{R}^d \to \mathbb{R} \cup \{\infty\}$ with initial
   point $x^0$ and minimizer $x^\star$, and `IsFirstOrderAlg` encoding the subgradient span
   condition (together with the proximal-step span lemma `proximalOp_sub_mem_span_subdifferential`).
3. **Gram and function-value lifting**: `stackCols`, `gramMatrix`, `gramMatrix_mem_psdCone`,
   `funcValVec`, and `liftedRep`.
4. **PEP conic program and feasible set**: `PepProgram K M`, `PepProgram.cObj`,
   `PepProgram.cInit`, `PepProgram.cLmi`, `pepObj`, `PepProgram.obj`, `lmiOp`,
   `lmiOp_adjoint_apply`, `PepProgram.lmi`, and `PepProgram.xiSet` (with closedness, convexity,
   and measurability).
5. **Empirical measure, Wasserstein ambiguity set, and risks**: `liftedEmpMeasure`, `droBall`,
   `trueRisk`, `empRisk`, `droRisk`, radius/support monotonicity, closed-support equivalence, and
   zero-radius empirical collapse.

## Main declarations

- `LiftedSpace`, `liftedSpace_ext`, `liftedSpace_inner_eq`,
  `liftedSpace_inner_eq_trace_dotProduct`, `liftedSpace_norm_sq_eq`, `liftedSpace_norm_eq_sqrt`.
- `ProblemInstance`, `ProblemInstance.ext`, `ProblemInstance.fStar`,
  `ProblemInstance.coe_fStar`, `IsFirstOrderAlg`, `isFirstOrderAlg_iff_exists_add`,
  `IsFirstOrderAlgOn`, `isFirstOrderAlgOn_def`, `isFirstOrderAlgOn_iff`,
  `isFirstOrderAlgOn_univ_iff`, `proximalOp_sub_mem_span_subdifferential`.
- `stackCols`, `gramMatrix`, `gramMatrix_mem_psdCone`, `funcValVec`, `liftedRep`.
- `PepProgram`, `PepProgram.ext`, `PepProgram.cObj`, `PepProgram.cInit`, `PepProgram.cLmi`,
  `pepObj`, `PepProgram.obj`, `lipschitzWith_pepObj`, `lmiOp`, `lmiOp_adjoint_apply`,
  `PepProgram.lmi`, `PepProgram.xiSet`, `PepProgram.isClosed_xiSet`, `PepProgram.convex_xiSet`,
  `PepProgram.measurableSet_xiSet`.
- `liftedEmpMeasure`, `droBall`, `droBall_mono_radius`, `droBall_mono_support`,
  `self_mem_droBall`, `mem_droBall_iff_support_subset`, `trueRisk`, `empRisk`,
  `empRisk_eq_integral_uniformProbMeasure`, `droRisk`, `droRisk_mono_radius`, `droRisk_zero_eq`.

## Source correspondence

Formalizes Section 2 (`\label{sec:problem_setup}`, Assumption 1) and Section 3
(`sec:perf_guarantee`) of `arXiv:2605.06585v2` under standard Lean axioms.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_06585

open Filter MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace Matrix

/-! ### 1. Lifted Gram–value space -/

section LiftedSpace

noncomputable instance instMeasurableSpaceSymmFrobenius {n : Type*} [Fintype n] :
    MeasurableSpace (Matrix.SymmFrobenius n) :=
  borel (Matrix.SymmFrobenius n)

instance instBorelSpaceSymmFrobenius {n : Type*} [Fintype n] :
    BorelSpace (Matrix.SymmFrobenius n) :=
  ⟨rfl⟩

/-- The lifted Hilbert space $\mathbb{S}^{K+2} \oplus_2 \mathbb{R}^{K+1}$ of symmetric
`(K + 2) × (K + 2)` Gram matrices and `(K + 1)`-dimensional function-value vectors, equipped with
the Frobenius–Euclidean `L²` inner product and norm `‖(G, F)‖ = √(‖G‖_F² + ‖F‖²)`. -/
abbrev LiftedSpace (K : ℕ) :=
  WithLp 2 (Matrix.SymmFrobenius (Fin (K + 2)) × EuclideanSpace ℝ (Fin (K + 1)))

/-- Extensionality for `LiftedSpace K`: two pairs agree iff their matrix and vector components
agree. -/
@[ext]
theorem liftedSpace_ext {K : ℕ} {ξ₁ ξ₂ : LiftedSpace K}
    (hfst : ξ₁.fst = ξ₂.fst) (hsnd : ξ₁.snd = ξ₂.snd) : ξ₁ = ξ₂ :=
  (WithLp.equiv 2 _).injective (Prod.ext hfst hsnd)

/-- Inner product on `LiftedSpace K` splits as the sum of the Frobenius and Euclidean inner
products. -/
theorem liftedSpace_inner_eq {K : ℕ} (ξ₁ ξ₂ : LiftedSpace K) :
    inner ℝ ξ₁ ξ₂ = inner ℝ ξ₁.fst ξ₂.fst + inner ℝ ξ₁.snd ξ₂.snd :=
  WithLp.prod_inner_apply ξ₁ ξ₂

/-- Inner product on `LiftedSpace K` in matrix trace and Euclidean dot-product form. -/
theorem liftedSpace_inner_eq_trace_dotProduct {K : ℕ} (ξ₁ ξ₂ : LiftedSpace K) :
    inner ℝ ξ₁ ξ₂ =
      (ξ₁.fst.toMatrix * ξ₂.fst.toMatrix).trace + ξ₁.snd.ofLp ⬝ᵥ ξ₂.snd.ofLp := by
  rw [liftedSpace_inner_eq, Matrix.SymmFrobenius.inner_eq_trace_mul, PiLp.inner_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

/-- Squared norm on `LiftedSpace K`: `‖ξ‖² = ‖ξ.fst‖² + ‖ξ.snd‖²`. -/
theorem liftedSpace_norm_sq_eq {K : ℕ} (ξ : LiftedSpace K) :
    ‖ξ‖ ^ 2 = ‖ξ.fst‖ ^ 2 + ‖ξ.snd‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 ξ

/-- Norm on `LiftedSpace K`: `‖ξ‖ = √(‖ξ.fst‖² + ‖ξ.snd‖²)`. -/
theorem liftedSpace_norm_eq_sqrt {K : ℕ} (ξ : LiftedSpace K) :
    ‖ξ‖ = √(‖ξ.fst‖ ^ 2 + ‖ξ.snd‖ ^ 2) := by
  rw [← liftedSpace_norm_sq_eq, Real.sqrt_sq (norm_nonneg ξ)]

end LiftedSpace

/-! ### 2. Problem instances and first-order algorithms -/

section ProblemSetup

/-- A convex optimization problem instance `z = (f, x⁰)` on `ℝᵈ` with a proper, convex,
lower-semicontinuous objective `obj : ℝᵈ → ℝ ∪ {∞}`, initial point `x0`, and global minimizer
`xStar`. -/
structure ProblemInstance (d : ℕ) where
  /-- Objective function $f : \mathbb{R}^d \to \mathbb{R} \cup \{\infty\}$. -/
  obj : EuclideanSpace ℝ (Fin d) → EReal
  /-- Initial iterate $x^0 \in \mathbb{R}^d$. -/
  x0 : EuclideanSpace ℝ (Fin d)
  /-- Global minimizer $x^\star \in \mathbb{R}^d$. -/
  xStar : EuclideanSpace ℝ (Fin d)
  /-- Properness of `obj`: never `⊥` and finite at some point. -/
  isProper : VariationalAnalysis.IsProperPotential obj
  /-- Convexity of the real epigraph of `obj`. -/
  convexEpi : Convex ℝ {q : EuclideanSpace ℝ (Fin d) × ℝ | obj q.1 ≤ q.2}
  /-- Lower semicontinuity of `obj`. -/
  lsc : LowerSemicontinuous obj
  /-- Global optimality of `xStar`. -/
  isMin : IsMinOn obj Set.univ xStar

namespace ProblemInstance

/-- Extensionality for `ProblemInstance d` (ignoring proof fields). -/
@[ext]
theorem ext {d : ℕ} {z₁ z₂ : ProblemInstance d}
    (hobj : z₁.obj = z₂.obj) (hx0 : z₁.x0 = z₂.x0) (hxStar : z₁.xStar = z₂.xStar) :
    z₁ = z₂ := by
  cases z₁
  cases z₂
  simp only [mk.injEq] at hobj hx0 hxStar ⊢
  exact ⟨hobj, hx0, hxStar⟩

/-- Optimal real value `f⋆ = f(x⋆)` of a problem instance `z`. -/
noncomputable def fStar {d : ℕ} (z : ProblemInstance d) : ℝ :=
  (z.obj z.xStar).toReal

/-- Definitional unfolding of `ProblemInstance.fStar`. -/
lemma fStar_def {d : ℕ} (z : ProblemInstance d) : z.fStar = (z.obj z.xStar).toReal := rfl

/-- The objective value at `xStar` is not `⊥`. -/
theorem obj_xStar_ne_bot {d : ℕ} (z : ProblemInstance d) : z.obj z.xStar ≠ ⊥ :=
  z.isProper.ne_bot z.xStar

/-- The objective value at `xStar` is not `⊤`. -/
theorem obj_xStar_ne_top {d : ℕ} (z : ProblemInstance d) : z.obj z.xStar ≠ ⊤ := by
  obtain ⟨x₀, hx₀⟩ := z.isProper.exists_ne_top
  exact ne_top_of_le_ne_top hx₀ (isMinOn_univ_iff.mp z.isMin x₀)

/-- Casting `z.fStar` to `EReal` recovers `z.obj z.xStar`. -/
@[simp, grind =]
theorem coe_fStar {d : ℕ} (z : ProblemInstance d) : (z.fStar : EReal) = z.obj z.xStar :=
  EReal.coe_toReal z.obj_xStar_ne_top z.obj_xStar_ne_bot

/-- `z.fStar` lower-bounds `z.obj x` at every point `x`. -/
theorem fStar_le {d : ℕ} (z : ProblemInstance d) (x : EuclideanSpace ℝ (Fin d)) :
    (z.fStar : EReal) ≤ z.obj x := by
  rw [z.coe_fStar]
  exact isMinOn_univ_iff.mp z.isMin x

/-- Real-valued lower bound `z.fStar ≤ (z.obj x).toReal` whenever `z.obj x ≠ ⊤`. -/
theorem fStar_le_toReal {d : ℕ} (z : ProblemInstance d) {x : EuclideanSpace ℝ (Fin d)}
    (hx : z.obj x ≠ ⊤) :
    z.fStar ≤ (z.obj x).toReal := by
  have hle := z.fStar_le x
  rw [← EReal.coe_toReal hx (z.isProper.ne_bot x), EReal.coe_le_coe_iff] at hle
  exact hle

end ProblemInstance

/-- A parameterized algorithm `alg : Θ → ProblemInstance d → ℕ → ℝᵈ` is a *first-order
algorithm* if for every `θ` and `z`, there exist subgradients `g i ∈ ∂z.obj(alg θ z i)` such that
`alg θ z k - z.x0 ∈ span {g 0, ..., g k}` for every iteration `k`. -/
def IsFirstOrderAlg {Θ : Type*} {d : ℕ}
    (alg : Θ → ProblemInstance d → ℕ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ θ z, ∃ g : ℕ → EuclideanSpace ℝ (Fin d),
    (∀ i, g i ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) z.obj (alg θ z i)) ∧
      (∀ k, alg θ z k - z.x0 ∈ Submodule.span ℝ (Set.image g {i | i ≤ k}))

/-- Definitional unfolding of `IsFirstOrderAlg`. -/
theorem isFirstOrderAlg_def {Θ : Type*} {d : ℕ}
    (alg : Θ → ProblemInstance d → ℕ → EuclideanSpace ℝ (Fin d)) :
    IsFirstOrderAlg alg =
      ∀ θ z, ∃ g : ℕ → EuclideanSpace ℝ (Fin d),
        (∀ i, g i ∈
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) z.obj (alg θ z i)) ∧
          (∀ k, alg θ z k - z.x0 ∈ Submodule.span ℝ (Set.image g {i | i ≤ k})) :=
  rfl

/-- Characterization of `IsFirstOrderAlg`. -/
@[simp, grind =]
theorem isFirstOrderAlg_iff {Θ : Type*} {d : ℕ}
    {alg : Θ → ProblemInstance d → ℕ → EuclideanSpace ℝ (Fin d)} :
    IsFirstOrderAlg alg ↔
      ∀ θ z, ∃ g : ℕ → EuclideanSpace ℝ (Fin d),
        (∀ i, g i ∈
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) z.obj (alg θ z i)) ∧
          (∀ k, alg θ z k - z.x0 ∈ Submodule.span ℝ (Set.image g {i | i ≤ k})) :=
  Iff.rfl

/-- Additive characterization of `IsFirstOrderAlg`: `alg θ z k = z.x0 + v` for some `v` in the
span of `{g 0, ..., g k}`. -/
theorem isFirstOrderAlg_iff_exists_add {Θ : Type*} {d : ℕ}
    {alg : Θ → ProblemInstance d → ℕ → EuclideanSpace ℝ (Fin d)} :
    IsFirstOrderAlg alg ↔
      ∀ θ z, ∃ g : ℕ → EuclideanSpace ℝ (Fin d),
        (∀ i, g i ∈
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) z.obj (alg θ z i)) ∧
          (∀ k, ∃ v ∈ Submodule.span ℝ (Set.image g {i | i ≤ k}), alg θ z k = z.x0 + v) := by
  refine forall₂_congr fun θ z ↦ exists_congr fun g ↦ and_congr_right fun _ ↦ ?_
  refine forall_congr' fun k ↦ ⟨fun h ↦ ⟨alg θ z k - z.x0, h, by abel⟩, ?_⟩
  rintro ⟨v, hv, heq⟩
  simpa [heq] using hv

/-- A parameterized algorithm `alg : Θ → ProblemInstance d → ℕ → ℝᵈ` is a *first-order
algorithm on a problem class `Z`* (Assumption 1 restricted to `Z`) if for every `θ` and `z ∈ Z`,
there exist subgradients `g i ∈ ∂z.obj(alg θ z i)` such that
`alg θ z k - z.x0 ∈ span {g 0, ..., g k}` for every iteration `k`. -/
def IsFirstOrderAlgOn {Θ : Type*} {d : ℕ} (Z : Set (ProblemInstance d))
    (alg : Θ → ProblemInstance d → ℕ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ θ, ∀ z ∈ Z, ∃ g : ℕ → EuclideanSpace ℝ (Fin d),
    (∀ i, g i ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) z.obj (alg θ z i)) ∧
      (∀ k, alg θ z k - z.x0 ∈ Submodule.span ℝ (Set.image g {i | i ≤ k}))

/-- Definitional unfolding of `IsFirstOrderAlgOn`. -/
theorem isFirstOrderAlgOn_def {Θ : Type*} {d : ℕ} (Z : Set (ProblemInstance d))
    (alg : Θ → ProblemInstance d → ℕ → EuclideanSpace ℝ (Fin d)) :
    IsFirstOrderAlgOn Z alg =
      ∀ θ, ∀ z ∈ Z, ∃ g : ℕ → EuclideanSpace ℝ (Fin d),
        (∀ i, g i ∈
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) z.obj (alg θ z i)) ∧
          (∀ k, alg θ z k - z.x0 ∈ Submodule.span ℝ (Set.image g {i | i ≤ k})) :=
  rfl

/-- Characterization of `IsFirstOrderAlgOn`. -/
@[simp, grind =]
theorem isFirstOrderAlgOn_iff {Θ : Type*} {d : ℕ} {Z : Set (ProblemInstance d)}
    {alg : Θ → ProblemInstance d → ℕ → EuclideanSpace ℝ (Fin d)} :
    IsFirstOrderAlgOn Z alg ↔
      ∀ θ, ∀ z ∈ Z, ∃ g : ℕ → EuclideanSpace ℝ (Fin d),
        (∀ i, g i ∈
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) z.obj (alg θ z i)) ∧
          (∀ k, alg θ z k - z.x0 ∈ Submodule.span ℝ (Set.image g {i | i ≤ k})) :=
  Iff.rfl

/-- Restricting Assumption 1 to `Set.univ` is equivalent to `IsFirstOrderAlg`. -/
theorem isFirstOrderAlgOn_univ_iff {Θ : Type*} {d : ℕ}
    {alg : Θ → ProblemInstance d → ℕ → EuclideanSpace ℝ (Fin d)} :
    IsFirstOrderAlgOn Set.univ alg ↔ IsFirstOrderAlg alg := by
  simp only [isFirstOrderAlgOn_iff, isFirstOrderAlg_iff, Set.mem_univ, true_implies]

/-- A proximal update `xNext = proximalOp z.obj τ xPrev` (`τ > 0`) from an iterate satisfying
`xPrev - z.x0 ∈ span S` yields a subgradient `gNext = τ⁻¹ • (xPrev - xNext) ∈ ∂z.obj(xNext)`
with `xNext - z.x0 ∈ span (insert gNext S)`. -/
theorem proximalOp_sub_mem_span_subdifferential {d : ℕ} (z : ProblemInstance d)
    {τ : ℝ≥0} (hτ : 0 < τ) {xPrev : EuclideanSpace ℝ (Fin d)}
    {S : Set (EuclideanSpace ℝ (Fin d))}
    (hxPrev : xPrev - z.x0 ∈ Submodule.span ℝ S) :
    let xNext := VariationalAnalysis.proximalOp z.obj τ xPrev
    let gNext := (τ : ℝ)⁻¹ • (xPrev - xNext)
    gNext ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) z.obj xNext ∧
      xNext - z.x0 ∈ Submodule.span ℝ (insert gNext S) := by
  intro xNext gNext
  refine ⟨VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential
    z.isProper z.convexEpi z.lsc hτ xPrev, ?_⟩
  have hτne : (τ : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hτ).ne'
  have hdiff : xNext - z.x0 = (xPrev - z.x0) - (τ : ℝ) • gNext := by
    dsimp only [gNext]
    rw [smul_smul, mul_inv_cancel₀ hτne, one_smul]
    abel
  rw [hdiff]
  exact Submodule.sub_mem _
    (Submodule.span_mono (Set.subset_insert gNext S) hxPrev)
    ((Submodule.span ℝ (insert gNext S)).smul_mem (τ : ℝ)
      (Submodule.subset_span (Set.mem_insert gNext S)))

end ProblemSetup

/-! ### 3. Lifted Gram-matrix and function-value representation -/

section LiftedRep

/-- Column-stacked matrix `P = [v0 | g 0 | ... | g K] ∈ ℝ^{d × (K + 2)}`. -/
def stackCols {d K : ℕ} (v0 : EuclideanSpace ℝ (Fin d))
    (g : Fin (K + 1) → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin (K + 2)) ℝ :=
  Matrix.of fun i j ↦ Fin.cases (v0.ofLp i) (fun k ↦ (g k).ofLp i) j

lemma stackCols_def {d K : ℕ} (v0 : EuclideanSpace ℝ (Fin d))
    (g : Fin (K + 1) → EuclideanSpace ℝ (Fin d)) :
    stackCols v0 g = Matrix.of fun i j ↦ Fin.cases (v0.ofLp i) (fun k ↦ (g k).ofLp i) j := rfl

@[simp, grind =]
lemma stackCols_apply_zero {d K : ℕ} (v0 : EuclideanSpace ℝ (Fin d))
    (g : Fin (K + 1) → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    stackCols v0 g i 0 = v0.ofLp i := rfl

@[simp, grind =]
lemma stackCols_apply_succ {d K : ℕ} (v0 : EuclideanSpace ℝ (Fin d))
    (g : Fin (K + 1) → EuclideanSpace ℝ (Fin d)) (i : Fin d) (k : Fin (K + 1)) :
    stackCols v0 g i k.succ = (g k).ofLp i := rfl

/-- Symmetric Gram matrix `G = Pᵀ P ∈ Matrix.SymmFrobenius n` of a matrix `P : Matrix m n ℝ`. -/
noncomputable def gramMatrix {m n : Type*} [Fintype m] (P : Matrix m n ℝ) :
    Matrix.SymmFrobenius n :=
  Matrix.SymmFrobenius.ofIsSymm (Pᵀ * P) <| by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

lemma gramMatrix_def {m n : Type*} [Fintype m] (P : Matrix m n ℝ) :
    (gramMatrix P).toMatrix = Pᵀ * P := Matrix.SymmFrobenius.toMatrix_ofIsSymm _ _

@[simp, grind =]
lemma toMatrix_gramMatrix {m n : Type*} [Fintype m] (P : Matrix m n ℝ) :
    (gramMatrix P).toMatrix = Pᵀ * P := Matrix.SymmFrobenius.toMatrix_ofIsSymm _ _

/-- Entry `(i, j)` of `gramMatrix P` equals `∑ r, P r i * P r j`. -/
@[simp, grind =]
lemma toMatrix_gramMatrix_apply {m n : Type*} [Fintype m] (P : Matrix m n ℝ)
    (i j : n) :
    (gramMatrix P).toMatrix i j = ∑ r : m, P r i * P r j := by
  rw [toMatrix_gramMatrix, Matrix.mul_apply]; simp only [Matrix.transpose_apply]

/-- Every Gram matrix `Pᵀ P` belongs to the positive semidefinite cone `ProperCone.psdCone n`. -/
theorem gramMatrix_mem_psdCone {m n : Type*} [Fintype m] [Fintype n] (P : Matrix m n ℝ) :
    gramMatrix P ∈ ProperCone.psdCone n := by
  rw [ProperCone.mem_psdCone_iff, toMatrix_gramMatrix]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self P

/-- Top-left entry of `gramMatrix (stackCols v0 g)` equals `‖v0‖²`. -/
theorem toMatrix_gramMatrix_stackCols_zero_zero {d K : ℕ} (v0 : EuclideanSpace ℝ (Fin d))
    (g : Fin (K + 1) → EuclideanSpace ℝ (Fin d)) :
    (gramMatrix (stackCols v0 g)).toMatrix 0 0 = ‖v0‖ ^ 2 := by
  rw [toMatrix_gramMatrix_apply, EuclideanSpace.norm_sq_eq]; simp [sq, Real.norm_eq_abs]

/-- Top-row off-diagonal entry `(0, j.succ)` of `gramMatrix (stackCols v0 g)` equals
`inner ℝ v0 (g j)`. -/
theorem toMatrix_gramMatrix_stackCols_zero_succ {d K : ℕ} (v0 : EuclideanSpace ℝ (Fin d))
    (g : Fin (K + 1) → EuclideanSpace ℝ (Fin d)) (j : Fin (K + 1)) :
    (gramMatrix (stackCols v0 g)).toMatrix 0 j.succ = inner ℝ v0 (g j) := by
  rw [toMatrix_gramMatrix_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_; simp [RCLike.inner_apply, mul_comm]

/-- Left-column off-diagonal entry `(i.succ, 0)` of `gramMatrix (stackCols v0 g)` equals
`inner ℝ (g i) v0`. -/
theorem toMatrix_gramMatrix_stackCols_succ_zero {d K : ℕ} (v0 : EuclideanSpace ℝ (Fin d))
    (g : Fin (K + 1) → EuclideanSpace ℝ (Fin d)) (i : Fin (K + 1)) :
    (gramMatrix (stackCols v0 g)).toMatrix i.succ 0 = inner ℝ (g i) v0 := by
  rw [toMatrix_gramMatrix_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_; simp [RCLike.inner_apply, mul_comm]

/-- Subgradient Gram block entry `(i.succ, j.succ)` of `gramMatrix (stackCols v0 g)` equals
`inner ℝ (g i) (g j)`. -/
theorem toMatrix_gramMatrix_stackCols_succ_succ {d K : ℕ} (v0 : EuclideanSpace ℝ (Fin d))
    (g : Fin (K + 1) → EuclideanSpace ℝ (Fin d)) (i j : Fin (K + 1)) :
    (gramMatrix (stackCols v0 g)).toMatrix i.succ j.succ = inner ℝ (g i) (g j) := by
  rw [toMatrix_gramMatrix_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_; simp [RCLike.inner_apply, mul_comm]

/-- Function-value gap vector `F = (f(x⁰) - f⋆, ..., f(x^K) - f⋆) ∈ ℝ^{K+1}`. -/
noncomputable def funcValVec {d K : ℕ} (z : ProblemInstance d)
    (x : Fin (K + 1) → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin (K + 1)) :=
  WithLp.toLp 2 fun k ↦ (z.obj (x k)).toReal - z.fStar

lemma funcValVec_def {d K : ℕ} (z : ProblemInstance d)
    (x : Fin (K + 1) → EuclideanSpace ℝ (Fin d)) :
    funcValVec z x = WithLp.toLp 2 fun k ↦ (z.obj (x k)).toReal - z.fStar := rfl

@[simp, grind =]
lemma funcValVec_apply {d K : ℕ} (z : ProblemInstance d)
    (x : Fin (K + 1) → EuclideanSpace ℝ (Fin d)) (k : Fin (K + 1)) :
    (funcValVec z x).ofLp k = (z.obj (x k)).toReal - z.fStar := rfl

/-- When `z.obj (x k) ≠ ⊤`, adding `z.fStar` back to `(funcValVec z x).ofLp k` recovers
`z.obj (x k)` in `EReal`. -/
theorem funcValVec_coe_add_fStar {d K : ℕ} (z : ProblemInstance d)
    (x : Fin (K + 1) → EuclideanSpace ℝ (Fin d)) {k : Fin (K + 1)} (hx : z.obj (x k) ≠ ⊤) :
    (((funcValVec z x).ofLp k + z.fStar : ℝ) : EReal) = z.obj (x k) := by
  simp only [funcValVec_apply, sub_add_cancel]
  exact EReal.coe_toReal hx (z.isProper.ne_bot (x k))

/-- Every coordinate of `funcValVec z x` at a finite-objective iterate `z.obj (x k) ≠ ⊤` is
nonnegative. -/
theorem funcValVec_nonneg {d K : ℕ} (z : ProblemInstance d)
    (x : Fin (K + 1) → EuclideanSpace ℝ (Fin d)) {k : Fin (K + 1)} (hx : z.obj (x k) ≠ ⊤) :
    0 ≤ (funcValVec z x).ofLp k := by
  rw [funcValVec_apply, sub_nonneg]; exact z.fStar_le_toReal hx

/-- Lifted Gram–value representation `(G, F) ∈ LiftedSpace K` of iterates `x` and subgradients `g`
for a problem instance `z`. -/
noncomputable def liftedRep {d K : ℕ} (z : ProblemInstance d)
    (x g : Fin (K + 1) → EuclideanSpace ℝ (Fin d)) : LiftedSpace K :=
  WithLp.toLp 2 (gramMatrix (stackCols (z.x0 - z.xStar) g), funcValVec z x)

lemma liftedRep_def {d K : ℕ} (z : ProblemInstance d)
    (x g : Fin (K + 1) → EuclideanSpace ℝ (Fin d)) :
    liftedRep z x g =
      WithLp.toLp 2 (gramMatrix (stackCols (z.x0 - z.xStar) g), funcValVec z x) := rfl

@[simp, grind =]
lemma liftedRep_fst {d K : ℕ} (z : ProblemInstance d)
    (x g : Fin (K + 1) → EuclideanSpace ℝ (Fin d)) :
    (liftedRep z x g).fst = gramMatrix (stackCols (z.x0 - z.xStar) g) := rfl

@[simp, grind =]
lemma liftedRep_snd {d K : ℕ} (z : ProblemInstance d)
    (x g : Fin (K + 1) → EuclideanSpace ℝ (Fin d)) :
    (liftedRep z x g).snd = funcValVec z x := rfl

/-- The Gram component `(liftedRep z x g).fst` always belongs to `ProperCone.psdCone`. -/
theorem liftedRep_fst_mem_psdCone {d K : ℕ} (z : ProblemInstance d)
    (x g : Fin (K + 1) → EuclideanSpace ℝ (Fin d)) :
    (liftedRep z x g).fst ∈ ProperCone.psdCone (Fin (K + 2)) :=
  gramMatrix_mem_psdCone _

end LiftedRep

/-! ### 4. PEP conic program, LMI operator, and feasible set -/

section PepProgram

/-- Data specifying a lifted performance estimation problem (PEP) semidefinite program with
horizon `K` and `M` interpolation constraints: linear loss `(Aobj, bobj)`, initial-condition
constraint `(A0, b0, c0)`, and LMI interpolation coefficients `(A m, b m)` (`m : Fin M`). -/
@[ext]
structure PepProgram (K M : ℕ) where
  /-- Loss matrix coefficient $A_{\mathrm{obj}} \in \mathbb{S}^{K+2}$. -/
  Aobj : Matrix.SymmFrobenius (Fin (K + 2))
  /-- Loss vector coefficient $b_{\mathrm{obj}} \in \mathbb{R}^{K+1}$. -/
  bobj : EuclideanSpace ℝ (Fin (K + 1))
  /-- Initial-condition matrix coefficient $A_0 \in \mathbb{S}^{K+2}$. -/
  A0 : Matrix.SymmFrobenius (Fin (K + 2))
  /-- Initial-condition vector coefficient $b_0 \in \mathbb{R}^{K+1}$. -/
  b0 : EuclideanSpace ℝ (Fin (K + 1))
  /-- Initial-condition affine offset $c_0 \in \mathbb{R}$. -/
  c0 : ℝ
  /-- Interpolation LMI matrix coefficients $A_m \in \mathbb{S}^{K+2}$ for $m = 1, \dots, M$. -/
  A : Fin M → Matrix.SymmFrobenius (Fin (K + 2))
  /-- Interpolation LMI vector coefficients $b_m \in \mathbb{R}^{K+1}$ for $m = 1, \dots, M$. -/
  b : Fin M → EuclideanSpace ℝ (Fin (K + 1))

namespace PepProgram

/-- Lifted cost vector `(Aobj, bobj) ∈ LiftedSpace K` of a PEP program. -/
noncomputable def cObj {K M : ℕ} (P : PepProgram K M) : LiftedSpace K :=
  WithLp.toLp 2 (P.Aobj, P.bobj)

lemma cObj_def {K M : ℕ} (P : PepProgram K M) : P.cObj = WithLp.toLp 2 (P.Aobj, P.bobj) := rfl
@[simp, grind =] lemma cObj_fst {K M : ℕ} (P : PepProgram K M) : P.cObj.fst = P.Aobj := rfl
@[simp, grind =] lemma cObj_snd {K M : ℕ} (P : PepProgram K M) : P.cObj.snd = P.bobj := rfl

/-- Lifted initial-condition vector `(A0, b0) ∈ LiftedSpace K` of a PEP program. -/
noncomputable def cInit {K M : ℕ} (P : PepProgram K M) : LiftedSpace K :=
  WithLp.toLp 2 (P.A0, P.b0)

lemma cInit_def {K M : ℕ} (P : PepProgram K M) : P.cInit = WithLp.toLp 2 (P.A0, P.b0) := rfl
@[simp, grind =] lemma cInit_fst {K M : ℕ} (P : PepProgram K M) : P.cInit.fst = P.A0 := rfl
@[simp, grind =] lemma cInit_snd {K M : ℕ} (P : PepProgram K M) : P.cInit.snd = P.b0 := rfl

/-- Lifted `m`-th interpolation constraint vector `(A m, b m) ∈ LiftedSpace K`. -/
noncomputable def cLmi {K M : ℕ} (P : PepProgram K M) (m : Fin M) : LiftedSpace K :=
  WithLp.toLp 2 (P.A m, P.b m)

lemma cLmi_def {K M : ℕ} (P : PepProgram K M) (m : Fin M) :
    P.cLmi m = WithLp.toLp 2 (P.A m, P.b m) := rfl
@[simp, grind =] lemma cLmi_fst {K M : ℕ} (P : PepProgram K M) (m : Fin M) :
    (P.cLmi m).fst = P.A m := rfl
@[simp, grind =] lemma cLmi_snd {K M : ℕ} (P : PepProgram K M) (m : Fin M) :
    (P.cLmi m).snd = P.b m := rfl

end PepProgram

/-- Linear PEP loss `ℓ(G, F) = tr(Aobjᵀ G) + bobjᵀ F = ⟪(Aobj, bobj), ξ⟫` on `LiftedSpace K`. -/
noncomputable def pepObj {K : ℕ} (Aobj : Matrix.SymmFrobenius (Fin (K + 2)))
    (bobj : EuclideanSpace ℝ (Fin (K + 1))) (ξ : LiftedSpace K) : ℝ :=
  inner ℝ (WithLp.toLp 2 (Aobj, bobj)) ξ

lemma pepObj_def {K : ℕ} (Aobj : Matrix.SymmFrobenius (Fin (K + 2)))
    (bobj : EuclideanSpace ℝ (Fin (K + 1))) :
    pepObj Aobj bobj = fun ξ ↦ inner ℝ (WithLp.toLp 2 (Aobj, bobj)) ξ := rfl

@[simp, grind =]
lemma pepObj_apply {K : ℕ} (Aobj : Matrix.SymmFrobenius (Fin (K + 2)))
    (bobj : EuclideanSpace ℝ (Fin (K + 1))) (ξ : LiftedSpace K) :
    pepObj Aobj bobj ξ = inner ℝ (WithLp.toLp 2 (Aobj, bobj)) ξ := rfl

/-- Matrix-trace plus dot-product expansion of `pepObj`:
`pepObj Aobj bobj ξ = tr(Aobjᵀ * ξ.fst) + bobj ⬝ᵥ ξ.snd`. -/
theorem pepObj_eq_trace_add_dotProduct {K : ℕ} (Aobj : Matrix.SymmFrobenius (Fin (K + 2)))
    (bobj : EuclideanSpace ℝ (Fin (K + 1))) (ξ : LiftedSpace K) :
    pepObj Aobj bobj ξ =
      (Aobj.toMatrixᵀ * ξ.fst.toMatrix).trace + bobj.ofLp ⬝ᵥ ξ.snd.ofLp := by
  rw [pepObj_apply, liftedSpace_inner_eq_trace_dotProduct, Aobj.transpose_toMatrix]
  rfl

/-- Continuity of `pepObj Aobj bobj`. -/
@[fun_prop]
theorem continuous_pepObj {K : ℕ} (Aobj : Matrix.SymmFrobenius (Fin (K + 2)))
    (bobj : EuclideanSpace ℝ (Fin (K + 1))) : Continuous (pepObj Aobj bobj) :=
  continuous_const.inner continuous_id

/-- Measurability of `pepObj Aobj bobj`. -/
@[fun_prop]
theorem measurable_pepObj {K : ℕ} (Aobj : Matrix.SymmFrobenius (Fin (K + 2)))
    (bobj : EuclideanSpace ℝ (Fin (K + 1))) : Measurable (pepObj Aobj bobj) :=
  (continuous_pepObj Aobj bobj).measurable

/-- `pepObj Aobj bobj` is globally `‖(Aobj, bobj)‖₊`-Lipschitz on `LiftedSpace K`. -/
theorem lipschitzWith_pepObj {K : ℕ} (Aobj : Matrix.SymmFrobenius (Fin (K + 2)))
    (bobj : EuclideanSpace ℝ (Fin (K + 1))) :
    LipschitzWith ‖(WithLp.toLp 2 (Aobj, bobj) : LiftedSpace K)‖₊ (pepObj Aobj bobj) := by
  refine lipschitzWith_iff_dist_le_mul.mpr fun ξ₁ ξ₂ ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, pepObj_apply, pepObj_apply, ← inner_sub_right]
  exact (abs_real_inner_le_norm _ _).trans_eq (by rw [coe_nnNorm])

/-- Linear PEP objective `P.obj ξ = pepObj P.Aobj P.bobj ξ` for a `PepProgram K M`. -/
noncomputable def PepProgram.obj {K M : ℕ} (P : PepProgram K M) (ξ : LiftedSpace K) : ℝ :=
  pepObj P.Aobj P.bobj ξ

lemma PepProgram.obj_def {K M : ℕ} (P : PepProgram K M) :
    P.obj = fun ξ ↦ pepObj P.Aobj P.bobj ξ := rfl

@[simp, grind =]
lemma PepProgram.obj_apply {K M : ℕ} (P : PepProgram K M) (ξ : LiftedSpace K) :
    P.obj ξ = inner ℝ P.cObj ξ := rfl

/-- Continuity of `P.obj`. -/
@[fun_prop]
theorem PepProgram.continuous_obj {K M : ℕ} (P : PepProgram K M) : Continuous P.obj :=
  continuous_pepObj P.Aobj P.bobj

/-- Measurability of `P.obj`. -/
@[fun_prop]
theorem PepProgram.measurable_obj {K M : ℕ} (P : PepProgram K M) : Measurable P.obj :=
  measurable_pepObj P.Aobj P.bobj

/-- `P.obj` is globally `‖P.cObj‖₊`-Lipschitz on `LiftedSpace K`. -/
theorem PepProgram.lipschitzWith_obj {K M : ℕ} (P : PepProgram K M) :
    LipschitzWith ‖P.cObj‖₊ P.obj :=
  lipschitzWith_pepObj P.Aobj P.bobj

/-- Continuous linear LMI constraint operator `S(G, F) ∈ ℝᴹ` defined coordinatewise by
`(lmiOp A b ξ).ofLp m = -⟪(A m, b m), ξ⟫`. -/
noncomputable def lmiOp {K M : ℕ} (A : Fin M → Matrix.SymmFrobenius (Fin (K + 2)))
    (b : Fin M → EuclideanSpace ℝ (Fin (K + 1))) :
    LiftedSpace K →L[ℝ] EuclideanSpace ℝ (Fin M) where
  toFun ξ := WithLp.toLp 2 fun m ↦ -inner ℝ (WithLp.toLp 2 (A m, b m)) ξ
  map_add' ξ₁ ξ₂ := by ext m; simp [inner_add_right]; ring
  map_smul' r ξ := by ext m; simp [inner_smul_right]; ring
  cont := (PiLp.continuous_toLp 2 (fun _ : Fin M ↦ ℝ)).comp
    (continuous_pi fun m ↦ (continuous_const.inner continuous_id).neg)

lemma lmiOp_def {K M : ℕ} (A : Fin M → Matrix.SymmFrobenius (Fin (K + 2)))
    (b : Fin M → EuclideanSpace ℝ (Fin (K + 1))) (ξ : LiftedSpace K) :
    lmiOp A b ξ = WithLp.toLp 2 fun m ↦ -inner ℝ (WithLp.toLp 2 (A m, b m)) ξ := rfl

@[simp, grind =]
lemma lmiOp_apply {K M : ℕ} (A : Fin M → Matrix.SymmFrobenius (Fin (K + 2)))
    (b : Fin M → EuclideanSpace ℝ (Fin (K + 1))) (ξ : LiftedSpace K) (m : Fin M) :
    (lmiOp A b ξ).ofLp m = -inner ℝ (WithLp.toLp 2 (A m, b m)) ξ := rfl

/-- Exact adjoint formula for `lmiOp A b`:
`(lmiOp A b).adjoint y = -∑ m, y.ofLp m • (A m, b m)`. -/
theorem lmiOp_adjoint_apply {K M : ℕ} (A : Fin M → Matrix.SymmFrobenius (Fin (K + 2)))
    (b : Fin M → EuclideanSpace ℝ (Fin (K + 1))) (y : EuclideanSpace ℝ (Fin M)) :
    (lmiOp A b).adjoint y = -∑ m : Fin M, y.ofLp m • WithLp.toLp 2 (A m, b m) := by
  refine ext_inner_right ℝ fun ξ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, inner_neg_left, sum_inner,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp [RCLike.inner_apply, lmiOp_apply, inner_smul_left]
  ring

/-- LMI operator `P.lmi = lmiOp P.A P.b` of a `PepProgram K M`. -/
noncomputable def PepProgram.lmi {K M : ℕ} (P : PepProgram K M) :
    LiftedSpace K →L[ℝ] EuclideanSpace ℝ (Fin M) :=
  lmiOp P.A P.b

lemma PepProgram.lmi_def {K M : ℕ} (P : PepProgram K M) : P.lmi = lmiOp P.A P.b := rfl

@[simp, grind =]
lemma PepProgram.lmi_apply {K M : ℕ} (P : PepProgram K M) (ξ : LiftedSpace K) (m : Fin M) :
    (P.lmi ξ).ofLp m = -inner ℝ (P.cLmi m) ξ := rfl

/-- Exact adjoint formula for `P.lmi`: `P.lmi.adjoint y = -∑ m, y.ofLp m • P.cLmi m`. -/
theorem PepProgram.lmi_adjoint_apply {K M : ℕ} (P : PepProgram K M)
    (y : EuclideanSpace ℝ (Fin M)) :
    P.lmi.adjoint y = -∑ m : Fin M, y.ofLp m • P.cLmi m :=
  lmiOp_adjoint_apply P.A P.b y

/-- Feasible lifted support set `Ξ ⊆ LiftedSpace K` of a PEP conic program:
`ξ.fst ∈ psdCone (Fin (K + 2))`, `P.lmi ξ ∈ nonnegOrthant (Fin M)`, and
`inner ℝ P.cInit ξ + P.c0 ≤ 0`. -/
def PepProgram.xiSet {K M : ℕ} (P : PepProgram K M) : Set (LiftedSpace K) :=
  {ξ | ξ.fst ∈ ProperCone.psdCone (Fin (K + 2)) ∧
    P.lmi ξ ∈ ProperCone.nonnegOrthant (Fin M) ∧
    inner ℝ P.cInit ξ + P.c0 ≤ 0}

lemma PepProgram.xiSet_def {K M : ℕ} (P : PepProgram K M) :
    P.xiSet = {ξ | ξ.fst ∈ ProperCone.psdCone (Fin (K + 2)) ∧
      P.lmi ξ ∈ ProperCone.nonnegOrthant (Fin M) ∧
      inner ℝ P.cInit ξ + P.c0 ≤ 0} := rfl

@[simp, grind =]
lemma PepProgram.mem_xiSet_iff {K M : ℕ} (P : PepProgram K M) {ξ : LiftedSpace K} :
    ξ ∈ P.xiSet ↔
      ξ.fst ∈ ProperCone.psdCone (Fin (K + 2)) ∧
      P.lmi ξ ∈ ProperCone.nonnegOrthant (Fin M) ∧
      inner ℝ P.cInit ξ + P.c0 ≤ 0 := Iff.rfl

/-- The feasible lifted support set `P.xiSet` is closed in `LiftedSpace K`. -/
theorem PepProgram.isClosed_xiSet {K M : ℕ} (P : PepProgram K M) : IsClosed P.xiSet := by
  have h1 : IsClosed {ξ : LiftedSpace K | ξ.fst ∈ ProperCone.psdCone (Fin (K + 2))} :=
    (ProperCone.psdCone (Fin (K + 2))).isClosed.preimage (WithLp.fstL 2 ℝ _ _).continuous
  have h2 : IsClosed {ξ : LiftedSpace K | P.lmi ξ ∈ ProperCone.nonnegOrthant (Fin M)} :=
    (ProperCone.nonnegOrthant (Fin M)).isClosed.preimage P.lmi.continuous
  have h3 : IsClosed {ξ : LiftedSpace K | inner ℝ P.cInit ξ + P.c0 ≤ 0} :=
    isClosed_le ((continuous_const.inner continuous_id).add continuous_const) continuous_const
  exact h1.inter (h2.inter h3)

/-- The feasible lifted support set `P.xiSet` is convex in `LiftedSpace K`. -/
theorem PepProgram.convex_xiSet {K M : ℕ} (P : PepProgram K M) : Convex ℝ P.xiSet := by
  have h1 : Convex ℝ {ξ : LiftedSpace K | ξ.fst ∈ ProperCone.psdCone (Fin (K + 2))} :=
    (ProperCone.psdCone (Fin (K + 2))).convex.linear_preimage (WithLp.fstL 2 ℝ _ _).toLinearMap
  have h2 : Convex ℝ {ξ : LiftedSpace K | P.lmi ξ ∈ ProperCone.nonnegOrthant (Fin M)} :=
    (ProperCone.nonnegOrthant (Fin M)).convex.linear_preimage P.lmi.toLinearMap
  have h3 : Convex ℝ {ξ : LiftedSpace K | inner ℝ P.cInit ξ + P.c0 ≤ 0} := by
    intro ξ₁ hξ₁ ξ₂ hξ₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hξ₁ hξ₂ ⊢
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    have ha' : a * inner ℝ P.cInit ξ₁ + a * P.c0 ≤ 0 := by
      simpa [mul_add] using mul_nonpos_of_nonneg_of_nonpos ha hξ₁
    have hb' : b * inner ℝ P.cInit ξ₂ + b * P.c0 ≤ 0 := by
      simpa [mul_add] using mul_nonpos_of_nonneg_of_nonpos hb hξ₂
    have hc : a * P.c0 + b * P.c0 = P.c0 := by rw [← add_mul, hab, one_mul]
    linarith
  exact h1.inter (h2.inter h3)

/-- The feasible lifted support set `P.xiSet` is Borel measurable in `LiftedSpace K`. -/
theorem PepProgram.measurableSet_xiSet {K M : ℕ} (P : PepProgram K M) :
    MeasurableSet P.xiSet :=
  P.isClosed_xiSet.measurableSet

end PepProgram

/-! ### 5. Empirical measure, Wasserstein ambiguity set, and risks -/

section DRO

/-- The lifted empirical probability measure `(1 / |ι|) ∑ i, δ_{ξHat i}` supported on samples
`ξHat : ι → E`. -/
noncomputable def liftedEmpMeasure {ι E : Type*} [Fintype ι] [MeasurableSpace E] (ξHat : ι → E) :
    Measure E :=
  MeasureTheory.uniformProbMeasure ξHat

lemma liftedEmpMeasure_def {ι E : Type*} [Fintype ι] [MeasurableSpace E] (ξHat : ι → E) :
    liftedEmpMeasure ξHat = MeasureTheory.uniformProbMeasure ξHat := rfl

/-- For nonempty finite sample index `ι`, `liftedEmpMeasure ξHat` is a probability measure. -/
theorem isProbabilityMeasure_liftedEmpMeasure {ι E : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace E] (ξHat : ι → E) :
    IsProbabilityMeasure (liftedEmpMeasure ξHat) :=
  MeasureTheory.isProbabilityMeasure_uniformProbMeasure ξHat

/-- When all sample points `ξHat i` lie in `Ξ`, `liftedEmpMeasure ξHat` assigns measure zero to
`Ξᶜ`. -/
theorem liftedEmpMeasure_compl_eq_zero {ι E : Type*} [Fintype ι] [MeasurableSpace E]
    [MeasurableSingletonClass E] {Ξ : Set E} {ξHat : ι → E} (hξ : ∀ i, ξHat i ∈ Ξ) :
    liftedEmpMeasure ξHat Ξᶜ = 0 := by
  rw [liftedEmpMeasure_def, MeasureTheory.uniformProbMeasure_def,
    MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp [Set.indicator_of_notMem, hξ i]

/-- The 1-Wasserstein DRO ambiguity ball `{Q ∈ Prob(Ξ) | W₁(Q, P₀) ≤ ε}`. -/
def droBall {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] (Ξ : Set E)
    (P0 : Measure E) (ε : ℝ) : Set (Measure E) :=
  ChanceConstrained.wassersteinAmbiguityBall 1 Ξ P0 ε

lemma droBall_def {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] (Ξ : Set E)
    (P0 : Measure E) (ε : ℝ) :
    droBall Ξ P0 ε = ChanceConstrained.wassersteinAmbiguityBall 1 Ξ P0 ε := rfl

@[simp, grind =]
lemma mem_droBall_iff {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] {Ξ : Set E}
    {P0 : Measure E} {ε : ℝ} {Q : Measure E} :
    Q ∈ droBall Ξ P0 ε ↔
      IsProbabilityMeasure Q ∧ Q Ξᶜ = 0 ∧ TauCeti.wassersteinEDist 1 Q P0 ≤ ENNReal.ofReal ε :=
  Iff.rfl

/-- Enlarging the radius `ε` enlarges `droBall`. -/
theorem droBall_mono_radius {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] (Ξ : Set E)
    (P0 : Measure E) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    droBall Ξ P0 ε₁ ⊆ droBall Ξ P0 ε₂ :=
  ChanceConstrained.wassersteinAmbiguityBall_mono_radius 1 Ξ P0 hε

/-- Enlarging the support set `Ξ` enlarges `droBall`. -/
theorem droBall_mono_support {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    {Ξ₁ Ξ₂ : Set E} (P0 : Measure E) (ε : ℝ) (hΞ : Ξ₁ ⊆ Ξ₂) :
    droBall Ξ₁ P0 ε ⊆ droBall Ξ₂ P0 ε :=
  ChanceConstrained.wassersteinAmbiguityBall_mono_support 1 P0 ε hΞ

/-- Any probability measure concentrated on `Ξ` lies in the `droBall` centered at itself. -/
theorem self_mem_droBall {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [SecondCountableTopology E] [OpensMeasurableSpace E] (Ξ : Set E) (P0 : Measure E)
    [IsProbabilityMeasure P0] (hP0 : P0 Ξᶜ = 0) (ε : ℝ) :
    P0 ∈ droBall Ξ P0 ε :=
  ChanceConstrained.self_mem_wassersteinAmbiguityBall 1 Ξ P0 ε hP0

/-- For a closed set `Ξ` on a second-countable space, `Q ∈ droBall Ξ P0 ε` is equivalent to
requiring `Q.support ⊆ Ξ` and `W₁(Q, P0) ≤ ε`. -/
theorem mem_droBall_iff_support_subset {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [SecondCountableTopology E] {Ξ : Set E} (hΞ : IsClosed Ξ)
    {P0 Q : Measure E} {ε : ℝ} :
    Q ∈ droBall Ξ P0 ε ↔
      IsProbabilityMeasure Q ∧ Q.support ⊆ Ξ ∧
        TauCeti.wassersteinEDist 1 Q P0 ≤ ENNReal.ofReal ε := by
  simp only [mem_droBall_iff]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  exact ⟨fun h ↦ Measure.support_subset_of_isClosed hΞ h,
    fun h ↦ measure_mono_null (Set.compl_subset_compl.mpr h) Q.measure_compl_support⟩

/-- Expected loss `𝔼_{x ∼ P}[ℓ(x)]` under distribution `P`. -/
noncomputable def trueRisk {E : Type*} [MeasurableSpace E] (ℓ : E → ℝ) (P : Measure E) : ℝ :=
  ∫ x, ℓ x ∂P

lemma trueRisk_def {E : Type*} [MeasurableSpace E] (ℓ : E → ℝ) (P : Measure E) :
    trueRisk ℓ P = ∫ x, ℓ x ∂P := rfl

/-- Empirical risk `(1 / |ι|) ∑ i, ℓ(ξHat i)` on a finite sample `ξHat : ι → E`. -/
noncomputable def empRisk {ι E : Type*} [Fintype ι] (ℓ : E → ℝ) (ξHat : ι → E) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i, ℓ (ξHat i)

lemma empRisk_def {ι E : Type*} [Fintype ι] (ℓ : E → ℝ) (ξHat : ι → E) :
    empRisk ℓ ξHat = (Fintype.card ι : ℝ)⁻¹ * ∑ i, ℓ (ξHat i) := rfl

/-- Empirical risk equals integration against `MeasureTheory.uniformProbMeasure ξHat`. -/
theorem empRisk_eq_integral_uniformProbMeasure {ι E : Type*} [Fintype ι] [MeasurableSpace E]
    [MeasurableSingletonClass E] (ℓ : E → ℝ) (ξHat : ι → E) :
    empRisk ℓ ξHat = ∫ x, ℓ x ∂MeasureTheory.uniformProbMeasure ξHat := by
  rw [empRisk_def, MeasureTheory.integral_uniformProbMeasure ξHat ℓ, smul_eq_mul]

/-- Empirical risk equals `trueRisk ℓ (liftedEmpMeasure ξHat)`. -/
theorem empRisk_eq_trueRisk_liftedEmpMeasure {ι E : Type*} [Fintype ι] [MeasurableSpace E]
    [MeasurableSingletonClass E] (ℓ : E → ℝ) (ξHat : ι → E) :
    empRisk ℓ ξHat = trueRisk ℓ (liftedEmpMeasure ξHat) :=
  empRisk_eq_integral_uniformProbMeasure ℓ ξHat

/-- Distributionally robust risk `sup_{Q ∈ droBall Ξ P0 ε} 𝔼_{x ∼ Q}[ℓ(x)]`. -/
noncomputable def droRisk {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    (Ξ : Set E) (P0 : Measure E) (ε : ℝ) (ℓ : E → ℝ) : ℝ :=
  sSup ((fun Q ↦ trueRisk ℓ Q) '' droBall Ξ P0 ε)

lemma droRisk_def {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    (Ξ : Set E) (P0 : Measure E) (ε : ℝ) (ℓ : E → ℝ) :
    droRisk Ξ P0 ε ℓ = sSup ((fun Q ↦ trueRisk ℓ Q) '' droBall Ξ P0 ε) := rfl

/-- Monotonicity of `droRisk` in the Wasserstein radius `ε₁ ≤ ε₂` when the smaller ball is
nonempty and the larger ball has bounded expected loss. -/
theorem droRisk_mono_radius {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [SecondCountableTopology E] [OpensMeasurableSpace E] {Ξ : Set E} {P0 : Measure E}
    [IsProbabilityMeasure P0] (hP0 : P0 Ξᶜ = 0) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) {ℓ : E → ℝ}
    (hbdd : BddAbove ((fun Q ↦ trueRisk ℓ Q) '' droBall Ξ P0 ε₂)) :
    droRisk Ξ P0 ε₁ ℓ ≤ droRisk Ξ P0 ε₂ ℓ :=
  csSup_le_csSup hbdd (Set.Nonempty.image _ ⟨P0, self_mem_droBall Ξ P0 hP0 ε₁⟩)
    (Set.image_mono (droBall_mono_radius Ξ P0 hε))

private lemma lipschitzWith_linearGrowth {E : Type*} [NormedAddCommGroup E] {L : ℝ≥0}
    {ℓ : E → ℝ} (hℓ : LipschitzWith L ℓ) (ξ : E) : |ℓ ξ| ≤ |ℓ 0| + (L : ℝ) * ‖ξ‖ := by
  have hdiff : |ℓ ξ - ℓ 0| ≤ (L : ℝ) * ‖ξ‖ := by
    simpa [Real.dist_eq, dist_zero_right] using hℓ.dist_le_mul ξ 0
  linarith [abs_sub_abs_le_abs_sub (ℓ ξ) (ℓ 0)]

/-- Monotonicity of `droRisk` in `ε₁ ≤ ε₂` around `liftedEmpMeasure ξHat` for any Lipschitz
loss `ℓ` and samples `ξHat i ∈ Ξ`. -/
theorem droRisk_mono_radius_of_lipschitz {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Ξ : Set E} {ξHat : ι → E} (hξ : ∀ i, ξHat i ∈ Ξ) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂)
    {L : ℝ≥0} {ℓ : E → ℝ} (hℓ : LipschitzWith L ℓ) :
    droRisk Ξ (liftedEmpMeasure ξHat) ε₁ ℓ ≤ droRisk Ξ (liftedEmpMeasure ξHat) ε₂ ℓ := by
  let _ := isProbabilityMeasure_liftedEmpMeasure ξHat
  refine droRisk_mono_radius (liftedEmpMeasure_compl_eq_zero hξ) hε ?_
  let w : ι → ℝ := fun _ ↦ (Fintype.card ι : ℝ)⁻¹
  have hw : MeasureTheory.IsWeightVec w := MeasureTheory.isWeightVec_uniform
  have hball_eq : droBall Ξ (liftedEmpMeasure ξHat) ε₂ =
      ChanceConstrained.wassersteinAmbiguityBall 1 Ξ
        (MeasureTheory.finiteProbMeasure ξHat w) (max ε₂ 0) := by
    ext Q
    simp only [mem_droBall_iff, ChanceConstrained.mem_wassersteinAmbiguityBall_iff]
    have hofReal : ENNReal.ofReal ε₂ = ENNReal.ofReal (max ε₂ 0) := by
      rcases le_total ε₂ 0 with hle | hge
      · rw [max_eq_right hle, ENNReal.ofReal_of_nonpos hle, ENNReal.ofReal_zero]
      · rw [max_eq_left hge]
    rw [hofReal]; rfl
  change BddAbove ((fun Q ↦ trueRisk ℓ Q) '' droBall Ξ (liftedEmpMeasure ξHat) ε₂)
  rw [hball_eq]
  exact Optimization.bddAbove_integral_wassersteinAmbiguityBall_of_linearGrowth hw
    (le_max_right ε₂ 0) hℓ.continuous.measurable fun ξ _ ↦ lipschitzWith_linearGrowth hℓ ξ

/-- At zero radius `ε = 0`, for samples `ξHat i ∈ Ξ` and a Lipschitz loss `ℓ`, the DRO risk
around `liftedEmpMeasure ξHat` collapses to the empirical risk `empRisk ℓ ξHat`. -/
theorem droRisk_zero_eq {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Ξ : Set E} {ξHat : ι → E} (hξ : ∀ i, ξHat i ∈ Ξ) {L : ℝ≥0} {ℓ : E → ℝ}
    (hℓ : LipschitzWith L ℓ) :
    droRisk Ξ (liftedEmpMeasure ξHat) 0 ℓ = empRisk ℓ ξHat := by
  let _ := isProbabilityMeasure_liftedEmpMeasure ξHat
  let w : ι → ℝ := fun _ ↦ (Fintype.card ι : ℝ)⁻¹
  have hw : MeasureTheory.IsWeightVec w := MeasureTheory.isWeightVec_uniform
  have hP0_mem : liftedEmpMeasure ξHat ∈ droBall Ξ (liftedEmpMeasure ξHat) 0 :=
    self_mem_droBall Ξ _ (liftedEmpMeasure_compl_eq_zero hξ) 0
  have hbdd_lam : ∀ i : ι, BddAbove ((fun ξ ↦ ℓ ξ - (L : ℝ) * ‖ξ - ξHat i‖) '' Ξ) := fun i ↦
    ⟨ℓ (ξHat i), by
      rintro _ ⟨ξ, _, rfl⟩
      have hdiff : |ℓ ξ - ℓ (ξHat i)| ≤ (L : ℝ) * ‖ξ - ξHat i‖ := by
        simpa [Real.dist_eq, dist_eq_norm] using hℓ.dist_le_mul ξ (ξHat i)
      linarith [(le_abs_self _).trans hdiff]⟩
  have hgrowth : ∀ ξ ∈ Ξ, |ℓ ξ| ≤ |ℓ 0| + (L : ℝ) * ‖ξ‖ := fun ξ _ ↦
    lipschitzWith_linearGrowth hℓ ξ
  have hdual_val : Optimization.wassersteinDualObj Ξ ξHat w 0 ℓ (L : ℝ) = empRisk ℓ ξHat := by
    rw [Optimization.wassersteinDualObj_apply, mul_zero, zero_add, empRisk_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsSup : sSup ((fun ξ ↦ ℓ ξ - (L : ℝ) * ‖ξ - ξHat i‖) '' Ξ) = ℓ (ξHat i) :=
      le_antisymm
        (csSup_le ⟨_, ⟨ξHat i, hξ i, rfl⟩⟩ <| by
          rintro _ ⟨ξ, _, rfl⟩
          have hdiff : |ℓ ξ - ℓ (ξHat i)| ≤ (L : ℝ) * ‖ξ - ξHat i‖ := by
            simpa [Real.dist_eq, dist_eq_norm] using hℓ.dist_le_mul ξ (ξHat i)
          linarith [(le_abs_self _).trans hdiff])
        (le_csSup (hbdd_lam i) ⟨ξHat i, hξ i, by simp⟩)
    rw [hsSup]
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.Nonempty.image _ ⟨_, hP0_mem⟩) ?_
    rintro _ ⟨Q, hQ, rfl⟩
    have hint := Optimization.integrable_of_mem_wassersteinAmbiguityBall_of_linearGrowth
      hw hQ hℓ.continuous.measurable hgrowth
    have hle := Optimization.integral_le_wassersteinDualObj hw le_rfl hQ hint L.coe_nonneg hbdd_lam
    exact hle.trans_eq hdual_val
  · have hbddP := Optimization.bddAbove_integral_wassersteinAmbiguityBall_of_linearGrowth
      (ξHat := ξHat) hw le_rfl hℓ.continuous.measurable hgrowth
    rw [empRisk_eq_trueRisk_liftedEmpMeasure]
    exact le_csSup hbddP ⟨_, hP0_mem, rfl⟩

/-- At zero radius `ε = 0` on a Polish Borel pseudometric space, for samples `ξHat i ∈ Ξ`, the
DRO risk around `liftedEmpMeasure ξHat` collapses to `empRisk ℓ ξHat` without requiring
Lipschitz continuity of `ℓ`. -/
theorem droRisk_zero_eq_of_polish {ι E : Type*} [Fintype ι] [Nonempty ι]
    [PseudoMetricSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {Ξ : Set E} {ξHat : ι → E} (hξ : ∀ i, ξHat i ∈ Ξ) (ℓ : E → ℝ) :
    droRisk Ξ (liftedEmpMeasure ξHat) 0 ℓ = empRisk ℓ ξHat := by
  let _ := isProbabilityMeasure_liftedEmpMeasure ξHat
  have hball : droBall Ξ (liftedEmpMeasure ξHat) 0 = {liftedEmpMeasure ξHat} :=
    ChanceConstrained.wassersteinAmbiguityBall_zero_eq_singleton 1 Ξ _ one_ne_zero
      (liftedEmpMeasure_compl_eq_zero hξ)
  rw [droRisk_def, hball, Set.image_singleton, csSup_singleton,
    empRisk_eq_trueRisk_liftedEmpMeasure]

/-- Specialization of `droRisk_zero_eq_of_polish` to `LiftedSpace K` (witnessing `PolishSpace`,
`BorelSpace`, and `MeasurableSpace` synthesis on `LiftedSpace K`). -/
theorem droRisk_liftedSpace_zero_eq {ι : Type*} [Fintype ι] [Nonempty ι] {K : ℕ}
    {Ξ : Set (LiftedSpace K)} {ξHat : ι → LiftedSpace K} (hξ : ∀ i, ξHat i ∈ Ξ)
    (ℓ : LiftedSpace K → ℝ) :
    droRisk Ξ (liftedEmpMeasure ξHat) 0 ℓ = empRisk ℓ ξHat :=
  droRisk_zero_eq_of_polish hξ ℓ

/-- Closed bounded subsets of `P.xiSet` are compact in `LiftedSpace K` (witnessing
`ProperSpace (LiftedSpace K)`). -/
theorem PepProgram.isCompact_xiSet_inter_closedBall {K M : ℕ} (P : PepProgram K M)
    (ξ₀ : LiftedSpace K) (r : ℝ) :
    IsCompact (P.xiSet ∩ Metric.closedBall ξ₀ r) :=
  (isCompact_closedBall ξ₀ r).of_isClosed_subset
    (P.isClosed_xiSet.inter Metric.isClosed_closedBall) Set.inter_subset_right

/-- Support characterization of `droBall` on `P.xiSet` in `LiftedSpace K` (witnessing
`SecondCountableTopology` and `OpensMeasurableSpace` on `LiftedSpace K`). -/
theorem PepProgram.mem_droBall_xiSet_iff_support_subset {K M : ℕ} (P : PepProgram K M)
    {P0 Q : Measure (LiftedSpace K)} {ε : ℝ} :
    Q ∈ droBall P.xiSet P0 ε ↔
      IsProbabilityMeasure Q ∧ Q.support ⊆ P.xiSet ∧
        TauCeti.wassersteinEDist 1 Q P0 ≤ ENNReal.ofReal ε :=
  mem_droBall_iff_support_subset P.isClosed_xiSet

end DRO

/-! ### 6. Non-vacuity witnesses -/

section Witnesses

/-- Non-vacuity witness for `ProblemInstance d`: `x ↦ ‖x‖² / 2` with minimizer `0`. -/
noncomputable def quadProblemInstance (d : ℕ) (x0 : EuclideanSpace ℝ (Fin d)) :
    ProblemInstance d where
  obj x := ((‖x‖ ^ 2 / 2 : ℝ) : EReal)
  x0 := x0
  xStar := 0
  isProper := ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩
  convexEpi := by
    have hconv : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2 / 2) := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      have hnorm : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := (norm_add_le _ _).trans_eq <| by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      have hsq : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
        nlinarith [sq_nonneg (‖x‖ - ‖y‖), mul_nonneg ha hb]
      have hsq' : ‖a • x + b • y‖ ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hsq
      simp only [smul_eq_mul]; linarith
    convert hconv.convex_epigraph using 1; ext ⟨x, r⟩; simp [EReal.coe_le_coe_iff]
  lsc := (continuous_coe_real_ereal.comp (by fun_prop :
    Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2 / 2)).lowerSemicontinuous
  isMin := by
    rw [isMinOn_univ_iff]; intro x
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      EReal.coe_zero, EReal.coe_nonneg]
    positivity

/-- Non-vacuity witness for `IsFirstOrderAlg`: the proximal point sequence
`k ↦ (proximalOp z.obj τ)^[k + 1] z.x0` satisfies `IsFirstOrderAlg` for `0 < τ`. -/
theorem isFirstOrderAlg_proximalPoint (d : ℕ) :
    IsFirstOrderAlg (Θ := {r : ℝ≥0 // 0 < r}) (d := d)
      (fun τ z k ↦ (VariationalAnalysis.proximalOp z.obj τ.1)^[k + 1] z.x0) := by
  intro τ z
  let u : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦
    (VariationalAnalysis.proximalOp z.obj τ.1)^[k] z.x0
  let g : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦ (τ.1 : ℝ)⁻¹ • (u k - u (k + 1))
  refine ⟨g, fun i ↦ ?_, fun k ↦ ?_⟩
  · dsimp only [g]
    change (τ.1 : ℝ)⁻¹ • (u i - u (i + 1)) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) z.obj (u (i + 1))
    rw [show u (i + 1) = VariationalAnalysis.proximalOp z.obj τ.1 (u i) from
      Function.iterate_succ_apply' _ i z.x0]
    exact VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential
      z.isProper z.convexEpi z.lsc τ.2 (u i)
  · change u (k + 1) - z.x0 ∈ Submodule.span ℝ (Set.image g {i | i ≤ k})
    induction k with
    | zero =>
        have h0 := proximalOp_sub_mem_span_subdifferential z τ.2 (xPrev := u 0) (S := ∅)
          (by simp [u])
        have himg : Set.image g {i | i ≤ 0} = insert (g 0) ∅ := by ext v; simp
        rw [himg]; simpa [u, g, Function.iterate_succ_apply'] using h0.2
    | succ k ih =>
        have hstep := proximalOp_sub_mem_span_subdifferential z τ.2
          (xPrev := u (k + 1)) (S := Set.image g {i | i ≤ k}) ih
        have hs : ({i : ℕ | i ≤ k + 1} : Set ℕ) = insert (k + 1) {i | i ≤ k} := by
          ext i; simp [Nat.le_succ_iff, or_comm]
        rw [hs, Set.image_insert_eq]
        simpa [u, g, Function.iterate_succ_apply'] using hstep.2

/-- Non-vacuity witness for `PepProgram`: a `K = 0, M = 1` program with nonempty `P.xiSet`. -/
theorem exists_mem_xiSet_pepProgram :
    ∃ (P : PepProgram 0 1) (ξ : LiftedSpace 0), ξ ∈ P.xiSet ∧ P.obj ξ = 1 := by
  let I₂ : Matrix.SymmFrobenius (Fin 2) :=
    Matrix.SymmFrobenius.ofIsSymm (1 : Matrix (Fin 2) (Fin 2) ℝ) Matrix.isSymm_one
  let e₀ : EuclideanSpace ℝ (Fin 1) := !₂[1]
  let P : PepProgram 0 1 :=
    { Aobj := 0, bobj := e₀, A0 := I₂, b0 := 0, c0 := -2, A := fun _ ↦ 0, b := fun _ ↦ -e₀ }
  let ξ : LiftedSpace 0 := WithLp.toLp 2 (I₂, e₀)
  refine ⟨P, ξ, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [ProperCone.mem_psdCone_iff]
    change (I₂.toMatrix).PosSemidef
    rw [Matrix.SymmFrobenius.toMatrix_ofIsSymm]
    exact Matrix.PosSemidef.one
  · rw [ProperCone.mem_nonnegOrthant_iff]; intro m; fin_cases m
    rw [PepProgram.lmi_apply, PepProgram.cLmi, liftedSpace_inner_eq_trace_dotProduct]
    dsimp only [P, ξ, e₀]; simp [dotProduct]
  · rw [PepProgram.cInit, liftedSpace_inner_eq_trace_dotProduct]
    dsimp only [P, ξ, I₂]; simp [Matrix.SymmFrobenius.toMatrix_ofIsSymm, dotProduct]
  · rw [PepProgram.obj_apply, PepProgram.cObj, liftedSpace_inner_eq_trace_dotProduct]
    dsimp only [P, ξ, e₀]; simp [dotProduct]

end Witnesses

end Papers.arxiv_2605_06585

end
