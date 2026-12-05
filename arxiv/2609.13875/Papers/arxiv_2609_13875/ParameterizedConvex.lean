module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Zhu, Joschka Boedecker, "Generation of
   Custom Solvers in Rust for Convex Optimization", arXiv:2609.13875v1,
   https://arxiv.org/abs/2609.13875v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.ProperCone
public import Mathlib.Analysis.Convex.Extrema

/-!
# Parameterized Convex Optimization, Canonical Cone QPs, and Affine-Solve-Affine Canonicalization

This module develops the mathematical foundations of parameterized convex optimization problem
families, Clarabel canonical quadratic cone programs, and offline-to-runtime affine-solve-affine
canonicalization under standard Lean axioms:

1. **Parameterized convex optimization problem families**: `Optimization.ParamOptFamily` represents
   parameterized problems over variable $x \in \mathbb{R}^n$ and parameter $\omega \in \mathbb{R}^k$
   with objective $f_0(x; \omega)$, inequality constraints $f_i(x; \omega) \le 0$, and equality
   constraints $h_j(x; \omega) = 0$. Under instance and family convexity
   (`Optimization.ParamOptFamily.IsConvexInstance`, `Optimization.ParamOptFamily.IsConvexFamily`),
   feasible and optimal sets are convex and local minimizers are globally optimal, witnessed on the
   two-dimensional shifted-norm box-and-simplex family
   `Optimization.ParamOptFamily.shiftedNormBoxFamily`.
2. **Clarabel canonical quadratic cone programs**: `Optimization.QuadraticConeProgram` represents
   conic quadratic programs minimizing $\frac{1}{2} \tilde{x}^\top P \tilde{x} + q^\top \tilde{x}$
   subject to $A \tilde{x} + s = b$ and $s \in \mathcal{K}$ for a proper cone $\mathcal{K} \subseteq
   S$. It carries a real module structure (`Optimization.QuadraticConeProgram.equivProd`) and
   componentwise affine parameterization (`Optimization.QuadraticConeProgram.mkAffineMap`), with
   closed convex feasible sets, positive semidefinite objective convexity, conic KKT optimality
   sufficiency, compact attainment, and unique optimality under positive definiteness.
3. **Homogeneous coordinates and the affine-solve-affine workflow**: `Optimization.homogAugment`,
   `Optimization.homogMatrixAffineMap`, and `Optimization.affineMapEquivHomogMatrix` establish the
   linear isomorphism between affine maps on Euclidean spaces and homogeneous block matrices acting
   on $[\omega; 1]$ and $[\tilde{x}^\star; 1]$. Exact conic reductions
   (`Optimization.ConeQPReduction`, `Optimization.ConeQPReduction.IsExact`) and parameterized
   affine canonicalizers (`Optimization.AffineCanonicalizer`,
   `Optimization.AffineCanonicalizer.IsExactAt`, `Optimization.AffineCanonicalizer.IsExactFamily`)
   transfer feasibility, extended-real optimal values, and optimal solutions, instantiated on the
   variable-split canonicalizer `Optimization.shiftedNormBoxCanonicalizer`.

## Main declarations

- **Parameterized convex problem families**: `Optimization.ParamOptFamily`,
  `Optimization.ParamOptFamily.feasibleSet`, `Optimization.ParamOptFamily.optimalSet`,
  `Optimization.ParamOptFamily.optVal`, `Optimization.ParamOptFamily.IsConvexInstance`,
  `Optimization.ParamOptFamily.IsConvexFamily`,
  `Optimization.ParamOptFamily.IsConvexInstance.convex_feasibleSet`,
  `Optimization.ParamOptFamily.IsConvexInstance.convexOn_feasibleSet`,
  `Optimization.ParamOptFamily.IsConvexInstance.convex_optimalSet`,
  `Optimization.ParamOptFamily.IsConvexInstance.isMinOn_of_isLocalMinOn`,
  `Optimization.ParamOptFamily.IsConvexFamily.convex_feasibleSet`,
  `Optimization.ParamOptFamily.IsConvexFamily.convexOn_feasibleSet`,
  `Optimization.ParamOptFamily.IsConvexFamily.convex_optimalSet`,
  `Optimization.ParamOptFamily.IsConvexFamily.isMinOn_of_isLocalMinOn`,
  `Optimization.ParamOptFamily.shiftedNormBoxFamily`,
  `Optimization.ParamOptFamily.isConvexFamily_shiftedNormBoxFamily`,
  `Optimization.ParamOptFamily.mem_optimalSet_shiftedNormBoxFamily_unitFirst`.
- **Canonical quadratic cone programs**: `Optimization.QuadraticConeProgram`,
  `Optimization.QuadraticConeProgram.equivProd`, `Optimization.QuadraticConeProgram.mkAffineMap`,
  `Optimization.QuadraticConeProgram.evalObj`, `Optimization.QuadraticConeProgram.IsSlackFeasible`,
  `Optimization.QuadraticConeProgram.feasibleSet`, `Optimization.QuadraticConeProgram.IsOptimal`,
  `Optimization.QuadraticConeProgram.optVal`,
  `Optimization.QuadraticConeProgram.convex_feasibleSet`,
  `Optimization.QuadraticConeProgram.isClosed_feasibleSet`,
  `Optimization.QuadraticConeProgram.continuous_evalObj`,
  `Optimization.QuadraticConeProgram.evalObj_sub_evalObj_of_isSymm`,
  `Optimization.QuadraticConeProgram.convexOn_evalObj_of_posSemidef`,
  `Optimization.QuadraticConeProgram.strictConvexOn_evalObj_of_posDef`,
  `Optimization.QuadraticConeProgram.isOptimal_of_kkt`,
  `Optimization.QuadraticConeProgram.exists_isOptimal_of_isCompact`,
  `Optimization.QuadraticConeProgram.existsUnique_isOptimal_of_posDef`.
- **Homogeneous coordinates and affine-solve-affine canonicalization**:
  `Optimization.homogAugment`, `Optimization.homogMatrixAffineMap`,
  `Optimization.affineMapEquivHomogMatrix`, `Optimization.ConeQPReduction`,
  `Optimization.ConeQPReduction.IsExact`,
  `Optimization.ConeQPReduction.IsExact.feasible_nonempty_iff`,
  `Optimization.ConeQPReduction.IsExact.optVal_eq`,
  `Optimization.ConeQPReduction.IsExact.extract_mem_and_isMinOn`,
  `Optimization.ConeQPReduction.IsExact.isOptimal_lift_of_isMinOn`,
  `Optimization.ConeQPReduction.IsExact.exists_isMinOn_iff`,
  `Optimization.AffineCanonicalizer`, `Optimization.AffineCanonicalizer.toReduction`,
  `Optimization.AffineCanonicalizer.IsExactAt`, `Optimization.AffineCanonicalizer.IsExactFamily`,
  `Optimization.AffineCanonicalizer.IsExactFamily.feasible_nonempty_iff`,
  `Optimization.AffineCanonicalizer.IsExactFamily.optVal_eq`,
  `Optimization.AffineCanonicalizer.IsExactFamily.extract_mem_and_isMinOn`,
  `Optimization.AffineCanonicalizer.IsExactFamily.isOptimal_lift_of_isMinOn`,
  `Optimization.AffineCanonicalizer.IsExactFamily.exists_isMinOn_iff`,
  `Optimization.AffineCanonicalizer.IsExactFamily.homog_extract_mem_optimalSet`,
  `Optimization.shiftedNormBoxCone`, `Optimization.shiftedNormBoxCanonicalizer`,
  `Optimization.isExactFamily_shiftedNormBoxCanonicalizer`,
  `Optimization.isOptimal_shiftedNormBoxCanonicalizer_unitFirst`.

## Source correspondence

Formalizes the mathematical formulations and canonicalization workflow of Hao Zhu and Joschka
Boedecker, *Generation of Custom Solvers in Rust for Convex Optimization*,
`article.tex` (`arXiv:2609.13875v1`):

- `\label{prob:param_cp}` (§1, parameterized convex optimization problem families, problem
  instances, convex objectives/inequalities, and affine equalities): `Optimization.ParamOptFamily`
  and its convexity, global-optimality, and `Fin 2` witness API.
- `\label{sec:cgr}`, `\label{sec:quad_cone_prob}`, `\label{prob:cone_qp}` (§2.1, Clarabel canonical
  quadratic cone programs): `Optimization.QuadraticConeProgram` and its module, affine-map, PSD
  convexity, conic KKT sufficiency, and attainment API.
- `\label{sec:cgr}` (§2.2, affine-solve-affine workflow $\tilde{\omega} = F[\omega; 1]$ and
  $x^\star = G[\tilde{x}^\star; 1]$): `Optimization.homogAugment`,
  `Optimization.homogMatrixAffineMap`, `Optimization.affineMapEquivHomogMatrix`,
  `Optimization.ConeQPReduction`, `Optimization.AffineCanonicalizer`, and
  `Optimization.shiftedNormBoxCanonicalizer`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2609_13875

namespace Optimization

/-! ### 1. Parameterized convex optimization problem families -/

/-- A parameterized optimization problem family over decision variable `x ∈ ℝⁿ` and parameter
`ω ∈ ℝᵏ`, with objective `f₀(x; ω)`, `m` inequality constraints `fᵢ(x; ω) ≤ 0`, and `p` equality
constraints `hⱼ(x; ω) = 0`. -/
@[ext]
structure ParamOptFamily (n k : Type*) [Fintype n] [Fintype k] (m p : ℕ) where
  /-- Objective function `f₀(x; ω)`. -/
  f₀ : EuclideanSpace ℝ n → EuclideanSpace ℝ k → ℝ
  /-- Inequality constraint functions `fᵢ(x; ω) ≤ 0` for `i : Fin m`. -/
  f : Fin m → EuclideanSpace ℝ n → EuclideanSpace ℝ k → ℝ
  /-- Equality constraint functions `hⱼ(x; ω) = 0` for `j : Fin p`. -/
  h : Fin p → EuclideanSpace ℝ n → EuclideanSpace ℝ k → ℝ

namespace ParamOptFamily

section Basic
variable {n k : Type*} [Fintype n] [Fintype k] {m p : ℕ}

/-- The feasible set `{x ∈ ℝⁿ | (∀ i, fᵢ(x; ω) ≤ 0) ∧ (∀ j, hⱼ(x; ω) = 0)}` of `P` at `ω`. -/
def feasibleSet (P : ParamOptFamily n k m p) (ω : EuclideanSpace ℝ k) : Set (EuclideanSpace ℝ n) :=
  {x | (∀ i, P.f i x ω ≤ 0) ∧ (∀ j, P.h j x ω = 0)}

/-- Definitional set equality for `Optimization.ParamOptFamily.feasibleSet`. -/
lemma feasibleSet_def (P : ParamOptFamily n k m p) (ω : EuclideanSpace ℝ k) :
    P.feasibleSet ω = {x | (∀ i, P.f i x ω ≤ 0) ∧ (∀ j, P.h j x ω = 0)} := rfl

@[simp, grind =] lemma mem_feasibleSet_iff {P : ParamOptFamily n k m p} {ω : EuclideanSpace ℝ k}
    {x : EuclideanSpace ℝ n} :
    x ∈ P.feasibleSet ω ↔ (∀ i, P.f i x ω ≤ 0) ∧ (∀ j, P.h j x ω = 0) := .rfl

/-- The set of globally optimal solutions
`{x ∈ feasibleSet ω | IsMinOn (f₀(·; ω)) (feasibleSet ω) x}` of `P` at parameter `ω`. -/
def optimalSet (P : ParamOptFamily n k m p) (ω : EuclideanSpace ℝ k) : Set (EuclideanSpace ℝ n) :=
  {x | x ∈ P.feasibleSet ω ∧ IsMinOn (fun y ↦ P.f₀ y ω) (P.feasibleSet ω) x}

/-- Definitional set equality for `Optimization.ParamOptFamily.optimalSet`. -/
lemma optimalSet_def (P : ParamOptFamily n k m p) (ω : EuclideanSpace ℝ k) :
    P.optimalSet ω = {x | x ∈ P.feasibleSet ω ∧ IsMinOn (fun y ↦ P.f₀ y ω) (P.feasibleSet ω) x} :=
  rfl

@[simp, grind =] lemma mem_optimalSet_iff {P : ParamOptFamily n k m p} {ω : EuclideanSpace ℝ k}
    {x : EuclideanSpace ℝ n} :
    x ∈ P.optimalSet ω ↔
      x ∈ P.feasibleSet ω ∧ IsMinOn (fun y ↦ P.f₀ y ω) (P.feasibleSet ω) x := .rfl

/-- Every optimal solution of `P` at parameter `ω` is feasible at `ω`. -/
theorem optimalSet_subset_feasibleSet (P : ParamOptFamily n k m p) (ω : EuclideanSpace ℝ k) :
    P.optimalSet ω ⊆ P.feasibleSet ω := fun _ hx ↦ hx.1

/-- Extended-real optimal objective value `inf_{x ∈ feasibleSet ω} f₀(x; ω)` in `EReal` (`⊤` when
`P.feasibleSet ω` is empty). -/
noncomputable def optVal (P : ParamOptFamily n k m p) (ω : EuclideanSpace ℝ k) : EReal :=
  sInf ((fun x ↦ (P.f₀ x ω : EReal)) '' P.feasibleSet ω)

/-- Definitional `sInf` formula for `Optimization.ParamOptFamily.optVal`. -/
lemma optVal_def (P : ParamOptFamily n k m p) (ω : EuclideanSpace ℝ k) :
    P.optVal ω = sInf ((fun x ↦ (P.f₀ x ω : EReal)) '' P.feasibleSet ω) := rfl

/-- Universal lower-bound characterization of `Optimization.ParamOptFamily.optVal`. -/
theorem le_optVal_iff {P : ParamOptFamily n k m p} {ω : EuclideanSpace ℝ k} {v : EReal} :
    v ≤ P.optVal ω ↔ ∀ x ∈ P.feasibleSet ω, v ≤ (P.f₀ x ω : EReal) := by
  rw [optVal_def, le_sInf_iff, Set.forall_mem_image]

/-- Every feasible point at `ω` upper-bounds `P.optVal ω`. -/
theorem optVal_le_of_mem {P : ParamOptFamily n k m p} {ω : EuclideanSpace ℝ k}
    {x : EuclideanSpace ℝ n} (hx : x ∈ P.feasibleSet ω) :
    P.optVal ω ≤ (P.f₀ x ω : EReal) := sInf_le ⟨x, hx, rfl⟩

/-- An instance of `P` at parameter `ω` is convex if `x ↦ f₀(x; ω)` and every `x ↦ fᵢ(x; ω)` are
convex on `ℝⁿ` and every `x ↦ hⱼ(x; ω)` is represented by a real affine functional on `ℝⁿ`. -/
def IsConvexInstance (P : ParamOptFamily n k m p) (ω : EuclideanSpace ℝ k) : Prop :=
  ConvexOn ℝ Set.univ (fun x ↦ P.f₀ x ω) ∧ (∀ i, ConvexOn ℝ Set.univ (fun x ↦ P.f i x ω)) ∧
    (∀ j, ∃ L : EuclideanSpace ℝ n →ᵃ[ℝ] ℝ, ∀ x, P.h j x ω = L x)

/-- Definitional equality for `Optimization.ParamOptFamily.IsConvexInstance`. -/
lemma isConvexInstance_def (P : ParamOptFamily n k m p) (ω : EuclideanSpace ℝ k) :
    P.IsConvexInstance ω =
      (ConvexOn ℝ Set.univ (fun x ↦ P.f₀ x ω) ∧ (∀ i, ConvexOn ℝ Set.univ (fun x ↦ P.f i x ω)) ∧
        (∀ j, ∃ L : EuclideanSpace ℝ n →ᵃ[ℝ] ℝ, ∀ x, P.h j x ω = L x)) := rfl

@[simp, grind =] lemma isConvexInstance_iff {P : ParamOptFamily n k m p}
    {ω : EuclideanSpace ℝ k} :
    P.IsConvexInstance ω ↔
      ConvexOn ℝ Set.univ (fun x ↦ P.f₀ x ω) ∧ (∀ i, ConvexOn ℝ Set.univ (fun x ↦ P.f i x ω)) ∧
        (∀ j, ∃ L : EuclideanSpace ℝ n →ᵃ[ℝ] ℝ, ∀ x, P.h j x ω = L x) := .rfl

/-- A parameterized optimization problem family `P` is convex if every instance `ω ∈ ℝᵏ` is
convex. -/
def IsConvexFamily (P : ParamOptFamily n k m p) : Prop := ∀ ω, P.IsConvexInstance ω

/-- Definitional equality for `Optimization.ParamOptFamily.IsConvexFamily`. -/
lemma isConvexFamily_def (P : ParamOptFamily n k m p) :
    P.IsConvexFamily = ∀ ω, P.IsConvexInstance ω := rfl

@[simp, grind =] lemma isConvexFamily_iff {P : ParamOptFamily n k m p} :
    P.IsConvexFamily ↔ ∀ ω, P.IsConvexInstance ω := .rfl

/-- Unpacks `IsConvexFamily` at a specific parameter vector `ω`. -/
theorem IsConvexFamily.isConvexInstance {P : ParamOptFamily n k m p} (hP : P.IsConvexFamily)
    (ω : EuclideanSpace ℝ k) : P.IsConvexInstance ω := hP ω

/-- For a convex problem instance, the feasible set `P.feasibleSet ω` is convex. -/
theorem IsConvexInstance.convex_feasibleSet {P : ParamOptFamily n k m p} {ω : EuclideanSpace ℝ k}
    (hP : P.IsConvexInstance ω) : Convex ℝ (P.feasibleSet ω) := by
  rintro x ⟨hxf, hxh⟩ y ⟨hyf, hyh⟩ a b ha hb hab
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · calc
      P.f i (a • x + b • y) ω ≤ a * P.f i x ω + b * P.f i y ω :=
        (hP.2.1 i).2 trivial trivial ha hb hab
      _ ≤ a * 0 + b * 0 :=
        add_le_add (mul_le_mul_of_nonneg_left (hxf i) ha) (mul_le_mul_of_nonneg_left (hyf i) hb)
      _ = 0 := by ring
  · obtain ⟨L, hL⟩ := hP.2.2 j
    have hline : a • x + b • y = AffineMap.lineMap x y b := by
      rw [AffineMap.lineMap_apply_module, eq_sub_of_add_eq hab]
    rw [hL, hline, L.apply_lineMap, AffineMap.lineMap_apply_module, ← hL x, ← hL y, hxh j, hyh j]
    simp

/-- For a convex problem instance, the objective `x ↦ P.f₀ x ω` is convex on `P.feasibleSet ω`. -/
theorem IsConvexInstance.convexOn_feasibleSet {P : ParamOptFamily n k m p} {ω : EuclideanSpace ℝ k}
    (hP : P.IsConvexInstance ω) : ConvexOn ℝ (P.feasibleSet ω) (fun x ↦ P.f₀ x ω) :=
  hP.1.subset (Set.subset_univ _) hP.convex_feasibleSet

/-- For a convex problem instance, the set of global minimizers `P.optimalSet ω` is convex. -/
theorem IsConvexInstance.convex_optimalSet {P : ParamOptFamily n k m p} {ω : EuclideanSpace ℝ k}
    (hP : P.IsConvexInstance ω) : Convex ℝ (P.optimalSet ω) := by
  rintro x ⟨hx_feas, hx_min⟩ y ⟨hy_feas, hy_min⟩ a b ha hb hab
  refine ⟨hP.convex_feasibleSet hx_feas hy_feas ha hb hab, fun z hz ↦ ?_⟩
  calc
    P.f₀ (a • x + b • y) ω ≤ a * P.f₀ x ω + b * P.f₀ y ω := hP.1.2 trivial trivial ha hb hab
    _ ≤ a * P.f₀ z ω + b * P.f₀ z ω :=
      add_le_add (mul_le_mul_of_nonneg_left (hx_min hz) ha)
        (mul_le_mul_of_nonneg_left (hy_min hz) hb)
    _ = P.f₀ z ω := by rw [← add_mul, hab, one_mul]

/-- For a convex problem instance, every local minimizer on `P.feasibleSet ω` is a global minimizer
on `P.feasibleSet ω`. -/
theorem IsConvexInstance.isMinOn_of_isLocalMinOn {P : ParamOptFamily n k m p}
    {ω : EuclideanSpace ℝ k} (hP : P.IsConvexInstance ω) {x : EuclideanSpace ℝ n}
    (hx : x ∈ P.feasibleSet ω) (hloc : IsLocalMinOn (fun y ↦ P.f₀ y ω) (P.feasibleSet ω) x) :
    IsMinOn (fun y ↦ P.f₀ y ω) (P.feasibleSet ω) x :=
  IsMinOn.of_isLocalMinOn_of_convexOn hx hloc hP.convexOn_feasibleSet

/-- For a convex problem family, the feasible set at every parameter `ω` is convex. -/
theorem IsConvexFamily.convex_feasibleSet {P : ParamOptFamily n k m p} (hP : P.IsConvexFamily)
    (ω : EuclideanSpace ℝ k) : Convex ℝ (P.feasibleSet ω) := (hP ω).convex_feasibleSet

/-- For a convex problem family, the objective is convex on `P.feasibleSet ω` for every `ω`. -/
theorem IsConvexFamily.convexOn_feasibleSet {P : ParamOptFamily n k m p} (hP : P.IsConvexFamily)
    (ω : EuclideanSpace ℝ k) : ConvexOn ℝ (P.feasibleSet ω) (fun x ↦ P.f₀ x ω) :=
  (hP ω).convexOn_feasibleSet

/-- For a convex problem family, the optimal solution set at every parameter `ω` is convex. -/
theorem IsConvexFamily.convex_optimalSet {P : ParamOptFamily n k m p} (hP : P.IsConvexFamily)
    (ω : EuclideanSpace ℝ k) : Convex ℝ (P.optimalSet ω) := (hP ω).convex_optimalSet

/-- For a convex problem family, every local minimizer on `P.feasibleSet ω` is globally optimal. -/
theorem IsConvexFamily.isMinOn_of_isLocalMinOn {P : ParamOptFamily n k m p}
    (hP : P.IsConvexFamily) {ω : EuclideanSpace ℝ k} {x : EuclideanSpace ℝ n}
    (hx : x ∈ P.feasibleSet ω) (hloc : IsLocalMinOn (fun y ↦ P.f₀ y ω) (P.feasibleSet ω) x) :
    IsMinOn (fun y ↦ P.f₀ y ω) (P.feasibleSet ω) x := (hP ω).isMinOn_of_isLocalMinOn hx hloc

end Basic

section ShiftedNormBoxWitness

private lemma convexOn_univ_of_affine {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : E →ᵃ[ℝ] ℝ) : ConvexOn ℝ Set.univ L := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hline : a • x + b • y = AffineMap.lineMap x y b := by
    rw [AffineMap.lineMap_apply_module, eq_sub_of_add_eq hab]
  rw [hline, L.apply_lineMap, AffineMap.lineMap_apply_module, eq_sub_of_add_eq hab]

private def coordAffine (i : Fin 2) (c s : ℝ) : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ where
  toFun x := c * x.ofLp i + s
  linear :=
    { toFun := fun x ↦ c * x.ofLp i
      map_add' := fun x y ↦ by simp [mul_add]
      map_smul' := fun r x ↦ by simp [mul_left_comm] }
  map_vadd' p v := by
    change c * (v + p).ofLp i + s = c * v.ofLp i + (c * p.ofLp i + s)
    simp only [WithLp.ofLp_add, Pi.add_apply]; ring

private def sumSubOneAffine : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ where
  toFun x := x.ofLp 0 + x.ofLp 1 - 1
  linear :=
    { toFun := fun x ↦ x.ofLp 0 + x.ofLp 1
      map_add' := fun x y ↦ by simp [add_add_add_comm]
      map_smul' := fun r x ↦ by simp [mul_add] }
  map_vadd' p v := by
    change (v + p).ofLp 0 + (v + p).ofLp 1 - 1 =
      (v.ofLp 0 + v.ofLp 1) + (p.ofLp 0 + p.ofLp 1 - 1)
    simp only [WithLp.ofLp_add, Pi.add_apply]; ring

/-- Concrete two-dimensional parameterized convex problem family minimizing `(1/2) ‖x - ω‖₂²` over
`x ∈ ℝ²` subject to the four box constraints `0 ≤ x₀ ≤ 1`, `0 ≤ x₁ ≤ 1` and the simplex equality
constraint `x₀ + x₁ - 1 = 0`. -/
noncomputable def shiftedNormBoxFamily : ParamOptFamily (Fin 2) (Fin 2) 4 1 where
  f₀ x ω := (1 / 2 : ℝ) * ‖x - ω‖ ^ 2
  f i x _ := match i with
    | ⟨0, _⟩ => -x.ofLp 0 | ⟨1, _⟩ => x.ofLp 0 - 1 | ⟨2, _⟩ => -x.ofLp 1 | ⟨3, _⟩ => x.ofLp 1 - 1
  h _ x _ := x.ofLp 0 + x.ofLp 1 - 1

/-- Definitional objective formula for `Optimization.ParamOptFamily.shiftedNormBoxFamily`. -/
lemma shiftedNormBoxFamily_f₀ (x ω : EuclideanSpace ℝ (Fin 2)) :
    shiftedNormBoxFamily.f₀ x ω = (1 / 2 : ℝ) * ‖x - ω‖ ^ 2 := rfl

/-- Characterization of feasibility in `Optimization.ParamOptFamily.shiftedNormBoxFamily`. -/
theorem mem_feasibleSet_shiftedNormBoxFamily_iff {ω x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ shiftedNormBoxFamily.feasibleSet ω ↔
      0 ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ 1 ∧ 0 ≤ x.ofLp 1 ∧ x.ofLp 1 ≤ 1 ∧
        x.ofLp 0 + x.ofLp 1 = 1 := by
  rw [mem_feasibleSet_iff]
  refine ⟨fun ⟨hf, hh⟩ ↦ ?_, fun ⟨hx0, hx01, hx1, hx11, hsum⟩ ↦ ⟨fun i ↦ ?_, fun j ↦ ?_⟩⟩
  · have h0 := hf ⟨0, by decide⟩; have h1 := hf ⟨1, by decide⟩
    have h2 := hf ⟨2, by decide⟩; have h3 := hf ⟨3, by decide⟩; have heq := hh ⟨0, by decide⟩
    dsimp [shiftedNormBoxFamily] at h0 h1 h2 h3 heq
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · fin_cases i <;> dsimp [shiftedNormBoxFamily] <;> linarith
  · fin_cases j; dsimp [shiftedNormBoxFamily]; linarith

/-- `Optimization.ParamOptFamily.shiftedNormBoxFamily` is a convex optimization problem family. -/
theorem isConvexFamily_shiftedNormBoxFamily : shiftedNormBoxFamily.IsConvexFamily := by
  intro ω
  refine ⟨⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩, fun i ↦ ?_, fun j ↦ ?_⟩
  · change (1 / 2 : ℝ) * ‖a • x + b • y - ω‖ ^ 2 ≤
      a * ((1 / 2 : ℝ) * ‖x - ω‖ ^ 2) + b * ((1 / 2 : ℝ) * ‖y - ω‖ ^ 2)
    have hdecomp : a • x + b • y - ω = a • (x - ω) + b • (y - ω) := by
      calc
        a • x + b • y - ω = a • x + b • y - (a + b) • ω := by rw [hab, one_smul]
        _ = a • (x - ω) + b • (y - ω) := by module
    have htri : ‖a • (x - ω) + b • (y - ω)‖ ≤ a * ‖x - ω‖ + b * ‖y - ω‖ := by
      calc
        ‖a • (x - ω) + b • (y - ω)‖ ≤ ‖a • (x - ω)‖ + ‖b • (y - ω)‖ := norm_add_le _ _
        _ = a * ‖x - ω‖ + b * ‖y - ω‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hsq₁ : ‖a • (x - ω) + b • (y - ω)‖ ^ 2 ≤ (a * ‖x - ω‖ + b * ‖y - ω‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hdiff : 0 ≤ a * b * (‖x - ω‖ - ‖y - ω‖) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    have hid : a * ‖x - ω‖ ^ 2 + b * ‖y - ω‖ ^ 2 - (a * ‖x - ω‖ + b * ‖y - ω‖) ^ 2 =
        a * b * (‖x - ω‖ - ‖y - ω‖) ^ 2 := by
      calc
        a * ‖x - ω‖ ^ 2 + b * ‖y - ω‖ ^ 2 - (a * ‖x - ω‖ + b * ‖y - ω‖) ^ 2
          = a * (a + b) * ‖x - ω‖ ^ 2 + b * (a + b) * ‖y - ω‖ ^ 2 -
              (a * ‖x - ω‖ + b * ‖y - ω‖) ^ 2 := by rw [hab]; ring
        _ = a * b * (‖x - ω‖ - ‖y - ω‖) ^ 2 := by ring
    rw [hdecomp]; linarith
  · fin_cases i
    · simpa [shiftedNormBoxFamily, coordAffine] using convexOn_univ_of_affine (coordAffine 0 (-1) 0)
    · simpa [shiftedNormBoxFamily, coordAffine, sub_eq_add_neg] using
        convexOn_univ_of_affine (coordAffine 0 1 (-1))
    · simpa [shiftedNormBoxFamily, coordAffine] using convexOn_univ_of_affine (coordAffine 1 (-1) 0)
    · simpa [shiftedNormBoxFamily, coordAffine, sub_eq_add_neg] using
        convexOn_univ_of_affine (coordAffine 1 1 (-1))
  · fin_cases j; exact ⟨sumSubOneAffine, fun _ ↦ rfl⟩

/-- The feasible set of `Optimization.ParamOptFamily.shiftedNormBoxFamily` is nonempty at every
parameter `ω`, containing the midpoint `!₂[1/2, 1/2]`. -/
theorem feasibleSet_shiftedNormBoxFamily_nonempty (ω : EuclideanSpace ℝ (Fin 2)) :
    (shiftedNormBoxFamily.feasibleSet ω).Nonempty := by
  refine ⟨!₂[(1 / 2 : ℝ), (1 / 2 : ℝ)], ?_⟩
  rw [mem_feasibleSet_shiftedNormBoxFamily_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

/-- At parameter `ω = !₂[1, 0]`, the corner `!₂[1, 0]` is globally optimal for
`Optimization.ParamOptFamily.shiftedNormBoxFamily`. -/
theorem mem_optimalSet_shiftedNormBoxFamily_unitFirst :
    (!₂[(1 : ℝ), (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) ∈
      shiftedNormBoxFamily.optimalSet !₂[(1 : ℝ), (0 : ℝ)] := by
  rw [mem_optimalSet_iff]
  refine ⟨by rw [mem_feasibleSet_shiftedNormBoxFamily_iff]; simp, fun y _ ↦ ?_⟩
  change (1 / 2 : ℝ) * ‖(!₂[(1 : ℝ), (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) - !₂[1, 0]‖ ^ 2 ≤
    (1 / 2 : ℝ) * ‖y - !₂[1, 0]‖ ^ 2
  rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]; positivity

end ShiftedNormBoxWitness

end ParamOptFamily

/-! ### 2. Clarabel canonical quadratic cone programs -/

/-- Canonical Clarabel quadratic cone program data `(P, q, A, b)` over decision variable space
`EuclideanSpace ℝ n` and slack inner product space `S`, representing
`minimize (1/2) xᵀ P x + qᵀ x` subject to `A x + s = b` and `s ∈ K`. -/
@[ext]
structure QuadraticConeProgram (n : Type*) [Fintype n] (S : Type*)
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] where
  /-- Quadratic objective matrix `P`. -/
  P : Matrix n n ℝ
  /-- Linear objective vector `q`. -/
  q : EuclideanSpace ℝ n
  /-- Linear constraint operator `A`. -/
  A : EuclideanSpace ℝ n →L[ℝ] S
  /-- Constraint right-hand side vector `b`. -/
  b : S

namespace QuadraticConeProgram

section ModuleAndAffine
variable {n : Type*} [Fintype n] {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]

/-- Zero quadratic cone program `(0, 0, 0, 0)`. -/
instance instZero : Zero (QuadraticConeProgram n S) := ⟨⟨0, 0, 0, 0⟩⟩
/-- Componentwise addition of quadratic cone programs. -/
instance instAdd : Add (QuadraticConeProgram n S) :=
  ⟨fun Q₁ Q₂ ↦ ⟨Q₁.P + Q₂.P, Q₁.q + Q₂.q, Q₁.A + Q₂.A, Q₁.b + Q₂.b⟩⟩
/-- Componentwise negation of quadratic cone programs. -/
instance instNeg : Neg (QuadraticConeProgram n S) := ⟨fun Q ↦ ⟨-Q.P, -Q.q, -Q.A, -Q.b⟩⟩
/-- Componentwise subtraction of quadratic cone programs. -/
instance instSub : Sub (QuadraticConeProgram n S) :=
  ⟨fun Q₁ Q₂ ↦ ⟨Q₁.P - Q₂.P, Q₁.q - Q₂.q, Q₁.A - Q₂.A, Q₁.b - Q₂.b⟩⟩
/-- Componentwise real scalar multiplication on quadratic cone programs. -/
noncomputable instance instSMulReal : SMul ℝ (QuadraticConeProgram n S) :=
  ⟨fun r Q ↦ ⟨r • Q.P, r • Q.q, r • Q.A, r • Q.b⟩⟩

@[simp, grind =] lemma zero_P : (0 : QuadraticConeProgram n S).P = 0 := rfl
@[simp, grind =] lemma zero_q : (0 : QuadraticConeProgram n S).q = 0 := rfl
@[simp, grind =] lemma zero_A : (0 : QuadraticConeProgram n S).A = 0 := rfl
@[simp, grind =] lemma zero_b : (0 : QuadraticConeProgram n S).b = 0 := rfl
@[simp, grind =] lemma add_P (Q₁ Q₂ : QuadraticConeProgram n S) : (Q₁ + Q₂).P = Q₁.P + Q₂.P := rfl
@[simp, grind =] lemma add_q (Q₁ Q₂ : QuadraticConeProgram n S) : (Q₁ + Q₂).q = Q₁.q + Q₂.q := rfl
@[simp, grind =] lemma add_A (Q₁ Q₂ : QuadraticConeProgram n S) : (Q₁ + Q₂).A = Q₁.A + Q₂.A := rfl
@[simp, grind =] lemma add_b (Q₁ Q₂ : QuadraticConeProgram n S) : (Q₁ + Q₂).b = Q₁.b + Q₂.b := rfl
@[simp, grind =] lemma neg_P (Q : QuadraticConeProgram n S) : (-Q).P = -Q.P := rfl
@[simp, grind =] lemma neg_q (Q : QuadraticConeProgram n S) : (-Q).q = -Q.q := rfl
@[simp, grind =] lemma neg_A (Q : QuadraticConeProgram n S) : (-Q).A = -Q.A := rfl
@[simp, grind =] lemma neg_b (Q : QuadraticConeProgram n S) : (-Q).b = -Q.b := rfl
@[simp, grind =] lemma sub_P (Q₁ Q₂ : QuadraticConeProgram n S) : (Q₁ - Q₂).P = Q₁.P - Q₂.P := rfl
@[simp, grind =] lemma sub_q (Q₁ Q₂ : QuadraticConeProgram n S) : (Q₁ - Q₂).q = Q₁.q - Q₂.q := rfl
@[simp, grind =] lemma sub_A (Q₁ Q₂ : QuadraticConeProgram n S) : (Q₁ - Q₂).A = Q₁.A - Q₂.A := rfl
@[simp, grind =] lemma sub_b (Q₁ Q₂ : QuadraticConeProgram n S) : (Q₁ - Q₂).b = Q₁.b - Q₂.b := rfl
@[simp, grind =] lemma smul_P (r : ℝ) (Q : QuadraticConeProgram n S) : (r • Q).P = r • Q.P := rfl
@[simp, grind =] lemma smul_q (r : ℝ) (Q : QuadraticConeProgram n S) : (r • Q).q = r • Q.q := rfl
@[simp, grind =] lemma smul_A (r : ℝ) (Q : QuadraticConeProgram n S) : (r • Q).A = r • Q.A := rfl
@[simp, grind =] lemma smul_b (r : ℝ) (Q : QuadraticConeProgram n S) : (r • Q).b = r • Q.b := rfl

/-- Componentwise additive commutative group structure on `QuadraticConeProgram n S`. -/
instance instAddCommGroup : AddCommGroup (QuadraticConeProgram n S) where
  add_assoc _ _ _ := QuadraticConeProgram.ext
    (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := QuadraticConeProgram.ext (zero_add _) (zero_add _) (zero_add _) (zero_add _)
  add_zero _ := QuadraticConeProgram.ext (add_zero _) (add_zero _) (add_zero _) (add_zero _)
  nsmul k Q := ⟨k • Q.P, k • Q.q, k • Q.A, k • Q.b⟩
  nsmul_zero _ := QuadraticConeProgram.ext
    (zero_smul ℕ _) (zero_smul ℕ _) (zero_smul ℕ _) (zero_smul ℕ _)
  nsmul_succ k _ := QuadraticConeProgram.ext
    (succ_nsmul _ k) (succ_nsmul _ k) (succ_nsmul _ k) (succ_nsmul _ k)
  zsmul k Q := ⟨k • Q.P, k • Q.q, k • Q.A, k • Q.b⟩
  zsmul_zero' _ := QuadraticConeProgram.ext
    (zero_smul ℤ _) (zero_smul ℤ _) (zero_smul ℤ _) (zero_smul ℤ _)
  zsmul_succ' k _ := QuadraticConeProgram.ext (SubNegMonoid.zsmul_succ' k _)
    (SubNegMonoid.zsmul_succ' k _) (SubNegMonoid.zsmul_succ' k _) (SubNegMonoid.zsmul_succ' k _)
  zsmul_neg' k _ := QuadraticConeProgram.ext (SubNegMonoid.zsmul_neg' k _)
    (SubNegMonoid.zsmul_neg' k _) (SubNegMonoid.zsmul_neg' k _) (SubNegMonoid.zsmul_neg' k _)
  neg_add_cancel _ := QuadraticConeProgram.ext
    (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := QuadraticConeProgram.ext
    (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  add_comm _ _ := QuadraticConeProgram.ext
    (add_comm _ _) (add_comm _ _) (add_comm _ _) (add_comm _ _)

/-- Componentwise real vector space structure on `QuadraticConeProgram n S`. -/
noncomputable instance instModuleReal : Module ℝ (QuadraticConeProgram n S) where
  one_smul _ := QuadraticConeProgram.ext
    (one_smul ℝ _) (one_smul ℝ _) (one_smul ℝ _) (one_smul ℝ _)
  mul_smul _ _ _ := QuadraticConeProgram.ext
    (mul_smul _ _ _) (mul_smul _ _ _) (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := QuadraticConeProgram.ext
    (smul_zero _) (smul_zero _) (smul_zero _) (smul_zero _)
  smul_add _ _ _ := QuadraticConeProgram.ext
    (smul_add _ _ _) (smul_add _ _ _) (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := QuadraticConeProgram.ext
    (add_smul _ _ _) (add_smul _ _ _) (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := QuadraticConeProgram.ext
    (zero_smul ℝ _) (zero_smul ℝ _) (zero_smul ℝ _) (zero_smul ℝ _)

/-- Linear equivalence between `QuadraticConeProgram n S` and the product space
`Matrix n n ℝ × EuclideanSpace ℝ n × (EuclideanSpace ℝ n →L[ℝ] S) × S`. -/
noncomputable def equivProd :
    QuadraticConeProgram n S ≃ₗ[ℝ]
      Matrix n n ℝ × EuclideanSpace ℝ n × (EuclideanSpace ℝ n →L[ℝ] S) × S where
  toFun Q := (Q.P, Q.q, Q.A, Q.b)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional formula for `Optimization.QuadraticConeProgram.equivProd`. -/
lemma equivProd_def (Q : QuadraticConeProgram n S) : Q.equivProd = (Q.P, Q.q, Q.A, Q.b) := rfl

@[simp, grind =] lemma equivProd_apply (Q : QuadraticConeProgram n S) :
    equivProd Q = (Q.P, Q.q, Q.A, Q.b) := rfl

@[simp, grind =] lemma equivProd_symm_apply
    (t : Matrix n n ℝ × EuclideanSpace ℝ n × (EuclideanSpace ℝ n →L[ℝ] S) × S) :
    equivProd.symm t = ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩ := rfl

/-- Bundles four componentwise affine parameter maps `(P_aff, q_aff, A_aff, b_aff)` on a real
parameter vector space `Ω` into a single affine map `Ω →ᵃ[ℝ] QuadraticConeProgram n S`. -/
noncomputable def mkAffineMap {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω]
    (P_aff : Ω →ᵃ[ℝ] Matrix n n ℝ) (q_aff : Ω →ᵃ[ℝ] EuclideanSpace ℝ n)
    (A_aff : Ω →ᵃ[ℝ] (EuclideanSpace ℝ n →L[ℝ] S)) (b_aff : Ω →ᵃ[ℝ] S) :
    Ω →ᵃ[ℝ] QuadraticConeProgram n S where
  toFun ω := ⟨P_aff ω, q_aff ω, A_aff ω, b_aff ω⟩
  linear := equivProd.symm.toLinearMap.comp
    (P_aff.linear.prod (q_aff.linear.prod (A_aff.linear.prod b_aff.linear)))
  map_vadd' p v := QuadraticConeProgram.ext
    (P_aff.map_vadd p v) (q_aff.map_vadd p v) (A_aff.map_vadd p v) (b_aff.map_vadd p v)

/-- Definitional evaluation formula for `Optimization.QuadraticConeProgram.mkAffineMap`. -/
lemma mkAffineMap_def {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω]
    (P_aff : Ω →ᵃ[ℝ] Matrix n n ℝ) (q_aff : Ω →ᵃ[ℝ] EuclideanSpace ℝ n)
    (A_aff : Ω →ᵃ[ℝ] (EuclideanSpace ℝ n →L[ℝ] S)) (b_aff : Ω →ᵃ[ℝ] S) (ω : Ω) :
    mkAffineMap P_aff q_aff A_aff b_aff ω = ⟨P_aff ω, q_aff ω, A_aff ω, b_aff ω⟩ := rfl

@[simp, grind =] lemma mkAffineMap_P {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω]
    (P_aff : Ω →ᵃ[ℝ] Matrix n n ℝ) (q_aff : Ω →ᵃ[ℝ] EuclideanSpace ℝ n)
    (A_aff : Ω →ᵃ[ℝ] (EuclideanSpace ℝ n →L[ℝ] S)) (b_aff : Ω →ᵃ[ℝ] S) (ω : Ω) :
    (mkAffineMap P_aff q_aff A_aff b_aff ω).P = P_aff ω := rfl

@[simp, grind =] lemma mkAffineMap_q {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω]
    (P_aff : Ω →ᵃ[ℝ] Matrix n n ℝ) (q_aff : Ω →ᵃ[ℝ] EuclideanSpace ℝ n)
    (A_aff : Ω →ᵃ[ℝ] (EuclideanSpace ℝ n →L[ℝ] S)) (b_aff : Ω →ᵃ[ℝ] S) (ω : Ω) :
    (mkAffineMap P_aff q_aff A_aff b_aff ω).q = q_aff ω := rfl

@[simp, grind =] lemma mkAffineMap_A {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω]
    (P_aff : Ω →ᵃ[ℝ] Matrix n n ℝ) (q_aff : Ω →ᵃ[ℝ] EuclideanSpace ℝ n)
    (A_aff : Ω →ᵃ[ℝ] (EuclideanSpace ℝ n →L[ℝ] S)) (b_aff : Ω →ᵃ[ℝ] S) (ω : Ω) :
    (mkAffineMap P_aff q_aff A_aff b_aff ω).A = A_aff ω := rfl

@[simp, grind =] lemma mkAffineMap_b {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω]
    (P_aff : Ω →ᵃ[ℝ] Matrix n n ℝ) (q_aff : Ω →ᵃ[ℝ] EuclideanSpace ℝ n)
    (A_aff : Ω →ᵃ[ℝ] (EuclideanSpace ℝ n →L[ℝ] S)) (b_aff : Ω →ᵃ[ℝ] S) (ω : Ω) :
    (mkAffineMap P_aff q_aff A_aff b_aff ω).b = b_aff ω := rfl

end ModuleAndAffine

section ConeQPTheory
variable {n : Type*} [Fintype n] {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]

/-- Evaluates the quadratic cone program objective `(1/2) ⟨x, P x⟩ + ⟨q, x⟩` at `x ∈ ℝⁿ`. -/
noncomputable def evalObj (Q : QuadraticConeProgram n S) (x : EuclideanSpace ℝ n) : ℝ :=
  (1 / 2 : ℝ) * inner ℝ x (WithLp.toLp 2 (Q.P *ᵥ x.ofLp)) + inner ℝ Q.q x

/-- Definitional formula for `Optimization.QuadraticConeProgram.evalObj`. -/
lemma evalObj_def (Q : QuadraticConeProgram n S) (x : EuclideanSpace ℝ n) :
    Q.evalObj x = (1 / 2 : ℝ) * inner ℝ x (WithLp.toLp 2 (Q.P *ᵥ x.ofLp)) + inner ℝ Q.q x := rfl

private lemma inner_euclidean_eq_dotProduct (u v : EuclideanSpace ℝ n) :
    inner ℝ u v = dotProduct u.ofLp v.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Expresses `Q.evalObj x` in coordinate `dotProduct` form `(1/2) xᵀ P x + qᵀ x`. -/
theorem evalObj_eq_dotProduct (Q : QuadraticConeProgram n S) (x : EuclideanSpace ℝ n) :
    Q.evalObj x =
      (1 / 2 : ℝ) * dotProduct x.ofLp (Q.P *ᵥ x.ofLp) + dotProduct Q.q.ofLp x.ofLp := by
  rw [evalObj_def, inner_euclidean_eq_dotProduct, inner_euclidean_eq_dotProduct]

@[simp] lemma evalObj_zero (Q : QuadraticConeProgram n S) : Q.evalObj 0 = 0 := by
  simp [evalObj_eq_dotProduct]

/-- Primal–slack pair `(x, s)` is feasible for `Q` and proper cone `K` if `A x + s = b` and
`s ∈ K`. -/
def IsSlackFeasible (Q : QuadraticConeProgram n S) (K : ProperCone ℝ S)
    (x : EuclideanSpace ℝ n) (s : S) : Prop := Q.A x + s = Q.b ∧ s ∈ K

/-- Definitional equality for `Optimization.QuadraticConeProgram.IsSlackFeasible`. -/
lemma isSlackFeasible_def (Q : QuadraticConeProgram n S) (K : ProperCone ℝ S)
    (x : EuclideanSpace ℝ n) (s : S) : Q.IsSlackFeasible K x s = (Q.A x + s = Q.b ∧ s ∈ K) := rfl

/-- Slack elimination characterization of `IsSlackFeasible`: `s = b - A x` and `b - A x ∈ K`. -/
theorem isSlackFeasible_iff {Q : QuadraticConeProgram n S} {K : ProperCone ℝ S}
    {x : EuclideanSpace ℝ n} {s : S} :
    Q.IsSlackFeasible K x s ↔ s = Q.b - Q.A x ∧ Q.b - Q.A x ∈ K := by
  rw [isSlackFeasible_def, add_comm, ← eq_sub_iff_add_eq]
  exact and_congr_right fun hs ↦ by rw [hs]

/-- Primal feasible set `{x ∈ ℝⁿ | ∃ s, Q.IsSlackFeasible K x s}` of a quadratic cone program. -/
def feasibleSet (Q : QuadraticConeProgram n S) (K : ProperCone ℝ S) : Set (EuclideanSpace ℝ n) :=
  {x | ∃ s, Q.IsSlackFeasible K x s}

/-- Definitional set equality for `Optimization.QuadraticConeProgram.feasibleSet`. -/
lemma feasibleSet_def (Q : QuadraticConeProgram n S) (K : ProperCone ℝ S) :
    Q.feasibleSet K = {x | ∃ s, Q.IsSlackFeasible K x s} := rfl

/-- Primal feasibility in `Q.feasibleSet K` is equivalent to `Q.b - Q.A x ∈ K`. -/
@[simp, grind =] theorem mem_feasibleSet_iff {Q : QuadraticConeProgram n S} {K : ProperCone ℝ S}
    {x : EuclideanSpace ℝ n} : x ∈ Q.feasibleSet K ↔ Q.b - Q.A x ∈ K :=
  ⟨fun ⟨_, hs⟩ ↦ (isSlackFeasible_iff.mp hs).2,
    fun h ↦ ⟨Q.b - Q.A x, isSlackFeasible_iff.mpr ⟨rfl, h⟩⟩⟩

/-- A decision vector `x` is globally optimal for `Q` over proper cone `K` if `x ∈ Q.feasibleSet K`
and `Q.evalObj` attains its minimum over `Q.feasibleSet K` at `x`. -/
def IsOptimal (Q : QuadraticConeProgram n S) (K : ProperCone ℝ S) (x : EuclideanSpace ℝ n) : Prop :=
  x ∈ Q.feasibleSet K ∧ IsMinOn Q.evalObj (Q.feasibleSet K) x

/-- Definitional equality for `Optimization.QuadraticConeProgram.IsOptimal`. -/
lemma isOptimal_def (Q : QuadraticConeProgram n S) (K : ProperCone ℝ S)
    (x : EuclideanSpace ℝ n) :
    Q.IsOptimal K x = (x ∈ Q.feasibleSet K ∧ IsMinOn Q.evalObj (Q.feasibleSet K) x) := rfl

@[simp, grind =] lemma isOptimal_iff {Q : QuadraticConeProgram n S} {K : ProperCone ℝ S}
    {x : EuclideanSpace ℝ n} :
    Q.IsOptimal K x ↔ x ∈ Q.feasibleSet K ∧ IsMinOn Q.evalObj (Q.feasibleSet K) x := .rfl

/-- Extended-real optimal value `inf_{x ∈ Q.feasibleSet K} Q.evalObj x` in `EReal` (`⊤` when
`Q.feasibleSet K` is empty). -/
noncomputable def optVal (Q : QuadraticConeProgram n S) (K : ProperCone ℝ S) : EReal :=
  sInf ((fun x ↦ (Q.evalObj x : EReal)) '' Q.feasibleSet K)

/-- Definitional `sInf` formula for `Optimization.QuadraticConeProgram.optVal`. -/
lemma optVal_def (Q : QuadraticConeProgram n S) (K : ProperCone ℝ S) :
    Q.optVal K = sInf ((fun x ↦ (Q.evalObj x : EReal)) '' Q.feasibleSet K) := rfl

/-- Universal lower-bound characterization of `Optimization.QuadraticConeProgram.optVal`. -/
theorem le_optVal_iff {Q : QuadraticConeProgram n S} {K : ProperCone ℝ S} {v : EReal} :
    v ≤ Q.optVal K ↔ ∀ x ∈ Q.feasibleSet K, v ≤ (Q.evalObj x : EReal) := by
  rw [optVal_def, le_sInf_iff, Set.forall_mem_image]

/-- Every feasible point upper-bounds `Q.optVal K`. -/
theorem optVal_le_of_mem {Q : QuadraticConeProgram n S} {K : ProperCone ℝ S}
    {x : EuclideanSpace ℝ n} (hx : x ∈ Q.feasibleSet K) :
    Q.optVal K ≤ (Q.evalObj x : EReal) := sInf_le ⟨x, hx, rfl⟩

/-- When `Q.feasibleSet K` is empty, `Q.optVal K = ⊤`. -/
theorem optVal_eq_top_of_empty {Q : QuadraticConeProgram n S} {K : ProperCone ℝ S}
    (h : Q.feasibleSet K = ∅) : Q.optVal K = ⊤ := by simp [optVal_def, h]

/-- Optimality in `Q` is equivalent to feasibility and attainment of `Q.optVal K` in `EReal`. -/
theorem isOptimal_iff_optVal_eq {Q : QuadraticConeProgram n S} {K : ProperCone ℝ S}
    {x : EuclideanSpace ℝ n} :
    Q.IsOptimal K x ↔ x ∈ Q.feasibleSet K ∧ Q.optVal K = (Q.evalObj x : EReal) := by
  rw [isOptimal_iff, isMinOn_iff]
  refine ⟨fun ⟨hx, hmin⟩ ↦ ⟨hx, le_antisymm (optVal_le_of_mem hx)
    (le_optVal_iff.mpr fun y hy ↦ EReal.coe_le_coe_iff.mpr (hmin y hy))⟩,
    fun ⟨hx, heq⟩ ↦ ⟨hx, fun y hy ↦ EReal.coe_le_coe_iff.mp (heq ▸ optVal_le_of_mem hy)⟩⟩

/-- The primal feasible set `Q.feasibleSet K` of a quadratic cone program is convex. -/
theorem convex_feasibleSet (Q : QuadraticConeProgram n S) (K : ProperCone ℝ S) :
    Convex ℝ (Q.feasibleSet K) := by
  rintro x hx y hy a b ha hb hab
  rw [mem_feasibleSet_iff] at hx hy ⊢
  have hcomb : Q.b - Q.A (a • x + b • y) = a • (Q.b - Q.A x) + b • (Q.b - Q.A y) := by
    calc
      Q.b - Q.A (a • x + b • y) = (a + b) • Q.b - (a • Q.A x + b • Q.A y) := by
        rw [hab, one_smul, map_add, map_smul, map_smul]
      _ = a • (Q.b - Q.A x) + b • (Q.b - Q.A y) := by module
  rw [hcomb]; exact K.convex hx hy ha hb hab

/-- The primal feasible set `Q.feasibleSet K` of a quadratic cone program is closed. -/
theorem isClosed_feasibleSet (Q : QuadraticConeProgram n S) (K : ProperCone ℝ S) :
    IsClosed (Q.feasibleSet K) := by
  have heq : Q.feasibleSet K = (fun x ↦ Q.b - Q.A x) ⁻¹' (K : Set S) := by ext; simp
  rw [heq]; exact K.isClosed.preimage (continuous_const.sub Q.A.continuous)

private noncomputable def mulVecLin (P : Matrix n n ℝ) :
    EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n where
  toFun x := WithLp.toLp 2 (P *ᵥ x.ofLp)
  map_add' x y := by ext i; simp [Matrix.mulVec_add]
  map_smul' r x := by ext i; simp [Matrix.mulVec_smul]

private lemma continuous_quadForm (P : Matrix n n ℝ) :
    Continuous fun x : EuclideanSpace ℝ n ↦ inner ℝ x (WithLp.toLp 2 (P *ᵥ x.ofLp)) :=
  continuous_id.inner (mulVecLin P).continuous_of_finiteDimensional

/-- The quadratic objective `Q.evalObj` is continuous on `EuclideanSpace ℝ n`. -/
theorem continuous_evalObj (Q : QuadraticConeProgram n S) : Continuous Q.evalObj :=
  (continuous_const.mul (continuous_quadForm Q.P)).add (continuous_const.inner continuous_id)

private lemma dotProduct_mulVec_symm {P : Matrix n n ℝ} (hSymm : P.IsSymm) (u v : n → ℝ) :
    dotProduct u (P *ᵥ v) = dotProduct v (P *ᵥ u) := by
  conv_lhs => rw [Matrix.dotProduct_mulVec, ← hSymm.eq, Matrix.vecMul_transpose, dotProduct_comm]

omit [Fintype n] in
private lemma isSymm_of_posSemidef {P : Matrix n n ℝ} (hP : P.PosSemidef) : P.IsSymm := by
  have h := hP.isHermitian
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h

/-- Exact second-order Taylor expansion of `Q.evalObj` when `Q.P` is symmetric:
`Q.evalObj y - Q.evalObj x = ⟨P x + q, y - x⟩ + (1/2) ⟨y - x, P (y - x)⟩`. -/
theorem evalObj_sub_evalObj_of_isSymm (Q : QuadraticConeProgram n S) (hSymm : Q.P.IsSymm)
    (y x : EuclideanSpace ℝ n) :
    Q.evalObj y - Q.evalObj x =
      inner ℝ (WithLp.toLp 2 (Q.P *ᵥ x.ofLp) + Q.q) (y - x) +
        (1 / 2 : ℝ) * inner ℝ (y - x) (WithLp.toLp 2 (Q.P *ᵥ (y - x).ofLp)) := by
  rw [evalObj_eq_dotProduct, evalObj_eq_dotProduct, inner_euclidean_eq_dotProduct,
    inner_euclidean_eq_dotProduct]
  have hy : y.ofLp = x.ofLp + (y - x).ofLp := by ext i; simp
  have hsym := dotProduct_mulVec_symm hSymm x.ofLp (y - x).ofLp
  have hgrad : (WithLp.toLp 2 (Q.P *ᵥ x.ofLp) + Q.q).ofLp = Q.P *ᵥ x.ofLp + Q.q.ofLp := rfl
  rw [hgrad]; conv_lhs => rw [hy]
  simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct]
  rw [dotProduct_comm (Q.P *ᵥ x.ofLp) (y - x).ofLp]; linarith

private lemma evalObj_convex_gap (Q : QuadraticConeProgram n S) (hSymm : Q.P.IsSymm)
    (x y : EuclideanSpace ℝ n) {a b : ℝ} (hab : a + b = 1) :
    a * Q.evalObj x + b * Q.evalObj y - Q.evalObj (a • x + b • y) =
      (1 / 2 : ℝ) *
        (a * inner ℝ (x - (a • x + b • y))
            (WithLp.toLp 2 (Q.P *ᵥ (x - (a • x + b • y)).ofLp)) +
          b * inner ℝ (y - (a • x + b • y))
            (WithLp.toLp 2 (Q.P *ᵥ (y - (a • x + b • y)).ofLp))) := by
  set z : EuclideanSpace ℝ n := a • x + b • y
  let g : EuclideanSpace ℝ n := WithLp.toLp 2 (Q.P *ᵥ z.ofLp) + Q.q
  have hx := Q.evalObj_sub_evalObj_of_isSymm hSymm x z
  have hy := Q.evalObj_sub_evalObj_of_isSymm hSymm y z
  have hcomb : a • (x - z) + b • (y - z) = 0 := by
    calc
      a • (x - z) + b • (y - z) = (1 - (a + b)) • (a • x + b • y) := by dsimp [z]; module
      _ = 0 := by rw [hab, sub_self, zero_smul]
  have hlin : a * inner ℝ g (x - z) + b * inner ℝ g (y - z) = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hcomb,
      inner_zero_right]
  dsimp only [g] at hlin
  have hax := congrArg (a * ·) hx
  have hby := congrArg (b * ·) hy
  have hz_eq : a * Q.evalObj z + b * Q.evalObj z = Q.evalObj z := by rw [← add_mul, hab, one_mul]
  linarith

private lemma inner_mulVec_nonneg_of_posSemidef {P : Matrix n n ℝ} (hP : P.PosSemidef)
    (u : EuclideanSpace ℝ n) : 0 ≤ inner ℝ u (WithLp.toLp 2 (P *ᵥ u.ofLp)) := by
  rw [inner_euclidean_eq_dotProduct]; simpa using hP.dotProduct_mulVec_nonneg u.ofLp

private lemma inner_mulVec_pos_of_posDef {P : Matrix n n ℝ} (hP : P.PosDef)
    {u : EuclideanSpace ℝ n} (hu : u ≠ 0) : 0 < inner ℝ u (WithLp.toLp 2 (P *ᵥ u.ofLp)) := by
  rw [inner_euclidean_eq_dotProduct]
  have hu' : u.ofLp ≠ 0 := fun h ↦ hu ((WithLp.ofLp_injective 2) h)
  simpa using (Matrix.posDef_iff_dotProduct_mulVec.mp hP).2 hu'

/-- If `Q.P` is positive semidefinite, then `Q.evalObj` is convex on `EuclideanSpace ℝ n`. -/
theorem convexOn_evalObj_of_posSemidef (Q : QuadraticConeProgram n S) (hP : Q.P.PosSemidef) :
    ConvexOn ℝ Set.univ Q.evalObj := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hgap := Q.evalObj_convex_gap (isSymm_of_posSemidef hP) x y hab
  have hqx := inner_mulVec_nonneg_of_posSemidef hP (x - (a • x + b • y))
  have hqy := inner_mulVec_nonneg_of_posSemidef hP (y - (a • x + b • y))
  change Q.evalObj (a • x + b • y) ≤ a * Q.evalObj x + b * Q.evalObj y
  nlinarith [mul_nonneg ha hqx, mul_nonneg hb hqy]

/-- If `Q.P` is positive definite, then `Q.evalObj` is strictly convex on `EuclideanSpace ℝ n`. -/
theorem strictConvexOn_evalObj_of_posDef (Q : QuadraticConeProgram n S) (hP : Q.P.PosDef) :
    StrictConvexOn ℝ Set.univ Q.evalObj := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hgap := Q.evalObj_convex_gap (isSymm_of_posSemidef hP.posSemidef) x y hab
  have hxz_eq : x - (a • x + b • y) = b • (x - y) := by
    calc
      x - (a • x + b • y) = (a + b) • x - (a • x + b • y) := by rw [hab, one_smul]
      _ = b • (x - y) := by module
  have hxz_ne : x - (a • x + b • y) ≠ 0 := hxz_eq ▸ smul_ne_zero hb.ne' (sub_ne_zero.mpr hxy)
  have hqx := inner_mulVec_pos_of_posDef hP hxz_ne
  have hqy := inner_mulVec_nonneg_of_posSemidef hP.posSemidef (y - (a • x + b • y))
  change Q.evalObj (a • x + b • y) < a * Q.evalObj x + b * Q.evalObj y
  nlinarith [mul_pos ha hqx, mul_nonneg hb.le hqy]

/-- Conic Karush–Kuhn–Tucker (KKT) optimality sufficiency for Clarabel quadratic cone programs:
if `Q.P` is positive semidefinite, `(x, s)` is primal–slack feasible, `z` lies in the inner dual
cone `K*`, stationarity `P x + q + A* z = 0` holds, and complementary slackness `⟨s, z⟩ = 0` holds,
then `x` is globally optimal for `Q`. -/
theorem isOptimal_of_kkt [CompleteSpace S] {Q : QuadraticConeProgram n S} {K : ProperCone ℝ S}
    (hP : Q.P.PosSemidef) {x : EuclideanSpace ℝ n} {s z : S}
    (hfeas : Q.IsSlackFeasible K x s) (hz : z ∈ ProperCone.innerDual (K : Set S))
    (hstat : WithLp.toLp 2 (Q.P *ᵥ x.ofLp) + Q.q + Q.A.adjoint z = 0)
    (hcomp : inner ℝ s z = 0) : Q.IsOptimal K x := by
  refine ⟨⟨s, hfeas⟩, fun y hy ↦ ?_⟩
  obtain ⟨s', hs'⟩ := hy
  have hAyx : Q.A (y - x) = s - s' := by
    rw [map_sub, eq_sub_of_add_eq' hfeas.1, eq_sub_of_add_eq' hs'.1, sub_sub_sub_cancel_left]
  have hgrad : WithLp.toLp 2 (Q.P *ᵥ x.ofLp) + Q.q = -Q.A.adjoint z :=
    eq_neg_of_add_eq_zero_left hstat
  have hdiff := Q.evalObj_sub_evalObj_of_isSymm (isSymm_of_posSemidef hP) y x
  have hzs : inner ℝ z s = 0 := by rw [real_inner_comm, hcomp]
  have hzs' : 0 ≤ inner ℝ z s' := by rw [real_inner_comm]; exact hz hs'.2
  rw [hgrad, inner_neg_left, ContinuousLinearMap.adjoint_inner_left, hAyx, inner_sub_right, hzs,
    zero_sub, neg_neg] at hdiff
  have hquad := inner_mulVec_nonneg_of_posSemidef hP (y - x)
  change Q.evalObj x ≤ Q.evalObj y; linarith

/-- If the primal feasible set `Q.feasibleSet K` is compact and nonempty, then `Q` attains a global
optimal solution. -/
theorem exists_isOptimal_of_isCompact {Q : QuadraticConeProgram n S} {K : ProperCone ℝ S}
    (hcomp : IsCompact (Q.feasibleSet K)) (hne : (Q.feasibleSet K).Nonempty) :
    ∃ x, Q.IsOptimal K x :=
  hcomp.exists_isMinOn hne Q.continuous_evalObj.continuousOn

private lemma exists_pos_coercive_of_posDef [Nonempty n] {P : Matrix n n ℝ} (hP : P.PosDef) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ x : EuclideanSpace ℝ n,
      μ * ‖x‖ ^ 2 ≤ inner ℝ x (WithLp.toLp 2 (P *ᵥ x.ofLp)) := by
  classical
  let i₀ : n := Classical.arbitrary n
  let e₀ : EuclideanSpace ℝ n := WithLp.toLp 2 (fun i ↦ if i = i₀ then (1 : ℝ) else 0)
  have he₀_sq : ‖e₀‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp [e₀]
  have he₀_norm : ‖e₀‖ = 1 := by nlinarith [norm_nonneg e₀, he₀_sq]
  have he₀ : e₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ n) 1 := by simp [he₀_norm]
  let qform : EuclideanSpace ℝ n → ℝ := fun u ↦ inner ℝ u (WithLp.toLp 2 (P *ᵥ u.ofLp))
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ n) 1).exists_isMinOn ⟨e₀, he₀⟩
      (continuous_quadForm P).continuousOn
  have hu₀_norm : ‖u₀‖ = 1 := by simpa using hu₀_mem
  have hu₀_ne : u₀ ≠ 0 := fun h ↦ by simp [h] at hu₀_norm
  refine ⟨qform u₀, inner_mulVec_pos_of_posDef hP hu₀_ne, fun x ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp [qform]
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u : EuclideanSpace ℝ n := (‖x‖⁻¹ : ℝ) • x
    have hu_sphere : u ∈ Metric.sphere (0 : EuclideanSpace ℝ n) 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hx_pos.ne']
    have hmin_u : qform u₀ ≤ qform u := hu₀_min hu_sphere
    have hscale : qform u = (‖x‖ ^ 2)⁻¹ * qform x := by
      dsimp [qform, u]
      rw [inner_euclidean_eq_dotProduct, inner_euclidean_eq_dotProduct]
      have hof : ((‖x‖⁻¹ : ℝ) • x).ofLp = ‖x‖⁻¹ • x.ofLp := rfl
      rw [hof, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      ring
    rw [hscale] at hmin_u
    have hle := (le_inv_mul_iff₀ (sq_pos_of_pos hx_pos)).mp hmin_u
    dsimp [qform] at hle; linarith

/-- If `Q.P` is positive definite and `Q.feasibleSet K` is nonempty, then `Q` admits a unique
globally optimal solution (even when the cone `K` and feasible set are unbounded). -/
theorem existsUnique_isOptimal_of_posDef {Q : QuadraticConeProgram n S} {K : ProperCone ℝ S}
    (hP : Q.P.PosDef) (hne : (Q.feasibleSet K).Nonempty) :
    ∃! x, Q.IsOptimal K x := by
  obtain ⟨x₀, hx₀⟩ := hne
  have huniq : ∀ x₁ x₂, Q.IsOptimal K x₁ → Q.IsOptimal K x₂ → x₁ = x₂ := by
    intro x₁ x₂ hx₁ hx₂; by_contra hne_x
    let m : EuclideanSpace ℝ n := (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂
    have hm_feas : m ∈ Q.feasibleSet K :=
      Q.convex_feasibleSet K hx₁.1 hx₂.1 (by norm_num) (by norm_num) (by norm_num)
    have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
    have hsum1 : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    have hstrict :=
      (Q.strictConvexOn_evalObj_of_posDef hP).2 trivial trivial hne_x hhalf hhalf hsum1
    have hle₁ : Q.evalObj x₁ ≤ Q.evalObj m := hx₁.2 hm_feas
    have hle₂ : Q.evalObj x₂ ≤ Q.evalObj m := hx₂.2 hm_feas
    simp only [smul_eq_mul] at hstrict; linarith
  rcases isEmpty_or_nonempty n with hempty | hnonempty
  · refine ⟨x₀, ⟨hx₀, fun y _ ↦ ?_⟩, fun y _ ↦ Subsingleton.elim y x₀⟩
    change Q.evalObj x₀ ≤ Q.evalObj y; rw [Subsingleton.elim y x₀]
  · obtain ⟨μ, hμ_pos, hcoerc⟩ := exists_pos_coercive_of_posDef hP
    let sublvl : Set (EuclideanSpace ℝ n) := Q.feasibleSet K ∩ {x | Q.evalObj x ≤ Q.evalObj x₀}
    have hsub_ne : sublvl.Nonempty := ⟨x₀, hx₀, le_refl (Q.evalObj x₀)⟩
    have hsub_closed : IsClosed sublvl :=
      (Q.isClosed_feasibleSet K).inter (isClosed_le Q.continuous_evalObj continuous_const)
    let R : ℝ := max 1 ((2 / μ) * (|Q.evalObj x₀| + ‖Q.q‖))
    have hsub_bdd : Bornology.IsBounded sublvl := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨R, fun x hx ↦ ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      by_cases hx1 : ‖x‖ ≤ 1
      · exact hx1.trans (le_max_left _ _)
      · push Not at hx1
        have hquad := hcoerc x
        have hcs : -‖Q.q‖ * ‖x‖ ≤ inner ℝ Q.q x := by
          have := abs_real_inner_le_norm Q.q x; linarith [neg_abs_le (inner ℝ Q.q x)]
        have hlow : (μ / 2) * ‖x‖ ^ 2 - ‖Q.q‖ * ‖x‖ ≤ Q.evalObj x := by rw [evalObj_def]; nlinarith
        have hup : Q.evalObj x ≤ |Q.evalObj x₀| * ‖x‖ :=
          (hx.2.trans (le_abs_self _)).trans (le_mul_of_one_le_right (abs_nonneg _) hx1.le)
        have hμ2 : 0 < μ / 2 := by positivity
        have hdiv : ‖x‖ * (μ / 2) ≤ |Q.evalObj x₀| + ‖Q.q‖ := by nlinarith
        have hbound : ‖x‖ ≤ (2 / μ) * (|Q.evalObj x₀| + ‖Q.q‖) := by
          calc
            ‖x‖ ≤ (|Q.evalObj x₀| + ‖Q.q‖) / (μ / 2) := (le_div_iff₀ hμ2).mpr hdiv
            _ = (2 / μ) * (|Q.evalObj x₀| + ‖Q.q‖) := by ring
        exact hbound.trans (le_max_right _ _)
    have hsub_comp : IsCompact sublvl :=
      Metric.isCompact_of_isClosed_isBounded hsub_closed hsub_bdd
    obtain ⟨xOpt, hxOpt_mem, hxOpt_min⟩ :=
      hsub_comp.exists_isMinOn hsub_ne Q.continuous_evalObj.continuousOn
    have hxOpt : Q.IsOptimal K xOpt := by
      refine ⟨hxOpt_mem.1, fun y hy ↦ ?_⟩
      change Q.evalObj xOpt ≤ Q.evalObj y
      by_cases hy0 : Q.evalObj y ≤ Q.evalObj x₀
      · exact hxOpt_min ⟨hy, hy0⟩
      · push Not at hy0; exact (hxOpt_min ⟨hx₀, le_refl (Q.evalObj x₀)⟩).trans hy0.le
    exact ⟨xOpt, hxOpt, fun y hy ↦ huniq y xOpt hy hxOpt⟩

end ConeQPTheory

end QuadraticConeProgram

/-! ### 3. Homogeneous coordinates and the affine-solve-affine workflow -/

section HomogeneousCoordinates

/-- Homogeneous-coordinate augmentation `v ↦ [v; 1]` in `EuclideanSpace ℝ (k ⊕ Unit)`, representing
the augmented parameter and solution vectors `[ω; 1]` and `[x̃⋆; 1]`. -/
def homogAugment {k : Type*} (v : EuclideanSpace ℝ k) : EuclideanSpace ℝ (k ⊕ Unit) :=
  WithLp.toLp 2 (Sum.elim v.ofLp (fun _ ↦ 1))

/-- Definitional formula for `Optimization.homogAugment`. -/
lemma homogAugment_def {k : Type*} (v : EuclideanSpace ℝ k) :
    homogAugment v = WithLp.toLp 2 (Sum.elim v.ofLp (fun _ ↦ 1)) := rfl

@[simp, grind =] lemma homogAugment_inl {k : Type*} (v : EuclideanSpace ℝ k) (j : k) :
    (homogAugment v).ofLp (Sum.inl j) = v.ofLp j := rfl

@[simp, grind =] lemma homogAugment_inr {k : Type*} (v : EuclideanSpace ℝ k) (u : Unit) :
    (homogAugment v).ofLp (Sum.inr u) = 1 := rfl

/-- Homogeneous-coordinate augmentation `v ↦ [v; 1]` is injective. -/
theorem homogAugment_injective {k : Type*} : Function.Injective (@homogAugment k) := by
  intro u v h; ext j
  exact congrArg (fun w : EuclideanSpace ℝ (k ⊕ Unit) ↦ w.ofLp (Sum.inl j)) h

/-- Affine map `v ↦ M [v; 1]` from `EuclideanSpace ℝ k` to `EuclideanSpace ℝ d` represented by a
homogeneous block matrix `M : Matrix d (k ⊕ Unit) ℝ`. -/
noncomputable def homogMatrixAffineMap {d k : Type*} [Fintype d] [Fintype k]
    (M : Matrix d (k ⊕ Unit) ℝ) : EuclideanSpace ℝ k →ᵃ[ℝ] EuclideanSpace ℝ d where
  toFun v := WithLp.toLp 2 (M *ᵥ (homogAugment v).ofLp)
  linear :=
    { toFun := fun v ↦ WithLp.toLp 2 (fun i ↦ ∑ j : k, M i (Sum.inl j) * v.ofLp j)
      map_add' := fun u v ↦ by ext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by ext i; simp [mul_left_comm, Finset.mul_sum] }
  map_vadd' p v := by
    ext i
    change (M *ᵥ (homogAugment (v + p)).ofLp) i =
      (∑ j : k, M i (Sum.inl j) * v.ofLp j) + (M *ᵥ (homogAugment p).ofLp) i
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
      homogAugment_inl, homogAugment_inr, WithLp.ofLp_add, Pi.add_apply, mul_add,
      Finset.sum_add_distrib]
    ring

/-- Definitional evaluation formula for `Optimization.homogMatrixAffineMap`. -/
lemma homogMatrixAffineMap_def {d k : Type*} [Fintype d] [Fintype k]
    (M : Matrix d (k ⊕ Unit) ℝ) (v : EuclideanSpace ℝ k) :
    homogMatrixAffineMap M v = WithLp.toLp 2 (M *ᵥ (homogAugment v).ofLp) := rfl

@[simp, grind =] lemma homogMatrixAffineMap_apply {d k : Type*} [Fintype d] [Fintype k]
    (M : Matrix d (k ⊕ Unit) ℝ) (v : EuclideanSpace ℝ k) :
    homogMatrixAffineMap M v = WithLp.toLp 2 (M *ᵥ (homogAugment v).ofLp) := rfl

private lemma sum_smul_indicator_vec {k : Type*} [Fintype k] (v : EuclideanSpace ℝ k) :
    (let _ := Classical.decEq k
      ∑ j : k, v.ofLp j • WithLp.toLp 2 (fun j' : k ↦ if j' = j then (1 : ℝ) else 0)) = v := by
  classical
  ext i
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  have hite : ∀ j : k,
      (let _ := Classical.decEq k; if i = j then (1 : ℝ) else 0) = if i = j then (1 : ℝ) else 0 :=
    fun j ↦ by congr
  simp_rw [hite]
  simp

/-- Linear isomorphism between affine maps `EuclideanSpace ℝ k →ᵃ[ℝ] EuclideanSpace ℝ d` and
homogeneous block matrices `Matrix d (k ⊕ Unit) ℝ`, sending `f` to `[A | b]` where `f(v) = A v + b`
so that `f(v) = M [v; 1]`. -/
noncomputable def affineMapEquivHomogMatrix (k d : Type*) [Fintype k] [Fintype d] :
    (EuclideanSpace ℝ k →ᵃ[ℝ] EuclideanSpace ℝ d) ≃ₗ[ℝ] Matrix d (k ⊕ Unit) ℝ where
  toFun f := Matrix.of fun i ↦ Sum.elim
    (fun j ↦ (f.linear (let _ := Classical.decEq k
      WithLp.toLp 2 (fun j' ↦ if j' = j then (1 : ℝ) else 0))).ofLp i)
    (fun _ ↦ (f 0).ofLp i)
  invFun := homogMatrixAffineMap
  map_add' f₁ f₂ := by ext i (j | u) <;> rfl
  map_smul' r f := by ext i (j | u) <;> rfl
  left_inv f := by
    ext v i
    dsimp only
    simp only [homogMatrixAffineMap_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Fintype.sum_unique, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, homogAugment_inl,
      homogAugment_inr, mul_one]
    have hv : f v = f.linear v + f 0 := by simpa using f.map_vadd (0 : EuclideanSpace ℝ k) v
    conv_rhs => rw [hv, ← sum_smul_indicator_vec v, map_sum f.linear]
    simp only [map_smul, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_sum, Finset.sum_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  right_inv M := by
    classical
    ext i (j | u)
    · simp only [Matrix.of_apply, Sum.elim_inl]
      change (∑ j' : k, M i (Sum.inl j') *
        (let _ := Classical.decEq k; if j' = j then (1 : ℝ) else 0)) = M i (Sum.inl j)
      have hite : ∀ j' : k,
          (let _ := Classical.decEq k; if j' = j then (1 : ℝ) else 0) =
            if j' = j then (1 : ℝ) else 0 := fun _ ↦ by congr
      simp_rw [hite]
      simp
    · cases u
      simp [homogMatrixAffineMap_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

@[simp, grind =] lemma affineMapEquivHomogMatrix_symm_apply {k d : Type*} [Fintype k] [Fintype d]
    (M : Matrix d (k ⊕ Unit) ℝ) :
    (affineMapEquivHomogMatrix k d).symm M = homogMatrixAffineMap M := rfl

/-- Reconstructing an affine map from its homogeneous matrix recovers the original affine map. -/
@[simp] theorem homogMatrixAffineMap_affineMapEquivHomogMatrix {k d : Type*} [Fintype k] [Fintype d]
    (f : EuclideanSpace ℝ k →ᵃ[ℝ] EuclideanSpace ℝ d) :
    homogMatrixAffineMap (affineMapEquivHomogMatrix k d f) = f :=
  (affineMapEquivHomogMatrix k d).left_inv f

/-- Extracting the homogeneous matrix of `homogMatrixAffineMap M` recovers `M`. -/
@[simp] theorem affineMapEquivHomogMatrix_homogMatrixAffineMap {k d : Type*} [Fintype k] [Fintype d]
    (M : Matrix d (k ⊕ Unit) ℝ) :
    affineMapEquivHomogMatrix k d (homogMatrixAffineMap M) = M :=
  (affineMapEquivHomogMatrix k d).right_inv M

/-- Every affine map `f : EuclideanSpace ℝ k →ᵃ[ℝ] EuclideanSpace ℝ d` evaluates via homogeneous
matrix-vector multiplication `f(v) = G [v; 1]` with `G = affineMapEquivHomogMatrix k d f`. -/
theorem mulVec_homogAugment_affineMapEquivHomogMatrix {k d : Type*} [Fintype k] [Fintype d]
    (f : EuclideanSpace ℝ k →ᵃ[ℝ] EuclideanSpace ℝ d) (v : EuclideanSpace ℝ k) :
    WithLp.toLp 2 ((affineMapEquivHomogMatrix k d f) *ᵥ (homogAugment v).ofLp) = f v := by
  rw [← homogMatrixAffineMap_apply, homogMatrixAffineMap_affineMapEquivHomogMatrix]

end HomogeneousCoordinates

section ReductionAndCanonicalizer

/-- Single-instance reduction of an optimization problem over a real vector space `X` to a
canonical Clarabel quadratic cone program over `EuclideanSpace ℝ n` and slack space `S`, paired
with an affine solution-recovery map `extract` (`x⋆ = G [x̃⋆; 1]`) and a canonical lifting map
`lift` (`x ↦ x̃`). -/
@[ext]
structure ConeQPReduction (X : Type*) [AddCommGroup X] [Module ℝ X]
    (n : Type*) [Fintype n] (S : Type*) [NormedAddCommGroup S] [InnerProductSpace ℝ S] where
  /-- Canonical quadratic cone program instance. -/
  program : QuadraticConeProgram n S
  /-- Affine recovery map `x⋆ = G [x̃⋆; 1]` from canonical variable to original variable. -/
  extract : EuclideanSpace ℝ n →ᵃ[ℝ] X
  /-- Canonical lifting map `x ↦ x̃` from original variable to canonical variable. -/
  lift : X → EuclideanSpace ℝ n

namespace ConeQPReduction

variable {X : Type*} [AddCommGroup X] [Module ℝ X]
  {n : Type*} [Fintype n] {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]

/-- Exactness of a single-instance conic reduction `R` with respect to proper cone `K`, original
feasible set `feas`, and original objective `obj`: every canonical feasible point `xt` maps via
`R.extract` into `feas` without increasing the objective, and every `x ∈ feas` lifts via `R.lift`
into `R.program.feasibleSet K` as a right-inverse of `R.extract` with equal objective value. -/
def IsExact (R : ConeQPReduction X n S) (K : ProperCone ℝ S)
    (feas : Set X) (obj : X → ℝ) : Prop :=
  (∀ xt ∈ R.program.feasibleSet K,
      R.extract xt ∈ feas ∧ obj (R.extract xt) ≤ R.program.evalObj xt) ∧
    (∀ x ∈ feas, R.lift x ∈ R.program.feasibleSet K ∧ R.extract (R.lift x) = x ∧
      R.program.evalObj (R.lift x) = obj x)

/-- Definitional equality for `Optimization.ConeQPReduction.IsExact`. -/
lemma isExact_def (R : ConeQPReduction X n S) (K : ProperCone ℝ S)
    (feas : Set X) (obj : X → ℝ) :
    R.IsExact K feas obj =
      ((∀ xt ∈ R.program.feasibleSet K,
          R.extract xt ∈ feas ∧ obj (R.extract xt) ≤ R.program.evalObj xt) ∧
        (∀ x ∈ feas, R.lift x ∈ R.program.feasibleSet K ∧ R.extract (R.lift x) = x ∧
          R.program.evalObj (R.lift x) = obj x)) := rfl

@[simp, grind =] lemma isExact_iff {R : ConeQPReduction X n S} {K : ProperCone ℝ S}
    {feas : Set X} {obj : X → ℝ} :
    R.IsExact K feas obj ↔
      (∀ xt ∈ R.program.feasibleSet K,
          R.extract xt ∈ feas ∧ obj (R.extract xt) ≤ R.program.evalObj xt) ∧
        (∀ x ∈ feas, R.lift x ∈ R.program.feasibleSet K ∧ R.extract (R.lift x) = x ∧
          R.program.evalObj (R.lift x) = obj x) := .rfl

/-- Under an exact conic reduction, original feasibility is equivalent to canonical feasibility. -/
theorem IsExact.feasible_nonempty_iff {R : ConeQPReduction X n S} {K : ProperCone ℝ S}
    {feas : Set X} {obj : X → ℝ} (hR : R.IsExact K feas obj) :
    feas.Nonempty ↔ (R.program.feasibleSet K).Nonempty :=
  ⟨fun ⟨x, hx⟩ ↦ ⟨R.lift x, (hR.2 x hx).1⟩, fun ⟨xt, hxt⟩ ↦ ⟨R.extract xt, (hR.1 xt hxt).1⟩⟩

/-- Under an exact conic reduction, the extended-real optimal objective value of `(feas, obj)`
equals the canonical optimal value `R.program.optVal K`. -/
theorem IsExact.optVal_eq {R : ConeQPReduction X n S} {K : ProperCone ℝ S}
    {feas : Set X} {obj : X → ℝ} (hR : R.IsExact K feas obj) :
    sInf ((fun x ↦ (obj x : EReal)) '' feas) = R.program.optVal K := by
  apply le_antisymm
  · rw [QuadraticConeProgram.le_optVal_iff]
    intro xt hxt
    obtain ⟨hmem, hle⟩ := hR.1 xt hxt
    have himg : (obj (R.extract xt) : EReal) ∈ (fun x ↦ (obj x : EReal)) '' feas :=
      ⟨R.extract xt, hmem, rfl⟩
    exact (sInf_le himg).trans (EReal.coe_le_coe_iff.mpr hle)
  · rw [le_sInf_iff, Set.forall_mem_image]
    intro x hx
    obtain ⟨hlift, _, hobj⟩ := hR.2 x hx
    exact (R.program.optVal_le_of_mem hlift).trans_eq (by rw [hobj])

/-- Under an exact conic reduction, applying the affine recovery map `R.extract` to any canonical
optimal solution `xt` produces a globally optimal solution in `feas` with equal objective value. -/
theorem IsExact.extract_mem_and_isMinOn {R : ConeQPReduction X n S} {K : ProperCone ℝ S}
    {feas : Set X} {obj : X → ℝ} (hR : R.IsExact K feas obj) {xt : EuclideanSpace ℝ n}
    (hopt : R.program.IsOptimal K xt) :
    R.extract xt ∈ feas ∧ IsMinOn obj feas (R.extract xt) ∧
      obj (R.extract xt) = R.program.evalObj xt := by
  obtain ⟨hmem, hle⟩ := hR.1 xt hopt.1
  obtain ⟨hlift_mem, _, hlift_obj⟩ := hR.2 (R.extract xt) hmem
  have hge : R.program.evalObj xt ≤ obj (R.extract xt) := hlift_obj ▸ hopt.2 hlift_mem
  have heq : obj (R.extract xt) = R.program.evalObj xt := le_antisymm hle hge
  refine ⟨hmem, fun y hy ↦ ?_, heq⟩
  obtain ⟨hy_lift, _, hy_obj⟩ := hR.2 y hy
  change obj (R.extract xt) ≤ obj y
  rw [heq, ← hy_obj]; exact hopt.2 hy_lift

/-- Under an exact conic reduction, lifting any globally optimal solution `x ∈ feas` produces an
optimal solution of `R.program`. -/
theorem IsExact.isOptimal_lift_of_isMinOn {R : ConeQPReduction X n S} {K : ProperCone ℝ S}
    {feas : Set X} {obj : X → ℝ} (hR : R.IsExact K feas obj) {x : X}
    (hx : x ∈ feas) (hmin : IsMinOn obj feas x) :
    R.program.IsOptimal K (R.lift x) := by
  obtain ⟨hlift, _, hobj⟩ := hR.2 x hx
  refine ⟨hlift, fun yt hyt ↦ ?_⟩
  obtain ⟨hy_mem, hy_le⟩ := hR.1 yt hyt
  change R.program.evalObj (R.lift x) ≤ R.program.evalObj yt
  exact (hobj.trans_le (hmin hy_mem)).trans hy_le

/-- Under an exact conic reduction, existence of a global minimizer on `feas` is equivalent to
existence of a canonical optimal solution of `R.program`. -/
theorem IsExact.exists_isMinOn_iff {R : ConeQPReduction X n S} {K : ProperCone ℝ S}
    {feas : Set X} {obj : X → ℝ} (hR : R.IsExact K feas obj) :
    (∃ x ∈ feas, IsMinOn obj feas x) ↔ ∃ xt, R.program.IsOptimal K xt :=
  ⟨fun ⟨x, hx, hmin⟩ ↦ ⟨R.lift x, hR.isOptimal_lift_of_isMinOn hx hmin⟩,
    fun ⟨xt, hopt⟩ ↦
      let ⟨hmem, hmin, _⟩ := hR.extract_mem_and_isMinOn hopt
      ⟨R.extract xt, hmem, hmin⟩⟩

end ConeQPReduction

/-- Parameterized affine-solve-affine canonicalizer from a parameter space `Ω` and decision space
`X` into Clarabel quadratic cone programs over `EuclideanSpace ℝ n` and slack space `S`, consisting
of an affine parameter canonicalization map `paramMap`, a parameter-independent affine solution
recovery map `extract`, and a parameterized primal lifting map `lift`. -/
@[ext]
structure AffineCanonicalizer (Ω X : Type*) [AddCommGroup Ω] [Module ℝ Ω]
    [AddCommGroup X] [Module ℝ X] (n : Type*) [Fintype n] (S : Type*)
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] where
  /-- Affine parameter canonicalization map `ω ↦ ω̃ = (P(ω), q(ω), A(ω), b(ω))`. -/
  paramMap : Ω →ᵃ[ℝ] QuadraticConeProgram n S
  /-- Parameter-independent affine solution-recovery map `x̃⋆ ↦ x⋆`. -/
  extract : EuclideanSpace ℝ n →ᵃ[ℝ] X
  /-- Parameterized primal lifting map `(ω, x) ↦ x̃`. -/
  lift : Ω → X → EuclideanSpace ℝ n

namespace AffineCanonicalizer

section General
variable {Ω X : Type*} [AddCommGroup Ω] [Module ℝ Ω] [AddCommGroup X] [Module ℝ X]
  {n : Type*} [Fintype n] {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]

/-- Specializes a parameterized `AffineCanonicalizer` to a single-instance `ConeQPReduction` at
parameter `ω`. -/
def toReduction (C : AffineCanonicalizer Ω X n S) (ω : Ω) : ConeQPReduction X n S :=
  ⟨C.paramMap ω, C.extract, C.lift ω⟩

/-- Definitional equality for `Optimization.AffineCanonicalizer.toReduction`. -/
lemma toReduction_def (C : AffineCanonicalizer Ω X n S) (ω : Ω) :
    C.toReduction ω = ⟨C.paramMap ω, C.extract, C.lift ω⟩ := rfl

@[simp, grind =] lemma toReduction_program (C : AffineCanonicalizer Ω X n S) (ω : Ω) :
    (C.toReduction ω).program = C.paramMap ω := rfl
@[simp, grind =] lemma toReduction_extract (C : AffineCanonicalizer Ω X n S) (ω : Ω) :
    (C.toReduction ω).extract = C.extract := rfl
@[simp, grind =] lemma toReduction_lift (C : AffineCanonicalizer Ω X n S) (ω : Ω) :
    (C.toReduction ω).lift = C.lift ω := rfl

/-- Exactness of `C` at a single parameter value `ω` with respect to proper cone `K`, feasible set
`feas`, and objective `obj`. -/
def IsExactAt (C : AffineCanonicalizer Ω X n S) (K : ProperCone ℝ S)
    (feas : Set X) (obj : X → ℝ) (ω : Ω) : Prop := (C.toReduction ω).IsExact K feas obj

/-- Definitional equality for `Optimization.AffineCanonicalizer.IsExactAt`. -/
lemma isExactAt_def (C : AffineCanonicalizer Ω X n S) (K : ProperCone ℝ S)
    (feas : Set X) (obj : X → ℝ) (ω : Ω) :
    C.IsExactAt K feas obj ω = (C.toReduction ω).IsExact K feas obj := rfl

@[simp, grind =] lemma isExactAt_iff {C : AffineCanonicalizer Ω X n S} {K : ProperCone ℝ S}
    {feas : Set X} {obj : X → ℝ} {ω : Ω} :
    C.IsExactAt K feas obj ω ↔ (C.toReduction ω).IsExact K feas obj := .rfl

/-- Family-wide exactness of `C` across all parameter values `ω : Ω` for parameterized feasible
sets `feasFam ω` and objectives `objFam ω`. -/
def IsExactFamily (C : AffineCanonicalizer Ω X n S) (K : ProperCone ℝ S)
    (feasFam : Ω → Set X) (objFam : Ω → X → ℝ) : Prop :=
  ∀ ω, C.IsExactAt K (feasFam ω) (objFam ω) ω

/-- Definitional equality for `Optimization.AffineCanonicalizer.IsExactFamily`. -/
lemma isExactFamily_def (C : AffineCanonicalizer Ω X n S) (K : ProperCone ℝ S)
    (feasFam : Ω → Set X) (objFam : Ω → X → ℝ) :
    C.IsExactFamily K feasFam objFam = ∀ ω, C.IsExactAt K (feasFam ω) (objFam ω) ω := rfl

@[simp, grind =] lemma isExactFamily_iff {C : AffineCanonicalizer Ω X n S} {K : ProperCone ℝ S}
    {feasFam : Ω → Set X} {objFam : Ω → X → ℝ} :
    C.IsExactFamily K feasFam objFam ↔ ∀ ω, C.IsExactAt K (feasFam ω) (objFam ω) ω := .rfl

/-- Specializes `IsExactFamily` to `IsExactAt` at a single parameter `ω`. -/
theorem IsExactFamily.isExactAt {C : AffineCanonicalizer Ω X n S} {K : ProperCone ℝ S}
    {feasFam : Ω → Set X} {objFam : Ω → X → ℝ} (hC : C.IsExactFamily K feasFam objFam)
    (ω : Ω) : C.IsExactAt K (feasFam ω) (objFam ω) ω := hC ω

/-- Across an exact affine canonicalizer family, original feasibility at `ω` is equivalent to
feasibility of the affinely reconstructed cone program `C.paramMap ω`. -/
theorem IsExactFamily.feasible_nonempty_iff {C : AffineCanonicalizer Ω X n S} {K : ProperCone ℝ S}
    {feasFam : Ω → Set X} {objFam : Ω → X → ℝ} (hC : C.IsExactFamily K feasFam objFam)
    (ω : Ω) : (feasFam ω).Nonempty ↔ ((C.paramMap ω).feasibleSet K).Nonempty :=
  (hC ω).feasible_nonempty_iff

/-- Across an exact affine canonicalizer family, the extended-real optimal objective value at every
parameter `ω` equals `(C.paramMap ω).optVal K`. -/
theorem IsExactFamily.optVal_eq {C : AffineCanonicalizer Ω X n S} {K : ProperCone ℝ S}
    {feasFam : Ω → Set X} {objFam : Ω → X → ℝ} (hC : C.IsExactFamily K feasFam objFam)
    (ω : Ω) : sInf ((fun x ↦ (objFam ω x : EReal)) '' feasFam ω) = (C.paramMap ω).optVal K :=
  (hC ω).optVal_eq

/-- Affine-solve-affine solution recovery: for every parameter `ω` and every optimal solution `xt`
of the canonicalized cone program `C.paramMap ω`, applying the parameter-independent affine map
`C.extract` recovers a globally optimal solution of `(feasFam ω, objFam ω)` with equal objective
value. -/
theorem IsExactFamily.extract_mem_and_isMinOn {C : AffineCanonicalizer Ω X n S}
    {K : ProperCone ℝ S} {feasFam : Ω → Set X} {objFam : Ω → X → ℝ}
    (hC : C.IsExactFamily K feasFam objFam) {ω : Ω} {xt : EuclideanSpace ℝ n}
    (hopt : (C.paramMap ω).IsOptimal K xt) :
    C.extract xt ∈ feasFam ω ∧ IsMinOn (objFam ω) (feasFam ω) (C.extract xt) ∧
      objFam ω (C.extract xt) = (C.paramMap ω).evalObj xt :=
  (hC ω).extract_mem_and_isMinOn hopt

/-- Across an exact affine canonicalizer family, lifting any optimal solution `x` at parameter `ω`
yields an optimal solution of the canonicalized cone program `C.paramMap ω`. -/
theorem IsExactFamily.isOptimal_lift_of_isMinOn {C : AffineCanonicalizer Ω X n S}
    {K : ProperCone ℝ S} {feasFam : Ω → Set X} {objFam : Ω → X → ℝ}
    (hC : C.IsExactFamily K feasFam objFam) {ω : Ω} {x : X}
    (hx : x ∈ feasFam ω) (hmin : IsMinOn (objFam ω) (feasFam ω) x) :
    (C.paramMap ω).IsOptimal K (C.lift ω x) := (hC ω).isOptimal_lift_of_isMinOn hx hmin

/-- Across an exact affine canonicalizer family, attainment of an optimal solution at `ω` is
equivalent to attainment for `C.paramMap ω`. -/
theorem IsExactFamily.exists_isMinOn_iff {C : AffineCanonicalizer Ω X n S}
    {K : ProperCone ℝ S} {feasFam : Ω → Set X} {objFam : Ω → X → ℝ}
    (hC : C.IsExactFamily K feasFam objFam) (ω : Ω) :
    (∃ x ∈ feasFam ω, IsMinOn (objFam ω) (feasFam ω) x) ↔
      ∃ xt, (C.paramMap ω).IsOptimal K xt := (hC ω).exists_isMinOn_iff

end General

section EuclideanBridge
variable {d k n : Type*} [Fintype d] [Fintype k] [Fintype n] {m p : ℕ}
  {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]

/-- End-to-end affine-solve-affine recovery for a `ParamOptFamily`: if `C` is an exact affine
canonicalizer for `P`, then for every parameter `ω ∈ ℝᵏ` and every optimal solution `xt` of the
canonicalized cone program `C.paramMap ω`, the homogeneous matrix product `G [xt; 1]` with
`G = affineMapEquivHomogMatrix n d C.extract` belongs to `P.optimalSet ω`. -/
theorem IsExactFamily.homog_extract_mem_optimalSet
    {P : ParamOptFamily d k m p}
    {C : AffineCanonicalizer (EuclideanSpace ℝ k) (EuclideanSpace ℝ d) n S}
    {K : ProperCone ℝ S} (hC : C.IsExactFamily K P.feasibleSet (fun ω x ↦ P.f₀ x ω))
    {ω : EuclideanSpace ℝ k} {xt : EuclideanSpace ℝ n}
    (hopt : (C.paramMap ω).IsOptimal K xt) :
    WithLp.toLp 2 ((affineMapEquivHomogMatrix n d C.extract) *ᵥ (homogAugment xt).ofLp) ∈
      P.optimalSet ω := by
  rw [mulVec_homogAugment_affineMapEquivHomogMatrix]
  obtain ⟨hmem, hmin, _⟩ := hC.extract_mem_and_isMinOn hopt
  exact ⟨hmem, hmin⟩

end EuclideanBridge

end AffineCanonicalizer

end ReductionAndCanonicalizer

/-! ### 4. Concrete instantiated affine canonicalizer on `Fin 2` -/

section ConcreteCanonicalizer

/-- Product proper cone `{0}³ × ℝ₊⁴` inside
`WithLp 2 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 4))` used to canonicalize the three
equality constraints (`x - t = ω`, `x₀ + x₁ = 1`) and four box inequalities (`0 ≤ x ≤ 1`) of
`Optimization.ParamOptFamily.shiftedNormBoxFamily`. -/
noncomputable def shiftedNormBoxCone :
    ProperCone ℝ (WithLp 2 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 4))) :=
  (⊥ : ProperCone ℝ (EuclideanSpace ℝ (Fin 3))).prodLp (ProperCone.nonnegOrthant (Fin 4))

/-- Concrete `AffineCanonicalizer` for `Optimization.ParamOptFamily.shiftedNormBoxFamily`,
splitting the decision variable into `(x, t) ∈ ℝ² ⊕ ℝ²` with residual equality `x - t = ω` in
the zero cone so that `P`, `q`, and `A` are parameter-constant while `b(ω)` is affine in `ω`. -/
noncomputable def shiftedNormBoxCanonicalizer :
    AffineCanonicalizer (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) (Fin 2 ⊕ Fin 2)
      (WithLp 2 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 4))) where
  paramMap := QuadraticConeProgram.mkAffineMap
    (AffineMap.const ℝ _ (Matrix.diagonal (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1))))
    (AffineMap.const ℝ _ 0)
    (AffineMap.const ℝ _ (LinearMap.toContinuousLinearMap
      { toFun := fun xt ↦ WithLp.toLp 2
          (!₂[xt.ofLp (Sum.inl 0) - xt.ofLp (Sum.inr 0),
              xt.ofLp (Sum.inl 1) - xt.ofLp (Sum.inr 1),
              xt.ofLp (Sum.inl 0) + xt.ofLp (Sum.inl 1)],
           WithLp.toLp 2 ![-xt.ofLp (Sum.inl 0), xt.ofLp (Sum.inl 0),
              -xt.ofLp (Sum.inl 1), xt.ofLp (Sum.inl 1)])
        map_add' := fun u v ↦ by
          apply (WithLp.equiv 2 _).injective; ext i <;> fin_cases i <;> simp <;> ring
        map_smul' := fun r u ↦ by
          apply (WithLp.equiv 2 _).injective; ext i <;> fin_cases i <;> simp <;> ring }))
    { toFun := fun ω ↦ WithLp.toLp 2 (!₂[ω.ofLp 0, ω.ofLp 1, 1], WithLp.toLp 2 ![0, 1, 0, 1])
      linear :=
        { toFun := fun ω ↦ WithLp.toLp 2 (!₂[ω.ofLp 0, ω.ofLp 1, 0], 0)
          map_add' := fun u v ↦ by
            apply (WithLp.equiv 2 _).injective; ext i <;> fin_cases i <;> simp
          map_smul' := fun r u ↦ by
            apply (WithLp.equiv 2 _).injective; ext i <;> fin_cases i <;> simp }
      map_vadd' := fun p v ↦ by
        apply (WithLp.equiv 2 _).injective; ext i
        · fin_cases i <;> simp [WithLp.ofLp_add]
        · fin_cases i <;> simp }
  extract := LinearMap.toAffineMap
    { toFun := fun xt ↦ WithLp.toLp 2 (fun i ↦ xt.ofLp (Sum.inl i))
      map_add' := fun u v ↦ by ext i; simp
      map_smul' := fun r u ↦ by ext i; simp }
  lift ω x := WithLp.toLp 2 (Sum.elim x.ofLp (x - ω).ofLp)

/-- Positive semidefiniteness of the canonical quadratic matrix `P` produced by
`Optimization.shiftedNormBoxCanonicalizer` at every parameter `ω`. -/
theorem posSemidef_shiftedNormBoxCanonicalizer_P (ω : EuclideanSpace ℝ (Fin 2)) :
    (shiftedNormBoxCanonicalizer.paramMap ω).P.PosSemidef := by
  dsimp [shiftedNormBoxCanonicalizer]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun u ↦ ?_
  · ext i j; cases i <;> cases j <;> simp [Matrix.diagonal_apply, eq_comm]
  · simp only [star_trivial, dotProduct, Matrix.mulVec_diagonal, Fintype.sum_sum_type,
      Fin.sum_univ_two, Sum.elim_inl, Sum.elim_inr]
    nlinarith [sq_nonneg (u (Sum.inr 0)), sq_nonneg (u (Sum.inr 1))]

private lemma evalObj_shiftedNormBoxCanonicalizer (ω : EuclideanSpace ℝ (Fin 2))
    (xt : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) :
    (shiftedNormBoxCanonicalizer.paramMap ω).evalObj xt =
      (1 / 2 : ℝ) * (xt.ofLp (Sum.inr 0) ^ 2 + xt.ofLp (Sum.inr 1) ^ 2) := by
  rw [QuadraticConeProgram.evalObj_eq_dotProduct]
  dsimp [shiftedNormBoxCanonicalizer]
  simp only [dotProduct, Matrix.mulVec_diagonal, Fintype.sum_sum_type, Fin.sum_univ_two,
    Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]
  ring

private lemma norm_sq_fin2 (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]; ring

/-- `Optimization.shiftedNormBoxCanonicalizer` is an exact affine canonicalizer across the entire
parameter space `ℝ²` for `Optimization.ParamOptFamily.shiftedNormBoxFamily`. -/
theorem isExactFamily_shiftedNormBoxCanonicalizer :
    shiftedNormBoxCanonicalizer.IsExactFamily shiftedNormBoxCone
      ParamOptFamily.shiftedNormBoxFamily.feasibleSet
      (fun ω x ↦ ParamOptFamily.shiftedNormBoxFamily.f₀ x ω) := by
  intro ω
  rw [AffineCanonicalizer.isExactAt_iff, ConeQPReduction.isExact_iff]
  refine ⟨fun xt hxt ↦ ?_, fun x hx ↦ ?_⟩
  · rw [AffineCanonicalizer.toReduction_program, QuadraticConeProgram.mem_feasibleSet_iff,
      shiftedNormBoxCone, ProperCone.mem_prodLp_iff] at hxt
    obtain ⟨heq_zero, hineq⟩ := hxt
    have h0 : ((shiftedNormBoxCanonicalizer.paramMap ω).b -
        (shiftedNormBoxCanonicalizer.paramMap ω).A xt).fst.ofLp 0 = 0 := by
      rw [show (_ : EuclideanSpace ℝ (Fin 3)) = 0 from heq_zero]; rfl
    have h1 : ((shiftedNormBoxCanonicalizer.paramMap ω).b -
        (shiftedNormBoxCanonicalizer.paramMap ω).A xt).fst.ofLp 1 = 0 := by
      rw [show (_ : EuclideanSpace ℝ (Fin 3)) = 0 from heq_zero]; rfl
    have h2 : ((shiftedNormBoxCanonicalizer.paramMap ω).b -
        (shiftedNormBoxCanonicalizer.paramMap ω).A xt).fst.ofLp 2 = 0 := by
      rw [show (_ : EuclideanSpace ℝ (Fin 3)) = 0 from heq_zero]; rfl
    rw [ProperCone.mem_nonnegOrthant_iff] at hineq
    have hi0 := hineq ⟨0, by decide⟩; have hi1 := hineq ⟨1, by decide⟩
    have hi2 := hineq ⟨2, by decide⟩; have hi3 := hineq ⟨3, by decide⟩
    dsimp [shiftedNormBoxCanonicalizer] at h0 h1 h2 hi0 hi1 hi2 hi3
    refine ⟨?_, ?_⟩
    · rw [AffineCanonicalizer.toReduction_extract,
        ParamOptFamily.mem_feasibleSet_shiftedNormBoxFamily_iff]
      dsimp [shiftedNormBoxCanonicalizer]
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · dsimp only
      rw [AffineCanonicalizer.toReduction_extract, AffineCanonicalizer.toReduction_program,
        evalObj_shiftedNormBoxCanonicalizer, ParamOptFamily.shiftedNormBoxFamily_f₀, norm_sq_fin2]
      dsimp [shiftedNormBoxCanonicalizer]
      have ht0 : xt.ofLp (Sum.inr 0) = xt.ofLp (Sum.inl 0) - ω.ofLp 0 := by linarith
      have ht1 : xt.ofLp (Sum.inr 1) = xt.ofLp (Sum.inl 1) - ω.ofLp 1 := by linarith
      rw [ht0, ht1]
  · rw [ParamOptFamily.mem_feasibleSet_shiftedNormBoxFamily_iff] at hx
    obtain ⟨hx0, hx01, hx1, hx11, hsum⟩ := hx
    refine ⟨?_, ?_, ?_⟩
    · rw [AffineCanonicalizer.toReduction_program, AffineCanonicalizer.toReduction_lift,
        QuadraticConeProgram.mem_feasibleSet_iff, shiftedNormBoxCone, ProperCone.mem_prodLp_iff]
      refine ⟨?_, ?_⟩
      · ext i; fin_cases i <;> simp [shiftedNormBoxCanonicalizer]; linarith
      · rw [ProperCone.mem_nonnegOrthant_iff]; intro i; fin_cases i <;>
          simp [shiftedNormBoxCanonicalizer] <;> linarith
    · ext i; simp [shiftedNormBoxCanonicalizer]
    · dsimp only
      rw [AffineCanonicalizer.toReduction_program, AffineCanonicalizer.toReduction_lift,
        evalObj_shiftedNormBoxCanonicalizer, ParamOptFamily.shiftedNormBoxFamily_f₀, norm_sq_fin2]
      simp [shiftedNormBoxCanonicalizer]

/-- Concrete lifted optimum `(x, t) = ([1, 0], [0, 0])` for `shiftedNormBoxCanonicalizer` at
parameter `ω = !₂[1, 0]`, certified optimal via exactness and
`Optimization.ParamOptFamily.mem_optimalSet_shiftedNormBoxFamily_unitFirst`. -/
theorem isOptimal_shiftedNormBoxCanonicalizer_unitFirst :
    (shiftedNormBoxCanonicalizer.paramMap !₂[(1 : ℝ), (0 : ℝ)]).IsOptimal shiftedNormBoxCone
      (shiftedNormBoxCanonicalizer.lift !₂[(1 : ℝ), (0 : ℝ)] !₂[(1 : ℝ), (0 : ℝ)]) := by
  have hopt := ParamOptFamily.mem_optimalSet_shiftedNormBoxFamily_unitFirst
  rw [ParamOptFamily.mem_optimalSet_iff] at hopt
  exact isExactFamily_shiftedNormBoxCanonicalizer.isOptimal_lift_of_isMinOn hopt.1 hopt.2

end ConcreteCanonicalizer

end Optimization

end Papers.arxiv_2609_13875
