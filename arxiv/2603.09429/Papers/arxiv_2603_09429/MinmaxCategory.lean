module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eigil Fjeldgren Rischel, "Convex Duality
   Made Difficult", arXiv:2603.09429 (v1), https://arxiv.org/abs/2603.09429, DOI:
   https://doi.org/10.4204/EPTCS.442.1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Topology.Algebra.Module.Basic
public import Papers.arxiv_2603_09429.ConvexSpaces

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Standard-Form Convex Optimization and the Category of Minmax Problems

This module formalizes Section 2 (standard-form convex optimization problems and Lagrangians)
and the first half of Section 4 (the category $\mathsf{Minmax}$ over
$\mathsf{Set}^\Delta \times \mathsf{Set}^{\Delta,\mathrm{op}}$ and affine-in-second-argument
representations) of Eigil Fjeldgren Rischel, *Convex Duality Made Difficult* (`arXiv:2603.09429v1`).

## Main declarations

* `Papers.«arxiv-2603.09429».StandardConvexProblem` and
  `Papers.«arxiv-2603.09429».StandardConvexProblem.lagrangian`: Standard-form convex optimization
  problems, their Lagrangians, and the constraint-indicator supremum characterization.
* `Papers.«arxiv-2603.09429».MinmaxProblem`, `Papers.«arxiv-2603.09429».MinmaxHom`, and
  `Papers.«arxiv-2603.09429».MinmaxObj`: Objects, morphisms, and the category $\mathsf{Minmax}$
  over $\mathsf{Set}^\Delta \times \mathsf{Set}^{\Delta,\mathrm{op}}$.
* `Papers.«arxiv-2603.09429».existsUnique_affine_decomp`,
  `Papers.«arxiv-2603.09429».existsUnique_affine_decomp_ray_convex`, and
  `Papers.«arxiv-2603.09429».existsUnique_affine_decomp_affine_of_univ`: Affine-in-second-argument
  representation $L(x, a) = f(x) + \langle g(x), a \rangle$ when $A$ has nonempty interior,
  together with ray-convexity and full-space affinity of $x \mapsto \langle g(x), v \rangle$.

## Source correspondence

* Definition `efr-001G` (`convex.tex`, line 51): `StandardConvexProblem`.
* Definition `efr-002K` (`convex.tex`, line 65): `StandardConvexProblem.lagrangian`.
* Definition `efr-001C` (`convex.tex`, line 106): `MinmaxProblem` and `MinmaxHom`.
* Proposition `efr-002H` (`convex.tex`, line 113): `existsUnique_affine_decomp`,
  `existsUnique_affine_decomp_ray_convex`, `existsUnique_affine_decomp_affine_of_univ`.

## Formalization notes

* In Proposition `efr-002H` (`convex.tex`, line 113), the source states that $f : X \to \mathbb{R}$
  is convex without assuming $0 \in A$; `existsUnique_affine_decomp` establishes unique
  $(f, g)$ unconditionally and proves `IsConvexFn f` under `0 ∈ A`
  (see `README.md` `## Formalization Notes`).
-/

@[expose] public section

open CategoryTheory Convexity

namespace Papers.arxiv_2603_09429

open scoped Papers.arxiv_2603_09429

section StandardForm

/-- A *standard-form convex optimization problem* (Definition `efr-001G`) consists of a convex
objective $f_0 : \mathbb{R}^k \to \mathbb{R}$, convex inequality constraints
$f_1, \dots, f_n : \mathbb{R}^k \to \mathbb{R}$, and affine equality constraints
$g_1, \dots, g_m : \mathbb{R}^k \to \mathbb{R}$. -/
structure StandardConvexProblem (k n m : ℕ) where
  /-- Objective function to be minimized. -/
  obj : (Fin k → ℝ) → ℝ
  /-- Inequality constraint functions $f_i(x) \le 0$. -/
  ineq : Fin n → (Fin k → ℝ) → ℝ
  /-- Equality constraint functions $g_j(x) = 0$. -/
  eq : Fin m → (Fin k → ℝ) → ℝ
  /-- Convexity of the objective function. -/
  convex_obj : ConvexOn ℝ Set.univ obj
  /-- Convexity of each inequality constraint function. -/
  convex_ineq : ∀ i, ConvexOn ℝ Set.univ (ineq i)
  /-- Affinity of each equality constraint function. -/
  affine_eq : ∀ j, IsVectorAffine (eq j)

namespace StandardConvexProblem

variable {k n m : ℕ} (P : StandardConvexProblem k n m)

/-- Feasibility predicate $f_i(x) \le 0$ for all $i$ and $g_j(x) = 0$ for all $j$. -/
def IsFeasible (x : Fin k → ℝ) : Prop :=
  (∀ i, P.ineq i x ≤ 0) ∧ (∀ j, P.eq j x = 0)

/-- The *Lagrangian* $L(x; \lambda, \nu) = f_0(x) + \sum_i \lambda_i f_i(x) + \sum_j \nu_j g_j(x)$
on $\mathbb{R}^k \times \mathbb{R}^n_+ \times \mathbb{R}^m$ (Definition `efr-002K`). -/
def lagrangian (x : Fin k → ℝ) (lam : Fin n → NNReal) (nu : Fin m → ℝ) : ℝ :=
  P.obj x + ∑ i, (lam i : ℝ) * P.ineq i x + ∑ j, nu j * P.eq j x

/-- For a feasible point $x$, the supremum of the Lagrangian over $(\lambda, \nu)$ equals
$f_0(x)$. -/
theorem iSup_lagrangian_eq_of_isFeasible {x : Fin k → ℝ} (hx : P.IsFeasible x) :
    (⨆ p : (Fin n → NNReal) × (Fin m → ℝ), (P.lagrangian x p.1 p.2 : EReal)) =
      (P.obj x : EReal) := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun ⟨lam, nu⟩ ↦ ?_
    have hineq : ∑ i, (lam i : ℝ) * P.ineq i x ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦
        mul_nonpos_of_nonneg_of_nonpos (lam i).coe_nonneg (hx.1 i)
    have heq : ∑ j, nu j * P.eq j x = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [hx.2 j]
    have hle : P.lagrangian x lam nu ≤ P.obj x := by
      dsimp [lagrangian]
      linarith
    exact_mod_cast hle
  · refine le_iSup_of_le (0, 0) ?_
    simp [lagrangian]

/-- For an infeasible point $x$, the supremum of the Lagrangian over $(\lambda, \nu)$ is
$+\infty$. -/
theorem iSup_lagrangian_eq_top_of_not_isFeasible {x : Fin k → ℝ} (hx : ¬ P.IsFeasible x) :
    (⨆ p : (Fin n → NNReal) × (Fin m → ℝ), (P.lagrangian x p.1 p.2 : EReal)) = ⊤ := by
  by_contra hne
  obtain ⟨r, hr, _⟩ := EReal.lt_iff_exists_real_btwn.mp (lt_top_iff_ne_top.mpr hne)
  by_cases hineq_all : ∀ i, P.ineq i x ≤ 0
  · have heq_not : ¬ ∀ j, P.eq j x = 0 := fun heq ↦ hx ⟨hineq_all, heq⟩
    push Not at heq_not
    obtain ⟨j₀, hj₀⟩ := heq_not
    let t : ℝ := (r + 1 - P.obj x) / P.eq j₀ x
    let nu : Fin m → ℝ := Pi.single j₀ t
    have hval : P.lagrangian x 0 nu = r + 1 := by
      dsimp [lagrangian, nu]
      rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [hj]) (by simp)]
      simp only [zero_mul, Finset.sum_const_zero, add_zero, Pi.single_eq_same]
      dsimp [t]
      rw [div_mul_cancel₀ _ hj₀]
      ring
    have hle : ((r + 1 : ℝ) : EReal) ≤
        ⨆ p : (Fin n → NNReal) × (Fin m → ℝ), (P.lagrangian x p.1 p.2 : EReal) := by
      refine le_iSup_of_le ((0 : Fin n → NNReal), nu) ?_
      rw [hval]
    have hlt : ((r + 1 : ℝ) : EReal) < (r : EReal) := lt_of_le_of_lt hle hr
    exact not_lt_of_ge (by exact_mod_cast (lt_add_one r).le) hlt
  · push Not at hineq_all
    obtain ⟨i₀, hi₀⟩ := hineq_all
    let t : ℝ := max 0 ((r + 1 - P.obj x) / P.ineq i₀ x)
    let lam : Fin n → NNReal := fun i ↦ if i = i₀ then ⟨t, le_max_left 0 _⟩ else 0
    have hge : r + 1 ≤ t * P.ineq i₀ x + P.obj x := by
      have ht : (r + 1 - P.obj x) / P.ineq i₀ x ≤ t := le_max_right _ _
      have hmul := mul_le_mul_of_nonneg_right ht hi₀.le
      rw [div_mul_cancel₀ _ hi₀.ne'] at hmul
      linarith
    have hval : P.lagrangian x lam 0 = P.obj x + t * P.ineq i₀ x := by
      dsimp [lagrangian]
      rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [lam, hi])
        (fun h ↦ absurd (Finset.mem_univ i₀) h)]
      simp only [zero_mul, Finset.sum_const_zero, add_zero, add_right_inj, mul_eq_mul_right_iff]
      exact Or.inl (by simp [lam, t]; rfl)
    have hle : ((r + 1 : ℝ) : EReal) ≤
        ⨆ p : (Fin n → NNReal) × (Fin m → ℝ), (P.lagrangian x p.1 p.2 : EReal) := by
      refine le_iSup_of_le (lam, (0 : Fin m → ℝ)) ?_
      rw [hval]
      exact_mod_cast (by linarith : r + 1 ≤ P.obj x + t * P.ineq i₀ x)
    have hlt : ((r + 1 : ℝ) : EReal) < (r : EReal) := lt_of_le_of_lt hle hr
    exact not_lt_of_ge (by exact_mod_cast (lt_add_one r).le) hlt

end StandardConvexProblem

end StandardForm

section MinmaxCategory

/-- A *minmax problem* $(X, Y, L)$ consists of two convex spaces $X, Y$ and a real-valued
function $L : X \times Y \to \mathbb{R}$ that is pointwise convex in $X$ and pointwise concave
in $Y$ (Definition `efr-001C`). -/
@[ext]
structure MinmaxProblem (X Y : Type*) [ConvexSpace ℝ X] [ConvexSpace ℝ Y] where
  /-- Payoff / Lagrangian function $L : X \times Y \to \mathbb{R}$. -/
  payoff : X × Y → ℝ
  /-- $L(-, y)$ is convex for every $y \in Y$. -/
  convex_left : ∀ y : Y, IsConvexFn (fun x ↦ payoff (x, y))
  /-- $L(x, -)$ is concave for every $x \in X$. -/
  concave_right : ∀ x : X, IsConcaveFn (fun y ↦ payoff (x, y))

/-- A *morphism of minmax problems* $\phi = (\phi^+, \phi^-) : (X, Y, L) \to (X', Y', L')$
consists of affine maps $\phi^+ : X \to X'$ and $\phi^- : Y' \to Y$ such that
$L'(\phi^+(x), y') \le L(x, \phi^-(y'))$ for all $x \in X, y' \in Y'$ (Definition `efr-001C`). -/
@[ext]
structure MinmaxHom {X Y X' Y' : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    [ConvexSpace ℝ X'] [ConvexSpace ℝ Y']
    (L : MinmaxProblem X Y) (L' : MinmaxProblem X' Y') where
  /-- Forward affine map $\phi^+ : X \to X'$. -/
  fwd : ConvexSpace.AffineMap ℝ X X'
  /-- Backward affine map $\phi^- : Y' \to Y$. -/
  bwd : ConvexSpace.AffineMap ℝ Y' Y
  /-- Saddle inequality $L'(\phi^+(x), y') \le L(x, \phi^-(y'))$. -/
  payoff_le : ∀ (x : X) (y' : Y'), L'.payoff (fwd x, y') ≤ L.payoff (x, bwd y')

namespace MinmaxHom

/-- Identity morphism on a minmax problem. -/
@[simps]
def id {X Y : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y] (L : MinmaxProblem X Y) :
    MinmaxHom L L where
  fwd := ConvexSpace.AffineMap.id X
  bwd := ConvexSpace.AffineMap.id Y
  payoff_le _ _ := le_rfl

/-- Composition of morphisms of minmax problems. -/
@[simps]
def comp {X Y X' Y' X'' Y'' : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    [ConvexSpace ℝ X'] [ConvexSpace ℝ Y'] [ConvexSpace ℝ X''] [ConvexSpace ℝ Y'']
    {L : MinmaxProblem X Y} {L' : MinmaxProblem X' Y'} {L'' : MinmaxProblem X'' Y''}
    (ψ : MinmaxHom L' L'') (φ : MinmaxHom L L') : MinmaxHom L L'' where
  fwd := ψ.fwd.comp φ.fwd
  bwd := φ.bwd.comp ψ.bwd
  payoff_le x y'' :=
    (ψ.payoff_le (φ.fwd x) y'').trans (φ.payoff_le x (ψ.bwd y''))

@[simp]
lemma id_comp {X Y X' Y' : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    [ConvexSpace ℝ X'] [ConvexSpace ℝ Y']
    {L : MinmaxProblem X Y} {L' : MinmaxProblem X' Y'} (φ : MinmaxHom L L') :
    comp (id L') φ = φ := by
  ext <;> rfl

@[simp]
lemma comp_id {X Y X' Y' : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    [ConvexSpace ℝ X'] [ConvexSpace ℝ Y']
    {L : MinmaxProblem X Y} {L' : MinmaxProblem X' Y'} (φ : MinmaxHom L L') :
    comp φ (id L) = φ := by
  ext <;> rfl

lemma comp_assoc {X₁ Y₁ X₂ Y₂ X₃ Y₃ X₄ Y₄ : Type*}
    [ConvexSpace ℝ X₁] [ConvexSpace ℝ Y₁] [ConvexSpace ℝ X₂] [ConvexSpace ℝ Y₂]
    [ConvexSpace ℝ X₃] [ConvexSpace ℝ Y₃] [ConvexSpace ℝ X₄] [ConvexSpace ℝ Y₄]
    {L₁ : MinmaxProblem X₁ Y₁} {L₂ : MinmaxProblem X₂ Y₂}
    {L₃ : MinmaxProblem X₃ Y₃} {L₄ : MinmaxProblem X₄ Y₄}
    (h : MinmaxHom L₃ L₄) (g : MinmaxHom L₂ L₃) (f : MinmaxHom L₁ L₂) :
    comp h (comp g f) = comp (comp h g) f := by
  ext <;> rfl

end MinmaxHom

/-- Bundled object of the category $\mathsf{Set}^\Delta$ of convex spaces over $\mathbb{R}$. -/
structure ConvexSpaceObj where
  /-- Underlying carrier type. -/
  carrier : Type*
  /-- Convex space structure on `carrier`. -/
  instConvex : ConvexSpace ℝ carrier

/-- Scoped `ConvexSpace ℝ` instance on the underlying carrier of a `ConvexSpaceObj`. -/
scoped instance (X : ConvexSpaceObj) : ConvexSpace ℝ X.carrier := X.instConvex

instance : Category ConvexSpaceObj where
  Hom X Y := ConvexSpace.AffineMap ℝ X.carrier Y.carrier
  id X := ConvexSpace.AffineMap.id X.carrier
  comp f g := g.comp f

/-- Bundled object of the category $\mathsf{Minmax}$ of minmax problems (Definition `efr-001C`). -/
structure MinmaxObj where
  /-- Primal convex space $X$. -/
  primal : Type*
  /-- Dual convex space $Y$. -/
  dual : Type*
  /-- Convex space structure on `primal`. -/
  instPrimal : ConvexSpace ℝ primal
  /-- Convex space structure on `dual`. -/
  instDual : ConvexSpace ℝ dual
  /-- Underlying minmax problem on `primal × dual`. -/
  problem : MinmaxProblem primal dual

/-- Scoped `ConvexSpace ℝ` instance on the primal space of a `MinmaxObj`. -/
scoped instance (M : MinmaxObj) : ConvexSpace ℝ M.primal := M.instPrimal

/-- Scoped `ConvexSpace ℝ` instance on the dual space of a `MinmaxObj`. -/
scoped instance (M : MinmaxObj) : ConvexSpace ℝ M.dual := M.instDual

instance : Category MinmaxObj where
  Hom M N := MinmaxHom M.problem N.problem
  id M := MinmaxHom.id M.problem
  comp f g := MinmaxHom.comp g f

/-- The forgetful functor
$\mathsf{Minmax} \to \mathsf{Set}^\Delta \times \mathsf{Set}^{\Delta,\mathrm{op}}$. -/
def minmaxForget : MinmaxObj ⥤ ConvexSpaceObj × ConvexSpaceObjᵒᵖ where
  obj M := (⟨M.primal, M.instPrimal⟩, Opposite.op ⟨M.dual, M.instDual⟩)
  map f := (f.fwd, Opposite.op f.bwd)

/-- The non-negative orthant $\mathbb{R}^n_+$ as a convex subset of `Fin n → ℝ`. -/
def nonnegOrthant (n : ℕ) : Set (Fin n → ℝ) :=
  {v : Fin n → ℝ | ∀ i, 0 ≤ v i}

lemma convex_nonnegOrthant (n : ℕ) : Convex ℝ (nonnegOrthant n) :=
  fun _ hx _ hy _ _ ha hb hab i ↦ convex_Ici (0 : ℝ) (hx i) (hy i) ha hb hab

/-- Coerce an element of `nonnegOrthant n` to `Fin n → NNReal`. -/
def toNNRealVec {n : ℕ} (v : nonnegOrthant n) : Fin n → NNReal :=
  fun i ↦ ⟨v.1 i, v.2 i⟩

@[simp]
lemma coe_toNNRealVec {n : ℕ} (v : nonnegOrthant n) (i : Fin n) :
    (toNNRealVec v i : ℝ) = v.1 i := rfl

/-- The Lagrangian of a standard-form convex optimization problem defines a minmax problem on
$\mathbb{R}^k \times (\mathbb{R}^n_+ \times \mathbb{R}^m)$ (Section 2 & Section 4). -/
noncomputable def StandardConvexProblem.toMinmax {k n m : ℕ} (P : StandardConvexProblem k n m) :
    @MinmaxProblem (Fin k → ℝ) (nonnegOrthant n × (Fin m → ℝ))
      ConvexSpace.ofModule
      (@Prod.instConvexSpace (R := ℝ) (X := nonnegOrthant n) (Y := Fin m → ℝ) _ _ _
        (convexSpaceOfConvex (convex_nonnegOrthant n))
        ConvexSpace.ofModule) :=
  let _ : ConvexSpace ℝ (Fin k → ℝ) := ConvexSpace.ofModule
  let _ : ConvexSpace ℝ (nonnegOrthant n) := convexSpaceOfConvex (convex_nonnegOrthant n)
  let _ : ConvexSpace ℝ (Fin m → ℝ) := ConvexSpace.ofModule
  { payoff := fun p ↦ P.lagrangian p.1 (toNNRealVec p.2.1) p.2.2
    convex_left := fun ⟨lam, nu⟩ ↦ by
      rw [isConvexFn_iff_convexOn_univ]
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      dsimp [StandardConvexProblem.lagrangian]
      have h0 := P.convex_obj.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
      have h1 : ∑ i, lam.1 i * P.ineq i (a • x + b • y) ≤
          ∑ i, lam.1 i * (a * P.ineq i x + b * P.ineq i y) := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (lam.2 i)
        simpa [smul_eq_mul] using (P.convex_ineq i).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
      have h2 : ∑ j, nu j * P.eq j (a • x + b • y) =
          ∑ j, nu j * (a * P.eq j x + b * P.eq j y) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hbin := (P.affine_eq j) 2 ![a, b] ![x, y] (by simpa [Fin.sum_univ_two] using hab)
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          smul_eq_mul] at hbin
        rw [hbin]
      have h1_split : ∑ i, lam.1 i * (a * P.ineq i x + b * P.ineq i y) =
          a * ∑ i, lam.1 i * P.ineq i x + b * ∑ i, lam.1 i * P.ineq i y := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      have h2_split : ∑ j, nu j * (a * P.eq j x + b * P.eq j y) =
          a * ∑ j, nu j * P.eq j x + b * ∑ j, nu j * P.eq j y := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      calc
        P.obj (a • x + b • y) + ∑ i, lam.1 i * P.ineq i (a • x + b • y) +
            ∑ j, nu j * P.eq j (a • x + b • y)
            ≤ (a • P.obj x + b • P.obj y) +
              ∑ i, lam.1 i * (a * P.ineq i x + b * P.ineq i y) +
              ∑ j, nu j * (a * P.eq j x + b * P.eq j y) := by linarith
        _ = a * (P.obj x + ∑ i, lam.1 i * P.ineq i x + ∑ j, nu j * P.eq j x) +
              b * (P.obj y + ∑ i, lam.1 i * P.ineq i y + ∑ j, nu j * P.eq j y) := by
            simp only [smul_eq_mul]
            linarith
    concave_right := fun x ↦ by
      rw [isConcaveFn_iff]
      intro ⟨lam₁, nu₁⟩ ⟨lam₂, nu₂⟩ θ h0 h1
      let _ : ConvexSpace ℝ (Fin n → ℝ) := ConvexSpace.ofModule
      let _ : IsModuleConvexSpace ℝ (Fin n → ℝ) :=
        @IsModuleConvexSpace.of_module ℝ (Fin n → ℝ) _ _ _ _ _
      have hlam_coe : (convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1)
          lam₁ lam₂).1 = θ • lam₁.1 + (1 - θ) • lam₂.1 := by
        have hval := isAffineMap_subtypeVal (nonnegOrthant n)
          (IsConvexSet.of_convexCombPair_mem fun a b ha hb hab u hu v hv ↦ by
            rw [convexCombPair_eq_sum (R := ℝ) (M := Fin n → ℝ)]
            exact convex_nonnegOrthant n hu hv ha hb hab)
        exact (hval.map_convexCombPair h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1)
          lam₁ lam₂).trans (convexCombPair_eq_sum _ _ _ _ _ lam₁.1 lam₂.1)
      have hnu_coe : convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1)
          nu₁ nu₂ = θ • nu₁ + (1 - θ) • nu₂ := by
        rw [convexCombPair_eq_sum]
      simp only [Prod.fst_convexCombPair, Prod.snd_convexCombPair]
      dsimp [StandardConvexProblem.lagrangian]
      rw [hnu_coe]
      have hsum_lam : ∑ i, ((convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1)
          (add_sub_cancel θ 1) lam₁ lam₂).1 i) * P.ineq i x =
          ∑ i, (θ * lam₁.1 i + (1 - θ) * lam₂.1 i) * P.ineq i x := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi := congr_fun hlam_coe i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
        rw [hi]
      rw [hsum_lam]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hθ1 : θ + (1 - θ) = 1 := add_sub_cancel θ 1
      have hobj : θ * P.obj x + (1 - θ) * P.obj x = P.obj x := by
        calc
          θ * P.obj x + (1 - θ) * P.obj x = (θ + (1 - θ)) * P.obj x := by ring
          _ = P.obj x := by rw [hθ1, one_mul]
      calc
        θ * (P.obj x + ∑ i, lam₁.1 i * P.ineq i x + ∑ j, nu₁ j * P.eq j x) +
            (1 - θ) * (P.obj x + ∑ i, lam₂.1 i * P.ineq i x + ∑ j, nu₂ j * P.eq j x)
            = (θ * P.obj x + (1 - θ) * P.obj x) +
                (∑ i, (θ * lam₁.1 i + (1 - θ) * lam₂.1 i) * P.ineq i x) +
                (∑ j, (θ * nu₁ j + (1 - θ) * nu₂ j) * P.eq j x) := by
              have h1_sum : ∑ i, (θ * lam₁.1 i + (1 - θ) * lam₂.1 i) * P.ineq i x =
                  ∑ i, θ * (lam₁.1 i * P.ineq i x) + ∑ i, (1 - θ) * (lam₂.1 i * P.ineq i x) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun i _ ↦ by ring
              have h2_sum : ∑ j, (θ * nu₁ j + (1 - θ) * nu₂ j) * P.eq j x =
                  ∑ j, θ * (nu₁ j * P.eq j x) + ∑ j, (1 - θ) * (nu₂ j * P.eq j x) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun j _ ↦ by ring
              simp only [mul_add, Finset.mul_sum]
              linarith
        _ = P.obj x +
              (∑ i, (θ * lam₁.1 i + (1 - θ) * lam₂.1 i) * P.ineq i x) +
              (∑ j, (θ * nu₁ j + (1 - θ) * nu₂ j) * P.eq j x) := by
              rw [hobj]
        _ ≤ P.obj x +
              (∑ i, (θ * lam₁.1 i + (1 - θ) * lam₂.1 i) * P.ineq i x) +
              (∑ j, (θ * nu₁ j + (1 - θ) * nu₂ j) * P.eq j x) := le_rfl }

/-- For a feasible point $x$, the supremum of the minmax payoff `P.toMinmax.payoff (x, -)` over
$\mathbb{R}^n_+ \times \mathbb{R}^m$ equals $f_0(x)$ (`convex.tex`, line 68). -/
theorem StandardConvexProblem.toMinmax_iSup_eq_of_isFeasible {k n m : ℕ}
    (P : StandardConvexProblem k n m) {x : Fin k → ℝ} (hx : P.IsFeasible x) :
    (⨆ p : nonnegOrthant n × (Fin m → ℝ),
      (@MinmaxProblem.payoff _ _ ConvexSpace.ofModule
        (@Prod.instConvexSpace (R := ℝ) (X := nonnegOrthant n) (Y := Fin m → ℝ) _ _ _
          (convexSpaceOfConvex (convex_nonnegOrthant n)) ConvexSpace.ofModule)
        P.toMinmax (x, p) : EReal)) = (P.obj x : EReal) := by
  let e : nonnegOrthant n × (Fin m → ℝ) ≃ (Fin n → NNReal) × (Fin m → ℝ) :=
    { toFun := fun p ↦ (toNNRealVec p.1, p.2)
      invFun := fun q ↦ (⟨fun i ↦ (q.1 i : ℝ), fun i ↦ (q.1 i).2⟩, q.2)
      left_inv := fun p ↦ Prod.ext (Subtype.ext rfl) rfl
      right_inv := fun q ↦ Prod.ext (funext fun _ ↦ Subtype.ext rfl) rfl }
  have hsup :
      (⨆ p : nonnegOrthant n × (Fin m → ℝ),
        (@MinmaxProblem.payoff _ _ ConvexSpace.ofModule
          (@Prod.instConvexSpace (R := ℝ) (X := nonnegOrthant n) (Y := Fin m → ℝ) _ _ _
            (convexSpaceOfConvex (convex_nonnegOrthant n)) ConvexSpace.ofModule)
          P.toMinmax (x, p) : EReal)) =
        ⨆ q : (Fin n → NNReal) × (Fin m → ℝ), (P.lagrangian x q.1 q.2 : EReal) :=
    e.iSup_congr fun p ↦ rfl
  rw [hsup]
  exact P.iSup_lagrangian_eq_of_isFeasible hx

/-- For an infeasible point $x$, the supremum of the minmax payoff `P.toMinmax.payoff (x, -)` over
$\mathbb{R}^n_+ \times \mathbb{R}^m$ equals $+\infty$ (`convex.tex`, line 68). -/
theorem StandardConvexProblem.toMinmax_iSup_eq_top_of_not_isFeasible {k n m : ℕ}
    (P : StandardConvexProblem k n m) {x : Fin k → ℝ} (hx : ¬ P.IsFeasible x) :
    (⨆ p : nonnegOrthant n × (Fin m → ℝ),
      (@MinmaxProblem.payoff _ _ ConvexSpace.ofModule
        (@Prod.instConvexSpace (R := ℝ) (X := nonnegOrthant n) (Y := Fin m → ℝ) _ _ _
          (convexSpaceOfConvex (convex_nonnegOrthant n)) ConvexSpace.ofModule)
        P.toMinmax (x, p) : EReal)) = ⊤ := by
  let e : nonnegOrthant n × (Fin m → ℝ) ≃ (Fin n → NNReal) × (Fin m → ℝ) :=
    { toFun := fun p ↦ (toNNRealVec p.1, p.2)
      invFun := fun q ↦ (⟨fun i ↦ (q.1 i : ℝ), fun i ↦ (q.1 i).2⟩, q.2)
      left_inv := fun p ↦ Prod.ext (Subtype.ext rfl) rfl
      right_inv := fun q ↦ Prod.ext (funext fun _ ↦ Subtype.ext rfl) rfl }
  have hsup :
      (⨆ p : nonnegOrthant n × (Fin m → ℝ),
        (@MinmaxProblem.payoff _ _ ConvexSpace.ofModule
          (@Prod.instConvexSpace (R := ℝ) (X := nonnegOrthant n) (Y := Fin m → ℝ) _ _ _
            (convexSpaceOfConvex (convex_nonnegOrthant n)) ConvexSpace.ofModule)
          P.toMinmax (x, p) : EReal)) =
        ⨆ q : (Fin n → NNReal) × (Fin m → ℝ), (P.lagrangian x q.1 q.2 : EReal) :=
    e.iSup_congr fun p ↦ rfl
  rw [hsup]
  exact P.iSup_lagrangian_eq_top_of_not_isFeasible hx

section AffineSecondArg

private lemma isConvexSet_of_convex {V : Type*} [AddCommGroup V] [Module ℝ V]
    {A : Set V} (hA : Convex ℝ A) :
    @IsConvexSet ℝ V _ _ _ ConvexSpace.ofModule A := by
  let _ : ConvexSpace ℝ V := ConvexSpace.ofModule
  let _ : IsModuleConvexSpace ℝ V := IsModuleConvexSpace.of_module
  exact IsConvexSet.of_convexCombPair_mem fun a b ha hb hab u hu v hv ↦ by
    rw [convexCombPair_eq_sum]
    exact hA hu hv ha hb hab

private lemma mem_interior_add_smul_small {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    {A : Set V} {a₀ : V} (ha₀ : a₀ ∈ interior A) (v : V) :
    ∃ t : ℝ, 0 < t ∧ a₀ + t • v ∈ A ∧ a₀ + (-t) • v ∈ A := by
  have hcont : Continuous fun t : ℝ ↦ a₀ + t • v :=
    continuous_const.add (continuous_id.smul continuous_const)
  have h0 : a₀ + (0 : ℝ) • v ∈ interior A := by simpa using ha₀
  have hnhds : {t : ℝ | a₀ + t • v ∈ interior A} ∈ nhds (0 : ℝ) :=
    hcont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds h0)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp hnhds
  refine ⟨δ / 2, half_pos hδ_pos, ?_, ?_⟩
  · refine interior_subset (hball ?_)
    simp [Real.dist_eq, abs_of_pos (half_pos hδ_pos), half_lt_self hδ_pos]
  · refine interior_subset (hball ?_)
    simp [Real.dist_eq, abs_neg, abs_of_pos (half_pos hδ_pos), half_lt_self hδ_pos]

/-- If $(X, A, L)$ is a minmax problem where $A \subseteq V$ is a convex subset with nonempty
interior in a real topological vector space $V$ and $L(x, -) : A \to \mathbb{R}$ is affine for
each $x \in X$, then there exist unique $f : X \to \mathbb{R}$ and $g : X \to V^*$ such that
$L(x, a) = f(x) + \langle g(x), a \rangle$ for all $x \in X, a \in A$. Moreover, if $0 \in A$,
then $f$ is convex (Proposition `efr-002H`). -/
theorem existsUnique_affine_decomp {X V : Type*} [ConvexSpace ℝ X]
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    {A : Set V} (hA : Convex ℝ A) (hint : (interior A).Nonempty)
    (L : @MinmaxProblem X A _ (convexSpaceOfConvex hA))
    (haff : let _ : ConvexSpace ℝ A := convexSpaceOfConvex hA
      ∀ x : X, IsAffineMap ℝ (fun a : A ↦ L.payoff (x, a))) :
    let _ : ConvexSpace ℝ A := convexSpaceOfConvex hA
    (∃! p : (X → ℝ) × (X → (V →ₗ[ℝ] ℝ)),
      ∀ (x : X) (a : A), L.payoff (x, a) = p.1 x + p.2 x a.1) ∧
    ((0 : V) ∈ A → ∀ (f : X → ℝ) (g : X → (V →ₗ[ℝ] ℝ)),
      (∀ (x : X) (a : A), L.payoff (x, a) = f x + g x a.1) → IsConvexFn f) := by
  let _ : ConvexSpace ℝ V := ConvexSpace.ofModule
  let _ : ConvexSpace ℝ A := convexSpaceOfConvex hA
  obtain ⟨a₀, ha₀_int⟩ := hint
  have ha₀ : a₀ ∈ A := interior_subset ha₀_int
  have hval : IsAffineMap ℝ ((↑) : A → V) := isAffineMap_subtypeVal A (isConvexSet_of_convex hA)
  have hscale : ∀ (x : X) (v : V) (t : ℝ) (ht : a₀ + t • v ∈ A) (c : ℝ)
      (hc0 : 0 ≤ c) (hc1 : c ≤ 1),
      ∃ hct : a₀ + (c * t) • v ∈ A,
        L.payoff (x, ⟨a₀ + (c * t) • v, hct⟩) - L.payoff (x, ⟨a₀, ha₀⟩) =
          c * (L.payoff (x, ⟨a₀ + t • v, ht⟩) - L.payoff (x, ⟨a₀, ha₀⟩)) := by
    intro x v t ht c hc0 hc1
    have hmem : a₀ + (c * t) • v ∈ A := by
      have hc := hA ha₀ ht (sub_nonneg.mpr hc1) hc0 (sub_add_cancel 1 c)
      have heq : (1 - c) • a₀ + c • (a₀ + t • v) = a₀ + (c * t) • v := by module
      rwa [heq] at hc
    refine ⟨hmem, ?_⟩
    have hpair_eq : (⟨a₀ + (c * t) • v, hmem⟩ : A) =
        convexCombPair (1 - c) c (sub_nonneg.mpr hc1) hc0 (sub_add_cancel 1 c)
          ⟨a₀, ha₀⟩ ⟨a₀ + t • v, ht⟩ := by
      apply Subtype.ext
      rw [hval.map_convexCombPair, convexCombPair_eq_sum]
      module
    have hmap := (haff x).map_convexCombPair (sub_nonneg.mpr hc1) hc0 (sub_add_cancel 1 c)
      ⟨a₀, ha₀⟩ ⟨a₀ + t • v, ht⟩
    rw [← hpair_eq, convexCombPair_eq_sum] at hmap
    simp only [smul_eq_mul] at hmap
    linarith
  have hslope_eq : ∀ (x : X) (v : V) (s t : ℝ) (hs0 : 0 < s) (ht0 : 0 < t)
      (hs : a₀ + s • v ∈ A) (ht : a₀ + t • v ∈ A),
      (L.payoff (x, ⟨a₀ + s • v, hs⟩) - L.payoff (x, ⟨a₀, ha₀⟩)) / s =
        (L.payoff (x, ⟨a₀ + t • v, ht⟩) - L.payoff (x, ⟨a₀, ha₀⟩)) / t := by
    intro x v s t hs0 ht0 hs ht
    let u := min s t
    have hu0 : 0 < u := lt_min hs0 ht0
    have hus : u / s ≤ 1 := (div_le_one hs0).mpr (min_le_left s t)
    have hut : u / t ≤ 1 := (div_le_one ht0).mpr (min_le_right s t)
    obtain ⟨hu1, h1⟩ := hscale x v s hs (u / s) (div_nonneg hu0.le hs0.le) hus
    obtain ⟨hu2, h2⟩ := hscale x v t ht (u / t) (div_nonneg hu0.le ht0.le) hut
    have hu_mem : a₀ + u • v ∈ A := by
      convert hu1 using 2
      rw [div_mul_cancel₀ _ hs0.ne']
    have heq_pt1 : (⟨a₀ + (u / s * s) • v, hu1⟩ : A) = ⟨a₀ + u • v, hu_mem⟩ := by
      apply Subtype.ext
      simp [div_mul_cancel₀ _ hs0.ne']
    have heq_pt2 : (⟨a₀ + (u / t * t) • v, hu2⟩ : A) = ⟨a₀ + u • v, hu_mem⟩ := by
      apply Subtype.ext
      simp [div_mul_cancel₀ _ ht0.ne']
    rw [heq_pt1] at h1
    rw [heq_pt2] at h2
    have hdiv1 : (L.payoff (x, ⟨a₀ + u • v, hu_mem⟩) - L.payoff (x, ⟨a₀, ha₀⟩)) / u =
        (L.payoff (x, ⟨a₀ + s • v, hs⟩) - L.payoff (x, ⟨a₀, ha₀⟩)) / s := by
      rw [h1]
      field_simp [hu0.ne', hs0.ne']
    have hdiv2 : (L.payoff (x, ⟨a₀ + u • v, hu_mem⟩) - L.payoff (x, ⟨a₀, ha₀⟩)) / u =
        (L.payoff (x, ⟨a₀ + t • v, ht⟩) - L.payoff (x, ⟨a₀, ha₀⟩)) / t := by
      rw [h2]
      field_simp [hu0.ne', ht0.ne']
    exact hdiv1.symm.trans hdiv2
  have hneg_slope : ∀ (x : X) (v : V) (t : ℝ) (ht : a₀ + t • v ∈ A) (hnt : a₀ + (-t) • v ∈ A),
      L.payoff (x, ⟨a₀ + (-t) • v, hnt⟩) - L.payoff (x, ⟨a₀, ha₀⟩) =
        -(L.payoff (x, ⟨a₀ + t • v, ht⟩) - L.payoff (x, ⟨a₀, ha₀⟩)) := by
    intro x v t ht hnt
    have hhalf : (0 : ℝ) ≤ (2 : ℝ)⁻¹ := by norm_num
    have hsum : (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ = 1 := by norm_num
    have hmid : (⟨a₀, ha₀⟩ : A) = convexCombPair (2 : ℝ)⁻¹ (2 : ℝ)⁻¹ hhalf hhalf hsum
        ⟨a₀ + t • v, ht⟩ ⟨a₀ + (-t) • v, hnt⟩ := by
      apply Subtype.ext
      rw [hval.map_convexCombPair, convexCombPair_eq_sum]
      module
    have hmap := (haff x).map_convexCombPair hhalf hhalf hsum
      ⟨a₀ + t • v, ht⟩ ⟨a₀ + (-t) • v, hnt⟩
    rw [← hmid, convexCombPair_eq_sum] at hmap
    simp only [smul_eq_mul] at hmap
    linarith
  choose t_wit ht_pos ht_mem hnt_mem using mem_interior_add_smul_small ha₀_int
  let gFun : X → V → ℝ := fun x v ↦
    (L.payoff (x, ⟨a₀ + t_wit v • v, ht_mem v⟩) - L.payoff (x, ⟨a₀, ha₀⟩)) / t_wit v
  have hg_eval : ∀ (x : X) (v : V) (t : ℝ) (ht0 : 0 < t) (ht : a₀ + t • v ∈ A),
      gFun x v = (L.payoff (x, ⟨a₀ + t • v, ht⟩) - L.payoff (x, ⟨a₀, ha₀⟩)) / t :=
    fun x v t ht0 ht ↦ hslope_eq x v (t_wit v) t (ht_pos v) ht0 (ht_mem v) ht
  have hg_neg : ∀ (x : X) (v : V), gFun x (-v) = -gFun x v := by
    intro x v
    have hmem1 : a₀ + t_wit v • (-v) ∈ A := by
      convert hnt_mem v using 2
      module
    rw [hg_eval x (-v) (t_wit v) (ht_pos v) hmem1]
    have heq_pt : (⟨a₀ + t_wit v • (-v), hmem1⟩ : A) = ⟨a₀ + (-t_wit v) • v, hnt_mem v⟩ := by
      apply Subtype.ext
      module
    rw [heq_pt, hneg_slope x v (t_wit v) (ht_mem v) (hnt_mem v), neg_div]
  have hg_smul : ∀ (x : X) (c : ℝ) (v : V), gFun x (c • v) = c * gFun x v := by
    intro x c v
    rcases lt_trichotomy c 0 with hc | rfl | hc
    · have hpos : 0 < -c := neg_pos.mpr hc
      have hcv : -(c • v) = (-c) • v := by module
      have h1 : gFun x (c • v) = -gFun x ((-c) • v) := by
        rw [← hcv, hg_neg, neg_neg]
      rw [h1]
      let t := t_wit ((-c) • v)
      have ht0 : 0 < t := ht_pos ((-c) • v)
      have hmem : a₀ + ((-c) * t) • v ∈ A := by
        convert ht_mem ((-c) • v) using 2
        module
      rw [hg_eval x v ((-c) * t) (mul_pos hpos ht0) hmem]
      dsimp [gFun, t]
      have hval_eq : L.payoff (x, ⟨a₀ + t_wit ((-c) • v) • ((-c) • v), ht_mem ((-c) • v)⟩) =
          L.payoff (x, ⟨a₀ + ((-c) * t_wit ((-c) • v)) • v, hmem⟩) := by
        congr 2
        apply Subtype.ext
        module
      rw [hval_eq]
      generalize L.payoff (x, ⟨a₀ + (-c * t_wit (-c • v)) • v, hmem⟩) -
        L.payoff (x, ⟨a₀, ha₀⟩) = num
      field_simp [ht0.ne', hc.ne']
      rw [mul_comm num c, mul_div_mul_left _ _ hc.ne]
    · simp only [zero_smul, zero_mul]
      have h0mem : a₀ + (1 : ℝ) • (0 : V) ∈ A := by simpa using ha₀
      rw [hg_eval x 0 1 zero_lt_one h0mem]
      have h0eq : (⟨a₀ + (1 : ℝ) • (0 : V), h0mem⟩ : A) = ⟨a₀, ha₀⟩ := by
        apply Subtype.ext
        simp
      rw [h0eq]
      simp
    · let t := t_wit (c • v)
      have ht0 : 0 < t := ht_pos (c • v)
      have hmem : a₀ + (c * t) • v ∈ A := by
        convert ht_mem (c • v) using 2
        module
      rw [hg_eval x v (c * t) (mul_pos hc ht0) hmem]
      dsimp [gFun, t]
      have hval_eq : L.payoff (x, ⟨a₀ + t_wit (c • v) • (c • v), ht_mem (c • v)⟩) =
          L.payoff (x, ⟨a₀ + (c * t_wit (c • v)) • v, hmem⟩) := by
        congr 2
        apply Subtype.ext
        module
      rw [hval_eq]
      generalize L.payoff (x, ⟨a₀ + (c * t_wit (c • v)) • v, hmem⟩) -
        L.payoff (x, ⟨a₀, ha₀⟩) = num
      field_simp [ht0.ne', hc.ne']
  have hg_add : ∀ (x : X) (u v : V), gFun x (u + v) = gFun x u + gFun x v := by
    intro x u v
    let t := min (t_wit u) (t_wit v)
    have ht0 : 0 < t := lt_min (ht_pos u) (ht_pos v)
    have htu : a₀ + t • u ∈ A := by
      obtain ⟨hmem, _⟩ := hscale x u (t_wit u) (ht_mem u) (t / t_wit u)
        (div_nonneg ht0.le (ht_pos u).le) ((div_le_one (ht_pos u)).mpr (min_le_left _ _))
      convert hmem using 2
      rw [div_mul_cancel₀ _ (ht_pos u).ne']
    have htv : a₀ + t • v ∈ A := by
      obtain ⟨hmem, _⟩ := hscale x v (t_wit v) (ht_mem v) (t / t_wit v)
        (div_nonneg ht0.le (ht_pos v).le) ((div_le_one (ht_pos v)).mpr (min_le_right _ _))
      convert hmem using 2
      rw [div_mul_cancel₀ _ (ht_pos v).ne']
    have hhalf : (0 : ℝ) ≤ (2 : ℝ)⁻¹ := by norm_num
    have hsum : (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ = 1 := by norm_num
    have huv_mem : a₀ + (t / 2) • (u + v) ∈ A := by
      have hc := hA htu htv hhalf hhalf hsum
      have heq : (2 : ℝ)⁻¹ • (a₀ + t • u) + (2 : ℝ)⁻¹ • (a₀ + t • v) =
          a₀ + (t / 2) • (u + v) := by module
      rwa [heq] at hc
    have hmid : (⟨a₀ + (t / 2) • (u + v), huv_mem⟩ : A) =
        convexCombPair (2 : ℝ)⁻¹ (2 : ℝ)⁻¹ hhalf hhalf hsum
          ⟨a₀ + t • u, htu⟩ ⟨a₀ + t • v, htv⟩ := by
      apply Subtype.ext
      rw [hval.map_convexCombPair, convexCombPair_eq_sum]
      module
    have hmap := (haff x).map_convexCombPair hhalf hhalf hsum
      ⟨a₀ + t • u, htu⟩ ⟨a₀ + t • v, htv⟩
    rw [← hmid, convexCombPair_eq_sum] at hmap
    simp only [smul_eq_mul] at hmap
    rw [hg_eval x (u + v) (t / 2) (half_pos ht0) huv_mem,
      hg_eval x u t ht0 htu, hg_eval x v t ht0 htv]
    field_simp [ht0.ne']
    linarith
  let g : X → (V →ₗ[ℝ] ℝ) := fun x ↦
    { toFun := gFun x
      map_add' := hg_add x
      map_smul' := fun c v ↦ by simpa [RingHom.id_apply, smul_eq_mul] using hg_smul x c v }
  let f : X → ℝ := fun x ↦ L.payoff (x, ⟨a₀, ha₀⟩) - g x a₀
  have hrep : ∀ (x : X) (a : A), L.payoff (x, a) = f x + g x a.1 := by
    intro x a
    have h1mem : a₀ + (1 : ℝ) • (a.1 - a₀) ∈ A := by
      convert a.2 using 1
      module
    have hg1 := hg_eval x (a.1 - a₀) 1 zero_lt_one h1mem
    have ha_eq : (⟨a₀ + (1 : ℝ) • (a.1 - a₀), h1mem⟩ : A) = a := by
      apply Subtype.ext
      module
    rw [ha_eq, div_one] at hg1
    have hglin : g x (a.1 - a₀) = g x a.1 - g x a₀ := map_sub (g x) a.1 a₀
    change g x (a.1 - a₀) = L.payoff (x, a) - L.payoff (x, ⟨a₀, ha₀⟩) at hg1
    dsimp [f]
    linarith
  refine ⟨⟨(f, g), hrep, ?_⟩, ?_⟩
  · rintro ⟨f', g'⟩ hrep'
    have hg_eq : g' = g := by
      ext x v
      let t := t_wit v
      have ht0 : 0 < t := ht_pos v
      have h1 := hrep' x ⟨a₀ + t • v, ht_mem v⟩
      have h2 := hrep' x ⟨a₀, ha₀⟩
      have h3 := hrep x ⟨a₀ + t • v, ht_mem v⟩
      have h4 := hrep x ⟨a₀, ha₀⟩
      have hdiff1 : g' x (a₀ + t • v) - g' x a₀ = t * g' x v := by
        rw [map_add, map_smul, smul_eq_mul]
        ring
      have hdiff2 : g x (a₀ + t • v) - g x a₀ = t * g x v := by
        rw [map_add, map_smul, smul_eq_mul]
        ring
      have hmul : t * g' x v = t * g x v := by linarith
      exact mul_left_cancel₀ ht0.ne' hmul
    subst hg_eq
    have hf_eq : f' = f := by
      ext x
      have h1 := hrep' x ⟨a₀, ha₀⟩
      have h2 := hrep x ⟨a₀, ha₀⟩
      linarith
    subst hf_eq
    rfl
  · intro h0 f₁ g₁ hrep₁
    have hf₁_eq : f₁ = fun x ↦ L.payoff (x, ⟨0, h0⟩) := by
      ext x
      have h := hrep₁ x ⟨0, h0⟩
      simp at h
      exact h.symm
    rw [hf₁_eq]
    exact L.convex_left ⟨0, h0⟩

/-- In an affine-in-second-argument decomposition $L(x, a) = f(x) + \langle g(x), a \rangle$
(Proposition `efr-002H`), if $v \in V$ admits a ray $a_1 + [0, \infty) v \subseteq A$ (for
example when $v \in \mathbb{R}^n_+$ in `nonnegOrthant`, when $A$ is a cone containing $v$, or
when $A = V$), then $x \mapsto \langle g(x), v \rangle$ is convex on $X$. -/
theorem existsUnique_affine_decomp_ray_convex {X V : Type*} [ConvexSpace ℝ X]
    [AddCommGroup V] [Module ℝ V] {A : Set V} (hA : Convex ℝ A)
    (L : @MinmaxProblem X A _ (convexSpaceOfConvex hA))
    {f : X → ℝ} {g : X → Module.Dual ℝ V}
    (hrep : let _ : ConvexSpace ℝ A := convexSpaceOfConvex hA
      ∀ (x : X) (a : A), L.payoff (x, a) = f x + g x a.1)
    {v : V} (hray : ∃ a₁ ∈ A, ∀ t : ℝ, 0 ≤ t → a₁ + t • v ∈ A) :
    IsConvexFn (fun x ↦ g x v) := by
  let _ : ConvexSpace ℝ A := convexSpaceOfConvex hA
  obtain ⟨a₁, _, hmem⟩ := hray
  intro x₁ x₂ θ h0 h1
  let x := convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1) x₁ x₂
  change g x v ≤ θ * g x₁ v + (1 - θ) * g x₂ v
  by_contra hlt
  push Not at hlt
  let D : ℝ := g x v - (θ * g x₁ v + (1 - θ) * g x₂ v)
  have hD : 0 < D := sub_pos.mpr hlt
  let C : ℝ :=
    (θ * (f x₁ + g x₁ a₁) + (1 - θ) * (f x₂ + g x₂ a₁)) - (f x + g x a₁)
  let t : ℝ := max 1 ((C + 1) / D)
  have ht0 : 0 ≤ t := zero_le_one.trans (le_max_left 1 _)
  have ht_mem : a₁ + t • v ∈ A := hmem t ht0
  have hconv := L.convex_left ⟨a₁ + t • v, ht_mem⟩ x₁ x₂ θ h0 h1
  change L.payoff (x, ⟨a₁ + t • v, ht_mem⟩) ≤
    θ * L.payoff (x₁, ⟨a₁ + t • v, ht_mem⟩) +
      (1 - θ) * L.payoff (x₂, ⟨a₁ + t • v, ht_mem⟩) at hconv
  rw [hrep x ⟨a₁ + t • v, ht_mem⟩, hrep x₁ ⟨a₁ + t • v, ht_mem⟩,
    hrep x₂ ⟨a₁ + t • v, ht_mem⟩] at hconv
  have hlin : ∀ y : X, g y (a₁ + t • v) = g y a₁ + t * g y v := fun y ↦ by
    rw [map_add, map_smul, smul_eq_mul]
  rw [hlin x, hlin x₁, hlin x₂] at hconv
  have hbound : t * D ≤ C := by
    have hstep : t * D - C =
        (f x + (g x a₁ + t * g x v)) -
          (θ * (f x₁ + (g x₁ a₁ + t * g x₁ v)) +
            (1 - θ) * (f x₂ + (g x₂ a₁ + t * g x₂ v))) := by
      dsimp only [D, C]
      ring
    linarith
  have ht_ge : (C + 1) / D ≤ t := le_max_right 1 _
  have hmul : C + 1 ≤ t * D := by
    have h1 := mul_le_mul_of_nonneg_right ht_ge hD.le
    rwa [div_mul_cancel₀ _ hD.ne'] at h1
  linarith

/-- When $A = V$ (`A = Set.univ`), every direction $v \in V$ and $-v$ satisfy the ray containment
condition, so in the affine decomposition $L(x, a) = f(x) + \langle g(x), a \rangle$ the
function $x \mapsto \langle g(x), v \rangle$ is both convex and concave (and hence affine;
Proposition `efr-002H`). -/
theorem existsUnique_affine_decomp_affine_of_univ {X V : Type*} [ConvexSpace ℝ X]
    [AddCommGroup V] [Module ℝ V] {A : Set V} (hA : Convex ℝ A) (huniv : A = Set.univ)
    (L : @MinmaxProblem X A _ (convexSpaceOfConvex hA))
    {f : X → ℝ} {g : X → Module.Dual ℝ V}
    (hrep : let _ : ConvexSpace ℝ A := convexSpaceOfConvex hA
      ∀ (x : X) (a : A), L.payoff (x, a) = f x + g x a.1) :
    ∀ v : V, IsConvexFn (fun x ↦ g x v) ∧ IsConcaveFn (fun x ↦ g x v) := by
  let _ : ConvexSpace ℝ A := convexSpaceOfConvex hA
  intro v
  refine ⟨existsUnique_affine_decomp_ray_convex hA L hrep ⟨0, by simp [huniv]⟩, ?_⟩
  have hneg : IsConvexFn (fun x ↦ g x (-v)) :=
    existsUnique_affine_decomp_ray_convex hA L hrep ⟨0, by simp [huniv]⟩
  have heq : (-fun x ↦ g x v) = fun x ↦ g x (-v) := by
    ext x
    simp
  change IsConvexFn (-fun x ↦ g x v)
  rw [heq]
  exact hneg

/-- When $X$ is a real vector space and $A = V$ (`A = Set.univ`), the dual-valued map
$g : X \to V^*$ in the affine-in-second-argument decomposition
$L(x, a) = f(x) + \langle g(x), a \rangle$ is affine in $x$ in the sense of `IsVectorAffine g`
(Proposition `efr-002H`). -/
theorem existsUnique_affine_decomp_vectorAffine_of_univ {X V : Type*}
    [AddCommGroup X] [Module ℝ X] [ConvexSpace ℝ X] [IsModuleConvexSpace ℝ X]
    [AddCommGroup V] [Module ℝ V] {A : Set V} (hA : Convex ℝ A) (huniv : A = Set.univ)
    (L : @MinmaxProblem X A _ (convexSpaceOfConvex hA))
    {f : X → ℝ} {g : X → Module.Dual ℝ V}
    (hrep : let _ : ConvexSpace ℝ A := convexSpaceOfConvex hA
      ∀ (x : X) (a : A), L.payoff (x, a) = f x + g x a.1) :
    IsVectorAffine g := by
  let _ : ConvexSpace ℝ ℝ := ConvexSpace.ofModule
  let _ : IsModuleConvexSpace ℝ ℝ := IsModuleConvexSpace.of_module
  have haff_eval : ∀ v : V, IsVectorAffine (fun x ↦ g x v) := by
    intro v
    obtain ⟨hconv, hconc⟩ := existsUnique_affine_decomp_affine_of_univ hA huniv L hrep v
    refine (isVectorAffine_iff_isAffineMap _).mpr ⟨fun w ↦ ?_⟩
    have hle : g w.sConvexComb v ≤ (w.map (fun x ↦ g x v)).sConvexComb := by
      rw [← iConvexComb_id w, sConvexComb_map, iConvexComb_eq_sum]
      simpa [smul_eq_mul] using hconv.map_iConvexComb_le w id
    have hge : (w.map (fun x ↦ g x v)).sConvexComb ≤ g w.sConvexComb v := by
      rw [← iConvexComb_id w, sConvexComb_map, iConvexComb_eq_sum]
      have hneg := hconc.map_iConvexComb_le w id
      simp only [id_eq, Pi.neg_apply, mul_neg, Finsupp.sum_neg, neg_le_neg_iff] at hneg
      simpa [smul_eq_mul] using hneg
    exact le_antisymm hle hge
  intro n w x hw
  ext v
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  exact haff_eval v n w x hw

end AffineSecondArg

end MinmaxCategory

section Witnesses

/-- Non-degenerate witness exhibiting a nontrivial `StandardConvexProblem 1 1 1` with
$f_0(x) = x_0^2$, $f_1(x) = x_0 - 1 \le 0$, and $g_1(x) = x_0 - 1/2 = 0$, together with a
feasible point $x = 1/2$, an infeasible point $x' = 2$, their Lagrangian suprema, and the induced
minmax problem `P.toMinmax`. -/
theorem standardConvexProblem_nondegenerate_witness :
    let instX : ConvexSpace ℝ (Fin 1 → ℝ) := ConvexSpace.ofModule
    let instY : ConvexSpace ℝ (nonnegOrthant 1 × (Fin 1 → ℝ)) :=
      @Prod.instConvexSpace (R := ℝ) (X := nonnegOrthant 1) (Y := Fin 1 → ℝ) _ _ _
        (convexSpaceOfConvex (convex_nonnegOrthant 1)) ConvexSpace.ofModule
    ∃ (P : StandardConvexProblem 1 1 1) (x x' : Fin 1 → ℝ),
      P.IsFeasible x ∧
      ¬ P.IsFeasible x' ∧
      P.obj x ≠ P.obj x' ∧
      (⨆ p : (Fin 1 → NNReal) × (Fin 1 → ℝ),
        (P.lagrangian x p.1 p.2 : EReal)) = (P.obj x : EReal) ∧
      (⨆ p : (Fin 1 → NNReal) × (Fin 1 → ℝ),
        (P.lagrangian x' p.1 p.2 : EReal)) = ⊤ ∧
      @MinmaxProblem.payoff _ _ instX instY P.toMinmax (x, (⟨0, fun _ ↦ le_rfl⟩, 0)) = P.obj x ∧
      @MinmaxProblem.payoff _ _ instX instY P.toMinmax
        (x, (⟨fun _ ↦ 1, fun _ ↦ zero_le_one⟩, 0)) < P.obj x := by
  intro instX instY
  let P : StandardConvexProblem 1 1 1 :=
    { obj := fun x ↦ (x 0) ^ 2
      ineq := fun _ x ↦ x 0 - 1
      eq := fun _ x ↦ x 0 - 1 / 2
      convex_obj := ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
        have hdiff : a * (x 0) ^ 2 + b * (y 0) ^ 2 - (a * x 0 + b * y 0) ^ 2 =
            a * b * (x 0 - y 0) ^ 2 := by
          have h1 : a - a ^ 2 = a * b := by
            calc
              a - a ^ 2 = a * (1 - a) := by ring
              _ = a * b := by rw [← hab]; ring
          have h2 : b - b ^ 2 = a * b := by
            calc
              b - b ^ 2 = b * (1 - b) := by ring
              _ = a * b := by rw [← hab]; ring
          calc
            a * (x 0) ^ 2 + b * (y 0) ^ 2 - (a * x 0 + b * y 0) ^ 2
                = (a - a ^ 2) * (x 0) ^ 2 + (b - b ^ 2) * (y 0) ^ 2 -
                    2 * (a * b) * (x 0 * y 0) := by ring
            _ = (a * b) * (x 0) ^ 2 + (a * b) * (y 0) ^ 2 -
                    2 * (a * b) * (x 0 * y 0) := by rw [h1, h2]
            _ = a * b * (x 0 - y 0) ^ 2 := by ring
        have hnonneg : 0 ≤ a * b * (x 0 - y 0) ^ 2 := by positivity
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith⟩
      convex_ineq := fun _ ↦ ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have h1 : a * (x 0 - 1) + b * (y 0 - 1) = a * x 0 + b * y 0 - (a + b) := by ring
        rw [h1, hab]⟩
      affine_eq := fun _ n w x hw ↦ by
        dsimp only
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have hsub : ∑ i, w i * (x i 0 - 1 / 2) =
            (∑ i, w i * x i 0) - (∑ i, w i) * (1 / 2) := by
          simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        rw [hsub, hw, one_mul] }
  let x : Fin 1 → ℝ := fun _ ↦ 1 / 2
  let x' : Fin 1 → ℝ := fun _ ↦ 2
  have hx : P.IsFeasible x := ⟨fun _ ↦ by norm_num [P, x], fun _ ↦ by norm_num [P, x]⟩
  have hx' : ¬ P.IsFeasible x' := fun h ↦ by
    have h0 := h.1 0
    dsimp [P, x'] at h0
    norm_num at h0
  refine ⟨P, x, x', hx, hx', ?_, P.iSup_lagrangian_eq_of_isFeasible hx,
    P.iSup_lagrangian_eq_top_of_not_isFeasible hx', ?_, ?_⟩
  · dsimp [P, x, x']
    norm_num
  · dsimp only [StandardConvexProblem.toMinmax, StandardConvexProblem.lagrangian]
    simp only [coe_toNNRealVec, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  · dsimp only [StandardConvexProblem.toMinmax, StandardConvexProblem.lagrangian, P, x]
    simp only [Fin.sum_univ_one, coe_toNNRealVec, Pi.zero_apply, zero_mul, add_zero]
    norm_num

/-- Non-degenerate witness verifying `existsUnique_affine_decomp` on $X = \mathbb{R}$,
$A = (-1, 1) \subset \mathbb{R}$, and $L(x, a) = x^2 (1 + a)$: here $0 \in A$, the unique
decomposition has $f(x) = x^2$ (convex and non-constant) and $g(x)(v) = x^2 v$, for which
$x \mapsto g(x)(1) = x^2$ is convex while $x \mapsto g(x)(-1) = -x^2$ is not convex (illustrating
why `Proposition efr-002H` requires $0 \in A$ and ray hypotheses). -/
theorem existsUnique_affine_decomp_nondegenerate_witness :
    let _ : ConvexSpace ℝ ℝ := ConvexSpace.ofModule
    let A : Set ℝ := Set.Ioo (-1 : ℝ) 1
    have hA : Convex ℝ A := convex_Ioo (-1 : ℝ) 1
    let _ : ConvexSpace ℝ A := convexSpaceOfConvex hA
    (interior A).Nonempty ∧
      (0 : ℝ) ∈ A ∧
      ∃ (L : @MinmaxProblem ℝ A _ (convexSpaceOfConvex hA)),
        (∀ x : ℝ, IsAffineMap ℝ (fun a : A ↦ L.payoff (x, a))) ∧
        ∃ (f : ℝ → ℝ) (g : ℝ → Module.Dual ℝ ℝ),
          (∀ (x : ℝ) (a : A), L.payoff (x, a) = f x + g x a.1) ∧
          (∀ p : (ℝ → ℝ) × (ℝ → (ℝ →ₗ[ℝ] ℝ)),
            (∀ (x : ℝ) (a : A), L.payoff (x, a) = p.1 x + p.2 x a.1) → p = (f, g)) ∧
          (IsConvexFn f ∧ f 0 < f 1) ∧
          IsConvexFn (fun x ↦ g x 1) ∧
          ¬ IsConvexFn (fun x ↦ g x (-1)) := by
  intro _ A hA _
  let _ : IsModuleConvexSpace ℝ ℝ := IsModuleConvexSpace.of_module
  have hint : (interior A).Nonempty :=
    ⟨0, by rw [IsOpen.interior_eq isOpen_Ioo]; simp only [Set.mem_Ioo]; norm_num⟩
  have h0 : (0 : ℝ) ∈ A := by
    simp only [A, Set.mem_Ioo]
    norm_num
  have haff_fn : ∀ x : ℝ, IsAffineMap ℝ (fun a : A ↦ x ^ 2 * (1 + a.1)) := by
    intro x
    have hvec : IsVectorAffine (fun a : ℝ ↦ x ^ 2 * (1 + a)) := by
      intro n w v hw
      dsimp only
      simp only [smul_eq_mul]
      calc
        x ^ 2 * (1 + ∑ i, w i * v i)
            = x ^ 2 * (∑ i, w i) + x ^ 2 * (∑ i, w i * v i) := by rw [hw]; ring
        _ = ∑ i, w i * (x ^ 2 * (1 + v i)) := by
              simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hmap := (isVectorAffine_iff_isAffineMap (fun a : ℝ ↦ x ^ 2 * (1 + a))).mp hvec
    have hval := isAffineMap_subtypeVal A (isConvexSet_of_convex hA)
    exact hmap.comp hval
  let L : @MinmaxProblem ℝ A _ (convexSpaceOfConvex hA) :=
    { payoff := fun p ↦ p.1 ^ 2 * (1 + p.2.1)
      convex_left := fun a x₁ x₂ θ h0θ h1θ ↦ by
        dsimp only
        rw [convexCombPair_eq_sum]
        have ha_pos : 0 < 1 + a.1 := by linarith [a.2.1]
        have hsq : (θ * x₁ + (1 - θ) * x₂) ^ 2 ≤ θ * x₁ ^ 2 + (1 - θ) * x₂ ^ 2 := by
          have hdiff : θ * x₁ ^ 2 + (1 - θ) * x₂ ^ 2 - (θ * x₁ + (1 - θ) * x₂) ^ 2 =
              θ * (1 - θ) * (x₁ - x₂) ^ 2 := by ring
          have hnonneg : 0 ≤ θ * (1 - θ) * (x₁ - x₂) ^ 2 :=
            mul_nonneg (mul_nonneg h0θ (sub_nonneg.mpr h1θ)) (sq_nonneg _)
          linarith
        simp only [smul_eq_mul]
        nlinarith
      concave_right := fun x ↦ IsConcaveFn.of_isAffineMap (haff_fn x) }
  have haff : ∀ x : ℝ, IsAffineMap ℝ (fun a : A ↦ L.payoff (x, a)) := haff_fn
  let f : ℝ → ℝ := fun x ↦ x ^ 2
  let g : ℝ → Module.Dual ℝ ℝ := fun x ↦ (x ^ 2) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
  have hrep : ∀ (x : ℝ) (a : A), L.payoff (x, a) = f x + g x a.1 := by
    intro x a
    dsimp [L, f, g]
    ring
  have hdec := existsUnique_affine_decomp hA hint L haff
  have hf_conv : IsConvexFn f := hdec.2 h0 f g hrep
  refine ⟨hint, h0, L, haff, f, g, hrep, fun p hp ↦ hdec.1.unique hp hrep,
    ⟨hf_conv, by dsimp [f]; norm_num⟩, ?_, ?_⟩
  · have heq : (fun x : ℝ ↦ g x 1) = f := by
      ext x
      simp [g, f]
    rw [heq]
    exact hf_conv
  · intro hconv
    have hmid := hconv (1 : ℝ) (-1 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num)
    rw [convexCombPair_eq_sum] at hmid
    dsimp [g] at hmid
    norm_num at hmid

end Witnesses

end Papers.arxiv_2603_09429
