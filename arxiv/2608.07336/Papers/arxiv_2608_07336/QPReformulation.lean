module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Bemporad, Tatiana Tatarenko,
   "Solving Monotone Linear-Quadratic Generalized Nash Equilibrium Problems via Quadratic
   Programming", arXiv:2608.07336 (v1), https://arxiv.org/abs/2608.07336v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.Korpelevich
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2608_07336.ProblemFormulation

import PaperLib.Optimization.NonlinearProgramming.QuadraticAttainment
import PaperLib.Optimization.VariationalAnalysis.PolyhedralOptimality

/-!
# Quadratic Programming Reformulation of Monotone LQ-GNEPs (`arXiv:2608.07336v1`)

Formalization in Lean under standard Lean axioms of Section 3 of Alberto Bemporad and Tatiana
Tatarenko, *Solving Monotone Linear-Quadratic Generalized Nash Equilibrium Problems via Quadratic
Programming* (`arXiv:2608.07336v1`, `main.tex`, lines 199–344).

## Main declarations

In `namespace Papers.arxiv_2608_07336`: `eq_symPart_iff_isSymm`, `potentialQPObj`,
`potentialQPObj_eq_symPart`, `convexOn_potentialQPObj`, `isVGNE_iff_isMinOn_potentialQPObj`,
`primalDualQPObj`, `primalDualQPPackedObj`, `IsPrimalDualQPFeasible`, `primalDualQPFeasibleSet`,
`isConvexPolyhedron_primalDualQPFeasibleSet`, `isClosed_primalDualQPFeasibleSet`,
`convex_primalDualQPFeasibleSet`, `isComplete_primalDualQPFeasibleSet`,
`hasGradientAt_primalDualQPPackedObj`, `continuous_primalDualQPPackedObj`,
`convexOn_primalDualQPPackedObj`, `primalDualQPObj_eq_complSlack`,
`primalDualQPObj_nonneg_of_feasible`, `bddBelow_primalDualQPPackedObj`,
`isJointKKT_iff_isPrimalDualQPFeasible_and_obj_eq_zero`,
`not_exists_isVGNE_of_primalDualQP_infeasible`, `sInf_primalDualQPPackedObj_nonneg`,
`exists_isMinOn_primalDualQP`, `isVGNE_iff_primalDualQPObj_eq_zero_of_isMinOn`,
`lem_qp_reformulation`, `primalDualQPObj_eq_zero_of_isLocalMinOn`,
`primalDualQPObj_eq_zero_of_isMinOn`, `isMinOn_primalDualQP_iff_isJointKKT`,
`nonempty_primalDualQPFeasibleSet_iff_exists_isVGNE`, `sInf_primalDualQPPackedObj_eq_zero`,
`isStronglyMonotoneOperatorOn_pseudogradient_of_posDef`, `exists_isVGNE_and_qp_zero_of_isCompact`,
`existsUnique_isVGNE_and_qp_zero_of_posDef`, `inner_pseudogradient_le_primalDualQPObj_of_feasible`,
`stampacchiaGap_le_of_primalDualQP_le`, `isAppGNE_of_primalDualQP_le`,
`exists_nonPotential_primalDualQP_sol`.

## Source correspondence

Anchored to `main.tex` (lines 199–344):
- `\label{eq:QP-potential}`: `eq_symPart_iff_isSymm`..`isVGNE_iff_isMinOn_potentialQPObj`.
- `\label{eq:QP}`, `\label{eq:equiv}`: `primalDualQPObj`..
  `isJointKKT_iff_isPrimalDualQPFeasible_and_obj_eq_zero`.
- `\label{lem:QP_reformulation}`: `not_exists_isVGNE_of_primalDualQP_infeasible`..
  `sInf_primalDualQPPackedObj_eq_zero`, `exists_nonPotential_primalDualQP_sol`.
- Remark on compact and strongly monotone games (lines 266–273):
  `isStronglyMonotoneOperatorOn_pseudogradient_of_posDef`..
  `existsUnique_isVGNE_and_qp_zero_of_posDef`.
- `\label{lem:eGNE}`, `\label{eq:Gap}`:
  `inner_pseudogradient_le_primalDualQPObj_of_feasible`..`isAppGNE_of_primalDualQP_le`.

## Formalization Notes

None.
-/

public section

open Matrix Set
open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2608_07336

open GameTheory Optimization

/-! ### 1. Potential Game Quadratic Program -/

section PotentialGame

/-- A real square matrix `M` equals its symmetric part `Matrix.symPart M` iff `M.IsSymm`. -/
theorem eq_symPart_iff_isSymm {α : Type*} (M : Matrix α α ℝ) :
    M = Matrix.symPart M ↔ M.IsSymm := by
  refine ⟨fun h ↦ h ▸ isSymm_symPart M, fun h ↦ ?_⟩
  ext i j; rw [symPart_apply, h.apply j i]; ring

variable {ι : Type*} [Fintype ι] {ν : ι → Type*} [∀ i, Fintype (ν i)]

private lemma transpose_mulVec_dotProduct_aux {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) (u : α → ℝ) (w : β → ℝ) : (Mᵀ *ᵥ u) ⬝ᵥ w = u ⬝ᵥ (M *ᵥ w) := by
  rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

/-- Centralized quadratic potential objective $\frac{1}{2} x^\top F x + f^\top x$. -/
noncomputable def potentialQPObj (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ)
    (x : EuclideanSpace ℝ (Σ k, ν k)) : ℝ :=
  (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (F *ᵥ x.ofLp)) + f ⬝ᵥ x.ofLp
theorem potentialQPObj_def (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ)
    (x : EuclideanSpace ℝ (Σ k, ν k)) :
    potentialQPObj F f x = (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (F *ᵥ x.ofLp)) + f ⬝ᵥ x.ofLp := by rfl

/-- `potentialQPObj F f x` coincides with $\frac{1}{2} x^\top F_s x + f^\top x$
(`Matrix.symPart F`). -/
theorem potentialQPObj_eq_symPart (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ)
    (x : EuclideanSpace ℝ (Σ k, ν k)) :
    potentialQPObj F f x =
      (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (Matrix.symPart F *ᵥ x.ofLp)) + f ⬝ᵥ x.ofLp := by
  rw [potentialQPObj_def, dotProduct_symPart_mulVec]

private lemma potentialQPObj_sub_of_isSymm {F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ}
    (hF : F.IsSymm) (f : (Σ k, ν k) → ℝ) (x y : EuclideanSpace ℝ (Σ k, ν k)) :
    potentialQPObj F f y - potentialQPObj F f x =
      inner ℝ (pseudogradient F f x) (y - x) +
        (1 / 2 : ℝ) * ((y - x).ofLp ⬝ᵥ (F *ᵥ (y - x).ofLp)) := by
  set d := (y - x).ofLp
  have hy : y.ofLp = x.ofLp + d := by simp [d]
  have hsymm : x.ofLp ⬝ᵥ (F *ᵥ d) = d ⬝ᵥ (F *ᵥ x.ofLp) := by
    rw [← transpose_mulVec_dotProduct_aux, hF.eq, dotProduct_comm]
  change potentialQPObj F f y - potentialQPObj F f x =
    inner ℝ (pseudogradient F f x) (y - x) + (1 / 2 : ℝ) * (d ⬝ᵥ (F *ᵥ d))
  rw [potentialQPObj_def, potentialQPObj_def, hy, mulVec_add, add_dotProduct, dotProduct_add,
    dotProduct_add, dotProduct_add f, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    ofLp_pseudogradient]
  change (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (F *ᵥ x.ofLp) + x.ofLp ⬝ᵥ (F *ᵥ d) +
      (d ⬝ᵥ (F *ᵥ x.ofLp) + d ⬝ᵥ (F *ᵥ d))) + (f ⬝ᵥ x.ofLp + f ⬝ᵥ d) -
    ((1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (F *ᵥ x.ofLp)) + f ⬝ᵥ x.ofLp) =
    d ⬝ᵥ (F *ᵥ x.ofLp + f) + (1 / 2 : ℝ) * (d ⬝ᵥ (F *ᵥ d))
  rw [dotProduct_add d]; linarith [hsymm, dotProduct_comm f d]

/-- Under `IsMonotonePseudograd F f`, `potentialQPObj F f` is convex on `Set.univ`. -/
theorem convexOn_potentialQPObj {F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ} {f : (Σ k, ν k) → ℝ}
    (hmon : IsMonotonePseudograd F f) : ConvexOn ℝ Set.univ (potentialQPObj F f) := by
  have hconv := Optimization.convexOn_qpObj_of_posSemidef
    ((isMonotonePseudograd_iff_posSemidef_symPart F f).mp hmon) f
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have heq : ∀ w : EuclideanSpace ℝ (Σ k, ν k),
      potentialQPObj F f w = Optimization.qpObj (Matrix.symPart F) f w.ofLp := fun w ↦ by
    rw [potentialQPObj_eq_symPart, Optimization.qpObj_def, add_comm]
  simpa [heq] using hconv.2 (mem_univ x.ofLp) (mem_univ y.ofLp) ha hb hab

/-- **Potential-game v-GNE characterization**: when `F` is symmetric and `IsMonotonePseudograd F f`
holds, `IsVGNE F f A b E e xStar` holds if and only if `xStar` minimizes `potentialQPObj F f` over
`sharedConstraintSet A b E e`. -/
theorem isVGNE_iff_isMinOn_potentialQPObj {μ κ : Type*}
    {F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ} {f : (Σ k, ν k) → ℝ}
    (hF : F.IsSymm) (hmon : IsMonotonePseudograd F f)
    (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ) (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ)
    (xStar : EuclideanSpace ℝ (Σ k, ν k)) :
    IsVGNE F f A b E e xStar ↔
      xStar ∈ sharedConstraintSet A b E e ∧
        IsMinOn (potentialQPObj F f) (sharedConstraintSet A b E e) xStar := by
  have hquad := (isMonotonePseudograd_iff_dotProduct_nonneg F f).mp hmon
  rw [isVGNE_iff]
  refine and_congr_right fun hxStar ↦ ⟨fun hvi y hy ↦ ?_, fun hmin y hy ↦ ?_⟩
  · have hdiff := potentialQPObj_sub_of_isSymm hF f xStar y
    change potentialQPObj F f xStar ≤ potentialQPObj F f y
    linarith [hquad (y - xStar).ofLp, hvi y hy]
  · by_contra hneg; push Not at hneg
    set g := inner ℝ (pseudogradient F f xStar) (y - xStar)
    set q := (y - xStar).ofLp ⬝ᵥ (F *ᵥ (y - xStar).ofLp)
    have hq_nn : 0 ≤ q := hquad (y - xStar).ofLp
    let t : ℝ := min 1 ((-g) / (q + 1))
    have ht_pos : 0 < t := lt_min one_pos (div_pos (neg_pos.mpr hneg) (by linarith))
    let yt : EuclideanSpace ℝ (Σ k, ν k) := (1 - t) • xStar + t • y
    have hyt_mem : yt ∈ sharedConstraintSet A b E e :=
      convex_sharedConstraintSet A b E e hxStar hy (sub_nonneg.mpr (min_le_left _ _)) ht_pos.le
        (sub_add_cancel 1 t)
    have hyt_sub : yt - xStar = t • (y - xStar) := by
      dsimp only [yt]; rw [sub_smul, one_smul, smul_sub]; abel
    have hle : potentialQPObj F f xStar ≤ potentialQPObj F f yt := hmin hyt_mem
    have hdiff := potentialQPObj_sub_of_isSymm hF f xStar yt
    rw [hyt_sub, real_inner_smul_right, WithLp.ofLp_smul, mulVec_smul, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, smul_eq_mul] at hdiff
    have hineq : 0 ≤ t * (g + (1 / 2 : ℝ) * t * q) := by
      have h1 : potentialQPObj F f yt - potentialQPObj F f xStar =
          t * (g + (1 / 2 : ℝ) * t * q) := by rw [hdiff]; ring
      linarith
    have hstep : 0 ≤ g + (1 / 2 : ℝ) * t * q := nonneg_of_mul_nonneg_right hineq ht_pos
    have htq : t * q ≤ -g :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hq_nn).trans <|
        (mul_le_mul_of_nonneg_left (by linarith : q ≤ q + 1)
          (div_nonneg (neg_pos.mpr hneg).le (by linarith))).trans_eq
          (div_mul_cancel₀ (-g) (by linarith))
    linarith

end PotentialGame

/-! ### 2. Primal-Dual Quadratic Program and Complementarity-Slackness Identity -/

section UnpackLinear
variable {ι : Type*} {ν : ι → Type*} {μ κ : Type*}
private lemma unpackPrimalDual_add (z₁ z₂ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    unpackPrimalDual (z₁ + z₂) = ((unpackPrimalDual z₁).1 + (unpackPrimalDual z₂).1,
      (unpackPrimalDual z₁).2.1 + (unpackPrimalDual z₂).2.1,
      (unpackPrimalDual z₁).2.2 + (unpackPrimalDual z₂).2.2) := by
  simp only [unpackPrimalDual_def]; rfl
private lemma unpackPrimalDual_smul (r : ℝ) (z : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    unpackPrimalDual (r • z) = (r • (unpackPrimalDual z).1, r • (unpackPrimalDual z).2.1,
      r • (unpackPrimalDual z).2.2) := by
  simp only [unpackPrimalDual_def]; rfl
end UnpackLinear

section PrimalDualQP
variable {ι : Type*} [Fintype ι] {ν : ι → Type*} [∀ i, Fintype (ν i)]
  {μ κ : Type*} [Fintype μ] [Fintype κ]

section ExplicitDefs
variable (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ)
  (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ) (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ)

/-- Primal-dual quadratic objective $x^\top F_s x + f^\top x + b^\top \lambda + e^\top \nu$. -/
noncomputable def primalDualQPObj (x : EuclideanSpace ℝ (Σ k, ν k)) (lam : μ → ℝ) (nu : κ → ℝ) :
    ℝ := x.ofLp ⬝ᵥ (Matrix.symPart F *ᵥ x.ofLp) + f ⬝ᵥ x.ofLp + b ⬝ᵥ lam + e ⬝ᵥ nu
theorem primalDualQPObj_def (x : EuclideanSpace ℝ (Σ k, ν k)) (lam : μ → ℝ) (nu : κ → ℝ) :
    primalDualQPObj F f b e x lam nu =
      x.ofLp ⬝ᵥ (Matrix.symPart F *ᵥ x.ofLp) + f ⬝ᵥ x.ofLp + b ⬝ᵥ lam + e ⬝ᵥ nu := by rfl

/-- `primalDualQPObj` written directly with `F *ᵥ x.ofLp` in place of
`Matrix.symPart F *ᵥ x.ofLp`. -/
theorem primalDualQPObj_eq_mulVec (x : EuclideanSpace ℝ (Σ k, ν k)) (lam : μ → ℝ) (nu : κ → ℝ) :
    primalDualQPObj F f b e x lam nu =
      x.ofLp ⬝ᵥ (F *ᵥ x.ofLp) + f ⬝ᵥ x.ofLp + b ⬝ᵥ lam + e ⬝ᵥ nu := by
  rw [primalDualQPObj_def, dotProduct_symPart_mulVec]

/-- Packed primal-dual quadratic objective on `EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)`. -/
noncomputable def primalDualQPPackedObj (z : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) : ℝ :=
  let p := unpackPrimalDual z
  primalDualQPObj F f b e p.1 p.2.1 p.2.2
theorem primalDualQPPackedObj_def (z : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    primalDualQPPackedObj F f b e z =
      let p := unpackPrimalDual z
      primalDualQPObj F f b e p.1 p.2.1 p.2.2 := by rfl
@[simp, grind =] theorem primalDualQPPackedObj_packPrimalDual
    (x : EuclideanSpace ℝ (Σ k, ν k)) (lam : μ → ℝ) (nu : κ → ℝ) :
    primalDualQPPackedObj F f b e (packPrimalDual x lam nu) =
      primalDualQPObj F f b e x lam nu := by
  rw [primalDualQPPackedObj_def, unpackPrimalDual_packPrimalDual]

/-- Feasibility predicate for the primal-dual QP:
$F x + f + A^\top \lambda + E^\top \nu = 0$, $E x = e$, $A x \le b$, and $\lambda \ge 0$. -/
def IsPrimalDualQPFeasible (x : EuclideanSpace ℝ (Σ k, ν k)) (lam : μ → ℝ) (nu : κ → ℝ) : Prop :=
  (F *ᵥ x.ofLp + f + Aᵀ *ᵥ lam + Eᵀ *ᵥ nu = 0) ∧
    (E *ᵥ x.ofLp = e) ∧ (∀ j, (A *ᵥ x.ofLp) j ≤ b j) ∧ (∀ j, 0 ≤ lam j)
theorem isPrimalDualQPFeasible_def (x : EuclideanSpace ℝ (Σ k, ν k)) (lam : μ → ℝ) (nu : κ → ℝ) :
    IsPrimalDualQPFeasible F f A b E e x lam nu =
      ((F *ᵥ x.ofLp + f + Aᵀ *ᵥ lam + Eᵀ *ᵥ nu = 0) ∧
        (E *ᵥ x.ofLp = e) ∧ (∀ j, (A *ᵥ x.ofLp) j ≤ b j) ∧ (∀ j, 0 ≤ lam j)) := by rfl

/-- Packed primal-dual feasible polyhedron cut out by `IsPrimalDualQPFeasible`. -/
def primalDualQPFeasibleSet : Set (EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :=
  {z | let p := unpackPrimalDual z
       IsPrimalDualQPFeasible F f A b E e p.1 p.2.1 p.2.2}
theorem primalDualQPFeasibleSet_def : primalDualQPFeasibleSet F f A b E e =
    {z | let p := unpackPrimalDual z
         IsPrimalDualQPFeasible F f A b E e p.1 p.2.1 p.2.2} := by rfl

end ExplicitDefs

section FeasibleAPIs
variable {F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ} {f : (Σ k, ν k) → ℝ}
  {A : Matrix μ (Σ k, ν k) ℝ} {b : μ → ℝ} {E : Matrix κ (Σ k, ν k) ℝ} {e : κ → ℝ}
  {x : EuclideanSpace ℝ (Σ k, ν k)} {lam : μ → ℝ} {nu : κ → ℝ}

@[simp, grind =] theorem isPrimalDualQPFeasible_iff :
    IsPrimalDualQPFeasible F f A b E e x lam nu ↔
      (F *ᵥ x.ofLp + f + Aᵀ *ᵥ lam + Eᵀ *ᵥ nu = 0) ∧
        (E *ᵥ x.ofLp = e) ∧ (∀ j, (A *ᵥ x.ofLp) j ≤ b j) ∧ (∀ j, 0 ≤ lam j) := by exact Iff.rfl

/-- Any `(x, lam, nu)` satisfying `IsPrimalDualQPFeasible` has `x ∈ sharedConstraintSet A b E e`. -/
theorem IsPrimalDualQPFeasible.mem_sharedConstraintSet
    (h : IsPrimalDualQPFeasible F f A b E e x lam nu) : x ∈ sharedConstraintSet A b E e :=
  mem_sharedConstraintSet_iff.mpr ⟨h.2.2.1, h.2.1⟩

@[simp, grind =] theorem mem_primalDualQPFeasibleSet_iff
    {z : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)} :
    z ∈ primalDualQPFeasibleSet F f A b E e ↔
      IsPrimalDualQPFeasible F f A b E e
        (unpackPrimalDual z).1 (unpackPrimalDual z).2.1 (unpackPrimalDual z).2.2 := by
  exact Iff.rfl

/-- Membership of `packPrimalDual x lam nu` in `primalDualQPFeasibleSet` reduces to
`IsPrimalDualQPFeasible`. -/
@[grind =] theorem packPrimalDual_mem_primalDualQPFeasibleSet_iff :
    packPrimalDual x lam nu ∈ primalDualQPFeasibleSet F f A b E e ↔
      IsPrimalDualQPFeasible F f A b E e x lam nu := by
  rw [mem_primalDualQPFeasibleSet_iff, unpackPrimalDual_packPrimalDual]

/-- **Complementarity-slackness objective identity**: at any feasible primal-dual triple
`(x, lam, nu)`, `primalDualQPObj F f b e x lam nu = lam ⬝ᵥ (b - A *ᵥ x.ofLp)`. -/
theorem primalDualQPObj_eq_complSlack (hfeas : IsPrimalDualQPFeasible F f A b E e x lam nu) :
    primalDualQPObj F f b e x lam nu = lam ⬝ᵥ (b - A *ᵥ x.ofLp) := by
  rcases hfeas with ⟨hstat, heq, -, -⟩
  have hAl : Aᵀ *ᵥ lam = -(F *ᵥ x.ofLp + f + Eᵀ *ᵥ nu) :=
    eq_neg_of_add_eq_zero_right (by
      calc (F *ᵥ x.ofLp + f + Eᵀ *ᵥ nu) + Aᵀ *ᵥ lam
          = F *ᵥ x.ofLp + f + Aᵀ *ᵥ lam + Eᵀ *ᵥ nu := by abel
        _ = 0 := hstat)
  have hAx : lam ⬝ᵥ (A *ᵥ x.ofLp) = -(x.ofLp ⬝ᵥ (F *ᵥ x.ofLp) + f ⬝ᵥ x.ofLp + e ⬝ᵥ nu) := by
    rw [← transpose_mulVec_dotProduct_aux, hAl, neg_dotProduct, add_dotProduct, add_dotProduct,
      transpose_mulVec_dotProduct_aux, heq]
    linarith [dotProduct_comm (F *ᵥ x.ofLp) x.ofLp, dotProduct_comm nu e]
  rw [primalDualQPObj_eq_mulVec, dotProduct_sub, hAx]; linarith [dotProduct_comm b lam]

/-- Nonnegativity of `primalDualQPObj` at every feasible primal-dual triple. -/
theorem primalDualQPObj_nonneg_of_feasible (hfeas : IsPrimalDualQPFeasible F f A b E e x lam nu) :
    0 ≤ primalDualQPObj F f b e x lam nu := by
  rw [primalDualQPObj_eq_complSlack hfeas]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hfeas.2.2.2 j) (sub_nonneg.mpr (hfeas.2.2.1 j))

end FeasibleAPIs

private abbrev PrimalDualConstraintIdx (ι : Type*) (ν : ι → Type*) (μ κ : Type*) :=
  ((Σ k, ν k) ⊕ (Σ k, ν k)) ⊕ (κ ⊕ κ) ⊕ (μ ⊕ μ)

section ConstraintInner
variable (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (A : Matrix μ (Σ k, ν k) ℝ)
  (E : Matrix κ (Σ k, ν k) ℝ) (x : EuclideanSpace ℝ (Σ k, ν k)) (lam : μ → ℝ) (nu : κ → ℝ)

private noncomputable def pdConstraintVec :
    PrimalDualConstraintIdx ι ν μ κ → EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ) := by
  classical
  exact Sum.elim
    (Sum.elim
      (fun p ↦ packPrimalDual (WithLp.toLp 2 (F p)) (fun j ↦ A j p) (fun r ↦ E r p))
      (fun p ↦ -packPrimalDual (WithLp.toLp 2 (F p)) (fun j ↦ A j p) (fun r ↦ E r p)))
    (Sum.elim
      (Sum.elim
        (fun r ↦ packPrimalDual (WithLp.toLp 2 (E r)) 0 0)
        (fun r ↦ -packPrimalDual (WithLp.toLp 2 (E r)) 0 0))
      (Sum.elim
        (fun j ↦ packPrimalDual (WithLp.toLp 2 (A j)) 0 0)
        (fun j ↦ packPrimalDual 0 (fun j' ↦ if j' = j then -1 else 0) 0)))

private def pdConstraintRhs (f : (Σ k, ν k) → ℝ) (b : μ → ℝ) (e : κ → ℝ) :
    PrimalDualConstraintIdx ι ν μ κ → ℝ :=
  Sum.elim (Sum.elim (-f) f) (Sum.elim (Sum.elim e (-e)) (Sum.elim b 0))

private lemma inner_pdConstraintVec_stat_pos (p : Σ k, ν k) :
    ⟪pdConstraintVec F A E (Sum.inl (Sum.inl p)), packPrimalDual x lam nu⟫_ℝ =
      (F *ᵥ x.ofLp) p + (Aᵀ *ᵥ lam) p + (Eᵀ *ᵥ nu) p := by
  dsimp only [pdConstraintVec, Sum.elim_inl]
  rw [inner_packPrimalDual, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    WithLp.ofLp_toLp, dotProduct_comm x.ofLp (F p)]; rfl
private lemma inner_pdConstraintVec_stat_neg (p : Σ k, ν k) :
    ⟪pdConstraintVec F A E (Sum.inl (Sum.inr p)), packPrimalDual x lam nu⟫_ℝ =
      -((F *ᵥ x.ofLp) p + (Aᵀ *ᵥ lam) p + (Eᵀ *ᵥ nu) p) := by
  change ⟪-pdConstraintVec F A E (Sum.inl (Sum.inl p)), packPrimalDual x lam nu⟫_ℝ = _
  rw [inner_neg_left, inner_pdConstraintVec_stat_pos]
private lemma inner_pdConstraintVec_eq_pos (r : κ) :
    ⟪pdConstraintVec F A E (Sum.inr (Sum.inl (Sum.inl r))), packPrimalDual x lam nu⟫_ℝ =
      (E *ᵥ x.ofLp) r := by
  dsimp only [pdConstraintVec, Sum.elim_inl, Sum.elim_inr]
  rw [inner_packPrimalDual, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    WithLp.ofLp_toLp, dotProduct_comm x.ofLp (E r), zero_dotProduct, zero_dotProduct,
    add_zero, add_zero]; rfl
private lemma inner_pdConstraintVec_eq_neg (r : κ) :
    ⟪pdConstraintVec F A E (Sum.inr (Sum.inl (Sum.inr r))), packPrimalDual x lam nu⟫_ℝ =
      -(E *ᵥ x.ofLp) r := by
  change ⟪-pdConstraintVec F A E (Sum.inr (Sum.inl (Sum.inl r))), packPrimalDual x lam nu⟫_ℝ = _
  rw [inner_neg_left, inner_pdConstraintVec_eq_pos]
private lemma inner_pdConstraintVec_prim (j : μ) :
    ⟪pdConstraintVec F A E (Sum.inr (Sum.inr (Sum.inl j))), packPrimalDual x lam nu⟫_ℝ =
      (A *ᵥ x.ofLp) j := by
  dsimp only [pdConstraintVec, Sum.elim_inl, Sum.elim_inr]
  rw [inner_packPrimalDual, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    WithLp.ofLp_toLp, dotProduct_comm x.ofLp (A j), zero_dotProduct, zero_dotProduct,
    add_zero, add_zero]; rfl
private lemma inner_pdConstraintVec_dual (j : μ) :
    ⟪pdConstraintVec F A E (Sum.inr (Sum.inr (Sum.inr j))), packPrimalDual x lam nu⟫_ℝ =
      -lam j := by
  classical
  dsimp only [pdConstraintVec, Sum.elim_inr]
  rw [inner_packPrimalDual, inner_zero_left, zero_dotProduct, zero_add, add_zero, dotProduct]; simp
end ConstraintInner

private lemma primalDualQPFeasibleSet_eq_inter_halfspaces
    (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ)
    (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ) (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ) :
    primalDualQPFeasibleSet F f A b E e =
      Set.univ ∩ {z | ∀ idx : PrimalDualConstraintIdx ι ν μ κ,
        ⟪pdConstraintVec F A E idx, z⟫_ℝ ≤ pdConstraintRhs f b e idx} := by
  ext z; rw [← packPrimalDual_unpackPrimalDual z]
  rw [packPrimalDual_mem_primalDualQPFeasibleSet_iff, isPrimalDualQPFeasible_iff]
  simp only [mem_inter_iff, mem_univ, true_and, mem_ofPred_eq, Sum.forall,
    inner_pdConstraintVec_stat_pos, inner_pdConstraintVec_stat_neg, inner_pdConstraintVec_eq_pos,
    inner_pdConstraintVec_eq_neg, inner_pdConstraintVec_prim, inner_pdConstraintVec_dual,
    pdConstraintRhs, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, Pi.zero_apply, funext_iff,
    Pi.add_apply]
  refine ⟨fun ⟨hs, he, hp, hd⟩ ↦ ⟨⟨fun p ↦ by linarith [hs p], fun p ↦ by linarith [hs p]⟩,
      ⟨fun r ↦ (he r).le, fun r ↦ by linarith [he r]⟩, hp, fun j ↦ by linarith [hd j]⟩,
    fun ⟨⟨hs₁, hs₂⟩, ⟨he₁, he₂⟩, hp, hd⟩ ↦ ⟨fun p ↦ by linarith [hs₁ p, hs₂ p],
      fun r ↦ le_antisymm (he₁ r) (by linarith [he₂ r]), hp, fun j ↦ by linarith [hd j]⟩⟩

private lemma norm_fst_unpackPrimalDual_le (z : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    ‖(unpackPrimalDual z).1‖ ≤ ‖z‖ := by
  have hlam : 0 ≤ (unpackPrimalDual z).2.1 ⬝ᵥ (unpackPrimalDual z).2.1 :=
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hnu : 0 ≤ (unpackPrimalDual z).2.2 ⬝ᵥ (unpackPrimalDual z).2.2 :=
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hsq : ‖(unpackPrimalDual z).1‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    conv_rhs => rw [← packPrimalDual_unpackPrimalDual z]
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_packPrimalDual]; linarith
  nlinarith [norm_nonneg (unpackPrimalDual z).1, norm_nonneg z]

private lemma primalDualQPPackedObj_add_eq (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ)
    (f : (Σ k, ν k) → ℝ) (b : μ → ℝ) (e : κ → ℝ)
    (z dz : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    primalDualQPPackedObj F f b e (z + dz) - primalDualQPPackedObj F f b e z =
      ⟪packPrimalDual (WithLp.toLp 2 ((F + Fᵀ) *ᵥ (unpackPrimalDual z).1.ofLp + f)) b e, dz⟫_ℝ +
        (unpackPrimalDual dz).1.ofLp ⬝ᵥ (Matrix.symPart F *ᵥ (unpackPrimalDual dz).1.ofLp) := by
  set x := (unpackPrimalDual z).1; set dx := (unpackPrimalDual dz).1
  have hsymm : x.ofLp ⬝ᵥ (Matrix.symPart F *ᵥ dx.ofLp) =
      dx.ofLp ⬝ᵥ (Matrix.symPart F *ᵥ x.ofLp) := by
    rw [← transpose_mulVec_dotProduct_aux, (isSymm_symPart F).eq, dotProduct_comm]
  have h2Fs : (F + Fᵀ) *ᵥ x.ofLp = (2 : ℝ) • (Matrix.symPart F *ᵥ x.ofLp) := by
    rw [Matrix.symPart_def, smul_mulVec, smul_smul]; norm_num
  have hrhs : ⟪packPrimalDual (WithLp.toLp 2 ((F + Fᵀ) *ᵥ x.ofLp + f)) b e, dz⟫_ℝ =
      2 * (dx.ofLp ⬝ᵥ (Matrix.symPart F *ᵥ x.ofLp)) + dx.ofLp ⬝ᵥ f +
        b ⬝ᵥ (unpackPrimalDual dz).2.1 + e ⬝ᵥ (unpackPrimalDual dz).2.2 := by
    conv_lhs => rw [← packPrimalDual_unpackPrimalDual dz]
    rw [inner_packPrimalDual, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      WithLp.ofLp_toLp]
    change dx.ofLp ⬝ᵥ ((F + Fᵀ) *ᵥ x.ofLp + f) + b ⬝ᵥ (unpackPrimalDual dz).2.1 +
      e ⬝ᵥ (unpackPrimalDual dz).2.2 = _
    rw [dotProduct_add, h2Fs, dotProduct_smul, smul_eq_mul]
  rw [hrhs, primalDualQPPackedObj_def, primalDualQPPackedObj_def, unpackPrimalDual_add,
    primalDualQPObj_def, primalDualQPObj_def]
  dsimp only [x, dx] at hsymm ⊢
  rw [WithLp.ofLp_add, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_add f, dotProduct_add b, dotProduct_add e]
  linarith [hsymm, dotProduct_comm f (unpackPrimalDual dz).1.ofLp]

section PolyhedralAndSmoothness
variable (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ)
  (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ) (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ)

/-- `primalDualQPFeasibleSet F f A b E e` is a convex polyhedron (`TauCeti.IsConvexPolyhedron`). -/
theorem isConvexPolyhedron_primalDualQPFeasibleSet :
    TauCeti.IsConvexPolyhedron (primalDualQPFeasibleSet F f A b E e) := by
  let g : PrimalDualConstraintIdx ι ν μ κ →
      (EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ) →ᴬ[ℝ] ℝ) := fun idx ↦
    (innerSL ℝ (pdConstraintVec F A E idx)).toContinuousAffineMap -
      ContinuousAffineMap.const ℝ (EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ))
        (pdConstraintRhs f b e idx)
  have hset : primalDualQPFeasibleSet F f A b E e =
      {z | ∀ idx : PrimalDualConstraintIdx ι ν μ κ, g idx z ≤ 0} := by
    rw [primalDualQPFeasibleSet_eq_inter_halfspaces]; ext z; simp [g]
  rw [hset]; exact TauCeti.isConvexPolyhedron_setOf_forall g

/-- Closedness of `primalDualQPFeasibleSet F f A b E e`. -/
theorem isClosed_primalDualQPFeasibleSet : IsClosed (primalDualQPFeasibleSet F f A b E e) :=
  (isConvexPolyhedron_primalDualQPFeasibleSet F f A b E e).isClosed

/-- Convexity of `primalDualQPFeasibleSet F f A b E e`. -/
theorem convex_primalDualQPFeasibleSet : Convex ℝ (primalDualQPFeasibleSet F f A b E e) :=
  (isConvexPolyhedron_primalDualQPFeasibleSet F f A b E e).convex

/-- Completeness of `primalDualQPFeasibleSet F f A b E e`. -/
theorem isComplete_primalDualQPFeasibleSet : IsComplete (primalDualQPFeasibleSet F f A b E e) :=
  (isClosed_primalDualQPFeasibleSet F f A b E e).isComplete

/-- Exact Euclidean gradient of `primalDualQPPackedObj F f b e` at `z`:
`packPrimalDual (WithLp.toLp 2 ((F + Fᵀ) *ᵥ (unpackPrimalDual z).1.ofLp + f)) b e`. -/
theorem hasGradientAt_primalDualQPPackedObj (z : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    HasGradientAt (primalDualQPPackedObj F f b e)
      (packPrimalDual (WithLp.toLp 2 ((F + Fᵀ) *ᵥ (unpackPrimalDual z).1.ofLp + f)) b e) z := by
  classical
  set g := packPrimalDual (WithLp.toLp 2 ((F + Fᵀ) *ᵥ (unpackPrimalDual z).1.ofLp + f)) b e
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero,
    Asymptotics.isLittleO_iff]
  intro ε hε
  let C : ℝ := Matrix.spectralNorm (Matrix.symPart F)
  have hC_nn : 0 ≤ C := Matrix.spectralNorm_nonneg (Matrix.symPart F)
  have hC1 : 0 < C + 1 := by linarith
  refine Filter.mem_of_superset
    (Metric.ball_mem_nhds (0 : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) (div_pos hε hC1))
    fun dz hdz ↦ ?_
  have hdz_lt : ‖dz‖ < ε / (C + 1) := by simpa [Metric.mem_ball, dist_zero_right] using hdz
  have hrem : primalDualQPPackedObj F f b e (z + dz) - primalDualQPPackedObj F f b e z -
      (InnerProductSpace.toDual ℝ _ g) dz =
      (unpackPrimalDual dz).1.ofLp ⬝ᵥ (Matrix.symPart F *ᵥ (unpackPrimalDual dz).1.ofLp) := by
    rw [InnerProductSpace.toDual_apply_apply, primalDualQPPackedObj_add_eq]; ring
  set dx := (unpackPrimalDual dz).1
  have hquad_le : |dx.ofLp ⬝ᵥ (Matrix.symPart F *ᵥ dx.ofLp)| ≤ C * ‖dz‖ ^ 2 := by
    have hinner : dx.ofLp ⬝ᵥ (Matrix.symPart F *ᵥ dx.ofLp) =
        ⟪WithLp.toLp 2 (Matrix.symPart F *ᵥ dx.ofLp), dx⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp]
    rw [hinner, ← Real.norm_eq_abs]
    exact (norm_inner_le_norm _ _).trans <|
      (mul_le_mul_of_nonneg_right
        (Matrix.norm_toEuclideanLin_le_spectralNorm (Matrix.symPart F) dx)
        (norm_nonneg dx)).trans <|
      by rw [mul_assoc, ← sq]; exact mul_le_mul_of_nonneg_left
           (pow_le_pow_left₀ (norm_nonneg dx) (norm_fst_unpackPrimalDual_le dz) 2) hC_nn
  have hCδ : C * (ε / (C + 1)) ≤ ε := by
    simpa [mul_div_assoc] using (div_le_iff₀ hC1).mpr (by nlinarith : C * ε ≤ ε * (C + 1))
  change ‖primalDualQPPackedObj F f b e (z + dz) - primalDualQPPackedObj F f b e z -
      (InnerProductSpace.toDual ℝ _ g) dz‖ ≤ ε * ‖dz‖
  rw [hrem, Real.norm_eq_abs]
  exact hquad_le.trans <| by
    rw [sq, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdz_lt.le hC_nn)
      (norm_nonneg dz)).trans (mul_le_mul_of_nonneg_right hCδ (norm_nonneg dz))

/-- Continuity of `primalDualQPPackedObj F f b e`. -/
theorem continuous_primalDualQPPackedObj : Continuous (primalDualQPPackedObj F f b e) :=
  continuous_iff_continuousAt.mpr fun z ↦
    (hasGradientAt_primalDualQPPackedObj F f b e z).hasFDerivAt.continuousAt

/-- `primalDualQPPackedObj F f b e` is bounded below (by `0`) on `primalDualQPFeasibleSet`. -/
theorem bddBelow_primalDualQPPackedObj :
    BddBelow (primalDualQPPackedObj F f b e '' primalDualQPFeasibleSet F f A b E e) := by
  refine ⟨0, ?_⟩; rintro _ ⟨z, hz, rfl⟩; exact primalDualQPObj_nonneg_of_feasible hz

/-- Joint KKT equivalence: `(x, lam, nu)` satisfies `IsJointKKT F f A b E e x lam nu` if and only
if it is feasible for the primal-dual QP and has zero objective value. -/
theorem isJointKKT_iff_isPrimalDualQPFeasible_and_obj_eq_zero
    (x : EuclideanSpace ℝ (Σ k, ν k)) (lam : μ → ℝ) (nu : κ → ℝ) :
    IsJointKKT F f A b E e x lam nu ↔
      IsPrimalDualQPFeasible F f A b E e x lam nu ∧ primalDualQPObj F f b e x lam nu = 0 := by
  rw [isJointKKT_iff, isPrimalDualQPFeasible_iff]
  refine ⟨fun ⟨hs, he, hp, hd, hc⟩ ↦ ?_, fun ⟨hfeas, hobj⟩ ↦ ?_⟩
  · have hfeas : IsPrimalDualQPFeasible F f A b E e x lam nu := ⟨hs, he, hp, hd⟩
    refine ⟨hfeas, ?_⟩
    rw [primalDualQPObj_eq_complSlack hfeas, show b - A *ᵥ x.ofLp = -(A *ᵥ x.ofLp - b) by abel,
      dotProduct_neg, hc, neg_zero]
  · rw [primalDualQPObj_eq_complSlack hfeas, show b - A *ᵥ x.ofLp = -(A *ᵥ x.ofLp - b) by abel,
      dotProduct_neg, neg_eq_zero] at hobj
    exact ⟨hfeas.1, hfeas.2.1, hfeas.2.2.1, hfeas.2.2.2, hobj⟩

end PolyhedralAndSmoothness

/-- Under `IsMonotonePseudograd F f`, `primalDualQPPackedObj F f b e` is convex on `Set.univ`. -/
theorem convexOn_primalDualQPPackedObj {F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ} {f : (Σ k, ν k) → ℝ}
    (hmon : IsMonotonePseudograd F f) (b : μ → ℝ) (e : κ → ℝ) :
    ConvexOn ℝ Set.univ (primalDualQPPackedObj F f b e) := by
  have hquad := (isMonotonePseudograd_iff_dotProduct_nonneg F f).mp hmon
  refine ⟨convex_univ, fun z₁ _ z₂ _ a c ha hc hac ↦ ?_⟩
  set w := a • z₁ + c • z₂
  set gw := packPrimalDual (WithLp.toLp 2 ((F + Fᵀ) *ᵥ (unpackPrimalDual w).1.ofLp + f)) b e
  have hsub : ∀ u, primalDualQPPackedObj F f b e w + ⟪gw, u - w⟫_ℝ ≤
      primalDualQPPackedObj F f b e u := fun u ↦ by
    have hinc := primalDualQPPackedObj_add_eq F f b e w (u - w)
    rw [add_sub_cancel, dotProduct_symPart_mulVec] at hinc
    linarith [hquad (unpackPrimalDual (u - w)).1.ofLp]
  have hcomb : a • (z₁ - w) + c • (z₂ - w) = 0 := by
    dsimp only [w]; rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hac, one_smul, sub_self]
  have h0 : a * ⟪gw, z₁ - w⟫_ℝ + c * ⟪gw, z₂ - w⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hcomb,
      inner_zero_right]
  have hlhs : a * (primalDualQPPackedObj F f b e w + ⟪gw, z₁ - w⟫_ℝ) +
      c * (primalDualQPPackedObj F f b e w + ⟪gw, z₂ - w⟫_ℝ) =
      (a + c) * primalDualQPPackedObj F f b e w + (a * ⟪gw, z₁ - w⟫_ℝ + c * ⟪gw, z₂ - w⟫_ℝ) := by
    ring
  rw [hac, one_mul, h0, add_zero] at hlhs; dsimp only [smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left (hsub z₁) ha, mul_le_mul_of_nonneg_left (hsub z₂) hc]
end PrimalDualQP

/-! ### 3. Frank–Wolfe Attainment and Polyhedral KKT Zero-Optimal-Value Theorem -/

section QPReformulationTheorem
variable {ι : Type*} [Fintype ι] {ν : ι → Type*} [∀ i, Fintype (ν i)]
  {μ κ : Type*} [Fintype μ] [Fintype κ] {F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ} {f : (Σ k, ν k) → ℝ}
  {A : Matrix μ (Σ k, ν k) ℝ} {b : μ → ℝ} {E : Matrix κ (Σ k, ν k) ℝ} {e : κ → ℝ}

/-- If `primalDualQPFeasibleSet F f A b E e = ∅`, the game admits no v-GNE. -/
theorem not_exists_isVGNE_of_primalDualQP_infeasible
    (hemp : primalDualQPFeasibleSet F f A b E e = ∅) : ¬ ∃ xStar, IsVGNE F f A b E e xStar := by
  rintro ⟨xStar, hvgne⟩
  obtain ⟨lamStar, nuStar, hkkt⟩ := (isVGNE_iff_exists_isJointKKT F f A b E e xStar).mp hvgne
  have hmem := packPrimalDual_mem_primalDualQPFeasibleSet_iff.mpr
    ((isJointKKT_iff_isPrimalDualQPFeasible_and_obj_eq_zero F f A b E e xStar lamStar nuStar).mp
      hkkt).1
  rw [hemp] at hmem; exact hmem

/-- On a nonempty feasible set, the optimal value `sInf` of `primalDualQPPackedObj` is `≥ 0`. -/
theorem sInf_primalDualQPPackedObj_nonneg (hne : (primalDualQPFeasibleSet F f A b E e).Nonempty) :
    0 ≤ sInf (primalDualQPPackedObj F f b e '' primalDualQPFeasibleSet F f A b E e) := by
  exact le_csInf (hne.image _) fun _ ⟨_, hz, h⟩ ↦ h ▸ primalDualQPObj_nonneg_of_feasible hz

/-- **Frank–Wolfe attainment for the primal-dual QP**: whenever
`primalDualQPFeasibleSet F f A b E e` is nonempty, `primalDualQPPackedObj F f b e` attains its
global minimum on `primalDualQPFeasibleSet F f A b E e` at some feasible `(xStar, lamStar, nuStar)`
(via `Optimization.exists_isMinOn_quad_of_isConvexPolyhedron`). -/
theorem exists_isMinOn_primalDualQP (hne : (primalDualQPFeasibleSet F f A b E e).Nonempty) :
    ∃ (xStar : EuclideanSpace ℝ (Σ k, ν k)) (lamStar : μ → ℝ) (nuStar : κ → ℝ),
      IsPrimalDualQPFeasible F f A b E e xStar lamStar nuStar ∧
        IsMinOn (primalDualQPPackedObj F f b e) (primalDualQPFeasibleSet F f A b E e)
          (packPrimalDual xStar lamStar nuStar) := by
  let B := LinearMap.mk₂ ℝ
    (fun u v : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ) ↦
      (unpackPrimalDual u).1.ofLp ⬝ᵥ (Matrix.symPart F *ᵥ (unpackPrimalDual v).1.ofLp))
    (fun u₁ u₂ v ↦ by rw [unpackPrimalDual_add, WithLp.ofLp_add, add_dotProduct])
    (fun r u v ↦ by rw [unpackPrimalDual_smul, WithLp.ofLp_smul, smul_dotProduct])
    (fun u v₁ v₂ ↦ by rw [unpackPrimalDual_add, WithLp.ofLp_add, mulVec_add, dotProduct_add])
    (fun r u v ↦ by rw [unpackPrimalDual_smul, WithLp.ofLp_smul, mulVec_smul, dotProduct_smul])
  let ℓ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ) →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ f ⬝ᵥ (unpackPrimalDual u).1.ofLp + b ⬝ᵥ (unpackPrimalDual u).2.1 +
          e ⬝ᵥ (unpackPrimalDual u).2.2
      map_add' := fun u₁ u₂ ↦ by
        rw [unpackPrimalDual_add, WithLp.ofLp_add, dotProduct_add, dotProduct_add, dotProduct_add]
        ring
      map_smul' := fun r u ↦ by
        rw [unpackPrimalDual_smul, WithLp.ofLp_smul, dotProduct_smul, dotProduct_smul,
          dotProduct_smul]; simp only [smul_eq_mul, RingHom.id_apply]; ring }
  have hq : (fun z ↦ B z z + ℓ z + 0) = primalDualQPPackedObj F f b e := by
    ext z; simp only [B, ℓ, LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk,
      primalDualQPPackedObj_def, primalDualQPObj_def]; ring
  obtain ⟨zStar, hzStar, hmin⟩ := Optimization.exists_isMinOn_quad_of_isConvexPolyhedron
    (isConvexPolyhedron_primalDualQPFeasibleSet F f A b E e) hne B ℓ 0
    (hq.symm ▸ bddBelow_primalDualQPPackedObj F f A b E e)
  rw [hq] at hmin
  refine ⟨(unpackPrimalDual zStar).1, (unpackPrimalDual zStar).2.1, (unpackPrimalDual zStar).2.2,
    hzStar, ?_⟩
  rwa [packPrimalDual_unpackPrimalDual]

/-- For any feasible minimizer `(xStar, lamStar, nuStar)` of `primalDualQPPackedObj F f b e` on
`primalDualQPFeasibleSet F f A b E e`, `IsVGNE F f A b E e xStar` holds iff
`primalDualQPObj F f b e xStar lamStar nuStar = 0`. -/
theorem isVGNE_iff_primalDualQPObj_eq_zero_of_isMinOn
    {xStar : EuclideanSpace ℝ (Σ k, ν k)} {lamStar : μ → ℝ} {nuStar : κ → ℝ}
    (hfeas : IsPrimalDualQPFeasible F f A b E e xStar lamStar nuStar)
    (hmin : IsMinOn (primalDualQPPackedObj F f b e) (primalDualQPFeasibleSet F f A b E e)
      (packPrimalDual xStar lamStar nuStar)) :
    IsVGNE F f A b E e xStar ↔ primalDualQPObj F f b e xStar lamStar nuStar = 0 := by
  refine ⟨fun hvgne ↦ ?_, fun hzero ↦ ?_⟩
  · obtain ⟨lam', nu', hkkt'⟩ := (isVGNE_iff_exists_isJointKKT F f A b E e xStar).mp hvgne
    obtain ⟨hfeas', hzero'⟩ := (isJointKKT_iff_isPrimalDualQPFeasible_and_obj_eq_zero
      F f A b E e xStar lam' nu').mp hkkt'
    have hle : primalDualQPObj F f b e xStar lamStar nuStar ≤
        primalDualQPObj F f b e xStar lam' nu' := by
      simpa using hmin (packPrimalDual_mem_primalDualQPFeasibleSet_iff.mpr hfeas')
    exact le_antisymm (hle.trans_eq hzero') (primalDualQPObj_nonneg_of_feasible hfeas)
  · exact (isVGNE_iff_exists_isJointKKT F f A b E e xStar).mpr
      ⟨lamStar, nuStar, (isJointKKT_iff_isPrimalDualQPFeasible_and_obj_eq_zero
        F f A b E e xStar lamStar nuStar).mpr ⟨hfeas, hzero⟩⟩

/-- **Primal-dual QP reformulation**: when `IsMonotonePseudograd F f` holds and
`primalDualQPFeasibleSet F f A b E e` is nonempty, `primalDualQPPackedObj` is convex and bounded
below on `primalDualQPFeasibleSet`, its optimal value `sInf` is nonnegative and attained, and at
every feasible minimizer `(xStar, lamStar, nuStar)`, `IsVGNE` holds iff its objective is `0`. -/
theorem lem_qp_reformulation (hmon : IsMonotonePseudograd F f)
    (hne : (primalDualQPFeasibleSet F f A b E e).Nonempty) :
    ConvexOn ℝ (primalDualQPFeasibleSet F f A b E e) (primalDualQPPackedObj F f b e) ∧
      BddBelow (primalDualQPPackedObj F f b e '' primalDualQPFeasibleSet F f A b E e) ∧
      0 ≤ sInf (primalDualQPPackedObj F f b e '' primalDualQPFeasibleSet F f A b E e) ∧
      (∃ (xStar : EuclideanSpace ℝ (Σ k, ν k)) (lamStar : μ → ℝ) (nuStar : κ → ℝ),
        IsPrimalDualQPFeasible F f A b E e xStar lamStar nuStar ∧
          IsMinOn (primalDualQPPackedObj F f b e) (primalDualQPFeasibleSet F f A b E e)
            (packPrimalDual xStar lamStar nuStar)) ∧
      ∀ (xStar : EuclideanSpace ℝ (Σ k, ν k)) (lamStar : μ → ℝ) (nuStar : κ → ℝ),
        IsPrimalDualQPFeasible F f A b E e xStar lamStar nuStar →
        IsMinOn (primalDualQPPackedObj F f b e) (primalDualQPFeasibleSet F f A b E e)
          (packPrimalDual xStar lamStar nuStar) →
        (IsVGNE F f A b E e xStar ↔ primalDualQPObj F f b e xStar lamStar nuStar = 0) :=
  ⟨(convexOn_primalDualQPPackedObj hmon b e).subset (subset_univ _)
      (convex_primalDualQPFeasibleSet F f A b E e),
   bddBelow_primalDualQPPackedObj F f A b E e, sInf_primalDualQPPackedObj_nonneg hne,
   exists_isMinOn_primalDualQP hne,
   fun _ _ _ hfeas hmin ↦ isVGNE_iff_primalDualQPObj_eq_zero_of_isMinOn hfeas hmin⟩

/-- **Polyhedral KKT zero-optimal-value theorem (local-minimum form)**: under
`IsMonotonePseudograd F f`, every feasible *local* minimizer `(xStar, lamStar, nuStar)` of
`primalDualQPPackedObj F f b e` on `primalDualQPFeasibleSet F f A b E e` satisfies
`primalDualQPObj F f b e xStar lamStar nuStar = 0`. -/
theorem primalDualQPObj_eq_zero_of_isLocalMinOn (hmon : IsMonotonePseudograd F f)
    {xStar : EuclideanSpace ℝ (Σ k, ν k)} {lamStar : μ → ℝ} {nuStar : κ → ℝ}
    (hfeas : IsPrimalDualQPFeasible F f A b E e xStar lamStar nuStar)
    (hmin : IsLocalMinOn (primalDualQPPackedObj F f b e) (primalDualQPFeasibleSet F f A b E e)
      (packPrimalDual xStar lamStar nuStar)) :
    primalDualQPObj F f b e xStar lamStar nuStar = 0 := by
  set zStar := packPrimalDual xStar lamStar nuStar
  have hz_mem : zStar ∈ Set.univ ∩ {z | ∀ idx : PrimalDualConstraintIdx ι ν μ κ,
      ⟪pdConstraintVec F A E idx, z⟫_ℝ ≤ pdConstraintRhs f b e idx} := by
    rw [← primalDualQPFeasibleSet_eq_inter_halfspaces]
    exact packPrimalDual_mem_primalDualQPFeasibleSet_iff.mpr hfeas
  have hz_min : IsLocalMinOn (primalDualQPPackedObj F f b e)
      (Set.univ ∩ {z | ∀ idx : PrimalDualConstraintIdx ι ν μ κ,
        ⟪pdConstraintVec F A E idx, z⟫_ℝ ≤ pdConstraintRhs f b e idx}) zStar := by
    rwa [← primalDualQPFeasibleSet_eq_inter_halfspaces]
  have hgrad := hasGradientAt_primalDualQPPackedObj F f b e zStar
  rw [unpackPrimalDual_packPrimalDual] at hgrad
  obtain ⟨mult, hmult_nn, hmult_comp, hvi, -⟩ :=
    VariationalAnalysis.exists_kkt_multipliers_of_isLocalMinOn_polyhedron
      TauCeti.isConvexPolyhedron_univ (pdConstraintVec F A E) (pdConstraintRhs f b e)
      hz_mem hz_min hgrad
  let u : (Σ k, ν k) → ℝ := fun p ↦ mult (Sum.inl (Sum.inl p)) - mult (Sum.inl (Sum.inr p))
  let v : κ → ℝ := fun r ↦
    mult (Sum.inr (Sum.inl (Sum.inl r))) - mult (Sum.inr (Sum.inl (Sum.inr r)))
  let y : μ → ℝ := fun j ↦ mult (Sum.inr (Sum.inr (Sum.inl j)))
  let s : μ → ℝ := fun j ↦ mult (Sum.inr (Sum.inr (Sum.inr j)))
  have hy_comp : y ⬝ᵥ (A *ᵥ xStar.ofLp - b) = 0 := Finset.sum_eq_zero fun j _ ↦ by
    have hc := hmult_comp (Sum.inr (Sum.inr (Sum.inl j)))
    rwa [inner_pdConstraintVec_prim, show pdConstraintRhs f b e (Sum.inr (Sum.inr (Sum.inl j))) =
      b j from rfl] at hc
  have hs_comp : lamStar ⬝ᵥ s = 0 := Finset.sum_eq_zero fun j _ ↦ by
    have hc := hmult_comp (Sum.inr (Sum.inr (Sum.inr j)))
    rw [inner_pdConstraintVec_dual, show pdConstraintRhs f b e (Sum.inr (Sum.inr (Sum.inr j))) =
      0 from rfl, sub_zero] at hc
    linarith [show s j * (-lamStar j) = 0 from hc]
  set w := xStar.ofLp + u
  set dz := packPrimalDual (WithLp.toLp 2 w) (lamStar - y) (nuStar - v)
  have hvi_dz : ⟪packPrimalDual (WithLp.toLp 2 ((F + Fᵀ) *ᵥ xStar.ofLp + f)) b e +
      ∑ idx, mult idx • pdConstraintVec F A E idx, dz⟫_ℝ ≤ 0 := by
    have htest := hvi (zStar - dz) (mem_univ _)
    rwa [sub_sub_cancel_left, inner_neg_right, Left.nonneg_neg_iff] at htest
  have hgrad_dz : ⟪packPrimalDual (WithLp.toLp 2 ((F + Fᵀ) *ᵥ xStar.ofLp + f)) b e, dz⟫_ℝ =
      xStar.ofLp ⬝ᵥ (F *ᵥ w) - lamStar ⬝ᵥ (A *ᵥ w) - nuStar ⬝ᵥ (E *ᵥ w) +
        b ⬝ᵥ (lamStar - y) + e ⬝ᵥ (nuStar - v) := by
    have hfg : F *ᵥ xStar.ofLp + f = -(Aᵀ *ᵥ lamStar + Eᵀ *ᵥ nuStar) :=
      eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact hfeas.1)
    have hsplit : (F + Fᵀ) *ᵥ xStar.ofLp + f = (F *ᵥ xStar.ofLp + f) + Fᵀ *ᵥ xStar.ofLp := by
      rw [add_mulVec]; abel
    rw [inner_packPrimalDual, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      WithLp.ofLp_toLp, dotProduct_comm w _, hsplit, hfg, add_dotProduct, neg_dotProduct,
      add_dotProduct, transpose_mulVec_dotProduct_aux, transpose_mulVec_dotProduct_aux,
      transpose_mulVec_dotProduct_aux]; ring
  have hsum_dz : ⟪∑ idx, mult idx • pdConstraintVec F A E idx, dz⟫_ℝ =
      u ⬝ᵥ (F *ᵥ w) + (lamStar - y) ⬝ᵥ (A *ᵥ u) + (nuStar - v) ⬝ᵥ (E *ᵥ u) +
        v ⬝ᵥ (E *ᵥ w) + y ⬝ᵥ (A *ᵥ w) + y ⬝ᵥ s - lamStar ⬝ᵥ s := by
    rw [sum_inner]; dsimp only [dz]
    simp only [real_inner_smul_left, Fintype.sum_sum_type, inner_pdConstraintVec_stat_pos,
      inner_pdConstraintVec_stat_neg, inner_pdConstraintVec_eq_pos, inner_pdConstraintVec_eq_neg,
      inner_pdConstraintVec_prim, inner_pdConstraintVec_dual]
    have hu_sum : (∑ p, mult (Sum.inl (Sum.inl p)) *
          ((F *ᵥ w) p + (Aᵀ *ᵥ (lamStar - y)) p + (Eᵀ *ᵥ (nuStar - v)) p)) +
        (∑ p, mult (Sum.inl (Sum.inr p)) *
          -((F *ᵥ w) p + (Aᵀ *ᵥ (lamStar - y)) p + (Eᵀ *ᵥ (nuStar - v)) p)) =
        u ⬝ᵥ (F *ᵥ w) + (lamStar - y) ⬝ᵥ (A *ᵥ u) + (nuStar - v) ⬝ᵥ (E *ᵥ u) := by
      trans u ⬝ᵥ (F *ᵥ w + Aᵀ *ᵥ (lamStar - y) + Eᵀ *ᵥ (nuStar - v))
      · simp only [dotProduct, Pi.add_apply, u, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · rw [dotProduct_add, dotProduct_add, dotProduct_comm u (Aᵀ *ᵥ _),
          transpose_mulVec_dotProduct_aux, dotProduct_comm u (Eᵀ *ᵥ _),
          transpose_mulVec_dotProduct_aux]
    have hv_sum : (∑ r, mult (Sum.inr (Sum.inl (Sum.inl r))) * (E *ᵥ w) r) +
        (∑ r, mult (Sum.inr (Sum.inl (Sum.inr r))) * -(E *ᵥ w) r) = v ⬝ᵥ (E *ᵥ w) := by
      simp only [dotProduct, v, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hs_sum : (∑ j, mult (Sum.inr (Sum.inr (Sum.inr j))) * -(lamStar - y) j) =
        y ⬝ᵥ s - lamStar ⬝ᵥ s := by
      simp only [dotProduct, s, Pi.sub_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hy_sum : (∑ j, mult (Sum.inr (Sum.inr (Sum.inl j))) * (A *ᵥ w) j) = y ⬝ᵥ (A *ᵥ w) := rfl
    linarith
  have htotal : ⟪packPrimalDual (WithLp.toLp 2 ((F + Fᵀ) *ᵥ xStar.ofLp + f)) b e +
      ∑ idx, mult idx • pdConstraintVec F A E idx, dz⟫_ℝ =
      w ⬝ᵥ (F *ᵥ w) + y ⬝ᵥ s + lamStar ⬝ᵥ (b - A *ᵥ xStar.ofLp) := by
    have hEw : E *ᵥ w = e + E *ᵥ u := by dsimp only [w]; rw [mulVec_add, hfeas.2.1]
    have hAw : A *ᵥ w = A *ᵥ xStar.ofLp + A *ᵥ u := by dsimp only [w]; rw [mulVec_add]
    have hFw : xStar.ofLp ⬝ᵥ (F *ᵥ w) + u ⬝ᵥ (F *ᵥ w) = w ⬝ᵥ (F *ᵥ w) := by
      dsimp only [w]; rw [add_dotProduct]
    have hE_cancel : -(nuStar ⬝ᵥ (E *ᵥ w)) + e ⬝ᵥ (nuStar - v) +
        (nuStar - v) ⬝ᵥ (E *ᵥ u) + v ⬝ᵥ (E *ᵥ w) = 0 := by
      rw [hEw, dotProduct_add, dotProduct_sub e, sub_dotProduct, dotProduct_add v]
      linarith [dotProduct_comm e nuStar, dotProduct_comm e v]
    have hA_cancel : -(lamStar ⬝ᵥ (A *ᵥ w)) + b ⬝ᵥ (lamStar - y) +
        (lamStar - y) ⬝ᵥ (A *ᵥ u) + y ⬝ᵥ (A *ᵥ w) = lamStar ⬝ᵥ (b - A *ᵥ xStar.ofLp) := by
      have hy_ax : y ⬝ᵥ (A *ᵥ xStar.ofLp) = y ⬝ᵥ b :=
        sub_eq_zero.mp (by rwa [dotProduct_sub] at hy_comp)
      rw [hAw, dotProduct_add, dotProduct_sub b, sub_dotProduct, dotProduct_add y,
        dotProduct_sub lamStar, hy_ax]
      linarith [dotProduct_comm b lamStar, dotProduct_comm b y]
    rw [inner_add_left, hgrad_dz, hsum_dz, hs_comp]; linarith [hFw, hE_cancel, hA_cancel]
  rw [htotal] at hvi_dz
  have hw_nn : 0 ≤ w ⬝ᵥ (F *ᵥ w) := (isMonotonePseudograd_iff_dotProduct_nonneg F f).mp hmon w
  have hys_nn : 0 ≤ y ⬝ᵥ s := Finset.sum_nonneg fun j _ ↦
    mul_nonneg (hmult_nn (Sum.inr (Sum.inr (Sum.inl j)))) (hmult_nn (Sum.inr (Sum.inr (Sum.inr j))))
  have hcs_nn : 0 ≤ lamStar ⬝ᵥ (b - A *ᵥ xStar.ofLp) := by
    rw [← primalDualQPObj_eq_complSlack hfeas]; exact primalDualQPObj_nonneg_of_feasible hfeas
  rw [primalDualQPObj_eq_complSlack hfeas]; linarith

/-- **Polyhedral KKT zero-optimal-value theorem (global-minimum form)**: under
`IsMonotonePseudograd F f`, every feasible minimizer `(xStar, lamStar, nuStar)` of
`primalDualQPPackedObj` on `primalDualQPFeasibleSet` has `primalDualQPObj = 0`. -/
theorem primalDualQPObj_eq_zero_of_isMinOn (hmon : IsMonotonePseudograd F f)
    {xStar : EuclideanSpace ℝ (Σ k, ν k)} {lamStar : μ → ℝ} {nuStar : κ → ℝ}
    (hfeas : IsPrimalDualQPFeasible F f A b E e xStar lamStar nuStar)
    (hmin : IsMinOn (primalDualQPPackedObj F f b e) (primalDualQPFeasibleSet F f A b E e)
      (packPrimalDual xStar lamStar nuStar)) :
    primalDualQPObj F f b e xStar lamStar nuStar = 0 :=
  primalDualQPObj_eq_zero_of_isLocalMinOn hmon hfeas hmin.isLocalMinOn

/-- **Exact equivalence between primal-dual QP minimizers and joint KKT triples**: under
`IsMonotonePseudograd F f`, `(xStar, lamStar, nuStar)` is feasible and minimizes
`primalDualQPPackedObj` on `primalDualQPFeasibleSet` iff `IsJointKKT` holds. -/
theorem isMinOn_primalDualQP_iff_isJointKKT (hmon : IsMonotonePseudograd F f)
    (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ) (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ)
    (xStar : EuclideanSpace ℝ (Σ k, ν k)) (lamStar : μ → ℝ) (nuStar : κ → ℝ) :
    (IsPrimalDualQPFeasible F f A b E e xStar lamStar nuStar ∧
      IsMinOn (primalDualQPPackedObj F f b e) (primalDualQPFeasibleSet F f A b E e)
        (packPrimalDual xStar lamStar nuStar)) ↔ IsJointKKT F f A b E e xStar lamStar nuStar := by
  rw [isJointKKT_iff_isPrimalDualQPFeasible_and_obj_eq_zero]
  refine ⟨fun ⟨hfeas, hmin⟩ ↦ ⟨hfeas, primalDualQPObj_eq_zero_of_isMinOn hmon hfeas hmin⟩,
    fun ⟨hfeas, hzero⟩ ↦ ⟨hfeas, fun z hz ↦ ?_⟩⟩
  change primalDualQPPackedObj F f b e (packPrimalDual xStar lamStar nuStar) ≤
    primalDualQPPackedObj F f b e z
  rw [primalDualQPPackedObj_packPrimalDual, hzero]; exact primalDualQPObj_nonneg_of_feasible hz

/-- **Feasibility of the primal-dual QP characterizes existence of a v-GNE**: under
`IsMonotonePseudograd F f`, `(primalDualQPFeasibleSet F f A b E e).Nonempty` holds iff
`∃ xStar, IsVGNE F f A b E e xStar`. -/
theorem nonempty_primalDualQPFeasibleSet_iff_exists_isVGNE (hmon : IsMonotonePseudograd F f)
    (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ) (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ) :
    (primalDualQPFeasibleSet F f A b E e).Nonempty ↔ ∃ xStar, IsVGNE F f A b E e xStar := by
  refine ⟨fun hne ↦ ?_, fun ⟨xStar, hvgne⟩ ↦ ?_⟩
  · obtain ⟨xStar, lamStar, nuStar, hfeas, hmin⟩ := exists_isMinOn_primalDualQP hne
    exact ⟨xStar, (isVGNE_iff_primalDualQPObj_eq_zero_of_isMinOn hfeas hmin).mpr
      (primalDualQPObj_eq_zero_of_isMinOn hmon hfeas hmin)⟩
  · obtain ⟨lamStar, nuStar, hkkt⟩ := (isVGNE_iff_exists_isJointKKT F f A b E e xStar).mp hvgne
    exact ⟨packPrimalDual xStar lamStar nuStar, packPrimalDual_mem_primalDualQPFeasibleSet_iff.mpr
      ((isJointKKT_iff_isPrimalDualQPFeasible_and_obj_eq_zero
        F f A b E e xStar lamStar nuStar).mp hkkt).1⟩

/-- When `IsMonotonePseudograd F f` holds and `primalDualQPFeasibleSet F f A b E e` is nonempty,
the optimal value `sInf` of `primalDualQPPackedObj` over `primalDualQPFeasibleSet` equals `0`. -/
theorem sInf_primalDualQPPackedObj_eq_zero (hmon : IsMonotonePseudograd F f)
    (hne : (primalDualQPFeasibleSet F f A b E e).Nonempty) :
    sInf (primalDualQPPackedObj F f b e '' primalDualQPFeasibleSet F f A b E e) = 0 := by
  obtain ⟨xStar, lamStar, nuStar, hfeas, hmin⟩ := exists_isMinOn_primalDualQP hne
  refine le_antisymm ((csInf_le (bddBelow_primalDualQPPackedObj F f A b E e)
    ⟨packPrimalDual xStar lamStar nuStar,
      packPrimalDual_mem_primalDualQPFeasibleSet_iff.mpr hfeas, rfl⟩).trans_eq ?_)
    (sInf_primalDualQPPackedObj_nonneg hne)
  rw [primalDualQPPackedObj_packPrimalDual, primalDualQPObj_eq_zero_of_isMinOn hmon hfeas hmin]

end QPReformulationTheorem

/-! ### 4. Compactness and Strong Monotonicity Solvability Criteria -/

section SolvabilityCriteria
variable {ι : Type*} [Fintype ι] {ν : ι → Type*} [∀ i, Fintype (ν i)]

/-- When `(Matrix.symPart F).PosDef` holds, `pseudogradient F f` is `α`-strongly monotone (`0 < α`)
on every subset `K`. -/
theorem isStronglyMonotoneOperatorOn_pseudogradient_of_posDef
    {F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ} (hpos : (Matrix.symPart F).PosDef)
    (f : (Σ k, ν k) → ℝ) (K : Set (EuclideanSpace ℝ (Σ k, ν k))) :
    ∃ α : ℝ, 0 < α ∧ IsStronglyMonotoneOperatorOn K α (pseudogradient F f) := by
  obtain ⟨α, hα, hray⟩ := Optimization.exists_pos_le_dotProduct_mulVec_of_posDef hpos
  refine ⟨α, hα, fun x _ y _ ↦ ?_⟩
  have hsub : pseudogradient F f x - pseudogradient F f y =
      WithLp.toLp 2 (F *ᵥ (x - y).ofLp) := by
    rw [pseudogradient_def, pseudogradient_def]
    change WithLp.toLp 2 ((F *ᵥ x.ofLp + f) - (F *ᵥ y.ofLp + f)) = _
    rw [add_sub_add_right_eq_sub, ← mulVec_sub]; rfl
  have hnorm_sq : ‖x - y‖ ^ 2 = (x - y).ofLp ⬝ᵥ (x - y).ofLp := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [hsub, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp,
    ← dotProduct_symPart_mulVec, hnorm_sq]; exact hray (x - y).ofLp

variable {μ κ : Type*} [Fintype μ] [Fintype κ]
  {A : Matrix μ (Σ k, ν k) ℝ} {b : μ → ℝ} {E : Matrix κ (Σ k, ν k) ℝ} {e : κ → ℝ}

/-- If `sharedConstraintSet A b E e` is nonempty and compact, then a v-GNE `xStar` exists together
with multipliers `(lamStar, nuStar)` solving `primalDualQPPackedObj` with zero optimal value. -/
theorem exists_isVGNE_and_qp_zero_of_isCompact (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ)
    (f : (Σ k, ν k) → ℝ) (hne : (sharedConstraintSet A b E e).Nonempty)
    (hcomp : IsCompact (sharedConstraintSet A b E e)) :
    ∃ (xStar : EuclideanSpace ℝ (Σ k, ν k)) (lamStar : μ → ℝ) (nuStar : κ → ℝ),
      IsVGNE F f A b E e xStar ∧ IsPrimalDualQPFeasible F f A b E e xStar lamStar nuStar ∧
        IsMinOn (primalDualQPPackedObj F f b e) (primalDualQPFeasibleSet F f A b E e)
          (packPrimalDual xStar lamStar nuStar) ∧
        primalDualQPObj F f b e xStar lamStar nuStar = 0 := by
  obtain ⟨xStar, hvi⟩ := exists_isVariationalInequalitySol_of_compact_convex hne hcomp
    (convex_sharedConstraintSet A b E e) (continuous_pseudogradient F f).continuousOn
  have hvgne : IsVGNE F f A b E e xStar := by rwa [isVGNE_def]
  obtain ⟨lamStar, nuStar, hkkt⟩ := (isVGNE_iff_exists_isJointKKT F f A b E e xStar).mp hvgne
  obtain ⟨hfeas, hzero⟩ := (isJointKKT_iff_isPrimalDualQPFeasible_and_obj_eq_zero
    F f A b E e xStar lamStar nuStar).mp hkkt
  refine ⟨xStar, lamStar, nuStar, hvgne, hfeas, fun z hz ↦ ?_, hzero⟩
  change primalDualQPPackedObj F f b e (packPrimalDual xStar lamStar nuStar) ≤
    primalDualQPPackedObj F f b e z
  rw [primalDualQPPackedObj_packPrimalDual, hzero]; exact primalDualQPObj_nonneg_of_feasible hz

/-- If `(Matrix.symPart F).PosDef` holds and `sharedConstraintSet A b E e` is nonempty, then the
game admits a unique v-GNE `xStar` and multipliers `(lamStar, nuStar)` solving
`primalDualQPPackedObj` with zero optimal value. -/
theorem existsUnique_isVGNE_and_qp_zero_of_posDef {F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ}
    (hpos : (Matrix.symPart F).PosDef) (f : (Σ k, ν k) → ℝ)
    (hne : (sharedConstraintSet A b E e).Nonempty) :
    (∃! xStar, IsVGNE F f A b E e xStar) ∧
      ∃ (xStar : EuclideanSpace ℝ (Σ k, ν k)) (lamStar : μ → ℝ) (nuStar : κ → ℝ),
        IsVGNE F f A b E e xStar ∧ IsPrimalDualQPFeasible F f A b E e xStar lamStar nuStar ∧
          IsMinOn (primalDualQPPackedObj F f b e) (primalDualQPFeasibleSet F f A b E e)
            (packPrimalDual xStar lamStar nuStar) ∧
          primalDualQPObj F f b e xStar lamStar nuStar = 0 := by
  classical
  obtain ⟨α, hα, hstrong⟩ := isStronglyMonotoneOperatorOn_pseudogradient_of_posDef hpos f
    (sharedConstraintSet A b E e)
  have huniq_vi : ∃! xStar,
      IsVariationalInequalitySol (sharedConstraintSet A b E e) (pseudogradient F f) xStar :=
    existsUnique_isVariationalInequalitySol_of_stronglyMonotone hne
      (isComplete_sharedConstraintSet A b E e) (convex_sharedConstraintSet A b E e)
      hα (le_max_left α (Matrix.spectralNorm F)) hstrong fun x _ y _ ↦
        (lipschitzWith_pseudogradient F f x y).trans
          (mul_le_mul_of_nonneg_right (le_max_right α (Matrix.spectralNorm F)) (norm_nonneg _))
  have huniq : ∃! xStar, IsVGNE F f A b E e xStar := by simpa only [isVGNE_def] using huniq_vi
  rcases huniq with ⟨xStar, hvgne, huniq_eq⟩
  obtain ⟨lamStar, nuStar, hkkt⟩ := (isVGNE_iff_exists_isJointKKT F f A b E e xStar).mp hvgne
  obtain ⟨hfeas, hzero⟩ := (isJointKKT_iff_isPrimalDualQPFeasible_and_obj_eq_zero
    F f A b E e xStar lamStar nuStar).mp hkkt
  refine ⟨⟨xStar, hvgne, huniq_eq⟩, xStar, lamStar, nuStar, hvgne, hfeas, fun z hz ↦ ?_, hzero⟩
  change primalDualQPPackedObj F f b e (packPrimalDual xStar lamStar nuStar) ≤
    primalDualQPPackedObj F f b e z
  rw [primalDualQPPackedObj_packPrimalDual, hzero]; exact primalDualQPObj_nonneg_of_feasible hz

end SolvabilityCriteria

/-! ### 5. Primal Gap Bound and $\varepsilon$-Approximated GNE Certification -/

section ApproximateGNECertification
variable {ι : Type*} [Fintype ι] {ν : ι → Type*} [∀ i, Fintype (ν i)]
  {μ κ : Type*} [Fintype μ] [Fintype κ]
  {A : Matrix μ (Σ k, ν k) ℝ} {b : μ → ℝ} {E : Matrix κ (Σ k, ν k) ℝ} {e : κ → ℝ}

/-- At any primal-dual feasible triple `(tx, tl, tn)` and `z ∈ sharedConstraintSet A b E e`,
`inner ℝ (pseudogradient F f tx) (tx - z) ≤ primalDualQPObj F f b e tx tl tn`. -/
theorem inner_pseudogradient_le_primalDualQPObj_of_feasible
    {F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ} {f : (Σ k, ν k) → ℝ}
    {tx : EuclideanSpace ℝ (Σ k, ν k)} {tl : μ → ℝ} {tn : κ → ℝ}
    (hfeas : IsPrimalDualQPFeasible F f A b E e tx tl tn)
    {z : EuclideanSpace ℝ (Σ k, ν k)} (hz : z ∈ sharedConstraintSet A b E e) :
    inner ℝ (pseudogradient F f tx) (tx - z) ≤ primalDualQPObj F f b e tx tl tn := by
  rcases mem_sharedConstraintSet_iff.mp hz with ⟨hz_prim, hz_eq⟩
  have hfg : F *ᵥ tx.ofLp + f = -(Aᵀ *ᵥ tl + Eᵀ *ᵥ tn) :=
    eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact hfeas.1)
  have hE0 : (Eᵀ *ᵥ tn) ⬝ᵥ (tx - z).ofLp = 0 := by
    rw [transpose_mulVec_dotProduct_aux, WithLp.ofLp_sub, mulVec_sub, hfeas.2.1, hz_eq, sub_self,
      dotProduct_zero]
  have hA_eq : -((Aᵀ *ᵥ tl) ⬝ᵥ (tx - z).ofLp) = tl ⬝ᵥ (A *ᵥ z.ofLp - A *ᵥ tx.ofLp) := by
    rw [transpose_mulVec_dotProduct_aux, WithLp.ofLp_sub, mulVec_sub, ← dotProduct_neg, neg_sub]
  have hid : inner ℝ (pseudogradient F f tx) (tx - z) = tl ⬝ᵥ (A *ᵥ z.ofLp - A *ᵥ tx.ofLp) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
      ofLp_pseudogradient, hfg, neg_dotProduct, add_dotProduct, hE0, add_zero, hA_eq]
  rw [hid, primalDualQPObj_eq_complSlack hfeas]
  exact Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left (sub_le_sub_right (hz_prim j) _) (hfeas.2.2.2 j)

/-- **Stampacchia primal-gap bound from primal-dual QP objective**: if `(tx, tl, tn)` satisfies
`IsPrimalDualQPFeasible F f A b E e tx tl tn` and `primalDualQPObj F f b e tx tl tn ≤ ε`, then the
Stampacchia integrand at `tx` is bounded above on `sharedConstraintSet A b E e` and
`stampacchiaGap (sharedConstraintSet A b E e) (pseudogradient F f) tx ≤ ε`. -/
theorem stampacchiaGap_le_of_primalDualQP_le {F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ}
    {f : (Σ k, ν k) → ℝ} {tx : EuclideanSpace ℝ (Σ k, ν k)} {tl : μ → ℝ} {tn : κ → ℝ} {ε : ℝ}
    (hfeas : IsPrimalDualQPFeasible F f A b E e tx tl tn)
    (hobj : primalDualQPObj F f b e tx tl tn ≤ ε) :
    BddAbove
        ((fun z ↦ inner ℝ (pseudogradient F f tx) (tx - z)) '' sharedConstraintSet A b E e) ∧
      stampacchiaGap (sharedConstraintSet A b E e) (pseudogradient F f) tx ≤ ε := by
  have hpt : ∀ z ∈ sharedConstraintSet A b E e,
      inner ℝ (pseudogradient F f tx) (tx - z) ≤ ε := fun z hz ↦
    (inner_pseudogradient_le_primalDualQPObj_of_feasible hfeas hz).trans hobj
  have hbdd : BddAbove
      ((fun z ↦ inner ℝ (pseudogradient F f tx) (tx - z)) '' sharedConstraintSet A b E e) := by
    refine ⟨ε, ?_⟩; rintro _ ⟨z, hz, rfl⟩; exact hpt z hz
  exact ⟨hbdd, (stampacchiaGap_le_iff ⟨tx, hfeas.mem_sharedConstraintSet⟩ hbdd).mpr hpt⟩

/-- **$\varepsilon$-approximated GNE certification from primal-dual QP suboptimality**: under
symmetric player Hessians `hQ` and `IsMonotonePseudograd (pseudogradMat Q) (pseudogradVec c)`, any
feasible primal-dual point `(tx, tl, tn)` with
`primalDualQPObj (pseudogradMat Q) (pseudogradVec c) b e tx tl tn ≤ ε` certifies
`IsAppGNE Q c A b E e ε tx`. -/
theorem isAppGNE_of_primalDualQP_le {Q : ∀ _ : ι, Matrix (Σ k, ν k) (Σ k, ν k) ℝ}
    {c : ∀ _ : ι, (Σ k, ν k) → ℝ} (hQ : ∀ i, (Q i).IsSymm)
    (hmon : IsMonotonePseudograd (pseudogradMat Q) (pseudogradVec c))
    {tx : EuclideanSpace ℝ (Σ k, ν k)} {tl : μ → ℝ} {tn : κ → ℝ} {ε : ℝ}
    (hfeas : IsPrimalDualQPFeasible (pseudogradMat Q) (pseudogradVec c) A b E e tx tl tn)
    (hobj : primalDualQPObj (pseudogradMat Q) (pseudogradVec c) b e tx tl tn ≤ ε) :
    IsAppGNE Q c A b E e ε tx := by
  obtain ⟨hbdd, hgap⟩ := stampacchiaGap_le_of_primalDualQP_le hfeas hobj
  exact isAppGNE_of_forall_inner_pseudogradient_le hQ hmon hfeas.mem_sharedConstraintSet
    fun z hz ↦ (inner_le_stampacchiaGap hbdd hz).trans hgap

end ApproximateGNECertification

/-! ### 6. Non-Potential Primal-Dual QP Benchmark -/

/-- Non-vacuous non-potential coupled two-player benchmark (`ι = Fin 2`, `ν _ = Fin 1`)
instantiating the primal-dual QP reformulation on a monotone game with non-symmetric `F`. -/
theorem exists_nonPotential_primalDualQP_sol :
    ∃ (Q : Fin 2 → Matrix (Σ _ : Fin 2, Fin 1) (Σ _ : Fin 2, Fin 1) ℝ)
      (c : Fin 2 → (Σ _ : Fin 2, Fin 1) → ℝ) (A : Matrix (Fin 1) (Σ _ : Fin 2, Fin 1) ℝ)
      (b : Fin 1 → ℝ) (E : Matrix (Fin 0) (Σ _ : Fin 2, Fin 1) ℝ) (e : Fin 0 → ℝ)
      (xStar : EuclideanSpace ℝ (Σ _ : Fin 2, Fin 1)) (lamStar : Fin 1 → ℝ) (nuStar : Fin 0 → ℝ),
      (∀ i, (Q i).IsSymm) ∧ pseudogradMat Q ≠ Matrix.symPart (pseudogradMat Q) ∧
      IsMonotonePseudograd (pseudogradMat Q) (pseudogradVec c) ∧
      IsPrimalDualQPFeasible (pseudogradMat Q) (pseudogradVec c) A b E e xStar lamStar nuStar ∧
      IsMinOn (primalDualQPPackedObj (pseudogradMat Q) (pseudogradVec c) b e)
        (primalDualQPFeasibleSet (pseudogradMat Q) (pseudogradVec c) A b E e)
        (packPrimalDual xStar lamStar nuStar) ∧
      primalDualQPObj (pseudogradMat Q) (pseudogradVec c) b e xStar lamStar nuStar = 0 ∧
      sInf (primalDualQPPackedObj (pseudogradMat Q) (pseudogradVec c) b e ''
        primalDualQPFeasibleSet (pseudogradMat Q) (pseudogradVec c) A b E e) = 0 ∧
      IsAppGNE Q c A b E e 0 xStar := by
  obtain ⟨Q, c, A, b, E, e, xStar, _, lamStar, nuStar, hQ, hnonpot, hmon, hkkt, -, -, -, -⟩ :=
    exists_isGNE_not_isVGNE_nonPotential
  obtain ⟨hfeas, hmin⟩ :=
    (isMinOn_primalDualQP_iff_isJointKKT hmon A b E e xStar lamStar nuStar).mpr hkkt
  have hzero := primalDualQPObj_eq_zero_of_isMinOn hmon hfeas hmin
  have hsInf := sInf_primalDualQPPackedObj_eq_zero hmon
    ⟨packPrimalDual xStar lamStar nuStar, packPrimalDual_mem_primalDualQPFeasibleSet_iff.mpr hfeas⟩
  exact ⟨Q, c, A, b, E, e, xStar, lamStar, nuStar, hQ, hnonpot, hmon, hfeas, hmin, hzero, hsInf,
    isAppGNE_of_primalDualQP_le hQ hmon hfeas hzero.le⟩

end Papers.arxiv_2608_07336
