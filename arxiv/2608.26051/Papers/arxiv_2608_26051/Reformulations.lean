module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bradley Sturt, "The Value of Human
   Expertise", arXiv:2608.26051, https://arxiv.org/abs/2608.26051. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.Optimization.IntegerProgramming.TotalUnimodularity
public import PaperLib.Optimization.Convex.PerspectiveCut.Basic
public import Papers.arxiv_2608_26051.Defs

import Mathlib.Analysis.Convex.KreinMilman

/-!
# Exact Mixed-Integer Linear Programming Reformulations and Multinomial Logit Examples

Compact mixed-integer linear programming reformulations of the reduced robust optimization problem
for linear and linear-fractional objectives over binary polytopes with ideal convex-hull
descriptions, together with combinatorial and multinomial logit (MNL) assortment optimization
specializations and a nonconvex two-product MNL instance with strictly positive value of human
expertise (Sturt, *The Value of Human Expertise*, `arXiv:2608.26051`).

## Main declarations

* **Setup**: `Papers.arxiv_2608_26051.binaryPolytopePts`,
  `Papers.arxiv_2608_26051.uncertaintyPolyhedron`, `Papers.arxiv_2608_26051.linFracObj`.
* **Extended formulation & bilinear duality**:
  `Papers.arxiv_2608_26051.mem_reducedUncertaintySet_linFracObj_iff`,
  `Papers.arxiv_2608_26051.isGreatest_innerDual_linFrac`,
  `Papers.arxiv_2608_26051.sInf_linFrac_eq_sSup_innerDual`,
  `Papers.arxiv_2608_26051.IsBilinearReformFeasible`,
  `Papers.arxiv_2608_26051.isGreatest_bilinearReform`,
  `Papers.arxiv_2608_26051.reducedRobustVal_eq_sSup_bilinearReform`.
* **Compact MILP reformulations**: `Papers.arxiv_2608_26051.IsLinearReformFeasible`,
  `Papers.arxiv_2608_26051.isGreatest_linearReform`,
  `Papers.arxiv_2608_26051.reducedRobustVal_eq_sSup_linearReform`,
  `Papers.arxiv_2608_26051.IsMcCormickReformFeasible`,
  `Papers.arxiv_2608_26051.isMcCormickReformFeasible_iff_isBilinearReformFeasible`,
  `Papers.arxiv_2608_26051.isGreatest_mcCormickReform`,
  `Papers.arxiv_2608_26051.reducedRobustVal_eq_sSup_mcCormickReform`.
* **Combinatorial & MNL examples**:
  `Papers.arxiv_2608_26051.convexHull_binaryPolytopePts_of_isTotallyUnimodular`,
  `Papers.arxiv_2608_26051.reducedRobustVal_eq_sSup_linearReform_of_isTotallyUnimodular`,
  `Papers.arxiv_2608_26051.mnlRev`, `Papers.arxiv_2608_26051.mnlAssortmentVec`,
  `Papers.arxiv_2608_26051.mnlCardMatrix`, `Papers.arxiv_2608_26051.mnlCardRhs`,
  `Papers.arxiv_2608_26051.convexHull_binaryPolytopePts_mnlCard`,
  `Papers.arxiv_2608_26051.isGreatest_mnlRev_mcCormickReform`,
  `Papers.arxiv_2608_26051.reducedRobustVal_mnlRev_eq_sSup_mcCormickReform`,
  `Papers.arxiv_2608_26051.not_convexOn_mnlRev_nonneg`,
  `Papers.arxiv_2608_26051.mnlTwoUncertaintySet`,
  `Papers.arxiv_2608_26051.not_convexOn_mnlTwoUncertaintySet`,
  `Papers.arxiv_2608_26051.robustVal_mnlTwo_eq`, `Papers.arxiv_2608_26051.minmaxVal_mnlTwo_eq`,
  `Papers.arxiv_2608_26051.reducedUncertaintySet_mnlTwo_eq`,
  `Papers.arxiv_2608_26051.reducedRobustVal_mnlTwo_eq`,
  `Papers.arxiv_2608_26051.valueOfHumanExpertise_mnlTwo_eq`,
  `Papers.arxiv_2608_26051.mnlTwo_mcCormickReform_nonvacuous`.

## Source correspondence

* `sections/controlling_disappointment.tex`:
  `\label{sec:algorithm:reform}`, and two-product MNL example (lines 83–100).
* `sections/omitted_proofs.tex`: `\label{appx:messy_reforms}`, `\label{line:messy_internal_dual}`.

## Formalization Notes

None.
-/

public section

open PaperLib

namespace Papers.arxiv_2608_26051

open scoped Matrix

/-! ### 1. General linear-fractional reduced robust setup -/

section Setup

/-- Binary policy polytope points `{x ∈ {0, 1}^n | A x ≤ b}`. -/
def binaryPolytopePts {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) : Set (n → ℝ) :=
  {x | (∀ i, Optimization.IsBinary (x i)) ∧ A *ᵥ x ≤ b}

theorem binaryPolytopePts_def {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) :
    binaryPolytopePts A b = {x | (∀ i, Optimization.IsBinary (x i)) ∧ A *ᵥ x ≤ b} := by rfl

@[simp, grind =]
theorem mem_binaryPolytopePts_iff {m n : Type*} [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ}
    {x : n → ℝ} : x ∈ binaryPolytopePts A b ↔ (∀ i, Optimization.IsBinary (x i)) ∧ A *ᵥ x ≤ b := by
  rfl

/-- Polyhedral uncertainty set `{θ ∈ ℝ^p | g ≤ D θ}`. -/
def uncertaintyPolyhedron {q p : Type*} [Fintype p] (D : Matrix q p ℝ) (g : q → ℝ) : Set (p → ℝ) :=
  {θ | g ≤ D *ᵥ θ}

theorem uncertaintyPolyhedron_def {q p : Type*} [Fintype p] (D : Matrix q p ℝ) (g : q → ℝ) :
    uncertaintyPolyhedron D g = {θ | g ≤ D *ᵥ θ} := by rfl

@[simp, grind =]
theorem mem_uncertaintyPolyhedron_iff {q p : Type*} [Fintype p] {D : Matrix q p ℝ} {g : q → ℝ}
    {θ : p → ℝ} : θ ∈ uncertaintyPolyhedron D g ↔ g ≤ D *ᵥ θ := by rfl

/-- Representation of `uncertaintyPolyhedron D g` as `(-D).halfspacePolyhedron (-g)`. -/
theorem uncertaintyPolyhedron_eq_halfspacePolyhedron {q p : Type*} [Fintype p]
    (D : Matrix q p ℝ) (g : q → ℝ) :
    uncertaintyPolyhedron D g = (-D).halfspacePolyhedron (-g) := by
  ext θ; simp [mem_uncertaintyPolyhedron_iff, Matrix.mem_halfspacePolyhedron_iff,
    Matrix.neg_mulVec, Pi.le_def, neg_le_neg_iff]

/-- Every polyhedral uncertainty set `uncertaintyPolyhedron D g` is closed. -/
theorem isClosed_uncertaintyPolyhedron {q p : Type*} [Fintype p] (D : Matrix q p ℝ) (g : q → ℝ) :
    IsClosed (uncertaintyPolyhedron D g) := by
  rw [uncertaintyPolyhedron_eq_halfspacePolyhedron]; exact (-D).isClosed_halfspacePolyhedron (-g)

/-- Every bounded polyhedral uncertainty set `uncertaintyPolyhedron D g` is compact. -/
theorem isCompact_uncertaintyPolyhedron {q p : Type*} [Fintype p] {D : Matrix q p ℝ} {g : q → ℝ}
    (hU_bdd : Bornology.IsBounded (uncertaintyPolyhedron D g)) :
    IsCompact (uncertaintyPolyhedron D g) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_uncertaintyPolyhedron D g) hU_bdd

/-- Every finite-dimensional binary policy set `binaryPolytopePts A b` is finite. -/
theorem finite_binaryPolytopePts {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) :
    (binaryPolytopePts A b).Finite := by
  classical
  refine (Set.finite_range fun s : n → Bool ↦ fun i ↦ if s i then (1 : ℝ) else 0).subset
    fun x hx ↦ ⟨fun i ↦ decide (x i = 1), funext fun i ↦ ?_⟩
  rcases (Optimization.isBinary_iff (x i)).mp (hx.1 i) with h | h <;> simp [h]

/-- Linear-fractional objective `(xᵀ U θ + μ) / (xᵀ L θ + lam)`. -/
noncomputable def linFracObj {n p : Type*} [Fintype n] [Fintype p]
    (U L : Matrix n p ℝ) (μ lam : ℝ) (x : n → ℝ) (θ : p → ℝ) : ℝ :=
  (x ⬝ᵥ (U *ᵥ θ) + μ) / (x ⬝ᵥ (L *ᵥ θ) + lam)

theorem linFracObj_def {n p : Type*} [Fintype n] [Fintype p] (U L : Matrix n p ℝ) (μ lam : ℝ)
    (x : n → ℝ) (θ : p → ℝ) :
    linFracObj U L μ lam x θ = (x ⬝ᵥ (U *ᵥ θ) + μ) / (x ⬝ᵥ (L *ᵥ θ) + lam) := by rfl

@[simp, grind =]
theorem linFracObj_apply {n p : Type*} [Fintype n] [Fintype p] (U L : Matrix n p ℝ) (μ lam : ℝ)
    (x : n → ℝ) (θ : p → ℝ) :
    linFracObj U L μ lam x θ = (x ⬝ᵥ (U *ᵥ θ) + μ) / (x ⬝ᵥ (L *ᵥ θ) + lam) := by rfl

private lemma continuous_bilinear_dot {n p : Type*} [Fintype n] [Fintype p] (M : Matrix n p ℝ)
    (x : n → ℝ) : Continuous (fun θ : p → ℝ ↦ x ⬝ᵥ (M *ᵥ θ)) := by
  simp only [Matrix.mulVec, dotProduct]; fun_prop

private lemma bddBelow_linFracObj_reduced {m n q p : Type*} [Fintype n] [Fintype p]
    {A : Matrix m n ℝ} {b : m → ℝ} {D : Matrix q p ℝ} {g : q → ℝ} {U L : Matrix n p ℝ} {μ lam : ℝ}
    (hU_bdd : Bornology.IsBounded (uncertaintyPolyhedron D g))
    (hpos : ∀ x ∈ binaryPolytopePts A b, ∀ θ ∈ uncertaintyPolyhedron D g, 0 < x ⬝ᵥ (L *ᵥ θ) + lam)
    {x : n → ℝ} (hx : x ∈ binaryPolytopePts A b) (η : ℝ) :
    BddBelow ((fun θ ↦ linFracObj U L μ lam x θ) ''
      reducedUncertaintySet (binaryPolytopePts A b) (uncertaintyPolyhedron D g)
        (linFracObj U L μ lam) η) := by
  have hcont : ContinuousOn (fun θ ↦ linFracObj U L μ lam x θ) (uncertaintyPolyhedron D g) :=
    (((continuous_bilinear_dot U x).add continuous_const).continuousOn).div
      (((continuous_bilinear_dot L x).add continuous_const).continuousOn)
      fun θ hθ ↦ (hpos x hx θ hθ).ne'
  exact ((isCompact_uncertaintyPolyhedron hU_bdd).image_of_continuousOn hcont).bddBelow.mono
    (Set.image_mono (reducedUncertaintySet_subset _ _ _ η))

end Setup

/-! ### 2. Extended formulation of the reduced uncertainty set and inner LP duality -/

section BilinearReformulation

private lemma sub_smul_bilinear_dot {n p : Type*} [Fintype n] [Fintype p]
    (U L : Matrix n p ℝ) (s : ℝ) (x : n → ℝ) (θ : p → ℝ) :
    x ⬝ᵥ ((U - s • L) *ᵥ θ) = x ⬝ᵥ (U *ᵥ θ) - s * (x ⬝ᵥ (L *ᵥ θ)) := by
  have h : (U - s • L) *ᵥ θ = U *ᵥ θ - s • (L *ᵥ θ) := by
    ext i; simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h, dotProduct_sub, dotProduct_smul, smul_eq_mul]

private lemma convex_halfspace_dotProduct {n : Type*} [Fintype n] (c : n → ℝ) (δ : ℝ) :
    Convex ℝ {x : n → ℝ | c ⬝ᵥ x ≤ δ} := by
  intro x hx y hy a b ha hb hab; simp only [Set.mem_ofPred_eq] at hx hy ⊢
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hsum : a * δ + b * δ = δ := by linear_combination δ * hab
  linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

/-- Polynomial-size extended polyhedral formulation of the reduced uncertainty set `U_η`. -/
theorem mem_reducedUncertaintySet_linFracObj_iff {m n q p : Type*} [Fintype m] [Fintype n]
    [Fintype p] {A : Matrix m n ℝ} {b : m → ℝ} {D : Matrix q p ℝ} {g : q → ℝ}
    {U L : Matrix n p ℝ} {μ lam : ℝ} (hX_ne : (binaryPolytopePts A b).Nonempty)
    (hconv : convexHull ℝ (binaryPolytopePts A b) = A.halfspacePolyhedron b)
    (hpos : ∀ x ∈ binaryPolytopePts A b, ∀ θ ∈ uncertaintyPolyhedron D g, 0 < x ⬝ᵥ (L *ᵥ θ) + lam)
    (η : ℝ) (θ : p → ℝ) :
    θ ∈ reducedUncertaintySet (binaryPolytopePts A b) (uncertaintyPolyhedron D g)
        (linFracObj U L μ lam) η ↔
      g ≤ D *ᵥ θ ∧ ∃ γ : m → ℝ, 0 ≤ γ ∧ b ⬝ᵥ γ ≤ η * lam - μ ∧ Aᵀ *ᵥ γ = (U - η • L) *ᵥ θ := by
  rw [mem_reducedUncertaintySet_iff, mem_uncertaintyPolyhedron_iff]
  refine and_congr_right fun hθ ↦ ?_
  let c : n → ℝ := (U - η • L) *ᵥ θ
  have h1 : (∀ x ∈ binaryPolytopePts A b, linFracObj U L μ lam x θ ≤ η) ↔
      ∀ x ∈ binaryPolytopePts A b, c ⬝ᵥ x ≤ η * lam - μ :=
    forall₂_congr fun x hx ↦ by
      rw [linFracObj_apply, div_le_iff₀ (hpos x hx θ hθ), dotProduct_comm c x,
        sub_smul_bilinear_dot U L η x θ]; constructor <;> intro h <;> linarith
  have h2 : (∀ x ∈ binaryPolytopePts A b, c ⬝ᵥ x ≤ η * lam - μ) ↔
      ∀ x ∈ convexHull ℝ (binaryPolytopePts A b), c ⬝ᵥ x ≤ η * lam - μ :=
    ⟨fun h _ hx ↦ convexHull_min (fun y hy ↦ h y hy) (convex_halfspace_dotProduct c _) hx,
      fun h x hx ↦ h x (subset_convexHull ℝ _ hx)⟩
  obtain ⟨x₀, hx₀⟩ := hX_ne
  rw [h1, h2, hconv]; simp only [Matrix.mem_halfspacePolyhedron_iff]
  rw [Matrix.farkas_affine ⟨x₀, hx₀.2⟩ c (η * lam - μ)]
  refine exists_congr fun γ ↦ ?_; rw [dotProduct_comm γ b]; tauto

private lemma innerDual_weak_le {m n q p : Type*} [Fintype m] [Fintype n] [Fintype q] [Fintype p]
    {A : Matrix m n ℝ} {b : m → ℝ} {D : Matrix q p ℝ} {g : q → ℝ} {U L : Matrix n p ℝ}
    {μ lam η : ℝ} {x : n → ℝ} {t : ℝ} {ψ : q → ℝ} {y : n → ℝ} {σ : ℝ}
    (hdual : Dᵀ *ᵥ ψ - (U - η • L)ᵀ *ᵥ y = (U - t • L)ᵀ *ᵥ x) (hAy : A *ᵥ y ≤ σ • b)
    (hψ : 0 ≤ ψ) (hσ : 0 ≤ σ) {θ : p → ℝ} {γ : m → ℝ} (hgθ : g ≤ D *ᵥ θ) (hγ : 0 ≤ γ)
    (hbγ : b ⬝ᵥ γ ≤ η * lam - μ) (hAγ : Aᵀ *ᵥ γ = (U - η • L) *ᵥ θ) :
    g ⬝ᵥ ψ - (η * lam - μ) * σ ≤ x ⬝ᵥ ((U - t • L) *ᵥ θ) := by
  have h1 : x ⬝ᵥ ((U - t • L) *ᵥ θ) = ψ ⬝ᵥ (D *ᵥ θ) - y ⬝ᵥ ((U - η • L) *ᵥ θ) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← hdual, sub_dotProduct,
      Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
  have h2 : g ⬝ᵥ ψ ≤ ψ ⬝ᵥ (D *ᵥ θ) := by
    rw [dotProduct_comm g ψ]
    exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hgθ k) (hψ k)
  have h3 : y ⬝ᵥ ((U - η • L) *ᵥ θ) ≤ (η * lam - μ) * σ := by
    rw [← hAγ, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    have hle1 : (A *ᵥ y) ⬝ᵥ γ ≤ (σ • b) ⬝ᵥ γ :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hAy j) (hγ j)
    rw [smul_dotProduct, smul_eq_mul] at hle1; linarith [mul_le_mul_of_nonneg_left hbγ hσ]
  linarith

private def innerPrimalMatrix {m n q p : Type*} [DecidableEq m]
    (A : Matrix m n ℝ) (b : m → ℝ) (D : Matrix q p ℝ) (U L : Matrix n p ℝ) (η : ℝ) :
    Matrix ((q ⊕ Unit) ⊕ ((n ⊕ n) ⊕ m)) (p ⊕ m) ℝ :=
  Matrix.of fun row col ↦ match row, col with
    | .inl (.inl k), .inl r => -D k r
    | .inl (.inr ()), .inr j => b j
    | .inr (.inl (.inl i)), .inl r => (U - η • L) i r
    | .inr (.inl (.inl i)), .inr j => -A j i
    | .inr (.inl (.inr i)), .inl r => -(U - η • L) i r
    | .inr (.inl (.inr i)), .inr j => A j i
    | .inr (.inr j'), .inr j => if j' = j then -1 else 0
    | _, _ => 0

private def innerPrimalRhs {m n q : Type*} (g : q → ℝ) (μ lam η : ℝ) :
    ((q ⊕ Unit) ⊕ ((n ⊕ n) ⊕ m)) → ℝ
  | .inl (.inl k) => -g k
  | .inl (.inr ()) => η * lam - μ
  | _ => 0

private lemma innerPrimalMatrix_mulVec_le_iff {m n q p : Type*} [Fintype m] [Fintype p]
    [DecidableEq m] (A : Matrix m n ℝ) (b : m → ℝ) (D : Matrix q p ℝ) (g : q → ℝ)
    (U L : Matrix n p ℝ) (μ lam η : ℝ) (θ : p → ℝ) (γ : m → ℝ) :
    innerPrimalMatrix A b D U L η *ᵥ Sum.elim θ γ ≤ innerPrimalRhs g μ lam η ↔
      g ≤ D *ᵥ θ ∧ 0 ≤ γ ∧ b ⬝ᵥ γ ≤ η * lam - μ ∧ Aᵀ *ᵥ γ = (U - η • L) *ᵥ θ := by
  have h1 (k : q) : (innerPrimalMatrix A b D U L η *ᵥ Sum.elim θ γ) (.inl (.inl k)) =
      -(D *ᵥ θ) k := by simp [innerPrimalMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have h2 : (innerPrimalMatrix A b D U L η *ᵥ Sum.elim θ γ) (.inl (.inr ())) = b ⬝ᵥ γ := by
    simp [innerPrimalMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have h3 (i : n) : (innerPrimalMatrix A b D U L η *ᵥ Sum.elim θ γ) (.inr (.inl (.inl i))) =
      ((U - η • L) *ᵥ θ) i - (Aᵀ *ᵥ γ) i := by
    simp [innerPrimalMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sub_eq_add_neg]
  have h4 (i : n) : (innerPrimalMatrix A b D U L η *ᵥ Sum.elim θ γ) (.inr (.inl (.inr i))) =
      -((U - η • L) *ᵥ θ) i + (Aᵀ *ᵥ γ) i := by
    simp only [innerPrimalMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.of_apply,
      Sum.elim_inl, Sum.elim_inr, Matrix.transpose_apply, neg_mul, Finset.sum_neg_distrib]
  have h5 (j : m) : (innerPrimalMatrix A b D U L η *ᵥ Sum.elim θ γ) (.inr (.inr j)) = -γ j := by
    simp [innerPrimalMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, ite_mul]
  rw [Pi.le_def]
  simp only [Sum.forall, Unique.forall_iff, h1, h2, h3, h4, h5, innerPrimalRhs, neg_le_neg_iff]
  exact ⟨fun ⟨⟨hD, hb⟩, ⟨he1, he2⟩, hγ⟩ ↦ ⟨hD, fun j ↦ neg_nonpos.mp (hγ j), hb,
      funext fun i ↦ by linarith [he1 i, he2 i]⟩,
    fun ⟨hD, hγ, hb, hA⟩ ↦ ⟨⟨hD, hb⟩, ⟨fun i ↦ by linarith [congrFun hA i],
      fun i ↦ by linarith [congrFun hA i]⟩, fun j ↦ neg_nonpos.mpr (hγ j)⟩⟩

private lemma exists_innerDual_of_forall_le {m n q p : Type*} [Finite m] [Fintype n] [Fintype q]
    [Fintype p] {A : Matrix m n ℝ} {b : m → ℝ} {D : Matrix q p ℝ} {g : q → ℝ}
    {U L : Matrix n p ℝ} {μ lam η : ℝ} (hX_ne : (binaryPolytopePts A b).Nonempty)
    (hconv : convexHull ℝ (binaryPolytopePts A b) = A.halfspacePolyhedron b)
    (hpos : ∀ x ∈ binaryPolytopePts A b, ∀ θ ∈ uncertaintyPolyhedron D g, 0 < x ⬝ᵥ (L *ᵥ θ) + lam)
    (hUη : (reducedUncertaintySet (binaryPolytopePts A b) (uncertaintyPolyhedron D g)
      (linFracObj U L μ lam) η).Nonempty) (x : n → ℝ) (t δ : ℝ)
    (hbound : ∀ θ ∈ reducedUncertaintySet (binaryPolytopePts A b) (uncertaintyPolyhedron D g)
      (linFracObj U L μ lam) η, δ ≤ x ⬝ᵥ ((U - t • L) *ᵥ θ)) :
    ∃ (ψ : q → ℝ) (y : n → ℝ) (σ : ℝ),
      Dᵀ *ᵥ ψ - (U - η • L)ᵀ *ᵥ y = (U - t • L)ᵀ *ᵥ x ∧
        A *ᵥ y ≤ σ • b ∧ 0 ≤ ψ ∧ 0 ≤ σ ∧ δ ≤ g ⬝ᵥ ψ - (η * lam - μ) * σ := by
  classical
  let _ : Fintype m := Fintype.ofFinite m
  obtain ⟨θ₀, hθ₀⟩ := hUη
  obtain ⟨hg₀, γ₀, hγ₀, hb₀, hA₀⟩ :=
    (mem_reducedUncertaintySet_linFracObj_iff hX_ne hconv hpos η θ₀).mp hθ₀
  have hfeas : ∃ w : p ⊕ m → ℝ, innerPrimalMatrix A b D U L η *ᵥ w ≤ innerPrimalRhs g μ lam η :=
    ⟨Sum.elim θ₀ γ₀, (innerPrimalMatrix_mulVec_le_iff A b D g U L μ lam η θ₀ γ₀).mpr
      ⟨hg₀, hγ₀, hb₀, hA₀⟩⟩
  have hvalid : ∀ w : p ⊕ m → ℝ, innerPrimalMatrix A b D U L η *ᵥ w ≤ innerPrimalRhs g μ lam η →
      Sum.elim (-((U - t • L)ᵀ *ᵥ x)) 0 ⬝ᵥ w ≤ -δ := by
    intro w hw
    have hw_elim : w = Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) := by ext z; cases z <;> rfl
    rw [hw_elim] at hw ⊢
    obtain ⟨hgw, hγw, hbw, hAw⟩ :=
      (innerPrimalMatrix_mulVec_le_iff A b D g U L μ lam η _ _).mp hw
    have hle := hbound (w ∘ Sum.inl) ((mem_reducedUncertaintySet_linFracObj_iff hX_ne hconv hpos
      η _).mpr ⟨hgw, w ∘ Sum.inr, hγw, hbw, hAw⟩)
    have hdot : Sum.elim (-((U - t • L)ᵀ *ᵥ x)) (0 : m → ℝ) ⬝ᵥ
        Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) = -(x ⬝ᵥ ((U - t • L) *ᵥ (w ∘ Sum.inl))) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      simp [dotProduct, Fintype.sum_sum_type]
    linarith
  obtain ⟨u, hu0, hMu, hurhs⟩ := ((innerPrimalMatrix A b D U L η).farkas_affine hfeas
    (Sum.elim (-((U - t • L)ᵀ *ᵥ x)) 0) (-δ)).mp hvalid
  refine ⟨fun k ↦ u (.inl (.inl k)), fun i ↦ u (.inr (.inl (.inl i))) - u (.inr (.inl (.inr i))),
    u (.inl (.inr ())), ?_, ?_, fun k ↦ hu0 _, hu0 _, ?_⟩
  · ext r; have hr := congrFun hMu (.inl r)
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
      innerPrimalMatrix, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero, neg_mul,
      Finset.sum_neg_distrib, Sum.elim_inl, Pi.neg_apply, Pi.sub_apply, mul_sub,
      Finset.sum_sub_distrib] at hr ⊢
    linarith
  · intro j; have hj := congrFun hMu (.inr j)
    have hsm : (∑ x : m, (if x = j then (-1 : ℝ) else 0) * u (.inr (.inr x))) =
        -u (.inr (.inr j)) := by simp [ite_mul]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
      Fintype.sum_unique, innerPrimalMatrix, Matrix.of_apply, zero_mul, Finset.sum_const_zero,
      zero_add, neg_mul, Finset.sum_neg_distrib, hsm, Sum.elim_inr, Pi.zero_apply, Pi.smul_apply,
      smul_eq_mul, mul_sub, Finset.sum_sub_distrib] at hj ⊢
    have hdef : (default : Unit) = () := rfl
    have hu_nn : (0 : ℝ) ≤ u (.inr (.inr j)) := hu0 (.inr (.inr j))
    rw [hdef, mul_comm (b j)] at hj
    linarith
  · simp only [innerPrimalRhs, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, mul_zero,
      Finset.sum_const_zero, add_zero, mul_neg, Finset.sum_neg_distrib] at hurhs
    have hgψ : g ⬝ᵥ (fun k ↦ u (.inl (.inl k))) = ∑ k : q, u (.inl (.inl k)) * g k := by
      simp only [dotProduct, mul_comm]
    linarith

/-- Strong duality and attainment for the inner linear minimization over `U_η`. -/
theorem isGreatest_innerDual_linFrac {m n q p : Type*} [Finite m] [Fintype n] [Fintype q]
    [Fintype p] {A : Matrix m n ℝ} {b : m → ℝ} {D : Matrix q p ℝ} {g : q → ℝ}
    {U L : Matrix n p ℝ} {μ lam η : ℝ} (hX_ne : (binaryPolytopePts A b).Nonempty)
    (hconv : convexHull ℝ (binaryPolytopePts A b) = A.halfspacePolyhedron b)
    (hU_bdd : Bornology.IsBounded (uncertaintyPolyhedron D g))
    (hpos : ∀ x ∈ binaryPolytopePts A b, ∀ θ ∈ uncertaintyPolyhedron D g, 0 < x ⬝ᵥ (L *ᵥ θ) + lam)
    (hUη : (reducedUncertaintySet (binaryPolytopePts A b) (uncertaintyPolyhedron D g)
      (linFracObj U L μ lam) η).Nonempty) (x : n → ℝ) (t : ℝ) :
    IsGreatest
      {v : ℝ | ∃ (ψ : q → ℝ) (y : n → ℝ) (σ : ℝ),
        Dᵀ *ᵥ ψ - (U - η • L)ᵀ *ᵥ y = (U - t • L)ᵀ *ᵥ x ∧
          A *ᵥ y ≤ σ • b ∧ 0 ≤ ψ ∧ 0 ≤ σ ∧ v = g ⬝ᵥ ψ - (η * lam - μ) * σ}
      (sInf ((fun θ ↦ x ⬝ᵥ ((U - t • L) *ᵥ θ)) ''
        reducedUncertaintySet (binaryPolytopePts A b) (uncertaintyPolyhedron D g)
          (linFracObj U L μ lam) η)) := by
  classical
  let _ : Fintype m := Fintype.ofFinite m
  let Uη := reducedUncertaintySet (binaryPolytopePts A b) (uncertaintyPolyhedron D g)
    (linFracObj U L μ lam) η
  let δ := sInf ((fun θ ↦ x ⬝ᵥ ((U - t • L) *ᵥ θ)) '' Uη)
  have hbdd : BddBelow ((fun θ ↦ x ⬝ᵥ ((U - t • L) *ᵥ θ)) '' Uη) :=
    ((isCompact_uncertaintyPolyhedron hU_bdd).image
      (continuous_bilinear_dot (U - t • L) x)).bddBelow.mono
      (Set.image_mono (reducedUncertaintySet_subset _ _ _ η))
  have hub : ∀ (ψ : q → ℝ) (y : n → ℝ) (σ : ℝ),
      Dᵀ *ᵥ ψ - (U - η • L)ᵀ *ᵥ y = (U - t • L)ᵀ *ᵥ x →
      A *ᵥ y ≤ σ • b → 0 ≤ ψ → 0 ≤ σ → g ⬝ᵥ ψ - (η * lam - μ) * σ ≤ δ := by
    intro ψ y σ hdual hAy hψ hσ; refine le_csInf (hUη.image _) ?_
    rintro _ ⟨θ, hθ, rfl⟩
    obtain ⟨hgθ, γ, hγ, hbγ, hAγ⟩ :=
      (mem_reducedUncertaintySet_linFracObj_iff hX_ne hconv hpos η θ).mp hθ
    exact innerDual_weak_le hdual hAy hψ hσ hgθ hγ hbγ hAγ
  obtain ⟨ψ, y, σ, hdual, hAy, hψ, hσ, hδ_le⟩ :=
    exists_innerDual_of_forall_le hX_ne hconv hpos hUη x t δ
      fun θ hθ ↦ csInf_le hbdd (Set.mem_image_of_mem _ hθ)
  exact ⟨⟨ψ, y, σ, hdual, hAy, hψ, hσ, le_antisymm hδ_le (hub ψ y σ hdual hAy hψ hσ)⟩,
    fun _ ⟨ψ', y', σ', hd', hAy', hψ', hσ', hv⟩ ↦ hv ▸ hub ψ' y' σ' hd' hAy' hψ' hσ'⟩

/-- Value equality for the inner dual linear program over `U_η`. -/
theorem sInf_linFrac_eq_sSup_innerDual {m n q p : Type*} [Finite m] [Fintype n] [Fintype q]
    [Fintype p] {A : Matrix m n ℝ} {b : m → ℝ} {D : Matrix q p ℝ} {g : q → ℝ}
    {U L : Matrix n p ℝ} {μ lam η : ℝ} (hX_ne : (binaryPolytopePts A b).Nonempty)
    (hconv : convexHull ℝ (binaryPolytopePts A b) = A.halfspacePolyhedron b)
    (hU_bdd : Bornology.IsBounded (uncertaintyPolyhedron D g))
    (hpos : ∀ x ∈ binaryPolytopePts A b, ∀ θ ∈ uncertaintyPolyhedron D g, 0 < x ⬝ᵥ (L *ᵥ θ) + lam)
    (hUη : (reducedUncertaintySet (binaryPolytopePts A b) (uncertaintyPolyhedron D g)
      (linFracObj U L μ lam) η).Nonempty) (x : n → ℝ) (t : ℝ) :
    sInf ((fun θ ↦ x ⬝ᵥ ((U - t • L) *ᵥ θ)) ''
        reducedUncertaintySet (binaryPolytopePts A b) (uncertaintyPolyhedron D g)
          (linFracObj U L μ lam) η) =
      sSup {v : ℝ | ∃ (ψ : q → ℝ) (y : n → ℝ) (σ : ℝ),
        Dᵀ *ᵥ ψ - (U - η • L)ᵀ *ᵥ y = (U - t • L)ᵀ *ᵥ x ∧
          A *ᵥ y ≤ σ • b ∧ 0 ≤ ψ ∧ 0 ≤ σ ∧ v = g ⬝ᵥ ψ - (η * lam - μ) * σ} :=
  (isGreatest_innerDual_linFrac hX_ne hconv hU_bdd hpos hUη x t).csSup_eq.symm

/-- Feasibility predicate for the single-level bilinear mixed-integer reformulation. -/
def IsBilinearReformFeasible {m n q p : Type*} [Fintype n] [Fintype q]
    (A : Matrix m n ℝ) (b : m → ℝ) (D : Matrix q p ℝ) (g : q → ℝ) (U L : Matrix n p ℝ)
    (μ lam η : ℝ) (x : n → ℝ) (t : ℝ) (ψ : q → ℝ) (y : n → ℝ) (σ : ℝ) (z : n → ℝ) : Prop :=
  (∀ i, Optimization.IsBinary (x i)) ∧ t * lam - μ ≤ g ⬝ᵥ ψ - (η * lam - μ) * σ ∧
    Dᵀ *ᵥ ψ - (U - η • L)ᵀ *ᵥ y = Uᵀ *ᵥ x - Lᵀ *ᵥ z ∧ z = t • x ∧
    A *ᵥ x ≤ b ∧ A *ᵥ y ≤ σ • b ∧ 0 ≤ ψ ∧ 0 ≤ σ

theorem isBilinearReformFeasible_def {m n q p : Type*} [Fintype n] [Fintype q]
    (A : Matrix m n ℝ) (b : m → ℝ) (D : Matrix q p ℝ) (g : q → ℝ) (U L : Matrix n p ℝ)
    (μ lam η : ℝ) (x : n → ℝ) (t : ℝ) (ψ : q → ℝ) (y : n → ℝ) (σ : ℝ) (z : n → ℝ) :
    IsBilinearReformFeasible A b D g U L μ lam η x t ψ y σ z =
      ((∀ i, Optimization.IsBinary (x i)) ∧ t * lam - μ ≤ g ⬝ᵥ ψ - (η * lam - μ) * σ ∧
        Dᵀ *ᵥ ψ - (U - η • L)ᵀ *ᵥ y = Uᵀ *ᵥ x - Lᵀ *ᵥ z ∧ z = t • x ∧
        A *ᵥ x ≤ b ∧ A *ᵥ y ≤ σ • b ∧ 0 ≤ ψ ∧ 0 ≤ σ) := by rfl

@[simp, grind =]
theorem isBilinearReformFeasible_iff {m n q p : Type*} [Fintype n] [Fintype q]
    {A : Matrix m n ℝ} {b : m → ℝ} {D : Matrix q p ℝ} {g : q → ℝ} {U L : Matrix n p ℝ}
    {μ lam η : ℝ} {x : n → ℝ} {t : ℝ} {ψ : q → ℝ} {y : n → ℝ} {σ : ℝ} {z : n → ℝ} :
    IsBilinearReformFeasible A b D g U L μ lam η x t ψ y σ z ↔
      (∀ i, Optimization.IsBinary (x i)) ∧ t * lam - μ ≤ g ⬝ᵥ ψ - (η * lam - μ) * σ ∧
        Dᵀ *ᵥ ψ - (U - η • L)ᵀ *ᵥ y = Uᵀ *ᵥ x - Lᵀ *ᵥ z ∧ z = t • x ∧
        A *ᵥ x ≤ b ∧ A *ᵥ y ≤ σ • b ∧ 0 ≤ ψ ∧ 0 ≤ σ := by rfl

private lemma sub_smul_transpose_mulVec {n p : Type*} [Fintype n]
    (U L : Matrix n p ℝ) (t : ℝ) (x : n → ℝ) :
    (U - t • L)ᵀ *ᵥ x = Uᵀ *ᵥ x - Lᵀ *ᵥ (t • x) := by
  ext r; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.sub_apply,
    Matrix.smul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Exactness and maximum attainment of the single-level bilinear reformulation. -/
theorem isGreatest_bilinearReform {m n q p : Type*} [Finite m] [Fintype n] [Fintype q] [Fintype p]
    {A : Matrix m n ℝ} {b : m → ℝ} {D : Matrix q p ℝ} {g : q → ℝ} {U L : Matrix n p ℝ}
    {μ lam η : ℝ} (hX_ne : (binaryPolytopePts A b).Nonempty)
    (hconv : convexHull ℝ (binaryPolytopePts A b) = A.halfspacePolyhedron b)
    (hU_bdd : Bornology.IsBounded (uncertaintyPolyhedron D g))
    (hpos : ∀ x ∈ binaryPolytopePts A b, ∀ θ ∈ uncertaintyPolyhedron D g, 0 < x ⬝ᵥ (L *ᵥ θ) + lam)
    (hUη : (reducedUncertaintySet (binaryPolytopePts A b) (uncertaintyPolyhedron D g)
      (linFracObj U L μ lam) η).Nonempty) :
    IsGreatest {t : ℝ | ∃ x ψ y σ z, IsBilinearReformFeasible A b D g U L μ lam η x t ψ y σ z}
      (reducedRobustVal (binaryPolytopePts A b) (uncertaintyPolyhedron D g)
        (linFracObj U L μ lam) η) := by
  let X := binaryPolytopePts A b
  let Uset := uncertaintyPolyhedron D g
  let f := linFracObj U L μ lam
  let val := reducedRobustVal X Uset f η
  have himg_fin : ((fun x ↦ nominalCurveVal X Uset f x η) '' X).Finite :=
    (finite_binaryPolytopePts A b).image _
  obtain ⟨xStar, hxStar, hxStar_eq⟩ : val ∈ (fun x ↦ nominalCurveVal X Uset f x η) '' X := by
    rw [show val = sSup ((fun x ↦ nominalCurveVal X Uset f x η) '' X) from
      reducedRobustVal_def X Uset f η]
    exact himg_fin.isCompact.sSup_mem (hX_ne.image _)
  have hval_le_all : ∀ θ ∈ reducedUncertaintySet X Uset f η,
      val * lam - μ ≤ xStar ⬝ᵥ ((U - val • L) *ᵥ θ) := fun θ hθ ↦ by
    have hle : val ≤ f xStar θ := hxStar_eq ▸
      nominalCurveVal_le (bddBelow_linFracObj_reduced hU_bdd hpos hxStar η) hθ
    rw [show f xStar θ = (xStar ⬝ᵥ (U *ᵥ θ) + μ) / (xStar ⬝ᵥ (L *ᵥ θ) + lam) from rfl,
      le_div_iff₀ (hpos xStar hxStar θ (reducedUncertaintySet_subset X Uset f η hθ))] at hle
    rw [sub_smul_bilinear_dot U L val xStar θ]; linarith
  obtain ⟨ψStar, yStar, σStar, hdualStar, hAyStar, hψStar, hσStar, hobjStar⟩ :=
    exists_innerDual_of_forall_le hX_ne hconv hpos hUη xStar val (val * lam - μ) hval_le_all
  refine ⟨⟨xStar, ψStar, yStar, σStar, val • xStar, hxStar.1, hobjStar,
      by rwa [sub_smul_transpose_mulVec U L val xStar] at hdualStar, rfl, hxStar.2,
      hAyStar, hψStar, hσStar⟩, ?_⟩
  rintro t ⟨x, ψ, y, σ, _, hbin, ht_le, hdual, rfl, hAx, hAy, hψ, hσ⟩
  have hx : x ∈ X := ⟨hbin, hAx⟩
  rw [← sub_smul_transpose_mulVec U L t x] at hdual
  have hinf := (isGreatest_innerDual_linFrac hX_ne hconv hU_bdd hpos hUη x t).2
    ⟨ψ, y, σ, hdual, hAy, hψ, hσ, rfl⟩
  have hbdd_lin :
      BddBelow ((fun θ ↦ x ⬝ᵥ ((U - t • L) *ᵥ θ)) '' reducedUncertaintySet X Uset f η) :=
    ((isCompact_uncertaintyPolyhedron hU_bdd).image
      (continuous_bilinear_dot (U - t • L) x)).bddBelow.mono
      (Set.image_mono (reducedUncertaintySet_subset _ _ _ η))
  refine le_trans ((le_nominalCurveVal_iff hUη (bddBelow_linFracObj_reduced hU_bdd hpos hx η)).mpr
    fun θ hθ ↦ ?_) (le_reducedRobustVal himg_fin.bddAbove hx)
  have hw := ht_le.trans (hinf.trans (csInf_le hbdd_lin (Set.mem_image_of_mem _ hθ)))
  rw [sub_smul_bilinear_dot U L t x θ] at hw
  change t ≤ linFracObj U L μ lam x θ
  rw [linFracObj_apply, le_div_iff₀ (hpos x hx θ (reducedUncertaintySet_subset X Uset f η hθ))]
  linarith

/-- Optimal-value equality between `reducedRobustVal` and `sSup` of the bilinear reformulation. -/
theorem reducedRobustVal_eq_sSup_bilinearReform {m n q p : Type*} [Finite m] [Fintype n]
    [Fintype q] [Fintype p] {A : Matrix m n ℝ} {b : m → ℝ} {D : Matrix q p ℝ} {g : q → ℝ}
    {U L : Matrix n p ℝ} {μ lam η : ℝ} (hX_ne : (binaryPolytopePts A b).Nonempty)
    (hconv : convexHull ℝ (binaryPolytopePts A b) = A.halfspacePolyhedron b)
    (hU_bdd : Bornology.IsBounded (uncertaintyPolyhedron D g))
    (hpos : ∀ x ∈ binaryPolytopePts A b, ∀ θ ∈ uncertaintyPolyhedron D g, 0 < x ⬝ᵥ (L *ᵥ θ) + lam)
    (hUη : (reducedUncertaintySet (binaryPolytopePts A b) (uncertaintyPolyhedron D g)
      (linFracObj U L μ lam) η).Nonempty) :
    reducedRobustVal (binaryPolytopePts A b) (uncertaintyPolyhedron D g) (linFracObj U L μ lam) η =
      sSup {t : ℝ | ∃ x ψ y σ z, IsBilinearReformFeasible A b D g U L μ lam η x t ψ y σ z} :=
  (isGreatest_bilinearReform hX_ne hconv hU_bdd hpos hUη).csSup_eq.symm

end BilinearReformulation

/-! ### 3. Compact MILP reformulations for linear and linear-fractional objectives -/

section MILPReformulations

/-- Feasibility predicate for the compact MILP reformulation of the bilinear objective `θ ⬝ᵥ x`. -/
def IsLinearReformFeasible {m n q : Type*} [Fintype n] [Fintype q]
    (A : Matrix m n ℝ) (b : m → ℝ) (D : Matrix q n ℝ) (x : n → ℝ) (ψ : q → ℝ) (σ : ℝ) : Prop :=
  (∀ i, Optimization.IsBinary (x i)) ∧ A *ᵥ x ≤ b ∧ A *ᵥ (Dᵀ *ᵥ ψ - x) ≤ σ • b ∧ 0 ≤ ψ ∧ 0 ≤ σ

theorem isLinearReformFeasible_def {m n q : Type*} [Fintype n] [Fintype q]
    (A : Matrix m n ℝ) (b : m → ℝ) (D : Matrix q n ℝ) (x : n → ℝ) (ψ : q → ℝ) (σ : ℝ) :
    IsLinearReformFeasible A b D x ψ σ = ((∀ i, Optimization.IsBinary (x i)) ∧ A *ᵥ x ≤ b ∧
      A *ᵥ (Dᵀ *ᵥ ψ - x) ≤ σ • b ∧ 0 ≤ ψ ∧ 0 ≤ σ) := by rfl

@[simp, grind =]
theorem isLinearReformFeasible_iff {m n q : Type*} [Fintype n] [Fintype q]
    {A : Matrix m n ℝ} {b : m → ℝ} {D : Matrix q n ℝ} {x : n → ℝ} {ψ : q → ℝ} {σ : ℝ} :
    IsLinearReformFeasible A b D x ψ σ ↔ (∀ i, Optimization.IsBinary (x i)) ∧ A *ᵥ x ≤ b ∧
      A *ᵥ (Dᵀ *ᵥ ψ - x) ≤ σ • b ∧ 0 ≤ ψ ∧ 0 ≤ σ := by rfl

/-- Maximum attainment of the compact MILP reformulation for the linear objective `θ ⬝ᵥ x`. -/
theorem isGreatest_linearReform {m n q : Type*} [Finite m] [Fintype n] [Fintype q]
    {A : Matrix m n ℝ} {b : m → ℝ} {D : Matrix q n ℝ} {g : q → ℝ} {η : ℝ}
    (hX_ne : (binaryPolytopePts A b).Nonempty)
    (hconv : convexHull ℝ (binaryPolytopePts A b) = A.halfspacePolyhedron b)
    (hU_bdd : Bornology.IsBounded (uncertaintyPolyhedron D g))
    (hUη : (reducedUncertaintySet (binaryPolytopePts A b) (uncertaintyPolyhedron D g)
      (fun x θ ↦ θ ⬝ᵥ x) η).Nonempty) :
    IsGreatest {v : ℝ | ∃ x ψ σ, IsLinearReformFeasible A b D x ψ σ ∧ v = g ⬝ᵥ ψ - η * σ}
      (reducedRobustVal (binaryPolytopePts A b) (uncertaintyPolyhedron D g)
        (fun x θ ↦ θ ⬝ᵥ x) η) := by
  classical
  have hf_eq : linFracObj (1 : Matrix n n ℝ) 0 0 1 = fun x θ : n → ℝ ↦ θ ⬝ᵥ x := by
    ext x θ; simp [linFracObj_apply, dotProduct_comm]
  have hgreat := isGreatest_bilinearReform hX_ne hconv hU_bdd
    (L := 0) (lam := 1) (U := 1) (μ := 0) (fun _ _ _ _ ↦ by simp) (by rwa [hf_eq])
  rw [hf_eq] at hgreat
  have hub : ∀ v ∈ {v : ℝ | ∃ x ψ σ, IsLinearReformFeasible A b D x ψ σ ∧ v = g ⬝ᵥ ψ - η * σ},
      v ≤ reducedRobustVal (binaryPolytopePts A b) (uncertaintyPolyhedron D g)
        (fun x θ ↦ θ ⬝ᵥ x) η := by
    rintro _ ⟨x, ψ, σ, ⟨hbin, hAx, hAy, hψ, hσ⟩, rfl⟩
    exact hgreat.2 ⟨x, ψ, Dᵀ *ᵥ ψ - x, σ, (g ⬝ᵥ ψ - η * σ) • x, hbin, by linarith,
      by simp, rfl, hAx, hAy, hψ, hσ⟩
  obtain ⟨xStar, ψStar, yStar, σStar, _, hbin, ht_le, hdual, _, hAx, hAy, hψ, hσ⟩ := hgreat.1
  have hy : yStar = Dᵀ *ᵥ ψStar - xStar := by
    simp only [smul_zero, sub_zero, Matrix.transpose_one, Matrix.transpose_zero, Matrix.one_mulVec,
      Matrix.zero_mulVec] at hdual
    ext i; have hi := congrFun hdual i; simp only [Pi.sub_apply] at hi ⊢; linarith
  rw [hy] at hAy
  have hfeas : IsLinearReformFeasible A b D xStar ψStar σStar := ⟨hbin, hAx, hAy, hψ, hσ⟩
  exact ⟨⟨xStar, ψStar, σStar, hfeas, le_antisymm (by linarith) (hub _ ⟨_, _, _, hfeas, rfl⟩)⟩, hub⟩

/-- Exact MILP value reformulation for `reducedRobustVal` with linear objective `θ ⬝ᵥ x`. -/
theorem reducedRobustVal_eq_sSup_linearReform {m n q : Type*} [Finite m] [Fintype n] [Fintype q]
    {A : Matrix m n ℝ} {b : m → ℝ} {D : Matrix q n ℝ} {g : q → ℝ} {η : ℝ}
    (hX_ne : (binaryPolytopePts A b).Nonempty)
    (hconv : convexHull ℝ (binaryPolytopePts A b) = A.halfspacePolyhedron b)
    (hU_bdd : Bornology.IsBounded (uncertaintyPolyhedron D g))
    (hUη : (reducedUncertaintySet (binaryPolytopePts A b) (uncertaintyPolyhedron D g)
      (fun x θ ↦ θ ⬝ᵥ x) η).Nonempty) :
    reducedRobustVal (binaryPolytopePts A b) (uncertaintyPolyhedron D g) (fun x θ ↦ θ ⬝ᵥ x) η =
      sSup {v : ℝ | ∃ x ψ σ, IsLinearReformFeasible A b D x ψ σ ∧ v = g ⬝ᵥ ψ - η * σ} :=
  (isGreatest_linearReform hX_ne hconv hU_bdd hUη).csSup_eq.symm

/-- Feasibility predicate for the McCormick MILP reformulation on `[tLo, tHi]`. -/
def IsMcCormickReformFeasible {m n q p : Type*} [Fintype n] [Fintype q]
    (A : Matrix m n ℝ) (b : m → ℝ) (D : Matrix q p ℝ) (g : q → ℝ) (U L : Matrix n p ℝ)
    (μ lam η tLo tHi : ℝ) (x : n → ℝ) (t : ℝ) (ψ : q → ℝ) (y : n → ℝ) (σ : ℝ) (z : n → ℝ) : Prop :=
  (∀ i, Optimization.IsBinary (x i)) ∧ t * lam - μ ≤ g ⬝ᵥ ψ - (η * lam - μ) * σ ∧
    Dᵀ *ᵥ ψ - (U - η • L)ᵀ *ᵥ y = Uᵀ *ᵥ x - Lᵀ *ᵥ z ∧ t ∈ Set.Icc tLo tHi ∧
    (∀ i, Optimization.IsBilinearMcCormick (x i) t (z i) tLo tHi) ∧
    A *ᵥ x ≤ b ∧ A *ᵥ y ≤ σ • b ∧ 0 ≤ ψ ∧ 0 ≤ σ

theorem isMcCormickReformFeasible_def {m n q p : Type*} [Fintype n] [Fintype q]
    (A : Matrix m n ℝ) (b : m → ℝ) (D : Matrix q p ℝ) (g : q → ℝ) (U L : Matrix n p ℝ)
    (μ lam η tLo tHi : ℝ) (x : n → ℝ) (t : ℝ) (ψ : q → ℝ) (y : n → ℝ) (σ : ℝ) (z : n → ℝ) :
    IsMcCormickReformFeasible A b D g U L μ lam η tLo tHi x t ψ y σ z =
      ((∀ i, Optimization.IsBinary (x i)) ∧ t * lam - μ ≤ g ⬝ᵥ ψ - (η * lam - μ) * σ ∧
        Dᵀ *ᵥ ψ - (U - η • L)ᵀ *ᵥ y = Uᵀ *ᵥ x - Lᵀ *ᵥ z ∧ t ∈ Set.Icc tLo tHi ∧
        (∀ i, Optimization.IsBilinearMcCormick (x i) t (z i) tLo tHi) ∧
        A *ᵥ x ≤ b ∧ A *ᵥ y ≤ σ • b ∧ 0 ≤ ψ ∧ 0 ≤ σ) := by rfl

@[simp, grind =]
theorem isMcCormickReformFeasible_iff {m n q p : Type*} [Fintype n] [Fintype q]
    {A : Matrix m n ℝ} {b : m → ℝ} {D : Matrix q p ℝ} {g : q → ℝ} {U L : Matrix n p ℝ}
    {μ lam η tLo tHi : ℝ} {x : n → ℝ} {t : ℝ} {ψ : q → ℝ} {y : n → ℝ} {σ : ℝ} {z : n → ℝ} :
    IsMcCormickReformFeasible A b D g U L μ lam η tLo tHi x t ψ y σ z ↔
      (∀ i, Optimization.IsBinary (x i)) ∧ t * lam - μ ≤ g ⬝ᵥ ψ - (η * lam - μ) * σ ∧
        Dᵀ *ᵥ ψ - (U - η • L)ᵀ *ᵥ y = Uᵀ *ᵥ x - Lᵀ *ᵥ z ∧ t ∈ Set.Icc tLo tHi ∧
        (∀ i, Optimization.IsBilinearMcCormick (x i) t (z i) tLo tHi) ∧
        A *ᵥ x ≤ b ∧ A *ᵥ y ≤ σ • b ∧ 0 ≤ ψ ∧ 0 ≤ σ := by rfl

/-- Equivalence between McCormick MILP feasibility and bilinear feasibility on `[tLo, tHi]`. -/
theorem isMcCormickReformFeasible_iff_isBilinearReformFeasible {m n q p : Type*} [Fintype n]
    [Fintype q] {A : Matrix m n ℝ} {b : m → ℝ} {D : Matrix q p ℝ} {g : q → ℝ}
    {U L : Matrix n p ℝ} {μ lam η tLo tHi : ℝ} {x : n → ℝ} {t : ℝ} {ψ : q → ℝ} {y : n → ℝ}
    {σ : ℝ} {z : n → ℝ} :
    IsMcCormickReformFeasible A b D g U L μ lam η tLo tHi x t ψ y σ z ↔
      t ∈ Set.Icc tLo tHi ∧ IsBilinearReformFeasible A b D g U L μ lam η x t ψ y σ z := by
  rw [isMcCormickReformFeasible_iff, isBilinearReformFeasible_iff]
  refine ⟨fun ⟨hb, ht, hd, hI, hm, hAx, hAy, hψ, hσ⟩ ↦ ⟨hI, hb, ht, hd, funext fun i ↦ ?_,
      hAx, hAy, hψ, hσ⟩,
    fun ⟨hI, hb, ht, hd, hzx, hAx, hAy, hψ, hσ⟩ ↦ ⟨hb, ht, hd, hI, fun i ↦ ?_, hAx, hAy, hψ, hσ⟩⟩
  · simp [(Optimization.IsBilinearMcCormick.eq_mul_of_isBinary (hb i) hI.1 hI.2).mp (hm i),
      mul_comm]
  · exact (Optimization.IsBilinearMcCormick.eq_mul_of_isBinary (hb i) hI.1 hI.2).mpr
      (by simp [hzx, mul_comm])

/-- Maximum attainment of the McCormick MILP reformulation when `reducedRobustVal ∈ [tLo, tHi]`. -/
theorem isGreatest_mcCormickReform {m n q p : Type*} [Finite m] [Fintype n] [Fintype q] [Fintype p]
    {A : Matrix m n ℝ} {b : m → ℝ} {D : Matrix q p ℝ} {g : q → ℝ} {U L : Matrix n p ℝ}
    {μ lam η tLo tHi : ℝ} (hX_ne : (binaryPolytopePts A b).Nonempty)
    (hconv : convexHull ℝ (binaryPolytopePts A b) = A.halfspacePolyhedron b)
    (hU_bdd : Bornology.IsBounded (uncertaintyPolyhedron D g))
    (hpos : ∀ x ∈ binaryPolytopePts A b, ∀ θ ∈ uncertaintyPolyhedron D g, 0 < x ⬝ᵥ (L *ᵥ θ) + lam)
    (hUη : (reducedUncertaintySet (binaryPolytopePts A b) (uncertaintyPolyhedron D g)
      (linFracObj U L μ lam) η).Nonempty)
    (ht_mem : reducedRobustVal (binaryPolytopePts A b) (uncertaintyPolyhedron D g)
      (linFracObj U L μ lam) η ∈ Set.Icc tLo tHi) :
    IsGreatest
      {t : ℝ | ∃ x ψ y σ z, IsMcCormickReformFeasible A b D g U L μ lam η tLo tHi x t ψ y σ z}
      (reducedRobustVal (binaryPolytopePts A b) (uncertaintyPolyhedron D g)
        (linFracObj U L μ lam) η) := by
  have hgreat := isGreatest_bilinearReform hX_ne hconv hU_bdd hpos hUη
  obtain ⟨xStar, ψStar, yStar, σStar, zStar, hfeasStar⟩ := hgreat.1
  exact ⟨⟨xStar, ψStar, yStar, σStar, zStar,
      isMcCormickReformFeasible_iff_isBilinearReformFeasible.mpr ⟨ht_mem, hfeasStar⟩⟩,
    fun _ ⟨x, ψ, y, σ, z, hmc⟩ ↦
      hgreat.2 ⟨x, ψ, y, σ, z, (isMcCormickReformFeasible_iff_isBilinearReformFeasible.mp hmc).2⟩⟩

/-- Exact McCormick MILP value reformulation for `reducedRobustVal` on `[tLo, tHi]`. -/
theorem reducedRobustVal_eq_sSup_mcCormickReform {m n q p : Type*} [Finite m] [Fintype n]
    [Fintype q] [Fintype p] {A : Matrix m n ℝ} {b : m → ℝ} {D : Matrix q p ℝ} {g : q → ℝ}
    {U L : Matrix n p ℝ} {μ lam η tLo tHi : ℝ} (hX_ne : (binaryPolytopePts A b).Nonempty)
    (hconv : convexHull ℝ (binaryPolytopePts A b) = A.halfspacePolyhedron b)
    (hU_bdd : Bornology.IsBounded (uncertaintyPolyhedron D g))
    (hpos : ∀ x ∈ binaryPolytopePts A b, ∀ θ ∈ uncertaintyPolyhedron D g, 0 < x ⬝ᵥ (L *ᵥ θ) + lam)
    (hUη : (reducedUncertaintySet (binaryPolytopePts A b) (uncertaintyPolyhedron D g)
      (linFracObj U L μ lam) η).Nonempty)
    (ht_mem : reducedRobustVal (binaryPolytopePts A b) (uncertaintyPolyhedron D g)
      (linFracObj U L μ lam) η ∈ Set.Icc tLo tHi) :
    reducedRobustVal (binaryPolytopePts A b) (uncertaintyPolyhedron D g) (linFracObj U L μ lam) η =
      sSup {t : ℝ | ∃ x ψ y σ z,
        IsMcCormickReformFeasible A b D g U L μ lam η tLo tHi x t ψ y σ z} :=
  (isGreatest_mcCormickReform hX_ne hconv hU_bdd hpos hUη ht_mem).csSup_eq.symm

end MILPReformulations

/-! ### 4. Combinatorial totally unimodular and multinomial logit assortment examples -/

section Examples

private lemma isBinary_iff_mem_intPoints_of_Icc {n : Type*} {x : n → ℝ}
    (h01 : x ∈ Set.Icc (0 : n → ℝ) 1) : (∀ i, Optimization.IsBinary (x i)) ↔ x ∈ intPoints n := by
  rw [mem_intPoints_iff]; refine forall_congr' fun i ↦ ⟨fun hb ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
  · rcases (Optimization.isBinary_iff (x i)).mp hb with h | h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩
  · have hz0 : 0 ≤ z := by exact_mod_cast (hz ▸ h01.1 i : (0 : ℝ) ≤ z)
    have hz1 : z ≤ 1 := by exact_mod_cast (hz ▸ h01.2 i : (z : ℝ) ≤ 1)
    have hc : z = 0 ∨ z = 1 := by omega
    rw [Optimization.isBinary_iff]; rcases hc with rfl | rfl <;> simp [← hz]

/-- Ideal convex-hull property `conv(X) = {x | A x ≤ b}` for totally unimodular `A` embedding
`0 ≤ x ≤ 1`. -/
theorem convexHull_binaryPolytopePts_of_isTotallyUnimodular {m n : Type*} [Finite m] [Fintype n]
    {A : Matrix m n ℤ} (hA : A.IsTotallyUnimodular) {b : m → ℤ}
    (hIcc : (A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ)) ⊆ Set.Icc 0 1) :
    convexHull ℝ (binaryPolytopePts (A.map (Int.cast : ℤ → ℝ)) (fun i ↦ (b i : ℝ))) =
      (A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ)) := by
  let P := (A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ))
  have hpts : binaryPolytopePts (A.map (Int.cast : ℤ → ℝ)) (fun i ↦ (b i : ℝ)) =
      P ∩ intPoints n := by
    ext x; simp only [mem_binaryPolytopePts_iff, Set.mem_inter_iff, P,
      Matrix.mem_halfspacePolyhedron_iff]
    exact ⟨fun ⟨hb, hx⟩ ↦ ⟨hx, (isBinary_iff_mem_intPoints_of_Icc (hIcc hx)).mp hb⟩,
      fun ⟨hx, hz⟩ ↦ ⟨(isBinary_iff_mem_intPoints_of_Icc (hIcc hx)).mpr hz, hx⟩⟩
  rw [hpts, ← integerHull_def]
  exact hA.integerHull_halfspacePolyhedron_eq b
    ((isCompact_Icc (a := (0 : n → ℝ)) (b := 1)).isBounded.subset hIcc)

/-- Exact MILP value reformulation for combinatorial reduced robust optimization over a totally
unimodular polytope contained in `[0, 1]^n`. -/
theorem reducedRobustVal_eq_sSup_linearReform_of_isTotallyUnimodular {m n q : Type*} [Finite m]
    [Fintype n] [Fintype q] {A : Matrix m n ℤ} (hA : A.IsTotallyUnimodular) {b : m → ℤ}
    (hIcc : (A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ)) ⊆ Set.Icc 0 1)
    {D : Matrix q n ℝ} {g : q → ℝ} {η : ℝ}
    (hX_ne : (binaryPolytopePts (A.map (Int.cast : ℤ → ℝ)) (fun i ↦ (b i : ℝ))).Nonempty)
    (hU_bdd : Bornology.IsBounded (uncertaintyPolyhedron D g))
    (hUη : (reducedUncertaintySet
      (binaryPolytopePts (A.map (Int.cast : ℤ → ℝ)) (fun i ↦ (b i : ℝ)))
      (uncertaintyPolyhedron D g) (fun x θ ↦ θ ⬝ᵥ x) η).Nonempty) :
    reducedRobustVal (binaryPolytopePts (A.map (Int.cast : ℤ → ℝ)) (fun i ↦ (b i : ℝ)))
        (uncertaintyPolyhedron D g) (fun x θ ↦ θ ⬝ᵥ x) η =
      sSup {v : ℝ | ∃ x ψ σ,
        IsLinearReformFeasible (A.map (Int.cast : ℤ → ℝ)) (fun i ↦ (b i : ℝ)) D x ψ σ ∧
          v = g ⬝ᵥ ψ - η * σ} :=
  reducedRobustVal_eq_sSup_linearReform hX_ne
    (convexHull_binaryPolytopePts_of_isTotallyUnimodular hA hIcc) hU_bdd hUη

/-- Expected revenue objective `∑_{i ∈ S} (r_i θ_i) / (1 + ∑_{j ∈ S} θ_j)` under MNL. -/
noncomputable def mnlRev {n : ℕ} (r : Fin n → ℝ) (S : Finset (Fin n)) (θ : Fin n → ℝ) : ℝ :=
  ∑ i ∈ S, (r i * θ i) / (1 + ∑ j ∈ S, θ j)

theorem mnlRev_def {n : ℕ} (r : Fin n → ℝ) (S : Finset (Fin n)) (θ : Fin n → ℝ) :
    mnlRev r S θ = ∑ i ∈ S, (r i * θ i) / (1 + ∑ j ∈ S, θ j) := by rfl

@[simp, grind =]
theorem mnlRev_apply {n : ℕ} (r : Fin n → ℝ) (S : Finset (Fin n)) (θ : Fin n → ℝ) :
    mnlRev r S θ = ∑ i ∈ S, (r i * θ i) / (1 + ∑ j ∈ S, θ j) := by rfl

/-- Combined-numerator ratio representation `(∑_{i ∈ S} r_i θ_i) / (1 + ∑_{j ∈ S} θ_j)`. -/
theorem mnlRev_eq_sum_div {n : ℕ} (r : Fin n → ℝ) (S : Finset (Fin n)) (θ : Fin n → ℝ) :
    mnlRev r S θ = (∑ i ∈ S, r i * θ i) / (1 + ∑ j ∈ S, θ j) :=
  (Finset.sum_div S (fun i ↦ r i * θ i) (1 + ∑ j ∈ S, θ j)).symm

/-- Binary incidence vector in `{0, 1}^n` associated with an assortment `S : Finset (Fin n)`. -/
def mnlAssortmentVec {n : ℕ} (S : Finset (Fin n)) : Fin n → ℝ := fun i ↦ if i ∈ S then 1 else 0

theorem mnlAssortmentVec_def {n : ℕ} (S : Finset (Fin n)) :
    mnlAssortmentVec S = fun i ↦ if i ∈ S then 1 else 0 := by rfl

@[simp, grind =]
theorem mnlAssortmentVec_apply {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    mnlAssortmentVec S i = if i ∈ S then 1 else 0 := by rfl

/-- Constraint matrix cutting out `{x ∈ ℝ^n | 0 ≤ x ≤ 1 ∧ ∑_i x_i ≤ k}`. -/
def mnlCardMatrix (n : ℕ) : Matrix ((Fin n ⊕ Fin n) ⊕ Unit) (Fin n) ℝ :=
  Matrix.of (Sum.elim (Sum.elim (fun i j ↦ if i = j then -1 else 0)
    (fun i j ↦ if i = j then 1 else 0)) (fun _ _ ↦ 1))

theorem mnlCardMatrix_def (n : ℕ) :
    mnlCardMatrix n = Matrix.of (Sum.elim (Sum.elim (fun i j ↦ if i = j then -1 else 0)
      (fun i j ↦ if i = j then 1 else 0)) (fun _ _ ↦ 1)) := by rfl

@[simp, grind =]
theorem mnlCardMatrix_apply (n : ℕ) (row : (Fin n ⊕ Fin n) ⊕ Unit) (j : Fin n) :
    mnlCardMatrix n row j = Sum.elim (Sum.elim (fun i j ↦ if i = j then (-1 : ℝ) else 0)
      (fun i j ↦ if i = j then 1 else 0)) (fun _ _ ↦ 1) row j := by rfl

/-- Right-hand side vector for `{x ∈ ℝ^n | 0 ≤ x ≤ 1 ∧ ∑_i x_i ≤ k}`. -/
def mnlCardRhs (n k : ℕ) : (Fin n ⊕ Fin n) ⊕ Unit → ℝ :=
  Sum.elim (Sum.elim (0 : Fin n → ℝ) (1 : Fin n → ℝ)) (fun _ ↦ (k : ℝ))

theorem mnlCardRhs_def (n k : ℕ) :
    mnlCardRhs n k = Sum.elim (Sum.elim (0 : Fin n → ℝ) (1 : Fin n → ℝ)) (fun _ ↦ (k : ℝ)) := by rfl

@[simp, grind =]
theorem mnlCardRhs_apply (n k : ℕ) (row : (Fin n ⊕ Fin n) ⊕ Unit) :
    mnlCardRhs n k row =
      Sum.elim (Sum.elim (0 : Fin n → ℝ) (1 : Fin n → ℝ)) (fun _ ↦ (k : ℝ)) row := by rfl

private lemma mem_halfspacePolyhedron_mnlCard_iff {n k : ℕ} {x : Fin n → ℝ} :
    x ∈ (mnlCardMatrix n).halfspacePolyhedron (mnlCardRhs n k) ↔
      0 ≤ x ∧ x ≤ 1 ∧ ∑ i : Fin n, x i ≤ (k : ℝ) := by
  rw [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]
  simp only [Sum.forall, Unique.forall_iff, mnlCardRhs_apply, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, Pi.one_apply, Matrix.mulVec, dotProduct, mnlCardMatrix_apply, ite_mul,
    neg_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.le_def]
  exact ⟨fun ⟨⟨h0, h1⟩, hk⟩ ↦ ⟨fun i ↦ neg_nonpos.mp (h0 i), h1, hk⟩,
    fun ⟨h0, h1, hk⟩ ↦ ⟨⟨fun i ↦ neg_nonpos.mpr (h0 i), h1⟩, hk⟩⟩

/-- Ideal convex-hull description of binary vectors of Hamming weight at most `k`. -/
theorem convexHull_binaryPolytopePts_mnlCard (n k : ℕ) :
    convexHull ℝ (binaryPolytopePts (mnlCardMatrix n) (mnlCardRhs n k)) =
      (mnlCardMatrix n).halfspacePolyhedron (mnlCardRhs n k) := by
  let A₁ : Matrix Unit (Fin n) ℤ := Matrix.of fun _ _ ↦ 1
  have htu : A₁.IsTotallyUnimodular := by
    rw [Matrix.isTotallyUnimodular_iff]; intro d f g
    match d with
    | 0 => exact ⟨1, by simp⟩
    | 1 => exact ⟨1, by simp [A₁]⟩
    | _ + 2 => exact ⟨0, (Matrix.det_zero_of_row_eq Fin.zero_ne_one (by ext; rfl)).symm⟩
  have hbox_eq : {x : Fin n → ℝ | (fun _ ↦ ((0 : ℤ) : ℝ)) ≤ x ∧ x ≤ (fun _ ↦ ((1 : ℤ) : ℝ)) ∧
        (fun _ ↦ ((0 : ℤ) : ℝ)) ≤ A₁.map (Int.cast : ℤ → ℝ) *ᵥ x ∧
        A₁.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ (fun _ ↦ ((k : ℤ) : ℝ))} =
      (mnlCardMatrix n).halfspacePolyhedron (mnlCardRhs n k) := by
    ext x; rw [Set.mem_ofPred_eq, mem_halfspacePolyhedron_mnlCard_iff]
    simp only [Int.cast_zero, Int.cast_one, Int.cast_natCast, Pi.le_def, Unique.forall_iff,
      Matrix.mulVec, dotProduct, Matrix.map_apply, A₁, Matrix.of_apply, one_mul]
    exact ⟨fun ⟨h0, h1, _, hk⟩ ↦ ⟨h0, h1, hk⟩,
      fun ⟨h0, h1, hk⟩ ↦ ⟨h0, h1, Finset.sum_nonneg fun i _ ↦ h0 i, hk⟩⟩
  have hpts_eq : binaryPolytopePts (mnlCardMatrix n) (mnlCardRhs n k) =
      (mnlCardMatrix n).halfspacePolyhedron (mnlCardRhs n k) ∩ intPoints (Fin n) := by
    ext x; rw [mem_binaryPolytopePts_iff, Set.mem_inter_iff, ← Matrix.mem_halfspacePolyhedron_iff]
    refine ⟨fun ⟨hb, hx⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, hz⟩ ↦ ⟨?_, hx⟩⟩ <;>
      have h01 := mem_halfspacePolyhedron_mnlCard_iff.mp hx
    · exact (isBinary_iff_mem_intPoints_of_Icc ⟨h01.1, h01.2.1⟩).mp hb
    · exact (isBinary_iff_mem_intPoints_of_Icc ⟨h01.1, h01.2.1⟩).mpr hz
  have hhull := htu.integerHull_box_inter_eq 0 1 0 (fun _ ↦ (k : ℤ))
  simp only [Pi.zero_apply, Pi.one_apply] at hhull
  rwa [hbox_eq, integerHull_def, ← hpts_eq] at hhull

private lemma image_mnlAssortmentVec_eq_binaryPolytopePts (n k : ℕ) :
    mnlAssortmentVec '' {S : Finset (Fin n) | S.card ≤ k} =
      binaryPolytopePts (mnlCardMatrix n) (mnlCardRhs n k) := by
  ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, mem_binaryPolytopePts_iff,
    ← Matrix.mem_halfspacePolyhedron_iff, mem_halfspacePolyhedron_mnlCard_iff]
  constructor
  · rintro ⟨S, hS, rfl⟩
    refine ⟨fun _ ↦ Optimization.isBinary_ite _, fun i ↦ by by_cases hi : i ∈ S <;> simp [hi],
      fun i ↦ by by_cases hi : i ∈ S <;> simp [hi], ?_⟩
    simp only [mnlAssortmentVec_apply, Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.univ_inter]; exact_mod_cast hS
  · rintro ⟨hbin, _, _, hsum⟩
    let S : Finset (Fin n) := Finset.univ.filter fun i ↦ x i = 1
    have hx_eq : mnlAssortmentVec S = x := funext fun i ↦ by
      rcases (Optimization.isBinary_iff (x i)).mp (hbin i) with h | h <;>
        simp [S, mnlAssortmentVec_apply, h]
    refine ⟨S, ?_, hx_eq⟩; rw [← hx_eq] at hsum
    simp only [mnlAssortmentVec_apply, Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.univ_inter] at hsum; exact_mod_cast hsum

private lemma linFracObj_mnlAssortmentVec {n : ℕ} (r : Fin n → ℝ) (S : Finset (Fin n))
    (θ : Fin n → ℝ) :
    linFracObj (Matrix.diagonal r) 1 0 1 (mnlAssortmentVec S) θ = mnlRev r S θ := by
  rw [linFracObj_apply, mnlRev_eq_sum_div, add_zero, Matrix.one_mulVec]
  congr 1
  · simp [dotProduct, Matrix.mulVec_diagonal, mnlAssortmentVec_apply, ite_mul]
  · rw [add_comm]; congr 1; simp [dotProduct, mnlAssortmentVec_apply, ite_mul]

private lemma reducedUncertaintySet_mnlRev_eq {n k : ℕ} {q : Type*}
    (r : Fin n → ℝ) (D : Matrix q (Fin n) ℝ) (g : q → ℝ) (η : ℝ) :
    reducedUncertaintySet {S : Finset (Fin n) | S.card ≤ k} (uncertaintyPolyhedron D g)
        (mnlRev r) η =
      reducedUncertaintySet (binaryPolytopePts (mnlCardMatrix n) (mnlCardRhs n k))
        (uncertaintyPolyhedron D g) (linFracObj (Matrix.diagonal r) 1 0 1) η := by
  ext θ; simp only [mem_reducedUncertaintySet_iff,
    ← image_mnlAssortmentVec_eq_binaryPolytopePts n k, Set.forall_mem_image,
    linFracObj_mnlAssortmentVec]

private lemma reducedRobustVal_mnlRev_eq_linFracObj {n k : ℕ} {q : Type*}
    (r : Fin n → ℝ) (D : Matrix q (Fin n) ℝ) (g : q → ℝ) (η : ℝ) :
    reducedRobustVal {S : Finset (Fin n) | S.card ≤ k} (uncertaintyPolyhedron D g) (mnlRev r) η =
      reducedRobustVal (binaryPolytopePts (mnlCardMatrix n) (mnlCardRhs n k))
        (uncertaintyPolyhedron D g) (linFracObj (Matrix.diagonal r) 1 0 1) η := by
  rw [reducedRobustVal_def, reducedRobustVal_def,
    ← image_mnlAssortmentVec_eq_binaryPolytopePts n k, Set.image_image]
  congr 1; refine Set.image_congr fun S _ ↦ ?_
  rw [nominalCurveVal_def, nominalCurveVal_def, image_mnlAssortmentVec_eq_binaryPolytopePts n k,
    ← reducedUncertaintySet_mnlRev_eq]
  simp only [linFracObj_mnlAssortmentVec]

private lemma mnlRev_bounds {n : ℕ} {r : Fin n → ℝ} (hn : 0 < n) (hr : ∀ i, 0 < r i)
    (S : Finset (Fin n)) {θ : Fin n → ℝ} (hθ0 : 0 ≤ θ) :
    0 ≤ mnlRev r S θ ∧ mnlRev r S θ ≤ sSup (Set.range r) := by
  have hr_bdd : BddAbove (Set.range r) := (Set.finite_range r).bddAbove
  have hden : 0 < 1 + ∑ j ∈ S, θ j := by
    linarith [show 0 ≤ ∑ j ∈ S, θ j from Finset.sum_nonneg fun j _ ↦ hθ0 j]
  rw [mnlRev_eq_sum_div]
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hr i).le (hθ0 i)) hden.le, ?_⟩
  rw [div_le_iff₀ hden]
  have hle1 : ∑ i ∈ S, r i * θ i ≤ sSup (Set.range r) * ∑ i ∈ S, θ i := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (le_csSup hr_bdd ⟨i, rfl⟩) (hθ0 i)
  have hrMax : 0 ≤ sSup (Set.range r) := (hr ⟨0, hn⟩).le.trans (le_csSup hr_bdd ⟨⟨0, hn⟩, rfl⟩)
  nlinarith

private lemma continuousOn_mnlRev {n : ℕ} (r : Fin n → ℝ) (S : Finset (Fin n))
    {U : Set (Fin n → ℝ)} (hU : ∀ θ ∈ U, 0 ≤ θ) : ContinuousOn (mnlRev r S) U := by
  rw [show mnlRev r S = fun θ ↦ (∑ i ∈ S, r i * θ i) / (1 + ∑ j ∈ S, θ j) from
    funext fun θ ↦ mnlRev_eq_sum_div r S θ]
  refine (Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn (by fun_prop))
    fun θ hθ ↦ ?_
  linarith [show 0 ≤ ∑ j ∈ S, θ j from Finset.sum_nonneg fun j _ ↦ hU θ hθ j]

/-- Maximum attainment of the compact McCormick MILP reformulation for MNL assortment reduced
robust optimization on `[0, sSup (Set.range r)]`. -/
theorem isGreatest_mnlRev_mcCormickReform {n k : ℕ} {q : Type*} [Fintype q] {r : Fin n → ℝ}
    (hn : 0 < n) (hr : ∀ i, 0 < r i) {D : Matrix q (Fin n) ℝ} {g : q → ℝ}
    (hU_bdd : Bornology.IsBounded (uncertaintyPolyhedron D g))
    (hθ_nonneg : ∀ θ ∈ uncertaintyPolyhedron D g, 0 ≤ θ) {η : ℝ}
    (hUη : (reducedUncertaintySet {S : Finset (Fin n) | S.card ≤ k}
      (uncertaintyPolyhedron D g) (mnlRev r) η).Nonempty) :
    IsGreatest
      {t : ℝ | ∃ x ψ y σ z, IsMcCormickReformFeasible (mnlCardMatrix n) (mnlCardRhs n k) D g
        (Matrix.diagonal r) 1 0 1 η 0 (sSup (Set.range r)) x t ψ y σ z}
      (reducedRobustVal {S : Finset (Fin n) | S.card ≤ k}
        (uncertaintyPolyhedron D g) (mnlRev r) η) := by
  have hX_ne : (binaryPolytopePts (mnlCardMatrix n) (mnlCardRhs n k)).Nonempty := by
    rw [← image_mnlAssortmentVec_eq_binaryPolytopePts]; exact ⟨_, ∅, Nat.zero_le k, rfl⟩
  have hpos : ∀ x ∈ binaryPolytopePts (mnlCardMatrix n) (mnlCardRhs n k),
      ∀ θ ∈ uncertaintyPolyhedron D g, 0 < x ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ θ) + 1 := by
    intro x hx θ hθ; rw [Matrix.one_mulVec]
    linarith [show 0 ≤ x ⬝ᵥ θ from
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hx.1 i).nonneg (hθ_nonneg θ hθ i)]
  have hUη' : (reducedUncertaintySet (binaryPolytopePts (mnlCardMatrix n) (mnlCardRhs n k))
      (uncertaintyPolyhedron D g) (linFracObj (Matrix.diagonal r) 1 0 1) η).Nonempty := by
    rwa [← reducedUncertaintySet_mnlRev_eq]
  have ht_mem : reducedRobustVal (binaryPolytopePts (mnlCardMatrix n) (mnlCardRhs n k))
      (uncertaintyPolyhedron D g) (linFracObj (Matrix.diagonal r) 1 0 1) η ∈
      Set.Icc 0 (sSup (Set.range r)) := by
    rw [← reducedRobustVal_mnlRev_eq_linFracObj]
    let Xk : Set (Finset (Fin n)) := {S | S.card ≤ k}
    have ⟨θ₀, hθ₀⟩ := hUη
    have hcb (S : Finset (Fin n)) :
        0 ≤ nominalCurveVal Xk (uncertaintyPolyhedron D g) (mnlRev r) S η ∧
          nominalCurveVal Xk (uncertaintyPolyhedron D g) (mnlRev r) S η ≤ sSup (Set.range r) := by
      have hbB : BddBelow ((fun θ ↦ mnlRev r S θ) ''
          reducedUncertaintySet Xk (uncertaintyPolyhedron D g) (mnlRev r) η) :=
        ⟨0, Set.forall_mem_image.mpr fun θ hθ ↦
          (mnlRev_bounds hn hr S (hθ_nonneg θ (reducedUncertaintySet_subset _ _ _ η hθ))).1⟩
      exact ⟨(le_nominalCurveVal_iff hUη hbB).mpr fun θ hθ ↦
        (mnlRev_bounds hn hr S (hθ_nonneg θ (reducedUncertaintySet_subset _ _ _ η hθ))).1,
        (nominalCurveVal_le hbB hθ₀).trans
          (mnlRev_bounds hn hr S (hθ_nonneg θ₀ (reducedUncertaintySet_subset _ _ _ η hθ₀))).2⟩
    have hbA : BddAbove ((fun S ↦
        nominalCurveVal Xk (uncertaintyPolyhedron D g) (mnlRev r) S η) '' Xk) :=
      ⟨sSup (Set.range r), Set.forall_mem_image.mpr fun S _ ↦ (hcb S).2⟩
    exact ⟨(hcb ∅).1.trans (le_reducedRobustVal hbA (Nat.zero_le k)),
      (reducedRobustVal_le_iff ⟨∅, Nat.zero_le k⟩ hbA).mpr fun S _ ↦ (hcb S).2⟩
  rw [reducedRobustVal_mnlRev_eq_linFracObj]
  exact isGreatest_mcCormickReform hX_ne (convexHull_binaryPolytopePts_mnlCard n k)
    hU_bdd hpos hUη' ht_mem

/-- Exact McCormick MILP value reformulation for MNL assortment reduced robust optimization. -/
theorem reducedRobustVal_mnlRev_eq_sSup_mcCormickReform {n k : ℕ} {q : Type*} [Fintype q]
    {r : Fin n → ℝ} (hn : 0 < n) (hr : ∀ i, 0 < r i) {D : Matrix q (Fin n) ℝ} {g : q → ℝ}
    (hU_bdd : Bornology.IsBounded (uncertaintyPolyhedron D g))
    (hθ_nonneg : ∀ θ ∈ uncertaintyPolyhedron D g, 0 ≤ θ) {η : ℝ}
    (hUη : (reducedUncertaintySet {S : Finset (Fin n) | S.card ≤ k}
      (uncertaintyPolyhedron D g) (mnlRev r) η).Nonempty) :
    reducedRobustVal {S : Finset (Fin n) | S.card ≤ k} (uncertaintyPolyhedron D g) (mnlRev r) η =
      sSup {t : ℝ | ∃ x ψ y σ z, IsMcCormickReformFeasible (mnlCardMatrix n) (mnlCardRhs n k) D g
        (Matrix.diagonal r) 1 0 1 η 0 (sSup (Set.range r)) x t ψ y σ z} :=
  (isGreatest_mnlRev_mcCormickReform hn hr hU_bdd hθ_nonneg hUη).csSup_eq.symm

/-- Nonconvexity of `θ ↦ mnlRev r {i} θ` on `{θ | 0 ≤ θ}` whenever `0 < r i`. -/
theorem not_convexOn_mnlRev_nonneg {n : ℕ} {r : Fin n → ℝ} (i : Fin n) (hri : 0 < r i) :
    ¬ ConvexOn ℝ {θ : Fin n → ℝ | 0 ≤ θ} (mnlRev r {i}) := by
  intro hconv
  have hineq := hconv.2 (show (0 : Fin n → ℝ) ∈ {θ | 0 ≤ θ} from fun _ ↦ le_rfl)
    (show (fun _ : Fin n ↦ (2 : ℝ)) ∈ {θ | 0 ≤ θ} from fun _ ↦ by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  rw [show (1 / 2 : ℝ) • (0 : Fin n → ℝ) + (1 / 2 : ℝ) • (fun _ : Fin n ↦ (2 : ℝ)) =
    fun _ : Fin n ↦ (1 : ℝ) by ext; norm_num] at hineq
  simp only [mnlRev_apply, Finset.sum_singleton, Pi.zero_apply, mul_zero, add_zero, zero_div,
    smul_eq_mul] at hineq
  linarith

/-! #### Concrete two-product nonconvex MNL instance with positive value of human expertise -/

/-- Uncertainty set `{θ ∈ ℝ^2 | θ 0 + θ 1 = 3 ∧ 1 ≤ θ 0 ∧ 1 ≤ θ 1}` for the two-product MNL
instance. -/
def mnlTwoUncertaintySet : Set (Fin 2 → ℝ) := {θ | θ 0 + θ 1 = 3 ∧ 1 ≤ θ 0 ∧ 1 ≤ θ 1}

theorem mnlTwoUncertaintySet_def :
    mnlTwoUncertaintySet = {θ | θ 0 + θ 1 = 3 ∧ 1 ≤ θ 0 ∧ 1 ≤ θ 1} := by rfl

@[simp, grind =]
theorem mem_mnlTwoUncertaintySet_iff {θ : Fin 2 → ℝ} :
    θ ∈ mnlTwoUncertaintySet ↔ θ 0 + θ 1 = 3 ∧ 1 ≤ θ 0 ∧ 1 ≤ θ 1 := by rfl

private def mnlTwoMatrix : Matrix ((Unit ⊕ Unit) ⊕ Fin 2) (Fin 2) ℝ :=
  Matrix.of (Sum.elim (Sum.elim (fun _ _ ↦ 1) (fun _ _ ↦ -1)) (fun i j ↦ if i = j then 1 else 0))

private def mnlTwoRhs : (Unit ⊕ Unit) ⊕ Fin 2 → ℝ :=
  Sum.elim (Sum.elim (fun _ ↦ 3) (fun _ ↦ -3)) (fun _ ↦ 1)

private lemma mnlTwoUncertaintySet_eq_polyhedron :
    mnlTwoUncertaintySet = uncertaintyPolyhedron mnlTwoMatrix mnlTwoRhs := by
  ext θ; rw [mem_mnlTwoUncertaintySet_iff, mem_uncertaintyPolyhedron_iff, Pi.le_def]
  simp only [Sum.forall, Unique.forall_iff, Fin.forall_fin_two, mnlTwoRhs, Sum.elim_inl,
    Sum.elim_inr, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mnlTwoMatrix, Matrix.of_apply,
    one_mul, neg_mul, ite_mul, zero_mul, Fin.isValue]
  norm_num; intro _ _; exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ by linarith⟩

private lemma isBounded_mnlTwoUncertaintySet : Bornology.IsBounded mnlTwoUncertaintySet := by
  refine (isCompact_univ_pi fun _ : Fin 2 ↦ isCompact_Icc (a := (1 : ℝ)) (b := 2)).isBounded.subset
    fun θ ⟨hsum, h0, h1⟩ i _ ↦ ?_
  fin_cases i <;> simp <;> constructor <;> linarith

private lemma mnlTwo_nonneg : ∀ θ ∈ mnlTwoUncertaintySet, 0 ≤ θ := fun θ hθ i ↦ by
  obtain ⟨_, h0, h1⟩ := mem_mnlTwoUncertaintySet_iff.mp hθ; fin_cases i <;> simp <;> linarith

private lemma card_le_one_fin_two {S : Finset (Fin 2)} (hS : S.card ≤ 1) :
    S = ∅ ∨ S = {0} ∨ S = {1} := by
  rcases (by omega : S.card = 0 ∨ S.card = 1) with h0 | h1
  · exact Or.inl (Finset.card_eq_zero.mp h0)
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
    fin_cases i <;> [exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]

private lemma mnlRev_mnlTwo_mid_le {S : Finset (Fin 2)} (hS : S.card ≤ 1) :
    mnlRev (fun _ ↦ 1) S ![3 / 2, 3 / 2] ≤ 3 / 5 := by
  rcases card_le_one_fin_two hS with rfl | rfl | rfl <;> simp [mnlRev_apply] <;> norm_num

/-- Failure of parameter convexity (`¬ ConvexOn`) on `mnlTwoUncertaintySet`. -/
theorem not_convexOn_mnlTwoUncertaintySet :
    ¬ ConvexOn ℝ mnlTwoUncertaintySet (fun θ ↦ mnlRev (fun _ ↦ 1) {0} θ) := by
  intro hconv
  have hineq := hconv.2 (show (![1, 2] : Fin 2 → ℝ) ∈ mnlTwoUncertaintySet by simp; norm_num)
    (show (![2, 1] : Fin 2 → ℝ) ∈ mnlTwoUncertaintySet by simp; norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  rw [show (1 / 2 : ℝ) • (![1, 2] : Fin 2 → ℝ) + (1 / 2 : ℝ) • (![2, 1] : Fin 2 → ℝ) =
    ![3 / 2, 3 / 2] by ext i; fin_cases i <;> norm_num] at hineq
  simp only [mnlRev_apply, Finset.sum_singleton, Matrix.cons_val_zero, one_mul,
    smul_eq_mul] at hineq
  norm_num at hineq

/-- Traditional robust optimal value `1 / 2` for the two-product MNL instance. -/
theorem robustVal_mnlTwo_eq :
    robustVal {S : Finset (Fin 2) | S.card ≤ 1} mnlTwoUncertaintySet (mnlRev (fun _ ↦ 1)) =
      1 / 2 := by
  have h12 : (![1, 2] : Fin 2 → ℝ) ∈ mnlTwoUncertaintySet := by simp; norm_num
  have h21 : (![2, 1] : Fin 2 → ℝ) ∈ mnlTwoUncertaintySet := by simp; norm_num
  have hwc0 : worstCaseVal mnlTwoUncertaintySet (mnlRev (fun _ ↦ 1)) {0} = 1 / 2 := by
    rw [IsMinOn.worstCaseVal_eq h12 fun θ hθ ↦ ?_]; · simp [mnlRev_apply]; norm_num
    obtain ⟨_, h0, _⟩ := mem_mnlTwoUncertaintySet_iff.mp hθ
    change mnlRev (fun _ ↦ 1) {0} ![1, 2] ≤ mnlRev (fun _ ↦ 1) {0} θ
    simp only [mnlRev_apply, Finset.sum_singleton, one_mul, Matrix.cons_val_zero]
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  have hwc1 : worstCaseVal mnlTwoUncertaintySet (mnlRev (fun _ ↦ 1)) {1} = 1 / 2 := by
    rw [IsMinOn.worstCaseVal_eq h21 fun θ hθ ↦ ?_]; · simp [mnlRev_apply]; norm_num
    obtain ⟨_, _, h1⟩ := mem_mnlTwoUncertaintySet_iff.mp hθ
    change mnlRev (fun _ ↦ 1) {1} ![2, 1] ≤ mnlRev (fun _ ↦ 1) {1} θ
    simp only [mnlRev_apply, Finset.sum_singleton, one_mul, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  have hwc_empty : worstCaseVal mnlTwoUncertaintySet (mnlRev (fun _ ↦ 1)) ∅ = 0 := by
    rw [IsMinOn.worstCaseVal_eq h12 fun _ _ ↦ by simp [mnlRev_apply]]; simp [mnlRev_apply]
  rw [robustVal_def]; refine IsGreatest.csSup_eq ⟨⟨{0}, by simp, hwc0⟩, ?_⟩
  rintro _ ⟨S, hS, rfl⟩; dsimp only
  rcases card_le_one_fin_two hS with rfl | rfl | rfl
  · rw [hwc_empty]; norm_num
  · rw [hwc0]
  · rw [hwc1]

/-- Min-max optimal value `3 / 5` for the two-product MNL instance. -/
theorem minmaxVal_mnlTwo_eq :
    minmaxVal {S : Finset (Fin 2) | S.card ≤ 1} mnlTwoUncertaintySet (mnlRev (fun _ ↦ 1)) =
      3 / 5 := by
  let X : Set (Finset (Fin 2)) := {S | S.card ≤ 1}
  have h32 : (![3 / 2, 3 / 2] : Fin 2 → ℝ) ∈ mnlTwoUncertaintySet := by simp; norm_num
  have hbddA (θ : Fin 2 → ℝ) : BddAbove ((fun S ↦ mnlRev (fun _ ↦ 1) S θ) '' X) :=
    (X.toFinite.image _).bddAbove
  have hnom_32 : nominalOpt X (mnlRev (fun _ ↦ 1)) ![3 / 2, 3 / 2] = 3 / 5 := by
    rw [nominalOpt_def]
    exact IsGreatest.csSup_eq ⟨⟨{0}, by simp [X], by simp [mnlRev_apply]; norm_num⟩,
      fun _ ⟨_, hS, hv⟩ ↦ hv ▸ mnlRev_mnlTwo_mid_le hS⟩
  have hmin : IsMinOn (nominalOpt X (mnlRev (fun _ ↦ 1))) mnlTwoUncertaintySet ![3 / 2, 3 / 2] := by
    intro θ hθ; obtain ⟨hsum, h0, h1⟩ := mem_mnlTwoUncertaintySet_iff.mp hθ
    change nominalOpt X (mnlRev (fun _ ↦ 1)) ![3 / 2, 3 / 2] ≤ nominalOpt X (mnlRev (fun _ ↦ 1)) θ
    rw [hnom_32]; rcases le_total (3 / 2 : ℝ) (θ 0) with hge0 | hle0
    · refine le_trans ?_ (le_nominalOpt (hbddA θ) (x := {0}) (by simp [X]))
      simp only [mnlRev_apply, Finset.sum_singleton, one_mul]
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    · refine le_trans ?_ (le_nominalOpt (hbddA θ) (x := {1}) (by simp [X]))
      simp only [mnlRev_apply, Finset.sum_singleton, one_mul]
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  rw [IsMinOn.minmaxVal_eq h32 hmin, hnom_32]

/-- Reduced uncertainty set `{![3 / 2, 3 / 2]}` at `η = 3 / 5` for the two-product MNL instance. -/
theorem reducedUncertaintySet_mnlTwo_eq :
    reducedUncertaintySet {S : Finset (Fin 2) | S.card ≤ 1} mnlTwoUncertaintySet
      (mnlRev (fun _ ↦ 1)) (3 / 5) = {![3 / 2, 3 / 2]} := by
  ext θ; rw [mem_reducedUncertaintySet_iff, Set.mem_singleton_iff]; constructor
  · rintro ⟨⟨hsum, h0, h1⟩, hle⟩
    have hle_i (i : Fin 2) : θ i ≤ 3 / 2 := by
      have h := hle {i} (by simp); simp only [mnlRev_apply, Finset.sum_singleton, one_mul] at h
      have hp : 0 < 1 + θ i := by fin_cases i <;> simp <;> linarith
      rw [div_le_div_iff₀ hp (by norm_num)] at h; linarith
    have := hle_i 0; have := hle_i 1; ext i; fin_cases i <;> simp <;> linarith
  · rintro rfl; exact ⟨by simp; norm_num, fun _ hS ↦ mnlRev_mnlTwo_mid_le hS⟩

/-- Reduced robust optimal value `3 / 5` at `η = 3 / 5` for the two-product MNL instance. -/
theorem reducedRobustVal_mnlTwo_eq :
    reducedRobustVal {S : Finset (Fin 2) | S.card ≤ 1} mnlTwoUncertaintySet
      (mnlRev (fun _ ↦ 1)) (3 / 5) = 3 / 5 := by
  let X : Set (Finset (Fin 2)) := {S | S.card ≤ 1}
  have hcurve (S : Finset (Fin 2)) :
      nominalCurveVal X mnlTwoUncertaintySet (mnlRev (fun _ ↦ 1)) S (3 / 5) =
        mnlRev (fun _ ↦ 1) S ![3 / 2, 3 / 2] := by
    rw [nominalCurveVal_def, show X = {S | S.card ≤ 1} from rfl, reducedUncertaintySet_mnlTwo_eq,
      Set.image_singleton, csInf_singleton]
  rw [reducedRobustVal_def]
  exact IsGreatest.csSup_eq
    ⟨⟨{0}, by simp, by dsimp only; rw [hcurve]; simp [mnlRev_apply]; norm_num⟩,
      fun _ ⟨S, hS, hv⟩ ↦ hv ▸ (hcurve S).trans_le (mnlRev_mnlTwo_mid_le hS)⟩

/-- Strictly positive value of human expertise `Δ = 1 / 10` for the two-product MNL instance. -/
theorem valueOfHumanExpertise_mnlTwo_eq :
    valueOfHumanExpertise {S : Finset (Fin 2) | S.card ≤ 1} mnlTwoUncertaintySet
      (mnlRev (fun _ ↦ 1)) = 1 / 10 := by
  let X : Set (Finset (Fin 2)) := {S | S.card ≤ 1}
  have hU_ne : mnlTwoUncertaintySet.Nonempty := ⟨![3 / 2, 3 / 2], by simp; norm_num⟩
  have hU_comp : IsCompact mnlTwoUncertaintySet := by
    rw [mnlTwoUncertaintySet_eq_polyhedron]
    exact isCompact_uncertaintyPolyhedron
      (mnlTwoUncertaintySet_eq_polyhedron ▸ isBounded_mnlTwoUncertaintySet)
  have hsup1 : sSup (Set.range fun _ : Fin 2 ↦ (1 : ℝ)) = 1 := by
    rw [Set.range_const, csSup_singleton]
  have hf_bddB : BddBelow (Set.image2 (mnlRev (fun _ ↦ 1)) X mnlTwoUncertaintySet) :=
    ⟨0, fun _ ⟨S, _, θ, hθ, h⟩ ↦ h ▸
      (mnlRev_bounds (by decide) (fun _ ↦ zero_lt_one) S (mnlTwo_nonneg θ hθ)).1⟩
  have hf_bddA : BddAbove (Set.image2 (mnlRev (fun _ ↦ 1)) X mnlTwoUncertaintySet) :=
    ⟨1, fun _ ⟨S, _, θ, hθ, h⟩ ↦ h ▸
      ((mnlRev_bounds (by decide) (fun _ ↦ zero_lt_one) S (mnlTwo_nonneg θ hθ)).2).trans hsup1.le⟩
  have hf_lsc : ∀ S ∈ X, LowerSemicontinuousOn (mnlRev (fun _ ↦ 1) S) mnlTwoUncertaintySet :=
    fun S _ ↦ (continuousOn_mnlRev _ S mnlTwo_nonneg).lowerSemicontinuousOn
  rw [valueOfHumanExpertise_eq ⟨∅, Nat.zero_le 1⟩ hU_ne hU_comp hf_bddB hf_bddA hf_lsc,
    minmaxVal_mnlTwo_eq, reducedRobustVal_mnlTwo_eq, robustVal_mnlTwo_eq]; norm_num

/-- Joint intended-domain non-vacuity and McCormick MILP exactness witness on the two-product MNL
instance: parameter convexity fails, `valueOfHumanExpertise > 0`, and the McCormick MILP at
`η = 3 / 5` on `[0, 1]` attains its maximum at `3 / 5`. -/
theorem mnlTwo_mcCormickReform_nonvacuous :
    ¬ ConvexOn ℝ mnlTwoUncertaintySet (fun θ ↦ mnlRev (fun _ ↦ 1) {0} θ) ∧
      0 < valueOfHumanExpertise {S : Finset (Fin 2) | S.card ≤ 1} mnlTwoUncertaintySet
        (mnlRev (fun _ ↦ 1)) ∧
      ∃ (q : Type) (_ : Fintype q) (D : Matrix q (Fin 2) ℝ) (g : q → ℝ),
        uncertaintyPolyhedron D g = mnlTwoUncertaintySet ∧
        IsGreatest
          {t : ℝ | ∃ x ψ y σ z,
            IsMcCormickReformFeasible (mnlCardMatrix 2) (mnlCardRhs 2 1) D g
              (Matrix.diagonal fun _ ↦ (1 : ℝ)) 1 0 1 (3 / 5) 0 1 x t ψ y σ z}
          (3 / 5) := by
  refine ⟨not_convexOn_mnlTwoUncertaintySet, by rw [valueOfHumanExpertise_mnlTwo_eq]; norm_num,
    (Unit ⊕ Unit) ⊕ Fin 2, inferInstance, mnlTwoMatrix, mnlTwoRhs,
    mnlTwoUncertaintySet_eq_polyhedron.symm, ?_⟩
  have hθ_nn : ∀ θ ∈ uncertaintyPolyhedron mnlTwoMatrix mnlTwoRhs, 0 ≤ θ :=
    mnlTwoUncertaintySet_eq_polyhedron ▸ mnlTwo_nonneg
  have hUη : (reducedUncertaintySet {S : Finset (Fin 2) | S.card ≤ 1}
      (uncertaintyPolyhedron mnlTwoMatrix mnlTwoRhs) (mnlRev (fun _ ↦ 1)) (3 / 5)).Nonempty := by
    rw [← mnlTwoUncertaintySet_eq_polyhedron, reducedUncertaintySet_mnlTwo_eq]
    exact Set.singleton_nonempty _
  have hgreat := isGreatest_mnlRev_mcCormickReform (k := 1) (by decide) (fun _ ↦ zero_lt_one)
    (mnlTwoUncertaintySet_eq_polyhedron ▸ isBounded_mnlTwoUncertaintySet) hθ_nn hUη
  rwa [Set.range_const, csSup_singleton, ← mnlTwoUncertaintySet_eq_polyhedron,
    reducedRobustVal_mnlTwo_eq] at hgreat

end Examples

end Papers.arxiv_2608_26051
