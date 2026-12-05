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

public import PaperLib.Optimization.Conic.SecondOrderCone
public import PaperLib.Optimization.Conic.SemidefiniteCone
public import Papers.arxiv_2609_13875.ParameterizedConvex

/-!
# Basic Convex Optimization Benchmark Families and Affine Conic Canonicalizers

This module formalizes three fundamental parameterized convex optimization benchmark problem
families and their exact Clarabel affine-solve-affine conic canonicalizers in Lean with standard
axioms:

1. **Box and equality constrained quadratic program (`boxEqQP*`)**: minimizes
   $\frac{1}{2} \lVert x - x_0 \rVert_2^2 + q^\top x$ over $x \in \mathbb{R}^n$ subject to
   $A x = b$ and $0 \preceq x \preceq \mathbf{1}$, parameterized by
   $(x_0, q, A, b) \in \mathbb{R}^n \times \mathbb{R}^n \times \mathbb{R}^{m \times n} \times
   \mathbb{R}^m$. The feasible set is convex and compact, the objective is strictly convex, a unique
   minimizer exists whenever feasible, and introducing the residual variable $t = x - x_0$ yields an
   exact jointly affine canonicalizer into $\{0\}^n \times \{0\}^m \times \mathbb{R}_+^n \times
   \mathbb{R}_+^n$ with zero objective offset.
2. **Simplex constrained second-order cone program (`simplexSOCP*`)**: minimizes
   $\lVert A x - b \rVert_2^2 + \frac{1}{10} \lVert x \rVert_2^2$ over $x \in \mathbb{R}^n$ subject
   to $\lVert x \rVert_2 \le \rho$, $x \succeq 0$, and $\mathbf{1}^\top x = 1$, parameterized by
   $(A, b, \rho) \in \mathbb{R}^{m \times n} \times \mathbb{R}^m \times \mathbb{R}$. For nonempty
   $n$, feasibility holds if and only if $1 / \sqrt{|n|} \le \rho$, witnessed at the threshold by
   the uniform barycenter $x_j = 1 / |n|$. Whenever feasible, a unique global minimizer exists, and
   introducing $t = A x - b$ yields an exact jointly affine canonicalizer into
   $\{0\}^m \times \{0\}^1 \times \mathbb{R}_+^n \times \mathcal{Q}^{n+1}$ with positive definite
   canonical quadratic matrix $\mathrm{diag}(\frac{1}{5} I_n, 2 I_m)$.
3. **Parametric convex quadratic program (`paramConvexQP*`)**: minimizes
   $x^\top P x + q^\top x$ over $\{x \in \mathbb{R}^n : x \succeq 0,\; \mathbf{1}^\top x \le 1\}$,
   parameterized by $P \in \mathbb{S}^n$ (`Matrix.SymmFrobenius n`, convex when
   $P \in \mathbb{S}_+^n$) and $q \in \mathbb{R}^n$. The feasible set always contains $0$ and is
   convex and compact, guaranteeing unconditional attainment of global minimizers, while
   $\tilde{P} = 2 P$ and $\tilde{q} = q$ give an exact jointly affine canonicalizer over
   $\mathbb{R}_+^n \times \mathbb{R}_+$ across all $(P, q)$ with positive semidefinite $\tilde{P}$
   whenever $P \in \mathbb{S}_+^n$.

## Main declarations

- **Box and equality constrained QP**: `Optimization.boxEqQPObj`,
  `Optimization.boxEqQPFeasibleSet`, `Optimization.strictConvexOn_boxEqQPObj`,
  `Optimization.convexOn_boxEqQPObj`, `Optimization.convex_boxEqQPFeasibleSet`,
  `Optimization.isCompact_boxEqQPFeasibleSet`, `Optimization.existsUnique_isMinOn_boxEqQP`,
  `Optimization.boxEqQPCone`, `Optimization.boxEqQPCanonicalizer`,
  `Optimization.posSemidef_boxEqQPCanonicalizer_P`,
  `Optimization.isExactFamily_boxEqQPCanonicalizer`,
  `Optimization.boxEqQPCanonicalizer_homog_extract_isMinOn`,
  `Optimization.isOptimal_boxEqQPCanonicalizer_fin2_unitFirst`.
- **Simplex constrained SOCP**: `Optimization.simplexSOCPObj`,
  `Optimization.simplexSOCPFeasibleSet`, `Optimization.simplexSOCPUniformPoint`,
  `Optimization.strictConvexOn_simplexSOCPObj`, `Optimization.convex_simplexSOCPFeasibleSet`,
  `Optimization.isCompact_simplexSOCPFeasibleSet`,
  `Optimization.simplexSOCPFeasibleSet_nonempty_iff`,
  `Optimization.existsUnique_isMinOn_simplexSOCP`, `Optimization.simplexSOCPCone`,
  `Optimization.simplexSOCPCanonicalizer`, `Optimization.posDef_simplexSOCPCanonicalizer_P`,
  `Optimization.posSemidef_simplexSOCPCanonicalizer_P`,
  `Optimization.isExactFamily_simplexSOCPCanonicalizer`,
  `Optimization.simplexSOCPCanonicalizer_homog_extract_isMinOn`,
  `Optimization.isOptimal_simplexSOCPCanonicalizer_fin2_midpoint`.
- **Parametric convex QP**: `Optimization.paramConvexQPObj`,
  `Optimization.paramConvexQPFeasibleSet`, `Optimization.zero_mem_paramConvexQPFeasibleSet`,
  `Optimization.convex_paramConvexQPFeasibleSet`, `Optimization.isCompact_paramConvexQPFeasibleSet`,
  `Optimization.convexOn_paramConvexQPObj`, `Optimization.exists_isMinOn_paramConvexQP`,
  `Optimization.paramConvexQPCone`, `Optimization.paramConvexQPCanonicalizer`,
  `Optimization.posSemidef_paramConvexQPCanonicalizer_P`,
  `Optimization.isExactFamily_paramConvexQPCanonicalizer`,
  `Optimization.paramConvexQPCanonicalizer_homog_extract_isMinOn`,
  `Optimization.isOptimal_paramConvexQPCanonicalizer_fin2_midpoint`.

## Source correspondence

Formalizes the second, third, and fourth basic benchmark problem families of Hao Zhu and Joschka
Boedecker, *Generation of Custom Solvers in Rust for Convex Optimization*,
`article.tex` (`arXiv:2609.13875v1`):

- `\label{sec:bench_prob}` (§5.1, *Box and equality constrained QP*, lines 271–281), together with
  `\label{prob:param_cp}` (§1) and `\label{prob:cone_qp}` (§2.1–2.2): `Optimization.boxEqQPObj`,
  `Optimization.boxEqQPFeasibleSet`, `Optimization.existsUnique_isMinOn_boxEqQP`,
  `Optimization.boxEqQPCanonicalizer`, and `Optimization.isExactFamily_boxEqQPCanonicalizer`.
- `\label{sec:bench_prob}` (§5.1, *Simplex constrained SOCP*, lines 282–292), together with
  `\label{prob:param_cp}` (§1) and `\label{prob:cone_qp}` (§2.1–2.2):
  `Optimization.simplexSOCPObj`, `Optimization.simplexSOCPFeasibleSet`,
  `Optimization.simplexSOCPFeasibleSet_nonempty_iff`,
  `Optimization.existsUnique_isMinOn_simplexSOCP`, `Optimization.simplexSOCPCanonicalizer`, and
  `Optimization.isExactFamily_simplexSOCPCanonicalizer`.
- `\label{sec:bench_prob}` (§5.1, *Parametric convex QP*, lines 293–303), together with
  `\label{prob:param_cp}` (§1) and `\label{prob:cone_qp}` (§2.1–2.2):
  `Optimization.paramConvexQPObj`, `Optimization.paramConvexQPFeasibleSet`,
  `Optimization.convexOn_paramConvexQPObj`, `Optimization.exists_isMinOn_paramConvexQP`,
  `Optimization.paramConvexQPCanonicalizer`, and
  `Optimization.isExactFamily_paramConvexQPCanonicalizer`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2609_13875

namespace Optimization

private lemma prodLp_ext {α β : Type*} {x y : WithLp 2 (α × β)}
    (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y :=
  (WithLp.equiv 2 (α × β)).injective (Prod.ext h₁ h₂)

private lemma euclidean_norm_sq {k : Type*} [Fintype k] (v : EuclideanSpace ℝ k) :
    ‖v‖ ^ 2 = ∑ j : k, (v j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma inner_euclidean_eq_dotProduct {k : Type*} [Fintype k]
    (u v : EuclideanSpace ℝ k) : inner ℝ u v = dotProduct u.ofLp v.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma norm_combo_sq_gap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) {a b : ℝ} (hab : a + b = 1) :
    a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - ‖a • u + b • v‖ ^ 2 = a * b * ‖u - v‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left,
    real_inner_smul_right]
  calc
    a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - (a ^ 2 * ‖u‖ ^ 2 + 2 * (a * (b * inner ℝ u v)) + b ^ 2 * ‖v‖ ^ 2)
      = a * (a + b) * ‖u‖ ^ 2 + b * (a + b) * ‖v‖ ^ 2 -
          (a ^ 2 * ‖u‖ ^ 2 + 2 * (a * (b * inner ℝ u v)) + b ^ 2 * ‖v‖ ^ 2) := by
            rw [hab]; ring
    _ = a * b * (‖u‖ ^ 2 - 2 * inner ℝ u v + ‖v‖ ^ 2) := by ring

private lemma existsUnique_isMinOn_of_isCompact_of_strictConvexOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {f : E → ℝ}
    (hconv : Convex ℝ s) (hcomp : IsCompact s) (hne : s.Nonempty)
    (hcont : Continuous f) (hstrict : StrictConvexOn ℝ Set.univ f) :
    ∃! x, x ∈ s ∧ IsMinOn f s x := by
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  refine ⟨x₀, ⟨hx₀_mem, hx₀_min⟩, fun y ⟨hy_mem, hy_min⟩ ↦ ?_⟩
  by_contra hne_y
  let mid : E := (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • x₀
  have hmid_mem : mid ∈ s := hconv hy_mem hx₀_mem (by norm_num) (by norm_num) (by norm_num)
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hsum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hlt := hstrict.2 trivial trivial hne_y hhalf hhalf hsum
  have hle₁ : f y ≤ f mid := hy_min hmid_mem
  have hle₂ : f x₀ ≤ f mid := hx₀_min hmid_mem
  simp only [smul_eq_mul] at hlt; linarith

private noncomputable def mulVecCLM {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (A *ᵥ x.ofLp)
      map_add' := fun x y ↦ by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun r x ↦ by ext i; simp [Matrix.mulVec_smul] }

/-! ### 1. Benchmark 2 — Box and equality constrained QP -/

section BoxEqQP

section Objective
variable {n : Type*} [Fintype n]

/-- Objective `(1/2) ‖x - x₀‖₂² + ⟨q, x⟩` of the box and equality constrained QP. -/
noncomputable def boxEqQPObj (x₀ q x : EuclideanSpace ℝ n) : ℝ :=
  (1 / 2 : ℝ) * ‖x - x₀‖ ^ 2 + inner ℝ q x

/-- Definitional formula for `Optimization.boxEqQPObj`. -/
lemma boxEqQPObj_def (x₀ q x : EuclideanSpace ℝ n) :
    boxEqQPObj x₀ q x = (1 / 2 : ℝ) * ‖x - x₀‖ ^ 2 + inner ℝ q x := rfl

/-- Evaluating `boxEqQPObj x₀ q` at `x₀` yields `⟨q, x₀⟩`. -/
@[simp] lemma boxEqQPObj_self (x₀ q : EuclideanSpace ℝ n) :
    boxEqQPObj x₀ q x₀ = inner ℝ q x₀ := by simp [boxEqQPObj_def]

/-- Continuity of `boxEqQPObj x₀ q` on `EuclideanSpace ℝ n`. -/
@[fun_prop] theorem continuous_boxEqQPObj (x₀ q : EuclideanSpace ℝ n) :
    Continuous (boxEqQPObj x₀ q) := by
  unfold boxEqQPObj
  exact (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)).add
    (continuous_const.inner continuous_id)

/-- Strict convexity of `boxEqQPObj x₀ q` on `EuclideanSpace ℝ n`. -/
theorem strictConvexOn_boxEqQPObj (x₀ q : EuclideanSpace ℝ n) :
    StrictConvexOn ℝ Set.univ (boxEqQPObj x₀ q) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hshift : a • x + b • y - x₀ = a • (x - x₀) + b • (y - x₀) := by
    calc
      a • x + b • y - x₀ = a • x + b • y - (a + b) • x₀ := by rw [hab, one_smul]
      _ = a • (x - x₀) + b • (y - x₀) := by module
  have hgap := norm_combo_sq_gap (x - x₀) (y - x₀) hab
  rw [← hshift, sub_sub_sub_cancel_right] at hgap
  have hlin : inner ℝ q (a • x + b • y) = a * inner ℝ q x + b * inner ℝ q y := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hpos : 0 < a * b * ‖x - y‖ ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)))
  simp only [boxEqQPObj_def, smul_eq_mul]; rw [hlin]; linarith

/-- Convexity of `boxEqQPObj x₀ q` on `EuclideanSpace ℝ n`. -/
theorem convexOn_boxEqQPObj (x₀ q : EuclideanSpace ℝ n) :
    ConvexOn ℝ Set.univ (boxEqQPObj x₀ q) := (strictConvexOn_boxEqQPObj x₀ q).convexOn

end Objective

section FeasibleAndAttainment
variable {m n : Type*} [Fintype n]

/-- Feasible set `{x ∈ ℝⁿ | A x = b ∧ ∀ j, 0 ≤ xⱼ ≤ 1}` of the box and equality constrained QP. -/
def boxEqQPFeasibleSet (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) : Set (EuclideanSpace ℝ n) :=
  {x | WithLp.toLp 2 (A *ᵥ x.ofLp) = b ∧ ∀ j : n, 0 ≤ x j ∧ x j ≤ 1}

/-- Definitional set equality for `Optimization.boxEqQPFeasibleSet`. -/
lemma boxEqQPFeasibleSet_def (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    boxEqQPFeasibleSet A b =
      {x | WithLp.toLp 2 (A *ᵥ x.ofLp) = b ∧ ∀ j : n, 0 ≤ x j ∧ x j ≤ 1} := rfl

/-- Membership characterization for `Optimization.boxEqQPFeasibleSet`. -/
@[simp, grind =] lemma mem_boxEqQPFeasibleSet_iff {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {x : EuclideanSpace ℝ n} :
    x ∈ boxEqQPFeasibleSet A b ↔
      WithLp.toLp 2 (A *ᵥ x.ofLp) = b ∧ ∀ j : n, 0 ≤ x j ∧ x j ≤ 1 := .rfl

/-- Every feasible point of `boxEqQPFeasibleSet A b` satisfies `‖x‖ ≤ √(card n)`. -/
theorem norm_le_sqrt_card_of_mem_boxEqQPFeasibleSet {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {x : EuclideanSpace ℝ n} (hx : x ∈ boxEqQPFeasibleSet A b) :
    ‖x‖ ≤ Real.sqrt (Fintype.card n : ℝ) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [euclidean_norm_sq]
  calc
    ∑ j : n, (x j) ^ 2 ≤ ∑ _ : n, (1 : ℝ) :=
      Finset.sum_le_sum fun j _ ↦ by obtain ⟨h0, h1⟩ := hx.2 j; nlinarith
    _ = (Fintype.card n : ℝ) := by simp

/-- Convexity of `boxEqQPFeasibleSet A b`. -/
theorem convex_boxEqQPFeasibleSet (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    Convex ℝ (boxEqQPFeasibleSet A b) := by
  rintro x ⟨hxA, hxB⟩ y ⟨hyA, hyB⟩ a c ha hc hac
  refine ⟨?_, fun j ↦ ?_⟩
  · ext i
    have hxAi := congrArg (fun v : EuclideanSpace ℝ m ↦ v i) hxA
    have hyAi := congrArg (fun v : EuclideanSpace ℝ m ↦ v i) hyA
    change (A *ᵥ (a • x.ofLp + c • y.ofLp)) i = b i
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    change a * (WithLp.toLp 2 (A *ᵥ x.ofLp)) i + c * (WithLp.toLp 2 (A *ᵥ y.ofLp)) i = b i
    rw [hxAi, hyAi, ← add_mul, hac, one_mul]
  · obtain ⟨hx0, hx1⟩ := hxB j; obtain ⟨hy0, hy1⟩ := hyB j
    change 0 ≤ a * x j + c * y j ∧ a * x j + c * y j ≤ 1
    exact ⟨by nlinarith, by nlinarith⟩

/-- Closedness of `boxEqQPFeasibleSet A b`. -/
theorem isClosed_boxEqQPFeasibleSet (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    IsClosed (boxEqQPFeasibleSet A b) := by
  have heq : boxEqQPFeasibleSet A b =
      (⋂ i : m, {x | (∑ j : n, A i j * x j) = b i}) ∩
        ⋂ j : n, ({x | 0 ≤ x j} ∩ {x | x j ≤ 1}) := by
    ext x
    simp only [mem_boxEqQPFeasibleSet_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    refine and_congr_left' ⟨fun h i ↦ ?_, fun h ↦ by ext i; exact h i⟩
    simpa [Matrix.mulVec, dotProduct] using congrArg (fun v : EuclideanSpace ℝ m ↦ v i) h
  rw [heq]
  exact (isClosed_iInter fun _ ↦ isClosed_eq (by fun_prop) continuous_const).inter
    (isClosed_iInter fun j ↦
      (isClosed_le continuous_const (PiLp.continuous_apply 2 _ j)).inter
        (isClosed_le (PiLp.continuous_apply 2 _ j) continuous_const))

/-- Compactness of `boxEqQPFeasibleSet A b`. -/
theorem isCompact_boxEqQPFeasibleSet (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    IsCompact (boxEqQPFeasibleSet A b) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_boxEqQPFeasibleSet A b) ?_
  rw [Metric.isBounded_iff_subset_closedBall 0]
  exact ⟨Real.sqrt (Fintype.card n : ℝ), fun _ hx ↦ by
    simpa using norm_le_sqrt_card_of_mem_boxEqQPFeasibleSet hx⟩

/-- Whenever `boxEqQPFeasibleSet A b` is nonempty, the box and equality constrained QP admits a
unique global minimizer for every `x₀, q ∈ ℝⁿ`. -/
theorem existsUnique_isMinOn_boxEqQP (x₀ q : EuclideanSpace ℝ n) {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m} (hne : (boxEqQPFeasibleSet A b).Nonempty) :
    ∃! x, x ∈ boxEqQPFeasibleSet A b ∧ IsMinOn (boxEqQPObj x₀ q) (boxEqQPFeasibleSet A b) x :=
  existsUnique_isMinOn_of_isCompact_of_strictConvexOn (convex_boxEqQPFeasibleSet A b)
    (isCompact_boxEqQPFeasibleSet A b) hne (continuous_boxEqQPObj x₀ q)
    (strictConvexOn_boxEqQPObj x₀ q)

end FeasibleAndAttainment

section Canonicalizer

/-- Product proper cone `{0}ⁿ × {0}ᵐ × ℝ₊ⁿ × ℝ₊ⁿ` for canonicalizing `x - t = x₀`, `A x = b`,
`x ≥ 0`, and `1 - x ≥ 0`. -/
noncomputable def boxEqQPCone (m n : Type*) [Fintype m] [Fintype n] :
    ProperCone ℝ (WithLp 2 (EuclideanSpace ℝ n ×
      WithLp 2 (EuclideanSpace ℝ m × WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ n)))) :=
  (⊥ : ProperCone ℝ (EuclideanSpace ℝ n)).prodLp
    ((⊥ : ProperCone ℝ (EuclideanSpace ℝ m)).prodLp
      ((ProperCone.nonnegOrthant n).prodLp (ProperCone.nonnegOrthant n)))

/-- Coordinatewise characterization of membership in `Optimization.boxEqQPCone`. -/
@[simp, grind =] lemma mem_boxEqQPCone_iff {m n : Type*} [Fintype m] [Fintype n]
    {z : WithLp 2 (EuclideanSpace ℝ n ×
      WithLp 2 (EuclideanSpace ℝ m × WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ n)))} :
    z ∈ boxEqQPCone m n ↔
      z.fst = 0 ∧ z.snd.fst = 0 ∧
        (∀ j : n, 0 ≤ z.snd.snd.fst j) ∧ (∀ j : n, 0 ≤ z.snd.snd.snd j) := by
  simp [boxEqQPCone]

/-- Jointly affine Clarabel canonicalizer for the box and equality constrained QP over parameters
`ω = (x₀, q, A, b)` and canonical variable `(x, t) ∈ ℝⁿ ⊕ ℝⁿ` with residual `t = x - x₀`,
`P = fromBlocks 0 0 0 1`, `q̃ = [q; 0]`, and cone `boxEqQPCone m n`. -/
noncomputable def boxEqQPCanonicalizer (m n : Type*) [Fintype m] [Fintype n] :
    AffineCanonicalizer
      (EuclideanSpace ℝ n × EuclideanSpace ℝ n × Matrix m n ℝ × EuclideanSpace ℝ m)
      (EuclideanSpace ℝ n) (n ⊕ n)
      (WithLp 2 (EuclideanSpace ℝ n ×
        WithLp 2 (EuclideanSpace ℝ m × WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ n)))) where
  paramMap := QuadraticConeProgram.mkAffineMap
    (AffineMap.const ℝ _
      (let _ := Classical.decEq n; Matrix.fromBlocks (0 : Matrix n n ℝ) 0 0 1))
    (LinearMap.toAffineMap
      { toFun := fun ω ↦ WithLp.toLp 2 (Sum.elim ω.2.1.ofLp 0)
        map_add' := fun _ _ ↦ by ext (j | j) <;> simp
        map_smul' := fun _ _ ↦ by ext (j | j) <;> simp })
    { toFun := fun ω ↦ LinearMap.toContinuousLinearMap
        { toFun := fun xt ↦ WithLp.toLp 2
            (WithLp.toLp 2 (fun j ↦ xt (Sum.inl j) - xt (Sum.inr j)),
              WithLp.toLp 2 (WithLp.toLp 2 (ω.2.2.1 *ᵥ fun j ↦ xt (Sum.inl j)),
                WithLp.toLp 2 (WithLp.toLp 2 (fun j ↦ -xt (Sum.inl j)),
                  WithLp.toLp 2 (fun j ↦ xt (Sum.inl j)))))
          map_add' := fun u v ↦ by
            refine prodLp_ext (by ext j; simp; ring) (prodLp_ext ?_ (prodLp_ext
              (by ext j; simp; ring) (by ext j; simp)))
            ext i; simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
          map_smul' := fun r u ↦ by
            refine prodLp_ext (by ext j; simp; ring) (prodLp_ext ?_ (prodLp_ext
              (by ext j; simp) (by ext j; simp)))
            ext i; simp [Matrix.mulVec, dotProduct, mul_left_comm, Finset.mul_sum] }
      linear :=
        { toFun := fun ω ↦ LinearMap.toContinuousLinearMap
            { toFun := fun xt ↦ WithLp.toLp 2
                (0, WithLp.toLp 2 (WithLp.toLp 2 (ω.2.2.1 *ᵥ fun j ↦ xt (Sum.inl j)),
                  WithLp.toLp 2 (0, 0)))
              map_add' := fun u v ↦ by
                refine prodLp_ext (by simp) (prodLp_ext ?_ (prodLp_ext (by simp) (by simp)))
                ext i; simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
              map_smul' := fun r u ↦ by
                refine prodLp_ext (by simp) (prodLp_ext ?_ (prodLp_ext (by simp) (by simp)))
                ext i; simp [Matrix.mulVec, dotProduct, mul_left_comm, Finset.mul_sum] }
          map_add' := fun _ _ ↦ by
            ext xt : 1
            refine prodLp_ext (by simp) (prodLp_ext ?_ (prodLp_ext (by simp) (by simp)))
            ext i; simp [Matrix.add_mulVec]
          map_smul' := fun _ _ ↦ by
            ext xt : 1
            refine prodLp_ext (by simp) (prodLp_ext ?_ (prodLp_ext (by simp) (by simp)))
            ext i; simp [Matrix.smul_mulVec] }
      map_vadd' := fun _ _ ↦ by
        ext xt : 1
        refine prodLp_ext (by ext j; simp) (prodLp_ext ?_ (prodLp_ext
          (by ext j; simp) (by ext j; simp)))
        ext i; simp [Matrix.add_mulVec] }
    { toFun := fun ω ↦ WithLp.toLp 2
        (ω.1, WithLp.toLp 2 (ω.2.2.2, WithLp.toLp 2 (0, WithLp.toLp 2 (fun _ ↦ 1))))
      linear :=
        { toFun := fun ω ↦ WithLp.toLp 2 (ω.1, WithLp.toLp 2 (ω.2.2.2, WithLp.toLp 2 (0, 0)))
          map_add' := fun _ _ ↦ by
            exact prodLp_ext rfl (prodLp_ext rfl (prodLp_ext (by simp) (by simp)))
          map_smul' := fun _ _ ↦ by
            exact prodLp_ext rfl (prodLp_ext rfl (prodLp_ext (by simp) (by simp))) }
      map_vadd' := fun _ _ ↦ by
        exact prodLp_ext (by ext j; simp) (prodLp_ext (by ext i; simp)
          (prodLp_ext (by simp) (by ext j; simp))) }
  extract := LinearMap.toAffineMap
    { toFun := fun xt ↦ WithLp.toLp 2 (fun j ↦ xt (Sum.inl j))
      map_add' := fun _ _ ↦ by ext j; simp
      map_smul' := fun _ _ ↦ by ext j; simp }
  lift ω x := WithLp.toLp 2 (Sum.elim x.ofLp (x - ω.1).ofLp)

section CanonicalizerAPI
variable {m n : Type*} [Fintype m] [Fintype n]

/-- Coordinate formula for `(boxEqQPCanonicalizer m n).extract`. -/
@[simp, grind =] lemma boxEqQPCanonicalizer_extract_apply
    (xt : EuclideanSpace ℝ (n ⊕ n)) (j : n) :
    (boxEqQPCanonicalizer m n).extract xt j = xt (Sum.inl j) := rfl

/-- Left-block coordinate formula for `(boxEqQPCanonicalizer m n).lift`. -/
@[simp, grind =] lemma boxEqQPCanonicalizer_lift_inl
    (ω : EuclideanSpace ℝ n × EuclideanSpace ℝ n × Matrix m n ℝ × EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) (j : n) :
    (boxEqQPCanonicalizer m n).lift ω x (Sum.inl j) = x j := rfl

/-- Right-block residual coordinate formula for `(boxEqQPCanonicalizer m n).lift`. -/
@[simp, grind =] lemma boxEqQPCanonicalizer_lift_inr
    (ω : EuclideanSpace ℝ n × EuclideanSpace ℝ n × Matrix m n ℝ × EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) (j : n) :
    (boxEqQPCanonicalizer m n).lift ω x (Sum.inr j) = x j - ω.1 j := rfl

/-- Block-matrix formula for the canonical quadratic matrix `P` of `boxEqQPCanonicalizer`. -/
lemma boxEqQPCanonicalizer_P [DecidableEq n]
    (ω : EuclideanSpace ℝ n × EuclideanSpace ℝ n × Matrix m n ℝ × EuclideanSpace ℝ m) :
    ((boxEqQPCanonicalizer m n).paramMap ω).P =
      Matrix.fromBlocks (0 : Matrix n n ℝ) 0 0 1 := by
  dsimp [boxEqQPCanonicalizer]; convert rfl

/-- Linear cost formula `q̃ = [q; 0]` for `boxEqQPCanonicalizer`. -/
@[simp, grind =] lemma boxEqQPCanonicalizer_q
    (ω : EuclideanSpace ℝ n × EuclideanSpace ℝ n × Matrix m n ℝ × EuclideanSpace ℝ m) :
    ((boxEqQPCanonicalizer m n).paramMap ω).q = WithLp.toLp 2 (Sum.elim ω.2.1.ofLp 0) := rfl

/-- Positive semidefiniteness of the canonical quadratic matrix `P = fromBlocks 0 0 0 1` of
`boxEqQPCanonicalizer` at every parameter tuple `ω`. -/
theorem posSemidef_boxEqQPCanonicalizer_P
    (ω : EuclideanSpace ℝ n × EuclideanSpace ℝ n × Matrix m n ℝ × EuclideanSpace ℝ m) :
    ((boxEqQPCanonicalizer m n).paramMap ω).P.PosSemidef := by
  classical
  rw [boxEqQPCanonicalizer_P]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun u ↦ ?_
  · simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.fromBlocks_transpose]
  · simp only [star_trivial, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.one_mulVec,
      add_zero, zero_add, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, mul_zero, Finset.sum_const_zero, Function.comp_apply]
    exact Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (u (Sum.inr j))

private lemma evalObj_boxEqQPCanonicalizer
    (ω : EuclideanSpace ℝ n × EuclideanSpace ℝ n × Matrix m n ℝ × EuclideanSpace ℝ m)
    (xt : EuclideanSpace ℝ (n ⊕ n)) :
    ((boxEqQPCanonicalizer m n).paramMap ω).evalObj xt =
      (1 / 2 : ℝ) * (∑ j : n, (xt (Sum.inr j)) ^ 2) +
        inner ℝ ω.2.1 ((boxEqQPCanonicalizer m n).extract xt) := by
  classical
  rw [QuadraticConeProgram.evalObj_eq_dotProduct, inner_euclidean_eq_dotProduct,
    boxEqQPCanonicalizer_P, boxEqQPCanonicalizer_q]
  simp only [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.one_mulVec, add_zero, zero_add,
    dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
    zero_mul, Finset.sum_const_zero, Function.comp_apply, sq]
  rfl

/-- `Optimization.boxEqQPCanonicalizer` is an exact affine canonicalizer across the entire parameter
space `(x₀, q, A, b)` for the box and equality constrained QP. -/
theorem isExactFamily_boxEqQPCanonicalizer :
    (boxEqQPCanonicalizer m n).IsExactFamily (boxEqQPCone m n)
      (fun ω ↦ boxEqQPFeasibleSet ω.2.2.1 ω.2.2.2)
      (fun ω x ↦ boxEqQPObj ω.1 ω.2.1 x) := by
  intro ω
  rw [AffineCanonicalizer.isExactAt_iff, ConeQPReduction.isExact_iff]
  refine ⟨fun xt hxt ↦ ?_, fun x hx ↦ ?_⟩
  · rw [AffineCanonicalizer.toReduction_program, QuadraticConeProgram.mem_feasibleSet_iff,
      mem_boxEqQPCone_iff] at hxt
    obtain ⟨hres, heq, hlo, hhi⟩ := hxt
    have hres_j : ∀ j : n, xt (Sum.inr j) = xt (Sum.inl j) - ω.1 j := fun j ↦ by
      have hj := congrArg (fun v : EuclideanSpace ℝ n ↦ v j) hres
      dsimp [boxEqQPCanonicalizer] at hj; linarith
    refine ⟨?_, ?_⟩
    · dsimp only
      rw [AffineCanonicalizer.toReduction_extract, mem_boxEqQPFeasibleSet_iff]
      refine ⟨?_, fun j ↦ ?_⟩
      · ext i
        have hi := congrArg (fun v : EuclideanSpace ℝ m ↦ v i) heq
        dsimp [boxEqQPCanonicalizer] at hi ⊢; linarith
      · have hj0 := hlo j; have hj1 := hhi j
        dsimp [boxEqQPCanonicalizer] at hj0 hj1 ⊢; exact ⟨by linarith, by linarith⟩
    · dsimp only
      rw [AffineCanonicalizer.toReduction_extract, AffineCanonicalizer.toReduction_program,
        evalObj_boxEqQPCanonicalizer, boxEqQPObj_def, euclidean_norm_sq]
      refine le_of_eq ?_; congr 2
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hres_j j]; rfl
  · dsimp only at hx; rw [mem_boxEqQPFeasibleSet_iff] at hx
    obtain ⟨hxA, hxB⟩ := hx
    refine ⟨?_, by ext j; rfl, ?_⟩
    · rw [AffineCanonicalizer.toReduction_program, AffineCanonicalizer.toReduction_lift,
        QuadraticConeProgram.mem_feasibleSet_iff, mem_boxEqQPCone_iff]
      refine ⟨by ext j; dsimp [boxEqQPCanonicalizer]; ring, ?_, fun j ↦ ?_, fun j ↦ ?_⟩
      · ext i
        have hi := congrArg (fun v : EuclideanSpace ℝ m ↦ v i) hxA
        dsimp [boxEqQPCanonicalizer] at hi ⊢; linarith
      · dsimp [boxEqQPCanonicalizer]; linarith [(hxB j).1]
      · dsimp [boxEqQPCanonicalizer]; linarith [(hxB j).2]
    · dsimp only
      have hex : (boxEqQPCanonicalizer m n).extract ((boxEqQPCanonicalizer m n).lift ω x) = x := by
        ext j; rfl
      rw [AffineCanonicalizer.toReduction_program, AffineCanonicalizer.toReduction_lift,
        evalObj_boxEqQPCanonicalizer, hex, boxEqQPObj_def, euclidean_norm_sq]
      rfl

/-- Extended-real optimal value equality between the original box-and-equality QP and
`boxEqQPCanonicalizer`. -/
theorem boxEqQP_optVal_eq_canonical (x₀ q : EuclideanSpace ℝ n)
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    sInf ((fun x ↦ (boxEqQPObj x₀ q x : EReal)) '' boxEqQPFeasibleSet A b) =
      ((boxEqQPCanonicalizer m n).paramMap (x₀, q, A, b)).optVal (boxEqQPCone m n) :=
  isExactFamily_boxEqQPCanonicalizer.optVal_eq (x₀, q, A, b)

/-- Homogeneous affine-solve-affine recovery `x⋆ = G [x̃⋆; 1]` maps every canonical optimum of
`boxEqQPCanonicalizer` to the unique global minimizer of the box-and-equality QP. -/
theorem boxEqQPCanonicalizer_homog_extract_isMinOn
    {ω : EuclideanSpace ℝ n × EuclideanSpace ℝ n × Matrix m n ℝ × EuclideanSpace ℝ m}
    {xt : EuclideanSpace ℝ (n ⊕ n)}
    (hopt : ((boxEqQPCanonicalizer m n).paramMap ω).IsOptimal (boxEqQPCone m n) xt) :
    WithLp.toLp 2
      ((affineMapEquivHomogMatrix (n ⊕ n) n (boxEqQPCanonicalizer m n).extract) *ᵥ
        (homogAugment xt).ofLp) ∈ boxEqQPFeasibleSet ω.2.2.1 ω.2.2.2 ∧
      IsMinOn (boxEqQPObj ω.1 ω.2.1) (boxEqQPFeasibleSet ω.2.2.1 ω.2.2.2)
        (WithLp.toLp 2
          ((affineMapEquivHomogMatrix (n ⊕ n) n (boxEqQPCanonicalizer m n).extract) *ᵥ
            (homogAugment xt).ofLp)) := by
  rw [mulVec_homogAugment_affineMapEquivHomogMatrix]
  obtain ⟨hmem, hmin, _⟩ := isExactFamily_boxEqQPCanonicalizer.extract_mem_and_isMinOn hopt
  exact ⟨hmem, hmin⟩

end CanonicalizerAPI

end Canonicalizer

section Fin2Witness

/-- Concrete `1 × 2` row-sum equality matrix `A = [1, 1]` for the `Fin 2` box-and-equality QP
witness. -/
def boxEqQPFin2Matrix : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1]]

/-- Concrete right-hand side `b = [1]` for the `Fin 2` box-and-equality QP witness. -/
noncomputable def boxEqQPFin2RHS : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]

/-- Concrete target vector `x₀ = [1, 0]` for the `Fin 2` box-and-equality QP witness. -/
noncomputable def boxEqQPFin2Target : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]

/-- Concrete linear cost `q = [0, 1]` for the `Fin 2` box-and-equality QP witness. -/
noncomputable def boxEqQPFin2Linear : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 1]

/-- Feasibility of `boxEqQPFin2Target = [1, 0]` for `(boxEqQPFin2Matrix, boxEqQPFin2RHS)`. -/
theorem mem_boxEqQPFeasibleSet_fin2_unitFirst :
    boxEqQPFin2Target ∈ boxEqQPFeasibleSet boxEqQPFin2Matrix boxEqQPFin2RHS := by
  rw [mem_boxEqQPFeasibleSet_iff]
  refine ⟨by ext i; fin_cases i; simp [boxEqQPFin2Matrix, boxEqQPFin2RHS, boxEqQPFin2Target,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two], fun j ↦ ?_⟩
  fin_cases j <;> simp [boxEqQPFin2Target]

/-- Global optimality of `boxEqQPFin2Target = [1, 0]` for the `Fin 2` box-and-equality QP
witness. -/
theorem isMinOn_boxEqQP_fin2_unitFirst :
    IsMinOn (boxEqQPObj boxEqQPFin2Target boxEqQPFin2Linear)
      (boxEqQPFeasibleSet boxEqQPFin2Matrix boxEqQPFin2RHS) boxEqQPFin2Target := by
  intro y hy
  have hy1 : 0 ≤ y 1 := ((mem_boxEqQPFeasibleSet_iff.mp hy).2 1).1
  change boxEqQPObj boxEqQPFin2Target boxEqQPFin2Linear boxEqQPFin2Target ≤
    boxEqQPObj boxEqQPFin2Target boxEqQPFin2Linear y
  rw [boxEqQPObj_self, boxEqQPObj_def, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [boxEqQPFin2Target, boxEqQPFin2Linear, Matrix.cons_val_zero, Matrix.cons_val_one,
    RCLike.inner_apply, conj_trivial]
  have hsq : 0 ≤ (1 / 2 : ℝ) * ‖y - !₂[(1 : ℝ), 0]‖ ^ 2 := by positivity
  linarith

/-- Certified canonical optimum on `Fin 2 ⊕ Fin 2` for `boxEqQPCanonicalizer` at the `Fin 2`
witness tuple. -/
theorem isOptimal_boxEqQPCanonicalizer_fin2_unitFirst :
    ((boxEqQPCanonicalizer (Fin 1) (Fin 2)).paramMap
      (boxEqQPFin2Target, boxEqQPFin2Linear, boxEqQPFin2Matrix, boxEqQPFin2RHS)).IsOptimal
      (boxEqQPCone (Fin 1) (Fin 2))
      ((boxEqQPCanonicalizer (Fin 1) (Fin 2)).lift
        (boxEqQPFin2Target, boxEqQPFin2Linear, boxEqQPFin2Matrix, boxEqQPFin2RHS)
        boxEqQPFin2Target) :=
  isExactFamily_boxEqQPCanonicalizer.isOptimal_lift_of_isMinOn
    mem_boxEqQPFeasibleSet_fin2_unitFirst isMinOn_boxEqQP_fin2_unitFirst

end Fin2Witness

end BoxEqQP

/-! ### 2. Benchmark 3 — Simplex constrained SOCP -/

section SimplexSOCP

section Objective
variable {m n : Type*} [Fintype m] [Fintype n]

/-- Objective `‖A x - b‖₂² + (1/10) ‖x‖₂²` of the simplex constrained SOCP. -/
noncomputable def simplexSOCPObj (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) : ℝ :=
  ‖WithLp.toLp 2 (A *ᵥ x.ofLp) - b‖ ^ 2 + (1 / 10 : ℝ) * ‖x‖ ^ 2

/-- Definitional formula for `Optimization.simplexSOCPObj`. -/
lemma simplexSOCPObj_def (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    simplexSOCPObj A b x =
      ‖WithLp.toLp 2 (A *ᵥ x.ofLp) - b‖ ^ 2 + (1 / 10 : ℝ) * ‖x‖ ^ 2 := rfl

/-- Continuity of `simplexSOCPObj A b` on `EuclideanSpace ℝ n`. -/
@[fun_prop] theorem continuous_simplexSOCPObj (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    Continuous (simplexSOCPObj A b) := by
  have heq : simplexSOCPObj A b = fun x ↦ ‖mulVecCLM A x - b‖ ^ 2 + (1 / 10 : ℝ) * ‖x‖ ^ 2 := rfl
  rw [heq]
  exact (((mulVecCLM A).continuous.sub continuous_const).norm.pow 2).add
    (continuous_const.mul (continuous_norm.pow 2))

/-- Strict convexity of `simplexSOCPObj A b` on `EuclideanSpace ℝ n` for all `A` and `b`. -/
theorem strictConvexOn_simplexSOCPObj (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    StrictConvexOn ℝ Set.univ (simplexSOCPObj A b) := by
  refine ⟨convex_univ, fun x _ y _ hxy a c ha hc hac ↦ ?_⟩
  have hres : WithLp.toLp 2 (A *ᵥ (a • x + c • y).ofLp) - b =
      a • (WithLp.toLp 2 (A *ᵥ x.ofLp) - b) + c • (WithLp.toLp 2 (A *ᵥ y.ofLp) - b) := by
    ext i
    simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, Matrix.mulVec_add, Matrix.mulVec_smul, smul_eq_mul]
    calc
      a * (A *ᵥ x.ofLp) i + c * (A *ᵥ y.ofLp) i - b i
        = a * (A *ᵥ x.ofLp) i + c * (A *ᵥ y.ofLp) i - (a + c) * b i := by rw [hac, one_mul]
      _ = a * ((A *ᵥ x.ofLp) i - b i) + c * ((A *ᵥ y.ofLp) i - b i) := by ring
  have hgap₁ := norm_combo_sq_gap
    (WithLp.toLp 2 (A *ᵥ x.ofLp) - b) (WithLp.toLp 2 (A *ᵥ y.ofLp) - b) hac
  have hgap₂ := norm_combo_sq_gap x y hac
  have hnonneg₁ : 0 ≤ a * c *
      ‖(WithLp.toLp 2 (A *ᵥ x.ofLp) - b) - (WithLp.toLp 2 (A *ᵥ y.ofLp) - b)‖ ^ 2 :=
    mul_nonneg (mul_nonneg ha.le hc.le) (sq_nonneg _)
  have hpos₂ : 0 < a * c * ‖x - y‖ ^ 2 :=
    mul_pos (mul_pos ha hc) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)))
  simp only [simplexSOCPObj_def, smul_eq_mul]; rw [hres]; linarith

/-- Convexity of `simplexSOCPObj A b` on `EuclideanSpace ℝ n`. -/
theorem convexOn_simplexSOCPObj (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    ConvexOn ℝ Set.univ (simplexSOCPObj A b) := (strictConvexOn_simplexSOCPObj A b).convexOn

end Objective

section FeasibleExplicit

/-- Feasible set `{x ∈ ℝⁿ | ‖x‖₂ ≤ ρ ∧ (∀ j, 0 ≤ xⱼ) ∧ ∑ j, xⱼ = 1}` of the simplex constrained
SOCP. -/
def simplexSOCPFeasibleSet (n : Type*) [Fintype n] (ρ : ℝ) : Set (EuclideanSpace ℝ n) :=
  {x | ‖x‖ ≤ ρ ∧ (∀ j : n, 0 ≤ x j) ∧ ∑ j : n, x j = 1}

/-- Definitional set equality for `Optimization.simplexSOCPFeasibleSet`. -/
lemma simplexSOCPFeasibleSet_def (n : Type*) [Fintype n] (ρ : ℝ) :
    simplexSOCPFeasibleSet n ρ = {x | ‖x‖ ≤ ρ ∧ (∀ j : n, 0 ≤ x j) ∧ ∑ j : n, x j = 1} := rfl

/-- Membership characterization for `Optimization.simplexSOCPFeasibleSet`. -/
@[simp, grind =] lemma mem_simplexSOCPFeasibleSet_iff {n : Type*} [Fintype n] {ρ : ℝ}
    {x : EuclideanSpace ℝ n} :
    x ∈ simplexSOCPFeasibleSet n ρ ↔ ‖x‖ ≤ ρ ∧ (∀ j : n, 0 ≤ x j) ∧ ∑ j : n, x j = 1 := .rfl

/-- Convexity of `simplexSOCPFeasibleSet n ρ`. -/
theorem convex_simplexSOCPFeasibleSet (n : Type*) [Fintype n] (ρ : ℝ) :
    Convex ℝ (simplexSOCPFeasibleSet n ρ) := by
  rintro x ⟨hxN, hx0, hx1⟩ y ⟨hyN, hy0, hy1⟩ a c ha hc hac
  refine ⟨?_, fun j ↦ add_nonneg (mul_nonneg ha (hx0 j)) (mul_nonneg hc (hy0 j)), ?_⟩
  · calc
      ‖a • x + c • y‖ ≤ ‖a • x‖ + ‖c • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + c * ‖y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hc]
      _ ≤ a * ρ + c * ρ :=
          add_le_add (mul_le_mul_of_nonneg_left hxN ha) (mul_le_mul_of_nonneg_left hyN hc)
      _ = ρ := by rw [← add_mul, hac, one_mul]
  · change (∑ j : n, (a * x j + c * y j)) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx1, hy1, mul_one, mul_one,
      hac]

/-- Closedness of `simplexSOCPFeasibleSet n ρ`. -/
theorem isClosed_simplexSOCPFeasibleSet (n : Type*) [Fintype n] (ρ : ℝ) :
    IsClosed (simplexSOCPFeasibleSet n ρ) := by
  have heq : simplexSOCPFeasibleSet n ρ =
      ({x | ‖x‖ ≤ ρ} ∩ ⋂ j : n, {x | 0 ≤ x j}) ∩ {x | ∑ j : n, x j = 1} := by
    ext x; simp [simplexSOCPFeasibleSet, and_assoc]
  rw [heq]
  exact ((isClosed_le continuous_norm continuous_const).inter
    (isClosed_iInter fun j ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 _ j))).inter
    (isClosed_eq (by fun_prop) continuous_const)

/-- Compactness of `simplexSOCPFeasibleSet n ρ`. -/
theorem isCompact_simplexSOCPFeasibleSet (n : Type*) [Fintype n] (ρ : ℝ) :
    IsCompact (simplexSOCPFeasibleSet n ρ) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_simplexSOCPFeasibleSet n ρ) ?_
  rw [Metric.isBounded_iff_subset_closedBall 0]
  exact ⟨ρ, fun _ hx ↦ by simpa using hx.1⟩

/-- Uniform simplex barycenter `x_j = 1 / card n` in `EuclideanSpace ℝ n`. -/
noncomputable def simplexSOCPUniformPoint (n : Type*) [Fintype n] : EuclideanSpace ℝ n :=
  WithLp.toLp 2 (fun _ ↦ 1 / (Fintype.card n : ℝ))

/-- Definitional formula for `Optimization.simplexSOCPUniformPoint`. -/
lemma simplexSOCPUniformPoint_def (n : Type*) [Fintype n] :
    simplexSOCPUniformPoint n = WithLp.toLp 2 (fun _ ↦ 1 / (Fintype.card n : ℝ)) := rfl

end FeasibleExplicit

section FeasibleImplicit
variable {n : Type*} [Fintype n]

/-- When `n` is empty, `simplexSOCPFeasibleSet n ρ` is empty. -/
theorem simplexSOCPFeasibleSet_eq_empty_of_isEmpty [IsEmpty n] (ρ : ℝ) :
    simplexSOCPFeasibleSet n ρ = ∅ := by ext x; simp

/-- Coordinate formula for `Optimization.simplexSOCPUniformPoint`. -/
@[simp, grind =] lemma simplexSOCPUniformPoint_apply (j : n) :
    simplexSOCPUniformPoint n j = 1 / (Fintype.card n : ℝ) := rfl

/-- For nonempty `n`, `‖simplexSOCPUniformPoint n‖ = 1 / √(card n)`. -/
theorem norm_simplexSOCPUniformPoint [Nonempty n] :
    ‖simplexSOCPUniformPoint n‖ = 1 / Real.sqrt (Fintype.card n : ℝ) := by
  have hcard_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt_pos : 0 < Real.sqrt (Fintype.card n : ℝ) := Real.sqrt_pos.mpr hcard_pos
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), euclidean_norm_sq, div_pow, one_pow,
    Real.sq_sqrt hcard_pos.le]
  simp only [simplexSOCPUniformPoint_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hcard_pos.ne']

/-- Sharp feasibility criterion for the simplex constrained SOCP: for nonempty `n`,
`(simplexSOCPFeasibleSet n ρ).Nonempty` holds if and only if `1 / √(card n) ≤ ρ`. -/
theorem simplexSOCPFeasibleSet_nonempty_iff [Nonempty n] {ρ : ℝ} :
    (simplexSOCPFeasibleSet n ρ).Nonempty ↔ 1 / Real.sqrt (Fintype.card n : ℝ) ≤ ρ := by
  have hcard_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt_pos : 0 < Real.sqrt (Fintype.card n : ℝ) := Real.sqrt_pos.mpr hcard_pos
  refine ⟨fun ⟨x, hxN, _, hxsum⟩ ↦ ?_, fun hρ ↦ ⟨simplexSOCPUniformPoint n, ?_⟩⟩
  · have hρ_nonneg : 0 ≤ ρ := (norm_nonneg x).trans hxN
    have hdev : 0 ≤ ∑ j : n, (x j - 1 / (Fintype.card n : ℝ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexpand :
        (∑ j : n, (x j - 1 / (Fintype.card n : ℝ)) ^ 2) =
          (∑ j : n, (x j) ^ 2) - 1 / (Fintype.card n : ℝ) := by
      have hterm : ∀ j : n, (x j - 1 / (Fintype.card n : ℝ)) ^ 2 =
          (x j) ^ 2 + (-(2 / (Fintype.card n : ℝ)) * x j +
            (1 / (Fintype.card n : ℝ)) ^ 2) := fun _ ↦ by ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hxsum]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hcard_pos.ne']; ring
    have hsq_low : (1 / Real.sqrt (Fintype.card n : ℝ)) ^ 2 ≤ ρ ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt hcard_pos.le]
      have hnorm_low : 1 / (Fintype.card n : ℝ) ≤ ‖x‖ ^ 2 := by rw [euclidean_norm_sq]; linarith
      exact hnorm_low.trans (pow_le_pow_left₀ (norm_nonneg x) hxN 2)
    exact (sq_le_sq₀ (by positivity) hρ_nonneg).mp hsq_low
  · rw [mem_simplexSOCPFeasibleSet_iff, norm_simplexSOCPUniformPoint]
    refine ⟨hρ, fun _ ↦ div_nonneg zero_le_one hcard_pos.le, ?_⟩
    simp only [simplexSOCPUniformPoint_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hcard_pos.ne']

end FeasibleImplicit

section Attainment
variable {m n : Type*} [Fintype m] [Fintype n]

/-- Whenever `simplexSOCPFeasibleSet n ρ` is nonempty, the simplex constrained SOCP admits a unique
global minimizer for every `A` and `b`. -/
theorem existsUnique_isMinOn_simplexSOCP (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) {ρ : ℝ}
    (hne : (simplexSOCPFeasibleSet n ρ).Nonempty) :
    ∃! x, x ∈ simplexSOCPFeasibleSet n ρ ∧
      IsMinOn (simplexSOCPObj A b) (simplexSOCPFeasibleSet n ρ) x :=
  existsUnique_isMinOn_of_isCompact_of_strictConvexOn (convex_simplexSOCPFeasibleSet n ρ)
    (isCompact_simplexSOCPFeasibleSet n ρ) hne (continuous_simplexSOCPObj A b)
    (strictConvexOn_simplexSOCPObj A b)

/-- Threshold form of unique attainment: for nonempty `n` and `1 / √(card n) ≤ ρ`, the simplex
constrained SOCP admits a unique global minimizer for every `A` and `b`. -/
theorem existsUnique_isMinOn_simplexSOCP_of_threshold [Nonempty n]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) {ρ : ℝ}
    (hρ : 1 / Real.sqrt (Fintype.card n : ℝ) ≤ ρ) :
    ∃! x, x ∈ simplexSOCPFeasibleSet n ρ ∧
      IsMinOn (simplexSOCPObj A b) (simplexSOCPFeasibleSet n ρ) x :=
  existsUnique_isMinOn_simplexSOCP A b (simplexSOCPFeasibleSet_nonempty_iff.mpr hρ)

end Attainment

section Canonicalizer

/-- Product proper cone `{0}ᵐ × {0}¹ × ℝ₊ⁿ × secondOrderCone(ℝⁿ)` for canonicalizing the simplex
constrained SOCP via `A x - t = b`, `∑ xⱼ = 1`, `x ≥ 0`, and `(ρ, x) ∈ secondOrderCone(ℝⁿ)`. -/
noncomputable def simplexSOCPCone (m n : Type*) [Fintype m] [Fintype n] :
    ProperCone ℝ (WithLp 2 (EuclideanSpace ℝ m ×
      WithLp 2 (ℝ × WithLp 2 (EuclideanSpace ℝ n × WithLp 2 (ℝ × EuclideanSpace ℝ n))))) :=
  (⊥ : ProperCone ℝ (EuclideanSpace ℝ m)).prodLp
    ((⊥ : ProperCone ℝ ℝ).prodLp
      ((ProperCone.nonnegOrthant n).prodLp (ProperCone.secondOrderCone (EuclideanSpace ℝ n))))

/-- Coordinatewise characterization of membership in `Optimization.simplexSOCPCone`. -/
@[simp, grind =] lemma mem_simplexSOCPCone_iff {m n : Type*} [Fintype m] [Fintype n]
    {z : WithLp 2 (EuclideanSpace ℝ m ×
      WithLp 2 (ℝ × WithLp 2 (EuclideanSpace ℝ n × WithLp 2 (ℝ × EuclideanSpace ℝ n))))} :
    z ∈ simplexSOCPCone m n ↔
      z.fst = 0 ∧ z.snd.fst = 0 ∧ (∀ j : n, 0 ≤ z.snd.snd.fst j) ∧
        ‖z.snd.snd.snd.snd‖ ≤ z.snd.snd.snd.fst := by
  simp [simplexSOCPCone]

/-- Jointly affine Clarabel canonicalizer for the simplex constrained SOCP over parameters
`ω = (A, b, ρ)` and canonical variable `(x, t) ∈ ℝⁿ ⊕ ℝᵐ` with residual `t = A x - b`,
`P = fromBlocks ((1 / 5 : ℝ) • 1) 0 0 ((2 : ℝ) • 1)`, `q̃ = 0`, and cone `simplexSOCPCone m n`. -/
noncomputable def simplexSOCPCanonicalizer (m n : Type*) [Fintype m] [Fintype n] :
    AffineCanonicalizer
      (Matrix m n ℝ × EuclideanSpace ℝ m × ℝ) (EuclideanSpace ℝ n) (n ⊕ m)
      (WithLp 2 (EuclideanSpace ℝ m ×
        WithLp 2 (ℝ × WithLp 2 (EuclideanSpace ℝ n × WithLp 2 (ℝ × EuclideanSpace ℝ n))))) where
  paramMap := QuadraticConeProgram.mkAffineMap
    (AffineMap.const ℝ _
      (let _ := Classical.decEq n; let _ := Classical.decEq m
        Matrix.fromBlocks ((1 / 5 : ℝ) • (1 : Matrix n n ℝ)) 0 0 ((2 : ℝ) • (1 : Matrix m m ℝ))))
    (AffineMap.const ℝ _ 0)
    { toFun := fun ω ↦ LinearMap.toContinuousLinearMap
        { toFun := fun xt ↦ WithLp.toLp 2
            (WithLp.toLp 2 (fun i ↦ (ω.1 *ᵥ fun j ↦ xt (Sum.inl j)) i - xt (Sum.inr i)),
              WithLp.toLp 2 (∑ j : n, xt (Sum.inl j),
                WithLp.toLp 2 (WithLp.toLp 2 (fun j ↦ -xt (Sum.inl j)),
                  WithLp.toLp 2 (0, WithLp.toLp 2 (fun j ↦ -xt (Sum.inl j))))))
          map_add' := fun u v ↦ by
            refine prodLp_ext ?_ (prodLp_ext (by simp [Finset.sum_add_distrib])
              (prodLp_ext (by ext j; simp; ring) (prodLp_ext (by simp) (by ext j; simp; ring))))
            ext i; simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]; ring
          map_smul' := fun r u ↦ by
            refine prodLp_ext ?_ (prodLp_ext (by simp [Finset.mul_sum])
              (prodLp_ext (by ext j; simp) (prodLp_ext (by simp) (by ext j; simp))))
            ext i
            simp only [WithLp.toLp_fst, WithLp.smul_fst, WithLp.ofLp_smul, Pi.smul_apply,
              smul_eq_mul, RingHom.id_apply, Matrix.mulVec, dotProduct]
            rw [mul_sub, Finset.mul_sum]
            congr 1
            exact Finset.sum_congr rfl fun _ _ ↦ by ring }
      linear :=
        { toFun := fun ω ↦ LinearMap.toContinuousLinearMap
            { toFun := fun xt ↦ WithLp.toLp 2
                (WithLp.toLp 2 (ω.1 *ᵥ fun j ↦ xt (Sum.inl j)),
                  WithLp.toLp 2 (0, WithLp.toLp 2 (0, 0)))
              map_add' := fun u v ↦ by
                refine prodLp_ext ?_ (prodLp_ext (by simp) (prodLp_ext (by simp) (by simp)))
                ext i; simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
              map_smul' := fun r u ↦ by
                refine prodLp_ext ?_ (prodLp_ext (by simp) (prodLp_ext (by simp) (by simp)))
                ext i; simp [Matrix.mulVec, dotProduct, mul_left_comm, Finset.mul_sum] }
          map_add' := fun _ _ ↦ by
            ext xt : 1
            refine prodLp_ext ?_ (prodLp_ext (by simp) (prodLp_ext (by simp) (by simp)))
            ext i; simp [Matrix.add_mulVec]
          map_smul' := fun _ _ ↦ by
            ext xt : 1
            refine prodLp_ext ?_ (prodLp_ext (by simp) (prodLp_ext (by simp) (by simp)))
            ext i; simp [Matrix.smul_mulVec] }
      map_vadd' := fun _ _ ↦ by
        ext xt : 1
        refine prodLp_ext ?_ (prodLp_ext (by simp) (prodLp_ext (by ext j; simp)
          (prodLp_ext (by simp) (by ext j; simp))))
        ext i; simp [Matrix.add_mulVec]; ring }
    { toFun := fun ω ↦ WithLp.toLp 2
        (ω.2.1, WithLp.toLp 2 (1, WithLp.toLp 2 (0, WithLp.toLp 2 (ω.2.2, 0))))
      linear :=
        { toFun := fun ω ↦ WithLp.toLp 2
            (ω.2.1, WithLp.toLp 2 (0, WithLp.toLp 2 (0, WithLp.toLp 2 (ω.2.2, 0))))
          map_add' := fun _ _ ↦ by
            exact prodLp_ext rfl
              (prodLp_ext (by simp) (prodLp_ext (by simp) (prodLp_ext rfl (by simp))))
          map_smul' := fun _ _ ↦ by
            exact prodLp_ext rfl
              (prodLp_ext (by simp) (prodLp_ext (by simp) (prodLp_ext rfl (by simp)))) }
      map_vadd' := fun _ _ ↦ by
        exact prodLp_ext (by ext i; simp)
          (prodLp_ext (by simp) (prodLp_ext (by simp) (prodLp_ext (by simp) (by simp)))) }
  extract := LinearMap.toAffineMap
    { toFun := fun xt ↦ WithLp.toLp 2 (fun j ↦ xt (Sum.inl j))
      map_add' := fun _ _ ↦ by ext j; simp
      map_smul' := fun _ _ ↦ by ext j; simp }
  lift ω x := WithLp.toLp 2 (Sum.elim x.ofLp (WithLp.toLp 2 (ω.1 *ᵥ x.ofLp) - ω.2.1).ofLp)

section CanonicalizerAPI
variable {m n : Type*} [Fintype m] [Fintype n]

/-- Coordinate formula for `(simplexSOCPCanonicalizer m n).extract`. -/
@[simp, grind =] lemma simplexSOCPCanonicalizer_extract_apply
    (xt : EuclideanSpace ℝ (n ⊕ m)) (j : n) :
    (simplexSOCPCanonicalizer m n).extract xt j = xt (Sum.inl j) := rfl

/-- Left-block coordinate formula for `(simplexSOCPCanonicalizer m n).lift`. -/
@[simp, grind =] lemma simplexSOCPCanonicalizer_lift_inl
    (ω : Matrix m n ℝ × EuclideanSpace ℝ m × ℝ) (x : EuclideanSpace ℝ n) (j : n) :
    (simplexSOCPCanonicalizer m n).lift ω x (Sum.inl j) = x j := rfl

/-- Right-block residual coordinate formula for `(simplexSOCPCanonicalizer m n).lift`. -/
@[simp, grind =] lemma simplexSOCPCanonicalizer_lift_inr
    (ω : Matrix m n ℝ × EuclideanSpace ℝ m × ℝ) (x : EuclideanSpace ℝ n) (i : m) :
    (simplexSOCPCanonicalizer m n).lift ω x (Sum.inr i) = (ω.1 *ᵥ x.ofLp) i - ω.2.1 i := rfl

/-- Block-matrix formula for the canonical quadratic matrix `P` of `simplexSOCPCanonicalizer`. -/
lemma simplexSOCPCanonicalizer_P [DecidableEq m] [DecidableEq n]
    (ω : Matrix m n ℝ × EuclideanSpace ℝ m × ℝ) :
    ((simplexSOCPCanonicalizer m n).paramMap ω).P =
      Matrix.fromBlocks ((1 / 5 : ℝ) • (1 : Matrix n n ℝ)) 0 0 ((2 : ℝ) • (1 : Matrix m m ℝ)) := by
  dsimp [simplexSOCPCanonicalizer]; convert rfl

/-- Zero linear cost `q̃ = 0` for `simplexSOCPCanonicalizer`. -/
@[simp, grind =] lemma simplexSOCPCanonicalizer_q
    (ω : Matrix m n ℝ × EuclideanSpace ℝ m × ℝ) :
    ((simplexSOCPCanonicalizer m n).paramMap ω).q = 0 := rfl

/-- Positive definiteness of the canonical quadratic matrix `P` of `simplexSOCPCanonicalizer`. -/
theorem posDef_simplexSOCPCanonicalizer_P (ω : Matrix m n ℝ × EuclideanSpace ℝ m × ℝ) :
    ((simplexSOCPCanonicalizer m n).paramMap ω).P.PosDef := by
  classical
  rw [simplexSOCPCanonicalizer_P]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun u hu ↦ ?_
  · simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.fromBlocks_transpose]
  · obtain ⟨idx, hidx⟩ : ∃ idx : n ⊕ m, u idx ≠ 0 := Function.ne_iff.mp hu
    simp only [star_trivial, Matrix.fromBlocks_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.zero_mulVec, add_zero, zero_add, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    have hsum_n : 0 ≤ ∑ j : n, u (Sum.inl j) * ((1 / 5 : ℝ) * u (Sum.inl j)) :=
      Finset.sum_nonneg fun j _ ↦ by nlinarith [sq_nonneg (u (Sum.inl j))]
    have hsum_m : 0 ≤ ∑ i : m, u (Sum.inr i) * ((2 : ℝ) * u (Sum.inr i)) :=
      Finset.sum_nonneg fun i _ ↦ by nlinarith [sq_nonneg (u (Sum.inr i))]
    rcases idx with j₀ | i₀
    · have hj₀ := Finset.sum_pos' (fun j (_ : j ∈ Finset.univ) ↦
          show 0 ≤ u (Sum.inl j) * ((1 / 5 : ℝ) * u (Sum.inl j)) by
            nlinarith [sq_nonneg (u (Sum.inl j))])
        ⟨j₀, Finset.mem_univ j₀, by nlinarith [sq_pos_of_ne_zero hidx]⟩
      linarith
    · have hi₀ := Finset.sum_pos' (fun i (_ : i ∈ Finset.univ) ↦
          show 0 ≤ u (Sum.inr i) * ((2 : ℝ) * u (Sum.inr i)) by
            nlinarith [sq_nonneg (u (Sum.inr i))])
        ⟨i₀, Finset.mem_univ i₀, by nlinarith [sq_pos_of_ne_zero hidx]⟩
      linarith

/-- Positive semidefiniteness of the canonical quadratic matrix `P` of
`simplexSOCPCanonicalizer`. -/
theorem posSemidef_simplexSOCPCanonicalizer_P (ω : Matrix m n ℝ × EuclideanSpace ℝ m × ℝ) :
    ((simplexSOCPCanonicalizer m n).paramMap ω).P.PosSemidef :=
  (posDef_simplexSOCPCanonicalizer_P ω).posSemidef

private lemma evalObj_simplexSOCPCanonicalizer
    (ω : Matrix m n ℝ × EuclideanSpace ℝ m × ℝ) (xt : EuclideanSpace ℝ (n ⊕ m)) :
    ((simplexSOCPCanonicalizer m n).paramMap ω).evalObj xt =
      (∑ i : m, (xt (Sum.inr i)) ^ 2) + (1 / 10 : ℝ) * ∑ j : n, (xt (Sum.inl j)) ^ 2 := by
  classical
  rw [QuadraticConeProgram.evalObj_eq_dotProduct, simplexSOCPCanonicalizer_P,
    simplexSOCPCanonicalizer_q]
  simp only [Matrix.fromBlocks_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec,
    add_zero, zero_add, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.smul_apply, smul_eq_mul, WithLp.ofLp_zero, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    Function.comp_apply]
  have hn : (∑ j : n, xt (Sum.inl j) * ((1 / 5 : ℝ) * xt (Sum.inl j))) =
      (1 / 5 : ℝ) * ∑ j : n, (xt (Sum.inl j)) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hm : (∑ i : m, xt (Sum.inr i) * ((2 : ℝ) * xt (Sum.inr i))) =
      2 * ∑ i : m, (xt (Sum.inr i)) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hn, hm]; ring

/-- `Optimization.simplexSOCPCanonicalizer` is an exact affine canonicalizer across the entire
parameter space `(A, b, ρ)` for the simplex constrained SOCP. -/
theorem isExactFamily_simplexSOCPCanonicalizer :
    (simplexSOCPCanonicalizer m n).IsExactFamily (simplexSOCPCone m n)
      (fun ω ↦ simplexSOCPFeasibleSet n ω.2.2)
      (fun ω x ↦ simplexSOCPObj ω.1 ω.2.1 x) := by
  intro ω
  rw [AffineCanonicalizer.isExactAt_iff, ConeQPReduction.isExact_iff]
  refine ⟨fun xt hxt ↦ ?_, fun x hx ↦ ?_⟩
  · rw [AffineCanonicalizer.toReduction_program, QuadraticConeProgram.mem_feasibleSet_iff,
      mem_simplexSOCPCone_iff] at hxt
    obtain ⟨hres, hsum, hnonneg, hsoc⟩ := hxt
    have hres_i : ∀ i : m,
        xt (Sum.inr i) = (ω.1 *ᵥ ((simplexSOCPCanonicalizer m n).extract xt).ofLp) i - ω.2.1 i :=
      fun i ↦ by
        have hi := congrArg (fun v : EuclideanSpace ℝ m ↦ v i) hres
        dsimp [simplexSOCPCanonicalizer] at hi ⊢; linarith
    have hsoc_snd :
        ((simplexSOCPCanonicalizer m n).paramMap ω).b.snd.snd.snd.snd -
          (((simplexSOCPCanonicalizer m n).paramMap ω).A xt).snd.snd.snd.snd =
          (simplexSOCPCanonicalizer m n).extract xt := by
      ext j; dsimp [simplexSOCPCanonicalizer]; simp
    have hsoc_fst :
        ((simplexSOCPCanonicalizer m n).paramMap ω).b.snd.snd.snd.fst -
          (((simplexSOCPCanonicalizer m n).paramMap ω).A xt).snd.snd.snd.fst = ω.2.2 := by
      dsimp [simplexSOCPCanonicalizer]; ring
    refine ⟨?_, ?_⟩
    · dsimp only
      rw [AffineCanonicalizer.toReduction_extract, mem_simplexSOCPFeasibleSet_iff]
      refine ⟨?_, fun j ↦ ?_, ?_⟩
      · simpa only [WithLp.sub_snd, WithLp.sub_fst, hsoc_snd, hsoc_fst] using hsoc
      · have hj := hnonneg j; dsimp [simplexSOCPCanonicalizer] at hj ⊢; linarith
      · dsimp [simplexSOCPCanonicalizer] at hsum ⊢; linarith
    · dsimp only
      rw [AffineCanonicalizer.toReduction_extract, AffineCanonicalizer.toReduction_program,
        evalObj_simplexSOCPCanonicalizer, simplexSOCPObj_def, euclidean_norm_sq, euclidean_norm_sq]
      refine le_of_eq ?_; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hres_i i]; rfl
  · dsimp only at hx; rw [mem_simplexSOCPFeasibleSet_iff] at hx
    obtain ⟨hxN, hx0, hxsum⟩ := hx
    refine ⟨?_, by ext j; rfl, ?_⟩
    · rw [AffineCanonicalizer.toReduction_program, AffineCanonicalizer.toReduction_lift,
        QuadraticConeProgram.mem_feasibleSet_iff, mem_simplexSOCPCone_iff]
      refine ⟨by ext i; dsimp [simplexSOCPCanonicalizer]; ring, ?_, fun j ↦ ?_, ?_⟩
      · dsimp [simplexSOCPCanonicalizer]; change 1 - ∑ j : n, x j = 0; linarith
      · dsimp [simplexSOCPCanonicalizer]; linarith [hx0 j]
      · simp only [WithLp.sub_snd, WithLp.sub_fst]
        have hsnd :
            ((simplexSOCPCanonicalizer m n).paramMap ω).b.snd.snd.snd.snd -
              (((simplexSOCPCanonicalizer m n).paramMap ω).A
                ((simplexSOCPCanonicalizer m n).lift ω x)).snd.snd.snd.snd = x := by
          ext j; change (0 : ℝ) - -x j = x j; ring
        have hfst :
            ((simplexSOCPCanonicalizer m n).paramMap ω).b.snd.snd.snd.fst -
              (((simplexSOCPCanonicalizer m n).paramMap ω).A
                ((simplexSOCPCanonicalizer m n).lift ω x)).snd.snd.snd.fst = ω.2.2 := by
          change ω.2.2 - 0 = ω.2.2; ring
        rwa [hsnd, hfst]
    · dsimp only
      rw [AffineCanonicalizer.toReduction_program, AffineCanonicalizer.toReduction_lift,
        evalObj_simplexSOCPCanonicalizer, simplexSOCPObj_def, euclidean_norm_sq, euclidean_norm_sq]
      rfl

/-- Extended-real optimal value equality between the simplex constrained SOCP and
`simplexSOCPCanonicalizer`. -/
theorem simplexSOCP_optVal_eq_canonical (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (ρ : ℝ) :
    sInf ((fun x ↦ (simplexSOCPObj A b x : EReal)) '' simplexSOCPFeasibleSet n ρ) =
      ((simplexSOCPCanonicalizer m n).paramMap (A, b, ρ)).optVal (simplexSOCPCone m n) :=
  isExactFamily_simplexSOCPCanonicalizer.optVal_eq (A, b, ρ)

/-- Homogeneous affine-solve-affine recovery `x⋆ = G [x̃⋆; 1]` maps every canonical optimum of
`simplexSOCPCanonicalizer` to the unique global minimizer of the simplex constrained SOCP. -/
theorem simplexSOCPCanonicalizer_homog_extract_isMinOn
    {ω : Matrix m n ℝ × EuclideanSpace ℝ m × ℝ} {xt : EuclideanSpace ℝ (n ⊕ m)}
    (hopt : ((simplexSOCPCanonicalizer m n).paramMap ω).IsOptimal (simplexSOCPCone m n) xt) :
    WithLp.toLp 2
      ((affineMapEquivHomogMatrix (n ⊕ m) n (simplexSOCPCanonicalizer m n).extract) *ᵥ
        (homogAugment xt).ofLp) ∈ simplexSOCPFeasibleSet n ω.2.2 ∧
      IsMinOn (simplexSOCPObj ω.1 ω.2.1) (simplexSOCPFeasibleSet n ω.2.2)
        (WithLp.toLp 2
          ((affineMapEquivHomogMatrix (n ⊕ m) n (simplexSOCPCanonicalizer m n).extract) *ᵥ
            (homogAugment xt).ofLp)) := by
  rw [mulVec_homogAugment_affineMapEquivHomogMatrix]
  obtain ⟨hmem, hmin, _⟩ := isExactFamily_simplexSOCPCanonicalizer.extract_mem_and_isMinOn hopt
  exact ⟨hmem, hmin⟩

end CanonicalizerAPI

end Canonicalizer

section Fin2Witness

/-- Concrete target vector `b = [1/2, 1/2]` for the `Fin 2` simplex constrained SOCP witness. -/
noncomputable def simplexSOCPFin2Target : EuclideanSpace ℝ (Fin 2) := !₂[(1 / 2 : ℝ), 1 / 2]

/-- The midpoint `!₂[1/2, 1/2]` belongs to `simplexSOCPFeasibleSet (Fin 2) 1`. -/
theorem mem_simplexSOCPFeasibleSet_fin2_midpoint :
    simplexSOCPFin2Target ∈ simplexSOCPFeasibleSet (Fin 2) 1 := by
  rw [mem_simplexSOCPFeasibleSet_iff]
  refine ⟨?_, fun j ↦ by fin_cases j <;> simp [simplexSOCPFin2Target],
    by rw [Fin.sum_univ_two]; simp [simplexSOCPFin2Target]; norm_num⟩
  have hsq : ‖simplexSOCPFin2Target‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by
    rw [euclidean_norm_sq, Fin.sum_univ_two]; simp [simplexSOCPFin2Target]; norm_num
  exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- Global optimality of `simplexSOCPFin2Target = [1/2, 1/2]` at `(I₂, [1/2, 1/2], 1)`. -/
theorem isMinOn_simplexSOCP_fin2_midpoint :
    IsMinOn (simplexSOCPObj (1 : Matrix (Fin 2) (Fin 2) ℝ) simplexSOCPFin2Target)
      (simplexSOCPFeasibleSet (Fin 2) 1) simplexSOCPFin2Target := by
  intro y hy
  have hysum : y 0 + y 1 = 1 := by
    simpa [Fin.sum_univ_two] using (mem_simplexSOCPFeasibleSet_iff.mp hy).2.2
  change simplexSOCPObj 1 simplexSOCPFin2Target simplexSOCPFin2Target ≤
    simplexSOCPObj 1 simplexSOCPFin2Target y
  rw [simplexSOCPObj_def, simplexSOCPObj_def, Matrix.one_mulVec, Matrix.one_mulVec,
    WithLp.toLp_ofLp, WithLp.toLp_ofLp, sub_self, norm_zero, zero_pow two_ne_zero, zero_add,
    euclidean_norm_sq simplexSOCPFin2Target, euclidean_norm_sq y,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [simplexSOCPFin2Target, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hres_nonneg : 0 ≤ ‖y - !₂[(1 / 2 : ℝ), 1 / 2]‖ ^ 2 := sq_nonneg _
  have hnorm_min : (1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 ≤ (y 0) ^ 2 + (y 1) ^ 2 := by
    have hy1 : y 1 = 1 - y 0 := by linarith
    rw [hy1]; nlinarith [sq_nonneg (y 0 - 1 / 2)]
  linarith

/-- Certified canonical optimum on `Fin 2 ⊕ Fin 2` for `simplexSOCPCanonicalizer` at
`(I₂, [1/2, 1/2], 1)`. -/
theorem isOptimal_simplexSOCPCanonicalizer_fin2_midpoint :
    ((simplexSOCPCanonicalizer (Fin 2) (Fin 2)).paramMap
      ((1 : Matrix (Fin 2) (Fin 2) ℝ), simplexSOCPFin2Target, 1)).IsOptimal
      (simplexSOCPCone (Fin 2) (Fin 2))
      ((simplexSOCPCanonicalizer (Fin 2) (Fin 2)).lift
        ((1 : Matrix (Fin 2) (Fin 2) ℝ), simplexSOCPFin2Target, 1)
        simplexSOCPFin2Target) :=
  isExactFamily_simplexSOCPCanonicalizer.isOptimal_lift_of_isMinOn
    mem_simplexSOCPFeasibleSet_fin2_midpoint isMinOn_simplexSOCP_fin2_midpoint

end Fin2Witness

end SimplexSOCP

/-! ### 3. Benchmark 4 — Parametric convex QP -/

section ParamConvexQP

section ExplicitFeasible

/-- Feasible set `{x ∈ ℝⁿ | (∀ j, 0 ≤ xⱼ) ∧ ∑ j, xⱼ ≤ 1}` of the parametric convex QP. -/
def paramConvexQPFeasibleSet (n : Type*) [Fintype n] : Set (EuclideanSpace ℝ n) :=
  {x | (∀ j : n, 0 ≤ x j) ∧ ∑ j : n, x j ≤ 1}

/-- Definitional set equality for `Optimization.paramConvexQPFeasibleSet`. -/
lemma paramConvexQPFeasibleSet_def (n : Type*) [Fintype n] :
    paramConvexQPFeasibleSet n = {x | (∀ j : n, 0 ≤ x j) ∧ ∑ j : n, x j ≤ 1} := rfl

/-- Membership characterization for `Optimization.paramConvexQPFeasibleSet`. -/
@[simp, grind =] lemma mem_paramConvexQPFeasibleSet_iff {n : Type*} [Fintype n]
    {x : EuclideanSpace ℝ n} :
    x ∈ paramConvexQPFeasibleSet n ↔ (∀ j : n, 0 ≤ x j) ∧ ∑ j : n, x j ≤ 1 := .rfl

/-- The origin `0` belongs to `paramConvexQPFeasibleSet n` for every finite index type `n`. -/
theorem zero_mem_paramConvexQPFeasibleSet (n : Type*) [Fintype n] :
    (0 : EuclideanSpace ℝ n) ∈ paramConvexQPFeasibleSet n := by
  simp [mem_paramConvexQPFeasibleSet_iff]

/-- `paramConvexQPFeasibleSet n` is unconditionally nonempty. -/
theorem paramConvexQPFeasibleSet_nonempty (n : Type*) [Fintype n] :
    (paramConvexQPFeasibleSet n).Nonempty := ⟨0, zero_mem_paramConvexQPFeasibleSet n⟩

/-- Every point `x ∈ paramConvexQPFeasibleSet n` has Euclidean norm `‖x‖ ≤ 1`. -/
theorem norm_le_one_of_mem_paramConvexQPFeasibleSet {n : Type*} [Fintype n]
    {x : EuclideanSpace ℝ n} (hx : x ∈ paramConvexQPFeasibleSet n) : ‖x‖ ≤ 1 := by
  have hsq : ‖x‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by
    rw [euclidean_norm_sq, one_pow]
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans hx.2
    have h0 := hx.1 j
    have h1 := (Finset.single_le_sum (fun i _ ↦ hx.1 i) (Finset.mem_univ j)).trans hx.2
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg x) zero_le_one).mp hsq

/-- Convexity of `paramConvexQPFeasibleSet n`. -/
theorem convex_paramConvexQPFeasibleSet (n : Type*) [Fintype n] :
    Convex ℝ (paramConvexQPFeasibleSet n) := by
  rintro x ⟨hx0, hxsum⟩ y ⟨hy0, hysum⟩ a c ha hc hac
  refine ⟨fun j ↦ add_nonneg (mul_nonneg ha (hx0 j)) (mul_nonneg hc (hy0 j)), ?_⟩
  change (∑ j : n, (a * x j + c * y j)) ≤ 1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  calc
    a * (∑ j : n, x j) + c * (∑ j : n, y j) ≤ a * 1 + c * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left hxsum ha) (mul_le_mul_of_nonneg_left hysum hc)
    _ = 1 := by linarith

/-- Closedness of `paramConvexQPFeasibleSet n`. -/
theorem isClosed_paramConvexQPFeasibleSet (n : Type*) [Fintype n] :
    IsClosed (paramConvexQPFeasibleSet n) := by
  have heq : paramConvexQPFeasibleSet n =
      (⋂ j : n, {x | 0 ≤ x j}) ∩ {x | ∑ j : n, x j ≤ 1} := by
    ext x; simp [paramConvexQPFeasibleSet]
  rw [heq]
  exact (isClosed_iInter fun j ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 _ j)).inter
    (isClosed_le (by fun_prop) continuous_const)

/-- Compactness of `paramConvexQPFeasibleSet n`. -/
theorem isCompact_paramConvexQPFeasibleSet (n : Type*) [Fintype n] :
    IsCompact (paramConvexQPFeasibleSet n) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_paramConvexQPFeasibleSet n) ?_
  rw [Metric.isBounded_iff_subset_closedBall 0]
  exact ⟨1, fun _ hx ↦ by simpa using norm_le_one_of_mem_paramConvexQPFeasibleSet hx⟩

end ExplicitFeasible

section ObjectiveAndAttainment
variable {n : Type*} [Fintype n]

/-- Objective `⟨x, P x⟩ + ⟨q, x⟩` (`xᵀ P x + qᵀ x`) of the parametric convex QP. -/
noncomputable def paramConvexQPObj (P : Matrix.SymmFrobenius n) (q x : EuclideanSpace ℝ n) : ℝ :=
  inner ℝ x (WithLp.toLp 2 (P.toMatrix *ᵥ x.ofLp)) + inner ℝ q x

/-- Definitional formula for `Optimization.paramConvexQPObj`. -/
lemma paramConvexQPObj_def (P : Matrix.SymmFrobenius n) (q x : EuclideanSpace ℝ n) :
    paramConvexQPObj P q x =
      inner ℝ x (WithLp.toLp 2 (P.toMatrix *ᵥ x.ofLp)) + inner ℝ q x := rfl

/-- Coordinate `dotProduct` formula `xᵀ P x + qᵀ x` for `Optimization.paramConvexQPObj`. -/
theorem paramConvexQPObj_eq_dotProduct (P : Matrix.SymmFrobenius n) (q x : EuclideanSpace ℝ n) :
    paramConvexQPObj P q x =
      dotProduct x.ofLp (P.toMatrix *ᵥ x.ofLp) + dotProduct q.ofLp x.ofLp := by
  rw [paramConvexQPObj_def, inner_euclidean_eq_dotProduct, inner_euclidean_eq_dotProduct]

/-- Evaluating `paramConvexQPObj P q` at `0` yields `0`. -/
@[simp] lemma paramConvexQPObj_zero (P : Matrix.SymmFrobenius n) (q : EuclideanSpace ℝ n) :
    paramConvexQPObj P q 0 = 0 := by simp [paramConvexQPObj_eq_dotProduct]

/-- Continuity of `paramConvexQPObj P q` on `EuclideanSpace ℝ n`. -/
@[fun_prop] theorem continuous_paramConvexQPObj (P : Matrix.SymmFrobenius n)
    (q : EuclideanSpace ℝ n) : Continuous (paramConvexQPObj P q) := by
  have heq : paramConvexQPObj P q =
      fun x ↦ inner ℝ x (mulVecCLM P.toMatrix x) + inner ℝ q x := rfl
  rw [heq]
  exact (continuous_id.inner (mulVecCLM P.toMatrix).continuous).add
    (continuous_const.inner continuous_id)

/-- Unconditional attainment: for all `P : Matrix.SymmFrobenius n` and `q : EuclideanSpace ℝ n`,
`paramConvexQPObj P q` attains its global minimum on `paramConvexQPFeasibleSet n`. -/
theorem exists_isMinOn_paramConvexQP (P : Matrix.SymmFrobenius n) (q : EuclideanSpace ℝ n) :
    ∃ x ∈ paramConvexQPFeasibleSet n,
      IsMinOn (paramConvexQPObj P q) (paramConvexQPFeasibleSet n) x :=
  (isCompact_paramConvexQPFeasibleSet n).exists_isMinOn (paramConvexQPFeasibleSet_nonempty n)
    (continuous_paramConvexQPObj P q).continuousOn

end ObjectiveAndAttainment

section Canonicalizer

/-- Product proper cone `ℝ₊ⁿ × ℝ₊¹` inside `WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ Unit)`
for canonicalizing `x ≥ 0` and `1 - ∑ xⱼ ≥ 0` in the parametric convex QP. -/
noncomputable def paramConvexQPCone (n : Type*) [Fintype n] :
    ProperCone ℝ (WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ Unit)) :=
  (ProperCone.nonnegOrthant n).prodLp (ProperCone.nonnegOrthant Unit)

/-- Coordinatewise characterization of membership in `Optimization.paramConvexQPCone`. -/
@[simp, grind =] lemma mem_paramConvexQPCone_iff {n : Type*} [Fintype n]
    {z : WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ Unit)} :
    z ∈ paramConvexQPCone n ↔ (∀ j : n, 0 ≤ z.fst j) ∧ 0 ≤ z.snd () := by
  rw [paramConvexQPCone, ProperCone.mem_prodLp_iff, ProperCone.mem_nonnegOrthant_iff,
    ProperCone.mem_nonnegOrthant_iff]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂ ()⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun _ ↦ h₂⟩⟩

/-- `paramConvexQPCone n` is self-dual for every finite index type `n`. -/
theorem isSelfDual_paramConvexQPCone (n : Type*) [Fintype n] :
    (paramConvexQPCone n).IsSelfDual :=
  ProperCone.isSelfDual_prodLp_iff.mpr
    ⟨ProperCone.isSelfDual_nonnegOrthant n, ProperCone.isSelfDual_nonnegOrthant Unit⟩

/-- Jointly affine Clarabel canonicalizer for the parametric convex QP over
`(P, q) : Matrix.SymmFrobenius n × EuclideanSpace ℝ n`, mapping `(P, q)` to
`P̃ = (2 : ℝ) • P.toMatrix`, `q̃ = q`, `A x = (-x, ∑ xⱼ)`, and `b = (0, 1)`. -/
noncomputable def paramConvexQPCanonicalizer (n : Type*) [Fintype n] :
    AffineCanonicalizer
      (Matrix.SymmFrobenius n × EuclideanSpace ℝ n) (EuclideanSpace ℝ n) n
      (WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ Unit)) where
  paramMap := QuadraticConeProgram.mkAffineMap
    (LinearMap.toAffineMap
      { toFun := fun ω ↦ (2 : ℝ) • ω.1.toMatrix
        map_add' := fun _ _ ↦ by simp [smul_add]
        map_smul' := fun _ _ ↦ by ext i j; simp; ring })
    (LinearMap.toAffineMap (LinearMap.snd ℝ (Matrix.SymmFrobenius n) (EuclideanSpace ℝ n)))
    (AffineMap.const ℝ _ (LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ WithLp.toLp 2 (-x, WithLp.toLp 2 (fun _ ↦ ∑ j : n, x j))
        map_add' := fun u v ↦ by
          refine prodLp_ext (by ext j; simp; ring) (by ext u'; simp [Finset.sum_add_distrib])
        map_smul' := fun r u ↦ by
          refine prodLp_ext (by simp) (by ext u'; simp [Finset.mul_sum]) }))
    (AffineMap.const ℝ _ (WithLp.toLp 2 (0, WithLp.toLp 2 (fun _ ↦ 1))))
  extract := AffineMap.id ℝ (EuclideanSpace ℝ n)
  lift _ x := x

section CanonicalizerAPI
variable {n : Type*} [Fintype n]

/-- Canonical quadratic matrix `P̃ = (2 : ℝ) • P.toMatrix` of `paramConvexQPCanonicalizer`. -/
@[simp, grind =] lemma paramConvexQPCanonicalizer_P
    (ω : Matrix.SymmFrobenius n × EuclideanSpace ℝ n) :
    ((paramConvexQPCanonicalizer n).paramMap ω).P = (2 : ℝ) • ω.1.toMatrix := rfl

/-- Canonical linear cost `q̃ = q` of `paramConvexQPCanonicalizer`. -/
@[simp, grind =] lemma paramConvexQPCanonicalizer_q
    (ω : Matrix.SymmFrobenius n × EuclideanSpace ℝ n) :
    ((paramConvexQPCanonicalizer n).paramMap ω).q = ω.2 := rfl

/-- Identity recovery formula `(paramConvexQPCanonicalizer n).extract x = x`. -/
@[simp, grind =] lemma paramConvexQPCanonicalizer_extract_apply (x : EuclideanSpace ℝ n) :
    (paramConvexQPCanonicalizer n).extract x = x := rfl

/-- Identity lifting formula `(paramConvexQPCanonicalizer n).lift ω x = x`. -/
@[simp, grind =] lemma paramConvexQPCanonicalizer_lift_apply
    (ω : Matrix.SymmFrobenius n × EuclideanSpace ℝ n) (x : EuclideanSpace ℝ n) :
    (paramConvexQPCanonicalizer n).lift ω x = x := rfl

/-- Exact pointwise objective identity between `(paramConvexQPCanonicalizer n).paramMap (P, q)` and
`paramConvexQPObj P q` for all `(P, q)` and `x`. -/
@[simp] theorem evalObj_paramConvexQPCanonicalizer (P : Matrix.SymmFrobenius n)
    (q x : EuclideanSpace ℝ n) :
    ((paramConvexQPCanonicalizer n).paramMap (P, q)).evalObj x = paramConvexQPObj P q x := by
  rw [QuadraticConeProgram.evalObj_eq_dotProduct, paramConvexQPObj_eq_dotProduct,
    paramConvexQPCanonicalizer_P, paramConvexQPCanonicalizer_q, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul]; ring

/-- When `P ∈ ProperCone.psdCone n`, `P̃ = (2 : ℝ) • P.toMatrix` is positive semidefinite. -/
theorem posSemidef_paramConvexQPCanonicalizer_P {P : Matrix.SymmFrobenius n}
    (hP : P ∈ ProperCone.psdCone n) (q : EuclideanSpace ℝ n) :
    ((paramConvexQPCanonicalizer n).paramMap (P, q)).P.PosSemidef := by
  rw [paramConvexQPCanonicalizer_P]; exact (ProperCone.mem_psdCone_iff.mp hP).smul zero_le_two

/-- When `P ∈ ProperCone.psdCone n`, `paramConvexQPObj P q` is convex on `EuclideanSpace ℝ n`. -/
theorem convexOn_paramConvexQPObj {P : Matrix.SymmFrobenius n}
    (hP : P ∈ ProperCone.psdCone n) (q : EuclideanSpace ℝ n) :
    ConvexOn ℝ Set.univ (paramConvexQPObj P q) := by
  have heq : paramConvexQPObj P q = ((paramConvexQPCanonicalizer n).paramMap (P, q)).evalObj := by
    ext x; exact (evalObj_paramConvexQPCanonicalizer P q x).symm
  rw [heq]
  exact ((paramConvexQPCanonicalizer n).paramMap (P, q)).convexOn_evalObj_of_posSemidef
    (posSemidef_paramConvexQPCanonicalizer_P hP q)

/-- For `P ∈ ProperCone.psdCone n`, every local minimizer of `paramConvexQPObj P q` on
`paramConvexQPFeasibleSet n` is globally optimal. -/
theorem isMinOn_paramConvexQP_of_isLocalMinOn {P : Matrix.SymmFrobenius n}
    (hP : P ∈ ProperCone.psdCone n) {q x : EuclideanSpace ℝ n}
    (hx : x ∈ paramConvexQPFeasibleSet n)
    (hloc : IsLocalMinOn (paramConvexQPObj P q) (paramConvexQPFeasibleSet n) x) :
    IsMinOn (paramConvexQPObj P q) (paramConvexQPFeasibleSet n) x :=
  IsMinOn.of_isLocalMinOn_of_convexOn hx hloc
    ((convexOn_paramConvexQPObj hP q).subset
      (Set.subset_univ _) (convex_paramConvexQPFeasibleSet n))

/-- `Optimization.paramConvexQPCanonicalizer` is an exact algebraic cone-QP canonicalizer across
all `(P, q) : Matrix.SymmFrobenius n × EuclideanSpace ℝ n` (and convex PSD whenever
`P ∈ ProperCone.psdCone n`). -/
theorem isExactFamily_paramConvexQPCanonicalizer :
    (paramConvexQPCanonicalizer n).IsExactFamily (paramConvexQPCone n)
      (fun _ ↦ paramConvexQPFeasibleSet n)
      (fun ω x ↦ paramConvexQPObj ω.1 ω.2 x) := by
  intro ⟨P, q⟩
  rw [AffineCanonicalizer.isExactAt_iff, ConeQPReduction.isExact_iff]
  refine ⟨fun xt hxt ↦ ?_, fun x hx ↦ ?_⟩
  · rw [AffineCanonicalizer.toReduction_program, QuadraticConeProgram.mem_feasibleSet_iff,
      mem_paramConvexQPCone_iff] at hxt
    obtain ⟨hnonneg, hsum⟩ := hxt
    refine ⟨?_, ?_⟩
    · dsimp only
      rw [AffineCanonicalizer.toReduction_extract, paramConvexQPCanonicalizer_extract_apply,
        mem_paramConvexQPFeasibleSet_iff]
      refine ⟨fun j ↦ ?_, ?_⟩
      · have hj := hnonneg j; dsimp [paramConvexQPCanonicalizer] at hj; linarith
      · dsimp [paramConvexQPCanonicalizer] at hsum; linarith
    · dsimp only
      rw [AffineCanonicalizer.toReduction_extract, AffineCanonicalizer.toReduction_program,
        paramConvexQPCanonicalizer_extract_apply, evalObj_paramConvexQPCanonicalizer]
  · dsimp only at hx; rw [mem_paramConvexQPFeasibleSet_iff] at hx
    obtain ⟨hx0, hxsum⟩ := hx
    refine ⟨?_, rfl, evalObj_paramConvexQPCanonicalizer P q x⟩
    rw [AffineCanonicalizer.toReduction_program, AffineCanonicalizer.toReduction_lift,
      paramConvexQPCanonicalizer_lift_apply, QuadraticConeProgram.mem_feasibleSet_iff,
      mem_paramConvexQPCone_iff]
    refine ⟨fun j ↦ by dsimp [paramConvexQPCanonicalizer]; linarith [hx0 j],
      by dsimp [paramConvexQPCanonicalizer]; linarith⟩

/-- Extended-real optimal value equality between the parametric convex QP and
`paramConvexQPCanonicalizer` across all `(P, q)`. -/
theorem paramConvexQP_optVal_eq_canonical (P : Matrix.SymmFrobenius n) (q : EuclideanSpace ℝ n) :
    sInf ((fun x ↦ (paramConvexQPObj P q x : EReal)) '' paramConvexQPFeasibleSet n) =
      ((paramConvexQPCanonicalizer n).paramMap (P, q)).optVal (paramConvexQPCone n) :=
  isExactFamily_paramConvexQPCanonicalizer.optVal_eq (P, q)

/-- Homogeneous affine-solve-affine recovery `x⋆ = G [x̃⋆; 1]` maps every canonical optimum of
`paramConvexQPCanonicalizer` to a global minimizer on `paramConvexQPFeasibleSet n`. -/
theorem paramConvexQPCanonicalizer_homog_extract_isMinOn
    {ω : Matrix.SymmFrobenius n × EuclideanSpace ℝ n} {xt : EuclideanSpace ℝ n}
    (hopt : ((paramConvexQPCanonicalizer n).paramMap ω).IsOptimal (paramConvexQPCone n) xt) :
    WithLp.toLp 2
      ((affineMapEquivHomogMatrix n n (paramConvexQPCanonicalizer n).extract) *ᵥ
        (homogAugment xt).ofLp) ∈ paramConvexQPFeasibleSet n ∧
      IsMinOn (paramConvexQPObj ω.1 ω.2) (paramConvexQPFeasibleSet n)
        (WithLp.toLp 2
          ((affineMapEquivHomogMatrix n n (paramConvexQPCanonicalizer n).extract) *ᵥ
            (homogAugment xt).ofLp)) := by
  rw [mulVec_homogAugment_affineMapEquivHomogMatrix]
  obtain ⟨hmem, hmin, _⟩ := isExactFamily_paramConvexQPCanonicalizer.extract_mem_and_isMinOn hopt
  exact ⟨hmem, hmin⟩

end CanonicalizerAPI

end Canonicalizer

section Fin2Witness

/-- Concrete symmetric positive definite matrix `I₂ ∈ Matrix.SymmFrobenius (Fin 2)` for the
`Fin 2` parametric convex QP witness. -/
def paramConvexQPFin2Matrix : Matrix.SymmFrobenius (Fin 2) :=
  Matrix.SymmFrobenius.ofIsSymm (1 : Matrix (Fin 2) (Fin 2) ℝ) Matrix.isSymm_one

/-- Concrete linear cost `q = [-1, -1]` for the `Fin 2` parametric convex QP witness. -/
noncomputable def paramConvexQPFin2Linear : EuclideanSpace ℝ (Fin 2) := !₂[(-1 : ℝ), -1]

/-- `paramConvexQPFin2Matrix` belongs to `ProperCone.psdCone (Fin 2)`. -/
theorem paramConvexQPFin2Matrix_mem_psdCone :
    paramConvexQPFin2Matrix ∈ ProperCone.psdCone (Fin 2) := by
  rw [ProperCone.mem_psdCone_iff]
  simpa [paramConvexQPFin2Matrix] using Matrix.PosDef.one.posSemidef

/-- The boundary midpoint `!₂[1/2, 1/2]` belongs to `paramConvexQPFeasibleSet (Fin 2)`. -/
theorem mem_paramConvexQPFeasibleSet_fin2_midpoint :
    (!₂[(1 / 2 : ℝ), 1 / 2] : EuclideanSpace ℝ (Fin 2)) ∈ paramConvexQPFeasibleSet (Fin 2) := by
  rw [mem_paramConvexQPFeasibleSet_iff, Fin.sum_univ_two]
  refine ⟨fun j ↦ ?_, by simp; norm_num⟩
  fin_cases j <;> simp

/-- Global optimality of `!₂[1/2, 1/2]` for `(I₂, [-1, -1])` on `paramConvexQPFeasibleSet (Fin 2)`
with optimal value `-1/2`. -/
theorem isMinOn_paramConvexQP_fin2_midpoint :
    IsMinOn (paramConvexQPObj paramConvexQPFin2Matrix paramConvexQPFin2Linear)
      (paramConvexQPFeasibleSet (Fin 2)) !₂[(1 / 2 : ℝ), 1 / 2] := by
  intro y _
  change paramConvexQPObj paramConvexQPFin2Matrix paramConvexQPFin2Linear !₂[(1 / 2 : ℝ), 1 / 2] ≤
    paramConvexQPObj paramConvexQPFin2Matrix paramConvexQPFin2Linear y
  rw [paramConvexQPObj_eq_dotProduct, paramConvexQPObj_eq_dotProduct]
  simp only [paramConvexQPFin2Matrix, paramConvexQPFin2Linear,
    Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.one_mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [sq_nonneg (y 0 - 1 / 2), sq_nonneg (y 1 - 1 / 2)]

/-- Certified canonical optimum on `Fin 2` for `paramConvexQPCanonicalizer` at
`(paramConvexQPFin2Matrix, paramConvexQPFin2Linear)`. -/
theorem isOptimal_paramConvexQPCanonicalizer_fin2_midpoint :
    ((paramConvexQPCanonicalizer (Fin 2)).paramMap
      (paramConvexQPFin2Matrix, paramConvexQPFin2Linear)).IsOptimal
      (paramConvexQPCone (Fin 2))
      ((paramConvexQPCanonicalizer (Fin 2)).lift
        (paramConvexQPFin2Matrix, paramConvexQPFin2Linear) !₂[(1 / 2 : ℝ), 1 / 2]) :=
  isExactFamily_paramConvexQPCanonicalizer.isOptimal_lift_of_isMinOn
    mem_paramConvexQPFeasibleSet_fin2_midpoint isMinOn_paramConvexQP_fin2_midpoint

end Fin2Witness

end ParamConvexQP

end Optimization

end Papers.arxiv_2609_13875
