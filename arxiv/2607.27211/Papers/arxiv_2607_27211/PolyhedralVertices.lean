module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. O. Ivanov, A. A. Tuzhilin, "Minimal Fillings of Finite Metric Spaces and Convex Polyhedra",
arXiv:2607.27211, https://arxiv.org/abs/2607.27211. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Optimization.LinearProgramming.StandardForm
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Polyhedral Vertices, Standard-Form Extreme Points, and Slack Lifting

This module formalizes the convex-polyhedral extreme-point characterizations and standard-form
slack-variable equivalence from Section 2.3 and Section 3 of A. O. Ivanov and A. A. Tuzhilin,
*Minimal Fillings of Finite Metric Spaces and Convex Polyhedra* (`arXiv:2607.27211`):

1. **Extreme points via open intervals and convex hulls**:
   - Characterization of extreme points in real vector spaces via open unit intervals
     (`Convex.mem_extremePoints_iff_forall_Ioo`).
   - Extremality of a subset `V` contained in a convex set `P` whose extreme points cover `V`
     (`Convex.extremePoints_convexHull_eq_of_subset`).
2. **Vertices of standard-form linear programming polyhedra**:
   - Column-basis characterization of extreme points of `{y | IsPrimalFeasible A b y}`
     (`LinearProgramming.mem_extremePoints_isPrimalFeasible_of_colBasis`,
     `LinearProgramming.mem_extremePoints_isPrimalFeasible_iff`, and
     `LinearProgramming.mem_extremePoints_isPrimalFeasible_fin_iff`).
3. **Inequality-to-standard-form polyhedron correspondence**:
   - Inequality polyhedra `LinearProgramming.ineqGePolyhedron`, slack-augmented matrices
     `LinearProgramming.slackMatrix`, and slack polyhedra `LinearProgramming.slackPolyhedron`
     with convexity, closedness, full row rank, canonical bijection
     `LinearProgramming.slackPolyhedronEquiv`, and extreme-point preservation
     (`LinearProgramming.mem_extremePoints_ineqGePolyhedron_iff_slack`).

## Main declarations

- `mem_extremePoints_iff_forall_Ioo`, `extremePoints_convexHull_eq_of_subset`.
- `convex_isPrimalFeasible`,
  `mem_extremePoints_isPrimalFeasible_of_colBasis`,
  `mem_extremePoints_isPrimalFeasible_iff`,
  `mem_extremePoints_isPrimalFeasible_fin_iff`.
- `ineqGePolyhedron`, `ineqGePolyhedron_def`,
  `mem_ineqGePolyhedron_iff`, `convex_ineqGePolyhedron`,
  `isClosed_ineqGePolyhedron`.
- `slackMatrix`, `slackMatrix_def`,
  `slackMatrix_mulVec`, `slackMatrix_mulVec_eq`,
  `slackMatrix_rank_eq`.
- `slackPolyhedron`, `slackPolyhedron_def`,
  `mem_slackPolyhedron_iff`, `convex_slackPolyhedron`,
  `elim_mem_slackPolyhedron_of_mem`,
  `inl_mem_ineqGePolyhedron_of_mem_slackPolyhedron`,
  `slackPolyhedronEquiv`, `slackPolyhedronEquiv_apply`,
  `slackPolyhedronEquiv_symm_apply`,
  `mem_extremePoints_ineqGePolyhedron_iff_slack`.
- `exists_extremePoint_isPrimalFeasible_fin2`,
  `exists_primalFeasible_not_mem_extremePoints_fin2`,
  `exists_extremePoint_ineqGePolyhedron_slack_fin2`.

## Source correspondence

Formalized from `T-poly-art-eng.tex`:
- Section 2.3 (lines 231--232): `mem_extremePoints_iff_forall_Ioo`.
- `\label{prop:Lin_Prog_Vert}` (lines 233--243):
  `mem_extremePoints_isPrimalFeasible_of_colBasis`,
  `mem_extremePoints_isPrimalFeasible_iff`,
  `mem_extremePoints_isPrimalFeasible_fin_iff` (generalizing the source
  statement by omitting the redundant `1 ≤ m ≤ n` bounds implied by `A.rank = m`).
- Section 3 and `\label{lem:clp_glp}` (lines 275--292):
  `ineqGePolyhedron`, `slackMatrix`,
  `slackPolyhedron`, `elim_mem_slackPolyhedron_of_mem`,
  `inl_mem_ineqGePolyhedron_of_mem_slackPolyhedron`,
  `slackPolyhedronEquiv`,
  `mem_extremePoints_ineqGePolyhedron_iff_slack`.
- `\label{thm:all_conv}` proof step (lines 301--307):
  `extremePoints_convexHull_eq_of_subset`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2607_27211

open Convex LinearProgramming Matrix

/-- A point `x` belongs to `X.extremePoints ℝ` if and only if `x ∈ X` and whenever
`x = (1 - t) • x₀ + t • x₁` for `x₀, x₁ ∈ X` and `t ∈ Set.Ioo (0 : ℝ) 1`, we have `x₀ = x` and
`x₁ = x`. -/
theorem mem_extremePoints_iff_forall_Ioo {E : Type*} [AddCommGroup E] [Module ℝ E]
    {X : Set E} {x : E} :
    x ∈ X.extremePoints ℝ ↔
      x ∈ X ∧ ∀ x₀ ∈ X, ∀ x₁ ∈ X, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        x = (1 - t) • x₀ + t • x₁ → x₀ = x ∧ x₁ = x := by
  rw [mem_extremePoints]
  refine and_congr_right fun _ ↦ ?_
  simp only [openSegment_eq_image, Set.mem_image]
  constructor
  · intro h x₀ hx₀ x₁ hx₁ t ht hxt
    exact h x₀ hx₀ x₁ hx₁ ⟨t, ht, hxt.symm⟩
  · rintro h x₀ hx₀ x₁ hx₁ ⟨t, ht, htx⟩
    exact h x₀ hx₀ x₁ hx₁ t ht htx.symm

/-- If `V ⊆ P` with `P` convex and `V ⊆ P.extremePoints ℝ`, then the extreme points of
`convexHull ℝ V` coincide with `V`. -/
theorem extremePoints_convexHull_eq_of_subset {E : Type*} [AddCommGroup E] [Module ℝ E]
    {V P : Set E} (hVP : V ⊆ P) (hP : Convex ℝ P) (hVext : V ⊆ P.extremePoints ℝ) :
    (convexHull ℝ V).extremePoints ℝ = V := by
  refine Set.Subset.antisymm extremePoints_convexHull_subset fun v hv ↦ ?_
  exact inter_extremePoints_subset_extremePoints_of_subset (convexHull_min hVP hP)
    ⟨subset_convexHull ℝ V hv, hVext hv⟩

/-! ### Extreme points of standard-form LP polyhedra -/

/-- The standard-form LP feasible set `{y | IsPrimalFeasible A b y}` is convex. -/
theorem convex_isPrimalFeasible {ι₁ ι₂ : Type*} [Fintype ι₂]
    (A : Matrix ι₁ ι₂ ℝ) (b : ι₁ → ℝ) :
    Convex ℝ {y : ι₂ → ℝ | IsPrimalFeasible A b y} := by
  intro x hx y hy a b' ha hb' hab
  rw [Set.mem_ofPred_eq, isPrimalFeasible_iff] at hx hy ⊢
  refine ⟨?_, fun j ↦ add_nonneg (mul_nonneg ha (hx.2 j)) (mul_nonneg hb' (hy.2 j))⟩
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hx.1, hy.1, ← add_smul,
    hab, one_smul]

private lemma mulVec_eq_sum_smul_col {ι₁ ι₂ : Type*} [Fintype ι₂]
    (A : Matrix ι₁ ι₂ ℝ) (x : ι₂ → ℝ) :
    A *ᵥ x = ∑ j : ι₂, x j • A.col j := by
  ext i
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

private lemma mulVec_eq_sum_subset_smul_col {ι₁ ι₂ : Type*} [Fintype ι₂]
    (A : Matrix ι₁ ι₂ ℝ) {x : ι₂ → ℝ} {s : Finset ι₂} (hzero : ∀ i ∉ s, x i = 0) :
    A *ᵥ x = ∑ j ∈ s, x j • A.col j := by
  rw [mulVec_eq_sum_smul_col]
  exact (Finset.sum_subset (Finset.subset_univ s) fun j _ hj ↦ by simp [hzero j hj]).symm

private lemma zero_coord_of_convex_combo {ι₂ : Type*} {x x₀ x₁ : ι₂ → ℝ} {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hx₀ : ∀ j, 0 ≤ x₀ j) (hx₁ : ∀ j, 0 ≤ x₁ j)
    (hxt : x = (1 - t) • x₀ + t • x₁) {i : ι₂} (hxi : x i = 0) :
    x₀ i = 0 ∧ x₁ i = 0 := by
  have hci := congrFun hxt i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hxi] at hci
  have ht0 : 0 < 1 - t := sub_pos.mpr ht.2
  have h0 : 0 ≤ (1 - t) * x₀ i := mul_nonneg ht0.le (hx₀ i)
  have h1 : 0 ≤ t * x₁ i := mul_nonneg ht.1.le (hx₁ i)
  have hz0 : (1 - t) * x₀ i = 0 := by linarith
  have hz1 : t * x₁ i = 0 := by linarith
  exact ⟨(mul_eq_zero.mp hz0).resolve_left ht0.ne',
    (mul_eq_zero.mp hz1).resolve_left ht.1.ne'⟩

/-- Sufficient column-basis criterion for an extreme point of `{y | IsPrimalFeasible A b y}`:
a nonnegative vector supported on a linearly independent subset `s` of columns of `A` satisfying
`∑ j ∈ s, x j • A.col j = b` is an extreme point of the standard-form LP feasible set. -/
theorem mem_extremePoints_isPrimalFeasible_of_colBasis {ι₁ ι₂ : Type*}
    [Fintype ι₂] {A : Matrix ι₁ ι₂ ℝ} {b : ι₁ → ℝ} {x : ι₂ → ℝ}
    (hx0 : ∀ j, 0 ≤ x j) (s : Finset ι₂)
    (hlin : LinearIndependent ℝ (fun j : s ↦ A.col j.1))
    (hsum : (∑ j ∈ s, x j • A.col j) = b) (hzero : ∀ i ∉ s, x i = 0) :
    x ∈ ({y : ι₂ → ℝ | IsPrimalFeasible A b y}).extremePoints ℝ := by
  rw [mem_extremePoints_iff_forall_Ioo]
  refine ⟨⟨(mulVec_eq_sum_subset_smul_col A hzero).trans hsum, hx0⟩, ?_⟩
  intro x₀ hx₀ x₁ hx₁ t ht hxt
  rw [Set.mem_ofPred_eq, isPrimalFeasible_iff] at hx₀ hx₁
  have hzero₀ : ∀ i ∉ s, x₀ i = 0 := fun i hi ↦
    (zero_coord_of_convex_combo ht hx₀.2 hx₁.2 hxt (hzero i hi)).1
  have hzero₁ : ∀ i ∉ s, x₁ i = 0 := fun i hi ↦
    (zero_coord_of_convex_combo ht hx₀.2 hx₁.2 hxt (hzero i hi)).2
  have hdiff : ∀ (y : ι₂ → ℝ), A *ᵥ y = b → (∀ i ∉ s, y i = 0) → y = x := by
    intro y hy hyz
    have hsumy : (∑ j : s, (y j.1 - x j.1) • A.col j.1) = 0 := by
      have hy' : (∑ j ∈ s, y j • A.col j) = b :=
        (mulVec_eq_sum_subset_smul_col A hyz).symm.trans hy
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [Finset.sum_coe_sort s (fun j ↦ y j • A.col j),
        Finset.sum_coe_sort s (fun j ↦ x j • A.col j), hy', hsum, sub_self]
    have hcoeff := Fintype.linearIndependent_iff.mp hlin (fun j : s ↦ y j.1 - x j.1) hsumy
    ext i
    by_cases hi : i ∈ s
    · exact sub_eq_zero.mp (hcoeff ⟨i, hi⟩)
    · rw [hyz i hi, hzero i hi]
  exact ⟨hdiff x₀ hx₀.1 hzero₀, hdiff x₁ hx₁.1 hzero₁⟩

/-- **Characterization of vertices of a standard-form LP polyhedron.** When `A` is a full-row-rank
matrix (`A.rank = Fintype.card ι₁`), a vector `x` is an extreme point of
`{y | IsPrimalFeasible A b y}` if and only if `x ≥ 0` and there exists a `Fintype.card ι₁`-element
subset `s` of columns of `A` that are linearly independent, represent `b` with coefficients `x`,
and contain the support of `x`. -/
theorem mem_extremePoints_isPrimalFeasible_iff {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {A : Matrix ι₁ ι₂ ℝ} (b : ι₁ → ℝ) (hrank : A.rank = Fintype.card ι₁) (x : ι₂ → ℝ) :
    x ∈ ({y : ι₂ → ℝ | IsPrimalFeasible A b y}).extremePoints ℝ ↔
      (∀ j, 0 ≤ x j) ∧ ∃ s : Finset ι₂, s.card = Fintype.card ι₁ ∧
        LinearIndependent ℝ (fun j : s ↦ A.col j.1) ∧
        (∑ j ∈ s, x j • A.col j) = b ∧ ∀ i ∉ s, x i = 0 := by
  classical
  constructor
  · intro hx
    have hx_feas : IsPrimalFeasible A b x := hx.1
    have hxA : A *ᵥ x = b := hx_feas.mulVec_eq
    have hx0 : ∀ j, 0 ≤ x j := hx_feas.nonneg
    let s₀ : Finset ι₂ := Finset.univ.filter (fun j ↦ x j ≠ 0)
    have hzero₀ : ∀ i ∉ s₀, x i = 0 := fun i hi ↦ by
      simpa [s₀] using hi
    have hs₀_lin : LinearIndependent ℝ (fun j : s₀ ↦ A.col j.1) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      let w : ι₂ → ℝ := fun j ↦ if h : j ∈ s₀ then c ⟨j, h⟩ else 0
      have hw_zero : ∀ j ∉ s₀, w j = 0 := fun j hj ↦ by simp [w, hj]
      have hAw : A *ᵥ w = 0 := by
        rw [mulVec_eq_sum_subset_smul_col A hw_zero,
          ← Finset.sum_coe_sort s₀ (fun j ↦ w j • A.col j)]
        simpa [w] using hc
      let S : ℝ := ∑ j : s₀, |c j| / x j.1
      have hS : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ div_nonneg (abs_nonneg _) (hx0 j.1)
      let ε : ℝ := (1 + S)⁻¹
      have hε_pos : 0 < ε := inv_pos.mpr (by linarith)
      have hbound : ∀ j : ι₂, |ε * w j| ≤ x j := fun j ↦ by
        by_cases hj : j ∈ s₀
        · have hxj_pos : 0 < x j :=
            lt_of_le_of_ne (hx0 j) (Ne.symm (Finset.mem_filter.mp hj).2)
          have hleS : |c ⟨j, hj⟩| / x j ≤ S :=
            Finset.single_le_sum (f := fun k : s₀ ↦ |c k| / x k.1)
              (fun k _ ↦ div_nonneg (abs_nonneg _) (hx0 k.1)) (Finset.mem_univ (⟨j, hj⟩ : s₀))
          have hmul_le : |c ⟨j, hj⟩| ≤ (1 + S) * x j := by
            have h1S : |c ⟨j, hj⟩| / x j ≤ 1 + S := hleS.trans (by linarith)
            exact (div_le_iff₀ hxj_pos).mp h1S
          have hwj : w j = c ⟨j, hj⟩ := by simp [w, hj]
          rw [abs_mul, abs_of_pos hε_pos, hwj]
          calc
            ε * |c ⟨j, hj⟩| ≤ ε * ((1 + S) * x j) :=
              mul_le_mul_of_nonneg_left hmul_le hε_pos.le
            _ = x j := by simp [ε, (show (1 + S) ≠ 0 by linarith)]
        · simp [w, hj, hx0 j]
      have hadd : IsPrimalFeasible A b (x + ε • w) := by
        refine ⟨by rw [Matrix.mulVec_add, Matrix.mulVec_smul, hxA, hAw, smul_zero, add_zero],
          fun j ↦ ?_⟩
        have hb := neg_abs_le (ε * w j)
        have hbj := hbound j
        dsimp
        linarith
      have hsub : IsPrimalFeasible A b (x - ε • w) := by
        refine ⟨by rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hxA, hAw, smul_zero, sub_zero],
          fun j ↦ ?_⟩
        have hb := le_abs_self (ε * w j)
        have hbj := hbound j
        dsimp
        linarith
      have hcombo : x = (1 - (1 / 2 : ℝ)) • (x + ε • w) + (1 / 2 : ℝ) • (x - ε • w) := by
        ext j
        simp
        ring
      have heq := ((mem_extremePoints_iff_forall_Ioo.mp hx).2
        (x + ε • w) hadd (x - ε • w) hsub (1 / 2) ⟨by norm_num, by norm_num⟩ hcombo).1
      have hw0 : w = 0 :=
        (smul_eq_zero.mp (add_eq_left.mp heq)).resolve_left hε_pos.ne'
      intro j
      have h := congrFun hw0 j.1
      simpa [w, j.2] using h
    have hspan_top : Submodule.span ℝ (Set.range A.col) = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [← Matrix.rank_eq_finrank_span_cols, hrank, Module.finrank_pi]
    obtain ⟨bset, _, hs₀b, hbspan, hblin⟩ :=
      exists_linearIndepOn_extension hs₀_lin (Set.subset_univ _)
    let s : Finset ι₂ := bset.toFinset
    have hlin : LinearIndependent ℝ (fun j : s ↦ A.col j.1) :=
      hblin.comp (fun j : s ↦ ⟨j.1, Set.mem_toFinset.mp j.2⟩) fun _ _ h ↦
        Subtype.ext (congrArg (Subtype.val : bset → ι₂) h)
    have hzero : ∀ i ∉ s, x i = 0 := fun i hi ↦ by
      apply hzero₀
      intro hi₀
      exact hi ((Set.mem_toFinset).mpr (hs₀b hi₀))
    have hs_span : Submodule.span ℝ (Set.range (fun j : s ↦ A.col j.1)) = ⊤ := by
      refine top_unique ?_
      rw [← hspan_top, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      have hj : A.col j ∈ A.col '' Set.univ := Set.mem_image_of_mem A.col (Set.mem_univ j)
      have hsp := hbspan hj
      have himg : A.col '' bset = Set.range (fun k : s ↦ A.col k.1) := by
        ext v
        simp [s]
      rwa [himg] at hsp
    have hcard : s.card = Fintype.card ι₁ := by
      rw [← Fintype.card_coe s, ← finrank_span_eq_card hlin, hs_span, finrank_top,
        Module.finrank_pi]
    have hsum : (∑ j ∈ s, x j • A.col j) = b :=
      (mulVec_eq_sum_subset_smul_col A hzero).symm.trans hxA
    exact ⟨hx0, s, hcard, hlin, hsum, hzero⟩
  · rintro ⟨hx0, s, _, hlin, hsum, hzero⟩
    exact mem_extremePoints_isPrimalFeasible_of_colBasis hx0 s hlin hsum hzero

/-- Specialization of `mem_extremePoints_isPrimalFeasible_iff` to `Fin m × Fin n` matrices. -/
theorem mem_extremePoints_isPrimalFeasible_fin_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (b : Fin m → ℝ) (hrank : A.rank = m) (x : Fin n → ℝ) :
    x ∈ ({y : Fin n → ℝ | IsPrimalFeasible A b y}).extremePoints ℝ ↔
      (∀ j, 0 ≤ x j) ∧ ∃ s : Finset (Fin n), s.card = m ∧
        LinearIndependent ℝ (fun j : s ↦ A.col j.1) ∧
        (∑ j ∈ s, x j • A.col j) = b ∧ ∀ i ∉ s, x i = 0 := by
  simpa using mem_extremePoints_isPrimalFeasible_iff b (by simpa using hrank) x

/-! ### Inequality polyhedra and slack-variable standard-form lifting -/

/-- The convex polyhedral set `{x | c ≤ B *ᵥ x ∧ 0 ≤ x}` of nonnegative vectors satisfying the
inequality system `B *ᵥ x ≥ c`. -/
def ineqGePolyhedron {ι₁ ι₂ : Type*} [Fintype ι₂] (B : Matrix ι₁ ι₂ ℝ) (c : ι₁ → ℝ) :
    Set (ι₂ → ℝ) :=
  {x | c ≤ B *ᵥ x ∧ 0 ≤ x}

/-- Definitional equality for `ineqGePolyhedron`. -/
lemma ineqGePolyhedron_def {ι₁ ι₂ : Type*} [Fintype ι₂] (B : Matrix ι₁ ι₂ ℝ) (c : ι₁ → ℝ) :
    ineqGePolyhedron B c = {x | c ≤ B *ᵥ x ∧ 0 ≤ x} :=
  rfl

/-- Membership characterization for `ineqGePolyhedron`. -/
@[simp, grind =]
lemma mem_ineqGePolyhedron_iff {ι₁ ι₂ : Type*} [Fintype ι₂]
    {B : Matrix ι₁ ι₂ ℝ} {c : ι₁ → ℝ} {x : ι₂ → ℝ} :
    x ∈ ineqGePolyhedron B c ↔ c ≤ B *ᵥ x ∧ 0 ≤ x :=
  Iff.rfl

/-- Every inequality polyhedron `ineqGePolyhedron B c` is convex. -/
theorem convex_ineqGePolyhedron {ι₁ ι₂ : Type*} [Fintype ι₂]
    (B : Matrix ι₁ ι₂ ℝ) (c : ι₁ → ℝ) :
    Convex ℝ (ineqGePolyhedron B c) := by
  intro x hx y hy a b ha hb hab
  rw [mem_ineqGePolyhedron_iff] at hx hy ⊢
  refine ⟨fun i ↦ ?_, fun j ↦ add_nonneg (mul_nonneg ha (hx.2 j)) (mul_nonneg hb (hy.2 j))⟩
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  calc
    c i = a * c i + b * c i := by rw [← add_mul, hab, one_mul]
    _ ≤ a * (B *ᵥ x) i + b * (B *ᵥ y) i :=
      add_le_add (mul_le_mul_of_nonneg_left (hx.1 i) ha) (mul_le_mul_of_nonneg_left (hy.1 i) hb)

/-- Every inequality polyhedron `ineqGePolyhedron B c` is closed in the product topology. -/
theorem isClosed_ineqGePolyhedron {ι₁ ι₂ : Type*} [Fintype ι₂]
    (B : Matrix ι₁ ι₂ ℝ) (c : ι₁ → ℝ) :
    IsClosed (ineqGePolyhedron B c) := by
  have heq : ineqGePolyhedron B c =
      (⋂ i : ι₁, {x : ι₂ → ℝ | c i ≤ (B *ᵥ x) i}) ∩
        (⋂ j : ι₂, {x : ι₂ → ℝ | 0 ≤ x j}) := by
    ext x
    simp [Pi.le_def]
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun i ↦ ?_) (isClosed_iInter fun j ↦ ?_)
  · have hcont : Continuous (fun x : ι₂ → ℝ ↦ (B *ᵥ x) i) := by
      simp only [Matrix.mulVec, dotProduct]
      fun_prop
    exact isClosed_le continuous_const hcont
  · exact isClosed_le continuous_const (continuous_apply j)

/-- The slack-augmented block matrix `(B | -I)` associated with `B : Matrix ι₁ ι₂ ℝ`. -/
noncomputable def slackMatrix {ι₁ ι₂ : Type*} (B : Matrix ι₁ ι₂ ℝ) :
    Matrix ι₁ (ι₂ ⊕ ι₁) ℝ := by
  classical
  exact Matrix.fromCols B (-1)

/-- Definitional equality for `slackMatrix`. -/
lemma slackMatrix_def {ι₁ ι₂ : Type*} [DecidableEq ι₁] (B : Matrix ι₁ ι₂ ℝ) :
    slackMatrix B = Matrix.fromCols B (-1) := by
  ext i (j | i')
  · rfl
  · simp only [slackMatrix, Matrix.fromCols_apply_inr, Matrix.neg_apply, Matrix.one_apply]
    split_ifs <;> rfl

/-- Applying `slackMatrix B` to `Sum.elim x y` computes `B *ᵥ x - y`. -/
@[simp]
theorem slackMatrix_mulVec {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (B : Matrix ι₁ ι₂ ℝ) (x : ι₂ → ℝ) (y : ι₁ → ℝ) :
    slackMatrix B *ᵥ Sum.elim x y = B *ᵥ x - y := by
  classical
  rw [slackMatrix_def, Matrix.fromCols_mulVec_sumElim, Matrix.neg_mulVec, Matrix.one_mulVec,
    sub_eq_add_neg]

/-- Action of `slackMatrix B` on an arbitrary vector `z : ι₂ ⊕ ι₁ → ℝ`. -/
theorem slackMatrix_mulVec_eq {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (B : Matrix ι₁ ι₂ ℝ) (z : ι₂ ⊕ ι₁ → ℝ) :
    slackMatrix B *ᵥ z = B *ᵥ (fun j ↦ z (.inl j)) - fun i ↦ z (.inr i) := by
  have hz : z = Sum.elim (fun j ↦ z (.inl j)) (fun i ↦ z (.inr i)) := by
    ext (j | i) <;> rfl
  conv_lhs => rw [hz]
  exact slackMatrix_mulVec B _ _

/-- The slack-augmented matrix `(B | -I)` always has full row rank `Fintype.card ι₁`. -/
theorem slackMatrix_rank_eq {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (B : Matrix ι₁ ι₂ ℝ) :
    (slackMatrix B).rank = Fintype.card ι₁ := by
  refine Matrix.mulVec_surjective_iff_rank_eq_card.mp fun y ↦ ⟨Sum.elim 0 (-y), ?_⟩
  rw [slackMatrix_mulVec, Matrix.mulVec_zero, zero_sub, neg_neg]

/-- The standard-form LP polyhedron `{z | IsPrimalFeasible (slackMatrix B) c z}` associated with
the inequality system `B *ᵥ x ≥ c, x ≥ 0`. -/
noncomputable def slackPolyhedron {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (B : Matrix ι₁ ι₂ ℝ) (c : ι₁ → ℝ) : Set (ι₂ ⊕ ι₁ → ℝ) :=
  {z | IsPrimalFeasible (slackMatrix B) c z}

/-- Definitional equality for `slackPolyhedron`. -/
lemma slackPolyhedron_def {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (B : Matrix ι₁ ι₂ ℝ) (c : ι₁ → ℝ) :
    slackPolyhedron B c = {z | IsPrimalFeasible (slackMatrix B) c z} :=
  rfl

/-- Membership characterization for `slackPolyhedron`. -/
@[simp, grind =]
lemma mem_slackPolyhedron_iff {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {B : Matrix ι₁ ι₂ ℝ} {c : ι₁ → ℝ} {z : ι₂ ⊕ ι₁ → ℝ} :
    z ∈ slackPolyhedron B c ↔ IsPrimalFeasible (slackMatrix B) c z :=
  Iff.rfl

/-- Every slack polyhedron `slackPolyhedron B c` is convex. -/
theorem convex_slackPolyhedron {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (B : Matrix ι₁ ι₂ ℝ) (c : ι₁ → ℝ) :
    Convex ℝ (slackPolyhedron B c) :=
  convex_isPrimalFeasible (slackMatrix B) c

/-- Lifting a feasible point `x ∈ ineqGePolyhedron B c` by its slack vector `B *ᵥ x - c` yields a
point of `slackPolyhedron B c`. -/
theorem elim_mem_slackPolyhedron_of_mem {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {B : Matrix ι₁ ι₂ ℝ} {c : ι₁ → ℝ} {x : ι₂ → ℝ} (hx : x ∈ ineqGePolyhedron B c) :
    Sum.elim x (B *ᵥ x - c) ∈ slackPolyhedron B c := by
  rw [mem_ineqGePolyhedron_iff] at hx
  rw [mem_slackPolyhedron_iff, isPrimalFeasible_iff]
  refine ⟨by rw [slackMatrix_mulVec]; simp, Sum.rec hx.2 fun i ↦ sub_nonneg.mpr (hx.1 i)⟩

/-- Projecting a point `z ∈ slackPolyhedron B c` onto its `ι₂`-coordinates yields a point of
`ineqGePolyhedron B c` and forces its `ι₁`-coordinates to equal `B *ᵥ x - c`. -/
theorem inl_mem_ineqGePolyhedron_of_mem_slackPolyhedron {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] {B : Matrix ι₁ ι₂ ℝ} {c : ι₁ → ℝ} {z : ι₂ ⊕ ι₁ → ℝ}
    (hz : z ∈ slackPolyhedron B c) :
    (fun j ↦ z (.inl j)) ∈ ineqGePolyhedron B c ∧
      (fun i ↦ z (.inr i)) = B *ᵥ (fun j ↦ z (.inl j)) - c := by
  rw [mem_slackPolyhedron_iff, isPrimalFeasible_iff] at hz
  have hmul : B *ᵥ (fun j ↦ z (.inl j)) - (fun i ↦ z (.inr i)) = c := by
    rw [← slackMatrix_mulVec_eq, hz.1]
  have hslack : (fun i ↦ z (.inr i)) = B *ᵥ (fun j ↦ z (.inl j)) - c := by
    ext i
    have hi := congrFun hmul i
    dsimp at hi ⊢
    linarith
  refine ⟨⟨fun i ↦ ?_, fun j ↦ hz.2 (.inl j)⟩, hslack⟩
  have hsi : 0 ≤ z (.inr i) := hz.2 (.inr i)
  have hci := congrFun hslack i
  dsimp at hci
  linarith

/-- Canonical bijection `slackPolyhedron B c ≃ ineqGePolyhedron B c` given by projecting onto the
original `ι₂`-coordinates, with inverse `x ↦ Sum.elim x (B *ᵥ x - c)`. -/
noncomputable def slackPolyhedronEquiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (B : Matrix ι₁ ι₂ ℝ) (c : ι₁ → ℝ) :
    slackPolyhedron B c ≃ ineqGePolyhedron B c where
  toFun z := ⟨fun j ↦ z.1 (.inl j), (inl_mem_ineqGePolyhedron_of_mem_slackPolyhedron z.2).1⟩
  invFun x := ⟨Sum.elim x.1 (B *ᵥ x.1 - c), elim_mem_slackPolyhedron_of_mem x.2⟩
  left_inv z := by
    ext (j | i)
    · rfl
    · have h := (inl_mem_ineqGePolyhedron_of_mem_slackPolyhedron z.2).2
      exact (congrFun h i).symm
  right_inv x := by
    ext j
    rfl

@[simp]
lemma slackPolyhedronEquiv_apply {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (B : Matrix ι₁ ι₂ ℝ) (c : ι₁ → ℝ) (z : slackPolyhedron B c) :
    (slackPolyhedronEquiv B c z : ι₂ → ℝ) = fun j ↦ z.1 (.inl j) :=
  rfl

@[simp]
lemma slackPolyhedronEquiv_symm_apply {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (B : Matrix ι₁ ι₂ ℝ) (c : ι₁ → ℝ) (x : ineqGePolyhedron B c) :
    ((slackPolyhedronEquiv B c).symm x : ι₂ ⊕ ι₁ → ℝ) = Sum.elim x.1 (B *ᵥ x.1 - c) :=
  rfl

/-- A vector `x` is an extreme point of `ineqGePolyhedron B c` if and only if its slack lift
`Sum.elim x (B *ᵥ x - c)` is an extreme point of `slackPolyhedron B c`. -/
theorem mem_extremePoints_ineqGePolyhedron_iff_slack {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] {B : Matrix ι₁ ι₂ ℝ} {c : ι₁ → ℝ} {x : ι₂ → ℝ} :
    x ∈ (ineqGePolyhedron B c).extremePoints ℝ ↔
      Sum.elim x (B *ᵥ x - c) ∈ (slackPolyhedron B c).extremePoints ℝ := by
  rw [mem_extremePoints_iff_forall_Ioo, mem_extremePoints_iff_forall_Ioo]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨elim_mem_slackPolyhedron_of_mem hx, fun z₀ hz₀ z₁ hz₁ t ht hmix ↦ ?_⟩
    obtain ⟨hx₀, hs₀⟩ := inl_mem_ineqGePolyhedron_of_mem_slackPolyhedron hz₀
    obtain ⟨hx₁, hs₁⟩ := inl_mem_ineqGePolyhedron_of_mem_slackPolyhedron hz₁
    have hmix_inl : x = (1 - t) • (fun j ↦ z₀ (.inl j)) + t • (fun j ↦ z₁ (.inl j)) := by
      ext j
      have hj := congrFun hmix (.inl j)
      simpa using hj
    obtain ⟨h0, h1⟩ := h _ hx₀ _ hx₁ t ht hmix_inl
    refine ⟨?_, ?_⟩
    · ext (j | i)
      · exact congrFun h0 j
      · have hi := congrFun hs₀ i
        rw [h0] at hi
        exact hi
    · ext (j | i)
      · exact congrFun h1 j
      · have hi := congrFun hs₁ i
        rw [h1] at hi
        exact hi
  · rintro ⟨hz, h⟩
    have hxin : x ∈ ineqGePolyhedron B c := by
      simpa using (inl_mem_ineqGePolyhedron_of_mem_slackPolyhedron hz).1
    refine ⟨hxin, fun x₀ hx₀ x₁ hx₁ t ht hmix ↦ ?_⟩
    have hmix_slack :
        Sum.elim x (B *ᵥ x - c) =
          (1 - t) • Sum.elim x₀ (B *ᵥ x₀ - c) + t • Sum.elim x₁ (B *ᵥ x₁ - c) := by
      ext (j | i)
      · exact congrFun hmix j
      · simp only [Sum.elim_inr, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
        rw [hmix, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
    obtain ⟨h0, h1⟩ :=
      h _ (elim_mem_slackPolyhedron_of_mem hx₀) _ (elim_mem_slackPolyhedron_of_mem hx₁)
        t ht hmix_slack
    exact ⟨funext fun j ↦ congrFun h0 (.inl j), funext fun j ↦ congrFun h1 (.inl j)⟩

/-! ### Nontrivial `Fin 2` non-vacuity and separation witnesses -/

section Witnesses

/-- Positive `Fin 2` witness for `mem_extremePoints_isPrimalFeasible_of_colBasis`:
`![1, 0]` is an extreme point of the probability simplex
`{x : Fin 2 → ℝ | x 0 + x 1 = 1 ∧ 0 ≤ x}`. -/
theorem exists_extremePoint_isPrimalFeasible_fin2 :
    ∃ x : Fin 2 → ℝ,
      x ∈ ({y : Fin 2 → ℝ |
        IsPrimalFeasible (Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ 1) (fun _ ↦ 1) y}).extremePoints
          ℝ := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  let x : Fin 2 → ℝ := ![1, 0]
  refine ⟨x, mem_extremePoints_isPrimalFeasible_of_colBasis ?_ {0} ?_ ?_ ?_⟩
  · intro j
    fin_cases j <;> norm_num [x]
  · rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hj0 : j = (default : ({0} : Finset (Fin 2))) :=
      Subtype.ext (Finset.mem_singleton.mp j.2)
    have h0 := congrFun hc 0
    simp only [Finset.univ_unique, Finset.sum_singleton, Pi.smul_apply, Matrix.col_apply,
      smul_eq_mul, Matrix.of_apply, mul_one, Finset.sum_apply, Pi.zero_apply] at h0
    rwa [hj0]
  · ext i
    simp [x]
  · intro i hi
    fin_cases i
    · exact False.elim (hi (Finset.mem_singleton_self 0))
    · rfl

/-- Negative `Fin 2` witness for `mem_extremePoints_isPrimalFeasible_fin_iff`:
`(1 / 2, 1 / 2)` is primal feasible on the unit simplex yet not an extreme point. -/
theorem exists_primalFeasible_not_mem_extremePoints_fin2 :
    ∃ x : Fin 2 → ℝ,
      IsPrimalFeasible (Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ 1) (fun _ ↦ 1) x ∧
        x ∉ ({y : Fin 2 → ℝ |
          IsPrimalFeasible
            (Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ 1) (fun _ ↦ 1) y}).extremePoints ℝ := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  let b : Fin 1 → ℝ := fun _ ↦ 1
  let x : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hx : IsPrimalFeasible A b x := by
    rw [isPrimalFeasible_iff]
    refine ⟨funext fun _ ↦ ?_, fun _ ↦ by norm_num⟩
    simp [A, x, Matrix.mulVec, dotProduct]
    norm_num
  have hrank : A.rank = 1 := by
    refine (Matrix.mulVec_surjective_iff_rank_eq_card.mp ?_).trans (Fintype.card_fin 1)
    intro y
    refine ⟨![y 0, 0], funext fun i ↦ ?_⟩
    fin_cases i
    simp [A, Matrix.mulVec, dotProduct]
  refine ⟨x, hx, fun hmem ↦ ?_⟩
  obtain ⟨_, s, hcard, _, _, hzero⟩ :=
    (mem_extremePoints_isPrimalFeasible_fin_iff b hrank x).mp hmem
  have h0 : (0 : Fin 2) ∈ s := by
    by_contra h0n
    have := hzero 0 h0n
    norm_num [x] at this
  have h1 : (1 : Fin 2) ∈ s := by
    by_contra h1n
    have := hzero 1 h1n
    norm_num [x] at this
  have h2 : ({0, 1} : Finset (Fin 2)) ⊆ s :=
    Finset.insert_subset_iff.mpr ⟨h0, Finset.singleton_subset_iff.mpr h1⟩
  have hle := Finset.card_le_card h2
  rw [Finset.card_pair (by decide), hcard] at hle
  omega

/-- Non-vacuity `Fin 2` witness for `mem_extremePoints_ineqGePolyhedron_iff_slack`:
`(1, 1)` is an extreme point of `{x : Fin 2 → ℝ | 1 ≤ x ∧ 0 ≤ x}` and its slack lift
`Sum.elim (fun _ ↦ 1) 0` is an extreme point of `slackPolyhedron 1 (fun _ ↦ 1)`. -/
theorem exists_extremePoint_ineqGePolyhedron_slack_fin2 :
    ∃ x : Fin 2 → ℝ,
      x ∈ (ineqGePolyhedron (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1)).extremePoints ℝ ∧
        Sum.elim x ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x - fun _ ↦ 1) ∈
          (slackPolyhedron (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1)).extremePoints ℝ := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := 1
  let c : Fin 2 → ℝ := fun _ ↦ 1
  let x : Fin 2 → ℝ := fun _ ↦ 1
  have hx : x ∈ (ineqGePolyhedron B c).extremePoints ℝ := by
    rw [mem_extremePoints_iff_forall_Ioo]
    refine ⟨⟨by simp [B, c, x], fun j ↦ by norm_num [x]⟩, fun x₀ hx₀ x₁ hx₁ t ht hmix ↦ ?_⟩
    rw [mem_ineqGePolyhedron_iff] at hx₀ hx₁
    have hcoord : ∀ j : Fin 2, x₀ j = 1 ∧ x₁ j = 1 := fun j ↦ by
      have h0 : 1 ≤ x₀ j := by simpa [B, c] using hx₀.1 j
      have h1 : 1 ≤ x₁ j := by simpa [B, c] using hx₁.1 j
      have hm : (1 - t) * x₀ j + t * x₁ j = 1 := by
        have := congrFun hmix j
        simpa [x] using this.symm
      have ht0 : 0 < 1 - t := sub_pos.mpr ht.2
      have ht1 : 0 < t := ht.1
      have hmul0 : (1 - t) * (x₀ j - 1) = 0 := by nlinarith
      have hmul1 : t * (x₁ j - 1) = 0 := by nlinarith
      exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left ht0.ne'),
        sub_eq_zero.mp ((mul_eq_zero.mp hmul1).resolve_left ht1.ne')⟩
    exact ⟨funext fun j ↦ (hcoord j).1, funext fun j ↦ (hcoord j).2⟩
  exact ⟨x, hx, mem_extremePoints_ineqGePolyhedron_iff_slack.mp hx⟩

end Witnesses

end Papers.arxiv_2607_27211
