module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Cao, Houshan Fu, "Characteristic
   quasi-polynomials of truncated arrangements", arXiv:2601.02912,
   https://arxiv.org/abs/2601.02912v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.Representable
public import PaperLib.Combinatorics.Matroid.TuttePolynomial
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Papers.arxiv_2601_02912.ElementaryDivisors

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Affine Broken Circuit Theorem and NBC Coefficient Positivity

Formalizes Stanley's broken circuit theorem for truncated integral hyperplane arrangements
$\mathcal{A}^{(B, \bm b)}$ and strict positivity of the unsigned characteristic-polynomial
coefficients $w_j(\mathcal{A}^{(B, \bm b)}) > 0$ ($r \le j \le s$) for Section 3.1 of Ying Cao
and Houshan Fu, *Characteristic quasi-polynomials of truncated arrangements* (`arXiv:2601.02912v1`,
`Manuscript.tex`, lines 875--927), together with bridges to
`intRank`, affine subspace codimension, and the quotient vector matroid `Matroid.IsNBC` predicate
in the central case, proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2601_02912

open Matrix

/-! ### 1. Real Solution Spaces, Truncated Subspaces, and Row-Span Ranks -/

/-- The real affine solution set $V(M, \bm c) = \{\bm x \in \mathbb{R}^n \mid M \bm x = \bm c\}$
of an integer linear system. -/
def realSolSet {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) (c : Fin m → ℤ) :
    Set (Fin n → ℝ) :=
  {x | M.map (Int.cast : ℤ → ℝ) *ᵥ x = fun i ↦ (c i : ℝ)}

/-- Definitional equation for `realSolSet`. -/
theorem realSolSet_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) (c : Fin m → ℤ) :
    realSolSet M c = {x | M.map (Int.cast : ℤ → ℝ) *ᵥ x = fun i ↦ (c i : ℝ)} := by rfl

/-- Membership in `realSolSet M c` is equivalent to satisfying the real linear system
$M \bm x = \bm c$. -/
@[simp, grind =]
theorem mem_realSolSet_iff {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) (c : Fin m → ℤ)
    (x : Fin n → ℝ) :
    x ∈ realSolSet M c ↔ M.map (Int.cast : ℤ → ℝ) *ᵥ x = fun i ↦ (c i : ℝ) := by rfl

/-- The affine subspace of $\mathbb{R}^n$ cut out by the integer linear system $M \bm x = \bm c$. -/
noncomputable def realSolAffineSubspace {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ)
    (c : Fin m → ℤ) : AffineSubspace ℝ (Fin n → ℝ) :=
  (AffineSubspace.mk' (fun i ↦ (c i : ℝ)) ⊥).comap
    (M.map (Int.cast : ℤ → ℝ)).mulVecLin.toAffineMap

/-- Definitional equation for `realSolAffineSubspace`. -/
theorem realSolAffineSubspace_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ)
    (c : Fin m → ℤ) :
    realSolAffineSubspace M c =
      (AffineSubspace.mk' (fun i ↦ (c i : ℝ)) ⊥).comap
        (M.map (Int.cast : ℤ → ℝ)).mulVecLin.toAffineMap := by rfl

/-- Carrier set of `realSolAffineSubspace M c` equals `realSolSet M c`. -/
@[simp, grind =]
theorem coe_realSolAffineSubspace {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) (c : Fin m → ℤ) :
    (realSolAffineSubspace M c : Set (Fin n → ℝ)) = realSolSet M c := by
  ext x; simp [realSolAffineSubspace_def, realSolSet_def, AffineSubspace.mem_mk', sub_eq_zero]

/-- Membership in `realSolAffineSubspace M c` agrees with `realSolSet M c`. -/
@[simp, grind =]
theorem mem_realSolAffineSubspace_iff {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ)
    (c : Fin m → ℤ) (x : Fin n → ℝ) :
    x ∈ realSolAffineSubspace M c ↔ M.map (Int.cast : ℤ → ℝ) *ᵥ x = fun i ↦ (c i : ℝ) := by
  rw [← SetLike.mem_coe, coe_realSolAffineSubspace, mem_realSolSet_iff]

private lemma exists_field_sol_iff_intRank_snocCol_eq (K : Type*) [Field K] [CharZero K]
    {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) (c : Fin m → ℤ) :
    (∃ x : Fin n → K, M.map (Int.cast : ℤ → K) *ᵥ x = fun i ↦ (c i : K)) ↔
      intRank (snocCol M c) = intRank M := by
  let MK : Matrix (Fin m) (Fin n) K := M.map (Int.cast : ℤ → K)
  let cK : Fin m → K := fun i ↦ (c i : K)
  let SK : Matrix (Fin m) (Fin (n + 1)) K := (snocCol M c).map (Int.cast : ℤ → K)
  have hcol_range : Set.range SK.col = insert cK (Set.range MK.col) := by
    ext v
    simp only [Set.mem_range, Set.mem_insert_iff]
    constructor
    · rintro ⟨j, rfl⟩
      refine Fin.lastCases ?_ ?_ j
      · left; ext i; simp [SK, cK, Matrix.col_apply, snocCol_apply_last]
      · intro j₀; right; refine ⟨j₀, ?_⟩
        ext i; simp [SK, MK, Matrix.col_apply, snocCol_apply_castSucc]
    · rintro (rfl | ⟨j₀, rfl⟩)
      · refine ⟨Fin.last n, ?_⟩
        ext i; simp [SK, cK, Matrix.col_apply, snocCol_apply_last]
      · refine ⟨Fin.castSucc j₀, ?_⟩
        ext i; simp [SK, MK, Matrix.col_apply, snocCol_apply_castSucc]
  rw [← intRank_eq_rank_map K (snocCol M c), ← intRank_eq_rank_map K M]
  change (∃ x : Fin n → K, MK *ᵥ x = cK) ↔ SK.rank = MK.rank
  rw [Matrix.rank_eq_finrank_span_cols SK, Matrix.rank_eq_finrank_span_cols MK, hcol_range]
  let W : Submodule K (Fin m → K) := Submodule.span K (Set.range MK.col)
  let W' : Submodule K (Fin m → K) := Submodule.span K (insert cK (Set.range MK.col))
  have hle : W ≤ W' := Submodule.span_mono (Set.subset_insert _ _)
  have hsol : (∃ x : Fin n → K, MK *ᵥ x = cK) ↔ cK ∈ W := by
    rw [show W = LinearMap.range MK.mulVecLin from (Matrix.range_mulVecLin MK).symm]
    simp [LinearMap.mem_range]
  rw [hsol]
  constructor
  · intro hc
    have heq : W' = W := le_antisymm
      (Submodule.span_le.mpr (Set.insert_subset hc (Submodule.subset_span))) hle
    exact congrArg (fun S : Submodule K (Fin m → K) ↦ Module.finrank K S) heq
  · intro hfin
    have heq : W = W' := Submodule.eq_of_le_of_finrank_eq hle hfin.symm
    rw [heq]
    exact Submodule.subset_span (Set.mem_insert _ _)

/-- Consistency of $M \bm x = \bm c$ over $\mathbb{R}$ is equivalent to the rank equality
$\mathrm{rank}[M, \bm c] = \mathrm{rank}(M)$. -/
theorem realSolSet_nonempty_iff_intRank_snocCol_eq {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℤ) (c : Fin m → ℤ) :
    (realSolSet M c).Nonempty ↔ intRank (snocCol M c) = intRank M :=
  exists_field_sol_iff_intRank_snocCol_eq ℝ M c

/-- Consistency of $M \bm x = \bm c$ over $\mathbb{R}$ is equivalent to consistency over
$\mathbb{Q}$. -/
theorem realSolSet_nonempty_iff_exists_rat_sol {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℤ) (c : Fin m → ℤ) :
    (realSolSet M c).Nonempty ↔
      ∃ x : Fin n → ℚ, M.map (Int.cast : ℤ → ℚ) *ᵥ x = fun i ↦ (c i : ℚ) := by
  rw [realSolSet_nonempty_iff_intRank_snocCol_eq,
    exists_field_sol_iff_intRank_snocCol_eq ℚ M c]

/-- When $V(M, \bm c)$ is nonempty, its affine direction has dimension $n - \mathrm{rank}(M)$. -/
theorem finrank_direction_realSolAffineSubspace {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℤ) (c : Fin m → ℤ) (hne : (realSolSet M c).Nonempty) :
    Module.finrank ℝ (realSolAffineSubspace M c).direction = n - intRank M := by
  rcases hne with ⟨x₀, hx₀⟩
  have hx₀' : x₀ ∈ realSolAffineSubspace M c := by
    rwa [mem_realSolAffineSubspace_iff, ← mem_realSolSet_iff]
  rw [mem_realSolSet_iff] at hx₀
  let L := (M.map (Int.cast : ℤ → ℝ)).mulVecLin
  have hdir : (realSolAffineSubspace M c).direction = LinearMap.ker L := by
    ext v
    rw [← AffineSubspace.vadd_mem_iff_mem_direction v hx₀', mem_realSolAffineSubspace_iff,
      vadd_eq_add, Matrix.mulVec_add, hx₀, LinearMap.mem_ker, Matrix.mulVecLin_apply,
      add_eq_right]
  have hker := LinearMap.finrank_range_add_finrank_ker L
  have hrange : Module.finrank ℝ (LinearMap.range L) = intRank M := by
    rw [Matrix.range_mulVecLin, ← Matrix.rank_eq_finrank_span_cols, intRank_eq_rank_map ℝ M]
  have hdom : Module.finrank ℝ (Fin n → ℝ) = n := Module.finrank_fin_fun ℝ
  rw [hdir]
  omega

/-- The intersection $\bigcap_{j \in J} H_j^{(B, \bm b)}$ inside $V(B, \bm b)$ for an index
subset $J \subseteq [m]$. -/
def truncSubspace {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (J : Finset (Fin m)) :
    Set (Fin n → ℝ) :=
  {x | B.map (Int.cast : ℤ → ℝ) *ᵥ x = (fun i ↦ (b i : ℝ)) ∧
    ∀ j ∈ J, ∑ k : Fin n, (A j k : ℝ) * x k = (a j : ℝ)}

/-- Definitional equation for `truncSubspace`. -/
theorem truncSubspace_def {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (J : Finset (Fin m)) :
    truncSubspace B b A a J =
      {x | B.map (Int.cast : ℤ → ℝ) *ᵥ x = (fun i ↦ (b i : ℝ)) ∧
        ∀ j ∈ J, ∑ k : Fin n, (A j k : ℝ) * x k = (a j : ℝ)} := by
  rfl

/-- Pointwise membership criterion for `truncSubspace`. -/
@[simp, grind =]
theorem mem_truncSubspace_iff {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (J : Finset (Fin m)) (x : Fin n → ℝ) :
    x ∈ truncSubspace B b A a J ↔
      B.map (Int.cast : ℤ → ℝ) *ᵥ x = (fun i ↦ (b i : ℝ)) ∧
        ∀ j ∈ J, ∑ k : Fin n, (A j k : ℝ) * x k = (a j : ℝ) := by
  rfl

/-- At $J = \emptyset$, `truncSubspace` recovers the ambient solution space $V(B, \bm b)$. -/
@[simp, grind =]
theorem truncSubspace_empty {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) :
    truncSubspace B b A a ∅ = realSolSet B b := by
  ext x; simp

/-- `truncSubspace` is antitone with respect to subset inclusion. -/
theorem truncSubspace_antitone {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) {J₁ J₂ : Finset (Fin m)}
    (hJ : J₁ ⊆ J₂) :
    truncSubspace B b A a J₂ ⊆ truncSubspace B b A a J₁ := by
  intro x hx
  rw [mem_truncSubspace_iff] at hx ⊢
  exact ⟨hx.1, fun j hj ↦ hx.2 j (hJ hj)⟩

/-- Row-stacked matrix $C_J \in \mathcal{M}_{(l + \#J) \times n}(\mathbb{Z})$ formed by $B$
followed by the rows of $A$ indexed by $J$ in increasing order. -/
def truncMatrix {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (J : Finset (Fin m)) :
    Matrix (Fin (l + J.card)) (Fin n) ℤ :=
  Matrix.of fun i k ↦
    match finSumFinEquiv.symm i with
    | Sum.inl i₁ => B i₁ k
    | Sum.inr i₂ => A (J.orderEmbOfFin rfl i₂) k

/-- Definitional equation for `truncMatrix`. -/
theorem truncMatrix_def {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (J : Finset (Fin m)) :
    truncMatrix B A J =
      Matrix.of fun i k ↦
        match finSumFinEquiv.symm i with
        | Sum.inl i₁ => B i₁ k
        | Sum.inr i₂ => A (J.orderEmbOfFin rfl i₂) k := by
  rfl

/-- Entrywise evaluation of `truncMatrix`. -/
@[simp, grind =]
theorem truncMatrix_apply {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (J : Finset (Fin m))
    (i : Fin (l + J.card)) (k : Fin n) :
    truncMatrix B A J i k =
      match finSumFinEquiv.symm i with
      | Sum.inl i₁ => B i₁ k
      | Sum.inr i₂ => A (J.orderEmbOfFin rfl i₂) k := by
  rfl

/-- Right-hand side vector $\bm c_J \in \mathbb{Z}^{l + \#J}$ paired with `truncMatrix`. -/
def truncRhs {l m : ℕ} (b : Fin l → ℤ) (a : Fin m → ℤ) (J : Finset (Fin m)) :
    Fin (l + J.card) → ℤ :=
  fun i ↦
    match finSumFinEquiv.symm i with
    | Sum.inl i₁ => b i₁
    | Sum.inr i₂ => a (J.orderEmbOfFin rfl i₂)

/-- Definitional equation for `truncRhs`. -/
theorem truncRhs_def {l m : ℕ} (b : Fin l → ℤ) (a : Fin m → ℤ) (J : Finset (Fin m)) :
    truncRhs b a J =
      fun i ↦
        match finSumFinEquiv.symm i with
        | Sum.inl i₁ => b i₁
        | Sum.inr i₂ => a (J.orderEmbOfFin rfl i₂) := by
  rfl

/-- Entrywise evaluation of `truncRhs`. -/
@[simp, grind =]
theorem truncRhs_apply {l m : ℕ} (b : Fin l → ℤ) (a : Fin m → ℤ) (J : Finset (Fin m))
    (i : Fin (l + J.card)) :
    truncRhs b a J i =
      match finSumFinEquiv.symm i with
      | Sum.inl i₁ => b i₁
      | Sum.inr i₂ => a (J.orderEmbOfFin rfl i₂) := by
  rfl

/-- Augmented matrix $\bar{C}_J = [C_J \;\; \bm c_J]$ for an index subset $J \subseteq [m]$. -/
def truncAugMatrix {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (J : Finset (Fin m)) :
    Matrix (Fin (l + J.card)) (Fin (n + 1)) ℤ :=
  snocCol (truncMatrix B A J) (truncRhs b a J)

/-- Definitional equation for `truncAugMatrix`. -/
theorem truncAugMatrix_def {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (J : Finset (Fin m)) :
    truncAugMatrix B b A a J = snocCol (truncMatrix B A J) (truncRhs b a J) := by
  rfl

/-- Entrywise evaluation of `truncAugMatrix`. -/
@[simp, grind =]
theorem truncAugMatrix_apply {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (J : Finset (Fin m))
    (i : Fin (l + J.card)) (k : Fin (n + 1)) :
    truncAugMatrix B b A a J i k = snocCol (truncMatrix B A J) (truncRhs b a J) i k := by
  rfl

/-- `truncSubspace B b A a J` coincides with `realSolSet (truncMatrix B A J) (truncRhs b a J)`. -/
theorem truncSubspace_eq_realSolSet_truncMatrix {l m n : ℕ}
    (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (J : Finset (Fin m)) :
    truncSubspace B b A a J = realSolSet (truncMatrix B A J) (truncRhs b a J) := by
  ext x
  rw [mem_truncSubspace_iff, mem_realSolSet_iff]
  constructor
  · rintro ⟨hB, hA⟩
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, truncMatrix_apply, truncRhs_apply]
    cases h : finSumFinEquiv.symm i with
    | inl i₁ =>
      have hi₁ := congrFun hB i₁
      simpa [Matrix.mulVec, dotProduct, h] using hi₁
    | inr i₂ =>
      simpa [h] using hA (J.orderEmbOfFin rfl i₂) (J.orderEmbOfFin_mem rfl i₂)
  · intro hsol
    refine ⟨?_, ?_⟩
    · ext i₁
      have hi := congrFun hsol (finSumFinEquiv (Sum.inl i₁))
      simpa [Matrix.mulVec, dotProduct, truncMatrix_apply, truncRhs_apply] using hi
    · intro j hj
      have hj_mem : j ∈ Set.range (J.orderEmbOfFin (rfl : J.card = J.card)) := by
        simp [Finset.range_orderEmbOfFin, hj]
      rcases hj_mem with ⟨i₂, rfl⟩
      have hi := congrFun hsol (finSumFinEquiv (Sum.inr i₂))
      simpa [Matrix.mulVec, dotProduct, truncMatrix_apply, truncRhs_apply] using hi

/-- The affine subspace $\bigcap_{j \in J} H_j^{(B, \bm b)} \subseteq \mathbb{R}^n$ associated to
`truncSubspace B b A a J`. -/
noncomputable def truncAffineSubspace {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ)
    (b : Fin l → ℤ) (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (J : Finset (Fin m)) :
    AffineSubspace ℝ (Fin n → ℝ) :=
  realSolAffineSubspace (truncMatrix B A J) (truncRhs b a J)

/-- Definitional equation for `truncAffineSubspace`. -/
theorem truncAffineSubspace_def {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ)
    (b : Fin l → ℤ) (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (J : Finset (Fin m)) :
    truncAffineSubspace B b A a J =
      realSolAffineSubspace (truncMatrix B A J) (truncRhs b a J) := by
  rfl

/-- Carrier set of `truncAffineSubspace` equals `truncSubspace`. -/
@[simp, grind =]
theorem coe_truncAffineSubspace {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ)
    (b : Fin l → ℤ) (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (J : Finset (Fin m)) :
    (truncAffineSubspace B b A a J : Set (Fin n → ℝ)) = truncSubspace B b A a J := by
  rw [truncAffineSubspace_def, coe_realSolAffineSubspace,
    truncSubspace_eq_realSolSet_truncMatrix]

/-- Rational row span of $B$ together with the rows of $A$ indexed by $J$. -/
def rowSpanSub {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (J : Finset (Fin m)) : Submodule ℚ (Fin n → ℚ) :=
  Submodule.span ℚ
    (Set.range (B.map (Int.cast : ℤ → ℚ)).row ∪
      ((A.map (Int.cast : ℤ → ℚ)).row '' (J : Set (Fin m))))

/-- Definitional equation for `rowSpanSub`. -/
theorem rowSpanSub_def {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (J : Finset (Fin m)) :
    rowSpanSub B A J =
      Submodule.span ℚ
        (Set.range (B.map (Int.cast : ℤ → ℚ)).row ∪
          ((A.map (Int.cast : ℤ → ℚ)).row '' (J : Set (Fin m)))) := by
  rfl

/-- Monotonicity of `rowSpanSub` in the subset $J$. -/
theorem rowSpanSub_mono {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) {J₁ J₂ : Finset (Fin m)} (hJ : J₁ ⊆ J₂) :
    rowSpanSub B A J₁ ≤ rowSpanSub B A J₂ := by
  rw [rowSpanSub_def, rowSpanSub_def]
  exact Submodule.span_mono (Set.union_subset_union_right _ (Set.image_mono hJ))

/-- Rank $r(J) = \dim_{\mathbb{Q}} \mathrm{rowSpan}(C_J)$ of the row-submatrix $C_J$. -/
noncomputable def subRank {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (J : Finset (Fin m)) : ℕ :=
  Module.finrank ℚ (rowSpanSub B A J)

/-- Definitional equation for `subRank`. -/
theorem subRank_def {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (J : Finset (Fin m)) :
    subRank B A J = Module.finrank ℚ (rowSpanSub B A J) := by
  rfl

/-- `intRank (truncMatrix B A J)` coincides with `subRank B A J`. -/
theorem intRank_truncMatrix_eq_subRank {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (J : Finset (Fin m)) :
    intRank (truncMatrix B A J) = subRank B A J := by
  rw [intRank_def, Matrix.rank_eq_finrank_span_row, subRank_def, rowSpanSub_def]
  have hset : Set.range ((truncMatrix B A J).map (Int.cast : ℤ → ℚ)).row =
      Set.range (B.map (Int.cast : ℤ → ℚ)).row ∪
        ((A.map (Int.cast : ℤ → ℚ)).row '' (J : Set (Fin m))) := by
    ext v
    simp only [Set.mem_range, Set.mem_union, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨i, rfl⟩
      cases h : finSumFinEquiv.symm i with
      | inl i₁ =>
        left; refine ⟨i₁, ?_⟩
        ext k; simp [Matrix.row_apply, truncMatrix_apply, h]
      | inr i₂ =>
        right; refine ⟨J.orderEmbOfFin rfl i₂, J.orderEmbOfFin_mem rfl i₂, ?_⟩
        ext k; simp [Matrix.row_apply, truncMatrix_apply, h]
    · rintro (⟨i₁, rfl⟩ | ⟨j, hj, rfl⟩)
      · refine ⟨finSumFinEquiv (Sum.inl i₁), ?_⟩
        ext k; simp [Matrix.row_apply, truncMatrix_apply]
      · have hj_mem : j ∈ Set.range (J.orderEmbOfFin (rfl : J.card = J.card)) := by
          simp [Finset.range_orderEmbOfFin, hj]
        rcases hj_mem with ⟨i₂, rfl⟩
        refine ⟨finSumFinEquiv (Sum.inr i₂), ?_⟩
        ext k; simp [Matrix.row_apply, truncMatrix_apply]
  rw [hset]

/-- At $J = \emptyset$, `subRank B A ∅` equals `intRank B`. -/
@[simp, grind =]
theorem subRank_empty_eq_intRank {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) :
    subRank B A ∅ = intRank B := by
  rw [subRank_def, rowSpanSub_def, intRank_def, Matrix.rank_eq_finrank_span_row]
  have hset : Set.range (B.map (Int.cast : ℤ → ℚ)).row ∪
      ((A.map (Int.cast : ℤ → ℚ)).row '' ((∅ : Finset (Fin m)) : Set (Fin m))) =
      Set.range (B.map (Int.cast : ℤ → ℚ)).row := by simp
  rw [hset]

/-- At a singleton $\{i\}$, `subRank B A {i}` equals `intRank (snocRow B (A i))`. -/
theorem subRank_singleton_eq_intRank_snocRow {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (i : Fin m) :
    subRank B A {i} = intRank (snocRow B (A i)) := by
  rw [subRank_def, rowSpanSub_def, intRank_def, Matrix.rank_eq_finrank_span_row]
  have hset : Set.range (B.map (Int.cast : ℤ → ℚ)).row ∪
      ((A.map (Int.cast : ℤ → ℚ)).row '' (({i} : Finset (Fin m)) : Set (Fin m))) =
      Set.range ((snocRow B (A i)).map (Int.cast : ℤ → ℚ)).row := by
    ext v
    simp only [Finset.coe_singleton, Set.image_singleton, Set.union_singleton, Set.mem_insert_iff,
      Set.mem_range]
    constructor
    · rintro (rfl | ⟨i₀, rfl⟩)
      · refine ⟨Fin.last l, ?_⟩
        ext k; simp [Matrix.row_apply, snocRow_apply_last]
      · refine ⟨Fin.castSucc i₀, ?_⟩
        ext k; simp [Matrix.row_apply, snocRow_apply_castSucc]
    · rintro ⟨idx, rfl⟩
      refine Fin.lastCases ?_ ?_ idx
      · left; ext k; simp [Matrix.row_apply, snocRow_apply_last]
      · intro i₀; right; refine ⟨i₀, ?_⟩
        ext k; simp [Matrix.row_apply, snocRow_apply_castSucc]
  rw [hset]

/-- `subRank` is monotone in $J$. -/
theorem subRank_mono {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) {J₁ J₂ : Finset (Fin m)} (hJ : J₁ ⊆ J₂) :
    subRank B A J₁ ≤ subRank B A J₂ :=
  Submodule.finrank_mono (rowSpanSub_mono B A hJ)

/-- `subRank B A J` is bounded above by the ambient dimension $n$. -/
theorem subRank_le_dim {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (J : Finset (Fin m)) :
    subRank B A J ≤ n := by
  rw [subRank_def]
  exact (Submodule.finrank_le (rowSpanSub B A J)).trans (by simp)

private lemma rowSpanSub_insert {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (J : Finset (Fin m)) (e : Fin m) :
    rowSpanSub B A (insert e J) =
      rowSpanSub B A J ⊔ Submodule.span ℚ {(A.map (Int.cast : ℤ → ℚ)).row e} := by
  rw [rowSpanSub_def, rowSpanSub_def, ← Submodule.span_union]
  congr 1
  ext v
  simp only [Finset.coe_insert, Set.image_insert_eq, Set.mem_union, Set.mem_range, Set.mem_image,
    Finset.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (hB | rfl | hJ)
    · exact Or.inl (Or.inl hB)
    · exact Or.inr rfl
    · exact Or.inl (Or.inr hJ)
  · rintro ((hB | hJ) | rfl)
    · exact Or.inl hB
    · exact Or.inr (Or.inr hJ)
    · exact Or.inr (Or.inl rfl)

private lemma subRank_insert_eq_of_mem {l m n : ℕ} {B : Matrix (Fin l) (Fin n) ℤ}
    {A : Matrix (Fin m) (Fin n) ℤ} {J : Finset (Fin m)} {e : Fin m}
    (hmem : (A.map (Int.cast : ℤ → ℚ)).row e ∈ rowSpanSub B A J) :
    subRank B A (insert e J) = subRank B A J := by
  have heq : rowSpanSub B A (insert e J) = rowSpanSub B A J := by
    rw [rowSpanSub_insert, sup_eq_left, Submodule.span_singleton_le_iff_mem]
    exact hmem
  rw [subRank_def, subRank_def, heq]

private lemma subRank_insert_eq_add_one_of_notMem {l m n : ℕ} {B : Matrix (Fin l) (Fin n) ℤ}
    {A : Matrix (Fin m) (Fin n) ℤ} {J : Finset (Fin m)} {e : Fin m}
    (hnot : (A.map (Int.cast : ℤ → ℚ)).row e ∉ rowSpanSub B A J) :
    subRank B A (insert e J) = subRank B A J + 1 := by
  set W := rowSpanSub B A J
  set w := (A.map (Int.cast : ℤ → ℚ)).row e
  set S := Submodule.span ℚ ({w} : Set (Fin n → ℚ))
  have hw0 : w ≠ 0 := by
    intro h0
    apply hnot
    rw [h0]
    exact W.zero_mem
  have hinf : W ⊓ S = ⊥ := by
    rw [eq_bot_iff]
    intro u hu
    rcases Submodule.mem_inf.mp hu with ⟨huW, huS⟩
    rw [Submodule.mem_span_singleton] at huS
    rcases huS with ⟨c, rfl⟩
    by_cases hc : c = 0
    · simp [hc]
    · exfalso; exact hnot (by simpa [hc] using W.smul_mem c⁻¹ huW)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq W S
  have hS : Module.finrank ℚ S = 1 := finrank_span_singleton hw0
  have hbot : Module.finrank ℚ ↥(W ⊓ S) = 0 := by rw [hinf]; simp
  rw [subRank_def, subRank_def, rowSpanSub_insert]
  change Module.finrank ℚ ↥(W ⊔ S) = Module.finrank ℚ W + 1
  omega

/-- Inserting one index increases `subRank` by at most $1$. -/
theorem subRank_insert_le {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (J : Finset (Fin m)) (e : Fin m) :
    subRank B A (insert e J) ≤ subRank B A J + 1 := by
  by_cases h : (A.map (Int.cast : ℤ → ℚ)).row e ∈ rowSpanSub B A J
  · rw [subRank_insert_eq_of_mem h]; omega
  · rw [subRank_insert_eq_add_one_of_notMem h]

/-- `subRank B A J` exceeds `subRank B A ∅` by at most $|J|$. -/
theorem subRank_le_add_card {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (J : Finset (Fin m)) :
    subRank B A J ≤ subRank B A ∅ + J.card := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert e J he ih =>
    have hle := subRank_insert_le B A J e
    rw [Finset.card_insert_of_notMem he]
    omega

/-! ### 2. Central Subsets, Circuits, Broken Circuits, NBC Sets, and Codimension One -/

/-- A subset $J \subseteq [m]$ is central in $\mathcal{A}^{(B, \bm b)}$ if the intersection
$\bigcap_{j \in J} H_j^{(B, \bm b)} = V(C_J, \bm c_J)$ is nonempty. -/
def IsCentralSubset {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (J : Finset (Fin m)) : Prop :=
  (truncSubspace B b A a J).Nonempty

/-- Definitional equation for `IsCentralSubset`. -/
theorem isCentralSubset_def {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (J : Finset (Fin m)) :
    IsCentralSubset B b A a J = (truncSubspace B b A a J).Nonempty := by rfl

/-- Unfolded characterization of `IsCentralSubset`. -/
@[simp, grind =]
theorem isCentralSubset_iff {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (J : Finset (Fin m)) :
    IsCentralSubset B b A a J ↔ (truncSubspace B b A a J).Nonempty := by rfl

/-- Centrality of $J$ is equivalent to the rank equality $\bar{r}(J) = r(J)$. -/
theorem isCentralSubset_iff_intRank_truncAugMatrix_eq {l m n : ℕ}
    (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (J : Finset (Fin m)) :
    IsCentralSubset B b A a J ↔
      intRank (truncAugMatrix B b A a J) = intRank (truncMatrix B A J) := by
  rw [isCentralSubset_iff, truncSubspace_eq_realSolSet_truncMatrix,
    realSolSet_nonempty_iff_intRank_snocCol_eq, truncAugMatrix_def]

/-- Any subset of a central subset is central. -/
theorem IsCentralSubset.subset {l m n : ℕ} {B : Matrix (Fin l) (Fin n) ℤ} {b : Fin l → ℤ}
    {A : Matrix (Fin m) (Fin n) ℤ} {a : Fin m → ℤ} {J₁ J₂ : Finset (Fin m)}
    (hJ₂ : IsCentralSubset B b A a J₂) (hsub : J₁ ⊆ J₂) :
    IsCentralSubset B b A a J₁ := by
  rw [isCentralSubset_iff] at hJ₂ ⊢
  exact hJ₂.mono (truncSubspace_antitone B b A a hsub)

/-- In the central arrangement case ($\bm b = \bm 0, \bm a = \bm 0$), every subset $J$ is
central, witnessed by $\bm 0 \in \mathbb{R}^n$. -/
theorem isCentralSubset_zero {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (J : Finset (Fin m)) :
    IsCentralSubset B 0 A 0 J := by
  rw [isCentralSubset_iff]
  refine ⟨0, ?_⟩
  rw [mem_truncSubspace_iff]
  exact ⟨by ext i; simp, fun j _ ↦ by simp⟩

/-- When $J$ is central, the affine subspace $\bigcap_{j \in J} H_j^{(B, \bm b)}$ has dimension
$n - r(J)$. -/
theorem finrank_direction_truncAffineSubspace {l m n : ℕ}
    (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) {J : Finset (Fin m)}
    (hJ : IsCentralSubset B b A a J) :
    Module.finrank ℝ (truncAffineSubspace B b A a J).direction = n - subRank B A J := by
  rw [isCentralSubset_iff, truncSubspace_eq_realSolSet_truncMatrix] at hJ
  rw [truncAffineSubspace_def, finrank_direction_realSolAffineSubspace _ _ hJ,
    intRank_truncMatrix_eq_subRank]

private lemma sum_cast_mul_linear_apply {n : ℕ} (f : (Fin n → ℚ) →ₗ[ℚ] ℚ)
    (u : Fin n → ℚ) :
    ∑ k : Fin n, (u k : ℝ) * (f (Pi.single k 1) : ℝ) = (f u : ℝ) := by
  have hu : u = ∑ k : Fin n, u k • Pi.single k 1 := by ext k; simp [Pi.single_apply]
  have hfu : f u = ∑ k : Fin n, u k * f (Pi.single k 1) := by
    conv_lhs => rw [hu]
    simp [map_sum, smul_eq_mul]
  rw [hfu]; push_cast; rfl

/-- If $V(B, \bm b)$ is nonempty and the rows of $A_I$ are linearly independent modulo
$\mathrm{rowSpan}(B)$, then $I$ is central ($\bigcap_{i \in I} H_i^{(B, \bm b)} \neq \emptyset$). -/
theorem isCentralSubset_of_subRank_eq_add_card {l m n : ℕ}
    (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ)
    (hV : IsCentralSubset B b A a ∅) {I : Finset (Fin m)}
    (hind : subRank B A I = subRank B A ∅ + I.card) :
    IsCentralSubset B b A a I := by
  induction I using Finset.induction_on with
  | empty => exact hV
  | @insert e I he ih =>
    have hcard : (insert e I).card = I.card + 1 := Finset.card_insert_of_notMem he
    have hleI := subRank_le_add_card B A I
    have hins := subRank_insert_le B A I e
    have hindI : subRank B A I = subRank B A ∅ + I.card := by omega
    have hnot : (A.map (Int.cast : ℤ → ℚ)).row e ∉ rowSpanSub B A I := by
      intro hmem; have := subRank_insert_eq_of_mem hmem; omega
    rcases (isCentralSubset_iff B b A a I).mp (ih hindI) with ⟨x₀, hx₀⟩
    rw [mem_truncSubspace_iff] at hx₀
    rcases Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance with ⟨f, hfe, hfW⟩
    have hf_zero : ∀ u ∈ rowSpanSub B A I, f u = 0 := by
      intro u hu
      have hmem : f u ∈ Submodule.map f (rowSpanSub B A I) := Submodule.mem_map_of_mem hu
      rwa [hfW, Submodule.mem_bot] at hmem
    have hfeR : (f ((A.map (Int.cast : ℤ → ℚ)).row e) : ℝ) ≠ 0 := by exact_mod_cast hfe
    let c : ℝ := ((a e : ℝ) - ∑ k : Fin n, (A e k : ℝ) * x₀ k) /
      (f ((A.map (Int.cast : ℤ → ℚ)).row e) : ℝ)
    let x : Fin n → ℝ := fun k ↦ x₀ k + c * (f (Pi.single k 1) : ℝ)
    have hdot : ∀ u : Fin n → ℚ,
        ∑ k : Fin n, (u k : ℝ) * x k =
          (∑ k : Fin n, (u k : ℝ) * x₀ k) + c * (f u : ℝ) := by
      intro u
      rw [← sum_cast_mul_linear_apply f u, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by dsimp [x]; ring
    rw [isCentralSubset_iff]
    refine ⟨x, (mem_truncSubspace_iff B b A a (insert e I) x).mpr ⟨?_, ?_⟩⟩
    · ext i
      have hiB : (B.map (Int.cast : ℤ → ℚ)).row i ∈ rowSpanSub B A I := by
        rw [rowSpanSub_def]; exact Submodule.subset_span (Set.mem_union_left _ ⟨i, rfl⟩)
      have hx₀i := congrFun hx₀.1 i
      have hd := hdot ((B.map (Int.cast : ℤ → ℚ)).row i)
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.row_apply, Rat.cast_intCast]
        at hx₀i hd ⊢
      rw [hd, hx₀i, hf_zero _ hiB]; simp
    · intro j hj
      have hd := hdot ((A.map (Int.cast : ℤ → ℚ)).row j)
      simp only [Matrix.row_apply, Matrix.map_apply, Rat.cast_intCast] at hd
      rcases Finset.mem_insert.mp hj with rfl | hjI
      · rw [hd]
        dsimp [c]
        rw [div_mul_cancel₀ _ hfeR]
        ring
      · have hjW : (A.map (Int.cast : ℤ → ℚ)).row j ∈ rowSpanSub B A I := by
          rw [rowSpanSub_def]; exact Submodule.subset_span (Set.mem_union_right _ ⟨j, hjI, rfl⟩)
        rw [hd, hx₀.2 j hjI, hf_zero _ hjW]; simp

/-- When $V(B, \bm b)$ is nonempty, $H_i^{(B, \bm b)}$ is a nonempty codimension-one affine
subspace of $V(B, \bm b)$ if and only if $r(\{i\}) = r(\emptyset) + 1$. -/
theorem isCodimOne_iff_subRank_singleton {l m n : ℕ}
    (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ)
    (hV : IsCentralSubset B b A a ∅) (i : Fin m) :
    (IsCentralSubset B b A a {i} ∧
      Module.finrank ℝ (truncAffineSubspace B b A a {i}).direction + 1 =
        Module.finrank ℝ (truncAffineSubspace B b A a ∅).direction) ↔
      subRank B A {i} = subRank B A ∅ + 1 := by
  constructor
  · rintro ⟨hi, hdim⟩
    rw [finrank_direction_truncAffineSubspace B b A a hi,
      finrank_direction_truncAffineSubspace B b A a hV] at hdim
    have hle := subRank_le_dim B A {i}
    have hmono := subRank_mono B A (Finset.empty_subset {i})
    omega
  · intro hrank
    have hi : IsCentralSubset B b A a {i} :=
      isCentralSubset_of_subRank_eq_add_card B b A a hV (by simpa using hrank)
    refine ⟨hi, ?_⟩
    rw [finrank_direction_truncAffineSubspace B b A a hi,
      finrank_direction_truncAffineSubspace B b A a hV]
    have hle := subRank_le_dim B A {i}
    omega

/-- A subset $J \subseteq [m]$ is dependent in $\mathcal{A}^{(B, \bm b)}$ if it is central and
$r(J) < r(\emptyset) + |J|$. -/
def IsDepSubset {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (J : Finset (Fin m)) : Prop :=
  IsCentralSubset B b A a J ∧ subRank B A J < subRank B A ∅ + J.card

/-- Definitional equation for `IsDepSubset`. -/
theorem isDepSubset_def {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (J : Finset (Fin m)) :
    IsDepSubset B b A a J =
      (IsCentralSubset B b A a J ∧ subRank B A J < subRank B A ∅ + J.card) := by rfl

/-- Unfolded characterization of `IsDepSubset`. -/
@[simp, grind =]
theorem isDepSubset_iff {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (J : Finset (Fin m)) :
    IsDepSubset B b A a J ↔
      IsCentralSubset B b A a J ∧ subRank B A J < subRank B A ∅ + J.card := by rfl

/-- A circuit of $\mathcal{A}^{(B, \bm b)}$ is an inclusion-minimal dependent central subset
$C \subseteq [m]$. -/
def IsCircuitSubset {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (C : Finset (Fin m)) : Prop :=
  IsDepSubset B b A a C ∧ ∀ D ⊂ C, ¬ IsDepSubset B b A a D

/-- Definitional equation for `IsCircuitSubset`. -/
theorem isCircuitSubset_def {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (C : Finset (Fin m)) :
    IsCircuitSubset B b A a C =
      (IsDepSubset B b A a C ∧ ∀ D ⊂ C, ¬ IsDepSubset B b A a D) := by rfl

/-- Unfolded characterization of `IsCircuitSubset`. -/
@[simp, grind =]
theorem isCircuitSubset_iff {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (C : Finset (Fin m)) :
    IsCircuitSubset B b A a C ↔
      IsDepSubset B b A a C ∧ ∀ D ⊂ C, ¬ IsDepSubset B b A a D := by rfl

/-- A broken circuit of $\mathcal{A}^{(B, \bm b)}$ is obtained by deleting the minimum index from
a circuit $C \subseteq [m]$. -/
def IsBrokenCircuitSubset {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (K : Finset (Fin m)) : Prop :=
  ∃ (C : Finset (Fin m)) (hC : C.Nonempty),
    IsCircuitSubset B b A a C ∧ K = C.erase (C.min' hC)

/-- Definitional equation for `IsBrokenCircuitSubset`. -/
theorem isBrokenCircuitSubset_def {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (K : Finset (Fin m)) :
    IsBrokenCircuitSubset B b A a K =
      ∃ (C : Finset (Fin m)) (hC : C.Nonempty),
        IsCircuitSubset B b A a C ∧ K = C.erase (C.min' hC) := by rfl

/-- Unfolded characterization of `IsBrokenCircuitSubset`. -/
@[simp, grind =]
theorem isBrokenCircuitSubset_iff {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (K : Finset (Fin m)) :
    IsBrokenCircuitSubset B b A a K ↔
      ∃ (C : Finset (Fin m)) (hC : C.Nonempty),
        IsCircuitSubset B b A a C ∧ K = C.erase (C.min' hC) := by rfl

/-- A central subset $I \subseteq [m]$ is an NBC (no-broken-circuit) subset of
$\mathcal{A}^{(B, \bm b)}$ if it contains no broken circuit. -/
def IsNBCSubset {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (I : Finset (Fin m)) : Prop :=
  IsCentralSubset B b A a I ∧ ∀ K, IsBrokenCircuitSubset B b A a K → ¬ K ⊆ I

/-- Definitional equation for `IsNBCSubset`. -/
theorem isNBCSubset_def {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (I : Finset (Fin m)) :
    IsNBCSubset B b A a I =
      (IsCentralSubset B b A a I ∧ ∀ K, IsBrokenCircuitSubset B b A a K → ¬ K ⊆ I) := by rfl

/-- Unfolded characterization of `IsNBCSubset`. -/
@[simp, grind =]
theorem isNBCSubset_iff {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (I : Finset (Fin m)) :
    IsNBCSubset B b A a I ↔
      IsCentralSubset B b A a I ∧ ∀ K, IsBrokenCircuitSubset B b A a K → ¬ K ⊆ I := by rfl

/-- Every subset of an NBC subset is an NBC subset. -/
theorem IsNBCSubset.subset {l m n : ℕ} {B : Matrix (Fin l) (Fin n) ℤ} {b : Fin l → ℤ}
    {A : Matrix (Fin m) (Fin n) ℤ} {a : Fin m → ℤ} {I₁ I₂ : Finset (Fin m)}
    (hI₂ : IsNBCSubset B b A a I₂) (hsub : I₁ ⊆ I₂) :
    IsNBCSubset B b A a I₁ :=
  ⟨hI₂.1.subset hsub, fun K hK hKI₁ ↦ hI₂.2 K hK (hKI₁.trans hsub)⟩

/-- Number of $k$-element NBC subsets of $\mathcal{A}^{(B, \bm b)}$. -/
noncomputable def nbcCard {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (k : ℕ) : ℕ :=
  Nat.card {I : Finset (Fin m) // IsNBCSubset B b A a I ∧ I.card = k}

/-- Definitional equation for `nbcCard`. -/
theorem nbcCard_def {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) :
    nbcCard B b A a = fun k ↦
      Nat.card {I : Finset (Fin m) // IsNBCSubset B b A a I ∧ I.card = k} := by
  rfl

/-- Applied evaluation of `nbcCard`. -/
@[simp, grind =]
theorem nbcCard_apply {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (k : ℕ) :
    nbcCard B b A a k =
      Nat.card {I : Finset (Fin m) // IsNBCSubset B b A a I ∧ I.card = k} := by
  rfl

private lemma nbcCard_eq_card_filter {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ)
    (b : Fin l → ℤ) (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (k : ℕ)
    [DecidablePred fun I : Finset (Fin m) ↦ IsNBCSubset B b A a I ∧ I.card = k] :
    nbcCard B b A a k =
      (Finset.univ.filter fun I : Finset (Fin m) ↦ IsNBCSubset B b A a I ∧ I.card = k).card := by
  rw [nbcCard_apply, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Unsigned coefficient $w_j(\mathcal{A}^{(B, \bm b)}) = \mathrm{nbcCard}(j - r(\emptyset))$
indexed by the subspace rank $j$. -/
noncomputable def whitneyNBC {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (j : ℕ) : ℕ :=
  nbcCard B b A a (j - subRank B A ∅)

/-- Definitional equation for `whitneyNBC`. -/
theorem whitneyNBC_def {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) :
    whitneyNBC B b A a = fun j ↦ nbcCard B b A a (j - subRank B A ∅) := by rfl

/-- Applied evaluation of `whitneyNBC`. -/
@[simp, grind =]
theorem whitneyNBC_apply {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (j : ℕ) :
    whitneyNBC B b A a j = nbcCard B b A a (j - subRank B A ∅) := by rfl

/-! ### 3. Affine Broken Circuit Theorem and Coefficient Extraction -/

private lemma not_isDepSubset_empty {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) :
    ¬ IsDepSubset B b A a ∅ := by
  rw [isDepSubset_iff]; rintro ⟨_, hlt⟩; simp at hlt

private lemma row_mem_rowSpanSub_erase_of_isCircuitSubset {l m n : ℕ}
    {B : Matrix (Fin l) (Fin n) ℤ} {b : Fin l → ℤ}
    {A : Matrix (Fin m) (Fin n) ℤ} {a : Fin m → ℤ}
    {C : Finset (Fin m)} (hC : IsCircuitSubset B b A a C) {e : Fin m} (he : e ∈ C) :
    (A.map (Int.cast : ℤ → ℚ)).row e ∈ rowSpanSub B A (C.erase e) := by
  have hnot_dep : ¬ IsDepSubset B b A a (C.erase e) :=
    hC.2 (C.erase e) (Finset.erase_ssubset he)
  have hcent_er : IsCentralSubset B b A a (C.erase e) :=
    hC.1.1.subset (Finset.erase_subset e C)
  have hge : subRank B A ∅ + (C.erase e).card ≤ subRank B A (C.erase e) := by
    by_contra hlt; exact hnot_dep ⟨hcent_er, Nat.lt_of_not_le hlt⟩
  have hdep : subRank B A C < subRank B A ∅ + C.card := hC.1.2
  have hcard : (C.erase e).card + 1 = C.card := Finset.card_erase_add_one he
  have hins : insert e (C.erase e) = C := Finset.insert_erase he
  by_contra hnot
  have hstep := subRank_insert_eq_add_one_of_notMem hnot
  rw [hins] at hstep
  omega

private lemma truncSubspace_insert_eq_of_isCircuitSubset {l m n : ℕ}
    {B : Matrix (Fin l) (Fin n) ℤ} {b : Fin l → ℤ}
    {A : Matrix (Fin m) (Fin n) ℤ} {a : Fin m → ℤ}
    {C J : Finset (Fin m)} (hC : IsCircuitSubset B b A a C) {e : Fin m}
    (he : e ∈ C) (hsub : C.erase e ⊆ J) :
    truncSubspace B b A a (insert e J) = truncSubspace B b A a J ∧
      subRank B A (insert e J) = subRank B A J := by
  have hrow_er := row_mem_rowSpanSub_erase_of_isCircuitSubset hC he
  have hrow_J : (A.map (Int.cast : ℤ → ℚ)).row e ∈ rowSpanSub B A J :=
    rowSpanSub_mono B A hsub hrow_er
  refine ⟨?_, subRank_insert_eq_of_mem hrow_J⟩
  apply Set.Subset.antisymm (truncSubspace_antitone B b A a (Finset.subset_insert e J))
  intro x hx
  rcases hC.1.1 with ⟨y, hy⟩
  rw [mem_truncSubspace_iff] at hx hy ⊢
  refine ⟨hx.1, fun j hj ↦ ?_⟩
  rcases Finset.mem_insert.mp hj with hje | hjJ
  · subst hje
    have hpair : ∀ w ∈ rowSpanSub B A (C.erase j),
        ∑ k : Fin n, (w k : ℝ) * x k = ∑ k : Fin n, (w k : ℝ) * y k := by
      intro w hw
      rw [rowSpanSub_def] at hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro u (⟨i, rfl⟩ | ⟨j₀, hj₀, rfl⟩)
        · have hxi := congrFun hx.1 i
          have hyi := congrFun hy.1 i
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at hxi hyi
          simpa [Matrix.row_apply] using hxi.trans hyi.symm
        · simp only [Finset.mem_coe] at hj₀
          have hxj := hx.2 j₀ (hsub hj₀)
          have hyj := hy.2 j₀ (Finset.erase_subset j C hj₀)
          simpa [Matrix.row_apply] using hxj.trans hyj.symm
      · simp
      · intro u₁ u₂ _ _ hu₁ hu₂
        simp only [Pi.add_apply, Rat.cast_add, add_mul, Finset.sum_add_distrib, hu₁, hu₂]
      · intro c u _ hu
        simp only [Pi.smul_apply, smul_eq_mul, Rat.cast_mul, mul_assoc, ← Finset.mul_sum, hu]
    have heq := hpair _ hrow_er
    simpa [Matrix.row_apply] using heq.trans (hy.2 j he)
  · exact hx.2 j hjJ

private def ClosesBC {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (J : Finset (Fin m)) (e : Fin m) : Prop :=
  ∃ (C : Finset (Fin m)) (hC : C.Nonempty),
    IsCircuitSubset B b A a C ∧ C.min' hC = e ∧ C.erase e ⊆ J

private def toggleElem {m : ℕ} (J : Finset (Fin m)) (e : Fin m) : Finset (Fin m) :=
  if e ∈ J then J.erase e else insert e J

private lemma mem_toggleElem {m : ℕ} (J : Finset (Fin m)) (e x : Fin m) :
    x ∈ toggleElem J e ↔ (x = e ∧ e ∉ J) ∨ (x ≠ e ∧ x ∈ J) := by
  dsimp [toggleElem]
  split_ifs with he
  · simp [he]
  · by_cases hx : x = e <;> simp [hx, he]

private lemma toggleElem_involutive {m : ℕ} (J : Finset (Fin m)) (e : Fin m) :
    toggleElem (toggleElem J e) e = J := by
  ext x
  by_cases hx : x = e
  · subst hx; dsimp [toggleElem]; split_ifs with h1 h2 <;> simp_all
  · simp [mem_toggleElem, hx]

private lemma toggleElem_ne_self {m : ℕ} (J : Finset (Fin m)) (e : Fin m) :
    toggleElem J e ≠ J := by
  intro h
  have hmem : e ∈ toggleElem J e ↔ e ∈ J := by rw [h]
  rw [mem_toggleElem] at hmem; tauto

private lemma neg_one_pow_card_toggleElem {m : ℕ} (J : Finset (Fin m)) (e : Fin m) :
    (-1 : ℤ) ^ (toggleElem J e).card = -((-1 : ℤ) ^ J.card) := by
  dsimp [toggleElem]
  split_ifs with he
  · rw [← Finset.card_erase_add_one he, pow_succ]; ring
  · rw [Finset.card_insert_of_notMem he, pow_succ]; ring

private lemma subRank_eq_add_card_of_isNBCSubset {l m n : ℕ}
    {B : Matrix (Fin l) (Fin n) ℤ} {b : Fin l → ℤ}
    {A : Matrix (Fin m) (Fin n) ℤ} {a : Fin m → ℤ}
    {I : Finset (Fin m)} (hI : IsNBCSubset B b A a I) :
    subRank B A I = subRank B A ∅ + I.card := by
  classical
  have hle := subRank_le_add_card B A I
  by_contra hne
  have hdepI : IsDepSubset B b A a I := ⟨hI.1, Nat.lt_of_le_of_ne hle hne⟩
  let S := I.powerset.filter (IsDepSubset B b A a)
  have hSne : S.Nonempty :=
    ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hdepI⟩⟩
  rcases Finset.exists_min_image S Finset.card hSne with ⟨C, hCS, hCmin⟩
  rcases Finset.mem_filter.mp hCS with ⟨hCI_pow, hdepC⟩
  have hCI : C ⊆ I := Finset.mem_powerset.mp hCI_pow
  have hCne : C.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; rintro rfl; exact not_isDepSubset_empty B b A a hdepC
  have hcirc : IsCircuitSubset B b A a C := by
    refine ⟨hdepC, fun D hDC hdepD ↦ ?_⟩
    have hDS : D ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hDC.subset.trans hCI), hdepD⟩
    exact Nat.not_lt.mpr (hCmin D hDS) (Finset.card_lt_card hDC)
  exact hI.2 _ ⟨C, hCne, hcirc, rfl⟩ ((Finset.erase_subset _ C).trans hCI)

/-- **Affine Broken Circuit Theorem** (Stanley): the characteristic polynomial sum over central
subsets equals the alternating NBC sum indexed by subspace rank $r(\emptyset) \le j \le r([m])$. -/
theorem sum_central_eq_sum_nbc {l m n : ℕ}
    (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ)
    [DecidablePred (IsCentralSubset B b A a)] :
    ∑ J : Finset (Fin m) with IsCentralSubset B b A a J,
      Polynomial.C ((-1 : ℤ) ^ J.card) * Polynomial.X ^ (n - subRank B A J) =
    ∑ j ∈ Finset.Icc (subRank B A ∅) (subRank B A Finset.univ),
      Polynomial.C ((-1 : ℤ) ^ (j - subRank B A ∅) *
        (nbcCard B b A a (j - subRank B A ∅) : ℤ)) *
        Polynomial.X ^ (n - j) := by
  let term : Finset (Fin m) → Polynomial ℤ := fun J ↦
    Polynomial.C ((-1 : ℤ) ^ J.card) * Polynomial.X ^ (n - subRank B A J)
  classical
  rw [Finset.filter_congr_decidable (Finset.univ : Finset (Finset (Fin m)))
    (IsCentralSubset B b A a)]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (IsCentralSubset B b A a))
    (IsNBCSubset B b A a) term]
  have hbad_zero :
      ∑ J ∈ (Finset.univ.filter (IsCentralSubset B b A a)).filter
        (fun J ↦ ¬ IsNBCSubset B b A a J), term J = 0 := by
    let Sbad := (Finset.univ.filter (IsCentralSubset B b A a)).filter
      (fun J ↦ ¬ IsNBCSubset B b A a J)
    have hcloses_ne : ∀ J ∈ Sbad, (Finset.univ.filter (ClosesBC B b A a J)).Nonempty := by
      intro J hJ
      rcases Finset.mem_filter.mp hJ with ⟨hJcent, hJnot⟩
      rw [Finset.mem_filter] at hJcent
      rw [isNBCSubset_iff, not_and_or] at hJnot
      rcases hJnot with hnc | hbc
      · exact False.elim (hnc hJcent.2)
      · push Not at hbc
        rcases hbc with ⟨K, ⟨C, hCne, hCcirc, rfl⟩, hKJ⟩
        exact ⟨C.min' hCne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, C, hCne, hCcirc, rfl, hKJ⟩⟩
    let pivot : ∀ J, J ∈ Sbad → Fin m := fun J hJ ↦
      (Finset.univ.filter (ClosesBC B b A a J)).max' (hcloses_ne J hJ)
    let g : ∀ J, J ∈ Sbad → Finset (Fin m) := fun J hJ ↦ toggleElem J (pivot J hJ)
    have hg_props : ∀ (J : Finset (Fin m)) (hJ : J ∈ Sbad),
        g J hJ ∈ Sbad ∧ subRank B A (g J hJ) = subRank B A J ∧
          ∀ hJ' : g J hJ ∈ Sbad, pivot (g J hJ) hJ' = pivot J hJ := by
      intro J hJ
      set e := pivot J hJ
      have he_mem : e ∈ Finset.univ.filter (ClosesBC B b A a J) :=
        Finset.max'_mem _ (hcloses_ne J hJ)
      rcases (Finset.mem_filter.mp he_mem).2 with ⟨C, hCne, hCcirc, hCmin, hCsub⟩
      have heC : e ∈ C := hCmin ▸ Finset.min'_mem C hCne
      have hsub_er : C.erase e ⊆ J.erase e :=
        Finset.subset_erase.mpr ⟨hCsub, Finset.notMem_erase e C⟩
      have hcl := truncSubspace_insert_eq_of_isCircuitSubset hCcirc heC hsub_er
      have hJ_pair :
          truncSubspace B b A a (toggleElem J e) = truncSubspace B b A a J ∧
            subRank B A (toggleElem J e) = subRank B A J := by
        dsimp [toggleElem]
        split_ifs with heJ
        · rw [Finset.insert_erase heJ] at hcl; exact ⟨hcl.1.symm, hcl.2.symm⟩
        · simpa [Finset.erase_eq_of_notMem heJ] using hcl
      have hCsub' : C.erase e ⊆ toggleElem J e := by
        dsimp [toggleElem]
        split_ifs with heJ
        · exact hsub_er
        · exact hCsub.trans (Finset.subset_insert e J)
      have hJcent : IsCentralSubset B b A a J :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hJ).1).2
      have hJ'cent : IsCentralSubset B b A a (toggleElem J e) := by
        rw [isCentralSubset_iff, hJ_pair.1, ← isCentralSubset_iff]; exact hJcent
      have hJ'not : ¬ IsNBCSubset B b A a (toggleElem J e) := fun hnbc ↦
        hnbc.2 (C.erase e) ⟨C, hCne, hCcirc, hCmin.symm ▸ rfl⟩ hCsub'
      have hJ'mem : toggleElem J e ∈ Sbad :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ'cent⟩, hJ'not⟩
      refine ⟨hJ'mem, hJ_pair.2, fun hJ' ↦ ?_⟩
      have he_in' : e ∈ Finset.univ.filter (ClosesBC B b A a (toggleElem J e)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, C, hCne, hCcirc, hCmin, hCsub'⟩
      have hle : e ≤ pivot (toggleElem J e) hJ' := Finset.le_max' _ e he_in'
      by_contra hne_piv
      have hlt : e < pivot (toggleElem J e) hJ' := lt_of_le_of_ne hle (Ne.symm hne_piv)
      set e' := pivot (toggleElem J e) hJ'
      have he'_in : e' ∈ Finset.univ.filter (ClosesBC B b A a (toggleElem J e)) :=
        Finset.max'_mem _ (hcloses_ne _ hJ')
      rcases (Finset.mem_filter.mp he'_in).2 with ⟨C', hC'ne, hC'circ, hC'min, hC'sub⟩
      have he_not_C' : e ∉ C' := fun heC' ↦
        not_lt_of_ge (hC'min ▸ Finset.min'_le C' e heC') hlt
      have hC'subJ : C'.erase e' ⊆ J := by
        intro x hx
        have hxe : x ≠ e := fun hxeq ↦ he_not_C' (hxeq ▸ Finset.erase_subset e' C' hx)
        rcases (mem_toggleElem J e x).mp (hC'sub hx) with ⟨rfl, _⟩ | ⟨_, hxJ⟩
        · exact False.elim (hxe rfl)
        · exact hxJ
      have he'_inJ : e' ∈ Finset.univ.filter (ClosesBC B b A a J) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, C', hC'ne, hC'circ, hC'min, hC'subJ⟩
      exact not_lt_of_ge (Finset.le_max' _ e' he'_inJ) hlt
    refine Finset.sum_involution g ?_ ?_ ?_ ?_
    · intro J hJ
      rcases hg_props J hJ with ⟨_, hrank, _⟩
      dsimp [term, g]
      rw [hrank, neg_one_pow_card_toggleElem, map_neg, neg_mul, add_neg_cancel]
    · intro J hJ _; exact toggleElem_ne_self J (pivot J hJ)
    · intro J hJ; exact (hg_props J hJ).1
    · intro J hJ
      dsimp [g]; rw [(hg_props J hJ).2.2 (hg_props J hJ).1]
      exact toggleElem_involutive J (pivot J hJ)
  rw [hbad_zero, add_zero]
  have hfilter_nbc :
      (Finset.univ.filter (IsCentralSubset B b A a)).filter (IsNBCSubset B b A a) =
        Finset.univ.filter (IsNBCSubset B b A a) := by
    ext I; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩
  rw [hfilter_nbc]
  by_cases hV : IsCentralSubset B b A a ∅
  · have hmaps : ∀ I ∈ Finset.univ.filter (IsNBCSubset B b A a),
        subRank B A I ∈ Finset.Icc (subRank B A ∅) (subRank B A Finset.univ) := by
      intro I _; rw [Finset.mem_Icc]
      exact ⟨subRank_mono B A (Finset.empty_subset I),
        subRank_mono B A (Finset.subset_univ I)⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have hfib_eq :
        (Finset.univ.filter (IsNBCSubset B b A a)).filter (fun I ↦ subRank B A I = j) =
          Finset.univ.filter (fun I ↦ IsNBCSubset B b A a I ∧ I.card = j - subRank B A ∅) := by
      ext I; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hI, hrank⟩
        have := subRank_eq_add_card_of_isNBCSubset hI; exact ⟨hI, by omega⟩
      · rintro ⟨hI, hcard⟩
        have := subRank_eq_add_card_of_isNBCSubset hI; exact ⟨hI, by omega⟩
    rw [hfib_eq]
    have hterm_eq : ∀ I ∈ Finset.univ.filter
        (fun I ↦ IsNBCSubset B b A a I ∧ I.card = j - subRank B A ∅),
        term I = Polynomial.C ((-1 : ℤ) ^ (j - subRank B A ∅)) * Polynomial.X ^ (n - j) := by
      intro I hI
      rcases (Finset.mem_filter.mp hI).2 with ⟨hInbc, hIcard⟩
      have hadd := subRank_eq_add_card_of_isNBCSubset hInbc
      have hj_eq : subRank B A I = j := by omega
      dsimp [term]; rw [hIcard, hj_eq]
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, ← nbcCard_eq_card_filter, nsmul_eq_mul,
      ← Polynomial.C_eq_natCast, ← mul_assoc, ← Polynomial.C_mul,
      mul_comm (nbcCard B b A a (j - subRank B A ∅) : ℤ)]
  · have hempty_nbc : Finset.univ.filter (IsNBCSubset B b A a) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro I _ hI; exact hV (hI.1.subset (Finset.empty_subset I))
    rw [hempty_nbc, Finset.sum_empty]
    symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hzero : nbcCard B b A a (j - subRank B A ∅) = 0 := by
      rw [nbcCard_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro I _ ⟨hI, _⟩
      exact hV (hI.1.subset (Finset.empty_subset I))
    rw [hzero]; simp

/-- Signed $(n - j)$-th coefficient of the characteristic polynomial sum equals
$(-1)^{j - r(\emptyset)} w_j(\mathcal{A}^{(B, \bm b)})$ for $r(\emptyset) \le j \le r([m])$. -/
theorem coeff_sum_central_eq_signed_nbcCard {l m n : ℕ}
    (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ)
    [DecidablePred (IsCentralSubset B b A a)]
    {j : ℕ} (hjr : subRank B A ∅ ≤ j) (hjs : j ≤ subRank B A Finset.univ) :
    (∑ J : Finset (Fin m) with IsCentralSubset B b A a J,
      Polynomial.C ((-1 : ℤ) ^ J.card) *
        Polynomial.X ^ (n - subRank B A J)).coeff (n - j) =
      (-1 : ℤ) ^ (j - subRank B A ∅) * (nbcCard B b A a (j - subRank B A ∅) : ℤ) := by
  rw [sum_central_eq_sum_nbc B b A a, ← Polynomial.lcoeff_apply, map_sum]
  have hsn : subRank B A Finset.univ ≤ n := subRank_le_dim B A Finset.univ
  have hj_mem : j ∈ Finset.Icc (subRank B A ∅) (subRank B A Finset.univ) :=
    Finset.mem_Icc.mpr ⟨hjr, hjs⟩
  rw [Finset.sum_eq_single j]
  · rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
  · intro i hi hij
    rw [Finset.mem_Icc] at hi
    have hne : n - j ≠ n - i := by omega
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, ite_eq_right hne]
  · intro hj_not; exact False.elim (hj_not hj_mem)

/-- Unsigned $(n - j)$-th coefficient extraction formula
$(-1)^{j - r(\emptyset)} [\text{coeff}_{n - j}] = w_j(\mathcal{A}^{(B, \bm b)})$ for
$r(\emptyset) \le j \le r([m])$. -/
theorem coeff_sum_central_eq_nbcCard {l m n : ℕ}
    (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ)
    [DecidablePred (IsCentralSubset B b A a)]
    {j : ℕ} (hjr : subRank B A ∅ ≤ j) (hjs : j ≤ subRank B A Finset.univ) :
    (-1 : ℤ) ^ (j - subRank B A ∅) *
      (∑ J : Finset (Fin m) with IsCentralSubset B b A a J,
        Polynomial.C ((-1 : ℤ) ^ J.card) *
          Polynomial.X ^ (n - subRank B A J)).coeff (n - j) =
      (nbcCard B b A a (j - subRank B A ∅) : ℤ) := by
  rw [coeff_sum_central_eq_signed_nbcCard B b A a hjr hjs, ← mul_assoc, ← pow_add,
    ← two_mul, Even.neg_one_pow (even_two_mul _), one_mul]

/-! ### 4. Strict Positivity of NBC Counts Under Codimension-One Hypothesis -/

private lemma exists_min_spanning_indep_subset {l m n : ℕ}
    (B : Matrix (Fin l) (Fin n) ℤ) (A : Matrix (Fin m) (Fin n) ℤ) :
    ∃ I₀ : Finset (Fin m),
      rowSpanSub B A I₀ = rowSpanSub B A Finset.univ ∧
      subRank B A I₀ = subRank B A ∅ + I₀.card ∧
      ∀ I : Finset (Fin m), rowSpanSub B A I = rowSpanSub B A Finset.univ →
        (m * m + 1) * I₀.card + (∑ i ∈ I₀, (i : ℕ)) ≤
          (m * m + 1) * I.card + (∑ i ∈ I, (i : ℕ)) := by
  let W : ℕ := m * m + 1
  let score : Finset (Fin m) → ℕ := fun I ↦ W * I.card + ∑ i ∈ I, (i : ℕ)
  have hsum_lt_W : ∀ I : Finset (Fin m), (∑ i ∈ I, (i : ℕ)) < W := by
    intro I
    have hle1 : (∑ i ∈ I, (i : ℕ)) ≤ ∑ _i ∈ I, m :=
      Finset.sum_le_sum fun i _ ↦ le_of_lt i.isLt
    have hle2 : (∑ _i ∈ I, m) ≤ m * m := by
      rw [Finset.sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right m (I.card_le_univ.trans (by simp))
    dsimp [W]; omega
  classical
  let Sspan := Finset.univ.filter fun I : Finset (Fin m) ↦
    rowSpanSub B A I = rowSpanSub B A Finset.univ
  have hSne : Sspan.Nonempty := ⟨Finset.univ, by simp [Sspan]⟩
  rcases Finset.exists_min_image Sspan score hSne with ⟨I₀, hI₀_mem, hI₀_min⟩
  have hI₀_span : rowSpanSub B A I₀ = rowSpanSub B A Finset.univ :=
    (Finset.mem_filter.mp hI₀_mem).2
  refine ⟨I₀, hI₀_span, ?_, fun I hI ↦ hI₀_min I (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI⟩)⟩
  have hle := subRank_le_add_card B A I₀
  by_contra hne
  have hlt : subRank B A I₀ < subRank B A ∅ + I₀.card := Nat.lt_of_le_of_ne hle hne
  have hex : ∃ e ∈ I₀, (A.map (Int.cast : ℤ → ℚ)).row e ∈ rowSpanSub B A (I₀.erase e) := by
    by_contra hall
    push Not at hall
    have heq_all : ∀ J : Finset (Fin m), J ⊆ I₀ → subRank B A J = subRank B A ∅ + J.card := by
      intro J
      induction J using Finset.induction_on with
      | empty => intro _; simp
      | @insert e J he ih =>
        intro hsub
        have heI₀ : e ∈ I₀ := hsub (Finset.mem_insert_self e J)
        have hJI₀ : J ⊆ I₀ := (Finset.subset_insert e J).trans hsub
        have hJ_er : J ⊆ I₀.erase e := Finset.subset_erase.mpr ⟨hJI₀, he⟩
        have hnotJ : (A.map (Int.cast : ℤ → ℚ)).row e ∉ rowSpanSub B A J := fun hmem ↦
          hall e heI₀ (rowSpanSub_mono B A hJ_er hmem)
        rw [subRank_insert_eq_add_one_of_notMem hnotJ, ih hJI₀,
          Finset.card_insert_of_notMem he]
        omega
    exact (ne_of_lt hlt) (heq_all I₀ Finset.Subset.rfl)
  rcases hex with ⟨e, heI₀, hmem_er⟩
  have hspan_er : rowSpanSub B A (I₀.erase e) = rowSpanSub B A Finset.univ := by
    have hins : insert e (I₀.erase e) = I₀ := Finset.insert_erase heI₀
    have heq : rowSpanSub B A (insert e (I₀.erase e)) = rowSpanSub B A (I₀.erase e) := by
      rw [rowSpanSub_insert, sup_eq_left, Submodule.span_singleton_le_iff_mem]
      exact hmem_er
    rw [← heq, hins, hI₀_span]
  have hmin_er := hI₀_min (I₀.erase e) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspan_er⟩)
  have hcard_er : (I₀.erase e).card + 1 = I₀.card := Finset.card_erase_add_one heI₀
  have hsum_er := hsum_lt_W (I₀.erase e)
  dsimp [score] at hmin_er
  have hmul : W * I₀.card = W * (I₀.erase e).card + W := by
    rw [← hcard_er, Nat.mul_add, Nat.mul_one]
  omega

/-- When $V(B, \bm b)$ is nonempty and every $H_i^{(B, \bm b)}$ has codimension one in
$V(B, \bm b)$, the NBC count $w_j(\mathcal{A}^{(B, \bm b)})$ is strictly positive for all
$r(\emptyset) \le j \le r([m])$. -/
theorem nbcCard_pos {l m n : ℕ}
    (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ)
    (hV : IsCentralSubset B b A a ∅)
    (hcodim : ∀ i : Fin m, subRank B A {i} = subRank B A ∅ + 1)
    {j : ℕ} (hjr : subRank B A ∅ ≤ j) (hjs : j ≤ subRank B A Finset.univ) :
    0 < nbcCard B b A a (j - subRank B A ∅) := by
  rcases exists_min_spanning_indep_subset B A with ⟨I₀, hI₀_span, hI₀_ind, hI₀_min⟩
  have hI₀_cent : IsCentralSubset B b A a I₀ :=
    isCentralSubset_of_subRank_eq_add_card B b A a hV hI₀_ind
  have hI₀_nbc : IsNBCSubset B b A a I₀ := by
    refine ⟨hI₀_cent, ?_⟩
    rintro K ⟨C, hCne, hCcirc, rfl⟩ hKI₀
    set e := C.min' hCne
    have heC : e ∈ C := Finset.min'_mem C hCne
    have he_not_I₀ : e ∉ I₀ := by
      intro heI₀
      have hCI₀ : C ⊆ I₀ := by
        rw [← Finset.insert_erase heC]; exact Finset.insert_subset heI₀ hKI₀
      have hComp : I₀ = C ∪ (I₀ \ C) := (Finset.union_sdiff_of_subset hCI₀).symm
      have hstep_sdiff : ∀ D : Finset (Fin m),
          subRank B A (C ∪ D) ≤ subRank B A C + D.card := by
        intro D
        induction D using Finset.induction_on with
        | empty => simp
        | @insert x D hx ih =>
          rw [Finset.union_insert]
          have hins := subRank_insert_le B A (C ∪ D) x
          rw [Finset.card_insert_of_notMem hx]; omega
      have hle_tot := hstep_sdiff (I₀ \ C)
      rw [← hComp] at hle_tot
      have hdepC := hCcirc.1.2
      have hcard_split : C.card + (I₀ \ C).card = I₀.card :=
        (add_comm _ _).trans (Finset.card_sdiff_add_card_eq_card hCI₀)
      omega
    have hwe_not_empty : (A.map (Int.cast : ℤ → ℚ)).row e ∉ rowSpanSub B A ∅ := by
      intro hmem
      have heq := subRank_insert_eq_of_mem hmem
      rw [Finset.insert_empty] at heq
      have h1 := hcodim e; omega
    have hwe_K : (A.map (Int.cast : ℤ → ℚ)).row e ∈ rowSpanSub B A (C.erase e) :=
      row_mem_rowSpanSub_erase_of_isCircuitSubset hCcirc heC
    classical
    let Ssub := (C.erase e).powerset.filter fun D ↦
      (A.map (Int.cast : ℤ → ℚ)).row e ∈ rowSpanSub B A D
    have hSsub_ne : Ssub.Nonempty :=
      ⟨C.erase e, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hwe_K⟩⟩
    rcases Finset.exists_min_image Ssub Finset.card hSsub_ne with ⟨D, hDmem, hDmin⟩
    rcases Finset.mem_filter.mp hDmem with ⟨hDpow, hwe_D⟩
    have hDK : D ⊆ C.erase e := Finset.mem_powerset.mp hDpow
    have hDne : D.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; rintro rfl; exact hwe_not_empty hwe_D
    rcases hDne with ⟨z, hzD⟩
    have hzK : z ∈ C.erase e := hDK hzD
    have hzI₀ : z ∈ I₀ := hKI₀ hzK
    have he_lt_z : e < z := lt_of_le_of_ne
      (Finset.min'_le C z (Finset.erase_subset e C hzK)) (Finset.mem_erase.mp hzK).1.symm
    have hwe_not_Der : (A.map (Int.cast : ℤ → ℚ)).row e ∉ rowSpanSub B A (D.erase z) := by
      intro hmem
      have hle := hDmin (D.erase z) (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr ((Finset.erase_subset z D).trans hDK), hmem⟩)
      have hlt := Finset.card_erase_lt_of_mem hzD; omega
    have hspan_Der_le : rowSpanSub B A (insert e (D.erase z)) ≤ rowSpanSub B A D := by
      rw [rowSpanSub_insert, sup_le_iff, Submodule.span_singleton_le_iff_mem]
      exact ⟨rowSpanSub_mono B A (Finset.erase_subset z D), hwe_D⟩
    have hrank_Der : subRank B A (insert e (D.erase z)) = subRank B A (D.erase z) + 1 :=
      subRank_insert_eq_add_one_of_notMem hwe_not_Der
    have hrank_D : subRank B A D ≤ subRank B A (D.erase z) + 1 := by
      conv_lhs => rw [← Finset.insert_erase hzD]
      exact subRank_insert_le B A (D.erase z) z
    have hrank_eq : subRank B A (insert e (D.erase z)) = subRank B A D := by
      have hmono := Submodule.finrank_mono hspan_Der_le
      rw [← subRank_def, ← subRank_def] at hmono
      omega
    have hspan_Der_eq : rowSpanSub B A (insert e (D.erase z)) = rowSpanSub B A D :=
      Submodule.eq_of_le_of_finrank_eq hspan_Der_le hrank_eq
    let I₁ : Finset (Fin m) := insert e (I₀.erase z)
    have hDer_sub_I₁ : insert e (D.erase z) ⊆ I₁ := by
      refine Finset.insert_subset_insert e fun x hx ↦ ?_
      rcases Finset.mem_erase.mp hx with ⟨hxz, hxD⟩
      exact Finset.mem_erase.mpr ⟨hxz, hKI₀ (hDK hxD)⟩
    have hz_in_I₁ : (A.map (Int.cast : ℤ → ℚ)).row z ∈ rowSpanSub B A I₁ := by
      have hz_in_D : (A.map (Int.cast : ℤ → ℚ)).row z ∈ rowSpanSub B A D := by
        rw [rowSpanSub_def]; exact Submodule.subset_span (Set.mem_union_right _ ⟨z, hzD, rfl⟩)
      rw [← hspan_Der_eq] at hz_in_D
      exact rowSpanSub_mono B A hDer_sub_I₁ hz_in_D
    have hI₀_le_I₁ : rowSpanSub B A I₀ ≤ rowSpanSub B A I₁ := by
      conv_lhs => rw [← Finset.insert_erase hzI₀]
      rw [rowSpanSub_insert, sup_le_iff, Submodule.span_singleton_le_iff_mem]
      exact ⟨rowSpanSub_mono B A (Finset.subset_insert e (I₀.erase z)), hz_in_I₁⟩
    have hI₁_span : rowSpanSub B A I₁ = rowSpanSub B A Finset.univ :=
      le_antisymm (rowSpanSub_mono B A (Finset.subset_univ I₁)) (hI₀_span ▸ hI₀_le_I₁)
    have hmin_I₁ := hI₀_min I₁ hI₁_span
    have he_not_er : e ∉ I₀.erase z := fun hmem ↦ he_not_I₀ (Finset.erase_subset z I₀ hmem)
    have hcard_I₁ : I₁.card = I₀.card := by
      dsimp [I₁]
      rw [Finset.card_insert_of_notMem he_not_er, Finset.card_erase_of_mem hzI₀]
      exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨z, hzI₀⟩)
    have hsum_I₁ : (∑ i ∈ I₁, (i : ℕ)) + (z : ℕ) = (e : ℕ) + ∑ i ∈ I₀, (i : ℕ) := by
      dsimp [I₁]; rw [Finset.sum_insert he_not_er, add_assoc, Finset.sum_erase_add _ _ hzI₀]
    have hez_val : (e : ℕ) < (z : ℕ) := he_lt_z
    rw [hcard_I₁] at hmin_I₁
    have hmin_sum := Nat.add_le_add_iff_left.mp hmin_I₁
    omega
  have hI₀_rank : subRank B A I₀ = subRank B A Finset.univ := by
    rw [subRank_def, subRank_def, hI₀_span]
  have hle_card : j - subRank B A ∅ ≤ I₀.card := by omega
  rcases Finset.exists_subset_card_eq hle_card with ⟨I, hII₀, hIcard⟩
  classical
  rw [nbcCard_eq_card_filter, Finset.card_pos]
  exact ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI₀_nbc.subset hII₀, hIcard⟩⟩

/-- Strict positivity of `whitneyNBC` $w_j(\mathcal{A}^{(B, \bm b)}) > 0$ for all
$r(\emptyset) \le j \le r([m])$. -/
theorem whitneyNBC_pos {l m n : ℕ}
    (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ)
    (hV : IsCentralSubset B b A a ∅)
    (hcodim : ∀ i : Fin m, subRank B A {i} = subRank B A ∅ + 1)
    {j : ℕ} (hjr : subRank B A ∅ ≤ j) (hjs : j ≤ subRank B A Finset.univ) :
    0 < whitneyNBC B b A a j :=
  nbcCard_pos B b A a hV hcodim hjr hjs

/-! ### 5. Bridge to `Matroid.IsNBC` in the Central Case -/

/-- The quotient vector matroid on $\mathrm{Fin}\, m$ over $\mathbb{Q}$ represented by the rows of
$A$ modulo $\mathrm{rowSpan}(B)$. -/
noncomputable def quotientRowMatroid {l m n : ℕ}
    (B : Matrix (Fin l) (Fin n) ℤ) (A : Matrix (Fin m) (Fin n) ℤ) : Matroid (Fin m) :=
  Matroid.vectorMatroid ℚ
    (fun i ↦ Submodule.mkQ (rowSpanSub B A ∅) ((A.map (Int.cast : ℤ → ℚ)).row i))
    Set.univ

/-- Definitional equation for `quotientRowMatroid`. -/
theorem quotientRowMatroid_def {l m n : ℕ}
    (B : Matrix (Fin l) (Fin n) ℤ) (A : Matrix (Fin m) (Fin n) ℤ) :
    quotientRowMatroid B A =
      Matroid.vectorMatroid ℚ
        (fun i ↦ Submodule.mkQ (rowSpanSub B A ∅) ((A.map (Int.cast : ℤ → ℚ)).row i))
        Set.univ := by rfl

private lemma mem_quotientRowMatroid_closure_iff {l m n : ℕ}
    (B : Matrix (Fin l) (Fin n) ℤ) (A : Matrix (Fin m) (Fin n) ℤ)
    (J : Finset (Fin m)) (e : Fin m) :
    e ∈ (quotientRowMatroid B A).closure (J : Set (Fin m)) ↔
      (A.map (Int.cast : ℤ → ℚ)).row e ∈ rowSpanSub B A J := by
  let W₀ := rowSpanSub B A ∅
  let π := Submodule.mkQ W₀
  let v : Fin m → (Fin n → ℚ) ⧸ W₀ := fun i ↦ π ((A.map (Int.cast : ℤ → ℚ)).row i)
  rw [quotientRowMatroid_def, Matroid.mem_vectorMatroid_closure_iff]
  simp only [Set.mem_univ, Set.inter_univ, true_and]
  change v e ∈ Submodule.span ℚ (v '' (J : Set (Fin m))) ↔ _
  constructor
  · intro hv
    have hmap : ∀ q ∈ Submodule.span ℚ (v '' (J : Set (Fin m))),
        ∃ u ∈ rowSpanSub B A J, π u = q := by
      intro q hq
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
      · rintro _ ⟨j, hj, rfl⟩
        refine ⟨(A.map (Int.cast : ℤ → ℚ)).row j, ?_, rfl⟩
        rw [rowSpanSub_def]; exact Submodule.subset_span (Set.mem_union_right _ ⟨j, hj, rfl⟩)
      · exact ⟨0, (rowSpanSub B A J).zero_mem, map_zero π⟩
      · rintro q₁ q₂ _ _ ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, rfl⟩
        exact ⟨u₁ + u₂, (rowSpanSub B A J).add_mem hu₁ hu₂, map_add π u₁ u₂⟩
      · rintro c q₀ _ ⟨u₀, hu₀, rfl⟩
        exact ⟨c • u₀, (rowSpanSub B A J).smul_mem c hu₀, map_smul π c u₀⟩
    rcases hmap (v e) hv with ⟨u, hu, hπu⟩
    have hker : (A.map (Int.cast : ℤ → ℚ)).row e - u ∈ W₀ := by
      rw [← Submodule.ker_mkQ W₀, LinearMap.mem_ker, map_sub, sub_eq_zero]; exact hπu.symm
    have hW₀_le : W₀ ≤ rowSpanSub B A J := rowSpanSub_mono B A (Finset.empty_subset J)
    simpa [sub_add_cancel] using (rowSpanSub B A J).add_mem (hW₀_le hker) hu
  · intro hrow
    rw [rowSpanSub_def] at hrow
    refine Submodule.span_induction (p := fun u _ ↦ π u ∈ Submodule.span ℚ (v '' (J : Set _)))
      ?_ ?_ ?_ ?_ hrow
    · rintro u₀ (⟨i, rfl⟩ | ⟨j, hj, rfl⟩)
      · have hiW₀ : (B.map (Int.cast : ℤ → ℚ)).row i ∈ W₀ := by
          rw [show W₀ = rowSpanSub B A ∅ from rfl, rowSpanSub_def]
          exact Submodule.subset_span (Set.mem_union_left _ ⟨i, rfl⟩)
        have h0 : π ((B.map (Int.cast : ℤ → ℚ)).row i) = 0 := by
          rwa [← LinearMap.mem_ker, Submodule.ker_mkQ]
        rw [h0]; exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨j, hj, rfl⟩
    · simp
    · intro u₁ u₂ _ _ h₁ h₂; rw [map_add]; exact Submodule.add_mem _ h₁ h₂
    · intro c u₀ _ h₀; rw [map_smul]; exact Submodule.smul_mem _ c h₀

private lemma quotientRowMatroid_indep_iff {l m n : ℕ}
    (B : Matrix (Fin l) (Fin n) ℤ) (A : Matrix (Fin m) (Fin n) ℤ)
    (J : Finset (Fin m)) :
    (quotientRowMatroid B A).Indep (J : Set (Fin m)) ↔
      subRank B A J = subRank B A ∅ + J.card := by
  induction J using Finset.induction_on with
  | empty => simp [quotientRowMatroid_def]
  | @insert e J he ih =>
    rw [Finset.coe_insert, Matroid.insert_indep_iff]
    have hE : (quotientRowMatroid B A).E = Set.univ := by
      rw [quotientRowMatroid_def, Matroid.vectorMatroid_ground]
    rw [hE]
    simp only [Finset.mem_coe, he, not_false_eq_true, forall_true_left, Set.mem_sdiff,
      Set.mem_univ, true_and, mem_quotientRowMatroid_closure_iff, ih,
      Finset.card_insert_of_notMem he]
    constructor
    · rintro ⟨hindJ, hnot⟩
      rw [subRank_insert_eq_add_one_of_notMem hnot, hindJ]; omega
    · intro hind_ins
      have hleJ := subRank_le_add_card B A J
      have hins := subRank_insert_le B A J e
      refine ⟨by omega, fun hmem ↦ ?_⟩
      have heq := subRank_insert_eq_of_mem hmem; omega

private lemma isDepSubset_zero_iff_matroid_dep {l m n : ℕ}
    (B : Matrix (Fin l) (Fin n) ℤ) (A : Matrix (Fin m) (Fin n) ℤ)
    (J : Finset (Fin m)) :
    IsDepSubset B 0 A 0 J ↔ (quotientRowMatroid B A).Dep (J : Set (Fin m)) := by
  have hE : (quotientRowMatroid B A).E = Set.univ := by
    rw [quotientRowMatroid_def, Matroid.vectorMatroid_ground]
  rw [isDepSubset_iff, Matroid.dep_iff, hE, quotientRowMatroid_indep_iff]
  simp only [isCentralSubset_zero, true_and, Set.subset_univ, and_true]
  have hle := subRank_le_add_card B A J; omega

private lemma isCircuitSubset_zero_iff_matroid_isCircuit {l m n : ℕ}
    (B : Matrix (Fin l) (Fin n) ℤ) (A : Matrix (Fin m) (Fin n) ℤ)
    (C : Finset (Fin m)) :
    IsCircuitSubset B 0 A 0 C ↔ (quotientRowMatroid B A).IsCircuit (C : Set (Fin m)) := by
  classical
  rw [isCircuitSubset_iff, Matroid.isCircuit_def, Minimal, isDepSubset_zero_iff_matroid_dep]
  constructor
  · rintro ⟨hdep, hmin⟩
    refine ⟨hdep, fun S hSdep hSC ↦ ?_⟩
    by_contra hnot
    have hssub : S.toFinset ⊂ C := by
      rw [Finset.ssubset_def]
      exact ⟨fun x hx ↦ hSC (Set.mem_toFinset.mp hx),
        fun hCS ↦ hnot fun x hx ↦ Set.mem_toFinset.mp (hCS hx)⟩
    refine hmin S.toFinset hssub ?_
    rw [isDepSubset_zero_iff_matroid_dep, Set.coe_toFinset]; exact hSdep
  · rintro ⟨hdep, hmin⟩
    refine ⟨hdep, fun D hDC hDdep ↦ ?_⟩
    rw [isDepSubset_zero_iff_matroid_dep] at hDdep
    exact hDC.not_subset (Finset.coe_subset.mp (hmin hDdep (Finset.coe_subset.mpr hDC.subset)))

/-- In the central case ($\bm b = \bm 0, \bm a = \bm 0$), `IsNBCSubset B 0 A 0 I` is equivalent
to `(quotientRowMatroid B A).IsNBC (I : Set (Fin m))`. -/
theorem isNBCSubset_zero_iff_matroid_isNBC {l m n : ℕ}
    (B : Matrix (Fin l) (Fin n) ℤ) (A : Matrix (Fin m) (Fin n) ℤ)
    (I : Finset (Fin m)) :
    IsNBCSubset B 0 A 0 I ↔ (quotientRowMatroid B A).IsNBC (I : Set (Fin m)) := by
  classical
  have hE : (quotientRowMatroid B A).E = Set.univ := by
    rw [quotientRowMatroid_def, Matroid.vectorMatroid_ground]
  have hbc_iff : ∀ K : Finset (Fin m),
      IsBrokenCircuitSubset B 0 A 0 K ↔
        (quotientRowMatroid B A).IsBrokenCircuit (K : Set (Fin m)) := by
    intro K
    rw [isBrokenCircuitSubset_iff, Matroid.isBrokenCircuit_def]
    constructor
    · rintro ⟨C, hCne, hCcirc, rfl⟩
      refine ⟨(C : Set (Fin m)), C.min' hCne,
        (isCircuitSubset_zero_iff_matroid_isCircuit B A C).mp hCcirc,
        ⟨Finset.min'_mem C hCne, fun x hx ↦ Finset.min'_le C x hx⟩, ?_⟩
      simp [Finset.coe_erase]
    · rintro ⟨Cset, e, hCcirc, hleast, hKeq⟩
      let C := Cset.toFinset
      have hCcoe : (C : Set (Fin m)) = Cset := Set.coe_toFinset Cset
      have heC : e ∈ C := Set.mem_toFinset.mpr hleast.1
      have hCne : C.Nonempty := ⟨e, heC⟩
      have he_min : e = C.min' hCne :=
        le_antisymm (hleast.2 (hCcoe ▸ Finset.min'_mem C hCne)) (Finset.min'_le C e heC)
      refine ⟨C, hCne,
        (isCircuitSubset_zero_iff_matroid_isCircuit B A C).mpr (hCcoe ▸ hCcirc), ?_⟩
      apply Finset.coe_injective
      rw [hKeq, Finset.coe_erase, hCcoe, ← he_min]
  rw [isNBCSubset_iff, Matroid.isNBC_def, hE]
  simp only [isCentralSubset_zero, true_and, Set.subset_univ]
  constructor
  · intro h Bset hBbc hBI
    have hKbc : IsBrokenCircuitSubset B 0 A 0 Bset.toFinset := by
      rw [hbc_iff, Set.coe_toFinset]; exact hBbc
    exact h Bset.toFinset hKbc fun x hx ↦ hBI (Set.mem_toFinset.mp hx)
  · intro h K hKbc hKI
    exact h ((hbc_iff K).mp hKbc) (Finset.coe_subset.mpr hKI)

end Papers.arxiv_2601_02912
