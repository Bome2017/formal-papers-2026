module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pietro Sittoni, Emanuele Zangrando, Angelo
   A. Casulli, Nicola Guglielmi, Francesco Tudisco, "Neural-HSS: Hierarchical Semi-Separable
   Neural PDE Solver", arXiv:2602.18248 (v1), https://arxiv.org/abs/2602.18248. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.Analysis.Matrix.Frobenius
public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Papers.arxiv_2602_18248.ClusterTree

/-!
# Core Model and Operator Definitions (`arXiv:2602.18248v1`)

Telescopic Hierarchical Semi-Separable (HSS) decompositions, Neural-HSS network evaluation and
regularized empirical loss, multi-dimensional modal-product HSS layers, Canonical Polyadic (CP)
lifting/projection operators, geometric admissibility predicates, asymptotic kernel smoothness,
and Galerkin convolution discretization matrices for *Neural-HSS: Hierarchical Semi-Separable
Neural PDE Solver* (`arXiv:2602.18248v1`), verified under standard Lean axioms.

## Main declarations

- **Telescopic HSS decomposition**: `TelescopicDecomp`, `TelescopicDecomp.castDim`,
  `TelescopicDecomp.h2OneLevelMatrix_eq`, `IsHSS`, `zero_isHSS`, and
  `exists_isHSS_nontrivial_witness`.
- **Neural-HSS layers, activations, and tensor primitives**: `leakyRelu`, `leakyReluVec`,
  `hssNetEval`, `hssNetEval_eq_prod_of_slopes_one`, `empiricalLoss`, `IsGlobalMinimizer`,
  `modalProd`, `ndimHSSLayer`, `IsNdimHSSWeights`, `cpTensor`, and `cpLiftingMap`.
- **Admissibility, asymptotic smoothness, and convolution operators**: `setMinDist`,
  `setHausdorffDist`, `IsHausdorffAdmissible`, `IsStrongAdmissible`,
  `IsAsymptoticallySmoothOn`, `convIntegralOp`, `convMatrix`, `clusterProjMatrix`, and
  `projClusterBlock`.

## Source correspondence

From `arxiv_preprint.tex`:
- `\label{def:telesc-decomp}`: `TelescopicDecomp`, `IsHSS`.
- `\label{sec:model_overview}`, `\label{def:modal_product}`, `\label{eq:ndimHSS_layer}`,
  `\label{thm:global_minima}`: `leakyRelu`, `leakyReluVec`, `hssNetEval`, `empiricalLoss`,
  `IsGlobalMinimizer`, `modalProd`, `ndimHSSLayer`, `IsNdimHSSWeights`.
- Appendix E (lifting for systems of PDEs): `cpTensor`, `cpLiftingMap`.
- `\label{def:strong_admissibility}`: `setMinDist`, `setHausdorffDist`,
  `IsHausdorffAdmissible`, `IsStrongAdmissible`.
- `\label{def:asympt_smoothness}` and `\label{prop:conv_is_hss}`:
  `IsAsymptoticallySmoothOn`, `convIntegralOp`, `convMatrix`, `clusterProjMatrix`,
  `projClusterBlock`.
-/

public section

namespace Papers.arxiv_2602_18248

open scoped Matrix Matrix.Norms.Frobenius

/-! ### 1. Telescopic HSS Decomposition -/

section TelescopicHSS

/-- Leaf-level (`L = 0`) telescopic HSS decomposition data: a dense matrix `D` equal to `A`. -/
structure TelescopicLeaf {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : Type where
  /-- Leaf-level dense block `D`. -/
  D : Matrix (Fin d) (Fin d) ℝ
  /-- Exact matrix equality `A = D`. -/
  hEq : A = D

/-- One-level telescopic HSS reconstruction and coarse-projection equations on `t`. -/
def IsTelescopicSplitStep (r : ℕ) {L d : ℕ} (t : ClusterTree (L + 1) d)
    (A : Matrix (Fin d) (Fin d) ℝ)
    (D : ∀ i : Fin (2 ^ (L + 1)), Matrix (Fin (t.leafSize i)) (Fin (t.leafSize i)) ℝ)
    (U V : ∀ i : Fin (2 ^ (L + 1)), Matrix (Fin (t.leafSize i)) (Fin r) ℝ)
    (A_coarse : Matrix (Fin (2 ^ (L + 1) * r)) (Fin (2 ^ (L + 1) * r)) ℝ) : Prop :=
  A = t.blkDiagSquare D + t.blkDiagCols r U * A_coarse * (t.blkDiagCols r V)ᵀ ∧
    A_coarse = (t.blkDiagCols r U)ᵀ * (A - t.blkDiagSquare D) * t.blkDiagCols r V

/-- Introduce `IsTelescopicSplitStep` from the reconstruction and projection equations. -/
theorem IsTelescopicSplitStep.mk {r L d : ℕ} {t : ClusterTree (L + 1) d}
    {A : Matrix (Fin d) (Fin d) ℝ}
    {D : ∀ i : Fin (2 ^ (L + 1)), Matrix (Fin (t.leafSize i)) (Fin (t.leafSize i)) ℝ}
    {U V : ∀ i : Fin (2 ^ (L + 1)), Matrix (Fin (t.leafSize i)) (Fin r) ℝ}
    {A_coarse : Matrix (Fin (2 ^ (L + 1) * r)) (Fin (2 ^ (L + 1) * r)) ℝ}
    (hRecon : A = t.blkDiagSquare D + t.blkDiagCols r U * A_coarse * (t.blkDiagCols r V)ᵀ)
    (hProj : A_coarse = (t.blkDiagCols r U)ᵀ * (A - t.blkDiagSquare D) * t.blkDiagCols r V) :
    IsTelescopicSplitStep r t A D U V A_coarse :=
  ⟨hRecon, hProj⟩

/-- Split-level (`L + 1`) telescopic HSS decomposition data on `ClusterTree.split left right`,
parameterized by the recursive coarse-matrix decomposition type family `CoarseDecomp`. -/
structure TelescopicSplit (r : ℕ) {L d₁ d₂ : ℕ} (left : ClusterTree L d₁)
    (right : ClusterTree L d₂) (A : Matrix (Fin (d₁ + d₂)) (Fin (d₁ + d₂)) ℝ)
    (CoarseDecomp : Matrix (Fin (2 ^ (L + 1) * r)) (Fin (2 ^ (L + 1) * r)) ℝ → Type) : Type where
  /-- Leaf-level diagonal blocks `D_i`. -/
  D : ∀ i : Fin (2 ^ (L + 1)),
    Matrix (Fin ((ClusterTree.split left right).leafSize i))
      (Fin ((ClusterTree.split left right).leafSize i)) ℝ
  /-- Leaf-level column generator blocks `U_i`. -/
  U : ∀ i : Fin (2 ^ (L + 1)),
    Matrix (Fin ((ClusterTree.split left right).leafSize i)) (Fin r) ℝ
  /-- Leaf-level row generator blocks `V_i`. -/
  V : ∀ i : Fin (2 ^ (L + 1)),
    Matrix (Fin ((ClusterTree.split left right).leafSize i)) (Fin r) ℝ
  /-- Coarse-level `2^(L+1) r × 2^(L+1) r` matrix `A^{(L)}`. -/
  A_coarse : Matrix (Fin (2 ^ (L + 1) * r)) (Fin (2 ^ (L + 1) * r)) ℝ
  /-- Recursive decomposition of `A_coarse` on `(ClusterTree.split left right).coarseTree r`. -/
  td_coarse : CoarseDecomp A_coarse
  /-- Combined one-level reconstruction and coarse-projection equations. -/
  hStep : IsTelescopicSplitStep r (ClusterTree.split left right) A D U V A_coarse

/-- One-level telescopic reconstruction identity `A = D + U A_coarse Vᵀ`. -/
theorem TelescopicSplit.hRecon {r L d₁ d₂ : ℕ} {left : ClusterTree L d₁}
    {right : ClusterTree L d₂} {A : Matrix (Fin (d₁ + d₂)) (Fin (d₁ + d₂)) ℝ}
    {CoarseDecomp : Matrix (Fin (2 ^ (L + 1) * r)) (Fin (2 ^ (L + 1) * r)) ℝ → Type}
    (s : TelescopicSplit r left right A CoarseDecomp) :
    A = (ClusterTree.split left right).blkDiagSquare s.D +
      (ClusterTree.split left right).blkDiagCols r s.U * s.A_coarse *
        ((ClusterTree.split left right).blkDiagCols r s.V)ᵀ :=
  s.hStep.1

/-- Coarse projection identity `A_coarse = Uᵀ (A - D) V`. -/
theorem TelescopicSplit.hProj {r L d₁ d₂ : ℕ} {left : ClusterTree L d₁}
    {right : ClusterTree L d₂} {A : Matrix (Fin (d₁ + d₂)) (Fin (d₁ + d₂)) ℝ}
    {CoarseDecomp : Matrix (Fin (2 ^ (L + 1) * r)) (Fin (2 ^ (L + 1) * r)) ℝ → Type}
    (s : TelescopicSplit r left right A CoarseDecomp) :
    s.A_coarse = ((ClusterTree.split left right).blkDiagCols r s.U)ᵀ *
      (A - (ClusterTree.split left right).blkDiagSquare s.D) *
        (ClusterTree.split left right).blkDiagCols r s.V :=
  s.hStep.2

/-- Telescopic HSS decomposition of rank `r` for a matrix `A` on a cluster tree `t`, defined by
structural recursion on tree depth `L`. -/
@[expose] def TelescopicDecomp (r : ℕ) : ∀ {L d : ℕ},
    ClusterTree L d → Matrix (Fin d) (Fin d) ℝ → Type
  | 0, _, .leaf _, A => TelescopicLeaf A
  | _ + 1, _, .split left right, A =>
    TelescopicSplit r left right A
      (TelescopicDecomp r ((ClusterTree.split left right).coarseTree r))

/-- Construct a leaf-level (`L = 0`) telescopic decomposition. -/
@[expose] def TelescopicDecomp.leaf {r d : ℕ} (A D : Matrix (Fin d) (Fin d) ℝ) (h : A = D) :
    TelescopicDecomp r (ClusterTree.leaf d) A :=
  ⟨D, h⟩

/-- Construct a split-level (`L + 1`) telescopic decomposition on `ClusterTree.split left right`. -/
@[expose] def TelescopicDecomp.split {r L d₁ d₂ : ℕ} (left : ClusterTree L d₁)
    (right : ClusterTree L d₂) (A : Matrix (Fin (d₁ + d₂)) (Fin (d₁ + d₂)) ℝ)
    (D : ∀ i : Fin (2 ^ (L + 1)),
      Matrix (Fin ((ClusterTree.split left right).leafSize i))
        (Fin ((ClusterTree.split left right).leafSize i)) ℝ)
    (U V : ∀ i : Fin (2 ^ (L + 1)),
      Matrix (Fin ((ClusterTree.split left right).leafSize i)) (Fin r) ℝ)
    (A_coarse : Matrix (Fin (2 ^ (L + 1) * r)) (Fin (2 ^ (L + 1) * r)) ℝ)
    (td_coarse : TelescopicDecomp r ((ClusterTree.split left right).coarseTree r) A_coarse)
    (hRecon : A = (ClusterTree.split left right).blkDiagSquare D +
      (ClusterTree.split left right).blkDiagCols r U * A_coarse *
        ((ClusterTree.split left right).blkDiagCols r V)ᵀ)
    (hProj : A_coarse = ((ClusterTree.split left right).blkDiagCols r U)ᵀ *
      (A - (ClusterTree.split left right).blkDiagSquare D) *
        (ClusterTree.split left right).blkDiagCols r V) :
    TelescopicDecomp r (ClusterTree.split left right) A :=
  ⟨D, U, V, A_coarse, td_coarse, IsTelescopicSplitStep.mk hRecon hProj⟩

/-- Transport a telescopic decomposition along a dimension equality `h : d₁ = d₂`. -/
def TelescopicDecomp.castDim {r L d₁ d₂ : ℕ} (h : d₁ = d₂) {t : ClusterTree L d₁}
    {A : Matrix (Fin d₁) (Fin d₁) ℝ} (td : TelescopicDecomp r t A) :
    TelescopicDecomp r (t.castDim h) (Matrix.reindex (finCongr h) (finCongr h) A) := by
  subst h; simpa using td

/-- Rewrite the split reconstruction identity in terms of `Matrix.h2OneLevelMatrix`. -/
theorem TelescopicDecomp.h2OneLevelMatrix_eq {r L d₁ d₂ : ℕ}
    (left : ClusterTree L d₁) (right : ClusterTree L d₂)
    (A : Matrix (Fin (d₁ + d₂)) (Fin (d₁ + d₂)) ℝ)
    (D : ∀ i : Fin (2 ^ (L + 1)),
      Matrix (Fin ((ClusterTree.split left right).leafSize i))
        (Fin ((ClusterTree.split left right).leafSize i)) ℝ)
    (U V : ∀ i : Fin (2 ^ (L + 1)),
      Matrix (Fin ((ClusterTree.split left right).leafSize i)) (Fin r) ℝ)
    (A_coarse : Matrix (Fin (2 ^ (L + 1) * r)) (Fin (2 ^ (L + 1) * r)) ℝ)
    (hRecon : A = (ClusterTree.split left right).blkDiagSquare D +
      (ClusterTree.split left right).blkDiagCols r U * A_coarse *
        ((ClusterTree.split left right).blkDiagCols r V)ᵀ) :
    A = Matrix.h2OneLevelMatrix ((ClusterTree.split left right).blkDiagSquare D)
      ((ClusterTree.split left right).blkDiagCols r U) A_coarse
      ((ClusterTree.split left right).blkDiagCols r V)ᵀ := hRecon

/-- Predicate stating that `A` admits a telescopic HSS decomposition of rank `r` on `t`. -/
def IsHSS (r : ℕ) {L d : ℕ} (t : ClusterTree L d) (A : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  Nonempty (TelescopicDecomp r t A)

theorem isHSS_def (r : ℕ) {L d : ℕ} (t : ClusterTree L d) (A : Matrix (Fin d) (Fin d) ℝ) :
    IsHSS r t A ↔ Nonempty (TelescopicDecomp r t A) := Iff.rfl

@[simp, grind =] theorem isHSS_iff (r : ℕ) {L d : ℕ} (t : ClusterTree L d)
    (A : Matrix (Fin d) (Fin d) ℝ) : IsHSS r t A ↔ Nonempty (TelescopicDecomp r t A) := Iff.rfl

/-- Transport `IsHSS` along a dimension equality `h : d₁ = d₂`. -/
theorem IsHSS.castDim {r L d₁ d₂ : ℕ} (h : d₁ = d₂) {t : ClusterTree L d₁}
    {A : Matrix (Fin d₁) (Fin d₁) ℝ} (hA : IsHSS r t A) :
    IsHSS r (t.castDim h) (Matrix.reindex (finCongr h) (finCongr h) A) :=
  let ⟨td⟩ := hA; ⟨td.castDim h⟩

/-- The zero matrix admits a telescopic HSS decomposition of every rank on every cluster tree. -/
theorem zero_isHSS (r : ℕ) : ∀ {L d : ℕ} (t : ClusterTree L d), IsHSS r t 0
  | 0, _, .leaf _ => ⟨TelescopicDecomp.leaf 0 0 rfl⟩
  | _ + 1, _, .split left right =>
    let ⟨tdc⟩ := zero_isHSS r ((ClusterTree.split left right).coarseTree r)
    ⟨TelescopicDecomp.split left right 0 0 0 0 0 tdc (by simp) (by simp)⟩

/-- Nontrivial `4 × 4` non-diagonal matrix witness with rank-`1` HSS decomposition on
`ClusterTree.balanced 1 2`. -/
theorem exists_isHSS_nontrivial_witness :
    ∃ A : Matrix (Fin (2 ^ 1 * 2)) (Fin (2 ^ 1 * 2)) ℝ,
      A 0 2 ≠ 0 ∧ A 2 0 ≠ 0 ∧ A 0 0 ≠ 0 ∧ IsHSS 1 (ClusterTree.balanced 1 2) A := by
  let l₀ : ClusterTree 0 (2 ^ 0 * 2) := ClusterTree.balanced 0 2
  let t₀ : ClusterTree 1 (2 ^ 0 * 2 + 2 ^ 0 * 2) := ClusterTree.split l₀ l₀
  have hleaf : ∀ i : Fin (2 ^ 1), t₀.leafSize i = 2 := fun i ↦ by
    obtain ⟨j | j, rfl⟩ := (splitLeafEquiv 0).surjective i
    · rw [ClusterTree.leafSize_split_inl, ClusterTree.leafSize_balanced]
    · rw [ClusterTree.leafSize_split_inr, ClusterTree.leafSize_balanced]
  let D : ∀ i : Fin (2 ^ 1), Matrix (Fin (t₀.leafSize i)) (Fin (t₀.leafSize i)) ℝ := fun _ ↦ 1
  let U : ∀ i : Fin (2 ^ 1), Matrix (Fin (t₀.leafSize i)) (Fin 1) ℝ :=
    fun _ ↦ Matrix.of fun a _ ↦ if a.1 = 0 then 1 else 0
  let Ac : Matrix (Fin (2 ^ 1 * 1)) (Fin (2 ^ 1 * 1)) ℝ :=
    Matrix.of fun i j ↦ if i = j then 0 else 1
  let A₀ : Matrix (Fin (2 ^ 0 * 2 + 2 ^ 0 * 2)) (Fin (2 ^ 0 * 2 + 2 ^ 0 * 2)) ℝ :=
    t₀.blkDiagSquare D + t₀.blkDiagCols 1 U * Ac * (t₀.blkDiagCols 1 U)ᵀ
  have hU : ∀ i : Fin (2 ^ 1), (U i)ᵀ * U i = 1 := fun i ↦ by
    ext a b; fin_cases a; fin_cases b
    simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    have hsum : (∑ x : Fin (t₀.leafSize i),
        (if x.1 = 0 then (1 : ℝ) else 0) * (if x.1 = 0 then 1 else 0)) =
        ∑ x : Fin 2, (if x.1 = 0 then (1 : ℝ) else 0) * (if x.1 = 0 then 1 else 0) :=
      (finCongr (hleaf i)).sum_comp fun x : Fin 2 ↦
        (if x.1 = 0 then (1 : ℝ) else 0) * (if x.1 = 0 then 1 else 0)
    rw [hsum, Fin.sum_univ_two]; norm_num
  have hUtU : (t₀.blkDiagCols 1 U)ᵀ * t₀.blkDiagCols 1 U = 1 :=
    t₀.blkDiagCols_transpose_mul_eq_one_of_isometry 1 U hU
  have hProj : Ac = (t₀.blkDiagCols 1 U)ᵀ * (A₀ - t₀.blkDiagSquare D) * t₀.blkDiagCols 1 U := by
    dsimp [A₀]; rw [add_sub_cancel_left, Matrix.mul_assoc, Matrix.mul_assoc, hUtU, Matrix.mul_one,
      ← Matrix.mul_assoc, hUtU, Matrix.one_mul]
  have htdc : TelescopicDecomp 1 (t₀.coarseTree 1) Ac :=
    (ClusterTree.coarseTree_zero l₀ l₀ 1).symm ▸ TelescopicDecomp.leaf Ac Ac rfl
  have htd : TelescopicDecomp 1 t₀ A₀ :=
    TelescopicDecomp.split l₀ l₀ A₀ D U U Ac htdc rfl hProj
  have hprod : ∀ i j : Fin (2 ^ 1), ∀ a : Fin (t₀.leafSize i), ∀ b : Fin (t₀.leafSize j),
      (t₀.blkDiagCols 1 U * Ac * (t₀.blkDiagCols 1 U)ᵀ)
        (t₀.indexEquiv.symm ⟨i, a⟩) (t₀.indexEquiv.symm ⟨j, b⟩) =
        U i a 0 * Ac ((ClusterTree.coarseLeafEquiv 1 1).symm ⟨i, 0⟩)
          ((ClusterTree.coarseLeafEquiv 1 1).symm ⟨j, 0⟩) * U j b 0 := fun i j a b ↦ by
    rw [Matrix.mul_apply, ← (ClusterTree.coarseLeafEquiv 1 1).symm.sum_comp,
      ← Finset.univ_sigma_univ, Finset.sum_sigma, Fintype.sum_eq_single j]
    · rw [Finset.sum_eq_single 0]
      · rw [Matrix.mul_apply, ← (ClusterTree.coarseLeafEquiv 1 1).symm.sum_comp,
          ← Finset.univ_sigma_univ, Finset.sum_sigma, Fintype.sum_eq_single i]
        · rw [Finset.sum_eq_single 0]
          · simp [t₀.blkDiagCols_apply_symm]
          · intro x _ hx; exact absurd (Fin.eq_zero x) hx
          · intro h; exact absurd (Finset.mem_univ 0) h
        · intro k hk; exact Finset.sum_eq_zero fun _ _ ↦ by
            rw [t₀.blkDiagCols_apply_ne 1 U (by simpa using hk.symm), zero_mul]
      · intro x _ hx; exact absurd (Fin.eq_zero x) hx
      · intro h; exact absurd (Finset.mem_univ 0) h
    · intro k hk; exact Finset.sum_eq_zero fun _ _ ↦ by
        rw [Matrix.transpose_apply, t₀.blkDiagCols_apply_ne 1 U (by simpa using hk.symm), mul_zero]
  let iL : Fin (2 ^ 1) := splitLeafEquiv 0 (.inl 0)
  let iR : Fin (2 ^ 1) := splitLeafEquiv 0 (.inr 0)
  have hiLR : iL ≠ iR := fun h ↦ by cases (splitLeafEquiv 0).injective h
  let z0 : Fin (l₀.leafSize 0) := Fin.cast (ClusterTree.leafSize_balanced 0 2 0).symm 0
  let zL : Fin (t₀.leafSize iL) := Fin.cast (ClusterTree.leafSize_split_inl l₀ l₀ 0).symm z0
  let zR : Fin (t₀.leafSize iR) := Fin.cast (ClusterTree.leafSize_split_inr l₀ l₀ 0).symm z0
  have hl0 : l₀.indexEquiv.symm ⟨0, z0⟩ = 0 :=
    (ClusterTree.indexEquiv_symm_balanced_zero 2 0 z0).trans (by ext; rfl)
  have hp0 : t₀.indexEquiv.symm ⟨iL, zL⟩ = 0 := by
    rw [show t₀.indexEquiv.symm ⟨iL, zL⟩ = finSumFinEquiv (.inl (l₀.indexEquiv.symm ⟨0, z0⟩)) from
      ClusterTree.indexEquiv_symm_split_inl l₀ l₀ 0 z0, hl0]
    rfl
  have hp2 : t₀.indexEquiv.symm ⟨iR, zR⟩ = 2 := by
    rw [show t₀.indexEquiv.symm ⟨iR, zR⟩ = finSumFinEquiv (.inr (l₀.indexEquiv.symm ⟨0, z0⟩)) from
      ClusterTree.indexEquiv_symm_split_inr l₀ l₀ 0 z0, hl0]
    rfl
  have hc_ne :
      (ClusterTree.coarseLeafEquiv 1 1).symm ⟨iL, 0⟩ ≠
        (ClusterTree.coarseLeafEquiv 1 1).symm ⟨iR, 0⟩ :=
    fun h ↦ hiLR (congrArg Sigma.fst ((ClusterTree.coarseLeafEquiv 1 1).symm.injective h))
  let hdim : 2 ^ 0 * 2 + 2 ^ 0 * 2 = 2 ^ 1 * 2 := (twoPowMul 0 2).symm
  let A : Matrix (Fin (2 ^ 1 * 2)) (Fin (2 ^ 1 * 2)) ℝ :=
    Matrix.reindex (finCongr hdim) (finCongr hdim) A₀
  have hbal : t₀.castDim hdim = ClusterTree.balanced 1 2 := (ClusterTree.balanced_succ 0 2).symm
  refine ⟨A, ?_, ?_, ?_, hbal ▸ ⟨htd.castDim hdim⟩⟩
  · have hA02 : A 0 2 = A₀ 0 2 := rfl
    rw [hA02]; dsimp only [A₀]; rw [Matrix.add_apply, ← hp0, ← hp2,
      t₀.blkDiagSquare_apply_ne D (by simpa using hiLR), zero_add, hprod]
    simp [U, Ac, zL, zR, z0, hc_ne]
  · have hA20 : A 2 0 = A₀ 2 0 := rfl
    rw [hA20]; dsimp only [A₀]; rw [Matrix.add_apply, ← hp2, ← hp0,
      t₀.blkDiagSquare_apply_ne D (by simpa using hiLR.symm), zero_add, hprod]
    simp [U, Ac, zL, zR, z0, hc_ne.symm]
  · have hA00 : A 0 0 = A₀ 0 0 := rfl
    rw [hA00]; dsimp only [A₀]; rw [Matrix.add_apply, ← hp0,
      t₀.blkDiagSquare_apply_symm, hprod]
    simp [D, U, Ac, zL, z0]

end TelescopicHSS

/-! ### 2. Neural-HSS Layers, LeakyReLU, Modal Product, and Lifting -/

section NeuralHSS

/-- Scalar LeakyReLU activation with negative-part slope `α`. -/
noncomputable def leakyRelu (α x : ℝ) : ℝ := if 0 ≤ x then x else α * x

theorem leakyRelu_def : leakyRelu = fun α x ↦ if 0 ≤ x then x else α * x := by rfl

theorem leakyRelu_apply (α x : ℝ) : leakyRelu α x = if 0 ≤ x then x else α * x := by rfl

@[simp, grind =] theorem leakyRelu_one (x : ℝ) : leakyRelu 1 x = x := by simp [leakyRelu_apply]

theorem leakyRelu_zero (α : ℝ) : leakyRelu α 0 = 0 := by simp [leakyRelu_apply]

@[simp, grind =] theorem leakyRelu_apply_nonneg (α : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    leakyRelu α x = x := by rw [leakyRelu_apply, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

@[simp, grind =] theorem leakyRelu_apply_neg (α : ℝ) {x : ℝ} (hx : x < 0) :
    leakyRelu α x = α * x := by
  rw [leakyRelu_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hx)]

theorem leakyRelu_eq_max_add_min (α x : ℝ) : leakyRelu α x = max 0 x + α * min 0 x := by
  rw [leakyRelu_apply]; split_ifs with hx
  · rw [max_eq_right hx, min_eq_left hx, mul_zero, add_zero]
  · have hlt := lt_of_not_ge hx; rw [max_eq_left hlt.le, min_eq_right hlt.le, zero_add]

/-- Scalar `leakyRelu α` is continuous on `ℝ`. -/
theorem continuous_leakyRelu (α : ℝ) : Continuous (leakyRelu α) := by
  rw [show leakyRelu α = fun x ↦ max 0 x + α * min 0 x from funext (leakyRelu_eq_max_add_min α)]
  exact (continuous_const.max continuous_id).add
    (continuous_const.mul (continuous_const.min continuous_id))

/-- Entrywise LeakyReLU activation on `Fin d → ℝ`, delegating to `NeuralNetwork.multidimAct`. -/
noncomputable def leakyReluVec (α : ℝ) {d : ℕ} (x : Fin d → ℝ) : Fin d → ℝ :=
  NeuralNetwork.multidimAct (leakyRelu α) x

theorem leakyReluVec_def (α : ℝ) {d : ℕ} :
    leakyReluVec α (d := d) = NeuralNetwork.multidimAct (leakyRelu α) := by rfl

@[simp, grind =] theorem leakyReluVec_apply (α : ℝ) {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    leakyReluVec α x i = leakyRelu α (x i) := by rfl

@[simp, grind =] theorem leakyReluVec_one {d : ℕ} (x : Fin d → ℝ) :
    leakyReluVec 1 x = x := by ext i; simp

@[simp, grind =] theorem leakyReluVec_zero (α : ℝ) {d : ℕ} :
    leakyReluVec α (0 : Fin d → ℝ) = 0 := by ext i; simp

/-- Entrywise `leakyReluVec α` is continuous on `Fin d → ℝ`. -/
theorem continuous_leakyReluVec (α : ℝ) {d : ℕ} : Continuous (leakyReluVec α (d := d)) := by
  rw [leakyReluVec_def]; exact NeuralNetwork.continuous_multidimAct (continuous_leakyRelu α)

/-- Forward evaluation of an `ℓ`-layer Neural-HSS network `H_ℓ ∘ ... ∘ H_1` where
`H_i(z) = LeakyReLU_{α_i}(W_i z)`. -/
noncomputable def hssNetEval {d : ℕ} : {ℓ : ℕ} →
    (Fin ℓ → Matrix (Fin d) (Fin d) ℝ) → (Fin ℓ → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)
  | 0, _, _, x => x
  | _ + 1, W, α, x =>
    hssNetEval (Fin.tail W) (Fin.tail α) (leakyReluVec (α 0) (W 0 *ᵥ x))

@[simp, grind =] theorem hssNetEval_zero {d : ℕ} (W : Fin 0 → Matrix (Fin d) (Fin d) ℝ)
    (α : Fin 0 → ℝ) (x : Fin d → ℝ) : hssNetEval W α x = x := by rfl

@[simp, grind =] theorem hssNetEval_succ {d ℓ : ℕ}
    (W : Fin (ℓ + 1) → Matrix (Fin d) (Fin d) ℝ) (α : Fin (ℓ + 1) → ℝ) (x : Fin d → ℝ) :
    hssNetEval W α x =
      hssNetEval (Fin.tail W) (Fin.tail α) (leakyReluVec (α 0) (W 0 *ᵥ x)) := by rfl

/-- When all activation slopes equal `1`, `hssNetEval` collapses to multiplication by the reverse
matrix product `W_{ℓ-1} * ... * W_0`. -/
theorem hssNetEval_eq_prod_of_slopes_one {d : ℕ} :
    {ℓ : ℕ} → (W : Fin ℓ → Matrix (Fin d) (Fin d) ℝ) → (x : Fin d → ℝ) →
      hssNetEval W (fun _ ↦ 1) x = (List.ofFn W).reverse.prod *ᵥ x
  | 0, _, _ => by simp
  | ℓ + 1, W, x => by
    have htail : Fin.tail (fun _ : Fin (ℓ + 1) ↦ (1 : ℝ)) = fun _ ↦ 1 := rfl
    rw [hssNetEval_succ, leakyReluVec_one, htail, hssNetEval_eq_prod_of_slopes_one (Fin.tail W),
      List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton,
      Matrix.mulVec_mulVec]
    rfl

/-- Regularized empirical loss `∑_i ‖N_θ(b_i) - u_i‖_2^2 + (λ / 2) ∑_i (α_i - 1)^2`. -/
noncomputable def empiricalLoss {d N ℓ : ℕ} (lam : ℝ) (b u : Fin N → Fin d → ℝ)
    (W : Fin ℓ → Matrix (Fin d) (Fin d) ℝ) (α : Fin ℓ → ℝ) : ℝ :=
  (∑ i : Fin N, ∑ j : Fin d, (hssNetEval W α (b i) j - u i j) ^ 2) +
    (lam / 2) * ∑ i : Fin ℓ, (α i - 1) ^ 2

theorem empiricalLoss_def {d N ℓ : ℕ} (lam : ℝ) (b u : Fin N → Fin d → ℝ)
    (W : Fin ℓ → Matrix (Fin d) (Fin d) ℝ) (α : Fin ℓ → ℝ) :
    empiricalLoss lam b u W α =
      (∑ i : Fin N, ∑ j : Fin d, (hssNetEval W α (b i) j - u i j) ^ 2) +
        (lam / 2) * ∑ i : Fin ℓ, (α i - 1) ^ 2 := by rfl

/-- For nonnegative regularization parameter `0 ≤ lam`, `empiricalLoss` is nonnegative. -/
theorem empiricalLoss_nonneg {d N ℓ : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (b u : Fin N → Fin d → ℝ)
    (W : Fin ℓ → Matrix (Fin d) (Fin d) ℝ) (α : Fin ℓ → ℝ) :
    0 ≤ empiricalLoss lam b u W α := by
  rw [empiricalLoss_def]
  refine add_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (mul_nonneg (div_nonneg hlam (by norm_num)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Global minimizer predicate for the HSS-constrained empirical risk `empiricalLoss`. -/
def IsGlobalMinimizer {L d N ℓ : ℕ} (t : ClusterTree L d) (r : Fin ℓ → ℕ) (lam : ℝ)
    (b u : Fin N → Fin d → ℝ) (W : Fin ℓ → Matrix (Fin d) (Fin d) ℝ) (α : Fin ℓ → ℝ) : Prop :=
  (∀ i : Fin ℓ, IsHSS (r i) t (W i)) ∧
    ∀ (W' : Fin ℓ → Matrix (Fin d) (Fin d) ℝ) (α' : Fin ℓ → ℝ),
      (∀ i : Fin ℓ, IsHSS (r i) t (W' i)) →
      empiricalLoss lam b u W α ≤ empiricalLoss lam b u W' α'

theorem isGlobalMinimizer_def {L d N ℓ : ℕ} (t : ClusterTree L d) (r : Fin ℓ → ℕ) (lam : ℝ)
    (b u : Fin N → Fin d → ℝ) (W : Fin ℓ → Matrix (Fin d) (Fin d) ℝ) (α : Fin ℓ → ℝ) :
    IsGlobalMinimizer t r lam b u W α ↔
      (∀ i : Fin ℓ, IsHSS (r i) t (W i)) ∧
        ∀ (W' : Fin ℓ → Matrix (Fin d) (Fin d) ℝ) (α' : Fin ℓ → ℝ),
          (∀ i : Fin ℓ, IsHSS (r i) t (W' i)) →
          empiricalLoss lam b u W α ≤ empiricalLoss lam b u W' α' := Iff.rfl

@[simp, grind =] theorem isGlobalMinimizer_iff {L d N ℓ : ℕ} (t : ClusterTree L d)
    (r : Fin ℓ → ℕ) (lam : ℝ) (b u : Fin N → Fin d → ℝ)
    (W : Fin ℓ → Matrix (Fin d) (Fin d) ℝ) (α : Fin ℓ → ℝ) :
    IsGlobalMinimizer t r lam b u W α ↔
      (∀ i : Fin ℓ, IsHSS (r i) t (W i)) ∧
        ∀ (W' : Fin ℓ → Matrix (Fin d) (Fin d) ℝ) (α' : Fin ℓ → ℝ),
          (∀ i : Fin ℓ, IsHSS (r i) t (W' i)) →
          empiricalLoss lam b u W α ≤ empiricalLoss lam b u W' α' := Iff.rfl

/-- Mode-`k` matrix-tensor product, delegating directly to `Matrix.modeProd`. -/
abbrev modalProd {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} (k : ι) {m : ℕ}
    (M : Matrix (Fin m) (Fin (n k)) ℝ) (G : ((d : ι) → Fin (n d)) → ℝ) :
    ((d : ι) → Fin (Function.update n k m d)) → ℝ := Matrix.modeProd k M G

/-- Evaluation of an `m`-dimensional HSS layer `∑ k, Z ×_1 W_{k,1} ... ×_m W_{k,m}` via
`Matrix.multilinearContract`. -/
noncomputable def ndimHSSLayer {m d rOut : ℕ}
    (W : Fin rOut → Fin m → Matrix (Fin d) (Fin d) ℝ) (Z : (Fin m → Fin d) → ℝ) :
    (Fin m → Fin d) → ℝ :=
  ∑ k : Fin rOut, Matrix.multilinearContract (W k) Z

theorem ndimHSSLayer_def {m d rOut : ℕ} (W : Fin rOut → Fin m → Matrix (Fin d) (Fin d) ℝ)
    (Z : (Fin m → Fin d) → ℝ) :
    ndimHSSLayer W Z = ∑ k : Fin rOut, Matrix.multilinearContract (W k) Z := by rfl

@[simp, grind =] theorem ndimHSSLayer_apply {m d rOut : ℕ}
    (W : Fin rOut → Fin m → Matrix (Fin d) (Fin d) ℝ) (Z : (Fin m → Fin d) → ℝ)
    (idx : Fin m → Fin d) :
    ndimHSSLayer W Z idx = ∑ k : Fin rOut, Matrix.multilinearContract (W k) Z idx := by
  simp [ndimHSSLayer_def]

/-- Predicate asserting that every factor matrix `W k j` in an `m`-dimensional HSS layer has
rank-`r k j` HSS structure on `t`. -/
def IsNdimHSSWeights {L m d rOut : ℕ} (t : ClusterTree L d) (r : Fin rOut → Fin m → ℕ)
    (W : Fin rOut → Fin m → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ k j, IsHSS (r k j) t (W k j)

theorem isNdimHSSWeights_def {L m d rOut : ℕ} (t : ClusterTree L d) (r : Fin rOut → Fin m → ℕ)
    (W : Fin rOut → Fin m → Matrix (Fin d) (Fin d) ℝ) :
    IsNdimHSSWeights t r W ↔ ∀ k j, IsHSS (r k j) t (W k j) := Iff.rfl

@[simp, grind =] theorem isNdimHSSWeights_iff {L m d rOut : ℕ} (t : ClusterTree L d)
    (r : Fin rOut → Fin m → ℕ) (W : Fin rOut → Fin m → Matrix (Fin d) (Fin d) ℝ) :
    IsNdimHSSWeights t r W ↔ ∀ k j, IsHSS (r k j) t (W k j) := Iff.rfl

/-- Canonical Polyadic (CP) kernel tensor `∑ i, c_i (⊗_j u_{i,j}) ⊗ (⊗_j v_{i,j})`. -/
noncomputable def cpTensor {m M r : ℕ} {d : Fin m → ℕ} {D : Fin M → ℕ} (c : Fin r → ℝ)
    (u : Fin r → (j : Fin m) → Fin (d j) → ℝ)
    (v : Fin r → (j : Fin M) → Fin (D j) → ℝ)
    (α : (j : Fin m) → Fin (d j)) (β : (j : Fin M) → Fin (D j)) : ℝ :=
  ∑ i : Fin r, c i * Matrix.outerProd (u i) α * Matrix.outerProd (v i) β

theorem cpTensor_def {m M r : ℕ} {d : Fin m → ℕ} {D : Fin M → ℕ} (c : Fin r → ℝ)
    (u : Fin r → (j : Fin m) → Fin (d j) → ℝ)
    (v : Fin r → (j : Fin M) → Fin (D j) → ℝ) :
    cpTensor c u v = fun α β ↦
      ∑ i : Fin r, c i * Matrix.outerProd (u i) α * Matrix.outerProd (v i) β := by rfl

/-- Low-rank CP linear tensor lifting/projection map between multi-mode tensor spaces. -/
noncomputable def cpLiftingMap {m M r : ℕ} {d : Fin m → ℕ} {D : Fin M → ℕ} (c : Fin r → ℝ)
    (u : Fin r → (j : Fin m) → Fin (d j) → ℝ)
    (v : Fin r → (j : Fin M) → Fin (D j) → ℝ)
    (Z : ((j : Fin M) → Fin (D j)) → ℝ) (α : (j : Fin m) → Fin (d j)) : ℝ :=
  ∑ β : (j : Fin M) → Fin (D j), cpTensor c u v α β * Z β

theorem cpLiftingMap_def {m M r : ℕ} {d : Fin m → ℕ} {D : Fin M → ℕ} (c : Fin r → ℝ)
    (u : Fin r → (j : Fin m) → Fin (d j) → ℝ)
    (v : Fin r → (j : Fin M) → Fin (D j) → ℝ) (Z : ((j : Fin M) → Fin (D j)) → ℝ) :
    cpLiftingMap c u v Z =
      fun α ↦ ∑ β : (j : Fin M) → Fin (D j), cpTensor c u v α β * Z β := by rfl

@[simp, grind =] theorem cpLiftingMap_apply {m M r : ℕ} {d : Fin m → ℕ} {D : Fin M → ℕ}
    (c : Fin r → ℝ) (u : Fin r → (j : Fin m) → Fin (d j) → ℝ)
    (v : Fin r → (j : Fin M) → Fin (D j) → ℝ) (Z : ((j : Fin M) → Fin (D j)) → ℝ)
    (α : (j : Fin m) → Fin (d j)) :
    cpLiftingMap c u v Z α =
      ∑ β : (j : Fin M) → Fin (D j), cpTensor c u v α β * Z β := by rfl

end NeuralHSS

/-! ### 3. Admissibility, Asymptotic Smoothness, and Convolution Operators -/

section AdmissibilityAndKernel

/-- Minimum metric distance `inf_{x ∈ X, y ∈ Y} dist x y` between sets `X` and `Y`. -/
noncomputable def setMinDist {E : Type*} [PseudoMetricSpace E] (X Y : Set E) : ℝ :=
  sInf (Set.image2 dist X Y)

theorem setMinDist_def {E : Type*} [PseudoMetricSpace E] (X Y : Set E) :
    setMinDist X Y = sInf (Set.image2 dist X Y) := by rfl

/-- Minimum set distance `setMinDist X Y` is always nonnegative. -/
theorem setMinDist_nonneg {E : Type*} [PseudoMetricSpace E] (X Y : Set E) :
    0 ≤ setMinDist X Y := by
  rw [setMinDist_def]; exact Real.sInf_nonneg fun _ ⟨_, _, _, _, h⟩ ↦ h ▸ dist_nonneg

/-- Symmetric Hausdorff distance `max (sup_{x ∈ X} infDist x Y) (sup_{y ∈ Y} infDist y X)`. -/
noncomputable def setHausdorffDist {E : Type*} [PseudoMetricSpace E] (X Y : Set E) : ℝ :=
  max (sSup ((fun x ↦ Metric.infDist x Y) '' X)) (sSup ((fun y ↦ Metric.infDist y X) '' Y))

theorem setHausdorffDist_def {E : Type*} [PseudoMetricSpace E] (X Y : Set E) :
    setHausdorffDist X Y =
      max (sSup ((fun x ↦ Metric.infDist x Y) '' X))
        (sSup ((fun y ↦ Metric.infDist y X) '' Y)) := by rfl

/-- Literal Hausdorff-based admissibility predicate printed in the source definition. -/
def IsHausdorffAdmissible {E : Type*} [PseudoMetricSpace E] (η : ℝ) (X Y : Set E) : Prop :=
  X.Nonempty ∧ Y.Nonempty ∧ Bornology.IsBounded X ∧ Bornology.IsBounded Y ∧
    max (Metric.diam X) (Metric.diam Y) ≤ η * setHausdorffDist X Y

theorem isHausdorffAdmissible_def {E : Type*} [PseudoMetricSpace E] (η : ℝ) (X Y : Set E) :
    IsHausdorffAdmissible η X Y ↔
      X.Nonempty ∧ Y.Nonempty ∧ Bornology.IsBounded X ∧ Bornology.IsBounded Y ∧
        max (Metric.diam X) (Metric.diam Y) ≤ η * setHausdorffDist X Y := Iff.rfl

@[simp, grind =] theorem isHausdorffAdmissible_iff {E : Type*} [PseudoMetricSpace E]
    (η : ℝ) (X Y : Set E) :
    IsHausdorffAdmissible η X Y ↔
      X.Nonempty ∧ Y.Nonempty ∧ Bornology.IsBounded X ∧ Bornology.IsBounded Y ∧
        max (Metric.diam X) (Metric.diam Y) ≤ η * setHausdorffDist X Y := Iff.rfl

/-- Standard `η`-strong admissibility condition `max (diam X) (diam Y) ≤ η * setMinDist X Y`
for nonempty bounded sets `X` and `Y` (Hackbusch 2015, Definition 4.9). -/
def IsStrongAdmissible {E : Type*} [PseudoMetricSpace E] (η : ℝ) (X Y : Set E) : Prop :=
  X.Nonempty ∧ Y.Nonempty ∧ Bornology.IsBounded X ∧ Bornology.IsBounded Y ∧
    max (Metric.diam X) (Metric.diam Y) ≤ η * setMinDist X Y

theorem isStrongAdmissible_def {E : Type*} [PseudoMetricSpace E] (η : ℝ) (X Y : Set E) :
    IsStrongAdmissible η X Y ↔
      X.Nonempty ∧ Y.Nonempty ∧ Bornology.IsBounded X ∧ Bornology.IsBounded Y ∧
        max (Metric.diam X) (Metric.diam Y) ≤ η * setMinDist X Y := Iff.rfl

@[simp, grind =] theorem isStrongAdmissible_iff {E : Type*} [PseudoMetricSpace E]
    (η : ℝ) (X Y : Set E) :
    IsStrongAdmissible η X Y ↔
      X.Nonempty ∧ Y.Nonempty ∧ Bornology.IsBounded X ∧ Bornology.IsBounded Y ∧
        max (Metric.diam X) (Metric.diam Y) ≤ η * setMinDist X Y := Iff.rfl

/-- Sets separated by `0 < setMinDist X Y` are necessarily disjoint. -/
theorem disjoint_of_pos_setMinDist {E : Type*} [PseudoMetricSpace E] {X Y : Set E}
    (hsep : 0 < setMinDist X Y) : Disjoint X Y := by
  rw [Set.disjoint_left]; intro x hxX hxY
  have hmem : (0 : ℝ) ∈ Set.image2 dist X Y := ⟨x, hxX, x, hxY, dist_self x⟩
  have hle : setMinDist X Y ≤ 0 := by
    rw [setMinDist_def]; exact csInf_le ⟨0, fun _ ⟨_, _, _, _, h⟩ ↦ h ▸ dist_nonneg⟩ hmem
  linarith

/-- Asymptotic smoothness of `k : EuclideanSpace ℝ (Fin D) → ℝ` on `U \ {0}` with constants
`C₀, C₁ > 0` and singularity exponent `μ ≥ 0`. -/
def IsAsymptoticallySmoothOn (D : ℕ) (U : Set (EuclideanSpace ℝ (Fin D)))
    (k : EuclideanSpace ℝ (Fin D) → ℝ) (C₀ C₁ μ : ℝ) : Prop :=
  0 < C₀ ∧ 0 < C₁ ∧ 0 ≤ μ ∧ (∀ z ∈ U, z ≠ 0 → ContDiffAt ℝ (⊤ : ℕ∞) k z) ∧
    ∀ (m : ℕ) (ι : Fin m → Fin D) (z : EuclideanSpace ℝ (Fin D)), z ∈ U → z ≠ 0 →
      |iteratedFDeriv ℝ m k z (fun j ↦ EuclideanSpace.single (ι j) (1 : ℝ))| ≤
        C₀ * C₁ ^ m * (m.factorial : ℝ) * ‖z‖ ^ (-μ - (m : ℝ))

theorem isAsymptoticallySmoothOn_def (D : ℕ) (U : Set (EuclideanSpace ℝ (Fin D)))
    (k : EuclideanSpace ℝ (Fin D) → ℝ) (C₀ C₁ μ : ℝ) :
    IsAsymptoticallySmoothOn D U k C₀ C₁ μ ↔
      0 < C₀ ∧ 0 < C₁ ∧ 0 ≤ μ ∧ (∀ z ∈ U, z ≠ 0 → ContDiffAt ℝ (⊤ : ℕ∞) k z) ∧
        ∀ (m : ℕ) (ι : Fin m → Fin D) (z : EuclideanSpace ℝ (Fin D)), z ∈ U → z ≠ 0 →
          |iteratedFDeriv ℝ m k z (fun j ↦ EuclideanSpace.single (ι j) (1 : ℝ))| ≤
            C₀ * C₁ ^ m * (m.factorial : ℝ) * ‖z‖ ^ (-μ - (m : ℝ)) := Iff.rfl

@[simp, grind =] theorem isAsymptoticallySmoothOn_iff (D : ℕ)
    (U : Set (EuclideanSpace ℝ (Fin D))) (k : EuclideanSpace ℝ (Fin D) → ℝ) (C₀ C₁ μ : ℝ) :
    IsAsymptoticallySmoothOn D U k C₀ C₁ μ ↔
      0 < C₀ ∧ 0 < C₁ ∧ 0 ≤ μ ∧ (∀ z ∈ U, z ≠ 0 → ContDiffAt ℝ (⊤ : ℕ∞) k z) ∧
        ∀ (m : ℕ) (ι : Fin m → Fin D) (z : EuclideanSpace ℝ (Fin D)), z ∈ U → z ≠ 0 →
          |iteratedFDeriv ℝ m k z (fun j ↦ EuclideanSpace.single (ι j) (1 : ℝ))| ≤
            C₀ * C₁ ^ m * (m.factorial : ℝ) * ‖z‖ ^ (-μ - (m : ℝ)) := Iff.rfl

/-- Convolution integral operator `(T f)(x) = ∫ y in Ω, k(x - y) f(y)` on `Ω ⊆ ℝ^D`. -/
noncomputable def convIntegralOp (D : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin D)))
    (k f : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∫ y in Ω, k (x - y) * f y

theorem convIntegralOp_def (D : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin D)))
    (k f : EuclideanSpace ℝ (Fin D) → ℝ) :
    convIntegralOp D Ω k f = fun x ↦ ∫ y in Ω, k (x - y) * f y := by rfl

@[simp, grind =] theorem convIntegralOp_apply (D : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin D)))
    (k f : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    convIntegralOp D Ω k f x = ∫ y in Ω, k (x - y) * f y := by rfl

/-- Discretization matrix `A_{i,j} = ∫_{x ∈ Ω} ∫_{y ∈ Ω} k(x - y) φ_i(x) φ_j(y) dy dx` of a
convolution kernel `k` with basis functions `φ`. -/
noncomputable def convMatrix (D K : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin D)))
    (k : EuclideanSpace ℝ (Fin D) → ℝ) (φ : Fin K → EuclideanSpace ℝ (Fin D) → ℝ) :
    Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j ↦ ∫ x in Ω, ∫ y in Ω, k (x - y) * φ i x * φ j y

theorem convMatrix_def (D K : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin D)))
    (k : EuclideanSpace ℝ (Fin D) → ℝ) (φ : Fin K → EuclideanSpace ℝ (Fin D) → ℝ) :
    convMatrix D K Ω k φ =
      Matrix.of fun i j ↦ ∫ x in Ω, ∫ y in Ω, k (x - y) * φ i x * φ j y := by rfl

@[simp, grind =] theorem convMatrix_apply (D K : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin D)))
    (k : EuclideanSpace ℝ (Fin D) → ℝ) (φ : Fin K → EuclideanSpace ℝ (Fin D) → ℝ)
    (i j : Fin K) :
    convMatrix D K Ω k φ i j = ∫ x in Ω, ∫ y in Ω, k (x - y) * φ i x * φ j y := by rfl

/-- Orthogonal coordinate projection matrix `Π_τ = diag(1_{i ∈ τ})` onto index cluster `τ`. -/
noncomputable def clusterProjMatrix {K : ℕ} (τ : Finset (Fin K)) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.diagonal fun i ↦ if i ∈ τ then 1 else 0

theorem clusterProjMatrix_def {K : ℕ} (τ : Finset (Fin K)) :
    clusterProjMatrix τ = Matrix.diagonal fun i ↦ if i ∈ τ then 1 else 0 := by rfl

/-- `clusterProjMatrix τ` is symmetric. -/
@[simp, grind =] theorem clusterProjMatrix_transpose {K : ℕ} (τ : Finset (Fin K)) :
    (clusterProjMatrix τ)ᵀ = clusterProjMatrix τ := by
  rw [clusterProjMatrix_def, Matrix.diagonal_transpose]

/-- `clusterProjMatrix τ` is idempotent. -/
@[simp, grind =] theorem clusterProjMatrix_mul_self {K : ℕ} (τ : Finset (Fin K)) :
    clusterProjMatrix τ * clusterProjMatrix τ = clusterProjMatrix τ := by
  rw [clusterProjMatrix_def, Matrix.diagonal_mul_diagonal]
  congr 1; ext i; split_ifs <;> ring

/-- Orthogonally projected block `A|_{τ × τ'} = Π_{τ'} * A * Π_τ` of a `K × K` matrix `A`. -/
noncomputable def projClusterBlock {K : ℕ} (τ τ' : Finset (Fin K))
    (A : Matrix (Fin K) (Fin K) ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  clusterProjMatrix τ' * A * clusterProjMatrix τ

theorem projClusterBlock_def {K : ℕ} (τ τ' : Finset (Fin K)) (A : Matrix (Fin K) (Fin K) ℝ) :
    projClusterBlock τ τ' A = clusterProjMatrix τ' * A * clusterProjMatrix τ := by rfl

@[simp, grind =] theorem projClusterBlock_apply {K : ℕ} (τ τ' : Finset (Fin K))
    (A : Matrix (Fin K) (Fin K) ℝ) (i j : Fin K) :
    projClusterBlock τ τ' A i j = if i ∈ τ' ∧ j ∈ τ then A i j else 0 := by
  simp only [projClusterBlock_def, clusterProjMatrix_def, Matrix.diagonal_mul,
    Matrix.mul_diagonal]
  by_cases hi : i ∈ τ' <;> by_cases hj : j ∈ τ <;> simp [hi, hj]

end AdmissibilityAndKernel

end Papers.arxiv_2602_18248
