module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Kalmanovich, Gabriel Nivasch,
   "All-even sets in $\mathbb{R}^2$ and $\mathbb{R}^3$", arXiv:2610.38864 (v1),
   https://arxiv.org/abs/2610.38864. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.AllEven.Defs
public import PaperLib.Geometry.Euclidean.AllEven.Basic
public import PaperLib.Geometry.Euclidean.AllEven.Obstructions
public import PaperLib.Geometry.Euclidean.AllEven.Witnesses
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2610_38864.RigidityReduction

/-!
# The Height-Rigidity Matrix and Directional Rank Identities

Formalization of Section 4 (`AE_paper_v4.tex`, lines 309–435) of `arXiv:2610.38864v1` under
standard Lean axioms: the height-rigidity matrix $R(A)$, Eq. (2), the hypergraph
characterization, directional blocks $R_\ell(A)$, Proposition 4.1, Corollary 4.2, Proposition 4.3,
Remark 4.4, Proposition 4.5, Remark 4.6, and concrete witnesses.
-/

public section

namespace Papers.arxiv_2610_38864

open EuclideanGeometry
open scoped LinearAlgebra.Projectivization RealInnerProductSpace

/-- The Euclidean plane $\mathbb{R}^2$. -/
abbrev R2 := EuclideanSpace ℝ (Fin 2)

/-! ### Point Configuration Bridges and Row Space -/

section Bridges
variable {n : ℕ}

/-- Point $(x, y) \in \mathbb{R}^2$ in `R2`. -/
noncomputable def pt2 (x y : ℝ) : R2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]
theorem pt2_def (x y : ℝ) : pt2 x y = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y] := by rfl
@[simp] theorem pt2_zero (x y : ℝ) : pt2 x y 0 = x := by rfl
@[simp] theorem pt2_one (x y : ℝ) : pt2 x y 1 = y := by rfl
@[simp] theorem pt2_add (x₁ y₁ x₂ y₂ : ℝ) : pt2 x₁ y₁ + pt2 x₂ y₂ = pt2 (x₁ + x₂) (y₁ + y₂) := by
  ext c; fin_cases c <;> simp

/-- The finite planar point set $A = \{a_0, \dots, a_{n-1}\} \subset \mathbb{R}^2$. -/
def ptFinset (a : Fin n ↪ R2) : Finset R2 := Finset.univ.map a
theorem ptFinset_def (a : Fin n ↪ R2) : ptFinset a = Finset.univ.map a := by rfl
@[simp] theorem mem_ptFinset_iff {a : Fin n ↪ R2} {p : R2} :
    p ∈ ptFinset a ↔ ∃ i : Fin n, a i = p := by simp [ptFinset_def]
@[simp] theorem card_ptFinset (a : Fin n ↪ R2) : (ptFinset a).card = n := by simp [ptFinset_def]
theorem apply_mem_ptFinset (a : Fin n ↪ R2) (i : Fin n) :
    a i ∈ ptFinset a := mem_ptFinset_iff.mpr ⟨i, rfl⟩

/-- Canonical equivalence between the subtype `ptFinset a` and `Fin n`. -/
noncomputable def equivPt (a : Fin n ↪ R2) : ptFinset a ≃ Fin n where
  toFun p := Classical.choose (mem_ptFinset_iff.mp p.2)
  invFun i := ⟨a i, apply_mem_ptFinset a i⟩
  left_inv p := Subtype.ext (Classical.choose_spec (mem_ptFinset_iff.mp p.2))
  right_inv i := a.injective (Classical.choose_spec (mem_ptFinset_iff.mp (apply_mem_ptFinset a i)))

theorem equivPt_def (a : Fin n ↪ R2) (p : ptFinset a) :
    equivPt a p = Classical.choose (mem_ptFinset_iff.mp p.2) := by rfl
@[simp] theorem apply_equivPt (a : Fin n ↪ R2) (p : ptFinset a) :
    a (equivPt a p) = p.1 := Classical.choose_spec (mem_ptFinset_iff.mp p.2)
@[simp] theorem equivPt_symm_apply (a : Fin n ↪ R2) (i : Fin n) :
    ((equivPt a).symm i : R2) = a i := by rfl
@[simp] theorem equivPt_mk_apply (a : Fin n ↪ R2) (i : Fin n) (hi : a i ∈ ptFinset a) :
    equivPt a ⟨a i, hi⟩ = i := a.injective (apply_equivPt a ⟨a i, hi⟩)

/-- Canonical `Fin A.card ↪ R2` enumeration of a finite planar set `A`. -/
noncomputable def finsetEmbedding (A : Finset R2) : Fin A.card ↪ R2 :=
  (Finset.equivFin A).symm.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩

@[simp] theorem ptFinset_finsetEmbedding (A : Finset R2) : ptFinset (finsetEmbedding A) = A := by
  ext p; simp only [mem_ptFinset_iff, finsetEmbedding, Function.Embedding.trans_apply,
    Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ ((Finset.equivFin A).symm i).2,
    fun hp ↦ ⟨Finset.equivFin A ⟨p, hp⟩, by simp⟩⟩

/-- The row space of a real matrix $M$, defined as the span of its rows in $\mathbb{R}^n$. -/
def rowSpace {m : Type*} (M : Matrix m (Fin n) ℝ) : Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ (Set.range M.row)
theorem rowSpace_def {m : Type*} (M : Matrix m (Fin n) ℝ) :
    rowSpace M = Submodule.span ℝ (Set.range M.row) := by rfl
@[simp] theorem row_mem_rowSpace {m : Type*} (M : Matrix m (Fin n) ℝ) (i : m) :
    M.row i ∈ rowSpace M := Submodule.subset_span ⟨i, rfl⟩

/-- Every vector in `rowSpace M` is orthogonal to every vector in `LinearMap.ker M.mulVecLin`. -/
theorem dotProduct_eq_zero_of_mem_rowSpace_of_mem_ker {m : Type*} {M : Matrix m (Fin n) ℝ}
    {w z : Fin n → ℝ} (hw : w ∈ rowSpace M) (hz : z ∈ LinearMap.ker M.mulVecLin) :
    w ⬝ᵥ z = 0 := by
  have hker : ∀ i : m, M.row i ⬝ᵥ z = 0 := fun i ↦ by
    have h0 : (M.mulVecLin z) i = 0 := congrFun (LinearMap.mem_ker.mp hz) i
    rwa [Matrix.mulVecLin_apply] at h0
  rw [rowSpace_def] at hw
  refine Submodule.span_induction (fun _ ⟨i, hi⟩ ↦ hi ▸ hker i) (zero_dotProduct z)
    (fun _ _ _ _ hu hv ↦ by rw [add_dotProduct, hu, hv, add_zero])
    (fun c _ _ hu ↦ by rw [smul_dotProduct, hu, smul_zero]) hw

private theorem rank_add_finrank_ker {m : Type*} [Finite m] (M : Matrix m (Fin n) ℝ) :
    M.rank + Module.finrank ℝ (LinearMap.ker M.mulVecLin) = n := by
  let _ : Fintype m := Fintype.ofFinite m
  have hlin : M.mulVecLin = Matrix.toLin (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ m) M := by
    rw [Matrix.toLin_eq_toLin']; ext z i; simp [Matrix.toLin'_apply]
  rw [show M.rank = Module.finrank ℝ (LinearMap.range M.mulVecLin) from by
    rw [hlin]; exact Matrix.rank_eq_finrank_range_toLin M (Pi.basisFun ℝ m) (Pi.basisFun ℝ (Fin n)),
    LinearMap.finrank_range_add_finrank_ker, Module.finrank_fin_fun]

end Bridges

/-! ### The Height-Rigidity Matrix $R(A)$ -/

section RigidityMatrixDef
variable {n : ℕ}

/-- Ordered pairs of parallel secants $((i_1, j_1), (i_2, j_2))$ indexing the rows of $R(A)$. -/
@[ext]
structure ParallelSecantPair (a : Fin n ↪ R2) : Type where
  /-- First endpoint index of the first secant. -/
  i₁ : Fin n
  /-- Second endpoint index of the first secant. -/
  j₁ : Fin n
  /-- First endpoint index of the second secant. -/
  i₂ : Fin n
  /-- Second endpoint index of the second secant. -/
  j₂ : Fin n
  ne₁ : i₁ ≠ j₁
  ne₂ : i₂ ≠ j₂
  parallel : AreParallelVec (a j₁ - a i₁) (a j₂ - a i₂)

private instance instFiniteParallelSecantPair (a : Fin n ↪ R2) : Finite (ParallelSecantPair a) :=
  Finite.of_injective (fun p ↦ (p.i₁, p.j₁, p.i₂, p.j₂)) fun _ _ h ↦ by
    simp only [Prod.mk.injEq] at h; exact ParallelSecantPair.ext h.1 h.2.1 h.2.2.1 h.2.2.2

/-- Unique nonzero scalar $\lambda$ with $a_{j_1} - a_{i_1} = \lambda(a_{j_2} - a_{i_2})$. -/
noncomputable def scalingFactor (a : Fin n ↪ R2) (p : ParallelSecantPair a) : ℝ :=
  Classical.choose (areParallelVec_iff.mp p.parallel)
theorem scalingFactor_def (a : Fin n ↪ R2) (p : ParallelSecantPair a) :
    scalingFactor a p = Classical.choose (areParallelVec_iff.mp p.parallel) := by rfl
theorem scalingFactor_ne_zero (a : Fin n ↪ R2) (p : ParallelSecantPair a) :
    scalingFactor a p ≠ 0 := (Classical.choose_spec (areParallelVec_iff.mp p.parallel)).1
theorem scalingFactor_spec (a : Fin n ↪ R2) (p : ParallelSecantPair a) :
    a p.j₁ - a p.i₁ = scalingFactor a p • (a p.j₂ - a p.i₂) :=
  (Classical.choose_spec (areParallelVec_iff.mp p.parallel)).2
theorem scalingFactor_eq_of_smul {a : Fin n ↪ R2} {p : ParallelSecantPair a} {c : ℝ}
    (hc : a p.j₁ - a p.i₁ = c • (a p.j₂ - a p.i₂)) : scalingFactor a p = c :=
  smul_left_injective ℝ (sub_ne_zero.mpr (a.injective.ne p.ne₂.symm))
    ((scalingFactor_spec a p).symm.trans hc)

/-- The height-rigidity matrix $R(A)$ with rows
$\mathbf{e}_{j_1} - \mathbf{e}_{i_1} - \lambda(\mathbf{e}_{j_2} - \mathbf{e}_{i_2})$. -/
noncomputable def rigidityMatrix (a : Fin n ↪ R2) : Matrix (ParallelSecantPair a) (Fin n) ℝ :=
  Matrix.of fun p ↦ (Pi.single p.j₁ (1 : ℝ) : Fin n → ℝ) - Pi.single p.i₁ (1 : ℝ) -
    scalingFactor a p • (Pi.single p.j₂ (1 : ℝ) - Pi.single p.i₂ (1 : ℝ))
theorem rigidityMatrix_def (a : Fin n ↪ R2) :
    rigidityMatrix a = Matrix.of fun p ↦
      (Pi.single p.j₁ (1 : ℝ) : Fin n → ℝ) - Pi.single p.i₁ (1 : ℝ) -
        scalingFactor a p • (Pi.single p.j₂ (1 : ℝ) - Pi.single p.i₂ (1 : ℝ)) := by rfl
@[simp] theorem rigidityMatrix_row (a : Fin n ↪ R2) (p : ParallelSecantPair a) :
    (rigidityMatrix a).row p = (Pi.single p.j₁ (1 : ℝ) : Fin n → ℝ) - Pi.single p.i₁ (1 : ℝ) -
      scalingFactor a p • (Pi.single p.j₂ (1 : ℝ) - Pi.single p.i₂ (1 : ℝ)) := by rfl
@[simp] theorem rigidityMatrix_apply (a : Fin n ↪ R2) (p : ParallelSecantPair a) (col : Fin n) :
    rigidityMatrix a p col =
      (Pi.single p.j₁ (1 : ℝ) : Fin n → ℝ) col - (Pi.single p.i₁ (1 : ℝ) : Fin n → ℝ) col -
        scalingFactor a p * ((Pi.single p.j₂ (1 : ℝ) : Fin n → ℝ) col -
          (Pi.single p.i₂ (1 : ℝ) : Fin n → ℝ) col) := by rfl
@[simp] theorem rigidityMatrix_mulVec_apply (a : Fin n ↪ R2)
    (z : Fin n → ℝ) (p : ParallelSecantPair a) :
    (rigidityMatrix a).mulVec z p = z p.j₁ - z p.i₁ - scalingFactor a p * (z p.j₂ - z p.i₂) := by
  change (rigidityMatrix a).row p ⬝ᵥ z = _; rw [rigidityMatrix_row]
  simp only [sub_dotProduct, smul_dotProduct, single_dotProduct, one_mul, smul_eq_mul]

/-- Reorienting the first secant negates the corresponding row of $R(A)$. -/
theorem rigidityMatrix_row_swap_first (a : Fin n ↪ R2) (p : ParallelSecantPair a) :
    ∃ p' : ParallelSecantPair a, p'.i₁ = p.j₁ ∧ p'.j₁ = p.i₁ ∧ p'.i₂ = p.i₂ ∧ p'.j₂ = p.j₂ ∧
      (rigidityMatrix a).row p' = (-1 : ℝ) • (rigidityMatrix a).row p := by
  have hvec : a p.i₁ - a p.j₁ = (-scalingFactor a p) • (a p.j₂ - a p.i₂) := by
    rw [← neg_sub (a p.j₁) (a p.i₁), scalingFactor_spec a p, neg_smul]
  let p' : ParallelSecantPair a := ⟨p.j₁, p.i₁, p.i₂, p.j₂, p.ne₁.symm, p.ne₂,
    areParallelVec_iff.mpr ⟨_, neg_ne_zero.mpr (scalingFactor_ne_zero a p), hvec⟩⟩
  refine ⟨p', rfl, rfl, rfl, rfl, by
    ext col; simp [scalingFactor_eq_of_smul (p := p') hvec, p']; ring⟩

/-- Reorienting the second secant leaves the corresponding row of $R(A)$ unchanged. -/
theorem rigidityMatrix_row_swap_second (a : Fin n ↪ R2) (p : ParallelSecantPair a) :
    ∃ p' : ParallelSecantPair a, p'.i₁ = p.i₁ ∧ p'.j₁ = p.j₁ ∧ p'.i₂ = p.j₂ ∧ p'.j₂ = p.i₂ ∧
      (rigidityMatrix a).row p' = (rigidityMatrix a).row p := by
  have hvec : a p.j₁ - a p.i₁ = (-scalingFactor a p) • (a p.i₂ - a p.j₂) := by
    rw [← neg_sub (a p.j₂) (a p.i₂), smul_neg, neg_smul, neg_neg, scalingFactor_spec a p]
  let p' : ParallelSecantPair a := ⟨p.i₁, p.j₁, p.j₂, p.i₂, p.ne₁, p.ne₂.symm,
    areParallelVec_iff.mpr ⟨_, neg_ne_zero.mpr (scalingFactor_ne_zero a p), hvec⟩⟩
  refine ⟨p', rfl, rfl, rfl, rfl, by
    ext col; simp [scalingFactor_eq_of_smul (p := p') hvec, p']; ring⟩

/-- Swapping the two secants scales the corresponding row of $R(A)$ by $-\lambda^{-1} \neq 0$. -/
theorem rigidityMatrix_row_swap_pairs (a : Fin n ↪ R2) (p : ParallelSecantPair a) :
    ∃ p' : ParallelSecantPair a, p'.i₁ = p.i₂ ∧ p'.j₁ = p.j₂ ∧ p'.i₂ = p.i₁ ∧ p'.j₂ = p.j₁ ∧
      (rigidityMatrix a).row p' = (-(scalingFactor a p)⁻¹) • (rigidityMatrix a).row p := by
  have hnz := scalingFactor_ne_zero a p
  have hvec : a p.j₂ - a p.i₂ = (scalingFactor a p)⁻¹ • (a p.j₁ - a p.i₁) := by
    rw [scalingFactor_spec a p, smul_smul, inv_mul_cancel₀ hnz, one_smul]
  let p' : ParallelSecantPair a := ⟨p.i₂, p.j₂, p.i₁, p.j₁, p.ne₂, p.ne₁,
    areParallelVec_iff.mpr ⟨_, inv_ne_zero hnz, hvec⟩⟩
  refine ⟨p', rfl, rfl, rfl, rfl, by
    ext col; simp [scalingFactor_eq_of_smul (p := p') hvec, p']; field_simp; ring⟩

/-- `z ∈ ker R(A)` iff the induced height function on `ptFinset a` is admissible. -/
theorem mem_ker_rigidityMatrix_iff_isAdmissibleHeight (a : Fin n ↪ R2) (z : Fin n → ℝ) :
    z ∈ LinearMap.ker (rigidityMatrix a).mulVecLin ↔
      IsAdmissibleHeight (ptFinset a) (fun p ↦ z (equivPt a p)) := by
  rw [isAdmissibleHeight_iff_mem, LinearMap.mem_ker]; constructor
  · intro hker p hp q hq r hr s hs hpq hrs c hc hvec
    rcases mem_ptFinset_iff.mp hp with ⟨i, rfl⟩; rcases mem_ptFinset_iff.mp hq with ⟨j, rfl⟩
    rcases mem_ptFinset_iff.mp hr with ⟨k, rfl⟩; rcases mem_ptFinset_iff.mp hs with ⟨l, rfl⟩
    let row : ParallelSecantPair a := ⟨i, j, k, l, fun h ↦ hpq (congrArg a h),
      fun h ↦ hrs (congrArg a h), areParallelVec_iff.mpr ⟨c, hc, hvec⟩⟩
    have h0 : (rigidityMatrix a).mulVec z row = 0 := congrFun hker row
    rw [rigidityMatrix_mulVec_apply, scalingFactor_eq_of_smul (p := row) hvec] at h0
    simp only [equivPt_mk_apply]; linarith
  · intro hadm; ext row; rw [Pi.zero_apply, Matrix.mulVecLin_apply, rigidityMatrix_mulVec_apply]
    have h0 := hadm (a row.i₁) (apply_mem_ptFinset a _) (a row.j₁)
      (apply_mem_ptFinset a _) (a row.i₂) (apply_mem_ptFinset a _) (a row.j₂)
      (apply_mem_ptFinset a _) (a.injective.ne row.ne₁) (a.injective.ne row.ne₂)
      (scalingFactor a row) (scalingFactor_ne_zero a row) (scalingFactor_spec a row)
    simp only [equivPt_mk_apply] at h0; linarith

end RigidityMatrixDef

/-! ### The Space of Affine Heights and Eq. (2) -/

section AffineHeights
variable {n : ℕ}

/-- The all-ones vector $\mathbf{1} \in \mathbb{R}^n$. -/
def onesVec (n : ℕ) : Fin n → ℝ := fun _ ↦ 1
theorem onesVec_def (n : ℕ) : onesVec n = fun _ ↦ (1 : ℝ) := by rfl
@[simp] theorem onesVec_apply (n : ℕ) (i : Fin n) : onesVec n i = 1 := by rfl

/-- The vector $x_A \in \mathbb{R}^n$ of first coordinates of $a_0, \dots, a_{n-1}$. -/
def xCoordVec (a : Fin n ↪ R2) : Fin n → ℝ := fun i ↦ a i 0
theorem xCoordVec_def (a : Fin n ↪ R2) : xCoordVec a = fun i ↦ a i 0 := by rfl
@[simp] theorem xCoordVec_apply (a : Fin n ↪ R2) (i : Fin n) : xCoordVec a i = a i 0 := by rfl

/-- The vector $y_A \in \mathbb{R}^n$ of second coordinates of $a_0, \dots, a_{n-1}$. -/
def yCoordVec (a : Fin n ↪ R2) : Fin n → ℝ := fun i ↦ a i 1
theorem yCoordVec_def (a : Fin n ↪ R2) : yCoordVec a = fun i ↦ a i 1 := by rfl
@[simp] theorem yCoordVec_apply (a : Fin n ↪ R2) (i : Fin n) : yCoordVec a i = a i 1 := by rfl

/-- The submodule $\mathrm{span}(\mathbf{1}, x_A, y_A) \subseteq \mathbb{R}^n$ of affine heights. -/
def affineHeightsSubmodule (a : Fin n ↪ R2) : Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ {onesVec n, xCoordVec a, yCoordVec a}
theorem affineHeightsSubmodule_def (a : Fin n ↪ R2) :
    affineHeightsSubmodule a = Submodule.span ℝ {onesVec n, xCoordVec a, yCoordVec a} := by rfl

theorem mem_affineHeightsSubmodule_iff (a : Fin n ↪ R2) {z : Fin n → ℝ} :
    z ∈ affineHeightsSubmodule a ↔ ∃ α β γ : ℝ, ∀ i : Fin n, z i = α * a i 0 + β * a i 1 + γ := by
  rw [affineHeightsSubmodule_def]; constructor
  · intro hz; refine Submodule.span_induction (fun u hu ↦ ?_) ⟨0, 0, 0, fun _ ↦ by simp⟩
      (fun _ _ _ _ ⟨α₁, β₁, γ₁, h₁⟩ ⟨α₂, β₂, γ₂, h₂⟩ ↦
        ⟨α₁ + α₂, β₁ + β₂, γ₁ + γ₂, fun i ↦ by simp [h₁ i, h₂ i]; ring⟩)
      (fun c _ _ ⟨α, β, γ, hu⟩ ↦ ⟨c * α, c * β, c * γ, fun i ↦ by simp [hu i]; ring⟩) hz
    rcases hu with rfl | rfl | rfl
    exacts [⟨0, 0, 1, fun _ ↦ by simp⟩, ⟨1, 0, 0, fun _ ↦ by simp⟩, ⟨0, 1, 0, fun _ ↦ by simp⟩]
  · rintro ⟨α, β, γ, h⟩
    rw [show z = γ • onesVec n + α • xCoordVec a + β • yCoordVec a by ext i; simp [h i]; ring]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

theorem onesVec_mem_ker_rigidityMatrix (a : Fin n ↪ R2) :
    onesVec n ∈ LinearMap.ker (rigidityMatrix a).mulVecLin := by
  rw [LinearMap.mem_ker]; ext p; rw [Pi.zero_apply, Matrix.mulVecLin_apply]; simp

theorem xCoordVec_mem_ker_rigidityMatrix (a : Fin n ↪ R2) :
    xCoordVec a ∈ LinearMap.ker (rigidityMatrix a).mulVecLin := by
  rw [LinearMap.mem_ker]; ext p
  rw [Pi.zero_apply, Matrix.mulVecLin_apply, rigidityMatrix_mulVec_apply]
  have h0 := congrArg (· (0 : Fin 2)) (scalingFactor_spec a p)
  simp only [xCoordVec_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h0 ⊢; linarith

theorem yCoordVec_mem_ker_rigidityMatrix (a : Fin n ↪ R2) :
    yCoordVec a ∈ LinearMap.ker (rigidityMatrix a).mulVecLin := by
  rw [LinearMap.mem_ker]; ext p
  rw [Pi.zero_apply, Matrix.mulVecLin_apply, rigidityMatrix_mulVec_apply]
  have h1 := congrArg (· (1 : Fin 2)) (scalingFactor_spec a p)
  simp only [yCoordVec_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h1 ⊢; linarith

/-- The $3$-dimensional space of affine heights is contained in $\ker R(A)$. -/
theorem affineHeightsSubmodule_le_ker_rigidityMatrix (a : Fin n ↪ R2) :
    affineHeightsSubmodule a ≤ LinearMap.ker (rigidityMatrix a).mulVecLin := by
  rw [affineHeightsSubmodule_def, Submodule.span_le]; rintro v (rfl | rfl | rfl)
  exacts [onesVec_mem_ker_rigidityMatrix a, xCoordVec_mem_ker_rigidityMatrix a,
    yCoordVec_mem_ker_rigidityMatrix a]

private theorem not_collinear_triple_det_ne_zero {p₀ p₁ p₂ : R2}
    (htri : ¬ Collinear ℝ ({p₀, p₁, p₂} : Set R2)) :
    (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₂ 0 - p₀ 0) * (p₁ 1 - p₀ 1) ≠ 0 := by
  have hind := affineIndependent_iff.mp (affineIndependent_iff_not_collinear_set.mpr htri)
  have hli : ∀ d₁ d₂ : ℝ, d₁ • (p₁ - p₀) + d₂ • (p₂ - p₀) = 0 → d₁ = 0 ∧ d₂ = 0 := fun d₁ d₂ h ↦ by
    have hall := hind Finset.univ ![-d₁ - d₂, d₁, d₂] (by simp [Fin.sum_univ_three]; ring) (by
      rw [Fin.sum_univ_three]
      calc (-d₁ - d₂) • p₀ + d₁ • p₁ + d₂ • p₂ = d₁ • (p₁ - p₀) + d₂ • (p₂ - p₀) := by module
        _ = 0 := h)
    exact ⟨by simpa using hall 1 (Finset.mem_univ 1), by simpa using hall 2 (Finset.mem_univ 2)⟩
  intro hd0
  have hx0 := (hli (p₂ 0 - p₀ 0) (-(p₁ 0 - p₀ 0))
    (by ext c; fin_cases c <;> simp [smul_eq_mul] <;> linarith)).2
  have hy0 := (hli (p₂ 1 - p₀ 1) (-(p₁ 1 - p₀ 1))
    (by ext c; fin_cases c <;> simp [smul_eq_mul] <;> linarith)).2
  have h10 : p₁ - p₀ = 0 := by
    ext c; fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one, PiLp.sub_apply, PiLp.zero_apply] <;>
      linarith
  have := (hli 1 0 (by simp [h10])).1; norm_num at this

private theorem affine_coords_of_three_noncollinear {p₀ p₁ p₂ : R2}
    (htri : ¬ Collinear ℝ ({p₀, p₁, p₂} : Set R2)) (z₀ z₁ z₂ : ℝ) :
    ∃ α β γ : ℝ, z₀ = α * p₀ 0 + β * p₀ 1 + γ ∧
      z₁ = α * p₁ 0 + β * p₁ 1 + γ ∧ z₂ = α * p₂ 0 + β * p₂ 1 + γ := by
  have hdet := not_collinear_triple_det_ne_zero htri
  set det := (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₂ 0 - p₀ 0) * (p₁ 1 - p₀ 1)
  let α := ((z₁ - z₀) * (p₂ 1 - p₀ 1) - (z₂ - z₀) * (p₁ 1 - p₀ 1)) / det
  let β := ((p₁ 0 - p₀ 0) * (z₂ - z₀) - (p₂ 0 - p₀ 0) * (z₁ - z₀)) / det
  let γ := z₀ - α * p₀ 0 - β * p₀ 1
  refine ⟨α, β, γ, by ring, ?_, ?_⟩ <;> (dsimp only [α, β, γ]; field_simp; dsimp [det]; ring)

private theorem collinear_triple_ratio (a : Fin n ↪ R2) {S : Set R2} (hcol : Collinear ℝ S)
    {i₁ i₂ i₃ : Fin n} (h₁ : a i₁ ∈ S) (h₂ : a i₂ ∈ S) (h₃ : a i₃ ∈ S) (h₁₂ : i₁ ≠ i₂) :
    ∃ r : ℝ, a i₃ - a i₁ = r • (a i₂ - a i₁) := by
  rcases (collinear_iff_of_mem h₁).mp hcol with ⟨v, hv⟩
  obtain ⟨t₂, ht₂⟩ := hv (a i₂) h₂; obtain ⟨t₃, ht₃⟩ := hv (a i₃) h₃
  have ht₂0 : t₂ ≠ 0 := by rintro rfl; apply a.injective.ne h₁₂.symm; simpa [vadd_eq_add] using ht₂
  refine ⟨t₃ / t₂, ?_⟩
  have h2 : a i₂ - a i₁ = t₂ • v := by simpa [vadd_eq_add] using congrArg (· - a i₁) ht₂
  have h3 : a i₃ - a i₁ = t₃ • v := by simpa [vadd_eq_add] using congrArg (· - a i₁) ht₃
  rw [h3, h2, smul_smul, div_mul_cancel₀ _ ht₂0]

private theorem exists_not_collinear_triple_of_not_collinear {a : Fin n ↪ R2}
    (hcol : ¬ Collinear ℝ (ptFinset a : Set R2)) :
    ∃ i₀ i₁ i₂ : Fin n, ¬ Collinear ℝ ({a i₀, a i₁, a i₂} : Set R2) := by
  by_contra hAll; push Not at hAll
  have hge2 : ∃ i₀ i₁ : Fin n, i₀ ≠ i₁ := by
    by_contra hle1; push Not at hle1; apply hcol
    rcases (Finset.univ : Finset (Fin n)).eq_empty_or_nonempty with hemp | ⟨i₀, _⟩
    · rw [Finset.coe_eq_empty.mpr (by rw [ptFinset_def, hemp]; simp)]; exact collinear_empty ℝ R2
    · rw [show (ptFinset a : Set R2) = {a i₀} by
        ext p; simp only [Finset.mem_coe, mem_ptFinset_iff, Set.mem_singleton_iff]
        exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ congrArg a (hle1 j i₀), fun hp ↦ ⟨i₀, hp.symm⟩⟩]
      exact collinear_singleton ℝ (a i₀)
  rcases hge2 with ⟨i₀, i₁, h01⟩; apply hcol
  rw [collinear_iff_of_mem (Finset.mem_coe.mpr (apply_mem_ptFinset a i₀))]
  refine ⟨a i₁ - a i₀, fun p hp ↦ ?_⟩
  rcases mem_ptFinset_iff.mp (Finset.mem_coe.mp hp) with ⟨j, rfl⟩
  obtain ⟨r, hr⟩ := collinear_triple_ratio a (hAll i₀ i₁ j)
    (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))) h01
  exact ⟨r, by simpa [vadd_eq_add, sub_add_cancel] using congrArg (· + a i₀) hr⟩

private theorem affineHeights_linearIndependent {a : Fin n ↪ R2}
    (hcol : ¬ Collinear ℝ (ptFinset a : Set R2)) :
    LinearIndependent ℝ ![onesVec n, xCoordVec a, yCoordVec a] := by
  obtain ⟨i₀, i₁, i₂, htri⟩ := exists_not_collinear_triple_of_not_collinear hcol
  have hdet := not_collinear_triple_det_ne_zero htri; rw [Fintype.linearIndependent_iff]; intro c hc
  have hsum : ∀ i : Fin n, c 0 + c 1 * a i 0 + c 2 * a i 1 = 0 := fun i ↦ by
    have hi := congrFun hc i; simp [Fin.sum_univ_three] at hi; linarith
  have hd1 : c 1 * (a i₁ 0 - a i₀ 0) + c 2 * (a i₁ 1 - a i₀ 1) = 0 := by
    have := hsum i₀; have := hsum i₁; linarith
  have hd2 : c 1 * (a i₂ 0 - a i₀ 0) + c 2 * (a i₂ 1 - a i₀ 1) = 0 := by
    have := hsum i₀; have := hsum i₂; linarith
  have hc1 : c 1 = 0 := mul_right_cancel₀ hdet
    (by linear_combination (a i₂ 1 - a i₀ 1) * hd1 - (a i₁ 1 - a i₀ 1) * hd2)
  have hc2 : c 2 = 0 := mul_right_cancel₀ hdet
    (by linear_combination (a i₁ 0 - a i₀ 0) * hd2 - (a i₂ 0 - a i₀ 0) * hd1)
  have hc0 : c 0 = 0 := by have := hsum i₀; rw [hc1, hc2] at this; linarith
  intro idx; fin_cases idx <;> assumption

/-- When `ptFinset a` is non-collinear, $\mathrm{span}(\mathbf{1}, x_A, y_A)$ has dimension $3$. -/
theorem finrank_affineHeightsSubmodule {a : Fin n ↪ R2}
    (hcol : ¬ Collinear ℝ (ptFinset a : Set R2)) :
    Module.finrank ℝ (affineHeightsSubmodule a) = 3 := by
  have hspan : Submodule.span ℝ (Set.range ![onesVec n, xCoordVec a, yCoordVec a]) =
      affineHeightsSubmodule a := by
    rw [affineHeightsSubmodule_def]; congr 1
    simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union]
  rw [← hspan, finrank_span_eq_card (affineHeights_linearIndependent hcol), Fintype.card_fin]

theorem three_le_of_not_collinear {a : Fin n ↪ R2}
    (hcol : ¬ Collinear ℝ (ptFinset a : Set R2)) : 3 ≤ n := by
  calc 3 = Module.finrank ℝ (affineHeightsSubmodule a) := (finrank_affineHeightsSubmodule hcol).symm
    _ ≤ Module.finrank ℝ (Fin n → ℝ) := Submodule.finrank_le _
    _ = n := Module.finrank_fin_fun ℝ

theorem ker_rigidityMatrix_eq_affineHeightsSubmodule_iff (a : Fin n ↪ R2) :
    LinearMap.ker (rigidityMatrix a).mulVecLin = affineHeightsSubmodule a ↔
      IsHeightRigid (ptFinset a) := by
  rw [isHeightRigid_iff_exists_coords]; constructor
  · intro heq z hz; let z' : Fin n → ℝ := fun i ↦ z ⟨a i, apply_mem_ptFinset a i⟩
    have hz'_eq : (fun p : ptFinset a ↦ z' (equivPt a p)) = z := by
      ext p; dsimp [z']; congr 1; exact Subtype.ext (apply_equivPt a p)
    have hmem : z' ∈ affineHeightsSubmodule a := by
      rw [← heq, mem_ker_rigidityMatrix_iff_isAdmissibleHeight, hz'_eq]; exact hz
    rcases (mem_affineHeightsSubmodule_iff a).mp hmem with ⟨α, β, γ, hcoords⟩
    refine ⟨α, β, γ, fun p ↦ ?_⟩; have hp := hcoords (equivPt a p); dsimp [z'] at hp
    rw [show (⟨a (equivPt a p), apply_mem_ptFinset a (equivPt a p)⟩ : ptFinset a) = p from
      Subtype.ext (apply_equivPt a p)] at hp
    simpa [apply_equivPt] using hp
  · intro hrig; refine le_antisymm (fun z hz ↦ ?_) (affineHeightsSubmodule_le_ker_rigidityMatrix a)
    rcases hrig _ ((mem_ker_rigidityMatrix_iff_isAdmissibleHeight a z).mp hz) with ⟨α, β, γ, hc⟩
    exact (mem_affineHeightsSubmodule_iff a).mpr
      ⟨α, β, γ, fun i ↦ by simpa using hc ⟨a i, apply_mem_ptFinset a i⟩⟩

/-- A non-collinear configuration $A$ is height-rigid if and only if $\dim \ker R(A) = 3$. -/
theorem isHeightRigid_iff_finrank_ker_eq_three {a : Fin n ↪ R2}
    (hcol : ¬ Collinear ℝ (ptFinset a : Set R2)) :
    IsHeightRigid (ptFinset a) ↔
      Module.finrank ℝ (LinearMap.ker (rigidityMatrix a).mulVecLin) = 3 := by
  rw [← ker_rigidityMatrix_eq_affineHeightsSubmodule_iff]
  refine ⟨fun heq ↦ by rw [heq, finrank_affineHeightsSubmodule hcol], fun hdim ↦ ?_⟩
  exact (Submodule.eq_of_le_of_finrank_eq (affineHeightsSubmodule_le_ker_rigidityMatrix a)
    (by rw [finrank_affineHeightsSubmodule hcol, hdim])).symm

/-- A non-collinear configuration $A$ of $n$ points is height-rigid if and only if
$\mathrm{rank}\,R(A) = n - 3$. -/
theorem isHeightRigid_iff_rank_eq {a : Fin n ↪ R2}
    (hcol : ¬ Collinear ℝ (ptFinset a : Set R2)) :
    IsHeightRigid (ptFinset a) ↔ (rigidityMatrix a).rank = n - 3 := by
  have hn3 := three_le_of_not_collinear hcol; have hrk := rank_add_finrank_ker (rigidityMatrix a)
  rw [isHeightRigid_iff_finrank_ker_eq_three hcol]; omega

/-- The dimension of the space of admissible heights modulo affine heights equals
$n - 3 - \mathrm{rank}\,R(A)$. -/
theorem finrank_quotient_ker_eq {a : Fin n ↪ R2}
    (hcol : ¬ Collinear ℝ (ptFinset a : Set R2)) :
    Module.finrank ℝ (LinearMap.ker (rigidityMatrix a).mulVecLin ⧸
      (affineHeightsSubmodule a).comap (LinearMap.ker (rigidityMatrix a).mulVecLin).subtype) =
      n - 3 - (rigidityMatrix a).rank := by
  have hrk := rank_add_finrank_ker (rigidityMatrix a)
  let K := LinearMap.ker (rigidityMatrix a).mulVecLin
  have hsub : Module.finrank ℝ ((affineHeightsSubmodule a).comap K.subtype) = 3 := by
    rw [← Submodule.finrank_map_subtype_eq K, Submodule.map_comap_eq, Submodule.range_subtype,
      inf_of_le_right (affineHeightsSubmodule_le_ker_rigidityMatrix a),
      finrank_affineHeightsSubmodule hcol]
  rw [Submodule.finrank_quotient, hsub]; omega

end AffineHeights

/-! ### Hypergraph Characterization -/

section Hypergraph
variable {n : ℕ}

/-- A $3$-element subset of indices whose images under `a` are collinear. -/
def IsCollinearTriple (a : Fin n ↪ R2) (s : Finset (Fin n)) : Prop :=
  s.card = 3 ∧ Collinear ℝ ((s.image a : Finset _) : Set R2)

/-- A non-collinear $4$-element subset of indices spanned by two parallel secants. -/
def IsParallelFourEdge (a : Fin n ↪ R2) (s : Finset (Fin n)) : Prop :=
  s.card = 4 ∧ ¬ Collinear ℝ ((s.image a : Finset _) : Set R2) ∧
    ∃ i j k l : Fin n, i ≠ j ∧ k ≠ l ∧ ({i, j, k, l} : Finset (Fin n)) = s ∧
      AreParallelVec (a j - a i) (a l - a k)

/-- A hyperedge of the rigidity hypergraph: collinear triple or parallel-secant $4$-tuple. -/
def IsRigidityHyperedge (a : Fin n ↪ R2) (s : Finset (Fin n)) : Prop :=
  IsCollinearTriple a s ∨ IsParallelFourEdge a s

/-- A height vector `z` is affine on `s` if it agrees on `s` with an affine functional. -/
def IsAffineOn (a : Fin n ↪ R2) (z : Fin n → ℝ) (s : Finset (Fin n)) : Prop :=
  ∃ f : R2 →ᵃ[ℝ] ℝ, ∀ i ∈ s, z i = f (a i)

/-- Coordinate characterization of `IsAffineOn`. -/
theorem isAffineOn_iff_exists_coords (a : Fin n ↪ R2) (z : Fin n → ℝ) (s : Finset (Fin n)) :
    IsAffineOn a z s ↔ ∃ α β γ : ℝ, ∀ i ∈ s, z i = α * a i 0 + β * a i 1 + γ := by
  constructor
  · rintro ⟨f, hf⟩; refine ⟨f.linear (EuclideanSpace.single (0 : Fin 2) 1),
      f.linear (EuclideanSpace.single (1 : Fin 2) 1), f 0, fun i hi ↦ ?_⟩
    have ha : a i = ((a i 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (a i 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) +ᵥ (0 : R2) := by
      ext j; fin_cases j <;> simp
    conv_lhs => rw [hf i hi, ha, AffineMap.map_vadd, map_add, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, vadd_eq_add]
    ring
  · rintro ⟨α, β, γ, hcoords⟩
    let L : R2 →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ α * x 0 + β * x 1,
        map_add' := fun _ _ ↦ by simp only [PiLp.add_apply]; ring,
        map_smul' := fun _ _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    exact ⟨L.toAffineMap + AffineMap.const ℝ R2 γ, fun i hi ↦ by simp [L, hcoords i hi]⟩

/-- An affine dependency supported on a rigidity hyperedge `s`. -/
def IsHyperedgeRelation (a : Fin n ↪ R2) (w : Fin n → ℝ) : Prop :=
  ∃ s : Finset (Fin n), IsRigidityHyperedge a s ∧ (∀ i ∉ s, w i = 0) ∧
    w ⬝ᵥ onesVec n = 0 ∧ w ⬝ᵥ xCoordVec a = 0 ∧ w ⬝ᵥ yCoordVec a = 0

private lemma mem_coe_image {α β : Type*} [DecidableEq β] {f : α → β} {s : Finset α} {x : α}
    (hx : x ∈ s) : f x ∈ ((s.image f : Finset β) : Set β) :=
  Finset.mem_coe.mpr (Finset.mem_image_of_mem f hx)

private theorem row_dot_affine_coords_zero (a : Fin n ↪ R2) (p : ParallelSecantPair a) :
    (rigidityMatrix a).row p ⬝ᵥ onesVec n = 0 ∧
    (rigidityMatrix a).row p ⬝ᵥ xCoordVec a = 0 ∧
    (rigidityMatrix a).row p ⬝ᵥ yCoordVec a = 0 :=
  ⟨dotProduct_eq_zero_of_mem_rowSpace_of_mem_ker (row_mem_rowSpace _ p)
      (onesVec_mem_ker_rigidityMatrix a),
   dotProduct_eq_zero_of_mem_rowSpace_of_mem_ker (row_mem_rowSpace _ p)
      (xCoordVec_mem_ker_rigidityMatrix a),
   dotProduct_eq_zero_of_mem_rowSpace_of_mem_ker (row_mem_rowSpace _ p)
      (yCoordVec_mem_ker_rigidityMatrix a)⟩

private theorem dotProduct_eq_sum_sub {w v : Fin n → ℝ} {s : Finset (Fin n)}
    (hsupp : ∀ m ∉ s, w m = 0) : w ⬝ᵥ v = ∑ m ∈ s, w m * v m :=
  (Finset.sum_subset (Finset.subset_univ s) fun m _ hm ↦ by rw [hsupp m hm, zero_mul]).symm

private theorem eq_zero_of_affine_dep_pair {a : Fin n ↪ R2} {w : Fin n → ℝ} {i₁ i₂ : Fin n}
    (h₁₂ : i₁ ≠ i₂) (hsupp : ∀ m ∉ ({i₁, i₂} : Finset (Fin n)), w m = 0)
    (h1 : w ⬝ᵥ onesVec n = 0) (hx : w ⬝ᵥ xCoordVec a = 0) (hy : w ⬝ᵥ yCoordVec a = 0) :
    w = 0 := by
  classical
  rw [dotProduct_eq_sum_sub hsupp, Finset.sum_pair h₁₂] at h1 hx hy
  simp only [onesVec_apply, mul_one, xCoordVec_apply, yCoordVec_apply] at h1 hx hy
  have hw2 : w i₂ = 0 := by
    by_contra h20; apply a.injective.ne h₁₂.symm; ext c; fin_cases c
    · exact mul_left_cancel₀ h20 (by
        change w i₂ * a i₂ 0 = w i₂ * a i₁ 0; linear_combination hx - a i₁ 0 * h1)
    · exact mul_left_cancel₀ h20 (by
        change w i₂ * a i₂ 1 = w i₂ * a i₁ 1; linear_combination hy - a i₁ 1 * h1)
  have hw1 : w i₁ = 0 := by linarith
  ext m; by_cases hm1 : m = i₁; · exact hm1 ▸ hw1
  by_cases hm2 : m = i₂; · exact hm2 ▸ hw2
  exact hsupp m (by simp [hm1, hm2])

private theorem not_collinear_triple_of_four_parallel {a : Fin n ↪ R2} {i j k l : Fin n}
    (hncol : ¬ Collinear ℝ ((({i, j, k, l} : Finset (Fin n)).image a : Finset _) : Set R2))
    {c : ℝ} (hc : c ≠ 0) (hvec : a j - a i = c • (a l - a k)) :
    ¬ Collinear ℝ ({a j, a k, a l} : Set R2) ∧ ¬ Collinear ℝ ({a i, a j, a k} : Set R2) := by
  have hins : ∀ (p q r s : R2) (t : ℝ), p = t • (r - s) +ᵥ q →
      Collinear ℝ ({q, r, s} : Set R2) → Collinear ℝ ({p, q, r, s} : Set R2) :=
    fun p q r s t hp hcol3 ↦ (collinear_insert_iff_of_mem_affineSpan <| by
      rw [hp, ← vsub_eq_sub]; exact AffineSubspace.vadd_mem_of_mem_direction
        (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction
          (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp))))
        (subset_affineSpan ℝ _ (by simp))).mpr hcol3
  refine ⟨fun hcol3 ↦ hncol ?_, fun hcol3 ↦ hncol ?_⟩
  · rw [show (({i, j, k, l} : Finset (Fin n)).image a : Set R2) = {a i, a j, a k, a l} by
      ext x; simp]
    exact hins _ _ _ _ c (by rw [vadd_eq_add, ← neg_sub (a l) (a k), smul_neg, ← hvec]; abel) hcol3
  · rw [show (({i, j, k, l} : Finset (Fin n)).image a : Set R2) = {a l, a k, a j, a i} by
      ext x; simp; tauto]
    exact hins _ _ _ _ c⁻¹ (by
      have := congrArg (fun u ↦ c⁻¹ • u + a k) hvec
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul, sub_add_cancel] at this
      simpa [vadd_eq_add] using this.symm)
      (by rwa [show ({a k, a j, a i} : Set R2) = {a i, a j, a k} by ext x; simp; tauto])

private theorem mk_triple_rel {a : Fin n ↪ R2}
    {i₁ i₂ i₃ : Fin n} (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃)
    {r₃ : ℝ} (ha₃ : a i₃ - a i₁ = r₃ • (a i₂ - a i₁)) :
    IsHyperedgeRelation a ((r₃ - 1) • (Pi.single i₁ (1 : ℝ) : Fin n → ℝ) -
      r₃ • Pi.single i₂ (1 : ℝ) + Pi.single i₃ (1 : ℝ)) := by
  classical
  let s : Finset (Fin n) := {i₁, i₂, i₃}
  have hcol : Collinear ℝ ((s.image a : Finset _) : Set R2) := by
    rw [collinear_iff_of_mem (p₀ := a i₁) (by simp [s])]; refine ⟨a i₂ - a i₁, fun p hp ↦ ?_⟩
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, s, Finset.mem_insert,
      Finset.mem_singleton] at hp
    rcases hp with ⟨j, rfl | rfl | rfl, rfl⟩
    exacts [⟨0, by simp⟩, ⟨1, by simp [vadd_eq_add]⟩,
      ⟨r₃, by simpa [vadd_eq_add, sub_add_cancel] using congrArg (· + a i₁) ha₃⟩]
  refine ⟨s, Or.inl ⟨by simp [s, Finset.card_insert_of_notMem, h₁₂, h₁₃, h₂₃], hcol⟩,
    fun j hj ↦ by simp [s] at hj; simp [hj.1, hj.2.1, hj.2.2],
    by simp [add_dotProduct, sub_dotProduct, smul_dotProduct], ?_, ?_⟩
  · have h0 := congrArg (· (0 : Fin 2)) ha₃
    simp only [add_dotProduct, sub_dotProduct, smul_dotProduct, single_dotProduct, one_mul,
      smul_eq_mul, xCoordVec_apply, PiLp.sub_apply, PiLp.smul_apply] at h0 ⊢; linarith
  · have h1 := congrArg (· (1 : Fin 2)) ha₃
    simp only [add_dotProduct, sub_dotProduct, smul_dotProduct, single_dotProduct, one_mul,
      smul_eq_mul, yCoordVec_apply, PiLp.sub_apply, PiLp.smul_apply] at h1 ⊢; linarith

/-- Every affine dependency supported on four collinear points is a linear combination of
collinear triple relations. -/
theorem collinear_four_dep_mem_span_triple {a : Fin n ↪ R2}
    {s : Finset (Fin n)} (hcard : s.card = 4)
    (hcol : Collinear ℝ ((s.image a : Finset _) : Set R2))
    {w : Fin n → ℝ} (hsupp : ∀ i ∉ s, w i = 0)
    (h1 : w ⬝ᵥ onesVec n = 0) (hx : w ⬝ᵥ xCoordVec a = 0) (hy : w ⬝ᵥ yCoordVec a = 0) :
    w ∈ Submodule.span ℝ { u | IsHyperedgeRelation a u } := by
  classical
  rcases Finset.card_eq_four.mp hcard with ⟨i₁, i₂, i₃, i₄, h₁₂, h₁₃, h₁₄, h₂₃, h₂₄, h₃₄, rfl⟩
  obtain ⟨r₃, ha₃⟩ := collinear_triple_ratio (i₁ := i₁) (i₂ := i₂) (i₃ := i₃) a hcol
    (mem_coe_image (by simp)) (mem_coe_image (by simp)) (mem_coe_image (by simp)) h₁₂
  obtain ⟨r₄, ha₄⟩ := collinear_triple_ratio (i₁ := i₁) (i₂ := i₂) (i₃ := i₄) a hcol
    (mem_coe_image (by simp)) (mem_coe_image (by simp)) (mem_coe_image (by simp)) h₁₂
  let u₃ : Fin n → ℝ := (r₃ - 1) • (Pi.single i₁ (1 : ℝ) : Fin n → ℝ) -
    r₃ • Pi.single i₂ (1 : ℝ) + Pi.single i₃ (1 : ℝ)
  let u₄ : Fin n → ℝ := (r₄ - 1) • (Pi.single i₁ (1 : ℝ) : Fin n → ℝ) -
    r₄ • Pi.single i₂ (1 : ℝ) + Pi.single i₄ (1 : ℝ)
  have hu₃_rel := mk_triple_rel h₁₂ h₁₃ h₂₃ ha₃
  have hu₄_rel := mk_triple_rel h₁₂ h₁₄ h₂₄ ha₄
  have ⟨_, _, _, hu₃_1, hu₃_x, hu₃_y⟩ := hu₃_rel
  have ⟨_, _, _, hu₄_1, hu₄_x, hu₄_y⟩ := hu₄_rel
  have hrem0 : w - (w i₃ • u₃ + w i₄ • u₄) = 0 := eq_zero_of_affine_dep_pair (a := a) h₁₂
    (fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      by_cases hj3 : j = i₃; · subst hj3; simp [u₃, u₄, h₁₃.symm, h₂₃.symm, h₃₄]
      by_cases hj4 : j = i₄; · subst hj4; simp [u₃, u₄, h₁₄.symm, h₂₄.symm, h₃₄.symm]
      simp [u₃, u₄, hsupp j (by simp [hj.1, hj.2, hj3, hj4]), hj.1, hj.2, hj3, hj4])
    (by rw [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, h1, hu₃_1, hu₄_1]
        ring)
    (by rw [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, hx, hu₃_x, hu₄_x]
        ring)
    (by rw [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, hy, hu₃_y, hu₄_y]
        ring)
  rw [sub_eq_zero.mp hrem0]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span hu₃_rel))
    (Submodule.smul_mem _ _ (Submodule.subset_span hu₄_rel))

private theorem isHyperedgeRelation_mem_rowSpace {a : Fin n ↪ R2}
    {w : Fin n → ℝ} (hw : IsHyperedgeRelation a w) : w ∈ rowSpace (rigidityMatrix a) := by
  classical
  rcases hw with ⟨s, h_edge, hsupp, h1, hx, hy⟩
  rcases h_edge with ⟨hcard, hcol⟩ | ⟨hcard, hncol, i, j, k, l, hij, hkl, hs_eq, c, hc, hvec⟩
  · rcases Finset.card_eq_three.mp hcard with ⟨i₁, i₂, i₃, h₁₂, h₁₃, h₂₃, rfl⟩
    obtain ⟨lam, ha₃⟩ := collinear_triple_ratio (i₁ := i₁) (i₂ := i₂) (i₃ := i₃) a hcol
      (mem_coe_image (by simp)) (mem_coe_image (by simp)) (mem_coe_image (by simp)) h₁₂
    have hlam0 : lam ≠ 0 := by
      rintro rfl; apply a.injective.ne h₁₃.symm; simpa [sub_eq_zero] using ha₃
    let p : ParallelSecantPair a := ⟨i₁, i₃, i₁, i₂, h₁₃, h₁₂,
      areParallelVec_iff.mpr ⟨lam, hlam0, ha₃⟩⟩
    obtain ⟨hr1, hrx, hry⟩ := row_dot_affine_coords_zero a p
    have hsf := scalingFactor_eq_of_smul (p := p) ha₃
    have hdiff0 : w - w i₃ • (rigidityMatrix a).row p = 0 := eq_zero_of_affine_dep_pair (a := a) h₁₂
      (fun m hm ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        by_cases hm3 : m = i₃
        · subst hm3; simp [rigidityMatrix_row, hsf, p, h₁₃, h₂₃]
        · simp [rigidityMatrix_row, hsf, p, hsupp m (by simp [hm.1, hm.2, hm3]), hm.1, hm.2, hm3])
      (by rw [sub_dotProduct, smul_dotProduct, h1, hr1]; ring)
      (by rw [sub_dotProduct, smul_dotProduct, hx, hrx]; ring)
      (by rw [sub_dotProduct, smul_dotProduct, hy, hry]; ring)
    rw [sub_eq_zero.mp hdiff0]; exact Submodule.smul_mem _ _ (row_mem_rowSpace (rigidityMatrix a) p)
  · subst hs_eq
    have hne13 : ∀ {x y z u : Fin n}, ({x, y, z, u} : Finset (Fin n)).card = 4 → x ≠ z := by
      rintro x y z u hc rfl; have := Finset.card_le_three (a := x) (b := y) (c := u)
      rw [show ({x, y, x, u} : Finset (Fin n)) = {x, y, u} by ext; simp; tauto] at hc; omega
    have hik : i ≠ k := hne13 hcard
    have hil : i ≠ l := hne13 ((congrArg Finset.card
      (by ext m; simp; tauto : ({i, j, k, l} : Finset (Fin n)) = {i, j, l, k})).symm.trans hcard)
    have hjk : j ≠ k := hne13 ((congrArg Finset.card
      (by ext m; simp; tauto : ({i, j, k, l} : Finset (Fin n)) = {j, i, k, l})).symm.trans hcard)
    have hjl : j ≠ l := hne13 ((congrArg Finset.card
      (by ext m; simp; tauto : ({i, j, k, l} : Finset (Fin n)) = {j, i, l, k})).symm.trans hcard)
    let p : ParallelSecantPair a := ⟨i, j, k, l, hij, hkl, areParallelVec_iff.mpr ⟨c, hc, hvec⟩⟩
    have hsf := scalingFactor_eq_of_smul (p := p) hvec
    let r := (rigidityMatrix a).row p; let w' := w + w i • r
    obtain ⟨hr1, hrx, hry⟩ := row_dot_affine_coords_zero a p
    have hw'supp : ∀ m ∉ ({j, k, l} : Finset (Fin n)), w' m = 0 := fun m hm ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      by_cases hmi : m = i
      · subst hmi; simp [w', r, rigidityMatrix_row, hsf, p, hij, hik, hil]
      · simp [w', r, rigidityMatrix_row, hsf, p, hsupp m (by simp [hmi, hm.1, hm.2.1, hm.2.2]),
          hmi, hm.1, hm.2.1, hm.2.2]
    have hw'dot : ∀ v : Fin n → ℝ, w ⬝ᵥ v = 0 → r ⬝ᵥ v = 0 →
        w' j * v j + w' k * v k + w' l * v l = 0 := fun v hwv hrv ↦ by
      have hs : w' ⬝ᵥ v = w' j * v j + w' k * v k + w' l * v l := by
        rw [dotProduct_eq_sum_sub hw'supp, Finset.sum_insert (by simp [hjk, hjl]),
          Finset.sum_pair hkl]; ring
      rw [← hs]; dsimp only [w', r]; rw [add_dotProduct, smul_dotProduct, hwv, hrv]; ring
    have hind := affineIndependent_iff.mp (affineIndependent_iff_not_collinear_set.mpr
      (not_collinear_triple_of_four_parallel hncol hc hvec).1)
    have hsum1 : w' j + w' k + w' l = 0 := by simpa using hw'dot (onesVec n) h1 hr1
    have hsumx : w' j * a j 0 + w' k * a k 0 + w' l * a l 0 = 0 := hw'dot (xCoordVec a) hx hrx
    have hsumy : w' j * a j 1 + w' k * a k 1 + w' l * a l 1 = 0 := hw'dot (yCoordVec a) hy hry
    have hall0 := hind Finset.univ ![w' j, w' k, w' l] (by simp [Fin.sum_univ_three]; linarith)
      (by ext coord; fin_cases coord <;>
          simp [Fin.sum_univ_three, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] <;> linarith)
    have hj0 : w' j = 0 := by simpa using hall0 0 (Finset.mem_univ 0)
    have hk0 : w' k = 0 := by simpa using hall0 1 (Finset.mem_univ 1)
    have hl0 : w' l = 0 := by simpa using hall0 2 (Finset.mem_univ 2)
    have hw_eq : w = (-w i) • r := by
      ext m; have hm0 : w' m = 0 := by
        by_cases hmj : m = j; · exact hmj ▸ hj0
        by_cases hmk : m = k; · exact hmk ▸ hk0
        by_cases hml : m = l; · exact hml ▸ hl0
        exact hw'supp m (by simp [hmj, hmk, hml])
      have : w m + w i * r m = 0 := hm0; simp only [Pi.smul_apply, smul_eq_mul]; linarith
    rw [hw_eq]; exact Submodule.smul_mem _ _ (row_mem_rowSpace (rigidityMatrix a) p)

private theorem collinear_of_parallel_secants_in_three {a : Fin n ↪ R2}
    {p : ParallelSecantPair a} {s : Finset (Fin n)} (hs : s = {p.i₁, p.j₁, p.i₂, p.j₂})
    (hsc : s.card = 3) : Collinear ℝ ((s.image a : Finset _) : Set R2) := by
  classical
  have hnot_disj : ¬ Disjoint ({p.i₁, p.j₁} : Finset (Fin n)) {p.i₂, p.j₂} := fun hdisj ↦ by
    have h4 : s.card = 4 := by
      rw [show s = ({p.i₁, p.j₁} : Finset (Fin n)) ∪ {p.i₂, p.j₂} by ext x; simp [hs]; tauto,
        Finset.card_union_of_disjoint hdisj, Finset.card_pair p.ne₁, Finset.card_pair p.ne₂]
    omega
  rcases Finset.not_disjoint_iff.mp hnot_disj with ⟨x, hx1, hx2⟩
  set v := a p.j₂ - a p.i₂
  have hseg : ∀ {u w : Fin n} {r : ℝ}, a w - a u = r • v →
      x ∈ ({u, w} : Finset (Fin n)) → ∀ y ∈ ({u, w} : Finset (Fin n)),
      ∃ t : ℝ, a y = t • v +ᵥ a x := by
    intro u w r hr hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨r, by rw [vadd_eq_add, ← hr]; abel⟩
    · exact ⟨-r, by rw [vadd_eq_add, neg_smul, ← hr]; abel⟩
    · exact ⟨0, by simp⟩
  rw [collinear_iff_of_mem (p₀ := a x) (by
    rw [hs]; simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
    rcases hx1 with rfl | rfl <;> simp)]
  refine ⟨v, fun q hq ↦ ?_⟩
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, hs, Finset.mem_insert,
    Finset.mem_singleton] at hq
  rcases hq with ⟨m, hm1 | hm1 | hm2 | hm2, rfl⟩
  · exact hseg (scalingFactor_spec a p) hx1 m (by simp [hm1])
  · exact hseg (scalingFactor_spec a p) hx1 m (by simp [hm1])
  · exact hseg (one_smul ℝ v).symm hx2 m (by simp [hm2])
  · exact hseg (one_smul ℝ v).symm hx2 m (by simp [hm2])

/-- The row space of $R(A)$ coincides with the span of the affine dependencies on collinear
triples and non-collinear parallel-secant $4$-tuples. -/
theorem span_isHyperedgeRelation_eq_rowSpace (a : Fin n ↪ R2) :
    Submodule.span ℝ { w | IsHyperedgeRelation a w } = rowSpace (rigidityMatrix a) := by
  classical
  refine le_antisymm (Submodule.span_le.mpr fun _ hw ↦ isHyperedgeRelation_mem_rowSpace hw) ?_
  rw [rowSpace_def, Submodule.span_le]; rintro _ ⟨p, rfl⟩
  let s : Finset (Fin n) := {p.i₁, p.j₁, p.i₂, p.j₂}
  obtain ⟨hr1, hrx, hry⟩ := row_dot_affine_coords_zero a p
  have hsupp : ∀ m ∉ s, (rigidityMatrix a).row p m = 0 := fun m hm ↦ by
    simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    change rigidityMatrix a p m = 0; simp [rigidityMatrix_apply, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2]
  have hsub₁ : ({p.i₁, p.j₁} : Finset (Fin n)) ⊆ s := by intro x hx; simp [s] at hx ⊢; tauto
  have hcard_ge : 2 ≤ s.card := (Finset.card_pair p.ne₁).symm ▸ Finset.card_le_card hsub₁
  have hcard_le : s.card ≤ 4 :=
    le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (Finset.card_le_three))
  interval_cases hsc : s.card
  · have hs_eq : s = {p.i₁, p.j₁} :=
      (Finset.eq_of_subset_of_card_le hsub₁ (by rw [hsc, Finset.card_pair p.ne₁])).symm
    rw [eq_zero_of_affine_dep_pair (a := a) p.ne₁ (fun m hm ↦ hsupp m (hs_eq.symm ▸ hm))
      hr1 hrx hry]
    exact Submodule.zero_mem _
  · exact Submodule.subset_span
      ⟨s, Or.inl ⟨hsc, collinear_of_parallel_secants_in_three rfl hsc⟩, hsupp, hr1, hrx, hry⟩
  · by_cases hcol : Collinear ℝ ((s.image a : Finset _) : Set R2)
    · exact collinear_four_dep_mem_span_triple hsc hcol hsupp hr1 hrx hry
    · exact Submodule.subset_span ⟨s, Or.inr ⟨hsc, hcol, p.i₁, p.j₁, p.i₂, p.j₂, p.ne₁, p.ne₂, rfl,
        scalingFactor a p, scalingFactor_ne_zero a p, scalingFactor_spec a p⟩, hsupp, hr1, hrx, hry⟩

/-- `z ∈ ker R(A)` iff its restriction to every rigidity hyperedge is affine. -/
theorem mem_ker_rigidityMatrix_iff_forall_isAffineOn (a : Fin n ↪ R2) (z : Fin n → ℝ) :
    z ∈ LinearMap.ker (rigidityMatrix a).mulVecLin ↔
      ∀ s : Finset (Fin n), IsRigidityHyperedge a s → IsAffineOn a z s := by
  classical
  constructor
  · intro hz s hs; rw [isAffineOn_iff_exists_coords]
    rcases hs with ⟨hcard, hcol⟩ | ⟨hcard, hncol, i, j, k, l, hij, hkl, hs_eq, c, hc, hvec⟩
    · rcases Finset.card_eq_three.mp hcard with ⟨i₁, i₂, i₃, h₁₂, h₁₃, h₂₃, rfl⟩
      obtain ⟨lam, ha₃⟩ := collinear_triple_ratio a hcol
        (mem_coe_image (Finset.mem_insert_self i₁ _))
        (mem_coe_image (Finset.mem_insert_of_mem (Finset.mem_insert_self i₂ _)))
        (mem_coe_image (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_singleton_self i₃)))) h₁₂
      have hlam0 : lam ≠ 0 := by
        rintro rfl; apply a.injective.ne h₁₃.symm; simpa [sub_eq_zero] using ha₃
      let p : ParallelSecantPair a := ⟨i₁, i₃, i₁, i₂, h₁₃, h₁₂,
        areParallelVec_iff.mpr ⟨lam, hlam0, ha₃⟩⟩
      have hker : z i₃ - z i₁ - lam * (z i₂ - z i₁) = 0 := by
        have h0 := congrFun (LinearMap.mem_ker.mp hz) p
        rwa [Pi.zero_apply, Matrix.mulVecLin_apply, rigidityMatrix_mulVec_apply,
          scalingFactor_eq_of_smul (p := p) ha₃] at h0
      have hfit : ∀ d : Fin 2, a i₂ d - a i₁ d ≠ 0 →
          ∃ α β γ : ℝ, ∀ m ∈ ({i₁, i₂, i₃} : Finset (Fin n)),
            z m = α * a m 0 + β * a m 1 + γ := fun d hd ↦ by
        let sl := (z i₂ - z i₁) / (a i₂ d - a i₁ d); let γ := z i₁ - sl * a i₁ d
        have hd3 : a i₃ d - a i₁ d = lam * (a i₂ d - a i₁ d) := by simpa using congrArg (· d) ha₃
        have hvals : ∀ m ∈ ({i₁, i₂, i₃} : Finset (Fin n)), z m = sl * a m d + γ := by
          rintro m hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · simp [γ]
          · dsimp only [sl, γ]; field_simp; ring
          · dsimp only [sl, γ]
            rw [show z m = z i₁ + lam * (z i₂ - z i₁) by linarith,
              show a m d = a i₁ d + lam * (a i₂ d - a i₁ d) by linarith]; field_simp; ring
        fin_cases d
        · exact ⟨sl, 0, γ, fun m hm ↦ by simpa using hvals m hm⟩
        · exact ⟨0, sl, γ, fun m hm ↦ by simpa using hvals m hm⟩
      by_cases hx12 : a i₂ 0 - a i₁ 0 = 0
      · refine hfit 1 fun hy0 ↦ a.injective.ne h₁₂.symm ?_
        ext coord; fin_cases coord <;> simp [sub_eq_zero.mp hx12, sub_eq_zero.mp hy0]
      · exact hfit 0 hx12
    · subst hs_eq
      obtain ⟨α, β, γ, h_i, h_j, h_k⟩ := affine_coords_of_three_noncollinear
        (not_collinear_triple_of_four_parallel hncol hc hvec).2 (z i) (z j) (z k)
      let p : ParallelSecantPair a := ⟨i, j, k, l, hij, hkl, areParallelVec_iff.mpr ⟨c, hc, hvec⟩⟩
      have hker : z j - z i - c * (z l - z k) = 0 := by
        have h0 := congrFun (LinearMap.mem_ker.mp hz) p
        rwa [Pi.zero_apply, Matrix.mulVecLin_apply, rigidityMatrix_mulVec_apply,
          scalingFactor_eq_of_smul (p := p) hvec] at h0
      have hx0 := congrArg (· (0 : Fin 2)) hvec; have hy0 := congrArg (· (1 : Fin 2)) hvec
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hx0 hy0
      have h_l : z l = α * a l 0 + β * a l 1 + γ := mul_left_cancel₀ hc <| by
        rw [h_i, h_j, h_k] at hker; linear_combination -hker + α * hx0 + β * hy0
      refine ⟨α, β, γ, fun m hm ↦ ?_⟩; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hm | hm | hm | hm <;> rw [hm] <;> assumption
  · intro hall; rw [LinearMap.mem_ker]; ext p; rw [Pi.zero_apply, Matrix.mulVecLin_apply]
    have hmem : (rigidityMatrix a).row p ∈ Submodule.span ℝ { w | IsHyperedgeRelation a w } := by
      rw [span_isHyperedgeRelation_eq_rowSpace]; exact row_mem_rowSpace (rigidityMatrix a) p
    change (rigidityMatrix a).row p ⬝ᵥ z = 0
    refine Submodule.span_induction (fun w ⟨s, hs, hsupp, h1, hx, hy⟩ ↦ ?_) (zero_dotProduct z)
      (fun _ _ _ _ hu hv ↦ by rw [add_dotProduct, hu, hv, add_zero])
      (fun c _ _ hu ↦ by rw [smul_dotProduct, hu, smul_zero]) hmem
    rcases (isAffineOn_iff_exists_coords a z s).mp (hall s hs) with ⟨α, β, γ, haff⟩
    have hsplit : w ⬝ᵥ z =
        α * (w ⬝ᵥ xCoordVec a) + β * (w ⬝ᵥ yCoordVec a) + γ * (w ⬝ᵥ onesVec n) := by
      simp only [dotProduct, xCoordVec_apply, yCoordVec_apply, onesVec_apply, Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_; by_cases hm : m ∈ s
      · rw [haff m hm]; ring
      · rw [hsupp m hm]; ring
    rw [hsplit, hx, hy, h1]; ring

end Hypergraph

/-! ### Secant-Direction Blocks $R_\ell(A)$ and Directional Rank -/

section DirectionalBlocks
variable {n : ℕ}

/-- Projective direction determined by $a_j - a_i$ (defaulting to $e_0$ on the diagonal). -/
noncomputable def pairDir (a : Fin n ↪ R2) (i j : Fin n) : ℙ ℝ R2 := by
  classical
  exact if hij : i = j then Projectivization.mk ℝ (EuclideanSpace.single (0 : Fin 2) 1) (by
      intro h0; have := congrArg (· (0 : Fin 2)) h0; simp at this)
  else Projectivization.mk ℝ (a j - a i) (sub_ne_zero.mpr (a.injective.ne (Ne.symm hij)))

theorem pairDir_of_ne {a : Fin n ↪ R2} {i j : Fin n} (hij : i ≠ j) :
    pairDir a i j =
      Projectivization.mk ℝ (a j - a i) (sub_ne_zero.mpr (a.injective.ne hij.symm)) := by
  simp [pairDir, hij]

theorem pairDir_symm (a : Fin n ↪ R2) (i j : Fin n) : pairDir a i j = pairDir a j i := by
  by_cases hij : i = j; · subst hij; rfl
  rw [pairDir_of_ne hij, pairDir_of_ne (Ne.symm hij),
    projectivization_mk_eq_iff_areParallelVec, areParallelVec_iff]
  exact ⟨-1, by norm_num, by rw [neg_one_smul, neg_sub]⟩

/-- The secant-direction block $\mathcal{E}_\ell(A)$ of unordered pairs $\{i, j\}$ ($i \neq j$)
whose secant $a_j - a_i$ has projective direction $\ell$. -/
noncomputable def secantBlock (a : Fin n ↪ R2) (ℓ : ℙ ℝ R2) : Finset (Sym2 (Fin n)) := by
  classical
  exact Finset.univ.filter fun e ↦
    Sym2.lift ⟨fun i j ↦ i ≠ j ∧ pairDir a i j = ℓ,
      fun i j ↦ propext ⟨fun h ↦ ⟨h.1.symm, (pairDir_symm a i j).symm.trans h.2⟩,
        fun h ↦ ⟨h.1.symm, (pairDir_symm a i j).trans h.2⟩⟩⟩ e

@[simp] theorem mem_secantBlock_iff {a : Fin n ↪ R2} {ℓ : ℙ ℝ R2} {i j : Fin n} (hij : i ≠ j) :
    s(i, j) ∈ secantBlock a ℓ ↔
      Projectivization.mk ℝ (a j - a i) (sub_ne_zero.mpr (a.injective.ne hij.symm)) = ℓ := by
  classical
  change s(i, j) ∈ Finset.univ.filter _ ↔ _; rw [Finset.mem_filter]; simp [hij, pairDir_of_ne hij]

theorem ne_of_mem_secantBlock {a : Fin n ↪ R2} {ℓ : ℙ ℝ R2} {i j : Fin n}
    (h : s(i, j) ∈ secantBlock a ℓ) : i ≠ j := by
  by_contra heq; subst heq; classical
  change s(i, i) ∈ Finset.univ.filter _ at h; rw [Finset.mem_filter] at h; exact h.2.1 rfl

theorem secantBlock_disjoint {a : Fin n ↪ R2} {ℓ₁ ℓ₂ : ℙ ℝ R2} (hne : ℓ₁ ≠ ℓ₂) :
    Disjoint (secantBlock a ℓ₁) (secantBlock a ℓ₂) := by
  rw [Finset.disjoint_left]; intro e he₁ he₂; induction e using Sym2.ind with
  | _ i j =>
    have hij := ne_of_mem_secantBlock he₁; rw [mem_secantBlock_iff hij] at he₁ he₂
    exact hne (he₁.symm.trans he₂)

theorem mem_secantDirections_iff_secantBlock_nonempty {a : Fin n ↪ R2} {ℓ : ℙ ℝ R2} :
    ℓ ∈ secantDirections (ptFinset a) ↔ (secantBlock a ℓ).Nonempty := by
  rw [mem_secantDirections_iff]; constructor
  · rintro ⟨p, hp, q, hq, hpq, rfl⟩
    rcases mem_ptFinset_iff.mp hp with ⟨i, rfl⟩; rcases mem_ptFinset_iff.mp hq with ⟨j, rfl⟩
    exact ⟨s(i, j), (mem_secantBlock_iff fun h ↦ hpq (congrArg a h)).mpr rfl⟩
  · rintro ⟨e, he⟩; induction e using Sym2.ind with
    | _ i j =>
      have hij := ne_of_mem_secantBlock he
      exact ⟨a i, apply_mem_ptFinset a i, a j, apply_mem_ptFinset a j,
        a.injective.ne hij, (mem_secantBlock_iff hij).mp he⟩

/-- Parallel secant pairs whose secants lie in the direction block $\mathcal{E}_\ell(A)$,
indexing the rows of $R_\ell(A)$. -/
@[ext]
structure DirectionalSecantPair (a : Fin n ↪ R2) (ℓ : ℙ ℝ R2) : Type where
  /-- Underlying parallel secant pair. -/
  pair : ParallelSecantPair a
  inBlock : s(pair.i₁, pair.j₁) ∈ secantBlock a ℓ

private instance instFiniteDirectionalSecantPair (a : Fin n ↪ R2) (ℓ : ℙ ℝ R2) :
    Finite (DirectionalSecantPair a ℓ) :=
  Finite.of_injective DirectionalSecantPair.pair fun _ _ h ↦ DirectionalSecantPair.ext h

/-- The directional rigidity matrix $R_\ell(A)$, consisting of the rows of $R(A)$ generated by
pairs of secants in $\mathcal{E}_\ell(A)$. -/
noncomputable def directionalRigidityMatrix (a : Fin n ↪ R2) (ℓ : ℙ ℝ R2) :
    Matrix (DirectionalSecantPair a ℓ) (Fin n) ℝ :=
  (rigidityMatrix a).submatrix DirectionalSecantPair.pair id
theorem directionalRigidityMatrix_def (a : Fin n ↪ R2) (ℓ : ℙ ℝ R2) :
    directionalRigidityMatrix a ℓ =
      (rigidityMatrix a).submatrix DirectionalSecantPair.pair id := by rfl
@[simp] theorem directionalRigidityMatrix_row (a : Fin n ↪ R2) (ℓ : ℙ ℝ R2)
    (p : DirectionalSecantPair a ℓ) :
    (directionalRigidityMatrix a ℓ).row p = (rigidityMatrix a).row p.pair := by rfl

/-- The row space of $R(A)$ is the supremum of the row spaces of the directional blocks
$R_\ell(A)$ over $\ell \in \mathcal{D}(A)$. -/
theorem rowSpace_rigidityMatrix_eq_iSup_directional (a : Fin n ↪ R2) :
    rowSpace (rigidityMatrix a) =
      ⨆ ℓ ∈ secantDirections (ptFinset a), rowSpace (directionalRigidityMatrix a ℓ) := by
  refine le_antisymm ?_ (iSup₂_le fun ℓ _ ↦ by
    rw [rowSpace_def, Submodule.span_le]; rintro _ ⟨q, rfl⟩
    exact row_mem_rowSpace (rigidityMatrix a) q.pair)
  rw [rowSpace_def, Submodule.span_le]; rintro _ ⟨p, rfl⟩
  let ℓ := Projectivization.mk ℝ (a p.j₁ - a p.i₁) (sub_ne_zero.mpr (a.injective.ne p.ne₁.symm))
  have hℓ : ℓ ∈ secantDirections (ptFinset a) := mem_secantDirections_iff.mpr
    ⟨a p.i₁, apply_mem_ptFinset a _, a p.j₁, apply_mem_ptFinset a _, a.injective.ne p.ne₁, rfl⟩
  let q : DirectionalSecantPair a ℓ := ⟨p, (mem_secantBlock_iff p.ne₁).mpr rfl⟩
  exact Submodule.mem_iSup_of_mem ℓ (Submodule.mem_iSup_of_mem hℓ
    (by simpa using row_mem_rowSpace (directionalRigidityMatrix a ℓ) q))

/-- Directional nullity formula: for every secant direction $\ell \in \mathcal{D}(A)$,
$\dim \ker R_\ell(A) = n_A(\ell) + 1$. -/
theorem finrank_ker_directionalRigidityMatrix {a : Fin n ↪ R2}
    {ℓ : ℙ ℝ R2} (hℓ : ℓ ∈ secantDirections (ptFinset a)) :
    Module.finrank ℝ (LinearMap.ker (directionalRigidityMatrix a ℓ).mulVecLin) =
      lineProjectionCount (ptFinset a) ℓ + 1 := by
  classical
  induction ℓ using Projectivization.ind with
  | h u hu =>
    let ℓ := Projectivization.mk ℝ u hu
    rcases mem_secantDirections_iff.mp hℓ with ⟨p₀, hp₀, q₀, hq₀, hpq₀, hdir₀⟩
    rcases mem_ptFinset_iff.mp hp₀ with ⟨i₀, rfl⟩; rcases mem_ptFinset_iff.mp hq₀ with ⟨j₀, rfl⟩
    have hij₀ : i₀ ≠ j₀ := fun h ↦ hpq₀ (congrArg a h)
    rcases (projectivization_mk_eq_iff_areParallelVec _ _ _ _).mp hdir₀ with ⟨c₀, hc₀, hvec₀⟩
    let φ : R2 →ₗ[ℝ] ℝ := (⟪u, u⟫⁻¹ : ℝ) • (innerSL ℝ u).toLinearMap
    have hφu : φ u = 1 := inv_mul_cancel₀ (inner_self_ne_zero.mpr hu)
    let Q := ℓ.submodule.mkQ '' (ptFinset a : Set R2)
    have hQfin : Q.Finite := (ptFinset a).finite_toSet.image _; let _ : Fintype Q := hQfin.fintype
    have hQcard : Fintype.card Q = lineProjectionCount (ptFinset a) ℓ := by
      rw [lineProjectionCount_def, Set.ncard_eq_toFinset_card Q hQfin]
      exact Fintype.card_of_finset' hQfin.toFinset fun _ ↦ hQfin.mem_toFinset
    let qOf (i : Fin n) : Q :=
      ⟨ℓ.submodule.mkQ (a i), ⟨a i, Finset.mem_coe.mpr (apply_mem_ptFinset a i), rfl⟩⟩
    have hqOf_eq_iff : ∀ i j : Fin n, qOf i = qOf j ↔ ∃ c : ℝ, a j - a i = c • u := fun i j ↦ by
      rw [Subtype.ext_iff]; dsimp [qOf]; by_cases hij : i = j
      · subst hij; exact ⟨fun _ ↦ ⟨0, by simp⟩, fun _ ↦ rfl⟩
      · have hmk := mkQ_eq_iff_projectivization_mk_eq (a i) (a j) (a.injective.ne hij) ℓ
        rw [projectivization_mk_eq_iff_areParallelVec, areParallelVec_iff] at hmk
        change ℓ.submodule.mkQ (a i) = ℓ.submodule.mkQ (a j) ↔ _; rw [hmk]
        exact ⟨fun ⟨c, _, hc⟩ ↦ ⟨c, hc⟩, fun ⟨c, hc⟩ ↦ ⟨c, by
          rintro rfl
          exact a.injective.ne (Ne.symm hij) (sub_eq_zero.mp (hc.trans (zero_smul ℝ u))), hc⟩⟩
    have hq_surj : ∀ L : Q, ∃ i : Fin n, qOf i = L := fun L ↦ by
      rcases L.2 with ⟨p, hp, hLp⟩
      rcases mem_ptFinset_iff.mp (Finset.mem_coe.mp hp) with ⟨i, rfl⟩
      exact ⟨i, Subtype.ext hLp⟩
    let Ψ : (ℝ × (Q → ℝ)) →ₗ[ℝ] (Fin n → ℝ) :=
      { toFun := fun sg i ↦ sg.1 * φ (a i) + sg.2 (qOf i),
        map_add' := fun _ _ ↦ by ext i; simp [add_mul]; ring,
        map_smul' := fun _ _ ↦ by ext i; simp; ring }
    have hΨ_inj : Function.Injective Ψ := by
      rw [injective_iff_map_eq_zero]; rintro ⟨σ, γ⟩ h0
      have hi₀_eq := congrFun h0 i₀; have hj₀_eq := congrFun h0 j₀
      simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
        (hqOf_eq_iff i₀ j₀).mpr ⟨c₀, hvec₀⟩] at hi₀_eq hj₀_eq
      have hφ0 : φ (a j₀ - a i₀) = c₀ := by rw [hvec₀, map_smul, hφu, smul_eq_mul, mul_one]
      have hσ : σ = 0 := (mul_eq_zero.mp (by rw [← hφ0, map_sub]; linarith)).resolve_right hc₀
      ext; · exact hσ
      · rename_i L; obtain ⟨i, hLi⟩ := hq_surj L; simpa [Ψ, hσ, hLi] using congrFun h0 i
    have hΨ_range : LinearMap.range Ψ =
        LinearMap.ker (directionalRigidityMatrix a ℓ).mulVecLin := by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨⟨σ, γ⟩, rfl⟩; rw [LinearMap.mem_ker]; ext row
        rw [Pi.zero_apply, Matrix.mulVecLin_apply, show (directionalRigidityMatrix a ℓ).mulVec
          (Ψ (σ, γ)) row = (directionalRigidityMatrix a ℓ).row row ⬝ᵥ Ψ (σ, γ) from rfl,
          directionalRigidityMatrix_row, rigidityMatrix_row]
        simp only [sub_dotProduct, smul_dotProduct, single_dotProduct, one_mul, smul_eq_mul]
        rcases (projectivization_mk_eq_iff_areParallelVec _ _ _ _).mp
          ((mem_secantBlock_iff row.pair.ne₁).mp row.inBlock) with ⟨c, _, hc⟩
        have hq1 : qOf row.pair.i₁ = qOf row.pair.j₁ := (hqOf_eq_iff _ _).mpr ⟨c, hc⟩
        have hq2 : qOf row.pair.i₂ = qOf row.pair.j₂ := (hqOf_eq_iff _ _).mpr
          ⟨c / scalingFactor a row.pair, by
            have := congrArg ((scalingFactor a row.pair)⁻¹ • ·)
              ((scalingFactor_spec a row.pair).symm.trans hc)
            rwa [smul_smul, inv_mul_cancel₀ (scalingFactor_ne_zero a row.pair), one_smul,
              smul_smul, ← div_eq_inv_mul] at this⟩
        have hφ_rel := congrArg φ (scalingFactor_spec a row.pair)
        simp only [map_sub, map_smul, smul_eq_mul] at hφ_rel
        simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, hq1, hq2]; linear_combination σ * hφ_rel
      · intro z hz; rw [LinearMap.mem_ker] at hz; let σ : ℝ := (z j₀ - z i₀) / c₀
        have hfibre : ∀ i j : Fin n, qOf i = qOf j → z j - z i = σ * φ (a j - a i) := by
          intro i j hqij; by_cases hij : i = j; · subst hij; simp
          have hdir_ij := (mkQ_eq_iff_projectivization_mk_eq (a i) (a j) (a.injective.ne hij) ℓ).mp
            (congrArg Subtype.val hqij)
          rcases (projectivization_mk_eq_iff_areParallelVec _ _ _ _).mp hdir_ij with ⟨c, hc, hv⟩
          have hrel : a j - a i = (c / c₀) • (a j₀ - a i₀) := by
            rw [hv, hvec₀, smul_smul, div_mul_cancel₀ _ hc₀]
          let row : DirectionalSecantPair a ℓ :=
            ⟨⟨i, j, i₀, j₀, hij, hij₀, areParallelVec_iff.mpr ⟨c / c₀, div_ne_zero hc hc₀, hrel⟩⟩,
              (mem_secantBlock_iff hij).mpr hdir_ij⟩
          have hrow0 : (directionalRigidityMatrix a ℓ).row row ⬝ᵥ z = 0 := congrFun hz row
          rw [directionalRigidityMatrix_row, rigidityMatrix_row,
            scalingFactor_eq_of_smul (p := row.pair) hrel] at hrow0
          simp only [sub_dotProduct, smul_dotProduct, single_dotProduct, one_mul,
            smul_eq_mul, row] at hrow0
          rw [hv, map_smul, hφu, smul_eq_mul, mul_one,
            show z j - z i = (c / c₀) * (z j₀ - z i₀) by linarith]; dsimp [σ]; field_simp
        let rep (L : Q) : Fin n := Classical.choose (hq_surj L)
        refine ⟨(σ, fun L ↦ z (rep L) - σ * φ (a (rep L))), ?_⟩; ext i
        have hf := hfibre (rep (qOf i)) i (Classical.choose_spec (hq_surj (qOf i)))
        rw [map_sub] at hf; simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk]; linarith
    rw [← hΨ_range, LinearMap.finrank_range_of_inj hΨ_inj, Module.finrank_prod,
      Module.finrank_self, Module.finrank_pi, hQcard, add_comm]

/-- Directional rank formula: for every secant direction $\ell \in \mathcal{D}(A)$,
$\mathrm{rank}\,R_\ell(A) = n - n_A(\ell) - 1$. -/
theorem rank_directionalRigidityMatrix {a : Fin n ↪ R2}
    {ℓ : ℙ ℝ R2} (hℓ : ℓ ∈ secantDirections (ptFinset a)) :
    (directionalRigidityMatrix a ℓ).rank = n - lineProjectionCount (ptFinset a) ℓ - 1 := by
  have hrk := rank_add_finrank_ker (directionalRigidityMatrix a ℓ)
  rw [finrank_ker_directionalRigidityMatrix hℓ] at hrk; omega

/-- A non-collinear configuration $A$ of $n$ points is all-even if and only if $n$ is even and
$\mathrm{rank}\,R_\ell(A)$ is odd for every secant direction $\ell$. -/
theorem isAllEven_iff_even_and_odd_directional_rank {a : Fin n ↪ R2}
    (hcol : ¬ Collinear ℝ (ptFinset a : Set R2)) :
    IsAllEven (ptFinset a) ↔
      Even n ∧ ∀ ℓ ∈ secantDirections (ptFinset a), Odd (directionalRigidityMatrix a ℓ).rank := by
  have hn3 := three_le_of_not_collinear hcol
  have hne : (ptFinset a).Nonempty := Finset.card_pos.mp (by rw [card_ptFinset]; omega)
  have hle : ∀ ℓ ∈ secantDirections (ptFinset a), lineProjectionCount (ptFinset a) ℓ + 1 ≤ n :=
    fun ℓ hℓ ↦ by
      have := rank_add_finrank_ker (directionalRigidityMatrix a ℓ)
      rw [finrank_ker_directionalRigidityMatrix hℓ] at this; omega
  rw [isAllEven_finTwo_iff_even_card_and_secantDirections, card_ptFinset]
  refine ⟨fun ⟨he, _, hall⟩ ↦ ⟨he, fun ℓ hℓ ↦ ?_⟩, fun ⟨he, hodd⟩ ↦ ⟨he, hne, fun ℓ hℓ ↦ ?_⟩⟩
  · have := hle ℓ hℓ; rw [rank_directionalRigidityMatrix hℓ]
    rcases he with ⟨k, rfl⟩; rcases hall ℓ hℓ with ⟨m, hm⟩; exact ⟨k - m - 1, by omega⟩
  · have ho := hodd ℓ hℓ; have := hle ℓ hℓ; rw [rank_directionalRigidityMatrix hℓ] at ho
    rcases he with ⟨k, rfl⟩; rcases ho with ⟨m, hm⟩; exact ⟨k - m - 1, by omega⟩

end DirectionalBlocks

/-! ### Combinatorial and Affine Reconstruction -/

section Reconstruction
variable {n : ℕ}

/-- Intrinsic parallelism relation on pairs of distinct indices determined by a row-space
submodule $W \subseteq \mathbb{R}^n$: $(i, j) \sim_W (k, l)$ iff $\mathbf{e}_j - \mathbf{e}_i -
\lambda(\mathbf{e}_l - \mathbf{e}_k) \in W$ for some $\lambda \neq 0$. -/
def rowSpaceParallel (W : Submodule ℝ (Fin n → ℝ)) (i j k l : Fin n) : Prop :=
  ∃ c : ℝ, c ≠ 0 ∧ ((Pi.single j (1 : ℝ) : Fin n → ℝ) - Pi.single i (1 : ℝ) -
    c • (Pi.single l (1 : ℝ) - Pi.single k (1 : ℝ))) ∈ W
theorem rowSpaceParallel_def (W : Submodule ℝ (Fin n → ℝ)) (i j k l : Fin n) :
    rowSpaceParallel W i j k l = ∃ c : ℝ, c ≠ 0 ∧
      ((Pi.single j (1 : ℝ) : Fin n → ℝ) - Pi.single i (1 : ℝ) -
        c • (Pi.single l (1 : ℝ) - Pi.single k (1 : ℝ))) ∈ W := by rfl

/-- For $i \neq j$, $k \neq l$, and $\lambda \neq 0$, $a_j - a_i = \lambda(a_l - a_k)$ iff
$\mathbf{e}_j - \mathbf{e}_i - \lambda(\mathbf{e}_l - \mathbf{e}_k) \in \mathrm{row}\,R(A)$. -/
theorem mem_rowSpace_rigidityMatrix_iff (a : Fin n ↪ R2)
    {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l) {c : ℝ} (hc : c ≠ 0) :
    a j - a i = c • (a l - a k) ↔ ((Pi.single j (1 : ℝ) : Fin n → ℝ) - Pi.single i (1 : ℝ) -
      c • (Pi.single l (1 : ℝ) - Pi.single k (1 : ℝ))) ∈ rowSpace (rigidityMatrix a) := by
  constructor
  · intro hvec
    let p : ParallelSecantPair a := ⟨i, j, k, l, hij, hkl, areParallelVec_iff.mpr ⟨c, hc, hvec⟩⟩
    simpa [rigidityMatrix_row, scalingFactor_eq_of_smul (p := p) hvec, p] using
      row_mem_rowSpace (rigidityMatrix a) p
  · intro hmem
    have hx :=
      dotProduct_eq_zero_of_mem_rowSpace_of_mem_ker hmem (xCoordVec_mem_ker_rigidityMatrix a)
    have hy :=
      dotProduct_eq_zero_of_mem_rowSpace_of_mem_ker hmem (yCoordVec_mem_ker_rigidityMatrix a)
    simp only [sub_dotProduct, smul_dotProduct, single_dotProduct, one_mul, smul_eq_mul,
      xCoordVec_apply, yCoordVec_apply] at hx hy
    ext coord; fin_cases coord <;>
      simp only [Fin.zero_eta, Fin.mk_one, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;>
      linarith

theorem rowSpaceParallel_rigidityMatrix_iff (a : Fin n ↪ R2)
    {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l) :
    rowSpaceParallel (rowSpace (rigidityMatrix a)) i j k l ↔
      AreParallelVec (a j - a i) (a l - a k) := by
  rw [rowSpaceParallel_def, areParallelVec_iff]
  exact exists_congr fun c ↦ and_congr_right fun hc ↦
    (mem_rowSpace_rigidityMatrix_iff a hij hkl hc).symm

/-- Linear automorphism of $\mathbb{R}^n$ induced by a vertex permutation $\sigma \in S_n$. -/
noncomputable def permLinEquiv (σ : Equiv.Perm (Fin n)) : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
  LinearEquiv.funCongrLeft ℝ ℝ σ.symm
@[simp] theorem permLinEquiv_apply (σ : Equiv.Perm (Fin n)) (v : Fin n → ℝ) (i : Fin n) :
    permLinEquiv σ v i = v (σ.symm i) := by rfl
@[simp] theorem permLinEquiv_single (σ : Equiv.Perm (Fin n)) (i : Fin n) (r : ℝ) :
    permLinEquiv σ (Pi.single i r : Fin n → ℝ) = Pi.single (σ i) r := by
  ext j; by_cases hj : j = σ i; · subst hj; simp
  have hne : σ.symm j ≠ i := fun h ↦ hj (by rw [← h, Equiv.apply_symm_apply]); simp [hj, hne]

/-- The secant graph $([n], \mathcal{E}_\ell(A))$ whose connected components are the occupied
lines parallel to $\ell$. -/
noncomputable def blockGraph (a : Fin n ↪ R2) (ℓ : ℙ ℝ R2) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ s(i, j) ∈ secantBlock a ℓ
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, Sym2.eq_swap ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
@[simp] theorem blockGraph_adj (a : Fin n ↪ R2) (ℓ : ℙ ℝ R2) (i j : Fin n) :
    (blockGraph a ℓ).Adj i j ↔ i ≠ j ∧ s(i, j) ∈ secantBlock a ℓ := by rfl

theorem blockGraph_reachable_iff (a : Fin n ↪ R2) (ℓ : ℙ ℝ R2) (i j : Fin n) :
    (blockGraph a ℓ).Reachable i j ↔ ℓ.submodule.mkQ (a i) = ℓ.submodule.mkQ (a j) := by
  constructor
  · intro ⟨w⟩; induction w with
    | nil => rfl
    | @cons u v z hadj _ ih =>
      rw [blockGraph_adj] at hadj; exact ((mkQ_eq_iff_projectivization_mk_eq (a u) (a v)
        (a.injective.ne hadj.1) ℓ).mpr ((mem_secantBlock_iff hadj.1).mp hadj.2)).trans ih
  · intro hmk; by_cases hij : i = j; · subst hij; exact SimpleGraph.Reachable.refl i
    exact SimpleGraph.Adj.reachable ((blockGraph_adj a ℓ i j).mpr ⟨hij,
      (mem_secantBlock_iff hij).mpr
        ((mkQ_eq_iff_projectivization_mk_eq (a i) (a j) (a.injective.ne hij) ℓ).mp hmk)⟩)

private theorem blockGraph_reachable_congr (a b : Fin n ↪ R2) (ℓa ℓb : ℙ ℝ R2)
    (σ : Equiv.Perm (Fin n))
    (hadj : ∀ u v : Fin n, (blockGraph a ℓa).Adj u v ↔ (blockGraph b ℓb).Adj (σ u) (σ v))
    (i j : Fin n) :
    (blockGraph a ℓa).Reachable i j ↔ (blockGraph b ℓb).Reachable (σ i) (σ j) := by
  have hfwd : ∀ (G H : SimpleGraph (Fin n)) (f : Fin n → Fin n),
      (∀ u v, G.Adj u v → H.Adj (f u) (f v)) → ∀ u v, G.Walk u v → H.Reachable (f u) (f v) :=
    fun _ _ _ hf _ _ w ↦ by
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons u x v h _ ih => exact (hf u x h).reachable.trans ih
  exact ⟨fun ⟨w⟩ ↦ hfwd _ _ σ (fun u v h ↦ (hadj u v).mp h) i j w, fun ⟨w⟩ ↦ by
    simpa using hfwd _ _ σ.symm (fun u v h' ↦ (hadj _ _).mpr (by simpa using h')) (σ i) (σ j) w⟩

/-- Combinatorial reconstruction: if $\sigma \in S_n$ transports $\mathrm{row}\,R(A)$ to
$\mathrm{row}\,R(B)$, then $\sigma$ induces a bijection between the secant directions of $A$
and $B$ preserving secant-direction blocks, projection counts $n_A(\ell)$, and all-evenness. -/
theorem rowSpace_rigidityMatrix_combinatorial_reconstruction
    {a b : Fin n ↪ R2} {σ : Equiv.Perm (Fin n)}
    (hrow : rowSpace (rigidityMatrix b) =
      (rowSpace (rigidityMatrix a)).map (permLinEquiv σ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))) :
    (∀ {i j k l : Fin n}, i ≠ j → k ≠ l → (AreParallelVec (a j - a i) (a l - a k) ↔
        AreParallelVec (b (σ j) - b (σ i)) (b (σ l) - b (σ k)))) ∧
    ∃ e : secantDirections (ptFinset a) ≃ secantDirections (ptFinset b),
      (∀ (ℓ : secantDirections (ptFinset a)) {i j : Fin n}, i ≠ j →
        (s(i, j) ∈ secantBlock a ℓ.1 ↔ s(σ i, σ j) ∈ secantBlock b (e ℓ).1)) ∧
      (∀ ℓ : secantDirections (ptFinset a),
        lineProjectionCount (ptFinset b) (e ℓ).1 = lineProjectionCount (ptFinset a) ℓ.1) ∧
      (IsAllEven (ptFinset a) ↔ IsAllEven (ptFinset b)) := by
  have hpar : ∀ {i j k l : Fin n}, i ≠ j → k ≠ l → (AreParallelVec (a j - a i) (a l - a k) ↔
        AreParallelVec (b (σ j) - b (σ i)) (b (σ l) - b (σ k))) := by
    intro i j k l hij hkl
    rw [← rowSpaceParallel_rigidityMatrix_iff a hij hkl,
      ← rowSpaceParallel_rigidityMatrix_iff b (σ.injective.ne hij) (σ.injective.ne hkl),
      rowSpaceParallel_def, rowSpaceParallel_def, hrow]
    refine exists_congr fun c ↦ and_congr_right fun _ ↦ ?_
    have hmap : permLinEquiv σ ((Pi.single j (1 : ℝ) : Fin n → ℝ) - Pi.single i (1 : ℝ) -
        c • (Pi.single l (1 : ℝ) - Pi.single k (1 : ℝ))) =
        (Pi.single (σ j) (1 : ℝ) : Fin n → ℝ) - Pi.single (σ i) (1 : ℝ) -
          c • (Pi.single (σ l) (1 : ℝ) - Pi.single (σ k) (1 : ℝ)) := by simp
    rw [← hmap]
    exact ⟨fun hm ↦ ⟨_, hm, rfl⟩, fun ⟨_, hv, hveq⟩ ↦ (permLinEquiv σ).injective hveq ▸ hv⟩
  have hex : ∀ ℓ : secantDirections (ptFinset a), ∃ p : { q : Fin n × Fin n // q.1 ≠ q.2 },
      Projectivization.mk ℝ (a p.1.2 - a p.1.1) (sub_ne_zero.mpr (a.injective.ne p.2.symm)) = ℓ.1 :=
    fun ℓ ↦ by
      rcases mem_secantDirections_iff.mp ℓ.2 with ⟨p, hp, q, hq, hpq, hdir⟩
      rcases mem_ptFinset_iff.mp hp with ⟨i, rfl⟩; rcases mem_ptFinset_iff.mp hq with ⟨j, rfl⟩
      exact ⟨⟨(i, j), fun h ↦ hpq (congrArg a h)⟩, hdir⟩
  let pick (ℓ : secantDirections (ptFinset a)) := Classical.choose (hex ℓ)
  have hpick (ℓ : secantDirections (ptFinset a)) := Classical.choose_spec (hex ℓ)
  let toB (ℓ : secantDirections (ptFinset a)) : secantDirections (ptFinset b) :=
    ⟨Projectivization.mk ℝ (b (σ (pick ℓ).1.2) - b (σ (pick ℓ).1.1))
        (sub_ne_zero.mpr (b.injective.ne (σ.injective.ne (pick ℓ).2).symm)),
      mem_secantDirections_iff.mpr ⟨b (σ (pick ℓ).1.1), apply_mem_ptFinset b _,
        b (σ (pick ℓ).1.2), apply_mem_ptFinset b _,
        b.injective.ne (σ.injective.ne (pick ℓ).2), rfl⟩⟩
  have hblock : ∀ (ℓ : secantDirections (ptFinset a)) {i j : Fin n}, i ≠ j →
      (s(i, j) ∈ secantBlock a ℓ.1 ↔ s(σ i, σ j) ∈ secantBlock b (toB ℓ).1) := by
    intro ℓ i j hij
    rw [mem_secantBlock_iff hij, mem_secantBlock_iff (σ.injective.ne hij), ← hpick ℓ,
      projectivization_mk_eq_iff_areParallelVec, projectivization_mk_eq_iff_areParallelVec]
    exact hpar hij (pick ℓ).2
  have htoB_inj : Function.Injective toB := fun ℓ₁ ℓ₂ h12 ↦ Subtype.ext <| by
    rw [← hpick ℓ₁, ← hpick ℓ₂, projectivization_mk_eq_iff_areParallelVec,
      (hpar (pick ℓ₁).2 (pick ℓ₂).2), ← projectivization_mk_eq_iff_areParallelVec]
    exact congrArg Subtype.val h12
  have htoB_surj : Function.Surjective toB := fun ℓb ↦ by
    rcases mem_secantDirections_iff.mp ℓb.2 with ⟨p, hp, q, hq, hpq, hdir⟩
    rcases mem_ptFinset_iff.mp hp with ⟨i', rfl⟩; rcases mem_ptFinset_iff.mp hq with ⟨j', rfl⟩
    have hij : σ.symm i' ≠ σ.symm j' := σ.symm.injective.ne fun h ↦ hpq (congrArg b h)
    let ℓa : secantDirections (ptFinset a) :=
      ⟨Projectivization.mk ℝ (a (σ.symm j') - a (σ.symm i'))
          (sub_ne_zero.mpr (a.injective.ne hij.symm)),
        mem_secantDirections_iff.mpr ⟨_, apply_mem_ptFinset a _, _, apply_mem_ptFinset a _,
          a.injective.ne hij, rfl⟩⟩
    have hm := (hblock ℓa hij).mp ((mem_secantBlock_iff hij).mpr rfl)
    rw [mem_secantBlock_iff (σ.injective.ne hij)] at hm
    exact ⟨ℓa, Subtype.ext (by simpa [← hdir] using hm.symm)⟩
  let e := Equiv.ofBijective toB ⟨htoB_inj, htoB_surj⟩
  have hcount : ∀ ℓ : secantDirections (ptFinset a),
      lineProjectionCount (ptFinset b) (e ℓ).1 = lineProjectionCount (ptFinset a) ℓ.1 := fun ℓ ↦ by
    rw [lineProjectionCount_def, lineProjectionCount_def,
      show (ℓ.1.submodule.mkQ '' (ptFinset a : Set R2)) =
        (fun i : Fin n ↦ ℓ.1.submodule.mkQ (a i)) '' Set.univ by ext y; simp [ptFinset_def],
      show ((e ℓ).1.submodule.mkQ '' (ptFinset b : Set R2)) =
        (fun i : Fin n ↦ (e ℓ).1.submodule.mkQ (b (σ i))) '' Set.univ by
        ext y; simp only [ptFinset_def, Finset.coe_map, Finset.coe_univ, Set.image_univ,
          Set.mem_image, Set.mem_range]
        exact ⟨by rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨σ.symm k, by simp⟩,
          by rintro ⟨i, rfl⟩; exact ⟨b (σ i), ⟨σ i, rfl⟩, rfl⟩⟩]
    refine ncard_image_eq_of_kernel_eq fun i _ j _ ↦ ?_
    rw [← blockGraph_reachable_iff a ℓ.1 i j, ← blockGraph_reachable_iff b (e ℓ).1 (σ i) (σ j)]
    exact (blockGraph_reachable_congr a b ℓ.1 (e ℓ).1 σ (fun u v ↦ by
      simp only [blockGraph_adj]
      exact ⟨fun ⟨huv, hs⟩ ↦ ⟨σ.injective.ne huv, (hblock ℓ huv).mp hs⟩,
        fun ⟨huv, hs⟩ ↦ ⟨σ.injective.eq_iff.not.mp huv,
          (hblock ℓ (σ.injective.eq_iff.not.mp huv)).mpr hs⟩⟩) i j).symm
  have hae : IsAllEven (ptFinset a) ↔ IsAllEven (ptFinset b) := by
    rw [isAllEven_finTwo_iff_even_card_and_secantDirections,
      isAllEven_finTwo_iff_even_card_and_secantDirections, card_ptFinset, card_ptFinset]
    refine and_congr Iff.rfl (and_congr ⟨fun ⟨_, hp⟩ ↦ ?_, fun ⟨_, hp⟩ ↦ ?_⟩
      ⟨fun ha ℓb hℓb ↦ ?_, fun hb ℓa hℓa ↦ ?_⟩)
    · rcases mem_ptFinset_iff.mp hp with ⟨i, _⟩; exact ⟨b i, apply_mem_ptFinset b i⟩
    · rcases mem_ptFinset_iff.mp hp with ⟨i, _⟩; exact ⟨a i, apply_mem_ptFinset a i⟩
    · obtain ⟨ℓa, hℓa⟩ := e.surjective ⟨ℓb, hℓb⟩
      have hℓb_eq : (e ℓa).1 = ℓb := congrArg Subtype.val hℓa
      rw [← hℓb_eq, hcount ℓa]; exact ha ℓa.1 ℓa.2
    · rw [← hcount ⟨ℓa, hℓa⟩]; exact hb (e ⟨ℓa, hℓa⟩).1 (e ⟨ℓa, hℓa⟩).2
  exact ⟨hpar, e, hblock, hcount, hae⟩

/-- In any parallelogram $a_p + a_q = a_r + a_s$ with pairwise distinct vertices, the
opposite-side pairs $(p, r) \parallel (s, q)$ and $(p, s) \parallel (r, q)$ produce the exact
same nonzero row vector in $R(A)$. -/
theorem parallelogram_proportional_rows {a : Fin n ↪ R2}
    {p q r s : Fin n} (hpr : p ≠ r) (hsq : s ≠ q) (hps : p ≠ s) (hrq : r ≠ q)
    (hpara : a p + a q = a r + a s) :
    ∃ (row₁ row₂ : ParallelSecantPair a), row₁.i₁ = p ∧ row₁.j₁ = r ∧ row₁.i₂ = s ∧ row₁.j₂ = q ∧
      row₂.i₁ = p ∧ row₂.j₁ = s ∧ row₂.i₂ = r ∧ row₂.j₂ = q ∧
      (rigidityMatrix a).row row₁ = (rigidityMatrix a).row row₂ ∧
      (rigidityMatrix a).row row₁ ≠ 0 := by
  have hv1 : a r - a p = (1 : ℝ) • (a q - a s) := by
    rw [one_smul]; ext c; have := congrArg (· c) hpara; simp at *; linarith
  have hv2 : a s - a p = (1 : ℝ) • (a q - a r) := by
    rw [one_smul]; ext c; have := congrArg (· c) hpara; simp at *; linarith
  let row₁ : ParallelSecantPair a :=
    ⟨p, r, s, q, hpr, hsq, areParallelVec_iff.mpr ⟨1, one_ne_zero, hv1⟩⟩
  let row₂ : ParallelSecantPair a :=
    ⟨p, s, r, q, hps, hrq, areParallelVec_iff.mpr ⟨1, one_ne_zero, hv2⟩⟩
  refine ⟨row₁, row₂, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · ext col; simp only [rigidityMatrix_row, scalingFactor_eq_of_smul (p := row₁) hv1,
      scalingFactor_eq_of_smul (p := row₂) hv2, row₁, row₂, one_smul, Pi.sub_apply]; ring
  · intro h0; have hr := congrFun h0 r
    simp only [rigidityMatrix_row, scalingFactor_eq_of_smul (p := row₁) hv1, row₁, one_smul,
      Pi.sub_apply, Pi.zero_apply, Pi.single_eq_same, Pi.single_eq_of_ne hpr.symm,
      Pi.single_eq_of_ne hrq] at hr
    by_cases hrs : r = s
    · subst hrs; simp only [Pi.single_eq_same, sub_zero] at hr; norm_num at hr
    · simp only [Pi.single_eq_of_ne hrs, sub_zero, sub_self, one_ne_zero] at hr

/-- Affine reconstruction from a basis of $\ker R(A)$: if $A$ is height-rigid and
$\{\mathbf{1}, x, y\}$ is linearly independent in $\ker R(A)$, then the points
$b_i = (x_i, y_i)$ are obtained from $a_i$ by an invertible affine transformation. -/
theorem affine_reconstruction_of_basis {a : Fin n ↪ R2}
    (hrig : IsHeightRigid (ptFinset a)) {x y : Fin n → ℝ}
    (hx : x ∈ LinearMap.ker (rigidityMatrix a).mulVecLin)
    (hy : y ∈ LinearMap.ker (rigidityMatrix a).mulVecLin)
    (hli : LinearIndependent ℝ ![onesVec n, x, y]) :
    ∃ φ : R2 ≃ᵃ[ℝ] R2, ∀ i : Fin n, pt2 (x i) (y i) = φ (a i) := by
  have heq := (ker_rigidityMatrix_eq_affineHeightsSubmodule_iff a).mpr hrig
  rw [heq, mem_affineHeightsSubmodule_iff] at hx hy
  rcases hx with ⟨α₁, β₁, γ₁, hx_eq⟩; rcases hy with ⟨α₂, β₂, γ₂, hy_eq⟩
  let det : ℝ := α₁ * β₂ - α₂ * β₁; have hdet : det ≠ 0 := by
    intro hd0; rw [Fintype.linearIndependent_iff] at hli; by_cases hβ : β₁ = 0 ∧ β₂ = 0
    · by_cases hα : α₁ = 0 ∧ α₂ = 0
      · have := hli ![-γ₁, 1, 0] (by ext i; simp [Fin.sum_univ_three, hx_eq i, hα.1, hβ.1]) 1
        simp at this
      · have hc := hli ![α₁ * γ₂ - α₂ * γ₁, α₂, -α₁]
          (by ext i; simp [Fin.sum_univ_three, hx_eq i, hy_eq i, hβ.1, hβ.2]; ring)
        exact hα ⟨by simpa using hc 2, by simpa using hc 1⟩
    · have hc := hli ![β₁ * γ₂ - β₂ * γ₁, β₂, -β₁] (by
        ext i; simp [Fin.sum_univ_three, hx_eq i, hy_eq i]; linear_combination a i 0 * hd0)
      exact hβ ⟨by simpa using hc 2, by simpa using hc 1⟩
  let L : R2 ≃ₗ[ℝ] R2 :=
    { toFun := fun v ↦ pt2 (α₁ * v 0 + β₁ * v 1) (α₂ * v 0 + β₂ * v 1),
      map_add' := fun _ _ ↦ by ext c; fin_cases c <;> simp <;> ring,
      map_smul' := fun _ _ ↦ by ext c; fin_cases c <;> simp <;> ring,
      invFun := fun w ↦ pt2 ((β₂ * w 0 - β₁ * w 1) / det) ((-α₂ * w 0 + α₁ * w 1) / det),
      left_inv := fun v ↦ by ext c; fin_cases c <;> (simp; field_simp; dsimp [det]; ring),
      right_inv := fun w ↦ by ext c; fin_cases c <;> (simp; field_simp; dsimp [det]; ring) }
  refine ⟨L.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ (pt2 γ₁ γ₂)), fun i ↦ ?_⟩
  simp only [AffineEquiv.trans_apply, LinearEquiv.coe_toAffineEquiv, AffineEquiv.vaddConst_apply,
    vadd_eq_add, L, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, pt2_add, hx_eq i, hy_eq i]

/-- Affine reconstruction from $\mathrm{row}\,R(A)$: if $A$ is height-rigid and non-collinear,
$B$ is non-collinear, and $\sigma \in S_n$ transports $\mathrm{row}\,R(A)$ to
$\mathrm{row}\,R(B)$, then $B$ is height-rigid and $b_{\sigma(i)} = \varphi(a_i)$ for an
invertible affine transformation $\varphi$. -/
theorem affine_reconstruction_of_perm {a b : Fin n ↪ R2}
    (hrig : IsHeightRigid (ptFinset a)) (hcola : ¬ Collinear ℝ (ptFinset a : Set R2))
    (hcolb : ¬ Collinear ℝ (ptFinset b : Set R2)) {σ : Equiv.Perm (Fin n)}
    (hrow : rowSpace (rigidityMatrix b) =
      (rowSpace (rigidityMatrix a)).map (permLinEquiv σ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))) :
    IsHeightRigid (ptFinset b) ∧
    ∃ φ : R2 ≃ᵃ[ℝ] R2, ∀ i : Fin n, b (σ i) = φ (a i) := by
  have hker_pull : ∀ z : Fin n → ℝ, z ∈ LinearMap.ker (rigidityMatrix b).mulVecLin →
      (fun i ↦ z (σ i)) ∈ LinearMap.ker (rigidityMatrix a).mulVecLin := fun z hz ↦ by
    rw [LinearMap.mem_ker]; ext p; rw [Pi.zero_apply, Matrix.mulVecLin_apply]
    have hmem_b : permLinEquiv σ ((rigidityMatrix a).row p) ∈ rowSpace (rigidityMatrix b) :=
      hrow ▸ ⟨(rigidityMatrix a).row p, row_mem_rowSpace _ p, rfl⟩
    change (rigidityMatrix a).row p ⬝ᵥ (fun i ↦ z (σ i)) = 0
    rw [← dotProduct_eq_zero_of_mem_rowSpace_of_mem_ker hmem_b hz]
    simp only [dotProduct, permLinEquiv_apply]
    simpa using (Equiv.sum_comp σ.symm (fun k ↦ (rigidityMatrix a).row p k * z (σ k))).symm
  have hrig_b : IsHeightRigid (ptFinset b) := by
    rw [isHeightRigid_iff_finrank_ker_eq_three hcolb]; refine le_antisymm ?_ ?_
    · let pullLin : LinearMap.ker (rigidityMatrix b).mulVecLin →ₗ[ℝ]
          LinearMap.ker (rigidityMatrix a).mulVecLin :=
        { toFun := fun z ↦ ⟨fun i ↦ z.1 (σ i), hker_pull z.1 z.2⟩,
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      have hinj : Function.Injective pullLin := fun z₁ z₂ h ↦ Subtype.ext <| funext fun j ↦ by
        simpa [pullLin] using congrFun (congrArg Subtype.val h) (σ.symm j)
      exact (LinearMap.finrank_le_finrank_of_injective hinj).trans_eq
        ((isHeightRigid_iff_finrank_ker_eq_three hcola).mp hrig)
    · rw [← finrank_affineHeightsSubmodule hcolb]
      exact Submodule.finrank_mono (affineHeightsSubmodule_le_ker_rigidityMatrix b)
  refine ⟨hrig_b, ?_⟩; obtain ⟨φ, hφ⟩ := affine_reconstruction_of_basis hrig
    (hker_pull (xCoordVec b) (xCoordVec_mem_ker_rigidityMatrix b))
    (hker_pull (yCoordVec b) (yCoordVec_mem_ker_rigidityMatrix b)) (by
      have hli_b := affineHeights_linearIndependent hcolb
      rw [Fintype.linearIndependent_iff] at hli_b ⊢; intro c hc; refine hli_b c ?_; ext j
      simpa [Fin.sum_univ_three] using congrFun hc (σ.symm j))
  refine ⟨φ, fun i ↦ ?_⟩; ext c; fin_cases c
  · simpa using congrArg (· (0 : Fin 2)) (hφ i)
  · simpa using congrArg (· (1 : Fin 2)) (hφ i)

/-- The strong line-all-even conjecture in $\mathbb{R}^3$ is equivalent to the condition that
$\mathrm{rank}\,R(A) = n - 3$ for every non-collinear planar all-even set $A$ of $n$ points. -/
theorem kalmanovichNivaschLineConjecture_iff_rank_rigidityMatrix :
    KalmanovichNivaschLineConjecture ↔ ∀ (n : ℕ) (a : Fin n ↪ R2),
      ¬ Collinear ℝ (ptFinset a : Set R2) →
      IsAllEven (ptFinset a) → (rigidityMatrix a).rank = n - 3 := by
  rw [kalmanovichNivaschLineConjecture_iff_forall_isAllEven_isHeightRigid]; constructor
  · intro hAll n a hcol hAE; exact (isHeightRigid_iff_rank_eq hcol).mp (hAll (ptFinset a) hAE)
  · intro hRk A hAE
    have hcol' : ¬ Collinear ℝ (ptFinset (finsetEmbedding A) : Set R2) := by
      rw [ptFinset_finsetEmbedding]; exact noncollinear_of_isAllEven hAE
    rw [← ptFinset_finsetEmbedding A, isHeightRigid_iff_rank_eq hcol']
    exact hRk A.card (finsetEmbedding A) hcol' (by rwa [ptFinset_finsetEmbedding])

end Reconstruction

/-! ### Concrete Non-Vacuity Witnesses (`unitSquareEmb` and `nonRigidQuadEmb`) -/

section ConcreteWitnesses

private theorem fin4_emb_inj (f : Fin 4 → R2)
    (hne : ∀ i j : Fin 4, i ≠ j → f i 0 ≠ f j 0 ∨ f i 1 ≠ f j 1) : Function.Injective f := by
  intro i j h; by_contra hij; rcases hne i j hij with h0 | h1
  · exact h0 (congrArg (· (0 : Fin 2)) h)
  · exact h1 (congrArg (· (1 : Fin 2)) h)

/-- Concrete $4$-point embedding of the unit square $\{(0, 0), (1, 0), (0, 1), (1, 1)\}$. -/
noncomputable def unitSquareEmb : Fin 4 ↪ R2 where
  toFun | 0 => pt2 0 0 | 1 => pt2 1 0 | 2 => pt2 0 1 | 3 => pt2 1 1
  inj' := fin4_emb_inj _ fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all
@[simp] theorem unitSquareEmb_zero : unitSquareEmb 0 = pt2 0 0 := by rfl
@[simp] theorem unitSquareEmb_one : unitSquareEmb 1 = pt2 1 0 := by rfl
@[simp] theorem unitSquareEmb_two : unitSquareEmb 2 = pt2 0 1 := by rfl
@[simp] theorem unitSquareEmb_three : unitSquareEmb 3 = pt2 1 1 := by rfl

theorem ptFinset_unitSquareEmb_eq : ptFinset unitSquareEmb = unitSquare := by
  classical
  ext p
  change p ∈ ptFinset unitSquareEmb ↔ p ∈ ({pt2 0 0, pt2 1 0, pt2 0 1, pt2 1 1} : Finset R2)
  rw [mem_ptFinset_iff]; constructor
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  · intro hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]

theorem not_collinear_unitSquareEmb : ¬ Collinear ℝ (ptFinset unitSquareEmb : Set R2) := by
  intro hcol; rcases (collinear_iff_of_mem (p₀ := pt2 0 0)
    (Finset.mem_coe.mpr (apply_mem_ptFinset unitSquareEmb 0))).mp hcol with ⟨v, hv⟩
  obtain ⟨t₁, ht₁⟩ := hv (pt2 1 0) (Finset.mem_coe.mpr (apply_mem_ptFinset unitSquareEmb 1))
  obtain ⟨t₂, ht₂⟩ := hv (pt2 0 1) (Finset.mem_coe.mpr (apply_mem_ptFinset unitSquareEmb 2))
  have hx₁ := congrArg (· (0 : Fin 2)) ht₁; have hx₂ := congrArg (· (0 : Fin 2)) ht₂
  have hy₂ := congrArg (· (1 : Fin 2)) ht₂
  simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    pt2_zero, pt2_one] at hx₁ hx₂ hy₂
  have ht2_ne : t₂ ≠ 0 := by intro h; rw [h, zero_mul, zero_add] at hy₂; norm_num at hy₂
  have hv0 : v 0 = 0 := (mul_eq_zero.mp (by linarith : t₂ * v 0 = 0)).resolve_left ht2_ne
  rw [hv0, mul_zero, add_zero] at hx₁; norm_num at hx₁

theorem isHeightRigid_ptFinset_unitSquareEmb : IsHeightRigid (ptFinset unitSquareEmb) :=
  ptFinset_unitSquareEmb_eq ▸ isHeightRigid_unitSquare

/-- Concrete non-vacuity and overlapping-block witness on `unitSquareEmb`:
$\mathrm{rank}\,R = 1$, $\dim \ker R = 3$, and two distinct secant directions produce the
exact same nonzero row in $R$. -/
theorem unitSquareEmb_rank_and_overlapping_blocks :
    (rigidityMatrix unitSquareEmb).rank = 1 ∧
    Module.finrank ℝ (LinearMap.ker (rigidityMatrix unitSquareEmb).mulVecLin) = 3 ∧
    ∃ (ℓ₁ ℓ₂ : ℙ ℝ R2) (r₁ : DirectionalSecantPair unitSquareEmb ℓ₁)
      (r₂ : DirectionalSecantPair unitSquareEmb ℓ₂),
      ℓ₁ ≠ ℓ₂ ∧
      (directionalRigidityMatrix unitSquareEmb ℓ₁).row r₁ =
        (directionalRigidityMatrix unitSquareEmb ℓ₂).row r₂ ∧
      (directionalRigidityMatrix unitSquareEmb ℓ₁).row r₁ ≠ 0 := by
  have hrk :=
    (isHeightRigid_iff_rank_eq not_collinear_unitSquareEmb).mp isHeightRigid_ptFinset_unitSquareEmb
  have hker := (isHeightRigid_iff_finrank_ker_eq_three not_collinear_unitSquareEmb).mp
    isHeightRigid_ptFinset_unitSquareEmb
  have hpara : unitSquareEmb 0 + unitSquareEmb 3 = unitSquareEmb 1 + unitSquareEmb 2 := by
    ext c; fin_cases c <;> simp
  obtain ⟨row₁, row₂, h1i, h1j, _, _, h2i, h2j, _, _, hrow_eq, hrow_ne⟩ :=
    parallelogram_proportional_rows (a := unitSquareEmb)
      (by decide : (0 : Fin 4) ≠ 1) (by decide : (2 : Fin 4) ≠ 3)
      (by decide : (0 : Fin 4) ≠ 2) (by decide : (1 : Fin 4) ≠ 3) hpara
  let ℓ₁ := Projectivization.mk ℝ (unitSquareEmb 1 - unitSquareEmb 0)
    (sub_ne_zero.mpr (unitSquareEmb.injective.ne (by decide)))
  let ℓ₂ := Projectivization.mk ℝ (unitSquareEmb 2 - unitSquareEmb 0)
    (sub_ne_zero.mpr (unitSquareEmb.injective.ne (by decide)))
  have hℓ₁₂ : ℓ₁ ≠ ℓ₂ := fun heq ↦ by
    rcases (projectivization_mk_eq_iff_areParallelVec _ _ _ _).mp heq with ⟨c, _, hc⟩
    have hc0 := congrArg (· (0 : Fin 2)) hc; simp at hc0
  exact ⟨hrk, hker, ℓ₁, ℓ₂,
    ⟨row₁, (mem_secantBlock_iff row₁.ne₁).mpr (by simp [h1i, h1j, ℓ₁])⟩,
    ⟨row₂, (mem_secantBlock_iff row₂.ne₁).mpr (by simp [h2i, h2j, ℓ₂])⟩,
    hℓ₁₂, hrow_eq, hrow_ne⟩

/-- Concrete $4$-point embedding of `nonRigidQuad` $\{(0, 0), (1, 0), (0, 1), (2, 3)\}$. -/
noncomputable def nonRigidQuadEmb : Fin 4 ↪ R2 where
  toFun | 0 => pt2 0 0 | 1 => pt2 1 0 | 2 => pt2 0 1 | 3 => pt2 2 3
  inj' := fin4_emb_inj _ fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all
@[simp] theorem nonRigidQuadEmb_zero : nonRigidQuadEmb 0 = pt2 0 0 := by rfl
@[simp] theorem nonRigidQuadEmb_one : nonRigidQuadEmb 1 = pt2 1 0 := by rfl
@[simp] theorem nonRigidQuadEmb_two : nonRigidQuadEmb 2 = pt2 0 1 := by rfl
@[simp] theorem nonRigidQuadEmb_three : nonRigidQuadEmb 3 = pt2 2 3 := by rfl

/-- Concrete non-vacuity witness on `nonRigidQuadEmb`: every row of $R$ vanishes, so
$\mathrm{rank}\,R = 0$ and $\dim \ker R = 4$. -/
theorem nonRigidQuadEmb_rank_and_ker :
    rigidityMatrix nonRigidQuadEmb = 0 ∧
    (rigidityMatrix nonRigidQuadEmb).rank = 0 ∧
    Module.finrank ℝ (LinearMap.ker (rigidityMatrix nonRigidQuadEmb).mulVecLin) = 4 := by
  have hmat0 : rigidityMatrix nonRigidQuadEmb = 0 := by
    ext p col; simp only [rigidityMatrix_apply, Matrix.zero_apply]
    obtain ⟨c, _, hvec⟩ := areParallelVec_iff.mp p.parallel
    have hdet : (nonRigidQuadEmb p.j₁ 0 - nonRigidQuadEmb p.i₁ 0) *
          (nonRigidQuadEmb p.j₂ 1 - nonRigidQuadEmb p.i₂ 1) -
        (nonRigidQuadEmb p.j₁ 1 - nonRigidQuadEmb p.i₁ 1) *
          (nonRigidQuadEmb p.j₂ 0 - nonRigidQuadEmb p.i₂ 0) = 0 := by
      have h0 := congrArg (· (0 : Fin 2)) hvec; have h1 := congrArg (· (1 : Fin 2)) hvec
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1
      linear_combination (nonRigidQuadEmb p.j₂ 1 - nonRigidQuadEmb p.i₂ 1) * h0 -
        (nonRigidQuadEmb p.j₂ 0 - nonRigidQuadEmb p.i₂ 0) * h1
    have hpair : (p.i₁ = p.i₂ ∧ p.j₁ = p.j₂) ∨ (p.i₁ = p.j₂ ∧ p.j₁ = p.i₂) := by
      rcases p with ⟨i₁, j₁, i₂, j₂, ne₁, ne₂, _⟩; dsimp only at hdet ⊢
      fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;> first
        | exact absurd rfl ne₁ | exact absurd rfl ne₂
        | (left; exact ⟨rfl, rfl⟩) | (right; exact ⟨rfl, rfl⟩)
        | (exfalso; norm_num at hdet)
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [scalingFactor_eq_of_smul (p := p) (by rw [h1, h2, one_smul]), h1, h2]
    · simp [scalingFactor_eq_of_smul (p := p) (by rw [h1, h2, neg_one_smul, neg_sub]), h1, h2]
  have hrk0 : (rigidityMatrix nonRigidQuadEmb).rank = 0 := by rw [hmat0, Matrix.rank_zero]
  refine ⟨hmat0, hrk0, ?_⟩; have hrk := rank_add_finrank_ker (rigidityMatrix nonRigidQuadEmb)
  rw [hrk0, zero_add] at hrk; exact hrk

end ConcreteWitnesses

end Papers.arxiv_2610_38864
