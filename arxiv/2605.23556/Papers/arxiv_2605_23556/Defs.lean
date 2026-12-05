module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiril Bangachev, Guy Bresler, Jonathan
   Kogan, Yury Polyanskiy, "Is Dimensionality a Barrier for Retrieval Models?", arXiv:2605.23556
   (v1), https://arxiv.org/abs/2605.23556v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.EReal.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice

/-!
# Retrieval Margin Embeddings, Restricted-Dimension Margin, and Preliminary Lemmas

Foundational definitions and preliminary claims from Bangachev, Bresler, Kogan, and Polyanskiy
("Is Dimensionality a Barrier for Retrieval Models?", `arXiv:2605.23556v1`), proved under standard
Lean axioms: binary / `k`-sparse incidence matrices and `kSubsetIncidenceMatrix`, margin-`m`
relative-bias-`τ` embeddings, `restrictedMarginEReal` / `restrictedMargin` (with compactness
attainment), `unrestrictedMargin` (`= restrictedMargin n`), `signRank`, relative-bias reduction
(`prop:rb` + constant-matrix counterexample), and convex-hull equivalence
(`lem:convexhullequivalentofmargin`).
-/

public section

namespace Papers.arxiv_2605_23556

open scoped InnerProductSpace Matrix

/-! ## 1. Binary & k-Sparse Incidence Matrices -/

section IncidenceMatrices

/-- A real matrix `A` is binary if every entry is `0` or `1`. -/
def IsBinaryMatrix {N n : ℕ} (A : Matrix (Fin N) (Fin n) ℝ) : Prop :=
  ∀ j i, A j i = 0 ∨ A j i = 1

/-- Definitional unfolding of `IsBinaryMatrix`. -/
theorem isBinaryMatrix_def {N n : ℕ} (A : Matrix (Fin N) (Fin n) ℝ) :
    IsBinaryMatrix A ↔ ∀ j i, A j i = 0 ∨ A j i = 1 := Iff.rfl

/-- Characterization of `IsBinaryMatrix`. -/
@[simp, grind =] theorem isBinaryMatrix_iff {N n : ℕ} (A : Matrix (Fin N) (Fin n) ℝ) :
    IsBinaryMatrix A ↔ ∀ j i, A j i = 0 ∨ A j i = 1 := Iff.rfl

/-- The transpose of a binary matrix is binary. -/
theorem IsBinaryMatrix.transpose {N n : ℕ} {A : Matrix (Fin N) (Fin n) ℝ}
    (hA : IsBinaryMatrix A) : IsBinaryMatrix Aᵀ := fun i j ↦ hA j i

/-- A submatrix of a binary matrix is binary. -/
theorem IsBinaryMatrix.submatrix {N n M m : ℕ} {A : Matrix (Fin N) (Fin n) ℝ}
    (hA : IsBinaryMatrix A) (r : Fin M → Fin N) (c : Fin m → Fin n) :
    IsBinaryMatrix (A.submatrix r c) := fun j i ↦ hA (r j) (c i)

/-- The identity matrix is binary. -/
theorem isBinaryMatrix_one (n : ℕ) : IsBinaryMatrix (1 : Matrix (Fin n) (Fin n) ℝ) := by
  intro j i; by_cases h : j = i
  · right; subst h; exact Matrix.one_apply_eq j
  · left; exact Matrix.one_apply_ne h

/-- Column indices where row `j` of `A` equals `1`. -/
noncomputable def rowSupport {N n : ℕ} (A : Matrix (Fin N) (Fin n) ℝ) (j : Fin N) :
    Finset (Fin n) := by classical exact Finset.univ.filter fun i ↦ A j i = 1

/-- Definitional unfolding of `rowSupport`. -/
theorem rowSupport_def {N n : ℕ} (A : Matrix (Fin N) (Fin n) ℝ) (j : Fin N) :
    rowSupport A j = by classical exact Finset.univ.filter fun i ↦ A j i = 1 := by
  classical rfl

/-- Membership in `rowSupport A j` characterizes entries equal to `1`. -/
@[simp, grind =] theorem mem_rowSupport_iff {N n : ℕ} (A : Matrix (Fin N) (Fin n) ℝ)
    (j : Fin N) (i : Fin n) : i ∈ rowSupport A j ↔ A j i = 1 := by
  classical simp [rowSupport_def]

/-- A binary matrix `A` is `k`-sparse if every row has at most `k` ones. -/
def IsKSparseMatrix {N n : ℕ} (k : ℕ) (A : Matrix (Fin N) (Fin n) ℝ) : Prop :=
  IsBinaryMatrix A ∧ ∀ j, (rowSupport A j).card ≤ k

/-- Definitional unfolding of `IsKSparseMatrix`. -/
theorem isKSparseMatrix_def {N n : ℕ} (k : ℕ) (A : Matrix (Fin N) (Fin n) ℝ) :
    IsKSparseMatrix k A ↔ IsBinaryMatrix A ∧ ∀ j, (rowSupport A j).card ≤ k := Iff.rfl

/-- Characterization of `IsKSparseMatrix`. -/
@[simp, grind =] theorem isKSparseMatrix_iff {N n : ℕ} (k : ℕ) (A : Matrix (Fin N) (Fin n) ℝ) :
    IsKSparseMatrix k A ↔ IsBinaryMatrix A ∧ ∀ j, (rowSupport A j).card ≤ k := Iff.rfl

/-- Monotonicity of `IsKSparseMatrix` in `k`. -/
theorem IsKSparseMatrix.mono {N n k₁ k₂ : ℕ} {A : Matrix (Fin N) (Fin n) ℝ}
    (hk : k₁ ≤ k₂) (hA : IsKSparseMatrix k₁ A) : IsKSparseMatrix k₂ A :=
  ⟨hA.1, fun j ↦ (hA.2 j).trans hk⟩

/-- A binary matrix `A` is exact `k`-sparse if every row has exactly `k` ones. -/
def IsExactKSparseMatrix {N n : ℕ} (k : ℕ) (A : Matrix (Fin N) (Fin n) ℝ) : Prop :=
  IsBinaryMatrix A ∧ ∀ j, (rowSupport A j).card = k

/-- Definitional unfolding of `IsExactKSparseMatrix`. -/
theorem isExactKSparseMatrix_def {N n : ℕ} (k : ℕ) (A : Matrix (Fin N) (Fin n) ℝ) :
    IsExactKSparseMatrix k A ↔ IsBinaryMatrix A ∧ ∀ j, (rowSupport A j).card = k := Iff.rfl

/-- Characterization of `IsExactKSparseMatrix`. -/
@[simp, grind =] theorem isExactKSparseMatrix_iff {N n : ℕ} (k : ℕ)
    (A : Matrix (Fin N) (Fin n) ℝ) :
    IsExactKSparseMatrix k A ↔ IsBinaryMatrix A ∧ ∀ j, (rowSupport A j).card = k := Iff.rfl

/-- Every exact `k`-sparse matrix is `k`-sparse. -/
theorem IsExactKSparseMatrix.isKSparseMatrix {N n k : ℕ} {A : Matrix (Fin N) (Fin n) ℝ}
    (hA : IsExactKSparseMatrix k A) : IsKSparseMatrix k A := ⟨hA.1, fun j ↦ (hA.2 j).le⟩

/-- Canonical enumeration of all `k`-element subsets of `Fin n`. -/
noncomputable def kSubsetEquiv (n k : ℕ) :
    Fin (Nat.choose n k) ≃ {S : Finset (Fin n) // S.card = k} := by
  let e₁ : {S : Finset (Fin n) // S ∈ (Finset.univ : Finset (Fin n)).powersetCard k} ≃
      {S : Finset (Fin n) // S.card = k} :=
    Equiv.subtypeEquivRight fun S ↦ by simp [Finset.mem_powersetCard]
  have hcard : Fintype.card {S : Finset (Fin n) // S.card = k} = Nat.choose n k := by
    rw [← Fintype.card_congr e₁, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
  exact (Fintype.equivFinOfCardEq hcard).symm

/-- The full `k`-subset incidence matrix `S_{n,k}` of size `Nat.choose n k × n`. -/
noncomputable def kSubsetIncidenceMatrix (n k : ℕ) :
    Matrix (Fin (Nat.choose n k)) (Fin n) ℝ :=
  fun j i ↦ if i ∈ (kSubsetEquiv n k j).1 then 1 else 0

/-- Definitional evaluation of `kSubsetIncidenceMatrix`. -/
theorem kSubsetIncidenceMatrix_def (n k : ℕ) :
    kSubsetIncidenceMatrix n k = fun j i ↦ if i ∈ (kSubsetEquiv n k j).1 then 1 else 0 := by rfl

/-- Entrywise evaluation of `kSubsetIncidenceMatrix`. -/
@[simp, grind =] theorem kSubsetIncidenceMatrix_apply (n k : ℕ) (j : Fin (Nat.choose n k))
    (i : Fin n) :
    kSubsetIncidenceMatrix n k j i = if i ∈ (kSubsetEquiv n k j).1 then 1 else 0 := by rfl

/-- Entry `(j, i)` of `kSubsetIncidenceMatrix n k` is `1` iff `i ∈ (kSubsetEquiv n k j).1`. -/
@[grind =] theorem kSubsetIncidenceMatrix_eq_one_iff (n k : ℕ) (j : Fin (Nat.choose n k))
    (i : Fin n) : kSubsetIncidenceMatrix n k j i = 1 ↔ i ∈ (kSubsetEquiv n k j).1 := by
  simp [kSubsetIncidenceMatrix_apply]

/-- Entry `(j, i)` of `kSubsetIncidenceMatrix n k` is `0` iff `i ∉ (kSubsetEquiv n k j).1`. -/
@[grind =] theorem kSubsetIncidenceMatrix_eq_zero_iff (n k : ℕ) (j : Fin (Nat.choose n k))
    (i : Fin n) : kSubsetIncidenceMatrix n k j i = 0 ↔ i ∉ (kSubsetEquiv n k j).1 := by
  simp [kSubsetIncidenceMatrix_apply]

/-- Support of row `j` of `kSubsetIncidenceMatrix n k`. -/
@[simp] theorem rowSupport_kSubsetIncidenceMatrix (n k : ℕ) (j : Fin (Nat.choose n k)) :
    rowSupport (kSubsetIncidenceMatrix n k) j = (kSubsetEquiv n k j).1 := by ext i; simp

/-- `kSubsetIncidenceMatrix n k` is binary. -/
theorem isBinaryMatrix_kSubsetIncidenceMatrix (n k : ℕ) :
    IsBinaryMatrix (kSubsetIncidenceMatrix n k) := fun j i ↦ by
  by_cases hi : i ∈ (kSubsetEquiv n k j).1 <;> simp [hi]

/-- `kSubsetIncidenceMatrix n k` is exact `k`-sparse. -/
theorem isExactKSparseMatrix_kSubsetIncidenceMatrix (n k : ℕ) :
    IsExactKSparseMatrix k (kSubsetIncidenceMatrix n k) :=
  ⟨isBinaryMatrix_kSubsetIncidenceMatrix n k, fun j ↦ by
    rw [rowSupport_kSubsetIncidenceMatrix]; exact (kSubsetEquiv n k j).2⟩

/-- `kSubsetIncidenceMatrix n k` is `k`-sparse. -/
theorem isKSparseMatrix_kSubsetIncidenceMatrix (n k : ℕ) :
    IsKSparseMatrix k (kSubsetIncidenceMatrix n k) :=
  (isExactKSparseMatrix_kSubsetIncidenceMatrix n k).isKSparseMatrix

/-- Every `k`-element subset of `Fin n` is the support of a row of `kSubsetIncidenceMatrix`. -/
theorem exists_row_kSubsetIncidenceMatrix {n k : ℕ} (S : Finset (Fin n)) (hS : S.card = k) :
    ∃ j, rowSupport (kSubsetIncidenceMatrix n k) j = S :=
  ⟨(kSubsetEquiv n k).symm ⟨S, hS⟩, by simp⟩

/-- Distinct rows of `kSubsetIncidenceMatrix n k` have distinct supports. -/
theorem rowSupport_kSubsetIncidenceMatrix_injective (n k : ℕ) :
    Function.Injective (rowSupport (kSubsetIncidenceMatrix n k)) := fun _ _ h ↦
  (kSubsetEquiv n k).injective (Subtype.ext (by simpa using h))

end IncidenceMatrices

/-! ## 2. Margin-m, Relative-Bias-τ Embeddings -/

section MarginEmbeddings

/-- Unit vectors `U` and `V` form a margin-`m`, relative-bias-`τ` embedding of `A`. -/
def IsMarginEmbedding {d N n : ℕ} (A : Matrix (Fin N) (Fin n) ℝ) (m τ : ℝ)
    (U : Fin N → EuclideanSpace ℝ (Fin d)) (V : Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  0 ≤ m ∧ (∀ j, ‖U j‖ = 1) ∧ (∀ i, ‖V i‖ = 1) ∧
    ∀ j i, (A j i = 1 → τ + m ≤ ⟪U j, V i⟫_ℝ) ∧ (A j i = 0 → ⟪U j, V i⟫_ℝ ≤ τ - m)

/-- Definitional unfolding of `IsMarginEmbedding`. -/
theorem isMarginEmbedding_def {d N n : ℕ} (A : Matrix (Fin N) (Fin n) ℝ) (m τ : ℝ)
    (U : Fin N → EuclideanSpace ℝ (Fin d)) (V : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsMarginEmbedding A m τ U V ↔
      0 ≤ m ∧ (∀ j, ‖U j‖ = 1) ∧ (∀ i, ‖V i‖ = 1) ∧
        ∀ j i, (A j i = 1 → τ + m ≤ ⟪U j, V i⟫_ℝ) ∧ (A j i = 0 → ⟪U j, V i⟫_ℝ ≤ τ - m) := Iff.rfl

/-- Characterization of `IsMarginEmbedding`. -/
@[simp, grind =] theorem isMarginEmbedding_iff {d N n : ℕ} (A : Matrix (Fin N) (Fin n) ℝ)
    (m τ : ℝ) (U : Fin N → EuclideanSpace ℝ (Fin d)) (V : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsMarginEmbedding A m τ U V ↔
      0 ≤ m ∧ (∀ j, ‖U j‖ = 1) ∧ (∀ i, ‖V i‖ = 1) ∧
        ∀ j i, (A j i = 1 → τ + m ≤ ⟪U j, V i⟫_ℝ) ∧ (A j i = 0 → ⟪U j, V i⟫_ℝ ≤ τ - m) := Iff.rfl

/-- Decreasing `m` to a nonnegative value preserves `IsMarginEmbedding`. -/
theorem IsMarginEmbedding.mono_margin {d N n : ℕ} {A : Matrix (Fin N) (Fin n) ℝ}
    {m₁ m₂ τ : ℝ} {U : Fin N → EuclideanSpace ℝ (Fin d)} {V : Fin n → EuclideanSpace ℝ (Fin d)}
    (hm₂ : 0 ≤ m₂) (hm : m₂ ≤ m₁) (h : IsMarginEmbedding A m₁ τ U V) :
    IsMarginEmbedding A m₂ τ U V :=
  ⟨hm₂, h.2.1, h.2.2.1, fun j i ↦
    ⟨fun h1 ↦ (add_le_add_right hm τ).trans ((h.2.2.2 j i).1 h1),
      fun h0 ↦ ((h.2.2.2 j i).2 h0).trans (sub_le_sub_left hm τ)⟩⟩

/-- Swapping `U` and `V` gives a relative-bias-`0` embedding of `Aᵀ`. -/
theorem IsMarginEmbedding.transpose_zero {d N n : ℕ} {A : Matrix (Fin N) (Fin n) ℝ} {m : ℝ}
    {U : Fin N → EuclideanSpace ℝ (Fin d)} {V : Fin n → EuclideanSpace ℝ (Fin d)}
    (h : IsMarginEmbedding A m 0 U V) : IsMarginEmbedding Aᵀ m 0 V U :=
  ⟨h.1, h.2.2.1, h.2.1, fun i j ↦ by rw [real_inner_comm]; exact h.2.2.2 j i⟩

/-- Restricting `U` and `V` along row/column maps preserves `IsMarginEmbedding`. -/
theorem IsMarginEmbedding.submatrix {d N n M m' : ℕ} {A : Matrix (Fin N) (Fin n) ℝ} {m τ : ℝ}
    {U : Fin N → EuclideanSpace ℝ (Fin d)} {V : Fin n → EuclideanSpace ℝ (Fin d)}
    (h : IsMarginEmbedding A m τ U V) (r : Fin M → Fin N) (c : Fin m' → Fin n) :
    IsMarginEmbedding (A.submatrix r c) m τ (U ∘ r) (V ∘ c) :=
  ⟨h.1, fun j ↦ h.2.1 (r j), fun i ↦ h.2.2.1 (c i), fun j i ↦ h.2.2.2 (r j) (c i)⟩

/-- Zero-padding linear isometry from `Fin d₁` to `Fin d₂` for `d₁ ≤ d₂`. -/
noncomputable def castLELinearIsometry {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    EuclideanSpace ℝ (Fin d₁) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d₂) :=
  LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hd)

/-- Zero-padding lifts `IsMarginEmbedding` to any larger dimension `d₂ ≥ d₁`. -/
theorem IsMarginEmbedding.castLE_dim {d₁ d₂ N n : ℕ} (hd : d₁ ≤ d₂)
    {A : Matrix (Fin N) (Fin n) ℝ} {m τ : ℝ}
    {U : Fin N → EuclideanSpace ℝ (Fin d₁)} {V : Fin n → EuclideanSpace ℝ (Fin d₁)}
    (h : IsMarginEmbedding A m τ U V) :
    IsMarginEmbedding A m τ (fun j ↦ castLELinearIsometry hd (U j))
      (fun i ↦ castLELinearIsometry hd (V i)) :=
  ⟨h.1, fun j ↦ by simpa only [LinearIsometry.norm_map] using h.2.1 j,
    fun i ↦ by simpa only [LinearIsometry.norm_map] using h.2.2.1 i,
    fun j i ↦ by simpa only [LinearIsometry.inner_map_map] using h.2.2.2 j i⟩

/-- Signed entry `±1` associated with entry `(j, i)` of `A`. -/
noncomputable def entrySign {N n : ℕ} (A : Matrix (Fin N) (Fin n) ℝ)
    (j : Fin N) (i : Fin n) : ℝ := if A j i = 1 then 1 else -1

/-- Definitional unfolding of `entrySign`. -/
theorem entrySign_def {N n : ℕ} (A : Matrix (Fin N) (Fin n) ℝ) (j : Fin N) (i : Fin n) :
    entrySign A j i = if A j i = 1 then 1 else -1 := by rfl

/-- `entrySign A j i = 1` when `A j i = 1`. -/
@[simp, grind =] theorem entrySign_of_eq_one {N n : ℕ} {A : Matrix (Fin N) (Fin n) ℝ}
    {j : Fin N} {i : Fin n} (h : A j i = 1) : entrySign A j i = 1 := by
  simp [entrySign_def, h]

/-- `entrySign A j i = -1` when `A j i = 0`. -/
@[simp, grind =] theorem entrySign_of_eq_zero {N n : ℕ} {A : Matrix (Fin N) (Fin n) ℝ}
    {j : Fin N} {i : Fin n} (h : A j i = 0) : entrySign A j i = -1 := by
  simp [entrySign_def, h]

/-- Every `entrySign` value is `1` or `-1`. -/
theorem entrySign_eq_one_or_neg_one {N n : ℕ} (A : Matrix (Fin N) (Fin n) ℝ)
    (j : Fin N) (i : Fin n) : entrySign A j i = 1 ∨ entrySign A j i = -1 := by
  by_cases h : A j i = 1 <;> simp [entrySign_def, h]

/-- `|entrySign A j i| = 1`. -/
@[simp] theorem abs_entrySign {N n : ℕ} (A : Matrix (Fin N) (Fin n) ℝ) (j : Fin N) (i : Fin n) :
    |entrySign A j i| = 1 := by rcases entrySign_eq_one_or_neg_one A j i with h | h <;> simp [h]

/-- `(entrySign A j i) ^ 2 = 1`. -/
@[simp] theorem entrySign_sq {N n : ℕ} (A : Matrix (Fin N) (Fin n) ℝ) (j : Fin N) (i : Fin n) :
    entrySign A j i ^ 2 = 1 := by rcases entrySign_eq_one_or_neg_one A j i with h | h <;> simp [h]

/-- In a relative-bias-`0` embedding of binary `A`, every signed inner product is `≥ m`. -/
theorem IsMarginEmbedding.entrySign_mul_inner_ge {d N n : ℕ} {A : Matrix (Fin N) (Fin n) ℝ}
    (hA : IsBinaryMatrix A) {m : ℝ} {U : Fin N → EuclideanSpace ℝ (Fin d)}
    {V : Fin n → EuclideanSpace ℝ (Fin d)} (h : IsMarginEmbedding A m 0 U V)
    (j : Fin N) (i : Fin n) : m ≤ entrySign A j i * ⟪U j, V i⟫_ℝ := by
  rcases hA j i with h0 | h1
  · rw [entrySign_of_eq_zero h0]; linarith [(h.2.2.2 j i).2 h0]
  · rw [entrySign_of_eq_one h1]; linarith [(h.2.2.2 j i).1 h1]

/-- Signed characterization of relative-bias-`0` margin embeddings for binary `A`. -/
theorem isMarginEmbedding_zero_iff_entrySign {d N n : ℕ} {A : Matrix (Fin N) (Fin n) ℝ}
    (hA : IsBinaryMatrix A) {m : ℝ} (U : Fin N → EuclideanSpace ℝ (Fin d))
    (V : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsMarginEmbedding A m 0 U V ↔
      0 ≤ m ∧ (∀ j, ‖U j‖ = 1) ∧ (∀ i, ‖V i‖ = 1) ∧
        ∀ j i, m ≤ entrySign A j i * ⟪U j, V i⟫_ℝ := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.entrySign_mul_inner_ge hA⟩, ?_⟩
  rintro ⟨hm, hU, hV, hsign⟩
  refine ⟨hm, hU, hV, fun j i ↦ ⟨fun h1 ↦ ?_, fun h0 ↦ ?_⟩⟩
  · have hle := hsign j i; rw [entrySign_of_eq_one h1] at hle; linarith
  · have hle := hsign j i; rw [entrySign_of_eq_zero h0] at hle; linarith

/-- Alias matching the `signed` naming for `isMarginEmbedding_zero_iff_entrySign`. -/
theorem isMarginEmbedding_zero_iff_signed {d N n : ℕ} {A : Matrix (Fin N) (Fin n) ℝ}
    (hA : IsBinaryMatrix A) {m : ℝ} (U : Fin N → EuclideanSpace ℝ (Fin d))
    (V : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsMarginEmbedding A m 0 U V ↔
      0 ≤ m ∧ (∀ j, ‖U j‖ = 1) ∧ (∀ i, ‖V i‖ = 1) ∧
        ∀ j i, m ≤ entrySign A j i * ⟪U j, V i⟫_ℝ :=
  isMarginEmbedding_zero_iff_entrySign hA U V

/-- Existence of a dimension-`d`, margin-`m`, relative-bias-`τ` embedding of `A`. -/
def HasMarginEmbedding {N n : ℕ} (d : ℕ) (A : Matrix (Fin N) (Fin n) ℝ) (m τ : ℝ) : Prop :=
  ∃ (U : Fin N → EuclideanSpace ℝ (Fin d)) (V : Fin n → EuclideanSpace ℝ (Fin d)),
    IsMarginEmbedding A m τ U V

/-- Definitional unfolding of `HasMarginEmbedding`. -/
theorem hasMarginEmbedding_def {N n : ℕ} (d : ℕ) (A : Matrix (Fin N) (Fin n) ℝ) (m τ : ℝ) :
    HasMarginEmbedding d A m τ ↔
      ∃ (U : Fin N → EuclideanSpace ℝ (Fin d)) (V : Fin n → EuclideanSpace ℝ (Fin d)),
        IsMarginEmbedding A m τ U V := Iff.rfl

/-- Characterization of `HasMarginEmbedding`. -/
@[simp, grind =] theorem hasMarginEmbedding_iff {N n : ℕ} (d : ℕ) (A : Matrix (Fin N) (Fin n) ℝ)
    (m τ : ℝ) : HasMarginEmbedding d A m τ ↔
      ∃ (U : Fin N → EuclideanSpace ℝ (Fin d)) (V : Fin n → EuclideanSpace ℝ (Fin d)),
        IsMarginEmbedding A m τ U V := Iff.rfl

/-- Dimension monotonicity of `HasMarginEmbedding`. -/
theorem HasMarginEmbedding.mono_dim {N n d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    {A : Matrix (Fin N) (Fin n) ℝ} {m τ : ℝ} (h : HasMarginEmbedding d₁ A m τ) :
    HasMarginEmbedding d₂ A m τ := let ⟨_, _, hUV⟩ := h; ⟨_, _, hUV.castLE_dim hd⟩

/-- Margin monotonicity of `HasMarginEmbedding`. -/
theorem HasMarginEmbedding.mono_margin {N n d : ℕ} {A : Matrix (Fin N) (Fin n) ℝ}
    {m₁ m₂ τ : ℝ} (hm₂ : 0 ≤ m₂) (hm : m₂ ≤ m₁) (h : HasMarginEmbedding d A m₁ τ) :
    HasMarginEmbedding d A m₂ τ := let ⟨U, V, hUV⟩ := h; ⟨U, V, hUV.mono_margin hm₂ hm⟩

/-- Transposition preserves relative-bias-`0` embeddability. -/
theorem HasMarginEmbedding.transpose_zero {N n d : ℕ} {A : Matrix (Fin N) (Fin n) ℝ} {m : ℝ}
    (h : HasMarginEmbedding d A m 0) : HasMarginEmbedding d Aᵀ m 0 :=
  let ⟨U, V, hUV⟩ := h; ⟨V, U, hUV.transpose_zero⟩

/-- Restricting to a submatrix preserves `HasMarginEmbedding`. -/
theorem HasMarginEmbedding.submatrix {N n M m' d : ℕ} {A : Matrix (Fin N) (Fin n) ℝ} {m τ : ℝ}
    (h : HasMarginEmbedding d A m τ) (r : Fin M → Fin N) (c : Fin m' → Fin n) :
    HasMarginEmbedding d (A.submatrix r c) m τ :=
  let ⟨U, V, hUV⟩ := h; ⟨U ∘ r, V ∘ c, hUV.submatrix r c⟩

/-- Every matrix admits a margin-`0`, relative-bias-`0` embedding in dimension `d ≥ 2`. -/
theorem hasMarginEmbedding_zero_of_two_le_dim {d N n : ℕ} (hd : 2 ≤ d)
    (A : Matrix (Fin N) (Fin n) ℝ) : HasMarginEmbedding d A 0 0 := by
  let i0 : Fin d := ⟨0, by omega⟩; let i1 : Fin d := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  refine ⟨fun _ ↦ EuclideanSpace.single i0 1, fun _ ↦ EuclideanSpace.single i1 1, le_rfl,
    fun _ ↦ EuclideanSpace.orthonormal_single.1 i0,
    fun _ ↦ EuclideanSpace.orthonormal_single.1 i1, fun _ _ ↦ ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩⟩
  · rw [EuclideanSpace.inner_single_left]; simp [hne]
  · rw [EuclideanSpace.inner_single_left]; simp [hne]

end MarginEmbeddings

/-! ## 3. Restricted-Dimension Margin, Margin Complexity & Sign Rank -/

section RestrictedMargin

/-- Extended-real optimal margin in dimension `d`, returning `⊥ = -∞` when infeasible. -/
noncomputable def restrictedMarginEReal {N n : ℕ} (d : ℕ) (A : Matrix (Fin N) (Fin n) ℝ) :
    EReal := sSup {x : EReal | ∃ m : ℝ, HasMarginEmbedding d A m 0 ∧ x = (m : EReal)}

/-- Definitional unfolding of `restrictedMarginEReal`. -/
theorem restrictedMarginEReal_def {N n : ℕ} (d : ℕ) (A : Matrix (Fin N) (Fin n) ℝ) :
    restrictedMarginEReal d A =
      sSup {x : EReal | ∃ m : ℝ, HasMarginEmbedding d A m 0 ∧ x = (m : EReal)} := by rfl

/-- Real-valued optimal margin `m^{rd}(d, A)` in dimension `d`. -/
noncomputable def restrictedMargin {N n : ℕ} (d : ℕ) (A : Matrix (Fin N) (Fin n) ℝ) : ℝ :=
  sSup {m : ℝ | HasMarginEmbedding d A m 0}

/-- Definitional unfolding of `restrictedMargin`. -/
theorem restrictedMargin_def {N n : ℕ} (d : ℕ) (A : Matrix (Fin N) (Fin n) ℝ) :
    restrictedMargin d A = sSup {m : ℝ | HasMarginEmbedding d A m 0} := by rfl

/-- Every feasible relative-bias-`0` margin of a nonempty binary matrix is at most `1`. -/
theorem margin_le_one_of_hasMarginEmbedding {N n d : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    {A : Matrix (Fin N) (Fin n) ℝ} (hA : IsBinaryMatrix A) {m : ℝ}
    (h : HasMarginEmbedding d A m 0) : m ≤ 1 := by
  rcases h with ⟨U, V, _, hU, hV, hinner⟩
  let j0 : Fin N := ⟨0, by omega⟩; let i0 : Fin n := ⟨0, by omega⟩
  have habs : |⟪U j0, V i0⟫_ℝ| ≤ 1 :=
    (abs_real_inner_le_norm _ _).trans_eq (by rw [hU j0, hV i0, mul_one])
  rcases hA j0 i0 with h0 | h1
  · linarith [(hinner j0 i0).2 h0, (abs_le.mp habs).1]
  · linarith [(hinner j0 i0).1 h1, (abs_le.mp habs).2]

/-- Feasible relative-bias-`0` margins of a nonempty binary matrix are bounded above by `1`. -/
theorem bddAbove_hasMarginEmbedding {N n d : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    {A : Matrix (Fin N) (Fin n) ℝ} (hA : IsBinaryMatrix A) :
    BddAbove {m : ℝ | HasMarginEmbedding d A m 0} :=
  ⟨1, fun _ hm ↦ margin_le_one_of_hasMarginEmbedding hN hn hA hm⟩

/-- Any feasible relative-bias-`0` margin `m` satisfies `m ≤ restrictedMargin d A`. -/
theorem le_restrictedMargin_of_hasMarginEmbedding {N n d : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    {A : Matrix (Fin N) (Fin n) ℝ} (hA : IsBinaryMatrix A) {m : ℝ}
    (hm : HasMarginEmbedding d A m 0) : m ≤ restrictedMargin d A :=
  le_csSup (bddAbove_hasMarginEmbedding hN hn hA) hm

/-- For a nonempty binary matrix, `restrictedMargin d A ≤ 1`. -/
theorem restrictedMargin_le_one {N n d : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    {A : Matrix (Fin N) (Fin n) ℝ} (hA : IsBinaryMatrix A) : restrictedMargin d A ≤ 1 := by
  by_cases hne : ({m : ℝ | HasMarginEmbedding d A m 0}).Nonempty
  · exact csSup_le hne fun _ hm ↦ margin_le_one_of_hasMarginEmbedding hN hn hA hm
  · rw [restrictedMargin_def, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact zero_le_one

/-- `restrictedMargin d A` is always nonnegative. -/
theorem restrictedMargin_nonneg {N n d : ℕ} (A : Matrix (Fin N) (Fin n) ℝ) :
    0 ≤ restrictedMargin d A := by
  rw [restrictedMargin_def]
  exact Real.sSup_nonneg fun _ hm ↦ hm.choose_spec.choose_spec.1

/-- **Compactness attainment**: if nonempty binary `A` has a margin embedding in dimension `d`,
then `restrictedMargin d A` is attained by some embedding (Footnote 1). -/
theorem exists_isMarginEmbedding_restrictedMargin {d N n : ℕ} {A : Matrix (Fin N) (Fin n) ℝ}
    (hN : 1 ≤ N) (hn : 1 ≤ n) (hA : IsBinaryMatrix A) (hne : ∃ m, HasMarginEmbedding d A m 0) :
    HasMarginEmbedding d A (restrictedMargin d A) 0 := by
  let S : Set (EuclideanSpace ℝ (Fin d)) := Metric.sphere 0 1
  let K : Set ((Fin N → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d))) :=
    (Set.univ.pi fun _ ↦ S) ×ˢ (Set.univ.pi fun _ ↦ S)
  have hK : IsCompact K := (isCompact_univ_pi fun _ ↦ isCompact_sphere 0 1).prod
    (isCompact_univ_pi fun _ ↦ isCompact_sphere 0 1)
  rcases hne with ⟨m₀, U₀, V₀, hUV₀⟩
  have hK_ne : K.Nonempty := ⟨(U₀, V₀),
    fun j _ ↦ by simp [S, hUV₀.2.1 j], fun i _ ↦ by simp [S, hUV₀.2.2.1 i]⟩
  have hP_ne : ((Finset.univ : Finset (Fin N)) ×ˢ (Finset.univ : Finset (Fin n))).Nonempty :=
    ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), by simp⟩
  let g : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun p ↦ ((Finset.univ : Finset (Fin N)) ×ˢ (Finset.univ : Finset (Fin n))).inf' hP_ne
      fun ji ↦ entrySign A ji.1 ji.2 * ⟪p.1 ji.1, p.2 ji.2⟫_ℝ
  have hg_cont : Continuous g := Continuous.finset_inf'_apply hP_ne fun ji _ ↦
    continuous_const.mul ((continuous_apply ji.1).fst'.inner (continuous_apply ji.2).snd')
  rcases hK.exists_isMaxOn hK_ne hg_cont.continuousOn with ⟨p, hpK, hpmax⟩
  have hpU : ∀ j, ‖p.1 j‖ = 1 := fun j ↦ by simpa [S] using hpK.1 j trivial
  have hpV : ∀ i, ‖p.2 i‖ = 1 := fun i ↦ by simpa [S] using hpK.2 i trivial
  have hgp_le : g p ≤ restrictedMargin d A := by
    by_cases hnonneg : 0 ≤ g p
    · apply le_restrictedMargin_of_hasMarginEmbedding hN hn hA
      refine ⟨p.1, p.2, (isMarginEmbedding_zero_iff_entrySign hA p.1 p.2).2
        ⟨hnonneg, hpU, hpV, fun j i ↦ Finset.inf'_le
          (fun ji : Fin N × Fin n ↦ entrySign A ji.1 ji.2 * ⟪p.1 ji.1, p.2 ji.2⟫_ℝ)
          (show (j, i) ∈ (Finset.univ : Finset (Fin N)) ×ˢ (Finset.univ : Finset (Fin n)) by
            simp)⟩⟩
    · linarith [restrictedMargin_nonneg (d := d) A]
  have hsup_le : restrictedMargin d A ≤ g p := by
    rw [restrictedMargin_def]
    refine csSup_le ⟨m₀, U₀, V₀, hUV₀⟩ fun m ⟨U, V, hUV⟩ ↦ ?_
    have hm_le : m ≤ g (U, V) :=
      (Finset.le_inf'_iff hP_ne _).2 fun ji _ ↦ hUV.entrySign_mul_inner_ge hA ji.1 ji.2
    exact hm_le.trans (hpmax
      ⟨fun j _ ↦ by simp [S, hUV.2.1 j], fun i _ ↦ by simp [S, hUV.2.2.1 i]⟩)
  refine ⟨p.1, p.2, (isMarginEmbedding_zero_iff_entrySign hA p.1 p.2).2
    ⟨restrictedMargin_nonneg A, hpU, hpV, fun j i ↦ ?_⟩⟩
  rw [← le_antisymm hgp_le hsup_le]
  exact Finset.inf'_le
    (fun ji : Fin N × Fin n ↦ entrySign A ji.1 ji.2 * ⟪p.1 ji.1, p.2 ji.2⟫_ℝ)
    (show (j, i) ∈ (Finset.univ : Finset (Fin N)) ×ˢ (Finset.univ : Finset (Fin n)) by simp)

/-- For feasible nonempty binary `A` and `0 ≤ m`, `m ≤ restrictedMargin d A` iff embeddable. -/
theorem le_restrictedMargin_iff {N n d : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    {A : Matrix (Fin N) (Fin n) ℝ} (hA : IsBinaryMatrix A)
    (hne : ∃ m₀, HasMarginEmbedding d A m₀ 0) {m : ℝ} (hm : 0 ≤ m) :
    m ≤ restrictedMargin d A ↔ HasMarginEmbedding d A m 0 :=
  ⟨fun hle ↦ (exists_isMarginEmbedding_restrictedMargin hN hn hA hne).mono_margin hm hle,
    fun h ↦ le_restrictedMargin_of_hasMarginEmbedding hN hn hA h⟩

/-- Characterization of `restrictedMargin d A ≤ c` for `0 ≤ c` and nonempty binary `A`. -/
theorem restrictedMargin_le_iff {N n d : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    {A : Matrix (Fin N) (Fin n) ℝ} (hA : IsBinaryMatrix A) {c : ℝ} (hc : 0 ≤ c) :
    restrictedMargin d A ≤ c ↔ ∀ m, HasMarginEmbedding d A m 0 → m ≤ c := by
  refine ⟨fun hle _ hm ↦ (le_restrictedMargin_of_hasMarginEmbedding hN hn hA hm).trans hle, ?_⟩
  intro h
  by_cases hne : ({m : ℝ | HasMarginEmbedding d A m 0}).Nonempty
  · exact csSup_le hne h
  · rw [restrictedMargin_def, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; exact hc

/-- `restrictedMarginEReal d A = ⊥` iff no nonnegative margin embedding exists. -/
theorem restrictedMarginEReal_eq_bot_iff {N n d : ℕ} (A : Matrix (Fin N) (Fin n) ℝ) :
    restrictedMarginEReal d A = ⊥ ↔ ¬ ∃ m, HasMarginEmbedding d A m 0 := by
  rw [restrictedMarginEReal_def, sSup_eq_bot]
  exact ⟨fun h ⟨m, hm⟩ ↦ EReal.coe_ne_bot m (h (m : EReal) ⟨m, hm, rfl⟩),
    fun hne _ ⟨m, hm, _⟩ ↦ absurd ⟨m, hm⟩ hne⟩

/-- When an embedding exists in dimension `d`, `restrictedMarginEReal` equals the coercion of
`restrictedMargin`. -/
theorem restrictedMarginEReal_eq_coe_of_exists {N n d : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    {A : Matrix (Fin N) (Fin n) ℝ} (hA : IsBinaryMatrix A)
    (hne : ∃ m, HasMarginEmbedding d A m 0) :
    restrictedMarginEReal d A = (restrictedMargin d A : EReal) := by
  apply le_antisymm
  · exact sSup_le fun _ ⟨m, hm, hmx⟩ ↦
      hmx ▸ EReal.coe_le_coe (le_restrictedMargin_of_hasMarginEmbedding hN hn hA hm)
  · exact le_sSup
      ⟨restrictedMargin d A, exists_isMarginEmbedding_restrictedMargin hN hn hA hne, rfl⟩

/-- `restrictedMargin d A` is nondecreasing in the ambient dimension `d`. -/
theorem restrictedMargin_mono_dim {N n d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) (hN : 1 ≤ N) (hn : 1 ≤ n)
    {A : Matrix (Fin N) (Fin n) ℝ} (hA : IsBinaryMatrix A) :
    restrictedMargin d₁ A ≤ restrictedMargin d₂ A := by
  rw [restrictedMargin_le_iff hN hn hA (restrictedMargin_nonneg A)]
  exact fun _ hm ↦ le_restrictedMargin_of_hasMarginEmbedding hN hn hA (hm.mono_dim hd)

/-- Transposing a nonempty binary matrix preserves `restrictedMargin d`. -/
theorem restrictedMargin_transpose {N n d : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    {A : Matrix (Fin N) (Fin n) ℝ} (hA : IsBinaryMatrix A) :
    restrictedMargin d Aᵀ = restrictedMargin d A := by
  apply le_antisymm
  · rw [restrictedMargin_le_iff hn hN hA.transpose (restrictedMargin_nonneg A)]
    intro m hm
    exact le_restrictedMargin_of_hasMarginEmbedding hN hn hA
      (by simpa only [Matrix.transpose_transpose] using hm.transpose_zero)
  · rw [restrictedMargin_le_iff hN hn hA (restrictedMargin_nonneg Aᵀ)]
    exact fun _ hm ↦
      le_restrictedMargin_of_hasMarginEmbedding hn hN hA.transpose hm.transpose_zero

/-- Taking a nonempty submatrix cannot decrease `restrictedMargin d`. -/
theorem restrictedMargin_submatrix_ge {N n M m' d : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    (hM : 1 ≤ M) (hm' : 1 ≤ m') {A : Matrix (Fin N) (Fin n) ℝ} (hA : IsBinaryMatrix A)
    (r : Fin M → Fin N) (c : Fin m' → Fin n) :
    restrictedMargin d A ≤ restrictedMargin d (A.submatrix r c) := by
  rw [restrictedMargin_le_iff hN hn hA (restrictedMargin_nonneg _)]
  exact fun _ hm ↦
    le_restrictedMargin_of_hasMarginEmbedding hM hm' (hA.submatrix r c) (hm.submatrix r c)

/-- Every nonempty exact `k`-sparse matrix has restricted margin at least `S_{n,k}`. -/
theorem restrictedMargin_kSubsetIncidenceMatrix_le {d N n k : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    {A : Matrix (Fin N) (Fin n) ℝ} (hA : IsExactKSparseMatrix k A) :
    restrictedMargin d (kSubsetIncidenceMatrix n k) ≤ restrictedMargin d A := by
  have hk_le : k ≤ n := by
    let j0 : Fin N := ⟨0, by omega⟩
    calc k = (rowSupport A j0).card := (hA.2 j0).symm
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := Finset.card_fin n
  let r : Fin N → Fin (Nat.choose n k) := fun j ↦ (kSubsetEquiv n k).symm ⟨rowSupport A j, hA.2 j⟩
  have hsub : (kSubsetIncidenceMatrix n k).submatrix r id = A := by
    ext j i; simp only [Matrix.submatrix_apply, id_eq, r]
    rcases hA.1 j i with h0 | h1
    · rw [h0]; exact (kSubsetIncidenceMatrix_eq_zero_iff n k _ i).2 (by simp [h0])
    · rw [h1]; exact (kSubsetIncidenceMatrix_eq_one_iff n k _ i).2 (by simp [h1])
  rw [← hsub]
  exact restrictedMargin_submatrix_ge (Nat.choose_pos hk_le) hn hN hn
    (isBinaryMatrix_kSubsetIncidenceMatrix n k) r id

/-- Unrestricted margin complexity `m^{rd}(+∞, A) = ⨆ d, restrictedMargin d A` (`Problem 1`). -/
noncomputable def unrestrictedMargin {N n : ℕ} (A : Matrix (Fin N) (Fin n) ℝ) : ℝ :=
  ⨆ d : ℕ, restrictedMargin d A

/-- Definitional unfolding of `unrestrictedMargin`. -/
theorem unrestrictedMargin_def {N n : ℕ} (A : Matrix (Fin N) (Fin n) ℝ) :
    unrestrictedMargin A = ⨆ d : ℕ, restrictedMargin d A := by rfl

/-- Standard-basis margin embedding of any nonempty binary matrix `A` in dimension `n` with
margin `1 / √n`. -/
theorem hasMarginEmbedding_inv_sqrt_dim {N n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin N) (Fin n) ℝ} (hA : IsBinaryMatrix A) :
    HasMarginEmbedding n A (1 / Real.sqrt n) 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let U : Fin N → EuclideanSpace ℝ (Fin n) :=
    fun j ↦ (1 / Real.sqrt n) • WithLp.toLp 2 (fun i ↦ entrySign A j i)
  let V : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ EuclideanSpace.single i 1
  refine ⟨U, V, (isMarginEmbedding_zero_iff_entrySign hA U V).2 ⟨by positivity, ?_, ?_, ?_⟩⟩
  · intro j
    have hsq : ‖U j‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      change ∑ i : Fin n, ((1 / Real.sqrt n) * entrySign A j i) ^ 2 = 1
      simp_rw [mul_pow, entrySign_sq, mul_one, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        one_div, inv_pow, Real.sq_sqrt hn_pos.le]
      field_simp [hn_pos.ne']
    nlinarith [norm_nonneg (U j)]
  · exact fun i ↦ EuclideanSpace.orthonormal_single.1 i
  · intro j i
    have hinner : ⟪U j, V i⟫_ℝ = (1 / Real.sqrt n) * entrySign A j i := by
      dsimp only [V]; rw [EuclideanSpace.inner_single_right]; simp [U]
    rw [hinner, ← mul_assoc, mul_comm (entrySign A j i) (1 / Real.sqrt n), mul_assoc,
      ← sq (entrySign A j i), entrySign_sq, mul_one]

/-- For a nonempty binary matrix `A`, `1 / Real.sqrt n ≤ restrictedMargin n A`. -/
theorem inv_sqrt_le_restrictedMargin {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    {A : Matrix (Fin N) (Fin n) ℝ} (hA : IsBinaryMatrix A) :
    1 / Real.sqrt n ≤ restrictedMargin n A :=
  le_restrictedMargin_of_hasMarginEmbedding hN hn hA (hasMarginEmbedding_inv_sqrt_dim hn hA)

/-- Orthogonal projection onto `span ℝ (Set.range V)` shows dimension `n` achieves at least
the restricted margin of any dimension `d` (Footnote 1 of `Introduction.tex`). -/
theorem restrictedMargin_le_self_cols {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    {A : Matrix (Fin N) (Fin n) ℝ} (hA : IsBinaryMatrix A) (d : ℕ) :
    restrictedMargin d A ≤ restrictedMargin n A := by
  rw [restrictedMargin_le_iff hN hn hA (restrictedMargin_nonneg A)]
  intro m hm
  by_cases hm0 : m = 0
  · subst hm0
    exact le_restrictedMargin_of_hasMarginEmbedding hN hn hA
      ((hasMarginEmbedding_inv_sqrt_dim hn hA).mono_margin le_rfl (by positivity))
  · rcases hm with ⟨U, V, hUV⟩
    have hm_pos : 0 < m := lt_of_le_of_ne hUV.1 (Ne.symm hm0)
    have hsign := hUV.entrySign_mul_inner_ge hA
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ (Set.range V)
    have hW_fin : FiniteDimensional ℝ W :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
    have hW_comp : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
    have hW_proj : W.HasOrthogonalProjection :=
      Submodule.HasOrthogonalProjection.ofCompleteSpace W
    have hr_le : Module.finrank ℝ W ≤ n := by
      simpa only [Set.finrank, Fintype.card_fin] using finrank_range_le_card (R := ℝ) V
    let L : W →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
      (castLELinearIsometry hr_le).comp (stdOrthonormalBasis ℝ W).repr.toLinearIsometry
    let P : EuclideanSpace ℝ (Fin d) → W := fun x ↦ W.orthogonalProjectionOnto x
    have hPV_inner : ∀ j i, ⟪P (U j), P (V i)⟫_ℝ = ⟪U j, V i⟫_ℝ := by
      intro j i
      have hVi : V i ∈ W := Submodule.subset_span ⟨i, rfl⟩
      have hPVi : (P (V i) : EuclideanSpace ℝ (Fin d)) = V i := by
        simpa [P] using congrArg Subtype.val
          (W.orthogonalProjectionOnto_mem_subspace_eq_self ⟨V i, hVi⟩)
      rw [Submodule.coe_inner, hPVi]
      have hPU : (P (U j) : EuclideanSpace ℝ (Fin d)) = W.starProjection (U j) :=
        (W.coe_orthogonalProjectionOnto_apply (U j)).symm
      rw [hPU]
      have h0 : ⟪U j - W.starProjection (U j), V i⟫_ℝ = 0 :=
        W.starProjection_inner_eq_zero (U j) (V i) hVi
      rw [inner_sub_left, sub_eq_zero] at h0; exact h0.symm
    have hPU_norm_le : ∀ j, ‖P (U j)‖ ≤ 1 := fun j ↦ by
      have h1 : ‖P (U j)‖ = ‖W.starProjection (U j)‖ := by
        rw [← Submodule.norm_coe, ← W.coe_orthogonalProjectionOnto_apply]
      rw [h1]; exact (W.norm_starProjection_apply_le (U j)).trans_eq (hUV.2.1 j)
    have hPU_ne : ∀ j, P (U j) ≠ 0 := fun j h0 ↦ by
      have hge := hsign j ⟨0, by omega⟩
      rw [← hPV_inner j ⟨0, by omega⟩, h0, inner_zero_left, mul_zero] at hge; linarith
    have hPV_norm : ∀ i, ‖P (V i)‖ = 1 := fun i ↦ by
      have hVi : V i ∈ W := Submodule.subset_span ⟨i, rfl⟩
      have hPVi : P (V i) = ⟨V i, hVi⟩ :=
        W.orthogonalProjectionOnto_mem_subspace_eq_self ⟨V i, hVi⟩
      rw [hPVi]; exact hUV.2.2.1 i
    let U' : Fin N → EuclideanSpace ℝ (Fin n) := fun j ↦ L (‖P (U j)‖⁻¹ • P (U j))
    let V' : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ L (P (V i))
    refine le_restrictedMargin_of_hasMarginEmbedding hN hn hA
      ⟨U', V', (isMarginEmbedding_zero_iff_entrySign hA U' V').2 ⟨hUV.1, ?_, ?_, ?_⟩⟩
    · intro j; rw [L.norm_map, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hPU_ne j))]
    · exact fun i ↦ by rw [L.norm_map, hPV_norm i]
    · intro j i
      have hPU_pos : 0 < ‖P (U j)‖ := norm_pos_iff.mpr (hPU_ne j)
      have hinv_ge : 1 ≤ ‖P (U j)‖⁻¹ := (one_le_inv₀ hPU_pos).mpr (hPU_norm_le j)
      have hinn : ⟪U' j, V' i⟫_ℝ = ‖P (U j)‖⁻¹ * ⟪U j, V i⟫_ℝ := by
        dsimp only [U', V']
        rw [L.inner_map_map, @real_inner_smul_left ↥W _ _ _ _ _, hPV_inner j i]
      rw [hinn, show entrySign A j i * (‖P (U j)‖⁻¹ * ⟪U j, V i⟫_ℝ) =
          ‖P (U j)‖⁻¹ * (entrySign A j i * ⟪U j, V i⟫_ℝ) by ring]
      calc m = 1 * m := (one_mul m).symm
        _ ≤ ‖P (U j)‖⁻¹ * m := mul_le_mul_of_nonneg_right hinv_ge hm_pos.le
        _ ≤ ‖P (U j)‖⁻¹ * (entrySign A j i * ⟪U j, V i⟫_ℝ) :=
          mul_le_mul_of_nonneg_left (hsign j i) (inv_nonneg.mpr hPU_pos.le)

/-- For a nonempty binary matrix `A`, `unrestrictedMargin A = restrictedMargin n A`. -/
theorem unrestrictedMargin_eq_restrictedMargin {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    {A : Matrix (Fin N) (Fin n) ℝ} (hA : IsBinaryMatrix A) :
    unrestrictedMargin A = restrictedMargin n A := by
  rw [unrestrictedMargin_def]
  exact le_antisymm (ciSup_le (restrictedMargin_le_self_cols hN hn hA))
    (le_ciSup (f := fun d ↦ restrictedMargin d A)
      ⟨1, Set.forall_mem_range.mpr fun _ ↦ restrictedMargin_le_one hN hn hA⟩ n)

/-- For a nonempty binary matrix `A`, `unrestrictedMargin A` is attained in dimension `n`. -/
theorem exists_isMarginEmbedding_unrestrictedMargin {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    {A : Matrix (Fin N) (Fin n) ℝ} (hA : IsBinaryMatrix A) :
    HasMarginEmbedding n A (unrestrictedMargin A) 0 := by
  rw [unrestrictedMargin_eq_restrictedMargin hN hn hA]
  exact exists_isMarginEmbedding_restrictedMargin hN hn hA
    ⟨1 / Real.sqrt n, hasMarginEmbedding_inv_sqrt_dim hn hA⟩

/-- For a nonempty binary matrix `A`, `0 < unrestrictedMargin A`. -/
theorem unrestrictedMargin_pos {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    {A : Matrix (Fin N) (Fin n) ℝ} (hA : IsBinaryMatrix A) : 0 < unrestrictedMargin A := by
  rw [unrestrictedMargin_eq_restrictedMargin hN hn hA]
  exact lt_of_lt_of_le (one_div_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)))
    (inv_sqrt_le_restrictedMargin hN hn hA)

/-- For a nonempty binary matrix `A`, `unrestrictedMargin A ≤ 1`. -/
theorem unrestrictedMargin_le_one {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    {A : Matrix (Fin N) (Fin n) ℝ} (hA : IsBinaryMatrix A) : unrestrictedMargin A ≤ 1 := by
  rw [unrestrictedMargin_eq_restrictedMargin hN hn hA]
  exact restrictedMargin_le_one hN hn hA

/-- Transposing a nonempty binary matrix preserves `unrestrictedMargin`. -/
theorem unrestrictedMargin_transpose {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    {A : Matrix (Fin N) (Fin n) ℝ} (hA : IsBinaryMatrix A) :
    unrestrictedMargin Aᵀ = unrestrictedMargin A := by
  simp only [unrestrictedMargin_def]
  exact iSup_congr fun d ↦ restrictedMargin_transpose hN hn hA

/-- Sign rank `sr(A)` is the smallest ambient dimension `d` with `0 < restrictedMargin d A`. -/
noncomputable def signRank {N n : ℕ} (A : Matrix (Fin N) (Fin n) ℝ) : ℕ :=
  sInf {d : ℕ | 0 < restrictedMargin d A}

/-- Definitional unfolding of `signRank`. -/
theorem signRank_def {N n : ℕ} (A : Matrix (Fin N) (Fin n) ℝ) :
    signRank A = sInf {d : ℕ | 0 < restrictedMargin d A} := by rfl

/-- For a nonempty binary matrix `A`, `0 < restrictedMargin (signRank A) A`. -/
theorem restrictedMargin_signRank_pos {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    {A : Matrix (Fin N) (Fin n) ℝ} (hA : IsBinaryMatrix A) :
    0 < restrictedMargin (signRank A) A := by
  have hne : ({d : ℕ | 0 < restrictedMargin d A}).Nonempty := by
    refine ⟨n, ?_⟩; change 0 < restrictedMargin n A
    rw [← unrestrictedMargin_eq_restrictedMargin hN hn hA]; exact unrestrictedMargin_pos hN hn hA
  exact Nat.sInf_mem hne

/-- For a nonempty binary matrix `A`, `signRank A ≤ n`. -/
theorem signRank_le_self {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    {A : Matrix (Fin N) (Fin n) ℝ} (hA : IsBinaryMatrix A) : signRank A ≤ n := by
  refine Nat.sInf_le ?_; change 0 < restrictedMargin n A
  rw [← unrestrictedMargin_eq_restrictedMargin hN hn hA]; exact unrestrictedMargin_pos hN hn hA

/-- For a nonempty binary matrix `A`, `signRank A ≤ d` iff `0 < restrictedMargin d A`. -/
theorem signRank_le_iff {N n d : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    {A : Matrix (Fin N) (Fin n) ℝ} (hA : IsBinaryMatrix A) :
    signRank A ≤ d ↔ 0 < restrictedMargin d A :=
  ⟨fun hd ↦ lt_of_lt_of_le (restrictedMargin_signRank_pos hN hn hA)
    (restrictedMargin_mono_dim hd hN hn hA), fun hd ↦ Nat.sInf_le hd⟩

end RestrictedMargin

/-! ## 4. Relative Bias Reduction (Proposition `prop:rb`) & Counterexample -/

section RelativeBiasReduction

private noncomputable def appendCoord {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u) t)

private lemma inner_appendCoord {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) (s t : ℝ) :
    ⟪appendCoord u s, appendCoord v t⟫_ℝ = ⟪u, v⟫_ℝ + s * t := by
  rw [PiLp.inner_apply, Fin.sum_univ_castSucc (n := d)]
  simp only [appendCoord, Fin.snoc_castSucc, Fin.snoc_last, RCLike.inner_apply, conj_trivial]
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm t s]

private lemma norm_sq_appendCoord {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    ‖appendCoord u s‖ ^ 2 = ‖u‖ ^ 2 + s ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_appendCoord, real_inner_self_eq_norm_sq]; ring

/-- **Proposition `prop:rb` (`SimpleAppendix.tex:5-15`)**: any margin-`m`, relative-bias-`τ`
embedding in dimension `d` lifts to a margin-`m / (1 + |τ|)`, relative-bias-`0` embedding in
dimension `d + 1`. -/
theorem hasMarginEmbedding_succ_zero_bias {d N n : ℕ} {A : Matrix (Fin N) (Fin n) ℝ} {m τ : ℝ}
    (h : HasMarginEmbedding d A m τ) : HasMarginEmbedding (d + 1) A (m / (1 + |τ|)) 0 := by
  rcases h with ⟨U, V, hm, hU, hV, hinner⟩
  have h1τ_pos : 0 < 1 + |τ| := by positivity
  let a : ℝ := 1 / Real.sqrt (1 + |τ|)
  let b : ℝ := Real.sqrt |τ| / Real.sqrt (1 + |τ|)
  let sgn : ℝ := if 0 ≤ τ then 1 else -1
  have hab_sq : a ^ 2 + b ^ 2 = 1 := by
    simp only [a, b, div_pow, one_pow, Real.sq_sqrt (abs_nonneg τ), Real.sq_sqrt h1τ_pos.le]
    field_simp [h1τ_pos.ne']
  have hsgn_sq : sgn ^ 2 = 1 := by by_cases hτ : 0 ≤ τ <;> simp [sgn, hτ]
  have hsgn_mul : sgn * b ^ 2 = τ / (1 + |τ|) := by
    simp only [b, div_pow, Real.sq_sqrt (abs_nonneg τ), Real.sq_sqrt h1τ_pos.le]
    by_cases hτ : 0 ≤ τ
    · simp only [sgn, hτ, ↓reduceIte, one_mul, abs_of_nonneg hτ]
    · simp only [sgn, hτ, ↓reduceIte, abs_of_neg (not_le.mp hτ)]; ring
  let U' : Fin N → EuclideanSpace ℝ (Fin (d + 1)) := fun j ↦ appendCoord (a • U j) (-sgn * b)
  let V' : Fin n → EuclideanSpace ℝ (Fin (d + 1)) := fun i ↦ appendCoord (a • V i) b
  refine ⟨U', V', div_nonneg hm h1τ_pos.le, ?_, ?_, ?_⟩
  · intro j
    have hsq : ‖U' j‖ ^ 2 = 1 := by
      rw [norm_sq_appendCoord, norm_smul, hU j, mul_one, Real.norm_eq_abs, sq_abs]
      calc a ^ 2 + (-sgn * b) ^ 2 = a ^ 2 + sgn ^ 2 * b ^ 2 := by ring
        _ = 1 := by rw [hsgn_sq, one_mul]; exact hab_sq
    nlinarith [norm_nonneg (U' j)]
  · intro i
    have hsq : ‖V' i‖ ^ 2 = 1 := by
      rw [norm_sq_appendCoord, norm_smul, hV i, mul_one, Real.norm_eq_abs, sq_abs]; exact hab_sq
    nlinarith [norm_nonneg (V' i)]
  · intro j i
    have hinn : ⟪U' j, V' i⟫_ℝ = (⟪U j, V i⟫_ℝ - τ) / (1 + |τ|) := by
      rw [inner_appendCoord, real_inner_smul_left, real_inner_smul_right]
      have ha2 : a * a = 1 / (1 + |τ|) := by
        simp only [a, one_div, ← sq, inv_pow, Real.sq_sqrt h1τ_pos.le]
      calc a * (a * ⟪U j, V i⟫_ℝ) + -sgn * b * b = (a * a) * ⟪U j, V i⟫_ℝ - sgn * b ^ 2 := by ring
        _ = (⟪U j, V i⟫_ℝ - τ) / (1 + |τ|) := by rw [ha2, hsgn_mul]; ring
    refine ⟨fun h1 ↦ ?_, fun h0 ↦ ?_⟩
    · rw [zero_add, hinn]
      exact div_le_div_of_nonneg_right (by linarith [(hinner j i).1 h1]) h1τ_pos.le
    · rw [zero_sub, hinn, ← neg_div]
      exact div_le_div_of_nonneg_right (by linarith [(hinner j i).2 h0]) h1τ_pos.le

/-- **Proposition `prop:rb` (with non-constant hypothesis)**: if `A` has both `1` and `0`
entries, then `|τ| ≤ 1`, hence `m / 2 ≤ m / (1 + |τ|)` and a margin-`m / 2`, relative-bias-`0`
embedding exists in dimension `d + 1`. -/
theorem hasMarginEmbedding_succ_half_of_hasOne_hasZero {d N n : ℕ}
    {A : Matrix (Fin N) (Fin n) ℝ} {m τ : ℝ}
    (h1 : ∃ j i, A j i = 1) (h0 : ∃ j i, A j i = 0) (h : HasMarginEmbedding d A m τ) :
    m / 2 ≤ m / (1 + |τ|) ∧ HasMarginEmbedding (d + 1) A (m / 2) 0 := by
  rcases h with ⟨U, V, hm, hU, hV, hinner⟩
  rcases h1 with ⟨j1, i1, hj1⟩; rcases h0 with ⟨j0, i0, hj0⟩
  have hτ_le : τ ≤ 1 := by
    have hcs := (real_inner_le_norm (U j1) (V i1)).trans_eq (by rw [hU j1, hV i1, mul_one])
    linarith [(hinner j1 i1).1 hj1]
  have hτ_ge : -1 ≤ τ := by
    have habs : |⟪U j0, V i0⟫_ℝ| ≤ 1 :=
      (abs_real_inner_le_norm _ _).trans_eq (by rw [hU j0, hV i0, mul_one])
    linarith [(hinner j0 i0).2 hj0, (abs_le.mp habs).1]
  have hdiv : m / 2 ≤ m / (1 + |τ|) :=
    div_le_div_of_nonneg_left hm (by positivity) (by linarith [abs_le.mpr ⟨hτ_ge, hτ_le⟩])
  exact ⟨hdiv, (hasMarginEmbedding_succ_zero_bias ⟨U, V, hm, hU, hV, hinner⟩).mono_margin
    (by positivity) hdiv⟩

/-- **Errata counterexample (`SimpleAppendix.tex:5-15`)**: for `A = 0` (`2 × 2`) and `d = 2`,
`(m, τ) = (3, 4)` is feasible while `3 / 2 > 3 / (1 + |4|)` and margin `3 / 2` is infeasible at
relative bias `0` in every dimension. -/
theorem not_hasMarginEmbedding_half_allZero_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 0
    HasMarginEmbedding 2 A 3 4 ∧
      ¬ (3 / (2 : ℝ) ≤ 3 / (1 + |(4 : ℝ)|)) ∧
      ∀ D : ℕ, ¬ HasMarginEmbedding D A (3 / 2) 0 := by
  intro A
  refine ⟨⟨fun _ ↦ EuclideanSpace.single 0 1, fun _ ↦ EuclideanSpace.single 0 1, by norm_num,
    fun _ ↦ EuclideanSpace.orthonormal_single.1 0, fun _ ↦ EuclideanSpace.orthonormal_single.1 0,
    fun _ _ ↦ ⟨fun h1 ↦ by simp [A] at h1, fun _ ↦ by
      rw [EuclideanSpace.inner_single_left]; norm_num⟩⟩, by norm_num, fun D hD ↦ ?_⟩
  have hm1 := margin_le_one_of_hasMarginEmbedding (N := 2) (n := 2) (d := D)
    (by omega) (by omega) (A := A) (fun _ _ ↦ Or.inl rfl) hD
  norm_num at hm1

end RelativeBiasReduction

/-! ## 5. Convex-Hull Equivalence (`lem:convexhullequivalentofmargin`) -/

section ConvexHullEquivalence

/-- **Lemma `lem:convexhullequivalentofmargin` (forward direction, `Introduction.tex:241`)**. -/
theorem norm_ge_of_mem_convexHull_signed {D n : ℕ} (V : Fin n → EuclideanSpace ℝ (Fin D))
    (σ : Fin n → ℝ) (hσ : ∀ i, σ i = 1 ∨ σ i = -1) {m : ℝ}
    {U : EuclideanSpace ℝ (Fin D)} (hU : ‖U‖ = 1)
    (hsep : ∀ i, (σ i = 1 → m ≤ ⟪U, V i⟫_ℝ) ∧ (σ i = -1 → ⟪U, V i⟫_ℝ ≤ -m))
    {x : EuclideanSpace ℝ (Fin D)} (hx : x ∈ convexHull ℝ (Set.range fun i ↦ σ i • V i)) :
    m ≤ ‖x‖ := by
  have hsub : convexHull ℝ (Set.range fun i ↦ σ i • V i) ⊆ {y | m ≤ ⟪U, y⟫_ℝ} := by
    refine convexHull_min ?_ ?_
    · rintro y ⟨i, rfl⟩; rw [Set.mem_ofPred_eq, real_inner_smul_right]
      rcases hσ i with h1 | hm1
      · rw [h1, one_mul]; exact (hsep i).1 h1
      · rw [hm1]; linarith [(hsep i).2 hm1]
    · intro y₁ hy₁ y₂ hy₂ a b ha hb hab
      simp only [Set.mem_ofPred_eq, inner_add_right, real_inner_smul_right] at hy₁ hy₂ ⊢
      calc m = (a + b) * m := by rw [hab, one_mul]
        _ = a * m + b * m := add_mul a b m
        _ ≤ a * ⟪U, y₁⟫_ℝ + b * ⟪U, y₂⟫_ℝ :=
          add_le_add (mul_le_mul_of_nonneg_left hy₁ ha) (mul_le_mul_of_nonneg_left hy₂ hb)
  calc m ≤ ⟪U, x⟫_ℝ := hsub hx
    _ ≤ ‖U‖ * ‖x‖ := real_inner_le_norm U x
    _ = ‖x‖ := by rw [hU, one_mul]

/-- **Lemma `lem:convexhullequivalentofmargin` (converse direction, `Introduction.tex:242`)**. -/
theorem exists_unit_inner_ge_of_convexHull_norm_ge {D n : ℕ} (hn : 1 ≤ n)
    (V : Fin n → EuclideanSpace ℝ (Fin D)) (σ : Fin n → ℝ) (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    {m : ℝ} (hm : 0 < m)
    (hconv : ∀ x ∈ convexHull ℝ (Set.range fun i ↦ σ i • V i), m ≤ ‖x‖) :
    ∃ U : EuclideanSpace ℝ (Fin D), ‖U‖ = 1 ∧
      ∀ i, (σ i = 1 → m ≤ ⟪U, V i⟫_ℝ) ∧ (σ i = -1 → ⟪U, V i⟫_ℝ ≤ -m) := by
  let S : Set (EuclideanSpace ℝ (Fin D)) := Set.range fun i ↦ σ i • V i
  let K : Set (EuclideanSpace ℝ (Fin D)) := convexHull ℝ S
  have hK_ne : K.Nonempty := ⟨σ ⟨0, by omega⟩ • V ⟨0, by omega⟩, subset_convexHull ℝ S ⟨_, rfl⟩⟩
  have hK_comp : IsCompact K := (Set.finite_range _).isCompact_convexHull (𝕜 := ℝ)
  have hK_conv : Convex ℝ K := convex_convexHull (𝕜 := ℝ) S
  rcases exists_norm_eq_iInf_of_complete_convex (F := EuclideanSpace ℝ (Fin D))
      hK_ne hK_comp.isComplete hK_conv 0 with ⟨v, hvK, hv_inf⟩
  have hv_norm_ge : m ≤ ‖v‖ := hconv v hvK
  have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv_norm_ge; linarith
  have hopt : ∀ w ∈ K, ⟪0 - v, w - v⟫_ℝ ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hK_conv hvK).1 hv_inf
  let U : EuclideanSpace ℝ (Fin D) := ‖v‖⁻¹ • v
  have hU_norm : ‖U‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
  refine ⟨U, hU_norm, fun i ↦ ?_⟩
  have hle0 := hopt (σ i • V i) (subset_convexHull ℝ S ⟨i, rfl⟩)
  have hinner_ge : ‖v‖ ^ 2 ≤ ⟪v, σ i • V i⟫_ℝ := by
    rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at hle0; linarith
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hm_signed : m ≤ σ i * ⟪U, V i⟫_ℝ := by
    have hU_ge : ‖v‖ ≤ ⟪U, σ i • V i⟫_ℝ := by
      rw [show U = ‖v‖⁻¹ • v from rfl, real_inner_smul_left]
      calc ‖v‖ = ‖v‖⁻¹ * ‖v‖ ^ 2 := by field_simp [hv_pos.ne']
        _ ≤ ‖v‖⁻¹ * ⟪v, σ i • V i⟫_ℝ :=
          mul_le_mul_of_nonneg_left hinner_ge (inv_nonneg.mpr hv_pos.le)
    calc m ≤ ‖v‖ := hv_norm_ge
      _ ≤ ⟪U, σ i • V i⟫_ℝ := hU_ge
      _ = σ i * ⟪U, V i⟫_ℝ := real_inner_smul_right U (V i) (σ i)
  rcases hσ i with h1 | hm1
  · rw [h1, one_mul] at hm_signed; exact ⟨fun _ ↦ hm_signed, fun _ ↦ by linarith⟩
  · rw [hm1] at hm_signed; exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩

/-- **Lemma `lem:convexhullequivalentofmargin` (`sInf` phrasing, `Introduction.tex:242`)**. -/
theorem exists_unit_inner_ge_of_sInf_convexHull_eq {D n : ℕ} (hn : 1 ≤ n)
    (V : Fin n → EuclideanSpace ℝ (Fin D)) (σ : Fin n → ℝ) (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    {m : ℝ} (hm : 0 < m)
    (hm_eq : m = sInf (norm '' convexHull ℝ (Set.range fun i ↦ σ i • V i))) :
    ∃ U : EuclideanSpace ℝ (Fin D), ‖U‖ = 1 ∧
      ∀ i, (σ i = 1 → m ≤ ⟪U, V i⟫_ℝ) ∧ (σ i = -1 → ⟪U, V i⟫_ℝ ≤ -m) :=
  exists_unit_inner_ge_of_convexHull_norm_ge hn V σ hσ hm fun x hx ↦
    hm_eq ▸ csInf_le ⟨0, by rintro _ ⟨y, _, rfl⟩; exact norm_nonneg y⟩ ⟨x, hx, rfl⟩

end ConvexHullEquivalence

end Papers.arxiv_2605_23556
