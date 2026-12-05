module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Bhardwaj, Vishnu Narayanan,
   "Optimal solution ranks in the Max-Cut semidefinite relaxation", arXiv:2610.34324,
   https://arxiv.org/abs/2610.34324. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2610_34324.Defs

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.LinearAlgebra.Matrix.Range

/-!
# The Optimal Face of the Max-Cut Semidefinite Relaxation

Formalization of Section 2 (`\label{sec:prelim}`, "The optimal face", lines 131–190) of
Bhardwaj and Narayanan (`arXiv:2610.34324`):

1. **Matrix subspace, range, and PSD trace orthogonality helpers**:
   `MaxCut.symMatrixSubmodule`, range-eigenspace equivalences
   (`MaxCut.range_toLin'_le_iff_col_mem`, `MaxCut.range_toLin'_le_iff_mulVec_mem`,
   `MaxCut.range_toLin'_le_eigenspace_iff`), PSD Frobenius trace orthogonality
   (`MaxCut.posSemidef_sum_mul_nonneg`, `MaxCut.posSemidef_sum_mul_eq_zero_iff`), and
   `MaxCut.WeightedGraph.ofSimpleGraph_congr_decidable`.
2. **Eigenvalue bound**:
   Bounds `∑ i, ∑ j, G.laplacian i j * X i j ≤ n * lam` and `G.sdpObj X ≤ n * lam / 4`
   for `(lam • 1 - G.laplacian).PosSemidef` and for the top Laplacian eigenvalue when `1 ≤ n`,
   with equality iff `LinearMap.range (Matrix.toLin' X) ≤ E`, plus `G.sdpVal` and `G.optFace`
   characterizations upon attainment.
3. **Parametrising the optimal face**:
   `MaxCut.paramOptSet` and the rank-preserving bijection `M ↦ U * M * Uᵀ` onto
   `{X ∈ Matrix.elliptope n | LinearMap.range (Matrix.toLin' X) ≤ E}`.
4. **Spanning criterion**:
   Equivalence between spanning `symMatrixSubmodule g` by row outer products `u_i u_iᵀ`,
   absence of nonzero symmetric perturbations orthogonal to all `u_i u_iᵀ`, and singleton
   `paramOptSet U = {M₀}` (when `M₀.PosDef`), yielding `G.IsUniqueOpt (U * M₀ * Uᵀ)` and
   `G.optRank = g`.
5. **Base cases `K₁` and `K₃`**:
   Connectivity, `sdpVal`, `optRank`, and unique optima (`1` and `MaxCut.cut3Opt`).

## Main declarations

* `MaxCut.symMatrixSubmodule`, `MaxCut.range_toLin'_le_iff_col_mem`,
  `MaxCut.range_toLin'_le_iff_mulVec_mem`, `MaxCut.range_toLin'_le_eigenspace_iff`,
  `MaxCut.posSemidef_sum_mul_nonneg`, `MaxCut.posSemidef_sum_mul_eq_zero_iff`,
  `MaxCut.WeightedGraph.ofSimpleGraph_congr_decidable`.
* `MaxCut.WeightedGraph.sum_laplacian_mul_le_of_posSemidef`,
  `MaxCut.WeightedGraph.sdpObj_eq_iff_range_le_of_posSemidef`,
  `MaxCut.WeightedGraph.sdpVal_eq_of_posSemidef_of_exists_range_le`,
  `MaxCut.WeightedGraph.optFace_eq_of_posSemidef_of_exists_range_le`,
  `MaxCut.WeightedGraph.topEig_bound`,
  `MaxCut.WeightedGraph.sdpVal_and_optFace_eq_topEig_of_exists_range_le`.
* `MaxCut.paramOptSet`, `MaxCut.bijOn_paramOptSet`,
  `MaxCut.rank_mul_mul_transpose_of_linearIndependent`.
* `MaxCut.symMatrixSubmodule_le_span_iff`, `MaxCut.paramOptSet_eq_singleton_of_span`,
  `MaxCut.paramOptSet_eq_singleton_iff_forall_eq_zero`, `MaxCut.optFace_eq_singleton_of_span`.
* `MaxCut.isUniqueOpt_completeGraph_one`, `MaxCut.cut3Opt`,
  `MaxCut.completeGraph_three_spec`.

## Source correspondence

Corresponds to `kneser.tex`, Section 2 (`\label{sec:prelim}`,
lines 131–190): `\label{lem:eig}`, and base cases
`K₁` and `K₃`. (The pendant-vertex lemma `\label{lem:pendant}` is formalized in
`Papers.arxiv-2610.34324.Pendant`.)

## Formalization Notes

None.
-/

@[expose] public section

namespace MaxCut

open Matrix

noncomputable section

/-! ### 1. Linear-algebra and graph-embedding helpers -/

/-- The real vector subspace of symmetric `g × g` matrices. -/
def symMatrixSubmodule (g : ℕ) : Submodule ℝ (Matrix (Fin g) (Fin g) ℝ) where
  carrier := {M | M.IsSymm}
  add_mem' hA hB := hA.add hB
  zero_mem' := Matrix.isSymm_zero
  smul_mem' c _ hA := hA.smul c

/-- Definitional characterization of `MaxCut.symMatrixSubmodule`. -/
theorem symMatrixSubmodule_def (g : ℕ) :
    (symMatrixSubmodule g : Set (Matrix (Fin g) (Fin g) ℝ)) = {M | M.IsSymm} :=
  rfl

@[simp, grind =]
theorem mem_symMatrixSubmodule_iff {g : ℕ} {M : Matrix (Fin g) (Fin g) ℝ} :
    M ∈ symMatrixSubmodule g ↔ M.IsSymm :=
  Iff.rfl

/-- The column space of `X` lies in `E` if and only if every column of `X` lies in `E`. -/
theorem range_toLin'_le_iff_col_mem {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (E : Submodule ℝ (Fin n → ℝ)) :
    LinearMap.range (Matrix.toLin' X) ≤ E ↔ ∀ i, X.col i ∈ E := by
  rw [Matrix.range_toLin', Submodule.span_le, Set.range_subset_iff]
  rfl

/-- The column space of `X` lies in `E` if and only if `X *ᵥ v ∈ E` for every vector `v`. -/
theorem range_toLin'_le_iff_mulVec_mem {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (E : Submodule ℝ (Fin n → ℝ)) :
    LinearMap.range (Matrix.toLin' X) ≤ E ↔ ∀ v, X *ᵥ v ∈ E :=
  ⟨fun h v ↦ h ⟨v, Matrix.toLin'_apply X v⟩,
    fun h _ ⟨v, hv⟩ ↦ hv ▸ (Matrix.toLin'_apply X v ▸ h v)⟩

@[grind =]
theorem mem_eigenspace_toLin'_iff {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ}
    {v : Fin n → ℝ} :
    v ∈ Module.End.eigenspace (Matrix.toLin' L) lam ↔ L *ᵥ v = lam • v := by
  simp

/-- The carrier of the `lam`-eigenspace of `Matrix.toLin' L` is `{v | L *ᵥ v = lam • v}`. -/
theorem coe_eigenspace_toLin' {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) :
    (Module.End.eigenspace (Matrix.toLin' L) lam : Set (Fin n → ℝ)) =
      {v | L *ᵥ v = lam • v} := by
  ext v; simp

/-- The column space of `X` lies in the `lam`-eigenspace of `L` iff `(lam • 1 - L) * X = 0`. -/
theorem range_toLin'_le_eigenspace_iff {n m : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) :
    LinearMap.range (Matrix.toLin' X) ≤ Module.End.eigenspace (Matrix.toLin' L) lam ↔
      (lam • (1 : Matrix (Fin n) (Fin n) ℝ) - L) * X = 0 := by
  rw [range_toLin'_le_iff_col_mem]
  have entry (a : Fin n) (j : Fin m) :
      ((lam • (1 : Matrix (Fin n) (Fin n) ℝ) - L) * X) a j =
        lam * X a j - (L *ᵥ X.col j) a := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib,
      Matrix.one_apply]
  constructor
  · intro h; ext a j
    have hj := congrFun ((mem_eigenspace_toLin'_iff).mp (h j)) a
    rw [entry]; simp only [Pi.smul_apply, smul_eq_mul, col_apply, Matrix.zero_apply] at hj ⊢
    linarith
  · intro h j; rw [mem_eigenspace_toLin'_iff]; ext a
    have ha := congrFun₂ h a j
    rw [entry, Matrix.zero_apply] at ha
    simp only [Pi.smul_apply, smul_eq_mul, col_apply]; linarith

/-- Equivalence between `LinearMap.range (Matrix.toLin' X) ≤ E` and `(lam • 1 - L) * X = 0`
whenever `E` has carrier `{v | L *ᵥ v = lam • v}`. -/
theorem range_toLin'_le_iff_sub_mul_eq_zero {n m : ℕ} {L : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ}
    {E : Submodule ℝ (Fin n → ℝ)} (hE : (E : Set (Fin n → ℝ)) = {v | L *ᵥ v = lam • v})
    (X : Matrix (Fin n) (Fin m) ℝ) :
    LinearMap.range (Matrix.toLin' X) ≤ E ↔
      (lam • (1 : Matrix (Fin n) (Fin n) ℝ) - L) * X = 0 := by
  have hE_eq : E = Module.End.eigenspace (Matrix.toLin' L) lam := by
    ext v; simpa [SetLike.mem_coe, mem_eigenspace_toLin'_iff] using Set.ext_iff.mp hE v
  rw [hE_eq, range_toLin'_le_eigenspace_iff]

/-- For symmetric `X`, the entrywise Frobenius sum `∑ i, ∑ j, A i j * X i j` equals
`(A * X).trace`. -/
theorem sum_mul_eq_trace_mul_of_isSymm {ι : Type*} [Fintype ι] {A X : Matrix ι ι ℝ}
    (hX : X.IsSymm) :
    ∑ i : ι, ∑ j : ι, A i j * X i j = (A * X).trace := by
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hX.apply i j]

private lemma posSemidef_spectral_trace_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A X : Matrix ι ι ℝ} (hA : A.PosSemidef) (hX : X.PosSemidef) :
    let U : Matrix ι ι ℝ := (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)
    let M : Matrix ι ι ℝ := Uᴴ * X * U
    M.PosSemidef ∧
      A * X = U * (diagonal hA.isHermitian.eigenvalues * M) * Uᴴ ∧
      (A * X).trace = ∑ i : ι, hA.isHermitian.eigenvalues i * M i i := by
  let U_unit := hA.isHermitian.eigenvectorUnitary
  let U : Matrix ι ι ℝ := (U_unit : Matrix ι ι ℝ)
  let d : ι → ℝ := hA.isHermitian.eigenvalues
  let M : Matrix ι ι ℝ := Uᴴ * X * U
  have hUU : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self U_unit
  have hUstarU : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self U_unit
  have hspec : A = U * diagonal d * Uᴴ := by
    simpa [U, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hA.isHermitian.spectral_theorem
  have hmul : A * X = U * (diagonal d * M) * Uᴴ := by
    calc
      A * X = (U * diagonal d * Uᴴ) * X := by rw [hspec]
      _ = U * diagonal d * (Uᴴ * X * 1) := by simp only [Matrix.mul_assoc, Matrix.mul_one]
      _ = U * diagonal d * (Uᴴ * X * (U * Uᴴ)) := by rw [hUU]
      _ = U * (diagonal d * M) * Uᴴ := by simp only [M, Matrix.mul_assoc]
  have htr : (A * X).trace = ∑ i : ι, d i * M i i := by
    rw [hmul, Matrix.trace_mul_cycle, hUstarU, Matrix.one_mul, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.diag_apply, Matrix.diagonal_mul]
  exact ⟨hX.conjTranspose_mul_mul_same U, hmul, htr⟩

/-- The Frobenius inner product `∑ i, ∑ j, A i j * X i j` of two positive semidefinite real
matrices is nonnegative. -/
theorem posSemidef_sum_mul_nonneg {ι : Type*} [Fintype ι] {A X : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hX : X.PosSemidef) :
    0 ≤ ∑ i : ι, ∑ j : ι, A i j * X i j := by
  classical
  obtain ⟨hM, _, htr⟩ := posSemidef_spectral_trace_mul hA hX
  rw [sum_mul_eq_trace_mul_of_isSymm (Matrix.isHermitian_iff_isSymm.mp hX.isHermitian), htr]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hA.eigenvalues_nonneg i) hM.diag_nonneg

/-- For positive semidefinite real matrices `A` and `X`, `∑ i, ∑ j, A i j * X i j = 0` holds
if and only if `A * X = 0`. -/
theorem posSemidef_sum_mul_eq_zero_iff {ι : Type*} [Fintype ι] {A X : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hX : X.PosSemidef) :
    ∑ i : ι, ∑ j : ι, A i j * X i j = 0 ↔ A * X = 0 := by
  classical
  rw [sum_mul_eq_trace_mul_of_isSymm (Matrix.isHermitian_iff_isSymm.mp hX.isHermitian)]
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [h0, Matrix.trace_zero]⟩
  obtain ⟨hM, hmul, htr⟩ := posSemidef_spectral_trace_mul hA hX
  rw [htr] at h0
  let U : Matrix ι ι ℝ := (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)
  let M : Matrix ι ι ℝ := Uᴴ * X * U
  have hterm : ∀ i : ι, hA.isHermitian.eigenvalues i * M i i = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (hA.eigenvalues_nonneg j) hM.diag_nonneg).mp h0 i (Finset.mem_univ i)
  have hdiagM : diagonal hA.isHermitian.eigenvalues * M = 0 := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.zero_apply]
    rcases mul_eq_zero.mp (hterm i) with hd | hMii
    · rw [hd, zero_mul]
    · have hcol : M *ᵥ Pi.single i (1 : ℝ) = 0 :=
        hM.dotProduct_mulVec_zero_iff.mp (by simpa [M] using hMii)
      have hMji : M j i = 0 := by simpa using congrFun hcol j
      have hMsymm : M.IsSymm := Matrix.isHermitian_iff_isSymm.mp hM.isHermitian
      have hMij : M i j = 0 := by
        rw [hMsymm.apply j i]
        exact hMji
      rw [hMij, mul_zero]
  rw [hmul, hdiagM, Matrix.mul_zero, Matrix.zero_mul]

namespace WeightedGraph

/-- `WeightedGraph.ofSimpleGraph G` does not depend on the choice of `DecidableRel G.Adj`. -/
theorem ofSimpleGraph_congr_decidable {V : Type*} (G : SimpleGraph V)
    (d₁ d₂ : DecidableRel G.Adj) :
    @WeightedGraph.ofSimpleGraph V G d₁ = @WeightedGraph.ofSimpleGraph V G d₂ := by
  ext u v
  by_cases h : G.Adj u v <;>
    rw [@WeightedGraph.ofSimpleGraph_adj _ G d₁ u v,
      @WeightedGraph.ofSimpleGraph_adj _ G d₂ u v] <;> simp [h]

end WeightedGraph

/-! ### 2. Eigenvalue bound (`lem:eig`) -/

private lemma posSemidef_spectral_comb {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {c t : ℝ} (hpos : ∀ i : Fin n, 0 ≤ c + t * hA.eigenvalues i) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ) + t • A).PosSemidef := by
  let U_unit := hA.eigenvectorUnitary
  let U : Matrix (Fin n) (Fin n) ℝ := (U_unit : Matrix (Fin n) (Fin n) ℝ)
  have hUU : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self U_unit
  have hspec : A = U * diagonal hA.eigenvalues * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hA.spectral_theorem
  have hdiff : c • (1 : Matrix (Fin n) (Fin n) ℝ) + t • A =
      U * diagonal (fun i ↦ c + t * hA.eigenvalues i) * Uᴴ := by
    calc
      c • (1 : Matrix (Fin n) (Fin n) ℝ) + t • A
          = c • (U * 1 * Uᴴ) + t • (U * diagonal hA.eigenvalues * Uᴴ) := by
            rw [Matrix.mul_one, hUU, ← hspec]
      _ = U * (c • (1 : Matrix (Fin n) (Fin n) ℝ) + t • diagonal hA.eigenvalues) * Uᴴ := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = U * diagonal (fun i ↦ c + t * hA.eigenvalues i) * Uᴴ := by
            congr 1; congr 1; ext i j
            by_cases hij : i = j <;> simp [hij]
  rw [hdiff]
  exact (Matrix.posSemidef_diagonal_iff.mpr hpos).mul_mul_conjTranspose_same U

/-- For a real Hermitian `n × n` matrix `A` with `1 ≤ n`, `λ_max • 1 - A` is positive
semidefinite, where `λ_max = hA.eigenvalues₀ ⟨0, _⟩` is the top eigenvalue. -/
theorem posSemidef_topEig_smul_one_sub {n : ℕ} (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) :
    (hA.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hn⟩ •
      (1 : Matrix (Fin n) (Fin n) ℝ) - A).PosSemidef := by
  have heq : hA.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hn⟩ •
        (1 : Matrix (Fin n) (Fin n) ℝ) - A =
      hA.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hn⟩ •
        (1 : Matrix (Fin n) (Fin n) ℝ) + (-1 : ℝ) • A := by
    simp [sub_eq_add_neg]
  rw [heq]
  refine posSemidef_spectral_comb hA fun i ↦ ?_
  have h0le : (⟨0, by rw [Fintype.card_fin]; exact hn⟩ : Fin (Fintype.card (Fin n))) ≤
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm i :=
    Fin.le_def.mpr (Nat.zero_le _)
  have hle : hA.eigenvalues i ≤ hA.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hn⟩ := by
    simpa [Matrix.IsHermitian.eigenvalues] using hA.eigenvalues₀_antitone h0le
  linarith

/-- For a real Hermitian `n × n` matrix `A` with `1 ≤ n`, the eigenspace of the top eigenvalue
`hA.eigenvalues₀ ⟨0, _⟩` is nontrivial. -/
theorem eigenspace_topEig_ne_bot {n : ℕ} (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) :
    Module.End.eigenspace (Matrix.toLin' A)
      (hA.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hn⟩) ≠ ⊥ := by
  let i₀ : Fin n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
    ⟨0, by rw [Fintype.card_fin]; exact hn⟩
  let v : Fin n → ℝ := ⇑(hA.eigenvectorBasis i₀)
  have hv_mem : v ∈ Module.End.eigenspace (Matrix.toLin' A)
      (hA.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hn⟩) := by
    rw [mem_eigenspace_toLin'_iff]
    have heig : hA.eigenvalues i₀ = hA.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hn⟩ := by
      simp [Matrix.IsHermitian.eigenvalues, i₀]
    simpa [v, heig] using hA.mulVec_eigenvectorBasis i₀
  have hv_ne : v ≠ 0 := fun hv0 ↦
    hA.eigenvectorBasis.orthonormal.ne_zero i₀ (by ext j; exact congrFun hv0 j)
  exact fun hbot ↦ hv_ne (by simpa [hbot] using hv_mem)

namespace WeightedGraph

private lemma sum_smul_one_sub_laplacian_mul {n : ℕ} (G : WeightedGraph (Fin n)) (lam : ℝ)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsStandardized) :
    ∑ i : Fin n, ∑ j : Fin n,
        (lam • (1 : Matrix (Fin n) (Fin n) ℝ) - G.laplacian) i j * X i j =
      (n : ℝ) * lam - ∑ i : Fin n, ∑ j : Fin n, G.laplacian i j * X i j := by
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  congr 1
  have hdiag : ∑ i : Fin n, lam * X i i = ∑ _i : Fin n, lam :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hX.diag_apply i, mul_one]
  rw [hdiag, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- **Eigenvalue bound (`\label{lem:eig}`, general eigenspace inequality)**: if
`(lam • 1 - G.laplacian).PosSemidef`, then every `X ∈ Matrix.elliptope n` satisfies
`∑ i, ∑ j, G.laplacian i j * X i j ≤ n * lam`. -/
theorem sum_laplacian_mul_le_of_posSemidef {n : ℕ} (G : WeightedGraph (Fin n)) {lam : ℝ}
    (hpsd : (lam • (1 : Matrix (Fin n) (Fin n) ℝ) - G.laplacian).PosSemidef)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X ∈ Matrix.elliptope n) :
    ∑ i : Fin n, ∑ j : Fin n, G.laplacian i j * X i j ≤ (n : ℝ) * lam := by
  have hnn := posSemidef_sum_mul_nonneg hpsd (Matrix.posSemidef_of_mem_elliptope hX)
  rw [sum_smul_one_sub_laplacian_mul G lam (Matrix.isStandardized_of_mem_elliptope hX)] at hnn
  linarith

/-- **Eigenvalue bound (`\label{lem:eig}`, SDP objective inequality)**: if
`(lam • 1 - G.laplacian).PosSemidef`, then `G.sdpObj X ≤ n * lam / 4` for all
`X ∈ Matrix.elliptope n`. -/
theorem sdpObj_le_of_posSemidef {n : ℕ} (G : WeightedGraph (Fin n)) {lam : ℝ}
    (hpsd : (lam • (1 : Matrix (Fin n) (Fin n) ℝ) - G.laplacian).PosSemidef)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X ∈ Matrix.elliptope n) :
    G.sdpObj X ≤ (n : ℝ) * lam / 4 := by
  rw [G.sdpObj_def]; linarith [G.sum_laplacian_mul_le_of_posSemidef hpsd hX]

/-- **Eigenvalue bound (`\label{lem:eig}`, equality characterization)**: if
`(lam • 1 - G.laplacian).PosSemidef` and `X ∈ Matrix.elliptope n`, then
`∑ i, ∑ j, G.laplacian i j * X i j = n * lam` iff `range X` lies in the `lam`-eigenspace. -/
theorem sum_laplacian_mul_eq_iff_range_le_of_posSemidef {n : ℕ} (G : WeightedGraph (Fin n))
    {lam : ℝ} (hpsd : (lam • (1 : Matrix (Fin n) (Fin n) ℝ) - G.laplacian).PosSemidef)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X ∈ Matrix.elliptope n) :
    ∑ i : Fin n, ∑ j : Fin n, G.laplacian i j * X i j = (n : ℝ) * lam ↔
      LinearMap.range (Matrix.toLin' X) ≤
        Module.End.eigenspace (Matrix.toLin' G.laplacian) lam := by
  have heq : ∑ i : Fin n, ∑ j : Fin n, G.laplacian i j * X i j = (n : ℝ) * lam ↔
      ∑ i : Fin n, ∑ j : Fin n,
        (lam • (1 : Matrix (Fin n) (Fin n) ℝ) - G.laplacian) i j * X i j = 0 := by
    rw [sum_smul_one_sub_laplacian_mul G lam (Matrix.isStandardized_of_mem_elliptope hX)]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [heq, posSemidef_sum_mul_eq_zero_iff hpsd (Matrix.posSemidef_of_mem_elliptope hX),
    ← range_toLin'_le_eigenspace_iff]

/-- **Eigenvalue bound (`\label{lem:eig}`, SDP objective equality)**: for `X ∈ Matrix.elliptope n`,
`G.sdpObj X = n * lam / 4` iff `range X` lies in the `lam`-eigenspace of `G.laplacian`. -/
theorem sdpObj_eq_iff_range_le_of_posSemidef {n : ℕ} (G : WeightedGraph (Fin n)) {lam : ℝ}
    (hpsd : (lam • (1 : Matrix (Fin n) (Fin n) ℝ) - G.laplacian).PosSemidef)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X ∈ Matrix.elliptope n) :
    G.sdpObj X = (n : ℝ) * lam / 4 ↔
      LinearMap.range (Matrix.toLin' X) ≤
        Module.End.eigenspace (Matrix.toLin' G.laplacian) lam := by
  rw [G.sdpObj_def, ← G.sum_laplacian_mul_eq_iff_range_le_of_posSemidef hpsd hX]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **Eigenvalue bound (`\label{lem:eig}`, optimal value)**: if `(lam • 1 - G.laplacian).PosSemidef`
and some `X ∈ Matrix.elliptope n` has range inside the `lam`-eigenspace of `G.laplacian`, then
`G.sdpVal = n * lam / 4`. -/
theorem sdpVal_eq_of_posSemidef_of_exists_range_le {n : ℕ} (G : WeightedGraph (Fin n)) {lam : ℝ}
    (hpsd : (lam • (1 : Matrix (Fin n) (Fin n) ℝ) - G.laplacian).PosSemidef)
    (hex : ∃ X ∈ Matrix.elliptope n, LinearMap.range (Matrix.toLin' X) ≤
      Module.End.eigenspace (Matrix.toLin' G.laplacian) lam) :
    G.sdpVal = (n : ℝ) * lam / 4 := by
  obtain ⟨X₀, hX₀, hrange⟩ := hex
  exact G.sdpVal_eq_of_forall_le (fun _ hX ↦ G.sdpObj_le_of_posSemidef hpsd hX) hX₀
    ((G.sdpObj_eq_iff_range_le_of_posSemidef hpsd hX₀).mpr hrange)

/-- **Eigenvalue bound (`\label{lem:eig}`, optimal face)**: if `(lam • 1 - G.laplacian).PosSemidef`
and some `X ∈ Matrix.elliptope n` has range inside the `lam`-eigenspace of `G.laplacian`, then
`G.optFace = {X ∈ Matrix.elliptope n | LinearMap.range (Matrix.toLin' X) ≤ eigenspace L lam}`. -/
theorem optFace_eq_of_posSemidef_of_exists_range_le {n : ℕ} (G : WeightedGraph (Fin n)) {lam : ℝ}
    (hpsd : (lam • (1 : Matrix (Fin n) (Fin n) ℝ) - G.laplacian).PosSemidef)
    (hex : ∃ X ∈ Matrix.elliptope n, LinearMap.range (Matrix.toLin' X) ≤
      Module.End.eigenspace (Matrix.toLin' G.laplacian) lam) :
    G.optFace = {X ∈ Matrix.elliptope n | LinearMap.range (Matrix.toLin' X) ≤
      Module.End.eigenspace (Matrix.toLin' G.laplacian) lam} := by
  rw [G.optFace_eq_of_sdpVal_eq (G.sdpVal_eq_of_posSemidef_of_exists_range_le hpsd hex)]
  ext X; exact and_congr_right fun hX ↦ G.sdpObj_eq_iff_range_le_of_posSemidef hpsd hX

/-- For `1 ≤ n`, `λ_max • 1 - G.laplacian` is positive semidefinite, where
`λ_max = G.laplacian_isHermitian.eigenvalues₀ ⟨0, _⟩`. -/
theorem posSemidef_topEig_smul_one_sub_laplacian {n : ℕ} (hn : 1 ≤ n)
    (G : WeightedGraph (Fin n)) :
    (G.laplacian_isHermitian.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hn⟩ •
      (1 : Matrix (Fin n) (Fin n) ℝ) - G.laplacian).PosSemidef :=
  posSemidef_topEig_smul_one_sub hn G.laplacian_isHermitian

/-- For `1 ≤ n`, the top eigenspace of `G.laplacian` is nontrivial. -/
theorem eigenspace_laplacian_topEig_ne_bot {n : ℕ} (hn : 1 ≤ n)
    (G : WeightedGraph (Fin n)) :
    Module.End.eigenspace (Matrix.toLin' G.laplacian)
      (G.laplacian_isHermitian.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hn⟩) ≠ ⊥ :=
  eigenspace_topEig_ne_bot hn G.laplacian_isHermitian

/-- **Eigenvalue bound (`\label{lem:eig}`, top eigenvalue)**: for `1 ≤ n` and every
`X ∈ Matrix.elliptope n`, `∑ i, ∑ j, G.laplacian i j * X i j ≤ n * λ_max` and
`G.sdpObj X ≤ n * λ_max / 4`, with equality iff `range X` lies in the top eigenspace. -/
theorem topEig_bound {n : ℕ} (hn : 1 ≤ n) (G : WeightedGraph (Fin n))
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X ∈ Matrix.elliptope n) :
    let lam := G.laplacian_isHermitian.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hn⟩
    let E := Module.End.eigenspace (Matrix.toLin' G.laplacian) lam
    (∑ i : Fin n, ∑ j : Fin n, G.laplacian i j * X i j ≤ (n : ℝ) * lam) ∧
      (G.sdpObj X ≤ (n : ℝ) * lam / 4) ∧
      (∑ i : Fin n, ∑ j : Fin n, G.laplacian i j * X i j = (n : ℝ) * lam ↔
        LinearMap.range (Matrix.toLin' X) ≤ E) ∧
      (G.sdpObj X = (n : ℝ) * lam / 4 ↔ LinearMap.range (Matrix.toLin' X) ≤ E) := by
  have hpsd := G.posSemidef_topEig_smul_one_sub_laplacian hn
  exact ⟨G.sum_laplacian_mul_le_of_posSemidef hpsd hX, G.sdpObj_le_of_posSemidef hpsd hX,
    G.sum_laplacian_mul_eq_iff_range_le_of_posSemidef hpsd hX,
    G.sdpObj_eq_iff_range_le_of_posSemidef hpsd hX⟩

/-- **Eigenvalue bound (`\label{lem:eig}`, top eigenvalue attainment)**: if `1 ≤ n` and some
`X ∈ Matrix.elliptope n` has range inside the top Laplacian eigenspace `E`, then
`G.sdpVal = n * λ_max / 4` and `G.optFace = {X ∈ Matrix.elliptope n | range X ≤ E}`. -/
theorem sdpVal_and_optFace_eq_topEig_of_exists_range_le {n : ℕ} (hn : 1 ≤ n)
    (G : WeightedGraph (Fin n))
    (hex : ∃ X ∈ Matrix.elliptope n, LinearMap.range (Matrix.toLin' X) ≤
      Module.End.eigenspace (Matrix.toLin' G.laplacian)
        (G.laplacian_isHermitian.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hn⟩)) :
    let lam := G.laplacian_isHermitian.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hn⟩
    let E := Module.End.eigenspace (Matrix.toLin' G.laplacian) lam
    G.sdpVal = (n : ℝ) * lam / 4 ∧
      G.optFace = {X ∈ Matrix.elliptope n | LinearMap.range (Matrix.toLin' X) ≤ E} := by
  have hpsd := G.posSemidef_topEig_smul_one_sub_laplacian hn
  exact ⟨G.sdpVal_eq_of_posSemidef_of_exists_range_le hpsd hex,
    G.optFace_eq_of_posSemidef_of_exists_range_le hpsd hex⟩

end WeightedGraph

/-! ### 3. Parametrising the face (`lem:param`) -/

/-- The quadratic form `(U * M * Uᵀ) i i` equals `(fun k ↦ U i k) ⬝ᵥ (M *ᵥ fun k ↦ U i k)`. -/
theorem mul_mul_transpose_diag_eq_dotProduct {n g : ℕ} (U : Matrix (Fin n) (Fin g) ℝ)
    (M : Matrix (Fin g) (Fin g) ℝ) (i : Fin n) :
    (U * M * Uᵀ) i i = (fun k ↦ U i k) ⬝ᵥ (M *ᵥ fun k ↦ U i k) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

/-- The set `ℳ` of symmetric positive semidefinite `g × g` matrices `M` satisfying
`u_i ⬝ᵥ (M *ᵥ u_i) = 1` for every row `u_i` of `U`. -/
def paramOptSet {n g : ℕ} (U : Matrix (Fin n) (Fin g) ℝ) : Set (Matrix (Fin g) (Fin g) ℝ) :=
  {M : Matrix (Fin g) (Fin g) ℝ |
    M.IsSymm ∧ M.PosSemidef ∧ ∀ i : Fin n, (fun k ↦ U i k) ⬝ᵥ (M *ᵥ fun k ↦ U i k) = 1}

/-- Definitional equation for `MaxCut.paramOptSet`. -/
theorem paramOptSet_def {n g : ℕ} (U : Matrix (Fin n) (Fin g) ℝ) :
    paramOptSet U = {M : Matrix (Fin g) (Fin g) ℝ |
      M.IsSymm ∧ M.PosSemidef ∧ ∀ i : Fin n, (fun k ↦ U i k) ⬝ᵥ (M *ᵥ fun k ↦ U i k) = 1} :=
  rfl

@[simp, grind =]
theorem mem_paramOptSet_iff {n g : ℕ} (U : Matrix (Fin n) (Fin g) ℝ)
    {M : Matrix (Fin g) (Fin g) ℝ} :
    M ∈ paramOptSet U ↔
      M.IsSymm ∧ M.PosSemidef ∧ ∀ i : Fin n, (fun k ↦ U i k) ⬝ᵥ (M *ᵥ fun k ↦ U i k) = 1 :=
  Iff.rfl

/-- Characterization of `MaxCut.paramOptSet U` via diagonal entries of `U * M * Uᵀ`. -/
theorem mem_paramOptSet_iff_mul_transpose_diag {n g : ℕ} (U : Matrix (Fin n) (Fin g) ℝ)
    {M : Matrix (Fin g) (Fin g) ℝ} :
    M ∈ paramOptSet U ↔ M.IsSymm ∧ M.PosSemidef ∧ ∀ i : Fin n, (U * M * Uᵀ) i i = 1 := by
  simp_rw [mem_paramOptSet_iff, mul_mul_transpose_diag_eq_dotProduct]

private lemma exists_left_inv_of_linearIndependent_col {n g : ℕ}
    {U : Matrix (Fin n) (Fin g) ℝ} (hli : LinearIndependent ℝ (fun j ↦ U.col j)) :
    ∃ L : Matrix (Fin g) (Fin n) ℝ, L * U = 1 := by
  have hinj : Function.Injective U.mulVec := Matrix.mulVec_injective_iff.mpr hli
  have hker : LinearMap.ker (Matrix.toLin' U) = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  obtain ⟨l, hl⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.toLin' U) hker
  refine ⟨LinearMap.toMatrix' l, ?_⟩
  rw [← LinearMap.toMatrix'_toLin' U, ← LinearMap.toMatrix'_comp, hl, LinearMap.toMatrix'_id]

/-- If the columns of `U` are linearly independent, then `M ↦ U * M * Uᵀ` is injective. -/
theorem mul_mul_transpose_injective_of_linearIndependent {n g : ℕ}
    {U : Matrix (Fin n) (Fin g) ℝ} (hli : LinearIndependent ℝ (fun j ↦ U.col j)) :
    Function.Injective (fun M : Matrix (Fin g) (Fin g) ℝ ↦ U * M * Uᵀ) := by
  obtain ⟨L, hL⟩ := exists_left_inv_of_linearIndependent_col hli
  have hL' : Uᵀ * Lᵀ = 1 := by simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hL
  intro M₁ M₂ h
  dsimp only at h
  calc
    M₁ = (L * U) * M₁ * (Uᵀ * Lᵀ) := by rw [hL, hL', Matrix.one_mul, Matrix.mul_one]
    _ = L * (U * M₁ * Uᵀ) * Lᵀ := by simp only [Matrix.mul_assoc]
    _ = L * (U * M₂ * Uᵀ) * Lᵀ := by rw [h]
    _ = (L * U) * M₂ * (Uᵀ * Lᵀ) := by simp only [Matrix.mul_assoc]
    _ = M₂ := by rw [hL, hL', Matrix.one_mul, Matrix.mul_one]

/-- If the columns of `U` are linearly independent, then `M ↦ U * M * Uᵀ` preserves matrix
rank. -/
theorem rank_mul_mul_transpose_of_linearIndependent {n g : ℕ}
    {U : Matrix (Fin n) (Fin g) ℝ} (hli : LinearIndependent ℝ (fun j ↦ U.col j))
    (M : Matrix (Fin g) (Fin g) ℝ) :
    (U * M * Uᵀ).rank = M.rank := by
  obtain ⟨L, hL⟩ := exists_left_inv_of_linearIndependent_col hli
  have hL' : Uᵀ * Lᵀ = 1 := by simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hL
  have hle₁ : (U * M * Uᵀ).rank ≤ M.rank :=
    (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hM : M = L * (U * M * Uᵀ) * Lᵀ := by
    calc
      M = (L * U) * M * (Uᵀ * Lᵀ) := by rw [hL, hL', Matrix.one_mul, Matrix.mul_one]
      _ = L * (U * M * Uᵀ) * Lᵀ := by simp only [Matrix.mul_assoc]
  have hle₂ : M.rank ≤ (U * M * Uᵀ).rank := by
    conv_lhs => rw [hM]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  exact le_antisymm hle₁ hle₂

/-- **Parametrising the face**: if the columns of `U` form a basis of `E`,
then `M ↦ U * M * Uᵀ` is a bijection from `MaxCut.paramOptSet U` onto
`{X ∈ Matrix.elliptope n | LinearMap.range (Matrix.toLin' X) ≤ E}`. -/
theorem bijOn_paramOptSet {n g : ℕ} (E : Submodule ℝ (Fin n → ℝ))
    (U : Matrix (Fin n) (Fin g) ℝ) (hli : LinearIndependent ℝ (fun j ↦ U.col j))
    (hspan : Submodule.span ℝ (Set.range fun j ↦ U.col j) = E) :
    Set.BijOn (fun M ↦ U * M * Uᵀ) (paramOptSet U)
      {X ∈ Matrix.elliptope n | LinearMap.range (Matrix.toLin' X) ≤ E} := by
  refine ⟨?_, fun _ _ _ _ h ↦ mul_mul_transpose_injective_of_linearIndependent hli h, ?_⟩
  · intro M hM
    rw [mem_paramOptSet_iff_mul_transpose_diag] at hM
    refine ⟨⟨by simpa using hM.2.1.mul_mul_conjTranspose_same U, fun i ↦ hM.2.2 i⟩, ?_⟩
    rw [range_toLin'_le_iff_mulVec_mem]
    intro v
    dsimp only
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← hspan, ← Matrix.range_toLin']
    exact ⟨(M * Uᵀ) *ᵥ v, Matrix.toLin'_apply U ((M * Uᵀ) *ᵥ v)⟩
  · intro X ⟨hX_ell, hX_range⟩
    have hX_col : ∀ j : Fin n, X.col j ∈ LinearMap.range U.mulVecLin := fun j ↦ by
      have hj := (range_toLin'_le_iff_col_mem X E).mp hX_range j
      rwa [← hspan, ← Matrix.range_mulVecLin] at hj
    obtain ⟨G, hG⟩ := Matrix.exists_mul_eq_of_range_le hX_col
    obtain ⟨L, hL⟩ := exists_left_inv_of_linearIndependent_col hli
    have hULX : U * (L * X) = X := by
      calc U * (L * X) = U * (L * (U * G)) := by rw [hG]
        _ = U * ((L * U) * G) := by simp only [Matrix.mul_assoc]
        _ = X := by rw [hL, Matrix.one_mul, hG]
    have hXsymm : X.IsSymm := Matrix.isSymm_of_mem_elliptope hX_ell
    have hXLTUT : X * Lᵀ * Uᵀ = X := by
      calc X * Lᵀ * Uᵀ = (U * (L * X))ᵀ := by
            rw [Matrix.transpose_mul, Matrix.transpose_mul, hXsymm.eq, Matrix.mul_assoc]
        _ = X := by rw [hULX, hXsymm.eq]
    have hUMUT : U * (L * X * Lᵀ) * Uᵀ = X := by
      calc U * (L * X * Lᵀ) * Uᵀ = (U * (L * X)) * Lᵀ * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = X := by rw [hULX, hXLTUT]
    refine ⟨L * X * Lᵀ, (mem_paramOptSet_iff_mul_transpose_diag U).mpr ⟨?_, ?_, ?_⟩, hUMUT⟩
    · simp only [Matrix.IsSymm, Matrix.transpose_mul, hXsymm.eq, Matrix.transpose_transpose,
        Matrix.mul_assoc]
    · simpa using (Matrix.posSemidef_of_mem_elliptope hX_ell).mul_mul_conjTranspose_same L
    · intro i; rw [hUMUT]; exact Matrix.diag_eq_one_of_mem_elliptope hX_ell i

/-! ### 4. Spanning forces a single point (`lem:span`) -/

/-- The rank-one outer product `u_i u_iᵀ` of the `i`-th row of `U` lies in
`MaxCut.symMatrixSubmodule g`. -/
theorem span_rowOuter_le_symMatrixSubmodule {n g : ℕ} (U : Matrix (Fin n) (Fin g) ℝ) :
    Submodule.span ℝ (Set.range fun i : Fin n ↦ Matrix.of fun a b ↦ U i a * U i b) ≤
      symMatrixSubmodule g := by
  rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; ext a b; simp [mul_comm]

private lemma sum_rowOuter_mul_eq_dotProduct {n g : ℕ} (U : Matrix (Fin n) (Fin g) ℝ)
    (M : Matrix (Fin g) (Fin g) ℝ) (i : Fin n) :
    ∑ a : Fin g, ∑ b : Fin g, (U i a * U i b) * M a b =
      (fun k ↦ U i k) ⬝ᵥ (M *ᵥ fun k ↦ U i k) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- Equivalence between `symMatrixSubmodule g ≤ span {u_i u_iᵀ}` and the vanishing of any
symmetric perturbation `M` satisfying `u_i ⬝ᵥ (M *ᵥ u_i) = 0` for all `i`. -/
theorem symMatrixSubmodule_le_span_iff {n g : ℕ} (U : Matrix (Fin n) (Fin g) ℝ) :
    symMatrixSubmodule g ≤
        Submodule.span ℝ (Set.range fun i : Fin n ↦ Matrix.of fun a b ↦ U i a * U i b) ↔
      ∀ M : Matrix (Fin g) (Fin g) ℝ,
        M.IsSymm → (∀ i : Fin n, (fun k ↦ U i k) ⬝ᵥ (M *ᵥ fun k ↦ U i k) = 0) → M = 0 := by
  let R : Fin n → Matrix (Fin g) (Fin g) ℝ := fun i ↦ Matrix.of fun a b ↦ U i a * U i b
  let W : Submodule ℝ (Matrix (Fin g) (Fin g) ℝ) := Submodule.span ℝ (Set.range R)
  constructor
  · intro hspan M hMsymm hquad
    let φ : Matrix (Fin g) (Fin g) ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun A ↦ ∑ a : Fin g, ∑ b : Fin g, A a b * M a b
        map_add' := fun A B ↦ by simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun c A ↦ by
          simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc,
            ← Finset.mul_sum] }
    have hWker : W ≤ LinearMap.ker φ := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
      simpa [φ, R] using (sum_rowOuter_mul_eq_dotProduct U M i).trans (hquad i)
    have hsq : ∑ a : Fin g, ∑ b : Fin g, (M a b) ^ 2 = 0 := by
      simpa [φ, sq] using LinearMap.mem_ker.mp (hWker (hspan hMsymm))
    have hrow : ∀ a ∈ (Finset.univ : Finset (Fin g)), ∑ b : Fin g, (M a b) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
        Finset.sum_nonneg fun b _ ↦ sq_nonneg (M a b)).mp hsq
    ext a b
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
      sq_nonneg (M a b)).mp (hrow a (Finset.mem_univ a)) b (Finset.mem_univ b))
  · intro hpert
    by_contra hnot
    let e : Matrix (Fin g) (Fin g) ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin g × Fin g) :=
      { toFun := fun A ↦ WithLp.toLp 2 (fun p : Fin g × Fin g ↦ A p.1 p.2)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun x ↦ Matrix.of fun a b ↦ x.ofLp (a, b)
        left_inv := fun A ↦ by ext a b; rfl
        right_inv := fun _ ↦ rfl }
    have hnot_sub : ∃ x ∈ (symMatrixSubmodule g).map e.toLinearMap, x ∉ W.map e.toLinearMap := by
      by_contra hall
      push Not at hall
      refine hnot fun M hM ↦ ?_
      obtain ⟨N, hNW, hNe⟩ := hall (e M) ⟨M, hM, rfl⟩
      exact e.injective hNe ▸ hNW
    obtain ⟨x, hxS, hxW⟩ := hnot_sub
    let W' : Submodule ℝ (EuclideanSpace ℝ (Fin g × Fin g)) := W.map e.toLinearMap
    let y : EuclideanSpace ℝ (Fin g × Fin g) := x - W'.starProjection x
    have hyS : y ∈ (symMatrixSubmodule g).map e.toLinearMap :=
      Submodule.sub_mem _ hxS (Submodule.map_mono (span_rowOuter_le_symMatrixSubmodule U)
        (W'.starProjection_apply_mem x))
    have hy_ne : y ≠ 0 := fun hy0 ↦
      hxW (sub_eq_zero.mp hy0 ▸ W'.starProjection_apply_mem x)
    obtain ⟨D, hD_symm, hDe⟩ := hyS
    have hD_ne : D ≠ 0 := fun hD0 ↦ hy_ne (by rw [← hDe, hD0, map_zero])
    have hD_quad : ∀ i : Fin n, (fun k ↦ U i k) ⬝ᵥ (D *ᵥ fun k ↦ U i k) = 0 := fun i ↦ by
      have hRi : e (R i) ∈ W' := ⟨R i, Submodule.subset_span ⟨i, rfl⟩, rfl⟩
      have horth := W'.starProjection_inner_eq_zero x (e (R i)) hRi
      have hinner : inner ℝ y (e (R i)) = ∑ a : Fin g, ∑ b : Fin g, R i a b * D a b := by
        rw [← hDe, EuclideanSpace.inner_eq_star_dotProduct]
        simp only [star_trivial, dotProduct, Fintype.sum_prod_type]
        rfl
      rw [hinner] at horth
      simpa [R, sum_rowOuter_mul_eq_dotProduct] using horth
    exact hD_ne (hpert D hD_symm hD_quad)

private lemma posSemidef_add_smul_of_posDef {g : ℕ} {M₀ D : Matrix (Fin g) (Fin g) ℝ}
    (hM₀ : M₀.PosDef) (hD : D.IsSymm) :
    ∃ t : ℝ, 0 < t ∧ (M₀ + t • D).PosSemidef := by
  by_cases hg : g = 0
  · subst hg
    refine ⟨1, one_pos, Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨Matrix.isHermitian_iff_isSymm.mpr
        ((Matrix.isHermitian_iff_isSymm.mp hM₀.isHermitian).add (hD.smul 1)), fun x ↦ ?_⟩⟩
    have hx : x = 0 := Subsingleton.elim _ _
    simp [hx]
  · have hg1 : 1 ≤ g := Nat.pos_of_ne_zero hg
    have hne : (Finset.univ : Finset (Fin g)).Nonempty := ⟨⟨0, hg1⟩, Finset.mem_univ _⟩
    obtain ⟨s₀, _, hs₀⟩ := Finset.exists_min_image Finset.univ hM₀.isHermitian.eigenvalues hne
    let c : ℝ := hM₀.isHermitian.eigenvalues s₀
    have hc : 0 < c := hM₀.eigenvalues_pos s₀
    let K : ℝ := ∑ a : Fin g, ∑ b : Fin g, |D a b|
    have hK : 0 ≤ K := Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ abs_nonneg _
    let t : ℝ := c / (K + 1)
    have ht : 0 < t := div_pos hc (by linarith)
    refine ⟨t, ht, Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr
        ((Matrix.isHermitian_iff_isSymm.mp hM₀.isHermitian).add (hD.smul t))) fun x ↦ ?_⟩
    have hM₀_lb : c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M₀ *ᵥ x) := by
      have hsub_eq : M₀ - c • (1 : Matrix (Fin g) (Fin g) ℝ) =
          (-c) • (1 : Matrix (Fin g) (Fin g) ℝ) + (1 : ℝ) • M₀ := by
        simp [sub_eq_add_neg, add_comm]
      have hsub : (M₀ - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef := by
        rw [hsub_eq]
        exact posSemidef_spectral_comb hM₀.isHermitian fun s ↦ by
          simpa using sub_nonneg.mpr (hs₀ s (Finset.mem_univ s))
      have hnn := hsub.dotProduct_mulVec_nonneg x
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul] at hnn
      linarith
    have hD_ub : |x ⬝ᵥ (D *ᵥ x)| ≤ K * (x ⬝ᵥ x) := by
      have hexp : x ⬝ᵥ (D *ᵥ x) = ∑ a : Fin g, ∑ b : Fin g, D a b * (x a * x b) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      rw [hexp]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ a b : Fin g, |D a b * (x a * x b)| ≤ |D a b| * (x ⬝ᵥ x) := fun a b ↦ by
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hsqa : (x a) ^ 2 ≤ x ⬝ᵥ x := by
          simpa [dotProduct, sq] using Finset.single_le_sum (f := fun i : Fin g ↦ x i * x i)
            (fun i _ ↦ mul_self_nonneg (x i)) (Finset.mem_univ a)
        have hsqb : (x b) ^ 2 ≤ x ⬝ᵥ x := by
          simpa [dotProduct, sq] using Finset.single_le_sum (f := fun i : Fin g ↦ x i * x i)
            (fun i _ ↦ mul_self_nonneg (x i)) (Finset.mem_univ b)
        have h2ab : 2 * |x a * x b| ≤ (x a) ^ 2 + (x b) ^ 2 := by
          have h0 : 0 ≤ (|x a| - |x b|) ^ 2 := sq_nonneg _
          rw [abs_mul]; linarith [sq_abs (x a), sq_abs (x b)]
        linarith
      calc ∑ a : Fin g, |∑ b : Fin g, D a b * (x a * x b)|
          ≤ ∑ a : Fin g, ∑ b : Fin g, |D a b * (x a * x b)| :=
            Finset.sum_le_sum fun a _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a : Fin g, ∑ b : Fin g, |D a b| * (x ⬝ᵥ x) :=
            Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hterm a b
        _ = K * (x ⬝ᵥ x) := by simp only [K, Finset.sum_mul]
    have htK : t * K ≤ c := by
      have hpos : 0 < K + 1 := by linarith
      calc t * K = c * (K / (K + 1)) := by simp only [t]; ring
        _ ≤ c * 1 := mul_le_mul_of_nonneg_left ((div_le_one hpos).mpr (by linarith)) hc.le
        _ = c := mul_one c
    have hD_lb : -(K * (x ⬝ᵥ x)) ≤ x ⬝ᵥ (D *ᵥ x) := (abs_le.mp hD_ub).1
    have hdot_nn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
    simp only [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
    nlinarith

/-- **Spanning forces a single point (`\label{lem:span}`, parameter space)**: if the rank-one
matrices `u_i u_iᵀ` span `symMatrixSubmodule g` and `M₀ ∈ paramOptSet U`, then
`paramOptSet U = {M₀}`. -/
theorem paramOptSet_eq_singleton_of_span {n g : ℕ} (U : Matrix (Fin n) (Fin g) ℝ)
    (hspan : symMatrixSubmodule g ≤
      Submodule.span ℝ (Set.range fun i : Fin n ↦ Matrix.of fun a b ↦ U i a * U i b))
    {M₀ : Matrix (Fin g) (Fin g) ℝ} (hM₀ : M₀ ∈ paramOptSet U) :
    paramOptSet U = {M₀} := by
  ext M
  refine ⟨fun hM ↦ ?_, fun hM ↦ hM ▸ hM₀⟩
  rw [Set.mem_singleton_iff, ← sub_eq_zero]
  refine (symMatrixSubmodule_le_span_iff U).mp hspan (M - M₀) (hM.1.sub hM₀.1) fun i ↦ ?_
  rw [Matrix.sub_mulVec, dotProduct_sub, hM.2.2 i, hM₀.2.2 i, sub_self]

/-- When `M₀ ∈ paramOptSet U` is positive definite, `paramOptSet U = {M₀}` holds if and only if
no nonzero symmetric matrix `M` satisfies `u_i ⬝ᵥ (M *ᵥ u_i) = 0` for all `i`. -/
theorem paramOptSet_eq_singleton_iff_forall_eq_zero {n g : ℕ} (U : Matrix (Fin n) (Fin g) ℝ)
    {M₀ : Matrix (Fin g) (Fin g) ℝ} (hM₀ : M₀ ∈ paramOptSet U) (hM₀_pd : M₀.PosDef) :
    paramOptSet U = {M₀} ↔
      ∀ M : Matrix (Fin g) (Fin g) ℝ,
        M.IsSymm → (∀ i : Fin n, (fun k ↦ U i k) ⬝ᵥ (M *ᵥ fun k ↦ U i k) = 0) → M = 0 := by
  constructor
  · intro huniq D hDsymm hDquad
    obtain ⟨t, ht_pos, ht_psd⟩ := posSemidef_add_smul_of_posDef hM₀_pd hDsymm
    have hmem : M₀ + t • D ∈ paramOptSet U := by
      refine ⟨hM₀.1.add (hDsymm.smul t), ht_psd, fun i ↦ ?_⟩
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
        hM₀.2.2 i, hDquad i, mul_zero, add_zero]
    have heq : M₀ + t • D = M₀ := by simpa [huniq] using hmem
    exact (smul_eq_zero.mp (add_left_cancel (heq.trans (add_zero M₀).symm))).resolve_left
      (ne_of_gt ht_pos)
  · intro hpert
    exact paramOptSet_eq_singleton_of_span U ((symMatrixSubmodule_le_span_iff U).mpr hpert) hM₀

/-- **Spanning forces a single point (`\label{lem:span}`, general eigenspace)**: if
`(lam • 1 - G.laplacian).PosSemidef`, the columns of `U` form a basis of the `lam`-eigenspace
`E`, the row outer products `u_i u_iᵀ` span `symMatrixSubmodule g`, and `M₀ ∈ paramOptSet U` is
positive definite, then `G.optFace = {U * M₀ * Uᵀ}`, `G.IsUniqueOpt (U * M₀ * Uᵀ)`, and
`G.optRank = g`. -/
theorem optFace_eq_singleton_of_span_of_posSemidef {n g : ℕ} (G : WeightedGraph (Fin n))
    {lam : ℝ} (hpsd : (lam • (1 : Matrix (Fin n) (Fin n) ℝ) - G.laplacian).PosSemidef)
    (U : Matrix (Fin n) (Fin g) ℝ) (hli : LinearIndependent ℝ (fun j ↦ U.col j))
    (hspanU : Submodule.span ℝ (Set.range fun j ↦ U.col j) =
      Module.End.eigenspace (Matrix.toLin' G.laplacian) lam)
    (hspanSym : symMatrixSubmodule g ≤
      Submodule.span ℝ (Set.range fun i : Fin n ↦ Matrix.of fun a b ↦ U i a * U i b))
    {M₀ : Matrix (Fin g) (Fin g) ℝ} (hM₀ : M₀ ∈ paramOptSet U) (hM₀_pd : M₀.PosDef) :
    G.optFace = {U * M₀ * Uᵀ} ∧ G.IsUniqueOpt (U * M₀ * Uᵀ) ∧ G.optRank = g := by
  have hbij := bijOn_paramOptSet (Module.End.eigenspace (Matrix.toLin' G.laplacian) lam)
    U hli hspanU
  have hX₀ := hbij.mapsTo hM₀
  have hface := G.optFace_eq_of_posSemidef_of_exists_range_le hpsd ⟨_, hX₀.1, hX₀.2⟩
  have him : G.optFace = {U * M₀ * Uᵀ} := by
    rw [hface, ← hbij.image_eq, paramOptSet_eq_singleton_of_span U hspanSym hM₀,
      Set.image_singleton]
  have huniq : G.IsUniqueOpt (U * M₀ * Uᵀ) := (G.isUniqueOpt_iff).mpr him
  have hM₀_rk : M₀.rank = g := by
    have hker : LinearMap.ker M₀.mulVecLin = ⊥ :=
      Matrix.ker_mulVecLin_eq_bot_iff.mpr fun v hv ↦ by
        by_contra hv0
        have hpos := hM₀_pd.dotProduct_mulVec_pos hv0
        simp [hv] at hpos
    have hfn := LinearMap.finrank_range_add_finrank_ker M₀.mulVecLin
    change M₀.rank + Module.finrank ℝ (LinearMap.ker M₀.mulVecLin) = _ at hfn
    rw [Submodule.finrank_eq_zero.mpr hker, add_zero, Module.finrank_pi, Fintype.card_fin] at hfn
    exact hfn
  exact ⟨him, huniq, by
    rw [G.optRank_eq_of_isUniqueOpt huniq, rank_mul_mul_transpose_of_linearIndependent hli M₀,
      hM₀_rk]⟩

/-- **Spanning forces a single point (`\label{lem:span}`, top Laplacian eigenspace)**: for
`1 ≤ n`, if the columns of `U` form a basis of the top Laplacian eigenspace of `G`, the row outer
products `u_i u_iᵀ` span `symMatrixSubmodule g`, and `M₀ ∈ paramOptSet U` is positive definite, then
`G.optFace = {U * M₀ * Uᵀ}`, `G.IsUniqueOpt (U * M₀ * Uᵀ)`, and `G.optRank = g`. -/
theorem optFace_eq_singleton_of_span {n g : ℕ} (hn : 1 ≤ n) (G : WeightedGraph (Fin n))
    (U : Matrix (Fin n) (Fin g) ℝ) (hli : LinearIndependent ℝ (fun j ↦ U.col j))
    (hspanU : Submodule.span ℝ (Set.range fun j ↦ U.col j) =
      Module.End.eigenspace (Matrix.toLin' G.laplacian)
        (G.laplacian_isHermitian.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hn⟩))
    (hspanSym : symMatrixSubmodule g ≤
      Submodule.span ℝ (Set.range fun i : Fin n ↦ Matrix.of fun a b ↦ U i a * U i b))
    {M₀ : Matrix (Fin g) (Fin g) ℝ} (hM₀ : M₀ ∈ paramOptSet U) (hM₀_pd : M₀.PosDef) :
    G.optFace = {U * M₀ * Uᵀ} ∧ G.IsUniqueOpt (U * M₀ * Uᵀ) ∧ G.optRank = g :=
  optFace_eq_singleton_of_span_of_posSemidef G (G.posSemidef_topEig_smul_one_sub_laplacian hn)
    U hli hspanU hspanSym hM₀ hM₀_pd

/-! ### 5. Base cases `K₁` and `K₃` -/

/-- On `1` vertex, the complete graph `K₁` has SDP value `0`. -/
theorem sdpVal_completeGraph_one :
    (WeightedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 1))).sdpVal = 0 := by
  have hval : (WeightedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 1))).sdpObj 1 = 0 := by
    rw [WeightedGraph.sdpObj_def]
    simp [WeightedGraph.laplacian_apply, WeightedGraph.ofSimpleGraph_adj]
  have hle : ∀ X ∈ Matrix.elliptope 1,
      (WeightedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 1))).sdpObj X ≤ 0 := fun X hX ↦ by
    have hX1 : X = 1 := by
      ext i j; fin_cases i; fin_cases j
      simpa using Matrix.diag_eq_one_of_mem_elliptope hX 0
    rw [hX1, hval]
  exact WeightedGraph.sdpVal_eq_of_forall_le _ hle (Matrix.one_mem_elliptope 1) hval

/-- On `1` vertex, the complete graph `K₁` is connected, has unique optimal solution `1`, optimal
rank `1`, and SDP value `0`. -/
theorem isUniqueOpt_completeGraph_one :
    (WeightedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 1))).IsUniqueOpt 1 ∧
      (WeightedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 1))).optRank = 1 ∧
      (WeightedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 1))).sdpVal = 0 ∧
      (⊤ : SimpleGraph (Fin 1)).Connected := by
  have hface : (WeightedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 1))).optFace = {1} := by
    ext X; rw [WeightedGraph.mem_optFace_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hX, _⟩; ext i j; fin_cases i; fin_cases j
      simpa using Matrix.diag_eq_one_of_mem_elliptope hX 0
    · rintro rfl
      refine ⟨Matrix.one_mem_elliptope 1, ?_⟩
      rw [sdpVal_completeGraph_one, WeightedGraph.sdpObj_def]
      simp [WeightedGraph.laplacian_apply, WeightedGraph.ofSimpleGraph_adj]
  have huniq := (WeightedGraph.isUniqueOpt_iff _).mpr hface
  have hrk : (WeightedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 1))).optRank = 1 := by
    rw [WeightedGraph.optRank_eq_of_isUniqueOpt _ huniq, Matrix.rank_one, Fintype.card_fin]
  exact ⟨huniq, hrk, sdpVal_completeGraph_one, SimpleGraph.connected_top⟩

/-- The unique optimal correlation matrix of `K₃`: `1` on the diagonal and `-1 / 2` off the
diagonal. -/
def cut3Opt : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else (-1 / 2 : ℝ)

/-- Definitional equation for `MaxCut.cut3Opt`. -/
theorem cut3Opt_def :
    cut3Opt = Matrix.of fun i j : Fin 3 ↦ if i = j then (1 : ℝ) else (-1 / 2 : ℝ) :=
  rfl

@[simp, grind =]
theorem cut3Opt_apply (i j : Fin 3) :
    cut3Opt i j = if i = j then 1 else (-1 / 2 : ℝ) :=
  rfl

private lemma cut3Opt_eq_half_laplacian :
    cut3Opt = (1 / 2 : ℝ) • (WeightedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).laplacian := by
  ext i j
  rw [cut3Opt_apply, Matrix.smul_apply, smul_eq_mul, WeightedGraph.laplacian_apply]
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three, WeightedGraph.ofSimpleGraph_adj] <;> norm_num

/-- `MaxCut.cut3Opt` belongs to `Matrix.elliptope 3`. -/
theorem cut3Opt_mem_elliptope : cut3Opt ∈ Matrix.elliptope 3 := by
  refine ⟨?_, fun i ↦ by simp⟩
  rw [cut3Opt_eq_half_laplacian]
  exact (WeightedGraph.laplacian_posSemidef _).smul (by norm_num)

/-- `MaxCut.cut3Opt` has rank `2`. -/
theorem cut3Opt_rank : cut3Opt.rank = 2 := by
  have hmul1 : cut3Opt *ᵥ (1 : Fin 3 → ℝ) = 0 := by
    rw [cut3Opt_eq_half_laplacian, Matrix.smul_mulVec,
      WeightedGraph.laplacian_mulVec_one, smul_zero]
  have hker_pos : 1 ≤ Module.finrank ℝ (LinearMap.ker cut3Opt.mulVecLin) := by
    refine Submodule.one_le_finrank_iff.mpr fun hbot ↦ ?_
    have hmem : (1 : Fin 3 → ℝ) ∈ LinearMap.ker cut3Opt.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hmul1
    rw [hbot, Submodule.mem_bot] at hmem
    simpa using congrFun hmem 0
  have hle : cut3Opt.rank ≤ 2 := by
    have hfn := LinearMap.finrank_range_add_finrank_ker cut3Opt.mulVecLin
    change cut3Opt.rank + Module.finrank ℝ (LinearMap.ker cut3Opt.mulVecLin) = _ at hfn
    rw [Module.finrank_pi, Fintype.card_fin] at hfn
    omega
  have hge : 2 ≤ cut3Opt.rank := by
    let B : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun i j ↦ if j = i.castSucc then 1 else 0
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (4 / 3 : ℝ) else 2 / 3
    have hBC : B * cut3Opt * (Bᵀ * C) = 1 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, B, C, Matrix.of_apply]
      fin_cases i <;> fin_cases j <;>
        simp [Fin.sum_univ_two, Fin.sum_univ_three, cut3Opt_apply] <;> norm_num
    have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).rank = 2 := by
      rw [Matrix.rank_one, Fintype.card_fin]
    rw [← h1, ← hBC]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  exact le_antisymm hle hge

private lemma sdpObj_completeGraph_three_eq {X : Matrix (Fin 3) (Fin 3) ℝ}
    (hX : X.IsStandardized) :
    (WeightedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).sdpObj X =
      (9 - (1 : Fin 3 → ℝ) ⬝ᵥ (X *ᵥ (1 : Fin 3 → ℝ))) / 4 := by
  rw [WeightedGraph.sdpObj_def]
  have hdot : (1 : Fin 3 → ℝ) ⬝ᵥ (X *ᵥ (1 : Fin 3 → ℝ)) = ∑ i : Fin 3, ∑ j : Fin 3, X i j := by
    simp [dotProduct, Matrix.mulVec]
  have hL : ∀ i j : Fin 3, (WeightedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).laplacian i j =
      (if i = j then 3 else 0) - 1 := fun i j ↦ by
    rw [WeightedGraph.laplacian_apply]
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_three, WeightedGraph.ofSimpleGraph_adj] <;> norm_num
  have hsum : ∑ i : Fin 3, ∑ j : Fin 3,
      (WeightedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).laplacian i j * X i j =
      9 - ∑ i : Fin 3, ∑ j : Fin 3, X i j := by
    simp only [hL, sub_mul, ite_mul, zero_mul, one_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    congr 1
    simp [hX.diag_apply]
    norm_num
  rw [hsum, hdot]; ring

/-- The Max-Cut SDP optimal value of `K₃` is `9 / 4`. -/
theorem sdpVal_completeGraph_three :
    (WeightedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).sdpVal = 9 / 4 := by
  have hval : (WeightedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).sdpObj cut3Opt = 9 / 4 := by
    rw [sdpObj_completeGraph_three_eq
      (Matrix.isStandardized_of_mem_elliptope cut3Opt_mem_elliptope)]
    have hmul : cut3Opt *ᵥ (1 : Fin 3 → ℝ) = 0 := by
      rw [cut3Opt_eq_half_laplacian, Matrix.smul_mulVec,
        WeightedGraph.laplacian_mulVec_one, smul_zero]
    simp [hmul]
  have hle : ∀ X ∈ Matrix.elliptope 3,
      (WeightedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).sdpObj X ≤ 9 / 4 := fun X hX ↦ by
    rw [sdpObj_completeGraph_three_eq (Matrix.isStandardized_of_mem_elliptope hX)]
    have hnn := (Matrix.posSemidef_of_mem_elliptope hX).dotProduct_mulVec_nonneg (1 : Fin 3 → ℝ)
    rw [star_trivial] at hnn; linarith
  exact WeightedGraph.sdpVal_eq_of_forall_le _ hle cut3Opt_mem_elliptope hval

/-- `MaxCut.cut3Opt` is the unique optimal solution of the Max-Cut SDP for `K₃`. -/
theorem isUniqueOpt_completeGraph_three :
    (WeightedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).IsUniqueOpt cut3Opt := by
  rw [WeightedGraph.isUniqueOpt_iff]
  ext X
  rw [WeightedGraph.mem_optFace_iff, sdpVal_completeGraph_three, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hX, hobj⟩
    rw [sdpObj_completeGraph_three_eq (Matrix.isStandardized_of_mem_elliptope hX)] at hobj
    have hmul : X *ᵥ (1 : Fin 3 → ℝ) = 0 :=
      (Matrix.posSemidef_of_mem_elliptope hX).dotProduct_mulVec_zero_iff.mp
        (by simpa using (show (1 : Fin 3 → ℝ) ⬝ᵥ (X *ᵥ 1) = 0 by linarith))
    have hsymm := Matrix.isSymm_of_mem_elliptope hX
    have hdiag := Matrix.diag_eq_one_of_mem_elliptope hX
    have h0 := congrFun hmul 0
    have h1 := congrFun hmul 1
    have h2 := congrFun hmul 2
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.one_apply, mul_one,
      Pi.zero_apply] at h0 h1 h2
    have h00 := hdiag 0; have h11 := hdiag 1; have h22 := hdiag 2
    have h10 := hsymm.apply 0 1; have h20 := hsymm.apply 0 2; have h21 := hsymm.apply 1 2
    ext i j; fin_cases i <;> fin_cases j <;> simp [cut3Opt_apply] <;> linarith
  · rintro rfl
    refine ⟨cut3Opt_mem_elliptope, ?_⟩
    rw [sdpObj_completeGraph_three_eq
      (Matrix.isStandardized_of_mem_elliptope cut3Opt_mem_elliptope)]
    have hmul : cut3Opt *ᵥ (1 : Fin 3 → ℝ) = 0 := by
      rw [cut3Opt_eq_half_laplacian, Matrix.smul_mulVec,
        WeightedGraph.laplacian_mulVec_one, smul_zero]
    simp [hmul]

/-- The Max-Cut SDP optimal rank of `K₃` is `2`. -/
theorem optRank_completeGraph_three :
    (WeightedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).optRank = 2 := by
  rw [WeightedGraph.optRank_eq_of_isUniqueOpt _ isUniqueOpt_completeGraph_three, cut3Opt_rank]

/-- Summary specification for `K₃`: connected, unique optimum `cut3Opt` of rank `2`, optimal rank
`2`, and SDP value `9 / 4`. -/
theorem completeGraph_three_spec :
    (WeightedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).IsUniqueOpt cut3Opt ∧
      cut3Opt.rank = 2 ∧
      (WeightedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).optRank = 2 ∧
      (WeightedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).sdpVal = 9 / 4 ∧
      (⊤ : SimpleGraph (Fin 3)).Connected :=
  ⟨isUniqueOpt_completeGraph_three, cut3Opt_rank, optRank_completeGraph_three,
    sdpVal_completeGraph_three, SimpleGraph.connected_top⟩

end

end MaxCut
