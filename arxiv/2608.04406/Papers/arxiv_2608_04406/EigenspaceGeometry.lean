module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaolu Wang, Jiang Hu, Hoi-To Wai,
   "Incremental Aggregation on the Grassmannian for Asynchronous Eigenspace Computation",
   arXiv:2608.04406, https://arxiv.org/abs/2608.04406. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04406.Defs

import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Eigenspace Geometry, CS Decomposition Identities, and Grassmann Objective-Gap Bounds

Formalization of Section 3.1, Appendix A.1–A.2, and the Grassmann objective-gap bounds
(`\label{prop:obj-bound-gr}`,
Appendix C) from `grassia-arxiv.tex` (`arXiv:2608.04406`). The tight
angle-dependent Riemannian PL inequality is formalized in
`Papers.arxiv_2608_04406.AngleDependentPL`.

## Main declarations

* `orderedEigenvalue`, `leadingEigendiag`, `tailEigendiag`, `IsOrderedEigenbasis`,
  `exists_isOrderedEigenbasis`, `leadingEigenspaceBasis`, `angularNeighborhood`:
  decreasingly ordered real symmetric eigenbasis, diagonal spectral blocks, canonical leading-`k`
  eigenspace basis, and angular neighborhood `𝒱_α`.
* `matComm`, `spectralCoord`, `spectralCoordTop`, `spectralCoordBot`, `spectralProjBlock11`,
  `spectralProjBlock12`, `spectralProjBlock21`, `spectralProjBlock22`,
  `gradient_energy_identity`: exact block commutator identity for
  `‖grad F(W)‖_F^2`.
* `csTargetMiddleMatrix`, `exists_csDecomposition_value_gap`: case-split CS decomposition
  (`d - k ≥ k` and `d - k < k`) and exact value-gap identity
  `F(W) - F* = tr((M_k - M̄_k) S^2)`.
* `totalObj_sub_optObjValue_chordal_bounds`, `totalObj_sub_optObjValue_geodesic_bounds`,
  `totalObj_sub_optObjValue_geodesic_bounds_of_isMin`: two-sided chordal and geodesic distance
  objective-gap bounds.

## Source correspondence

Corresponds to `grassia-arxiv.tex`:
* `\label{sec:geometry}`: `orderedEigenvalue`, `leadingEigendiag`, `tailEigendiag`,
  `IsOrderedEigenbasis`, `exists_isOrderedEigenbasis`, `leadingEigenspaceBasis`,
  `angularNeighborhood`.
* `\label{lem:grad-energy}` (Appendix A.1): `gradient_energy_identity`.
* `\label{lem:value-gap}` (Appendix A.2): `csTargetMiddleMatrix`,
  `exists_csDecomposition_value_gap`.
* `\label{prop:obj-bound-gr}` (Appendix C):
  `totalObj_sub_optObjValue_chordal_bounds`, `totalObj_sub_optObjValue_geodesic_bounds`,
  `totalObj_sub_optObjValue_geodesic_bounds_of_isMin`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2608_04406

/-! ### Private Frobenius, Trace, and Block-Splitting Helpers -/

section PrivateHelpers

private lemma frobenius_norm_sq_eq_trace {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [← real_inner_self_eq_norm_sq]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul A A

private lemma frobenius_norm_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = ∑ r : m, ∑ c : n, A r c ^ 2 := by
  rw [frobenius_norm_sq_eq_trace, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
  rw [Finset.sum_comm]

private lemma frobenius_norm_sq_transpose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖Aᵀ‖ ^ 2 = ‖A‖ ^ 2 := by
  simp only [frobenius_norm_sq_eq_sum_sq, Matrix.transpose_apply]; rw [Finset.sum_comm]

private lemma sum_fin_split {d k : ℕ} (hkd : k ≤ d) (f : Fin d → ℝ) :
    ∑ r : Fin d, f r =
      (∑ i : Fin k, f ⟨i.1, Nat.lt_of_lt_of_le i.2 hkd⟩) +
      (∑ s : Fin (d - k), f ⟨k + s.1, by omega⟩) := by
  have hk_add : k + (d - k) = d := Nat.add_sub_cancel' hkd
  have h1 := Fin.sum_univ_add (a := k) (b := d - k)
    (fun x : Fin (k + (d - k)) ↦ f (x.cast hk_add))
  have hlhs : ∑ x : Fin (k + (d - k)), f (x.cast hk_add) = ∑ r : Fin d, f r :=
    Fintype.sum_equiv (finCongr hk_add) _ f (fun _ ↦ rfl)
  rw [← hlhs, h1]; rfl

private lemma frobenius_norm_sq_block_split {d k : ℕ} (hkd : k ≤ d)
    (M : Matrix (Fin d) (Fin d) ℝ) :
    ‖M‖ ^ 2 =
      ‖Matrix.of fun (i j : Fin k) ↦
        M ⟨i.1, Nat.lt_of_lt_of_le i.2 hkd⟩ ⟨j.1, Nat.lt_of_lt_of_le j.2 hkd⟩‖ ^ 2 +
      ‖Matrix.of fun (i : Fin k) (s : Fin (d - k)) ↦
        M ⟨i.1, Nat.lt_of_lt_of_le i.2 hkd⟩ ⟨k + s.1, by omega⟩‖ ^ 2 +
      ‖Matrix.of fun (r : Fin (d - k)) (j : Fin k) ↦
        M ⟨k + r.1, by omega⟩ ⟨j.1, Nat.lt_of_lt_of_le j.2 hkd⟩‖ ^ 2 +
      ‖Matrix.of fun (r s : Fin (d - k)) ↦
        M ⟨k + r.1, by omega⟩ ⟨k + s.1, by omega⟩‖ ^ 2 := by
  simp only [frobenius_norm_sq_eq_sum_sq, Matrix.of_apply]
  rw [sum_fin_split hkd]
  simp only [sum_fin_split hkd, Finset.sum_add_distrib]; ring

private lemma diagonal_mul_sub_mul_diagonal_apply {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ)
    (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    (Matrix.diagonal a * M - M * Matrix.diagonal b) i j = (a i - b j) * M i j := by
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single i (fun _ _ hne ↦ by simp [hne.symm])
      (fun h ↦ absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single j (fun _ _ hne ↦ by simp [hne])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [ite_true]; ring

private lemma trace_diagonal_mul_self_mul_transpose {m n : ℕ} (a : Fin m → ℝ)
    (P : Matrix (Fin m) (Fin n) ℝ) :
    (Matrix.diagonal a * (P * Pᵀ)).trace = ∑ i : Fin m, ∑ j : Fin n, a i * P i j ^ 2 := by
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single i (fun _ _ hne ↦ by simp [hne.symm])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [ite_true, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

end PrivateHelpers

/-! ### 1. Ordered Spectral Decomposition and Leading Eigenspace -/

section SpectralDecomposition

/-- The `i`-th decreasingly ordered eigenvalue `λ_{i+1}(A)` of a real symmetric matrix
`A : Matrix (Fin d) (Fin d) ℝ`. -/
noncomputable def orderedEigenvalue {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (i : Fin d) : ℝ :=
  hA.eigenvalues₀ ⟨i.1, by rw [Fintype.card_fin]; exact i.2⟩

/-- Definitional expansion of `orderedEigenvalue`. -/
theorem orderedEigenvalue_def {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (i : Fin d) :
    orderedEigenvalue hA i = hA.eigenvalues₀ ⟨i.1, by rw [Fintype.card_fin]; exact i.2⟩ := by rfl

/-- Ordered eigenvalues are nonincreasing: `i ≤ j → λ_{j+1}(A) ≤ λ_{i+1}(A)`. -/
theorem orderedEigenvalue_antitone {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) : Antitone (orderedEigenvalue hA) := fun _ _ hij ↦
  hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hij)

/-- `optObjValue` in terms of `orderedEigenvalue`. -/
theorem optObjValue_eq_neg_sum_orderedEigenvalue {d : ℕ} (k : ℕ) (hkd : k ≤ d)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) :
    optObjValue k hkd hA =
      -∑ i : Fin k, orderedEigenvalue hA ⟨i.1, Nat.lt_of_lt_of_le i.2 hkd⟩ := by rfl

/-- `eigengap` in terms of `orderedEigenvalue`. -/
theorem eigengap_eq_sub_orderedEigenvalue {d : ℕ} (k : ℕ) (hk1 : 1 ≤ k) (hkd : k < d)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) :
    eigengap k hk1 hkd hA =
      orderedEigenvalue hA ⟨k - 1, by omega⟩ - orderedEigenvalue hA ⟨k, hkd⟩ := by rfl

/-- `spectralSpread` in terms of `orderedEigenvalue`. -/
theorem spectralSpread_eq_sub_orderedEigenvalue {d : ℕ} (hd : 0 < d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsHermitian) :
    spectralSpread hd hB =
      orderedEigenvalue hB ⟨0, hd⟩ - orderedEigenvalue hB ⟨d - 1, by omega⟩ := by rfl

/-- Leading `k × k` diagonal eigenvalue block `Λ_k = diag(λ_1, …, λ_k)`. -/
noncomputable def leadingEigendiag {d : ℕ} (k : ℕ) (hkd : k ≤ d)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.diagonal fun i : Fin k ↦ orderedEigenvalue hA ⟨i.1, Nat.lt_of_lt_of_le i.2 hkd⟩

/-- Definitional expansion of `leadingEigendiag`. -/
theorem leadingEigendiag_def {d : ℕ} (k : ℕ) (hkd : k ≤ d)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) :
    leadingEigendiag k hkd hA =
      Matrix.diagonal fun i : Fin k ↦ orderedEigenvalue hA ⟨i.1, Nat.lt_of_lt_of_le i.2 hkd⟩ := by
  rfl

/-- Trailing `(d - k) × (d - k)` diagonal eigenvalue block `Λ̄_{d-k} = diag(λ_{k+1}, …, λ_d)`. -/
noncomputable def tailEigendiag {d : ℕ} (k : ℕ) (hkd : k ≤ d)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) : Matrix (Fin (d - k)) (Fin (d - k)) ℝ :=
  Matrix.diagonal fun j : Fin (d - k) ↦ orderedEigenvalue hA ⟨k + j.1, by omega⟩

/-- Definitional expansion of `tailEigendiag`. -/
theorem tailEigendiag_def {d : ℕ} (k : ℕ) (hkd : k ≤ d)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) :
    tailEigendiag k hkd hA =
      Matrix.diagonal fun j : Fin (d - k) ↦ orderedEigenvalue hA ⟨k + j.1, by omega⟩ := by rfl

/-- An orthogonal matrix `U ∈ O(d)` diagonalizing `A = U diag(λ_1, …, λ_d) Uᵀ` in nonincreasing
eigenvalue order. -/
def IsOrderedEigenbasis {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A.IsHermitian) (U : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ A = U * Matrix.diagonal (orderedEigenvalue hA) * Uᵀ

/-- Definitional characterization of `IsOrderedEigenbasis`. -/
theorem isOrderedEigenbasis_iff {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A.IsHermitian) (U : Matrix (Fin d) (Fin d) ℝ) :
    IsOrderedEigenbasis A hA U ↔
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ A = U * Matrix.diagonal (orderedEigenvalue hA) * Uᵀ := Iff.rfl

/-- Every real symmetric matrix `A : Matrix (Fin d) (Fin d) ℝ` admits an ordered orthogonal
eigenbasis `U ∈ O(d)`. -/
theorem exists_isOrderedEigenbasis {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) : ∃ U : Matrix (Fin d) (Fin d) ℝ, IsOrderedEigenbasis A hA U := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  let e : Fin d ≃ Fin (Fintype.card (Fin d)) := finCongr (Fintype.card_fin d).symm
  let U : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun (r i : Fin d) ↦ b (e i) r
  have hUtU : Uᵀ * U = 1 := by
    ext i j; by_cases hij : i = j
    · subst hij
      have hnorm : ⟪b (e i), b (e i)⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, b.orthonormal.1 (e i), one_pow]
      rw [EuclideanSpace.inner_eq_star_dotProduct] at hnorm
      simpa [U, Matrix.mul_apply, dotProduct, mul_comm] using hnorm
    · have horth : ⟪b (e i), b (e j)⟫_ℝ = 0 := b.orthonormal.2 (e.injective.ne hij)
      rw [EuclideanSpace.inner_eq_star_dotProduct] at horth
      simpa [U, Matrix.mul_apply, dotProduct, hij, mul_comm] using horth
  have hUUt : U * Uᵀ = 1 := mul_eq_one_comm.mp hUtU
  have hAU : A * U = U * Matrix.diagonal (orderedEigenvalue hA) := by
    ext r i
    have hcoord := congrFun (congrArg WithLp.ofLp
      (hT.apply_eigenvectorBasis finrank_euclideanSpace (e i))) r
    have heig : hT.eigenvalues finrank_euclideanSpace (e i) = orderedEigenvalue hA i := by
      rw [orderedEigenvalue_def, ← hA.eigenvalues_apply_equivOfCardEq]
      congr 1; exact (Equiv.symm_apply_apply _ (e i)).symm
    have hlhs : (A * U) r i = orderedEigenvalue hA i * (b (e i)).ofLp r := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RCLike.ofReal_real_eq_id, id_eq,
        heig] at hcoord
      simpa [U, Matrix.mul_apply, mul_comm] using hcoord
    rw [hlhs, Matrix.mul_apply, Finset.sum_eq_single i (fun _ _ hne ↦ by simp [hne])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [U, mul_comm]
  refine ⟨U, hUtU, hUUt, ?_⟩
  calc
    A = (A * U) * Uᵀ := by rw [Matrix.mul_assoc, hUUt, Matrix.mul_one]
    _ = U * Matrix.diagonal (orderedEigenvalue hA) * Uᵀ := by rw [hAU]

/-- Canonical leading-`k` eigenspace basis `W* = U[:, 1:k] ∈ St(d, k)` formed by the first `k`
columns of an ordered eigenbasis `U`. -/
def leadingEigenspaceBasis {d : ℕ} (k : ℕ) (hkd : k ≤ d)
    (U : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin k) ℝ :=
  Matrix.of fun (r : Fin d) (j : Fin k) ↦ U r ⟨j.1, Nat.lt_of_lt_of_le j.2 hkd⟩

/-- Definitional expansion of `leadingEigenspaceBasis`. -/
theorem leadingEigenspaceBasis_def {d : ℕ} (k : ℕ) (hkd : k ≤ d)
    (U : Matrix (Fin d) (Fin d) ℝ) :
    leadingEigenspaceBasis k hkd U =
      Matrix.of fun (r : Fin d) (j : Fin k) ↦ U r ⟨j.1, Nat.lt_of_lt_of_le j.2 hkd⟩ := by rfl

/-- The canonical leading-`k` eigenspace basis `leadingEigenspaceBasis k hkd U` belongs to
`Matrix.stiefelMatrixSet (Fin d) (Fin k)` whenever `Uᵀ * U = 1`. -/
theorem leadingEigenspaceBasis_mem_stiefelMatrixSet {d k : ℕ} (hkd : k ≤ d)
    {U : Matrix (Fin d) (Fin d) ℝ} (hUtU : Uᵀ * U = 1) :
    leadingEigenspaceBasis k hkd U ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k) := by
  rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
  ext i j
  have h := congrFun (congrFun hUtU ⟨i.1, Nat.lt_of_lt_of_le i.2 hkd⟩)
    ⟨j.1, Nat.lt_of_lt_of_le j.2 hkd⟩
  by_cases hij : i = j
  · subst hij; simpa [leadingEigenspaceBasis_def, Matrix.mul_apply] using h
  · have hne : (⟨i.1, Nat.lt_of_lt_of_le i.2 hkd⟩ : Fin d) ≠
        ⟨j.1, Nat.lt_of_lt_of_le j.2 hkd⟩ := fun hv ↦ hij (Fin.ext (Fin.mk.inj hv))
    simpa [leadingEigenspaceBasis_def, Matrix.mul_apply, hij, hne] using h

/-- `leadingEigenspaceBasis k hkd U` attains the optimal trace objective value `F*`. -/
theorem totalObj_leadingEigenspaceBasis {d k n : ℕ} (hkd : k ≤ d)
    {A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ}
    {hA : (avgMatrix A_comp).IsHermitian}
    {U : Matrix (Fin d) (Fin d) ℝ} (hU : IsOrderedEigenbasis (avgMatrix A_comp) hA U) :
    totalObj A_comp (leadingEigenspaceBasis k hkd U) = optObjValue k hkd hA := by
  rcases hU with ⟨hUtU, _, hA_eq⟩
  let W_star := leadingEigenspaceBasis k hkd U
  have hUtW : Uᵀ * W_star =
      Matrix.of fun (r : Fin d) (j : Fin k) ↦ if r.1 = j.1 then 1 else 0 := by
    ext r j
    have h := congrFun (congrFun hUtU r) ⟨j.1, Nat.lt_of_lt_of_le j.2 hkd⟩
    by_cases hrj : r.1 = j.1
    · have heq : r = ⟨j.1, Nat.lt_of_lt_of_le j.2 hkd⟩ := Fin.ext hrj
      subst heq; simp only [Matrix.one_apply_eq] at h
      simpa [W_star, leadingEigenspaceBasis_def, Matrix.mul_apply] using h
    · have hne : r ≠ ⟨j.1, Nat.lt_of_lt_of_le j.2 hkd⟩ := fun hv ↦ hrj (congrArg Fin.val hv)
      simpa [W_star, leadingEigenspaceBasis_def, Matrix.mul_apply, hrj, hne] using h
  rw [totalObj_def, optObjValue_eq_neg_sum_orderedEigenvalue]
  conv_lhs => rw [hA_eq]
  congr 1
  have hassoc : W_starᵀ * (U * Matrix.diagonal (orderedEigenvalue hA) * Uᵀ) * W_star =
      (Uᵀ * W_star)ᵀ * Matrix.diagonal (orderedEigenvalue hA) * (Uᵀ * W_star) := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]; simp only [Matrix.mul_assoc]
  rw [hassoc, hUtW, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.diagonal_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let r₀ : Fin d := ⟨j.1, Nat.lt_of_lt_of_le j.2 hkd⟩
  rw [Finset.sum_eq_single r₀ (fun r _ hne ↦ by
        have : r.1 ≠ j.1 := fun h ↦ hne (Fin.ext h); simp [this])
      (fun h ↦ absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single r₀ (fun r _ hne ↦ by
        have : r.1 ≠ j.1 := fun h ↦ hne (Fin.ext h); simp [this])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp [r₀]

/-- Angular basin neighborhood `𝒱_α = {W ∈ St(d, k) : θ_k(W, W*) ≤ α}`. -/
def angularNeighborhood {d k : ℕ} (W_star : Matrix (Fin d) (Fin k) ℝ) (α : ℝ) :
    Set (Matrix (Fin d) (Fin k) ℝ) :=
  {W ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k) |
    Matrix.principalAngle W W_star (k - 1) ≤ α}

/-- Membership characterization for `angularNeighborhood`. -/
@[simp]
theorem mem_angularNeighborhood_iff {d k : ℕ} {W_star W : Matrix (Fin d) (Fin k) ℝ} {α : ℝ} :
    W ∈ angularNeighborhood W_star α ↔
      W ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k) ∧
        Matrix.principalAngle W W_star (k - 1) ≤ α := Iff.rfl

/-- Monotonicity of `angularNeighborhood` in the angular radius `α`. -/
theorem angularNeighborhood_mono {d k : ℕ} (W_star : Matrix (Fin d) (Fin k) ℝ) {α β : ℝ}
    (hαβ : α ≤ β) :
    angularNeighborhood W_star α ⊆ angularNeighborhood W_star β := fun _ hW ↦
  ⟨hW.1, hW.2.trans hαβ⟩

end SpectralDecomposition

/-! ### 2. Gradient-Energy Identity (`lem:grad-energy`) -/

section GradientEnergy

/-- Matrix commutator `[X, Y] = X Y - Y X` of square matrices. -/
def matComm {m : ℕ} (X Y : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ := X * Y - Y * X

/-- Definitional expansion of `matComm`. -/
theorem matComm_def {m : ℕ} (X Y : Matrix (Fin m) (Fin m) ℝ) :
    matComm X Y = X * Y - Y * X := by rfl

/-- Spectral coordinates `Z = Uᵀ W ∈ ℝ^{d × k}` of `W ∈ St(d, k)` in eigenbasis `U`. -/
def spectralCoord {d k : ℕ} (U : Matrix (Fin d) (Fin d) ℝ) (W : Matrix (Fin d) (Fin k) ℝ) :
    Matrix (Fin d) (Fin k) ℝ := Uᵀ * W

/-- Definitional expansion of `spectralCoord`. -/
theorem spectralCoord_def {d k : ℕ} (U : Matrix (Fin d) (Fin d) ℝ)
    (W : Matrix (Fin d) (Fin k) ℝ) : spectralCoord U W = Uᵀ * W := by rfl

/-- Leading `k × k` block `Z_1` of `Z = Uᵀ W`. -/
def spectralCoordTop {d k : ℕ} (hkd : k ≤ d)
    (U : Matrix (Fin d) (Fin d) ℝ) (W : Matrix (Fin d) (Fin k) ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun (i j : Fin k) ↦ (Uᵀ * W) ⟨i.1, Nat.lt_of_lt_of_le i.2 hkd⟩ j

/-- Definitional expansion of `spectralCoordTop`. -/
theorem spectralCoordTop_def {d k : ℕ} (hkd : k ≤ d)
    (U : Matrix (Fin d) (Fin d) ℝ) (W : Matrix (Fin d) (Fin k) ℝ) :
    spectralCoordTop hkd U W =
      Matrix.of fun (i j : Fin k) ↦ (Uᵀ * W) ⟨i.1, Nat.lt_of_lt_of_le i.2 hkd⟩ j := by rfl

/-- Trailing `(d - k) × k` block `Z_2` of `Z = Uᵀ W`. -/
def spectralCoordBot {d k : ℕ} (hkd : k ≤ d)
    (U : Matrix (Fin d) (Fin d) ℝ) (W : Matrix (Fin d) (Fin k) ℝ) :
    Matrix (Fin (d - k)) (Fin k) ℝ :=
  Matrix.of fun (r : Fin (d - k)) (j : Fin k) ↦ (Uᵀ * W) ⟨k + r.1, by omega⟩ j

/-- Definitional expansion of `spectralCoordBot`. -/
theorem spectralCoordBot_def {d k : ℕ} (hkd : k ≤ d)
    (U : Matrix (Fin d) (Fin d) ℝ) (W : Matrix (Fin d) (Fin k) ℝ) :
    spectralCoordBot hkd U W =
      Matrix.of fun (r : Fin (d - k)) (j : Fin k) ↦ (Uᵀ * W) ⟨k + r.1, by omega⟩ j := by rfl

/-- Top-left `k × k` projector block `P_{11} = Z_1 Z_1ᵀ`. -/
def spectralProjBlock11 {d k : ℕ} (hkd : k ≤ d)
    (U : Matrix (Fin d) (Fin d) ℝ) (W : Matrix (Fin d) (Fin k) ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  spectralCoordTop hkd U W * (spectralCoordTop hkd U W)ᵀ

/-- Definitional expansion of `spectralProjBlock11`. -/
theorem spectralProjBlock11_def {d k : ℕ} (hkd : k ≤ d)
    (U : Matrix (Fin d) (Fin d) ℝ) (W : Matrix (Fin d) (Fin k) ℝ) :
    spectralProjBlock11 hkd U W = spectralCoordTop hkd U W * (spectralCoordTop hkd U W)ᵀ := by rfl

/-- Top-right `k × (d - k)` projector block `P_{12} = Z_1 Z_2ᵀ`. -/
def spectralProjBlock12 {d k : ℕ} (hkd : k ≤ d)
    (U : Matrix (Fin d) (Fin d) ℝ) (W : Matrix (Fin d) (Fin k) ℝ) :
    Matrix (Fin k) (Fin (d - k)) ℝ :=
  spectralCoordTop hkd U W * (spectralCoordBot hkd U W)ᵀ

/-- Definitional expansion of `spectralProjBlock12`. -/
theorem spectralProjBlock12_def {d k : ℕ} (hkd : k ≤ d)
    (U : Matrix (Fin d) (Fin d) ℝ) (W : Matrix (Fin d) (Fin k) ℝ) :
    spectralProjBlock12 hkd U W = spectralCoordTop hkd U W * (spectralCoordBot hkd U W)ᵀ := by rfl

/-- Bottom-left `(d - k) × k` projector block `P_{21} = Z_2 Z_1ᵀ`. -/
def spectralProjBlock21 {d k : ℕ} (hkd : k ≤ d)
    (U : Matrix (Fin d) (Fin d) ℝ) (W : Matrix (Fin d) (Fin k) ℝ) :
    Matrix (Fin (d - k)) (Fin k) ℝ :=
  spectralCoordBot hkd U W * (spectralCoordTop hkd U W)ᵀ

/-- Definitional expansion of `spectralProjBlock21`. -/
theorem spectralProjBlock21_def {d k : ℕ} (hkd : k ≤ d)
    (U : Matrix (Fin d) (Fin d) ℝ) (W : Matrix (Fin d) (Fin k) ℝ) :
    spectralProjBlock21 hkd U W = spectralCoordBot hkd U W * (spectralCoordTop hkd U W)ᵀ := by rfl

/-- Bottom-right `(d - k) × (d - k)` projector block `P_{22} = Z_2 Z_2ᵀ`. -/
def spectralProjBlock22 {d k : ℕ} (hkd : k ≤ d)
    (U : Matrix (Fin d) (Fin d) ℝ) (W : Matrix (Fin d) (Fin k) ℝ) :
    Matrix (Fin (d - k)) (Fin (d - k)) ℝ :=
  spectralCoordBot hkd U W * (spectralCoordBot hkd U W)ᵀ

/-- Definitional expansion of `spectralProjBlock22`. -/
theorem spectralProjBlock22_def {d k : ℕ} (hkd : k ≤ d)
    (U : Matrix (Fin d) (Fin d) ℝ) (W : Matrix (Fin d) (Fin k) ℝ) :
    spectralProjBlock22 hkd U W = spectralCoordBot hkd U W * (spectralCoordBot hkd U W)ᵀ := by rfl

/-- **Gradient-energy identity**: for `W ∈ St(d, k)` and an ordered
eigenbasis `U` of `A = avgMatrix A_comp`,
`(1 / 4) ‖grad F(W)‖_F^2 = (1 / 2) ‖[Λ_k, P_{11}]‖_F^2 + (1 / 2) ‖[Λ̄_{d-k}, P_{22}]‖_F^2 +`
`‖Λ_k P_{12} - P_{12} Λ̄_{d-k}‖_F^2`. -/
theorem gradient_energy_identity {d k n : ℕ} (hkd : k ≤ d)
    {A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hA : (avgMatrix A_comp).IsHermitian)
    {U : Matrix (Fin d) (Fin d) ℝ} (hU : IsOrderedEigenbasis (avgMatrix A_comp) hA U)
    {W : Matrix (Fin d) (Fin k) ℝ} (hW : W ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k)) :
    (1 / 4 : ℝ) * ‖totalRiemGrad A_comp W‖ ^ 2 =
      (1 / 2 : ℝ) * ‖matComm (leadingEigendiag k hkd hA) (spectralProjBlock11 hkd U W)‖ ^ 2 +
      (1 / 2 : ℝ) * ‖matComm (tailEigendiag k hkd hA) (spectralProjBlock22 hkd U W)‖ ^ 2 +
      ‖leadingEigendiag k hkd hA * spectralProjBlock12 hkd U W -
        spectralProjBlock12 hkd U W * tailEigendiag k hkd hA‖ ^ 2 := by
  rcases hU with ⟨hUtU, hUUt, hA_eq⟩
  have hWtW : Wᵀ * W = 1 := Matrix.isOrthonormalCols_iff.mp hW
  let A := avgMatrix A_comp
  let Λ := Matrix.diagonal (orderedEigenvalue hA)
  let Z := spectralCoord U W
  let P := Z * Zᵀ
  have hAt : Aᵀ = A := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.eq
  have hΛt : Λᵀ = Λ := Matrix.diagonal_transpose _
  have hPt : Pᵀ = P := by simp [P, Matrix.transpose_mul]
  have hP_idem : P * P = P := by
    have hZtZ : Zᵀ * Z = 1 := by
      calc
        Zᵀ * Z = Wᵀ * (U * Uᵀ) * W := by
          simp [Z, spectralCoord_def, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hUUt, Matrix.mul_one, hWtW]
    calc
      P * P = Z * (Zᵀ * Z) * Zᵀ := by simp only [P, Matrix.mul_assoc]
      _ = P := by rw [hZtZ, Matrix.mul_one]
  have hgrad_sq : (1 / 4 : ℝ) * ‖totalRiemGrad A_comp W‖ ^ 2 =
      ‖(1 - W * Wᵀ) * (A * W)‖ ^ 2 := by
    rw [totalRiemGrad_def, norm_smul, Real.norm_eq_abs]; dsimp only [A]; norm_num [mul_pow]; ring
  have hproj_idem : (1 - W * Wᵀ) * (1 - W * Wᵀ) = 1 - W * Wᵀ := by
    have hWW : (W * Wᵀ) * (W * Wᵀ) = W * Wᵀ := by
      rw [← Matrix.mul_assoc (W * Wᵀ) W Wᵀ, Matrix.mul_assoc W Wᵀ W, hWtW, Matrix.mul_one]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hWW]; abel
  have hUPU : U * P * Uᵀ = W * Wᵀ := by
    calc
      U * P * Uᵀ = (U * Uᵀ) * (W * Wᵀ) * (U * Uᵀ) := by
        simp only [P, Z, spectralCoord_def, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.mul_assoc]
      _ = W * Wᵀ := by rw [hUUt, Matrix.one_mul, Matrix.mul_one]
  have hgrad_trace : ‖(1 - W * Wᵀ) * (A * W)‖ ^ 2 =
      (Λ * Λ * P).trace - (Λ * P * Λ * P).trace := by
    rw [frobenius_norm_sq_eq_trace]
    have htrans : ((1 - W * Wᵀ) * (A * W))ᵀ * ((1 - W * Wᵀ) * (A * W)) =
        Wᵀ * A * A * W - Wᵀ * A * W * Wᵀ * A * W := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_sub,
        Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_transpose, hAt]
      have hassoc : Wᵀ * A * (1 - W * Wᵀ) * ((1 - W * Wᵀ) * (A * W)) =
          Wᵀ * A * ((1 - W * Wᵀ) * (1 - W * Wᵀ)) * (A * W) := by simp only [Matrix.mul_assoc]
      rw [hassoc, hproj_idem, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
      simp only [Matrix.mul_assoc]
    rw [htrans, Matrix.trace_sub]
    have htr1 : (Wᵀ * A * A * W).trace = (Λ * Λ * P).trace := by
      have h2 : A * A * (W * Wᵀ) = U * (Λ * Λ * P) * Uᵀ := by
        dsimp only [A, Λ]; conv_lhs => rw [hA_eq]
        rw [← hUPU]
        calc
          U * Matrix.diagonal (orderedEigenvalue hA) * Uᵀ *
              (U * Matrix.diagonal (orderedEigenvalue hA) * Uᵀ) * (U * P * Uᵀ)
              = U * Matrix.diagonal (orderedEigenvalue hA) * (Uᵀ * U) *
                  Matrix.diagonal (orderedEigenvalue hA) * (Uᵀ * U) * P * Uᵀ := by
                simp only [Matrix.mul_assoc]
          _ = U * (Matrix.diagonal (orderedEigenvalue hA) *
                Matrix.diagonal (orderedEigenvalue hA) * P) * Uᵀ := by
              rw [hUtU, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      have h1 : Wᵀ * A * A * W = Wᵀ * (A * A * W) := by simp only [Matrix.mul_assoc]
      rw [h1, Matrix.trace_mul_comm Wᵀ, Matrix.mul_assoc (A * A) W Wᵀ, h2,
        Matrix.trace_mul_comm (U * (Λ * Λ * P)) Uᵀ, ← Matrix.mul_assoc Uᵀ U, hUtU, Matrix.one_mul]
    have htr2 : (Wᵀ * A * W * Wᵀ * A * W).trace = (Λ * P * Λ * P).trace := by
      have h2 : A * (W * Wᵀ) * A * (W * Wᵀ) = U * (Λ * P * Λ * P) * Uᵀ := by
        dsimp only [A, Λ]; conv_lhs => rw [hA_eq]
        rw [← hUPU]
        calc
          U * Matrix.diagonal (orderedEigenvalue hA) * Uᵀ * (U * P * Uᵀ) *
              (U * Matrix.diagonal (orderedEigenvalue hA) * Uᵀ) * (U * P * Uᵀ)
              = U * Matrix.diagonal (orderedEigenvalue hA) * (Uᵀ * U) * P * (Uᵀ * U) *
                  Matrix.diagonal (orderedEigenvalue hA) * (Uᵀ * U) * P * Uᵀ := by
                simp only [Matrix.mul_assoc]
          _ = U * (Matrix.diagonal (orderedEigenvalue hA) * P *
                Matrix.diagonal (orderedEigenvalue hA) * P) * Uᵀ := by
              rw [hUtU, Matrix.mul_one, Matrix.mul_one, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
      have h1 : Wᵀ * A * W * Wᵀ * A * W = Wᵀ * (A * (W * Wᵀ) * A * W) := by
        simp only [Matrix.mul_assoc]
      rw [h1, Matrix.trace_mul_comm Wᵀ, Matrix.mul_assoc (A * (W * Wᵀ) * A) W Wᵀ, h2,
        Matrix.trace_mul_comm (U * (Λ * P * Λ * P)) Uᵀ, ← Matrix.mul_assoc Uᵀ U, hUtU,
        Matrix.one_mul]
    rw [htr1, htr2]
  have hcomm_sq : ‖matComm Λ P‖ ^ 2 = 2 * ((Λ * Λ * P).trace - (Λ * P * Λ * P).trace) := by
    rw [frobenius_norm_sq_eq_trace, matComm_def]
    have htrans : (Λ * P - P * Λ)ᵀ * (Λ * P - P * Λ) =
        P * Λ * Λ * P - Λ * P * Λ * P - P * Λ * P * Λ + Λ * P * P * Λ := by
      rw [Matrix.transpose_sub, Matrix.transpose_mul Λ P, Matrix.transpose_mul P Λ, hΛt, hPt,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]; simp only [Matrix.mul_assoc]; abel
    rw [htrans, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub]
    have ht1 : (P * Λ * Λ * P).trace = (Λ * Λ * P).trace := by
      rw [show P * Λ * Λ * P = P * (Λ * Λ * P) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm P (Λ * Λ * P), Matrix.mul_assoc (Λ * Λ) P P, hP_idem]
    have ht2 : (Λ * P * P * Λ).trace = (Λ * Λ * P).trace := by
      rw [show Λ * P * P * Λ = Λ * (P * P) * Λ by simp only [Matrix.mul_assoc], hP_idem,
        Matrix.mul_assoc Λ P Λ, Matrix.trace_mul_comm Λ (P * Λ),
        Matrix.mul_assoc P Λ Λ, Matrix.trace_mul_comm P (Λ * Λ)]
    have ht3 : (P * Λ * P * Λ).trace = (Λ * P * Λ * P).trace := by
      rw [show P * Λ * P * Λ = P * (Λ * P * Λ) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm P (Λ * P * Λ)]
    rw [ht1, ht2, ht3]; ring
  rw [hgrad_sq, hgrad_trace]
  have hhalf : (Λ * Λ * P).trace - (Λ * P * Λ * P).trace = (1 / 2 : ℝ) * ‖matComm Λ P‖ ^ 2 := by
    linarith
  rw [hhalf, frobenius_norm_sq_block_split hkd (matComm Λ P)]
  have hP_entry : ∀ a b : Fin d, P a b = ∑ l : Fin k, Z a l * Z b l := fun a b ↦ by
    simp [P, Matrix.mul_apply, Matrix.transpose_apply]
  have h11 : (Matrix.of fun (i j : Fin k) ↦
      (matComm Λ P) ⟨i.1, Nat.lt_of_lt_of_le i.2 hkd⟩ ⟨j.1, Nat.lt_of_lt_of_le j.2 hkd⟩) =
      matComm (leadingEigendiag k hkd hA) (spectralProjBlock11 hkd U W) := by
    ext i j; dsimp only [Λ]
    rw [Matrix.of_apply, matComm_def, diagonal_mul_sub_mul_diagonal_apply,
      matComm_def, leadingEigendiag_def, diagonal_mul_sub_mul_diagonal_apply]
    simp only [hP_entry, spectralProjBlock11_def, spectralCoordTop_def, Z, spectralCoord_def,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  have h22 : (Matrix.of fun (r s : Fin (d - k)) ↦
      (matComm Λ P) ⟨k + r.1, by omega⟩ ⟨k + s.1, by omega⟩) =
      matComm (tailEigendiag k hkd hA) (spectralProjBlock22 hkd U W) := by
    ext r s; dsimp only [Λ]
    rw [Matrix.of_apply, matComm_def, diagonal_mul_sub_mul_diagonal_apply,
      matComm_def, tailEigendiag_def, diagonal_mul_sub_mul_diagonal_apply]
    simp only [hP_entry, spectralProjBlock22_def, spectralCoordBot_def, Z, spectralCoord_def,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  have h12 : (Matrix.of fun (i : Fin k) (s : Fin (d - k)) ↦
      (matComm Λ P) ⟨i.1, Nat.lt_of_lt_of_le i.2 hkd⟩ ⟨k + s.1, by omega⟩) =
      leadingEigendiag k hkd hA * spectralProjBlock12 hkd U W -
        spectralProjBlock12 hkd U W * tailEigendiag k hkd hA := by
    ext i s; dsimp only [Λ]
    rw [Matrix.of_apply, matComm_def, diagonal_mul_sub_mul_diagonal_apply,
      leadingEigendiag_def, tailEigendiag_def, diagonal_mul_sub_mul_diagonal_apply]
    simp only [hP_entry, spectralProjBlock12_def, spectralCoordTop_def, spectralCoordBot_def,
      Z, spectralCoord_def, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  have hcomm_skew : (matComm Λ P)ᵀ = -matComm Λ P := by
    simp only [matComm_def, Matrix.transpose_sub, Matrix.transpose_mul Λ P,
      Matrix.transpose_mul P Λ, hΛt, hPt]; abel
  have h21_norm : ‖Matrix.of fun (r : Fin (d - k)) (j : Fin k) ↦
      (matComm Λ P) ⟨k + r.1, by omega⟩ ⟨j.1, Nat.lt_of_lt_of_le j.2 hkd⟩‖ ^ 2 =
      ‖leadingEigendiag k hkd hA * spectralProjBlock12 hkd U W -
        spectralProjBlock12 hkd U W * tailEigendiag k hkd hA‖ ^ 2 := by
    have h21_eq : (Matrix.of fun (r : Fin (d - k)) (j : Fin k) ↦
        (matComm Λ P) ⟨k + r.1, by omega⟩ ⟨j.1, Nat.lt_of_lt_of_le j.2 hkd⟩) =
        -(leadingEigendiag k hkd hA * spectralProjBlock12 hkd U W -
          spectralProjBlock12 hkd U W * tailEigendiag k hkd hA)ᵀ := by
      ext r j
      have hskew := congrFun (congrFun hcomm_skew ⟨j.1, Nat.lt_of_lt_of_le j.2 hkd⟩)
        ⟨k + r.1, by omega⟩
      rw [Matrix.transpose_apply, Matrix.neg_apply] at hskew
      have h12_jr := congrFun (congrFun h12 j) r
      simp only [Matrix.of_apply, Matrix.neg_apply, Matrix.transpose_apply] at h12_jr ⊢
      linarith
    rw [h21_eq, norm_neg, frobenius_norm_sq_transpose]
  rw [h11, h22, h12, h21_norm]; ring

end GradientEnergy

/-! ### 3. CS Decomposition and Value-Gap Identity (`lem:value-gap`) -/

section ValueGap

/-- Target-subspace rotated `k × k` block `M̄_k` in Lemma 2, covering
both `k ≤ d - k` (top-`k` compression of `Q₂ᵀ Λ̄_{d-k} Q₂`) and `d - k < k`
(`diag(λ_{k+1} I_{2k-d}, Q₂ᵀ Λ̄_{d-k} Q₂)`). -/
noncomputable def csTargetMiddleMatrix {d : ℕ} (k : ℕ) (hkd : k ≤ d)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    (Q₂ : Matrix (Fin (d - k)) (Fin (d - k)) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  if k ≤ d - k then
    (Matrix.of fun (i : Fin k) (r : Fin (d - k)) ↦ if i.1 = r.1 then (1 : ℝ) else 0) *
      (Q₂ᵀ * tailEigendiag k hkd hA * Q₂) *
      (Matrix.of fun (r : Fin (d - k)) (j : Fin k) ↦ if r.1 = j.1 then (1 : ℝ) else 0)
  else
    Matrix.of fun (i₁ i₂ : Fin k) ↦
      if h₁ : i₁.1 < 2 * k - d then
        if i₁ = i₂ then (if hk : k < d then orderedEigenvalue hA ⟨k, hk⟩ else 0) else 0
      else if h₂ : i₂.1 < 2 * k - d then 0
      else (Q₂ᵀ * tailEigendiag k hkd hA * Q₂)
        ⟨i₁.1 - (2 * k - d), by omega⟩ ⟨i₂.1 - (2 * k - d), by omega⟩

/-- Definitional expansion of `csTargetMiddleMatrix`. -/
theorem csTargetMiddleMatrix_def {d : ℕ} (k : ℕ) (hkd : k ≤ d)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    (Q₂ : Matrix (Fin (d - k)) (Fin (d - k)) ℝ) :
    csTargetMiddleMatrix k hkd hA Q₂ =
      if k ≤ d - k then
        (Matrix.of fun (i : Fin k) (r : Fin (d - k)) ↦ if i.1 = r.1 then (1 : ℝ) else 0) *
          (Q₂ᵀ * tailEigendiag k hkd hA * Q₂) *
          (Matrix.of fun (r : Fin (d - k)) (j : Fin k) ↦ if r.1 = j.1 then (1 : ℝ) else 0)
      else
        Matrix.of fun (i₁ i₂ : Fin k) ↦
          if h₁ : i₁.1 < 2 * k - d then
            if i₁ = i₂ then (if hk : k < d then orderedEigenvalue hA ⟨k, hk⟩ else 0) else 0
          else if h₂ : i₂.1 < 2 * k - d then 0
          else (Q₂ᵀ * tailEigendiag k hkd hA * Q₂)
            ⟨i₁.1 - (2 * k - d), by omega⟩ ⟨i₂.1 - (2 * k - d), by omega⟩ := by
  rfl

private lemma spectralCoordTop_eq_transpose_mul {d k : ℕ} (hkd : k ≤ d)
    (U : Matrix (Fin d) (Fin d) ℝ) (W : Matrix (Fin d) (Fin k) ℝ) :
    spectralCoordTop hkd U W = (leadingEigenspaceBasis k hkd U)ᵀ * W := by
  ext i j
  simp [spectralCoordTop_def, leadingEigenspaceBasis_def, Matrix.mul_apply,
    Matrix.transpose_apply]

private lemma spectralCoord_gram_eq_one {d k : ℕ} (hkd : k ≤ d)
    {U : Matrix (Fin d) (Fin d) ℝ} (hUUt : U * Uᵀ = 1)
    {W : Matrix (Fin d) (Fin k) ℝ} (hWtW : Wᵀ * W = 1) :
    (spectralCoordTop hkd U W)ᵀ * spectralCoordTop hkd U W +
      (spectralCoordBot hkd U W)ᵀ * spectralCoordBot hkd U W = 1 := by
  ext i j
  have hZ : (Uᵀ * W)ᵀ * (Uᵀ * W) = 1 := by
    calc
      (Uᵀ * W)ᵀ * (Uᵀ * W) = Wᵀ * (U * Uᵀ) * W := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUUt, Matrix.mul_one, hWtW]
  have h := congrFun (congrFun hZ i) j
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, ← h, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, spectralCoordTop_def, spectralCoordBot_def, Matrix.of_apply]
  exact (sum_fin_split hkd fun r : Fin d ↦ (Uᵀ * W) r i * (Uᵀ * W) r j).symm

private lemma principalAngle_leadingEigenspaceBasis_eq_arccos_singularValue {d k : ℕ}
    (hkd : k ≤ d) (U : Matrix (Fin d) (Fin d) ℝ) (W : Matrix (Fin d) (Fin k) ℝ) (i : Fin k) :
    Matrix.principalAngle W (leadingEigenspaceBasis k hkd U) i =
      Real.arccos ((spectralCoordTop hkd U W).singularValue i) := by
  rw [Matrix.principalAngle_comm, Matrix.principalAngle_def, ← spectralCoordTop_eq_transpose_mul]

private lemma trace_transpose_mul_diagonal_mul {m k : ℕ} (v : Fin m → ℝ)
    (X : Matrix (Fin m) (Fin k) ℝ) :
    (Xᵀ * Matrix.diagonal v * X).trace = ∑ j : Fin k, ∑ r : Fin m, v r * X r j ^ 2 := by
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_eq_single r (fun _ _ hne ↦ by simp [hne])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [ite_true]; ring

private lemma leadingEigendiag_conj_diag_bounds {d k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    {Q₁ : Matrix (Fin k) (Fin k) ℝ} (hQ₁t : Q₁ᵀ * Q₁ = 1) (i : Fin k) :
    orderedEigenvalue hA ⟨k - 1, by omega⟩ ≤ (Q₁ᵀ * leadingEigendiag k hkd hA * Q₁) i i ∧
      (Q₁ᵀ * leadingEigendiag k hkd hA * Q₁) i i ≤ orderedEigenvalue hA ⟨0, by omega⟩ := by
  have hMk_diag : (Q₁ᵀ * leadingEigendiag k hkd hA * Q₁) i i =
      ∑ a : Fin k, Q₁ a i ^ 2 * orderedEigenvalue hA ⟨a.1, Nat.lt_of_lt_of_le a.2 hkd⟩ := by
    simp only [leadingEigendiag_def, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.diagonal_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single a (fun _ _ hne ↦ by simp [hne])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [ite_true]; ring
  have hQ₁_col : ∑ a : Fin k, Q₁ a i ^ 2 = 1 := by
    simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using congrFun (congrFun hQ₁t i) i
  rw [hMk_diag]
  refine ⟨?_, ?_⟩
  · have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left (orderedEigenvalue_antitone hA (Fin.mk_le_mk.mpr (by omega) :
        (⟨a.1, Nat.lt_of_lt_of_le a.2 hkd⟩ : Fin d) ≤ ⟨k - 1, by omega⟩)) (sq_nonneg (Q₁ a i))
    rwa [← Finset.sum_mul, hQ₁_col, one_mul] at hsum
  · have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left (orderedEigenvalue_antitone hA (Fin.mk_le_mk.mpr (Nat.zero_le _) :
        (⟨0, by omega⟩ : Fin d) ≤ ⟨a.1, Nat.lt_of_lt_of_le a.2 hkd⟩)) (sq_nonneg (Q₁ a i))
    rwa [← Finset.sum_mul, hQ₁_col, one_mul] at hsum

private lemma tailEigendiag_conj_diag_bounds {d k : ℕ} (hklt : k < d)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    {Q₂ : Matrix (Fin (d - k)) (Fin (d - k)) ℝ} (hQ₂t : Q₂ᵀ * Q₂ = 1) (r : Fin (d - k)) :
    orderedEigenvalue hA ⟨d - 1, by omega⟩ ≤
        (Q₂ᵀ * tailEigendiag k (le_of_lt hklt) hA * Q₂) r r ∧
      (Q₂ᵀ * tailEigendiag k (le_of_lt hklt) hA * Q₂) r r ≤
        orderedEigenvalue hA ⟨k, hklt⟩ := by
  have hMbar_diag : (Q₂ᵀ * tailEigendiag k (le_of_lt hklt) hA * Q₂) r r =
      ∑ b : Fin (d - k), Q₂ b r ^ 2 * orderedEigenvalue hA ⟨k + b.1, by omega⟩ := by
    simp only [tailEigendiag_def, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_eq_single b (fun _ _ hne ↦ by simp [hne])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [ite_true]; ring
  have hQ₂_col : ∑ b : Fin (d - k), Q₂ b r ^ 2 = 1 := by
    simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using congrFun (congrFun hQ₂t r) r
  rw [hMbar_diag]
  refine ⟨?_, ?_⟩
  · have hsum := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left (orderedEigenvalue_antitone hA (Fin.mk_le_mk.mpr (by omega) :
        (⟨k + b.1, by omega⟩ : Fin d) ≤ ⟨d - 1, by omega⟩)) (sq_nonneg (Q₂ b r))
    rwa [← Finset.sum_mul, hQ₂_col, one_mul] at hsum
  · have hsum := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left
        (orderedEigenvalue_antitone hA (Fin.mk_le_mk.mpr (Nat.le_add_right k b.1) :
          (⟨k, hklt⟩ : Fin d) ≤ ⟨k + b.1, by omega⟩)) (sq_nonneg (Q₂ b r))
    rwa [← Finset.sum_mul, hQ₂_col, one_mul] at hsum

private lemma optObjValue_eq_neg_trace_mul_cs {d k : ℕ} (hkd : k ≤ d)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    {Q₁ C S : Matrix (Fin k) (Fin k) ℝ} (hQ₁ : Q₁ * Q₁ᵀ = 1) (hCS : C * C + S * S = 1) :
    let M_k := Q₁ᵀ * leadingEigendiag k hkd hA * Q₁
    optObjValue k hkd hA = -(M_k * (C * C)).trace - (M_k * (S * S)).trace := by
  intro M_k
  rw [optObjValue_eq_neg_sum_orderedEigenvalue]
  have htr_Mk : M_k.trace =
      ∑ i : Fin k, orderedEigenvalue hA ⟨i.1, Nat.lt_of_lt_of_le i.2 hkd⟩ := by
    dsimp only [M_k]
    rw [Matrix.mul_assoc Q₁ᵀ (leadingEigendiag k hkd hA) Q₁, Matrix.trace_mul_comm Q₁ᵀ,
      Matrix.mul_assoc (leadingEigendiag k hkd hA) Q₁ Q₁ᵀ, hQ₁, Matrix.mul_one,
      leadingEigendiag_def, Matrix.trace_diagonal]
  conv_lhs => rw [← htr_Mk, ← Matrix.mul_one M_k, ← hCS, Matrix.mul_add, Matrix.trace_add]
  ring

private lemma trace_top_cs_eq {d k : ℕ} (hkd : k ≤ d)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    {Z₁ Q₁ R : Matrix (Fin k) (Fin k) ℝ} {θ : Fin k → ℝ}
    (hRt : Rᵀ * R = 1)
    (hZ₁ : Z₁ = Q₁ * Matrix.diagonal (fun i : Fin k ↦ Real.cos (θ i)) * Rᵀ) :
    let C := Matrix.diagonal fun i : Fin k ↦ Real.cos (θ i)
    let M_k := Q₁ᵀ * leadingEigendiag k hkd hA * Q₁
    (Z₁ᵀ * leadingEigendiag k hkd hA * Z₁).trace = (M_k * (C * C)).trace := by
  intro C M_k
  rw [hZ₁]
  have h1 : (Q₁ * C * Rᵀ)ᵀ * leadingEigendiag k hkd hA * (Q₁ * C * Rᵀ) =
      (R * (C * M_k * C)) * Rᵀ := by
    simp only [M_k, C, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_comm (R * (C * M_k * C)) Rᵀ, ← Matrix.mul_assoc Rᵀ R, hRt,
    Matrix.one_mul, Matrix.mul_assoc C M_k C, Matrix.trace_mul_comm C (M_k * C),
    ← Matrix.mul_assoc M_k C C]

private lemma trace_bot_cs_eq {m k : ℕ}
    {D Q₂ : Matrix (Fin m) (Fin m) ℝ} {E : Matrix (Fin m) (Fin k) ℝ}
    {S R : Matrix (Fin k) (Fin k) ℝ} (hSt : Sᵀ = S) (hRt : Rᵀ * R = 1) :
    ((Q₂ * (E * S) * Rᵀ)ᵀ * D * (Q₂ * (E * S) * Rᵀ)).trace =
      ((Eᵀ * (Q₂ᵀ * D * Q₂) * E) * (S * S)).trace := by
  have h1 : (Q₂ * (E * S) * Rᵀ)ᵀ * D * (Q₂ * (E * S) * Rᵀ) =
      (R * (S * ((Eᵀ * (Q₂ᵀ * D * Q₂) * E) * S))) * Rᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hSt, Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_comm (R * (S * ((Eᵀ * (Q₂ᵀ * D * Q₂) * E) * S))) Rᵀ,
    ← Matrix.mul_assoc Rᵀ R, hRt, Matrix.one_mul,
    Matrix.trace_mul_comm S ((Eᵀ * (Q₂ᵀ * D * Q₂) * E) * S),
    Matrix.mul_assoc (Eᵀ * (Q₂ᵀ * D * Q₂) * E) S S]

private lemma trace_projBlock12_left_right {k m : ℕ}
    {A₁ Q₁ C S : Matrix (Fin k) (Fin k) ℝ} {A₂ Q₂ : Matrix (Fin m) (Fin m) ℝ}
    {E : Matrix (Fin k) (Fin m) ℝ} {P₁₂ : Matrix (Fin k) (Fin m) ℝ}
    (hP₁₂ : P₁₂ = Q₁ * C * S * E * Q₂ᵀ)
    (hCt : Cᵀ = C) (hSt : Sᵀ = S) (hQ₁t : Q₁ᵀ * Q₁ = 1) (hQ₂t : Q₂ᵀ * Q₂ = 1)
    (hE_cancel : E * Eᵀ * (S * C) = S * C) :
    (A₁ * (P₁₂ * P₁₂ᵀ)).trace = ((Q₁ᵀ * A₁ * Q₁) * (C * (S * S) * C)).trace ∧
    (A₂ * (P₁₂ᵀ * P₁₂)).trace = ((E * (Q₂ᵀ * A₂ * Q₂) * Eᵀ) * (S * (C * C) * S)).trace := by
  refine ⟨?_, ?_⟩
  · have h1 : A₁ * (P₁₂ * P₁₂ᵀ) = (A₁ * Q₁) * ((C * (S * S) * C) * Q₁ᵀ) := by
      rw [hP₁₂]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hCt, hSt, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q₂ᵀ Q₂, hQ₂t, Matrix.one_mul, ← Matrix.mul_assoc E Eᵀ,
        ← Matrix.mul_assoc (E * Eᵀ) S (C * Q₁ᵀ), ← Matrix.mul_assoc (E * Eᵀ * S) C Q₁ᵀ,
        Matrix.mul_assoc (E * Eᵀ) S C, hE_cancel]
      simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm (A₁ * Q₁), Matrix.mul_assoc (C * (S * S) * C) Q₁ᵀ (A₁ * Q₁),
      Matrix.trace_mul_comm (C * (S * S) * C), ← Matrix.mul_assoc Q₁ᵀ]
  · have h1 : A₂ * (P₁₂ᵀ * P₁₂) = (A₂ * Q₂ * Eᵀ) * ((S * (C * C) * S) * E * Q₂ᵀ) := by
      rw [hP₁₂]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hCt, hSt, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q₁ᵀ Q₁, hQ₁t, Matrix.one_mul]
    rw [h1, Matrix.trace_mul_comm (A₂ * Q₂ * Eᵀ)]
    have h2 : ((S * (C * C) * S) * E * Q₂ᵀ) * (A₂ * Q₂ * Eᵀ) =
        (S * (C * C) * S) * (E * (Q₂ᵀ * A₂ * Q₂) * Eᵀ) := by simp only [Matrix.mul_assoc]
    rw [h2, Matrix.trace_mul_comm (S * (C * C) * S)]

private lemma isDiag_mul {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ i j, i ≠ j → A i j = 0) (hB : ∀ i j, i ≠ j → B i j = 0) :
    ∀ i j, i ≠ j → (A * B) i j = 0 := fun i j hij ↦ by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  by_cases hix : i = x
  · subst hix; simp [hB i j hij]
  · simp [hA i x hix]

/-- **CS decomposition and value-gap identity**: for `W ∈ St(d, k)` and
`W* = leadingEigenspaceBasis k hkd U`, there exist orthogonal matrices `Q₁, R ∈ O(k)` and
`Q₂ ∈ O(d - k)` yielding the case-split CS decomposition of `Z = Uᵀ W` (`d - k ≥ k` and
`d - k < k`), the exact value-gap identity `F(W) - F* = tr((M_k - M̄_k) S^2)`, the diagonal
eigengap/spread sandwich `δ ≤ (M_k - M̄_k)_{ii} ≤ ν`, and the off-diagonal commutator trace
identity `tr(Λ_k P_{12} P_{12}ᵀ) - tr(Λ̄_{d-k} P_{12}ᵀ P_{12}) = tr((M_k - M̄_k) C^2 S^2)`. -/
theorem exists_csDecomposition_value_gap {d k n : ℕ} (hkd : k ≤ d)
    {A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hA : (avgMatrix A_comp).IsHermitian)
    {U : Matrix (Fin d) (Fin d) ℝ} (hU : IsOrderedEigenbasis (avgMatrix A_comp) hA U)
    {W : Matrix (Fin d) (Fin k) ℝ} (hW : W ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k)) :
    let W_star := leadingEigenspaceBasis k hkd U
    let θ : Fin k → ℝ := fun i ↦ Matrix.principalAngle W W_star i
    ∃ (Q₁ R : Matrix (Fin k) (Fin k) ℝ) (Q₂ : Matrix (Fin (d - k)) (Fin (d - k)) ℝ),
      Q₁ᵀ * Q₁ = 1 ∧ Q₁ * Q₁ᵀ = 1 ∧
      Q₂ᵀ * Q₂ = 1 ∧ Q₂ * Q₂ᵀ = 1 ∧
      Rᵀ * R = 1 ∧ R * Rᵀ = 1 ∧
      spectralCoordTop hkd U W = Q₁ * Matrix.diagonal (fun i : Fin k ↦ Real.cos (θ i)) * Rᵀ ∧
      (k ≤ d - k →
        spectralCoordBot hkd U W =
          Q₂ * (Matrix.of fun (r : Fin (d - k)) (j : Fin k) ↦
            if r.1 = j.1 then Real.sin (θ j) else 0) * Rᵀ) ∧
      (d - k < k →
        (∀ i : Fin k, i.1 < 2 * k - d → θ i = 0) ∧
        spectralCoordBot hkd U W =
          Q₂ * (Matrix.of fun (r : Fin (d - k)) (j : Fin k) ↦
            if j.1 = (2 * k - d) + r.1 then Real.sin (θ j) else 0) * Rᵀ) ∧
      let M_k := Q₁ᵀ * leadingEigendiag k hkd hA * Q₁
      let M_bar_k := csTargetMiddleMatrix k hkd hA Q₂
      totalObj A_comp W - optObjValue k hkd hA =
        ((M_k - M_bar_k) * Matrix.diagonal (fun i : Fin k ↦ Real.sin (θ i) ^ 2)).trace ∧
      (∀ (hk1 : 1 ≤ k) (hklt : k < d) (i : Fin k),
        eigengap k hk1 hklt hA ≤ (M_k - M_bar_k) i i ∧
          (M_k - M_bar_k) i i ≤ spectralSpread (by omega) hA) ∧
      ((leadingEigendiag k hkd hA *
          (spectralProjBlock12 hkd U W * (spectralProjBlock12 hkd U W)ᵀ)).trace -
        (tailEigendiag k hkd hA *
          ((spectralProjBlock12 hkd U W)ᵀ * spectralProjBlock12 hkd U W)).trace =
        ((M_k - M_bar_k) *
          Matrix.diagonal (fun i : Fin k ↦ Real.cos (θ i) ^ 2 * Real.sin (θ i) ^ 2)).trace) := by
  intro W_star θ
  rcases hU with ⟨_, hUUt, hA_eq⟩
  have hWtW : Wᵀ * W = 1 := Matrix.isOrthonormalCols_iff.mp hW
  let Z₁ := spectralCoordTop hkd U W
  let Z₂ := spectralCoordBot hkd U W
  have hGram : Z₁ᵀ * Z₁ + Z₂ᵀ * Z₂ = 1 := spectralCoord_gram_eq_one hkd hUUt hWtW
  have hθ_eq : ∀ i : Fin k, θ i = Real.arccos (Z₁.singularValue i) := fun i ↦
    principalAngle_leadingEigenspaceBasis_eq_arccos_singularValue hkd U W i
  have hobj_split : totalObj A_comp W =
      -(Z₁ᵀ * leadingEigendiag k hkd hA * Z₁).trace -
      (Z₂ᵀ * tailEigendiag k hkd hA * Z₂).trace := by
    rw [totalObj_def]
    conv_lhs => rw [hA_eq]
    have hassoc : Wᵀ * (U * Matrix.diagonal (orderedEigenvalue hA) * Uᵀ) * W =
        (Uᵀ * W)ᵀ * Matrix.diagonal (orderedEigenvalue hA) * (Uᵀ * W) := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]; simp only [Matrix.mul_assoc]
    rw [hassoc, trace_transpose_mul_diagonal_mul, leadingEigendiag_def,
      trace_transpose_mul_diagonal_mul, tailEigendiag_def, trace_transpose_mul_diagonal_mul,
      ← neg_add', ← Finset.sum_add_distrib, ← neg_inj, neg_neg, neg_neg]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sum_fin_split hkd (fun r : Fin d ↦ orderedEigenvalue hA r * (Uᵀ * W) r j ^ 2)]
    simp only [Z₁, Z₂, spectralCoordTop_def, spectralCoordBot_def, Matrix.of_apply]
  let C : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal fun i : Fin k ↦ Real.cos (θ i)
  let S : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal fun i : Fin k ↦ Real.sin (θ i)
  have hCS_id : C * C + S * S = 1 := by
    ext i j; by_cases hij : i = j
    · subst hij
      simp only [C, S, Matrix.add_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.one_apply_eq]
      rw [Finset.sum_eq_single i (fun _ _ hne ↦ by simp [hne])
          (fun h ↦ absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single i (fun _ _ hne ↦ by simp [hne])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
      simpa only [ite_true, ← sq] using Real.cos_sq_add_sin_sq (θ i)
    · simp [C, S, hij]
  have hS_sq : Matrix.diagonal (fun i : Fin k ↦ Real.sin (θ i) ^ 2) = S * S := by
    ext i j; by_cases hij : i = j <;> simp [S, hij, sq]
  have hdiag_cs : C * (S * S) * C =
      Matrix.diagonal (fun i : Fin k ↦ Real.cos (θ i) ^ 2 * Real.sin (θ i) ^ 2) := by
    ext i j; by_cases hij : i = j <;> simp [C, S, hij, sq]; ring
  have hdiag_sc : S * (C * C) * S =
      Matrix.diagonal (fun i : Fin k ↦ Real.cos (θ i) ^ 2 * Real.sin (θ i) ^ 2) := by
    ext i j; by_cases hij : i = j <;> simp [C, S, hij, sq]; ring
  have hCt : Cᵀ = C := Matrix.diagonal_transpose _
  have hSt : Sᵀ = S := Matrix.diagonal_transpose _
  by_cases hkm : k ≤ d - k
  · obtain ⟨Q₁, R, Q₂, hQ₁t, hQ₁, hQ₂t, hQ₂, hRt, hR, hZ₁, hZ₂⟩ :=
      Matrix.exists_csDecomposition_of_le hkm Z₁ Z₂ hGram
    have hZ₁' : Z₁ = Q₁ * C * Rᵀ := by simpa only [C, hθ_eq] using hZ₁
    have hZ₂' : Z₂ = Q₂ * (Matrix.of fun (r : Fin (d - k)) (j : Fin k) ↦
        if r.1 = j.1 then Real.sin (θ j) else 0) * Rᵀ := by simpa only [hθ_eq] using hZ₂
    let I_row : Matrix (Fin k) (Fin (d - k)) ℝ :=
      Matrix.of fun (i : Fin k) (r : Fin (d - k)) ↦ if i.1 = r.1 then 1 else 0
    have hS_row : (Matrix.of fun (r : Fin (d - k)) (j : Fin k) ↦
        if r.1 = j.1 then Real.sin (θ j) else 0) = I_rowᵀ * S := by
      ext r j
      simp only [Matrix.of_apply, I_row, S, Matrix.mul_diagonal, Matrix.transpose_apply]
      by_cases hrj : r.1 = j.1
      · simp [hrj]
      · have hjr : j.1 ≠ r.1 := fun h ↦ hrj h.symm
        simp [hrj, hjr]
    have hcs_eq : csTargetMiddleMatrix k hkd hA Q₂ =
        I_row * (Q₂ᵀ * tailEigendiag k hkd hA * Q₂) * I_rowᵀ := by
      rw [csTargetMiddleMatrix_def, ite_eq_left hkm]
      congr 1; ext r j; simp [I_row, eq_comm]
    refine ⟨Q₁, R, Q₂, hQ₁t, hQ₁, hQ₂t, hQ₂, hRt, hR, hZ₁', fun _ ↦ hZ₂',
      fun hlt ↦ absurd hkm (not_le.mpr hlt), ?_, ?_, ?_⟩
    · have htrZ₁ := trace_top_cs_eq hkd hA hRt hZ₁'
      have htrZ₂ : (Z₂ᵀ * tailEigendiag k hkd hA * Z₂).trace =
          (csTargetMiddleMatrix k hkd hA Q₂ * (S * S)).trace := by
        rw [hZ₂', hS_row, trace_bot_cs_eq hSt hRt, hcs_eq, Matrix.transpose_transpose]
      have hopt := optObjValue_eq_neg_trace_mul_cs hkd hA hQ₁ hCS_id
      dsimp only at htrZ₁ hopt
      rw [hobj_split, htrZ₁, htrZ₂, hopt, hS_sq, Matrix.sub_mul, Matrix.trace_sub]; ring
    · intro hk1 hklt i
      have hMk_b := leadingEigendiag_conj_diag_bounds hk1 hkd hA hQ₁t i
      let r₀ : Fin (d - k) := ⟨i.1, Nat.lt_of_lt_of_le i.2 hkm⟩
      have hMbar_entry : csTargetMiddleMatrix k hkd hA Q₂ i i =
          (Q₂ᵀ * tailEigendiag k (le_of_lt hklt) hA * Q₂) r₀ r₀ := by
        rw [hcs_eq]
        simp only [I_row, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
        rw [Finset.sum_eq_single r₀ (fun r _ hne ↦ by
              simp [show i.1 ≠ r.1 from fun h ↦ hne (Fin.ext h.symm)])
            (fun h ↦ absurd (Finset.mem_univ _) h),
          Finset.sum_eq_single r₀ (fun x _ hx ↦ by
              simp [show i.1 ≠ x.1 from fun h ↦ hx (Fin.ext h.symm)])
            (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp [r₀]
      have hMbar_b := tailEigendiag_conj_diag_bounds hklt hA hQ₂t r₀
      rw [Matrix.sub_apply, hMbar_entry, eigengap_eq_sub_orderedEigenvalue,
        spectralSpread_eq_sub_orderedEigenvalue]
      exact ⟨by linarith [hMk_b.1, hMbar_b.2], by linarith [hMk_b.2, hMbar_b.1]⟩
    · have hI_row_orth : I_row * I_rowᵀ = 1 := by
        ext i j
        simp only [I_row, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
        by_cases hij : i = j
        · subst hij
          let r₀ : Fin (d - k) := ⟨i.1, Nat.lt_of_lt_of_le i.2 hkm⟩
          rw [Finset.sum_eq_single r₀ (fun r _ hne ↦ by
              simp [show i.1 ≠ r.1 from fun h ↦ hne (Fin.ext h.symm)])
            (fun h ↦ absurd (Finset.mem_univ _) h)]
          simp [r₀]
        · simp only [Matrix.one_apply_ne hij]
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          by_cases hir : i.1 = r.1
          · simp [hir, show j.1 ≠ r.1 from fun h ↦ hij (Fin.ext (hir.trans h.symm))]
          · simp [hir]
      have hP12 : spectralProjBlock12 hkd U W = Q₁ * C * S * I_row * Q₂ᵀ := by
        rw [spectralProjBlock12_def]; change Z₁ * Z₂ᵀ = Q₁ * C * S * I_row * Q₂ᵀ
        rw [hZ₁', hZ₂', hS_row]
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hSt, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Rᵀ R, hRt, Matrix.one_mul]
      obtain ⟨htr1, htr2⟩ := trace_projBlock12_left_right
        (A₁ := leadingEigendiag k hkd hA) (A₂ := tailEigendiag k hkd hA)
        hP12 hCt hSt hQ₁t hQ₂t (by rw [hI_row_orth, Matrix.one_mul])
      rw [htr1, htr2, ← hcs_eq, hdiag_cs, hdiag_sc, Matrix.sub_mul, Matrix.trace_sub]
  · have hmk : d - k < k := not_le.mp hkm
    obtain ⟨hfirst_sv, Q₁, R, Q₂, hQ₁t, hQ₁, hQ₂t, hQ₂, hRt, hR, hZ₁, hZ₂⟩ :=
      Matrix.exists_csDecomposition_of_lt hmk Z₁ Z₂ hGram
    have hfirst : ∀ i : Fin k, i.1 < 2 * k - d → θ i = 0 := fun i hi ↦ by
      rw [hθ_eq i]; exact (hfirst_sv i (by omega)).2
    have hZ₁' : Z₁ = Q₁ * C * Rᵀ := by simpa only [C, hθ_eq] using hZ₁
    have hZ₂' : Z₂ = Q₂ * (Matrix.of fun (r : Fin (d - k)) (j : Fin k) ↦
        if j.1 = (2 * k - d) + r.1 then Real.sin (θ j) else 0) * Rᵀ := by
      simpa only [hθ_eq, show k - (d - k) = 2 * k - d by omega] using hZ₂
    let J_col : Matrix (Fin (d - k)) (Fin k) ℝ :=
      Matrix.of fun (r : Fin (d - k)) (j : Fin k) ↦ if j.1 = (2 * k - d) + r.1 then 1 else 0
    have hS_col : (Matrix.of fun (r : Fin (d - k)) (j : Fin k) ↦
        if j.1 = (2 * k - d) + r.1 then Real.sin (θ j) else 0) = J_col * S := by
      ext r j; simp only [Matrix.of_apply, J_col, S, Matrix.mul_diagonal]
      by_cases hjr : j.1 = (2 * k - d) + r.1 <;> simp [hjr]
    have hJ_S : J_colᵀ * (J_col * S) = S := by
      ext i j
      simp only [J_col, S, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij
        by_cases hi : i.1 < 2 * k - d
        · simp [hfirst i hi]
        · let r₀ : Fin (d - k) := ⟨i.1 - (2 * k - d), by omega⟩
          rw [Finset.sum_eq_single r₀ (fun r _ hne ↦ by
              have : i.1 ≠ (2 * k - d) + r.1 := fun h ↦ hne (Fin.ext (by dsimp [r₀]; omega))
              simp [this])
            (fun h ↦ absurd (Finset.mem_univ _) h)]
          simp [show i.1 = (2 * k - d) + r₀.1 by dsimp [r₀]; omega]
      · simp only [hij, ite_false]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        by_cases hir : i.1 = (2 * k - d) + r.1
        · simp [hir, show j.1 ≠ (2 * k - d) + r.1 from fun h ↦ hij (Fin.ext (hir.trans h.symm))]
        · simp [hir]
    have hcs_neg : csTargetMiddleMatrix k hkd hA Q₂ =
        Matrix.of fun (i₁ i₂ : Fin k) ↦
          if h₁ : i₁.1 < 2 * k - d then
            if i₁ = i₂ then (if hk : k < d then orderedEigenvalue hA ⟨k, hk⟩ else 0) else 0
          else if h₂ : i₂.1 < 2 * k - d then 0
          else (Q₂ᵀ * tailEigendiag k hkd hA * Q₂)
            ⟨i₁.1 - (2 * k - d), by omega⟩ ⟨i₂.1 - (2 * k - d), by omega⟩ := by
      rw [csTargetMiddleMatrix_def, ite_eq_right hkm]
    have hMbar_mul_S : ∀ (D : Matrix (Fin k) (Fin k) ℝ),
        (∀ i : Fin k, i.1 < 2 * k - d → D i i = 0) →
        (∀ i j : Fin k, i ≠ j → D i j = 0) →
        (J_colᵀ * (Q₂ᵀ * tailEigendiag k hkd hA * Q₂) * J_col) * D =
          csTargetMiddleMatrix k hkd hA Q₂ * D := by
      intro D hD0 hDdiag
      rw [hcs_neg]
      ext i₁ i₂
      simp only [Matrix.mul_apply, Matrix.of_apply]
      by_cases hi₂ : i₂.1 < 2 * k - d
      · have hzero : ∀ j : Fin k, D j i₂ = 0 := fun j ↦ by
          by_cases hji : j = i₂
          · rw [hji]; exact hD0 i₂ hi₂
          · exact hDdiag j i₂ hji
        simp [hzero]
      · rw [Finset.sum_eq_single i₂ (fun j _ hne ↦ by simp [hDdiag j i₂ hne])
            (fun h ↦ absurd (Finset.mem_univ _) h),
          Finset.sum_eq_single i₂ (fun j _ hne ↦ by simp [hDdiag j i₂ hne])
            (fun h ↦ absurd (Finset.mem_univ _) h)]
        congr 1
        by_cases hi₁ : i₁.1 < 2 * k - d
        · have hne12 : i₁ ≠ i₂ := fun h ↦ hi₂ (h ▸ hi₁)
          simp only [dite_true, hi₁, ite_false, hne12, J_col, Matrix.transpose_apply,
            Matrix.of_apply]
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          have hsum0 : (∑ c : Fin (d - k),
              (if i₁.1 = (2 * k - d) + c.1 then (1 : ℝ) else 0) *
                ∑ x : Fin (d - k), (∑ y : Fin (d - k),
                  Q₂ y c * tailEigendiag k hkd hA y x) * Q₂ x r) = 0 :=
            Finset.sum_eq_zero fun c _ ↦ by simp [show i₁.1 ≠ (2 * k - d) + c.1 by omega]
          rw [hsum0, zero_mul]
        · simp only [dite_false, hi₁, hi₂, J_col, Matrix.transpose_apply, Matrix.of_apply]
          let r₁ : Fin (d - k) := ⟨i₁.1 - (2 * k - d), by omega⟩
          let r₂ : Fin (d - k) := ⟨i₂.1 - (2 * k - d), by omega⟩
          rw [Finset.sum_eq_single r₂ (fun r _ hne ↦ by
              have : i₂.1 ≠ (2 * k - d) + r.1 := fun h ↦ hne (Fin.ext (by dsimp [r₂]; omega))
              simp [this])
            (fun h ↦ absurd (Finset.mem_univ _) h),
            Finset.sum_eq_single r₁ (fun c _ hne ↦ by
              have : i₁.1 ≠ (2 * k - d) + c.1 := fun h ↦ hne (Fin.ext (by dsimp [r₁]; omega))
              simp [this])
            (fun h ↦ absurd (Finset.mem_univ _) h)]
          have hr₁ : i₁.1 = (2 * k - d) + r₁.1 := by dsimp [r₁]; omega
          have hr₂ : i₂.1 = (2 * k - d) + r₂.1 := by dsimp [r₂]; omega
          simp only [hr₁, hr₂, Nat.add_sub_cancel_left, ↓reduceIte, one_mul, mul_one]
    refine ⟨Q₁, R, Q₂, hQ₁t, hQ₁, hQ₂t, hQ₂, hRt, hR, hZ₁',
      fun hle ↦ absurd hle (not_le.mpr hmk), fun _ ↦ ⟨hfirst, hZ₂'⟩, ?_, ?_, ?_⟩
    · have htrZ₁ := trace_top_cs_eq hkd hA hRt hZ₁'
      have htrZ₂ : (Z₂ᵀ * tailEigendiag k hkd hA * Z₂).trace =
          (csTargetMiddleMatrix k hkd hA Q₂ * (S * S)).trace := by
        rw [hZ₂', hS_col, trace_bot_cs_eq hSt hRt]
        exact congrArg Matrix.trace (hMbar_mul_S (S * S)
          (fun i hi ↦ by simp [S, hfirst i hi]) (fun i j hij ↦ by simp [S, hij]))
      have hopt := optObjValue_eq_neg_trace_mul_cs hkd hA hQ₁ hCS_id
      dsimp only at htrZ₁ hopt
      rw [hobj_split, htrZ₁, htrZ₂, hopt, hS_sq, Matrix.sub_mul, Matrix.trace_sub]; ring
    · intro hk1 hklt i
      have hMk_b := leadingEigendiag_conj_diag_bounds hk1 hkd hA hQ₁t i
      have hMbar_bounds : orderedEigenvalue hA ⟨d - 1, by omega⟩ ≤
          csTargetMiddleMatrix k hkd hA Q₂ i i ∧
          csTargetMiddleMatrix k hkd hA Q₂ i i ≤ orderedEigenvalue hA ⟨k, hklt⟩ := by
        rw [hcs_neg]
        by_cases hi : i.1 < 2 * k - d
        · simp only [Matrix.of_apply, dite_true, hi, ite_true, dite_eq_left hklt]
          exact ⟨orderedEigenvalue_antitone hA (Fin.mk_le_mk.mpr (by omega)), le_rfl⟩
        · simp only [Matrix.of_apply, dite_false, hi]
          exact tailEigendiag_conj_diag_bounds hklt hA hQ₂t ⟨i.1 - (2 * k - d), by omega⟩
      rw [Matrix.sub_apply, eigengap_eq_sub_orderedEigenvalue,
        spectralSpread_eq_sub_orderedEigenvalue]
      exact ⟨by linarith [hMk_b.1, hMbar_bounds.2], by linarith [hMk_b.2, hMbar_bounds.1]⟩
    · have hP12 : spectralProjBlock12 hkd U W = Q₁ * C * S * J_colᵀ * Q₂ᵀ := by
        rw [spectralProjBlock12_def]; change Z₁ * Z₂ᵀ = Q₁ * C * S * J_colᵀ * Q₂ᵀ
        rw [hZ₁', hZ₂', hS_col]
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hSt, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Rᵀ R, hRt, Matrix.one_mul]
      have hJ_cancel : J_colᵀ * J_col * (S * C) = S * C := by
        rw [Matrix.mul_assoc J_colᵀ J_col (S * C), ← Matrix.mul_assoc J_col S C,
          ← Matrix.mul_assoc J_colᵀ (J_col * S) C, hJ_S]
      obtain ⟨htr1, htr2⟩ := trace_projBlock12_left_right
        (A₁ := leadingEigendiag k hkd hA) (A₂ := tailEigendiag k hkd hA)
        hP12 hCt hSt hQ₁t hQ₂t (by simpa only [Matrix.transpose_transpose] using hJ_cancel)
      rw [Matrix.transpose_transpose] at htr2
      rw [htr1, htr2]
      have hS_diag : ∀ i j : Fin k, i ≠ j → S i j = 0 := fun i j hij ↦ by simp [S, hij]
      have hC_diag : ∀ i j : Fin k, i ≠ j → C i j = 0 := fun i j hij ↦ by simp [C, hij]
      have htr2' : ((J_colᵀ * (Q₂ᵀ * tailEigendiag k hkd hA * Q₂) * J_col) *
            (S * (C * C) * S)).trace =
          (csTargetMiddleMatrix k hkd hA Q₂ * (S * (C * C) * S)).trace :=
        congrArg Matrix.trace (hMbar_mul_S (S * (C * C) * S)
          (fun i hi ↦ by simp [C, S, hfirst i hi])
          (isDiag_mul (isDiag_mul hS_diag (isDiag_mul hC_diag hC_diag)) hS_diag))
      rw [htr2', hdiag_cs, hdiag_sc, Matrix.sub_mul, Matrix.trace_sub]

end ValueGap

/-! ### 4. Grassmann Objective-Gap Bounds (`prop:obj-bound-gr`) -/

section ObjectiveGapBounds

/-- **Chordal objective-gap sandwich**:
`δ ∑_{i=1}^k sin^2 θ_i(W, W*) ≤ F(W) - F* ≤ ν ∑_{i=1}^k sin^2 θ_i(W, W*)`. -/
theorem totalObj_sub_optObjValue_chordal_bounds {d k n : ℕ} (hk1 : 1 ≤ k) (hkd : k < d)
    {A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hA : (avgMatrix A_comp).IsHermitian)
    {U : Matrix (Fin d) (Fin d) ℝ} (hU : IsOrderedEigenbasis (avgMatrix A_comp) hA U)
    {W : Matrix (Fin d) (Fin k) ℝ} (hW : W ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k)) :
    let W_star := leadingEigenspaceBasis k (le_of_lt hkd) U
    eigengap k hk1 hkd hA * ∑ i : Fin k, Real.sin (Matrix.principalAngle W W_star i) ^ 2 ≤
      totalObj A_comp W - optObjValue k (le_of_lt hkd) hA ∧
    totalObj A_comp W - optObjValue k (le_of_lt hkd) hA ≤
      spectralSpread (by omega) hA *
        ∑ i : Fin k, Real.sin (Matrix.principalAngle W W_star i) ^ 2 := by
  intro W_star
  obtain ⟨Q₁, _, Q₂, _, _, _, _, _, _, _, _, _, hgap, hdiag, _⟩ :=
    exists_csDecomposition_value_gap (le_of_lt hkd) hA hU hW
  rw [hgap, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_diagonal, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hdiag hk1 hkd i).1 (sq_nonneg _),
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hdiag hk1 hkd i).2 (sq_nonneg _)⟩

/-- **Grassmann geodesic objective-gap bounds**: for any `W ∈ St(d, k)` (including the boundary
`θ_k = π / 2`),
`(4 δ / π^2) dist_Gr^2(W, W*) ≤ F(W) - F* ≤ ν dist_Gr^2(W, W*)`. -/
theorem totalObj_sub_optObjValue_geodesic_bounds {d k n : ℕ} (hk1 : 1 ≤ k) (hkd : k < d)
    {A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hA : (avgMatrix A_comp).IsHermitian)
    {U : Matrix (Fin d) (Fin d) ℝ} (hU : IsOrderedEigenbasis (avgMatrix A_comp) hA U)
    {W : Matrix (Fin d) (Fin k) ℝ} (hW : W ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k)) :
    let W_star := leadingEigenspaceBasis k (le_of_lt hkd) U
    (4 * eigengap k hk1 hkd hA / Real.pi ^ 2) * Matrix.grassmannGeodesicDistSq W W_star ≤
      totalObj A_comp W - optObjValue k (le_of_lt hkd) hA ∧
    totalObj A_comp W - optObjValue k (le_of_lt hkd) hA ≤
      spectralSpread (by omega) hA * Matrix.grassmannGeodesicDistSq W W_star := by
  intro W_star
  obtain ⟨hchord_lo, hchord_hi⟩ := totalObj_sub_optObjValue_chordal_bounds hk1 hkd hA hU hW
  have heq : ∑ i : Fin (Fintype.card (Fin k)), Real.sin (Matrix.principalAngle W W_star i) ^ 2 =
      ∑ i : Fin k, Real.sin (Matrix.principalAngle W W_star i) ^ 2 :=
    Fintype.sum_equiv (finCongr (Fintype.card_fin k)) _ _ (fun _ ↦ rfl)
  have hsin_lo : (4 / Real.pi ^ 2) * Matrix.grassmannGeodesicDistSq W W_star ≤
      ∑ i : Fin k, Real.sin (Matrix.principalAngle W W_star i) ^ 2 :=
    (Matrix.four_div_pi_sq_mul_grassmannGeodesicDistSq_le_sum_sin_sq W W_star).trans_eq heq
  have hsin_hi := heq.symm.trans_le (Matrix.sum_sin_sq_le_grassmannGeodesicDistSq W W_star)
  refine ⟨?_, hchord_hi.trans (mul_le_mul_of_nonneg_left hsin_hi (spectralSpread_nonneg _ hA))⟩
  calc
    (4 * eigengap k hk1 hkd hA / Real.pi ^ 2) * Matrix.grassmannGeodesicDistSq W W_star
        = eigengap k hk1 hkd hA *
            ((4 / Real.pi ^ 2) * Matrix.grassmannGeodesicDistSq W W_star) := by ring
    _ ≤ eigengap k hk1 hkd hA * ∑ i : Fin k, Real.sin (Matrix.principalAngle W W_star i) ^ 2 :=
        mul_le_mul_of_nonneg_left hsin_lo (eigengap_nonneg k hk1 hkd hA)
    _ ≤ totalObj A_comp W - optObjValue k (le_of_lt hkd) hA := hchord_lo

/-- Nonnegativity of the objective gap `F(W) - F* ≥ 0` on `St(d, k)`. -/
theorem totalObj_sub_optObjValue_nonneg {d k n : ℕ} (hk1 : 1 ≤ k) (hkd : k < d)
    {A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hA : (avgMatrix A_comp).IsHermitian)
    {W : Matrix (Fin d) (Fin k) ℝ} (hW : W ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k)) :
    0 ≤ totalObj A_comp W - optObjValue k (le_of_lt hkd) hA := by
  obtain ⟨U, hU⟩ := exists_isOrderedEigenbasis hA
  exact (mul_nonneg
    (div_nonneg (mul_nonneg (by norm_num) (eigengap_nonneg k hk1 hkd hA)) (sq_nonneg _))
    (Matrix.grassmannGeodesicDistSq_nonneg _ _)).trans
    (totalObj_sub_optObjValue_geodesic_bounds hk1 hkd hA hU hW).1

/-- Uniqueness of the leading-`k` invariant subspace projector under a positive eigengap
`δ > 0`: every global minimizer `W_min ∈ St(d, k)` with `F(W_min) = F*` satisfies
`W_min W_minᵀ = W* W*ᵀ`. -/
theorem orthonormalProjMat_eq_of_totalObj_eq_optObjValue {d k n : ℕ} (hk1 : 1 ≤ k) (hkd : k < d)
    {A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hA : (avgMatrix A_comp).IsHermitian)
    (hδ : 0 < eigengap k hk1 hkd hA)
    {U : Matrix (Fin d) (Fin d) ℝ} (hU : IsOrderedEigenbasis (avgMatrix A_comp) hA U)
    {W_min : Matrix (Fin d) (Fin k) ℝ} (hW_min : W_min ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    (hmin : totalObj A_comp W_min = optObjValue k (le_of_lt hkd) hA) :
    Matrix.orthonormalProjMat W_min =
      Matrix.orthonormalProjMat (leadingEigenspaceBasis k (le_of_lt hkd) U) := by
  let W_star := leadingEigenspaceBasis k (le_of_lt hkd) U
  have hW_star := leadingEigenspaceBasis_mem_stiefelMatrixSet (le_of_lt hkd) hU.1
  obtain ⟨hlo, _⟩ := totalObj_sub_optObjValue_geodesic_bounds hk1 hkd hA hU hW_min
  rw [hmin, sub_self] at hlo
  have hdist_le := nonpos_of_mul_nonpos_right hlo
    (div_pos (mul_pos (by norm_num) hδ) (sq_pos_of_pos Real.pi_pos))
  exact (Matrix.grassmannGeodesicDistSq_eq_zero_iff hW_min hW_star).mp
    (le_antisymm hdist_le (Matrix.grassmannGeodesicDistSq_nonneg W_min W_star))

/-- **Grassmann geodesic objective-gap bounds for any global minimizer `W*`**: under `δ > 0`,
for any `W* ∈ St(d, k)` with `F(W*) = F*` and any
`W ∈ St(d, k)`, `(4 δ / π^2) dist_Gr^2(W, W*) ≤ F(W) - F* ≤ ν dist_Gr^2(W, W*)`. -/
theorem totalObj_sub_optObjValue_geodesic_bounds_of_isMin {d k n : ℕ} (hk1 : 1 ≤ k) (hkd : k < d)
    {A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hA : (avgMatrix A_comp).IsHermitian)
    (hδ : 0 < eigengap k hk1 hkd hA)
    {W_star : Matrix (Fin d) (Fin k) ℝ}
    (hW_star : W_star ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    (hmin : totalObj A_comp W_star = optObjValue k (le_of_lt hkd) hA)
    {W : Matrix (Fin d) (Fin k) ℝ} (hW : W ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k)) :
    (4 * eigengap k hk1 hkd hA / Real.pi ^ 2) * Matrix.grassmannGeodesicDistSq W W_star ≤
      totalObj A_comp W - optObjValue k (le_of_lt hkd) hA ∧
    totalObj A_comp W - optObjValue k (le_of_lt hkd) hA ≤
      spectralSpread (by omega) hA * Matrix.grassmannGeodesicDistSq W W_star := by
  obtain ⟨U, hU⟩ := exists_isOrderedEigenbasis hA
  let U_star := leadingEigenspaceBasis k (le_of_lt hkd) U
  have hU_star := leadingEigenspaceBasis_mem_stiefelMatrixSet (le_of_lt hkd) hU.1
  have hP_eq := orthonormalProjMat_eq_of_totalObj_eq_optObjValue hk1 hkd hA hδ hU hW_star hmin
  rw [Matrix.grassmannGeodesicDistSq_eq_of_orthonormalProjMat_eq hW hW hW_star hU_star rfl hP_eq]
  exact totalObj_sub_optObjValue_geodesic_bounds hk1 hkd hA hU hW

end ObjectiveGapBounds

end Papers.arxiv_2608_04406
