module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Addison Ballif, Christino Tamon, Gabriel
   Tucker, "Controlling quantum state transfer in rooted products", arXiv:2609.14537 (v1),
   https://arxiv.org/abs/2609.14537. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SignedGraph.RootedProduct
public import PaperLib.Combinatorics.SpectralGraph.QuantumStateTransfer
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Shared Definitions and Spectral API for `arxiv-2609.14537`

Core definitions and basic spectral, quantum-walk, rooted-product, and controllability API for
Addison Ballif, Christino Tamon, and Gabriel Tucker, *Controlling quantum state transfer in rooted
products* (`arXiv:2609.14537v1`).

All definitions live strictly inside `namespace Papers.arxiv_2609_14537` and operate on canonical
`Mathlib` (`Matrix.IsHermitian`, `Matrix.kronecker`, `SimpleGraph`) and `PaperLib`
(`SimpleGraph.uniformRootedProduct`, `SimpleGraph.quantumWalk`, `SimpleGraph.spectralProj`,
`SimpleGraph.HasPrettyGoodStateTransfer`, `SimpleGraph.HasPerfectStateTransfer`) carriers.
-/

public section

open scoped Matrix ComplexOrder Kronecker

namespace Papers.arxiv_2609_14537

/-! ### 1. Hermitian Spectral Projections and Eigenvalue Support -/

section SpectralProj

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The finite set of distinct real eigenvalues of a Hermitian matrix `A`. -/
noncomputable def spectrumFinset {A : Matrix V V ℂ} (hA : A.IsHermitian) : Finset ℝ :=
  Finset.univ.image hA.eigenvalues

theorem spectrumFinset_def {A : Matrix V V ℂ} (hA : A.IsHermitian) :
    spectrumFinset hA = Finset.univ.image hA.eigenvalues := by rfl

@[simp]
theorem mem_spectrumFinset_iff {A : Matrix V V ℂ} (hA : A.IsHermitian) {μ : ℝ} :
    μ ∈ spectrumFinset hA ↔ ∃ i : V, hA.eigenvalues i = μ := by
  simp [spectrumFinset_def]

theorem spectrumFinset_nonempty [Nonempty V] {A : Matrix V V ℂ} (hA : A.IsHermitian) :
    (spectrumFinset hA).Nonempty :=
  Finset.univ_nonempty.image _

/-- Orthogonal spectral projection onto the `μ`-eigenspace of a Hermitian matrix `A`. -/
noncomputable def spectralProj {A : Matrix V V ℂ} (hA : A.IsHermitian) (μ : ℝ) : Matrix V V ℂ :=
  ∑ i ∈ Finset.univ.filter (fun i ↦ hA.eigenvalues i = μ),
    Matrix.vecMulVec (⇑(hA.eigenvectorBasis i)) (star ⇑(hA.eigenvectorBasis i))

theorem spectralProj_def {A : Matrix V V ℂ} (hA : A.IsHermitian) (μ : ℝ) :
    spectralProj hA μ =
      ∑ i ∈ Finset.univ.filter (fun i ↦ hA.eigenvalues i = μ),
        Matrix.vecMulVec (⇑(hA.eigenvectorBasis i)) (star ⇑(hA.eigenvectorBasis i)) := by rfl

theorem spectralProj_apply {A : Matrix V V ℂ} (hA : A.IsHermitian) (μ : ℝ) (u v : V) :
    spectralProj hA μ u v =
      ∑ i ∈ Finset.univ.filter (fun i ↦ hA.eigenvalues i = μ),
        hA.eigenvectorBasis i u * star (hA.eigenvectorBasis i v) := by
  simp [spectralProj_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

theorem spectralProj_isHermitian {A : Matrix V V ℂ} (hA : A.IsHermitian) (μ : ℝ) :
    (spectralProj hA μ).IsHermitian := by
  ext u v
  simp only [Matrix.conjTranspose_apply, spectralProj_apply, star_sum, star_mul', star_star,
    mul_comm]

theorem spectralProj_eq_zero_of_notMem {A : Matrix V V ℂ} (hA : A.IsHermitian) {μ : ℝ}
    (hμ : μ ∉ spectrumFinset hA) : spectralProj hA μ = 0 := by
  rw [spectralProj_def]
  apply Finset.sum_eq_zero
  intro i hi
  exfalso
  exact hμ ((mem_spectrumFinset_iff hA).mpr ⟨i, (Finset.mem_filter.mp hi).2⟩)

private lemma eigenvectorBasis_dot_star {A : Matrix V V ℂ} (hA : A.IsHermitian) (i j : V) :
    star (⇑(hA.eigenvectorBasis i)) ⬝ᵥ ⇑(hA.eigenvectorBasis j) = if i = j then 1 else 0 := by
  have horth := orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal i j
  rw [EuclideanSpace.inner_eq_star_dotProduct] at horth
  simpa [dotProduct, mul_comm] using horth

private lemma vecMulVec_eigenvector_mul {A : Matrix V V ℂ} (hA : A.IsHermitian) (i j : V) :
    Matrix.vecMulVec (⇑(hA.eigenvectorBasis i)) (star ⇑(hA.eigenvectorBasis i)) *
      Matrix.vecMulVec (⇑(hA.eigenvectorBasis j)) (star ⇑(hA.eigenvectorBasis j)) =
      if i = j then
        Matrix.vecMulVec (⇑(hA.eigenvectorBasis i)) (star ⇑(hA.eigenvectorBasis i))
      else 0 := by
  ext u v
  have hlhs :
      (Matrix.vecMulVec (⇑(hA.eigenvectorBasis i)) (star ⇑(hA.eigenvectorBasis i)) *
        Matrix.vecMulVec (⇑(hA.eigenvectorBasis j)) (star ⇑(hA.eigenvectorBasis j))) u v =
      hA.eigenvectorBasis i u *
        (star (⇑(hA.eigenvectorBasis i)) ⬝ᵥ ⇑(hA.eigenvectorBasis j)) *
        star (hA.eigenvectorBasis j v) := by
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct, Pi.star_apply,
      Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hlhs, eigenvectorBasis_dot_star]
  split_ifs with h
  · subst h; simp [Matrix.vecMulVec_apply]
  · simp

theorem spectralProj_mul_spectralProj {A : Matrix V V ℂ} (hA : A.IsHermitian) (μ ν : ℝ) :
    spectralProj hA μ * spectralProj hA ν = if μ = ν then spectralProj hA μ else 0 := by
  simp only [spectralProj_def, Finset.sum_mul, Finset.mul_sum, vecMulVec_eigenvector_mul]
  split_ifs with h
  · subst h
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp [Finset.sum_ite_eq', hi]
  · refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    refine ite_eq_right_iff.mpr fun hij ↦ ?_
    subst hij
    exact absurd ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2) (Ne.symm h)

@[simp]
theorem spectralProj_mul_self {A : Matrix V V ℂ} (hA : A.IsHermitian) (μ : ℝ) :
    spectralProj hA μ * spectralProj hA μ = spectralProj hA μ := by
  simp [spectralProj_mul_spectralProj]

theorem spectralProj_mul_of_ne {A : Matrix V V ℂ} (hA : A.IsHermitian) {μ ν : ℝ} (hne : μ ≠ ν) :
    spectralProj hA μ * spectralProj hA ν = 0 := by
  simp [spectralProj_mul_spectralProj, hne]

private lemma sum_vecMulVec_eigenvectorBasis_eq_one {A : Matrix V V ℂ} (hA : A.IsHermitian) :
    ∑ i : V, Matrix.vecMulVec (⇑(hA.eigenvectorBasis i)) (star ⇑(hA.eigenvectorBasis i)) = 1 := by
  have hunit : (hA.eigenvectorUnitary : Matrix V V ℂ) *
      (hA.eigenvectorUnitary : Matrix V V ℂ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2
  rw [← hunit]
  ext u v
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.IsHermitian.eigenvectorUnitary_apply, Pi.star_apply]

theorem sum_spectralProj_eq_one {A : Matrix V V ℂ} (hA : A.IsHermitian) :
    ∑ μ ∈ spectrumFinset hA, spectralProj hA μ = 1 := by
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := Finset.univ.image hA.eigenvalues) (g := hA.eigenvalues)
    (f := fun i ↦ Matrix.vecMulVec (⇑(hA.eigenvectorBasis i)) (star ⇑(hA.eigenvectorBasis i)))
    (fun i _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i))
  simpa only [spectralProj_def, spectrumFinset_def] using
    hfib.trans (sum_vecMulVec_eigenvectorBasis_eq_one hA)

theorem mul_spectralProj {A : Matrix V V ℂ} (hA : A.IsHermitian) (μ : ℝ) :
    A * spectralProj hA μ = (μ : ℂ) • spectralProj hA μ := by
  simp only [spectralProj_def, Matrix.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have heig : A *ᵥ ⇑(hA.eigenvectorBasis i) = (μ : ℂ) • ⇑(hA.eigenvectorBasis i) := by
    rw [← (Finset.mem_filter.mp hi).2]
    exact hA.mulVec_eigenvectorBasis i
  ext u v
  have hu := congr_fun heig u
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, Pi.smul_apply] at hu ⊢
  calc
    ∑ k : V, A u k * (hA.eigenvectorBasis i k * star (hA.eigenvectorBasis i v))
      = (∑ k : V, A u k * hA.eigenvectorBasis i k) * star (hA.eigenvectorBasis i v) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (μ : ℂ) * hA.eigenvectorBasis i u * star (hA.eigenvectorBasis i v) := by rw [hu]
    _ = (μ : ℂ) * (hA.eigenvectorBasis i u * star (hA.eigenvectorBasis i v)) := by ring

theorem spectralProj_mul {A : Matrix V V ℂ} (hA : A.IsHermitian) (μ : ℝ) :
    spectralProj hA μ * A = (μ : ℂ) • spectralProj hA μ := by
  have h := congr_arg Matrix.conjTranspose (mul_spectralProj hA μ)
  simpa [Matrix.conjTranspose_mul, hA.eq, (spectralProj_isHermitian hA μ).eq] using h

theorem pow_mul_spectralProj {A : Matrix V V ℂ} (hA : A.IsHermitian) (μ : ℝ) (k : ℕ) :
    A ^ k * spectralProj hA μ = (μ : ℂ) ^ k • spectralProj hA μ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Matrix.mul_assoc, ih, Matrix.mul_smul, mul_spectralProj, smul_smul, pow_succ]

theorem sum_pow_smul_spectralProj_eq {A : Matrix V V ℂ} (hA : A.IsHermitian) (k : ℕ) :
    ∑ μ ∈ spectrumFinset hA, (μ : ℂ) ^ k • spectralProj hA μ = A ^ k := by
  calc
    ∑ μ ∈ spectrumFinset hA, (μ : ℂ) ^ k • spectralProj hA μ
      = ∑ μ ∈ spectrumFinset hA, A ^ k * spectralProj hA μ := by
        refine Finset.sum_congr rfl fun μ _ ↦ (pow_mul_spectralProj hA μ k).symm
    _ = A ^ k * ∑ μ ∈ spectrumFinset hA, spectralProj hA μ := (Matrix.mul_sum _ _ _).symm
    _ = A ^ k := by rw [sum_spectralProj_eq_one, Matrix.mul_one]

theorem sum_smul_spectralProj_eq {A : Matrix V V ℂ} (hA : A.IsHermitian) :
    ∑ μ ∈ spectrumFinset hA, (μ : ℂ) • spectralProj hA μ = A := by
  simpa using sum_pow_smul_spectralProj_eq hA 1

theorem spectralProj_mulVec_eq_self_iff {A : Matrix V V ℂ} (hA : A.IsHermitian) (μ : ℝ)
    (v : V → ℂ) : spectralProj hA μ *ᵥ v = v ↔ A *ᵥ v = (μ : ℂ) • v := by
  constructor
  · intro hv
    calc
      A *ᵥ v = A *ᵥ (spectralProj hA μ *ᵥ v) := by rw [hv]
      _ = (A * spectralProj hA μ) *ᵥ v := by rw [Matrix.mulVec_mulVec]
      _ = ((μ : ℂ) • spectralProj hA μ) *ᵥ v := by rw [mul_spectralProj]
      _ = (μ : ℂ) • (spectralProj hA μ *ᵥ v) := by rw [Matrix.smul_mulVec]
      _ = (μ : ℂ) • v := by rw [hv]
  · intro hv
    have hsum : ∑ ν ∈ spectrumFinset hA, spectralProj hA ν *ᵥ v = v := by
      rw [← Matrix.sum_mulVec, sum_spectralProj_eq_one, Matrix.one_mulVec]
    have hzero : ∀ ν ∈ spectrumFinset hA, ν ≠ μ → spectralProj hA ν *ᵥ v = 0 := by
      intro ν _ hne
      have h1 : (ν : ℂ) • (spectralProj hA ν *ᵥ v) = (μ : ℂ) • (spectralProj hA ν *ᵥ v) := by
        calc
          (ν : ℂ) • (spectralProj hA ν *ᵥ v)
            = ((ν : ℂ) • spectralProj hA ν) *ᵥ v := by rw [Matrix.smul_mulVec]
          _ = (spectralProj hA ν * A) *ᵥ v := by rw [spectralProj_mul]
          _ = spectralProj hA ν *ᵥ (A *ᵥ v) := by rw [Matrix.mulVec_mulVec]
          _ = spectralProj hA ν *ᵥ ((μ : ℂ) • v) := by rw [hv]
          _ = (μ : ℂ) • (spectralProj hA ν *ᵥ v) := by rw [Matrix.mulVec_smul]
      have hsub : ((ν : ℂ) - (μ : ℂ)) • (spectralProj hA ν *ᵥ v) = 0 := by
        rw [sub_smul, h1, sub_self]
      have hneC : ((ν : ℂ) - (μ : ℂ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
      exact (smul_eq_zero.mp hsub).resolve_left hneC
    by_cases hμ : μ ∈ spectrumFinset hA
    · have hsingle : ∑ ν ∈ spectrumFinset hA, spectralProj hA ν *ᵥ v = spectralProj hA μ *ᵥ v :=
        Finset.sum_eq_single μ (fun ν hν hne ↦ hzero ν hν hne) (fun hnot ↦ absurd hμ hnot)
      exact hsingle.symm.trans hsum
    · rw [spectralProj_eq_zero_of_notMem hA hμ, Matrix.zero_mulVec]
      rw [← hsum]
      symm
      refine Finset.sum_eq_zero fun ν hν ↦ hzero ν hν fun h ↦ hμ (h ▸ hν)

theorem spectralProj_diag_eq_sum_norm_sq {A : Matrix V V ℂ} (hA : A.IsHermitian) (μ : ℝ) (a : V) :
    spectralProj hA μ a a =
      ((∑ i ∈ Finset.univ.filter (fun i ↦ hA.eigenvalues i = μ),
        ‖hA.eigenvectorBasis i a‖ ^ 2 : ℝ) : ℂ) := by
  rw [spectralProj_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem spectralProj_diag_re_nonneg {A : Matrix V V ℂ} (hA : A.IsHermitian) (μ : ℝ) (a : V) :
    0 ≤ (spectralProj hA μ a a).re := by
  rw [spectralProj_diag_eq_sum_norm_sq, Complex.ofReal_re]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem spectralProj_diag_im_eq_zero {A : Matrix V V ℂ} (hA : A.IsHermitian) (μ : ℝ) (a : V) :
    (spectralProj hA μ a a).im = 0 := by
  rw [spectralProj_diag_eq_sum_norm_sq, Complex.ofReal_im]

theorem spectralProj_diag_eq_dotProduct {A : Matrix V V ℂ} (hA : A.IsHermitian) (μ : ℝ) (a : V) :
    spectralProj hA μ a a =
      star (spectralProj hA μ *ᵥ Pi.single a 1) ⬝ᵥ (spectralProj hA μ *ᵥ Pi.single a 1) := by
  have hmul := congr_fun (congr_fun (spectralProj_mul_self hA μ) a) a
  rw [← hmul, Matrix.mul_apply, dotProduct]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hherm : spectralProj hA μ a w = star (spectralProj hA μ w a) := by
    simpa [Matrix.conjTranspose_apply] using
      (congr_fun (congr_fun (spectralProj_isHermitian hA μ).eq a) w).symm
  simp [hherm]

theorem spectralProj_mulVec_single_eq_zero_iff {A : Matrix V V ℂ} (hA : A.IsHermitian) (μ : ℝ)
    (a : V) : spectralProj hA μ *ᵥ Pi.single a 1 = 0 ↔ spectralProj hA μ a a = 0 := by
  constructor
  · intro h
    rw [spectralProj_diag_eq_dotProduct, h, star_zero, zero_dotProduct]
  · intro h
    have hre : ∑ w : V, ‖spectralProj hA μ w a‖ ^ 2 = 0 := by
      have h1 := congr_arg Complex.re (spectralProj_diag_eq_dotProduct hA μ a)
      rw [h, Complex.zero_re] at h1
      have h2 : (star (spectralProj hA μ *ᵥ Pi.single a 1) ⬝ᵥ
          (spectralProj hA μ *ᵥ Pi.single a 1)).re =
          ∑ w : V, ‖spectralProj hA μ w a‖ ^ 2 := by
        rw [dotProduct, Complex.re_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        have hw : star (spectralProj hA μ w a) * spectralProj hA μ w a =
            ((‖spectralProj hA μ w a‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_mul']; norm_cast
        simp only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.star_apply, hw, Complex.ofReal_re]
      linarith
    ext w
    have hw : ‖spectralProj hA μ w a‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hre w (Finset.mem_univ w)
    simpa [Matrix.mulVec_single_one] using sq_eq_zero_iff.mp hw

/-- Eigenvalue support of a vertex `a` with respect to a Hermitian matrix `A`. -/
noncomputable def eigenvalueSupport {A : Matrix V V ℂ} (hA : A.IsHermitian) (a : V) : Finset ℝ :=
  (spectrumFinset hA).filter (fun μ ↦ spectralProj hA μ *ᵥ Pi.single a 1 ≠ 0)

theorem eigenvalueSupport_def {A : Matrix V V ℂ} (hA : A.IsHermitian) (a : V) :
    eigenvalueSupport hA a =
      (spectrumFinset hA).filter (fun μ ↦ spectralProj hA μ *ᵥ Pi.single a 1 ≠ 0) := by rfl

theorem mem_eigenvalueSupport_iff {A : Matrix V V ℂ} (hA : A.IsHermitian) (a : V) (μ : ℝ) :
    μ ∈ eigenvalueSupport hA a ↔ spectralProj hA μ *ᵥ Pi.single a 1 ≠ 0 := by
  rw [eigenvalueSupport_def, Finset.mem_filter]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  by_contra hnot
  exact h (by rw [spectralProj_eq_zero_of_notMem hA hnot, Matrix.zero_mulVec])

theorem mem_eigenvalueSupport_iff_diag_ne_zero {A : Matrix V V ℂ} (hA : A.IsHermitian) (a : V)
    (μ : ℝ) : μ ∈ eigenvalueSupport hA a ↔ spectralProj hA μ a a ≠ 0 := by
  rw [mem_eigenvalueSupport_iff, not_iff_not, spectralProj_mulVec_single_eq_zero_iff]

theorem mem_eigenvalueSupport_iff_diag_re_pos {A : Matrix V V ℂ} (hA : A.IsHermitian) (a : V)
    (μ : ℝ) : μ ∈ eigenvalueSupport hA a ↔ 0 < (spectralProj hA μ a a).re := by
  rw [mem_eigenvalueSupport_iff_diag_ne_zero]
  constructor
  · intro hne
    refine lt_of_le_of_ne (spectralProj_diag_re_nonneg hA μ a) fun h0 ↦ hne ?_
    exact Complex.ext h0.symm (spectralProj_diag_im_eq_zero hA μ a)
  · intro hpos h0
    rw [h0, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos

theorem sum_spectralProj_eigenvalueSupport_diag {A : Matrix V V ℂ} (hA : A.IsHermitian) (a : V) :
    ∑ μ ∈ eigenvalueSupport hA a, (spectralProj hA μ a a).re = 1 := by
  have h1 : ∑ μ ∈ spectrumFinset hA, spectralProj hA μ a a = 1 := by
    simpa [Matrix.sum_apply] using congr_fun (congr_fun (sum_spectralProj_eq_one hA) a) a
  have h2 := congr_arg Complex.re h1
  rw [Complex.re_sum, Complex.one_re] at h2
  rw [← h2]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun μ _ hnot ↦ ?_
  have hzero := (mem_eigenvalueSupport_iff_diag_ne_zero hA a μ).not.mp hnot
  rw [not_not.mp hzero, Complex.zero_re]

theorem spectralProj_apply_eq_zero_of_notMem_left {A : Matrix V V ℂ} (hA : A.IsHermitian)
    {μ : ℝ} {a : V} (hμ : μ ∉ eigenvalueSupport hA a) (b : V) : spectralProj hA μ b a = 0 := by
  have h0 : spectralProj hA μ *ᵥ Pi.single a 1 = 0 :=
    not_not.mp ((mem_eigenvalueSupport_iff hA a μ).not.mp hμ)
  simpa [Matrix.mulVec_single_one] using congr_fun h0 b

/-- Uniqueness of Hermitian spectral projections: any Hermitian idempotent projecting onto the
`μ`-eigenspace equals `spectralProj hA μ`. -/
theorem spectralProj_eq_of_eigenspace {A P : Matrix V V ℂ} (hA : A.IsHermitian) (μ : ℝ)
    (hPherm : P.IsHermitian) (hPmul : A * P = (μ : ℂ) • P)
    (hPfix : ∀ v : V → ℂ, A *ᵥ v = (μ : ℂ) • v → P *ᵥ v = v) :
    P = spectralProj hA μ := by
  have h1 : P * spectralProj hA μ = spectralProj hA μ := by
    ext u v
    have hv : A *ᵥ (spectralProj hA μ *ᵥ Pi.single v 1) =
        (μ : ℂ) • (spectralProj hA μ *ᵥ Pi.single v 1) := by
      rw [Matrix.mulVec_mulVec, mul_spectralProj, Matrix.smul_mulVec]
    have hfix := congr_fun (hPfix _ hv) u
    rw [Matrix.mulVec_mulVec] at hfix
    simpa [Matrix.mulVec_single_one] using hfix
  have h2 : spectralProj hA μ * P = P := by
    ext u v
    have hv : A *ᵥ (P *ᵥ Pi.single v 1) = (μ : ℂ) • (P *ᵥ Pi.single v 1) := by
      rw [Matrix.mulVec_mulVec, hPmul, Matrix.smul_mulVec]
    have hfix := congr_fun ((spectralProj_mulVec_eq_self_iff hA μ _).mpr hv) u
    rw [Matrix.mulVec_mulVec] at hfix
    simpa [Matrix.mulVec_single_one] using hfix
  have h3 := congr_arg Matrix.conjTranspose h1
  rw [Matrix.conjTranspose_mul, (spectralProj_isHermitian hA μ).eq, hPherm.eq, h2] at h3
  exact h3

end SpectralProj

/-! ### 2. Continuous-Time Quantum Walk, Strong Cospectrality, PGST, and PST -/

section QuantumWalk

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The continuous-time quantum walk `U_A(t) = exp(-i t A)` of a matrix `A` at time `t`. -/
noncomputable def quantumWalk (A : Matrix V V ℂ) (t : ℝ) : Matrix V V ℂ :=
  NormedSpace.exp ((-Complex.I * (t : ℂ)) • A)

theorem quantumWalk_def (A : Matrix V V ℂ) (t : ℝ) :
    quantumWalk A t = NormedSpace.exp ((-Complex.I * (t : ℂ)) • A) := by rfl

@[simp]
theorem quantumWalk_zero (A : Matrix V V ℂ) : quantumWalk A 0 = 1 := by
  simp [quantumWalk_def, NormedSpace.exp_zero]

theorem quantumWalk_add (A : Matrix V V ℂ) (s t : ℝ) :
    quantumWalk A (s + t) = quantumWalk A s * quantumWalk A t := by
  rw [quantumWalk_def, quantumWalk_def, quantumWalk_def, ← Matrix.exp_add_of_commute]
  · congr 1; push_cast; rw [mul_add, add_smul]
  · exact ((Commute.refl A).smul_left _).smul_right _

theorem quantumWalk_conjTranspose {A : Matrix V V ℂ} (hA : A.IsHermitian) (t : ℝ) :
    (quantumWalk A t)ᴴ = quantumWalk A (-t) := by
  rw [quantumWalk_def, quantumWalk_def, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul,
    hA.eq]
  congr 1
  simp

theorem quantumWalk_mul_conjTranspose {A : Matrix V V ℂ} (hA : A.IsHermitian) (t : ℝ) :
    quantumWalk A t * (quantumWalk A t)ᴴ = 1 := by
  rw [quantumWalk_conjTranspose hA, ← quantumWalk_add, add_neg_cancel, quantumWalk_zero]

theorem quantumWalk_conjTranspose_mul {A : Matrix V V ℂ} (hA : A.IsHermitian) (t : ℝ) :
    (quantumWalk A t)ᴴ * quantumWalk A t = 1 := by
  rw [quantumWalk_conjTranspose hA, ← quantumWalk_add, neg_add_cancel, quantumWalk_zero]

theorem sum_norm_sq_quantumWalk_col_eq_one {A : Matrix V V ℂ} (hA : A.IsHermitian) (t : ℝ)
    (a : V) : ∑ b : V, ‖quantumWalk A t b a‖ ^ 2 = 1 := by
  have h := congr_arg (fun M : Matrix V V ℂ ↦ (M a a).re) (quantumWalk_conjTranspose_mul hA t)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, Complex.one_re,
    Complex.re_sum] at h
  rw [← h]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hterm : (star (quantumWalk A t b a) * quantumWalk A t b a).re =
      ‖quantumWalk A t b a‖ ^ 2 := by
    have hmul : star (quantumWalk A t b a) * quantumWalk A t b a =
        ((‖quantumWalk A t b a‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul']; norm_cast
    rw [hmul, Complex.ofReal_re]
  exact hterm.symm

theorem norm_quantumWalk_apply_le_one {A : Matrix V V ℂ} (hA : A.IsHermitian) (t : ℝ) (b a : V) :
    ‖quantumWalk A t b a‖ ≤ 1 := by
  have hsq : ‖quantumWalk A t b a‖ ^ 2 ≤ 1 := by
    rw [← sum_norm_sq_quantumWalk_col_eq_one hA t a]
    exact Finset.single_le_sum (f := fun w ↦ ‖quantumWalk A t w a‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ b)
  nlinarith [norm_nonneg (quantumWalk A t b a)]

/-- Spectral decomposition of the continuous-time quantum walk:
`exp(-i t A) = ∑ μ ∈ Sp(A), exp(-i t μ) • E_μ`. -/
theorem quantumWalk_eq_sum_spectralProj {A : Matrix V V ℂ} (hA : A.IsHermitian) (t : ℝ) :
    quantumWalk A t =
      ∑ μ ∈ spectrumFinset hA,
        Complex.exp (-Complex.I * (t : ℂ) * (μ : ℂ)) • spectralProj hA μ := by
  rw [quantumWalk_def, NormedSpace.exp_eq_tsum_rat]
  have hterm (k : ℕ) :
      (k.factorial : ℚ)⁻¹ • ((-Complex.I * (t : ℂ)) • A) ^ k =
        ∑ μ ∈ spectrumFinset hA,
          ((k.factorial : ℚ)⁻¹ • (-Complex.I * (t : ℂ) * (μ : ℂ)) ^ k) • spectralProj hA μ := by
    rw [smul_pow, ← sum_pow_smul_spectralProj_eq hA k, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    ext u v
    simp only [Matrix.smul_apply, smul_eq_mul, Rat.smul_def, mul_pow]
    ring
  simp_rw [hterm]
  refine (hasSum_sum fun μ _ ↦ ?_).tsum_eq
  have hexp : HasSum
      (fun k : ℕ ↦ (k.factorial : ℚ)⁻¹ • (-Complex.I * (t : ℂ) * (μ : ℂ)) ^ k)
      (Complex.exp (-Complex.I * (t : ℂ) * (μ : ℂ))) := by
    simpa [Complex.exp_eq_exp_ℂ, Rat.smul_def, div_eq_inv_mul] using
      NormedSpace.expSeries_div_hasSum_exp (-Complex.I * (t : ℂ) * (μ : ℂ))
  exact hexp.smul_const (spectralProj hA μ)

theorem quantumWalk_apply_eq_sum_spectralProj {A : Matrix V V ℂ} (hA : A.IsHermitian) (t : ℝ)
    (b a : V) :
    quantumWalk A t b a =
      ∑ μ ∈ spectrumFinset hA,
        Complex.exp (-Complex.I * (t : ℂ) * (μ : ℂ)) * spectralProj hA μ b a := by
  simpa [Matrix.sum_apply, Matrix.smul_apply] using
    congr_fun (congr_fun (quantumWalk_eq_sum_spectralProj hA t) b) a

theorem quantumWalk_apply_eq_sum_eigenvalueSupport {A : Matrix V V ℂ} (hA : A.IsHermitian)
    (t : ℝ) (b a : V) :
    quantumWalk A t b a =
      ∑ μ ∈ eigenvalueSupport hA a,
        Complex.exp (-Complex.I * (t : ℂ) * (μ : ℂ)) * spectralProj hA μ b a := by
  rw [quantumWalk_apply_eq_sum_spectralProj hA t b a]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun μ _ hnot ↦ ?_
  rw [spectralProj_apply_eq_zero_of_notMem_left hA hnot b, mul_zero]

/-- Two vertices `a` and `b` are cospectral with respect to `A` if `E_μ a a = E_μ b b` for all
`μ : ℝ`. -/
def AreCospectral {A : Matrix V V ℂ} (hA : A.IsHermitian) (a b : V) : Prop :=
  ∀ μ : ℝ, spectralProj hA μ a a = spectralProj hA μ b b

theorem areCospectral_def {A : Matrix V V ℂ} (hA : A.IsHermitian) (a b : V) :
    AreCospectral hA a b ↔ ∀ μ : ℝ, spectralProj hA μ a a = spectralProj hA μ b b := Iff.rfl

/-- `q : ℝ → ℝ` is a quarrel function between `a` and `b` if `E_μ e_a = exp(i q(μ)) E_μ e_b` for
every `μ : ℝ`. -/
def HasQuarrel {A : Matrix V V ℂ} (hA : A.IsHermitian) (a b : V) (q : ℝ → ℝ) : Prop :=
  ∀ μ : ℝ,
    spectralProj hA μ *ᵥ Pi.single a 1 =
      Complex.exp (Complex.I * (q μ : ℂ)) • (spectralProj hA μ *ᵥ Pi.single b 1)

theorem hasQuarrel_def {A : Matrix V V ℂ} (hA : A.IsHermitian) (a b : V) (q : ℝ → ℝ) :
    HasQuarrel hA a b q ↔
      ∀ μ : ℝ,
        spectralProj hA μ *ᵥ Pi.single a 1 =
          Complex.exp (Complex.I * (q μ : ℂ)) • (spectralProj hA μ *ᵥ Pi.single b 1) := Iff.rfl

/-- Two vertices `a` and `b` are strongly cospectral if they admit a quarrel function
`q : ℝ → ℝ`. -/
def AreStronglyCospectral {A : Matrix V V ℂ} (hA : A.IsHermitian) (a b : V) : Prop :=
  ∃ q : ℝ → ℝ, HasQuarrel hA a b q

theorem areStronglyCospectral_def {A : Matrix V V ℂ} (hA : A.IsHermitian) (a b : V) :
    AreStronglyCospectral hA a b ↔ ∃ q : ℝ → ℝ, HasQuarrel hA a b q := Iff.rfl

theorem HasQuarrel.areCospectral {A : Matrix V V ℂ} {hA : A.IsHermitian} {a b : V} {q : ℝ → ℝ}
    (hq : HasQuarrel hA a b q) : AreCospectral hA a b := by
  intro μ
  rw [spectralProj_diag_eq_dotProduct hA μ a, spectralProj_diag_eq_dotProduct hA μ b, hq μ,
    star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  have hnorm : star (Complex.exp (Complex.I * (q μ : ℂ))) *
      Complex.exp (Complex.I * (q μ : ℂ)) = 1 := by
    rw [Complex.star_def, Complex.conj_mul', Complex.norm_exp_I_mul_ofReal]
    norm_num
  rw [hnorm, one_mul]

theorem HasQuarrel.eigenvalueSupport_eq {A : Matrix V V ℂ} {hA : A.IsHermitian} {a b : V}
    {q : ℝ → ℝ} (hq : HasQuarrel hA a b q) :
    eigenvalueSupport hA a = eigenvalueSupport hA b := by
  ext μ
  rw [mem_eigenvalueSupport_iff_diag_ne_zero, mem_eigenvalueSupport_iff_diag_ne_zero,
    hq.areCospectral μ]

theorem HasQuarrel.spectralProj_apply_eq {A : Matrix V V ℂ} {hA : A.IsHermitian} {a b : V}
    {q : ℝ → ℝ} (hq : HasQuarrel hA a b q) (μ : ℝ) :
    spectralProj hA μ b a = Complex.exp (Complex.I * (q μ : ℂ)) * spectralProj hA μ b b := by
  simpa [Matrix.mulVec_single_one] using congr_fun (hq μ) b

/-- Pretty good state transfer (PGST) between `a` and `b` for a Hermitian matrix `A`:
for every `ε > 0`, there is a time `τ > 0` with fidelity `|⟨e_b, exp(-i τ A) e_a⟩| ≥ 1 - ε`. -/
def HasPGST {A : Matrix V V ℂ} (_hA : A.IsHermitian) (a b : V) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ τ : ℝ, 0 < τ ∧ 1 - ε ≤ ‖quantumWalk A τ b a‖

theorem hasPGST_def {A : Matrix V V ℂ} (hA : A.IsHermitian) (a b : V) :
    HasPGST hA a b ↔ ∀ ε : ℝ, 0 < ε → ∃ τ : ℝ, 0 < τ ∧ 1 - ε ≤ ‖quantumWalk A τ b a‖ := Iff.rfl

/-- Perfect state transfer (PST) between `a` and `b` for a Hermitian matrix `A`. -/
def HasPST {A : Matrix V V ℂ} (_hA : A.IsHermitian) (a b : V) : Prop :=
  ∃ τ : ℝ, 0 < τ ∧ ‖quantumWalk A τ b a‖ = 1

theorem hasPST_def {A : Matrix V V ℂ} (hA : A.IsHermitian) (a b : V) :
    HasPST hA a b ↔ ∃ τ : ℝ, 0 < τ ∧ ‖quantumWalk A τ b a‖ = 1 := Iff.rfl

theorem HasPST.hasPGST {A : Matrix V V ℂ} {hA : A.IsHermitian} {a b : V} (h : HasPST hA a b) :
    HasPGST hA a b := by
  rcases h with ⟨τ, hτ, h1⟩
  exact fun ε hε ↦ ⟨τ, hτ, by linarith⟩

/-- Universal perfect state transfer: PST between every pair of distinct vertices. -/
def HasUniversalPST {A : Matrix V V ℂ} (hA : A.IsHermitian) : Prop :=
  ∀ a b : V, a ≠ b → HasPST hA a b

theorem hasUniversalPST_def {A : Matrix V V ℂ} (hA : A.IsHermitian) :
    HasUniversalPST hA ↔ ∀ a b : V, a ≠ b → HasPST hA a b := Iff.rfl

end QuantumWalk

/-! ### 3. Rooted Product Matrix, Controllability, Condition Number, and Pendant Extension -/

section RootedProductAndControl

variable {V W : Type*}

/-- Adjacency matrix of the rooted product `X^{(Y, r)}` on `W × V` (eq. (1) of
`arXiv:2609.14537v1`): `A(X^{(Y, r)}) = A(Y) ⊗ I + e_r e_r^T ⊗ A(X)`. -/
def rootedProductMatrix {R : Type*} [Semiring R] [DecidableEq V] [DecidableEq W]
    (A : Matrix V V R) (B : Matrix W W R) (r : W) : Matrix (W × V) (W × V) R :=
  B ⊗ₖ (1 : Matrix V V R) + Matrix.single r r (1 : R) ⊗ₖ A

theorem rootedProductMatrix_def {R : Type*} [Semiring R] [DecidableEq V] [DecidableEq W]
    (A : Matrix V V R) (B : Matrix W W R) (r : W) :
    rootedProductMatrix A B r =
      B ⊗ₖ (1 : Matrix V V R) + Matrix.single r r (1 : R) ⊗ₖ A := by rfl

theorem rootedProductMatrix_isHermitian [DecidableEq V] [DecidableEq W]
    {A : Matrix V V ℂ} {B : Matrix W W ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (r : W) :
    (rootedProductMatrix A B r).IsHermitian := by
  rw [rootedProductMatrix_def, Matrix.IsHermitian, Matrix.conjTranspose_add,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, hB.eq, hA.eq,
    Matrix.conjTranspose_one]
  congr 2
  ext i j
  by_cases hi : r = i <;> by_cases hj : r = j <;>
    simp [Matrix.conjTranspose_apply, Matrix.single, hi, hj]

/-- Rank-one root perturbation `J_λ = B + λ e_r e_r^T`. -/
def rankOnePerturb {R : Type*} [Semiring R] [DecidableEq W]
    (B : Matrix W W R) (r : W) (lam : R) : Matrix W W R :=
  B + lam • Matrix.single r r (1 : R)

theorem rankOnePerturb_def {R : Type*} [Semiring R] [DecidableEq W]
    (B : Matrix W W R) (r : W) (lam : R) :
    rankOnePerturb B r lam = B + lam • Matrix.single r r (1 : R) := by rfl

theorem rankOnePerturb_isHermitian [DecidableEq W] {B : Matrix W W ℂ} (hB : B.IsHermitian)
    (r : W) (lam : ℝ) : (rankOnePerturb B r (lam : ℂ)).IsHermitian := by
  rw [rankOnePerturb_def, Matrix.IsHermitian, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, hB.eq]
  congr 1
  simp only [Complex.star_def, Complex.conj_ofReal]
  congr 1
  ext i j
  by_cases hi : r = i <;> by_cases hj : r = j <;>
    simp [Matrix.conjTranspose_apply, Matrix.single, hi, hj]

/-- Principal submatrix obtained by deleting vertex `r` from `B`. -/
def deleteVertex {R : Type*} (B : Matrix W W R) (r : W) :
    Matrix {w : W // w ≠ r} {w : W // w ≠ r} R :=
  B.submatrix Subtype.val Subtype.val

theorem deleteVertex_def {R : Type*} (B : Matrix W W R) (r : W) :
    deleteVertex B r = B.submatrix Subtype.val Subtype.val := by rfl

theorem deleteVertex_isHermitian {B : Matrix W W ℂ} (hB : B.IsHermitian) (r : W) :
    (deleteVertex B r).IsHermitian := by
  ext i j
  simpa [deleteVertex_def, Matrix.conjTranspose_apply] using
    congr_fun (congr_fun hB.eq i.1) j.1

/-- The walk matrix `W_B(z)` whose `k`-th column is `B^k z`. -/
def walkMatrix {R : Type*} [Semiring R] [Fintype W] [DecidableEq W]
    (B : Matrix W W R) (z : W → R) : Matrix W (Fin (Fintype.card W)) R :=
  Matrix.of fun w (k : Fin (Fintype.card W)) ↦ (B ^ (k : ℕ) *ᵥ z) w

theorem walkMatrix_def {R : Type*} [Semiring R] [Fintype W] [DecidableEq W]
    (B : Matrix W W R) (z : W → R) :
    walkMatrix B z = Matrix.of fun w (k : Fin (Fintype.card W)) ↦ (B ^ (k : ℕ) *ᵥ z) w := by rfl

/-- Square walk matrix on `Fin n`, whose `k`-th column is `B^k z`. -/
def walkMatrixFin {R : Type*} [Semiring R] {n : ℕ} (B : Matrix (Fin n) (Fin n) R)
    (z : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun w (k : Fin n) ↦ (B ^ (k : ℕ) *ᵥ z) w

theorem walkMatrixFin_def {R : Type*} [Semiring R] {n : ℕ} (B : Matrix (Fin n) (Fin n) R)
    (z : Fin n → R) :
    walkMatrixFin B z = Matrix.of fun w (k : Fin n) ↦ (B ^ (k : ℕ) *ᵥ z) w := by rfl

/-- A matrix `B` is controllable at vertex `r` if the columns `{B^k e_r | 0 ≤ k < |W|}` of the
walk matrix `W_B(e_r)` are linearly independent (equivalently, `W_B(e_r)` has full rank). -/
def IsControllable [Fintype W] [DecidableEq W] (B : Matrix W W ℂ) (r : W) : Prop :=
  LinearIndependent ℂ (fun k : Fin (Fintype.card W) ↦ B ^ (k : ℕ) *ᵥ Pi.single r (1 : ℂ))

theorem isControllable_def [Fintype W] [DecidableEq W] (B : Matrix W W ℂ) (r : W) :
    IsControllable B r ↔
      LinearIndependent ℂ (fun k : Fin (Fintype.card W) ↦ B ^ (k : ℕ) *ᵥ Pi.single r (1 : ℂ)) :=
  Iff.rfl

theorem isControllable_iff_span_eq_top [Fintype W] [DecidableEq W] (B : Matrix W W ℂ) (r : W) :
    IsControllable B r ↔
      Submodule.span ℂ
        (Set.range fun k : Fin (Fintype.card W) ↦ B ^ (k : ℕ) *ᵥ Pi.single r (1 : ℂ)) = ⊤ := by
  have hcard : Fintype.card (Fin (Fintype.card W)) = Module.finrank ℂ (W → ℂ) := by simp
  exact linearIndependent_iff_card_eq_finrank_span.trans
    ⟨fun h ↦ Submodule.eq_top_of_finrank_eq (h.symm.trans hcard),
     fun h ↦ by
       change Fintype.card (Fin (Fintype.card W)) =
         Module.finrank ℂ (Submodule.span ℂ _)
       rw [h, finrank_top, hcard]⟩

theorem isControllable_fin_iff_det_ne_zero {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (r : Fin n) :
    IsControllable B r ↔ (walkMatrixFin B (Pi.single r 1)).det ≠ 0 := by
  set M : Matrix (Fin n) (Fin n) ℂ := walkMatrixFin B (Pi.single r 1)
  have hmulVec (c : Fin n → ℂ) :
      M *ᵥ c = ∑ k : Fin n, c k • (B ^ (k : ℕ) *ᵥ Pi.single r (1 : ℂ)) := by
    ext w
    rw [Matrix.mulVec, dotProduct, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [M, walkMatrixFin_def, mul_comm]
  have hcast :
      IsControllable B r ↔
        LinearIndependent ℂ (fun k : Fin n ↦ B ^ (k : ℕ) *ᵥ Pi.single r (1 : ℂ)) := by
    rw [isControllable_def]
    exact (linearIndependent_equiv (finCongr (Fintype.card_fin n))
      (f := fun k : Fin n ↦ B ^ (k : ℕ) *ᵥ Pi.single r (1 : ℂ)))
  rw [hcast, Fintype.linearIndependent_iff, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
  constructor
  · intro hli
    have hinj : Function.Injective M.mulVecLin := by
      rw [injective_iff_map_eq_zero]
      intro c hc
      ext k
      exact hli c (by simpa [hmulVec] using hc) k
    have hbij : Function.Bijective M.mulVecLin :=
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let e := LinearEquiv.ofBijective M.mulVecLin hbij
    let N : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix' e.symm.toLinearMap
    refine ⟨⟨M, N, ?_, ?_⟩, rfl⟩
    · ext i j
      have h : (M *ᵥ e.symm (Pi.single j (1 : ℂ))) i = (Pi.single j (1 : ℂ) : Fin n → ℂ) i :=
        congr_fun (e.apply_symm_apply (Pi.single j (1 : ℂ))) i
      have hMN : (M * N) i j = (M *ᵥ e.symm (Pi.single j (1 : ℂ))) i := by
        simp [N, Matrix.mul_apply, LinearMap.toMatrix'_apply, Matrix.mulVec, dotProduct]
      rw [hMN, h, Matrix.one_apply, Pi.single_apply, eq_comm]
    · ext i j
      have h := congr_fun (e.symm_apply_apply (Pi.single j 1)) i
      have hM : e (Pi.single j 1) = fun k ↦ M k j := by ext k; simp [e]
      have hN : ∀ v, e.symm v = N *ᵥ v := fun v ↦ by simp [N]
      rw [hM, hN] at h
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply,
        eq_comm] using h
  · intro hunit c hc
    have hMc : M *ᵥ c = 0 := by rw [hmulVec]; exact hc
    obtain ⟨u, hu⟩ := hunit
    have h0 : c = 0 := by
      calc
        c = (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ c := (Matrix.one_mulVec c).symm
        _ = ((↑u⁻¹ : Matrix (Fin n) (Fin n) ℂ) * M) *ᵥ c := by rw [← hu, Units.inv_mul]
        _ = (↑u⁻¹ : Matrix (Fin n) (Fin n) ℂ) *ᵥ (M *ᵥ c) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hMc, Matrix.mulVec_zero]
    intro k; simp [h0]

/-- Smallest eigenvalue modulus `λ_min(A) = min {|λ| : λ ∈ Sp(A)}`. -/
noncomputable def lambdaMin [Fintype V] [DecidableEq V] [Nonempty V]
    {A : Matrix V V ℂ} (hA : A.IsHermitian) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ |hA.eigenvalues i|)

theorem lambdaMin_def [Fintype V] [DecidableEq V] [Nonempty V]
    {A : Matrix V V ℂ} (hA : A.IsHermitian) :
    lambdaMin hA = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ |hA.eigenvalues i|) := by rfl

theorem lambdaMin_le_abs_eigenvalue [Fintype V] [DecidableEq V] [Nonempty V]
    {A : Matrix V V ℂ} (hA : A.IsHermitian) (i : V) :
    lambdaMin hA ≤ |hA.eigenvalues i| :=
  Finset.inf'_le _ (Finset.mem_univ i)

theorem lambdaMin_nonneg [Fintype V] [DecidableEq V] [Nonempty V]
    {A : Matrix V V ℂ} (hA : A.IsHermitian) : 0 ≤ lambdaMin hA := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ |hA.eigenvalues i|)
  rw [lambdaMin_def, hi]; exact abs_nonneg _

/-- Largest eigenvalue modulus `λ_max(A) = max {|λ| : λ ∈ Sp(A)}` (equals spectral norm `‖A‖`). -/
noncomputable def lambdaMax [Fintype V] [DecidableEq V] [Nonempty V]
    {A : Matrix V V ℂ} (hA : A.IsHermitian) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |hA.eigenvalues i|)

theorem lambdaMax_def [Fintype V] [DecidableEq V] [Nonempty V]
    {A : Matrix V V ℂ} (hA : A.IsHermitian) :
    lambdaMax hA = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |hA.eigenvalues i|) := by rfl

theorem abs_eigenvalue_le_lambdaMax [Fintype V] [DecidableEq V] [Nonempty V]
    {A : Matrix V V ℂ} (hA : A.IsHermitian) (i : V) :
    |hA.eigenvalues i| ≤ lambdaMax hA :=
  Finset.le_sup' (fun i ↦ |hA.eigenvalues i|) (Finset.mem_univ i)

theorem lambdaMax_nonneg [Fintype V] [DecidableEq V] [Nonempty V]
    {A : Matrix V V ℂ} (hA : A.IsHermitian) : 0 ≤ lambdaMax hA := by
  obtain ⟨i⟩ := ‹Nonempty V›
  exact (abs_nonneg _).trans (abs_eigenvalue_le_lambdaMax hA i)

/-- Condition number `κ(A) = λ_max(A) / λ_min(A)` for a Hermitian matrix `A`. -/
noncomputable def conditionNumber [Fintype V] [DecidableEq V] [Nonempty V]
    {A : Matrix V V ℂ} (hA : A.IsHermitian) : ℝ :=
  lambdaMax hA / lambdaMin hA

theorem conditionNumber_def [Fintype V] [DecidableEq V] [Nonempty V]
    {A : Matrix V V ℂ} (hA : A.IsHermitian) :
    conditionNumber hA = lambdaMax hA / lambdaMin hA := by rfl

/-- Adjacency matrix of `Z_{a,b}^y` obtained from `M` by attaching two new vertices `z_a`
(`Sum.inr false`) and `z_b` (`Sum.inr true`) via pendant edges `(ya, z_a)` and `(yb, z_b)` of
weight `δ`. -/
def pendantExtensionMatrix {ι : Type*} [DecidableEq ι] (M : Matrix ι ι ℂ) (ya yb : ι) (δ : ℝ) :
    Matrix (ι ⊕ Bool) (ι ⊕ Bool) ℂ :=
  Matrix.of fun p q ↦
    match p, q with
    | Sum.inl u, Sum.inl v => M u v
    | Sum.inl u, Sum.inr false => if u = ya then (δ : ℂ) else 0
    | Sum.inl u, Sum.inr true => if u = yb then (δ : ℂ) else 0
    | Sum.inr false, Sum.inl v => if v = ya then (δ : ℂ) else 0
    | Sum.inr true, Sum.inl v => if v = yb then (δ : ℂ) else 0
    | Sum.inr _, Sum.inr _ => 0

theorem pendantExtensionMatrix_def {ι : Type*} [DecidableEq ι] (M : Matrix ι ι ℂ)
    (ya yb : ι) (δ : ℝ) :
    pendantExtensionMatrix M ya yb δ = Matrix.of fun p q ↦
      match p, q with
      | Sum.inl u, Sum.inl v => M u v
      | Sum.inl u, Sum.inr false => if u = ya then (δ : ℂ) else 0
      | Sum.inl u, Sum.inr true => if u = yb then (δ : ℂ) else 0
      | Sum.inr false, Sum.inl v => if v = ya then (δ : ℂ) else 0
      | Sum.inr true, Sum.inl v => if v = yb then (δ : ℂ) else 0
      | Sum.inr _, Sum.inr _ => 0 := by rfl

theorem pendantExtensionMatrix_isHermitian {ι : Type*} [DecidableEq ι] {M : Matrix ι ι ℂ}
    (hM : M.IsHermitian) (ya yb : ι) (δ : ℝ) :
    (pendantExtensionMatrix M ya yb δ).IsHermitian := by
  ext p q
  rcases p with u | (⟨⟩ | ⟨⟩) <;> rcases q with v | (⟨⟩ | ⟨⟩)
  · simpa [pendantExtensionMatrix_def, Matrix.conjTranspose_apply] using
      congr_fun (congr_fun hM.eq u) v
  · by_cases h : u = ya <;> simp [pendantExtensionMatrix_def, Matrix.conjTranspose_apply, h]
  · by_cases h : u = yb <;> simp [pendantExtensionMatrix_def, Matrix.conjTranspose_apply, h]
  · by_cases h : v = ya <;> simp [pendantExtensionMatrix_def, Matrix.conjTranspose_apply, h]
  · simp [pendantExtensionMatrix_def, Matrix.conjTranspose_apply]
  · simp [pendantExtensionMatrix_def, Matrix.conjTranspose_apply]
  · by_cases h : v = yb <;> simp [pendantExtensionMatrix_def, Matrix.conjTranspose_apply, h]
  · simp [pendantExtensionMatrix_def, Matrix.conjTranspose_apply]
  · simp [pendantExtensionMatrix_def, Matrix.conjTranspose_apply]

end RootedProductAndControl

/-! ### 4. Canonical Bridges to `SimpleGraph` Carriers -/

section SimpleGraphBridges

theorem isHermitian_simpleGraph_adjMatrix {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.adjMatrix ℂ).IsHermitian := by
  ext u v
  by_cases h : G.Adj u v
  · simp [Matrix.conjTranspose_apply, SimpleGraph.adjMatrix_apply, h, h.symm]
  · have h' : ¬ G.Adj v u := fun hvu ↦ h hvu.symm
    simp [Matrix.conjTranspose_apply, SimpleGraph.adjMatrix_apply, h, h']

/-- Bridge: `quantumWalk (G.adjMatrix ℂ) t = G.quantumWalk (-t)`. -/
theorem quantumWalk_simpleGraph_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℝ) :
    quantumWalk (G.adjMatrix ℂ) t = G.quantumWalk (-t) := by
  rw [quantumWalk_def, SimpleGraph.quantumWalk_def]
  congr 1; push_cast; ring

/-- Bridge: transfer fidelities for `exp(-i t A)` and `SimpleGraph.quantumWalk` coincide. -/
theorem norm_quantumWalk_simpleGraph_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℝ) (a b : V) :
    ‖quantumWalk (G.adjMatrix ℂ) t b a‖ = ‖G.quantumWalk t a b‖ := by
  rw [quantumWalk_simpleGraph_eq]
  have h := congr_fun (congr_fun (G.quantumWalk_conjTranspose t) b) a
  rw [← h, Matrix.conjTranspose_apply, Complex.star_def, RCLike.norm_conj]

/-- Bridge: `rootedProductMatrix` on `SimpleGraph` adjacency matrices equals the reindexed
adjacency matrix of `SimpleGraph.uniformRootedProduct`. -/
theorem rootedProductMatrix_simpleGraph_eq {V W : Type*} [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj] (r : W) :
    rootedProductMatrix (G.adjMatrix ℂ) (H.adjMatrix ℂ) r =
      Matrix.reindex (Equiv.prodComm V W) (Equiv.prodComm V W)
        ((G.uniformRootedProduct H r).adjMatrix ℂ) := by
  rw [rootedProductMatrix_def]
  ext ⟨y₁, x₁⟩ ⟨y₂, x₂⟩
  simp only [Matrix.add_apply, Matrix.kronecker_apply, Matrix.one_apply, Matrix.single,
    Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodComm_symm,
    Equiv.prodComm_apply, Prod.swap_prod_mk, SimpleGraph.adjMatrix_apply,
    SimpleGraph.uniformRootedProduct_adj]
  by_cases hx : x₁ = x₂
  · subst hx
    by_cases hy : H.Adj y₁ y₂ <;> simp [hy]
  · by_cases hg : G.Adj x₁ x₂ <;> by_cases hy1 : r = y₁ <;> by_cases hy2 : r = y₂ <;>
      simp [hx, hg, hy1, hy2, eq_comm]

/-- Bridge: our Hermitian `spectralProj` on `G.adjMatrix ℂ` agrees with `G.spectralProj`. -/
theorem spectralProj_simpleGraph_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ) :
    spectralProj (isHermitian_simpleGraph_adjMatrix G) μ =
      (G.spectralProj μ).map Complex.ofRealHom := by
  symm
  refine spectralProj_eq_of_eigenspace (isHermitian_simpleGraph_adjMatrix G) μ ?_ ?_ ?_
  · ext u v
    simpa [Matrix.conjTranspose_apply, Matrix.map_apply] using
      congr_fun (congr_fun (G.spectralProj_isSymm μ) u) v
  · have hmul := congr_arg (Matrix.map · Complex.ofRealHom) (G.adjMatrix_mul_spectralProj μ)
    have hadj : (G.adjMatrix ℝ).map Complex.ofRealHom = G.adjMatrix ℂ := by
      ext u v; simp [SimpleGraph.adjMatrix_apply]
    rw [Matrix.map_mul, hadj] at hmul
    rw [hmul]
    ext u v
    simp [Matrix.map_apply]
  · intro v hv
    have hre : G.adjMatrix ℝ *ᵥ (fun x ↦ (v x).re) = μ • (fun x ↦ (v x).re) := by
      ext x
      have hx := congr_arg Complex.re (congr_fun hv x)
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Complex.re_sum, smul_eq_mul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx ⊢
      convert hx using 2 with y
      by_cases hadj : G.Adj x y <;> simp [SimpleGraph.adjMatrix_apply, hadj]
    have him : G.adjMatrix ℝ *ᵥ (fun x ↦ (v x).im) = μ • (fun x ↦ (v x).im) := by
      ext x
      have hx := congr_arg Complex.im (congr_fun hv x)
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Complex.im_sum, smul_eq_mul,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hx ⊢
      convert hx using 2 with y
      by_cases hadj : G.Adj x y <;> simp [SimpleGraph.adjMatrix_apply, hadj]
    have hfix_re := G.spectralProj_mulVec_eq_self hre
    have hfix_im := G.spectralProj_mulVec_eq_self him
    ext x
    apply Complex.ext
    · have hx := congr_fun hfix_re x
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofRealHom_eq_coe,
        Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero] at hx ⊢
      exact hx
    · have hx := congr_fun hfix_im x
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofRealHom_eq_coe,
        Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero] at hx ⊢
      exact hx

end SimpleGraphBridges

end Papers.arxiv_2609_14537
