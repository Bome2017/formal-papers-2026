module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed El Guide, Alaa El Ichi, Khalide
   Jbilou, Lothar Reichel, Hessah Alqahtani, "A Unified Trace-Optimization Framework for
   Multidimensionality Reduction", arXiv:2601.00729, https://arxiv.org/abs/2601.00729. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2601.00729/README.md.
-/

public import PaperLib.Analysis.Spectral.KyFanTrace
public import PaperLib.LinearAlgebra.Matrix.BlockEigenvalue
public import PaperLib.NumericalAnalysis.LinearAlgebra.TProduct.FrontalTrace
public import PaperLib.NumericalAnalysis.LinearAlgebra.TProduct.PositiveDefinite
public import PaperLib.NumericalAnalysis.LinearAlgebra.TProduct.TSVD

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Preliminaries on Third-Order Tensors and the t-Product (`arXiv:2601.00729`, Section 2)

Formalization of Section 2 (`\label{sec:preliminaries}`, lines 65–295) of Mohamed El Guide,
Alaa El Ichi, Khalide Jbilou, Lothar Reichel, and Hessah Alqahtani, *"A Unified
Trace-Optimization Framework for Multidimensionality Reduction"* (`arXiv:2601.00729v1`, compiled
`main.tex`), stated directly on the canonical third-order tensor
carrier `Fin p → Matrix m n R` from `PaperLib.NumericalAnalysis.LinearAlgebra.TProduct.*`,
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations and canonical re-exports

1. **Slices, fibers, and Frobenius geometry** (`main.tex` lines 73–91): canonical
   `Matrix.tHorizontalSlice`, `Matrix.tLateralSlice`, `Matrix.tColFiber`, `Matrix.tRowFiber`,
   `Matrix.tTubeFiber`, `Matrix.tFrobInner`, `Matrix.tFrobNormSq`, and `Matrix.tFrobNorm` from
   `TProduct.Defs` and `TProduct.FrontalTrace`.
2. **Conjugate-even vectors and mode-3 DFT symmetry** (`\eqref{even conj}`, `\eqref{dft8}`,
   `\eqref{f1}`): `IsConjugateEven`, `isConjugateEven_iff_half_range`, `isConjugateEven_dft_real`,
   `ifft_real_of_isConjugateEven`, `ifft_real_and_isConjugateEven`, `fft_real_conjugate_symmetry`,
   alongside `Matrix.dft_tCirc_real_dft_conjTranspose` and `Matrix.isConjSymmFreq_tFftReal`.
3. **t-Product, f-diagonality, and t-invertibility** (Definitions 2.1, 2.2, 2.3): canonical
   `Matrix.tMul`, `Matrix.tTranspose`, `Matrix.tIdentity`, `Matrix.IsTOrthogonal`,
   `Matrix.isTOrthogonal_iff_tFftReal_mem_unitaryGroup`, `Matrix.isFDiagonal_iff_tFftReal`,
   `Matrix.IsTInvertible`, `Matrix.isTInvertible_iff_exists_right_inv`, `Matrix.IsTSymmetric`,
   `Matrix.IsTPSD`, `Matrix.IsTPD`.
4. **Tensor SVD, eigentubes, eigenslices, and tensor f-diagonalization** (`\label{theosvd1}`,
   `\eqref{teig1}`, `\label{def16}`, lines 236–295): `Matrix.exists_orderedFullTSVD`,
   `Matrix.exists_economicTSVD`, `IsEigentubePair`, `isEigentubePair_iff_tFft`, `eigentube`,
   `eigentube_neg`, `spatialEigentube`, `tFftReal_spatialEigentube`, `eigentube_antitone`,
   `eigenvalues_pos_of_isTPD`, `eigentube_pos_of_isTPD`, `eigentube_nonneg_of_isTPSD`,
   `abs_eigentube_antitone_of_isTPSD`, `abs_eigentube_antitone_of_isTPD`,
   `exists_isEigentubePair_eigentube`, `IsFDiagonalizable`,
   `isEigentubePair_of_tMul_eq_tMul_fDiagonal`, `isFOrthogonallyDiagonalizable_of_isTSymmetric`,
   `isFDiagonalizable_of_isTSymmetric`, and `isFDiagonalizable_and_eigenvalues_pos_of_isTPD`.
-/

public section

open scoped BigOperators Matrix Kronecker ComplexOrder

namespace Papers.arxiv_2601_00729

open Matrix

/-! ### 1. Conjugate-Even Vectors and Mode-3 DFT Symmetry (`\eqref{even conj}`, `\eqref{f1}`) -/

section DiscreteFourierTransform

/-- A vector `v : Fin p → ℂ` (`[NeZero p]`) is **conjugate even** if `v 0` is real (`(v 0).im = 0`)
and `star (v k) = v (-k)` for all `k : Fin p` (`\eqref{even conj}`). -/
def IsConjugateEven {p : ℕ} [NeZero p] (v : Fin p → ℂ) : Prop :=
  (v 0).im = 0 ∧ ∀ k : Fin p, star (v k) = v (-k)

theorem isConjugateEven_def {p : ℕ} [NeZero p] (v : Fin p → ℂ) :
    IsConjugateEven v ↔ (v 0).im = 0 ∧ ∀ k : Fin p, star (v k) = v (-k) :=
  Iff.rfl

@[simp, grind =]
theorem isConjugateEven_iff {p : ℕ} [NeZero p] (v : Fin p → ℂ) :
    IsConjugateEven v ↔ (v 0).im = 0 ∧ ∀ k : Fin p, star (v k) = v (-k) :=
  Iff.rfl

/-- Equivalence of `IsConjugateEven` with the half-range condition `1 ≤ k ≤ p / 2`
(`\eqref{even conj}`). -/
theorem isConjugateEven_iff_half_range {p : ℕ} [NeZero p] (v : Fin p → ℂ) :
    IsConjugateEven v ↔
      (v 0).im = 0 ∧ ∀ k : Fin p, 1 ≤ k.1 → k.1 ≤ p / 2 → star (v k) = v (-k) := by
  refine ⟨fun ⟨h0, hall⟩ ↦ ⟨h0, fun k _ _ ↦ hall k⟩, fun ⟨h0, hhalf⟩ ↦ ⟨h0, fun k ↦ ?_⟩⟩
  by_cases hk0 : k = 0
  · subst hk0
    rw [neg_zero]
    exact Complex.conj_eq_iff_im.mpr h0
  · have hkpos : 1 ≤ k.1 := Nat.one_le_iff_ne_zero.mpr (fun h ↦ hk0 (Fin.ext h))
    have hneg_val : (-k : Fin p).1 = p - k.1 := by simp [Fin.val_neg, hk0]
    by_cases hle : k.1 ≤ p / 2
    · exact hhalf k hkpos hle
    · by_cases hmid : (-k : Fin p) = k
      · have hneg_pos : 1 ≤ (-k : Fin p).1 := by rw [hmid]; exact hkpos
        have hneg_le : (-k : Fin p).1 ≤ p / 2 := by
          have hklt : k.1 < p := k.2
          have heq : (-k : Fin p).1 = k.1 := congrArg Fin.val hmid
          omega
        have hstep := hhalf (-k) hneg_pos hneg_le
        rwa [hmid] at hstep
      · have hneg_pos : 1 ≤ (-k : Fin p).1 := by
          have hklt : k.1 < p := k.2
          omega
        have hneg_le : (-k : Fin p).1 ≤ p / 2 := by
          have hklt : k.1 < p := k.2
          have hneglt : (-k : Fin p).1 < p := (-k).2
          omega
        have hstep := hhalf (-k) hneg_pos hneg_le
        rw [neg_neg] at hstep
        exact star_eq_iff_star_eq.mp hstep

private lemma dftMatrix_symm {p : ℕ} (k r : Fin p) :
    dftMatrix p k r = dftMatrix p r k := by
  simp only [dftMatrix_apply]
  congr 2
  ring

private lemma dftMatrix_neg_left {p : ℕ} [NeZero p] (k r : Fin p) :
    dftMatrix p (-k) r = star (dftMatrix p k r) := by
  have hdvd : (p : ℤ) ∣ (((-k : Fin p).1 : ℤ) - (-(k.1 : ℤ))) := by
    have hmod : (((-k : Fin p).1 + k.1) % p : ℕ) = 0 := by
      rw [← Fin.val_add, neg_add_cancel, Fin.val_zero]
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
    refine ⟨(q : ℤ), ?_⟩
    have hq' : (((-k : Fin p).1 : ℤ) + (k.1 : ℤ)) = (p : ℤ) * (q : ℤ) := by exact_mod_cast hq
    linarith
  obtain ⟨m, hm⟩ := hdvd
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hcast : (((-k : Fin p).1 : ℂ)) = -(k : ℂ) + (p : ℂ) * (m : ℂ) := by
    have : ((-k : Fin p).1 : ℤ) = -(k.1 : ℤ) + (p : ℤ) * m := by linarith
    exact_mod_cast this
  have hexp :
      Complex.exp (-2 * Real.pi * Complex.I * ((-k : Fin p).1 : ℂ) * (r : ℂ) / (p : ℂ)) =
        Complex.exp (-2 * Real.pi * Complex.I * (-(k : ℂ)) * (r : ℂ) / (p : ℂ)) := by
    rw [hcast,
      show -2 * Real.pi * Complex.I * (-(k : ℂ) + (p : ℂ) * (m : ℂ)) * (r : ℂ) / (p : ℂ) =
          (-m * (r : ℤ) : ℤ) * (2 * Real.pi * Complex.I) +
            (-2 * Real.pi * Complex.I * (-(k : ℂ)) * (r : ℂ) / (p : ℂ)) by
        push_cast
        field_simp [hp]
        ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  simp only [dftMatrix_apply, RCLike.star_def, map_mul, map_inv₀, Complex.conj_ofReal,
    ← Complex.exp_conj]
  congr 1
  refine hexp.trans ?_
  congr 1
  simp only [map_div₀, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_natCast, map_ofNat]
  ring

private lemma dftMatrix_conjTranspose_neg_right {p : ℕ} [NeZero p] (r k : Fin p) :
    (dftMatrix p)ᴴ r (-k) = star ((dftMatrix p)ᴴ r k) := by
  simp only [Matrix.conjTranspose_apply, dftMatrix_neg_left, star_star]

private lemma dftMatrix_conjTranspose_neg_left {p : ℕ} [NeZero p] (r k : Fin p) :
    (dftMatrix p)ᴴ (-r) k = (dftMatrix p)ᴴ r (-k) := by
  simp only [Matrix.conjTranspose_apply]
  rw [dftMatrix_symm k (-r), dftMatrix_neg_left, star_star, dftMatrix_symm r k, dftMatrix_neg_left,
    star_star]

/-- The DFT `dftMatrix p *ᵥ v` of a real vector `v : Fin p → ℝ` is conjugate even
(`\eqref{even conj}`). -/
theorem isConjugateEven_dft_real {p : ℕ} [NeZero p] (v : Fin p → ℝ) :
    IsConjugateEven ((dftMatrix p) *ᵥ (fun k ↦ (v k : ℂ))) := by
  have hall : ∀ k : Fin p,
      star (((dftMatrix p) *ᵥ (fun r ↦ (v r : ℂ))) k) =
        ((dftMatrix p) *ᵥ (fun r ↦ (v r : ℂ))) (-k) := by
    intro k
    simp only [Matrix.mulVec, dotProduct, RCLike.star_def, map_sum, map_mul,
      Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← RCLike.star_def, dftMatrix_neg_left]
  refine ⟨?_, hall⟩
  have h0 := hall 0
  rw [neg_zero] at h0
  exact Complex.conj_eq_iff_im.mp h0

/-- The inverse DFT `(dftMatrix p)ᴴ *ᵥ v` of any conjugate-even vector `v : Fin p → ℂ` has
purely real entries. -/
theorem ifft_real_of_isConjugateEven {p : ℕ} [NeZero p] {v : Fin p → ℂ}
    (hv : IsConjugateEven v) (r : Fin p) :
    (((dftMatrix p)ᴴ *ᵥ v) r).im = 0 := by
  refine Complex.conj_eq_iff_im.mp ?_
  calc
    star (((dftMatrix p)ᴴ *ᵥ v) r)
      = ∑ k : Fin p, star ((dftMatrix p)ᴴ r k) * star (v k) := by
          simp [Matrix.mulVec, dotProduct]
    _ = ∑ k : Fin p, (dftMatrix p)ᴴ r (-k) * v (-k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [dftMatrix_conjTranspose_neg_right, hv.2 k]
    _ = ((dftMatrix p)ᴴ *ᵥ v) r := by
          simp only [Matrix.mulVec, dotProduct]
          exact Fintype.sum_equiv (Equiv.neg (Fin p)) _ _ fun _ ↦ rfl

/-- If `v : Fin p → ℂ` is both real and conjugate even, then its inverse DFT `(dftMatrix p)ᴴ *ᵥ v`
is also real and conjugate even (`main.tex`, lines 113–115). -/
theorem ifft_real_and_isConjugateEven {p : ℕ} [NeZero p] {v : Fin p → ℂ}
    (hreal : ∀ k : Fin p, (v k).im = 0) (heven : IsConjugateEven v) :
    (∀ r : Fin p, (((dftMatrix p)ᴴ *ᵥ v) r).im = 0) ∧
      IsConjugateEven ((dftMatrix p)ᴴ *ᵥ v) := by
  have hw_real : ∀ r : Fin p, (((dftMatrix p)ᴴ *ᵥ v) r).im = 0 :=
    ifft_real_of_isConjugateEven heven
  have hv_even : ∀ k : Fin p, v (-k) = v k := fun k ↦ by
    rw [← heven.2 k]
    exact Complex.conj_eq_iff_im.mpr (hreal k)
  refine ⟨hw_real, hw_real 0, fun r ↦ ?_⟩
  calc
    star (((dftMatrix p)ᴴ *ᵥ v) r)
      = ((dftMatrix p)ᴴ *ᵥ v) r := Complex.conj_eq_iff_im.mpr (hw_real r)
    _ = ∑ k : Fin p, (dftMatrix p)ᴴ r (-k) * v (-k) := by
          simp only [Matrix.mulVec, dotProduct]
          exact (Fintype.sum_equiv (Equiv.neg (Fin p)) _ _ fun _ ↦ rfl).symm
    _ = ∑ k : Fin p, (dftMatrix p)ᴴ (-r) k * v k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [dftMatrix_conjTranspose_neg_left, hv_even k]
    _ = ((dftMatrix p)ᴴ *ᵥ v) (-r) := rfl

/-- Conjugate symmetry of the mode-3 FFT of a real third-order tensor (`\eqref{f1}`): the zeroth
frontal slice is purely real (`im = 0`), and `(tFftReal A k).map star = tFftReal A (-k)`. -/
theorem fft_real_conjugate_symmetry {m n p : ℕ} [NeZero p] (A : Fin p → Matrix (Fin m) (Fin n) ℝ) :
    (∀ (i : Fin m) (j : Fin n), (tFftReal A 0 i j).im = 0) ∧
      ∀ k : Fin p, (tFftReal A k).map star = tFftReal A (-k) := by
  have hcs := isConjSymmFreq_tFftReal A
  exact ⟨fun i j ↦ hcs.im_eq_zero_of_neg_eq neg_zero i j, fun k ↦ (hcs k).symm⟩

end DiscreteFourierTransform

/-! ### 2. Eigentubes and Tensor f-Diagonalization (`\eqref{teig1}`, `\label{def16}`) -/

section EigentubesAndFDiagonalization

/-- **Theorem 2.4 (`\label{theosvd1}`, ordered full t-SVD)**: for any real third-order tensor
`A : Fin p → Matrix (Fin m) (Fin n) ℝ` (`[NeZero p]`), there exist t-orthogonal tensors
`U : Fin p → Matrix (Fin m) (Fin m) ℝ` and `V : Fin p → Matrix (Fin n) (Fin n) ℝ` and an
f-diagonal tensor `S : Fin p → Matrix (Fin m) (Fin n) ℝ` such that
`A = tMul (tMul U S) (tTranspose V)` (wrapper around `Matrix.exists_orderedFullTSVD`). -/
theorem exists_orderedFullTSVD {m n p : ℕ} [NeZero p]
    (A : Fin p → Matrix (Fin m) (Fin n) ℝ) :
    ∃ (U : Fin p → Matrix (Fin m) (Fin m) ℝ)
      (S : Fin p → Matrix (Fin m) (Fin n) ℝ)
      (V : Fin p → Matrix (Fin n) (Fin n) ℝ),
      IsTOrthogonal U ∧ IsTOrthogonal V ∧ IsFDiagonal S ∧
        A = tMul (tMul U S) (tTranspose V) := by
  obtain ⟨U, S, V, h⟩ := Matrix.exists_orderedFullTSVD A
  unfold IsOrderedFullTSVD at h
  rcases h with ⟨hfull, _⟩
  unfold IsFullTSVD at hfull
  rcases hfull with ⟨hU, hS, hV, hA⟩
  exact ⟨U, S, V, hU, hV, hS, hA⟩

/-- Transport `Matrix.IsHermitian` across propositional equality. -/
theorem isHermitian_of_eq {m : ℕ} {M₁ M₂ : Matrix (Fin m) (Fin m) ℂ}
    (hM : M₂.IsHermitian) (h : M₁ = M₂) : M₁.IsHermitian :=
  h ▸ hM

/-- Congruence of `Matrix.IsHermitian.eigenvalues₀` across equal Hermitian matrices. -/
theorem eigenvalues₀_congr {m : ℕ} {A₁ A₂ : Matrix (Fin m) (Fin m) ℂ}
    (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian) (h : A₁ = A₂) :
    hA₁.eigenvalues₀ = hA₂.eigenvalues₀ := by
  subst h
  rfl

/-- Entrywise conjugation preserves sorted Hermitian eigenvalues `eigenvalues₀`. -/
theorem eigenvalues₀_map_star {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.IsHermitian) (hAs : (A.map star).IsHermitian) :
    hAs.eigenvalues₀ = hA.eigenvalues₀ := by
  let U : Matrix (Fin m) (Fin m) ℂ := (hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)
  have hU_left : Uᴴ * U = 1 := by
    simpa only [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hA_spec : A = U * diagonal (RCLike.ofReal ∘ hA.eigenvalues) * Uᴴ := by
    have hs := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hs
    exact hs
  let Us : Matrix (Fin m) (Fin m) ℂ := U.map star
  have hUs_left : Usᴴ * Us = 1 := by
    ext i j
    have hij := congrFun (congrFun hU_left i) j
    simp only [Us, Matrix.mul_apply, conjTranspose_apply, Matrix.map_apply, star_star,
      Matrix.one_apply] at hij ⊢
    have hconj : ∑ k : Fin m, U k i * star (U k j) =
        star (∑ k : Fin m, star (U k i) * U k j) := by
      simp only [star_sum, star_mul', star_star]
    rw [hconj, hij]
    split_ifs <;> simp
  have hAs_spec :
      A.map star = Us * diagonal (RCLike.ofReal ∘ hA.eigenvalues) * Usᴴ := by
    ext i j
    have hij := congrFun (congrFun hA_spec i) j
    simp only [Us, Matrix.map_apply, Matrix.mul_apply, diagonal_apply, Function.comp_apply,
      conjTranspose_apply, star_star] at hij ⊢
    rw [hij]
    simp only [star_sum, star_mul', star_star]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    split_ifs with hkl
    · subst hkl
      simp [RCLike.star_def]
    · simp
  have hchar : (A.map star).charpoly =
      ∏ i : Fin m, (Polynomial.X - Polynomial.C ((hA.eigenvalues i : ℝ) : ℂ)) := by
    conv_lhs =>
      rw [hAs_spec, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hUs_left, Matrix.one_mul]
    simp [Matrix.charpoly_diagonal]
  have hroots : (A.map star).charpoly.roots =
      Multiset.map (RCLike.ofReal ∘ hA.eigenvalues) Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod]
    · simp
    · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero _
  have hchar_orig : A.charpoly =
      ∏ i : Fin m, (Polynomial.X - Polynomial.C ((hA.eigenvalues i : ℝ) : ℂ)) := by
    conv_lhs =>
      rw [hA_spec, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU_left, Matrix.one_mul]
    simp [Matrix.charpoly_diagonal]
  have hroots_orig : A.charpoly.roots =
      Multiset.map (RCLike.ofReal ∘ hA.eigenvalues) Finset.univ.val := by
    rw [hchar_orig, Polynomial.roots_prod]
    · simp
    · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero _
  have hsort1 := hAs.sort_roots_charpoly_eq_eigenvalues₀
  have hsort2 := hA.sort_roots_charpoly_eq_eigenvalues₀
  rw [hroots] at hsort1
  rw [hroots_orig] at hsort2
  have hlist : List.ofFn hAs.eigenvalues₀ = List.ofFn hA.eigenvalues₀ :=
    hsort1.symm.trans hsort2
  ext i
  exact congrFun (List.ofFn_injective hlist) i

/-- Complex embedding preserves sorted Hermitian eigenvalues `eigenvalues₀`. -/
theorem eigenvalues₀_map_ofReal {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) (hAc : (A.map Complex.ofReal).IsHermitian) :
    hAc.eigenvalues₀ = hA.eigenvalues₀ := by
  let U : Matrix (Fin m) (Fin m) ℝ := (hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
  have hU_left : Uᴴ * U = 1 := by
    simpa only [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hA_spec : A = U * diagonal (RCLike.ofReal ∘ hA.eigenvalues) * Uᴴ := by
    have hs := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hs
    exact hs
  let Uc : Matrix (Fin m) (Fin m) ℂ := U.map Complex.ofReal
  have hUc_left : Ucᴴ * Uc = 1 := by
    ext i j
    have hij := congrFun (congrFun hU_left i) j
    simp only [Uc, Matrix.mul_apply, conjTranspose_apply, Matrix.map_apply, RCLike.star_def,
      star_trivial, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
      Matrix.one_apply] at hij ⊢
    rw [hij]
    split_ifs <;> simp
  have hAc_spec :
      A.map Complex.ofReal = Uc * diagonal (RCLike.ofReal ∘ hA.eigenvalues) * Ucᴴ := by
    ext i j
    have hij := congrFun (congrFun hA_spec i) j
    simp only [Uc, Matrix.map_apply, Matrix.mul_apply, diagonal_apply, Function.comp_apply,
      conjTranspose_apply, RCLike.star_def, star_trivial, Complex.conj_ofReal] at hij ⊢
    rw [hij]
    simp only [Complex.ofReal_sum, Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    split_ifs <;> simp
  have hchar : (A.map Complex.ofReal).charpoly =
      ∏ i : Fin m, (Polynomial.X - Polynomial.C ((hA.eigenvalues i : ℝ) : ℂ)) := by
    conv_lhs =>
      rw [hAc_spec, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hUc_left, Matrix.one_mul]
    simp [Matrix.charpoly_diagonal]
  have hroots : (A.map Complex.ofReal).charpoly.roots =
      Multiset.map (RCLike.ofReal ∘ hA.eigenvalues) Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod]
    · simp
    · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero _
  have hchar_real : A.charpoly =
      ∏ i : Fin m, (Polynomial.X - Polynomial.C (hA.eigenvalues i)) := by
    conv_lhs =>
      rw [hA_spec, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU_left, Matrix.one_mul]
    simp [Matrix.charpoly_diagonal]
  have hroots_real : A.charpoly.roots =
      Multiset.map (RCLike.ofReal ∘ hA.eigenvalues) Finset.univ.val := by
    rw [hchar_real, Polynomial.roots_prod]
    · simp
    · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero _
  have hsort1 := hAc.sort_roots_charpoly_eq_eigenvalues₀
  have hsort2 := hA.sort_roots_charpoly_eq_eigenvalues₀
  rw [hroots, Multiset.map_map] at hsort1
  rw [hroots_real, Multiset.map_map] at hsort2
  have hfn :
      (RCLike.re ∘ ((RCLike.ofReal : ℝ → ℂ) ∘ hA.eigenvalues)) =
        (RCLike.re ∘ ((RCLike.ofReal : ℝ → ℝ) ∘ hA.eigenvalues)) := by
    ext i
    simp
  rw [hfn] at hsort1
  have hlist : List.ofFn hAc.eigenvalues₀ = List.ofFn hA.eigenvalues₀ :=
    hsort1.symm.trans hsort2
  ext i
  exact congrFun (List.ofFn_injective hlist) i

/-- A slicewise self-conjugate complex matrix `M.map star = M` is the complex embedding of a real
matrix. -/
theorem exists_real_slice_of_map_star_eq {m n : ℕ}
    {M : Matrix (Fin m) (Fin n) ℂ} (hM : M.map star = M) :
    ∃ M_real : Matrix (Fin m) (Fin n) ℝ, M_real.map Complex.ofReal = M := by
  refine ⟨M.map Complex.re, ?_⟩
  ext i j
  have him : (M i j).im = 0 :=
    Complex.conj_eq_iff_im.mp (congrFun (congrFun hM i) j)
  exact Complex.ext rfl him.symm

/-- Equation `\eqref{teig1}`: `lam : Fin p → Matrix (Fin 1) (Fin 1) ℂ` is an eigentube of
`A : Fin p → Matrix (Fin m) (Fin m) ℝ` corresponding to the eigen-lateral slice
`v : Fin p → Matrix (Fin m) (Fin 1) ℂ` if `tMul (tComplexOfReal A) v = tMul v lam`. -/
def IsEigentubePair {m p : ℕ} (A : Fin p → Matrix (Fin m) (Fin m) ℝ)
    (v : Fin p → Matrix (Fin m) (Fin 1) ℂ) (lam : Fin p → Matrix (Fin 1) (Fin 1) ℂ) : Prop :=
  tMul (tComplexOfReal A) v = tMul v lam

theorem isEigentubePair_def {m p : ℕ} (A : Fin p → Matrix (Fin m) (Fin m) ℝ)
    (v : Fin p → Matrix (Fin m) (Fin 1) ℂ) (lam : Fin p → Matrix (Fin 1) (Fin 1) ℂ) :
    IsEigentubePair A v lam ↔ tMul (tComplexOfReal A) v = tMul v lam :=
  Iff.rfl

@[simp, grind =]
theorem isEigentubePair_iff {m p : ℕ} (A : Fin p → Matrix (Fin m) (Fin m) ℝ)
    (v : Fin p → Matrix (Fin m) (Fin 1) ℂ) (lam : Fin p → Matrix (Fin 1) (Fin 1) ℂ) :
    IsEigentubePair A v lam ↔ tMul (tComplexOfReal A) v = tMul v lam :=
  Iff.rfl

/-- Slicewise Fourier characterization of `IsEigentubePair`:
`tMul (tComplexOfReal A) v = tMul v lam` holds iff for every `ξ : Fin p`, the `ξ`-th Fourier
column of `v` is an eigenvector of `tFftReal A ξ` with eigenvalue `tFft lam ξ 0 0`. -/
theorem isEigentubePair_iff_tFft {m p : ℕ} [NeZero p]
    (A : Fin p → Matrix (Fin m) (Fin m) ℝ)
    (v : Fin p → Matrix (Fin m) (Fin 1) ℂ) (lam : Fin p → Matrix (Fin 1) (Fin 1) ℂ) :
    IsEigentubePair A v lam ↔
      ∀ ξ : Fin p,
        tFftReal A ξ *ᵥ (fun i ↦ tFft v ξ i 0) =
          (tFft lam ξ 0 0) • (fun i ↦ tFft v ξ i 0) := by
  rw [isEigentubePair_iff, ← tFft_inj]
  refine ⟨fun h ξ ↦ ?_, fun h ↦ funext fun ξ ↦ ?_⟩
  · have hξ := congrFun h ξ
    rw [tFft_tMul, tFft_tMul] at hξ
    ext i
    have hi := congrFun (congrFun hξ i) 0
    simpa [tFftReal_def, Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_one, mul_comm] using hi
  · rw [tFft_tMul, tFft_tMul]
    ext i c
    fin_cases c
    have hi := congrFun (h ξ) i
    simpa [tFftReal_def, Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_one, mul_comm] using hi

/-- The `j`-th Fourier-domain ordered eigentube `lam_j : Fin p → Matrix (Fin 1) (Fin 1) ℝ` of a
t-symmetric tensor `A : Fin p → Matrix (Fin m) (Fin m) ℝ`, recording the `j`-th largest
eigenvalue of each Fourier frontal slice (`\label{teig1}`, `\eqref{etube}`). -/
noncomputable def eigentube {m p : ℕ} [NeZero p] {A : Fin p → Matrix (Fin m) (Fin m) ℝ}
    (hA : IsTSymmetric A) (j : Fin m) : Fin p → Matrix (Fin 1) (Fin 1) ℝ :=
  fun ξ ↦ Matrix.of fun _ _ ↦
    (isTSymmetric_iff_tFftReal_isHermitian.mp hA ξ).eigenvalues₀
      (Fin.cast (Fintype.card_fin m).symm j)

theorem eigentube_def {m p : ℕ} [NeZero p] {A : Fin p → Matrix (Fin m) (Fin m) ℝ}
    (hA : IsTSymmetric A) (j : Fin m) :
    eigentube hA j = fun ξ ↦ Matrix.of fun _ _ ↦
      (isTSymmetric_iff_tFftReal_isHermitian.mp hA ξ).eigenvalues₀
        (Fin.cast (Fintype.card_fin m).symm j) := by
  rfl

@[simp, grind =]
theorem eigentube_apply {m p : ℕ} [NeZero p] {A : Fin p → Matrix (Fin m) (Fin m) ℝ}
    (hA : IsTSymmetric A) (j : Fin m) (ξ : Fin p) (r c : Fin 1) :
    eigentube hA j ξ r c =
      (isTSymmetric_iff_tFftReal_isHermitian.mp hA ξ).eigenvalues₀
        (Fin.cast (Fintype.card_fin m).symm j) := by
  rfl

/-- Symmetry of Fourier-slice eigenvalues of a real t-symmetric tensor under `ξ ↦ -ξ`. -/
theorem eigentube_neg {m p : ℕ} [NeZero p] {A : Fin p → Matrix (Fin m) (Fin m) ℝ}
    (hA : IsTSymmetric A) (j : Fin m) (ξ : Fin p) :
    eigentube hA j (-ξ) 0 0 = eigentube hA j ξ 0 0 := by
  have hconj : (tFftReal A ξ).map star = tFftReal A (-ξ) := (isConjSymmFreq_tFftReal A ξ).symm
  have hHerm := isTSymmetric_iff_tFftReal_isHermitian.mp hA
  have hAc : ((tFftReal A ξ).map star).IsHermitian := isHermitian_of_eq (hHerm (-ξ)) hconj
  have hev1 := eigenvalues₀_map_star (hHerm ξ) hAc
  have hev2 := eigenvalues₀_congr hAc (hHerm (-ξ)) hconj
  simpa only [eigentube_apply] using
    congrFun (hev2.symm.trans hev1) (Fin.cast (Fintype.card_fin m).symm j)

/-- The spatial `j`-th eigentube of a t-symmetric tensor `A`, obtained by mode-3 inverse DFT of
`eigentube hA j` so that its `ξ`-th Fourier slice equals `(eigentube hA j ξ 0 0 : ℂ)` and
satisfies `\eqref{teig1}`. -/
noncomputable def spatialEigentube {m p : ℕ} [NeZero p] {A : Fin p → Matrix (Fin m) (Fin m) ℝ}
    (hA : IsTSymmetric A) (j : Fin m) : Fin p → Matrix (Fin 1) (Fin 1) ℝ :=
  tIfftReal fun ξ ↦ Matrix.of fun _ _ ↦ (eigentube hA j ξ 0 0 : ℂ)

theorem spatialEigentube_def {m p : ℕ} [NeZero p] {A : Fin p → Matrix (Fin m) (Fin m) ℝ}
    (hA : IsTSymmetric A) (j : Fin m) :
    spatialEigentube hA j =
      tIfftReal fun ξ ↦ Matrix.of fun _ _ ↦ (eigentube hA j ξ 0 0 : ℂ) := by
  rfl

/-- The `ξ`-th Fourier frontal slice of `spatialEigentube hA j` has entry `eigentube hA j ξ 0 0`.
-/
theorem tFftReal_spatialEigentube {m p : ℕ} [NeZero p]
    {A : Fin p → Matrix (Fin m) (Fin m) ℝ} (hA : IsTSymmetric A) (ξ : Fin p) (j : Fin m) :
    tFftReal (spatialEigentube hA j) ξ = Matrix.of fun _ _ ↦ (eigentube hA j ξ 0 0 : ℂ) := by
  have hcs : IsConjSymmFreq fun r ↦ Matrix.of fun (_ _ : Fin 1) ↦ (eigentube hA j r 0 0 : ℂ) :=
    fun r ↦ by
      ext _ _
      simp only [Matrix.map_apply, Matrix.of_apply, RCLike.star_def, Complex.conj_ofReal,
        eigentube_neg]
  rw [spatialEigentube_def]
  exact congrFun (tFftReal_tIfftReal_of_isConjSymmFreq hcs) ξ

/-- Along each Fourier frontal slice `ξ : Fin p`, the eigentubes of a t-symmetric tensor are
ordered in non-increasing order `λ_0(Â_ξ) ≥ λ_1(Â_ξ) ≥ ... ≥ λ_{m-1}(Â_ξ)`. -/
theorem eigentube_antitone {m p : ℕ} [NeZero p] {A : Fin p → Matrix (Fin m) (Fin m) ℝ}
    (hA : IsTSymmetric A) (ξ : Fin p) :
    Antitone fun j : Fin m ↦ eigentube hA j ξ 0 0 :=
  fun _ _ hj ↦ (isTSymmetric_iff_tFftReal_isHermitian.mp hA ξ).eigenvalues₀_antitone hj

/-- For a T-PD tensor `A`, every unsorted eigenvalue `(hHerm ξ).eigenvalues j` is strictly positive.
-/
theorem eigenvalues_pos_of_isTPD {m p : ℕ} [NeZero p] {A : Fin p → Matrix (Fin m) (Fin m) ℝ}
    (hA : IsTPD A) (j : Fin m) (ξ : Fin p) :
    0 < (isTSymmetric_iff_tFftReal_isHermitian.mp hA.isTSymmetric ξ).eigenvalues j :=
  (hA.posDef ξ).eigenvalues_pos j

/-- For a T-PD tensor `A`, every eigentube entry `eigentube hA.isTSymmetric j ξ 0 0` is strictly
positive (`main.tex`, lines 291–294). -/
theorem eigentube_pos_of_isTPD {m p : ℕ} [NeZero p] {A : Fin p → Matrix (Fin m) (Fin m) ℝ}
    (hA : IsTPD A) (j : Fin m) (ξ : Fin p) :
    0 < eigentube hA.isTSymmetric j ξ 0 0 := by
  let e : Fin (Fintype.card (Fin m)) ≃ Fin m :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
  have heq : eigentube hA.isTSymmetric j ξ 0 0 =
      (isTSymmetric_iff_tFftReal_isHermitian.mp hA.isTSymmetric ξ).eigenvalues
        (e (Fin.cast (Fintype.card_fin m).symm j)) := by
    simp [e, eigentube_apply, Matrix.IsHermitian.eigenvalues]
  rw [heq]
  exact eigenvalues_pos_of_isTPD hA _ ξ

/-- For a T-PSD tensor `A`, every eigentube entry is nonnegative. -/
theorem eigentube_nonneg_of_isTPSD {m p : ℕ} [NeZero p] {A : Fin p → Matrix (Fin m) (Fin m) ℝ}
    (hA : IsTPSD A) (j : Fin m) (ξ : Fin p) :
    0 ≤ eigentube hA.isTSymmetric j ξ 0 0 := by
  let e : Fin (Fintype.card (Fin m)) ≃ Fin m :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
  let idx : Fin m := e (Fin.cast (Fintype.card_fin m).symm j)
  have heq : eigentube hA.isTSymmetric j ξ 0 0 =
      (isTSymmetric_iff_tFftReal_isHermitian.mp hA.isTSymmetric ξ).eigenvalues idx := by
    simp [e, idx, eigentube_apply, Matrix.IsHermitian.eigenvalues]
  rw [heq]
  exact (isTPSD_iff_tFftReal_posSemidef.mp hA ξ).eigenvalues_nonneg idx

/-- For a T-PSD tensor `A`, the magnitudes of the eigentubes are ordered in descending order
`|λ_1(Â_ξ)| ≥ ... ≥ |λ_m(Â_ξ)|` (`\label{teig1}`). -/
theorem abs_eigentube_antitone_of_isTPSD {m p : ℕ} [NeZero p]
    {A : Fin p → Matrix (Fin m) (Fin m) ℝ} (hA : IsTPSD A) (ξ : Fin p) :
    Antitone fun j : Fin m ↦ |eigentube hA.isTSymmetric j ξ 0 0| := by
  intro j₁ j₂ hj
  dsimp only
  rw [abs_of_nonneg (eigentube_nonneg_of_isTPSD hA j₁ ξ),
    abs_of_nonneg (eigentube_nonneg_of_isTPSD hA j₂ ξ)]
  exact eigentube_antitone hA.isTSymmetric ξ hj

/-- For a T-PD tensor `A`, the magnitudes of the eigentubes are ordered in descending order
`|λ_1(Â_ξ)| ≥ ... ≥ |λ_m(Â_ξ)|` (`\label{teig1}`). -/
theorem abs_eigentube_antitone_of_isTPD {m p : ℕ} [NeZero p]
    {A : Fin p → Matrix (Fin m) (Fin m) ℝ} (hA : IsTPD A) (ξ : Fin p) :
    Antitone fun j : Fin m ↦ |eigentube hA.isTSymmetric j ξ 0 0| :=
  abs_eigentube_antitone_of_isTPSD hA.isTPSD ξ

/-- Every ordered spatial eigentube `spatialEigentube hA j` of a t-symmetric tensor `A` admits a
unit-norm Fourier eigen-lateral slice `v : Fin p → Matrix (Fin m) (Fin 1) ℂ` satisfying
`IsEigentubePair A v (tComplexOfReal (spatialEigentube hA j))` (`\label{teig1}`, `\eqref{teig1}`).
-/
theorem exists_isEigentubePair_eigentube {m p : ℕ} [NeZero p]
    {A : Fin p → Matrix (Fin m) (Fin m) ℝ} (hA : IsTSymmetric A) (j : Fin m) :
    ∃ v : Fin p → Matrix (Fin m) (Fin 1) ℂ,
      (∀ ξ : Fin p,
        star (fun i ↦ tFft v ξ i 0) ⬝ᵥ (fun i ↦ tFft v ξ i 0) = 1) ∧
      IsEigentubePair A v (tComplexOfReal (spatialEigentube hA j)) := by
  have hHerm := isTSymmetric_iff_tFftReal_isHermitian.mp hA
  let e : Fin (Fintype.card (Fin m)) ≃ Fin m :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
  let idx : Fin m := e (Fin.cast (Fintype.card_fin m).symm j)
  let Vhat : Fin p → Matrix (Fin m) (Fin 1) ℂ := fun ξ ↦
    Matrix.of fun i _ ↦ ((hHerm ξ).eigenvectorBasis idx : Fin m → ℂ) i
  let v : Fin p → Matrix (Fin m) (Fin 1) ℂ := tIfft Vhat
  have hv_fft : ∀ ξ : Fin p, tFft v ξ = Vhat ξ := fun ξ ↦ congrFun (tFft_tIfft Vhat) ξ
  have hcol : ∀ ξ : Fin p, (fun i ↦ tFft v ξ i 0) =
      ((hHerm ξ).eigenvectorBasis idx : Fin m → ℂ) := by
    intro ξ
    ext i
    simpa [Vhat] using congrFun (congrFun (hv_fft ξ) i) 0
  refine ⟨v, fun ξ ↦ ?_, (isEigentubePair_iff_tFft A v _).mpr fun ξ ↦ ?_⟩
  · have horth := (hHerm ξ).eigenvectorBasis.orthonormal.1 idx
    have hinner :
        inner ℂ ((hHerm ξ).eigenvectorBasis idx) ((hHerm ξ).eigenvectorBasis idx) = (1 : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, horth]
      norm_num
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
    rw [hcol ξ]
    exact (dotProduct_comm _ _).symm.trans hinner
  · have hev := (hHerm ξ).mulVec_eigenvectorBasis idx
    have hlam : tFft (tComplexOfReal (spatialEigentube hA j)) ξ 0 0 =
        ((hHerm ξ).eigenvalues idx : ℂ) := by
      change tFftReal (spatialEigentube hA j) ξ 0 0 = _
      rw [tFftReal_spatialEigentube]
      simp [eigentube_apply, idx, Matrix.IsHermitian.eigenvalues, e]
    rw [hcol ξ, hlam]
    simpa [RCLike.ofReal_eq_complex_ofReal] using hev

/-- Definition `def16` (Tensor f-diagonalization): a square real tensor
`A : Fin p → Matrix (Fin m) (Fin m) ℝ` is **f-diagonalizable** if there exist tensors
`P, Pinv, D : Fin p → Matrix (Fin m) (Fin m) ℝ` such that `tMul P Pinv = tIdentity (Fin m) p ℝ`,
`tMul Pinv P = tIdentity (Fin m) p ℝ`, `IsFDiagonal D`, and `A = tMul (tMul P D) Pinv`. -/
def IsFDiagonalizable {m p : ℕ} [NeZero p] (A : Fin p → Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∃ (P Pinv D : Fin p → Matrix (Fin m) (Fin m) ℝ),
    tMul P Pinv = tIdentity (Fin m) p ℝ ∧ tMul Pinv P = tIdentity (Fin m) p ℝ ∧
    IsFDiagonal D ∧ A = tMul (tMul P D) Pinv

theorem isFDiagonalizable_def {m p : ℕ} [NeZero p] (A : Fin p → Matrix (Fin m) (Fin m) ℝ) :
    IsFDiagonalizable A ↔
      ∃ (P Pinv D : Fin p → Matrix (Fin m) (Fin m) ℝ),
        tMul P Pinv = tIdentity (Fin m) p ℝ ∧ tMul Pinv P = tIdentity (Fin m) p ℝ ∧
        IsFDiagonal D ∧ A = tMul (tMul P D) Pinv :=
  Iff.rfl

@[simp, grind =]
theorem isFDiagonalizable_iff {m p : ℕ} [NeZero p] (A : Fin p → Matrix (Fin m) (Fin m) ℝ) :
    IsFDiagonalizable A ↔
      ∃ (P Pinv D : Fin p → Matrix (Fin m) (Fin m) ℝ),
        tMul P Pinv = tIdentity (Fin m) p ℝ ∧ tMul Pinv P = tIdentity (Fin m) p ℝ ∧
        IsFDiagonal D ∧ A = tMul (tMul P D) Pinv :=
  Iff.rfl

/-- Connection between tensor f-diagonalization (`\label{def16}`) and eigentube pairs
(`\eqref{teig1}`): if `tMul A P = tMul P D` with `IsFDiagonal D`, then for each `j : Fin m`, the
`j`-th lateral slice of `P` and the `(j, j)` tube of `D` form an eigentube pair of `A`. -/
theorem isEigentubePair_of_tMul_eq_tMul_fDiagonal {m p : ℕ}
    {A P D : Fin p → Matrix (Fin m) (Fin m) ℝ}
    (hD : IsFDiagonal D) (hAP : tMul A P = tMul P D) (j : Fin m) :
    IsEigentubePair A
      (tComplexOfReal (tLateralSlice P j))
      (fun k ↦ Matrix.of fun _ _ ↦ (D k j j : ℂ)) := by
  rw [isEigentubePair_iff]
  ext k i c
  fin_cases c
  have hijk := congrFun (congrFun (congrFun hAP k) i) j
  simp only [tMul_entry, tComplexOfReal_apply, tLateralSlice_apply, Matrix.of_apply,
    Fin.sum_univ_one] at hijk ⊢
  have hR : (∑ r : Fin p, ∑ s : Fin m, P (k - r) i s * D r s j) =
      ∑ r : Fin p, P (k - r) i j * D r j j := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · intro s _ hsj
      rw [hD r s j (Fin.val_ne_of_ne hsj), mul_zero]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [hR] at hijk
  exact_mod_cast hijk

/-- Every t-symmetric real tensor `A : Fin p → Matrix (Fin m) (Fin m) ℝ` (`[NeZero p]`) is
orthogonally f-diagonalizable: `A = tMul (tMul P D) (tTranspose P)` with `P` t-orthogonal and `D`
f-diagonal (`\label{def16}`, `main.tex` lines 291–294). -/
theorem isFOrthogonallyDiagonalizable_of_isTSymmetric {m p : ℕ} [NeZero p]
    {A : Fin p → Matrix (Fin m) (Fin m) ℝ} (hA : IsTSymmetric A) :
    ∃ (P D : Fin p → Matrix (Fin m) (Fin m) ℝ),
      IsTOrthogonal P ∧ IsFDiagonal D ∧ A = tMul (tMul P D) (tTranspose P) := by
  obtain ⟨P, D, hEig, _⟩ := exists_tEig_of_isTSymmetric hA
  exact ⟨P, D, hEig.1, hEig.2.1, hEig.2.2.2⟩

/-- Every t-symmetric tensor `A : Fin p → Matrix (Fin m) (Fin m) ℝ` (`[NeZero p]`) is
f-diagonalizable (`\label{def16}`). -/
theorem isFDiagonalizable_of_isTSymmetric {m p : ℕ} [NeZero p]
    {A : Fin p → Matrix (Fin m) (Fin m) ℝ} (hA : IsTSymmetric A) :
    IsFDiagonalizable A := by
  obtain ⟨P, D, hP_torth, hD_diag, hA_eq⟩ := isFOrthogonallyDiagonalizable_of_isTSymmetric hA
  exact ⟨P, tTranspose P, D, hP_torth.2, hP_torth.1, hD_diag, hA_eq⟩

/-- Lines 291–294 of `main.tex`: if `A : Fin p → Matrix (Fin m) (Fin m) ℝ` (`[NeZero p]`) is
f-symmetric and f-positive-definite (`IsTPD A`), then `A` is f-diagonalizable and all eigenvalues
`λ_j(Â_ξ)` (`j = 1, ..., m`, `ξ = 1, ..., p`) are strictly positive. -/
theorem isFDiagonalizable_and_eigenvalues_pos_of_isTPD {m p : ℕ} [NeZero p]
    {A : Fin p → Matrix (Fin m) (Fin m) ℝ} (hA : IsTPD A) :
    IsFDiagonalizable A ∧
      ∀ (j : Fin m) (ξ : Fin p),
        0 < (isTSymmetric_iff_tFftReal_isHermitian.mp hA.isTSymmetric ξ).eigenvalues j :=
  ⟨isFDiagonalizable_of_isTSymmetric hA.isTSymmetric, fun j ξ ↦ eigenvalues_pos_of_isTPD hA j ξ⟩

end EigentubesAndFDiagonalization

end Papers.arxiv_2601_00729
