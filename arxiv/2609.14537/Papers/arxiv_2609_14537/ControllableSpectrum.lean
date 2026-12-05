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

public import Mathlib.Algebra.Field.Subfield.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.Algebraic.Defs
public import Papers.arxiv_2609_14537.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Controllable Spectra, Godsil–McKay Decomposition, and Lemmas 1–3 for `arxiv-2609.14537`

Formalizes Godsil's Lemma 7.2 for controllable Hermitian matrices, eq. (22) (resolvent identity),
eq. (10), Lemma 1 & eq. (11) (Godsil–McKay decomposition), Lemma 2 (counterexample at `λ = 0`
and sharp repair for `λ ≠ 0`), and Lemma 3 (general eigenprojector sum, counterexample,
and sharp repair under controllability). Proved under standard Lean axioms in
`Papers.arxiv_2609_14537`.
-/

public section

open scoped Matrix Polynomial Kronecker
open Polynomial (C X)
open Matrix (diagonal blockDiagonal single)

namespace Papers.arxiv_2609_14537

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-! ### 1. Real Characteristic Polynomials and Godsil's Lemma 7.2 -/

/-- Real characteristic polynomial of a Hermitian matrix `B`. -/
noncomputable def realCharpoly {B : Matrix W W ℂ} (hB : B.IsHermitian) : ℝ[X] :=
  ∏ i : W, (X - C (hB.eigenvalues i))

theorem realCharpoly_def {B : Matrix W W ℂ} (hB : B.IsHermitian) :
    realCharpoly hB = ∏ i : W, (X - C (hB.eigenvalues i)) := by rfl
theorem realCharpoly_monic {B : Matrix W W ℂ} (hB : B.IsHermitian) : (realCharpoly hB).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (hB.eigenvalues i)
theorem realCharpoly_natDegree {B : Matrix W W ℂ} (hB : B.IsHermitian) :
    (realCharpoly hB).natDegree = Fintype.card W := by
  rw [realCharpoly_def, Polynomial.natDegree_prod_of_monic _ _
    fun i _ ↦ Polynomial.monic_X_sub_C (hB.eigenvalues i)]; simp
theorem realCharpoly_eval {B : Matrix W W ℂ} (hB : B.IsHermitian) (t : ℝ) :
    (realCharpoly hB).eval t = ∏ i : W, (t - hB.eigenvalues i) := by
  simp [realCharpoly_def, Polynomial.eval_prod]
theorem realCharpoly_eval_eq_zero_iff {B : Matrix W W ℂ} (hB : B.IsHermitian) (t : ℝ) :
    (realCharpoly hB).eval t = 0 ↔ t ∈ spectrumFinset hB := by
  rw [realCharpoly_eval, Finset.prod_eq_zero_iff, mem_spectrumFinset_iff]
  simp only [Finset.mem_univ, true_and, sub_eq_zero]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩, fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩⟩

private lemma spectral_eq_conj {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) : A = (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
      diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) * (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
    hA.spectral_theorem
private lemma unitary_mul_conj {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) : U * Uᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
private lemma conj_smul_one {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {U V : Matrix ι ι R} (hUV : U * V = 1) (c : R) :
    U * (c • (1 : Matrix ι ι R)) * V = c • (1 : Matrix ι ι R) := by
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUV]
private lemma det_conj_eq {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {U V : Matrix ι ι R} (hUV : U * V = 1) (M : Matrix ι ι R) : (U * M * V).det = M.det := by
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hUV, Matrix.det_one,
    one_mul]
private lemma mulVec_eigvec {B : Matrix W W ℂ} (hB : B.IsHermitian) (i : W) :
    B *ᵥ ⇑(hB.eigenvectorBasis i) = (hB.eigenvalues i : ℂ) • ⇑(hB.eigenvectorBasis i) := by
  simpa [RCLike.real_smul_eq_coe_smul] using hB.mulVec_eigenvectorBasis i
private lemma eigenvectorBasis_ne_zero {B : Matrix W W ℂ} (hB : B.IsHermitian) (i : W) :
    (⇑(hB.eigenvectorBasis i) : W → ℂ) ≠ 0 := fun h0 ↦ by
  have h1 := orthonormal_iff_ite.mp hB.eigenvectorBasis.orthonormal i i
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h1; simp [h0] at h1
private lemma charpoly_conj_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U A : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    (U * A * Uᴴ).charpoly = A.charpoly := by
  let UC : Matrix ι ι ℂ[X] := C.mapMatrix U; let VC : Matrix ι ι ℂ[X] := C.mapMatrix Uᴴ
  have hUC1 : UC * VC = 1 := by rw [← map_mul, unitary_mul_conj hU, map_one]
  rw [Matrix.charpoly, show (U * A * Uᴴ).charmatrix = UC * A.charmatrix * VC by
      rw [Matrix.charmatrix, Matrix.charmatrix, Matrix.mul_sub, Matrix.sub_mul, map_mul, map_mul]
      congr 1; rw [show Matrix.scalar ι (X : ℂ[X]) = (X : ℂ[X]) • (1 : Matrix ι ι ℂ[X]) by
        ext i j; by_cases h : i = j <;> simp [Matrix.scalar_apply, h], conj_smul_one hUC1],
    det_conj_eq hUC1, Matrix.charpoly]

theorem charpoly_eq_prod_eigenvalues {B : Matrix W W ℂ} (hB : B.IsHermitian) :
    B.charpoly = ∏ i : W, (X - C (hB.eigenvalues i : ℂ)) := by
  conv_lhs => rw [spectral_eq_conj hB]
  rw [charpoly_conj_unitary _ _ hB.eigenvectorUnitary.2, Matrix.charpoly, Matrix.charmatrix,
    show Matrix.scalar W (X : ℂ[X]) - C.mapMatrix (diagonal fun i ↦ (hB.eigenvalues i : ℂ)) =
        diagonal fun i ↦ X - C (hB.eigenvalues i : ℂ) by
      ext i j; by_cases h : i = j <;> simp [Matrix.scalar_apply, h], Matrix.det_diagonal]
theorem realCharpoly_map_ofReal {B : Matrix W W ℂ} (hB : B.IsHermitian) :
    (realCharpoly hB).map (algebraMap ℝ ℂ) = B.charpoly := by
  rw [realCharpoly_def, Polynomial.map_prod, charpoly_eq_prod_eigenvalues hB]
  exact Finset.prod_congr rfl fun _ _ ↦ by simp

/-- Godsil's Lemma 7.2 (vanishing form): any eigenvector of controllable `(B, r)` vanishing at
`r` is zero. -/
theorem IsControllable.eigenvector_eq_zero_of_root_eq_zero {B : Matrix W W ℂ} (hB : B.IsHermitian)
    {r : W} (hc : IsControllable B r) {μ : ℝ} {v : W → ℂ}
    (hv : B *ᵥ v = (μ : ℂ) • v) (hvr : v r = 0) : v = 0 := by
  have hpow : ∀ (k : ℕ) (w : W → ℂ), star v ⬝ᵥ (B ^ k *ᵥ w) = (μ : ℂ) ^ k * (star v ⬝ᵥ w) := by
    intro k; induction k with
    | zero => intro w; simp
    | succ k ih =>
      intro w; rw [pow_succ, ← Matrix.mulVec_mulVec, ih (B *ᵥ w), Matrix.dotProduct_mulVec,
        ← hB.eq, ← Matrix.star_mulVec, hv]; simp [star_smul, smul_dotProduct]; ring
  let f : (W → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := (star v ⬝ᵥ ·), map_add' := dotProduct_add _
      map_smul' := fun _ _ ↦ by simp [dotProduct_smul] }
  have hker : LinearMap.ker f = ⊤ := top_le_iff.mp <|
    (isControllable_iff_span_eq_top B r).mp hc ▸ Submodule.span_le.mpr (by
      rintro _ ⟨k, rfl⟩; change star v ⬝ᵥ (B ^ (k : ℕ) *ᵥ Pi.single r (1 : ℂ)) = 0
      rw [hpow, dotProduct_single, mul_one, Pi.star_apply, hvr, star_zero, mul_zero])
  have hre : ∑ w : W, ‖v w‖ ^ 2 = 0 := by
    have hv0 : star v ⬝ᵥ v = 0 := by change v ∈ LinearMap.ker f; rw [hker]; trivial
    have h1 := congr_arg Complex.re hv0; rw [dotProduct, Complex.re_sum, Complex.zero_re] at h1
    rw [← h1]; exact Finset.sum_congr rfl fun w _ ↦ by
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']; norm_cast
  ext w; exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hre w (Finset.mem_univ w)))
/-- Godsil's Lemma 7.2 (nonzero root entry). -/
theorem IsControllable.eigenvector_root_ne_zero {B : Matrix W W ℂ} (hB : B.IsHermitian)
    {r : W} (hc : IsControllable B r) {μ : ℝ} {v : W → ℂ}
    (hv : B *ᵥ v = (μ : ℂ) • v) (hne : v ≠ 0) : v r ≠ 0 :=
  fun h0 ↦ hne (hc.eigenvector_eq_zero_of_root_eq_zero hB hv h0)
/-- Godsil's Lemma 7.2 (simple eigenvalues). -/
theorem IsControllable.eigenvalues_injective {B : Matrix W W ℂ} (hB : B.IsHermitian) {r : W}
    (hc : IsControllable B r) : Function.Injective hB.eigenvalues := by
  intro i j hij; by_contra hne
  let vi : W → ℂ := ⇑(hB.eigenvectorBasis i); let vj : W → ℂ := ⇑(hB.eigenvectorBasis j)
  have hvj : B *ᵥ vj = (hB.eigenvalues i : ℂ) • vj := hij ▸ mulVec_eigvec hB j
  have hw0 : vj r • vi - vi r • vj = 0 := hc.eigenvector_eq_zero_of_root_eq_zero hB
    (by rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, mulVec_eigvec hB i, hvj,
      smul_sub, smul_comm (vj r), smul_comm (vi r)]) (by simp [mul_comm])
  have hdot : ∀ b : W, star vi ⬝ᵥ (⇑(hB.eigenvectorBasis b) : W → ℂ) = if i = b then 1 else 0 :=
    fun b ↦ by
      have h := orthonormal_iff_ite.mp hB.eigenvectorBasis.orthonormal i b
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h; simpa [vi, dotProduct, mul_comm] using h
  have h0 : star vi ⬝ᵥ (vj r • vi - vi r • vj) = 0 := by rw [hw0, dotProduct_zero]
  rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    show star vi ⬝ᵥ vi = 1 by simpa [vi] using hdot i,
    show star vi ⬝ᵥ vj = 0 by simpa [vj, hne] using hdot j] at h0
  exact hc.eigenvector_root_ne_zero hB hvj (eigenvectorBasis_ne_zero hB j) (by simpa using h0)
/-- Godsil's Lemma 7.2 (full eigenvalue support). -/
theorem IsControllable.mem_eigenvalueSupport {B : Matrix W W ℂ} (hB : B.IsHermitian) {r : W}
    (hc : IsControllable B r) {μ : ℝ} (hμ : μ ∈ spectrumFinset hB) :
    μ ∈ eigenvalueSupport hB r := by
  obtain ⟨i, rfl⟩ := (mem_spectrumFinset_iff hB).mp hμ
  rw [mem_eigenvalueSupport_iff_diag_re_pos, spectralProj_diag_eq_sum_norm_sq, Complex.ofReal_re]
  exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr
      (hc.eigenvector_root_ne_zero hB (mulVec_eigvec hB i) (eigenvectorBasis_ne_zero hB i))))
    (Finset.single_le_sum (f := fun k ↦ ‖hB.eigenvectorBasis k r‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩))

private lemma det_updateRow_single {R : Type*} [CommRing R] (M : Matrix W W R) (r : W) (c : R) :
    (M.updateRow r (Pi.single r c)).det =
      c * (M.submatrix (Subtype.val : {w : W // w ≠ r} → W) Subtype.val).det := by
  let e : Unit ⊕ {w : W // w ≠ r} ≃ W :=
    { toFun := Sum.elim (fun _ ↦ r) Subtype.val
      invFun := fun w ↦ if h : w = r then Sum.inl () else Sum.inr ⟨w, h⟩
      left_inv := fun s ↦ by rcases s with ⟨⟩ | ⟨w, hw⟩ <;> simp [*]
      right_inv := fun w ↦ by by_cases h : w = r <;> simp [h] }
  rw [← Matrix.det_reindex_self e.symm (M.updateRow r (Pi.single r c)),
    show Matrix.reindex e.symm e.symm (M.updateRow r (Pi.single r c)) =
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ c) 0 (Matrix.of fun x _ ↦ M x.1 r)
        (M.submatrix Subtype.val Subtype.val) by
      ext p q; rcases p with ⟨⟩ | ⟨x, hx⟩ <;> rcases q with ⟨⟩ | ⟨y, hy⟩ <;>
        simp [e, Matrix.reindex_apply, Matrix.submatrix_apply, *],
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_unique]; simp

/-- Partial-fraction expansion of the root diagonal entry of `(tI - B)⁻¹`. -/
theorem resolvent_root_eq_sum {B : Matrix W W ℂ} (hB : B.IsHermitian) (r : W) {t : ℝ}
    (ht : t ∉ spectrumFinset hB) : ((t : ℂ) • (1 : Matrix W W ℂ) - B)⁻¹ r r =
      ∑ i : W, ((‖hB.eigenvectorBasis i r‖ ^ 2 : ℝ) : ℂ) /
        ((t : ℂ) - (hB.eigenvalues i : ℂ)) := by
  let U : Matrix W W ℂ := hB.eigenvectorUnitary
  have hU1 : U * Uᴴ = 1 := unitary_mul_conj hB.eigenvectorUnitary.2
  have hU2 : Uᴴ * U = 1 := by simpa [U, Matrix.star_eq_conjTranspose] using
    Matrix.mem_unitaryGroup_iff'.mp hB.eigenvectorUnitary.2
  have hne : ∀ i : W, (t : ℂ) - (hB.eigenvalues i : ℂ) ≠ 0 := fun i h0 ↦
    ht ((mem_spectrumFinset_iff hB).mpr ⟨i, (Complex.ofReal_injective (sub_eq_zero.mp h0)).symm⟩)
  rw [Matrix.inv_eq_right_inv (B := U * diagonal
      (fun i ↦ ((t : ℂ) - (hB.eigenvalues i : ℂ))⁻¹) * Uᴴ) (by
      rw [show (t : ℂ) • (1 : Matrix W W ℂ) - B =
          U * diagonal (fun i ↦ (t : ℂ) - (hB.eigenvalues i : ℂ)) * Uᴴ by
        rw [← conj_smul_one hU1 (t : ℂ)]; conv_lhs => rw [spectral_eq_conj hB]
        rw [← Matrix.sub_mul, ← Matrix.mul_sub]; congr 2; ext i j; by_cases h : i = j <;> simp [h]]
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hU2, Matrix.one_mul,
        ← Matrix.mul_assoc (diagonal _), Matrix.diagonal_mul_diagonal]
      simp only [mul_inv_cancel₀ (hne _), Matrix.diagonal_one, Matrix.one_mul, hU1]),
    Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, mul_right_comm]
  simp only [U, Matrix.IsHermitian.eigenvectorUnitary_apply]
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, div_eq_mul_inv]
/-- Equation (22) (`eqn:determinant`): `((tI - B)⁻¹)_{r,r} = φ(B \ r, t) / φ(B, t)`. -/
theorem resolvent_root_eq_ratio {B : Matrix W W ℂ} (_hB : B.IsHermitian) (r : W) {t : ℝ}
    (_ht : t ∉ spectrumFinset _hB) : ((t : ℂ) • (1 : Matrix W W ℂ) - B)⁻¹ r r =
      ((deleteVertex B r).charpoly.eval (t : ℂ)) / (B.charpoly.eval (t : ℂ)) := by
  let M : Matrix W W ℂ := (t : ℂ) • (1 : Matrix W W ℂ) - B; change M⁻¹ r r = _
  rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul, div_eq_inv_mul,
    show M.det = B.charpoly.eval (t : ℂ) by
      rw [Matrix.eval_charpoly]; congr 1; ext i j; by_cases h : i = j <;>
        simp [M, Matrix.scalar_apply, h],
    show M.adjugate r r = (deleteVertex B r).charpoly.eval (t : ℂ) by
      rw [Matrix.adjugate_apply, det_updateRow_single, one_mul, Matrix.eval_charpoly]
      congr 1; ext i j; by_cases h : i = j
      · subst h; simp [M, deleteVertex_def, Matrix.scalar_apply]
      · simp [M, deleteVertex_def, Matrix.scalar_apply, h,
          Matrix.one_apply_ne (Subtype.coe_ne_coe.mpr h)]]

/-- Polynomial adjugate formula for `(deleteVertex B r).charpoly`. -/
theorem charpoly_deleteVertex_eq_sum {B : Matrix W W ℂ} (hB : B.IsHermitian) (r : W) :
    (deleteVertex B r).charpoly = ∑ i : W, C ((‖hB.eigenvectorBasis i r‖ ^ 2 : ℝ) : ℂ) *
      ∏ k ∈ Finset.univ.erase i, (X - C (hB.eigenvalues k : ℂ)) := by
  set rhs : ℂ[X] := ∑ i : W, C ((‖hB.eigenvectorBasis i r‖ ^ 2 : ℝ) : ℂ) *
    ∏ k ∈ Finset.univ.erase i, (X - C (hB.eigenvalues k : ℂ))
  have heval : ∀ t ∉ spectrumFinset hB,
      (deleteVertex B r).charpoly.eval (t : ℂ) = rhs.eval (t : ℂ) := fun t ht ↦ by
    have h1 := (resolvent_root_eq_ratio hB r ht).symm.trans (resolvent_root_eq_sum hB r ht)
    rw [div_eq_iff (by
      rw [← realCharpoly_map_ofReal hB, ← Complex.coe_algebraMap, Polynomial.eval_map_apply]
      exact Complex.ofReal_ne_zero.mpr ((realCharpoly_eval_eq_zero_iff hB t).not.mpr ht))] at h1
    rw [h1, Finset.sum_mul, show rhs.eval (t : ℂ) = Polynomial.evalRingHom (t : ℂ) rhs from rfl,
      map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hne : (t : ℂ) - (hB.eigenvalues i : ℂ) ≠ 0 := fun h0 ↦
      ht ((mem_spectrumFinset_iff hB).mpr ⟨i, (Complex.ofReal_injective (sub_eq_zero.mp h0)).symm⟩)
    rw [charpoly_eq_prod_eigenvalues hB, Polynomial.eval_prod,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_prod]
    rw [div_mul_eq_mul_div, ← mul_assoc, mul_comm _ ((t : ℂ) - (hB.eigenvalues i : ℂ)), mul_assoc,
      mul_div_cancel_left₀ _ hne]
  by_contra hne
  exact (((Set.infinite_univ.sdiff (spectrumFinset hB).finite_toSet).image
    Complex.ofReal_injective.injOn).mono <| by
      rintro z ⟨t, ⟨_, ht⟩, rfl⟩; simp [Polynomial.IsRoot, heval t ht])
    (Polynomial.finite_setOfPred_isRoot (sub_ne_zero.mpr hne))
/-- Real polynomial form of `charpoly_deleteVertex_eq_sum`. -/
theorem realCharpoly_deleteVertex_eq_sum {B : Matrix W W ℂ} (hB : B.IsHermitian) (r : W) :
    realCharpoly (deleteVertex_isHermitian hB r) = ∑ i : W, C (‖hB.eigenvectorBasis i r‖ ^ 2) *
      ∏ k ∈ Finset.univ.erase i, (X - C (hB.eigenvalues k)) := by
  apply Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
  rw [realCharpoly_map_ofReal, charpoly_deleteVertex_eq_sum hB r, Polynomial.map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod]
    congr 1; exact Finset.prod_congr rfl fun _ _ ↦ by simp
/-- Evaluation of `(deleteVertex B r).charpoly` at `hB.eigenvalues i`. -/
theorem eval_charpoly_deleteVertex_at_eigenvalue {B : Matrix W W ℂ} (hB : B.IsHermitian)
    (r i : W) : (deleteVertex B r).charpoly.eval (hB.eigenvalues i : ℂ) =
      ((‖hB.eigenvectorBasis i r‖ ^ 2 : ℝ) : ℂ) *
        ∏ k ∈ Finset.univ.erase i, ((hB.eigenvalues i : ℂ) - (hB.eigenvalues k : ℂ)) := by
  rw [charpoly_deleteVertex_eq_sum hB r, ← Polynomial.coe_evalRingHom, map_sum,
    Finset.sum_eq_single i]
  · simp [Polynomial.eval_prod]
  · intro j _ hji; simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_prod]
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩) (by simp),
      mul_zero]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi
/-- Real evaluation of `realCharpoly (deleteVertex_isHermitian hB r)` at `hB.eigenvalues i`. -/
theorem eval_realCharpoly_deleteVertex_at_eigenvalue {B : Matrix W W ℂ} (hB : B.IsHermitian)
    (r i : W) : (realCharpoly (deleteVertex_isHermitian hB r)).eval (hB.eigenvalues i) =
      ‖hB.eigenvectorBasis i r‖ ^ 2 *
        ∏ k ∈ Finset.univ.erase i, (hB.eigenvalues i - hB.eigenvalues k) := by
  apply Complex.ofReal_injective; have h1 := eval_charpoly_deleteVertex_at_eigenvalue hB r i
  rw [← realCharpoly_map_ofReal (deleteVertex_isHermitian hB r), ← Complex.coe_algebraMap,
    Polynomial.eval_map_apply] at h1; simpa [Complex.ofReal_prod] using h1

/-- Godsil's Lemma 7.2 (real polynomial coprimality). -/
theorem IsControllable.isCoprime_realCharpoly {B : Matrix W W ℂ} (hB : B.IsHermitian) {r : W}
    (hc : IsControllable B r) :
    IsCoprime (realCharpoly hB) (realCharpoly (deleteVertex_isHermitian hB r)) := by
  rw [realCharpoly_def]; refine IsCoprime.prod_left fun i _ ↦ ?_
  set q := realCharpoly (deleteVertex_isHermitian hB r); set a := hB.eigenvalues i
  have hq : q.eval a ≠ 0 := by
    rw [eval_realCharpoly_deleteVertex_at_eigenvalue hB r i]
    exact mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr
        (hc.eigenvector_root_ne_zero hB (mulVec_eigvec hB i) (eigenvectorBasis_ne_zero hB i))))
      (Finset.prod_ne_zero_iff.mpr fun k hk ↦ sub_ne_zero.mpr fun h ↦
        (Finset.mem_erase.mp hk).1 (hc.eigenvalues_injective hB h.symm))
  have hdiv := Polynomial.modByMonic_add_div q (X - C a)
  rw [Polynomial.modByMonic_X_sub_C_eq_C_eval q a] at hdiv
  refine ⟨-(C (q.eval a)⁻¹ * (q /ₘ (X - C a))), C (q.eval a)⁻¹, ?_⟩
  rw [show -(C (q.eval a)⁻¹ * (q /ₘ (X - C a))) * (X - C a) + C (q.eval a)⁻¹ * q =
      C (q.eval a)⁻¹ * (q - (X - C a) * (q /ₘ (X - C a))) by ring,
    (eq_sub_of_add_eq hdiv).symm, ← Polynomial.C_mul, inv_mul_cancel₀ hq, Polynomial.C_1]
/-- Godsil's Lemma 7.2 (complex polynomial coprimality). -/
theorem IsControllable.isCoprime_charpoly {B : Matrix W W ℂ} (hB : B.IsHermitian) {r : W}
    (hc : IsControllable B r) : IsCoprime B.charpoly (deleteVertex B r).charpoly := by
  rw [← realCharpoly_map_ofReal hB, ← realCharpoly_map_ofReal (deleteVertex_isHermitian hB r)]
  exact (hc.isCoprime_realCharpoly hB).map (Polynomial.mapRingHom (algebraMap ℝ ℂ))
/-- Coprimality descends to any subfield `F₀ ≤ ℝ` containing the coefficients. -/
theorem IsControllable.isCoprime_of_subfield {B : Matrix W W ℂ} (hB : B.IsHermitian) {r : W}
    (hc : IsControllable B r) (F₀ : Subfield ℝ) (p₀ q₀ : F₀[X])
    (hp₀ : p₀.map F₀.subtype = realCharpoly hB)
    (hq₀ : q₀.map F₀.subtype = realCharpoly (deleteVertex_isHermitian hB r)) :
    IsCoprime p₀ q₀ := by
  set d := EuclideanDomain.gcd p₀ q₀
  have hdu : IsUnit (d.map F₀.subtype) :=
    (hp₀ ▸ hq₀ ▸ hc.isCoprime_realCharpoly hB).isUnit_of_dvd'
      (Polynomial.map_dvd F₀.subtype (EuclideanDomain.gcd_dvd_left p₀ q₀))
      (Polynomial.map_dvd F₀.subtype (EuclideanDomain.gcd_dvd_right p₀ q₀))
  have hd_ne : d ≠ 0 := fun h0 ↦ not_isUnit_zero (by rwa [h0, Polynomial.map_zero] at hdu)
  obtain ⟨u, hu⟩ : IsUnit d := by
    have hd0 : d.natDegree = 0 := by
      simpa [Polynomial.natDegree_map_eq_of_injective F₀.subtype_injective] using
        Polynomial.natDegree_eq_zero_of_isUnit hdu
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0] at hd_ne ⊢
    exact Polynomial.isUnit_C.mpr (Ne.isUnit (by simpa using hd_ne))
  refine ⟨↑u⁻¹ * EuclideanDomain.gcdA p₀ q₀, ↑u⁻¹ * EuclideanDomain.gcdB p₀ q₀, ?_⟩
  rw [show ↑u⁻¹ * EuclideanDomain.gcdA p₀ q₀ * p₀ + ↑u⁻¹ * EuclideanDomain.gcdB p₀ q₀ * q₀ =
    ↑u⁻¹ * (p₀ * EuclideanDomain.gcdA p₀ q₀ + q₀ * EuclideanDomain.gcdB p₀ q₀) by ring,
    ← EuclideanDomain.gcd_eq_gcd_ab p₀ q₀]; change ↑u⁻¹ * d = 1; rw [← hu, Units.inv_mul]

/-! ### 2. Equation (10), Lemma 1 (`lemma:gm-decomposition`), and Equation (11) -/

/-- The real polynomial `φ_λ(t) = φ(B, t) - λ φ(B \ r, t)` of eq. (10). -/
noncomputable def phiLambda {B : Matrix W W ℂ} (hB : B.IsHermitian) (r : W) (lam : ℝ) : ℝ[X] :=
  realCharpoly hB - C lam * realCharpoly (deleteVertex_isHermitian hB r)
theorem phiLambda_def {B : Matrix W W ℂ} (hB : B.IsHermitian) (r : W) (lam : ℝ) :
    phiLambda hB r lam =
      realCharpoly hB - C lam * realCharpoly (deleteVertex_isHermitian hB r) := by rfl
theorem phiLambda_map_ofReal {B : Matrix W W ℂ} (hB : B.IsHermitian) (r : W) (lam : ℝ) :
    (phiLambda hB r lam).map (algebraMap ℝ ℂ) =
      B.charpoly - C (lam : ℂ) * (deleteVertex B r).charpoly := by
  simp [phiLambda_def, realCharpoly_map_ofReal]
/-- Equation (10) (`eqn:char-poly`): characteristic polynomial of `J_λ = B + λ e_r e_r^T`. -/
theorem charpoly_rankOnePerturb (B : Matrix W W ℂ) (r : W) (lam : ℂ) :
    (rankOnePerturb B r lam).charpoly = B.charpoly - C lam * (deleteVertex B r).charpoly := by
  let M : Matrix W W ℂ[X] := B.charmatrix; let v : W → ℂ[X] := Pi.single r (-C lam)
  rw [Matrix.charpoly, show (rankOnePerturb B r lam).charmatrix = M.updateRow r (M r + v) by
      ext i j; by_cases hi : i = r
      · rw [hi, Matrix.updateRow_self, Pi.add_apply]; by_cases hj : j = r
        · rw [hj]; simp [M, v, rankOnePerturb_def, Matrix.charmatrix, single]; ring
        · simp [M, v, rankOnePerturb_def, Matrix.charmatrix, single, hj, Ne.symm hj]
      · simp [M, rankOnePerturb_def, Matrix.charmatrix, single, hi, Ne.symm hi],
    Matrix.det_updateRow_add, Matrix.updateRow_eq_self, det_updateRow_single,
    show M.submatrix (Subtype.val : {w : W // w ≠ r} → W) Subtype.val =
        (deleteVertex B r).charmatrix by
      ext i j; by_cases h : i = j
      · subst h; simp [M, Matrix.charmatrix, Matrix.scalar_apply, deleteVertex_def]
      · simp [M, Matrix.charmatrix, Matrix.scalar_apply, deleteVertex_def, h,
          Subtype.coe_ne_coe.mpr h], ← Matrix.charpoly, ← Matrix.charpoly]; ring
theorem realCharpoly_rankOnePerturb {B : Matrix W W ℂ} (hB : B.IsHermitian) (r : W) (lam : ℝ) :
    realCharpoly (rankOnePerturb_isHermitian hB r lam) = phiLambda hB r lam := by
  apply Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
  rw [realCharpoly_map_ofReal, phiLambda_map_ofReal, charpoly_rankOnePerturb]

/-- Lemma 1 (`lemma:gm-decomposition`): factored characteristic polynomial of `X^{(Y, r)}`. -/
theorem charpoly_rootedProductMatrix_eq_prod {A : Matrix V V ℂ} {B : Matrix W W ℂ}
    (hA : A.IsHermitian) (r : W) : (rootedProductMatrix A B r).charpoly =
      ∏ i : V, (rankOnePerturb B r (hA.eigenvalues i : ℂ)).charpoly := by
  let U : Matrix V V ℂ := hA.eigenvectorUnitary
  let W_mat : Matrix (W × V) (W × V) ℂ := (1 : Matrix W W ℂ) ⊗ₖ U
  have hU1 : U * Uᴴ = 1 := unitary_mul_conj hA.eigenvectorUnitary.2
  rw [show rootedProductMatrix A B r =
      W_mat * blockDiagonal (fun i : V ↦ rankOnePerturb B r (hA.eigenvalues i : ℂ)) * W_matᴴ by
      rw [show blockDiagonal (fun i : V ↦ rankOnePerturb B r (hA.eigenvalues i : ℂ)) =
          B ⊗ₖ (1 : Matrix V V ℂ) +
            single r r (1 : ℂ) ⊗ₖ diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) by
          ext ⟨w₁, v₁⟩ ⟨w₂, v₂⟩; by_cases hv : v₁ = v₂
          · subst hv; by_cases hw1 : r = w₁ <;> by_cases hw2 : r = w₂ <;>
              simp [Matrix.blockDiagonal_apply, rankOnePerturb_def, single, hw1, hw2]
          · simp [Matrix.blockDiagonal_apply, hv], Matrix.mul_add, Matrix.add_mul]
      simp only [W_mat, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_one, hU1, ← spectral_eq_conj hA, rootedProductMatrix_def],
    charpoly_conj_unitary _ _ (by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
      simp only [W_mat, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hU1, Matrix.one_kronecker_one]),
    Matrix.charpoly, Matrix.charmatrix,
    show Matrix.scalar (W × V) (X : ℂ[X]) - C.mapMatrix (blockDiagonal fun i : V ↦
          rankOnePerturb B r (hA.eigenvalues i : ℂ)) =
        blockDiagonal fun i : V ↦ (rankOnePerturb B r (hA.eigenvalues i : ℂ)).charmatrix by
      ext ⟨w₁, v₁⟩ ⟨w₂, v₂⟩; by_cases hv : v₁ = v₂
      · subst hv; by_cases hw : w₁ = w₂ <;>
          simp [Matrix.scalar_apply, Matrix.blockDiagonal_apply, Matrix.charmatrix, hw]
      · simp [Matrix.scalar_apply, Matrix.blockDiagonal_apply, hv], Matrix.det_blockDiagonal]; rfl
/-- Real polynomial form of Lemma 1 (`lemma:gm-decomposition`). -/
theorem realCharpoly_rootedProductMatrix_eq_prod {A : Matrix V V ℂ} {B : Matrix W W ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (r : W) :
    realCharpoly (rootedProductMatrix_isHermitian hA hB r) =
      ∏ i : V, phiLambda hB r (hA.eigenvalues i) := by
  apply Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
  rw [realCharpoly_map_ofReal, Polynomial.map_prod, charpoly_rootedProductMatrix_eq_prod hA r]
  exact Finset.prod_congr rfl fun _ _ ↦ by rw [phiLambda_map_ofReal, charpoly_rankOnePerturb]
/-- Equation (11) (`eqn:godsil-mckay`): Godsil–McKay determinantal identity. -/
theorem charpoly_rootedProductMatrix_eq_det_godsilMcKay {A : Matrix V V ℂ} {B : Matrix W W ℂ}
    (hA : A.IsHermitian) (r : W) : (rootedProductMatrix A B r).charpoly =
      (B.charpoly • (1 : Matrix V V ℂ[X]) - (deleteVertex B r).charpoly • A.map C).det := by
  let UC : Matrix V V ℂ[X] := C.mapMatrix (hA.eigenvectorUnitary : Matrix V V ℂ)
  let VC : Matrix V V ℂ[X] := C.mapMatrix (hA.eigenvectorUnitary : Matrix V V ℂ)ᴴ
  have hUC1 : UC * VC = 1 := by rw [← map_mul, unitary_mul_conj hA.eigenvectorUnitary.2, map_one]
  rw [show B.charpoly • (1 : Matrix V V ℂ[X]) - (deleteVertex B r).charpoly • A.map C =
      UC * diagonal (fun i : V ↦ (rankOnePerturb B r (hA.eigenvalues i : ℂ)).charpoly) * VC by
      rw [← conj_smul_one hUC1 B.charpoly, show A.map C =
        UC * diagonal (fun i ↦ C (hA.eigenvalues i : ℂ)) * VC by
          change C.mapMatrix A = _; conv_lhs => rw [spectral_eq_conj hA]
          rw [map_mul, map_mul]; congr 2; ext i j; by_cases h : i = j <;> simp [h],
        ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext i j; by_cases h : i = j <;> simp [h, charpoly_rankOnePerturb, mul_comm],
    det_conj_eq hUC1, Matrix.det_diagonal, charpoly_rootedProductMatrix_eq_prod hA r]

/-! ### 3. Lemma 2 (`lemma:irreducible`): Counterexample at `λ = 0` and Sharp Repair for `λ ≠ 0` -/

private lemma realCharpoly_pathGraph_two :
    realCharpoly (isHermitian_simpleGraph_adjMatrix (SimpleGraph.pathGraph 2)) = X ^ 2 - 1 := by
  apply Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
  rw [realCharpoly_map_ofReal, Matrix.charpoly, Matrix.det_fin_two]
  simp [Matrix.charmatrix, SimpleGraph.adjMatrix_apply, SimpleGraph.pathGraph_adj, sq]
/-- Counterexample to literal Lemma 2 when `0 ∈ Sp(X)`: for `X = P₃` and controllable
`(Y, r) = (P₂, 0)`, `φ₀(t) = t² - 1 = (t - 1)(t + 1)` is reducible over every subfield `F ≤ ℝ`. -/
theorem counterexample_lemma2_zero_eigenvalue :
    let X : SimpleGraph (Fin 3) := SimpleGraph.pathGraph 3
    let Y : SimpleGraph (Fin 2) := SimpleGraph.pathGraph 2
    let hX := isHermitian_simpleGraph_adjMatrix X
    let hY := isHermitian_simpleGraph_adjMatrix Y
    (0 : ℝ) ∈ spectrumFinset hX ∧ IsControllable (Y.adjMatrix ℂ) (0 : Fin 2) ∧
    phiLambda hY (0 : Fin 2) 0 = Polynomial.X ^ 2 - 1 ∧
    ∀ (F : Subfield ℝ) (p : F[X]),
      p.map F.subtype = phiLambda hY (0 : Fin 2) 0 → ¬ Irreducible p := by
  intro G Y hX hY
  have hphi0 : phiLambda hY (0 : Fin 2) 0 = X ^ 2 - 1 := by
    simp [phiLambda_def, Y, realCharpoly_pathGraph_two]
  refine ⟨by
      by_contra hnot
      have hfix := (spectralProj_mulVec_eq_self_iff hX 0 ![1, 0, -1]).mpr (by
        ext i; fin_cases i <;> simp [G, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          SimpleGraph.adjMatrix_apply, SimpleGraph.pathGraph_adj])
      rw [spectralProj_eq_zero_of_notMem hX hnot, Matrix.zero_mulVec] at hfix
      simpa using congr_fun hfix 0,
    by rw [isControllable_fin_iff_det_ne_zero,
        show walkMatrixFin (Y.adjMatrix ℂ) (Pi.single (0 : Fin 2) 1) = 1 by
          ext i j; fin_cases i <;> fin_cases j <;> simp [Y, walkMatrixFin_def, Matrix.mulVec,
            dotProduct, Fin.sum_univ_two, SimpleGraph.adjMatrix_apply, SimpleGraph.pathGraph_adj],
        Matrix.det_one]; exact one_ne_zero,
    hphi0, fun F p hp hirr ↦ ?_⟩
  have hpfac : p = (X - 1) * (X + 1) := Polynomial.map_injective F.subtype F.subtype_injective (by
    rw [hp, hphi0]; simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add,
      Polynomial.map_X, Polynomial.map_one]; ring)
  rcases hirr.isUnit_or_isUnit hpfac with h1 | h2 <;>
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit ‹_›
  · rw [← Polynomial.C_1, Polynomial.natDegree_X_sub_C] at h0; omega
  · rw [← Polynomial.C_1, Polynomial.natDegree_X_add_C] at h0; omega

private lemma irreducible_linear_of_isCoprime {R : Type*} [CommRing R] [IsDomain R] {a b : R}
    (hb : b ≠ 0) (hcop : IsCoprime a b) : Irreducible (C a + C b * X) := by
  set f : R[X] := C a + C b * X
  have hdeg : f.natDegree = 1 := by
    have hlead := Polynomial.natDegree_C_mul_X b hb
    rw [show f = C b * X + C a from add_comm _ _,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simp [hlead]), hlead]
  have hf_ne : f ≠ 0 := fun h0 ↦ zero_ne_one (by rwa [h0, Polynomial.natDegree_zero] at hdeg)
  refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun u v huv ↦ ?_⟩
  have hsum : u.natDegree + v.natDegree = 1 := by
    rw [← Polynomial.natDegree_mul (fun h0 ↦ hf_ne (by rw [huv, h0, zero_mul]))
      (fun h0 ↦ hf_ne (by rw [huv, h0, mul_zero])), ← huv, hdeg]
  have hunit : ∀ p q : R[X], f = p * q → p.natDegree = 0 → IsUnit p := fun p q hpq hp ↦ by
    have h0 : a = (p * q).coeff 0 := by rw [← hpq]; simp [f]
    have h1 : b = (p * q).coeff 1 := by rw [← hpq]; simp [f]
    rw [Polynomial.eq_C_of_natDegree_eq_zero hp] at h0 h1 ⊢; simp only [Polynomial.coeff_C_mul] at *
    exact Polynomial.isUnit_C.mpr (hcop.isUnit_of_dvd' ⟨q.coeff 0, h0⟩ ⟨q.coeff 1, h1⟩)
  rcases Nat.eq_zero_or_pos u.natDegree with hu | _
  · exact Or.inl (hunit u v huv hu)
  · exact Or.inr (hunit v u (huv.trans (mul_comm u v)) (by omega))
private noncomputable def swapPolyEquiv (K : Type*) [CommRing K] : K[X][X] ≃+* K[X][X] :=
  let s : K[X][X] →+* K[X][X] :=
    Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (C.comp C) X) (C X)
  have hinv : ∀ p, s (s p) = p := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | monomial n a => induction a using Polynomial.induction_on' with
      | add a b ha hb => rw [map_add (Polynomial.monomial n), map_add, map_add, ha, hb]
      | monomial m c =>
        rw [show s (Polynomial.monomial n (Polynomial.monomial m c)) =
          C (C c) * X ^ m * (C X) ^ n by simp [s, Polynomial.eval₂_monomial],
          map_mul, map_mul, map_pow, map_pow]
        simp only [s, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X,
          RingHom.coe_comp, Function.comp_apply]
        rw [← Polynomial.C_pow, ← Polynomial.C_mul, Polynomial.C_mul_X_pow_eq_monomial,
          Polynomial.C_mul_X_pow_eq_monomial]
  ⟨⟨s, s, hinv, hinv⟩, map_mul s, map_add s⟩

/-- Sharp repair of Lemma 2 (`lemma:irreducible`) for `λ = α θ` with `θ ∈ F₀ \ {0}` and `α`
transcendental over `F₀`: if `(B, r)` is controllable, `φ_{α θ}(t)` is irreducible over `F₀(α)`. -/
theorem irreducible_phiLambda_of_ne_zero {B : Matrix W W ℂ} (hB : B.IsHermitian) (r : W)
    (hc : IsControllable B r) (F₀ : Subfield ℝ) (p₀ q₀ : F₀[X])
    (hp₀ : p₀.map F₀.subtype = realCharpoly hB)
    (hq₀ : q₀.map F₀.subtype = realCharpoly (deleteVertex_isHermitian hB r))
    {α : ℝ} (hα : Transcendental F₀ α) {θ : F₀} (hθ : θ ≠ 0)
    (phiF : (Subfield.closure ((F₀ : Set ℝ) ∪ {α}))[X])
    (hphiF : phiF.map (Subfield.closure ((F₀ : Set ℝ) ∪ {α})).subtype =
      phiLambda hB r (α * (θ : ℝ))) : Irreducible phiF := by
  let F : Subfield ℝ := Subfield.closure ((F₀ : Set ℝ) ∪ {α})
  let Φ : F₀[X][X] := p₀.map C - C (C θ * X) * q₀.map C
  have hmon : ∀ {g : F₀[X]}, (g.map F₀.subtype).Monic → g.Monic := fun {g} hm ↦ by
    rw [Polynomial.Monic, ← F₀.subtype_injective.eq_iff,
      ← Polynomial.leadingCoeff_map_of_injective F₀.subtype_injective, hm.leadingCoeff, map_one]
  have hp₀_m := hmon (hp₀.symm ▸ realCharpoly_monic hB)
  have hq₀_m := hmon (hq₀.symm ▸ realCharpoly_monic (deleteVertex_isHermitian hB r))
  have hΦ_monic : Φ.Monic := by
    have hdm : ∀ g : F₀[X], (g.map C).natDegree = (g.map F₀.subtype).natDegree := fun g ↦ by
      rw [Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective,
        Polynomial.natDegree_map_eq_of_injective F₀.subtype_injective]
    have hle := Polynomial.natDegree_mul_le (p := C (C θ * X)) (q := q₀.map C)
    rw [Polynomial.natDegree_C, zero_add] at hle
    have : (p₀.map C).natDegree = Fintype.card W := by rw [hdm, hp₀, realCharpoly_natDegree]
    have : (q₀.map C).natDegree = Fintype.card W - 1 := by
      rw [hdm, hq₀, realCharpoly_natDegree]; simp [Fintype.card_subtype_compl]
    have := Fintype.card_pos_iff.mpr ⟨r⟩
    exact (hp₀_m.map C).sub_of_left (Polynomial.degree_lt_degree (by omega))
  have hΦ_irr : Irreducible Φ := by
    have hmapC : ∀ g : F₀[X], swapPolyEquiv F₀ (g.map C) = C g := fun g ↦ by
      induction g using Polynomial.induction_on' with
      | add a b ha hb => simp [map_add, ha, hb]
      | monomial n c =>
        simp only [swapPolyEquiv, RingEquiv.coe_mk, Equiv.coe_fn_mk, Polynomial.map_monomial,
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, Polynomial.eval₂_C,
          RingHom.coe_comp, Function.comp_apply]
        rw [← Polynomial.C_pow, ← Polynomial.C_mul, Polynomial.C_mul_X_pow_eq_monomial]
    have hswap : swapPolyEquiv F₀ Φ = C p₀ + C (-(C θ * q₀)) * X := by
      simp only [Φ, map_sub, map_mul, hmapC, Polynomial.C_neg,
        show swapPolyEquiv F₀ (C X) = X by simp [swapPolyEquiv],
        show swapPolyEquiv F₀ (C (C θ)) = C (C θ) by simp [swapPolyEquiv]]; ring
    obtain ⟨u, v, huv⟩ := hc.isCoprime_of_subfield hB F₀ p₀ q₀ hp₀ hq₀
    exact (MulEquiv.irreducible_iff (swapPolyEquiv F₀).toMulEquiv).mp (hswap ▸
      irreducible_linear_of_isCoprime
        (neg_ne_zero.mpr (mul_ne_zero (Polynomial.C_ne_zero.mpr hθ) hq₀_m.ne_zero))
        ⟨u, -(C θ⁻¹ * v), by
          rw [show u * p₀ + -(C θ⁻¹ * v) * -(C θ * q₀) = u * p₀ + (C θ⁻¹ * C θ) * (v * q₀) by
            ring, ← Polynomial.C_mul, inv_mul_cancel₀ hθ, Polynomial.C_1, one_mul, huv]⟩)
  let φ : F₀[X] →+* F := Polynomial.eval₂RingHom
    (Subfield.inclusion fun x hx ↦ Subfield.subset_closure (Or.inl hx))
    ⟨α, Subfield.subset_closure (Or.inr rfl)⟩
  have hφ_comp : F.subtype.comp φ = (Polynomial.aeval (R := F₀) α).toRingHom := by
    ext x; { simp [φ]; rfl }; { simp [φ] }
  let K := FractionRing F₀[X]; let ι := algebraMap F₀[X] K
  let ψ : K →+* F := IsFractionRing.lift (Function.Injective.of_comp (f := F.subtype) (by
    change Function.Injective ⇑(F.subtype.comp φ); rw [hφ_comp]
    exact transcendental_iff_injective.mp hα))
  let e : K ≃+* F := RingEquiv.ofBijective ψ ⟨RingHom.injective ψ, fun y ↦ by
    have hle : F ≤ (F.subtype.comp ψ).fieldRange := Subfield.closure_le.mpr <| by
      rintro x (hx | rfl)
      · exact ⟨ι (C ⟨x, hx⟩), by simp [ψ, ι, φ, IsFractionRing.lift_algebraMap]; rfl⟩
      · exact ⟨ι X, by simp [ψ, ι, φ, IsFractionRing.lift_algebraMap]⟩
    obtain ⟨z, hz⟩ := hle y.2; exact ⟨z, Subtype.ext hz⟩⟩
  have he_alg : ∀ g : F₀[X], F.subtype (e (ι g)) = Polynomial.aeval (R := F₀) α g := fun g ↦ by
    change (F.subtype.comp ψ) (ι g) = _; simp only [RingHom.comp_apply, ψ, ι,
      IsFractionRing.lift_algebraMap]; exact RingHom.congr_fun hφ_comp g
  rw [← show (Φ.map ι).map e = phiF by
    apply Polynomial.map_injective F.subtype F.subtype_injective
    rw [hphiF, phiLambda_def, ← hp₀, ← hq₀, Polynomial.map_map, Polynomial.map_map]
    simp only [Φ, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_map, Polynomial.map_C]
    rw [show ((F.subtype.comp (e : K →+* F)).comp ι).comp C = F₀.subtype by
        ext c; change F.subtype (e (ι (C c))) = F₀.subtype c; rw [he_alg, Polynomial.aeval_C]; rfl,
      show ((F.subtype.comp (e : K →+* F)).comp ι) (C θ * X) = α * (θ : ℝ) by
        change F.subtype (e (ι (C θ * X))) = _
        rw [he_alg, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, mul_comm]; rfl]]
  exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv e).toMulEquiv).mpr
    ((hΦ_monic.isPrimitive.irreducible_iff_irreducible_map_fraction_map (K := K)).mp hΦ_irr)

/-! ### 4. Lemma 3 (`lemma:chiral`): General Formula, Sharp Repair, and Counterexample -/

/-- General eigenprojector sum formula for the rooted product `A(X^{(Y, r)})`. -/
theorem spectralProj_rootedProductMatrix_eq_sum {A : Matrix V V ℂ} {B : Matrix W W ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (r : W) (μ : ℝ) :
    spectralProj (rootedProductMatrix_isHermitian hA hB r) μ =
      ∑ lam ∈ spectrumFinset hA,
        spectralProj (rankOnePerturb_isHermitian hB r lam) μ ⊗ₖ spectralProj hA lam := by
  let hJ := fun lam ↦ rankOnePerturb_isHermitian hB r lam
  symm; refine spectralProj_eq_of_eigenspace (rootedProductMatrix_isHermitian hA hB r) μ
    (by rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]; exact Finset.sum_congr rfl fun lam _ ↦ by
          rw [Matrix.conjTranspose_kronecker, (spectralProj_isHermitian (hJ lam) μ).eq,
            (spectralProj_isHermitian hA lam).eq])
    (by rw [Matrix.mul_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun lam _ ↦ ?_
        rw [rootedProductMatrix_def, Matrix.add_mul, ← Matrix.mul_kronecker_mul,
          ← Matrix.mul_kronecker_mul, Matrix.one_mul, mul_spectralProj hA lam,
          Matrix.kronecker_smul, ← Matrix.smul_kronecker, ← Matrix.add_kronecker,
          ← Matrix.smul_mul, ← Matrix.add_mul, ← rankOnePerturb_def, mul_spectralProj (hJ lam) μ,
          Matrix.smul_kronecker])
    fun v hv ↦ ?_
  have hterm : ∀ lam ∈ spectrumFinset hA, (spectralProj (hJ lam) μ ⊗ₖ spectralProj hA lam) *ᵥ v =
      ((1 : Matrix W W ℂ) ⊗ₖ spectralProj hA lam) *ᵥ v := fun lam _ ↦ by
    let w : W × V → ℂ := ((1 : Matrix W W ℂ) ⊗ₖ spectralProj hA lam) *ᵥ v
    have hw_eig : (rankOnePerturb B r (lam : ℂ) ⊗ₖ (1 : Matrix V V ℂ)) *ᵥ w = (μ : ℂ) • w := by
      rw [Matrix.mulVec_mulVec, ← show ((1 : Matrix W W ℂ) ⊗ₖ spectralProj hA lam) *
          rootedProductMatrix A B r = (rankOnePerturb B r (lam : ℂ) ⊗ₖ (1 : Matrix V V ℂ)) *
            ((1 : Matrix W W ℂ) ⊗ₖ spectralProj hA lam) by
          rw [rootedProductMatrix_def, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
            ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one,
            spectralProj_mul hA lam, Matrix.kronecker_smul, ← Matrix.smul_kronecker,
            ← Matrix.add_kronecker, ← rankOnePerturb_def, ← Matrix.mul_kronecker_mul,
            Matrix.mul_one, Matrix.one_mul], ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
    have hkron : ∀ (M : Matrix W W ℂ) y x,
        ((M ⊗ₖ (1 : Matrix V V ℂ)) *ᵥ w) (y, x) = (M *ᵥ fun y' ↦ w (y', x)) y := fun M y x ↦ by
      simp [Matrix.mulVec, dotProduct, Matrix.one_apply, Fintype.sum_prod_type]
    rw [show (spectralProj (hJ lam) μ ⊗ₖ spectralProj hA lam) = (spectralProj (hJ lam) μ ⊗ₖ
        (1 : Matrix V V ℂ)) * ((1 : Matrix W W ℂ) ⊗ₖ spectralProj hA lam) by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul], ← Matrix.mulVec_mulVec]
    ext ⟨y, x⟩; rw [hkron]; exact congr_fun ((spectralProj_mulVec_eq_self_iff (hJ lam) μ _).mpr
      (by ext y'; rw [← hkron, hw_eig]; rfl)) y
  rw [Matrix.sum_mulVec, Finset.sum_congr rfl hterm, ← Matrix.sum_mulVec,
    show ∑ lam ∈ spectrumFinset hA, ((1 : Matrix W W ℂ) ⊗ₖ spectralProj hA lam) = 1 by
      rw [← Matrix.one_kronecker_one, ← sum_spectralProj_eq_one hA]
      ext ⟨w₁, v₁⟩ ⟨w₂, v₂⟩; simp [Matrix.sum_apply, Finset.mul_sum], Matrix.one_mulVec]

/-- Under controllability of `(B, r)`, distinct perturbations `J_{λ₁}` and `J_{λ₂}` have disjoint
spectra. -/
theorem disjoint_spectrumFinset_rankOnePerturb {B : Matrix W W ℂ} (hB : B.IsHermitian) {r : W}
    (hc : IsControllable B r) {lam₁ lam₂ : ℝ} (hne : lam₁ ≠ lam₂) :
    Disjoint (spectrumFinset (rankOnePerturb_isHermitian hB r lam₁))
      (spectrumFinset (rankOnePerturb_isHermitian hB r lam₂)) := by
  rw [Finset.disjoint_left]; intro μ h1 h2
  have he : ∀ lam, μ ∈ spectrumFinset (rankOnePerturb_isHermitian hB r lam) →
      (phiLambda hB r lam).eval μ = 0 := fun lam h ↦ by
    rw [← realCharpoly_rankOnePerturb hB r lam]
    exact (realCharpoly_eval_eq_zero_iff (rankOnePerturb_isHermitian hB r lam) μ).mpr h
  have he1 := he lam₁ h1; have he2 := he lam₂ h2
  simp only [phiLambda_def, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] at he1 he2
  have hq0 : (realCharpoly (deleteVertex_isHermitian hB r)).eval μ = 0 :=
    (mul_eq_zero.mp (by linarith :
      (lam₂ - lam₁) * (realCharpoly (deleteVertex_isHermitian hB r)).eval μ = 0)).resolve_left
      (sub_ne_zero.mpr hne.symm)
  have hp0 : (realCharpoly hB).eval μ = 0 := by rw [hq0, mul_zero, sub_zero] at he1; exact he1
  obtain ⟨a, b, hab⟩ := hc.isCoprime_realCharpoly hB
  have h10 := congr_arg (Polynomial.eval μ) hab; simp [hp0, hq0] at h10
/-- Sharp repair of Lemma 3 (`lemma:chiral`, eq. (12)): eigenprojector tensor factorization. -/
theorem spectralProj_rootedProductMatrix_of_controllable {A : Matrix V V ℂ} {B : Matrix W W ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {r : W} (hc : IsControllable B r)
    {lam θ : ℝ} (hlam : lam ∈ spectrumFinset hA)
    (hθ : θ ∈ spectrumFinset (rankOnePerturb_isHermitian hB r lam)) :
    spectralProj (rootedProductMatrix_isHermitian hA hB r) θ =
      spectralProj (rankOnePerturb_isHermitian hB r lam) θ ⊗ₖ spectralProj hA lam := by
  rw [spectralProj_rootedProductMatrix_eq_sum hA hB r θ]
  refine Finset.sum_eq_single lam (fun lam' _ hne ↦ ?_) (fun hnot ↦ absurd hlam hnot)
  rw [spectralProj_eq_zero_of_notMem _
    (Finset.disjoint_left.mp (disjoint_spectrumFinset_rankOnePerturb hB hc hne.symm) hθ),
    Matrix.zero_kronecker]
/-- Inherited quarrel function `q'` on the rooted product induced by `q` on `A`. -/
noncomputable def inheritedQuarrel {A : Matrix V V ℂ} {B : Matrix W W ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (r : W) (q : ℝ → ℝ) (θ : ℝ) : ℝ :=
  if h : ∃ lam ∈ spectrumFinset hA, θ ∈ spectrumFinset (rankOnePerturb_isHermitian hB r lam) then
    q h.choose else 0
theorem inheritedQuarrel_def {A : Matrix V V ℂ} {B : Matrix W W ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (r : W) (q : ℝ → ℝ) (θ : ℝ) :
    inheritedQuarrel hA hB r q θ =
      if h : ∃ lam ∈ spectrumFinset hA, θ ∈ spectrumFinset (rankOnePerturb_isHermitian hB r lam)
      then q h.choose else 0 := by rfl
theorem inheritedQuarrel_eq {A : Matrix V V ℂ} {B : Matrix W W ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {r : W} (hc : IsControllable B r)
    (q : ℝ → ℝ) {lam θ : ℝ} (hlam : lam ∈ spectrumFinset hA)
    (hθ : θ ∈ spectrumFinset (rankOnePerturb_isHermitian hB r lam)) :
    inheritedQuarrel hA hB r q θ = q lam := by
  have hex : ∃ lam' ∈ spectrumFinset hA,
      θ ∈ spectrumFinset (rankOnePerturb_isHermitian hB r lam') := ⟨lam, hlam, hθ⟩
  simp only [inheritedQuarrel_def, hex, ↓reduceDIte]; by_contra hne
  exact Finset.disjoint_left.mp
    (disjoint_spectrumFinset_rankOnePerturb hB hc fun h' ↦ hne (by rw [h'])) hex.choose_spec.2 hθ
/-- Inherited strong cospectrality and inherited quarrel (Lemma 3, eq. (13)). -/
theorem hasQuarrel_rootedProduct_of_controllable {A : Matrix V V ℂ} {B : Matrix W W ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {r : W} (hc : IsControllable B r)
    {a b : V} {q : ℝ → ℝ} (hq : HasQuarrel hA a b q) (y : W) :
    HasQuarrel (rootedProductMatrix_isHermitian hA hB r) (y, a) (y, b)
      (inheritedQuarrel hA hB r q) := by
  rw [hasQuarrel_def]; intro θ
  by_cases hex : ∃ lam ∈ spectrumFinset hA,
      θ ∈ spectrumFinset (rankOnePerturb_isHermitian hB r lam)
  · rcases hex with ⟨lam, hlam, hθ⟩
    rw [spectralProj_rootedProductMatrix_of_controllable hA hB hc hlam hθ,
      inheritedQuarrel_eq hA hB hc q hlam hθ]
    ext ⟨y', x'⟩; have hqx := congr_fun ((hasQuarrel_def hA a b q).mp hq lam) x'
    simp only [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.kronecker_apply,
      Pi.smul_apply, smul_eq_mul] at hqx ⊢; rw [hqx]; ring
  · rw [show spectralProj (rootedProductMatrix_isHermitian hA hB r) θ = 0 by
      rw [spectralProj_rootedProductMatrix_eq_sum hA hB r θ]
      exact Finset.sum_eq_zero fun lam hlam ↦ by
        rw [spectralProj_eq_zero_of_notMem _ (fun hθ ↦ hex ⟨lam, hlam, hθ⟩), Matrix.zero_kronecker],
      Matrix.zero_mulVec, Matrix.zero_mulVec, smul_zero]
/-- Eigenvalue support decomposition in a controllable rooted product. -/
theorem eigenvalueSupport_rootedProduct_subset {A : Matrix V V ℂ} {B : Matrix W W ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {r : W} (hc : IsControllable B r)
    (y : W) (a : V) {θ : ℝ}
    (hθ : θ ∈ eigenvalueSupport (rootedProductMatrix_isHermitian hA hB r) (y, a)) :
    ∃! lam : ℝ, lam ∈ eigenvalueSupport hA a ∧
      θ ∈ spectrumFinset (rankOnePerturb_isHermitian hB r lam) := by
  rw [mem_eigenvalueSupport_iff_diag_ne_zero, spectralProj_rootedProductMatrix_eq_sum hA hB r θ,
    Matrix.sum_apply] at hθ
  obtain ⟨lam, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hθ
  simp only [Matrix.kronecker_apply] at hne
  have hθ_mem : θ ∈ spectrumFinset (rankOnePerturb_isHermitian hB r lam) := by
    by_contra hnot
    exact left_ne_zero_of_mul hne (by rw [spectralProj_eq_zero_of_notMem _ hnot]; simp)
  refine ⟨lam, ⟨(mem_eigenvalueSupport_iff_diag_ne_zero hA a lam).mpr (right_ne_zero_of_mul hne),
    hθ_mem⟩, fun lam' ⟨_, hθ'⟩ ↦ ?_⟩
  by_contra hne_lam
  exact Finset.disjoint_left.mp (disjoint_spectrumFinset_rankOnePerturb hB hc hne_lam) hθ' hθ_mem

/-- Counterexample to literal Lemma 3 without controllability: `X = P₂`, `Y = P₃` rooted
at `r = 1` violates both `E₀(X^{(Y, 1)}) = E₀(J₁) ⊗ E₁(X)` and strong cospectrality. -/
theorem counterexample_lemma3_noncontrollable :
    let X : SimpleGraph (Fin 2) := SimpleGraph.pathGraph 2
    let Y : SimpleGraph (Fin 3) := SimpleGraph.pathGraph 3
    let hX := isHermitian_simpleGraph_adjMatrix X
    let hY := isHermitian_simpleGraph_adjMatrix Y
    let hXY := rootedProductMatrix_isHermitian hX hY (1 : Fin 3)
    AreStronglyCospectral hX (0 : Fin 2) (1 : Fin 2) ∧ (1 : ℝ) ∈ spectrumFinset hX ∧
    (0 : ℝ) ∈ spectrumFinset (rankOnePerturb_isHermitian hY (1 : Fin 3) 1) ∧
    spectralProj hXY 0 ≠
      spectralProj (rankOnePerturb_isHermitian hY (1 : Fin 3) 1) 0 ⊗ₖ spectralProj hX 1 ∧
    ¬ AreStronglyCospectral hXY ((0 : Fin 3), (0 : Fin 2)) ((0 : Fin 3), (1 : Fin 2)) := by
  intro G Y hX hY hXY
  let P (s : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℂ)⁻¹ • !![1, s; s, 1]
  let Q : Matrix (Fin 3) (Fin 3) ℂ := (2 : ℂ)⁻¹ • !![1, 0, -1; 0, 0, 0; -1, 0, 1]
  have hEX : ∀ s : ℝ, s = 1 ∨ s = -1 → spectralProj hX s = P (s : ℂ) := fun s hs ↦ by
    symm; refine spectralProj_eq_of_eigenspace hX s
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [P])
      (by ext i j; rcases hs with rfl | rfl <;> fin_cases i <;> fin_cases j <;>
        simp [G, P, Matrix.mul_apply, Fin.sum_univ_two, SimpleGraph.adjMatrix_apply,
          SimpleGraph.pathGraph_adj])
      (fun v hv ↦ by
        have hv1 : v 1 = (s : ℂ) * v 0 := by simpa [G, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          SimpleGraph.adjMatrix_apply, SimpleGraph.pathGraph_adj] using congr_fun hv 0
        rcases hs with rfl | rfl <;> (ext i; fin_cases i <;>
          simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv1] <;> ring))
  have hspX : spectrumFinset hX = {1, -1} := by
    ext μ; rw [← realCharpoly_eval_eq_zero_iff hX,
      show realCharpoly hX = X ^ 2 - 1 from realCharpoly_pathGraph_two]
    simp [sub_eq_zero, sq_eq_one_iff]
  have hEJ0 : ∀ lam : ℝ, spectralProj (rankOnePerturb_isHermitian hY (1 : Fin 3) lam) 0 = Q :=
    fun lam ↦ by
      symm; refine spectralProj_eq_of_eigenspace (rankOnePerturb_isHermitian hY (1 : Fin 3) lam) 0
        (by ext i j; fin_cases i <;> fin_cases j <;> simp [Q])
        (by ext i j; fin_cases i <;> fin_cases j <;> simp [Y, Q, rankOnePerturb_def,
          Matrix.mul_apply, single, Fin.sum_univ_three, SimpleGraph.adjMatrix_apply,
          SimpleGraph.pathGraph_adj])
        (fun v hv ↦ by
          have hv1 : v 1 = 0 := by
            simpa [Y, rankOnePerturb_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three, single,
              SimpleGraph.adjMatrix_apply, SimpleGraph.pathGraph_adj] using congr_fun hv 0
          have hv2 : v 2 = -v 0 := by
            have h1 := congr_fun hv 1; simp [Y, rankOnePerturb_def, Matrix.mulVec, dotProduct,
              Fin.sum_univ_three, single, SimpleGraph.adjMatrix_apply, SimpleGraph.pathGraph_adj,
              hv1] at h1; linear_combination h1
          ext i; fin_cases i <;>
            simp [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hv1, hv2] <;> ring)
  have hEXY0 : spectralProj hXY 0 = Q ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [spectralProj_rootedProductMatrix_eq_sum hX hY (1 : Fin 3) 0, hspX,
      Finset.sum_pair (by norm_num : (1 : ℝ) ≠ -1), hEJ0 1, hEJ0 (-1), hEX 1 (Or.inl rfl),
      hEX (-1) (Or.inr rfl), ← Matrix.kronecker_add]
    congr 1; ext i j; fin_cases i <;> fin_cases j <;> norm_num [P]
  refine ⟨(areStronglyCospectral_def _ _ _).mpr
    ⟨fun μ ↦ if μ = 1 then 0 else Real.pi, (hasQuarrel_def _ _ _ _).mpr fun μ ↦ by
      by_cases h1 : μ = 1
      · subst h1; rw [hEX 1 (Or.inl rfl)]; ext i; fin_cases i <;> simp [P]
      · by_cases hm1 : μ = -1
        · subst hm1; rw [hEX (-1) (Or.inr rfl)]
          ext i; fin_cases i <;> simp [P, h1, mul_comm Complex.I _, Complex.exp_pi_mul_I]
        · rw [spectralProj_eq_zero_of_notMem hX (by rw [hspX]; simp [h1, hm1]),
            Matrix.zero_mulVec, Matrix.zero_mulVec, smul_zero]⟩,
    by rw [hspX]; simp, by
      by_contra hnot; have h0 := congr_fun (congr_fun ((hEJ0 1).symm.trans
        (spectralProj_eq_zero_of_notMem _ hnot)) 0) 0; norm_num [Q] at h0,
    fun heq ↦ by
      rw [hEXY0, hEJ0 1, hEX 1 (Or.inl rfl)] at heq
      have h00 := congr_fun (congr_fun heq ((0 : Fin 3), (0 : Fin 2))) ((0 : Fin 3), (0 : Fin 2))
      norm_num [Q, P] at h00,
    fun hsc ↦ by
      rcases (areStronglyCospectral_def _ _ _).mp hsc with ⟨q, hq⟩
      have h0 := hq.spectralProj_apply_eq 0
      rw [hEXY0, Matrix.kronecker_apply, Matrix.one_apply] at h0; norm_num [Q] at h0⟩

end Papers.arxiv_2609_14537
