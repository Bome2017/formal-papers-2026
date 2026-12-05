module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weibo Fu, Qian Qin, Guanyang Wang,
   "Spectral Gap for the Binary Fixed-Margin Swap Chain", arXiv:2606.22636,
   https://arxiv.org/abs/2606.22636. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Positive

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Quotient/Intertwining Eigenvalue Bounds, Row-Substochastic Matrices, and Falling Factorials

This module formalizes the linear-algebraic and combinatorial ingredients used in the harmonic
sector analysis of the three-row swap chain:

## Main Results

- `hasEigenvalue_of_intertwining`: if `A ∘ T = T ∘ M` for a linear map `T : U → W` from a
  finite-dimensional vector space `U`, then every eigenvalue of `A` on `range T` is an eigenvalue
  of `M`.
- `quotient_intertwining_eigenvalue_le_linear`, `quotient_intertwining_eigenvalue_le`, and
  `inner_le_two_mul_norm_sq_of_intertwining`: if `A ∘ T = T ∘ (I + ε C)` with `ε ∈ {1, -1}` and
  every real eigenvalue of `C` has absolute value at most `1`, then every real eigenvalue of `A`
  on `range T` is at most `2` (and if `A` is self-adjoint, its Rayleigh quotient on `range T` is
  at most `2`).
- `norm_eigenvalue_le_one_of_rowSum_le_one`, `spectralRadius_le_one_of_rowSum_le_one`, and
  `abs_real_eigenvalue_le_one_of_rowSum_le_one`: every complex or real eigenvalue (and the complex
  spectral radius) of an entrywise nonnegative matrix with row sums at most `1` has modulus at
  most `1`.
- `matrixTensorOp`, `abs_eigenvalue_matrixTensorOp_le_one`, and
  `quotient_intertwining_eigenvalue_le_of_matrix_rowSum`: lifting a row-substochastic matrix `C`
  to the tensor action `C ⊗ Id_V` on `I → V`, bounding its real eigenvalues by `1`, and deducing
  the eigenvalue bound `≤ 2` under intertwining.
- `descFactorial_add_descFactorial_le` and `descFactorial_mul_add_le`: subadditivity of falling
  factorials `(x)_ℓ (u)_m + (y)_ℓ (v)_m ≤ (x + y)_ℓ (u + v)_m` whenever `(ℓ, m) ≠ (0, 0)`.

## Source Correspondence

Formalizes the falling-factorial subadditivity step of Lemma 5.8 (`lem:row-substochastic`), the
row-substochastic spectral radius bound of Lemma 5.8, and the quotient/intertwining eigenvalue
bound of Lemma 5.9 (`lem:quotient`) in Section 5.3.2 of Weibo Fu, Qian Qin, and Guanyang Wang,
*Spectral Gap for the Binary Fixed-Margin Swap Chain* (`arXiv:2606.22636`), using standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2606_22636

open scoped Matrix RealInnerProductSpace

/-! ### Part 1: Quotient and Intertwining Eigenvalue Bounds -/

section Intertwining

private lemma pow_intertwine {K U W : Type*} [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]
    (T : U →ₗ[K] W) (A : Module.End K W) (M : Module.End K U)
    (hAT : A.comp T = T.comp M) :
    ∀ (n : ℕ) (u : U), T ((M ^ n) u) = (A ^ n) (T u)
  | 0, u => rfl
  | n + 1, u => by
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
    have hstep : T (M ((M ^ n) u)) = A (T ((M ^ n) u)) :=
      (LinearMap.congr_fun hAT ((M ^ n) u)).symm
    rw [hstep, pow_intertwine T A M hAT n u]

private lemma aeval_intertwine {K U W : Type*} [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]
    (T : U →ₗ[K] W) (A : Module.End K W) (M : Module.End K U)
    (hAT : A.comp T = T.comp M) (q : Polynomial K) (u : U) :
    T (Polynomial.aeval M q u) = Polynomial.aeval A q (T u) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial n a =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
      mul_apply_eq_comp, one_apply_eq_self, map_smul, pow_intertwine T A M hAT n u]

private lemma pow_eigenvector {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (A : Module.End K W) {lam : K} {w : W} (heig : A w = lam • w) :
    ∀ (n : ℕ), (A ^ n) w = (lam ^ n) • w
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ', pow_succ', mul_apply_eq_comp, pow_eigenvector A heig n, map_smul, heig,
      smul_smul, mul_comm]

private lemma aeval_eigenvector {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (A : Module.End K W) {lam : K} {w : W} (heig : A w = lam • w) (q : Polynomial K) :
    Polynomial.aeval A q w = (Polynomial.eval lam q) • w := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply, Polynomial.eval_add, add_smul, hp, hq]
  | monomial n a =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
      mul_apply_eq_comp, one_apply_eq_self, Polynomial.eval_monomial,
      pow_eigenvector A heig n, smul_smul]

/-- If `A ∘ T = T ∘ M` for a linear map `T : U → W` out of a finite-dimensional vector space `U`,
then every eigenvalue of `A` with an eigenvector in `range T` is also an eigenvalue of `M`. -/
theorem hasEigenvalue_of_intertwining {K U W : Type*} [Field K]
    [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [AddCommGroup W] [Module K W]
    (T : U →ₗ[K] W) (A : Module.End K W) (M : Module.End K U)
    (hAT : A.comp T = T.comp M)
    {lam : K} {w : W} (hw_ne : w ≠ 0) (hw_mem : w ∈ LinearMap.range T)
    (heig : A w = lam • w) :
    Module.End.HasEigenvalue M lam := by
  let p : Polynomial K := minpoly K M
  have hint : IsIntegral K M := Algebra.IsIntegral.isIntegral M
  have hp_ne : p ≠ 0 := minpoly.ne_zero hint
  have hp_aeval : Polynomial.aeval M p = 0 := minpoly.aeval K M
  obtain ⟨u, hu⟩ := hw_mem
  have hroot : p.IsRoot lam := by
    have h0 : Polynomial.eval lam p • w = 0 := by
      rw [← aeval_eigenvector A heig p, ← hu, ← aeval_intertwine T A M hAT p u, hp_aeval]
      simp
    exact (smul_eq_zero.mp h0).resolve_right hw_ne
  obtain ⟨q, hpq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  have hq_ne : q ≠ 0 := by
    rintro rfl
    simp [hpq] at hp_ne
  have hq_deg : q.natDegree < p.natDegree := by
    rw [hpq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero lam) hq_ne,
      Polynomial.natDegree_X_sub_C]
    omega
  have hq_aeval_ne : Polynomial.aeval M q ≠ 0 := by
    intro hzero
    have hdvd : p ∣ q := minpoly.dvd K M hzero
    have hle : p.natDegree ≤ q.natDegree := Polynomial.natDegree_le_of_dvd hdvd hq_ne
    omega
  have hex : ∃ v₀ : U, Polynomial.aeval M q v₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hq_aeval_ne (LinearMap.ext hall)
  obtain ⟨v₀, hv₀⟩ := hex
  let v : U := Polynomial.aeval M q v₀
  have hv_eig : M v = lam • v := by
    have hsub : (M - lam • (LinearMap.id : Module.End K U)) v = 0 := by
      have hfactor :
          Polynomial.aeval M (Polynomial.X - Polynomial.C lam) (Polynomial.aeval M q v₀) = 0 := by
        rw [← mul_apply_eq_comp, ← map_mul, ← hpq, hp_aeval]
        simp
      simpa [v, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
        using hfactor
    exact sub_eq_zero.mp (by simpa [LinearMap.sub_apply] using hsub)
  have hv_mem : v ∈ Module.End.eigenspace M lam :=
    Module.End.mem_eigenspace_iff.mpr hv_eig
  exact Module.End.hasEigenvalue_of_hasEigenvector ⟨hv_mem, hv₀⟩

/-- Linear-space form of the quotient/intertwining eigenvalue bound: if `A ∘ T = T ∘ (I + ε C)`
with `ε ∈ {1, -1}` and every real eigenvalue of `C` has absolute value at most `1`, then every
real eigenvalue of `A` with an eigenvector in `range T` is at most `2`. -/
theorem quotient_intertwining_eigenvalue_le_linear
    {U W : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    [AddCommGroup W] [Module ℝ W]
    (T : U →ₗ[ℝ] W) (A : Module.End ℝ W) (C : Module.End ℝ U) (ε : ℝ)
    (hε : ε = 1 ∨ ε = -1)
    (hAT : A.comp T = T.comp (LinearMap.id + ε • C))
    (hρ : ∀ (μ : ℝ), Module.End.HasEigenvalue C μ → |μ| ≤ 1)
    {lam : ℝ} {w : W} (hw_ne : w ≠ 0) (hw_mem : w ∈ LinearMap.range T)
    (heig : A w = lam • w) :
    lam ≤ 2 := by
  have hM : Module.End.HasEigenvalue (LinearMap.id + ε • C) lam :=
    hasEigenvalue_of_intertwining T A (LinearMap.id + ε • C) hAT hw_ne hw_mem heig
  obtain ⟨v, hv⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hM
  have hv_eq : v + ε • C v = lam • v := by
    simpa [LinearMap.add_apply, LinearMap.smul_apply] using hv.apply_eq_smul
  have hε_sq : ε * ε = 1 := by
    rcases hε with rfl | rfl <;> norm_num
  have hε_abs : |ε| = 1 := by
    rcases hε with rfl | rfl <;> norm_num
  have hCv : C v = (ε * (lam - 1)) • v := by
    have h1 : ε • C v = (lam - 1) • v := by
      rw [sub_smul, one_smul]
      exact eq_sub_of_add_eq' hv_eq
    have h2 : ε • (ε • C v) = ε • ((lam - 1) • v) := congrArg (ε • ·) h1
    rw [smul_smul, hε_sq, one_smul, smul_smul] at h2
    exact h2
  have hC_eig : Module.End.HasEigenvalue C (ε * (lam - 1)) :=
    Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr hCv, hv.2⟩
  have hbound : |ε * (lam - 1)| ≤ 1 := hρ (ε * (lam - 1)) hC_eig
  rw [abs_mul, hε_abs, one_mul] at hbound
  linarith [(abs_le.mp hbound).2]

/-- Inner-product space form of the quotient/intertwining eigenvalue bound: if `U` is a
finite-dimensional real inner-product space, `W` is a real inner-product space,
`A ∘ T = T ∘ (I + ε C)` with `ε ∈ {1, -1}`, and every real eigenvalue of `C` has absolute value
at most `1`, then every real eigenvalue of `A` on `range T` is at most `2`. -/
theorem quotient_intertwining_eigenvalue_le
    {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (T : U →ₗ[ℝ] W) (A : Module.End ℝ W) (C : Module.End ℝ U) (ε : ℝ)
    (hε : ε = 1 ∨ ε = -1)
    (hAT : A.comp T = T.comp (LinearMap.id + ε • C))
    (hρ : ∀ (μ : ℝ), Module.End.HasEigenvalue C μ → |μ| ≤ 1)
    {lam : ℝ} {w : W} (hw_ne : w ≠ 0) (hw_mem : w ∈ LinearMap.range T)
    (heig : A w = lam • w) :
    lam ≤ 2 :=
  quotient_intertwining_eigenvalue_le_linear T A C ε hε hAT hρ hw_ne hw_mem heig

/-- Self-adjoint Rayleigh-quotient form of the quotient/intertwining bound: if `A` is symmetric
and `A ∘ T = T ∘ (I + ε C)` with `ε ∈ {1, -1}` and every real eigenvalue of `C` bounded in
modulus by `1`, then `⟪A w, w⟫ ≤ 2 ‖w‖²` for every `w ∈ range T`. -/
theorem inner_le_two_mul_norm_sq_of_intertwining
    {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (T : U →ₗ[ℝ] W) (A : Module.End ℝ W) (C : Module.End ℝ U) (ε : ℝ)
    (hSymm : A.IsSymmetric)
    (hε : ε = 1 ∨ ε = -1)
    (hAT : A.comp T = T.comp (LinearMap.id + ε • C))
    (hρ : ∀ (μ : ℝ), Module.End.HasEigenvalue C μ → |μ| ≤ 1)
    {w : W} (hw_mem : w ∈ LinearMap.range T) :
    ⟪A w, w⟫ ≤ 2 * ‖w‖ ^ 2 := by
  let R : Submodule ℝ W := LinearMap.range T
  have hinv : ∀ x ∈ R, A x ∈ R := by
    rintro _ ⟨u, rfl⟩
    exact ⟨((LinearMap.id + ε • C : Module.End ℝ U) u), (LinearMap.congr_fun hAT u).symm⟩
  let AR : Module.End ℝ R := A.restrict hinv
  have hAR_symm : AR.IsSymmetric := fun x y => hSymm x.1 y.1
  let n : ℕ := Module.finrank ℝ R
  let e : OrthonormalBasis (Fin n) ℝ R := hAR_symm.eigenvectorBasis rfl
  let ev : Fin n → ℝ := hAR_symm.eigenvalues rfl
  let x : R := ⟨w, hw_mem⟩
  have hev_le : ∀ i : Fin n, ev i ≤ 2 := by
    intro i
    have hv_ne : (e i : W) ≠ 0 := by
      have hnorm : ‖(e i : R)‖ = 1 := e.orthonormal.1 i
      intro hzero
      have : (e i : R) = 0 := Subtype.ext hzero
      rw [this, norm_zero] at hnorm
      norm_num at hnorm
    have hAe : A (e i : W) = ev i • (e i : W) := by
      have hARe : AR (e i) = ev i • e i := hAR_symm.apply_eigenvectorBasis rfl i
      exact congrArg Subtype.val hARe
    exact quotient_intertwining_eigenvalue_le T A C ε hε hAT hρ hv_ne (e i).2 hAe
  have hARx : AR x = ∑ i : Fin n, (ev i * e.repr x i) • e i := by
    conv_lhs => rw [← e.sum_repr' x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hAR_symm.apply_eigenvectorBasis rfl i, smul_smul, mul_comm, e.repr_apply_apply]
    simp [e, ev]
  have hinner : ⟪A w, w⟫ = ∑ i : Fin n, ev i * (e.repr x i) ^ 2 := by
    have hAw : ⟪A w, w⟫ = ⟪AR x, x⟫ := rfl
    rw [hAw, hARx, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_left, conj_trivial, ← e.repr_apply_apply x i]
    ring
  have hnorm : ‖w‖ ^ 2 = ∑ i : Fin n, (e.repr x i) ^ 2 := by
    have hxw : ‖w‖ ^ 2 = ‖x‖ ^ 2 := rfl
    rw [hxw, ← e.repr.norm_map x, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
  rw [hinner, hnorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hsq : 0 ≤ (e.repr x i) ^ 2 := sq_nonneg _
  nlinarith [hev_le i]

end Intertwining

/-! ### Part 2: Row-Substochastic Matrices and Tensor Action `C ⊗ Id_V` -/

section RowSubstochastic

/-- Every complex eigenvalue of an entrywise nonnegative real matrix whose row sums are at most
`1` has modulus at most `1`. -/
theorem norm_eigenvalue_le_one_of_rowSum_le_one {I : Type*} [Fintype I]
    {C : Matrix I I ℝ} (hC : ∀ i j, 0 ≤ C i j) (hrow : ∀ i, ∑ j, C i j ≤ 1)
    (μ : ℂ) (z : I → ℂ) (hz : z ≠ 0) (hCz : C.map (Complex.ofReal) *ᵥ z = μ • z) :
    ‖μ‖ ≤ 1 := by
  have hCv : C *ᵥ (fun _ : I => (1 : ℝ)) ≤ (1 : ℝ) • (fun _ : I => (1 : ℝ)) := by
    intro i
    simpa [Matrix.mulVec, dotProduct] using hrow i
  exact Matrix.norm_le_of_mulVec_le_smul hC (fun _ => zero_lt_one) hCv hz hCz

/-- The complex spectral radius of an entrywise nonnegative real matrix whose row sums are at
most `1` is at most `1`. -/
theorem spectralRadius_le_one_of_rowSum_le_one {I : Type*} [Fintype I]
    {C : Matrix I I ℝ} (hC : ∀ i j, 0 ≤ C i j) (hrow : ∀ i, ∑ j, C i j ≤ 1) :
    spectralRadius ℂ (C.map (Complex.ofReal) : Matrix I I ℂ) ≤ 1 := by
  classical
  rw [spectralRadius_eq_of_unital]
  refine iSup₂_le fun μ hμ => ?_
  obtain ⟨z, hz, hCz⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.1 hμ
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (norm_eigenvalue_le_one_of_rowSum_le_one hC hrow μ z hz hCz)

/-- Every real eigenvalue of an entrywise nonnegative real matrix whose row sums are at most `1`
has absolute value at most `1`. -/
theorem abs_real_eigenvalue_le_one_of_rowSum_le_one {I : Type*} [Fintype I]
    {C : Matrix I I ℝ} (hC : ∀ i j, 0 ≤ C i j) (hrow : ∀ i, ∑ j, C i j ≤ 1)
    (μ : ℝ) (v : I → ℝ) (hv : v ≠ 0) (hCv : C *ᵥ v = μ • v) :
    |μ| ≤ 1 := by
  let z : I → ℂ := fun i => (v i : ℂ)
  have hz : z ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    intro hzero
    exact hi (Complex.ofReal_eq_zero.mp (congrFun hzero i))
  have hCz : C.map (Complex.ofReal) *ᵥ z = (μ : ℂ) • z := by
    ext i
    simpa [z, Matrix.mulVec, dotProduct] using congrArg Complex.ofReal (congrFun hCv i)
  have hnorm := norm_eigenvalue_le_one_of_rowSum_le_one hC hrow (μ : ℂ) z hz hCz
  simpa [Complex.norm_real, Real.norm_eq_abs] using hnorm

/-- The tensor-product action `C ⊗ Id_V` of a real matrix `C : Matrix I I ℝ` on `I → V`, given
coordinatewise by `(matrixTensorOp C f) i = ∑ j, C i j • f j`. -/
def matrixTensorOp {I : Type*} [Fintype I] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (C : Matrix I I ℝ) : Module.End ℝ (I → V) where
  toFun f i := ∑ j : I, C i j • f j
  map_add' f g := by
    ext i
    simp [smul_add, Finset.sum_add_distrib]
  map_smul' r f := by
    ext i
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact smul_comm (C i j) r (f j)

/-- Definitional formula for `matrixTensorOp`. -/
theorem matrixTensorOp_def {I : Type*} [Fintype I] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (C : Matrix I I ℝ) :
    (matrixTensorOp (V := V) C : (I → V) → (I → V)) = fun f i => ∑ j : I, C i j • f j := by
  rfl

/-- Evaluation of `matrixTensorOp C` on a function `f : I → V` at index `i : I`. -/
@[simp]
theorem matrixTensorOp_apply {I : Type*} [Fintype I] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (C : Matrix I I ℝ) (f : I → V) (i : I) :
    matrixTensorOp C f i = ∑ j : I, C i j • f j := by
  rfl

/-- Every real eigenvalue of the tensor action `C ⊗ Id_V` of an entrywise nonnegative real matrix
with row sums at most `1` has absolute value at most `1`. -/
theorem abs_eigenvalue_matrixTensorOp_le_one {I : Type*} [Fintype I]
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    {C : Matrix I I ℝ} (hC : ∀ i j, 0 ≤ C i j) (hrow : ∀ i, ∑ j, C i j ≤ 1)
    {μ : ℝ} (hμ : Module.End.HasEigenvalue (matrixTensorOp (V := V) C) μ) :
    |μ| ≤ 1 := by
  obtain ⟨f, hf⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hμ
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hf.2
  let b := Module.Basis.ofVectorSpace ℝ V
  have hrep_ne : b.repr (f i₀) ≠ 0 := by
    intro hzero
    exact hi₀ (b.repr.injective (by simpa using hzero))
  obtain ⟨k, hk⟩ := Finsupp.ne_iff.mp hrep_ne
  let φ : V →ₗ[ℝ] ℝ := b.coord k
  let v : I → ℝ := fun i => φ (f i)
  have hv_ne : v ≠ 0 := by
    intro hzero
    have h0 : φ (f i₀) = 0 := congrFun hzero i₀
    exact hk h0
  have hCv : C *ᵥ v = μ • v := by
    ext i
    have hfi : ∑ j : I, C i j • f j = μ • f i := by
      simpa [matrixTensorOp_apply] using congrFun hf.apply_eq_smul i
    have hφ := congrArg φ hfi
    simpa [v, Matrix.mulVec, dotProduct, map_sum, map_smul, smul_eq_mul] using hφ
  exact abs_real_eigenvalue_le_one_of_rowSum_le_one hC hrow μ v hv_ne hCv

/-- Combined quotient/intertwining bound for a matrix tensor action `C ⊗ Id_V` where `C` is
entrywise nonnegative with row sums at most `1`. -/
theorem quotient_intertwining_eigenvalue_le_of_matrix_rowSum {I V W : Type*} [Fintype I]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W]
    {C : Matrix I I ℝ} (hC : ∀ i j, 0 ≤ C i j) (hrow : ∀ i, ∑ j, C i j ≤ 1)
    (T : (I → V) →ₗ[ℝ] W) (A : Module.End ℝ W) (ε : ℝ)
    (hε : ε = 1 ∨ ε = -1)
    (hAT : A.comp T = T.comp (LinearMap.id + ε • matrixTensorOp C))
    {lam : ℝ} {w : W} (hw_ne : w ≠ 0) (hw_mem : w ∈ LinearMap.range T)
    (heig : A w = lam • w) :
    lam ≤ 2 :=
  quotient_intertwining_eigenvalue_le_linear T A (matrixTensorOp C) ε hε hAT
    (fun _ hμ => abs_eigenvalue_matrixTensorOp_le_one hC hrow hμ) hw_ne hw_mem heig

end RowSubstochastic

/-! ### Part 3: Falling-Factorial Subadditivity -/

section FallingFactorial

/-- For `ℓ ≥ 1`, the falling factorial is superadditive: `(x)_ℓ + (y)_ℓ ≤ (x + y)_ℓ`. -/
theorem descFactorial_add_descFactorial_le (x y : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    x.descFactorial ℓ + y.descFactorial ℓ ≤ (x + y).descFactorial ℓ := by
  induction ℓ, hℓ using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ]
    have hx : x - k ≤ x + y - k := Nat.sub_le_sub_right (Nat.le_add_right x y) k
    have hy : y - k ≤ x + y - k := Nat.sub_le_sub_right (Nat.le_add_left y x) k
    calc
      (x - k) * x.descFactorial k + (y - k) * y.descFactorial k
          ≤ (x + y - k) * x.descFactorial k + (x + y - k) * y.descFactorial k :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hx) (Nat.mul_le_mul_right _ hy)
      _ = (x + y - k) * (x.descFactorial k + y.descFactorial k) := by ring
      _ ≤ (x + y - k) * (x + y).descFactorial k := Nat.mul_le_mul_left _ ih

/-- Two-variable falling-factorial subadditivity: whenever `(ℓ, m) ≠ (0, 0)`,
`(x)_ℓ (u)_m + (y)_ℓ (v)_m ≤ (x + y)_ℓ (u + v)_m`. -/
theorem descFactorial_mul_add_le (x y u v ℓ m : ℕ) (h : ℓ ≠ 0 ∨ m ≠ 0) :
    x.descFactorial ℓ * u.descFactorial m + y.descFactorial ℓ * v.descFactorial m ≤
      (x + y).descFactorial ℓ * (u + v).descFactorial m := by
  rcases h with hℓ | hm
  · have hℓ' : 1 ≤ ℓ := Nat.one_le_iff_ne_zero.mpr hℓ
    have hu : u.descFactorial m ≤ (u + v).descFactorial m :=
      Nat.descFactorial_le m (Nat.le_add_right u v)
    have hv : v.descFactorial m ≤ (u + v).descFactorial m :=
      Nat.descFactorial_le m (Nat.le_add_left v u)
    calc
      x.descFactorial ℓ * u.descFactorial m + y.descFactorial ℓ * v.descFactorial m
          ≤ x.descFactorial ℓ * (u + v).descFactorial m +
              y.descFactorial ℓ * (u + v).descFactorial m :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hu) (Nat.mul_le_mul_left _ hv)
      _ = (x.descFactorial ℓ + y.descFactorial ℓ) * (u + v).descFactorial m := by ring
      _ ≤ (x + y).descFactorial ℓ * (u + v).descFactorial m :=
        Nat.mul_le_mul_right _ (descFactorial_add_descFactorial_le x y hℓ')
  · have hm' : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    have hx : x.descFactorial ℓ ≤ (x + y).descFactorial ℓ :=
      Nat.descFactorial_le ℓ (Nat.le_add_right x y)
    have hy : y.descFactorial ℓ ≤ (x + y).descFactorial ℓ :=
      Nat.descFactorial_le ℓ (Nat.le_add_left y x)
    calc
      x.descFactorial ℓ * u.descFactorial m + y.descFactorial ℓ * v.descFactorial m
          ≤ (x + y).descFactorial ℓ * u.descFactorial m +
              (x + y).descFactorial ℓ * v.descFactorial m :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hx) (Nat.mul_le_mul_right _ hy)
      _ = (x + y).descFactorial ℓ * (u.descFactorial m + v.descFactorial m) := by ring
      _ ≤ (x + y).descFactorial ℓ * (u + v).descFactorial m :=
        Nat.mul_le_mul_left _ (descFactorial_add_descFactorial_le u v hm')

end FallingFactorial

end Papers.arxiv_2606_22636
