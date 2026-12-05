module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Weinberg, Narayanan Rengaswamy,
   "Stabilizers for Compiling Logical Circuits under Hardware Constraints", arXiv:2604.25042
   (v1), https://arxiv.org/abs/2604.25042. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.SmallestSingularValue
public import Papers.arxiv_2604_25042.CodesAndSubalgebras
public import Papers.arxiv_2604_25042.LieFoundations
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Least-Squares Stabilizer Compilation, Algorithm 1, and Correctibly Accessible Hamiltonians

This module formalizes in Lean with standard Lean axioms Algorithm 1 (Section 1), Remark 3.10
(Section 3.1), and Sections 3.2--3.4 of Jack Weinberg and Narayanan Rengaswamy, *Stabilizers for
Compiling Logical Circuits under Hardware Constraints* (`arXiv:2604.25042v1`).

We equip `LieAlgebra.Unitary.su N` with its canonical diamond-free Hilbert--Schmidt inner product
and norm as scoped instances inside `Papers.arxiv_2604_25042`, prove `dim_ℝ su(N) = |N|^2 - 1`,
construct the orthogonal projection `proj_ℋ` onto a hardware-accessible Lie subalgebra
`ℋ ≤ su(2^n)`, define the incompatibility map `M(v) = proj_ℋ(C v C†) - C v C†` and stabilizer
inclusion `A(u) = K(0 ⊕ u)K†`, solve the least-squares device-compatibility problem via the
Moore--Penrose pseudoinverse `-(M ∘ A)⁺ M(K(H_logical ⊕ 0)K†)`, formalize Algorithm 1 on indexed
generator families `g_i ∈ su(2^n)` spanning `ℋ = ⟨g_i⟩`, and establish the characterization of
correctibly accessible Hamiltonians `ℋ + su(C⊥)` and logical Hamiltonians `su(C) ∩ (ℋ + su(C⊥))`.

## Main declarations

* `Papers.arxiv_2604_25042.suInnerCore`, `Papers.arxiv_2604_25042.instNormedAddCommGroupSu`,
  `Papers.arxiv_2604_25042.instInnerProductSpaceSu`,
  `Papers.arxiv_2604_25042.norm_su_sq_eq_sum_normSq`, `Papers.arxiv_2604_25042.norm_su_mul_le`,
  `Papers.arxiv_2604_25042.finrank_su`, `Papers.arxiv_2604_25042.finrank_su_two_pow`:
  diamond-free Hilbert--Schmidt inner product on `LieAlgebra.Unitary.su N`, Frobenius norm
  properties, and real dimension `|N|^2 - 1`.
* `Papers.arxiv_2604_25042.accessibleSubmodule`, `Papers.arxiv_2604_25042.projAccessible`,
  `Papers.arxiv_2604_25042.unitaryConjSu`, `Papers.arxiv_2604_25042.incompatibilityMap`,
  `Papers.arxiv_2604_25042.stabilizerInclusion`, `Papers.arxiv_2604_25042.naiveEncodedSu`,
  `Papers.arxiv_2604_25042.IsNaivelyAccessible`: accessible submodule projection, unitary
  conjugation isometry, incompatibility map `M`, isometric stabilizer inclusion `A`, naive logical
  encoding in `su(2^n)`, and naive accessibility predicate.
* `Papers.arxiv_2604_25042.compilationLoss`, `Papers.arxiv_2604_25042.compilation_residual_eq`,
  `Papers.arxiv_2604_25042.projectionMinimizer`, `Papers.arxiv_2604_25042.compiledHamiltonian`,
  `Papers.arxiv_2604_25042.projectionMinimizer_isLeastSquaresSol`,
  `Papers.arxiv_2604_25042.projectionMinimizer_minNorm`,
  `Papers.arxiv_2604_25042.existsUnique_minNorm_compilationLoss`,
  `Papers.arxiv_2604_25042.projectionMinimizer_unique_of_injective`,
  `Papers.arxiv_2604_25042.compiledHamiltonian_codespace_action`,
  `Papers.arxiv_2604_25042.compileFromGenerators`: least-squares objective, Moore--Penrose optimal
  stabilizer, generator-based compilation output, global optimality, and codespace action.
* `Papers.arxiv_2604_25042.IsCorrectiblyAccessible`,
  `Papers.arxiv_2604_25042.correctibility_criterion`,
  `Papers.arxiv_2604_25042.compilationLoss_projectionMinimizer_eq_zero_iff`,
  `Papers.arxiv_2604_25042.strict_enlargement_of_not_le`,
  `Papers.arxiv_2604_25042.compiledHamiltonian_exp_eq_mul`,
  `Papers.arxiv_2604_25042.correctible_logical_subspace`: correctibly accessible Hamiltonians,
  strict enlargement criterion, commuting exponential factorization, and logical intersection.

## Source correspondence

`main.tex` (`arXiv:2604.25042v1`):

* Section 1, Algorithm 1 (`alg:summary`, lines 142--160): `accessibleSpan`, `accessibleSpan_le_su`,
  `compileFromGenerators`, `compileFromGenerators_isLeastSquaresSol`,
  `compileFromGenerators_codespace_action`.
* Section 3.1, Remark 3.10 (lines 371--382): `IsNaivelyAccessible`,
  `compilationLoss_zero_of_isNaivelyAccessible`,
  `projectionMinimizer_eq_zero_of_isNaivelyAccessible`.
* Section 3.2, Equation (19) (`stabilizer-minimization-problem`, lines 488--495): `compilationLoss`.
* Section 3.3, Definition 3.17 (`def:M`), Lemma 3.18, Definition 3.19 (`def:inclusion`), Theorem
  3.20 (`thm:projection-minimizer`), Remark 3.21 (lines 499--568): `incompatibilityMap`,
  `incompatibilityMap_isLinearMap`, `stabilizerInclusion`, `compilation_residual_eq`,
  `projectionMinimizer`, `compiledHamiltonian`, `projectionMinimizer_isLeastSquaresSol`,
  `projectionMinimizer_minNorm`, `existsUnique_minNorm_compilationLoss`,
  `projectionMinimizer_unique_of_injective`, `compiledHamiltonian_codespace_action`.
* Section 3.4, Lemma 3.22 (`correctibility-criterion`), Remark 3.23, Lemma 3.24 (lines 570--603):
  `IsCorrectiblyAccessible`, `correctibility_criterion`,
  `compilationLoss_projectionMinimizer_eq_zero_iff`, `strict_enlargement_of_not_le`,
  `compiledHamiltonian_exp_eq_mul`, `correctible_logical_subspace`.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2604_25042

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Section 1: Diamond-Free Hilbert--Schmidt Inner Product and Dimension of `su(N)` -/

/-- The real Hilbert--Schmidt inner product core `(X, Y) ↦ Re(tr(Xᴴ Y))` on
`LieAlgebra.Unitary.su N`. -/
@[instance_reducible]
def suInnerCore (N : Type*) [Fintype N] [DecidableEq N] :
    InnerProductSpace.Core ℝ (LieAlgebra.Unitary.su N) where
  inner X Y := (Matrix.trace (X.1ᴴ * Y.1)).re
  conj_inner_symm X Y := hsInnerReal_comm Y.1 X.1
  re_inner_nonneg X := hsInnerReal_self_nonneg X.1
  add_left X Y Z := by
    change hsInnerReal (X.1 + Y.1) Z.1 = hsInnerReal X.1 Z.1 + hsInnerReal Y.1 Z.1
    open scoped Matrix.Norms.Frobenius in
    rw [hsInnerReal_eq_real_frobenius_inner, hsInnerReal_eq_real_frobenius_inner,
      hsInnerReal_eq_real_frobenius_inner, inner_add_left]
  smul_left X Y r := by
    change (Matrix.trace ((r • X.1)ᴴ * Y.1)).re = r * (Matrix.trace (X.1ᴴ * Y.1)).re
    rw [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.trace_smul,
      Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  definite X hX := Subtype.ext ((hsInnerReal_self_eq_zero_iff X.1).mp hX)

/-- Scoped normed additive commutative group structure on `LieAlgebra.Unitary.su N` induced by the
Hilbert--Schmidt / Frobenius inner product, retaining `+`, `-`, `0`, uniformity, topology, and
bornology definitionally. -/
scoped instance instNormedAddCommGroupSu (N : Type*) [Fintype N] [DecidableEq N] :
    NormedAddCommGroup (LieAlgebra.Unitary.su N) :=
  let _ : NormedAddCommGroup (Matrix N N ℂ) := Matrix.frobeniusNormedAddCommGroup
  let base : NormedAddCommGroup (LieAlgebra.Unitary.su N) :=
    AddSubgroup.normedAddCommGroup (s := (LieAlgebra.Unitary.su N).toSubmodule.toAddSubgroup)
  { base with toMetricSpace := base.toMetricSpace.replaceUniformity rfl }

/-- Scoped real inner product space structure on `LieAlgebra.Unitary.su N` induced by the
Hilbert--Schmidt inner product, retaining real scalar multiplication definitionally. -/
scoped instance instInnerProductSpaceSu (N : Type*) [Fintype N] [DecidableEq N] :
    InnerProductSpace ℝ (LieAlgebra.Unitary.su N) :=
  let _ : NormedAddCommGroup (Matrix N N ℂ) := Matrix.frobeniusNormedAddCommGroup
  let _ : NormedSpace ℝ (Matrix N N ℂ) := Matrix.frobeniusNormedSpace
  let _ : InnerProductSpace ℝ (Matrix N N ℂ) := Matrix.frobeniusInnerProductSpace
  { __ := (inferInstance : Module ℝ (LieAlgebra.Unitary.su N))
    norm_smul_le r X := norm_smul_le r (X : Matrix N N ℂ)
    inner X Y := (Matrix.trace (X.1ᴴ * Y.1)).re
    norm_sq_eq_re_inner X := by
      rw [RCLike.re_to_real]
      change ‖X.1‖ ^ 2 = hsInnerReal X.1 X.1
      rw [hsInnerReal_eq_real_frobenius_inner, real_inner_self_eq_norm_sq]
    conj_inner_symm X Y := hsInnerReal_comm Y.1 X.1
    add_left X Y Z := by
      change hsInnerReal (X.1 + Y.1) Z.1 = hsInnerReal X.1 Z.1 + hsInnerReal Y.1 Z.1
      rw [hsInnerReal_eq_real_frobenius_inner, hsInnerReal_eq_real_frobenius_inner,
        hsInnerReal_eq_real_frobenius_inner]
      exact inner_add_left (𝕜 := ℝ) X.1 Y.1 Z.1
    smul_left X Y r := by
      change (Matrix.trace ((r • X.1)ᴴ * Y.1)).re = r * (Matrix.trace (X.1ᴴ * Y.1)).re
      rw [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.trace_smul,
        Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero] }

/-- Pointwise evaluation of the Hilbert--Schmidt inner product on `LieAlgebra.Unitary.su N`. -/
@[simp, grind =]
theorem su_inner_apply {N : Type*} [Fintype N] [DecidableEq N]
    (X Y : LieAlgebra.Unitary.su N) :
    ⟪X, Y⟫_ℝ = (Matrix.trace (X.1ᴴ * Y.1)).re := by
  rfl

/-- Agreement of the inner product on `LieAlgebra.Unitary.su N` with `hsInnerReal`. -/
theorem su_inner_eq_hsInnerReal {N : Type*} [Fintype N] [DecidableEq N]
    (X Y : LieAlgebra.Unitary.su N) :
    ⟪X, Y⟫_ℝ = hsInnerReal X.1 Y.1 := by
  rw [su_inner_apply, hsInnerReal_def]

open scoped Matrix.Norms.Frobenius in
/-- The Hilbert--Schmidt norm on `LieAlgebra.Unitary.su N` coincides with the Frobenius matrix
norm of the underlying matrix. -/
theorem su_norm_eq_frobenius {N : Type*} [Fintype N] [DecidableEq N]
    (X : LieAlgebra.Unitary.su N) :
    ‖X‖ = ‖X.1‖ := by
  refine (sq_eq_sq₀ (norm_nonneg X) (norm_nonneg X.1)).mp ?_
  rw [← real_inner_self_eq_norm_sq, su_inner_eq_hsInnerReal,
    hsInnerReal_eq_real_frobenius_inner, real_inner_self_eq_norm_sq]

/-- The squared Hilbert--Schmidt norm on `LieAlgebra.Unitary.su N` equals the sum of squared
complex norms of all matrix entries. -/
theorem norm_su_sq_eq_sum_normSq {N : Type*} [Fintype N] [DecidableEq N]
    (X : LieAlgebra.Unitary.su N) :
    ‖X‖ ^ 2 = ∑ i, ∑ j, Complex.normSq (X.1 i j) := by
  open scoped Matrix.Norms.Frobenius in
  rw [su_norm_eq_frobenius X, Matrix.frobenius_norm_sq_eq_sum_normSq X.1]

open scoped Matrix.Norms.Frobenius in
/-- Sub-multiplicativity of the Frobenius norm on products of elements of
`LieAlgebra.Unitary.su N`. -/
theorem norm_su_mul_le {N : Type*} [Fintype N] [DecidableEq N]
    (X Y : LieAlgebra.Unitary.su N) :
    ‖X.1 * Y.1‖ ≤ ‖X‖ * ‖Y‖ := by
  rw [su_norm_eq_frobenius X, su_norm_eq_frobenius Y]
  exact Matrix.frobenius_norm_mul X.1 Y.1

private def hermitianSymmLm (N : Type*) :
    Matrix N N ℂ →ₗ[ℝ] Matrix N N ℂ where
  toFun Z := Z + Zᴴ
  map_add' A B := by rw [Matrix.conjTranspose_add]; abel
  map_smul' r A := by
    simp only [RingHom.id_apply]
    ext i j
    simp [Matrix.conjTranspose_apply, Complex.real_smul]

private def mulILinearEquiv (N : Type*) :
    Matrix N N ℂ ≃ₗ[ℝ] Matrix N N ℂ where
  toFun Z := Complex.I • Z
  invFun Z := (-Complex.I) • Z
  left_inv Z := by simp [smul_smul]
  right_inv Z := by simp [smul_smul]
  map_add' A B := smul_add _ _ _
  map_smul' r A := smul_comm Complex.I r A

private theorem ker_hermitianSymmLm (N : Type*) [Fintype N] [DecidableEq N] :
    LinearMap.ker (hermitianSymmLm N) = (LieAlgebra.Unitary.u N).toSubmodule := by
  ext Z
  rw [LinearMap.mem_ker, LieSubalgebra.mem_toSubmodule, LieAlgebra.Unitary.mem_u]
  change Z + Zᴴ = 0 ↔ Zᴴ = -Z
  exact ⟨fun h ↦ eq_neg_of_add_eq_zero_right h, fun h ↦ by rw [h, add_neg_cancel]⟩

private theorem range_hermitianSymmLm (N : Type*) [Fintype N] [DecidableEq N] :
    LinearMap.range (hermitianSymmLm N) =
      (LieAlgebra.Unitary.u N).toSubmodule.map (mulILinearEquiv N).toLinearMap := by
  ext H
  rw [LinearMap.mem_range, Submodule.mem_map]
  constructor
  · rintro ⟨Z, rfl⟩
    refine ⟨(-Complex.I) • (Z + Zᴴ), ?_, ?_⟩
    · rw [LieSubalgebra.mem_toSubmodule, LieAlgebra.Unitary.mem_u, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, star_neg,
        Complex.star_def, Complex.conj_I, neg_neg, neg_smul, add_comm]
      exact (neg_neg _).symm
    · ext i j
      simp only [mulILinearEquiv, hermitianSymmLm, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.smul_apply, Matrix.add_apply, Matrix.conjTranspose_apply, smul_eq_mul]
      calc
        Complex.I * (-Complex.I * (Z i j + star (Z j i)))
            = -(Complex.I * Complex.I) * (Z i j + star (Z j i)) := by ring
        _ = Z i j + star (Z j i) := by rw [Complex.I_mul_I]; ring
  · rintro ⟨X, hX, rfl⟩
    refine ⟨(1 / 2 : ℝ) • (Complex.I • X), ?_⟩
    change (1 / 2 : ℝ) • (Complex.I • X) + ((1 / 2 : ℝ) • (Complex.I • X))ᴴ = Complex.I • X
    have hconj : ((1 / 2 : ℝ) • (Complex.I • X))ᴴ = (1 / 2 : ℝ) • (Complex.I • X) := by
      ext i j
      have hij : star (X j i) = -X i j := LieAlgebra.Unitary.mem_u_iff_entry.mp hX i j
      simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Complex.real_smul,
        smul_eq_mul, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I, hij]
      ring
    rw [hconj, ← add_smul]
    norm_num

private theorem finrank_u (N : Type*) [Fintype N] [DecidableEq N] :
    Module.finrank ℝ (LieAlgebra.Unitary.u N) = Fintype.card N * Fintype.card N := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (hermitianSymmLm N)
  rw [range_hermitianSymmLm, ker_hermitianSymmLm, (mulILinearEquiv N).finrank_map_eq] at h1
  change Module.finrank ℝ (LieAlgebra.Unitary.u N) +
    Module.finrank ℝ (LieAlgebra.Unitary.u N) = Module.finrank ℝ (Matrix N N ℂ) at h1
  rw [finrank_real_of_complex (Matrix N N ℂ), Module.finrank_matrix,
    Module.finrank_self, mul_one] at h1
  omega

private def traceImULm (N : Type*) [Fintype N] [DecidableEq N] :
    LieAlgebra.Unitary.u N →ₗ[ℝ] ℝ where
  toFun X := (Matrix.trace X.1).im
  map_add' X Y := by simp [Matrix.trace_add]
  map_smul' r X := by
    simp only [RingHom.id_apply, SetLike.val_smul, smul_eq_mul]
    have hsmul : r • X.1 = (r : ℂ) • X.1 := by
      ext i j
      simp [Complex.real_smul]
    rw [hsmul, Matrix.trace_smul, smul_eq_mul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]

private def kerTraceImEquivSu (N : Type*) [Fintype N] [DecidableEq N] :
    LinearMap.ker (traceImULm N) ≃ₗ[ℝ] LieAlgebra.Unitary.su N :=
  LinearEquiv.ofBijective
    { toFun := fun X ↦ ⟨X.1.1, by
        rw [LieAlgebra.Unitary.mem_su]
        refine ⟨LieAlgebra.Unitary.conjTranspose_eq_neg_of_mem_u X.1.2, ?_⟩
        have him : (Matrix.trace X.1.1).im = 0 := X.2
        rw [LieAlgebra.Unitary.trace_eq_im_mul_I_of_mem_u X.1.2, him, Complex.ofReal_zero,
          zero_mul]⟩
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl }
    ⟨fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h)),
     fun Y ↦ ⟨⟨⟨Y.1, LieAlgebra.Unitary.su_le_u N Y.2⟩, by
       change (Matrix.trace Y.1).im = 0
       rw [(LieAlgebra.Unitary.mem_su.mp Y.2).2, Complex.zero_im]⟩, Subtype.ext rfl⟩⟩

/-- Real vector-space dimension of `su(N)`: `dim_ℝ su(N) = |N|^2 - 1`. -/
theorem finrank_su (N : Type*) [Fintype N] [DecidableEq N] :
    Module.finrank ℝ (LieAlgebra.Unitary.su N) = Fintype.card N * Fintype.card N - 1 := by
  by_cases hN : Nonempty N
  · have hpos : 0 < Fintype.card N := Fintype.card_pos
    have hcard_ne : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    have hrange : LinearMap.range (traceImULm N) = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro r
      let X₀ : LieAlgebra.Unitary.u N :=
        ⟨Complex.I • (1 : Matrix N N ℂ), LieAlgebra.Unitary.I_smul_one_mem_u⟩
      refine ⟨(r / (Fintype.card N : ℝ)) • X₀, ?_⟩
      rw [map_smul, smul_eq_mul]
      have htr : traceImULm N X₀ = Fintype.card N := by
        change (Matrix.trace (Complex.I • (1 : Matrix N N ℂ))).im = Fintype.card N
        rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, Complex.mul_im,
          Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_add, Complex.natCast_re]
      rw [htr, div_mul_cancel₀ _ hcard_ne]
    have hdim := LinearMap.finrank_range_add_finrank_ker (traceImULm N)
    rw [hrange, finrank_top, Module.finrank_self, (kerTraceImEquivSu N).finrank_eq,
      finrank_u N] at hdim
    omega
  · have hempty : IsEmpty N := not_nonempty_iff.mp hN
    have _ : Subsingleton (LieAlgebra.Unitary.su N) :=
      ⟨fun X Y ↦ Subtype.ext (Matrix.ext fun i ↦ hempty.elim i)⟩
    rw [Module.finrank_zero_of_subsingleton, Fintype.card_eq_zero]

/-- Real vector-space dimension of `su(Fin (2 ^ n))`: `2 ^ (2 * n) - 1`. -/
theorem finrank_su_two_pow (n : ℕ) :
    Module.finrank ℝ (LieAlgebra.Unitary.su (Fin (2 ^ n))) = 2 ^ (2 * n) - 1 := by
  rw [finrank_su, Fintype.card_fin, ← pow_add, two_mul]

/-! ### Section 2: Accessible Subalgebra, Orthogonal Projection, and Maps `M` and `A` -/

/-- Unitary conjugation `X ↦ U * X * Uᴴ` as a real linear isometric equivalence on `su(N)`. -/
def unitaryConjSu {N : Type*} [Fintype N] [DecidableEq N]
    {U : Matrix N N ℂ} (hU : U ∈ Matrix.unitaryGroup N ℂ) :
    LieAlgebra.Unitary.su N ≃ₗᵢ[ℝ] LieAlgebra.Unitary.su N where
  toFun X := ⟨U * X.1 * Uᴴ, by
    rw [LieAlgebra.Unitary.mem_su]
    have hX := LieAlgebra.Unitary.mem_su.mp X.2
    have htr : Matrix.trace (U * X.1 * Uᴴ) = Matrix.trace X.1 := by
      rw [Matrix.trace_mul_comm (U * X.1) Uᴴ, ← Matrix.mul_assoc,
        (by simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU :
          Uᴴ * U = 1), Matrix.one_mul]
    rw [htr, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc, hX.1, Matrix.mul_neg,
      Matrix.neg_mul]
    exact ⟨rfl, hX.2⟩⟩
  invFun Y := ⟨Uᴴ * Y.1 * U, by
    rw [LieAlgebra.Unitary.mem_su]
    have hY := LieAlgebra.Unitary.mem_su.mp Y.2
    have htr : Matrix.trace (Uᴴ * Y.1 * U) = Matrix.trace Y.1 := by
      rw [Matrix.trace_mul_comm (Uᴴ * Y.1) U, ← Matrix.mul_assoc,
        (by simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU :
          U * Uᴴ = 1), Matrix.one_mul]
    rw [htr, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc, hY.1, Matrix.mul_neg,
      Matrix.neg_mul]
    exact ⟨rfl, hY.2⟩⟩
  left_inv X := Subtype.ext (by
    have h1 : Uᴴ * U = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
    calc
      Uᴴ * (U * X.1 * Uᴴ) * U = (Uᴴ * U) * X.1 * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = X.1 := by rw [h1, Matrix.one_mul, Matrix.mul_one])
  right_inv Y := Subtype.ext (by
    have h1 : U * Uᴴ = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
    calc
      U * (Uᴴ * Y.1 * U) * Uᴴ = (U * Uᴴ) * Y.1 * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
      _ = Y.1 := by rw [h1, Matrix.one_mul, Matrix.mul_one])
  map_add' X Y := Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
  map_smul' r X := Subtype.ext (by
    change U * (r • X.1) * Uᴴ = r • (U * X.1 * Uᴴ)
    rw [Matrix.mul_smul, Matrix.smul_mul])
  norm_map' X := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      su_inner_eq_hsInnerReal, su_inner_eq_hsInnerReal]
    exact hsInnerReal_conj_unitary_square hU X.1 X.1

/-- Underlying matrix of `unitaryConjSu hU X`. -/
@[simp, grind =]
theorem unitaryConjSu_apply {N : Type*} [Fintype N] [DecidableEq N]
    {U : Matrix N N ℂ} (hU : U ∈ Matrix.unitaryGroup N ℂ)
    (X : LieAlgebra.Unitary.su N) :
    (unitaryConjSu hU X).1 = U * X.1 * Uᴴ := by
  rfl

/-- Underlying matrix of `(unitaryConjSu hU).symm Y`. -/
@[simp, grind =]
theorem unitaryConjSu_symm_apply {N : Type*} [Fintype N] [DecidableEq N]
    {U : Matrix N N ℂ} (hU : U ∈ Matrix.unitaryGroup N ℂ)
    (Y : LieAlgebra.Unitary.su N) :
    ((unitaryConjSu hU).symm Y).1 = Uᴴ * Y.1 * U := by
  rfl

/-- Composition of unitary conjugations on `LieAlgebra.Unitary.su N`. -/
theorem unitaryConjSu_mul {N : Type*} [Fintype N] [DecidableEq N]
    {U V : Matrix N N ℂ} (hU : U ∈ Matrix.unitaryGroup N ℂ)
    (hV : V ∈ Matrix.unitaryGroup N ℂ) (X : LieAlgebra.Unitary.su N) :
    unitaryConjSu (Submonoid.mul_mem _ hU hV) X = unitaryConjSu hU (unitaryConjSu hV X) := by
  ext1
  change (U * V) * X.1 * (U * V)ᴴ = U * (V * X.1 * Vᴴ) * Uᴴ
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

private def directSumRightSuIsometry {n k : ℕ} (hk : k ≤ n) :
    LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k)) →ₗᵢ[ℝ]
      LieAlgebra.Unitary.su (Fin (2 ^ n)) where
  toFun v := ⟨directSumMatrix hk 0 v.1, directSumMatrix_right_mem_su hk v.2⟩
  map_add' u v := Subtype.ext (by simp)
  map_smul' r v := Subtype.ext (by simp)
  norm_map' v := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_su_sq_eq_sum_normSq, norm_su_sq_eq_sum_normSq]
    change (∑ p, ∑ q, Complex.normSq (directSumMatrix hk 0 v.1 p q)) = _
    rw [← Equiv.sum_comp (directSumEquiv n k hk)]
    simp_rw [← Equiv.sum_comp (directSumEquiv n k hk), Fintype.sum_sum_type]
    simp

/-- Accessible Lie subalgebra `ℋ ≤ su(2 ^ n)` viewed as a real submodule of `su(2 ^ n)`. -/
def accessibleSubmodule {n : ℕ}
    (ℋ : LieSubalgebra ℝ (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))
    (hℋ : ℋ ≤ LieAlgebra.Unitary.su (Fin (2 ^ n))) :
    Submodule ℝ (LieAlgebra.Unitary.su (Fin (2 ^ n))) :=
  (LieSubalgebra.inclusion hℋ).toLinearMap.range

/-- Hilbert--Schmidt orthogonal projection `proj_ℋ : su(2 ^ n) →L[ℝ] su(2 ^ n)` onto `ℋ`. -/
def projAccessible {n : ℕ}
    (ℋ : LieSubalgebra ℝ (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))
    (hℋ : ℋ ≤ LieAlgebra.Unitary.su (Fin (2 ^ n))) :
    LieAlgebra.Unitary.su (Fin (2 ^ n)) →L[ℝ] LieAlgebra.Unitary.su (Fin (2 ^ n)) :=
  (accessibleSubmodule ℋ hℋ).subtypeL.comp
    (accessibleSubmodule ℋ hℋ).orthogonalProjectionOnto

/-- Incompatibility operator `M : su(2 ^ n) →L[ℝ] su(2 ^ n)` given by
`M(v) = proj_ℋ(C v Cᴴ) - C v Cᴴ`. -/
def incompatibilityMap {n : ℕ}
    {C : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hC : C ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (ℋ : LieSubalgebra ℝ (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))
    (hℋ : ℋ ≤ LieAlgebra.Unitary.su (Fin (2 ^ n))) :
    LieAlgebra.Unitary.su (Fin (2 ^ n)) →L[ℝ] LieAlgebra.Unitary.su (Fin (2 ^ n)) :=
  (projAccessible ℋ hℋ - ContinuousLinearMap.id ℝ (LieAlgebra.Unitary.su (Fin (2 ^ n)))).comp
    (unitaryConjSu hC).toContinuousLinearEquiv.toContinuousLinearMap

/-- Linear isometric stabilizer inclusion `A : su(2 ^ n - 2 ^ k) →ₗᵢ[ℝ] su(2 ^ n)` sending
`v ↦ K (0 ⊕ v) Kᴴ`. -/
def stabilizerInclusionLinearIsometry {n k : ℕ} (hk : k ≤ n)
    {K : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hK : K ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k)) →ₗᵢ[ℝ]
      LieAlgebra.Unitary.su (Fin (2 ^ n)) :=
  (unitaryConjSu hK).toLinearIsometry.comp (directSumRightSuIsometry hk)

/-- Continuous linear stabilizer inclusion `A : su(2 ^ n - 2 ^ k) →L[ℝ] su(2 ^ n)` sending
`v ↦ K (0 ⊕ v) Kᴴ`. -/
def stabilizerInclusion {n k : ℕ} (hk : k ≤ n)
    {K : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hK : K ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k)) →L[ℝ]
      LieAlgebra.Unitary.su (Fin (2 ^ n)) :=
  (stabilizerInclusionLinearIsometry hk hK).toContinuousLinearMap

/-- The stabilizer subalgebra `su(C⊥)` viewed as a real submodule of `su(2 ^ n)`. -/
def stabilizerSubmodule {n k : ℕ} (hk : k ≤ n)
    (C K : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hC : C ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hK : K ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    Submodule ℝ (LieAlgebra.Unitary.su (Fin (2 ^ n))) :=
  LinearMap.range
    ((unitaryConjSu hC).toLinearMap ∘ₗ (stabilizerInclusion hk hK).toLinearMap)

/-- Unencoded logical Hamiltonian `K (H_logical ⊕ 0) Kᴴ` in `su(2 ^ n)` prior to conjugation by
`C`. -/
def naiveEncodedSu {n k : ℕ} (hk : k ≤ n)
    {K : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hK : K ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (H_logical : LieAlgebra.Unitary.su (Fin (2 ^ k))) :
    LieAlgebra.Unitary.su (Fin (2 ^ n)) :=
  unitaryConjSu hK ⟨directSumMatrix hk H_logical.1 0, directSumMatrix_left_mem_su hk H_logical.2⟩

/-- A logical Hamiltonian `H_logical ∈ su(2 ^ k)` is *naively accessible* if its naive physical
encoding `C K (H_logical ⊕ 0) Kᴴ Cᴴ` already lies in `ℋ`. -/
def IsNaivelyAccessible {n k : ℕ} (hk : k ≤ n)
    (C K : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (ℋ : LieSubalgebra ℝ (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))
    (H_logical : LieAlgebra.Unitary.su (Fin (2 ^ k))) : Prop :=
  naivePhysicalHamiltonian hk C K H_logical.1 ∈ ℋ

/-- Squared Hilbert--Schmidt projection distance objective measuring device incompatibility of
`H_naive + C A(H_stab) Cᴴ` with respect to `ℋ`. -/
def compilationLoss {n k : ℕ} (hk : k ≤ n)
    {C K : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hC : C ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hK : K ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (ℋ : LieSubalgebra ℝ (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))
    (hℋ : ℋ ≤ LieAlgebra.Unitary.su (Fin (2 ^ n)))
    (H_logical : LieAlgebra.Unitary.su (Fin (2 ^ k)))
    (H_stab : LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k))) : ℝ :=
  ‖projAccessible ℋ hℋ
      (unitaryConjSu hC (naiveEncodedSu hk hK H_logical) +
        unitaryConjSu hC (stabilizerInclusion hk hK H_stab)) -
    (unitaryConjSu hC (naiveEncodedSu hk hK H_logical) +
      unitaryConjSu hC (stabilizerInclusion hk hK H_stab))‖ ^ 2

/-- Optimal stabilizer generator `-(M ∘ A)⁺ M(K (H_logical ⊕ 0) Kᴴ)` via the Moore--Penrose
pseudoinverse. -/
def projectionMinimizer {n k : ℕ} (hk : k ≤ n)
    {C K : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hC : C ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hK : K ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (ℋ : LieSubalgebra ℝ (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))
    (hℋ : ℋ ≤ LieAlgebra.Unitary.su (Fin (2 ^ n)))
    (H_logical : LieAlgebra.Unitary.su (Fin (2 ^ k))) :
    LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k)) :=
  -((incompatibilityMap hC ℋ hℋ).comp
    (stabilizerInclusion hk hK)).toLinearMap.moorePenroseInverse
    (incompatibilityMap hC ℋ hℋ (naiveEncodedSu hk hK H_logical))

/-- Compiled physical Hamiltonian `H_corrected = H_naive + C A(H_stab^*) Cᴴ`. -/
def compiledHamiltonian {n k : ℕ} (hk : k ≤ n)
    {C K : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hC : C ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hK : K ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (ℋ : LieSubalgebra ℝ (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))
    (hℋ : ℋ ≤ LieAlgebra.Unitary.su (Fin (2 ^ n)))
    (H_logical : LieAlgebra.Unitary.su (Fin (2 ^ k))) :
    LieAlgebra.Unitary.su (Fin (2 ^ n)) :=
  unitaryConjSu hC (naiveEncodedSu hk hK H_logical) +
    unitaryConjSu hC (stabilizerInclusion hk hK (projectionMinimizer hk hC hK ℋ hℋ H_logical))

/-- A Hamiltonian `H` is *correctibly accessible* if `H + H_stab ∈ ℋ` for some
`H_stab ∈ stabSub`. -/
def IsCorrectiblyAccessible {n : ℕ}
    (ℋ stabSub : LieSubalgebra ℝ (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))
    (H : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : Prop :=
  ∃ H_stab ∈ stabSub, H + H_stab ∈ ℋ

section SubalgebrasAndMaps

variable {n k : ℕ} (hk : k ≤ n)
  {C K : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
  (hC : C ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
  (hK : K ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
  (ℋ : LieSubalgebra ℝ (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))
  (hℋ : ℋ ≤ LieAlgebra.Unitary.su (Fin (2 ^ n)))

/-- Membership in `accessibleSubmodule ℋ hℋ` is equivalent to membership in `ℋ`. -/
@[simp, grind =]
theorem mem_accessibleSubmodule_iff (X : LieAlgebra.Unitary.su (Fin (2 ^ n))) :
    X ∈ accessibleSubmodule ℋ hℋ ↔ X.1 ∈ ℋ := by
  rw [accessibleSubmodule, LinearMap.mem_range]
  refine ⟨?_, fun hX ↦ ⟨⟨X.1, hX⟩, Subtype.ext rfl⟩⟩
  rintro ⟨Y, rfl⟩
  exact Y.2

/-- `accessibleSubmodule ℋ hℋ` has the same real dimension as `ℋ`. -/
theorem finrank_accessibleSubmodule :
    Module.finrank ℝ (accessibleSubmodule ℋ hℋ) = Module.finrank ℝ ℋ := by
  have hinj : Function.Injective (LieSubalgebra.inclusion hℋ).toLinearMap :=
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  exact (LinearEquiv.ofInjective _ hinj).symm.finrank_eq

/-- Definitional identification of `projAccessible` with `Submodule.starProjection`. -/
theorem projAccessible_def :
    projAccessible ℋ hℋ = (accessibleSubmodule ℋ hℋ).starProjection := by
  rfl

/-- The output of `projAccessible` lies in the accessible Lie subalgebra `ℋ`. -/
@[simp]
theorem projAccessible_apply_mem (X : LieAlgebra.Unitary.su (Fin (2 ^ n))) :
    (projAccessible ℋ hℋ X).1 ∈ ℋ :=
  (mem_accessibleSubmodule_iff ℋ hℋ _).mp
    ((accessibleSubmodule ℋ hℋ).starProjection_apply_mem X)

/-- `projAccessible ℋ hℋ X = X` if and only if `X.1 ∈ ℋ`. -/
theorem projAccessible_eq_self_iff (X : LieAlgebra.Unitary.su (Fin (2 ^ n))) :
    projAccessible ℋ hℋ X = X ↔ X.1 ∈ ℋ := by
  rw [projAccessible_def, Submodule.starProjection_eq_self_iff, mem_accessibleSubmodule_iff]

/-- Orthogonal projection `projAccessible ℋ hℋ` is a norm contraction on `su(2 ^ n)`. -/
theorem norm_projAccessible_le (X : LieAlgebra.Unitary.su (Fin (2 ^ n))) :
    ‖projAccessible ℋ hℋ X‖ ≤ ‖X‖ := by
  have horth : ⟪projAccessible ℋ hℋ X, X - projAccessible ℋ hℋ X⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (accessibleSubmodule ℋ hℋ).starProjection_inner_eq_zero X
      (projAccessible ℋ hℋ X) ((accessibleSubmodule ℋ hℋ).starProjection_apply_mem X)
  have hdecomp : X = projAccessible ℋ hℋ X + (X - projAccessible ℋ hℋ X) := by abel
  have hpyth : ‖X‖ ^ 2 = ‖projAccessible ℋ hℋ X‖ ^ 2 + ‖X - projAccessible ℋ hℋ X‖ ^ 2 := by
    conv_lhs => rw [hdecomp]
    rw [norm_add_sq_real, horth, mul_zero, add_zero]
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  linarith [sq_nonneg ‖X - projAccessible ℋ hℋ X‖]

/-- Definitional formula for `incompatibilityMap`. -/
theorem incompatibilityMap_def :
    incompatibilityMap hC ℋ hℋ =
      (projAccessible ℋ hℋ - ContinuousLinearMap.id ℝ (LieAlgebra.Unitary.su (Fin (2 ^ n)))).comp
        (unitaryConjSu hC).toContinuousLinearEquiv.toContinuousLinearMap := by
  rfl

/-- Pointwise evaluation of `incompatibilityMap`. -/
@[simp, grind =]
theorem incompatibilityMap_apply (v : LieAlgebra.Unitary.su (Fin (2 ^ n))) :
    incompatibilityMap hC ℋ hℋ v =
      projAccessible ℋ hℋ (unitaryConjSu hC v) - unitaryConjSu hC v := by
  rfl

/-- `incompatibilityMap` is `ℝ`-linear. -/
theorem incompatibilityMap_isLinearMap :
    IsLinearMap ℝ (incompatibilityMap hC ℋ hℋ) :=
  (incompatibilityMap hC ℋ hℋ).toLinearMap.isLinear

/-- Definitional formula for `stabilizerInclusion`. -/
theorem stabilizerInclusion_def :
    stabilizerInclusion hk hK =
      (stabilizerInclusionLinearIsometry hk hK).toContinuousLinearMap := by
  rfl

/-- Underlying matrix of `stabilizerInclusion hk hK v`. -/
@[simp, grind =]
theorem stabilizerInclusion_apply (v : LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k))) :
    (stabilizerInclusion hk hK v).1 = K * directSumMatrix hk 0 v.1 * Kᴴ := by
  rfl

/-- `stabilizerInclusion hk hK` preserves the Hilbert--Schmidt norm. -/
@[simp]
theorem norm_stabilizerInclusion (v : LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k))) :
    ‖stabilizerInclusion hk hK v‖ = ‖v‖ :=
  (stabilizerInclusionLinearIsometry hk hK).norm_map v

/-- `stabilizerInclusion hk hK` is injective. -/
theorem stabilizerInclusion_injective :
    Function.Injective (stabilizerInclusion hk hK) :=
  (stabilizerInclusionLinearIsometry hk hK).injective

/-- Conjugating `stabilizerInclusion hk hK v` by `C` produces `stabilizerEmbed hk C K v.1`. -/
theorem coe_unitaryConjSu_stabilizerInclusion
    (v : LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k))) :
    (unitaryConjSu hC (stabilizerInclusion hk hK v)).1 = stabilizerEmbed hk C K v.1 := by
  simp only [unitaryConjSu_apply, stabilizerInclusion_apply, stabilizerEmbed_def,
    Matrix.mul_assoc]

/-- Membership in `stabilizerSubmodule` is equivalent to membership in `stabilizerSubalgebra`. -/
@[simp, grind =]
theorem mem_stabilizerSubmodule_iff
    {C K : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    {hC : C ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ}
    {hK : K ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ}
    (X : LieAlgebra.Unitary.su (Fin (2 ^ n))) :
    X ∈ stabilizerSubmodule hk C K hC hK ↔ X.1 ∈ stabilizerSubalgebra hk C K hC hK := by
  rw [stabilizerSubmodule, LinearMap.mem_range, mem_stabilizerSubalgebra_iff]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v.1, v.2, (coe_unitaryConjSu_stabilizerInclusion hk hC hK v).symm⟩
  · rintro ⟨H_stab, hS, hEq⟩
    exact ⟨⟨H_stab, hS⟩, Subtype.ext ((coe_unitaryConjSu_stabilizerInclusion hk hC hK _).trans hEq)⟩

/-- Underlying matrix of `naiveEncodedSu hk hK H_logical`. -/
@[simp, grind =]
theorem naiveEncodedSu_val (H_logical : LieAlgebra.Unitary.su (Fin (2 ^ k))) :
    (naiveEncodedSu hk hK H_logical).1 = K * directSumMatrix hk H_logical.1 0 * Kᴴ := by
  rfl

/-- Conjugating `naiveEncodedSu hk hK H_logical` by `C` produces `naivePhysicalHamiltonian`. -/
theorem coe_unitaryConjSu_naiveEncodedSu (H_logical : LieAlgebra.Unitary.su (Fin (2 ^ k))) :
    (unitaryConjSu hC (naiveEncodedSu hk hK H_logical)).1 =
      naivePhysicalHamiltonian hk C K H_logical.1 := by
  simp only [unitaryConjSu_apply, naiveEncodedSu_val, naivePhysicalHamiltonian_def,
    Matrix.mul_assoc]

/-- Definitional unfolding of `IsNaivelyAccessible`. -/
theorem isNaivelyAccessible_def
    (C K : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (H_logical : LieAlgebra.Unitary.su (Fin (2 ^ k))) :
    IsNaivelyAccessible hk C K ℋ H_logical ↔
      naivePhysicalHamiltonian hk C K H_logical.1 ∈ ℋ := by
  rfl

/-- Characterization of `IsNaivelyAccessible`. -/
@[simp, grind =]
theorem isNaivelyAccessible_iff
    (C K : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (H_logical : LieAlgebra.Unitary.su (Fin (2 ^ k))) :
    IsNaivelyAccessible hk C K ℋ H_logical ↔
      naivePhysicalHamiltonian hk C K H_logical.1 ∈ ℋ := by
  rfl

/-! ### Section 3: Least-Squares Objective, Moore--Penrose Minimizer, and Algorithm 1 -/

/-- `compilationLoss` is always nonnegative. -/
theorem compilationLoss_nonneg
    (H_logical : LieAlgebra.Unitary.su (Fin (2 ^ k)))
    (H_stab : LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k))) :
    0 ≤ compilationLoss hk hC hK ℋ hℋ H_logical H_stab :=
  sq_nonneg _

/-- Affine decomposition of the projection residual:
`proj_ℋ(H_naive + C A(H_stab) Cᴴ) - (H_naive + C A(H_stab) Cᴴ) =
(M ∘ A)(H_stab) + M(K (H_logical ⊕ 0) Kᴴ)`. -/
theorem compilation_residual_eq
    (H_logical : LieAlgebra.Unitary.su (Fin (2 ^ k)))
    (H_stab : LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k))) :
    projAccessible ℋ hℋ
        (unitaryConjSu hC (naiveEncodedSu hk hK H_logical) +
          unitaryConjSu hC (stabilizerInclusion hk hK H_stab)) -
      (unitaryConjSu hC (naiveEncodedSu hk hK H_logical) +
        unitaryConjSu hC (stabilizerInclusion hk hK H_stab)) =
      ((incompatibilityMap hC ℋ hℋ).comp (stabilizerInclusion hk hK)) H_stab +
        incompatibilityMap hC ℋ hℋ (naiveEncodedSu hk hK H_logical) := by
  simp only [map_add, ContinuousLinearMap.comp_apply, incompatibilityMap_apply]
  abel

/-- Least-squares reformulation of `compilationLoss`:
`compilationLoss ... H_stab = ‖(M ∘ A)(H_stab) - (-M(K (H_logical ⊕ 0) Kᴴ))‖ ^ 2`. -/
theorem compilationLoss_eq_norm_sq
    (H_logical : LieAlgebra.Unitary.su (Fin (2 ^ k)))
    (H_stab : LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k))) :
    compilationLoss hk hC hK ℋ hℋ H_logical H_stab =
      ‖((incompatibilityMap hC ℋ hℋ).comp (stabilizerInclusion hk hK)) H_stab -
        (-incompatibilityMap hC ℋ hℋ (naiveEncodedSu hk hK H_logical))‖ ^ 2 := by
  rw [compilationLoss, compilation_residual_eq, sub_neg_eq_add]

/-- Underlying matrix of `compiledHamiltonian`. -/
theorem compiledHamiltonian_val
    (H_logical : LieAlgebra.Unitary.su (Fin (2 ^ k))) :
    (compiledHamiltonian hk hC hK ℋ hℋ H_logical).1 =
      naivePhysicalHamiltonian hk C K H_logical.1 +
        stabilizerEmbed hk C K (projectionMinimizer hk hC hK ℋ hℋ H_logical).1 := by
  rw [compiledHamiltonian]
  change (unitaryConjSu hC (naiveEncodedSu hk hK H_logical)).1 +
      (unitaryConjSu hC (stabilizerInclusion hk hK
        (projectionMinimizer hk hC hK ℋ hℋ H_logical))).1 = _
  rw [coe_unitaryConjSu_naiveEncodedSu, coe_unitaryConjSu_stabilizerInclusion]

private theorem projectionMinimizer_eq_moorePenrose_neg
    (H_logical : LieAlgebra.Unitary.su (Fin (2 ^ k))) :
    projectionMinimizer hk hC hK ℋ hℋ H_logical =
      ((incompatibilityMap hC ℋ hℋ).comp
        (stabilizerInclusion hk hK)).toLinearMap.moorePenroseInverse
        (-incompatibilityMap hC ℋ hℋ (naiveEncodedSu hk hK H_logical)) := by
  rw [projectionMinimizer, map_neg]

/-- Global optimality of `projectionMinimizer` over all `H_stab ∈ su(2 ^ n - 2 ^ k)`. -/
theorem projectionMinimizer_isLeastSquaresSol
    (H_logical : LieAlgebra.Unitary.su (Fin (2 ^ k)))
    (H_stab : LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k))) :
    compilationLoss hk hC hK ℋ hℋ H_logical (projectionMinimizer hk hC hK ℋ hℋ H_logical) ≤
      compilationLoss hk hC hK ℋ hℋ H_logical H_stab := by
  rw [compilationLoss_eq_norm_sq, compilationLoss_eq_norm_sq,
    projectionMinimizer_eq_moorePenrose_neg]
  exact ContinuousLinearMap.isLeastSquaresSol_iff_sq.mp
    (ContinuousLinearMap.isLeastSquaresSol_moorePenroseInverse _ _) H_stab

/-- Minimum-norm property of `projectionMinimizer` among all global minimizers. -/
theorem projectionMinimizer_minNorm
    (H_logical : LieAlgebra.Unitary.su (Fin (2 ^ k)))
    {H_stab : LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k))}
    (hmin : ∀ H' : LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k)),
      compilationLoss hk hC hK ℋ hℋ H_logical H_stab ≤
        compilationLoss hk hC hK ℋ hℋ H_logical H') :
    ‖projectionMinimizer hk hC hK ℋ hℋ H_logical‖ ≤ ‖H_stab‖ := by
  rw [projectionMinimizer_eq_moorePenrose_neg]
  refine ContinuousLinearMap.norm_moorePenroseInverse_le_of_isLeastSquaresSol ?_
  rw [ContinuousLinearMap.isLeastSquaresSol_iff_sq]
  intro H'
  simpa only [← compilationLoss_eq_norm_sq] using hmin H'

/-- Existence and uniqueness of the minimum-norm global minimizer of `compilationLoss`. -/
theorem existsUnique_minNorm_compilationLoss
    (H_logical : LieAlgebra.Unitary.su (Fin (2 ^ k))) :
    ∃! H_star : LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k)),
      (∀ H' : LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k)),
        compilationLoss hk hC hK ℋ hℋ H_logical H_star ≤
          compilationLoss hk hC hK ℋ hℋ H_logical H') ∧
      ∀ H_stab : LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k)),
        (∀ H' : LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k)),
          compilationLoss hk hC hK ℋ hℋ H_logical H_stab ≤
            compilationLoss hk hC hK ℋ hℋ H_logical H') →
        ‖H_star‖ ≤ ‖H_stab‖ := by
  refine ⟨projectionMinimizer hk hC hK ℋ hℋ H_logical,
    ⟨projectionMinimizer_isLeastSquaresSol hk hC hK ℋ hℋ H_logical,
      fun _ hmin ↦ projectionMinimizer_minNorm hk hC hK ℋ hℋ H_logical hmin⟩, ?_⟩
  rintro H_star ⟨hmin, hnorm⟩
  have hls : ContinuousLinearMap.IsLeastSquaresSol
      ((incompatibilityMap hC ℋ hℋ).comp (stabilizerInclusion hk hK))
      (-incompatibilityMap hC ℋ hℋ (naiveEncodedSu hk hK H_logical)) H_star := by
    rw [ContinuousLinearMap.isLeastSquaresSol_iff_sq]
    intro H'
    simpa only [← compilationLoss_eq_norm_sq] using hmin H'
  rw [projectionMinimizer_eq_moorePenrose_neg]
  exact ContinuousLinearMap.eq_moorePenroseInverse_of_isLeastSquaresSol_of_norm_le hls
    (by simpa only [← projectionMinimizer_eq_moorePenrose_neg] using
      hnorm _ (projectionMinimizer_isLeastSquaresSol hk hC hK ℋ hℋ H_logical))

/-- Uniqueness of the global minimizer of `compilationLoss` whenever `(M ∘ A)` is injective. -/
theorem projectionMinimizer_unique_of_injective
    (H_logical : LieAlgebra.Unitary.su (Fin (2 ^ k)))
    (hinj : Function.Injective ((incompatibilityMap hC ℋ hℋ).comp (stabilizerInclusion hk hK)))
    {H_stab : LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k))}
    (hmin : ∀ H' : LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k)),
      compilationLoss hk hC hK ℋ hℋ H_logical H_stab ≤
        compilationLoss hk hC hK ℋ hℋ H_logical H') :
    H_stab = projectionMinimizer hk hC hK ℋ hℋ H_logical := by
  have hls₁ : ContinuousLinearMap.IsLeastSquaresSol
      ((incompatibilityMap hC ℋ hℋ).comp (stabilizerInclusion hk hK))
      (-incompatibilityMap hC ℋ hℋ (naiveEncodedSu hk hK H_logical)) H_stab := by
    rw [ContinuousLinearMap.isLeastSquaresSol_iff_sq]
    intro H'
    simpa only [← compilationLoss_eq_norm_sq] using hmin H'
  have hls₂ : ContinuousLinearMap.IsLeastSquaresSol
      ((incompatibilityMap hC ℋ hℋ).comp (stabilizerInclusion hk hK))
      (-incompatibilityMap hC ℋ hℋ (naiveEncodedSu hk hK H_logical))
      (projectionMinimizer hk hC hK ℋ hℋ H_logical) := by
    rw [projectionMinimizer_eq_moorePenrose_neg]
    exact ContinuousLinearMap.isLeastSquaresSol_moorePenroseInverse _ _
  exact hinj (ContinuousLinearMap.apply_eq_of_isLeastSquaresSol hls₁ hls₂)

/-- When `H_logical` is naively accessible, zero stabilizer `0` already achieves zero loss. -/
theorem compilationLoss_zero_of_isNaivelyAccessible
    {H_logical : LieAlgebra.Unitary.su (Fin (2 ^ k))}
    (hnaive : IsNaivelyAccessible hk C K ℋ H_logical) :
    compilationLoss hk hC hK ℋ hℋ H_logical 0 = 0 := by
  have hmem : (unitaryConjSu hC (naiveEncodedSu hk hK H_logical)).1 ∈ ℋ := by
    rwa [coe_unitaryConjSu_naiveEncodedSu]
  rw [compilationLoss, map_zero, map_zero, add_zero,
    (projAccessible_eq_self_iff ℋ hℋ _).mpr hmem, sub_self, norm_zero]
  norm_num

/-- When `H_logical` is naively accessible, the minimum-norm Moore--Penrose stabilizer is `0` and
`compiledHamiltonian` equals the naive encoding. -/
theorem projectionMinimizer_eq_zero_of_isNaivelyAccessible
    {H_logical : LieAlgebra.Unitary.su (Fin (2 ^ k))}
    (hnaive : IsNaivelyAccessible hk C K ℋ H_logical) :
    projectionMinimizer hk hC hK ℋ hℋ H_logical = 0 ∧
      (compiledHamiltonian hk hC hK ℋ hℋ H_logical).1 =
        naivePhysicalHamiltonian hk C K H_logical.1 := by
  have h0 : compilationLoss hk hC hK ℋ hℋ H_logical 0 = 0 :=
    compilationLoss_zero_of_isNaivelyAccessible hk hC hK ℋ hℋ hnaive
  have hmin0 : ∀ H' : LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k)),
      compilationLoss hk hC hK ℋ hℋ H_logical 0 ≤
        compilationLoss hk hC hK ℋ hℋ H_logical H' := fun H' ↦ by
    rw [h0]
    exact compilationLoss_nonneg hk hC hK ℋ hℋ H_logical H'
  have hnorm := projectionMinimizer_minNorm hk hC hK ℋ hℋ H_logical hmin0
  rw [norm_zero] at hnorm
  have hpz : projectionMinimizer hk hC hK ℋ hℋ H_logical = 0 :=
    norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg _))
  refine ⟨hpz, ?_⟩
  rw [compiledHamiltonian_val, hpz, Submodule.coe_zero, stabilizerEmbed_zero, add_zero]

/-- Logical correctness of `compiledHamiltonian`: `exp(compiledHamiltonian)` agrees with
`exp(H_naive)` on the codespace. -/
theorem compiledHamiltonian_codespace_action
    (hK_iso : IsCodeBasisIsometry hk K)
    (H_logical : LieAlgebra.Unitary.su (Fin (2 ^ k)))
    (ψ : Fin (2 ^ k) → ℂ) :
    NormedSpace.exp (compiledHamiltonian hk hC hK_iso.mem_unitaryGroup ℋ hℋ H_logical).1 *ᵥ
        (C *ᵥ ketAncillaZero hk ψ) =
      NormedSpace.exp (naivePhysicalHamiltonian hk C K H_logical.1) *ᵥ
        (C *ᵥ ketAncillaZero hk ψ) :=
  (stabilizer_equivalence_sufficient hC hK_iso H_logical.2
    (projectionMinimizer hk hC hK_iso.mem_unitaryGroup ℋ hℋ H_logical).2
    (compiledHamiltonian_val hk hC hK_iso.mem_unitaryGroup ℋ hℋ H_logical)).2 ψ

/-! ### Section 4: Algorithm 1 on Generator Families `g_1, ..., g_m ∈ su(2^n)` -/

/-- Accessible Lie subalgebra `ℋ = ⟨g_i⟩` generated by an indexed family
`g : ι → LieAlgebra.Unitary.su (Fin (2 ^ n))`. -/
def accessibleSpan {n : ℕ} {ι : Type*}
    (g : ι → LieAlgebra.Unitary.su (Fin (2 ^ n))) :
    LieSubalgebra ℝ (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :=
  LieSubalgebra.lieSpan ℝ (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (Set.range fun i ↦ (g i).1)

/-- The Lie subalgebra `accessibleSpan g` generated by elements of `su(2 ^ n)` is contained in
`su(2 ^ n)`. -/
theorem accessibleSpan_le_su {n : ℕ} {ι : Type*}
    (g : ι → LieAlgebra.Unitary.su (Fin (2 ^ n))) :
    accessibleSpan g ≤ LieAlgebra.Unitary.su (Fin (2 ^ n)) := by
  rw [accessibleSpan, LieSubalgebra.lieSpan_le]
  rintro _ ⟨i, rfl⟩
  exact (g i).2

/-- Every generator `g i` belongs to `accessibleSpan g`. -/
theorem generator_mem_accessibleSpan {n : ℕ} {ι : Type*}
    (g : ι → LieAlgebra.Unitary.su (Fin (2 ^ n))) (i : ι) :
    (g i).1 ∈ accessibleSpan g :=
  LieSubalgebra.subset_lieSpan ⟨i, rfl⟩

/-- Generator-based unitary compilation procedure: given encoding circuit `C ∈ U(2 ^ n)`, canonical
code-basis permutation `canonicalK n k hk`, logical Hamiltonian `H_logical ∈ su(2 ^ k)`, and
accessible algebra generators `g : ι → su(2 ^ n)`, returns `H_corrected ∈ su(2 ^ n)`. -/
def compileFromGenerators {n k : ℕ} (hk : k ≤ n) {ι : Type*}
    {C : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hC : C ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (H_logical : LieAlgebra.Unitary.su (Fin (2 ^ k)))
    (g : ι → LieAlgebra.Unitary.su (Fin (2 ^ n))) :
    LieAlgebra.Unitary.su (Fin (2 ^ n)) :=
  compiledHamiltonian hk hC (canonicalK_isCodeBasisIsometry n k hk).mem_unitaryGroup
    (accessibleSpan g) (accessibleSpan_le_su g) H_logical

/-- `compileFromGenerators` minimizes device-incompatibility loss over all
`H_stab ∈ su(2 ^ n - 2 ^ k)`. -/
theorem compileFromGenerators_isLeastSquaresSol {ι : Type*}
    (H_logical : LieAlgebra.Unitary.su (Fin (2 ^ k)))
    (g : ι → LieAlgebra.Unitary.su (Fin (2 ^ n)))
    (H_stab : LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k))) :
    compilationLoss hk hC (canonicalK_isCodeBasisIsometry n k hk).mem_unitaryGroup
        (accessibleSpan g) (accessibleSpan_le_su g) H_logical
        (projectionMinimizer hk hC (canonicalK_isCodeBasisIsometry n k hk).mem_unitaryGroup
          (accessibleSpan g) (accessibleSpan_le_su g) H_logical) ≤
      compilationLoss hk hC (canonicalK_isCodeBasisIsometry n k hk).mem_unitaryGroup
        (accessibleSpan g) (accessibleSpan_le_su g) H_logical H_stab :=
  projectionMinimizer_isLeastSquaresSol hk hC
    (canonicalK_isCodeBasisIsometry n k hk).mem_unitaryGroup
    (accessibleSpan g) (accessibleSpan_le_su g) H_logical H_stab

/-- `compileFromGenerators` implements the exact logical unitary `exp(H_logical)` on the encoded
codespace. -/
theorem compileFromGenerators_codespace_action {ι : Type*}
    (H_logical : LieAlgebra.Unitary.su (Fin (2 ^ k)))
    (g : ι → LieAlgebra.Unitary.su (Fin (2 ^ n)))
    (ψ : Fin (2 ^ k) → ℂ) :
    NormedSpace.exp (compileFromGenerators hk hC H_logical g).1 *ᵥ
        (C *ᵥ ketAncillaZero hk ψ) =
      C *ᵥ ketAncillaZero hk (NormedSpace.exp H_logical.1 *ᵥ ψ) := by
  rw [compileFromGenerators, compiledHamiltonian_codespace_action hk hC
    (accessibleSpan g) (accessibleSpan_le_su g) (canonicalK_isCodeBasisIsometry n k hk) H_logical ψ,
    naive_implementation_correct hC (canonicalK_isCodeBasisIsometry n k hk) H_logical.1 ψ]

/-! ### Section 5: Correctibly Accessible Hamiltonians -/

/-- Definitional unfolding of `IsCorrectiblyAccessible`. -/
theorem isCorrectiblyAccessible_def
    (stabSub : LieSubalgebra ℝ (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))
    (H : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    IsCorrectiblyAccessible ℋ stabSub H ↔ ∃ H_stab ∈ stabSub, H + H_stab ∈ ℋ := by
  rfl

/-- Characterization of `IsCorrectiblyAccessible`. -/
@[simp, grind =]
theorem isCorrectiblyAccessible_iff
    (stabSub : LieSubalgebra ℝ (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))
    (H : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    IsCorrectiblyAccessible ℋ stabSub H ↔ ∃ H_stab ∈ stabSub, H + H_stab ∈ ℋ := by
  rfl

/-- Correctibility criterion: `H` is correctibly accessible iff `H ∈ ℋ + su(C⊥)`. -/
theorem correctibility_criterion (H : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    IsCorrectiblyAccessible ℋ (stabilizerSubalgebra hk C K hC hK) H ↔
      H ∈ ℋ.toSubmodule ⊔ (stabilizerSubalgebra hk C K hC hK).toSubmodule := by
  rw [isCorrectiblyAccessible_def, Submodule.mem_sup]
  constructor
  · rintro ⟨H_stab, hS, hA⟩
    refine ⟨H + H_stab, hA, -H_stab, (stabilizerSubalgebra hk C K hC hK).neg_mem hS, ?_⟩
    abel
  · rintro ⟨A, hA, S, hS, rfl⟩
    refine ⟨-S, (stabilizerSubalgebra hk C K hC hK).neg_mem hS, ?_⟩
    rw [add_neg_cancel_right]
    exact hA

/-- Zero-loss criterion: `projectionMinimizer` achieves zero loss iff `H_naive ∈ ℋ + su(C⊥)`. -/
theorem compilationLoss_projectionMinimizer_eq_zero_iff
    (H_logical : LieAlgebra.Unitary.su (Fin (2 ^ k))) :
    compilationLoss hk hC hK ℋ hℋ H_logical (projectionMinimizer hk hC hK ℋ hℋ H_logical) = 0 ↔
      naivePhysicalHamiltonian hk C K H_logical.1 ∈
        ℋ.toSubmodule ⊔ (stabilizerSubalgebra hk C K hC hK).toSubmodule := by
  rw [← correctibility_criterion hk hC hK ℋ, isCorrectiblyAccessible_def]
  constructor
  · intro hzero
    rw [compilationLoss, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero,
      ← compiledHamiltonian, projAccessible_eq_self_iff, compiledHamiltonian_val] at hzero
    exact ⟨stabilizerEmbed hk C K (projectionMinimizer hk hC hK ℋ hℋ H_logical).1,
      (mem_stabilizerSubalgebra_iff hk C K hC hK _).mpr
        ⟨_, (projectionMinimizer hk hC hK ℋ hℋ H_logical).2, rfl⟩,
      hzero⟩
  · rintro ⟨S, hS, hA⟩
    obtain ⟨H_stab, hSu, rfl⟩ := (mem_stabilizerSubalgebra_iff hk C K hC hK S).mp hS
    have hmem : (unitaryConjSu hC (naiveEncodedSu hk hK H_logical) +
        unitaryConjSu hC (stabilizerInclusion hk hK ⟨H_stab, hSu⟩)).1 ∈ ℋ := by
      change (unitaryConjSu hC (naiveEncodedSu hk hK H_logical)).1 +
        (unitaryConjSu hC (stabilizerInclusion hk hK ⟨H_stab, hSu⟩)).1 ∈ ℋ
      rwa [coe_unitaryConjSu_naiveEncodedSu, coe_unitaryConjSu_stabilizerInclusion]
    have hloss_stab :
        compilationLoss hk hC hK ℋ hℋ H_logical ⟨H_stab, hSu⟩ = 0 := by
      rw [compilationLoss, (projAccessible_eq_self_iff ℋ hℋ _).mpr hmem, sub_self, norm_zero]
      norm_num
    exact le_antisymm
      (hloss_stab ▸ projectionMinimizer_isLeastSquaresSol hk hC hK ℋ hℋ H_logical ⟨H_stab, hSu⟩)
      (compilationLoss_nonneg hk hC hK ℋ hℋ H_logical _)

/-- Exact accessibility of `compiledHamiltonian`: it lies in `ℋ` iff `H_naive ∈ ℋ + su(C⊥)`. -/
theorem compiledHamiltonian_mem_accessible_iff
    (H_logical : LieAlgebra.Unitary.su (Fin (2 ^ k))) :
    (compiledHamiltonian hk hC hK ℋ hℋ H_logical).1 ∈ ℋ ↔
      naivePhysicalHamiltonian hk C K H_logical.1 ∈
        ℋ.toSubmodule ⊔ (stabilizerSubalgebra hk C K hC hK).toSubmodule := by
  rw [← compilationLoss_projectionMinimizer_eq_zero_iff hk hC hK ℋ hℋ H_logical,
    compilationLoss, ← compiledHamiltonian, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero,
    projAccessible_eq_self_iff]

/-- Strict enlargement of the accessible subspace whenever `¬ stabilizerSubalgebra ≤ ℋ`. -/
theorem strict_enlargement_of_not_le
    (hnot : ¬ stabilizerSubalgebra hk C K hC hK ≤ ℋ) :
    ℋ.toSubmodule < ℋ.toSubmodule ⊔ (stabilizerSubalgebra hk C K hC hK).toSubmodule := by
  refine lt_of_le_of_ne le_sup_left ?_
  intro heq
  apply hnot
  intro X hX
  have hmem : X ∈ ℋ.toSubmodule ⊔ (stabilizerSubalgebra hk C K hC hK).toSubmodule :=
    Submodule.mem_sup_right hX
  rwa [← heq] at hmem

/-- Commuting exponential factorization of `compiledHamiltonian` into the product of the naive
logical unitary and the stabilizer correction unitary. -/
theorem compiledHamiltonian_exp_eq_mul
    (H_logical : LieAlgebra.Unitary.su (Fin (2 ^ k))) :
    NormedSpace.exp (compiledHamiltonian hk hC hK ℋ hℋ H_logical).1 =
      NormedSpace.exp (naivePhysicalHamiltonian hk C K H_logical.1) *
        NormedSpace.exp
          (stabilizerEmbed hk C K (projectionMinimizer hk hC hK ℋ hℋ H_logical).1) := by
  rw [compiledHamiltonian_val]
  have hL : naivePhysicalHamiltonian hk C K H_logical.1 ∈ logicalSubalgebra hk C K hC hK :=
    (mem_logicalSubalgebra_iff hk C K hC hK _).mpr ⟨H_logical.1, H_logical.2, rfl⟩
  have hS : stabilizerEmbed hk C K (projectionMinimizer hk hC hK ℋ hℋ H_logical).1 ∈
      stabilizerSubalgebra hk C K hC hK :=
    (mem_stabilizerSubalgebra_iff hk C K hC hK _).mpr
      ⟨_, (projectionMinimizer hk hC hK ℋ hℋ H_logical).2, rfl⟩
  exact (logical_commutes_with_stabilizer hL hS).2.2

/-- Space of correctibly accessible logical Hamiltonians equals `su(C) ⊓ (ℋ + su(C⊥))`. -/
theorem correctible_logical_subspace :
    {H | H ∈ logicalSubalgebra hk C K hC hK ∧
        IsCorrectiblyAccessible ℋ (stabilizerSubalgebra hk C K hC hK) H} =
      ((logicalSubalgebra hk C K hC hK).toSubmodule ⊓
        (ℋ.toSubmodule ⊔ (stabilizerSubalgebra hk C K hC hK).toSubmodule) :
        Submodule ℝ (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) := by
  ext H
  rw [Set.mem_ofPred_eq, SetLike.mem_coe, Submodule.mem_inf,
    LieSubalgebra.mem_toSubmodule, correctibility_criterion]

end SubalgebrasAndMaps

end Papers.arxiv_2604_25042

end
