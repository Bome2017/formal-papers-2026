module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alon Dogon and Thomas Vidick,
   "Polynomial Hilbert-Schmidt stability of the lamplighter group",
   arXiv:2607.20135 (v1), https://arxiv.org/abs/2607.20135.
   Original paper copyright (c) 2026 Alon Dogon and Thomas Vidick, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace

import TauCeti.Analysis.InnerProductSpace.NormalOperator
import TauCeti.Analysis.InnerProductSpace.Polar.Unitary
import TauCeti.Analysis.InnerProductSpace.Trace.Free
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius

/-!
# Normalized Trace, Normalized Hilbert–Schmidt Norm, and Operator Rounding

Normalized trace $\mathrm{tr}(A) = (\dim H)^{-1} \mathrm{Tr}(A)$ and normalized Hilbert–Schmidt
norm $\|A\|_{\mathrm{HS}} = \sqrt{\mathrm{Re}\,\mathrm{tr}(A^* A)}$ on finite-dimensional complex
Hilbert spaces (`LinearMap.normTrace`, `LinearMap.hsNorm`) and square complex matrices
(`Matrix.normTrace`, `Matrix.hsNorm`), with orthonormal-basis bridges, Pythagoras decompositions,
commutator perturbation bounds, projection trace-difference and disjoint-sum bounds, unitary
diagonalization, almost-involution rounding, sub-projection rank selection, and polar
partial-isometry rounding for `arXiv:2607.20135v1`.

## Main declarations

- `norm_sum_sq_le_card_mul_sum_norm_sq`, `LinearMap.hsNorm_sum_sq_le`, `Matrix.hsNorm_sum_sq_le`:
  semi-triangle inequality for squared norms and normalized Hilbert–Schmidt norms of finite sums.
- `LinearMap.normTrace`, `LinearMap.hsNorm`, `Matrix.normTrace`, `Matrix.hsNorm`,
  `LinearMap.normTrace_toMatrix`, `LinearMap.hsNorm_toMatrix`, `Matrix.normTrace_toEuclideanLin`,
  `Matrix.hsNorm_toEuclideanLin`: normalized trace/Hilbert–Schmidt norm and basis/matrix bridges.
- `LinearMap.hsNorm_sum_mul_left_sq`, `LinearMap.hsNorm_sum_mul_right_sq`,
  `LinearMap.hsNorm_sum_proj_mul_sq`, `LinearMap.hsNorm_mul_sum_proj_sq`,
  `LinearMap.hsNorm_sq_eq_sum_sum_block`: orthogonal-projection Pythagoras identities.
- `LinearMap.norm_toContinuousLinearMap_le_one_of_mem_unitary`, `LinearMap.hsNorm_lie_sub_lie_le`,
  `Matrix.hsNorm_lie_sub_lie_le`: contraction and commutator perturbation bounds.
- `LinearMap.abs_re_normTrace_sub_le_hsNorm_sq`, `LinearMap.norm_normTrace_sub_le_hsNorm_sq`,
  `Matrix.abs_re_normTrace_sub_le_hsNorm_sq`, `Matrix.norm_normTrace_sub_le_hsNorm_sq`,
  `LinearMap.sum_hsNorm_sq_sum_sub_le`, `Matrix.sum_hsNorm_sq_sum_sub_le`: projection bounds.
- `LinearMap.exists_orthonormalBasis_eigenvector_of_mem_unitary`,
  `LinearMap.exists_selfAdjoint_involution_hsNorm_le`,
  `Matrix.exists_selfAdjoint_involution_hsNorm_le`,
  `LinearMap.exists_isStarProjection_mul_eq_and_finrank_range_eq`,
  `LinearMap.exists_partialIsometry_hsNorm_le`: spectral, involution, and polar rounding theorems.

## Source correspondence

- `main_v1.tex` (`arXiv:2607.20135v1`):
  - Introduction (lines 41–43) & Section 2 (`\label{sec:prelim}`): `LinearMap.normTrace`,
    `LinearMap.normTrace_def`, `LinearMap.hsNorm`, `LinearMap.hsNorm_def`, `Matrix.normTrace`,
    `Matrix.normTrace_def`, `Matrix.hsNorm`, `Matrix.hsNorm_def`, `LinearMap.normTrace_toMatrix`,
    `LinearMap.hsNorm_toMatrix`, `Matrix.normTrace_toLin`, `Matrix.hsNorm_toLin`,
    `Matrix.normTrace_toEuclideanLin`, `Matrix.hsNorm_toEuclideanLin`,
    `LinearMap.hsNorm_lie_sub_lie_le`, `Matrix.hsNorm_lie_sub_lie_le`.
  - Lemma 2.4 (`\label{lem:proj_diff_bound}`, lines 338–352):
    `LinearMap.abs_re_normTrace_sub_le_hsNorm_sq`, `LinearMap.norm_normTrace_sub_le_hsNorm_sq`,
    `Matrix.abs_re_normTrace_sub_le_hsNorm_sq`, `Matrix.norm_normTrace_sub_le_hsNorm_sq`.
  - Section 3.1 (Claim 3.8 sub-projection step, lines 513–537):
    `LinearMap.exists_isStarProjection_mul_eq_and_finrank_range_eq`,
    `LinearMap.isStarProjection_sub_of_mul_eq`,
    `LinearMap.hsNorm_sub_sq_of_isStarProjection_mul_eq`.
  - Claim 3.9 (`\label{claim:svd}`, lines 540–563): `LinearMap.exists_partialIsometry_hsNorm_le`.
  - Lemma 3.10 (`\label{lem:semitriang}`, lines 567–570): `norm_sum_sq_le_card_mul_sum_norm_sq`,
    `LinearMap.hsNorm_sum_sq_le`, `Matrix.hsNorm_sum_sq_le`.
  - Sections 4 & 7 involution rounding (lines 655, 1746):
    `LinearMap.exists_orthonormalBasis_eigenvector_of_mem_unitary`,
    `LinearMap.exists_selfAdjoint_involution_hsNorm_le`,
    `Matrix.exists_selfAdjoint_involution_hsNorm_le`.
  - Lemma 4.4 (`\label{lem:p-ortho}`, lines 811–828): `LinearMap.sum_hsNorm_sq_sum_sub_le`,
    `Matrix.sum_hsNorm_sq_sum_sub_le`.
-/

@[expose] public section

namespace Papers.arxiv_2607_20135

section SemiTriangle

/-- In any seminormed additive commutative group $V$, the squared norm of a finite sum
$\sum_{i \in s} A_i$ is at most $|s| \sum_{i \in s} \|A_i\|^2$. -/
theorem norm_sum_sq_le_card_mul_sum_norm_sq {ι V : Type*} [SeminormedAddCommGroup V]
    (s : Finset ι) (A : ι → V) : ‖∑ i ∈ s, A i‖ ^ 2 ≤ s.card * ∑ i ∈ s, ‖A i‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s A) 2).trans
    (sq_sum_le_card_mul_sum_sq (s := s) (f := fun i ↦ ‖A i‖))

end SemiTriangle

section LinearMapHilbertSchmidt

open scoped InnerProductSpace ComplexOrder ComplexConjugate

namespace LinearMap

open _root_.LinearMap

section NormTraceAlgebraic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Normalized trace $\mathrm{tr}(A) = (\dim_{\mathbb{C}} H)^{-1}\,\mathrm{Tr}(A)$ on $H$. -/
noncomputable def normTrace (A : H →ₗ[ℂ] H) : ℂ :=
  (Module.finrank ℂ H : ℂ)⁻¹ * LinearMap.trace ℂ H A

/-- Unfolding identity for `LinearMap.normTrace`. -/
lemma normTrace_def (A : H →ₗ[ℂ] H) :
    normTrace A = (Module.finrank ℂ H : ℂ)⁻¹ * LinearMap.trace ℂ H A := rfl
/-- The normalized trace of the zero operator vanishes. -/
@[simp, grind =] lemma normTrace_zero : normTrace (0 : H →ₗ[ℂ] H) = 0 := by simp [normTrace_def]
/-- Additivity of `LinearMap.normTrace`. -/
@[simp, grind =] lemma normTrace_add (A B : H →ₗ[ℂ] H) :
    normTrace (A + B) = normTrace A + normTrace B := by simp [normTrace_def, mul_add]
/-- Subtraction preservation of `LinearMap.normTrace`. -/
@[simp, grind =] lemma normTrace_sub (A B : H →ₗ[ℂ] H) :
    normTrace (A - B) = normTrace A - normTrace B := by simp [normTrace_def, mul_sub]
/-- Negation preservation of `LinearMap.normTrace`. -/
@[simp, grind =] lemma normTrace_neg (A : H →ₗ[ℂ] H) : normTrace (-A) = -normTrace A := by
  simp [normTrace_def]
/-- Complex-linearity of `LinearMap.normTrace` under scalar multiplication. -/
@[simp, grind =] lemma normTrace_smul (c : ℂ) (A : H →ₗ[ℂ] H) :
    normTrace (c • A) = c * normTrace A := by simp [normTrace_def, mul_left_comm]
/-- Finite-sum linearity of `LinearMap.normTrace`. -/
@[simp, grind =] lemma normTrace_sum {ι : Type*} (s : Finset ι) (A : ι → (H →ₗ[ℂ] H)) :
    normTrace (∑ i ∈ s, A i) = ∑ i ∈ s, normTrace (A i) := by
  simp [normTrace_def, map_sum, Finset.mul_sum]
/-- Cyclic traciality $\mathrm{tr}(A B) = \mathrm{tr}(B A)$ of `LinearMap.normTrace`. -/
theorem normTrace_mul_comm (A B : H →ₗ[ℂ] H) : normTrace (A * B) = normTrace (B * A) := by
  rw [normTrace_def, normTrace_def, LinearMap.trace_mul_comm]

end NormTraceAlgebraic

section FiniteDimensional

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

private lemma adjoint_mul_eq (A B : H →ₗ[ℂ] H) : adjoint (A * B) = adjoint B * adjoint A :=
  star_mul A B

private lemma isStarProjection_one_sub {P : H →ₗ[ℂ] H} (hP : IsStarProjection P) :
    IsStarProjection (1 - P) := by
  rw [isStarProjection_iff, IsIdempotentElem, sub_mul, one_mul, mul_sub, mul_one,
    hP.isIdempotentElem.eq]
  exact ⟨by abel, by rw [IsSelfAdjoint, star_sub, star_one, hP.isSelfAdjoint.star_eq]⟩

private lemma norm_apply_of_mem_unitary {U : H →ₗ[ℂ] H} (hU : U ∈ unitary (H →ₗ[ℂ] H)) (x : H) :
    ‖U x‖ = ‖x‖ := by
  have hsq : ‖U x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ H, ← adjoint_inner_right,
      show adjoint U (U x) = (star U * U) x from rfl, Unitary.star_mul_self_of_mem hU,
      one_apply_eq_self, ← @InnerProductSpace.norm_sq_eq_re_inner ℂ H]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Normalized Hilbert–Schmidt norm $\|A\|_{\mathrm{HS}} = \sqrt{\mathrm{Re}\,\mathrm{tr}(A^* A)}$
on a finite-dimensional complex inner product space $H$. -/
noncomputable def hsNorm (A : H →ₗ[ℂ] H) : ℝ := Real.sqrt (normTrace (adjoint A * A)).re

/-- Unfolding identity for `LinearMap.hsNorm`. -/
lemma hsNorm_def (A : H →ₗ[ℂ] H) : hsNorm A = Real.sqrt (normTrace (adjoint A * A)).re := rfl

/-- On a nontrivial finite-dimensional complex inner product space $H$, $\mathrm{tr}(1) = 1$. -/
@[simp, grind =] lemma normTrace_one [Nontrivial H] : normTrace (1 : H →ₗ[ℂ] H) = 1 := by
  have hpos : (Module.finrank ℂ H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  simp [normTrace_def, hpos]
/-- The normalized trace of the adjoint equals the complex conjugate of `LinearMap.normTrace`. -/
@[simp, grind =] lemma normTrace_adjoint (A : H →ₗ[ℂ] H) :
    normTrace (adjoint A) = star (normTrace A) := by simp [normTrace_def]
/-- Unitary conjugation invariance $\mathrm{tr}(U^* A U) = \mathrm{tr}(A)$. -/
theorem normTrace_star_mul_mul_of_mem_unitary {U : H →ₗ[ℂ] H} (hU : U ∈ unitary (H →ₗ[ℂ] H))
    (A : H →ₗ[ℂ] H) : normTrace (star U * A * U) = normTrace A := by
  rw [normTrace_mul_comm, ← mul_assoc, Unitary.mul_star_self_of_mem hU, one_mul]
/-- Unitary conjugation invariance $\mathrm{tr}(U A U^*) = \mathrm{tr}(A)$. -/
theorem normTrace_mul_mul_star_of_mem_unitary {U : H →ₗ[ℂ] H} (hU : U ∈ unitary (H →ₗ[ℂ] H))
    (A : H →ₗ[ℂ] H) : normTrace (U * A * star U) = normTrace A := by
  rw [normTrace_mul_comm, ← mul_assoc, Unitary.star_mul_self_of_mem hU, one_mul]
/-- Adjoint-form unitary conjugation invariance $\mathrm{tr}(U^\dagger A U) = \mathrm{tr}(A)$. -/
theorem normTrace_adjoint_mul_mul_of_mem_unitary {U : H →ₗ[ℂ] H} (hU : U ∈ unitary (H →ₗ[ℂ] H))
    (A : H →ₗ[ℂ] H) : normTrace (adjoint U * A * U) = normTrace A :=
  normTrace_star_mul_mul_of_mem_unitary hU A
/-- Adjoint-form unitary conjugation invariance $\mathrm{tr}(U A U^\dagger) = \mathrm{tr}(A)$. -/
theorem normTrace_mul_mul_adjoint_of_mem_unitary {U : H →ₗ[ℂ] H} (hU : U ∈ unitary (H →ₗ[ℂ] H))
    (A : H →ₗ[ℂ] H) : normTrace (U * A * adjoint U) = normTrace A :=
  normTrace_mul_mul_star_of_mem_unitary hU A

/-- Continuity of `LinearMap.normTrace` on bounded endomorphisms $H \to_L[\mathbb{C}] H$. -/
theorem continuous_normTrace_toLinearMap :
    Continuous (fun T : H →L[ℂ] H ↦ normTrace T.toLinearMap) := by
  simp_rw [normTrace_def, ← TauCeti.traceCLM_apply]
  exact continuous_const.mul (TauCeti.traceCLM ℂ H).continuous

/-- For a positive operator $A$ on $H$, `normTrace A` is nonnegative in the complex real-line
order. -/
theorem normTrace_nonneg_of_isPositive {A : H →ₗ[ℂ] H} (hA : A.IsPositive) : 0 ≤ normTrace A := by
  let b := stdOrthonormalBasis ℂ H
  have hinv : (0 : ℂ) ≤ (Module.finrank ℂ H : ℂ)⁻¹ :=
    Complex.nonneg_iff.mpr ⟨by simp [inv_nonneg, Nat.cast_nonneg], by simp⟩
  rw [normTrace_def, LinearMap.trace_eq_sum_inner A b]
  exact mul_nonneg hinv (Finset.sum_nonneg fun i _ ↦ hA.inner_nonneg_right (b i))
/-- Real-part nonnegativity $\mathrm{Re}\,\mathrm{tr}(A) \ge 0$ for a positive operator $A$. -/
lemma re_normTrace_nonneg_of_isPositive {A : H →ₗ[ℂ] H} (hA : A.IsPositive) :
    0 ≤ (normTrace A).re := (Complex.nonneg_iff.mp (normTrace_nonneg_of_isPositive hA)).1
/-- Imaginary-part vanishing $\mathrm{Im}\,\mathrm{tr}(A) = 0$ for a positive operator $A$. -/
lemma im_normTrace_eq_zero_of_isPositive {A : H →ₗ[ℂ] H} (hA : A.IsPositive) :
    (normTrace A).im = 0 := (Complex.nonneg_iff.mp (normTrace_nonneg_of_isPositive hA)).2.symm
/-- Every self-adjoint projection $P$ on $H$ is positive (`LinearMap.IsPositive`). -/
lemma isPositive_of_isStarProjection {P : H →ₗ[ℂ] H} (hP : IsStarProjection P) : P.IsPositive :=
  (LinearMap.isStarProjection_iff_isSymmetricProjection.mp hP).isPositive

/-- For a self-adjoint projection $P$, $\mathrm{tr}(P) = (\dim H)^{-1} \dim(\mathrm{range}\,P)$. -/
theorem normTrace_eq_finrank_range_of_isStarProjection {P : H →ₗ[ℂ] H} (hP : IsStarProjection P) :
    normTrace P = (Module.finrank ℂ H : ℂ)⁻¹ * (Module.finrank ℂ (LinearMap.range P) : ℂ) := by
  have hp := (LinearMap.isProj_range_iff_isIdempotentElem P).mpr hP.isIdempotentElem
  rw [normTrace_def, hp.trace]
/-- Real part of the normalized trace of a self-adjoint projection in terms of its rank. -/
theorem re_normTrace_eq_finrank_range_of_isStarProjection {P : H →ₗ[ℂ] H}
    (hP : IsStarProjection P) : (normTrace P).re =
      (Module.finrank ℂ H : ℝ)⁻¹ * (Module.finrank ℂ (LinearMap.range P) : ℝ) := by
  rw [normTrace_eq_finrank_range_of_isStarProjection hP, ← Complex.ofReal_natCast,
    ← Complex.ofReal_inv, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
/-- Real-part nonnegativity $\mathrm{Re}\,\mathrm{tr}(P) \ge 0$ for a self-adjoint projection. -/
lemma re_normTrace_nonneg_of_isStarProjection {P : H →ₗ[ℂ] H} (hP : IsStarProjection P) :
    0 ≤ (normTrace P).re := re_normTrace_nonneg_of_isPositive (isPositive_of_isStarProjection hP)
/-- Imaginary-part vanishing $\mathrm{Im}\,\mathrm{tr}(P) = 0$ for a self-adjoint projection. -/
lemma im_normTrace_eq_zero_of_isStarProjection {P : H →ₗ[ℂ] H} (hP : IsStarProjection P) :
    (normTrace P).im = 0 := im_normTrace_eq_zero_of_isPositive (isPositive_of_isStarProjection hP)
/-- For a self-adjoint projection $P$, $\mathrm{Re}\,\mathrm{tr}(P) \le 1$. -/
lemma re_normTrace_le_one_of_isStarProjection {P : H →ₗ[ℂ] H} (hP : IsStarProjection P) :
    (normTrace P).re ≤ 1 := by
  rw [re_normTrace_eq_finrank_range_of_isStarProjection hP]
  rcases eq_or_ne (Module.finrank ℂ H) 0 with h0 | h0
  · simp [h0]
  · exact (inv_mul_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))).mpr
      ((Nat.cast_le.mpr (Submodule.finrank_le (LinearMap.range P))).trans_eq (mul_one _).symm)

/-- Orthonormal-basis Parseval expansion of `LinearMap.normTrace (adjoint A * A)`. -/
theorem normTrace_adjoint_mul_self_eq_sum_norm_apply_sq {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ H) (A : H →ₗ[ℂ] H) :
    normTrace (adjoint A * A) = ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖A (b i)‖ ^ 2 : ℝ) := by
  rw [normTrace_def, Module.End.mul_eq_comp, A.trace_adjoint_comp_self_eq_sum_norm_apply_sq b,
    Module.finrank_eq_card_basis b.toBasis]; push_cast; rfl
/-- Orthonormal-basis Parseval expansion
$\|A\|_{\mathrm{HS}}^2 = |\iota|^{-1} \sum_{i \in \iota} \|A b_i\|^2$. -/
theorem hsNorm_sq_eq_sum_norm_apply_sq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ H)
    (A : H →ₗ[ℂ] H) : hsNorm A ^ 2 = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖A (b i)‖ ^ 2 := by
  have hnn : 0 ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖A (b i)‖ ^ 2 :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [hsNorm_def, normTrace_adjoint_mul_self_eq_sum_norm_apply_sq b A, Complex.ofReal_re,
    Real.sq_sqrt hnn]
/-- Double-sum orthonormal-basis Parseval expansion
$\|A\|_{\mathrm{HS}}^2 = |\iota|^{-1} \sum_{i, j \in \iota} \|\langle b_i, A b_j\rangle\|^2$. -/
theorem hsNorm_sq_eq_sum_sum_norm_inner_sq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ H)
    (A : H →ₗ[ℂ] H) :
    hsNorm A ^ 2 = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ j : ι, ‖⟪b i, A (b j)⟫_ℂ‖ ^ 2 := by
  rw [hsNorm_sq_eq_sum_norm_apply_sq b A, Finset.sum_comm]; simp_rw [b.sum_sq_norm_inner_right]

private lemma hsNorm_eq_inv_sqrt_finrank_mul_frobenius (A : H →ₗ[ℂ] H) :
    hsNorm A = (Real.sqrt (Module.finrank ℂ H : ℝ))⁻¹ *
      TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ H H A := by
  let b := stdOrthonormalBasis ℂ H
  rw [hsNorm_def, normTrace_adjoint_mul_self_eq_sum_norm_apply_sq b A, Fintype.card_fin,
    Complex.ofReal_re, Real.sqrt_mul (inv_nonneg.mpr (Nat.cast_nonneg _)), Real.sqrt_inv,
    TauCeti.UnitarilyInvariantSeminorm.frobenius_apply b A]

/-- Nonnegativity of `LinearMap.hsNorm`. -/
lemma hsNorm_nonneg (A : H →ₗ[ℂ] H) : 0 ≤ hsNorm A := Real.sqrt_nonneg _
/-- Squared normalized Hilbert–Schmidt norm as $\mathrm{Re}\,\mathrm{tr}(A^* A)$. -/
lemma hsNorm_sq (A : H →ₗ[ℂ] H) : hsNorm A ^ 2 = (normTrace (adjoint A * A)).re :=
  Real.sq_sqrt (re_normTrace_nonneg_of_isPositive
    (by simpa only [Module.End.mul_eq_comp] using isPositive_adjoint_comp_self A))
/-- The normalized Hilbert–Schmidt norm of the zero operator vanishes. -/
@[simp, grind =] lemma hsNorm_zero : hsNorm (0 : H →ₗ[ℂ] H) = 0 := by simp [hsNorm_def]
/-- Definite vanishing $\|A\|_{\mathrm{HS}} = 0 \iff A = 0$ of `LinearMap.hsNorm`. -/
@[simp, grind =] lemma hsNorm_eq_zero_iff {A : H →ₗ[ℂ] H} : hsNorm A = 0 ↔ A = 0 := by
  rcases subsingleton_or_nontrivial H with hsub | hnt
  · exact ⟨fun _ ↦ Subsingleton.elim A 0, fun h ↦ by simp [h]⟩
  · let b := stdOrthonormalBasis ℂ H
    have hcard : (Fintype.card (Fin (Module.finrank ℂ H)) : ℝ) ≠ 0 := by
      simpa using Module.finrank_pos.ne'
    refine ⟨fun h ↦ b.toBasis.ext fun i ↦ ?_, fun h ↦ by simp [h]⟩
    have hsum : ∑ j, ‖A (b j)‖ ^ 2 = 0 :=
      (mul_eq_zero.mp (by rw [← hsNorm_sq_eq_sum_norm_apply_sq b A, h]; norm_num)).resolve_left
        (inv_ne_zero hcard)
    simpa using (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum i
      (Finset.mem_univ i)
/-- Negation invariance $\|-A\|_{\mathrm{HS}} = \|A\|_{\mathrm{HS}}$. -/
@[simp, grind =] lemma hsNorm_neg (A : H →ₗ[ℂ] H) : hsNorm (-A) = hsNorm A := by
  rw [hsNorm_eq_inv_sqrt_finrank_mul_frobenius, hsNorm_eq_inv_sqrt_finrank_mul_frobenius,
    map_neg_eq_map]
/-- Symmetry $\|A - B\|_{\mathrm{HS}} = \|B - A\|_{\mathrm{HS}}$. -/
lemma hsNorm_sub_comm (A B : H →ₗ[ℂ] H) : hsNorm (A - B) = hsNorm (B - A) := by
  rw [← hsNorm_neg (A - B), neg_sub]
/-- Homogeneity $\|c \cdot A\|_{\mathrm{HS}} = \|c\| \|A\|_{\mathrm{HS}}$ under complex scalars. -/
@[simp, grind =] lemma hsNorm_smul (c : ℂ) (A : H →ₗ[ℂ] H) : hsNorm (c • A) = ‖c‖ * hsNorm A := by
  rw [hsNorm_eq_inv_sqrt_finrank_mul_frobenius, hsNorm_eq_inv_sqrt_finrank_mul_frobenius,
    map_smul_eq_mul, mul_left_comm]
/-- Adjoint invariance $\|A^\dagger\|_{\mathrm{HS}} = \|A\|_{\mathrm{HS}}$. -/
@[simp, grind =] lemma hsNorm_adjoint (A : H →ₗ[ℂ] H) : hsNorm (adjoint A) = hsNorm A := by
  rw [hsNorm_def, hsNorm_def, adjoint_adjoint, normTrace_mul_comm]
/-- Star invariance $\|A^*\|_{\mathrm{HS}} = \|A\|_{\mathrm{HS}}$. -/
@[grind =] lemma hsNorm_star (A : H →ₗ[ℂ] H) : hsNorm (star A) = hsNorm A := hsNorm_adjoint A

/-- Triangle inequality $\|A + B\|_{\mathrm{HS}} \le \|A\|_{\mathrm{HS}} + \|B\|_{\mathrm{HS}}$. -/
theorem hsNorm_add_le (A B : H →ₗ[ℂ] H) : hsNorm (A + B) ≤ hsNorm A + hsNorm B := by
  rw [hsNorm_eq_inv_sqrt_finrank_mul_frobenius, hsNorm_eq_inv_sqrt_finrank_mul_frobenius,
    hsNorm_eq_inv_sqrt_finrank_mul_frobenius, ← mul_add]
  exact mul_le_mul_of_nonneg_left (map_add_le_add _ A B) (inv_nonneg.mpr (Real.sqrt_nonneg _))
/-- Difference bound $\|A - B\|_{\mathrm{HS}} \le \|A\|_{\mathrm{HS}} + \|B\|_{\mathrm{HS}}$. -/
theorem hsNorm_sub_le (A B : H →ₗ[ℂ] H) : hsNorm (A - B) ≤ hsNorm A + hsNorm B := by
  simpa [sub_eq_add_neg] using hsNorm_add_le A (-B)
/-- Metric triangle inequality for `LinearMap.hsNorm`. -/
theorem hsNorm_sub_le_add (A B C : H →ₗ[ℂ] H) :
    hsNorm (A - C) ≤ hsNorm (A - B) + hsNorm (B - C) := by
  simpa [sub_add_sub_cancel] using hsNorm_add_le (A - B) (B - C)
/-- Reverse triangle inequality
$|\|A\|_{\mathrm{HS}} - \|B\|_{\mathrm{HS}}| \le \|A - B\|_{\mathrm{HS}}$. -/
theorem abs_hsNorm_sub_hsNorm_le (A B : H →ₗ[ℂ] H) : |hsNorm A - hsNorm B| ≤ hsNorm (A - B) := by
  have h1 := hsNorm_add_le (A - B) B; rw [sub_add_cancel] at h1
  have h2 := hsNorm_add_le (B - A) A; rw [sub_add_cancel, hsNorm_sub_comm B A] at h2
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
/-- Finite-sum triangle inequality for `LinearMap.hsNorm`. -/
theorem hsNorm_sum_le {ι : Type*} (s : Finset ι) (A : ι → (H →ₗ[ℂ] H)) :
    hsNorm (∑ i ∈ s, A i) ≤ ∑ i ∈ s, hsNorm (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hsNorm_add_le _ _).trans (add_le_add_right ih _)
/-- Semi-triangle inequality for `LinearMap.hsNorm`:
$\|\sum_{i \in s} A_i\|_{\mathrm{HS}}^2 \le |s| \sum_{i \in s} \|A_i\|_{\mathrm{HS}}^2$. -/
theorem hsNorm_sum_sq_le {ι : Type*} (s : Finset ι) (A : ι → (H →ₗ[ℂ] H)) :
    hsNorm (∑ i ∈ s, A i) ^ 2 ≤ s.card * ∑ i ∈ s, hsNorm (A i) ^ 2 :=
  (pow_le_pow_left₀ (hsNorm_nonneg _) (hsNorm_sum_le s A) 2).trans
    (sq_sum_le_card_mul_sum_sq (s := s) (f := fun i ↦ hsNorm (A i)))

/-- Continuity of `LinearMap.hsNorm` on bounded endomorphisms $H \to_L[\mathbb{C}] H$. -/
theorem continuous_hsNorm_toLinearMap :
    Continuous (fun T : H →L[ℂ] H ↦ hsNorm T.toLinearMap) := by
  have := FiniteDimensional.completeSpace ℂ H
  have hcoe (T : H →L[ℂ] H) : toContinuousLinearMap (T : H →ₗ[ℂ] H) = T := by ext; rfl
  have heq : (fun T : H →L[ℂ] H ↦ hsNorm T.toLinearMap) =
      fun T ↦ Real.sqrt (normTrace (ContinuousLinearMap.adjoint T * T).toLinearMap).re := by
    ext T; simp [hsNorm_def, adjoint_eq_toCLM_adjoint, hcoe]
  rw [heq]
  exact Real.continuous_sqrt.comp (Complex.continuous_re.comp
    (continuous_normTrace_toLinearMap.comp
      (ContinuousLinearMap.adjoint.continuous.mul continuous_id)))

/-- On a nontrivial finite-dimensional complex inner product space, $\|1\|_{\mathrm{HS}} = 1$. -/
@[simp, grind =] lemma hsNorm_one [Nontrivial H] : hsNorm (1 : H →ₗ[ℂ] H) = 1 := by
  simp [hsNorm_def]
/-- Left unitary invariance $\|U A\|_{\mathrm{HS}} = \|A\|_{\mathrm{HS}}$ for $U \in U(H)$. -/
theorem hsNorm_mul_left_of_mem_unitary {U : H →ₗ[ℂ] H} (hU : U ∈ unitary (H →ₗ[ℂ] H))
    (A : H →ₗ[ℂ] H) : hsNorm (U * A) = hsNorm A := by
  have hU' : adjoint U * U = 1 := Unitary.star_mul_self_of_mem hU
  rw [hsNorm_def, adjoint_mul_eq, mul_assoc, ← mul_assoc (adjoint U) U A, hU', one_mul, hsNorm_def]
/-- Right unitary invariance $\|A U\|_{\mathrm{HS}} = \|A\|_{\mathrm{HS}}$ for $U \in U(H)$. -/
theorem hsNorm_mul_right_of_mem_unitary {U : H →ₗ[ℂ] H} (hU : U ∈ unitary (H →ₗ[ℂ] H))
    (A : H →ₗ[ℂ] H) : hsNorm (A * U) = hsNorm A := by
  have hUstar : adjoint U ∈ unitary (H →ₗ[ℂ] H) := Unitary.star_mem hU
  rw [← hsNorm_adjoint (A * U), adjoint_mul_eq, hsNorm_mul_left_of_mem_unitary hUstar,
    hsNorm_adjoint]
/-- Every unitary operator on a nontrivial space $H$ has normalized Hilbert–Schmidt norm $1$. -/
theorem hsNorm_of_mem_unitary [Nontrivial H] {U : H →ₗ[ℂ] H} (hU : U ∈ unitary (H →ₗ[ℂ] H)) :
    hsNorm U = 1 := by simpa using hsNorm_mul_left_of_mem_unitary hU 1
/-- Any two unitary operators on $H$ have normalized Hilbert–Schmidt distance at most $2$. -/
theorem hsNorm_sub_le_two_of_mem_unitary {U V : H →ₗ[ℂ] H}
    (hU : U ∈ unitary (H →ₗ[ℂ] H)) (hV : V ∈ unitary (H →ₗ[ℂ] H)) : hsNorm (U - V) ≤ 2 := by
  rcases subsingleton_or_nontrivial H with hsub | hnt
  · simp [Subsingleton.elim (U - V) (0 : H →ₗ[ℂ] H)]
  · linarith [hsNorm_sub_le U V, hsNorm_of_mem_unitary hU, hsNorm_of_mem_unitary hV]

/-- Left operator-norm domination $\|A X\|_{\mathrm{HS}} \le \|A\| \|X\|_{\mathrm{HS}}$. -/
theorem hsNorm_mul_le_opNorm_mul (A X : H →ₗ[ℂ] H) :
    hsNorm (A * X) ≤ ‖A.toContinuousLinearMap‖ * hsNorm X := by
  let b := stdOrthonormalBasis ℂ H
  have hsq : hsNorm (A * X) ^ 2 ≤ (‖A.toContinuousLinearMap‖ * hsNorm X) ^ 2 := by
    rw [mul_pow, hsNorm_sq_eq_sum_norm_apply_sq b (A * X), hsNorm_sq_eq_sum_norm_apply_sq b X,
      ← mul_left_comm]
    have hinv : (0 : ℝ) ≤ (Fintype.card (Fin (Module.finrank ℂ H)) : ℝ)⁻¹ := by positivity
    refine mul_le_mul_of_nonneg_left ?_ hinv
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (A.toContinuousLinearMap.le_opNorm (X (b i))) 2
  exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg _) (hsNorm_nonneg _))
/-- Right operator-norm domination $\|X B\|_{\mathrm{HS}} \le \|X\|_{\mathrm{HS}} \|B\|$. -/
theorem hsNorm_mul_le_mul_opNorm (X B : H →ₗ[ℂ] H) :
    hsNorm (X * B) ≤ hsNorm X * ‖B.toContinuousLinearMap‖ := by
  have := FiniteDimensional.completeSpace ℂ H
  have hnorm : ‖(adjoint B).toContinuousLinearMap‖ = ‖B.toContinuousLinearMap‖ := by
    rw [adjoint_toContinuousLinearMap]; exact ContinuousLinearMap.adjoint.norm_map _
  calc
    hsNorm (X * B) = hsNorm (adjoint B * adjoint X) := by
      rw [← hsNorm_adjoint (X * B), adjoint_mul_eq]
    _ ≤ ‖(adjoint B).toContinuousLinearMap‖ * hsNorm (adjoint X) :=
      hsNorm_mul_le_opNorm_mul (adjoint B) (adjoint X)
    _ = hsNorm X * ‖B.toContinuousLinearMap‖ := by rw [hnorm, hsNorm_adjoint, mul_comm]

/-- Every unitary operator $U \in U(H)$ is a contraction ($\|U\| \le 1$). -/
theorem norm_toContinuousLinearMap_le_one_of_mem_unitary {U : H →ₗ[ℂ] H}
    (hU : U ∈ unitary (H →ₗ[ℂ] H)) : ‖U.toContinuousLinearMap‖ ≤ 1 :=
  U.toContinuousLinearMap.opNorm_le_bound zero_le_one fun x ↦ by
    simpa [one_mul] using (norm_apply_of_mem_unitary hU x).le
/-- Every self-adjoint projection $P$ on $H$ is a contraction ($\|P\| \le 1$). -/
theorem norm_toContinuousLinearMap_le_one_of_isStarProjection {P : H →ₗ[ℂ] H}
    (hP : IsStarProjection P) : ‖P.toContinuousLinearMap‖ ≤ 1 := by
  refine P.toContinuousLinearMap.opNorm_le_bound zero_le_one fun x ↦ ?_
  have hPx : ⟪P x, P x⟫_ℂ = ⟪x, P x⟫_ℂ := by
    rw [← adjoint_inner_right, show adjoint P (P x) = (star P * P) x from rfl,
      hP.isSelfAdjoint.star_eq, hP.isIdempotentElem.eq]
  have hle : ‖P x‖ * ‖P x‖ ≤ 1 * ‖x‖ * ‖P x‖ := by
    rw [← sq, @InnerProductSpace.norm_sq_eq_re_inner ℂ H, hPx, one_mul]
    exact re_inner_le_norm x (P x)
  rcases (norm_nonneg (P x)).eq_or_lt with h0 | hpos
  · simp [← h0, norm_nonneg x]
  · exact le_of_mul_le_mul_right hle hpos
/-- Left contraction $\|P X\|_{\mathrm{HS}} \le \|X\|_{\mathrm{HS}}$ under a projection $P$. -/
theorem hsNorm_mul_left_le_of_isStarProjection {P : H →ₗ[ℂ] H} (hP : IsStarProjection P)
    (X : H →ₗ[ℂ] H) : hsNorm (P * X) ≤ hsNorm X := by
  nlinarith [hsNorm_mul_le_opNorm_mul P X,
    norm_toContinuousLinearMap_le_one_of_isStarProjection hP, hsNorm_nonneg X]
/-- Right contraction $\|X P\|_{\mathrm{HS}} \le \|X\|_{\mathrm{HS}}$ under a projection $P$. -/
theorem hsNorm_mul_right_le_of_isStarProjection {P : H →ₗ[ℂ] H} (hP : IsStarProjection P)
    (X : H →ₗ[ℂ] H) : hsNorm (X * P) ≤ hsNorm X := by
  nlinarith [hsNorm_mul_le_mul_opNorm X P,
    norm_toContinuousLinearMap_le_one_of_isStarProjection hP, hsNorm_nonneg X]
/-- Two-sided projection compression contraction for `LinearMap.hsNorm`. -/
theorem hsNorm_mul_mul_le_of_isStarProjection {P Q : H →ₗ[ℂ] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (X : H →ₗ[ℂ] H) :
    hsNorm (P * X * Q) ≤ hsNorm X :=
  (hsNorm_mul_right_le_of_isStarProjection hQ (P * X)).trans
    (hsNorm_mul_left_le_of_isStarProjection hP X)
/-- For a self-adjoint projection $P$, $\|P\|_{\mathrm{HS}}^2 = \mathrm{Re}\,\mathrm{tr}(P)$. -/
theorem hsNorm_sq_of_isStarProjection {P : H →ₗ[ℂ] H} (hP : IsStarProjection P) :
    hsNorm P ^ 2 = (normTrace P).re := by
  have hadj : adjoint P = P := hP.isSelfAdjoint.star_eq
  rw [hsNorm_sq, hadj, hP.isIdempotentElem.eq]
/-- If $P$ and $Q$ are self-adjoint projections with $P Q = P$, then $Q - P$ is a self-adjoint
projection. -/
theorem isStarProjection_sub_of_mul_eq {P Q : H →ₗ[ℂ] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hPQ : P * Q = P) :
    IsStarProjection (Q - P) := by
  have hQP : Q * P = P := by
    have h := congr_arg star hPQ
    rwa [star_mul, hQ.isSelfAdjoint.star_eq, hP.isSelfAdjoint.star_eq] at h
  rw [isStarProjection_iff]
  refine ⟨?_, hQ.isSelfAdjoint.sub hP.isSelfAdjoint⟩
  rw [IsIdempotentElem, mul_sub, sub_mul, sub_mul, hQ.isIdempotentElem.eq, hQP, hPQ,
    hP.isIdempotentElem.eq]; abel
/-- If $P$ and $Q$ are self-adjoint projections with $P Q = P$, then
$\|Q - P\|_{\mathrm{HS}}^2 = \mathrm{Re}\,\mathrm{tr}(Q) - \mathrm{Re}\,\mathrm{tr}(P)$. -/
theorem hsNorm_sub_sq_of_isStarProjection_mul_eq {P Q : H →ₗ[ℂ] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hPQ : P * Q = P) :
    hsNorm (Q - P) ^ 2 = (normTrace Q).re - (normTrace P).re := by
  rw [hsNorm_sq_of_isStarProjection (isStarProjection_sub_of_mul_eq hP hQ hPQ), normTrace_sub,
    Complex.sub_re]

/-- A finite sum of pairwise orthogonal self-adjoint projections is a self-adjoint projection. -/
theorem isStarProjection_sum {ι : Type*} (s : Finset ι) {P : ι → (H →ₗ[ℂ] H)}
    (hP : ∀ i ∈ s, IsStarProjection (P i))
    (horth : (s : Set ι).Pairwise fun i j ↦ P i * P j = 0) :
    IsStarProjection (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (hP a (Finset.mem_insert_self a s)).add
      (ih (fun i hi ↦ hP i (Finset.mem_insert_of_mem hi))
        (horth.mono fun _ hx ↦ Finset.mem_insert_of_mem hx)) ?_
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun b hb ↦
      horth (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hb) (fun hab ↦ ha (hab ▸ hb))
/-- Left-projected orthogonal Pythagoras identity:
$\|\sum_{i \in s} P_i X_i\|_{\mathrm{HS}}^2 = \sum_{i \in s} \|P_i X_i\|_{\mathrm{HS}}^2$. -/
theorem hsNorm_sum_mul_left_sq {ι : Type*} (s : Finset ι) {P : ι → (H →ₗ[ℂ] H)}
    (hP : ∀ i ∈ s, IsStarProjection (P i))
    (horth : (s : Set ι).Pairwise fun i j ↦ P i * P j = 0) (X : ι → (H →ₗ[ℂ] H)) :
    hsNorm (∑ i ∈ s, P i * X i) ^ 2 = ∑ i ∈ s, hsNorm (P i * X i) ^ 2 := by
  classical
  have hprod : adjoint (∑ i ∈ s, P i * X i) * (∑ j ∈ s, P j * X j) =
      ∑ i ∈ s, adjoint (P i * X i) * (P i * X i) := by
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · intro j hj hji
      have hadj : adjoint (P i) = P i := (hP i hi).isSelfAdjoint.star_eq
      rw [adjoint_mul_eq, hadj, mul_assoc, ← mul_assoc (P i) (P j) (X j), horth hi hj hji.symm,
        zero_mul, mul_zero]
    · exact fun hi' ↦ absurd hi hi'
  simp_rw [hsNorm_sq]; rw [hprod, normTrace_sum, Complex.re_sum]
/-- Right-projected orthogonal Pythagoras identity:
$\|\sum_{i \in s} X_i P_i\|_{\mathrm{HS}}^2 = \sum_{i \in s} \|X_i P_i\|_{\mathrm{HS}}^2$. -/
theorem hsNorm_sum_mul_right_sq {ι : Type*} (s : Finset ι) {P : ι → (H →ₗ[ℂ] H)}
    (hP : ∀ i ∈ s, IsStarProjection (P i))
    (horth : (s : Set ι).Pairwise fun i j ↦ P i * P j = 0) (X : ι → (H →ₗ[ℂ] H)) :
    hsNorm (∑ i ∈ s, X i * P i) ^ 2 = ∑ i ∈ s, hsNorm (X i * P i) ^ 2 := by
  have hadj_sum : adjoint (∑ i ∈ s, X i * P i) = ∑ i ∈ s, P i * adjoint (X i) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hadjP : adjoint (P i) = P i := (hP i hi).isSelfAdjoint.star_eq
    rw [adjoint_mul_eq, hadjP]
  rw [← hsNorm_adjoint (∑ i ∈ s, X i * P i), hadj_sum,
    hsNorm_sum_mul_left_sq s hP horth (fun i ↦ adjoint (X i))]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hadjP : adjoint (P i) = P i := (hP i hi).isSelfAdjoint.star_eq
  rw [← hsNorm_adjoint (X i * P i), adjoint_mul_eq, hadjP]
/-- Orthogonal Pythagoras under left multiplication by $\sum_{i \in s} P_i$. -/
theorem hsNorm_sum_proj_mul_sq {ι : Type*} (s : Finset ι) {P : ι → (H →ₗ[ℂ] H)}
    (hP : ∀ i ∈ s, IsStarProjection (P i))
    (horth : (s : Set ι).Pairwise fun i j ↦ P i * P j = 0) (X : H →ₗ[ℂ] H) :
    hsNorm ((∑ i ∈ s, P i) * X) ^ 2 = ∑ i ∈ s, hsNorm (P i * X) ^ 2 := by
  rw [Finset.sum_mul]; exact hsNorm_sum_mul_left_sq s hP horth (fun _ ↦ X)
/-- Orthogonal Pythagoras under right multiplication by $\sum_{i \in s} P_i$. -/
theorem hsNorm_mul_sum_proj_sq {ι : Type*} (s : Finset ι) {P : ι → (H →ₗ[ℂ] H)}
    (hP : ∀ i ∈ s, IsStarProjection (P i))
    (horth : (s : Set ι).Pairwise fun i j ↦ P i * P j = 0) (X : H →ₗ[ℂ] H) :
    hsNorm (X * ∑ i ∈ s, P i) ^ 2 = ∑ i ∈ s, hsNorm (X * P i) ^ 2 := by
  rw [Finset.mul_sum]; exact hsNorm_sum_mul_right_sq s hP horth (fun _ ↦ X)
/-- Two-sided block Pythagoras identity for orthogonal projection resolutions of the identity
$\sum_{i \in s} P_i = 1$ and $\sum_{j \in t} Q_j = 1$. -/
theorem hsNorm_sq_eq_sum_sum_block {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    {P : ι → (H →ₗ[ℂ] H)} {Q : κ → (H →ₗ[ℂ] H)}
    (hP : ∀ i ∈ s, IsStarProjection (P i)) (hP_orth : (s : Set ι).Pairwise fun i j ↦ P i * P j = 0)
    (hP_sum : ∑ i ∈ s, P i = 1) (hQ : ∀ j ∈ t, IsStarProjection (Q j))
    (hQ_orth : (t : Set κ).Pairwise fun i j ↦ Q i * Q j = 0) (hQ_sum : ∑ j ∈ t, Q j = 1)
    (X : H →ₗ[ℂ] H) : hsNorm X ^ 2 = ∑ i ∈ s, ∑ j ∈ t, hsNorm (P i * X * Q j) ^ 2 := by
  calc
    hsNorm X ^ 2 = hsNorm ((∑ i ∈ s, P i) * X) ^ 2 := by rw [hP_sum, one_mul]
    _ = ∑ i ∈ s, hsNorm (P i * X) ^ 2 := hsNorm_sum_proj_mul_sq s hP hP_orth X
    _ = ∑ i ∈ s, hsNorm ((P i * X) * ∑ j ∈ t, Q j) ^ 2 := by simp [hQ_sum]
    _ = ∑ i ∈ s, ∑ j ∈ t, hsNorm (P i * X * Q j) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ hsNorm_mul_sum_proj_sq t hQ hQ_orth (P i * X)

/-- Product perturbation bound $\|A B - A' B'\|_{\mathrm{HS}} \le \|A - A'\|_{\mathrm{HS}} +
\|B - B'\|_{\mathrm{HS}}$ when $\|A'\| \le 1$ and $\|B\| \le 1$. -/
theorem hsNorm_mul_sub_mul_le {A A' B B' : H →ₗ[ℂ] H}
    (hA' : ‖A'.toContinuousLinearMap‖ ≤ 1) (hB : ‖B.toContinuousLinearMap‖ ≤ 1) :
    hsNorm (A * B - A' * B') ≤ hsNorm (A - A') + hsNorm (B - B') := by
  have hdecomp : A * B - A' * B' = (A - A') * B + A' * (B - B') := by rw [sub_mul, mul_sub]; abel
  rw [hdecomp]
  nlinarith [hsNorm_add_le ((A - A') * B) (A' * (B - B')),
    hsNorm_mul_le_mul_opNorm (A - A') B, hsNorm_mul_le_opNorm_mul A' (B - B'),
    hsNorm_nonneg (A - A'), hsNorm_nonneg (B - B')]
/-- Commutator perturbation bound
$\|[A, B] - [A', B']\|_{\mathrm{HS}} \le 2 \|A - A'\|_{\mathrm{HS}} + 2 \|B - B'\|_{\mathrm{HS}}$
for contractions $A, A', B, B'$ on $H$. -/
theorem hsNorm_lie_sub_lie_le {A A' B B' : H →ₗ[ℂ] H}
    (hA : ‖A.toContinuousLinearMap‖ ≤ 1) (hA' : ‖A'.toContinuousLinearMap‖ ≤ 1)
    (hB : ‖B.toContinuousLinearMap‖ ≤ 1) (hB' : ‖B'.toContinuousLinearMap‖ ≤ 1) :
    hsNorm (⁅A, B⁆ - ⁅A', B'⁆) ≤ 2 * hsNorm (A - A') + 2 * hsNorm (B - B') := by
  have hlie : ⁅A, B⁆ - ⁅A', B'⁆ = (A * B - A' * B') - (B * A - B' * A') := by
    simp only [Ring.lie_def]; abel
  rw [hlie]
  linarith [hsNorm_sub_le (A * B - A' * B') (B * A - B' * A'),
    hsNorm_mul_sub_mul_le hA' hB (A := A) (B' := B'),
    hsNorm_mul_sub_mul_le hB' hA (A := B) (B' := A')]

private lemma proj_compl_sandwich {P Q : H →ₗ[ℂ] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    0 ≤ (normTrace (P * (1 - Q) * P)).re ∧
      normTrace (P * (1 - Q) * P) = normTrace P - normTrace (P * Q) := by
  have h1Q : IsStarProjection (1 - Q) := isStarProjection_one_sub hQ
  have hadjP : adjoint P = P := hP.isSelfAdjoint.star_eq
  have hadj1Q : adjoint (1 - Q) = 1 - Q := h1Q.isSelfAdjoint.star_eq
  have heq : P * (1 - Q) * P = adjoint ((1 - Q) * P) ∘ₗ ((1 - Q) * P) := by
    rw [← Module.End.mul_eq_comp, adjoint_mul_eq, hadjP, hadj1Q, ← mul_assoc,
      mul_assoc P (1 - Q) (1 - Q), h1Q.isIdempotentElem.eq]
  refine ⟨re_normTrace_nonneg_of_isPositive (heq ▸ isPositive_adjoint_comp_self _), ?_⟩
  rw [normTrace_mul_comm (P * (1 - Q)) P, ← mul_assoc, hP.isIdempotentElem.eq, mul_sub, mul_one,
    normTrace_sub]

/-- For any two self-adjoint projections $P, Q$ on $H$,
$|\mathrm{Re}\,\mathrm{tr}(P) - \mathrm{Re}\,\mathrm{tr}(Q)| \le \|P - Q\|_{\mathrm{HS}}^2$. -/
theorem abs_re_normTrace_sub_le_hsNorm_sq {P Q : H →ₗ[ℂ] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    |(normTrace P).re - (normTrace Q).re| ≤ hsNorm (P - Q) ^ 2 := by
  obtain ⟨ha, htrA⟩ := proj_compl_sandwich hP hQ
  obtain ⟨hb, htrB⟩ := proj_compl_sandwich hQ hP
  rw [normTrace_mul_comm Q P] at htrB
  have hadjP : adjoint P = P := hP.isSelfAdjoint.star_eq
  have hadjQ : adjoint Q = Q := hQ.isSelfAdjoint.star_eq
  have hhs : normTrace (adjoint (P - Q) * (P - Q)) =
      normTrace (P * (1 - Q) * P) + normTrace (Q * (1 - P) * Q) := by
    have hexp : adjoint (P - Q) * (P - Q) = P - P * Q - Q * P + Q := by
      rw [map_sub, hadjP, hadjQ, sub_mul, mul_sub, mul_sub, hP.isIdempotentElem.eq,
        hQ.isIdempotentElem.eq]; abel
    rw [hexp, normTrace_add, normTrace_sub, normTrace_sub, normTrace_mul_comm Q P, htrA, htrB]; ring
  have hsub : (normTrace P).re - (normTrace Q).re =
      (normTrace (P * (1 - Q) * P)).re - (normTrace (Q * (1 - P) * Q)).re := by
    simpa using congr_arg Complex.re (show normTrace P - normTrace Q =
      normTrace (P * (1 - Q) * P) - normTrace (Q * (1 - P) * Q) by rw [htrA, htrB]; ring)
  rw [hsub, hsNorm_sq, hhs, Complex.add_re, abs_le]
  exact ⟨by linarith, by linarith⟩
/-- Complex-norm form $\|\mathrm{tr}(P) - \mathrm{tr}(Q)\| \le \|P - Q\|_{\mathrm{HS}}^2$ for
self-adjoint projections $P, Q$ on $H$. -/
theorem norm_normTrace_sub_le_hsNorm_sq {P Q : H →ₗ[ℂ] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    ‖normTrace P - normTrace Q‖ ≤ hsNorm (P - Q) ^ 2 := by
  have hP0 : ((normTrace P).re : ℂ) = normTrace P := by
    simpa [im_normTrace_eq_zero_of_isStarProjection hP] using Complex.re_add_im (normTrace P)
  have hQ0 : ((normTrace Q).re : ℂ) = normTrace Q := by
    simpa [im_normTrace_eq_zero_of_isStarProjection hQ] using Complex.re_add_im (normTrace Q)
  have hre : (((normTrace P).re - (normTrace Q).re : ℝ) : ℂ) = normTrace P - normTrace Q := by
    rw [Complex.ofReal_sub, hP0, hQ0]
  rw [← hre, Complex.norm_real, Real.norm_eq_abs]
  exact abs_re_normTrace_sub_le_hsNorm_sq hP hQ

/-- Disjointly grouped sum bound for pairwise orthogonal projection families:
$\sum_{i \in \iota} \|\sum_{x \in b_i} P_x - \sum_{x \in b_i} Q_x\|_{\mathrm{HS}}^2 \le
4 \sum_{x \in \mathcal{X}} \|P_x - Q_x\|_{\mathrm{HS}}^2$. -/
theorem sum_hsNorm_sq_sum_sub_le {𝒳 ι : Type*} [Fintype 𝒳] [Fintype ι]
    {P Q : 𝒳 → (H →ₗ[ℂ] H)} {b : ι → Finset 𝒳} (hP : ∀ x, IsStarProjection (P x))
    (hP_orth : Pairwise fun x y ↦ P x * P y = 0) (hQ : ∀ x, IsStarProjection (Q x))
    (hQ_orth : Pairwise fun x y ↦ Q x * Q y = 0)
    (hb : Pairwise fun i j ↦ Disjoint (b i) (b j)) :
    ∑ i : ι, hsNorm (∑ x ∈ b i, P x - ∑ x ∈ b i, Q x) ^ 2 ≤
      4 * ∑ x : 𝒳, hsNorm (P x - Q x) ^ 2 := by
  classical
  have hterm (i : ι) :
      hsNorm (∑ x ∈ b i, P x - ∑ x ∈ b i, Q x) ^ 2 ≤ 4 * ∑ x ∈ b i, hsNorm (P x - Q x) ^ 2 := by
    have hsplit : ∑ x ∈ b i, P x - ∑ x ∈ b i, Q x =
        (∑ x ∈ b i, P x * (P x - Q x)) + ∑ x ∈ b i, (P x - Q x) * Q x := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [mul_sub, sub_mul, (hP x).isIdempotentElem.eq, (hQ x).isIdempotentElem.eq]; abel
    have htri := pow_le_pow_left₀ (hsNorm_nonneg _)
      (hsNorm_add_le (∑ x ∈ b i, P x * (P x - Q x)) (∑ x ∈ b i, (P x - Q x) * Q x)) 2
    have hpythP := hsNorm_sum_mul_left_sq (b i) (fun x _ ↦ hP x) (fun _ _ _ _ hne ↦ hP_orth hne)
      (fun x ↦ P x - Q x)
    have hpythQ := hsNorm_sum_mul_right_sq (b i) (fun x _ ↦ hQ x) (fun _ _ _ _ hne ↦ hQ_orth hne)
      (fun x ↦ P x - Q x)
    have hleP : ∑ x ∈ b i, hsNorm (P x * (P x - Q x)) ^ 2 ≤ ∑ x ∈ b i, hsNorm (P x - Q x) ^ 2 :=
      Finset.sum_le_sum fun x _ ↦ pow_le_pow_left₀ (hsNorm_nonneg _)
        (hsNorm_mul_left_le_of_isStarProjection (hP x) _) 2
    have hleQ : ∑ x ∈ b i, hsNorm ((P x - Q x) * Q x) ^ 2 ≤ ∑ x ∈ b i, hsNorm (P x - Q x) ^ 2 :=
      Finset.sum_le_sum fun x _ ↦ pow_le_pow_left₀ (hsNorm_nonneg _)
        (hsNorm_mul_right_le_of_isStarProjection (hQ x) _) 2
    rw [hsplit]
    nlinarith [sq_nonneg (hsNorm (∑ x ∈ b i, P x * (P x - Q x)) -
      hsNorm (∑ x ∈ b i, (P x - Q x) * Q x))]
  calc
    ∑ i : ι, hsNorm (∑ x ∈ b i, P x - ∑ x ∈ b i, Q x) ^ 2
      ≤ ∑ i : ι, 4 * ∑ x ∈ b i, hsNorm (P x - Q x) ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = 4 * ∑ x ∈ Finset.univ.biUnion b, hsNorm (P x - Q x) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_biUnion (fun _ _ _ _ hij ↦ hb hij)]
    _ ≤ 4 * ∑ x : 𝒳, hsNorm (P x - Q x) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _)
          (by positivity)

end FiniteDimensional

end LinearMap

end LinearMapHilbertSchmidt

section MatrixHilbertSchmidt

open scoped InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator

namespace Matrix

open _root_.Matrix
open scoped _root_.Matrix

variable {d : ℕ}

/-- Normalized trace $\mathrm{tr}(A) = d^{-1}\,\mathrm{Tr}(A)$ of a $d \times d$ complex matrix. -/
noncomputable def normTrace (A : Matrix (Fin d) (Fin d) ℂ) : ℂ := (d : ℂ)⁻¹ * Matrix.trace A
/-- Unfolding identity for `Matrix.normTrace`. -/
lemma normTrace_def (A : Matrix (Fin d) (Fin d) ℂ) : normTrace A = (d : ℂ)⁻¹ * Matrix.trace A := rfl
/-- Normalized Hilbert–Schmidt norm $\|A\|_{\mathrm{HS}} = \sqrt{\mathrm{Re}\,\mathrm{tr}(A^* A)}$
of a $d \times d$ complex matrix $A$. -/
noncomputable def hsNorm (A : Matrix (Fin d) (Fin d) ℂ) : ℝ := Real.sqrt (normTrace (Aᴴ * A)).re
/-- Unfolding identity for `Matrix.hsNorm`. -/
lemma hsNorm_def (A : Matrix (Fin d) (Fin d) ℂ) : hsNorm A = Real.sqrt (normTrace (Aᴴ * A)).re :=
  rfl

end Matrix

section BridgeNormTrace

variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- In any `Fin d`-indexed orthonormal basis `b`, `Matrix.normTrace` of `LinearMap.toMatrix` equals
`LinearMap.normTrace`. -/
@[simp, grind =]
theorem LinearMap.normTrace_toMatrix (b : OrthonormalBasis (Fin d) ℂ H) (A : H →ₗ[ℂ] H) :
    Matrix.normTrace (LinearMap.toMatrix b.toBasis b.toBasis A) = LinearMap.normTrace A := by
  have hdim : Module.finrank ℂ H = d := by simpa using Module.finrank_eq_card_basis b.toBasis
  rw [Matrix.normTrace_def, LinearMap.normTrace_def, hdim,
    ← LinearMap.trace_eq_matrix_trace ℂ b.toBasis A]
/-- In any `Fin d`-indexed orthonormal basis `b`, `LinearMap.normTrace` of `Matrix.toLin` equals
`Matrix.normTrace`. -/
@[simp, grind =]
theorem Matrix.normTrace_toLin (b : OrthonormalBasis (Fin d) ℂ H) (A : Matrix (Fin d) (Fin d) ℂ) :
    LinearMap.normTrace (Matrix.toLin b.toBasis b.toBasis A) = Matrix.normTrace A := by
  rw [← LinearMap.normTrace_toMatrix b (Matrix.toLin b.toBasis b.toBasis A),
    LinearMap.toMatrix_toLin]
/-- On `EuclideanSpace ℂ (Fin d)`, `LinearMap.normTrace` of `Matrix.toEuclideanLin A` equals
`Matrix.normTrace A`. -/
@[grind =]
theorem Matrix.normTrace_toEuclideanLin (A : Matrix (Fin d) (Fin d) ℂ) :
    LinearMap.normTrace (Matrix.toEuclideanLin A) = Matrix.normTrace A :=
  Matrix.normTrace_toLin (EuclideanSpace.basisFun (Fin d) ℂ) A

end BridgeNormTrace

section BridgeHsNorm

variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- In any `Fin d`-indexed orthonormal basis `b`, `Matrix.hsNorm` of `LinearMap.toMatrix` equals
`LinearMap.hsNorm`. -/
@[simp, grind =]
theorem LinearMap.hsNorm_toMatrix (b : OrthonormalBasis (Fin d) ℂ H) (A : H →ₗ[ℂ] H) :
    Matrix.hsNorm (LinearMap.toMatrix b.toBasis b.toBasis A) = LinearMap.hsNorm A := by
  rw [Matrix.hsNorm_def, LinearMap.hsNorm_def, ← LinearMap.toMatrix_adjoint b b A,
    ← LinearMap.toMatrix_mul b.toBasis, LinearMap.normTrace_toMatrix b]
/-- In any `Fin d`-indexed orthonormal basis `b`, `LinearMap.hsNorm` of `Matrix.toLin` equals
`Matrix.hsNorm`. -/
@[simp, grind =]
theorem Matrix.hsNorm_toLin (b : OrthonormalBasis (Fin d) ℂ H) (A : Matrix (Fin d) (Fin d) ℂ) :
    LinearMap.hsNorm (Matrix.toLin b.toBasis b.toBasis A) = Matrix.hsNorm A := by
  rw [← LinearMap.hsNorm_toMatrix b (Matrix.toLin b.toBasis b.toBasis A), LinearMap.toMatrix_toLin]
/-- On `EuclideanSpace ℂ (Fin d)`, `LinearMap.hsNorm` of `Matrix.toEuclideanLin A` equals
`Matrix.hsNorm A`. -/
@[grind =]
theorem Matrix.hsNorm_toEuclideanLin (A : Matrix (Fin d) (Fin d) ℂ) :
    LinearMap.hsNorm (Matrix.toEuclideanLin A) = Matrix.hsNorm A :=
  Matrix.hsNorm_toLin (EuclideanSpace.basisFun (Fin d) ℂ) A

end BridgeHsNorm

namespace Matrix

open _root_.Matrix
open scoped _root_.Matrix

variable {d : ℕ}

private lemma toEuclideanLin_mul_same (A B : Matrix (Fin d) (Fin d) ℂ) :
    Matrix.toEuclideanLin (A * B) = Matrix.toEuclideanLin A * Matrix.toEuclideanLin B := by
  change Matrix.toLin (EuclideanSpace.basisFun (Fin d) ℂ).toBasis
      (EuclideanSpace.basisFun (Fin d) ℂ).toBasis (A * B) = _
  rw [Matrix.toLin_mul (v₂ := (EuclideanSpace.basisFun (Fin d) ℂ).toBasis)]; rfl

private lemma toEuclideanLin_one_eq :
    Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℂ) =
      (1 : EuclideanSpace ℂ (Fin d) →ₗ[ℂ] EuclideanSpace ℂ (Fin d)) := by
  change Matrix.toLin (EuclideanSpace.basisFun (Fin d) ℂ).toBasis
      (EuclideanSpace.basisFun (Fin d) ℂ).toBasis 1 = _
  rw [Matrix.toLin_one, Module.End.one_eq_id]

private lemma toEuclideanLin_mem_unitary {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ unitary (Matrix (Fin d) (Fin d) ℂ)) :
    Matrix.toEuclideanLin U ∈
      unitary (EuclideanSpace ℂ (Fin d) →ₗ[ℂ] EuclideanSpace ℂ (Fin d)) := by
  rw [Unitary.mem_iff] at hU ⊢
  exact ⟨by rw [LinearMap.star_eq_adjoint, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      ← toEuclideanLin_mul_same, ← Matrix.star_eq_conjTranspose, hU.1, toEuclideanLin_one_eq],
    by rw [LinearMap.star_eq_adjoint, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      ← toEuclideanLin_mul_same, ← Matrix.star_eq_conjTranspose, hU.2, toEuclideanLin_one_eq]⟩

private lemma isStarProjection_toEuclideanLin {P : Matrix (Fin d) (Fin d) ℂ}
    (hP : IsStarProjection P) : IsStarProjection (Matrix.toEuclideanLin P) := by
  rw [isStarProjection_iff, IsIdempotentElem, IsSelfAdjoint, LinearMap.star_eq_adjoint,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← toEuclideanLin_mul_same]
  exact ⟨congr_arg Matrix.toEuclideanLin hP.isIdempotentElem.eq,
    congr_arg Matrix.toEuclideanLin hP.isSelfAdjoint.star_eq⟩

/-- The normalized trace of the zero matrix vanishes. -/
@[simp, grind =] lemma normTrace_zero : normTrace (0 : Matrix (Fin d) (Fin d) ℂ) = 0 := by
  simp [normTrace_def]
/-- Additivity of `Matrix.normTrace`. -/
@[simp, grind =] lemma normTrace_add (A B : Matrix (Fin d) (Fin d) ℂ) :
    normTrace (A + B) = normTrace A + normTrace B := by simp [normTrace_def, mul_add]
/-- Subtraction preservation of `Matrix.normTrace`. -/
@[simp, grind =] lemma normTrace_sub (A B : Matrix (Fin d) (Fin d) ℂ) :
    normTrace (A - B) = normTrace A - normTrace B := by simp [normTrace_def, mul_sub]
/-- Negation preservation of `Matrix.normTrace`. -/
@[simp, grind =] lemma normTrace_neg (A : Matrix (Fin d) (Fin d) ℂ) :
    normTrace (-A) = -normTrace A := by simp [normTrace_def]
/-- Complex-linearity of `Matrix.normTrace` under scalar multiplication. -/
@[simp, grind =] lemma normTrace_smul (c : ℂ) (A : Matrix (Fin d) (Fin d) ℂ) :
    normTrace (c • A) = c * normTrace A := by simp [normTrace_def, mul_left_comm]
/-- Finite-sum linearity of `Matrix.normTrace`. -/
@[simp, grind =] lemma normTrace_sum {ι : Type*} (s : Finset ι) (A : ι → Matrix (Fin d) (Fin d) ℂ) :
    normTrace (∑ i ∈ s, A i) = ∑ i ∈ s, normTrace (A i) := by simp [normTrace_def, Finset.mul_sum]
/-- When $d \ne 0$, the $d \times d$ identity matrix has normalized trace $1$. -/
@[simp, grind =] lemma normTrace_one [NeZero d] : normTrace (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d); simp [normTrace_def, hd]
/-- The normalized trace of the conjugate transpose equals the conjugate of `Matrix.normTrace`. -/
@[simp, grind =] lemma normTrace_conjTranspose (A : Matrix (Fin d) (Fin d) ℂ) :
    normTrace Aᴴ = star (normTrace A) := by
  rw [← normTrace_toEuclideanLin, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.normTrace_adjoint, normTrace_toEuclideanLin]
/-- Cyclic traciality $\mathrm{tr}(A B) = \mathrm{tr}(B A)$ of `Matrix.normTrace`. -/
theorem normTrace_mul_comm (A B : Matrix (Fin d) (Fin d) ℂ) :
    normTrace (A * B) = normTrace (B * A) := by
  rw [normTrace_def, normTrace_def, Matrix.trace_mul_comm]
/-- Unitary conjugation invariance $\mathrm{tr}(U^* A U) = \mathrm{tr}(A)$ for matrices. -/
theorem normTrace_star_mul_mul_of_mem_unitary {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ unitary (Matrix (Fin d) (Fin d) ℂ)) (A : Matrix (Fin d) (Fin d) ℂ) :
    normTrace (star U * A * U) = normTrace A := by
  rw [normTrace_mul_comm, ← mul_assoc, Unitary.mul_star_self_of_mem hU, one_mul]
/-- Unitary conjugation invariance $\mathrm{tr}(U A U^*) = \mathrm{tr}(A)$ for matrices. -/
theorem normTrace_mul_mul_star_of_mem_unitary {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ unitary (Matrix (Fin d) (Fin d) ℂ)) (A : Matrix (Fin d) (Fin d) ℂ) :
    normTrace (U * A * star U) = normTrace A := by
  rw [normTrace_mul_comm, ← mul_assoc, Unitary.star_mul_self_of_mem hU, one_mul]
/-- Continuity of `Matrix.normTrace` in the entrywise matrix topology. -/
theorem continuous_normTrace : Continuous (normTrace (d := d)) := by
  unfold normTrace Matrix.trace Matrix.diag; fun_prop
/-- Real-part nonnegativity $\mathrm{Re}\,\mathrm{tr}(P) \ge 0$ for a projection matrix $P$. -/
lemma re_normTrace_nonneg_of_isStarProjection {P : Matrix (Fin d) (Fin d) ℂ}
    (hP : IsStarProjection P) : 0 ≤ (normTrace P).re := by
  rw [← normTrace_toEuclideanLin]
  exact LinearMap.re_normTrace_nonneg_of_isStarProjection (isStarProjection_toEuclideanLin hP)
/-- Imaginary-part vanishing $\mathrm{Im}\,\mathrm{tr}(P) = 0$ for a projection matrix $P$. -/
lemma im_normTrace_eq_zero_of_isStarProjection {P : Matrix (Fin d) (Fin d) ℂ}
    (hP : IsStarProjection P) : (normTrace P).im = 0 := by
  rw [← normTrace_toEuclideanLin]
  exact LinearMap.im_normTrace_eq_zero_of_isStarProjection (isStarProjection_toEuclideanLin hP)
/-- Upper bound $\mathrm{Re}\,\mathrm{tr}(P) \le 1$ for a self-adjoint projection matrix $P$. -/
lemma re_normTrace_le_one_of_isStarProjection {P : Matrix (Fin d) (Fin d) ℂ}
    (hP : IsStarProjection P) : (normTrace P).re ≤ 1 := by
  rw [← normTrace_toEuclideanLin]
  exact LinearMap.re_normTrace_le_one_of_isStarProjection (isStarProjection_toEuclideanLin hP)

/-- Entrywise expansion $\|A\|_{\mathrm{HS}}^2 = d^{-1} \sum_{i, j} \|A_{ij}\|^2$ for matrices. -/
theorem hsNorm_sq_eq_sum_sum_norm_sq (A : Matrix (Fin d) (Fin d) ℂ) :
    hsNorm A ^ 2 = (d : ℝ)⁻¹ * ∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ 2 := by
  let b := EuclideanSpace.basisFun (Fin d) ℂ
  rw [← hsNorm_toEuclideanLin A, LinearMap.hsNorm_sq_eq_sum_sum_norm_inner_sq b, Fintype.card_fin]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hentry : ⟪b i, Matrix.toEuclideanLin A (b j)⟫_ℂ = A i j := by
    rw [← LinearMap.toMatrixOrthonormal_apply_apply b (Matrix.toEuclideanLin A) i j]
    change LinearMap.toMatrix b.toBasis b.toBasis
      (Matrix.toLin b.toBasis b.toBasis A) i j = A i j
    rw [LinearMap.toMatrix_toLin]
  rw [hentry]

/-- Nonnegativity of `Matrix.hsNorm`. -/
lemma hsNorm_nonneg (A : Matrix (Fin d) (Fin d) ℂ) : 0 ≤ hsNorm A := Real.sqrt_nonneg _
/-- Squared normalized Hilbert–Schmidt norm of a matrix as $\mathrm{Re}\,\mathrm{tr}(A^* A)$. -/
lemma hsNorm_sq (A : Matrix (Fin d) (Fin d) ℂ) : hsNorm A ^ 2 = (normTrace (Aᴴ * A)).re := by
  rw [← hsNorm_toEuclideanLin, LinearMap.hsNorm_sq,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← toEuclideanLin_mul_same,
    normTrace_toEuclideanLin]
/-- The normalized Hilbert–Schmidt norm of the zero matrix vanishes. -/
@[simp, grind =] lemma hsNorm_zero : hsNorm (0 : Matrix (Fin d) (Fin d) ℂ) = 0 := by
  simp [hsNorm_def]
/-- Definite vanishing $\|A\|_{\mathrm{HS}} = 0 \iff A = 0$ of `Matrix.hsNorm`. -/
@[simp, grind =] lemma hsNorm_eq_zero_iff {A : Matrix (Fin d) (Fin d) ℂ} :
    hsNorm A = 0 ↔ A = 0 := by
  rw [← hsNorm_toEuclideanLin, LinearMap.hsNorm_eq_zero_iff, EmbeddingLike.map_eq_zero_iff]
/-- Negation invariance $\|-A\|_{\mathrm{HS}} = \|A\|_{\mathrm{HS}}$ for matrices. -/
@[simp, grind =] lemma hsNorm_neg (A : Matrix (Fin d) (Fin d) ℂ) : hsNorm (-A) = hsNorm A := by
  rw [← hsNorm_toEuclideanLin, map_neg, LinearMap.hsNorm_neg, hsNorm_toEuclideanLin]
/-- Homogeneity $\|c \cdot A\|_{\mathrm{HS}} = \|c\| \|A\|_{\mathrm{HS}}$ for matrices. -/
@[simp, grind =] lemma hsNorm_smul (c : ℂ) (A : Matrix (Fin d) (Fin d) ℂ) :
    hsNorm (c • A) = ‖c‖ * hsNorm A := by
  rw [← hsNorm_toEuclideanLin, map_smul, LinearMap.hsNorm_smul, hsNorm_toEuclideanLin]
/-- Conjugate-transpose invariance $\|A^*\|_{\mathrm{HS}} = \|A\|_{\mathrm{HS}}$ for matrices. -/
@[simp, grind =] lemma hsNorm_conjTranspose (A : Matrix (Fin d) (Fin d) ℂ) :
    hsNorm Aᴴ = hsNorm A := by
  rw [← hsNorm_toEuclideanLin, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.hsNorm_adjoint, hsNorm_toEuclideanLin]
/-- Triangle inequality for `Matrix.hsNorm`. -/
theorem hsNorm_add_le (A B : Matrix (Fin d) (Fin d) ℂ) : hsNorm (A + B) ≤ hsNorm A + hsNorm B := by
  rw [← hsNorm_toEuclideanLin, ← hsNorm_toEuclideanLin A, ← hsNorm_toEuclideanLin B, map_add]
  exact LinearMap.hsNorm_add_le _ _
/-- Difference subadditivity for `Matrix.hsNorm`. -/
theorem hsNorm_sub_le (A B : Matrix (Fin d) (Fin d) ℂ) : hsNorm (A - B) ≤ hsNorm A + hsNorm B := by
  rw [← hsNorm_toEuclideanLin, ← hsNorm_toEuclideanLin A, ← hsNorm_toEuclideanLin B, map_sub]
  exact LinearMap.hsNorm_sub_le _ _
/-- Reverse triangle inequality for `Matrix.hsNorm`. -/
theorem abs_hsNorm_sub_hsNorm_le (A B : Matrix (Fin d) (Fin d) ℂ) :
    |hsNorm A - hsNorm B| ≤ hsNorm (A - B) := by
  rw [← hsNorm_toEuclideanLin A, ← hsNorm_toEuclideanLin B, ← hsNorm_toEuclideanLin (A - B),
    map_sub]
  exact LinearMap.abs_hsNorm_sub_hsNorm_le _ _
/-- Finite-sum triangle inequality for `Matrix.hsNorm`. -/
theorem hsNorm_sum_le {ι : Type*} (s : Finset ι) (A : ι → Matrix (Fin d) (Fin d) ℂ) :
    hsNorm (∑ i ∈ s, A i) ≤ ∑ i ∈ s, hsNorm (A i) := by
  rw [← hsNorm_toEuclideanLin, map_sum]
  simpa [hsNorm_toEuclideanLin] using
    LinearMap.hsNorm_sum_le s (fun i ↦ Matrix.toEuclideanLin (A i))
/-- Semi-triangle inequality for `Matrix.hsNorm`. -/
theorem hsNorm_sum_sq_le {ι : Type*} (s : Finset ι) (A : ι → Matrix (Fin d) (Fin d) ℂ) :
    hsNorm (∑ i ∈ s, A i) ^ 2 ≤ s.card * ∑ i ∈ s, hsNorm (A i) ^ 2 := by
  rw [← hsNorm_toEuclideanLin, map_sum]
  simpa [hsNorm_toEuclideanLin] using
    LinearMap.hsNorm_sum_sq_le s (fun i ↦ Matrix.toEuclideanLin (A i))
/-- Continuity of `Matrix.hsNorm` in the entrywise matrix topology. -/
theorem continuous_hsNorm : Continuous (hsNorm (d := d)) :=
  Real.continuous_sqrt.comp (Complex.continuous_re.comp
    (continuous_normTrace.comp (continuous_star.mul continuous_id)))

/-- When $d \ne 0$, the $d \times d$ identity matrix has normalized Hilbert–Schmidt norm $1$. -/
@[simp, grind =] lemma hsNorm_one [NeZero d] : hsNorm (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  simp [hsNorm_def]
/-- Left unitary invariance $\|U A\|_{\mathrm{HS}} = \|A\|_{\mathrm{HS}}$ for $U \in U(d)$. -/
theorem hsNorm_mul_left_of_mem_unitary {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ unitary (Matrix (Fin d) (Fin d) ℂ)) (A : Matrix (Fin d) (Fin d) ℂ) :
    hsNorm (U * A) = hsNorm A := by
  rw [← hsNorm_toEuclideanLin, toEuclideanLin_mul_same,
    LinearMap.hsNorm_mul_left_of_mem_unitary (toEuclideanLin_mem_unitary hU),
    hsNorm_toEuclideanLin]
/-- Right unitary invariance $\|A U\|_{\mathrm{HS}} = \|A\|_{\mathrm{HS}}$ for $U \in U(d)$. -/
theorem hsNorm_mul_right_of_mem_unitary {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ unitary (Matrix (Fin d) (Fin d) ℂ)) (A : Matrix (Fin d) (Fin d) ℂ) :
    hsNorm (A * U) = hsNorm A := by
  rw [← hsNorm_toEuclideanLin, toEuclideanLin_mul_same,
    LinearMap.hsNorm_mul_right_of_mem_unitary (toEuclideanLin_mem_unitary hU),
    hsNorm_toEuclideanLin]
/-- When $d \ne 0$, every unitary $d \times d$ matrix has normalized Hilbert–Schmidt norm $1$. -/
theorem hsNorm_of_mem_unitary [NeZero d] {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ unitary (Matrix (Fin d) (Fin d) ℂ)) : hsNorm U = 1 := by
  simpa using hsNorm_mul_left_of_mem_unitary hU 1
/-- Any two unitary $d \times d$ matrices have normalized Hilbert–Schmidt distance at most $2$. -/
theorem hsNorm_sub_le_two_of_mem_unitary {U V : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ unitary (Matrix (Fin d) (Fin d) ℂ)) (hV : V ∈ unitary (Matrix (Fin d) (Fin d) ℂ)) :
    hsNorm (U - V) ≤ 2 := by
  rw [← hsNorm_toEuclideanLin, map_sub]
  exact LinearMap.hsNorm_sub_le_two_of_mem_unitary (toEuclideanLin_mem_unitary hU)
    (toEuclideanLin_mem_unitary hV)
/-- Left $\ell^2$-operator-norm domination $\|A X\|_{\mathrm{HS}} \le \|A\| \|X\|_{\mathrm{HS}}$. -/
theorem hsNorm_mul_le_opNorm_mul (A X : Matrix (Fin d) (Fin d) ℂ) :
    hsNorm (A * X) ≤ ‖A‖ * hsNorm X := by
  rw [← hsNorm_toEuclideanLin, ← hsNorm_toEuclideanLin X, toEuclideanLin_mul_same,
    Matrix.l2_opNorm_def]
  exact LinearMap.hsNorm_mul_le_opNorm_mul _ _
/-- Right $\ell^2$-operator-norm domination for `Matrix.hsNorm`. -/
theorem hsNorm_mul_le_mul_opNorm (X B : Matrix (Fin d) (Fin d) ℂ) :
    hsNorm (X * B) ≤ hsNorm X * ‖B‖ := by
  rw [← hsNorm_toEuclideanLin, ← hsNorm_toEuclideanLin X, toEuclideanLin_mul_same,
    Matrix.l2_opNorm_def]
  exact LinearMap.hsNorm_mul_le_mul_opNorm _ _
/-- Product perturbation bound for square matrices with $\|A'\| \le 1$ and $\|B\| \le 1$. -/
theorem hsNorm_mul_sub_mul_le {A A' B B' : Matrix (Fin d) (Fin d) ℂ}
    (hA' : ‖A'‖ ≤ 1) (hB : ‖B‖ ≤ 1) :
    hsNorm (A * B - A' * B') ≤ hsNorm (A - A') + hsNorm (B - B') := by
  rw [← hsNorm_toEuclideanLin, ← hsNorm_toEuclideanLin (A - A'),
    ← hsNorm_toEuclideanLin (B - B'), map_sub, map_sub, map_sub, toEuclideanLin_mul_same,
    toEuclideanLin_mul_same]
  exact LinearMap.hsNorm_mul_sub_mul_le hA' hB
/-- Commutator perturbation bound
$\|[A, B] - [A', B']\|_{\mathrm{HS}} \le 2 \|A - A'\|_{\mathrm{HS}} + 2 \|B - B'\|_{\mathrm{HS}}$
for matrix contractions $A, A', B, B'$ ($\|\cdot\| \le 1$ in the $\ell^2$ operator norm). -/
theorem hsNorm_lie_sub_lie_le {A A' B B' : Matrix (Fin d) (Fin d) ℂ}
    (hA : ‖A‖ ≤ 1) (hA' : ‖A'‖ ≤ 1) (hB : ‖B‖ ≤ 1) (hB' : ‖B'‖ ≤ 1) :
    hsNorm (⁅A, B⁆ - ⁅A', B'⁆) ≤ 2 * hsNorm (A - A') + 2 * hsNorm (B - B') := by
  have hlie (X Y : Matrix (Fin d) (Fin d) ℂ) :
      Matrix.toEuclideanLin ⁅X, Y⁆ = ⁅Matrix.toEuclideanLin X, Matrix.toEuclideanLin Y⁆ := by
    rw [Ring.lie_def, Ring.lie_def, map_sub, toEuclideanLin_mul_same, toEuclideanLin_mul_same]
  rw [← hsNorm_toEuclideanLin, ← hsNorm_toEuclideanLin (A - A'),
    ← hsNorm_toEuclideanLin (B - B'), map_sub, map_sub, map_sub, hlie, hlie]
  exact LinearMap.hsNorm_lie_sub_lie_le hA hA' hB hB'
/-- For any two self-adjoint projection matrices $P, Q$,
$|\mathrm{Re}\,\mathrm{tr}(P) - \mathrm{Re}\,\mathrm{tr}(Q)| \le \|P - Q\|_{\mathrm{HS}}^2$. -/
theorem abs_re_normTrace_sub_le_hsNorm_sq {P Q : Matrix (Fin d) (Fin d) ℂ}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    |(normTrace P).re - (normTrace Q).re| ≤ hsNorm (P - Q) ^ 2 := by
  rw [← normTrace_toEuclideanLin P, ← normTrace_toEuclideanLin Q,
    ← hsNorm_toEuclideanLin (P - Q), map_sub]
  exact LinearMap.abs_re_normTrace_sub_le_hsNorm_sq
    (isStarProjection_toEuclideanLin hP) (isStarProjection_toEuclideanLin hQ)
/-- Complex-norm form $\|\mathrm{tr}(P) - \mathrm{tr}(Q)\| \le \|P - Q\|_{\mathrm{HS}}^2$ for
self-adjoint projection matrices $P, Q$. -/
theorem norm_normTrace_sub_le_hsNorm_sq {P Q : Matrix (Fin d) (Fin d) ℂ}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    ‖normTrace P - normTrace Q‖ ≤ hsNorm (P - Q) ^ 2 := by
  rw [← normTrace_toEuclideanLin P, ← normTrace_toEuclideanLin Q,
    ← hsNorm_toEuclideanLin (P - Q), map_sub]
  exact LinearMap.norm_normTrace_sub_le_hsNorm_sq
    (isStarProjection_toEuclideanLin hP) (isStarProjection_toEuclideanLin hQ)
/-- Disjointly grouped sum bound for pairwise orthogonal matrix projection families. -/
theorem sum_hsNorm_sq_sum_sub_le {𝒳 ι : Type*} [Fintype 𝒳] [Fintype ι]
    {P Q : 𝒳 → Matrix (Fin d) (Fin d) ℂ} {b : ι → Finset 𝒳} (hP : ∀ x, IsStarProjection (P x))
    (hP_orth : Pairwise fun x y ↦ P x * P y = 0) (hQ : ∀ x, IsStarProjection (Q x))
    (hQ_orth : Pairwise fun x y ↦ Q x * Q y = 0)
    (hb : Pairwise fun i j ↦ Disjoint (b i) (b j)) :
    ∑ i : ι, hsNorm (∑ x ∈ b i, P x - ∑ x ∈ b i, Q x) ^ 2 ≤
      4 * ∑ x : 𝒳, hsNorm (P x - Q x) ^ 2 := by
  have hP_lin : Pairwise fun x y ↦ Matrix.toEuclideanLin (P x) * Matrix.toEuclideanLin (P y) = 0 :=
    fun _ _ hxy ↦ by dsimp only; rw [← toEuclideanLin_mul_same, hP_orth hxy, map_zero]
  have hQ_lin : Pairwise fun x y ↦ Matrix.toEuclideanLin (Q x) * Matrix.toEuclideanLin (Q y) = 0 :=
    fun _ _ hxy ↦ by dsimp only; rw [← toEuclideanLin_mul_same, hQ_orth hxy, map_zero]
  simpa only [← map_sum, ← map_sub, hsNorm_toEuclideanLin] using
    LinearMap.sum_hsNorm_sq_sum_sub_le (fun x ↦ isStarProjection_toEuclideanLin (hP x)) hP_lin
      (fun x ↦ isStarProjection_toEuclideanLin (hQ x)) hQ_lin hb

end Matrix

end MatrixHilbertSchmidt

section UnitaryRoundingAndPolar

open scoped InnerProductSpace ComplexOrder

private lemma circle_sign_sub_norm_le (z : Circle) :
    ‖(z : ℂ) - (if 0 ≤ (z : ℂ).re then (1 : ℂ) else -1)‖ ≤ ‖(z : ℂ) ^ 2 - 1‖ := by
  have hz_sq : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
    simpa [Complex.normSq_apply] using Circle.normSq_coe z
  rw [show (z : ℂ) ^ 2 - 1 = ((z : ℂ) - 1) * ((z : ℂ) + 1) by ring, norm_mul]
  split_ifs with hre
  · refine le_mul_of_one_le_right (norm_nonneg _)
      ((pow_le_pow_iff_left₀ zero_le_one (norm_nonneg _) two_ne_zero).mp ?_)
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
  · push Not at hre; rw [sub_neg_eq_add]
    refine le_mul_of_one_le_left (norm_nonneg _)
      ((pow_le_pow_iff_left₀ zero_le_one (norm_nonneg _) two_ne_zero).mp ?_)
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith

namespace LinearMap

open _root_.LinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Finite-dimensional unitary spectral diagonalization: every unitary operator $U \in U(H)$ admits
an orthonormal basis of eigenvectors with eigenvalues in the complex unit circle `Circle`. -/
theorem exists_orthonormalBasis_eigenvector_of_mem_unitary {U : H →ₗ[ℂ] H}
    (hU : U ∈ unitary (H →ₗ[ℂ] H)) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H)
      (μ : Fin (Module.finrank ℂ H) → Circle), ∀ k, U (b k) = (μ k : ℂ) • b k := by
  have hnormal : IsStarNormal U :=
    ⟨show star U * U = U * star U from
      (Unitary.mem_iff.mp hU).1.trans (Unitary.mem_iff.mp hU).2.symm⟩
  obtain ⟨b, ν, hb⟩ :=
    U.exists_orthonormalBasis_apply_eq_smul_of_isStarNormal (Fintype.card_fin (Module.finrank ℂ H))
  refine ⟨b, fun k ↦ ⟨ν k, mem_sphere_zero_iff_norm.mpr ?_⟩, hb⟩
  have hbk : ‖b k‖ = 1 := b.orthonormal.1 k
  have h1 : ‖U (b k)‖ = 1 := (norm_apply_of_mem_unitary hU (b k)).trans hbk
  rwa [hb k, norm_smul, hbk, mul_one] at h1

/-- Almost-involution unitary rounding: for any unitary operator $U \in U(H)$, there exists a
self-adjoint unitary involution $A \in U(H)$ ($A^* = A$, $A^2 = 1$) satisfying
$\|U - A\|_{\mathrm{HS}} \le \|U^2 - 1\|_{\mathrm{HS}}$. -/
theorem exists_selfAdjoint_involution_hsNorm_le {U : H →ₗ[ℂ] H}
    (hU : U ∈ unitary (H →ₗ[ℂ] H)) :
    ∃ A ∈ unitary (H →ₗ[ℂ] H), IsSelfAdjoint A ∧ A ^ 2 = 1 ∧
      hsNorm (U - A) ≤ hsNorm (U ^ 2 - 1) := by
  obtain ⟨b, μ, hb⟩ := exists_orthonormalBasis_eigenvector_of_mem_unitary hU
  let s : Fin (Module.finrank ℂ H) → ℂ := fun k ↦ if 0 ≤ (μ k : ℂ).re then 1 else -1
  let D : Matrix (Fin (Module.finrank ℂ H)) (Fin (Module.finrank ℂ H)) ℂ := Matrix.diagonal s
  let Φ := LinearMap.toMatrixOrthonormal b
  let A : H →ₗ[ℂ] H := Φ.symm D
  have hD_sa : IsSelfAdjoint D := by
    rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
    exact congr_arg Matrix.diagonal (funext fun k ↦ by dsimp [s]; split_ifs <;> simp)
  have hD_sq : D * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congr_arg Matrix.diagonal (funext fun k ↦ by dsimp [s]; split_ifs <;> norm_num)
  have hA_sa : IsSelfAdjoint A := by
    rw [IsSelfAdjoint, ← map_star]; exact congr_arg Φ.symm hD_sa.star_eq
  have hA_sq : A ^ 2 = 1 := by rw [sq, ← map_mul, hD_sq, map_one]
  have hA_unitary : A ∈ unitary (H →ₗ[ℂ] H) := by
    rw [Unitary.mem_iff, hA_sa.star_eq, ← sq]; exact ⟨hA_sq, hA_sq⟩
  have hAb (k : Fin (Module.finrank ℂ H)) : A (b k) = s k • b k := by
    have hmat : LinearMap.toMatrix b.toBasis b.toBasis A = D := Φ.apply_symm_apply D
    have htoLin : A = Matrix.toLin b.toBasis b.toBasis D := by rw [← hmat, Matrix.toLin_toMatrix]
    rw [htoLin, ← b.coe_toBasis, Matrix.toLin_self]; simp [D, Matrix.diagonal]
  have hsq_le : hsNorm (U - A) ^ 2 ≤ hsNorm (U ^ 2 - 1) ^ 2 := by
    rw [hsNorm_sq_eq_sum_norm_apply_sq b (U - A), hsNorm_sq_eq_sum_norm_apply_sq b (U ^ 2 - 1)]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
    let z : ℂ := μ k
    have hbk : ‖b k‖ = 1 := b.orthonormal.1 k
    have hUk : U (b k) = z • b k := hb k
    have hUA : ‖(U - A) (b k)‖ = ‖z - s k‖ := by
      rw [LinearMap.sub_apply, hUk, hAb k, ← sub_smul, norm_smul, hbk, mul_one]
    have hU2 : ‖((U ^ 2 - 1 : H →ₗ[ℂ] H)) (b k)‖ = ‖z ^ 2 - 1‖ := by
      have hU2k : (U ^ 2) (b k) = (z ^ 2) • b k := by
        rw [sq, mul_apply_eq_comp, hUk, map_smul, hUk, smul_smul, ← sq]
      rw [LinearMap.sub_apply, hU2k, one_apply_eq_self, show (z ^ 2) • b k - b k = (z ^ 2 - 1) • b k
        by rw [sub_smul, one_smul], norm_smul, hbk, mul_one]
    rw [hUA, hU2]
    exact pow_le_pow_left₀ (norm_nonneg _) (circle_sign_sub_norm_le (μ k)) 2
  exact ⟨A, hA_unitary, hA_sa, hA_sq, le_of_sq_le_sq hsq_le (hsNorm_nonneg _)⟩

/-- Sub-projection rank helper: for any self-adjoint projection $P$ on $H$ and
$k \le \dim_{\mathbb{C}}(\mathrm{range}\,P)$, there exists a self-adjoint sub-projection $P'$ with
$P' P = P'$, $P P' = P'$, $(P - P').\mathrm{IsPositive}$, and
$\dim_{\mathbb{C}}(\mathrm{range}\,P') = k$. -/
theorem exists_isStarProjection_mul_eq_and_finrank_range_eq {P : H →ₗ[ℂ] H} {k : ℕ}
    (hP : IsStarProjection P) (hk : k ≤ Module.finrank ℂ (LinearMap.range P)) :
    ∃ P' : H →ₗ[ℂ] H, IsStarProjection P' ∧ P' * P = P' ∧ P * P' = P' ∧
      (P - P').IsPositive ∧ Module.finrank ℂ (LinearMap.range P') = k := by
  have := FiniteDimensional.completeSpace ℂ H
  let U : Submodule ℂ H := LinearMap.range P
  let bU := stdOrthonormalBasis ℂ U
  let v : Fin k → H := fun i ↦ (bU (Fin.castLE hk i) : H)
  have hv_orth : Orthonormal ℂ v :=
    (U.subtypeₗᵢ.orthonormal_comp_iff.mpr bU.orthonormal).comp _ (Fin.castLE_injective hk)
  let W : Submodule ℂ H := Submodule.span ℂ (Set.range v)
  have hWU : W ≤ U := by rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact (bU (Fin.castLE hk i)).2
  have hW_dim : Module.finrank ℂ W = k := by
    rw [finrank_span_eq_card hv_orth.linearIndependent, Fintype.card_fin]
  let P' : H →ₗ[ℂ] H := (W.starProjection : H →L[ℂ] H).toLinearMap
  have hP' : IsStarProjection P' :=
    P'.isStarProjection_toContinuousLinearMap_iff.mp isStarProjection_starProjection
  have hrange : LinearMap.range P' = W := Submodule.range_starProjection W
  have hPP' : P * P' = P' := by
    ext x; obtain ⟨y, hy⟩ := hWU (hrange ▸ LinearMap.mem_range_self P' x)
    rw [mul_apply_eq_comp, ← hy, ← mul_apply_eq_comp, hP.isIdempotentElem.eq]
  have hP'P : P' * P = P' := by
    have h := congr_arg star hPP'
    rwa [star_mul, hP'.isSelfAdjoint.star_eq, hP.isSelfAdjoint.star_eq] at h
  exact ⟨P', hP', hP'P, hPP', isPositive_of_isStarProjection
    (isStarProjection_sub_of_mul_eq hP' hP hP'P), by rw [hrange, hW_dim]⟩

private lemma mul_sub_one_eq_zero_of_proj_sub_adjoint_mul_isPositive {R Q : H →ₗ[ℂ] H}
    (hQ : IsStarProjection Q) (hQR : (Q - adjoint R * R).IsPositive) : R * (1 - Q) = 0 := by
  ext y
  let z : H := (1 - Q) y
  have hQz : Q z = 0 := by
    change (Q * (1 - Q)) y = 0
    rw [mul_sub, mul_one, hQ.isIdempotentElem.eq, sub_self, LinearMap.zero_apply]
  have hnn : 0 ≤ (⟪z, (Q - adjoint R * R) z⟫_ℂ).re :=
    (Complex.nonneg_iff.mp (hQR.inner_nonneg_right z)).1
  have hcalc : (⟪z, (Q - adjoint R * R) z⟫_ℂ).re = -‖R z‖ ^ 2 := by
    rw [LinearMap.sub_apply, hQz, zero_sub, inner_neg_right, mul_apply_eq_comp,
      adjoint_inner_right, Complex.neg_re]
    change -RCLike.re ⟪R z, R z⟫_ℂ = -‖R z‖ ^ 2
    rw [← @InnerProductSpace.norm_sq_eq_re_inner ℂ H]
  rw [hcalc] at hnn
  change R z = 0
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))

private lemma subtype_comp_adjoint_eq_of_isStarProjection {P : H →ₗ[ℂ] H}
    (hP : IsStarProjection P) :
    (LinearMap.range P).subtypeₗᵢ.toLinearMap ∘ₗ
      (LinearMap.range P).subtypeₗᵢ.toLinearMap.adjoint = P := by
  let F : Submodule ℂ H := LinearMap.range P
  let ιF : F →ₗ[ℂ] H := F.subtypeₗᵢ.toLinearMap
  have hπF_ιF : ∀ z : F, ιF.adjoint (ιF z) = z := fun z ↦ congr($F.subtypeₗᵢ.adjoint_comp_self' z)
  have hproj : IsStarProjection (ιF ∘ₗ ιF.adjoint) := by
    rw [isStarProjection_iff]
    exact ⟨by ext x; simp [Module.End.mul_eq_comp, hπF_ιF],
      by rw [IsSelfAdjoint, star_eq_adjoint, adjoint_comp, adjoint_adjoint]⟩
  exact IsStarProjection.ext hproj hP (by rw [range_self_comp_adjoint]; exact F.range_subtype)

private lemma hsNorm_sq_isometry_comp_selfAdjoint_comp_adjoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (L ιE : E →ₗᵢ[ℂ] H)
    {S : E →ₗ[ℂ] E} (hS : S.adjoint = S) {ι : Type*} [Fintype ι] (eE : OrthonormalBasis ι ℂ E) :
    hsNorm (L.toLinearMap ∘ₗ S ∘ₗ ιE.toLinearMap.adjoint) ^ 2 =
      (Module.finrank ℂ H : ℝ)⁻¹ * ∑ i : ι, ‖S (eE i)‖ ^ 2 := by
  let A : H →ₗ[ℂ] H := L.toLinearMap ∘ₗ S ∘ₗ ιE.toLinearMap.adjoint
  have hAA : adjoint A * A = (ιE.toLinearMap ∘ₗ S) ∘ₗ (S ∘ₗ ιE.toLinearMap.adjoint) := by
    ext x; change A.adjoint (A x) = _
    have hadj : A.adjoint = ιE.toLinearMap ∘ₗ S ∘ₗ L.toLinearMap.adjoint := by
      simp only [A, adjoint_comp, adjoint_adjoint, hS, comp_assoc]
    rw [hadj]; simp [A]
  have hSS : (S ∘ₗ ιE.toLinearMap.adjoint) ∘ₗ (ιE.toLinearMap ∘ₗ S) = S.adjoint ∘ₗ S := by
    ext z; simp [hS]
  have htr : LinearMap.trace ℂ H (adjoint A * A) = ((∑ i : ι, ‖S (eE i)‖ ^ 2 : ℝ) : ℂ) := by
    rw [hAA, LinearMap.trace_comp_comm', hSS, S.trace_adjoint_comp_self_eq_sum_norm_apply_sq eE]
    rfl
  rw [hsNorm_sq, normTrace_def, htr, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Polar-decomposition partial-isometry rounding: if $R : H \to_{\mathbb{C}} H$ is a contraction
($\|R\| \le 1$) and $P, Q$ are self-adjoint projections of the same rank satisfying
$R R^* \le P$ and $R^* R \le Q$, then there exists $V : H \to_{\mathbb{C}} H$ with $V^* V = Q$,
$V V^* = P$, and $\|R - V\|_{\mathrm{HS}} \le \|R^* R - Q\|_{\mathrm{HS}}$. -/
theorem exists_partialIsometry_hsNorm_le {R P Q : H →ₗ[ℂ] H}
    (hR : ‖R.toContinuousLinearMap‖ ≤ 1) (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hrank : Module.finrank ℂ (LinearMap.range P) = Module.finrank ℂ (LinearMap.range Q))
    (hPR : (P - R * adjoint R).IsPositive) (hQR : (Q - adjoint R * R).IsPositive) :
    ∃ V : H →ₗ[ℂ] H, adjoint V * V = Q ∧ V * adjoint V = P ∧
      hsNorm (R - V) ≤ hsNorm (adjoint R * R - Q) := by
  have := FiniteDimensional.completeSpace ℂ H
  have hRQ : R * Q = R := by
    have h0 := mul_sub_one_eq_zero_of_proj_sub_adjoint_mul_isPositive hQ hQR
    rwa [mul_sub, mul_one, sub_eq_zero, eq_comm] at h0
  have hPR_eq : P * R = R := by
    have hQR' : (P - adjoint (adjoint R) * adjoint R).IsPositive := by
      simpa only [adjoint_adjoint] using hPR
    have h0 := congr_arg adjoint (mul_sub_one_eq_zero_of_proj_sub_adjoint_mul_isPositive hP hQR')
    have hadj1P : adjoint (1 - P) = 1 - P := (isStarProjection_one_sub hP).isSelfAdjoint.star_eq
    rwa [adjoint_mul_eq, adjoint_adjoint, hadj1P, map_zero, sub_mul, one_mul, sub_eq_zero,
      eq_comm] at h0
  let E : Submodule ℂ H := LinearMap.range Q
  let F : Submodule ℂ H := LinearMap.range P
  let ιE : E →ₗ[ℂ] H := E.subtypeₗᵢ.toLinearMap
  let ιF : F →ₗ[ℂ] H := F.subtypeₗᵢ.toLinearMap
  have hπE_ιE : ∀ z : E, ιE.adjoint (ιE z) = z := fun z ↦ congr($E.subtypeₗᵢ.adjoint_comp_self' z)
  have hπF_ιF : ∀ z : F, ιF.adjoint (ιF z) = z := fun z ↦ congr($F.subtypeₗᵢ.adjoint_comp_self' z)
  have hιE_πE : ιE ∘ₗ ιE.adjoint = Q := subtype_comp_adjoint_eq_of_isStarProjection hQ
  have hιF_πF : ιF ∘ₗ ιF.adjoint = P := subtype_comp_adjoint_eq_of_isStarProjection hP
  let R₀ : E →ₗ[ℂ] F := ιF.adjoint ∘ₗ R ∘ₗ ιE
  have hR_fac : ∀ x : H, ιF (R₀ (ιE.adjoint x)) = R x := fun x ↦ by
    have h := congr($((show (ιF ∘ₗ ιF.adjoint) * R * (ιE ∘ₗ ιE.adjoint) = R by
      rw [hιF_πF, hιE_πE, hPR_eq, hRQ])) x)
    simpa [R₀, mul_apply_eq_comp] using h
  obtain ⟨U₀, hU₀⟩ := R₀.exists_linearIsometryEquiv_comp_operatorAbs_eq hrank.symm
  let V : H →ₗ[ℂ] H := ιF ∘ₗ U₀.toLinearMap ∘ₗ ιE.adjoint
  have hadjV : adjoint V = ιE ∘ₗ U₀.symm.toLinearMap ∘ₗ ιF.adjoint := by
    simp only [V, adjoint_comp, adjoint_adjoint, U₀.adjoint_toLinearMap_eq_symm, comp_assoc]
  have hVdV : adjoint V * V = Q := by
    rw [← hιE_πE]; ext x; simp [V, hadjV, mul_apply_eq_comp, hπF_ιF]
  have hVVd : V * adjoint V = P := by
    rw [← hιF_πF]; ext x; simp [V, hadjV, mul_apply_eq_comp, hπE_ιE]
  let T : E →ₗ[ℂ] E := R₀.operatorAbs
  let L : E →ₗᵢ[ℂ] H := F.subtypeₗᵢ.comp U₀.toLinearIsometry
  have hdiff1 : R - V = L.toLinearMap ∘ₗ (T - 1) ∘ₗ ιE.adjoint := by
    ext x; have hUx := congr($hU₀ (ιE.adjoint x))
    simp only [LinearMap.sub_apply, comp_apply, one_apply_eq_self, map_sub] at hUx ⊢
    rw [← hR_fac x, ← hUx]; rfl
  have hdiff2 : adjoint R * R - Q = E.subtypeₗᵢ.toLinearMap ∘ₗ (T ∘ₗ T - 1) ∘ₗ ιE.adjoint := by
    ext x
    have hRRx : (adjoint R * R) x = ιE ((T ∘ₗ T) (ιE.adjoint x)) := by
      have hRx : R = ιF ∘ₗ R₀ ∘ₗ ιE.adjoint := LinearMap.ext fun y ↦ (hR_fac y).symm
      change R.adjoint (R x) = _; rw [hRx, R₀.operatorAbs_sq]; simp [adjoint_comp, hπF_ιF]
    have hQx : Q x = ιE (ιE.adjoint x) := congr($hιE_πE.symm x)
    rw [LinearMap.sub_apply, hRRx, hQx]; simp [ιE, LinearMap.sub_apply]
  let hTsym := R₀.isSymmetric_operatorAbs
  let eE := hTsym.eigenvectorBasis rfl
  let lam := hTsym.eigenvalues rfl
  have h1_adj : (1 : E →ₗ[ℂ] E).adjoint = 1 := star_one _
  have hT_sa : (T - 1).adjoint = T - 1 := by
    rw [map_sub, R₀.isPositive_operatorAbs.adjoint_eq, h1_adj]
  have hT2_sa : (T ∘ₗ T - 1).adjoint = T ∘ₗ T - 1 := by
    rw [map_sub, adjoint_comp, R₀.isPositive_operatorAbs.adjoint_eq, h1_adj]
  have hsq_le : hsNorm (R - V) ^ 2 ≤ hsNorm (adjoint R * R - Q) ^ 2 := by
    rw [hdiff1, hdiff2, hsNorm_sq_isometry_comp_selfAdjoint_comp_adjoint L E.subtypeₗᵢ hT_sa eE,
      hsNorm_sq_isometry_comp_selfAdjoint_comp_adjoint E.subtypeₗᵢ E.subtypeₗᵢ hT2_sa eE]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
    have hev : T (eE i) = (lam i : ℂ) • eE i := hTsym.apply_eigenvectorBasis rfl i
    have he1 : ‖eE i‖ = 1 := eE.orthonormal.1 i
    have h1 : ‖(T - 1) (eE i)‖ ^ 2 = (lam i - 1) ^ 2 := by
      rw [show (T - 1) (eE i) = (((lam i - 1 : ℝ) : ℂ)) • eE i by
        rw [LinearMap.sub_apply, hev, one_apply_eq_self, Complex.ofReal_sub, Complex.ofReal_one,
          sub_smul, one_smul], norm_smul, he1, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h2 : ‖(T ∘ₗ T - 1) (eE i)‖ ^ 2 = (lam i ^ 2 - 1) ^ 2 := by
      rw [show (T ∘ₗ T - 1) (eE i) = (((lam i ^ 2 - 1 : ℝ) : ℂ)) • eE i by
        rw [LinearMap.sub_apply, comp_apply, hev, map_smul, hev, smul_smul, one_apply_eq_self,
          Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_one, sub_smul, one_smul, ← sq],
        norm_smul, he1, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hnn : 0 ≤ lam i := R₀.isPositive_operatorAbs.nonneg_eigenvalues rfl i
    have hle1 : lam i ≤ 1 := by
      have hnormT : ‖T (eE i)‖ = lam i := by
        rw [hev, norm_smul, he1, mul_one, Complex.norm_real, Real.norm_of_nonneg hnn]
      have hR0 : R₀ (eE i) = (F.orthogonalProjectionOnto : H →L[ℂ] F) (R (eE i : H)) := by
        simp [R₀, ιF, Submodule.adjoint_subtype F]; rfl
      rw [← hnormT, R₀.norm_operatorAbs_apply, hR0]
      exact (Submodule.norm_starProjection_apply_le F (R (eE i : H))).trans
        ((R.toContinuousLinearMap.le_opNorm _).trans
          ((mul_le_mul hR (by rw [Submodule.norm_coe, he1]) (norm_nonneg _) zero_le_one).trans_eq
            (one_mul 1)))
    rw [h1, h2]; nlinarith [mul_nonneg (sub_nonneg.mpr hle1) hnn]
  exact ⟨V, hVdV, hVVd, le_of_sq_le_sq hsq_le (hsNorm_nonneg _)⟩

end LinearMap

namespace Matrix

open _root_.Matrix
open scoped _root_.Matrix

/-- Almost-involution unitary rounding for matrices: for any $U \in U(d)$, there exists a
self-adjoint unitary involution $A \in U(d)$ ($A^* = A$, $A^2 = 1$) satisfying
$\|U - A\|_{\mathrm{HS}} \le \|U^2 - 1\|_{\mathrm{HS}}$. -/
theorem exists_selfAdjoint_involution_hsNorm_le {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ unitary (Matrix (Fin d) (Fin d) ℂ)) :
    ∃ A ∈ unitary (Matrix (Fin d) (Fin d) ℂ), IsSelfAdjoint A ∧ A ^ 2 = 1 ∧
      hsNorm (U - A) ≤ hsNorm (U ^ 2 - 1) := by
  let b := EuclideanSpace.basisFun (Fin d) ℂ
  let Φ := LinearMap.toMatrixOrthonormal b
  obtain ⟨A_lin, hA_lin_u, hA_lin_sa, hA_lin_sq, hA_lin_le⟩ :=
    LinearMap.exists_selfAdjoint_involution_hsNorm_le (Unitary.map_mem Φ.symm hU)
  refine ⟨Φ A_lin, Unitary.map_mem Φ hA_lin_u, ?_, ?_, ?_⟩
  · rw [IsSelfAdjoint, ← map_star]; exact congr_arg Φ hA_lin_sa.star_eq
  · rw [← map_pow, hA_lin_sq, map_one]
  · have h1 : hsNorm (U - Φ A_lin) = LinearMap.hsNorm (Φ.symm U - A_lin) := by
      rw [← LinearMap.hsNorm_toMatrix b (Φ.symm U - A_lin), map_sub]
      change hsNorm (U - Φ A_lin) = hsNorm (Φ (Φ.symm U) - Φ A_lin); rw [Φ.apply_symm_apply]
    have h2 : hsNorm (U ^ 2 - 1) = LinearMap.hsNorm ((Φ.symm U) ^ 2 - 1) := by
      rw [← LinearMap.hsNorm_toMatrix b ((Φ.symm U) ^ 2 - 1), map_sub]
      change hsNorm (U ^ 2 - 1) = hsNorm (Φ ((Φ.symm U) ^ 2) - Φ 1)
      rw [map_pow, Φ.apply_symm_apply, map_one]
    rw [h1, h2]; exact hA_lin_le

end Matrix

end UnitaryRoundingAndPolar

end Papers.arxiv_2607_20135
