module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
William Huang and Jose Israel Rodriguez, "Euclidean Distance Degrees in Macaulay2",
arXiv:2607.13277 (v1), https://arxiv.org/abs/2607.13277. Original paper copyright (c) 2026
William Huang and Jose Israel Rodriguez, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Papers.arxiv_2607_13277.LeftKernel

import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.ComputeDegree

/-!
# Irreducible Plane Nodal Cubic Counterexample to Unfiltered Left-Kernel Counting

This module constructs a complete-intersection hypersurface witness over `ℂ` — the irreducible
plane nodal cubic `X 1 ^ 2 - X 0 ^ 3 - X 0 ^ 2 = 0` — demonstrating that the unfiltered projective
left-kernel system of Huang and Rodriguez (2026), Subsection 2.2 (`arXiv:2607.13277v1`, lines
175–176), has `6` isolated projective solutions at the real data point `u = ![1, 2]` outside the
curve, whereas the unit Euclidean distance degree equals `5`.

## Main declarations

- `Papers.arxiv_2607_13277.nodalCubicLeftKernelPoly`,
  `Papers.arxiv_2607_13277.isPrime_span_nodalCubicLeftKernelPoly`,
  `Papers.arxiv_2607_13277.zeroLocus_jacobiSingularIdeal_nodalCubicLeftKernelPoly`,
  `Papers.arxiv_2607_13277.hasConstantWeightedEDDegree_nodalCubicLeftKernelPoly`,
  `Papers.arxiv_2607_13277.unitEDDegree_nodalCubicLeftKernelPoly`,
  `Papers.arxiv_2607_13277.finite_unitEDCriticalSet_nodalCubicLeftKernelPoly`,
  `Papers.arxiv_2607_13277.ncard_unitEDCriticalSet_nodalCubicLeftKernelPoly`,
  `Papers.arxiv_2607_13277.finite_unitLeftKernelSolutionSet_nodalCubicLeftKernelPoly`,
  `Papers.arxiv_2607_13277.ncard_unitLeftKernelSolutionSet_nodalCubicLeftKernelPoly`,
  `Papers.arxiv_2607_13277.ncard_unitLeftKernel_ne_unitEDDegree_nodalCubic`.

## Source correspondence

Source: `main.tex` (`arXiv:2607.13277v1`).

- Subsection `\label{subsec:leftkernel}`, Eq. `\label{eq:G}` (lines 175–176):
  `nodalCubicLeftKernelPoly`, `isPrime_span_nodalCubicLeftKernelPoly`,
  `unitEDDegree_nodalCubicLeftKernelPoly`,
  `ncard_unitLeftKernel_ne_unitEDDegree_nodalCubic`.

## Formalization Notes

On the irreducible real nodal cubic $x_2^2 - x_1^3 - x_1^2 = 0$ at $\mathbf{u} = (1, 2) \notin X$,
all $6$ projective solutions of $G(\mathbf{x}, \lambda) = 0$ are isolated ($5$ nonsingular critical
points with $\lambda_0 \neq 0$ plus $((0, 0), [0 : 1])$ at the node), while
`unitEDDegree ![nodalCubicLeftKernelPoly] 1 = 5`
(`ncard_unitLeftKernel_ne_unitEDDegree_nodalCubic`).
-/

@[expose] public section

namespace Papers.arxiv_2607_13277

open AlgebraicGeometry MvPolynomial
open scoped LinearAlgebra.Projectivization Matrix

section NodalCubicCounterexample

/-- The irreducible plane nodal cubic `X 1 ^ 2 - X 0 ^ 3 - X 0 ^ 2` in `MvPolynomial (Fin 2) ℂ`. -/
noncomputable def nodalCubicLeftKernelPoly : MvPolynomial (Fin 2) ℂ := X 1 ^ 2 - X 0 ^ 3 - X 0 ^ 2
theorem nodalCubicLeftKernelPoly_def :
    nodalCubicLeftKernelPoly = (X 1 ^ 2 - X 0 ^ 3 - X 0 ^ 2 : MvPolynomial (Fin 2) ℂ) := rfl
@[simp, grind =] theorem eval_nodalCubicLeftKernelPoly (x : Fin 2 → ℂ) :
    eval x nodalCubicLeftKernelPoly = x 1 ^ 2 - x 0 ^ 3 - x 0 ^ 2 := by
  simp [nodalCubicLeftKernelPoly_def]
@[simp] theorem pderiv_zero_nodalCubicLeftKernelPoly :
    pderiv (0 : Fin 2) nodalCubicLeftKernelPoly = -3 * X 0 ^ 2 - 2 * X 0 := by
  rw [nodalCubicLeftKernelPoly_def]
  simp only [map_sub, pderiv_pow, pderiv_X, Pi.single_eq_same,
    Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), Nat.cast_ofNat]; ring
@[simp] theorem pderiv_one_nodalCubicLeftKernelPoly :
    pderiv (1 : Fin 2) nodalCubicLeftKernelPoly = 2 * X 1 := by
  rw [nodalCubicLeftKernelPoly_def]
  simp only [map_sub, pderiv_pow, pderiv_X, Pi.single_eq_same,
    Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), Nat.cast_ofNat]; ring

private noncomputable def nodalCubicParamHom : MvPolynomial (Fin 2) ℂ →+* Polynomial ℂ :=
  eval₂Hom Polynomial.C ![Polynomial.X ^ 2 - 1, Polynomial.X * (Polynomial.X ^ 2 - 1)]

private theorem exists_mod_nodalCubicLeftKernelPoly (g : MvPolynomial (Fin 2) ℂ) :
    ∃ p q : Polynomial ℂ, g - (Polynomial.aeval (X 0) p + Polynomial.aeval (X 0) q * X 1) ∈
      Ideal.span {nodalCubicLeftKernelPoly} := by
  let I := Ideal.span {nodalCubicLeftKernelPoly}
  induction g using MvPolynomial.induction_on with
  | C a => refine ⟨Polynomial.C a, 0, ?_⟩; simp [algebraMap_eq]
  | add _ _ ih₁ ih₂ =>
    obtain ⟨p₁, q₁, h₁⟩ := ih₁; obtain ⟨p₂, q₂, h₂⟩ := ih₂; refine ⟨p₁ + p₂, q₁ + q₂, ?_⟩
    convert I.add_mem h₁ h₂ using 1; simp only [map_add]; ring
  | mul_X g i ih =>
    obtain ⟨p, q, h⟩ := ih; fin_cases i
    · refine ⟨p * Polynomial.X, q * Polynomial.X, ?_⟩; convert I.mul_mem_right (X 0) h using 1
      change g * X 0 - _ = _; simp only [map_mul, Polynomial.aeval_X]; ring
    · refine ⟨q * (Polynomial.X ^ 3 + Polynomial.X ^ 2), p, ?_⟩
      convert I.add_mem (I.mul_mem_right (X 1) h)
        (I.mul_mem_left (Polynomial.aeval (X 0) q) (Ideal.subset_span rfl)) using 1
      change g * X 1 - _ = _; rw [nodalCubicLeftKernelPoly_def]
      simp only [map_mul, map_add, map_pow, Polynomial.aeval_X]; ring

private theorem nodalCubicParamHom_aeval_zero (p : Polynomial ℂ) :
    nodalCubicParamHom (Polynomial.aeval (X (0 : Fin 2)) p) = p.comp (Polynomial.X ^ 2 - 1) := by
  induction p using Polynomial.induction_on' with
  | add _ _ ih₁ ih₂ => simp [ih₁, ih₂, Polynomial.add_comp]
  | monomial _ _ =>
    simp [nodalCubicParamHom, Polynomial.aeval_monomial, algebraMap_eq, Polynomial.monomial_comp]

private theorem comp_X_sq_sub_one_eq_zero {p : Polynomial ℂ}
    (hp : p.comp (Polynomial.X ^ 2 - 1) = 0) : p = 0 :=
  (Polynomial.comp_eq_zero_iff.mp hp).resolve_right fun ⟨_, hq⟩ ↦ by
    have hcoeff := congr_arg (fun r : Polynomial ℂ ↦ r.coeff 2) hq; simp at hcoeff

/-- `Ideal.span {nodalCubicLeftKernelPoly}` is prime in `MvPolynomial (Fin 2) ℂ`. -/
theorem isPrime_span_nodalCubicLeftKernelPoly :
    (Ideal.span {nodalCubicLeftKernelPoly}).IsPrime := by
  have hI_le : Ideal.span {nodalCubicLeftKernelPoly} ≤ RingHom.ker nodalCubicParamHom := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker,
      nodalCubicLeftKernelPoly_def]
    simp only [nodalCubicParamHom, map_sub, map_pow, eval₂Hom_X', Matrix.cons_val_zero,
      Matrix.cons_val_one]; ring
  suffices hker : Ideal.span {nodalCubicLeftKernelPoly} = RingHom.ker nodalCubicParamHom by
    rw [hker]; exact RingHom.ker_isPrime nodalCubicParamHom
  refine le_antisymm hI_le fun g hg ↦ ?_
  obtain ⟨p, q, hmod⟩ := exists_mod_nodalCubicLeftKernelPoly g
  have hrem0 : nodalCubicParamHom (Polynomial.aeval (X 0) p + Polynomial.aeval (X 0) q * X 1) =
      0 := by
    have hsub0 := hI_le hmod
    rwa [RingHom.mem_ker, map_sub, RingHom.mem_ker.mp hg, zero_sub, neg_eq_zero] at hsub0
  have hX1 : nodalCubicParamHom (X 1) = Polynomial.X * (Polynomial.X ^ 2 - 1) := by
    simp [nodalCubicParamHom]
  rw [map_add, map_mul, nodalCubicParamHom_aeval_zero, nodalCubicParamHom_aeval_zero, hX1] at hrem0
  have hneg : (p.comp (Polynomial.X ^ 2 - 1) +
      q.comp (Polynomial.X ^ 2 - 1) * (Polynomial.X * (Polynomial.X ^ 2 - 1))).comp
        (-Polynomial.X) = 0 := by rw [hrem0, Polynomial.zero_comp]
  have hsq_neg : (Polynomial.X ^ 2 - 1 : Polynomial ℂ).comp (-Polynomial.X) =
      Polynomial.X ^ 2 - 1 := by
    simp only [Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp]
    ring
  simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.comp_assoc, hsq_neg,
    Polynomial.X_comp] at hneg
  have h2p : (2 : Polynomial ℂ) * p.comp (Polynomial.X ^ 2 - 1) = 0 := by
    linear_combination hrem0 + hneg
  have hp_comp := (mul_eq_zero.mp h2p).resolve_left (by norm_num)
  rw [hp_comp, zero_add, mul_eq_zero] at hrem0
  have hodd_ne : (Polynomial.X * (Polynomial.X ^ 2 - 1) : Polynomial ℂ) ≠ 0 := fun h0 ↦ by
    have hev := congr_arg (Polynomial.eval (2 : ℂ)) h0; norm_num at hev
  simpa [comp_X_sq_sub_one_eq_zero hp_comp,
    comp_X_sq_sub_one_eq_zero (hrem0.resolve_right hodd_ne)] using hmod

/-- The singular locus `zeroLocus ℂ (jacobiSingularIdeal ![nodalCubicLeftKernelPoly] 1)` is `{0}`.
-/
theorem zeroLocus_jacobiSingularIdeal_nodalCubicLeftKernelPoly :
    zeroLocus ℂ (jacobiSingularIdeal ![nodalCubicLeftKernelPoly] 1) = {0} := by
  ext x; rw [mem_zeroLocus_jacobiSingularIdeal_fin_one_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hx0, hpderiv⟩ ↦ ?_, ?_⟩
  · have hf0 : x 1 ^ 2 - x 0 ^ 3 - x 0 ^ 2 = 0 := by
      simpa [aeval_eq_eval] using hx0 nodalCubicLeftKernelPoly (Ideal.subset_span ⟨0, rfl⟩)
    have hx1 : x 1 = 0 := (mul_eq_zero.mp (by simpa using hpderiv 1)).resolve_left two_ne_zero
    have hx0_deriv : -3 * x 0 ^ 2 - 2 * x 0 = 0 := by simpa using hpderiv 0
    rw [hx1, zero_pow two_ne_zero, zero_sub] at hf0
    have hfac : x 0 ^ 2 * (x 0 + 1) = 0 := by linear_combination -hf0
    have hx0_eq : x 0 = 0 := (mul_eq_zero.mp hfac).elim eq_zero_of_pow_eq_zero fun h1 ↦ by
      rw [eq_neg_of_add_eq_zero_left h1] at hx0_deriv; norm_num at hx0_deriv
    ext i; fin_cases i <;> simp [hx0_eq, hx1]
  · rintro rfl; refine ⟨?_, fun j ↦ by fin_cases j <;> simp⟩
    rw [zeroLocus_span]; rintro _ ⟨i, rfl⟩; fin_cases i
    change aeval 0 nodalCubicLeftKernelPoly = 0
    rw [aeval_eq_eval, eval_nodalCubicLeftKernelPoly]; simp

/-- The singular locus of `nodalCubicLeftKernelPoly` has cardinality `1`. -/
theorem ncard_zeroLocus_jacobiSingularIdeal_nodalCubicLeftKernelPoly :
    (zeroLocus ℂ (jacobiSingularIdeal ![nodalCubicLeftKernelPoly] 1)).ncard = 1 := by
  rw [zeroLocus_jacobiSingularIdeal_nodalCubicLeftKernelPoly, Set.ncard_singleton]

/-- The real data point `![1, 2] : Fin 2 → ℂ` does not lie on the plane nodal cubic. -/
theorem oneTwo_notMem_zeroLocus_nodalCubicLeftKernelPoly :
    (![1, 2] : Fin 2 → ℂ) ∉ zeroLocus ℂ (Ideal.span {nodalCubicLeftKernelPoly}) := fun hmem ↦ by
  have h0 := hmem nodalCubicLeftKernelPoly (Ideal.subset_span rfl)
  rw [aeval_eq_eval, eval_nodalCubicLeftKernelPoly] at h0; norm_num at h0

private theorem oneTwo_notMem_jacobiSingularIdeal_nodalCubicLeftKernelPoly :
    (![1, 2] : Fin 2 → ℂ) ∉ zeroLocus ℂ (jacobiSingularIdeal ![nodalCubicLeftKernelPoly] 1) := by
  rw [zeroLocus_jacobiSingularIdeal_nodalCubicLeftKernelPoly, Set.mem_singleton_iff]
  intro h; have h0 := congr_fun h 0; norm_num at h0

private noncomputable def nodalCubicGenericElimPoly : Polynomial (MvPolynomial (Fin 2) ℂ) :=
  (Polynomial.X + 1) * (3 * Polynomial.X ^ 2 + 4 * Polynomial.X - 2 * Polynomial.C (X 0)) ^ 2 -
    Polynomial.C (X 1 ^ 2) * (3 * Polynomial.X + 2) ^ 2

private noncomputable def nodalCubicElimPoly (u : Fin 2 → ℂ) : Polynomial ℂ :=
  (Polynomial.X + 1) * (3 * Polynomial.X ^ 2 + 4 * Polynomial.X - 2 * Polynomial.C (u 0)) ^ 2 -
    Polynomial.C (u 1 ^ 2) * (3 * Polynomial.X + 2) ^ 2

private theorem nodalCubicElimPoly_expanded (u : Fin 2 → ℂ) :
    nodalCubicElimPoly u = Polynomial.C 9 * Polynomial.X ^ 5 + Polynomial.C 33 * Polynomial.X ^ 4 +
      Polynomial.C (40 - 12 * u 0) * Polynomial.X ^ 3 +
      Polynomial.C (16 - 28 * u 0 - 9 * u 1 ^ 2) * Polynomial.X ^ 2 +
      Polynomial.C (4 * u 0 ^ 2 - 16 * u 0 - 12 * u 1 ^ 2) * Polynomial.X +
      Polynomial.C (4 * u 0 ^ 2 - 4 * u 1 ^ 2) := by
  simp only [nodalCubicElimPoly, map_sub, map_mul, map_pow, map_ofNat]; ring

private theorem natDegree_nodalCubicElimPoly (u : Fin 2 → ℂ) :
    (nodalCubicElimPoly u).natDegree = 5 := by rw [nodalCubicElimPoly_expanded]; compute_degree!

private theorem natDegree_derivative_nodalCubicElimPoly (u : Fin 2 → ℂ) :
    (nodalCubicElimPoly u).derivative.natDegree = 4 := by
  have hexp : (nodalCubicElimPoly u).derivative =
      Polynomial.C 45 * Polynomial.X ^ 4 + Polynomial.C 132 * Polynomial.X ^ 3 +
        Polynomial.C (120 - 36 * u 0) * Polynomial.X ^ 2 +
        Polynomial.C (32 - 56 * u 0 - 18 * u 1 ^ 2) * Polynomial.X +
        Polynomial.C (4 * u 0 ^ 2 - 16 * u 0 - 12 * u 1 ^ 2) := by
    rw [nodalCubicElimPoly_expanded]
    simp only [Polynomial.derivative_add, Polynomial.derivative_C_mul_X_pow,
      Polynomial.derivative_C_mul_X, Polynomial.derivative_C]
    simp only [Nat.cast_ofNat, map_sub, map_mul, map_pow, map_ofNat]; ring
  rw [hexp]; compute_degree!

private theorem isCoprime_nodalCubicElimPoly_oneTwo :
    IsCoprime (nodalCubicElimPoly ![1, 2]) (nodalCubicElimPoly ![1, 2]).derivative := by
  let A0 : Polynomial ℂ := 3037260 - 704904 * Polynomial.X - 3167163 * Polynomial.X ^ 2 -
    1386855 * Polynomial.X ^ 3
  let B0 : Polynomial ℂ := -805192 - 1607972 * Polynomial.X + 354015 * Polynomial.X ^ 2 +
    836838 * Polynomial.X ^ 3 + 277371 * Polynomial.X ^ 4
  refine ⟨Polynomial.C (11864400 : ℂ)⁻¹ * A0, Polynomial.C (11864400 : ℂ)⁻¹ * B0, ?_⟩
  have hP : nodalCubicElimPoly ![1, 2] = 9 * Polynomial.X ^ 5 + 33 * Polynomial.X ^ 4 +
      28 * Polynomial.X ^ 3 - 48 * Polynomial.X ^ 2 - 60 * Polynomial.X - 12 := by
    rw [nodalCubicElimPoly_expanded]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_sub, map_mul, map_pow, map_ofNat,
      map_one]; ring
  have hdP : (nodalCubicElimPoly ![1, 2]).derivative = 45 * Polynomial.X ^ 4 +
      132 * Polynomial.X ^ 3 + 84 * Polynomial.X ^ 2 - 96 * Polynomial.X - 60 := by
    rw [hP]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_mul,
      Polynomial.derivative_X_pow, Polynomial.derivative_X, Polynomial.derivative_ofNat,
      Polynomial.C_ofNat, Nat.cast_ofNat]; ring
  have hbez : A0 * nodalCubicElimPoly ![1, 2] + B0 * (nodalCubicElimPoly ![1, 2]).derivative =
      (11864400 : Polynomial ℂ) := by rw [hdP, hP]; dsimp only [A0, B0]; ring
  have hmul : Polynomial.C (11864400 : ℂ)⁻¹ * A0 * nodalCubicElimPoly ![1, 2] +
      Polynomial.C (11864400 : ℂ)⁻¹ * B0 * (nodalCubicElimPoly ![1, 2]).derivative =
      Polynomial.C (11864400 : ℂ)⁻¹ *
        (A0 * nodalCubicElimPoly ![1, 2] + B0 * (nodalCubicElimPoly ![1, 2]).derivative) := by ring
  rw [hmul, hbez, ← Polynomial.C_ofNat, ← map_mul, inv_mul_cancel₀ (by norm_num), map_one]

private noncomputable def nodalCubicDiscriminantPoly : MvPolynomial (Fin 2) ℂ :=
  X 1 * (3 * X 0 + 2) * (X 0 ^ 2 - X 1 ^ 2) *
    Polynomial.resultant nodalCubicGenericElimPoly nodalCubicGenericElimPoly.derivative 5 4

private theorem eval_nodalCubicDiscriminantPoly (u : Fin 2 → ℂ) :
    eval u nodalCubicDiscriminantPoly = u 1 * (3 * u 0 + 2) * (u 0 ^ 2 - u 1 ^ 2) *
      Polynomial.resultant (nodalCubicElimPoly u) (nodalCubicElimPoly u).derivative 5 4 := by
  have hmap : nodalCubicGenericElimPoly.map (eval u) = nodalCubicElimPoly u := by
    simp [nodalCubicGenericElimPoly, nodalCubicElimPoly]
  have hres : eval u (Polynomial.resultant nodalCubicGenericElimPoly
      nodalCubicGenericElimPoly.derivative 5 4) =
      Polynomial.resultant (nodalCubicElimPoly u) (nodalCubicElimPoly u).derivative 5 4 := by
    rw [← Polynomial.resultant_map_map, ← Polynomial.derivative_map, hmap]
  rw [nodalCubicDiscriminantPoly, map_mul, hres]
  simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, eval_X]

private theorem eval_oneTwo_nodalCubicDiscriminantPoly_ne_zero :
    eval ![1, 2] nodalCubicDiscriminantPoly ≠ 0 := by
  rw [eval_nodalCubicDiscriminantPoly]
  have hres_ne : Polynomial.resultant (nodalCubicElimPoly ![1, 2])
      (nodalCubicElimPoly ![1, 2]).derivative 5 4 ≠ 0 := by
    rw [← natDegree_nodalCubicElimPoly ![1, 2], ← natDegree_derivative_nodalCubicElimPoly ![1, 2]]
    change Polynomial.resultant (nodalCubicElimPoly ![1, 2])
      (nodalCubicElimPoly ![1, 2]).derivative ≠ 0
    rw [ne_eq, Polynomial.resultant_eq_zero_iff, not_and_or, not_not]
    exact Or.inr isCoprime_nodalCubicElimPoly_oneTwo
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) hres_ne <;> norm_num

private theorem mem_unitEDCriticalSet_nodalCubic_iff {u x : Fin 2 → ℂ} :
    x ∈ unitEDCriticalSet ![nodalCubicLeftKernelPoly] 1 u ↔ x ≠ 0 ∧ x 1 ^ 2 = x 0 ^ 2 * (x 0 + 1) ∧
      x 1 * (3 * x 0 ^ 2 + 4 * x 0 - 2 * u 0) = u 1 * x 0 * (3 * x 0 + 2) := by
  let f : Fin 1 → MvPolynomial (Fin 2) ℂ := ![nodalCubicLeftKernelPoly]
  rw [unitEDCriticalSet_def, mem_weightedEDCriticalSet_iff, isWeightedEDCriticalPoint_iff,
    Set.mem_sdiff, zeroLocus_jacobiSingularIdeal_nodalCubicLeftKernelPoly, Set.mem_singleton_iff]
  have hzero_iff : x ∈ zeroLocus ℂ (Ideal.span (Set.range f)) ↔ x 1 ^ 2 = x 0 ^ 2 * (x 0 + 1) := by
    rw [zeroLocus_span, Set.mem_ofPred_eq, Set.forall_mem_range, Fin.forall_fin_one]
    simp only [f, Matrix.cons_val_zero, aeval_eq_eval, eval_nodalCubicLeftKernelPoly]
    exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
  have htan_iff (v : Fin 2 → ℂ) : v ∈ zariskiTangentSubspace f x ↔
      (-3 * x 0 ^ 2 - 2 * x 0) * v 0 + 2 * x 1 * v 1 = 0 := by
    rw [mem_zariskiTangentSubspace_iff, funext_iff, Fin.forall_fin_one]
    simp [f, Matrix.mulVec, dotProduct, Fin.sum_univ_two, TauCeti.jacobiMatrixAt_apply]
  refine ⟨fun ⟨⟨hx0, hxne⟩, horth⟩ ↦ ?_, fun ⟨hxne, hcubic, hrel⟩ ↦ ?_⟩
  · have hwtan : (![2 * x 1, 3 * x 0 ^ 2 + 2 * x 0] : Fin 2 → ℂ) ∈ zariskiTangentSubspace f x := by
      rw [htan_iff]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    have hsum := horth _ hwtan
    simp only [Fin.sum_univ_two, Pi.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hsum
    exact ⟨hxne, hzero_iff.mp hx0, by linear_combination hsum / 2⟩
  · have hx0 := hzero_iff.mpr hcubic; refine ⟨⟨hx0, hxne⟩, fun v hv ↦ ?_⟩
    have hv_eq := (htan_iff v).mp hv; simp only [Fin.sum_univ_two, Pi.one_apply]
    by_cases h1 : 2 * x 1 = 0
    · have hx1 : x 1 = 0 := (mul_eq_zero.mp h1).resolve_left two_ne_zero
      have h0 : -3 * x 0 ^ 2 - 2 * x 0 ≠ 0 := fun h0 ↦ hxne <| by
        have hsing : x ∈ zeroLocus ℂ (jacobiSingularIdeal f 1) :=
          (mem_zeroLocus_jacobiSingularIdeal_fin_one_iff f x).mpr
            ⟨hx0, fun j ↦ by fin_cases j; exacts [by simpa [f] using h0, by simpa [f] using h1]⟩
        rwa [zeroLocus_jacobiSingularIdeal_nodalCubicLeftKernelPoly, Set.mem_singleton_iff] at hsing
      have hv0 : v 0 = 0 := (mul_eq_zero.mp (by rw [h1, zero_mul, add_zero] at hv_eq; exact hv_eq)
        ).resolve_left h0
      rw [hx1] at hrel
      have hprod : (-3 * x 0 ^ 2 - 2 * x 0) *
          (2 * 1 * (x 0 - u 0) * v 0 + 2 * 1 * (x 1 - u 1) * v 1) = 0 := by
        rw [hv0, hx1]; linear_combination -2 * v 1 * hrel
      exact (mul_eq_zero.mp hprod).resolve_left h0
    · have hprod : (2 * x 1) * (2 * 1 * (x 0 - u 0) * v 0 + 2 * 1 * (x 1 - u 1) * v 1) = 0 := by
        linear_combination 2 * (x 1 - u 1) * hv_eq + 2 * v 0 * hrel
      exact (mul_eq_zero.mp hprod).resolve_left h1

private noncomputable def nodalCubicCriticalEquivRoots {u : Fin 2 → ℂ}
    (hu : eval u nodalCubicDiscriminantPoly ≠ 0) :
    unitEDCriticalSet ![nodalCubicLeftKernelPoly] 1 u ≃
      ((nodalCubicElimPoly u).roots.toFinset : Set ℂ) := by
  rw [eval_nodalCubicDiscriminantPoly] at hu
  have hu123 := left_ne_zero_of_mul hu; have hu12 := left_ne_zero_of_mul hu123
  have hu1 := left_ne_zero_of_mul hu12; have hu0 := right_ne_zero_of_mul hu12
  have hudiff := right_ne_zero_of_mul hu123
  have hP0 : nodalCubicElimPoly u ≠ 0 := fun h0 ↦ by
    have hdeg := natDegree_nodalCubicElimPoly u; rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  have hroot_iff (t : ℂ) : t ∈ ((nodalCubicElimPoly u).roots.toFinset : Set ℂ) ↔
      (t + 1) * (3 * t ^ 2 + 4 * t - 2 * u 0) ^ 2 - u 1 ^ 2 * (3 * t + 2) ^ 2 = 0 := by
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
    simp [nodalCubicElimPoly]
  have ht_ne_zero {t : ℂ} (ht : t ∈ ((nodalCubicElimPoly u).roots.toFinset : Set ℂ)) : t ≠ 0 := by
    rintro rfl
    have h4 : (4 : ℂ) * (u 0 ^ 2 - u 1 ^ 2) = 0 := by linear_combination (hroot_iff 0).mp ht
    exact hudiff ((mul_eq_zero.mp h4).resolve_left (by norm_num))
  have ht_denom {t : ℂ} (ht : t ∈ ((nodalCubicElimPoly u).roots.toFinset : Set ℂ)) :
      3 * t ^ 2 + 4 * t - 2 * u 0 ≠ 0 := fun hd ↦ by
    have h0 := (hroot_iff t).mp ht
    rw [hd, zero_pow two_ne_zero, mul_zero, zero_sub, neg_eq_zero, mul_eq_zero] at h0
    have ht3 := eq_zero_of_pow_eq_zero (h0.resolve_left (pow_ne_zero 2 hu1))
    have hcomb : (2 : ℂ) * (3 * u 0 + 2) = 0 := by linear_combination ht3 * (3 * t + 2) - 3 * hd
    exact hu0 ((mul_eq_zero.mp hcomb).resolve_left two_ne_zero)
  have hx0_mem_roots (x : unitEDCriticalSet ![nodalCubicLeftKernelPoly] 1 u) :
      x.1 0 ∈ ((nodalCubicElimPoly u).roots.toFinset : Set ℂ) := by
    obtain ⟨hxne, hcubic, hrel⟩ := mem_unitEDCriticalSet_nodalCubic_iff.mp x.2
    have hx0_ne : x.1 0 ≠ 0 := fun hx0 ↦ hxne <| funext fun i ↦ by
      have hx1 : x.1 1 = 0 := by simpa [hx0] using hcubic
      fin_cases i <;> assumption
    rw [hroot_iff]
    have hsq : x.1 0 ^ 2 * ((x.1 0 + 1) * (3 * x.1 0 ^ 2 + 4 * x.1 0 - 2 * u 0) ^ 2 -
        u 1 ^ 2 * (3 * x.1 0 + 2) ^ 2) = 0 := by
      linear_combination -(3 * x.1 0 ^ 2 + 4 * x.1 0 - 2 * u 0) ^ 2 * hcubic +
        (x.1 1 * (3 * x.1 0 ^ 2 + 4 * x.1 0 - 2 * u 0) + u 1 * x.1 0 * (3 * x.1 0 + 2)) * hrel
    exact (mul_eq_zero.mp hsq).resolve_left (pow_ne_zero 2 hx0_ne)
  refine
    { toFun := fun x ↦ ⟨x.1 0, hx0_mem_roots x⟩
      invFun := fun t ↦ ⟨![t.1, u 1 * t.1 * (3 * t.1 + 2) / (3 * t.1 ^ 2 + 4 * t.1 - 2 * u 0)], ?_⟩
      left_inv := fun x ↦ ?_
      right_inv := fun _ ↦ Subtype.ext rfl }
  · rw [mem_unitEDCriticalSet_nodalCubic_iff]
    have hden := ht_denom t.2; have hrt := (hroot_iff t.1).mp t.2
    refine ⟨fun h ↦ ht_ne_zero t.2 (by simpa using congr_fun h 0), ?_, ?_⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hden)]; linear_combination -t.1 ^ 2 * hrt
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; exact div_mul_cancel₀ _ hden
  · obtain ⟨_, _, hrel⟩ := mem_unitEDCriticalSet_nodalCubic_iff.mp x.2
    ext i; fin_cases i
    · rfl
    · exact (eq_div_of_mul_eq (ht_denom (hx0_mem_roots x)) hrel).symm

/-- **Unit ED Degree of the Plane Nodal Cubic (`5`)**: outside a nonzero discriminant polynomial
`Δ ∈ MvPolynomial (Fin 2) ℂ`, `unitEDCriticalSet ![nodalCubicLeftKernelPoly] 1 u` is finite of
constant cardinality `5`. -/
theorem hasConstantWeightedEDDegree_nodalCubicLeftKernelPoly :
    HasConstantWeightedEDDegree ![nodalCubicLeftKernelPoly] 1 1 5 := by
  refine ⟨nodalCubicDiscriminantPoly,
    fun h0 ↦ eval_oneTwo_nodalCubicDiscriminantPoly_ne_zero (by simp [h0]), fun u hu ↦ ?_⟩
  let e := nodalCubicCriticalEquivRoots hu
  have hres : Polynomial.resultant (nodalCubicElimPoly u)
      (nodalCubicElimPoly u).derivative 5 4 ≠ 0 := by
    rw [eval_nodalCubicDiscriminantPoly] at hu; exact right_ne_zero_of_mul hu
  have hcop : IsCoprime (nodalCubicElimPoly u) (nodalCubicElimPoly u).derivative := by
    have hd1 := natDegree_nodalCubicElimPoly u
    rw [← hd1, ← natDegree_derivative_nodalCubicElimPoly u] at hres
    change Polynomial.resultant (nodalCubicElimPoly u) (nodalCubicElimPoly u).derivative ≠ 0 at hres
    by_contra hncop
    have hP0 : nodalCubicElimPoly u ≠ 0 := fun h0 ↦ by
      rw [h0, Polynomial.natDegree_zero] at hd1; omega
    exact hres (Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl hP0, hncop⟩)
  have hfin : (unitEDCriticalSet ![nodalCubicLeftKernelPoly] 1 u).Finite := by
    rw [← Set.finite_coe_iff]; exact Finite.of_equiv _ e.symm
  refine ⟨hfin, ?_⟩; rw [unitEDCriticalSet_def] at e
  rw [Set.ncard_congr' e, Set.ncard_coe_finset,
    Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hcop),
    IsAlgClosed.card_roots_eq_natDegree, natDegree_nodalCubicElimPoly]

/-- The unit Euclidean distance degree of `![nodalCubicLeftKernelPoly]` at codimension `1` is `5`.
-/
theorem unitEDDegree_nodalCubicLeftKernelPoly :
    unitEDDegree ![nodalCubicLeftKernelPoly] 1 = 5 :=
  hasConstantWeightedEDDegree_nodalCubicLeftKernelPoly.unitEDDegree_eq

/-- At `![1, 2]`, `unitEDCriticalSet ![nodalCubicLeftKernelPoly] 1 ![1, 2]` is finite. -/
theorem finite_unitEDCriticalSet_nodalCubicLeftKernelPoly :
    (unitEDCriticalSet ![nodalCubicLeftKernelPoly] 1 ![1, 2]).Finite := by
  rw [← Set.finite_coe_iff]
  exact Finite.of_equiv _
    (nodalCubicCriticalEquivRoots eval_oneTwo_nodalCubicDiscriminantPoly_ne_zero).symm

/-- At `![1, 2]`, `unitEDCriticalSet ![nodalCubicLeftKernelPoly] 1 ![1, 2]` has cardinality `5`. -/
theorem ncard_unitEDCriticalSet_nodalCubicLeftKernelPoly :
    (unitEDCriticalSet ![nodalCubicLeftKernelPoly] 1 ![1, 2]).ncard = 5 := by
  rw [Set.ncard_congr'
      (nodalCubicCriticalEquivRoots eval_oneTwo_nodalCubicDiscriminantPoly_ne_zero),
    Set.ncard_coe_finset,
    Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots isCoprime_nodalCubicElimPoly_oneTwo),
    IsAlgClosed.card_roots_eq_natDegree, natDegree_nodalCubicElimPoly]

private theorem finite_zeroLocus_jacobiSingularIdeal_nodalCubicLeftKernelPoly :
    (zeroLocus ℂ (jacobiSingularIdeal ![nodalCubicLeftKernelPoly] 1)).Finite := by
  rw [zeroLocus_jacobiSingularIdeal_nodalCubicLeftKernelPoly]; exact Set.finite_singleton 0

/-- Every solution in `unitLeftKernelSolutionSet ![nodalCubicLeftKernelPoly] ![1, 2]` is isolated.
-/
theorem finite_unitLeftKernelSolutionSet_nodalCubicLeftKernelPoly :
    (unitLeftKernelSolutionSet ![nodalCubicLeftKernelPoly] ![1, 2]).Finite :=
  (unitLeftKernelSolutionSet_ncard_eq_add_singular two_ne_zero
    oneTwo_notMem_jacobiSingularIdeal_nodalCubicLeftKernelPoly
    finite_unitEDCriticalSet_nodalCubicLeftKernelPoly
    finite_zeroLocus_jacobiSingularIdeal_nodalCubicLeftKernelPoly).1

/-- At `![1, 2]`, `unitLeftKernelSolutionSet ![nodalCubicLeftKernelPoly] ![1, 2]` has cardinality
`6`. -/
theorem ncard_unitLeftKernelSolutionSet_nodalCubicLeftKernelPoly :
    (unitLeftKernelSolutionSet ![nodalCubicLeftKernelPoly] ![1, 2]).ncard = 6 := by
  rw [(unitLeftKernelSolutionSet_ncard_eq_add_singular two_ne_zero
      oneTwo_notMem_jacobiSingularIdeal_nodalCubicLeftKernelPoly
      finite_unitEDCriticalSet_nodalCubicLeftKernelPoly
      finite_zeroLocus_jacobiSingularIdeal_nodalCubicLeftKernelPoly).2,
    ncard_unitEDCriticalSet_nodalCubicLeftKernelPoly,
    ncard_zeroLocus_jacobiSingularIdeal_nodalCubicLeftKernelPoly]

/-- **Nodal Cubic Left-Kernel Discrepancy**: for the irreducible complete-intersection nodal cubic
`nodalCubicLeftKernelPoly` and real data point `![1, 2]` outside the curve, all projective
left-kernel solutions are isolated, yet their count (`6`) differs from `unitEDDegree` (`5`). -/
theorem ncard_unitLeftKernel_ne_unitEDDegree_nodalCubic :
    (unitLeftKernelSolutionSet ![nodalCubicLeftKernelPoly] ![1, 2]).ncard ≠
      unitEDDegree ![nodalCubicLeftKernelPoly] 1 := by
  rw [ncard_unitLeftKernelSolutionSet_nodalCubicLeftKernelPoly,
    unitEDDegree_nodalCubicLeftKernelPoly]; decide

end NodalCubicCounterexample

end Papers.arxiv_2607_13277
