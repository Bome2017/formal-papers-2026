module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin T. Luu, "Weyl orbit particles",
   arXiv:2606.23887, https://arxiv.org/abs/2606.23887, DOI:
   https://doi.org/10.1088/1751-8121/ae02cd. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2606_23887.CarterWeyl

/-!
# The Carter--Weyl Eigenspace Correspondence

This module formalizes the eigenvector equations
`(\ref{partial-signed-equatio})`--`(\ref{M-equation})` and the eigenspace isomorphism
`CarterRoots.carterWeyl_eigenspaceEquiv` (Theorem `\ref{Carter-Weyl-theorem}` (ii)) from Section 2
of Martin T. Luu, *Weyl orbit particles* (`arXiv:2606.23887`, `JPA-Toda-mathematics-revised.tex`).

## Main declarations

* `Papers.arxiv_2606_23887.CarterRoots.qPlus`,
  `Papers.arxiv_2606_23887.CarterRoots.qMinus`: the signed partial eigenvector sums `q_\pm`.
* `Papers.arxiv_2606_23887.CarterRoots.sum_mul_carterMatrix_of_ne_sign`: equation
  `(\ref{partial-signed-equatio})`.
* `Papers.arxiv_2606_23887.CarterRoots.sum_sign_mul_vecMul_carterMatrix`: equation
  `(\ref{signed-eigenvector-equation})` reflecting `c \mapsto 4 - c`.
* `Papers.arxiv_2606_23887.CarterRoots.sigmaPlus_qMinus_of_leftEig`,
  `Papers.arxiv_2606_23887.CarterRoots.sigmaMinus_qPlus_of_leftEig`: the `\sigma_\pm` action on
  `q_\mp` yielding the `2 \times 2` matrix `(\ref{M-equation})`.
* `Papers.arxiv_2606_23887.CarterRoots.carterWeylFun`: the linear map
  `(x_1, \dots, x_r) \mapsto \sum_j x_j e^{c_j i \theta / 4} \xi_j`.
* `Papers.arxiv_2606_23887.CarterRoots.carterWeylFun_mem_eigenspace_iff`: key algebraic
  equivalence characterizing right `e^{i\theta}`-eigenvectors of `\sigma` via left
  `(2 - 2\cos(\theta/2))`-eigenvectors of `K`.
* `Papers.arxiv_2606_23887.CarterRoots.carterWeyl_eigenspaceEquiv`: Theorem
  `\ref{Carter-Weyl-theorem}` (ii), linear equivalence between the left
  `(2 - 2\cos(\theta/2))`-eigenspace of `K` and the right `e^{i\theta}`-eigenspace of `\sigma`.

## Source correspondence

* Equations `(\ref{partial-signed-equatio})`, `(\ref{signed-eigenvector-equation})`, and
  `(\ref{M-equation})` (`JPA-Toda-mathematics-revised.tex:207-239`):
  `CarterRoots.sum_mul_carterMatrix_of_ne_sign`,
  `CarterRoots.sum_sign_mul_vecMul_carterMatrix`,
  `CarterRoots.sigmaPlus_qMinus_of_leftEig`, `CarterRoots.sigmaMinus_qPlus_of_leftEig`.
* Theorem `\ref{Carter-Weyl-theorem}` (ii) (`JPA-Toda-mathematics-revised.tex:137-140,266-272`):
  `CarterRoots.carterWeylFun`, `CarterRoots.carterWeylFun_mem_eigenspace_iff`,
  `CarterRoots.carterWeyl_eigenspaceEquiv`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2606_23887

open Complex Matrix RootPairing Submodule
open scoped Matrix

/-! ### 1. Signed Partial Sums and the `M`-Plane Equations -/

section EigenspaceCorrespondence

variable {ι M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {P : RootPairing ι ℂ M N} {σ : P.weylGroup}

namespace CarterRoots

/-- Partial eigenvector sum `q_+ = \sum_{i \in +} x_i \xi_i`
(`JPA-Toda-mathematics-revised.tex:217`). -/
noncomputable def qPlus (cr : CarterRoots P σ) (x : Fin (Module.finrank ℂ M) → ℂ) : M :=
  ∑ i : Fin (Module.finrank ℂ M) with cr.isPlus i, x i • P.root (cr.idx i)

/-- Partial eigenvector sum `q_- = \sum_{i \in -} x_i \xi_i`
(`JPA-Toda-mathematics-revised.tex:217`). -/
noncomputable def qMinus (cr : CarterRoots P σ) (x : Fin (Module.finrank ℂ M) → ℂ) : M :=
  ∑ i : Fin (Module.finrank ℂ M) with !cr.isPlus i, x i • P.root (cr.idx i)

theorem qPlus_add_qMinus (cr : CarterRoots P σ) (x : Fin (Module.finrank ℂ M) → ℂ) :
    cr.qPlus x + cr.qMinus x =
      ∑ i : Fin (Module.finrank ℂ M), x i • P.root (cr.idx i) := by
  simpa [qPlus, qMinus] using
    Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ cr.isPlus i)
      (fun i ↦ x i • P.root (cr.idx i))

/-- Equation `(\ref{partial-signed-equatio})`: sum over the opposite sign block of a left
`K`-matrix action equals `(x K)_j - 2 x_j` (`JPA-Toda-mathematics-revised.tex:207-210`). -/
theorem sum_mul_carterMatrix_of_ne_sign (cr : CarterRoots P σ)
    (x : Fin (Module.finrank ℂ M) → ℂ) (j : Fin (Module.finrank ℂ M)) :
    (∑ i : Fin (Module.finrank ℂ M) with cr.isPlus i != cr.isPlus j, x i * cr.carterMatrix i j) =
      (x ᵥ* cr.carterMatrix) j - 2 * x j := by
  classical
  have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i ↦ cr.isPlus i != cr.isPlus j) (fun i ↦ x i * cr.carterMatrix i j)).symm
  have hdiag : (∑ i : Fin (Module.finrank ℂ M) with ¬(cr.isPlus i != cr.isPlus j),
      x i * cr.carterMatrix i j) = 2 * x j := by
    rw [Finset.sum_eq_single j]
    · simp [mul_comm]
    · intro i hi hij
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, bne_iff_ne, ne_eq, not_not] at hi
      rw [cr.carterMatrix_eq_zero_of_ne_of_sign_eq hij hi, mul_zero]
    · intro hj'
      simp at hj'
  change (∑ i with (cr.isPlus i != cr.isPlus j), x i * cr.carterMatrix i j) =
    (∑ i, x i * cr.carterMatrix i j) - 2 * x j
  rw [hpart, hdiag, add_sub_cancel_right]

/-- Equation `(\ref{signed-eigenvector-equation})`: flipping the coordinates by `c_i` reflects
the left eigenvalue `c` of `K` into `4 - c` (`JPA-Toda-mathematics-revised.tex:212-215`). -/
theorem sum_sign_mul_vecMul_carterMatrix (cr : CarterRoots P σ)
    {x : Fin (Module.finrank ℂ M) → ℂ} {c : ℂ} (hx : x ᵥ* cr.carterMatrix = c • x)
    (j : Fin (Module.finrank ℂ M)) :
    ((fun i ↦ cr.sign i * x i) ᵥ* cr.carterMatrix) j = (4 - c) * (cr.sign j * x j) := by
  classical
  have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i ↦ cr.isPlus i != cr.isPlus j) (fun i ↦ (cr.sign i * x i) * cr.carterMatrix i j)).symm
  have hsame : (∑ i : Fin (Module.finrank ℂ M) with ¬(cr.isPlus i != cr.isPlus j),
      (cr.sign i * x i) * cr.carterMatrix i j) = 2 * (cr.sign j * x j) := by
    rw [Finset.sum_eq_single j]
    · simp; ring
    · intro i hi hij
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, bne_iff_ne, ne_eq, not_not] at hi
      rw [cr.carterMatrix_eq_zero_of_ne_of_sign_eq hij hi, mul_zero]
    · intro hj'
      simp at hj'
  have hopp : (∑ i : Fin (Module.finrank ℂ M) with cr.isPlus i != cr.isPlus j,
      (cr.sign i * x i) * cr.carterMatrix i j) =
      -(cr.sign j) * ((x ᵥ* cr.carterMatrix) j - 2 * x j) := by
    rw [← cr.sum_mul_carterMatrix_of_ne_sign x j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, bne_iff_ne, ne_eq] at hi
    by_cases hij : cr.isPlus i = true <;> by_cases hjj : cr.isPlus j = true
    · exact absurd (hij.trans hjj.symm) hi
    · have hjf : cr.isPlus j = false := Bool.eq_false_iff.mpr hjj
      simp [hij, hjf]
    · have hif : cr.isPlus i = false := Bool.eq_false_iff.mpr hij
      simp [hif, hjj]
    · exact absurd ((Bool.eq_false_iff.mpr hij).trans (Bool.eq_false_iff.mpr hjj).symm) hi
  change (∑ i, (cr.sign i * x i) * cr.carterMatrix i j) = (4 - c) * (cr.sign j * x j)
  rw [hpart, hopp, hsame, hx, Pi.smul_apply, smul_eq_mul]
  ring

theorem sigmaPlus_qPlus (cr : CarterRoots P σ) (x : Fin (Module.finrank ℂ M) → ℂ) :
    cr.sigmaPlus • cr.qPlus x = -cr.qPlus x := by
  rw [qPlus, Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  rw [smul_comm, cr.sigmaPlus_root_of_isPlus hi, smul_neg]

theorem sigmaMinus_qMinus (cr : CarterRoots P σ) (x : Fin (Module.finrank ℂ M) → ℂ) :
    cr.sigmaMinus • cr.qMinus x = -cr.qMinus x := by
  rw [qMinus, Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true'] at hi
  rw [smul_comm, cr.sigmaMinus_root_of_not_isPlus hi, smul_neg]

private lemma sigmaPart_qOpp_aux (cr : CarterRoots P σ) (x : Fin (Module.finrank ℂ M) → ℂ)
    (b : Bool) (w : P.weylGroup)
    (hw : ∀ j, cr.isPlus j = !b →
      w • P.root (cr.idx j) = P.root (cr.idx j) -
        ∑ i : Fin (Module.finrank ℂ M) with cr.isPlus i == b,
          cr.carterMatrix j i • P.root (cr.idx i)) :
    w • (∑ j : Fin (Module.finrank ℂ M) with cr.isPlus j == !b, x j • P.root (cr.idx j)) =
      (∑ j : Fin (Module.finrank ℂ M) with cr.isPlus j == !b, x j • P.root (cr.idx j)) +
        (2 : ℂ) • (∑ i : Fin (Module.finrank ℂ M) with cr.isPlus i == b,
          x i • P.root (cr.idx i)) -
        ∑ i : Fin (Module.finrank ℂ M) with cr.isPlus i == b,
          (x ᵥ* cr.carterMatrix) i • P.root (cr.idx i) := by
  classical
  have h1 : w • (∑ j : Fin (Module.finrank ℂ M) with cr.isPlus j == !b, x j • P.root (cr.idx j)) =
      (∑ j : Fin (Module.finrank ℂ M) with cr.isPlus j == !b, x j • P.root (cr.idx j)) -
        ∑ i : Fin (Module.finrank ℂ M) with cr.isPlus i == b,
          (∑ j : Fin (Module.finrank ℂ M) with cr.isPlus j == !b,
            x j * cr.carterMatrix j i) • P.root (cr.idx i) := by
    rw [Finset.smul_sum]
    have hterm : (∑ j : Fin (Module.finrank ℂ M) with cr.isPlus j == !b,
        w • (x j • P.root (cr.idx j))) =
        ∑ j : Fin (Module.finrank ℂ M) with cr.isPlus j == !b,
          (x j • P.root (cr.idx j) -
            ∑ i : Fin (Module.finrank ℂ M) with cr.isPlus i == b,
              (x j * cr.carterMatrix j i) • P.root (cr.idx i)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq] at hj
      rw [smul_comm, hw j hj, smul_sub, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul]
    rw [hterm, Finset.sum_sub_distrib, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_smul]
  have h2 : (∑ i : Fin (Module.finrank ℂ M) with cr.isPlus i == b,
      (∑ j : Fin (Module.finrank ℂ M) with cr.isPlus j == !b,
        x j * cr.carterMatrix j i) • P.root (cr.idx i)) =
      ∑ i : Fin (Module.finrank ℂ M) with cr.isPlus i == b,
        ((x ᵥ* cr.carterMatrix) i - 2 * x i) • P.root (cr.idx i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq] at hi
    have hs := cr.sum_mul_carterMatrix_of_ne_sign x i
    have hfil : (Finset.univ.filter fun j : Fin (Module.finrank ℂ M) ↦ cr.isPlus j == !b) =
        Finset.univ.filter fun j : Fin (Module.finrank ℂ M) ↦ cr.isPlus j != cr.isPlus i := by
      ext j; rw [Finset.mem_filter, Finset.mem_filter, hi]; cases b <;> cases cr.isPlus j <;> simp
    rw [hfil, hs]
  rw [h1, h2]
  simp_rw [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum]
  abel

theorem sigmaPlus_qMinus_eq (cr : CarterRoots P σ) (x : Fin (Module.finrank ℂ M) → ℂ) :
    cr.sigmaPlus • cr.qMinus x =
      cr.qMinus x + (2 : ℂ) • cr.qPlus x -
        ∑ i : Fin (Module.finrank ℂ M) with cr.isPlus i,
          (x ᵥ* cr.carterMatrix) i • P.root (cr.idx i) := by
  have h := sigmaPart_qOpp_aux cr x true cr.sigmaPlus fun j hj ↦ by
    simpa only [beq_true] using cr.sigmaPlus_root_of_not_isPlus hj
  simpa only [qPlus, qMinus, beq_true, Bool.not_true, beq_false] using h

theorem sigmaMinus_qPlus_eq (cr : CarterRoots P σ) (x : Fin (Module.finrank ℂ M) → ℂ) :
    cr.sigmaMinus • cr.qPlus x =
      cr.qPlus x + (2 : ℂ) • cr.qMinus x -
        ∑ i : Fin (Module.finrank ℂ M) with !cr.isPlus i,
          (x ᵥ* cr.carterMatrix) i • P.root (cr.idx i) := by
  have h := sigmaPart_qOpp_aux cr x false cr.sigmaMinus fun j hj ↦ by
    simpa only [beq_false, Bool.not_eq_true'] using cr.sigmaMinus_root_of_isPlus hj
  simpa only [qPlus, qMinus, beq_false, Bool.not_false, beq_true, Bool.not_eq_true'] using h

/-- Equation `(\ref{M-equation})` left-part identity: `\sigma_+ q_- = q_- + (2 - c) q_+` when
`x K = c x` (`JPA-Toda-mathematics-revised.tex:229`). -/
theorem sigmaPlus_qMinus_of_leftEig (cr : CarterRoots P σ) {x : Fin (Module.finrank ℂ M) → ℂ}
    {c : ℂ} (hx : x ᵥ* cr.carterMatrix = c • x) :
    cr.sigmaPlus • cr.qMinus x = cr.qMinus x + (2 - c) • cr.qPlus x := by
  rw [cr.sigmaPlus_qMinus_eq, hx]
  have hsum : (∑ i : Fin (Module.finrank ℂ M) with cr.isPlus i,
      (c • x) i • P.root (cr.idx i)) = c • cr.qPlus x := by
    rw [qPlus, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, smul_smul]
  rw [hsum, sub_smul]
  abel

/-- Equation `(\ref{M-equation})` right-part identity: `\sigma_- q_+ = q_+ + (2 - c) q_-` when
`x K = c x` (`JPA-Toda-mathematics-revised.tex:231`). -/
theorem sigmaMinus_qPlus_of_leftEig (cr : CarterRoots P σ) {x : Fin (Module.finrank ℂ M) → ℂ}
    {c : ℂ} (hx : x ᵥ* cr.carterMatrix = c • x) :
    cr.sigmaMinus • cr.qPlus x = cr.qPlus x + (2 - c) • cr.qMinus x := by
  rw [cr.sigmaMinus_qPlus_eq, hx]
  have hsum : (∑ i : Fin (Module.finrank ℂ M) with !cr.isPlus i,
      (c • x) i • P.root (cr.idx i)) = c • cr.qMinus x := by
    rw [qMinus, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, smul_smul]
  rw [hsum, sub_smul]
  abel

/-! ### 2. The Carter--Weyl Map and Eigenspace Isomorphism -/

/-- The **Carter--Weyl map**
`(x_1, \dots, x_r) \mapsto \sum_{j=1}^r x_j e^{c_j i \theta / 4} \xi_j`
from Theorem `\ref{Carter-Weyl-theorem}` (ii) (`JPA-Toda-mathematics-revised.tex:139,269`). -/
noncomputable def carterWeylFun (cr : CarterRoots P σ) (θ : ℝ) :
    (Fin (Module.finrank ℂ M) → ℂ) →ₗ[ℂ] M where
  toFun x := ∑ j : Fin (Module.finrank ℂ M),
    (x j * Complex.exp (cr.sign j * ((θ : ℂ) / 4) * Complex.I)) • P.root (cr.idx j)
  map_add' x y := by
    simp only [Pi.add_apply, add_mul, add_smul, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, mul_assoc]

theorem carterWeylFun_apply (cr : CarterRoots P σ) (θ : ℝ)
    (x : Fin (Module.finrank ℂ M) → ℂ) :
    cr.carterWeylFun θ x = ∑ j : Fin (Module.finrank ℂ M),
      (x j * Complex.exp (cr.sign j * ((θ : ℂ) / 4) * Complex.I)) • P.root (cr.idx j) :=
  rfl

theorem carterWeylFun_eq_qPlus_add_qMinus (cr : CarterRoots P σ) (θ : ℝ)
    (x : Fin (Module.finrank ℂ M) → ℂ) :
    cr.carterWeylFun θ x =
      Complex.exp (((θ : ℂ) / 4) * Complex.I) • cr.qPlus x +
        Complex.exp (-(((θ : ℂ) / 4) * Complex.I)) • cr.qMinus x := by
  classical
  rw [carterWeylFun_apply,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ cr.isPlus j)]
  congr 1
  · rw [qPlus, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [cr.sign_pos hj, one_mul, smul_smul, mul_comm]
  · rw [qMinus, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true'] at hj
    rw [cr.sign_neg hj, neg_one_mul, neg_mul, smul_smul, mul_comm]

theorem exp_neg_mul_I_eq (α : ℝ) :
    Complex.exp (-((α : ℂ) * Complex.I)) =
      (Real.cos α : ℂ) - (Real.sin α : ℂ) * Complex.I := by
  have h : -((α : ℂ) * Complex.I) = ((-α : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg]
  push_cast
  ring

/-- Key algebraic equivalence for all `\theta \in \mathbb{R}`:
`\sigma \Lambda = e^{i\theta} \Lambda` for `\Lambda = \mathrm{carterWeylFun}\,\theta\,x`
iff `x` is a left `(2 - 2 \cos(\theta / 2))`-eigenvector of `K`
(`JPA-Toda-mathematics-revised.tex:138-140,266-272`). -/
theorem carterWeylFun_mem_eigenspace_iff [Finite ι] [P.IsRootSystem] [P.IsCrystallographic]
    [P.IsReduced] (cr : CarterRoots P σ) (hfull : weylReflectionLength P σ = Module.finrank ℂ M)
    (θ : ℝ) (x : Fin (Module.finrank ℂ M) → ℂ) :
    cr.carterWeylFun θ x ∈
        Module.End.eigenspace (P.weylGroupRootRep σ) (Complex.exp ((θ : ℂ) * Complex.I)) ↔
      x ᵥ* cr.carterMatrix = (2 - 2 * (Real.cos (θ / 2) : ℂ)) • x := by
  classical
  set t : ℂ := Complex.exp (((θ : ℂ) / 4) * Complex.I)
  have ht0 : t ≠ 0 := Complex.exp_ne_zero _
  have ht_inv : Complex.exp (-(((θ : ℂ) / 4) * Complex.I)) = t⁻¹ := Complex.exp_neg _
  have ht4 : t ^ 4 = Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  have hcos : t ^ 2 + t⁻¹ ^ 2 = 2 * (Real.cos (θ / 2) : ℂ) := by
    have h2 : t ^ 2 = Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hm2 : t⁻¹ ^ 2 = Complex.exp (-(((θ / 2 : ℝ) : ℂ) * Complex.I)) := by
      rw [← ht_inv, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [h2, hm2, Complex.exp_mul_I, exp_neg_mul_I_eq, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  rw [Module.End.mem_eigenspace_iff]
  change σ • cr.carterWeylFun θ x = Complex.exp ((θ : ℂ) * Complex.I) • cr.carterWeylFun θ x ↔ _
  have hprod_smul : (cr.sigmaPlus * cr.sigmaMinus) • cr.carterWeylFun θ x =
      σ • cr.carterWeylFun θ x :=
    congrArg (fun g : P.weylGroup ↦ g • cr.carterWeylFun θ x) cr.sigmaPlus_mul_sigmaMinus
  rw [← ht4, ← hprod_smul, mul_smul]
  have hstep : cr.sigmaPlus • (cr.sigmaMinus • cr.carterWeylFun θ x) =
      t ^ 4 • cr.carterWeylFun θ x ↔
      cr.sigmaMinus • cr.carterWeylFun θ x =
        t ^ 4 • (cr.sigmaPlus • cr.carterWeylFun θ x) := by
    constructor
    · intro h
      have h' := congrArg (fun v : M ↦ cr.sigmaPlus • v) h
      rwa [cr.sigmaPlus_smul_self, smul_comm] at h'
    · intro h
      rw [h, smul_comm, cr.sigmaPlus_smul_self]
  rw [hstep, carterWeylFun_eq_qPlus_add_qMinus, ht_inv, ← sub_eq_zero]
  let d : Fin (Module.finrank ℂ M) → ℂ := fun i ↦
    (x ᵥ* cr.carterMatrix) i - (2 - 2 * (Real.cos (θ / 2) : ℂ)) * x i
  let diffSum : M := ∑ i : Fin (Module.finrank ℂ M),
    ((if cr.isPlus i then t ^ 3 else -t) * d i) • P.root (cr.idx i)
  have hdiff : cr.sigmaMinus • (t • cr.qPlus x + t⁻¹ • cr.qMinus x) -
      t ^ 4 • (cr.sigmaPlus • (t • cr.qPlus x + t⁻¹ • cr.qMinus x)) = diffSum := by
    simp only [smul_add, smul_comm cr.sigmaMinus, smul_comm cr.sigmaPlus,
      cr.sigmaPlus_qPlus, cr.sigmaMinus_qMinus, cr.sigmaPlus_qMinus_eq, cr.sigmaMinus_qPlus_eq]
    have hRHS : diffSum =
        (∑ i : Fin (Module.finrank ℂ M) with cr.isPlus i, (t ^ 3 * d i) • P.root (cr.idx i)) +
        (∑ i : Fin (Module.finrank ℂ M) with !cr.isPlus i, (-t * d i) • P.root (cr.idx i)) := by
      dsimp [diffSum]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ cr.isPlus i)]
      congr 1
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp [hi]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true'] at hi
        simp [hi]
    have hcoeffP : t ^ 3 * (2 * (Real.cos (θ / 2) : ℂ)) - t - t ^ 5 = 0 := by
      have h2 := congrArg (fun z : ℂ ↦ t ^ 3 * z) hcos
      have h3 : t ^ 3 * t⁻¹ ^ 2 = t := by field_simp
      have h5 : t ^ 3 * t ^ 2 = t ^ 5 := by ring
      rw [mul_add, h5, h3] at h2
      linear_combination -h2
    have hcoeffM : t * (2 * (Real.cos (θ / 2) : ℂ)) - t ^ 3 - t⁻¹ = 0 := by
      have h1 := congrArg (fun z : ℂ ↦ t * z) hcos
      have h3 : t * t ^ 2 = t ^ 3 := by ring
      have hinv : t * t⁻¹ ^ 2 = t⁻¹ := by field_simp
      rw [mul_add, h3, hinv] at h1
      linear_combination -h1
    have hpartP : (∑ i : Fin (Module.finrank ℂ M) with cr.isPlus i,
        (t ^ 3 * d i) • P.root (cr.idx i)) =
        ∑ i : Fin (Module.finrank ℂ M) with cr.isPlus i,
          (t ^ 3 * (x ᵥ* cr.carterMatrix) i) • P.root (cr.idx i) +
        (t - 2 * t ^ 3 + t ^ 5) • cr.qPlus x := by
      rw [qPlus, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, ← add_smul]
      congr 1
      dsimp [d]
      linear_combination x i * hcoeffP
    have hpartM : (∑ i : Fin (Module.finrank ℂ M) with !cr.isPlus i,
        (-t * d i) • P.root (cr.idx i)) =
        (2 * t - t⁻¹ - t ^ 3) • cr.qMinus x -
        ∑ i : Fin (Module.finrank ℂ M) with !cr.isPlus i,
          (t * (x ᵥ* cr.carterMatrix) i) • P.root (cr.idx i) := by
      rw [qMinus, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, ← sub_smul]
      congr 1
      dsimp [d]
      linear_combination -(x i * hcoeffM)
    have hpSum4 :
        t ^ 4 • (t⁻¹ • ∑ i : Fin (Module.finrank ℂ M) with cr.isPlus i,
          (x ᵥ* cr.carterMatrix) i • P.root (cr.idx i)) =
          ∑ i : Fin (Module.finrank ℂ M) with cr.isPlus i,
            (t ^ 3 * (x ᵥ* cr.carterMatrix) i) • P.root (cr.idx i) := by
      rw [Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, smul_smul]
      have h4 : t ^ 4 * t⁻¹ = t ^ 3 := by field_simp
      rw [h4]
    have hmSum1 :
        t • (∑ i : Fin (Module.finrank ℂ M) with !cr.isPlus i,
          (x ᵥ* cr.carterMatrix) i • P.root (cr.idx i)) =
          ∑ i : Fin (Module.finrank ℂ M) with !cr.isPlus i,
            (t * (x ᵥ* cr.carterMatrix) i) • P.root (cr.idx i) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul]
    have ht2 : t * (2 : ℂ) = 2 * t := mul_comm t 2
    have hPow4 : t ^ 4 * t⁻¹ = t ^ 3 := by field_simp
    have hPow4_2 : t ^ 4 * (t⁻¹ * (2 : ℂ)) = 2 * t ^ 3 := by field_simp
    have hPow5 : t ^ 4 * t = t ^ 5 := by ring
    simp only [smul_neg, smul_add, smul_sub]
    rw [hpSum4, hmSum1, hRHS, hpartP, hpartM]
    simp only [add_smul, sub_smul, smul_smul, ht2, hPow4, hPow4_2, hPow5]
    abel
  rw [hdiff]
  have hli := Fintype.linearIndependent_iff.mp (cr.linearIndependent hfull)
  constructor
  · intro hz
    ext i
    have hi0 := hli _ hz i
    have hne : (if cr.isPlus i = true then t ^ 3 else -t) ≠ 0 := by
      cases cr.isPlus i <;> simp [ht0]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hi0).resolve_left hne)
  · intro hx
    dsimp [diffSum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi : d i = 0 := by
      dsimp [d]
      rw [hx, Pi.smul_apply, smul_eq_mul, sub_self]
    rw [hi, mul_zero, zero_smul]

/-- **Carter--Weyl correspondence (ii)**: for every `\theta \in \mathbb{R}`, the map
`x \mapsto \sum_j x_j e^{c_j i \theta / 4} \xi_j` restricts to a linear equivalence between the
left `(2 - 2\cos(\theta/2))`-eigenspace of the Carter matrix `K` and the right
`e^{i\theta}`-eigenspace of `\sigma` (`JPA-Toda-mathematics-revised.tex:137-140`). -/
noncomputable def carterWeyl_eigenspaceEquiv [Finite ι] [P.IsRootSystem]
    [P.IsCrystallographic] [P.IsReduced] (cr : CarterRoots P σ)
    (hfull : weylReflectionLength P σ = Module.finrank ℂ M) (θ : ℝ) :
    Module.End.eigenspace (cr.carterMatrixᵀ.toLin') (2 - 2 * (Real.cos (θ / 2) : ℂ)) ≃ₗ[ℂ]
      Module.End.eigenspace (P.weylGroupRootRep σ) (Complex.exp ((θ : ℂ) * Complex.I)) :=
  let heig : ∀ x : Fin (Module.finrank ℂ M) → ℂ,
      x ∈ Module.End.eigenspace (cr.carterMatrixᵀ.toLin') (2 - 2 * (Real.cos (θ / 2) : ℂ)) ↔
        x ᵥ* cr.carterMatrix = (2 - 2 * (Real.cos (θ / 2) : ℂ)) • x := fun x ↦ by
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, Matrix.mulVec_transpose]
  LinearEquiv.ofBijective
    (((cr.carterWeylFun θ).comp
      (Module.End.eigenspace (cr.carterMatrixᵀ.toLin')
        (2 - 2 * (Real.cos (θ / 2) : ℂ))).subtype).codRestrict _
      fun x ↦ (cr.carterWeylFun_mem_eigenspace_iff hfull θ x.1).mpr ((heig x.1).mp x.2))
    ⟨by
      intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      have hxy' : cr.carterWeylFun θ x = cr.carterWeylFun θ y := congrArg Subtype.val hxy
      rw [← sub_eq_zero, ← map_sub, cr.carterWeylFun_apply] at hxy'
      have hli := Fintype.linearIndependent_iff.mp (cr.linearIndependent hfull) _ hxy'
      ext j
      have hj := hli j
      simp only [Pi.sub_apply, mul_eq_zero, Complex.exp_ne_zero, or_false] at hj
      exact sub_eq_zero.mp hj,
    by
      rintro ⟨v, hv⟩
      have hv' : v = ∑ j : Fin (Module.finrank ℂ M),
          (cr.basis hfull).repr v j • P.root (cr.idx j) := by
        conv_lhs => rw [← (cr.basis hfull).sum_repr v]
        simp [cr.basis_apply]
      let x : Fin (Module.finrank ℂ M) → ℂ := fun j ↦
        (cr.basis hfull).repr v j * Complex.exp (-(cr.sign j * ((θ : ℂ) / 4) * Complex.I))
      have hx_map : cr.carterWeylFun θ x = v := by
        rw [carterWeylFun_apply]
        conv_rhs => rw [hv']
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [x]
        rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      have hx_mem :
          x ∈ Module.End.eigenspace (cr.carterMatrixᵀ.toLin')
            (2 - 2 * (Real.cos (θ / 2) : ℂ)) := by
        rw [heig, ← cr.carterWeylFun_mem_eigenspace_iff hfull θ x, hx_map]
        exact hv
      exact ⟨⟨x, hx_mem⟩, Subtype.ext hx_map⟩⟩

theorem carterWeyl_eigenspaceEquiv_apply [Finite ι] [P.IsRootSystem]
    [P.IsCrystallographic] [P.IsReduced] (cr : CarterRoots P σ)
    (hfull : weylReflectionLength P σ = Module.finrank ℂ M) (θ : ℝ)
    (x : Module.End.eigenspace (cr.carterMatrixᵀ.toLin') (2 - 2 * (Real.cos (θ / 2) : ℂ))) :
    (cr.carterWeyl_eigenspaceEquiv hfull θ x : M) = cr.carterWeylFun θ x.1 :=
  rfl

end CarterRoots

end EigenspaceCorrespondence

end Papers.arxiv_2606_23887
