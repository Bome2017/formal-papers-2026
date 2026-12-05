module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jielin Yang, Guosheng Fu, "An
   entropy-stable oscillation-eliminating dgsem for the euler equations on curvilinear meshes",
   arXiv:2602.16732 (v1), https://arxiv.org/abs/2602.16732. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SummationByParts.CurvilinearTensor
public import PaperLib.NumericalAnalysis.SummationByParts.GaussLobattoSBP
public import PaperLib.NumericalAnalysis.DiscontinuousGalerkin.NodalAdvection

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Reference LGL Elements, Quadrature Inner Products, and Discrete Metric Identities

Formalizes reference-element Gauss-Lobatto-Legendre (LGL) polynomial spaces, nodal
differentiation, summation-by-parts (SBP) identities, volume and boundary inner products, and
discrete metric identities from `arXiv:2602.16732` (`main_V2.tex` Section 2.3–2.4,
L552–728, `arXiv:2602.16732v1`) using standard Lean axioms on canonical `PaperLib` carriers.

## Main declarations

* `gllNodes`, `gllWeights`, `gllDiff`, `lemmaD_sbp`, `lemmaD_row_sum`, `lemmaD_weighted_col_sum`.
* `refLagrange2D`, `refPolyEval2D`, `qnRefSubmodule`, `mem_qnRefSubmodule_iff`, `nodalPartialXi`,
  `nodalPartialEta`, `hasDerivAt_refPolyEval2D_xi`, `hasDerivAt_refPolyEval2D_eta`.
* `refVolInner`, `refVolInner_eq_tensorScalarInner`, `refBdryInner`, `gridBdryTrace`,
  `refBdryInner_gridBdryTrace_eq_explicit`, `refBdryInner_eval_eq_explicit`.
* `SatisfiesDiscreteMetric2D`, `contravariantMetric2D`, `satisfiesDiscreteMetric2D_iff_tensor`,
  `satisfiesDiscreteMetric2D_of_nodalCoords`, `curvedBilinearX`, `curvedBilinearY`,
  `curvedBilinear_witness_two`.

## Source correspondence

* `main_V2.tex` Section 2.3–2.4.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_16732

open NumericalAnalysis.SummationByParts NumericalAnalysis.DiscontinuousGalerkin
open scoped Polynomial Matrix

/-! ### 1. Reference LGL Nodes, Weights, Differentiation Matrix, and SBP Lemma -/
section ReferenceGLL

/-- Reference Gauss-Lobatto-Legendre nodes on `[-1, 1]`. -/
noncomputable def gllNodes (N : ℕ) : Fin (N + 1) → ℝ := gllRefNodes N
theorem gllNodes_def (N : ℕ) : gllNodes N = gllRefNodes N := by rfl
@[simp, grind =] theorem gllNodes_apply (N : ℕ) (i : Fin (N + 1)) :
    gllNodes N i = gllRefNodes N i := by rfl

/-- Reference Gauss-Lobatto-Legendre quadrature weights on `[-1, 1]`. -/
noncomputable def gllWeights (N : ℕ) : Fin (N + 1) → ℝ := gllRefWeights N
theorem gllWeights_def (N : ℕ) : gllWeights N = gllRefWeights N := by rfl
@[simp, grind =] theorem gllWeights_apply (N : ℕ) (i : Fin (N + 1)) :
    gllWeights N i = gllRefWeights N i := by rfl

/-- Reference Gauss-Lobatto-Legendre nodal differentiation matrix on `[-1, 1]`. -/
noncomputable def gllDiff (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := gllDiffMatrix N
theorem gllDiff_def (N : ℕ) : gllDiff N = gllDiffMatrix N := by rfl
@[simp, grind =] theorem gllDiff_apply (N : ℕ) (i j : Fin (N + 1)) :
    gllDiff N i j = gllDiffMatrix N i j := by rfl

theorem gllNodes_zero (N : ℕ) : gllNodes N 0 = -1 := gllRefNodes_zero N
theorem gllNodes_last {N : ℕ} (hN : 1 ≤ N) : gllNodes N (Fin.last N) = 1 := gllRefNodes_last hN
theorem strictMono_gllNodes {N : ℕ} (hN : 1 ≤ N) : StrictMono (gllNodes N) :=
  strictMono_gllRefNodes hN
theorem injective_gllNodes (N : ℕ) : Function.Injective (gllNodes N) := injective_gllRefNodes N
theorem gllNodes_mem_Icc (N : ℕ) (i : Fin (N + 1)) : gllNodes N i ∈ Set.Icc (-1 : ℝ) 1 :=
  gllRefNodes_mem_Icc N i
theorem gllWeights_pos {N : ℕ} (hN : 1 ≤ N) (i : Fin (N + 1)) : 0 < gllWeights N i :=
  gllRefWeights_pos hN i
theorem sum_gllWeights {N : ℕ} (hN : 1 ≤ N) : ∑ i : Fin (N + 1), gllWeights N i = 2 :=
  sum_gllRefWeights hN
theorem gllDiff_mulVec_eval_poly {N : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ N) :
    (gllDiff N) *ᵥ (fun i ↦ p.eval (gllNodes N i)) =
      fun i ↦ p.derivative.eval (gllNodes N i) := gllDiffMatrix_mulVec_eval_poly hp
theorem gllDiff_eval_poly {N : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ N) (i : Fin (N + 1)) :
    ∑ j : Fin (N + 1), gllDiff N i j * p.eval (gllNodes N j) = p.derivative.eval (gllNodes N i) :=
  congr_fun (gllDiff_mulVec_eval_poly hp) i
theorem isFSBPOperator_gllNodes {N : ℕ} (hN : 1 ≤ N) :
    IsFSBPOperator (polySubmodule N) (gllNodes N) (gllWeights N) (gllDiff N) :=
  isFSBPOperator_gll hN

/-- Summation-by-parts identity for the reference LGL differentiation matrix (`1 ≤ N`). -/
theorem lemmaD_sbp {N : ℕ} (hN : 1 ≤ N) (i j : Fin (N + 1)) :
    gllWeights N i * gllDiff N i j + gllWeights N j * gllDiff N j i =
      (if i = Fin.last N ∧ j = Fin.last N then 1 else 0) - (if i = 0 ∧ j = 0 then 1 else 0) := by
  have hne : (0 : Fin (N + 1)) ≠ Fin.last N := Fin.ext_iff.not.mpr (by simp; omega)
  have hsbp := congr_fun (congr_fun (gll_sbp_identity hN) i) j
  rw [Matrix.add_apply, Matrix.transpose_apply, stiffnessMatrix_apply, stiffnessMatrix_apply,
    sbpBoundaryOp_eq_outer_sub hN, Matrix.sub_apply, Matrix.vecMulVec_apply,
    Matrix.vecMulVec_apply] at hsbp
  rw [gllWeights_apply, gllWeights_apply, gllDiff_apply, gllDiff_apply, hsbp]
  by_cases hiL : i = Fin.last N <;> by_cases hjL : j = Fin.last N <;>
    by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0 <;>
      simp [hiL, hjL, hi0, hj0, hne, hne.symm]

/-- Zero row-sum identity for the reference LGL differentiation matrix. -/
theorem lemmaD_row_sum (N : ℕ) (i : Fin (N + 1)) : ∑ j : Fin (N + 1), gllDiff N i j = 0 :=
  sum_gllDiffMatrix_row N i

/-- Weighted column-sum identity for the reference LGL differentiation matrix (`1 ≤ N`). -/
theorem lemmaD_weighted_col_sum {N : ℕ} (hN : 1 ≤ N) (j : Fin (N + 1)) :
    ∑ i : Fin (N + 1), gllWeights N i * gllDiff N i j =
      (if j = Fin.last N then 1 else 0) - (if j = 0 then 1 else 0) := by
  have hne : (0 : Fin (N + 1)) ≠ Fin.last N := Fin.ext_iff.not.mpr (by simp; omega)
  have hsum : ∑ i : Fin (N + 1),
      (gllWeights N i * gllDiff N i j + gllWeights N j * gllDiff N j i) =
      ∑ i : Fin (N + 1), ((if i = Fin.last N ∧ j = Fin.last N then (1 : ℝ) else 0) -
        (if i = 0 ∧ j = 0 then 1 else 0)) := Finset.sum_congr rfl fun i _ ↦ lemmaD_sbp hN i j
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, lemmaD_row_sum, mul_zero, add_zero,
    Finset.sum_sub_distrib] at hsum
  by_cases hL : j = Fin.last N <;> by_cases h0 : j = 0
  · subst hL; exact absurd h0 hne.symm
  · subst hL; simpa [hne, hne.symm] using hsum
  · subst h0; simpa [hne] using hsum
  · simpa [hL, h0] using hsum

end ReferenceGLL

/-! ### 2. Tensor-Product Polynomial Space on the Reference Element -/
section TensorPoly2D

/-- Two-dimensional tensor-product Lagrange basis polynomial on the reference LGL grid. -/
noncomputable def refLagrange2D (N : ℕ) (ij : Fin (N + 1) × Fin (N + 1)) (ξ η : ℝ) : ℝ :=
  tensorLagrange2D (gllNodes N) (gllNodes N) ij ξ η
theorem refLagrange2D_def (N : ℕ) (ij : Fin (N + 1) × Fin (N + 1)) :
    refLagrange2D N ij = tensorLagrange2D (gllNodes N) (gllNodes N) ij := by rfl
@[simp, grind =] theorem refLagrange2D_apply (N : ℕ) (ij : Fin (N + 1) × Fin (N + 1)) (ξ η : ℝ) :
    refLagrange2D N ij ξ η = tensorLagrange2D (gllNodes N) (gllNodes N) ij ξ η := by rfl

theorem refLagrange2D_node (N : ℕ) (ij kl : Fin (N + 1) × Fin (N + 1)) :
    refLagrange2D N ij (gllNodes N kl.1) (gllNodes N kl.2) = if ij = kl then 1 else 0 :=
  tensorLagrange2D_node (injective_gllNodes N) (injective_gllNodes N) ij kl
theorem sum_refLagrange2D (N : ℕ) (ξ η : ℝ) :
    ∑ ij : Fin (N + 1) × Fin (N + 1), refLagrange2D N ij ξ η = 1 :=
  sum_tensorLagrange2D (injective_gllNodes N) (injective_gllNodes N) ξ η

/-- Nodal polynomial expansion on the two-dimensional reference LGL grid. -/
noncomputable def refPolyEval2D (N : ℕ) (u : Fin (N + 1) → Fin (N + 1) → ℝ) (ξ η : ℝ) : ℝ :=
  nodalExpansion2D (gllNodes N) (gllNodes N) (fun ij ↦ u ij.1 ij.2) ξ η
theorem refPolyEval2D_def (N : ℕ) (u : Fin (N + 1) → Fin (N + 1) → ℝ) : refPolyEval2D N u =
    nodalExpansion2D (gllNodes N) (gllNodes N) (fun ij ↦ u ij.1 ij.2) := by rfl
@[simp, grind =] theorem refPolyEval2D_apply (N : ℕ) (u : Fin (N + 1) → Fin (N + 1) → ℝ)
    (ξ η : ℝ) : refPolyEval2D N u ξ η =
      nodalExpansion2D (gllNodes N) (gllNodes N) (fun ij ↦ u ij.1 ij.2) ξ η := by rfl

theorem refPolyEval2D_eq_sum (N : ℕ) (u : Fin (N + 1) → Fin (N + 1) → ℝ) (ξ η : ℝ) :
    refPolyEval2D N u ξ η =
      ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), u i j * refLagrange2D N (i, j) ξ η := by
  rw [refPolyEval2D_apply, nodalExpansion2D_apply, Fintype.sum_prod_type]; rfl
theorem refPolyEval2D_node (N : ℕ) (u : Fin (N + 1) → Fin (N + 1) → ℝ) (i j : Fin (N + 1)) :
    refPolyEval2D N u (gllNodes N i) (gllNodes N j) = u i j :=
  nodalExpansion2D_node (injective_gllNodes N) (injective_gllNodes N)
    (fun ij ↦ u ij.1 ij.2) (i, j)

/-- Tensor-product polynomial space of coordinate degree at most `N` on the reference square. -/
noncomputable def qnRefSubmodule (N : ℕ) : Submodule ℝ (ℝ → ℝ → ℝ) :=
  Submodule.span ℝ (Set.range (refLagrange2D N))
theorem qnRefSubmodule_def (N : ℕ) :
    qnRefSubmodule N = Submodule.span ℝ (Set.range (refLagrange2D N)) := by rfl

theorem refPolyEval2D_mem_qnRefSubmodule (N : ℕ) (u : Fin (N + 1) → Fin (N + 1) → ℝ) :
    refPolyEval2D N u ∈ qnRefSubmodule N := by
  have heq : refPolyEval2D N u =
      ∑ ij : Fin (N + 1) × Fin (N + 1), u ij.1 ij.2 • refLagrange2D N ij := by
    ext ξ η; simp only [refPolyEval2D_apply, nodalExpansion2D_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, refLagrange2D_apply]
  rw [heq, qnRefSubmodule_def]
  exact Submodule.sum_mem _ fun ij _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨ij, rfl⟩)

/-- Membership in `qnRefSubmodule N` holds iff `u` admits a nodal expansion `refPolyEval2D`. -/
@[simp, grind =] theorem mem_qnRefSubmodule_iff (N : ℕ) (u : ℝ → ℝ → ℝ) :
    u ∈ qnRefSubmodule N ↔
      ∃ coeff : Fin (N + 1) → Fin (N + 1) → ℝ, ∀ ξ η, u ξ η = refPolyEval2D N coeff ξ η := by
  constructor
  · intro hu; rw [qnRefSubmodule_def] at hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨ij, rfl⟩; refine ⟨fun a b ↦ if (a, b) = ij then 1 else 0, fun ξ η ↦ ?_⟩
      rw [refPolyEval2D_apply, nodalExpansion2D_apply, Finset.sum_eq_single ij]
      · simp
      · intro kl _ hkl; simp [hkl]
      · intro hmem; exact absurd (Finset.mem_univ ij) hmem
    · refine ⟨0, fun ξ η ↦ ?_⟩; simp [nodalExpansion2D_apply]
    · rintro f g _ _ ⟨cf, hcf⟩ ⟨cg, hcg⟩; refine ⟨cf + cg, fun ξ η ↦ ?_⟩
      simp only [Pi.add_apply, hcf, hcg, refPolyEval2D_apply]
      exact (nodalExpansion2D_add _ _ _ _ ξ η).symm
    · rintro a f _ ⟨cf, hcf⟩; refine ⟨a • cf, fun ξ η ↦ ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, hcf, refPolyEval2D_apply]
      exact (nodalExpansion2D_smul _ _ _ _ ξ η).symm
  · rintro ⟨coeff, hcoeff⟩
    rw [show u = refPolyEval2D N coeff from funext fun ξ ↦ funext fun η ↦ hcoeff ξ η]
    exact refPolyEval2D_mem_qnRefSubmodule N coeff

private lemma poly_eval_eq_sum_lagrange {N : ℕ} {r : ℝ[X]} (hr : r.natDegree ≤ N) (t : ℝ) :
    r.eval t = ∑ i : Fin (N + 1),
      r.eval (gllNodes N i) * (Lagrange.basis Finset.univ (gllNodes N) i).eval t := by
  have hdeg : r.degree < (Finset.univ : Finset (Fin (N + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hr))
  simpa [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, smul_eq_mul, mul_comm] using
    congrArg (fun s : ℝ[X] ↦ s.eval t) (Lagrange.eq_interpolate (injective_gllNodes N).injOn hdeg)

/-- Any separable product of degree-`≤ N` polynomials equals its `refPolyEval2D` expansion. -/
theorem poly_mul_eq_refPolyEval2D {N : ℕ} {p q : ℝ[X]} (hp : p.natDegree ≤ N)
    (hq : q.natDegree ≤ N) (ξ η : ℝ) :
    p.eval ξ * q.eval η =
      refPolyEval2D N (fun i j ↦ p.eval (gllNodes N i) * q.eval (gllNodes N j)) ξ η := by
  rw [poly_eval_eq_sum_lagrange hp ξ, poly_eval_eq_sum_lagrange hq η,
    refPolyEval2D_eq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [refLagrange2D_apply, tensorLagrange2D_apply]; ring

theorem poly_mul_mem_qnRefSubmodule {N : ℕ} {p q : ℝ[X]} (hp : p.natDegree ≤ N)
    (hq : q.natDegree ≤ N) : (fun ξ η ↦ p.eval ξ * q.eval η) ∈ qnRefSubmodule N :=
  (mem_qnRefSubmodule_iff N _).mpr ⟨_, fun ξ η ↦ poly_mul_eq_refPolyEval2D hp hq ξ η⟩

/-- Nodal partial derivative in the reference `ξ`-direction at node `(i, j)`. -/
noncomputable def nodalPartialXi (N : ℕ) (u : Fin (N + 1) → Fin (N + 1) → ℝ)
    (i j : Fin (N + 1)) : ℝ := ∑ p : Fin (N + 1), gllDiff N i p * u p j
theorem nodalPartialXi_def (N : ℕ) (u : Fin (N + 1) → Fin (N + 1) → ℝ) :
    nodalPartialXi N u = fun i j ↦ ∑ p : Fin (N + 1), gllDiff N i p * u p j := by rfl
@[simp, grind =] theorem nodalPartialXi_apply (N : ℕ) (u : Fin (N + 1) → Fin (N + 1) → ℝ)
    (i j : Fin (N + 1)) :
    nodalPartialXi N u i j = ∑ p : Fin (N + 1), gllDiff N i p * u p j := by rfl

/-- Nodal partial derivative in the reference `η`-direction at node `(i, j)`. -/
noncomputable def nodalPartialEta (N : ℕ) (u : Fin (N + 1) → Fin (N + 1) → ℝ)
    (i j : Fin (N + 1)) : ℝ := ∑ p : Fin (N + 1), gllDiff N j p * u i p
theorem nodalPartialEta_def (N : ℕ) (u : Fin (N + 1) → Fin (N + 1) → ℝ) :
    nodalPartialEta N u = fun i j ↦ ∑ p : Fin (N + 1), gllDiff N j p * u i p := by rfl
@[simp, grind =] theorem nodalPartialEta_apply (N : ℕ) (u : Fin (N + 1) → Fin (N + 1) → ℝ)
    (i j : Fin (N + 1)) :
    nodalPartialEta N u i j = ∑ p : Fin (N + 1), gllDiff N j p * u i p := by rfl

/-- Exactness of the nodal `ξ`-derivative of `refPolyEval2D` at every reference LGL node. -/
theorem hasDerivAt_refPolyEval2D_xi (N : ℕ) (u : Fin (N + 1) → Fin (N + 1) → ℝ)
    (i j : Fin (N + 1)) : HasDerivAt (fun ξ ↦ refPolyEval2D N u ξ (gllNodes N j))
      (nodalPartialXi N u i j) (gllNodes N i) := by
  have hfun : (fun ξ ↦ refPolyEval2D N u ξ (gllNodes N j)) = fun ξ ↦ ∑ p : Fin (N + 1),
      u p j * (Lagrange.basis Finset.univ (gllNodes N) p).eval ξ := by
    ext ξ; rw [refPolyEval2D_eq_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · rw [refLagrange2D_apply, tensorLagrange2D_apply,
        Lagrange.eval_basis_self (injective_gllNodes N).injOn (Finset.mem_univ j), mul_one]
    · intro q _ hqj; rw [refLagrange2D_apply, tensorLagrange2D_apply,
        Lagrange.eval_basis_of_ne hqj (Finset.mem_univ j), mul_zero, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  rw [hfun]
  refine (HasDerivAt.fun_sum fun p _ ↦ ((Lagrange.basis Finset.univ (gllNodes N) p).hasDerivAt
    (gllNodes N i)).const_mul (u p j)).congr_deriv ?_
  rw [nodalPartialXi_apply]
  exact Finset.sum_congr rfl fun p _ ↦ by
    rw [gllDiff_apply, gllDiffMatrix_apply, gllNodes_def, mul_comm]

/-- Exactness of the nodal `η`-derivative of `refPolyEval2D` at every reference LGL node. -/
theorem hasDerivAt_refPolyEval2D_eta (N : ℕ) (u : Fin (N + 1) → Fin (N + 1) → ℝ)
    (i j : Fin (N + 1)) : HasDerivAt (fun η ↦ refPolyEval2D N u (gllNodes N i) η)
      (nodalPartialEta N u i j) (gllNodes N j) := by
  have hfun : (fun η ↦ refPolyEval2D N u (gllNodes N i) η) = fun η ↦ ∑ q : Fin (N + 1),
      u i q * (Lagrange.basis Finset.univ (gllNodes N) q).eval η := by
    ext η; rw [refPolyEval2D_eq_sum, Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [refLagrange2D_apply, tensorLagrange2D_apply,
        Lagrange.eval_basis_self (injective_gllNodes N).injOn (Finset.mem_univ i), one_mul]
    · intro p _ hpi; refine Finset.sum_eq_zero fun q _ ↦ ?_
      rw [refLagrange2D_apply, tensorLagrange2D_apply,
        Lagrange.eval_basis_of_ne hpi (Finset.mem_univ i), zero_mul, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ i) hmem
  rw [hfun]
  refine (HasDerivAt.fun_sum fun q _ ↦ ((Lagrange.basis Finset.univ (gllNodes N) q).hasDerivAt
    (gllNodes N j)).const_mul (u i q)).congr_deriv ?_
  rw [nodalPartialEta_apply]
  exact Finset.sum_congr rfl fun q _ ↦ by
    rw [gllDiff_apply, gllDiffMatrix_apply, gllNodes_def, mul_comm]

theorem deriv_refPolyEval2D_xi (N : ℕ) (u : Fin (N + 1) → Fin (N + 1) → ℝ) (i j : Fin (N + 1)) :
    deriv (fun ξ ↦ refPolyEval2D N u ξ (gllNodes N j)) (gllNodes N i) = nodalPartialXi N u i j :=
  (hasDerivAt_refPolyEval2D_xi N u i j).deriv
theorem deriv_refPolyEval2D_eta (N : ℕ) (u : Fin (N + 1) → Fin (N + 1) → ℝ) (i j : Fin (N + 1)) :
    deriv (fun η ↦ refPolyEval2D N u (gllNodes N i) η) (gllNodes N j) = nodalPartialEta N u i j :=
  (hasDerivAt_refPolyEval2D_eta N u i j).deriv

end TensorPoly2D

/-! ### 3. Discrete Volume and Boundary Quadrature Inner Products -/
section DiscreteInnerProducts

/-- Discrete LGL volume inner product on the two-dimensional reference square. -/
noncomputable def refVolInner (N : ℕ) (u v : Fin (N + 1) → Fin (N + 1) → ℝ) : ℝ :=
  ∑ q₁ : Fin (N + 1), ∑ q₂ : Fin (N + 1),
    gllWeights N q₁ * gllWeights N q₂ * u q₁ q₂ * v q₁ q₂
theorem refVolInner_def (N : ℕ) : refVolInner N = fun u v ↦ ∑ q₁ : Fin (N + 1),
    ∑ q₂ : Fin (N + 1), gllWeights N q₁ * gllWeights N q₂ * u q₁ q₂ * v q₁ q₂ := by rfl
@[simp, grind =] theorem refVolInner_apply (N : ℕ) (u v : Fin (N + 1) → Fin (N + 1) → ℝ) :
    refVolInner N u v = ∑ q₁ : Fin (N + 1), ∑ q₂ : Fin (N + 1),
      gllWeights N q₁ * gllWeights N q₂ * u q₁ q₂ * v q₁ q₂ := by rfl

/-- Bridge expressing `refVolInner` via the canonical 2D `tensorScalarInner`. -/
theorem refVolInner_eq_tensorScalarInner (N : ℕ) (u v : Fin (N + 1) → Fin (N + 1) → ℝ) :
    refVolInner N u v = tensorScalarInner (gllWeights N)
      (fun idx : Fin 2 → Fin (N + 1) ↦ u (idx 0) (idx 1))
      (fun idx : Fin 2 → Fin (N + 1) ↦ v (idx 0) (idx 1)) := by
  rw [tensorScalarInner_def, ← (Fin.consEquiv (fun _ : Fin 2 ↦ Fin (N + 1))).sum_comp,
    Fintype.sum_prod_type, refVolInner_apply]
  refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
  rw [← (Fin.consEquiv (fun _ : Fin 1 ↦ Fin (N + 1))).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q₂ _ ↦ ?_; rw [Fintype.sum_unique]
  rw [tensorWeight_apply, Fin.prod_univ_two]
  simp only [Fin.consEquiv_apply, Fin.cons_one, Fin.cons_zero]
  ring

theorem refVolInner_symm (N : ℕ) (u v : Fin (N + 1) → Fin (N + 1) → ℝ) :
    refVolInner N u v = refVolInner N v u := by
  rw [refVolInner_eq_tensorScalarInner, refVolInner_eq_tensorScalarInner]
  exact tensorScalarInner_symm _ _ _
theorem refVolInner_add_left (N : ℕ) (u₁ u₂ v : Fin (N + 1) → Fin (N + 1) → ℝ) :
    refVolInner N (u₁ + u₂) v = refVolInner N u₁ v + refVolInner N u₂ v := by
  simp only [refVolInner_apply, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
theorem refVolInner_add_right (N : ℕ) (u v₁ v₂ : Fin (N + 1) → Fin (N + 1) → ℝ) :
    refVolInner N u (v₁ + v₂) = refVolInner N u v₁ + refVolInner N u v₂ := by
  simp only [refVolInner_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
theorem refVolInner_smul_left (N : ℕ) (c : ℝ) (u v : Fin (N + 1) → Fin (N + 1) → ℝ) :
    refVolInner N (c • u) v = c * refVolInner N u v := by
  simp only [refVolInner_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
theorem refVolInner_smul_right (N : ℕ) (c : ℝ) (u v : Fin (N + 1) → Fin (N + 1) → ℝ) :
    refVolInner N u (c • v) = c * refVolInner N u v := by
  simp only [refVolInner_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
theorem refVolInner_self_nonneg {N : ℕ} (hN : 1 ≤ N) (u : Fin (N + 1) → Fin (N + 1) → ℝ) :
    0 ≤ refVolInner N u u := by
  rw [refVolInner_eq_tensorScalarInner]
  exact tensorScalarInner_self_nonneg (fun i ↦ (gllWeights_pos hN i).le) _
theorem refVolInner_self_eq_zero_iff {N : ℕ} (hN : 1 ≤ N) (u : Fin (N + 1) → Fin (N + 1) → ℝ) :
    refVolInner N u u = 0 ↔ u = 0 := by
  rw [refVolInner_eq_tensorScalarInner, tensorScalarInner_eq_tensorInner,
    tensorInner_self_eq_zero_iff (gllWeights_pos hN)]
  exact ⟨fun h ↦ funext fun i ↦ funext fun j ↦ congr_fun (congr_fun h ![i, j]) 0,
    fun h ↦ by subst h; rfl⟩

/-- Discrete boundary LGL quadrature inner product summed over the four faces of the reference
square (`0`: left, `1`: right, `2`: bottom, `3`: top). -/
noncomputable def refBdryInner (N : ℕ) (u v : Fin 4 → Fin (N + 1) → ℝ) : ℝ :=
  ∑ f : Fin 4, ∑ q : Fin (N + 1), gllWeights N q * u f q * v f q
theorem refBdryInner_def (N : ℕ) : refBdryInner N = fun u v ↦
    ∑ f : Fin 4, ∑ q : Fin (N + 1), gllWeights N q * u f q * v f q := by rfl
@[simp, grind =] theorem refBdryInner_apply (N : ℕ) (u v : Fin 4 → Fin (N + 1) → ℝ) :
    refBdryInner N u v = ∑ f : Fin 4, ∑ q : Fin (N + 1), gllWeights N q * u f q * v f q := by rfl

/-- Restriction of a 2D nodal array to the four boundary faces of the reference LGL grid:
`0` left (`ξ = -1`), `1` right (`ξ = 1`), `2` bottom (`η = -1`), `3` top (`η = 1`). -/
def gridBdryTrace (N : ℕ) (u : Fin (N + 1) → Fin (N + 1) → ℝ)
    (f : Fin 4) (q : Fin (N + 1)) : ℝ :=
  match f with | 0 => u 0 q | 1 => u (Fin.last N) q | 2 => u q 0 | 3 => u q (Fin.last N)
theorem gridBdryTrace_def (N : ℕ) (u : Fin (N + 1) → Fin (N + 1) → ℝ) : gridBdryTrace N u =
    fun f q ↦ match f with
      | 0 => u 0 q | 1 => u (Fin.last N) q | 2 => u q 0 | 3 => u q (Fin.last N) := by rfl
@[simp, grind =] theorem gridBdryTrace_zero (N : ℕ) (u : Fin (N + 1) → Fin (N + 1) → ℝ)
    (q : Fin (N + 1)) : gridBdryTrace N u 0 q = u 0 q := by rfl
@[simp, grind =] theorem gridBdryTrace_one (N : ℕ) (u : Fin (N + 1) → Fin (N + 1) → ℝ)
    (q : Fin (N + 1)) : gridBdryTrace N u 1 q = u (Fin.last N) q := by rfl
@[simp, grind =] theorem gridBdryTrace_two (N : ℕ) (u : Fin (N + 1) → Fin (N + 1) → ℝ)
    (q : Fin (N + 1)) : gridBdryTrace N u 2 q = u q 0 := by rfl
@[simp, grind =] theorem gridBdryTrace_three (N : ℕ) (u : Fin (N + 1) → Fin (N + 1) → ℝ)
    (q : Fin (N + 1)) : gridBdryTrace N u 3 q = u q (Fin.last N) := by rfl

/-- Explicit four-face expansion of `refBdryInner` applied to boundary traces. -/
theorem refBdryInner_gridBdryTrace_eq_explicit (N : ℕ) (u v : Fin (N + 1) → Fin (N + 1) → ℝ) :
    refBdryInner N (gridBdryTrace N u) (gridBdryTrace N v) =
      ∑ q : Fin (N + 1), gllWeights N q *
        (u 0 q * v 0 q + u (Fin.last N) q * v (Fin.last N) q +
          u q 0 * v q 0 + u q (Fin.last N) * v q (Fin.last N)) := by
  rw [refBdryInner_apply, Fin.sum_univ_four]
  simp only [gridBdryTrace_zero, gridBdryTrace_one, gridBdryTrace_two, gridBdryTrace_three]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun q _ ↦ by ring

/-- Explicit boundary coordinate expansion of `refBdryInner` for functions (`1 ≤ N`). -/
theorem refBdryInner_eval_eq_explicit {N : ℕ} (hN : 1 ≤ N) (u v : ℝ → ℝ → ℝ) :
    refBdryInner N
        (gridBdryTrace N (fun i j ↦ u (gllNodes N i) (gllNodes N j)))
        (gridBdryTrace N (fun i j ↦ v (gllNodes N i) (gllNodes N j))) =
      ∑ q : Fin (N + 1), gllWeights N q *
        (u (-1) (gllNodes N q) * v (-1) (gllNodes N q) +
          u 1 (gllNodes N q) * v 1 (gllNodes N q) +
          u (gllNodes N q) (-1) * v (gllNodes N q) (-1) +
          u (gllNodes N q) 1 * v (gllNodes N q) 1) := by
  rw [refBdryInner_gridBdryTrace_eq_explicit]; simp_rw [gllNodes_zero, gllNodes_last hN]

theorem refBdryInner_symm (N : ℕ) (u v : Fin 4 → Fin (N + 1) → ℝ) :
    refBdryInner N u v = refBdryInner N v u := by
  simp only [refBdryInner_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
theorem refBdryInner_add_left (N : ℕ) (u₁ u₂ v : Fin 4 → Fin (N + 1) → ℝ) :
    refBdryInner N (u₁ + u₂) v = refBdryInner N u₁ v + refBdryInner N u₂ v := by
  simp only [refBdryInner_apply, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
theorem refBdryInner_add_right (N : ℕ) (u v₁ v₂ : Fin 4 → Fin (N + 1) → ℝ) :
    refBdryInner N u (v₁ + v₂) = refBdryInner N u v₁ + refBdryInner N u v₂ := by
  simp only [refBdryInner_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
theorem refBdryInner_smul_left (N : ℕ) (c : ℝ) (u v : Fin 4 → Fin (N + 1) → ℝ) :
    refBdryInner N (c • u) v = c * refBdryInner N u v := by
  simp only [refBdryInner_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
theorem refBdryInner_smul_right (N : ℕ) (c : ℝ) (u v : Fin 4 → Fin (N + 1) → ℝ) :
    refBdryInner N u (c • v) = c * refBdryInner N u v := by
  simp only [refBdryInner_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
theorem refBdryInner_self_nonneg {N : ℕ} (hN : 1 ≤ N) (u : Fin 4 → Fin (N + 1) → ℝ) :
    0 ≤ refBdryInner N u u := by
  rw [refBdryInner_apply]; refine Finset.sum_nonneg fun f _ ↦ Finset.sum_nonneg fun q _ ↦ ?_
  rw [mul_assoc]; exact mul_nonneg (gllWeights_pos hN q).le (mul_self_nonneg (u f q))
theorem refBdryInner_self_eq_zero_iff {N : ℕ} (hN : 1 ≤ N) (u : Fin 4 → Fin (N + 1) → ℝ) :
    refBdryInner N u u = 0 ↔ u = 0 := by
  rw [refBdryInner_apply]
  have hnn : ∀ f : Fin 4, ∀ q : Fin (N + 1), 0 ≤ gllWeights N q * u f q * u f q := fun f q ↦ by
    rw [mul_assoc]; exact mul_nonneg (gllWeights_pos hN q).le (mul_self_nonneg (u f q))
  rw [Finset.sum_eq_zero_iff_of_nonneg fun f _ ↦ Finset.sum_nonneg fun q _ ↦ hnn f q]
  refine ⟨fun h ↦ funext fun f ↦ funext fun q ↦ ?_, fun h ↦ by subst h; simp⟩
  have hf := (Finset.sum_eq_zero_iff_of_nonneg (fun q _ ↦ hnn f q)).mp
    (h f (Finset.mem_univ f)) q (Finset.mem_univ q)
  rw [mul_assoc] at hf
  exact mul_self_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left (gllWeights_pos hN q).ne')

end DiscreteInnerProducts

/-! ### 4. Discrete Contravariant Metric Identities and Kopriva Theorem -/
section DiscreteMetric

/-- Two-dimensional discrete metric identities for nodal metric derivatives `(xξ, xη, yξ, yη)`
under reference LGL differentiation. -/
def SatisfiesDiscreteMetric2D (N : ℕ) (xξ xη yξ yη : Fin (N + 1) → Fin (N + 1) → ℝ) : Prop :=
  (∀ q₁ q₂ : Fin (N + 1), nodalPartialEta N yξ q₁ q₂ = nodalPartialXi N yη q₁ q₂) ∧
    (∀ q₁ q₂ : Fin (N + 1), nodalPartialEta N xξ q₁ q₂ = nodalPartialXi N xη q₁ q₂)
theorem satisfiesDiscreteMetric2D_def (N : ℕ) (xξ xη yξ yη : Fin (N + 1) → Fin (N + 1) → ℝ) :
    SatisfiesDiscreteMetric2D N xξ xη yξ yη =
      ((∀ q₁ q₂ : Fin (N + 1), nodalPartialEta N yξ q₁ q₂ = nodalPartialXi N yη q₁ q₂) ∧
        (∀ q₁ q₂ : Fin (N + 1), nodalPartialEta N xξ q₁ q₂ = nodalPartialXi N xη q₁ q₂)) :=
  by rfl
@[simp, grind =] theorem satisfiesDiscreteMetric2D_iff (N : ℕ)
    (xξ xη yξ yη : Fin (N + 1) → Fin (N + 1) → ℝ) :
    SatisfiesDiscreteMetric2D N xξ xη yξ yη ↔
      (∀ q₁ q₂ : Fin (N + 1), nodalPartialEta N yξ q₁ q₂ = nodalPartialXi N yη q₁ q₂) ∧
        (∀ q₁ q₂ : Fin (N + 1), nodalPartialEta N xξ q₁ q₂ = nodalPartialXi N xη q₁ q₂) :=
  Iff.rfl

/-- Contravariant metric matrix `Ja` constructed from 2D metric derivatives `(xξ, xη, yξ, yη)`:
`Ja 0 0 = yη`, `Ja 0 1 = -xη`, `Ja 1 0 = -yξ`, `Ja 1 1 = xξ`. -/
def contravariantMetric2D {N : ℕ} (xξ xη yξ yη : Fin (N + 1) → Fin (N + 1) → ℝ)
    (α l : Fin 2) (idx : Fin 2 → Fin (N + 1)) : ℝ :=
  if α = 0 then (if l = 0 then yη (idx 0) (idx 1) else -xη (idx 0) (idx 1))
  else (if l = 0 then -yξ (idx 0) (idx 1) else xξ (idx 0) (idx 1))
theorem contravariantMetric2D_def {N : ℕ} (xξ xη yξ yη : Fin (N + 1) → Fin (N + 1) → ℝ) :
    contravariantMetric2D xξ xη yξ yη = fun α l idx ↦
      if α = 0 then (if l = 0 then yη (idx 0) (idx 1) else -xη (idx 0) (idx 1))
      else (if l = 0 then -yξ (idx 0) (idx 1) else xξ (idx 0) (idx 1)) := by rfl
@[simp, grind =] theorem contravariantMetric2D_apply {N : ℕ}
    (xξ xη yξ yη : Fin (N + 1) → Fin (N + 1) → ℝ) (α l : Fin 2) (idx : Fin 2 → Fin (N + 1)) :
    contravariantMetric2D xξ xη yξ yη α l idx =
      if α = 0 then (if l = 0 then yη (idx 0) (idx 1) else -xη (idx 0) (idx 1))
      else (if l = 0 then -yξ (idx 0) (idx 1) else xξ (idx 0) (idx 1)) := by rfl

theorem nodalPartialXi_eq_tensorDiff (N : ℕ) (u : Fin (N + 1) → Fin (N + 1) → ℝ)
    (q₁ q₂ : Fin (N + 1)) : nodalPartialXi N u q₁ q₂ = tensorDiff (gllDiff N) 0
      (fun idx : Fin 2 → Fin (N + 1) ↦ u (idx 0) (idx 1)) ![q₁, q₂] := by
  rw [nodalPartialXi_apply, tensorDiff_apply]
  exact Finset.sum_congr rfl fun p _ ↦ by simp [Function.update]

theorem nodalPartialEta_eq_tensorDiff (N : ℕ) (u : Fin (N + 1) → Fin (N + 1) → ℝ)
    (q₁ q₂ : Fin (N + 1)) : nodalPartialEta N u q₁ q₂ = tensorDiff (gllDiff N) 1
      (fun idx : Fin 2 → Fin (N + 1) ↦ u (idx 0) (idx 1)) ![q₁, q₂] := by
  rw [nodalPartialEta_apply, tensorDiff_apply]
  exact Finset.sum_congr rfl fun p _ ↦ by simp [Function.update]

/-- Equivalence between `SatisfiesDiscreteMetric2D` and `SatisfiesMetricIdentities`. -/
theorem satisfiesDiscreteMetric2D_iff_tensor {N : ℕ}
    (xξ xη yξ yη : Fin (N + 1) → Fin (N + 1) → ℝ) :
    SatisfiesDiscreteMetric2D N xξ xη yξ yη ↔
      SatisfiesMetricIdentities (gllDiff N) (contravariantMetric2D xξ xη yξ yη) := by
  rw [satisfiesDiscreteMetric2D_iff, satisfiesMetricIdentities_iff]
  have hsum0 : ∀ idx : Fin 2 → Fin (N + 1),
      (∑ α : Fin 2, tensorDiff (gllDiff N) α (contravariantMetric2D xξ xη yξ yη α 0) idx) =
        nodalPartialXi N yη (idx 0) (idx 1) - nodalPartialEta N yξ (idx 0) (idx 1) := fun idx ↦ by
    simp [Fin.sum_univ_two, tensorDiff_apply, contravariantMetric2D_apply, nodalPartialXi_apply,
      nodalPartialEta_apply, sub_eq_add_neg]
  have hsum1 : ∀ idx : Fin 2 → Fin (N + 1),
      (∑ α : Fin 2, tensorDiff (gllDiff N) α (contravariantMetric2D xξ xη yξ yη α 1) idx) =
        nodalPartialEta N xξ (idx 0) (idx 1) - nodalPartialXi N xη (idx 0) (idx 1) := fun idx ↦ by
    simp [Fin.sum_univ_two, tensorDiff_apply, contravariantMetric2D_apply, nodalPartialXi_apply,
      nodalPartialEta_apply, sub_eq_add_neg, add_comm]
  constructor
  · rintro ⟨hy, hx⟩; rw [Fin.forall_fin_two]; refine ⟨fun idx ↦ ?_, fun idx ↦ ?_⟩
    · rw [hsum0 idx, sub_eq_zero]; exact (hy (idx 0) (idx 1)).symm
    · rw [hsum1 idx, sub_eq_zero]; exact hx (idx 0) (idx 1)
  · intro h; refine ⟨fun q₁ q₂ ↦ ?_, fun q₁ q₂ ↦ ?_⟩
    · have h0 := h 0 ![q₁, q₂]; rw [hsum0, sub_eq_zero] at h0; exact h0.symm
    · have h1 := h 1 ![q₁, q₂]; rw [hsum1, sub_eq_zero] at h1; exact h1

/-- Commutativity of discrete nodal partial derivatives along orthogonal tensor axes. -/
theorem nodalPartialEta_nodalPartialXi_comm (N : ℕ)
    (z : Fin (N + 1) → Fin (N + 1) → ℝ) (q₁ q₂ : Fin (N + 1)) :
    nodalPartialEta N (nodalPartialXi N z) q₁ q₂ =
      nodalPartialXi N (nodalPartialEta N z) q₁ q₂ := by
  simp only [nodalPartialEta_apply, nodalPartialXi_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦ by ring

/-- **Kopriva discrete metric identity theorem**: differentiating any nodal coordinate arrays via
reference LGL differentiation satisfies `SatisfiesDiscreteMetric2D` unconditionally. -/
theorem satisfiesDiscreteMetric2D_of_nodalCoords (N : ℕ)
    (xNode yNode : Fin (N + 1) → Fin (N + 1) → ℝ) :
    SatisfiesDiscreteMetric2D N (nodalPartialXi N xNode) (nodalPartialEta N xNode)
      (nodalPartialXi N yNode) (nodalPartialEta N yNode) :=
  ⟨fun q₁ q₂ ↦ nodalPartialEta_nodalPartialXi_comm N yNode q₁ q₂,
   fun q₁ q₂ ↦ nodalPartialEta_nodalPartialXi_comm N xNode q₁ q₂⟩

theorem satisfiesMetricIdentities_of_nodalCoords (N : ℕ)
    (xNode yNode : Fin (N + 1) → Fin (N + 1) → ℝ) :
    SatisfiesMetricIdentities (gllDiff N) (contravariantMetric2D
      (nodalPartialXi N xNode) (nodalPartialEta N xNode)
      (nodalPartialXi N yNode) (nodalPartialEta N yNode)) :=
  (satisfiesDiscreteMetric2D_iff_tensor _ _ _ _).mp
    (satisfiesDiscreteMetric2D_of_nodalCoords N xNode yNode)

/-- Non-affine curved bilinear `x`-coordinate map `ξ + (1 / 5) * ξ * η` on `[-1, 1]^2`. -/
noncomputable def curvedBilinearX (ξ η : ℝ) : ℝ := ξ + (1 / 5 : ℝ) * ξ * η
theorem curvedBilinearX_def : curvedBilinearX = fun ξ η ↦ ξ + (1 / 5 : ℝ) * ξ * η := by rfl
@[simp, grind =] theorem curvedBilinearX_apply (ξ η : ℝ) :
    curvedBilinearX ξ η = ξ + (1 / 5 : ℝ) * ξ * η := by rfl

/-- Non-affine curved bilinear `y`-coordinate map `η + (1 / 10) * ξ * η` on `[-1, 1]^2`. -/
noncomputable def curvedBilinearY (ξ η : ℝ) : ℝ := η + (1 / 10 : ℝ) * ξ * η
theorem curvedBilinearY_def : curvedBilinearY = fun ξ η ↦ η + (1 / 10 : ℝ) * ξ * η := by rfl
@[simp, grind =] theorem curvedBilinearY_apply (ξ η : ℝ) :
    curvedBilinearY ξ η = η + (1 / 10 : ℝ) * ξ * η := by rfl

private lemma linear_poly_natDegree_le_one (a b : ℝ) :
    (Polynomial.C a + Polynomial.C b * Polynomial.X : ℝ[X]).natDegree ≤ 1 := by
  refine (Polynomial.natDegree_add_le _ _).trans ?_; rw [Polynomial.natDegree_C]
  exact max_le (Nat.zero_le 1)
    ((Polynomial.natDegree_C_mul_le b Polynomial.X).trans Polynomial.natDegree_X_le)

private lemma curvedBilinearX_eq_refPolyEval2D {N : ℕ} (hN : 1 ≤ N) :
    curvedBilinearX = refPolyEval2D N
      (fun p q ↦ curvedBilinearX (gllNodes N p) (gllNodes N q)) := by
  have hfac : ∀ ξ η, curvedBilinearX ξ η = (Polynomial.X : ℝ[X]).eval ξ *
      (Polynomial.C (1 : ℝ) + Polynomial.C (1 / 5 : ℝ) * Polynomial.X).eval η := fun ξ η ↦ by
    simp [curvedBilinearX_apply]; ring
  ext ξ η; rw [hfac ξ η, poly_mul_eq_refPolyEval2D (Polynomial.natDegree_X_le.trans hN)
    ((linear_poly_natDegree_le_one 1 (1 / 5)).trans hN)]
  congr 1; ext p q; exact (hfac _ _).symm

private lemma curvedBilinearY_eq_refPolyEval2D {N : ℕ} (hN : 1 ≤ N) :
    curvedBilinearY = refPolyEval2D N
      (fun p q ↦ curvedBilinearY (gllNodes N p) (gllNodes N q)) := by
  have hfac : ∀ ξ η, curvedBilinearY ξ η =
      (Polynomial.C (1 : ℝ) + Polynomial.C (1 / 10 : ℝ) * Polynomial.X).eval ξ *
        (Polynomial.X : ℝ[X]).eval η := fun ξ η ↦ by
    simp [curvedBilinearY_apply]; ring
  ext ξ η; rw [hfac ξ η, poly_mul_eq_refPolyEval2D
    ((linear_poly_natDegree_le_one 1 (1 / 10)).trans hN) (Polynomial.natDegree_X_le.trans hN)]
  congr 1; ext p q; exact (hfac _ _).symm

private lemma hasDerivAt_affine_mul (a b t₀ : ℝ) : HasDerivAt (fun t ↦ a + b * t) b t₀ :=
  ((hasDerivAt_const t₀ a).add ((hasDerivAt_id t₀).const_mul b)).congr_deriv (by ring)

theorem curvedBilinearX_mem_qnRefSubmodule {N : ℕ} (hN : 1 ≤ N) :
    curvedBilinearX ∈ qnRefSubmodule N := by
  rw [curvedBilinearX_eq_refPolyEval2D hN]; exact refPolyEval2D_mem_qnRefSubmodule N _

theorem curvedBilinearY_mem_qnRefSubmodule {N : ℕ} (hN : 1 ≤ N) :
    curvedBilinearY ∈ qnRefSubmodule N := by
  rw [curvedBilinearY_eq_refPolyEval2D hN]; exact refPolyEval2D_mem_qnRefSubmodule N _

/-- Exact nodal coordinate derivatives of the curved bilinear map for `1 ≤ N`. -/
theorem curvedBilinear_nodalPartials {N : ℕ} (hN : 1 ≤ N) (i j : Fin (N + 1)) :
    let xNode := fun p q ↦ curvedBilinearX (gllNodes N p) (gllNodes N q)
    let yNode := fun p q ↦ curvedBilinearY (gllNodes N p) (gllNodes N q)
    nodalPartialXi N xNode i j = 1 + (1 / 5 : ℝ) * gllNodes N j ∧
      nodalPartialEta N xNode i j = (1 / 5 : ℝ) * gllNodes N i ∧
      nodalPartialXi N yNode i j = (1 / 10 : ℝ) * gllNodes N j ∧
      nodalPartialEta N yNode i j = 1 + (1 / 10 : ℝ) * gllNodes N i := by
  dsimp only
  have hx1 := hasDerivAt_refPolyEval2D_xi N
    (fun p q ↦ curvedBilinearX (gllNodes N p) (gllNodes N q)) i j
  have hx2 := hasDerivAt_refPolyEval2D_eta N
    (fun p q ↦ curvedBilinearX (gllNodes N p) (gllNodes N q)) i j
  have hy1 := hasDerivAt_refPolyEval2D_xi N
    (fun p q ↦ curvedBilinearY (gllNodes N p) (gllNodes N q)) i j
  have hy2 := hasDerivAt_refPolyEval2D_eta N
    (fun p q ↦ curvedBilinearY (gllNodes N p) (gllNodes N q)) i j
  rw [← curvedBilinearX_eq_refPolyEval2D hN] at hx1 hx2
  rw [← curvedBilinearY_eq_refPolyEval2D hN] at hy1 hy2
  refine ⟨hx1.unique ?_, hx2.unique ?_, hy1.unique ?_, hy2.unique ?_⟩
  · rw [show (fun ξ ↦ curvedBilinearX ξ (gllNodes N j)) =
      fun ξ ↦ 0 + (1 + (1 / 5 : ℝ) * gllNodes N j) * ξ by
        ext ξ; simp [curvedBilinearX_apply]; ring]; exact hasDerivAt_affine_mul _ _ _
  · rw [show (fun η ↦ curvedBilinearX (gllNodes N i) η) =
      fun η ↦ gllNodes N i + (1 / 5 : ℝ) * gllNodes N i * η by
        ext η; simp [curvedBilinearX_apply]]; exact hasDerivAt_affine_mul _ _ _
  · rw [show (fun ξ ↦ curvedBilinearY ξ (gllNodes N j)) =
      fun ξ ↦ gllNodes N j + (1 / 10 : ℝ) * gllNodes N j * ξ by
        ext ξ; simp [curvedBilinearY_apply]; ring]; exact hasDerivAt_affine_mul _ _ _
  · rw [show (fun η ↦ curvedBilinearY (gllNodes N i) η) =
      fun η ↦ 0 + (1 + (1 / 10 : ℝ) * gllNodes N i) * η by
        ext η; simp [curvedBilinearY_apply]; ring]; exact hasDerivAt_affine_mul _ _ _

/-- Non-vacuity witness on the curved bilinear map at `N = 2`. -/
theorem curvedBilinear_witness_two :
    let xNode : Fin 3 → Fin 3 → ℝ := fun i j ↦ curvedBilinearX (gllNodes 2 i) (gllNodes 2 j)
    let yNode : Fin 3 → Fin 3 → ℝ := fun i j ↦ curvedBilinearY (gllNodes 2 i) (gllNodes 2 j)
    let xξ := nodalPartialXi 2 xNode; let xη := nodalPartialEta 2 xNode
    let yξ := nodalPartialXi 2 yNode; let yη := nodalPartialEta 2 yNode
    curvedBilinearX ∈ qnRefSubmodule 2 ∧ curvedBilinearY ∈ qnRefSubmodule 2 ∧
      SatisfiesDiscreteMetric2D 2 xξ xη yξ yη ∧
      SatisfiesMetricIdentities (gllDiff 2) (contravariantMetric2D xξ xη yξ yη) ∧
      (∀ i j : Fin 3, 0 < xξ i j * yη i j - xη i j * yξ i j) ∧
      xη 0 0 ≠ xη (Fin.last 2) 0 := by
  dsimp only; have h2 : (1 : ℕ) ≤ 2 := by decide
  refine ⟨curvedBilinearX_mem_qnRefSubmodule h2, curvedBilinearY_mem_qnRefSubmodule h2,
    satisfiesDiscreteMetric2D_of_nodalCoords 2 _ _,
    satisfiesMetricIdentities_of_nodalCoords 2 _ _, fun i j ↦ ?_, ?_⟩
  · obtain ⟨hxξ, hxη, hyξ, hyη⟩ := curvedBilinear_nodalPartials h2 i j
    have hi := gllNodes_mem_Icc 2 i; have hj := gllNodes_mem_Icc 2 j
    rw [hxξ, hxη, hyξ, hyη]
    have hsimp : (1 + (1 / 5 : ℝ) * gllNodes 2 j) * (1 + (1 / 10 : ℝ) * gllNodes 2 i) -
          (1 / 5 : ℝ) * gllNodes 2 i * ((1 / 10 : ℝ) * gllNodes 2 j) =
          1 + (1 / 10 : ℝ) * gllNodes 2 i + (1 / 5 : ℝ) * gllNodes 2 j := by ring
    rw [hsimp]; linarith [hi.1, hj.1]
  · have h0 := (curvedBilinear_nodalPartials h2 0 0).2.1
    have hl := (curvedBilinear_nodalPartials h2 (Fin.last 2) 0).2.1
    rw [h0, hl, gllNodes_zero, gllNodes_last h2]; norm_num

end DiscreteMetric

end Papers.arxiv_2602_16732
