module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yizhou Xu, Pierfrancesco Beneventano, Isaac
   Chuang, Liu Ziyin, "Does SGD Seek Flatness or Sharpness? An Exactly Solvable Model",
   arXiv:2602.05065 (v1), https://arxiv.org/abs/2602.05065. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2602_05065.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Order.Filter.AtTopBot.Field

/-!
# Exponential Symmetry, Sharpness Divergence, and Minimal Fluctuation

This module formalizes exponential-symmetry sharpness divergence (Lemma 1), the two-layer linear
network rescaling example, and the minimal-fluctuation selection lemma (Lemma 2) from Xu,
Beneventano, Chuang, and Ziyin, *Does SGD Seek Flatness or Sharpness? An Exactly Solvable Model*
(`arXiv:2602.05065v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `twoLayerRescale`: scalar rescaling `(W₀, W₁) ↦ (λ⁻¹ W₀, λ W₁)` of a two-layer linear
  network.

## Main results

- **Lemma 1** (`lemma:sharpness`): exponential-symmetry Hessian conjugation
  (`hessianMatrix_exp_symmetry`), eigenbasis sharpness formula (`sharpness_exp_symmetry`),
  counterexample to the literal unguarded statement (`lemma_sharpness_literal_false`), and sharp
  repairs under `PosSemidef` (`lemma_sharpness_of_posSemidef`,
  `lemma_sharpness_unbounded_of_posSemidef`).
- **Two-layer rescaling example** (`D = 2`): exact two-layer sharpness
  (`linearNetSharpness_two_layer`), invariance of the end-to-end map
  (`networkMap_twoLayerRescale`), and sharpness divergence to `+∞` along `(λ⁻¹ W₀, λ W₁)`
  (`tendsto_linearNetSharpness_twoLayerRescale`).
- **Lemma 2** (`lemma: minimal fluctuation`): compactness of the global minimizer set and
  convergence of perturbed minimizers to a minimal-fluctuation global minimum
  (`lemma_minimal_fluctuation`).

## Source correspondence

- `main.tex` (arXiv:2602.05065v1):
  Lemma 1 (`main.tex:240-243`, `558-579`), $D = 2$ example (`main.tex:246-254`), and Lemma 2
  (`main.tex:294-302`, `583-621`).

## Formalization notes

- **Discrepancy 1 (Lemma 1)** (`lemma_sharpness_literal_false`): Lemma 1 omits
  `(hessianMatrix L θ).PosSemidef`; for `L(θ₀, θ₁) = (1/2)(1 - θ₀ θ₁)²` and `A = diag(1, -1)` at
  `θ = 0`, `A H ≠ 0` yet `T(e^{λA} 0) = 0` for all `λ`.
-/

public section

namespace Papers.arxiv_2602_05065

open Matrix Filter
open scoped Topology

/-! ### Section 1: Exponential symmetry and sharpness divergence (Lemma 1) -/

private lemma toEuclideanLin_single {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) (i : Fin p) :
    M.toEuclideanLin (EuclideanSpace.single i 1) =
      ∑ k : Fin p, M k i • EuclideanSpace.single k (1 : ℝ) := by
  ext j
  change (M *ᵥ Pi.single i (1 : ℝ)) j =
    (∑ k : Fin p, M k i • EuclideanSpace.single k (1 : ℝ)).ofLp j
  simp [Matrix.mulVec, dotProduct, EuclideanSpace.single, Pi.single_apply]

private lemma isSymm_of_isHermitian_real {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) : Aᵀ = A := by
  ext i j
  simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA i) j

private lemma hessianMatrix_linear_comp {p : ℕ} {L : EuclideanSpace ℝ (Fin p) → ℝ}
    (hL : ContDiff ℝ 2 L) (M : Matrix (Fin p) (Fin p) ℝ)
    (hInv : ∀ u, L (M.toEuclideanLin u) = L u) (θ : EuclideanSpace ℝ (Fin p)) :
    hessianMatrix L θ = Mᵀ * hessianMatrix L (M.toEuclideanLin θ) * M := by
  let T : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    M.toEuclideanLin.toContinuousLinearMap
  have hLdiff : Differentiable ℝ L := hL.differentiable (by norm_num)
  have hfdiff : Differentiable ℝ (fderiv ℝ L) :=
    ((contDiff_succ_iff_fderiv (n := (1 : ℕ))).mp hL).2.2.differentiable (by norm_num)
  have h1 : ∀ u v, fderiv ℝ L u v = fderiv ℝ L (T u) (T v) := fun u v ↦ by
    have hcomp := ((hLdiff (T u)).hasFDerivAt.comp u T.hasFDerivAt).fderiv
    rw [show L ∘ T = L from funext hInv] at hcomp
    simpa [ContinuousLinearMap.comp_apply] using congrArg (fun f ↦ f v) hcomp
  have h2 : ∀ v w, fderiv ℝ (fun u ↦ fderiv ℝ L u v) θ w =
      fderiv ℝ (fun z ↦ fderiv ℝ L z (T v)) (T θ) (T w) := fun v w ↦ by
    have hdv : Differentiable ℝ (fun z ↦ fderiv ℝ L z (T v)) :=
      fun z ↦ (hfdiff z).clm_apply (differentiableAt_const (T v))
    have hcomp := ((hdv (T θ)).hasFDerivAt.comp θ T.hasFDerivAt).fderiv
    rw [show (fun z ↦ fderiv ℝ L z (T v)) ∘ T = fun u ↦ fderiv ℝ L u v from
      funext fun u ↦ (h1 u v).symm] at hcomp
    simpa [ContinuousLinearMap.comp_apply] using congrArg (fun f ↦ f w) hcomp
  have hbilin : ∀ z v w,
      fderiv ℝ (fun u ↦ fderiv ℝ L u v) z w = (fderiv ℝ (fderiv ℝ L) z w) v := fun z v w ↦ by
    have h := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp z (hfdiff z).hasFDerivAt
    have hfun : (fun u ↦ fderiv ℝ L u v) = (ContinuousLinearMap.apply ℝ ℝ v) ∘ fderiv ℝ L := rfl
    rw [hfun, h.fderiv]
    rfl
  ext i j
  rw [hessianMatrix_apply, h2 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1), hbilin,
    show T (EuclideanSpace.single i 1) = ∑ k : Fin p, M k i • EuclideanSpace.single k 1 from
      toEuclideanLin_single M i,
    show T (EuclideanSpace.single j 1) = ∑ l : Fin p, M l j • EuclideanSpace.single l 1 from
      toEuclideanLin_single M j]
  simp only [map_sum, map_smul, sum_apply, smul_apply,
    smul_eq_mul, Finset.mul_sum, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← hbilin, ← hessianMatrix_apply]
  have hTθ : T θ = M.toEuclideanLin θ := rfl
  rw [hTθ]; ring

private lemma unitary_mul_transpose {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ) *
      (hA.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)ᵀ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2

private lemma unitary_transpose_mul {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)ᵀ *
      (hA.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ) = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2

private lemma spectral_eq_mul_diagonal_mul_transpose {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ) *
      Matrix.diagonal hA.eigenvalues *
      (hA.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)ᵀ := by
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hA.spectral_theorem

private lemma unitary_quadForm_apply {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) (H : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) :
    ((hA.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)ᵀ * H *
      (hA.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)) i j =
      (hA.eigenvectorBasis i : Fin p → ℝ) ⬝ᵥ (H *ᵥ (hA.eigenvectorBasis j : Fin p → ℝ)) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
    Matrix.IsHermitian.eigenvectorUnitary_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

private lemma exp_smul_isHermitian_spectral {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) (c : ℝ) :
    NormedSpace.exp (c • A) =
      (hA.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ) *
        Matrix.diagonal (fun i ↦ Real.exp (c * hA.eigenvalues i)) *
        (hA.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)ᵀ := by
  let U : Matrix (Fin p) (Fin p) ℝ := hA.eigenvectorUnitary
  let u : (Matrix (Fin p) (Fin p) ℝ)ˣ :=
    ⟨U, Uᵀ, unitary_mul_transpose hA, unitary_transpose_mul hA⟩
  have hcA : c • A = (u : Matrix (Fin p) (Fin p) ℝ) *
      Matrix.diagonal (fun i ↦ c * hA.eigenvalues i) *
      ((u⁻¹ : (Matrix (Fin p) (Fin p) ℝ)ˣ) : Matrix (Fin p) (Fin p) ℝ) := by
    calc c • A = c • (U * Matrix.diagonal hA.eigenvalues * Uᵀ) :=
          congrArg (c • ·) (spectral_eq_mul_diagonal_mul_transpose hA)
      _ = U * (c • Matrix.diagonal hA.eigenvalues) * Uᵀ := by
          rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      _ = U * Matrix.diagonal (fun i ↦ c * hA.eigenvalues i) * Uᵀ := by
          congr 2; ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
  rw [hcA, Matrix.exp_units_conj, Matrix.exp_diagonal]
  congr 2; ext i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.diagonal, Real.exp_eq_exp_ℝ]
  · simp [Matrix.diagonal, hij]

/-- Exponential symmetry conjugates the Hessian by `exp(-λ A)` (Lemma 1, eq. 566). -/
theorem hessianMatrix_exp_symmetry {p : ℕ} {L : EuclideanSpace ℝ (Fin p) → ℝ}
    (hL : ContDiff ℝ 2 L) {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsHermitian)
    (hInv : ∀ lam : ℝ, ∀ u, L ((NormedSpace.exp (lam • A)).toEuclideanLin u) = L u)
    (θ : EuclideanSpace ℝ (Fin p)) (lam : ℝ) :
    hessianMatrix L ((NormedSpace.exp (lam • A)).toEuclideanLin θ) =
      NormedSpace.exp (-lam • A) * hessianMatrix L θ * NormedSpace.exp (-lam • A) := by
  have hcomp := hessianMatrix_linear_comp hL (NormedSpace.exp (lam • A)) (hInv lam) θ
  have hsymm : (NormedSpace.exp (lam • A))ᵀ = NormedSpace.exp (lam • A) := by
    rw [← Matrix.exp_transpose, Matrix.transpose_smul, isSymm_of_isHermitian_real hA]
  rw [hsymm] at hcomp
  have hcomm : Commute (-lam • A) (lam • A) :=
    (Commute.refl A).smul_left (-lam) |>.smul_right lam
  have hmulL : NormedSpace.exp (-lam • A) * NormedSpace.exp (lam • A) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ hcomm, neg_smul, neg_add_cancel, NormedSpace.exp_zero]
  have hmulR : NormedSpace.exp (lam • A) * NormedSpace.exp (-lam • A) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ hcomm.symm, neg_smul, add_neg_cancel, NormedSpace.exp_zero]
  calc hessianMatrix L ((NormedSpace.exp (lam • A)).toEuclideanLin θ)
      = (NormedSpace.exp (-lam • A) * NormedSpace.exp (lam • A)) *
          hessianMatrix L ((NormedSpace.exp (lam • A)).toEuclideanLin θ) *
          (NormedSpace.exp (lam • A) * NormedSpace.exp (-lam • A)) := by
        rw [hmulL, hmulR, Matrix.one_mul, Matrix.mul_one]
    _ = NormedSpace.exp (-lam • A) *
          (NormedSpace.exp (lam • A) *
            hessianMatrix L ((NormedSpace.exp (lam • A)).toEuclideanLin θ) *
            NormedSpace.exp (lam • A)) * NormedSpace.exp (-lam • A) := by
        simp [Matrix.mul_assoc]
    _ = NormedSpace.exp (-lam • A) * hessianMatrix L θ * NormedSpace.exp (-lam • A) := by
        rw [← hcomp]

/-- Eigenbasis expansion of sharpness along an exponential symmetry orbit (Lemma 1, eq. 576). -/
theorem sharpness_exp_symmetry {p : ℕ} {L : EuclideanSpace ℝ (Fin p) → ℝ}
    (hL : ContDiff ℝ 2 L) {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsHermitian)
    (hInv : ∀ lam : ℝ, ∀ u, L ((NormedSpace.exp (lam • A)).toEuclideanLin u) = L u)
    (θ : EuclideanSpace ℝ (Fin p)) (lam : ℝ) :
    sharpness (hessianMatrix L ((NormedSpace.exp (lam • A)).toEuclideanLin θ)) =
      ∑ i : Fin p,
        Real.exp (-2 * lam * hA.eigenvalues i) *
          ((hA.eigenvectorBasis i : Fin p → ℝ) ⬝ᵥ
            (hessianMatrix L θ *ᵥ (hA.eigenvectorBasis i : Fin p → ℝ))) := by
  rw [hessianMatrix_exp_symmetry hL hA hInv θ lam, sharpness_eq_trace, Matrix.trace_mul_cycle]
  have hexp2 : NormedSpace.exp (-lam • A) * NormedSpace.exp (-lam • A) =
      NormedSpace.exp ((-2 * lam) • A) := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
    congr 2; ring
  rw [hexp2, exp_smul_isHermitian_spectral hA (-2 * lam)]
  set U : Matrix (Fin p) (Fin p) ℝ := (hA.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)
  set Dlam : Matrix (Fin p) (Fin p) ℝ :=
    Matrix.diagonal fun i ↦ Real.exp (-2 * lam * hA.eigenvalues i)
  calc (U * Dlam * Uᵀ * hessianMatrix L θ).trace
      = (Dlam * (Uᵀ * hessianMatrix L θ * U)).trace := by
        rw [Matrix.mul_assoc U Dlam Uᵀ, Matrix.mul_assoc U (Dlam * Uᵀ), Matrix.trace_mul_comm U]
        simp only [Matrix.mul_assoc]
    _ = ∑ i : Fin p, Real.exp (-2 * lam * hA.eigenvalues i) *
          (Uᵀ * hessianMatrix L θ * U) i i := by
        simp [Dlam, Matrix.trace, Matrix.diagonal_mul]
    _ = ∑ i : Fin p, Real.exp (-2 * lam * hA.eigenvalues i) *
          ((hA.eigenvectorBasis i : Fin p → ℝ) ⬝ᵥ
            (hessianMatrix L θ *ᵥ (hA.eigenvectorBasis i : Fin p → ℝ))) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [unitary_quadForm_apply hA (hessianMatrix L θ) i i]

private lemma mulVec_eq_zero_of_posSemidef_quad_eq_zero {p : ℕ}
    {H : Matrix (Fin p) (Fin p) ℝ} (hH : H.PosSemidef) {v : Fin p → ℝ}
    (hv : v ⬝ᵥ (H *ᵥ v) = 0) : H *ᵥ v = 0 := by
  have hHsymm : Hᵀ = H := isSymm_of_isHermitian_real hH.isHermitian
  have hpsd : ∀ x : Fin p → ℝ, 0 ≤ x ⬝ᵥ (H *ᵥ x) := fun x ↦ by
    simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hH).2 x
  have horth : ∀ w : Fin p → ℝ, w ⬝ᵥ (H *ᵥ v) = 0 := by
    intro w; by_contra hne
    have hsymm_wv : v ⬝ᵥ (H *ᵥ w) = w ⬝ᵥ (H *ᵥ v) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hHsymm, dotProduct_comm]
    have hexpand : ∀ t : ℝ, (v + t • w) ⬝ᵥ (H *ᵥ (v + t • w)) =
        2 * t * (w ⬝ᵥ (H *ᵥ v)) + t ^ 2 * (w ⬝ᵥ (H *ᵥ w)) := fun t ↦ by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
        smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct, hv, hsymm_wv]
      simp only [smul_eq_mul]; ring
    set b := w ⬝ᵥ (H *ᵥ v); set a := w ⬝ᵥ (H *ᵥ w)
    have ha : 0 ≤ a := hpsd w
    by_cases ha0 : a = 0
    · have h1 := hpsd (v + (-b) • w)
      rw [hexpand (-b), ha0] at h1
      nlinarith [sq_pos_of_ne_zero hne]
    · have h1 := hpsd (v + (-b / a) • w); rw [hexpand (-b / a)] at h1
      have hcalc : 2 * (-b / a) * b + (-b / a) ^ 2 * a = -(b ^ 2 / a) := by field_simp [ha0]; ring
      rw [hcalc] at h1
      linarith [div_pos (sq_pos_of_ne_zero hne) (lt_of_le_of_ne ha (Ne.symm ha0))]
  ext i; simpa [dotProduct, Pi.single_apply] using horth (Pi.single i 1)

/-- Sharp repair of Lemma 1 (`lemma:sharpness`): when the Hessian `H = ∇²L(θ)` is positive
semidefinite and `A H ≠ 0`, sharpness diverges to `+∞` along at least one direction `λ → ±∞`
of the exponential symmetry orbit `e^{λ A} θ`. -/
theorem lemma_sharpness_of_posSemidef {p : ℕ} {L : EuclideanSpace ℝ (Fin p) → ℝ}
    (hL : ContDiff ℝ 2 L) {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsHermitian)
    (hInv : ∀ lam : ℝ, ∀ u, L ((NormedSpace.exp (lam • A)).toEuclideanLin u) = L u)
    {θ : EuclideanSpace ℝ (Fin p)}
    (hH : (hessianMatrix L θ).PosSemidef) (hAH : A * hessianMatrix L θ ≠ 0) :
    Tendsto (fun lam : ℝ ↦
        sharpness (hessianMatrix L ((NormedSpace.exp (lam • A)).toEuclideanLin θ)))
        atTop atTop ∨
      Tendsto (fun lam : ℝ ↦
        sharpness (hessianMatrix L ((NormedSpace.exp (lam • A)).toEuclideanLin θ)))
        atBot atTop := by
  let H := hessianMatrix L θ
  let v : Fin p → Fin p → ℝ := fun i ↦ (hA.eigenvectorBasis i : Fin p → ℝ)
  have hc_nonneg : ∀ i : Fin p, 0 ≤ v i ⬝ᵥ (H *ᵥ v i) := fun i ↦ by
    simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hH).2 (v i)
  have hex : ∃ i : Fin p, hA.eigenvalues i ≠ 0 ∧ 0 < v i ⬝ᵥ (H *ᵥ v i) := by
    by_contra hall; push Not at hall
    set U : Matrix (Fin p) (Fin p) ℝ := (hA.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)
    have hUU : U * Uᵀ = 1 := unitary_mul_transpose hA
    have hU'U : Uᵀ * U = 1 := unitary_transpose_mul hA
    have hsp : Uᵀ * A * U = Matrix.diagonal hA.eigenvalues := by
      calc Uᵀ * A * U = Uᵀ * (U * Matrix.diagonal hA.eigenvalues * Uᵀ) * U := by
            rw [← spectral_eq_mul_diagonal_mul_transpose hA]
        _ = (Uᵀ * U) * Matrix.diagonal hA.eigenvalues * (Uᵀ * U) := by simp [Matrix.mul_assoc]
        _ = Matrix.diagonal hA.eigenvalues := by rw [hU'U, Matrix.one_mul, Matrix.mul_one]
    have hzero : Uᵀ * (A * H) * U = 0 := by
      ext i j
      have hfactor : Uᵀ * (A * H) * U = (Uᵀ * A * U) * (Uᵀ * H * U) := by
        calc Uᵀ * (A * H) * U = Uᵀ * A * (U * Uᵀ) * H * U := by rw [hUU]; simp [Matrix.mul_assoc]
          _ = (Uᵀ * A * U) * (Uᵀ * H * U) := by simp [Matrix.mul_assoc]
      rw [hfactor, hsp, Matrix.diagonal_mul, Matrix.zero_apply]
      by_cases hμ : hA.eigenvalues i = 0
      · simp [hμ]
      · have hHv0 := mulVec_eq_zero_of_posSemidef_quad_eq_zero hH
          (le_antisymm (hall i hμ) (hc_nonneg i))
        have hij : (Uᵀ * H * U) i j = 0 := by
          rw [unitary_quadForm_apply hA H i j, Matrix.dotProduct_mulVec,
            ← Matrix.mulVec_transpose, isSymm_of_isHermitian_real hH.isHermitian,
            hHv0, zero_dotProduct]
        simp [hij]
    exact hAH <| by
      calc A * H = U * (Uᵀ * (A * H) * U) * Uᵀ := by
            rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
            simp only [Matrix.mul_assoc, hUU, Matrix.mul_one]
        _ = 0 := by rw [hzero, Matrix.mul_zero, Matrix.zero_mul]
  obtain ⟨i₀, hμne, hcpos⟩ := hex
  have hge : ∀ lam : ℝ,
      Real.exp (-2 * lam * hA.eigenvalues i₀) * (v i₀ ⬝ᵥ (H *ᵥ v i₀)) ≤
        sharpness (hessianMatrix L ((NormedSpace.exp (lam • A)).toEuclideanLin θ)) := fun lam ↦ by
    rw [sharpness_exp_symmetry hL hA hInv θ lam]
    exact Finset.single_le_sum
      (f := fun i : Fin p ↦ Real.exp (-2 * lam * hA.eigenvalues i) * (v i ⬝ᵥ (H *ᵥ v i)))
      (fun i _ ↦ mul_nonneg (Real.exp_pos _).le (hc_nonneg i)) (Finset.mem_univ i₀)
  rcases lt_or_gt_of_ne hμne with hμneg | hμpos
  · left
    have hlin : Tendsto (fun lam : ℝ ↦ -2 * lam * hA.eigenvalues i₀) atTop atTop := by
      rw [show (fun lam : ℝ ↦ -2 * lam * hA.eigenvalues i₀) =
          fun lam ↦ (-2 * hA.eigenvalues i₀) * lam from funext fun _ ↦ by ring]
      exact tendsto_id.const_mul_atTop (by linarith)
    exact tendsto_atTop_mono hge ((Real.tendsto_exp_atTop.comp hlin).atTop_mul_const hcpos)
  · right
    have hlin : Tendsto (fun lam : ℝ ↦ -2 * lam * hA.eigenvalues i₀) atBot atTop := by
      rw [show (fun lam : ℝ ↦ -2 * lam * hA.eigenvalues i₀) =
          fun lam ↦ (-2 * hA.eigenvalues i₀) * lam from funext fun _ ↦ by ring]
      exact tendsto_id.const_mul_atBot_of_neg (by linarith)
    exact tendsto_atTop_mono hge ((Real.tendsto_exp_atTop.comp hlin).atTop_mul_const hcpos)

/-- Unboundedness form of repaired Lemma 1: for every `M : ℝ`, there exists `λ : ℝ` with
`M < T(e^{λA} θ)` and `M < |T(e^{λA} θ)|`. -/
theorem lemma_sharpness_unbounded_of_posSemidef {p : ℕ} {L : EuclideanSpace ℝ (Fin p) → ℝ}
    (hL : ContDiff ℝ 2 L) {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsHermitian)
    (hInv : ∀ lam : ℝ, ∀ u, L ((NormedSpace.exp (lam • A)).toEuclideanLin u) = L u)
    {θ : EuclideanSpace ℝ (Fin p)}
    (hH : (hessianMatrix L θ).PosSemidef) (hAH : A * hessianMatrix L θ ≠ 0) (M : ℝ) :
    ∃ lam : ℝ,
      M < sharpness (hessianMatrix L ((NormedSpace.exp (lam • A)).toEuclideanLin θ)) ∧
        M < |sharpness (hessianMatrix L ((NormedSpace.exp (lam • A)).toEuclideanLin θ))| := by
  rcases lemma_sharpness_of_posSemidef hL hA hInv hH hAH with hTop | hBot
  · obtain ⟨lam, hlam⟩ := (Filter.tendsto_atTop.mp hTop (M + 1)).exists
    exact ⟨lam, by linarith, lt_of_lt_of_le (by linarith) (le_abs_self _)⟩
  · obtain ⟨lam, hlam⟩ := (Filter.tendsto_atTop.mp hBot (M + 1)).exists
    exact ⟨lam, by linarith, lt_of_lt_of_le (by linarith) (le_abs_self _)⟩

/-- Erratum 1 counterexample (`lemma:sharpness` literal statement is false without `H.PosSemidef`):
for `L(θ₀, θ₁) = (1/2)(1 - θ₀ θ₁)²` and `A = diag(1, -1)` at `θ = 0`, all literal hypotheses of
Lemma 1 hold (`A` is symmetric, `L(e^{λA} u) = L(u)`, and `A H(0) ≠ 0`), yet
`T(e^{λA} 0) = 0` for every `λ : ℝ`. -/
theorem lemma_sharpness_literal_false :
    let L : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ ↦ (1 / 2 : ℝ) * (1 - θ 0 * θ 1) ^ 2
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
    let θ : EuclideanSpace ℝ (Fin 2) := 0
    ContDiff ℝ 2 L ∧
      A.IsHermitian ∧
      (∀ lam : ℝ, ∀ u, L ((NormedSpace.exp (lam • A)).toEuclideanLin u) = L u) ∧
      A * hessianMatrix L θ ≠ 0 ∧
      ∀ lam : ℝ,
        sharpness (hessianMatrix L ((NormedSpace.exp (lam • A)).toEuclideanLin θ)) = 0 := by
  intro L A θ
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hL : ContDiff ℝ 2 L :=
    contDiff_const.mul ((contDiff_const.sub (p0.contDiff.mul p1.contDiff)).pow 2)
  have hA : A.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.diagonal]
  have hInv : ∀ lam : ℝ, ∀ u, L ((NormedSpace.exp (lam • A)).toEuclideanLin u) = L u := by
    intro lam u
    have hlamA : lam • A = Matrix.diagonal ![lam, -lam] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.diagonal]
    have hexp : NormedSpace.exp (lam • A) = Matrix.diagonal ![Real.exp lam, Real.exp (-lam)] := by
      rw [hlamA, Matrix.exp_diagonal]; ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, Real.exp_eq_exp_ℝ]
    have hprod : ((NormedSpace.exp (lam • A)).toEuclideanLin u) 0 *
        ((NormedSpace.exp (lam • A)).toEuclideanLin u) 1 = u 0 * u 1 := by
      rw [hexp]
      change (Matrix.diagonal ![Real.exp lam, Real.exp (-lam)] *ᵥ u.ofLp) 0 *
        (Matrix.diagonal ![Real.exp lam, Real.exp (-lam)] *ᵥ u.ofLp) 1 = u.ofLp 0 * u.ofLp 1
      simp only [Matrix.mulVec_diagonal, Matrix.cons_val_zero, Matrix.cons_val_one]
      calc Real.exp lam * u.ofLp 0 * (Real.exp (-lam) * u.ofLp 1)
          = (Real.exp lam * Real.exp (-lam)) * (u.ofLp 0 * u.ofLp 1) := by ring
        _ = u.ofLp 0 * u.ofLp 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    simp only [L, hprod]
  have hfL : ∀ u : EuclideanSpace ℝ (Fin 2), fderiv ℝ L u =
      ((u 0 * u 1 - 1) * u 1) • p0 + ((u 0 * u 1 - 1) * u 0) • p1 := fun u ↦ by
    have hfull : HasFDerivAt L
        ((1 / 2 : ℝ) • ((2 • ((1 : ℝ) - u 0 * u 1) ^ (2 - 1)) • (0 - (u 0 • p1 + u 1 • p0)))) u :=
      (((hasFDerivAt_const (1 : ℝ) u).sub
        (p0.hasFDerivAt.mul p1.hasFDerivAt)).pow 2).const_mul (1 / 2 : ℝ)
    rw [hfull.fderiv]; ext v
    simp only [add_apply, smul_apply, sub_apply, zero_apply, smul_eq_mul, nsmul_eq_mul,
      p0, p1, EuclideanSpace.proj, PiLp.proj_apply]
    ring
  have hgrad0 : (fun u ↦ fderiv ℝ L u (EuclideanSpace.single (0 : Fin 2) 1)) =
      fun u ↦ (u 0 * u 1 - 1) * u 1 := by
    ext u; rw [hfL u]
    simp [p0, p1, EuclideanSpace.proj, EuclideanSpace.single]
  have hgrad1 : (fun u ↦ fderiv ℝ L u (EuclideanSpace.single (1 : Fin 2) 1)) =
      fun u ↦ (u 0 * u 1 - 1) * u 0 := by
    ext u; rw [hfL u]
    simp [p0, p1, EuclideanSpace.proj, EuclideanSpace.single]
  have hfd0 : fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 2) ↦ (u 0 * u 1 - 1) * u 1) 0 = -p1 := by
    have hraw := (((p0.hasFDerivAt (x := (0 : EuclideanSpace ℝ (Fin 2)))).mul
      (p1.hasFDerivAt (x := 0))).sub (hasFDerivAt_const (1 : ℝ) 0)).mul (p1.hasFDerivAt (x := 0))
    have hfun : (fun u : EuclideanSpace ℝ (Fin 2) ↦ (u 0 * u 1 - 1) * u 1) =
        ((⇑p0 * ⇑p1 - fun _ ↦ 1) * ⇑p1) := rfl
    rw [hfun, hraw.fderiv]; ext v
    simp [p0, p1, EuclideanSpace.proj]
  have hfd1 : fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 2) ↦ (u 0 * u 1 - 1) * u 0) 0 = -p0 := by
    have hraw := (((p0.hasFDerivAt (x := (0 : EuclideanSpace ℝ (Fin 2)))).mul
      (p1.hasFDerivAt (x := 0))).sub (hasFDerivAt_const (1 : ℝ) 0)).mul (p0.hasFDerivAt (x := 0))
    have hfun : (fun u : EuclideanSpace ℝ (Fin 2) ↦ (u 0 * u 1 - 1) * u 0) =
        ((⇑p0 * ⇑p1 - fun _ ↦ 1) * ⇑p0) := rfl
    rw [hfun, hraw.fderiv]; ext v
    simp [p0, p1, EuclideanSpace.proj]
  have hH00 : hessianMatrix L θ 0 0 = 0 := by
    rw [hessianMatrix_apply, hgrad0, hfd0]
    simp [p1, EuclideanSpace.proj, EuclideanSpace.single]
  have hH01 : hessianMatrix L θ 0 1 = -1 := by
    rw [hessianMatrix_apply, hgrad0, hfd0]
    simp [p1, EuclideanSpace.proj, EuclideanSpace.single]
  have hH11 : hessianMatrix L θ 1 1 = 0 := by
    rw [hessianMatrix_apply, hgrad1, hfd1]
    simp [p0, EuclideanSpace.proj, EuclideanSpace.single]
  have hAH : A * hessianMatrix L θ ≠ 0 := fun h0 ↦ by
    have h01 := congrFun (congrFun h0 0) 1
    simp [A, Matrix.diagonal_mul, hH01] at h01
  have hsharp : ∀ lam : ℝ,
      sharpness (hessianMatrix L ((NormedSpace.exp (lam • A)).toEuclideanLin θ)) = 0 := fun lam ↦ by
    rw [show (NormedSpace.exp (lam • A)).toEuclideanLin θ = θ from map_zero _,
      sharpness_eq_trace, Matrix.trace]
    simp [Fin.sum_univ_two, hH00, hH11]
  exact ⟨hL, hA, hInv, hAH, hsharp⟩

/-! ### Two-layer linear network rescaling example (Section 3.2, eq. 248 and 252) -/

/-- Exact two-layer linear network sharpness `T(W₁, W₀) = ‖W₁‖_F² Tr(Sx) + d_y Tr(W₀ Sx W₀ᵀ)`
(eq. 248 of `main.tex`). -/
theorem linearNetSharpness_two_layer {dims : ℕ → ℕ} (W : WeightTuple 2 dims)
    (Sx : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ) :
    linearNetSharpness W Sx =
      ((W ⟨1, Nat.one_lt_two⟩)ᵀ * W ⟨1, Nat.one_lt_two⟩).trace * Sx.trace +
        (dims 2 : ℝ) * (W ⟨0, Nat.zero_lt_two⟩ * Sx * (W ⟨0, Nat.zero_lt_two⟩)ᵀ).trace := by
  rw [linearNetSharpness_def, Fin.sum_univ_two]
  have hs0 : suffixProd W ⟨0, Nat.zero_lt_two⟩ = W ⟨1, Nat.one_lt_two⟩ := by
    rw [suffixProd_def]
    change suffixProdAux W 1 (Nat.le_of_lt Nat.one_lt_two) = W ⟨1, Nat.one_lt_two⟩
    rw [suffixProdAux_lt W Nat.one_lt_two, suffixProdAux_self, Matrix.one_mul]
  have hp1 : prefixProd W ⟨1, Nat.one_lt_two⟩ = W ⟨0, Nat.zero_lt_two⟩ := by
    rw [prefixProd_def]
    change prefixProdAux W 1 (Nat.le_of_lt Nat.one_lt_two) = W ⟨0, Nat.zero_lt_two⟩
    rw [prefixProdAux_succ, prefixProdAux_zero, Matrix.mul_one]
  change ((suffixProd W ⟨0, Nat.zero_lt_two⟩)ᵀ * suffixProd W ⟨0, Nat.zero_lt_two⟩).trace *
      (prefixProd W ⟨0, Nat.zero_lt_two⟩ * Sx * (prefixProd W ⟨0, Nat.zero_lt_two⟩)ᵀ).trace +
    ((suffixProd W ⟨1, Nat.one_lt_two⟩)ᵀ * suffixProd W ⟨1, Nat.one_lt_two⟩).trace *
      (prefixProd W ⟨1, Nat.one_lt_two⟩ * Sx * (prefixProd W ⟨1, Nat.one_lt_two⟩)ᵀ).trace = _
  rw [prefixProd_zero W Nat.zero_lt_two, hs0, hp1, suffixProd_last W]
  simp [Matrix.trace_one]

/-- Scalar rescaling `(W₀, W₁) ↦ (λ⁻¹ W₀, λ W₁)` of a two-layer linear network. -/
noncomputable def twoLayerRescale {dims : ℕ → ℕ} (W : WeightTuple 2 dims) (lam : ℝ) :
    WeightTuple 2 dims :=
  fun k ↦
    if h : k.val = 0 then
      (congrArg (fun t ↦ Matrix (Fin (dims (t + 1))) (Fin (dims t)) ℝ) h.symm) ▸
        (lam⁻¹ • W ⟨0, Nat.zero_lt_two⟩)
    else
      have h1 : k.val = 1 := by omega
      (congrArg (fun t ↦ Matrix (Fin (dims (t + 1))) (Fin (dims t)) ℝ) h1.symm) ▸
        (lam • W ⟨1, Nat.one_lt_two⟩)

@[simp]
lemma twoLayerRescale_zero {dims : ℕ → ℕ} (W : WeightTuple 2 dims) (lam : ℝ) :
    twoLayerRescale W lam 0 = lam⁻¹ • W 0 := by
  simp [twoLayerRescale]

@[simp]
lemma twoLayerRescale_one {dims : ℕ → ℕ} (W : WeightTuple 2 dims) (lam : ℝ) :
    twoLayerRescale W lam 1 = lam • W 1 := by
  simp [twoLayerRescale]

/-- Scalar rescaling `(λ⁻¹ W₀, λ W₁)` preserves the end-to-end map for `λ ≠ 0`. -/
theorem networkMap_twoLayerRescale {dims : ℕ → ℕ} (W : WeightTuple 2 dims) {lam : ℝ}
    (hlam : lam ≠ 0) :
    networkMap (twoLayerRescale W lam) = networkMap W := by
  simp only [networkMap_def, prefixProdAux_succ, prefixProdAux_zero, Matrix.mul_one,
    Fin.zero_eta, Fin.mk_one, twoLayerRescale_one, twoLayerRescale_zero, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hlam, one_smul]

/-- Sharpness of a two-layer linear network diverges to `+∞` as `λ → +∞` along `(λ⁻¹ W₀, λ W₁)`
whenever `‖W₁‖_F² Tr(Sx) > 0` (eq. 252 of `main.tex`). -/
theorem tendsto_linearNetSharpness_twoLayerRescale {dims : ℕ → ℕ} (W : WeightTuple 2 dims)
    (Sx : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ)
    (hpos : 0 < ((W ⟨1, Nat.one_lt_two⟩)ᵀ * W ⟨1, Nat.one_lt_two⟩).trace * Sx.trace) :
    Tendsto (fun lam : ℝ ↦ linearNetSharpness (twoLayerRescale W lam) Sx) atTop atTop := by
  have heq : (fun lam : ℝ ↦ linearNetSharpness (twoLayerRescale W lam) Sx) =
      fun lam ↦ lam ^ 2 * (((W ⟨1, Nat.one_lt_two⟩)ᵀ * W ⟨1, Nat.one_lt_two⟩).trace * Sx.trace) +
        (lam⁻¹) ^ 2 *
          ((dims 2 : ℝ) * (W ⟨0, Nat.zero_lt_two⟩ * Sx * (W ⟨0, Nat.zero_lt_two⟩)ᵀ).trace) := by
    ext lam
    have h0 : twoLayerRescale W lam ⟨0, Nat.zero_lt_two⟩ = lam⁻¹ • W ⟨0, Nat.zero_lt_two⟩ :=
      twoLayerRescale_zero W lam
    have h1 : twoLayerRescale W lam ⟨1, Nat.one_lt_two⟩ = lam • W ⟨1, Nat.one_lt_two⟩ :=
      twoLayerRescale_one W lam
    rw [linearNetSharpness_two_layer, h0, h1]
    simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.trace_smul, smul_eq_mul]
    ring
  rw [heq, Filter.tendsto_atTop]
  have hsq : Tendsto (fun lam : ℝ ↦ lam ^ 2) atTop atTop :=
    tendsto_pow_atTop (by norm_num : 2 ≠ 0)
  have h1 : Tendsto (fun lam : ℝ ↦
      lam ^ 2 * (((W ⟨1, Nat.one_lt_two⟩)ᵀ * W ⟨1, Nat.one_lt_two⟩).trace * Sx.trace))
      atTop atTop :=
    hsq.atTop_mul_const hpos
  have h2 : Tendsto (fun lam : ℝ ↦
      (lam⁻¹) ^ 2 *
        ((dims 2 : ℝ) * (W ⟨0, Nat.zero_lt_two⟩ * Sx * (W ⟨0, Nat.zero_lt_two⟩)ᵀ).trace))
      atTop (nhds 0) := by
    simpa using (tendsto_inv_atTop_zero.pow 2).mul_const
      ((dims 2 : ℝ) * (W ⟨0, Nat.zero_lt_two⟩ * Sx * (W ⟨0, Nat.zero_lt_two⟩)ᵀ).trace)
  intro b
  filter_upwards [h1.eventually (Filter.eventually_ge_atTop (b + 1)),
    h2.eventually (Ici_mem_nhds (by norm_num : (-1 : ℝ) < 0))] with lam hl1 hl2
  linarith

/-! ### Section 2: Minimal Fluctuation Lemma (Lemma 2) -/

/-- Minimal Fluctuation Lemma (`lemma: minimal fluctuation`, `main.tex:294-302` & `583-621`):
for continuous `f, S : ℝ^p → ℝ` with `f` coercive, global minimizers `θ_k` of `f + η_k S`
(`η_k > 0`, `η_k → 0`) converging to `θbar` satisfy: `M = argmin f` is nonempty and compact,
`θbar ∈ M`, and `S(θbar) ≤ S(y)` for all `y ∈ M`. -/
theorem lemma_minimal_fluctuation {p : ℕ} {f S : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf : Continuous f) (hS : Continuous S)
    (hcoerc : Tendsto f (cocompact (EuclideanSpace ℝ (Fin p))) atTop)
    {η : ℕ → ℝ} (hη_pos : ∀ k, 0 < η k) (hη_zero : Tendsto η atTop (nhds 0))
    {θ : ℕ → EuclideanSpace ℝ (Fin p)} {θbar : EuclideanSpace ℝ (Fin p)}
    (hmin : ∀ k u, f (θ k) + η k * S (θ k) ≤ f u + η k * S u)
    (hθ : Tendsto θ atTop (nhds θbar)) :
    let M : Set (EuclideanSpace ℝ (Fin p)) := {u | ∀ v, f u ≤ f v}
    M.Nonempty ∧ IsCompact M ∧ θbar ∈ M ∧ ∀ y ∈ M, S θbar ≤ S y := by
  intro M
  let u₀ : EuclideanSpace ℝ (Fin p) := 0
  let K : Set (EuclideanSpace ℝ (Fin p)) := f ⁻¹' Set.Iic (f u₀)
  have hK_closed : IsClosed K := isClosed_Iic.preimage hf
  have hK_compact : IsCompact K := by
    obtain ⟨C, hC_comp, hC_sub⟩ :=
      Filter.mem_cocompact.mp (hcoerc.eventually (Filter.eventually_ge_atTop (f u₀ + 1)))
    refine hC_comp.of_isClosed_subset hK_closed fun u hu ↦ ?_
    by_contra huC
    have hge : f u₀ + 1 ≤ f u := hC_sub huC
    linarith [show f u ≤ f u₀ from hu]
  obtain ⟨x₀, hx₀K, hx₀min⟩ := hK_compact.exists_isMinOn ⟨u₀, le_rfl⟩ hf.continuousOn
  have hx₀M : x₀ ∈ M := fun v ↦ by
    by_cases hv : v ∈ K
    · exact hx₀min hv
    · exact le_trans hx₀K (le_of_lt (lt_of_not_ge hv))
  have hM_eq : M = f ⁻¹' Set.Iic (f x₀) :=
    Set.ext fun u ↦ ⟨fun hu ↦ hu x₀, fun hu v ↦ le_trans hu (hx₀M v)⟩
  have hM_compact : IsCompact M :=
    hK_compact.of_isClosed_subset (hM_eq ▸ isClosed_Iic.preimage hf) fun u hu ↦ hu u₀
  have hSbar : ∀ y ∈ M, S θbar ≤ S y := fun y hy ↦ by
    refine le_of_tendsto ((hS.tendsto θbar).comp hθ) (Filter.Eventually.of_forall fun k ↦ ?_)
    dsimp only [Function.comp_apply]
    have hdiff : 0 ≤ η k * (S y - S (θ k)) := by linarith [hy (θ k), hmin k y]
    linarith [nonneg_of_mul_nonneg_right hdiff (hη_pos k)]
  have hθbarM : θbar ∈ M := by
    have hftend : Tendsto (fun k ↦ f (θ k) - f x₀) atTop (nhds (f θbar - f x₀)) :=
      ((hf.tendsto θbar).comp hθ).sub_const (f x₀)
    have hrhs : Tendsto (fun k ↦ η k * (S x₀ - S (θ k))) atTop (nhds 0) := by
      simpa using hη_zero.mul (tendsto_const_nhds.sub ((hS.tendsto θbar).comp hθ))
    have hle : f θbar - f x₀ ≤ 0 := le_of_tendsto_of_tendsto hftend hrhs
      (Filter.Eventually.of_forall fun k ↦ by linarith [hmin k x₀])
    exact fun v ↦ le_trans (by linarith) (hx₀M v)
  exact ⟨⟨x₀, hx₀M⟩, hM_compact, hθbarM, hSbar⟩

end Papers.arxiv_2602_05065

end
