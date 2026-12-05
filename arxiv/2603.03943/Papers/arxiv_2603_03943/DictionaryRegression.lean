module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramachandran Anantharaman, Renato Vizuete,
   Julien M. Hendrickx and Alexandre Mauroy, "Identification of Nonlinear Acyclic Networks in
   Continuous Time from Nonzero Initial Conditions and Full Excitations", arXiv:2603.03943,
   https://arxiv.org/abs/2603.03943. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Papers.arxiv_2603_03943.NetworkDynamics

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Dictionary Regression Framework and Higher-Order Derivative Chain Calculus

This module formalizes Assumption `\label{ass:dic_fun}` and the regression-recovery and
higher-order time-derivative calculus shared by the continuous-time identification algorithms of
`main.tex`:

1. **Finite dictionary combinations and least-squares regression**:
   `dictComb`, `dictDesignMatrix`, exact residual identity
   `norm_sq_dictDesignMatrix_toEuclideanLin_sub`, equivalence
   `isLeastSquaresSol_dictDesignMatrix_iff` linking `Matrix.IsLeastSquaresSol` to the finite
   sum-of-squares objective, exact coefficient uniqueness `eq_of_isLeastSquaresSol_dictDesignMatrix`
   and `pinv_dictDesignMatrix_eq_of_injective` when `dictDesignMatrix` has full column rank, and
   the zero-vanishing polynomial dictionary `monomialDict` with Vandermonde nonsingularity
   `monomialDict_mulVecLin_injective`.
2. **Higher-order derivative perturbation calculus for `networkTrajectory`**:
   `iteratedDeriv_comp_eq_of_eq_le`, `iteratedDeriv_comp_sub_eq_of_eq_lt`,
   `iteratedDeriv_networkTrajectory_zeroInput_succ`, `deriv_networkTrajectory_zeroInput_zero`, and
   `iteratedDeriv_networkTrajectory_zeroInput_sub_eq`.

## Main declarations

- `Papers.arxiv_2603_03943.dictComb`, `Papers.arxiv_2603_03943.dictComb_def`,
  `Papers.arxiv_2603_03943.isZeroAnalytic_dictComb`,
  `Papers.arxiv_2603_03943.contDiff_dictComb`,
  `Papers.arxiv_2603_03943.dictDesignMatrix`, `Papers.arxiv_2603_03943.dictDesignMatrix_def`,
  `Papers.arxiv_2603_03943.norm_sq_dictDesignMatrix_toEuclideanLin_sub`,
  `Papers.arxiv_2603_03943.isLeastSquaresSol_dictDesignMatrix_iff`,
  `Papers.arxiv_2603_03943.isLeastSquaresSol_dictDesignMatrix_true`,
  `Papers.arxiv_2603_03943.eq_of_isLeastSquaresSol_dictDesignMatrix`,
  `Papers.arxiv_2603_03943.pinv_dictDesignMatrix_eq_of_injective`
- `Papers.arxiv_2603_03943.monomialDict`, `Papers.arxiv_2603_03943.monomialDict_def`,
  `Papers.arxiv_2603_03943.isZeroAnalytic_monomialDict`,
  `Papers.arxiv_2603_03943.monomialDict_mulVecLin_injective`
- `Papers.arxiv_2603_03943.iteratedDeriv_comp_eq_of_eq_le`,
  `Papers.arxiv_2603_03943.iteratedDeriv_comp_sub_eq_of_eq_lt`,
  `Papers.arxiv_2603_03943.iteratedDeriv_networkTrajectory_zeroInput_succ`,
  `Papers.arxiv_2603_03943.deriv_networkTrajectory_zeroInput_zero`,
  `Papers.arxiv_2603_03943.iteratedDeriv_networkTrajectory_zeroInput_sub_eq`

## Source correspondence

- `main.tex`:
  - Assumption `\label{ass:dic_fun}` (`\eqref{eq:dic_fun}`, ll. 530–539): `dictComb`,
    `dictDesignMatrix`, `isLeastSquaresSol_dictDesignMatrix_iff`,
    `eq_of_isLeastSquaresSol_dictDesignMatrix`.
  - Section `\label{sec:algo}` (ll. 541, 585–645, 704–775, 814, 850–855):
    `monomialDict_mulVecLin_injective`, `iteratedDeriv_comp_sub_eq_of_eq_lt`,
    `iteratedDeriv_networkTrajectory_zeroInput_succ`,
    `iteratedDeriv_networkTrajectory_zeroInput_sub_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_03943

open Matrix
open scoped ComplexOrder

section DictionaryRegression

/-- Finite linear combination $\sum_{\ell=1}^{L} \alpha_\ell \phi_\ell(x)$ of known dictionary
functions (`\label{ass:dic_fun}`, `\eqref{eq:dic_fun}`). -/
def dictComb {L : ℕ} (φ : Fin L → ℝ → ℝ) (α : Fin L → ℝ) (x : ℝ) : ℝ :=
  ∑ ℓ : Fin L, α ℓ * φ ℓ x

/-- Definitional unfolding of `dictComb`. -/
lemma dictComb_def {L : ℕ} (φ : Fin L → ℝ → ℝ) (α : Fin L → ℝ) (x : ℝ) :
    dictComb φ α x = ∑ ℓ : Fin L, α ℓ * φ ℓ x := rfl

/-- Evaluation of `dictComb` at `x`. -/
@[simp]
theorem dictComb_apply {L : ℕ} (φ : Fin L → ℝ → ℝ) (α : Fin L → ℝ) (x : ℝ) :
    dictComb φ α x = ∑ ℓ : Fin L, α ℓ * φ ℓ x := rfl

/-- Any finite linear combination of `IsZeroAnalytic` dictionary functions lies in
`IsZeroAnalytic`. -/
theorem isZeroAnalytic_dictComb {L : ℕ} {φ : Fin L → ℝ → ℝ}
    (hφ : ∀ ℓ : Fin L, IsZeroAnalytic (φ ℓ)) (α : Fin L → ℝ) :
    IsZeroAnalytic (dictComb φ α) := by
  induction L with
  | zero =>
    have h0 : dictComb φ α = 0 := by ext x; simp
    rw [h0]
    exact isZeroAnalytic_zero
  | succ L ih =>
    have hhead : IsZeroAnalytic (fun x ↦ α 0 * φ 0 x) := (hφ 0).const_mul (α 0)
    have htail : IsZeroAnalytic (dictComb (fun ℓ : Fin L ↦ φ ℓ.succ)
        (fun ℓ : Fin L ↦ α ℓ.succ)) := ih (fun ℓ ↦ hφ ℓ.succ) _
    have hsplit : dictComb φ α =
        (fun x ↦ α 0 * φ 0 x) + dictComb (fun ℓ : Fin L ↦ φ ℓ.succ) (fun ℓ ↦ α ℓ.succ) := by
      ext x
      simp [Fin.sum_univ_succ]
    rw [hsplit]
    exact hhead.add htail

/-- Any finite linear combination of `ContDiff ℝ ⊤` dictionary functions is `ContDiff ℝ ⊤`. -/
theorem contDiff_dictComb {L : ℕ} {φ : Fin L → ℝ → ℝ}
    (hφ : ∀ ℓ : Fin L, ContDiff ℝ ⊤ (φ ℓ)) (α : Fin L → ℝ) :
    ContDiff ℝ ⊤ (dictComb φ α) :=
  ContDiff.sum fun ℓ _ ↦ contDiff_const.mul (hφ ℓ)

/-- The `K × L` design matrix `(dictDesignMatrix φ pts) k ℓ = φ ℓ (pts k)` associated with
dictionary `φ` and sample points `pts`. -/
def dictDesignMatrix {K L : ℕ} (φ : Fin L → ℝ → ℝ) (pts : Fin K → ℝ) :
    Matrix (Fin K) (Fin L) ℝ :=
  Matrix.of fun k ℓ ↦ φ ℓ (pts k)

/-- Definitional unfolding of `dictDesignMatrix`. -/
lemma dictDesignMatrix_def {K L : ℕ} (φ : Fin L → ℝ → ℝ) (pts : Fin K → ℝ) :
    dictDesignMatrix φ pts = Matrix.of fun k ℓ ↦ φ ℓ (pts k) := rfl

/-- Entrywise evaluation of `dictDesignMatrix`. -/
@[simp, grind =]
theorem dictDesignMatrix_apply {K L : ℕ} (φ : Fin L → ℝ → ℝ) (pts : Fin K → ℝ)
    (k : Fin K) (ℓ : Fin L) : dictDesignMatrix φ pts k ℓ = φ ℓ (pts k) := rfl

/-- Matrix-vector product of `dictDesignMatrix φ pts` with coefficients `α` evaluates `dictComb`
at each sample point `pts k`. -/
@[simp]
theorem dictDesignMatrix_mulVec {K L : ℕ} (φ : Fin L → ℝ → ℝ) (pts : Fin K → ℝ)
    (α : Fin L → ℝ) (k : Fin K) :
    ((dictDesignMatrix φ pts) *ᵥ α) k = dictComb φ α (pts k) := by
  simp only [Matrix.mulVec, dotProduct, dictDesignMatrix_apply, dictComb_apply, mul_comm]

/-- Squared Euclidean residual of `(dictDesignMatrix φ pts, y)` equals the finite sum of squared
regression errors $\sum_{k=1}^K \left(\sum_{\ell=1}^L \alpha_\ell \phi_\ell(x_k) - y_k\right)^2$.
-/
theorem norm_sq_dictDesignMatrix_toEuclideanLin_sub {K L : ℕ} (φ : Fin L → ℝ → ℝ)
    (pts : Fin K → ℝ) (y : Fin K → ℝ) (α : Fin L → ℝ) :
    ‖(dictDesignMatrix φ pts).toEuclideanLin (WithLp.toLp 2 α) - WithLp.toLp 2 y‖ ^ 2 =
      ∑ k : Fin K, (dictComb φ α (pts k) - y k) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PiLp.sub_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
    WithLp.ofLp_toLp, dictDesignMatrix_mulVec, Real.norm_eq_abs, sq_abs]

/-- `WithLp.toLp 2 α` is a Euclidean least-squares solution for `(dictDesignMatrix φ pts,
WithLp.toLp 2 y)` if and only if `α` minimizes the finite sum-of-squares objective. -/
theorem isLeastSquaresSol_dictDesignMatrix_iff {K L : ℕ} (φ : Fin L → ℝ → ℝ)
    (pts : Fin K → ℝ) (y : Fin K → ℝ) (α : Fin L → ℝ) :
    (dictDesignMatrix φ pts).IsLeastSquaresSol (WithLp.toLp 2 y) (WithLp.toLp 2 α) ↔
      ∀ β : Fin L → ℝ,
        ∑ k : Fin K, (dictComb φ α (pts k) - y k) ^ 2 ≤
          ∑ k : Fin K, (dictComb φ β (pts k) - y k) ^ 2 := by
  rw [Matrix.isLeastSquaresSol_iff]
  constructor
  · intro h β
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (h (WithLp.toLp 2 β)) 2
    rwa [norm_sq_dictDesignMatrix_toEuclideanLin_sub,
      norm_sq_dictDesignMatrix_toEuclideanLin_sub] at hsq
  · intro h β
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_dictDesignMatrix_toEuclideanLin_sub,
      ← (WithLp.toLp_ofLp (p := 2) β), norm_sq_dictDesignMatrix_toEuclideanLin_sub]
    exact h β.ofLp

/-- Under exact measurements `y k = dictComb φ α (pts k)`, `WithLp.toLp 2 α` is a Euclidean
least-squares solution. -/
theorem isLeastSquaresSol_dictDesignMatrix_true {K L : ℕ} (φ : Fin L → ℝ → ℝ)
    (pts : Fin K → ℝ) (y : Fin K → ℝ) (α : Fin L → ℝ)
    (hy : ∀ k : Fin K, y k = dictComb φ α (pts k)) :
    (dictDesignMatrix φ pts).IsLeastSquaresSol (WithLp.toLp 2 y) (WithLp.toLp 2 α) := by
  refine Matrix.isLeastSquaresSol_of_toEuclideanLin_eq ?_
  ext k
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, hy k]

/-- If `dictDesignMatrix φ pts` has injective `mulVecLin` (full column rank) and `y k = dictComb φ
α_true (pts k)`, then every Euclidean least-squares minimizer recovers `α_true` uniquely. -/
theorem eq_of_isLeastSquaresSol_dictDesignMatrix {K L : ℕ} (φ : Fin L → ℝ → ℝ)
    (pts : Fin K → ℝ) (y : Fin K → ℝ) (α_true : Fin L → ℝ)
    (hy : ∀ k : Fin K, y k = dictComb φ α_true (pts k))
    (hinj : Function.Injective (dictDesignMatrix φ pts).mulVecLin)
    {α_hat : EuclideanSpace ℝ (Fin L)}
    (hsol : (dictDesignMatrix φ pts).IsLeastSquaresSol (WithLp.toLp 2 y) α_hat) :
    α_hat.ofLp = α_true := by
  have hle : ‖(dictDesignMatrix φ pts).toEuclideanLin α_hat - WithLp.toLp 2 y‖ ≤
      ‖(dictDesignMatrix φ pts).toEuclideanLin (WithLp.toLp 2 α_true) - WithLp.toLp 2 y‖ :=
    hsol (WithLp.toLp 2 α_true)
  have htrue : (dictDesignMatrix φ pts).toEuclideanLin (WithLp.toLp 2 α_true) =
      WithLp.toLp 2 y := by
    ext k
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, hy k]
  rw [htrue, sub_self, norm_zero] at hle
  have hzero : (dictDesignMatrix φ pts).toEuclideanLin α_hat - WithLp.toLp 2 y = 0 :=
    norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  have hlin : (dictDesignMatrix φ pts).toEuclideanLin α_hat =
      (dictDesignMatrix φ pts).toEuclideanLin (WithLp.toLp 2 α_true) :=
    (sub_eq_zero.mp hzero).trans htrue.symm
  have hmv : (dictDesignMatrix φ pts).mulVecLin α_hat.ofLp =
      (dictDesignMatrix φ pts).mulVecLin α_true := by
    ext k
    have hk := congrArg (fun v : EuclideanSpace ℝ (Fin K) ↦ v.ofLp k) hlin
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hk
  exact hinj hmv

/-- Under injective `dictDesignMatrix`, the Moore–Penrose least-squares estimator
`(dictDesignMatrix φ pts).pinv.toEuclideanLin (WithLp.toLp 2 y)` recovers `α_true` exactly. -/
theorem pinv_dictDesignMatrix_eq_of_injective {K L : ℕ} (φ : Fin L → ℝ → ℝ)
    (pts : Fin K → ℝ) (y : Fin K → ℝ) (α_true : Fin L → ℝ)
    (hy : ∀ k : Fin K, y k = dictComb φ α_true (pts k))
    (hinj : Function.Injective (dictDesignMatrix φ pts).mulVecLin) :
    ((dictDesignMatrix φ pts).pinv.toEuclideanLin (WithLp.toLp 2 y)).ofLp = α_true :=
  eq_of_isLeastSquaresSol_dictDesignMatrix φ pts y α_true hy hinj
    (Matrix.isLeastSquaresSol_pinv (dictDesignMatrix φ pts) (WithLp.toLp 2 y))

/-- Zero-vanishing monomial dictionary `φ ℓ x = x ^ (ℓ.1 + 1)` of degree `1` through `L`. -/
def monomialDict (L : ℕ) (ℓ : Fin L) (x : ℝ) : ℝ :=
  x ^ (ℓ.1 + 1)

/-- Definitional unfolding of `monomialDict`. -/
lemma monomialDict_def (L : ℕ) (ℓ : Fin L) (x : ℝ) :
    monomialDict L ℓ x = x ^ (ℓ.1 + 1) := rfl

/-- Evaluation of `monomialDict`. -/
@[simp, grind =]
theorem monomialDict_apply (L : ℕ) (ℓ : Fin L) (x : ℝ) :
    monomialDict L ℓ x = x ^ (ℓ.1 + 1) := rfl

/-- Every function in `monomialDict L` belongs to `IsZeroAnalytic`. -/
theorem isZeroAnalytic_monomialDict (L : ℕ) (ℓ : Fin L) :
    IsZeroAnalytic (monomialDict L ℓ) :=
  isZeroAnalytic_pow_succ ℓ.1

/-- Every function in `monomialDict L` is `ContDiff ℝ ⊤`. -/
theorem contDiff_monomialDict (L : ℕ) (ℓ : Fin L) :
    ContDiff ℝ ⊤ (monomialDict L ℓ) :=
  (isZeroAnalytic_monomialDict L ℓ).contDiff

/-- **Vandermonde full-column-rank theorem**: if `pts : Fin K → ℝ` restricts along an injection
`idx : Fin L → Fin K` to `L` pairwise distinct nonzero real numbers, then `dictDesignMatrix
(monomialDict L) pts` has injective `mulVecLin`. -/
theorem monomialDict_mulVecLin_injective {K L : ℕ} {pts : Fin K → ℝ}
    (idx : Fin L → Fin K) (hdistinct : Function.Injective (fun i ↦ pts (idx i)))
    (hnz : ∀ i : Fin L, pts (idx i) ≠ 0) :
    Function.Injective (dictDesignMatrix (monomialDict L) pts).mulVecLin := by
  classical
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  let w : Fin L → ℝ := fun i ↦ pts (idx i)
  let M : Matrix (Fin L) (Fin L) ℝ := Matrix.of fun i ℓ ↦ w i ^ (ℓ.1 + 1)
  have hMv : M *ᵥ v = 0 := by
    ext i
    have hrow := congrFun hv (idx i)
    simpa [M, w, Matrix.mulVec, dotProduct] using hrow
  have hMeq : M = Matrix.diagonal w * Matrix.vandermonde w := by
    ext i ℓ
    simp only [M, Matrix.of_apply, Matrix.diagonal_mul, Matrix.vandermonde_apply]
    ring
  have hdet_van : (Matrix.vandermonde w).det ≠ 0 := by
    intro h0
    obtain ⟨i, j, hij, hne⟩ := (Matrix.det_vandermonde_eq_zero_iff (v := w)).mp h0
    exact hne (hdistinct hij)
  have hdet_diag : (Matrix.diagonal w).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hnz i
  have hdet_M : M.det ≠ 0 := by
    rw [hMeq, Matrix.det_mul]
    exact mul_ne_zero hdet_diag hdet_van
  by_contra hv0
  exact hdet_M ((Matrix.exists_mulVec_eq_zero_iff (M := M)).mp ⟨v, hv0, hMv⟩)

end DictionaryRegression

section IteratedDerivCalculus

private theorem contDiff_deriv_top {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv g) :=
  (contDiff_infty_iff_deriv.mp hg).2

/-- For smooth (`ContDiff ℝ ⊤`) edge functions and zero excitation, every node trajectory is
smooth (`ContDiff ℝ ⊤`) in time `t`. -/
theorem contDiff_networkTrajectory_zeroInput {V : Type*} [Fintype V]
    {D : Digraph V} (hD : D.IsAcyclic) {f : V → V → ℝ → ℝ}
    (hf : ∀ a b, D.Adj b a → ContDiff ℝ (⊤ : ℕ∞) (f a b)) (x₀ : V → ℝ) (j : V) :
    ContDiff ℝ (⊤ : ℕ∞) (networkTrajectory D hD f x₀ 0 j) := by
  have h := (contDiff_networkTrajectory_constInput hD hf j).comp
    ((contDiff_const (c := x₀)).prodMk
      ((contDiff_const (c := (0 : V → ℝ))).prodMk contDiff_id))
  simpa only [Function.comp_def, id_eq, show (fun _ : ℝ ↦ (0 : V → ℝ)) = 0 from rfl] using h

/-- If two smooth functions `y, y' : ℝ → ℝ` agree in all derivatives of order `≤ m` at `0`, then
for every smooth `g : ℝ → ℝ`, `g ∘ y` and `g ∘ y'` agree in all derivatives of order `≤ m` at `0`.
-/
theorem iteratedDeriv_comp_eq_of_eq_le {m : ℕ} :
    ∀ {g : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) g →
      ∀ {y y' : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) y → ContDiff ℝ (⊤ : ℕ∞) y' →
      (∀ k ≤ m, iteratedDeriv k y 0 = iteratedDeriv k y' 0) →
      ∀ k ≤ m, iteratedDeriv k (fun t ↦ g (y t)) 0 = iteratedDeriv k (fun t ↦ g (y' t)) 0 := by
  induction m with
  | zero =>
    intro g _ y y' _ _ heq k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simpa using congrArg g (heq 0 le_rfl)
  | succ m ih =>
    intro g hg y y' hy hy' heq k hk
    rcases k with _ | r
    · simpa using congrArg g (heq 0 (Nat.zero_le _))
    · have hderiv_eq : ∀ {z : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) z →
          deriv (fun t ↦ g (z t)) = fun t ↦ deriv g (z t) * deriv z t := by
        intro z hz
        ext t
        have hcomp := (hg.differentiable (by simp) (z t)).hasDerivAt.comp t
          (hz.differentiable (by simp) t).hasDerivAt
        exact hcomp.deriv
      have hcd_dg : ContDiff ℝ (⊤ : ℕ∞) (deriv g) := contDiff_deriv_top hg
      have hcd_dy : ContDiff ℝ (⊤ : ℕ∞) (deriv y) := contDiff_deriv_top hy
      have hcd_dy' : ContDiff ℝ (⊤ : ℕ∞) (deriv y') := contDiff_deriv_top hy'
      have hcd_dgy : ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ deriv g (y t)) := hcd_dg.comp hy
      have hcd_dgy' : ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ deriv g (y' t)) := hcd_dg.comp hy'
      rw [iteratedDeriv_succ', iteratedDeriv_succ', hderiv_eq hy, hderiv_eq hy',
        iteratedDeriv_fun_mul (hcd_dgy.contDiffAt.of_le (by simp))
          (hcd_dy.contDiffAt.of_le (by simp)),
        iteratedDeriv_fun_mul (hcd_dgy'.contDiffAt.of_le (by simp))
          (hcd_dy'.contDiffAt.of_le (by simp))]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hj_le : j ≤ m := by omega
      have hdg := ih hcd_dg hy hy' (fun p hp ↦ heq p (Nat.le_succ_of_le hp)) j hj_le
      have hdy : iteratedDeriv (r - j) (deriv y) 0 = iteratedDeriv (r - j) (deriv y') 0 := by
        rw [← iteratedDeriv_succ', ← iteratedDeriv_succ']
        exact heq (r - j + 1) (by omega)
      rw [hdg, hdy]

/-- **Chain-rule perturbation formula for iterated derivatives**: if `1 ≤ r` and two smooth
functions `y, y'` agree in all derivatives of order `< r` at `0`, then
`iteratedDeriv r (fun t ↦ g (y t)) 0 - iteratedDeriv r (fun t ↦ g (y' t)) 0 = deriv g (y 0) *
(iteratedDeriv r y 0 - iteratedDeriv r y' 0)`. -/
theorem iteratedDeriv_comp_sub_eq_of_eq_lt {r : ℕ} (hr : 1 ≤ r) {g y y' : ℝ → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hy : ContDiff ℝ (⊤ : ℕ∞) y) (hy' : ContDiff ℝ (⊤ : ℕ∞) y')
    (heq : ∀ m < r, iteratedDeriv m y 0 = iteratedDeriv m y' 0) :
    iteratedDeriv r (fun t ↦ g (y t)) 0 - iteratedDeriv r (fun t ↦ g (y' t)) 0 =
      deriv g (y 0) * (iteratedDeriv r y 0 - iteratedDeriv r y' 0) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hderiv_eq : ∀ {z : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) z →
      deriv (fun t ↦ g (z t)) = fun t ↦ deriv g (z t) * deriv z t := by
    intro z hz
    ext t
    have hcomp := (hg.differentiable (by simp) (z t)).hasDerivAt.comp t
      (hz.differentiable (by simp) t).hasDerivAt
    exact hcomp.deriv
  have hcd_dg : ContDiff ℝ (⊤ : ℕ∞) (deriv g) := contDiff_deriv_top hg
  have hcd_dy : ContDiff ℝ (⊤ : ℕ∞) (deriv y) := contDiff_deriv_top hy
  have hcd_dy' : ContDiff ℝ (⊤ : ℕ∞) (deriv y') := contDiff_deriv_top hy'
  have hcd_dgy : ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ deriv g (y t)) := hcd_dg.comp hy
  have hcd_dgy' : ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ deriv g (y' t)) := hcd_dg.comp hy'
  rw [iteratedDeriv_succ', iteratedDeriv_succ', hderiv_eq hy, hderiv_eq hy',
    iteratedDeriv_fun_mul (hcd_dgy.contDiffAt.of_le (by simp))
      (hcd_dy.contDiffAt.of_le (by simp)),
    iteratedDeriv_fun_mul (hcd_dgy'.contDiffAt.of_le (by simp))
      (hcd_dy'.contDiffAt.of_le (by simp)),
    ← Finset.sum_sub_distrib, Finset.sum_range_succ']
  have htail : ∑ x ∈ Finset.range k,
      (↑(k.choose (x + 1)) * iteratedDeriv (x + 1) (fun t ↦ deriv g (y t)) 0 *
          iteratedDeriv (k - (x + 1)) (deriv y) 0 -
        ↑(k.choose (x + 1)) * iteratedDeriv (x + 1) (fun t ↦ deriv g (y' t)) 0 *
          iteratedDeriv (k - (x + 1)) (deriv y') 0) = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.mem_range] at hx
    have hx_le : x + 1 ≤ k := by omega
    have hdg := iteratedDeriv_comp_eq_of_eq_le (m := k) hcd_dg hy hy'
      (fun m hm ↦ heq m (by omega)) (x + 1) hx_le
    have hdy : iteratedDeriv (k - (x + 1)) (deriv y) 0 =
        iteratedDeriv (k - (x + 1)) (deriv y') 0 := by
      rw [← iteratedDeriv_succ', ← iteratedDeriv_succ']
      exact heq (k - (x + 1) + 1) (by omega)
    rw [hdg, hdy, sub_self]
  rw [htail, zero_add]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, iteratedDeriv_zero]
  rw [← iteratedDeriv_succ', ← iteratedDeriv_succ', show y 0 = y' 0 from heq 0 (by omega)]
  ring

/-- Higher-order time derivative of `networkTrajectory` under zero excitation `u = 0` at `t = 0`:
`iteratedDeriv (d + 1) (x i) 0 = ∑ j ∈ inNeighborFinset D i, iteratedDeriv d (f i j ∘ x j) 0`.
-/
theorem iteratedDeriv_networkTrajectory_zeroInput_succ {V : Type*} [Fintype V]
    {D : Digraph V} (hD : D.IsAcyclic) {f : V → V → ℝ → ℝ}
    (hf : ∀ a b, D.Adj b a → ContDiff ℝ (⊤ : ℕ∞) (f a b)) (x₀ : V → ℝ) (i : V) (d : ℕ) :
    iteratedDeriv (d + 1) (networkTrajectory D hD f x₀ 0 i) 0 =
      ∑ j ∈ inNeighborFinset D i,
        iteratedDeriv d (fun t ↦ f i j (networkTrajectory D hD f x₀ 0 j t)) 0 := by
  have hfc : ∀ a b, D.Adj b a → Continuous (f a b) := fun a b hab ↦ (hf a b hab).continuous
  have hderiv : deriv (networkTrajectory D hD f x₀ 0 i) =
      fun t ↦ ∑ j ∈ inNeighborFinset D i, f i j (networkTrajectory D hD f x₀ 0 j t) := by
    ext t
    have hd := hasDerivAt_networkTrajectory hD hfc x₀ (u := 0) continuous_const i t
    simpa only [Pi.zero_apply, add_zero] using hd.deriv
  rw [iteratedDeriv_succ', hderiv]
  refine iteratedDeriv_fun_sum fun j hj ↦ ?_
  have hji : D.Adj j i := mem_inNeighborFinset_iff.mp hj
  have hcd_j := contDiff_networkTrajectory_zeroInput hD hf x₀ j
  exact ((hf i j hji).comp hcd_j).contDiffAt.of_le (by simp)

/-- First time derivative of `networkTrajectory` under zero excitation `u = 0` at `t = 0`:
`deriv (x i) 0 = ∑ j ∈ inNeighborFinset D i, f i j (x₀ j)`. -/
theorem deriv_networkTrajectory_zeroInput_zero {V : Type*} [Fintype V]
    {D : Digraph V} (hD : D.IsAcyclic) {f : V → V → ℝ → ℝ}
    (hf : ∀ a b, D.Adj b a → ContDiff ℝ (⊤ : ℕ∞) (f a b)) (x₀ : V → ℝ) (i : V) :
    deriv (networkTrajectory D hD f x₀ 0 i) 0 =
      ∑ j ∈ inNeighborFinset D i, f i j (x₀ j) := by
  have hfc : ∀ a b, D.Adj b a → Continuous (f a b) := fun a b hab ↦ (hf a b hab).continuous
  have hd := hasDerivAt_networkTrajectory hD hfc x₀ (u := 0) continuous_const i 0
  simpa only [Pi.zero_apply, add_zero, networkTrajectory_zero] using hd.deriv

/-- **First-order perturbation difference identity for `networkTrajectory`**: if `1 ≤ d` and two
smooth edge families `f, f'` agree on `(j, i)` (`f i j = f' i j`) and their trajectories at every
in-neighbor `j` agree up to derivatives `< d` at `t = 0`, then
`iteratedDeriv (d + 1) (x_i^f) 0 - iteratedDeriv (d + 1) (x_i^{f'}) 0 =
∑ j ∈ inNeighborFinset D i, deriv (f i j) (x₀ j) * (iteratedDeriv d (x_j^f) 0 -
iteratedDeriv d (x_j^{f'}) 0)`. -/
theorem iteratedDeriv_networkTrajectory_zeroInput_sub_eq {V : Type*} [Fintype V]
    {D : Digraph V} (hD : D.IsAcyclic) {f f' : V → V → ℝ → ℝ}
    (hf : ∀ a b, D.Adj b a → ContDiff ℝ (⊤ : ℕ∞) (f a b))
    (hf' : ∀ a b, D.Adj b a → ContDiff ℝ (⊤ : ℕ∞) (f' a b))
    (x₀ : V → ℝ) (i : V) {d : ℕ} (hd : 1 ≤ d)
    (hf_eq : ∀ j ∈ inNeighborFinset D i, f i j = f' i j)
    (hprev : ∀ j ∈ inNeighborFinset D i, ∀ m < d,
      iteratedDeriv m (networkTrajectory D hD f x₀ 0 j) 0 =
        iteratedDeriv m (networkTrajectory D hD f' x₀ 0 j) 0) :
    iteratedDeriv (d + 1) (networkTrajectory D hD f x₀ 0 i) 0 -
        iteratedDeriv (d + 1) (networkTrajectory D hD f' x₀ 0 i) 0 =
      ∑ j ∈ inNeighborFinset D i,
        deriv (f i j) (x₀ j) *
          (iteratedDeriv d (networkTrajectory D hD f x₀ 0 j) 0 -
            iteratedDeriv d (networkTrajectory D hD f' x₀ 0 j) 0) := by
  rw [iteratedDeriv_networkTrajectory_zeroInput_succ hD hf,
    iteratedDeriv_networkTrajectory_zeroInput_succ hD hf', ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hji : D.Adj j i := mem_inNeighborFinset_iff.mp hj
  have hcd_y := contDiff_networkTrajectory_zeroInput hD hf x₀ j
  have hcd_y' := contDiff_networkTrajectory_zeroInput hD hf' x₀ j
  rw [← hf_eq j hj]
  have hsub := iteratedDeriv_comp_sub_eq_of_eq_lt hd (hf i j hji) hcd_y hcd_y' (hprev j hj)
  rwa [networkTrajectory_zero] at hsub

end IteratedDerivCalculus

end Papers.arxiv_2603_03943
