module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nawaf Bou-Rabee, Sonja Cox, Roy Schieven,
   "On couplings for kinetic Langevin diffusions", arXiv:2605.31088v1,
   https://arxiv.org/abs/2605.31088v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2605_31088.IteratedOneShot
public import Papers.arxiv_2605_31088.IteratedOneShotExact
public import Papers.arxiv_2605_31088.KineticLangevinSDE.QProcess
public import Papers.arxiv_2605_31088.KineticLangevinSDE.TransitionSemigroup
public import Papers.arxiv_2605_31088.Preliminaries
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.Probability.Distributions.GaussianSum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# Examples and Optimality Criteria for Iterated One-Shot Couplings

Formalization of Section 5.3 and Appendix D of `arXiv:2605.31088` (*On couplings for kinetic
Langevin diffusions* by Nawaf Bou-Rabee, Sonja Cox, and Roy Schieven) under standard Lean axioms.

## Main declarations

* `linearChainCov`, `homogeneousLinearCov`, `hasLaw_autoregressiveChain_inhomogeneous`,
  `hasLaw_autoregressiveChain_linear`, `dTV_inhomogeneousLinearChain_eq`,
  `dTV_homogeneousLinearChain_eq`: Gaussian marginal laws and exact TV distance for linear
  autoregressive chains (Appendix D).
* `mul_cov_mul_transpose_eq_iff_orthogonal`, `mul_cov_mul_transpose_eq_iff_transpose_inv`:
  equivalent characterizations of the optimality condition $A B B^\top A^\top = a^2 B B^\top$.
* `example56_homogeneous_optimality`, `remark58_inhomogeneous_optimality`,
  `example59_inhomogeneous_scaling`, `example510_ou_exact`: optimality of the iterated one-shot
  coupling for homogeneous chains, inhomogeneous chains, scaling chains, and independent
  Ornstein--Uhlenbeck processes.
* `counterexample_example511_paper_bound`, `example511_contracting_bound_repaired`: explicit
  counterexample to the stated contracting-drift bound with $\sqrt{\alpha^{-2} - 1}$ and the
  sharp repaired bound with $\sqrt{1 - \alpha^2}$.
* `example512_free_kinetic_qProj_eq`, `example512_free_kinetic_lambdaMinus_lower`,
  `example512_free_kinetic_lambdaPlus_lower`: step-size deterioration lower bounds for the exact
  discretization of free kinetic Langevin dynamics on both the $-\gamma$ and $0$ eigenspaces.

## Formalization notes

* In Section 5.3 (contracting drift with isotropic noise $B B^\top = \sigma^2 I_d$, $\|A\| \le
  \alpha < 1$), the covariance $\Sigma_n = \sigma^2 \sum_{k=0}^{n-1} A^k (A^\top)^k$ was written
  starting at $k = 1$ instead of $k = 0$, giving denominator $\sqrt{\alpha^{-2} - 1}$ instead of
  $\sqrt{1 - \alpha^2}$. `counterexample_example511_paper_bound` refutes the printed inequality at
  $d = 1, n = 1, A = \frac{1}{2}, B = 1, \alpha = \frac{1}{2}$, and
  `example511_contracting_bound_repaired` proves the sharp corrected bound.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Finset Matrix TauCeti TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2605_31088

/-! ### 1. Gaussian Laws and Total Variation for Linear Chains (Appendix D) -/

section LinearChainCovNoDecidable

variable {ι : Type*} [Fintype ι]

/-- Covariance matrix $\Sigma_n$ of an inhomogeneous linear Gaussian autoregressive chain
$Z_{k+1} = A_k Z_k + B_k \xi_k$: $\Sigma_0 = 0$ and
$\Sigma_{n+1} = A_n \Sigma_n A_n^\top + B_n B_n^\top$. -/
def linearChainCov (A B : ℕ → Matrix ι ι ℝ) : ℕ → Matrix ι ι ℝ
  | 0 => 0
  | n + 1 => A n * linearChainCov A B n * (A n).transpose + B n * (B n).transpose

theorem linearChainCov_def (A B : ℕ → Matrix ι ι ℝ) :
    linearChainCov A B = fun n ↦ match n with
      | 0 => 0
      | n + 1 => A n * linearChainCov A B n * (A n).transpose + B n * (B n).transpose := by
  funext n; cases n <;> rfl

@[simp] theorem linearChainCov_zero (A B : ℕ → Matrix ι ι ℝ) :
    linearChainCov A B 0 = 0 := by rfl

@[simp] theorem linearChainCov_succ (A B : ℕ → Matrix ι ι ℝ) (n : ℕ) :
    linearChainCov A B (n + 1) =
      A n * linearChainCov A B n * (A n).transpose + B n * (B n).transpose := by rfl

private lemma mul_transpose_posSemidef (M : Matrix ι ι ℝ) : (M * M.transpose).PosSemidef := by
  classical
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, mul_one] using
    Matrix.PosSemidef.mul_mul_conjTranspose_same Matrix.PosSemidef.one M

private lemma posSemidef_mul_mul_transpose {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (M : Matrix ι ι ℝ) : (M * S * M.transpose).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosSemidef.mul_mul_conjTranspose_same hS M

theorem linearChainCov_posSemidef (A B : ℕ → Matrix ι ι ℝ) (n : ℕ) :
    (linearChainCov A B n).PosSemidef := by
  induction n with
  | zero => simp [Matrix.PosSemidef.zero]
  | succ n ih =>
    rw [linearChainCov_succ]
    exact (posSemidef_mul_mul_transpose ih (A n)).add (mul_transpose_posSemidef (B n))

end LinearChainCovNoDecidable

section LinearChainLaws

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Explicit sum formula for the covariance of a homogeneous linear Gaussian chain:
$\Sigma_n = \sum_{k=0}^{n-1} A^k B B^\top (A^\top)^k$. -/
def homogeneousLinearCov (A B : Matrix ι ι ℝ) (n : ℕ) : Matrix ι ι ℝ :=
  ∑ k ∈ Finset.range n, A ^ k * (B * B.transpose) * A.transpose ^ k

theorem homogeneousLinearCov_def (A B : Matrix ι ι ℝ) (n : ℕ) :
    homogeneousLinearCov A B n =
      ∑ k ∈ Finset.range n, A ^ k * (B * B.transpose) * A.transpose ^ k := by rfl

theorem linearChainCov_const (A B : Matrix ι ι ℝ) (n : ℕ) :
    linearChainCov (fun _ ↦ A) (fun _ ↦ B) n = homogeneousLinearCov A B n := by
  induction n with
  | zero => simp [homogeneousLinearCov_def]
  | succ n ih =>
    rw [linearChainCov_succ, ih, homogeneousLinearCov_def, homogeneousLinearCov_def,
      Finset.sum_range_succ', Matrix.mul_sum, Matrix.sum_mul]
    simp only [pow_zero, Matrix.one_mul, Matrix.mul_one]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ' A k, pow_succ A.transpose k]; simp only [Matrix.mul_assoc]

private lemma toEuclideanLin_mul_ex (M N : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    (M * N).toEuclideanLin v = M.toEuclideanLin (N.toEuclideanLin v) := by
  ext i; change ((M * N).mulVec v.ofLp) i = (M.mulVec (N.mulVec v.ofLp)) i
  rw [Matrix.mulVec_mulVec]

private lemma toEuclideanLin_smul_ex (c : ℝ) (M : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    (c • M).toEuclideanLin v = c • M.toEuclideanLin v := by ext i; simp

private lemma inner_toEuclideanLin_quad (M S : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    ⟪M.toEuclideanLin v, S.toEuclideanLin (M.toEuclideanLin v)⟫ =
      ⟪v, (M.transpose * S * M).toEuclideanLin v⟫ := by
  have hadj : ⟪M.toEuclideanLin v, S.toEuclideanLin (M.toEuclideanLin v)⟫ =
      ⟪v, M.conjTranspose.toEuclideanLin (S.toEuclideanLin (M.toEuclideanLin v))⟫ := by
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  rw [hadj, ← toEuclideanLin_mul_ex, ← toEuclideanLin_mul_ex,
    Matrix.conjTranspose_eq_transpose_of_trivial]

private lemma sqrt_posDef_unit_and_sq {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    IsUnit (CFC.sqrt S).det ∧ CFC.sqrt S * (CFC.sqrt S).transpose = S := by
  have hR : (CFC.sqrt S).PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)
  have htr : (CFC.sqrt S).transpose = CFC.sqrt S := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hR.isHermitian.eq
  have hpos : 0 < (CFC.sqrt S).det := by
    rw [show (CFC.sqrt S).det = √S.det by simpa using hS.posSemidef.det_sqrt]
    exact Real.sqrt_pos.mpr hS.det_pos
  exact ⟨hpos.ne'.isUnit, by rw [htr]; exact CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg⟩

private lemma mul_transpose_posDef {B : Matrix ι ι ℝ} (hB : IsUnit B.det) :
    (B * B.transpose).PosDef := by
  have hBt : IsUnit B.transpose.det := by simpa using hB
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (mul_transpose_posSemidef B).isHermitian
    fun x hx ↦ ?_
  have hBt_ne : B.transpose.mulVec x ≠ 0 := fun h0 ↦ hx <| by
    have h1 := congrArg B.transpose⁻¹.mulVec h0
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hBt, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h1
  have hdot : star x ⬝ᵥ (B * B.transpose).mulVec x =
      star (B.transpose.mulVec x) ⬝ᵥ B.transpose.mulVec x := by
    simp only [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.mulVec_transpose]
  rw [hdot]
  exact Matrix.dotProduct_self_star_pos_iff.mpr hBt_ne

theorem linearChainCov_posDef {A B : ℕ → Matrix ι ι ℝ} (hB : ∀ k, IsUnit (B k).det)
    {n : ℕ} (hn : 0 < n) : (linearChainCov A B n).PosDef := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [linearChainCov_succ]
  have h1 := posSemidef_mul_mul_transpose (linearChainCov_posSemidef A B m) (A m)
  have h2 := mul_transpose_posDef (hB m)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (h1.isHermitian.add h2.isHermitian) fun x hx ↦ ?_
  rw [Matrix.add_mulVec, dotProduct_add]
  exact add_pos_of_nonneg_of_pos (h1.dotProduct_mulVec_nonneg x) (h2.dotProduct_mulVec_pos hx)

theorem homogeneousLinearCov_posDef {A B : Matrix ι ι ℝ} (hB : IsUnit B.det)
    {n : ℕ} (hn : 0 < n) : (homogeneousLinearCov A B n).PosDef := by
  rw [← linearChainCov_const]; exact linearChainCov_posDef (fun _ ↦ hB) hn

private def linearChainFin (A B : ℕ → Matrix ι ι ℝ) (z₀ : EuclideanSpace ℝ ι) :
    (n : ℕ) → (Fin n → EuclideanSpace ℝ ι) → EuclideanSpace ℝ ι
  | 0, _ => z₀
  | n + 1, w =>
      (A n).toEuclideanLin (linearChainFin A B z₀ n fun i ↦ w i.castSucc) +
        (B n).toEuclideanLin (w (Fin.last n))

private lemma linearChainFin_eq (A B : ℕ → Matrix ι ι ℝ) (z₀ : EuclideanSpace ℝ ι) (n : ℕ)
    (x : ℕ → EuclideanSpace ℝ ι) :
    linearChainFin A B z₀ n (fun i ↦ x i) =
      autoregressiveChain (fun k ↦ (A k).toEuclideanLin) B z₀
        (fun k (y : ℕ → EuclideanSpace ℝ ι) ↦ y k) n x := by
  induction n with
  | zero => rw [linearChainFin, autoregressiveChain_zero]
  | succ n ih =>
    rw [linearChainFin, autoregressiveChain_succ]
    simp only [Fin.val_castSucc, Fin.val_last, ih]

private lemma measurable_linearChainFin (A B : ℕ → Matrix ι ι ℝ) (z₀ : EuclideanSpace ℝ ι)
    (n : ℕ) : Measurable (linearChainFin A B z₀ n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hA := (LinearMap.continuous_of_finiteDimensional (A n).toEuclideanLin).measurable
    have hB := (LinearMap.continuous_of_finiteDimensional (B n).toEuclideanLin).measurable
    exact (hA.comp (ih.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc))).add
      (hB.comp (measurable_pi_apply (Fin.last n)))

private lemma linearChain_comp_noise {Ω : Type*} (A B : ℕ → Matrix ι ι ℝ)
    (z₀ : EuclideanSpace ℝ ι) (ξ : ℕ → Ω → EuclideanSpace ℝ ι) (n : ℕ) (ω : Ω) :
    autoregressiveChain (fun k ↦ (A k).toEuclideanLin) B z₀ ξ n ω =
      autoregressiveChain (fun k ↦ (A k).toEuclideanLin) B z₀
        (fun k (y : ℕ → EuclideanSpace ℝ ι) ↦ y k) n (fun k ↦ ξ k ω) := by
  induction n with
  | zero => simp
  | succ k ih => simp [ih]

private lemma hasLaw_canonical_autoregressiveChain (A B : ℕ → Matrix ι ι ℝ)
    (z₀ : EuclideanSpace ℝ ι) (n : ℕ) :
    HasLaw (autoregressiveChain (fun k ↦ (A k).toEuclideanLin) B z₀
        (fun k (y : ℕ → EuclideanSpace ℝ ι) ↦ y k) n)
      (multivariateGaussian ((linearChainProd A n).toEuclideanLin z₀) (linearChainCov A B n))
      (Measure.infinitePi fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ ι)) := by
  let μ : Measure (ℕ → EuclideanSpace ℝ ι) :=
    Measure.infinitePi fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ ι)
  induction n with
  | zero =>
    have hconst : autoregressiveChain (fun k ↦ (A k).toEuclideanLin) B z₀
        (fun k (y : ℕ → EuclideanSpace ℝ ι) ↦ y k) 0 = fun _ ↦ z₀ :=
      funext fun _ ↦ autoregressiveChain_zero _ _ _ _ _
    rw [hconst, linearChainProd_zero, linearChainCov_zero,
      TauCeti.Probability.multivariateGaussian_zero_right,
      show (1 : Matrix ι ι ℝ).toEuclideanLin z₀ = z₀ by ext i; simp]
    exact ⟨measurable_const.aemeasurable, by simp⟩
  | succ n ih =>
    let X : (ℕ → EuclideanSpace ℝ ι) → EuclideanSpace ℝ ι :=
      fun y ↦ (A n).toEuclideanLin (autoregressiveChain (fun k ↦ (A k).toEuclideanLin) B z₀
        (fun k (y : ℕ → EuclideanSpace ℝ ι) ↦ y k) n y)
    let Y : (ℕ → EuclideanSpace ℝ ι) → EuclideanSpace ℝ ι :=
      fun y ↦ (B n).toEuclideanLin (y n)
    have hA_m : Measurable (A n).toEuclideanLin :=
      (LinearMap.continuous_of_finiteDimensional (A n).toEuclideanLin).measurable
    have hB_m : Measurable (B n).toEuclideanLin :=
      (LinearMap.continuous_of_finiteDimensional (B n).toEuclideanLin).measurable
    have hX : HasLaw X (multivariateGaussian ((linearChainProd A (n + 1)).toEuclideanLin z₀)
        (A n * linearChainCov A B n * (A n).transpose)) μ := by
      refine ⟨hA_m.comp_aemeasurable ih.aemeasurable, ?_⟩
      change μ.map ((A n).toEuclideanLin ∘ _) = _
      rw [← AEMeasurable.map_map_of_aemeasurable hA_m.aemeasurable ih.aemeasurable, ih.map_eq]
      simpa only [add_zero, linearChainProd_succ, toEuclideanLin_mul_ex] using
        TauCeti.Probability.map_affine_multivariateGaussian
          ((linearChainProd A n).toEuclideanLin z₀) (linearChainCov_posSemidef A B n) (A n) 0
    have hY : HasLaw Y (multivariateGaussian 0 (B n * (B n).transpose)) μ := by
      have heval : HasLaw (fun y : ℕ → EuclideanSpace ℝ ι ↦ y n)
          (stdGaussian (EuclideanSpace ℝ ι)) μ :=
        ⟨(measurable_pi_apply n).aemeasurable, Measure.infinitePi_map_eval _ n⟩
      refine ⟨hB_m.comp_aemeasurable heval.aemeasurable, ?_⟩
      change μ.map ((B n).toEuclideanLin ∘ _) = _
      rw [← AEMeasurable.map_map_of_aemeasurable hB_m.aemeasurable heval.aemeasurable,
        heval.map_eq, ← multivariateGaussian_zero_one]
      simpa only [map_zero, add_zero, Matrix.mul_one] using
        TauCeti.Probability.map_affine_multivariateGaussian
          (0 : EuclideanSpace ℝ ι) Matrix.PosSemidef.one (B n) 0
    have hind : IndepFun X Y μ := by
      have hX_eq : X = (fun w : Fin n → EuclideanSpace ℝ ι ↦
          (A n).toEuclideanLin (linearChainFin A B z₀ n w)) ∘ (fun y i ↦ y i) :=
        funext fun y ↦ by simp only [X, Function.comp_apply, linearChainFin_eq]
      rw [hX_eq]
      exact ((TauCeti.Probability.iIndepFun_eval_infinitePi _).indepFun_prefix
        (fun i ↦ measurable_pi_apply i) n).comp
          (hA_m.comp (measurable_linearChainFin A B z₀ n)) hB_m
    have hsum := hind.hasLaw_add_multivariateGaussian hX hY
      (posSemidef_mul_mul_transpose (linearChainCov_posSemidef A B n) (A n))
      (mul_transpose_posSemidef (B n))
    have hfun : autoregressiveChain (fun k ↦ (A k).toEuclideanLin) B z₀
        (fun k (y : ℕ → EuclideanSpace ℝ ι) ↦ y k) (n + 1) = X + Y :=
      funext fun y ↦ autoregressiveChain_succ _ _ _ _ _ _
    simpa only [hfun, add_zero, linearChainCov_succ] using hsum

/-- Exact Gaussian marginal law of an inhomogeneous linear autoregressive chain. -/
theorem hasLaw_autoregressiveChain_inhomogeneous {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (A B : ℕ → Matrix ι ι ℝ) (z₀ : EuclideanSpace ℝ ι)
    {ξ : ℕ → Ω → EuclideanSpace ℝ ι}
    (hξ : ∀ k, HasLaw (ξ k) (stdGaussian (EuclideanSpace ℝ ι)) P) (hξ_indep : iIndepFun ξ P)
    (n : ℕ) :
    HasLaw (autoregressiveChain (fun k ↦ (A k).toEuclideanLin) B z₀ ξ n)
      (multivariateGaussian ((linearChainProd A n).toEuclideanLin z₀)
        (linearChainCov A B n)) P := by
  have hpi := hξ_indep.hasLaw_infinitePi hξ (aemeasurable_pi_iff.mpr fun k ↦ (hξ k).aemeasurable)
  let F : (ℕ → EuclideanSpace ℝ ι) → EuclideanSpace ℝ ι :=
    autoregressiveChain (fun k ↦ (A k).toEuclideanLin) B z₀
      (fun k (y : ℕ → EuclideanSpace ℝ ι) ↦ y k) n
  have hF_m : Measurable F := by
    rw [show F = fun y ↦ linearChainFin A B z₀ n (fun i ↦ y i) from
      funext fun y ↦ (linearChainFin_eq A B z₀ n y).symm]
    exact (measurable_linearChainFin A B z₀ n).comp
      (measurable_pi_iff.mpr fun (i : Fin n) ↦ measurable_pi_apply i.1)
  rw [show autoregressiveChain (fun k ↦ (A k).toEuclideanLin) B z₀ ξ n = F ∘ fun ω k ↦ ξ k ω
    from funext fun ω ↦ linearChain_comp_noise A B z₀ ξ n ω]
  refine ⟨hF_m.comp_aemeasurable hpi.aemeasurable, ?_⟩
  rw [← AEMeasurable.map_map_of_aemeasurable hF_m.aemeasurable hpi.aemeasurable, hpi.map_eq]
  exact (hasLaw_canonical_autoregressiveChain A B z₀ n).map_eq

/-- Exact Gaussian marginal law of a homogeneous linear autoregressive chain
($Z_n \sim \mathcal{N}(A^n z_0, \Sigma_n)$). -/
theorem hasLaw_autoregressiveChain_linear {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (A B : Matrix ι ι ℝ) (z₀ : EuclideanSpace ℝ ι)
    {ξ : ℕ → Ω → EuclideanSpace ℝ ι}
    (hξ : ∀ k, HasLaw (ξ k) (stdGaussian (EuclideanSpace ℝ ι)) P) (hξ_indep : iIndepFun ξ P)
    (n : ℕ) :
    HasLaw (autoregressiveChain (fun _ ↦ A.toEuclideanLin) (fun _ ↦ B) z₀ ξ n)
      (multivariateGaussian ((A ^ n).toEuclideanLin z₀) (homogeneousLinearCov A B n)) P := by
  simpa only [linearChainProd_const, linearChainCov_const] using
    hasLaw_autoregressiveChain_inhomogeneous (fun _ ↦ A) (fun _ ↦ B) z₀ hξ hξ_indep n

/-- Exact total variation distance between two inhomogeneous linear Gaussian chains. -/
theorem dTV_inhomogeneousLinearChain_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (A B : ℕ → Matrix ι ι ℝ) (hB : ∀ k, IsUnit (B k).det)
    (z₀ tildeZ₀ : EuclideanSpace ℝ ι) {n : ℕ} (hn : 0 < n)
    {ξ : ℕ → Ω → EuclideanSpace ℝ ι}
    (hξ : ∀ k, HasLaw (ξ k) (stdGaussian (EuclideanSpace ℝ ι)) P) (hξ_indep : iIndepFun ξ P) :
    dTV (P.map (autoregressiveChain (fun k ↦ (A k).toEuclideanLin) B z₀ ξ n))
        (P.map (autoregressiveChain (fun k ↦ (A k).toEuclideanLin) B tildeZ₀ ξ n)) =
      2 * stdNormalCDF (√⟪(linearChainProd A n).toEuclideanLin (tildeZ₀ - z₀),
        (linearChainCov A B n)⁻¹.toEuclideanLin
          ((linearChainProd A n).toEuclideanLin (tildeZ₀ - z₀))⟫ / 2) - 1 := by
  rw [(hasLaw_autoregressiveChain_inhomogeneous A B z₀ hξ hξ_indep n).map_eq,
    (hasLaw_autoregressiveChain_inhomogeneous A B tildeZ₀ hξ hξ_indep n).map_eq,
    dTV_multivariateGaussian_eq_of_posDef _ _ (linearChainCov_posDef hB hn), ← map_sub]

/-- Exact total variation distance between two homogeneous linear Gaussian chains
(`\eqref{eq: Gaussian TV distance spec}`). -/
theorem dTV_homogeneousLinearChain_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (A B : Matrix ι ι ℝ) (hB : IsUnit B.det)
    (z₀ tildeZ₀ : EuclideanSpace ℝ ι) {n : ℕ} (hn : 0 < n)
    {ξ : ℕ → Ω → EuclideanSpace ℝ ι}
    (hξ : ∀ k, HasLaw (ξ k) (stdGaussian (EuclideanSpace ℝ ι)) P) (hξ_indep : iIndepFun ξ P) :
    dTV (P.map (autoregressiveChain (fun _ ↦ A.toEuclideanLin) (fun _ ↦ B) z₀ ξ n))
        (P.map (autoregressiveChain (fun _ ↦ A.toEuclideanLin) (fun _ ↦ B) tildeZ₀ ξ n)) =
      2 * stdNormalCDF (√⟪(A ^ n).toEuclideanLin (tildeZ₀ - z₀),
        (homogeneousLinearCov A B n)⁻¹.toEuclideanLin
          ((A ^ n).toEuclideanLin (tildeZ₀ - z₀))⟫ / 2) - 1 := by
  simpa only [linearChainProd_const, linearChainCov_const] using
    dTV_inhomogeneousLinearChain_eq (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ hB) z₀ tildeZ₀ hn hξ hξ_indep

private lemma norm_inv_toEuclideanLin_sq (B : Matrix ι ι ℝ)
    (v : EuclideanSpace ℝ ι) :
    ‖B⁻¹.toEuclideanLin v‖ ^ 2 = ⟪v, (B * B.transpose)⁻¹.toEuclideanLin v⟫ := by
  rw [← real_inner_self_eq_norm_sq]
  have hadj : ⟪B⁻¹.toEuclideanLin v, B⁻¹.toEuclideanLin v⟫ =
      ⟪v, (B⁻¹).conjTranspose.toEuclideanLin (B⁻¹.toEuclideanLin v)⟫ := by
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  rw [hadj, ← toEuclideanLin_mul_ex]
  congr 2
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_nonsing_inv,
    Matrix.mul_inv_rev]

end LinearChainLaws

/-! ### 2. Optimality Criteria and Exact Examples (Section 5.3 & Appendix D) -/

section OptimalityExamples

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Equivalence of $A B B^\top A^\top = a^2 B B^\top$ with orthogonality of
$a^{-1} B^{-1} A B$. -/
theorem mul_cov_mul_transpose_eq_iff_orthogonal {A B : Matrix ι ι ℝ} (hB : IsUnit B.det)
    {a : ℝ} (ha : a ≠ 0) :
    A * (B * B.transpose) * A.transpose = a ^ 2 • (B * B.transpose) ↔
      (a⁻¹ • (B⁻¹ * A * B)) * (a⁻¹ • (B⁻¹ * A * B)).transpose = 1 := by
  have hBt : IsUnit B.transpose.det := by simpa using hB
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have hprod : (a⁻¹ • (B⁻¹ * A * B)) * (a⁻¹ • (B⁻¹ * A * B)).transpose =
      (a ^ 2)⁻¹ • (B⁻¹ * (A * (B * B.transpose) * A.transpose) * B.transpose⁻¹) := by
    rw [Matrix.transpose_smul, smul_mul_smul_comm, ← mul_inv, ← sq, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_nonsing_inv]
    congr 1; simp only [Matrix.mul_assoc]
  rw [hprod]
  constructor
  · intro h
    rw [h, Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ ha2, one_smul]
    calc B⁻¹ * (B * B.transpose) * B.transpose⁻¹
        = (B⁻¹ * B) * (B.transpose * B.transpose⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.nonsing_inv_mul _ hB, Matrix.mul_nonsing_inv _ hBt, Matrix.mul_one]
  · intro h
    have h1 := congrArg (fun M ↦ a ^ 2 • (B * M * B.transpose)) h
    rw [Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ ha2,
      one_smul] at h1
    have hlhs : B * (B⁻¹ * (A * (B * B.transpose) * A.transpose) * B.transpose⁻¹) * B.transpose =
        A * (B * B.transpose) * A.transpose := by
      calc B * (B⁻¹ * (A * (B * B.transpose) * A.transpose) * B.transpose⁻¹) * B.transpose
          = (B * B⁻¹) * (A * (B * B.transpose) * A.transpose) *
              (B.transpose⁻¹ * B.transpose) := by simp only [Matrix.mul_assoc]
        _ = A * (B * B.transpose) * A.transpose := by
            rw [Matrix.mul_nonsing_inv _ hB, Matrix.nonsing_inv_mul _ hBt, Matrix.one_mul,
              Matrix.mul_one]
    rwa [hlhs] at h1

private lemma inhomogeneous_cov_eq_iff_transpose_inv {A B₁ B₂ : Matrix ι ι ℝ}
    (hA : IsUnit A.det) (hB₁ : IsUnit B₁.det) (hB₂ : IsUnit B₂.det) :
    ∀ a : ℝ, A * (B₁ * B₁.transpose) * A.transpose = a ^ 2 • (B₂ * B₂.transpose) ↔
      A.transpose * (B₂ * B₂.transpose)⁻¹ * A = a ^ 2 • (B₁ * B₁.transpose)⁻¹ := by
  intro a
  have hAt : IsUnit A.transpose.det := by simpa using hA
  have hS₁ : IsUnit (B₁ * B₁.transpose).det := by
    rw [Matrix.det_mul]; exact hB₁.mul (by simpa using hB₁)
  have hS₂ : IsUnit (B₂ * B₂.transpose).det := by
    rw [Matrix.det_mul]; exact hB₂.mul (by simpa using hB₂)
  constructor
  · intro h
    have h1 : A * (B₁ * B₁.transpose) * A.transpose * (B₂ * B₂.transpose)⁻¹ * A = a ^ 2 • A := by
      rw [h, Matrix.smul_mul, Matrix.mul_nonsing_inv _ hS₂, Matrix.smul_mul, Matrix.one_mul]
    have hstep := congrArg (fun M ↦ (B₁ * B₁.transpose)⁻¹ * A⁻¹ * M) h1
    have hlhs : (B₁ * B₁.transpose)⁻¹ * A⁻¹ *
        (A * (B₁ * B₁.transpose) * A.transpose * (B₂ * B₂.transpose)⁻¹ * A) =
        A.transpose * (B₂ * B₂.transpose)⁻¹ * A := by
      calc (B₁ * B₁.transpose)⁻¹ * A⁻¹ *
            (A * (B₁ * B₁.transpose) * A.transpose * (B₂ * B₂.transpose)⁻¹ * A)
          = ((B₁ * B₁.transpose)⁻¹ * ((A⁻¹ * A) * (B₁ * B₁.transpose))) *
              (A.transpose * (B₂ * B₂.transpose)⁻¹ * A) := by simp only [Matrix.mul_assoc]
        _ = A.transpose * (B₂ * B₂.transpose)⁻¹ * A := by
            rw [Matrix.nonsing_inv_mul _ hA, Matrix.one_mul, Matrix.nonsing_inv_mul _ hS₁,
              Matrix.one_mul]
    have hrhs : (B₁ * B₁.transpose)⁻¹ * A⁻¹ * (a ^ 2 • A) = a ^ 2 • (B₁ * B₁.transpose)⁻¹ := by
      rw [Matrix.mul_smul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hA, Matrix.mul_one]
    rwa [hlhs, hrhs] at hstep
  · intro h
    have h1 : (A.transpose * (B₂ * B₂.transpose)⁻¹ * A) * (B₁ * B₁.transpose) * A.transpose =
        a ^ 2 • A.transpose := by
      rw [h, Matrix.smul_mul, Matrix.nonsing_inv_mul _ hS₁, Matrix.smul_mul, Matrix.one_mul]
    have hstep := congrArg (fun M ↦ (B₂ * B₂.transpose) * A.transpose⁻¹ * M) h1
    have hlhs : (B₂ * B₂.transpose) * A.transpose⁻¹ *
        ((A.transpose * (B₂ * B₂.transpose)⁻¹ * A) * (B₁ * B₁.transpose) * A.transpose) =
        A * (B₁ * B₁.transpose) * A.transpose := by
      calc (B₂ * B₂.transpose) * A.transpose⁻¹ *
            ((A.transpose * (B₂ * B₂.transpose)⁻¹ * A) * (B₁ * B₁.transpose) * A.transpose)
          = ((B₂ * B₂.transpose) * ((A.transpose⁻¹ * A.transpose) * (B₂ * B₂.transpose)⁻¹)) *
              (A * (B₁ * B₁.transpose) * A.transpose) := by simp only [Matrix.mul_assoc]
        _ = A * (B₁ * B₁.transpose) * A.transpose := by
            rw [Matrix.nonsing_inv_mul _ hAt, Matrix.one_mul, Matrix.mul_nonsing_inv _ hS₂,
              Matrix.one_mul]
    have hrhs : (B₂ * B₂.transpose) * A.transpose⁻¹ * (a ^ 2 • A.transpose) =
        a ^ 2 • (B₂ * B₂.transpose) := by
      rw [Matrix.mul_smul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hAt, Matrix.mul_one]
    rwa [hlhs, hrhs] at hstep

/-- Converse optimality equivalence (`\eqref{eq: multi-shot converse optimality assumption}`):
$A B B^\top A^\top = a^2 B B^\top \iff A^\top (B B^\top)^{-1} A = a^2 (B B^\top)^{-1}$. -/
theorem mul_cov_mul_transpose_eq_iff_transpose_inv {A B : Matrix ι ι ℝ}
    (hA : IsUnit A.det) (hB : IsUnit B.det) (a : ℝ) :
    A * (B * B.transpose) * A.transpose = a ^ 2 • (B * B.transpose) ↔
      A.transpose * (B * B.transpose)⁻¹ * A = a ^ 2 • (B * B.transpose)⁻¹ :=
  inhomogeneous_cov_eq_iff_transpose_inv hA hB hB a

/-- Sufficient optimality condition for inhomogeneous linear Gaussian chains: if
$A_{k+1} B_k B_k^\top A_{k+1}^\top = a_k^2 B_{k+1} B_{k+1}^\top$ for $k < n - 1$, then the
iterated one-shot coupling achieves the exact TV distance at step $n$. -/
theorem remark58_inhomogeneous_optimality {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (A B : ℕ → Matrix ι ι ℝ)
    (hA : ∀ k, IsUnit (A k).det) (hB : ∀ k, IsUnit (B k).det)
    (a : ℕ → ℝ) (ha : ∀ k, a k ≠ 0) {n : ℕ} (hn : 0 < n)
    (hopt : ∀ k < n - 1, A (k + 1) * (B k * (B k).transpose) * (A (k + 1)).transpose =
      (a k) ^ 2 • (B (k + 1) * (B (k + 1)).transpose))
    {z₀ tildeZ₀ : EuclideanSpace ℝ ι} (hz : z₀ ≠ tildeZ₀)
    {ξ : ℕ → Ω → EuclideanSpace ℝ ι} {U : ℕ → Ω → ℝ}
    (hξ : ∀ k, HasLaw (ξ k) (stdGaussian (EuclideanSpace ℝ ι)) P) (hξ_indep : iIndepFun ξ P)
    (hU : ∀ k, HasLaw (U k) (uniformMeasure 0 1) P) (hU_indep : iIndepFun U P)
    (hξU : IndepFun (fun ω k ↦ ξ k ω) (fun ω k ↦ U k ω) P) :
    P.real {ω | (iteratedOneShotPair (fun k ↦ (A k).toEuclideanLin) B z₀ tildeZ₀ ξ U n ω).1 ≠
        (iteratedOneShotPair (fun k ↦ (A k).toEuclideanLin) B z₀ tildeZ₀ ξ U n ω).2} =
      dTV (P.map (autoregressiveChain (fun k ↦ (A k).toEuclideanLin) B z₀ ξ n))
        (P.map (autoregressiveChain (fun k ↦ (A k).toEuclideanLin) B tildeZ₀ ξ n)) := by
  let Δz : EuclideanSpace ℝ ι := tildeZ₀ - z₀
  have hΔ : Δz ≠ 0 := sub_ne_zero.mpr hz.symm
  let r : ℕ → ℝ := Nat.rec 0 fun m rm ↦ match m with
    | 0 => 1
    | m' + 1 => (a m') ^ 2 * rm + 1
  have hr_pos : ∀ m, 0 < m → 0 < r m := fun m hm ↦ by
    induction m with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => exact zero_lt_one
      | succ m' =>
        have hprev := ih (Nat.succ_pos m')
        change 0 < (a m') ^ 2 * r (m' + 1) + 1; positivity
  have hcov_r : ∀ m, 0 < m → m ≤ n →
      linearChainCov A B m = r m • (B (m - 1) * (B (m - 1)).transpose) := fun m hm hmn ↦ by
    induction m with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => simp [r, linearChainCov_succ]
      | succ m' =>
        have hprev := ih (Nat.succ_pos m') (Nat.le_of_succ_le hmn)
        rw [Nat.add_sub_cancel] at hprev
        rw [linearChainCov_succ, hprev, Matrix.mul_smul, Matrix.smul_mul, hopt m' (by omega),
          smul_smul, Nat.add_sub_cancel]
        change (r (m' + 1) * (a m') ^ 2) • (B (m' + 1) * (B (m' + 1)).transpose) +
            B (m' + 1) * (B (m' + 1)).transpose =
          ((a m') ^ 2 * r (m' + 1) + 1) • (B (m' + 1) * (B (m' + 1)).transpose)
        rw [add_smul, one_smul, mul_comm]
  have hnorm_step : ∀ k < n - 1,
      ‖((B (k + 1))⁻¹ * linearChainProd A (k + 2)).toEuclideanLin Δz‖ ^ 2 =
        (a k) ^ 2 * ‖((B k)⁻¹ * linearChainProd A (k + 1)).toEuclideanLin Δz‖ ^ 2 := fun k hk ↦ by
    have htr := (inhomogeneous_cov_eq_iff_transpose_inv (hA (k + 1)) (hB k) (hB (k + 1))
      (a k)).mp (hopt k hk)
    rw [toEuclideanLin_mul_ex, norm_inv_toEuclideanLin_sq (B (k + 1)), toEuclideanLin_mul_ex,
      norm_inv_toEuclideanLin_sq (B k), linearChainProd_succ, toEuclideanLin_mul_ex,
      inner_toEuclideanLin_quad, htr, toEuclideanLin_smul_ex, real_inner_smul_right]
  have hnorm_pos : ∀ k, 0 < ‖((B k)⁻¹ * linearChainProd A (k + 1)).toEuclideanLin Δz‖ := fun k ↦ by
    refine norm_pos_iff.mpr fun h0 ↦ hΔ ?_
    have hunit : IsUnit ((B k)⁻¹ * linearChainProd A (k + 1)).det := by
      rw [Matrix.det_mul, Matrix.det_nonsing_inv]
      exact (hB k).ringInverse.mul (isUnit_det_linearChainProd hA (k + 1))
    have h1 := congrArg (((B k)⁻¹ * linearChainProd A (k + 1))⁻¹).toEuclideanLin h0
    rw [← toEuclideanLin_mul_ex, Matrix.nonsing_inv_mul _ hunit, map_zero] at h1
    simpa [Matrix.toLpLin_apply] using h1
  have htheta_r : ∀ m, 0 < m → m ≤ n →
      iteratedOneShotTheta A B Δz m =
        r m / ‖((B (m - 1))⁻¹ * linearChainProd A m).toEuclideanLin Δz‖ ^ 2 := fun m hm hmn ↦ by
    induction m with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => simp [iteratedOneShotTheta_def, r, div_eq_inv_mul]
      | succ m' =>
        have hprev := ih (Nat.succ_pos m') (Nat.le_of_succ_le hmn)
        rw [Nat.add_sub_cancel] at hprev
        rw [iteratedOneShotTheta_def, Finset.sum_range_succ, ← iteratedOneShotTheta_def, hprev,
          Nat.add_sub_cancel]
        change r (m' + 1) / ‖((B m')⁻¹ * linearChainProd A (m' + 1)).toEuclideanLin Δz‖ ^ 2 +
            (‖((B (m' + 1))⁻¹ * linearChainProd A (m' + 2)).toEuclideanLin Δz‖ ^ 2)⁻¹ =
          ((a m') ^ 2 * r (m' + 1) + 1) /
            ‖((B (m' + 1))⁻¹ * linearChainProd A (m' + 2)).toEuclideanLin Δz‖ ^ 2
        rw [hnorm_step m' (by omega)]
        field_simp [(hnorm_pos m').ne', ha m']
  rw [iteratedOneShotPair_ne_prob_eq A B hA hB hz hn hξ hξ_indep hU hU_indep hξU,
    dTV_inhomogeneousLinearChain_eq A B hB z₀ tildeZ₀ hn hξ hξ_indep]
  congr 3
  have hrn_pos : 0 < r n := hr_pos n hn
  have hSn_inv : (linearChainCov A B n)⁻¹ =
      (r n)⁻¹ • (B (n - 1) * (B (n - 1)).transpose)⁻¹ := by
    have hS : IsUnit (B (n - 1) * (B (n - 1)).transpose).det := by
      rw [Matrix.det_mul]; exact (hB (n - 1)).mul (by simpa using hB (n - 1))
    refine Matrix.inv_eq_right_inv ?_
    rw [hcov_r n hn le_rfl, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_inv_cancel₀ hrn_pos.ne', one_smul, Matrix.mul_nonsing_inv _ hS]
  have hquad : ⟪(linearChainProd A n).toEuclideanLin Δz,
      (linearChainCov A B n)⁻¹.toEuclideanLin ((linearChainProd A n).toEuclideanLin Δz)⟫ =
      (iteratedOneShotTheta A B Δz n)⁻¹ := by
    rw [hSn_inv, toEuclideanLin_smul_ex, real_inner_smul_right,
      ← norm_inv_toEuclideanLin_sq (B (n - 1)), ← toEuclideanLin_mul_ex,
      htheta_r n hn le_rfl, inv_div, div_eq_inv_mul]
  rw [hquad, Real.sqrt_inv]
  change 1 / (2 * √(iteratedOneShotTheta A B Δz n)) = (√(iteratedOneShotTheta A B Δz n))⁻¹ / 2
  ring

private lemma sum_Icc_inv_sq_eq (a : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, ((a ^ 2) ^ (k + 1))⁻¹ = ∑ k ∈ Finset.Icc 1 n, (a ^ 2)⁻¹ ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), inv_pow, add_comm]

/-- Homogeneous optimality criterion (`\eqref{eq: coupling probability optimal multi-shot setting}`,
Appendix D): when $A B B^\top A^\top = a^2 B B^\top$ ($a \neq 0$), the iterated one-shot coupling
attains the exact Gaussian total variation distance. -/
theorem example56_homogeneous_optimality {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (A B : Matrix ι ι ℝ) (hA : IsUnit A.det) (hB : IsUnit B.det)
    {a : ℝ} (ha : a ≠ 0) (hopt : A * (B * B.transpose) * A.transpose = a ^ 2 • (B * B.transpose))
    {z₀ tildeZ₀ : EuclideanSpace ℝ ι} (hz : z₀ ≠ tildeZ₀) {n : ℕ} (hn : 0 < n)
    {ξ : ℕ → Ω → EuclideanSpace ℝ ι} {U : ℕ → Ω → ℝ}
    (hξ : ∀ k, HasLaw (ξ k) (stdGaussian (EuclideanSpace ℝ ι)) P) (hξ_indep : iIndepFun ξ P)
    (hU : ∀ k, HasLaw (U k) (uniformMeasure 0 1) P) (hU_indep : iIndepFun U P)
    (hξU : IndepFun (fun ω k ↦ ξ k ω) (fun ω k ↦ U k ω) P) :
    dTV (P.map (autoregressiveChain (fun _ ↦ A.toEuclideanLin) (fun _ ↦ B) z₀ ξ n))
        (P.map (autoregressiveChain (fun _ ↦ A.toEuclideanLin) (fun _ ↦ B) tildeZ₀ ξ n)) =
      2 * stdNormalCDF (‖B⁻¹.toEuclideanLin (tildeZ₀ - z₀)‖ /
        (2 * √(∑ k ∈ Finset.Icc 1 n, (a ^ 2)⁻¹ ^ k))) - 1 ∧
    P.real {ω | (iteratedOneShotPair (fun _ ↦ A.toEuclideanLin) (fun _ ↦ B) z₀ tildeZ₀ ξ U n ω).1 ≠
        (iteratedOneShotPair (fun _ ↦ A.toEuclideanLin) (fun _ ↦ B) z₀ tildeZ₀ ξ U n ω).2} =
      dTV (P.map (autoregressiveChain (fun _ ↦ A.toEuclideanLin) (fun _ ↦ B) z₀ ξ n))
        (P.map (autoregressiveChain (fun _ ↦ A.toEuclideanLin) (fun _ ↦ B) tildeZ₀ ξ n)) := by
  have heq_opt := remark58_inhomogeneous_optimality (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ hA)
    (fun _ ↦ hB) (fun _ ↦ a) (fun _ ↦ ha) hn (fun _ _ ↦ hopt) hz hξ hξ_indep hU hU_indep hξU
  refine ⟨?_, heq_opt⟩
  rw [← heq_opt, iteratedOneShotPair_ne_prob_eq_const A B hA hB hz hn hξ hξ_indep hU hU_indep hξU]
  have htr := (mul_cov_mul_transpose_eq_iff_transpose_inv hA hB a).mp hopt
  have hnorm_pow : ∀ k : ℕ, ‖(B⁻¹ * A ^ k).toEuclideanLin (tildeZ₀ - z₀)‖ ^ 2 =
      (a ^ 2) ^ k * ‖B⁻¹.toEuclideanLin (tildeZ₀ - z₀)‖ ^ 2 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' A k, toEuclideanLin_mul_ex, norm_inv_toEuclideanLin_sq B,
        toEuclideanLin_mul_ex, inner_toEuclideanLin_quad, htr, toEuclideanLin_smul_ex,
        real_inner_smul_right, ← norm_inv_toEuclideanLin_sq B, ← toEuclideanLin_mul_ex, ih,
        pow_succ']
      ring
  have hBinv_pos : 0 < ‖B⁻¹.toEuclideanLin (tildeZ₀ - z₀)‖ := by
    refine norm_pos_iff.mpr fun h0 ↦ (sub_ne_zero.mpr hz.symm) ?_
    have h1 := congrArg B.toEuclideanLin h0
    rw [← toEuclideanLin_mul_ex, Matrix.mul_nonsing_inv _ hB, map_zero] at h1
    simpa [Matrix.toLpLin_apply] using h1
  have hsum_pos : 0 < ∑ k ∈ Finset.Icc 1 n, (a ^ 2)⁻¹ ^ k :=
    Finset.sum_pos (fun k _ ↦ pow_pos (inv_pos.mpr (sq_pos_of_ne_zero ha)) k)
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
  have htheta_eq : ∑ k ∈ Finset.range n,
      (‖(B⁻¹ * A ^ (k + 1)).toEuclideanLin (tildeZ₀ - z₀)‖ ^ 2)⁻¹ =
      (‖B⁻¹.toEuclideanLin (tildeZ₀ - z₀)‖ ^ 2)⁻¹ * ∑ k ∈ Finset.Icc 1 n, (a ^ 2)⁻¹ ^ k := by
    simp_rw [hnorm_pow, mul_inv, ← Finset.sum_mul, sum_Icc_inv_sq_eq a n, mul_comm]
  congr 2
  rw [htheta_eq, Real.sqrt_mul (inv_nonneg.mpr (sq_nonneg _)), Real.sqrt_inv,
    Real.sqrt_sq hBinv_pos.le]
  field_simp [hBinv_pos.ne', (Real.sqrt_pos.mpr hsum_pos).ne']

/-- Inhomogeneous scaling chains $A_k = \bar\omega_k I_d$, $B_k = \sigma_k I_d$ attain the exact
total variation distance under the iterated one-shot coupling. -/
theorem example59_inhomogeneous_scaling {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (ω_bar σ : ℕ → ℝ)
    (hω : ∀ k, ω_bar k ≠ 0) (hσ : ∀ k, σ k ≠ 0)
    {z₀ tildeZ₀ : EuclideanSpace ℝ ι} (hz : z₀ ≠ tildeZ₀) {n : ℕ} (hn : 0 < n)
    {ξ : ℕ → Ω → EuclideanSpace ℝ ι} {U : ℕ → Ω → ℝ}
    (hξ : ∀ k, HasLaw (ξ k) (stdGaussian (EuclideanSpace ℝ ι)) P) (hξ_indep : iIndepFun ξ P)
    (hU : ∀ k, HasLaw (U k) (uniformMeasure 0 1) P) (hU_indep : iIndepFun U P)
    (hξU : IndepFun (fun ω k ↦ ξ k ω) (fun ω k ↦ U k ω) P) :
    let A : ℕ → Matrix ι ι ℝ := fun k ↦ ω_bar k • 1
    let B : ℕ → Matrix ι ι ℝ := fun k ↦ σ k • 1
    dTV (P.map (autoregressiveChain (fun k ↦ (A k).toEuclideanLin) B z₀ ξ n))
        (P.map (autoregressiveChain (fun k ↦ (A k).toEuclideanLin) B tildeZ₀ ξ n)) =
      2 * stdNormalCDF (‖tildeZ₀ - z₀‖ / (2 * √(∑ k ∈ Finset.range n,
        (σ k) ^ 2 / ∏ j ∈ Finset.range (k + 1), (ω_bar j) ^ 2))) - 1 ∧
    P.real {ω | (iteratedOneShotPair (fun k ↦ (A k).toEuclideanLin) B z₀ tildeZ₀ ξ U n ω).1 ≠
        (iteratedOneShotPair (fun k ↦ (A k).toEuclideanLin) B z₀ tildeZ₀ ξ U n ω).2} =
      dTV (P.map (autoregressiveChain (fun k ↦ (A k).toEuclideanLin) B z₀ ξ n))
        (P.map (autoregressiveChain (fun k ↦ (A k).toEuclideanLin) B tildeZ₀ ξ n)) := by
  intro A B
  have hA : ∀ k, IsUnit (A k).det := fun k ↦ by
    simp only [A, Matrix.det_smul, Matrix.det_one, mul_one]; exact (pow_ne_zero _ (hω k)).isUnit
  have hB : ∀ k, IsUnit (B k).det := fun k ↦ by
    simp only [B, Matrix.det_smul, Matrix.det_one, mul_one]; exact (pow_ne_zero _ (hσ k)).isUnit
  let a : ℕ → ℝ := fun k ↦ ω_bar (k + 1) * σ k / σ (k + 1)
  have ha : ∀ k, a k ≠ 0 := fun k ↦ div_ne_zero (mul_ne_zero (hω _) (hσ _)) (hσ _)
  have hopt : ∀ k < n - 1, A (k + 1) * (B k * (B k).transpose) * (A (k + 1)).transpose =
      (a k) ^ 2 • (B (k + 1) * (B (k + 1)).transpose) := fun k _ ↦ by
    simp only [A, B, a, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, smul_smul]
    congr 1; field_simp [hσ (k + 1)]
  have heq := remark58_inhomogeneous_optimality A B hA hB a ha hn hopt hz
    hξ hξ_indep hU hU_indep hξU
  refine ⟨?_, heq⟩
  rw [← heq, iteratedOneShotPair_ne_prob_eq A B hA hB hz hn hξ hξ_indep hU hU_indep hξU]
  have hprod : ∀ k, linearChainProd A k = (∏ j ∈ Finset.range k, ω_bar j) • (1 : Matrix ι ι ℝ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [linearChainProd_succ, ih, Finset.prod_range_succ]
      simp only [A, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_comm]
  have hBinv : ∀ k, (B k)⁻¹ = (σ k)⁻¹ • (1 : Matrix ι ι ℝ) := fun k ↦
    Matrix.inv_eq_right_inv (by
      simp only [B, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        inv_mul_cancel₀ (hσ k), one_smul])
  have hΔ_pos : 0 < ‖tildeZ₀ - z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz.symm)
  have hterm : ∀ k : ℕ,
      (‖((B k)⁻¹ * linearChainProd A (k + 1)).toEuclideanLin (tildeZ₀ - z₀)‖ ^ 2)⁻¹ =
        (‖tildeZ₀ - z₀‖ ^ 2)⁻¹ *
          ((σ k) ^ 2 / ∏ j ∈ Finset.range (k + 1), (ω_bar j) ^ 2) := fun k ↦ by
    rw [hBinv k, hprod (k + 1), Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      toEuclideanLin_smul_ex, show (1 : Matrix ι ι ℝ).toEuclideanLin (tildeZ₀ - z₀) =
        tildeZ₀ - z₀ by ext i; simp, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow,
      inv_pow, ← Finset.prod_pow, mul_inv, mul_inv, inv_inv, div_eq_mul_inv]
    ring
  have hsum_pos : 0 < ∑ k ∈ Finset.range n,
      (σ k) ^ 2 / ∏ j ∈ Finset.range (k + 1), (ω_bar j) ^ 2 :=
    Finset.sum_pos (fun k _ ↦ div_pos (sq_pos_of_ne_zero (hσ k))
      (Finset.prod_pos fun j _ ↦ sq_pos_of_ne_zero (hω j)))
      (Finset.nonempty_range_iff.mpr hn.ne')
  congr 2
  rw [iteratedOneShotTheta_def]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Real.sqrt_mul (inv_nonneg.mpr (sq_nonneg _)), Real.sqrt_inv, Real.sqrt_sq hΔ_pos.le]
  field_simp [hΔ_pos.ne', (Real.sqrt_pos.mpr hsum_pos).ne']

private lemma sum_Icc_exp_eq {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (Real.exp r) ^ k =
      (Real.exp (r * (n : ℝ)) - 1) / (1 - Real.exp (-r)) := by
  have hden : 1 - Real.exp (-r) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr))).ne'
  rw [eq_div_iff hden]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), add_mul, ih]
    have h1 : (Real.exp r) ^ (n + 1) = Real.exp (r * ((n + 1 : ℕ) : ℝ)) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h2 : Real.exp (r * ((n + 1 : ℕ) : ℝ)) * Real.exp (-r) = Real.exp (r * (n : ℝ)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [h1, mul_sub, mul_one, h2]; ring

/-- Independent Ornstein--Uhlenbeck processes with common mean reversion rate $\gamma > 0$:
the iterated one-shot coupling is optimal and yields the exact TV distance
$2\Phi(\|\tilde x - x\| / (2\sqrt{e^{2\gamma h n} - 1})) - 1$. -/
theorem example510_ou_exact {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h)
    {x xTilde : EuclideanSpace ℝ ι} (hx : x ≠ xTilde) {n : ℕ} (hn : 0 < n)
    {ξ : ℕ → Ω → EuclideanSpace ℝ ι} {U : ℕ → Ω → ℝ}
    (hξ : ∀ k, HasLaw (ξ k) (stdGaussian (EuclideanSpace ℝ ι)) P) (hξ_indep : iIndepFun ξ P)
    (hU : ∀ k, HasLaw (U k) (uniformMeasure 0 1) P) (hU_indep : iIndepFun U P)
    (hξU : IndepFun (fun ω k ↦ ξ k ω) (fun ω k ↦ U k ω) P) :
    let A : Matrix ι ι ℝ := Real.exp (-γ * h) • 1
    let B : Matrix ι ι ℝ := √(1 - Real.exp (-2 * γ * h)) • 1
    dTV (P.map (autoregressiveChain (fun _ ↦ A.toEuclideanLin) (fun _ ↦ B) x ξ n))
        (P.map (autoregressiveChain (fun _ ↦ A.toEuclideanLin) (fun _ ↦ B) xTilde ξ n)) =
      2 * stdNormalCDF (‖xTilde - x‖ / (2 * √(Real.exp (2 * γ * (h * n)) - 1))) - 1 ∧
    P.real {ω | (iteratedOneShotPair (fun _ ↦ A.toEuclideanLin) (fun _ ↦ B) x xTilde ξ U n ω).1 ≠
        (iteratedOneShotPair (fun _ ↦ A.toEuclideanLin) (fun _ ↦ B) x xTilde ξ U n ω).2} =
      dTV (P.map (autoregressiveChain (fun _ ↦ A.toEuclideanLin) (fun _ ↦ B) x ξ n))
        (P.map (autoregressiveChain (fun _ ↦ A.toEuclideanLin) (fun _ ↦ B) xTilde ξ n)) := by
  intro A B
  have h2gh : 0 < 2 * γ * h := by positivity
  have h1m_pos : 0 < 1 - Real.exp (-2 * γ * h) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hsqrt_pos : 0 < √(1 - Real.exp (-2 * γ * h)) := Real.sqrt_pos.mpr h1m_pos
  have hA : IsUnit A.det := by
    simp only [A, Matrix.det_smul, Matrix.det_one, mul_one]
    exact (pow_ne_zero _ (Real.exp_pos _).ne').isUnit
  have hB : IsUnit B.det := by
    simp only [B, Matrix.det_smul, Matrix.det_one, mul_one]
    exact (pow_ne_zero _ hsqrt_pos.ne').isUnit
  have hopt : A * (B * B.transpose) * A.transpose =
      (Real.exp (-γ * h)) ^ 2 • (B * B.transpose) := by
    simp only [A, B, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, smul_smul]; congr 1; ring
  obtain ⟨hdtv, heq⟩ := example56_homogeneous_optimality A B hA hB (Real.exp_pos _).ne' hopt hx hn
    hξ hξ_indep hU hU_indep hξU
  refine ⟨?_, heq⟩
  rw [hdtv]
  have hBinv : B⁻¹ = (√(1 - Real.exp (-2 * γ * h)))⁻¹ • (1 : Matrix ι ι ℝ) :=
    Matrix.inv_eq_right_inv (by
      simp only [B, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        inv_mul_cancel₀ hsqrt_pos.ne', one_smul])
  have hnorm_Binv : ‖B⁻¹.toEuclideanLin (xTilde - x)‖ =
      (√(1 - Real.exp (-2 * γ * h)))⁻¹ * ‖xTilde - x‖ := by
    rw [hBinv, toEuclideanLin_smul_ex, show (1 : Matrix ι ι ℝ).toEuclideanLin (xTilde - x) =
        xTilde - x by ext i; simp, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le)]
  have hinv_sq : ((Real.exp (-γ * h)) ^ 2)⁻¹ = Real.exp (2 * γ * h) := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring
  have hgeom : ∑ k ∈ Finset.Icc 1 n, ((Real.exp (-γ * h)) ^ 2)⁻¹ ^ k =
      (Real.exp (2 * γ * (h * n)) - 1) / (1 - Real.exp (-2 * γ * h)) := by
    simp_rw [hinv_sq]
    rw [show 2 * γ * (h * n) = 2 * γ * h * (n : ℝ) by ring, show -2 * γ * h = -(2 * γ * h) by ring]
    exact sum_Icc_exp_eq h2gh n
  have hnum_pos : 0 < Real.exp (2 * γ * (h * n)) - 1 := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    exact sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  congr 3
  rw [hnorm_Binv, hgeom, Real.sqrt_div hnum_pos.le]
  have hsqrt_ne : √(1 - Real.exp (-2 * γ * h)) ≠ 0 := hsqrt_pos.ne'
  have hnum_ne : √(Real.exp (2 * γ * (h * n)) - 1) ≠ 0 := (Real.sqrt_pos.mpr hnum_pos).ne'
  field_simp [hsqrt_ne, hnum_ne]
  rw [show -(2 * γ * h) = -2 * γ * h by ring]
  exact mul_div_mul_left _ _ hsqrt_ne

end OptimalityExamples

/-! ### 3. Contracting Drift with Isotropic Noise: Erratum Counterexample and Repair -/

section ContractingDrift

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma norm_transpose_pow_le {A : Matrix ι ι ℝ} {α : ℝ} (hα : 0 ≤ α)
    (hA : ‖A‖ ≤ α) (k : ℕ) (v : EuclideanSpace ℝ ι) :
    ‖(A.transpose ^ k).toEuclideanLin v‖ ≤ α ^ k * ‖v‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', toEuclideanLin_mul_ex]
    have hAt : ‖A.transpose‖ ≤ α := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.l2_opNorm_conjTranspose A).le.trans hA
    have hmv : ‖A.transpose.toEuclideanLin ((A.transpose ^ k).toEuclideanLin v)‖ ≤
        ‖A.transpose‖ * ‖(A.transpose ^ k).toEuclideanLin v‖ := by
      simpa [Matrix.toLpLin_apply, EuclideanSpace.equiv] using
        Matrix.l2_opNorm_mulVec A.transpose ((A.transpose ^ k).toEuclideanLin v)
    calc ‖A.transpose.toEuclideanLin ((A.transpose ^ k).toEuclideanLin v)‖
        ≤ ‖A.transpose‖ * ‖(A.transpose ^ k).toEuclideanLin v‖ := hmv
      _ ≤ α * (α ^ k * ‖v‖) := mul_le_mul hAt ih (norm_nonneg _) hα
      _ = α ^ (k + 1) * ‖v‖ := by rw [pow_succ']; ring

/-- Explicit counterexample refuting the contracting-drift upper bound with denominator
$\sqrt{\alpha^{-2} - 1}$ printed in Section 5.3: for $d = 1, n = 1, A = \frac{1}{2}, B = 1,
\sigma = 1, \alpha = \frac{1}{2}, z_0 = 0, \tilde z_0 = 1$, all hypotheses hold while the
printed upper bound is strictly smaller than $\mathbb{P}(Z_1 \neq \tilde Z_1)$. -/
theorem counterexample_example511_paper_bound :
    let A : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let σ : ℝ := 1
    let α : ℝ := 1 / 2
    let z₀ : EuclideanSpace ℝ (Fin 1) := 0
    let tildeZ₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    B * B.transpose = σ ^ 2 • 1 ∧ 0 < σ ∧ IsUnit A.det ∧ IsUnit B.det ∧
      ‖A‖ ≤ α ∧ 0 < α ∧ α < 1 ∧ z₀ ≠ tildeZ₀ ∧
      2 * stdNormalCDF (√(1 - α ^ (2 * 1)) *
          ‖((CFC.sqrt (homogeneousLinearCov A B 1))⁻¹ * A ^ 1).toEuclideanLin (tildeZ₀ - z₀)‖ /
          (2 * √((α ^ 2)⁻¹ - 1))) - 1 <
        (canonicalOneShotMeasure (Fin 1)).real
          {ω | (iteratedOneShotPair (fun _ ↦ A.toEuclideanLin) (fun _ ↦ B) z₀ tildeZ₀
              (canonicalOneShotNoise (Fin 1)) (canonicalOneShotUniform (Fin 1)) 1 ω).1 ≠
            (iteratedOneShotPair (fun _ ↦ A.toEuclideanLin) (fun _ ↦ B) z₀ tildeZ₀
              (canonicalOneShotNoise (Fin 1)) (canonicalOneShotUniform (Fin 1)) 1 ω).2} := by
  intro A B σ α z₀ tildeZ₀
  have hA : IsUnit A.det := by
    simp only [A, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, pow_one]; norm_num
  have hB : IsUnit B.det := by simp [B]
  have hnormA : ‖A‖ ≤ α := by
    calc ‖A‖ = ‖(1 / 2 : ℝ)‖ * ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ := norm_smul _ _
      _ ≤ (1 / 2 : ℝ) * 1 := by
          rw [Real.norm_of_nonneg (by norm_num)]
          exact mul_le_mul_of_nonneg_left Matrix.l2_opNorm_one_le (by norm_num)
      _ = α := by norm_num [α]
  have hz : z₀ ≠ tildeZ₀ := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    simp [z₀, tildeZ₀] at h0
  refine ⟨by simp [B, σ], by norm_num [σ], hA, hB, hnormA, by norm_num [α], by norm_num [α],
    hz, ?_⟩
  rw [iteratedOneShotPair_ne_prob_eq_const A B hA hB hz zero_lt_one
    (hasLaw_canonicalOneShotNoise (Fin 1)) (iIndepFun_canonicalOneShotNoise (Fin 1))
    (hasLaw_canonicalOneShotUniform (Fin 1)) (iIndepFun_canonicalOneShotUniform (Fin 1))
    (indepFun_canonicalOneShotNoise_uniform (Fin 1))]
  have hnorm_tz : ‖tildeZ₀ - z₀‖ = 1 := by
    rw [sub_zero, EuclideanSpace.norm_eq]; simp [tildeZ₀]
  have hnorm_A : ‖A.toEuclideanLin (tildeZ₀ - z₀)‖ = 1 / 2 := by
    rw [show A.toEuclideanLin (tildeZ₀ - z₀) = (1 / 2 : ℝ) • (tildeZ₀ - z₀) by ext i; simp [A],
      norm_smul, Real.norm_of_nonneg (by norm_num), hnorm_tz, mul_one]
  have hcov1 : homogeneousLinearCov A B 1 = 1 := by simp [homogeneousLinearCov_def, B]
  have hnorm_Az : ‖((CFC.sqrt (homogeneousLinearCov A B 1))⁻¹ * A ^ 1).toEuclideanLin
      (tildeZ₀ - z₀)‖ = 1 / 2 := by
    rw [hcov1, CFC.sqrt_one, inv_one, Matrix.one_mul, pow_one, hnorm_A]
  have hrhs_arg : 1 / (2 * √(∑ k ∈ Finset.range 1,
      (‖(B⁻¹ * A ^ (k + 1)).toEuclideanLin (tildeZ₀ - z₀)‖ ^ 2)⁻¹)) = 1 / 4 := by
    simp only [Finset.sum_range_one, zero_add, show B⁻¹ * A ^ 1 = A by simp [B], hnorm_A]
    rw [show ((1 / 2 : ℝ) ^ 2)⁻¹ = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]; norm_num
  have hlhs_arg : √(1 - α ^ (2 * 1)) *
      ‖((CFC.sqrt (homogeneousLinearCov A B 1))⁻¹ * A ^ 1).toEuclideanLin (tildeZ₀ - z₀)‖ /
      (2 * √((α ^ 2)⁻¹ - 1)) = 1 / 8 := by
    rw [hnorm_Az, show 1 - α ^ (2 * 1) = (3 : ℝ) / 4 by norm_num [α],
      show (α ^ 2)⁻¹ - 1 = (3 : ℝ) by norm_num [α], Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3),
      show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    have h3 : √(3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [h3]; ring
  rw [hlhs_arg, hrhs_arg]
  linarith [strictMono_stdNormalCDF (show (1 / 8 : ℝ) < 1 / 4 by norm_num)]

/-- Sharp repaired contracting-drift bound: if $B B^\top = \sigma^2 I_d$ ($\sigma > 0$) and
$\|A\| \le \alpha < 1$ ($\alpha > 0$), then
$$\mathbb{P}(Z_n \neq \tilde Z_n) \le
2\Phi\!\left(\frac{\sqrt{1 - \alpha^{2n}}\|\Sigma_n^{-1/2} A^n \Delta z\|}
{2\sqrt{1 - \alpha^2}}\right) - 1.$$ -/
theorem example511_contracting_bound_repaired {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (A B : Matrix ι ι ℝ) {σ α : ℝ}
    (hBB : B * B.transpose = σ ^ 2 • 1) (hσ : 0 < σ)
    (hA : IsUnit A.det) (hB : IsUnit B.det) (hnorm : ‖A‖ ≤ α) (hα0 : 0 < α) (hα1 : α < 1)
    {z₀ tildeZ₀ : EuclideanSpace ℝ ι} (hz : z₀ ≠ tildeZ₀) {n : ℕ} (hn : 0 < n)
    {ξ : ℕ → Ω → EuclideanSpace ℝ ι} {U : ℕ → Ω → ℝ}
    (hξ : ∀ k, HasLaw (ξ k) (stdGaussian (EuclideanSpace ℝ ι)) P) (hξ_indep : iIndepFun ξ P)
    (hU : ∀ k, HasLaw (U k) (uniformMeasure 0 1) P) (hU_indep : iIndepFun U P)
    (hξU : IndepFun (fun ω k ↦ ξ k ω) (fun ω k ↦ U k ω) P) :
    P.real {ω | (iteratedOneShotPair (fun _ ↦ A.toEuclideanLin) (fun _ ↦ B) z₀ tildeZ₀ ξ U n ω).1 ≠
        (iteratedOneShotPair (fun _ ↦ A.toEuclideanLin) (fun _ ↦ B) z₀ tildeZ₀ ξ U n ω).2} ≤
      2 * stdNormalCDF (√(1 - α ^ (2 * n)) *
        ‖((CFC.sqrt (homogeneousLinearCov A B n))⁻¹ * A ^ n).toEuclideanLin (tildeZ₀ - z₀)‖ /
        (2 * √(1 - α ^ 2))) - 1 := by
  rw [iteratedOneShotPair_ne_prob_eq_const A B hA hB hz hn hξ hξ_indep hU hU_indep hξU]
  have hα2_lt : α ^ 2 < 1 := by nlinarith
  have h1m_α2 : 0 < 1 - α ^ 2 := sub_pos.mpr hα2_lt
  have h1m_α2n : 0 ≤ 1 - α ^ (2 * n) := sub_nonneg.mpr (pow_le_one₀ hα0.le hα1.le)
  set Sn := homogeneousLinearCov A B n
  have hSn_pd : Sn.PosDef := homogeneousLinearCov_posDef hB hn
  set R := CFC.sqrt Sn
  obtain ⟨hR_unit, hRRt⟩ := sqrt_posDef_unit_and_sq hSn_pd
  have hR_tr : R.transpose = R := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Sn)).isHermitian.eq
  have hgeom : ∑ k ∈ Finset.range n, (α ^ 2) ^ k = (1 - α ^ (2 * n)) / (1 - α ^ 2) := by
    rw [geom_sum_eq hα2_lt.ne, ← pow_mul, ← neg_div_neg_eq]; ring
  set M : ℝ := σ ^ 2 * ((1 - α ^ (2 * n)) / (1 - α ^ 2))
  have hM_nn : 0 ≤ M := by positivity
  have hquad_le : ∀ x : EuclideanSpace ℝ ι, ⟪x, Sn.toEuclideanLin x⟫ ≤ M * ‖x‖ ^ 2 := fun x ↦ by
    have hSn_eq : Sn = σ ^ 2 • ∑ k ∈ Finset.range n, A ^ k * A.transpose ^ k := by
      rw [show Sn = homogeneousLinearCov A B n from rfl, homogeneousLinearCov_def, hBB]
      simp_rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, ← Finset.smul_sum]
    have hlin_sum : Sn.toEuclideanLin x =
        σ ^ 2 • ∑ k ∈ Finset.range n, (A ^ k * A.transpose ^ k).toEuclideanLin x := by
      rw [hSn_eq]; ext i; simp
    rw [hlin_sum, real_inner_smul_right, inner_sum]
    have hterm : ∀ k ∈ Finset.range n,
        ⟪x, (A ^ k * A.transpose ^ k).toEuclideanLin x⟫ ≤ (α ^ 2) ^ k * ‖x‖ ^ 2 := fun k _ ↦ by
      rw [toEuclideanLin_mul_ex]
      have hadj : ⟪x, (A ^ k).toEuclideanLin ((A.transpose ^ k).toEuclideanLin x)⟫ =
          ⟪(A ^ k).conjTranspose.toEuclideanLin x, (A.transpose ^ k).toEuclideanLin x⟫ := by
        rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
      rw [hadj, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_pow,
        real_inner_self_eq_norm_sq]
      have h1 : 0 ≤ ‖(A.transpose ^ k).toEuclideanLin x‖ := norm_nonneg _
      have h2 : 0 ≤ α ^ k * ‖x‖ := mul_nonneg (pow_nonneg hα0.le k) (norm_nonneg x)
      calc ‖(A.transpose ^ k).toEuclideanLin x‖ ^ 2
          ≤ (α ^ k * ‖x‖) ^ 2 :=
            sq_le_sq' (by linarith) (norm_transpose_pow_le hα0.le hnorm k x)
        _ = (α ^ 2) ^ k * ‖x‖ ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
    calc σ ^ 2 * ∑ k ∈ Finset.range n, ⟪x, (A ^ k * A.transpose ^ k).toEuclideanLin x⟫
        ≤ σ ^ 2 * ∑ k ∈ Finset.range n, (α ^ 2) ^ k * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (sq_nonneg σ)
      _ = M * ‖x‖ ^ 2 := by rw [← Finset.sum_mul, hgeom]; simp only [M]; ring
  set Δz := tildeZ₀ - z₀
  set w := (R⁻¹ * A ^ n).toEuclideanLin Δz
  have hRw : R.toEuclideanLin w = (A ^ n).toEuclideanLin Δz := by
    rw [show w = (R⁻¹ * A ^ n).toEuclideanLin Δz from rfl, ← toEuclideanLin_mul_ex,
      ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hR_unit, Matrix.one_mul]
  have hAn_le : ‖(A ^ n).toEuclideanLin Δz‖ ≤ √M * ‖w‖ := by
    have hsq : ‖(A ^ n).toEuclideanLin Δz‖ ^ 2 ≤ M * ‖w‖ ^ 2 := by
      rw [← hRw, ← real_inner_self_eq_norm_sq,
        show ⟪R.toEuclideanLin w, R.toEuclideanLin w⟫ =
          ⟪R.toEuclideanLin w, (1 : Matrix ι ι ℝ).toEuclideanLin (R.toEuclideanLin w)⟫ by
            congr 1; ext i; simp,
        inner_toEuclideanLin_quad, Matrix.mul_one, hR_tr,
        show R * R = Sn from (by rw [hR_tr] : R * R = R * Rᵀ).trans hRRt]
      exact hquad_le w
    calc ‖(A ^ n).toEuclideanLin Δz‖
        = √(‖(A ^ n).toEuclideanLin Δz‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ √(M * ‖w‖ ^ 2) := Real.sqrt_le_sqrt hsq
      _ = √M * ‖w‖ := by rw [Real.sqrt_mul hM_nn, Real.sqrt_sq (norm_nonneg w)]
  have hBinv_sq : ∀ v : EuclideanSpace ℝ ι, ‖B⁻¹.toEuclideanLin v‖ ^ 2 = (σ ^ 2)⁻¹ * ‖v‖ ^ 2 := by
    intro v
    have hBBinv : (B * B.transpose)⁻¹ = (σ ^ 2)⁻¹ • (1 : Matrix ι ι ℝ) :=
      Matrix.inv_eq_right_inv (by
        rw [hBB, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
          mul_inv_cancel₀ (pow_ne_zero 2 hσ.ne'), one_smul])
    rw [norm_inv_toEuclideanLin_sq B v, hBBinv, toEuclideanLin_smul_ex,
      show (1 : Matrix ι ι ℝ).toEuclideanLin v = v by ext i; simp,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hAn_pos : 0 < ‖(A ^ n).toEuclideanLin Δz‖ := by
    refine norm_pos_iff.mpr fun h0 ↦ (sub_ne_zero.mpr hz.symm) ?_
    have hAn_u : IsUnit (A ^ n).det := by rw [Matrix.det_pow]; exact hA.pow n
    have h1 := congrArg (A ^ n)⁻¹.toEuclideanLin h0
    rw [← toEuclideanLin_mul_ex, Matrix.nonsing_inv_mul _ hAn_u, map_zero] at h1
    simpa [Matrix.toLpLin_apply] using h1
  have htheta_ge : σ ^ 2 / ‖(A ^ n).toEuclideanLin Δz‖ ^ 2 ≤
      ∑ k ∈ Finset.range n, (‖(B⁻¹ * A ^ (k + 1)).toEuclideanLin Δz‖ ^ 2)⁻¹ := by
    have hle := Finset.single_le_sum
      (f := fun k ↦ (‖(B⁻¹ * A ^ (k + 1)).toEuclideanLin Δz‖ ^ 2)⁻¹)
      (fun k _ ↦ inv_nonneg.mpr (sq_nonneg _)) (Finset.mem_range.mpr (Nat.sub_lt hn zero_lt_one))
    have hsub1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
    rwa [hsub1, toEuclideanLin_mul_ex, hBinv_sq, mul_inv, inv_inv, ← div_eq_mul_inv] at hle
  have harg_le : 1 / (2 * √(∑ k ∈ Finset.range n,
        (‖(B⁻¹ * A ^ (k + 1)).toEuclideanLin Δz‖ ^ 2)⁻¹)) ≤
      √(1 - α ^ (2 * n)) * ‖w‖ / (2 * √(1 - α ^ 2)) := by
    have hsqrt_ge : σ / ‖(A ^ n).toEuclideanLin Δz‖ ≤
        √(∑ k ∈ Finset.range n, (‖(B⁻¹ * A ^ (k + 1)).toEuclideanLin Δz‖ ^ 2)⁻¹) := by
      have h1 := Real.sqrt_le_sqrt htheta_ge
      rwa [Real.sqrt_div (sq_nonneg σ), Real.sqrt_sq hσ.le, Real.sqrt_sq hAn_pos.le] at h1
    have hsqrtM : √M = σ * (√(1 - α ^ (2 * n)) / √(1 - α ^ 2)) := by
      simp only [M]; rw [Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le, Real.sqrt_div h1m_α2n]
    calc 1 / (2 * √(∑ k ∈ Finset.range n, (‖(B⁻¹ * A ^ (k + 1)).toEuclideanLin Δz‖ ^ 2)⁻¹))
        ≤ 1 / (2 * (σ / ‖(A ^ n).toEuclideanLin Δz‖)) :=
          one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hsqrt_ge zero_le_two)
      _ = ‖(A ^ n).toEuclideanLin Δz‖ / (2 * σ) := by field_simp [hσ.ne', hAn_pos.ne']
      _ ≤ (√M * ‖w‖) / (2 * σ) := div_le_div_of_nonneg_right hAn_le (by positivity)
      _ = √(1 - α ^ (2 * n)) * ‖w‖ / (2 * √(1 - α ^ 2)) := by
          rw [hsqrtM]; field_simp [hσ.ne', (Real.sqrt_pos.mpr h1m_α2).ne']
  linarith [monotone_stdNormalCDF harg_le]

end ContractingDrift

/-! ### 4. Free Kinetic Langevin Exact Discretization (Example 5.12) -/

section FreeKineticLangevin

private lemma kineticTransitionMatrix_det_isUnit (d : ℕ) (α γ h : ℝ) :
    IsUnit (kineticTransitionMatrix d α γ h).det := by
  have hmul : kineticTransitionMatrix d α γ h * kineticTransitionMatrix d α γ (-h) = 1 := by
    rw [← kineticTransitionMatrix_add, add_neg_cancel, kineticTransitionMatrix_zero]
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  exact isUnit_iff_exists_inv.mpr ⟨_, hdet⟩

private lemma kineticTransitionMatrix_pow (d : ℕ) (α γ h : ℝ) (k : ℕ) :
    kineticTransitionMatrix d α γ h ^ k = kineticTransitionMatrix d α γ ((k : ℝ) * h) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ih, ← kineticTransitionMatrix_add]; congr 1; push_cast; ring

private lemma freeKineticCov_block_inv {d : ℕ} {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) :
    let sxx := kineticCovPosVar 0 γ h
    let sxv := γ⁻¹ * (1 - Real.exp (-γ * h)) ^ 2
    let svv := 1 - Real.exp (-2 * γ * h)
    let det2 := sxx * svv - sxv ^ 2
    0 < sxx ∧ 0 < sxv ∧ 0 < svv ∧ (Nonempty (Fin d) → 0 < det2) ∧
      (Nonempty (Fin d) →
        (kineticCovMatrix d 0 γ h)⁻¹ =
          blockMatrix ((svv / det2) • 1) ((-sxv / det2) • 1)
            ((-sxv / det2) • 1) ((sxx / det2) • 1)) := by
  intro sxx sxv svv det2
  have hdisc0 : 4 * (0 : ℝ) < γ ^ 2 := by nlinarith
  have hsxx_pos : 0 < sxx := kineticCovPosVar_pos hγ hdisc0 hh
  have hsxv_pos : 0 < sxv :=
    mul_pos (inv_pos.mpr hγ) (sq_pos_of_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))))
  have hsvv_pos : 0 < svv := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hcov_eq : kineticCovMatrix d 0 γ h =
      blockMatrix (sxx • 1) (sxv • 1) (sxv • 1) (svv • 1) := by
    rw [kineticCovMatrix_eq_of_alpha_zero hγ h,
      show sxx = 2 * γ⁻¹ * h - 4 * γ⁻¹ ^ 2 * (1 - Real.exp (-γ * h)) +
        γ⁻¹ ^ 2 * (1 - Real.exp (-2 * γ * h)) from kineticCovPosVar_zero_left hγ h]
  have hdet2_pos : Nonempty (Fin d) → 0 < det2 := fun ⟨i₀⟩ ↦ by
    let v : Fin d ⊕ Fin d → ℝ := fun s ↦ match s with
      | Sum.inl i => if i = i₀ then sxv else 0
      | Sum.inr i => if i = i₀ then -sxx else 0
    have hv : v ≠ 0 := fun h0 ↦ hsxv_pos.ne' (by simpa [v] using congrFun h0 (Sum.inl i₀))
    have hpd := (kineticCovMatrix_posDef d (α := 0) hh hγ).dotProduct_mulVec_pos hv
    rw [hcov_eq] at hpd
    simp only [star_trivial] at hpd
    have hquad : dotProduct v ((blockMatrix (sxx • (1 : Matrix (Fin d) (Fin d) ℝ))
        (sxv • 1) (sxv • 1) (svv • 1)).mulVec v) = sxx * det2 := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, v,
        blockMatrix_apply_inl_inl, blockMatrix_apply_inl_inr, blockMatrix_apply_inr_inl,
        blockMatrix_apply_inr_inr, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        mul_ite, ite_mul, mul_zero, zero_mul, mul_one, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, det2]
      ring
    rw [hquad] at hpd; nlinarith
  refine ⟨hsxx_pos, hsxv_pos, hsvv_pos, hdet2_pos, fun hne ↦ ?_⟩
  have hdet_ne : det2 ≠ 0 := (hdet2_pos hne).ne'
  refine Matrix.inv_eq_right_inv ?_
  rw [hcov_eq, blockMatrix_mul]
  simp only [smul_mul_smul_comm, Matrix.one_mul, ← add_smul]
  have h11 : sxx * (svv / det2) + sxv * (-sxv / det2) = 1 := by
    have : sxx * svv - sxv ^ 2 ≠ 0 := hdet_ne
    dsimp only [det2]; field_simp [this]; ring
  have h12 : sxx * (-sxv / det2) + sxv * (sxx / det2) = 0 := by field_simp [hdet_ne]; ring
  have h21 : sxv * (svv / det2) + svv * (-sxv / det2) = 0 := by field_simp [hdet_ne]; ring
  have h22 : sxv * (-sxv / det2) + svv * (sxx / det2) = 1 := by
    have : sxx * svv - sxv ^ 2 ≠ 0 := hdet_ne
    dsimp only [det2]; field_simp [this]; ring
  rw [h11, h12, h21, h22, one_smul, zero_smul, blockMatrix_one]

private lemma cdf_lower_of_theta_bound {k₀ x θ : ℝ} (hk₀ : 0 < k₀) (hx : 0 ≤ x) (hθ : 0 < θ)
    (harg : k₀ * x ≤ 1 / (2 * √θ)) :
    √(2 / (π * Real.exp 1)) * min 1 k₀ * min 1 x ≤ 2 * stdNormalCDF (1 / (2 * √θ)) - 1 := by
  have hmin : min 1 k₀ * min 1 x ≤ min 1 (k₀ * x) :=
    le_min
      ((mul_le_mul (min_le_left 1 k₀) (min_le_left 1 x) (le_min zero_le_one hx)
        zero_le_one).trans_eq (one_mul 1))
      (mul_le_mul (min_le_right 1 k₀) (min_le_right 1 x) (le_min zero_le_one hx) hk₀.le)
  have _ := hθ
  calc √(2 / (π * Real.exp 1)) * min 1 k₀ * min 1 x
      = √(2 / (π * Real.exp 1)) * (min 1 k₀ * min 1 x) := by ring
    _ ≤ √(2 / (π * Real.exp 1)) * min 1 (k₀ * x) :=
        mul_le_mul_of_nonneg_left hmin (Real.sqrt_nonneg _)
    _ ≤ 2 * stdNormalCDF (k₀ * x) - 1 := le_two_mul_stdNormalCDF_sub_one (mul_nonneg hk₀.le hx)
    _ ≤ 2 * stdNormalCDF (1 / (2 * √θ)) - 1 := by linarith [monotone_stdNormalCDF harg]

private lemma kineticCovPosVar_zero_le_cube {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) :
    kineticCovPosVar 0 γ h ≤ 2 * γ * h ^ 3 := by
  rw [kineticCovPosVar_def]
  simp_rw [lambdaMinus_zero_left hγ.le, lambdaPlus_zero_left hγ.le, zero_mul, Real.exp_zero,
    zero_sub, neg_neg]
  have hcont : Continuous (fun s : ℝ ↦ 2 * γ * ((1 - Real.exp (-γ * s)) / γ) ^ 2) := by fun_prop
  have hbound : ∀ s ∈ Set.Icc 0 h,
      2 * γ * ((1 - Real.exp (-γ * s)) / γ) ^ 2 ≤ 2 * γ * h ^ 2 := fun s hs ↦ by
    have h1m_nn : 0 ≤ 1 - Real.exp (-γ * s) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hs.1]))
    have h1m_le : 1 - Real.exp (-γ * s) ≤ γ * s := by linarith [Real.add_one_le_exp (-γ * s)]
    have hdiv_le : (1 - Real.exp (-γ * s)) / γ ≤ h := by rw [div_le_iff₀ hγ]; nlinarith [hs.2]
    exact mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (div_nonneg h1m_nn hγ.le) hh.le).mpr hdiv_le) (by positivity)
  calc ∫ s in (0 : ℝ)..h, 2 * γ * ((1 - Real.exp (-γ * s)) / γ) ^ 2
      ≤ ∫ _ in (0 : ℝ)..h, 2 * γ * h ^ 2 :=
        intervalIntegral.integral_mono_on hh.le (hcont.intervalIntegrable 0 h)
          intervalIntegrable_const hbound
    _ = 2 * γ * h ^ 3 := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

/-- Invariance of the $\lambda_-$-eigenspace under the iterated one-shot coupling for free
kinetic Langevin dynamics: if $\gamma \Delta x + \Delta v = 0$, then
$P_Q Z_k^h = P_Q \tilde Z_k^h$ for every step $k$. -/
theorem example512_free_kinetic_qProj_eq {d : ℕ} {Ω : Type*} {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h)
    {z zTilde : PhaseSpace d}
    (heig : γ • (posPart zTilde - posPart z) + (velPart zTilde - velPart z) = 0)
    (ξ : ℕ → Ω → PhaseSpace d) (U : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    let Ah := kineticTransitionMatrix d 0 γ h
    let Bh := CFC.sqrt (kineticCovMatrix d 0 γ h)
    (qProjMatrix d 0 γ).toEuclideanLin
        (iteratedOneShotPair (fun _ ↦ Ah.toEuclideanLin) (fun _ ↦ Bh) z zTilde ξ U k ω).1 =
      (qProjMatrix d 0 γ).toEuclideanLin
        (iteratedOneShotPair (fun _ ↦ Ah.toEuclideanLin) (fun _ ↦ Bh) z zTilde ξ U k ω).2 := by
  intro Ah Bh
  have hdisc0 : 4 * (0 : ℝ) ≤ γ ^ 2 := by nlinarith
  obtain ⟨hBh_unit, _⟩ := sqrt_posDef_unit_and_sq (kineticCovMatrix_posDef d (α := 0) hh hγ)
  have heig_all : ∀ j : ℕ,
      let pair := iteratedOneShotPair (fun _ ↦ Ah.toEuclideanLin) (fun _ ↦ Bh) z zTilde ξ U j ω
      γ • (posPart pair.2 - posPart pair.1) + (velPart pair.2 - velPart pair.1) = 0 := fun j ↦ by
    induction j with
    | zero => simpa only [iteratedOneShotPair_zero] using heig
    | succ j ih =>
      set prev := iteratedOneShotPair (fun _ ↦ Ah.toEuclideanLin) (fun _ ↦ Bh) z zTilde ξ U j ω
      set E := iteratedOneShotE (fun _ ↦ Ah.toEuclideanLin) (fun _ ↦ Bh) z zTilde ξ U j ω
      by_cases hle : U j ω ≤ reflectionCouplingProb E (ξ j ω)
      · have hle' : U j ω ≤ reflectionCouplingProb
            (reflectionCouplingE (Ah.toEuclideanLin prev.1) (Ah.toEuclideanLin prev.2) Bh)
            (ξ j ω) := by
          rwa [← iteratedOneShotE_def (fun _ ↦ Ah.toEuclideanLin) (fun _ ↦ Bh) z zTilde ξ U j ω]
        have heq := reflectionCouplingPair_eq_of_le hBh_unit hle'
        dsimp only
        rw [iteratedOneShotPair_succ, heq, sub_self, sub_self, smul_zero, add_zero]
      · have hlt : iteratedOneShotProb (fun _ ↦ Ah.toEuclideanLin) (fun _ ↦ Bh) z zTilde ξ U
            j ω (ξ j ω) < U j ω := by rw [iteratedOneShotProb_def]; exact lt_of_not_ge hle
        have hsub := iteratedOneShotPair_succ_sub_eq_of_lt (fun _ ↦ Ah) (fun _ ↦ Bh) z zTilde
          ξ U hBh_unit hlt
        set c := ‖E‖ - 2 * ⟪iteratedOneShotDir (fun _ ↦ Ah.toEuclideanLin) (fun _ ↦ Bh)
          z zTilde ξ U j ω, ξ j ω⟫
        have hBe : Bh.toEuclideanLin (iteratedOneShotDir (fun _ ↦ Ah.toEuclideanLin) (fun _ ↦ Bh)
            z zTilde ξ U j ω) = ‖E‖⁻¹ • Ah.toEuclideanLin (prev.2 - prev.1) := by
          rw [iteratedOneShotDir_def, reflectionCouplingDir_def, map_smul]
          congr 1
          rw [show iteratedOneShotE (fun _ ↦ Ah.toEuclideanLin) (fun _ ↦ Bh) z zTilde ξ U j ω =
              Bh⁻¹.toEuclideanLin (Ah.toEuclideanLin prev.2 - Ah.toEuclideanLin prev.1) by
                rw [iteratedOneShotE_def, reflectionCouplingE_def], ← map_sub,
            ← toEuclideanLin_mul_ex, Matrix.mul_nonsing_inv _ hBh_unit]
          ext i; simp
        have hAh_eig : Ah.toEuclideanLin (prev.2 - prev.1) =
            Real.exp (-γ * h) • (prev.2 - prev.1) := by
          have h1 : lambdaMinus 0 γ • posPart (prev.2 - prev.1) -
              velPart (prev.2 - prev.1) = 0 := by
            rw [lambdaMinus_zero_left hγ.le, posPart_sub, velPart_sub, neg_smul]
            simpa only [neg_add, neg_zero, sub_eq_add_neg] using congrArg Neg.neg ih
          have h2 := kineticTransitionMatrix_lambdaMinus_eigenvector hdisc0 h
            (posPart (prev.2 - prev.1)) (velPart (prev.2 - prev.1)) h1
          rwa [mkPhase_posPart_velPart, lambdaMinus_zero_left hγ.le] at h2
        rw [hBe, hAh_eig, smul_smul, smul_smul] at hsub
        dsimp only
        rw [← posPart_sub, ← velPart_sub, hsub, posPart_smul, velPart_smul, posPart_sub,
          velPart_sub, smul_comm γ, ← smul_add, ih, smul_zero]
  have hk := heig_all k
  set pair := iteratedOneShotPair (fun _ ↦ Ah.toEuclideanLin) (fun _ ↦ Bh) z zTilde ξ U k ω
  rw [qProjMatrix_toEuclideanLin, qProjMatrix_toEuclideanLin, lambdaMinus_zero_left hγ.le,
    inv_neg, neg_smul, neg_smul, sub_neg_eq_add, sub_neg_eq_add]
  have hsub0 : (posPart pair.2 + γ⁻¹ • velPart pair.2) - (posPart pair.1 + γ⁻¹ • velPart pair.1) =
      0 := by
    have hrew : (posPart pair.2 + γ⁻¹ • velPart pair.2) - (posPart pair.1 + γ⁻¹ • velPart pair.1) =
        γ⁻¹ • (γ • (posPart pair.2 - posPart pair.1) + (velPart pair.2 - velPart pair.1)) := by
      rw [smul_add, smul_smul, inv_mul_cancel₀ hγ.ne', one_smul, smul_sub]; abel
    rw [hrew, hk, smul_zero]
  exact (sub_eq_zero.mp hsub0).symm

/-- Lower bound for the iterated one-shot coupling on the exact discretization of free kinetic
Langevin dynamics along the $\lambda_- = -\gamma$ eigenspace ($\gamma \Delta x + \Delta v = 0$):
$\mathbb{P}(Z_n^h \neq \tilde Z_n^h) \ge c \min(1, h^{-1} e^{-\gamma h n} \|\Delta z\|)$. -/
theorem example512_free_kinetic_lambdaMinus_lower {d : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → PhaseSpace d} {U : ℕ → Ω → ℝ}
    (hξ : ∀ k, HasLaw (ξ k) (stdGaussian (PhaseSpace d)) P) (hξ_indep : iIndepFun ξ P)
    (hU : ∀ k, HasLaw (U k) (uniformMeasure 0 1) P) (hU_indep : iIndepFun U P)
    (hξU : IndepFun (fun ω k ↦ ξ k ω) (fun ω k ↦ U k ω) P) :
    ∃ c : ℝ, 0 < c ∧ ∀ h : ℝ, 0 < h → ∀ n : ℕ, 0 < n → ∀ z zTilde : PhaseSpace d,
      γ • (posPart zTilde - posPart z) + (velPart zTilde - velPart z) = 0 →
      posPart zTilde - posPart z ≠ 0 →
      c * min 1 (h⁻¹ * Real.exp (-γ * h * n) * ‖zTilde - z‖) ≤
        P.real {ω | (iteratedOneShotPair
            (fun _ ↦ (kineticTransitionMatrix d 0 γ h).toEuclideanLin)
            (fun _ ↦ CFC.sqrt (kineticCovMatrix d 0 γ h)) z zTilde ξ U n ω).1 ≠
          (iteratedOneShotPair
            (fun _ ↦ (kineticTransitionMatrix d 0 γ h).toEuclideanLin)
            (fun _ ↦ CFC.sqrt (kineticCovMatrix d 0 γ h)) z zTilde ξ U n ω).2} := by
  have hdisc0 : 4 * (0 : ℝ) < γ ^ 2 := by nlinarith
  obtain ⟨C, hC_pos, hC⟩ := exists_kineticCovPosVar_div_le_sq hγ le_rfl hdisc0
  let k₀ : ℝ := 1 / (2 * √(C * (1 + γ ^ 2)))
  have hk₀_pos : 0 < k₀ := by positivity
  refine ⟨√(2 / (π * Real.exp 1)) * min 1 k₀,
    mul_pos (Real.sqrt_pos.mpr (by positivity)) (lt_min zero_lt_one hk₀_pos),
    fun h hh n hn z zTilde heig hΔx_ne ↦ ?_⟩
  set Ah := kineticTransitionMatrix d 0 γ h
  set Sh := kineticCovMatrix d 0 γ h
  set Bh := CFC.sqrt Sh
  set Δz := zTilde - z
  have hΔx_pos : 0 < ‖posPart Δz‖ := by rw [posPart_sub]; exact norm_pos_iff.mpr hΔx_ne
  have hne_fin : Nonempty (Fin d) := by
    by_contra h
    have : IsEmpty (Fin d) := not_nonempty_iff.mp h
    exact hΔx_ne (Subsingleton.elim _ _)
  have hz : z ≠ zTilde := fun heq ↦ hΔx_ne (by rw [heq, sub_self])
  have hAh_unit : IsUnit Ah.det := kineticTransitionMatrix_det_isUnit d 0 γ h
  obtain ⟨hBh_unit, hBh_sq⟩ := sqrt_posDef_unit_and_sq (kineticCovMatrix_posDef d (α := 0) hh hγ)
  rw [iteratedOneShotPair_ne_prob_eq_const Ah Bh hAh_unit hBh_unit hz hn
    hξ hξ_indep hU hU_indep hξU]
  have hΔv : velPart Δz = -γ • posPart Δz := by
    rw [posPart_sub, velPart_sub]; simpa [neg_smul] using eq_neg_of_add_eq_zero_right heig
  have hΔz_sq : ‖Δz‖ ^ 2 = (1 + γ ^ 2) * ‖posPart Δz‖ ^ 2 := by
    rw [norm_sq_phaseSpace, hΔv, norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs]; ring
  have hpow_Δz : ∀ k : ℕ, (Ah ^ (k + 1)).toEuclideanLin Δz =
      Real.exp (-γ * ((k + 1 : ℕ) : ℝ) * h) • Δz := fun k ↦ by
    rw [kineticTransitionMatrix_pow]
    have h1 : lambdaMinus 0 γ • posPart Δz - velPart Δz = 0 := by
      rw [lambdaMinus_zero_left hγ.le, hΔv]; simp
    have h2 := kineticTransitionMatrix_lambdaMinus_eigenvector hdisc0.le (((k + 1 : ℕ) : ℝ) * h)
      (posPart Δz) (velPart Δz) h1
    rwa [mkPhase_posPart_velPart, lambdaMinus_zero_left hγ.le, ← mul_assoc] at h2
  obtain ⟨hsxx_pos, hsxv_pos, hsvv_pos, hdet2_pos_fn, hSh_inv_fn⟩ := freeKineticCov_block_inv hγ hh
  set sxx := kineticCovPosVar 0 γ h
  set sxv := γ⁻¹ * (1 - Real.exp (-γ * h)) ^ 2
  set svv := 1 - Real.exp (-2 * γ * h)
  set det2 := sxx * svv - sxv ^ 2
  have hdet2_pos : 0 < det2 := hdet2_pos_fn hne_fin
  have hBinv_Δz_ge : sxx⁻¹ * ‖posPart Δz‖ ^ 2 ≤ ‖Bh⁻¹.toEuclideanLin Δz‖ ^ 2 := by
    rw [norm_inv_toEuclideanLin_sq Bh Δz, hBh_sq, hSh_inv_fn hne_fin]
    have hlin : (blockMatrix ((svv / det2) • (1 : Matrix (Fin d) (Fin d) ℝ))
          ((-sxv / det2) • 1) ((-sxv / det2) • 1) ((sxx / det2) • 1)).toEuclideanLin Δz =
        mkPhase (((svv + γ * sxv) / det2) • posPart Δz)
          (((-sxv - γ * sxx) / det2) • posPart Δz) := by
      conv_lhs => rw [← mkPhase_posPart_velPart Δz]
      rw [blockMatrix_toEuclideanLin_mkPhase, hΔv]
      refine congr_arg₂ mkPhase ?_ ?_ <;> (ext i; simp; ring)
    rw [hlin, inner_phaseSpace, posPart_mkPhase, velPart_mkPhase, hΔv, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      show (svv + γ * sxv) / det2 * ‖posPart Δz‖ ^ 2 +
          -γ * ((-sxv - γ * sxx) / det2 * ‖posPart Δz‖ ^ 2) =
        ((svv + 2 * γ * sxv + γ ^ 2 * sxx) / det2) * ‖posPart Δz‖ ^ 2 by ring]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    calc sxx⁻¹ = svv / (sxx * svv) := by field_simp [hsxx_pos.ne', hsvv_pos.ne']
      _ ≤ (svv + 2 * γ * sxv + γ ^ 2 * sxx) / det2 :=
        div_le_div₀ (by positivity) (by nlinarith [hsxx_pos, hsxv_pos]) hdet2_pos
          (by dsimp only [det2]; nlinarith [sq_nonneg sxv])
  have hBinv_pos : 0 < ‖Bh⁻¹.toEuclideanLin Δz‖ :=
    pos_of_mul_pos_left (by rw [← sq]; exact lt_of_lt_of_le (by positivity) hBinv_Δz_ge)
      (norm_nonneg _)
  have htheta_eq : ∑ k ∈ Finset.range n,
      (‖(Bh⁻¹ * Ah ^ (k + 1)).toEuclideanLin Δz‖ ^ 2)⁻¹ =
      (‖Bh⁻¹.toEuclideanLin Δz‖ ^ 2)⁻¹ *
        ((Real.exp (2 * γ * h * (n : ℝ)) - 1) / (1 - Real.exp (-2 * γ * h))) := by
    have hterm : ∀ k : ℕ, (‖(Bh⁻¹ * Ah ^ (k + 1)).toEuclideanLin Δz‖ ^ 2)⁻¹ =
        (‖Bh⁻¹.toEuclideanLin Δz‖ ^ 2)⁻¹ * (Real.exp (2 * γ * h)) ^ (k + 1) := fun k ↦ by
      rw [toEuclideanLin_mul_ex, hpow_Δz k, map_smul, norm_smul,
        Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, mul_inv, ← Real.exp_nat_mul,
        ← Real.exp_neg, ← Real.exp_nat_mul, mul_comm]
      congr 2; push_cast; ring
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    have hidx : ∀ m : ℕ, ∑ k ∈ Finset.range m, (Real.exp (2 * γ * h)) ^ (k + 1) =
        ∑ k ∈ Finset.Icc 1 m, (Real.exp (2 * γ * h)) ^ k := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, ihm,
          show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp), add_comm]
    rw [hidx n, show -2 * γ * h = -(2 * γ * h) by ring]
    exact sum_Icc_exp_eq (by positivity : 0 < 2 * γ * h) n
  have hC_bound : sxx / (1 - Real.exp (-2 * γ * h)) ≤ C * h ^ 2 := by
    have h1 := (hC h hh).2
    rwa [lambdaMinus_zero_left hγ.le, show 2 * (-γ) * h = -2 * γ * h by ring] at h1
  have htheta_le : ∑ k ∈ Finset.range n,
      (‖(Bh⁻¹ * Ah ^ (k + 1)).toEuclideanLin Δz‖ ^ 2)⁻¹ ≤
      C * (1 + γ ^ 2) * h ^ 2 * Real.exp (2 * γ * h * (n : ℝ)) / ‖Δz‖ ^ 2 := by
    rw [htheta_eq]
    have hinv_le : (‖Bh⁻¹.toEuclideanLin Δz‖ ^ 2)⁻¹ ≤ sxx / ‖posPart Δz‖ ^ 2 := by
      calc (‖Bh⁻¹.toEuclideanLin Δz‖ ^ 2)⁻¹
          ≤ (sxx⁻¹ * ‖posPart Δz‖ ^ 2)⁻¹ :=
            inv_anti₀ (mul_pos (inv_pos.mpr hsxx_pos) (sq_pos_of_pos hΔx_pos)) hBinv_Δz_ge
        _ = sxx / ‖posPart Δz‖ ^ 2 := by rw [mul_inv, inv_inv, div_eq_mul_inv]
    calc (‖Bh⁻¹.toEuclideanLin Δz‖ ^ 2)⁻¹ *
            ((Real.exp (2 * γ * h * (n : ℝ)) - 1) / (1 - Real.exp (-2 * γ * h)))
        ≤ (sxx / ‖posPart Δz‖ ^ 2) *
            (Real.exp (2 * γ * h * (n : ℝ)) / (1 - Real.exp (-2 * γ * h))) :=
          mul_le_mul hinv_le (div_le_div_of_nonneg_right (by linarith) hsvv_pos.le)
            (div_nonneg (sub_nonneg.mpr (Real.one_le_exp (by positivity))) hsvv_pos.le)
            (div_nonneg hsxx_pos.le (sq_nonneg _))
      _ = (sxx / (1 - Real.exp (-2 * γ * h))) *
            (Real.exp (2 * γ * h * (n : ℝ)) / ‖posPart Δz‖ ^ 2) := by ring
      _ ≤ (C * h ^ 2) * (Real.exp (2 * γ * h * (n : ℝ)) / ‖posPart Δz‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hC_bound (by positivity)
      _ = C * (1 + γ ^ 2) * h ^ 2 * Real.exp (2 * γ * h * (n : ℝ)) / ‖Δz‖ ^ 2 := by
          rw [hΔz_sq]; field_simp [(by positivity : 0 < 1 + γ ^ 2).ne', hΔx_pos.ne']
  have htheta_pos : 0 < ∑ k ∈ Finset.range n,
      (‖(Bh⁻¹ * Ah ^ (k + 1)).toEuclideanLin Δz‖ ^ 2)⁻¹ := by
    rw [htheta_eq]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    exact mul_pos (inv_pos.mpr (sq_pos_of_pos hBinv_pos))
      (div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))) hsvv_pos)
  have hΔz_pos : 0 < ‖Δz‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz.symm)
  refine cdf_lower_of_theta_bound hk₀_pos (by positivity) htheta_pos ?_
  have hsqrt_le : √(∑ k ∈ Finset.range n,
        (‖(Bh⁻¹ * Ah ^ (k + 1)).toEuclideanLin Δz‖ ^ 2)⁻¹) ≤
      √(C * (1 + γ ^ 2)) * h * Real.exp (γ * h * n) / ‖Δz‖ := by
    have h1 := Real.sqrt_le_sqrt htheta_le
    have hexp_sq : Real.exp (2 * γ * h * (n : ℝ)) = Real.exp (γ * h * (n : ℝ)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rwa [Real.sqrt_div (by positivity), Real.sqrt_sq hΔz_pos.le, hexp_sq,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq hh.le, Real.sqrt_sq (Real.exp_pos _).le] at h1
  refine le_trans ?_ (one_div_le_one_div_of_le
    (mul_pos zero_lt_two (Real.sqrt_pos.mpr htheta_pos))
    (mul_le_mul_of_nonneg_left hsqrt_le zero_le_two))
  have hexp_inv : Real.exp (-γ * h * (n : ℝ)) = (Real.exp (γ * h * (n : ℝ)))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  dsimp only [k₀]
  rw [hexp_inv]
  field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < C * (1 + γ ^ 2))).ne',
    hh.ne', (Real.exp_pos _).ne', hΔz_pos.ne']
  exact le_rfl

/-- Lower bound for the iterated one-shot coupling on the exact discretization of free kinetic
Langevin dynamics along the $\lambda_+ = 0$ eigenspace ($\Delta v = 0$):
$\mathbb{P}(Z_n^h \neq \tilde Z_n^h) \ge c \min(1, h^{-1} (hn)^{-1/2} \|\Delta z\|)$. -/
theorem example512_free_kinetic_lambdaPlus_lower {d : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → PhaseSpace d} {U : ℕ → Ω → ℝ}
    (hξ : ∀ k, HasLaw (ξ k) (stdGaussian (PhaseSpace d)) P) (hξ_indep : iIndepFun ξ P)
    (hU : ∀ k, HasLaw (U k) (uniformMeasure 0 1) P) (hU_indep : iIndepFun U P)
    (hξU : IndepFun (fun ω k ↦ ξ k ω) (fun ω k ↦ U k ω) P) :
    ∃ c : ℝ, 0 < c ∧ ∀ h : ℝ, 0 < h → ∀ n : ℕ, 0 < n → ∀ z zTilde : PhaseSpace d,
      velPart zTilde - velPart z = 0 →
      posPart zTilde - posPart z ≠ 0 →
      c * min 1 (h⁻¹ * (h * (n : ℝ)) ^ (-(1 / 2 : ℝ)) * ‖zTilde - z‖) ≤
        P.real {ω | (iteratedOneShotPair
            (fun _ ↦ (kineticTransitionMatrix d 0 γ h).toEuclideanLin)
            (fun _ ↦ CFC.sqrt (kineticCovMatrix d 0 γ h)) z zTilde ξ U n ω).1 ≠
          (iteratedOneShotPair
            (fun _ ↦ (kineticTransitionMatrix d 0 γ h).toEuclideanLin)
            (fun _ ↦ CFC.sqrt (kineticCovMatrix d 0 γ h)) z zTilde ξ U n ω).2} := by
  let k₀ : ℝ := 1 / (2 * √(2 * γ))
  have hk₀_pos : 0 < k₀ := by positivity
  refine ⟨√(2 / (π * Real.exp 1)) * min 1 k₀,
    mul_pos (Real.sqrt_pos.mpr (by positivity)) (lt_min zero_lt_one hk₀_pos),
    fun h hh n hn z zTilde hΔv0 hΔx_ne ↦ ?_⟩
  set Ah := kineticTransitionMatrix d 0 γ h
  set Sh := kineticCovMatrix d 0 γ h
  set Bh := CFC.sqrt Sh
  set Δz := zTilde - z
  have hΔv : velPart Δz = 0 := by rwa [velPart_sub]
  have hΔx_pos : 0 < ‖posPart Δz‖ := by rw [posPart_sub]; exact norm_pos_iff.mpr hΔx_ne
  have hnorm_Δz : ‖Δz‖ = ‖posPart Δz‖ := by
    rw [← Real.sqrt_sq (norm_nonneg Δz), norm_sq_phaseSpace, hΔv, norm_zero, zero_pow two_ne_zero,
      add_zero, Real.sqrt_sq hΔx_pos.le]
  have hne_fin : Nonempty (Fin d) := by
    by_contra h
    have : IsEmpty (Fin d) := not_nonempty_iff.mp h
    exact hΔx_ne (Subsingleton.elim _ _)
  have hz : z ≠ zTilde := fun heq ↦ hΔx_ne (by rw [heq, sub_self])
  have hAh_unit : IsUnit Ah.det := kineticTransitionMatrix_det_isUnit d 0 γ h
  obtain ⟨hBh_unit, hBh_sq⟩ := sqrt_posDef_unit_and_sq (kineticCovMatrix_posDef d (α := 0) hh hγ)
  rw [iteratedOneShotPair_ne_prob_eq_const Ah Bh hAh_unit hBh_unit hz hn
    hξ hξ_indep hU hU_indep hξU]
  have hAh_fix : ∀ k : ℕ, (Ah ^ k).toEuclideanLin Δz = Δz := fun k ↦ by
    rw [kineticTransitionMatrix_pow, kineticTransitionMatrix_eq_of_alpha_zero hγ]
    conv_lhs => rw [← mkPhase_posPart_velPart Δz]
    rw [blockMatrix_toEuclideanLin_mkPhase, hΔv,
      show (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (posPart Δz) = posPart Δz by ext i; simp,
      show (0 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (posPart Δz) = 0 by ext i; simp,
      map_zero, map_zero, add_zero, add_zero, ← hΔv, mkPhase_posPart_velPart]
  obtain ⟨hsxx_pos, _, hsvv_pos, hdet2_pos_fn, hSh_inv_fn⟩ := freeKineticCov_block_inv hγ hh
  set sxx := kineticCovPosVar 0 γ h
  set sxv := γ⁻¹ * (1 - Real.exp (-γ * h)) ^ 2
  set svv := 1 - Real.exp (-2 * γ * h)
  set det2 := sxx * svv - sxv ^ 2
  have hdet2_pos : 0 < det2 := hdet2_pos_fn hne_fin
  have hBinv_Δz_ge : sxx⁻¹ * ‖Δz‖ ^ 2 ≤ ‖Bh⁻¹.toEuclideanLin Δz‖ ^ 2 := by
    rw [norm_inv_toEuclideanLin_sq Bh Δz, hBh_sq, hSh_inv_fn hne_fin]
    have hlin : (blockMatrix ((svv / det2) • (1 : Matrix (Fin d) (Fin d) ℝ))
          ((-sxv / det2) • 1) ((-sxv / det2) • 1) ((sxx / det2) • 1)).toEuclideanLin Δz =
        mkPhase ((svv / det2) • posPart Δz) ((-sxv / det2) • posPart Δz) := by
      conv_lhs => rw [← mkPhase_posPart_velPart Δz]
      rw [blockMatrix_toEuclideanLin_mkPhase, hΔv, map_zero, map_zero, add_zero, add_zero]
      refine congr_arg₂ mkPhase ?_ ?_ <;> (ext i; simp)
    rw [hlin, inner_phaseSpace, posPart_mkPhase, velPart_mkPhase, hΔv, inner_zero_left, add_zero,
      real_inner_smul_right, real_inner_self_eq_norm_sq, ← hnorm_Δz]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    calc sxx⁻¹ = svv / (sxx * svv) := by field_simp [hsxx_pos.ne', hsvv_pos.ne']
      _ ≤ svv / det2 := div_le_div_of_nonneg_left hsvv_pos.le hdet2_pos
          (by dsimp only [det2]; nlinarith [sq_nonneg sxv])
  have hΔz_pos : 0 < ‖Δz‖ := by rwa [hnorm_Δz]
  have hBinv_pos : 0 < ‖Bh⁻¹.toEuclideanLin Δz‖ :=
    pos_of_mul_pos_left (by rw [← sq]; exact lt_of_lt_of_le (by positivity) hBinv_Δz_ge)
      (norm_nonneg _)
  have htheta_eq : ∑ k ∈ Finset.range n,
      (‖(Bh⁻¹ * Ah ^ (k + 1)).toEuclideanLin Δz‖ ^ 2)⁻¹ =
      (n : ℝ) * (‖Bh⁻¹.toEuclideanLin Δz‖ ^ 2)⁻¹ := by
    simp_rw [toEuclideanLin_mul_ex, hAh_fix, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have htheta_pos : 0 < ∑ k ∈ Finset.range n,
      (‖(Bh⁻¹ * Ah ^ (k + 1)).toEuclideanLin Δz‖ ^ 2)⁻¹ := by
    rw [htheta_eq]
    exact mul_pos (Nat.cast_pos.mpr hn) (inv_pos.mpr (sq_pos_of_pos hBinv_pos))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have htheta_le : ∑ k ∈ Finset.range n,
      (‖(Bh⁻¹ * Ah ^ (k + 1)).toEuclideanLin Δz‖ ^ 2)⁻¹ ≤
      (2 * γ) * h ^ 2 * (h * (n : ℝ)) / ‖Δz‖ ^ 2 := by
    rw [htheta_eq]
    have hinv_le : (‖Bh⁻¹.toEuclideanLin Δz‖ ^ 2)⁻¹ ≤ sxx / ‖Δz‖ ^ 2 := by
      calc (‖Bh⁻¹.toEuclideanLin Δz‖ ^ 2)⁻¹
          ≤ (sxx⁻¹ * ‖Δz‖ ^ 2)⁻¹ :=
            inv_anti₀ (mul_pos (inv_pos.mpr hsxx_pos) (sq_pos_of_pos hΔz_pos)) hBinv_Δz_ge
        _ = sxx / ‖Δz‖ ^ 2 := by rw [mul_inv, inv_inv, div_eq_mul_inv]
    calc (n : ℝ) * (‖Bh⁻¹.toEuclideanLin Δz‖ ^ 2)⁻¹
        ≤ (n : ℝ) * (sxx / ‖Δz‖ ^ 2) := mul_le_mul_of_nonneg_left hinv_le hn_pos.le
      _ ≤ (n : ℝ) * ((2 * γ * h ^ 3) / ‖Δz‖ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (kineticCovPosVar_zero_le_cube hγ hh) (sq_nonneg _))
            hn_pos.le
      _ = (2 * γ) * h ^ 2 * (h * (n : ℝ)) / ‖Δz‖ ^ 2 := by ring
  refine cdf_lower_of_theta_bound hk₀_pos (by positivity) htheta_pos ?_
  have hsqrt_le : √(∑ k ∈ Finset.range n,
        (‖(Bh⁻¹ * Ah ^ (k + 1)).toEuclideanLin Δz‖ ^ 2)⁻¹) ≤
      √(2 * γ) * h * √(h * (n : ℝ)) / ‖Δz‖ := by
    have h1 := Real.sqrt_le_sqrt htheta_le
    rwa [Real.sqrt_div (by positivity), Real.sqrt_sq hΔz_pos.le,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hh.le] at h1
  refine le_trans ?_ (one_div_le_one_div_of_le
    (mul_pos zero_lt_two (Real.sqrt_pos.mpr htheta_pos))
    (mul_le_mul_of_nonneg_left hsqrt_le zero_le_two))
  have hrpow : (h * (n : ℝ)) ^ (-(1 / 2 : ℝ)) = (√(h * (n : ℝ)))⁻¹ := by
    rw [Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]
  dsimp only [k₀]
  rw [hrpow]
  field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * γ)).ne', hh.ne',
    (Real.sqrt_pos.mpr (mul_pos hh hn_pos)).ne', hΔz_pos.ne']
  exact le_rfl

end FreeKineticLangevin

end Papers.arxiv_2605_31088
