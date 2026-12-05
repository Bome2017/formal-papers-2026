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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2605_31088.IteratedOneShot
public import Papers.arxiv_2605_31088.Preliminaries
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Transforms
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# Exact Meeting Probability for Linear Iterated One-Shot Couplings

Formalization of Section 5.2 of `arXiv:2605.31088` (*On couplings for kinetic Langevin
diffusions* by Nawaf Bou-Rabee, Sonja Cox, and Roy Schieven) under standard Lean axioms.

## Main declarations

* `linearChainProd`, `iteratedOneShotTheta`, `iteratedOneShotXi`: matrix product $\Pi_k$,
  cumulative inverse-norm factor $\Theta_n$, and tail weights $\Xi_{k,n}$.
* `iteratedOneShotE_ne_zero_iff`, `iteratedOneShotPair_succ_ne_iff`,
  `norm_iteratedOneShotE_sub_two_mul_inner_pos`: rejection equivalences and non-crossing
  inequality (Section 5.2.1).
* `iteratedOneShotDir_eq_of_ne`: deterministic expression for the reflection direction $e_k$
  prior to meeting (Section 5.2.1).
* `durmusMoulines_integral`: Gaussian reflection integral identity (Section 5.2.1).
* `iteratedOneShotPair_ne_prob_eq`: exact $n$-step non-meeting probability for linear
  Gaussian Markov chains under the iterated one-shot coupling (Section 5.2.2).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter TauCeti TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2605_31088

/-! ### 1. Matrix Products and Cumulative Weight Factors -/

section LinearChainDefs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Forward product $\Pi_k = A_k \cdots A_1$ of 0-indexed drift matrices
(`linearChainProd A 0 = 1`, `linearChainProd A (k + 1) = A k * linearChainProd A k`). -/
def linearChainProd (A : ℕ → Matrix ι ι ℝ) : ℕ → Matrix ι ι ℝ
  | 0 => 1
  | k + 1 => A k * linearChainProd A k

theorem linearChainProd_def (A : ℕ → Matrix ι ι ℝ) :
    linearChainProd A = fun k ↦ match k with
      | 0 => 1
      | k + 1 => A k * linearChainProd A k := by
  funext k; cases k <;> rfl

@[simp] theorem linearChainProd_zero (A : ℕ → Matrix ι ι ℝ) :
    linearChainProd A 0 = 1 := by rfl

@[simp] theorem linearChainProd_succ (A : ℕ → Matrix ι ι ℝ) (k : ℕ) :
    linearChainProd A (k + 1) = A k * linearChainProd A k := by rfl

theorem linearChainProd_const (A : Matrix ι ι ℝ) (k : ℕ) :
    linearChainProd (fun _ ↦ A) k = A ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [linearChainProd_succ, ih, pow_succ']

theorem isUnit_det_linearChainProd {A : ℕ → Matrix ι ι ℝ} (hA : ∀ k, IsUnit (A k).det) (k : ℕ) :
    IsUnit (linearChainProd A k).det := by
  induction k with
  | zero => simp
  | succ k ih => rw [linearChainProd_succ, Matrix.det_mul]; exact (hA k).mul ih

/-- Cumulative inverse squared norm factor
$\Theta_n = \sum_{k=0}^{n-1} \|B_k^{-1} \Pi_{k+1} \Delta z\|^{-2}$. -/
def iteratedOneShotTheta (A B : ℕ → Matrix ι ι ℝ) (Δz : EuclideanSpace ℝ ι) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n,
    (‖((B k)⁻¹ * linearChainProd A (k + 1)).toEuclideanLin Δz‖ ^ 2)⁻¹

theorem iteratedOneShotTheta_def (A B : ℕ → Matrix ι ι ℝ) (Δz : EuclideanSpace ℝ ι) (n : ℕ) :
    iteratedOneShotTheta A B Δz n =
      ∑ k ∈ Finset.range n,
        (‖((B k)⁻¹ * linearChainProd A (k + 1)).toEuclideanLin Δz‖ ^ 2)⁻¹ := by rfl

/-- Tail weight factor
$\Xi_{k,n} = \sum_{j=k}^{n-1} \|B_k^{-1} \Pi_{k+1} \Delta z\|^2 /
\|B_j^{-1} \Pi_{j+1} \Delta z\|^2$. -/
def iteratedOneShotXi (A B : ℕ → Matrix ι ι ℝ) (Δz : EuclideanSpace ℝ ι) (k n : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ico k n,
    ‖((B k)⁻¹ * linearChainProd A (k + 1)).toEuclideanLin Δz‖ ^ 2 /
      ‖((B j)⁻¹ * linearChainProd A (j + 1)).toEuclideanLin Δz‖ ^ 2

theorem iteratedOneShotXi_def (A B : ℕ → Matrix ι ι ℝ) (Δz : EuclideanSpace ℝ ι) (k n : ℕ) :
    iteratedOneShotXi A B Δz k n =
      ∑ j ∈ Finset.Ico k n,
        ‖((B k)⁻¹ * linearChainProd A (k + 1)).toEuclideanLin Δz‖ ^ 2 /
          ‖((B j)⁻¹ * linearChainProd A (j + 1)).toEuclideanLin Δz‖ ^ 2 := by rfl

private lemma toEuclideanLin_mul (M N : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    (M * N).toEuclideanLin v = M.toEuclideanLin (N.toEuclideanLin v) := by
  ext i; change ((M * N).mulVec v.ofLp) i = (M.mulVec (N.mulVec v.ofLp)) i
  rw [Matrix.mulVec_mulVec]

private lemma mul_nonsing_inv_toEuclideanLin {M : Matrix ι ι ℝ} (hM : IsUnit M.det)
    (v : EuclideanSpace ℝ ι) : M.toEuclideanLin (M⁻¹.toEuclideanLin v) = v := by
  rw [← toEuclideanLin_mul, Matrix.mul_nonsing_inv M hM]; ext i; simp

private lemma nonsing_inv_mul_toEuclideanLin {M : Matrix ι ι ℝ} (hM : IsUnit M.det)
    (v : EuclideanSpace ℝ ι) : M⁻¹.toEuclideanLin (M.toEuclideanLin v) = v := by
  rw [← toEuclideanLin_mul, Matrix.nonsing_inv_mul M hM]; ext i; simp

private lemma toEuclideanLin_ne_zero_iff {M : Matrix ι ι ℝ} (hM : IsUnit M.det)
    {v : EuclideanSpace ℝ ι} : M.toEuclideanLin v ≠ 0 ↔ v ≠ 0 := by
  refine ⟨fun h hv ↦ h (by rw [hv, map_zero]), fun hv h0 ↦ hv ?_⟩
  have h1 := congrArg M⁻¹.toEuclideanLin h0
  rwa [nonsing_inv_mul_toEuclideanLin hM, map_zero] at h1

private lemma stepMatrix_mul_chainProd {A B : ℕ → Matrix ι ι ℝ} {k : ℕ} (hBk : IsUnit (B k).det) :
    ((B (k + 1))⁻¹ * A (k + 1) * B k) * ((B k)⁻¹ * linearChainProd A (k + 1)) =
      (B (k + 1))⁻¹ * linearChainProd A (k + 2) := by
  calc ((B (k + 1))⁻¹ * A (k + 1) * B k) * ((B k)⁻¹ * linearChainProd A (k + 1))
      = (B (k + 1))⁻¹ * A (k + 1) * (B k * (B k)⁻¹) * linearChainProd A (k + 1) := by
        simp only [Matrix.mul_assoc]
    _ = (B (k + 1))⁻¹ * (A (k + 1) * linearChainProd A (k + 1)) := by
        rw [Matrix.mul_nonsing_inv _ hBk, Matrix.mul_one, Matrix.mul_assoc]
    _ = (B (k + 1))⁻¹ * linearChainProd A (k + 2) := rfl

private lemma norm_stepVec_pos {A B : ℕ → Matrix ι ι ℝ}
    (hA : ∀ k, IsUnit (A k).det) (hB : ∀ k, IsUnit (B k).det)
    {Δz : EuclideanSpace ℝ ι} (hΔ : Δz ≠ 0) (k : ℕ) :
    0 < ‖((B k)⁻¹ * linearChainProd A (k + 1)).toEuclideanLin Δz‖ := by
  refine norm_pos_iff.mpr ((toEuclideanLin_ne_zero_iff ?_).mpr hΔ)
  rw [Matrix.det_mul, Matrix.det_nonsing_inv]
  exact ((hB k).ringInverse).mul (isUnit_det_linearChainProd hA (k + 1))

theorem iteratedOneShotTheta_pos {A B : ℕ → Matrix ι ι ℝ}
    (hA : ∀ k, IsUnit (A k).det) (hB : ∀ k, IsUnit (B k).det)
    {Δz : EuclideanSpace ℝ ι} (hΔ : Δz ≠ 0) {n : ℕ} (hn : 0 < n) :
    0 < iteratedOneShotTheta A B Δz n := by
  rw [iteratedOneShotTheta_def]
  exact Finset.sum_pos (fun k _ ↦ inv_pos.mpr (sq_pos_of_pos (norm_stepVec_pos hA hB hΔ k)))
    (Finset.nonempty_range_iff.mpr hn.ne')

theorem iteratedOneShotXi_pos {A B : ℕ → Matrix ι ι ℝ}
    (hA : ∀ k, IsUnit (A k).det) (hB : ∀ k, IsUnit (B k).det)
    {Δz : EuclideanSpace ℝ ι} (hΔ : Δz ≠ 0) {k n : ℕ} (hkn : k < n) :
    0 < iteratedOneShotXi A B Δz k n := by
  rw [iteratedOneShotXi_def]
  exact Finset.sum_pos
    (fun j _ ↦ div_pos (sq_pos_of_pos (norm_stepVec_pos hA hB hΔ k))
      (sq_pos_of_pos (norm_stepVec_pos hA hB hΔ j)))
    (Finset.nonempty_Ico.mpr hkn)

theorem iteratedOneShotXi_self {A B : ℕ → Matrix ι ι ℝ}
    (hA : ∀ k, IsUnit (A k).det) (hB : ∀ k, IsUnit (B k).det)
    {Δz : EuclideanSpace ℝ ι} (hΔ : Δz ≠ 0) (k : ℕ) :
    iteratedOneShotXi A B Δz k (k + 1) = 1 := by
  rw [iteratedOneShotXi_def, Nat.Ico_succ_singleton, Finset.sum_singleton,
    div_self (sq_pos_of_pos (norm_stepVec_pos hA hB hΔ k)).ne']

theorem iteratedOneShotXi_succ_eq {A B : ℕ → Matrix ι ι ℝ}
    (hA : ∀ k, IsUnit (A k).det) (hB : ∀ k, IsUnit (B k).det)
    {Δz : EuclideanSpace ℝ ι} (hΔ : Δz ≠ 0) {k n : ℕ} (hkn : k + 1 < n) :
    1 + (‖((B k)⁻¹ * linearChainProd A (k + 1)).toEuclideanLin Δz‖ ^ 2 /
          ‖((B (k + 1))⁻¹ * linearChainProd A (k + 2)).toEuclideanLin Δz‖ ^ 2) *
        iteratedOneShotXi A B Δz (k + 1) n =
      iteratedOneShotXi A B Δz k n := by
  have hk_ne : ‖((B k)⁻¹ * linearChainProd A (k + 1)).toEuclideanLin Δz‖ ≠ 0 :=
    (norm_stepVec_pos hA hB hΔ k).ne'
  have hk1_ne : ‖((B (k + 1))⁻¹ * linearChainProd A (k + 2)).toEuclideanLin Δz‖ ≠ 0 :=
    (norm_stepVec_pos hA hB hΔ (k + 1)).ne'
  rw [iteratedOneShotXi_def, iteratedOneShotXi_def, Finset.mul_sum,
    Finset.sum_eq_sum_Ico_succ_bot (Nat.lt_of_succ_lt hkn), div_self (pow_ne_zero 2 hk_ne)]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  field_simp [hk1_ne]

theorem iteratedOneShotXi_zero_eq (A B : ℕ → Matrix ι ι ℝ) (Δz : EuclideanSpace ℝ ι) (n : ℕ) :
    iteratedOneShotXi A B Δz 0 n =
      ‖((B 0)⁻¹ * linearChainProd A 1).toEuclideanLin Δz‖ ^ 2 *
        iteratedOneShotTheta A B Δz n := by
  rw [iteratedOneShotXi_def, iteratedOneShotTheta_def, Nat.Ico_zero_eq_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

end LinearChainDefs

/-! ### 2. Preparatory Lemmas for Linear Chains (Section 5.2.1) -/

section PreparatoryLemmas

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι]

/-- Non-vanishing of the standardized drift difference $E_{k+1}$ is equivalent to
non-coalescence $Z_k \neq \tilde Z_k$. -/
theorem iteratedOneShotE_ne_zero_iff (A B : ℕ → Matrix ι ι ℝ)
    (z₀ tildeZ₀ : EuclideanSpace ℝ ι) (ξ : ℕ → Ω → EuclideanSpace ℝ ι) (U : ℕ → Ω → ℝ)
    {k : ℕ} (hAk : IsUnit (A k).det) (hBk : IsUnit (B k).det) (ω : Ω) :
    iteratedOneShotE (fun j ↦ (A j).toEuclideanLin) B z₀ tildeZ₀ ξ U k ω ≠ 0 ↔
      (iteratedOneShotPair (fun j ↦ (A j).toEuclideanLin) B z₀ tildeZ₀ ξ U k ω).1 ≠
        (iteratedOneShotPair (fun j ↦ (A j).toEuclideanLin) B z₀ tildeZ₀ ξ U k ω).2 := by
  rw [iteratedOneShotE_def, reflectionCouplingE_def, ← map_sub, ← toEuclideanLin_mul]
  have hunit : IsUnit ((B k)⁻¹ * A k).det := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv]
    exact hBk.ringInverse.mul hAk
  rw [toEuclideanLin_ne_zero_iff hunit, sub_ne_zero, ne_comm]

/-- Non-crossing inequality: whenever $U_k \le 1$ and $p_k(\xi_k) < U_k$, we have
$\|E_k\| - 2 \langle e_k, \xi_k \rangle > 0$ (and $E_k \neq 0$). -/
theorem norm_iteratedOneShotE_sub_two_mul_inner_pos (A B : ℕ → Matrix ι ι ℝ)
    (z₀ tildeZ₀ : EuclideanSpace ℝ ι) (ξ : ℕ → Ω → EuclideanSpace ℝ ι) (U : ℕ → Ω → ℝ)
    {k : ℕ} {ω : Ω} (hU : U k ω ≤ 1)
    (hp : iteratedOneShotProb (fun j ↦ (A j).toEuclideanLin) B z₀ tildeZ₀ ξ U k ω (ξ k ω) <
      U k ω) :
    0 < ‖iteratedOneShotE (fun j ↦ (A j).toEuclideanLin) B z₀ tildeZ₀ ξ U k ω‖ -
      2 * ⟪iteratedOneShotDir (fun j ↦ (A j).toEuclideanLin) B z₀ tildeZ₀ ξ U k ω, ξ k ω⟫ := by
  set E := iteratedOneShotE (fun j ↦ (A j).toEuclideanLin) B z₀ tildeZ₀ ξ U k ω
  rw [iteratedOneShotProb_def] at hp
  rw [iteratedOneShotDir_def]
  have hlt1 : reflectionCouplingProb E (ξ k ω) < 1 := lt_of_lt_of_le hp hU
  rw [reflectionCouplingProb_def, Real.exp_lt_one_iff] at hlt1
  have hE0 : E ≠ 0 := by
    intro h0; simp [h0] at hlt1
  have hpos : 0 < ‖E‖ := norm_pos_iff.mpr hE0
  have hinner : ⟪E, ξ k ω⟫ = ‖E‖ * ⟪reflectionCouplingDir E, ξ k ω⟫ :=
    (norm_mul_inner_reflectionCouplingDir E (ξ k ω)).symm
  rw [hinner] at hlt1
  nlinarith

/-- On a rejected coupling step ($p_k(\xi_k) < U_k$), the difference vector updates along
$B_k e_k$ scaled by $\|E_k\| - 2\langle e_k, \xi_k \rangle$. -/
theorem iteratedOneShotPair_succ_sub_eq_of_lt (A B : ℕ → Matrix ι ι ℝ)
    (z₀ tildeZ₀ : EuclideanSpace ℝ ι) (ξ : ℕ → Ω → EuclideanSpace ℝ ι) (U : ℕ → Ω → ℝ)
    {k : ℕ} (hBk : IsUnit (B k).det) {ω : Ω}
    (hp : iteratedOneShotProb (fun j ↦ (A j).toEuclideanLin) B z₀ tildeZ₀ ξ U k ω (ξ k ω) <
      U k ω) :
    (iteratedOneShotPair (fun j ↦ (A j).toEuclideanLin) B z₀ tildeZ₀ ξ U (k + 1) ω).2 -
        (iteratedOneShotPair (fun j ↦ (A j).toEuclideanLin) B z₀ tildeZ₀ ξ U (k + 1) ω).1 =
      (‖iteratedOneShotE (fun j ↦ (A j).toEuclideanLin) B z₀ tildeZ₀ ξ U k ω‖ -
          2 * ⟪iteratedOneShotDir (fun j ↦ (A j).toEuclideanLin) B z₀ tildeZ₀ ξ U k ω,
            ξ k ω⟫) •
        (B k).toEuclideanLin
          (iteratedOneShotDir (fun j ↦ (A j).toEuclideanLin) B z₀ tildeZ₀ ξ U k ω) := by
  set prev := iteratedOneShotPair (fun j ↦ (A j).toEuclideanLin) B z₀ tildeZ₀ ξ U k ω
  set E := iteratedOneShotE (fun j ↦ (A j).toEuclideanLin) B z₀ tildeZ₀ ξ U k ω
  have hE_eq : reflectionCouplingE ((A k).toEuclideanLin prev.1)
      ((A k).toEuclideanLin prev.2) (B k) = E :=
    (iteratedOneShotE_def _ _ _ _ _ _ _ _).symm
  rw [iteratedOneShotProb_def] at hp
  have hBE : (B k).toEuclideanLin E =
      (A k).toEuclideanLin prev.2 - (A k).toEuclideanLin prev.1 := by
    rw [← hE_eq, reflectionCouplingE_def, mul_nonsing_inv_toEuclideanLin hBk]
  rw [iteratedOneShotPair_succ, reflectionCouplingPair_fst, reflectionCouplingPair_snd,
    hE_eq, reflectionCouplingNoise_of_lt hp, iteratedOneShotDir_def, map_sub, map_smul, sub_smul]
  have hnormE : (B k).toEuclideanLin (‖E‖ • reflectionCouplingDir E) = (B k).toEuclideanLin E := by
    rw [norm_smul_reflectionCouplingDir]
  rw [← map_smul (B k).toEuclideanLin ‖E‖, hnormE, hBE]; abel

/-- Rejection equivalence: for $U_k \le 1$, non-coalescence after step $k$ holds if and only if
$E_k \neq 0$ and $U_k > p_k(\xi_k)$. -/
theorem iteratedOneShotPair_succ_ne_iff (A B : ℕ → Matrix ι ι ℝ)
    (z₀ tildeZ₀ : EuclideanSpace ℝ ι) (ξ : ℕ → Ω → EuclideanSpace ℝ ι) (U : ℕ → Ω → ℝ)
    {k : ℕ} (hBk : IsUnit (B k).det) {ω : Ω} (hU : U k ω ≤ 1) :
    (iteratedOneShotPair (fun j ↦ (A j).toEuclideanLin) B z₀ tildeZ₀ ξ U (k + 1) ω).1 ≠
        (iteratedOneShotPair (fun j ↦ (A j).toEuclideanLin) B z₀ tildeZ₀ ξ U (k + 1) ω).2 ↔
      iteratedOneShotE (fun j ↦ (A j).toEuclideanLin) B z₀ tildeZ₀ ξ U k ω ≠ 0 ∧
        iteratedOneShotProb (fun j ↦ (A j).toEuclideanLin) B z₀ tildeZ₀ ξ U k ω (ξ k ω) <
          U k ω := by
  set prev := iteratedOneShotPair (fun j ↦ (A j).toEuclideanLin) B z₀ tildeZ₀ ξ U k ω
  set E := iteratedOneShotE (fun j ↦ (A j).toEuclideanLin) B z₀ tildeZ₀ ξ U k ω
  have hE_eq : reflectionCouplingE ((A k).toEuclideanLin prev.1)
      ((A k).toEuclideanLin prev.2) (B k) = E :=
    (iteratedOneShotE_def _ _ _ _ _ _ _ _).symm
  constructor
  · intro hne
    have hlt : reflectionCouplingProb E (ξ k ω) < U k ω := by
      by_contra hle
      have hle' : U k ω ≤ reflectionCouplingProb
          (reflectionCouplingE ((A k).toEuclideanLin prev.1)
            ((A k).toEuclideanLin prev.2) (B k)) (ξ k ω) := by
        rw [hE_eq]; exact le_of_not_gt hle
      have heq := reflectionCouplingPair_eq_of_le hBk hle'
      rw [iteratedOneShotPair_succ] at hne
      exact hne heq
    refine ⟨fun hE0 ↦ ?_, by rw [iteratedOneShotProb_def]; exact hlt⟩
    rw [hE0, reflectionCouplingProb_zero_left] at hlt
    linarith
  · rintro ⟨hE0, hlt⟩
    intro heq
    have hsub := iteratedOneShotPair_succ_sub_eq_of_lt A B z₀ tildeZ₀ ξ U hBk hlt
    rw [heq, sub_self] at hsub
    have hpos := norm_iteratedOneShotE_sub_two_mul_inner_pos A B z₀ tildeZ₀ ξ U hU hlt
    have hBe : (B k).toEuclideanLin
        (iteratedOneShotDir (fun j ↦ (A j).toEuclideanLin) B z₀ tildeZ₀ ξ U k ω) = 0 := by
      rcases smul_eq_zero.mp hsub.symm with h0 | h0
      · exact absurd h0 hpos.ne'
      · exact h0
    have he0 : iteratedOneShotDir (fun j ↦ (A j).toEuclideanLin) B z₀ tildeZ₀ ξ U k ω = 0 := by
      by_contra hne
      exact (toEuclideanLin_ne_zero_iff hBk).mpr hne hBe
    have hnorm := norm_reflectionCouplingDir_of_ne_zero hE0
    rw [← iteratedOneShotDir_def, he0, norm_zero] at hnorm
    norm_num at hnorm

/-- Expression for $E_{k+1}$ on the event $\{Z_{k+1} \neq \tilde Z_{k+1}\}$. -/
theorem iteratedOneShotE_succ_eq_of_ne (A B : ℕ → Matrix ι ι ℝ)
    (z₀ tildeZ₀ : EuclideanSpace ℝ ι) (ξ : ℕ → Ω → EuclideanSpace ℝ ι) (U : ℕ → Ω → ℝ)
    {k : ℕ} (hBk : IsUnit (B k).det) {ω : Ω} (hU : U k ω ≤ 1)
    (hne : (iteratedOneShotPair (fun j ↦ (A j).toEuclideanLin) B z₀ tildeZ₀ ξ U (k + 1) ω).1 ≠
      (iteratedOneShotPair (fun j ↦ (A j).toEuclideanLin) B z₀ tildeZ₀ ξ U (k + 1) ω).2) :
    iteratedOneShotE (fun j ↦ (A j).toEuclideanLin) B z₀ tildeZ₀ ξ U (k + 1) ω =
      (‖iteratedOneShotE (fun j ↦ (A j).toEuclideanLin) B z₀ tildeZ₀ ξ U k ω‖ -
          2 * ⟪iteratedOneShotDir (fun j ↦ (A j).toEuclideanLin) B z₀ tildeZ₀ ξ U k ω,
            ξ k ω⟫) •
        ((B (k + 1))⁻¹ * A (k + 1) * B k).toEuclideanLin
          (iteratedOneShotDir (fun j ↦ (A j).toEuclideanLin) B z₀ tildeZ₀ ξ U k ω) := by
  have hlt := ((iteratedOneShotPair_succ_ne_iff A B z₀ tildeZ₀ ξ U hBk hU).mp hne).2
  have hsub := iteratedOneShotPair_succ_sub_eq_of_lt A B z₀ tildeZ₀ ξ U hBk hlt
  rw [iteratedOneShotE_def, reflectionCouplingE_def, ← map_sub, hsub, map_smul, map_smul,
    toEuclideanLin_mul, toEuclideanLin_mul]

/-- Deterministic reflection direction prior to meeting: on $\{Z_k \neq \tilde Z_k\}$,
$e_{k+1} = B_k^{-1} \Pi_{k+1} \Delta z / \|B_k^{-1} \Pi_{k+1} \Delta z\|$. -/
theorem iteratedOneShotDir_eq_of_ne (A B : ℕ → Matrix ι ι ℝ)
    (hA : ∀ j, IsUnit (A j).det) (hB : ∀ j, IsUnit (B j).det)
    (z₀ tildeZ₀ : EuclideanSpace ℝ ι) (ξ : ℕ → Ω → EuclideanSpace ℝ ι) (U : ℕ → Ω → ℝ)
    {k : ℕ} {ω : Ω} (hU : ∀ j < k, U j ω ≤ 1)
    (hne : (iteratedOneShotPair (fun j ↦ (A j).toEuclideanLin) B z₀ tildeZ₀ ξ U k ω).1 ≠
      (iteratedOneShotPair (fun j ↦ (A j).toEuclideanLin) B z₀ tildeZ₀ ξ U k ω).2) :
    iteratedOneShotDir (fun j ↦ (A j).toEuclideanLin) B z₀ tildeZ₀ ξ U k ω =
      (‖((B k)⁻¹ * linearChainProd A (k + 1)).toEuclideanLin (tildeZ₀ - z₀)‖)⁻¹ •
        ((B k)⁻¹ * linearChainProd A (k + 1)).toEuclideanLin (tildeZ₀ - z₀) := by
  induction k with
  | zero =>
    rw [iteratedOneShotDir_def, reflectionCouplingDir_def, iteratedOneShotE_def,
      reflectionCouplingE_def, iteratedOneShotPair_zero, ← map_sub, ← toEuclideanLin_mul,
      linearChainProd_succ, linearChainProd_zero, Matrix.mul_one]
  | succ k ih =>
    have hUk : U k ω ≤ 1 := hU k (Nat.lt_succ_self k)
    have hne_k : (iteratedOneShotPair (fun j ↦ (A j).toEuclideanLin) B z₀ tildeZ₀ ξ U k ω).1 ≠
        (iteratedOneShotPair (fun j ↦ (A j).toEuclideanLin) B z₀ tildeZ₀ ξ U k ω).2 :=
      fun heq ↦ hne (iteratedOneShotPair_eq_of_le _ _ _ _ _ _ (Nat.le_succ k) heq)
    have hz : tildeZ₀ - z₀ ≠ 0 := sub_ne_zero.mpr fun heq ↦ by
      have h0 : (iteratedOneShotPair (fun j ↦ (A j).toEuclideanLin) B z₀ tildeZ₀ ξ U 0 ω).1 =
          (iteratedOneShotPair (fun j ↦ (A j).toEuclideanLin) B z₀ tildeZ₀ ξ U 0 ω).2 := by
        rw [iteratedOneShotPair_zero]; exact heq.symm
      exact hne (iteratedOneShotPair_eq_of_le _ _ _ _ _ _ (Nat.zero_le _) h0)
    have hdir_k := ih (fun j hj ↦ hU j (Nat.lt_succ_of_lt hj)) hne_k
    have hlt := ((iteratedOneShotPair_succ_ne_iff A B z₀ tildeZ₀ ξ U (hB k) hUk).mp hne).2
    have hpos_c := norm_iteratedOneShotE_sub_two_mul_inner_pos A B z₀ tildeZ₀ ξ U hUk hlt
    have hpos_v := norm_stepVec_pos hA hB hz k
    have hE_succ := iteratedOneShotE_succ_eq_of_ne A B z₀ tildeZ₀ ξ U (hB k) hUk hne
    have hlin_dir :
        ((B (k + 1))⁻¹ * A (k + 1) * B k).toEuclideanLin
          (iteratedOneShotDir (fun j ↦ (A j).toEuclideanLin) B z₀ tildeZ₀ ξ U k ω) =
        (‖((B k)⁻¹ * linearChainProd A (k + 1)).toEuclideanLin (tildeZ₀ - z₀)‖)⁻¹ •
          ((B (k + 1))⁻¹ * linearChainProd A (k + 2)).toEuclideanLin (tildeZ₀ - z₀) := by
      rw [hdir_k, map_smul, ← toEuclideanLin_mul, stepMatrix_mul_chainProd (hB k)]
    rw [hlin_dir, smul_smul] at hE_succ
    rw [iteratedOneShotDir_def, hE_succ,
      reflectionCouplingDir_smul_pos (mul_pos hpos_c (inv_pos.mpr hpos_v)),
      reflectionCouplingDir_def]

/-- Norm update of $E_{k+1}$ on the event $\{Z_{k+1} \neq \tilde Z_{k+1}\}$. -/
theorem norm_iteratedOneShotE_succ_eq_of_ne (A B : ℕ → Matrix ι ι ℝ)
    (hA : ∀ j, IsUnit (A j).det) (hB : ∀ j, IsUnit (B j).det)
    (z₀ tildeZ₀ : EuclideanSpace ℝ ι) (ξ : ℕ → Ω → EuclideanSpace ℝ ι) (U : ℕ → Ω → ℝ)
    {k : ℕ} {ω : Ω} (hU : ∀ j ≤ k, U j ω ≤ 1)
    (hne : (iteratedOneShotPair (fun j ↦ (A j).toEuclideanLin) B z₀ tildeZ₀ ξ U (k + 1) ω).1 ≠
      (iteratedOneShotPair (fun j ↦ (A j).toEuclideanLin) B z₀ tildeZ₀ ξ U (k + 1) ω).2) :
    ‖iteratedOneShotE (fun j ↦ (A j).toEuclideanLin) B z₀ tildeZ₀ ξ U (k + 1) ω‖ =
      |‖iteratedOneShotE (fun j ↦ (A j).toEuclideanLin) B z₀ tildeZ₀ ξ U k ω‖ -
          2 * ⟪iteratedOneShotDir (fun j ↦ (A j).toEuclideanLin) B z₀ tildeZ₀ ξ U k ω,
            ξ k ω⟫| *
        (‖((B (k + 1))⁻¹ * linearChainProd A (k + 2)).toEuclideanLin (tildeZ₀ - z₀)‖ /
          ‖((B k)⁻¹ * linearChainProd A (k + 1)).toEuclideanLin (tildeZ₀ - z₀)‖) := by
  have hUk : U k ω ≤ 1 := hU k le_rfl
  have hne_k : (iteratedOneShotPair (fun j ↦ (A j).toEuclideanLin) B z₀ tildeZ₀ ξ U k ω).1 ≠
      (iteratedOneShotPair (fun j ↦ (A j).toEuclideanLin) B z₀ tildeZ₀ ξ U k ω).2 :=
    fun heq ↦ hne (iteratedOneShotPair_eq_of_le _ _ _ _ _ _ (Nat.le_succ k) heq)
  have hdir_k := iteratedOneShotDir_eq_of_ne A B hA hB z₀ tildeZ₀ ξ U
    (fun j hj ↦ hU j hj.le) hne_k
  have hE_succ := iteratedOneShotE_succ_eq_of_ne A B z₀ tildeZ₀ ξ U (hB k) hUk hne
  have hlin_dir :
      ((B (k + 1))⁻¹ * A (k + 1) * B k).toEuclideanLin
        (iteratedOneShotDir (fun j ↦ (A j).toEuclideanLin) B z₀ tildeZ₀ ξ U k ω) =
      (‖((B k)⁻¹ * linearChainProd A (k + 1)).toEuclideanLin (tildeZ₀ - z₀)‖)⁻¹ •
        ((B (k + 1))⁻¹ * linearChainProd A (k + 2)).toEuclideanLin (tildeZ₀ - z₀) := by
    rw [hdir_k, map_smul, ← toEuclideanLin_mul, stepMatrix_mul_chainProd (hB k)]
  rw [hlin_dir, smul_smul] at hE_succ
  rw [hE_succ, norm_smul, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), mul_assoc, div_eq_inv_mul]

end PreparatoryLemmas

/-! ### 3. Durmus--Moulines Reflection Integral (Section 5.2.1) -/

section DurmusMoulinesIntegral

private lemma continuous_stdNormalCDF_exact : Continuous stdNormalCDF :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_stdNormalCDF x).continuousAt

private lemma continuous_stdNormalPDF_exact : Continuous stdNormalPDF := by
  rw [show stdNormalPDF = fun x ↦ (√(2 * π))⁻¹ * Real.exp (-x ^ 2 / 2) from
    funext stdNormalPDF_eq]
  fun_prop

private lemma integrable_stdNormalPDF_exact : Integrable stdNormalPDF volume := by
  rw [show stdNormalPDF = ProbabilityTheory.gaussianPDFReal 0 1 from funext stdNormalPDF_def]
  exact ProbabilityTheory.integrable_gaussianPDFReal 0 1

private lemma stdNormalPDF_div_eq (t y : ℝ) :
    stdNormalPDF (t - y) / stdNormalPDF y = Real.exp (t * (y - t / 2)) := by
  rw [stdNormalPDF_eq, stdNormalPDF_eq,
    mul_div_mul_left _ _ (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity))),
    ← Real.exp_sub]
  congr 1; ring

private lemma integrable_stdNormalPDF_mul_bounded {g : ℝ → ℝ} (hg_m : Measurable g)
    {C : ℝ} (hg_b : ∀ y, ‖g y‖ ≤ C) :
    Integrable (fun y : ℝ ↦ stdNormalPDF y * g y) volume := by
  refine (integrable_stdNormalPDF_exact.const_mul (max C 0)).mono'
    ((continuous_stdNormalPDF_exact.measurable.mul hg_m).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg (stdNormalPDF_nonneg y), mul_comm]
  exact mul_le_mul_of_nonneg_right ((hg_b y).trans (le_max_left _ _)) (stdNormalPDF_nonneg y)

private lemma integral_stdNormalCDF_affine {a t : ℝ} (ha : 0 < a) :
    ∫ y : ℝ, stdNormalCDF ((t - 2 * y) / (2 * a)) ∂(gaussianReal 0 1) =
      stdNormalCDF (t / (2 * √(1 + a ^ 2))) := by
  set μ : Measure ℝ := gaussianReal 0 1
  let S' : Set (ℝ × ℝ) := {q : ℝ × ℝ | 2 * a * q.2 + 2 * q.1 ≤ t}
  have hS' : MeasurableSet S' := measurableSet_le (by fun_prop) measurable_const
  have hsec : ∀ y : ℝ, μ (Prod.mk y ⁻¹' S') =
      ENNReal.ofReal (stdNormalCDF ((t - 2 * y) / (2 * a))) := fun y ↦ by
    have hpre : Prod.mk y ⁻¹' S' = Set.Iic ((t - 2 * y) / (2 * a)) := by
      ext x
      simp only [S', mem_preimage, Set.mem_ofPred, mem_Iic,
        le_div_iff₀ (by positivity : 0 < 2 * a)]
      constructor <;> intro h <;> linarith
    rw [hpre, ← ENNReal.ofReal_toReal (measure_ne_top μ _), ← measureReal_def, ← cdf_eq_real,
      stdNormalCDF_def]
  have hcont_cdf : Continuous (fun y : ℝ ↦ stdNormalCDF ((t - 2 * y) / (2 * a))) :=
    continuous_stdNormalCDF_exact.comp (by fun_prop)
  have hint_cdf : Integrable (fun y : ℝ ↦ stdNormalCDF ((t - 2 * y) / (2 * a))) μ :=
    Integrable.of_bound hcont_cdf.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (stdNormalCDF_nonneg _)]; exact stdNormalCDF_le_one _)
  have h1 : ∫ y : ℝ, stdNormalCDF ((t - 2 * y) / (2 * a)) ∂μ = (μ.prod μ).real S' := by
    rw [measureReal_def, Measure.prod_apply hS']
    simp_rw [hsec]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_cdf
        (Filter.Eventually.of_forall fun y ↦ stdNormalCDF_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg fun y ↦ stdNormalCDF_nonneg _)]
  rw [h1]
  have hind : IndepFun (fun q : ℝ × ℝ ↦ 2 * a * q.2) (fun q : ℝ × ℝ ↦ 2 * q.1) (μ.prod μ) :=
    (indepFun_prod (μ := μ) (ν := μ) measurable_id measurable_id).symm.comp
      (by fun_prop : Measurable fun x : ℝ ↦ 2 * a * x)
      (by fun_prop : Measurable fun x : ℝ ↦ 2 * x)
  let v₁ : ℝ≥0 := ((2 * a) ^ 2).toNNReal
  let v₂ : ℝ≥0 := (4 : ℝ≥0)
  have hv₁_coe : (v₁ : ℝ) = (2 * a) ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
  have hX1 : HasLaw (fun q : ℝ × ℝ ↦ 2 * a * q.2) (gaussianReal 0 v₁) (μ.prod μ) := by
    refine ⟨(by fun_prop : Measurable _).aemeasurable, ?_⟩
    rw [show (fun q : ℝ × ℝ ↦ 2 * a * q.2) = (fun x ↦ 0 + (2 * a) * x) ∘ Prod.snd by
        ext q; simp,
      ← Measure.map_map (by fun_prop) measurable_snd]
    change Measure.map (fun x ↦ 0 + 2 * a * x) (Measure.snd (μ.prod μ)) = _
    rw [Measure.snd_prod]
    have hmap := TauCeti.Probability.gaussianReal_map_const_add_const_mul
      (m := (0 : ℝ)) (v := (1 : ℝ≥0)) (a := 0) (b := 2 * a)
    rw [show μ = gaussianReal 0 1 from rfl, hmap]
    congr 1
    · simp
    · ext; simp [hv₁_coe]
  have hX2 : HasLaw (fun q : ℝ × ℝ ↦ 2 * q.1) (gaussianReal 0 v₂) (μ.prod μ) := by
    refine ⟨(by fun_prop : Measurable _).aemeasurable, ?_⟩
    rw [show (fun q : ℝ × ℝ ↦ 2 * q.1) = (fun x ↦ 0 + 2 * x) ∘ Prod.fst by ext q; simp,
      ← Measure.map_map (by fun_prop) measurable_fst]
    change Measure.map (fun x ↦ 0 + 2 * x) (Measure.fst (μ.prod μ)) = _
    rw [Measure.fst_prod]
    have hmap := TauCeti.Probability.gaussianReal_map_const_add_const_mul
      (m := (0 : ℝ)) (v := (1 : ℝ≥0)) (a := 0) (b := 2)
    rw [show μ = gaussianReal 0 1 from rfl, hmap]
    congr 1
    · simp
    · ext; norm_num [v₂]
  have hsum := gaussianReal_add_gaussianReal_of_indepFun hind hX1 hX2
  set v : ℝ≥0 := v₁ + v₂
  have hv_coe : (v : ℝ) = 4 * (1 + a ^ 2) := by
    change (v₁ : ℝ) + (v₂ : ℝ) = 4 * (1 + a ^ 2)
    rw [hv₁_coe]; norm_num [v₂]; ring
  have hv_ne : v ≠ 0 := by
    intro h0; have : (v : ℝ) = 0 := by rw [h0]; rfl
    rw [hv_coe] at this; nlinarith [sq_nonneg a]
  have hS'_eq : S' = ((fun q : ℝ × ℝ ↦ 2 * a * q.2) + fun q : ℝ × ℝ ↦ 2 * q.1) ⁻¹' Set.Iic t := rfl
  have hmeas_sum : Measurable ((fun q : ℝ × ℝ ↦ 2 * a * q.2) + fun q : ℝ × ℝ ↦ 2 * q.1) := by
    fun_prop
  rw [hS'_eq, measureReal_def, ← Measure.map_apply hmeas_sum measurableSet_Iic, hsum,
    ← measureReal_def, ← cdf_eq_real, add_zero,
    TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv_ne, sub_zero, stdNormalCDF_def,
    hv_coe, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]

/-- Durmus--Moulines Gaussian reflection integral identity: for all $a > 0$ and $t \ge 0$,
$$\int_{-\infty}^{\infty} \varphi(y)
\left(1 - \min\!\left(1, \frac{\varphi(t - y)}{\varphi(y)}\right)\right)
\left(2\Phi\!\left(\frac{|t - 2y|}{2a}\right) - 1\right) dy
= 2\Phi\!\left(\frac{t}{2\sqrt{1 + a^2}}\right) - 1.$$ -/
theorem durmusMoulines_integral {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    ∫ y : ℝ, stdNormalPDF y * (1 - min 1 (stdNormalPDF (t - y) / stdNormalPDF y)) *
        (2 * stdNormalCDF (|t - 2 * y| / (2 * a)) - 1) =
      2 * stdNormalCDF (t / (2 * √(1 + a ^ 2))) - 1 := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp_rw [zero_sub, stdNormalPDF_neg, div_self (stdNormalPDF_pos _).ne', min_self, sub_self,
      mul_zero, zero_mul]
    simp
  let f : ℝ → ℝ := fun y ↦
    stdNormalPDF y * (1 - min 1 (stdNormalPDF (t - y) / stdNormalPDF y)) *
      (2 * stdNormalCDF (|t - 2 * y| / (2 * a)) - 1)
  let h : ℝ → ℝ := fun y ↦ 2 * stdNormalCDF ((t - 2 * y) / (2 * a)) - 1
  have hcont_h : Continuous h :=
    (continuous_const.mul (continuous_stdNormalCDF_exact.comp (by fun_prop))).sub continuous_const
  have hbnd_h : ∀ y : ℝ, ‖h y‖ ≤ 1 := fun y ↦ by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [stdNormalCDF_nonneg ((t - 2 * y) / (2 * a))],
      by linarith [stdNormalCDF_le_one ((t - 2 * y) / (2 * a))]⟩
  have h_int1 : Integrable (fun y : ℝ ↦ stdNormalPDF y * h y) volume :=
    integrable_stdNormalPDF_mul_bounded hcont_h.measurable hbnd_h
  have h_int2 : Integrable (fun y : ℝ ↦ stdNormalPDF (t - y) * h y) volume := by
    have hpdf_sub : Integrable (fun y : ℝ ↦ stdNormalPDF (t - y)) volume :=
      integrable_stdNormalPDF_exact.comp_sub_left t
    refine hpdf_sub.mono'
      (((continuous_stdNormalPDF_exact.comp (continuous_const.sub continuous_id)).mul
        hcont_h).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (stdNormalPDF_nonneg _)]
    calc stdNormalPDF (t - y) * ‖h y‖
        ≤ stdNormalPDF (t - y) * 1 := mul_le_mul_of_nonneg_left (hbnd_h y) (stdNormalPDF_nonneg _)
      _ = stdNormalPDF (t - y) := mul_one _
  have hf_int : Integrable f volume := by
    have hf_eq : f = fun y ↦ stdNormalPDF y *
        ((1 - min 1 (stdNormalPDF (t - y) / stdNormalPDF y)) *
          (2 * stdNormalCDF (|t - 2 * y| / (2 * a)) - 1)) :=
      funext fun y ↦ mul_assoc _ _ _
    rw [hf_eq]
    refine integrable_stdNormalPDF_mul_bounded
      (by
        have h1 : Continuous fun y ↦ 1 - min 1 (stdNormalPDF (t - y) / stdNormalPDF y) :=
          continuous_const.sub (continuous_const.min
            ((continuous_stdNormalPDF_exact.comp (continuous_const.sub continuous_id)).div
              continuous_stdNormalPDF_exact fun y ↦ (stdNormalPDF_pos y).ne'))
        have h2 : Continuous fun y ↦ 2 * stdNormalCDF (|t - 2 * y| / (2 * a)) - 1 :=
          (continuous_const.mul (continuous_stdNormalCDF_exact.comp (by fun_prop))).sub
            continuous_const
        exact (h1.mul h2).measurable)
      (C := 1) fun y ↦ ?_
    have h1 : 0 ≤ 1 - min 1 (stdNormalPDF (t - y) / stdNormalPDF y) :=
      sub_nonneg.mpr (min_le_left _ _)
    have h1' : 1 - min 1 (stdNormalPDF (t - y) / stdNormalPDF y) ≤ 1 := by
      have hmin0 : 0 ≤ min 1 (stdNormalPDF (t - y) / stdNormalPDF y) :=
        le_min zero_le_one (div_nonneg (stdNormalPDF_nonneg (t - y)) (stdNormalPDF_nonneg y))
      linarith
    have h2 : |2 * stdNormalCDF (|t - 2 * y| / (2 * a)) - 1| ≤ 1 := abs_le.mpr
      ⟨by linarith [stdNormalCDF_nonneg (|t - 2 * y| / (2 * a))],
        by linarith [stdNormalCDF_le_one (|t - 2 * y| / (2 * a))]⟩
    rw [norm_mul, Real.norm_of_nonneg h1, Real.norm_eq_abs]
    calc (1 - min 1 (stdNormalPDF (t - y) / stdNormalPDF y)) *
          |2 * stdNormalCDF (|t - 2 * y| / (2 * a)) - 1|
        ≤ 1 * 1 := mul_le_mul h1' h2 (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have h_on_Iic : ∀ y ∈ Set.Iic (t / 2),
      f y = stdNormalPDF y * h y - stdNormalPDF (t - y) * h y := by
    intro y hy
    have hratio : stdNormalPDF (t - y) / stdNormalPDF y ≤ 1 := by
      rw [stdNormalPDF_div_eq, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonneg_of_nonpos ht_pos.le (sub_nonpos.mpr hy)
    have habs : |t - 2 * y| = t - 2 * y := abs_of_nonneg (by linarith [mem_Iic.mp hy])
    dsimp only [f, h]
    rw [min_eq_right hratio, habs]
    have hne : stdNormalPDF y ≠ 0 := (stdNormalPDF_pos y).ne'
    field_simp [hne]
  have h_on_compl : ∀ y ∈ (Set.Iic (t / 2))ᶜ, f y = 0 := by
    intro y hy
    have hgt : t / 2 < y := lt_of_not_ge hy
    have hratio : 1 ≤ stdNormalPDF (t - y) / stdNormalPDF y := by
      rw [stdNormalPDF_div_eq, Real.one_le_exp_iff]
      exact mul_nonneg ht_pos.le (sub_nonneg.mpr hgt.le)
    dsimp only [f]
    rw [min_eq_left hratio, sub_self, mul_zero, zero_mul]
  have hsub_int :
      ∫ y in Set.Iic (t / 2), stdNormalPDF (t - y) * h y =
        -∫ u in (Set.Iic (t / 2))ᶜ, stdNormalPDF u * h u := by
    have hmp : MeasurePreserving (fun u : ℝ ↦ t - u) volume volume :=
      Measure.measurePreserving_sub_left volume t
    have hpre : (fun u : ℝ ↦ t - u) ⁻¹' Set.Iic (t / 2) = Set.Ici (t / 2) := by
      ext u; simp only [mem_preimage, mem_Iic, mem_Ici]; constructor <;> intro hu <;> linarith
    have hchg := hmp.setIntegral_preimage_emb (measurableEmbedding_subLeft t)
      (fun y ↦ stdNormalPDF (t - y) * h y) (Set.Iic (t / 2))
    rw [hpre] at hchg
    rw [← hchg, show (Set.Iic (t / 2))ᶜ = Set.Ioi (t / 2) from compl_Iic,
      setIntegral_congr_set Ioi_ae_eq_Ici, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ici fun u _ ↦ ?_
    dsimp only [h]
    have hneg : (t - 2 * (t - u)) / (2 * a) = -((t - 2 * u) / (2 * a)) := by ring
    rw [sub_sub_cancel, hneg, stdNormalCDF_neg]; ring
  have hfull : ∫ y : ℝ, f y = ∫ y : ℝ, stdNormalPDF y * h y := by
    rw [← integral_add_compl measurableSet_Iic hf_int,
      setIntegral_congr_fun measurableSet_Iic h_on_Iic,
      setIntegral_congr_fun measurableSet_Iic.compl h_on_compl, integral_zero, add_zero,
      integral_sub h_int1.integrableOn h_int2.integrableOn, hsub_int, sub_neg_eq_add,
      integral_add_compl measurableSet_Iic h_int1]
  have hgauss : ∫ y : ℝ, stdNormalPDF y * h y = ∫ y : ℝ, h y ∂(gaussianReal 0 1) := by
    rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul (μ := 0) (v := 1) one_ne_zero]
    simp only [smul_eq_mul, stdNormalPDF_def]
  have hh_int : Integrable (fun y : ℝ ↦ stdNormalCDF ((t - 2 * y) / (2 * a))) (gaussianReal 0 1) :=
    Integrable.of_bound
      (continuous_stdNormalCDF_exact.comp (by fun_prop)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (stdNormalCDF_nonneg _)]; exact stdNormalCDF_le_one _)
  rw [show (∫ y : ℝ, stdNormalPDF y * (1 - min 1 (stdNormalPDF (t - y) / stdNormalPDF y)) *
        (2 * stdNormalCDF (|t - 2 * y| / (2 * a)) - 1)) = ∫ y : ℝ, f y from rfl,
    hfull, hgauss]
  change ∫ y : ℝ, (2 * stdNormalCDF ((t - 2 * y) / (2 * a)) - 1) ∂(gaussianReal 0 1) = _
  rw [integral_sub (hh_int.const_mul 2) (integrable_const (1 : ℝ)), integral_const_mul,
    integral_const, probReal_univ, one_smul, integral_stdNormalCDF_affine ha]

end DurmusMoulinesIntegral

/-! ### 4. Exact Non-Meeting Probability (Section 5.2.2) -/

section ExactMeetingProbability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma measurable_toEuclideanLin (M : Matrix ι ι ℝ) :
    Measurable M.toEuclideanLin :=
  (LinearMap.continuous_of_finiteDimensional M.toEuclideanLin).measurable

private lemma measurable_reflectionStep {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf : Measurable f) (B : Matrix ι ι ℝ) :
    Measurable (fun p : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × (EuclideanSpace ℝ ι × ℝ) ↦
      reflectionCouplingPair (f p.1.1) (f p.1.2) B p.2.1 p.2.2) :=
  (measurable_reflectionCouplingPair B).comp ((hf.prodMap hf).prodMap measurable_id)

private def iteratedFin (h : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (B : ℕ → Matrix ι ι ℝ) (z₀ tildeZ₀ : EuclideanSpace ℝ ι) :
    (k : ℕ) → (Fin k → EuclideanSpace ℝ ι × ℝ) → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι
  | 0, _ => (z₀, tildeZ₀)
  | k + 1, w =>
      let prev := iteratedFin h B z₀ tildeZ₀ k (fun i ↦ w i.castSucc)
      reflectionCouplingPair (h k prev.1) (h k prev.2) (B k)
        (w (Fin.last k)).1 (w (Fin.last k)).2

private lemma iteratedFin_eq (h : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (B : ℕ → Matrix ι ι ℝ) (z₀ tildeZ₀ : EuclideanSpace ℝ ι)
    (k : ℕ) (ω : CanonicalOneShotSpace ι) :
    iteratedFin h B z₀ tildeZ₀ k (fun i ↦ ω i) =
      iteratedOneShotPair h B z₀ tildeZ₀
        (canonicalOneShotNoise ι) (canonicalOneShotUniform ι) k ω := by
  induction k with
  | zero => rw [iteratedFin, iteratedOneShotPair_zero]
  | succ k ih =>
    rw [iteratedFin, iteratedOneShotPair_succ, canonicalOneShotNoise_apply,
      canonicalOneShotUniform_apply]
    simpa only [Fin.val_castSucc, Fin.val_last] using congrArg
      (fun prev : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        reflectionCouplingPair (h k prev.1) (h k prev.2) (B k) (ω k).1 (ω k).2) ih

private lemma measurable_iteratedFin {h : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hh : ∀ j, Measurable (h j)) (B : ℕ → Matrix ι ι ℝ)
    (z₀ tildeZ₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    Measurable (iteratedFin h B z₀ tildeZ₀ k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    exact (measurable_reflectionStep (hh k) (B k)).comp
      ((ih.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc)).prodMk
        (measurable_pi_apply (Fin.last k)))

private lemma measurable_canonicalLinearPair (A B : ℕ → Matrix ι ι ℝ)
    (z₀ tildeZ₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    Measurable (iteratedOneShotPair (fun j ↦ (A j).toEuclideanLin) B z₀ tildeZ₀
      (canonicalOneShotNoise ι) (canonicalOneShotUniform ι) k) := by
  rw [show iteratedOneShotPair (fun j ↦ (A j).toEuclideanLin) B z₀ tildeZ₀
        (canonicalOneShotNoise ι) (canonicalOneShotUniform ι) k =
      fun ω ↦ iteratedFin (fun j ↦ (A j).toEuclideanLin) B z₀ tildeZ₀ k (fun i ↦ ω i) from
    funext fun ω ↦ (iteratedFin_eq (fun j ↦ (A j).toEuclideanLin) B z₀ tildeZ₀ k ω).symm]
  exact (measurable_iteratedFin (fun j ↦ measurable_toEuclideanLin (A j)) B z₀ tildeZ₀ k).comp
    (measurable_pi_iff.mpr fun (i : Fin k) ↦ measurable_pi_apply i.1)

private lemma linearPair_comp_canonical {Ω : Type*} (A B : ℕ → Matrix ι ι ℝ)
    (z₀ tildeZ₀ : EuclideanSpace ℝ ι) (ξ : ℕ → Ω → EuclideanSpace ℝ ι) (U : ℕ → Ω → ℝ)
    (k : ℕ) (ω : Ω) :
    iteratedOneShotPair (fun j ↦ (A j).toEuclideanLin) B z₀ tildeZ₀ ξ U k ω =
      iteratedOneShotPair (fun j ↦ (A j).toEuclideanLin) B z₀ tildeZ₀
        (canonicalOneShotNoise ι) (canonicalOneShotUniform ι) k (fun j ↦ (ξ j ω, U j ω)) := by
  induction k with
  | zero => rw [iteratedOneShotPair_zero, iteratedOneShotPair_zero]
  | succ k ih =>
    rw [iteratedOneShotPair_succ, iteratedOneShotPair_succ, ih,
      canonicalOneShotNoise_apply, canonicalOneShotUniform_apply]

omit [DecidableEq ι] in
private lemma integral_indep_step_canonical (k : ℕ)
    {G : (Fin k → EuclideanSpace ℝ ι × ℝ) × (EuclideanSpace ℝ ι × ℝ) → ℝ}
    (hG_m : Measurable G) {C : ℝ} (hG_b : ∀ p, ‖G p‖ ≤ C) :
    ∫ ω : CanonicalOneShotSpace ι, G (fun i : Fin k ↦ ω i, ω k) ∂canonicalOneShotMeasure ι =
      ∫ ω : CanonicalOneShotSpace ι,
        (∫ q : EuclideanSpace ℝ ι × ℝ, G (fun i : Fin k ↦ ω i, q)
          ∂((stdGaussian (EuclideanSpace ℝ ι)).prod (uniformMeasure 0 1)))
        ∂canonicalOneShotMeasure ι := by
  let Q := canonicalOneShotMeasure ι
  let ν := (stdGaussian (EuclideanSpace ℝ ι)).prod (uniformMeasure 0 1)
  let Y : CanonicalOneShotSpace ι → Fin k → EuclideanSpace ℝ ι × ℝ := fun ω i ↦ ω i
  let W : CanonicalOneShotSpace ι → EuclideanSpace ℝ ι × ℝ := fun ω ↦ ω k
  have hY : Measurable Y := measurable_pi_iff.mpr fun (i : Fin k) ↦ measurable_pi_apply i.1
  have hW : HasLaw W ν Q :=
    ⟨(measurable_pi_apply k).aemeasurable, by
      rw [show Q = canonicalOneShotMeasure ι from rfl, canonicalOneShotMeasure_def]
      exact Measure.infinitePi_map_eval _ k⟩
  have hind : IndepFun Y W Q := by
    rw [show Q = canonicalOneShotMeasure ι from rfl, canonicalOneShotMeasure_def]
    exact (TauCeti.Probability.iIndepFun_eval_infinitePi _).indepFun_prefix
      (fun i ↦ measurable_pi_apply i) k
  have hYW := hind.hasLaw_prod ⟨hY.aemeasurable, rfl⟩ hW
  have hG_int : Integrable G ((Q.map Y).prod ν) :=
    Integrable.of_bound hG_m.aestronglyMeasurable C (Filter.Eventually.of_forall hG_b)
  have hG_sm : StronglyMeasurable (Function.uncurry fun y q ↦ G (y, q)) := hG_m.stronglyMeasurable
  have hinner_m : Measurable (fun y ↦ ∫ q, G (y, q) ∂ν) :=
    hG_sm.integral_prod_right.measurable
  calc ∫ ω, G (Y ω, W ω) ∂Q
      = ∫ p, G p ∂(Q.map fun ω ↦ (Y ω, W ω)) :=
        (integral_map (hY.prodMk (measurable_pi_apply k)).aemeasurable
          (by rw [hYW.map_eq]; exact hG_m.aestronglyMeasurable)).symm
    _ = ∫ p, G p ∂((Q.map Y).prod ν) := by rw [hYW.map_eq]
    _ = ∫ y, (∫ q, G (y, q) ∂ν) ∂(Q.map Y) := integral_prod G hG_int
    _ = ∫ ω, (∫ q, G (Y ω, q) ∂ν) ∂Q :=
        integral_map hY.aemeasurable hinner_m.aestronglyMeasurable

private lemma inner_step_eval_canonical (A B : ℕ → Matrix ι ι ℝ)
    (hA : ∀ j, IsUnit (A j).det) (hB : ∀ j, IsUnit (B j).det)
    {z₀ tildeZ₀ : EuclideanSpace ℝ ι} (hz : z₀ ≠ tildeZ₀) {k n : ℕ} (hkn : k + 1 < n)
    (ω : CanonicalOneShotSpace ι)
    (hU : ∀ j < k, canonicalOneShotUniform ι j ω ≤ 1) :
    let ZC := iteratedOneShotPair (fun j ↦ (A j).toEuclideanLin) B z₀ tildeZ₀
      (canonicalOneShotNoise ι) (canonicalOneShotUniform ι)
    let EC := iteratedOneShotE (fun j ↦ (A j).toEuclideanLin) B z₀ tildeZ₀
      (canonicalOneShotNoise ι) (canonicalOneShotUniform ι)
    let x1 := iteratedOneShotXi A B (tildeZ₀ - z₀) (k + 1) n
    let x0 := iteratedOneShotXi A B (tildeZ₀ - z₀) k n
    let fNext : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) → (EuclideanSpace ℝ ι × ℝ) → ℝ :=
      fun prev q ↦
        let next := reflectionCouplingPair ((A k).toEuclideanLin prev.1)
          ((A k).toEuclideanLin prev.2) (B k) q.1 q.2
        2 * stdNormalCDF (‖reflectionCouplingE ((A (k + 1)).toEuclideanLin next.1)
          ((A (k + 1)).toEuclideanLin next.2) (B (k + 1))‖ / (2 * √x1)) - 1
    ∫ q : EuclideanSpace ℝ ι × ℝ, fNext (ZC k ω) q
        ∂((stdGaussian (EuclideanSpace ℝ ι)).prod (uniformMeasure 0 1)) =
      2 * stdNormalCDF (‖EC k ω‖ / (2 * √x0)) - 1 := by
  intro ZC EC x1 x0 fNext
  set prev := ZC k ω
  set E := EC k ω
  set e := iteratedOneShotDir (fun j ↦ (A j).toEuclideanLin) B z₀ tildeZ₀
    (canonicalOneShotNoise ι) (canonicalOneShotUniform ι) k ω
  have hE_eq : reflectionCouplingE ((A k).toEuclideanLin prev.1)
      ((A k).toEuclideanLin prev.2) (B k) = E :=
    (iteratedOneShotE_def _ _ _ _ _ _ _ _).symm
  have he_def : reflectionCouplingDir E = e :=
    (iteratedOneShotDir_def _ _ _ _ _ _ _ _).symm
  have hΔ : tildeZ₀ - z₀ ≠ 0 := sub_ne_zero.mpr hz.symm
  have hx1_pos : 0 < x1 := iteratedOneShotXi_pos hA hB hΔ hkn
  have hv_k_pos : 0 < ‖((B k)⁻¹ * linearChainProd A (k + 1)).toEuclideanLin (tildeZ₀ - z₀)‖ :=
    norm_stepVec_pos hA hB hΔ k
  have hv_k1_pos :
      0 < ‖((B (k + 1))⁻¹ * linearChainProd A (k + 2)).toEuclideanLin (tildeZ₀ - z₀)‖ :=
    norm_stepVec_pos hA hB hΔ (k + 1)
  by_cases heq : prev.1 = prev.2
  · have hE0 : E = 0 := by rw [← hE_eq, heq, reflectionCouplingE_self]
    have hzero : ∀ q : EuclideanSpace ℝ ι × ℝ, fNext prev q = 0 := fun q ↦ by
      dsimp only [fNext]
      rw [heq, reflectionCouplingPair_self, reflectionCouplingE_self, norm_zero, zero_div,
        stdNormalCDF_zero]; ring
    simp_rw [hzero]
    rw [integral_zero, hE0, norm_zero, zero_div, stdNormalCDF_zero]; ring
  · have hE_ne : E ≠ 0 :=
      (iteratedOneShotE_ne_zero_iff A B z₀ tildeZ₀ (canonicalOneShotNoise ι)
        (canonicalOneShotUniform ι) (hA k) (hB k) ω).mpr heq
    have he_norm : ‖e‖ = 1 := by
      rw [← he_def]; exact norm_reflectionCouplingDir_of_ne_zero hE_ne
    have he_eq : e = (‖((B k)⁻¹ * linearChainProd A (k + 1)).toEuclideanLin (tildeZ₀ - z₀)‖)⁻¹ •
        ((B k)⁻¹ * linearChainProd A (k + 1)).toEuclideanLin (tildeZ₀ - z₀) :=
      iteratedOneShotDir_eq_of_ne A B hA hB z₀ tildeZ₀ (canonicalOneShotNoise ι)
        (canonicalOneShotUniform ι) hU heq
    set a : ℝ :=
      (‖((B k)⁻¹ * linearChainProd A (k + 1)).toEuclideanLin (tildeZ₀ - z₀)‖ /
        ‖((B (k + 1))⁻¹ * linearChainProd A (k + 2)).toEuclideanLin (tildeZ₀ - z₀)‖) * √x1
    have ha_pos : 0 < a := mul_pos (div_pos hv_k_pos hv_k1_pos) (Real.sqrt_pos.mpr hx1_pos)
    have ha_sq : 1 + a ^ 2 = x0 := by
      have hsq := iteratedOneShotXi_succ_eq hA hB hΔ hkn
      rw [show x0 = iteratedOneShotXi A B (tildeZ₀ - z₀) k n from rfl, ← hsq]
      dsimp only [a]; rw [mul_pow, div_pow, Real.sq_sqrt hx1_pos.le]
    let g : EuclideanSpace ℝ ι × ℝ → ℝ := fun q ↦
      (Set.Ioi (reflectionCouplingProb E q.1)).indicator
        (fun _ ↦ 2 * stdNormalCDF (|‖E‖ - 2 * ⟪e, q.1⟫| / (2 * a)) - 1) q.2
    have hfg_eq : ∀ q : EuclideanSpace ℝ ι × ℝ, fNext prev q = g q := fun q ↦ by
      by_cases hle : q.2 ≤ reflectionCouplingProb E q.1
      · have hle' : q.2 ≤ reflectionCouplingProb
            (reflectionCouplingE ((A k).toEuclideanLin prev.1)
              ((A k).toEuclideanLin prev.2) (B k)) q.1 := by rwa [hE_eq]
        have heq' := reflectionCouplingPair_eq_of_le (hB k) (ξ := q.1) (u := q.2) hle'
        dsimp only [fNext, g]
        rw [heq', reflectionCouplingE_self, norm_zero, zero_div, stdNormalCDF_zero,
          indicator_of_notMem (not_lt.mpr hle)]; ring
      · have hlt : reflectionCouplingProb E q.1 < q.2 := lt_of_not_ge hle
        have hBE : (B k).toEuclideanLin E =
            (A k).toEuclideanLin prev.2 - (A k).toEuclideanLin prev.1 := by
          rw [← hE_eq, reflectionCouplingE_def, mul_nonsing_inv_toEuclideanLin (hB k)]
        have hsub : (reflectionCouplingPair ((A k).toEuclideanLin prev.1)
              ((A k).toEuclideanLin prev.2) (B k) q.1 q.2).2 -
            (reflectionCouplingPair ((A k).toEuclideanLin prev.1)
              ((A k).toEuclideanLin prev.2) (B k) q.1 q.2).1 =
            (‖E‖ - 2 * ⟪e, q.1⟫) • (B k).toEuclideanLin e := by
          simp only [reflectionCouplingPair_fst, reflectionCouplingPair_snd]
          rw [hE_eq, reflectionCouplingNoise_of_lt hlt, he_def, map_sub, map_smul, sub_smul]
          have hnormE : (B k).toEuclideanLin (‖E‖ • e) = (B k).toEuclideanLin E := by
            rw [← he_def, norm_smul_reflectionCouplingDir]
          rw [← map_smul (B k).toEuclideanLin ‖E‖, hnormE, hBE]; abel
        have hEnext : reflectionCouplingE
              ((A (k + 1)).toEuclideanLin (reflectionCouplingPair ((A k).toEuclideanLin prev.1)
                ((A k).toEuclideanLin prev.2) (B k) q.1 q.2).1)
              ((A (k + 1)).toEuclideanLin (reflectionCouplingPair ((A k).toEuclideanLin prev.1)
                ((A k).toEuclideanLin prev.2) (B k) q.1 q.2).2) (B (k + 1)) =
            ((‖E‖ - 2 * ⟪e, q.1⟫) *
                ‖((B k)⁻¹ * linearChainProd A (k + 1)).toEuclideanLin (tildeZ₀ - z₀)‖⁻¹) •
              ((B (k + 1))⁻¹ * linearChainProd A (k + 2)).toEuclideanLin (tildeZ₀ - z₀) := by
          rw [reflectionCouplingE_def, ← map_sub, hsub, map_smul, map_smul,
            ← toEuclideanLin_mul, ← toEuclideanLin_mul]
          have hlin_e : ((B (k + 1))⁻¹ * A (k + 1) * B k).toEuclideanLin e =
              ‖((B k)⁻¹ * linearChainProd A (k + 1)).toEuclideanLin (tildeZ₀ - z₀)‖⁻¹ •
                ((B (k + 1))⁻¹ * linearChainProd A (k + 2)).toEuclideanLin (tildeZ₀ - z₀) := by
            rw [he_eq, map_smul, ← toEuclideanLin_mul, stepMatrix_mul_chainProd (hB k)]
          rw [hlin_e, smul_smul]
        have hnorm_eq : ‖reflectionCouplingE
              ((A (k + 1)).toEuclideanLin (reflectionCouplingPair ((A k).toEuclideanLin prev.1)
                ((A k).toEuclideanLin prev.2) (B k) q.1 q.2).1)
              ((A (k + 1)).toEuclideanLin (reflectionCouplingPair ((A k).toEuclideanLin prev.1)
                ((A k).toEuclideanLin prev.2) (B k) q.1 q.2).2) (B (k + 1))‖ / (2 * √x1) =
            |‖E‖ - 2 * ⟪e, q.1⟫| / (2 * a) := by
          rw [hEnext, norm_smul, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
          dsimp only [a]
          field_simp [hv_k_pos.ne', hv_k1_pos.ne', (Real.sqrt_pos.mpr hx1_pos).ne']
        dsimp only [fNext, g]
        rw [indicator_of_mem hlt, hnorm_eq]
    have hg_meas : Measurable g := by
      have hprob_cont : Continuous (fun q : EuclideanSpace ℝ ι × ℝ ↦
          reflectionCouplingProb E q.1) := by
        rw [show (fun q : EuclideanSpace ℝ ι × ℝ ↦ reflectionCouplingProb E q.1) =
            fun q ↦ Real.exp (-‖E‖ ^ 2 / 2 + ⟪E, q.1⟫) from
          funext fun q ↦ reflectionCouplingProb_def E q.1]
        exact Real.continuous_exp.comp
          (continuous_const.add (continuous_const.inner continuous_fst))
      have hset : MeasurableSet {q : EuclideanSpace ℝ ι × ℝ | reflectionCouplingProb E q.1 < q.2} :=
        (isOpen_lt hprob_cont continuous_snd).measurableSet
      have hinner_cont : Continuous (fun q : EuclideanSpace ℝ ι × ℝ ↦
          |‖E‖ - 2 * ⟪e, q.1⟫| / (2 * a)) :=
        ((continuous_const.sub (continuous_const.mul
          (continuous_const.inner continuous_fst))).abs).div_const (2 * a)
      have hval : Measurable (fun q : EuclideanSpace ℝ ι × ℝ ↦
          2 * stdNormalCDF (|‖E‖ - 2 * ⟪e, q.1⟫| / (2 * a)) - 1) :=
        ((continuous_const.mul (continuous_stdNormalCDF_exact.comp hinner_cont)).sub
          continuous_const).measurable
      rw [show g = {q : EuclideanSpace ℝ ι × ℝ | reflectionCouplingProb E q.1 < q.2}.indicator
          (fun q ↦ 2 * stdNormalCDF (|‖E‖ - 2 * ⟪e, q.1⟫| / (2 * a)) - 1) by
        ext q; by_cases h : reflectionCouplingProb E q.1 < q.2 <;> simp [g, h]]
      exact hval.indicator hset
    have hg_int : Integrable g ((stdGaussian (EuclideanSpace ℝ ι)).prod (uniformMeasure 0 1)) :=
      Integrable.of_bound hg_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun q ↦ by
        dsimp only [g]
        by_cases h : reflectionCouplingProb E q.1 < q.2
        · rw [indicator_of_mem h, Real.norm_of_nonneg
            (two_mul_stdNormalCDF_sub_one_nonneg (div_nonneg (abs_nonneg _) (by positivity)))]
          exact two_mul_stdNormalCDF_sub_one_le_one _
        · rw [indicator_of_notMem h, norm_zero]; exact zero_le_one)
    simp_rw [hfg_eq]
    rw [integral_prod g hg_int]
    have hinner_u : ∀ ξ : EuclideanSpace ℝ ι,
        ∫ u : ℝ, g (ξ, u) ∂(uniformMeasure 0 1) =
          (1 - min 1 (stdNormalPDF (‖E‖ - ⟪e, ξ⟫) / stdNormalPDF ⟪e, ξ⟫)) *
            (2 * stdNormalCDF (|‖E‖ - 2 * ⟪e, ξ⟫| / (2 * a)) - 1) := fun ξ ↦ by
      dsimp only [g]
      rw [integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul,
        uniformMeasure_zero_one_real_Ioi (reflectionCouplingProb_pos E ξ).le,
        reflectionCouplingProb_eq_div_stdNormalPDF E ξ, he_def]
    simp_rw [hinner_u]
    let H : ℝ → ℝ := fun y ↦
      (1 - min 1 (stdNormalPDF (‖E‖ - y) / stdNormalPDF y)) *
        (2 * stdNormalCDF (|‖E‖ - 2 * y| / (2 * a)) - 1)
    have hH_cont : Continuous H := by
      have h1 : Continuous fun y ↦ 1 - min 1 (stdNormalPDF (‖E‖ - y) / stdNormalPDF y) :=
        continuous_const.sub (continuous_const.min
          ((continuous_stdNormalPDF_exact.comp (continuous_const.sub continuous_id)).div
            continuous_stdNormalPDF_exact fun y ↦ (stdNormalPDF_pos y).ne'))
      have h2 : Continuous fun y ↦ 2 * stdNormalCDF (|‖E‖ - 2 * y| / (2 * a)) - 1 :=
        (continuous_const.mul (continuous_stdNormalCDF_exact.comp
          (((continuous_const.sub (continuous_const.mul continuous_id)).abs).div_const
            (2 * a)))).sub continuous_const
      exact h1.mul h2
    have hproj : (stdGaussian (EuclideanSpace ℝ ι)).map (fun ξ : EuclideanSpace ℝ ι ↦ ⟪e, ξ⟫) =
        gaussianReal 0 1 := by
      rw [← multivariateGaussian_zero_one]
      have h := TauCeti.Probability.map_inner_multivariateGaussian
        (0 : EuclideanSpace ℝ ι) e Matrix.PosSemidef.one
      have hvar : (⟪e, (1 : Matrix ι ι ℝ).toEuclideanLin e⟫).toNNReal = 1 := by
        ext; simp [he_norm]
      rwa [inner_zero_right, hvar] at h
    calc ∫ ξ : EuclideanSpace ℝ ι, H ⟪e, ξ⟫ ∂(stdGaussian (EuclideanSpace ℝ ι))
        = ∫ y : ℝ, H y ∂((stdGaussian (EuclideanSpace ℝ ι)).map fun ξ ↦ ⟪e, ξ⟫) :=
          (integral_map (continuous_const.inner continuous_id).measurable.aemeasurable
            hH_cont.aestronglyMeasurable).symm
      _ = ∫ y : ℝ, H y ∂(gaussianReal 0 1) := by rw [hproj]
      _ = ∫ y : ℝ, stdNormalPDF y * (1 - min 1 (stdNormalPDF (‖E‖ - y) / stdNormalPDF y)) *
            (2 * stdNormalCDF (|‖E‖ - 2 * y| / (2 * a)) - 1) := by
          rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul
            (μ := 0) (v := 1) one_ne_zero]
          refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
          simp only [H, smul_eq_mul, stdNormalPDF_def, mul_assoc]
      _ = 2 * stdNormalCDF (‖E‖ / (2 * √(1 + a ^ 2))) - 1 :=
          durmusMoulines_integral ha_pos (norm_nonneg E)
      _ = 2 * stdNormalCDF (‖E‖ / (2 * √x0)) - 1 := by rw [ha_sq]

private lemma measurable_stepIntegrand {h : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hh : ∀ j, Measurable (h j)) (B : ℕ → Matrix ι ι ℝ) (z₀ tildeZ₀ : EuclideanSpace ℝ ι)
    (k : ℕ) (c : ℝ) :
    Measurable (fun p : (Fin k → EuclideanSpace ℝ ι × ℝ) × (EuclideanSpace ℝ ι × ℝ) ↦
      let prev := iteratedFin h B z₀ tildeZ₀ k p.1
      let next := reflectionCouplingPair (h k prev.1) (h k prev.2) (B k) p.2.1 p.2.2
      2 * stdNormalCDF (‖reflectionCouplingE (h (k + 1) next.1)
        (h (k + 1) next.2) (B (k + 1))‖ / c) - 1) := by
  have hnext : Measurable (fun p : (Fin k → EuclideanSpace ℝ ι × ℝ) ×
      (EuclideanSpace ℝ ι × ℝ) ↦
      let prev := iteratedFin h B z₀ tildeZ₀ k p.1
      reflectionCouplingPair (h k prev.1) (h k prev.2) (B k) p.2.1 p.2.2) :=
    (measurable_reflectionStep (hh k) (B k)).comp
      (((measurable_iteratedFin hh B z₀ tildeZ₀ k).comp measurable_fst).prodMk measurable_snd)
  have hE_m : Measurable (fun p : (Fin k → EuclideanSpace ℝ ι × ℝ) ×
      (EuclideanSpace ℝ ι × ℝ) ↦
      let prev := iteratedFin h B z₀ tildeZ₀ k p.1
      let next := reflectionCouplingPair (h k prev.1) (h k prev.2) (B k) p.2.1 p.2.2
      reflectionCouplingE (h (k + 1) next.1) (h (k + 1) next.2) (B (k + 1))) :=
    (measurable_reflectionCouplingE (B (k + 1))).comp
      (((hh (k + 1)).prodMap (hh (k + 1))).comp hnext)
  exact ((continuous_const.mul (continuous_stdNormalCDF_exact.comp
    (continuous_norm.div_const c))).sub continuous_const).measurable.comp hE_m

private lemma canonical_backward_induction (A B : ℕ → Matrix ι ι ℝ)
    (hA : ∀ j, IsUnit (A j).det) (hB : ∀ j, IsUnit (B j).det)
    {z₀ tildeZ₀ : EuclideanSpace ℝ ι} (hz : z₀ ≠ tildeZ₀) {n : ℕ} (hn : 0 < n) :
    ∀ m : ℕ, m < n →
      (canonicalOneShotMeasure ι).real
          {ω | (iteratedOneShotPair (fun j ↦ (A j).toEuclideanLin) B z₀ tildeZ₀
              (canonicalOneShotNoise ι) (canonicalOneShotUniform ι) n ω).1 ≠
            (iteratedOneShotPair (fun j ↦ (A j).toEuclideanLin) B z₀ tildeZ₀
              (canonicalOneShotNoise ι) (canonicalOneShotUniform ι) n ω).2} =
        ∫ ω, (2 * stdNormalCDF
            (‖iteratedOneShotE (fun j ↦ (A j).toEuclideanLin) B z₀ tildeZ₀
                (canonicalOneShotNoise ι) (canonicalOneShotUniform ι) (n - 1 - m) ω‖ /
              (2 * √(iteratedOneShotXi A B (tildeZ₀ - z₀) (n - 1 - m) n))) - 1)
          ∂canonicalOneShotMeasure ι := by
  have hΔ : tildeZ₀ - z₀ ≠ 0 := sub_ne_zero.mpr hz.symm
  intro m
  induction m with
  | zero =>
    intro _
    have hn1 : (n - 1) + 1 = n := Nat.sub_add_cancel hn
    have hxi : iteratedOneShotXi A B (tildeZ₀ - z₀) (n - 1) n = 1 := by
      conv_lhs => rw [← hn1]
      exact iteratedOneShotXi_self hA hB hΔ (n - 1)
    rw [Nat.sub_zero, hxi, Real.sqrt_one, mul_one]
    conv_lhs => rw [← hn1]
    exact iteratedOneShotPair_ne_prob_succ
      (fun j ↦ measurable_toEuclideanLin (A j)) B z₀ tildeZ₀
      (hasLaw_canonicalOneShotNoise ι) (iIndepFun_canonicalOneShotNoise ι)
      (hasLaw_canonicalOneShotUniform ι) (iIndepFun_canonicalOneShotUniform ι)
      (indepFun_canonicalOneShotNoise_uniform ι) (hB (n - 1))
  | succ m ih =>
    intro hm
    have hm' : m < n := Nat.lt_of_succ_lt hm
    set k : ℕ := n - 1 - (m + 1)
    have hk1 : k + 1 = n - 1 - m := by omega
    have hkn : k + 1 < n := by omega
    rw [ih hm', ← hk1]
    set x1 := iteratedOneShotXi A B (tildeZ₀ - z₀) (k + 1) n
    set hLin : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun j ↦ (A j).toEuclideanLin
    have hhLin : ∀ j, Measurable (hLin j) := fun j ↦ measurable_toEuclideanLin (A j)
    let G : (Fin k → EuclideanSpace ℝ ι × ℝ) × (EuclideanSpace ℝ ι × ℝ) → ℝ := fun p ↦
      let prev := iteratedFin hLin B z₀ tildeZ₀ k p.1
      let next := reflectionCouplingPair (hLin k prev.1) (hLin k prev.2) (B k) p.2.1 p.2.2
      2 * stdNormalCDF (‖reflectionCouplingE (hLin (k + 1) next.1)
        (hLin (k + 1) next.2) (B (k + 1))‖ / (2 * √x1)) - 1
    have hG_m : Measurable G := measurable_stepIntegrand hhLin B z₀ tildeZ₀ k (2 * √x1)
    have hG_b : ∀ p, ‖G p‖ ≤ 1 := fun p ↦ by
      dsimp only [G]
      rw [Real.norm_of_nonneg (two_mul_stdNormalCDF_sub_one_nonneg
        (div_nonneg (norm_nonneg _) (mul_nonneg zero_le_two (Real.sqrt_nonneg _))))]
      exact two_mul_stdNormalCDF_sub_one_le_one _
    have hG_eq : ∀ ω : CanonicalOneShotSpace ι,
        2 * stdNormalCDF (‖iteratedOneShotE hLin B z₀ tildeZ₀
            (canonicalOneShotNoise ι) (canonicalOneShotUniform ι) (k + 1) ω‖ / (2 * √x1)) - 1 =
          G (fun i : Fin k ↦ ω i, ω k) := fun ω ↦ by
      dsimp only [G]
      rw [iteratedFin_eq, iteratedOneShotE_def, iteratedOneShotPair_succ,
        canonicalOneShotNoise_apply, canonicalOneShotUniform_apply]
    change ∫ ω, (2 * stdNormalCDF (‖iteratedOneShotE hLin B z₀ tildeZ₀
        (canonicalOneShotNoise ι) (canonicalOneShotUniform ι) (k + 1) ω‖ / (2 * √x1)) - 1)
      ∂canonicalOneShotMeasure ι = _
    simp_rw [hG_eq]
    rw [integral_indep_step_canonical k hG_m hG_b]
    have hae_U : ∀ᵐ ω ∂canonicalOneShotMeasure ι, ∀ j < k, canonicalOneShotUniform ι j ω ≤ 1 := by
      have hall : ∀ᵐ ω ∂canonicalOneShotMeasure ι,
          ∀ j : Fin k, canonicalOneShotUniform ι j.1 ω ∈ Set.Ioc 0 1 :=
        ae_all_iff.mpr fun j ↦ ae_mem_Ioc_canonicalOneShotUniform ι j.1
      exact hall.mono fun ω hω j hj ↦ (hω ⟨j, hj⟩).2
    refine integral_congr_ae (hae_U.mono fun ω hω ↦ ?_)
    have hstep := inner_step_eval_canonical A B hA hB hz hkn ω hω
    simpa only [G, hLin, iteratedFin_eq] using hstep

/-- Exact $n$-step non-meeting probability for linear Gaussian Markov chains under the iterated
one-shot coupling (`\eqref{eq: multi-shot exact bound general}`):
$$\mathbb{P}(Z_n \neq \tilde Z_n) = 2\Phi\!\left(\frac{1}{2\Theta_n^{1/2}}\right) - 1.$$ -/
theorem iteratedOneShotPair_ne_prob_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (A B : ℕ → Matrix ι ι ℝ)
    (hA : ∀ k, IsUnit (A k).det) (hB : ∀ k, IsUnit (B k).det)
    {z₀ tildeZ₀ : EuclideanSpace ℝ ι} (hz : z₀ ≠ tildeZ₀) {n : ℕ} (hn : 0 < n)
    {ξ : ℕ → Ω → EuclideanSpace ℝ ι} {U : ℕ → Ω → ℝ}
    (hξ : ∀ k, HasLaw (ξ k) (stdGaussian (EuclideanSpace ℝ ι)) P) (hξ_indep : iIndepFun ξ P)
    (hU : ∀ k, HasLaw (U k) (uniformMeasure 0 1) P) (hU_indep : iIndepFun U P)
    (hξU : IndepFun (fun ω k ↦ ξ k ω) (fun ω k ↦ U k ω) P) :
    P.real {ω | (iteratedOneShotPair (fun k ↦ (A k).toEuclideanLin) B z₀ tildeZ₀ ξ U n ω).1 ≠
        (iteratedOneShotPair (fun k ↦ (A k).toEuclideanLin) B z₀ tildeZ₀ ξ U n ω).2} =
      2 * stdNormalCDF (1 / (2 * √(iteratedOneShotTheta A B (tildeZ₀ - z₀) n))) - 1 := by
  have hΦ := hasLaw_canonicalOneShot_of_iid hξ hξ_indep hU hU_indep hξU
  let evC : Set (CanonicalOneShotSpace ι) :=
    {ω' | (iteratedOneShotPair (fun k ↦ (A k).toEuclideanLin) B z₀ tildeZ₀
        (canonicalOneShotNoise ι) (canonicalOneShotUniform ι) n ω').1 ≠
      (iteratedOneShotPair (fun k ↦ (A k).toEuclideanLin) B z₀ tildeZ₀
        (canonicalOneShotNoise ι) (canonicalOneShotUniform ι) n ω').2}
  have hevC : MeasurableSet evC :=
    measurableSet_diagonal.compl.preimage (measurable_canonicalLinearPair A B z₀ tildeZ₀ n)
  have hpush : P.real {ω | (iteratedOneShotPair (fun k ↦ (A k).toEuclideanLin) B z₀ tildeZ₀
        ξ U n ω).1 ≠
      (iteratedOneShotPair (fun k ↦ (A k).toEuclideanLin) B z₀ tildeZ₀ ξ U n ω).2} =
      (canonicalOneShotMeasure ι).real evC := by
    rw [measureReal_def, measureReal_def, ← hΦ.map_eq,
      Measure.map_apply_of_aemeasurable hΦ.aemeasurable hevC]
    congr 2; ext ω
    simp only [Set.mem_ofPred, mem_preimage, evC]
    rw [linearPair_comp_canonical]
  rw [hpush]
  have hback := canonical_backward_induction A B hA hB hz hn (n - 1) (Nat.sub_lt hn zero_lt_one)
  rw [Nat.sub_self] at hback
  have hE0 : ∀ ω : CanonicalOneShotSpace ι,
      iteratedOneShotE (fun j ↦ (A j).toEuclideanLin) B z₀ tildeZ₀
        (canonicalOneShotNoise ι) (canonicalOneShotUniform ι) 0 ω =
        ((B 0)⁻¹ * linearChainProd A 1).toEuclideanLin (tildeZ₀ - z₀) := fun ω ↦ by
    rw [iteratedOneShotE_def, reflectionCouplingE_def, iteratedOneShotPair_zero,
      ← map_sub, ← toEuclideanLin_mul, linearChainProd_succ, linearChainProd_zero, Matrix.mul_one]
  have hΔ : tildeZ₀ - z₀ ≠ 0 := sub_ne_zero.mpr hz.symm
  have hv0_pos : 0 < ‖((B 0)⁻¹ * linearChainProd A 1).toEuclideanLin (tildeZ₀ - z₀)‖ :=
    norm_stepVec_pos hA hB hΔ 0
  have htheta_pos : 0 < iteratedOneShotTheta A B (tildeZ₀ - z₀) n :=
    iteratedOneShotTheta_pos hA hB hΔ hn
  have harg : ∀ ω : CanonicalOneShotSpace ι,
      ‖iteratedOneShotE (fun j ↦ (A j).toEuclideanLin) B z₀ tildeZ₀
          (canonicalOneShotNoise ι) (canonicalOneShotUniform ι) 0 ω‖ /
        (2 * √(iteratedOneShotXi A B (tildeZ₀ - z₀) 0 n)) =
      1 / (2 * √(iteratedOneShotTheta A B (tildeZ₀ - z₀) n)) := fun ω ↦ by
    rw [hE0 ω, iteratedOneShotXi_zero_eq, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hv0_pos.le]
    field_simp [hv0_pos.ne', (Real.sqrt_pos.mpr htheta_pos).ne']
  rw [hback]
  simp_rw [harg]
  rw [integral_const, probReal_univ, one_smul]

/-- Time-homogeneous specialization of `iteratedOneShotPair_ne_prob_eq`. -/
theorem iteratedOneShotPair_ne_prob_eq_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (A B : Matrix ι ι ℝ) (hA : IsUnit A.det) (hB : IsUnit B.det)
    {z₀ tildeZ₀ : EuclideanSpace ℝ ι} (hz : z₀ ≠ tildeZ₀) {n : ℕ} (hn : 0 < n)
    {ξ : ℕ → Ω → EuclideanSpace ℝ ι} {U : ℕ → Ω → ℝ}
    (hξ : ∀ k, HasLaw (ξ k) (stdGaussian (EuclideanSpace ℝ ι)) P) (hξ_indep : iIndepFun ξ P)
    (hU : ∀ k, HasLaw (U k) (uniformMeasure 0 1) P) (hU_indep : iIndepFun U P)
    (hξU : IndepFun (fun ω k ↦ ξ k ω) (fun ω k ↦ U k ω) P) :
    P.real {ω | (iteratedOneShotPair (fun _ ↦ A.toEuclideanLin) (fun _ ↦ B) z₀ tildeZ₀
        ξ U n ω).1 ≠
      (iteratedOneShotPair (fun _ ↦ A.toEuclideanLin) (fun _ ↦ B) z₀ tildeZ₀ ξ U n ω).2} =
      2 * stdNormalCDF (1 / (2 * √(∑ k ∈ Finset.range n,
        (‖(B⁻¹ * A ^ (k + 1)).toEuclideanLin (tildeZ₀ - z₀)‖ ^ 2)⁻¹))) - 1 := by
  have h := iteratedOneShotPair_ne_prob_eq (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ hA) (fun _ ↦ hB)
    hz hn hξ hξ_indep hU hU_indep hξU
  simpa only [iteratedOneShotTheta_def, linearChainProd_const] using h

end ExactMeetingProbability

end Papers.arxiv_2605_31088
