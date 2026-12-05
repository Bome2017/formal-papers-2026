module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashant Mehta, Sean Meyn, "Optimistic
   Training and Convergence of Q-Learning -- Extended Version", arXiv:2602.06146 (v1),
   https://arxiv.org/abs/2602.06146. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06146.Defs
public import PaperLib.Analysis.ODE.LocalStability

import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Two-Dimensional Ideal Basis, Hurwitz Criteria, and On-Policy Jacobians

Two-dimensional ideal feature basis $\psi = (Q^\star, Q^\blacklozenge)$, exact Bellman residual
identities, negative-definite Hurwitz stability criteria for matrices and continuous linear maps,
on-policy TD/PBE and MSBE Jacobian stability, and a Banach-contraction root finder on closed balls
for Sections 3.1 and 3.3 of `arXiv:2602.06146v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_06146.twoBasis`, `Papers.arxiv_2602_06146.thetaStar2`,
  `Papers.arxiv_2602_06146.thetaDiamond2`,
  `Papers.arxiv_2602_06146.bellmanResidual_thetaStar2_eq_zero`,
  `Papers.arxiv_2602_06146.bellmanResidual_thetaDiamond2_eq`: two-dimensional ideal basis
  $\psi = (Q^\star, Q^\blacklozenge)$ and exact Bellman residual identities.
* `Papers.arxiv_2602_06146.isHurwitzStable_of_neg_quadratic`,
  `Papers.arxiv_2602_06146.isHurwitzStable_of_close_neg_quadratic`,
  `Papers.arxiv_2602_06146.isHurwitzStable_clm_of_close_neg_quadratic`,
  `Papers.arxiv_2602_06146.isHurwitzStable_pbePolicyJacobian_of_onPolicy`,
  `Papers.arxiv_2602_06146.msbePolicyJacobian`,
  `Papers.arxiv_2602_06146.isHurwitzStable_msbePolicyJacobian_of_onPolicy`: strict
  negative-definite quadratic form and Hurwitz stability criteria for on-policy TD/PBE and MSBE
  Jacobians.
* `Papers.arxiv_2602_06146.IsLocallyExpStableEq`,
  `Papers.arxiv_2602_06146.exists_zero_on_closedBall_of_hasFDerivAt_close`: local exponential
  asymptotic stability predicate and Banach-contraction root finder near nonsingular Jacobians.
-/

@[expose] public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Topology
open scoped BigOperators InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2602_06146

/-! ### 1. Two-Dimensional Ideal Basis and Bellman Residual Identities -/

section TwoBasis

variable {S A : Type*}

/-- Two-dimensional ideal feature basis $\psi(z) = (Q^\star(z), Q^\blacklozenge(z))$ built from
the optimal $Q$-functions associated with one-step cost functions $c$ and $c_g$. -/
noncomputable def twoBasis [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → S → ℝ) (c c_g : S → A → ℝ) (γ : ℝ) :
    S × A → EuclideanSpace ℝ (Fin 2) :=
  fun z ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    ![mdpOptimalQValue P c γ z, mdpOptimalQValue P c_g γ z]

/-- Definitional formula for `twoBasis`. -/
lemma twoBasis_def [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → S → ℝ) (c c_g : S → A → ℝ) (γ : ℝ) :
    twoBasis P c c_g γ = fun z ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm
      ![mdpOptimalQValue P c γ z, mdpOptimalQValue P c_g γ z] := rfl

/-- First coordinate of `twoBasis`. -/
@[simp] lemma twoBasis_apply_zero [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → S → ℝ) (c c_g : S → A → ℝ) (γ : ℝ) (z : S × A) :
    twoBasis P c c_g γ z 0 = mdpOptimalQValue P c γ z := rfl

/-- Second coordinate of `twoBasis`. -/
@[simp] lemma twoBasis_apply_one [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → S → ℝ) (c c_g : S → A → ℝ) (γ : ℝ) (z : S × A) :
    twoBasis P c c_g γ z 1 = mdpOptimalQValue P c_g γ z := rfl

/-- True optimal parameter vector $\theta^\star = (1, 0) \in \mathbb{R}^2$. -/
noncomputable def thetaStar2 : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]

/-- First coordinate of `thetaStar2`. -/
@[simp] lemma thetaStar2_zero : thetaStar2 0 = 1 := rfl

/-- Second coordinate of `thetaStar2`. -/
@[simp] lemma thetaStar2_one : thetaStar2 1 = 0 := rfl

/-- Spurious greedy equilibrium ray parameter $\theta^\blacklozenge(\beta) = (0, \beta)$. -/
noncomputable def thetaDiamond2 (β : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, β]

/-- First coordinate of `thetaDiamond2`. -/
@[simp] lemma thetaDiamond2_zero (β : ℝ) : thetaDiamond2 β 0 = 0 := rfl

/-- Second coordinate of `thetaDiamond2`. -/
@[simp] lemma thetaDiamond2_one (β : ℝ) : thetaDiamond2 β 1 = β := rfl

/-- Euclidean distance between `thetaStar2` and `thetaDiamond2 β` is at least `1`. -/
lemma one_le_norm_thetaStar2_sub_thetaDiamond2 (β : ℝ) :
    1 ≤ ‖thetaStar2 - thetaDiamond2 β‖ := by
  have h0 : |(thetaStar2 - thetaDiamond2 β) 0| ≤ ‖thetaStar2 - thetaDiamond2 β‖ :=
    Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (thetaStar2 - thetaDiamond2 β) 0
  simpa using h0

/-- At $\theta^\star = (1, 0)$, the linear approximation reproduces $Q^\star$. -/
@[simp] lemma linearQ_thetaStar2 [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → S → ℝ) (c c_g : S → A → ℝ) (γ : ℝ) (x : S) (u : A) :
    linearQ (twoBasis P c c_g γ) thetaStar2 x u = mdpOptimalQValue P c γ (x, u) := by
  rw [linearQ_def, PiLp.inner_apply, Fin.sum_univ_two]; simp

/-- Along the ray $\theta^\blacklozenge(\beta) = (0, \beta)$, the linear approximation reproduces
$\beta Q^\blacklozenge$. -/
@[simp] lemma linearQ_thetaDiamond2 [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → S → ℝ) (c c_g : S → A → ℝ) (γ β : ℝ) (x : S) (u : A) :
    linearQ (twoBasis P c c_g γ) (thetaDiamond2 β) x u =
      β * mdpOptimalQValue P c_g γ (x, u) := by
  rw [linearQ_def, PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

/-- At $\theta^\star = (1, 0)$, the Bellman residual vanishes identically on `S × A`. -/
theorem bellmanResidual_thetaStar2_eq_zero [Fintype S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (c c_g : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (x : S) (u : A) :
    bellmanResidual P c γ (twoBasis P c c_g γ) thetaStar2 x u = 0 := by
  have hfp := congr_fun (mdpBellmanQOp_mdpOptimalQValue hP c hγ₀ hγ₁) (x, u)
  rw [mdpBellmanQOp_apply] at hfp
  rw [bellmanResidual_def, linearQ_thetaStar2]
  simp only [minQ_def, linearQ_thetaStar2]; linarith

/-- For any weights $\varpi$, `pbeMeanFlow` vanishes at $\theta^\star = (1, 0)$. -/
theorem pbeMeanFlow_thetaStar2_eq_zero [Fintype S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (c c_g : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ϖ : S × A → ℝ) :
    pbeMeanFlow P c γ (twoBasis P c c_g γ) ϖ thetaStar2 = 0 := by
  simp [pbeMeanFlow_def, bellmanResidual_thetaStar2_eq_zero hP c c_g hγ₀ hγ₁]

/-- For all $(\varepsilon, \kappa)$, `tamedPbeMeanFlow` vanishes at $\theta^\star = (1, 0)$. -/
theorem tamedPbeMeanFlow_thetaStar2_eq_zero [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (c c_g : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ν : A → ℝ) (ε κ : ℝ) :
    tamedPbeMeanFlow P c γ (twoBasis P c c_g γ) ν ε κ thetaStar2 = 0 :=
  pbeMeanFlow_thetaStar2_eq_zero hP c c_g hγ₀ hγ₁ _

/-- For any weights $\varpi$ and policy $\phi$, `msbeMeanFlow` vanishes at $\theta^\star = (1, 0)$.
-/
theorem msbeMeanFlow_thetaStar2_eq_zero [Fintype S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (c c_g : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ϖ : S × A → ℝ) (φ : S → A) :
    msbeMeanFlow P c γ (twoBasis P c c_g γ) ϖ φ thetaStar2 = 0 := by
  change ∑ z : S × A, (ϖ z * bellmanResidual P c γ (twoBasis P c c_g γ) thetaStar2 z.1 z.2) •
    msbeElig P γ (twoBasis P c c_g γ) φ z.1 z.2 = 0
  simp [bellmanResidual_thetaStar2_eq_zero hP c c_g hγ₀ hγ₁]

/-- Along $\theta^\blacklozenge(\beta) = (0, \beta)$ with $\beta \ge 0$, the Bellman residual for
cost $c$ collapses to $c(x, u) - \beta c_g(x, u)$. -/
theorem bellmanResidual_thetaDiamond2_eq [Fintype S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (c c_g : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {β : ℝ} (hβ : 0 ≤ β) (x : S) (u : A) :
    bellmanResidual P c γ (twoBasis P c c_g γ) (thetaDiamond2 β) x u =
      c x u - β * c_g x u := by
  have hfp := congr_fun (mdpBellmanQOp_mdpOptimalQValue hP c_g hγ₀ hγ₁) (x, u)
  rw [mdpBellmanQOp_apply] at hfp
  change c_g x u + γ * ∑ s' : S, P x u s' *
      Finset.univ.inf' Finset.univ_nonempty (fun b : A ↦ mdpOptimalQValue P c_g γ (s', b)) =
    mdpOptimalQValue P c_g γ (x, u) at hfp
  have hsmul : thetaDiamond2 β = β • thetaDiamond2 1 := by ext i; fin_cases i <;> simp
  have hmin : ∀ x' : S, minQ (twoBasis P c c_g γ) (thetaDiamond2 β) x' =
      β * Finset.univ.inf' Finset.univ_nonempty
        (fun b : A ↦ mdpOptimalQValue P c_g γ (x', b)) := fun x' ↦ by
    rw [hsmul, minQ_smul_of_nonneg _ hβ]; simp [minQ_def]
  rw [bellmanResidual_def, linearQ_thetaDiamond2]
  simp_rw [hmin]
  have hsum : γ * ∑ x' : S, P x u x' * (β * Finset.univ.inf' Finset.univ_nonempty
        (fun b : A ↦ mdpOptimalQValue P c_g γ (x', b))) =
      β * (γ * ∑ x' : S, P x u x' * Finset.univ.inf' Finset.univ_nonempty
        (fun b : A ↦ mdpOptimalQValue P c_g γ (x', b))) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x' _ ↦ by ring
  rw [hsum, ← hfp]; ring

/-- On the nonnegative ray $\beta \ge 0$,
$\bar{f}_\varpi(0, \beta) = \mathbb{E}_\varpi[\psi(Z)(c(Z) - \beta c_g(Z))]$. -/
theorem pbeMeanFlow_thetaDiamond2_eq [Fintype S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (c c_g : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ϖ : S × A → ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    pbeMeanFlow P c γ (twoBasis P c c_g γ) ϖ (thetaDiamond2 β) =
      ∑ z : S × A, (ϖ z * (c z.1 z.2 - β * c_g z.1 z.2)) • twoBasis P c c_g γ z := by
  simp_rw [pbeMeanFlow_def, bellmanResidual_thetaDiamond2_eq hP c c_g hγ₀ hγ₁ hβ]

/-- On the nonnegative ray $\beta \ge 0$, `msbeMeanFlow` at $(0, \beta)$ takes the form
$\mathbb{E}_\varpi[(c(Z) - \beta c_g(Z)) \zeta^\phi(Z)]$. -/
theorem msbeMeanFlow_thetaDiamond2_eq [Fintype S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (c c_g : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ϖ : S × A → ℝ) (φ : S → A)
    {β : ℝ} (hβ : 0 ≤ β) :
    msbeMeanFlow P c γ (twoBasis P c c_g γ) ϖ φ (thetaDiamond2 β) =
      ∑ z : S × A, (ϖ z * (c z.1 z.2 - β * c_g z.1 z.2)) •
        msbeElig P γ (twoBasis P c c_g γ) φ z.1 z.2 := by
  change ∑ z : S × A,
      (ϖ z * bellmanResidual P c γ (twoBasis P c c_g γ) (thetaDiamond2 β) z.1 z.2) •
        msbeElig P γ (twoBasis P c c_g γ) φ z.1 z.2 = _
  simp_rw [bellmanResidual_thetaDiamond2_eq hP c c_g hγ₀ hγ₁ hβ]

end TwoBasis

/-! ### 2. Hurwitz Criteria and On-Policy Negative-Definite Jacobians -/

section HurwitzAndJacobians

variable {S A : Type*} {d : ℕ}

/-- Every real matrix with a strictly negative-definite quadratic form is Hurwitz stable and
nonsingular (`IsUnit`). -/
theorem isHurwitzStable_of_neg_quadratic (M : Matrix (Fin d) (Fin d) ℝ)
    (hneg : ∀ y : Fin d → ℝ, y ≠ 0 → y ⬝ᵥ (M *ᵥ y) < 0) :
    M.IsHurwitzStable ∧ IsUnit M := by
  have hle : ∀ y : Fin d → ℝ, y ⬝ᵥ (M *ᵥ y) ≤ 0 := fun y ↦ by
    by_cases hy : y = 0 <;> [simp [hy]; exact (hneg y hy).le]
  have hH : M.IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_iff]
    intro z hz
    have haeval : Polynomial.aeval z M.charpoly =
        (M.map (algebraMap ℝ ℂ)).charpoly.eval z := by
      rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
    rw [haeval, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff] at hz
    obtain ⟨v, hv, hmv0⟩ := hz
    have hmv : (M.map (algebraMap ℝ ℂ)) *ᵥ v = z • v :=
      (sub_eq_zero.mp (by simpa [Matrix.sub_mulVec, Matrix.scalar_apply] using hmv0)).symm
    let u : Fin d → ℝ := fun i ↦ (v i).re
    let w : Fin d → ℝ := fun i ↦ (v i).im
    have huw_ne : u ≠ 0 ∨ w ≠ 0 := by
      by_contra hboth; push Not at hboth; apply hv; ext i
      exact Complex.ext (congr_fun hboth.1 i) (congr_fun hboth.2 i)
    have hre_row : ∀ i : Fin d, (M *ᵥ u) i = z.re * u i - z.im * w i := fun i ↦ by
      simpa [Matrix.mulVec, dotProduct, Complex.mul_re, u, w] using
        congr_arg Complex.re (congr_fun hmv i)
    have him_row : ∀ i : Fin d, (M *ᵥ w) i = z.re * w i + z.im * u i := fun i ↦ by
      simpa [Matrix.mulVec, dotProduct, Complex.mul_im, u, w] using
        congr_arg Complex.im (congr_fun hmv i)
    have hident : u ⬝ᵥ (M *ᵥ u) + w ⬝ᵥ (M *ᵥ w) = z.re * (u ⬝ᵥ u + w ⬝ᵥ w) := by
      simp only [dotProduct, hre_row, him_row]
      rw [← Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hsq_pos : 0 < u ⬝ᵥ u + w ⬝ᵥ w := by
      have hu_nn : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i)
      have hw_nn : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (w i)
      rcases huw_ne with hu | hw
      · obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
        have hpos : 0 < u ⬝ᵥ u := Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (u j))
          ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
        linarith
      · obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
        have hpos : 0 < w ⬝ᵥ w := Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (w j))
          ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
        linarith
    have hsum_neg : u ⬝ᵥ (M *ᵥ u) + w ⬝ᵥ (M *ᵥ w) < 0 := by
      rcases huw_ne with hu | hw
      · linarith [hneg u hu, hle w]
      · linarith [hle u, hneg w hw]
    rw [hident] at hsum_neg
    rcases mul_neg_iff.mp hsum_neg with h | h
    · linarith
    · exact h.1
  have hdet0 : M.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hmv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have h1 := hneg v hv; rw [hmv, dotProduct_zero] at h1; exact lt_irrefl 0 h1
  exact ⟨hH, (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdet0)⟩

/-- Persistence of negative definiteness and Hurwitz stability under entrywise perturbation. -/
theorem isHurwitzStable_of_close_neg_quadratic {M₀ M : Matrix (Fin d) (Fin d) ℝ}
    {c_neg : ℝ} (hM₀ : ∀ y : Fin d → ℝ, y ⬝ᵥ (M₀ *ᵥ y) ≤ -c_neg * (y ⬝ᵥ y))
    (hclose : ∑ i : Fin d, ∑ j : Fin d, |M i j - M₀ i j| < c_neg) :
    M.IsHurwitzStable ∧ IsUnit M := by
  refine isHurwitzStable_of_neg_quadratic M fun y hy ↦ ?_
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy
  have hy_pos : 0 < y ⬝ᵥ y := Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (y j))
    ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
  have hcoord : ∀ i j : Fin d, |y i * y j| ≤ y ⬝ᵥ y := fun i j ↦ by
    have hi : |y i| * |y i| ≤ y ⬝ᵥ y := by
      change |y i| * |y i| ≤ ∑ k : Fin d, y k * y k
      simpa [← abs_mul, abs_mul_self] using
        Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (y k)) (Finset.mem_univ i)
    have hj : |y j| * |y j| ≤ y ⬝ᵥ y := by
      change |y j| * |y j| ≤ ∑ k : Fin d, y k * y k
      simpa [← abs_mul, abs_mul_self] using
        Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (y k)) (Finset.mem_univ j)
    rw [abs_mul]
    nlinarith [sq_nonneg (|y i| - |y j|)]
  have hdiff : y ⬝ᵥ (M *ᵥ y) - y ⬝ᵥ (M₀ *ᵥ y) ≤
      (∑ i : Fin d, ∑ j : Fin d, |M i j - M₀ i j|) * (y ⬝ᵥ y) := by
    have heq : y ⬝ᵥ (M *ᵥ y) - y ⬝ᵥ (M₀ *ᵥ y) =
        ∑ i : Fin d, ∑ j : Fin d, (M i j - M₀ i j) * (y i * y j) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [heq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    calc (M i j - M₀ i j) * (y i * y j)
        ≤ |M i j - M₀ i j| * |y i * y j| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ |M i j - M₀ i j| * (y ⬝ᵥ y) := mul_le_mul_of_nonneg_left (hcoord i j) (abs_nonneg _)
  linarith [hM₀ y, mul_lt_mul_of_pos_right hclose hy_pos]

/-- Persistence of Hurwitz stability for continuous linear operators on `EuclideanSpace ℝ (Fin d)`
within operator-norm distance `c_neg` of a negative-definite matrix `M₀`. -/
theorem isHurwitzStable_clm_of_close_neg_quadratic {M₀ : Matrix (Fin d) (Fin d) ℝ}
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} {c_neg : ℝ}
    (hM₀ : ∀ y : Fin d → ℝ, y ⬝ᵥ (M₀ *ᵥ y) ≤ -c_neg * (y ⬝ᵥ y))
    (hclose : ‖A - toEuclideanCLM (𝕜 := ℝ) M₀‖ < c_neg) : A.IsHurwitzStable := by
  let M : Matrix (Fin d) (Fin d) ℝ := (toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm A
  have hMA : toEuclideanCLM (𝕜 := ℝ) M = A :=
    (toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).apply_symm_apply A
  rw [← hMA, Matrix.isHurwitzStable_toEuclideanCLM_iff]
  refine (isHurwitzStable_of_neg_quadratic M fun y hy ↦ ?_).1
  let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 y
  have hx_pos : 0 < ‖x‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hy (congr_arg WithLp.ofLp h0))
  have hnorm_sq : y ⬝ᵥ y = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq, x]
  have h1 : y ⬝ᵥ (M *ᵥ y) = ⟪x, A x⟫_ℝ := by
    rw [← hMA]; exact (Matrix.inner_toEuclideanCLM M x x).symm
  have h2 : y ⬝ᵥ (M₀ *ᵥ y) = ⟪x, toEuclideanCLM (𝕜 := ℝ) M₀ x⟫_ℝ :=
    (Matrix.inner_toEuclideanCLM M₀ x x).symm
  have hdiff : ⟪x, A x⟫_ℝ - ⟪x, toEuclideanCLM (𝕜 := ℝ) M₀ x⟫_ℝ ≤
      ‖A - toEuclideanCLM (𝕜 := ℝ) M₀‖ * ‖x‖ ^ 2 := by
    rw [← inner_sub_right, ← sub_apply]
    calc ⟪x, (A - toEuclideanCLM (𝕜 := ℝ) M₀) x⟫_ℝ
        ≤ |⟪x, (A - toEuclideanCLM (𝕜 := ℝ) M₀) x⟫_ℝ| := le_abs_self _
      _ ≤ ‖x‖ * ‖(A - toEuclideanCLM (𝕜 := ℝ) M₀) x‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖A - toEuclideanCLM (𝕜 := ℝ) M₀‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ x) (norm_nonneg x)
      _ = ‖A - toEuclideanCLM (𝕜 := ℝ) M₀‖ * ‖x‖ ^ 2 := by ring
  have h0_bound : ⟪x, toEuclideanCLM (𝕜 := ℝ) M₀ x⟫_ℝ ≤ -c_neg * ‖x‖ ^ 2 := by
    rw [← h2, ← hnorm_sq]; exact hM₀ y
  linarith [mul_lt_mul_of_pos_right hclose hx_pos]

private lemma exists_pos_quadratic_lower_bound_of_posDef
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.PosDef) :
    ∃ c₀ > (0 : ℝ), ∀ y : Fin d → ℝ, c₀ * (y ⬝ᵥ y) ≤ y ⬝ᵥ (R *ᵥ y) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨1, one_pos, fun y ↦ by rw [Subsingleton.elim y 0]; simp⟩
  · let q : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ⟪x, toEuclideanCLM (𝕜 := ℝ) R x⟫_ℝ
    have hq_cont : Continuous q := continuous_id.inner ((toEuclideanCLM (𝕜 := ℝ) R).continuous)
    let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).exists_isMinOn
        ⟨e0, by simp [e0]⟩ hq_cont.continuousOn
    have hx₀_ne : x₀.ofLp ≠ 0 := by
      intro h0
      have h1 : ‖x₀‖ = 1 := by simpa using hx₀_mem
      have : x₀ = 0 := by ext i; exact congr_fun h0 i
      rw [this, norm_zero] at h1; norm_num at h1
    have hq_pos : 0 < q x₀ := by
      dsimp [q]; rw [Matrix.inner_toEuclideanCLM R x₀ x₀]
      exact (Matrix.posDef_iff_dotProduct_mulVec.mp hR).2 hx₀_ne
    refine ⟨q x₀, hq_pos, fun y ↦ ?_⟩
    let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 y
    rw [(Matrix.inner_toEuclideanCLM R x x).symm, show y ⬝ᵥ y = ‖x‖ ^ 2 by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq, x]]
    by_cases hx : x = 0
    · simp [hx]
    · have hnx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hle : q x₀ ≤ q (‖x‖⁻¹ • x) := hx₀_min (by simp [norm_smul, inv_mul_cancel₀ hnx_pos.ne'])
      rw [show q (‖x‖⁻¹ • x) = ‖x‖⁻¹ ^ 2 * q x by
        simp only [q, map_smul, real_inner_smul_left, real_inner_smul_right]; ring] at hle
      have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg ‖x‖)
      have hcancel : ‖x‖ ^ 2 * (‖x‖⁻¹ ^ 2 * q x) = q x := by field_simp [hnx_pos.ne']
      linarith

private lemma sum_jointStationary_det [Fintype S] [Fintype A]
    (πs : S → ℝ) (φ : S → A) (g : S × A → ℝ) :
    ∑ z : S × A, jointStationaryOfState πs (deterministicPolicyMatrix φ) z * g z =
      ∑ x : S, πs x * g (x, φ x) := by
  classical
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single (φ x) (fun u _ hu ↦ by
    rw [jointStationaryOfState_apply, deterministicPolicyMatrix_apply_of_ne φ hu.symm]; ring)
    (fun h ↦ absurd (Finset.mem_univ _) h),
    jointStationaryOfState_apply, deterministicPolicyMatrix_apply_self, mul_one]

private lemma dotProduct_pos_of_ne_zero {n : ℕ} {y : Fin n → ℝ} (hy : y ≠ 0) : 0 < y ⬝ᵥ y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (y j))
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

/-- Tsitsiklis–Van Roy quadratic form bound for the on-policy TD/PBE Jacobian. -/
theorem exists_neg_quadratic_pbePolicyJacobian_of_onPolicy
    [Fintype S] [DecidableEq S] [Fintype A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) {φ : S → A}
    (hU : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix φ)).IsUnichain)
    (hR : (autocorrelationMatrix ψ
      (jointStationaryOfState hU.stationary (deterministicPolicyMatrix φ))).PosDef) :
    ∃ c_neg > (0 : ℝ), ∀ y : Fin d → ℝ,
      y ⬝ᵥ (pbePolicyJacobian P γ ψ
        (jointStationaryOfState hU.stationary (deterministicPolicyMatrix φ)) φ *ᵥ y) ≤
        -c_neg * (y ⬝ᵥ y) := by
  classical
  set πs := hU.stationary
  set ϖ := jointStationaryOfState πs (deterministicPolicyMatrix φ)
  obtain ⟨c₀, hc₀, hR_lb⟩ := exists_pos_quadratic_lower_bound_of_posDef hR
  refine ⟨(1 - γ) * c₀, mul_pos (by linarith) hc₀, fun y ↦ ?_⟩
  let ŷ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 y
  let h : S → ℝ := fun x ↦ ⟪ŷ, ψ (x, φ x)⟫_ℝ
  have hinner : ∀ z : S × A, ∑ i : Fin d, y i * ψ z i = ⟪ŷ, ψ z⟫_ℝ := fun z ↦ by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [ŷ, mul_comm]
  have hR_eq : y ⬝ᵥ (autocorrelationMatrix ψ ϖ *ᵥ y) = ∑ x : S, πs x * h x ^ 2 := by
    have hq := dotProduct_autocorrelationMatrix_mulVec ψ ϖ ŷ
    change y ⬝ᵥ (autocorrelationMatrix ψ ϖ *ᵥ y) = _ at hq
    rw [hq, sum_jointStationary_det]
  have hA_eq : y ⬝ᵥ (pbePolicyJacobian P γ ψ ϖ φ *ᵥ y) =
      -(∑ x : S, πs x * h x ^ 2) +
        γ * ∑ x : S, ∑ x' : S, πs x * P x (φ x) x' * (h x * h x') := by
    let a : S × A → Fin d → ℝ := fun z j ↦ ψ z j - γ * ∑ x' : S, P z.1 z.2 x' * ψ (x', φ x') j
    have ha_sum : ∀ z : S × A, ∑ j : Fin d, y j * a z j =
        ⟪ŷ, ψ z⟫_ℝ - γ * ∑ x' : S, P z.1 z.2 x' * ⟪ŷ, ψ (x', φ x')⟫_ℝ := fun z ↦ by
      simp_rw [a, mul_sub, Finset.sum_sub_distrib, ← hinner]
      congr 1; rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x' _ ↦ ?_
      rw [← Finset.mul_sum]; simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hsum_neg_eq : y ⬝ᵥ (pbePolicyJacobian P γ ψ ϖ φ *ᵥ y) =
        -∑ z : S × A, ϖ z * ⟪ŷ, ψ z⟫_ℝ *
          (⟪ŷ, ψ z⟫_ℝ - γ * ∑ x' : S, P z.1 z.2 x' * ⟪ŷ, ψ (x', φ x')⟫_ℝ) := by
      simp only [dotProduct, Matrix.mulVec, pbePolicyJacobian_apply]
      change ∑ i : Fin d, y i * ∑ j : Fin d, (-∑ z : S × A, ϖ z * ψ z i * a z j) * y j = _
      have hexp : ∀ z : S × A, ϖ z * ⟪ŷ, ψ z⟫_ℝ *
            (⟪ŷ, ψ z⟫_ℝ - γ * ∑ x' : S, P z.1 z.2 x' * ⟪ŷ, ψ (x', φ x')⟫_ℝ) =
          ∑ i : Fin d, ∑ j : Fin d, ϖ z * (y i * ψ z i) * (y j * a z j) := fun z ↦ by
        rw [← ha_sum z, ← hinner z, mul_assoc, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [hexp]; rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [neg_mul, mul_neg, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun z _ ↦ by ring
    rw [hsum_neg_eq, show (∑ z : S × A, ϖ z * ⟪ŷ, ψ z⟫_ℝ *
        (⟪ŷ, ψ z⟫_ℝ - γ * ∑ x' : S, P z.1 z.2 x' * ⟪ŷ, ψ (x', φ x')⟫_ℝ)) =
        ∑ z : S × A, ϖ z * (⟪ŷ, ψ z⟫_ℝ * (⟪ŷ, ψ z⟫_ℝ - γ * ∑ x' : S, P z.1 z.2 x' * h x')) from
      Finset.sum_congr rfl fun z _ ↦ by simp only [h]; ring, sum_jointStationary_det]
    have hfin : ∑ x : S, πs x * (h x * (h x - γ * ∑ x' : S, P x (φ x) x' * h x')) =
        ∑ x : S, πs x * h x ^ 2 -
          γ * ∑ x : S, ∑ x' : S, πs x * P x (φ x) x' * (h x * h x') := by
      have hrow : ∀ x : S, πs x * (h x * (h x - γ * ∑ x' : S, P x (φ x) x' * h x')) =
          πs x * h x ^ 2 - γ * ∑ x' : S, πs x * P x (φ x) x' * (h x * h x') := fun x ↦ by
        calc πs x * (h x * (h x - γ * ∑ x' : S, P x (φ x) x' * h x'))
            = πs x * h x ^ 2 - (πs x * h x * γ) * ∑ x' : S, P x (φ x) x' * h x' := by ring
          _ = πs x * h x ^ 2 - γ * ∑ x' : S, πs x * P x (φ x) x' * (h x * h x') := by
              congr 1; rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun x' _ ↦ by ring
      simp_rw [hrow, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change -(∑ x : S, πs x * (h x * (h x - γ * ∑ x' : S, P x (φ x) x' * h x'))) = _
    rw [hfin]; ring
  have hstat : ∀ x' : S, ∑ x : S, πs x * P x (φ x) x' = πs x' := fun x' ↦ by
    have hs := congr_fun ((isStationaryMeasure_iff ..).mp hU.isStationaryMeasure_stationary) x'
    simpa only [Matrix.vecMul, dotProduct, mdpPolicyTransitionMatrix_deterministicPolicyMatrix,
      πs] using hs
  have hcross : ∑ x : S, ∑ x' : S, πs x * P x (φ x) x' * (h x * h x') ≤
      ∑ x : S, πs x * h x ^ 2 := by
    have hpt : ∀ x x' : S, πs x * P x (φ x) x' * (h x * h x') ≤
        (1 / 2 : ℝ) * (πs x * P x (φ x) x' * h x ^ 2 + πs x * P x (φ x) x' * h x' ^ 2) :=
      fun x x' ↦ by
        have hπ : 0 ≤ πs x * P x (φ x) x' :=
          mul_nonneg (hU.isProbDist_stationary.nonneg x) (hP.nonneg x (φ x) x')
        nlinarith [sq_nonneg (h x - h x')]
    refine (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun x' _ ↦ hpt x x').trans ?_
    simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have hs1 : ∑ x : S, ∑ x' : S, πs x * P x (φ x) x' * h x ^ 2 = ∑ x : S, πs x * h x ^ 2 :=
      Finset.sum_congr rfl fun x _ ↦ by
        rw [show ∑ x' : S, πs x * P x (φ x) x' * h x ^ 2 =
          πs x * h x ^ 2 * ∑ x' : S, P x (φ x) x' by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x' _ ↦ by ring,
          hP.sum_eq_one x (φ x), mul_one]
    have hs2 : ∑ x : S, ∑ x' : S, πs x * P x (φ x) x' * h x' ^ 2 = ∑ x' : S, πs x' * h x' ^ 2 := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x' _ ↦ by rw [← Finset.sum_mul, hstat x']
    rw [hs1, hs2]; linarith
  have h1 : y ⬝ᵥ (pbePolicyJacobian P γ ψ ϖ φ *ᵥ y) ≤
      -(1 - γ) * (y ⬝ᵥ (autocorrelationMatrix ψ ϖ *ᵥ y)) := by rw [hA_eq, hR_eq]; nlinarith
  linarith [mul_le_mul_of_nonneg_left (hR_lb y) (by linarith : 0 ≤ 1 - γ)]

/-- On-policy TD/PBE Jacobian is Hurwitz stable and nonsingular (`IsUnit`). -/
theorem isHurwitzStable_pbePolicyJacobian_of_onPolicy
    [Fintype S] [DecidableEq S] [Fintype A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) {φ : S → A}
    (hU : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix φ)).IsUnichain)
    (hR : (autocorrelationMatrix ψ
      (jointStationaryOfState hU.stationary (deterministicPolicyMatrix φ))).PosDef) :
    (pbePolicyJacobian P γ ψ
      (jointStationaryOfState hU.stationary (deterministicPolicyMatrix φ)) φ).IsHurwitzStable ∧
    IsUnit (pbePolicyJacobian P γ ψ
      (jointStationaryOfState hU.stationary (deterministicPolicyMatrix φ)) φ) := by
  obtain ⟨c_neg, hc_neg, hquad⟩ :=
    exists_neg_quadratic_pbePolicyJacobian_of_onPolicy hP hγ₀ hγ₁ ψ hU hR
  exact isHurwitzStable_of_neg_quadratic _ fun y hy ↦ by
    linarith [hquad y, mul_pos hc_neg (dotProduct_pos_of_ne_zero hy)]

/-- Policy Jacobian matrix
$A^{\mathrm{MSBE}}_\phi = -\mathbb{E}_\varpi[\zeta^\phi(Z) \zeta^\phi(Z)^\top]$ for MSBE-SGD. -/
noncomputable def msbePolicyJacobian [Fintype S] [Fintype A]
    (P : S → A → S → ℝ) (γ : ℝ) (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (ϖ : S × A → ℝ) (φ : S → A) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    -∑ z : S × A, ϖ z * msbeElig P γ ψ φ z.1 z.2 i * msbeElig P γ ψ φ z.1 z.2 j

/-- Entrywise evaluation of `msbePolicyJacobian`. -/
@[simp] lemma msbePolicyJacobian_apply [Fintype S] [Fintype A]
    (P : S → A → S → ℝ) (γ : ℝ) (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (ϖ : S × A → ℝ) (φ : S → A) (i j : Fin d) :
    msbePolicyJacobian P γ ψ ϖ φ i j =
      -∑ z : S × A, ϖ z * msbeElig P γ ψ φ z.1 z.2 i * msbeElig P γ ψ φ z.1 z.2 j := rfl

/-- Strict negative-definiteness of the on-policy MSBE Jacobian `msbePolicyJacobian`. -/
theorem exists_neg_quadratic_msbePolicyJacobian_of_onPolicy
    [Fintype S] [DecidableEq S] [Fintype A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) {φ : S → A}
    (hU : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix φ)).IsUnichain)
    (hR : (autocorrelationMatrix ψ
      (jointStationaryOfState hU.stationary (deterministicPolicyMatrix φ))).PosDef) :
    ∃ c_neg > (0 : ℝ), ∀ y : Fin d → ℝ,
      y ⬝ᵥ (msbePolicyJacobian P γ ψ
        (jointStationaryOfState hU.stationary (deterministicPolicyMatrix φ)) φ *ᵥ y) ≤
        -c_neg * (y ⬝ᵥ y) := by
  classical
  set πs := hU.stationary
  set ϖ := jointStationaryOfState πs (deterministicPolicyMatrix φ)
  obtain ⟨c₀, hc₀, hR_lb⟩ := exists_pos_quadratic_lower_bound_of_posDef hR
  refine ⟨(1 - γ) ^ 2 * c₀, mul_pos (sq_pos_of_pos (by linarith)) hc₀, fun y ↦ ?_⟩
  let ŷ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 y
  let h : S → ℝ := fun x ↦ ⟪ŷ, ψ (x, φ x)⟫_ℝ
  let Ph : S → ℝ := fun x ↦ ∑ x' : S, P x (φ x) x' * h x'
  have hR_eq : y ⬝ᵥ (autocorrelationMatrix ψ ϖ *ᵥ y) = ∑ x : S, πs x * h x ^ 2 := by
    have hq := dotProduct_autocorrelationMatrix_mulVec ψ ϖ ŷ
    change y ⬝ᵥ (autocorrelationMatrix ψ ϖ *ᵥ y) = _ at hq
    rw [hq, sum_jointStationary_det]
  have hM_eq : msbePolicyJacobian P γ ψ ϖ φ =
      -autocorrelationMatrix (fun z ↦ msbeElig P γ ψ φ z.1 z.2) ϖ := by
    ext i j; simp [msbePolicyJacobian_apply, autocorrelationMatrix_apply]
  have hA_eq : y ⬝ᵥ (msbePolicyJacobian P γ ψ ϖ φ *ᵥ y) =
      -∑ x : S, πs x * (h x - γ * Ph x) ^ 2 := by
    rw [hM_eq, Matrix.neg_mulVec, dotProduct_neg]; congr 1
    have hq := dotProduct_autocorrelationMatrix_mulVec (fun z ↦ msbeElig P γ ψ φ z.1 z.2) ϖ ŷ
    change y ⬝ᵥ _ = _ at hq; rw [hq, sum_jointStationary_det]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    congr 2
    rw [msbeElig_def, inner_sub_right, real_inner_smul_right, inner_sum]
    simp_rw [real_inner_smul_right]; rfl
  have hstat : ∀ x' : S, ∑ x : S, πs x * P x (φ x) x' = πs x' := fun x' ↦ by
    have hs := congr_fun ((isStationaryMeasure_iff ..).mp hU.isStationaryMeasure_stationary) x'
    simpa only [Matrix.vecMul, dotProduct, mdpPolicyTransitionMatrix_deterministicPolicyMatrix,
      πs] using hs
  have hjensen : ∀ x : S, Ph x ^ 2 ≤ ∑ x' : S, P x (φ x) x' * h x' ^ 2 := fun x ↦ by
    have hnn : 0 ≤ ∑ x' : S, P x (φ x) x' * (h x' - Ph x) ^ 2 :=
      Finset.sum_nonneg fun x' _ ↦ mul_nonneg (hP.nonneg x (φ x) x') (sq_nonneg _)
    have hexp : ∑ x' : S, P x (φ x) x' * (h x' - Ph x) ^ 2 =
        (∑ x' : S, P x (φ x) x' * h x' ^ 2) - Ph x ^ 2 := by
      simp_rw [show ∀ x' : S, P x (φ x) x' * (h x' - Ph x) ^ 2 =
          P x (φ x) x' * h x' ^ 2 - 2 * Ph x * (P x (φ x) x' * h x') +
            Ph x ^ 2 * P x (φ x) x' from fun x' ↦ by ring,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hP.sum_eq_one x (φ x)]
      dsimp [Ph]; ring
    linarith
  have hPh_norm : ∑ x : S, πs x * Ph x ^ 2 ≤ ∑ x : S, πs x * h x ^ 2 := by
    refine (Finset.sum_le_sum fun x _ ↦
      mul_le_mul_of_nonneg_left (hjensen x) (hU.isProbDist_stationary.nonneg x)).trans_eq ?_
    trans ∑ x : S, ∑ x' : S, πs x * P x (φ x) x' * h x' ^ 2
    · exact Finset.sum_congr rfl fun x _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x' _ ↦ by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x' _ ↦ by rw [← Finset.sum_mul, hstat x']
  have hcoercive : (1 - γ) ^ 2 * ∑ x : S, πs x * h x ^ 2 ≤
      ∑ x : S, πs x * (h x - γ * Ph x) ^ 2 := by
    have hpt : ∀ x : S, (1 - γ) * (πs x * h x ^ 2) - γ * (1 - γ) * (πs x * Ph x ^ 2) ≤
        πs x * (h x - γ * Ph x) ^ 2 := fun x ↦ by
      have hid : πs x * (h x - γ * Ph x) ^ 2 -
          ((1 - γ) * (πs x * h x ^ 2) - γ * (1 - γ) * (πs x * Ph x ^ 2)) =
          γ * πs x * (h x - Ph x) ^ 2 := by ring
      linarith [mul_nonneg (mul_nonneg hγ₀ (hU.isProbDist_stationary.nonneg x))
        (sq_nonneg (h x - Ph x))]
    have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦ hpt x
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    have hmul := mul_le_mul_of_nonneg_left hPh_norm (mul_nonneg hγ₀ (by linarith : 0 ≤ 1 - γ))
    nlinarith
  rw [hA_eq]
  have hlb : (1 - γ) ^ 2 * (c₀ * (y ⬝ᵥ y)) ≤ (1 - γ) ^ 2 * ∑ x : S, πs x * h x ^ 2 := by
    rw [← hR_eq]; exact mul_le_mul_of_nonneg_left (hR_lb y) (sq_nonneg _)
  linarith

/-- On-policy MSBE Jacobian is Hurwitz stable and nonsingular (`IsUnit`). -/
theorem isHurwitzStable_msbePolicyJacobian_of_onPolicy
    [Fintype S] [DecidableEq S] [Fintype A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) {φ : S → A}
    (hU : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix φ)).IsUnichain)
    (hR : (autocorrelationMatrix ψ
      (jointStationaryOfState hU.stationary (deterministicPolicyMatrix φ))).PosDef) :
    (msbePolicyJacobian P γ ψ
      (jointStationaryOfState hU.stationary (deterministicPolicyMatrix φ)) φ).IsHurwitzStable ∧
    IsUnit (msbePolicyJacobian P γ ψ
      (jointStationaryOfState hU.stationary (deterministicPolicyMatrix φ)) φ) := by
  obtain ⟨c_neg, hc_neg, hquad⟩ :=
    exists_neg_quadratic_msbePolicyJacobian_of_onPolicy hP hγ₀ hγ₁ ψ hU hR
  exact isHurwitzStable_of_neg_quadratic _ fun y hy ↦ by
    linarith [hquad y, mul_pos hc_neg (dotProduct_pos_of_ne_zero hy)]

/-- Local exponential asymptotic stability of an equilibrium `θ₀` for the mean-flow ODE
$\dot{x} = f(x)$ on $[0, \infty)$. -/
def IsLocallyExpStableEq
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ₀ : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ δ > (0 : ℝ), ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
    ∀ x : ℝ → EuclideanSpace ℝ (Fin d), ContinuousOn x (Set.Ici 0) →
      (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (f (x t)) (Set.Ici 0) t) →
      ‖x 0 - θ₀‖ < δ →
      ∀ t ≥ (0 : ℝ), ‖x t - θ₀‖ ≤ K * Real.exp (-α * t) * ‖x 0 - θ₀‖

/-- Unfolding lemma for `IsLocallyExpStableEq`. -/
@[simp] lemma isLocallyExpStableEq_def
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ₀ : EuclideanSpace ℝ (Fin d)) :
    IsLocallyExpStableEq f θ₀ ↔
      ∃ δ > (0 : ℝ), ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
        ∀ x : ℝ → EuclideanSpace ℝ (Fin d), ContinuousOn x (Set.Ici 0) →
          (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (f (x t)) (Set.Ici 0) t) →
          ‖x 0 - θ₀‖ < δ →
          ∀ t ≥ (0 : ℝ), ‖x t - θ₀‖ ≤ K * Real.exp (-α * t) * ‖x 0 - θ₀‖ :=
  Iff.rfl

/-- Banach-contraction root existence on a closed ball around `θ₀` when `f` has Fréchet
derivatives uniformly close to a nonsingular matrix `A₀`. -/
theorem exists_zero_on_closedBall_of_hasFDerivAt_close
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θ₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    {A₀ : Matrix (Fin d) (Fin d) ℝ} (hA₀ : IsUnit A₀)
    (hderiv : ∀ θ ∈ Metric.closedBall θ₀ r,
      ∃ L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
        HasFDerivAt f L θ ∧
        ‖L - toEuclideanCLM (𝕜 := ℝ) A₀‖ ≤
          1 / (2 * (‖toEuclideanCLM (𝕜 := ℝ) A₀⁻¹‖ + 1)))
    (hf0 : ‖f θ₀‖ ≤ r / (2 * (‖toEuclideanCLM (𝕜 := ℝ) A₀⁻¹‖ + 1))) :
    ∃ θ : EuclideanSpace ℝ (Fin d), θ ∈ Metric.closedBall θ₀ r ∧ f θ = 0 := by
  classical
  let T₀ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    toEuclideanCLM (𝕜 := ℝ) A₀⁻¹
  let A₀_op : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    toEuclideanCLM (𝕜 := ℝ) A₀
  have hA₀_det : A₀.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A₀).mp hA₀).ne_zero
  have hT₀A₀ : T₀.comp A₀_op = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
    ext1 x
    ext i
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, T₀, A₀_op,
      Matrix.toEuclideanCLM_apply_apply]
    change ∑ j : Fin d, A₀⁻¹ i j * ∑ k : Fin d, A₀ j k * x.ofLp k = x.ofLp i
    have hmul : A₀⁻¹ * A₀ = 1 :=
      Matrix.nonsing_inv_mul A₀ ((Matrix.isUnit_iff_isUnit_det A₀).mp hA₀)
    have hid : ∑ j : Fin d, A₀⁻¹ i j * ∑ k : Fin d, A₀ j k * x.ofLp k =
        ∑ k : Fin d, (A₀⁻¹ * A₀) i k * x.ofLp k := by
      simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.mul_apply, Finset.sum_mul]
    rw [hid, hmul]; simp [Matrix.one_apply]
  have hA₀T₀ : A₀_op.comp T₀ = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
    ext1 x
    exact Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hA₀_det x
  let G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun θ ↦ θ - T₀ (f θ)
  choose Df hDf hDf_close using fun θ (hθ : θ ∈ Metric.closedBall θ₀ r) ↦ hderiv θ hθ
  let Df' : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := fun θ ↦
    if hθ : θ ∈ Metric.closedBall θ₀ r then Df θ hθ else 0
  have hG_deriv : ∀ θ ∈ Metric.closedBall θ₀ r,
      HasFDerivWithinAt G (ContinuousLinearMap.id ℝ _ - T₀.comp (Df' θ))
        (Metric.closedBall θ₀ r) θ := fun θ hθ ↦ by
    have hDf' : Df' θ = Df θ hθ := by simp only [Df', hθ, ↓reduceDIte]
    rw [hDf']
    exact ((hasFDerivAt_id θ).sub (T₀.hasFDerivAt.comp θ (hDf θ hθ))).hasFDerivWithinAt
  have hDG_norm : ∀ θ ∈ Metric.closedBall θ₀ r,
      ‖ContinuousLinearMap.id ℝ _ - T₀.comp (Df' θ)‖ ≤ (1 / 2 : ℝ) := fun θ hθ ↦ by
    have hDf' : Df' θ = Df θ hθ := by simp only [Df', hθ, ↓reduceDIte]
    rw [hDf']
    have hid : ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - T₀.comp (Df θ hθ) =
        T₀.comp (A₀_op - Df θ hθ) := by rw [ContinuousLinearMap.comp_sub, hT₀A₀]
    rw [hid]
    calc ‖T₀.comp (A₀_op - Df θ hθ)‖
        ≤ ‖T₀‖ * ‖A₀_op - Df θ hθ‖ := T₀.opNorm_comp_le _
      _ ≤ (‖T₀‖ + 1) * (1 / (2 * (‖T₀‖ + 1))) := by
          rw [norm_sub_rev]; exact mul_le_mul (by linarith) (hDf_close θ hθ) (norm_nonneg _)
            (by positivity)
      _ = 1 / 2 := by
          have hne : ‖T₀‖ + 1 ≠ 0 := by positivity
          field_simp [hne]
  have hG_lip : ∀ x ∈ Metric.closedBall θ₀ r, ∀ y ∈ Metric.closedBall θ₀ r,
      ‖G x - G y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := fun x hx y hy ↦ by
    refine (convex_closedBall θ₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      hG_deriv hDG_norm hy hx
  have hG_maps : Set.MapsTo G (Metric.closedBall θ₀ r) (Metric.closedBall θ₀ r) := fun θ hθ ↦ by
    have hθ0_mem : θ₀ ∈ Metric.closedBall θ₀ r := Metric.mem_closedBall_self hr.le
    have h1 := hG_lip θ hθ θ₀ hθ0_mem
    have hθ_r : ‖θ - θ₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hθ
    have hG0 : ‖G θ₀ - θ₀‖ ≤ r / 2 := by
      have heq : G θ₀ - θ₀ = -(T₀ (f θ₀)) := by simp [G]
      rw [heq, norm_neg]
      calc ‖T₀ (f θ₀)‖ ≤ ‖T₀‖ * ‖f θ₀‖ := T₀.le_opNorm _
        _ ≤ (‖T₀‖ + 1) * (r / (2 * (‖T₀‖ + 1))) :=
            mul_le_mul (by linarith) hf0 (norm_nonneg _) (by positivity)
        _ = r / 2 := by
            have hne : ‖T₀‖ + 1 ≠ 0 := by positivity
            field_simp [hne]
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc ‖G θ - θ₀‖ ≤ ‖G θ - G θ₀‖ + ‖G θ₀ - θ₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (1 / 2 : ℝ) * r + r / 2 := add_le_add (h1.trans (mul_le_mul_of_nonneg_left hθ_r
          (by norm_num))) hG0
      _ = r := by ring
  have hcontr : ContractingWith (1 / 2 : ℝ≥0)
      (hG_maps.restrict G (Metric.closedBall θ₀ r) (Metric.closedBall θ₀ r)) := by
    refine ⟨by norm_num, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simpa [Subtype.dist_eq, dist_eq_norm] using hG_lip x.1 x.2 y.1 y.2
  have hθ0_mem : θ₀ ∈ Metric.closedBall θ₀ r := Metric.mem_closedBall_self hr.le
  obtain ⟨θ, hθ_mem, hθ_fix, _⟩ := hcontr.exists_fixedPoint' Metric.isClosed_closedBall.isComplete
    hG_maps hθ0_mem (edist_ne_top θ₀ (G θ₀))
  refine ⟨θ, hθ_mem, ?_⟩
  have hT0 : T₀ (f θ) = 0 := by
    have hfix : θ - T₀ (f θ) = θ := hθ_fix
    have h1 := congr_arg (fun v ↦ θ - v) hfix
    simpa using h1
  calc f θ = (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) (f θ) := rfl
    _ = (A₀_op.comp T₀) (f θ) := by rw [hA₀T₀]
    _ = A₀_op (T₀ (f θ)) := rfl
    _ = 0 := by rw [hT0, map_zero]

end HurwitzAndJacobians

end Papers.arxiv_2602_06146
