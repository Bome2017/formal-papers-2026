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

public import PaperLib.Probability.WassersteinCLT.Basic
public import Papers.arxiv_2602_06146.Stability
public import TauCeti.Geometry.RealAnalytic.Semianalytic.Basic

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Analytic.IsolatedZeros

/-!
# One-Dimensional Real-Analytic Extensions, Semianalyticity, and Finite Roots

One-dimensional real-analytic extensions `tamedPbeMeanFlow1DPlus` ($f_+$) and
`tamedPbeMeanFlow1DMinus` ($f_-$), semianalyticity of $\{t \in \mathbb{R} : c \le \bar{f}(t)^2\}$,
and finiteness/boundedness of the 1D equilibrium set $\Theta^*$ (`arXiv:2602.06146v1`,
Section 3.3), under standard Lean axioms, identifying $\mathbb{R}$ and
$\mathbb{R}^1$ via `ProbabilityTheory.euclideanSpaceFinOneEquiv`.

## Main declarations

* `bellmanResidualPlus`, `bellmanResidualMinus`, `tamedPbeMeanFlow1DPlus`,
  `tamedPbeMeanFlow1DMinus`, `isSemianalytic_setOf_tamedPbeMeanFlow_sq_ge`,
  `isSemianalytic_setOf_tamedPbeMeanFlow_norm_sq_ge`,
  `isSemianalytic_setOf_tamedPbeMeanFlow_eq_zero_1D`, `prop_ben99_finite_roots`.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2602_06146

/-! ### 1. One-Dimensional Coordinate Helpers via `euclideanSpaceFinOneEquiv` -/

section OneDimEmbedding

private lemma inner_euclideanSpaceFinOneEquiv (t : ℝ) (v : EuclideanSpace ℝ (Fin 1)) :
    ⟪euclideanSpaceFinOneEquiv t, v⟫_ℝ = t * v 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_one]
  simp [euclideanSpaceFinOneEquiv_apply, mul_comm]

/-- Linear $Q$-function along `euclideanSpaceFinOneEquiv`. -/
lemma linearQ_euclideanSpaceFinOneEquiv {S A : Type*}
    (ψ : S × A → EuclideanSpace ℝ (Fin 1))
    (t : ℝ) (x : S) (u : A) :
    linearQ ψ (euclideanSpaceFinOneEquiv t) x u = t * ψ (x, u) 0 :=
  inner_euclideanSpaceFinOneEquiv t (ψ (x, u))

/-- On $[0, \infty)$, `minQ` equals $t \cdot \min_u \psi(x, u)_0$. -/
lemma minQ_euclideanSpaceFinOneEquiv_of_nonneg {S A : Type*} [Fintype A] [Nonempty A]
    (ψ : S × A → EuclideanSpace ℝ (Fin 1)) {t : ℝ} (ht : 0 ≤ t) (x : S) :
    minQ ψ (euclideanSpaceFinOneEquiv t) x =
      t * univ.inf' univ_nonempty (fun u : A ↦ ψ (x, u) 0) := by
  apply le_antisymm
  · obtain ⟨u₀, _, hu₀⟩ := Finset.exists_mem_eq_inf' univ_nonempty (fun u : A ↦ ψ (x, u) 0)
    exact (minQ_le ψ (euclideanSpaceFinOneEquiv t) x u₀).trans_eq
      (by rw [linearQ_euclideanSpaceFinOneEquiv, hu₀])
  · rw [le_minQ_iff]; intro u; rw [linearQ_euclideanSpaceFinOneEquiv]
    exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ (mem_univ u)) ht

/-- On $(-\infty, 0]$, `minQ` equals $t \cdot \max_u \psi(x, u)_0$. -/
lemma minQ_euclideanSpaceFinOneEquiv_of_nonpos {S A : Type*} [Fintype A] [Nonempty A]
    (ψ : S × A → EuclideanSpace ℝ (Fin 1)) {t : ℝ} (ht : t ≤ 0) (x : S) :
    minQ ψ (euclideanSpaceFinOneEquiv t) x =
      t * univ.sup' univ_nonempty (fun u : A ↦ ψ (x, u) 0) := by
  apply le_antisymm
  · obtain ⟨u₀, _, hu₀⟩ := Finset.exists_mem_eq_sup' univ_nonempty (fun u : A ↦ ψ (x, u) 0)
    exact (minQ_le ψ (euclideanSpaceFinOneEquiv t) x u₀).trans_eq
      (by rw [linearQ_euclideanSpaceFinOneEquiv, hu₀])
  · rw [le_minQ_iff]; intro u; rw [linearQ_euclideanSpaceFinOneEquiv]
    exact mul_le_mul_of_nonpos_left (Finset.le_sup' (fun v : A ↦ ψ (x, v) 0) (mem_univ u)) ht

end OneDimEmbedding

/-! ### 2. Global Real-Analytic Extensions on ℝ -/

/-- Affine extension of the 1D Bellman residual agreeing with `bellmanResidual` on $[0, \infty)$. -/
noncomputable def bellmanResidualPlus {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin 1)) (t : ℝ) (x : S) (u : A) : ℝ :=
  -(t * ψ (x, u) 0) + c x u +
    γ * ∑ x' : S, P x u x' * (t * univ.inf' univ_nonempty (fun v : A ↦ ψ (x', v) 0))

/-- Pointwise evaluation of `bellmanResidualPlus`. -/
@[simp] lemma bellmanResidualPlus_apply {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin 1)) (t : ℝ) (x : S) (u : A) :
    bellmanResidualPlus P c γ ψ t x u = -(t * ψ (x, u) 0) + c x u +
      γ * ∑ x' : S, P x u x' * (t * univ.inf' univ_nonempty (fun v : A ↦ ψ (x', v) 0)) := by
  unfold bellmanResidualPlus; rfl

/-- Affine extension of the 1D Bellman residual matching `bellmanResidual` on $(-\infty, 0]$. -/
noncomputable def bellmanResidualMinus {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin 1)) (t : ℝ) (x : S) (u : A) : ℝ :=
  -(t * ψ (x, u) 0) + c x u +
    γ * ∑ x' : S, P x u x' * (t * univ.sup' univ_nonempty (fun v : A ↦ ψ (x', v) 0))

/-- Pointwise evaluation of `bellmanResidualMinus`. -/
@[simp] lemma bellmanResidualMinus_apply {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin 1)) (t : ℝ) (x : S) (u : A) :
    bellmanResidualMinus P c γ ψ t x u = -(t * ψ (x, u) 0) + c x u +
      γ * ∑ x' : S, P x u x' * (t * univ.sup' univ_nonempty (fun v : A ↦ ψ (x', v) 0)) := by
  unfold bellmanResidualMinus; rfl

/-- On $[0, \infty)$, `bellmanResidual` agrees with `bellmanResidualPlus`. -/
lemma bellmanResidual_euclideanSpaceFinOneEquiv_of_nonneg
    {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ) (ψ : S × A → EuclideanSpace ℝ (Fin 1))
    {t : ℝ} (ht : 0 ≤ t) (x : S) (u : A) :
    bellmanResidual P c γ ψ (euclideanSpaceFinOneEquiv t) x u =
      bellmanResidualPlus P c γ ψ t x u := by
  rw [bellmanResidual_def, bellmanResidualPlus_apply, linearQ_euclideanSpaceFinOneEquiv]
  simp_rw [minQ_euclideanSpaceFinOneEquiv_of_nonneg ψ ht]

/-- On $(-\infty, 0]$, `bellmanResidual` agrees with `bellmanResidualMinus`. -/
lemma bellmanResidual_euclideanSpaceFinOneEquiv_of_nonpos
    {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ) (ψ : S × A → EuclideanSpace ℝ (Fin 1))
    {t : ℝ} (ht : t ≤ 0) (x : S) (u : A) :
    bellmanResidual P c γ ψ (euclideanSpaceFinOneEquiv t) x u =
      bellmanResidualMinus P c γ ψ t x u := by
  rw [bellmanResidual_def, bellmanResidualMinus_apply, linearQ_euclideanSpaceFinOneEquiv]
  simp_rw [minQ_euclideanSpaceFinOneEquiv_of_nonpos ψ ht]

private lemma analyticOnNhd_matrix_det {S : Type*} [Fintype S] [DecidableEq S]
    {A : ℝ → Matrix S S ℝ} {U : Set ℝ} (hA : ∀ i j : S, AnalyticOnNhd ℝ (fun t ↦ A t i j) U) :
    AnalyticOnNhd ℝ (fun t ↦ (A t).det) U := by
  rw [show (fun t ↦ (A t).det) = fun t ↦ ∑ σ : Equiv.Perm S, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ∏ i : S, A t (σ i) i from funext fun t ↦ by
    rw [Matrix.det_apply]
    exact Finset.sum_congr rfl fun σ _ ↦ by rw [Units.smul_def, zsmul_eq_mul]]
  exact Finset.analyticOnNhd_fun_sum univ fun σ _ ↦
    analyticOnNhd_const.mul (Finset.analyticOnNhd_fun_prod univ fun i _ ↦ hA (σ i) i)

private lemma analyticOnNhd_matrix_adjugate {S : Type*} [Fintype S] [DecidableEq S]
    {A : ℝ → Matrix S S ℝ} {U : Set ℝ}
    (hA : ∀ i j : S, AnalyticOnNhd ℝ (fun t ↦ A t i j) U) (i j : S) :
    AnalyticOnNhd ℝ (fun t ↦ (A t).adjugate i j) U := by
  rw [show (fun t ↦ (A t).adjugate i j) = fun t ↦ ((A t).updateRow j (Pi.single i 1)).det from
    funext fun t ↦ Matrix.adjugate_apply (A t) i j]
  refine analyticOnNhd_matrix_det fun r c ↦ ?_
  by_cases hr : r = j
  · subst hr; simp_rw [Matrix.updateRow_self]; exact analyticOnNhd_const
  · simp_rw [Matrix.updateRow_ne hr]; exact hA r c

private lemma analyticAt_real_sqrt {c : ℝ} (hc : 0 < c) : AnalyticAt ℝ Real.sqrt c := by
  have hpow : AnalyticAt ℝ (fun x : ℝ ↦ √c * (1 + (x - c) / c) ^ ((1 : ℝ) / 2)) c :=
    analyticAt_const.mul
      ((Real.one_add_rpow_hasFPowerSeriesAt_zero (a := (1 : ℝ) / 2)).analyticAt.comp_of_eq
        ((analyticAt_id.sub analyticAt_const).div analyticAt_const hc.ne') (by simp))
  refine hpow.congr (Filter.eventually_of_mem (Ioi_mem_nhds hc) fun x hx ↦ ?_)
  dsimp only
  rw [show 1 + (x - c) / c = x / c by field_simp [hc.ne']; ring, Real.sqrt_eq_rpow,
    Real.sqrt_eq_rpow, Real.div_rpow hx.le hc.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hc _).ne']

/-- Real-analyticity of $t \mapsto \kappa / \sqrt{1 + t^2}$ on $\mathbb{R}$. -/
lemma analyticOnNhd_tamedInvTemp_euclideanSpaceFinOneEquiv (κ : ℝ) :
    AnalyticOnNhd ℝ (fun t : ℝ ↦ tamedInvTemp κ (euclideanSpaceFinOneEquiv t)) Set.univ := by
  rw [show (fun t : ℝ ↦ tamedInvTemp κ (euclideanSpaceFinOneEquiv t)) =
      fun t ↦ κ / Real.sqrt (1 + t ^ 2) from
    funext fun t ↦ by
      rw [tamedInvTemp_def, euclideanSpaceFinOneEquiv.norm_map, Real.norm_eq_abs, sq_abs]]
  exact analyticOnNhd_const.div (fun t _ ↦ AnalyticAt.comp (g := Real.sqrt)
    (f := fun x : ℝ ↦ 1 + x ^ 2) (analyticAt_real_sqrt (by positivity))
    ((analyticOnNhd_const.add (analyticOnNhd_id.pow 2)) t (mem_univ t)))
    fun t _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne'

/-- Real-analyticity of the tamed Gibbs policy along `euclideanSpaceFinOneEquiv`. -/
lemma analyticOnNhd_tamedGibbsPolicy_euclideanSpaceFinOneEquiv
    {S A : Type*} [Fintype A] [Nonempty A]
    (ψ : S × A → EuclideanSpace ℝ (Fin 1)) (ν : A → ℝ) (ε κ : ℝ) (x : S) (u : A) :
    AnalyticOnNhd ℝ
      (fun t : ℝ ↦ tamedGibbsPolicy ψ ν ε κ (euclideanSpaceFinOneEquiv t) x u) Set.univ := by
  have hexp (u' : A) : AnalyticOnNhd ℝ (fun t : ℝ ↦
      Real.exp (-(tamedInvTemp κ (euclideanSpaceFinOneEquiv t) *
        linearQ ψ (euclideanSpaceFinOneEquiv t) x u'))) Set.univ :=
    ((analyticOnNhd_tamedInvTemp_euclideanSpaceFinOneEquiv κ).mul (by
      simp_rw [linearQ_euclideanSpaceFinOneEquiv]; exact analyticOnNhd_id.mul analyticOnNhd_const)
      ).neg.rexp
  have hcore : AnalyticOnNhd ℝ
      (fun t : ℝ ↦ tamedGibbsCore ψ κ (euclideanSpaceFinOneEquiv t) x u) Set.univ := by
    simp_rw [tamedGibbsCore_apply]
    exact (hexp u).div (Finset.analyticOnNhd_fun_sum univ fun u' _ ↦ hexp u') fun t _ ↦
      (Finset.sum_pos (fun u' _ ↦ Real.exp_pos _) univ_nonempty).ne'
  simp_rw [tamedGibbsPolicy_apply]; exact (analyticOnNhd_const.mul hcore).add analyticOnNhd_const

private lemma analyticOnNhd_affineBellman {S A : Type*} [Fintype S]
    (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin 1)) (m : S → ℝ) (x : S) (u : A) :
    AnalyticOnNhd ℝ (fun t : ℝ ↦
      -(t * ψ (x, u) 0) + c x u + γ * ∑ x' : S, P x u x' * (t * m x')) Set.univ :=
  ((analyticOnNhd_id.mul analyticOnNhd_const).neg.add analyticOnNhd_const).add
    (analyticOnNhd_const.mul (Finset.analyticOnNhd_fun_sum univ fun _ _ ↦
      analyticOnNhd_const.mul (analyticOnNhd_id.mul analyticOnNhd_const)))

section MeanFlow1D

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]

/-- Globally real-analytic extension $f_+$ matching the 1D tamed PBE mean flow on $[0, \infty)$. -/
noncomputable def tamedPbeMeanFlow1DPlus (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin 1)) (ν : A → ℝ) (ε κ : ℝ) (t : ℝ) : ℝ :=
  ∑ z : S × A, (tamedJointStationary P ψ ν ε κ (euclideanSpaceFinOneEquiv t) z *
    bellmanResidualPlus P c γ ψ t z.1 z.2) * ψ z 0

/-- Definitional formula for `tamedPbeMeanFlow1DPlus`. -/
lemma tamedPbeMeanFlow1DPlus_def (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin 1)) (ν : A → ℝ) (ε κ : ℝ) :
    tamedPbeMeanFlow1DPlus P c γ ψ ν ε κ = fun t : ℝ ↦ ∑ z : S × A,
      (tamedJointStationary P ψ ν ε κ (euclideanSpaceFinOneEquiv t) z *
        bellmanResidualPlus P c γ ψ t z.1 z.2) * ψ z 0 := by unfold tamedPbeMeanFlow1DPlus; rfl

/-- Pointwise evaluation of `tamedPbeMeanFlow1DPlus`. -/
@[simp] lemma tamedPbeMeanFlow1DPlus_apply (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin 1)) (ν : A → ℝ) (ε κ t : ℝ) :
    tamedPbeMeanFlow1DPlus P c γ ψ ν ε κ t = ∑ z : S × A,
      (tamedJointStationary P ψ ν ε κ (euclideanSpaceFinOneEquiv t) z *
        bellmanResidualPlus P c γ ψ t z.1 z.2) * ψ z 0 := by unfold tamedPbeMeanFlow1DPlus; rfl

/-- Globally real-analytic extension $f_-$ matching the 1D tamed PBE mean flow on $(-\infty, 0]$. -/
noncomputable def tamedPbeMeanFlow1DMinus (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin 1)) (ν : A → ℝ) (ε κ : ℝ) (t : ℝ) : ℝ :=
  ∑ z : S × A, (tamedJointStationary P ψ ν ε κ (euclideanSpaceFinOneEquiv t) z *
    bellmanResidualMinus P c γ ψ t z.1 z.2) * ψ z 0

/-- Definitional formula for `tamedPbeMeanFlow1DMinus`. -/
lemma tamedPbeMeanFlow1DMinus_def (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin 1)) (ν : A → ℝ) (ε κ : ℝ) :
    tamedPbeMeanFlow1DMinus P c γ ψ ν ε κ = fun t : ℝ ↦ ∑ z : S × A,
      (tamedJointStationary P ψ ν ε κ (euclideanSpaceFinOneEquiv t) z *
        bellmanResidualMinus P c γ ψ t z.1 z.2) * ψ z 0 := by unfold tamedPbeMeanFlow1DMinus; rfl

/-- Pointwise evaluation of `tamedPbeMeanFlow1DMinus`. -/
@[simp] lemma tamedPbeMeanFlow1DMinus_apply (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin 1)) (ν : A → ℝ) (ε κ t : ℝ) :
    tamedPbeMeanFlow1DMinus P c γ ψ ν ε κ t = ∑ z : S × A,
      (tamedJointStationary P ψ ν ε κ (euclideanSpaceFinOneEquiv t) z *
        bellmanResidualMinus P c γ ψ t z.1 z.2) * ψ z 0 := by unfold tamedPbeMeanFlow1DMinus; rfl

private lemma tamedPbeMeanFlow_euclideanSpaceFinOneEquiv_coord_zero
    (P : S → A → S → ℝ) (c : S → A → ℝ)
    (γ : ℝ) (ψ : S × A → EuclideanSpace ℝ (Fin 1)) (ν : A → ℝ) (ε κ t : ℝ) :
    tamedPbeMeanFlow P c γ ψ ν ε κ (euclideanSpaceFinOneEquiv t) 0 = ∑ z : S × A,
      (tamedJointStationary P ψ ν ε κ (euclideanSpaceFinOneEquiv t) z *
        bellmanResidual P c γ ψ (euclideanSpaceFinOneEquiv t) z.1 z.2) * ψ z 0 := by
  rw [show tamedPbeMeanFlow P c γ ψ ν ε κ (euclideanSpaceFinOneEquiv t) 0 =
      ⟪euclideanSpaceFinOneEquiv 1,
        tamedPbeMeanFlow P c γ ψ ν ε κ (euclideanSpaceFinOneEquiv t)⟫_ℝ from by
    rw [inner_euclideanSpaceFinOneEquiv, one_mul], tamedPbeMeanFlow_def, pbeMeanFlow_def, inner_sum]
  exact Finset.sum_congr rfl fun z _ ↦ by
    rw [real_inner_smul_right, inner_euclideanSpaceFinOneEquiv, one_mul]

/-- On $[0, \infty)$, `tamedPbeMeanFlow1DPlus` agrees with coordinate `0` of `tamedPbeMeanFlow`. -/
lemma tamedPbeMeanFlow1DPlus_eq_of_nonneg (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin 1)) (ν : A → ℝ) (ε κ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    tamedPbeMeanFlow1DPlus P c γ ψ ν ε κ t =
      tamedPbeMeanFlow P c γ ψ ν ε κ (euclideanSpaceFinOneEquiv t) 0 := by
  rw [tamedPbeMeanFlow_euclideanSpaceFinOneEquiv_coord_zero, tamedPbeMeanFlow1DPlus_apply]
  exact Finset.sum_congr rfl fun z _ ↦ by
    rw [bellmanResidual_euclideanSpaceFinOneEquiv_of_nonneg P c γ ψ ht]

/-- On $(-\infty, 0]$, `tamedPbeMeanFlow1DMinus` matches coordinate `0` of `tamedPbeMeanFlow`. -/
lemma tamedPbeMeanFlow1DMinus_eq_of_nonpos (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin 1)) (ν : A → ℝ) (ε κ : ℝ) {t : ℝ} (ht : t ≤ 0) :
    tamedPbeMeanFlow1DMinus P c γ ψ ν ε κ t =
      tamedPbeMeanFlow P c γ ψ ν ε κ (euclideanSpaceFinOneEquiv t) 0 := by
  rw [tamedPbeMeanFlow_euclideanSpaceFinOneEquiv_coord_zero, tamedPbeMeanFlow1DMinus_apply]
  exact Finset.sum_congr rfl fun z _ ↦ by
    rw [bellmanResidual_euclideanSpaceFinOneEquiv_of_nonpos P c γ ψ ht]

/-- Real-analyticity of `tamedJointStationary` along `euclideanSpaceFinOneEquiv`. -/
lemma analyticOnNhd_tamedJointStationary_euclideanSpaceFinOneEquiv {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (ψ : S × A → EuclideanSpace ℝ (Fin 1)) {ν : A → ℝ}
    (hν : IsProbDist ν) (hU : (mdpPolicyTransitionMatrix P (obliviousPolicyMatrix ν)).IsUnichain)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (κ : ℝ) (z : S × A) :
    AnalyticOnNhd ℝ
      (fun t : ℝ ↦ tamedJointStationary P ψ ν ε κ (euclideanSpaceFinOneEquiv t) z) Set.univ := by
  let A_mat : ℝ → Matrix S S ℝ := fun t ↦
    1 - tamedStateMatrix P ψ ν ε κ (euclideanSpaceFinOneEquiv t) + Matrix.of fun _ _ : S ↦ (1 : ℝ)
  have hSmat (r c : S) : AnalyticOnNhd ℝ
      (fun t ↦ tamedStateMatrix P ψ ν ε κ (euclideanSpaceFinOneEquiv t) r c) Set.univ := by
    rw [show (fun t ↦ tamedStateMatrix P ψ ν ε κ (euclideanSpaceFinOneEquiv t) r c) = fun t ↦
        ∑ u : A, P r u c * tamedGibbsPolicy ψ ν ε κ (euclideanSpaceFinOneEquiv t) r u from
      funext fun t ↦
        mdpPolicyTransitionMatrix_apply P (tamedGibbsPolicy ψ ν ε κ (euclideanSpaceFinOneEquiv t))
          r c]
    exact Finset.analyticOnNhd_fun_sum univ fun u _ ↦
      analyticOnNhd_const.mul
        (analyticOnNhd_tamedGibbsPolicy_euclideanSpaceFinOneEquiv ψ ν ε κ r u)
  have hA_mat : ∀ r c : S, AnalyticOnNhd ℝ (fun t ↦ A_mat t r c) Set.univ := fun r c ↦
    (show (fun t ↦ A_mat t r c) = fun t ↦ (1 : Matrix S S ℝ) r c -
        tamedStateMatrix P ψ ν ε κ (euclideanSpaceFinOneEquiv t) r c + (1 : ℝ) from
      by ext t; simp [A_mat]) ▸
      ((analyticOnNhd_const.sub (hSmat r c)).add analyticOnNhd_const)
  have hstat : AnalyticOnNhd ℝ
      (fun t ↦ tamedStateStationary P ψ ν ε κ (euclideanSpaceFinOneEquiv t) z.1) Set.univ :=
    (show (fun t ↦ tamedStateStationary P ψ ν ε κ (euclideanSpaceFinOneEquiv t) z.1) =
        fun t ↦ (∑ i : S, (A_mat t).adjugate i z.1) / (A_mat t).det from funext fun t ↦
      tamedStateStationary_eq_sum_adjugate_div_det P ψ ν ε κ (euclideanSpaceFinOneEquiv t) z.1) ▸
      (Finset.analyticOnNhd_fun_sum univ fun i _ ↦
        analyticOnNhd_matrix_adjugate hA_mat i z.1).div (analyticOnNhd_matrix_det hA_mat) fun t _ ↦
        det_one_sub_tamedStateMatrix_add_ones_ne_zero hP ψ hν hU hε₀ hε₁ κ
          (euclideanSpaceFinOneEquiv t)
  exact hstat.mul (analyticOnNhd_tamedGibbsPolicy_euclideanSpaceFinOneEquiv ψ ν ε κ z.1 z.2)

private lemma analyticOnNhd_tamedPbeMeanFlow1D_of_res {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (ψ : S × A → EuclideanSpace ℝ (Fin 1)) {ν : A → ℝ}
    (hν : IsProbDist ν) (hU : (mdpPolicyTransitionMatrix P (obliviousPolicyMatrix ν)).IsUnichain)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (κ : ℝ) (res : ℝ → S → A → ℝ)
    (hres : ∀ x u, AnalyticOnNhd ℝ (fun t ↦ res t x u) Set.univ) :
    AnalyticOnNhd ℝ (fun t : ℝ ↦ ∑ z : S × A,
      (tamedJointStationary P ψ ν ε κ (euclideanSpaceFinOneEquiv t) z * res t z.1 z.2) *
        ψ z 0) Set.univ :=
  Finset.analyticOnNhd_fun_sum univ fun z _ ↦
    ((analyticOnNhd_tamedJointStationary_euclideanSpaceFinOneEquiv
      hP ψ hν hU hε₀ hε₁ κ z).mul (hres z.1 z.2)).mul analyticOnNhd_const

/-- Global real-analyticity of `tamedPbeMeanFlow1DPlus` ($f_+$) on $\mathbb{R}$. -/
theorem analyticOnNhd_tamedPbeMeanFlow1DPlus {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (c : S → A → ℝ) (γ : ℝ) (ψ : S × A → EuclideanSpace ℝ (Fin 1)) {ν : A → ℝ}
    (hν : IsProbDist ν) (hU : (mdpPolicyTransitionMatrix P (obliviousPolicyMatrix ν)).IsUnichain)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (κ : ℝ) :
    AnalyticOnNhd ℝ (tamedPbeMeanFlow1DPlus P c γ ψ ν ε κ) Set.univ :=
  tamedPbeMeanFlow1DPlus_def P c γ ψ ν ε κ ▸ analyticOnNhd_tamedPbeMeanFlow1D_of_res
    hP ψ hν hU hε₀ hε₁ κ (bellmanResidualPlus P c γ ψ) fun x u ↦ by
      simp only [bellmanResidualPlus_apply]; exact analyticOnNhd_affineBellman P c γ ψ _ x u

/-- Global real-analyticity of `tamedPbeMeanFlow1DMinus` ($f_-$) on $\mathbb{R}$. -/
theorem analyticOnNhd_tamedPbeMeanFlow1DMinus {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (c : S → A → ℝ) (γ : ℝ) (ψ : S × A → EuclideanSpace ℝ (Fin 1)) {ν : A → ℝ}
    (hν : IsProbDist ν) (hU : (mdpPolicyTransitionMatrix P (obliviousPolicyMatrix ν)).IsUnichain)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (κ : ℝ) :
    AnalyticOnNhd ℝ (tamedPbeMeanFlow1DMinus P c γ ψ ν ε κ) Set.univ :=
  tamedPbeMeanFlow1DMinus_def P c γ ψ ν ε κ ▸ analyticOnNhd_tamedPbeMeanFlow1D_of_res
    hP ψ hν hU hε₀ hε₁ κ (bellmanResidualMinus P c γ ψ) fun x u ↦ by
      simp only [bellmanResidualMinus_apply]; exact analyticOnNhd_affineBellman P c γ ψ _ x u

end MeanFlow1D

/-! ### 3. Semianalyticity of Squared-Norm Level Sets and Root Sets -/

section Semianalyticity

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]

private lemma isSemianalytic_piecewise_zero {s sPlus sMinus : Set ℝ}
    (hsPlus : TauCeti.IsSemianalytic sPlus) (hsMinus : TauCeti.IsSemianalytic sMinus)
    (hPos : ∀ t : ℝ, 0 ≤ t → (t ∈ s ↔ t ∈ sPlus))
    (hNeg : ∀ t : ℝ, t < 0 → (t ∈ s ↔ t ∈ sMinus)) : TauCeti.IsSemianalytic s := by
  have hIio : TauCeti.IsSemianalytic (Set.Iio (0 : ℝ)) :=
    (show Set.Iio (0 : ℝ) = {t : ℝ | 0 < -t} by ext t; simp) ▸
      analyticOnNhd_id.neg.isSemianalytic_setOf_pos
  rw [show s = ((Set.Iio (0 : ℝ))ᶜ ∩ sPlus) ∪ (Set.Iio (0 : ℝ) ∩ sMinus) from by
    ext t; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Iio]
    by_cases ht : 0 ≤ t
    · simp [not_lt.mpr ht, hPos t ht]
    · have hlt : t < 0 := lt_of_not_ge ht; simp [hlt, hNeg t hlt]]
  exact (hIio.compl.inter hsPlus).union (hIio.inter hsMinus)

private lemma isSemianalytic_setOf_sq_ge_of_analyticOnNhd {g : ℝ → ℝ}
    (hg : AnalyticOnNhd ℝ g Set.univ) (c_lvl : ℝ) :
    TauCeti.IsSemianalytic {t : ℝ | c_lvl ≤ (g t) ^ 2} := by
  have hh : AnalyticOnNhd ℝ (fun t ↦ (g t) ^ 2 - c_lvl) Set.univ :=
    (hg.pow 2).sub analyticOnNhd_const
  rw [show {t : ℝ | c_lvl ≤ (g t) ^ 2} =
      {t : ℝ | 0 < (g t) ^ 2 - c_lvl} ∪ {t : ℝ | (g t) ^ 2 - c_lvl = 0} from by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_union, sub_pos, sub_eq_zero]
    exact ⟨fun hle ↦ (lt_or_eq_of_le hle).imp id Eq.symm, fun h' ↦ h'.elim le_of_lt ge_of_eq⟩]
  exact hh.isSemianalytic_setOf_pos.union hh.isSemianalytic_setOf_eq_zero

/-- **Semianalyticity of level sets of the 1D squared tamed PBE mean flow**: for every
threshold `c_lvl : ℝ`,
`{t : ℝ | c_lvl ≤ (tamedPbeMeanFlow P c γ ψ ν ε κ (euclideanSpaceFinOneEquiv t) 0) ^ 2}`
is `TauCeti.IsSemianalytic`. -/
theorem isSemianalytic_setOf_tamedPbeMeanFlow_sq_ge {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin 1)) {ν : A → ℝ} (hν : IsProbDist ν)
    (hU : (mdpPolicyTransitionMatrix P (obliviousPolicyMatrix ν)).IsUnichain)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (κ c_lvl : ℝ) :
    TauCeti.IsSemianalytic
      {t : ℝ | c_lvl ≤ (tamedPbeMeanFlow P c γ ψ ν ε κ (euclideanSpaceFinOneEquiv t) 0) ^ 2} :=
  isSemianalytic_piecewise_zero
    (isSemianalytic_setOf_sq_ge_of_analyticOnNhd
      (analyticOnNhd_tamedPbeMeanFlow1DPlus hP c γ ψ hν hU hε₀ hε₁ κ) c_lvl)
    (isSemianalytic_setOf_sq_ge_of_analyticOnNhd
      (analyticOnNhd_tamedPbeMeanFlow1DMinus hP c γ ψ hν hU hε₀ hε₁ κ) c_lvl)
    (fun t ht ↦ by simp [← tamedPbeMeanFlow1DPlus_eq_of_nonneg P c γ ψ ν ε κ ht])
    (fun t hlt ↦ by simp [← tamedPbeMeanFlow1DMinus_eq_of_nonpos P c γ ψ ν ε κ hlt.le])

/-- Semianalyticity of the squared-norm level sets in `EuclideanSpace ℝ (Fin 1)`. -/
theorem isSemianalytic_setOf_tamedPbeMeanFlow_norm_sq_ge {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin 1)) {ν : A → ℝ} (hν : IsProbDist ν)
    (hU : (mdpPolicyTransitionMatrix P (obliviousPolicyMatrix ν)).IsUnichain)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (κ c_lvl : ℝ) :
    TauCeti.IsSemianalytic
      {θ : EuclideanSpace ℝ (Fin 1) | c_lvl ≤ ‖tamedPbeMeanFlow P c γ ψ ν ε κ θ‖ ^ 2} := by
  have hpre :
      {θ : EuclideanSpace ℝ (Fin 1) | c_lvl ≤ ‖tamedPbeMeanFlow P c γ ψ ν ε κ θ‖ ^ 2} =
        euclideanSpaceFinOneEquiv.symm ⁻¹'
          {t : ℝ | c_lvl ≤
            (tamedPbeMeanFlow P c γ ψ ν ε κ (euclideanSpaceFinOneEquiv t) 0) ^ 2} := by
    ext θ
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, euclideanSpaceFinOneEquiv_symm_apply]
    have hθ_eq : euclideanSpaceFinOneEquiv (θ.ofLp 0) = θ := by
      simpa [euclideanSpaceFinOneEquiv_symm_apply] using
        euclideanSpaceFinOneEquiv.apply_symm_apply θ
    rw [hθ_eq, EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have hproj : AnalyticOnNhd ℝ
      (fun θ : EuclideanSpace ℝ (Fin 1) ↦ euclideanSpaceFinOneEquiv.symm θ) Set.univ := by
    have hfun : (fun θ : EuclideanSpace ℝ (Fin 1) ↦ euclideanSpaceFinOneEquiv.symm θ) =
        fun θ ↦ EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) θ := by
      ext θ; simp [euclideanSpaceFinOneEquiv_symm_apply]
    rw [hfun]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).analyticOnNhd Set.univ
  rw [hpre]
  exact (isSemianalytic_setOf_tamedPbeMeanFlow_sq_ge hP c γ ψ hν hU hε₀ hε₁ κ c_lvl).preimage
    hproj

/-- Semianalyticity of the 1D root set in $\mathbb{R}$. -/
theorem isSemianalytic_setOf_tamedPbeMeanFlow_eq_zero_1D {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin 1)) {ν : A → ℝ} (hν : IsProbDist ν)
    (hU : (mdpPolicyTransitionMatrix P (obliviousPolicyMatrix ν)).IsUnichain)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (κ : ℝ) :
    TauCeti.IsSemianalytic
      {t : ℝ | tamedPbeMeanFlow P c γ ψ ν ε κ (euclideanSpaceFinOneEquiv t) = 0} :=
  isSemianalytic_piecewise_zero
    (analyticOnNhd_tamedPbeMeanFlow1DPlus hP c γ ψ hν hU hε₀ hε₁ κ).isSemianalytic_setOf_eq_zero
    (analyticOnNhd_tamedPbeMeanFlow1DMinus hP c γ ψ hν hU hε₀ hε₁ κ).isSemianalytic_setOf_eq_zero
    (fun t ht ↦ by simp only [Set.mem_ofPred_eq,
      tamedPbeMeanFlow1DPlus_eq_of_nonneg P c γ ψ ν ε κ ht, PiLp.ext_iff, Fin.forall_fin_one]; rfl)
    (fun t hlt ↦ by simp only [Set.mem_ofPred_eq,
      tamedPbeMeanFlow1DMinus_eq_of_nonpos P c γ ψ ν ε κ hlt.le,
      PiLp.ext_iff, Fin.forall_fin_one]; rfl)

end Semianalyticity

/-! ### 4. Finiteness and Boundedness of the 1D Equilibrium Set -/

section FiniteRoots

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]

/-- Every root of a quadratically coercive `tamedPbeMeanFlow` lies in `Metric.closedBall 0 b₀`. -/
lemma tamedPbeMeanFlow_roots_subset_closedBall_of_quadLyap {d : ℕ}
    (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ) (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (ν : A → ℝ) (ε κ : ℝ) {ε₀ b₀ : ℝ} (hε₀ : 0 < ε₀) (hb₀ : 0 < b₀)
    (hdrift : ∀ θ : EuclideanSpace ℝ (Fin d),
      b₀ ≤ ‖θ‖ → ⟪θ, tamedPbeMeanFlow P c γ ψ ν ε κ θ⟫_ℝ ≤ -ε₀ * ‖θ‖ ^ 2) :
    {θ : EuclideanSpace ℝ (Fin d) | tamedPbeMeanFlow P c γ ψ ν ε κ θ = 0} ⊆
      Metric.closedBall 0 b₀ := by
  intro θ (hθ : tamedPbeMeanFlow P c γ ψ ν ε κ θ = 0)
  rw [Metric.mem_closedBall, dist_zero_right]; by_contra hlt; push Not at hlt
  have hle := hdrift θ hlt.le; rw [hθ, inner_zero_right] at hle
  linarith [mul_pos hε₀ (sq_pos_of_pos (lt_trans hb₀ hlt))]

/-- Finiteness of `{t : ℝ | tamedPbeMeanFlow P c γ ψ ν ε κ (euclideanSpaceFinOneEquiv t) = 0}`
under quadratic Lyapunov drift. -/
theorem finite_preimage_tamedPbeMeanFlow_eq_zero_of_quadLyap {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin 1)) {ν : A → ℝ} (hν : IsProbDist ν)
    (hU : (mdpPolicyTransitionMatrix P (obliviousPolicyMatrix ν)).IsUnichain)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1) (κ : ℝ) {ε₀ b₀ : ℝ} (hε₀ : 0 < ε₀) (hb₀ : 0 < b₀)
    (hdrift : ∀ θ : EuclideanSpace ℝ (Fin 1),
      b₀ ≤ ‖θ‖ → ⟪θ, tamedPbeMeanFlow P c γ ψ ν ε κ θ⟫_ℝ ≤ -ε₀ * ‖θ‖ ^ 2) :
    {t : ℝ | tamedPbeMeanFlow P c γ ψ ν ε κ (euclideanSpaceFinOneEquiv t) = 0}.Finite := by
  have ht : 0 < b₀ + 1 := by linarith
  have hne (s : ℝ) (hs : b₀ ≤ |s|) :
      tamedPbeMeanFlow P c γ ψ ν ε κ (euclideanSpaceFinOneEquiv s) 0 ≠ 0 := by
    have hnorm_s : ‖euclideanSpaceFinOneEquiv s‖ = |s| :=
      (euclideanSpaceFinOneEquiv.norm_map s).trans (Real.norm_eq_abs s)
    have hle := hdrift (euclideanSpaceFinOneEquiv s) (by rw [hnorm_s]; exact hs)
    rw [inner_euclideanSpaceFinOneEquiv, hnorm_s, sq_abs] at hle
    have hs2 : 0 < s ^ 2 := by rw [← sq_abs]; exact sq_pos_of_pos (lt_of_lt_of_le hb₀ hs)
    intro h0; rw [h0, mul_zero] at hle; nlinarith
  have hfin {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f Set.univ) (a b x₀ : ℝ) (hx₀ : f x₀ ≠ 0) :
      {t ∈ Set.Icc a b | f t = 0}.Finite :=
    hf.finite_setOf_mem_and_eq_zero_of_isCompact isPreconnected_univ
      (mem_univ x₀) hx₀ isCompact_Icc (subset_univ _)
  refine ((hfin (analyticOnNhd_tamedPbeMeanFlow1DPlus hP c γ ψ hν hU hε_pos hε_le κ) 0 b₀ (b₀ + 1)
    ((tamedPbeMeanFlow1DPlus_eq_of_nonneg P c γ ψ ν ε κ ht.le).symm ▸
      hne (b₀ + 1) (by rw [abs_of_pos ht]; linarith))).union
    (hfin (analyticOnNhd_tamedPbeMeanFlow1DMinus hP c γ ψ hν hU hε_pos hε_le κ) (-b₀) 0 (-(b₀ + 1))
      ((tamedPbeMeanFlow1DMinus_eq_of_nonpos P c γ ψ ν ε κ (by linarith : -(b₀ + 1) ≤ 0)).symm ▸
        hne (-(b₀ + 1)) (by rw [abs_neg, abs_of_pos ht]; linarith)))).subset fun t ht' ↦ ?_
  have hball := tamedPbeMeanFlow_roots_subset_closedBall_of_quadLyap
    P c γ ψ ν ε κ hε₀ hb₀ hdrift ht'
  rw [Metric.mem_closedBall, dist_zero_right,
    (euclideanSpaceFinOneEquiv.norm_map t).trans (Real.norm_eq_abs t), abs_le] at hball
  have h0 : tamedPbeMeanFlow P c γ ψ ν ε κ (euclideanSpaceFinOneEquiv t) 0 = 0 :=
    congrArg (fun f ↦ f 0) (Set.mem_ofPred_eq.mp ht')
  rcases le_total 0 t with hge | hle
  · exact Or.inl ⟨⟨hge, hball.2⟩,
      by rw [tamedPbeMeanFlow1DPlus_eq_of_nonneg P c γ ψ ν ε κ hge, h0]⟩
  · exact Or.inr ⟨⟨hball.1, hle⟩,
      by rw [tamedPbeMeanFlow1DMinus_eq_of_nonpos P c γ ψ ν ε κ hle, h0]⟩

/-- Finiteness of `{θ : EuclideanSpace ℝ (Fin 1) | tamedPbeMeanFlow P c γ ψ ν ε κ θ = 0}` under
quadratic Lyapunov drift. -/
theorem finite_tamedPbeMeanFlow_eq_zero_of_quadLyap {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin 1)) {ν : A → ℝ} (hν : IsProbDist ν)
    (hU : (mdpPolicyTransitionMatrix P (obliviousPolicyMatrix ν)).IsUnichain)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1) (κ : ℝ) {ε₀ b₀ : ℝ} (hε₀ : 0 < ε₀) (hb₀ : 0 < b₀)
    (hdrift : ∀ θ : EuclideanSpace ℝ (Fin 1),
      b₀ ≤ ‖θ‖ → ⟪θ, tamedPbeMeanFlow P c γ ψ ν ε κ θ⟫_ℝ ≤ -ε₀ * ‖θ‖ ^ 2) :
    {θ : EuclideanSpace ℝ (Fin 1) | tamedPbeMeanFlow P c γ ψ ν ε κ θ = 0}.Finite :=
  (show {θ : EuclideanSpace ℝ (Fin 1) | tamedPbeMeanFlow P c γ ψ ν ε κ θ = 0} =
      euclideanSpaceFinOneEquiv ''
        {t : ℝ | tamedPbeMeanFlow P c γ ψ ν ε κ (euclideanSpaceFinOneEquiv t) = 0} from by
    ext θ; simp only [Set.mem_ofPred_eq, Set.mem_image]
    exact ⟨fun hθ ↦ ⟨euclideanSpaceFinOneEquiv.symm θ,
      by rw [euclideanSpaceFinOneEquiv.apply_symm_apply]; exact hθ,
      euclideanSpaceFinOneEquiv.apply_symm_apply θ⟩, fun ⟨t, ht, h⟩ ↦ h ▸ ht⟩) ▸
    (finite_preimage_tamedPbeMeanFlow_eq_zero_of_quadLyap
      hP c γ ψ hν hU hε_pos hε_le κ hε₀ hb₀ hdrift).image euclideanSpaceFinOneEquiv

/-- **Proposition `t:ben99` (First Part — Finite Nonempty Equilibrium Set in $d = 1$)**:
under the hypotheses of `prop_Qtamed` with $d = 1$, for $\varepsilon \in (0, \varepsilon_\gamma)$
and $\kappa \ge \kappa_0$, the equilibrium set $\Theta^* = \{\theta : \bar{f}(\theta) = 0\}$
is nonempty, finite, and contained in a compact closed ball $\overline{B}(0, b_0)$. -/
theorem prop_ben99_finite_roots {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (c : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (ψ : S × A → EuclideanSpace ℝ (Fin 1)) {ν : A → ℝ} (hν : IsProbDist ν)
    (hApU : IsAperiodicUnichain (mdpPolicyTransitionMatrix P (obliviousPolicyMatrix ν)))
    (hPosDef : (autocorrelationMatrix ψ
      (jointStationaryOfState hApU.isUnichain.stationary (obliviousPolicyMatrix ν))).PosDef) :
    ∃ ε_γ > (0 : ℝ), ε_γ < 1 ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) ε_γ,
      ∃ κ₀ > (0 : ℝ), ∀ κ ≥ κ₀,
        ({θ : EuclideanSpace ℝ (Fin 1) | tamedPbeMeanFlow P c γ ψ ν ε κ θ = 0}).Nonempty ∧
          ({θ : EuclideanSpace ℝ (Fin 1) | tamedPbeMeanFlow P c γ ψ ν ε κ θ = 0}).Finite ∧
          ∃ b₀ > (0 : ℝ),
            {θ : EuclideanSpace ℝ (Fin 1) | tamedPbeMeanFlow P c γ ψ ν ε κ θ = 0} ⊆
              Metric.closedBall 0 b₀ := by
  obtain ⟨ε_γ, hε_γ0, hε_γ1, hdet⟩ := prop_Qtamed_deterministic hP c hγ₀ hγ₁ ψ hν hApU hPosDef
  refine ⟨ε_γ, hε_γ0, hε_γ1, fun ε hε ↦ ?_⟩
  obtain ⟨κ₀, hκ₀, hκ⟩ := hdet ε hε
  exact ⟨κ₀, hκ₀, fun κ hκ_ge ↦ let ⟨⟨ε₀, hε₀, b₀, hb₀, hdrift⟩, ⟨θStar, hroot⟩⟩ := hκ κ hκ_ge
    ⟨⟨θStar, hroot⟩, finite_tamedPbeMeanFlow_eq_zero_of_quadLyap hP c γ ψ hν hApU.isUnichain hε.1
      (lt_trans hε.2 hε_γ1).le κ hε₀ hb₀ hdrift, b₀, hb₀,
      tamedPbeMeanFlow_roots_subset_closedBall_of_quadLyap P c γ ψ ν ε κ hε₀ hb₀ hdrift⟩⟩

end FiniteRoots

end Papers.arxiv_2602_06146
