module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sheheryar Mehmood, Florian Knoll, Peter
   Ochs, "Understanding the Curse of Unrolling", arXiv:2602.19733 (v1),
   https://arxiv.org/abs/2602.19733. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Papers.arxiv_2602_19733.FixedPointIFT
public import Papers.arxiv_2602_19733.ConvergenceBounds

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Local Asymptotic Convergence in a Contraction Basin and Spectral Radius Condition

This module formalizes the local asymptotic convergence remarks from `arXiv:2602.19733v1`
(*Understanding the Curse of Unrolling*), proved under standard Lean axioms:

1. **Local contraction-basin convergence** (`rem:FixMap:Contraction` (i),
   `rem:FixMap:Lipschitz:Derivative` (i), `rem:AD:conv` (i), `rem:AD:conv:Late:Start` (iii),
   `main.tex:147, 261, 363`):
   `tendsto_fpiIter_of_local`, `tendsto_fwdJacLate_of_local`, `tendsto_fwdJac_of_local`, and
   `tendsto_revJacPrm_zero_of_local`.
2. **Local asymptotic convergence under Gelfand spectral radius `< 1`**
   (`rem:FixMap:Contraction` (i), `rem:FixMap:Lipschitz:Derivative` (i),
   `rem:AD:conv:Late:Start` (iii), `main.tex:147, 261, 363`):
   `tendsto_fpiIter_and_fwdJacLate_of_gelfandRadius_lt_one`.

## Source correspondence

- `rem:FixMap:Contraction` (i), `rem:FixMap:Lipschitz:Derivative` (i), `rem:AD:conv` (i),
  `rem:AD:conv:Late:Start` (iii) (`main.tex:147, 261, 363`): `tendsto_fpiIter_of_local`,
  `tendsto_fwdJacLate_of_local`, `tendsto_fwdJac_of_local`, `tendsto_revJacPrm_zero_of_local`,
  `tendsto_fpiIter_and_fwdJacLate_of_gelfandRadius_lt_one`.
-/

public section

open Filter Topology
open scoped ContDiff

namespace Papers.arxiv_2602_19733

section LocalAsymptoticConvergence

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup U] [NormedSpace ℝ U] in
private lemma seq_geom_bound {e : ℕ → ℝ} {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (he_step : ∀ k, e (k + 1) ≤ ρ * e k) (i : ℕ) :
    e i ≤ ρ ^ i * e 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    calc e (i + 1)
        ≤ ρ * e i := he_step i
      _ ≤ ρ * (ρ ^ i * e 0) := mul_le_mul_of_nonneg_left ih hρ0
      _ = ρ ^ (i + 1) * e 0 := by ring

omit [NormedSpace ℝ X] [NormedAddCommGroup U] [NormedSpace ℝ U] in
private lemma fpiIter_add_mem_and_norm_sub_le {A : X → U → X} (x₀ : U → X) {u : U}
    {xStar : X} {r ρ : ℝ} (hr : 0 < r) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hfix : A xStar u = xStar)
    (hlip : ∀ x ∈ Metric.closedBall xStar r, ∀ y ∈ Metric.closedBall xStar r,
      ‖A x u - A y u‖ ≤ ρ * ‖x - y‖)
    {N : ℕ} (hN : fpiIter A x₀ N u ∈ Metric.closedBall xStar r) (m : ℕ) :
    fpiIter A x₀ (N + m) u ∈ Metric.closedBall xStar r ∧
      ‖fpiIter A x₀ (N + m) u - xStar‖ ≤ ρ ^ m * ‖fpiIter A x₀ N u - xStar‖ := by
  induction m with
  | zero =>
    simpa using hN
  | succ m ih =>
    rcases ih with ⟨hmem, hbnd⟩
    have hstep : ‖fpiIter A x₀ (N + (m + 1)) u - xStar‖ ≤
        ρ * ‖fpiIter A x₀ (N + m) u - xStar‖ := by
      conv_lhs => rw [show N + (m + 1) = (N + m) + 1 by omega, fpiIter_succ, ← hfix]
      exact hlip _ hmem xStar (Metric.mem_closedBall_self hr.le)
    have hbnd' : ‖fpiIter A x₀ (N + (m + 1)) u - xStar‖ ≤
        ρ ^ (m + 1) * ‖fpiIter A x₀ N u - xStar‖ := by
      calc ‖fpiIter A x₀ (N + (m + 1)) u - xStar‖
          ≤ ρ * ‖fpiIter A x₀ (N + m) u - xStar‖ := hstep
        _ ≤ ρ * (ρ ^ m * ‖fpiIter A x₀ N u - xStar‖) :=
            mul_le_mul_of_nonneg_left hbnd hρ₀
        _ = ρ ^ (m + 1) * ‖fpiIter A x₀ N u - xStar‖ := by ring
    have hmem' : fpiIter A x₀ (N + (m + 1)) u ∈ Metric.closedBall xStar r := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hmem ⊢
      calc ‖fpiIter A x₀ (N + (m + 1)) u - xStar‖
          ≤ ρ * ‖fpiIter A x₀ (N + m) u - xStar‖ := hstep
        _ ≤ 1 * r := mul_le_mul hρ₁.le hmem (norm_nonneg _) zero_le_one
        _ = r := one_mul r
    exact ⟨hmem', hbnd'⟩

omit [NormedSpace ℝ X] [NormedAddCommGroup U] [NormedSpace ℝ U] in
/-- Local asymptotic convergence of fixed-point iterates when `A(·, u)` is a contraction on a
closed ball around a fixed point `xStar` and the trajectory enters that ball. -/
theorem tendsto_fpiIter_of_local {A : X → U → X} (x₀ : U → X) {u : U} {xStar : X} {r ρ : ℝ}
    (hr : 0 < r) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hfix : A xStar u = xStar)
    (hlip : ∀ x ∈ Metric.closedBall xStar r, ∀ y ∈ Metric.closedBall xStar r,
      ‖A x u - A y u‖ ≤ ρ * ‖x - y‖)
    (hbasin : ∃ N : ℕ, fpiIter A x₀ N u ∈ Metric.closedBall xStar r) :
    Tendsto (fun k ↦ fpiIter A x₀ k u) atTop (𝓝 xStar) := by
  rcases hbasin with ⟨N, hN⟩
  have hshift : Tendsto (fun m ↦ fpiIter A x₀ (N + m) u) atTop (𝓝 xStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun m ↦ (fpiIter_add_mem_and_norm_sub_le x₀ hr hρ₀ hρ₁ hfix hlip hN m).2) ?_
    have hpow : Tendsto (fun m : ℕ ↦ ρ ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀ hρ₁
    simpa using hpow.mul_const ‖fpiIter A x₀ N u - xStar‖
  rw [← tendsto_add_atTop_iff_nat N]
  simpa only [Nat.add_comm] using hshift

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
private lemma norm_partialFDerivX_le_of_local_lip {A : X → U → X} {u : U} {xStar : X}
    {r ρ : ℝ} (hr : 0 < r) (hρ₀ : 0 ≤ ρ)
    (hlip : ∀ x ∈ Metric.closedBall xStar r, ∀ y ∈ Metric.closedBall xStar r,
      ‖A x u - A y u‖ ≤ ρ * ‖x - y‖) :
    ‖partialFDerivX A xStar u‖ ≤ ρ := by
  rw [partialFDerivX_def]
  have hlipOn : LipschitzOnWith (Real.toNNReal ρ) (fun x ↦ A x u) (Metric.ball xStar r) := by
    intro x hx y hy
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal ρ hρ₀]
    exact hlip x (Metric.ball_subset_closedBall hx) y (Metric.ball_subset_closedBall hy)
  have hle := norm_fderiv_le_of_lipschitzOn (𝕜 := ℝ) (Metric.ball_mem_nhds xStar hr) hlipOn
  simpa [Real.coe_toNNReal ρ hρ₀] using hle

private lemma continuousAt_partialFDerivX_of_contDiffAt {A : X → U → X} {xStar : X} {u : U}
    (hA : ContDiffAt ℝ 1 (Function.uncurry A) (xStar, u)) :
    ContinuousAt (fun x ↦ partialFDerivX A x u) xStar := by
  have hpair : ContinuousAt (fun x : X ↦ (x, u)) xStar :=
    continuousAt_id.prodMk continuousAt_const
  have hcont : ContinuousAt
      (fun x ↦ (fderiv ℝ (Function.uncurry A) (x, u)).comp (ContinuousLinearMap.inl ℝ X U))
      xStar := by
    have hf : ContinuousAt (fderiv ℝ (Function.uncurry A)) (xStar, u) :=
      hA.continuousAt_fderiv (by simp)
    have hcomp : ContinuousAt (fun x ↦ fderiv ℝ (Function.uncurry A) (x, u)) xStar :=
      hf.comp (f := fun x : X ↦ (x, u)) hpair
    exact ((ContinuousLinearMap.compL ℝ X (X × U) X).flip
      (ContinuousLinearMap.inl ℝ X U)).continuous.continuousAt.comp hcomp
  have hev : (fun x ↦ partialFDerivX A x u) =ᶠ[𝓝 xStar]
      fun x ↦ (fderiv ℝ (Function.uncurry A) (x, u)).comp (ContinuousLinearMap.inl ℝ X U) := by
    have hcd_ev : ∀ᶠ p in 𝓝 (xStar, u), ContDiffAt ℝ 1 (Function.uncurry A) p :=
      hA.eventually (by simp)
    filter_upwards [hpair.preimage_mem_nhds hcd_ev] with x hx
    have hxcd : ContDiffAt ℝ 1 (Function.uncurry A) (x, u) := hx
    have hdiff : DifferentiableAt ℝ (Function.uncurry A) (x, u) :=
      hxcd.differentiableAt (by simp)
    rw [partialFDerivX_def]
    have h1 : HasFDerivAt (Function.uncurry A ∘ fun e : X ↦ (e, u))
        ((fderiv ℝ (Function.uncurry A) (x, u)).comp (ContinuousLinearMap.inl ℝ X U)) x :=
      hdiff.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x u)
    exact h1.fderiv
  exact hcont.congr_of_eventuallyEq hev

private lemma continuousAt_partialFDerivU_of_contDiffAt {A : X → U → X} {xStar : X} {u : U}
    (hA : ContDiffAt ℝ 1 (Function.uncurry A) (xStar, u)) :
    ContinuousAt (fun x ↦ partialFDerivU A x u) xStar := by
  have hpair : ContinuousAt (fun x : X ↦ (x, u)) xStar :=
    continuousAt_id.prodMk continuousAt_const
  have hcont : ContinuousAt
      (fun x ↦ (fderiv ℝ (Function.uncurry A) (x, u)).comp (ContinuousLinearMap.inr ℝ X U))
      xStar := by
    have hf : ContinuousAt (fderiv ℝ (Function.uncurry A)) (xStar, u) :=
      hA.continuousAt_fderiv (by simp)
    have hcomp : ContinuousAt (fun x ↦ fderiv ℝ (Function.uncurry A) (x, u)) xStar :=
      hf.comp (f := fun x : X ↦ (x, u)) hpair
    exact ((ContinuousLinearMap.compL ℝ U (X × U) X).flip
      (ContinuousLinearMap.inr ℝ X U)).continuous.continuousAt.comp hcomp
  have hev : (fun x ↦ partialFDerivU A x u) =ᶠ[𝓝 xStar]
      fun x ↦ (fderiv ℝ (Function.uncurry A) (x, u)).comp (ContinuousLinearMap.inr ℝ X U) := by
    have hcd_ev : ∀ᶠ p in 𝓝 (xStar, u), ContDiffAt ℝ 1 (Function.uncurry A) p :=
      hA.eventually (by simp)
    filter_upwards [hpair.preimage_mem_nhds hcd_ev] with x hx
    have hxcd : ContDiffAt ℝ 1 (Function.uncurry A) (x, u) := hx
    have hdiff : DifferentiableAt ℝ (Function.uncurry A) (x, u) :=
      hxcd.differentiableAt (by simp)
    rw [partialFDerivU_def]
    have h2 : HasFDerivAt (Function.uncurry A ∘ fun f : U ↦ (x, f))
        ((fderiv ℝ (Function.uncurry A) (x, u)).comp (ContinuousLinearMap.inr ℝ X U)) u :=
      hdiff.hasFDerivAt.comp u (hasFDerivAt_prodMk_right x u)
    exact h2.fderiv
  exact hcont.congr_of_eventuallyEq hev

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup U] [NormedSpace ℝ U] in
private lemma tendsto_zero_of_sub_linear_perturbation {d η : ℕ → ℝ} {q : ℝ}
    (hd0 : ∀ k, 0 ≤ d k) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hstep : ∀ k, d (k + 1) ≤ q * d k + η k)
    (hη : Tendsto η atTop (𝓝 0)) :
    Tendsto d atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hη ⊢
  intro ε hε
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hδ : 0 < ε * (1 - q) / 2 := by positivity
  rcases hη (ε * (1 - q) / 2) hδ with ⟨M₁, hM₁⟩
  have hb : ∀ j : ℕ, d (M₁ + j) - ε / 2 ≤ q ^ j * d M₁ := by
    intro j
    have hrec : ∀ i : ℕ, d (M₁ + (i + 1)) - ε / 2 ≤ q * (d (M₁ + i) - ε / 2) := by
      intro i
      have hηi : η (M₁ + i) ≤ ε * (1 - q) / 2 := by
        have hi := hM₁ (M₁ + i) (Nat.le_add_right M₁ i)
        rw [Real.dist_eq, sub_zero] at hi
        exact (le_abs_self _).trans hi.le
      have hsi := hstep (M₁ + i)
      rw [show M₁ + (i + 1) = (M₁ + i) + 1 by omega]
      nlinarith
    calc d (M₁ + j) - ε / 2
        ≤ q ^ j * (d (M₁ + 0) - ε / 2) :=
          seq_geom_bound (e := fun i ↦ d (M₁ + i) - ε / 2) hq0 hrec j
      _ ≤ q ^ j * d M₁ := by
          rw [Nat.add_zero]
          exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (pow_nonneg hq0 j)
  have hpow : Tendsto (fun j : ℕ ↦ q ^ j * d M₁) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (d M₁)
  rcases (Metric.tendsto_atTop.mp hpow) (ε / 2) (half_pos hε) with ⟨M₂, hM₂⟩
  refine ⟨M₁ + M₂, fun k hk ↦ ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd0 _)]
  have hj1 : d (M₁ + M₂ + j) - ε / 2 ≤ q ^ (M₂ + j) * d M₁ := by
    rw [Nat.add_assoc]
    exact hb (M₂ + j)
  have hj2 : q ^ (M₂ + j) * d M₁ < ε / 2 := by
    have hm := hM₂ (M₂ + j) (Nat.le_add_right M₂ j)
    rw [Real.dist_eq, sub_zero] at hm
    exact (le_abs_self _).trans_lt hm
  linarith

/-- Local asymptotic convergence of late-started forward-mode AD Jacobians to the implicit
derivative `(I - D_x A(x^*, u))⁻¹ D_u A(x^*, u)` when `A` is locally `C^1` at `(x^*, u)`,
locally contractive in `x` on a closed ball around `x^*`, and the iterates enter that ball. -/
theorem tendsto_fwdJacLate_of_local [CompleteSpace X] {A : X → U → X} (x₀ : U → X)
    (Xdot₀ : U → (U →L[ℝ] X)) {u : U} {xStar : X} {r ρ : ℝ}
    (hr : 0 < r) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hfix : A xStar u = xStar)
    (hlip : ∀ x ∈ Metric.closedBall xStar r, ∀ y ∈ Metric.closedBall xStar r,
      ‖A x u - A y u‖ ≤ ρ * ‖x - y‖)
    (hbasin : ∃ N : ℕ, fpiIter A x₀ N u ∈ Metric.closedBall xStar r)
    (hA : ContDiffAt ℝ 1 (Function.uncurry A) (xStar, u)) (T' : ℕ) :
    Tendsto (fun k ↦ fwdJacLate A x₀ Xdot₀ T' k u) atTop
      (𝓝 ((ContinuousLinearMap.id ℝ X - partialFDerivX A xStar u).inverse.comp
        (partialFDerivU A xStar u))) := by
  set BStar := partialFDerivX A xStar u
  set CStar := partialFDerivU A xStar u
  set JStar := (ContinuousLinearMap.id ℝ X - BStar).inverse.comp CStar
  have hBStar_le : ‖BStar‖ ≤ ρ := norm_partialFDerivX_le_of_local_lip hr hρ₀ hlip
  have hBStar_lt : ‖BStar‖ < 1 := hBStar_le.trans_lt hρ₁
  have hJStar : JStar = BStar.comp JStar + CStar := by
    have hinv := (isInvertible_id_sub_of_norm_lt_one hBStar_lt).self_comp_inverse
    have hsub : JStar - BStar.comp JStar = CStar := by
      calc JStar - BStar.comp JStar
          = (ContinuousLinearMap.id ℝ X - BStar).comp JStar := by
              ext du
              simp
        _ = ((ContinuousLinearMap.id ℝ X - BStar).comp
              (ContinuousLinearMap.id ℝ X - BStar).inverse).comp CStar := by
              dsimp only [JStar]
              rw [ContinuousLinearMap.comp_assoc]
        _ = CStar := by
              rw [hinv, ContinuousLinearMap.id_comp]
    exact sub_eq_iff_eq_add'.mp hsub
  have hx_tendsto : Tendsto (fun k ↦ fpiIter A x₀ (k + T') u) atTop (𝓝 xStar) :=
    (tendsto_fpiIter_of_local x₀ hr hρ₀ hρ₁ hfix hlip hbasin).comp (tendsto_add_atTop_nat T')
  have hB_tendsto : Tendsto (fun k ↦ iterJacobianX A x₀ (k + T') u) atTop (𝓝 BStar) := by
    have hcomp := (continuousAt_partialFDerivX_of_contDiffAt hA).tendsto.comp hx_tendsto
    simpa only [Function.comp_def, iterJacobianX_def] using hcomp
  have hC_tendsto : Tendsto (fun k ↦ iterJacobianU A x₀ (k + T') u) atTop (𝓝 CStar) := by
    have hcomp := (continuousAt_partialFDerivU_of_contDiffAt hA).tendsto.comp hx_tendsto
    simpa only [Function.comp_def, iterJacobianU_def] using hcomp
  have hB_ev : ∀ᶠ k in atTop, ‖iterJacobianX A x₀ (k + T') u‖ ≤ (1 + ρ) / 2 := by
    have hpos : 0 < (1 - ρ) / 2 := by linarith
    have hdist : ∀ᶠ k in atTop,
        dist (iterJacobianX A x₀ (k + T') u) BStar < (1 - ρ) / 2 :=
      (Metric.tendsto_nhds.mp hB_tendsto) ((1 - ρ) / 2) hpos
    filter_upwards [hdist] with k hk
    rw [dist_eq_norm] at hk
    calc ‖iterJacobianX A x₀ (k + T') u‖
        = ‖(iterJacobianX A x₀ (k + T') u - BStar) + BStar‖ := by rw [sub_add_cancel]
      _ ≤ ‖iterJacobianX A x₀ (k + T') u - BStar‖ + ‖BStar‖ := norm_add_le _ _
      _ ≤ (1 - ρ) / 2 + ρ := add_le_add hk.le hBStar_le
      _ = (1 + ρ) / 2 := by ring
  rcases eventually_atTop.mp hB_ev with ⟨K₀, hK₀⟩
  let η : ℕ → ℝ := fun k ↦
    ‖(iterJacobianX A x₀ (k + T') u - BStar).comp JStar +
      iterJacobianU A x₀ (k + T') u - CStar‖
  have hη_tendsto : Tendsto η atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ (iterJacobianX A x₀ (k + T') u - BStar).comp JStar)
        atTop (𝓝 0) := by
      have hsub : Tendsto (fun k ↦ iterJacobianX A x₀ (k + T') u - BStar) atTop (𝓝 0) := by
        simpa using hB_tendsto.sub_const BStar
      have hlin := ((ContinuousLinearMap.compL ℝ U X X).flip JStar).continuous.tendsto 0
      simpa only [Function.comp_def, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.compL_apply, map_zero] using hlin.comp hsub
    have h2 : Tendsto (fun k ↦ iterJacobianU A x₀ (k + T') u - CStar) atTop (𝓝 0) := by
      simpa using hC_tendsto.sub_const CStar
    have hsum : Tendsto
        (fun k ↦ (iterJacobianX A x₀ (k + T') u - BStar).comp JStar +
          iterJacobianU A x₀ (k + T') u - CStar) atTop (𝓝 0) := by
      simpa [add_sub_assoc] using h1.add h2
    simpa only [η, norm_zero] using hsum.norm
  let d : ℕ → ℝ := fun k ↦ ‖fwdJacLate A x₀ Xdot₀ T' k u - JStar‖
  have hd_step : ∀ k, d (k + 1) ≤ ‖iterJacobianX A x₀ (k + T') u‖ * d k + η k := by
    intro k
    have hdecomp : fwdJacLate A x₀ Xdot₀ T' (k + 1) u - JStar =
        (iterJacobianX A x₀ (k + T') u).comp (fwdJacLate A x₀ Xdot₀ T' k u - JStar) +
        ((iterJacobianX A x₀ (k + T') u - BStar).comp JStar +
          iterJacobianU A x₀ (k + T') u - CStar) := by
      conv_lhs => rw [fwdJacLate_succ, hJStar]
      ext du
      simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply, map_sub]
      abel
    calc d (k + 1)
        ≤ ‖(iterJacobianX A x₀ (k + T') u).comp (fwdJacLate A x₀ Xdot₀ T' k u - JStar)‖ +
            η k := by
          dsimp only [d, η]
          rw [hdecomp]
          exact norm_add_le _ _
      _ ≤ ‖iterJacobianX A x₀ (k + T') u‖ * d k + η k := by
          gcongr
          exact ContinuousLinearMap.opNorm_comp_le _ _
  have hd_shift : Tendsto (fun m ↦ d (K₀ + m)) atTop (𝓝 0) := by
    refine tendsto_zero_of_sub_linear_perturbation (η := fun m ↦ η (K₀ + m)) (q := (1 + ρ) / 2)
      (fun m ↦ norm_nonneg _) (by linarith) (by linarith) (fun m ↦ ?_)
      (by simpa only [Nat.add_comm] using (tendsto_add_atTop_iff_nat K₀).mpr hη_tendsto)
    rw [show K₀ + (m + 1) = (K₀ + m) + 1 by omega]
    calc d ((K₀ + m) + 1)
        ≤ ‖iterJacobianX A x₀ ((K₀ + m) + T') u‖ * d (K₀ + m) + η (K₀ + m) :=
          hd_step (K₀ + m)
      _ ≤ (1 + ρ) / 2 * d (K₀ + m) + η (K₀ + m) := by
          gcongr
          exact hK₀ (K₀ + m) (Nat.le_add_right K₀ m)
  have hd_tendsto : Tendsto d atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat K₀]
    simpa only [Nat.add_comm] using hd_shift
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact hd_tendsto

/-- Local asymptotic convergence of forward-mode AD Jacobians to
`(I - D_x A(x^*, u))⁻¹ D_u A(x^*, u)` when `A` is locally `C^1` at `(x^*, u)`, locally
contractive in `x` on a closed ball around `x^*`, and the iterates enter that ball. -/
theorem tendsto_fwdJac_of_local [CompleteSpace X] {A : X → U → X} (x₀ : U → X)
    (Xdot₀ : U → (U →L[ℝ] X)) {u : U} {xStar : X} {r ρ : ℝ}
    (hr : 0 < r) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hfix : A xStar u = xStar)
    (hlip : ∀ x ∈ Metric.closedBall xStar r, ∀ y ∈ Metric.closedBall xStar r,
      ‖A x u - A y u‖ ≤ ρ * ‖x - y‖)
    (hbasin : ∃ N : ℕ, fpiIter A x₀ N u ∈ Metric.closedBall xStar r)
    (hA : ContDiffAt ℝ 1 (Function.uncurry A) (xStar, u)) :
    Tendsto (fun k ↦ fwdJac A x₀ Xdot₀ k u) atTop
      (𝓝 ((ContinuousLinearMap.id ℝ X - partialFDerivX A xStar u).inverse.comp
        (partialFDerivU A xStar u))) := by
  have hfun : (fun k ↦ fwdJac A x₀ Xdot₀ k u) = fun k ↦ fwdJacLate A x₀ Xdot₀ 0 k u := by
    funext k
    rw [fwdJac_def]
  rw [hfun]
  exact tendsto_fwdJacLate_of_local x₀ Xdot₀ hr hρ₀ hρ₁ hfix hlip hbasin hA 0

/-- Local asymptotic convergence of full reverse-mode AD Jacobians `revJacPrm A x₀ K 0 u` to
`(I - D_x A(x^*, u))⁻¹ D_u A(x^*, u)` when `A` is locally `C^1` at `(x^*, u)`, locally
contractive in `x` on a closed ball around `x^*`, and the iterates enter that ball. -/
theorem tendsto_revJacPrm_zero_of_local [CompleteSpace X] {A : X → U → X} (x₀ : U → X)
    {u : U} {xStar : X} {r ρ : ℝ}
    (hr : 0 < r) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hfix : A xStar u = xStar)
    (hlip : ∀ x ∈ Metric.closedBall xStar r, ∀ y ∈ Metric.closedBall xStar r,
      ‖A x u - A y u‖ ≤ ρ * ‖x - y‖)
    (hbasin : ∃ N : ℕ, fpiIter A x₀ N u ∈ Metric.closedBall xStar r)
    (hA : ContDiffAt ℝ 1 (Function.uncurry A) (xStar, u)) :
    Tendsto (fun K ↦ revJacPrm A x₀ K 0 u) atTop
      (𝓝 ((ContinuousLinearMap.id ℝ X - partialFDerivX A xStar u).inverse.comp
        (partialFDerivU A xStar u))) := by
  have hfun : (fun K ↦ revJacPrm A x₀ K 0 u) = fun K ↦ fwdJac A x₀ (fun _ ↦ 0) K u := by
    funext K
    exact (fwdJac_eq_revJacPrm_of_zero A x₀ (Xdot₀ := fun _ ↦ 0) K (u := u) rfl).symm
  rw [hfun]
  exact tendsto_fwdJac_of_local x₀ (fun _ ↦ 0) hr hρ₀ hρ₁ hfix hlip hbasin hA

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
private lemma isInvertible_id_sub_of_pow_norm_lt_one [CompleteSpace X]
    {B : X →L[ℝ] X} {m : ℕ} (hBm : ‖B ^ m‖ < 1) :
    (ContinuousLinearMap.id ℝ X - B).IsInvertible := by
  have hu_neg : IsUnit (B ^ m - 1) := by simpa using (isUnit_one_sub_of_norm_lt_one hBm).neg
  set S : X →L[ℝ] X := ∑ j ∈ Finset.range m, B ^ j
  have h1 : (B - 1) * S = B ^ m - 1 := mul_geom_sum B m
  have hcomm : Commute (B - 1) S := h1.trans (geom_sum_mul B m).symm
  have hu1B : IsUnit (1 - B) := by simpa using (hcomm.isUnit_mul_iff.mp (h1 ▸ hu_neg)).1.neg
  rcases hu1B with ⟨v, hv⟩
  exact ⟨ContinuousLinearEquiv.unitsEquiv ℝ X v, hv⟩

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup U] [NormedSpace ℝ U] in
private lemma adapted_shift_sum_le {r₀ : ℝ} (hr₀ : 0 < r₀) (m : ℕ) {a : ℕ → ℝ}
    (hm : r₀⁻¹ ^ m * a m ≤ a 0) :
    (∑ j ∈ Finset.range m, r₀⁻¹ ^ j * a (j + 1)) ≤
      r₀ * ∑ j ∈ Finset.range m, r₀⁻¹ ^ j * a j := by
  have hshift : (∑ j ∈ Finset.range m, r₀⁻¹ ^ j * a (j + 1)) =
      r₀ * ∑ j ∈ Finset.range m, r₀⁻¹ ^ (j + 1) * a (j + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ', ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hr₀.ne', one_mul]
  have h1 := Finset.sum_range_succ (fun j ↦ r₀⁻¹ ^ j * a j) m
  have h2 : (∑ j ∈ Finset.range (m + 1), r₀⁻¹ ^ j * a j) =
      (∑ j ∈ Finset.range m, r₀⁻¹ ^ (j + 1) * a (j + 1)) + a 0 := by
    rw [Finset.sum_range_succ']; simp only [pow_zero, one_mul]
  rw [hshift]
  exact mul_le_mul_of_nonneg_left (by linarith) hr₀.le

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
private noncomputable def adaptedNorm (B : X →L[ℝ] X) (r₀ : ℝ) (m : ℕ) (v : X) : ℝ :=
  ∑ j ∈ Finset.range m, r₀⁻¹ ^ j * ‖(B ^ j) v‖

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
private noncomputable def adaptedNormConst (B : X →L[ℝ] X) (r₀ : ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, r₀⁻¹ ^ j * ‖B‖ ^ j

private noncomputable def adaptedOpNorm (B : X →L[ℝ] X) (r₀ : ℝ) (m : ℕ)
    (T : U →L[ℝ] X) : ℝ :=
  ∑ j ∈ Finset.range m, r₀⁻¹ ^ j * ‖(B ^ j : X →L[ℝ] X).comp T‖

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup U] [NormedSpace ℝ U] in
private lemma weighted_sum_le_mul {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (m : ℕ) {f g : ℕ → ℝ} {c : ℝ}
    (hfg : ∀ j, f j ≤ g j * c) :
    (∑ j ∈ Finset.range m, r₀⁻¹ ^ j * f j) ≤ (∑ j ∈ Finset.range m, r₀⁻¹ ^ j * g j) * c := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ ↦ by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hfg j) (pow_nonneg (inv_nonneg.mpr hr₀) j)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup U] [NormedSpace ℝ U] in
private lemma weighted_sum_add_le {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (m : ℕ) {f g h : ℕ → ℝ}
    (hfgh : ∀ j, f j ≤ g j + h j) :
    (∑ j ∈ Finset.range m, r₀⁻¹ ^ j * f j) ≤
      (∑ j ∈ Finset.range m, r₀⁻¹ ^ j * g j) + ∑ j ∈ Finset.range m, r₀⁻¹ ^ j * h j := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ ↦ by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hfgh j) (pow_nonneg (inv_nonneg.mpr hr₀) j)

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
private lemma norm_pow_clm_le (B : X →L[ℝ] X) (j : ℕ) : ‖B ^ j‖ ≤ ‖B‖ ^ j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [pow_zero]; exact ContinuousLinearMap.norm_id_le
  · exact norm_pow_le' B hj

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
private lemma adaptedNormConst_ge_one (B : X →L[ℝ] X) {r₀ : ℝ} (hr₀ : 0 ≤ r₀)
    {m : ℕ} (hm : 1 ≤ m) : 1 ≤ adaptedNormConst B r₀ m := by
  have hle := Finset.single_le_sum (f := fun j ↦ r₀⁻¹ ^ j * ‖B‖ ^ j)
    (fun j _ ↦ mul_nonneg (pow_nonneg (inv_nonneg.mpr hr₀) j) (pow_nonneg (norm_nonneg _) j))
    (Finset.mem_range.mpr hm)
  simpa only [adaptedNormConst, pow_zero, one_mul] using hle

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
private lemma norm_le_adaptedNorm (B : X →L[ℝ] X) {r₀ : ℝ} (hr₀ : 0 ≤ r₀)
    {m : ℕ} (hm : 1 ≤ m) (v : X) : ‖v‖ ≤ adaptedNorm B r₀ m v := by
  have hle := Finset.single_le_sum (f := fun j ↦ r₀⁻¹ ^ j * ‖(B ^ j) v‖)
    (fun j _ ↦ mul_nonneg (pow_nonneg (inv_nonneg.mpr hr₀) j) (norm_nonneg _))
    (Finset.mem_range.mpr hm)
  have h0 : r₀⁻¹ ^ 0 * ‖(B ^ 0) v‖ = ‖v‖ := by simp
  exact h0 ▸ hle

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
private lemma adaptedNorm_le_mul (B : X →L[ℝ] X) {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (m : ℕ) (v : X) :
    adaptedNorm B r₀ m v ≤ adaptedNormConst B r₀ m * ‖v‖ :=
  weighted_sum_le_mul hr₀ m fun j ↦ (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_pow_clm_le B j) (norm_nonneg v))

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
private lemma adaptedNorm_add_le (B : X →L[ℝ] X) {r₀ : ℝ} (hr₀ : 0 ≤ r₀)
    (m : ℕ) (v w : X) :
    adaptedNorm B r₀ m (v + w) ≤ adaptedNorm B r₀ m v + adaptedNorm B r₀ m w :=
  weighted_sum_add_le hr₀ m fun j ↦ by rw [map_add]; exact norm_add_le _ _

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
private lemma adaptedNorm_apply_le {B : X →L[ℝ] X} {r₀ : ℝ} (hr₀ : 0 < r₀) {m : ℕ}
    (hBm : r₀⁻¹ ^ m * ‖B ^ m‖ ≤ 1) (v : X) :
    adaptedNorm B r₀ m (B v) ≤ r₀ * adaptedNorm B r₀ m v := by
  have hlast : r₀⁻¹ ^ m * ‖(B ^ m) v‖ ≤ ‖(B ^ 0) v‖ := by
    have h1 : r₀⁻¹ ^ m * ‖(B ^ m) v‖ ≤ (r₀⁻¹ ^ m * ‖B ^ m‖) * ‖v‖ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _)
        (pow_nonneg (inv_nonneg.mpr hr₀.le) m)
    simpa using h1.trans (mul_le_mul_of_nonneg_right hBm (norm_nonneg v))
  have hshift := adapted_shift_sum_le hr₀ m (a := fun j ↦ ‖(B ^ j) v‖) hlast
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_)) hshift
  rw [pow_succ, mul_apply_eq_comp]

private lemma norm_le_adaptedOpNorm (B : X →L[ℝ] X) {r₀ : ℝ} (hr₀ : 0 ≤ r₀)
    {m : ℕ} (hm : 1 ≤ m) (T : U →L[ℝ] X) : ‖T‖ ≤ adaptedOpNorm B r₀ m T := by
  have hle := Finset.single_le_sum (f := fun j ↦ r₀⁻¹ ^ j * ‖(B ^ j : X →L[ℝ] X).comp T‖)
    (fun j _ ↦ mul_nonneg (pow_nonneg (inv_nonneg.mpr hr₀) j) (norm_nonneg _))
    (Finset.mem_range.mpr hm)
  have h1 : (B ^ 0 : X →L[ℝ] X).comp T = T := by ext x; simp
  rw [h1, pow_zero, one_mul] at hle
  exact hle

private lemma adaptedOpNorm_le_mul (B : X →L[ℝ] X) {r₀ : ℝ} (hr₀ : 0 ≤ r₀)
    (m : ℕ) (T : U →L[ℝ] X) : adaptedOpNorm B r₀ m T ≤ adaptedNormConst B r₀ m * ‖T‖ :=
  weighted_sum_le_mul hr₀ m fun j ↦ (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (norm_pow_clm_le B j) (norm_nonneg T))

private lemma adaptedOpNorm_add_le (B : X →L[ℝ] X) {r₀ : ℝ} (hr₀ : 0 ≤ r₀)
    (m : ℕ) (T₁ T₂ : U →L[ℝ] X) :
    adaptedOpNorm B r₀ m (T₁ + T₂) ≤ adaptedOpNorm B r₀ m T₁ + adaptedOpNorm B r₀ m T₂ :=
  weighted_sum_add_le hr₀ m fun j ↦ by
    rw [ContinuousLinearMap.comp_add]; exact norm_add_le _ _

private lemma adaptedOpNorm_comp_B_le {B : X →L[ℝ] X} {r₀ : ℝ} (hr₀ : 0 < r₀) {m : ℕ}
    (hBm : r₀⁻¹ ^ m * ‖B ^ m‖ ≤ 1) (T : U →L[ℝ] X) :
    adaptedOpNorm B r₀ m (B.comp T) ≤ r₀ * adaptedOpNorm B r₀ m T := by
  have h1 : (B ^ 0 : X →L[ℝ] X).comp T = T := by ext x; simp
  have hlast : r₀⁻¹ ^ m * ‖(B ^ m : X →L[ℝ] X).comp T‖ ≤
      ‖(B ^ 0 : X →L[ℝ] X).comp T‖ := by
    have h2 : r₀⁻¹ ^ m * ‖(B ^ m : X →L[ℝ] X).comp T‖ ≤ (r₀⁻¹ ^ m * ‖B ^ m‖) * ‖T‖ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
        (pow_nonneg (inv_nonneg.mpr hr₀.le) m)
    rw [h1]
    exact h2.trans ((mul_le_mul_of_nonneg_right hBm (norm_nonneg T)).trans_eq (one_mul _))
  have hshift := adapted_shift_sum_le hr₀ m (a := fun j ↦ ‖(B ^ j : X →L[ℝ] X).comp T‖) hlast
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_)) hshift
  rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]

private lemma adaptedOpNorm_comp_le (B : X →L[ℝ] X) {r₀ : ℝ} (hr₀ : 0 ≤ r₀)
    {m : ℕ} (hm : 1 ≤ m) (S : X →L[ℝ] X) (T : U →L[ℝ] X) :
    adaptedOpNorm B r₀ m (S.comp T) ≤ adaptedNormConst B r₀ m * ‖S‖ * adaptedOpNorm B r₀ m T := by
  have hM : 0 ≤ adaptedNormConst B r₀ m := le_trans zero_le_one (adaptedNormConst_ge_one B hr₀ hm)
  have h1 := (adaptedOpNorm_le_mul B hr₀ m (S.comp T)).trans (mul_le_mul_of_nonneg_left
    ((ContinuousLinearMap.opNorm_comp_le S T).trans
      (mul_le_mul_of_nonneg_left (norm_le_adaptedOpNorm B hr₀ hm T) (norm_nonneg S))) hM)
  exact h1.trans_eq (by ring)

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
private lemma exists_adapted_contraction_of_gelfandRadius_lt_one [CompleteSpace X]
    (B : X →L[ℝ] X) (hrho : gelfandRadius B < 1) :
    ∃ (r₀ : ℝ) (m : ℕ), 0 < r₀ ∧ r₀ < 1 ∧ 1 ≤ m ∧ r₀⁻¹ ^ m * ‖B ^ m‖ ≤ 1 ∧
      (ContinuousLinearMap.id ℝ X - B).IsInvertible := by
  have hgr_nonneg : 0 ≤ gelfandRadius B := gelfandRadius_nonneg B
  let r₀ : ℝ := if 0 < gelfandRadius B then (gelfandRadius B + 1) / 2 else 1 / 2
  have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; split_ifs <;> linarith
  have hr₀_lt : r₀ < 1 := by dsimp only [r₀]; split_ifs <;> linarith
  have hgr_lt_r₀ : gelfandRadius B < r₀ := by dsimp only [r₀]; split_ifs <;> linarith
  let r₁ : ℝ := (gelfandRadius B + r₀) / 2
  have hr₁_nonneg : 0 ≤ r₁ := by dsimp only [r₁]; linarith
  have hr₁_lt : r₁ < r₀ := by dsimp only [r₁]; linarith
  obtain ⟨C, _, hC⟩ :=
    norm_pow_le_mul_pow_of_gelfandRadius_lt B (r := r₁) (by dsimp only [r₁]; linarith)
  have hpow_lim : Tendsto (fun m : ℕ ↦ C * (r₁ / r₀) ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg hr₁_nonneg hr₀_pos.le) ((div_lt_one hr₀_pos).mpr hr₁_lt)).const_mul C
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp (hpow_lim.eventually_le_const (zero_lt_one' ℝ))
  let m : ℕ := max m₀ 1
  have hBm_le : r₀⁻¹ ^ m * ‖B ^ m‖ ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left (hC m) (pow_nonneg (inv_nonneg.mpr hr₀_pos.le) m)
    have h2 : r₀⁻¹ ^ m * (C * r₁ ^ m) = C * (r₁ / r₀) ^ m := by
      rw [div_eq_inv_mul, mul_pow]; ring
    exact (h1.trans_eq h2).trans (hm₀ m (le_max_left m₀ 1))
  have hBm_norm_lt : ‖B ^ m‖ < 1 := by
    have h2 := mul_le_mul_of_nonneg_left hBm_le (pow_nonneg hr₀_pos.le m)
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr₀_pos.ne', one_pow, one_mul, mul_one] at h2
    exact h2.trans_lt (pow_lt_one₀ hr₀_pos.le hr₀_lt (by omega))
  exact ⟨r₀, m, hr₀_pos, hr₀_lt, le_max_right m₀ 1, hBm_le,
    isInvertible_id_sub_of_pow_norm_lt_one hBm_norm_lt⟩

private lemma exists_ball_adaptedNorm_lip {A : X → U → X} {xStar : X} {u : U}
    (hA : ContDiffAt ℝ 1 (Function.uncurry A) (xStar, u)) {r₀ : ℝ}
    (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < 1) {m : ℕ} (hm_ge : 1 ≤ m)
    (hBm_le : r₀⁻¹ ^ m * ‖(partialFDerivX A xStar u) ^ m‖ ≤ 1) :
    ∃ η > 0, ∀ x y : X,
      adaptedNorm (partialFDerivX A xStar u) r₀ m (x - xStar) ≤ η / 2 →
      adaptedNorm (partialFDerivX A xStar u) r₀ m (y - xStar) ≤ η / 2 →
      adaptedNorm (partialFDerivX A xStar u) r₀ m (A x u - A y u) ≤
        ((1 + r₀) / 2) * adaptedNorm (partialFDerivX A xStar u) r₀ m (x - y) := by
  set BStar := partialFDerivX A xStar u
  set MStar := adaptedNormConst BStar r₀ m
  have hMStar_pos : 0 < MStar :=
    lt_of_lt_of_le zero_lt_one (adaptedNormConst_ge_one BStar hr₀_pos.le hm_ge)
  have hfu_cd : ContDiffAt ℝ 1 (fun x ↦ A x u) xStar :=
    hA.comp xStar (contDiffAt_id.prodMk contDiffAt_const)
  have hdiff : DifferentiableAt ℝ (fun x ↦ A x u) xStar := hfu_cd.differentiableAt (by simp)
  have hstrict : HasStrictFDerivAt (fun x ↦ A x u) BStar xStar := by
    simpa only [BStar, partialFDerivX_def] using
      ContDiffAt.hasStrictFDerivAt hfu_cd hdiff.hasFDerivAt (by simp)
  have hev : ∀ᶠ p : X × X in 𝓝 (xStar, xStar),
      ‖A p.1 u - A p.2 u - BStar (p.1 - p.2)‖ ≤ ((1 - r₀) / (2 * MStar)) * ‖p.1 - p.2‖ :=
    hstrict.isLittleO.bound (by positivity)
  obtain ⟨η, hη_pos, hη⟩ := Metric.nhds_basis_ball.eventually_iff.mp hev
  refine ⟨η, hη_pos, fun x y hx hy ↦ ?_⟩
  have hdist : dist (x, y) (xStar, xStar) < η := by
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    exact max_lt
      ((norm_le_adaptedNorm BStar hr₀_pos.le hm_ge _).trans_lt (hx.trans_lt (half_lt_self hη_pos)))
      ((norm_le_adaptedNorm BStar hr₀_pos.le hm_ge _).trans_lt (hy.trans_lt (half_lt_self hη_pos)))
  have hdecomp : A x u - A y u = BStar (x - y) + (A x u - A y u - BStar (x - y)) := by abel
  have hterm2 : adaptedNorm BStar r₀ m (A x u - A y u - BStar (x - y)) ≤
      ((1 - r₀) / 2) * adaptedNorm BStar r₀ m (x - y) := by
    have h1 := (adaptedNorm_le_mul BStar hr₀_pos.le m _).trans
      (mul_le_mul_of_nonneg_left (hη hdist) hMStar_pos.le)
    have hMne : MStar ≠ 0 := hMStar_pos.ne'
    have h2 : MStar * (((1 - r₀) / (2 * MStar)) * ‖x - y‖) = ((1 - r₀) / 2) * ‖x - y‖ := by
      field_simp
    exact (h1.trans_eq h2).trans (mul_le_mul_of_nonneg_left
      (norm_le_adaptedNorm BStar hr₀_pos.le hm_ge _)
      (div_nonneg (sub_nonneg.mpr hr₀_lt.le) zero_le_two))
  calc adaptedNorm BStar r₀ m (A x u - A y u)
      = adaptedNorm BStar r₀ m (BStar (x - y) + (A x u - A y u - BStar (x - y))) :=
        congr_arg (adaptedNorm BStar r₀ m) hdecomp
    _ ≤ adaptedNorm BStar r₀ m (BStar (x - y)) +
          adaptedNorm BStar r₀ m (A x u - A y u - BStar (x - y)) :=
        adaptedNorm_add_le BStar hr₀_pos.le m _ _
    _ ≤ r₀ * adaptedNorm BStar r₀ m (x - y) + ((1 - r₀) / 2) * adaptedNorm BStar r₀ m (x - y) :=
        add_le_add (adaptedNorm_apply_le hr₀_pos hBm_le _) hterm2
    _ = ((1 + r₀) / 2) * adaptedNorm BStar r₀ m (x - y) := by ring

private lemma tendsto_fwdJacLate_of_adaptedNorm {A : X → U → X} (x₀ : U → X)
    (Xdot₀ : U → (U →L[ℝ] X)) {u : U} {xStar : X}
    (hA : ContDiffAt ℝ 1 (Function.uncurry A) (xStar, u))
    (hx_tendsto : Tendsto (fun k ↦ fpiIter A x₀ k u) atTop (𝓝 xStar))
    {r₀ : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < 1) {m : ℕ} (hm_ge : 1 ≤ m)
    (hBm_le : r₀⁻¹ ^ m * ‖(partialFDerivX A xStar u) ^ m‖ ≤ 1)
    (hinv_id_sub : (ContinuousLinearMap.id ℝ X - partialFDerivX A xStar u).IsInvertible)
    (T' : ℕ) :
    Tendsto (fun k ↦ fwdJacLate A x₀ Xdot₀ T' k u) atTop
      (𝓝 ((ContinuousLinearMap.id ℝ X - partialFDerivX A xStar u).inverse.comp
        (partialFDerivU A xStar u))) := by
  set BStar := partialFDerivX A xStar u
  set CStar := partialFDerivU A xStar u
  set JStar := (ContinuousLinearMap.id ℝ X - BStar).inverse.comp CStar
  set MStar := adaptedNormConst BStar r₀ m
  have hMStar_pos : 0 < MStar :=
    lt_of_lt_of_le zero_lt_one (adaptedNormConst_ge_one BStar hr₀_pos.le hm_ge)
  have hJStar : JStar = BStar.comp JStar + CStar := by
    have hsub : JStar - BStar.comp JStar = CStar := by
      calc JStar - BStar.comp JStar
          = (ContinuousLinearMap.id ℝ X - BStar).comp JStar := by ext du; simp
        _ = ((ContinuousLinearMap.id ℝ X - BStar).comp
              (ContinuousLinearMap.id ℝ X - BStar).inverse).comp CStar := by
            dsimp only [JStar]; rw [ContinuousLinearMap.comp_assoc]
        _ = CStar := by rw [hinv_id_sub.self_comp_inverse, ContinuousLinearMap.id_comp]
    exact sub_eq_iff_eq_add'.mp hsub
  have hx_shift : Tendsto (fun k ↦ fpiIter A x₀ (k + T') u) atTop (𝓝 xStar) :=
    hx_tendsto.comp (tendsto_add_atTop_nat T')
  have hB_tendsto : Tendsto (fun k ↦ iterJacobianX A x₀ (k + T') u) atTop (𝓝 BStar) := by
    simpa only [Function.comp_def, iterJacobianX_def] using
      (continuousAt_partialFDerivX_of_contDiffAt hA).tendsto.comp hx_shift
  have hC_tendsto : Tendsto (fun k ↦ iterJacobianU A x₀ (k + T') u) atTop (𝓝 CStar) := by
    simpa only [Function.comp_def, iterJacobianU_def] using
      (continuousAt_partialFDerivU_of_contDiffAt hA).tendsto.comp hx_shift
  have hB_ev : ∀ᶠ k in atTop,
      ‖iterJacobianX A x₀ (k + T') u - BStar‖ ≤ (1 - r₀) / (2 * MStar) := by
    filter_upwards [(Metric.tendsto_nhds.mp hB_tendsto) ((1 - r₀) / (2 * MStar)) (by positivity)]
      with k hk
    rw [dist_eq_norm] at hk; exact hk.le
  rcases eventually_atTop.mp hB_ev with ⟨K₀, hK₀⟩
  let ηSeq : ℕ → ℝ := fun k ↦ adaptedOpNorm BStar r₀ m
    ((iterJacobianX A x₀ (k + T') u - BStar).comp JStar + iterJacobianU A x₀ (k + T') u - CStar)
  have hηSeq_tendsto : Tendsto ηSeq atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ (iterJacobianX A x₀ (k + T') u - BStar).comp JStar) atTop (𝓝 0) :=
      by simpa only [Function.comp_def, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.compL_apply, map_zero] using
        (((ContinuousLinearMap.compL ℝ U X X).flip JStar).continuous.tendsto 0).comp
          (by simpa using hB_tendsto.sub_const BStar)
    have hsum : Tendsto (fun k ↦ (iterJacobianX A x₀ (k + T') u - BStar).comp JStar +
        iterJacobianU A x₀ (k + T') u - CStar) atTop (𝓝 0) := by
      simpa [add_sub_assoc] using h1.add (by simpa using hC_tendsto.sub_const CStar)
    refine squeeze_zero (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
      (fun k ↦ adaptedOpNorm_le_mul BStar hr₀_pos.le m _) ?_
    simpa only [norm_zero, mul_zero] using hsum.norm.const_mul MStar
  let d : ℕ → ℝ := fun k ↦ adaptedOpNorm BStar r₀ m (fwdJacLate A x₀ Xdot₀ T' k u - JStar)
  have hd_step : ∀ k,
      d (k + 1) ≤ (r₀ + MStar * ‖iterJacobianX A x₀ (k + T') u - BStar‖) * d k + ηSeq k := by
    intro k
    set E := fwdJacLate A x₀ Xdot₀ T' k u - JStar
    set Bk := iterJacobianX A x₀ (k + T') u
    set Ck := iterJacobianU A x₀ (k + T') u
    have hdecomp : fwdJacLate A x₀ Xdot₀ T' (k + 1) u - JStar =
        BStar.comp E + (Bk - BStar).comp E + ((Bk - BStar).comp JStar + Ck - CStar) := by
      conv_lhs => rw [fwdJacLate_succ, hJStar]
      ext du; simp only [E, Bk, Ck, add_apply, sub_apply, ContinuousLinearMap.comp_apply, map_sub]
      abel
    calc d (k + 1)
        = adaptedOpNorm BStar r₀ m (BStar.comp E + (Bk - BStar).comp E +
            ((Bk - BStar).comp JStar + Ck - CStar)) :=
          congr_arg (adaptedOpNorm BStar r₀ m) hdecomp
      _ ≤ adaptedOpNorm BStar r₀ m (BStar.comp E + (Bk - BStar).comp E) + ηSeq k :=
          adaptedOpNorm_add_le BStar hr₀_pos.le m _ _
      _ ≤ adaptedOpNorm BStar r₀ m (BStar.comp E) +
            adaptedOpNorm BStar r₀ m ((Bk - BStar).comp E) + ηSeq k :=
          add_le_add (adaptedOpNorm_add_le BStar hr₀_pos.le m _ _) le_rfl
      _ ≤ r₀ * d k + (MStar * ‖Bk - BStar‖) * d k + ηSeq k :=
          add_le_add (add_le_add (adaptedOpNorm_comp_B_le hr₀_pos hBm_le E)
            (adaptedOpNorm_comp_le BStar hr₀_pos.le hm_ge (Bk - BStar) E)) le_rfl
      _ = (r₀ + MStar * ‖Bk - BStar‖) * d k + ηSeq k := by ring
  have hd_shift : Tendsto (fun j ↦ d (K₀ + j)) atTop (𝓝 0) := by
    refine tendsto_zero_of_sub_linear_perturbation (η := fun j ↦ ηSeq (K₀ + j))
      (q := (1 + r₀) / 2) (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
      (by linarith) (by linarith) (fun j ↦ ?_)
      (by simpa only [Nat.add_comm] using (tendsto_add_atTop_iff_nat K₀).mpr hηSeq_tendsto)
    rw [show K₀ + (j + 1) = (K₀ + j) + 1 by omega]
    have hcoeff : r₀ + MStar * ‖iterJacobianX A x₀ ((K₀ + j) + T') u - BStar‖ ≤ (1 + r₀) / 2 := by
      have h1 := add_le_add_right (mul_le_mul_of_nonneg_left
        (hK₀ (K₀ + j) (Nat.le_add_right K₀ j)) hMStar_pos.le) r₀
      have hMne : MStar ≠ 0 := hMStar_pos.ne'
      exact h1.trans_eq (by field_simp; ring)
    exact (hd_step (K₀ + j)).trans (add_le_add (mul_le_mul_of_nonneg_right hcoeff
      (Finset.sum_nonneg fun _ _ ↦ by positivity)) le_rfl)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ norm_le_adaptedOpNorm BStar hr₀_pos.le hm_ge _) ?_
  rw [← tendsto_add_atTop_iff_nat K₀]
  simpa only [Nat.add_comm] using hd_shift

/-- Local asymptotic convergence of fixed-point iterates and late-started forward-mode AD
Jacobians to `x^*` and `(I - D_x A(x^*, u))⁻¹ D_u A(x^*, u)` when `A` is locally `C^1` at
`(x^*, u)` and the Gelfand spectral radius of `D_x A(x^*, u)` is strictly less than `1`. -/
theorem tendsto_fpiIter_and_fwdJacLate_of_gelfandRadius_lt_one [CompleteSpace X]
    {A : X → U → X} (x₀ : U → X) (Xdot₀ : U → (U →L[ℝ] X))
    {u : U} {xStar : X} (hfix : A xStar u = xStar)
    (hA : ContDiffAt ℝ 1 (Function.uncurry A) (xStar, u))
    (hrho : gelfandRadius (partialFDerivX A xStar u) < 1) :
    ∃ δ > 0, ∀ {N : ℕ}, fpiIter A x₀ N u ∈ Metric.closedBall xStar δ →
      Tendsto (fun k ↦ fpiIter A x₀ k u) atTop (𝓝 xStar) ∧
      ∀ T' : ℕ, Tendsto (fun k ↦ fwdJacLate A x₀ Xdot₀ T' k u) atTop
        (𝓝 ((ContinuousLinearMap.id ℝ X - partialFDerivX A xStar u).inverse.comp
          (partialFDerivU A xStar u))) := by
  set BStar := partialFDerivX A xStar u
  obtain ⟨r₀, m, hr₀_pos, hr₀_lt, hm_ge, hBm_le, hinv_id_sub⟩ :=
    exists_adapted_contraction_of_gelfandRadius_lt_one BStar hrho
  obtain ⟨η, hη_pos, hadapted_lip⟩ :=
    exists_ball_adaptedNorm_lip hA hr₀_pos hr₀_lt hm_ge hBm_le
  set MStar := adaptedNormConst BStar r₀ m
  have hMStar_pos : 0 < MStar :=
    lt_of_lt_of_le zero_lt_one (adaptedNormConst_ge_one BStar hr₀_pos.le hm_ge)
  refine ⟨η / (2 * MStar), by positivity, fun {N} hN ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hN
  have hN_adapted : adaptedNorm BStar r₀ m (fpiIter A x₀ N u - xStar) ≤ η / 2 := by
    have h1 := (adaptedNorm_le_mul BStar hr₀_pos.le m _).trans
      (mul_le_mul_of_nonneg_left hN hMStar_pos.le)
    have hMne : adaptedNormConst BStar r₀ m ≠ 0 := hMStar_pos.ne'
    exact h1.trans_eq (by dsimp only [MStar]; field_simp)
  have hxStar_zero : adaptedNorm BStar r₀ m (xStar - xStar) = 0 := by
    simp only [adaptedNorm, sub_self, map_zero, norm_zero, mul_zero, Finset.sum_const_zero]
  have hfpi_adapted : ∀ j : ℕ,
      adaptedNorm BStar r₀ m (fpiIter A x₀ (N + j) u - xStar) ≤ η / 2 ∧
        adaptedNorm BStar r₀ m (fpiIter A x₀ (N + j) u - xStar) ≤
          ((1 + r₀) / 2) ^ j * adaptedNorm BStar r₀ m (fpiIter A x₀ N u - xStar) := by
    intro j
    induction j with
    | zero => simpa using hN_adapted
    | succ j ih =>
      rcases ih with ⟨hmem, hbnd⟩
      have hstep : adaptedNorm BStar r₀ m (fpiIter A x₀ (N + (j + 1)) u - xStar) ≤
          ((1 + r₀) / 2) * adaptedNorm BStar r₀ m (fpiIter A x₀ (N + j) u - xStar) := by
        conv_lhs => rw [show N + (j + 1) = (N + j) + 1 by omega, fpiIter_succ, ← hfix]
        exact hadapted_lip _ xStar hmem (by rw [hxStar_zero]; positivity)
      refine ⟨?_, ?_⟩
      · exact hstep.trans ((mul_le_mul (by linarith) hmem
          (Finset.sum_nonneg fun _ _ ↦ by positivity) zero_le_one).trans_eq (one_mul _))
      · exact hstep.trans ((mul_le_mul_of_nonneg_left hbnd (by linarith)).trans_eq (by ring))
  have hx_tendsto : Tendsto (fun k ↦ fpiIter A x₀ k u) atTop (𝓝 xStar) := by
    have hshift : Tendsto (fun j ↦ fpiIter A x₀ (N + j) u) atTop (𝓝 xStar) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun j ↦ (norm_le_adaptedNorm BStar hr₀_pos.le hm_ge _).trans (hfpi_adapted j).2) ?_
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).mul_const
        (adaptedNorm BStar r₀ m (fpiIter A x₀ N u - xStar))
    rw [← tendsto_add_atTop_iff_nat N]
    simpa only [Nat.add_comm] using hshift
  exact ⟨hx_tendsto, tendsto_fwdJacLate_of_adaptedNorm x₀ Xdot₀ hA hx_tendsto hr₀_pos hr₀_lt
    hm_ge hBm_le hinv_id_sub⟩

end LocalAsymptoticConvergence

end Papers.arxiv_2602_19733
