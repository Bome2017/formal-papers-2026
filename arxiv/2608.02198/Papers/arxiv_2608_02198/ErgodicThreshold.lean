/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabeau Birindelli, Giulio Galise, Hitoshi
   Ishii, "Balance between degenerate elliptic operators and coercive Hamiltonians",
   arXiv:2608.02198, https://arxiv.org/abs/2608.02198. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_02198.Defs
public import Papers.arxiv_2608_02198.RadialExistence
public import Papers.arxiv_2608_02198.SubTopEigenvalue
public import Papers.arxiv_2608_02198.TopEigenvalueRadial

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Generalized Ergodic Threshold Estimates (`arXiv:2608.02198`, Section 5.2)

Formalization of Remarks 5.9, 5.10, and 5.11 from Section 5.2 of Isabeau Birindelli, Giulio
Galise, and Hitoshi Ishii,
*Balance between degenerate elliptic operators and coercive Hamiltonians* (`arXiv:2608.02198`),
under standard Lean axioms.

## Main declarations

* `ergodicThreshold_antitone_index`, `ergodicThreshold_le_of_contDiffOn_index`,
  `ergodicThreshold_le_quad_ball`, `no_ergodic_blowUp_subtop`,
  `no_ergodic_blowUp_solution_subtop`, `quad_const_lt_integralConst_pow`: Remark 5.9 — index
  monotonicity $\mu_N^* \le \cdots \le \mu_1^*$, general $C^2$ upper bound, explicit quadratic
  ball upper bound, sub-top nonexistence of ergodic blow-up solutions, and sharpness of the
  integral constant over the quadratic constant.
* `agBeta`, `ergodicThreshold_ge_neg_agBeta`, `agBeta_lt_ball_bound`: Remark 5.10 — sharp
  lower bound $\mu_i^*(\Omega, f) \ge -\beta(\Omega, f)$ for $i < N$ improving the ball
  ergodic bound.
* `openStrip`, `ergodicThreshold_le_strip`: Remark 5.11 — one-dimensional strip upper bound
  $\mu_N^*(\Omega, f) \le -\inf_\Omega f - (I_p / R)^{p/(p-1)}$ when $\Omega$ lies in a strip
  of width $2R$.

## Source correspondence

Corresponds to `BirGalIsh2026v14.tex` (`arXiv:2608.02198`):
* Section 5.2, Remark 5.9: `ergodicThreshold_antitone_index`,
  `ergodicThreshold_le_of_contDiffOn_index`, `ergodicThreshold_le_quad_ball`,
  `no_ergodic_blowUp_subtop`, `no_ergodic_blowUp_solution_subtop`,
  `quad_const_lt_integralConst_pow`.
* Section 5.2, Remark 5.10:
  `agBeta`, `ergodicThreshold_ge_neg_agBeta`, `agBeta_lt_ball_bound`.
* Section 5.2, Remark 5.11: `openStrip`, `ergodicThreshold_le_strip`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_02198

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped Gradient InnerProductSpace NNReal

private abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-! ### Shared Helpers for Ergodic Threshold Sets -/

section Helpers

variable {N : ℕ}

private lemma nontrivial_euc (hN : 0 < N) : Nontrivial (Euc N) :=
  ⟨⟨EuclideanSpace.single ⟨0, hN⟩ (1 : ℝ), 0, by
    intro h; have := congrArg (fun v : Euc N ↦ v ⟨0, hN⟩) h; simp at this⟩⟩

private lemma sphere_nonempty_of_pos (hN : 0 < N) (y : Euc N) {r : ℝ} (hr : 0 < r) :
    (sphere y r).Nonempty := by
  have := nontrivial_euc hN
  exact NormedSpace.sphere_nonempty.mpr hr.le

private lemma isSubsolutionOn_zero_of_bddBelow {Ω : Set (Euc N)} (hΩ : IsOpen Ω)
    (i : Fin N) {p : ℝ} (hp : 0 < p) {f : Euc N → ℝ} (hf_lo : BddBelow (f '' Ω)) :
    Viscosity.IsSubsolutionOn Ω (eigOp i p 0 (fun x ↦ f x + (-sInf (f '' Ω))))
      (fun _ ↦ 0) := by
  rw [Viscosity.isSubsolutionOn_iff_classical hΩ contDiffOn_const
    (isDegenerateElliptic_eigOp i p 0 _)]
  intro x hx
  have hgrad : ∇ (fun _ : Euc N ↦ (0 : ℝ)) x = 0 := by simp [gradient]
  have hhess : TauCeti.hessianOperator (fun _ : Euc N ↦ (0 : ℝ)) x = 0 := by
    rw [← TauCeti.fderiv_gradient,
      show ∇ (fun _ : Euc N ↦ (0 : ℝ)) = fun _ ↦ 0 from funext fun _ ↦ by simp [gradient]]
    simp
  rw [eigOp_apply, hgrad, hhess, eigVal_def, Viscosity.orderedEig_zero, norm_zero,
    Real.zero_rpow hp.ne']
  linarith [csInf_le hf_lo (mem_image_of_mem f hx)]

private lemma ergodicThreshold_set_nonempty {Ω : Set (Euc N)} (hΩ : IsOpen Ω)
    (i : Fin N) {p : ℝ} (hp : 0 < p) {f : Euc N → ℝ} (hf_lo : BddBelow (f '' Ω)) :
    {μ : ℝ | ∃ φ : Euc N → ℝ, ContinuousOn φ (closure Ω) ∧
      Viscosity.IsSubsolutionOn Ω (eigOp i p 0 (fun x ↦ f x + μ)) φ}.Nonempty :=
  ⟨-sInf (f '' Ω), fun _ ↦ 0, continuousOn_const,
    isSubsolutionOn_zero_of_bddBelow hΩ i hp hf_lo⟩

private lemma ergodicThreshold_mem_ge_of_ball (hN : 0 < N) (i : Fin N)
    {p r : ℝ} (hp : p ∈ Set.Ioc 1 2) (hr : 0 < r)
    {y : Euc N} {Ω : Set (Euc N)} (hball : ball y r ⊆ Ω)
    {f : Euc N → ℝ} (hf_hi : BddAbove (f '' ball y r)) {μ : ℝ} {φ : Euc N → ℝ}
    (hφ_cont : ContinuousOn φ (closure Ω))
    (hφ_sub : Viscosity.IsSubsolutionOn Ω (eigOp i p 0 (fun x ↦ f x + μ)) φ) :
    -topBallErgodicConst p r - sSup (f '' ball y r) ≤ μ := by
  have := nontrivial_euc hN
  set iN : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  set C : ℝ := topBallErgodicConst p r
  set M : ℝ := sSup (f '' ball y r)
  by_contra! hlt
  set η : ℝ := -C - (M + μ)
  have hη : 0 < η := by dsimp [η]; linarith
  obtain ⟨u, _, hu_cd2, hu_cl, hu_blow⟩ := exists_radial_blowUp_lambdaN_ball_center hN y hp hr
  have hcl_sub : closedBall y r ⊆ closure Ω := by
    rw [← closure_ball y hr.ne']
    exact closure_mono hball
  obtain ⟨xK, _, hxK_max⟩ := (isCompact_closedBall y r).exists_isMaxOn
    ⟨y, mem_closedBall_self hr.le⟩ (hφ_cont.mono hcl_sub)
  set c : ℝ := u y - φ y + 1
  let uc : Euc N → ℝ := fun x ↦ u x - c
  obtain ⟨δ, hδ_pos, hδ_blow⟩ := (tendsToInfinityOnBoundary_iff.mp
    (isBlowUpSolution_iff.mp hu_blow).2.2) (φ xK + c)
  set r' : ℝ := max (r / 2) (r - δ / 2)
  have hr'_pos : 0 < r' := lt_max_of_lt_left (half_pos hr)
  have hr'_lt : r' < r := max_lt (half_lt_self hr) (by linarith)
  have hcl'_sub : closedBall y r' ⊆ ball y r := closedBall_subset_ball hr'_lt
  have hball'_sub : ball y r' ⊆ ball y r := ball_subset_ball hr'_lt.le
  have hcl'_eq : closure (ball y r') = closedBall y r' := closure_ball y hr'_pos.ne'
  have hφ_sub' : Viscosity.IsSubsolutionOn (ball y r')
      (eigOp iN p 0 (fun _ ↦ -C - η)) φ := by
    refine (hφ_sub.mono isOpen_ball (hball'_sub.trans hball)).mono_op fun x hx _ q X ↦ ?_
    simp only [eigOp_apply, zero_mul, add_zero]
    have hij : i ≤ iN := by
      change i.1 ≤ N - 1; omega
    have heig : eigVal i X ≤ eigVal iN X := by
      rw [eigVal_def, eigVal_def]
      exact Viscosity.orderedEig_monotone_index _ hij X
    have hfx : f x ≤ M := le_csSup hf_hi (mem_image_of_mem f (hball'_sub hx))
    have hEq : -C - η = M + μ := by dsimp [η]; ring
    linarith
  have huc_cd2 : ContDiffOn ℝ 2 uc (ball y r) := hu_cd2.sub contDiffOn_const
  have huc_sup : Viscosity.IsSupersolutionOn (ball y r')
      (eigOp iN p 0 (fun _ ↦ -C)) uc := by
    rw [Viscosity.isSupersolutionOn_iff_classical isOpen_ball (huc_cd2.mono hball'_sub)
      (isDegenerateElliptic_eigOp iN p 0 _)]
    intro x hx
    have hgrad : ∇ uc x = ∇ u x := by
      have h1 : fderiv ℝ uc x = fderiv ℝ u x := by
        have hhd := ((hu_cd2.contDiffAt (isOpen_ball.mem_nhds (hball'_sub hx))).differentiableAt
          (by norm_num)).hasFDerivAt.sub_const c
        simpa [uc] using hhd.fderiv
      simp [gradient, h1]
    have hhess : TauCeti.hessianOperator uc x = TauCeti.hessianOperator u x := by
      rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient]
      refine Filter.EventuallyEq.fderiv_eq ?_
      filter_upwards [isOpen_ball.mem_nhds (hball'_sub hx)] with z hz
      have h1 : fderiv ℝ uc z = fderiv ℝ u z := by
        have hhd := ((hu_cd2.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt
          (by norm_num)).hasFDerivAt.sub_const c
        simpa [uc] using hhd.fderiv
      simp [gradient, h1]
    have hcl := hu_cl x (hball'_sub hx)
    simp only [eigOp_apply, zero_mul, add_zero] at hcl ⊢
    rw [hgrad, hhess]; linarith
  have hbdry : ∀ x ∈ frontier (ball y r'), φ x ≤ uc x := fun x hx ↦ by
    rw [frontier_ball y hr'_pos.ne'] at hx
    have hnx : ‖x - y‖ = r' := by simpa [mem_sphere, dist_eq_norm] using hx
    have hx_ball : x ∈ ball y r := by simpa [mem_ball, dist_eq_norm, hnx] using hr'_lt
    have hφx : φ x ≤ φ xK := hxK_max (ball_subset_closedBall hx_ball)
    set z : Euc N := y + (r / r') • (x - y)
    have hz_fr : z ∈ frontier (ball y r) := by
      rw [frontier_ball y hr.ne', mem_sphere, dist_eq_norm,
        show z - y = (r / r') • (x - y) by dsimp [z]; abel, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos hr hr'_pos), hnx, div_mul_cancel₀ _ hr'_pos.ne']
    have hdist : Metric.infDist x (frontier (ball y r)) < δ := by
      calc Metric.infDist x (frontier (ball y r)) ≤ dist x z := Metric.infDist_le_dist_of_mem hz_fr
        _ = r - r' := by
            rw [dist_eq_norm,
              show x - z = (1 - r / r') • (x - y) by dsimp [z]; rw [sub_smul, one_smul]; abel,
              norm_smul, Real.norm_eq_abs, hnx]
            have hneg : 1 - r / r' < 0 := by rw [sub_lt_zero, one_lt_div hr'_pos]; exact hr'_lt
            rw [abs_of_neg hneg]; field_simp [hr'_pos.ne']; ring
        _ < δ := by linarith [le_max_right (r / 2) (r - δ / 2)]
    have hux : φ xK + c ≤ u x := hδ_blow x hx_ball hdist
    dsimp [uc]; linarith
  have hcomp := comparison_eigOp_strict isOpen_ball isBounded_ball iN
    (zero_lt_one.trans hp.1) hη continuousOn_const
    ((hφ_cont.mono (hcl'_eq ▸ (hcl'_sub.trans hball).trans subset_closure)).upperSemicontinuousOn)
    ((huc_cd2.continuousOn.mono (hcl'_eq ▸ hcl'_sub)).lowerSemicontinuousOn)
    hφ_sub' huc_sup hbdry
  have hy_cl : y ∈ closure (ball y r') := subset_closure (mem_ball_self hr'_pos)
  have hle_y := hcomp y hy_cl
  dsimp [uc, c] at hle_y
  linarith

private lemma ergodicThreshold_set_bddBelow_of_bddAbove {Ω : Set (Euc N)} (hΩ : IsOpen Ω)
    (hΩ_ne : Ω.Nonempty) (i : Fin N) {p : ℝ} (hp : p ∈ Set.Ioc 1 2)
    {f : Euc N → ℝ} (hf_hi : BddAbove (f '' Ω)) :
    BddBelow {μ : ℝ | ∃ φ : Euc N → ℝ, ContinuousOn φ (closure Ω) ∧
      Viscosity.IsSubsolutionOn Ω (eigOp i p 0 (fun x ↦ f x + μ)) φ} := by
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
  refine ⟨-topBallErgodicConst p r - sSup (f '' ball x₀ r), ?_⟩
  rintro μ ⟨φ, hφ_cont, hφ_sub⟩
  exact ergodicThreshold_mem_ge_of_ball (Fin.pos i) i hp hr hball
    (hf_hi.mono (image_mono hball)) hφ_cont hφ_sub

private lemma ergodicThreshold_set_bddBelow_of_continuousOn {Ω : Set (Euc N)} (hΩ : IsOpen Ω)
    (hΩ_ne : Ω.Nonempty) (i : Fin N) {p : ℝ} (hp : p ∈ Set.Ioc 1 2)
    {f : Euc N → ℝ} (hf : ContinuousOn f Ω) :
    BddBelow {μ : ℝ | ∃ φ : Euc N → ℝ, ContinuousOn φ (closure Ω) ∧
      Viscosity.IsSubsolutionOn Ω (eigOp i p 0 (fun x ↦ f x + μ)) φ} := by
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
  have hr : 0 < r₁ / 2 := half_pos hr₁
  have hcl : closedBall x₀ (r₁ / 2) ⊆ Ω := (closedBall_subset_ball (half_lt_self hr₁)).trans hball₁
  have hbdd : BddAbove (f '' ball x₀ (r₁ / 2)) :=
    ((isCompact_closedBall x₀ (r₁ / 2)).image_of_continuousOn (hf.mono hcl)).bddAbove.mono
      (image_mono ball_subset_closedBall)
  refine ⟨-topBallErgodicConst p (r₁ / 2) - sSup (f '' ball x₀ (r₁ / 2)), ?_⟩
  rintro μ ⟨φ, hφ_cont, hφ_sub⟩
  exact ergodicThreshold_mem_ge_of_ball (Fin.pos i) i hp hr (ball_subset_closedBall.trans hcl)
    hbdd hφ_cont hφ_sub

private lemma ergodicThreshold_le_of_classical_subsolution {Ω : Set (Euc N)} (hΩ : IsOpen Ω)
    (hΩ_ne : Ω.Nonempty) (i : Fin N) {p : ℝ} (hp : p ∈ Set.Ioc 1 2)
    {f : Euc N → ℝ} (hf : ContinuousOn f Ω)
    {ψ : Euc N → ℝ} (hψ_cd2 : ContDiffOn ℝ 2 ψ Ω) (hψ_cont : ContinuousOn ψ (closure Ω))
    {μ : ℝ} (hμ : ∀ x ∈ Ω, -eigVal i (TauCeti.hessianOperator ψ x) + ‖∇ ψ x‖ ^ p - f x ≤ μ) :
    ergodicThreshold i p Ω f ≤ μ := by
  rw [ergodicThreshold_def]
  refine csInf_le (ergodicThreshold_set_bddBelow_of_continuousOn hΩ hΩ_ne i hp hf) ⟨ψ, hψ_cont, ?_⟩
  rw [Viscosity.isSubsolutionOn_iff_classical hΩ hψ_cd2 (isDegenerateElliptic_eigOp i p 0 _)]
  intro x hx
  simp only [eigOp_apply, zero_mul, add_zero]
  linarith [hμ x hx]

private lemma toDual_symm_innerSL (w : Euc N) :
    (InnerProductSpace.toDual ℝ (Euc N)).symm (innerSL ℝ w) = w :=
  (InnerProductSpace.toDual ℝ (Euc N)).symm_apply_apply w

private lemma quad_grad_hess (k : ℝ) (x_R x : Euc N) :
    ∇ (fun z : Euc N ↦ (k / 2) * ‖z - x_R‖ ^ 2) x = k • (x - x_R) ∧
    TauCeti.hessianOperator (fun z : Euc N ↦ (k / 2) * ‖z - x_R‖ ^ 2) x =
      k • ContinuousLinearMap.id ℝ (Euc N) := by
  have hgrad_all : ∀ z : Euc N,
      ∇ (fun w : Euc N ↦ (k / 2) * ‖w - x_R‖ ^ 2) z = k • (z - x_R) := fun z ↦ by
    have h1 : HasFDerivAt (fun w : Euc N ↦ w - x_R) (ContinuousLinearMap.id ℝ (Euc N)) z :=
      (hasFDerivAt_id z).sub_const x_R
    have h2 : HasFDerivAt (fun w : Euc N ↦ ⟪w - x_R, w - x_R⟫_ℝ)
        (2 • innerSL ℝ (z - x_R)) z := by
      have hi := h1.inner ℝ h1
      refine hi.congr_fderiv ?_
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply, two_smul,
        add_apply, innerSL_apply_apply, real_inner_comm]
    have h3 : HasFDerivAt (fun w : Euc N ↦ (k / 2) * ‖w - x_R‖ ^ 2)
        (k • innerSL ℝ (z - x_R)) z := by
      have hc := (h2.const_mul (k / 2)).congr_of_eventuallyEq
        (f₁ := fun w : Euc N ↦ (k / 2) * ‖w - x_R‖ ^ 2)
        (Eventually.of_forall fun w ↦ by dsimp; rw [real_inner_self_eq_norm_sq])
      refine hc.congr_fderiv ?_
      ext v
      simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
      ring
    rw [gradient, h3.fderiv, map_smul, toDual_symm_innerSL]
  refine ⟨hgrad_all x, ?_⟩
  rw [← TauCeti.fderiv_gradient,
    show ∇ (fun w : Euc N ↦ (k / 2) * ‖w - x_R‖ ^ 2) = fun w ↦ k • (w - x_R) from
      funext hgrad_all]
  exact (((hasFDerivAt_id x).sub_const x_R).const_smul k).fderiv

end Helpers

/-! ### Remark 5.9: Index Monotonicity, Quadratic Ball Bound, and Sub-Top Nonexistence -/

section Remark5_9

variable {N : ℕ}

/-- **Remark 5.9**: index antitonicity of the generalized ergodic
threshold, $\mu_j^*(\Omega, f) \le \mu_i^*(\Omega, f)$ for $i \le j$. -/
theorem ergodicThreshold_antitone_index {i j : Fin N} (hij : i ≤ j)
    {p : ℝ} (hp : p ∈ Set.Ioc 1 2) {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf_lo : BddBelow (f '' Ω)) (hf_hi : BddAbove (f '' Ω)) :
    ergodicThreshold j p Ω f ≤ ergodicThreshold i p Ω f := by
  rcases Ω.eq_empty_or_nonempty with rfl | hΩ_ne
  · have hEq : ∀ k : Fin N,
        {μ : ℝ | ∃ φ : Euc N → ℝ, ContinuousOn φ (closure (∅ : Set (Euc N))) ∧
          Viscosity.IsSubsolutionOn ∅ (eigOp k p 0 (fun x ↦ f x + μ)) φ} = Set.univ := fun k ↦ by
      ext μ; simp only [mem_ofPred_eq, mem_univ, iff_true]
      exact ⟨fun _ ↦ 0, continuousOn_const, fun x hx ↦ hx.elim⟩
    rw [ergodicThreshold_def, ergodicThreshold_def, hEq j, hEq i]
  · rw [ergodicThreshold_def, ergodicThreshold_def]
    refine csInf_le_csInf
      (ergodicThreshold_set_bddBelow_of_bddAbove hΩ hΩ_ne j hp hf_hi)
      (ergodicThreshold_set_nonempty hΩ i (zero_lt_one.trans hp.1) hf_lo) ?_
    rintro μ ⟨φ, hφ_cont, hφ_sub⟩
    refine ⟨φ, hφ_cont, hφ_sub.mono_op fun x _ _ q X ↦ ?_⟩
    simp only [eigOp_apply, zero_mul, add_zero]
    have heig : eigVal i X ≤ eigVal j X := by
      rw [eigVal_def, eigVal_def]
      exact Viscosity.orderedEig_monotone_index _ hij X
    linarith

/-- **Remark 5.9**: general classical upper bound on $\mu_i^*(\Omega, f)$
by any test function $\psi \in C^2(\Omega) \cap C(\overline\Omega)$. -/
theorem ergodicThreshold_le_of_contDiffOn_index (i : Fin N)
    {p : ℝ} (hp : p ∈ Set.Ioc 1 2) {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf_cont : ContinuousOn f Ω)
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ_cd2 : ContDiffOn ℝ 2 ψ Ω)
    (hψ_cont : ContinuousOn ψ (closure Ω))
    (hbdd : BddAbove
      ((fun x ↦ -eigVal i (TauCeti.hessianOperator ψ x) + ‖∇ ψ x‖ ^ p - f x) '' Ω)) :
    ergodicThreshold i p Ω f ≤
      sSup ((fun x ↦ -eigVal i (TauCeti.hessianOperator ψ x) + ‖∇ ψ x‖ ^ p - f x) '' Ω) := by
  rcases Ω.eq_empty_or_nonempty with rfl | hΩ_ne
  · have hEq : {μ : ℝ | ∃ φ : Euc N → ℝ, ContinuousOn φ (closure (∅ : Set (Euc N))) ∧
        Viscosity.IsSubsolutionOn ∅ (eigOp i p 0 (fun x ↦ f x + μ)) φ} = Set.univ := by
      ext μ; simp only [mem_ofPred_eq, mem_univ, iff_true]
      exact ⟨fun _ ↦ 0, continuousOn_const, fun x hx ↦ hx.elim⟩
    rw [ergodicThreshold_def, hEq, image_empty, Real.sInf_univ, Real.sSup_empty]
  · exact ergodicThreshold_le_of_classical_subsolution hΩ hΩ_ne i hp hf_cont hψ_cd2 hψ_cont
      fun x hx ↦ le_csSup hbdd (mem_image_of_mem _ hx)

/-- **Remark 5.9**: explicit quadratic upper bound
$\mu_i^*(\Omega, f) \le -(p - 1) / (p R)^{p / (p - 1)} - \inf_\Omega f$ whenever
$\Omega \subseteq B_R(x_R)$. -/
theorem ergodicThreshold_le_quad_ball (i : Fin N)
    {p R : ℝ} (hp : p ∈ Set.Ioc 1 2) (hR : 0 < R) {x_R : EuclideanSpace ℝ (Fin N)}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    (hsub : Ω ⊆ ball x_R R) {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_cont : ContinuousOn f Ω) (hf_lo : BddBelow (f '' Ω)) :
    ergodicThreshold i p Ω f ≤
      -((p - 1) / (p * R) ^ (p / (p - 1))) - sInf (f '' Ω) := by
  have hp1 : 1 < p := hp.1
  have hp0 : 0 < p := zero_lt_one.trans hp1
  set k : ℝ := radialGammaArgmin p R / R
  have hk_pos : 0 < k := by
    dsimp [k]; rw [radialGammaArgmin_def]; positivity
  let ψ : Euc N → ℝ := fun x ↦ (k / 2) * ‖x - x_R‖ ^ 2
  have hψ_cd : ContDiff ℝ 2 ψ :=
    contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)
  have hval : -k + (k * R) ^ p = -((p - 1) / (p * R) ^ (p / (p - 1))) := by
    have hkR : k * R = radialGammaArgmin p R := div_mul_cancel₀ _ hR.ne'
    have hgam := radialGamma_argmin hp1 hR
    rw [radialGamma_def, radialGammaMin_def, abs_of_pos (by rw [← hkR]; positivity), ← hkR,
      neg_div, mul_div_cancel_right₀ _ hR.ne', neg_div] at hgam
    linarith
  refine ergodicThreshold_le_of_classical_subsolution hΩ hΩ_ne i hp hf_cont
    hψ_cd.contDiffOn hψ_cd.continuous.continuousOn fun x hx ↦ ?_
  have ⟨hgrad, hhess⟩ := quad_grad_hess k x_R x
  have heig : eigVal i (TauCeti.hessianOperator ψ x) = k := by
    rw [hhess, eigVal_def, Viscosity.orderedEig_smul_id]
  have hnx : ‖x - x_R‖ < R := by simpa [mem_ball, dist_eq_norm] using hsub hx
  have hgrad_le : ‖∇ ψ x‖ ^ p ≤ (k * R) ^ p := by
    rw [hgrad, norm_smul, Real.norm_eq_abs, abs_of_pos hk_pos]
    exact Real.rpow_le_rpow (mul_nonneg hk_pos.le (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hnx.le hk_pos.le) hp0.le
  have hfx : sInf (f '' Ω) ≤ f x := csInf_le hf_lo (mem_image_of_mem f hx)
  rw [heig]
  linarith

/-- **Remark 5.9**: for any sub-top index $i < N$ (`i.1 + 1 < N`), $p > 1$, open $\Omega$ with
an interior sphere point $x_0 \in \partial\Omega$, bounded-above $f$, and any $C \in \mathbb{R}$,
there is no USC boundary blow-up viscosity subsolution of $-\lambda_i(D^2 u) + |Du|^p = f + C$
in $\Omega$. -/
theorem no_ergodic_blowUp_subtop {i : Fin N} (hi : i.1 + 1 < N) {p : ℝ} (hp : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hsph : HasInteriorSphereAt Ω x₀)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf_hi : BddAbove (f '' Ω)) (C : ℝ) :
    ¬ ∃ u : EuclideanSpace ℝ (Fin N) → ℝ,
        UpperSemicontinuousOn u Ω ∧
        Viscosity.IsSubsolutionOn Ω (eigOp i p 0 (fun x ↦ f x + C)) u ∧
        TendsToInfinityOnBoundary Ω u := by
  rintro ⟨u, hu_usc, hu_sub, hu_blow⟩
  obtain ⟨M, hM⟩ := hf_hi
  have hu_const : Viscosity.IsSubsolutionOn Ω (eigOp i p 0 (fun _ ↦ M + C)) u := by
    refine hu_sub.mono_op fun x hx _ q X ↦ ?_
    simp only [eigOp_apply, zero_mul, add_zero]
    linarith [hM (mem_image_of_mem f hx)]
  exact no_blowUp_subsolution_subtop hi hp hΩ hsph
    ⟨u, hu_usc, hu_const, hu_blow.tendsto_atTop_of_mem_frontier (hasInteriorSphereAt_iff.mp hsph).1⟩

/-- **Remark 5.9** (solution corollary): for $i < N$, $p > 1$, open $\Omega$ with an interior
sphere point, bounded-above $f$, and any $C \in \mathbb{R}$, the ergodic blow-up problem
$-\lambda_i(D^2 u) + |Du|^p = f + C$ in $\Omega$, $u = +\infty$ on $\partial\Omega$, admits no
viscosity solution. -/
theorem no_ergodic_blowUp_solution_subtop {i : Fin N} (hi : i.1 + 1 < N) {p : ℝ} (hp : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hsph : HasInteriorSphereAt Ω x₀)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf_hi : BddAbove (f '' Ω)) (C : ℝ) :
    ¬ ∃ u : EuclideanSpace ℝ (Fin N) → ℝ,
        IsBlowUpSolution Ω i p 0 (fun x ↦ f x + C) u := by
  rintro ⟨u, hu⟩
  rw [isBlowUpSolution_iff] at hu
  exact no_ergodic_blowUp_subtop hi hp hΩ hsph hf_hi C
    ⟨u, hu.1.upperSemicontinuousOn, hu.2.1.1, hu.2.2⟩

/-- **Remark 5.9**: strict inequality
$(p - 1) / p^{p / (p - 1)} < I_p^{p / (p - 1)}$ for all $p \in (1, 2]$. -/
theorem quad_const_lt_integralConst_pow {p : ℝ} (hp : p ∈ Set.Ioc 1 2) :
    (p - 1) / p ^ (p / (p - 1)) < (integralConst p) ^ (p / (p - 1)) :=
  radialGammaMin_lt_integralConst_pow hp.1 hp.2

end Remark5_9

/-! ### Remark 5.10: Improved Lower Bound for Sub-Top Thresholds -/

section Remark5_10

variable {N : ℕ}

/-- The geometric threshold constant $\beta(\Omega, f)$ of Remark 5.10:
$\inf \{ (p - 1) / (p r)^{p/(p-1)} + \sup_{\partial B_r(y)} f : r > 0,\ \overline{B_r}(y)
\subseteq \Omega \}$. -/
def agBeta (p : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (f : EuclideanSpace ℝ (Fin N) → ℝ) : ℝ :=
  sInf {v : ℝ | ∃ (y : EuclideanSpace ℝ (Fin N)) (r : ℝ),
    0 < r ∧ closedBall y r ⊆ Ω ∧
      v = (p - 1) / (p * r) ^ (p / (p - 1)) + sSup (f '' sphere y r)}

/-- Unfolding equality for `agBeta`. -/
theorem agBeta_def (p : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (f : EuclideanSpace ℝ (Fin N) → ℝ) :
    agBeta p Ω f =
      sInf {v : ℝ | ∃ (y : EuclideanSpace ℝ (Fin N)) (r : ℝ),
        0 < r ∧ closedBall y r ⊆ Ω ∧
          v = (p - 1) / (p * r) ^ (p / (p - 1)) + sSup (f '' sphere y r)} := by
  rw [agBeta]

private lemma agBeta_set_bddBelow (hN : 0 < N) {p : ℝ} (hp : 1 < p)
    {Ω : Set (Euc N)} {f : Euc N → ℝ} (hf_lo : BddBelow (f '' Ω)) (hf_hi : BddAbove (f '' Ω)) :
    BddBelow {v : ℝ | ∃ (y : Euc N) (r : ℝ), 0 < r ∧ closedBall y r ⊆ Ω ∧
      v = (p - 1) / (p * r) ^ (p / (p - 1)) + sSup (f '' sphere y r)} := by
  refine ⟨sInf (f '' Ω), ?_⟩
  rintro v ⟨y, r, hr, hcl, rfl⟩
  obtain ⟨z, hz⟩ := sphere_nonempty_of_pos hN y hr
  have hzΩ : z ∈ Ω := hcl (sphere_subset_closedBall hz)
  have h1 : sInf (f '' Ω) ≤ f z := csInf_le hf_lo (mem_image_of_mem f hzΩ)
  have h2 : f z ≤ sSup (f '' sphere y r) :=
    le_csSup (hf_hi.mono (image_mono (sphere_subset_closedBall.trans hcl))) (mem_image_of_mem f hz)
  have h3 : 0 ≤ (p - 1) / (p * r) ^ (p / (p - 1)) := by
    have hp0 : 0 < p := zero_lt_one.trans hp
    have hp1 : 0 < p - 1 := sub_pos.mpr hp
    positivity
  linarith

private lemma exists_larger_closedBall_subset_open {Ω : Set (Euc N)} (hΩ : IsOpen Ω)
    {y : Euc N} {r : ℝ} (hr : 0 < r) (hcl : closedBall y r ⊆ Ω) :
    ∃ R > r, closedBall y R ⊆ Ω := by
  obtain ⟨δ, hδ_pos, hthick⟩ := (isCompact_closedBall y r).exists_thickening_subset_open hΩ hcl
  refine ⟨r + δ / 2, by linarith, fun x hx ↦ hthick ?_⟩
  rw [mem_thickening_iff]
  have hnx : ‖x - y‖ ≤ r + δ / 2 := by simpa [mem_closedBall, dist_eq_norm] using hx
  by_cases hle : ‖x - y‖ ≤ r
  · exact ⟨x, by simpa [mem_closedBall, dist_eq_norm] using hle, by simpa using hδ_pos⟩
  · push Not at hle
    have hx_pos : 0 < ‖x - y‖ := hr.trans hle
    set z : Euc N := y + (r / ‖x - y‖) • (x - y)
    refine ⟨z, ?_, ?_⟩
    · rw [mem_closedBall, dist_eq_norm, show z - y = (r / ‖x - y‖) • (x - y) by dsimp [z]; abel,
        norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr hx_pos), div_mul_cancel₀ _ hx_pos.ne']
    · rw [dist_eq_norm,
        show x - z = (1 - r / ‖x - y‖) • (x - y) by dsimp [z]; rw [sub_smul, one_smul]; abel,
        norm_smul, Real.norm_eq_abs]
      have hpos1 : 0 < 1 - r / ‖x - y‖ := by rw [sub_pos, div_lt_one hx_pos]; exact hle
      rw [abs_of_pos hpos1]
      have heq : (1 - r / ‖x - y‖) * ‖x - y‖ = ‖x - y‖ - r := by
        field_simp [hx_pos.ne']
      linarith

private lemma continuousOn_sSup_sphere (hN : 0 < N) {y : Euc N} {R : ℝ}
    {f : Euc N → ℝ} (hf : ContinuousOn f (closedBall y R)) :
    ContinuousOn (fun t : ℝ ↦ sSup (f '' sphere y t)) (Ioo 0 R) := by
  have huc : UniformContinuousOn f (closedBall y R) :=
    (isCompact_closedBall y R).uniformContinuousOn_of_continuous hf
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  have hstep : ∀ s t : ℝ, s ∈ Ioo 0 R → t ∈ Ioo 0 R → |s - t| < η →
      sSup (f '' sphere y s) ≤ sSup (f '' sphere y t) + ε / 2 := fun s t hs ht hst ↦ by
    have hs_ne : (f '' sphere y s).Nonempty := (sphere_nonempty_of_pos hN y hs.1).image f
    have ht_bdd : BddAbove (f '' sphere y t) :=
      ((isCompact_sphere y t).image_of_continuousOn
        (hf.mono (sphere_subset_closedBall.trans (closedBall_subset_closedBall ht.2.le)))).bddAbove
    refine csSup_le hs_ne ?_
    rintro _ ⟨x, hx, rfl⟩
    have hnx : ‖x - y‖ = s := by simpa [mem_sphere, dist_eq_norm] using hx
    have hx_cl : x ∈ closedBall y R := by
      rw [mem_closedBall, dist_eq_norm, hnx]; exact hs.2.le
    set z : Euc N := y + (t / s) • (x - y)
    have hz_sph : z ∈ sphere y t := by
      rw [mem_sphere, dist_eq_norm, show z - y = (t / s) • (x - y) by dsimp [z]; abel,
        norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos ht.1 hs.1), hnx,
        div_mul_cancel₀ _ hs.1.ne']
    have hz_cl : z ∈ closedBall y R :=
      closedBall_subset_closedBall ht.2.le (sphere_subset_closedBall hz_sph)
    have hdist : dist x z < η := by
      rw [dist_eq_norm,
        show x - z = (1 - t / s) • (x - y) by dsimp [z]; rw [sub_smul, one_smul]; abel,
        norm_smul, Real.norm_eq_abs, hnx]
      have heq : |1 - t / s| * s = |s - t| := calc
        |1 - t / s| * s = |1 - t / s| * |s| := by rw [abs_of_pos hs.1]
        _ = |(1 - t / s) * s| := (abs_mul _ _).symm
        _ = |s - t| := by congr 1; field_simp [hs.1.ne']
      rwa [heq]
    have hdiff : |f x - f z| < ε / 2 := by simpa [Real.dist_eq] using hη x hx_cl z hz_cl hdist
    have hfz : f z ≤ sSup (f '' sphere y t) := le_csSup ht_bdd (mem_image_of_mem f hz_sph)
    linarith [(abs_lt.mp hdiff).2]
  refine ⟨η, hη_pos, fun t ht hdt ↦ ?_⟩
  rw [Real.dist_eq] at hdt ⊢
  have h1 := hstep t t₀ ht ht₀ hdt
  have h2 := hstep t₀ t ht₀ ht (by rwa [abs_sub_comm])
  rw [abs_lt]; constructor <;> linarith

/-- **Remark 5.10**: for $i < N$ (`i.1 + 1 < N`), $p > 1$, open $\Omega$
containing a closed ball $\overline{B_r}(y) \subseteq \Omega$, and continuous bounded $f$ on
$\Omega$, the ergodic threshold satisfies $\mu_i^*(\Omega, f) \ge -\beta(\Omega, f)$. -/
theorem ergodicThreshold_ge_neg_agBeta (hN : 0 < N) {i : Fin N} (hi : i.1 + 1 < N)
    {p : ℝ} (hp : 1 < p) {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    (hball_ex : ∃ (y : EuclideanSpace ℝ (Fin N)) (r : ℝ), 0 < r ∧ closedBall y r ⊆ Ω)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf_cont : ContinuousOn f Ω)
    (hf_lo : BddBelow (f '' Ω)) :
    -agBeta p Ω f ≤ ergodicThreshold i p Ω f := by
  rw [ergodicThreshold_def]
  refine le_csInf (ergodicThreshold_set_nonempty hΩ i (zero_lt_one.trans hp) hf_lo) ?_
  rintro μ ⟨u, hu_cont, hu_sub⟩
  rw [neg_le, agBeta_def]
  obtain ⟨y₀, r₀, hr₀, hcl₀⟩ := hball_ex
  have hT_ne : {v : ℝ | ∃ (y : Euc N) (r : ℝ), 0 < r ∧ closedBall y r ⊆ Ω ∧
      v = (p - 1) / (p * r) ^ (p / (p - 1)) + sSup (f '' sphere y r)}.Nonempty :=
    ⟨_, y₀, r₀, hr₀, hcl₀, rfl⟩
  refine le_csInf hT_ne ?_
  rintro v ⟨y, r, hr, hcl, rfl⟩
  obtain ⟨R, hrR, hclR⟩ := exists_larger_closedBall_subset_open hΩ hr hcl
  have hR : 0 < R := hr.trans hrR
  let fTilde : ℝ → ℝ := fun t ↦ sSup (f '' sphere y t)
  have hfT_cont : ContinuousOn (fun t ↦ fTilde t + μ) (Ioo 0 R) :=
    (continuousOn_sSup_sphere hN (hf_cont.mono hclR)).add continuousOn_const
  let v_tr : Euc N → ℝ := fun z ↦ u (z + y)
  have hsub_tr : ball (0 : Euc N) R \ {0} ⊆ (· + y) ⁻¹' Ω := fun z hz ↦ by
    have hz_ball : z + y ∈ ball y R := by simpa [mem_ball, dist_eq_norm] using hz.1
    exact hclR (ball_subset_closedBall hz_ball)
  have hv_usc : UpperSemicontinuousOn v_tr (ball 0 R \ {0}) := by
    have hcont : ContinuousOn v_tr (ball 0 R \ {0}) :=
      (hu_cont.mono subset_closure).comp (continuous_id.add continuous_const).continuousOn hsub_tr
    exact hcont.upperSemicontinuousOn
  have hv_sub : Viscosity.IsSubsolutionOn (ball 0 R \ {0})
      (eigOp i p 0 (fun z ↦ fTilde ‖z‖ + μ)) v_tr := by
    have h1 := (isSubsolutionOn_eigOp_comp_add i p 0 hu_sub y).mono
      (isOpen_ball.sdiff isClosed_singleton) hsub_tr
    refine h1.mono_op fun z hz _ q X ↦ ?_
    simp only [eigOp_apply, zero_mul, add_zero]
    have hnz : ‖z‖ < R := mem_ball_zero_iff.mp hz.1
    have hzy_sph : z + y ∈ sphere y ‖z‖ := by simp
    have hbdd_sph : BddAbove (f '' sphere y ‖z‖) :=
      ((isCompact_sphere y ‖z‖).image_of_continuousOn
        (hf_cont.mono ((sphere_subset_closedBall.trans
          (closedBall_subset_closedBall hnz.le)).trans hclR))).bddAbove
    have hle : f (z + y) ≤ fTilde ‖z‖ := le_csSup hbdd_sph (mem_image_of_mem f hzy_sph)
    linarith
  have hnec := necessary_cond_radial_subsolution hN hi hp hR hfT_cont hv_usc hv_sub r ⟨hr, hrR⟩
  rw [radialGammaMin_def, neg_div] at hnec
  dsimp [fTilde] at hnec
  linarith

/-- **Remark 5.10**: when $B_r(y) \subseteq \Omega$ ($r > 0$) and $p \in (1, 2]$, the threshold
$\beta(\Omega, f)$ strictly improves the top-eigenvalue ball constant:
$\beta(\Omega, f) \le (p - 1)/(p r)^{p/(p-1)} + \sup_{B_r(y)} f < (I_p / r)^{p/(p-1)}
+ \sup_{B_r(y)} f$. -/
theorem agBeta_lt_ball_bound (hN : 0 < N) {p r : ℝ} (hp : p ∈ Set.Ioc 1 2) (hr : 0 < r)
    {y : EuclideanSpace ℝ (Fin N)} {Ω : Set (EuclideanSpace ℝ (Fin N))} (hball : ball y r ⊆ Ω)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf_lo : BddBelow (f '' Ω)) (hf_hi : BddAbove (f '' Ω)) :
    agBeta p Ω f ≤ (p - 1) / (p * r) ^ (p / (p - 1)) + sSup (f '' ball y r) ∧
      (p - 1) / (p * r) ^ (p / (p - 1)) + sSup (f '' ball y r) <
        topBallErgodicConst p r + sSup (f '' ball y r) := by
  have hp1 : 1 < p := hp.1
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp1' : 0 < p - 1 := sub_pos.mpr hp1
  constructor
  · have hbdd := agBeta_set_bddBelow hN hp1 hf_lo hf_hi
    have h_ev : ∀ᶠ t in 𝓝[<] r,
        agBeta p Ω f ≤ (p - 1) / (p * t) ^ (p / (p - 1)) + sSup (f '' ball y r) := by
      filter_upwards [Ioo_mem_nhdsLT hr] with t ht
      have hcl : closedBall y t ⊆ Ω := (closedBall_subset_ball ht.2).trans hball
      have hsph_sub : sphere y t ⊆ ball y r :=
        sphere_subset_closedBall.trans (closedBall_subset_ball ht.2)
      have hsSup_le : sSup (f '' sphere y t) ≤ sSup (f '' ball y r) :=
        csSup_le_csSup (hf_hi.mono (image_mono hball))
          ((sphere_nonempty_of_pos hN y ht.1).image f) (image_mono hsph_sub)
      have hmem : (p - 1) / (p * t) ^ (p / (p - 1)) + sSup (f '' sphere y t) ∈
          {v : ℝ | ∃ (z : Euc N) (s : ℝ), 0 < s ∧ closedBall z s ⊆ Ω ∧
            v = (p - 1) / (p * s) ^ (p / (p - 1)) + sSup (f '' sphere z s)} :=
        ⟨y, t, ht.1, hcl, rfl⟩
      rw [agBeta_def]
      exact (csInf_le hbdd hmem).trans (by linarith)
    have htend : Tendsto (fun t : ℝ ↦ (p - 1) / (p * t) ^ (p / (p - 1)) + sSup (f '' ball y r))
        (𝓝[<] r) (𝓝 ((p - 1) / (p * r) ^ (p / (p - 1)) + sSup (f '' ball y r))) := by
      have hc : ContinuousAt
          (fun t : ℝ ↦ (p - 1) / (p * t) ^ (p / (p - 1)) + sSup (f '' ball y r)) r :=
        (continuousAt_const.div
          ((continuousAt_const.mul continuousAt_id).rpow_const (Or.inl (mul_pos hp0 hr).ne'))
          (Real.rpow_pos_of_pos (mul_pos hp0 hr) _).ne').add continuousAt_const
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto htend h_ev
  · have hstrict : (p - 1) / (p * r) ^ (p / (p - 1)) < topBallErgodicConst p r := by
      rw [topBallErgodicConst_def, Real.div_rpow (integralConst_pos hp1).le hr.le,
        Real.mul_rpow hp0.le hr.le, ← div_div]
      exact div_lt_div_of_pos_right (quad_const_lt_integralConst_pow hp)
        (Real.rpow_pos_of_pos hr _)
    linarith

end Remark5_10

/-! ### Remark 5.11: One-Dimensional Strip Upper Bound for $\mu_N^*$ -/

section Remark5_11

variable {N : ℕ}

/-- An open strip of width $2R$ centered at $y$ with unit normal $e$:
$S = \{x \in \mathbb{R}^N : |\langle e, x - y \rangle| < R\}$. -/
def openStrip (y e : EuclideanSpace ℝ (Fin N)) (R : ℝ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {x | |⟪e, x - y⟫_ℝ| < R}

/-- Unfolding equality for `openStrip`. -/
theorem openStrip_def (y e : EuclideanSpace ℝ (Fin N)) (R : ℝ) :
    openStrip y e R = {x | |⟪e, x - y⟫_ℝ| < R} := by
  rw [openStrip]

/-- Membership characterization for `openStrip`. -/
@[simp, grind =]
theorem mem_openStrip_iff {y e x : EuclideanSpace ℝ (Fin N)} {R : ℝ} :
    x ∈ openStrip y e R ↔ |⟪e, x - y⟫_ℝ| < R := by
  rw [openStrip_def, mem_ofPred_eq]

private lemma hasDerivWithinAt_integral_Ico_strip {s : ℝ → ℝ} {R : ℝ}
    (hs : ContinuousOn s (Ico 0 R)) :
    ∀ r ∈ Ico 0 R, HasDerivWithinAt (fun x ↦ ∫ t in (0 : ℝ)..x, s t) (s r) (Ico 0 R) r := by
  intro r hr
  set ρ := (r + R) / 2
  have hrρ : r < ρ := by dsimp [ρ]; linarith [hr.2]
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith [hr.1, hr.2]
  have hsρ : ContinuousOn s (Icc 0 ρ) :=
    hs.mono (Icc_subset_Ico_right (by dsimp [ρ]; linarith [hr.2]))
  let sE : ℝ → ℝ := fun t ↦ s (max 0 (min ρ t))
  have hsE : Continuous sE := hsρ.comp_continuous
    (continuous_const.max (continuous_const.min continuous_id)) fun _ ↦
      ⟨le_max_left _ _, max_le hρ_pos.le (min_le_left _ _)⟩
  have heq : EqOn sE s (Icc 0 ρ) := fun _ ht ↦ by
    simp [sE, min_eq_right ht.2, max_eq_right ht.1]
  have hU : EqOn (fun x ↦ ∫ t in (0 : ℝ)..x, sE t) (fun x ↦ ∫ t in (0 : ℝ)..x, s t) (Icc 0 ρ) :=
    fun _ hx ↦ intervalIntegral.integral_congr fun _ ht ↦
      heq (uIcc_subset_Icc (left_mem_Icc.mpr hρ_pos.le) hx ht)
  have hd := intervalIntegral.integral_hasDerivAt_right (hsE.intervalIntegrable 0 r)
    (hsE.stronglyMeasurableAtFilter _ _) hsE.continuousAt
  rw [heq ⟨hr.1, hrρ.le⟩] at hd
  exact ((hd.hasDerivWithinAt.congr hU.symm (hU ⟨hr.1, hrρ.le⟩).symm).mono
    Ico_subset_Icc_self).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Iio ρ, isOpen_Iio, hrρ, fun _ h ↦ ⟨h.2.1, h.1⟩⟩)

private lemma exists_strip_profile {p : ℝ} (hp : 1 < p) :
    ∃ v : ℝ → ℝ,
      ContDiffOn ℝ 2 v (Ioo (-integralConst p) (integralConst p)) ∧
      ∀ t ∈ Ioo (-integralConst p) (integralConst p),
        deriv (deriv v) t = |deriv v t| ^ p + 1 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  set rp : ℝ := integralConst p
  have hrp : 0 < rp := integralConst_pos hp
  let g : ℝ → ℝ := invOneAddPowIntInv p
  have hg_cont : ContinuousOn g (Ico 0 rp) := continuousOn_invOneAddPowIntInv hp
  have hg_d : ∀ t ∈ Ico 0 rp, HasDerivWithinAt g (1 + g t ^ p) (Ico 0 rp) t :=
    fun t ht ↦ hasDerivWithinAt_invOneAddPowIntInv hp ht
  have hg0 : g 0 = 0 := invOneAddPowIntInv_zero hp
  have hg_cd1 : ContDiffOn ℝ 1 g (Ico 0 rp) :=
    (contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ico 0 rp)).mpr
      ⟨fun t ht ↦ (hg_d t ht).differentiableWithinAt, by simp,
        contDiffOn_zero.mpr ((continuousOn_const.add
          (hg_cont.rpow_const fun _ _ ↦ Or.inr hp0.le)).congr fun t ht ↦
            (hg_d t ht).derivWithin (uniqueDiffOn_Ico 0 rp t ht))⟩
  let U : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, g s
  have hU_d : ∀ t ∈ Ico 0 rp, HasDerivWithinAt U (g t) (Ico 0 rp) t :=
    hasDerivWithinAt_integral_Ico_strip hg_cont
  have hU_dIoo : ∀ t ∈ Ioo 0 rp, HasDerivAt U (g t) t := fun t ht ↦
    (hU_d t ⟨ht.1.le, ht.2⟩).hasDerivAt (Ico_mem_nhds ht.1 ht.2)
  have hU_cd2 : ContDiffOn ℝ 2 U (Ico 0 rp) :=
    (contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ico 0 rp)).mpr
      ⟨fun t ht ↦ (hU_d t ht).differentiableWithinAt, by simp,
        hg_cd1.congr fun t ht ↦ (hU_d t ht).derivWithin (uniqueDiffOn_Ico 0 rp t ht)⟩
  have hmem0 : Ico (0 : ℝ) rp ∈ 𝓝[Ici 0] 0 :=
    mem_nhdsWithin.mpr ⟨Iio rp, isOpen_Iio, hrp, fun _ ht ↦ ⟨ht.2, ht.1⟩⟩
  have hU0_Ici : derivWithin U (Ici 0) 0 = 0 := by
    have h1 := (hU_d 0 ⟨le_rfl, hrp⟩).mono_of_mem_nhdsWithin hmem0
    rw [hg0] at h1; exact h1.derivWithin (uniqueDiffWithinAt_Ici 0)
  have hU20 : derivWithin (derivWithin U (Ici 0)) (Ici 0) 0 = 1 := by
    have hev : derivWithin U (Ici 0) =ᶠ[𝓝[Ici 0] 0] g := by
      filter_upwards [hmem0] with t ht
      rcases eq_or_lt_of_le ht.1 with rfl | hpos
      · exact hU0_Ici.trans hg0.symm
      · exact (hU_dIoo t ⟨hpos, ht.2⟩).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht.1)
    rw [hev.derivWithin_eq (hU0_Ici.trans hg0.symm)]
    have hg_d0 : HasDerivWithinAt g 1 (Ici 0) 0 := by
      simpa [hg0, Real.zero_rpow hp0.ne'] using (hg_d 0 ⟨le_rfl, hrp⟩).mono_of_mem_nhdsWithin hmem0
    exact hg_d0.derivWithin (uniqueDiffWithinAt_Ici 0)
  obtain ⟨hv_cd2, hv0, hv20⟩ := Viscosity.contDiffOn_comp_abs_of_contDiffOn_Ico hrp hU_cd2 hU0_Ici
  refine ⟨fun t ↦ U |t|, hv_cd2, fun t ht ↦ ?_⟩
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · have hnt : -t ∈ Ioo 0 rp := ⟨neg_pos.mpr hneg, by linarith [ht.1]⟩
    have hgnn : 0 ≤ g (-t) := (invOneAddPowIntInv_spec hp hnt.1.le hnt.2).1
    have hd1 : ∀ s ∈ Ioo (-rp) 0, HasDerivAt (fun x ↦ U |x|) (-g (-s)) s := fun s hs ↦ by
      have hcomp := (hU_dIoo (-s) ⟨neg_pos.mpr hs.2, by linarith [hs.1]⟩).comp s (hasDerivAt_neg s)
      refine (hcomp.congr_of_eventuallyEq ?_).congr_deriv (by ring)
      filter_upwards [Iio_mem_nhds hs.2] with x hx
      simp [abs_of_neg hx]
    have hdv_t : deriv (fun x ↦ U |x|) t = -g (-t) := (hd1 t ⟨ht.1, hneg⟩).deriv
    have hdv_ev : deriv (fun x ↦ U |x|) =ᶠ[𝓝 t] fun s ↦ -g (-s) := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨ht.1, hneg⟩] with s hs
      exact (hd1 s hs).deriv
    have hgd : HasDerivAt g (1 + g (-t) ^ p) (-t) :=
      (hg_d (-t) ⟨hnt.1.le, hnt.2⟩).hasDerivAt (Ico_mem_nhds hnt.1 hnt.2)
    have hdd : HasDerivAt (fun s ↦ -g (-s)) (1 + g (-t) ^ p) t := by
      have h1 := (hgd.comp t (hasDerivAt_neg t)).neg
      exact h1.congr_deriv (by ring)
    rw [hdv_ev.deriv_eq, hdd.deriv, hdv_t, abs_neg, abs_of_nonneg hgnn]; ring
  · rw [hv20, hU20, hv0, abs_zero, Real.zero_rpow hp0.ne', zero_add]
  · have hpt : t ∈ Ioo 0 rp := ⟨hpos, ht.2⟩
    have hgnn : 0 ≤ g t := (invOneAddPowIntInv_spec hp hpos.le ht.2).1
    have hd1 : ∀ s ∈ Ioo 0 rp, HasDerivAt (fun x ↦ U |x|) (g s) s := fun s hs ↦ by
      refine (hU_dIoo s hs).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hs.1] with x hx
      simp [abs_of_pos hx]
    have hdv_t : deriv (fun x ↦ U |x|) t = g t := (hd1 t hpt).deriv
    have hdv_ev : deriv (fun x ↦ U |x|) =ᶠ[𝓝 t] g := by
      filter_upwards [isOpen_Ioo.mem_nhds hpt] with s hs
      exact (hd1 s hs).deriv
    have hgd : HasDerivAt g (1 + g t ^ p) t :=
      (hg_d t ⟨hpos.le, ht.2⟩).hasDerivAt (Ico_mem_nhds hpos ht.2)
    rw [hdv_ev.deriv_eq, hgd.deriv, hdv_t, abs_of_nonneg hgnn]; ring

/-- **Remark 5.11**: if $\Omega$ is a nonempty open subset of an open strip
$S = \{x : |\langle e, x - y \rangle| < R\}$ of width $2R$ ($R > 0$, $\|e\| = 1$), $p \in (1, 2]$,
and $f \in C(\Omega)$ is bounded below on $\Omega$, then
$\mu_N^*(\Omega, f) \le -\inf_\Omega f - (I_p / R)^{p/(p-1)}$. -/
theorem ergodicThreshold_le_strip (hN : 0 < N) {p R : ℝ} (hp : p ∈ Set.Ioc 1 2) (hR : 0 < R)
    {y e : EuclideanSpace ℝ (Fin N)} (he : ‖e‖ = 1)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    (hstrip : Ω ⊆ openStrip y e R) {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_cont : ContinuousOn f Ω) (hf_lo : BddBelow (f '' Ω)) :
    ergodicThreshold ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p Ω f ≤
      -sInf (f '' Ω) - topBallErgodicConst p R := by
  have hp1 : 1 < p := hp.1
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp1' : 0 < p - 1 := sub_pos.mpr hp1
  set iN : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  set rp : ℝ := integralConst p
  have hrp : 0 < rp := integralConst_pos hp1
  obtain ⟨v, hv_cd2, hv_ode⟩ := exists_strip_profile hp1
  have hcl_strip : ∀ x ∈ closure Ω, |⟪e, x - y⟫_ℝ| ≤ R := by
    have hclosed : IsClosed {x : Euc N | |⟪e, x - y⟫_ℝ| ≤ R} :=
      isClosed_le (continuous_const.inner (continuous_id.sub continuous_const)).abs continuous_const
    exact closure_minimal (fun x hx ↦ (mem_openStrip_iff.mp (hstrip hx)).le) hclosed
  have hstep : ∀ r ∈ Ioo 0 rp,
      ergodicThreshold iN p Ω f ≤ -sInf (f '' Ω) - (r / R) ^ (p / (p - 1)) := fun r hr ↦ by
    set C : ℝ := (r / R) ^ (p / (p - 1))
    have hC_pos : 0 < C := Real.rpow_pos_of_pos (div_pos hr.1 hR) _
    set a : ℝ := C ^ ((2 - p) / p)
    have ha_pos : 0 < a := Real.rpow_pos_of_pos hC_pos _
    set b : ℝ := r / R
    have hb_pos : 0 < b := div_pos hr.1 hR
    have hb_eq : b = C ^ ((p - 1) / p) := by
      dsimp [C, b]
      rw [← Real.rpow_mul hb_pos.le,
        show p / (p - 1) * ((p - 1) / p) = 1 by field_simp [hp0.ne', hp1'.ne'], Real.rpow_one]
    have hab : a * b = C ^ (1 / p) := by
      rw [hb_eq]; dsimp [a]
      rw [← Real.rpow_add hC_pos]; congr 1; field_simp [hp0.ne']; ring
    have hab_pow : (a * b) ^ p = C := by
      rw [hab, ← Real.rpow_mul hC_pos.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
    have hab2 : a * b ^ 2 = C := by
      rw [sq, ← mul_assoc, hab, hb_eq, ← Real.rpow_add hC_pos,
        show 1 / p + (p - 1) / p = 1 by field_simp [hp0.ne']; ring, Real.rpow_one]
    let L : Euc N → ℝ := fun x ↦ b * ⟪e, x - y⟫_ℝ
    let φ : Euc N → ℝ := fun x ↦ a * v (L x)
    have hL_cd : ContDiff ℝ 2 L :=
      contDiff_const.mul (contDiff_const.inner ℝ (contDiff_id.sub contDiff_const))
    have hL_fderiv : ∀ x : Euc N, HasFDerivAt L (b • innerSL ℝ e) x := fun x ↦ by
      have h1 : HasFDerivAt (fun z : Euc N ↦ ⟪e, z - y⟫_ℝ) (innerSL ℝ e) x := by
        have hsub := ((innerSL ℝ e).hasFDerivAt (x := x)).sub_const ⟪e, y⟫_ℝ
        refine hsub.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
        simp [inner_sub_right]
      exact h1.const_mul b
    have hL_maps : ∀ x ∈ closure Ω, L x ∈ Ioo (-rp) rp := fun x hx ↦ by
      have hle : |L x| ≤ r := by
        dsimp [L]
        rw [abs_mul, abs_of_pos hb_pos]
        calc b * |⟪e, x - y⟫_ℝ| ≤ b * R := mul_le_mul_of_nonneg_left (hcl_strip x hx) hb_pos.le
          _ = r := div_mul_cancel₀ _ hR.ne'
      exact abs_lt.mp (hle.trans_lt hr.2)
    have hφ_cd2_at : ∀ x ∈ closure Ω, ContDiffAt ℝ 2 φ x := fun x hx ↦
      contDiffAt_const.mul ((hv_cd2.contDiffAt (isOpen_Ioo.mem_nhds (hL_maps x hx))).comp x
        hL_cd.contDiffAt)
    have hφ_cd2 : ContDiffOn ℝ 2 φ Ω := fun x hx ↦
      (hφ_cd2_at x (subset_closure hx)).contDiffWithinAt
    have hφ_cont : ContinuousOn φ (closure Ω) := fun x hx ↦
      (hφ_cd2_at x hx).continuousAt.continuousWithinAt
    have hgrad_at : ∀ z : Euc N, L z ∈ Ioo (-rp) rp →
        ∇ φ z = (a * b * deriv v (L z)) • e := fun z hz ↦ by
      have hv_d : HasDerivAt v (deriv v (L z)) (L z) :=
        ((hv_cd2.contDiffAt (isOpen_Ioo.mem_nhds hz)).differentiableAt (by norm_num)).hasDerivAt
      have hfd : HasFDerivAt φ ((a * b * deriv v (L z)) • innerSL ℝ e) z := by
        have h1 := (hv_d.comp_hasFDerivAt z (hL_fderiv z)).const_mul a
        refine h1.congr_fderiv ?_
        ext w
        simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
        ring
      rw [gradient, hfd.fderiv, map_smul, toDual_symm_innerSL]
    have hhess_at : ∀ x ∈ Ω,
        TauCeti.hessianOperator φ x = (C * deriv (deriv v) (L x)) • TauCeti.PDE.symmRankOne e :=
      fun x hx ↦ by
        have hLx : L x ∈ Ioo (-rp) rp := hL_maps x (subset_closure hx)
        have hopen_U : IsOpen (L ⁻¹' Ioo (-rp) rp) := isOpen_Ioo.preimage hL_cd.continuous
        have hev : ∇ φ =ᶠ[𝓝 x] fun z ↦ (a * b * deriv v (L z)) • e := by
          filter_upwards [hopen_U.mem_nhds hLx] with z hz
          exact hgrad_at z hz
        rw [← TauCeti.fderiv_gradient, hev.fderiv_eq]
        have hv'_cd1 : ContDiffAt ℝ 1 (deriv v) (L x) :=
          (hv_cd2.deriv_of_isOpen isOpen_Ioo (by norm_num)).contDiffAt (isOpen_Ioo.mem_nhds hLx)
        have hv'_d : HasDerivAt (deriv v) (deriv (deriv v) (L x)) (L x) :=
          (hv'_cd1.differentiableAt (by norm_num)).hasDerivAt
        have hsc : HasFDerivAt (fun z ↦ a * b * deriv v (L z))
            ((C * deriv (deriv v) (L x)) • innerSL ℝ e) x := by
          have h1 := (hv'_d.comp_hasFDerivAt x (hL_fderiv x)).const_mul (a * b)
          refine h1.congr_fderiv ?_
          ext w
          simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
          rw [← hab2]; ring
        have hsm := hsc.smul_const e
        rw [hsm.fderiv]
        ext w
        simp [TauCeti.PDE.symmRankOne_apply, innerSL_apply_apply, mul_smul]
    refine ergodicThreshold_le_of_classical_subsolution hΩ hΩ_ne iN hp hf_cont hφ_cd2 hφ_cont
      fun x hx ↦ ?_
    have hLx : L x ∈ Ioo (-rp) rp := hL_maps x (subset_closure hx)
    have hode : deriv (deriv v) (L x) = |deriv v (L x)| ^ p + 1 := hv_ode (L x) hLx
    have hv''_pos : 0 < deriv (deriv v) (L x) := by
      rw [hode]; linarith [Real.rpow_nonneg (abs_nonneg (deriv v (L x))) p]
    have heig : eigVal iN (TauCeti.hessianOperator φ x) = C * deriv (deriv v) (L x) := by
      rw [hhess_at x hx, eigVal_def]
      have hdecomp : (C * deriv (deriv v) (L x)) • TauCeti.PDE.symmRankOne e =
          (0 : ℝ) • ContinuousLinearMap.id ℝ (Euc N) +
            (C * deriv (deriv v) (L x) - 0) • TauCeti.PDE.symmRankOne e := by simp
      rw [hdecomp, Viscosity.orderedEig_rankOne _ he 0 (C * deriv (deriv v) (L x)) iN]
      have hnotle : ¬ C * deriv (deriv v) (L x) ≤ 0 := not_le.mpr (mul_pos hC_pos hv''_pos)
      have hiN : iN.1 + 1 = N := by dsimp [iN]; omega
      simp [hnotle, hiN]
    have hgrad_p : ‖∇ φ x‖ ^ p = C * |deriv v (L x)| ^ p := by
      rw [hgrad_at x hLx, norm_smul, he, mul_one, Real.norm_eq_abs, abs_mul,
        abs_of_pos (mul_pos ha_pos hb_pos),
        Real.mul_rpow (mul_pos ha_pos hb_pos).le (abs_nonneg _), hab_pow]
    have hfx : sInf (f '' Ω) ≤ f x := csInf_le hf_lo (mem_image_of_mem f hx)
    rw [heig, hgrad_p, hode]
    linarith
  have htend : Tendsto (fun r : ℝ ↦ -sInf (f '' Ω) - (r / R) ^ (p / (p - 1)))
      (𝓝[<] rp) (𝓝 (-sInf (f '' Ω) - topBallErgodicConst p R)) := by
    rw [topBallErgodicConst_def]
    have hc : ContinuousAt (fun r : ℝ ↦ -sInf (f '' Ω) - (r / R) ^ (p / (p - 1))) rp :=
      continuousAt_const.sub ((continuousAt_id.div_const R).rpow_const
        (Or.inl (div_pos hrp hR).ne'))
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto htend (by
    filter_upwards [Ioo_mem_nhdsLT hrp] with r hr
    exact hstep r hr)

end Remark5_11

end Papers.arxiv_2608_02198
