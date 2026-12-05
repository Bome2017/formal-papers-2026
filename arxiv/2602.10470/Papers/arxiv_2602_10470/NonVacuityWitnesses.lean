module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ching-pei Lee, Stephen J. Wright,
   "Revisiting Superlinear Convergence of Proximal Newton-Like Methods to Degenerate Solutions",
   arXiv:2602.10470, https://arxiv.org/abs/2602.10470v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_10470.GlobalUnitStep
public import Papers.arxiv_2602_10470.UniformContinuity
public import Papers.arxiv_2602_10470.SmoothCase
public import Papers.arxiv_2602_10470.VariationalTools

import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Convex.Differentiability

/-!
# Unconditional Non-Vacuity Witnesses on `H = ℝ`

Constructs concrete, non-degenerate joint-hypothesis witnesses on `H = ℝ` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) for all main theorems of `arXiv:2602.10470`:

1. `nonvacuity_composite_l1_witness`: a nonsmooth `ℓ₁`-regularized quadratic model
   `f(z) = (z - 2)^2 / 2`, `g(z) = z - 2`, `H2(z) = id`, `ψ(z) = (‖z‖ : EReal)` with non-zero
   solution set `solSet g (∂ψ) = {1}`, strictly positive residuals
   `∀ t, 0 < fbResNorm g (∂ψ) (x t)`, and non-trivial initial point `x 0 ≠ 1`, simultaneously
   witnessing all hypotheses of `thm_supermono`, `thm_supermono2`, `thm_iterate`, `lemma_ls`,
   `lemma_global`, `lemma_unit2`, `lemma_unit2_of_eq_delta`, `cor_unit3`, and `cor_cont`.
2. `nonvacuity_smooth_witness`: a smooth unconstrained quadratic model `f(z) = (z - 1)^2 / 2`,
   `g(z) = z - 1`, `H2(z) = id`, `ψ = 0` with non-zero solution set `solSet g (∂0) = {1}`,
   strictly positive gradient norms `∀ t, 0 < ‖g (x t)‖`, and `x 0 ≠ 1`, simultaneously witnessing
   all hypotheses of `alg3_backtrack_terminates`, `alg3_lsbound`, `alg3_globalconv`, `cor_smooth`,
   and `cor_smooth_delta_two`.
3. `nonvacuity_alg1_witness`: a smooth unconstrained quadratic model `f(z) = (z - 1)^2 / 2`,
   `g(z) = z - 1`, `H2(z) = id`, `ψ = 0` with `solSet g (∂0) = {1}`, `x 0 ≠ 1`, and
   `∀ t, 0 < fbResNorm g (∂0) (x t)`, witnessing `IsAlg1Trace` and all hypotheses of
   `alg1_local_unit_step`, `alg1_eventually_unit_step_of_tendsto`,
   `alg1_local_unit_step_of_ineqmono2`, and `alg1_eventually_unit_step_of_tendsto_of_ineqmono2`.
-/

public section

namespace Papers.arxiv_2602_10470

open Filter Metric Set Topology
open scoped InnerProductSpace NNReal Asymptotics

section CompositeL1Witness

private noncomputable abbrev l1f : ℝ → ℝ := fun w ↦ (w - 2) ^ 2 / 2
private abbrev l1g : ℝ → ℝ := fun w ↦ w - 2
private abbrev l1H2 : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
private abbrev l1psi : ℝ → EReal := fun w ↦ (‖w‖ : EReal)
private noncomputable abbrev l1B : ℝ → Set ℝ := TauCeti.subdifferential (innerₗ ℝ) l1psi

private lemma hasFDerivAt_sub_const_id (c z : ℝ) :
    HasFDerivAt (fun w : ℝ ↦ w - c) (ContinuousLinearMap.id ℝ ℝ) z :=
  ((hasDerivAt_id z).sub_const c).hasFDerivAt.congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by simp)

private lemma shifted_half_sq_hasLipschitzGrad (c : ℝ) :
    TauCeti.HasLipschitzGrad 1 (fun z : ℝ ↦ (z - c) ^ 2 / 2) (fun z : ℝ ↦ z - c) := by
  refine ⟨zero_le_one, fun z ↦ ?_, fun x y ↦ ?_⟩
  · have hd : HasDerivAt (fun w : ℝ ↦ (w - c) ^ 2 / 2) (z - c) z := by
      have hmul := (((hasDerivAt_id z).sub_const c).mul ((hasDerivAt_id z).sub_const c)).div_const 2
      have hfn : (fun w : ℝ ↦ (w - c) ^ 2 / 2) = fun w ↦ (id w - c) * (id w - c) / 2 := by
        funext w; simp [sq]
      rw [hfn]
      convert hmul using 1; simp only [id_eq]; ring
    exact hd.hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [RCLike.inner_apply]; ring)
  · rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hsub : (x - c) - (y - c) = x - y := by ring
    rw [hsub]

private lemma shifted_half_sq_convexOn (c : ℝ) :
    ConvexOn ℝ Set.univ (fun z : ℝ ↦ (z - c) ^ 2 / 2) :=
  ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    have h1 : (a + b) * (a * (x - c) ^ 2 + b * (y - c) ^ 2) -
        (a * (x - c) + b * (y - c)) ^ 2 = a * b * (x - y) ^ 2 := by ring
    have h2 : a * x + b * y - c = a * (x - c) + b * (y - c) := by
      calc a * x + b * y - c = a * x + b * y - (a + b) * c := by rw [hab, one_mul]
        _ = a * (x - c) + b * (y - c) := by ring
    rw [hab, one_mul] at h1
    simp only [smul_eq_mul, h2]
    nlinarith only [sq_nonneg (x - y), mul_nonneg ha hb, h1]⟩

private lemma abs_ereal_potential_props :
    let ψ : ℝ → EReal := fun z ↦ (‖z‖ : EReal)
    VariationalAnalysis.IsProperPotential ψ ∧
    Convex ℝ {p : ℝ × ℝ | ψ p.1 ≤ p.2} ∧
    LowerSemicontinuous ψ := by
  refine ⟨VariationalAnalysis.isProperPotential_iff.mpr
      ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩, ?_,
    (EReal.continuous_coe_iff.2 continuous_norm).lowerSemicontinuous⟩
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] at hp hq ⊢
  rw [EReal.coe_le_coe_iff] at hp hq ⊢
  calc ‖a * p.1 + b * q.1‖ ≤ ‖a * p.1‖ + ‖b * q.1‖ := norm_add_le _ _
    _ = a * ‖p.1‖ + b * ‖q.1‖ := by
        rw [norm_mul, norm_mul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * p.2 + b * q.2 :=
        add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb)

private lemma l1_shifted_fbStep_eq (z : ℝ) :
    let g : ℝ → ℝ := fun w ↦ w - 2
    let ψ : ℝ → EReal := fun w ↦ (‖w‖ : EReal)
    let B := TauCeti.subdifferential (innerₗ ℝ) ψ
    fbStep g B z = z - 1 ∧ fbResNorm g B z = |z - 1| := by
  intro g ψ B
  obtain ⟨hψ, hconv, hlsc⟩ := abs_ereal_potential_props
  have hfb : fbStep g B z = z - 1 := by
    rw [fbStep_subdifferential_eq_proximalOp hψ hconv hlsc]
    have hsub : z - g z = 2 := by dsimp [g]; ring
    rw [hsub, VariationalAnalysis.proximalOp_norm_of_lt_norm zero_lt_one (by norm_num)]
    norm_num
  exact ⟨hfb, by rw [fbResNorm_def, hfb, Real.norm_eq_abs]⟩

private lemma l1_shifted_holder_setup :
    let g : ℝ → ℝ := fun w ↦ w - 2
    let H2 : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    let ψ : ℝ → EReal := fun w ↦ (‖w‖ : EReal)
    let B := TauCeti.subdifferential (innerₗ ℝ) ψ
    solSet g B = {1} ∧ (1 : ℝ) ∈ solSet g B ∧
    HasHolderDerivOn 1 0 g H2 {z : ℝ | fbResNorm g B z ≤ 1} ∧
    HasHolderErrorBound g B 1 1 1 := by
  intro g H2 ψ B
  have hsol : solSet g B = {1} := by
    ext z
    rw [mem_solSet_iff, (l1_shifted_fbStep_eq z).1, Set.mem_singleton_iff, sub_eq_zero]
  refine ⟨hsol, hsol ▸ rfl, ?_, ?_⟩
  · exact hasHolderDerivOn_iff.mpr ⟨zero_lt_one, le_rfl, le_rfl,
      fun z _ ↦ hasFDerivAt_sub_const_id 2 z, by simp [H2]⟩
  · refine hasHolderErrorBound_iff.mpr ⟨zero_lt_one, zero_lt_one, zero_lt_one, fun z _ ↦ ?_⟩
    rw [hsol, Metric.infDist_singleton, Real.dist_eq, Real.rpow_one, one_mul,
      (l1_shifted_fbStep_eq z).2]

private lemma l1_seq_props {a₀ : ℝ} (ha₀_pos : 0 < a₀) (ha₀_le : a₀ ≤ 1 / 4) :
    let g : ℝ → ℝ := fun w ↦ w - 2
    let ψ : ℝ → EReal := fun w ↦ (‖w‖ : EReal)
    let B := TauCeti.subdifferential (innerₗ ℝ) ψ
    let x : ℕ → ℝ := Nat.rec (1 + a₀) fun _ prev ↦ 1 + (prev - 1) ^ 2 / (2 * prev)
    (∀ t : ℕ, 0 < x t - 1 ∧ x t - 1 ≤ a₀) ∧
    (∀ t : ℕ, fbResNorm g B (x t) = x t - 1 ∧ 0 < fbResNorm g B (x t)) ∧
    Tendsto (fun t ↦ x t - 1) atTop (𝓝 0) := by
  intro g ψ B x
  have hx_bd : ∀ t : ℕ, 0 < x t - 1 ∧ x t - 1 ≤ a₀ := by
    refine Nat.rec ⟨by linarith, by linarith⟩ fun t ⟨hp, hl⟩ ↦ ?_
    have hxt_pos : 0 < x t := by linarith
    have hstep : x (t + 1) - 1 = (x t - 1) ^ 2 / (2 * x t) := by dsimp [x]; ring
    rw [hstep]
    refine ⟨div_pos (sq_pos_of_pos hp) (by positivity), ?_⟩
    have hden : (1 : ℝ) ≤ 2 * x t := by linarith
    have hsq : (x t - 1) ^ 2 ≤ a₀ := by nlinarith
    exact (div_le_self (sq_nonneg _) hden).trans hsq
  have hfb : ∀ t : ℕ, fbResNorm g B (x t) = x t - 1 ∧ 0 < fbResNorm g B (x t) := fun t ↦ by
    have heq : fbResNorm g B (x t) = x t - 1 := by
      rw [(l1_shifted_fbStep_eq (x t)).2, abs_of_pos (hx_bd t).1]
    exact ⟨heq, heq ▸ (hx_bd t).1⟩
  have hgeom : ∀ t : ℕ, x t - 1 ≤ (1 / 2 : ℝ) ^ t * a₀ := by
    refine Nat.rec (by dsimp [x]; linarith) fun t ih ↦ ?_
    have hstep : x (t + 1) - 1 = (x t - 1) ^ 2 / (2 * x t) := by dsimp [x]; ring
    have hden : (1 : ℝ) ≤ 2 * x t := by linarith [(hx_bd t).1]
    have h1 : (x t - 1) ^ 2 / (2 * x t) ≤ (x t - 1) ^ 2 := div_le_self (sq_nonneg _) hden
    have h2 : (x t - 1) ^ 2 ≤ (1 / 2 : ℝ) * (x t - 1) := by
      nlinarith [(hx_bd t).1, (hx_bd t).2]
    calc x (t + 1) - 1 = (x t - 1) ^ 2 / (2 * x t) := hstep
      _ ≤ (x t - 1) ^ 2 := h1
      _ ≤ (1 / 2 : ℝ) * (x t - 1) := h2
      _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ t * a₀) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (1 / 2 : ℝ) ^ (t + 1) * a₀ := by rw [pow_succ']; ring
  have hlim : Tendsto (fun t ↦ x t - 1) atTop (𝓝 0) :=
    squeeze_zero (fun t ↦ (hx_bd t).1.le) hgeom <| by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_const a₀
  exact ⟨hx_bd, hfb, hlim⟩

private lemma l1_cand_and_inexact_step {xt : ℝ} (hu_pos : 0 < xt - 1) (hu_le : xt - 1 ≤ 1 / 4) :
    let xtilde : ℝ := 1 + (xt - 1) ^ 2 / xt
    let xnext : ℝ := 1 + (xt - 1) ^ 2 / (2 * xt)
    let Ht : ℝ →L[ℝ] ℝ := (1 * fbResNorm l1g l1B xt ^ (1 : ℝ)) •
      ContinuousLinearMap.id ℝ ℝ + ContinuousLinearMap.id ℝ ℝ
    IsSubprobCandidate l1g l1psi l1H2 1 1 1 0 (1 / 2) xt xtilde (ContinuousLinearMap.id ℝ ℝ) ∧
    inexactResNorm l1B Ht l1g xt xnext ≤ (1 / 2 : ℝ) * fbResNorm l1g l1B xt ^ (1 + (1 : ℝ)) ∧
    xtilde - xt ≠ 0 ∧
    alg2BacktrackExp l1f l1g l1psi 2 (1 / 2) (1 / 4) 2 xt (xtilde - xt) = 0 ∧
    TauCeti.proxGradStep l1g l1psi (Real.toNNReal (2 : ℝ)⁻¹)
      (xt + (1 : ℝ) • (xtilde - xt)) = xnext := by
  intro xtilde xnext Ht
  obtain ⟨hψ, hconv, hlsc⟩ := abs_ereal_potential_props
  have hxt_pos : 0 < xt := by linarith
  have hfb : fbResNorm l1g l1B xt = xt - 1 := by
    rw [(l1_shifted_fbStep_eq xt).2, abs_of_pos hu_pos]
  have hp_eq : xtilde - xt = -((xt - 1) / xt) := by
    dsimp [xtilde]; field_simp [hxt_pos.ne']; ring
  have hp_ne : xtilde - xt ≠ 0 := by
    rw [hp_eq]; exact neg_ne_zero.mpr (div_pos hu_pos hxt_pos).ne'
  have hHt_apply (v : ℝ) : Ht v = xt * v := by
    change (1 * fbResNorm l1g l1B xt ^ (1 : ℝ)) • v + v = xt * v
    rw [hfb, Real.rpow_one, one_mul, smul_eq_mul]; ring
  have hHt_p : Ht (xtilde - xt) = -(xt - 1) := by
    rw [hHt_apply, hp_eq]; field_simp [hxt_pos.ne']
  have hcand : IsSubprobCandidate l1g l1psi l1H2 1 1 1 0 (1 / 2) xt xtilde
      (ContinuousLinearMap.id ℝ ℝ) := by
    rw [isSubprobCandidate_def]
    refine ⟨fun _ _ ↦ by simp, fun _ ↦ real_inner_self_nonneg, by simp [l1H2], ?_, ?_⟩
    · rw [erealSubprobQuad_le_self_iff (ψ := l1psi) (EReal.coe_ne_bot _) (EReal.coe_ne_bot _)
        (EReal.coe_ne_top _), subprobQuad_def, subprobQuad_self]
      refine ⟨EReal.coe_ne_top _, ?_⟩
      have hxtilde_pos : 0 < xtilde := by dsimp [xtilde]; positivity
      simp only [l1psi, EReal.toReal_coe, Real.norm_eq_abs, abs_of_pos hxt_pos,
        abs_of_pos hxtilde_pos, RCLike.inner_apply, conj_trivial]
      change (xtilde - xt) * l1g xt +
        (1 / 2 : ℝ) * ((xtilde - xt) * Ht (xtilde - xt)) + xtilde ≤ xt
      rw [hHt_p, hp_eq]
      dsimp [l1g, xtilde]
      field_simp [hxt_pos.ne']
      nlinarith [sq_nonneg (xt - 1)]
    · rw [inexactResNorm_def, inexactStep_subdifferential_eq_proximalOp hψ hconv hlsc]
      have harg : xtilde - l1g xt - Ht (xtilde - xt) = 1 + xtilde := by
        rw [hHt_p]; dsimp [l1g, xtilde]; ring
      rw [harg]
      have hxtilde_pos : 0 < xtilde := by dsimp [xtilde]; positivity
      have hnorm : ‖1 + xtilde‖ = 1 + xtilde := Real.norm_of_nonneg (by linarith)
      have hlt : ((1 : ℝ≥0) : ℝ) < ‖1 + xtilde‖ := by
        rw [hnorm, NNReal.coe_one]; linarith
      rw [VariationalAnalysis.proximalOp_norm_of_lt_norm zero_lt_one hlt,
        hnorm, NNReal.coe_one, smul_eq_mul]
      have hsub0 : xtilde - (1 - 1 / (1 + xtilde)) * (1 + xtilde) = 0 := by
        field_simp [show 1 + xtilde ≠ 0 by linarith]; ring
      rw [hsub0, norm_zero]
      positivity [fbResNorm_nonneg l1g l1B xt]
  have hinexact_next : inexactResNorm l1B Ht l1g xt xnext ≤
      (1 / 2 : ℝ) * fbResNorm l1g l1B xt ^ (1 + (1 : ℝ)) := by
    rw [inexactResNorm_def, inexactStep_subdifferential_eq_proximalOp hψ hconv hlsc]
    have hHt_next : Ht (xnext - xt) = -(xt - 1) - (xt - 1) ^ 2 / 2 := by
      rw [hHt_apply]
      dsimp [xnext]
      field_simp [hxt_pos.ne']
      ring
    have harg : xnext - l1g xt - Ht (xnext - xt) = 1 + xnext + (xt - 1) ^ 2 / 2 := by
      rw [hHt_next]; dsimp [l1g]; ring
    rw [harg]
    have hxnext_pos : 0 < xnext := by dsimp [xnext]; positivity
    have hnorm : ‖1 + xnext + (xt - 1) ^ 2 / 2‖ = 1 + xnext + (xt - 1) ^ 2 / 2 :=
      Real.norm_of_nonneg (by positivity)
    have hlt : ((1 : ℝ≥0) : ℝ) < ‖1 + xnext + (xt - 1) ^ 2 / 2‖ := by
      rw [hnorm, NNReal.coe_one]; linarith [sq_nonneg (xt - 1)]
    rw [VariationalAnalysis.proximalOp_norm_of_lt_norm zero_lt_one hlt,
      hnorm, NNReal.coe_one, smul_eq_mul]
    have hsub : xnext - (1 - 1 / (1 + xnext + (xt - 1) ^ 2 / 2)) *
        (1 + xnext + (xt - 1) ^ 2 / 2) = -((xt - 1) ^ 2 / 2) := by
      field_simp [show 1 + xnext + (xt - 1) ^ 2 / 2 ≠ 0 by positivity]; ring
    rw [hsub, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity), hfb,
      show (1 + (1 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    linarith
  have hcoe : ((Real.toNNReal (2 : ℝ)⁻¹ : ℝ≥0) : ℝ) = 1 / 2 := by
    rw [Real.coe_toNNReal _ (by norm_num)]; norm_num
  have hτ_pos : (0 : ℝ≥0) < Real.toNNReal (2 : ℝ)⁻¹ := by
    change (0 : ℝ) < (Real.toNNReal (2 : ℝ)⁻¹ : ℝ); rw [hcoe]; norm_num
  have hprox_step : TauCeti.proxGradStep l1g l1psi (Real.toNNReal (2 : ℝ)⁻¹)
      (xt + (1 : ℝ) • (xtilde - xt)) = xnext := by
    rw [one_smul, add_sub_cancel, TauCeti.proxGradStep_def,
      ← proximalOp_eq_proximalMap hψ hconv hlsc hτ_pos]
    have harg : xtilde - ((Real.toNNReal (2 : ℝ)⁻¹ : ℝ≥0) : ℝ) • l1g xtilde = 1 / 2 + xnext := by
      rw [hcoe, smul_eq_mul]; dsimp [l1g, xtilde, xnext]; field_simp [hxt_pos.ne']; ring
    rw [harg]
    have hxnext_pos : 0 < xnext := by dsimp [xnext]; positivity
    have hnorm : ‖1 / 2 + xnext‖ = 1 / 2 + xnext := Real.norm_of_nonneg (by linarith)
    have hlt : ((Real.toNNReal (2 : ℝ)⁻¹ : ℝ≥0) : ℝ) < ‖1 / 2 + xnext‖ := by
      rw [hcoe, hnorm]; linarith
    rw [VariationalAnalysis.proximalOp_norm_of_lt_norm hτ_pos hlt,
      hnorm, hcoe, smul_eq_mul]
    field_simp [show 1 / 2 + xnext ≠ 0 by linarith]; ring
  have hstep0 : TauCeti.compositeObj l1f l1psi (TauCeti.proxGradStep l1g l1psi
      (Real.toNNReal (2 : ℝ)⁻¹) (xt + (1 / 2 : ℝ) ^ 0 • (xtilde - xt))) ≤
      TauCeti.compositeObj l1f l1psi xt -
        (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ 0) ^ 2 * ‖xtilde - xt‖ ^ (2 + (2 : ℝ)) := by
    rw [pow_zero, hprox_step, TauCeti.compositeObj_def, TauCeti.compositeObj_def]
    have hxnext_pos : 0 < xnext := by dsimp [xnext]; positivity
    have hp_norm : ‖xtilde - xt‖ = (xt - 1) / xt := by
      rw [hp_eq, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos hu_pos hxt_pos)]
    rw [hp_norm]
    simp only [l1psi, EReal.toReal_coe, Real.norm_eq_abs, abs_of_pos hxt_pos,
      abs_of_pos hxnext_pos, one_pow, mul_one,
      show (2 + (2 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    dsimp [l1f, xnext]
    have hobj_xt : (xt - 2) ^ 2 / 2 + xt = (xt - 1) ^ 2 / 2 + 3 / 2 := by ring
    have hobj_next : (1 + (xt - 1) ^ 2 / (2 * xt) - 2) ^ 2 / 2 +
        (1 + (xt - 1) ^ 2 / (2 * xt)) = ((xt - 1) ^ 2 / (2 * xt)) ^ 2 / 2 + 3 / 2 := by ring
    rw [hobj_xt, hobj_next]
    have hxt1 : (1 : ℝ) ≤ xt := by linarith
    have hm1 : ((xt - 1) ^ 2 / (2 * xt)) ^ 2 / 2 ≤ (1 / 8 : ℝ) * (xt - 1) ^ 4 := by
      have hd : ((xt - 1) ^ 2 / (2 * xt)) ^ 2 ≤ ((xt - 1) ^ 2 / 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_left (sq_nonneg _) zero_lt_two (by linarith)) 2
      linarith [show ((xt - 1) ^ 2 / 2) ^ 2 / 2 = (1 / 8 : ℝ) * (xt - 1) ^ 4 by ring]
    have hm2 : (1 / 4 : ℝ) * ((xt - 1) / xt) ^ 4 ≤ (1 / 4 : ℝ) * (xt - 1) ^ 4 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (div_le_self hu_pos.le hxt1) 4) (by norm_num)
    have hu4 : (xt - 1) ^ 4 ≤ (1 / 16 : ℝ) * (xt - 1) ^ 2 := by
      have hu2 : (xt - 1) ^ 2 ≤ 1 / 16 := by nlinarith
      nlinarith [sq_nonneg (xt - 1)]
    nlinarith [sq_nonneg (xt - 1)]
  have hm0 : alg2BacktrackExp l1f l1g l1psi 2 (1 / 2) (1 / 4) 2 xt (xtilde - xt) = 0 := by
    classical
    rw [alg2BacktrackExp_def]; split_ifs
    exacts [Nat.eq_zero_of_le_zero (Nat.find_le hstep0), rfl]
  exact ⟨hcand, hinexact_next, hp_ne, hm0, hprox_step⟩

private lemma l1_trace_for_init {a₀ : ℝ} (ha₀_pos : 0 < a₀) (ha₀_le : a₀ ≤ 1 / 4) :
    let x : ℕ → ℝ := Nat.rec (1 + a₀) fun _ prev ↦ 1 + (prev - 1) ^ 2 / (2 * prev)
    let xtilde : ℕ → ℝ := fun t ↦ 1 + (x t - 1) ^ 2 / x t
    let J : ℕ → ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    let α : ℕ → ℝ := fun _ ↦ 1
    x 0 ≠ 1 ∧ fbResNorm l1g l1B (x 0) = a₀ ∧
    (∀ t : ℕ, 0 < fbResNorm l1g l1B (x t)) ∧
    IsAlg2Trace l1f l1g l1H2 l1psi 2 (1 / 2) (1 / 4) (1 / 2) 1 1 1 0 2 x xtilde J α ∧
    IsInexactFBSeq l1g l1H2 l1B 1 1 1 0 (1 / 2) x J ∧
    (∀ t : ℕ, (∀ v : ℝ, 0 ≤ ⟪v, J t v⟫_ℝ) ∧
      ‖J t - l1H2 (x t)‖ ≤ 0 * id (fbResNorm l1g l1B (x t)) ∧
      inexactResNorm l1B
        ((1 * id (fbResNorm l1g l1B (x t))) • ContinuousLinearMap.id ℝ ℝ + J t) l1g
        (x t) (x (t + 1)) ≤ (1 / 2) * id (fbResNorm l1g l1B (x t)) * fbResNorm l1g l1B (x t)) ∧
    ((fun t ↦ Metric.infDist (xtilde t) (solSet l1g l1B)) =o[atTop]
      (fun t ↦ Metric.infDist (x t) (solSet l1g l1B))) ∧
    ((fun t ↦ fbResNorm l1g l1B (xtilde t)) =o[atTop]
      (fun t ↦ fbResNorm l1g l1B (x t))) ∧
    ((fun t ↦ ‖xtilde t - x t‖ ^ (2 + (2 : ℝ))) =o[atTop]
      (fun t ↦ Metric.infDist (x t) (solSet l1g l1B) ^ 2)) := by
  intro x xtilde J α
  obtain ⟨hx_bd, hfb, hlim⟩ := l1_seq_props ha₀_pos ha₀_le
  obtain ⟨hsol, _, _, _⟩ := l1_shifted_holder_setup
  have hx0_ne : x 0 ≠ 1 := by dsimp [x]; linarith
  have hfb0 : fbResNorm l1g l1B (x 0) = a₀ := by
    rw [(hfb 0).1]; dsimp [x]; ring
  have htrace : IsAlg2Trace l1f l1g l1H2 l1psi 2 (1 / 2) (1 / 4) (1 / 2) 1 1 1 0 2
      x xtilde J α := by
    rw [isAlg2Trace_def]
    refine ⟨by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
      ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, le_rfl,
      by norm_num, le_rfl, by norm_num, by simp [l1psi], fun t ↦ ?_⟩
    obtain ⟨hcand, _, hp_ne, hm0, hprox⟩ := l1_cand_and_inexact_step (hx_bd t).1
      ((hx_bd t).2.trans ha₀_le)
    refine ⟨hcand, fun h0 ↦ absurd h0 (Or.rec hp_ne (hfb t).2.ne'), fun _ ↦ ?_⟩
    refine ⟨by dsimp [α]; rw [hm0, pow_zero], ?_⟩
    rw [show α t = 1 from rfl, hprox]
  have hseq : IsInexactFBSeq l1g l1H2 l1B 1 1 1 0 (1 / 2) x J := by
    rw [isInexactFBSeq_def]
    refine ⟨zero_lt_one, zero_le_one, le_rfl, le_rfl, by norm_num, fun t ↦ ?_⟩
    obtain ⟨_, hinexact, _, _, _⟩ := l1_cand_and_inexact_step (hx_bd t).1
      ((hx_bd t).2.trans ha₀_le)
    exact ⟨fun _ ↦ real_inner_self_nonneg, by simp [l1H2, J], hinexact⟩
  have hseq_cont : ∀ t : ℕ, (∀ v : ℝ, 0 ≤ ⟪v, J t v⟫_ℝ) ∧
      ‖J t - l1H2 (x t)‖ ≤ 0 * id (fbResNorm l1g l1B (x t)) ∧
      inexactResNorm l1B
        ((1 * id (fbResNorm l1g l1B (x t))) • ContinuousLinearMap.id ℝ ℝ + J t) l1g
        (x t) (x (t + 1)) ≤ (1 / 2) * id (fbResNorm l1g l1B (x t)) * fbResNorm l1g l1B (x t) := by
    intro t
    obtain ⟨_, hinexact, _, _, _⟩ := l1_cand_and_inexact_step (hx_bd t).1
      ((hx_bd t).2.trans ha₀_le)
    refine ⟨fun _ ↦ real_inner_self_nonneg, by simp [l1H2, J], ?_⟩
    have hpow : fbResNorm l1g l1B (x t) ^ (1 + (1 : ℝ)) =
      fbResNorm l1g l1B (x t) * fbResNorm l1g l1B (x t) := by
      rw [show (1 + (1 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
    have hx_succ : x (t + 1) = 1 + (x t - 1) ^ 2 / (2 * x t) := rfl
    have hJ_t : J t = ContinuousLinearMap.id ℝ ℝ := rfl
    rw [hx_succ, hJ_t, id_eq]
    rw [Real.rpow_one] at hinexact
    exact hinexact.trans_eq (by rw [hpow]; ring)
  have hd_xt (t : ℕ) : Metric.infDist (x t) (solSet l1g l1B) = x t - 1 := by
    rw [hsol, Metric.infDist_singleton, Real.dist_eq, abs_of_pos (hx_bd t).1]
  have hd_xtilde (t : ℕ) : Metric.infDist (xtilde t) (solSet l1g l1B) = (x t - 1) ^ 2 / x t := by
    rw [hsol, Metric.infDist_singleton, Real.dist_eq]
    have hsub : xtilde t - 1 = (x t - 1) ^ 2 / x t := by dsimp [xtilde]; ring
    rw [hsub, abs_of_pos (div_pos (sq_pos_of_pos (hx_bd t).1) (by linarith [(hx_bd t).1]))]
  have hxd_o : (fun t ↦ Metric.infDist (xtilde t) (solSet l1g l1B)) =o[atTop]
      (fun t ↦ Metric.infDist (x t) (solSet l1g l1B)) := by
    refine Asymptotics.isLittleO_iff.mpr fun η hη ↦ ?_
    filter_upwards [hlim.eventually (Iic_mem_nhds hη)] with t ht
    have hxt1 : (1 : ℝ) ≤ x t := by linarith [(hx_bd t).1]
    have hnn : 0 ≤ (x t - 1) ^ 2 / x t := div_nonneg (sq_nonneg _) (by linarith)
    rw [hd_xt t, hd_xtilde t, Real.norm_of_nonneg hnn, Real.norm_of_nonneg (hx_bd t).1.le]
    have h1 : (x t - 1) ^ 2 / x t ≤ (x t - 1) ^ 2 := div_le_self (sq_nonneg _) hxt1
    nlinarith [(hx_bd t).1]
  have hxr_o : (fun t ↦ fbResNorm l1g l1B (xtilde t)) =o[atTop]
      (fun t ↦ fbResNorm l1g l1B (x t)) := by
    refine Asymptotics.isLittleO_iff.mpr fun η hη ↦ ?_
    filter_upwards [hlim.eventually (Iic_mem_nhds hη)] with t ht
    have hxt1 : (1 : ℝ) ≤ x t := by linarith [(hx_bd t).1]
    have hnn : 0 ≤ (x t - 1) ^ 2 / x t := div_nonneg (sq_nonneg _) (by linarith)
    have hsub : xtilde t - 1 = (x t - 1) ^ 2 / x t := by dsimp [xtilde]; ring
    have hr_xtilde : fbResNorm l1g l1B (xtilde t) = (x t - 1) ^ 2 / x t := by
      rw [(l1_shifted_fbStep_eq (xtilde t)).2, hsub, abs_of_nonneg hnn]
    rw [hr_xtilde, (hfb t).1, Real.norm_of_nonneg hnn, Real.norm_of_nonneg (hx_bd t).1.le]
    have h1 : (x t - 1) ^ 2 / x t ≤ (x t - 1) ^ 2 := div_le_self (sq_nonneg _) hxt1
    nlinarith [(hx_bd t).1]
  have hp_o : (fun t ↦ ‖xtilde t - x t‖ ^ (2 + (2 : ℝ))) =o[atTop]
      (fun t ↦ Metric.infDist (x t) (solSet l1g l1B) ^ 2) := by
    refine Asymptotics.isLittleO_iff.mpr fun η hη ↦ ?_
    filter_upwards [hlim.eventually (Iic_mem_nhds (Real.sqrt_pos.mpr hη))] with t ht
    have hxt_pos : 0 < x t := by linarith [(hx_bd t).1]
    have hxt1 : (1 : ℝ) ≤ x t := by linarith [(hx_bd t).1]
    have hp_eq : xtilde t - x t = -((x t - 1) / x t) := by
      dsimp [xtilde]; field_simp [hxt_pos.ne']; ring
    have hp_norm : ‖xtilde t - x t‖ = (x t - 1) / x t := by
      rw [hp_eq, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos (hx_bd t).1 hxt_pos)]
    rw [hd_xt t, hp_norm, show (2 + (2 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : ((x t - 1) / x t) ^ 4 ≤ (x t - 1) ^ 4 :=
      pow_le_pow_left₀ (by positivity) (div_le_self (hx_bd t).1.le hxt1) 4
    have h2 : (x t - 1) ^ 2 ≤ η := by
      have hle : x t - 1 ≤ Real.sqrt η := ht
      nlinarith [(hx_bd t).1, Real.sqrt_nonneg η, Real.sq_sqrt hη.le]
    nlinarith [sq_nonneg (x t - 1)]
  exact ⟨hx0_ne, hfb0, fun t ↦ (hfb t).2, htrace, hseq, hseq_cont, hxd_o, hxr_o, hp_o⟩

/-- Unconditional, non-degenerate joint-hypothesis witness on `H = ℝ` for the composite nonsmooth
results `thm_supermono`, `thm_supermono2`, `thm_iterate`, `lemma_ls`, `lemma_global`, `lemma_unit2`,
`lemma_unit2_of_eq_delta`, `cor_unit3`, and `cor_cont` (`f(z) = (z - 2)^2 / 2`,
`ψ(z) = (‖z‖ : EReal)`, `solSet = {1}`, `x 0 ≠ 1`, `∀ t, 0 < r(x t)`). -/
theorem nonvacuity_composite_l1_witness :
    let f : ℝ → ℝ := fun w ↦ (w - 2) ^ 2 / 2
    let g : ℝ → ℝ := fun w ↦ w - 2
    let H2 : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    let ψ : ℝ → EReal := fun w ↦ (‖w‖ : EReal)
    let B := TauCeti.subdifferential (innerₗ ℝ) ψ
    let x : ℕ → ℝ := Nat.rec (5 / 4 : ℝ) fun _ prev ↦ 1 + (prev - 1) ^ 2 / (2 * prev)
    let xtilde : ℕ → ℝ := fun t ↦ 1 + (x t - 1) ^ 2 / x t
    let J : ℕ → ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    let α : ℕ → ℝ := fun _ ↦ 1
    VariationalAnalysis.IsProperPotential ψ ∧
    Convex ℝ {p : ℝ × ℝ | ψ p.1 ≤ p.2} ∧
    LowerSemicontinuous ψ ∧
    Continuous g ∧
    MonotoneOperator.IsMaximalMonotone B ∧
    ConvexOn ℝ Set.univ f ∧
    TauCeti.HasLipschitzGrad 2 f g ∧
    (∀ z : ℝ, HasFDerivAt g (H2 z) z) ∧
    solSet g B = {1} ∧
    (1 : ℝ) ∈ solSet g B ∧
    (solSet g B).Nonempty ∧
    HasHolderDerivOn 1 0 g H2 {z : ℝ | fbResNorm g B z ≤ 1} ∧
    HasHolderErrorBound g B 1 1 1 ∧
    ((1 + (1 : ℝ)) * 1 > 1 ∧ (1 + (1 : ℝ)) * 1 > 1 ∧ (1 + (1 : ℝ) * 1 - 1) * (1 + 1) > 1) ∧
    ((1 + (1 : ℝ)) * 1 > 1 ∧ (1 + (1 : ℝ) * 1 - 1) * (1 + 1) > 1 ∧ (1 : ℝ) + 1 > 1 ∧ (1 : ℝ) > 0) ∧
    ((2 : ℝ) > (1 : ℝ)⁻¹ - 1 ∧ 2 + (2 : ℝ) ≥ (1 + (1 : ℝ)) * (1 + 1)) ∧
    x 0 ≠ 1 ∧
    (∀ t : ℕ, 0 < fbResNorm g B (x t)) ∧
    IsAlg2Trace f g H2 ψ 2 (1 / 2) (1 / 4) (1 / 2) 1 1 1 0 2 x xtilde J α ∧
    IsInexactFBSeq g H2 B 1 1 1 0 (1 / 2) x J ∧
    ((fun t ↦ Metric.infDist (xtilde t) (solSet g B)) =o[atTop]
      (fun t ↦ Metric.infDist (x t) (solSet g B))) ∧
    ((fun t ↦ fbResNorm g B (xtilde t)) =o[atTop]
      (fun t ↦ fbResNorm g B (x t))) ∧
    ((fun t ↦ ‖xtilde t - x t‖ ^ (2 + (2 : ℝ))) =o[atTop]
      (fun t ↦ Metric.infDist (x t) (solSet g B) ^ 2)) ∧
    (∀ ε₁ : ℝ, 0 < ε₁ →
      let xε : ℕ → ℝ :=
        Nat.rec (1 + min (1 / 4) ε₁) fun _ prev ↦ 1 + (prev - 1) ^ 2 / (2 * prev)
      xε 0 ≠ 1 ∧ fbResNorm g B (xε 0) ≤ ε₁ ∧
      (∀ t : ℕ, 0 < fbResNorm g B (xε t)) ∧
      IsInexactFBSeq g H2 B 1 1 1 0 (1 / 2) xε J ∧
      (∀ t : ℕ, (∀ v : ℝ, 0 ≤ ⟪v, J t v⟫_ℝ) ∧
        ‖J t - H2 (xε t)‖ ≤ 0 * id (fbResNorm g B (xε t)) ∧
        inexactResNorm B
          ((1 * id (fbResNorm g B (xε t))) • ContinuousLinearMap.id ℝ ℝ + J t) g
          (xε t) (xε (t + 1)) ≤ (1 / 2) * id (fbResNorm g B (xε t)) * fbResNorm g B (xε t))) := by
  intro f g H2 ψ B x xtilde J α
  obtain ⟨hψ, hconv, hlsc⟩ := abs_ereal_potential_props
  obtain ⟨hsol, h1_sol, hDA, heb⟩ := l1_shifted_holder_setup
  have h54 : (5 / 4 : ℝ) = 1 + 1 / 4 := by norm_num
  obtain ⟨hx0_54, _, hr_pos_54, htrace_54, hseq_54, _, hxd_54, hxr_54, hp_54⟩ :=
    l1_trace_for_init (a₀ := 1 / 4) (by norm_num) le_rfl
  let x54 : ℕ → ℝ := Nat.rec (1 + (1 / 4 : ℝ)) fun _ prev ↦ 1 + (prev - 1) ^ 2 / (2 * prev)
  have hx_eq : x = x54 := by simp only [x, x54, h54]
  have hxtilde_eq : xtilde = fun t ↦ 1 + (x54 t - 1) ^ 2 / x54 t := by
    change (fun t ↦ 1 + (x t - 1) ^ 2 / x t) = _
    simp only [hx_eq]
  refine ⟨hψ, hconv, hlsc, (continuous_id.sub continuous_const),
    MonotoneOperator.isMaximalMonotone_subdifferential hψ hconv hlsc,
    shifted_half_sq_convexOn 2,
    (shifted_half_sq_hasLipschitzGrad 2).mono (by norm_num),
    fun z ↦ hasFDerivAt_sub_const_id 2 z,
    hsol, h1_sol, ⟨1, h1_sol⟩, hDA, heb,
    by norm_num, by norm_num, by norm_num,
    by rw [hx_eq]; exact hx0_54,
    by rw [hx_eq]; exact hr_pos_54,
    by rw [hx_eq, hxtilde_eq]; exact htrace_54,
    by rw [hx_eq]; exact hseq_54,
    by rw [hx_eq, hxtilde_eq]; exact hxd_54,
    by rw [hx_eq, hxtilde_eq]; exact hxr_54,
    by rw [hx_eq, hxtilde_eq]; exact hp_54,
    fun ε₁ hε₁ ↦ ?_⟩
  obtain ⟨hx0, hfb0, hr_pos, _, hseq, hseq_cont, _, _, _⟩ :=
    l1_trace_for_init (a₀ := min (1 / 4) ε₁) (lt_min (by norm_num) hε₁) (min_le_left _ _)
  exact ⟨hx0, hfb0.trans_le (min_le_right _ _), hr_pos, hseq, hseq_cont⟩

end CompositeL1Witness

section SmoothWitness

private lemma hasFDerivAt_sub_const (c z : ℝ) :
    HasFDerivAt (fun w : ℝ ↦ w - c) (ContinuousLinearMap.id ℝ ℝ) z :=
  ((hasDerivAt_id z).sub_const c).hasFDerivAt.congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by simp)

private lemma smooth_shifted_holder_setup :
    let g : ℝ → ℝ := fun w ↦ w - 1
    let H2 : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    let B₀ := TauCeti.subdifferential (innerₗ ℝ) (0 : ℝ → EReal)
    solSet g B₀ = {1} ∧ (1 : ℝ) ∈ solSet g B₀ ∧
    HasHolderDerivOn 1 0 g H2 {z : ℝ | fbResNorm g B₀ z ≤ 1} ∧
    HasHolderErrorBound g B₀ 1 1 1 := by
  intro g H2 B₀
  have hsol : solSet g B₀ = {1} := by
    ext z; dsimp [B₀]
    rw [mem_solSet_subdifferential_zero_iff, Set.mem_singleton_iff]
    dsimp [g]; exact sub_eq_zero
  refine ⟨hsol, hsol ▸ rfl, ?_, ?_⟩
  · exact hasHolderDerivOn_iff.mpr ⟨zero_lt_one, le_rfl, le_rfl,
      fun z _ ↦ hasFDerivAt_sub_const 1 z, by simp [H2]⟩
  · refine hasHolderErrorBound_iff.mpr ⟨zero_lt_one, zero_lt_one, zero_lt_one, fun z _ ↦ ?_⟩
    rw [hsol, Metric.infDist_singleton, Real.dist_eq, Real.rpow_one, one_mul,
      fbResNorm_subdifferential_zero_eq, Real.norm_eq_abs]

private lemma smooth_seq_props :
    let g : ℝ → ℝ := fun w ↦ w - 1
    let x : ℕ → ℝ := Nat.rec (5 / 4 : ℝ) fun _ prev ↦ 1 + (prev - 1) ^ 2 / prev
    (∀ t : ℕ, 0 < x t - 1 ∧ x t - 1 ≤ 1 / 4) ∧
    (∀ t : ℕ, 0 < ‖g (x t)‖) ∧
    Tendsto (fun t ↦ x t - 1) atTop (𝓝 0) := by
  intro g x
  have hx_bd : ∀ t : ℕ, 0 < x t - 1 ∧ x t - 1 ≤ 1 / 4 := by
    refine Nat.rec ⟨by norm_num, by norm_num⟩ fun t ⟨hp, hl⟩ ↦ ?_
    have hxt1 : (1 : ℝ) ≤ x t := by linarith
    have hstep : x (t + 1) - 1 = (x t - 1) ^ 2 / x t := by dsimp [x]; ring
    rw [hstep]
    refine ⟨div_pos (sq_pos_of_pos hp) (by linarith), ?_⟩
    have h1 : (x t - 1) ^ 2 / x t ≤ (x t - 1) ^ 2 := div_le_self (sq_nonneg _) hxt1
    nlinarith
  have hg_pos : ∀ t : ℕ, 0 < ‖g (x t)‖ := fun t ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (hx_bd t).1]
    exact (hx_bd t).1
  have hgeom : ∀ t : ℕ, x t - 1 ≤ (1 / 2 : ℝ) ^ t * (1 / 4) := by
    refine Nat.rec (by norm_num) fun t ih ↦ ?_
    have hxt1 : (1 : ℝ) ≤ x t := by linarith [(hx_bd t).1]
    have hstep : x (t + 1) - 1 = (x t - 1) ^ 2 / x t := by dsimp [x]; ring
    have h1 : (x t - 1) ^ 2 / x t ≤ (x t - 1) ^ 2 := div_le_self (sq_nonneg _) hxt1
    have h2 : (x t - 1) ^ 2 ≤ (1 / 2 : ℝ) * (x t - 1) := by
      nlinarith [(hx_bd t).1, (hx_bd t).2]
    calc x (t + 1) - 1 = (x t - 1) ^ 2 / x t := hstep
      _ ≤ (x t - 1) ^ 2 := h1
      _ ≤ (1 / 2 : ℝ) * (x t - 1) := h2
      _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ t * (1 / 4)) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (1 / 2 : ℝ) ^ (t + 1) * (1 / 4) := by rw [pow_succ']; ring
  have hlim : Tendsto (fun t ↦ x t - 1) atTop (𝓝 0) :=
    squeeze_zero (fun t ↦ (hx_bd t).1.le) hgeom <| by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (1 / 4 : ℝ)
  exact ⟨hx_bd, hg_pos, hlim⟩

private lemma smooth_cand_and_backtrack {xt : ℝ} (hu_pos : 0 < xt - 1) (hu_le : xt - 1 ≤ 1 / 4) :
    let f : ℝ → ℝ := fun w ↦ (w - 1) ^ 2 / 2
    let g : ℝ → ℝ := fun w ↦ w - 1
    let H2 : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    let B₀ := TauCeti.subdifferential (innerₗ ℝ) (0 : ℝ → EReal)
    let xtilde : ℝ := 1 + (xt - 1) ^ 2 / xt
    IsSubprobCandidate g 0 H2 1 1 1 0 0 xt xtilde (ContinuousLinearMap.id ℝ ℝ) ∧
    ¬ (xtilde - xt = 0 ∨ fbResNorm g B₀ xt = 0) ∧
    alg3BacktrackExp f (1 / 2) (1 / 4) 2 xt (xtilde - xt) = 0 := by
  intro f g H2 B₀ xtilde
  have hxt_pos : 0 < xt := by linarith
  have hxt1 : (1 : ℝ) ≤ xt := by linarith
  have hfb : fbResNorm g B₀ xt = xt - 1 := by
    dsimp [B₀]; rw [fbResNorm_subdifferential_zero_eq, Real.norm_eq_abs, abs_of_pos hu_pos]
  have hp_eq : xtilde - xt = -((xt - 1) / xt) := by
    dsimp [xtilde]; field_simp [hxt_pos.ne']; ring
  have hp_ne : xtilde - xt ≠ 0 := by
    rw [hp_eq]; exact neg_ne_zero.mpr (div_pos hu_pos hxt_pos).ne'
  let Ht : ℝ →L[ℝ] ℝ := (1 * fbResNorm g B₀ xt ^ (1 : ℝ)) •
    ContinuousLinearMap.id ℝ ℝ + ContinuousLinearMap.id ℝ ℝ
  have hHt_p : Ht (xtilde - xt) = -(xt - 1) := by
    change (1 * fbResNorm g B₀ xt ^ (1 : ℝ)) • (xtilde - xt) + (xtilde - xt) = -(xt - 1)
    rw [hfb, Real.rpow_one, one_mul, smul_eq_mul, hp_eq]; field_simp [hxt_pos.ne']; ring
  have hcand : IsSubprobCandidate g 0 H2 1 1 1 0 0 xt xtilde (ContinuousLinearMap.id ℝ ℝ) := by
    rw [isSubprobCandidate_def]
    refine ⟨fun _ _ ↦ by simp, fun _ ↦ real_inner_self_nonneg, by dsimp [H2]; simp, ?_, ?_⟩
    · rw [erealSubprobQuad_le_self_iff (ψ := (0 : ℝ → EReal)) (EReal.coe_ne_bot 0)
        (EReal.coe_ne_bot 0) (EReal.coe_ne_top 0), subprobQuad_def, subprobQuad_self]
      refine ⟨EReal.coe_ne_top 0, ?_⟩
      simp only [Pi.zero_apply, EReal.toReal_zero, add_zero, RCLike.inner_apply, conj_trivial]
      change (xtilde - xt) * g xt + (1 / 2 : ℝ) * ((xtilde - xt) * Ht (xtilde - xt)) ≤ 0
      rw [hHt_p, hp_eq]; dsimp [g]; field_simp [hxt_pos.ne']; nlinarith [sq_nonneg (xt - 1)]
    · rw [inexactResNorm_subdifferential_zero_eq]
      change ‖g xt + Ht (xtilde - xt)‖ ≤ 0 * min (fbResNorm g B₀ xt ^ (1 + (1 : ℝ))) _
      rw [hHt_p]; dsimp [g]; ring_nf; simp
  have hstep0 : f (xt + (1 / 2 : ℝ) ^ 0 • (xtilde - xt)) ≤
      f xt - (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ 0) ^ 2 * ‖xtilde - xt‖ ^ (2 + (2 : ℝ)) := by
    rw [pow_zero, one_smul, add_sub_cancel, hp_eq, Real.norm_eq_abs, abs_neg,
      abs_of_pos (div_pos hu_pos hxt_pos), one_pow, mul_one,
      show (2 + (2 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    dsimp [f, xtilde]
    rw [show 1 + (xt - 1) ^ 2 / xt - 1 = (xt - 1) ^ 2 / xt by ring]
    have hm1 : ((xt - 1) ^ 2 / xt) ^ 2 / 2 ≤ (1 / 2 : ℝ) * (xt - 1) ^ 4 := by
      have hd : ((xt - 1) ^ 2 / xt) ^ 2 ≤ ((xt - 1) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (div_le_self (sq_nonneg _) hxt1) 2
      linarith [show ((xt - 1) ^ 2) ^ 2 / 2 = (1 / 2 : ℝ) * (xt - 1) ^ 4 by ring]
    have hm2 : (1 / 4 : ℝ) * ((xt - 1) / xt) ^ 4 ≤ (1 / 4 : ℝ) * (xt - 1) ^ 4 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (div_le_self hu_pos.le hxt1) 4) (by norm_num)
    have hu4 : (xt - 1) ^ 4 ≤ (1 / 16 : ℝ) * (xt - 1) ^ 2 := by
      have hu2 : (xt - 1) ^ 2 ≤ 1 / 16 := by nlinarith
      nlinarith [sq_nonneg (xt - 1)]
    nlinarith [sq_nonneg (xt - 1)]
  have hm0 : alg3BacktrackExp f (1 / 2) (1 / 4) 2 xt (xtilde - xt) = 0 := by
    classical
    rw [alg3BacktrackExp_def]; split_ifs
    exacts [Nat.eq_zero_of_le_zero (Nat.find_le hstep0), rfl]
  exact ⟨hcand, fun h0 ↦ absurd h0 (Or.rec hp_ne (hfb ▸ hu_pos.ne')), hm0⟩

/-- Unconditional, non-degenerate joint-hypothesis witness on `H = ℝ` for the smooth unconstrained
results `alg3_backtrack_terminates`, `alg3_lsbound`, `alg3_globalconv`, `cor_smooth`, and
`cor_smooth_delta_two` (`f(z) = (z - 1)^2 / 2`, `ψ = 0`, `solSet = {1}`, `x 0 ≠ 1`,
`∀ t, 0 < ‖g (x t)‖`). -/
theorem nonvacuity_smooth_witness :
    let f : ℝ → ℝ := fun w ↦ (w - 1) ^ 2 / 2
    let g : ℝ → ℝ := fun w ↦ w - 1
    let H2 : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    let B₀ := TauCeti.subdifferential (innerₗ ℝ) (0 : ℝ → EReal)
    let x : ℕ → ℝ := Nat.rec (5 / 4 : ℝ) fun _ prev ↦ 1 + (prev - 1) ^ 2 / prev
    let xtilde : ℕ → ℝ := fun t ↦ 1 + (x t - 1) ^ 2 / x t
    let J : ℕ → ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    let α : ℕ → ℝ := fun _ ↦ 1
    ConvexOn ℝ Set.univ f ∧
    TauCeti.HasLipschitzGrad 1 f g ∧
    (∀ z : ℝ, HasFDerivAt g (H2 z) z) ∧
    (∃ Fbar : ℝ, ∀ z : ℝ, Fbar ≤ f z) ∧
    solSet g B₀ = {1} ∧
    (1 : ℝ) ∈ solSet g B₀ ∧
    HasHolderDerivOn 1 0 g H2 {z : ℝ | fbResNorm g B₀ z ≤ 1} ∧
    HasHolderErrorBound g B₀ 1 1 1 ∧
    ((1 + (1 : ℝ)) * 1 > 1 ∧ (1 + (1 : ℝ)) * 1 > 1 ∧ (1 + (1 : ℝ) * 1 - 1) * (1 + 1) > 1) ∧
    x 0 ≠ 1 ∧
    (∀ t : ℕ, 0 < ‖g (x t)‖) ∧
    (∀ t : ℕ, xtilde t - x t ≠ 0) ∧
    IsAlg3Trace f g H2 (1 / 2) (1 / 4) 0 1 1 1 0 2 x xtilde J α ∧
    ((fun t ↦ ‖xtilde t - x t‖ ^ (2 + (2 : ℝ))) =o[atTop]
      (fun t ↦ Metric.infDist (x t) (solSet g B₀) ^ ((1 + (1 : ℝ)) / 1))) := by
  intro f g H2 B₀ x xtilde J α
  obtain ⟨hsol, h1_sol, hDA, heb⟩ := smooth_shifted_holder_setup
  obtain ⟨hx_bd, hg_pos, hlim⟩ := smooth_seq_props
  have htrace : IsAlg3Trace f g H2 (1 / 2) (1 / 4) 0 1 1 1 0 2 x xtilde J α := by
    rw [isAlg3Trace_def]
    refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨le_rfl, zero_lt_one⟩,
      ⟨zero_lt_one, le_rfl⟩, le_rfl, zero_lt_one, le_rfl, by norm_num, fun t ↦ ?_⟩
    obtain ⟨hcand, hnonterm, hm0⟩ := smooth_cand_and_backtrack (hx_bd t).1 (hx_bd t).2
    refine ⟨hcand, fun h0 ↦ absurd h0 hnonterm, fun _ ↦ ?_⟩
    dsimp [α]; rw [hm0, pow_zero, one_mul, add_sub_cancel]; exact ⟨rfl, rfl⟩
  have hp_o : (fun t ↦ ‖xtilde t - x t‖ ^ (2 + (2 : ℝ))) =o[atTop]
      (fun t ↦ Metric.infDist (x t) (solSet g B₀) ^ ((1 + (1 : ℝ)) / 1)) := by
    refine Asymptotics.isLittleO_iff.mpr fun η hη ↦ ?_
    filter_upwards [hlim.eventually (Iic_mem_nhds (Real.sqrt_pos.mpr hη))] with t ht
    have hxt_pos : 0 < x t := by linarith [(hx_bd t).1]
    have hxt1 : (1 : ℝ) ≤ x t := by linarith [(hx_bd t).1]
    have hd : Metric.infDist (x t) (solSet g B₀) = x t - 1 := by
      rw [hsol, Metric.infDist_singleton, Real.dist_eq, abs_of_pos (hx_bd t).1]
    have hp_eq : xtilde t - x t = -((x t - 1) / x t) := by
      dsimp [xtilde]; field_simp [hxt_pos.ne']; ring
    have hp_norm : ‖xtilde t - x t‖ = (x t - 1) / x t := by
      rw [hp_eq, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos (hx_bd t).1 hxt_pos)]
    rw [hd, hp_norm, show (2 + (2 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (1 + (1 : ℝ)) / 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : ((x t - 1) / x t) ^ 4 ≤ (x t - 1) ^ 4 :=
      pow_le_pow_left₀ (by positivity) (div_le_self (hx_bd t).1.le hxt1) 4
    have h2 : (x t - 1) ^ 2 ≤ η := by
      have hle : x t - 1 ≤ Real.sqrt η := ht
      nlinarith [(hx_bd t).1, Real.sqrt_nonneg η, Real.sq_sqrt hη.le]
    nlinarith [sq_nonneg (x t - 1)]
  refine ⟨shifted_half_sq_convexOn 1, shifted_half_sq_hasLipschitzGrad 1,
    hasFDerivAt_sub_const 1, ⟨0, fun z ↦ by dsimp [f]; positivity⟩,
    hsol, h1_sol, hDA, heb, by norm_num,
    by dsimp [x]; norm_num, hg_pos,
    fun t ↦ (smooth_cand_and_backtrack (hx_bd t).1 (hx_bd t).2).2.1 ∘ Or.inl,
    htrace, hp_o⟩

end SmoothWitness

section Alg1Witness

/-- Unconditional, non-degenerate joint-hypothesis witness on `H = ℝ` for Algorithm 1
(`alg:gdnm`), witnessing `IsAlg1Trace` and all hypotheses of `alg1_local_unit_step`,
`alg1_eventually_unit_step_of_tendsto`, `alg1_local_unit_step_of_ineqmono2`, and
`alg1_eventually_unit_step_of_tendsto_of_ineqmono2` (`f(z) = (z - 1)^2 / 2`, `ψ = 0`,
`solSet = {1}`, `x 0 ≠ 1`, `∀ t, 0 < fbResNorm g B₀ (x t)`). -/
theorem nonvacuity_alg1_witness :
    let ψ : ℝ → EReal := 0
    let f : ℝ → ℝ := fun w ↦ (w - 1) ^ 2 / 2
    let g : ℝ → ℝ := fun w ↦ w - 1
    let H2 : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    let B₀ := TauCeti.subdifferential (innerₗ ℝ) ψ
    let x : ℕ → ℝ := Nat.rec (5 / 4 : ℝ) fun _ prev ↦ 1 + (prev - 1) ^ 2 / prev
    let xtilde : ℕ → ℝ := fun t ↦ x (t + 1)
    let J : ℕ → ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    let α : ℕ → ℝ := fun _ ↦ 1
    let η : ℕ → ℝ := fun t ↦ match t with
      | 0 => 1 / 4
      | 1 => 1 / 4
      | n + 2 => x (n + 2) - 1
    VariationalAnalysis.IsProperPotential ψ ∧
    Convex ℝ {p : ℝ × ℝ | ψ p.1 ≤ p.2} ∧
    LowerSemicontinuous ψ ∧
    TauCeti.HasLipschitzGrad 1 f g ∧
    solSet g B₀ = {1} ∧
    (1 : ℝ) ∈ solSet g B₀ ∧
    (solSet g B₀).Nonempty ∧
    HasHolderErrorBound g B₀ 1 1 1 ∧
    HasHolderDerivOn 1 0 g H2 {z : ℝ | fbResNorm g B₀ z ≤ 1} ∧
    IsAlg1Trace f g H2 ψ (1 / 2) (1 / 4) (1 / 2) 0 1 1 0 1 x xtilde J α η ∧
    ((1 : ℝ) ≤ 1) ∧
    (∀ t : ℕ, fbResNorm g B₀ (x t) = 0 → xtilde t = x t) ∧
    ((1 + (1 : ℝ)) * 1 > 1 ∧ (1 + (1 : ℝ)) * 1 > 1 ∧ (1 + (1 : ℝ) * 1 - 1) * (1 + 1) > 1) ∧
    ((1 + (1 : ℝ)) * 1 > 1 ∧ (1 + (1 : ℝ) * 1 - 1) * (1 + 1) > 1 ∧
      (1 : ℝ) + 1 > 1 ∧ (1 : ℝ) > 0) ∧
    (0 < (1 / 2 : ℝ)) ∧
    x 0 ≠ 1 ∧
    (∀ t : ℕ, 0 < fbResNorm g B₀ (x t)) ∧
    Tendsto (fun t ↦ fbResNorm g B₀ (x t)) atTop (𝓝 0) ∧
    (∃ C₀ < (1 : ℝ), ∀ᶠ t in atTop, TauCeti.compositeObj f ψ (x t) ≤ C₀) := by
  intro ψ f g H2 B₀ x xtilde J α η
  obtain ⟨hsol, h1_sol, hDA, heb⟩ := smooth_shifted_holder_setup
  obtain ⟨hx_bd, _, hlim⟩ := smooth_seq_props
  have hψ : VariationalAnalysis.IsProperPotential ψ :=
    VariationalAnalysis.isProperPotential_iff.mpr
      ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top 0⟩⟩
  have hconv : Convex ℝ {p : ℝ × ℝ | ψ p.1 ≤ p.2} := by
    intro p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq, ψ, Pi.zero_apply, Prod.smul_snd, Prod.snd_add,
      smul_eq_mul] at hp hq ⊢
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at hp hq ⊢
    nlinarith
  have hlsc : LowerSemicontinuous ψ := continuous_const.lowerSemicontinuous
  have hfb : ∀ t : ℕ, fbResNorm g B₀ (x t) = x t - 1 := fun t ↦ by
    dsimp [ψ, B₀]
    rw [fbResNorm_subdifferential_zero_eq, Real.norm_eq_abs, abs_of_pos (hx_bd t).1]
  have hr_pos : ∀ t : ℕ, 0 < fbResNorm g B₀ (x t) := fun t ↦ by
    rw [hfb t]; exact (hx_bd t).1
  have hr_lim : Tendsto (fun t ↦ fbResNorm g B₀ (x t)) atTop (𝓝 0) := by
    simpa only [hfb] using hlim
  have hF_lim : ∃ C₀ < (1 : ℝ), ∀ᶠ t in atTop, TauCeti.compositeObj f ψ (x t) ≤ C₀ := by
    refine ⟨1 / 2, by norm_num, Eventually.of_forall fun t ↦ ?_⟩
    rw [TauCeti.compositeObj_def]
    simp only [ψ, Pi.zero_apply, EReal.toReal_zero, add_zero, f]
    have hsq : (x t - 1) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith [(hx_bd t).1, (hx_bd t).2]
    linarith
  have htrace : IsAlg1Trace f g H2 ψ (1 / 2) (1 / 4) (1 / 2) 0 1 1 0 1 x xtilde J α η := by
    rw [isAlg1Trace_def]
    refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
      ⟨le_rfl, zero_lt_one⟩, zero_lt_one, zero_lt_one, le_rfl, ?_, EReal.coe_ne_top 0, ?_,
      fun t ↦ ?_⟩
    · rw [TauCeti.compositeObj_def]
      simp only [ψ, Pi.zero_apply, EReal.toReal_zero, add_zero, f]
      change (5 / 4 - 1 : ℝ) ^ 2 / 2 < 1
      norm_num
    · rw [hfb 0]; change (1 / 4 : ℝ) = 5 / 4 - 1; norm_num
    · have hcand := (smooth_cand_and_backtrack (hx_bd t).1 (hx_bd t).2).1
      have hcand' : IsSubprobCandidate g ψ H2 1 1 1 0 0 (x t) (xtilde t) (J t) := hcand
      refine ⟨hcand', ?_, ?_⟩
      · cases t with
        | zero => intro h0; exact absurd h0.1 (Nat.lt_irrefl 0)
        | succ k =>
          intro _
          refine ⟨rfl, ?_, rfl⟩
          rw [hfb (k + 2)]
      · cases t with
        | zero =>
          intro _
          have hm0 : alg1BacktrackExp f ψ (1 / 2) (1 / 4)
              (1 * fbResNorm g B₀ (x 0) ^ (1 : ℝ)) (x 0) (xtilde 0 - x 0) = 0 := by
            have hstep0 : TauCeti.compositeObj f ψ (x 0 + (1 / 2 : ℝ) ^ 0 • (xtilde 0 - x 0)) ≤
                TauCeti.compositeObj f ψ (x 0) -
                  (1 / 4 : ℝ) * (1 * fbResNorm g B₀ (x 0) ^ (1 : ℝ)) * (1 / 2 : ℝ) ^ 0 *
                    ‖xtilde 0 - x 0‖ ^ 2 := by
              rw [pow_zero, one_smul, add_sub_cancel, hfb 0, Real.rpow_one,
                TauCeti.compositeObj_def, TauCeti.compositeObj_def, Real.norm_eq_abs, sq_abs]
              simp only [ψ, Pi.zero_apply, EReal.toReal_zero, add_zero, f]
              change ((1 + (5 / 4 - 1 : ℝ) ^ 2 / (5 / 4)) - 1) ^ 2 / 2 ≤
                (5 / 4 - 1) ^ 2 / 2 - (1 / 4) * (1 * (5 / 4 - 1)) * 1 *
                  ((1 + (5 / 4 - 1) ^ 2 / (5 / 4)) - 5 / 4) ^ 2
              norm_num
            classical
            rw [alg1BacktrackExp_def]; split_ifs
            exacts [Nat.eq_zero_of_le_zero (Nat.find_le hstep0), rfl]
          refine ⟨by dsimp [α]; rw [hm0, pow_zero], rfl, ?_⟩
          change x 1 = x 0 + (1 : ℝ) • (x 1 - x 0)
          rw [one_smul, add_sub_cancel]
        | succ k =>
          intro hneg
          exfalso; apply hneg
          refine ⟨Nat.succ_pos k, ?_, ?_⟩
          · have hxt1 : (1 : ℝ) ≤ x (k + 1) := by linarith [(hx_bd (k + 1)).1]
            have hstep : xtilde (k + 1) - 1 = (x (k + 1) - 1) ^ 2 / x (k + 1) := by
              change (1 + (x (k + 1) - 1) ^ 2 / x (k + 1)) - 1 = _; ring
            have hr_xt : fbResNorm g B₀ (xtilde (k + 1)) =
                (x (k + 1) - 1) ^ 2 / x (k + 1) := by
              change fbResNorm g B₀ (x (k + 2)) = _
              rw [hfb (k + 2), ← hstep]
            have hη_ge : x (k + 1) - 1 ≤ η (k + 1) := by
              cases k with
              | zero => change x 1 - 1 ≤ 1 / 4; exact (hx_bd 1).2
              | succ m => exact le_rfl
            have h1 : (x (k + 1) - 1) ^ 2 / x (k + 1) ≤ (x (k + 1) - 1) ^ 2 :=
              div_le_self (sq_nonneg _) hxt1
            have h2 : (x (k + 1) - 1) ^ 2 ≤ (1 / 4 : ℝ) * (x (k + 1) - 1) := by
              nlinarith [(hx_bd (k + 1)).1, (hx_bd (k + 1)).2]
            rw [hr_xt]; linarith
          · rw [TauCeti.compositeObj_def]
            simp only [ψ, Pi.zero_apply, EReal.toReal_zero, add_zero, f]
            change (x (k + 2) - 1) ^ 2 / 2 ≤ 1
            have hsq : (x (k + 2) - 1) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
              nlinarith [(hx_bd (k + 2)).1, (hx_bd (k + 2)).2]
            linarith
  refine ⟨hψ, hconv, hlsc, shifted_half_sq_hasLipschitzGrad 1, hsol, h1_sol, ⟨1, h1_sol⟩, heb,
    hDA, htrace, le_rfl, fun t ht ↦ absurd ht (hr_pos t).ne', by norm_num, by norm_num, by norm_num,
    by dsimp [x]; norm_num, hr_pos, hr_lim, hF_lim⟩

end Alg1Witness

end Papers.arxiv_2602_10470
