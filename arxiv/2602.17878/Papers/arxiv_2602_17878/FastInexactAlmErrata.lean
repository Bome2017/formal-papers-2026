module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew X. Burns, Jiaming Liang, "Improved
   Analysis of Restarted Accelerated Gradient and Augmented Lagrangian Methods via Inexact
   Proximal Point Frameworks", arXiv:2602.17878v1, https://arxiv.org/abs/2602.17878. Original
   paper copyright (c) 2026 Matthew X. Burns, Jiaming Liang, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_17878.FastInexactAlmComplexity

import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Erratum 3 Disproofs for I-FALM Primal Corollary 2

Explicit counterexamples refuting the unadjusted statement and proof inequality of Corollary 2
(`\label{cor:aalm_complexity_pd}`, `cleaned_arxiv_2.19.26.tex:839–848`) and Appendix E.2
(`\label{proof:aalm_complexity_pd}`, lines 2727–2751), proved under standard Lean axioms.

## Main declarations

- `exists_counterexample_cor_aalm_complexity_pd_literal_precond`: Mode A — literal
  `ε = ε_g / (2 * (D + \hat R_\Lambda))` under `ε_g ≤ 2 * ‖A‖ ^ 2 * (D + R_cal) / L_f`
  violates Theorem 3's precondition `ε ≤ ‖A‖ ^ 2 / L_f` (`4 * σ * ρ * ε ≤ 1`).
- `exists_counterexample_cor_aalm_complexity_pd_proof_bound`: Mode B — explicit 1D LCQP satisfying
  all standing assumptions, valid Theorem 3 parameters `(γ_d, α)` (with `ε ≤ ‖A‖ ^ 2 / L_f`),
  and Corollary 2's proof settings `ε_g ≤ 2 * ‖A‖ ^ 2 * (D + R_cal) / L_f` and
  `ε = ε_g / (2 * (D + R_cal))`, where `‖lamStar‖ = 10 ^ 11` exceeds
  `D + ρ * ‖A (x (k + 1)) - b‖ + 2 * R_cal` (`≤ 4539`) and Algorithm 4 halts at `k = 0` failing
  `IsEpsPrimalSol` at `ε_g`.

## Source correspondence

Read against `arXiv:2602.17878v1` (`cleaned_arxiv_2.19.26.tex`): Subsection 3.2
(`\label{cor:aalm_complexity_pd}`, lines 839–848) and Appendix E.2
(`\label{proof:aalm_complexity_pd}`, lines 2727–2751).

## Formalization Notes

- Statement and proof discrepancy in `\label{cor:aalm_complexity_pd}`
  (`cleaned_arxiv_2.19.26.tex:839–848`) and `\label{proof:aalm_complexity_pd}` (lines 2727–2751);
  the repaired primal-complexity corollary (`fastInexactAlm_primal_complexity`) lives in
  `FastInexactAlmPrimal.lean`.
-/

public section

noncomputable section

open Filter Set Topology Optimization Optimization.ProxMoreau
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2602_17878

/-! ### Erratum 3 disproofs for Corollary 2 -/

section IfalmPrimalErrata

private lemma fin1_norm_eq (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]

private lemma fin1_box_props {a : ℝ} :
    let E := EuclideanSpace ℝ (Fin 1)
    let h : E → EReal := fun x ↦ if x 0 ∈ Icc (-1 : ℝ) 1 then 0 else ⊤
    let A : E →L[ℝ] E := a • ContinuousLinearMap.id ℝ E
    IsClosedProperConvex h ∧
      Bornology.IsBounded {x : E | h x ≠ ⊤} ∧
      HasLinearCompositeSlater h A 0 ∧
      (∀ x y : E, h x ≠ ⊤ → h y ≠ ⊤ → ‖x - y‖ ≤ 2) ∧
      (∀ x : E, h x ≠ ⊤ ↔ x 0 ∈ Icc (-1 : ℝ) 1) ∧
      ‖A‖ = |a| := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin 1)
  let Ω : Set E := {x : E | x 0 ∈ Icc (-1 : ℝ) 1}
  let h : E → EReal := fun x ↦ if x 0 ∈ Icc (-1 : ℝ) 1 then 0 else ⊤
  let A : E →L[ℝ] E := a • ContinuousLinearMap.id ℝ E
  have hh_prop : TauCeti.IsProper h :=
    TauCeti.isProper_iff.2 ⟨fun x ↦ by dsimp only [h]; split_ifs <;> simp, 0, by simp [h]⟩
  have hh_lsc : LowerSemicontinuous h := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro r
    rcases eq_or_ne r ⊤ with rfl | hr_top
    · have heq : h ⁻¹' Iic ⊤ = univ := by ext x; simp
      exact heq ▸ isClosed_univ
    · by_cases hr0 : (0 : EReal) ≤ r
      · have heq :
            h ⁻¹' Iic r = (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) ⁻¹' Icc (-1 : ℝ) 1 := by
          ext x
          change (if x 0 ∈ Icc (-1 : ℝ) 1 then (0 : EReal) else ⊤) ≤ r ↔ x 0 ∈ Icc (-1 : ℝ) 1
          split_ifs with hx <;> simp [hx, hr0, hr_top]
        exact heq ▸ isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
      · push Not at hr0
        have heq : h ⁻¹' Iic r = ∅ := by
          ext x
          simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le, h]
          split_ifs
          · exact hr0
          · exact lt_top_iff_ne_top.2 hr_top
        exact heq ▸ isClosed_empty
  have hΩ_conv : Convex ℝ Ω :=
    (convex_Icc (-1 : ℝ) 1).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).toLinearMap
  have hh_epi : Convex ℝ {p : E × ℝ | h p.1 ≤ p.2} := by
    have h_ite : h = fun x ↦ if x ∈ Ω then ((0 : ℝ) : EReal) else ⊤ := by ext x; rfl
    exact h_ite ▸ TauCeti.convexOn_iff_convex_epigraph_ite.1 (convexOn_const 0 hΩ_conv)
  have hh : IsClosedProperConvex h := isClosedProperConvex_iff.2 ⟨hh_prop, hh_epi, hh_lsc⟩
  have hdom_iff (x : E) : h x ≠ ⊤ ↔ x 0 ∈ Icc (-1 : ℝ) 1 := by
    dsimp only [h]; split_ifs with hx <;> simp [hx]
  have hsl : HasLinearCompositeSlater h A 0 := by
    rw [hasLinearCompositeSlater_iff]
    refine ⟨0, interior_subset_intrinsicInterior ?_, by simp [A]⟩
    rw [mem_interior]
    refine ⟨Metric.ball (0 : E) 1, fun x hx ↦ ?_, Metric.isOpen_ball,
      Metric.mem_ball_self zero_lt_one⟩
    rw [Metric.mem_ball, dist_zero_right, fin1_norm_eq] at hx
    exact (hdom_iff x).2 (abs_le.1 hx.le)
  have hbdd : Bornology.IsBounded {x : E | h x ≠ ⊤} :=
    Metric.isBounded_closedBall (x := (0 : E)) (r := 1) |>.subset fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, fin1_norm_eq]
      exact abs_le.2 ((hdom_iff x).1 hx)
  have hD : ∀ x y : E, h x ≠ ⊤ → h y ≠ ⊤ → ‖x - y‖ ≤ 2 := fun x y hx hy ↦ by
    have hx' := (hdom_iff x).1 hx
    have hy' := (hdom_iff y).1 hy
    rw [fin1_norm_eq, abs_le]
    change -2 ≤ x 0 - y 0 ∧ x 0 - y 0 ≤ 2
    exact ⟨by linarith [hx'.1, hy'.2], by linarith [hx'.2, hy'.1]⟩
  have hnorm_id : ‖ContinuousLinearMap.id ℝ E‖ = 1 := by
    have : Nontrivial E := ⟨⟨WithLp.toLp 2 ![0], WithLp.toLp 2 ![1], fun h0 ↦ by
      have h00 : (WithLp.toLp 2 ![0] : E) 0 = (WithLp.toLp 2 ![1] : E) 0 := congrFun (congrArg
        WithLp.ofLp h0) 0
      norm_num at h00⟩⟩
    exact ContinuousLinearMap.norm_id
  have hnormA : ‖A‖ = |a| := by
    rw [show A = a • ContinuousLinearMap.id ℝ E from rfl, norm_smul, Real.norm_eq_abs, hnorm_id,
      mul_one]
  exact ⟨hh, hbdd, hsl, hD, hdom_iff, hnormA⟩

/-- Erratum 3, Mode A (`\label{cor:aalm_complexity_pd}`, `cleaned_arxiv_2.19.26.tex:839–848`):
using `\hat R_\Lambda = max 1 ‖lamStar‖` in `\varepsilon = \varepsilon_g / (2 (D + \hat R_\Lambda))`
under `\varepsilon_g \le 2 \|A\|^2 (D + \mathcal{R}) / L_f` fails to imply Theorem 3's required
precondition `\varepsilon \le \|A\|^2 / L_f` (and `4 \sigma \rho \varepsilon \le 1` for
`\sigma = 1/4`) whenever `\hat R_\Lambda < \mathcal{R}`. -/
theorem exists_counterexample_cor_aalm_complexity_pd_literal_precond :
    let E := EuclideanSpace ℝ (Fin 1)
    ∃ (f : E → ℝ) (grad_f : E → E) (h : E → EReal) (A : E →L[ℝ] E) (b : E)
      (L_f D ε_g : ℝ) (x₀ lamStar : E),
      IsClosedProperConvex h ∧ ConvexOn ℝ univ f ∧ TauCeti.HasLipschitzGrad L_f f grad_f ∧
      0 < L_f ∧ ‖A‖ ≠ 0 ∧ Bornology.IsBounded {z : E | h z ≠ ⊤} ∧
      HasLinearCompositeSlater h A b ∧
      1 ≤ D ∧ (∀ y z : E, h y ≠ ⊤ → h z ≠ ⊤ → ‖y - z‖ ≤ D) ∧ h x₀ ≠ ⊤ ∧ 0 < ε_g ∧
      (linearCompositeDualObj f h A b lamStar = linearCompositePrimalVal f h A b ∧
        ∀ lam : E, linearCompositeDualObj f h A b lam = linearCompositePrimalVal f h A b →
          ‖lamStar‖ ≤ ‖lam‖) ∧
      let hatR := max 1 ‖lamStar‖
      let ε := ε_g / (2 * (D + hatR))
      let ρ := L_f / ‖A‖ ^ 2
      let ε₀ := ρ⁻¹
      let γ_p := ε / (2 * D)
      ∀ γ_d α : ℝ, 0 ≤ γ_d → 0 ≤ α →
        let tildeLamStar := perturbedDualOpt f h A b x₀ 0 γ_p γ_d
        let R_cal := max 1 ‖tildeLamStar‖ * (1 + Real.sqrt (2 * ε₀ * floraConstC γ_d ρ α)) *
          (2 / Real.sqrt (1 - 1 / 4 : ℝ) + 1)
        ε_g ≤ 2 * ‖A‖ ^ 2 * (D + R_cal) / L_f ∧
          ¬ (ε ≤ ‖A‖ ^ 2 / L_f) ∧ ¬ (4 * (1 / 4 : ℝ) * ρ * ε ≤ 1) := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin 1)
  let f : E → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  let grad_f : E → E := id
  let h : E → EReal := fun x ↦ if x 0 ∈ Icc (-1 : ℝ) 1 then 0 else ⊤
  let A : E →L[ℝ] E := (1 : ℝ) • ContinuousLinearMap.id ℝ E
  obtain ⟨hh, hbdd, hsl, hD, hdom_iff, hnormA⟩ := fin1_box_props (a := 1)
  rw [abs_one] at hnormA
  have hnormA' : ‖A‖ = 1 := hnormA
  have hf_lip : TauCeti.HasLipschitzGrad 1 f grad_f := TauCeti.hasLipschitzGrad_half_norm_sq
  have hf_conv : ConvexOn ℝ univ f := by
    have h0 : (fun x : E ↦ f x - 1 / 2 * ‖x‖ ^ 2) = fun _ ↦ 0 := by ext x; dsimp only [f]; ring
    exact strongConvexOn_zero.1 ((strongConvexOn_iff_convex.2
      (h0 ▸ convexOn_const (0 : ℝ) convex_univ)).mono zero_le_one)
  have h0_obj : TauCeti.compositeObj f h 0 = 0 := by
    simp [TauCeti.compositeObj_def, h, f]
  have hprimal_val : linearCompositePrimalVal f h A 0 = 0 := by
    rw [linearCompositePrimalVal_def]
    refine le_antisymm
      (csInf_le ⟨0, ?_⟩ ⟨0, (hdom_iff 0).2 (by simp), by simp [A], h0_obj⟩)
      (le_csInf ⟨0, 0, (hdom_iff 0).2 (by simp), by simp [A], h0_obj⟩ ?_) <;>
    · rintro r ⟨z, hz_dom, _, rfl⟩
      have hz0 : h z = 0 := by simp only [h, (hdom_iff z).1 hz_dom, ↓reduceIte]
      simp only [TauCeti.compositeObj_def, hz0, EReal.toReal_zero, add_zero, f]
      positivity
  have hdual0 : linearCompositeDualObj f h A 0 0 = 0 := by
    refine le_antisymm
      ((linearCompositeDualObj_le_linearLagrangian hh hf_lip.continuous hbdd A 0 0
        ((hdom_iff 0).2 (by simp))).trans_eq
        (by simp [linearLagrangian_def, TauCeti.compositeObj_def, f])) ?_
    obtain ⟨⟨u, hu_dom, hu_eq⟩, _⟩ :=
      exists_isMinOn_linearCompositeDualObj hh hf_lip.continuous hbdd A 0 0
    have hu0 : (if u 0 ∈ Icc (-1 : ℝ) 1 then (0 : EReal) else ⊤) = 0 :=
      ite_eq_left_iff.mpr fun hnot ↦ absurd ((hdom_iff u).1 hu_dom) hnot
    rw [← hu_eq]; simp only [linearLagrangian_def, TauCeti.compositeObj_def, hu0, EReal.toReal_zero,
      add_zero, inner_zero_left, sub_zero, f]
    positivity
  refine ⟨f, grad_f, h, A, 0, 1, 2, 9, 0, 0, hh, hf_conv, hf_lip, one_pos, by rw [hnormA']; simp,
    hbdd, hsl, by norm_num, hD, (hdom_iff 0).2 (by simp), by norm_num,
    ⟨by rw [hdual0, hprimal_val], fun _ _ ↦ by simp⟩, fun γ_d α hγ_d hα ↦ ?_⟩
  rw [hnormA']
  have hR_ge3 : 3 ≤ max 1 ‖perturbedDualOpt f h A 0 0 0 (9 / (2 * (2 + max 1 ‖(0 : E)‖)) /
      (2 * 2)) γ_d‖ * (1 + Real.sqrt (2 * (1 / 1 ^ 2 : ℝ)⁻¹ *
      floraConstC γ_d (1 / 1 ^ 2 : ℝ) α)) * (2 / Real.sqrt (1 - 1 / 4 : ℝ) + 1) := by
    have hρ_pos : (0 : ℝ) < 1 / 1 ^ 2 := by norm_num
    have hC_nn := floraConstC_nonneg hγ_d hρ_pos hα
    have hsqrt_le1 : Real.sqrt (1 - 1 / 4 : ℝ) ≤ 1 := Real.sqrt_le_one.2 (by norm_num)
    have hsqrt_pos : 0 < Real.sqrt (1 - 1 / 4 : ℝ) := Real.sqrt_pos.2 (by norm_num)
    have hdiv_ge2 : (2 : ℝ) ≤ 2 / Real.sqrt (1 - 1 / 4 : ℝ) := by
      calc (2 : ℝ) = 2 / 1 := by norm_num
        _ ≤ 2 / Real.sqrt (1 - 1 / 4 : ℝ) :=
            div_le_div_of_nonneg_left (by norm_num) hsqrt_pos hsqrt_le1
    have h1 : (1 : ℝ) ≤ max 1 ‖perturbedDualOpt f h A 0 0 0 (9 / (2 * (2 + max 1 ‖(0 : E)‖)) /
        (2 * 2)) γ_d‖ * (1 + Real.sqrt (2 * (1 / 1 ^ 2 : ℝ)⁻¹ *
        floraConstC γ_d (1 / 1 ^ 2 : ℝ) α)) :=
      one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_add_of_nonneg_right (Real.sqrt_nonneg _))
    nlinarith
  refine ⟨by linarith only [hR_ge3], ?_, ?_⟩
  · simp only [norm_zero, max_eq_left zero_le_one]; norm_num
  · simp only [norm_zero, max_eq_left zero_le_one]; norm_num

private lemma fin1_box_proxGradStep_eq_one {grad_g : EuclideanSpace ℝ (Fin 1) →
    EuclideanSpace ℝ (Fin 1)} {step : ℝ≥0} (hstep : 0 < step)
    (hgrad : (grad_g (WithLp.toLp 2 ![1])) 0 ≤ 0) :
    let h : EuclideanSpace ℝ (Fin 1) → EReal := fun x ↦ if x 0 ∈ Icc (-1 : ℝ) 1 then 0 else ⊤
    TauCeti.proxGradStep grad_g h step (WithLp.toLp 2 ![1]) = WithLp.toLp 2 ![1] := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin 1)
  let h : E → EReal := fun x ↦ if x 0 ∈ Icc (-1 : ℝ) 1 then 0 else ⊤
  let p : E := WithLp.toLp 2 ![1]
  obtain ⟨hh, _, _, _, hdom_iff, _⟩ := fin1_box_props (a := 1)
  have hp_mem : p 0 ∈ Icc (-1 : ℝ) 1 := by change (1 : ℝ) ∈ Icc (-1) 1; norm_num
  have hp0 : h p = 0 := by simp only [h, hp_mem, ↓reduceIte]
  let z : E := p - (step : ℝ) • grad_g p
  have hp_sub : ((step : ℝ)⁻¹ • (z - p)) ∈ TauCeti.subdifferential (innerₗ E) h p := by
    rw [TauCeti.mem_subdifferential_iff, hp0]
    refine ⟨by simp, by simp, fun y ↦ ?_⟩
    by_cases hy : y 0 ∈ Icc (-1 : ℝ) 1
    · have hy0 : h y = 0 := by simp only [h, hy, ↓reduceIte]
      rw [hy0, zero_add, innerₗ_apply_apply, EReal.coe_nonpos, PiLp.inner_apply, Fin.sum_univ_one]
      have hstep_pos : (0 : ℝ) < (step : ℝ) := NNReal.coe_pos.2 hstep
      have hval : ((step : ℝ)⁻¹ • (z - p)) 0 = -(grad_g p) 0 := by
        have h1 : z - p = -((step : ℝ) • grad_g p) := by dsimp only [z]; abel
        rw [h1, smul_neg, smul_smul, inv_mul_cancel₀ hstep_pos.ne', one_smul]
        rfl
      have hydiff : (y - p) 0 = y 0 - 1 := rfl
      rw [hval, hydiff]
      simp only [RCLike.inner_apply, conj_trivial]
      nlinarith [hy.2]
    · have hy_top : h y = ⊤ := by simp only [h, hy, ↓reduceIte]
      rw [hy_top]; exact le_top
  have hp_res : p ∈ TauCeti.moreauYosidaResolvent h step z :=
    (TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hh.isProper hh.convex_epigraph
      hstep).2 hp_sub
  rw [TauCeti.proxGradStep_def]
  exact TauCeti.subsingleton_moreauYosidaResolvent hh.isProper hh.convex_epigraph hstep z
    (TauCeti.proximalMap_mem_of_nonempty ⟨p, hp_res⟩) hp_res

private lemma fin1_box_acgTildeX_eq_one {g : EuclideanSpace ℝ (Fin 1) → ℝ}
    {grad_g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)} {L μ : ℝ}
    (hL : 0 < L) (hμ : 0 ≤ μ) (hgrad : (grad_g (WithLp.toLp 2 ![1])) 0 ≤ 0) (m : ℕ) :
    let h : EuclideanSpace ℝ (Fin 1) → EReal := fun x ↦ if x 0 ∈ Icc (-1 : ℝ) 1 then 0 else ⊤
    let p : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    acgTildeX g grad_g h L μ p m = p := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin 1)
  let h : E → EReal := fun x ↦ if x 0 ∈ Icc (-1 : ℝ) 1 then 0 else ⊤
  let p : E := WithLp.toLp 2 ![1]
  have hmix_self (j : ℕ) : acgMix L μ j p p = p := by
    have hA_pos : 0 < acgACum L μ (j + 1) := acgACum_succ_pos hL hμ j
    rw [acgMix_def, ← add_smul, ← add_div, ← acgACum_succ, div_self hA_pos.ne', one_smul]
  have hyx : ∀ j : ℕ, acgY g grad_g h L μ p j = p ∧ acgX g grad_g h L μ p j = p := by
    intro j
    induction j with
    | zero => exact ⟨acgY_zero g grad_g h L μ p, acgX_zero g grad_g h L μ p⟩
    | succ j ih =>
      have hA_pos : 0 < acgACum L μ (j + 1) := acgACum_succ_pos hL hμ j
      have hden_pos : 0 < acgACum L μ (j + 1) * μ + 1 := by nlinarith [hA_pos, hμ]
      have hstep : 0 < Real.toNNReal (2 * L + μ)⁻¹ := by
        rw [Real.toNNReal_pos, inv_pos]; linarith
      have htx : acgTildeX g grad_g h L μ p j = p := by
        rw [acgTildeX_def, ih.1, ih.2, hmix_self j]
      have hty : acgTildeY g grad_g h L μ p (j + 1) = p := by
        rw [acgTildeY_succ, htx]
        exact fin1_box_proxGradStep_eq_one hstep hgrad
      have hy_next : acgY g grad_g h L μ p (j + 1) = p := by
        rw [acgY_succ, ih.1, hty, ite_eq_left_iff.mpr fun hnot ↦ absurd le_rfl hnot]
      have hx_next : acgX g grad_g h L μ p (j + 1) = p := by
        rw [acgX_succ, ih.1, hty, ← sub_smul, smul_smul]
        have h2L := two_mul_L_mul_acgA_sq hL hμ j
        have hτ := acgTau_eq L μ j
        have hAs := acgACum_succ L μ j
        have hcoeff : (acgACum L μ (j + 1) * μ + 1)⁻¹ *
            ((2 * L + μ) * acgA L μ j -
              2 * acgACum L μ j * acgA L μ j * L / acgACum L μ (j + 1)) = 1 := by
          field_simp [hden_pos.ne', hA_pos.ne']
          linear_combination h2L + acgACum L μ (j + 1) * hτ +
            (2 * L * acgA L μ j - μ * acgACum L μ (j + 1)) * hAs
        rw [hcoeff, one_smul]
      exact ⟨hy_next, hx_next⟩
  rw [acgTildeX_def, (hyx m).1, (hyx m).2]
  exact hmix_self m

/-- Erratum 3, Mode B (`\label{cor:aalm_complexity_pd}`,
`cleaned_arxiv_2.19.26.tex:839–848, 2727–2751`): explicit 1D LCQP satisfying all standing
assumptions, valid Theorem 3 parameters `(γ_d, α)` (with `ε ≤ ‖A‖ ^ 2 / L_f`), and Corollary 2's
proof settings `ε_g ≤ 2 * ‖A‖ ^ 2 * (D + R_cal) / L_f` and `ε = ε_g / (2 * (D + R_cal))`, where
`‖lamStar‖ = 10 ^ 11` violates the proof's key bound `‖lamStar‖ ≤ D + ρ * ‖A x_{k+1} - b‖ +
2 * R_cal` (`≤ 4539`) and Algorithm 4 halts at `k = 0` failing `IsEpsPrimalSol` at `ε_g`. -/
theorem exists_counterexample_cor_aalm_complexity_pd_proof_bound :
    let E := EuclideanSpace ℝ (Fin 1)
    ∃ (f : E → ℝ) (grad_f : E → E) (h : E → EReal) (A : E →L[ℝ] E) (b : E)
      (L_f D : ℝ) (x₀ lamStar : E) (γ_d α ε_g : ℝ)
      (x tx : ℕ → E) (nu lam tnu : ℕ → E) (k : ℕ),
      IsClosedProperConvex h ∧ ConvexOn ℝ univ f ∧ TauCeti.HasLipschitzGrad L_f f grad_f ∧
      0 < L_f ∧ ‖A‖ ≠ 0 ∧ Bornology.IsBounded {z : E | h z ≠ ⊤} ∧
      HasLinearCompositeSlater h A b ∧
      1 ≤ D ∧ (∀ y z : E, h y ≠ ⊤ → h z ≠ ⊤ → ‖y - z‖ ≤ D) ∧ h x₀ ≠ ⊤ ∧
      (linearCompositeDualObj f h A b lamStar = linearCompositePrimalVal f h A b ∧
        ∀ w : E, linearCompositeDualObj f h A b w = linearCompositePrimalVal f h A b →
          ‖lamStar‖ ≤ ‖w‖) ∧
      let ρ := L_f / ‖A‖ ^ 2
      let ε₀ := ρ⁻¹
      let σ : ℝ := 1 / 4
      let ε := ‖A‖ ^ 2 / L_f
      let γ_p := ε / (2 * D)
      let tildeLamStar := perturbedDualOpt f h A b x₀ 0 γ_p γ_d
      let R_cal := max 1 ‖tildeLamStar‖ * (1 + Real.sqrt (2 * ε₀ * floraConstC γ_d ρ α)) *
        (2 / Real.sqrt (1 - σ) + 1)
      0 < γ_d ∧ 0 < α ∧
      α ≤ min ((9 / 10) * (1 + Real.sqrt (ρ * γ_d))⁻¹ ^ 2)
        ((15 * D * ε / (28 * ε₀)) ^ Real.sqrt (ρ * ε / D)) ∧
      γ_d = σ ^ (3 / 2 : ℝ) * ε / (Real.sqrt 3 * R_cal) ∧
      0 < ε_g ∧ ε_g ≤ 2 * ‖A‖ ^ 2 * (D + R_cal) / L_f ∧ ε = ε_g / (2 * (D + R_cal)) ∧
      x 0 = x₀ ∧ lam 0 = 0 ∧ nu 0 = 0 ∧
      IsIfalmPrefix grad_f h A b x₀ L_f D ρ γ_p γ_d ε₀ α σ ε x tx nu lam tnu
        (ifalmOuterBound ρ γ_d D ε R_cal) ∧
      k < ifalmOuterBound ρ γ_d D ε R_cal ∧
      IsIfalmStop grad_f h A b x₀ L_f D ρ γ_p ε₀ α σ ε k (tx k) (x (k + 1)) (tnu k) ∧
      IsEpsPrimalDualSol grad_f h A b ε (x (k + 1)) (lam (k + 1)) ∧
      D + ρ * ‖A (x (k + 1)) - b‖ + 2 * R_cal < ‖lamStar‖ ∧
      ¬ IsEpsPrimalSol f h A b (linearCompositePrimalVal f h A b) ε_g (x (k + 1)) := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin 1)
  let a : ℝ := 10 ^ 5
  let c : ℝ := 10 ^ 16
  let f : E → ℝ := fun x ↦ -c * x 0
  let grad_f : E → E := fun _ ↦ WithLp.toLp 2 ![-c]
  let h : E → EReal := fun x ↦ if x 0 ∈ Icc (-1 : ℝ) 1 then 0 else ⊤
  let A : E →L[ℝ] E := a • ContinuousLinearMap.id ℝ E
  let b : E := 0
  let x₀ : E := WithLp.toLp 2 ![1]
  have ha_pos : 0 < a := by norm_num [a]
  have hc_pos : 0 < c := by norm_num [c]
  obtain ⟨hh, hbdd, hsl, hD, hdom_iff, hnormA⟩ := fin1_box_props (a := a)
  rw [abs_of_pos ha_pos] at hnormA
  have hnormA' : ‖A‖ = a := hnormA
  have hf_conv : ConvexOn ℝ univ f := ⟨convex_univ, fun y _ z _ s t _ _ _ ↦ by
    change -c * (s * y 0 + t * z 0) ≤ s * (-c * y 0) + t * (-c * z 0)
    linarith⟩
  have hf_lip : TauCeti.HasLipschitzGrad 1 f grad_f := by
    have hf_eq : f = fun x : E ↦ (innerSL ℝ (WithLp.toLp 2 ![-c])) x := by
      ext x; simp [f, PiLp.inner_apply]; ring
    exact ⟨zero_le_one, fun _ ↦ hf_eq ▸ (innerSL ℝ (WithLp.toLp 2 ![-c])).hasFDerivAt,
      fun _ _ ↦ by simp [grad_f]⟩
  have hx₀_dom : h x₀ ≠ ⊤ := (hdom_iff x₀).2 (by change (1 : ℝ) ∈ Icc (-1) 1; norm_num)
  have h0_obj : TauCeti.compositeObj f h 0 = 0 := by
    simp [TauCeti.compositeObj_def, h, f]
  have hprimal_val : linearCompositePrimalVal f h A b = 0 := by
    rw [linearCompositePrimalVal_def]
    refine le_antisymm
      (csInf_le ⟨0, ?_⟩ ⟨0, (hdom_iff 0).2 (by simp), by simp [A, b], h0_obj⟩)
      (le_csInf ⟨0, 0, (hdom_iff 0).2 (by simp), by simp [A, b], h0_obj⟩ ?_) <;>
    · rintro r ⟨z, _, hz_A, rfl⟩
      have hz0 : z 0 = 0 := by
        have h0 := congrFun (congrArg WithLp.ofLp hz_A) 0
        change a * z 0 = 0 at h0
        exact (mul_eq_zero.1 h0).resolve_left ha_pos.ne'
      have hz_dom0 : h z = 0 := by
        dsimp only [h]; rw [hz0]; exact ite_eq_left_iff.mpr fun hnot ↦ absurd (by norm_num) hnot
      simp only [TauCeti.compositeObj_def, hz_dom0, EReal.toReal_zero, add_zero, f, hz0, mul_zero,
        le_rfl]
  let lamStar : E := WithLp.toLp 2 ![c / a]
  have hlamStar_norm : ‖lamStar‖ = c / a := by
    have hlam0 : lamStar 0 = c / a := rfl
    rw [fin1_norm_eq, hlam0, abs_of_pos (div_pos hc_pos ha_pos)]
  have hlamStar_eq : linearCompositeDualObj f h A b lamStar = linearCompositePrimalVal f h A b := by
    rw [hprimal_val]
    refine le_antisymm ((linearCompositeDualObj_le_linearLagrangian hh hf_lip.continuous hbdd A b
        lamStar ((hdom_iff 0).2 (by simp))).trans_eq (by simp [linearLagrangian_def,
        TauCeti.compositeObj_def, f, A, b])) ?_
    obtain ⟨⟨u, hu_dom, hu_eq⟩, _⟩ :=
      exists_isMinOn_linearCompositeDualObj hh hf_lip.continuous hbdd A b lamStar
    have hu0 : (if u 0 ∈ Icc (-1 : ℝ) 1 then (0 : EReal) else ⊤) = 0 :=
      ite_eq_left_iff.mpr fun hnot ↦ absurd ((hdom_iff u).1 hu_dom) hnot
    rw [← hu_eq, linearLagrangian_def, TauCeti.compositeObj_def, hu0, EReal.toReal_zero, add_zero]
    have hinner : ⟪lamStar, A u - b⟫ = c * u 0 := by
      dsimp only [b]
      rw [sub_zero, PiLp.inner_apply, Fin.sum_univ_one]
      simp only [RCLike.inner_apply, conj_trivial]
      change (a * u 0) * (c / a) = c * u 0
      field_simp [ha_pos.ne']
    dsimp only [f]; linarith
  have hlamStar_min : ∀ w : E,
      linearCompositeDualObj f h A b w = linearCompositePrimalVal f h A b → ‖lamStar‖ ≤ ‖w‖ := by
    intro w hw
    rw [hprimal_val] at hw
    have hw_p := linearCompositeDualObj_le_linearLagrangian hh hf_lip.continuous hbdd A b w
      hx₀_dom
    have hw_m := linearCompositeDualObj_le_linearLagrangian hh hf_lip.continuous hbdd A b w
      ((hdom_iff (WithLp.toLp 2 ![-1])).2 (by change (-1 : ℝ) ∈ Icc (-1) 1; norm_num))
    rw [hw, linearLagrangian_def, TauCeti.compositeObj_def,
      ite_eq_left_iff.mpr fun hnot ↦ absurd ((hdom_iff x₀).1 hx₀_dom) hnot,
      EReal.toReal_zero, add_zero] at hw_p
    rw [hw, linearLagrangian_def, TauCeti.compositeObj_def,
      ite_eq_left_iff.mpr fun hnot ↦ absurd (by change (-1 : ℝ) ∈ Icc (-1) 1; norm_num) hnot,
      EReal.toReal_zero, add_zero] at hw_m
    have hip : ⟪w, A x₀ - b⟫ = a * w 0 := by
      dsimp only [b]
      rw [sub_zero, PiLp.inner_apply, Fin.sum_univ_one]
      simp only [RCLike.inner_apply, conj_trivial]
      change a * (1 : ℝ) * w 0 = a * w 0; ring
    have him : ⟪w, A (WithLp.toLp 2 ![-1]) - b⟫ = -(a * w 0) := by
      dsimp only [b]
      rw [sub_zero, PiLp.inner_apply, Fin.sum_univ_one]
      simp only [RCLike.inner_apply, conj_trivial]
      change a * (-1 : ℝ) * w 0 = -(a * w 0); ring
    have hfp : f x₀ = -c := by change -c * (1 : ℝ) = -c; ring
    have hfm : f (WithLp.toLp 2 ![-1]) = c := by change -c * (-1 : ℝ) = c; ring
    rw [hip, hfp] at hw_p; rw [him, hfm] at hw_m
    have hw0 : w 0 = c / a := by
      have hmul : a * w 0 = c := by linarith
      field_simp [ha_pos.ne']; linarith
    rw [hlamStar_norm, fin1_norm_eq, hw0, abs_of_pos (div_pos hc_pos ha_pos)]
  set ε : ℝ := ‖A‖ ^ 2 / 1
  have hε_pos : 0 < ε := by dsimp only [ε]; rw [hnormA']; norm_num [a]
  obtain ⟨γ_d, α, hγ_d_pos, hα_pos, hεε₀, h4σρε, _, hα_lt, hα_cond, hγ_d_eq⟩ :=
    exists_ifalm_params (L_f := 1) (D := 2) (ε := ε) hh hf_conv hf_lip one_pos
      (by rw [hnormA']; positivity) hsl hbdd (by norm_num) hD hx₀_dom hε_pos le_rfl
  dsimp only at hα_cond hγ_d_eq
  set ρ : ℝ := 1 / ‖A‖ ^ 2
  set ε₀ : ℝ := ρ⁻¹
  set γ_p : ℝ := ε / (2 * 2)
  set tildeLamStar := perturbedDualOpt f h A b x₀ 0 γ_p γ_d
  set R_cal : ℝ := max 1 ‖tildeLamStar‖ * (1 + Real.sqrt (2 * ε₀ * floraConstC γ_d ρ α)) *
    (2 / Real.sqrt (1 - 1 / 4 : ℝ) + 1)
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; rw [hnormA']; norm_num [a]
  have hα_910 : α ≤ (9 / 10) * (1 + Real.sqrt (ρ * γ_d))⁻¹ ^ 2 := hα_cond.trans (min_le_left _ _)
  have hε₀_eq : ε₀ = ρ⁻¹ := rfl
  have hR_le_tilde : R_cal ≤ 2268 * max 1 ‖tildeLamStar‖ := by
    have h := ifalmRCal_le_const_mul_max_one_tilde (f := f) (h := h) (A := A) (b := b) (x₀ := x₀)
      (γ_p := γ_p) hρ_pos hγ_d_pos.le hα_pos.le hα_910
    simpa only [R_cal, ε₀] using h
  have htilde_le1 : ‖tildeLamStar‖ ≤ 1 := by
    by_contra! hgt1
    obtain ⟨u, hu_dom, hu_eq⟩ :=
      exists_isMinOn_perturbedDualObj hh hf_lip.continuous hbdd A b x₀ 0 γ_p γ_d 0
    have hu_mem := (hdom_iff u).1 hu_dom
    have hu_h : (if u 0 ∈ Icc (-1 : ℝ) 1 then (0 : EReal) else ⊤) = 0 :=
      ite_eq_left_iff.mpr fun hnot ↦ absurd hu_mem hnot
    have hpert0_ge : -c ≤ perturbedDualObj f h A b x₀ 0 γ_p γ_d 0 := by
      rw [← hu_eq, linearLagrangian_def, TauCeti.compositeObj_def, hu_h, EReal.toReal_zero,
        add_zero, perturbedSmoothObj_apply]
      simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, sub_zero, inner_zero_left, add_zero]
      have hcu : -c ≤ -c * u 0 := by nlinarith only [hc_pos, hu_mem.2]
      have hgp_nn : 0 ≤ γ_p / 2 * ‖u - x₀‖ ^ 2 := by dsimp only [γ_p]; positivity
      change -c ≤ -c * u 0 + γ_p / 2 * ‖u - x₀‖ ^ 2
      linarith only [hcu, hgp_nn]
    have hpert_t_le : perturbedDualObj f h A b x₀ 0 γ_p γ_d tildeLamStar ≤
        -c + a * ‖tildeLamStar‖ - γ_d / 2 * ‖tildeLamStar‖ ^ 2 := by
      have hle := perturbedDualObj_le_linearLagrangian_sub hh hf_lip.continuous hbdd A b x₀ 0 γ_p
        γ_d tildeLamStar hx₀_dom
      rw [linearLagrangian_def, TauCeti.compositeObj_def,
        ite_eq_left_iff.mpr fun hnot ↦ absurd ((hdom_iff x₀).1 hx₀_dom) hnot,
        EReal.toReal_zero, add_zero, perturbedSmoothObj_apply] at hle
      simp only [b, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, add_zero, sub_zero] at hle
      have hf_x0 : f x₀ = -c := by change -c * (1 : ℝ) = -c; ring
      have hinner_t : ⟪tildeLamStar, A x₀⟫ ≤ a * ‖tildeLamStar‖ := by
        have hAx : A x₀ = a • x₀ := rfl
        have hx0_norm : ‖x₀‖ = 1 := by rw [fin1_norm_eq]; change |(1 : ℝ)| = 1; norm_num
        calc ⟪tildeLamStar, A x₀⟫ ≤ ‖tildeLamStar‖ * ‖A x₀‖ := real_inner_le_norm _ _
          _ = ‖tildeLamStar‖ * (a * 1) := by
              rw [hAx, norm_smul, Real.norm_of_nonneg ha_pos.le, hx0_norm]
          _ = a * ‖tildeLamStar‖ := by ring
      linarith only [hle, hf_x0, hinner_t]
    have hopt_ineq := perturbedDualOpt_spec hh hf_lip.continuous hbdd A b x₀ 0 γ_p hγ_d_pos 0
    change perturbedDualObj f h A b x₀ 0 γ_p γ_d 0 ≤
      perturbedDualObj f h A b x₀ 0 γ_p γ_d tildeLamStar at hopt_ineq
    have hγ_d_mul : γ_d * ‖tildeLamStar‖ ^ 2 ≤ 2 * a * ‖tildeLamStar‖ := by linarith
    have hR_bound : R_cal ≤ 2268 * ‖tildeLamStar‖ := by
      have hmax : max 1 ‖tildeLamStar‖ = ‖tildeLamStar‖ := max_eq_right hgt1.le
      linarith
    have hsqrt3_le2 : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have hγ_d_val : γ_d * (8 * Real.sqrt 3 * R_cal) = ε := by
      have hpow : (1 / 4 : ℝ) ^ (3 / 2 : ℝ) = 1 / 8 := by
        rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) by norm_num,
          ← Real.rpow_mul (by norm_num), show (2 : ℝ) * (3 / 2) = ((3 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]
        norm_num
      have hR_pos : 0 < R_cal :=
        mul_pos (mul_pos (by positivity) (by positivity)) (by positivity)
      rw [hγ_d_eq, hpow]
      field_simp [hR_pos.ne', (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)).ne']
    have hε_val : ε = a ^ 2 := by dsimp only [ε]; rw [hnormA', div_one]
    have hcontra1 :
        ε * ‖tildeLamStar‖ ^ 2 ≤ 2 * a * (8 * Real.sqrt 3 * R_cal) * ‖tildeLamStar‖ := by
      calc ε * ‖tildeLamStar‖ ^ 2
          = (γ_d * ‖tildeLamStar‖ ^ 2) * (8 * Real.sqrt 3 * R_cal) := by
              rw [← hγ_d_val]; ring
        _ ≤ (2 * a * ‖tildeLamStar‖) * (8 * Real.sqrt 3 * R_cal) :=
            mul_le_mul_of_nonneg_right hγ_d_mul (by
              have hR_nn : 0 ≤ R_cal := by
                refine mul_nonneg (mul_nonneg (by positivity) (by positivity)) (by positivity)
              positivity)
        _ = 2 * a * (8 * Real.sqrt 3 * R_cal) * ‖tildeLamStar‖ := by ring
    have hcontra2 : 2 * a * (8 * Real.sqrt 3 * R_cal) * ‖tildeLamStar‖ ≤
        72576 * a * ‖tildeLamStar‖ ^ 2 := by
      have h1 : 8 * Real.sqrt 3 * R_cal ≤ 36288 * ‖tildeLamStar‖ := by
        have hR_nn : 0 ≤ R_cal := mul_nonneg (mul_nonneg (by positivity) (by positivity))
          (by positivity)
        calc 8 * Real.sqrt 3 * R_cal ≤ 8 * 2 * (2268 * ‖tildeLamStar‖) := by gcongr
          _ = 36288 * ‖tildeLamStar‖ := by ring
      calc 2 * a * (8 * Real.sqrt 3 * R_cal) * ‖tildeLamStar‖
          ≤ 2 * a * (36288 * ‖tildeLamStar‖) * ‖tildeLamStar‖ := by gcongr
        _ = 72576 * a * ‖tildeLamStar‖ ^ 2 := by ring
    have hnorm_sq_pos : 0 < ‖tildeLamStar‖ ^ 2 := sq_pos_of_pos (zero_lt_one.trans hgt1)
    have ha_le : a ≤ 72576 := by
      have h3 : a * a * ‖tildeLamStar‖ ^ 2 ≤ 72576 * a * ‖tildeLamStar‖ ^ 2 := by
        rw [← sq, ← hε_val]; exact hcontra1.trans hcontra2
      nlinarith
    norm_num [a] at ha_le
  have hR_le_2268 : R_cal ≤ 2268 := by
    have hmax : max 1 ‖tildeLamStar‖ = 1 := max_eq_left htilde_le1
    linarith [hR_le_tilde]
  have hL_pos : 0 < (1 : ℝ) + ρ * ‖A‖ ^ 2 := by positivity
  obtain ⟨x, tx, nu, lam, tnu, hx0, hlam0, hnu0, hsteps, hprefs⟩ :=
    exists_ifalmPrefix_of_innerBound (b := b) (x₀ := x₀) (L_f := 1) (D := 2) (ρ := ρ)
      (γ_p := γ_p) (γ_d := γ_d) (ε₀ := ε₀) (α := α) (σ := 1 / 4) (ε := ε) hh hf_conv hf_lip
      hρ_pos hL_pos hγ_d_pos hε_pos hεε₀ (by norm_num) (by norm_num) h4σρε hα_pos.le hα_lt
      (by norm_num) hD rfl hx₀_dom
  have hpref := hprefs (ifalmOuterBound ρ γ_d 2 ε R_cal)
  have hK_pos : 0 < ifalmOuterBound ρ γ_d 2 ε R_cal := by
    rw [ifalmOuterBound_def]; omega
  obtain ⟨htx0_eq, hstep0⟩ := hsteps 0
  have htnu0 : tnu 0 = 0 := by
    rw [(isIfalmStep_iff.1 hstep0).1, floraTildeX_zero hρ_pos, hnu0]
  have hgrad0_val (z : E) : (A.adjoint (A z)) 0 = a ^ 2 * z 0 := by
    have hadj : A.adjoint = a • ContinuousLinearMap.id ℝ E := by
      symm
      rw [ContinuousLinearMap.eq_adjoint_iff]
      intro u v
      simp only [A, smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
        real_inner_smul_right]
    rw [hadj]
    simp only [A, smul_apply, ContinuousLinearMap.id_apply]
    change a * (a * z 0) = a ^ 2 * z 0
    ring
  have htol0_pos : 0 < ifalmTol ε₀ α (1 / 4) ρ ε 0 :=
    ifalmTol_pos (by positivity) hα_pos.le (by norm_num) hρ_pos hε_pos 0
  have hgrad_sub_le :
      (ifalmSubGrad grad_f A b x₀ x₀ (tnu 0) ρ γ_p (ifalmTol ε₀ α (1 / 4) ρ ε 0) 2
        (WithLp.toLp 2 ![1])) 0 ≤ 0 := by
    rw [ifalmSubGrad_apply, htnu0, map_zero, add_zero, sub_self, smul_zero, add_zero,
      smul_zero, add_zero]
    change (grad_f x₀) 0 + ρ * (A.adjoint (A x₀ - b)) 0 ≤ 0
    dsimp only [b]
    rw [sub_zero, hgrad0_val]
    have hρA : ρ * (a ^ 2 * x₀ 0) = 1 := by
      have hx00 : x₀ 0 = 1 := rfl
      dsimp only [ρ]; rw [hnormA', hx00]; field_simp [ha_pos.ne']
    rw [hρA]
    change -c + 1 ≤ 0
    norm_num [c]
  have hμ_nn : 0 ≤ ifalmSubMu γ_p (ifalmTol ε₀ α (1 / 4) ρ ε 0) 2 := by
    rw [ifalmSubMu_apply]; positivity
  have htx0_val : tx 0 = x₀ := by
    rw [htx0_eq, hx0]
    exact fin1_box_acgTildeX_eq_one
      (g := ifalmSubSmooth f A b x₀ x₀ (tnu 0) ρ γ_p (ifalmTol ε₀ α (1 / 4) ρ ε 0) 2)
      hL_pos hμ_nn hgrad_sub_le _
  have hstep_pos : 0 < ifalmStepSize 1 ρ A γ_p (ifalmTol ε₀ α (1 / 4) ρ ε 0) 2 := by
    rw [ifalmStepSize_def, Real.toNNReal_pos, inv_pos]; positivity
  have hx1_val : x 1 = x₀ := by
    rw [(isIfalmStep_iff.1 hstep0).2.2.1, htx0_val]
    have hgradL_le : ((fun z : E ↦ grad_f z + γ_p • (z - x₀) + A.adjoint (tnu 0) +
        ρ • A.adjoint (A z - b)) (WithLp.toLp 2 ![1])) 0 ≤ 0 := by
      dsimp only
      rw [htnu0, map_zero, add_zero, sub_self, smul_zero, add_zero]
      change (grad_f x₀) 0 + ρ * (A.adjoint (A x₀ - b)) 0 ≤ 0
      dsimp only [b]
      rw [sub_zero, hgrad0_val]
      have hρA : ρ * (a ^ 2 * x₀ 0) = 1 := by
        have hx00 : x₀ 0 = 1 := rfl
        dsimp only [ρ]; rw [hnormA', hx00]; field_simp [ha_pos.ne']
      rw [hρA]
      change -c + 1 ≤ 0
      norm_num [c]
    exact fin1_box_proxGradStep_eq_one hstep_pos hgradL_le
  have hgm0 : TauCeti.gradMapping (fun z : E ↦ grad_f z + γ_p • (z - x₀) + A.adjoint (tnu 0) +
      ρ • A.adjoint (A z - b)) h (ifalmStepSize 1 ρ A γ_p (ifalmTol ε₀ α (1 / 4) ρ ε 0) 2)
      (tx 0) = 0 := by
    rw [TauCeti.gradMapping_of_pos _ _ hstep_pos, ← (isIfalmStep_iff.1 hstep0).2.2.1, htx0_val,
      hx1_val, sub_self, smul_zero]
  have hfeas1 : ‖A (x 1) - b‖ = a := by
    rw [hx1_val]
    dsimp only [b]
    rw [sub_zero, show A x₀ = a • x₀ from rfl, norm_smul, Real.norm_of_nonneg ha_pos.le,
      fin1_norm_eq]
    change a * |(1 : ℝ)| = a; norm_num
  have hstop0 : IsIfalmStop grad_f h A b x₀ 1 2 ρ γ_p ε₀ α (1 / 4) ε 0 (tx 0) (x 1) (tnu 0) :=
    isIfalmStop_iff.2 ⟨by rw [hgm0, norm_zero]; positivity, by
      rw [hfeas1]; dsimp only [ε]; rw [hnormA', div_one]; norm_num [a]⟩
  have hsol0 := isEpsPrimalDualSol_of_isIfalmStop hh hf_conv hf_lip (by norm_num) hε_pos hx₀_dom hD
    hρ_pos.le rfl htol0_pos.le hstep0 hstop0
  set ε_g : ℝ := 2 * (2 + R_cal) * ε
  have hR_pos : 0 < R_cal := mul_pos (mul_pos (by positivity) (by positivity)) (by positivity)
  have hε_g_pos : 0 < ε_g := by positivity
  have hε_g_le : ε_g ≤ 2 * ‖A‖ ^ 2 * (2 + R_cal) / 1 :=
    le_of_eq (by dsimp only [ε_g, ε]; ring)
  have hε_eq_g : ε = ε_g / (2 * (2 + R_cal)) := by
    dsimp only [ε_g]; field_simp [(by positivity : (2 + R_cal) ≠ 0)]
  have hbound_lt : 2 + ρ * ‖A (x 1) - b‖ + 2 * R_cal < ‖lamStar‖ := by
    rw [hfeas1, hlamStar_norm]
    have hρa : ρ * a = a⁻¹ := by dsimp only [ρ]; rw [hnormA']; field_simp [ha_pos.ne']
    rw [hρa]
    have ha_eq : a = 10 ^ 5 := rfl
    have hc_eq : c = 10 ^ 16 := rfl
    have ha_inv : a⁻¹ ≤ 1 := by rw [ha_eq]; norm_num
    linarith only [hR_le_2268, ha_inv, ha_eq, hc_eq]
  have hnot_primal :
      ¬ IsEpsPrimalSol f h A b (linearCompositePrimalVal f h A b) ε_g (x 1) := by
    intro hps
    obtain ⟨_, _, hgap, _⟩ := isEpsPrimalSol_iff.1 hps
    have hx1_dom : h (x 1) = 0 := by
      rw [hx1_val]; simp only [h, (hdom_iff x₀).1 hx₀_dom, ↓reduceIte]
    rw [hprimal_val, sub_zero, TauCeti.compositeObj_def, hx1_dom, EReal.toReal_zero, add_zero,
      hx1_val] at hgap
    have hval : |f x₀| = c := by change |-c * (1 : ℝ)| = c; norm_num [c]
    rw [hval] at hgap
    have hε_val : ε = 10 ^ 10 := by dsimp only [ε]; rw [hnormA']; norm_num [a]
    have hε_g_ub : ε_g ≤ 4540 * 10 ^ 10 := by
      dsimp only [ε_g]; rw [hε_val]; nlinarith only [hR_le_2268]
    have hc_eq : c = 10 ^ 16 := rfl
    have hcontra : (10 : ℝ) ^ 16 ≤ 4540 * 10 ^ 10 := by linarith only [hgap, hε_g_ub, hc_eq]
    norm_num at hcontra
  exact ⟨f, grad_f, h, A, b, 1, 2, x₀, lamStar, γ_d, α, ε_g, x, tx, nu, lam, tnu, 0,
    hh, hf_conv, hf_lip, one_pos, by rw [hnormA']; positivity, hbdd, hsl, by norm_num, hD, hx₀_dom,
    ⟨hlamStar_eq, hlamStar_min⟩, hγ_d_pos, hα_pos, hα_cond, hγ_d_eq, hε_g_pos, hε_g_le, hε_eq_g,
    hx0, hlam0, hnu0, hpref, hK_pos, hstop0, hsol0, hbound_lt, hnot_primal⟩

end IfalmPrimalErrata

end Papers.arxiv_2602_17878

end
