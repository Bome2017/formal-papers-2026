module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhankun Luo, M. Berk Sahin, Antesh
   Upadhyay, Behzad Sharif, Abolfazl Hashemi, "RAMPAGE: RAndomized Mid-Point for debiAsed
   Gradient Extrapolation", arXiv:2603.22155 (v2), https://arxiv.org/abs/2603.22155. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_22155.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Positivity

/-!
# Generalized Lipschitz Operators, Restricted Gap, and Step-Size Monotonicity

Formalization of Section 2 preliminaries and Section 3.1 Remark 2 of `arXiv:2603.22155v2`,
including operator-class implications, Proposition 2, continuity of `α`-symmetric
`(L₀, L₁)`-Lipschitz operators and adaptive step sizes, Lemma 1, Gafni–Bertsekas monotonicity
of projected gradient residuals, and Remark 2 Jensen and `α = 1/2` rate bounds.

## Main declarations

- `IsMonotoneOp.isCohypomonotoneOp_zero`, `IsCocoerciveOp.isMonotoneOp`,
  `IsCocoerciveOp.isLipschitzOp`: operator-class implications.
- `norm_sub_le_of_isAlphaSymmetricLipschitz`: global `(K₀, K₁, K₂)` bound for `α`-symmetric
  `(L₀, L₁)`-Lipschitz operators (`α ∈ (0, 1)`).
- `IsAlphaSymmetricLipschitz.continuous`, `continuous_alphaStepSize_smul`,
  `continuous_alphaStepSize_sq_norm_sq`: continuity of the operator and adaptive step maps.
- `restrictedGap_le`, `norm_sub_hilbertProjection_mono`: restricted VI gap bound and
  Gafni–Bertsekas monotonicity in the step size.
- `alphaScaleSq`, `convexOn_alphaScaleSq`, `alphaScaleSqInvHalf`,
  `alphaScaleSq_le_iff_le_alphaScaleSqInvHalf`, `alphaScaleSqInvHalf_le`,
  `rem_alpha_rampage_jensen`, `rem_alpha_rampage_half_corrected`: Remark 2 convexity, inverse,
  and explicit `α = 1/2` rate inequalities.

## Source correspondence

Read against `arXiv.tex` (`arXiv:2603.22155v2`):
- Assumption 1 class implications (Section 2, lines 222–223):
  `IsMonotoneOp.isCohypomonotoneOp_zero`, `IsCocoerciveOp.isMonotoneOp`,
  `IsCocoerciveOp.isLipschitzOp`.
- Proposition 2 (`prop:equiv_formulation`, `eq:alpha(0,1)`, Section 2, lines 226–233):
  `norm_sub_le_of_isAlphaSymmetricLipschitz`.
- Lemma 1 (`lem:gap`, Section 2, lines 236–241): `restrictedGap_le`.
- Remark 2 (`rem:alpha_rampage`, Section 3.1, lines 315–324):
  `alphaScaleSq`, `convexOn_alphaScaleSq`, `alphaScaleSqInvHalf`,
  `alphaScaleSq_le_iff_le_alphaScaleSqInvHalf`, `alphaScaleSqInvHalf_le`,
  `rem_alpha_rampage_jensen`, `rem_alpha_rampage_half_corrected`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2603_22155

section AssumptionBridges

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every monotone operator is `0`-cohypomonotone. -/
theorem IsMonotoneOp.isCohypomonotoneOp_zero {F : E → E} (hF : IsMonotoneOp F) :
    IsCohypomonotoneOp 0 F := by
  refine ⟨le_rfl, ?_⟩
  rw [MonotoneOperator.isSetCohypomonotone_zero_iff, MonotoneOperator.isSetMonotone_iff]
  rintro x y _ _ rfl rfl
  rw [real_inner_comm]
  exact (isMonotoneOp_iff.mp hF) x y

/-- Every `μ`-cocoercive operator (`μ > 0`) is monotone. -/
theorem IsCocoerciveOp.isMonotoneOp {μ : ℝ} {F : E → E} (hF : IsCocoerciveOp μ F) :
    IsMonotoneOp F := by
  rw [isMonotoneOp_iff]
  intro x y
  have hc := (isCocoerciveOp_iff.mp hF).2 x y
  exact (mul_nonneg hF.1.le (sq_nonneg _)).trans hc

/-- Every `μ`-cocoercive operator (`μ > 0`) is `μ⁻¹`-Lipschitz. -/
theorem IsCocoerciveOp.isLipschitzOp {μ : ℝ} {F : E → E} (hF : IsCocoerciveOp μ F) :
    IsLipschitzOp μ⁻¹ F := by
  refine ⟨inv_pos.mpr hF.1, fun x y ↦ ?_⟩
  exact hF.2.norm_sub_le hF.1 (Set.mem_univ x) (Set.mem_univ y)

end AssumptionBridges

section Prop2

private lemma rpow_one_sub_step_le {α c y₀ step : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hc : 0 < c) (hy₀ : 0 ≤ y₀) (hstep : 0 ≤ step) :
    (y₀ + step + c) ^ (1 - α) - (y₀ + c) ^ (1 - α) ≤
      (1 - α) * (y₀ + c) ^ (-α) * step := by
  rcases eq_or_lt_of_le hstep with rfl | hpos
  · simp
  let f : ℝ → ℝ := fun t ↦ (t + c) ^ (1 - α)
  have hf_cont : ContinuousOn f (Icc y₀ (y₀ + step)) := by
    refine ContinuousOn.rpow_const (continuous_id.add continuous_const).continuousOn ?_
    intro t ht
    left
    have := ht.1
    linarith
  have hf_deriv : ∀ t ∈ Ioo y₀ (y₀ + step),
      HasDerivAt f ((1 - α) * (t + c) ^ (-α)) t := by
    intro t ht
    have htc : t + c ≠ 0 := by
      have := ht.1.le
      linarith
    have hd : HasDerivAt (fun x : ℝ ↦ x + c) 1 t := by
      simpa using (hasDerivAt_id t).add_const c
    have hr := (Real.hasDerivAt_rpow_const (Or.inl htc) (p := 1 - α)).comp t hd
    rw [show (1 - α - 1 : ℝ) = -α by ring, mul_one] at hr
    exact hr
  obtain ⟨ξ, hξ_mem, hslope⟩ := exists_hasDerivAt_eq_slope f _ (by linarith) hf_cont hf_deriv
  have hξ_ge : y₀ + c ≤ ξ + c := by linarith [hξ_mem.1]
  have hrpow_mono : (ξ + c) ^ (-α) ≤ (y₀ + c) ^ (-α) := by
    rw [Real.rpow_neg (by linarith), Real.rpow_neg (by linarith)]
    refine inv_anti₀ (Real.rpow_pos_of_pos (by linarith) α) ?_
    exact Real.rpow_le_rpow (by linarith) hξ_ge hα0.le
  have hdiff : f (y₀ + step) - f y₀ = (1 - α) * (ξ + c) ^ (-α) * step := by
    have hne : (y₀ + step) - y₀ ≠ 0 := by linarith
    have h := (div_eq_iff hne).mp hslope.symm
    linarith [show (y₀ + step) - y₀ = step by ring]
  rw [show f (y₀ + step) - f y₀ = (y₀ + step + c) ^ (1 - α) - (y₀ + c) ^ (1 - α) by rfl] at hdiff
  rw [hdiff]
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_mono h1α.le) hpos.le

private lemma real_rpow_add_le_two_mul {u v p : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : 1 ≤ p) :
    (u + v) ^ p ≤ (2 : ℝ) ^ (p - 1) * (u ^ p + v ^ p) := by
  let u₀ : NNReal := ⟨u, hu⟩
  let v₀ : NNReal := ⟨v, hv⟩
  have h := NNReal.rpow_add_le_mul_rpow_add_rpow u₀ v₀ hp
  exact_mod_cast h

private lemma real_rpow_add_rpow_le_two_one_sub {u v α : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hα0 : 0 < α) (hα1 : α < 1) :
    u ^ α + v ^ α ≤ (2 : ℝ) ^ (1 - α) * (u + v) ^ α := by
  have hp : 1 ≤ 1 / α := one_le_one_div hα0 hα1.le
  have h1 := real_rpow_add_le_two_mul (Real.rpow_nonneg hu α) (Real.rpow_nonneg hv α) hp
  rw [← Real.rpow_mul hu, ← Real.rpow_mul hv, mul_one_div_cancel hα0.ne'] at h1
  simp only [Real.rpow_one] at h1
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg hu α)
    (Real.rpow_nonneg hv α)) _) h1 hα0.le
  rw [← Real.rpow_mul (add_nonneg (Real.rpow_nonneg hu α) (Real.rpow_nonneg hv α)),
    one_div_mul_cancel hα0.ne', Real.rpow_one, Real.mul_rpow (by positivity) (add_nonneg hu hv),
    ← Real.rpow_mul zero_le_two, show (1 / α - 1) * α = 1 - α by field_simp [hα0.ne']] at h2
  exact h2

/-- Segment subdivision estimate along `[θ, u] ⊆ [θ, θ']` with perturbed `L₀ + ε`. -/
private lemma norm_at_point_subdivision {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L₀ L₁ α : ℝ} {F : E → E} (hF : IsAlphaSymmetricLipschitz L₀ L₁ α F)
    (hα : α ∈ Ioo (0 : ℝ) 1) (hL₁ : 0 < L₁) {θ θ' : E} (hne : θ ≠ θ')
    {s ε : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hε : 0 < ε) :
    let r := ‖θ - θ'‖
    let c := ((L₀ + ε) / L₁) ^ (1 / α)
    (‖F (θ + s • (θ' - θ))‖ + c) ^ (1 - α) ≤
      (‖F θ‖ + c) ^ (1 - α) + (2 : ℝ) ^ (1 - α) * (1 - α) * L₁ * r := by
  intro r c
  have hL₀ : 0 ≤ L₀ := hF.1
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hr_pos : 0 < r := norm_sub_pos_iff.mpr hne
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (div_pos (by linarith) hL₁) _
  have hc_pow : L₁ * c ^ α = L₀ + ε := by
    dsimp only [c]
    rw [← Real.rpow_mul (div_nonneg (by linarith) hL₁.le), one_div_mul_cancel hα.1.ne',
      Real.rpow_one]
    exact mul_div_cancel₀ (L₀ + ε) hL₁.ne'
  set M_seg : ℝ := sSup ((fun γ : ℝ ↦ ‖F (γ • θ + (1 - γ) • θ')‖ ^ α) '' Icc 0 1)
  have hM_bdd := hF.2.2.2.1 θ θ'
  have hM_nn : 0 ≤ M_seg := by
    have hmem : ‖F ((1 : ℝ) • θ + (1 - (1 : ℝ)) • θ')‖ ^ α ∈
        (fun γ : ℝ ↦ ‖F (γ • θ + (1 - γ) • θ')‖ ^ α) '' Icc 0 1 :=
      ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    exact (Real.rpow_nonneg (norm_nonneg _) _).trans (le_csSup hM_bdd hmem)
  let K_seg : ℝ := L₀ + L₁ * M_seg
  have hK_nn : 0 ≤ K_seg := by positivity
  have hlim : Filter.Tendsto (fun n : ℕ ↦ L₁ * (K_seg * (r / (n + 1 : ℝ))) ^ α)
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ K_seg * (r / ((n : ℝ) + 1))) Filter.atTop (nhds 0) := by
      have hrn : Filter.Tendsto (fun n : ℕ ↦ r / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.mul hrn
    have h2 := (Real.continuous_rpow_const hα.1.le).continuousAt.tendsto.comp h1
    simpa [Real.zero_rpow hα.1.ne'] using (tendsto_const_nhds.mul h2)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hlim ε hε
  set N : ℕ := N₀ + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N₀)
  set δ : ℝ := K_seg * (r / (N : ℝ))
  have hδ_nn : 0 ≤ δ := by positivity
  have hLδ_le : L₁ * δ ^ α ≤ ε := by
    have hb := hN₀ N₀ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hb
    simpa [N, δ] using hb.le
  let x : ℕ → E := fun i ↦ θ + (((i : ℝ) / (N : ℝ)) * s) • (θ' - θ)
  have hx_mem : ∀ {i : ℕ}, i < N → ∀ {τ : ℝ}, τ ∈ Icc (0 : ℝ) 1 →
      ∃ γ ∈ Icc (0 : ℝ) 1, τ • x i + (1 - τ) • x (i + 1) = γ • θ + (1 - γ) • θ' := by
    intro i hi τ hτ
    have hs0 : 0 ≤ s := hs.1
    have hτ0 : 0 ≤ τ := hτ.1
    have h1τ : 0 ≤ 1 - τ := sub_nonneg.mpr hτ.2
    let t : ℝ := (((i : ℝ) / (N : ℝ)) * s) * τ + ((((i + 1 : ℕ) : ℝ) / (N : ℝ)) * s) * (1 - τ)
    have ht0 : 0 ≤ t := by positivity
    have h_i_le : (i : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (Nat.cast_le.mpr hi.le)
    have h_i1_le : ((i + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (Nat.cast_le.mpr hi)
    have ht1 : t ≤ s := by
      have hcoeff : (i : ℝ) / (N : ℝ) * τ + ((i + 1 : ℕ) : ℝ) / (N : ℝ) * (1 - τ) ≤ 1 := by
        nlinarith [h_i_le, h_i1_le, hτ0, h1τ]
      calc t = ((i : ℝ) / (N : ℝ) * τ + ((i + 1 : ℕ) : ℝ) / (N : ℝ) * (1 - τ)) * s := by
            dsimp only [t]; ring
        _ ≤ 1 * s := mul_le_mul_of_nonneg_right hcoeff hs0
        _ = s := one_mul s
    have ht_le1 : t ≤ 1 := ht1.trans hs.2
    refine ⟨1 - t, ⟨sub_nonneg.mpr ht_le1, sub_le_self 1 ht0⟩, ?_⟩
    simp only [x, sub_sub_cancel]
    dsimp only [t]
    push_cast
    module
  have hstep_y : ∀ i : ℕ, i < N →
      (‖F (x (i + 1))‖ + c) ^ (1 - α) ≤
        (‖F (x i)‖ + c) ^ (1 - α) + (2 : ℝ) ^ (1 - α) * (1 - α) * L₁ * (r / (N : ℝ)) := by
    intro i hi
    have hsub_seg : ∀ γ ∈ Icc (0 : ℝ) 1,
        ‖F (γ • x i + (1 - γ) • x (i + 1))‖ ^ α ≤ ‖F (x i)‖ ^ α + δ ^ α := by
      intro γ hγ
      have hseg_pt : ∀ τ ∈ Icc (0 : ℝ) 1,
          ‖F (τ • x i + (1 - τ) • (γ • x i + (1 - γ) • x (i + 1)))‖ ^ α ≤ M_seg := by
        intro τ hτ
        have hcomb : τ • x i + (1 - τ) • (γ • x i + (1 - γ) • x (i + 1)) =
            (τ + (1 - τ) * γ) • x i + (1 - (τ + (1 - τ) * γ)) • x (i + 1) := by module
        have hcoeff0 : 0 ≤ τ + (1 - τ) * γ := by nlinarith [hτ.1, hτ.2, hγ.1]
        have hcoeff1 : τ + (1 - τ) * γ ≤ 1 := by nlinarith [hτ.2, hγ.2]
        obtain ⟨μ, hμ, heq⟩ := hx_mem hi ⟨hcoeff0, hcoeff1⟩
        rw [hcomb, heq]
        exact le_csSup hM_bdd ⟨μ, hμ, rfl⟩
      have hdiff_v : ‖F (γ • x i + (1 - γ) • x (i + 1)) - F (x i)‖ ≤ δ := by
        have hnorm_diff : ‖x i - (γ • x i + (1 - γ) • x (i + 1))‖ ≤ r / (N : ℝ) := by
          have hvec : x i - (γ • x i + (1 - γ) • x (i + 1)) =
              (-(1 - γ) * (s / (N : ℝ))) • (θ' - θ) := by
            simp only [x]
            push_cast
            module
          rw [hvec, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg,
            abs_of_nonneg (sub_nonneg.mpr hγ.2), abs_of_nonneg (div_nonneg hs.1 hN_pos.le),
            norm_sub_rev]
          have hsnn : 0 ≤ s / (N : ℝ) := div_nonneg hs.1 hN_pos.le
          have hs_le : s / (N : ℝ) ≤ 1 / (N : ℝ) := div_le_div_of_nonneg_right hs.2 hN_pos.le
          have h1 : (1 - γ) * (s / (N : ℝ)) ≤ 1 / (N : ℝ) := by
            nlinarith [hγ.1, hγ.2, hsnn, hs_le]
          calc (1 - γ) * (s / (N : ℝ)) * r ≤ (1 / (N : ℝ)) * r :=
                mul_le_mul_of_nonneg_right h1 hr_pos.le
            _ = r / (N : ℝ) := by ring
        have h_sym := hF.2.2.2.2 (γ • x i + (1 - γ) • x (i + 1)) (x i)
        have hflip_sSup : sSup ((fun τ : ℝ ↦
            ‖F (τ • (γ • x i + (1 - γ) • x (i + 1)) + (1 - τ) • x i)‖ ^ α) '' Icc 0 1) ≤
              M_seg := by
          refine csSup_le ⟨_, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
          rintro _ ⟨τ, hτ, rfl⟩
          dsimp only
          have heq : τ • (γ • x i + (1 - γ) • x (i + 1)) + (1 - τ) • x i =
              (1 - τ) • x i + (1 - (1 - τ)) • (γ • x i + (1 - γ) • x (i + 1)) := by module
          rw [heq]
          exact hseg_pt (1 - τ) ⟨sub_nonneg.mpr hτ.2, sub_le_self 1 hτ.1⟩
        have hnorm_sym : ‖(γ • x i + (1 - γ) • x (i + 1)) - x i‖ ≤ r / (N : ℝ) := by
          simpa [norm_sub_rev] using hnorm_diff
        calc ‖F (γ • x i + (1 - γ) • x (i + 1)) - F (x i)‖
            ≤ (L₀ + L₁ * M_seg) * ‖(γ • x i + (1 - γ) • x (i + 1)) - x i‖ :=
              h_sym.trans (mul_le_mul_of_nonneg_right
                (add_le_add_right (mul_le_mul_of_nonneg_left hflip_sSup hF.2.1) L₀)
                (norm_nonneg _))
          _ ≤ K_seg * (r / (N : ℝ)) := mul_le_mul_of_nonneg_left hnorm_sym hK_nn
      have htri : ‖F (γ • x i + (1 - γ) • x (i + 1))‖ ≤ ‖F (x i)‖ + δ := by
        have h := norm_le_norm_add_norm_sub' (F (γ • x i + (1 - γ) • x (i + 1))) (F (x i))
        linarith
      calc ‖F (γ • x i + (1 - γ) • x (i + 1))‖ ^ α
          ≤ (‖F (x i)‖ + δ) ^ α := Real.rpow_le_rpow (norm_nonneg _) htri hα.1.le
        _ ≤ ‖F (x i)‖ ^ α + δ ^ α :=
            Real.rpow_add_le_add_rpow (norm_nonneg _) hδ_nn hα.1.le hα.2.le
    have hdx_norm : ‖x (i + 1) - x i‖ ≤ r / (N : ℝ) := by
      have hvec : x (i + 1) - x i = (s / (N : ℝ)) • (θ' - θ) := by
        simp only [x]
        push_cast
        module
      rw [hvec, norm_smul, Real.norm_of_nonneg (div_nonneg hs.1 hN_pos.le), norm_sub_rev]
      calc (s / (N : ℝ)) * r ≤ (1 / (N : ℝ)) * r :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hs.2 hN_pos.le) hr_pos.le
        _ = r / (N : ℝ) := by ring
    have hF_step : ‖F (x (i + 1))‖ ≤
        ‖F (x i)‖ + ((L₀ + ε) + L₁ * ‖F (x i)‖ ^ α) * (r / (N : ℝ)) := by
      have hsym := hF.2.2.2.2 (x (i + 1)) (x i)
      have hsup_flip : sSup ((fun γ : ℝ ↦
          ‖F (γ • x (i + 1) + (1 - γ) • x i)‖ ^ α) '' Icc 0 1) ≤ ‖F (x i)‖ ^ α + δ ^ α := by
        refine csSup_le ⟨_, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
        rintro _ ⟨γ, hγ, rfl⟩
        dsimp only
        have heq : γ • x (i + 1) + (1 - γ) • x i = (1 - γ) • x i + (1 - (1 - γ)) • x (i + 1) := by
          module
        rw [heq]
        exact hsub_seg (1 - γ) ⟨sub_nonneg.mpr hγ.2, sub_le_self 1 hγ.1⟩
      have h_inc : ‖F (x (i + 1)) - F (x i)‖ ≤
          ((L₀ + ε) + L₁ * ‖F (x i)‖ ^ α) * (r / (N : ℝ)) := by
        have h1 : L₀ + L₁ * sSup ((fun γ : ℝ ↦
            ‖F (γ • x (i + 1) + (1 - γ) • x i)‖ ^ α) '' Icc 0 1) ≤
              (L₀ + ε) + L₁ * ‖F (x i)‖ ^ α := by
          have := mul_le_mul_of_nonneg_left hsup_flip hF.2.1
          linarith [hLδ_le]
        exact hsym.trans (mul_le_mul h1 hdx_norm (norm_nonneg _) (by positivity))
      linarith [norm_le_norm_add_norm_sub' (F (x (i + 1))) (F (x i))]
    set step : ℝ := ((L₀ + ε) + L₁ * ‖F (x i)‖ ^ α) * (r / (N : ℝ))
    have hstep_nn : 0 ≤ step := by positivity
    have hstep_bd : step ≤ (2 : ℝ) ^ (1 - α) * L₁ * (‖F (x i)‖ + c) ^ α * (r / (N : ℝ)) := by
      have hpow_le := real_rpow_add_rpow_le_two_one_sub hc_pos.le (norm_nonneg (F (x i))) hα.1 hα.2
      rw [add_comm c (‖F (x i)‖)] at hpow_le
      have hcoef : (L₀ + ε) + L₁ * ‖F (x i)‖ ^ α ≤
          (2 : ℝ) ^ (1 - α) * L₁ * (‖F (x i)‖ + c) ^ α := by
        rw [← hc_pow, ← mul_add]
        calc L₁ * (c ^ α + ‖F (x i)‖ ^ α)
            ≤ L₁ * ((2 : ℝ) ^ (1 - α) * (‖F (x i)‖ + c) ^ α) :=
              mul_le_mul_of_nonneg_left hpow_le hL₁.le
          _ = (2 : ℝ) ^ (1 - α) * L₁ * (‖F (x i)‖ + c) ^ α := by ring
      exact mul_le_mul_of_nonneg_right hcoef (by positivity)
    have hmono : (‖F (x (i + 1))‖ + c) ^ (1 - α) ≤ (‖F (x i)‖ + step + c) ^ (1 - α) :=
      Real.rpow_le_rpow (by positivity) (by linarith) h1α.le
    have hmvt := rpow_one_sub_step_le hα.1 hα.2 hc_pos (norm_nonneg (F (x i))) hstep_nn
    have h_canc : (1 - α) * (‖F (x i)‖ + c) ^ (-α) *
        ((2 : ℝ) ^ (1 - α) * L₁ * (‖F (x i)‖ + c) ^ α * (r / (N : ℝ))) =
          (2 : ℝ) ^ (1 - α) * (1 - α) * L₁ * (r / (N : ℝ)) := by
      have hp : 0 < ‖F (x i)‖ + c := by linarith [norm_nonneg (F (x i))]
      calc (1 - α) * (‖F (x i)‖ + c) ^ (-α) *
            ((2 : ℝ) ^ (1 - α) * L₁ * (‖F (x i)‖ + c) ^ α * (r / (N : ℝ)))
          = (2 : ℝ) ^ (1 - α) * (1 - α) * L₁ *
              ((‖F (x i)‖ + c) ^ (-α) * (‖F (x i)‖ + c) ^ α) * (r / (N : ℝ)) := by ring
        _ = (2 : ℝ) ^ (1 - α) * (1 - α) * L₁ * (‖F (x i)‖ + c) ^ (-α + α) * (r / (N : ℝ)) := by
              rw [← Real.rpow_add hp]
        _ = (2 : ℝ) ^ (1 - α) * (1 - α) * L₁ * (r / (N : ℝ)) := by simp
    have hmul : (1 - α) * (‖F (x i)‖ + c) ^ (-α) * step ≤
        (2 : ℝ) ^ (1 - α) * (1 - α) * L₁ * (r / (N : ℝ)) := by
      calc (1 - α) * (‖F (x i)‖ + c) ^ (-α) * step
          ≤ (1 - α) * (‖F (x i)‖ + c) ^ (-α) *
              ((2 : ℝ) ^ (1 - α) * L₁ * (‖F (x i)‖ + c) ^ α * (r / (N : ℝ))) :=
            mul_le_mul_of_nonneg_left hstep_bd (by positivity)
        _ = (2 : ℝ) ^ (1 - α) * (1 - α) * L₁ * (r / (N : ℝ)) := h_canc
    linarith
  have hind : ∀ i : ℕ, i ≤ N →
      (‖F (x i)‖ + c) ^ (1 - α) ≤
        (‖F θ‖ + c) ^ (1 - α) + (i : ℝ) * ((2 : ℝ) ^ (1 - α) * (1 - α) * L₁ * (r / (N : ℝ))) := by
    intro i hi
    induction i with
    | zero =>
      have hx0 : x 0 = θ := by simp [x]
      simp [hx0]
    | succ i ih =>
      have hiN : i < N := hi
      have h1 := ih hiN.le
      have h2 := hstep_y i hiN
      have hcast : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      linarith
  have hN_final := hind N le_rfl
  have hxN : x N = θ + s • (θ' - θ) := by
    simp only [x, div_self hN_pos.ne', one_mul]
  rw [hxN] at hN_final
  have hterm : (N : ℝ) * ((2 : ℝ) ^ (1 - α) * (1 - α) * L₁ * (r / (N : ℝ))) =
      (2 : ℝ) ^ (1 - α) * (1 - α) * L₁ * r := by
    field_simp [hN_pos.ne']
  linarith

/-- Global generalized Lipschitz bound: for `α ∈ (0, 1)`, any `α`-symmetric
`(L₀, L₁)`-Lipschitz operator `F` satisfies
`‖F θ - F θ'‖ ≤ (K₀ + K₁ ‖F θ‖^α + K₂ ‖θ - θ'‖^{α/(1-α)}) ‖θ - θ'‖`. -/
theorem norm_sub_le_of_isAlphaSymmetricLipschitz {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {L₀ L₁ α : ℝ} {F : E → E}
    (hF : IsAlphaSymmetricLipschitz L₀ L₁ α F) (hα : α ∈ Ioo (0 : ℝ) 1) (θ θ' : E) :
    ‖F θ - F θ'‖ ≤
      (prop1K0 L₀ α + prop1K1 L₁ α * ‖F θ‖ ^ α +
        prop1K2 L₁ α * ‖θ - θ'‖ ^ (α / (1 - α))) * ‖θ - θ'‖ := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  rcases eq_or_ne θ θ' with rfl | hne
  · simp
  rcases eq_or_lt_of_le hF.2.1 with hL₁_zero | hL₁_pos
  · have hK1 : prop1K1 L₁ α = 0 := by simp [prop1K1_def, ← hL₁_zero]
    have hK2 : prop1K2 L₁ α = 0 := by
      rw [prop1K2_def, ← hL₁_zero, one_div, Real.zero_rpow (inv_ne_zero h1α.ne')]
      simp
    have hsym := hF.2.2.2.2 θ θ'
    rw [← hL₁_zero, zero_mul, add_zero] at hsym
    have hK0 : L₀ ≤ prop1K0 L₀ α := by
      rw [prop1K0_def]
      have hp : 0 ≤ (2 : ℝ) ^ (α ^ 2 / (1 - α)) := by positivity
      nlinarith [hF.1]
    rw [hK1, hK2, zero_mul, zero_mul, add_zero, add_zero]
    exact hsym.trans (mul_le_mul_of_nonneg_right hK0 (norm_nonneg _))
  set r : ℝ := ‖θ - θ'‖
  have hr_pos : 0 < r := norm_sub_pos_iff.mpr hne
  have h_eps : ∀ ε > 0,
      ‖F θ - F θ'‖ ≤
        (prop1K0 L₀ α + 2 ^ (α ^ 2 / (1 - α)) * ε + prop1K1 L₁ α * ‖F θ‖ ^ α +
          prop1K2 L₁ α * r ^ (α / (1 - α))) * r := by
    intro ε hε
    let c : ℝ := ((L₀ + ε) / L₁) ^ (1 / α)
    have hc_pos : 0 < c := Real.rpow_pos_of_pos (div_pos (by linarith [hF.1]) hL₁_pos) _
    have hc_pow : L₁ * c ^ α = L₀ + ε := by
      dsimp only [c]
      rw [← Real.rpow_mul (div_nonneg (by linarith [hF.1]) hL₁_pos.le),
        one_div_mul_cancel hα.1.ne', Real.rpow_one]
      exact mul_div_cancel₀ (L₀ + ε) hL₁_pos.ne'
    have hseg_norm : ∀ γ ∈ Icc (0 : ℝ) 1,
        L₀ + L₁ * ‖F (γ • θ + (1 - γ) • θ')‖ ^ α ≤
          prop1K0 L₀ α + 2 ^ (α ^ 2 / (1 - α)) * ε + prop1K1 L₁ α * ‖F θ‖ ^ α +
            prop1K2 L₁ α * r ^ (α / (1 - α)) := by
      intro γ hγ
      have h1g : 1 - γ ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hγ.2, sub_le_self 1 hγ.1⟩
      have hsub := norm_at_point_subdivision hF hα hL₁_pos hne h1g hε
      have hpt : γ • θ + (1 - γ) • θ' = θ + (1 - γ) • (θ' - θ) := by module
      rw [← hpt] at hsub
      set p : ℝ := 1 / (1 - α)
      have hp_ge : 1 ≤ p := one_le_one_div h1α (sub_le_self 1 hα.1.le)
      have hp_sub : p - 1 = α / (1 - α) := by
        dsimp only [p]
        field_simp [h1α.ne']
        ring
      have h_pow_inv :
          ‖F (γ • θ + (1 - γ) • θ')‖ + c ≤
            ((‖F θ‖ + c) ^ (1 - α) + (2 : ℝ) ^ (1 - α) * (1 - α) * L₁ * r) ^ p := by
        have hpos1 : 0 ≤ ‖F (γ • θ + (1 - γ) • θ')‖ + c := by positivity
        have := Real.rpow_le_rpow (by positivity) hsub (div_nonneg zero_le_one h1α.le)
        rw [← Real.rpow_mul hpos1, mul_one_div_cancel h1α.ne', Real.rpow_one] at this
        exact this
      have h_split_p :
          ((‖F θ‖ + c) ^ (1 - α) + (2 : ℝ) ^ (1 - α) * (1 - α) * L₁ * r) ^ p ≤
            2 ^ (α / (1 - α)) *
              (‖F θ‖ + c + ((2 : ℝ) ^ (1 - α) * (1 - α) * L₁ * r) ^ p) := by
        have hu : 0 ≤ (‖F θ‖ + c) ^ (1 - α) := Real.rpow_nonneg (by positivity) (1 - α)
        have hv : 0 ≤ (2 : ℝ) ^ (1 - α) * (1 - α) * L₁ * r := by positivity
        have hp_le := real_rpow_add_le_two_mul hu hv hp_ge
        rw [hp_sub, ← Real.rpow_mul (by positivity), mul_one_div_cancel h1α.ne',
          Real.rpow_one] at hp_le
        exact hp_le
      have hF_bd : ‖F (γ • θ + (1 - γ) • θ')‖ ≤
          2 ^ (α / (1 - α)) * (‖F θ‖ + c) +
            2 ^ (α / (1 - α)) * ((2 : ℝ) ^ (1 - α) * (1 - α) * L₁ * r) ^ p := by
        linarith
      have h_rpow_α :
          ‖F (γ • θ + (1 - γ) • θ')‖ ^ α ≤
            (2 ^ (α / (1 - α)) * (‖F θ‖ + c)) ^ α +
              (2 ^ (α / (1 - α)) * ((2 : ℝ) ^ (1 - α) * (1 - α) * L₁ * r) ^ p) ^ α := by
        exact (Real.rpow_le_rpow (norm_nonneg _) hF_bd hα.1.le).trans
          (Real.rpow_add_le_add_rpow (by positivity) (by positivity) hα.1.le hα.2.le)
      have h_t1 : (2 ^ (α / (1 - α)) * (‖F θ‖ + c)) ^ α ≤
          2 ^ (α ^ 2 / (1 - α)) * (‖F θ‖ ^ α + c ^ α) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul zero_le_two, show α / (1 - α) * α = α ^ 2 / (1 - α) by ring]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_add_le_add_rpow (norm_nonneg _) hc_pos.le hα.1.le hα.2.le)
          (by positivity)
      have h_t2 : L₁ * (2 ^ (α / (1 - α)) * ((2 : ℝ) ^ (1 - α) * (1 - α) * L₁ * r) ^ p) ^ α ≤
          prop1K2 L₁ α * r ^ (α / (1 - α)) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul zero_le_two, ← Real.rpow_mul (by positivity),
          show α / (1 - α) * α = α ^ 2 / (1 - α) by ring,
          show p * α = α / (1 - α) by simp only [p]; ring,
          show (2 : ℝ) ^ (1 - α) * (1 - α) * L₁ * r =
            ((2 : ℝ) ^ (1 - α) * (1 - α)) * (L₁ * r) by ring,
          Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) h1α.le,
          Real.mul_rpow hL₁_pos.le hr_pos.le,
          ← Real.rpow_mul zero_le_two,
          show (1 - α) * (α / (1 - α)) = α by field_simp [h1α.ne']]
        rw [prop1K2_def]
        have hL₁_pow : L₁ * L₁ ^ (α / (1 - α)) = L₁ ^ (1 / (1 - α)) := by
          conv_lhs => arg 1; rw [← Real.rpow_one L₁]
          rw [← Real.rpow_add hL₁_pos]
          congr 1
          field_simp [h1α.ne']
          ring
        have h23 : (2 : ℝ) ^ α ≤ (3 : ℝ) ^ α := Real.rpow_le_rpow zero_le_two (by norm_num) hα.1.le
        calc L₁ * (2 ^ (α ^ 2 / (1 - α)) *
              ((2 ^ α * (1 - α) ^ (α / (1 - α))) *
                (L₁ ^ (α / (1 - α)) * r ^ (α / (1 - α)))))
            = (L₁ * L₁ ^ (α / (1 - α))) * 2 ^ (α ^ 2 / (1 - α)) * (2 : ℝ) ^ α *
                (1 - α) ^ (α / (1 - α)) * r ^ (α / (1 - α)) := by ring
          _ ≤ (L₁ * L₁ ^ (α / (1 - α))) * 2 ^ (α ^ 2 / (1 - α)) * (3 : ℝ) ^ α *
                (1 - α) ^ (α / (1 - α)) * r ^ (α / (1 - α)) := by
              gcongr
          _ = L₁ ^ (1 / (1 - α)) * 2 ^ (α ^ 2 / (1 - α)) * (3 : ℝ) ^ α *
                (1 - α) ^ (α / (1 - α)) * r ^ (α / (1 - α)) := by rw [hL₁_pow]
      have h_combined : L₁ * ‖F (γ • θ + (1 - γ) • θ')‖ ^ α ≤
          L₁ * (2 ^ (α ^ 2 / (1 - α)) * (‖F θ‖ ^ α + c ^ α)) +
            prop1K2 L₁ α * r ^ (α / (1 - α)) := by
        have hm := mul_le_mul_of_nonneg_left (h_rpow_α.trans (add_le_add h_t1 le_rfl)) hL₁_pos.le
        rw [mul_add] at hm
        exact hm.trans (add_le_add le_rfl h_t2)
      have h_alg : L₀ + L₁ * (2 ^ (α ^ 2 / (1 - α)) * (‖F θ‖ ^ α + c ^ α)) =
          prop1K0 L₀ α + 2 ^ (α ^ 2 / (1 - α)) * ε + prop1K1 L₁ α * ‖F θ‖ ^ α := by
        rw [prop1K0_def, prop1K1_def]
        calc L₀ + L₁ * (2 ^ (α ^ 2 / (1 - α)) * (‖F θ‖ ^ α + c ^ α))
            = L₀ + 2 ^ (α ^ 2 / (1 - α)) * (L₁ * c ^ α) +
                L₁ * 2 ^ (α ^ 2 / (1 - α)) * ‖F θ‖ ^ α := by ring
          _ = L₀ + 2 ^ (α ^ 2 / (1 - α)) * (L₀ + ε) +
                L₁ * 2 ^ (α ^ 2 / (1 - α)) * ‖F θ‖ ^ α := by rw [hc_pow]
          _ = L₀ * (2 ^ (α ^ 2 / (1 - α)) + 1) + 2 ^ (α ^ 2 / (1 - α)) * ε +
                L₁ * 2 ^ (α ^ 2 / (1 - α)) * ‖F θ‖ ^ α := by ring
      linarith
    have hsup : L₀ + L₁ * sSup ((fun γ : ℝ ↦ ‖F (γ • θ + (1 - γ) • θ')‖ ^ α) '' Icc 0 1) ≤
        prop1K0 L₀ α + 2 ^ (α ^ 2 / (1 - α)) * ε + prop1K1 L₁ α * ‖F θ‖ ^ α +
          prop1K2 L₁ α * r ^ (α / (1 - α)) := by
      have hcs : sSup ((fun γ : ℝ ↦ ‖F (γ • θ + (1 - γ) • θ')‖ ^ α) '' Icc 0 1) ≤
          ((prop1K0 L₀ α + 2 ^ (α ^ 2 / (1 - α)) * ε + prop1K1 L₁ α * ‖F θ‖ ^ α +
            prop1K2 L₁ α * r ^ (α / (1 - α))) - L₀) / L₁ := by
        refine csSup_le ⟨_, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
        rintro _ ⟨γ, hγ, rfl⟩
        exact (le_div_iff₀ hL₁_pos).mpr (by linarith [hseg_norm γ hγ])
      have := mul_le_mul_of_nonneg_left hcs hL₁_pos.le
      rw [mul_div_cancel₀ _ hL₁_pos.ne'] at this
      linarith
    exact (hF.2.2.2.2 θ θ').trans (mul_le_mul_of_nonneg_right hsup (norm_nonneg _))
  have hlim_rhs : Filter.Tendsto (fun ε : ℝ ↦
      (prop1K0 L₀ α + 2 ^ (α ^ 2 / (1 - α)) * ε + prop1K1 L₁ α * ‖F θ‖ ^ α +
        prop1K2 L₁ α * r ^ (α / (1 - α))) * r) (nhdsWithin 0 (Ioi 0))
      (nhds ((prop1K0 L₀ α + prop1K1 L₁ α * ‖F θ‖ ^ α +
        prop1K2 L₁ α * r ^ (α / (1 - α))) * r)) := by
    have hcont : Continuous (fun ε : ℝ ↦
        (prop1K0 L₀ α + 2 ^ (α ^ 2 / (1 - α)) * ε + prop1K1 L₁ α * ‖F θ‖ ^ α +
          prop1K2 L₁ α * r ^ (α / (1 - α))) * r) := by fun_prop
    have h0 := hcont.tendsto 0
    simp only [mul_zero, add_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim_rhs (eventually_nhdsWithin_of_forall fun ε hε ↦ h_eps ε hε)

/-- Every `α`-symmetric `(L₀, L₁)`-Lipschitz operator with `α ∈ (0, 1)` is continuous. -/
theorem IsAlphaSymmetricLipschitz.continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L₀ L₁ α : ℝ} {F : E → E} (hF : IsAlphaSymmetricLipschitz L₀ L₁ α F)
    (hα : α ∈ Ioo (0 : ℝ) 1) : Continuous F := by
  rw [continuous_iff_continuousAt]
  intro θ
  have hbd : ∀ θ' : E, dist (F θ') (F θ) ≤
      (prop1K0 L₀ α + prop1K1 L₁ α * ‖F θ‖ ^ α +
        prop1K2 L₁ α * dist θ' θ ^ (α / (1 - α))) * dist θ' θ := fun θ' ↦ by
    rw [dist_eq_norm, dist_eq_norm, norm_sub_rev (F θ'), norm_sub_rev θ']
    exact norm_sub_le_of_isAlphaSymmetricLipschitz hF hα θ θ'
  have h1α : 0 < α / (1 - α) := div_pos hα.1 (sub_pos.mpr hα.2)
  have hlim : Filter.Tendsto (fun θ' : E ↦
      (prop1K0 L₀ α + prop1K1 L₁ α * ‖F θ‖ ^ α +
        prop1K2 L₁ α * dist θ' θ ^ (α / (1 - α))) * dist θ' θ) (nhds θ) (nhds 0) := by
    have hd : Filter.Tendsto (fun θ' : E ↦ dist θ' θ) (nhds θ) (nhds 0) := by
      simpa [dist_self] using (continuous_id.dist (continuous_const (y := θ))).tendsto θ
    have hr : Filter.Tendsto (fun θ' : E ↦ dist θ' θ ^ (α / (1 - α))) (nhds θ) (nhds 0) := by
      simpa [dist_self, Real.zero_rpow h1α.ne'] using
        ((continuous_id.dist (continuous_const (y := θ))).rpow_const
          fun _ ↦ Or.inr h1α.le).tendsto θ
    have hmul : Filter.Tendsto (fun θ' : E ↦
        (prop1K0 L₀ α + prop1K1 L₁ α * ‖F θ‖ ^ α +
          prop1K2 L₁ α * dist θ' θ ^ (α / (1 - α))) * dist θ' θ)
        (nhds θ) (nhds ((prop1K0 L₀ α + prop1K1 L₁ α * ‖F θ‖ ^ α + prop1K2 L₁ α * 0) * 0)) :=
      ((tendsto_const_nhds.add (tendsto_const_nhds.mul hr)).mul hd)
    simpa only [mul_zero] using hmul
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhds_nhds.mp hlim ε hε
  refine ⟨δ, hδ, fun {θ'} hθ' ↦ ?_⟩
  have hnonneg : 0 ≤ (prop1K0 L₀ α + prop1K1 L₁ α * ‖F θ‖ ^ α +
      prop1K2 L₁ α * dist θ' θ ^ (α / (1 - α))) * dist θ' θ :=
    (dist_nonneg).trans (hbd θ')
  have habs := hball hθ'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at habs
  exact (hbd θ').trans_lt habs

/-- Continuity of `θ ↦ alphaStepSize L₀ L₁ α ν F θ • F θ` when `α ∈ (0, 1)` and `0 < L₀ + L₁`,
even if `L₀ = 0` and `F θ = 0`. -/
theorem continuous_alphaStepSize_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L₀ L₁ α ν : ℝ} {F : E → E} (hF : IsAlphaSymmetricLipschitz L₀ L₁ α F)
    (hα : α ∈ Ioo (0 : ℝ) 1) (hL₀ : 0 < L₀ ∨ 0 < L₁) (hν : 0 ≤ ν) :
    Continuous (fun θ : E ↦ alphaStepSize L₀ L₁ α ν F θ • F θ) := by
  have hF_cont : Continuous F := hF.continuous hα
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hK0_nn : 0 ≤ prop1K0 L₀ α := by
    rw [prop1K0_def]
    exact mul_nonneg hF.1 (by positivity)
  have hC_nn : 0 ≤ alphaC L₁ α := by
    rw [alphaC_def, prop1K1_def, prop1K2_def]
    have hL₁ := hF.2.1
    positivity
  rw [continuous_iff_continuousAt]
  intro θ
  by_cases hdenom : prop1K0 L₀ α + alphaC L₁ α * ‖F θ‖ ^ α ≠ 0
  · refine ContinuousAt.smul ?_ (hF_cont.continuousAt)
    have hη_cont : ContinuousAt (fun x ↦ ν / (prop1K0 L₀ α + alphaC L₁ α * ‖F x‖ ^ α)) θ := by
      refine ContinuousAt.div continuousAt_const ?_ hdenom
      refine ContinuousAt.add continuousAt_const (ContinuousAt.mul continuousAt_const ?_)
      exact (Real.continuous_rpow_const hα.1.le).continuousAt.comp hF_cont.norm.continuousAt
    exact hη_cont.congr (Filter.Eventually.of_forall fun x ↦ (alphaStepSize_def L₀ L₁ α ν F x).symm)
  · push Not at hdenom
    have hK0_z : prop1K0 L₀ α = 0 := by
      have : 0 ≤ alphaC L₁ α * ‖F θ‖ ^ α := mul_nonneg hC_nn (Real.rpow_nonneg (norm_nonneg _) _)
      linarith
    have hL0_z : L₀ = 0 := by
      rw [prop1K0_def] at hK0_z
      have hpos : 0 < (2 : ℝ) ^ (α ^ 2 / (1 - α)) + 1 := by positivity
      exact (mul_eq_zero.mp hK0_z).resolve_right hpos.ne'
    have hL₁_pos : 0 < L₁ := hL₀.resolve_left (by linarith)
    have hC_pos : 0 < alphaC L₁ α := by
      rw [alphaC_def, prop1K1_def, prop1K2_def]
      have hp1 : 0 < L₁ * 2 ^ (α ^ 2 / (1 - α)) := mul_pos hL₁_pos (by positivity)
      have hp2 : 0 ≤ 2 ^ (α / (1 - α)) * (L₁ ^ (1 / (1 - α)) * 2 ^ (α ^ 2 / (1 - α)) *
          (3 : ℝ) ^ α * (1 - α) ^ (α / (1 - α))) := by positivity
      linarith
    have hF_z : F θ = 0 := by
      have hmul : alphaC L₁ α * ‖F θ‖ ^ α = 0 := by linarith
      have hrp : ‖F θ‖ ^ α = 0 := (mul_eq_zero.mp hmul).resolve_left hC_pos.ne'
      have hnorm0 : ‖F θ‖ = 0 := (Real.rpow_eq_zero (norm_nonneg _) hα.1.ne').mp hrp
      exact norm_eq_zero.mp hnorm0
    have hval0 : alphaStepSize L₀ L₁ α ν F θ • F θ = 0 := by simp [hF_z]
    rw [Metric.continuousAt_iff, hval0]
    intro ε hε
    have hnorm_bd : ∀ θ' : E,
        dist (alphaStepSize L₀ L₁ α ν F θ' • F θ') 0 ≤ (ν / alphaC L₁ α) * ‖F θ'‖ ^ (1 - α) := by
      intro θ'
      rw [dist_zero_right, norm_smul, alphaStepSize_def]
      rcases eq_or_ne (F θ') 0 with h0 | hne
      · simp [h0, Real.zero_rpow h1α.ne']
      · have hnorm_pos : 0 < ‖F θ'‖ := norm_pos_iff.mpr hne
        have hd_pos : 0 < prop1K0 L₀ α + alphaC L₁ α * ‖F θ'‖ ^ α := by
          have : 0 < alphaC L₁ α * ‖F θ'‖ ^ α :=
            mul_pos hC_pos (Real.rpow_pos_of_pos hnorm_pos α)
          linarith
        rw [Real.norm_of_nonneg (div_nonneg hν hd_pos.le)]
        calc ν / (prop1K0 L₀ α + alphaC L₁ α * ‖F θ'‖ ^ α) * ‖F θ'‖
            ≤ ν / (alphaC L₁ α * ‖F θ'‖ ^ α) * ‖F θ'‖ := by
              refine mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_left hν (mul_pos hC_pos (Real.rpow_pos_of_pos hnorm_pos α))
                  (le_add_of_nonneg_left hK0_nn))
                (norm_nonneg _)
          _ = (ν / alphaC L₁ α) * (‖F θ'‖ ^ (1 : ℝ) * ‖F θ'‖ ^ (-α)) := by
              rw [Real.rpow_one, Real.rpow_neg hnorm_pos.le]
              ring
          _ = (ν / alphaC L₁ α) * ‖F θ'‖ ^ (1 - α) := by
              rw [← Real.rpow_add hnorm_pos, sub_eq_add_neg]
    have hlim : Filter.Tendsto (fun θ' : E ↦ (ν / alphaC L₁ α) * ‖F θ'‖ ^ (1 - α))
        (nhds θ) (nhds 0) := by
      have hr : Filter.Tendsto (fun θ' : E ↦ ‖F θ'‖ ^ (1 - α)) (nhds θ) (nhds 0) := by
        simpa [hF_z, Real.zero_rpow h1α.ne'] using
          (hF_cont.norm.rpow_const fun _ ↦ Or.inr h1α.le).tendsto θ
      simpa only [mul_zero] using tendsto_const_nhds.mul hr
    obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhds_nhds.mp hlim ε hε
    refine ⟨δ, hδ, fun {θ'} hθ' ↦ ?_⟩
    have habs := hball hθ'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at habs
    exact (hnorm_bd θ').trans_lt habs

/-- Continuity of `θ ↦ alphaStepSize L₀ L₁ α ν F θ ^ 2 * ‖F θ‖ ^ 2` when `α ∈ (0, 1)` and
`0 < L₀ + L₁`. -/
theorem continuous_alphaStepSize_sq_norm_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L₀ L₁ α ν : ℝ} {F : E → E} (hF : IsAlphaSymmetricLipschitz L₀ L₁ α F)
    (hα : α ∈ Ioo (0 : ℝ) 1) (hL₀ : 0 < L₀ ∨ 0 < L₁) (hν : 0 ≤ ν) :
    Continuous (fun θ : E ↦ alphaStepSize L₀ L₁ α ν F θ ^ 2 * ‖F θ‖ ^ 2) := by
  have hsm := (continuous_alphaStepSize_smul hF hα hL₀ hν).norm
  have hsq : Continuous (fun θ : E ↦ ‖alphaStepSize L₀ L₁ α ν F θ • F θ‖ ^ 2) := hsm.pow 2
  refine hsq.congr fun θ ↦ ?_
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

end Prop2

section GapAndGafniBertsekas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Restricted variational-inequality gap bound via the projected gradient residual
`r = θ - Π_X(θ - η F θ)` for any nonempty bounded subset `B ⊆ X` and `η > 0`. -/
theorem restrictedGap_le {X B : Set E} (hne : X.Nonempty) (hcomp : IsComplete X)
    (hconv : Convex ℝ X) (hBX : B ⊆ X) (hBne : B.Nonempty) {F : E → E} {η : ℝ} (hη : 0 < η)
    (θ : E) (hBbdd : BddAbove ((fun v ↦ ‖θ - v‖) '' B)) :
    let z := GameTheory.hilbertProjection X hne hcomp hconv (θ - η • F θ)
    let r := θ - z
    restrictedGap F B θ ≤ ‖r‖ * (‖F θ‖ + η⁻¹ * sSup ((fun v ↦ ‖θ - v‖) '' B)) := by
  intro z r
  refine csSup_le (hBne.image _) ?_
  rintro _ ⟨v, hv, rfl⟩
  have hvi := GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv (θ - η • F θ) (hBX hv)
  have hz_eq : θ - η • F θ - z = r - η • F θ := by simp only [r]; abel
  have hv_eq : v - z = -(z - v) := by abel
  rw [hz_eq, hv_eq, inner_neg_right, neg_nonpos, inner_sub_left, real_inner_smul_left] at hvi
  have h_zv : η * ⟪F θ, z - v⟫_ℝ ≤ ⟪r, z - v⟫_ℝ := by linarith
  have h_rzv : ⟪r, z - v⟫_ℝ ≤ ‖r‖ * ‖θ - v‖ := by
    have hspl : z - v = (θ - v) - r := by simp only [r]; abel
    rw [hspl, inner_sub_right, real_inner_self_eq_norm_sq]
    have hcs := real_inner_le_norm r (θ - v)
    nlinarith [sq_nonneg ‖r‖]
  have h_fzv : ⟪F θ, z - v⟫_ℝ ≤ η⁻¹ * (‖r‖ * ‖θ - v‖) := by
    rw [inv_mul_eq_div, le_div_iff₀ hη, mul_comm]
    exact h_zv.trans h_rzv
  have h_fr : ⟪F θ, θ - z⟫_ℝ ≤ ‖F θ‖ * ‖r‖ := real_inner_le_norm (F θ) r
  have h_split : ⟪F θ, θ - v⟫_ℝ = ⟪F θ, θ - z⟫_ℝ + ⟪F θ, z - v⟫_ℝ := by
    rw [show θ - v = (θ - z) + (z - v) by abel, inner_add_right]
  have hsup_v : ‖θ - v‖ ≤ sSup ((fun w ↦ ‖θ - w‖) '' B) :=
    le_csSup hBbdd ⟨v, hv, rfl⟩
  calc ⟪F θ, θ - v⟫_ℝ
      = ⟪F θ, θ - z⟫_ℝ + ⟪F θ, z - v⟫_ℝ := h_split
    _ ≤ ‖F θ‖ * ‖r‖ + η⁻¹ * (‖r‖ * ‖θ - v‖) := add_le_add h_fr h_fzv
    _ ≤ ‖F θ‖ * ‖r‖ + η⁻¹ * (‖r‖ * sSup ((fun w ↦ ‖θ - w‖) '' B)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsup_v (norm_nonneg _)) (inv_nonneg.mpr hη.le))
    _ = ‖r‖ * (‖F θ‖ + η⁻¹ * sSup ((fun w ↦ ‖θ - w‖) '' B)) := by ring

/-- **Gafni–Bertsekas step-size monotonicity of projected gradient residuals**:
for `0 < s ≤ t`, `‖θ - Π_X(θ - s F θ)‖ ≤ ‖θ - Π_X(θ - t F θ)‖`. -/
theorem norm_sub_hilbertProjection_mono {X : Set E} (hne : X.Nonempty) (hcomp : IsComplete X)
    (hconv : Convex ℝ X) (F : E → E) (θ : E) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    ‖θ - GameTheory.hilbertProjection X hne hcomp hconv (θ - s • F θ)‖ ≤
      ‖θ - GameTheory.hilbertProjection X hne hcomp hconv (θ - t • F θ)‖ := by
  set ps := GameTheory.hilbertProjection X hne hcomp hconv (θ - s • F θ)
  set pt := GameTheory.hilbertProjection X hne hcomp hconv (θ - t • F θ)
  have h1 := GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv (θ - s • F θ)
    (GameTheory.hilbertProjection_mem X hne hcomp hconv (θ - t • F θ))
  have h2 := GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv (θ - t • F θ)
    (GameTheory.hilbertProjection_mem X hne hcomp hconv (θ - s • F θ))
  have h1' : ⟪θ - ps, pt - ps⟫_ℝ ≤ s * ⟪F θ, pt - ps⟫_ℝ := by
    rw [show θ - s • F θ - ps = (θ - ps) - s • F θ by abel, inner_sub_left,
      real_inner_smul_left] at h1
    linarith
  have h2' : ⟪θ - pt, ps - pt⟫_ℝ ≤ t * ⟪F θ, ps - pt⟫_ℝ := by
    rw [show θ - t • F θ - pt = (θ - pt) - t • F θ by abel, inner_sub_left,
      real_inner_smul_left] at h2
    linarith
  have h_sum : t * ⟪θ - ps, pt - ps⟫_ℝ + s * ⟪θ - pt, ps - pt⟫_ℝ ≤ 0 := by
    have ht : 0 < t := hs.trans_le hst
    have hmul1 := mul_le_mul_of_nonneg_left h1' ht.le
    have hmul2 := mul_le_mul_of_nonneg_left h2' hs.le
    have hopp : ps - pt = -(pt - ps) := by abel
    have hadd := add_le_add hmul1 hmul2
    simp only [hopp, inner_neg_right] at hadd ⊢
    linarith
  set a := θ - ps
  set b := θ - pt
  change t * ⟪a, pt - ps⟫_ℝ + s * ⟪b, ps - pt⟫_ℝ ≤ 0 at h_sum
  have hab_eq : pt - ps = a - b := by simp only [a, b]; abel
  have hba_eq : ps - pt = -(a - b) := by simp only [a, b]; abel
  have hinner1 : ⟪a, a - b⟫_ℝ = ‖a‖ ^ 2 - ⟪a, b⟫_ℝ := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
  have hinner2 : ⟪b, a - b⟫_ℝ = ⟪a, b⟫_ℝ - ‖b‖ ^ 2 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm b a]
  rw [hab_eq, hba_eq, inner_neg_right, hinner1, hinner2] at h_sum
  have hcs : ⟪a, b⟫_ℝ ≤ ‖a‖ * ‖b‖ := real_inner_le_norm a b
  have ht_pos : 0 < t := hs.trans_le hst
  have h_ineq : t * ‖a‖ ^ 2 - (t + s) * (‖a‖ * ‖b‖) + s * ‖b‖ ^ 2 ≤ 0 := by
    nlinarith [h_sum, hcs]
  have h_fac : (t * ‖a‖ - s * ‖b‖) * (‖a‖ - ‖b‖) ≤ 0 := by linarith
  by_contra hlt
  push Not at hlt
  have hdiff1 : 0 < ‖a‖ - ‖b‖ := sub_pos.mpr hlt
  have hdiff2 : 0 < t * ‖a‖ - s * ‖b‖ := by
    have h1 : s * ‖b‖ ≤ t * ‖b‖ := mul_le_mul_of_nonneg_right hst (norm_nonneg _)
    have h2 : t * ‖b‖ < t * ‖a‖ := mul_lt_mul_of_pos_left hlt ht_pos
    linarith
  linarith [h_fac, mul_pos hdiff2 hdiff1]

end GapAndGafniBertsekas

section Remark2

/-- Adaptive scaling comparison map `M(x) = (ν x / (K₀ + C x^α))²` on `[0, ∞)`. -/
@[expose]
def alphaScaleSq (K₀ C α ν x : ℝ) : ℝ :=
  (ν * x / (K₀ + C * x ^ α)) ^ 2

/-- Definitional expansion of `alphaScaleSq`. -/
theorem alphaScaleSq_def (K₀ C α ν x : ℝ) :
    alphaScaleSq K₀ C α ν x = (ν * x / (K₀ + C * x ^ α)) ^ 2 := rfl

/-- Closed-form right inverse `M⁻¹(y)` of `alphaScaleSq` at `α = 1/2`. -/
@[expose]
def alphaScaleSqInvHalf (K₀ C ν y : ℝ) : ℝ :=
  ((C * Real.sqrt y + Real.sqrt (C ^ 2 * y + 4 * ν * K₀ * Real.sqrt y)) / (2 * ν)) ^ 2

/-- Definitional expansion of `alphaScaleSqInvHalf`. -/
theorem alphaScaleSqInvHalf_def (K₀ C ν y : ℝ) :
    alphaScaleSqInvHalf K₀ C ν y =
      ((C * Real.sqrt y + Real.sqrt (C ^ 2 * y + 4 * ν * K₀ * Real.sqrt y)) / (2 * ν)) ^ 2 := rfl

/-- Non-negativity of `alphaScaleSq K₀ C α ν x`. -/
theorem alphaScaleSq_nonneg (K₀ C α ν x : ℝ) : 0 ≤ alphaScaleSq K₀ C α ν x :=
  sq_nonneg _

/-- Value `alphaScaleSq K₀ C α ν 0 = 0` for `α > 0`. -/
theorem alphaScaleSq_zero {K₀ C α ν : ℝ} (hα : 0 < α) :
    alphaScaleSq K₀ C α ν 0 = 0 := by
  simp [alphaScaleSq_def, Real.zero_rpow hα.ne']

/-- Strict monotonicity of `alphaScaleSq K₀ C α ν` on `[0, ∞)` when `0 < K₀ ∨ 0 < C`,
`α ∈ (0, 1)`, and `0 < ν`. -/
theorem strictMonoOn_alphaScaleSq {K₀ C α ν : ℝ} (hK₀ : 0 ≤ K₀) (hC : 0 ≤ C)
    (hKC : 0 < K₀ ∨ 0 < C) (hα : α ∈ Ioo (0 : ℝ) 1) (hν : 0 < ν) :
    StrictMonoOn (alphaScaleSq K₀ C α ν) (Ici 0) := by
  intro x hx y _ hxy
  rw [alphaScaleSq_def, alphaScaleSq_def]
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hg_lt : ν * x / (K₀ + C * x ^ α) < ν * y / (K₀ + C * y ^ α) := by
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · have hy_pos : 0 < y := hxy
      have hd_pos : 0 < K₀ + C * y ^ α := by
        rcases hKC with hK | hCp
        · have : 0 ≤ C * y ^ α := mul_nonneg hC (Real.rpow_nonneg hy_pos.le _)
          linarith
        · have : 0 < C * y ^ α := mul_pos hCp (Real.rpow_pos_of_pos hy_pos α)
          linarith
      simp only [mul_zero, zero_div]
      exact div_pos (mul_pos hν hy_pos) hd_pos
    · have hy_pos : 0 < y := hx_pos.trans hxy
      have hdx : 0 < K₀ + C * x ^ α := by
        rcases hKC with hK | hCp
        · have : 0 ≤ C * x ^ α := mul_nonneg hC (Real.rpow_nonneg hx_pos.le _)
          linarith
        · have : 0 < C * x ^ α := mul_pos hCp (Real.rpow_pos_of_pos hx_pos α)
          linarith
      have hdy : 0 < K₀ + C * y ^ α := by
        rcases hKC with hK | hCp
        · have : 0 ≤ C * y ^ α := mul_nonneg hC (Real.rpow_nonneg hy_pos.le _)
          linarith
        · have : 0 < C * y ^ α := mul_pos hCp (Real.rpow_pos_of_pos hy_pos α)
          linarith
      rw [div_lt_div_iff₀ hdx hdy]
      have h_inner : x * (K₀ + C * y ^ α) < y * (K₀ + C * x ^ α) := by
        have h1 : x * K₀ ≤ y * K₀ := mul_le_mul_of_nonneg_right hxy.le hK₀
        have h_pow : x * y ^ α ≤ y * x ^ α := by
          have hle : x ^ (1 - α) < y ^ (1 - α) :=
            Real.rpow_lt_rpow hx_pos.le hxy h1α
          have hmul : x ^ α * y ^ α * x ^ (1 - α) < x ^ α * y ^ α * y ^ (1 - α) :=
            mul_lt_mul_of_pos_left hle (mul_pos (Real.rpow_pos_of_pos hx_pos α)
              (Real.rpow_pos_of_pos hy_pos α))
          have hL : x ^ α * y ^ α * x ^ (1 - α) = x * y ^ α := by
            calc x ^ α * y ^ α * x ^ (1 - α)
                = (x ^ α * x ^ (1 - α)) * y ^ α := by ring
              _ = x ^ (α + (1 - α)) * y ^ α := by rw [← Real.rpow_add hx_pos]
              _ = x * y ^ α := by simp
          have hR : x ^ α * y ^ α * y ^ (1 - α) = y * x ^ α := by
            calc x ^ α * y ^ α * y ^ (1 - α)
                = (y ^ α * y ^ (1 - α)) * x ^ α := by ring
              _ = y ^ (α + (1 - α)) * x ^ α := by rw [← Real.rpow_add hy_pos]
              _ = y * x ^ α := by simp
          linarith
        rcases hKC with hK | hCp
        · have hlt1 : x * K₀ < y * K₀ := mul_lt_mul_of_pos_right hxy hK
          nlinarith [hC]
        · have hpow_lt : x * y ^ α < y * x ^ α := by
            have hle : x ^ (1 - α) < y ^ (1 - α) := Real.rpow_lt_rpow hx_pos.le hxy h1α
            have hmul := mul_lt_mul_of_pos_left hle (mul_pos (Real.rpow_pos_of_pos hx_pos α)
              (Real.rpow_pos_of_pos hy_pos α))
            have hL : x ^ α * y ^ α * x ^ (1 - α) = x * y ^ α := by
              calc x ^ α * y ^ α * x ^ (1 - α)
                  = (x ^ α * x ^ (1 - α)) * y ^ α := by ring
                _ = x ^ (α + (1 - α)) * y ^ α := by rw [← Real.rpow_add hx_pos]
                _ = x * y ^ α := by simp
            have hR : x ^ α * y ^ α * y ^ (1 - α) = y * x ^ α := by
              calc x ^ α * y ^ α * y ^ (1 - α)
                  = (y ^ α * y ^ (1 - α)) * x ^ α := by ring
                _ = y ^ (α + (1 - α)) * x ^ α := by rw [← Real.rpow_add hy_pos]
                _ = y * x ^ α := by simp
            linarith
          have hlt2 : C * (x * y ^ α) < C * (y * x ^ α) := mul_lt_mul_of_pos_left hpow_lt hCp
          linarith
      nlinarith [hν]
  have hx_nn : 0 ≤ ν * x / (K₀ + C * x ^ α) := div_nonneg (mul_nonneg hν.le hx)
    (add_nonneg hK₀ (mul_nonneg hC (Real.rpow_nonneg hx _)))
  exact pow_lt_pow_left₀ hg_lt hx_nn (by norm_num)

/-- Continuity of `alphaScaleSq K₀ C α ν` on `[0, ∞)` when `0 ≤ K₀, C` and `α ∈ (0, 1)`. -/
theorem continuousOn_alphaScaleSq {K₀ C α ν : ℝ} (hK₀ : 0 ≤ K₀) (hC : 0 ≤ C)
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (alphaScaleSq K₀ C α ν) (Ici 0) := by
  by_cases hK₀_pos : 0 < K₀
  · refine ContinuousOn.pow ?_ 2
    refine ContinuousOn.div (continuous_const.mul continuous_id).continuousOn ?_ ?_
    · exact ContinuousOn.add continuousOn_const
        (continuousOn_const.mul (continuous_id.continuousOn.rpow_const fun _ _ ↦ Or.inr hα.1.le))
    · intro x hx
      have : 0 ≤ C * x ^ α := mul_nonneg hC (Real.rpow_nonneg hx _)
      linarith
  · have hK₀_z : K₀ = 0 := le_antisymm (not_lt.mp hK₀_pos) hK₀
    subst hK₀_z
    by_cases hC_z : C = 0
    · subst hC_z
      have heq0 : EqOn (alphaScaleSq 0 0 α ν) (fun _ ↦ 0) (Ici 0) := fun x _ ↦ by
        simp [alphaScaleSq_def]
      exact (continuousOn_const (c := (0 : ℝ))).congr heq0
    · have h1α : 0 < 2 * (1 - α) := by linarith [hα.2]
      have heq : EqOn (alphaScaleSq 0 C α ν) (fun x ↦ (ν / C) ^ 2 * x ^ (2 * (1 - α))) (Ici 0) := by
        intro x hx
        rw [alphaScaleSq_def, zero_add]
        rcases eq_or_lt_of_le hx with rfl | hx_pos
        · simp [Real.zero_rpow hα.1.ne', Real.zero_rpow h1α.ne']
        · calc (ν * x / (C * x ^ α)) ^ 2
              = (ν / C) ^ 2 * (x ^ (1 : ℝ) / x ^ α) ^ 2 := by rw [Real.rpow_one]; ring
            _ = (ν / C) ^ 2 * (x ^ ((1 : ℝ) - α)) ^ 2 := by rw [← Real.rpow_sub hx_pos]
            _ = (ν / C) ^ 2 * x ^ (2 * (1 - α)) := by
                rw [← Real.rpow_natCast (x ^ (1 - α)) 2, ← Real.rpow_mul hx_pos.le]
                congr 2
                push_cast
                ring
      refine ContinuousOn.congr ?_ heq
      exact continuousOn_const.mul (continuous_id.continuousOn.rpow_const fun _ _ ↦ Or.inr h1α.le)

/-- Convexity of `M(x) = (ν x / (K₀ + C x^α))²` on `[0, ∞)` for `α ∈ (0, 1/2]` and
`0 ≤ K₀, C`. -/
theorem convexOn_alphaScaleSq {K₀ C α ν : ℝ} (hK₀ : 0 ≤ K₀) (hC : 0 ≤ C)
    (hα : α ∈ Ioc (0 : ℝ) (1 / 2)) :
    ConvexOn ℝ (Ici 0) (alphaScaleSq K₀ C α ν) := by
  have hα01 : α ∈ Ioo (0 : ℝ) 1 := ⟨hα.1, hα.2.trans_lt (by norm_num)⟩
  have hcont := continuousOn_alphaScaleSq (ν := ν) hK₀ hC hα01
  by_cases hKC : 0 < K₀ ∨ 0 < C
  · let d1 : ℝ → ℝ := fun x ↦
      2 * ν ^ 2 * x * (K₀ + C * (1 - α) * x ^ α) / (K₀ + C * x ^ α) ^ 3
    have hD_pos : ∀ x ∈ Ioi (0 : ℝ), 0 < K₀ + C * x ^ α := fun x hx ↦ by
      rcases hKC with hK | hCp
      · have : 0 ≤ C * x ^ α := mul_nonneg hC (Real.rpow_nonneg hx.le _)
        linarith
      · have : 0 < C * x ^ α := mul_pos hCp (Real.rpow_pos_of_pos hx α)
        linarith
    have hg_deriv : ∀ x ∈ Ioi (0 : ℝ),
        HasDerivAt (alphaScaleSq K₀ C α ν) (d1 x) x := by
      intro x hx
      have hxp : 0 < x := hx
      have hd_pos := hD_pos x hx
      have hden : HasDerivAt (fun t : ℝ ↦ K₀ + C * t ^ α) (C * α * x ^ (α - 1)) x := by
        have hp := Real.hasDerivAt_rpow_const (Or.inl hxp.ne') (p := α)
        simpa [mul_assoc] using (hp.const_mul C).const_add K₀
      have hnum : HasDerivAt (fun t : ℝ ↦ ν * t) ν x := by
        simpa using (hasDerivAt_id x).const_mul ν
      have hq := (hnum.div hden hd_pos.ne').pow 2
      have hpow : x * x ^ (α - 1) = x ^ α := by
        conv_lhs => arg 1; rw [← Real.rpow_one x]
        rw [← Real.rpow_add hxp]
        simp
      have heq_d : 2 * (ν * x / (K₀ + C * x ^ α)) ^ (2 - 1) *
          ((ν * (K₀ + C * x ^ α) - ν * x * (C * α * x ^ (α - 1))) / (K₀ + C * x ^ α) ^ 2) =
            d1 x := by
        dsimp only [d1]
        have hsub : ν * (K₀ + C * x ^ α) - ν * x * (C * α * x ^ (α - 1)) =
            ν * (K₀ + C * (1 - α) * x ^ α) := by
          calc ν * (K₀ + C * x ^ α) - ν * x * (C * α * x ^ (α - 1))
              = ν * (K₀ + C * x ^ α) - ν * C * α * (x * x ^ (α - 1)) := by ring
            _ = ν * (K₀ + C * x ^ α) - ν * C * α * x ^ α := by rw [hpow]
            _ = ν * (K₀ + C * (1 - α) * x ^ α) := by ring
        rw [hsub]
        simp only [Nat.reduceSub, pow_one]
        field_simp [hd_pos.ne']
      exact heq_d ▸ hq
    let A : ℝ → ℝ := fun t ↦ 2 * ν ^ 2 * t * (K₀ + C * (1 - α) * t ^ α)
    let B : ℝ → ℝ := fun t ↦ (K₀ + C * t ^ α) ^ 3
    have hd1_deriv : ∀ x ∈ Ioi (0 : ℝ),
        HasDerivAt d1
          (((2 * ν ^ 2 * (K₀ + C * (1 - α) * x ^ α) +
              2 * ν ^ 2 * x * (C * (1 - α) * (α * x ^ (α - 1)))) * B x -
              A x * (3 * (K₀ + C * x ^ α) ^ 2 * (C * α * x ^ (α - 1)))) / B x ^ 2) x := by
      intro x hx
      have hxp : 0 < x := hx
      have hd_pos := hD_pos x hx
      have hA : HasDerivAt A
          (2 * ν ^ 2 * (K₀ + C * (1 - α) * x ^ α) +
            2 * ν ^ 2 * x * (C * (1 - α) * (α * x ^ (α - 1)))) x := by
        have h1 : HasDerivAt (fun t : ℝ ↦ 2 * ν ^ 2 * t) (2 * ν ^ 2) x := by
          simpa using (hasDerivAt_id x).const_mul (2 * ν ^ 2)
        have h2 : HasDerivAt (fun t : ℝ ↦ K₀ + C * (1 - α) * t ^ α)
            (C * (1 - α) * (α * x ^ (α - 1))) x := by
          have hp := Real.hasDerivAt_rpow_const (Or.inl hxp.ne') (p := α)
          simpa [mul_assoc] using (hp.const_mul (C * (1 - α))).const_add K₀
        exact h1.mul h2
      have hden : HasDerivAt (fun t : ℝ ↦ K₀ + C * t ^ α) (C * α * x ^ (α - 1)) x := by
        have hp := Real.hasDerivAt_rpow_const (Or.inl hxp.ne') (p := α)
        simpa [mul_assoc] using (hp.const_mul C).const_add K₀
      have hB : HasDerivAt B (3 * (K₀ + C * x ^ α) ^ 2 * (C * α * x ^ (α - 1))) x :=
        ((hden.mul (hden.mul hden)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t ↦ by
            dsimp only [B]; simp only [Pi.mul_apply]; ring)).congr_deriv
          (by simp only [Pi.mul_apply]; ring)
      exact (hA.div hB (pow_ne_zero 3 hd_pos.ne'))
    have hd1_mono : MonotoneOn d1 (Ioi 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
      · exact fun x hx ↦ (hd1_deriv x hx).continuousAt.continuousWithinAt
      · rw [interior_Ioi]
        exact fun x hx ↦ (hd1_deriv x hx).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ioi] at hx
        have hxp : 0 < x := hx
        have hd_pos := hD_pos x hx
        rw [(hd1_deriv x hx).deriv]
        have hpow : x * x ^ (α - 1) = x ^ α := by
          conv_lhs => arg 1; rw [← Real.rpow_one x]
          rw [← Real.rpow_add hxp]
          simp
        have h_num_eq :
            (2 * ν ^ 2 * (K₀ + C * (1 - α) * x ^ α) +
              2 * ν ^ 2 * x * (C * (1 - α) * (α * x ^ (α - 1)))) * B x -
              A x * (3 * (K₀ + C * x ^ α) ^ 2 * (C * α * x ^ (α - 1))) =
            2 * ν ^ 2 * (K₀ + C * x ^ α) ^ 2 *
              (C ^ 2 * ((1 - α) * (1 - 2 * α)) * (x ^ α) ^ 2 +
                C * K₀ * (2 - 3 * α - α ^ 2) * x ^ α + K₀ ^ 2) := by
          have h1 : x * x ^ (α - 1) = x ^ α := hpow
          dsimp only [A, B]
          calc (2 * ν ^ 2 * (K₀ + C * (1 - α) * x ^ α) +
                2 * ν ^ 2 * x * (C * (1 - α) * (α * x ^ (α - 1)))) * (K₀ + C * x ^ α) ^ 3 -
                2 * ν ^ 2 * x * (K₀ + C * (1 - α) * x ^ α) *
                  (3 * (K₀ + C * x ^ α) ^ 2 * (C * α * x ^ (α - 1)))
              = 2 * ν ^ 2 * (K₀ + C * x ^ α) ^ 2 *
                  (((K₀ + C * (1 - α) * x ^ α) + C * (1 - α) * α * (x * x ^ (α - 1))) *
                    (K₀ + C * x ^ α) -
                  3 * (K₀ + C * (1 - α) * x ^ α) * C * α * (x * x ^ (α - 1))) := by ring
            _ = 2 * ν ^ 2 * (K₀ + C * x ^ α) ^ 2 *
                  (((K₀ + C * (1 - α) * x ^ α) + C * (1 - α) * α * x ^ α) *
                    (K₀ + C * x ^ α) -
                  3 * (K₀ + C * (1 - α) * x ^ α) * C * α * x ^ α) := by rw [h1]
            _ = 2 * ν ^ 2 * (K₀ + C * x ^ α) ^ 2 *
                  (C ^ 2 * ((1 - α) * (1 - 2 * α)) * (x ^ α) ^ 2 +
                    C * K₀ * (2 - 3 * α - α ^ 2) * x ^ α + K₀ ^ 2) := by ring
        rw [h_num_eq]
        have hc1 : 0 ≤ (1 - α) * (1 - 2 * α) := by nlinarith [hα.1, hα.2]
        have hc2 : 0 ≤ 2 - 3 * α - α ^ 2 := by nlinarith [hα.1, hα.2]
        have hden_pos : 0 < B x ^ 2 := sq_pos_of_pos (pow_pos hd_pos 3)
        exact div_nonneg (by positivity) hden_pos.le
    refine MonotoneOn.convexOn_of_deriv (convex_Ici 0) hcont ?_ ?_
    · rw [interior_Ici]
      intro x hx
      exact (hg_deriv x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro x hx y hy hxy
      rw [(hg_deriv x hx).deriv, (hg_deriv y hy).deriv]
      exact hd1_mono hx hy hxy
  · push Not at hKC
    have hK₀_z : K₀ = 0 := le_antisymm hKC.1 hK₀
    have hC_z : C = 0 := le_antisymm hKC.2 hC
    have heq : EqOn (alphaScaleSq K₀ C α ν) (fun _ ↦ 0) (Ici 0) := fun x _ ↦ by
      simp [alphaScaleSq_def, hK₀_z, hC_z]
    exact (convexOn_const 0 (convex_Ici 0)).congr heq.symm

/-- Exact inverse property of `alphaScaleSqInvHalf` when `α = 1 / 2` and `0 < K₀ ∨ 0 < C`. -/
theorem alphaScaleSq_le_iff_le_alphaScaleSqInvHalf {K₀ C ν x y : ℝ} (hK₀ : 0 ≤ K₀) (hC : 0 ≤ C)
    (hKC : 0 < K₀ ∨ 0 < C) (hν : 0 < ν) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    alphaScaleSq K₀ C (1 / 2) ν x ≤ y ↔ x ≤ alphaScaleSqInvHalf K₀ C ν y := by
  let u : ℝ := Real.sqrt x
  have hu_nn : 0 ≤ u := Real.sqrt_nonneg x
  have hu_sq : u ^ 2 = x := Real.sq_sqrt hx
  have hxr : x ^ (1 / 2 : ℝ) = u := by
    rw [← Real.sqrt_eq_rpow]
  by_cases hx0 : x = 0
  · subst hx0
    simp only [alphaScaleSq_def, mul_zero, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0),
      zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    rw [alphaScaleSqInvHalf_def]
    exact ⟨fun _ ↦ sq_nonneg _, fun _ ↦ hy⟩
  have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hx_pos
  have hd_pos : 0 < K₀ + C * u := by
    rcases hKC with hKp | hCp
    · linarith [mul_nonneg hC hu_nn]
    · linarith [mul_pos hCp hu_pos]
  let w : ℝ := (C * Real.sqrt y + Real.sqrt (C ^ 2 * y + 4 * ν * K₀ * Real.sqrt y)) / (2 * ν)
  have hw_nn : 0 ≤ w := by positivity
  have h_inv_sq : alphaScaleSqInvHalf K₀ C ν y = w ^ 2 := rfl
  have h_disc : 0 ≤ C ^ 2 * y + 4 * ν * K₀ * Real.sqrt y := by positivity
  have h_quad : ν * w ^ 2 - C * Real.sqrt y * w - K₀ * Real.sqrt y = 0 := by
    dsimp only [w]
    have hsq : Real.sqrt (C ^ 2 * y + 4 * ν * K₀ * Real.sqrt y) ^ 2 =
        C ^ 2 * y + 4 * ν * K₀ * Real.sqrt y := Real.sq_sqrt h_disc
    have hsy : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy
    calc ν * ((C * Real.sqrt y + Real.sqrt (C ^ 2 * y + 4 * ν * K₀ * Real.sqrt y)) /
            (2 * ν)) ^ 2 -
          C * Real.sqrt y *
            ((C * Real.sqrt y + Real.sqrt (C ^ 2 * y + 4 * ν * K₀ * Real.sqrt y)) /
              (2 * ν)) - K₀ * Real.sqrt y
        = (Real.sqrt (C ^ 2 * y + 4 * ν * K₀ * Real.sqrt y) ^ 2 -
            (C ^ 2 * Real.sqrt y ^ 2 + 4 * ν * K₀ * Real.sqrt y)) / (4 * ν) := by
            field_simp [hν.ne']
            ring
      _ = 0 := by rw [hsq, hsy]; ring
  have h_iff_u : alphaScaleSq K₀ C (1 / 2) ν x ≤ y ↔ u ≤ w := by
    have hq_nn : 0 ≤ ν * x / (K₀ + C * u) := div_nonneg (mul_nonneg hν.le hx) hd_pos.le
    rw [alphaScaleSq_def, hxr, ← Real.sq_sqrt hy, sq_le_sq,
      abs_of_nonneg hq_nn, abs_of_nonneg (Real.sqrt_nonneg y), ← hu_sq, div_le_iff₀ hd_pos]
    have hmul : (ν * u ^ 2 ≤ Real.sqrt y * (K₀ + C * u)) ↔
        (ν * (u - w) * (u + w - C * Real.sqrt y / ν) ≤ 0) := by
      have hid : ν * u ^ 2 - Real.sqrt y * (K₀ + C * u) =
          ν * (u - w) * (u + w - C * Real.sqrt y / ν) := by
        have h1 : ν * w ^ 2 = C * Real.sqrt y * w + K₀ * Real.sqrt y := by linarith [h_quad]
        field_simp [hν.ne']
        nlinarith [h1]
      constructor <;> intro h <;> linarith
    rw [hmul]
    have h2nd : 0 < u + w - C * Real.sqrt y / ν := by
      have h_half : C * Real.sqrt y ≤ Real.sqrt (C ^ 2 * y + 4 * ν * K₀ * Real.sqrt y) := by
        rw [← Real.sqrt_sq (mul_nonneg hC (Real.sqrt_nonneg y)), mul_pow, Real.sq_sqrt hy]
        exact Real.sqrt_le_sqrt
          (by linarith [show 0 ≤ 4 * ν * K₀ * Real.sqrt y by positivity])
      have hw_ge_div : C * Real.sqrt y / ν ≤ w := by
        dsimp only [w]
        calc C * Real.sqrt y / ν
            = (C * Real.sqrt y + C * Real.sqrt y) / (2 * ν) := by field_simp [hν.ne']; ring
          _ ≤ (C * Real.sqrt y + Real.sqrt (C ^ 2 * y + 4 * ν * K₀ * Real.sqrt y)) / (2 * ν) :=
              div_le_div_of_nonneg_right (add_le_add le_rfl h_half) (by positivity)
      linarith
    constructor
    · intro hprod
      have hsub : ν * (u - w) ≤ 0 := nonpos_of_mul_nonpos_left hprod h2nd
      have : u - w ≤ 0 := nonpos_of_mul_nonpos_right hsub hν
      linarith
    · intro huw
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hν.le (sub_nonpos.mpr huw)) h2nd.le
  rw [h_iff_u, h_inv_sq, ← hu_sq]
  constructor
  · intro huw
    exact pow_le_pow_left₀ hu_nn huw 2
  · intro husq
    exact le_of_sq_le_sq husq hw_nn

/-- Algebraic upper bound `alphaScaleSqInvHalf K₀ C ν y ≤ C² ν⁻² y + (2 K₀ / ν) √y` for
`0 ≤ K₀`, `0 < ν`, and `0 ≤ y`. -/
theorem alphaScaleSqInvHalf_le {K₀ C ν y : ℝ} (hK₀ : 0 ≤ K₀) (hν : 0 < ν) (hy : 0 ≤ y) :
    alphaScaleSqInvHalf K₀ C ν y ≤ C ^ 2 * ν ^ (-2 : ℝ) * y + 2 * K₀ / ν * Real.sqrt y := by
  rw [alphaScaleSqInvHalf_def]
  set a : ℝ := C * Real.sqrt y
  set b : ℝ := Real.sqrt (C ^ 2 * y + 4 * ν * K₀ * Real.sqrt y)
  have h2ab : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have ha_sq : a ^ 2 = C ^ 2 * y := by
    dsimp only [a]
    rw [mul_pow, Real.sq_sqrt hy]
  have hb_sq : b ^ 2 = C ^ 2 * y + 4 * ν * K₀ * Real.sqrt y :=
    Real.sq_sqrt (by positivity)
  have hdiv : ((a + b) / (2 * ν)) ^ 2 ≤ (2 * a ^ 2 + 2 * b ^ 2) / (4 * ν ^ 2) := by
    rw [div_pow, show (2 * ν) ^ 2 = 4 * ν ^ 2 by ring]
    exact div_le_div_of_nonneg_right h2ab (by positivity)
  have hν_neg2 : ν ^ (-2 : ℝ) = (ν ^ 2)⁻¹ := by
    rw [Real.rpow_neg hν.le, ← Real.rpow_natCast ν 2]
    norm_cast
  calc ((a + b) / (2 * ν)) ^ 2
      ≤ (2 * a ^ 2 + 2 * b ^ 2) / (4 * ν ^ 2) := hdiv
    _ = (4 * C ^ 2 * y + 8 * ν * K₀ * Real.sqrt y) / (4 * ν ^ 2) := by rw [ha_sq, hb_sq]; ring
    _ = C ^ 2 * (ν ^ 2)⁻¹ * y + 2 * K₀ / ν * Real.sqrt y := by field_simp [hν.ne']; ring
    _ = C ^ 2 * ν ^ (-2 : ℝ) * y + 2 * K₀ / ν * Real.sqrt y := by rw [← hν_neg2]

/-- Jensen inequality `alphaScaleSq K₀ C α ν (∫ X ∂P) ≤ ∫ alphaScaleSq K₀ C α ν X ∂P`
for a.e. non-negative integrable `X` when `0 ≤ K₀, C` and `α ∈ (0, 1/2]`. -/
theorem rem_alpha_rampage_jensen {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K₀ C α ν : ℝ} (hK₀ : 0 ≤ K₀) (hC : 0 ≤ C)
    (hα : α ∈ Ioc (0 : ℝ) (1 / 2)) {X : Ω → ℝ} (hX_nn : ∀ᵐ ω ∂P, 0 ≤ X ω)
    (hX_int : Integrable X P) (hM_int : Integrable (fun ω ↦ alphaScaleSq K₀ C α ν (X ω)) P) :
    alphaScaleSq K₀ C α ν (∫ ω, X ω ∂P) ≤ ∫ ω, alphaScaleSq K₀ C α ν (X ω) ∂P := by
  have hconv := convexOn_alphaScaleSq (ν := ν) hK₀ hC hα
  exact hconv.map_integral_le
    ((continuousOn_alphaScaleSq hK₀ hC ⟨hα.1, hα.2.trans_lt (by norm_num)⟩))
    isClosed_Ici hX_nn hX_int hM_int

/-- Explicit `α = 1/2` upper bound on `∫ ω, X lStar ω ∂P` from
`∫ ω, alphaScaleSq K₀ C (1 / 2) ν (X lStar ω) ∂P ≤ 4 D² / (k + 1)`, yielding
`4 C² ν⁻² D² / (k + 1) + (2 K₀ / ν) √(4 D² / (k + 1))`. -/
theorem rem_alpha_rampage_half_corrected {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K₀ C ν D : ℝ} (hK₀ : 0 ≤ K₀) (hC : 0 ≤ C) (hKC : 0 < K₀ ∨ 0 < C)
    (hν : 0 < ν) {k : ℕ} {X : ℕ → Ω → ℝ} (hX_nn : ∀ l ≤ k, ∀ᵐ ω ∂P, 0 ≤ X l ω)
    (hX_int : ∀ l ≤ k, Integrable (X l) P)
    (hM_int : ∀ l ≤ k, Integrable (fun ω ↦ alphaScaleSq K₀ C (1 / 2) ν (X l ω)) P)
    {lStar : ℕ} (hlStar : lStar ≤ k)
    (h_rate : ∫ ω, alphaScaleSq K₀ C (1 / 2) ν (X lStar ω) ∂P ≤ 4 * D ^ 2 / ((k : ℝ) + 1)) :
    ∫ ω, X lStar ω ∂P ≤
      alphaScaleSqInvHalf K₀ C ν (4 * D ^ 2 / ((k : ℝ) + 1)) ∧
    ∫ ω, X lStar ω ∂P ≤
      4 * C ^ 2 * ν ^ (-2 : ℝ) * D ^ 2 / ((k : ℝ) + 1) +
        (2 * K₀ / ν) * Real.sqrt (4 * D ^ 2 / ((k : ℝ) + 1)) := by
  have hEX_nn : 0 ≤ ∫ ω, X lStar ω ∂P := integral_nonneg_of_ae (hX_nn lStar hlStar)
  have hj := rem_alpha_rampage_jensen hK₀ hC ⟨by norm_num, le_rfl⟩
    (hX_nn lStar hlStar) (hX_int lStar hlStar) (hM_int lStar hlStar)
  have hM_le : alphaScaleSq K₀ C (1 / 2) ν (∫ ω, X lStar ω ∂P) ≤
      4 * D ^ 2 / ((k : ℝ) + 1) := hj.trans h_rate
  have hinv := (alphaScaleSq_le_iff_le_alphaScaleSqInvHalf hK₀ hC hKC hν hEX_nn
    (by positivity)).mp hM_le
  have hbd := alphaScaleSqInvHalf_le (C := C) hK₀ hν (by positivity : 0 ≤ 4 * D ^ 2 / ((k : ℝ) + 1))
  refine ⟨hinv, hinv.trans (hbd.trans_eq ?_)⟩
  ring

end Remark2

end Papers.arxiv_2603_22155
